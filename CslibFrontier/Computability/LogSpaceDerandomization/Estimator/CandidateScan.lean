/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorRow
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetentionProc
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.CandidateLookup
public import CslibFrontier.Computability.Catalytic.VertexEqualityProc
public import CslibFrontier.Computability.Catalytic.VertexEqualitySpace
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CallBudget
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcSystemEval
public import CslibFrontier.Computability.StreamArithmetic.RankProc
public import CslibFrontier.Computability.StreamArithmetic.RelativeRequest
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcAnswer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcGuard
import Mathlib.Tactic.DeriveFintype

/-!
# Scanning the retained ordinals of an estimator row

The bounded scan answers one bit of the candidate at a requested ordinal. It reconstructs the
count from the table budget and the group that produces the list. It sends retention requests
to the current group, keeping the candidate index local.

## Main definitions

* `RowOrdinalQuery`: the reconstructed parameters of an ordinal bit request.
* `descriptorKeptIndexProc`, `descriptorKeptBitProc` and `descriptorKeptVisitProc`: find, read,
  or visit a kept ordinal.
* `descriptorKeptMotionProc`: follow an earlier ordinal or an immediate descriptor after selection.
* `descriptorOrdinalMotion`: terminal motion through the lists of successive groups.
* `keptMotionSystem` and `keptMotionMeaning`: stack interpretation and frame accounting.
* `descriptorCandidateVisit` and `descriptorOrdinalVisit`: restoring visits to descriptors and
  the kept ordinals of preceding lists.
* `candidateEqProc`: the guarded catalytic equality test for two candidates.
* `descriptorRepProc`: the scan for a first candidate at an endpoint.
* `descriptorOldOrdinalProc`: the scan for a candidate's endpoint in the preceding list.

## Main results

* `run_descriptorKeptBitProc` and `run_descriptorKeptVisitProc`: agreement with the positions
  kept by the producing group.
* `length_descriptorKeptBitProc_le` and `descriptorKeptVisitProc_saves`: space bounds in terms
  of the producing group's slack.
* `descriptorCandidateVisit_spec`: the action runs at the mathematical candidate position.
* `computableInSpace_descriptorOrdinalMotion`: native recursive terminal motion with restoring
  retention and immediate descriptor leaves supplied by the caller.
* `run_candidateEqProc`: the comparison restores the catalytic memory and checks equality.
* `descriptorRepresentative_spec`: the representative scan restores both shared registers.
* `run_descriptorOldOrdinalProc` and `descriptorOldOrdinalProc_saves`: restoring first-match
  lookup and its space bound in the producing group's slack.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.Complexity Cslib.Probability Cslib.RowCompression NormalizedMoments
  Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open Matrix.FourthRootHierarchyParams
open Cslib.Catalytic
open Cslib.SignedDigitStream
open Cslib.StreamArithmetic (Cmp Dig encDig RankPar encRankPar encRankPar_mk_budget
  encRankPar_place_budget encIndexedDigitRequest IndexedDigitOffset encIndexedDigitOffset
  relativeDigitRequests run_relativeDigitRequests_encoded rankProc run_rankProc rankDigits
  length_rankProc_le length_rankProc_frame_le)

/-- Visit the old ordinal below the preceding list capacity, or decode and visit the new
descriptor above that capacity. The previous-list visitor is used only in the first case. -/
noncomputable def descriptorCandidateVisit {α S R : Type} [Fintype R]
    {enc : α ↪ List Bool} {K : ℕ} (fallback : R)
    (F : PairedTimeLayerFamily enc) (a : α) (p : EstimatorParams)
    (τ : RowTaskData concreteParams.m) (N M P capacity group index : ℕ) (σ : EnvData 3)
    (o : DescriptorVisitOracle concreteParams.m K S R)
    (action : ℕ → S → R × S) (previous : ℕ → S → R × S) (s : S) : R × S :=
  match descriptorCandidateRoute capacity (groups M) group index with
  | .inl ordinal => previous ordinal s
  | .inr immediate =>
    let d := dyadicSlack (groups M) group
    let descriptor := Desc.ofNat concreteParams.m N d immediate
    descriptor.runEndpointVisit fallback F a p τ N M d P σ o action s

open Classical in
/-- The action runs at the mathematical candidate position, and the visit returns to its source.
Old candidates are visited by the preceding group's ordinal reader. -/
theorem descriptorCandidateVisit_spec {α S R C : Type} [Fintype R]
    {enc : α ↪ List Bool} {K P N : ℕ} [Fact P.Prime] [NeZero N]
    {F : PairedTimeLayerFamily enc} {a : α} {E : ℕ → Estimates P concreteParams}
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (τ : RowTask P concreteParams) (M capacity group index : ℕ)
    (hcover : ∀ {m}, m < M → Q.CoversRowsAt m)
    (σ : Environment P 3) (x : ZMod P) (keep : ℕ → ℕ → Bool) (fallback : R)
    (o : DescriptorVisitOracle concreteParams.m K S R) (action : ℕ → S → R × S)
    (previous : ℕ → S → R × S) (s : S) (hcur : o.cursor s = x.val)
    (lookup : RowCallData concreteParams.m → ℕ → Option ℕ)
    (observe : S → C) (act : ℕ → C → R × C)
    (ho : o.Agrees lookup observe fallback act)
    (hact : ∀ y s, let result := action y s
      (result.1, observe result.2) = act y (observe s) ∧ o.cursor result.2 = o.cursor s)
    (hlookup : Q.PositionReadAgrees M (dyadicSlack (groups M) group) lookup) :
    let n := compatibleCapacity capacity (groups M)
    let X := descriptorCandidateRow Q p τ M hcover σ x keep
    (index < CandidateRow.oldLen n group →
      let result := previous index s
      (result.1, observe result.2) =
        (X.pos n group index).elim (fallback, observe s) (fun y => act y.val (observe s)) ∧
        o.cursor result.2 = o.cursor s) →
    let result := descriptorCandidateVisit fallback F a p (.ofTask τ) N M P capacity group index
      (ofEnv σ) o action previous s
    (result.1, observe result.2) =
      (X.cand n group index).elim (fallback, observe s) (fun y => act y.val (observe s)) ∧
      o.cursor result.2 = o.cursor s := by
  dsimp only
  intro hprev
  by_cases hi : index < CandidateRow.oldLen (compatibleCapacity capacity (groups M)) group
  · simpa only [descriptorCandidateVisit, descriptorCandidateRoute,
      CandidateRow.cand, candPos, hi, ↓reduceIte]
      using hprev hi
  · let bound := CandidateRow.oldLen (compatibleCapacity capacity (groups M)) group
    let d := dyadicSlack (groups M) group
    let D := Desc.ofNat concreteParams.m N d (index - bound)
    have hb : o.cursor s < P := hcur ▸ x.val_lt
    have hv := D.runEndpointVisit_spec fallback F a p (.ofTask τ) N M d P (ofEnv σ) o action
      lookup observe act ho hact s hb
    obtain ⟨hok, hr⟩ := hv
    have he := D.encodedEndpoint_eq_pos Q hP hbase p τ σ x lookup hlookup
    rw [hcur, he] at hok
    simp only [descriptorCandidateVisit, descriptorCandidateRoute,
      CandidateRow.cand, candPos, hi, ↓reduceIte,
      descriptorCandidateRow, descPos]
    refine ⟨hok.trans ?_, hr⟩
    cases D.pos Q p τ M d σ x <;> rfl

/-- The two validity checks and the catalytic visits of a candidate comparison. -/
inductive CandidateEqRequest
  /-- Check that the selected candidate has an endpoint. -/
  | valid (right : Bool)
  /-- Run the catalytic phase at its selected candidate. -/
  | visit (phase : EqReq)
  /-- Resume the sequence without changing the state. -/
  | noop
  deriving Fintype

/-- The validity bit and the catalytic bit. Each reply uses the field for its request. -/
noncomputable abbrev encCandidateEqAnswer := encPair encBool (encFinite (ZMod 2))

private noncomputable def candidateEqValid : Proc encUnit (encFinite CandidateEqRequest)
    encCandidateEqAnswer encBool :=
  let first : Proc encUnit (encFinite CandidateEqRequest) encCandidateEqAnswer encBool :=
    Proc.ask (fun _ => .valid false) (fun (_, a) => a.1)
      (budget_const _) (snd encUnit encCandidateEqAnswer).fst'
  let enc := encPair encUnit encBool
  let second : Proc enc (encFinite CandidateEqRequest) encCandidateEqAnswer encBool :=
    Proc.ask (fun _ => .valid true) (fun (_, a) => a.1)
      (budget_const _) (snd enc encCandidateEqAnswer).fst'
  first.seq (second.guard false (snd encUnit encBool)) .noop

private noncomputable abbrev encPhaseRequest := encOption (encFinite EqReq)

private theorem phaseRequest_space : ComputableInSpace (some : EqReq → Option EqReq)
    (encFinite EqReq) encPhaseRequest fun q => (encFinite EqReq q).length :=
  budget_optionSome (budget_id (.refl _))

private theorem eqAnswerBit_space :
    ComputableInSpace (Prod.snd : Bool × ZMod 2 → ZMod 2) encCandidateEqAnswer
      (encFinite (ZMod 2)) fun a => (encCandidateEqAnswer a).length :=
  snd encBool (encFinite (ZMod 2))

private def phaseRequest (q : Option EqReq) : CandidateEqRequest := q.elim .noop .visit

private noncomputable def candidateEqPhases : Proc (encPair encUnit encBool)
    (encFinite CandidateEqRequest) encCandidateEqAnswer encBool :=
  let raw := eqProc (encP := encPair encUnit encBool) phaseRequest_space Prod.snd eqAnswerBit_space
  (raw.mapAsk (fun p => phaseRequest p.2)
    (budget_finite phaseRequest (snd (encPair encUnit encBool) encPhaseRequest))).guard
    false (snd encUnit encBool)

/-- Compare two candidates by running the catalytic phases only when both validity tests pass. -/
noncomputable def candidateEqProc :
    Proc encUnit (encFinite CandidateEqRequest) encCandidateEqAnswer encBool :=
  candidateEqValid.seq candidateEqPhases .noop

private theorem run_candidateEqValid {S : Type} (o : CandidateEqRequest → S →
    (Bool × ZMod 2) × S) (s : S) (left right : Bool)
    (hl : (o (.valid false) s).1.1 = left ∧ (o (.valid false) s).2 = s)
    (hr : (o (.valid true) s).1.1 = right ∧ (o (.valid true) s).2 = s)
    (hn : (o .noop s).2 = s) :
    (candidateEqValid.script ()).run o s = (left && right, s) := by
  unfold candidateEqValid
  rw [Proc.script_seq, Proc.run_seqScript (r := left) (s' := s)]
  · rw [Proc.run_guard, Proc.run_ask]
    cases left <;> simp [hr.1, hr.2]
  · simp [Proc.run_ask, hl.1, hl.2]
  · exact hn

/-- The comparison rejects missing endpoints, otherwise tests equality, and restores both
the cursor and catalytic memory. The phase callback acts at its selected endpoint. -/
theorem run_candidateEqProc {κ Memory : Type} {B n : ℕ} (x y : Option ℕ)
    {represent : VertexCatState B n → Memory}
    (o : CandidateEqRequest → κ × Memory → (Bool × ZMod 2) × κ × Memory)
    (k : κ) (cat : VertexCatState B n)
    (hvalid : ∀ b,
      let ((accepted, _), state) := o (.valid b) (k, represent cat)
      accepted = (bif b then y else x).isSome ∧ state = (k, represent cat))
    (hn : ∀ s, (o .noop s).2 = s)
    (hx : ∀ u, x = some u → u < 2 ^ n) (hy : ∀ v, y = some v → v < 2 ^ n)
    (hvisit : ∀ u v, x = some u → y = some v → ∀ (p : Fin 64) (l : ZMod 2) cat',
      let r := (vertexEqProc B n).step p (bif (vertexEqProc B n).side p then v else u) (cat', l)
      let ((_, bit), state) := o (.visit (p, l)) (k, represent cat')
      bit = r.2 ∧ state = (k, represent r.1)) :
    (candidateEqProc.script ()).run o (k, represent cat) =
      (decide (x ≠ none ∧ x = y), (k, represent cat)) := by
  have hv := run_candidateEqValid o (k, represent cat) x.isSome y.isSome (hvalid false)
    (hvalid true) (hn _)
  rw [candidateEqProc, Proc.script_seq, Proc.run_seqScript _ _ hv (hn _),
    candidateEqPhases, Proc.run_guard]
  cases he : x with
  | none => simp
  | some u =>
    cases hf : y with
    | none => simp
    | some v =>
      simp only [Option.isSome_some, Bool.and_self, ↓reduceIte]
      let phaseOracle q s := o (phaseRequest q) s
      let included := eqProc (encP := encPair encUnit encBool) phaseRequest_space
        Prod.snd eqAnswerBit_space
      change ((included.script ((), true)).mapAsk phaseRequest).run o (k, represent cat) = _
      rw [Proc.run_mapAsk (oracle := phaseOracle) phaseRequest _ (fun _ _ => rfl)]
      have h := run_eqProc (encP := encPair encUnit encBool) phaseRequest_space Prod.snd
        eqAnswerBit_space (represent := represent) (oracle := phaseOracle) (hx u he) (hy v hf)
        (hvisit u v he hf) (fun s => hn s) ((), true) cat
      simpa [included] using h

private theorem length_candidateEqValid (z : candidateEqValid.Z) :
    (candidateEqValid.enc z).length ≤ 5 := by
  change (encSum encUnit (encPair encBool (encOption encUnit)) z).length ≤ 5
  rcases z with u | ⟨b, o⟩
  · cases u; decide
  · cases o with
    | none => cases b <;> decide
    | some u => cases u; cases b <;> decide

/-- A suspended comparison stores only finite control, regardless of the endpoints' bit width. -/
theorem length_candidateEqProc_le {z : candidateEqProc.Z} {q : CandidateEqRequest}
    (h : candidateEqProc.Saves () z q) : (candidateEqProc.enc z).length ≤ 305 := by
  rcases Proc.saves_seq h with ⟨w, -, hz⟩ | ⟨b, -, ⟨-, hz⟩ | ⟨w, hsub, hz⟩⟩
  · exact hz.le.trans (Nat.add_le_add_right (length_candidateEqValid w) 1) |>.trans (by decide)
  · have hb : (encBool b).length = 1 := rfl
    change (candidateEqProc.enc z).length = 2 * (encBool b).length + 2 at hz
    rw [hz, hb]
    decide
  · cases b
    · exact False.elim hsub
    · let core := eqProc (encP := encPair encUnit encBool) phaseRequest_space
        Prod.snd eqAnswerBit_space
      obtain ⟨req, hreq, -⟩ : ∃ req, core.Saves ((), true) w req ∧ q = phaseRequest req := hsub
      have hlen := length_eqProc_le phaseRequest_space Prod.snd eqAnswerBit_space hreq
      change (candidateEqPhases.enc w).length ≤ 300 at hlen
      have hb : (encBool true).length = 1 := rfl
      change (candidateEqProc.enc z).length =
        2 * (encBool true).length + (candidateEqPhases.enc w).length + 3 at hz
      omega

/-- The action to perform at a candidate's endpoint. -/
inductive CandidateEndpointAction
  /-- Confirm that the endpoint was reached. -/
  | test
  /-- Apply a catalytic phase and return its bit. -/
  | phase (request : EqReq)
  deriving Fintype

/-- Perform the endpoint action on the shared catalytic memory. -/
noncomputable def CandidateEndpointAction.run {B n : ℕ} (a : CandidateEndpointAction)
    (y : ℕ) (memory : VertexCatState B n) : (Bool × ZMod 2) × VertexCatState B n :=
  match a with
  | .test => ((true, 0), memory)
  | .phase (p, bit) =>
    let updated := (vertexEqProc B n).step p y (memory, bit)
    ((true, updated.2), updated.1)

/-- Execute the endpoint action using the stored catalytic registers. -/
def CandidateEndpointAction.runNative (w : VertexWidths) (a : CandidateEndpointAction)
    (y : ℕ) (memory : VertexMemory) : (Bool × ZMod 2) × VertexMemory :=
  match a with
  | .test => ((true, 0), memory)
  | .phase (p, bit) =>
    let updated := VertexMemory.step w p y (memory, bit)
    ((true, updated.2), updated.1)

/-- The presence test accepts a reached endpoint and leaves the catalytic registers intact. -/
theorem CandidateEndpointAction.runNative_test (w : VertexWidths) (y : ℕ)
    (memory : VertexMemory) : runNative w .test y memory = ((true, 0), memory) := by
  simp only [runNative]

/-- A native endpoint action on an encoded catalytic state agrees with the typed action. -/
theorem CandidateEndpointAction.runNative_ofState {B n : ℕ} (a : CandidateEndpointAction)
    (y : ℕ) (memory : VertexCatState B n) :
    a.runNative (vertexWidths B n) y (.ofState memory) =
      let (reply, updated) := a.run y memory
      (reply, VertexMemory.ofState updated) := by
  cases a with
  | test => rfl
  | phase q =>
    rcases q with ⟨p, bit⟩
    exact congrArg (fun r : VertexMemory × ZMod 2 => ((true, r.2), r.1))
      (nativeVertexProc_step B n p y (memory, bit))

/-- The endpoint action uses the common space of the stored registers and configured widths. -/
theorem budget_candidateEndpointAction {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {w : α → VertexWidths} {action : α → CandidateEndpointAction} {y : α → ℕ}
    {memory : α → VertexMemory}
    (hw : ComputableInSpace w enc encVertexWidths S)
    (ha : ComputableInSpace action enc (encFinite CandidateEndpointAction) S)
    (hy : ComputableInSpace y enc encNat S)
    (hm : ComputableInSpace memory enc encVertexMemory S)
    (hwidth : (fun a => (w a).size) ≼ S) :
    ComputableInSpace (fun x => (action x).runNative (w x) (y x) (memory x)) enc
      (encPair encCandidateEqAnswer encVertexMemory) S := by
  let isPhase : CandidateEndpointAction → Bool
    | .test => false
    | .phase _ => true
  let request : CandidateEndpointAction → EqReq
    | .test => (0, 0)
    | .phase q => q
  have hp := budget_finite (encC := encFinite (Fin 64)) (Prod.fst ∘ request) ha
  have hb := budget_finite (encC := encFinite (ZMod 2)) (Prod.snd ∘ request) ha
  have hstep := budget_vertexMemory_step hp hy hw hm hb hwidth
  have htrue : ComputableInSpace (fun _ : α => true) enc encBool S := budget_const true
  refine (budget_ite (budget_finite (encC := encBool) isPhase ha)
    (budget_prod (budget_prod htrue hstep.snd') hstep.fst')
    (budget_prod (budget_prod htrue (budget_const 0)) hm)).of_enc_eq fun x => ?_
  cases action x <;> rfl

/-- Select the endpoint action and the candidate side. A phase's parity selects its side. -/
@[expose] def CandidateEqRequest.endpoint :
    CandidateEqRequest → Option (CandidateEndpointAction × Bool)
  | .valid side => some (.test, side)
  | .visit q => some (.phase q, decide (q.1.val % 2 = 1))
  | .noop => none

/-- Route validity checks and phases to the indicated candidate. The callback performs the
requested action at that candidate's endpoint. -/
@[expose] def candidateEqOracle {S : Type}
    (visit : CandidateEndpointAction → Bool → S → (Bool × ZMod 2) × S) :
    CandidateEqRequest → S → (Bool × ZMod 2) × S :=
  fun q s => q.endpoint.elim ((false, 0), s) fun (action, side) => visit action side s

/-- Restoring candidate visits implement the comparison requests. Both endpoints must fit
the catalytic width. Missing candidates reject, and the shared memory is restored. -/
theorem run_candidateEqOracle {B n : ℕ} {κ Memory : Type} (endpoint : Bool → Option ℕ)
    {represent : VertexCatState B n → Memory}
    (visit : CandidateEndpointAction → Bool → κ × Memory → (Bool × ZMod 2) × κ × Memory)
    (k : κ) (cat : VertexCatState B n)
    (hwidth : ∀ side y, endpoint side = some y → y < 2 ^ n)
    (hvisit : ∀ action side memory,
      let (reply, cursor, updated) := visit action side (k, represent memory)
      (reply, updated) =
        (endpoint side).elim ((false, 0), represent memory)
          (fun y => let (reply, updated) := action.run y memory; (reply, represent updated)) ∧
        cursor = k) :
    (candidateEqProc.script ()).run (candidateEqOracle visit) (k, represent cat) =
      (decide (endpoint false ≠ none ∧ endpoint false = endpoint true), (k, represent cat)) := by
  refine run_candidateEqProc _ _ (represent := represent) _ k cat ?_ (fun _ => rfl)
    (hwidth false) (hwidth true) ?_
  · intro side
    change (let ((accepted, _), state) := visit .test side (k, represent cat)
      accepted = (bif side then endpoint true else endpoint false).isSome ∧
        state = (k, represent cat))
    have hside : (bif side then endpoint true else endpoint false) = endpoint side := by
      cases side <;> rfl
    rw [hside]
    have hv := hvisit .test side cat
    rcases hr : visit .test side (k, represent cat) with ⟨reply, cursor, updated⟩
    rw [hr] at hv
    obtain ⟨hout, hc⟩ := hv
    cases he : endpoint side <;> rw [he] at hout
    all_goals
      have ⟨ha, hm⟩ := Prod.mk.inj hout
      exact ⟨congrArg Prod.fst ha, Prod.ext hc hm⟩
  · intro u v hu hv p bit memory
    let side := decide (p.val % 2 = 1)
    rw [vertexEqProc_side B n]
    have h := hvisit (.phase (p, bit)) side memory
    change (let r := (vertexEqProc B n).step p (bif side then v else u) (memory, bit)
      let ((_, out), state) := visit (.phase (p, bit)) side (k, represent memory)
      out = r.2 ∧ state = (k, represent r.1))
    have hend : endpoint side = some (bif side then v else u) := by
      cases side <;> assumption
    rw [hend] at h
    rcases hr : visit (.phase (p, bit)) side (k, represent memory) with ⟨reply, cursor, updated⟩
    rw [hr] at h
    obtain ⟨hout, hc⟩ := h
    have ⟨hbit, hupdated⟩ := Prod.mk.inj hout
    exact ⟨congrArg Prod.snd hbit, Prod.ext hc hupdated⟩

private def CandidateEndpointAction.atEndpoint (w : VertexWidths)
    (action : CandidateEndpointAction) (y : ℕ) (s : ℕ × VertexMemory) :
    (Bool × ZMod 2) × ℕ × VertexMemory :=
  let (reply, memory) := action.runNative w y s.2
  (reply, s.1, memory)

/-- A left tag encodes an optional binary candidate for a retention query, with `none`
for a no-op. A right tag encodes the binary candidate to visit. -/
noncomputable abbrev encKeptVisitRequest :=
  encSum (encOption encNat) encNat

private theorem someOrdinal_space :
    ComputableInSpace (some : ℕ → Option ℕ) encNat (encOption encNat)
      fun i => (encNat i).length :=
  budget_optionSome (budget_id (.refl _))

private noncomputable def keptVisitSearch :
    Proc Proc.encBoundPos encKeptVisitRequest encCandidateEqAnswer (encOption encNat) :=
  ((CandidateRow.keptProc none someOrdinal_space).mapAsk (fun q => .inl q.2)
    (budget_sumInl (snd Proc.encBoundPos (encOption encNat)))).mapAns Prod.fst
      (fst encBool (encFinite (ZMod 2)))

private noncomputable abbrev encVisitSelected :=
  encPair Proc.encBoundPos (encOption encNat)

private noncomputable def visitSelected :
    Proc encVisitSelected encKeptVisitRequest encCandidateEqAnswer encCandidateEqAnswer :=
  let hc := snd Proc.encBoundPos (encOption encNat)
  let ask := Proc.ask (encP := encVisitSelected) (encQ := encKeptVisitRequest)
    (encB := encCandidateEqAnswer) (encR := encCandidateEqAnswer)
    (fun p => .inr (p.2.getD 0)) Prod.snd
    (budget_sumInr (budget_optionGetD 0 hc)) (snd encVisitSelected encCandidateEqAnswer)
  ask.guard (false, 0) (budget_optionIsSome hc)

/-- Scan a producing group for a kept ordinal and then visit the selected candidate, if any.
The bound and ordinal are binary. Only the result of the visit leaves the procedure. -/
private noncomputable def keptVisitProc :
    Proc Proc.encBoundPos encKeptVisitRequest encCandidateEqAnswer encCandidateEqAnswer :=
  keptVisitSearch.seq visitSelected (.inl none)

open Classical in
/-- The retained-list scan visits the selected candidate, if present, after restoring
the state of its retention tests. -/
private theorem run_keptVisitSelection {S : Type} (bound ordinal : ℕ)
    (read : (Option ℕ ⊕ ℕ) → S → (Bool × ZMod 2) × S) (s : S) (keep : ℕ → Bool)
    (hn : (read (.inl none) s).2 = s)
    (hk : ∀ i < bound, ((read (.inl (some i)) s).1.1, (read (.inl (some i)) s).2) =
      (keep i, s)) :
    (keptVisitProc.script (bound, ordinal)).run read s =
      (nthCand bound (fun i => keep i = true) ordinal).elim ((false, 0), s)
        (fun i => read (.inr i) s) := by
  let scanOracle (q : Option ℕ) (s : S) := ((read (.inl q) s).1.1, (read (.inl q) s).2)
  have hscan : (keptVisitSearch.script (bound, ordinal)).run read s =
      (nthCand bound (fun i => keep i = true) ordinal, s) := by
    unfold keptVisitSearch
    rw [Proc.run_mapAns _ _ (oracle := fun q s => ((read q s).1.1, (read q s).2))
      (fun _ _ => rfl)]
    change (((CandidateRow.keptProc none someOrdinal_space).script (bound, ordinal)).mapAsk
      Sum.inl).run (fun q s => ((read q s).1.1, (read q s).2)) s = _
    rw [Proc.run_mapAsk Sum.inl _ (oracle := scanOracle) (fun _ _ => rfl)]
    exact CandidateRow.run_keptProc none someOrdinal_space bound ordinal keep hn hk
  rw [keptVisitProc, Proc.script_seq, Proc.run_seqScript _ _ hscan hn,
    visitSelected, Proc.run_guard]
  cases nthCand bound (fun i => keep i = true) ordinal with
  | none => rfl
  | some i => simp [Proc.run_ask]

open Classical in
/-- The selected candidate visit acts at the next group's position for the ordinal. The
retention calls preserve the shared state and the visit receives it once the scan succeeds. -/
private theorem run_keptVisitProc {ι S : Type} {s : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ}
    (X : CandidateRow s Δ) (n : ℕ → ℕ) (j o : ℕ)
    (oracle : (Option ℕ ⊕ ℕ) → S → (Bool × ZMod 2) × S) (state : S)
    (action : ι → S → (Bool × ZMod 2) × S)
    (hnoop : (oracle (.inl none) state).2 = state)
    (hkeep : ∀ c < X.count n j,
      let ((kept, _), updated) := oracle (.inl (some c)) state
      (kept, updated) = (X.keep j c, state))
    (hrep : ∀ c < X.count n j, X.keep j c = true → IsRep (X.cand n j) c)
    (hvisit : ∀ c < X.count n j, X.keep j c = true →
      oracle (.inr c) state = (X.cand n j c).elim ((false, 0), state) (action · state)) :
    (keptVisitProc.script (X.count n j, o)).run oracle state =
      (X.pos n (j + 1) o).elim ((false, 0), state) (action · state) := by
  rw [run_keptVisitSelection _ _ _ _ _ hnoop hkeep, CandidateRow.pos_succ]
  cases hc : nthCand (X.count n j) (fun c => X.keep j c = true) o with
  | none => rfl
  | some c =>
    obtain ⟨hb, hk⟩ := nthCand_spec hc
    simp [CandidateRow.repPos, hrep c hb hk, hvisit c hb hk]

/-- The scan and its selected visit suspend only on an in-range candidate or a no-op.
Their saved frame, request and delimiter take space linear in the binary search bound. -/
private theorem saves_keptVisitProc {bound ordinal : ℕ} {z : keptVisitProc.Z}
    {q : Option ℕ ⊕ ℕ} (h : keptVisitProc.Saves (bound, ordinal) z q) :
    (q = .inl none ∨ ∃ c < bound, q = .inl (some c) ∨ q = .inr c) ∧
      (keptVisitProc.enc z).length + (encKeptVisitRequest q).length + 1 ≤
        15 * (encNat bound).length + 24 := by
  rcases Proc.saves_seq h with ⟨w, hw, hlen⟩ | ⟨selected, hr, hw⟩
  · change (keptVisitProc.enc z).length = (keptVisitSearch.enc w).length + 1 at hlen
    obtain ⟨req, hreq, rfl⟩ := hw
    obtain ⟨hreq, hwlen⟩ := CandidateRow.saves_keptProc none someOrdinal_space hreq
    change (keptVisitSearch.enc w).length ≤ _ at hwlen
    rcases hreq with rfl | ⟨c, hc, rfl⟩
    · have hq : (encKeptVisitRequest (.inl none)).length = 1 := rfl
      refine ⟨.inl rfl, ?_⟩
      change (keptVisitProc.enc z).length + (encKeptVisitRequest (.inl none)).length + 1 ≤ _
      omega
    · have hq : (encKeptVisitRequest (.inl (some c))).length = (encNat c).length + 2 := rfl
      have hc' := length_encNat_mono hc.le
      refine ⟨.inr ⟨c, hc, .inl rfl⟩, ?_⟩
      change (keptVisitProc.enc z).length + (encKeptVisitRequest (.inl (some c))).length + 1 ≤ _
      omega
  · have hselected : (encOption encNat selected).length ≤ (encNat bound).length + 1 := by
      cases selected with
      | none => simp
      | some c =>
        exact Nat.succ_le_succ
          (length_encNat_mono (CandidateRow.lt_of_res_keptProc none someOrdinal_space hr).le)
    rcases hw with ⟨rfl, hlen⟩ | ⟨w, hw, hlen⟩
    · change (keptVisitProc.enc z).length = 2 * (encOption encNat selected).length + 2 at hlen
      have hq : (encKeptVisitRequest (.inl none)).length = 1 := rfl
      exact ⟨.inl rfl, by omega⟩
    · change (keptVisitProc.enc z).length =
          2 * (encOption encNat selected).length + (visitSelected.enc w).length + 3 at hlen
      cases selected with
      | none => exact False.elim hw
      | some c =>
        have hc := CandidateRow.lt_of_res_keptProc none someOrdinal_space hr
        have hq : q = .inr c := hw
        subst q
        have hwlen : (visitSelected.enc w).length = 0 := rfl
        have hq : (encKeptVisitRequest (.inr c)).length = (encNat c).length + 1 := rfl
        have hc' := length_encNat_mono hc.le
        refine ⟨.inr ⟨c, hc, .inr rfl⟩, ?_⟩
        change (keptVisitProc.enc z).length + (encKeptVisitRequest (.inr c)).length + 1 ≤ _
        omega

/-- Parameters for a bit lookup in the list produced by a group of an estimator row. -/
structure RowOrdinalQuery where
  /-- The table budget. -/
  budget : ℕ
  /-- The group producing the list. -/
  group : ℕ
  /-- The zero-based ordinal among the kept candidates. -/
  ordinal : ℕ
  /-- The position of the requested bit in the binary candidate index. -/
  bit : ℕ

/-- Frame the unary table budget, binary group and binary ordinal, then the binary bit index.
The unary budget is reconstructed into temporary parameters for the scan. -/
enc_structure encRowOrdinalQuery : RowOrdinalQuery where
  budget : encUnary, group : encNat, ordinal : encNat, bit : encNat

private theorem slack_le_unary_budget {α : Type} {enc : α ↪ List Bool}
    {S clock group : α → ℕ} (ht : ComputableInSpace clock enc encUnary S) :
    (fun x => dyadicSlack (groups (clock x)) (group x)) ≼ S := by
  obtain ⟨C, hC⟩ := ht.length_le
  refine ⟨C + 1, fun x => (dyadicSlack_groups_le _ _).trans ?_⟩
  have hlen : clock x ≤ C * (S x + 1) := by
    simpa only [encUnary_apply, List.length_replicate] using hC x
  rw [Nat.add_mul, one_mul]
  omega

private theorem budget_ordinalBound (m l K N : ℕ) {α : Type} {enc : α ↪ List Bool}
    {S clock group ordinal : α → ℕ} (ht : ComputableInSpace clock enc encUnary S)
    (hg : ComputableInSpace group enc encNat S)
    (ho : ComputableInSpace ordinal enc encNat S) :
    ComputableInSpace
      (fun x => (descriptorCandidateCount m l K N (groups (clock x)) (group x), ordinal x))
      enc Proc.encBoundPos S :=
  budget_prod (budget_descriptorCandidateCount m l K N
    (budget_groupCount (budget_unaryToNat ht)) hg (slack_le_unary_budget ht)) ho

private def ordinalParams (m l K N : ℕ) (q : RowOrdinalQuery) : (ℕ × ℕ) × ℕ :=
  ((descriptorCandidateCount m l K N (groups q.budget) q.group, q.ordinal), q.bit)

private theorem ordinalParams_space (m l K N : ℕ) :
    ComputableInSpace (ordinalParams m l K N) encRowOrdinalQuery CandidateRow.encKeptBit
      fun q => (encRowOrdinalQuery q).length := by
  let base := budget_id (enc := encRowOrdinalQuery) (BigOLe.refl _)
  exact budget_prod
    (budget_ordinalBound m l K N (encRowOrdinalQuery_budget_budget base)
      (encRowOrdinalQuery_group_budget base) (encRowOrdinalQuery_ordinal_budget base))
    (encRowOrdinalQuery_bit_budget base)

/-- Reconstructed parameters for visiting a kept position in the list produced by a group. -/
structure KeptVisitInput where
  /-- The table budget. -/
  budget : ℕ
  /-- The group that produced the list. -/
  producingGroup : ℕ
  /-- The zero-based ordinal among kept candidates. -/
  ordinal : ℕ

/-- Frame the unary table budget and binary producing group, then the binary retained ordinal. -/
enc_structure encKeptVisitInput : KeptVisitInput where
  budget : encUnary, producingGroup : encNat, ordinal : encNat

/-- The slack of the producing group selected by a kept-list request. -/
@[expose] def KeptVisitInput.slack (q : KeptVisitInput) : ℕ :=
  dyadicSlack (groups q.budget) q.producingGroup

theorem KeptVisitInput.slack_pos (q : KeptVisitInput) : 0 < q.slack :=
  dyadicSlack_pos _ _

theorem KeptVisitInput.slack_space :
    ComputableInSpace KeptVisitInput.slack encKeptVisitInput encNat
      fun q => (encKeptVisitInput q).length := by
  have h := budget_id (enc := encKeptVisitInput) (.refl _)
  exact budget_groupSlack (budget_unaryToNat (encKeptVisitInput_budget_budget h))
    (encKeptVisitInput_producingGroup_budget h)

private def keptVisitParams (m l K N : ℕ) (q : KeptVisitInput) : ℕ × ℕ :=
  (descriptorCandidateCount m l K N (groups q.budget) q.producingGroup, q.ordinal)

private theorem keptVisitParams_space (m l K N : ℕ) :
    ComputableInSpace (keptVisitParams m l K N) encKeptVisitInput Proc.encBoundPos
      fun q => (encKeptVisitInput q).length := by
  let base := budget_id (enc := encKeptVisitInput) (BigOLe.refl _)
  exact budget_ordinalBound m l K N (encKeptVisitInput_budget_budget base)
    (encKeptVisitInput_producingGroup_budget base) (encKeptVisitInput_ordinal_budget base)

/-- Check the group and candidate bounds before starting a retention or representative scan. -/
def KeptVisitInput.validCandidate (m l K N : ℕ) (q : KeptVisitInput) : Bool :=
  decide (q.producingGroup < groups q.budget) &&
    decide (q.ordinal < descriptorCandidateCount m l K N (groups q.budget) q.producingGroup)

theorem KeptVisitInput.validCandidate_iff (m l K N : ℕ) (q : KeptVisitInput) :
    q.validCandidate m l K N = true ↔ q.producingGroup < groups q.budget ∧
      q.ordinal < descriptorCandidateCount m l K N (groups q.budget) q.producingGroup := by
  simp [validCandidate]

theorem KeptVisitInput.validCandidate_space (m l K N : ℕ) :
    ComputableInSpace (KeptVisitInput.validCandidate m l K N) encKeptVisitInput encBool
      fun q => (encKeptVisitInput q).length := by
  have h := budget_id (enc := encKeptVisitInput) (.refl _)
  have hclock := budget_unaryToNat (encKeptVisitInput_budget_budget h)
  have hgroup := budget_natLt (encKeptVisitInput_producingGroup_budget h) (budget_groupCount hclock)
  have hpair := keptVisitParams_space m l K N
  exact budget_boolAnd hgroup (budget_natLt hpair.snd' hpair.fst')

/-- Find the producing group's candidate index at a kept ordinal. A request is either a retention
test for a binary index or `none` for a no-op. The answer is local to the producing group. -/
noncomputable def descriptorKeptIndexProc (m l K N : ℕ) :
    Proc encKeptVisitInput (encOption encNat) encBool (encOption encNat) :=
  (CandidateRow.keptProc none someOrdinal_space).comap
    (keptVisitParams m l K N) (keptVisitParams_space m l K N)

open Classical in
/-- The scan returns the matching candidate index and restores the shared state. -/
theorem run_descriptorKeptIndexProc {S : Type} (m l K N : ℕ) (q : KeptVisitInput)
    (oracle : Option ℕ → S → Bool × S) (s : S) (retained : ℕ → Bool)
    (hnoop : (oracle none s).2 = s)
    (hkeep : ∀ i < descriptorCandidateCount m l K N (groups q.budget) q.producingGroup,
      oracle (some i) s = (retained i, s)) :
    let bound := descriptorCandidateCount m l K N (groups q.budget) q.producingGroup
    ((descriptorKeptIndexProc m l K N).script q).run oracle s =
      (nthCand bound (fun i => retained i = true) q.ordinal, s) := by
  rw [descriptorKeptIndexProc, Proc.script_comap]
  exact CandidateRow.run_keptProc none someOrdinal_space _ q.ordinal retained hnoop hkeep

/-- A returned candidate index is in range even when the retention replies are arbitrary. -/
theorem lt_of_res_descriptorKeptIndexProc {m l K N : ℕ} {q : KeptVisitInput} {i : ℕ}
    (h : (descriptorKeptIndexProc m l K N).Res q (some i)) :
    i < descriptorCandidateCount m l K N (groups q.budget) q.producingGroup :=
  CandidateRow.lt_of_res_keptProc none someOrdinal_space h

/-- A waiting index scan uses a no-op or an in-range retention request. Its saved frame,
encoded request and delimiter take space linear in the producing group's slack. -/
theorem descriptorKeptIndexProc_saves (m l K N : ℕ) :
    ∃ C : ℕ, ∀ {q : KeptVisitInput} {z : (descriptorKeptIndexProc m l K N).Z}
      {r : Option ℕ}, q.producingGroup < groups q.budget →
      (descriptorKeptIndexProc m l K N).Saves q z r →
      (r = none ∨ ∃ i < descriptorCandidateCount m l K N (groups q.budget) q.producingGroup,
        r = some i) ∧
      ((descriptorKeptIndexProc m l K N).enc z).length + (encOption encNat r).length + 1 ≤
        C * dyadicSlack (groups q.budget) q.producingGroup := by
  obtain ⟨C, hC⟩ := length_encNat_le_of_le_descriptorCandidateCount m l K N
  refine ⟨15 * C + 22, fun {q z r} hq hz => ?_⟩
  let bound := descriptorCandidateCount m l K N (groups q.budget) q.producingGroup
  let d := dyadicSlack (groups q.budget) q.producingGroup
  obtain ⟨hr, hframe⟩ := CandidateRow.saves_keptProc none someOrdinal_space
    (N := bound) (o := q.ordinal) hz
  change ((descriptorKeptIndexProc m l K N).enc z).length ≤ _ at hframe
  have hreq : (encOption encNat r).length ≤ (encNat bound).length + 1 := by
    rcases hr with rfl | ⟨i, hi, rfl⟩
    · simp
    · exact Nat.succ_le_succ (length_encNat_mono hi.le)
  have hlen : (encNat bound).length ≤ C * d := hC hq le_rfl
  have hd : 0 < d := dyadicSlack_pos _ _
  refine ⟨hr, ?_⟩
  change _ ≤ (15 * C + 22) * d
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-- Recover a raw candidate's ordinal in the produced list. Here the input index is raw.
Invalid groups, out-of-range candidates, and rejected candidates return no ordinal. -/
noncomputable def descriptorKeptOrdinalProc (m l K N : ℕ) :
    Proc encKeptVisitInput (encOption encNat) encBool (encOption encNat) :=
  let p := Proc.ordinalProc someOrdinal_space id (budget_id (.refl _))
  (p.comap KeptVisitInput.ordinal (encKeptVisitInput_ordinal_budget (budget_id (.refl _)))).guard
    none (KeptVisitInput.validCandidate_space m l K N)

/-- The inverse scan reads only the current group's tests and restores the cursor. -/
theorem run_descriptorKeptOrdinalProc {S : Type} (m l K N : ℕ) (q : KeptVisitInput)
    (oracle : Option ℕ → S → Bool × S) (s : S) (retained : ℕ → Bool)
    (hnoop : (oracle none s).2 = s)
    (hkeep : ∀ i < descriptorCandidateCount m l K N (groups q.budget) q.producingGroup,
      oracle (some i) s = (retained i, s)) :
    ((descriptorKeptOrdinalProc m l K N).script q).run oracle s =
      (if q.validCandidate m l K N then Proc.trueOrdinal retained q.ordinal else none, s) := by
  rw [descriptorKeptOrdinalProc, Proc.run_guard]
  by_cases h : q.validCandidate m l K N
  · rw [ite_eq_left h, ite_eq_left h, Proc.script_comap]
    exact Proc.run_ordinalProc someOrdinal_space id _
      (fun i hi => hkeep i (hi.trans_lt ((q.validCandidate_iff m l K N).mp h).2)) hnoop
  · rw [ite_eq_right h, ite_eq_right h]

/-- The inverse uses a no-op or a valid retention request. Its saved frame, request and
delimiter fit the producing group's slack. -/
theorem descriptorKeptOrdinalProc_saves (m l K N : ℕ) :
    ∃ C : ℕ, ∀ {q : KeptVisitInput} {z : (descriptorKeptOrdinalProc m l K N).Z}
      {r : Option ℕ}, (descriptorKeptOrdinalProc m l K N).Saves q z r →
      (r = none ∨ ∃ i < descriptorCandidateCount m l K N (groups q.budget) q.producingGroup,
        r = some i) ∧
      ((descriptorKeptOrdinalProc m l K N).enc z).length + (encOption encNat r).length + 1 ≤
        C * q.slack := by
  obtain ⟨C, hC⟩ := length_encNat_le_of_le_descriptorCandidateCount m l K N
  refine ⟨15 * C + 23, fun {q z r} hs => ?_⟩
  let p := Proc.ordinalProc someOrdinal_space id (budget_id (.refl _))
  by_cases h : q.validCandidate m l K N
  · have hs' : p.Saves q.ordinal z r := by
      change (if q.validCandidate m l K N then p.Saves q.ordinal z r else False) at hs
      rwa [ite_eq_left h] at hs
    obtain ⟨hg, hi⟩ := (q.validCandidate_iff m l K N).mp h
    obtain ⟨hr, hframe⟩ := Proc.length_ordinalProc_le someOrdinal_space id _ hs'
    change ((descriptorKeptOrdinalProc m l K N).enc z).length ≤ _ at hframe
    have hreq : (encOption encNat r).length ≤ (encNat q.ordinal).length + 1 := by
      rcases hr with rfl | ⟨i, hi, rfl⟩
      · simp
      · exact Nat.succ_le_succ (length_encNat_mono hi)
    have hlen : (encNat q.ordinal).length ≤ C * q.slack := hC hg hi.le
    have hd := q.slack_pos
    refine ⟨hr.imp_right (fun ⟨i, hle, he⟩ => ⟨i, hle.trans_lt hi, he⟩), ?_⟩
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  · simp [descriptorKeptOrdinalProc, Proc.guard, h] at hs

/-- A presence bit, then a tag and binary ordinal of the preceding list or binary index of
an immediate descriptor. -/
abbrev encKeptRoute : Option (ℕ ⊕ ℕ) ↪ List Bool := encOption (encSum encNat encNat)

private def keptRoute (K : ℕ) (x : KeptVisitInput × Option ℕ) : Option (ℕ ⊕ ℕ) :=
  x.2.map (descriptorCandidateRoute K (groups x.1.budget) x.1.producingGroup)

private theorem budget_candidateRoute (K : ℕ) {α : Type} {enc : α ↪ List Bool} {B : α → ℕ}
    {q : α → KeptVisitInput} {i : α → ℕ}
    (hq : ComputableInSpace q enc encKeptVisitInput B)
    (hi : ComputableInSpace i enc encNat B) :
    ComputableInSpace (fun x => descriptorCandidateRoute K (groups (q x).budget)
      (q x).producingGroup (i x)) enc (encSum encNat encNat) B :=
  let hb := encKeptVisitInput_budget_budget hq
  budget_descriptorCandidateRoute K (budget_groupCount (budget_unaryToNat hb))
    (encKeptVisitInput_producingGroup_budget hq) hi (slack_le_unary_budget hb)

private theorem keptRoute_space (K : ℕ) :
    ComputableInSpace (keptRoute K)
      (encPair encKeptVisitInput (encOption encNat)) encKeptRoute
      fun x => (encPair encKeptVisitInput (encOption encNat) x).length := by
  have hp := fst encKeptVisitInput encNat
  have hi := snd encKeptVisitInput encNat
  exact (optionElimSnd (budget_const none)
    (budget_optionSome (budget_candidateRoute K hp hi))).of_enc_eq
    fun ⟨_, r⟩ => by cases r <;> rfl

/-- Dispatch a valid candidate to its immediately preceding list or its local descriptor.
The common presence and catalytic reply passes back unchanged. Neither the source cursor
nor the row registers are saved across the call. -/
noncomputable def descriptorCandidateRouteProc (m l K N : ℕ) :
    Proc encKeptVisitInput (encSum encNat encNat) encCandidateEqAnswer encCandidateEqAnswer :=
  let h := budget_id (enc := encKeptVisitInput) (.refl _)
  let k : Proc encKeptVisitInput (encSum encNat encNat) encCandidateEqAnswer
      encCandidateEqAnswer :=
    Proc.ask (fun q => descriptorCandidateRoute K (groups q.budget) q.producingGroup q.ordinal)
      Prod.snd
      (budget_candidateRoute K h (encKeptVisitInput_ordinal_budget h))
      (snd encKeptVisitInput encCandidateEqAnswer)
  k.guard (false, 0) (KeptVisitInput.validCandidate_space m l K N)

/-- An invalid candidate makes no route request. A valid candidate runs exactly one
selected visit and returns that visit's result. -/
theorem run_descriptorCandidateRouteProc {S : Type} (m l K N : ℕ) (q : KeptVisitInput)
    (read : (ℕ ⊕ ℕ) → S → (Bool × ZMod 2) × S) (s : S) :
    ((descriptorCandidateRouteProc m l K N).script q).run read s =
      if q.validCandidate m l K N then
        read (descriptorCandidateRoute K (groups q.budget) q.producingGroup q.ordinal) s
      else ((false, 0), s) := by
  rw [descriptorCandidateRouteProc, Proc.run_guard]
  split
  · rw [Proc.run_ask]
  · rfl

private theorem candidateRoute_bounds {m l K N M j i : ℕ}
    (hi : i < descriptorCandidateCount m l K N (groups M) j) :
    (descriptorCandidateRoute K (groups M) j i).elim
      (fun r => 0 < j ∧ r < CandidateRow.oldLen (compatibleCapacity K (groups M)) j)
      (fun r => r < descCount m l N (dyadicSlack (groups M) j)) := by
  let old := CandidateRow.oldLen (compatibleCapacity K (groups M)) j
  change (if i < old then Sum.inl i else Sum.inr (i - old)).elim _ _
  split
  · rename_i h
    refine ⟨Nat.pos_of_ne_zero fun hz => ?_, h⟩
    have hzero : old = 0 := by simp [old, hz, CandidateRow.oldLen]
    omega
  · change i - old < descCount m l N (dyadicSlack (groups M) j)
    change i < old + _ at hi
    omega

private theorem candidateRoute_length_le {m l K N M j : ℕ} {r : ℕ ⊕ ℕ}
    (h : r.elim (fun i => 0 < j ∧ i < CandidateRow.oldLen (compatibleCapacity K (groups M)) j)
      (fun i => i < descCount m l N (dyadicSlack (groups M) j))) :
    (encSum encNat encNat r).length ≤
      (encNat (descriptorCandidateCount m l K N (groups M) j)).length + 1 := by
  unfold descriptorCandidateCount
  cases r with
  | inl i =>
    simp only [encSum_inl, List.length_cons]
    exact Nat.succ_le_succ (length_encNat_mono (h.2.le.trans (Nat.le_add_right ..)))
  | inr i =>
    simp only [encSum_inr, List.length_cons]
    exact Nat.succ_le_succ (length_encNat_mono (h.le.trans (Nat.le_add_left ..)))

/-- The guarded dispatcher saves exactly the route computed from the current raw index. -/
theorem descriptorCandidateRouteProc_saves_iff (m l K N : ℕ) {q : KeptVisitInput}
    {z : (descriptorCandidateRouteProc m l K N).Z} {r : ℕ ⊕ ℕ} :
    (descriptorCandidateRouteProc m l K N).Saves q z r ↔
      q.validCandidate m l K N = true ∧
        r = descriptorCandidateRoute K (groups q.budget) q.producingGroup q.ordinal := by
  change (if q.validCandidate m l K N then
    r = descriptorCandidateRoute K (groups q.budget) q.producingGroup q.ordinal else False) ↔ _
  cases q.validCandidate m l K N <;> simp

/-- The selected earlier list is strictly earlier and the selected descriptor is in range.
The route, empty frame and delimiter fit in the producing group's slack. -/
theorem descriptorCandidateRouteProc_saves (m l K N : ℕ) :
    ∃ C : ℕ, ∀ {q : KeptVisitInput} {z : (descriptorCandidateRouteProc m l K N).Z}
      {r : ℕ ⊕ ℕ}, (descriptorCandidateRouteProc m l K N).Saves q z r →
      r.elim (fun i => 0 < q.producingGroup ∧
          i < CandidateRow.oldLen (compatibleCapacity K (groups q.budget)) q.producingGroup)
        (fun i => i < descCount m l N q.slack) ∧
      ((descriptorCandidateRouteProc m l K N).enc z).length + (encSum encNat encNat r).length +
        1 ≤ C * q.slack := by
  obtain ⟨C, hC⟩ := length_encNat_le_of_le_descriptorCandidateCount m l K N
  refine ⟨C + 2, fun {q z r} h => ?_⟩
  obtain ⟨hv, rfl⟩ := (descriptorCandidateRouteProc_saves_iff m l K N).mp h
  obtain ⟨hg, hi⟩ := (q.validCandidate_iff m l K N).mp hv
  have hb := candidateRoute_bounds hi
  refine ⟨hb, ?_⟩
  have hroute := candidateRoute_length_le (M := q.budget) hb
  have hlen : (encNat (descriptorCandidateCount m l K N (groups q.budget)
      q.producingGroup)).length ≤ C * q.slack := hC hg le_rfl
  have htags := Nat.le_mul_of_pos_right 2 q.slack_pos
  change 0 + (encSum encNat encNat _).length + 1 ≤ (C + 2) * q.slack
  rw [Nat.add_mul]
  omega

/-- Find the next step from a retained ordinal using just the current group's retention tests.
A missing ordinal has no next step. The result carries one local index, even when the endpoint
is eventually reached through several earlier lists. -/
noncomputable def descriptorKeptRouteProc (m l K N : ℕ) :
    Proc encKeptVisitInput (encOption encNat) encBool encKeptRoute :=
  (descriptorKeptIndexProc m l K N).map (keptRoute K) (keptRoute_space K)

open Classical in
/-- The routing scan restores the cursor and selects exactly the kept candidate of this group. -/
theorem run_descriptorKeptRouteProc {S : Type} (m l K N : ℕ) (q : KeptVisitInput)
    (oracle : Option ℕ → S → Bool × S) (s : S) (retained : ℕ → Bool)
    (hnoop : (oracle none s).2 = s)
    (hkeep : ∀ i < descriptorCandidateCount m l K N (groups q.budget) q.producingGroup,
      oracle (some i) s = (retained i, s)) :
    let g := groups q.budget
    let j := q.producingGroup
    let bound := descriptorCandidateCount m l K N g j
    ((descriptorKeptRouteProc m l K N).script q).run oracle s =
      ((nthCand bound (fun i => retained i = true) q.ordinal).map
        (descriptorCandidateRoute K g j), s) := by
  rw [descriptorKeptRouteProc, Proc.script_map, Script.run_bind,
    run_descriptorKeptIndexProc m l K N q oracle s retained hnoop hkeep]
  rfl

/-- Every reply from the routing scan is in range. An old reply uses a strictly earlier group,
and a new reply is a descriptor number below the bound of this group. -/
theorem descriptorKeptRouteProc_res {m l K N : ℕ} {q : KeptVisitInput} {r : ℕ ⊕ ℕ}
    (h : (descriptorKeptRouteProc m l K N).Res q (some r)) :
    let g := groups q.budget
    let j := q.producingGroup
    r.elim (fun i => 0 < j ∧ i < CandidateRow.oldLen (compatibleCapacity K g) j)
      (fun i => i < descCount m l N (dyadicSlack g j)) := by
  obtain ⟨_ | i, hi, he⟩ := h
  · cases he
  have hb := lt_of_res_descriptorKeptIndexProc (m := m) (l := l) (K := K) (N := N) (q := q) hi
  rw [show r = descriptorCandidateRoute K (groups q.budget) q.producingGroup i
    from Option.some.inj he]
  exact candidateRoute_bounds hb

/-- The routing scan suspends in the same frame as the index scan. Its output is decoded after
the last return, so no additional frame waits on the retention tests. -/
theorem descriptorKeptRouteProc_saves (m l K N : ℕ) :
    ∃ C : ℕ, ∀ {q : KeptVisitInput} {z : (descriptorKeptRouteProc m l K N).Z}
      {r : Option ℕ}, q.producingGroup < groups q.budget →
      (descriptorKeptRouteProc m l K N).Saves q z r →
      (r = none ∨ ∃ i < descriptorCandidateCount m l K N (groups q.budget) q.producingGroup,
        r = some i) ∧
      ((descriptorKeptRouteProc m l K N).enc z).length + (encOption encNat r).length + 1 ≤
        C * dyadicSlack (groups q.budget) q.producingGroup :=
  descriptorKeptIndexProc_saves m l K N

/-- A retention test or no-op on the left, or a request to move along the selected route on the
right. The request names only the immediate child. -/
abbrev encKeptMotionRequest : (Option ℕ ⊕ (ℕ ⊕ ℕ)) ↪ List Bool :=
  encSum (encOption encNat) (encSum encNat encNat)

private abbrev encKeptMotionStage := encPair encKeptVisitInput encKeptRoute

private noncomputable def keptMotionScan (m l K N : ℕ) :
    Proc encKeptVisitInput encKeptMotionRequest encBool encKeptRoute :=
  (descriptorKeptRouteProc m l K N).mapAsk (fun p => .inl p.2)
    (budget_sumInl (snd encKeptVisitInput (encOption encNat)))

private noncomputable def followKeptRoute :
    Proc encKeptMotionStage encKeptMotionRequest encBool encBool :=
  let route := snd encKeptVisitInput encKeptRoute
  (Proc.ask (fun p => .inr (p.2.getD (.inl 0))) Prod.snd
    (budget_sumInr (budget_optionGetD (.inl 0) route)) (snd encKeptMotionStage encBool)).guard
    false (budget_optionIsSome route)

/-- Select a retained candidate and delegate its terminal motion. A missing ordinal makes no
motion request. A successful child leaves the cursor at the endpoint without returning an
endpoint address or a concatenated reverse token. -/
noncomputable def descriptorKeptMotionProc (m l K N : ℕ) :
    Proc encKeptVisitInput encKeptMotionRequest encBool encBool :=
  (keptMotionScan m l K N).seq followKeptRoute (.inl none)

open Classical in
/-- Selection is restoring and only the selected immediate child can change the cursor. -/
theorem run_descriptorKeptMotionProc {S : Type} (m l K N : ℕ) (q : KeptVisitInput)
    (oracle : (Option ℕ ⊕ (ℕ ⊕ ℕ)) → S → Bool × S) (s : S) (retained : ℕ → Bool)
    (hnoop : (oracle (.inl none) s).2 = s)
    (hkeep : ∀ i < descriptorCandidateCount m l K N (groups q.budget) q.producingGroup,
      oracle (.inl (some i)) s = (retained i, s)) :
    let g := groups q.budget
    let j := q.producingGroup
    let selected := nthCand (descriptorCandidateCount m l K N g j)
      (fun i => retained i = true) q.ordinal
    ((descriptorKeptMotionProc m l K N).script q).run oracle s =
      selected.elim (false, s) (fun i => oracle (.inr (descriptorCandidateRoute K g j i)) s) := by
  dsimp only
  let selected := nthCand (descriptorCandidateCount m l K N (groups q.budget) q.producingGroup)
    (fun i => retained i = true) q.ordinal
  have hscan : ((keptMotionScan m l K N).script q).run oracle s =
      (selected.map (descriptorCandidateRoute K (groups q.budget) q.producingGroup), s) := by
    change (((descriptorKeptRouteProc m l K N).script q).mapAsk Sum.inl).run oracle s = _
    rw [Proc.run_mapAsk Sum.inl _ (oracle := fun r => oracle (.inl r)) (fun _ _ => rfl)]
    exact run_descriptorKeptRouteProc m l K N q _ s retained hnoop hkeep
  change ((descriptorKeptMotionProc m l K N).script q).run oracle s = selected.elim _ _
  rw [descriptorKeptMotionProc, Proc.script_seq, Proc.run_seqScript _ _ hscan hnoop]
  cases selected with
  | none => rfl
  | some i => rfl

private theorem keptRoute_length_le {m l K N : ℕ} {q : KeptVisitInput} {r : ℕ ⊕ ℕ}
    (h : (descriptorKeptRouteProc m l K N).Res q (some r)) :
    let bound := descriptorCandidateCount m l K N (groups q.budget) q.producingGroup
    (encSum encNat encNat r).length ≤ (encNat bound).length + 1 := by
  exact candidateRoute_length_le (M := q.budget) (descriptorKeptRouteProc_res h)

/-- Every suspension is an in-range retention test, a no-op, or one motion licensed by the
scan's result predicate. The frame, encoded request and delimiter are charged to this group's
slack, including the saved route when calling an earlier group. -/
theorem descriptorKeptMotionProc_saves (m l K N : ℕ) :
    ∃ C : ℕ, ∀ {q : KeptVisitInput} {z : (descriptorKeptMotionProc m l K N).Z}
      {r : Option ℕ ⊕ (ℕ ⊕ ℕ)}, q.producingGroup < groups q.budget →
      (descriptorKeptMotionProc m l K N).Saves q z r →
      (r = .inl none ∨
        (∃ i < descriptorCandidateCount m l K N (groups q.budget) q.producingGroup,
          r = .inl (some i)) ∨
        ∃ route, (descriptorKeptRouteProc m l K N).Res q (some route) ∧ r = .inr route) ∧
      ((descriptorKeptMotionProc m l K N).enc z).length + (encKeptMotionRequest r).length + 1 ≤
        C * dyadicSlack (groups q.budget) q.producingGroup := by
  obtain ⟨A, hA⟩ := descriptorKeptRouteProc_saves m l K N
  obtain ⟨B, hB⟩ := length_encNat_le_of_le_descriptorCandidateCount m l K N
  refine ⟨A + 3 * B + 12, fun {q z r} hq hs => ?_⟩
  let d := dyadicSlack (groups q.budget) q.producingGroup
  let bound := descriptorCandidateCount m l K N (groups q.budget) q.producingGroup
  have hd : 0 < d := dyadicSlack_pos _ _
  have hb : (encNat bound).length ≤ B * d := hB hq le_rfl
  suffices hh : ((r = .inl none ∨ (∃ i < bound, r = .inl (some i)) ∨
      ∃ route, (descriptorKeptRouteProc m l K N).Res q (some route) ∧ r = .inr route) ∧
      ((descriptorKeptMotionProc m l K N).enc z).length + (encKeptMotionRequest r).length + 1 ≤
        A * d + 3 * (B * d) + 12) by
    refine ⟨hh.1, hh.2.trans ?_⟩
    change _ ≤ (A + 3 * B + 12) * d
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
    omega
  rcases Proc.saves_seq hs with ⟨w, hw, hlen⟩ | ⟨selected, hr, hw⟩
  · obtain ⟨r', hreq, rfl⟩ := hw
    obtain ⟨hreq, hcost⟩ := hA hq hreq
    have hlen' : ((descriptorKeptMotionProc m l K N).enc z).length =
        ((descriptorKeptRouteProc m l K N).enc w).length + 1 := hlen
    have hr' : (encKeptMotionRequest (.inl r')).length = (encOption encNat r').length + 1 := rfl
    change _ ≤ A * d at hcost
    constructor
    · rcases hreq with rfl | ⟨i, hi, rfl⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨i, hi, rfl⟩)
    · change ((descriptorKeptMotionProc m l K N).enc z).length +
        (encKeptMotionRequest (.inl r')).length + 1 ≤ _
      omega
  · change (descriptorKeptRouteProc m l K N).Res q selected at hr
    have hselected : (encKeptRoute selected).length ≤ (encNat bound).length + 2 := by
      cases selected with
      | none => simp [encKeptRoute]
      | some route => exact Nat.succ_le_succ (keptRoute_length_le hr)
    rcases hw with ⟨rfl, hlen⟩ | ⟨w, hw, hlen⟩
    · change ((descriptorKeptMotionProc m l K N).enc z).length = _ at hlen
      have hlen' : (encKeptMotionRequest (.inl none)).length = 1 := rfl
      exact ⟨.inl rfl, by omega⟩
    · cases selected with
      | none => exact False.elim hw
      | some route =>
        have he : r = .inr route := hw
        rw [he]
        change ((descriptorKeptMotionProc m l K N).enc z).length = _ at hlen
        have hwlen : (followKeptRoute.enc w).length = 0 := rfl
        have hreq : (encKeptMotionRequest (.inr route)).length =
            (encKeptRoute (some route)).length := rfl
        exact ⟨.inr (.inr ⟨route, hr, rfl⟩), by omega⟩

/-- Reconstruct the child context from its caller and compact request. Preceding-list calls
decrement the producing group. Retention and immediate descriptor calls use the current group. -/
@[expose] def keptMotionContext (p : KeptVisitInput)
    (q : Option ℕ ⊕ (ℕ ⊕ ℕ)) : KeptVisitInput :=
  match q with
  | .inl r => ⟨p.budget, p.producingGroup, r.getD 0⟩
  | .inr (.inl i) => ⟨p.budget, p.producingGroup - 1, i⟩
  | .inr (.inr i) => ⟨p.budget, p.producingGroup, i⟩

/-- A raw candidate request changes only the ordinal of the current group. -/
theorem keptMotionContext_raw (p : KeptVisitInput) (index : ℕ) :
    keptMotionContext p (.inl (some index)) = {p with ordinal := index} := by
  simp [keptMotionContext]

/-- Moving within a kept row preserves its table budget. -/
@[simp] theorem keptMotionContext_budget (p : KeptVisitInput) (q : Option ℕ ⊕ (ℕ ⊕ ℕ)) :
    (keptMotionContext p q).budget = p.budget := by
  rcases q with q | q | q <;> rfl

/-- Only movement into a preceding list decrements the stored producing group. -/
theorem keptMotionContext_producingGroup (p : KeptVisitInput) (q : Option ℕ ⊕ (ℕ ⊕ ℕ)) :
    (keptMotionContext p q).producingGroup = match q with
      | .inr (.inl _) => p.producingGroup - 1
      | _ => p.producingGroup := by
  rcases q with _ | _ | _ <;> rfl

/-- Moving within a kept row preserves or decreases its producing group. -/
theorem keptMotionContext_group_le (p : KeptVisitInput) (q : Option ℕ ⊕ (ℕ ⊕ ℕ)) :
    (keptMotionContext p q).producingGroup ≤ p.producingGroup := by
  rcases q with q | q | q
  · exact le_rfl
  · exact Nat.sub_le _ _
  · exact le_rfl

/-- The context's ordinal is supplied entirely by the incoming kept request. -/
theorem keptMotionContext_ordinal_length_le (p : KeptVisitInput) (q : Option ℕ ⊕ (ℕ ⊕ ℕ)) :
    (encNat (keptMotionContext p q).ordinal).length ≤ (encKeptMotionRequest q).length := by
  have hzero : (encNat 0).length = 0 := rfl
  rcases q with (_ | i) | i | i
  all_goals
    simp only [keptMotionContext, encKeptMotionRequest, encSum_inl, encSum_inr,
      encOption_none, encOption_some, Option.getD_none, Option.getD_some,
      List.length_cons, List.length_nil, hzero]
    omega

/-- Reconstruction can regenerate the table budget and absolute group in scratch space. -/
theorem keptMotionContext_inSpace :
    ComputableInSpace (fun x => keptMotionContext x.1 x.2)
      (encPair encKeptVisitInput encKeptMotionRequest) encKeptVisitInput
      fun x => (encPair encKeptVisitInput encKeptMotionRequest x).length := by
  have hr := snd encKeptVisitInput (encOption encNat)
  have hp := fst encKeptVisitInput encNat
  have hb := encKeptVisitInput_budget_budget hp
  have hj := encKeptVisitInput_producingGroup_budget hp
  have hi := snd encKeptVisitInput encNat
  have hrp := fst encKeptVisitInput (encOption encNat)
  have hret := encKeptVisitInput_mk_budget (encKeptVisitInput_budget_budget hrp)
    (encKeptVisitInput_producingGroup_budget hrp) (budget_optionGetD 0 hr)
  have hprev := encKeptVisitInput_mk_budget hb (budget_natSub hj (budget_const 1)) hi
  have hnow := encKeptVisitInput_mk_budget hb hj hi
  exact (sumElimSnd hret (sumElimSnd hprev hnow)).of_enc_eq fun ⟨p, q⟩ => by
    rcases q with r | i | i <;> rfl

/-- Only a preceding-list request begins another terminal scan. The other requests are handled
by their own operations, so they have a later tier in the current group. -/
def keptMotionTier : (Option ℕ ⊕ (ℕ ⊕ ℕ)) → Fin 2
  | .inr (.inl _) => 0
  | _ => 1

/-- The saved motion calls spend one group's slack in the stack ranking. In particular a
preceding-list request never saturates at group zero on a certified suspension. -/
theorem descriptorKeptMotionProc_callRank {m l K N : ℕ} {p : KeptVisitInput}
    {z : (descriptorKeptMotionProc m l K N).Z} {q : Option ℕ ⊕ (ℕ ⊕ ℕ)}
    (hp : p.producingGroup < groups p.budget)
    (hs : (descriptorKeptMotionProc m l K N).Saves p z q) :
    let child := keptMotionContext p q
    let parentLevel : RowCallLevel 2 := ⟨p.budget, ⟨p.producingGroup, hp⟩, 0⟩
    ∃ hj : child.producingGroup < groups child.budget,
      parentLevel.slack + (RowCallLevel.rank
        ⟨child.budget, ⟨child.producingGroup, hj⟩, keptMotionTier q⟩) ≤ parentLevel.rank := by
  dsimp only
  have hf (r : Option ℕ ⊕ (ℕ ⊕ ℕ))
      (hj : (keptMotionContext p r).producingGroup < groups (keptMotionContext p r).budget)
      (hgroup : ((keptMotionContext p r).producingGroup = p.producingGroup ∧
        (0 : Fin 2) < keptMotionTier r) ∨
        (keptMotionContext p r).producingGroup + 1 = p.producingGroup)
      (hb : (keptMotionContext p r).budget = p.budget) :
      let level : RowCallLevel 2 := ⟨p.budget, ⟨p.producingGroup, hp⟩, 0⟩
      level.slack + (RowCallLevel.rank ⟨_, ⟨_, hj⟩, keptMotionTier r⟩) ≤ level.rank :=
    RowCallLevel.slack_add_rank_le
      (.inl ⟨hb, hgroup.imp_right fun h => Nat.lt_of_succ_le h.le⟩)
  rcases ((descriptorKeptMotionProc_saves m l K N).choose_spec hp hs).1 with
    rfl | ⟨i, -, rfl⟩ | ⟨route, hr, rfl⟩
  · exact ⟨hp, hf (.inl none) hp (.inl ⟨rfl, by decide⟩) rfl⟩
  · exact ⟨hp, hf (.inl (some i)) hp (.inl ⟨rfl, by change (0 : Fin 2) < 1; decide⟩) rfl⟩
  · cases route with
    | inr i =>
      have h : (0 : Fin 2) < 1 := by decide
      exact ⟨hp, hf (.inr (.inr i)) hp (.inl ⟨rfl, h⟩) rfl⟩
    | inl i =>
      have hpos : 0 < p.producingGroup := (descriptorKeptRouteProc_res hr).1
      have hj : (keptMotionContext p (.inr (.inl i))).producingGroup <
          groups (keptMotionContext p (.inr (.inl i))).budget := by
        change p.producingGroup - 1 < groups p.budget
        omega
      refine ⟨hj, hf (.inr (.inl i)) hj (.inr ?_) rfl⟩
      change p.producingGroup - 1 + 1 = p.producingGroup
      omega

/-- The reconstructed group context, framed before its incoming request. -/
abbrev encKeptMotionContext :=
  encPair encKeptVisitInput encKeptMotionRequest

private def motionStep (p : KeptVisitInput × (Option ℕ ⊕ (ℕ ⊕ ℕ)))
    (q : Option ℕ ⊕ (ℕ ⊕ ℕ)) :=
  (keptMotionContext p.1 q, q)

private theorem motionStep_space :
    ComputableInSpace (fun x => motionStep x.1 x.2)
      (encPair encKeptMotionContext encKeptMotionRequest) encKeptMotionContext
      fun x => (encPair encKeptMotionContext encKeptMotionRequest x).length :=
  let hr := snd encKeptMotionContext encKeptMotionRequest
  let hp := (fst encKeptMotionContext encKeptMotionRequest).fst'
  budget_prod (budget_comp_linear keptMotionContext_inSpace (budget_prod hp hr)) hr

private theorem motionStep_length (p : KeptVisitInput × (Option ℕ ⊕ (ℕ ⊕ ℕ)))
    (q : Option ℕ ⊕ (ℕ ⊕ ℕ)) :
    (encKeptMotionContext (motionStep p q)).length ≤
      (encKeptMotionContext p).length + 3 * ((encKeptMotionRequest q).length + 1) := by
  have hg := length_encNat_mono (Nat.sub_le p.1.producingGroup 1)
  have hzero : (encNat 0).length = 0 := rfl
  rcases q with (_ | i) | i | i
  all_goals
    simp only [encKeptMotionContext, motionStep, keptMotionContext, encKeptVisitInput_apply,
      encKeptMotionRequest, encSum_inl, encSum_inr, encOption_none, encOption_some,
      Option.getD_none, Option.getD_some, List.length_cons, List.length_nil, length_encPair]
    omega

/-- Preceding-list requests start the terminal procedure. Other requests go to leaves. -/
@[expose] def keptMotionKind : (Option ℕ ⊕ (ℕ ⊕ ℕ)) → Option Unit
  | .inr (.inl _) => some ()
  | _ => none

private noncomputable def motionStackProc (m l K N : ℕ) :
    Proc encKeptMotionContext encKeptMotionRequest encBool encBool :=
  (descriptorKeptMotionProc m l K N).comap Prod.fst
    (fst encKeptVisitInput encKeptMotionRequest)

private noncomputable abbrev encMotionStack (m l K N : ℕ) :=
  encPair encKeptMotionRequest
    (encList (encPair encKeptMotionRequest (encOption (encSigma (encFinite Unit)
      fun _ => (motionStackProc m l K N).enc))))

/-- The reconstructed motion context framed before the mutable shared state. -/
abbrev encKeptMotionLeaf {S : Type} (encS : S ↪ List Bool) :=
  encPair encKeptMotionContext encS

/-- Interpret earlier-list motions recursively on the shared procedure stack. Retention and
immediate descriptor requests have the supplied leaf interpreter. To begin in group `j`,
initialize the context with group `j + 1` and send a preceding-list request. -/
noncomputable def keptMotionSystem {α S : Type} (m l K N : ℕ)
    (encA : α ↪ List Bool) (encS : S ↪ List Bool)
    (init : α → KeptVisitInput)
    (hinit : ComputableInSpace init encA encKeptVisitInput fun a => Nat.log2 (encA a).length)
    (read : α → (KeptVisitInput × (Option ℕ ⊕ (ℕ ⊕ ℕ))) → S → Bool × S)
    (hread : ComputableInSpace (fun ((p, s), a) => read a p s)
      (encPair (encKeptMotionLeaf encS) encA) (encPair encBool encS)
      fun x => (encKeptMotionLeaf encS x.1).length + Nat.log2 (encA x.2).length) :
    ProcSystem encA encKeptMotionContext encKeptMotionRequest encBool encS := by
  let init' (a : α) : KeptVisitInput × (Option ℕ ⊕ (ℕ ⊕ ℕ)) := (init a, .inl none)
  have hpar := ProcSystem.reconstruct_space (encZ := encOption (encSigma (encFinite Unit)
    fun _ => (motionStackProc m l K N).enc))
    (budget_prod hinit (budget_const (encB := encKeptMotionRequest) (.inl none)))
    motionStep_space motionStep_length
  refine {
    κ := Unit
    finite := inferInstance
    kind := keptMotionKind
    proc := fun _ => (motionStackProc m l K N).raw
    par := ProcSystem.reconstruct init' motionStep
    leaf := fun ((regs, s), a) => read a (ProcSystem.reconstruct init' motionStep (regs, a)) s
    kind_space := ?_
    par_space := hpar
    leaf_space := ?_ }
  · refine (sumElim (encE := encOption (encFinite Unit))
      (budget_const (encIn := encOption encNat) none)
      (sumElim (budget_const (encIn := encNat) (some ())) (budget_const (encIn := encNat) none)))
      |>.of_enc_eq ?_
    rintro (r | i | i) <;> rfl
  · let encR := encMotionStack m l K N
    let encRegs := encPair encR encS
    have hregs := budget_registers (encR := encRegs) (encA := encA) (.refl _)
    have hprojection : ComputableInLogSpace (fun x => x.1.1) (encPair encRegs encA) encR :=
      (ComputableInLogSpace.fst encR encS).comp' (.fst encRegs encA)
    have hp := budget_subst hpar hprojection (.refl _) (.of_le fun x => by
      change (encR x.1.1).length + Nat.log2 (encA x.2).length ≤
        (encPair encR encS x.1).length + Nat.log2 (encA x.2).length
      have hlen : (encPair encR encS x.1).length =
          2 * (encR x.1.1).length + 1 + (encS x.1.2).length := length_encPair x.1
      omega)
    exact budget_let (S := fun a => Nat.log2 (encA a).length)
      (budget_prod hp hregs.snd') hread (.refl _) (.of_le fun _ => Nat.le_add_left _ _)

private theorem motionStep_slack (p : KeptVisitInput) (q : Option ℕ ⊕ (ℕ ⊕ ℕ)) :
    p.slack ≤ (keptMotionContext p q).slack := by
  rcases q with r | i | i
  · exact le_rfl
  · change 2 ^ (groups p.budget - (p.producingGroup + 1)) ≤
      2 ^ (groups p.budget - ((p.producingGroup - 1) + 1))
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact le_rfl

private def motionRank (p : KeptVisitInput × (Option ℕ ⊕ (ℕ ⊕ ℕ))) : ℕ :=
  if h : p.1.producingGroup < groups p.1.budget then
    (⟨p.1.budget, ⟨p.1.producingGroup, h⟩, keptMotionTier p.2⟩ : RowCallLevel 2).rank
  else 0

/-- The terminal stack has a linear frame allowance in the table budget, besides a bound on
the shared state. Each earlier-list call pays for its physical waiting frame from its rank drop.
The retention and immediate descriptor leaves preserve the supplied shared-state invariant. -/
noncomputable def keptMotionMeaning {α S : Type} (m l K N : ℕ)
    (encA : α ↪ List Bool) (encS : S ↪ List Bool)
    (init : α → KeptVisitInput)
    (hinit : ComputableInSpace init encA encKeptVisitInput fun a => Nat.log2 (encA a).length)
    (read : α → (KeptVisitInput × (Option ℕ ⊕ (ℕ ⊕ ℕ))) → S → Bool × S)
    (hread : ComputableInSpace (fun ((p, s), a) => read a p s)
      (encPair (encKeptMotionLeaf encS) encA) (encPair encBool encS)
      fun x => (encKeptMotionLeaf encS x.1).length + Nat.log2 (encA x.2).length)
    (a : α) (Inv : S → Prop) (V extra : ℕ) (hV : ∀ s, Inv s → (encS s).length ≤ V)
    (hInv : ∀ p s, keptMotionKind p.2 = none → Inv s → Inv (read a p s).2) :
    (keptMotionSystem m l K N encA encS init hinit read hread).Meaning a := by
  let P := keptMotionSystem m l K N encA encS init hinit read hread
  let M := (init a).budget
  let C := (descriptorKeptMotionProc_saves m l K N).choose + extra
  let D := 3 * C + 16
  have hC : (descriptorKeptMotionProc_saves m l K N).choose ≤ C := Nat.le_add_right ..
  have hstamp (q : Option ℕ ⊕ (ℕ ⊕ ℕ)) (l : List P.Frame) : (P.par ((q, l), a)).2 = q := rfl
  refine {
    step := motionStep
    kind := fun p => keptMotionKind p.2
    leaf := read a
    Legal := fun p => p.1.budget = M ∧ p.1.producingGroup < groups p.1.budget ∧
      (encKeptMotionRequest p.2).length ≤ C * p.1.slack
    rank := motionRank
    need := fun p => D * motionRank p
    Inv := Inv
    W := V + D * (M + 1)
    par_cons := ProcSystem.reconstruct_cons (fun b => (init b, .inl none)) motionStep a
    kind_eq := fun q l _ => congrArg keptMotionKind (hstamp q l).symm
    leaf_eq := fun _ _ _ _ _ _ => rfl
    leaf_inv := fun p s _ hk => hInv p s hk
    state_le := fun s hs => (hV s hs).trans (Nat.le_add_right _ _)
    entry_le := ?_
    call := ?_ }
  · intro q frames hlegal
    let p := (P.par ((q, frames), a)).1
    have hreq : (encKeptMotionRequest q).length ≤ C * p.slack :=
      (hstamp q frames) ▸ hlegal.2.2
    have hslack : p.slack ≤ M + 1 :=
      (show p.budget = M from hlegal.1) ▸ dyadicSlack_groups_le p.budget p.producingGroup
    have hscaled := Nat.mul_le_mul_left C hslack
    change (encPair encKeptMotionRequest (encOption P.encZ) (q, none)).length ≤ _
    simp only [length_encPair, encOption_none, List.length_nil]
    dsimp only [D]
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  · intro q frames k z r hlegal hk hz
    let p := (P.par ((q, frames), a)).1
    let child := keptMotionContext p r
    have hpM : p.budget = M := hlegal.1
    have hpG : p.producingGroup < groups p.budget := hlegal.2.1
    have hq : (encKeptMotionRequest q).length ≤ C * p.slack :=
      (hstamp q frames) ▸ hlegal.2.2
    have hqTier : keptMotionTier q = 0 := by
      change keptMotionKind q = some k at hk
      rcases q with _ | _ | _
      · cases hk
      · rfl
      · cases hk
    have hz' : (descriptorKeptMotionProc m l K N).Saves p z r := hz
    obtain ⟨hj, hrank⟩ := descriptorKeptMotionProc_callRank hpG hz'
    have hlocal : ((descriptorKeptMotionProc m l K N).enc z).length +
        (encKeptMotionRequest r).length + 1 ≤ C * p.slack :=
      ((descriptorKeptMotionProc_saves m l K N).choose_spec hpG hz').2.trans
        (Nat.mul_le_mul_right _ hC)
    have hreq : (encKeptMotionRequest r).length ≤ C * child.slack :=
      (show (encKeptMotionRequest r).length ≤ C * p.slack by omega).trans
        (Nat.mul_le_mul_left _ (motionStep_slack p r))
    have hbudget : child.budget = M := by
      rcases r with _ | _ | _ <;> exact hpM
    have hlink : p.slack + motionRank (child, r) ≤ motionRank (p, q) := by
      unfold motionRank
      rw [dite_eq_left hj, dite_eq_left hpG, hqTier]
      exact hrank
    have hpos : 0 < p.slack := dyadicSlack_pos _ _
    have hlt : motionRank (child, r) < motionRank (p, q) := by omega
    have htag : (encFinite Unit k).length ≤ 2 :=
      (length_encFinite_lt (α := Unit) k).le.trans (by simp)
    have hframe : (P.encFrame (q, some ⟨k, z⟩)).length + 1 ≤ D * p.slack := by
      rw [P.length_encFrame_some]
      change 2 * (encKeptMotionRequest q).length + 2 * (encFinite Unit k).length +
        ((descriptorKeptMotionProc m l K N).enc z).length + 3 + 1 ≤ _
      dsimp only [D]
      rw [Nat.add_mul, Nat.mul_assoc]
      have hmargin := Nat.le_mul_of_pos_right 16 hpos
      omega
    have hslack : p.slack ≤ M + 1 := hpM ▸ dyadicSlack_groups_le p.budget p.producingGroup
    have hW : (P.encFrame (q, some ⟨k, z⟩)).length ≤ V + D * (M + 1) :=
      (Nat.le_succ _).trans (hframe.trans ((Nat.mul_le_mul_left D hslack).trans
        (Nat.le_add_left _ _)))
    have hpay : (P.encFrame (q, some ⟨k, z⟩)).length + 1 + D * motionRank (child, r) ≤
        D * motionRank (p, q) := by
      calc
        _ ≤ D * p.slack + D * motionRank (child, r) := Nat.add_le_add_right hframe _
        _ = D * (p.slack + motionRank (child, r)) := (Nat.mul_add ..).symm
        _ ≤ _ := Nat.mul_le_mul_left _ hlink
    simpa only [motionStep, hstamp] using
      (show (child.budget = M ∧ child.producingGroup < groups child.budget ∧
        (encKeptMotionRequest r).length ≤ C * child.slack) ∧ _ from
        ⟨⟨hbudget, hj, hreq⟩, hlt, hW, hpay⟩)

open Classical in
/-- Given the endpoint semantics of the two kinds of child move, the terminal procedure visits
the position of the retained ordinal. It tests retention at the unchanged source. -/
theorem run_descriptorKeptMotionProc_pos {ι S : Type} {s : Finset ι}
    {Δ : ℕ → ι → Fin 2 → ℝ} (X : CandidateRow s Δ) (m l K N : ℕ) (q : KeptVisitInput)
    (oracle : (Option ℕ ⊕ (ℕ ⊕ ℕ)) → S → Bool × S) (source : S) (arrive : ι → S)
    (hnoop : (oracle (.inl none) source).2 = source) :
    let g := groups q.budget
    let j := q.producingGroup
    let n := compatibleCapacity K g
    let answer := fun o : Option ι => o.elim (false, source) fun y => (true, arrive y)
    X.terms j = descCount m l N (dyadicSlack g j) →
    (∀ i < X.count n j, oracle (.inl (some i)) source = (X.keep j i, source)) →
    (∀ i < X.count n j, X.keep j i = true → IsRep (X.cand n j) i) →
    (∀ i < CandidateRow.oldLen n j, oracle (.inr (.inl i)) source = answer (X.pos n j i)) →
    (∀ i < X.terms j, oracle (.inr (.inr i)) source = answer (X.term j i)) →
    ((descriptorKeptMotionProc m l K N).script q).run oracle source =
      answer (X.pos n (j + 1) q.ordinal) := by
  dsimp only
  intro hterms hkeep hrep hprev hnext
  let g := groups q.budget
  let j := q.producingGroup
  let n := compatibleCapacity K g
  let old := CandidateRow.oldLen n j
  have hcount : X.count n j = descriptorCandidateCount m l K N g j := by
    rw [CandidateRow.count_eq, descriptorCandidateCount, hterms]
  have hmotion := run_descriptorKeptMotionProc m l K N q oracle source (X.keep j) hnoop
    (fun i hi => hkeep i (hcount.symm ▸ hi))
  dsimp only at hmotion
  rw [hmotion, ← hcount, CandidateRow.pos_succ]
  cases he : nthCand (X.count n j) (fun i => X.keep j i = true) q.ordinal with
  | none => rfl
  | some i =>
    obtain ⟨hi, hk⟩ := nthCand_spec he
    have hr := hrep i hi hk
    change oracle (.inr (descriptorCandidateRoute K g j i)) source =
      (X.repPos n j i).elim _ _
    rw [CandidateRow.repPos, ite_eq_left hr]
    by_cases h : i < old
    · dsimp only [old, n, j, g] at h ⊢
      simpa only [descriptorCandidateRoute, CandidateRow.cand, candPos, h, ↓reduceIte]
        using hprev i h
    · have hlt : i - old < X.terms j := by
        rw [CandidateRow.count_eq] at hi
        change i < old + X.terms j at hi
        omega
      dsimp only [old, n, j, g] at h ⊢
      simpa only [descriptorCandidateRoute, CandidateRow.cand, candPos, h, ↓reduceIte]
        using hnext (i - old) hlt

private def ordinalMotionReply {S : Type} (retain : ℕ → S → Bool)
    (prior immediate : ℕ → S → Bool × S) :
    (Option ℕ ⊕ (ℕ ⊕ ℕ)) → S → Bool × S
  | .inl none, cursor => (false, cursor)
  | .inl (some i), cursor => (retain i cursor, cursor)
  | .inr (.inl i), cursor => prior i cursor
  | .inr (.inr i), cursor => immediate i cursor

/-- Follow a retained ordinal to its terminal cursor. An old candidate delegates to the preceding
list, and an immediate candidate delegates to its descriptor. An empty list cannot move. -/
noncomputable def descriptorOrdinalMotion {S : Type} (m l K N M : ℕ)
    (retain : ℕ → ℕ → S → Bool) (immediate : ℕ → ℕ → S → Bool × S) :
    ℕ → ℕ → S → Bool × S
  | 0, _, s => (false, s)
  | j + 1, ordinal, s =>
    ((descriptorKeptMotionProc m l K N).script ⟨M, j, ordinal⟩).run
      (ordinalMotionReply (retain j)
        (descriptorOrdinalMotion m l K N M retain immediate j) (immediate j)) s

private def motionRetention {S : Type}
    (read : (KeptVisitInput × (Option ℕ ⊕ (ℕ ⊕ ℕ))) → S → Bool × S) (M j i : ℕ)
    (s : S) : Bool :=
  (read (⟨M, j, i⟩, .inl (some i)) s).1

private def motionImmediate {S : Type}
    (read : (KeptVisitInput × (Option ℕ ⊕ (ℕ ⊕ ℕ))) → S → Bool × S) (M j i : ℕ)
    (s : S) : Bool × S :=
  read (⟨M, j, i⟩, .inr (.inr i)) s

private noncomputable def motionModel {S : Type} (m l K N : ℕ)
    (read : (KeptVisitInput × (Option ℕ ⊕ (ℕ ⊕ ℕ))) → S → Bool × S)
    (p : KeptVisitInput × (Option ℕ ⊕ (ℕ ⊕ ℕ))) (s : S) : Bool × S :=
  match p.2 with
  | .inr (.inl _) =>
    descriptorOrdinalMotion m l K N p.1.budget (motionRetention read p.1.budget)
      (motionImmediate read p.1.budget) (p.1.producingGroup + 1) p.1.ordinal s
  | _ => read p s

private theorem motionModel_leaf {S : Type} (m l K N : ℕ)
    (read : (KeptVisitInput × (Option ℕ ⊕ (ℕ ⊕ ℕ))) → S → Bool × S)
    (p : KeptVisitInput × (Option ℕ ⊕ (ℕ ⊕ ℕ))) (s : S)
    (h : keptMotionKind p.2 = none) : read p s = motionModel m l K N read p s := by
  rcases p with ⟨p, r | i | i⟩
  · rfl
  · cases h
  · rfl

private theorem motionModel_runsTo {S : Type} (m l K N : ℕ)
    (read : (KeptVisitInput × (Option ℕ ⊕ (ℕ ⊕ ℕ))) → S → Bool × S)
    (hnoop : ∀ M j s, read (⟨M, j, 0⟩, .inl none) s = (false, s))
    (hkeep : ∀ M j i s, (read (⟨M, j, i⟩, .inl (some i)) s).2 = s)
    {p : KeptVisitInput × (Option ℕ ⊕ (ℕ ⊕ ℕ))} (s : S) {k : Unit}
    (hk : keptMotionKind p.2 = some k) (hp : p.1.producingGroup < groups p.1.budget) :
    (motionStackProc m l K N).raw.RunsTo p (fun q => motionModel m l K N read (motionStep p q))
      ((motionStackProc m l K N).start p, none) s (motionModel m l K N read p s) := by
  rcases p with ⟨c, r | i | i⟩
  · cases hk
  · let p : KeptVisitInput × (Option ℕ ⊕ (ℕ ⊕ ℕ)) := (c, .inr (.inl i))
    let M := c.budget
    let j := c.producingGroup
    let retain := motionRetention read M
    let immediate := motionImmediate read M
    let oracle := ordinalMotionReply (retain j)
      (descriptorOrdinalMotion m l K N M retain immediate j) (immediate j)
    have hr := (motionStackProc m l K N).runsTo_raw p oracle s
    have hv : ((motionStackProc m l K N).script p).run oracle s =
        motionModel m l K N read p s := by
      change _ = descriptorOrdinalMotion m l K N M retain immediate (j + 1) c.ordinal s
      rw [descriptorOrdinalMotion]
      rfl
    rw [hv] at hr
    refine (hr.congr (Inv := fun _ => True) ?_ trivial).1
    intro z q cursor hz _
    have hsave : (descriptorKeptMotionProc m l K N).Saves c z q := hz
    rcases ((descriptorKeptMotionProc_saves m l K N).choose_spec hp hsave).1 with
      rfl | ⟨i', -, rfl⟩ | ⟨route, hroute, rfl⟩
    · exact ⟨(hnoop M j cursor).symm, trivial⟩
    · have hrest := hkeep M j i' cursor
      exact ⟨Prod.ext rfl hrest.symm, trivial⟩
    · cases route with
      | inr i' => exact ⟨rfl, trivial⟩
      | inl i' =>
        have hpos : 0 < j := (descriptorKeptRouteProc_res hroute).1
        have hj : j - 1 + 1 = j := by omega
        refine ⟨?_, trivial⟩
        change descriptorOrdinalMotion m l K N M retain immediate j i' cursor =
          descriptorOrdinalMotion m l K N M retain immediate (j - 1 + 1) i' cursor
        rw [hj]
  · cases hk

/-- The shared evaluator implements recursive retained motion with space linear in the shared
state bound, the initializer's workspace and the logarithm of the input length. The initializer
gives the table budget, the number of the list to visit (one plus its producing group), and its
ordinal. The external reader supplies restoring retention tests and immediate descriptor moves. -/
theorem computableInSpace_descriptorOrdinalMotion {α S : Type} (m l K N : ℕ)
    (encA : α ↪ List Bool) (encS : S ↪ List Bool)
    (init : α → KeptVisitInput)
    (hinit : ComputableInSpace init encA encKeptVisitInput fun a => Nat.log2 (encA a).length)
    (hgroup : ∀ a, 0 < (init a).producingGroup ∧
      (init a).producingGroup ≤ groups (init a).budget)
    (extra : ℕ)
    (hrootCharge : ∀ a, (encKeptMotionRequest (.inr (.inl (init a).ordinal))).length ≤ extra)
    (read : α → (KeptVisitInput × (Option ℕ ⊕ (ℕ ⊕ ℕ))) → S → Bool × S)
    (hread : ComputableInSpace (fun ((p, s), a) => read a p s)
      (encPair (encKeptMotionLeaf encS) encA) (encPair encBool encS)
      fun x => (encKeptMotionLeaf encS x.1).length + Nat.log2 (encA x.2).length)
    (hnoop : ∀ a M j s, read a (⟨M, j, 0⟩, .inl none) s = (false, s))
    (hkeep : ∀ a M j i s, (read a (⟨M, j, i⟩, .inl (some i)) s).2 = s)
    (source : α → S) {B₀ V : α → ℕ}
    (hsource : ComputableInSpace source encA encS B₀)
    (Inv : α → S → Prop) (hsourceInv : ∀ a, Inv a (source a))
    (hV : ∀ a s, Inv a s → (encS s).length ≤ V a)
    (hInv : ∀ a p s, keptMotionKind p.2 = none → Inv a s → Inv a (read a p s).2) :
    ComputableInSpace (fun a =>
      let p := init a
      descriptorOrdinalMotion m l K N p.budget
        (fun j i s => (read a (⟨p.budget, j, i⟩, .inl (some i)) s).1)
        (fun j i s => read a (⟨p.budget, j, i⟩, .inr (.inr i)) s)
        p.producingGroup p.ordinal (source a))
      encA (encPair encBool encS) fun a => B₀ a + V a + Nat.log2 (encA a).length := by
  let P := keptMotionSystem m l K N encA encS init hinit read hread
  let X a := keptMotionMeaning m l K N encA encS init hinit read hread a (Inv a) (V a) extra
    (hV a) (hInv a)
  let root (a : α) : Option ℕ ⊕ (ℕ ⊕ ℕ) := .inr (.inl (init a).ordinal)
  let p a := P.par ((root a, []), a)
  have hroot (a : α) : p a = (keptMotionContext (init a) (root a), root a) := rfl
  have hlegal (a : α) : (X a).Legal (p a) := by
    obtain ⟨hpos, hj⟩ := hgroup a
    refine ⟨rfl, ?_, ?_⟩
    · change (init a).producingGroup - 1 < groups (init a).budget
      omega
    · exact (hrootCharge a).trans ((Nat.le_add_left _ _).trans
        (Nat.le_mul_of_pos_right _ (dyadicSlack_pos _ _)))
  have hcalls (a : α) := (X a).calls (fun c _ k _ s _ =>
    ⟨_, (motionStackProc m l K N).runsTo_raw c _ s⟩) (root a) [] (hlegal a) (hsourceInv a)
  have hmodel (a : α) :
      (X a).value (p a) (source a) = motionModel m l K N (read a) (p a) (source a) := by
    refine (X a).value_eq_of_spec ?_ ?_ ⟨hlegal a, root a, [], rfl⟩ (hsourceInv a)
    · intro c _ hk s _
      exact motionModel_leaf m l K N (read a) c s hk
    · intro c hc k hk s _
      exact motionModel_runsTo m l K N (read a) (hnoop a) (hkeep a) s hk hc.1.2.1
  let B a := B₀ a + V a + Nat.log2 (encA a).length
  have hbase : B₀ ≼ B := .of_le fun a => by dsimp [B]; omega
  have hstate : V ≼ B := .of_le fun a => by dsimp [B]; omega
  have hlog : (fun a => Nat.log2 (encA a).length) ≼ B := .of_le fun a => by dsimp [B]; omega
  have hrootSpace : ComputableInSpace root encA encKeptMotionRequest
      (fun a => Nat.log2 (encA a).length) :=
    budget_sumInr (budget_sumInl (encKeptVisitInput_ordinal_budget hinit))
  have hinput := budget_prod (hrootSpace.weaken hlog) (hsource.weaken hbase)
  have hspace := P.computableInSpace (b := 1) hinput (fun b => by cases b <;> decide) hcalls
  have hclock : (fun a => (init a).budget) ≼ B := by
    refine .trans ?_ hlog
    simpa only [encUnary_apply, List.length_replicate] using
      (encKeptVisitInput_budget_budget hinit).length_le
  let D := 3 * ((descriptorKeptMotionProc_saves m l K N).choose + extra) + 16
  have hclock' : (fun a => (init a).budget + 1) ≼ B := hclock.add (.const 1 _)
  have hframe : (fun a => (X a).W) ≼ B := hstate.add (hclock'.const_mul D)
  have hneed : (fun a => (X a).need (p a)) ≼ B := by
    refine .trans (.of_le fun a => ?_) (hclock'.const_mul (D * 6))
    change D * motionRank (p a) ≤ (D * 6) * ((init a).budget + 1)
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [hroot]
    unfold motionRank
    split
    · exact Nat.sub_le _ _
    · exact Nat.zero_le _
  refine (hspace.weaken ((((BigOLe.refl B).add hframe).add hneed).add hlog)).of_enc_eq ?_
  intro a
  apply congrArg (encPair encBool encS)
  symm
  change (X a).value (p a) (source a) = _
  rw [hmodel, hroot]
  have hj : (init a).producingGroup - 1 + 1 = (init a).producingGroup := by
    have := (hgroup a).1
    omega
  change descriptorOrdinalMotion m l K N (init a).budget
      (motionRetention (read a) (init a).budget) (motionImmediate (read a) (init a).budget)
      ((init a).producingGroup - 1 + 1) (init a).ordinal (source a) = _
  rw [hj]
  rfl

open Classical in
/-- The recursive terminal motion reaches the retained position of the requested list. Only
retention and immediate motion specifications from the groups producing that list are needed. -/
theorem descriptorOrdinalMotion_spec {ι S : Type} {s : Finset ι}
    {Δ : ℕ → ι → Fin 2 → ℝ} (X : CandidateRow s Δ) (m l K N M : ℕ)
    (retain : ℕ → ℕ → S → Bool) (immediate : ℕ → ℕ → S → Bool × S)
    (source : S) (arrive : ι → S) :
    let g := groups M
    let n := compatibleCapacity K g
    let answer := fun o : Option ι => o.elim (false, source) fun y => (true, arrive y)
    ∀ list ≤ g,
      (∀ j < list, X.terms j = descCount m l N (dyadicSlack g j)) →
      (∀ j < list, ∀ i < X.count n j, retain j i source = X.keep j i) →
      (∀ j < list, ∀ i < X.count n j, X.keep j i = true → IsRep (X.cand n j) i) →
      (∀ j < list, ∀ i < X.terms j, immediate j i source = answer (X.term j i)) →
      ∀ ordinal, descriptorOrdinalMotion m l K N M retain immediate list ordinal source =
        answer (X.pos n list ordinal) := by
  dsimp only
  intro list
  induction list with
  | zero =>
    intros
    rfl
  | succ j ih =>
    intro hj hterms hkeep hrep hnext ordinal
    have hlast := Nat.lt_succ_self j
    rw [descriptorOrdinalMotion]
    refine run_descriptorKeptMotionProc_pos X m l K N ⟨M, j, ordinal⟩ _ source arrive rfl
      (hterms j hlast) (fun i hi => ?_) (hrep j hlast) (fun i _ => ?_) (hnext j hlast)
    · exact congrArg (·, source) (hkeep j hlast i hi)
    · exact ih (Nat.le_of_succ_le hj) (fun r hr => hterms r (hr.trans hlast))
        (fun r hr => hkeep r (hr.trans hlast)) (fun r hr => hrep r (hr.trans hlast))
        (fun r hr => hnext r (hr.trans hlast)) i

/-- Visit a retained ordinal using the descriptor count of its producing group. -/
noncomputable def descriptorKeptVisitProc (m l K N : ℕ) :
    Proc encKeptVisitInput encKeptVisitRequest encCandidateEqAnswer encCandidateEqAnswer :=
  keptVisitProc.comap (keptVisitParams m l K N) (keptVisitParams_space m l K N)

open Classical in
/-- Visit just the candidate selected by the producing group's retention bits. -/
theorem run_descriptorKeptVisitSelection {S : Type} (m l K N : ℕ) (q : KeptVisitInput)
    (read : (Option ℕ ⊕ ℕ) → S → (Bool × ZMod 2) × S) (s : S) (keep : ℕ → Bool)
    (hn : (read (.inl none) s).2 = s)
    (hk : ∀ i < descriptorCandidateCount m l K N (groups q.budget) q.producingGroup,
      let ((kept, _), updated) := read (.inl (some i)) s
      (kept, updated) = (keep i, s)) :
    let bound := descriptorCandidateCount m l K N (groups q.budget) q.producingGroup
    ((descriptorKeptVisitProc m l K N).script q).run read s =
      (nthCand bound (fun i => keep i = true) q.ordinal).elim ((false, 0), s)
        (fun i => read (.inr i) s) :=
  run_keptVisitSelection _ _ _ _ _ hn hk

open Classical in
/-- The scan runs the action at the kept ordinal's row position, using the producing group's
retention and candidate requests. -/
theorem run_descriptorKeptVisitProc
    {HP : FourthRootHierarchyParams 16 1 16 32 8} {P N : ℕ} [Fact P.Prime] [NeZero N]
    {B : HierarchyBase HP} {E : ℕ → Estimates P HP} (ports : PortSystem B E N)
    (p : EstimatorParams) (τ : RowTask P HP) (σ : Environment P 3) (x : ZMod P)
    (retained : ℕ → ℕ → Bool) (K : ℕ) (q : KeptVisitInput)
    (hcover : ∀ {m}, m < q.budget → ports.CoversRowsAt m)
    {S : Type} (oracle : (Option ℕ ⊕ ℕ) → S → (Bool × ZMod 2) × S) (s : S)
    (action : ZMod P → S → (Bool × ZMod 2) × S)
    (hnoop : (oracle (.inl none) s).2 = s) :
    let n := compatibleCapacity K (groups q.budget)
    let X := descriptorCandidateRow ports p τ q.budget hcover σ x retained
    let j := q.producingGroup
    (∀ i < X.count n j,
      let ((kept, _), updated) := oracle (.inl (some i)) s
      (kept, updated) = (X.keep j i, s)) →
    (∀ i < X.count n j, X.keep j i = true → IsRep (X.cand n j) i) →
    (∀ i < X.count n j, X.keep j i = true →
      oracle (.inr i) s = (X.cand n j i).elim ((false, 0), s) (action · s)) →
    ((descriptorKeptVisitProc HP.m p.walk K N).script q).run oracle s =
      (X.pos n (j + 1) q.ordinal).elim ((false, 0), s) (action · s) := by
  dsimp only
  intro hk hr hv
  rw [descriptorKeptVisitProc, Proc.script_comap, keptVisitParams,
    ← descriptorCandidateRow_count ports p τ q.budget hcover σ x retained K q.producingGroup]
  exact run_keptVisitProc _ _ _ _ oracle s action hnoop hk hr hv

/-- The descriptor ordinal visit suspends only on candidate queries below its producing group's
bound. The saved frame and child request fit in that group's slack. -/
theorem descriptorKeptVisitProc_saves (m l K N : ℕ) :
    ∃ C : ℕ, ∀ {q : KeptVisitInput} {z : (descriptorKeptVisitProc m l K N).Z}
      {r : Option ℕ ⊕ ℕ}, q.producingGroup < groups q.budget →
      (descriptorKeptVisitProc m l K N).Saves q z r →
      (r = .inl none ∨ ∃ c < descriptorCandidateCount m l K N (groups q.budget) q.producingGroup,
        r = .inl (some c) ∨ r = .inr c) ∧
      ((descriptorKeptVisitProc m l K N).enc z).length + (encKeptVisitRequest r).length + 1 ≤
        C * dyadicSlack (groups q.budget) q.producingGroup := by
  obtain ⟨C, hC⟩ := length_encNat_le_of_le_descriptorCandidateCount m l K N
  refine ⟨15 * C + 24, fun {q z r} hq h => ?_⟩
  let bound := descriptorCandidateCount m l K N (groups q.budget) q.producingGroup
  let d := dyadicSlack (groups q.budget) q.producingGroup
  have hlen : (encNat bound).length ≤ C * d := hC hq le_rfl
  have hd : 0 < d := dyadicSlack_pos _ _
  obtain ⟨hr, hz⟩ := saves_keptVisitProc (bound := bound) (ordinal := q.ordinal) h
  refine ⟨hr, hz.trans ?_⟩
  change 15 * (encNat bound).length + 24 ≤ (15 * C + 24) * d
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-- Follow a kept ordinal through preceding groups until its descriptor is reached.
The current group's retention tests and its lower-table port visits supply the oracle answers. -/
noncomputable def descriptorOrdinalVisit {α : Type} {enc : α ↪ List Bool} {K : ℕ}
    (F : PairedTimeLayerFamily enc) (a : α) (p : EstimatorParams)
    (τ : RowTaskData concreteParams.m) (N M P capacity : ℕ) (σ : EnvData 3)
    (o : ℕ → DescriptorVisitOracle concreteParams.m K (ℕ × VertexMemory) (Bool × ZMod 2))
    (action : ℕ → ℕ × VertexMemory → (Bool × ZMod 2) × ℕ × VertexMemory)
    (retain : ℕ → ℕ → ℕ × VertexMemory → Bool × ℕ × VertexMemory) :
    ℕ → ℕ → ℕ × VertexMemory → (Bool × ZMod 2) × ℕ × VertexMemory
  | 0, _, s => ((false, 0), s)
  | j + 1, ordinal, s =>
    let scan := descriptorKeptVisitProc concreteParams.m p.walk capacity N
    (scan.script ⟨M, j, ordinal⟩).run (fun q state =>
      match q with
      | .inl none => ((false, 0), state)
      | .inl (some i) =>
        let (keep, state') := retain j i state
        ((keep, 0), state')
      | .inr i =>
        descriptorCandidateVisit (false, 0) F a p τ N M P capacity j i σ (o j) action
          (descriptorOrdinalVisit F a p τ N M P capacity σ o action retain j) state) s

open Classical in
/-- Visiting an ordinal executes the action at the row's mathematical kept position and
restores its source cursor. It needs retention and lower-port specifications only for
groups that precede the requested list. -/
theorem descriptorOrdinalVisit_spec {α : Type} {enc : α ↪ List Bool} {K P N : ℕ}
    [Fact P.Prime] [NeZero N] {F : PairedTimeLayerFamily enc} {a : α}
    {E : ℕ → Estimates P concreteParams}
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (τ : RowTask P concreteParams) (M capacity : ℕ)
    (hcover : ∀ {m}, m < M → Q.CoversRowsAt m)
    (σ : Environment P 3) (x : ZMod P) (keep : ℕ → ℕ → Bool)
    (o : ℕ → DescriptorVisitOracle concreteParams.m K (ℕ × VertexMemory) (Bool × ZMod 2))
    (act : ℕ → VertexMemory → (Bool × ZMod 2) × VertexMemory)
    (retain : ℕ → ℕ → ℕ × VertexMemory → Bool × ℕ × VertexMemory)
    (lookup : RowCallData concreteParams.m → ℕ → Option ℕ) :
    let n := compatibleCapacity capacity (groups M)
    let X := descriptorCandidateRow Q p τ M hcover σ x keep
    let atEndpoint y (s : ℕ × VertexMemory) :=
      let (reply, memory) := act y s.2
      (reply, s.1, memory)
    ∀ group ≤ groups M,
      (∀ j < group, (o j).cursor = Prod.fst) →
      (∀ j < group, (o j).Agrees lookup Prod.snd (false, 0) act) →
      (∀ j < group, Q.PositionReadAgrees M (dyadicSlack (groups M) j) lookup) →
      (∀ j < group, ∀ i < X.count n j, ∀ memory,
        retain j i (x.val, memory) = (X.keep j i, x.val, memory)) →
      (∀ j < group, ∀ i < X.count n j, X.keep j i = true → IsRep (X.cand n j) i) →
      ∀ ordinal memory,
        descriptorOrdinalVisit F a p (.ofTask τ) N M P capacity (ofEnv σ) o atEndpoint retain
          group ordinal (x.val, memory) =
          (X.pos n group ordinal).elim ((false, 0), x.val, memory)
            (fun y => atEndpoint y.val (x.val, memory)) := by
  let n := compatibleCapacity capacity (groups M)
  let X := descriptorCandidateRow Q p τ M hcover σ x keep
  let atEndpoint y (s : ℕ × VertexMemory) :=
    let (reply, memory) := act y s.2
    (reply, s.1, memory)
  dsimp only
  intro group
  induction group with
  | zero =>
    intros
    rfl
  | succ j ih =>
    intro hgroup hcur ho hlookup hk hr ordinal memory
    have hj : j < groups M := hgroup
    have hlast : j < j + 1 := Nat.lt_succ_self j
    rw [descriptorOrdinalVisit]
    refine run_descriptorKeptVisitProc Q p τ σ x keep capacity ⟨M, j, ordinal⟩ hcover
      _ (x.val, memory) (fun y => atEndpoint y.val) rfl ?_ (hr j hlast) ?_
    · intro i hi
      change ((retain j i (x.val, memory)).1, (retain j i (x.val, memory)).2) = _
      rw [hk j hlast i hi]
    · intro i _ _
      let prior := descriptorOrdinalVisit F a p (.ofTask τ) N M P capacity (ofEnv σ)
        o atEndpoint retain j
      have h := descriptorCandidateVisit_spec Q hP hbase p τ M capacity j i hcover σ x
        keep (false, 0) (o j) atEndpoint prior (x.val, memory) (by rw [hcur j hlast])
        lookup Prod.snd act (ho j hlast)
        (fun y s => by rw [hcur j hlast]; exact ⟨rfl, rfl⟩) (hlookup j hlast)
      have hprior : prior i (x.val, memory) =
          (X.pos n j i).elim ((false, 0), x.val, memory)
            (fun y => atEndpoint y.val (x.val, memory)) :=
        ih hj.le (fun k hk' => hcur k (hk'.trans hlast)) (fun k hk' => ho k (hk'.trans hlast))
          (fun k hk' => hlookup k (hk'.trans hlast)) (fun k hk' => hk k (hk'.trans hlast))
          (fun k hk' => hr k (hk'.trans hlast)) i memory
      dsimp only at h
      have hs := h (fun _ => by
        rw [hcur j hlast, hprior]
        change (_, _) = (X.pos n j i).elim ((false, 0), memory)
          (fun y => act y.val memory) ∧ _ = _
        cases X.pos n j i <;> exact ⟨rfl, rfl⟩)
      rw [hcur j hlast] at hs
      change descriptorCandidateVisit (false, 0) F a p (.ofTask τ) N M P capacity j i
        (ofEnv σ) (o j) atEndpoint prior (x.val, memory) =
        (X.cand n j i).elim ((false, 0), x.val, memory)
          (fun y => atEndpoint y.val (x.val, memory))
      generalize descriptorCandidateVisit (false, 0) F a p (.ofTask τ) N M P capacity j i
        (ofEnv σ) (o j) atEndpoint prior (x.val, memory) = result at hs ⊢
      obtain ⟨reply, cursor, updated⟩ := result
      change (reply, updated) =
        (X.cand n j i).elim ((false, 0), memory) (fun y => act y.val memory) ∧ cursor = x.val at hs
      cases hc : X.cand n j i <;> rw [hc] at hs
      all_goals
        have hreply := congrArg Prod.fst hs.1
        have hmemory := congrArg Prod.snd hs.1
        exact Prod.ext hreply (Prod.ext hs.2 hmemory)

private noncomputable def descriptorGroupVisit {α : Type} {enc : α ↪ List Bool} {K : ℕ}
    (F : PairedTimeLayerFamily enc) (a : α) (p : EstimatorParams)
    (τ : RowTaskData concreteParams.m) (N M P capacity group index : ℕ) (σ : EnvData 3)
    (w : VertexWidths) (action : CandidateEndpointAction)
    (o : ℕ → DescriptorVisitOracle concreteParams.m K (ℕ × VertexMemory) (Bool × ZMod 2))
    (retain : ℕ → ℕ → ℕ × VertexMemory → Bool × ℕ × VertexMemory)
    (s : ℕ × VertexMemory) : (Bool × ZMod 2) × ℕ × VertexMemory :=
  let atEndpoint := action.atEndpoint w
  let previous := descriptorOrdinalVisit F a p τ N M P capacity σ o atEndpoint retain
  descriptorCandidateVisit (false, 0) F a p τ N M P capacity group index σ (o group)
    atEndpoint (previous group) s

open Classical in
private theorem descriptorGroupVisit_spec {α : Type} {enc : α ↪ List Bool} {K P N : ℕ}
    [Fact P.Prime] [NeZero N] {F : PairedTimeLayerFamily enc} {a : α}
    {E : ℕ → Estimates P concreteParams}
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (τ : RowTask P concreteParams) (M capacity group index : ℕ)
    (hgroup : group ≤ groups M) (hcover : ∀ {m}, m < M → Q.CoversRowsAt m)
    (σ : Environment P 3) (x : ZMod P) (keep : ℕ → ℕ → Bool) (w : VertexWidths)
    (action : CandidateEndpointAction)
    (o : ℕ → DescriptorVisitOracle concreteParams.m K (ℕ × VertexMemory) (Bool × ZMod 2))
    (retain : ℕ → ℕ → ℕ × VertexMemory → Bool × ℕ × VertexMemory)
    (hcur : ∀ j ≤ group, (o j).cursor = Prod.fst)
    (lookup : RowCallData concreteParams.m → ℕ → Option ℕ)
    (ho : ∀ j ≤ group, (o j).Agrees lookup Prod.snd (false, 0) (action.runNative w))
    (hlookup : ∀ j ≤ group, Q.PositionReadAgrees M (dyadicSlack (groups M) j) lookup) :
    let c := compatibleCapacity capacity (groups M)
    let X := descriptorCandidateRow Q p τ M hcover σ x keep
    (∀ j < group, ∀ i < X.count c j, ∀ state,
      retain j i (x.val, state) = (X.keep j i, x.val, state)) →
    (∀ j < group, ∀ i < X.count c j, X.keep j i = true → IsRep (X.cand c j) i) →
    ∀ memory,
      let r := descriptorGroupVisit F a p (.ofTask τ) N M P capacity group index
        (ofEnv σ) w action o retain (x.val, memory)
      (r.1, r.2.2) = (X.cand c group index).elim ((false, 0), memory)
        (fun y => action.runNative w y.val memory) ∧ r.2.1 = x.val := by
  let c := compatibleCapacity capacity (groups M)
  let X := descriptorCandidateRow Q p τ M hcover σ x keep
  let run := action.runNative w
  let atEndpoint := action.atEndpoint w
  let previous := descriptorOrdinalVisit F a p (.ofTask τ) N M P capacity (ofEnv σ)
    o atEndpoint retain group
  dsimp only
  intro hkeep hrep memory
  have hact y (s : ℕ × VertexMemory) :
      let result := atEndpoint y s
      (result.1, result.2.2) = run y s.2 ∧
        (o group).cursor result.2 = (o group).cursor s := by
    rw [hcur group le_rfl]
    exact ⟨rfl, rfl⟩
  have h := descriptorCandidateVisit_spec Q hP hbase p τ M capacity group index hcover σ x keep
    (false, 0) (o group) atEndpoint previous (x.val, memory) (by rw [hcur group le_rfl])
    lookup Prod.snd run (ho group le_rfl) hact (hlookup group le_rfl)
  have hp : previous index (x.val, memory) =
      (X.pos c group index).elim ((false, 0), x.val, memory)
        (fun y => atEndpoint y.val (x.val, memory)) :=
    descriptorOrdinalVisit_spec Q hP hbase p τ M capacity hcover σ x keep o run
      retain lookup group hgroup (fun j hj => hcur j hj.le) (fun j hj => ho j hj.le)
      (fun j hj => hlookup j hj.le) hkeep hrep index memory
  dsimp only at h
  have hs := h (fun _ => by
    rw [hcur group le_rfl, hp]
    change (_, _) = (X.pos c group index).elim ((false, 0), memory)
      (fun y => run y.val memory) ∧ _ = _
    cases X.pos c group index <;> exact ⟨rfl, rfl⟩)
  rw [hcur group le_rfl] at hs
  exact hs

/-- Compare two candidates in one group. Every phase uses the same restoring candidate
visitor as the validity checks, with the phase's operation at the endpoint. -/
noncomputable def descriptorCandidateEq {α : Type} {enc : α ↪ List Bool} {K : ℕ}
    (F : PairedTimeLayerFamily enc) (a : α) (p : EstimatorParams)
    (τ : RowTaskData concreteParams.m) (N M P capacity group left right : ℕ) (σ : EnvData 3)
    (w : VertexWidths) (o : CandidateEndpointAction → ℕ →
      DescriptorVisitOracle concreteParams.m K (ℕ × VertexMemory) (Bool × ZMod 2))
    (retain : ℕ → ℕ → ℕ × VertexMemory → Bool × ℕ × VertexMemory)
    (x : ℕ) (memory : VertexMemory) : Bool × ℕ × VertexMemory :=
  (candidateEqProc.script ()).run (candidateEqOracle fun action side =>
    descriptorGroupVisit F a p τ N M P capacity group (bif side then right else left)
      σ w action (o action) retain) (x, memory)

open Classical in
/-- The comparison recognizes two present candidates with the same position and restores
the cursor and catalytic memory. The retention specifications cover strictly earlier
groups, so the comparison can be used to decide retention in the current group. -/
theorem descriptorCandidateEq_spec {α : Type} {enc : α ↪ List Bool} {K B n P N : ℕ}
    [Fact P.Prime] [NeZero N] {F : PairedTimeLayerFamily enc} {a : α}
    {E : ℕ → Estimates P concreteParams}
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P) (hwidth : P ≤ 2 ^ n)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (τ : RowTask P concreteParams) (M capacity group left right : ℕ)
    (hgroup : group < groups M) (hcover : ∀ {m}, m < M → Q.CoversRowsAt m)
    (σ : Environment P 3) (x : ZMod P) (keep : ℕ → ℕ → Bool)
    (o : CandidateEndpointAction → ℕ →
      DescriptorVisitOracle concreteParams.m K (ℕ × VertexMemory) (Bool × ZMod 2))
    (retain : ℕ → ℕ → ℕ × VertexMemory → Bool × ℕ × VertexMemory)
    (memory : VertexCatState B n)
    (hcur : ∀ action j, j ≤ group → (o action j).cursor = Prod.fst)
    (lookup : RowCallData concreteParams.m → ℕ → Option ℕ)
    (ho : ∀ action j, j ≤ group → (o action j).Agrees lookup Prod.snd (false, 0)
      (action.runNative (vertexWidths B n)))
    (hlookup : ∀ j ≤ group, Q.PositionReadAgrees M (dyadicSlack (groups M) j) lookup) :
    let c := compatibleCapacity capacity (groups M)
    let X := descriptorCandidateRow Q p τ M hcover σ x keep
    (∀ j < group, ∀ i < X.count c j, ∀ state,
      retain j i (x.val, state) = (X.keep j i, x.val, state)) →
    (∀ j < group, ∀ i < X.count c j, X.keep j i = true → IsRep (X.cand c j) i) →
    descriptorCandidateEq F a p (.ofTask τ) N M P capacity group left right (ofEnv σ)
      (vertexWidths B n) o retain x.val (.ofState memory) =
      (decide (X.cand c group left ≠ none ∧ X.cand c group left = X.cand c group right),
        x.val, .ofState memory) := by
  let c := compatibleCapacity capacity (groups M)
  let X := descriptorCandidateRow Q p τ M hcover σ x keep
  let index (side : Bool) := bif side then right else left
  let endpoint (side : Bool) := (X.cand c group (index side)).map ZMod.val
  dsimp only
  intro hkeep hrep
  unfold descriptorCandidateEq
  rw [run_candidateEqOracle endpoint (represent := VertexMemory.ofState) _ x.val memory]
  · refine Prod.ext (Bool.eq_iff_iff.mpr ?_) rfl
    change (decide (endpoint false ≠ none ∧ endpoint false = endpoint true) = true) ↔
      decide (X.cand c group left ≠ none ∧ X.cand c group left = X.cand c group right) = true
    have hinj := Option.map_injective (ZMod.val_injective P)
    simp only [decide_eq_true_eq, endpoint, index, Bool.cond_false, Bool.cond_true, ne_eq,
      Option.map_eq_none_iff, hinj.eq_iff]
  · intro side y hy
    obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp hy
    exact v.val_lt.trans_le hwidth
  · intro action side state
    let run := action.runNative (vertexWidths B n)
    have hs := descriptorGroupVisit_spec Q hP hbase p τ M capacity group (index side)
      hgroup.le hcover σ x keep (vertexWidths B n) action (o action) retain
      (hcur action) lookup (ho action) hlookup hkeep hrep (.ofState state)
    have heq : (X.cand c group (index side)).elim ((false, 0), VertexMemory.ofState state)
        (fun y => run y.val (.ofState state)) =
        (endpoint side).elim ((false, 0), VertexMemory.ofState state)
          (fun y => let (reply, updated) := action.run y state
                    (reply, VertexMemory.ofState updated)) := by
      unfold endpoint
      cases X.cand c group (index side) with
      | none => rfl
      | some y => exact action.runNative_ofState y.val state
    exact ⟨hs.1.trans heq, hs.2⟩

/-- A presence bit, a tag for validity or equality, and the binary candidate indices. -/
abbrev encDescriptorRepRequest : Option (ℕ ⊕ ℕ × ℕ) ↪ List Bool :=
  encOption (encSum encNat Proc.encBoundPos)

private theorem descriptorRep_valid_space :
    ComputableInSpace (fun c : ℕ => some (.inl c)) encNat encDescriptorRepRequest
      fun c => (encNat c).length :=
  budget_optionSome (budget_sumInl (budget_id (.refl _)))

private theorem descriptorRep_equal_space :
    ComputableInSpace (fun ci : ℕ × ℕ => some (.inr ci)) Proc.encBoundPos encDescriptorRepRequest
      fun ci => (Proc.encBoundPos ci).length :=
  budget_optionSome (budget_sumInr (budget_id (.refl _)))

private noncomputable def oldOrdinalSearch :
    Proc Proc.encBoundPos (encOption encNat) encBool (encOption encNat) :=
  Proc.nthProc someOrdinal_space id (budget_id (.refl _))

/-- Given the binary old-list length and current candidate index, return the first matching old
ordinal. The lower oracle receives the same `(candidate, ordinal)` comparisons as the
representative test. The caller can compute the length with `budget_descriptorOldLen`. -/
noncomputable def descriptorOldOrdinalProc :
    Proc Proc.encBoundPos encDescriptorRepRequest encBool (encOption encNat) :=
  (oldOrdinalSearch.comap (encP' := Proc.encBoundPos) (fun p => (p.1, 0))
    (budget_prod (fst encNat encNat) (budget_const 0))).mapAsk
    (fun ((_, candidate), ordinal) => ordinal.elim none (fun i => some (.inr (candidate, i))))
    (optionElimSnd (budget_const none)
      (budget_comp_linear descriptorRep_equal_space
        (budget_prod (fst Proc.encBoundPos encNat).snd' (snd Proc.encBoundPos encNat))))

open Classical in
/-- With restoring comparisons in the current group, the scan returns the first matching
ordinal of the preceding list and restores the shared state. Only the comparison requests
against that list and the idle request need specifications. -/
theorem run_descriptorOldOrdinalProc {ι S : Type} {s : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ}
    (X : CandidateRow s Δ) (n : ℕ → ℕ) (j c : ℕ)
    (read : Option (ℕ ⊕ ℕ × ℕ) → S → Bool × S) (source : S)
    (hn : (read none source).2 = source)
    (he : ∀ i < CandidateRow.oldLen n j, read (some (.inr (c, i))) source =
      (decide (X.cand n j c ≠ none ∧ X.cand n j c = X.cand n j i), source)) :
    (descriptorOldOrdinalProc.script (CandidateRow.oldLen n j, c)).run read source =
      (X.oldEndpointOrdinal n j c, source) := by
  let route (q : Option ℕ) : Option (ℕ ⊕ ℕ × ℕ) := q.elim none (fun i => some (.inr (c, i)))
  let test (i : ℕ) := decide (X.cand n j c ≠ none ∧ X.cand n j c = X.pos n j i)
  have hr i (hi : i < CandidateRow.oldLen n j) :
      read (route (some i)) source = (test i, source) := by
    have hpos : X.cand n j i = X.pos n j i := by
      rw [CandidateRow.cand, candPos, ite_eq_left hi]
    change read (some (.inr (c, i))) source = _
    rw [he i hi, hpos]
  change ((oldOrdinalSearch.script (CandidateRow.oldLen n j, 0)).mapAsk route).run read source = _
  rw [Proc.run_mapAsk route _ (oracle := fun q => read (route q)) (fun _ _ => rfl)]
  unfold oldOrdinalSearch
  rw [Proc.run_nthProc _ _ _ (v := test) hr hn, Proc.nthTrue, ← List.head?_eq_getElem?,
    List.head?_filter]
  rfl

/-- Even with arbitrary comparison replies, a returned ordinal lies below the old-list length. -/
theorem lt_of_res_descriptorOldOrdinalProc {bound c i : ℕ}
    (h : descriptorOldOrdinalProc.Res (bound, c) (some i)) : i < bound :=
  Proc.lt_of_res_nthProc someOrdinal_space id _ (o := 0) h

/-- Only comparisons against old ordinals can suspend the search, apart from the idle request.
The saved frame, encoded request and delimiter take space linear in the producing group's slack. -/
theorem descriptorOldOrdinalProc_saves (m l K N : ℕ) :
    ∃ C : ℕ, ∀ {M j c : ℕ} {z : descriptorOldOrdinalProc.Z} {q : Option (ℕ ⊕ ℕ × ℕ)},
      j < groups M → c < descriptorCandidateCount m l K N (groups M) j →
      descriptorOldOrdinalProc.Saves (CandidateRow.oldLen (compatibleCapacity K (groups M)) j, c)
        z q →
      (q = none ∨ ∃ i < CandidateRow.oldLen (compatibleCapacity K (groups M)) j,
        q = some (.inr (c, i))) ∧
      (descriptorOldOrdinalProc.enc z).length + (encDescriptorRepRequest q).length + 1 ≤
        C * dyadicSlack (groups M) j := by
  obtain ⟨C, hC⟩ := length_encNat_le_of_le_descriptorCandidateCount m l K N
  refine ⟨17 * C + 24, fun {M j c z q} hj hc h => ?_⟩
  let bound := CandidateRow.oldLen (compatibleCapacity K (groups M)) j
  let d := dyadicSlack (groups M) j
  have hd : 0 < d := dyadicSlack_pos _ _
  have hbound : bound ≤ descriptorCandidateCount m l K N (groups M) j := Nat.le_add_right ..
  have hlen : (encNat bound).length ≤ C * d := hC hj hbound
  have hclen : (encNat c).length ≤ C * d := hC hj hc.le
  obtain ⟨req, hreq, rfl⟩ := h
  obtain ⟨hr, hz⟩ := Proc.length_nthProc_le someOrdinal_space id _ (o := 0) hreq
  change (descriptorOldOrdinalProc.enc z).length ≤ 14 * (encNat bound).length + 20 at hz
  have hspace (q : Option (ℕ ⊕ ℕ × ℕ)) (hq : (encDescriptorRepRequest q).length ≤ 3 * (C * d) + 3) :
      (descriptorOldOrdinalProc.enc z).length + (encDescriptorRepRequest q).length + 1 ≤
        (17 * C + 24) * d := by
    rw [Nat.add_mul, Nat.mul_assoc]
    have hoff := Nat.le_mul_of_pos_right 24 hd
    omega
  rcases hr with rfl | ⟨i, hi, rfl⟩
  · exact ⟨.inl rfl, hspace none (Nat.zero_le _)⟩
  · have hiLen : (encNat i).length ≤ (encNat bound).length := length_encNat_mono hi.le
    refine ⟨.inr ⟨i, hi, rfl⟩, hspace (some (.inr (c, i))) ?_⟩
    simp only [encOption_some, encSum_inr, List.length_cons, length_encPair]
    omega

/-- Check validity and compare a candidate with earlier ones in its group. -/
noncomputable def descriptorRepProc : Proc encNat encDescriptorRepRequest encBool encBool :=
  CandidateRow.repProc none descriptorRep_valid_space descriptorRep_equal_space

open Classical in
/-- The representative scan returns true when the active candidate has an endpoint and
no earlier candidate has that endpoint. Each subordinate read restores the shared state. -/
theorem run_descriptorRepProc {ι S : Type} (positions : ℕ → Option ι) (c : ℕ)
    (read : Option (ℕ ⊕ ℕ × ℕ) → S → Bool × S) (s : S)
    (hn : (read none s).2 = s) (hv : read (some (.inl c)) s = ((positions c).isSome, s))
    (he : ∀ i < c, read (some (.inr (c, i))) s =
      (decide (positions i ≠ none ∧ positions i = positions c), s)) :
    (descriptorRepProc.script c).run read s = (decide (IsRep positions c), s) :=
  CandidateRow.run_repProc none descriptorRep_valid_space descriptorRep_equal_space
    positions hn hv he

/-- Run the representative scan with restoring descriptor visits. A validity request visits a
single candidate. A comparison uses the catalytic equality procedure on its two candidates. -/
noncomputable def descriptorRepresentative {α : Type} {enc : α ↪ List Bool} {K : ℕ}
    (F : PairedTimeLayerFamily enc) (a : α) (p : EstimatorParams)
    (τ : RowTaskData concreteParams.m) (N M P capacity group index : ℕ) (σ : EnvData 3)
    (w : VertexWidths) (o : CandidateEndpointAction → ℕ →
      DescriptorVisitOracle concreteParams.m K (ℕ × VertexMemory) (Bool × ZMod 2))
    (retain : ℕ → ℕ → ℕ × VertexMemory → Bool × ℕ × VertexMemory)
    (s : ℕ × VertexMemory) : Bool × ℕ × VertexMemory :=
  (descriptorRepProc.script index).run (fun q state =>
    match q with
    | none => (false, state)
    | some (.inl c) =>
      let ((valid, _), rest) :=
        descriptorGroupVisit F a p τ N M P capacity group c σ w .test (o .test) retain state
      (valid, rest)
    | some (.inr (c, i)) =>
      descriptorCandidateEq F a p τ N M P capacity group i c σ w o retain state.1 state.2) s

open Classical in
/-- The scan selects exactly the first candidate at each endpoint and restores the cursor and
catalytic memory. Retention specifications are needed only from preceding groups. -/
theorem descriptorRepresentative_spec {α : Type} {enc : α ↪ List Bool} {K B n P N : ℕ}
    [Fact P.Prime] [NeZero N] {F : PairedTimeLayerFamily enc} {a : α}
    {E : ℕ → Estimates P concreteParams}
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P) (hwidth : P ≤ 2 ^ n)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (τ : RowTask P concreteParams) (M capacity group index : ℕ)
    (hgroup : group < groups M) (hcover : ∀ {m}, m < M → Q.CoversRowsAt m)
    (σ : Environment P 3) (x : ZMod P) (keep : ℕ → ℕ → Bool)
    (o : CandidateEndpointAction → ℕ →
      DescriptorVisitOracle concreteParams.m K (ℕ × VertexMemory) (Bool × ZMod 2))
    (retain : ℕ → ℕ → ℕ × VertexMemory → Bool × ℕ × VertexMemory)
    (memory : VertexCatState B n)
    (hcur : ∀ action j, j ≤ group → (o action j).cursor = Prod.fst)
    (lookup : RowCallData concreteParams.m → ℕ → Option ℕ)
    (ho : ∀ action j, j ≤ group → (o action j).Agrees lookup Prod.snd (false, 0)
      (action.runNative (vertexWidths B n)))
    (hlookup : ∀ j ≤ group, Q.PositionReadAgrees M (dyadicSlack (groups M) j) lookup) :
    let c := compatibleCapacity capacity (groups M)
    let X := descriptorCandidateRow Q p τ M hcover σ x keep
    (∀ j < group, ∀ i < X.count c j, ∀ state,
      retain j i (x.val, state) = (X.keep j i, x.val, state)) →
    (∀ j < group, ∀ i < X.count c j, X.keep j i = true → IsRep (X.cand c j) i) →
    descriptorRepresentative F a p (.ofTask τ) N M P capacity group index (ofEnv σ)
      (vertexWidths B n) o retain (x.val, .ofState memory) =
      ((X.repPos c group index).isSome, x.val, .ofState memory) := by
  let c := compatibleCapacity capacity (groups M)
  let X := descriptorCandidateRow Q p τ M hcover σ x keep
  dsimp only
  intro hkeep hrep
  change _ = ((X.repPos c group index).isSome, x.val, VertexMemory.ofState memory)
  rw [X.isSome_repPos]
  unfold descriptorRepresentative
  refine run_descriptorRepProc (X.cand c group) index _ _ rfl ?_ ?_
  · let r := descriptorGroupVisit F a p (.ofTask τ) N M P capacity group index
      (ofEnv σ) (vertexWidths B n) .test (o .test) retain (x.val, .ofState memory)
    change (r.1.1, r.2) = ((X.cand c group index).isSome, x.val, .ofState memory)
    have hs := descriptorGroupVisit_spec Q hP hbase p τ M capacity group index
      hgroup.le hcover σ x keep (vertexWidths B n) .test (o .test) retain
      (hcur .test) lookup (ho .test) hlookup hkeep hrep (.ofState memory)
    change (r.1, r.2.2) = (X.cand c group index).elim ((false, 0), .ofState memory)
      (fun _ => ((true, 0), .ofState memory)) ∧ r.2.1 = x.val at hs
    cases he : X.cand c group index <;> rw [he] at hs
    all_goals
      have hbit := congrArg (fun y => y.1.1) hs.1
      have hmemory := congrArg Prod.snd hs.1
      exact Prod.ext hbit (Prod.ext hs.2 hmemory)
  · intro i _
    have hs := descriptorCandidateEq_spec Q hP hwidth hbase p τ M capacity group i index
      hgroup hcover σ x keep o retain memory hcur lookup ho hlookup hkeep hrep
    exact hs.trans (Prod.ext (Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, X, c])) rfl)

/-- A suspended representative scan saves only data linear in the group's slack, including the
encoded subrequest and delimiter. Comparison requests use a strictly earlier candidate. -/
theorem descriptorRepProc_saves (m l K N : ℕ) :
    ∃ C : ℕ, ∀ {M j c : ℕ} {z : descriptorRepProc.Z} {q : Option (ℕ ⊕ ℕ × ℕ)},
      j < groups M → c < descriptorCandidateCount m l K N (groups M) j →
      descriptorRepProc.Saves c z q →
      (q = none ∨ q = some (.inl c) ∨ ∃ i < c, q = some (.inr (c, i))) ∧
      (descriptorRepProc.enc z).length + (encDescriptorRepRequest q).length + 1 ≤
        C * dyadicSlack (groups M) j := by
  obtain ⟨C, hC⟩ := length_encNat_le_of_le_descriptorCandidateCount m l K N
  obtain ⟨D, hD⟩ := CandidateRow.length_repProc_request_le none
    descriptorRep_valid_space descriptorRep_equal_space
  refine ⟨2 * C + D * C + (10 + D + 1), fun {M j c z q} hj hc h => ?_⟩
  let d := dyadicSlack (groups M) j
  have hd : 0 < d := dyadicSlack_pos _ _
  have hlen : (encNat c).length ≤ C * d := hC hj hc.le
  obtain ⟨hreq, hz⟩ := CandidateRow.saves_repProc none
    descriptorRep_valid_space descriptorRep_equal_space h
  refine ⟨hreq, ?_⟩
  calc
    _ ≤ 2 * (C * d) + 10 + D * (C * d + 1) + 1 := by
      have hframe := hz.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlen) 10)
      have hquery := (hD h).trans (Nat.mul_le_mul_left D (Nat.add_le_add_right hlen 1))
      exact Nat.add_le_add_right (Nat.add_le_add hframe hquery) 1
    _ = (2 * C + D * C) * d + (10 + D + 1) := by ring
    _ ≤ (2 * C + D * C + (10 + D + 1)) * d := by
      conv_rhs => rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hd) _

/-- A representative tag or an optional operand and binary digit place. -/
abbrev encDescriptorRetentionRequest : Unit ⊕ Option (ℕ × ℕ) ↪ List Bool :=
  encRetentionRequest (encQ := encOption Proc.encBoundPos)

private theorem retentionDigitRequest_space :
    ComputableInSpace (some : ℕ × ℕ → Option (ℕ × ℕ)) Proc.encBoundPos
      (encOption Proc.encBoundPos) fun q => (Proc.encBoundPos q).length :=
  budget_optionSome (budget_id (.refl _))

/-- The retention scan for the active candidate. The table clock and group reconstruct
the comparison's precision without putting the entire row context in the local frame. -/
noncomputable def descriptorRetentionProc (b ηBits : ℕ) :
    Proc encKeptVisitInput encDescriptorRetentionRequest (encRetentionAnswer encDig) encBool :=
  (retentionProc encDig retentionDigitRequest_space (b + 2) 6 ηBits).comap
    KeptVisitInput.slack KeptVisitInput.slack_space

open Classical in
/-- The clock-indexed scan first checks the representative and then makes a strict
buffered comparison. Digit answers are only needed after a successful representative test. -/
theorem run_descriptorRetentionProc {S : Type} (b ηBits : ℕ) (p : KeptVisitInput)
    (read : (Unit ⊕ Option (ℕ × ℕ)) → S → (Bool ⊕ Dig) × S) (s : S)
    (representative : Bool) (size cutoff : ℕ → Dig)
    (hrep : read (.inl ()) s = (.inl representative, s))
    (hs : representative → ∀ j ≤ retentionPlace (b + 2) 6 ηBits p.slack,
      read (.inr (some (0, j))) s = (.inr (size j), s))
    (hc : representative → ∀ j ≤ retentionPlace (b + 2) 6 ηBits p.slack,
      read (.inr (some (1, j))) s = (.inr (cutoff j), s))
    (hn : (read (.inr none) s).2 = s) :
    let t := retentionPlace (b + 2) 6 ηBits p.slack
    ((descriptorRetentionProc b ηBits).script p).run read s =
      (retentionDecision t representative size cutoff, s) :=
  run_retentionProc encDig retentionDigitRequest_space (b + 2) 6 ηBits p.slack _ _ _
    hrep hs hc hn

/-- The scan saves only linear space in the current group, including the digit request.
The operand is either the size or the buffered cutoff. -/
theorem descriptorRetentionProc_saves (b ηBits : ℕ) :
    ∃ C : ℕ, ∀ {p z q}, (descriptorRetentionProc b ηBits).Saves p z q →
      (q = .inl () ∨ q = .inr none ∨ ∃ i j, q = .inr (some (i, j)) ∧ (i = 0 ∨ i = 1) ∧
        j ≤ retentionPlace (b + 2) 6 ηBits p.slack) ∧
      ((descriptorRetentionProc b ηBits).enc z).length +
        (encDescriptorRetentionRequest q).length + 1 ≤ C * p.slack := by
  obtain ⟨C, hC⟩ := retentionProc_saves encDig retentionDigitRequest_space (b + 2) 6 ηBits
  let A := b + 2 + ηBits + 6
  let B := A + 16
  refine ⟨C + B + 10, fun {p z q} h => ?_⟩
  have hd := p.slack_pos
  obtain ⟨hz, hq⟩ := hC hd h
  have hz' : ((descriptorRetentionProc b ηBits).enc z).length ≤ C * p.slack := hz
  have ht : retentionPlace (b + 2) 6 ηBits p.slack ≤ B * p.slack := by
    change A + 16 * p.slack ≤ (A + 16) * p.slack
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hd) _
  have hlen : (encDescriptorRetentionRequest q).length + 1 ≤ B * p.slack + 10 := by
    rcases hq with rfl | rfl | ⟨i, j, rfl, hi, hj⟩
    · change 2 ≤ B * p.slack + 10
      omega
    · simp [encDescriptorRetentionRequest, encRetentionRequest, encSum_inr, encOption_none]
    · have hsize := (length_encNat_le_self j).trans (hj.trans ht)
      have hop := (length_encNat_le_self i).trans (show i ≤ 1 by omega)
      rw [encDescriptorRetentionRequest, encRetentionRequest, encSum_inr, encOption_some,
        List.length_cons, List.length_cons, Proc.encBoundPos, length_encPair]
      dsimp only
      omega
  refine ⟨hq, ?_⟩
  rw [Nat.add_mul, Nat.add_mul]
  have hconst := Nat.le_mul_of_pos_right 10 hd
  omega

variable {Q S : Type} {encQ : Q ↪ List Bool} (noop : Q) {keep : ℕ → Q}
  (hkeep : ComputableInSpace keep encNat encQ fun i => (encNat i).length)

/-- Scan the retained ordinals of the group using its descriptor count and the preceding
list capacity. An absent ordinal gives `none`. -/
noncomputable def descriptorKeptBitProc (m l K N : ℕ) :
    Proc encRowOrdinalQuery encQ encBool (encOption encBool) :=
  (CandidateRow.keptBitProc noop hkeep).comap (ordinalParams m l K N)
    (ordinalParams_space m l K N)

open Classical in
/-- Given the retention answers, the scan returns the bit of the matching candidate, if any,
and preserves the shared state. -/
theorem run_descriptorKeptBitProc
    {HP : FourthRootHierarchyParams 16 1 16 32 8} {P N : ℕ} [Fact P.Prime] [NeZero N]
    {B : HierarchyBase HP} {E : ℕ → Estimates P HP} (ports : PortSystem B E N)
    (p : EstimatorParams) (τ : RowTask P HP) (σ : Environment P 3) (x : ZMod P)
    (retained : ℕ → ℕ → Bool) (K : ℕ) (q : RowOrdinalQuery)
    (hcover : ∀ {m}, m < q.budget → ports.CoversRowsAt m)
    (oracle : Q → S → Bool × S) (s : S) (hnoop : (oracle noop s).2 = s)
    (hr : ∀ i < descriptorCandidateCount HP.m p.walk K N (groups q.budget) q.group,
      oracle (keep i) s = (retained q.group i, s)) :
    ((descriptorKeptBitProc noop hkeep HP.m p.walk K N).script q).run oracle s =
      ((nthCand (descriptorCandidateRow ports p τ q.budget hcover σ x retained
          |>.count (compatibleCapacity K (groups q.budget)) q.group)
          (fun i => retained q.group i = true) q.ordinal).map (·.testBit q.bit), s) := by
  rw [descriptorKeptBitProc, Proc.script_comap]
  have hcount := descriptorCandidateRow_count ports p τ q.budget hcover σ x retained K q.group
  simp only [ordinalParams, ← hcount] at *
  exact CandidateRow.run_keptBitProc
    (X := descriptorCandidateRow ports p τ q.budget hcover σ x retained)
    noop hkeep q.ordinal q.bit hnoop hr

/-- A waiting scan asks only for the retention of a candidate strictly below its count, or
for a no-op between procedure stages. -/
theorem descriptorKeptBitProc_saves {m l K N : ℕ} {q : RowOrdinalQuery}
    {z : (descriptorKeptBitProc noop hkeep m l K N).Z} {r : Q}
    (h : (descriptorKeptBitProc noop hkeep m l K N).Saves q z r) :
    r = noop ∨ ∃ i < descriptorCandidateCount m l K N (groups q.budget) q.group, r = keep i :=
  (CandidateRow.saves_keptBitProc noop hkeep h).1

/-- Each saved scan frame and its subordinate request have total encoded length bounded by a
constant times the producing group's slack, including one delimiter bit. -/
theorem length_descriptorKeptBitProc_le (m l K N : ℕ) :
    ∃ C : ℕ, ∀ {q : RowOrdinalQuery} {z : (descriptorKeptBitProc noop hkeep m l K N).Z}
      {r : Q}, q.group < groups q.budget → (descriptorKeptBitProc noop hkeep m l K N).Saves q z r →
      ((descriptorKeptBitProc noop hkeep m l K N).enc z).length + (encQ r).length + 1 ≤
        C * dyadicSlack (groups q.budget) q.group := by
  obtain ⟨C, hC⟩ := length_encNat_le_of_le_descriptorCandidateCount m l K N
  obtain ⟨A, hA⟩ := CandidateRow.length_keptBitProc_request_le noop hkeep
  refine ⟨14 * C + 21 + A * (C + 1), fun {q z r} hq h => ?_⟩
  let d := dyadicSlack (groups q.budget) q.group
  have hd : 0 < d := dyadicSlack_pos _ _
  have hlen : (encNat (descriptorCandidateCount m l K N (groups q.budget) q.group)).length ≤
      C * d := hC hq le_rfl
  have hframe : ((descriptorKeptBitProc noop hkeep m l K N).enc z).length ≤ 14 * (C * d) + 20 :=
    (CandidateRow.saves_keptBitProc noop hkeep h).2.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlen) _)
  have hq' : (encQ r).length ≤ A * (C + 1) * d := by
    rw [Nat.mul_assoc, Nat.add_mul, one_mul]
    exact (hA h).trans (Nat.mul_le_mul_left _ (by omega))
  change ((descriptorKeptBitProc noop hkeep m l K N).enc z).length + (encQ r).length + 1 ≤
    (14 * C + 21 + A * (C + 1)) * d
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 14 C d]
  omega

/-- Frame the row context followed by the binary digit place of a rank request. -/
abbrev encDescriptorGroupRank := encPair encKeptVisitInput encNat

/-- Select the threshold's group capacity, or the fixed rank for a first-coordinate scan. -/
@[expose] def descriptorGroupRankParams (m l K N : ℕ) (threshold : Bool)
    (q : KeptVisitInput) (t : ℕ) : RankPar :=
  let g := groups q.budget
  ⟨t, descriptorCandidateCount m l K N g q.producingGroup,
    if threshold then compatibleCapacity K g q.producingGroup else K⟩

private theorem descriptorGroupRankParams_space (m l K N : ℕ) (threshold : Bool) :
    ComputableInSpace (fun x => descriptorGroupRankParams m l K N threshold x.1 x.2)
      encDescriptorGroupRank encRankPar fun x => (encDescriptorGroupRank x).length := by
  let row := fst encKeptVisitInput encNat
  have hc := encKeptVisitInput_budget_budget row
  have hg := budget_groupCount (budget_unaryToNat hc)
  have hj := encKeptVisitInput_producingGroup_budget row
  have hS := slack_le_unary_budget (group := fun x => x.1.producingGroup) hc
  have hd := budget_groupSlack (budget_unaryToNat hc) hj
  have hcapacity := budget_natMul (budget_const (K + 1))
    (budget_twoPow (budget_natMul (budget_const 64) hd) (.const_mul 64 hS))
  have hcount := budget_descriptorCandidateCount m l K N hg hj hS
  cases threshold
  · exact encRankPar_mk_budget (snd encKeptVisitInput encNat) hcount (budget_const K)
  · exact encRankPar_mk_budget (snd encKeptVisitInput encNat) hcount hcapacity

private theorem groupRankSome_space :
    ComputableInSpace (some : ℕ × ℕ → Option (ℕ × ℕ)) (encPair encNat encNat)
      encIndexedDigitRequest fun q => (encPair encNat encNat q).length :=
  budget_optionSome (budget_id (.refl _))

/-- Read a zero-padded rank with digit requests relative to the waiting caller's place. -/
noncomputable def relativeRankProc :
    Proc encRankPar (encOption encIndexedDigitOffset) encDig encDig :=
  relativeDigitRequests (rankProc encDig groupRankSome_space)
    (encRankPar_place_budget (budget_id (.refl _)))

/-- The relative rank procedure reads the prescribed operand streams and restores the state. -/
theorem run_relativeRankProc (p : RankPar) {S : Type} (s : S) (x : ℕ → ℕ → Dig)
    (oracle : Option IndexedDigitOffset → S → Dig × S)
    (hread : ∀ i j, oracle (IndexedDigitOffset.ofRequest p.place (some (i, j))) s = (x i j, s))
    (hidle : (oracle none s).2 = s)
    (hv : |Finset.kthLargest p.rank (Finset.range p.count) (fun i =>
      streamVal fun j => (x i j).val)| ≤ 1) :
    (relativeRankProc.script p).run oracle s = (rankDigits p.rank p.count x p.place, s) := by
  rw [relativeRankProc, run_relativeDigitRequests_encoded]
  exact run_rankProc encDig groupRankSome_space hread hidle _ _ _ hv

/-- Charge a relative rank request by the operand count and the distance released at the
requested digit. Idle requests have no child whose place needs to be preserved. -/
theorem relativeRankProc_saves {p : RankPar} {z : relativeRankProc.Z}
    {r : Option IndexedDigitOffset} (hs : relativeRankProc.Saves p z r) :
    let j := ((IndexedDigitOffset.decodeRequest p.place r).map Prod.snd).getD 0
    (relativeRankProc.enc z).length + 2 * (encOption encIndexedDigitOffset r).length + 1 ≤
        20 * (encNat p.count).length + 4 * (p.place + 4 - j) +
          (4 * Nat.card Cmp + 2 * Nat.card Dig + 285) ∧
      ∀ i j, IndexedDigitOffset.decodeRequest p.place r = some (i, j) →
        i < p.count ∧ j ≤ p.place + 4 := by
  obtain ⟨request, hs, rfl⟩ := hs
  rw [IndexedDigitOffset.decodeRequest_ofRequest]
  have hB (d : Dig) : (encDig d).length ≤ Nat.card Dig := (length_encFinite_lt d).le
  rcases request with _ | ⟨i, j⟩
  · have hframe := length_rankProc_frame_le encDig groupRankSome_space hB hs
    have hplace := length_encNat_le_self (p.place + 4)
    refine ⟨?_, fun _ _ h => by cases h⟩
    change ((rankProc encDig groupRankSome_space).enc z).length +
      2 * (encOption encIndexedDigitOffset none).length + 1 ≤
      20 * (encNat p.count).length + 4 * (p.place + 4) + _
    have hnone : (encOption encIndexedDigitOffset none).length = 0 := by
      simp only [encOption_none, List.length_nil]
    omega
  · obtain ⟨hf, hj, hi⟩ := length_rankProc_le encDig groupRankSome_space hB hs
    have hiLen : i.size ≤ (encNat p.count).length := by
      rw [← length_encNat_eq_size]
      exact length_encNat_mono hi.le
    let d := p.place + 4 - j
    change ((rankProc encDig groupRankSome_space).enc z).length ≤
      16 * (encNat p.count).length + 2 * (encNat d).length +
        4 * Nat.card Cmp + 2 * Nat.card Dig + 250 at hf
    have hd := length_encNat_le_self d
    have hdist : (d + 4).size ≤ d + 4 := by
      rw [← length_encNat_eq_size]
      exact length_encNat_le_self _
    have hreq := IndexedDigitOffset.length_ofRequest p.place i j (d + 4) (by omega) (by
      dsimp only [d]
      omega)
    refine ⟨?_, ?_⟩
    · change ((rankProc encDig groupRankSome_space).enc z).length +
        2 * (encOption encIndexedDigitOffset
          (IndexedDigitOffset.ofRequest p.place (some (i, j)))).length + 1 ≤
        20 * (encNat p.count).length + 4 * d + _
      omega
    · rintro a b h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨hi, hj⟩

/-- Rank the streams indexed by raw candidates in the current group. The caller supplies
the representative guard as part of each operand stream and answers idle requests without
changing the shared state. Operand digit places are stored relative to the requested place. -/
noncomputable def descriptorGroupRankProc (m l K N : ℕ) (threshold : Bool) :
    Proc encDescriptorGroupRank (encOption encIndexedDigitOffset) encDig encDig :=
  relativeRankProc.comap (fun x => descriptorGroupRankParams m l K N threshold x.1 x.2)
    (descriptorGroupRankParams_space m l K N threshold)

/-- A restoring oracle yields the zero-padded rank stream at the reconstructed rank. -/
theorem run_descriptorGroupRankProc (m l K N : ℕ) (threshold : Bool) (q : KeptVisitInput)
    (t : ℕ) {S : Type} (s : S) (x : ℕ → ℕ → Dig)
    (oracle : Option IndexedDigitOffset → S → Dig × S)
    (hread : ∀ i j, oracle (IndexedDigitOffset.ofRequest t (some (i, j))) s = (x i j, s))
    (hidle : (oracle none s).2 = s)
    (hv : let p := descriptorGroupRankParams m l K N threshold q t
      |Finset.kthLargest p.rank (Finset.range p.count) (fun i =>
        streamVal fun j => (x i j).val)| ≤ 1) :
    let p := descriptorGroupRankParams m l K N threshold q t
    ((descriptorGroupRankProc m l K N threshold).script (q, t)).run oracle s =
      (rankDigits p.rank p.count x t, s) := by
  rw [descriptorGroupRankProc, Proc.script_comap]
  exact run_relativeRankProc _ s x oracle hread hidle hv

/-- The scan charges its saved frame and encoded operand against the group slack plus
the distance back from the highest requested digit. Every saved operand uses the
canonical offset for an in-range raw candidate. -/
theorem descriptorGroupRankProc_saves (m l K N : ℕ) (threshold : Bool) :
    ∃ C : ℕ, ∀ {q : KeptVisitInput} {t : ℕ}
      {z : (descriptorGroupRankProc m l K N threshold).Z} {r : Option IndexedDigitOffset},
      q.producingGroup < groups q.budget →
      (descriptorGroupRankProc m l K N threshold).Saves (q, t) z r →
      let decoded := IndexedDigitOffset.decodeRequest t r
      (((descriptorGroupRankProc m l K N threshold).enc z).length +
          2 * (encOption encIndexedDigitOffset r).length + 1 ≤
            C * q.slack + 4 * (t + 4 - (decoded.map Prod.snd).getD 0)) ∧
        r = IndexedDigitOffset.ofRequest t decoded ∧
        ∀ i j, decoded = some (i, j) →
          i < descriptorCandidateCount m l K N (groups q.budget) q.producingGroup ∧
            j ≤ t + 4 := by
  obtain ⟨A, hA⟩ := length_encNat_le_of_le_descriptorCandidateCount m l K N
  let tags := 4 * Nat.card Cmp + 2 * Nat.card Dig + 285
  refine ⟨20 * A + tags, fun {q t z r} hg hs => ?_⟩
  let p := descriptorGroupRankParams m l K N threshold q t
  obtain ⟨hframe, hindex⟩ := relativeRankProc_saves (p := p) (z := z) hs
  have hn : (encNat p.count).length ≤ A * q.slack := hA hg le_rfl
  have htags : tags ≤ tags * q.slack := Nat.le_mul_of_pos_right _ q.slack_pos
  refine ⟨hframe.trans ?_, ?_, hindex⟩
  · let d := t + 4 - ((IndexedDigitOffset.decodeRequest t r).map Prod.snd).getD 0
    change 20 * (encNat p.count).length + 4 * d + tags ≤
      (20 * A + tags) * q.slack + 4 * d
    calc
      _ ≤ 20 * (A * q.slack) + 4 * d + tags * q.slack :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 20 hn) _) htags
      _ = _ := by simp only [Nat.add_mul, Nat.mul_assoc]; ac_rfl
  · have hs' : relativeRankProc.Saves p z r := hs
    obtain ⟨request, _, rfl⟩ := hs'
    change IndexedDigitOffset.ofRequest t request =
      IndexedDigitOffset.ofRequest t
        (IndexedDigitOffset.decodeRequest t (IndexedDigitOffset.ofRequest t request))
    rw [IndexedDigitOffset.decodeRequest_ofRequest]

end Matrix.HierarchyParams.H4RankEnvironment
