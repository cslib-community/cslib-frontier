/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowAccess
public import CslibFrontier.Computability.StreamArithmetic.ScoreTerminalTour
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcAnswer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcGuard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Exposure and digit reads at recovered sources

The exposure checker resolves the source address to a bounded retained ordinal and reads the
clamped first coordinate and padded row rank through the shared ordinal evaluator. The score reader
uses the same scan and test, then asks for the score at an exposed source. The surrounding score
request supplies the digit place. Restoring callbacks give a restoring run.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour

open Cslib.LogSpaceEstimation Cslib.RowCompression Cslib.SignedDigitStream Cslib.StreamArithmetic
open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open TerminalFrame NormalizedMoments

/-- Requests made when reading one score digit at a fully recovered source. -/
inductive RetainedScoreRequest
  /-- An administrative transition between procedures. -/
  | idle
  /-- A group-local ordinal scan. -/
  | retention (request : Option OrdinalRequest)
  /-- A first-signal or padded-rank digit for the exposure check. -/
  | exposure (ordinal : ℕ) (operand : Option (Bool × ℕ))
  /-- Read the requested score digit at this ordinal. The caller retains its place. -/
  | digit (ordinal : ℕ)

/-- Tag the request and frame the binary ordinal before the exposure operand when present. -/
enc_inductive encRetainedScoreRequest : RetainedScoreRequest where
  | idle
  | retention : (encOption encOrdinalRequest)
  | exposure : encNat, encNumReq
  | digit : encNat

/-- Tag an optional binary retained ordinal or a signed digit. -/
abbrev encRetainedScoreReply := encSum (encOption encNat) encDig

private def ordinalReply : Option ℕ ⊕ Dig → Option ℕ :=
  Sum.elim id fun _ => none

private theorem ordinalReply_space :
    ComputableInSpace ordinalReply encRetainedScoreReply (encOption encNat)
      fun x => (encRetainedScoreReply x).length :=
  sumElim (budget_id (.refl _)) (budget_const none)

private def scoreReply : Option ℕ ⊕ Dig → Dig :=
  Sum.elim (fun _ => zeroDig) id

private theorem scoreReply_space :
    ComputableInSpace scoreReply encRetainedScoreReply encDig
      fun x => (encRetainedScoreReply x).length :=
  sumElim (budget_const zeroDig) (budget_id (.refl _))

private def boundedOrdinal (cap : ℕ) (o : Option ℕ) : Option ℕ :=
  if o.getD cap < cap then o else none

private theorem boundedOrdinal_space (cap : ℕ) :
    ComputableInSpace (boundedOrdinal cap) (encOption encNat) (encOption encNat)
      fun x => (encOption encNat x).length :=
  let hr := budget_id (enc := encOption encNat) (.refl _)
  budget_iteProp (budget_natLt (budget_optionGetD cap hr) (budget_const cap)) hr
    (budget_const none)

private def scan (m walk capacity N K : ℕ) :
    Proc (encRetainedSourceInput K) encRetainedScoreRequest encRetainedScoreReply
      (encOption encNat) :=
  let proc := (retainedSourceProc m walk capacity N K).mapAsk
    (fun q => .retention q.2)
    (encRetainedScoreRequest_retention_inSpace (snd (encRetainedSourceInput K)
      (encOption encOrdinalRequest)))
  (proc.mapAns ordinalReply ordinalReply_space).map
    (fun q => boundedOrdinal (compatibleCapacity capacity 1 0) q.2)
    (budget_comp_linear (boundedOrdinal_space _) (snd (encRetainedSourceInput K)
      (encOption encNat)))

private noncomputable def exposure (c : RowAccessClass) (θ : ℝ) (b precision : ℕ) :
    Proc (encOption encNat) encRetainedScoreRequest encRetainedScoreReply encBool :=
  let p := (c.exposureProc θ b precision).comap
    (encP' := encOption encNat) (fun _ => ()) (budget_const ())
  let arg := encPair (encOption encNat) encNumReq
  let route := encRetainedScoreRequest_exposure_inSpace
    (budget_optionGetD 0 (fst (encOption encNat) encNumReq))
    (snd (encOption encNat) encNumReq)
  (p.mapAsk (fun (ordinal, r) => .exposure (ordinal.getD 0) r)
    (route.weaken ((BigOLe.refl (fun x => (arg x).length)).add (.refl _)))).mapAns
    scoreReply scoreReply_space

private def digit :
    Proc (encPair (encOption encNat) encBool) encRetainedScoreRequest encRetainedScoreReply
      encDig :=
  (Proc.ask (fun (ordinal, _) => .digit (ordinal.getD 0)) (fun q => scoreReply q.2)
    (encRetainedScoreRequest_digit_inSpace (budget_optionGetD 0 (fst (encOption encNat) encBool)))
    (budget_comp_linear scoreReply_space (snd (encPair (encOption encNat) encBool)
      encRetainedScoreReply))).guard zeroDig (snd (encOption encNat) encBool)

private def afterScan {R : Type} {encR : R ↪ List Bool} (m walk capacity N K : ℕ)
    (body : Proc (encOption encNat) encRetainedScoreRequest encRetainedScoreReply encR)
    (fallback : R) :
    Proc (encRetainedSourceInput K) encRetainedScoreRequest encRetainedScoreReply encR :=
  (scan m walk capacity N K).seq
    ((body.guard fallback (budget_optionIsSome (budget_id (.refl _)))).comap
      Prod.snd (snd (encRetainedSourceInput K) (encOption encNat))) .idle

/-- Resolve and bound the retained ordinal, then read the digit only after exposure succeeds.
A missing ordinal or a failed exposure yields the zero digit. -/
noncomputable def retainedScoreProc (m walk capacity N K : ℕ) (c : RowAccessClass) (θ : ℝ)
    (b precision : ℕ) :
    Proc (encRetainedSourceInput K) encRetainedScoreRequest encRetainedScoreReply encDig :=
  afterScan m walk capacity N K ((exposure c θ b precision).seq digit .idle) zeroDig

/-- Test exposure at the source's retained ordinal using its first signal and padded rank. -/
private noncomputable def retainedExposureProc (m walk capacity N K : ℕ)
    (c : RowAccessClass) (θ : ℝ) (b precision : ℕ) :
    Proc (encRetainedSourceInput K) encRetainedScoreRequest encRetainedScoreReply encBool :=
  afterScan m walk capacity N K (exposure c θ b precision) false

/-- Interpret the requests using the caller's retention, exposure-operand, and score reads. -/
def retainedScoreOracle {S : Type} (m walk capacity N : ℕ) (q : KeptVisitInput)
    (retention : OrdinalRequest → Option ℕ → S → Bool × S)
    (operand : ℕ → Option (Bool × ℕ) → S → Dig × S)
    (value : ℕ → S → Dig × S) (req : RetainedScoreRequest) (s : S) :
    (Option ℕ ⊕ Dig) × S :=
  match req with
  | .idle => (.inr zeroDig, s)
  | .retention r => (ordinalRetentionReply m walk capacity N q retention r s).map .inl id
  | .exposure i r => (operand i r s).map .inr id
  | .digit i => (value i s).map .inr id

private theorem run_scan {S : Type} {K : ℕ} (m walk capacity N : ℕ)
    (q : KeptVisitInput) (k : Node K) (s : S) (keep : ℕ → ℕ → Bool)
    (retention : OrdinalRequest → Option ℕ → S → Bool × S)
    (operand : ℕ → Option (Bool × ℕ) → S → Dig × S) (value : ℕ → S → Dig × S)
    (hn : ∀ r, (retention r none s).2 = s)
    (hk : ∀ r i, i < descriptorCandidateCount m walk capacity N (groups q.budget)
      (q.producingGroup - r.lag) →
      retention r (some i) s = (keep (q.producingGroup - r.lag) i, s)) :
    ((scan m walk capacity N K).script (q, k)).run
        (retainedScoreOracle m walk capacity N q retention operand value) s =
      (boundedOrdinal (compatibleCapacity capacity 1 0)
        (retainedOrdinal m walk capacity N q k keep), s) := by
  let read (r : RetainedScoreRequest) (u : S) :=
    let result := retainedScoreOracle m walk capacity N q retention operand value r u
    (ordinalReply result.1, result.2)
  rw [scan, Proc.script_map, Script.run_bind, Proc.run_mapAns _ _ (oracle := read) (fun _ _ => rfl)]
  change (let result := (((retainedSourceProc m walk capacity N K).script (q, k)).mapAsk
      RetainedScoreRequest.retention).run read s
    (boundedOrdinal (compatibleCapacity capacity 1 0) result.1, result.2)) = _
  rw [Proc.run_mapAsk RetainedScoreRequest.retention _
    (oracle := ordinalRetentionReply m walk capacity N q retention) (fun _ _ => rfl),
    run_retainedSourceProc m walk capacity N q k s keep retention hn hk]

open Classical in
private theorem run_exposure {S : Type} (m walk capacity N : ℕ) (q : KeptVisitInput)
    (c : RowAccessClass) {θ : ℝ} (hθ : 0 ≤ θ) (b precision i : ℕ)
    (retention : OrdinalRequest → Option ℕ → S → Bool × S)
    (operand : ℕ → Option (Bool × ℕ) → S → Dig × S) (value : ℕ → S → Dig × S)
    (read : Bool → ℕ → Dig) (s : S)
    (hr : ∀ k j, j ≤ precision → operand i (some (k, j)) s = (read k j, s))
    (hn : (operand i none s).2 = s) :
    ((exposure c θ b precision).script (some i)).run
        (retainedScoreOracle m walk capacity N q retention operand value) s =
      (decide (c.Admits θ
        ((2 : ℝ) ^ (b + 3) * streamPrefix (fun j => (read false j).val) precision)
        ((2 : ℝ) ^ (b + 3) * streamPrefix (fun j => (read true j).val) precision)), s) := by
  let decode (r : RetainedScoreRequest) (u : S) :=
    let result := retainedScoreOracle m walk capacity N q retention operand value r u
    (scoreReply result.1, result.2)
  rw [exposure, Proc.run_mapAns _ _ (oracle := decode) (fun _ _ => rfl)]
  change (((c.exposureProc θ b precision).script ()).mapAsk
    (RetainedScoreRequest.exposure i)).run decode s = _
  rw [Proc.run_mapAsk (RetainedScoreRequest.exposure i) _ (oracle := operand i) (fun _ _ => rfl)]
  exact c.run_exposureProc hθ b precision read (operand i) s hr hn

private theorem run_afterScan {R S : Type} {encR : R ↪ List Bool} {K : ℕ}
    (m walk capacity N : ℕ) (q : KeptVisitInput) (k : Node K) (s : S)
    (keep : ℕ → ℕ → Bool) (retention : OrdinalRequest → Option ℕ → S → Bool × S)
    (operand : ℕ → Option (Bool × ℕ) → S → Dig × S) (value : ℕ → S → Dig × S)
    (hn : ∀ r, (retention r none s).2 = s)
    (hk : ∀ r i, i < descriptorCandidateCount m walk capacity N (groups q.budget)
      (q.producingGroup - r.lag) →
      retention r (some i) s = (keep (q.producingGroup - r.lag) i, s))
    (body : Proc (encOption encNat) encRetainedScoreRequest encRetainedScoreReply encR)
    (fallback : R) :
    let oracle := retainedScoreOracle m walk capacity N q retention operand value
    let ordinal := boundedOrdinal (compatibleCapacity capacity 1 0)
      (retainedOrdinal m walk capacity N q k keep)
    ((afterScan m walk capacity N K body fallback).script (q, k)).run oracle s =
      ordinal.elim (fallback, s) (fun i => (body.script (some i)).run oracle s) := by
  intro oracle ordinal
  have hidle : (oracle .idle s).2 = s := rfl
  rw [afterScan, Proc.script_seq, Proc.run_seqScript _ _
    (run_scan m walk capacity N q k s keep retention operand value hn hk) hidle, Proc.script_comap,
    Proc.run_guard]
  change (if ordinal.isSome then (body.script ordinal).run oracle s else (fallback, s)) = _
  cases ordinal <;> rfl

open Classical in
/-- With restoring retention and operand replies, the exposure check restores the state.
It accepts exactly a bounded retained ordinal whose two finite prefixes pass the
access-class test. -/
private theorem run_retainedExposureProc {S : Type} {K : ℕ} (m walk capacity N : ℕ)
    (q : KeptVisitInput) (k : Node K) (c : RowAccessClass) {θ : ℝ} (hθ : 0 ≤ θ)
    (b precision : ℕ) (s : S) (keep : ℕ → ℕ → Bool)
    (retention : OrdinalRequest → Option ℕ → S → Bool × S)
    (operand : ℕ → Option (Bool × ℕ) → S → Dig × S) (value : ℕ → S → Dig × S)
    (readOperand : ℕ → Bool → ℕ → Dig)
    (hn : ∀ r, (retention r none s).2 = s)
    (hk : ∀ r i, i < descriptorCandidateCount m walk capacity N (groups q.budget)
      (q.producingGroup - r.lag) →
      retention r (some i) s = (keep (q.producingGroup - r.lag) i, s))
    (ho : ∀ i, (operand i none s).2 = s)
    (hd : ∀ i k j, j ≤ precision → operand i (some (k, j)) s = (readOperand i k j, s)) :
    let cap := compatibleCapacity capacity 1 0
    let resolved := retainedOrdinal m walk capacity N q k keep
    let ordinal := if resolved.getD cap < cap then resolved else none
    ((retainedExposureProc m walk capacity N K c θ b precision).script (q, k)).run
        (retainedScoreOracle m walk capacity N q retention operand value) s =
      (ordinal.any (fun i => decide (c.Admits θ
        ((2 : ℝ) ^ (b + 3) * streamPrefix (fun j => (readOperand i false j).val) precision)
        ((2 : ℝ) ^ (b + 3) * streamPrefix (fun j => (readOperand i true j).val) precision))),
        s) := by
  intro cap resolved ordinal
  rw [retainedExposureProc,
    run_afterScan m walk capacity N q k s keep retention operand value hn hk]
  change ordinal.elim _ _ = _
  cases ordinal with
  | none => rfl
  | some i =>
    exact run_exposure m walk capacity N q c hθ b precision i retention operand value
      (readOperand i) s (hd i) (ho i)

open Classical in
/-- The scan and exposure operands restore the state. Exactly the supplied digit is returned
at a retained, exposed source, and the zero digit is returned elsewhere. -/
theorem run_retainedScoreProc {S : Type} {K : ℕ} (m walk capacity N : ℕ)
    (q : KeptVisitInput) (k : Node K) (c : RowAccessClass) {θ : ℝ} (hθ : 0 ≤ θ)
    (b precision : ℕ) (s : S) (keep : ℕ → ℕ → Bool)
    (retention : OrdinalRequest → Option ℕ → S → Bool × S)
    (operand : ℕ → Option (Bool × ℕ) → S → Dig × S) (value : ℕ → S → Dig × S)
    (readOperand : ℕ → Bool → ℕ → Dig) (readValue : ℕ → Dig)
    (hn : ∀ r, (retention r none s).2 = s)
    (hk : ∀ r i, i < descriptorCandidateCount m walk capacity N (groups q.budget)
      (q.producingGroup - r.lag) →
      retention r (some i) s = (keep (q.producingGroup - r.lag) i, s))
    (ho : ∀ i, (operand i none s).2 = s)
    (hd : ∀ i k j, j ≤ precision → operand i (some (k, j)) s = (readOperand i k j, s))
    (hv : ∀ i, value i s = (readValue i, s)) :
    let cap := compatibleCapacity capacity 1 0
    let resolved := retainedOrdinal m walk capacity N q k keep
    let ordinal := if resolved.getD cap < cap then resolved else none
    ((retainedScoreProc m walk capacity N K c θ b precision).script (q, k)).run
        (retainedScoreOracle m walk capacity N q retention operand value) s =
      (ordinal.elim zeroDig (fun i => if c.Admits θ
        ((2 : ℝ) ^ (b + 3) * streamPrefix (fun j => (readOperand i false j).val) precision)
        ((2 : ℝ) ^ (b + 3) * streamPrefix (fun j => (readOperand i true j).val) precision)
        then readValue i else zeroDig), s) := by
  intro cap resolved ordinal
  let oracle := retainedScoreOracle m walk capacity N q retention operand value
  have hidle : (oracle .idle s).2 = s := rfl
  rw [retainedScoreProc, run_afterScan m walk capacity N q k s keep retention operand value hn hk]
  change ordinal.elim _ _ = _
  cases ordinal with
  | none => rfl
  | some i =>
    simp only [Option.elim_some]
    rw [Proc.script_seq, Proc.run_seqScript _ _
      (run_exposure m walk capacity N q c hθ b precision i retention operand value
        (readOperand i) s (hd i) (ho i)) hidle, digit, Proc.run_guard]
    simp only [decide_eq_true_eq]
    split
    · simp [Proc.run_ask, retainedScoreOracle, scoreReply, *]
    · simp [*]

private theorem scan_result {m walk capacity N K : ℕ} {a : KeptVisitInput × Node K}
    {o : Option ℕ} (h : (scan m walk capacity N K).Res a o) :
    let cap := compatibleCapacity capacity 1 0
    (encOption encNat o).length ≤ (encNat cap).length + 1 ∧ ∀ i, o = some i → i < cap := by
  intro cap
  obtain ⟨r, _, rfl⟩ := h
  change (encOption encNat (boundedOrdinal cap r)).length ≤ (encNat cap).length + 1 ∧
    ∀ i, boundedOrdinal cap r = some i → i < cap
  cases r with
  | none => simp [boundedOrdinal]
  | some i =>
    by_cases hi : i < cap
    · simp only [boundedOrdinal, Option.getD_some, hi, ↓reduceIte, encOption_some,
        List.length_cons]
      refine ⟨Nat.succ_le_succ (Turing.MultiTapeTM.length_encNat_mono hi.le), ?_⟩
      intro j hj
      exact (Option.some.inj hj) ▸ hi
    · simp [boundedOrdinal, hi]

private theorem requestLength (r : RetainedScoreRequest) :
    (encRetainedScoreRequest r).length ≤
      match r with
      | .idle => 3
      | .retention q => 2 * (encOption encOrdinalRequest q).length + 5
      | .exposure i q => 2 * (encNat i).length + 2 * (encNumReq q).length + 7
      | .digit i => 2 * (encNat i).length + 5 := by
  have hempty : (encUnit ()).length = 0 := rfl
  cases r <;> simp only [encRetainedScoreRequest_apply, encRetainedScoreRequestPayload,
    encRetainedScoreRequest_toSum, length_encSum, Sum.elim_inl, Sum.elim_inr, length_encPair,
    hempty] <;> omega

private theorem exposure_saves {c : RowAccessClass} {θ : ℝ} {b precision i : ℕ}
    {z : (exposure c θ b precision).Z} {req : RetainedScoreRequest}
    (h : (exposure c θ b precision).Saves (some i) z req) :
    ∃ r : Option (Bool × ℕ), req = .exposure i r ∧
      (r = none ∨ ∃ k j, j ≤ precision ∧ r = some (k, j)) ∧
      ((exposure c θ b precision).enc z).length + (encNumReq r).length ≤ 7 * precision + 50 := by
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨hq, hf⟩ := c.exposureProc_saves hr
  exact ⟨r, rfl, hq, hf⟩

private theorem digit_saves {i : ℕ} {approved : Bool} {z : digit.Z}
    {req : RetainedScoreRequest} (h : digit.Saves (some i, approved) z req) :
    approved = true ∧ req = .digit i ∧ (digit.enc z).length = 0 := by
  cases approved
  · exact h.elim
  · exact ⟨rfl, h, rfl⟩

/-- The scan charges its replayed group. An exposure operand addresses the bounded
retained ordinal and fixed prefix. A score request is available only in the score reader. -/
abbrev RetainedRequestBound {K : ℕ} (m walk capacity N precision : ℕ) (readsScore : Bool)
    (q : KeptVisitInput) (k : Node K) (bound charge : ℕ) : RetainedScoreRequest → Prop
  | .retention r =>
    ∃ f, retainedAddress k = some f ∧ f.groupLag ≤ q.producingGroup ∧
      ∃ lag ≤ f.groupLag,
      (r = none ∨ ∃ i, r = some ⟨lag, i⟩ ∧
        ((⟨lag, i⟩ : OrdinalRequest).replay q).validCandidate m walk capacity N = true) ∧
      charge ≤ bound * dyadicSlack (groups q.budget) (q.producingGroup - lag)
  | .idle => charge ≤ bound
  | .exposure i r =>
    i < compatibleCapacity capacity 1 0 ∧
      (r = none ∨ ∃ rank j, j ≤ precision ∧ r = some (rank, j)) ∧ charge ≤ bound
  | .digit i =>
    if readsScore then i < compatibleCapacity capacity 1 0 ∧ charge ≤ bound else False

private theorem afterScan_saves {R : Type} {encR : R ↪ List Bool} (m walk capacity N K : ℕ)
    (body : Proc (encOption encNat) encRetainedScoreRequest encRetainedScoreReply encR)
    (fallback : R) :
    let p := afterScan m walk capacity N K body fallback
    let cap := compatibleCapacity capacity 1 0
    ∃ C : ℕ, ∀ {q : KeptVisitInput} {k : Node K} {z : p.Z} {req : RetainedScoreRequest},
      p.Saves (q, k) z req →
        (∃ r, req = .retention r ∧ ∃ f, retainedAddress k = some f ∧
          f.groupLag ≤ q.producingGroup ∧ ∃ lag ≤ f.groupLag,
          (r = none ∨ ∃ i, r = some ⟨lag, i⟩ ∧
            ((⟨lag, i⟩ : OrdinalRequest).replay q).validCandidate m walk capacity N = true) ∧
          (p.enc z).length + (encRetainedScoreRequest req).length + 1 ≤
            C * dyadicSlack (groups q.budget) (q.producingGroup - lag)) ∨
        (req = .idle ∧ (p.enc z).length + (encRetainedScoreRequest req).length + 1 ≤ C) ∨
        ∃ i < cap, ∃ f : body.Z, body.Saves (some i) f req ∧
          (p.enc z).length ≤ (body.enc f).length + C := by
  intro p cap
  obtain ⟨B, hB⟩ := retainedSourceProc_saves m walk capacity N K
  let width := (encNat cap).length
  refine ⟨2 * B + 2 * width + 8, fun {q k z req} h => ?_⟩
  have hreq := requestLength req
  dsimp only [p, afterScan] at h
  rcases Proc.saves_seq h with ⟨z', hz', hlen⟩ | ⟨o, ho, hor⟩
  · obtain ⟨r, hr, rfl⟩ := hz'
    obtain ⟨f, hf, horizon, lag, hlag, hv, hb⟩ := hB hr
    let frame := ((retainedSourceProc m walk capacity N K).enc z').length
    let slack := dyadicSlack (groups q.budget) (q.producingGroup - lag)
    change (p.enc z).length = frame + 1 at hlen
    change frame + (encOption encOrdinalRequest r).length + 1 ≤ B * slack at hb
    change (encRetainedScoreRequest (.retention r)).length ≤
      2 * (encOption encOrdinalRequest r).length + 5 at hreq
    refine .inl ⟨r, rfl, f, hf, horizon, lag, hlag, hv, ?_⟩
    have hp := Nat.mul_le_mul_left (2 * width + 8) (dyadicSlack_pos
      (groups q.budget) (q.producingGroup - lag))
    change (p.enc z).length + (encRetainedScoreRequest (.retention r)).length + 1 ≤
      (2 * B + 2 * width + 8) * slack
    rw [hlen, show 2 * B + 2 * width + 8 = 2 * B + (2 * width + 8) by omega,
      Nat.add_mul, Nat.mul_assoc]
    change (2 * width + 8) * 1 ≤ (2 * width + 8) * slack at hp
    omega
  · obtain ⟨hoLen, hoBound⟩ := scan_result ho
    change (encOption encNat o).length ≤ width + 1 at hoLen
    rcases hor with ⟨rfl, hlen⟩ | ⟨z', hz', hlen⟩
    · refine .inr (.inl ⟨rfl, ?_⟩)
      change (p.enc z).length = 2 * (encOption encNat o).length + 2 at hlen
      change (encRetainedScoreRequest .idle).length ≤ 3 at hreq
      omega
    · have hstage : (body.guard fallback (budget_optionIsSome (budget_id (.refl _)))).Saves
          o z' req := hz'
      change (p.enc z).length = 2 * (encOption encNat o).length + (body.enc z').length + 3 at hlen
      cases o with
      | none => exact hstage.elim
      | some i => exact .inr (.inr ⟨i, hoBound i rfl, z', hstage, by omega⟩)

/-- The scan pays for its frame and request from the addressed group's slack. The
exposure operands use fixed precision and the final digit request carries only the ordinal. -/
theorem retainedScoreProc_saves (m walk capacity N K : ℕ) (c : RowAccessClass) (θ : ℝ)
    (b precision : ℕ) :
    let p := retainedScoreProc m walk capacity N K c θ b precision
    ∃ C : ℕ, ∀ {q : KeptVisitInput} {k : Node K} {z : p.Z} {req : RetainedScoreRequest},
      p.Saves (q, k) z req →
      let charge := (p.enc z).length + (encRetainedScoreRequest req).length + 1
      RetainedRequestBound m walk capacity N precision true q k C charge req := by
  intro p
  let cap := compatibleCapacity capacity 1 0
  let body := (exposure c θ b precision).seq digit .idle
  obtain ⟨B, hB⟩ := afterScan_saves m walk capacity N K body zeroDig
  let C := B + 2 * (encNat cap).length + 14 * precision + 110
  have hBC : B ≤ C := by dsimp [C]; omega
  refine ⟨C, fun {q k z req} hs => ?_⟩
  have hreq := requestLength req
  rcases hB hs with ⟨r, rfl, f, hf, horizon, lag, hlag, hv, hlen⟩ | ⟨rfl, hlen⟩ |
    ⟨i, hi, saved, hsave, hlen⟩
  · exact ⟨f, hf, horizon, lag, hlag, hv, hlen.trans (Nat.mul_le_mul_right _ hBC)⟩
  · exact hlen.trans hBC
  have hiLen : (encNat i).length ≤ (encNat cap).length :=
    Turing.MultiTapeTM.length_encNat_mono hi.le
  change (p.enc z).length ≤ (body.enc saved).length + B at hlen
  rcases Proc.saves_seq hsave with ⟨z', hz', hframe⟩ | ⟨accepted, _, hnext⟩
  · obtain ⟨r, rfl, hvalid, hl⟩ := exposure_saves hz'
    change (body.enc saved).length = ((exposure c θ b precision).enc z').length + 1 at hframe
    refine ⟨hi, hvalid, ?_⟩
    dsimp only [C] at hreq ⊢
    omega
  · have hb : (encBool accepted).length = 1 := by cases accepted <;> rfl
    rcases hnext with ⟨rfl, hframe⟩ | ⟨z', hz', hframe⟩
    · change (body.enc saved).length = 2 * (encBool accepted).length + 2 at hframe
      dsimp only [C] at hreq ⊢
      omega
    · obtain ⟨_, rfl, hzero⟩ := digit_saves hz'
      change (body.enc saved).length = 2 * (encBool accepted).length + (digit.enc z').length +
        3 at hframe
      refine ⟨hi, ?_⟩
      dsimp only [C] at hreq ⊢
      omega

/-- Exposure uses the shared ordinal scan and fixed-precision comparison. Every
suspension is an ordinal read, a comparison operand, or an administrative step. -/
private theorem retainedExposureProc_saves (m walk capacity N K : ℕ)
    (c : RowAccessClass) (θ : ℝ) (b precision : ℕ) :
    let p := retainedExposureProc m walk capacity N K c θ b precision
    ∃ C : ℕ, ∀ {q : KeptVisitInput} {k : Node K} {z : p.Z} {req : RetainedScoreRequest},
      p.Saves (q, k) z req →
      let charge := (p.enc z).length + (encRetainedScoreRequest req).length + 1
      RetainedRequestBound m walk capacity N precision false q k C charge req := by
  intro p
  let cap := compatibleCapacity capacity 1 0
  obtain ⟨B, hB⟩ := afterScan_saves m walk capacity N K (exposure c θ b precision) false
  let C := B + 2 * (encNat cap).length + 14 * precision + 110
  have hBC : B ≤ C := by dsimp [C]; omega
  refine ⟨C, fun {q k z req} hs => ?_⟩
  have hreq := requestLength req
  rcases hB hs with ⟨r, rfl, f, hf, horizon, lag, hlag, hv, hlen⟩ | ⟨rfl, hlen⟩ |
    ⟨i, hi, saved, hsave, hlen⟩
  · exact ⟨f, hf, horizon, lag, hlag, hv, hlen.trans (Nat.mul_le_mul_right _ hBC)⟩
  · exact hlen.trans hBC
  obtain ⟨r, rfl, hvalid, hl⟩ := exposure_saves hsave
  have hiLen : (encNat i).length ≤ (encNat cap).length :=
    Turing.MultiTapeTM.length_encNat_mono hi.le
  change (p.enc z).length ≤ ((exposure c θ b precision).enc saved).length + B at hlen
  refine ⟨hi, hvalid, ?_⟩
  dsimp only [C] at hreq ⊢
  omega

/-- Use the ordinal evaluator's shared routes for retention and exposure. The outer
right tag carries the retained ordinal for the subsequent score digit read. -/
abbrev RoutedScoreRequest (capacity : ℕ) :=
  ContributionStack.OrdinalStack.Request capacity ⊕ ℕ

/-- Tag a shared evaluator request separately from a binary score ordinal. -/
noncomputable abbrev encRoutedScoreRequest (capacity : ℕ) :
    RoutedScoreRequest capacity ↪ List Bool :=
  encSum (ContributionStack.OrdinalStack.encRequest capacity) encNat

/-- Evaluate exposure in the recovered source's selected row. Rank requests read the
padded maximum of that row, which is independent of the retained entry ordinal. -/
@[expose] def exposureRoute {capacity : ℕ} (ordinal : ℕ) (operand : Option (Bool × ℕ)) :
    ContributionStack.Route capacity :=
  operand.elim (.inl (.inr none)) fun (rank, place) =>
    if rank then ContributionStack.finalRankRoute false place
    else ContributionStack.clampedReadRoute (some ordinal) ⟨0, place⟩ true

private theorem exposureRoute_space (capacity : ℕ) :
    ComputableInSpace (fun x : ℕ × Option (Bool × ℕ) => exposureRoute x.1 x.2)
      (encPair encNat encNumReq) (ContributionStack.encRoute capacity)
      fun x => (encPair encNat encNumReq x).length := by
  let e := encPair encBool encNat
  have j := (snd encNat e).snd'
  have rank := ContributionStack.budget_finalRankRoute (K := capacity) false j
  have entry := ContributionStack.budget_clampedReadRoute (K := capacity)
    (budget_optionSome (fst encNat e))
    (ContributionStack.encRowSignalRead_mk_budget (budget_const 0) j)
    (currentGroup := true)
  exact optionElimSnd (budget_const (.inl (.inr none)))
    (budget_ite (snd encNat e).fst' rank entry)

/-- Install score-reader subcalls on the shared ordinal evaluator. The score digit
itself is requested only after both finite exposure tests have passed. -/
@[expose]
def retainedScoreRoute {capacity : ℕ} : RetainedScoreRequest → RoutedScoreRequest capacity
  | .idle => .inl (.inr (.inr (.inl (.inr none))))
  | .retention r => .inl (.inr (.inl r))
  | .exposure i r => .inl (.inr (.inr (exposureRoute i r)))
  | .digit i => .inr i

private theorem retainedScoreRoute_space (capacity : ℕ) :
    ComputableInSpace (retainedScoreRoute (capacity := capacity)) encRetainedScoreRequest
      (encRoutedScoreRequest capacity) fun q => (encRetainedScoreRequest q).length := by
  let e := encRoutedScoreRequest capacity
  let route := ContributionStack.encRoute capacity
  let retention := budget_sumInl (encC := encNat) (budget_sumInr (encB := encUnit)
    (budget_sumInl (encC := route) (budget_id (enc := encOption encOrdinalRequest) (.refl _))))
  let exposure := budget_sumInl (encC := encNat) (budget_sumInr (encB := encUnit)
    (budget_sumInr (encB := encOption encOrdinalRequest) (exposureRoute_space capacity)))
  let digit := budget_sumInr (encB := ContributionStack.OrdinalStack.encRequest capacity)
    (budget_id (enc := encNat) (.refl _))
  let idle := budget_const (encIn := encUnit) (encB := e) (Bs := fun u => (encUnit u).length)
    (.inl (.inr (.inr (.inl (.inr none)))))
  have h := sumElim idle
    (sumElim retention (sumElim exposure digit))
  refine (h.of_encIn_eq encRetainedScoreRequest_toSum (fun _ => rfl)).of_enc_eq ?_
  intro q
  cases q <;> rfl

private def routedScoreAnswer {capacity : ℕ} :
    ContributionStack.OrdinalStack.Reply capacity → Option ℕ ⊕ Dig
  | .inr (.inl ordinal) => .inl ordinal
  | .inr (.inr (.inr digit)) => .inr digit
  | _ => .inr zeroDig

private theorem routedScoreAnswer_space (capacity : ℕ) :
    ComputableInSpace (routedScoreAnswer (capacity := capacity))
      (ContributionStack.OrdinalStack.encReply capacity) encRetainedScoreReply
      fun x => (ContributionStack.OrdinalStack.encReply capacity x).length :=
  (sumElim (budget_const (encIn := encBool) (.inr zeroDig))
    (sumElim (budget_sumInl (budget_id (enc := encOption encNat) (.refl _)))
      (sumElim
        (budget_const (encIn := encFinite (DescriptorTerminal.Reply capacity)) (.inr zeroDig))
        (budget_sumInr (budget_id (enc := encDig) (.refl _)))))).of_enc_eq
    fun x => by rcases x with b | i | r | d <;> rfl

private def routedProc {R : Type} {encR : R ↪ List Bool} {K : ℕ} (capacity : ℕ)
    (p : Proc (encRetainedSourceInput K) encRetainedScoreRequest encRetainedScoreReply encR) :
    Proc (encRetainedSourceInput K) (encRoutedScoreRequest capacity)
      (ContributionStack.OrdinalStack.encReply capacity) encR :=
  let ask := budget_comp_linear (retainedScoreRoute_space capacity)
    (snd (encRetainedSourceInput K) encRetainedScoreRequest)
  (p.mapAsk (retainedScoreRoute ∘ Prod.snd) ask).mapAns routedScoreAnswer
    (routedScoreAnswer_space capacity)

/-- Resolve and expose a retained source with the existing arithmetic procedures on
its selected row. The path's port alphabet and the row's capacity can differ. -/
noncomputable def routedRetainedScoreProc (m walk capacity N K : ℕ) (c : RowAccessClass)
    (θ : ℝ) (b precision : ℕ) :
    Proc (encRetainedSourceInput K) (encRoutedScoreRequest capacity)
      (ContributionStack.OrdinalStack.encReply capacity) encDig :=
  routedProc capacity (retainedScoreProc m walk capacity N K c θ b precision)

/-- The exposure check only uses the shared ordinal evaluator. The fallback handles
fabricated score requests, which the exposure procedure never suspends to issue. -/
@[expose] def exposureRequest {capacity : ℕ} :
    RoutedScoreRequest capacity → ContributionStack.OrdinalStack.Request capacity
  | .inl r => r
  | .inr _ => .inr (.inr (.inl (.inr none)))

private theorem exposureRequest_space (capacity : ℕ) :
    ComputableInSpace (exposureRequest (capacity := capacity)) (encRoutedScoreRequest capacity)
      (ContributionStack.OrdinalStack.encRequest capacity)
      fun r => (encRoutedScoreRequest capacity r).length := by
  let enc := ContributionStack.OrdinalStack.encRequest capacity
  let idle : ContributionStack.OrdinalStack.Request capacity := .inr (.inr (.inl (.inr none)))
  exact (sumElim (budget_id (enc := enc) (.refl _))
    (budget_const (encIn := encNat) (encB := enc) idle)).of_enc_eq fun q => by cases q <;> rfl

private theorem exposureAsk_space (K capacity : ℕ) :
    let input := encPair (encRetainedSourceInput K) (encRoutedScoreRequest capacity)
    ComputableInSpace (fun x => exposureRequest x.2) input
      (ContributionStack.OrdinalStack.encRequest capacity) fun r => (input r).length := by
  exact budget_comp_linear (exposureRequest_space capacity)
    (snd (encRetainedSourceInput K) (encRoutedScoreRequest capacity))

/-- The Boolean exposure check uses the same retention and arithmetic routes as the
score reader. It returns after the access tests on the selected row. -/
noncomputable def routedRetainedExposureProc (m walk capacity N K : ℕ) (c : RowAccessClass)
    (θ : ℝ) (b precision : ℕ) :
    Proc (encRetainedSourceInput K) (ContributionStack.OrdinalStack.encRequest capacity)
      (ContributionStack.OrdinalStack.encReply capacity) encBool :=
  (routedProc capacity (retainedExposureProc m walk capacity N K c θ b precision)).mapAsk
    (fun x => exposureRequest x.2) (exposureAsk_space K capacity)

private def routedDigits {ι : Type} (capacity : ℕ) (x : RetentionInputDigits ι)
    (pos : ℕ → Option ι) (i : ℕ) (rank : Bool) (j : ℕ) : Dig :=
  if rank then x.finalRankDigits pos capacity (compatibleCapacity capacity 1 0) j
  else x.firstRankOperand pos i j

private def routedModel {S ι : Type} (m walk capacity N : ℕ) (q : KeptVisitInput)
    (keep : ℕ → ℕ → Bool) (x : RetentionInputDigits ι) (pos : ℕ → Option ι)
    (value : ℕ → Dig) : RetainedScoreRequest → S → (Option ℕ ⊕ Dig) × S :=
  retainedScoreOracle m walk capacity N q
    (fun req i live => (i.elim false (keep (q.producingGroup - req.lag)), live))
    (fun i req live => (req.elim zeroDig (fun (rank, j) => routedDigits capacity x pos i rank j),
      live))
    (fun i live => (value i, live))

private theorem routedProc_runsTo {R S ι : Type} {encR : R ↪ List Bool} {K : ℕ}
    (m walk capacity N precision : ℕ)
    (q : KeptVisitInput) (k : Node K) (s : S) (keep : ℕ → ℕ → Bool)
    (x : RetentionInputDigits ι) (pos : ℕ → Option ι) (value : ℕ → Dig)
    (oracle :
      RoutedScoreRequest capacity → S → ContributionStack.OrdinalStack.Reply capacity × S)
    (hgroup : ∀ r, oracle (.inl (.inr (.inl r))) s =
      (ordinalRetentionReply m walk capacity N q
        (fun req i live => (i.elim false (keep (q.producingGroup - req.lag)), live)) r s).map
          (fun answer => .inr (.inl answer)) id)
    (hidle : oracle (.inl (.inr (.inr (.inl (.inr none))))) s = (.inr (.inr (.inr zeroDig)), s))
    (hentry : ∀ i < compatibleCapacity capacity 1 0, ∀ j ≤ precision,
      oracle (.inl (.inr (.inr (ContributionStack.clampedReadRoute (some i) ⟨0, j⟩ true)))) s =
        (.inr (.inr (.inr (x.firstRankOperand pos i j))), s))
    (hrank : ∀ j ≤ precision,
      oracle (.inl (.inr (.inr (ContributionStack.finalRankRoute false j)))) s =
        let digit := x.finalRankDigits pos capacity (compatibleCapacity capacity 1 0) j
        (.inr (.inr (.inr digit)), s))
    (base : Proc (encRetainedSourceInput K) encRetainedScoreRequest encRetainedScoreReply encR)
    (hexposure : ∀ {i r z}, base.Saves (q, k) z (.exposure i r) →
      i < compatibleCapacity capacity 1 0 ∧
        (r = none ∨ ∃ rank j, j ≤ precision ∧ r = some (rank, j)))
    (hvalue : ∀ {i z}, base.Saves (q, k) z (.digit i) →
      oracle (.inr i) s = (.inr (.inr (.inr (value i))), s)) (target : R × S)
    (he : (base.script (q, k)).run (routedModel m walk capacity N q keep x pos value) s = target) :
    let p := routedProc capacity base
    p.raw.RunsTo (q, k) oracle (p.start (q, k), none) s target := by
  intro p
  let read (r : RoutedScoreRequest capacity) (live : S) := (oracle r live).map routedScoreAnswer id
  let original (r : RetainedScoreRequest) := read (retainedScoreRoute r)
  let model := routedModel (S := S) m walk capacity N q keep x pos value
  have run := base.runsTo_raw (q, k) model s
  rw [he] at run
  have run' := (run.congr (Inv := (· = s)) (oracle' := original) ?_ rfl).1
  · have hs : (base.script (q, k)).run original s = target :=
      (base.runsTo_raw (q, k) original s).unique run'
    have hp : (p.script (q, k)).run oracle s = target := by
      simp only [p, routedProc]
      rw [Proc.run_mapAns _ _ (oracle := read) (fun _ _ => rfl)]
      change (((base.script (q, k)).mapAsk retainedScoreRoute).run read s) = _
      rw [Proc.run_mapAsk retainedScoreRoute _ (oracle := original) (fun _ _ => rfl), hs]
    change p.raw.RunsTo (q, k) oracle (p.start (q, k), none) s target
    rw [← hp]
    exact p.runsTo_raw (q, k) oracle s
  · intro z req live hf hs
    subst live
    refine ⟨?_, ?_⟩
    · cases req with
      | idle => simp [original, read, model, retainedScoreRoute, routedModel, retainedScoreOracle,
          hidle, routedScoreAnswer]
      | retention r =>
        simp only [original, read, model, retainedScoreRoute, routedModel, retainedScoreOracle,
          hgroup r]
        generalize ordinalRetentionReply m walk capacity N q _ r s = answer
        cases answer
        rfl
      | exposure i r =>
        obtain ⟨hi, hrequest⟩ := hexposure hf
        rcases hrequest with rfl | ⟨rank, j, hj, rfl⟩
        · simp [original, read, model, retainedScoreRoute, routedModel, retainedScoreOracle,
            exposureRoute, hidle, routedScoreAnswer]
        · cases rank
          · simp [original, read, model, retainedScoreRoute, routedModel, retainedScoreOracle,
              exposureRoute, routedDigits, hentry i hi j hj, routedScoreAnswer]
          · simp [original, read, model, retainedScoreRoute, routedModel, retainedScoreOracle,
              exposureRoute, routedDigits, hrank j hj, routedScoreAnswer]
      | digit i =>
        simp [original, read, model, retainedScoreRoute, routedModel, retainedScoreOracle,
          hvalue hf, routedScoreAnswer]
    · cases req with
      | retention r =>
        change (ordinalRetentionReply m walk capacity N q _ r s).2 = s
        unfold ordinalRetentionReply
        cases r with
        | none => rfl
        | some req =>
          change (((descriptorKeptOrdinalProc m walk capacity N).script (req.replay q)).run
            _ s).2 = s
          rw [run_descriptorKeptOrdinalProc m walk capacity N (req.replay q) _ s
            (keep (q.producingGroup - req.lag)) rfl (fun _ _ => rfl)]
      | idle | exposure | digit => rfl

open Classical in
/-- The routed score reader uses the clamped first coordinate and the padded row rank
at a recovered source. The ordinal and row calls return their prescribed replies and
restore the registers; the score read is skipped when the finite margin test fails. -/
theorem routedRetainedScoreProc_runsTo {S ι : Type} {K : ℕ} (m walk capacity N : ℕ)
    (q : KeptVisitInput) (k : Node K) (c : RowAccessClass) {θ : ℝ} (hθ : 0 ≤ θ)
    (b precision : ℕ) (s : S) (keep : ℕ → ℕ → Bool) (x : RetentionInputDigits ι)
    (pos : ℕ → Option ι) (value : ℕ → Dig)
    (oracle :
      RoutedScoreRequest capacity → S → ContributionStack.OrdinalStack.Reply capacity × S)
    (hgroup : ∀ r, oracle (.inl (.inr (.inl r))) s =
      (ordinalRetentionReply m walk capacity N q
        (fun req i live => (i.elim false (keep (q.producingGroup - req.lag)), live)) r s).map
          (fun answer => .inr (.inl answer)) id)
    (hidle : oracle (.inl (.inr (.inr (.inl (.inr none))))) s = (.inr (.inr (.inr zeroDig)), s))
    (hentry : ∀ i < compatibleCapacity capacity 1 0, ∀ j ≤ precision,
      oracle (.inl (.inr (.inr (ContributionStack.clampedReadRoute (some i) ⟨0, j⟩ true)))) s =
        (.inr (.inr (.inr (x.firstRankOperand pos i j))), s))
    (hrank : ∀ j ≤ precision,
      oracle (.inl (.inr (.inr (ContributionStack.finalRankRoute false j)))) s =
        let digit := x.finalRankDigits pos capacity (compatibleCapacity capacity 1 0) j
        (.inr (.inr (.inr digit)), s))
    (hvalue : ∀ i < compatibleCapacity capacity 1 0,
      oracle (.inr i) s = (.inr (.inr (.inr (value i))), s)) :
    let p := routedRetainedScoreProc m walk capacity N K c θ b precision
    let cap := compatibleCapacity capacity 1 0
    let resolved := retainedOrdinal m walk capacity N q k keep
    let ordinal := if resolved.getD cap < cap then resolved else none
    let U : ℝ := 2 ^ (b + 3)
    p.raw.RunsTo (q, k) oracle (p.start (q, k), none) s
      (ordinal.elim zeroDig (fun i => if c.Admits θ
        (U * streamPrefix (fun j => (x.firstRankOperand pos i j).val) precision)
        (U * streamPrefix (fun j => (x.finalRankDigits pos capacity cap j).val) precision)
        then value i else zeroDig), s) := by
  intro p cap resolved ordinal U
  let base := retainedScoreProc m walk capacity N K c θ b precision
  obtain ⟨_, hsave⟩ := retainedScoreProc_saves m walk capacity N K c θ b precision
  apply routedProc_runsTo m walk capacity N precision q k s keep x pos value oracle
    hgroup hidle hentry hrank base
  · intro i r z h
    obtain ⟨hi, hr, _⟩ := hsave h
    exact ⟨hi, hr⟩
  · intro i z h
    exact hvalue i (hsave h).1
  · simpa only [routedModel, routedDigits, Bool.false_eq_true, ↓reduceIte] using
      run_retainedScoreProc m walk capacity N q k c hθ b precision s keep _ _ _
        (routedDigits capacity x pos) value (fun _ => rfl) (fun _ _ _ => rfl)
        (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl)

open Classical in
/-- The finite access test at a recovered source, using the clamped first
coordinate and the padded row rank. An absent or out-of-range ordinal rejects. -/
@[expose] noncomputable def retainedExposure {ι : Type} {K : ℕ} (m walk capacity N : ℕ)
    (q : KeptVisitInput) (k : Node K) (c : RowAccessClass) (θ : ℝ) (b precision : ℕ)
    (keep : ℕ → ℕ → Bool) (x : RetentionInputDigits ι) (pos : ℕ → Option ι) : Bool :=
  let cap := compatibleCapacity capacity 1 0
  let resolved := retainedOrdinal m walk capacity N q k keep
  let ordinal := if resolved.getD cap < cap then resolved else none
  let U : ℝ := 2 ^ (b + 3)
  ordinal.any (fun i => decide (c.Admits θ
    (U * streamPrefix (fun j => (x.firstRankOperand pos i j).val) precision)
    (U * streamPrefix (fun j => (x.finalRankDigits pos capacity cap j).val) precision)))

open Classical in
/-- The native exposure decision accepts precisely an in-range retained ordinal with a
present endpoint that passes the entry and padded rank tests. -/
theorem retainedExposure_eq_true_iff {ι : Type} {K : ℕ} (m walk capacity N : ℕ)
    (q : KeptVisitInput) (k : Node K) (c : RowAccessClass) {θ : ℝ} (hθ : 0 ≤ θ)
    (b precision : ℕ) (keep : ℕ → ℕ → Bool) (x : RetentionInputDigits ι)
    (pos : ℕ → Option ι) :
    let cap := compatibleCapacity capacity 1 0
    let U : ℝ := 2 ^ (b + 3)
    let entry (y : ι) := U * streamPrefix (fun j => (x.entry y 0 j).val) precision
    let rank := U * streamPrefix (fun j => (x.finalRankDigits pos capacity cap j).val) precision
    retainedExposure m walk capacity N q k c θ b precision keep x pos = true ↔
    ∃ (i : Fin cap) (y : ι), retainedOrdinal m walk capacity N q k keep = some i.val ∧
      pos i.val = some y ∧ c.Admits θ (entry y) rank := by
  intro cap U entry rank
  unfold retainedExposure
  cases ho : retainedOrdinal m walk capacity N q k keep with
  | none => simp [cap]
  | some i =>
    by_cases hi : i < cap
    · have hcap : i < compatibleCapacity capacity 1 0 := hi
      simp only [Option.getD_some, hcap, ite_true, Option.any_some, decide_eq_true_eq]
      cases hp : pos i with
      | none =>
        have hz : (2 : ℝ) ^ (b + 3) * streamPrefix
            (fun j => (x.firstRankOperand pos i j).val) precision = 0 := by
          simp [RetentionInputDigits.firstRankOperand, hp, zeroDig, streamPrefix]
        have ht : 0 ≤ c.entryThreshold θ := by
          cases c <;> unfold RowAccessClass.entryThreshold <;> positivity
        refine iff_of_false (fun h => (not_lt_of_ge ht) (hz ▸ h.1)) ?_
        rintro ⟨j, y, hj, hpos, _⟩
        have hji := Option.some.inj hj
        rw [← hji, hp] at hpos
        cases hpos
      | some y =>
        simp only [RetentionInputDigits.firstRankOperand, hp, Option.elim_some]
        change c.Admits θ (entry y) rank ↔ _
        constructor
        · intro hadmit
          exact ⟨⟨i, hi⟩, y, rfl, hp, hadmit⟩
        · rintro ⟨j, z, hj, hpos, hadmit⟩
          have hji := Option.some.inj hj
          rw [← hji, hp] at hpos
          obtain rfl := Option.some.inj hpos
          exact hadmit
    · have hcap : ¬ i < compatibleCapacity capacity 1 0 := hi
      simp only [Option.getD_some, hcap, ite_false, Option.any_none, Bool.false_eq_true, false_iff]
      rintro ⟨j, _, hj, _⟩
      exact hi ((Option.some.inj hj).symm ▸ j.isLt)

open Classical in
/-- An exposed source has a present endpoint at its recovered ordinal. -/
theorem retainedExposure_endpoint {ι : Type} {K : ℕ} (m walk capacity N : ℕ)
    (q : KeptVisitInput) (k : Node K) (c : RowAccessClass) {θ : ℝ} (hθ : 0 ≤ θ)
    (b precision : ℕ) (keep : ℕ → ℕ → Bool) (x : RetentionInputDigits ι)
    (pos : ℕ → Option ι)
    (h : retainedExposure m walk capacity N q k c θ b precision keep x pos = true) :
    ∃ i y, retainedOrdinal m walk capacity N q k keep = some i ∧ pos i = some y := by
  obtain ⟨i, y, hi, hy, _⟩ :=
    (retainedExposure_eq_true_iff m walk capacity N q k c hθ b precision keep x pos).mp h
  exact ⟨i.val, y, hi, hy⟩

open Classical in
/-- A restored exposure decision from the shared row evaluator uses the selected
clamped entry and padded rank. A missing ordinal or a failed access test returns false. -/
theorem routedRetainedExposureProc_runsTo {S ι : Type} {K : ℕ} (m walk capacity N : ℕ)
    (q : KeptVisitInput) (k : Node K) (c : RowAccessClass) {θ : ℝ} (hθ : 0 ≤ θ)
    (b precision : ℕ) (s : S) (keep : ℕ → ℕ → Bool) (x : RetentionInputDigits ι)
    (pos : ℕ → Option ι)
    (oracle :
      ContributionStack.OrdinalStack.Request capacity → S →
        ContributionStack.OrdinalStack.Reply capacity × S)
    (hgroup : ∀ r, oracle (.inr (.inl r)) s =
      (ordinalRetentionReply m walk capacity N q
        (fun req i live => (i.elim false (keep (q.producingGroup - req.lag)), live)) r s).map
          (fun answer => .inr (.inl answer)) id)
    (hidle : oracle (.inr (.inr (.inl (.inr none)))) s = (.inr (.inr (.inr zeroDig)), s))
    (hentry : ∀ i < compatibleCapacity capacity 1 0, ∀ j ≤ precision,
      oracle (.inr (.inr (ContributionStack.clampedReadRoute (some i) ⟨0, j⟩ true))) s =
        (.inr (.inr (.inr (x.firstRankOperand pos i j))), s))
    (hrank : ∀ j ≤ precision,
      oracle (.inr (.inr (ContributionStack.finalRankRoute false j))) s =
        let digit := x.finalRankDigits pos capacity (compatibleCapacity capacity 1 0) j
        (.inr (.inr (.inr digit)), s)) :
    let p := routedRetainedExposureProc m walk capacity N K c θ b precision
    p.raw.RunsTo (q, k) oracle (p.start (q, k), none) s
      (retainedExposure m walk capacity N q k c θ b precision keep x pos, s) := by
  intro p
  let base := retainedExposureProc m walk capacity N K c θ b precision
  obtain ⟨_, hsave⟩ := retainedExposureProc_saves m walk capacity N K c θ b precision
  apply RawProc.RunsTo.mapAsk (k := (routedProc capacity base).raw) (exposureAsk_space K capacity)
  apply routedProc_runsTo m walk capacity N precision q k s keep x pos (fun _ => zeroDig)
    (oracle ∘ exposureRequest) hgroup hidle hentry hrank base
  · intro i r z h
    obtain ⟨hi, hr, _⟩ := hsave h
    exact ⟨hi, hr⟩
  · intro i z h
    exact (hsave h).elim
  · simpa only [retainedExposure, routedModel, routedDigits, Bool.false_eq_true, ↓reduceIte] using
      run_retainedExposureProc m walk capacity N q k c hθ b precision s keep _ _ _
        (routedDigits capacity x pos) (fun _ => rfl) (fun _ _ _ => rfl)
        (fun _ => rfl) (fun _ _ _ _ => rfl)

private theorem translated_charge {Q : Type} {encQ : Q ↪ List Bool}
    {route : RetainedScoreRequest → Q} {D : ℕ}
    (bounds : ∀ r, (encQ (route r)).length ≤ D * ((encRetainedScoreRequest r).length + 1))
    (r : RetainedScoreRequest) {frame limit : ℕ}
    (h : frame + (encRetainedScoreRequest r).length + 1 ≤ limit) :
    frame + 2 * (encQ (route r)).length + 1 ≤ (2 * D + 1) * limit := by
  have hr : (encRetainedScoreRequest r).length + 1 ≤ limit := by omega
  have hd := (bounds r).trans (Nat.mul_le_mul_left D hr)
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

/-- Replacing a request charge preserves the addressed ordinal or score operand
if the new charge fits the same positive slack with the new coefficient. -/
theorem RetainedRequestBound.transport_charge {K : ℕ} {m walk capacity N precision : ℕ}
    {readsScore : Bool} {q : KeptVisitInput} {k : Node K} {B C charge translated : ℕ}
    {r : RetainedScoreRequest}
    (bound : RetainedRequestBound m walk capacity N precision readsScore q k B charge r)
    (pay : ∀ d, 0 < d → charge ≤ B * d → translated ≤ C * d) :
    RetainedRequestBound m walk capacity N precision readsScore q k C translated r := by
  have atOne (h : charge ≤ B) : translated ≤ C := by
    simpa only [Nat.mul_one] using pay 1 Nat.zero_lt_one (by simpa only [Nat.mul_one] using h)
  cases r with
  | idle => exact atOne bound
  | retention r =>
    obtain ⟨f, hf, horizon, lag, hlag, hv, hl⟩ := bound
    exact ⟨f, hf, horizon, lag, hlag, hv, pay _ (dyadicSlack_pos _ _) hl⟩
  | exposure i r =>
    obtain ⟨hi, hrequest, hl⟩ := bound
    exact ⟨hi, hrequest, atOne hl⟩
  | digit i =>
    cases readsScore
    · exact bound
    · exact ⟨bound.1, atOne bound.2⟩

/-- Translating the exposure and ordinal requests preserves their local space bounds.
A group scan uses the slack of its replayed group. An exposure or score read uses a
fixed frame allowance determined by the row capacity and exposure precision. -/
theorem routedRetainedScoreProc_saves (m walk capacity N K : ℕ) (c : RowAccessClass) (θ : ℝ)
    (b precision : ℕ) :
    let p := routedRetainedScoreProc m walk capacity N K c θ b precision
    ∃ C : ℕ, ∀ {q : KeptVisitInput} {k : Node K} {z : p.Z}
      {req : RoutedScoreRequest capacity},
      p.Saves (q, k) z req →
      ∃ source : RetainedScoreRequest, req = retainedScoreRoute source ∧
        let charge := (p.enc z).length + 2 * (encRoutedScoreRequest capacity req).length + 1
        RetainedRequestBound m walk capacity N precision true q k C charge source := by
  intro p
  let base := retainedScoreProc m walk capacity N K c θ b precision
  obtain ⟨B, hB⟩ := retainedScoreProc_saves m walk capacity N K c θ b precision
  obtain ⟨D, hD⟩ := (retainedScoreRoute_space capacity).length_le
  let C := (2 * D + 1) * B
  refine ⟨C, fun {q k z req} hs => ?_⟩
  change ∃ r, base.Saves (q, k) z r ∧ req = retainedScoreRoute r at hs
  obtain ⟨r, hr, rfl⟩ := hs
  refine ⟨r, rfl, ?_⟩
  have hbase := hB hr
  have htrans (d : ℕ)
      (h : (base.enc z).length + (encRetainedScoreRequest r).length + 1 ≤ B * d) :
      (p.enc z).length + 2 * (encRoutedScoreRequest capacity (retainedScoreRoute r)).length + 1 ≤
        C * d := by
    change (base.enc z).length + _ + 1 ≤ C * d
    simpa only [C, Nat.mul_assoc] using translated_charge hD r h
  exact RetainedRequestBound.transport_charge hbase (fun d _ => htrans d)

/-- Bound the frame and addressed request of every suspended exposure check. The
retention scan charges its replayed group, and the same-row operands have a fixed
allowance. The score-read branch is absent. -/
theorem routedRetainedExposureProc_saves (m walk capacity N K : ℕ) (c : RowAccessClass) (θ : ℝ)
    (b precision : ℕ) :
    let p := routedRetainedExposureProc m walk capacity N K c θ b precision
    let enc := ContributionStack.OrdinalStack.encRequest capacity
    ∃ C : ℕ, ∀ {q : KeptVisitInput} {k : Node K} {z : p.Z} {req}, p.Saves (q, k) z req →
      ∃ source : RetainedScoreRequest, req = exposureRequest (retainedScoreRoute source) ∧
        let charge := (p.enc z).length + 2 * (enc req).length + 1
        RetainedRequestBound m walk capacity N precision false q k C charge source := by
  intro p enc
  let base := retainedExposureProc m walk capacity N K c θ b precision
  obtain ⟨B, hB⟩ := retainedExposureProc_saves m walk capacity N K c θ b precision
  obtain ⟨D, hD⟩ := (budget_comp_linear (exposureRequest_space capacity)
    (retainedScoreRoute_space capacity)).length_le
  let C := (2 * D + 1) * B
  refine ⟨C, fun {q k z req} hs => ?_⟩
  change ∃ r', (∃ r, base.Saves (q, k) z r ∧ r' = retainedScoreRoute r) ∧
    req = exposureRequest r' at hs
  obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hs
  refine ⟨r, rfl, ?_⟩
  have hbase := hB hr
  have htrans (d : ℕ)
      (h : (base.enc z).length + (encRetainedScoreRequest r).length + 1 ≤ B * d) :
      (p.enc z).length + 2 * (enc (exposureRequest (retainedScoreRoute r))).length + 1 ≤
        C * d := by
    change (base.enc z).length + _ + 1 ≤ C * d
    simpa only [C, Nat.mul_assoc] using translated_charge hD r h
  exact RetainedRequestBound.transport_charge hbase (fun d _ => htrans d)

/-- The bucket multiplicity of the exposed starts in one retained score tour.
The walk starts at the completed sink with the supplied word and cursor. -/
@[expose] noncomputable def nativeRetainedBucketCount
    {α : Type} {ea : α ↪ List Bool} {m K : ℕ} (F : PairedTimeLayerFamily ea)
    (a : α) (p : EstimatorParams) (rounds N : ℕ)
    (owner : Context m) (left : RowCallData m → ℕ → Option (Fin K × ℕ))
    (back : RowCallData m → Fin K → ℕ → Option ℕ) (read : Node K → ℕ → ℕ → Dig)
    (ordinal : Context m → TerminalFrame → ℕ → Option ℕ)
    (exposed : ℕ × Node K → Bool) (cursor place word : ℕ) : ℕ :=
  let retained := (retainedGraph p rounds N owner left back F a ordinal).guardMarks
    exposed
  let height := 2 * TerminalFrame.stackClock p rounds N owner [] + 3 + (2 * (place + 5) + 2)
  let scored := ScoreTerminalTour.tour retained place read
  (scored.marks true height ((word, cursor), .motion (.motion (.complete [])))).length

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour

end
