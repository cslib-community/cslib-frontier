/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowOutputStack
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcAnswer

/-!
# Inverse score digit reads

The retained-score procedure gets its source, row and digit place from the waiting tally
request and the replayed row context. Its first call checks the live word. On acceptance
it uses the existing ordinal, exposure and row-output routes.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack.RowOutputStack

open Cslib.StreamArithmetic Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

variable {m K capacity : ℕ} {e : NumExpr RowOutputInput}

/-- The score input frames the retained row query and recovered source before the digit place. -/
abbrev encScoreInput (K : ℕ) := encPair (SourceTour.encRetainedSourceInput K) encNat

/-- The replayed row context precedes the tally precision and waiting tour request. -/
abbrev encReplayedScoreInput (m K : ℕ) :=
  encPair (encContext (m := m)) (encPair encNat (SourceTour.encScoredQuery K))

/-- A forward or reverse read selects the originating source and its absolute digit place.
The row query comes from the current row context. The live word is checked by the procedure. -/
def replayedScoreInput (c : Context m) (t : ℕ)
    (waiting : ScoreTerminalTour.Request (SourceTour.Node K) (SourceTour.Candidate K)) :
    Option ((KeptVisitInput × SourceTour.Node K) × ℕ) :=
  c.query.bind fun q => (ScoreTerminalTour.digitOffset t waiting 0).map fun (origin, i) =>
    ((q, origin), t + 4 - i)

/-- Replaying the waiting request to select the score input uses space linear in
the encoded row, precision and request. -/
theorem replayedScoreInput_space :
    ComputableInSpace (fun (c, t, waiting) => replayedScoreInput c t waiting)
      (encReplayedScoreInput m K) (encOption (encScoreInput K))
      fun x => (encReplayedScoreInput m K x).length := by
  let er := SourceTour.encScoredQuery K
  let eh := encPair encNat er
  have hc := fst (encContext (m := m)) eh
  have hq := budget_query hc
  have ht := (snd (encContext (m := m)) eh).fst'
  have hw := (snd (encContext (m := m)) eh).snd'
  have hoff := budget_comp_linear ScoreTerminalTour.digitOffset_inSpace
    (budget_prod ht (budget_prod hw (budget_const 0)))
  let ep := encPair encNat encKeptVisitInput
  let ed := encPair (SourceTour.encNode K) encNat
  let eo := encOption ed
  have hp := fst ep ed
  have hf := snd ep ed
  have hout := budget_optionSome (budget_prod (budget_prod hp.snd' hf.fst')
    (budget_natSub (budget_natAdd hp.fst' (budget_const 4)) hf.snd'))
  have hchosen := optionElimSnd (budget_const none) hout
  let pair := encPair encNat eo
  have hswap := fst pair encKeptVisitInput
  have hrow := budget_comp_linear hchosen
    (budget_prod (budget_prod hswap.fst' (snd pair encKeptVisitInput)) hswap.snd')
  have h := budget_comp_linear (optionElimSnd (budget_const none) hrow)
    (budget_prod (budget_prod ht hoff) hq)
  refine h.of_enc_eq ?_
  rintro ⟨c, t, waiting⟩
  unfold replayedScoreInput
  cases hq : c.query <;> cases hoff : ScoreTerminalTour.digitOffset t waiting 0 <;>
    simp [hq, hoff, encScoreInput, SourceTour.encRetainedSourceInput]

/-- A successful live selection gives the same input when the stack replays the
waiting request with the word register omitted. -/
theorem replayedScoreInput_of_offset {c : Context m} {q : KeptVisitInput} {t word i : ℕ}
    {waiting : ScoreTerminalTour.Request (SourceTour.Node K) (SourceTour.Candidate K)}
    {origin : SourceTour.Node K} (hq : c.query = some q)
    (hoff : ScoreTerminalTour.digitOffset t waiting word = some (origin, i)) :
    replayedScoreInput c t waiting = some ((q, origin), t + 4 - i) := by
  have hw := ScoreTerminalTour.digitOffset_zero hoff
  subst word
  simp [replayedScoreInput, hq, hoff]

/-- The guard tag has no payload. Recursive requests carry their existing row routes. -/
abbrev encInverseScoreRequest (e : NumExpr RowOutputInput) (capacity : ℕ) :=
  encSum encUnit (encRequest e capacity)

/-- Tag the guard reply separately from ordinary ordinal and row replies. -/
abbrev encInverseScoreAnswer (capacity : ℕ) := encSum encBool (OrdinalStack.encReply capacity)

private abbrev scoreAnswer : Bool ⊕ OrdinalStack.Reply capacity → OrdinalStack.Reply capacity :=
  Sum.elim (fun _ => .inl false) id

private def admitsRead (answer : Bool ⊕ OrdinalStack.Reply capacity) : Bool :=
  answer.elim id (fun _ => false)

private def inverseBody (e : NumExpr RowOutputInput) (m walk capacity N K : ℕ)
    (c : RowAccessClass) (θ : ℝ) (b precision : ℕ) (node : Option e.ScheduledNode) :
    Proc (encScoreInput K) (encInverseScoreRequest e capacity) (encInverseScoreAnswer capacity)
      ScoreTerminalTour.encProbeReply :=
  let k := scoreProc e m walk capacity N K c θ b precision node
  let call := k.mapAsk (Sum.inr ∘ Prod.snd) (budget_sumInr (snd _ _))
  let reply := call.mapAns scoreAnswer
    (sumElim (budget_const (Sum.inl false : OrdinalStack.Reply capacity)) (budget_id (.refl _)))
  reply.map (Sum.inr ∘ Prod.snd) (budget_sumInr (snd _ _))

private def emptyScoreInput (K : ℕ) : (KeptVisitInput × SourceTour.Node K) × ℕ :=
  ((⟨0, 0, 0⟩, .motion (.complete [])), 0)

/-- Execute a recovered inverse read only after checking the live word. A missing replay
or rejected guard gives a negative reply. The score reader carries its own local frame
and uses the shared evaluator for row and arithmetic calls. -/
def inverseScoreProc (e : NumExpr RowOutputInput) (m walk capacity N K : ℕ) (c : RowAccessClass)
    (θ : ℝ) (b precision : ℕ) (node : Option e.ScheduledNode := none) :
    Proc (encOption (encScoreInput K)) (encInverseScoreRequest e capacity)
      (encInverseScoreAnswer capacity) ScoreTerminalTour.encProbeReply :=
  let k := inverseBody e m walk capacity N K c θ b precision node
  let guarded := k.askGuard (.inl ()) (.inl false) admitsRead
    (sumElim (budget_id (.refl _)) (budget_const false))
  let hp := budget_id (enc := encOption (encScoreInput K)) (.refl _)
  let lifted : Proc (encOption (encScoreInput K)) (encInverseScoreRequest e capacity)
      (encInverseScoreAnswer capacity) ScoreTerminalTour.encProbeReply :=
    guarded.comap (fun q => q.getD (emptyScoreInput K))
      (budget_optionGetD (emptyScoreInput K) hp)
  lifted.guard (.inl false) (budget_optionIsSome hp)

/-- The live guard either rejects without any score call or runs the retained-score reader
at the replayed source and place. A missing replay makes no calls at all. -/
theorem inverseScoreProc_runsTo {S : Type} (e : NumExpr RowOutputInput) (m walk capacity N K : ℕ)
    (c : RowAccessClass) (θ : ℝ) (b precision : ℕ)
    (input : Option ((KeptVisitInput × SourceTour.Node K) × ℕ)) (s : ℕ × S)
    (oracle : Unit ⊕ Request e capacity → ℕ × S →
      (Bool ⊕ OrdinalStack.Reply capacity) × (ℕ × S))
    (hguard : input.isSome → oracle (.inl ()) s = (.inl (decide (s.1 = 0)), s))
    (read : ((KeptVisitInput × SourceTour.Node K) × ℕ) → Dig)
    (node : Option e.ScheduledNode := none)
    (hread : ∀ params, input = some params → s.1 = 0 →
      let k := scoreProc e m walk capacity N K c θ b precision node
      let scoreOracle := fun req live =>
        (oracle (.inr req) live).map (Sum.elim (fun _ => .inl false) id) id
      k.raw.RunsTo params scoreOracle (k.start params, none) s (read params, s)) :
    let k := inverseScoreProc e m walk capacity N K c θ b precision node
    k.raw.RunsTo input oracle (k.start input, none) s
      (if s.1 = 0 then input.elim (.inl false) (fun p => .inr (read p)) else .inl false, s) := by
  intro k
  have h := k.runsTo_raw input oracle s
  suffices he : (k.script input).run oracle s =
      (if s.1 = 0 then input.elim (.inl false) (fun p => .inr (read p)) else .inl false, s) by
    rwa [he] at h
  change ((inverseScoreProc e m walk capacity N K c θ b precision node).script input).run
    oracle s = _
  rw [inverseScoreProc, Proc.run_guard]
  cases input with
  | none => by_cases hw : s.1 = 0 <;> simp [hw]
  | some params =>
    rw [show (some params).isSome = true from rfl, ite_eq_left rfl, Proc.script_comap]
    change ((Proc.askGuard (inverseBody e m walk capacity N K c θ b precision node) _ _ _ _).script
      params).run oracle s = _
    rw [Proc.askGuard_script (inverseBody e m walk capacity N K c θ b precision node)
      (.inl ()) (.inl false) admitsRead
      (sumElim (budget_id (.refl _)) (budget_const false)) params, Script.run_ask, hguard rfl]
    by_cases hw : s.1 = 0
    · simp only [hw, decide_true, admitsRead, Sum.elim_inl, id_eq, ↓reduceIte, Option.elim_some]
      rw [inverseBody, Proc.script_map, Script.run_bind]
      let scoreOracle := fun req live => (oracle (.inr req) live).map scoreAnswer id
      let mapped := fun req live => (oracle req live).map scoreAnswer id
      rw [Proc.run_mapAns _ _ (oracle := mapped) (fun _ _ => rfl)]
      rw [Script.run_ret]
      let base := scoreProc e m walk capacity N K c θ b precision node
      change Prod.map Sum.inr id (((base.script params).mapAsk Sum.inr).run mapped s) = _
      rw [Proc.run_mapAsk Sum.inr _ (oracle := scoreOracle) (fun _ _ => rfl),
        (base.runsTo_raw params scoreOracle s).unique (hread params rfl hw)]
      rfl
    · simp [hw, admitsRead, Script.run_ret]

/-- The scored tour's inverse probe can use the composed retained-score run as its digit
callback. The live guard rejects malformed words before any row read. -/
theorem inverseProbe_runsTo_with_score {S φ β : Type}
    (motion : Tour S (SourceTour.Node K) (SourceTour.Candidate K) φ β)
    (motionReply : φ → S → β × S) (e : NumExpr RowOutputInput)
    (walk capacity N : ℕ) (kind : RowAccessClass) (θ : ℝ) (b precision : ℕ)
    (root : Context m) (q : KeptVisitInput) (hq : root.query = some q)
    (t : ℕ) (origin : SourceTour.Node K) (i w : ℕ) (digit : Dig) (s : ℕ × S)
    (read : SourceTour.Node K → S → ℕ → Dig)
    (oracle : Unit ⊕ Request e capacity → ℕ × S →
      (Bool ⊕ OrdinalStack.Reply capacity) × (ℕ × S))
    (hguard : oracle (.inl ()) s = (.inl (decide (s.1 = 0)), s))
    (hread : ∀ origin j, s.1 = 0 →
      let body := scoreProc e m walk capacity N K kind θ b precision
      let params := ((q, origin), j)
      let ask := fun req live => (oracle (.inr req) live).map (Sum.elim (fun _ => .inl false) id) id
      body.raw.RunsTo params ask (body.start params, none) s (read origin s.2 j, s)) :
    let k := ScoreTerminalTour.inverseProbe
      (encK := SourceTour.encNode K) (encI := SourceTour.encCandidate K)
    let waiting := ScoreTerminalTour.Request.pre (.score origin (.pending i w digit)) (.score .read)
    let score := inverseScoreProc e m walk capacity N K kind θ b precision
    let routed : ScoreTerminalTour.ProbeRequest → ℕ × S →
        (Bool ⊕ Dig) × (ℕ × S) :=
      fun tag live => match tag with
        | .guard => (.inl (ScoreTerminalTour.inverseProbeOffset t waiting live.1).isSome, live)
        | .digit => (score.script (replayedScoreInput root t waiting)).run oracle live
    k.raw.RunsTo waiting routed (k.start waiting, none) s
      (ScoreTerminalTour.reply motion t read motionReply waiting s) := by
  intro k waiting score routed
  exact (ScoreTerminalTour.inverseProbe_runsTo motion t read motionReply routed origin i w digit s
    rfl (fun a j hoff => by
      have hw : s.1 = 0 := by
        by_contra hn
        rw [ScoreTerminalTour.inverseProbeOffset_ne_zero t waiting hn] at hoff
        cases hoff
      have hselect : replayedScoreInput root t waiting = some ((q, a), t + 4 - j) :=
        replayedScoreInput_of_offset hq (ScoreTerminalTour.digitOffset_of_inverseProbeOffset t hoff)
      change (score.script (replayedScoreInput root t waiting)).run oracle s = _
      rw [hselect]
      have h := inverseScoreProc_runsTo e m walk capacity N K kind θ b precision
        (some ((q, a), t + 4 - j)) s oracle (fun _ => hguard)
        (fun ⟨(_, source), place⟩ => read source s.2 place) none
        (fun params he valid => by
          obtain rfl := Option.some.inj he
          exact hread a (t + 4 - j) valid)
      simpa only [hw, ↓reduceIte, Option.elim_some] using
        (score.runsTo_raw (some ((q, a), t + 4 - j)) oracle s).unique h)).1

/-- A guarded digit read saves an empty guard frame. A recursive call carries the
retained-score frame and its original request, each with a dispatch tag. -/
theorem inverseScoreProc_saves (e : NumExpr RowOutputInput) (m walk capacity N K : ℕ)
    (c : RowAccessClass) (θ : ℝ) (b precision : ℕ) (node : Option e.ScheduledNode := none) :
    let k := inverseScoreProc e m walk capacity N K c θ b precision node
    let body := scoreProc e m walk capacity N K c θ b precision node
    ∀ {input : Option ((KeptVisitInput × SourceTour.Node K) × ℕ)} {z : k.Z}
      {req : Unit ⊕ Request e capacity}, k.Saves input z req →
      ∃ params, input = some params ∧
        ((req = .inl () ∧ (k.enc z).length = 0) ∨
          ∃ source frame, req = .inr source ∧ body.Saves params frame source ∧
            (k.enc z).length + 2 * (encInverseScoreRequest e capacity req).length + 1 =
              (body.enc frame).length + 2 * (encRequest e capacity source).length + 4) := by
  intro k body input z req hs
  cases input with
  | none => exact False.elim hs
  | some params =>
    refine ⟨params, rfl, ?_⟩
    rcases Proc.askGuard_saves (inverseBody e m walk capacity N K c θ b precision node)
        (.inl ()) (.inl false) admitsRead
        (sumElim (budget_id (.refl _)) (budget_const false))
        (p := params) (q := req) hs with h | ⟨frame, hf, hlen⟩
    · exact .inl h
    · obtain ⟨source, hsource, rfl⟩ : ∃ source, body.Saves params frame source ∧
          req = .inr source := hf
      refine .inr ⟨source, frame, rfl, hsource, ?_⟩
      change (k.enc z).length = (body.enc frame).length + 1 at hlen
      rw [hlen]
      simp only [encInverseScoreRequest, encSum_inr, List.length_cons]
      omega

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack.RowOutputStack

end
