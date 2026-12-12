/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ScoreStack
public import CslibFrontier.Computability.StreamArithmetic.ScoreBucketProc
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ScoreStack
import all CslibFrontier.Computability.StreamArithmetic.ScoreTerminalTour
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Run the inverse probe with a native retained-score callback

The original tally dispatcher supplies the probe and the restoring guard.
Its digit request enters the shared-stack score controller and keeps the
rest of its place budget. The row evaluator supplies the ordinary row calls.

The bucket-rank controller addresses the same tally entry at both precisions.
Its saved phase carries the first residue, while the active word stays in shared state.
A protocol supplies the tally entry, precision marker and count decoder. The
scored row and terminal evaluators use the same controller and call proofs.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack.ScoreStack

open Cslib.StreamArithmetic Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open ScoreTerminalTour (ProbeRequest inverseProbeCallback)
open ScoreTerminalTour.RoutedTally (encParams encOtherInput encPrecisionSelection)

variable {α TPar RPar S φ β : Type} {encA : α ↪ List Bool} {encT : TPar ↪ List Bool}
  {encR : RPar ↪ List Bool} {encS : S ↪ List Bool} {e : NumExpr RowOutputInput}
  {m K capacity : ℕ}

local notation "ScoreQuery" k:arg =>
    ScoreTerminalTour.Request (SourceTour.Node k) (SourceTour.Candidate k)

variable (place : TPar → ℕ)
  (hplace : ComputableInSpace place encT encNat fun p => (encT p).length)
  (other : TPar × ScoreQuery K × (ℕ × S) →
    ScoreTerminalTour.Answer (SourceTour.Node K) × (ℕ × S))
  (hother : ComputableInSpace other
    (encOtherInput encT (SourceTour.encNode K) (SourceTour.encCandidate K) encS)
    (encPair (SourceTour.encScoredAnswer K) (encPair encNat encS))
    fun x => (encOtherInput encT (SourceTour.encNode K) (SourceTour.encCandidate K) encS
      x).length)
  (init : α → TPar) (hinit : ComputableInSpace init encA encT fun a => (encA a).length.log2)
  (tally : RawProc encT (SourceTour.encScoredQuery K)
    (SourceTour.encScoredAnswer K) (SourceTour.encScoredAnswer K))
  (row : ProcSystem encA encR (RowOutputStack.encRequest e capacity)
    (OrdinalStack.encReply capacity) encS)
  (walk N : ℕ) (classify : RowAccessClass) (θ : ℝ) (b precision : ℕ)
  (rowContext : RPar → Context m)
  (hcontext : ComputableInSpace rowContext encR encContext fun r => (encR r).length)

local notation "otherLeaf" => fun p q s => other (p, q, s)

include hother in
private theorem otherLeaf_space :
    ComputableInSpace (fun x => (otherLeaf) x.1 x.2.1 x.2.2)
      (encOtherInput encT (SourceTour.encNode K) (SourceTour.encCandidate K) encS)
      (encPair (SourceTour.encScoredAnswer K) (encPair encNat encS))
      fun x => (encOtherInput encT (SourceTour.encNode K) (SourceTour.encCandidate K) encS
        x).length :=
  hother

local notation "zeroRead" => fun _ _ _ _ => zeroDig

local notation "base" =>
  ScoreTerminalTour.RoutedTally.system (readAt := zeroRead)
    (other := otherLeaf) hplace (budget_const zeroDig) (otherLeaf_space other hother)
    init hinit tally

include hplace in
private theorem replayPlace_space :
    ComputableInSpace (fun x : TPar × ScoreQuery K => place x.1)
      (encParams encT (SourceTour.encNode K) (SourceTour.encCandidate K)) encNat
      fun x => (encParams encT (SourceTour.encNode K) (SourceTour.encCandidate K) x).length :=
  budget_comp_linear hplace (fst encT (SourceTour.encScoredQuery K))

local notation "joined" => system base row walk N classify θ b precision
  rowContext (fun x => place (Prod.fst x)) (hcontext) (replayPlace_space (K := K) place hplace)

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- Run the scored evaluator with the precision supplied by the rank's projected scope.
The same selector supplies the tally controller and the row's inverse digit request. -/
noncomputable def scoredSystemWithReplay
    (select : TPar × Option ℕ → TPar)
    (hselect : ComputableInSpace select (encPrecisionSelection encT) encT
      fun x => (encPrecisionSelection encT x).length) :
    ProcSystem encA
      (encParameters K (encParams encT (SourceTour.encNode K) (SourceTour.encCandidate K)) encR)
      (encRequest e K capacity) (encReply K capacity) (encPair encNat encS) :=
  let scopedBase := ScoreTerminalTour.RoutedTally.systemWithReplay (readAt := zeroRead)
    (other := otherLeaf) hplace (budget_const zeroDig) (otherLeaf_space other hother)
    init hinit select hselect tally
  system scopedBase row walk N classify θ b precision
    rowContext (place ∘ Prod.fst) hcontext (replayPlace_space (K := K) place hplace)

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- Use the input's default precision on the shared scored evaluator. -/
noncomputable abbrev scoredSystem :=
  scoredSystemWithReplay place hplace other hother init hinit tally row walk N classify θ b
    precision rowContext hcontext Prod.fst (fst encT (encOption encNat))

local notation "assembled" =>
  scoredSystem place hplace other hother init hinit tally row walk N classify θ b precision
    rowContext hcontext

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- The encoded allowance of a suspended probe on the common stack. It includes
the carried request and the extra space for the common dispatcher tag. -/
def probeAllowance (q : ScoreQuery K) : ℕ :=
  2 * (encTourCall K (.inr (.inl q))).length + 7 + (2 * Nat.card (joined).κ + 2)

section ScoredReplay

variable (select : TPar × Option ℕ → TPar)
  (hselect : ComputableInSpace select (encPrecisionSelection encT) encT
    fun x => (encPrecisionSelection encT x).length)

local notation "replayedTally" =>
  ScoreTerminalTour.RoutedTally.systemWithReplay (readAt := zeroRead)
    (other := otherLeaf) hplace (budget_const zeroDig) (otherLeaf_space other hother)
    init hinit select hselect tally

local notation "replayed" =>
  scoredSystemWithReplay place hplace other hother init hinit tally row walk N
    classify θ b precision rowContext hcontext select hselect

private def replayProbeKind : (replayedTally).κ := by
  change Bool
  exact true

local notation "baseProbe" =>
  replayProbeKind place hplace other hother init hinit tally select hselect

local notation "sharedProbe" =>
  tourKind (tourScope := TourScope.keep _ _) replayedTally row walk N classify θ b precision
    rowContext (place ∘ Prod.fst)
    hcontext (replayPlace_space (K := K) place hplace) baseProbe

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- The selected tour parameters depend on the replay markers in the scored calling history. -/
def replayedParams (a : α) (waiting : List (replayed).Frame) : TPar := by
  unfold scoredSystemWithReplay at waiting
  exact select (init a, ScoreTerminalTour.RoutedTally.replayPrecision
    (tourWaiting (tourScope := TourScope.keep _ _) replayedTally row walk N classify θ b
      precision rowContext (place ∘ Prod.fst)
      hcontext (replayPlace_space (K := K) place hplace) waiting))

local notation "selectedParams" => replayedParams place hplace other hother init hinit tally
  row walk N classify θ b precision rowContext hcontext select hselect

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- The fixed selector reads the ordinary tour parameters from the input. -/
theorem replayedParams_fixed (a : α) (waiting : List (assembled).Frame) :
    replayedParams place hplace other hother init hinit tally row walk N classify θ b precision
      rowContext hcontext Prod.fst (fst encT (encOption encNat)) a waiting = init a := by
  rfl

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- The active tour request and replayed precision determine the tour controller's parameters. -/
theorem replayed_tour_parameters (q : TourCall K) (waiting : List (replayed).Frame) (a : α) :
    ((replayed).par ((.inl q, waiting), a)).1 =
      (selectedParams a waiting, ScoreTerminalTour.RoutedTally.scoreRequest q) := by
  unfold scoredSystemWithReplay at *
  rw [system_tour_parameters (tourScope := TourScope.keep _ _),
    ScoreTerminalTour.RoutedTally.systemWithReplay_parameters]
  rfl

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
private theorem replayedParams_cons (a : α) (waiting : List (replayed).Frame)
    (q : TourCall K) (saved : Option (Σ k, ((replayed).proc k).Z))
    (h : ∀ t, q ≠ .inl (some t)) :
    selectedParams a ((.inl q, saved) :: waiting) = selectedParams a waiting := by
  unfold replayedParams scoredSystemWithReplay at *
  rw [tourWaiting_cons (tourScope := TourScope.keep _ _)]
  apply congrArg (fun t => select (init a, t))
  apply ScoreTerminalTour.RoutedTally.replayPrecision_append_of_no_marker [(q, none)]
  intro frame hf
  obtain rfl := List.mem_singleton.mp hf
  exact h

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
private theorem probeSaved (q : ScoreQuery K) (waiting : List (replayed).Frame) (a : α)
    (child : StackRequest e K capacity) :
    let query : TourCall K := .inr (.inl q)
    let params := (replayed).par ((.inl query, waiting), a)
    let probe := (replayed).proc sharedProbe
    ∀ {z : probe.Z}, probe.Saves params z child →
      ∃ sub : ProbeRequest, child = .inl (.inr (.inr sub)) ∧
        ((replayed).encFrame (.inl query, some ⟨sharedProbe, z⟩)).length + 1 ≤
          probeAllowance place hplace other hother init hinit tally row walk N classify θ b
            precision rowContext hcontext q := by
  intro query params probe z hs
  unfold scoredSystemWithReplay at *
  obtain ⟨r, frame, rfl, hs', hframe⟩ := system_tour_saves (tourScope := TourScope.keep _ _)
    replayedTally row walk N classify θ b precision rowContext (place ∘ Prod.fst) hcontext
    (replayPlace_space (K := K) place hplace)
    waiting a query baseProbe child hs
  change ((replayedTally).proc baseProbe).Saves params.1 frame r at hs'
  have hp : params.1 = (selectedParams a waiting, q) :=
    replayed_tour_parameters place hplace other hother init hinit tally row walk N classify θ b
      precision rowContext hcontext select hselect query waiting a
  rw [hp] at hs'
  obtain ⟨sub, rfl, hbaseLen⟩ := ScoreTerminalTour.RoutedTally.system_probe_saves
    (readAt := zeroRead) (other := otherLeaf) hplace (budget_const zeroDig)
    (otherLeaf_space other hother) hinit tally (selectedParams a waiting) q hs'
  refine ⟨sub, rfl, ?_⟩
  rw [hframe]
  have hlen := tourFrame_length_le (tourScope := TourScope.keep _ _) replayedTally row walk N
    classify θ b precision rowContext
    (place ∘ Prod.fst) hcontext
    (replayPlace_space (K := K) place hplace) query baseProbe frame
  have hcarry : ((replayedTally).encFrame (query, some ⟨baseProbe, frame⟩)).length + 1 ≤
      2 * (encTourCall K query).length + 7 := hbaseLen
  let extra := 2 * Nat.card (joined).κ + 2
  calc
    _ ≤ ((replayedTally).encFrame (query, some ⟨baseProbe, frame⟩)).length + extra + 1 :=
      Nat.add_le_add_right hlen 1
    _ = ((replayedTally).encFrame (query, some ⟨baseProbe, frame⟩)).length + 1 + extra :=
      Nat.add_right_comm _ _ _
    _ ≤ 2 * (encTourCall K query).length + 7 + extra := Nat.add_le_add_right hcarry _
    _ = _ := rfl

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- The scored evaluator's probe guard checks the live word at the waiting request
and restores the shared registers. -/
theorem scoredSystem_guard_leaf (q : ScoreQuery K) (waiting : List (replayed).Frame)
    (saved : Option (Σ k, ((replayed).proc k).Z)) (a : α) (s : ℕ × S)
    (hforward : ScoreTerminalTour.isForwardRead q = false) :
    let guard : StackRequest e K capacity := .inl (.inr (.inr .guard))
    (replayed).kind guard = none ∧
      (replayed).leaf (((guard, (.inl (.inr (.inl q)), saved) :: waiting), s), a) =
        (.inl (.inr (.inl (ScoreTerminalTour.inverseProbeOffset
          (place (selectedParams a waiting)) q s.1).isSome)), s) := by
  intro guard
  unfold scoredSystemWithReplay at *
  constructor
  · rfl
  · rw [system_tour_leaf (tourScope := TourScope.keep _ _),
      tourWaiting_cons (tourScope := TourScope.keep _ _),
      ScoreTerminalTour.RoutedTally.systemWithReplay_probe_leaf (hforward := hforward)]
    rfl

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- Execute one pending inverse-read probe on the common evaluator. The native
guard restores the state. Only an accepting guard needs a digit-call certificate.
The final reply is the scored traversal's inverse reply. -/
theorem scoredSystem_probe_calls
    (motion : Tour S (SourceTour.Node K) (SourceTour.Candidate K) φ β)
    (motionReply : φ → S → β × S) (read : SourceTour.Node K → S → ℕ → Dig)
    (origin : SourceTour.Node K) (i w : ℕ) (d : Dig) (a : α) (s : ℕ × S)
    (waiting : List (replayed).Frame) (digitFuel W : ℕ)
    (hstate : (encPair encNat encS s).length ≤ W)
    (hentryGuard : ((replayed).encFrame (.inl (.inr (.inr .guard)), none)).length ≤ W) :
    let q : ScoreQuery K := .pre (.score origin (.pending i w d)) (.score .read)
    let request : StackRequest e K capacity := .inl (.inr (.inl q))
    let t := place (selectedParams a waiting)
    let result := ScoreTerminalTour.reply motion t read motionReply q s
    let allowance := probeAllowance place hplace other hother init hinit tally row walk N
      classify θ b precision rowContext hcontext q
    ((replayed).encFrame (request, none)).length ≤ W →
    allowance + digitFuel ≤ W →
    ((ScoreTerminalTour.inverseProbeOffset t q s.1).isSome →
      ∀ saved : Option (Σ k, ((replayed).proc k).Z),
      Calls (replayed).body (replayed).encFrame (encPair encNat encS) a W
        ((request, saved) :: waiting) ((((.inl digitCall), none), none), s)
        digitFuel (.inl (.inr (inverseProbeCallback t q read .digit s).1), s)) →
    Calls (replayed).body (replayed).encFrame (encPair encNat encS) a W waiting
      (((request, none), none), s) (allowance + digitFuel) (.inl (.inl result.1), result.2) := by
  intro q request t result allowance hentry hW hdigit
  unfold scoredSystemWithReplay at *
  let originProc := ScoreTerminalTour.inverseProbe
    (encK := SourceTour.encNode K) (encI := SourceTour.encCandidate K)
  let query : TourCall K := .inr (.inl q)
  let evaluator := system replayedTally row walk N classify θ b precision
    rowContext (place ∘ Prod.fst) hcontext (replayPlace_space (K := K) place hplace)
  let callback := inverseProbeCallback t q read
  let baseOracle : TourCall K → ℕ × S →
      (ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) × (ℕ × S) :=
    fun r live => match r with
      | .inr (.inr tag) => (callback tag live).map Sum.inr id
      | _ => (.inl none, live)
  let oracle : StackRequest e K capacity → ℕ × S →
      ((ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) ⊕
        OrdinalStack.Reply capacity) × (ℕ × S) :=
    fun r live => match r with
      | .inl r => (baseOracle r live).map Sum.inl id
      | .inr _ => (.inr (.inl false), live)
  have hsemantic : originProc.raw.RunsTo q callback (originProc.start q, none) s result := by
    refine (ScoreTerminalTour.inverseProbe_runsTo motion t read motionReply callback
      origin i w d s rfl ?_).1
    intro k j hj
    change (Option.elim (ScoreTerminalTour.inverseProbeOffset t q s.1) (Sum.inl (β := Dig) false)
      (fun (u, n) => Sum.inr (α := Bool) (read u s.2 (t + 4 - n))), s) = _
    rw [hj]
    rfl
  let baseTag := baseProbe
  let tag := sharedProbe
  let params := evaluator.par ((request, waiting), a)
  have hparams : params.1 = (selectedParams a waiting, q) :=
    replayed_tour_parameters place hplace other hother init hinit tally row walk N classify θ b
      precision rowContext hcontext select hselect query waiting a
  have hbase := ScoreTerminalTour.RoutedTally.system_probe_runsTo
    (readAt := zeroRead) (other := otherLeaf) hplace (budget_const zeroDig)
    (otherLeaf_space other hother) hinit tally (selectedParams a waiting) q s result
    callback baseOracle (fun _ _ => rfl) hsemantic
  have hrun := system_tour_runsTo (tourScope := TourScope.keep _ _) replayedTally row walk N
    classify θ b precision rowContext
    (place ∘ Prod.fst) hcontext (replayPlace_space (K := K) place hplace)
    waiting a query baseTag s (result.map Sum.inl id) baseOracle oracle (fun _ _ => rfl)
    (by
      let proc := (replayedTally).proc baseTag
      change proc.RunsTo params.1 baseOracle (proc.start params.1, none) s _
      rw [hparams]
      exact hbase)
  have hkind : evaluator.kind request = some tag := by
    rfl
  have hsaves (z : (evaluator.proc tag).Z) (child : StackRequest e K capacity)
      (hs : (evaluator.proc tag).Saves params z child) :
      ∃ sub : ProbeRequest, child = .inl (.inr (.inr sub)) ∧
        (evaluator.encFrame (request, some ⟨tag, z⟩)).length + 1 ≤ allowance := by
    exact probeSaved place hplace other hother init hinit tally row walk N classify θ b precision
      rowContext hcontext select hselect q waiting a child hs
  let Control := (evaluator.proc tag).Z ×
    Option ((ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) ⊕
      OrdinalStack.Reply capacity)
  let initial : Control := ((evaluator.proc tag).start params, none)
  let guard : StackRequest e K capacity := .inl (.inr (.inr .guard))
  let rejected : Control := (initial.1, some (.inl (.inr (.inl false))))
  let enabled := (ScoreTerminalTour.inverseProbeOffset t q s.1).isSome
  have hstart : (evaluator.proc tag).view (params, initial) =
      .inl (initial.1, guard) := rfl
  have hreject : (evaluator.proc tag).view (params, rejected) = .inr (.inl (.inl none)) := rfl
  let Ready c live := live = s ∧ (enabled ∨ c = initial ∨ c = rejected)
  apply evaluator.calls_raw_of_control (Inv := Ready) (oracle := oracle)
    (AnswerOk := fun _ => True) hkind rfl hrun hentry ?_
    (fun _ _ h => h.1 ▸ hstate) ?_ ⟨rfl, Or.inr (Or.inl rfl)⟩ trivial
  · intro z child hs
    obtain ⟨_, _, hcost⟩ := hsaves z child hs
    omega
  · intro c z child live hv hs ⟨hrest, hphase⟩
    subst live
    obtain ⟨sub, rfl, hcost⟩ := hsaves z child hs
    have disabled : ¬ enabled → c = initial := by
      intro nh
      rcases hphase with he | hc | hc
      · exact (nh he).elim
      · exact hc
      · rw [hc, hreject] at hv
        cases hv
    cases sub with
    | guard =>
      obtain ⟨hk, hleaf⟩ := scoredSystem_guard_leaf place hplace other hother init hinit tally
        row walk N classify θ b precision rowContext hcontext select hselect q waiting
        (some ⟨tag, z⟩) a s rfl
      refine ⟨⟨rfl, ?_⟩, 0, by omega, ?_⟩
      · by_cases he : enabled
        · exact Or.inl he
        · have hv' := hv
          rw [disabled he, hstart] at hv'
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Sum.inl.inj hv')
          have hb : enabled = false := Bool.eq_false_iff.mpr he
          refine Or.inr (Or.inr ?_)
          change ((_, some (.inl (.inr (.inl enabled)))) : Control) = rejected
          rw [hb]
      change Calls evaluator.body evaluator.encFrame (encPair encNat encS) a W
        ((request, some ⟨tag, z⟩) :: waiting) (((guard, none), none), s) 0
        (.inl (.inr (.inl (ScoreTerminalTour.inverseProbeOffset t q s.1).isSome)), s)
      rw [← hleaf]
      exact evaluator.calls_leaf hk hentryGuard hstate
    | digit =>
      have he : enabled := by
        by_contra hn
        rw [disabled hn, hstart] at hv
        obtain ⟨_, heq⟩ := Prod.mk.inj (Sum.inl.inj hv)
        unfold guard at heq
        cases heq
      refine ⟨⟨rfl, Or.inl he⟩, digitFuel, by omega, ?_⟩
      change Calls evaluator.body evaluator.encFrame (encPair encNat encS) a W
        ((request, some ⟨tag, z⟩) :: waiting) (((.inl digitCall, none), none), s)
        digitFuel (.inl (.inr (inverseProbeCallback t q read .digit s).1), s)
      exact hdigit he (some ⟨tag, z⟩)

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- A suspended inverse probe on the evaluator that replays precision. -/
def replayedProbeFrame (q : ScoreQuery K) (phase : Bool) : (replayed).Frame := by
  unfold scoredSystemWithReplay
  exact embedTourFrame (tourScope := TourScope.keep _ _) replayedTally row walk N classify θ b
    precision rowContext
    (place ∘ Prod.fst) hcontext (replayPlace_space (K := K) place hplace)
    (ScoreTerminalTour.RoutedTally.probeFrameWithReplay (readAt := zeroRead) (other := otherLeaf)
      hplace (budget_const zeroDig) (otherLeaf_space other hother) init hinit select hselect
      tally q phase)

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- Run a tour query on the scored evaluator. Pending inverse reads use the
guarded probe and its digit callback. Other queries use the supplied tour leaf. -/
theorem scoredSystem_query_calls
    (motion : Tour S (SourceTour.Node K) (SourceTour.Candidate K) φ β)
    (motionReply : φ → S → β × S) (read : SourceTour.Node K → S → ℕ → Dig)
    (q : ScoreQuery K) (a : α) (s : ℕ × S) (waiting : List (replayed).Frame)
    (digitFuel W : ℕ) (hstate : (encPair encNat encS s).length ≤ W)
    (hentryGuard : ((replayed).encFrame (.inl (.inr (.inr .guard)), none)).length ≤ W) :
    let request : StackRequest e K capacity := .inl (.inr (.inl q))
    let t := place (selectedParams a waiting)
    let result := ScoreTerminalTour.reply motion t read motionReply q s
    let allowance := probeAllowance place hplace other hother init hinit tally row walk N
      classify θ b precision rowContext hcontext q
    let fuel := if ScoreTerminalTour.usesProbe q then allowance + digitFuel else 0
    ((replayed).encFrame (request, none)).length ≤ W →
    fuel ≤ W →
    (ScoreTerminalTour.usesProbe q = false →
      other (selectedParams a waiting, q, s) = result) →
    (ScoreTerminalTour.isInverseRead q →
      (ScoreTerminalTour.inverseProbeOffset t q s.1).isSome →
      ∀ saved : Option (Σ k, ((replayed).proc k).Z),
        Calls (replayed).body (replayed).encFrame (encPair encNat encS) a W
          ((request, saved) :: waiting) (((.inl digitCall, none), none), s)
          digitFuel (.inl (.inr (inverseProbeCallback t q read .digit s).1), s)) →
    (ScoreTerminalTour.isForwardRead q →
      Calls (replayed).body (replayed).encFrame (encPair encNat encS) a W waiting
        (((request, none), none), s) fuel (.inl (.inl result.1), result.2)) →
    Calls (replayed).body (replayed).encFrame (encPair encNat encS) a W waiting
      (((request, none), none), s) fuel (.inl (.inl result.1), result.2) := by
  intro request t result allowance fuel hentry hW hother_eq hdigit hforward
  by_cases h : ScoreTerminalTour.usesProbe q
  · by_cases hfwd : ScoreTerminalTour.isForwardRead q
    · exact hforward hfwd
    have hinv : ScoreTerminalTour.isInverseRead q := by
      simpa [ScoreTerminalTour.usesProbe, Bool.eq_false_iff.mpr hfwd] using h
    have hf : fuel = allowance + digitFuel := ite_eq_left h
    rw [hf] at hW ⊢
    obtain ⟨origin, i, w, d, rfl⟩ := ScoreTerminalTour.isInverseRead_iff.mp hinv
    exact scoredSystem_probe_calls place hplace other hother init hinit tally row walk N
      classify θ b precision rowContext hcontext select hselect motion motionReply read
      origin i w d a s waiting digitFuel W hstate hentryGuard hentry hW (hdigit hinv)
  · have hn := Bool.eq_false_iff.mpr h
    have hf : fuel = 0 := ite_eq_right h
    rw [hf]
    unfold scoredSystemWithReplay at *
    let evaluator := system replayedTally row walk N classify θ b precision
      rowContext (place ∘ Prod.fst) hcontext (replayPlace_space (K := K) place hplace)
    have hk : evaluator.kind request = none := by
      change evaluator.kind (.inl (.inr (.inl q))) = none
      have hne : (Sum.inr (.inl q) : TourCall K) ≠ digitCall := by
        intro he
        unfold digitCall at he
        cases he
      rw [system_tour_kind (tourScope := TourScope.keep _ _) _ _ _ _ _ _ _ _ _ _ _ _ _ hne]
      have dispatch : (replayedTally).kind (.inr (.inl q)) =
          if ScoreTerminalTour.usesProbe q then
            some (baseProbe) else none := by
        exact ScoreTerminalTour.RoutedTally.system_query_kind
          (readAt := zeroRead) (other := otherLeaf)
          hplace (budget_const zeroDig) (otherLeaf_space other hother) hinit tally q
      rw [dispatch, ite_eq_right h]
      rfl
    have hr : evaluator.leaf (((request, waiting), s), a) = (.inl (.inl result.1), result.2) := by
      change evaluator.leaf ((((.inl (.inr (.inl q)), waiting), s), a)) = _
      rw [system_tour_leaf (tourScope := TourScope.keep _ _)]
      change ((other (selectedParams a waiting, q, s)).map Sum.inl id).map Sum.inl id = _
      rw [hother_eq hn]
      rfl
    rw [← hr]
    exact evaluator.calls_leaf hk hentry hstate

local notation "baseTally" =>
  ScoreTerminalTour.RoutedTally.tallyKind (readAt := zeroRead) (other := otherLeaf)
    hplace (budget_const zeroDig) (otherLeaf_space other hother) hinit tally

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- The scored tally frame on the evaluator that replays precision. -/
def replayedTallyFrame (z : tally.Z) : (replayed).Frame := by
  unfold scoredSystemWithReplay
  exact embedTourFrame (tourScope := TourScope.keep _ _) replayedTally row walk N classify θ b
    precision rowContext
    (place ∘ Prod.fst) hcontext (replayPlace_space place hplace)
    (ScoreTerminalTour.RoutedTally.tallyFrameWithReplay (readAt := zeroRead) (other := otherLeaf)
      hplace (budget_const zeroDig) (otherLeaf_space other hother) init hinit select hselect
      tally z)

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- Interpret the raw tally under replayed parameters with certified tour requests on the
same evaluator. The bound includes each saved tally frame and its child's stack cost. -/
theorem replay_tally_calls (a : α) (p : TPar) (waiting : List (replayed).Frame)
    (s : ℕ × S) (out : ScoreTerminalTour.Answer (SourceTour.Node K) × (ℕ × S))
    (W fuel : ℕ) (Inv : ℕ × S → Prop)
    (oracle : ScoreQuery K → ℕ × S →
      ScoreTerminalTour.Answer (SourceTour.Node K) × (ℕ × S))
    (hparams : ((replayed).par ((.inl (.inl none), waiting), a)).1 = (p, .nop))
    (raw : tally.RunsTo p oracle (tally.start p, none) s out)
    (hentry : ((replayed).encFrame (.inl (.inl none), none)).length ≤ W)
    (hstate : ∀ live, Inv live → (encPair encNat encS live).length ≤ W)
    (hchildren : ∀ z q live, tally.Saves p z q → Inv live →
      let frame : (replayed).Frame := replayedTallyFrame place hplace other hother init hinit tally
        row walk N classify θ b precision rowContext hcontext select hselect z
      ((replayed).encFrame frame).length ≤ W ∧ Inv (oracle q live).2 ∧
        ∃ n, ((replayed).encFrame frame).length + 1 + n ≤ fuel ∧
          Calls (replayed).body (replayed).encFrame (encPair encNat encS) a W
            (frame :: waiting) (((.inl (.inr (.inl q)), none), none), live) n
            ((oracle q live).map (Sum.inl ∘ Sum.inl) id))
    (hs : Inv s) :
    Calls (replayed).body (replayed).encFrame (encPair encNat encS) a W waiting
      (((.inl (.inl none), none), none), s) fuel (out.map (Sum.inl ∘ Sum.inl) id) := by
  let request : StackRequest e K capacity := .inl (.inl none)
  let rootTag : (replayedTally).κ := by
    change Bool
    exact false
  let tag := tourKind (tourScope := TourScope.keep _ _) replayedTally row walk N classify θ b
    precision rowContext
    (place ∘ Prod.fst) hcontext (replayPlace_space place hplace) rootTag
  let params := (replayed).par ((request, waiting), a)
  let tour (q : TourCall K) (live : ℕ × S) :
      (ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) × (ℕ × S) :=
    (oracle (ScoreTerminalTour.RoutedTally.scoreRequest q) live).map Sum.inl id
  let common : StackRequest e K capacity → ℕ × S →
      ((ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) ⊕
        OrdinalStack.Reply capacity) × (ℕ × S) :=
    fun r live => match r with
      | .inl q => (tour q live).map Sum.inl id
      | .inr _ => (.inr (.inl false), live)
  have run := ScoreTerminalTour.RoutedTally.system_tally_runsTo
    (readAt := zeroRead) (other := otherLeaf) hplace (budget_const zeroDig)
    (otherLeaf_space other hother) hinit tally p s out oracle tour (fun _ _ => rfl) raw
  have lifted := system_tour_runsTo (tourScope := TourScope.keep _ _) replayedTally row walk N
    classify θ b precision rowContext
    (place ∘ Prod.fst) hcontext (replayPlace_space place hplace) waiting a (.inl none) rootTag
    s (out.map Sum.inl id) tour common (fun _ _ => rfl) (by
      let p' := ((replayed).par ((request, waiting), a)).1
      let proc := (replayedTally).proc rootTag
      have selection : p' = (p, .nop) := hparams
      change proc.RunsTo p' tour (proc.start p', none) s _
      rw [selection]
      exact run)
  have kind : (replayed).kind request = some tag := by
    unfold scoredSystemWithReplay
    rfl
  have saved (z : ((replayed).proc tag).Z) (child : StackRequest e K capacity)
      (hz : ((replayed).proc tag).Saves params z child) :
      ∃ source frame, child = .inl (.inr (.inl source)) ∧ tally.Saves p frame source ∧
        ((request, some ⟨tag, z⟩) : (replayed).Frame) =
          replayedTallyFrame place hplace other hother init hinit tally row walk N classify θ b
            precision rowContext hcontext select hselect frame := by
    obtain ⟨r, state, hr, hsave, he⟩ := system_tour_saves (tourScope := TourScope.keep _ _)
      replayedTally row walk N classify θ b
      precision rowContext (place ∘ Prod.fst) hcontext (replayPlace_space place hplace)
      waiting a (.inl none) rootTag child hz
    change ((replayedTally).proc rootTag).Saves
      ((replayed).par ((.inl (.inl none), waiting), a)).1 state r at hsave
    rw [hparams] at hsave
    obtain ⟨q, frame, rfl, hsrc, hframe⟩ :=
      ScoreTerminalTour.RoutedTally.system_tally_saves (readAt := zeroRead) (other := otherLeaf)
        hplace (budget_const zeroDig) (otherLeaf_space other hother) hinit tally p hsave
    refine ⟨q, frame, hr, hsrc, he.trans ?_⟩
    unfold replayedTallyFrame
    have heq : ((.inl none, some ⟨rootTag, state⟩) : (replayedTally).Frame) =
        ScoreTerminalTour.RoutedTally.tallyFrameWithReplay hplace (budget_const zeroDig)
          (otherLeaf_space other hother) init hinit select hselect tally frame := hframe
    exact congrArg (embedTourFrame (tourScope := TourScope.keep _ _) replayedTally row walk N
      classify θ b precision rowContext
      (place ∘ Prod.fst) hcontext (replayPlace_space place hplace)) heq
  apply (replayed).calls_raw (Inv := Inv) (oracle := common) kind rfl lifted
    hentry ?_ hstate ?_ hs trivial
  · intro z child hz
    obtain ⟨q, frame, _, hsrc, he⟩ := saved z child hz
    rw [he]
    exact (hchildren frame q s hsrc hs).1
  · intro z child live hz hlive
    obtain ⟨q, frame, rfl, hsrc, he⟩ := saved z child hz
    rw [he]
    exact (hchildren frame q live hsrc hlive).2


include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- Run a full scored traversal on the common evaluator from its raw tally run.
Every suspended tally frame and child is charged to the supplied traversal budget.
The inverse reads use the native probe with their own digit budgets. -/
theorem scoredSystem_tally_calls
    (motion : Tour S (SourceTour.Node K) (SourceTour.Candidate K) φ β)
    (motionReply : φ → S → β × S) (read : SourceTour.Node K → S → ℕ → Dig)
    (a : α) (s : ℕ × S) (out : ScoreTerminalTour.Answer (SourceTour.Node K) × (ℕ × S))
    (waiting : List (replayed).Frame) (n W : ℕ) (Inv : ℕ × S → Prop)
    (digitFuel : ScoreQuery K → ℕ × S → ℕ)
    (hs : Inv s) (hW : n ≤ W)
    (hstate : ∀ live, Inv live → (encPair encNat encS live).length ≤ W)
    (hentry : ((replayed).encFrame (.inl (.inl none), none)).length ≤ W)
    (hentryGuard : ((replayed).encFrame (.inl (.inr (.inr .guard)), none)).length ≤ W) :
    let p := selectedParams a waiting
    let t := place p
    let semantic := ScoreTerminalTour.reply motion t read motionReply
    let suspend := replayedTallyFrame place hplace other hother init hinit tally row walk N
      classify θ b precision rowContext hcontext select hselect
    let allowance := probeAllowance place hplace other hother init hinit tally row walk N
      classify θ b precision rowContext hcontext
    let childFuel := fun q live =>
      if ScoreTerminalTour.usesProbe q then allowance q + digitFuel q live else 0
    tally.RunsTo p semantic (tally.start p, none) s out →
    (∀ z q live, tally.Saves p z q → Inv live → Inv (semantic q live).2) →
    (∀ z q live, tally.Saves p z q → ScoreTerminalTour.usesProbe q = false →
      Inv live → other (p, q, live) = semantic q live) →
    (∀ z q, tally.Saves p z q →
      ((replayed).encFrame (.inl (.inr (.inl q)), none)).length ≤ W) →
    (∀ z q live, tally.Saves p z q → Inv live →
      ((replayed).encFrame (suspend z)).length + 1 + childFuel q live ≤ n) →
    (∀ z q live, tally.Saves p z q → Inv live → ScoreTerminalTour.isInverseRead q →
      (ScoreTerminalTour.inverseProbeOffset t q live.1).isSome →
      ∀ saved : Option (Σ k, ((replayed).proc k).Z),
        Calls (replayed).body (replayed).encFrame (encPair encNat encS) a W
          ((.inl (.inr (.inl q)), saved) :: suspend z :: waiting)
          (((.inl digitCall, none), none), live) (digitFuel q live)
          (.inl (.inr (inverseProbeCallback t q read .digit live).1), live)) →
    (∀ z q live, tally.Saves p z q → Inv live → ScoreTerminalTour.isForwardRead q →
      Calls (replayed).body (replayed).encFrame (encPair encNat encS) a W
        (suspend z :: waiting) (((.inl (.inr (.inl q)), none), none), live)
        (childFuel q live) (.inl (.inl (semantic q live).1), (semantic q live).2)) →
    Calls (replayed).body (replayed).encFrame (encPair encNat encS) a W waiting
      (((.inl (.inl none), none), none), s) n (.inl (.inl out.1), out.2) := by
  intro p t semantic suspend allowance childFuel hraw hinv hleaf hqueries hbudget hdigit hforward
  refine replay_tally_calls place hplace other hother init hinit tally row walk N classify θ b
    precision rowContext hcontext select hselect a p
    waiting s out W n Inv semantic
    (replayed_tour_parameters place hplace other hother init hinit tally row walk N classify θ b
      precision rowContext hcontext select hselect (.inl none) waiting a) hraw hentry hstate ?_ hs
  intro frame q live hsrc hlive
  change ((replayed).encFrame (suspend frame)).length ≤ W ∧ Inv (semantic q live).2 ∧ _
  have hb := hbudget frame q live hsrc hlive
  refine ⟨by omega, hinv frame q live hsrc hlive, childFuel q live, hb, ?_⟩
  have child := scoredSystem_query_calls place hplace other hother init hinit tally row walk N
    classify θ b precision rowContext hcontext select hselect motion motionReply read q a live
    (suspend frame :: waiting) (digitFuel q live) W (hstate live hlive) hentryGuard
  have hp : selectedParams a (suspend frame :: waiting) = p := by
    exact replayedParams_cons place hplace other hother init hinit tally row walk N
      classify θ b precision rowContext hcontext select hselect a waiting (.inl none)
      (suspend frame).2 (by intro _ ht; cases ht)
  dsimp only at child
  rw [hp] at child
  exact child (hqueries frame q hsrc) (by change childFuel q live ≤ W; omega)
    (fun hn => hleaf frame q live hsrc hn hlive) (hdigit frame q live hsrc hlive)
    (hforward frame q live hsrc hlive)

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- The selected digit replays the immediate probe request, using the same row
context as the stack before the probe was suspended. -/
theorem scoredSystem_digit_input (waiting : List (replayed).Frame) (a : α)
    (q : ScoreQuery K) (saved : Option (Σ k, ((replayed).proc k).Z)) :
    let evaluator := replayed
    let rowPar := (fun (_, rp, _) => rp) (evaluator.par ((.inl digitCall, waiting), a))
    let parent : evaluator.Frame := (.inl (.inr (.inl q)), saved)
    let (_, _, input) := evaluator.par ((.inl digitCall, parent :: waiting), a)
    input = RowOutputStack.replayedScoreInput (rowContext rowPar)
      (place (selectedParams a waiting)) q := by
  intro evaluator rowPar parent
  let params := evaluator.par ((.inl digitCall, parent :: waiting), a)
  have ht := replayed_tour_parameters place hplace other hother init hinit tally row walk N
    classify θ b precision rowContext hcontext select hselect digitCall (parent :: waiting) a
  have hp := replayedParams_cons place hplace other hother init hinit tally row walk N
    classify θ b precision rowContext hcontext select hselect a waiting (.inr (.inl q)) saved
    (by intro _ he; cases he)
  have hr := system_digit_row_parameters (tourScope := TourScope.keep _ _) replayedTally row walk
    N classify θ b precision
    rowContext (place ∘ Prod.fst) hcontext (replayPlace_space place hplace)
    waiting a (.inr (.inl q)) saved
  change (fun (_, _, input) => input) params = _
  calc
    _ = RowOutputStack.replayedScoreInput (rowContext ((fun (_, rp, _) => rp) params))
        (place (Prod.fst params.1)) q := by
      exact system_digit_parameters (tourScope := TourScope.keep _ _) replayedTally row walk N
        classify θ b precision
        rowContext (place ∘ Prod.fst) hcontext (replayPlace_space place hplace) waiting a q saved
    _ = _ := by
      have tour : Prod.fst params.1 = selectedParams a waiting :=
        (congrArg Prod.fst ht).trans hp
      rw [tour]
      exact congrArg (fun rp => RowOutputStack.replayedScoreInput (rowContext rp)
        (place (selectedParams a waiting)) q) hr

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- The row requests visible below the scored tally and digit controllers. -/
def scoredRowWaiting (waiting : List (replayed).Frame) : List row.Frame :=
  rowWaiting (tourScope := TourScope.keep _ _) replayedTally row walk N classify θ b precision
    rowContext (fun x => place x.1) hcontext (replayPlace_space (K := K) place hplace) waiting

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- An accepted inverse probe invokes the retained-score reader at its decoded
source and digit place. Certificates on the original row evaluator discharge its
saved row requests. The encoded budget includes the translation of their waiting
frames and the live tally word. -/
theorem scoredSystem_selected_digit_calls
    (waiting : List (replayed).Frame) (a : α) (s : ℕ × S)
    (q : ScoreQuery K) (saved : Option (Σ k, ((replayed).proc k).Z))
    (query : KeptVisitInput) (origin : SourceTour.Node K) (i : ℕ)
    (read : SourceTour.Node K → S → ℕ → Dig)
    (fuel W rowBound : ℕ) (need : RowOutputStack.Request e capacity → ℕ)
    (rowReply : RowOutputStack.Request e capacity → S → OrdinalStack.Reply capacity × S)
    (hpar : ∀ r l, row.par ((r, l.map fun f => (f.1, none)), a) = row.par ((r, l), a))
    (hleaf : ∀ r l live, row.leaf (((r, l.map fun f => (f.1, none)), live), a) =
      row.leaf (((r, l), live), a))
    (hoff : ScoreTerminalTour.inverseProbeOffset (place (selectedParams a waiting)) q s.1 =
      some (origin, i))
    (hstate : (encPair encNat encS s).length ≤ W)
    (hentry : ((replayed).encFrame (.inl digitCall, none)).length ≤ W)
    (hguard : ((replayed).encFrame (.inr (.inl ()), none)).length ≤ W)
    (hguardFuel : 3 ≤ fuel) :
    let evaluator := replayed
    let rowPar := (fun (_, rp, _) => rp) (evaluator.par ((.inl digitCall, waiting), a))
    let parent : evaluator.Frame := (.inl (.inr (.inl q)), saved)
    let digitWaiting := parent :: waiting
    let rowStack := scoredRowWaiting place hplace other hother init hinit tally row walk N
      classify θ b precision rowContext hcontext select hselect waiting
    let rowFactor := 2 * Nat.card evaluator.κ + 5
    let credit := 2 * (encRequest e K capacity (.inl digitCall)).length +
      2 * Nat.card evaluator.κ + 5
    let j := place (selectedParams a waiting) + 4 - i
    let score := RowOutputStack.scoreProc e m walk capacity N K classify θ b precision
    (rowContext rowPar).query = some query →
    credit + fuel ≤ W →
    rowFactor * (rowBound + 1) + 2 * (encNat s.1).length + 1 ≤ W →
    let readRow := fun r live => (rowReply r live.2).map id (live.1, ·)
    score.raw.RunsTo ((query, origin), j) readRow
      (score.start ((query, origin), j), none) s (read origin s.2 j, s) →
    (∀ frame r, score.Saves ((query, origin), j) frame r →
      (score.enc frame).length + 2 * (RowOutputStack.encRequest e capacity r).length + 4 +
        rowFactor * need r ≤ fuel) →
    (∀ frame r, score.Saves ((query, origin), j) frame r →
      (rowReply r s.2).2 = s.2 ∧
        Calls row.body row.encFrame encS a rowBound rowStack (((r, none), none), s.2)
          (need r) (rowReply r s.2)) →
    Calls evaluator.body evaluator.encFrame (encPair encNat encS) a W digitWaiting
      (((.inl digitCall, none), none), s) (credit + fuel)
      (.inl (.inr (inverseProbeCallback (place (selectedParams a waiting)) q read .digit s).1),
        s) := by
  intro evaluator rowPar parent digitWaiting rowStack rowFactor credit j score
    hquery hW hrowBound readRow hscore hcost hrow
  have hw : s.1 = 0 := by
    by_contra hn
    rw [ScoreTerminalTour.inverseProbeOffset_ne_zero _ _ hn] at hoff
    cases hoff
  let input := (fun (_, _, input) => input) (evaluator.par ((.inl digitCall, digitWaiting), a))
  have hinput : input = some ((query, origin), j) :=
    (scoredSystem_digit_input place hplace other hother init hinit tally row walk N classify θ b
      precision rowContext hcontext select hselect waiting a q saved).trans
      (RowOutputStack.replayedScoreInput_of_offset hquery
        (ScoreTerminalTour.digitOffset_of_inverseProbeOffset _ hoff))
  let model : Unit ⊕ RowOutputStack.Request e capacity → ℕ × S →
      (Bool ⊕ OrdinalStack.Reply capacity) × (ℕ × S) :=
    fun r live => r.elim (fun _ => (.inl (decide (live.1 = 0)), live))
      (fun r => (readRow r live).map Sum.inr id)
  have hrun := RowOutputStack.inverseScoreProc_runsTo e m walk capacity N K classify θ b
    precision input s model (fun _ => rfl) (fun p => read p.1.2 s.2 p.2) none
    (fun p he _ => by
      obtain rfl : p = ((query, origin), j) := Option.some.inj (he.symm.trans hinput)
      exact hscore)
  rw [hinput, ite_eq_left hw] at hrun
  let digit := RowOutputStack.inverseScoreProc e m walk capacity N K classify θ b precision
  have hrun' : digit.raw.RunsTo input model (digit.start input, none) s
      (.inr (read origin s.2 j), s) := by
    rw [hinput]
    exact hrun
  have hreply : (inverseProbeCallback (place (selectedParams a waiting)) q read .digit s).1 =
      .inr (read origin s.2 j) := by
    unfold inverseProbeCallback
    rw [hoff]
    rfl
  rw [hreply]
  unfold scoredSystemWithReplay at *
  apply system_digit_calls (tourScope := TourScope.keep _ _) replayedTally row walk N classify θ
    b precision rowContext
    (fun x => place x.1) hcontext (replayPlace_space (K := K) place hplace) digitWaiting a s
    (.inr (read origin s.2 j)) fuel W (fun r => rowFactor * need r)
    model rfl hstate hentry hguard hW hrun'
  · intro frame source hs
    obtain ⟨p, hp, hsave | ⟨r, z, hr, hsave, he⟩⟩ :=
      RowOutputStack.inverseScoreProc_saves e m walk capacity N K classify θ b precision none hs
    · obtain ⟨rfl, hlen⟩ := hsave
      rw [hlen]
      exact hguardFuel
    · obtain rfl : p = ((query, origin), j) := Option.some.inj (hp.symm.trans hinput)
      obtain rfl := hr
      rw [he]
      exact hcost z r hsave
  · intro z r hs
    obtain ⟨source, frame, hr, hsave, _⟩ := system_digit_charge (tourScope := TourScope.keep _ _)
      replayedTally row walk N classify θ b precision rowContext (place ∘ Prod.fst) hcontext
      (replayPlace_space (K := K) place hplace) digitWaiting a (.inr (.inr r)) hs
    obtain rfl : source = .inr r := (Sum.inr.inj hr).symm
    obtain ⟨p, hp, hsave | ⟨r', frame', hr', hsave, _⟩⟩ :=
      RowOutputStack.inverseScoreProc_saves e m walk capacity N K classify θ b precision none hsave
    · obtain ⟨hn, _⟩ := hsave
      cases hn
    have he : r' = r := (Sum.inr.inj hr').symm
    subst r'
    obtain rfl : p = ((query, origin), j) := Option.some.inj (hp.symm.trans hinput)
    obtain ⟨hrestore, hcall⟩ := hrow frame' r hsave
    refine ⟨?_, ?_⟩
    · change (s.1, (rowReply r s.2).2) = s
      rw [hrestore]
    · apply system_row_calls (tourScope := TourScope.keep _ _) replayedTally row walk N
        classify θ b precision rowContext
        (fun x => place x.1) hcontext (replayPlace_space (K := K) place hplace)
        a hpar hleaf r _ _ s.1 hrowBound hcall
      change rowStack = rowStack.map (fun f => (f.1, none))
      exact (rowWaiting_erase (tourScope := TourScope.keep _ _) replayedTally row walk N classify
        θ b precision rowContext
        (fun x => place x.1) hcontext (replayPlace_space (K := K) place hplace) waiting).symm

end ScoredReplay

section InverseCharge

variable (select : TPar × Option ℕ → TPar)
  (hselect : ComputableInSpace select (encPrecisionSelection encT) encT
    fun x => (encPrecisionSelection encT x).length)

variable
  (motionFamily : TPar → Tour S (SourceTour.Node K) (SourceTour.Candidate K) φ β)
  (score : TPar → SourceTour.Node K → S → ℕ → Dig)
  (cap : TPar → ℕ) (valid : TPar → SourceTour.Node K → Prop)
  (target : TPar → SourceTour.Node K)
  (hcap : ComputableInSpace cap encT encNat fun p => (encT p).length)
  (htarget : ComputableInSpace target encT (SourceTour.encNode K) fun p => (encT p).length)

local notation "scoreFrame" k:arg =>
  ScoreTerminalTour.encFrame (SourceTour.encNode k) (SourceTour.encCandidate k)

local notation "scoreViewInput" et:arg k:arg =>
  Tour.encViewInput et (scoreFrame k) (SourceTour.encScoredAnswer k)

local notation "nativeTally" hv:arg =>
  ScoreTerminalTour.tallyProc motionFamily score place cap valid target hcap htarget hv

local notation "nativeBase" hv:arg =>
  ScoreTerminalTour.RoutedTally.system (readAt := zeroRead) (other := otherLeaf)
    hplace (budget_const zeroDig) (otherLeaf_space other hother) init hinit (nativeTally hv)

local notation "nativeStack" hv:arg =>
  scoredSystemWithReplay place hplace other hother init hinit (nativeTally hv)
    row walk N classify θ b precision rowContext hcontext select hselect

include hplace hother init hinit row walk N classify θ b precision rowContext hcontext
  hcap htarget in
/-- Both suspended frames on the common stack are paid for by the relative
offset and the carried probe request. The digit procedure keeps the full
absolute-place budget and any additional structural allowance. -/
theorem scoredSystem_digit_read_charges
    (hview : ComputableInSpace
      (fun (p, f, o) =>
        (ScoreTerminalTour.tour (motionFamily p) (place p) (score p)).act (cap p) f o)
      (scoreViewInput encT K)
      (Tour.encViewOutput (scoreFrame K)
        (SourceTour.encScoredQuery K) (SourceTour.encScoredAnswer K))
      fun x => ((scoreViewInput encT K) x).length)
    (extra : ℕ)
    {p : TPar} {origin : SourceTour.Node K} {word i D : ℕ}
    {q : ScoreQuery K}
    {f : Tour.Frame (ScoreTerminalTour.Node (SourceTour.Node K))
      (ScoreTerminalTour.Candidate (SourceTour.Candidate K))}
    (hs : (ScoreTerminalTour.tour (motionFamily p) (place p) (score p)).toControl.Saves
      (ScoreTerminalTour.Legal (motionFamily p) (place p) (valid p)) (cap p) f q)
    (hd : ScoreTerminalTour.digitOffset (place p) q word = some (origin, i))
    (hD : 660 ≤ D) :
    let z := ScoreTerminalTour.tallyState motionFamily score place cap valid target
      hcap htarget hview f
    let tf := replayedTallyFrame place hplace other hother init hinit (nativeTally hview)
      row walk N classify θ b precision rowContext hcontext select hselect z
    let pf := replayedProbeFrame place hplace other hother init hinit (nativeTally hview)
      row walk N classify θ b precision rowContext hcontext select hselect q true
    let j := place p + 4 - i
    let probeFuel := probeAllowance place hplace other hother init hinit (nativeTally hview)
      row walk N classify θ b precision rowContext hcontext q
    let overhead := 2 * Nat.card (nativeStack hview).κ + 2
    word = 0 ∧
      ((nativeStack hview).encFrame tf).length + 1 + (probeFuel + (D * j + extra)) ≤
        D * (place p + 4) + (678 + 48 * (SourceTour.encNode K origin).length +
          36 * Nat.card Dig + 8 * (encNat (cap p + 1)).length) + 2 * overhead + extra ∧
      ((nativeStack hview).encFrame pf).length + 1 + (D * j + extra) ≤
        probeFuel + (D * j + extra) := by
  intro z tf pf j probeFuel overhead
  let carry := 2 * (encTourCall K (.inr (.inl q))).length + 7
  have hc : probeFuel = carry + overhead := rfl
  obtain ⟨hw, ht, hp⟩ := ScoreTerminalTour.RoutedTally.digit_read_charges
    (motion := motionFamily) (readAt := zeroRead) (other := otherLeaf)
    hplace (budget_const zeroDig) (otherLeaf_space other hother) (init := init) hinit
    cap valid score target hcap htarget hview hs hd hD
  let baseTf := ScoreTerminalTour.RoutedTally.tallyFrame (readAt := zeroRead) (other := otherLeaf)
    hplace (budget_const zeroDig) (otherLeaf_space other hother) hinit (nativeTally hview) z
  let basePf := ScoreTerminalTour.RoutedTally.probeFrame (readAt := zeroRead) (other := otherLeaf)
    hplace (budget_const zeroDig) (otherLeaf_space other hother) hinit (nativeTally hview) q true
  have ht' : ((nativeStack hview).encFrame tf).length ≤
      ((nativeBase hview).encFrame baseTf).length + overhead :=
    embedTourFrame_length_le (tourScope := TourScope.keep _ _) (nativeBase hview) row walk N
      classify θ b precision rowContext
      (fun x => place (Prod.fst x)) hcontext (replayPlace_space (K := K) place hplace) baseTf
  have hp' : ((nativeStack hview).encFrame pf).length ≤
      ((nativeBase hview).encFrame basePf).length + overhead :=
    embedTourFrame_length_le (tourScope := TourScope.keep _ _) (nativeBase hview) row walk N
      classify θ b precision rowContext
      (fun x => place (Prod.fst x)) hcontext (replayPlace_space (K := K) place hplace) basePf
  change ((nativeBase hview).encFrame baseTf).length + 1 + (D * j + carry) ≤
    D * (place p + 4) + (678 + 48 * (SourceTour.encNode K origin).length + 36 * Nat.card Dig +
      8 * (encNat (cap p + 1)).length) at ht
  change ((nativeBase hview).encFrame basePf).length + 1 + D * j ≤ D * j + carry at hp
  refine ⟨hw, ?_, ?_⟩ <;> omega

end InverseCharge

namespace BucketRank

/-- A rank callback tags the pass before a local command or a base request. -/
abbrev PassCall (Q : Type) := Bool × (ScoreBucketProc.Request ⊕ Q)

/-- Frame the pass bit before the tagged local command or base request. -/
abbrev encPassCall {Q : Type} (eq : Q ↪ List Bool) : PassCall Q ↪ List Bool :=
  encPair encBool (encSum (encFinite ScoreBucketProc.Request) eq)

/-- The requested precision and an optional ordinary frame that remains in scope
while both passes run. -/
structure RankEntry (Q : Type) where
  /-- The requested place before applying the input-dependent roof. -/
  place : ℕ
  /-- An ordinary replay request, supplied to the underlying evaluator as a waiting frame. -/
  scope : Option Q

variable {Q : Type} in
/-- Frame the binary place before the optional ordinary request. -/
enc_structure encRankEntry (eq : Q ↪ List Bool) : RankEntry Q where
  place : encNat, scope : (encOption eq)

/-- Run a base request, start a rank, or run one action of a rank pass. -/
abbrev RoutedRequest (Q : Type) := Q ⊕ (RankEntry Q ⊕ PassCall Q)

/-- Tag the base request separately from the rank entry and pass callback. -/
abbrev encRoutedRequest {Q : Type} (eq : Q ↪ List Bool) : RoutedRequest Q ↪ List Bool :=
  encSum eq (encSum (encRankEntry eq) (encPassCall eq))

/-- The rank digit, a local word answer, or a reply from the base evaluator. -/
abbrev RoutedReply (B : Type) (k : ℕ) := Dig ⊕ (ScoreBucketProc.Answer k ⊕ B)

/-- Tag the digit separately from the local word answer and the base reply. -/
abbrev encRoutedReply {B : Type} (eb : B ↪ List Bool) (k : ℕ) : RoutedReply B k ↪ List Bool :=
  encSum encDig (encSum (encFinite (ScoreBucketProc.Answer k)) eb)

/-- The base evaluator's tally entry, precision marker and count reply, with the
workspace certificates needed to recognize and reconstruct them during replay. -/
structure Protocol {Q B : Type} (eq : Q ↪ List Bool) (eb : B ↪ List Bool) where
  /-- Start the tally using the current shared word and the replayed precision. -/
  tally : Q
  /-- Recognize a valid tally entry at the pass callback. -/
  isTally : Q → Bool
  /-- The tally test is linear in the encoded request. -/
  isTally_space : ComputableInSpace isTally eq encBool fun q => (eq q).length
  /-- Recover the rank's precision marker from its place and pass bit. -/
  marker : ℕ × Bool → Q
  /-- Reconstruct the marker in space linear in the binary place. -/
  marker_space : ComputableInSpace marker (encPair encNat encBool) eq
    fun x => (encPair encNat encBool x).length
  /-- Retain a base request when reconstructing history. Old precision markers are dropped. -/
  keep : Q → Bool
  /-- Decide whether to retain a request in linear space. -/
  keep_space : ComputableInSpace keep eq encBool fun q => (eq q).length
  /-- Extract the natural tally count from a base reply when present. -/
  count : B → Option ℕ
  /-- Decode a tally count in space linear in the encoded reply. -/
  count_space : ComputableInSpace count eb (encOption encNat) fun b => (eb b).length

private def routedPass {Q : Type} (tally : Q) (q : ScoreBucketProc.RankRequest) : PassCall Q :=
  (q.previous, match q.command with | .count => .inr tally | command => .inl command)

private def capped (k n : ℕ) : Fin (k + 1) :=
  ⟨min k n, Nat.lt_succ_of_le (min_le_left ..)⟩

private def decodeRouted {B : Type} (count : B → Option ℕ) (k : ℕ) :
    RoutedReply B k → Option (ScoreBucketProc.Answer k)
  | .inr (.inl r) => some r
  | .inr (.inr r) => (count r).elim none (fun n => some (.count (capped k n)))
  | .inl _ => none

private theorem decodeRouted_space {B : Type} {eb : B ↪ List Bool} (k : ℕ)
    (count : B → Option ℕ)
    (hcount : ComputableInSpace count eb (encOption encNat) fun b => (eb b).length) :
    ComputableInSpace (decodeRouted count k) (encRoutedReply eb k)
      (encOption (encFinite (ScoreBucketProc.Answer k)))
      fun r => (encRoutedReply eb k r).length := by
  let en := encNat
  have capSpace : ComputableInSpace (capped k) en (encFinite (Fin (k + 1)))
      fun n => (en n).length := by
    refine (budget_finite (encC := encFinite (Fin (k + 1))) id
      (budget_finMod (Nat.succ_pos k)
        (budget_natMin (budget_const k) (budget_id (enc := en) (.refl _))))).of_enc_eq ?_
    intro n
    congr 1
    apply Fin.ext
    exact (Nat.mod_eq_of_lt (capped k n).isLt).symm
  have entry := budget_optionSome
    (budget_finite (encC := encFinite (ScoreBucketProc.Answer k)) ScoreBucketProc.Answer.count
      capSpace)
  have number := budget_comp_linear (optionElim (encA := en) none entry) hcount
  refine (sumElim (budget_const (encIn := encDig) none)
    (sumElim (budget_optionSome (budget_id (.refl _))) number)).of_enc_eq ?_
  rintro (d | (r | b))
  · rfl
  · rfl
  · rfl

/-- Run the rank controller with count requests addressed to the base tally entry. -/
noncomputable def routedController {Q B : Type} {eq : Q ↪ List Bool} {eb : B ↪ List Bool}
    (protocol : Protocol eq eb) (k : ℕ) :
    RawProc encBool (encPassCall eq) (encRoutedReply eb k) (encRoutedReply eb k) :=
  ((ScoreBucketProc.rankProc k).mapAnswers (decodeRouted protocol.count k) Sum.inl
    (decodeRouted_space k protocol.count protocol.count_space)
    (budget_sumInl (budget_id (.refl _)))).mapAsk (routedPass protocol.tally ∘ Prod.snd)
      (budget_finite (encC := encPassCall eq) (routedPass protocol.tally) (snd encBool _))


variable {k : ℕ}

/-- A rank callback carries the pass tag and either a local word operation or an ordinary
request on the scored evaluator. -/
abbrev Call (e : NumExpr RowOutputInput) (K capacity : ℕ) :=
  Bool × (ScoreBucketProc.Request ⊕ StackRequest e K capacity)

/-- Encode the pass bit before the local command or scored request. -/
abbrev encCall (e : NumExpr RowOutputInput) (K capacity : ℕ) : Call e K capacity ↪ List Bool :=
  encPair encBool (encSum (encFinite ScoreBucketProc.Request) (encRequest e K capacity))

/-- The scored reply is a tour answer, probe payload, or ordinary row reply. -/
abbrev ScoredReply (K capacity : ℕ) :=
  (ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) ⊕ OrdinalStack.Reply capacity

/-- The shared rank evaluator returns a digit, a local word reply, or a scored reply. -/
abbrev Reply (K capacity k : ℕ) := Dig ⊕ (ScoreBucketProc.Answer k ⊕ ScoredReply K capacity)

/-- Tag the result separately from the local and scored replies. -/
abbrev encReply (K capacity k : ℕ) : Reply K capacity k ↪ List Bool :=
  encSum encDig (encSum (encFinite (ScoreBucketProc.Answer k))
    (ScoreStack.encReply K capacity))

/-- Project the rank's pass tag and output place to a tour precision marker. This request
belongs to the reconstructed history. The actual tally call remains tag-only. -/
def passScope (e : NumExpr RowOutputInput) (K capacity t : ℕ) (previous : Bool) :
    StackRequest e K capacity :=
  .inl (.inl (some (if previous then t - 1 else t)))

/-- Reconstruct the marker from the binary output place and the pass bit in linear space. -/
theorem passScope_space (e : NumExpr RowOutputInput) (K capacity : ℕ) :
    ComputableInSpace (fun x : ℕ × Bool => passScope e K capacity x.1 x.2)
      (encPair encNat encBool) (encRequest e K capacity)
      fun x => (encPair encNat encBool x).length :=
  let t := fst encNat encBool
  budget_sumInl (budget_sumInl (budget_optionSome
    (budget_ite (snd encNat encBool) (budget_natSub t (budget_const 1)) t)))

/-- The synthetic scope needs only the output place's binary length and its three tags. -/
theorem passScope_length (e : NumExpr RowOutputInput) (K capacity t : ℕ) (previous : Bool) :
    (encRequest e K capacity (passScope e K capacity t previous)).length ≤
      (encNat t).length + 3 := by
  change (encNat (if previous then t - 1 else t)).length + 3 ≤ _
  exact Nat.add_le_add_right (Turing.MultiTapeTM.length_encNat_mono (by split <;> omega)) 3

private def scoredCount : ScoredReply K capacity → Option ℕ
  | .inl (.inl (some (.inl n))) => some n
  | _ => none

private theorem scoredCount_space (K capacity : ℕ) :
    ComputableInSpace (scoredCount (K := K) (capacity := capacity))
      (ScoreStack.encReply K capacity) (encOption encNat)
      fun r => (ScoreStack.encReply K capacity r).length := by
  let node := ScoreTerminalTour.encNode (SourceTour.Node K) (SourceTour.encNode K)
  let number := budget_optionSome (budget_id (enc := encNat) (.refl _))
  let score := optionElim (encA := encSum encNat node) none (sumElim number (budget_const none))
  refine (sumElim (sumElim score (budget_const none)) (budget_const none)).of_enc_eq ?_
  rintro ((answer | probe) | rowReply)
  · rcases answer with _ | (count | next) <;> rfl
  · rfl
  · rfl

private def scoredTally : StackRequest e K capacity → Bool
  | .inl (.inl none) => true
  | _ => false

private theorem scoredTally_space (e : NumExpr RowOutputInput) (K capacity : ℕ) :
    ComputableInSpace (scoredTally (e := e) (K := K) (capacity := capacity))
      (encRequest e K capacity) encBool fun r => (encRequest e K capacity r).length := by
  let other := encSum (SourceTour.encScoredQuery K) (encFinite ProbeRequest)
  have tour := sumElim
    (optionElim (encA := encNat) (encE := encBool) true (budget_const false))
    (budget_const (encIn := other) false)
  refine (sumElim tour
    (budget_const (encIn := RowOutputStack.encInverseScoreRequest e capacity) false)).of_enc_eq ?_
  rintro (((_ | _) | _) | _) <;> rfl

private def scoredKeep : StackRequest e K capacity → Bool
  | .inl (.inl (some _)) => false
  | _ => true

private theorem scoredKeep_space (e : NumExpr RowOutputInput) (K capacity : ℕ) :
    ComputableInSpace (scoredKeep (e := e) (K := K) (capacity := capacity))
      (encRequest e K capacity) encBool fun r => (encRequest e K capacity r).length := by
  let other := encSum (SourceTour.encScoredQuery K) (encFinite ProbeRequest)
  have tour := sumElim
    (optionElim (encA := encNat) (encE := encBool) true (budget_const false))
    (budget_const (encIn := other) true)
  refine (sumElim tour
    (budget_const (encIn := RowOutputStack.encInverseScoreRequest e capacity) true)).of_enc_eq ?_
  rintro (((_ | _) | _) | _) <;> rfl

/-- Lift a rank protocol through a layer that embeds ordinary calls and replies
as the left alternatives. The added requests stay in the projected history. -/
def Protocol.liftLeft {Q B Q' B' : Type} {eq : Q ↪ List Bool} {eb : B ↪ List Bool}
    (protocol : Protocol eq eb) (eq' : Q' ↪ List Bool) (eb' : B' ↪ List Bool) :
    Protocol (encSum eq eq') (encSum eb eb') where
  tally := .inl protocol.tally
  isTally := Sum.elim protocol.isTally (fun _ => false)
  isTally_space := sumElim protocol.isTally_space (budget_const false)
  marker := Sum.inl ∘ protocol.marker
  marker_space := budget_sumInl protocol.marker_space
  keep := Sum.elim protocol.keep (fun _ => true)
  keep_space := sumElim protocol.keep_space (budget_const true)
  count := Sum.elim protocol.count (fun _ => none)
  count_space := sumElim protocol.count_space (budget_const none)

/-- The bucket-rank protocol for tour queries on the scored row evaluator. -/
def scoredProtocol (e : NumExpr RowOutputInput) (K capacity : ℕ) :
    Protocol (encRequest e K capacity) (ScoreStack.encReply K capacity) where
  tally := .inl (.inl none)
  isTally := scoredTally
  isTally_space := scoredTally_space e K capacity
  marker := fun (t, previous) => passScope e K capacity t previous
  marker_space := passScope_space e K capacity
  keep := scoredKeep
  keep_space := scoredKeep_space e K capacity
  count := scoredCount
  count_space := scoredCount_space K capacity

private abbrev route (q : ScoreBucketProc.RankRequest) : Call e K capacity :=
  routedPass (scoredProtocol e K capacity).tally q


private theorem route_length (e : NumExpr RowOutputInput) (K capacity : ℕ)
    (q : ScoreBucketProc.RankRequest) :
    (encCall e K capacity (route q)).length ≤ Nat.card ScoreBucketProc.Request + 7 := by
  have bound := (length_encFinite_lt q.command).le
  rcases q with ⟨previous, command⟩
  have bit : (encBool previous).length = 1 := rfl
  change (encPair encBool (encSum (encFinite ScoreBucketProc.Request)
    (encRequest e K capacity)) (route ⟨previous, command⟩)).length ≤ _
  rw [length_encPair]
  cases command with
  | count =>
    simp only [route, routedPass, scoredProtocol, ScoreStack.encRequest, encTourCall,
      ScoreTerminalTour.RoutedTally.encCall,
      encSum_inl, encSum_inr, encOption_none, List.length_cons, List.length_nil]
    omega
  | seed | lower | take =>
    simp only [route, routedPass, encSum_inl, List.length_cons]
    dsimp only at bound
    omega

/-- Run the rank controller with count requests addressed to the scored tally. The tally
child reconstructs the precision from the pass bit. The word stays in shared state. -/
noncomputable abbrev controller (e : NumExpr RowOutputInput) (K capacity k : ℕ) :
    RawProc encBool (encCall e K capacity) (encReply K capacity k) (encReply K capacity k) :=
  routedController (scoredProtocol e K capacity) k

/-- Apply a local word operation at the indicated pass's precision. A misplaced local
count preserves the word and returns a reply that cannot be read as a tally. -/
@[expose] def wordReply (k t : ℕ) (previous : Bool) (command : ScoreBucketProc.Request)
    (word : ℕ) : ScoreBucketProc.Answer k × ℕ :=
  (ScoreBucketProc.wordStep k (if previous then t - 1 else t) command word).getD
    (.positive false, word)

/-- Both passes use the same local word workspace. Only the seed operation allocates a word
of length proportional to the precision, and the previous pass uses at most that precision. -/
theorem budget_wordReply (k : ℕ) {X : Type} {encX : X ↪ List Bool}
    {B precision word : X → ℕ} {previous : X → Bool} {command : X → ScoreBucketProc.Request}
    (ht : ComputableInSpace precision encX encNat B) (hplace : precision ≼ B)
    (hprevious : ComputableInSpace previous encX encBool B)
    (hcommand : ComputableInSpace command encX (encFinite ScoreBucketProc.Request) B)
    (hword : ComputableInSpace word encX encNat B) :
    ComputableInSpace (fun x => wordReply k (precision x) (previous x) (command x) (word x))
      encX (encPair (encFinite (ScoreBucketProc.Answer k)) encNat) B := by
  let pass x := if previous x then precision x - 1 else precision x
  have hp : pass ≼ B := (BigOLe.of_le fun x => by
    dsimp only [pass]
    split
    · exact Nat.sub_le ..
    · rfl).trans hplace
  let ea := encFinite (ScoreBucketProc.Answer k)
  let er := encPair ea encNat
  have run := ScoreBucketProc.budget_wordStep k
    (budget_ite hprevious (budget_natSub ht (budget_const 1)) ht) hp hcommand hword
  have accept := optionElimSnd (budget_prod (budget_const (encB := ea) (.positive false))
    (budget_id (enc := encNat) (.refl _))) (snd encNat er)
  refine (budget_comp_linear accept (budget_prod hword run)).of_enc_eq ?_
  intro x
  unfold wordReply
  cases ScoreBucketProc.wordStep k (pass x) (command x) (word x) <;> rfl

/-- The local word operations keep the other shared registers live. The tally handles the
count callback and returns its ordinary natural count. -/
def oracle {S : Type} (t : ℕ)
    (tally : Bool → StackRequest e K capacity → ℕ × S →
      ScoredReply K capacity × ℕ × S) :
    Call e K capacity → ℕ × S → Reply K capacity k × ℕ × S
  | (previous, .inl command), (word, s) =>
    let (answer, next) := wordReply k t previous command word
    (.inr (.inl answer), next, s)
  | (previous, .inr q), s => (tally previous q s).map (Sum.inr ∘ Sum.inr) id

/-- Local commands update the shared word. Count replies use the base tally encoding. -/
def routedOracle {Q B S : Type} {k : ℕ} (t : ℕ) (encodeCount : ℕ → B)
    (count : Bool → ℕ × S → Fin (k + 1) × ℕ × S) :
    PassCall Q → ℕ × S → RoutedReply B k × ℕ × S
  | (previous, .inl cmd), (word, live) =>
    let (reply, next) := wordReply k t previous cmd word
    (.inr (.inl reply), next, live)
  | (previous, .inr _), live =>
    (count previous live).map (fun n => .inr (.inr (encodeCount n.val))) id

/-- A pass reply that decodes as the capped bucket count gives the requested rank digit.
Local word operations leave the other registers live, and the rank clears the word. -/
theorem routedController_runsTo {Q B : Type} {eq : Q ↪ List Bool} {eb : B ↪ List Bool}
    (protocol : Protocol eq eb) {S : Type} (k t : ℕ)
    (encodeCount : ℕ → B) (decodeCount : ∀ n, protocol.count (encodeCount n) = some n)
    (bucket : ℕ → ℕ → Fin (k + 1))
    (count : Bool → ℕ × S → Fin (k + 1) × ℕ × S) (word : ℕ) (s : S)
    (hcount : ∀ (previous : Bool) q, let u := if previous then t - 1 else t
      0 < q → q ≤ 2 ^ u → count previous (q, s) = (bucket u q, q, s)) :
    let machine := routedController protocol k
    let oracle := routedOracle (Q := Q) t encodeCount count
    machine.RunsTo (decide (t = 0)) oracle
      (machine.start (decide (t = 0)), none) (word, s)
      (.inl (scoreBucketRankDigit (fun u q => (bucket u q).val) k t), 0, s) := by
  intro machine oracle
  apply RawProc.RunsTo.mapAsk
  refine RawProc.RunsTo.mapAnswers (p := ScoreBucketProc.rankProc k)
    (c := ((ScoreBucketProc.rankProc k).start (decide (t = 0)), none))
    (ScoreBucketProc.rankProc_runsTo bucket t count word s hcount) ?_
  intro q live
  rcases q with ⟨previous, command⟩
  rcases live with ⟨w, memory⟩
  unfold ScoreBucketProc.rankOracle ScoreBucketProc.oracle
  cases command with
  | seed => exact ⟨rfl, rfl⟩
  | lower => exact ⟨rfl, rfl⟩
  | take => exact ⟨rfl, rfl⟩
  | count =>
    have h : capped k (count previous (w, memory)).1.val = (count previous (w, memory)).1 :=
      Fin.ext (min_eq_right (Nat.lt_succ_iff.mp (count previous (w, memory)).1.isLt))
    refine ⟨?_, rfl⟩
    change (protocol.count (encodeCount (count previous (w, memory)).1.val)).elim none
      (fun n => some (ScoreBucketProc.Answer.count (capped k n))) =
        some (ScoreBucketProc.Answer.count (count previous (w, memory)).1)
    rw [decodeCount]
    exact congrArg (fun r => some (ScoreBucketProc.Answer.count r)) h

/-- The pass callback has constant space for a fixed base protocol and rank cap. -/
private theorem routedController_saved_charge {Q B : Type}
    {eq : Q ↪ List Bool} {eb : B ↪ List Bool}
    (protocol : Protocol eq eb) (k : ℕ) :
    let machine := routedController protocol k
    ∃ C : ℕ, ∀ {atZero z q}, machine.Saves atZero z q →
      (machine.enc z).length + 2 * (encPassCall eq q).length + 1 ≤ C := by
  intro machine
  obtain ⟨sizeBound, bound⟩ := ScoreBucketProc.rankProc_lengths k
  let requestBound := Nat.card ScoreBucketProc.Request + (eq protocol.tally).length + 4
  refine ⟨sizeBound + 2 * requestBound, ?_⟩
  intro atZero z q saved
  change ∃ r, (ScoreBucketProc.rankProc k).Saves atZero z r ∧
    q = routedPass protocol.tally r at saved
  obtain ⟨⟨previous, command⟩, _, rfl⟩ := saved
  have localBound := bound z ⟨previous, command⟩ (.positive true)
  have length := (length_encFinite_lt command).le
  have bit : (encBool previous).length = 1 := rfl
  change ((ScoreBucketProc.rankProc k).enc z).length +
    2 * (encPassCall eq (routedPass protocol.tally ⟨previous, command⟩)).length + 1 ≤ _
  cases command <;>
    simp only [encPassCall, routedPass, length_encPair, encSum_inl, encSum_inr, List.length_cons,
      bit, requestBound] <;> omega

/-- A scored tally returning the prescribed saturated counts yields the signed rank digit.
Both precision passes use the ordinary tally entry, and the rank clears the word on return. -/
theorem controller_runsTo {S : Type} (e : NumExpr RowOutputInput) (K capacity k t : ℕ)
    (bucket : ℕ → ℕ → Fin (k + 1))
    (count : Bool → ℕ × S → Fin (k + 1) × ℕ × S) (word : ℕ) (s : S)
    (hcount : ∀ (previous : Bool) q, let u := if previous then t - 1 else t
      0 < q → q ≤ 2 ^ u → count previous (q, s) = (bucket u q, q, s)) :
    let p := controller e K capacity k
    let tally (previous : Bool) (_ : StackRequest e K capacity) (live : ℕ × S) :
        ScoredReply K capacity × ℕ × S :=
      (count previous live).map (fun n => .inl (.inl (some (.inl n.val)))) id
    p.RunsTo (decide (t = 0)) (oracle t tally)
      (p.start (decide (t = 0)), none) (word, s)
      (.inl (scoreBucketRankDigit (fun u q => (bucket u q).val) k t), 0, s) := by
  intro p tally
  have run := routedController_runsTo (scoredProtocol e K capacity) k t
    (fun n => .inl (.inl (some (.inl n)))) (fun _ => rfl) bucket count word s hcount
  refine (run.congr (Inv := fun _ => True) (oracle' := oracle t tally) ?_ trivial).1
  intro _ q live _ _
  rcases q with ⟨previous, command | req⟩ <;> rcases live with ⟨w, memory⟩
  · exact ⟨rfl, trivial⟩
  · cases h : count previous (w, memory)
    refine ⟨?_, trivial⟩
    simp only [oracle, routedOracle, tally, h, Prod.map_apply, id_eq, Function.comp_apply]

/-- The scan saves a fixed-size phase and residue, and its outgoing request is either local
or the tag-only tally entry. The bound includes framing for the outgoing request. -/
theorem controller_saved_charge (e : NumExpr RowOutputInput) (K capacity k : ℕ) :
    let p := controller e K capacity k
    ∃ C : ℕ, ∀ {atZero z q}, p.Saves atZero z q →
      (p.enc z).length + 2 * (encCall e K capacity q).length + 1 ≤ C ∧
        (∀ request, q.2 = .inr request → request = .inl (.inl none)) := by
  intro p
  obtain ⟨B, bound⟩ := ScoreBucketProc.rankProc_lengths k
  refine ⟨B + 2 * (Nat.card ScoreBucketProc.Request + 7), ?_⟩
  intro atZero z q saved
  change ∃ r, (ScoreBucketProc.rankProc k).Saves atZero z r ∧ q = route r at saved
  obtain ⟨r, _, rfl⟩ := saved
  have localBound := bound z r (.positive true)
  have length := route_length e K capacity r
  refine ⟨?_, ?_⟩
  · change ((ScoreBucketProc.rankProc k).enc z).length +
      2 * (encCall e K capacity (route r)).length + 1 ≤ _
    omega
  · intro request hq
    rcases r with ⟨previous, command⟩
    cases command <;> simp [route, routedPass, scoredProtocol] at hq
    exact hq.symm

section Replay

variable (select : TPar × Option ℕ → TPar)
  (hselect : ComputableInSpace select (encPrecisionSelection encT) encT
    fun x => (encPrecisionSelection encT x).length)

local notation "replayed" =>
  scoredSystemWithReplay place hplace other hother init hinit tally row walk N
    classify θ b precision rowContext hcontext select hselect

/-- The ordinary tally entry reconstructs the precision selected by the rank's pass. -/
theorem passScope_tally_parameters (t : ℕ) (previous : Bool) (a : α)
    (waiting : List (replayed).Frame) :
    let marker : (replayed).Frame := (passScope e K capacity t previous, none)
    ((replayed).par ((.inl (.inl none), marker :: waiting), a)).1 =
      (select (init a, some (if previous then t - 1 else t)), .nop) := by
  intro marker
  unfold scoredSystemWithReplay at *
  change ((system _ row walk N classify θ b precision rowContext _ hcontext _).par
    ((.inl (.inl none), (.inl (.inl (some (if previous then t - 1 else t))), none) ::
      waiting), a)).1 = _
  rw [system_tour_parameters (tourScope := TourScope.keep _ _), tourWaiting_cons
    (tourScope := TourScope.keep _ _),
    ScoreTerminalTour.RoutedTally.systemWithReplay_parameters,
    ScoreTerminalTour.RoutedTally.replayPrecision_cons_marker]
  rfl

/-- Route an outgoing ranked count to the tally with the precision selected by its pass tag.
The marker belongs to the tally's reconstructed history. -/
theorem controller_tally_parameters (t : ℕ) (a : α) (waiting : List (replayed).Frame)
    {z : (controller e K capacity k).Z} {request : Call e K capacity}
    {child : StackRequest e K capacity}
    (saved : (controller e K capacity k).Saves (decide (t = 0)) z request)
    (sent : request.2 = .inr child) :
    let marker : (replayed).Frame := (passScope e K capacity t request.1, none)
    ((replayed).par ((child, marker :: waiting), a)).1 =
      (select (init a, some (if request.1 then t - 1 else t)), .nop) := by
  obtain ⟨_, fits⟩ := controller_saved_charge e K capacity k
  rw [(fits saved).2 child sent]
  exact passScope_tally_parameters place hplace other hother init hinit tally row walk N
    classify θ b precision rowContext hcontext select hselect t request.1 a waiting

private theorem passScope_replayedParams (t : ℕ) (previous : Bool) (a : α)
    (waiting : List (replayed).Frame) :
    let marker : (replayed).Frame := (passScope e K capacity t previous, none)
    replayedParams place hplace other hother init hinit tally row walk N classify θ b precision
      rowContext hcontext select hselect a (marker :: waiting) =
        select (init a, some (if previous then t - 1 else t)) := by
  intro marker
  have hp := replayed_tour_parameters place hplace other hother init hinit tally row walk N
    classify θ b precision rowContext hcontext select hselect (.inl none) (marker :: waiting) a
  exact (congrArg Prod.fst hp).symm.trans (congrArg Prod.fst
    (passScope_tally_parameters place hplace other hother init hinit tally row walk N
      classify θ b precision rowContext hcontext select hselect t previous a waiting))

private theorem passScope_suspendedParams (t : ℕ) (previous : Bool) (a : α)
    (waiting : List (replayed).Frame) (saved : Option (Σ k, ((replayed).proc k).Z)) :
    let marker : (replayed).Frame := (passScope e K capacity t previous, none)
    let root : (replayed).Frame := (.inl (.inl none), saved)
    replayedParams place hplace other hother init hinit tally row walk N classify θ b precision
      rowContext hcontext select hselect a (root :: marker :: waiting) =
        select (init a, some (if previous then t - 1 else t)) := by
  intro marker root
  exact (replayedParams_cons place hplace other hother init hinit tally row walk N classify θ b
    precision rowContext hcontext select hselect a (marker :: waiting) (.inl none) saved
    (by intro _ ht; cases ht)).trans
    (passScope_replayedParams place hplace other hother init hinit tally row walk N classify θ b
      precision rowContext hcontext select hselect t previous a waiting)

/-- A suspended tally and inverse-read request both inherit the rank's selected precision.
The row digit request uses that precision and the immediate inverse request together. -/
theorem passScope_digit_input (t : ℕ) (previous : Bool) (a : α) (q : ScoreQuery K)
    (waiting : List (replayed).Frame)
    (probeSaved tallySaved : Option (Σ k, ((replayed).proc k).Z))
    (hplaceSelected : ∀ params u, place (select (params, some u)) = u) :
    let marker : (replayed).Frame := (passScope e K capacity t previous, none)
    let parent : (replayed).Frame := (.inl (.inr (.inl q)), probeSaved)
    let root : (replayed).Frame := (.inl (.inl none), tallySaved)
    let (_, args, input) :=
      (replayed).par ((.inl digitCall, parent :: root :: marker :: waiting), a)
    input = RowOutputStack.replayedScoreInput (rowContext args)
      (if previous then t - 1 else t) q := by
  intro marker parent root
  let params := (replayed).par ((.inl digitCall, parent :: root :: marker :: waiting), a)
  have read := scoredSystem_digit_input place hplace other hother init hinit tally row walk N
    classify θ b precision rowContext hcontext select hselect (root :: marker :: waiting)
    a q probeSaved
  have rowPar := system_digit_row_parameters (tourScope := TourScope.keep _ _)
    (ScoreTerminalTour.RoutedTally.systemWithReplay (readAt := zeroRead) (other := otherLeaf)
      hplace (budget_const zeroDig) (otherLeaf_space other hother) init hinit select hselect tally)
    row walk N classify θ b precision rowContext (place ∘ Prod.fst) hcontext
    (replayPlace_space place hplace) (root :: marker :: waiting) a (.inr (.inl q)) probeSaved
  have hp := passScope_suspendedParams place hplace other hother init hinit tally row walk N
    classify θ b precision rowContext hcontext select hselect t previous a waiting tallySaved
  dsimp only at read
  rw [hp, hplaceSelected] at read
  change (fun (_, _, input) => input) params = _
  exact read.trans (congrArg (fun rp => RowOutputStack.replayedScoreInput
    (rowContext rp) (if previous then t - 1 else t) q) rowPar).symm


/-- The live-word guard checks the same replayed precision as the subsequent digit read. -/
theorem passScope_guard_leaf (t : ℕ) (previous : Bool) (a : α) (q : ScoreQuery K)
    (waiting : List (replayed).Frame) (s : ℕ × S)
    (probeSaved tallySaved : Option (Σ k, ((replayed).proc k).Z))
    (hplaceSelected : ∀ params u, place (select (params, some u)) = u)
    (hforward : ScoreTerminalTour.isForwardRead q = false) :
    let marker : (replayed).Frame := (passScope e K capacity t previous, none)
    let parent : (replayed).Frame := (.inl (.inr (.inl q)), probeSaved)
    let root : (replayed).Frame := (.inl (.inl none), tallySaved)
    (replayed).leaf ((((.inl (.inr (.inr .guard)), parent :: root :: marker :: waiting), s), a)) =
      (.inl (.inr (.inl (ScoreTerminalTour.inverseProbeOffset
        (if previous then t - 1 else t) q s.1).isSome)), s) := by
  intro marker parent root
  have checked := (scoredSystem_guard_leaf place hplace other hother init hinit tally row walk N
    classify θ b precision rowContext hcontext select hselect q (root :: marker :: waiting)
    probeSaved a s hforward).2
  have hp := passScope_suspendedParams place hplace other hother init hinit tally row walk N
    classify θ b precision rowContext hcontext select hselect t previous a waiting tallySaved
  rw [hp, hplaceSelected] at checked
  exact checked

end Replay

/-- Shared requests include ordinary scored calls, a rank digit at a binary place,
and the rank controller's local or tally callbacks. -/
abbrev StackCall (e : NumExpr RowOutputInput) (K capacity : ℕ) :=
  RoutedRequest (StackRequest e K capacity)

/-- Tag the scored request separately from the binary rank place and rank callbacks. -/
abbrev encStackCall (e : NumExpr RowOutputInput) (K capacity : ℕ) :=
  encRoutedRequest (encRequest e K capacity)

private structure Scope where
  place : ℕ
  pass : Option Bool

private enc_structure encScope : Scope where
  place : encNat, pass : (encOption encBool)

private def reenter {Q : Type} (s : Scope) : RoutedRequest Q → Scope
  | .inl _ => s
  | .inr (.inl r) => ⟨r.place, none⟩
  | .inr (.inr (_, .inl _)) => s
  | .inr (.inr (previous, .inr _)) => {s with pass := some previous}

private theorem reenter_space {Q : Type} (eq : Q ↪ List Bool) :
    let er := encRoutedRequest eq
    ComputableInSpace (fun x : Scope × RoutedRequest Q => reenter x.1 x.2)
      (encPair encScope er) encScope fun x => (encPair encScope er x).length := by
  intro er
  let callback := encPassCall eq
  let localCommand := encFinite ScoreBucketProc.Request
  let scored := eq
  let choice := encSum localCommand scored
  let regs := fst (encPair encScope encBool) scored
  let entry := encRankEntry eq
  have reset := encScope_mk_budget
    (encRankEntry_place_budget eq (snd encScope entry)) (budget_const none)
  have prior := encScope_place_budget (fst encScope encBool)
  have pass := encScope_mk_budget (budget_comp_linear prior regs) (budget_optionSome regs.snd')
  have branch := sumElimSnd (fst (encPair encScope encBool) localCommand).fst' pass
  have prepare := budget_prod
    (budget_prod (fst encScope callback) (snd encScope callback).fst')
    (snd encScope callback).snd'
  refine (sumElimSnd (fst encScope scored)
    (sumElimSnd reset (budget_comp_linear branch prepare))).of_enc_eq ?_
  rintro ⟨⟨t, old⟩, (q | (requested | ⟨previous, localCommand | scoredCall⟩))⟩ <;> rfl

private theorem reenter_growth {Q : Type} (eq : Q ↪ List Bool) (s : Scope) (q : RoutedRequest Q) :
    (encScope (reenter s q)).length ≤
      (encScope s).length + 4 * ((encRoutedRequest eq q).length + 1) := by
  rcases s with ⟨t, old⟩
  rcases q with q | (requested | ⟨previous, command | req⟩)
  · exact Nat.le_add_right ..
  · have place := length_le_encPair_left encNat (encOption eq) (requested.place, requested.scope)
    simp only [reenter, encScope_apply, length_encPair, encOption_none, List.length_nil,
      encRoutedRequest, encSum_inl, encSum_inr, List.length_cons]
    change (encNat requested.place).length ≤ (encRankEntry eq requested).length at place
    omega
  · exact Nat.le_add_right ..
  · have bit : (encBool previous).length = 1 := rfl
    simp only [reenter, encScope_apply, length_encPair, encOption_some, List.length_cons, bit]
    omega

private def localCommand {Q : Type} : RoutedRequest Q → Option (Bool × ScoreBucketProc.Request)
  | .inr (.inr (previous, .inl command)) => some (previous, command)
  | _ => none

private theorem localCommand_space {Q : Type} (eq : Q ↪ List Bool) :
    let out := encPair encBool (encFinite ScoreBucketProc.Request)
    ComputableInSpace (localCommand (Q := Q))
      (encRoutedRequest eq) (encOption out)
      fun q => (encRoutedRequest eq q).length := by
  intro out
  exact (sumElim (budget_const (encIn := eq) none)
    (sumElim (budget_const (encIn := encRankEntry eq) none)
      (sumElimSnd (budget_optionSome (budget_id (enc := out) (.refl _)))
        (budget_const none)))).of_enc_eq fun q => by
          rcases q with _ | _ | ⟨_, _ | _⟩ <;> rfl

section RoutedStack

variable {Q B PPar : Type} {eq : Q ↪ List Bool} {eb : B ↪ List Bool}
  {encP : PPar ↪ List Bool} (protocol : Protocol eq eb)
  (P : ProcSystem encA encP eq eb (encPair encNat encS)) (k : ℕ)

/-- Frame the ordinary scored parameters before the selected rank's binary output place. -/
abbrev encStackPar (encP : PPar ↪ List Bool) := encPair encP encNat

private def routedKind : RoutedRequest Q → Option (P.κ ⊕ Bool)
  | .inl r => (P.kind r).map .inl
  | .inr (.inl _) => some (.inr false)
  | .inr (.inr (_, .inr q)) => if protocol.isTally q then some (.inr true) else none
  | .inr (.inr _) => none

private theorem routedKind_space :
    let _ := P.finite
    let er := encRoutedRequest eq
    ComputableInSpace (routedKind protocol P) er (encOption (encFinite (P.κ ⊕ Bool)))
      fun q => (er q).length := by
  let _ := P.finite
  intro _ er
  let result := encOption (encFinite (P.κ ⊕ Bool))
  let source := encSum (encFinite ScoreBucketProc.Request) eq
  have ordinary := budget_comp_linear (optionElim (encE := result) none
    (of_finite (some ∘ Sum.inl))) P.kind_space
  have tally := budget_ite protocol.isTally_space (budget_const (encB := result) (some (.inr true)))
    (budget_const none)
  have route := sumElim (budget_const (encIn := encFinite ScoreBucketProc.Request) none) tally
  refine (sumElim ordinary (sumElim (budget_const (encIn := encRankEntry eq) (some (.inr false)))
    (budget_comp_linear route (snd encBool source)))).of_enc_eq ?_
  rintro (r | (t | ⟨prev, _ | q⟩))
  · cases h : P.kind r <;> simp [routedKind, h, result]
  all_goals rfl

private def routedOrdinaryReply : RoutedReply B k → Option B
  | .inr (.inr r) => some r
  | _ => none

private theorem routedOrdinaryReply_space (k : ℕ) :
    ComputableInSpace (routedOrdinaryReply (B := B) (k := k)) (encRoutedReply eb k)
      (encOption eb) fun q => (encRoutedReply eb k q).length :=
  (sumElim (budget_const (encIn := encDig) none)
    (sumElim (budget_const (encIn := encFinite (ScoreBucketProc.Answer k)) none)
      (budget_optionSome (budget_id (.refl _))))).of_enc_eq fun q => by
        rcases q with _ | _ | _ <;> rfl

private def routedStackController : P.κ ⊕ Bool →
    RawProc (encStackPar encP) (encRoutedRequest eq)
      (encRoutedReply eb k) (encRoutedReply eb k)
  | .inl tag =>
    let proc := (P.proc tag).comap Prod.fst (fst encP encNat)
    let proc := proc.mapAnswers (routedOrdinaryReply k) (Sum.inr ∘ Sum.inr)
      (routedOrdinaryReply_space k) (budget_sumInr (budget_sumInr (budget_id (.refl _))))
    proc.mapAsk (Sum.inl ∘ Prod.snd) (budget_sumInl (snd _ _))
  | .inr false =>
    let proc := (routedController protocol k).comap (fun x => decide (x.2 = 0))
      (budget_natEq (snd encP encNat) (budget_const 0))
    proc.mapAsk (Sum.inr ∘ Sum.inr ∘ Prod.snd) (budget_sumInr (budget_sumInr (snd _ _)))
  | .inr true =>
    (Proc.ask (fun _ => (.inl protocol.tally : RoutedRequest Q)) Prod.snd
      (budget_const _) (snd (encStackPar encP) (encRoutedReply eb k))).raw

private abbrev RoutedSaved := Option (Σ kind, (routedStackController protocol P k kind).Z)

private abbrev encRoutedSaved : RoutedSaved protocol P k ↪ List Bool :=
  let _ := P.finite
  encOption (encSigma (encFinite (P.κ ⊕ Bool)) fun kind =>
    (routedStackController protocol P k kind).enc)

private abbrev RoutedFrame := RoutedRequest Q × RoutedSaved protocol P k

private abbrev encRoutedTrace :=
  ProcSystem.encRequestStack (encRoutedRequest eq) (encRoutedSaved protocol P k)

private def routedActive : RoutedRequest Q → Q
  | .inl q => q
  | .inr _ => protocol.tally

private def retainOrdinary (q : Q) : Option Q :=
  if protocol.keep q then some q else none

private theorem retainOrdinary_space :
    ComputableInSpace (retainOrdinary protocol) eq (encOption eq) fun q => (eq q).length :=
  budget_ite protocol.keep_space (budget_optionSome (budget_id (.refl _))) (budget_const none)

private def routedProjected : RoutedRequest Q → Option Q
  | .inl q => retainOrdinary protocol q
  | .inr (.inl entry) => entry.scope.bind (retainOrdinary protocol)
  | .inr (.inr _) => none

private theorem routedProjected_space :
    ComputableInSpace (routedProjected protocol) (encRoutedRequest eq) (encOption eq)
      fun q => (encRoutedRequest eq q).length := by
  let entry := encRankEntry eq
  have fromScope := budget_comp_linear (optionElim none (retainOrdinary_space protocol))
    (encRankEntry_scope_budget eq (budget_id (enc := entry) (.refl _)))
  refine (sumElim (retainOrdinary_space protocol) (sumElim fromScope
    (budget_const none))).of_enc_eq ?_
  rintro (q | (⟨t, _ | q⟩ | callback)) <;> rfl

private def routedTrace (trace : RoutedRequest Q × List (RoutedFrame protocol P k)) :
    Q × List P.Frame :=
  (routedActive protocol trace.1,
    trace.2.filterMap fun f => (routedProjected protocol f.1).map (·, none))

private theorem routedTrace_space :
    ComputableInSpace (routedTrace protocol P k) (encRoutedTrace protocol P k)
      (ProcSystem.encRequestStack eq (encOption P.encZ))
      fun trace => (encRoutedTrace protocol P k trace).length := by
  have active := sumElim (budget_id (enc := eq) (.refl _))
    (budget_const (encIn := encSum (encRankEntry eq) (encPassCall eq)) protocol.tally)
  have active' : ComputableInSpace (routedActive protocol) (encRoutedRequest eq) eq
      fun q => (encRoutedRequest eq q).length :=
    active.of_enc_eq (by rintro (q | q) <;> rfl)
  have project := ProcSystem.projectRequests_space
    (encZ := encRoutedSaved protocol P k) (encZ' := encOption P.encZ)
    (routedProjected protocol) protocol.tally none (routedProjected_space protocol)
  exact budget_prod (budget_comp_linear active' (fst (encRoutedRequest eq)
    (encList (encPair (encRoutedRequest eq) (encRoutedSaved protocol P k))))) project.snd'

private def routedMarkers (t : ℕ) (pass : Option Bool) : List P.Frame :=
  pass.elim [] fun previous => [(protocol.marker (t, previous), none)]

private theorem routedMarkers_space :
    let ef := encPair encNat (encOption encBool)
    ComputableInSpace (fun x : ℕ × Option Bool => routedMarkers protocol P x.1 x.2)
      ef (encList P.encFrame) fun x => (ef x).length := by
  intro ef
  exact optionElimSnd (budget_const (encIn := encNat) [])
    (budget_cons (budget_prod protocol.marker_space (budget_const (encB := encOption P.encZ) none))
      (budget_const []))

variable (cap : α → ℕ)
  (hcap : ComputableInSpace cap encA encUnary fun a => (encA a).length.log2)

private def routedPrepare (x : (RoutedRequest Q × List (RoutedFrame protocol P k)) × α) :
    (Q × List P.Frame) × ℕ :=
  let scope := ProcSystem.reconstruct (fun _ => ⟨0, none⟩) reenter x
  let t := min scope.place (cap x.2)
  let (active, waiting) := routedTrace protocol P k x.1
  ((active, waiting ++ routedMarkers protocol P t scope.pass), t)

private theorem routedPrepare_erase (q : RoutedRequest Q)
    (waiting : List (RoutedFrame protocol P k)) (a : α) :
    routedPrepare protocol P k cap ((q, waiting.map fun f => (f.1, none)), a) =
      routedPrepare protocol P k cap ((q, waiting), a) := by
  unfold routedPrepare
  rw [ProcSystem.reconstruct_map_frames (fun _ => none)]
  have history :
      routedTrace protocol P k (q, waiting.map fun f => (f.1, none)) =
        routedTrace protocol P k (q, waiting) := by
    simp only [routedTrace, List.filterMap_map]
    rfl
  rw [history]

include hcap in
private theorem routedPrepare_space :
    let er := encRoutedTrace protocol P k
    let ew := encList P.encFrame
    ComputableInSpace (routedPrepare protocol P k cap) (encPair er encA)
      (encPair (encPair eq ew) encNat)
      fun x => (er x.1).length + (encA x.2).length.log2 := by
  intro er ew
  let V (x : (RoutedRequest Q × List (RoutedFrame protocol P k)) × α) :=
    (er x.1).length + (encA x.2).length.log2
  have hc : CoversContext er encA V := .refl _
  have logBound : (fun x : _ × α => (encA x.2).length.log2) ≼ V :=
    .of_le fun _ => Nat.le_add_left _ _
  have args := budget_registers hc
  have scope := ProcSystem.reconstruct_budget (encZ := encRoutedSaved protocol P k)
    (budget_const (encIn := encA) (encB := encScope) (Bs := fun _ => 0) ⟨0, none⟩)
    (reenter_space eq) (reenter_growth eq) hc (.of_le fun _ => Nat.zero_le _)
  have ceiling := budget_unaryToNat (budget_ofInput hcap hc logBound)
  have t := budget_natMin (encScope_place_budget scope) ceiling
  have ordinary := budget_comp_linear (routedTrace_space protocol P k) args
  have marker := budget_comp_linear (routedMarkers_space protocol P)
    (budget_prod t (encScope_pass_budget scope))
  have waiting := (ordinary.snd'.append marker (fun _ => encList_append _ _ _)).weaken
    (.add (.refl _) (.refl _))
  exact budget_prod (budget_prod ordinary.fst' waiting) t

include hcap in
private theorem cap_bound : cap ≼ fun a => (encA a).length.log2 := by
  simpa only [encUnary_apply, List.length_replicate] using hcap.length_le

/-- Extend a base evaluator with bucket rank, word operations and tally passes.
The base evaluator receives the current pass's reconstructed precision marker,
and both passes share the same live word register. -/
noncomputable def routedSystem :
    ProcSystem encA (encStackPar encP) (encRoutedRequest eq)
      (encRoutedReply eb k) (encPair encNat encS) where
  κ := P.κ ⊕ Bool
  finite := let _ := P.finite; inferInstance
  kind := routedKind protocol P
  proc := routedStackController protocol P k
  par := fun (trace, a) =>
    let (active, place) := routedPrepare protocol P k cap (trace, a)
    (P.par (active, a), place)
  leaf := fun ((trace, state), a) =>
    let (active, t) := routedPrepare protocol P k cap (trace, a)
    match localCommand trace.1 with
    | none => (P.leaf ((active, state), a)).map (Sum.inr ∘ Sum.inr) id
    | some (previous, command) =>
      let (reply, word) := wordReply k t previous command state.1
      (.inr (.inl reply), word, state.2)
  kind_space := routedKind_space protocol P
  par_space := by
    let er := encRoutedTrace protocol P k
    let V (x : _ × α) := (er x.1).length + (encA x.2).length.log2
    have hc : CoversContext er encA V := .refl _
    have logBound : (fun x : _ × α => (encA x.2).length.log2) ≼ V :=
      .of_le fun _ => Nat.le_add_left _ _
    have args := routedPrepare_space protocol P k cap hcap
    exact budget_prod (budget_let (S := fun a => (encA a).length.log2)
      args.fst' P.par_space hc logBound) args.snd'
  leaf_space := by
    let er := encPair (encRoutedTrace protocol P k) (encPair encNat encS)
    let V (x : _ × α) := (er x.1).length + (encA x.2).length.log2
    have hc : CoversContext er encA V := .refl _
    have logBound : (fun x : _ × α => (encA x.2).length.log2) ≼ V :=
      .of_le fun _ => Nat.le_add_left _ _
    have regs := budget_registers hc
    have prepared := budget_let (S := fun a => (encA a).length.log2)
      regs.fst' (routedPrepare_space protocol P k cap hcap) hc logBound
    have old := budget_let (S := fun a => (encA a).length.log2)
      (budget_prod prepared.fst' regs.snd') P.leaf_space hc logBound
    have route := budget_comp_linear (localCommand_space eq) regs.fst'.fst'
    have args := budget_optionGetD (false, ScoreBucketProc.Request.count) route
    have hbound : (fun x : _ × α => (routedPrepare protocol P k cap (x.1.1, x.2)).2) ≼ V := by
      exact ((BigOLe.of_le fun _ => min_le_right ..).trans
        ((cap_bound cap hcap).comp Prod.snd)).trans logBound
    have words := budget_wordReply k prepared.snd' hbound args.fst' args.snd' regs.snd'.fst'
    have handled := budget_prod (budget_sumInr (encB := encDig)
      (budget_sumInl (encC := eb) words.fst'))
      (budget_prod words.snd' regs.snd'.snd')
    have ordinary := budget_prod (budget_sumInr (encB := encDig)
      (budget_sumInr (encB := encFinite (ScoreBucketProc.Answer k)) old.fst')) old.snd'
    refine (budget_ite (budget_optionIsSome route) handled ordinary).of_enc_eq ?_
    rintro ⟨⟨trace, word, live⟩, a⟩
    cases read : localCommand trace.1 with
    | none => simp [read]
    | some pending => rcases pending with ⟨previous, command⟩; simp [read]

local notation "routedStack" => routedSystem protocol P k cap hcap

/-- The scored rank stack rebuilds its current parameters from requests alone. -/
theorem routedSystem_par_erase (a : α) (q : RoutedRequest Q) (waiting : List (routedStack).Frame) :
    (routedStack).par ((q, waiting.map fun f => (f.1, none)), a) =
      (routedStack).par ((q, waiting), a) := by
  change List (RoutedFrame protocol P k) at waiting
  dsimp only [routedSystem]
  rw [routedPrepare_erase]

/-- Erasing saved frames in the scored rank stack preserves leaf replies and state changes. -/
theorem routedSystem_leaf_erase (a : α) (q : RoutedRequest Q) (waiting : List (routedStack).Frame)
    (s : ℕ × S) :
    (routedStack).leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
      (routedStack).leaf (((q, waiting), s), a) := by
  change List (RoutedFrame protocol P k) at waiting
  dsimp only [routedSystem]
  rw [routedPrepare_erase]

/-- Only the original scored requests and tally entries survive the ordinary projection.
The marker for an active tally is appended separately. -/
def routedWaiting (waiting : List (routedStack).Frame) : List P.Frame :=
  waiting.filterMap fun f => (routedProjected protocol f.1).map (·, none)

/-- The projected request history excludes every request rejected by the protocol. -/
theorem routedWaiting_avoids (waiting : List (routedStack).Frame) (blocked : Q)
    (reject : protocol.keep blocked = false) :
    ∀ f ∈ routedWaiting protocol P k cap hcap waiting, f.1 ≠ blocked := by
  intro frame mem
  unfold routedWaiting at mem
  obtain ⟨parent, _, projected⟩ := List.mem_filterMap.mp mem
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp projected
  intro equal
  change q = blocked at equal
  subst q
  have impossible (r : Q) (h : retainOrdinary protocol r = some blocked) : False := by
    unfold retainOrdinary at h
    split at h
    · rename_i keep
      have same := Option.some.inj h
      rw [same, reject] at keep
      cases keep
    · cases h
  rcases parent with ⟨r | (entry | callback), _⟩
  · exact impossible r hq
  · obtain ⟨r, _, kept⟩ := Option.bind_eq_some_iff.mp hq
    exact impossible r kept
  · cases hq

/-- A scoped rank entry contributes the given ordinary frame to replay. -/
theorem routedWaiting_rankEntry (entry : RankEntry Q) (waiting : List (routedStack).Frame)
    (saved : Option (Σ kind, ((routedStack).proc kind).Z)) :
    routedWaiting protocol P k cap hcap ((.inr (.inl entry), saved) :: waiting) =
      ((entry.scope.filter protocol.keep).map (fun q => (q, none))).toList ++
        routedWaiting protocol P k cap hcap waiting := by
  unfold routedWaiting
  rw [List.filterMap_cons]
  cases h : entry.scope with
  | none => simp [routedProjected, h]
  | some q =>
    cases hk : protocol.keep q <;> simp [routedProjected, h, retainOrdinary, Option.filter, hk]

/-- Calls routed from the rank stack replay ordinary requests without their saved states. -/
theorem routedWaiting_erase (waiting : List (routedStack).Frame) :
    (routedWaiting protocol P k cap hcap waiting).map (fun f => ((f.1, none) : P.Frame)) =
      routedWaiting protocol P k cap hcap waiting := by
  let erase (f : P.Frame) : P.Frame := (f.1, none)
  let project (f : (routedStack).Frame) : Option P.Frame :=
    (routedProjected protocol f.1).map (·, none)
  have he : (fun f : (routedStack).Frame => (project f).map erase) = project := by
    funext f
    unfold project
    cases routedProjected protocol f.1 <;> rfl
  change (waiting.filterMap project).map erase = waiting.filterMap project
  rw [List.map_filterMap, he]

/-- The controller tag for the rank digit at the active place. -/
def routedRankKind : (routedStack).κ := by
  change P.κ ⊕ Bool
  exact Sum.inr false

local notation "routedRankTag" => routedRankKind protocol P k cap hcap

/-- Enter the rank controller at the requested place. -/
theorem routed_rank_kind (entry : RankEntry Q) :
    (routedStack).kind (.inr (.inl entry)) = some routedRankTag := by
  rfl

/-- A rank word operation inherits the entry's capped output place. Its pass bit chooses the
precision used by the local operation, which preserves the other shared registers. -/
theorem routed_word_leaf (entry : RankEntry Q) (previous : Bool) (command : ScoreBucketProc.Request)
    (a : α) (word : ℕ) (s : S) (waiting : List (routedStack).Frame)
    (saved : Option (Σ kind, ((routedStack).proc kind).Z)) :
    let root : (routedStack).Frame := (.inr (.inl entry), saved)
    ((routedStack).leaf ((((.inr (.inr (previous, .inl command)), root :: waiting), word, s), a))) =
      let (reply, next) := wordReply k (min entry.place (cap a)) previous command word
      (.inr (.inl reply), next, s) := by
  rfl

private def routedPassKind : (routedStack).κ := by
  change P.κ ⊕ Bool
  exact .inr true

/-- The suspended pass entry keeps its precision selector and has a unit local state. -/
def routedPassFrame (previous : Bool) : (routedStack).Frame :=
  (.inr (.inr (previous, .inr protocol.tally)),
    some ⟨routedPassKind protocol P k cap hcap, ()⟩)

/-- The selected pass supplies the ordinary tally child's reconstructed precision.
Its suspended caller keeps the pass bit on the actual stack. -/
theorem routed_tally_parameters (entry : RankEntry Q) (previous : Bool) (a : α)
    (waiting : List (routedStack).Frame)
    (savedRank : Option (Σ kind, ((routedStack).proc kind).Z)) :
    let root : (routedStack).Frame := (.inr (.inl entry), savedRank)
    let pass := routedPassFrame protocol P k cap hcap previous
    let marker : P.Frame := (protocol.marker (min entry.place (cap a), previous), none)
    ((routedStack).par ((.inl protocol.tally, pass :: root :: waiting), a)).1 =
      P.par (((protocol.tally,
        ((entry.scope.filter protocol.keep).map (fun q => (q, none))).toList ++
          routedWaiting protocol P k cap hcap waiting ++ [marker]), a)) := by
  intro root pass marker
  change P.par (((protocol.tally,
    routedWaiting protocol P k cap hcap (root :: waiting) ++ [marker]), a)) = _
  rw [routedWaiting_rankEntry]

/-- The rank's suspended frame and framed outgoing request cost its binary entry
plus a fixed allowance. No saved controller state contains the score word or the place. -/
theorem routed_rank_saved_charge :
    ∃ C : ℕ, ∀ (entry : RankEntry Q) (a : α) (waiting : List (routedStack).Frame)
      (z : ((routedStack).proc routedRankTag).Z) (child : RoutedRequest Q),
      let route : RoutedRequest Q := .inr (.inl entry)
      ((routedStack).proc routedRankTag).Saves ((routedStack).par ((route, waiting), a)) z child →
      ((routedStack).encFrame (route, some ⟨routedRankTag, z⟩)).length + 1 +
        2 * (encRoutedRequest eq child).length ≤
        2 * (encRoutedRequest eq route).length + C := by
  let _ := (routedStack).finite
  obtain ⟨B, bound⟩ := routedController_saved_charge protocol k
  refine ⟨B + 2 * Nat.card (routedStack).κ + 7, ?_⟩
  intro entry a waiting z child route saved
  change ∃ request, (routedController protocol k).Saves (decide (min entry.place (cap a) = 0))
    z request ∧ child = .inr (.inr request) at saved
  obtain ⟨req, hs, rfl⟩ := saved
  have fit := bound hs
  have tag := (length_encFinite_lt routedRankTag).le
  rw [(routedStack).length_encFrame_some route routedRankTag z]
  change 2 * (encRoutedRequest eq route).length +
      2 * (encFinite (routedStack).κ routedRankTag).length +
    ((routedController protocol k).enc z).length + 3 + 1 +
    2 * ((encPassCall eq req).length + 2) ≤ _
  omega

/-- Run the rank controller's existing local proof on the shared stack. Callback certificates
are charged at their actual suspended frames, including the rank entry's binary place. -/
theorem routed_rank_calls (entry : RankEntry Q) (a : α) (waiting : List (routedStack).Frame)
    (model : RoutedRequest Q → ℕ × S → RoutedReply B k × ℕ × S)
    (s : ℕ × S) (out : RoutedReply B k × ℕ × S) (W fuel : ℕ)
    (Inv : ℕ × S → Prop) (AnswerOk : RoutedReply B k → Prop) :
    let route : RoutedRequest Q := .inr (.inl entry)
    let proc := (routedStack).proc routedRankTag
    let params := (routedStack).par ((route, waiting), a)
    let rank := routedController protocol k
    let zero := decide (min entry.place (cap a) = 0)
    rank.RunsTo zero (fun q => model (.inr (.inr q))) (rank.start zero, none) s out →
    ((routedStack).encFrame (route, none)).length ≤ W →
    (∀ state, Inv state → (encPair encNat encS state).length ≤ W) →
    (∀ z q state, proc.Saves params z q → Inv state →
      let saved : (routedStack).Frame := (route, some ⟨routedRankTag, z⟩)
      ((routedStack).encFrame saved).length ≤ W ∧ Inv (model q state).2 ∧
        ∃ n, ((routedStack).encFrame saved).length + 1 + n ≤ fuel ∧
          Calls (routedStack).body (routedStack).encFrame (encPair encNat encS) a W
            (saved :: waiting) (((q, none), none), state) n (model q state) AnswerOk) →
    Inv s → AnswerOk out.1 →
    Calls (routedStack).body (routedStack).encFrame (encPair encNat encS) a W waiting
      (((route, none), none), s) fuel out AnswerOk := by
  intro route proc params rank zero run hentry hstate children live good
  have copied := RawProc.RunsTo.comap (x' := params)
    (budget_natEq (snd encP encNat) (budget_const 0)) run
  have lifted : proc.RunsTo params model (proc.start params, none) s out :=
    RawProc.RunsTo.mapAsk (budget_sumInr (budget_sumInr (snd _ _))) copied
  refine (routedStack).calls_raw (Inv := Inv) (routed_rank_kind protocol P k cap hcap entry)
    rfl lifted hentry ?_ hstate ?_ live good
  · intro z q saved
    exact (children z q s saved live).1
  · intro z q state saved hs
    exact (children z q state saved hs).2

/-- Project the ordinary call history with the current pass's single precision marker. -/
def routedHistory (a : α) (waiting : List (routedStack).Frame) : List P.Frame :=
  let ((_, history), _) := routedPrepare protocol P k cap ((.inl protocol.tally, waiting), a)
  history

private def routedBaseKind : P.κ ↪ (routedStack).κ :=
  ⟨fun tag => by change P.κ ⊕ Bool; exact .inl tag, fun _ _ h => Sum.inl.inj h⟩

/-- Include an ordinary scored frame with its suspended controller state. -/
private def routedBaseFrame (f : P.Frame) : (routedStack).Frame :=
  (.inl f.1, f.2.map fun ⟨tag, z⟩ => ⟨routedBaseKind protocol P k cap hcap tag, z⟩)

private theorem routedHistory_cons (a : α) (f : P.Frame) (waiting : List (routedStack).Frame)
    (h : protocol.keep f.1) :
    routedHistory protocol P k cap hcap a (routedBaseFrame protocol P k cap hcap f :: waiting) =
      (f.1, none) :: routedHistory protocol P k cap hcap a waiting := by
  let frame := routedBaseFrame protocol P k cap hcap f
  let project : (routedStack).Frame → Option P.Frame :=
    fun f => (routedProjected protocol f.1).map (·, none)
  let scope (waiting : List (routedStack).Frame) :=
    ProcSystem.reconstruct (fun _ : α => ⟨0, none⟩) reenter ((.inl protocol.tally, waiting), a)
  have hs : scope (frame :: waiting) = scope waiting := rfl
  have hp : project frame = some (f.1, none) :=
    congrArg (Option.map (·, none)) (show routedProjected protocol (.inl f.1) = some f.1 from by
      change (if protocol.keep f.1 then some f.1 else none) = some f.1
      rw [ite_eq_left h])
  change (frame :: waiting).filterMap project ++
    routedMarkers protocol P (min (scope (frame :: waiting)).place (cap a))
      (scope (frame :: waiting)).pass = _
  rw [hs, List.filterMap_cons, hp]
  rfl

private theorem routedBaseFrame_charge (f : P.Frame) :
    let extra := 2 * Nat.card (routedStack).κ + 4
    ((routedStack).encFrame (routedBaseFrame protocol P k cap hcap f)).length + 1 ≤
      (extra + 1) * ((P.encFrame f).length + 1) := by
  intro extra
  let _ := P.finite
  let _ := (routedStack).finite
  have size : ((routedStack).encFrame (routedBaseFrame protocol P k cap hcap f)).length ≤
      (P.encFrame f).length + extra := by
    rcases f with ⟨q, _ | ⟨tag, z⟩⟩
    · simp only [routedBaseFrame, Option.map_none, ProcSystem.encFrame, length_encPair,
        encOption_none, List.length_nil, encSum_inl, List.length_cons, extra]
      omega
    · let lifted := routedBaseKind protocol P k cap hcap tag
      have tagSize := (length_encFinite_lt lifted).le
      have liftedSize := (routedStack).length_encFrame_some (.inl q) lifted z
      have baseSize := P.length_encFrame_some q tag z
      calc
        _ = 2 * (encRoutedRequest eq (.inl q)).length +
            2 * (encFinite (routedStack).κ lifted).length + ((P.proc tag).enc z).length + 3 :=
          liftedSize
        _ ≤ _ := by
          simp only [baseSize, encSum_inl, List.length_cons, extra]
          omega
  have scale : extra ≤ extra * ((P.encFrame f).length + 1) :=
    Nat.le_mul_of_pos_right extra (Nat.succ_pos _)
  change _ ≤ (extra + 1) * _
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem saved_routed_request (a : α)
    (keep : ∀ q, P.kind q ≠ none → protocol.keep q)
    {l : List P.Frame} {c : P.Frame × Option (B)}
    {s s' : ℕ × S} {saved child : P.Frame}
    (call : P.body (((c, l), s), a) = (.inl (saved, child), s')) :
    protocol.keep saved.1 := by
  rcases c with ⟨⟨q, localState⟩, answer⟩
  cases hkind : P.kind q with
  | none =>
    rw [P.body_leaf_of_kind hkind] at call
    rcases P.leaf (((q, l), s), a) with ⟨reply, live⟩
    cases call
  | some tag =>
    rw [P.body_proc_of_kind hkind] at call
    cases step : (P.proc tag).again (P.par ((q, l), a))
        (localState.bind (untag tag)) answer with
    | inr reply => rw [step] at call; cases call
    | inl pair =>
      rw [step] at call
      have req : q = saved.1 :=
        congrArg (fun frames : P.Frame × P.Frame => frames.1.1)
          (Sum.inl.inj (congrArg Prod.fst call))
      rw [← req]
      exact keep q (fun h => by rw [h] at hkind; cases hkind)

private theorem routed_body_map (a : α)
    (hpar : ∀ q waiting, P.par ((q, waiting.map fun f => (f.1, none)), a) =
      P.par ((q, waiting), a))
    (hleaf : ∀ q waiting s, P.leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
      P.leaf (((q, waiting), s), a))
    {l : List P.Frame} {waiting : List (routedStack).Frame}
    (hwaiting : routedHistory protocol P k cap hcap a waiting = l.map fun f => (f.1, none))
    (control : P.Frame × Option (B)) (s : ℕ × S) :
    (routedStack).body ((((routedBaseFrame protocol P k cap hcap control.1,
      control.2.map (Sum.inr ∘ Sum.inr)), waiting), s), a) =
      (P.body (((control, l), s), a)).map
        (Sum.map (Prod.map (routedBaseFrame protocol P k cap hcap)
          (routedBaseFrame protocol P k cap hcap))
          (Sum.inr ∘ Sum.inr)) id := by
  rcases control with ⟨⟨q, stored⟩, answer⟩
  let tag := routedBaseKind protocol P k cap hcap
  let reply : B → RoutedReply B k := Sum.inr ∘ Sum.inr
  let included : (Σ k, (P.proc k).Z) → Σ k, ((routedStack).proc k).Z :=
    fun ⟨k, z⟩ => ⟨tag k, z⟩
  have kind : (routedStack).kind (.inl q) = (P.kind q).map tag := rfl
  change (routedStack).body
    (((((.inl q, stored.map included), answer.map reply), waiting), s), a) = _
  cases hk : P.kind q with
  | none =>
    rw [hk, Option.map_none] at kind
    rw [(routedStack).body_leaf_of_kind kind, P.body_leaf_of_kind hk]
    change ((P.leaf (((q, routedHistory protocol P k cap hcap a waiting), s), a)).map reply id).map
      Sum.inr id = _
    rw [hwaiting, hleaf]
    cases P.leaf ((((q, l), s), a)); rfl
  | some controlTag =>
    rw [hk, Option.map_some] at kind
    rw [(routedStack).body_proc_of_kind kind, P.body_proc_of_kind hk]
    let params := (routedStack).par ((.inl q, waiting), a)
    have hp : params.1 = P.par ((q, l), a) := by
      change P.par ((q, routedHistory protocol P k cap hcap a waiting), a) = _
      rw [hwaiting, hpar]
    let saved := stored.bind (untag controlTag)
    have hs : (stored.map included).bind
        (untag (Z := fun t => ((routedStack).proc t).Z) (tag controlTag)) = saved := by
      have h := untag_map (Z' := fun t => ((routedStack).proc t).Z)
        tag (fun _ z => z) controlTag stored
      rw [Option.map_id_fun'] at h
      exact h
    have decode : (answer.map reply).bind (routedOrdinaryReply k) = answer := by
      cases answer <;> rfl
    let next := (P.proc controlTag).again (P.par ((q, l), a)) saved answer
    have step : ((routedStack).proc (tag controlTag)).again params saved (answer.map reply) =
        next.map (Prod.map id Sum.inl) reply := by
      change (routedStackController protocol P k (.inl controlTag)).again _ _ _ = _
      refine (RawProc.again_routed (P.proc controlTag) (fst encP encNat)
        (routedOrdinaryReply_space k)
        (budget_sumInr (budget_sumInr (budget_id (.refl _))))
        (budget_sumInl (snd _ _)) params _ _).trans ?_
      rw [hp, decode]
      rfl
    rw [hs]
    erw [step]
    unfold next saved
    cases (P.proc controlTag).again (P.par ((q, l), a))
      (stored.bind (untag controlTag)) answer <;> rfl

/-- Execute an ordinary scored call on the rank stack with the same reply and shared state.
The projected history supplies the scoped precision. Only the scored frames physically
suspended by the traversal are charged in addition to the enclosing rank and pass frames. -/
private theorem routed_base_calls (a : α)
    (keep : ∀ q, P.kind q ≠ none → protocol.keep q)
    (hpar : ∀ q waiting, P.par ((q, waiting.map fun f => (f.1, none)), a) =
      P.par ((q, waiting), a))
    (hleaf : ∀ q waiting s, P.leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
      P.leaf (((q, waiting), s), a))
    (q : Q) (waiting : List (routedStack).Frame) {l : List P.Frame}
    (hwaiting : routedHistory protocol P k cap hcap a waiting = l.map fun f => (f.1, none))
    {s : ℕ × S} {out : B × ℕ × S} {W W' n : ℕ}
    (hsize : (2 * Nat.card (routedStack).κ + 5) * (W + 1) ≤ W')
    {BaseOk : B → Prop} {AnswerOk : RoutedReply B k → Prop}
    (liftAnswer : ∀ b, BaseOk b → AnswerOk (.inr (.inr b)))
    (run : Calls P.body P.encFrame (encPair encNat encS) a W l
      (((q, none), none), s) n out BaseOk) :
    Calls (routedStack).body (routedStack).encFrame (encPair encNat encS) a W' waiting
      (((.inl q, none), none), s) ((2 * Nat.card (routedStack).κ + 5) * n)
      (out.map (Sum.inr ∘ Sum.inr) id) AnswerOk := by
  have hstate (s : ℕ × S) (hs : (encPair encNat encS s).length ≤ W) :
      (encPair encNat encS s).length ≤ W' := by
    exact hs.trans ((Nat.le_add_right W 1).trans
      ((Nat.le_mul_of_pos_left _ (by omega)).trans hsize))
  exact run.map_of_call (routedBaseFrame protocol P k cap hcap) (Sum.inr ∘ Sum.inr) id
    (fun l waiting => routedHistory protocol P k cap hcap a waiting = l.map fun f => (f.1, none))
    (fun {_ _ _ _ saved _ _} h body => by
      rw [routedHistory_cons _ _ _ _ _ a saved _ (saved_routed_request protocol P a keep body),
        h, List.map_cons])
    (fun {_ _} h c s => routed_body_map protocol P k cap hcap a hpar hleaf h c s)
    (routedBaseFrame_charge protocol P k cap hcap) hsize hstate liftAnswer hwaiting

/-- The scoped row history of a rank pass, followed by its one capped precision marker. -/
def routedPassHistory (entry : RankEntry Q) (previous : Bool) (a : α)
    (waiting : List (routedStack).Frame) : List P.Frame :=
  routedWaiting protocol P k cap hcap ((.inr (.inl entry), none) :: waiting) ++
    [(protocol.marker (min entry.place (cap a), previous), none)]

/-- The saved phase and rank frames replay the same scope and precision as the pass history. -/
theorem routedHistory_pass (a : α) (entry : RankEntry Q) (previous : Bool)
    (waiting : List (routedStack).Frame)
    (saved : Option (Σ kind, ((routedStack).proc kind).Z)) :
    let root : (routedStack).Frame := (.inr (.inl entry), saved)
    routedHistory protocol P k cap hcap a
        (routedPassFrame protocol P k cap hcap previous :: root :: waiting) =
      routedPassHistory protocol P k cap hcap entry previous a waiting := by
  rfl

/-- Dispatch a pass callback to the ordinary tag-only tally entry, preserving shared state. -/
theorem routed_pass_request (hTally : protocol.isTally protocol.tally)
    (a : α) (previous : Bool) (waiting : List (routedStack).Frame)
    (s : ℕ × S) :
    let pass := routedPassFrame protocol P k cap hcap previous
    (routedStack).body (((((pass.1, none), none), waiting), s), a) =
      (.inl (pass, (.inl protocol.tally, none)), s) := by
  intro pass
  have branch : (routedStack).kind pass.1 = some (routedPassKind protocol P k cap hcap) := by
    change (if protocol.isTally protocol.tally
      then some (Sum.inr true : P.κ ⊕ Bool) else none) = _
    rw [ite_eq_left hTally]
    rfl
  rw [(routedStack).body_proc_of_kind branch]
  rfl

private theorem routed_pass_return (hTally : protocol.isTally protocol.tally)
    (a : α) (previous : Bool) (waiting : List (routedStack).Frame)
    (s : ℕ × S) (reply : RoutedReply B k) :
    let pass := routedPassFrame protocol P k cap hcap previous
    (routedStack).body ((((pass, some reply), waiting), s), a) =
      (.inr reply, s) := by
  intro pass
  have branch : (routedStack).kind pass.1 = some (routedPassKind protocol P k cap hcap) := by
    change (if protocol.isTally protocol.tally
      then some (Sum.inr true : P.κ ⊕ Bool) else none) = _
    rw [ite_eq_left hTally]
    rfl
  change (routedStack).body ((((pass, some reply), waiting), s), a) = _
  rw [(routedStack).body_proc_of_kind branch]
  have saved : pass.2.bind (untag (routedPassKind protocol P k cap hcap)) = some () :=
    untag_mk ..
  rw [saved]
  rfl

/-- Run a pass callback using a certified ordinary tally at its selected precision.
The outer callback has one suspended frame, which is charged once in addition to the tally. -/
theorem routed_tally_pass_calls (hTally : protocol.isTally protocol.tally)
    (a : α) (previous : Bool) (waiting : List (routedStack).Frame)
    (keep : ∀ q, P.kind q ≠ none → protocol.keep q)
    (hpar : ∀ q waiting, P.par ((q, waiting.map fun f => (f.1, none)), a) =
      P.par ((q, waiting), a))
    (hleaf : ∀ q waiting s, P.leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
      P.leaf (((q, waiting), s), a))
    {l : List P.Frame} {s : ℕ × S} {out : B × ℕ × S}
    {W W' n fuel : ℕ}
    (hwaiting : routedHistory protocol P k cap hcap a
        (routedPassFrame protocol P k cap hcap previous :: waiting) =
      l.map fun f => (f.1, none))
    (hsize : (2 * Nat.card (routedStack).κ + 5) * (W + 1) ≤ W')
    (hframe : ((routedStack).encFrame
      (routedPassFrame protocol P k cap hcap previous)).length ≤ W')
    (hcharge : ((routedStack).encFrame
      (routedPassFrame protocol P k cap hcap previous)).length + 1 +
      (2 * Nat.card (routedStack).κ + 5) * n ≤ fuel)
    (hlive : (encPair encNat encS s).length ≤ W')
    (hrest : (encPair encNat encS out.2).length ≤ W')
    {BaseOk : B → Prop} {AnswerOk : RoutedReply B k → Prop}
    (liftAnswer : ∀ b, BaseOk b → AnswerOk (.inr (.inr b)))
    (run : Calls P.body P.encFrame (encPair encNat encS) a W l
      (((protocol.tally, none), none), s) n out BaseOk) :
    let pass := routedPassFrame protocol P k cap hcap previous
    Calls (routedStack).body (routedStack).encFrame (encPair encNat encS) a W' waiting
      (((pass.1, none), none), s) fuel (out.map (Sum.inr ∘ Sum.inr) id) AnswerOk := by
  intro pass
  let _ := (routedStack).finite
  have hentry : ((routedStack).encFrame (pass.1, none)).length ≤ W' := by
    refine le_trans ?_ hframe
    change ((routedStack).encFrame (pass.1, none)).length ≤ ((routedStack).encFrame pass).length
    have size := (routedStack).length_encFrame_some pass.1 (routedPassKind protocol P k cap hcap) ()
    have savedLength :
        ((routedStack).encFrame pass).length = 2 * (encRoutedRequest eq pass.1).length +
          2 * (encFinite (routedStack).κ (routedPassKind protocol P k cap hcap)).length + 3 := by
      let _ := (routedStack).finite
      exact size
    rw [savedLength]
    change (encPair (encRoutedRequest eq) (encRoutedSaved protocol P k) (pass.1, none)).length ≤ _
    rw [length_encPair]
    change 2 * (encRoutedRequest eq pass.1).length + 1 ≤ _
    omega
  obtain ⟨answer, state⟩ := out
  exact .call (routed_pass_request protocol P k cap hcap hTally a previous waiting s) hentry hlive
    (routed_base_calls protocol P k cap hcap a keep hpar hleaf _ _ hwaiting hsize liftAnswer run)
    (.ret (routed_pass_return protocol P k cap hcap hTally a previous waiting state
      (.inr (.inr answer))) hframe hrest (liftAnswer answer run.answer_ok))
    hcharge le_rfl

/-- Compose both bucket scans on one evaluator. The local operations keep the live word at
most the first pass's initial word. The tally preserves it and the controller clears it
before returning, so both scans use the same word register and the same workspace bound. -/
theorem routed_rank_calls_of_tally (encodeCount : ℕ → B)
    (decodeCount : ∀ n, protocol.count (encodeCount n) = some n)
    (AnswerOk : α → RoutedReply B k → Prop)
    (digitOk : ∀ a d, AnswerOk a (.inl d))
    (wordOk : ∀ a r, AnswerOk a (.inr (.inl r))) :
    ∃ C : ℕ, ∀ (entry : RankEntry Q) (a : α) (waiting : List (routedStack).Frame)
      (bucket : ℕ → ℕ → Fin (k + 1)) (count : Bool → ℕ → Fin (k + 1))
      (s : S) (W tallyFuel fuel : ℕ),
      let u := min entry.place (cap a)
      let route : RoutedRequest Q := .inr (.inl entry)
      let proc := (routedStack).proc routedRankTag
      let params := (routedStack).par ((route, waiting), a)
      (∀ previous q, let v := if previous then u - 1 else u
        0 < q → q ≤ 2 ^ v → count previous q = bucket v q) →
      2 * (encRoutedRequest eq route).length + C + 1 ≤ W →
      2 * (encRoutedRequest eq route).length + C + tallyFuel ≤ fuel →
      (encPair encNat encS (2 ^ u, s)).length ≤ W →
      (∀ z previous q, q ≤ 2 ^ u →
        proc.Saves params z (.inr (.inr (previous, .inr protocol.tally))) →
        let owner : (routedStack).Frame := (route, some ⟨routedRankTag, z⟩)
        let pass := routedPassFrame protocol P k cap hcap previous
        Calls (routedStack).body (routedStack).encFrame (encPair encNat encS) a W
          (owner :: waiting) (((pass.1, none), none), q, s) tallyFuel
          (.inr (.inr (encodeCount (count previous q).val)), q, s) (AnswerOk a)) →
      Calls (routedStack).body (routedStack).encFrame (encPair encNat encS) a W waiting
        (((route, none), none), 0, s) fuel
        (.inl (scoreBucketRankDigit (fun v q => (bucket v q).val) k u), 0, s) (AnswerOk a) := by
  obtain ⟨C, charge⟩ := routed_rank_saved_charge protocol P k cap hcap
  refine ⟨C, ?_⟩
  intro entry a waiting bucket count s W tallyFuel fuel u route proc params
    hcount hframe hcharge hmax tally
  have hstate (q : ℕ) (hq : q ≤ 2 ^ u) : (encPair encNat encS (q, s)).length ≤ W := by
    simp only [length_encPair] at hmax ⊢
    have length := Turing.MultiTapeTM.length_encNat_mono hq
    omega
  let response (previous : Bool) (live : ℕ × S) := (count previous live.1, live)
  let oracle : RoutedRequest Q → ℕ × S → RoutedReply B k × ℕ × S :=
    fun r live => match r with
      | .inr (.inr q) => routedOracle u encodeCount response q live
      | _ => (.inl zeroDig, live)
  let Inv (live : ℕ × S) := live.1 ≤ 2 ^ u ∧ live.2 = s
  have fit (r : RoutedRequest Q) :
      ((routedStack).encFrame (r, none)).length = 2 * (encRoutedRequest eq r).length + 1 := by
    change (encPair (encRoutedRequest eq) (encRoutedSaved protocol P k) (r, none)).length = _
    rw [length_encPair]
    rfl
  have run := routedController_runsTo protocol k u encodeCount decodeCount
    bucket response 0 s (by
      intro previous q v hp hq
      exact congrArg (·, q, s) (hcount previous q hp hq))
  refine routed_rank_calls protocol P k cap hcap entry a waiting oracle (0, s) _ W fuel
    Inv (AnswerOk a) run (by rw [fit route]; omega) ?_ ?_ ⟨Nat.zero_le _, rfl⟩ (digitOk a _)
  · intro live h
    obtain ⟨q, memory⟩ := live
    obtain ⟨hq, rfl⟩ := h
    exact hstate q hq
  · intro z child live hs hlive
    obtain ⟨q, memory⟩ := live
    obtain ⟨hq, he⟩ := hlive
    change memory = s at he
    subst memory
    let owner : (routedStack).Frame := (route, some ⟨routedRankTag, z⟩)
    have hc := charge entry a waiting z child hs
    change ((routedStack).encFrame owner).length + 1 +
      2 * (encRoutedRequest eq child).length ≤ 2 * (encRoutedRequest eq route).length + C at hc
    have ownerFits : ((routedStack).encFrame owner).length ≤ W := by omega
    have routed := hs
    change ∃ request, (routedController protocol k).Saves (decide (u = 0)) z request ∧
      child = .inr (.inr request) at routed
    obtain ⟨⟨previous, cmd | request⟩, saved, rfl⟩ := routed
    · have hchild : ((routedStack).encFrame (.inr (.inr (previous, .inl cmd)), none)).length
          ≤ W := by
        rw [fit]
        omega
      have wordBound :
          (wordReply k u previous cmd q).2 ≤ 2 ^ u := by
        have prevBound : 2 ^ (if previous then u - 1 else u) ≤ 2 ^ u :=
          Nat.pow_le_pow_right (by decide) (by cases previous; exacts [le_rfl, Nat.sub_le ..])
        cases cmd
        · exact prevBound
        · exact hq
        · exact (Nat.sub_le ..).trans hq
        · exact Nat.zero_le _
      have leaf := routed_word_leaf protocol P k cap hcap entry previous cmd a q s waiting owner.2
      change (routedStack).leaf ((((.inr (.inr (previous, .inl cmd)), owner :: waiting),
        q, s), a)) = _ at leaf
      have run := (routedStack).calls_leaf (n := 0) (a := a) (l := owner :: waiting)
        (s := (q, s)) (q := .inr (.inr (previous, .inl cmd))) rfl hchild (hstate q hq)
        (AnswerOk a) (by rw [leaf]; exact wordOk a _)
      rw [leaf] at run
      have spent : ((routedStack).encFrame owner).length + 1 + 0 ≤ fuel := by omega
      exact ⟨ownerFits, ⟨wordBound, rfl⟩, 0, spent, run⟩
    · change ∃ r, (ScoreBucketProc.rankProc k).Saves (decide (u = 0)) z r ∧
        (previous, .inr request) = routedPass protocol.tally r at saved
      obtain ⟨⟨pass, cmd⟩, _, tag⟩ := saved
      have entry : request = protocol.tally := by cases cmd <;> cases tag; rfl
      subst request
      have spent : ((routedStack).encFrame owner).length + 1 + tallyFuel ≤ fuel := by omega
      exact ⟨ownerFits, ⟨hq, rfl⟩, tallyFuel, spent, tally z previous q hq hs⟩


end RoutedStack

section Stack

variable {PPar : Type} {encP : PPar ↪ List Bool}
  (P : ProcSystem encA encP (encRequest e K capacity) (ScoreStack.encReply K capacity)
    (encPair encNat encS)) (k : ℕ)

variable (cap : α → ℕ)
  (hcap : ComputableInSpace cap encA encUnary fun a => (encA a).length.log2)

/-- Run rank entries, word operations and scored calls on the scored row evaluator. -/
noncomputable abbrev system :
    ProcSystem encA (encStackPar encP) (encStackCall e K capacity)
      (encReply K capacity k) (encPair encNat encS) :=
  routedSystem (scoredProtocol e K capacity) P k cap hcap

local notation "stack" => system P k cap hcap

/-- Only the original scored requests and tally entries survive the ordinary projection.
The marker for an active tally is appended separately. -/
abbrev scoredWaiting := routedWaiting (scoredProtocol e K capacity) P k cap hcap

private theorem scoredWaiting_no_marker (waiting : List (stack).Frame) :
    ∀ frame ∈ scoredWaiting P k cap hcap waiting, ∀ t, frame.1 ≠ .inl (.inl (some t)) := by
  intro frame mem t
  exact routedWaiting_avoids (scoredProtocol e K capacity) P k cap hcap
    waiting (.inl (.inl (some t))) rfl frame mem

private theorem scoredWaiting_erase (waiting : List (stack).Frame) :
    (scoredWaiting P k cap hcap waiting).map (fun f => ((f.1, none) : P.Frame)) =
      scoredWaiting P k cap hcap waiting := by
  exact routedWaiting_erase (scoredProtocol e K capacity) P k cap hcap waiting

/-- A rank word operation inherits the entry's capped output place. Its pass bit chooses the
precision used by the local operation, which preserves the other shared registers. -/
theorem system_word_leaf (t : ℕ) (previous : Bool) (command : ScoreBucketProc.Request)
    (a : α) (word : ℕ) (s : S) (waiting : List (stack).Frame)
    (saved : Option (Σ kind, ((stack).proc kind).Z)) :
    let root : (stack).Frame := (.inr (.inl ⟨t, none⟩), saved)
    ((stack).leaf ((((.inr (.inr (previous, .inl command)), root :: waiting), word, s), a))) =
      let (reply, next) := wordReply k (min t (cap a)) previous command word
      (.inr (.inl reply), next, s) := by
  exact routed_word_leaf (scoredProtocol e K capacity) P k cap hcap
    ⟨t, none⟩ previous command a word s waiting saved

/-- The suspended pass entry keeps its precision selector and has a unit local state. -/
abbrev passFrame := routedPassFrame (scoredProtocol e K capacity) P k cap hcap

/-- The selected pass supplies the ordinary tally child's reconstructed precision.
Its suspended caller keeps the pass bit on the actual stack. -/
theorem system_tally_parameters (t : ℕ) (previous : Bool) (a : α)
    (waiting : List (stack).Frame) (savedRank : Option (Σ kind, ((stack).proc kind).Z)) :
    let root : (stack).Frame := (.inr (.inl ⟨t, none⟩), savedRank)
    let pass := passFrame P k cap hcap previous
    let marker : P.Frame := (passScope e K capacity (min t (cap a)) previous, none)
    ((stack).par ((.inl (.inl (.inl none)), pass :: root :: waiting), a)).1 =
      P.par (((.inl (.inl none), scoredWaiting P k cap hcap waiting ++ [marker]), a)) := by
  exact routed_tally_parameters (scoredProtocol e K capacity) P k cap hcap
    ⟨t, none⟩ previous a waiting savedRank

/-- Project the ordinary call history with the current pass's single precision marker. -/
abbrev scoredHistory := routedHistory (scoredProtocol e K capacity) P k cap hcap

/-- A rank pass replays one marker after the pre-existing ordinary waiting requests. -/
private theorem scoredHistory_pass (a : α) (t : ℕ) (previous : Bool) (waiting : List (stack).Frame)
    (saved : Option (Σ kind, ((stack).proc kind).Z)) :
    let root : (stack).Frame := (.inr (.inl ⟨t, none⟩), saved)
    scoredHistory P k cap hcap a (passFrame P k cap hcap previous :: root :: waiting) =
      scoredWaiting P k cap hcap waiting ++
        [(passScope e K capacity (min t (cap a)) previous, none)] := by
  exact routedHistory_pass (scoredProtocol e K capacity) P k cap hcap
    a ⟨t, none⟩ previous waiting saved

/-- Dispatch a pass callback to the ordinary tag-only tally entry, preserving shared state. -/
theorem system_pass_request (a : α) (previous : Bool) (waiting : List (stack).Frame)
    (s : ℕ × S) :
    let pass := passFrame P k cap hcap previous
    (stack).body (((((pass.1, none), none), waiting), s), a) =
      (.inl (pass, (.inl (.inl (.inl none)), none)), s) := by
  exact routed_pass_request (scoredProtocol e K capacity) P k cap hcap
    rfl a previous waiting s

/-- Run a pass callback using a certified ordinary tally at its selected precision.
The outer callback has one suspended frame, which is charged once in addition to the tally. -/
theorem tally_pass_calls (a : α) (previous : Bool) (waiting : List (stack).Frame)
    (markers : ∀ t, P.kind (.inl (.inl (some t))) = none)
    (hpar : ∀ q waiting, P.par ((q, waiting.map fun f => (f.1, none)), a) =
      P.par ((q, waiting), a))
    (hleaf : ∀ q waiting s, P.leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
      P.leaf (((q, waiting), s), a))
    {l : List P.Frame} {s : ℕ × S} {out : ScoredReply K capacity × ℕ × S}
    {W W' n fuel : ℕ}
    (hwaiting : scoredHistory P k cap hcap a (passFrame P k cap hcap previous :: waiting) =
      l.map fun f => (f.1, none))
    (hsize : (2 * Nat.card (stack).κ + 5) * (W + 1) ≤ W')
    (hframe : ((stack).encFrame (passFrame P k cap hcap previous)).length ≤ W')
    (hcharge : ((stack).encFrame (passFrame P k cap hcap previous)).length + 1 +
      (2 * Nat.card (stack).κ + 5) * n ≤ fuel)
    (hlive : (encPair encNat encS s).length ≤ W')
    (hrest : (encPair encNat encS out.2).length ≤ W')
    (run : Calls P.body P.encFrame (encPair encNat encS) a W l
      (((.inl (.inl none), none), none), s) n out) :
    let pass := passFrame P k cap hcap previous
    Calls (stack).body (stack).encFrame (encPair encNat encS) a W' waiting
      (((pass.1, none), none), s) fuel (out.map (Sum.inr ∘ Sum.inr) id) := by
  refine routed_tally_pass_calls (scoredProtocol e K capacity) P k cap hcap
    rfl a previous waiting ?_ hpar hleaf hwaiting hsize hframe hcharge hlive hrest
    (fun _ _ => trivial) run
  intro q hq
  rcases q with (((_ | t) | _) | _)
  · rfl
  · exact (hq (markers t)).elim
  · rfl
  · rfl


end Stack

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- Install the bucket rank controller on the scored evaluator with precision replay. -/
noncomputable abbrev scoredWithBucketRank
    (select : TPar × Option ℕ → TPar)
    (hselect : ComputableInSpace select (encPrecisionSelection encT) encT
      fun x => (encPrecisionSelection encT x).length)
    (k : ℕ) (cap : α → ℕ)
    (hcap : ComputableInSpace cap encA encUnary fun a => (encA a).length.log2) :=
  system (scoredSystemWithReplay place hplace other hother init hinit tally row walk N
    classify θ b precision rowContext hcontext select hselect) k cap hcap

section ScopedProof

variable (select : TPar × Option ℕ → TPar)
  (hselect : ComputableInSpace select (encPrecisionSelection encT) encT
    fun x => (encPrecisionSelection encT x).length)

local notation "replayedTally" =>
  ScoreTerminalTour.RoutedTally.systemWithReplay (readAt := zeroRead)
    (other := otherLeaf) hplace (budget_const zeroDig) (otherLeaf_space other hother)
    init hinit select hselect tally

local notation "replayed" =>
  scoredSystemWithReplay place hplace other hother init hinit tally row walk N
    classify θ b precision rowContext hcontext select hselect

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- Replay markers cannot save a frame, and the scored evaluator reads its waiting
history by request. These are the transport premises of `tally_pass_calls`. -/
private theorem replay_transport (a : α) :
    (∀ t, (replayed).kind (.inl (.inl (some t))) = none) ∧
    (∀ q waiting, (replayed).par ((q, waiting.map fun f => (f.1, none)), a) =
      (replayed).par ((q, waiting), a)) ∧
    (∀ q waiting s, (replayed).leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
      (replayed).leaf (((q, waiting), s), a)) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro q waiting
    exact (system_erase_saved (tourScope := TourScope.keep _ _) replayedTally row walk N classify
      θ b precision rowContext
      (place ∘ Prod.fst) hcontext (replayPlace_space place hplace) q waiting a).1
  · intro q waiting s
    exact (system_erase_saved (tourScope := TourScope.keep _ _) replayedTally row walk N classify
      θ b precision rowContext
      (place ∘ Prod.fst) hcontext (replayPlace_space place hplace) q waiting a).2 s

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- The rank's ordinary tally child uses the pass precision below all earlier callers.
The projected waiting list contains only one precision marker. -/
theorem replay_pass_tally_parameters (k t : ℕ) (cap : α → ℕ)
    (hcap : ComputableInSpace cap encA encUnary fun a => (encA a).length.log2)
    (previous : Bool) (a : α)
    (waiting : List (system (replayed) k cap hcap).Frame)
    (saved : Option (Σ kind, ((system (replayed) k cap hcap).proc kind).Z)) :
    let ranked := system (replayed) k cap hcap
    let pass := passFrame (replayed) k cap hcap previous
    let root : ranked.Frame := (.inr (.inl ⟨t, none⟩), saved)
    let ((p, _, _), _) := ranked.par ((.inl (.inl (.inl none)), pass :: root :: waiting), a)
    let u := min t (cap a)
    p = (select (init a, some (if previous then u - 1 else u)), .nop) := by
  intro ranked pass root
  let u := min t (cap a)
  have routed := system_tally_parameters (replayed) k cap hcap t previous a waiting saved
  change (ranked.par ((.inl (.inl (.inl none)), pass :: root :: waiting), a)).1 = _ at routed
  change Prod.fst (ranked.par ((.inl (.inl (.inl none)), pass :: root :: waiting), a)).1 = _
  rw [routed]
  let w := scoredWaiting (replayed) k cap hcap waiting
  let v := if previous then u - 1 else u
  change ((replayed).par ((.inl (.inl none), w ++ [(.inl (.inl (some v)), none)]), a)).1 = _
  have scope := tourWaiting_replay_append_marker (tourScope := TourScope.keep _ _) replayedTally
    row walk N classify θ b precision
    rowContext (place ∘ Prod.fst) hcontext (replayPlace_space place hplace) w v
    (scoredWaiting_no_marker (replayed) k cap hcap waiting)
  unfold scoredSystemWithReplay at *
  rw [system_tour_parameters (tourScope := TourScope.keep _ _),
    ScoreTerminalTour.RoutedTally.systemWithReplay_parameters, scope]
  rfl

include hplace hother init hinit tally row walk N classify θ b precision rowContext hcontext in
/-- The selected pass runs a raw traversal at the replayed precision on the rank evaluator.
Guarded inverse requests use a row digit certificate only when the probe accepts. The space
bound charges the pass frame and the translated traversal frames. -/
theorem replay_rank_tally_calls (k t : ℕ) (cap : α → ℕ)
    (hcap : ComputableInSpace cap encA encUnary fun a => (encA a).length.log2)
    (previous : Bool) (a : α)
    (waiting : List (system (replayed) k cap hcap).Frame)
    (saved : Option (Σ kind, ((system (replayed) k cap hcap).proc kind).Z))
    (s : ℕ × S) (out : ScoreTerminalTour.Answer (SourceTour.Node K) × (ℕ × S))
    (W W' n fuel : ℕ) (Inv : ℕ × S → Prop)
    (motion : Tour S (SourceTour.Node K) (SourceTour.Candidate K) φ β)
    (motionReply : φ → S → β × S) (read : SourceTour.Node K → S → ℕ → Dig)
    (digitFuel : ScoreQuery K → ℕ × S → ℕ) :
    let ranked := system (replayed) k cap hcap
    let pass := passFrame (replayed) k cap hcap previous
    let root : ranked.Frame := (.inr (.inl ⟨t, none⟩), saved)
    let u := min t (cap a)
    let marker : (replayed).Frame := (passScope e K capacity u previous, none)
    let history := scoredWaiting (replayed) k cap hcap waiting ++ [marker]
    let params := select (init a, some (if previous then u - 1 else u))
    let scale := 2 * Nat.card ranked.κ + 5
    let t := place params
    let semantic := ScoreTerminalTour.reply motion t read motionReply
    let suspend := replayedTallyFrame place hplace other hother init hinit tally row walk N
      classify θ b precision rowContext hcontext select hselect
    let allowance := probeAllowance place hplace other hother init hinit tally row walk N
      classify θ b precision rowContext hcontext
    let childFuel q live :=
      if ScoreTerminalTour.usesProbe q then allowance q + digitFuel q live else 0
    tally.RunsTo params semantic (tally.start params, none) s out →
    ((replayed).encFrame (.inl (.inl none), none)).length ≤ W →
    ((replayed).encFrame (.inl (.inr (.inr .guard)), none)).length ≤ W →
    n ≤ W →
    (∀ live, Inv live → (encPair encNat encS live).length ≤ W) →
    (∀ z q live, tally.Saves params z q → Inv live → Inv (semantic q live).2) →
    (∀ z q live, tally.Saves params z q → ScoreTerminalTour.usesProbe q = false →
      Inv live → other (params, q, live) = semantic q live) →
    (∀ z q, tally.Saves params z q →
      ((replayed).encFrame (.inl (.inr (.inl q)), none)).length ≤ W) →
    (∀ z q live, tally.Saves params z q → Inv live →
      ((replayed).encFrame (suspend z)).length + 1 + childFuel q live ≤ n) →
    (∀ z q live, tally.Saves params z q → Inv live → ScoreTerminalTour.isInverseRead q →
      (ScoreTerminalTour.inverseProbeOffset t q live.1).isSome →
      ∀ saved : Option (Σ k, ((replayed).proc k).Z),
        Calls (replayed).body (replayed).encFrame (encPair encNat encS) a W
          ((.inl (.inr (.inl q)), saved) :: suspend z :: history)
          (((.inl digitCall, none), none), live) (digitFuel q live)
          (.inl (.inr (inverseProbeCallback t q read .digit live).1), live)) →
    (∀ z q live, tally.Saves params z q → Inv live → ScoreTerminalTour.isForwardRead q →
      Calls (replayed).body (replayed).encFrame (encPair encNat encS) a W
        (suspend z :: history) (((.inl (.inr (.inl q)), none), none), live)
        (childFuel q live) (.inl (.inl (semantic q live).1), (semantic q live).2)) →
    Inv s → scale * (W + 1) ≤ W' → (ranked.encFrame pass).length ≤ W' →
    (ranked.encFrame pass).length + 1 + scale * n ≤ fuel →
    (encPair encNat encS s).length ≤ W' → (encPair encNat encS out.2).length ≤ W' →
    Calls ranked.body ranked.encFrame (encPair encNat encS) a W' (root :: waiting)
      (((pass.1, none), none), s) fuel
      (out.map (Sum.inr ∘ Sum.inr ∘ Sum.inl ∘ Sum.inl) id) := by
  intro ranked pass root u marker history params scale t' semantic suspend allowance childFuel
    run hentry hguard hn hstate hinv hleaf hqueries hbudget hdigit hforward hs
    hsize hframe hcharge hlive hrest
  have layout := system_tally_parameters (replayed) k cap hcap t previous a waiting saved
  have selected := replay_pass_tally_parameters place hplace other hother init hinit tally row
    walk N classify θ b precision rowContext hcontext select hselect k t cap hcap
    previous a waiting saved
  have hparams : ((replayed).par ((.inl (.inl none), history), a)).1 = (params, .nop) :=
    (congrArg Prod.fst layout).symm.trans selected
  have hp : replayedParams place hplace other hother init hinit tally row walk N classify θ b
      precision rowContext hcontext select hselect a history = params :=
    let actual := replayed_tour_parameters place hplace other hother init hinit tally row walk N
      classify θ b precision rowContext hcontext select hselect (.inl none) history a
    (congrArg Prod.fst actual).symm.trans (congrArg Prod.fst hparams)
  have baseCall := scoredSystem_tally_calls place hplace other hother init hinit tally row walk N
    classify θ b precision rowContext hcontext select hselect motion motionReply read a s out
    history n W Inv digitFuel hs hn hstate hentry hguard
  dsimp only at baseCall
  rw [hp] at baseCall
  have baseRun := baseCall run hinv hleaf hqueries hbudget hdigit hforward
  obtain ⟨markers, par, leaf⟩ := replay_transport place hplace other hother init hinit tally row
    walk N classify θ b precision rowContext hcontext select hselect a
  have trace : scoredHistory (replayed) k cap hcap a (pass :: root :: waiting) = history := by
    exact scoredHistory_pass (replayed) k cap hcap a t previous waiting saved
  have erased : history.map (fun f => ((f.1, none) : (replayed).Frame)) = history := by
    unfold history
    rw [List.map_append, scoredWaiting_erase (replayed) k cap hcap]
    rfl
  let answer : ScoredReply K capacity × ℕ × S := out.map (Sum.inl ∘ Sum.inl) id
  have lifted := tally_pass_calls (replayed) k cap hcap a previous (root :: waiting)
    markers par leaf (l := history) (s := s) (out := answer)
    (W := W) (W' := W') (n := n) (fuel := fuel)
    (trace.trans erased.symm) hsize hframe hcharge hlive hrest baseRun
  unfold answer at lifted
  rw [Prod.map_map] at lifted
  exact lifted

end ScopedProof

end BucketRank

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack.ScoreStack

end
