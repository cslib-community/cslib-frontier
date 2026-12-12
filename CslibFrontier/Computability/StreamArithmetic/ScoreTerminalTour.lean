/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcSystem
public import CslibFrontier.Computability.StreamArithmetic.ScoreWordTour
-- The inverse probe proofs use the assembly's local digit selection and reverse-read equations.
import all CslibFrontier.Computability.StreamArithmetic.ScoreWordTour
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FoldRight
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcAnswer

/-!
# Score assembly followed by terminal motion

Each marked start of a terminal program is preceded by a score assembly at its source.
The transition into the terminal program preserves the rounded word in the shared register.
Reversing that transition enters the score assembly at its rounded halt, so reverse clipping
can consume the word before any digit query. The terminal program can have several marked
starts at a target, including starts at distinct sources with the same score.
The indexed control delegates local candidate selection to the score and motion controls.
Its machine step takes space linear in the encoded scratch parameters, frame and reply.
The probe checks the live word before a digit read in either direction. A forward guard
can finish clipping locally. Its two callbacks suspend one bit of local control, with the
word in shared state. Combine `tallyProc_runsTo` with `RoutedTally.tally_calls_of_runsTo`
to run a tally on this stack. `RoutedTally.digit_read_charges` pays for both frames on an
accepted read. The caller supplies the digit reader, local and motion leaves, and the
remaining workspace bounds.

This is the graph composition for the incoming rank in Lemma 11.7 of
[OpenAI, *Exact Derandomization of Logarithmic Space*][OpenAI2026LogSpace].
-/

public section

namespace Cslib.StreamArithmetic.ScoreTerminalTour

open Turing.MultiTapeTM

/-- A score is assembled for a marked start of the motion graph, then the motion runs. -/
inductive Node (κ : Type) where
  /-- Score assembly for the given motion start. -/
  | score (origin : κ) (node : ScoreWordTour.Node)
  /-- A node of the terminal motion. -/
  | motion (node : κ)

/-- A predecessor in either graph, or the boundary between the two graphs. -/
inductive Candidate (ι : Type) where
  /-- Invert a score-assembly step. -/
  | score (index : ScoreWordTour.Candidate)
  /-- Invert the handoff from score assembly to motion. -/
  | attach
  /-- Invert a terminal-motion step. -/
  | motion (index : ι)
  deriving DecidableEq

/-- Requests for the composed predecessor search. -/
inductive Request (κ ι : Type) where
  /-- Leave the shared registers alone. -/
  | nop
  /-- Advance the score or terminal-motion node. -/
  | step (node : Node κ)
  /-- Check the indicated predecessor. -/
  | pre (node : Node κ) (index : Candidate ι)

/-- A rejected move, a count, or the next node. -/
abbrev Answer (κ : Type) := Option (ℕ ⊕ Node κ)

variable {S κ ι φ β : Type} (m : Tour S κ ι φ β) (t : ℕ) (read : κ → S → ℕ → Dig)

/-- Assembly runs at a marked legal motion start. Motion otherwise keeps its own legality. -/
def Legal (P : κ → Prop) : Node κ → Prop
  | .score a k => P a ∧ m.mark a = true ∧ ScoreWordTour.Legal t k
  | .motion k => P k

private def index (scoreIdx : κ → ScoreWordTour.Node → ScoreWordTour.Candidate)
    (motionIdx : κ → ι) : Node κ → Candidate ι
  | .score _ .done => .attach
  | .score a k => .score (scoreIdx a k)
  | .motion k => .motion (motionIdx k)

private def control (motion : Tour.Control κ ι φ β)
    (score : κ → Tour.Control ScoreWordTour.Node ScoreWordTour.Candidate
      ScoreWordTour.Request ScoreWordTour.Answer) :
    Tour.Control (Node κ) (Candidate ι) (Request κ ι) (Answer κ) where
  cands
    | .score a k => ((score a).cands k).map .score
    | .motion k => if motion.mark k then [.attach] else (motion.cands k).map .motion
  idx := index (fun a => (score a).idx) motion.idx
  mark
    | .score a k => (score a).mark k
    | .motion _ => false
  final
    | .score _ _ => false
    | .motion k => motion.final k
  out := id
  nop := .nop
  ask := .pre
  got _ _ := Tour.answerNode
  askUp := .step
  gotUp _ := Tour.answerNode

private def step : (ℕ × S) × Node κ → Option ((ℕ × S) × Node κ)
  | (s, .score a .done) => some (s, .motion a)
  | (s, .score a k) => ((ScoreWordTour.tour t (read a)).step (s, k)).map
      fun (z, l) => (z, .score a l)
  | ((word, s), .motion k) => (m.step (s, k)).map fun (z, l) => ((word, z), .motion l)

private def pre : (ℕ × S) × Node κ → Candidate ι → Option ((ℕ × S) × Node κ)
  | (s, .score a k), .score i => ((ScoreWordTour.tour t (read a)).pre (s, k) i).map
      fun (z, l) => (z, .score a l)
  | (s, .motion k), .attach => if m.mark k then some (s, .score k .done) else none
  | ((word, s), .motion k), .motion i =>
    if m.mark k then none else (m.pre (s, k) i).map fun (z, l) => ((word, z), .motion l)
  | _, _ => none

/-- Prepend an assembly to each marked motion start, keeping the rounded word while the motion
runs. Only the empty assembly nodes are counted as starts of the composed tour. -/
def tour : Tour (ℕ × S) (Node κ) (Candidate ι) (Request κ ι) (Answer κ) where
  toControl := control m.toControl (fun a => (ScoreWordTour.tour t (read a)).toControl)
  step := step m t read
  pre := pre m t read

/-- Begin enumeration in the local graph. A marked motion node has only its handoff edge. -/
private def firstCandidate (mark : κ → Bool) (first : Bool → κ → Tour.Sub ι)
    (finishCount : ℕ) (forward : Bool) : Node κ → Tour.Sub (Candidate ι)
  | .score _ k => Tour.mapSub .score (ScoreWordTour.firstCandidate finishCount forward k)
  | .motion k => if mark k then .ask .attach else Tour.mapSub .motion (first forward k)

/-- Resume enumeration using the index in the appropriate component. -/
private def nextCandidate (mark : κ → Bool) (next : Bool → κ → ι → Tour.Sub ι)
    (finishCount : ℕ) (forward : Bool) : Node κ → Candidate ι → Tour.Sub (Candidate ι)
  | .score _ k, .score i => Tour.mapSub .score (ScoreWordTour.nextCandidate finishCount forward k i)
  | .motion k, .motion i => if mark k then .exit else Tour.mapSub .motion (next forward k i)
  | _, _ => .exit

/-- Run one control step using only indexed candidate enumeration in each component. -/
def act (motion : Tour.Control κ ι φ β) (p : ScoreWordTour.ControlParams)
    (first : Bool → κ → Tour.Sub ι) (next : Bool → κ → ι → Tour.Sub ι)
    (f : Tour.Frame (Node κ) (Candidate ι)) (o : Option (Answer κ)) :
    (Tour.Frame (Node κ) (Candidate ι) × Request κ ι) ⊕ Answer κ :=
  (control motion (fun _ => ScoreWordTour.control p.place p.finishCount)).actWithCandidates
    (firstCandidate motion.mark first p.finishCount) (nextCandidate motion.mark next p.finishCount)
    p.bound f o

private theorem act_congr (u v : Tour.Control κ ι φ β) (p : ScoreWordTour.ControlParams)
    (first : Bool → κ → Tour.Sub ι) (next : Bool → κ → ι → Tour.Sub ι)
    (hm : u.mark = v.mark) (hf : u.final = v.final) (hi : u.idx = v.idx)
    (f : Tour.Frame (Node κ) (Candidate ι)) (o : Option (Answer κ)) :
    act u p first next f o = act v p first next f o := by
  let c₁ := control u (fun _ => ScoreWordTour.control p.place p.finishCount)
  let c₂ := control v (fun _ => ScoreWordTour.control p.place p.finishCount)
  have he : { c₁ with cands := c₂.cands } = c₂ := by
    simp only [c₁, c₂, control, hm, hf, hi]
  simp only [act, hm]
  change c₁.actWithCandidates _ _ p.bound f o = c₂.actWithCandidates _ _ p.bound f o
  rw [← he]
  cases f with
  | mk ph ctr tok node sub => cases sub <;> cases ph <;> rfl

private theorem order_score (motion : Tour.Control κ ι φ β) (t n : ℕ) (b : Bool)
    (a : κ) (k : ScoreWordTour.Node) :
    (control motion (fun _ => ScoreWordTour.control t n)).order b (.score a k) =
      ((ScoreWordTour.control t n).order b k).map Candidate.score := by
  cases b <;> simp [Tour.Control.order, control, List.map_reverse]

private theorem order_motion (motion : Tour.Control κ ι φ β) (t n : ℕ) (b : Bool) (k : κ) :
    (control motion (fun _ => ScoreWordTour.control t n)).order b (.motion k) =
      if motion.mark k then [.attach] else (motion.order b k).map Candidate.motion := by
  cases b <;> by_cases h : motion.mark k <;>
    simp [Tour.Control.order, control, h, List.map_reverse]

/-- If motion enumerates its own candidates by index, the composed control also agrees with
its predecessor list in both directions. The functions supplied to it only select one index. -/
theorem act_eq [DecidableEq ι] (cap : ℕ)
    (first : Bool → κ → Tour.Sub ι) (next : Bool → κ → ι → Tour.Sub ι)
    (hfirst : ∀ b k, first b k = Tour.go (m.toControl.order b k))
    (hnext : ∀ b k i, next b k i = Tour.go (Tour.after i (m.toControl.order b k)))
    (f : Tour.Frame (Node κ) (Candidate ι)) (o : Option (Answer κ)) :
    act m.toControl (.ofPlace t cap) first next f o = (tour m t read).toControl.act cap f o := by
  have hc : (tour m t read).toControl =
      control m.toControl (fun _ => ScoreWordTour.control t (ScoreWordTour.sumCount (t + 5))) := by
    change control m.toControl (fun a => (ScoreWordTour.tour t (read a)).toControl) = _
    simp only [ScoreWordTour.tour_toControl]
  rw [hc, act, ScoreWordTour.ControlParams.ofPlace, Tour.Control.act]
  congr 1
  · funext b k
    cases k with
    | score a k =>
      rw [firstCandidate, order_score, Tour.go_map, ScoreWordTour.firstCandidate_eq t]
    | motion k =>
      rw [firstCandidate, order_motion, hfirst]
      by_cases h : m.mark k
      · simp [h, Tour.go]
      · simp [h, Tour.go_map]
  · funext b k i
    cases k with
    | score a k =>
      rw [order_score]
      cases i with
      | score i =>
        rw [nextCandidate, Tour.after_map (fun _ _ h => Candidate.score.inj h), Tour.go_map,
          ScoreWordTour.nextCandidate_eq t]
      | attach | motion =>
        rw [Tour.after_of_not_mem (by simp)]
        rfl
    | motion k =>
      rw [order_motion]
      by_cases h : m.mark k
      · cases i <;> simp [nextCandidate, h, Tour.after, Tour.go]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        cases i with
        | attach | score =>
          rw [Tour.after_of_not_mem (by simp)]
          rfl
        | motion i =>
          rw [nextCandidate, Tour.after_map (fun _ _ h => Candidate.motion.inj h),
            Tour.go_map, hnext]
          simp [h]

/-- The operation performed for a request of the composed tour. -/
inductive Leaf (κ ι : Type) where
  /-- Return immediately, leaving the shared state alone. -/
  | immediate (next : Option (Node κ))
  /-- Interpret a score operation at this motion start. -/
  | score (origin : κ) (query : ScoreWordTour.Request)
  /-- Advance the terminal motion. -/
  | motionStep (node : κ)
  /-- Check the indicated predecessor of the terminal motion. -/
  | motionPre (node : κ) (index : ι)

/-- Scores use the source's reader. Motion and handoff requests have their own branches. -/
@[expose] def route (mark : κ → Bool) : Request κ ι → Leaf κ ι
  | .step (.score a .done) => .immediate (some (.motion a))
  | .step (.score a k) => .score a (.step k)
  | .step (.motion k) => .motionStep k
  | .pre (.score a k) (.score i) => .score a (.pre k i)
  | .pre (.motion k) .attach => .immediate (if mark k then some (.score k .done) else none)
  | .pre (.motion k) (.motion i) => if mark k then .immediate none else .motionPre k i
  | _ => .immediate none

noncomputable section

/-- A score or motion tag, followed by the motion label and any assembly node. -/
enc_inductive encNode (κ : Type) (encK : κ ↪ List Bool) : Node κ where
  | score : encK, ScoreWordTour.encNode
  | motion : encK

/-- The edge tag followed by the candidate of its originating graph, if any. -/
enc_inductive encCandidate (ι : Type) (encI : ι ↪ List Bool) : Candidate ι where
  | score : ScoreWordTour.encCandidate
  | attach
  | motion : encI

/-- A no-op tag or the encoded node, with a candidate for a predecessor request. -/
enc_inductive encRequest (κ : Type) (ι : Type) (encK : κ ↪ List Bool) (encI : ι ↪ List Bool) :
    Request κ ι where
  | nop
  | step : (encNode κ encK)
  | pre : (encNode κ encK), (encCandidate ι encI)

/-- A routing tag followed by the immediate answer or the parameters of the leaf call. -/
enc_inductive encLeaf (κ : Type) (ι : Type) (encK : κ ↪ List Bool) (encI : ι ↪ List Bool) :
    Leaf κ ι where
  | immediate : (encOption (encNode κ encK))
  | score : encK, ScoreWordTour.encRequest
  | motionStep : encK
  | motionPre : encK, encI

/-- Optional result, tagged as a binary count or a composed node when present. -/
abbrev encAnswer (encK : κ ↪ List Bool) := encOption (encSum encNat (encNode κ encK))

/-- Frame the phase, counters, composed node and candidate control point. -/
abbrev encFrame (encK : κ ↪ List Bool) (encI : ι ↪ List Bool) :=
  Tour.encFrame (encNode κ encK) (encCandidate ι encI)

end

section RoutingSpace

open Turing.MultiTapeTM.ComputableInSpace

variable {encK : κ ↪ List Bool} {encI : ι ↪ List Bool}

private noncomputable abbrev encScorePayload (encK : κ ↪ List Bool) :=
  encPair encK ScoreWordTour.encNode

private noncomputable abbrev encPre (encK : κ ↪ List Bool) (encI : ι ↪ List Bool) :=
  encPair (encNode κ encK) (encCandidate ι encI)

private theorem budget_option_pair {X A B : Type} {encX : X ↪ List Bool}
    {encA : A ↪ List Bool} {encB : B ↪ List Bool} {S : X → ℕ}
    {a : X → Option A} {b : X → Option B}
    (ha : ComputableInSpace a encX (encOption encA) S)
    (hb : ComputableInSpace b encX (encOption encB) S) :
    ComputableInSpace (fun x => do
      let v ← a x
      let w ← b x
      pure (v, w)) encX (encOption (encPair encA encB)) S := by
  let eb := encOption encB
  let out := encOption (encPair encA encB)
  have hs := budget_optionSome (budget_prod (fst encA encB) (snd encA encB))
  have hm := optionElimSnd (budget_const (encB := out) none) hs
  have hn := budget_comp_linear hm (budget_prod (snd eb encA) (fst eb encA))
  refine (budget_comp_linear (optionElimSnd (budget_const (encB := out) none) hn)
    (budget_prod hb ha)).of_enc_eq ?_
  intro x
  cases a x <;> cases b x <;> rfl

private theorem mapScoreSub_inSpace :
    ComputableInSpace (Tour.mapSub (Candidate.score : _ → Candidate ι))
      (Tour.encSub ScoreWordTour.encCandidate) (Tour.encSub (encCandidate ι encI))
      fun x => (Tour.encSub ScoreWordTour.encCandidate x).length :=
  Tour.mapSub_inSpace ((encCandidate_score_inSpace ι encI (budget_id (.refl _))).weaken
    ⟨3, fun _ => by dsimp; omega⟩)

private theorem mapMotionSub_inSpace :
    ComputableInSpace (Tour.mapSub (Candidate.motion : ι → Candidate ι))
      (Tour.encSub encI) (Tour.encSub (encCandidate ι encI))
      fun x => (Tour.encSub encI x).length :=
  Tour.mapSub_inSpace ((encCandidate_motion_inSpace ι encI (budget_id (.refl _))).weaken
    ⟨3, fun _ => by dsimp; omega⟩)

section Candidates

variable {Par : Type} {encP : Par ↪ List Bool}
  {score : Par → ScoreWordTour.ControlParams} {mark : κ → Bool}

/-- The first index is computed in the selected component. Only that component's
local node is passed to the candidate selector. -/
private theorem firstCandidate_inSpace {first : Par → Bool → κ → Tour.Sub ι}
    (hscore : ComputableInSpace score encP ScoreWordTour.encControlParams
      fun x => (encP x).length)
    (hmark : ComputableInSpace mark encK encBool fun x => (encK x).length)
    (hfirst : ComputableInSpace (fun (p, b, k) => first p b k)
      (Tour.encFirstInput encP encK) (Tour.encSub encI)
      fun x => (Tour.encFirstInput encP encK x).length) :
    ComputableInSpace (fun (p, b, k) => firstCandidate mark (first p) (score p).finishCount b k)
      (Tour.encFirstInput encP (encNode κ encK)) (Tour.encSub (encCandidate ι encI))
      fun x => (Tour.encFirstInput encP (encNode κ encK) x).length := by
  let en := encNode κ encK
  let ei := encCandidate ι encI
  let es := ScoreWordTour.encNode
  let ep := encPair encP encBool
  let out := Tour.encSub ei
  have hp := fst encP (encPair encBool en)
  have hr := snd encP (encPair encBool en)
  have hctx := budget_prod hp hr.fst'
  have hn := hr.snd'
  have hs' := budget_comp_linear (encNode_score_field1?_inSpace κ encK) hn
  have hm' := budget_comp_linear (encNode_motion_field0?_inSpace κ encK) hn
  have hparse := fst ep es
  have hsin := budget_prod (budget_comp_linear hscore hparse.fst')
    (budget_prod hparse.snd' (snd ep es))
  have hs := budget_comp_linear ScoreWordTour.firstCandidate_inSpace hsin
  have hscoreBranch := budget_comp_linear (optionElimSnd
    (budget_const (encB := out) Tour.Sub.exit) (budget_comp_linear mapScoreSub_inSpace hs))
    (budget_prod hctx hs')
  have hc := fst ep encK
  have hk := snd ep encK
  have hmin := budget_prod hc.fst' (budget_prod hc.snd' hk)
  have hm := budget_comp_linear hfirst hmin
  have hatt : ComputableInSpace (fun _ : (Par × Bool) × κ => Tour.Sub.ask Candidate.attach)
      (encPair ep encK) out (fun x => (encPair ep encK x).length) := budget_const _
  have hmotionBranch := budget_comp_linear (optionElimSnd (budget_const Tour.Sub.exit)
    (budget_ite (budget_comp_linear hmark hk) hatt (budget_comp_linear mapMotionSub_inSpace hm)))
    (budget_prod hctx hm')
  refine (budget_ite (budget_comp_linear (encNode_score_matches_inSpace κ encK) hn)
    hscoreBranch hmotionBranch).of_enc_eq ?_
  rintro ⟨p, b, k⟩
  cases k <;> rfl

/-- Advancing an index keeps only the component's node and candidate. Mismatched tags
exit without invoking a component selector. -/
private theorem nextCandidate_inSpace {next : Par → Bool → κ → ι → Tour.Sub ι}
    (hscore : ComputableInSpace score encP ScoreWordTour.encControlParams
      fun x => (encP x).length)
    (hmark : ComputableInSpace mark encK encBool fun x => (encK x).length)
    (hnext : ComputableInSpace (fun (p, b, k, i) => next p b k i)
      (Tour.encNextInput encP encK encI) (Tour.encSub encI)
      fun x => (Tour.encNextInput encP encK encI x).length) :
    ComputableInSpace (fun (p, b, k, i) => nextCandidate mark (next p) (score p).finishCount b k i)
      (Tour.encNextInput encP (encNode κ encK) (encCandidate ι encI))
      (Tour.encSub (encCandidate ι encI))
      fun x => (Tour.encNextInput encP (encNode κ encK) (encCandidate ι encI) x).length := by
  let en := encNode κ encK
  let ei := encCandidate ι encI
  let es := encPair ScoreWordTour.encNode ScoreWordTour.encCandidate
  let em := encPair encK encI
  let ep := encPair encP encBool
  let er := encPair encBool (encPair en ei)
  let out := Tour.encSub ei
  have hp := fst encP er
  have hr := snd encP er
  have hctx := budget_prod hp hr.fst'
  have hn := hr.snd'.fst'
  have hi := hr.snd'.snd'
  have hs' := budget_option_pair
    (budget_comp_linear (encNode_score_field1?_inSpace κ encK) hn)
    (budget_comp_linear (encCandidate_score_field0?_inSpace ι encI) hi)
  have hm' := budget_option_pair
    (budget_comp_linear (encNode_motion_field0?_inSpace κ encK) hn)
    (budget_comp_linear (encCandidate_motion_field0?_inSpace ι encI) hi)
  have hparse := fst ep es
  have hsin := budget_prod (budget_comp_linear hscore hparse.fst')
    (budget_prod hparse.snd' (snd ep es))
  have hs := budget_comp_linear ScoreWordTour.nextCandidate_inSpace hsin
  have hscoreBranch := budget_comp_linear (optionElimSnd
    (budget_const (encB := out) Tour.Sub.exit) (budget_comp_linear mapScoreSub_inSpace hs))
    (budget_prod hctx hs')
  have hc := fst ep em
  have hk := snd ep em
  have hmin := budget_prod hc.fst' (budget_prod hc.snd' hk)
  have hm := budget_comp_linear hnext hmin
  have hmotionBranch := budget_comp_linear (optionElimSnd (budget_const Tour.Sub.exit)
    (budget_ite (budget_comp_linear hmark hk.fst') (budget_const Tour.Sub.exit)
      (budget_comp_linear mapMotionSub_inSpace hm))) (budget_prod hctx hm')
  refine (budget_ite (budget_comp_linear (encNode_score_matches_inSpace κ encK) hn)
    hscoreBranch hmotionBranch).of_enc_eq ?_
  rintro ⟨p, b, k, i⟩
  cases k <;> cases i <;> rfl

private theorem index_inSpace {motionIdx : κ → ι}
    (hscore : ComputableInSpace score encP ScoreWordTour.encControlParams
      fun x => (encP x).length)
    (hmotion : ComputableInSpace motionIdx encK encI fun x => (encK x).length) :
    let en := encNode κ encK
    ComputableInSpace
      (fun (p, k) => index
        (fun _ => (ScoreWordTour.control (score p).place (score p).finishCount).idx) motionIdx k)
      (encPair encP en) (encCandidate ι encI) fun x => (encPair encP en x).length := by
  let en := encNode κ encK
  let out := encCandidate ι encI
  let es := ScoreWordTour.encNode
  have hp := fst encP en
  have hn := snd encP en
  have hs := budget_comp_linear (encNode_score_field1?_inSpace κ encK) hn
  have hm := budget_comp_linear (encNode_motion_field0?_inSpace κ encK) hn
  have hpa := fst encP es
  have hk := snd encP es
  have hi := budget_comp_linear ScoreWordTour.index_inSpace
    (budget_prod (budget_comp_linear hscore hpa) hk)
  have hc : ComputableInSpace
      (fun (p, k) => Candidate.score ((ScoreWordTour.control (score p).place
        (score p).finishCount).idx k))
      (encPair encP es) out (fun x => (encPair encP es x).length) :=
    (encCandidate_score_inSpace ι encI hi).weaken ⟨3, fun _ => by dsimp; omega⟩
  have hdone := budget_comp_linear ScoreWordTour.encNode_done_matches_inSpace hk
  have hsc := budget_comp_linear (optionElimSnd
    (budget_const (encB := out) Candidate.attach)
    (budget_ite hdone (budget_const Candidate.attach) hc)) (budget_prod hp hs)
  have hmo := budget_comp_linear (optionElim Candidate.attach
    ((encCandidate_motion_inSpace ι encI hmotion).weaken ⟨3, fun _ => by dsimp; omega⟩)) hm
  have h := budget_ite (budget_comp_linear (encNode_score_matches_inSpace κ encK) hn) hsc hmo
  refine h.of_enc_eq ?_
  rintro ⟨p, k⟩
  cases k with
  | score a k => cases k <;> rfl
  | motion k => rfl

/-- The composed traversal's indexed control takes space linear in the encoded scratch
parameters, frame and optional reply. Edge requests are returned to the caller. -/
theorem act_inSpace (motion : Tour.Control κ ι φ β)
    {first : Par → Bool → κ → Tour.Sub ι} {next : Par → Bool → κ → ι → Tour.Sub ι}
    (hscore : ComputableInSpace score encP ScoreWordTour.encControlParams
      fun x => (encP x).length)
    (hmark : ComputableInSpace motion.mark encK encBool fun x => (encK x).length)
    (hfinal : ComputableInSpace motion.final encK encBool fun x => (encK x).length)
    (hidx : ComputableInSpace motion.idx encK encI fun x => (encK x).length)
    (hfirst : ComputableInSpace (fun (p, b, k) => first p b k)
      (Tour.encFirstInput encP encK) (Tour.encSub encI)
      fun x => (Tour.encFirstInput encP encK x).length)
    (hnext : ComputableInSpace (fun (p, b, k, i) => next p b k i)
      (Tour.encNextInput encP encK encI) (Tour.encSub encI)
      fun x => (Tour.encNextInput encP encK encI x).length) :
    let ef := encFrame encK encI
    let eq := encRequest κ ι encK encI
    let eb := encAnswer encK
    ComputableInSpace (fun (p, f, o) => act motion (score p) (first p) (next p) f o)
      (Tour.encViewInput encP ef eb) (Tour.encViewOutput ef eq eb)
      fun x => (Tour.encViewInput encP ef eb x).length := by
  let en := encNode κ encK
  let ei := encCandidate ι encI
  let eb := encAnswer encK
  let er := encOption eb
  let seed := control motion (fun _ => ScoreWordTour.control 0 0)
  have hm := budget_comp_linear (optionElim false ScoreWordTour.marked_inSpace)
    (encNode_score_field1?_inSpace κ encK)
  have hm := hm.of_enc_eq (g := seed.mark) fun k => by cases k <;> rfl
  have hf := budget_comp_linear (optionElim false hfinal) (encNode_motion_field0?_inSpace κ encK)
  have hf := hf.of_enc_eq (g := seed.final) fun k => by cases k <;> rfl
  have hk := ScoreWordTour.encControlParams_bound_budget hscore
  have hfi := firstCandidate_inSpace hscore hmark hfirst
  have hne := nextCandidate_inSpace hscore hmark hnext
  have hix := index_inSpace hscore hidx
  have hreq : ComputableInSpace (fun (k, i) => Request.pre k i) (encPair en ei)
      (encRequest κ ι encK encI) (fun x => (encPair en ei x).length) :=
    (encRequest_pre_inSpace κ ι encK encI (fst en ei) (snd en ei)).weaken
      ⟨6, fun _ => by dsimp [en, ei]; omega⟩
  have hstep : ComputableInSpace Request.step en (encRequest κ ι encK encI)
      (fun x => (en x).length) :=
    (encRequest_step_inSpace κ ι encK encI (budget_id (.refl _))).weaken
      ⟨3, fun _ => by dsimp [en]; omega⟩
  have hret := Tour.answerNode_inSpace en
  have hgot := budget_comp_linear hret (snd en (encPair ei er)).snd'
  have hup := budget_comp_linear hret (snd en er)
  have h := Tour.actWithCandidates_inSpace seed (fun p => (score p).bound)
    (fun p => firstCandidate motion.mark (first p) (score p).finishCount)
    (fun p => nextCandidate motion.mark (next p) (score p).finishCount)
    (fun p => index (fun _ => (ScoreWordTour.control (score p).place (score p).finishCount).idx)
      motion.idx)
    hk hfi hne hm hf (budget_id (enc := eb) (.refl _)) hix hreq hgot hstep hup
  refine h.of_enc_eq ?_
  rintro ⟨p, ⟨ph, ctr, tok, k, sub⟩, o⟩
  cases sub with
  | enter =>
    cases k with
    | score a k =>
      simp only [act, seed, control, Tour.Control.actWithCandidates, ScoreWordTour.control_mark_eq]
      rfl
    | motion k => rfl
  | ask | got => rfl
  | up | exit => cases ph <;> rfl

/-- Realize the list-based traversal by the indexed machine. Invocation geometry may change
the candidate list, while all invocations share the local mark, final and reverse-index tests. -/
theorem view_inSpace (motion : Par → Tour S κ ι φ β)
    (read : Par → κ → S → ℕ → Dig) (place cap : Par → ℕ) (seed : Tour.Control κ ι φ β)
    {first : Par → Bool → κ → Tour.Sub ι} {next : Par → Bool → κ → ι → Tour.Sub ι}
    [DecidableEq ι]
    (hscore : ComputableInSpace (fun p => ScoreWordTour.ControlParams.ofPlace (place p) (cap p))
      encP ScoreWordTour.encControlParams fun x => (encP x).length)
    (hmark : ComputableInSpace seed.mark encK encBool fun x => (encK x).length)
    (hfinal : ComputableInSpace seed.final encK encBool fun x => (encK x).length)
    (hidx : ComputableInSpace seed.idx encK encI fun x => (encK x).length)
    (hm : ∀ p, seed.mark = (motion p).mark) (hf : ∀ p, seed.final = (motion p).final)
    (hi : ∀ p, seed.idx = (motion p).idx)
    (hfirst : ComputableInSpace (fun (p, b, k) => first p b k)
      (Tour.encFirstInput encP encK) (Tour.encSub encI)
      fun x => (Tour.encFirstInput encP encK x).length)
    (hnext : ComputableInSpace (fun (p, b, k, i) => next p b k i)
      (Tour.encNextInput encP encK encI) (Tour.encSub encI)
      fun x => (Tour.encNextInput encP encK encI x).length)
    (hfirst_eq : ∀ p b k, first p b k = Tour.go ((motion p).order b k))
    (hnext_eq : ∀ p b k i, next p b k i = Tour.go (Tour.after i ((motion p).order b k))) :
    let ef := encFrame encK encI
    let eq := encRequest κ ι encK encI
    let eb := encAnswer encK
    ComputableInSpace (fun (p, f, o) => (tour (motion p) (place p) (read p)).act (cap p) f o)
      (Tour.encViewInput encP ef eb) (Tour.encViewOutput ef eq eb)
      fun x => (Tour.encViewInput encP ef eb x).length := by
  refine (act_inSpace seed hscore hmark hfinal hidx hfirst hnext).of_enc_eq ?_
  rintro ⟨p, f, o⟩
  have he := act_congr seed (motion p).toControl
    (.ofPlace (place p) (cap p)) (first p) (next p) (hm p) (hf p) (hi p) f o
  have ha := act_eq (motion p) (place p) (read p) (cap p) (first p) (next p)
    (hfirst_eq p) (hnext_eq p) f o
  exact congrArg _ (he.trans ha).symm

end Candidates

private theorem scoreStep_inSpace (mark : κ → Bool) :
    ComputableInSpace (fun (a, k) => route mark (.step (.score a k)))
      (encScorePayload encK) (encLeaf κ ι encK encI) fun x => (encScorePayload encK x).length := by
  have ha := fst encK ScoreWordTour.encNode
  have hk := snd encK ScoreWordTour.encNode
  have hd := budget_comp_linear ScoreWordTour.encNode_done_matches_inSpace hk
  let ep := encScorePayload encK
  let el := encLeaf κ ι encK encI
  have hn : ComputableInSpace (fun x => Leaf.immediate (some (.motion x.1))) ep el
      (fun x => (ep x).length) :=
    (encLeaf_immediate_inSpace κ ι encK encI (budget_optionSome
      (encNode_motion_inSpace κ encK ha))).weaken ⟨6, fun _ => by dsimp [ep]; omega⟩
  have hs : ComputableInSpace (fun x => Leaf.score x.1 (.step x.2)) ep el
      (fun x => (ep x).length) :=
    (encLeaf_score_inSpace κ ι encK encI ha (ScoreWordTour.encRequest_step_inSpace hk)).weaken
      ⟨6, fun _ => by dsimp [ep]; omega⟩
  refine (budget_ite hd hn hs).of_enc_eq ?_
  rintro ⟨a, k⟩
  cases k <;> rfl

private theorem routeStep_inSpace (mark : κ → Bool) :
    ComputableInSpace (fun k => route mark (.step k)) (encNode κ encK) (encLeaf κ ι encK encI)
      fun k => (encNode κ encK k).length := by
  have hp := budget_option_pair (encNode_score_field0?_inSpace κ encK)
    (encNode_score_field1?_inSpace κ encK)
  have hs := budget_comp_linear (optionElim (Leaf.immediate none)
    (scoreStep_inSpace (encI := encI) mark)) hp
  have hm' : ComputableInSpace (Leaf.motionStep : κ → Leaf κ ι) encK
      (encLeaf κ ι encK encI) (fun k => (encK k).length) :=
    (encLeaf_motionStep_inSpace κ ι encK encI (budget_id (enc := encK) (.refl _))).weaken
      ⟨3, fun _ => by dsimp; omega⟩
  have hm := budget_comp_linear (optionElim (Leaf.immediate none) hm')
    (encNode_motion_field0?_inSpace κ encK)
  exact (budget_ite (encNode_score_matches_inSpace κ encK) hs hm).of_enc_eq fun k => by
    cases k <;> rfl

private theorem scorePre_inSpace (mark : κ → Bool) :
    ComputableInSpace (fun ((a, k), c) => route mark (.pre (.score a k) c))
      (encPair (encScorePayload encK) (encCandidate ι encI)) (encLeaf κ ι encK encI)
      fun x => (encPair (encScorePayload encK) (encCandidate ι encI) x).length := by
  let ep := encScorePayload encK
  let ei := ScoreWordTour.encCandidate
  have hp := fst ep ei
  have hi := snd ep ei
  have hr := ScoreWordTour.encRequest_pre_inSpace hp.snd' hi
  have h : ComputableInSpace (fun ((a, k), c) => Leaf.score a (.pre k c))
      (encPair ep ei) (encLeaf κ ι encK encI) (fun x => (encPair ep ei x).length) :=
    (encLeaf_score_inSpace κ ι encK encI hp.fst' hr).weaken ⟨5, fun _ => by dsimp; omega⟩
  have hc := budget_comp_linear (encCandidate_score_field0?_inSpace ι encI)
    (snd ep (encCandidate ι encI))
  exact (budget_comp_linear (optionElimSnd (budget_const (Leaf.immediate none)) h)
    (budget_prod (fst ep (encCandidate ι encI)) hc)).of_enc_eq fun ((a, k), c) => by
      cases c <;> rfl

private theorem motionPre_inSpace {mark : κ → Bool}
    (hm : ComputableInSpace mark encK encBool fun x => (encK x).length) :
    ComputableInSpace (fun (k, c) => route mark (.pre (.motion k) c))
      (encPair encK (encCandidate ι encI)) (encLeaf κ ι encK encI)
      fun x => (encPair encK (encCandidate ι encI) x).length := by
  let ec := encCandidate ι encI
  have hk := fst encK ec
  have hc := snd encK ec
  have ha := budget_comp_linear (encCandidate_attach_matches_inSpace ι encI) hc
  have ht := encNode_score_inSpace κ encK hk
    (budget_const (Bs := fun _ => 0) ScoreWordTour.Node.done)
  have hb : ComputableInSpace (fun x => Leaf.immediate (some (.score x.1 .done)))
      (encPair encK ec) (encLeaf κ ι encK encI) (fun x => (encPair encK ec x).length) :=
    (encLeaf_immediate_inSpace κ ι encK encI (budget_optionSome ht)).weaken
      ⟨5, fun _ => by dsimp; omega⟩
  let en := encPair encK encI
  have hstep : ComputableInSpace (fun (k, i) => Leaf.motionPre k i) en (encLeaf κ ι encK encI)
      (fun x => (en x).length) :=
    (encLeaf_motionPre_inSpace κ ι encK encI (fst encK encI) (snd encK encI)).weaken
      ⟨4, fun _ => by dsimp [en]; omega⟩
  have hi := budget_comp_linear (encCandidate_motion_field0?_inSpace ι encI) hc
  have hm' := budget_comp_linear (optionElimSnd (budget_const (Leaf.immediate none)) hstep)
    (budget_prod hk hi)
  have h := budget_ite (budget_comp_linear hm hk)
    (budget_ite ha hb (budget_const (Leaf.immediate none))) hm'
  refine h.of_enc_eq ?_
  rintro ⟨k, c⟩
  cases hm : mark k <;> cases c <;>
    simp [route, hm, encCandidate_attach_matches, encCandidate_motion_field0?]

private theorem routePre_inSpace {mark : κ → Bool}
    (hm : ComputableInSpace mark encK encBool fun x => (encK x).length) :
    ComputableInSpace (fun (k, c) => route mark (.pre k c)) (encPre encK encI)
      (encLeaf κ ι encK encI) fun x => (encPre encK encI x).length := by
  let ek := encNode κ encK
  let ei := encCandidate ι encI
  have hk := fst ek ei
  have hc := snd ek ei
  have hp := budget_comp_linear (budget_option_pair (encNode_score_field0?_inSpace κ encK)
    (encNode_score_field1?_inSpace κ encK)) hk
  have hx := budget_comp_linear (encNode_motion_field0?_inSpace κ encK) hk
  have hs := budget_comp_linear (optionElimSnd (budget_const (Leaf.immediate none))
    (budget_comp_linear (scorePre_inSpace mark)
      (budget_prod (snd ei (encScorePayload encK)) (fst ei (encScorePayload encK)))))
    (budget_prod hc hp)
  have hm' := budget_comp_linear (optionElimSnd (budget_const (Leaf.immediate none))
    (budget_comp_linear (motionPre_inSpace hm) (budget_prod (snd ei encK) (fst ei encK))))
    (budget_prod hc hx)
  have htest := budget_comp_linear (encNode_score_matches_inSpace κ encK) hk
  exact (budget_ite htest hs hm').of_enc_eq fun (k, c) => by cases k <;> rfl

/-- Dispatch to a local answer, score leaf, or motion leaf in space linear in the encoded
request. The terminal program supplies a linear-space test for its marked nodes. -/
theorem route_inSpace {mark : κ → Bool}
    (hm : ComputableInSpace mark encK encBool fun x => (encK x).length) :
    ComputableInSpace (route (ι := ι) mark) (encRequest κ ι encK encI) (encLeaf κ ι encK encI)
      fun q => (encRequest κ ι encK encI q).length := by
  have hs := budget_comp_linear (optionElim (Leaf.immediate none)
    (routeStep_inSpace (encI := encI) mark)) (encRequest_step_field0?_inSpace κ ι encK encI)
  have hf := budget_option_pair (encRequest_pre_field0?_inSpace κ ι encK encI)
    (encRequest_pre_field1?_inSpace κ ι encK encI)
  have hp := budget_comp_linear (optionElim (Leaf.immediate none) (routePre_inSpace hm)) hf
  exact (budget_ite (encRequest_step_matches_inSpace κ ι encK encI) hs hp).of_enc_eq
    fun q => by cases q <;> rfl

end RoutingSpace

/-- Decode the originating motion port and relative offset of a score read in either
direction. A motion request never selects a digit, independently of its mark test. -/
def digitOffset (t : ℕ) (q : Request κ ι) (word : ℕ) : Option (κ × ℕ) :=
  match route (fun _ => false) q with
  | .score a r => (ScoreWordTour.digitOffset t r word).map (a, ·)
  | _ => none

/-- A forward suffix step reads a digit only while the live word is clear and the
suffix has room for another digit. The final suffix takes the clipping step. -/
theorem digitOffset_step_suffix (t : ℕ) (a : κ) (i w word : ℕ) :
    digitOffset (ι := ι) t (.step (.score a (.suffix i w))) word =
      if word = 0 ∧ i < t + 5 ∧ w < ScoreWordTour.sumCount i then some (a, i) else none := by
  cases word with
  | zero =>
    by_cases h : i < t + 5 ∧ w < ScoreWordTour.sumCount i <;>
      simp [digitOffset, route, ScoreWordTour.digitOffset, ScoreWordTour.offsetAtInput,
        ScoreWordTour.checkOffset, h]
  | succ word => rfl

open Turing.MultiTapeTM.ComputableInSpace in
/-- Route a restoring digit call using space linear in the encoded precision, request and word.
The result keeps the originating motion label with the relative digit index. -/
theorem digitOffset_inSpace {encK : κ ↪ List Bool} {encI : ι ↪ List Bool} :
    let encIn := encPair encNat (encPair (encRequest κ ι encK encI) encNat)
    ComputableInSpace (fun (t, q, w) => digitOffset t q w)
      encIn (encOption (encPair encK encNat)) fun x => (encIn x).length := by
  let en := encPair encNat encNat
  let eq := encRequest κ ι encK encI
  let el := encLeaf κ ι encK encI
  let es := encPair encK ScoreWordTour.encRequest
  let eo := encOption (encPair encK encNat)
  have hp := fst encNat (encPair eq encNat)
  have hq := snd encNat (encPair eq encNat)
  have hleaf := budget_comp_linear (route_inSpace (budget_const false)) hq.fst'
  have hscore := budget_option_pair
    (budget_comp_linear (encLeaf_score_field0?_inSpace κ ι encK encI) hleaf)
    (budget_comp_linear (encLeaf_score_field1?_inSpace κ ι encK encI) hleaf)
  have hn := fst en es
  have hs := snd en es
  have ho := budget_comp_linear ScoreWordTour.digitOffset_inSpace
    (budget_prod hn.fst' (budget_prod hs.snd' hn.snd'))
  have hask := budget_option_pair (budget_optionSome hs.fst') ho
  have h := budget_comp_linear (optionElimSnd (budget_const (encB := eo) none) hask)
    (budget_prod (budget_prod hp hq.snd') hscore)
  refine h.of_enc_eq ?_
  rintro ⟨t, q, w⟩
  dsimp only [digitOffset, Prod.fst, Prod.snd]
  cases route (fun _ => false) q with
  | immediate | motionStep | motionPre => rfl
  | score a r =>
    change eo ((ScoreWordTour.digitOffset t r w).map (a, ·)) =
      eo (do
        let i ← ScoreWordTour.digitOffset t r w
        pure (a, i))
    cases ScoreWordTour.digitOffset t r w <;> rfl

/-- A composed leaf invokes a digit only after the shared rounded word has been cleared. -/
theorem digitOffset_zero {t word i : ℕ} {a : κ} {q : Request κ ι}
    (h : digitOffset t q word = some (a, i)) : word = 0 := by
  unfold digitOffset at h
  split at h
  · obtain ⟨j, hj, he⟩ := Option.map_eq_some_iff.mp h
    exact (ScoreWordTour.digitOffset_spec hj).1
  · cases h

private theorem route_eq_score {mark : κ → Bool} {q : Request κ ι} {a : κ}
    {r : ScoreWordTour.Request} (h : route mark q = .score a r) :
    ∃ k, q = .step (.score a k) ∧ r = .step k ∨
      ∃ c, q = .pre (.score a k) (.score c) ∧ r = .pre k c := by
  cases q with
  | nop => cases h
  | step k =>
    cases k with
    | score b l =>
      cases l <;> cases h <;> exact ⟨_, .inl ⟨rfl, rfl⟩⟩
    | motion k => cases h
  | pre k c =>
    cases k with
    | score b l =>
      cases c <;> cases h
      exact ⟨_, .inr ⟨_, rfl, rfl⟩⟩
    | motion k =>
      cases c <;> by_cases hm : mark k <;> simp [route, hm] at h

private theorem length_encNode_score (encK : κ ↪ List Bool) (a : κ) (k : ScoreWordTour.Node) :
    (encNode κ encK (.score a k)).length =
      5 + 4 * (encK a).length + 2 * (ScoreWordTour.encNode k).length := by
  simp only [encNode_apply, encNode_tokens, encNodeTokenEncoding, length_encList, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, encSum_inl, List.length_cons, length_encPair]
  omega

private theorem length_encCandidate_score (encI : ι ↪ List Bool) (c : ScoreWordTour.Candidate) :
    (encCandidate ι encI (.score c)).length = 3 + 2 * (ScoreWordTour.encCandidate c).length := by
  simp only [encCandidate_apply, encCandidate_tokens, encCandidateTokenEncoding, length_encList,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, encSum_inl, List.length_cons]
  omega

private theorem legalNode_length_le (encK : κ ↪ List Bool) {P : κ → Prop}
    {k : Node κ} (hk : Legal m t P k)
    (B : ℕ) (hn : ∀ a, P a → (encK a).length ≤ B) :
    (encNode κ encK k).length ≤ 5 + 4 * B + 2 * (20 * (t + 6) + Nat.card Dig) := by
  cases k with
  | score a k =>
    rw [length_encNode_score]
    have h := (ScoreWordTour.register_lengths t (fun (_ : Unit) _ => toDig 0) hk.2.2).1
    have ha := hn a hk.1
    omega
  | motion a =>
    have h := hn a hk
    simp only [encNode_apply, encNode_tokens, encNodeTokenEncoding, length_encList,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, encSum_inr, List.length_cons]
    omega

private theorem legalCandidate_length_le (encI : ι ↪ List Bool) {P : κ → Prop}
    {k : Node κ} {j : Candidate ι} (hk : Legal m t P k) (hj : j ∈ (tour m t read).cands k)
    (I : ℕ) (hi : ∀ a, P a → ∀ i ∈ m.cands a, (encI i).length ≤ I) :
    (encCandidate ι encI j).length ≤ 5 + 2 * I + 2 * (t + 11 + Nat.card Dig) := by
  cases k with
  | score a k =>
    change j ∈ ((ScoreWordTour.tour t (read a)).cands k).map Candidate.score at hj
    obtain ⟨i, hm, rfl⟩ := List.mem_map.mp hj
    rw [length_encCandidate_score]
    have h := (ScoreWordTour.register_lengths t (read a) hk.2.2).2 i hm
    omega
  | motion k =>
    change j ∈ (if m.mark k then [Candidate.attach] else (m.cands k).map Candidate.motion) at hj
    split at hj
    · obtain rfl := List.mem_singleton.mp hj
      change 5 ≤ _
      omega
    · obtain ⟨i, hm, rfl⟩ := List.mem_map.mp hj
      have h := hi k hk i hm
      simp only [encCandidate_apply, encCandidate_tokens, encCandidateTokenEncoding,
        length_encList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, encSum_inr,
        List.length_cons]
      omega

/-- Bound a legal scored frame from the motion node and candidate bounds and the score
precision. The rounded bucket word lives in shared state. -/
theorem frame_length_le (encK : κ ↪ List Bool) (encI : ι ↪ List Bool)
    {P : κ → Prop} {K : ℕ} {f : Tour.Frame (Node κ) (Candidate ι)}
    (hf : (tour m t read).toControl.Legal (Legal m t P) K f)
    (B I : ℕ) (hn : ∀ k, P k → (encK k).length ≤ B)
    (hi : ∀ k, P k → ∀ i ∈ m.cands k, (encI i).length ≤ I) :
    (encFrame encK encI f).length ≤ 22 + 4 * (encNat (K + 1)).length +
      2 * (5 + 4 * B + 2 * (20 * (t + 6) + Nat.card Dig)) +
      (5 + 2 * I + 2 * (t + 11 + Nat.card Dig)) := by
  refine hf.length_encFrame_le (encNode κ encK) (encCandidate ι encI) _ _ ?_ ?_
  · exact legalNode_length_le m t encK hf.node B hn
  · exact fun j hj => legalCandidate_length_le m t read encI hf.node hj I hi

private theorem length_encRequest_step (encK : κ ↪ List Bool) (encI : ι ↪ List Bool)
    (k : Node κ) :
    (encRequest κ ι encK encI (.step k)).length =
      5 + 2 * (encNode κ encK k).length := by
  simp only [encRequest_apply, encRequest_tokens, encRequestTokenEncoding, length_encList,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, encSum_inr, encSum_inl,
    List.length_cons]
  omega

private theorem length_encRequest_pre (encK : κ ↪ List Bool) (encI : ι ↪ List Bool)
    (k : Node κ) (c : Candidate ι) :
    (encRequest κ ι encK encI (.pre k c)).length =
      7 + 4 * (encNode κ encK k).length + 2 * (encCandidate ι encI c).length := by
  simp only [encRequest_apply, encRequest_tokens, encRequestTokenEncoding, length_encList,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, encSum_inr, List.length_cons,
    length_encPair]
  omega

/-- The scored controller's saved frame and child request fit the motion registers and
score precision. This is the local encoded charge including one stack delimiter. -/
theorem saved_input_length_le (encK : κ ↪ List Bool) (encI : ι ↪ List Bool)
    {P : κ → Prop} {cap : ℕ} {f : Tour.Frame (Node κ) (Candidate ι)} {q : Request κ ι}
    (hs : (tour m t read).toControl.Saves (Legal m t P) cap f q)
    (B I : ℕ) (hn : ∀ a, P a → (encK a).length ≤ B)
    (hi : ∀ a, P a → ∀ i ∈ m.cands a, (encI i).length ≤ I) :
    let node := 5 + 4 * B + 2 * (20 * (t + 6) + Nat.card Dig)
    let candidate := 5 + 2 * I + 2 * (t + 11 + Nat.card Dig)
    (encFrame encK encI f).length + (encRequest κ ι encK encI q).length + 1 ≤
      30 + 4 * (encNat (cap + 1)).length + 6 * node + 3 * candidate := by
  intro node candidate
  have hf := frame_length_le m t read encK encI hs.1 B I hn hi
  have hk := legalNode_length_le m t encK hs.1.node B hn
  have hq : (encRequest κ ι encK encI q).length ≤ 7 + 4 * node + 2 * candidate := by
    rcases hs.2 with he | ⟨i, hgot, he⟩ | ⟨_, he⟩
    · subst q
      change 3 ≤ _
      omega
    · subst q
      change (encRequest κ ι encK encI (.pre f.node i)).length ≤ _
      rw [length_encRequest_pre]
      have h := legalCandidate_length_le m t read encI hs.1.node (hs.1.sub i (.inr hgot)) I hi
      dsimp only [node, candidate]
      omega
    · subst q
      change (encRequest κ ι encK encI (.step f.node)).length ≤ _
      rw [length_encRequest_step]
      dsimp only [node]
      omega
  dsimp only [node, candidate] at hq ⊢
  omega

/-- At a digit call the composed tour saves only the relative score suffix, its bounded
candidate, the originating motion label, and the tour counters. The origin is legal, the
offset lies within the requested precision and the rounded word is clear. -/
theorem digitOffset_saves {P : κ → Prop} {K word i : ℕ} {a : κ}
    {f : Tour.Frame (Node κ) (Candidate ι)} {q : Request κ ι}
    (encK : κ ↪ List Bool) (encI : ι ↪ List Bool)
    (hs : (tour m t read).toControl.Saves (Legal m t P) K f q)
    (hd : digitOffset t q word = some (a, i)) :
    word = 0 ∧ P a ∧ i ≤ t + 4 ∧
      (encFrame encK encI f).length +
        (encRequest κ ι encK encI q).length + 1 ≤
        330 * (i + 1) + 24 * (encK a).length + 18 * Nat.card Dig +
          4 * (encNat (K + 1)).length := by
  have hw := digitOffset_zero hd
  unfold digitOffset at hd
  split at hd
  next b r hr =>
    obtain ⟨j, hj, he⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨k, hform⟩ := route_eq_score hr
    have hlocal : r = .step k ∨ ∃ c, r = .pre k c := by
      rcases hform with h | ⟨c, _, h⟩
      · exact .inl h.2
      · exact .inr ⟨c, h⟩
    have hq := hs.2
    change q = .nop ∨ (∃ c, f.sub = .got c ∧ q = .pre f.node c) ∨
      (f.sub = .up ∧ q = .step f.node) at hq
    have hnode : f.node = .score b k := by
      rcases hform with ⟨hq', _⟩ | ⟨c, hq', _⟩
      · rcases hq with h | ⟨_, _, h⟩ | ⟨_, h⟩
        · cases h.symm.trans hq'
        · cases h.symm.trans hq'
        · exact Request.step.inj (h.symm.trans hq')
      · rcases hq with h | ⟨_, _, h⟩ | ⟨_, h⟩
        · cases h.symm.trans hq'
        · exact (Request.pre.inj (h.symm.trans hq')).1
        · cases h.symm.trans hq'
    obtain ⟨hn, hc⟩ := ScoreWordTour.digitOffset_sizes (read := read b) hlocal hj
    let B := 5 + 4 * (encK b).length + 2 * (20 * (j + 1) + Nat.card Dig)
    let I := 3 + 2 * (2 + Nat.card Dig)
    have hlen : (encNode κ encK f.node).length ≤ B := by
      rw [hnode, length_encNode_score]
      dsimp only [B]
      omega
    have hcan (c) (hm : c ∈ (tour m t read).cands f.node) :
        (encCandidate ι encI c).length ≤ I := by
      rw [hnode] at hm
      obtain ⟨d, hl, rfl⟩ := List.mem_map.mp hm
      rw [length_encCandidate_score]
      have := hc d hl
      dsimp only [I]
      omega
    have hframe := hs.1.length_encFrame_le (encNode κ encK) (encCandidate ι encI) B I hlen hcan
    have hreq : (encRequest κ ι encK encI q).length ≤ 7 + 4 * B + 2 * I := by
      rcases hq with h | ⟨c, hg, h⟩ | ⟨_, h⟩
      · simp [h, route] at hr
      · rw [h, length_encRequest_pre]
        have := hcan c (hs.1.sub c (.inr hg))
        omega
      · rw [h, length_encRequest_step]
        omega
    have legal := hs.1.node
    rw [hnode] at legal
    have offset := (ScoreWordTour.digitOffset_spec hj).2.1
    refine ⟨hw, legal.1, by omega, ?_⟩
    dsimp only [B, I] at hframe hreq
    dsimp only [encFrame]
    omega
  next => cases hd

private def nodeReply {ν : Type} (tag : ν → Node κ) (o : Option ν) (s : ℕ × S) :
    Answer κ × (ℕ × S) := (o.map (fun k => .inr (tag k)), s)

/-- Interpret one leaf by routing it to the score interpreter or the terminal oracle.
A terminal move keeps the rounded word in the shared register. -/
def reply (motionReply : φ → S → β × S) (q : Request κ ι) (s : ℕ × S) :
    Answer κ × (ℕ × S) :=
  match route m.mark q with
  | .immediate next => nodeReply id next s
  | .score a r =>
    let ans := ScoreWordTour.reply t (read a) r s
    nodeReply (.score a) (Tour.answerNode (some ans.1)) ans.2
  | .motionStep k =>
    let ans := motionReply (m.askUp k) s.2
    nodeReply .motion (m.gotUp k (some ans.1)) (s.1, ans.2)
  | .motionPre k i =>
    let ans := motionReply (m.ask k i) s.2
    nodeReply .motion (m.got k i (some ans.1)) (s.1, ans.2)

/-- Moving to a larger state preserves the scored reply when the motion control and the
motion oracle agree along the state map. Score assembly reads the mapped cursor. -/
theorem reply_mapState {U : Type} (motion : Tour U κ ι φ β) (f : S → U)
    (place : ℕ) (read' : κ → U → ℕ → Dig)
    (move : φ → S → β × S) (move' : φ → U → β × U)
    (hcontrol : motion.toControl = m.toControl)
    (hmove : ∀ q s, move' q (f s) = (move q s).map id f)
    (q : Request κ ι) (word : ℕ) (s : S) :
    reply motion place read' move' q (word, f s) =
      (reply m place (fun k => read' k ∘ f) move q (word, s)).map id
        (fun (word, s) => (word, f s)) := by
  unfold reply
  rw [show motion.mark = m.mark from congrArg Tour.Control.mark hcontrol]
  cases route m.mark q with
  | immediate v => rfl
  | score a r =>
    dsimp only
    rw [ScoreWordTour.reply_mapState]
    rcases ScoreWordTour.reply place (read' a ∘ f) r (word, s) with ⟨_, _, _⟩
    rfl
  | motionStep k =>
    dsimp only
    rw [show motion.askUp = m.askUp from congrArg Tour.Control.askUp hcontrol,
      show motion.gotUp = m.gotUp from congrArg Tour.Control.gotUp hcontrol, hmove]
    rcases move (m.askUp k) s with ⟨_, _⟩
    rfl
  | motionPre k i =>
    dsimp only
    rw [show motion.ask = m.ask from congrArg Tour.Control.ask hcontrol,
      show motion.got = m.got from congrArg Tour.Control.got hcontrol, hmove]
    rcases move (m.ask k i) s with ⟨_, _⟩
    rfl

/-- Every scored reply preserves the input word bound. Terminal motion leaves the
word alone, and score assembly may replace it only within the clip at this precision. -/
theorem reply_word_le (motionReply : φ → S → β × S) (q : Request κ ι) (s : ℕ × S)
    {limit : ℕ} (hword : s.1 ≤ limit) (hclip : 2 ^ t ≤ limit) :
    let (_, word, _) := reply m t read motionReply q s
    word ≤ limit := by
  change (reply m t read motionReply q s).2.1 ≤ limit
  unfold reply
  cases route m.mark q with
  | immediate v => exact hword
  | score a r => exact ScoreWordTour.reply_word_le t (read a) r s hword hclip
  | motionStep k => exact hword
  | motionPre k i => exact hword

/-- The forward motion reply changes the cursor according to the terminal oracle and keeps the
rounded word. -/
theorem reply_motion_step (motionReply : φ → S → β × S) (word : ℕ) (s : S) (k : κ) :
    let a := motionReply (m.askUp k) s
    reply m t read motionReply (.step (.motion k)) (word, s) =
      ((m.gotUp k (some a.1)).map (fun n => .inr (.motion n)), (word, a.2)) := by
  simp [reply, route, nodeReply]

/-- At an internal motion node, the predecessor reply also keeps the rounded word. -/
theorem reply_motion_pre (motionReply : φ → S → β × S) (word : ℕ) (s : S) (k : κ) (i : ι)
    (hk : m.mark k = false) :
    let a := motionReply (m.ask k i) s
    reply m t read motionReply (.pre (.motion k) (.motion i)) (word, s) =
      ((m.got k i (some a.1)).map (fun n => .inr (.motion n)), (word, a.2)) := by
  simp [reply, route, nodeReply, hk]

/-- A forward digit read records the digit in the pending node and keeps both
registers. The separate clipping step is outside this premise. -/
theorem reply_forward_read (motionReply : φ → S → β × S)
    (a : κ) (i w : ℕ) (s : ℕ × S)
    (h : digitOffset (ι := ι) t (.step (.score a (.suffix i w))) s.1 = some (a, i)) :
    reply m t read motionReply (.step (.score a (.suffix i w))) s =
      (some (.inr (.score a (.pending i w (read a s.2 (t + 4 - i))))), s) := by
  rw [digitOffset_step_suffix] at h
  split at h
  · rename_i valid
    rcases s with ⟨word, cursor⟩
    obtain ⟨rfl, hi, hw⟩ := valid
    have hl : ScoreWordTour.Legal t (.suffix i w) := ⟨hi.le, hw⟩
    simp [reply, route, ScoreWordTour.reply, ScoreWordTour.advance, ScoreWordTour.move,
      ScoreWordTour.moveReply, hl, hi, nodeReply, Tour.answerNode]
  · cases h

/-- The routed reply depends on the score reader only at the selected source and digit.
This allows one restoring digit call in a score leaf and no digit call during motion. -/
theorem reply_eq_of_digit {read read' : κ → S → ℕ → Dig}
    (motionReply : φ → S → β × S) (q : Request κ ι) (s : ℕ × S)
    (h : ∀ a i, digitOffset t q s.1 = some (a, i) →
      read a s.2 (t + 4 - i) = read' a s.2 (t + 4 - i)) :
    reply m t read motionReply q s = reply m t read' motionReply q s := by
  cases he : route m.mark q with
  | immediate | motionStep | motionPre => simp [reply, he]
  | score a r =>
    have plain : route (fun _ => false) q = .score a r := by
      obtain ⟨k, form⟩ := route_eq_score he
      rcases form with ⟨rfl, rfl⟩ | ⟨c, rfl, rfl⟩
      · cases k <;> first | rfl | cases he
      · rfl
    have hr : ScoreWordTour.reply t (read a) r s = ScoreWordTour.reply t (read' a) r s :=
      ScoreWordTour.reply_eq_of_digit fun i hi => h a i (by simp [digitOffset, plain, hi])
    simp [reply, he, hr]

/-- Interpret the local part of a composed request with one supplied digit.
Terminal motion is handled by its own evaluator. -/
def localReply (mark : κ → Bool) (t : ℕ) (d : Dig) (q : Request κ ι) (s : ℕ × S) :
    Answer κ × (ℕ × S) :=
  match route mark q with
  | .immediate next => nodeReply id next s
  | .score a r =>
    let (answer, word, _) := ScoreWordTour.reply t (fun (_ : Unit) _ => d) r (s.1, ())
    nodeReply (.score a) (Tour.answerNode (some answer)) (word, s.2)
  | .motionStep _ | .motionPre _ _ => (none, s)

/-- The local interpreter gives the composed reply when motion is absent and the supplied
digit agrees with the stream at the request's selected offset, if it has one. -/
theorem localReply_eq (motionReply : φ → S → β × S) (d : Dig) (q : Request κ ι) (s : ℕ × S)
    (localRequest : match route m.mark q with
      | .immediate _ | .score _ _ => True
      | .motionStep _ | .motionPre _ _ => False)
    (hd : ∀ a i, digitOffset t q s.1 = some (a, i) → read a s.2 (t + 4 - i) = d) :
    localReply m.mark t d q s = reply m t read motionReply q s := by
  rw [reply_eq_of_digit (read' := fun _ _ _ => d) m t motionReply q s hd]
  unfold localReply reply
  cases hr : route m.mark q with
  | immediate => rfl
  | score a r =>
    rcases s with ⟨word, cursor⟩
    dsimp only [Prod.fst, Prod.snd]
    rw [ScoreWordTour.reply_mapState (fun _ : Unit => cursor) t (fun _ _ => d) r word ()]
    rfl
  | motionStep | motionPre => simp only [hr] at localRequest

section LocalReplySpace

open Turing.MultiTapeTM.ComputableInSpace

variable {X : Type} {encX : X ↪ List Bool} {B : X → ℕ}
  {encK : κ ↪ List Bool} {encI : ι ↪ List Bool} {encS : S ↪ List Bool}
  {mark : κ → Bool} {place : X → ℕ} {digit : X → Dig}
  {q : X → Request κ ι} {s : X → ℕ × S}

private theorem taggedNode_inSpace {ν : Type} (encV : ν ↪ List Bool) (tag : ν → Node κ)
    (htag : ComputableInSpace tag encV (encNode κ encK) fun v => (encV v).length) :
    ComputableInSpace (fun x : Option ν => x.map (fun v => Sum.inr (α := ℕ) (tag v)))
      (encOption encV) (encAnswer encK) fun x => (encOption encV x).length := by
  refine (optionElim none (budget_optionSome (budget_sumInr (encB := encNat) htag))).of_enc_eq ?_
  intro x
  cases x <;> rfl

private theorem localScoreReply_inSpace {a : X → κ} {r : X → ScoreWordTour.Request}
    (ht : ComputableInSpace place encX encNat B)
    (hd : ComputableInSpace digit encX (encFinite Dig) B)
    (hs : ComputableInSpace s encX (encPair encNat encS) B)
    (ha : ComputableInSpace a encX encK B)
    (hr : ComputableInSpace r encX ScoreWordTour.encRequest B)
    (hplace : place ≼ B) :
    ComputableInSpace (fun x =>
      let (answer, word, _) :=
        ScoreWordTour.reply (place x) (fun (_ : Unit) _ => digit x) (r x) ((s x).1, ())
      nodeReply (.score (a x)) (Tour.answerNode (some answer)) (word, (s x).2))
      encX (encPair (encAnswer encK) (encPair encNat encS)) B := by
  have run := ScoreWordTour.budget_reply ht hd hs.fst' hr hplace
  have node := budget_comp_linear (Tour.answerNode_inSpace ScoreWordTour.encNode)
    (budget_optionSome run.fst')
  let input := encPair encK (encOption ScoreWordTour.encNode)
  have pair : ComputableInSpace (fun x : κ × Option ScoreWordTour.Node =>
      x.2.map (fun k => Sum.inr (α := ℕ) (.score x.1 k))) input (encAnswer encK)
      fun x => (input x).length := by
    let en := ScoreWordTour.encNode
    have tagged := (encNode_score_inSpace κ encK (fst encK en) (snd encK en)).weaken
      (show _ ≼ (fun p => (encPair encK en p).length) from ⟨4, fun _ => by dsimp; omega⟩)
    have h := optionElimSnd (budget_const (encB := encAnswer encK) none)
      (budget_optionSome (budget_sumInr (encB := encNat) tagged))
    exact h.of_enc_eq fun ⟨_, n⟩ => by cases n <;> rfl
  exact budget_prod (budget_comp_linear pair (budget_prod ha node))
    (budget_prod run.snd' hs.snd')

/-- Evaluate local score replies using space for the precision, request and live registers.
The digit is a constant-size supplied operand. -/
theorem localReply_inSpace
    (hm : ComputableInSpace mark encK encBool fun x => (encK x).length)
    (ht : ComputableInSpace place encX encNat B)
    (hd : ComputableInSpace digit encX (encFinite Dig) B)
    (hq : ComputableInSpace q encX (encRequest κ ι encK encI) B)
    (hs : ComputableInSpace s encX (encPair encNat encS) B) (hplace : place ≼ B) :
    ComputableInSpace (fun x => localReply mark (place x) (digit x) (q x) (s x))
      encX (encPair (encAnswer encK) (encPair encNat encS)) B := by
  let en := encNode κ encK
  let el := encLeaf κ ι encK encI
  let ea := encAnswer encK
  let es := encPair encNat encS
  let ee := encPair (encPair encUnary (encFinite Dig)) es
  have data := fst ee el
  have qleaf := snd ee el
  have imm := budget_comp_linear (encLeaf_immediate_field0?_inSpace κ ι encK encI) qleaf
  have n0 := budget_optionGetD (none : Option (Node κ)) imm
  have lift := taggedNode_inSpace en id (budget_id (.refl _))
  have hi := budget_prod (budget_comp_linear lift n0) data.snd'
  have getOrigin := budget_comp_linear (encLeaf_score_field0?_inSpace κ ι encK encI) qleaf
  have getQuery := budget_comp_linear (encLeaf_score_field1?_inSpace κ ι encK encI) qleaf
  let context := encPair ee (encPair encK ScoreWordTour.encRequest)
  have top := fst ee (encPair encK ScoreWordTour.encRequest)
  have leaf := snd ee (encPair encK ScoreWordTour.encRequest)
  have hprecision : (fun x => x.1.1.1) ≼ fun x => (context x).length := .of_le fun x => by
    simp only [context, ee, length_encPair, encUnary_apply, List.length_replicate]
    omega
  have score := localScoreReply_inSpace (budget_unaryToNat top.fst'.fst') top.fst'.snd'
    top.snd' leaf.fst' leaf.snd' hprecision
  have picked := budget_option_pair getOrigin getQuery
  have packed := budget_prod data picked
  have scoreCases := optionElimSnd
    (budget_prod (budget_const (encB := ea) none) (snd (encPair encUnary (encFinite Dig)) es))
    score
  have hs' := budget_comp_linear scoreCases packed
  have himm := budget_comp_linear (encLeaf_immediate_matches_inSpace κ ι encK encI) qleaf
  have h := budget_ite himm hi hs'
  have unary := budget_comp (of_inO ComputableInO.natToUnary) ht hplace
  have composed := budget_prod (budget_prod (budget_prod unary hd) hs)
    (budget_comp_linear (route_inSpace hm) hq)
  refine (budget_comp_linear h composed).of_enc_eq ?_
  intro x
  unfold localReply
  cases route mark (q x) <;> rfl

end LocalReplySpace

section InverseProbe

open Turing.MultiTapeTM.ComputableInSpace

variable {encK : κ ↪ List Bool} {encI : ι ↪ List Bool}

/-- The tag-only requests for a guarded score read. The evaluator recovers the source
and relative offset from the suspended score request. -/
inductive ProbeRequest where
  /-- Check the live word and either authorize a digit read or finish the local step. -/
  | guard
  /-- Read the selected digit, restoring the shared state. -/
  | digit
  deriving Fintype

/-- A guard bit or a signed digit, preceded by a bit distinguishing the two replies. -/
noncomputable abbrev encProbeReply := encSum encBool (encFinite Dig)

private def inverseReadData : Request κ ι → Option (κ × ℕ × ℕ × Dig)
  | .pre (.score a (.pending i w d)) (.score .read) => some (a, i, w, d)
  | _ => none

private theorem inverseReadData_inSpace :
    ComputableInSpace (inverseReadData (κ := κ) (ι := ι))
      (encRequest κ ι encK encI) (encOption (encPair encK (encPair encNat
        (encPair encNat (encFinite Dig))))) fun q => (encRequest κ ι encK encI q).length := by
  have hn := encRequest_pre_field0?_inSpace κ ι encK encI
  have hc := encRequest_pre_field1?_inSpace κ ι encK encI
  have hscore := budget_option_pair (encNode_score_field0?_inSpace κ encK)
    (encNode_score_field1?_inSpace κ encK)
  have hp := budget_option_pair (fst encK ScoreWordTour.encNode |>.budget_optionSome)
    (budget_comp_linear ScoreWordTour.encNode_pending_payload?_inSpace
      (snd encK ScoreWordTour.encNode))
  have hdata := budget_comp_linear (optionElim none hp)
    (budget_comp_linear (optionElim none hscore) hn)
  have hisRead := budget_comp_linear
    (optionElim false (budget_comp_linear (optionElim false
      ScoreWordTour.encCandidate_read_matches_inSpace) (encCandidate_score_field0?_inSpace ι encI)))
    hc
  refine (budget_ite hisRead hdata (budget_const none)).of_enc_eq ?_
  intro q
  cases q with
  | nop | step => rfl
  | pre n c =>
    cases n with
    | motion => cases c <;> (try cases_type ScoreWordTour.Candidate) <;> rfl
    | score a n => cases n <;> cases c <;> (try cases_type ScoreWordTour.Candidate) <;> rfl

/-- The request has the shape of a pending inverse read. The live guard still
checks the word and relative offset. -/
def isInverseRead (q : Request κ ι) : Bool := (inverseReadData q).isSome

/-- Only the pending score-read predecessor enters the guarded probe. -/
theorem isInverseRead_iff {q : Request κ ι} :
    isInverseRead q ↔ ∃ a i w d, q = .pre (.score a (.pending i w d)) (.score .read) := by
  constructor
  · intro h
    cases q with
    | nop | step => cases h
    | pre node c =>
      cases node <;> (try cases_type ScoreWordTour.Node) <;> cases c <;>
        (try cases_type ScoreWordTour.Candidate) <;>
        first | exact ⟨_, _, _, _, rfl⟩ | cases h
  · rintro ⟨_, _, _, _, rfl⟩
    rfl

/-- Select the originating port and relative offset of a pending inverse read at the live
word. The waiting request and word determine the selection. -/
def inverseProbeOffset (t : ℕ) (q : Request κ ι) (word : ℕ) : Option (κ × ℕ) :=
  if word = 0 then (inverseReadData q).bind fun (a, i, w, _) =>
    (ScoreWordTour.checkOffset t i w).map (a, ·)
  else none

/-- A nonzero live word prevents an inverse read. -/
theorem inverseProbeOffset_ne_zero (t : ℕ) (q : Request κ ι) {word : ℕ} (h : word ≠ 0) :
    inverseProbeOffset t q word = none := by simp [inverseProbeOffset, h]

/-- The state-reading guard and the digit dispatcher compute the selection in space linear
in the encoded precision, request and live word. -/
theorem inverseProbeOffset_inSpace :
    let encIn := encPair encNat (encPair (encRequest κ ι encK encI) encNat)
    ComputableInSpace (fun (t, q, w) => inverseProbeOffset t q w)
      encIn (encOption (encPair encK encNat)) fun x => (encIn x).length := by
  let eq := encRequest κ ι encK encI
  let ef := encPair encK (encPair encNat (encPair encNat (encFinite Dig)))
  let eo := encOption (encPair encK encNat)
  have ht := fst encNat (encPair eq encNat)
  have hx := snd encNat (encPair eq encNat)
  have hf := budget_comp_linear inverseReadData_inSpace hx.fst'
  have hctx := fst encNat ef
  have hfields := snd encNat ef
  have hcheck := budget_comp_linear ScoreWordTour.checkOffset_inSpace
    (budget_prod hctx (budget_prod hfields.snd'.fst' hfields.snd'.snd'.fst'))
  have hroute := budget_option_pair (budget_optionSome hfields.fst') hcheck
  have hr := budget_comp_linear (optionElimSnd (budget_const (encB := eo) none) hroute)
    (budget_prod ht hf)
  refine (budget_ite (budget_natEq hx.snd' (budget_const 0)) hr (budget_const none)).of_enc_eq ?_
  rintro ⟨t, q, word⟩
  by_cases hw : word = 0
  · cases h : inverseReadData q with
    | none => simp [eo, inverseProbeOffset, hw, h]
    | some fields =>
      obtain ⟨a, i, w, d⟩ := fields
      cases h' : ScoreWordTour.checkOffset t i w <;> simp [eo, inverseProbeOffset, hw, h, h']
  · simp [eo, inverseProbeOffset, hw]

/-- The expected guard bit or digit, using the waiting request and live word. Both
callbacks leave the shared registers unchanged. -/
@[expose] def inverseProbeCallback (t : ℕ) (waiting : Request κ ι)
    (read : κ → S → ℕ → Dig) (tag : ProbeRequest) (s : ℕ × S) :
    (Bool ⊕ Dig) × (ℕ × S) :=
  let offset := inverseProbeOffset t waiting s.1
  let value := match tag with
    | .guard => Sum.inl offset.isSome
    | .digit => offset.elim (.inl false) fun (origin, i) => .inr (read origin s.2 (t + 4 - i))
  (value, s)

private def inverseProbeAnswer (q : Request κ ι) (d : Dig) : Answer κ :=
  (inverseReadData q).bind fun (a, i, w, proposed) =>
    if d = proposed then some (.inr (.score a (.suffix i w))) else none

private theorem inverseProbeAnswer_inSpace (d : Dig) :
    ComputableInSpace (fun q : Request κ ι => inverseProbeAnswer q d)
      (encRequest κ ι encK encI) (encAnswer encK)
      fun q => (encRequest κ ι encK encI q).length := by
  let ep := encPair encNat (encPair encNat (encFinite Dig))
  let input := encPair encK ep
  have ha := fst encK ep
  have hp := snd encK ep
  have hd := budget_decideEq (budget_const d) hp.snd'.snd'
  have hn := ScoreWordTour.encNode_suffix_inSpace hp.fst' hp.snd'.fst'
  have hs := encNode_score_inSpace κ encK ha hn
  have hr : ComputableInSpace (fun x => some (Sum.inr (Node.score x.1
      (.suffix x.2.1 x.2.2.1)))) input (encAnswer encK) fun p => (input p).length :=
    (budget_optionSome (budget_sumInr (encB := encNat) hs)).weaken
      ⟨5, fun _ => by dsimp only [input]; omega⟩
  have h := budget_ite hd hr (budget_const none)
  refine (budget_comp_linear (optionElim none h) inverseReadData_inSpace).of_enc_eq fun q => ?_
  unfold inverseProbeAnswer
  cases inverseReadData q with
  | none => rfl
  | some fields =>
    obtain ⟨a, i, w, proposed⟩ := fields
    by_cases h : d = proposed <;> simp [h]

private def forwardReadData : Request κ ι → Option (κ × ℕ × ℕ)
  | .step (.score a (.suffix i w)) => some (a, i, w)
  | _ => none

private theorem forwardReadData_inSpace :
    ComputableInSpace (forwardReadData (κ := κ) (ι := ι))
      (encRequest κ ι encK encI) (encOption (encPair encK (encPair encNat encNat)))
      fun q => (encRequest κ ι encK encI q).length := by
  have hscore := budget_option_pair (encNode_score_field0?_inSpace κ encK)
    (encNode_score_field1?_inSpace κ encK)
  have hs := snd encK ScoreWordTour.encNode
  have data := budget_option_pair (budget_optionSome (fst encK ScoreWordTour.encNode))
    (budget_comp_linear ScoreWordTour.encNode_suffix_payload?_inSpace hs)
  refine (budget_comp_linear (optionElim none data) (budget_comp_linear (optionElim none hscore)
    (encRequest_step_field0?_inSpace κ ι encK encI))).of_enc_eq ?_
  intro q
  rcases q with _ | node | ⟨_, _⟩
  · rfl
  · cases node with
    | motion => rfl
    | score a n => cases n <;> rfl
  · rfl

/-- The suffix step can read a digit or clip at the end of assembly. The live guard
makes this choice from the replayed precision and word. -/
def isForwardRead (q : Request κ ι) : Bool := (forwardReadData q).isSome

/-- The guarded forward request advances a score suffix. -/
theorem isForwardRead_iff {q : Request κ ι} :
    isForwardRead q ↔ ∃ a i w, q = .step (.score a (.suffix i w)) := by
  constructor
  · intro h
    cases q with
    | nop | pre => cases h
    | step node => cases node <;> (try cases_type ScoreWordTour.Node) <;>
        first | exact ⟨_, _, _, rfl⟩ | cases h
  · rintro ⟨_, _, _, rfl⟩
    rfl

/-- The guarded probe handles a forward suffix step and its pending inverse read. -/
def usesProbe (q : Request κ ι) : Bool := isForwardRead q || isInverseRead q

-- Every selected digit has one of the two guarded request shapes.
private theorem digitOffset_usesProbe {t word j : ℕ} {a : κ} {q : Request κ ι}
    (h : digitOffset t q word = some (a, j)) : usesProbe q := by
  unfold digitOffset at h
  split at h
  · rename_i k r routeEq
    obtain ⟨i, hoff, _⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_, _, w, _, shape⟩ := ScoreWordTour.digitOffset_spec hoff
    obtain ⟨node, request⟩ := route_eq_score routeEq
    rcases shape with forward | ⟨d, inverse⟩
    · rcases request with ⟨byEq, rfl⟩ | ⟨_, _, hr⟩
      · rw [byEq, ScoreWordTour.Request.step.inj forward]
        rfl
      · cases hr.symm.trans forward
    · rcases request with ⟨_, hr⟩ | ⟨candidate, byEq, rfl⟩
      · cases hr.symm.trans inverse
      · obtain ⟨hnode, hindex⟩ := ScoreWordTour.Request.pre.inj inverse
        rw [byEq, hnode, hindex]
        rfl
  · cases h

private def probeAnswer (q : Request κ ι) (d : Dig) : Answer κ :=
  (forwardReadData q).elim (inverseProbeAnswer q d) fun (a, i, w) =>
    some (.inr (.score a (.pending i w d)))

private theorem probeAnswer_inSpace (d : Dig) :
    ComputableInSpace (fun q : Request κ ι => probeAnswer q d)
      (encRequest κ ι encK encI) (encAnswer encK)
      fun q => (encRequest κ ι encK encI q).length := by
  let eq := encRequest κ ι encK encI
  let fields := encPair encK (encPair encNat encNat)
  have ha := fst encK (encPair encNat encNat)
  have hs := snd encK (encPair encNat encNat)
  have hd : ComputableInSpace (fun _ => d) fields (encFinite Dig) fun x => (fields x).length :=
    budget_const d
  have node := ScoreWordTour.encNode_pending_inSpace hs.fst' hs.snd' hd
  have tag := encNode_score_inSpace κ encK ha node
  have forward : ComputableInSpace
      (fun p : (Request κ ι) × (κ × ℕ × ℕ) =>
        let (_, a, i, w) := p
        some (.inr (.score a (.pending i w d))))
      (encPair eq fields) (encAnswer encK) fun p => (encPair eq fields p).length := by
    have h := (budget_optionSome (budget_sumInr (encB := encNat) tag)).weaken
      (show _ ≼ (fun p => (fields p).length) from ⟨10, fun _ => by dsimp only [fields]; omega⟩)
    exact (budget_comp_linear h (snd eq fields)).of_enc_eq fun ⟨_, a, i, w⟩ => rfl
  exact (budget_comp_linear (optionElimSnd (inverseProbeAnswer_inSpace d) forward)
    (budget_prod (budget_id (enc := eq) (.refl _)) forwardReadData_inSpace)).of_enc_eq fun q => by
    unfold probeAnswer
    cases forwardReadData q <;> rfl

private def inverseProbeAction : Bool × Option (Bool ⊕ Dig) →
    ProbeRequest ⊕ Option Dig
  | (false, none) => .inl .guard
  | (false, some (.inl true)) => .inl .digit
  | (true, some (.inr d)) => .inr (some d)
  | _ => .inr none

private def inverseProbeView (q : Request κ ι) (c : Bool × Option (Bool ⊕ Dig)) :
    (Bool × ProbeRequest) ⊕ Answer κ :=
  (inverseProbeAction c).elim
    (fun r => .inl ((match r with | .guard => false | .digit => true), r))
    (fun d => .inr (d.bind (probeAnswer q)))

/-- Probe a reverse score read by checking the live word before requesting a digit.
The saved phase contains no copy of the input request, word, cursor or returned digit. -/
noncomputable def inverseProbe :
    Proc (encRequest κ ι encK encI) (encFinite ProbeRequest)
      encProbeReply (encAnswer encK) where
  Z := Bool
  enc := encBool
  start _ := false
  view x := inverseProbeView x.1 x.2
  script q := .ask .guard fun b =>
    match b with
    | .inl true => .ask .digit fun d => .ret (d.elim (fun _ => none) (probeAnswer q))
    | _ => .ret none
  Saves _ z r := (z = false ∧ r = .guard) ∨ (z = true ∧ r = .digit)
  Res _ _ := True
  start_space := budget_const false
  view_space := by
    let eq := encRequest κ ι encK encI
    let ez := encBool
    let eb := encOption encProbeReply
    have hc := snd eq (encPair ez eb)
    apply finite_cases (branch := fun c x => inverseProbeView x.1 c) hc
    intro c
    cases h : inverseProbeAction c with
    | inl r => simpa only [inverseProbeView, h, Sum.elim_inl] using budget_const _
    | inr d =>
      cases d with
      | none =>
        simpa only [inverseProbeView, h, Sum.elim_inr, Option.bind_none] using budget_const _
      | some d =>
        simpa only [inverseProbeView, h, Sum.elim_inr, Option.bind_some] using
          budget_sumInr (budget_comp_linear (probeAnswer_inSpace d) (fst eq (encPair ez eb)))
  follows q := by
    refine ⟨false, rfl, Or.inl ⟨rfl, rfl⟩, ?_⟩
    rintro (b | d)
    · cases b
      · rfl
      · refine ⟨true, rfl, Or.inr ⟨rfl, rfl⟩, ?_⟩
        rintro (b | d) <;> rfl
    · rfl
  all q := by
    rintro (b | d)
    · cases b
      · trivial
      · intro d
        trivial
    · trivial

/-- For a pending read, the guard checks the live word, the relative offset and the
shifted-sum bound before selecting the digit. -/
theorem inverseProbeOffset_pending (a : κ) (i w : ℕ) (d : Dig) (word : ℕ) :
    inverseProbeOffset (ι := ι) t (.pre (.score a (.pending i w d)) (.score .read)) word =
      if word = 0 ∧ i < t + 5 ∧ w < ScoreWordTour.sumCount i then some (a, i) else none := by
  by_cases hw : word = 0 <;> by_cases hv : i < t + 5 ∧ w < ScoreWordTour.sumCount i <;>
    simp [inverseProbeOffset, inverseReadData, ScoreWordTour.checkOffset, hw, hv]

private theorem digitOffset_pending (a : κ) (i w : ℕ) (d : Dig) (word : ℕ) :
    digitOffset (ι := ι) t (.pre (.score a (.pending i w d)) (.score .read)) word =
      inverseProbeOffset (ι := ι) t (.pre (.score a (.pending i w d)) (.score .read)) word := by
  rw [inverseProbeOffset_pending]
  by_cases hw : word = 0 <;> by_cases hv : i < t + 5 ∧ w < ScoreWordTour.sumCount i <;>
    simp [digitOffset, route, ScoreWordTour.digitOffset_eq, ScoreWordTour.offsetFields,
      ScoreWordTour.checkOffset, hw, hv]

/-- An accepted guarded inverse probe selects the same digit as the composed traversal. -/
theorem digitOffset_of_inverseProbeOffset {q : Request κ ι} {word : ℕ}
    {a : κ} {i : ℕ} (h : inverseProbeOffset t q word = some (a, i)) :
    digitOffset t q word = some (a, i) := by
  rcases q with _ | k | ⟨k, c⟩
  · simp [inverseProbeOffset, inverseReadData] at h
  · simp [inverseProbeOffset, inverseReadData] at h
  cases k with
  | motion k => cases c <;> simp [inverseProbeOffset, inverseReadData] at h
  | score b k =>
    cases k <;> cases c <;> (try cases_type ScoreWordTour.Candidate) <;>
      try (simp [inverseProbeOffset, inverseReadData] at h; done)
    rw [inverseProbeOffset_pending] at h
    split at h
    · rename_i hvalid
      simpa [digitOffset, route, ScoreWordTour.digitOffset_eq, ScoreWordTour.offsetFields,
        ScoreWordTour.checkOffset, hvalid.1, hvalid.2] using h
    · cases h

/-- A rejecting guard returns immediately, for any implementation of the digit callback. -/
theorem inverseProbe_runsTo_reject
    (oracle : ProbeRequest → (ℕ × S) → (Bool ⊕ Dig) × (ℕ × S))
    (q : Request κ ι) (s : ℕ × S)
    (hguard : oracle .guard s = (.inl false, s)) :
    let k := inverseProbe (encK := encK) (encI := encI)
    k.raw.RunsTo q oracle (k.start q, none) s (none, s) := by
  refine RawProc.RunsTo.ask (z := false) (q := .guard) rfl (Or.inl ⟨rfl, rfl⟩) ?_
  rw [hguard]
  exact RawProc.RunsTo.ret rfl

/-- With a restoring guard and digit callback, the pending inverse probe returns the composed
oracle's reply and preserves the live shared word and cursor. The digit premise applies only
when the live guard selects a digit. -/
theorem inverseProbe_runsTo (motionReply : φ → S → β × S)
    (oracle : ProbeRequest → (ℕ × S) → (Bool ⊕ Dig) × (ℕ × S))
    (a : κ) (i w : ℕ) (d : Dig) (s : ℕ × S)
    (hguard : let q : Request κ ι := .pre (.score a (.pending i w d)) (.score .read)
      oracle .guard s = (.inl (inverseProbeOffset t q s.1).isSome, s))
    (hdigit : ∀ b j, inverseProbeOffset (ι := ι) t
      (.pre (.score a (.pending i w d)) (.score .read)) s.1 =
      some (b, j) → oracle .digit s = (.inr (read b s.2 (t + 4 - j)), s)) :
    let k := inverseProbe (encK := encK) (encI := encI)
    let q := Request.pre (.score a (.pending i w d)) (.score .read)
    k.raw.RunsTo q oracle (k.start q, none) s (reply m t read motionReply q s) ∧
      (reply m t read motionReply q s).2 = s := by
  let k := inverseProbe (encK := encK) (encI := encI)
  let q : Request κ ι := .pre (.score a (.pending i w d)) (.score .read)
  change k.raw.RunsTo q oracle (k.start q, none) s (reply m t read motionReply q s) ∧
    (reply m t read motionReply q s).2 = s
  by_cases hv : s.1 = 0 ∧ i < t + 5 ∧ w < ScoreWordTour.sumCount i
  · have hoff : inverseProbeOffset t q s.1 = some (a, i) := by
      rw [show q = .pre (.score a (.pending i w d)) (.score .read) from rfl,
        inverseProbeOffset_pending, ite_eq_left hv]
    have hlocal : ScoreWordTour.digitOffset t (.pre (.pending i w d) .read) s.1 = some i := by
      simp [ScoreWordTour.digitOffset_eq, ScoreWordTour.offsetFields, ScoreWordTour.checkOffset,
        hv.1, hv.2]
    have hword := (ScoreWordTour.digitOffset_spec hlocal).1
    let digit := read a s.2 (t + 4 - i)
    have hreply : reply m t read motionReply q s = (inverseProbeAnswer q digit, s) := by
      rw [reply_eq_of_digit (read' := fun _ _ _ => digit) m t motionReply q s]
      · rcases s with ⟨word, cursor⟩
        change word = 0 at hword
        subst word
        simp only [q, reply, route]
        rw [ScoreWordTour.reply_reverse_read _ _ _ hv.2]
        by_cases he : digit = d <;> simp [inverseProbeAnswer, inverseReadData, he, nodeReply,
          Tour.answerNode]
      · intro b j hj
        have he : some (a, i) = some (b, j) := by
          simpa [q, digitOffset, route, hlocal] using hj
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
        rfl
    rw [hreply]
    refine ⟨?_, rfl⟩
    refine RawProc.RunsTo.ask (z := false) (q := .guard) rfl (Or.inl ⟨rfl, rfl⟩) ?_
    rw [hguard]
    change k.raw.RunsTo q oracle (false, some (.inl (inverseProbeOffset t q s.1).isSome)) s _
    rw [hoff]
    refine RawProc.RunsTo.ask (z := true) (q := .digit) rfl (Or.inr ⟨rfl, rfl⟩) ?_
    rw [hdigit a i hoff]
    exact RawProc.RunsTo.ret rfl
  · have hoff : inverseProbeOffset t q s.1 = none := by
      rw [show q = .pre (.score a (.pending i w d)) (.score .read) from rfl,
        inverseProbeOffset_pending, ite_eq_right hv]
    have hreply : reply m t read motionReply q s = (none, s) := by
      rcases s with ⟨word, cursor⟩
      cases word with
      | zero =>
        have hbad : ¬ (i < t + 5 ∧ w < ScoreWordTour.sumCount i) := fun h => hv ⟨rfl, h⟩
        have hb : ScoreWordTour.back t (read a cursor) (0, .pending i w d) .read = none := by
          by_cases hf : i = t + 5
          · simp [ScoreWordTour.back, ScoreWordTour.recover, Option.filter_some,
              ScoreWordTour.index, hf]
          · have hl : ¬ ScoreWordTour.Legal t (.suffix i w) := by
              intro hl
              exact hbad ⟨lt_of_le_of_ne hl.1 hf, hl.2⟩
            simp [ScoreWordTour.back, ScoreWordTour.recover, Option.filter_some,
              ScoreWordTour.advance, hl]
        simp [q, reply, route, ScoreWordTour.reply, hb, ScoreWordTour.moveReply,
          nodeReply, Tour.answerNode]
      | succ word => rfl
    rw [hreply]
    exact ⟨inverseProbe_runsTo_reject oracle q s (hguard.trans (by rw [hoff]; rfl)), rfl⟩

-- Read selection and result formation are independent of the stack embedding.
include encK encI in
private theorem reply_inverseProbe_eq (motionReply : φ → S → β × S)
    (a : κ) (i w : ℕ) (d : Dig) (s : ℕ × S) :
    let q : Request κ ι := .pre (.score a (.pending i w d)) (.score .read)
    reply m t read motionReply q s =
      ((digitOffset t q s.1).bind fun (b, j) => probeAnswer q (read b s.2 (t + 4 - j)), s) := by
  intro q
  have offset : digitOffset t q s.1 = inverseProbeOffset t q s.1 :=
    digitOffset_pending (ι := ι) t a i w d s.1
  let oracle := inverseProbeCallback t q read
  have run := (inverseProbe_runsTo (encK := encK) (encI := encI) m t read motionReply oracle
    a i w d s rfl (fun b j hj => by
      change inverseProbeOffset t q s.1 = some (b, j) at hj
      change inverseProbeCallback t q read .digit s = _
      simp only [inverseProbeCallback, hj, Option.elim_some])).1
  rw [run.unique ((inverseProbe (encK := encK) (encI := encI)).runsTo_raw q oracle s), offset]
  change (Script.ask .guard (fun b => match b with
    | .inl true => .ask .digit fun d => .ret (d.elim (fun _ => none) (probeAnswer q))
    | _ => .ret none)).run oracle s = _
  have guard : oracle .guard s = (.inl (inverseProbeOffset t q s.1).isSome, s) := rfl
  rw [Script.run_ask, guard]
  cases hoff : inverseProbeOffset t q s.1 with
  | none => rfl
  | some data =>
    rcases data with ⟨b, j⟩
    change (Script.ask .digit fun d => .ret (d.elim (fun _ => none) (probeAnswer q))).run
      oracle s = _
    have digit : oracle .digit s = (.inr (read b s.2 (t + 4 - j)), s) := by
      simp only [oracle, inverseProbeCallback, hoff, Option.elim_some]
    rw [Script.run_ask, digit]
    rfl

include encK encI in
private theorem reply_probeAnswer_of_offset (motionReply : φ → S → β × S)
    (q : Request κ ι) (s : ℕ × S) (hq : usesProbe q) {node : κ} {offset : ℕ}
    (h : digitOffset t q s.1 = some (node, offset)) :
    reply m t read motionReply q s = (probeAnswer q (read node s.2 (t + 4 - offset)), s) := by
  by_cases isForward : isForwardRead q
  · obtain ⟨a, i, w, rfl⟩ := isForwardRead_iff.mp isForward
    have he := h
    rw [digitOffset_step_suffix] at he
    split at he
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact reply_forward_read m t read motionReply a i w s h
    · cases he
  · have inv : isInverseRead q := by
      simpa [usesProbe, Bool.eq_false_iff.mpr isForward] using hq
    obtain ⟨a, i, w, d, rfl⟩ := isInverseRead_iff.mp inv
    rw [reply_inverseProbe_eq (encK := encK) (encI := encI) m t read motionReply a i w d s]
    rw [h]
    rfl

/-- The suspended probe frame with the common evaluator's encoding contributes five bits
beyond the delimited request and kind payloads, including the evaluator's stack charge. -/
theorem inverseProbe_frame_charge {Q Kind : Type} (encQ : Q ↪ List Bool)
    (encKind : Kind ↪ List Bool) (q : Q) (kind : Kind)
    (z : (inverseProbe (encK := encK) (encI := encI)).Z) :
    let k := inverseProbe (encK := encK) (encI := encI)
    let encStackFrame := encPair encQ (encOption (Encoding.encSigma encKind fun _ => k.enc))
    (encStackFrame (q, some ⟨kind, z⟩)).length + 1 =
      2 * (encQ q).length + 2 * (encKind kind).length + 5 := by
  intro k encStackFrame
  have hz : (k.enc z).length = 1 := by cases z <;> rfl
  rw [show encStackFrame = _ from rfl, length_encPair, encOption_some, List.length_cons,
    Encoding.length_encSigma]
  change 2 * (encQ q).length + 1 + (2 * (encKind kind).length + 1 + (k.enc z).length + 1) + 1 = _
  rw [hz]
  omega

/-- The guarded inverse callback supplies the same relative frame bound as a score
digit request. The successful guard identifies a legal origin and an in-range offset. -/
theorem inverseProbe_saved_bound {P : κ → Prop} {K word i : ℕ} {a : κ}
    {f : Tour.Frame (Node κ) (Candidate ι)} {q : Request κ ι}
    (hs : (tour m t read).toControl.Saves (Legal m t P) K f q)
    (hd : inverseProbeOffset t q word = some (a, i)) :
    word = 0 ∧ P a ∧ i ≤ t + 4 ∧
      (encFrame encK encI f).length +
        (encRequest κ ι encK encI q).length + 1 ≤
        330 * (i + 1) + 24 * (encK a).length + 18 * Nat.card Dig +
          4 * (encNat (K + 1)).length :=
  digitOffset_saves m t read encK encI hs (digitOffset_of_inverseProbeOffset t hd)

end InverseProbe

private theorem nodeReply_spec {σ ν : Type} (keep : σ → ℕ × S) (tag : ν → Node κ)
    (s z : σ) (o : Option ν) {next : Option (σ × ν)}
    (hn : o.map (z, ·) = next ∧ (next = none → z = s)) :
    let r := nodeReply tag o (keep z)
    let target := next.map (fun (u, k) => (keep u, tag k))
    (Tour.answerNode (some r.1)).map (r.2, ·) = target ∧
      (target = none → r.2 = keep s) := by
  obtain ⟨he, hrest⟩ := hn
  refine ⟨?_, fun h => congrArg keep (hrest (Option.map_eq_none_iff.mp h))⟩
  subst next
  cases o <;> rfl

private theorem scoreReply_pre (a : κ) (k : ScoreWordTour.Node) (i : ScoreWordTour.Candidate)
    (s : ℕ × S) (motionReply : φ → S → β × S) :
    let r := reply m t read motionReply (.pre (.score a k) (.score i)) s
    (Tour.answerNode (some r.1)).map (r.2, ·) = pre m t read (s, .score a k) (.score i) ∧
      (pre m t read (s, .score a k) (.score i) = none → r.2 = s) := by
  let ans := ScoreWordTour.reply t (read a) (.pre k i) s
  exact nodeReply_spec id (.score a) s ans.2 (Tour.answerNode (some ans.1))
    (ScoreWordTour.reply_pre_spec t (read a) k i s)

private theorem scoreReply_step (a : κ) (k : ScoreWordTour.Node) (s : ℕ × S)
    (motionReply : φ → S → β × S) :
    let r := reply m t read motionReply (.step (.score a k)) s
    (Tour.answerNode (some r.1)).map (r.2, ·) = step m t read (s, .score a k) ∧
      (step m t read (s, .score a k) = none → r.2 = s) := by
  let ans := ScoreWordTour.reply t (read a) (.step k) s
  have h := nodeReply_spec id (.score a) s ans.2 (Tour.answerNode (some ans.1))
    (ScoreWordTour.reply_step_spec t (read a) k s)
  cases k with
  | suffix | pending => exact h
  | done => exact ⟨rfl, fun _ => rfl⟩

/-- Routing realizes the composed graph if the lower motion oracle realizes its motion.
The interpretation uses the score leaf at its original cursor and restores the shared state
on a rejected move. -/
theorem oracle {P : κ → Prop} {Q : S → Prop} {motionReply : φ → S → β × S}
    (ho : m.Oracle P Q motionReply) :
    (tour m t read).Oracle (Legal m t P) (fun s => Q s.2) (reply m t read motionReply) where
  nop := by intro s _; rfl
  ask := by
    intro k c s hk hc hs
    cases k with
    | score a k =>
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      exact scoreReply_pre m t read a k i s motionReply
    | motion k =>
      rcases s with ⟨q, s⟩
      change P k at hk
      by_cases hm : m.mark k = true
      · have he : c = .attach := by simpa [tour, control, hm] using hc
        subst c
        simp [tour, control, reply, route, hm, nodeReply, Tour.answerNode, pre]
      · have hc' : c ∈ (m.cands k).map Candidate.motion := by simpa [tour, control, hm] using hc
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc'
        let ans := motionReply (m.ask k i) s
        have h := nodeReply_spec (q, ·) Node.motion s ans.2 (m.got k i (some ans.1))
          (ho.ask hk hi hs)
        simpa [tour, control, reply, route, hm, pre, ans] using h
  askUp := by
    intro k s hk hs
    cases k with
    | score a k => exact scoreReply_step m t read a k s motionReply
    | motion k =>
      rcases s with ⟨q, s⟩
      change P k at hk
      let ans := motionReply (m.askUp k) s
      exact nodeReply_spec (q, ·) Node.motion s ans.2 (m.gotUp k (some ans.1))
        (ho.askUp hk hs)

private theorem score_src_ne_done {a : κ} {s z : ℕ × S} {k l : ScoreWordTour.Node}
    (h : (ScoreWordTour.tour t (read a)).step (s, k) = some (z, l)) : k ≠ .done := by
  rintro rfl
  rcases s with ⟨q, x⟩
  rw [ScoreWordTour.done_step] at h
  cases h

private theorem score_step {a : κ} {s z : ℕ × S} {k l : ScoreWordTour.Node}
    (h : (ScoreWordTour.tour t (read a)).step (s, k) = some (z, l)) :
    (tour m t read).step (s, .score a k) = some (z, .score a l) := by
  have hn := score_src_ne_done t read h
  cases k <;> simp_all [tour, step]

private theorem marked_false_of_motion_step {P : κ → Prop} {Q : S → Prop}
    (hm : m.Sound P Q) {x y : S × κ} (hx : P x.2) (hq : Q x.1)
    (h : m.step x = some y) : m.mark y.2 = false := by
  cases he : m.mark y.2
  · rfl
  · have hc := (hm.pre_eq hx hq h).1
    rw [hm.mark_cands he] at hc
    cases hc

private theorem pre_spec {P : κ → Prop} {Q : S → Prop} (ht : m.Sound P Q)
    {v u : (ℕ × S) × Node κ} {c : Candidate ι}
    (hv : Legal m t P v.2) (hq : Q v.1.2) (hc : c ∈ (tour m t read).cands v.2)
    (he : pre m t read v c = some u) :
    (Legal m t P u.2 ∧ Q u.1.2) ∧ step m t read u = some v ∧ (tour m t read).idx u.2 = c := by
  rcases v with ⟨⟨word, y⟩, a⟩
  cases a with
  | score a k =>
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    obtain ⟨⟨z, l⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp he
    have hs := ScoreWordTour.sound t (read a)
    obtain ⟨hl, _⟩ := hs.pre_legal hv.2.2 trivial hi hp
    obtain ⟨hf, hi⟩ := hs.step_eq hv.2.2 trivial hi hp
    have hn := score_src_ne_done t read hf
    have hq' := ScoreWordTour.step_cursor_eq hf
    refine ⟨⟨⟨hv.1, hv.2.1, hl⟩, hq' ▸ hq⟩, score_step m t read hf, ?_⟩
    cases l <;> simp_all [tour, control, index]
  | motion a =>
    change P a at hv
    by_cases hmark : m.mark a = true
    · have hca : c = .attach := by simpa [tour, control, hmark] using hc
      subst c
      have hu : ((word, y), Node.score a .done) = u := by simpa [pre, hmark] using he
      subst u
      exact ⟨⟨⟨hv, hmark, trivial⟩, hq⟩, rfl, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (by simpa [tour, control, hmark] using hc)
      have hep : (m.pre (y, a) i).map (fun (z, l) => ((word, z), Node.motion l)) =
          some u := by simpa [pre, hmark] using he
      obtain ⟨⟨z, l⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hep
      obtain ⟨hs, hidx⟩ := ht.step_eq hv hq hi hp
      exact ⟨ht.pre_legal hv hq hi hp, by simp [step, hs], congrArg Candidate.motion hidx⟩

private theorem step_spec {P : κ → Prop} {Q : S → Prop} (ht : m.Sound P Q)
    {u v : (ℕ × S) × Node κ} (hu : Legal m t P u.2) (hq : Q u.1.2)
    (he : step m t read u = some v) :
    (Legal m t P v.2 ∧ Q v.1.2) ∧
      (tour m t read).idx u.2 ∈ (tour m t read).cands v.2 ∧
      pre m t read v ((tour m t read).idx u.2) = some u := by
  rcases u with ⟨⟨word, x⟩, a⟩
  cases a with
  | score a k =>
    by_cases hk : k = .done
    · subst k
      obtain rfl := Option.some.inj he
      exact ⟨⟨hu.1, hq⟩, by simp [tour, control, index, pre, hu.2.1]⟩
    · have hh : ((ScoreWordTour.tour t (read a)).step ((word, x), k)).map
          (fun (z, l) => (z, Node.score a l)) = some v := by
        cases k <;> simp_all [step]
      obtain ⟨⟨z, l⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp hh
      have hsound := ScoreWordTour.sound t (read a)
      obtain ⟨hi, hp⟩ := hsound.pre_eq hu.2.2 trivial hs
      have hl := (hsound.step_legal hu.2.2 trivial hs).1
      have hz := ScoreWordTour.step_cursor_eq hs
      have hj : (tour m t read).idx (.score a k) =
          .score ((ScoreWordTour.tour t (read a)).idx k) := by
        cases k <;> simp_all [tour, control, index]
      refine ⟨⟨⟨hu.1, hu.2.1, hl⟩, hz ▸ hq⟩, ?_, by simp [hj, pre, hp]⟩
      rw [hj]
      exact List.mem_map.mpr ⟨_, hi, rfl⟩
  | motion a =>
    change P a at hu
    obtain ⟨⟨z, l⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨hi, hp⟩ := ht.pre_eq hu hq hs
    have hn := marked_false_of_motion_step m ht hu hq hs
    refine ⟨ht.step_legal hu hq hs, ?_, by simp [tour, control, index, pre, hn, hp]⟩
    simp only [tour, control, index, hn, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_map.mpr ⟨m.idx a, hi, rfl⟩

/-- A sound terminal motion gives a sound score tour. Assembly steps preserve the motion cursor,
motion steps preserve the rounded word, and the handoff has a unique inverse at a motion start. -/
theorem sound {P : κ → Prop} {Q : S → Prop} (ht : m.Sound P Q) :
    (tour m t read).Sound (Legal m t P) (fun z => Q z.2) where
  step_eq hv hq hc he := (pre_spec m t read ht hv hq hc he).2
  pre_eq hu hq he := (step_spec m t read ht hu hq he).2
  pre_legal hv hq hc he := (pre_spec m t read ht hv hq hc he).1
  step_legal hu hq he := (step_spec m t read ht hu hq he).1
  nodup := by
    intro k
    cases k with
    | score a k =>
      exact ((ScoreWordTour.sound t (read a)).nodup k).map
        (fun _ _ h => Candidate.score.inj h)
    | motion k =>
      change (if m.mark k then [.attach] else (m.cands k).map Candidate.motion).Nodup
      split
      · exact List.nodup_singleton _
      · exact (ht.nodup k).map (fun _ _ h => Candidate.motion.inj h)
  mark_cands := by
    intro k h
    cases k with
    | score a k =>
      change (((ScoreWordTour.tour t (read a)).cands k).map Candidate.score) = []
      rw [(ScoreWordTour.sound t (read a)).mark_cands h]
      rfl
    | motion _ => cases h

/-- A saved scored-tour query replies with a legal node or rejection, so the reply fits
the motion node budget plus space linear in the score precision. -/
theorem saved_reply_length_le (encK : κ ↪ List Bool) {P : κ → Prop} {Q : S → Prop}
    {motionReply : φ → S → β × S} (ht : m.Sound P Q) (ho : m.Oracle P Q motionReply)
    {cap : ℕ} {f : Tour.Frame (Node κ) (Candidate ι)} {q : Request κ ι}
    (hs : (tour m t read).toControl.Saves (Legal m t P) cap f q)
    {live : ℕ × S} (hlive : Q live.2) (B : ℕ)
    (hn : ∀ a, P a → (encK a).length ≤ B) :
    (encAnswer encK (reply m t read motionReply q live).1).length ≤
      7 + 4 * B + 2 * (20 * (t + 6) + Nat.card Dig) := by
  have nodeLegal (k : Node κ) (hk : (reply m t read motionReply q live).1 = some (.inr k)) :
      Legal m t P k := by
    have hsnd := sound m t read ht
    have horacle := oracle m t read ho
    rcases hs.2 with he | ⟨i, hi, he⟩ | ⟨_, he⟩
    · subst q
      simp [tour, control, reply, route, nodeReply] at hk
    · subst q
      have hmem := hs.1.sub i (.inr hi)
      have found := (horacle.ask hs.1.node hmem hlive).1
      change (Tour.answerNode (some (reply m t read motionReply (.pre f.node i) live).1)).map
        ((reply m t read motionReply (.pre f.node i) live).2, ·) =
        (tour m t read).pre (live, f.node) i at found
      change (reply m t read motionReply (.pre f.node i) live).1 = some (.inr k) at hk
      rw [hk] at found
      exact (hsnd.pre_legal hs.1.node hlive hmem found.symm).1
    · subst q
      have found := (horacle.askUp hs.1.node hlive).1
      change (Tour.answerNode (some (reply m t read motionReply (.step f.node) live).1)).map
        ((reply m t read motionReply (.step f.node) live).2, ·) =
        (tour m t read).step (live, f.node) at found
      change (reply m t read motionReply (.step f.node) live).1 = some (.inr k) at hk
      rw [hk] at found
      exact (hsnd.step_legal hs.1.node hlive found.symm).1
  rcases h : (reply m t read motionReply q live).1 with _ | count | k
  · change 0 ≤ _
    exact Nat.zero_le _
  · unfold reply at h
    split at h <;> simp [nodeReply, Option.map_eq_some_iff] at h
  · have length := legalNode_length_le m t encK (nodeLegal k h) B hn
    simp only [encAnswer, encOption_some, List.length_cons, length_encSum, Sum.elim_inr]
    omega

private theorem below_score {a : κ} {u : (ℕ × S) × ScoreWordTour.Node} {h : ℕ}
    (hu : (ScoreWordTour.tour t (read a)).Below h u) :
    (tour m t read).Below h (u.1, .score a u.2) := by
  induction h generalizing u with
  | zero => exact hu.elim
  | succ h ih =>
    rcases hu with hm | hp
    · exact Or.inl hm
    · refine Or.inr fun c hc v hv => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      rcases u with ⟨z, k⟩
      change ((ScoreWordTour.tour t (read a)).pre (z, k) i).map
        (fun (s, l) => (s, Node.score a l)) = some v at hv
      obtain ⟨⟨s, l⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp hv
      exact ih (hp i hi (s, l) hs)

/-- Adding score assembly increases the predecessor height by at most the number of assembly
phases. The bound also covers artificial motion nodes and isolated stops. -/
theorem below_motion {h q : ℕ} {u : S × κ} (hu : m.Below h u) :
    (tour m t read).Below (h + (2 * (t + 5) + 2)) ((q, u.1), .motion u.2) := by
  induction h generalizing u with
  | zero => exact hu.elim
  | succ h ih =>
    rcases u with ⟨s, k⟩
    rw [Nat.succ_add]
    refine Or.inr fun c hc v hv => ?_
    by_cases hm : m.mark k = true
    · have hca : c = .attach := by simpa [tour, control, hm] using hc
      subst c
      have hv' : ((q, s), Node.score k .done) = v := by
        simpa [tour, pre, hm] using hv
      subst v
      exact Tour.Below.mono (tour m t read) (below_score m t read
        (ScoreWordTour.below t (read k) ((q, s), .done) trivial)) (by omega)
    · have hc' : c ∈ (m.cands k).map Candidate.motion := by simpa [tour, control, hm] using hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc'
      have hep : (m.pre (s, k) i).map (fun (z, l) => ((q, z), Node.motion l)) =
          some v := by simpa [tour, pre, hm] using hv
      obtain ⟨⟨z, l⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hep
      exact ih ((hu.resolve_left hm) i hi (z, l) hp)

section Tally

open Turing.MultiTapeTM.ComputableInSpace

variable {Par : Type} {encP : Par ↪ List Bool} {encK : κ ↪ List Bool} {encI : ι ↪ List Bool}

private def tallyStart (cap : Par → ℕ) (target : Par → κ) (p : Par) :
    Tour.Frame (Node κ) (Candidate ι) :=
  ⟨.tally, cap p + 1, 0, .motion (target p), .enter⟩

private theorem tallyStart_inSpace {cap : Par → ℕ} {target : Par → κ}
    (hcap : ComputableInSpace cap encP encNat fun p => (encP p).length)
    (htarget : ComputableInSpace target encP encK fun p => (encP p).length) :
    ComputableInSpace (tallyStart (ι := ι) cap target) encP (encFrame encK encI)
      fun p => (encP p).length := by
  have hn : ComputableInSpace (fun p => Node.motion (target p))
      encP (encNode κ encK) (fun p => (encP p).length) :=
    (encNode_motion_inSpace κ encK htarget).weaken ⟨3, fun _ => by dsimp; omega⟩
  exact Tour.encFrame_mk_budget (encNode κ encK) (encCandidate ι encI)
    (budget_const Tour.Phase.tally) (budget_natSucc hcap) (budget_const 0) hn
    (budget_const Tour.Sub.enter)

variable [DecidableEq ι] (motion : Par → Tour S κ ι φ β) (readAt : Par → κ → S → ℕ → Dig)
    (place cap : Par → ℕ) (P : Par → κ → Prop) (target : Par → κ)
    (hcap : ComputableInSpace cap encP encNat fun p => (encP p).length)
    (htarget : ComputableInSpace target encP encK fun p => (encP p).length)
    (hview : ComputableInSpace
      (fun (p, f, o) => (tour (motion p) (place p) (readAt p)).act (cap p) f o)
      (Tour.encViewInput encP (encFrame encK encI) (encAnswer encK))
      (Tour.encViewOutput (encFrame encK encI) (encRequest κ ι encK encI) (encAnswer encK))
      fun x => (Tour.encViewInput encP (encFrame encK encI) (encAnswer encK) x).length)

/-- Start the composed tally at the motion target with no saved candidate or reply. The
indexed machine supplies the view certificate, and a containing evaluator handles requests. -/
noncomputable def tallyProc :
    RawProc encP (encRequest κ ι encK encI) (encAnswer encK) (encAnswer encK) :=
  Tour.Control.rawProc (fun p => (tour (motion p) (place p) (readAt p)).toControl)
    (fun p => Legal (motion p) (place p) (P p)) cap (tallyStart cap target)
    (tallyStart_inSpace (encI := encI) hcap htarget) hview

/-- Use a tour frame as the local state of the score tally. -/
noncomputable def tallyState (f : Tour.Frame (Node κ) (Candidate ι)) :
    (tallyProc motion readAt place cap P target hcap htarget hview).Z :=
  f

/-- The composed tally saturates at the cap and restores the rounded word and target
cursor. The termination certificate applies to the actual motion sink. -/
theorem tallyProc_runsTo {p : Par} {Q : S → Prop} {motionReply : φ → S → β × S}
    {h W word : ℕ} {y : S}
    (hs : (motion p).Sound (P p) Q) (ho : (motion p).Oracle (P p) Q motionReply)
    (hp : P p (target p)) (hy : Q y) (hb : (motion p).Below h (y, target p))
    (hz : (motion p).step (y, target p) = none)
    (hframe : ∀ f, (tour (motion p) (place p) (readAt p)).toControl.Legal
      (Legal (motion p) (place p) (P p)) (cap p) f → (encFrame encK encI f).length ≤ W) :
    let proc := tallyProc motion readAt place cap P target hcap htarget hview
    let scored := tour (motion p) (place p) (readAt p)
    proc.RunsTo p (reply (motion p) (place p) (readAt p) motionReply)
      (proc.start p, none) (word, y)
      (some (.inl (min (cap p) (scored.marks true (h + (2 * (place p + 5) + 2))
        ((word, y), .motion (target p))).length)), (word, y)) := by
  have hh := below_motion (motion p) (place p) (readAt p) (q := word) hb
  have hstop : (tour (motion p) (place p) (readAt p)).step
      ((word, y), .motion (target p)) = none := by simp [tour, step, hz]
  have hrun := Tour.Oracle.runsTo_tally
    (tour := fun u => tour (motion u) (place u) (readAt u))
    (P := fun u => Legal (motion u) (place u) (P u)) (Q := fun s : ℕ × S => Q s.2)
    (hstart := tallyStart_inSpace (encI := encI) hcap htarget) (hview := hview)
    (oracle (motion p) (place p) (readAt p) ho) hframe
    (sound (motion p) (place p) (readAt p) hs) (show Legal (motion p) (place p) (P p)
      (.motion (target p)) from hp) (show Q ((word, y) : ℕ × S).2 from hy) hh hstop none
  exact hrun

end Tally

namespace RoutedTally

open Turing.MultiTapeTM.ComputableInSpace
open Cslib.Encoding (encSigma length_encSigma)

variable {α Par S κ ι φ β : Type} {encA : α ↪ List Bool} {encP : Par ↪ List Bool}
  {encS : S ↪ List Bool} {encK : κ ↪ List Bool} {encI : ι ↪ List Bool}

/-- The tally entry, a replay marker, a tour request, or a tag-only probe callback.
The left branch is empty at tally entry. A precision in that position is a replay marker. -/
abbrev Call (κ ι : Type) := Option ℕ ⊕ (Request κ ι ⊕ ProbeRequest)

/-- Tag the tally entry or binary replay precision separately from score and probe requests. -/
noncomputable abbrev encCall (encK : κ ↪ List Bool) (encI : ι ↪ List Bool) :
    Call κ ι ↪ List Bool :=
  encSum (encOption encNat) (encSum (encRequest κ ι encK encI) (encFinite ProbeRequest))

/-- The left-tagged tour answer or the right-tagged probe reply. -/
noncomputable abbrev encReply (encK : κ ↪ List Bool) :=
  encSum (encAnswer encK) encProbeReply

/-- The framed tour parameters followed by the score request selected for a probe. -/
noncomputable abbrev encParams (encP : Par ↪ List Bool) (encK : κ ↪ List Bool)
    (encI : ι ↪ List Bool) :=
  encPair encP (encRequest κ ι encK encI)

/-- Recover the pending score request from the suspended probe's entry. -/
@[expose] def scoreRequest : Call κ ι → Request κ ι
  | .inr (.inl q) => q
  | _ => .nop

/-- Recover a probe request in space linear in its encoded entry. -/
theorem scoreRequest_inSpace :
    ComputableInSpace (scoreRequest (κ := κ) (ι := ι)) (encCall encK encI)
      (encRequest κ ι encK encI) fun q => (encCall encK encI q).length :=
  (sumElim (encA := encOption encNat) (budget_const (Request.nop : Request κ ι))
    (sumElim (encB := encFinite ProbeRequest)
      (budget_id (enc := encRequest κ ι encK encI) (.refl _))
      (budget_const Request.nop))).of_enc_eq fun q => by rcases q with u | q | tag <;> rfl

private def kind : Call κ ι → Option Bool
  | .inl none => some false
  | .inl (some _) => none
  | .inr (.inl q) => if usesProbe q then some true else none
  | .inr (.inr _) => none

private theorem kind_inSpace :
    ComputableInSpace (kind (κ := κ) (ι := ι)) (encCall encK encI) (encOption (encFinite Bool))
      fun q => (encCall encK encI q).length :=
  (sumElim (encE := encOption (encFinite Bool))
    (optionElim (encA := encNat) (some false) (budget_const none))
    (sumElim (encB := encFinite ProbeRequest)
      (budget_ite (budget_boolOr
        (budget_optionIsSome (forwardReadData_inSpace (encK := encK) (encI := encI)))
        (budget_optionIsSome (inverseReadData_inSpace (encK := encK) (encI := encI))))
        (budget_const (some true)) (budget_const none)) (budget_const none))).of_enc_eq
          fun q => by rcases q with (_ | _) | q | tag <;> rfl

private def tourReply (x : Answer κ ⊕ (Bool ⊕ Dig)) : Option (Answer κ) :=
  x.elim some (fun _ => none)

private def probeReply (x : Answer κ ⊕ (Bool ⊕ Dig)) : Option (Bool ⊕ Dig) :=
  x.elim (fun _ => none) some

private noncomputable def tallyController
    (k : RawProc encP (encRequest κ ι encK encI) (encAnswer encK) (encAnswer encK)) :
    RawProc (encParams encP encK encI) (encCall encK encI) (encReply encK) (encReply encK) :=
  let lifted := (k.comap Prod.fst (fst encP (encRequest κ ι encK encI))).mapAnswers
    tourReply Sum.inl
    (sumElim (budget_optionSome (budget_id (.refl _))) (budget_const none))
    (budget_sumInl (budget_id (.refl _)))
  lifted.mapAsk (fun x => .inr (.inl x.2))
    (budget_sumInr (budget_sumInl (snd _ _)))

-- The finite probe phase is shared with the inverse-only run. A local reply at the
-- guard can finish a forward step, including clipping, before a digit is requested.
private noncomputable def probeController :
    RawProc (encParams encP encK encI) (encCall encK encI) (encReply encK) (encReply encK) :=
  let k := inverseProbe (encK := encK) (encI := encI)
  let lifted : RawProc (encParams encP encK encI) (encFinite ProbeRequest)
      (encReply encK) (encReply encK) :=
    (k.raw.comap Prod.snd (snd encP (encRequest κ ι encK encI))).mapAnswers
    probeReply Sum.inl
    (sumElim (budget_const none) (budget_optionSome (budget_id (.refl _))))
    (budget_sumInl (budget_id (.refl _)))
  let base : RawProc (encParams encP encK encI) (encCall encK encI)
      (encReply encK) (encReply encK) :=
    lifted.mapAsk (fun x => .inr (.inr x.2)) (budget_sumInr (budget_sumInr (snd _ _)))
  { base with
    view := fun x => match x.2.2 with
      | some (.inl result) => .inr (.inl result)
      | _ => base.view x
    view_space := by
      let ei := encProcViewInput (encParams encP encK encI) base.enc (encReply encK)
      have reply : ComputableInSpace (fun x => x.2.2) ei (encOption (encReply encK))
          fun x => (ei x).length :=
        (snd (encParams encP encK encI) (encPair base.enc (encOption (encReply encK)))).snd'
      have pick := budget_comp_linear
        (optionElim none
          (sumElim (budget_optionSome (budget_id (enc := encAnswer encK) (.refl _)))
            (budget_const none))) reply
      have finish := budget_sumInr (encB := encPair base.enc (encCall encK encI))
        (budget_sumInl (encC := encProbeReply) (snd ei (encAnswer encK)))
      have done := optionElimSnd base.view_space finish
      refine (budget_comp_linear done
        (budget_prod (budget_id (enc := ei) (.refl _)) pick)).of_enc_eq ?_
      rintro ⟨params, phase, result⟩
      rcases result with _ | (_ | _) <;> rfl }

private noncomputable def controller
    (k : RawProc encP (encRequest κ ι encK encI) (encAnswer encK) (encAnswer encK)) :
    Bool → RawProc (encParams encP encK encI) (encCall encK encI) (encReply encK) (encReply encK)
  | false => tallyController k
  | true => probeController

variable (motion : Par → Tour S κ ι φ β) (place : Par → ℕ)
  (readAt : Par → κ → S → ℕ → Dig)
  (other : Par → Request κ ι → (ℕ × S) → Answer κ × (ℕ × S))

/-- The encoded parameters, origin, binary relative offset and cursor for the digit reader. -/
abbrev encDigitInput (encP : Par ↪ List Bool) (encK : κ ↪ List Bool)
    (encS : S ↪ List Bool) :=
  encPair encP (encPair (encPair encK encNat) encS)

/-- The encoded parameters, score request and shared state for the other leaves. -/
noncomputable abbrev encOtherInput (encP : Par ↪ List Bool) (encK : κ ↪ List Bool)
    (encI : ι ↪ List Bool) (encS : S ↪ List Bool) :=
  encPair encP (encPair (encRequest κ ι encK encI) (encPair encNat encS))

private def probeOffset (place : Par → ℕ) (p : Par) (waiting : Request κ ι) (word : ℕ) :=
  if isForwardRead waiting then digitOffset (place p) waiting word
  else inverseProbeOffset (place p) waiting word

private theorem probeOffset_eq_digitOffset (place : Par → ℕ) (p : Par)
    (q : Request κ ι) (word : ℕ) (hq : usesProbe q) :
    probeOffset place p q word = digitOffset (place p) q word := by
  unfold probeOffset
  by_cases hf : isForwardRead q
  · rw [ite_eq_left hf]
  · have hi : isInverseRead q := by
      simpa [usesProbe, Bool.eq_false_iff.mpr hf] using hq
    rw [ite_eq_right hf]
    obtain ⟨a, i, w, d, rfl⟩ := isInverseRead_iff.mp hi
    exact (digitOffset_pending (place p) a i w d word).symm

private def callback (p : Par) (waiting : Request κ ι) (tag : ProbeRequest)
    (s : ℕ × S) : Bool ⊕ Dig :=
  let offset := probeOffset place p waiting s.1
  match tag with
  | .guard => .inl offset.isSome
  | .digit => offset.elim (.inl false) fun (origin, i) =>
    .inr (readAt p origin s.2 (place p + 4 - i))

/-- The guard invokes the local interpreter for a forward step with no digit. In
particular, clipping updates the shared word and returns the completed score node.
The digit callback itself always restores the shared registers. -/
def scoreProbeCallback (p : Par) (waiting : Request κ ι) (tag : ProbeRequest)
    (s : ℕ × S) : (Answer κ ⊕ (Bool ⊕ Dig)) × (ℕ × S) :=
  match tag with
  | .guard =>
    if isForwardRead waiting && (probeOffset place p waiting s.1).isNone then
      (other p waiting s).map Sum.inl id
    else (.inr (callback place readAt p waiting tag s), s)
  | .digit => (.inr (callback place readAt p waiting tag s), s)

/-- A nonforward request retains the original inverse-probe callback behavior. -/
theorem scoreProbeCallback_inverse (p : Par) (q : Request κ ι) (tag : ProbeRequest)
    (s : ℕ × S) (h : isForwardRead q = false) :
    scoreProbeCallback place readAt other p q tag s =
      (inverseProbeCallback (place p) q (readAt p) tag s).map Sum.inr id := by
  cases tag <;> simp [scoreProbeCallback, callback, probeOffset, h, inverseProbeCallback]

private def leafReply (p : Par) (waiting : Request κ ι) (q : Call κ ι) (s : ℕ × S) :
    (Answer κ ⊕ (Bool ⊕ Dig)) × (ℕ × S) :=
  match q with
  | .inl _ => (.inl none, s)
  | .inr (.inl q) => ((other p q s).map Sum.inl id)
  | .inr (.inr tag) => scoreProbeCallback place readAt other p waiting tag s

variable {motion place readAt other}
variable
  (hplace : ComputableInSpace place encP encNat fun p => (encP p).length)
  (hdigit : ComputableInSpace (fun x => readAt x.1 x.2.1.1 x.2.2 (place x.1 + 4 - x.2.1.2))
    (encDigitInput encP encK encS) (encFinite Dig) fun x => (encDigitInput encP encK encS x).length)
  (hother : ComputableInSpace (fun x => other x.1 x.2.1 x.2.2)
    (encOtherInput encP encK encI encS) (encPair (encAnswer encK) (encPair encNat encS))
    fun x => (encOtherInput encP encK encI encS x).length)

include hplace in
private theorem offset_inSpace :
    ComputableInSpace (fun (p, q, s) => probeOffset place p q s.1)
      (encOtherInput encP encK encI encS) (encOption (encPair encK encNat))
      fun x => (encOtherInput encP encK encI encS x).length := by
  let eq := encRequest κ ι encK encI
  let es := encPair encNat encS
  have hp := fst encP (encPair eq es)
  have hx := snd encP (encPair eq es)
  have q := budget_prod (budget_comp_linear hplace hp) (budget_prod hx.fst' hx.snd'.fst')
  have forward := budget_optionIsSome (budget_comp_linear forwardReadData_inSpace hx.fst')
  exact budget_ite forward (budget_comp_linear digitOffset_inSpace q)
    (budget_comp_linear inverseProbeOffset_inSpace q)

include hplace hdigit in
private theorem callback_inSpace :
    ComputableInSpace (fun ((p, waiting, s), tag) => callback place readAt p waiting tag s)
      (encPair (encOtherInput encP encK encI encS) (encFinite ProbeRequest))
      encProbeReply
      fun x =>
        (encPair (encOtherInput encP encK encI encS) (encFinite ProbeRequest) x).length := by
  let e := encOtherInput encP encK encI encS
  let et := encFinite ProbeRequest
  let ed := encPair encK encNat
  have hx := fst e et
  have hoff := offset_inSpace (encS := encS) (encK := encK) (encI := encI) hplace
  apply finite_cases (branch := fun tag x =>
    callback place readAt x.1.1 x.1.2.1 tag x.1.2.2) (snd e et)
  intro tag
  cases tag with
  | guard =>
    exact budget_sumInl (budget_optionIsSome (budget_comp_linear hoff hx))
  | digit =>
    have hbase := fst (encPair encP encS) ed
    have hread := budget_comp_linear hdigit
      (budget_prod hbase.fst' (budget_prod (snd (encPair encP encS) ed) hbase.snd'))
    have h := budget_comp_linear
      (optionElimSnd (encE := encProbeReply)
        (budget_const (.inl false)) (budget_sumInr hread))
      (budget_prod (budget_prod hx.fst' hx.snd'.snd'.snd') (budget_comp_linear hoff hx))
    refine h.of_enc_eq ?_
    rintro ⟨⟨p, q, s⟩, tag⟩
    cases he : probeOffset place p q s.1 with
    | none => simp [callback, he]
    | some data => rcases data with ⟨origin, i⟩; simp [callback, he]

include hplace hdigit hother in
private theorem scoreProbeCallback_inSpace :
    let input := encPair (encOtherInput encP encK encI encS) (encFinite ProbeRequest)
    ComputableInSpace (fun ((p, waiting, s), tag) => scoreProbeCallback place readAt other
      p waiting tag s) input (encPair (encReply encK) (encPair encNat encS))
      fun x => (input x).length := by
  intro input
  let e := encOtherInput encP encK encI encS
  let et := encFinite ProbeRequest
  have data := fst e et
  have plain := budget_prod (budget_sumInr (encB := encAnswer encK)
    (callback_inSpace hplace hdigit)) data.snd'.snd'
  have localReply := budget_comp_linear hother data
  have finish := budget_prod (budget_sumInl (encC := encProbeReply) localReply.fst')
    localReply.snd'
  have isGuard := budget_comp_linear
    (of_finite (encIn := et) (encB := encBool) (fun tag => match tag with
      | ProbeRequest.guard => true
      | .digit => false)) (snd e et)
  have isForward := budget_optionIsSome (budget_comp_linear forwardReadData_inSpace data.snd'.fst')
  have noDigit := budget_boolNot (budget_optionIsSome (budget_comp_linear
    (offset_inSpace hplace) data))
  refine (budget_ite (budget_boolAnd isGuard (budget_boolAnd isForward noDigit)) finish plain)
    |>.of_enc_eq ?_
  rintro ⟨⟨p, q, s⟩, tag⟩
  cases tag with
  | guard =>
    cases hf : forwardReadData q <;> cases hd : probeOffset place p q s.1 <;>
      simp [scoreProbeCallback, isForwardRead, hf, hd]
  | digit => rfl

include hplace hdigit hother in
private theorem leafReply_inSpace :
    ComputableInSpace
      (fun ((p, waiting, s), q) => leafReply place readAt other p waiting q s)
      (encPair (encOtherInput encP encK encI encS) (encCall encK encI))
      (encPair (encReply encK) (encPair encNat encS))
      fun x => (encPair (encOtherInput encP encK encI encS) (encCall encK encI) x).length := by
  let e := encOtherInput encP encK encI encS
  let eq := encRequest κ ι encK encI
  have hx := fst e eq
  have hfallback := budget_comp_linear hother
    (budget_prod hx.fst' (budget_prod (snd e eq) hx.snd'.snd'))
  have h := sumElimSnd (budget_prod (budget_const (.inl none)) (fst e (encOption encNat)).snd'.snd')
    (sumElimSnd (budget_prod (budget_sumInl hfallback.fst') hfallback.snd')
      (scoreProbeCallback_inSpace hplace hdigit hother))
  exact h.of_enc_eq fun ⟨⟨p, waiting, s⟩, q⟩ => by
    rcases q with u | q | tag <;> rfl

private def marker : Call κ ι → Option ℕ
  | .inl t => t
  | .inr _ => none

private theorem marker_space :
    ComputableInSpace (marker (κ := κ) (ι := ι)) (encCall encK encI) (encOption encNat)
      fun q => (encCall encK encI q).length :=
  (sumElim (budget_id (enc := encOption encNat) (.refl _)) (budget_const none)).of_enc_eq
    fun q => by cases q <;> rfl

/-- Select the nearest precision marker in the replayed request history. Tally entries and
inverse-probe requests leave the scope in force. -/
def replayPrecision {Z : Type} (waiting : List (Call κ ι × Z)) : Option ℕ :=
  waiting.foldr (fun frame tail => (marker frame.1).elim tail some) none

/-- The nearest marker determines the replayed precision. -/
theorem replayPrecision_cons_marker {Z : Type} (t : ℕ) (z : Z)
    (waiting : List (Call κ ι × Z)) :
    replayPrecision ((.inl (some t), z) :: waiting) = some t := by
  rfl

/-- A tally entry inherits the current precision. -/
theorem replayPrecision_cons_tally {Z : Type} (z : Z)
    (waiting : List (Call κ ι × Z)) :
    replayPrecision ((.inl none, z) :: waiting) = replayPrecision waiting := by
  rfl

/-- An inverse request inherits the current precision. -/
theorem replayPrecision_cons_query {Z : Type} (q : Request κ ι) (z : Z)
    (waiting : List (Call κ ι × Z)) :
    replayPrecision ((.inr (.inl q), z) :: waiting) = replayPrecision waiting := by
  rfl

/-- A prefix containing only ordinary calls leaves the precision of the older history in force. -/
theorem replayPrecision_append_of_no_marker {Z : Type}
    (waiting older : List (Call κ ι × Z))
    (h : ∀ frame ∈ waiting, ∀ t, frame.1 ≠ .inl (some t)) :
    replayPrecision (waiting ++ older) = replayPrecision older := by
  induction waiting with
  | nil => rfl
  | cons frame waiting ih =>
    have tail := ih fun f hf => h f (List.mem_cons_of_mem _ hf)
    rcases frame with ⟨(_ | t) | q, z⟩
    · exact tail
    · exact (h _ List.mem_cons_self t rfl).elim
    · exact tail

/-- Selecting a precision uses only linear space in the encoded request history. -/
theorem replayPrecision_space {Z : Type} (encZ : Z ↪ List Bool) :
    let ef := encPair (encCall encK encI) encZ
    ComputableInSpace (replayPrecision (Z := Z)) (encList ef) (encOption encNat)
      fun s => (encList ef s).length := by
  intro ef
  let eo := encOption encNat
  have hm := budget_comp_linear marker_space (fst (encCall encK encI) encZ)
  obtain ⟨C, hC⟩ := hm.length_le
  have step := budget_comp_linear (optionElimSnd (budget_id (enc := eo) (.refl _))
    (budget_optionSome (snd eo encNat)))
    (budget_prod (fst eo ef) (budget_comp_linear hm (snd eo ef)))
  apply budget_foldr step (C := C) ?_ (budget_id (.refl _)) (budget_const none)
  intro f tail
  have size := hC f
  change (eo (marker f.1)).length ≤ C * ((ef f).length + 1) at size
  change (eo ((marker f.1).elim tail some)).length ≤ (eo tail).length + _
  cases h : marker f.1 with
  | none => exact Nat.le_add_right ..
  | some t =>
    rw [h] at size
    exact size.trans (Nat.le_add_left ..)


/-- Frame the input's default parameters before the optional binary replay precision. -/
abbrev encPrecisionSelection (encP : Par ↪ List Bool) := encPair encP (encOption encNat)

variable (init : α → Par)
  (hinit : ComputableInSpace init encA encP fun a => Nat.log2 (encA a).length)

/-- Reconstruct the same tour parameters for the tally, inverse probe and digit callback.
The closest replay marker supplies the precision override. The immediate caller independently
supplies the inverse request. -/
noncomputable def systemWithReplay
    (select : Par × Option ℕ → Par)
    (hselect : ComputableInSpace select (encPrecisionSelection encP) encP
      fun x => (encPrecisionSelection encP x).length)
    (tally : RawProc encP (encRequest κ ι encK encI) (encAnswer encK) (encAnswer encK)) :
    ProcSystem encA (encParams encP encK encI) (encCall encK encI) (encReply encK)
      (encPair encNat encS) where
  κ := Bool
  finite := inferInstance
  kind := kind
  proc := controller tally
  par := fun ((active, waiting), a) =>
    (select (init a, replayPrecision waiting), scoreRequest active)
  leaf := fun (((active, waiting), registers), a) =>
    let (caller, _) := waiting.headD (.inl none, none)
    leafReply place readAt other (select (init a, replayPrecision waiting))
      (scoreRequest caller) active registers
  kind_space := kind_inSpace
  par_space := by
    let eq := encCall encK encI
    let ef := encPair eq (encOption (encSigma (encFinite Bool) fun k => (controller tally k).enc))
    let er := encPair eq (encList ef)
    have hcover : CoversContext er encA _ := .refl _
    have regs := budget_registers hcover
    have base := budget_ofInput hinit hcover (.of_le fun _ => Nat.le_add_left _ _)
    have scope := budget_comp_linear (replayPrecision_space _) regs.snd'
    have hp := budget_comp_linear hselect (budget_prod base scope)
    exact budget_prod hp (budget_comp_linear scoreRequest_inSpace regs.fst')
  leaf_space := by
    let eq := encCall encK encI
    let ef := encPair eq (encOption (encSigma (encFinite Bool) fun k => (controller tally k).enc))
    let er := encPair (encPair eq (encList ef)) (encPair encNat encS)
    have hcover : CoversContext er encA _ := .refl _
    have regs := budget_registers hcover
    have base := budget_ofInput hinit hcover (.of_le fun _ => Nat.le_add_left _ _)
    have scope := budget_comp_linear (replayPrecision_space _) regs.fst'.snd'
    have hp := budget_comp_linear hselect (budget_prod base scope)
    have hq := budget_comp_linear scoreRequest_inSpace
      (budget_headD (.inl none, none) regs.fst'.snd').fst'
    exact budget_comp_linear (leafReply_inSpace hplace hdigit hother)
      (budget_prod (budget_prod hp (budget_prod hq regs.snd')) regs.fst'.fst')


/-- Suspend a tally at its raw frame without discarding the replay selector. -/
noncomputable def tallyFrameWithReplay
    (select : Par × Option ℕ → Par)
    (hselect : ComputableInSpace select (encPrecisionSelection encP) encP
      fun x => (encPrecisionSelection encP x).length)
    (tally : RawProc encP (encRequest κ ι encK encI) (encAnswer encK) (encAnswer encK))
    (z : tally.Z) :
    (systemWithReplay hplace hdigit hother init hinit select hselect tally).Frame :=
  (.inl none, some ⟨false, z⟩)

/-- Suspend an inverse probe at its incoming request and phase under precision replay. -/
noncomputable def probeFrameWithReplay
    (select : Par × Option ℕ → Par)
    (hselect : ComputableInSpace select (encPrecisionSelection encP) encP
      fun x => (encPrecisionSelection encP x).length)
    (tally : RawProc encP (encRequest κ ι encK encI) (encAnswer encK) (encAnswer encK))
    (q : Request κ ι) (phase : Bool) :
    (systemWithReplay hplace hdigit hother init hinit select hselect tally).Frame :=
  (.inr (.inl q), some ⟨true, phase⟩)

/-- The dispatcher selects the same replayed precision for each active tour controller. -/
theorem systemWithReplay_parameters
    (select : Par × Option ℕ → Par)
    (hselect : ComputableInSpace select (encPrecisionSelection encP) encP
      fun x => (encPrecisionSelection encP x).length)
    (tally : RawProc encP (encRequest κ ι encK encI) (encAnswer encK) (encAnswer encK))
    (active : Call κ ι) (a : α) :
    let sys := systemWithReplay hplace hdigit hother init hinit select hselect tally
    ∀ waiting : List sys.Frame,
      sys.par ((active, waiting), a) =
        (select (init a, replayPrecision waiting), scoreRequest active) := by
  intro sys waiting
  rfl

/-- The probe leaves use the replayed precision and the immediate caller's request. -/
theorem systemWithReplay_score_probe_leaf
    (select : Par × Option ℕ → Par)
    (hselect : ComputableInSpace select (encPrecisionSelection encP) encP
      fun x => (encPrecisionSelection encP x).length)
    (tally : RawProc encP (encRequest κ ι encK encI) (encAnswer encK) (encAnswer encK))
    (tag : ProbeRequest) (q : Request κ ι) (a : α) (s : ℕ × S) :
    let sys := systemWithReplay hplace hdigit hother init hinit select hselect tally
    ∀ (waiting : List sys.Frame) (saved : Option (Σ k, (sys.proc k).Z)),
      sys.leaf ((((.inr (.inr tag), (.inr (.inl q), saved) :: waiting), s), a)) =
        let p := select (init a, replayPrecision waiting)
        scoreProbeCallback place readAt other p q tag s := by
  intro sys waiting saved
  rfl

/-- The inverse probe leaves use the replayed precision and the immediate caller's request. -/
theorem systemWithReplay_probe_leaf
    (select : Par × Option ℕ → Par)
    (hselect : ComputableInSpace select (encPrecisionSelection encP) encP
      fun x => (encPrecisionSelection encP x).length)
    (tally : RawProc encP (encRequest κ ι encK encI) (encAnswer encK) (encAnswer encK))
    (tag : ProbeRequest) (q : Request κ ι) (a : α) (s : ℕ × S)
    (hforward : isForwardRead q = false) :
    let sys := systemWithReplay hplace hdigit hother init hinit select hselect tally
    ∀ (waiting : List sys.Frame) (saved : Option (Σ k, (sys.proc k).Z)),
      sys.leaf ((((.inr (.inr tag), (.inr (.inl q), saved) :: waiting), s), a)) =
        let p := select (init a, replayPrecision waiting)
        (inverseProbeCallback (place p) q (readAt p) tag s).map Sum.inr id := by
  intro sys waiting saved
  rw [systemWithReplay_score_probe_leaf]
  exact scoreProbeCallback_inverse place readAt other _ q tag s hforward

/-- Compose a score tally with its guarded reads at the precision obtained from the
read-only input. The immediate caller supplies the score request. -/
noncomputable def system
    (tally : RawProc encP (encRequest κ ι encK encI) (encAnswer encK) (encAnswer encK)) :
    ProcSystem encA (encParams encP encK encI) (encCall encK encI) (encReply encK)
      (encPair encNat encS) :=
  systemWithReplay hplace hdigit hother init hinit Prod.fst (fst encP (encOption encNat)) tally

variable {init}
  (tally : RawProc encP (encRequest κ ι encK encI) (encAnswer encK) (encAnswer encK))

local notation "sys" => system hplace hdigit hother init hinit tally

/-- Suspend the tally at the indicated tour frame. -/
noncomputable def tallyFrame (z : tally.Z) : (sys).Frame :=
  tallyFrameWithReplay hplace hdigit hother init hinit Prod.fst (fst encP (encOption encNat))
    tally z

/-- Suspend the inverse probe with its incoming request and one phase bit. -/
noncomputable def probeFrame (q : Request κ ι) (phase : Bool) : (sys).Frame :=
  probeFrameWithReplay hplace hdigit hother init hinit Prod.fst (fst encP (encOption encNat))
    tally q phase

local notation "savedTally" => tallyFrame hplace hdigit hother hinit tally
local notation "savedProbe" => probeFrame hplace hdigit hother hinit tally

private theorem length_tally_frame (z : tally.Z) :
    ((sys).encFrame (savedTally z)).length + 1 ≤ (tally.enc z).length + 8 := by
  have hk := length_encFinite_lt false
  rw [Nat.card_eq_fintype_card, Fintype.card_bool] at hk
  have hf : ((sys).encFrame (savedTally z)).length =
      2 * 1 + 2 * (encFinite Bool false).length + (tally.enc z).length + 3 :=
    (sys).length_encFrame_some (.inl none) false z
  omega

private theorem probe_frame_charge (q : Request κ ι) (z : Bool) :
    ((sys).encFrame (savedProbe q z)).length + 1 =
      2 * (encCall encK encI (.inr (.inl q))).length + 2 * (encFinite Bool true).length + 5 := by
  have hf : ((sys).encFrame (savedProbe q z)).length =
      2 * (encCall encK encI (.inr (.inl q))).length +
        2 * (encFinite Bool true).length + (encBool z).length + 3 :=
    (sys).length_encFrame_some (.inr (.inl q)) true z
  have hz : (encBool z).length = 1 := by cases z <;> rfl
  omega

/-- Each suspended probe charges twice the length of its incoming request and at most
seven more bits for its kind, delimiters, phase and stack accounting. -/
theorem probe_charge (q : Request κ ι) (z : Bool) :
    ((sys).encFrame (savedProbe q z)).length + 1 ≤
      2 * (encCall encK encI (.inr (.inl q))).length + 7 := by
  rw [probe_frame_charge]
  have hk := length_encFinite_lt true
  rw [Nat.card_eq_fintype_card, Fintype.card_bool] at hk
  omega


/-- The procedure kind used for a pending inverse-read request. -/
noncomputable def probeKind : (sys).κ := true

/-- Dispatch a pending inverse read to the probe. -/
theorem system_probe_kind (origin : κ) (i w : ℕ) (d : Dig) :
    (sys).kind (.inr (.inl (.pre (.score origin (.pending i w d)) (.score .read)))) =
      some (probeKind hplace hdigit hother hinit tally) := by
  unfold system systemWithReplay probeKind kind
  rfl

/-- A probe reads its request from the current frame and the precision parameters
from the read-only input. -/
theorem system_probe_parameters (q : Request κ ι) (waiting : List (sys).Frame) (a : α) :
    (sys).par ((.inr (.inl q), waiting), a) = (init a, q) := by
  unfold system
  rfl

/-- The guard is a leaf. It reconstructs the pending request from its immediate
caller and reports whether the live state permits the read. -/
theorem system_guard_leaf (q : Request κ ι) (waiting : List (sys).Frame)
    (saved : Option (Σ k, ((sys).proc k).Z)) (a : α) (s : ℕ × S)
    (hforward : isForwardRead q = false) :
    (sys).kind (.inr (.inr .guard)) = none ∧
      (sys).leaf ((((.inr (.inr .guard), (.inr (.inl q), saved) :: waiting), s), a)) =
        (.inr (.inl (inverseProbeOffset (place (init a)) q s.1).isSome), s) := by
  constructor
  · rfl
  · exact systemWithReplay_probe_leaf hplace hdigit hother init hinit Prod.fst
      (fst encP (encOption encNat)) tally .guard q a s hforward waiting saved

/-- A saved probe requests either the live guard or the digit, with the same
encoded frame allowance in both phases. -/
theorem system_probe_saves (p : Par) (q : Request κ ι) :
    let k := probeKind hplace hdigit hother hinit tally
    ∀ {z : ((sys).proc k).Z} {req : Call κ ι},
      ((sys).proc k).Saves (p, q) z req →
      ∃ tag : ProbeRequest, req = .inr (.inr tag) ∧
        ((sys).encFrame (.inr (.inl q), some ⟨k, z⟩)).length + 1 ≤
          2 * (encCall encK encI (.inr (.inl q))).length + 7 := by
  intro k z req hs
  obtain ⟨tag, _, rfl⟩ := hs
  exact ⟨tag, rfl, probe_charge hplace hdigit hother hinit tally q z⟩

/-- Lift the raw inverse probe run into the tally dispatcher. The guard and
digit callbacks use the caller's routed oracle. -/
theorem system_probe_runsTo (p : Par) (q : Request κ ι) (s : ℕ × S)
    (out : Answer κ × (ℕ × S))
    (oracle : ProbeRequest → ℕ × S → (Bool ⊕ Dig) × (ℕ × S))
    (routed : Call κ ι → ℕ × S → (Answer κ ⊕ (Bool ⊕ Dig)) × (ℕ × S))
    (hroute : ∀ tag live, routed (.inr (.inr tag)) live = (oracle tag live).map Sum.inr id) :
    let source := inverseProbe (encK := encK) (encI := encI)
    let target := (sys).proc (probeKind hplace hdigit hother hinit tally)
    source.raw.RunsTo q oracle (source.start q, none) s out →
    target.RunsTo (p, q) routed (target.start (p, q), none) s (out.map Sum.inl id) := by
  intro source target h
  have view (c : Bool × Option (Bool ⊕ Dig)) :
      target.view ((p, q), c.1, c.2.map Sum.inr) =
        (source.raw.view (q, c)).map (Prod.map id fun t => .inr (.inr t)) Sum.inl := by
    rcases c with ⟨phase, answer⟩
    have compose (u : (Bool × ProbeRequest) ⊕ Answer κ) :
        (u.map id (Sum.inl : Answer κ → Answer κ ⊕ (Bool ⊕ Dig))).map
          (Prod.map id (fun t => (.inr (.inr t) : Call κ ι))) id =
          u.map (Prod.map id fun t => .inr (.inr t)) Sum.inl := by
      cases u <;> rfl
    cases answer with
    | none => exact compose _
    | some b => exact compose _
  have lift {c : Bool × Option (Bool ⊕ Dig)} {live : ℕ × S} {out} :
      source.raw.RunsTo q oracle c live out →
      target.RunsTo (p, q) routed (c.1, c.2.map Sum.inr) live (out.map Sum.inl id) := by
    intro run
    refine RawProc.RunsTo.rec (k := source.raw) (x := q) (oracle := oracle)
      (motive := fun c live out _ =>
        target.RunsTo (p, q) routed (c.1, c.2.map Sum.inr) live (out.map Sum.inl id))
      ?_ ?_ run
    · intro c live r hv
      exact .ret ((view c).trans (congrArg _ hv))
    · intro c live z tag out hv hs _ ih
      refine RawProc.RunsTo.ask (k := target) (z := z) (q := .inr (.inr tag)) ?_ ?_ ?_
      · exact (view c).trans (congrArg _ hv)
      · exact ⟨tag, hs, rfl⟩
      · rw [hroute]
        exact ih
  exact lift h

/-- Run the forward probe with the replayed score precision. An accepting guard
passes control to the restoring digit callback. Otherwise the guard supplies
the complete local result, which may have updated the word by clipping. -/
theorem system_forward_probe_runsTo (p : Par) (origin : κ) (i w : ℕ) (s : ℕ × S)
    (motionReply : φ → S → β × S)
    (oracle : Call κ ι → ℕ × S → (Answer κ ⊕ (Bool ⊕ Dig)) × (ℕ × S)) :
    let q : Request κ ι := .step (.score origin (.suffix i w))
    let result := reply (motion p) (place p) (readAt p) motionReply q s
    let offset := digitOffset (place p) q s.1
    let target := (sys).proc (probeKind hplace hdigit hother hinit tally)
    oracle (.inr (.inr .guard)) s =
      (if offset.isSome then (.inr (.inl true), s) else result.map Sum.inl id) →
    (∀ a j, offset = some (a, j) → oracle (.inr (.inr .digit)) s =
      (.inr (.inr (readAt p a s.2 (place p + 4 - j))), s)) →
    target.RunsTo (p, q) oracle (target.start (p, q), none) s (result.map Sum.inl id) := by
  intro q result offset target guard digit
  change probeController.RunsTo (p, q) oracle (false, none) s (result.map Sum.inl id)
  refine .ask (z := false) (q := .inr (.inr .guard)) rfl ⟨.guard, Or.inl ⟨rfl, rfl⟩, rfl⟩ ?_
  rw [guard]
  by_cases h : s.1 = 0 ∧ i < place p + 5 ∧ w < ScoreWordTour.sumCount i
  · have chosen : offset = some (origin, i) := by
      change digitOffset (place p) (.step (.score origin (.suffix i w)) : Request κ ι) s.1 = _
      rw [digitOffset_step_suffix, ite_eq_left h]
    simp only [chosen, Option.isSome_some, ite_true]
    refine RawProc.RunsTo.ask (z := true) (q := .inr (.inr .digit)) rfl
      ⟨.digit, Or.inr ⟨rfl, rfl⟩, rfl⟩ ?_
    rw [digit origin i chosen]
    have he := reply_forward_read (motion p) (place p) (readAt p) motionReply origin i w s chosen
    change result = _ at he
    rw [he]
    exact .ret rfl
  · have missing : offset = none := by
      change digitOffset (place p) (.step (.score origin (.suffix i w)) : Request κ ι) s.1 = _
      rw [digitOffset_step_suffix, ite_eq_right h]
    simp only [missing, Option.isSome_none, Bool.false_eq_true, ite_false]
    rcases result with ⟨answer, live⟩
    exact .ret rfl

/-- The procedure kind used for a tally entry. -/
noncomputable def tallyKind : (sys).κ := false

/-- Start the tally at the tally entry. -/
theorem system_tally_kind :
    (sys).kind (.inl none) = some (tallyKind hplace hdigit hother hinit tally) := by
  unfold system tallyKind
  rfl

/-- Dispatch score reads and forward clipping through the live guard. -/
theorem system_query_kind (q : Request κ ι) :
    (sys).kind (.inr (.inl q)) =
      if usesProbe q then some (probeKind hplace hdigit hother hinit tally) else none := by
  unfold system systemWithReplay probeKind kind
  rfl

/-- The original query dispatcher runs its supplied leaf for a routed tour request. -/
theorem system_query_leaf (q : Request κ ι) (waiting : List (sys).Frame) (a : α) (s : ℕ × S) :
    (sys).leaf ((((.inr (.inl q), waiting), s), a)) = (other (init a) q s).map Sum.inl id := by
  unfold system
  rfl

/-- The tally's initial parameters come from the read-only input. -/
theorem system_tally_parameters (waiting : List (sys).Frame) (a : α) :
    (sys).par ((.inl none, waiting), a) = (init a, .nop) := by
  unfold system
  rfl

/-- A suspended tally issues a tour request and keeps the original local frame. -/
theorem system_tally_saves (p : Par) :
    let k := tallyKind hplace hdigit hother hinit tally
    ∀ {z : ((sys).proc k).Z} {req : Call κ ι},
      ((sys).proc k).Saves (p, .nop) z req →
      ∃ source frame, req = .inr (.inl source) ∧ tally.Saves p frame source ∧
        ((.inl none, some ⟨k, z⟩) : (sys).Frame) = savedTally frame := by
  intro k z req hs
  obtain ⟨source, hsource, rfl⟩ := hs
  exact ⟨source, z, rfl, hsource, rfl⟩

/-- Lift the raw tally run into the dispatcher, with a caller-provided oracle
for tour queries. -/
theorem system_tally_runsTo (p : Par) (s : ℕ × S) (out : Answer κ × (ℕ × S))
    (oracle : Request κ ι → ℕ × S → Answer κ × (ℕ × S))
    (routed : Call κ ι → ℕ × S → (Answer κ ⊕ (Bool ⊕ Dig)) × (ℕ × S))
    (hroute : ∀ q live, routed (.inr (.inl q)) live = (oracle q live).map Sum.inl id) :
    let target := (sys).proc (tallyKind hplace hdigit hother hinit tally)
    tally.RunsTo p oracle (tally.start p, none) s out →
    target.RunsTo (p, .nop) routed (target.start (p, .nop), none) s
      (out.map Sum.inl id) := by
  intro target h
  change (tallyController tally).RunsTo (p, .nop) routed (tally.start p, none) s _
  unfold tallyController
  refine RawProc.RunsTo.mapAsk _ ?_
  apply RawProc.RunsTo.mapAnswers
  · exact h.comap (fst encP (encRequest κ ι encK encI))
  · intro q state
    change tourReply (routed (.inr (.inl q)) state).1 = some (oracle q state).1 ∧ _
    rw [hroute]
    exact ⟨rfl, rfl⟩

/-- A direct digit callback with a nonzero live word returns a negative guard, under any
waiting stack. The rejection leaves the live word and cursor intact. -/
theorem digit_leaf_rejects {a : α} (l : List (sys).Frame) {word : ℕ} (s : S) (hw : word ≠ 0) :
    (sys).leaf (((.inr (.inr .digit), l), (word, s)), a) = (.inr (.inl false), (word, s)) := by
  let q := scoreRequest ((l.headD (.inl none, none)).1)
  have forward : digitOffset (place (init a)) q word = none := by
    cases h : digitOffset (place (init a)) q word with
    | none => rfl
    | some offset => rcases offset with ⟨k, i⟩; exact (hw (digitOffset_zero h)).elim
  have inverse := inverseProbeOffset_ne_zero (place (init a)) q hw
  change (Sum.inr (α := Answer κ) (callback place readAt (init a) q .digit (word, s)),
    (word, s)) = _
  simp [callback, probeOffset, forward, inverse]

/-- The guarded probe runs on the tally system's stack. Both callback requests are leaves
with fixed-size entry frames, and the only suspended frame is the encoded probe frame. -/
theorem probe_calls {a : α} {l : List (sys).Frame} {W : ℕ} (origin : κ) (i w : ℕ) (d : Dig)
    (s : ℕ × S) (motionReply : φ → S → β × S)
    (hstate : (encPair encNat encS s).length ≤ W)
    (hcallback : ∀ tag : ProbeRequest,
      ((sys).encFrame (.inr (.inr tag), none)).length ≤ W)
    (hprobe : let q : Request κ ι := .pre (.score origin (.pending i w d)) (.score .read)
      ∀ z : Bool, ((sys).encFrame (savedProbe q z)).length ≤ W) :
    let p := init a
    let q : Request κ ι := .pre (.score origin (.pending i w d)) (.score .read)
    let request : Call κ ι := .inr (.inl q)
    let result := reply (motion p) (place p) (readAt p) motionReply q s
    Calls (sys).body (sys).encFrame (encPair encNat encS) a W l (((request, none), none), s)
      (2 * (encCall encK encI request).length + 7) (.inl result.1, result.2) := by
  intro p q request result
  let k := inverseProbe (encK := encK) (encI := encI)
  let oracle := inverseProbeCallback (place p) q (readAt p)
  let routed (tag : Call κ ι) (state : ℕ × S) : (Answer κ ⊕ (Bool ⊕ Dig)) × (ℕ × S) :=
    match tag with
    | .inr (.inr r) => (Sum.inr (oracle r state).1, state)
    | _ => (Sum.inl none, state)
  have horig : k.raw.RunsTo q oracle (k.start q, none) s result := by
    refine (inverseProbe_runsTo (encK := encK) (encI := encI)
      (motion p) (place p) (readAt p) motionReply oracle origin i w d s rfl ?_).1
    intro b j hj
    change inverseProbeCallback (place p) q (readAt p) .digit s = _
    rw [inverseProbeCallback, hj]
    rfl
  have hr := system_probe_runsTo hplace hdigit hother hinit tally p q s result oracle routed
    (fun _ _ => rfl) horig
  have hentry : ((sys).encFrame (request, none)).length ≤ W := by
    have h := hprobe false
    have hf := probe_frame_charge hplace hdigit hother hinit tally q false
    change (encPair (encCall encK encI) (encOption (sys).encZ) (request, none)).length ≤ W
    simp only [length_encPair, encOption_none, List.length_nil]
    change 2 * (encCall encK encI (.inr (.inl q))).length + 1 + 0 ≤ W
    change ((sys).encFrame (savedProbe q false)).length ≤ W at h
    omega
  apply (sys).calls_raw (k := true) (p := (p, q)) (Inv := (· = s)) (oracle := routed)
      (AnswerOk := fun _ => True) (show (sys).kind request = some true from rfl)
      (show (sys).par ((request, l), a) = (p, q) from rfl) hr hentry (fun z _ _ => hprobe z)
      (fun state he => he ▸ hstate) ?_ rfl trivial
  intro z request' state hsave he
  subst state
  obtain ⟨tag, _, rfl⟩ := hsave
  refine ⟨rfl, 0, ?_, ?_⟩
  · change ((sys).encFrame (savedProbe q z)).length + 1 + 0 ≤ _
    rw [Nat.add_zero]
    exact probe_charge hplace hdigit hother hinit tally q z
  · have leaf := (sys).calls_leaf (a := a) (l := savedProbe q z :: l)
      (q := .inr (.inr tag)) (n := 0) rfl (hcallback tag) hstate
    change Calls (sys).body (sys).encFrame (encPair encNat encS) a W (savedProbe q z :: l)
      (((.inr (.inr tag), none), none), s) 0
      (scoreProbeCallback place readAt other p q tag s) at leaf
    rw [scoreProbeCallback_inverse place readAt other p q tag s rfl] at leaf
    exact leaf

/-- Execute a forward score step on the native tally stack. The guard performs
clipping locally when no digit is selected. An accepted read uses the same
one-bit waiting frame as the inverse read. -/
theorem forward_probe_calls {a : α} {l : List (sys).Frame} {W : ℕ}
    (origin : κ) (i w : ℕ) (s : ℕ × S) (motionReply : φ → S → β × S)
    (Inv : ℕ × S → Prop) (hstate : ∀ live, Inv live → (encPair encNat encS live).length ≤ W)
    (hs : Inv s) (hcallback : ∀ tag : ProbeRequest,
      ((sys).encFrame (.inr (.inr tag), none)).length ≤ W) :
    let p := init a
    let q : Request κ ι := .step (.score origin (.suffix i w))
    let request : Call κ ι := .inr (.inl q)
    let run := reply (motion p) (place p) (readAt p) motionReply q
    (∀ live, Inv live → digitOffset (place p) q live.1 = none → other p q live = run live) →
    (∀ live, Inv live → Inv (run live).2) →
    (∀ z : Bool, ((sys).encFrame (savedProbe q z)).length ≤ W) →
    Calls (sys).body (sys).encFrame (encPair encNat encS) a W l (((request, none), none), s)
      (2 * (encCall encK encI request).length + 7) (.inl (run s).1, (run s).2) := by
  intro p q request run hlocal hrun hprobe
  let oracle (r : Call κ ι) (live : ℕ × S) : (Answer κ ⊕ (Bool ⊕ Dig)) × (ℕ × S) :=
    match r with
    | .inr (.inr tag) => scoreProbeCallback place readAt other p q tag live
    | _ => (.inl none, live)
  have forward : isForwardRead q = true := rfl
  have procedure := system_forward_probe_runsTo (motion := motion) hplace hdigit hother
    hinit tally p origin i w s motionReply oracle
  dsimp only at procedure
  have rawRun := procedure (by
    change scoreProbeCallback place readAt other p q .guard s = _
    cases h : digitOffset (place p) q s.1 with
    | none =>
      have eq := hlocal s hs h
      simp [scoreProbeCallback, probeOffset, forward, h, eq, run, q]
    | some data => simp [scoreProbeCallback, callback, probeOffset, forward, h]) (by
      intro b j hj
      change ScoreTerminalTour.digitOffset (place p) q s.1 = some (b, j) at hj
      change scoreProbeCallback place readAt other p q .digit s = _
      simp [scoreProbeCallback, callback, probeOffset, forward, hj])
  have hentry : ((sys).encFrame (request, none)).length ≤ W := by
    have bound := hprobe false
    have charge := probe_frame_charge hplace hdigit hother hinit tally q false
    change (encPair (encCall encK encI) (encOption (sys).encZ) (request, none)).length ≤ W
    simp only [length_encPair, encOption_none, List.length_nil]
    change ((sys).encFrame (savedProbe q false)).length ≤ W at bound
    change 2 * (encCall encK encI (.inr (.inl q))).length + 1 + 0 ≤ W
    omega
  apply (sys).calls_raw (k := true) (p := (p, q)) (Inv := Inv) (oracle := oracle)
      (AnswerOk := fun _ => True) (show (sys).kind request = some true from rfl)
      (show (sys).par ((request, l), a) = (p, q) from rfl) rawRun hentry
      (fun z _ _ => hprobe z) hstate ?_ hs trivial
  intro z child live save good
  obtain ⟨tag, _, rfl⟩ := save
  have restore : Inv (oracle (.inr (.inr tag)) live).2 := by
    change Inv (scoreProbeCallback place readAt other p q tag live).2
    cases tag with
    | digit => exact good
    | guard =>
      cases h : digitOffset (place p) q live.1 with
      | none => simpa [scoreProbeCallback, probeOffset, forward, h, hlocal live good h]
          using hrun live good
      | some data => simpa [scoreProbeCallback, probeOffset, forward, h] using good
  refine ⟨restore, 0, ?_, (sys).calls_leaf rfl (hcallback tag) (hstate live good)⟩
  change ((sys).encFrame (savedProbe q z)).length + 1 + 0 ≤ _
  exact (Nat.add_zero _).le.trans (probe_charge hplace hdigit hother hinit tally q z)

/-- An accepted digit read's two edges share one place budget. The tally pays for its own
frame and reserves the carried request length, using the structural terms and the `D * i`
credit between places `t + 4` and `j = t + 4 - i`. The probe pays for the actual saved frame
from that carried length and seven more bits. The reader can implement the score separately
and receives the full `D * j` allowance. -/
theorem digit_read_charges [DecidableEq ι] (cap : Par → ℕ) (P : Par → κ → Prop)
    (score : Par → κ → S → ℕ → Dig)
    (target : Par → κ)
    (hcap : ComputableInSpace cap encP encNat fun p => (encP p).length)
    (htarget : ComputableInSpace target encP encK fun p => (encP p).length)
    (hview : ComputableInSpace
      (fun (p, f, o) => (tour (motion p) (place p) (score p)).act (cap p) f o)
      (Tour.encViewInput encP (encFrame encK encI) (encAnswer encK))
      (Tour.encViewOutput (encFrame encK encI) (encRequest κ ι encK encI) (encAnswer encK))
      fun x => (Tour.encViewInput encP (encFrame encK encI) (encAnswer encK) x).length)
    {p : Par} {origin : κ} {word i D : ℕ} {q : Request κ ι}
    {f : Tour.Frame (Node κ) (Candidate ι)}
    (hs : (tour (motion p) (place p) (score p)).toControl.Saves
      (Legal (motion p) (place p) (P p)) (cap p) f q)
    (hd : digitOffset (place p) q word = some (origin, i)) (hD : 660 ≤ D) :
    let tally := tallyProc motion score place cap P target hcap htarget hview
    let stackSystem :=
      system (encS := encS) hplace hdigit hother init hinit tally
    let request : Call κ ι := .inr (.inl q)
    let carry := 2 * (encCall encK encI request).length + 7
    let j := place p + 4 - i
    let z := tallyState motion score place cap P target hcap htarget hview f
    word = 0 ∧
      (stackSystem.encFrame (tallyFrame hplace hdigit hother hinit tally z)).length + 1 +
          (D * j + carry) ≤
        D * (place p + 4) + (678 + 48 * (encK origin).length + 36 * Nat.card Dig +
          8 * (encNat (cap p + 1)).length) ∧
      (stackSystem.encFrame (probeFrame hplace hdigit hother hinit tally q true)).length + 1 +
          D * j ≤ D * j + carry := by
  intro k system' request carry j z
  obtain ⟨hw, _, hi, hlen⟩ := digitOffset_saves (motion p) (place p) (score p)
    encK encI hs hd
  have hsplit : D * (place p + 4) = D * j + D * i := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hi]
  have hmul := Nat.mul_le_mul_right i hD
  have hf := length_tally_frame hplace hdigit hother hinit k z
  have hc : carry = 2 * (encRequest κ ι encK encI q).length + 11 := by
    simp only [carry, request, encCall, encSum_inl, encSum_inr, List.length_cons]
    omega
  refine ⟨hw, ?_, ?_⟩
  · change (system'.encFrame (tallyFrame hplace hdigit hother hinit k z)).length + 1 ≤
      (encFrame encK encI f).length + 8 at hf
    omega
  · have hcharge := probe_charge hplace hdigit hother hinit k q true
    change (system'.encFrame (probeFrame hplace hdigit hother hinit k q true)).length + 1 ≤
      carry at hcharge
    omega

/-- Run a score tally on the native stack. The guarded probe handles reads in either
direction and lets the local leaf finish a clip. The frame bounds cover the live state,
entry and waiting frames, and the probe's carried request. -/
theorem tally_calls_of_runsTo {a : α} {l : List (sys).Frame} {W n : ℕ}
    {Inv : ℕ × S → Prop} {s : ℕ × S} {out : Answer κ × (ℕ × S)}
    (motionReply : φ → S → β × S)
    (hrun : tally.RunsTo (init a)
      (reply (motion (init a)) (place (init a)) (readAt (init a)) motionReply)
      (tally.start (init a), none) s out)
    (hother_eq : ∀ q state, (sys).kind (.inr (.inl q)) = none → Inv state →
      other (init a) q state =
        reply (motion (init a)) (place (init a)) (readAt (init a)) motionReply q state)
    (hfinish_eq : ∀ q state, isForwardRead q → digitOffset (place (init a)) q state.1 = none →
      Inv state → other (init a) q state =
        reply (motion (init a)) (place (init a)) (readAt (init a)) motionReply q state)
    (hinv : ∀ q state, Inv state →
      Inv (reply (motion (init a)) (place (init a)) (readAt (init a)) motionReply q state).2)
    (hstate : ∀ state, Inv state → (encPair encNat encS state).length ≤ W)
    (hentry : ((sys).encFrame (.inl none, none)).length ≤ W)
    (hcallback : ∀ tag : ProbeRequest,
      ((sys).encFrame (.inr (.inr tag), none)).length ≤ W)
    (hframes : ∀ z q, tally.Saves (init a) z q →
      ((sys).encFrame (savedTally z)).length ≤ W ∧
      ((sys).encFrame (.inr (.inl q), none)).length ≤ W ∧
      (((sys).kind (.inr (.inl q))).isSome → ∀ phase : Bool,
        ((sys).encFrame (savedProbe q phase)).length ≤ W))
    (hbudget : ∀ z q, tally.Saves (init a) z q →
      ((sys).encFrame (savedTally z)).length + 1 +
        (if ((sys).kind (.inr (.inl q))).isSome then
          2 * (encCall encK encI (.inr (.inl q))).length + 7 else 0) ≤ n)
    (hs : Inv s) :
    Calls (sys).body (sys).encFrame (encPair encNat encS) a W l (((.inl none, none), none), s) n
      (.inl out.1, out.2) := by
  let p := init a
  let semantic := reply (motion p) (place p) (readAt p) motionReply
  let oracle (q : Call κ ι) (state : ℕ × S) : (Answer κ ⊕ (Bool ⊕ Dig)) × (ℕ × S) :=
    (semantic (scoreRequest q) state).map Sum.inl id
  have hr := system_tally_runsTo hplace hdigit hother hinit tally p s out semantic oracle
    (fun _ _ => rfl) hrun
  apply (sys).calls_raw (q := .inl none) (l := l) (a := a) (k := false) (p := (p, Request.nop))
    (Inv := Inv) (oracle := oracle) (AnswerOk := fun _ => True)
    rfl rfl hr hentry ?_ hstate ?_ hs trivial
  · intro z _ h
    obtain ⟨q, hq, _⟩ := h
    exact (hframes z q hq).1
  intro z request state hsave hv
  obtain ⟨q, hsave, rfl⟩ := hsave
  obtain ⟨_, hframe, hprobe⟩ := hframes z q hsave
  refine ⟨hinv q state hv, ?_⟩
  have hb := hbudget z q hsave
  by_cases hk : (sys).kind (.inr (.inl q)) = none
  · rw [hk] at hb
    refine ⟨0, hb, ?_⟩
    have hl := (sys).calls_leaf (a := a) (l := (.inl none, some ⟨false, z⟩) :: l) (n := 0)
      hk hframe (hstate state hv)
    change Calls (sys).body (sys).encFrame (encPair encNat encS) a W
      (savedTally z :: l) (((.inr (.inl q), none), none), state) 0
      ((other p q state).map Sum.inl id) at hl
    rwa [hother_eq q state hk hv] at hl
  · have hshape : usesProbe q := by
      by_contra h
      exact hk (by rw [system_query_kind, ite_eq_right h])
    by_cases hf : isForwardRead q
    · obtain ⟨b, i, w, rfl⟩ := isForwardRead_iff.mp hf
      exact ⟨_, hb, forward_probe_calls (motion := motion) hplace hdigit hother hinit tally
        b i w state motionReply Inv hstate hv hcallback
        (fun live hi hd => hfinish_eq _ live hf hd hi) (hinv _) (hprobe rfl)⟩
    · have hi : isInverseRead q := by
        simpa [usesProbe, Bool.eq_false_iff.mpr hf] using hshape
      obtain ⟨b, i, w, d, rfl⟩ := isInverseRead_iff.mp hi
      exact ⟨_, hb, probe_calls (motion := motion) hplace hdigit hother hinit tally b i w d state
        motionReply (hstate state hv) hcallback (hprobe rfl)⟩

end RoutedTally

private theorem reach_score {a : κ} {u v : (ℕ × S) × ScoreWordTour.Node}
    (h : (ScoreWordTour.tour t (read a)).Reach u v) :
    (tour m t read).Reach (u.1, .score a u.2) (v.1, .score a v.2) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (score_step m t read hs)

private theorem reach_motion {q : ℕ} {u v : S × κ} (h : m.Reach u v) :
    (tour m t read).Reach ((q, u.1), .motion u.2) ((q, v.1), .motion v.2) := by
  induction h with
  | refl => exact .refl
  | @tail u v _ hs ih =>
    rcases u with ⟨x, i⟩
    rcases v with ⟨y, j⟩
    exact ih.tail (by simp [tour, step, hs])

/-- The canonical score start follows the terminal program and reaches its endpoint with the
rounded score in the shared word register. -/
theorem reach_score_motion {x y : S} {a k : κ} (hm : m.Reach (x, a) (y, k)) :
    (tour m t read).Reach ((0, x), .score a (.suffix 0 0))
      ((scoreWord (read a x) t, y), .motion k) := by
  have h := reach_score m t read (ScoreWordTour.reach_scoreWord t (read a) x)
  exact (h.tail (show (tour m t read).step
    ((scoreWord (read a x) t, x), .score a .done) =
      some ((scoreWord (read a x) t, x), .motion a) from rfl)).trans (reach_motion m t read hm)

private def ReachFromScore (a : κ) (u : (ℕ × S) × ScoreWordTour.Node) :
    (ℕ × S) × Node κ → Prop
  | (s, .score b k) => b = a ∧ (ScoreWordTour.tour t (read a)).Reach u (s, k)
  | ((q, y), .motion k) => ∃ x,
    (ScoreWordTour.tour t (read a)).Reach u ((q, x), .done) ∧ m.Reach (x, a) (y, k)

private theorem reach_from_score {a : κ} {u : (ℕ × S) × ScoreWordTour.Node}
    {v : (ℕ × S) × Node κ} (hr : (tour m t read).Reach (u.1, .score a u.2) v) :
    ReachFromScore m t read a u v := by
  induction hr with
  | refl => exact ⟨rfl, .refl⟩
  | @tail w v _ hs ih =>
    rcases w with ⟨⟨q, y⟩, k⟩
    cases k with
    | motion k =>
      obtain ⟨x, hscore, hr⟩ := ih
      obtain ⟨⟨z, l⟩, hstep, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ⟨x, hscore, hr.tail hstep⟩
    | score b k =>
      obtain ⟨hb, hp⟩ := ih
      subst b
      by_cases hk : k = .done
      · subst k
        obtain rfl := Option.some.inj hs
        exact ⟨y, hp, .refl⟩
      · have hs' : ((ScoreWordTour.tour t (read a)).step ((q, y), k)).map
            (fun (z, l) => (z, Node.score a l)) = some v := by
          cases k <;> simp_all [tour, step]
        obtain ⟨⟨z, l⟩, hstep, rfl⟩ := Option.map_eq_some_iff.mp hs'
        exact ⟨rfl, hp.tail hstep⟩

/-- At a motion node, the marks are exactly the legal motion starts that reach that node and
whose prescribed source stream rounds to the shared word. Both orientations have these marks. -/
theorem mem_marks_motion {P : κ → Prop} {Q : S → Prop} (ht : m.Sound P Q)
    {h q : ℕ} {y : S} {k : κ} (hk : P k) (hy : Q y) (hb : m.Below h (y, k))
    (forward : Bool) (u : (ℕ × S) × Node κ) :
    u ∈ (tour m t read).marks forward (h + (2 * (t + 5) + 2)) ((q, y), .motion k) ↔
      ∃ (x : S) (a : κ), u = ((0, x), .score a (.suffix 0 0)) ∧
        P a ∧ Q x ∧ m.mark a = true ∧ scoreWord (read a x) t = q ∧ m.Reach (x, a) (y, k) := by
  have hs := sound m t read ht
  constructor
  · intro hm
    obtain ⟨hmark, hlegal, hq, hr⟩ := hs.mem_marks (x := u) (y := ((q, y), .motion k)) hk hy hm
    rcases u with ⟨z, l⟩
    cases l with
    | motion a => cases hmark
    | score a l =>
      obtain ⟨x, hscore, hmove⟩ := reach_from_score m t read (u := (z, l)) hr
      obtain ⟨he, hword⟩ := ScoreWordTour.start_of_marked_reach_done
        (t := t) (read := read a) (u := (z, l)) hmark hlegal.2.2 hscore
      cases he
      exact ⟨x, a, rfl, hlegal.1, hq, hlegal.2.1, hword, hmove⟩
  · rintro ⟨x, a, rfl, hpa, hqx, hma, hword, hmove⟩
    have hm := ScoreWordTour.mark_empty t (read a)
    refine hs.mem_marks_of_reach ⟨hpa, hma, hm.2⟩ hqx hm.1 ?_
      (below_motion m t read (q := q) hb)
    rw [← hword]
    exact reach_score_motion m t read hmove

open Classical in
/-- A finite set of source ports reaching a motion target at the chosen rounded word gives
the exact bucket cardinality. Equal words at distinct ports contribute separate marks. -/
theorem marks_motion_length {P : κ → Prop} {Q : S → Prop} (ht : m.Sound P Q)
    {h q : ℕ} {y : S} {k : κ} (hk : P k) (hy : Q y) (hb : m.Below h (y, k))
    (ports : Finset (S × κ))
    (hports : ∀ x a, (x, a) ∈ ports ↔ P a ∧ Q x ∧ m.mark a = true ∧
      scoreWord (read a x) t = q ∧ m.Reach (x, a) (y, k))
    (forward : Bool) :
    ((tour m t read).marks forward (h + (2 * (t + 5) + 2)) ((q, y), .motion k)).length =
      ports.card := by
  let L := (tour m t read).marks forward (h + (2 * (t + 5) + 2)) ((q, y), .motion k)
  let toMark : S × κ ↪ (ℕ × S) × Node κ := ⟨fun (x, a) => ((0, x), .score a (.suffix 0 0)), by
    rintro ⟨x, a⟩ ⟨x', a'⟩ he
    have hx := congrArg (fun z : (ℕ × S) × Node κ => z.1.2) he
    have ha := (Node.score.inj (congrArg Prod.snd he)).1
    exact Prod.ext hx ha⟩
  have hn : L.Nodup := (sound m t read ht).nodup_marks (y := ((q, y), .motion k))
    hk hy (below_motion m t read hb)
  have he : L.toFinset = ports.map toMark := by
    ext z
    rw [List.mem_toFinset, Finset.mem_map, mem_marks_motion m t read ht hk hy hb forward]
    constructor
    · rintro ⟨x, a, rfl, hm⟩
      exact ⟨(x, a), (hports x a).mpr hm, rfl⟩
    · rintro ⟨⟨x, a⟩, ha, rfl⟩
      exact ⟨x, a, rfl, (hports x a).mp ha⟩
  change L.length = _
  rw [← List.toFinset_card_of_nodup hn, he, Finset.card_map]

open Classical in
/-- An exposure test preserving the starts that round to this word preserves the bucket
size. The sink is unmarked, so exposure changes only the contributing starts. -/
theorem marks_motion_length_guardMarks {P : κ → Prop} {Q : S → Prop} (ht : m.Sound P Q)
    {h q : ℕ} {y : S} {k : κ} (hk : P k) (hy : Q y) (hb : m.Below h (y, k))
    (exposed : S × κ → Bool) (forward : Bool) (hroot : m.mark k = false)
    (keep : ∀ x a, (x, a) ∈ m.marks forward h (y, k) → scoreWord (read a x) t = q →
      exposed (x, a) = true) :
    ((tour (m.guardMarks exposed) t read).marks forward
      (h + (2 * (t + 5) + 2)) ((q, y), .motion k)).length =
    ((tour m t read).marks forward (h + (2 * (t + 5) + 2)) ((q, y), .motion k)).length := by
  let guarded := m.guardMarks exposed
  have legal : guarded.Sound P Q := ht.guardSteps m _
  have below : guarded.Below h (y, k) := hb.guardSteps m _
  have filtered (x : S) (a : κ) :
      (x, a) ∈ guarded.marks forward h (y, k) ↔
      (x, a) ∈ m.marks forward h (y, k) ∧ exposed (x, a) = true := by
    rw [m.marks_guardMarks exposed forward h (y, k) (by simp [hroot]), List.mem_filter]
  have originalNodup := (sound m t read ht).nodup_marks (y := ((q, y), .motion k))
    hk hy (below_motion m t read hb) (b := forward)
  have guardedNodup := (sound guarded t read legal).nodup_marks (y := ((q, y), .motion k))
    hk hy (below_motion guarded t read below) (b := forward)
  rw [← List.toFinset_card_of_nodup guardedNodup, ← List.toFinset_card_of_nodup originalNodup]
  congr 1
  ext u
  rw [List.mem_toFinset, List.mem_toFinset,
    mem_marks_motion guarded t read legal hk hy below forward,
    mem_marks_motion m t read ht hk hy hb forward]
  constructor
  · rintro ⟨x, a, rfl, pa, qx, marked, word, reached⟩
    have hm := legal.mem_marks_of_reach (b := forward) pa qx marked reached below
    exact ⟨x, a, rfl, pa, qx, marked, word,
      (ht.mem_marks hk hy ((filtered x a).mp hm).1).2.2.2⟩
  · rintro ⟨x, a, rfl, pa, qx, marked, word, reached⟩
    have hm := ht.mem_marks_of_reach (b := forward) pa qx marked reached hb
    exact ⟨x, a, rfl, pa, qx, marked, word,
      (legal.mem_marks hk hy ((filtered x a).mpr ⟨hm, keep x a hm word⟩)).2.2.2⟩

open Classical Finset in
/-- Count a rounded bucket by projecting eligible terminal starts to their sources. Each
source in the bucket has one accepted start whose rounded word agrees at place `t`.
Both eligibility and the accepted start may depend on the source cursor. -/
theorem marks_sourceBucket_length_of_starts {S κ ι φ β X : Type}
    (m : Tour S κ ι φ β) (t : ℕ) (read : κ → S → ℕ → Dig)
    {P : κ → Prop} {Q : S → Prop} (ht : m.Sound P Q)
    {h q : ℕ} {y : S} {k : κ} (hk : P k) (hy : Q y) (hb : m.Below h (y, k))
    (sources : Finset X) (accepts : X → κ → Prop) (cursor : X ↪ S)
    (digits : X → ℕ → Dig) (eligible : S → κ → Prop)
    (hreach : ∀ s a,
      P a ∧ Q s ∧ m.mark a = true ∧ m.Reach (s, a) (y, k) ∧ eligible s a ↔
        ∃ x ∈ sources, s = cursor x ∧ accepts x a)
    (heligible : ∀ s a, scoreWord (read a s) t = q → eligible s a)
    (hread : ∀ x a, x ∈ sources → accepts x a →
      scoreWord (read a (cursor x)) t = scoreWord (digits x) t)
    (hunique : ∀ x ∈ sources, scoreWord (digits x) t = q → ∃! a, accepts x a)
    (forward : Bool) :
    ((tour m t read).marks forward (h + (2 * (t + 5) + 2)) ((q, y), .motion k)).length =
      (sources.filter fun x => scoreWord (digits x) t = q).card := by
  let bucket := sources.filter fun x => scoreWord (digits x) t = q
  have uniqueStart (x : bucket) : ∃! a, accepts x.val a :=
    hunique x.val (mem_filter.mp x.property).1 (mem_filter.mp x.property).2
  let start (x : bucket) := (uniqueStart x).exists.choose
  have hstart (x : bucket) : accepts x.val (start x) := (uniqueStart x).exists.choose_spec
  let atPort : bucket ↪ S × κ := ⟨fun x => (cursor x.val, start x),
    fun _ _ he => Subtype.ext (cursor.injective (congrArg Prod.fst he))⟩
  have hm (s : S) (a : κ) : (s, a) ∈ bucket.attach.map atPort ↔
      P a ∧ Q s ∧ m.mark a = true ∧ scoreWord (read a s) t = q ∧ m.Reach (s, a) (y, k) := by
    constructor
    · intro hm
      obtain ⟨x, _, he⟩ := mem_map.mp hm
      change (cursor x.val, start x) = (s, a) at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨hx, hword⟩ := mem_filter.mp x.property
      obtain ⟨hpa, hqx, hma, hreach, _⟩ :=
        (hreach _ _).mpr ⟨x.val, hx, rfl, hstart x⟩
      have hw := (hread _ _ hx (hstart x)).trans hword
      exact ⟨hpa, hqx, hma, hw, hreach⟩
    · rintro ⟨hpa, hqs, hma, hword, hr⟩
      obtain ⟨x, hx, rfl, ha⟩ := (hreach s a).mp ⟨hpa, hqs, hma, hr, heligible s a hword⟩
      rw [hread x a hx ha] at hword
      let i : bucket := ⟨x, mem_filter.mpr ⟨hx, hword⟩⟩
      exact mem_map.mpr ⟨i, mem_attach _ _, Prod.ext rfl ((uniqueStart i).unique (hstart i) ha)⟩
  rw [marks_motion_length m t read ht hk hy hb _ hm, card_map, card_attach]

/-- Project a bucket to its sources when each accepted index has a partial address in the
motion graph. The address and eligibility are evaluated at the source, so different sources
may resolve the same index to different local nodes. -/
theorem marks_sourceBucket_length {S κ ι φ β X I : Type}
    (m : Tour S κ ι φ β) (t : ℕ) (read : κ → S → ℕ → Dig)
    {P : κ → Prop} {Q : S → Prop} (ht : m.Sound P Q)
    {h q : ℕ} {y : S} {k : κ} (hk : P k) (hy : Q y) (hb : m.Below h (y, k))
    (sources : Finset X) (accepts : X → I → Prop) (cursor : X ↪ S)
    (address : X → I → Option κ) (digits : X → ℕ → Dig) (eligible : S → κ → Prop)
    (hreach : ∀ s a,
      P a ∧ Q s ∧ m.mark a = true ∧ m.Reach (s, a) (y, k) ∧ eligible s a ↔
        ∃ x ∈ sources, ∃ i, s = cursor x ∧ address x i = some a ∧ accepts x i)
    (heligible : ∀ s a, scoreWord (read a s) t = q → eligible s a)
    (hread : ∀ x i, x ∈ sources → accepts x i →
      ∃ a, address x i = some a ∧ scoreWord (read a (cursor x)) t = scoreWord (digits x) t)
    (hunique : ∀ x ∈ sources, scoreWord (digits x) t = q → ∃! i, accepts x i)
    (forward : Bool) :
    ((tour m t read).marks forward (h + (2 * (t + 5) + 2)) ((q, y), .motion k)).length =
      (sources.filter fun x => scoreWord (digits x) t = q).card := by
  let accepted (x : X) (a : κ) := ∃ i, address x i = some a ∧ accepts x i
  apply marks_sourceBucket_length_of_starts m t read ht hk hy hb sources accepted cursor
    digits eligible ?_ heligible ?_ ?_ forward
  · intro s a
    rw [hreach s a]
    exact ⟨fun ⟨x, hx, i, hs, ha, hi⟩ => ⟨x, hx, hs, i, ha, hi⟩,
      fun ⟨x, hx, hs, i, ha, hi⟩ => ⟨x, hx, i, hs, ha, hi⟩⟩
  · rintro x a hx ⟨i, ha, hi⟩
    obtain ⟨u, hu, he⟩ := hread x i hx hi
    obtain rfl := Option.some.inj (ha.symm.trans hu)
    exact he
  · intro x hx hw
    obtain ⟨i, hi, hindex⟩ := hunique x hx hw
    obtain ⟨a, ha, _⟩ := hread x i hx hi
    refine ⟨a, ⟨i, ha, hi⟩, ?_⟩
    rintro u ⟨i', hu, hi'⟩
    obtain rfl := hindex i' hi'
    exact Option.some.inj (hu.symm.trans ha)

end Cslib.StreamArithmetic.ScoreTerminalTour
