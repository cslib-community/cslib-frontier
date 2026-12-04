/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.ParityPrelude
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.InputFromTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.AppendOutput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.MarkWork
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Cursor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendCursor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapesView
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Tactic.FinCases

/-!
# Generating a certificate on the parity diagonal's work tapes

Place the unary scanner's left marker, run the shared counted bit scanner and rewind
the three heads. Its native run list has one occurrence per certificate of the
requested length. Append the guessed certificate to the framed input and mark both virtual
scanners. The original input cursor and unselected work tapes are preserved.
-/

namespace Cslib.Complexity.Diagonal

open Turing Turing.MultiTapeTM Turing.MultiTapeCTM Turing.MultiTapeMachine
open Turing.MultiTapeTM.Universal Turing.MultiTapeTM.Universal.WorkTranscriptRow
open Encoding (delimit undelimit)

variable {input : List Bool}

private noncomputable abbrev markAt {K : ℕ} (i : Fin K) :=
  (MultiTapeTM.markWork Bool (some true)).extendTapes (tapeEmb i)

private theorem runFrom_markAt {K : ℕ} {S : Type} (i : Fin K) (c : Cfg K Bool S input) :
    (markAt i).runFrom (c.withState (some (markAt i).q₀)) 2 =
      { c.withState (none : Option MarkWorkState) with
        workTapes := Function.update c.workTapes i
          (Function.update (c.workTapes i) (c.workTapePos i - 1) (some true)) } := by
  simp only [markAt, runFrom_tapeEmb, oneTapeCfg, Cfg.withState, extendTapes_q₀,
    MultiTapeTM.runFrom_markWork, embed_tapeEmb]
  simp

/-- The state of the certificate scanner, including its initial left marker write. -/
private abbrev ParityCertificateState := MarkWorkState ⊕ (Unit ⊕ Bool)

private noncomputable def certificateScanner : MultiTapeCTM 3 Bool ParityCertificateState :=
  (ofDeterministic (markAt 1)).seq guessReadWords

private theorem certificateScanner_nonblocking : certificateScanner.Nonblocking :=
  (nonblocking_ofDeterministic _).seq guessReadWords_nonblocking

private theorem certificateScanner_runs (p : Fin (input.length + 2)) (n : ℕ) :
    let c := wordsCfgAt input p (some certificateScanner.initial) ![encUnary n, [], []] []
    certificateScanner.HaltsWithin (2 * n + 5) c ∧
      (certificateScanner.runList (2 * n + 5) c).Perm
        ((BitString.enumList n).map fun bits => (guessReadReady p n bits).withState none) := by
  intro c
  let source := markAt (1 : Fin 3)
  let first := ofDeterministic source
  let cfg := wordsCfgAt input p (some source.q₀) ![encUnary n, [], []] []
  let start := Config.emptyOracleEquiv.symm cfg
  let mid := (guessReadCfg p n none 0 []).withState (none : Option MarkWorkState)
  have hfirst : source.runFrom cfg 2 = mid := by
    rw [show cfg = cfg.withState (some source.q₀) from rfl, runFrom_markAt]
    refine Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_) rfl
    · fin_cases j <;> simp [cfg, mid, wordsCfgAt, guessReadCfg, Cfg.withState]
    · fin_cases j <;> rfl
  have hh : first.HaltsWithin 2 start.tapes := by
    rw [haltsWithin_ofDeterministic_iff]
    change (source.runFrom cfg 2).Halted
    rw [hfirst]
    rfl
  have hr : first.runList 2 start.tapes = [mid] := by
    rw [runList_ofDeterministic]
    change [source.runFrom cfg 2] = _
    rw [hfirst]
  have hm := haltsWithin_runList_guessReadWords p n
  have hs : ∀ a ∈ first.runList 2 start.tapes,
      guessReadWords.HaltsWithin (2 * n + 3) (a.withState (some guessReadWords.initial)) := by
    rw [hr]
    rintro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact hm.1
  have ht : 2 + (2 * n + 3) = 2 * n + 5 := by omega
  rw [← ht]
  refine ⟨hh.seq (nonblocking_ofDeterministic _) guessReadWords_nonblocking start 2 _ hs, ?_⟩
  change (runList (first.seq guessReadWords) _ (Sequential.left guessReadWords start).tapes).Perm _
  rw [runList_seq first guessReadWords start 2 _ hh hs, hr]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact hm.2.map (fun v => v.mapState (Option.map Sum.inr)) |>.trans (by rw [List.map_map])

/-- Place the left marker and generate one occurrence of every word of the unary length on
three selected work tapes. The selected words are length, initially blank marker, and guess. -/
private noncomputable def parityCertificateScanner {K : ℕ} (e : Fin 3 ↪ Fin K) :
    MultiTapeCTM K Bool ParityCertificateState := certificateScanner.extendTapes e

/-- The buffered certificate scanner has a transition at every live configuration. -/
private theorem parityCertificateScanner_nonblocking {K : ℕ} (e : Fin 3 ↪ Fin K) :
    (parityCertificateScanner e).Nonblocking := certificateScanner_nonblocking.extendTapes e

/-- Reindexing the scanner onto the diagonal's work tapes preserves its all-branches clock
and the exact certificate multiplicities. -/
private theorem parityCertificateScanner_runs {K : ℕ} (e : Fin 3 ↪ Fin K)
    (c : Cfg K Bool Unit input) (n : ℕ)
    (hword : ∀ j : Fin 3, c.workTapes (e j) = tapeOfList (![encUnary n, [], []] j))
    (hhead : ∀ j, c.workTapePos (e j) = 0) (hout : c.output = []) :
    let tm := parityCertificateScanner e
    let init := c.withState (some tm.initial)
    tm.HaltsWithin (2 * n + 5) init ∧
      (tm.runList (2 * n + 5) init).Perm ((BitString.enumList n).map fun bits =>
        embed e ((guessReadReady c.inputPos n bits).withState none) c.workTapes c.workTapePos) := by
  intro tm init
  let small := wordsCfgAt input c.inputPos (some certificateScanner.initial)
    ![encUnary n, [], []] []
  let cfg := Config.emptyOracleEquiv.symm small
  have he : viewCfg e init = small :=
    Cfg.ext rfl rfl (funext hword) (funext hhead) hout
  have hi : (cfg.embed e c.workTapes c.workTapePos).tapes = init := by
    change embed e small c.workTapes c.workTapePos = init
    rw [← he]
    exact embed_viewCfg e init
  have hs := certificateScanner_runs c.inputPos n
  refine ⟨?_, ?_⟩
  · rw [← hi]
    exact hs.1.embed certificateScanner_nonblocking e cfg _ _ _
  · rw [← hi, show tm = certificateScanner.extendTapes e from rfl, runList_embed]
    exact (hs.2.map (fun z => embed e z c.workTapes c.workTapePos)).trans (by
      rw [List.map_map]
      rfl)

/-- The configuration after appending the certificate and placing the virtual input
and controller markers to the left of their parked heads. -/
private def parityAttachedCfg {K : ℕ} (ports : Fin 3 ↪ Fin K) (readMarker : Fin K)
    (c : Cfg K Bool Unit input) (v : List Bool) : Cfg K Bool Unit input :=
  let packed := Function.update c.workTapes (ports 2) (tapeOfList (delimit input ++ v))
  let virtualMarked := Function.update packed (ports 1)
    (Function.update (packed (ports 1)) (c.workTapePos (ports 1) - 1) (some true))
  { c with
    workTapes := Function.update virtualMarked readMarker
      (Function.update (virtualMarked readMarker) (c.workTapePos readMarker - 1) (some true)) }

/-- Append the guessed certificate to the framed input. The embedding selects the guess,
marker scratch and framed input in that order. After the append, the scratch tape becomes
the virtual input marker, and the controller's read scanner receives its own marker. -/
private noncomputable def parityAttachCertificate {K : ℕ} (ports : Fin 3 ↪ Fin K)
    (readMarker : Fin K) :=
  (((appendWorkField false (Function.Embedding.refl (Fin 3))).extendTapes ports).seq
    (markAt (ports 1))).seq (markAt readMarker)

/-- Attaching a certificate keeps all other cells and heads. Its native clock is linear in
the lengths of the original input and the certificate. -/
private theorem parityAttachCertificate_run {K : ℕ} (ports : Fin 3 ↪ Fin K)
    (readMarker : Fin K) (c : Cfg K Bool Unit input) (v : List Bool)
    (hword : ∀ j : Fin 3, c.workTapes (ports j) = tapeOfList (![v, [], delimit input] j))
    (hhead : ∀ j, c.workTapePos (ports j) = 0) :
    let tm := parityAttachCertificate ports readMarker
    tm.runFrom (c.withState (some tm.q₀)) (5 * v.length + 2 * (delimit input).length + 19) =
      (parityAttachedCfg ports readMarker c v).withState none := by
  intro tm
  let built := appendWorkField false (Function.Embedding.refl (Fin 3))
  let ws : Fin 3 → List Bool := ![v, [], delimit input]
  have happend : TransformsWordsAt built input c.inputPos.val c.inputPos.val ws
      (Function.update ws 2 (delimit input ++ v)) []
      (5 * v.length + 2 * (delimit input).length + 15)
      (4 * v.length + 3 * (delimit input).length + 3 + 19) := by
    have h := appendWorkField_run false (Function.Embedding.refl (Fin 3))
      input c.inputPos.val ws rfl
    dsimp only [Function.Embedding.refl_apply, Bool.false_eq_true, ite_false] at h
    change TransformsWordsAt built input c.inputPos.val c.inputPos.val ws
      (Function.update ws 2 (delimit input ++ v)) []
      (4 * v.length + 2 * (delimit input).length + v.length + 15)
      (2 * v.length + 3 * (delimit input).length + 2 * v.length + 3 + 19) at h
    exact h.mono (by omega) (by omega)
  let packed : Cfg K Bool Unit input :=
    { c with workTapes := Function.update c.workTapes (ports 2) (tapeOfList (delimit input ++ v)) }
  let marked : Cfg K Bool Unit input :=
    { packed with
      workTapes := Function.update packed.workTapes (ports 1)
        (Function.update (packed.workTapes (ports 1)) (packed.workTapePos (ports 1) - 1)
          (some true)) }
  have ha := happend.runsBetween_update ports c hword hhead
  have hm : RunsBetween (markAt (ports 1)) packed marked 2 (K * (2 + 1)) :=
    RunsBetween.of_runFrom (runFrom_markAt (ports 1) packed)
  have hr : RunsBetween (markAt readMarker) marked (parityAttachedCfg ports readMarker c v)
      2 (K * (2 + 1)) := RunsBetween.of_runFrom (runFrom_markAt readMarker marked)
  have h := ((ha.seq hm).seq hr).1
  have ht : 5 * v.length + 2 * (delimit input).length + 15 + 2 + 2 =
      5 * v.length + 2 * (delimit input).length + 19 := by omega
  rw [← ht]
  exact h

variable {K g s f r a m o : ℕ} {layout : TranscriptRoundTapes K g s f r a m o}

private def auxTapes (K scratch : ℕ) : Fin 5 ↪ Fin ((K + 5) + scratch) :=
  (Fin.natAddEmb K).trans (Fin.castAddEmb scratch)

private def certificateTapes (K scratch : ℕ) : Fin 3 ↪ Fin ((K + 5) + scratch) :=
  (Fin.castAddEmb 2).trans (auxTapes K scratch)

private def attachmentTapes (K scratch : ℕ) : Fin 3 ↪ Fin ((K + 5) + scratch) :=
  (⟨![2, 4, 3], by decide⟩ : Fin 3 ↪ Fin 5).trans (auxTapes K scratch)

private def controllerTape (scratch : ℕ) (i : Fin K) : Fin ((K + 5) + scratch) :=
  (i.castAdd 5).castAdd scratch

private noncomputable def loadedCfg (scratch : ℕ) (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) (bound overhead : ℕ → ℕ) (x : List Bool) :
    Cfg ((K + 5) + scratch) Bool Unit x :=
  wordsCfg x none (Fin.append (parityWorkWords timed reserve bound overhead x) (fun _ => [])) []

private noncomputable def scannedCfg (scratch : ℕ) (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) (bound overhead : ℕ → ℕ) (x : List Bool)
    (n : ℕ) (v : List Bool) : Cfg ((K + 5) + scratch) Bool Unit x :=
  let c := loadedCfg scratch timed reserve bound overhead x
  embed (certificateTapes K scratch) (guessReadReady c.inputPos n v) c.workTapes c.workTapePos

private theorem scannedCfg_workTape (scratch : ℕ) (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) (bound overhead : ℕ → ℕ) (x : List Bool) (n : ℕ) (v : List Bool)
    (i : Fin (K + 5)) (hi : i.castAdd scratch ∉ Set.range (certificateTapes K scratch)) :
    (scannedCfg scratch timed reserve bound overhead x n v).workTapes (i.castAdd scratch) =
      tapeOfList (parityWorkWords timed reserve bound overhead x i) := by
  simp only [scannedCfg, embed, partialInv_eq_none _ hi]
  change tapeOfList (Fin.append (parityWorkWords timed reserve bound overhead x)
    (fun _ => []) (i.castAdd scratch)) = _
  rw [Fin.append_left]

/-- The diagonal input and one generated certificate on the verifier's work tapes.
Both virtual input cursors start at the origin of their corresponding data words. -/
public noncomputable def parityPreparedCfg (scratch : ℕ) (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) (bound overhead : ℕ → ℕ) (x v : List Bool) :
    Cfg ((K + 5) + scratch) Bool Unit x :=
  let e := (undelimit x).length
  let n := bound x.length / (overhead e + 1) / (e + 1)
  parityAttachedCfg (attachmentTapes K scratch) (controllerTape scratch (layout.read.guess 1))
    (scannedCfg scratch timed reserve bound overhead x n v) v

/-- The entire prelude halts in linear time in input length plus the upper clock.
Its run list has one prepared configuration per certificate. -/
public theorem exists_parityPrepared (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) {bound overhead : ℕ → ℕ}
    (hbound : TimeConstructible bound) (hover : ComputableInPolyTime overhead encNat encNat) :
    ∃ (scratch C : ℕ) (time : List Bool → ℕ) (Q : Type) (_ : Finite Q)
      (tm : MultiTapeCTM ((K + 5) + scratch) Bool Q), tm.Nonblocking ∧
      ∀ x : List Bool,
        let n := bound x.length / (overhead (undelimit x).length + 1) /
          ((undelimit x).length + 1)
        time x ≤ C * (x.length + bound x.length + 1) ∧
          tm.HaltsWithin (time x) (tm.initialConfig x).tapes ∧
          (tm.runList (time x) (tm.initialConfig x).tapes).Perm
            ((BitString.enumList n).map fun v =>
              (parityPreparedCfg scratch timed reserve bound overhead x v).withState none) := by
  classical
  obtain ⟨scratch, C, Q, hQ, loader, hload⟩ := exists_loadParityWorkWords timed reserve hbound hover
  let prep := ofDeterministic loader
  let guess := parityCertificateScanner (certificateTapes K scratch)
  let attach := parityAttachCertificate (attachmentTapes K scratch)
    (controllerTape scratch (layout.read.guess 1))
  let phase : MultiTapeCTM ((K + 5) + scratch) Bool (Q ⊕ ParityCertificateState) := prep.seq guess
  let tm := phase.seq (ofDeterministic attach)
  have hp := nonblocking_ofDeterministic loader
  have hg := parityCertificateScanner_nonblocking (certificateTapes K scratch)
  let B (x : List Bool) := x.length + bound x.length + 1
  let n (x : List Bool) := bound x.length / (overhead (undelimit x).length + 1) /
    ((undelimit x).length + 1)
  let guessTime (x : List Bool) := 2 * n x + 5
  let attachTime (x : List Bool) := 5 * n x + 2 * (delimit x).length + 19
  refine ⟨scratch, C + 34, fun x => C * B x + guessTime x + attachTime x, _, inferInstance,
    tm, (hp.seq hg).seq (nonblocking_ofDeterministic _), fun x => ?_⟩
  dsimp only
  have htime : guessTime x + attachTime x ≤ 34 * B x := by
    have hl := Nat.div_le_self (bound x.length / (overhead (undelimit x).length + 1))
      ((undelimit x).length + 1)
    have hf := Nat.div_le_self (bound x.length) (overhead (undelimit x).length + 1)
    simp only [guessTime, attachTime, B, n, Encoding.length_delimit]
    omega
  refine ⟨?_, ?_⟩
  · change C * B x + guessTime x + attachTime x ≤ (C + 34) * B x
    rw [Nat.add_mul]
    omega
  let c := loadedCfg scratch timed reserve bound overhead x
  have hfirst : loader.runFrom (loader.initCfg x) (C * B x) = c.withState none := by
    obtain ⟨_, _, hrun, ⟨rfl, rfl⟩, _⟩ := transformsTapes_iff_runFrom.mp (hload x)
      x (fun _ => []) [] ⟨rfl, rfl⟩
    rw [initCfg_eq_wordsCfg]
    exact hrun
  have hprep : prep.HaltsWithin (C * B x) (prep.initialConfig x).tapes := by
    rw [haltsWithin_ofDeterministic_iff]
    change (loader.runFrom (loader.initCfg x) (C * B x)).Halted
    rw [hfirst]
    rfl
  have hr : prep.runList (C * B x) (prep.initialConfig x).tapes = [c.withState none] := by
    rw [runList_ofDeterministic]
    change [loader.runFrom (loader.initCfg x) (C * B x)] = _
    rw [hfirst]
  have hgword (j : Fin 3) : c.workTapes (certificateTapes K scratch j) =
      tapeOfList (![encUnary (n x), [], []] j) := by
    have h := parityWorkWords_aux timed reserve bound overhead x (j.castAdd 2)
    change tapeOfList (Fin.append (parityWorkWords timed reserve bound overhead x) (fun _ => [])
      ((Fin.natAdd K (j.castAdd 2)).castAdd scratch)) = _
    rw [Fin.append_left, h]
    fin_cases j <;> rfl
  have hguess := parityCertificateScanner_runs (certificateTapes K scratch) c (n x)
    hgword (fun _ => rfl) rfl
  have hgs : ∀ a ∈ prep.runList (C * B x) (prep.initialConfig x).tapes,
      guess.HaltsWithin (guessTime x) (a.withState (some guess.initial)) := by
    rw [hr]
    rintro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact hguess.1
  have hl := hprep.seq hp hg (prep.initialConfig x) (C * B x) (guessTime x) hgs
  have hends : (phase.runList (C * B x + guessTime x) (phase.initialConfig x).tapes).Perm
      ((BitString.enumList (n x)).map fun v =>
        (scannedCfg scratch timed reserve bound overhead x (n x) v).withState none) := by
    change (runList (prep.seq guess) _ (Sequential.left guess (prep.initialConfig x)).tapes).Perm _
    rw [runList_seq _ _ _ _ _ hprep hgs, hr, List.flatMap_singleton]
    refine (hguess.2.map (fun q => q.mapState (Option.map Sum.inr))).trans ?_
    rw [List.map_map]
    apply List.Perm.of_eq
    exact List.map_congr_left (fun _ _ => rfl)
  have hfix (result : Cfg ((K + 5) + scratch) Bool _ x)
      (hr : result ∈ phase.runList (C * B x + guessTime x) (phase.initialConfig x).tapes) :
      ∃ v ∈ BitString.enumList (n x),
        (scannedCfg scratch timed reserve bound overhead x (n x) v).withState none = result :=
    List.mem_map.mp (hends.mem_iff.mp hr)
  let finish (a : Cfg ((K + 5) + scratch) Bool (Q ⊕ ParityCertificateState) x) :
      Cfg ((K + 5) + scratch) Bool Unit x :=
    (attach.runFrom (a.withState (some attach.q₀)) (attachTime x)).withState none
  have success (v : List Bool) (hv : v ∈ BitString.enumList (n x)) :
      let b := scannedCfg scratch timed reserve bound overhead x (n x) v
      attach.runFrom (b.withState (some attach.q₀)) (attachTime x) =
        (parityPreparedCfg scratch timed reserve bound overhead x v).withState none := by
    intro b
    have outside (i : Fin 5) (hi : 3 ≤ i.val) : b.workTapes (auxTapes K scratch i) =
        tapeOfList (parityWorkWords timed reserve bound overhead x (Fin.natAdd K i)) := by
      have hn : auxTapes K scratch i ∉ Set.range (certificateTapes K scratch) := by
        rintro ⟨j, hj⟩
        have h := congrArg (fun z : Fin ((K + 5) + scratch) => z.val) hj
        change K + j.val = K + i.val at h
        omega
      exact scannedCfg_workTape scratch timed reserve bound overhead x (n x) v _ hn
    have hw (j : Fin 3) : b.workTapes (attachmentTapes K scratch j) =
        tapeOfList (![v, [], delimit x] j) := by
      fin_cases j
      · change b.workTapes (certificateTapes K scratch 2) = tapeOfList v
        exact embed_workTapes_embed ..
      · change b.workTapes (auxTapes K scratch 4) = tapeOfList []
        rw [outside 4 (by decide), parityWorkWords_aux]
        rfl
      · change b.workTapes (auxTapes K scratch 3) = tapeOfList (delimit x)
        rw [outside 3 (by decide), parityWorkWords_aux]
        rfl
    have hh (j : Fin 3) : b.workTapePos (attachmentTapes K scratch j) = 0 := by
      change (embed (certificateTapes K scratch) (guessReadReady c.inputPos (n x) v)
        c.workTapes c.workTapePos).workTapePos (attachmentTapes K scratch j) = 0
      simp only [embed]
      split <;> rfl
    have hhLen := BitString.length_of_mem_enumList hv
    change attach.runFrom (b.withState (some attach.q₀))
      (5 * n x + 2 * (delimit x).length + 19) = _
    rw [← hhLen]
    exact parityAttachCertificate_run _ _ b v hw hh
  -- A deterministic continuation is run once for each certificate occurrence.
  have hrun (b : Cfg ((K + 5) + scratch) Bool _ x)
      (hb : b ∈ phase.runList (C * B x + guessTime x) (phase.initialConfig x).tapes) :
      attach.runFrom (b.withState (some attach.q₀)) (attachTime x) =
        (finish b).withState none := by
    obtain ⟨v, hv, rfl⟩ := hfix b hb
    let run := attach.runFrom
      ((scannedCfg scratch timed reserve bound overhead x (n x) v).withState (some attach.q₀))
      (attachTime x)
    change run = (run.withState (none : Option Unit)).withState none
    have he : run = (parityPreparedCfg scratch timed reserve bound overhead x v).withState none :=
      success v hv
    rw [he]
    rfl
  have hs := haltsWithin_runList_seq_ofDeterministic attach (phase.initialConfig x)
    (hp.seq hg) hl finish hrun
  refine ⟨hs.1, ?_⟩
  change (runList (phase.seq (ofDeterministic attach)) _
    (Sequential.left (ofDeterministic attach) (phase.initialConfig x)).tapes).Perm _
  have he := hs.2
  change runList (phase.seq (ofDeterministic attach)) (C * B x + guessTime x + attachTime x)
    (Sequential.left (ofDeterministic attach) (phase.initialConfig x)).tapes = _ at he
  rw [he]
  refine (hends.map (fun b => (finish b).withState none)).trans ?_
  rw [List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro v hv
  have hraw := (hends.mem_iff.mpr (List.mem_map.mpr ⟨v, hv, rfl⟩))
  have h := (hrun _ hraw).symm.trans (success v hv)
  exact congrArg (fun c => c.withState none) h

/-- The buffered verifier reads its controller registers followed by the virtual word
and that word's left marker. -/
public def parityVerifierTapes (K scratch : ℕ) : Fin (K + 2) ↪ Fin ((K + 5) + scratch) :=
  let controller := (Fin.castAddEmb (n := K) 5).trans (Fin.castAddEmb scratch)
  let virtual := (⟨![3, 4], by decide⟩ : Fin 2 ↪ Fin 5).trans (auxTapes K scratch)
  Fin.Embedding.append (x := controller) (y := virtual) (by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    have he := congrArg (fun z : Fin ((K + 5) + scratch) => z.val) hj
    change K + ((![3, 4] : Fin 2 → Fin 5) j).val = i.val at he
    omega)

/-- The prepared configuration is exactly the existing virtual-input adapter's embedding of
an initialized transcript verifier on the framed diagonal input and the selected certificate. -/
public theorem parityPreparedCfg_view (scratch : ℕ) (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) (hreserve : ∀ i, layout.FreshTape (reserve i))
    (bound overhead : ℕ → ℕ) (x v : List Bool) :
    let small := parityVerifierCfg (input := delimit x ++ v) 1 timed reserve bound overhead x
    let large := parityPreparedCfg scratch timed reserve bound overhead x v
    viewCfg (parityVerifierTapes K scratch) large =
      (InputFromTape.config true (Config.emptyOracleEquiv.symm small) x large.inputPos).tapes := by
  intro small large
  let n := bound x.length / (overhead (undelimit x).length + 1) / ((undelimit x).length + 1)
  let c := scannedCfg scratch timed reserve bound overhead x n v
  have hleft (j : Fin K) : parityVerifierTapes K scratch (j.castAdd 2) =
      controllerTape scratch j := by
    simp only [parityVerifierTapes, Fin.Embedding.coe_append, Fin.append_left]
    rfl
  have hright (j : Fin 2) : parityVerifierTapes K scratch (Fin.natAdd K j) =
      auxTapes K scratch (![3, 4] j) := by
    simp only [parityVerifierTapes, Fin.Embedding.coe_append, Fin.append_right]
    rfl
  have hspos (i : Fin ((K + 5) + scratch)) : c.workTapePos i = 0 := by
    simp only [c, scannedCfg, embed]
    split <;> rfl
  have disjoint (j : Fin K) (i : Fin 5) : controllerTape scratch j ≠ auxTapes K scratch i := by
    intro eq
    have he := congrArg (fun z : Fin ((K + 5) + scratch) => z.val) eq
    change j.val = K + i.val at he
    omega
  have hbase (j : Fin K) : c.workTapes (controllerTape scratch j) =
      tapeOfList (parityWorkWords timed reserve bound overhead x (j.castAdd 5)) := by
    apply scannedCfg_workTape
    rintro ⟨i, hi⟩
    exact disjoint j (i.castAdd 2) hi.symm
  have hm : c.workTapes (auxTapes K scratch 4) = tapeOfList [] := by
    have hn : (Fin.natAdd K (4 : Fin 5)).castAdd scratch ∉ Set.range
        (certificateTapes K scratch) := by
      rintro ⟨j, hj⟩
      have he := congrArg (fun z : Fin ((K + 5) + scratch) => z.val) hj
      change K + j.val = K + 4 at he
      omega
    change c.workTapes ((Fin.natAdd K (4 : Fin 5)).castAdd scratch) = _
    rw [scannedCfg_workTape scratch timed reserve bound overhead x n v _ hn, parityWorkWords_aux]
    rfl
  have hblank := parityWorkWords_scanMarker timed reserve hreserve bound overhead x
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    induction i using Fin.addCases with
    | left j =>
      change large.workTapes (parityVerifierTapes K scratch (j.castAdd 2)) =
        (inCfg true small x).workTapes (j.castAdd 2)
      rw [hleft, inCfg_workTapes_castAdd]
      let gd := layout.read.guess 1
      let ports := attachmentTapes K scratch
      change (parityAttachedCfg ports (controllerTape scratch gd) c v).workTapes
        (controllerTape scratch j) = small.workTapes j
      have h1 (j : Fin K) : controllerTape scratch j ≠ ports 1 := disjoint j 4
      have h2 (j : Fin K) : controllerTape scratch j ≠ ports 2 := disjoint j 3
      by_cases hj : j = gd
      · rw [hj]
        simp only [parityAttachedCfg, Function.update_self, Function.update_of_ne (h1 gd),
          Function.update_of_ne (h2 gd), hspos, hbase gd]
        simp only [gd, hblank, tapeOfList_nil, small, parityVerifierCfg, Function.update_self]
        rfl
      · have ht : controllerTape scratch j ≠ controllerTape scratch gd := by
          intro h
          exact hj (Fin.ext (congrArg (fun z : Fin ((K + 5) + scratch) => z.val) h))
        simp only [parityAttachedCfg, Function.update_of_ne ht,
          Function.update_of_ne (h1 j), Function.update_of_ne (h2 j), hbase j]
        have hne : j ≠ layout.read.guess 1 := hj
        simp only [small, parityVerifierCfg, Function.update_of_ne hne]
    | right j =>
      change large.workTapes (parityVerifierTapes K scratch (Fin.natAdd K j)) =
        (inCfg true small x).workTapes (Fin.natAdd K j)
      rw [hright]
      let gd := layout.read.guess 1
      let ports := attachmentTapes K scratch
      fin_cases j
      · change (parityAttachedCfg ports (controllerTape scratch gd) c v).workTapes (ports 2) =
          (inCfg true small x).workTapes (Fin.natAdd K 0)
        have hn : ports 2 ≠ controllerTape scratch gd := Ne.symm (disjoint gd 3)
        rw [inCfg_workTapes_vip]
        simp only [parityAttachedCfg, Function.update_of_ne hn,
          Function.update_of_ne (ports.injective.ne (by decide : (2 : Fin 3) ≠ 1)),
          Function.update_self]
      · change (parityAttachedCfg ports (controllerTape scratch gd) c v).workTapes (ports 1) =
          (inCfg true small x).workTapes (Fin.natAdd K 1)
        have hn : ports 1 ≠ controllerTape scratch gd := Ne.symm (disjoint gd 4)
        have hnone : c.workTapes (ports 1) = tapeOfList [] := hm
        rw [inCfg_workTapes_flag]
        simp only [parityAttachedCfg, Function.update_of_ne hn, Function.update_self,
          Function.update_of_ne (ports.injective.ne (by decide : (1 : Fin 3) ≠ 2)),
          hspos, hnone, tapeOfList_nil]
        rfl
  · funext i
    change c.workTapePos (parityVerifierTapes K scratch i) = (inCfg true small x).workTapePos i
    rw [hspos]
    induction i using Fin.addCases <;> simp [inCfg, small, parityVerifierCfg]

end Cslib.Complexity.Diagonal
