/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.ProofTreeReplay
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.ReplayQuery
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.WeightGenerator
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.CompilerParametersSpace
import CslibFrontier.Computability.Machines.AuxPDA.PrefixQuery
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.WorkWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.MarkedWorkReset
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.LayerScan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.CodecWordMachines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordMoves
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Reverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer.Copy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size

-- The sweep uses ReplayBufferedQuery, replayQueryBudget,
-- the buffered-query constructors, length_encReplayWeightState_le,
-- and ReplayVisitReady.withState.
import all CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.NativeReplay

-- The sweep composes the cursor, reply and tally machines and uses ReplayVisitReady.writeWeight.
import all CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.NativeLayerQueries

/-!
# Native layer sweeps for semi-unbounded circuits

The evaluator uses the tally of all true gates in an isolated layer to check a sweep.
Each gate ID is visited once. A selected gate replays a proof tree and contributes its
weight. The expected count and sum force each selected replay to have minimum weight.
Recovering the next layer's minimum weights only needs such sweeps for its true children.

The implementation runs these operations on a counting auxiliary pushdown automaton. Its
correctness proofs account for rejected traces and for the work heads of every prefix.
-/

-- The evaluator uses these internal modules through `import all`.
set_option linter.privateModule false

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

open _root_.Turing _root_.Turing.CountingAuxPDA
open Cslib.BitString

variable {N k : ℕ} {input : List Bool}

open MultiTapeTM in
/-- Embedding preserves a head bound when the local and unselected tapes satisfy it. -/
private theorem abs_workTapePos_embed_le {small big : ℕ} {S : Type}
    (pad : Fin small ↪ Fin big) (cfg : Cfg small Bool S input)
    (cells : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ) (radius : ℕ)
    (hLocal : ∀ i, |cfg.workTapePos i| ≤ (radius : ℤ))
    (hOutside : ∀ i ∉ Set.range pad, |heads i| ≤ (radius : ℤ)) :
    ∀ i, |(embed pad cfg cells heads).workTapePos i| ≤ (radius : ℤ) := by
  intro i
  by_cases hi : i ∈ Set.range pad
  · obtain ⟨j, rfl⟩ := hi
    rw [embed_workTapePos_embed]
    exact hLocal j
  · rw [embed_workTapePos_of_notMem_range _ _ _ _ hi]
    exact hOutside i hi

private theorem ReplayVisitLayout.retained_ne_frame (layout : ReplayVisitLayout k) {i : Fin k}
    (hi : i ∈ [layout.gate.guess, layout.gate.status, layout.weight]) :
    i ≠ layout.gate.frame := fun he => (List.nodup_cons.mp layout.registers_nodup).1 (he ▸ hi)

private theorem ReplayVisitReady.of_frame_replaced {First Second : Type}
    {layout : ReplayVisitLayout k}
    {cfg : AuxPDA.Cfg k Bool Bool First input} {out : AuxPDA.Cfg k Bool Bool Second input}
    {pending : List (Fin N)} {weight : ReplayWeightState}
    (ready : ReplayVisitReady layout cfg pending weight) (word : List Bool)
    (hlen : word.length = N.size)
    (hstack : out.stack = cfg.stack) (hinput : out.tapes.inputPos = cfg.tapes.inputPos)
    (houtput : out.tapes.output = cfg.tapes.output)
    (hheads : out.tapes.workTapePos = cfg.tapes.workTapePos)
    (hframe : out.tapes.workTapes layout.gate.frame = tapeOfList word)
    (hrest : ∀ i, i ≠ layout.gate.frame → out.tapes.workTapes i = cfg.tapes.workTapes i) :
    ReplayVisitReady layout out pending weight := by
  have hst : out.tapes.workTapeSymbols layout.gate.status = some true := by
    change out.tapes.workTapes layout.gate.status (out.tapes.workTapePos layout.gate.status) = _
    rw [hrest _ (layout.retained_ne_frame (by simp)), hheads]
    exact ready.success
  have hweight := (hrest _ (layout.retained_ne_frame (by simp))).trans ready.weight_word
  obtain ⟨guess, hguess, hgw⟩ := ready.guess_word
  refine ⟨⟨hstack.trans ready.stack_eq, hst, hinput.trans ready.input_pos,
    houtput.trans ready.output_nil, ⟨word, hlen, hframe⟩, ?_, hweight, ?_, ?_⟩,
    ⟨guess, hguess, (hrest _ (layout.retained_ne_frame (by simp))).trans hgw⟩, ?_, ?_, ?_⟩
  · rw [hheads]; exact ready.frame_pos
  · rw [hheads]; exact ready.weight_pos
  · rw [hheads]; exact ready.status_pos
  · rw [hheads]; exact ready.guess_pos
  · intro i hi
    have he : i ≠ layout.gate.frame := fun he =>
      (layout.scratch_separate _ (by simp)) (he ▸ hi)
    exact (hrest i he).trans (ready.scratch_blank i hi)
  · intro i hi
    rw [hheads]
    exact ready.scratch_pos i hi

open MultiTapeTM in
private theorem ReplayBufferedQuery.mono {k : ℕ} {Q : Type}
    {tm : MultiTapeTM (k + 1) Bool Q} {request answer : List Bool} {clock space clock' space' : ℕ}
    (h : ReplayBufferedQuery tm input request answer clock space)
    (hc : clock ≤ clock') (hs : space ≤ space') :
    ReplayBufferedQuery tm input request answer clock' space' := by
  intro m layout tapes heads stack
  obtain ⟨fuel, hf, hhalt, hspace, trace, htrace⟩ := h layout tapes heads stack
  exact ⟨fuel, hf.trans hc, hhalt, hspace.trans (Nat.add_le_add_right hs _), trace, htrace⟩

section LayerExecution

variable {q level : ℕ} {State : Type} {D : LayeredSemiUnboundedCircuit (Fin N)}

private abbrev LayerGate (D : LayeredSemiUnboundedCircuit (Fin N)) (level : ℕ) :=
  {g : Fin N // D.layer g = level}

-- The physical scan advances through every gate ID. An out-of-layer slot has only skip.
private abbrev LayerSlot (D : LayeredSemiUnboundedCircuit (Fin N)) (level : ℕ) :=
  Option (LayerGate D level)

private def layerSlotOfGate (D : LayeredSemiUnboundedCircuit (Fin N)) (level : ℕ) (g : Fin N) :
    LayerSlot D level :=
  if h : D.layer g = level then some ⟨g, h⟩ else none

private theorem layerSlotOfGate_eq_some_iff (D : LayeredSemiUnboundedCircuit (Fin N))
    (level : ℕ) (a : Fin N) (g : LayerGate D level) :
    layerSlotOfGate D level a = some g ↔ a = g.val := by
  constructor
  · intro h
    by_cases ha : D.layer a = level
    · rw [layerSlotOfGate, dite_eq_left ha] at h
      exact congrArg Subtype.val (Option.some.inj h)
    · rw [layerSlotOfGate, dite_eq_right ha] at h
      contradiction
  · rintro rfl
    simp [layerSlotOfGate, g.property]

private def indexedLayerSlots (D : LayeredSemiUnboundedCircuit (Fin N)) (level : ℕ) :
    List (LayerSlot D level) :=
  (List.finRange N).map (layerSlotOfGate D level)

private abbrev layerReplayTapes (core capacity : ℕ) :
    Fin core ↪ Fin (core + 2 + 4 + capacity) :=
  Fin.castLEEmb (by omega)

open MultiTapeTM in
/-- Only the live registers other than the root matter when no gate is being replayed. -/
private def maskIdleReplayFrame {core : ℕ} {S : Type} (layout : ReplayVisitLayout core)
    (count : ℕ) (cfg : AuxPDA.Cfg core Bool Bool S input) : AuxPDA.Cfg core Bool Bool S input :=
  { cfg with
    tapes := { cfg.tapes with
      workTapes := Function.update cfg.tapes.workTapes layout.gate.frame
        (tapeOfList (List.replicate count.size true)) } }

open MultiTapeTM in
/-- Reusable scan tapes between callbacks. The saved seed is fixed, the accumulator may hold
the last tree's weight, and an absent cursor reply can leave the idle root word empty. -/
private structure NativeLayerScanData {core capacity N : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input)
    (r : LayerScanRegisters) (seed flag : List Bool) where
  replay : ∃ total, ReplayVisitReady layout
    (maskIdleReplayFrame layout N ⟨viewCfg (layerReplayTapes core capacity) cfg.tapes, cfg.stack⟩)
    ([] : List (Fin N)) ⟨seed, total⟩
  frame_word : ∃ word : List Bool, word.length ≤ N.size ∧
    cfg.tapes.workTapes (layerReplayTapes core capacity layout.gate.frame) = tapeOfList word
  cursor_word : cfg.tapes.workTapes (layerFrameLayout (core + 2) capacity 1) =
    tapeOfList (encLayerScanRegisters r)
  cursor_pos : cfg.tapes.workTapePos (layerFrameLayout (core + 2) capacity 1) = 0
  flag_word : cfg.tapes.workTapes
    (layerRegisterStoreLayout (core + 2) capacity (layerScanFlag (core := core)).castSucc 0) =
      tapeOfList flag
  flag_pos : cfg.tapes.workTapePos
    (layerRegisterStoreLayout (core + 2) capacity (layerScanFlag (core := core)).castSucc 0) = 0
  scratch : ∀ i, core + 1 ≤ i.val → i ≠ layerFrameLayout (core + 2) capacity 1 →
    cfg.tapes.workTapes i = (fun _ => none) ∧
      cfg.tapes.workTapePos i = if i = layerFrameLayout (core + 2) capacity 0 then 1 else 0

open MultiTapeTM in
private abbrev nativeLayerHasWeight {core capacity : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input)
    (seed : List Bool) (total : ℕ) : Prop :=
  cfg.tapes.workTapes (layerReplayTapes core capacity layout.weight) =
    tapeOfList (encReplayWeightState ⟨seed, total⟩)

open MultiTapeTM in
private abbrev NativeLayerScanReady {core capacity N : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input)
    (r : LayerScanRegisters) (seed : List Bool) :=
  NativeLayerScanData (N := N) layout cfg r seed (encBool (decide (r.cursor < r.limit)))

open MultiTapeTM in
/-- A full-width prepared root restores the replay invariant on the actual work tapes. -/
private theorem NativeLayerScanData.replay_ready {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag word : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (hlen : word.length = N.size)
    (hword : cfg.tapes.workTapes (layerReplayTapes core capacity layout.gate.frame) =
      tapeOfList word) :
    ∃ total, ReplayVisitReady layout
      (⟨viewCfg (layerReplayTapes core capacity) cfg.tapes, cfg.stack⟩ :
        AuxPDA.Cfg core Bool Bool S input) ([] : List (Fin N)) ⟨seed, total⟩ := by
  obtain ⟨total, hready⟩ := ready.replay
  refine ⟨total, hready.of_frame_replaced word hlen rfl rfl rfl rfl hword ?_⟩
  intro i hi
  exact (Function.update_of_ne hi _ _).symm

private def preparedLayerReplyWords (answer : Option (List Bool)) : Fin 4 → List Bool :=
  ![answer.getD [], (if answer.isSome then [true] else []), [], []]

open MultiTapeTM in
private theorem preparedLayerReplyWords_eq (ws : Fin 4 → List Bool) (answer : Option (List Bool))
    (hanswer : ws 2 = encSilentOption encBits answer) (hblank : ws 3 = []) :
    Function.update (installedLayerReplyWords ws) 2 [] = preparedLayerReplyWords answer := by
  funext i
  fin_cases i <;> cases answer <;>
    simp [installedLayerReplyWords, preparedLayerReplyWords, hanswer, hblank, encBits_apply]

private theorem layerGateInstallLayout_replay_separate {core capacity : ℕ}
    (root i : Fin core) (hi : i ≠ root) :
    layerReplayTapes core capacity i ∉
      Set.range (layerGateInstallLayout (capacity := capacity) root) := by
  rintro ⟨j, he⟩
  have hv := congrArg Fin.val he
  have hlt := i.isLt
  fin_cases j
  · exact hi (Fin.ext hv.symm)
  · change core = i.val at hv
    omega
  · change core + 5 = i.val at hv
    omega
  · change core + 1 = i.val at hv
    omega

open MultiTapeTM in
/-- Installing a cursor reply preserves the normalized scan data and only changes the idle
root and eligibility flag. A present reply gives a full-width word on the actual root tape. -/
private theorem NativeLayerScanData.prepare {core capacity : ℕ} {S T : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag) (answer : Option (List Bool))
    (hwidth : ∀ word, answer = some word → word.length = N.size) (state : Option T) :
    let e := layerGateInstallLayout (capacity := capacity) layout.gate.frame
    let prepared := ⟨embed e (wordsCfgAt input 0 state (preparedLayerReplyWords answer) [])
      cfg.tapes.workTapes cfg.tapes.workTapePos, cfg.stack⟩
    NativeLayerScanData (N := N) layout prepared r seed (if answer.isSome then [true] else []) ∧
      ∀ word, answer = some word →
        ∃ total, ReplayVisitReady layout
          (⟨viewCfg (layerReplayTapes core capacity) prepared.tapes, prepared.stack⟩ :
            AuxPDA.Cfg core Bool Bool T input) ([] : List (Fin N)) ⟨seed, total⟩ ∧
          prepared.tapes.workTapes (layerReplayTapes core capacity layout.gate.frame) =
            tapeOfList word := by
  intro e prepared
  let lift := layerReplayTapes core capacity
  let cursor := layerFrameLayout (core + 2) capacity 1
  let preTape := layerFrameLayout (core + 2) capacity 0
  have hzero : e 0 = lift layout.gate.frame := rfl
  have hnear {i : Fin (core + 2 + 4 + capacity)} (hi : core + 2 ≤ i.val) (hne : i ≠ e 2) :
      i ∉ Set.range e := by
    rintro ⟨j, rfl⟩
    fin_cases j
    · change core + 2 ≤ layout.gate.frame.val at hi
      have hlt := layout.gate.frame.isLt
      omega
    · change core + 2 ≤ core at hi
      omega
    · exact hne rfl
    · change core + 2 ≤ core + 1 at hi
      omega
  have hcursor : cursor ∉ Set.range e := hnear (by change core + 2 ≤ core + 2; omega)
    (by
      intro he
      have hv := congrArg Fin.val he
      change core + 2 = core + 5 at hv
      omega)
  obtain ⟨total, hreplay⟩ := ready.replay
  have hcore : ReplayVisitReady layout
      (maskIdleReplayFrame layout N ⟨viewCfg lift prepared.tapes, prepared.stack⟩)
      ([] : List (Fin N)) ⟨seed, total⟩ := by
    let masked := maskIdleReplayFrame layout N ⟨viewCfg lift prepared.tapes, prepared.stack⟩
    change ReplayVisitReady layout masked _ _
    refine hreplay.of_frame_replaced (List.replicate N.size true) (by simp) rfl
      hreplay.input_pos.symm hreplay.output_nil.symm ?_ (Function.update_self _ _ _) ?_
    · funext i
      change prepared.tapes.workTapePos (lift i) = cfg.tapes.workTapePos (lift i)
      by_cases hi : i = layout.gate.frame
      · subst i
        rw [← hzero, embed_workTapePos_embed]
        exact hreplay.frame_pos.symm
      · rw [embed_workTapePos_of_notMem_range _ _ _ _
          (layerGateInstallLayout_replay_separate _ _ hi)]
    · intro i hi
      change Function.update (fun j => prepared.tapes.workTapes (lift j)) layout.gate.frame
          (tapeOfList (List.replicate N.size true)) i =
        Function.update (fun j => cfg.tapes.workTapes (lift j)) layout.gate.frame
          (tapeOfList (List.replicate N.size true)) i
      rw [Function.update_of_ne hi, Function.update_of_ne hi]
      change (embed e _ cfg.tapes.workTapes cfg.tapes.workTapePos).workTapes (lift i) = _
      rw [embed_workTapes_of_notMem_range _ _ _ _ (layerGateInstallLayout_replay_separate _ _ hi)]
  have hroot : prepared.tapes.workTapes (lift layout.gate.frame) =
      tapeOfList (answer.getD []) := by
    change (embed e _ cfg.tapes.workTapes cfg.tapes.workTapePos).workTapes
      (lift layout.gate.frame) = _
    rw [← hzero, embed_workTapes_embed]
    rfl
  have hlen : (answer.getD []).length ≤ N.size := by
    cases ha : answer with
    | none => simp
    | some word => exact (hwidth word ha).le
  have hflag :
      e 1 = layerRegisterStoreLayout (core + 2) capacity
        (layerScanFlag (core := core)).castSucc 0 := rfl
  have hd : NativeLayerScanData (N := N) layout prepared r seed
      (if answer.isSome then [true] else []) := by
    refine ⟨⟨total, hcore⟩, ⟨_, hlen, hroot⟩, ?_, ?_, ?_, ?_, ?_⟩
    · change (embed e _ cfg.tapes.workTapes cfg.tapes.workTapePos).workTapes cursor = _
      rw [embed_workTapes_of_notMem_range _ _ _ _ hcursor]
      exact ready.cursor_word
    · change (embed e _ cfg.tapes.workTapes cfg.tapes.workTapePos).workTapePos cursor = _
      rw [embed_workTapePos_of_notMem_range _ _ _ _ hcursor]
      exact ready.cursor_pos
    · rw [← hflag, embed_workTapes_embed]
      rfl
    · rw [← hflag, embed_workTapePos_embed]
      rfl
    · intro i hi hcur
      by_cases he : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := he
        rw [embed_workTapes_embed, embed_workTapePos_embed]
        fin_cases j
        · change core + 1 ≤ layout.gate.frame.val at hi
          have hlt := layout.gate.frame.isLt
          omega
        · change core + 1 ≤ core at hi
          omega
        · have hp : e 2 ≠ preTape := by
            intro he
            have hv := congrArg Fin.val he
            change core + 5 = core + 2 + 2 at hv
            omega
          simpa [preparedLayerReplyWords, wordsCfgAt] using hp
        · have hp : e 3 ≠ preTape := by
            intro he
            have hv := congrArg Fin.val he
            change core + 1 = core + 2 + 2 at hv
            omega
          simpa [preparedLayerReplyWords, wordsCfgAt] using hp
      · rw [embed_workTapes_of_notMem_range _ _ _ _ he,
          embed_workTapePos_of_notMem_range _ _ _ _ he]
        exact ready.scratch i hi hcur
  refine ⟨hd, ?_⟩
  intro word hw
  have ht : prepared.tapes.workTapes (lift layout.gate.frame) = tapeOfList word := by
    rw [hroot, hw]
    rfl
  obtain ⟨t, ht'⟩ := hd.replay_ready (hwidth word hw) ht
  exact ⟨t, ht', ht⟩

/-- Every unary callback can run in the same bank at an iteration boundary. -/
private theorem NativeLayerScanData.query_bank {core capacity k : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag) (h : k ≤ capacity)
    (i : Fin (k + 1)) :
    let tape := layerQueryLayout (core + 2) capacity k h i.castSucc
    cfg.tapes.workTapes tape = (fun _ => none) ∧ cfg.tapes.workTapePos tape = 0 := by
  intro tape
  have hge : core + 2 + 3 ≤ tape.val := layerQueryLayout_val_ge (core + 2) capacity k h i
  have hstate : tape ≠ layerFrameLayout (core + 2) capacity 1 :=
    Fin.ne_of_val_ne (by change tape.val ≠ core + 2; omega)
  have hprefix : tape ≠ layerFrameLayout (core + 2) capacity 0 :=
    Fin.ne_of_val_ne (by change tape.val ≠ core + 2 + 2; omega)
  simpa only [ite_eq_right hprefix] using ready.scratch tape (by omega) hstate

private theorem NativeLayerScanData.framing_scratch {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag) (i : Fin 3) (hi : i ≠ 1) :
    let frames := layerFrameLayout (core + 2) capacity
    cfg.tapes.workTapes (frames i) = (fun _ => none) ∧
      cfg.tapes.workTapePos (frames i) = (if i = 0 then 1 else 0) := by
  intro frames
  have hBase : core + 1 ≤ (frames i).val := by
    fin_cases i
    · change core + 1 ≤ core + 2 + 2
      omega
    · exact False.elim (hi rfl)
    · change core + 1 ≤ core + 2 + 1
      omega
  obtain ⟨hw, hp⟩ := ready.scratch (frames i) hBase (frames.injective.ne hi)
  change cfg.tapes.workTapePos (frames i) = (if frames i = frames 0 then 1 else 0) at hp
  exact ⟨hw, by simpa only [frames.injective.eq_iff] using hp⟩

open MultiTapeTM in
/-- The raw cursor word and both framing tapes have the data and origins required by
the framed callback. -/
private theorem NativeLayerScanData.framing {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag) (i : Fin 3) :
    let framing := layerFrameLayout (core + 2) capacity
    cfg.tapes.workTapes (framing i) =
      (fun z => tapeOfList (![[], encLayerScanRegisters r, []] i) (z - (![1, 0, 0] i : ℤ))) ∧
      cfg.tapes.workTapePos (framing i) = ![1, 0, 0] i := by
  intro framing
  fin_cases i
  · obtain ⟨hw, hp⟩ := ready.framing_scratch 0 (by decide)
    exact ⟨by simpa using hw, hp⟩
  · change cfg.tapes.workTapes (framing 1) =
      (fun z => tapeOfList (encLayerScanRegisters r) (z - 0)) ∧
        cfg.tapes.workTapePos (framing 1) = 0
    simpa only [sub_zero] using And.intro ready.cursor_word ready.cursor_pos
  · obtain ⟨hw, hp⟩ := ready.framing_scratch 2 (by decide)
    exact ⟨by simpa using hw, hp⟩

open MultiTapeTM in
private theorem NativeLayerScanData.framing_blank {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag) (i : Fin 3) (hi : i ≠ 1) :
    cfg.tapes.workTapes (layerFrameLayout (core + 2) capacity i) = fun _ => none :=
  (ready.framing_scratch i hi).1

open MultiTapeTM in
/-- The encoded cursor tape determines the numeric registers. -/
private theorem NativeLayerScanData.register_eq {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r s : LayerScanRegisters} {seed otherSeed flag otherFlag : List Bool}
    (first : NativeLayerScanData (N := N) layout cfg r seed flag)
    (second : NativeLayerScanData (N := N) layout cfg s otherSeed otherFlag) : r = s :=
  encLayerScanRegisters.injective (tapeOfList_injective
    (first.cursor_word.symm.trans second.cursor_word))

open MultiTapeTM in
/-- The compiled replay and the idle scan both start their work heads within one cell
of the origin. -/
private theorem NativeLayerScanData.compiled_head_bound {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (horigin : ∀ i, |layout.origin i| ≤ 1) :
    ∀ i, |cfg.tapes.workTapePos i| ≤ 1 := by
  intro i
  let lift := layerReplayTapes core capacity
  by_cases hi : i.val < core
  · obtain ⟨_, hr⟩ := ready.replay
    let j : Fin core := ⟨i.val, hi⟩
    have hj : lift j = i := Fin.ext rfl
    rw [← hj]
    exact hr.abs_workTapePos_le 1 (fun i _ => horigin i) j
  · let flagTape := layerRegisterStoreLayout (core + 2) capacity
      (layerScanFlag (core := core)).castSucc 0
    by_cases he : i.val = core
    · have heq : i = flagTape := Fin.ext he
      rw [heq, ready.flag_pos]
      decide
    · have hge : core + 1 ≤ i.val := by omega
      by_cases hc : i = layerFrameLayout (core + 2) capacity 1
      · rw [hc, ready.cursor_pos]
        decide
      · rw [(ready.scratch i hge hc).2]
        split <;> decide

open MultiTapeTM in
/-- The idle scan invariant certifies the physical replay status register. -/
private theorem NativeLayerScanData.success {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag) :
    cfg.tapes.workTapeSymbols (layerReplayTapes core capacity layout.gate.status) = some true := by
  obtain ⟨_, replayed⟩ := ready.replay
  let lift := layerReplayTapes core capacity
  have hs := replayed.success
  change Function.update (fun i => cfg.tapes.workTapes (lift i)) layout.gate.frame
    (tapeOfList (List.replicate N.size true)) layout.gate.status
    (cfg.tapes.workTapePos (lift layout.gate.status)) = some true at hs
  rwa [Function.update_of_ne (layout.retained_ne_frame (by simp))] at hs

open MultiTapeTM in
private theorem NativeLayerScanData.withState {core capacity : ℕ} {S T : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag) (state : Option T) :
    NativeLayerScanData (N := N) layout ⟨cfg.tapes.withState state, cfg.stack⟩ r seed flag := by
  obtain ⟨t, hreplay⟩ := ready.replay
  exact ⟨⟨t, hreplay.withState state⟩, ready.frame_word, ready.cursor_word, ready.cursor_pos,
    ready.flag_word, ready.flag_pos, ready.scratch⟩

open MultiTapeTM in
/-- A completed replay replaces its own tapes and keeps the outer scanner's registers. -/
private theorem NativeLayerScanData.embedReplay {core capacity : ℕ} {S T : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {mid : AuxPDA.Cfg core Bool Bool T input}
    {r : LayerScanRegisters} {seed flag : List Bool} {total : ℕ}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (replayed : ReplayVisitReady layout mid ([] : List (Fin N)) ⟨seed, total⟩) :
    NativeLayerScanData (N := N) layout
      (mid.embedTapes (layerReplayTapes core capacity) cfg.tapes.workTapes cfg.tapes.workTapePos)
      r seed flag := by
  let lift := layerReplayTapes core capacity
  let out := mid.embedTapes lift cfg.tapes.workTapes cfg.tapes.workTapePos
  change NativeLayerScanData layout out r seed flag
  have houtside (i : Fin (core + 2 + 4 + capacity)) (hi : core ≤ i.val) :
      i ∉ Set.range lift := by
    rintro ⟨j, rfl⟩
    exact (Nat.not_le_of_lt j.isLt) hi
  have hwords (i : Fin (core + 2 + 4 + capacity)) (hi : core ≤ i.val) :
      out.tapes.workTapes i = cfg.tapes.workTapes i :=
    embed_workTapes_of_notMem_range _ _ _ _ (houtside i hi)
  have hheads (i : Fin (core + 2 + 4 + capacity)) (hi : core ≤ i.val) :
      out.tapes.workTapePos i = cfg.tapes.workTapePos i :=
    embed_workTapePos_of_notMem_range _ _ _ _ (houtside i hi)
  have hview : viewCfg lift out.tapes = mid.tapes :=
    viewCfg_embed lift mid.tapes cfg.tapes.workTapes cfg.tapes.workTapePos
  obtain ⟨word, hlen, hw⟩ := replayed.frame_word
  refine ⟨?_, ⟨word, hlen.le, (embed_workTapes_embed lift _ _ _ _).trans hw⟩,
    (hwords _ (by change core ≤ core + 2; omega)).trans ready.cursor_word,
    (hheads _ (by change core ≤ core + 2; omega)).trans ready.cursor_pos,
    (hwords _ (Nat.le_refl core)).trans ready.flag_word,
    (hheads _ (Nat.le_refl core)).trans ready.flag_pos, ?_⟩
  · rw [hview]
    refine ⟨total, replayed.of_frame_replaced _ (List.length_replicate) rfl rfl rfl rfl
      (Function.update_self _ _ _) ?_⟩
    intro i hi
    exact Function.update_of_ne hi _ _
  · intro i hi hc
    obtain ⟨hw, hh⟩ := ready.scratch i hi hc
    exact ⟨(hwords i (by omega)).trans hw, (hheads i (by omega)).trans hh⟩

open MultiTapeTM in
/-- Updating the cursor or the loop flag leaves the saved root, seed, and bank intact. -/
private theorem NativeLayerScanData.writeRegisters {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (next : LayerScanRegisters) (nextFlag : List Bool) :
    let cursor := layerFrameLayout (core + 2) capacity 1
    let guard := layerRegisterStoreLayout (core + 2) capacity
      (layerScanFlag (core := core)).castSucc 0
    let out := { cfg with
      tapes := { cfg.tapes with
        workTapes := Function.update
          (Function.update cfg.tapes.workTapes cursor (tapeOfList (encLayerScanRegisters next)))
          guard (tapeOfList nextFlag) } }
    NativeLayerScanData (N := N) layout out next seed nextFlag := by
  intro cursor guard out
  let lift := layerReplayTapes core capacity
  have hcg : cursor ≠ guard := by
    intro he
    have hv := congrArg Fin.val he
    change core + 2 = core at hv
    omega
  have hkeep (i : Fin (core + 2 + 4 + capacity)) (hc : i ≠ cursor) (hg : i ≠ guard) :
      out.tapes.workTapes i = cfg.tapes.workTapes i := by
    change Function.update (Function.update cfg.tapes.workTapes cursor
      (tapeOfList (encLayerScanRegisters next))) guard (tapeOfList nextFlag) i = _
    rw [Function.update_of_ne hg, Function.update_of_ne hc]
  have hcore (i : Fin core) :
      out.tapes.workTapes (lift i) = cfg.tapes.workTapes (lift i) := by
    apply hkeep
    · intro he
      have hv := congrArg Fin.val he
      change i.val = core + 2 at hv
      have := i.isLt
      omega
    · intro he
      exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val he)
  have hv : viewCfg lift out.tapes = viewCfg lift cfg.tapes :=
    Cfg.ext rfl rfl (funext hcore) rfl rfl
  obtain ⟨word, hlen, hword⟩ := ready.frame_word
  refine ⟨?_, ⟨word, hlen, (hcore _).trans hword⟩, ?_, ready.cursor_pos, ?_,
    ready.flag_pos, ?_⟩
  · change ∃ total, ReplayVisitReady layout
      (maskIdleReplayFrame layout N ⟨viewCfg lift out.tapes, cfg.stack⟩)
      ([] : List (Fin N)) ⟨seed, total⟩
    rw [hv]
    exact ready.replay
  · change Function.update (Function.update cfg.tapes.workTapes cursor
      (tapeOfList (encLayerScanRegisters next))) guard (tapeOfList nextFlag) cursor = _
    rw [Function.update_of_ne hcg, Function.update_self]
  · exact Function.update_self _ _ _
  · intro i hi hcur
    have hguard : i ≠ guard := by
      intro he
      rw [he] at hi
      change core + 1 ≤ core at hi
      omega
    obtain ⟨hw, hp⟩ := ready.scratch i hi hcur
    exact ⟨(hkeep i hcur hguard).trans hw, hp⟩

open MultiTapeTM in
/-- Writing just the cursor preserves the idle root, flag, and callback workspace. -/
private theorem NativeLayerScanData.writeCursor {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (next : LayerScanRegisters) :
    let cursor := layerFrameLayout (core + 2) capacity 1
    let data := { cfg.tapes with
      workTapes := Function.update cfg.tapes.workTapes cursor
        (tapeOfList (encLayerScanRegisters next)) }
    NativeLayerScanData (N := N) layout ⟨data, cfg.stack⟩ next seed flag := by
  intro cursor data
  let guard :=
    layerRegisterStoreLayout (core + 2) capacity (layerScanFlag (core := core)).castSucc 0
  have hg : guard ≠ cursor := by
    intro he
    have hv := congrArg Fin.val he
    change core = core + 2 at hv
    omega
  have hsame : data.workTapes guard = tapeOfList flag :=
    (Function.update_of_ne hg _ _).trans ready.flag_word
  have hdata := ready.writeRegisters next flag
  change NativeLayerScanData (N := N) layout
    ⟨{ data with workTapes := Function.update data.workTapes guard (tapeOfList flag) }, cfg.stack⟩
    next seed flag at hdata
  rwa [← hsame, Function.update_eq_self] at hdata

open MultiTapeTM in
/-- The successful tally update restores the scanner invariant at the recorded cursor. -/
private theorem NativeLayerScanData.recordReplay {core capacity : ℕ} {S T U : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {mid : AuxPDA.Cfg core Bool Bool T input}
    {r : LayerScanRegisters} {seed flag : List Bool} {total : ℕ}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (replayed : ReplayVisitReady layout mid ([] : List (Fin N)) ⟨seed, total⟩)
    (state : Option U) :
    let embedded := mid.embedTapes (layerReplayTapes core capacity)
      cfg.tapes.workTapes cfg.tapes.workTapePos
    let done := { embedded.tapes with
      workTapes := Function.update embedded.tapes.workTapes (layerFrameLayout (core + 2) capacity 1)
        (tapeOfList (encLayerScanRegisters (r.record total))) }
    let out := ⟨done.withState state, embedded.stack⟩
    NativeLayerScanData (N := N) layout out (r.record total) seed flag ∧
      nativeLayerHasWeight layout out seed total := by
  intro embedded done out
  refine ⟨((ready.embedReplay replayed).writeCursor (r.record total)).withState state, ?_⟩
  let lift := layerReplayTapes core capacity
  let cursor := layerFrameLayout (core + 2) capacity 1
  have hne : lift layout.weight ≠ cursor := by
    intro he
    have hv := congrArg Fin.val he
    change layout.weight.val = core + 2 at hv
    have hi := layout.weight.isLt
    omega
  change Function.update embedded.tapes.workTapes cursor
    (tapeOfList (encLayerScanRegisters (r.record total))) (lift layout.weight) = _
  rw [Function.update_of_ne hne]
  change (embed lift mid.tapes cfg.tapes.workTapes cfg.tapes.workTapePos).workTapes
    (lift layout.weight) = _
  rw [embed_workTapes_embed]
  exact replayed.weight_word

open MultiTapeTM in
/-- Reset the weight on the actual prepared tapes. The unique complete trace produces the
zero-total core configuration used to start the selected root replay. -/
private theorem NativeLayerScanData.reset_runBranch {core capacity k : ℕ} {S Q : Type}
    {layout : ReplayVisitLayout core} {r : LayerScanRegisters} {seed flag : List Bool} {total : ℕ}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (prepared : ReplayVisitReady layout
      ⟨viewCfg (layerReplayTapes core capacity) cfg.tapes, cfg.stack⟩
      ([] : List (Fin N)) ⟨seed, total⟩)
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) (clock space : ℕ)
    (hquery : ReplayBufferedQuery tm input (encReplayWeightState ⟨seed, total⟩)
      (encReplayWeightState ⟨seed, 0⟩) clock space) :
    let kept : Fin core ↪ Fin (core + 2) := Fin.castLEEmb (by omega)
    let lift := layerReplayTapes core capacity
    let current : AuxPDA.Cfg core Bool Bool S input := ⟨viewCfg lift cfg.tapes, cfg.stack⟩
    let next := { current with
      tapes := { current.tapes with
        workTapes := Function.update current.tapes.workTapes layout.weight
          (tapeOfList (encReplayWeightState ⟨seed, 0⟩)) } }
    let embedded := next.embedTapes lift cfg.tapes.workTapes cfg.tapes.workTapePos
    let machine := resetNativeLayerReplayWeight tm h (kept layout.weight)
    let start := Sequential.start machine cfg
    let done := ⟨embedded.tapes.withState none, embedded.stack⟩
    let word := encReplayWeightState ⟨seed, total⟩
    let answer := encReplayWeightState ⟨seed, 0⟩
    let pack := 6 * word.length + 15
    let store := (2 + 3 * (word.length + 1) + 1) + (3 * answer.length + 10)
    let clear := replayReplyClearClock answer (delimit word)
    ReplayVisitReady layout next ([] : List (Fin N)) ⟨seed, 0⟩ ∧
      machine.HaltsWithin (pack + clock + (store + clear)) start ∧
      (∃ trace, machine.runBranch start trace = some done ∧
        ∀ other out, machine.runBranch start other = some out → out.Halted →
          other = trace ∧ out = done) ∧
      ∀ {radius : ℕ}, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (radius + pack)
              (max 1 radius + (space + (core + 2 + 4 + capacity - (k + 1 + 1)))) +
              (store + clear) : ℕ) := by
  intro kept lift current next embedded machine start done word answer pack store clear
  have he : current.embedTapes lift cfg.tapes.workTapes cfg.tapes.workTapePos = cfg :=
    AuxPDA.Cfg.ext (embed_viewCfg lift cfg.tapes) rfl
  obtain ⟨hn, hc, ⟨trace, ht, _⟩, hs⟩ :=
    resetNativeLayerReplayWeight_runBranch tm h kept layout current ⟨seed, total⟩ prepared
      cfg.tapes.workTapes cfg.tapes.workTapePos
      (fun i => (ready.query_bank h i).1) (fun i => (ready.query_bank h i).2)
      ready.framing_blank (fun i _ => (ready.framing i).2) clock space hquery
  change machine.HaltsWithin _ (Sequential.start machine
    (current.embedTapes lift cfg.tapes.workTapes cfg.tapes.workTapePos)) at hc
  change machine.runBranch (Sequential.start machine
    (current.embedTapes lift cfg.tapes.workTapes cfg.tapes.workTapePos)) trace = some done at ht
  rw [he] at hc ht
  refine ⟨hn, hc, ⟨trace, ht, ?_⟩, ?_⟩
  · intro other out hr hh
    let reg := (kept layout.weight).castSucc
    let query := layerQueryLayout (core + 2) capacity k h
    let framing := layerRegisterFrameLayout (core + 2) capacity reg
    let copy := layerRegisterStoreLayout (core + 2) capacity reg
    have hi := runBranch_unique_of_actions_length_le_one machine
      (updateFramedReplayRegister_actions_length_le_one tm query framing copy) hr ht hh rfl
    exact ⟨hi, Option.some.inj ((hi ▸ hr).symm.trans ht)⟩
  · intro radius hrad trace out hr
    have hrad' : ∀ i, |(current.embedTapes lift cfg.tapes.workTapes
        cfg.tapes.workTapePos).tapes.workTapePos i| ≤ (radius : ℤ) := by
      rw [he]
      exact hrad
    exact hs hrad' trace out ((congrArg (Sequential.start machine) he).symm ▸ hr)

open MultiTapeTM in
private def layerRecordClock (weight : ReplayWeightState) (r : LayerScanRegisters) (clock : ℕ) :
    ℕ :=
  packedLayerUpdateClock (encReplayWeightState weight) (encLayerScanRegisters r)
    (encLayerScanRegisters (r.record weight.total)) clock

open MultiTapeTM in
private def layerRecordRadius (weight : ReplayWeightState) (r : LayerScanRegisters)
    (extra space radius : ℕ) : ℕ :=
  packedLayerUpdateRadius (encReplayWeightState weight) (encLayerScanRegisters r)
    (encLayerScanRegisters (r.record weight.total)) extra space radius

/-- A completed conditional continuation either retains the rejected status, or has
a successful replay prefix followed by occurrence zero and a trace of the continuation. -/
private theorem finishLayerContinuation_trace_cases {m : ℕ} {Replay Record : Type}
    (replay : CountingAuxPDA m Bool Bool Replay)
    (select : Option Bool → (Fin m → Option Bool) → Option Bool → Bool)
    (record : CountingAuxPDA m Bool Bool Record) (entry : AuxPDA.Cfg m Bool Bool Replay input)
    (trace : List ℕ)
    (out : AuxPDA.Cfg m Bool Bool (layerMachineState
      (replay.seq (dispatch (layerContinuationCase record) select))) input)
    (ho : out.Halted)
    (hrun : (replay.seq (dispatch (layerContinuationCase record) select)).runBranch
      (Sequential.left (dispatch (layerContinuationCase record) select) entry) trace = some out) :
    Dispatch.selected select out = false ∨
      ∃ before mid after last, trace = before ++ (0 :: after) ∧
        replay.runBranch entry before = some mid ∧ mid.Halted ∧
        Dispatch.selected select mid = true ∧
        record.runBranch (Sequential.start record mid) after = some last ∧ last.Halted ∧
        out = Sequential.right
          (Dispatch.embed (State := LayerContinuationState Record) true last) := by
  let CaseState := LayerContinuationState Record
  let final : AuxPDA.Cfg m Bool Bool (Option (Σ b : Bool, CaseState b)) input :=
    ⟨out.tapes.withState none, out.stack⟩
  have hout : Sequential.right (First := Replay) final = out :=
    AuxPDA.Cfg.ext (Cfg.ext ho.symm rfl rfl rfl rfl) rfl
  rw [← hout] at hrun
  obtain ⟨before, mid, after, ended, htrace, hm, hh, ht, he⟩ :=
    (finishLayerContinuation_runBranch_iff replay select record entry final rfl trace).mp hrun
  let phase := layerContinuationCase record
  let tag := Dispatch.selected select mid
  change AuxPDA.Cfg m Bool Bool (CaseState tag) input at ended
  change (phase tag).runBranch (Dispatch.start phase tag mid) after = some ended at ht
  change Dispatch.embed (State := CaseState) tag ended = final at he
  revert he ht ended
  generalize htag : tag = selected
  intro ended ht he
  have heh := (Dispatch.embed_halted_iff (State := CaseState) selected ended).mp
    (he ▸ (show final.Halted from rfl))
  cases selected with
  | false =>
    obtain ⟨_, _, _, hall⟩ := layerContinuationCase_rejected record mid
    obtain ⟨_, rfl⟩ := hall after ended ht heh
    apply Or.inl
    rw [← hout, ← he]
    exact htag
  | true =>
    exact Or.inr ⟨before, mid, after, ended, htrace, hm, hh,
      htag, ht, heh,
      hout.symm.trans (congrArg (Sequential.right (First := Replay)) he.symm)⟩

private theorem finishLayerStepIfSuccessful_trace_cases {m : ℕ} {Replay Record : Type}
    (replay : CountingAuxPDA m Bool Bool Replay) (status : Fin m)
    (record : CountingAuxPDA m Bool Bool Record) (entry : AuxPDA.Cfg m Bool Bool Replay input)
    (trace : List ℕ)
    (out : AuxPDA.Cfg m Bool Bool (layerMachineState
      (finishLayerStepIfSuccessful replay status record)) input)
    (ho : out.Halted)
    (hrun : (finishLayerStepIfSuccessful replay status record).runBranch
      (Sequential.left (runIfLayerStepSucceeded status record) entry) trace = some out) :
    out.tapes.workTapeSymbols status ≠ some true ∨
      ∃ before mid after last, trace = before ++ (0 :: after) ∧
        replay.runBranch entry before = some mid ∧ mid.Halted ∧
        mid.tapes.workTapeSymbols status = some true ∧
        record.runBranch (Sequential.start record mid) after = some last ∧ last.Halted ∧
        out = Sequential.right
          (Dispatch.embed (State := LayerContinuationState Record) true last) := by
  rcases finishLayerContinuation_trace_cases replay (layerSucceededChoice status) record
      entry trace out ho hrun with h | ⟨before, mid, after, last, hTrace, hRun, hHalt, h, hRest,
        hDone, hOut⟩
  · exact Or.inl fun hs => Bool.false_ne_true (h.symm.trans (beq_iff_eq.mpr hs))
  · exact Or.inr ⟨before, mid, after, last, hTrace, hRun, hHalt, beq_iff_eq.mp h,
      hRest, hDone, hOut⟩

open MultiTapeTM in
/-- On the physical scan layout, a successful root replay is followed by exactly one tally
update. Rejected root traces bypass the update, and the clock covers both outcomes. -/
private theorem NativeLayerScanData.replayAndRecord_runBranch
    {core capacity k : ℕ} {S Replay Q : Type}
    {layout : ReplayVisitLayout core} {r : LayerScanRegisters} {seed flag : List Bool}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (replay : CountingAuxPDA core Bool Bool Replay)
    (root : AuxPDA.Cfg core Bool Bool Replay input)
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity)
    (replayClock clock space updateClock : ℕ) (hreplay : replay.HaltsWithin replayClock root)
    (totalAt : AuxPDA.Cfg core Bool Bool Replay input → ℕ)
    (hready : ∀ trace out, replay.runBranch root trace = some out → out.Halted →
      out.tapes.workTapeSymbols layout.gate.status = some true →
      ReplayVisitReady layout out ([] : List (Fin N)) ⟨seed, totalAt out⟩)
    (hcallback : ∀ trace out, replay.runBranch root trace = some out → out.Halted →
      out.tapes.workTapeSymbols layout.gate.status = some true →
      let weight : ReplayWeightState := ⟨seed, totalAt out⟩
      ReplayBufferedQuery tm input (encLayerScanRecord (weight, r))
          (encLayerScanRegisters (r.record weight.total)) clock space ∧
        layerRecordClock weight r clock ≤ updateClock) :
    let kept : Fin core ↪ Fin (core + 2) := Fin.castLEEmb (by omega)
    let lift := layerReplayTapes core capacity
    let cells := cfg.tapes.workTapes
    let heads := cfg.tapes.workTapePos
    let record := recordNativeLayerSlot tm (kept layout.weight) h
    let finish := runIfLayerStepSucceeded (lift layout.gate.status) record
    let machine := replayAndRecordNativeLayerSlot replay kept layout.gate.status layout.weight tm h
    let start := Sequential.left finish (root.embedTapes lift cells heads)
    machine.HaltsWithin (replayClock + (max updateClock 1 + 1)) start ∧
      (∀ trace mid, replay.runBranch root trace = some mid → mid.Halted →
        mid.tapes.workTapeSymbols layout.gate.status = some true →
        ∃ out, out.Halted ∧
          NativeLayerScanData (N := N) layout (Sequential.right (First := Replay) out)
            (r.record (totalAt mid)) seed flag ∧
          ∃ after, machine.runBranch start (trace ++ (0 :: after)) =
            some (Sequential.right out) ∧
            ∀ other stopped, machine.runBranch start (trace ++ (0 :: other)) = some stopped →
              stopped.Halted → other = after ∧ stopped = Sequential.right out) ∧
      (∀ trace out, out.Halted →
        out.tapes.workTapeSymbols (lift layout.gate.status) = some true →
        machine.runBranch start trace = some (Sequential.right out) →
        ∃ before mid after, trace = before ++ (0 :: after) ∧
          replay.runBranch root before = some mid ∧ mid.Halted ∧
          mid.tapes.workTapeSymbols layout.gate.status = some true ∧
          NativeLayerScanData (N := N) layout (Sequential.right (First := Replay) out)
            (r.record (totalAt mid)) seed flag ∧
          nativeLayerHasWeight layout (Sequential.right (First := Replay) out)
            seed (totalAt mid)) ∧
      ∀ replayRadius recordRadius : ℕ,
        (∀ i, |heads i| ≤ (replayRadius : ℤ)) →
        (∀ trace out, replay.runBranch root trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (replayRadius : ℤ)) →
        (∀ trace out, replay.runBranch root trace = some out → out.Halted →
          out.tapes.workTapeSymbols layout.gate.status = some true →
          layerRecordRadius ⟨seed, totalAt out⟩ r
            (core + 2 + 4 + capacity - (k + 1 + 1)) space replayRadius ≤ recordRadius) →
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (max (replayRadius + 1) recordRadius : ℕ) := by
  intro kept lift cells heads record finish machine start
  let final (mid : AuxPDA.Cfg core Bool Bool Replay input) :=
    let embedded := mid.embedTapes lift cells heads
    let done := { embedded.tapes with
      workTapes := Function.update embedded.tapes.workTapes
        (layerFrameLayout (core + 2) capacity 1)
        (tapeOfList (encLayerScanRegisters (r.record (totalAt mid)))) }
    Dispatch.embed (State := LayerContinuationState (layerMachineState record)) true
      ⟨done.withState none, embedded.stack⟩
  have hblank (i : Fin (k + 1)) : cells (layerQueryLayout (core + 2) capacity k h i.castSucc) =
      fun _ => none := (ready.query_bank h i).1
  have hhead (i : Fin (k + 1)) : heads (layerQueryLayout (core + 2) capacity k h i.castSucc) =
      0 := (ready.query_bank h i).2
  have hpos (i : Fin 3) : heads (layerFrameLayout (core + 2) capacity i) = ![1, 0, 0] i :=
    (ready.framing i).2
  let extended := replay.extendTapes lift
  let status := lift layout.gate.status
  have hstatus (mid : AuxPDA.Cfg core Bool Bool Replay input) :
      (mid.embedTapes lift cells heads).tapes.workTapeSymbols status =
        mid.tapes.workTapeSymbols layout.gate.status :=
    embed_workTapeSymbols_embed lift mid.tapes cells heads layout.gate.status
  have hUnlift (trace out) (hr : extended.runBranch (root.embedTapes lift cells heads) trace =
      some out) :
      ∃ mid, replay.runBranch root trace = some mid ∧ mid.embedTapes lift cells heads = out :=
    Option.map_eq_some_iff.mp
      ((replay.runBranch_embedTapes lift cells heads root trace).symm.trans hr)
  have hRecord trace mid (hr : replay.runBranch root trace = some mid)
      (hh : mid.Halted) (hs : mid.tapes.workTapeSymbols layout.gate.status = some true) :=
    let ⟨hc, bound⟩ := hcallback trace mid hr hh hs
    let ⟨hTime, hTrace, hSpace⟩ := recordNativeLayerSlot_afterReplay tm h kept layout r
      ⟨seed, totalAt mid⟩ mid (hready trace mid hr hh hs) clock space hc cells heads
      hblank hhead ready.cursor_word ready.framing_blank hpos
    And.intro (hTime.mono bound) (And.intro hTrace (@hSpace))
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (finishLayerStepIfSuccessful extended status record).HaltsWithin _ _
    apply finishLayerStepIfSuccessful_haltsWithin extended status record _ replayClock updateClock
      (hreplay.embedTapes lift cells heads)
    intro trace out hr hh hf
    obtain ⟨mid, hm, rfl⟩ := hUnlift trace out hr
    exact (hRecord trace mid hm hh ((hstatus mid).symm.trans hf)).1
  · intro trace mid hr hh success
    let embedded := mid.embedTapes lift cells heads
    obtain ⟨_, ⟨after, hafter, hu⟩, _⟩ := hRecord trace mid hr hh success
    have he : extended.runBranch (root.embedTapes lift cells heads) trace = some embedded := by
      rw [replay.runBranch_embedTapes lift cells heads root trace, hr]
      rfl
    have hhalt : embedded.Halted := hh
    have htag : Dispatch.selected (layerSucceededChoice status) embedded = true := by
      change (embedded.tapes.workTapeSymbols status == some true) = true
      exact beq_iff_eq.mpr ((hstatus mid).trans success)
    refine ⟨final mid, rfl, (ready.recordReplay (hready trace mid hr hh success) none).1,
      after, ?_, ?_⟩
    · apply (finishLayerStepIfSuccessful_runBranch_iff extended status record
        (root.embedTapes lift cells heads) (final mid) rfl _).mpr
      refine ⟨trace, embedded, after, ?_⟩
      rw [htag]
      exact ⟨_, rfl, he, hhalt, hafter, rfl⟩
    · intro other stopped ho hstop
      obtain ⟨out, hrun, hh', rfl⟩ :=
        finishLayerStepIfSuccessful_suffix extended status record he hhalt htag stopped ho hstop
      obtain ⟨heq, rfl⟩ := hu other out hrun hh'
      exact ⟨heq, rfl⟩
  · intro trace out hout hsuccess hrun
    have hhalt : (Sequential.right (First := Replay) out).Halted :=
      Option.map_eq_none_iff.mpr hout
    obtain ⟨before, embedded, after, ended, htrace, hb, hh, hs, ht, he, heq⟩ :=
      (finishLayerStepIfSuccessful_trace_cases extended status record
        (root.embedTapes lift cells heads) trace (Sequential.right out) hhalt hrun).resolve_left
          (fun h => h hsuccess)
    obtain ⟨mid, hm, rfl⟩ := hUnlift before embedded hb
    have hmidHalted : mid.Halted := hh
    have hmidStatus := (hstatus mid).symm.trans hs
    obtain ⟨_, ⟨_, _, hall⟩, _⟩ := hRecord before mid hm hmidHalted hmidStatus
    obtain ⟨_, rfl⟩ := hall after ended ht he
    rw [heq]
    exact ⟨before, mid, after, htrace, hm, hmidHalted, hmidStatus,
      ready.recordReplay (hready before mid hm hmidHalted hmidStatus) none⟩
  · intro replayRadius recordRadius hheads hreplayPos hrecordPos
    have hextended (trace : List ℕ) out
        (hrun : extended.runBranch (root.embedTapes lift cells heads) trace = some out)
        (i : Fin (core + 2 + 4 + capacity)) :
        |out.tapes.workTapePos i| ≤ (replayRadius : ℤ) := by
      obtain ⟨mid, hm, rfl⟩ := hUnlift trace out hrun
      change |(embed lift mid.tapes cells heads).workTapePos i| ≤ (replayRadius : ℤ)
      exact abs_workTapePos_embed_le lift mid.tapes cells heads replayRadius
        (hreplayPos trace mid hm) (fun j _ => hheads j) i
    apply finishLayerStepIfSuccessful_abs_workTapePos_le extended status record
      (root.embedTapes lift cells heads) replayRadius recordRadius hextended
    intro trace out hrun hhalt hsuccess suffix next hnext i
    have hposOut := hextended trace out hrun
    obtain ⟨mid, hm, rfl⟩ := hUnlift trace out hrun
    have hmid : mid.Halted := hhalt
    have hstatusMid := (hstatus mid).symm.trans hsuccess
    obtain ⟨_, _, hspace⟩ := hRecord trace mid hm hmid hstatusMid
    exact (hspace hposOut suffix next hnext i).trans
      (Int.ofNat_le.mpr (hrecordPos trace mid hm hmid hstatusMid))

open MultiTapeTM in
private def layerResetClock (weight : ReplayWeightState) (clock : ℕ) : ℕ :=
  let word := encReplayWeightState weight
  let answer := encReplayWeightState weight.resetTotal
  6 * word.length + 15 + clock +
    ((2 + 3 * (word.length + 1) + 1) + (3 * answer.length + 10) +
      replayReplyClearClock answer (delimit word))

open MultiTapeTM in
private def layerResetRadius (weight : ReplayWeightState) (extra space radius : ℕ) : ℕ :=
  let word := encReplayWeightState weight
  let answer := encReplayWeightState weight.resetTotal
  max (radius + (6 * word.length + 15)) (max 1 radius + (space + extra)) +
    ((2 + 3 * (word.length + 1) + 1) + (3 * answer.length + 10) +
      replayReplyClearClock answer (delimit word))

open MultiTapeTM in
private abbrev nativePreparedReplayRoot {core capacity : ℕ} {S Replay : Type}
    (layout : ReplayVisitLayout core)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input) (seed : List Bool)
    (replay : CountingAuxPDA core Bool Bool Replay) : AuxPDA.Cfg core Bool Bool Replay input :=
  let view := viewCfg (layerReplayTapes core capacity) cfg.tapes
  ⟨{ view.withState (some replay.q₀) with
    workTapes := Function.update view.workTapes layout.weight
      (tapeOfList (encReplayWeightState ⟨seed, 0⟩)) }, cfg.stack⟩

open MultiTapeTM in
/-- On the selected branch, reset the replay total before visiting the prepared root.
Each successful root trace has one complete tally suffix, and every successful completion
records the weight of its root trace. -/
private theorem NativeLayerScanData.visit_runBranch
    {core capacity kz kr : ℕ} {S Replay Qz Qr : Type}
    {layout : ReplayVisitLayout core} {r : LayerScanRegisters} {seed flag : List Bool} {total : ℕ}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (prepared : ReplayVisitReady layout
      ⟨viewCfg (layerReplayTapes core capacity) cfg.tapes, cfg.stack⟩
      ([] : List (Fin N)) ⟨seed, total⟩)
    (replay : CountingAuxPDA core Bool Bool Replay)
    (resetTM : MultiTapeTM (kz + 1) Bool Qz) (hz : kz ≤ capacity)
    (recordTM : MultiTapeTM (kr + 1) Bool Qr) (hr : kr ≤ capacity)
    (resetClock resetSpace : ℕ)
    (hreset : ReplayBufferedQuery resetTM input (encReplayWeightState ⟨seed, total⟩)
      (encReplayWeightState ⟨seed, 0⟩) resetClock resetSpace) :
    let kept : Fin core ↪ Fin (core + 2) := Fin.castLEEmb (by omega)
    let lift := layerReplayTapes core capacity
    let reset := resetNativeLayerReplayWeight resetTM hz (kept layout.weight)
    let act := replayAndRecordNativeLayerSlot replay kept layout.gate.status layout.weight
      recordTM hr
    let machine := reset.seq act
    let start := Sequential.start machine cfg
    let root := nativePreparedReplayRoot layout cfg seed replay
    let resetCost := layerResetClock ⟨seed, total⟩ resetClock
    let resetRadius := layerResetRadius ⟨seed, total⟩
      (core + 2 + 4 + capacity - (kz + 1 + 1)) resetSpace
    ∀ (replayClock recordClock recordSpace updateClock : ℕ)
      (totalAt : AuxPDA.Cfg core Bool Bool Replay input → ℕ),
      replay.HaltsWithin replayClock root →
      (∀ trace out, replay.runBranch root trace = some out → out.Halted →
        out.tapes.workTapeSymbols layout.gate.status = some true →
        ReplayVisitReady layout out ([] : List (Fin N)) ⟨seed, totalAt out⟩) →
      (∀ trace out, replay.runBranch root trace = some out → out.Halted →
        out.tapes.workTapeSymbols layout.gate.status = some true →
        let weight : ReplayWeightState := ⟨seed, totalAt out⟩
        ReplayBufferedQuery recordTM input (encLayerScanRecord (weight, r))
            (encLayerScanRegisters (r.record weight.total)) recordClock recordSpace ∧
          layerRecordClock weight r recordClock ≤ updateClock) →
      machine.HaltsWithin (resetCost + (replayClock + (max updateClock 1 + 1))) start ∧
        (∃ resetTrace,
          (∀ before mid, replay.runBranch root before = some mid → mid.Halted →
            mid.tapes.workTapeSymbols layout.gate.status = some true →
            ∃ out, out.Halted ∧ NativeLayerScanData (N := N) layout out
              (r.record (totalAt mid)) seed flag ∧
              ∃ after, machine.runBranch start (resetTrace ++ (before ++ (0 :: after))) =
                some out ∧
                ∀ other stopped,
                  machine.runBranch start (resetTrace ++ (before ++ (0 :: other))) =
                    some stopped →
                  stopped.Halted → other = after ∧ stopped = out) ∧
          ∀ trace out, out.Halted →
            out.tapes.workTapeSymbols (lift layout.gate.status) = some true →
            machine.runBranch start trace = some out →
            ∃ before mid after, trace = resetTrace ++ (before ++ (0 :: after)) ∧
              replay.runBranch root before = some mid ∧ mid.Halted ∧
              mid.tapes.workTapeSymbols layout.gate.status = some true ∧
              NativeLayerScanData (N := N) layout out (r.record (totalAt mid)) seed flag ∧
              nativeLayerHasWeight layout out seed (totalAt mid)) ∧
        ∀ startRadius replayRadius recordRadius : ℕ,
          (∀ i, |cfg.tapes.workTapePos i| ≤ (startRadius : ℤ)) →
          startRadius ≤ replayRadius →
          (∀ trace out, replay.runBranch root trace = some out →
            ∀ i, |out.tapes.workTapePos i| ≤ (replayRadius : ℤ)) →
          (∀ trace out, replay.runBranch root trace = some out → out.Halted →
            out.tapes.workTapeSymbols layout.gate.status = some true →
            layerRecordRadius ⟨seed, totalAt out⟩ r
              (core + 2 + 4 + capacity - (kr + 1 + 1)) recordSpace replayRadius ≤
                recordRadius) →
          ∀ trace out, machine.runBranch start trace = some out →
            ∀ i, |out.tapes.workTapePos i| ≤
              (max (resetRadius startRadius) (max (replayRadius + 1) recordRadius) : ℕ) := by
  intro kept lift reset act machine start root resetCost resetRadius
    replayClock recordClock recordSpace updateClock totalAt hclock hready hcallback
  obtain ⟨_, hresetClock, ⟨resetTrace, hprefix, hall⟩, hresetPos⟩ :=
    ready.reset_runBranch prepared resetTM hz resetClock resetSpace hreset
  obtain ⟨hact, happend, hsplit, hactPos⟩ := ready.replayAndRecord_runBranch replay root recordTM hr
    replayClock recordClock recordSpace updateClock hclock totalAt hready hcallback
  let view := viewCfg lift cfg.tapes
  let answer := encReplayWeightState ⟨seed, 0⟩
  let next := { view with
    workTapes := Function.update view.workTapes layout.weight (tapeOfList answer) }
  let middle : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool (layerMachineState reset) input :=
    ⟨(embed lift next cfg.tapes.workTapes cfg.tapes.workTapePos).withState none, cfg.stack⟩
  let first := Sequential.start reset cfg
  change reset.runBranch first resetTrace = some middle at hprefix
  have hstart : start = Sequential.left act first := by
    exact Sequential.start_seq reset act cfg
  have hentry : Sequential.start act middle =
      Sequential.left
        (runIfLayerStepSucceeded (lift layout.gate.status) (recordNativeLayerSlot recordTM
          (kept layout.weight) hr))
        (root.embedTapes lift cfg.tapes.workTapes cfg.tapes.workTapePos) := by
    simp only [act, replayAndRecordNativeLayerSlot, finishLayerStepIfSuccessful,
      Sequential.start_seq]
    rfl
  have hphase : act.HaltsWithin (replayClock + (max updateClock 1 + 1))
      (Sequential.start act middle) := hentry.symm ▸ hact
  refine ⟨?_, ⟨resetTrace, ?_, ?_⟩, ?_⟩
  · rw [hstart]
    exact Sequential.haltsWithin_left_of_unique_first reset act hresetClock
      (fun trace out hrun hh => (hall trace out hrun hh).2) hphase
  · intro before mid hb hh hs
    obtain ⟨out, hhalt, hdata, after, hafter, hu⟩ := happend before mid hb hh hs
    let final := Sequential.right (First := Replay) out
    have hfinal : final.Halted := Option.map_eq_none_iff.mpr hhalt
    have hdone : (Sequential.right (First := layerMachineState reset) final).Halted :=
      Option.map_eq_none_iff.mpr hfinal
    have hd : Sequential.right (First := layerMachineState reset) final =
        ⟨final.tapes.withState none, final.stack⟩ :=
      AuxPDA.Cfg.ext (Cfg.ext hdone rfl rfl rfl rfl) rfl
    refine ⟨Sequential.right final, hdone, ?_, after, ?_, ?_⟩
    · rw [hd]
      exact hdata.withState none
    · rw [hstart]
      exact Sequential.runBranch_append reset act hprefix rfl (hentry.symm ▸ hafter)
    · intro other stopped ho hstop
      rw [hstart,
        Sequential.runBranch_suffix reset act hprefix (show middle.Halted from rfl)] at ho
      obtain ⟨settled, hsettled, rfl⟩ := Option.map_eq_some_iff.mp ho
      rw [hentry] at hsettled
      obtain ⟨heq, rfl⟩ := hu other settled hsettled (Option.map_eq_none_iff.mp hstop)
      exact ⟨heq, rfl⟩
  · intro trace out hh hs hrun
    rw [hstart] at hrun
    obtain ⟨initialTrace, mid, tail, final, ht, hb, hm, htail, hf, hout⟩ :=
      Sequential.exists_runBranch_split reset act hrun hh
    obtain ⟨rfl, rfl⟩ := hall initialTrace mid hb hm
    let finish := runIfLayerStepSucceeded (lift layout.gate.status)
      (recordNativeLayerSlot recordTM (kept layout.weight) hr)
    let last : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool (layerMachineState finish) input :=
      ⟨final.tapes.withState none, final.stack⟩
    have hfinal : final = Sequential.right (First := Replay) last :=
      AuxPDA.Cfg.ext (Cfg.ext hf rfl rfl rfl rfl) rfl
    rw [hfinal] at htail
    rw [hout, hfinal] at hs
    obtain ⟨before, out, after, hsuffix, hrunRoot, hhalt, hsuccess, hdata, hweight⟩ :=
      hsplit tail last rfl hs (hentry ▸ htail)
    refine ⟨before, out, after, ?_, hrunRoot, hhalt, hsuccess, ?_⟩
    · rw [ht, hsuffix]
    · rw [hout, hfinal]
      exact ⟨hdata.withState none, hweight⟩
  · intro startRadius replayRadius recordRadius hstartPos hrad hreplayPos hrecordPos
      trace out hrun
    rw [hstart] at hrun
    let bound := max (resetRadius startRadius) (max (replayRadius + 1) recordRadius)
    apply Sequential.runBranch_workTapePos reset act first
      (P := fun pos => ∀ i, |pos i| ≤ (bound : ℤ)) _ _ hrun
    · intro trace out hrun i
      exact (hresetPos hstartPos trace out hrun i).trans (Int.ofNat_le.mpr (le_max_left _ _))
    · intro trace out hrun hh suffix last hs i
      obtain ⟨_, rfl⟩ := hall trace out hrun hh
      change act.runBranch (Sequential.start act middle) suffix = some last at hs
      rw [hentry] at hs
      have hheads i : |cfg.tapes.workTapePos i| ≤ (replayRadius : ℤ) :=
        (hstartPos i).trans (Int.ofNat_le.mpr hrad)
      exact (hactPos replayRadius recordRadius hheads hreplayPos hrecordPos suffix last hs i).trans
        (Int.ofNat_le.mpr (le_max_right _ _))

open MultiTapeTM in
private theorem NativeLayerScanData.skip_runBranch {core capacity k : ℕ} {S Q : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) (clock space : ℕ)
    (hquery : ReplayBufferedQuery tm input (encLayerScanRegisters r)
      (encLayerScanRegisters r.skip) clock space) :
    let word := encLayerScanRegisters r
    let answer := encLayerScanRegisters r.skip
    let cursor := layerFrameLayout (core + 2) capacity 1
    let machine := skipNativeLayerSlot (base := core + 2) tm h
    let start := Sequential.start machine cfg
    let data := { cfg.tapes with
      workTapes := Function.update cfg.tapes.workTapes cursor (tapeOfList answer) }
    let done := ⟨data.withState none, cfg.stack⟩
    let pack := 6 * word.length + 15
    let store := (2 + 3 * (word.length + 1) + 1) + (3 * answer.length + 10)
    let clear := replayReplyClearClock answer (delimit word)
    machine.HaltsWithin (pack + clock + (store + clear)) start ∧
      (∃! trace, machine.runBranch start trace = some done) ∧
      NativeLayerScanData (N := N) layout done r.skip seed flag ∧
      ∀ {radius : ℕ}, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (radius + pack)
              (max 1 radius + (space + (core + 2 + 4 + capacity - (k + 1 + 1)))) +
              (store + clear) : ℕ) := by
  intro word answer cursor machine start data done pack store clear
  let query := layerQueryLayout (core + 2) capacity k h
  let framing := layerFrameLayout (core + 2) capacity
  let copy := layerStoreLayout (core + 2) capacity
  have hshared : framing 0 = query (Fin.last (k + 1)) :=
    Fin.ext (layerQueryLayout_prefix_val _ _ _ h).symm
  have hsource : copy 1 = query (Fin.last k).castSucc :=
    Fin.ext (layerQueryLayout_answer_val _ _ _ h).symm
  obtain ⟨_, hreplay⟩ := ready.replay
  obtain ⟨hc, hr, hw⟩ := updateFramedReplayRegister_fromCfg tm query framing copy hshared
    (layerQueryLayout_separate _ _ _ h (Fin.last (core + 2)))
    (layerQueryLayout_target_outside _ _ _ h (Fin.last (core + 2))) hsource rfl
    word word answer clock space hquery cfg hreplay.input_pos hreplay.output_nil
    (fun i => (ready.framing i).1) (fun i => (ready.framing i).2)
    ready.cursor_word ready.cursor_pos (fun i => (ready.query_bank h i).1)
    (fun i => (ready.query_bank h i).2)
  exact ⟨hc, hr, (ready.writeCursor r.skip).withState none, hw⟩

open MultiTapeTM in
private theorem NativeLayerScanData.refresh_guard_runBranch {core capacity k : ℕ} {S Q : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) (clock space : ℕ)
    (hquery : ReplayBufferedQuery tm input (encLayerScanRegisters r)
      (encBool (decide (r.cursor < r.limit))) clock space) :
    let word := encLayerScanRegisters r
    let answer := encBool (decide (r.cursor < r.limit))
    let more := layerScanFlag (core := core)
    let guard := layerRegisterStoreLayout (core + 2) capacity more.castSucc 0
    let machine := writeNativeLayerMore tm h more
    let start := Sequential.start machine cfg
    let data := { cfg.tapes with
      workTapes := Function.update cfg.tapes.workTapes guard (tapeOfList answer) }
    let done := ⟨data.withState none, cfg.stack⟩
    let pack := 6 * word.length + 15
    let store := (2 + 3 * (flag.length + 1) + 1) + (3 * answer.length + 10)
    let clear := replayReplyClearClock answer (delimit word)
    machine.HaltsWithin (pack + clock + (store + clear)) start ∧
      (∃ trace, machine.runBranch start trace = some done ∧
        ∀ other out, machine.runBranch start other = some out → out.Halted →
          other = trace ∧ out = done) ∧
      NativeLayerScanReady (N := N) layout done r seed ∧
      done.tapes.workTapes (layerReplayTapes core capacity layout.weight) =
        cfg.tapes.workTapes (layerReplayTapes core capacity layout.weight) ∧
      ∀ {radius : ℕ}, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (radius + pack)
              (max 1 radius + (space + (core + 2 + 4 + capacity - (k + 1 + 1)))) +
              (store + clear) : ℕ) := by
  intro word answer more guard machine start data done pack store clear
  obtain ⟨_, hreplay⟩ := ready.replay
  obtain ⟨hc, ⟨trace, hr, _⟩, _, hw⟩ :=
    writeNativeLayerMore_runBranch tm h more r flag clock space hquery
      cfg hreplay.input_pos hreplay.output_nil (fun i => (ready.framing i).1)
      (fun i => (ready.framing i).2) ready.flag_word ready.flag_pos
      (fun i => (ready.query_bank h i).1) (fun i => (ready.query_bank h i).2)
  refine ⟨hc, ⟨trace, hr, ?_⟩, ?_, ?_, hw⟩
  · intro other out hrun hhalt
    have hdet := updateFramedReplayRegister_actions_length_le_one (input := input) tm
      (layerQueryLayout (core + 2) capacity k h) (layerFrameLayout (core + 2) capacity)
      (layerRegisterStoreLayout (core + 2) capacity more.castSucc)
    have he := runBranch_unique_of_actions_length_le_one machine hdet hrun hr hhalt rfl
    exact ⟨he, Option.some.inj ((he ▸ hrun).symm.trans hr)⟩
  · have hdata := ready.writeRegisters r answer
    have hsame : Function.update cfg.tapes.workTapes (layerFrameLayout (core + 2) capacity 1)
        (tapeOfList (encLayerScanRegisters r)) = cfg.tapes.workTapes := by
      rw [← ready.cursor_word, Function.update_eq_self]
    dsimp only at hdata
    rw [hsame] at hdata
    exact hdata.withState none
  · let weight := layerReplayTapes core capacity layout.weight
    have hne : weight ≠ guard := by
      intro he
      exact (Nat.ne_of_lt layout.weight.isLt) (congrArg Fin.val he)
    exact Function.update_of_ne hne _ _

open MultiTapeTM in
private def layerGuardClock (r : LayerScanRegisters) (flag : List Bool) (clock : ℕ) : ℕ :=
  let word := encLayerScanRegisters r
  let answer := encBool (decide (r.cursor < r.limit))
  let store := (2 + 3 * (flag.length + 1) + 1) + (3 * answer.length + 10)
  6 * word.length + 15 + clock + (store + replayReplyClearClock answer (delimit word))

open MultiTapeTM in
private def layerGuardRadius (r : LayerScanRegisters) (flag : List Bool)
    (extra space radius : ℕ) : ℕ :=
  let word := encLayerScanRegisters r
  let answer := encBool (decide (r.cursor < r.limit))
  let store := (2 + 3 * (flag.length + 1) + 1) + (3 * answer.length + 10)
  max (radius + (6 * word.length + 15)) (max 1 radius + (space + extra)) +
    (store + replayReplyClearClock answer (delimit word))


open MultiTapeTM in
/-- Compose a native gate visit with the guard refresh. A successful gate trace has
exactly one completed refresh and retains its replay weight. A rejected gate closes
the physical loop guard. -/
private theorem nativeLayerScanBody_runBranch
    {core capacity km : ℕ} {S GateStep Qm : Type}
    (layout : ReplayVisitLayout core)
    (gate : CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool GateStep)
    (moreTM : MultiTapeTM (km + 1) Bool Qm) (hm : km ≤ capacity)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input) (seed flag : List Bool)
    (gateClock gateRadius moreClock moreSpace moreLimit moreRadius : ℕ)
    (hclock : gate.HaltsWithin gateClock (Sequential.start gate cfg))
    (hspace : ∀ trace out, gate.runBranch (Sequential.start gate cfg) trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (gateRadius : ℤ)) :
    let m := core + 2 + 4 + capacity
    let lift := layerReplayTapes core capacity
    let status := lift layout.gate.status
    let more := layerScanFlag (core := core)
    let guardTape := layerRegisterStoreLayout (core + 2) capacity more.castSucc 0
    let guard := nativeLayerScanGuard status guardTape
    let body := nativeLayerScanBody gate layout.gate.status moreTM hm
    let entry := Sequential.start gate cfg
    let start := Sequential.start body cfg
    let gateReport (r : LayerScanRegisters) (trace : List ℕ) :=
      ∃ out, gate.runBranch entry trace = some out ∧ out.Halted ∧
        NativeLayerScanData (N := N) layout out r seed flag
    let report (r : LayerScanRegisters) (trace : List ℕ) :=
      ∃ out, body.runBranch start trace = some out ∧ out.Halted ∧
        NativeLayerScanReady (N := N) layout out r seed
    (∀ trace mid, gate.runBranch entry trace = some mid → mid.Halted →
      mid.tapes.workTapeSymbols status = some true →
      ∃ r, NativeLayerScanData (N := N) layout mid r seed flag) →
    (∀ r trace, gateReport r trace →
      ReplayBufferedQuery moreTM input (encLayerScanRegisters r)
          (encBool (decide (r.cursor < r.limit))) moreClock moreSpace ∧
        layerGuardClock r flag moreClock ≤ moreLimit ∧
        layerGuardRadius r flag (m - (km + 1 + 1)) moreSpace gateRadius ≤ moreRadius) →
    body.HaltsWithin (gateClock + (max moreLimit 1 + 1)) start ∧
      (∀ trace out, body.runBranch start trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (max (gateRadius + 1) moreRadius : ℕ)) ∧
      (∀ trace out, body.runBranch start trace = some out → out.Halted →
        (out.tapes.workTapeSymbols status ≠ some true ∧ Loop.test guard out = false) ∨
        ∃ (before : List ℕ) (mid : AuxPDA.Cfg m Bool Bool GateStep input)
            (r : LayerScanRegisters),
          gate.runBranch entry before = some mid ∧ mid.Halted ∧
          NativeLayerScanData (N := N) layout mid r seed flag ∧
          NativeLayerScanReady (N := N) layout out r seed ∧
          out.tapes.workTapes (lift layout.weight) = mid.tapes.workTapes (lift layout.weight)) ∧
      (∀ r before, gateReport r before → ∃ trace, report r trace) ∧
      ∀ r, (∃! before, gateReport r before) → ∃! trace, report r trace := by
  intro m lift status more guardTape guard body entry start gateReport report hready hquery
  let record := writeNativeLayerMore moreTM hm more
  let finish := runIfLayerStepSucceeded status record
  let CaseState := LayerContinuationState (layerMachineState record)
  let wrap (out : AuxPDA.Cfg m Bool Bool (layerMachineState record) input) :
      AuxPDA.Cfg m Bool Bool (layerMachineState body) input :=
    Sequential.right (Dispatch.embed (State := CaseState) true out)
  have hbody : start = Sequential.left finish entry := by
    exact Sequential.start_seq gate finish _
  have hwrapHalted (out) (hh : out.Halted) : (wrap out).Halted :=
    Option.map_eq_none_iff.mpr ((Dispatch.embed_halted_iff (State := CaseState) true out).mpr hh)
  have hwrap (out) (hh : out.Halted) :
      wrap out = ⟨out.tapes.withState none, out.stack⟩ :=
    AuxPDA.Cfg.ext (Cfg.ext (show (wrap out).tapes.state = none from hwrapHalted out hh)
      rfl rfl rfl rfl) rfl
  have hbuild {before mid after out} (hr : gate.runBranch entry before = some mid)
      (hh : mid.Halted) (hs : mid.tapes.workTapeSymbols status = some true)
      (ht : record.runBranch (Sequential.start record mid) after = some out)
      (ho : out.Halted) : body.runBranch start (before ++ (0 :: after)) = some (wrap out) := by
    rw [hbody]
    let last := Dispatch.embed (State := CaseState) true out
    have hlast : last.Halted := (Dispatch.embed_halted_iff true (State := CaseState) out).mpr ho
    apply (finishLayerStepIfSuccessful_runBranch_iff gate status record entry last hlast _).mpr
    refine ⟨before, mid, after, ?_⟩
    have htag : Dispatch.selected (layerSucceededChoice status) mid = true := beq_iff_eq.mpr hs
    rw [htag]
    exact ⟨out, rfl, hr, hh, ht, rfl⟩
  have hRefresh r before mid hrun hh (hd : NativeLayerScanData (N := N) layout mid r seed flag) :=
    hd.refresh_guard_runBranch moreTM hm moreClock moreSpace
      (hquery r before ⟨mid, hrun, hh, hd⟩).1
  have hsound (trace : List ℕ) (out) (hrun : body.runBranch start trace = some out)
      (hh : out.Halted) :
      out.tapes.workTapeSymbols status ≠ some true ∨
      ∃ before mid after last r, trace = before ++ (0 :: after) ∧
        gate.runBranch entry before = some mid ∧ mid.Halted ∧
        NativeLayerScanData (N := N) layout mid r seed flag ∧
        NativeLayerScanReady (N := N) layout out r seed ∧
        out.tapes.workTapes (lift layout.weight) = mid.tapes.workTapes (lift layout.weight) ∧
        record.runBranch (Sequential.start record mid) after = some last ∧ last.Halted := by
    rw [hbody] at hrun
    rcases finishLayerStepIfSuccessful_trace_cases gate status record entry trace out hh hrun with
      bad |
      ⟨before, mid, after, last, ht, hr, hm', hs, hu, hl, rfl⟩
    · exact Or.inl bad
    obtain ⟨r, hd⟩ := hready before mid hr hm' hs
    obtain ⟨_, ⟨_, _, hall⟩, hguard, hweight, _⟩ := hRefresh r before mid hr hm' hd
    obtain ⟨_, rfl⟩ := hall after last hu hl
    refine Or.inr ⟨before, mid, after, _, r, ht, hr, hm', hd, ?_, hweight, hu, hl⟩
    change NativeLayerScanReady (N := N) layout (wrap _) r seed
    rw [hwrap _ rfl]
    exact hguard.withState none
  have hcomplete (r : LayerScanRegisters) (before : List ℕ) (mid)
      (hmid : gate.runBranch entry before = some mid) (hh : mid.Halted)
      (hd : NativeLayerScanData (N := N) layout mid r seed flag) :
      ∃ after, report r (before ++ (0 :: after)) ∧
        ∀ other stopped, record.runBranch (Sequential.start record mid) other = some stopped →
          stopped.Halted → other = after := by
    obtain ⟨_, ⟨after, hafter, hall⟩, hguard, _, _⟩ := hRefresh r before mid hmid hh hd
    refine ⟨after, ⟨wrap _, hbuild hmid hh hd.success hafter rfl, hwrapHalted _ rfl, ?_⟩,
      fun other stopped hr hf => (hall other stopped hr hf).1⟩
    rw [hwrap _ rfl]
    exact hguard.withState none
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hbody]
    apply finishLayerStepIfSuccessful_haltsWithin gate status record entry gateClock moreLimit
      hclock
    intro before mid hrun hh hs
    obtain ⟨r, hd⟩ := hready before mid hrun hh hs
    exact (hRefresh r before mid hrun hh hd).1.mono (hquery r before ⟨mid, hrun, hh, hd⟩).2.1
  · rw [hbody]
    apply finishLayerStepIfSuccessful_abs_workTapePos_le gate status record entry
      gateRadius moreRadius hspace
    intro before mid hrun hh hs after out hr i
    obtain ⟨r, hd⟩ := hready before mid hrun hh hs
    obtain ⟨_, _, _, _, hprefix⟩ := hRefresh r before mid hrun hh hd
    have hb := (hquery r before ⟨mid, hrun, hh, hd⟩).2.2
    exact (hprefix (hspace before mid hrun) after out hr i).trans (Int.ofNat_le.mpr hb)
  · intro trace out hrun hh
    rcases hsound trace out hrun hh with bad |
      ⟨before, mid, _, _, r, _, hr, hm', hd, hn, hw, _, _⟩
    · refine Or.inl ⟨bad, Bool.eq_false_iff.mpr ?_⟩
      exact fun hg => bad ((nativeLayerScanGuard_test status guardTape out).mp hg).1
    · exact Or.inr ⟨before, mid, r, hr, hm', hd, hn, hw⟩
  · rintro r before ⟨mid, hmid, hh, hd⟩
    obtain ⟨after, ht, _⟩ := hcomplete r before mid hmid hh hd
    exact ⟨before ++ (0 :: after), ht⟩
  · rintro r ⟨before, ⟨mid, hmid, hh, hd⟩, hunique⟩
    obtain ⟨after, ht, hall⟩ := hcomplete r before mid hmid hh hd
    refine ⟨before ++ (0 :: after), ht, ?_⟩
    rintro other ⟨out, ho, hh', hr⟩
    rcases hsound other out ho hh' with bad | ⟨before', mid', after', ended, r', ho', hmid',
      hm', hd', hn', _, hrecord, hend⟩
    · exact (bad hr.success).elim
    obtain rfl := hn'.register_eq hr
    obtain rfl := hunique before' ⟨mid', hmid', hm', hd'⟩
    obtain rfl := Option.some.inj (hmid'.symm.trans hmid)
    rw [ho', hall after' ended hrecord hend]

open MultiTapeTM in
/-- The physical guard is true exactly while the indexed sweep has an unvisited slot. -/
private theorem NativeLayerScanReady.guard_test {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed : List Bool}
    (ready : NativeLayerScanReady (N := N) layout cfg r seed)
    (D : LayeredSemiUnboundedCircuit (Fin N)) (hlimit : r.limit = N) :
    let lift : Fin core ↪ Fin (core + 2 + 4 + capacity) := Fin.castLEEmb (by omega)
    let more := layerRegisterStoreLayout (core + 2) capacity
      (layerScanFlag (core := core)).castSucc 0
    Loop.test (nativeLayerScanGuard (lift layout.gate.status) more) cfg =
      !((indexedLayerSlots D r.layer).drop r.cursor).isEmpty := by
  intro lift more
  have hs : cfg.tapes.workTapeSymbols (lift layout.gate.status) = some true := ready.success
  have hm : cfg.tapes.workTapeSymbols more = some (decide (r.cursor < r.limit)) := by
    change cfg.tapes.workTapes more (cfg.tapes.workTapePos more) = _
    rw [ready.flag_word, ready.flag_pos]
    simp [encBool_apply, tapeOfList_zero]
  apply Bool.eq_iff_iff.mpr
  rw [nativeLayerScanGuard_test, hs, hm]
  simp [List.drop_eq_nil_iff, indexedLayerSlots, hlimit]

private theorem indexedLayerSlots_spec (D : LayeredSemiUnboundedCircuit (Fin N)) (level : ℕ) :
    ((indexedLayerSlots D level).filterMap id).Nodup ∧
      ∀ g : LayerGate D level, g ∈ (indexedLayerSlots D level).filterMap id := by
  classical
  unfold indexedLayerSlots
  rw [List.filterMap_map]
  refine ⟨(List.nodup_finRange _).filterMap ?_, ?_⟩
  · intro a b g ha hb
    exact ((layerSlotOfGate_eq_some_iff D level a g).mp ha).trans
      ((layerSlotOfGate_eq_some_iff D level b g).mp hb).symm
  · intro g
    apply List.mem_filterMap.mpr
    exact ⟨g.val, by simp, (layerSlotOfGate_eq_some_iff D level g.val g).mpr rfl⟩

/-- The cursor query prepares the next indexed slot and advances by one position whether the
slot belongs to the scanned layer or not. -/
private theorem indexedLayerSlots_at_cursor (D : LayeredSemiUnboundedCircuit (Fin N))
    (r : LayerScanRegisters) (h : r.cursor < N) :
    let slot := layerSlotOfGate D r.layer ⟨r.cursor, h⟩
    let slots := indexedLayerSlots D r.layer
    slots.drop r.cursor = slot :: slots.drop r.skip.cursor ∧
      r.prepare D = slot.map (fun g => (finWord g.val).reverse) := by
  intro slot slots
  have hi : r.cursor < slots.length := by simpa [slots, indexedLayerSlots] using h
  constructor
  · rw [List.drop_eq_getElem_cons hi]
    have hs : (slots[r.cursor]'hi) = slot := by
      simp [slots, slot, indexedLayerSlots, List.getElem_finRange]
    rw [hs]
    rfl
  · dsimp only [slot]
    by_cases hl : D.layer ⟨r.cursor, h⟩ = r.layer <;>
      simp [LayerScanRegisters.prepare, layerSlotOfGate, h, hl]

open MultiTapeTM in
private abbrev nativeLayerPreparedCfg {m : ℕ} {S : Type} (e : Fin 4 ↪ Fin m)
    (prefixTape : Fin m) (answer : Option (List Bool)) (cfg : AuxPDA.Cfg m Bool Bool S input) :
    AuxPDA.Cfg m Bool Bool (InstallLayerReplyState ⊕ ClearWorkTapesState [e 2, prefixTape]) input :=
  ⟨embed e (wordsCfgAt input 0 none (preparedLayerReplyWords answer) [])
    cfg.tapes.workTapes cfg.tapes.workTapePos, cfg.stack⟩

open MultiTapeTM in
private theorem nativeLayerPreparedCfg_weight {core capacity : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input)
    (prefixTape : Fin (core + 2 + 4 + capacity)) (answer : Option (List Bool)) :
    let e := layerGateInstallLayout (capacity := capacity) layout.gate.frame
    let weight := layerReplayTapes core capacity layout.weight
    (nativeLayerPreparedCfg e prefixTape answer cfg).tapes.workTapes weight =
      cfg.tapes.workTapes weight :=
  embed_workTapes_of_notMem_range _ _ _ _
    (layerGateInstallLayout_replay_separate _ _ (layout.retained_ne_frame (by simp)))

open MultiTapeTM in
/-- From the physical scan invariant, the cursor query prepares exactly the indexed
gate for this iteration. The common query prefix preserves the normalized workspace. -/
private theorem NativeLayerScanReady.cursor_runBranch
    {core capacity k : ℕ} {S Q : Type} {Phase : Bool → Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed : List Bool}
    (ready : NativeLayerScanReady (N := N) layout cfg r seed)
    (D : LayeredSemiUnboundedCircuit (Fin N)) (hcursor : r.cursor < N)
    (tm : MultiTapeTM (k + 1) Bool Q) (hk : k ≤ capacity)
    (phase : (take : Bool) → CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool (Phase take))
    (clock space phaseClock : ℕ)
    (hquery : ReplayBufferedQuery tm input (encLayerScanRegisters r)
      (encSilentOption encBits (r.prepare D)) clock space) :
    let m := core + 2 + 4 + capacity
    let word := encLayerScanRegisters r
    let answer := r.prepare D
    let framing := layerFrameLayout (core + 2) capacity
    let query := layerQueryLayout (core + 2) capacity k hk
    let e := layerGateInstallLayout (capacity := capacity) layout.gate.frame
    let prefixTape := query (Fin.last (k + 1))
    let prepared := nativeLayerPreparedCfg e prefixTape answer cfg
    let machine := queryAndChooseLayerGate tm query framing e phase
    let start := Sequential.start machine cfg
    let cost := 12 * N.size + 53
      + replayReplyClearClock (encSilentOption encBits answer) (delimit word)
    let queryRadius (r : ℕ) := max (r + (6 * word.length + 15))
      (max 1 r + (space + (m - (k + 1 + 1))))
    prepared.tapes.workTapePos = cfg.tapes.workTapePos ∧
    (NativeLayerScanData (N := N) layout prepared r seed (if answer.isSome then [true] else []) ∧
      ∀ root, answer = some root →
        ∃ total, ReplayVisitReady layout
          (⟨viewCfg (layerReplayTapes core capacity) prepared.tapes, prepared.stack⟩ :
            AuxPDA.Cfg core Bool Bool _ input) ([] : List (Fin N)) ⟨seed, total⟩ ∧
          prepared.tapes.workTapes (layerReplayTapes core capacity layout.gate.frame) =
            tapeOfList root) ∧
    ∃ before,
      ((phase false).HaltsWithin phaseClock (Dispatch.start phase false prepared) →
        (answer.isSome = true → (phase true).HaltsWithin phaseClock
          (Dispatch.start phase true prepared)) →
        machine.HaltsWithin ((6 * word.length + 15 + clock) + (cost + (phaseClock + 1))) start) ∧
      (∀ trace (final : AuxPDA.Cfg m Bool Bool (Option (Σ take, Phase take)) input),
        final.Halted →
        (machine.runBranch start trace = some (Sequential.right (Sequential.right final)) ↔
          ∃ (take : Bool) (rest : List ℕ) (out : AuxPDA.Cfg m Bool Bool (Phase take) input),
            (take = true → answer.isSome = true) ∧
            trace = before ++ ((if take then 1 else 0) :: rest) ∧
            (phase take).runBranch (Dispatch.start phase take prepared) rest = some out ∧
            Dispatch.embed take out = final)) ∧
      ∀ {radius q : ℕ}, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        (∀ take, (take = true → answer.isSome = true) →
          ∀ trace out, (phase take).runBranch (Dispatch.start phase take prepared) trace =
            some out → ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (max (queryRadius radius + cost) q : ℕ) := by
  intro m word answer framing query e prefixTape prepared machine start cost queryRadius
  have hwidth (root : List Bool) (hr : answer = some root) : root.length = N.size := by
    have ha : answer = (layerSlotOfGate D r.layer ⟨r.cursor, hcursor⟩).map
        (fun g => (finWord g.val).reverse) := (indexedLayerSlots_at_cursor D r hcursor).2
    rw [ha] at hr
    cases hs : layerSlotOfGate D r.layer ⟨r.cursor, hcursor⟩ with
    | none => rw [hs] at hr; contradiction
    | some g =>
      rw [hs] at hr
      have he : (finWord g.val).reverse = root := Option.some.inj hr
      rw [← he, List.length_reverse, length_finWord]
  obtain ⟨oldRoot, hrootLen, hroot⟩ := ready.frame_word
  obtain ⟨_, hreplay⟩ := ready.replay
  let flag := encBool (decide (r.cursor < r.limit))
  let ws : Fin 4 → List Bool := ![oldRoot, flag, encSilentOption encBits answer, []]
  have hshared : framing 0 = query (Fin.last (k + 1)) :=
    Fin.ext (layerQueryLayout_prefix_val _ _ _ hk).symm
  have hsrc : e 2 = query (Fin.last k).castSucc :=
    Fin.ext (layerQueryLayout_answer_val _ _ _ hk).symm
  have hdisjoint (i : Fin 4) (hi : i ≠ 2) : e i ∉ Set.range query ∧ e i ∉ Set.range framing := by
    have hval : (e i).val < core + 2 := by
      fin_cases i
      · change layout.gate.frame.val < core + 2
        exact layout.gate.frame.isLt.trans (by omega)
      · change core < core + 2
        omega
      · exact (hi rfl).elim
      · change core + 1 < core + 2
        omega
    constructor
    · rintro ⟨j, hj⟩
      have hv := congrArg Fin.val hj
      cases j using Fin.lastCases with
      | last =>
        change (query (Fin.last (k + 1))).val = _ at hv
        rw [layerQueryLayout_prefix_val] at hv
        omega
      | cast j =>
        have hge := layerQueryLayout_val_ge (core + 2) capacity k hk j
        change (layerQueryLayout (core + 2) capacity k hk j.castSucc).val = _ at hv
        omega
    · rintro ⟨j, hj⟩
      have hv := congrArg Fin.val hj
      fin_cases j
      · change core + 2 + 2 = _ at hv
        omega
      · change core + 2 = _ at hv
        omega
      · change core + 2 + 1 = _ at hv
        omega
  have hscratch : cfg.tapes.workTapes (e 3) = (fun _ => none) ∧
      cfg.tapes.workTapePos (e 3) = 0 := by
    have hge : core + 1 ≤ (e 3).val := le_rfl
    have hne : e 3 ≠ framing 1 := by
      intro he
      have hv := congrArg Fin.val he
      change core + 1 = core + 2 at hv
      omega
    have hpre : e 3 ≠ framing 0 := by
      intro he
      have hv := congrArg Fin.val he
      change core + 1 = core + 2 + 2 at hv
      omega
    obtain ⟨hw, hp⟩ := ready.scratch (e 3) hge hne
    change cfg.tapes.workTapePos (e 3) = (if e 3 = framing 0 then 1 else 0) at hp
    exact ⟨hw, hp.trans (ite_eq_right hpre)⟩
  have ht (i : Fin 4) (hi : i ≠ 2) : cfg.tapes.workTapes (e i) = tapeOfList (ws i) := by
    fin_cases i
    · exact hroot
    · exact ready.flag_word
    · exact (hi rfl).elim
    · simpa [ws] using hscratch.1
  have hp (i : Fin 4) (hi : i ≠ 2) : cfg.tapes.workTapePos (e i) = 0 := by
    fin_cases i
    · exact hreplay.frame_pos
    · exact ready.flag_pos
    · exact (hi rfl).elim
    · exact hscratch.2
  refine ⟨?_, ready.prepare answer hwidth none, ?_⟩
  · funext i
    change (embed e (wordsCfgAt input 0
      (none : Option (InstallLayerReplyState ⊕ ClearWorkTapesState [e 2, prefixTape]))
      (preparedLayerReplyWords answer) []) cfg.tapes.workTapes cfg.tapes.workTapePos).workTapePos
      i = _
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [embed_workTapePos_embed]
      change 0 = cfg.tapes.workTapePos (e j)
      by_cases hj : j = 2
      · rw [hj, hsrc]
        exact (ready.query_bank hk (Fin.last k)).2.symm
      · exact (hp j hj).symm
    · exact embed_workTapePos_of_notMem_range _ _ _ _ hi
  · let raw := embed framing
      ((wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0])
      cfg.tapes.workTapes cfg.tapes.workTapePos
    have hraw : raw = cfg.tapes.withState (some ()) := by
      dsimp only [raw]
      rw [embed_eq_of_forall_embed framing _ (fun i => (ready.framing i).1)
        (fun i => by simpa [Cfg.shift, wordsCfgAt] using (ready.framing i).2)]
      exact Cfg.ext rfl hreplay.input_pos.symm rfl rfl hreplay.output_nil.symm
    have hwords := preparedLayerReplyWords_eq ws answer rfl rfl
    obtain ⟨before, hc, hr, hs⟩ := queryAndChooseLayerGate_correct tm query framing e hshared
      (layerQueryLayout_separate _ _ _ hk (Fin.last (core + 2))) hsrc hdisjoint phase
      r answer clock space phaseClock hquery ws rfl rfl cfg.tapes.workTapes cfg.tapes.workTapePos
      cfg.stack (fun i => (ready.query_bank hk i).1) (fun i => (ready.query_bank hk i).2) ht hp
    have heq : (⟨embed e (wordsCfgAt input 0 none
        (Function.update (installedLayerReplyWords ws) 2 []) []) raw.workTapes raw.workTapePos,
        cfg.stack⟩ : AuxPDA.Cfg m Bool Bool
          (InstallLayerReplyState ⊕ ClearWorkTapesState [e 2, prefixTape]) input) = prepared := by
      rw [hwords, hraw]
      rfl
    have hstart : Sequential.start machine
        (⟨raw, cfg.stack⟩ : AuxPDA.Cfg m Bool Bool Unit input) = start := by rw [hraw]; rfl
    have hanswerLen : (encSilentOption encBits answer).length ≤ N.size + 1 := by
      cases ha : answer with
      | none => simp
      | some root => simp [encSilentOption_some, encBits_apply, hwidth root ha]
    have hi := installLayerReplyClock_le ws N.size hrootLen
      (by simp [ws, flag, encBool_apply]) hanswerLen
    have hcost : installLayerReplyClock ws + replayReplyClearClock (ws 2) (delimit word) ≤ cost :=
      Nat.add_le_add_right hi _
    refine ⟨before, ?_, ?_, ?_⟩
    · intro hskip htake
      have hh := hc (heq ▸ hskip) (heq ▸ htake)
      change machine.HaltsWithin _ (Sequential.start machine
        (⟨raw, cfg.stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)) at hh
      rw [hstart] at hh
      exact hh.mono (Nat.add_le_add_left (Nat.add_le_add_right hcost _) _)
    · intro trace final hh
      have he := hr trace final hh
      rw [heq, hstart] at he
      exact he
    · intro radius q hrad hphase trace out hrun i
      have hrad' : ∀ j, |raw.workTapePos j| ≤ (radius : ℤ) := by rw [hraw]; exact hrad
      have hh := hs hrad' (heq ▸ hphase) trace out (hstart.symm ▸ hrun) i
      exact hh.trans (Int.ofNat_le.mpr (max_le_max_right _ (Nat.add_le_add_left hcost _)))

open MultiTapeTM in
/-- The cursor dispatch has one skip trace and enables a visit only for a present root.
The same prepared configuration serves the trace, clock and work-head proofs. -/
private theorem NativeLayerScanReady.gate_runBranch
    {core capacity kc ks : ℕ} {S Qc Qs Visit : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed : List Bool}
    (ready : NativeLayerScanReady (N := N) layout cfg r seed)
    (D : LayeredSemiUnboundedCircuit (Fin N)) (hcursor : r.cursor < N)
    (cursorTM : MultiTapeTM (kc + 1) Bool Qc) (skipTM : MultiTapeTM (ks + 1) Bool Qs)
    (hc : kc ≤ capacity) (hs : ks ≤ capacity)
    (visit : CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool Visit)
    (cursorClock cursorSpace skipClock skipSpace visitClock : ℕ)
    (hquery : ReplayBufferedQuery cursorTM input (encLayerScanRegisters r)
      (encSilentOption encBits (r.prepare D)) cursorClock cursorSpace)
    (hskip : ReplayBufferedQuery skipTM input (encLayerScanRegisters r)
      (encLayerScanRegisters r.skip) skipClock skipSpace) :
    let m := core + 2 + 4 + capacity
    let word := encLayerScanRegisters r
    let answer := r.prepare D
    let after := encLayerScanRegisters r.skip
    let framing := layerFrameLayout (core + 2) capacity
    let query := layerQueryLayout (core + 2) capacity kc hc
    let e := layerGateInstallLayout (capacity := capacity) layout.gate.frame
    let prefixTape := query (Fin.last (kc + 1))
    let prepared := nativeLayerPreparedCfg e prefixTape answer cfg
    let skip := skipNativeLayerSlot (base := core + 2) skipTM hs
    let phase := @layerScanPhase m (layerMachineState skip) Visit skip visit
    let machine := queryAndChooseLayerGate
      (Phase := fun take => if take then Visit else layerMachineState skip)
      cursorTM query framing e phase
    let start := Sequential.start machine cfg
    let data := { prepared.tapes with
      workTapes := Function.update prepared.tapes.workTapes (framing 1) (tapeOfList after) }
    let done : AuxPDA.Cfg m Bool Bool (layerMachineState skip) input :=
      ⟨data.withState none, prepared.stack⟩
    let outcome (take : Bool) (out : AuxPDA.Cfg m Bool Bool
        (if take then Visit else layerMachineState skip) input) :=
      (Sequential.right (Sequential.right (Dispatch.embed
        (State := fun take => if take then Visit else layerMachineState skip) take out)) :
        AuxPDA.Cfg m Bool Bool (layerMachineState machine) input)
    let cost := 12 * N.size + 53
      + replayReplyClearClock (encSilentOption encBits answer) (delimit word)
    let pack := 6 * word.length + 15
    let store := (2 + 3 * (word.length + 1) + 1) + (3 * after.length + 10)
    let clear := replayReplyClearClock after (delimit word)
    let advanceClock := pack + skipClock + (store + clear)
    let queryRadius (radius : ℕ) := max (radius + pack)
      (max 1 radius + (cursorSpace + (m - (kc + 1 + 1))))
    let skipRadius (radius : ℕ) := max (radius + pack)
      (max 1 radius + (skipSpace + (m - (ks + 1 + 1)))) + (store + clear)
    let result := outcome false done
    prepared.tapes.workTapePos = cfg.tapes.workTapePos ∧
      NativeLayerScanData (N := N) layout prepared r seed (if answer.isSome then [true] else []) ∧
      (∀ root, answer = some root →
        ∃ total, ReplayVisitReady layout
          (⟨viewCfg (layerReplayTapes core capacity) prepared.tapes, prepared.stack⟩ :
            AuxPDA.Cfg core Bool Bool _ input) ([] : List (Fin N)) ⟨seed, total⟩ ∧
          prepared.tapes.workTapes (layerReplayTapes core capacity layout.gate.frame) =
            tapeOfList root) ∧
      (NativeLayerScanData (N := N) layout result r.skip seed
        (if answer.isSome then [true] else [])) ∧
      result.tapes.workTapes (layerReplayTapes core capacity layout.weight) =
        cfg.tapes.workTapes (layerReplayTapes core capacity layout.weight) ∧
      ((answer.isSome = true → visit.HaltsWithin visitClock (Dispatch.start phase true prepared)) →
        machine.HaltsWithin ((pack + cursorClock) + (cost + (max advanceClock visitClock + 1)))
          start) ∧
      (∃ before tail, ∀ trace out, out.Halted →
        (machine.runBranch start trace = some out ↔
          (trace = before ++ (0 :: tail) ∧ out = result) ∨
          ∃ rest visited, answer.isSome = true ∧ trace = before ++ (1 :: rest) ∧
            visit.runBranch (Dispatch.start phase true prepared) rest = some visited ∧
            visited.Halted ∧ out = outcome true visited)) ∧
      ∀ radius visitRadius : ℕ, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        (answer.isSome = true → ∀ trace out, visit.runBranch (Dispatch.start phase true prepared)
          trace = some out → ∀ i, |out.tapes.workTapePos i| ≤ (visitRadius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤
            (max (queryRadius radius + cost) (max (skipRadius radius) visitRadius) : ℕ) := by
  intro m word answer after framing query e prefixTape prepared skip phase machine start data done
    outcome cost pack store clear advanceClock queryRadius skipRadius result
  obtain ⟨hheads, ⟨hdata, hroot⟩, before, hclock, htrace, hspace⟩ :=
    ready.cursor_runBranch (Phase := fun take => if take then Visit else layerMachineState skip)
      D hcursor cursorTM hc phase cursorClock cursorSpace (max advanceClock visitClock) hquery
  obtain ⟨hc', ⟨tail, htail, _⟩, hafter, hskipSpace⟩ :=
    hdata.skip_runBranch skipTM hs skipClock skipSpace hskip
  have hdet : ∀ c : AuxPDA.Cfg m Bool Bool (layerMachineState skip) input,
      (skip.actions c).length ≤ 1 :=
    updateFramedReplayRegister_actions_length_le_one skipTM
      (layerQueryLayout (core + 2) capacity ks hs) framing (layerStoreLayout (core + 2) capacity)
  refine ⟨hheads, hdata, hroot, hafter.withState none, ?_, ?_, ⟨before, tail, ?_⟩, ?_⟩
  · let weight := layerReplayTapes core capacity layout.weight
    have hne : weight ≠ framing 1 := by
      intro he
      have hv := congrArg Fin.val he
      change layout.weight.val = core + 2 at hv
      have hi := layout.weight.isLt
      omega
    change Function.update prepared.tapes.workTapes (framing 1) (tapeOfList after) weight = _
    rw [Function.update_of_ne hne]
    exact nativeLayerPreparedCfg_weight layout cfg prefixTape answer
  · intro hvisit
    exact hclock (hc'.mono (le_max_left _ _)) (fun h => (hvisit h).mono (le_max_right _ _))
  · intro trace out hhalt
    let TagState (take : Bool) := if take then Visit else layerMachineState skip
    let last : AuxPDA.Cfg m Bool Bool (Option (Σ take : Bool,
      if take then Visit else layerMachineState skip)) input :=
        ⟨out.tapes.withState none, out.stack⟩
    have hlast : Sequential.right (Sequential.right last) = out :=
      AuxPDA.Cfg.ext (Cfg.ext hhalt.symm rfl rfl rfl rfl) rfl
    constructor
    · intro hrun
      obtain ⟨take, rest, stopped, heligible, ht, hstop, he⟩ :=
        (htrace trace last rfl).mp (hlast.symm ▸ hrun)
      have hh : stopped.Halted := (Dispatch.embed_halted_iff (State := TagState) take stopped).mp
        (he.symm ▸ (show last.Halted from rfl))
      cases take with
      | false =>
        have hr := runBranch_unique_of_actions_length_le_one skip hdet hstop htail hh rfl
        subst rest
        have hs : stopped = done := Option.some.inj (hstop.symm.trans htail)
        exact Or.inl ⟨ht, hlast.symm.trans (congrArg
          (fun d => Sequential.right (Sequential.right d)) he.symm |>.trans
            (congrArg (outcome false) hs))⟩
      | true =>
        exact Or.inr ⟨rest, stopped, heligible rfl, ht, hstop, hh,
          hlast.symm.trans (congrArg (fun d => Sequential.right (Sequential.right d)) he.symm)⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rest, visited, heligible, rfl, hvisit, hh, rfl⟩)
      · exact (htrace _ (Dispatch.embed false done) rfl).mpr
          ⟨false, tail, done, by intro h; contradiction, rfl, htail, rfl⟩
      · exact (htrace _ (Dispatch.embed true visited)
          ((Dispatch.embed_halted_iff (State := TagState) true visited).mpr hh)).mpr
          ⟨true, rest, visited, fun _ => heligible, rfl, hvisit, rfl⟩
  · intro radius visitRadius hrad hvisit
    apply hspace hrad
    intro take heligible trace out hrun i
    cases take with
    | false =>
      have hp i : |prepared.tapes.workTapePos i| ≤ (radius : ℤ) := by
        rw [hheads]
        exact hrad i
      exact (hskipSpace hp trace out hrun i).trans (Int.ofNat_le.mpr (le_max_left _ _))
    | true =>
      exact (hvisit (heligible rfl) trace out hrun i).trans (Int.ofNat_le.mpr (le_max_right _ _))

private def LayerSlot.Tree (slot : LayerSlot D level) : Type :=
  match slot with
  | none => Empty
  | some g => ProofTree D g.val

private def LayerSlot.HasUniqueMinimum (w : Fin N → ℕ) :
    (slot : LayerSlot D level) → Option slot.Tree → Prop
  | none, _ => True
  | some _, choice => ∀ p, choice = some p → IsMinOn (ProofTree.weight w) Set.univ p ∧
      ∀ p', IsMinOn (ProofTree.weight w) Set.univ p' → p' = p

/-- The numeric update corresponding to an indexed slot's selected certificate. -/
private def LayerScanRegisters.nextFor (r : LayerScanRegisters) (w : Fin N → ℕ) :
    (slot : LayerSlot D level) → Option slot.Tree → LayerScanRegisters
  | none, _ => r.skip
  | some _, choice => choice.elim r.skip fun p => r.record (p.weight w)

open MultiTapeTM in
/-- A gate certificate at a fixed cursor, in terms of its proof trees and the encoded totals. -/
private structure NativeLayerGateAt {core capacity : ℕ} {GateStep : Type}
    {D : LayeredSemiUnboundedCircuit (Fin N)} {level : ℕ}
    (layout : ReplayVisitLayout core)
    (gate : CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool GateStep)
    (start : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool GateStep input)
    (r : LayerScanRegisters) (w : Fin N → ℕ) (slot : LayerSlot D level)
    (seed flag : List Bool) (bound clock radius : ℕ) : Prop where
  halts : gate.HaltsWithin clock start
  space : ∀ trace out, gate.runBranch start trace = some out →
    ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)
  sound : ∀ trace out, gate.runBranch start trace = some out → out.Halted →
    out.tapes.workTapeSymbols (layerReplayTapes core capacity layout.gate.status) = some true →
    ∃ choice : Option slot.Tree,
      NativeLayerScanData (N := N) layout out (r.nextFor w slot choice) seed flag ∧
      ∃ weight ≤ bound, nativeLayerHasWeight layout out seed weight
  complete : ∀ choice : Option slot.Tree, ∃ trace out,
    gate.runBranch start trace = some out ∧ out.Halted ∧
    NativeLayerScanData (N := N) layout out (r.nextFor w slot choice) seed flag
  unique : ∀ choice : Option slot.Tree, LayerSlot.HasUniqueMinimum w slot choice →
    ∃! trace, ∃ out, gate.runBranch start trace = some out ∧ out.Halted ∧
      NativeLayerScanData (N := N) layout out (r.nextFor w slot choice) seed flag

private theorem LayerScanRegisters.nextFor_none (r : LayerScanRegisters) (w : Fin N → ℕ)
    (slot : LayerSlot D level) : r.nextFor w slot none = r.skip := by
  cases slot <;> rfl

open MultiTapeTM in
/-- Convert a native gate's numeric reports to indexed proof-tree reports. The replay
specification for the selected root supplies the tree weights and minimum-trace uniqueness. -/
private theorem NativeLayerGateAt.ofReports
    {core capacity : ℕ} {S GateStep : Type}
    {D : LayeredSemiUnboundedCircuit (Fin N)} {level : ℕ}
    (layout : ReplayVisitLayout core)
    (gate : CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool GateStep)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input)
    (r : LayerScanRegisters) (w : Fin N → ℕ) (slot : LayerSlot D level)
    (seed flag : List Bool) (bound clock radius : ℕ)
    (replayed : List ℕ → ℕ → Prop)
    (hsaved : ∃ weight ≤ bound, nativeLayerHasWeight layout cfg seed weight)
    (hbounded : slot.isSome = true → ∀ trace weight, replayed trace weight → weight ≤ bound)
    (hweights : ∀ (g : LayerGate D level), slot = some g → ∀ weight,
      (∃ p : ProofTree D g.val, p.weight w = weight) ↔ ∃ before, replayed before weight)
    (hminimum : ∀ (g : LayerGate D level), slot = some g →
      ∀ p : ProofTree D g.val, IsMinOn (ProofTree.weight w) Set.univ p →
      (∀ q : ProofTree D g.val, IsMinOn (ProofTree.weight w) Set.univ q → q = p) →
      ∃! before, replayed before (p.weight w)) :
    let lift := layerReplayTapes core capacity
    let start := Sequential.start gate cfg
    let report (next : LayerScanRegisters) (trace : List ℕ) :=
      ∃ out, gate.runBranch start trace = some out ∧ out.Halted ∧
        NativeLayerScanData (N := N) layout out next seed flag
    gate.HaltsWithin clock start →
    (∀ trace out, gate.runBranch start trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    (∃ skipTrace skipped, gate.runBranch start skipTrace = some skipped ∧ skipped.Halted ∧
      NativeLayerScanData (N := N) layout skipped r.skip seed flag ∧
      skipped.tapes.workTapes (lift layout.weight) = cfg.tapes.workTapes (lift layout.weight) ∧
      ∀ trace out, gate.runBranch start trace = some out → out.Halted →
        out.tapes.workTapeSymbols (lift layout.gate.status) = some true →
        (trace = skipTrace ∧ out = skipped) ∨
        (slot.isSome = true ∧ ∃ before weight, replayed before weight ∧
          NativeLayerScanData (N := N) layout out (r.record weight) seed flag ∧
          nativeLayerHasWeight layout out seed weight)) →
    (∀ before weight, slot.isSome = true → replayed before weight →
      ∃ trace, report (r.record weight) trace) →
    (∃! trace, report r.skip trace) →
    (∀ weight, slot.isSome = true → (∃! before, replayed before weight) →
      ∃! trace, report (r.record weight) trace) →
    NativeLayerGateAt layout gate start r w slot seed flag bound clock radius := by
  intro lift start report hclock hspace hresult hcomplete hskipUnique hvisitUnique
  obtain ⟨skipTrace, skipped, hskip, hh, hskipData, hskipWeight, hall⟩ := hresult
  refine ⟨hclock, hspace, ?_, ?_, ?_⟩
  · intro trace out hrun hhalt hs
    rcases hall trace out hrun hhalt hs with ⟨_, rfl⟩ |
      ⟨heligible, before, weight, hrep, hrecord, hword⟩
    · obtain ⟨weight, hw, hsave⟩ := hsaved
      refine ⟨none, ?_, weight, hw, hskipWeight.trans hsave⟩
      rwa [LayerScanRegisters.nextFor_none]
    · obtain ⟨g, rfl⟩ := Option.isSome_iff_exists.mp heligible
      obtain ⟨p, rfl⟩ := (hweights g rfl weight).mpr ⟨before, hrep⟩
      exact ⟨some p, hrecord, p.weight w, hbounded rfl before _ hrep, hword⟩
  · intro choice
    cases choice with
    | none =>
      rw [LayerScanRegisters.nextFor_none]
      exact ⟨skipTrace, skipped, hskip, hh, hskipData⟩
    | some p =>
      cases slot with
      | none => cases p
      | some g =>
        obtain ⟨before, hb⟩ := (hweights g rfl (p.weight w)).mp ⟨p, rfl⟩
        exact hcomplete before (p.weight w) rfl hb
  · intro choice hmin
    cases choice with
    | none =>
      rwa [LayerScanRegisters.nextFor_none]
    | some p =>
      cases slot with
      | none => cases p
      | some g =>
        obtain ⟨hp, huniq⟩ := hmin p rfl
        exact hvisitUnique (p.weight w) rfl (hminimum g rfl p hp huniq)

open MultiTapeTM in
/-- The certified replay from one installed root, with sizes measured in the caller's bounds. -/
private structure NativeLayerRootAt {core : ℕ} {Replay : Type}
    {D : LayeredSemiUnboundedCircuit (Fin N)}
    (layout : ReplayVisitLayout core) (replay : CountingAuxPDA core Bool Bool Replay)
    (root : AuxPDA.Cfg core Bool Bool Replay input) (g : Fin N) (w : Fin N → ℕ)
    (seed : List Bool) (bound clock radius : ℕ)
    (totalAt : AuxPDA.Cfg core Bool Bool Replay input → ℕ) : Prop where
  halts : replay.HaltsWithin clock root
  space : ∀ trace out, replay.runBranch root trace = some out →
    ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)
  ready : ∀ trace out, replay.runBranch root trace = some out → out.Halted →
    out.tapes.workTapeSymbols layout.gate.status = some true →
    ReplayVisitReady layout out ([] : List (Fin N)) ⟨seed, totalAt out⟩
  bounded : ∀ trace out, replay.runBranch root trace = some out → out.Halted →
    out.tapes.workTapeSymbols layout.gate.status = some true → totalAt out ≤ bound
  weights : ∀ weight, (∃ p : ProofTree D g, p.weight w = weight) ↔
    ∃ trace out, replay.runBranch root trace = some out ∧ out.Halted ∧
      out.tapes.workTapeSymbols layout.gate.status = some true ∧ totalAt out = weight
  unique : ∀ p : ProofTree D g, IsMinOn (ProofTree.weight w) Set.univ p →
    (∀ q : ProofTree D g, IsMinOn (ProofTree.weight w) Set.univ q → q = p) →
    ∃! trace, ∃ out, replay.runBranch root trace = some out ∧ out.Halted ∧
      out.tapes.workTapeSymbols layout.gate.status = some true ∧ totalAt out = p.weight w

open MultiTapeTM in
/-- Reuse the compiled root replay contract at the concrete entry used by the layer
gate. The run-path space bound bounds each prefix's head displacement. -/
private theorem compiledLayerRoot_at_entry {core : ℕ} {Replay : Type}
    (layout : ReplayVisitLayout core) (replay : CountingAuxPDA core Bool Bool Replay)
    (horigin : ∀ i, |layout.origin i| ≤ 1)
    (D : LayeredSemiUnboundedCircuit (Fin N)) (g : Fin N) (w : Fin N → ℕ)
    (seed : List Bool) (bound width clock space : ℕ) :
    (∀ cfg : AuxPDA.Cfg core Bool Bool Unit input,
      ReplayVisitReady layout cfg ([] : List (Fin N)) ⟨seed, 0⟩ →
      cfg.tapes.state = some () →
      cfg.tapes.workTapes layout.gate.frame = tapeOfList (finWord g).reverse →
      let entry : AuxPDA.Cfg core Bool Bool Replay input :=
        ⟨cfg.tapes.withState (some replay.q₀), cfg.stack⟩
      let reports := replayReports layout width replay entry
      replay.HaltsWithin clock entry ∧
        (∀ path : replay.toAuxPDA.RunPath input, path.head = entry → path.space ≤ space) ∧
        (∀ indices out, replay.runBranch entry indices = some out → out.Halted →
          out.tapes.workTapeSymbols layout.gate.status = some true →
          ReplayVisitReady layout out ([] : List (Fin N))
            ⟨seed, replayReadTotal layout width out⟩ ∧ replayReadTotal layout width out ≤ bound) ∧
        (∀ weight, (∃ p : ProofTree D g, p.weight w = weight) ↔ ∃ trace, reports weight trace) ∧
        ∀ p : ProofTree D g, IsMinOn (ProofTree.weight w) Set.univ p →
          (∀ q : ProofTree D g, IsMinOn (ProofTree.weight w) Set.univ q → q = p) →
          ∃! trace, reports (p.weight w) trace) →
    ∀ root : AuxPDA.Cfg core Bool Bool (layerMachineState replay) input,
      ReplayVisitReady layout root ([] : List (Fin N)) ⟨seed, 0⟩ →
      root.tapes.state = some replay.q₀ →
      root.tapes.workTapes layout.gate.frame = tapeOfList (finWord g).reverse →
      NativeLayerRootAt (D := D) layout replay root g w seed bound clock (1 + space)
        (replayReadTotal layout width) := by
  intro hcontract root hr hs hw
  let raw : AuxPDA.Cfg core Bool Bool Unit input :=
    ⟨root.tapes.withState (some ()), root.stack⟩
  have he : (⟨raw.tapes.withState (some replay.q₀), raw.stack⟩ :
      AuxPDA.Cfg core Bool Bool Replay input) = root := by
    refine AuxPDA.Cfg.ext (Cfg.ext ?_ rfl rfl rfl rfl) rfl
    simp only [raw, hs, Cfg.withState]
  obtain ⟨hclock, hspace, hready, hweights, hunique⟩ :=
    hcontract raw (hr.withState (some ())) rfl hw
  rw [he] at hclock hspace hready hweights hunique
  refine ⟨hclock, ?_, ?_, ?_, hweights, hunique⟩
  · intro trace out hrun i
    have hmove := replay.abs_workTapePos_sub_le_of_space_le hspace hrun i
    have hpos := hr.abs_workTapePos_le 1 (fun j _ => horigin j) i
    have ht := abs_add_le (out.tapes.workTapePos i - root.tapes.workTapePos i)
      (root.tapes.workTapePos i)
    rw [sub_add_cancel] at ht
    exact ht.trans (by push_cast; omega)
  · intro indices out hrun hh hstatus
    exact (hready indices out hrun hh hstatus).1
  · intro indices out hrun hh hstatus
    exact (hready indices out hrun hh hstatus).2

open MultiTapeTM in
private def layerCursorCost (word : List Bool) (answer : Option (List Bool)) (count : ℕ) : ℕ :=
  12 * count.size + 53 + replayReplyClearClock (encSilentOption encBits answer) (delimit word)

open MultiTapeTM in
private def layerSkipCost (word skipWord : List Bool) : ℕ :=
  ((2 + 3 * (word.length + 1) + 1) + (3 * skipWord.length + 10)) +
    replayReplyClearClock skipWord (delimit word)

open MultiTapeTM in
private def layerGateClock (r : LayerScanRegisters) (answer : Option (List Bool))
    (count cursorClock skipClock visitClock : ℕ) : ℕ :=
  let word := encLayerScanRegisters r
  let skipWord := encLayerScanRegisters r.skip
  let pack := 6 * word.length + 15
  (pack + cursorClock) +
    (layerCursorCost word answer count + (max (pack + skipClock + layerSkipCost word skipWord)
      visitClock + 1))

open MultiTapeTM in
private def layerGateRadius (r : LayerScanRegisters) (answer : Option (List Bool))
    (count radius cursorSpace skipSpace cursorExtra skipExtra visitRadius : ℕ) : ℕ :=
  let word := encLayerScanRegisters r
  let skipWord := encLayerScanRegisters r.skip
  let pack := 6 * word.length + 15
  let queryRadius := max (radius + pack) (max 1 radius + (cursorSpace + cursorExtra))
  let skipRadius := max (radius + pack) (max 1 radius + (skipSpace + skipExtra)) +
    layerSkipCost word skipWord
  max (queryRadius + layerCursorCost word answer count) (max skipRadius visitRadius)

open MultiTapeTM in
private theorem layerReset_bounds (weight : ReplayWeightState) (width clock space extra : ℕ)
    (hw : (encReplayWeightState weight).length ≤ width) :
    layerResetClock weight clock ≤ clock + layerQueryPadding width ∧
      layerResetRadius weight extra space 1 ≤ 1 + space + extra + layerQueryPadding width := by
  have ha := weight.resetTotal_length_le.trans hw
  simp only [layerResetClock, layerResetRadius, layerQueryPadding, replayReplyClearClock,
    length_delimit, max_self]
  omega

open MultiTapeTM in
private theorem layerRecord_bounds (weight : ReplayWeightState) (r : LayerScanRegisters)
    (width clock space extra radius : ℕ)
    (hw : (encReplayWeightState weight).length ≤ width)
    (hr : (encLayerScanRegisters r).length ≤ width)
    (ha : (encLayerScanRegisters (r.record weight.total)).length ≤ width) :
    layerRecordClock weight r clock ≤ clock + layerQueryPadding width ∧
      layerRecordRadius weight r extra space radius ≤
        radius + space + extra + layerQueryPadding width :=
  packedLayerUpdate_bounds _ _ _ width clock space extra radius hw hr ha

open MultiTapeTM in
private theorem layerGuard_bounds (r : LayerScanRegisters) (flag : List Bool)
    (width clock space extra radius : ℕ) (hr : (encLayerScanRegisters r).length ≤ width)
    (hf : flag.length ≤ 1) :
    layerGuardClock r flag clock ≤ clock + layerQueryPadding width ∧
      layerGuardRadius r flag extra space radius ≤
        radius + space + extra + layerQueryPadding width := by
  simp only [layerGuardClock, layerGuardRadius, layerQueryPadding, replayReplyClearClock,
    length_delimit, encBool_apply, List.length_singleton]
  omega

open MultiTapeTM in
private theorem LayerScanRegisters.prepare_length_le (r : LayerScanRegisters)
    (D : LayeredSemiUnboundedCircuit (Fin N)) :
    (encSilentOption encBits (r.prepare D)).length ≤ N.size + 1 := by
  by_cases h : r.cursor < N
  · by_cases hl : D.layer ⟨r.cursor, h⟩ = r.layer <;>
      simp [LayerScanRegisters.prepare, h, hl, length_finWord, encBits_apply]
  · simp [LayerScanRegisters.prepare, h]

open MultiTapeTM in
private theorem layerGate_bounds (r : LayerScanRegisters) (D : LayeredSemiUnboundedCircuit (Fin N))
    (width queryClock querySpace replayClock replaySpace m cursorExtra skipExtra : ℕ)
    (hc : cursorExtra ≤ m) (hs : skipExtra ≤ m) (hn : N.size ≤ width)
    (hr : (encLayerScanRegisters r).length ≤ width)
    (hskip : (encLayerScanRegisters r.skip).length ≤ width) :
    let pad := layerQueryPadding width
    let queryLimit := queryClock + pad
    let replayRadius := 1 + replaySpace
    let visitClock := queryLimit + (replayClock + (max queryLimit 1 + 1))
    let visitRadius := replayRadius + querySpace + m + pad
    let gateClock := 3 * queryClock + replayClock + 4 * pad + 3
    let gateRadius := replayRadius + querySpace + m + 2 * pad + 1
    layerGateClock r (r.prepare D) N queryClock queryClock visitClock ≤ gateClock ∧
      layerGateRadius r (r.prepare D) N 1 querySpace querySpace cursorExtra skipExtra
        (max visitRadius (max (replayRadius + 1) visitRadius)) ≤ gateRadius := by
  have hanswer := r.prepare_length_le D
  simp only [layerGateClock, layerGateRadius, layerCursorCost, layerSkipCost, layerQueryPadding,
    replayReplyClearClock, length_delimit, max_self]
  omega

open MultiTapeTM in
/-- Certify the actual gate machine from its buffered queries and the root replay
contract. Both the replay clock and its prefix-space bound apply to the root
installed by this cursor, and each accepted visit records the decoded replay weight. -/
private theorem NativeLayerScanReady.nativeGate_runBranch
    {core capacity kc ks kz kr : ℕ} {S Qc Qs Qz Qr Replay : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed : List Bool}
    (ready : NativeLayerScanReady (N := N) layout cfg r seed)
    (D : LayeredSemiUnboundedCircuit (Fin N)) (hcursor : r.cursor < N)
    (replay : CountingAuxPDA core Bool Bool Replay)
    (cursorTM : MultiTapeTM (kc + 1) Bool Qc) (skipTM : MultiTapeTM (ks + 1) Bool Qs)
    (resetTM : MultiTapeTM (kz + 1) Bool Qz) (recordTM : MultiTapeTM (kr + 1) Bool Qr)
    (hc : kc ≤ capacity) (hs : ks ≤ capacity) (hz : kz ≤ capacity) (hr : kr ≤ capacity)
    (cursorClock cursorSpace skipClock skipSpace : ℕ)
    (hcursorQuery : ReplayBufferedQuery cursorTM input (encLayerScanRegisters r)
      (encSilentOption encBits (r.prepare D)) cursorClock cursorSpace)
    (hskipQuery : ReplayBufferedQuery skipTM input (encLayerScanRegisters r)
      (encLayerScanRegisters r.skip) skipClock skipSpace)
    (resetClock resetSpace resetLimit resetRadius : ℕ)
    (replayClock replayRadius recordClock recordSpace updateClock recordRadius : ℕ)
    (radius : ℕ) (hpos : ∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ))
    (hrad : radius ≤ replayRadius) (totalAt : AuxPDA.Cfg core Bool Bool Replay input → ℕ)
    (w : Fin N → ℕ) (bound : ℕ)
    (hsaved : ∃ weight ≤ bound, nativeLayerHasWeight layout cfg seed weight) :
    let m := core + 2 + 4 + capacity
    let answer := r.prepare D
    let slot := layerSlotOfGate D r.layer ⟨r.cursor, hcursor⟩
    let query := layerQueryLayout (core + 2) capacity kc hc
    let e := layerGateInstallLayout (capacity := capacity) layout.gate.frame
    let prepared := nativeLayerPreparedCfg e (query (Fin.last (kc + 1))) answer cfg
    let root := nativePreparedReplayRoot layout prepared seed replay
    let gate := (nativeLayerScanGate replay layout cursorTM skipTM resetTM recordTM hc hs hz hr).2
    let start := Sequential.start gate cfg
    let flag := if answer.isSome then [true] else []
    let visitClock := resetLimit + (replayClock + (max updateClock 1 + 1))
    let visitRadius := max resetRadius (max (replayRadius + 1) recordRadius)
    let gateClock := layerGateClock r answer N cursorClock skipClock visitClock
    let gateRadius := layerGateRadius r answer N radius cursorSpace skipSpace
      (m - (kc + 1 + 1)) (m - (ks + 1 + 1)) visitRadius
    (∀ total, nativeLayerHasWeight layout cfg seed total →
      ReplayBufferedQuery resetTM input (encReplayWeightState ⟨seed, total⟩)
          (encReplayWeightState ⟨seed, 0⟩) resetClock resetSpace ∧
        layerResetClock ⟨seed, total⟩ resetClock ≤ resetLimit ∧
        layerResetRadius ⟨seed, total⟩ (m - (kz + 1 + 1)) resetSpace radius ≤ resetRadius) →
    (∀ (g : LayerGate D r.layer), slot = some g →
      ReplayVisitReady layout root ([] : List (Fin N)) ⟨seed, 0⟩ →
      root.tapes.workTapes layout.gate.frame = tapeOfList (finWord g.val).reverse →
      NativeLayerRootAt (D := D) layout replay root g.val w seed bound replayClock
        replayRadius totalAt) →
    (∀ trace out, replay.runBranch root trace = some out → out.Halted →
      out.tapes.workTapeSymbols layout.gate.status = some true → totalAt out ≤ bound →
      let weight : ReplayWeightState := ⟨seed, totalAt out⟩
      ReplayBufferedQuery recordTM input (encLayerScanRecord (weight, r))
          (encLayerScanRegisters (r.record weight.total)) recordClock recordSpace ∧
        layerRecordClock weight r recordClock ≤ updateClock ∧
        layerRecordRadius weight r (m - (kr + 1 + 1)) recordSpace replayRadius ≤ recordRadius) →
    NativeLayerGateAt layout gate start r w slot seed flag bound gateClock gateRadius := by
  intro m answer slot query e prepared root gate start flag
    visitClock visitRadius gateClock gateRadius
    hreset hcore hrecord
  let replayed (trace : List ℕ) (weight : ℕ) :=
    ∃ out, replay.runBranch root trace = some out ∧ out.Halted ∧
      out.tapes.workTapeSymbols layout.gate.status = some true ∧ totalAt out = weight
  let lift := layerReplayTapes core capacity
  let status := lift layout.gate.status
  have hanswer : answer = slot.map (fun g => (finWord g.val).reverse) :=
    (indexedLayerSlots_at_cursor D r hcursor).2
  have heligibility : answer.isSome = slot.isSome := by
    rw [hanswer]
    cases slot <;> rfl
  let kept : Fin core ↪ Fin (core + 2) := Fin.castLEEmb (by omega)
  let reset := resetNativeLayerReplayWeight resetTM hz (kept layout.weight)
  let visit := reset.seq (replayAndRecordNativeLayerSlot replay kept layout.gate.status
    layout.weight recordTM hr)
  let entry := Sequential.start visit prepared
  obtain ⟨hheads, hdata, hroot, hskipData, hskipWeight, hgateClock,
      ⟨before, tail, hgateRun⟩, hgateSpace⟩ :=
    ready.gate_runBranch D hcursor cursorTM skipTM hc hs visit cursorClock cursorSpace
      skipClock skipSpace visitClock hcursorQuery hskipQuery
  let skip := skipNativeLayerSlot (base := core + 2) skipTM hs
  let TagState (take : Bool) := if take then layerMachineState visit else layerMachineState skip
  let embedVisit (out : AuxPDA.Cfg m Bool Bool (layerMachineState visit) input) :
      AuxPDA.Cfg m Bool Bool (layerMachineState gate) input :=
    Sequential.right (Sequential.right (Dispatch.embed (State := TagState) true out))
  have hhalted (out) (hh : out.Halted) : (embedVisit out).Halted :=
    Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mpr
      ((Dispatch.embed_halted_iff (State := TagState) true out).mpr hh))
  have hembed (out) (hh : out.Halted) :
      embedVisit out = ⟨out.tapes.withState none, out.stack⟩ :=
    AuxPDA.Cfg.ext (Cfg.ext (show (embedVisit out).tapes.state = none from hhalted out hh)
      rfl rfl rfl rfl) rfl
  have hproject (out) (hh : out.Halted) (registers : LayerScanRegisters)
      (ready : NativeLayerScanData (N := N) layout (embedVisit out) registers seed flag) :
      NativeLayerScanData (N := N) layout out registers seed flag := by
    rw [hembed out hh] at ready
    exact ready.withState out.tapes.state
  let visitReports (weight : ℕ) (trace : List ℕ) :=
    ∃ out, visit.runBranch entry trace = some out ∧ out.Halted ∧
      NativeLayerScanData (N := N) layout out (r.record weight) seed flag
  have hinstalled (g : LayerGate D r.layer) (hg : slot = some g) :
      (∃ total, ReplayVisitReady layout
        ⟨viewCfg lift prepared.tapes, prepared.stack⟩ ([] : List (Fin N)) ⟨seed, total⟩) ∧
        NativeLayerRootAt (D := D) layout replay root g.val w seed bound replayClock
          replayRadius totalAt := by
    have hword : answer = some (finWord g.val).reverse := by rw [hanswer, hg]; rfl
    obtain ⟨total, hprepared, hframe⟩ := hroot _ hword
    have hstartReady : ReplayVisitReady layout root ([] : List (Fin N)) ⟨seed, 0⟩ :=
      (hprepared.writeWeight ⟨seed, 0⟩).withState (some replay.q₀)
    have hstartWord : root.tapes.workTapes layout.gate.frame =
        tapeOfList (finWord g.val).reverse := by
      change Function.update (fun i => prepared.tapes.workTapes (lift i)) layout.weight
        (tapeOfList (encReplayWeightState ⟨seed, 0⟩)) layout.gate.frame = _
      rw [Function.update_of_ne (layout.retained_ne_frame (by simp)).symm]
      exact hframe
    exact ⟨⟨total, hprepared⟩, hcore g hg hstartReady hstartWord⟩
  have hvisit (heligible : answer.isSome = true) :
      visit.HaltsWithin visitClock entry ∧
        (∀ trace out, visit.runBranch entry trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (visitRadius : ℤ)) ∧
        (∀ trace out, visit.runBranch entry trace = some out → out.Halted →
          out.tapes.workTapeSymbols status = some true →
          ∃ before weight, replayed before weight ∧
            NativeLayerScanData (N := N) layout out (r.record weight) seed flag ∧
            nativeLayerHasWeight layout out seed weight) ∧
        (∀ before weight, replayed before weight →
          ∃ trace, visitReports weight trace) ∧
        ∀ weight, (∃! before, replayed before weight) →
          ∃! trace, visitReports weight trace := by
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (heligibility.symm.trans heligible)
    obtain ⟨⟨total, hprepared⟩, checked⟩ := hinstalled g hg
    have hweight : prepared.tapes.workTapes (lift layout.weight) =
        cfg.tapes.workTapes (lift layout.weight) :=
      nativeLayerPreparedCfg_weight layout cfg (query (Fin.last (kc + 1))) answer
    obtain ⟨hq, ht, hw⟩ := hreset total (hweight.symm.trans hprepared.weight_word)
    have hrecordBounded trace out hrun hh hs :=
      hrecord trace out hrun hh hs (checked.bounded trace out hrun hh hs)
    obtain ⟨hvClock, ⟨resetTrace, hvComplete, hvSound⟩, hvSpace⟩ :=
      hdata.visit_runBranch hprepared replay resetTM hz recordTM hr resetClock resetSpace hq
        replayClock recordClock recordSpace updateClock totalAt checked.halts checked.ready
        (fun trace out hrun hh hs => ⟨(hrecordBounded trace out hrun hh hs).1,
          (hrecordBounded trace out hrun hh hs).2.1⟩)
    refine ⟨hvClock.mono (Nat.add_le_add_right ht _), ?_, ?_, ?_, ?_⟩
    · intro trace out hrun i
      have hp j : |prepared.tapes.workTapePos j| ≤ (radius : ℤ) := by
        rw [hheads]
        exact hpos j
      exact (hvSpace radius replayRadius recordRadius hp hrad checked.space
        (fun trace out hrun hh hs => (hrecordBounded trace out hrun hh hs).2.2)
          trace out hrun i).trans
        (Int.ofNat_le.mpr (max_le_max_right _ hw))
    · intro trace out hrun hh hs
      obtain ⟨before, mid, _, _, hb, hm, hj, hv, hw⟩ := hvSound trace out hh hs hrun
      exact ⟨before, totalAt mid, ⟨mid, hb, hm, hj, rfl⟩, hv, hw⟩
    · rintro before weight ⟨mid, hb, hm, hj, rfl⟩
      obtain ⟨out, ho, hv, after, ha, _⟩ := hvComplete before mid hb hm hj
      exact ⟨resetTrace ++ (before ++ (0 :: after)), out, ha, ho, hv⟩
    · rintro weight ⟨kernel, ⟨mid, hr, hh, hs, rfl⟩, hkernel⟩
      obtain ⟨canonical, hcanonical, hdata, suffix, hrun, hunique⟩ := hvComplete kernel mid hr hh hs
      refine ⟨resetTrace ++ (kernel ++ (0 :: suffix)), ⟨canonical, hrun, hcanonical, hdata⟩, ?_⟩
      rintro other ⟨out, ho, hhalt, hrecorded⟩
      obtain ⟨branch, result, after, hsplit, hb, hhalted, hstatus, hresult, _⟩ :=
        hvSound other out hhalt hrecorded.success ho
      have hweight := r.record_injective (hresult.register_eq hrecorded)
      have htrace := hkernel branch ⟨result, hb, hhalted, hstatus, hweight⟩
      subst branch
      rw [hsplit] at ho
      exact hsplit.trans (congrArg
        (fun rest => resetTrace ++ (kernel ++ (0 :: rest))) (hunique after out ho hhalt).1)
  have hbounded (heligible : slot.isSome = true) (trace : List ℕ) (weight : ℕ)
      (ht : replayed trace weight) : weight ≤ bound := by
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp heligible
    obtain ⟨out, hrun, hh, hs, rfl⟩ := ht
    exact (hinstalled g hg).2.bounded trace out hrun hh hs
  refine NativeLayerGateAt.ofReports layout gate cfg r w slot seed flag bound gateClock
    gateRadius replayed hsaved hbounded
    (fun g hg => (hinstalled g hg).2.weights) (fun g hg => (hinstalled g hg).2.unique)
    (hgateClock (fun he => (hvisit he).1)) ?_ ?_ ?_ ?_ ?_
  · exact hgateSpace radius visitRadius hpos (fun he => (hvisit he).2.1)
  · refine ⟨before ++ (0 :: tail), _, ?_, rfl, hskipData, hskipWeight, ?_⟩
    · exact (hgateRun _ _ rfl).mpr (Or.inl ⟨rfl, rfl⟩)
    · intro trace out hrun hh hsuccess
      rcases (hgateRun trace out hh).mp hrun with hskip | ⟨rest, visited, he, _, hv, hhalt, rfl⟩
      · exact Or.inl hskip
      · obtain ⟨first, weight, hrep, hvalid, hw⟩ :=
          (hvisit he).2.2.1 rest visited hv hhalt hsuccess
        refine Or.inr ⟨heligibility.symm.trans he, first, weight, hrep, ?_, hw⟩
        change NativeLayerScanData (N := N) layout (embedVisit visited) (r.record weight)
          seed flag
        rw [hembed visited hhalt]
        exact hvalid.withState none
  · intro first weight hsome hrep
    have he := heligibility.trans hsome
    obtain ⟨rest, visited, hv, hh, hvalid⟩ := (hvisit he).2.2.2.1 first weight hrep
    refine ⟨before ++ (1 :: rest), embedVisit visited, ?_, hhalted visited hh, ?_⟩
    · exact (hgateRun _ _ (hhalted visited hh)).mpr
        (Or.inr ⟨rest, visited, he, rfl, hv, hh, rfl⟩)
    · rw [hembed visited hh]
      exact hvalid.withState none
  · refine ⟨before ++ (0 :: tail), ⟨_, (hgateRun _ _ rfl).mpr (Or.inl ⟨rfl, rfl⟩),
      rfl, hskipData⟩, ?_⟩
    rintro other ⟨out, hrun, hh, hregisters⟩
    rcases (hgateRun other out hh).mp hrun with hskip | ⟨rest, visited, he, _, hv, hhalt, rfl⟩
    · exact hskip.1
    · obtain ⟨first, weight, hrep, hvalid, _⟩ :=
        (hvisit he).2.2.1 rest visited hv hhalt hregisters.success
      exact (r.record_ne_skip weight
        (hvalid.register_eq (hproject visited hhalt r.skip hregisters))).elim
  · intro weight hsome hrootUnique
    have he := heligibility.trans hsome
    obtain ⟨rest, ⟨visited, hv, hh, hvalid⟩, hchosen⟩ := (hvisit he).2.2.2.2 weight hrootUnique
    refine ⟨before ++ (1 :: rest), ⟨embedVisit visited, ?_, hhalted visited hh, ?_⟩, ?_⟩
    · exact (hgateRun _ _ (hhalted visited hh)).mpr
        (Or.inr ⟨rest, visited, he, rfl, hv, hh, rfl⟩)
    · rw [hembed visited hh]
      exact hvalid.withState none
    · rintro other ⟨out, ho, halt, hon⟩
      rcases (hgateRun other out halt).mp ho with ⟨_, rfl⟩ |
        ⟨suffix, traveled, _, ht, hs, hhalt, rfl⟩
      · exact (r.record_ne_skip weight (hon.register_eq hskipData)).elim
      · rw [ht, hchosen suffix ⟨traveled, hs, hhalt,
          hproject traveled hhalt (r.record weight) hon⟩]

private def LayerSlot.selection (t : LayerTranscript D level) :
    (slot : LayerSlot D level) → Option slot.Tree
  | none => none
  | some g => t g

private def recordLayerTree (w : Fin N → ℕ) (target : LayerGate D level)
    (tally : LayerScanTally) : (slot : LayerSlot D level) → Option slot.Tree → LayerScanTally
  | none, _ => tally
  | some g, choice =>
    choice.elim tally fun p => tally.record (p.weight w) (decide (some g = some target))

/-- The numeric cursor records the same target weight as the indexed proof-tree tally. -/
private theorem LayerScanRegisters.record_tally_at_slot {D : LayeredSemiUnboundedCircuit (Fin N)}
    (r : LayerScanRegisters) (w : Fin N → ℕ) (target g : LayerGate D r.layer)
    (hcursor : r.cursor < N) (hslot : layerSlotOfGate D r.layer ⟨r.cursor, hcursor⟩ = some g)
    (htarget : r.target = target.val.val) (p : ProofTree D g.val) :
    (r.record (p.weight w)).tally = recordLayerTree w target r.tally (some g) (some p) := by
  have hindex : r.cursor = g.val.val := congrArg Fin.val
    ((layerSlotOfGate_eq_some_iff D r.layer ⟨r.cursor, hcursor⟩ g).mp hslot)
  have he : r.cursor = r.target ↔ some g = some target := by
    rw [hindex, htarget, Option.some.injEq]
    exact ⟨fun h => Subtype.ext (Fin.ext h),
      congrArg (fun x : LayerGate D r.layer => x.val.val)⟩
  change r.tally.record (p.weight w) (decide (r.cursor = r.target)) =
    r.tally.record (p.weight w) (decide (some g = some target))
  rw [Bool.decide_congr he]

/-- Per-iteration facts used to compose the native layer scan. A successful iteration
advances the gate cursor and records a proved weight or skips. A rejection closes the guard. -/
private structure LayerIteration (body : CountingAuxPDA q Bool Bool State)
    (guard : Option Bool → (Fin q → Option Bool) → Option Bool → Bool)
    (status : Fin q) (w : Fin N → ℕ) (target : LayerGate D level) where
  ready : AuxPDA.Cfg q Bool Bool State input → List (LayerSlot D level) → LayerScanTally → Prop
  flag : ∀ cfg gates tally, ready cfg gates tally →
    cfg.tapes.workTapeSymbols status = some true
  test : ∀ cfg gates tally, ready cfg gates tally → Loop.test guard cfg = !gates.isEmpty
  sound : ∀ cfg g rest tally, ready cfg (g :: rest) tally → ∀ indices out,
    body.runBranch (Loop.enter body cfg) indices = some out → out.Halted →
    (out.tapes.workTapeSymbols status ≠ some true ∧ Loop.test guard out = false) ∨
      ∃ choice : Option (LayerSlot.Tree g),
        ready out rest (recordLayerTree w target tally g choice)
  complete : ∀ cfg g rest tally, ready cfg (g :: rest) tally →
    ∀ choice : Option (LayerSlot.Tree g), ∃ indices out,
      body.runBranch (Loop.enter body cfg) indices = some out ∧ out.Halted ∧
      ready out rest (recordLayerTree w target tally g choice)
  unique : ∀ cfg g rest tally, ready cfg (g :: rest) tally →
    ∀ choice : Option (LayerSlot.Tree g),
    LayerSlot.HasUniqueMinimum w g choice →
    ∀ (indices other : List ℕ) out out',
      body.runBranch (Loop.enter body cfg) indices = some out → out.Halted →
      ready out rest (recordLayerTree w target tally g choice) →
      body.runBranch (Loop.enter body cfg) other = some out' → out'.Halted →
      ready out' rest (recordLayerTree w target tally g choice) → other = indices

private theorem LayerScanRegisters.nextFor_indices (r : LayerScanRegisters)
    (w : Fin N → ℕ) (slot : LayerSlot D level) (choice : Option slot.Tree) :
    let next := r.nextFor w slot choice
    next.limit = r.limit ∧ next.layer = r.layer ∧ next.target = r.target ∧
      next.cursor = r.skip.cursor := by
  cases slot with
  | none => exact ⟨rfl, rfl, rfl, rfl⟩
  | some g => cases choice <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem LayerScanRegisters.nextFor_tally (r : LayerScanRegisters) (w : Fin N → ℕ)
    (target : LayerGate D level) (slot : LayerSlot D level) (choice : Option slot.Tree)
    (hcursor : r.cursor < N) (hlayer : r.layer = level) (htarget : r.target = target.val.val)
    (hslot : layerSlotOfGate D level ⟨r.cursor, hcursor⟩ = slot) :
    (r.nextFor w slot choice).tally = recordLayerTree w target r.tally slot choice := by
  subst level
  cases slot with
  | none => rfl
  | some g =>
    cases choice with
    | none => rfl
    | some p => exact r.record_tally_at_slot w target g hcursor hslot htarget p

private theorem LayerScanRegisters.Bounded.nextFor {r : LayerScanRegisters} {bound : ℕ}
    (hr : r.Bounded bound) (hlt : r.cursor < r.limit) (w : Fin N → ℕ)
    (hweight : ∀ (g : LayerGate D level) (p : ProofTree D g.val), p.weight w ≤ bound)
    (slot : LayerSlot D level) (choice : Option slot.Tree) :
    (r.nextFor w slot choice).Bounded bound := by
  cases slot with
  | none => exact hr.skip hlt
  | some g =>
    cases choice with
    | none => exact hr.skip hlt
    | some p => exact hr.record hlt (hweight g p)

open MultiTapeTM in
/-- The physical and numeric invariants of a scan of one fixed layer and target. -/
private structure NativeLayerIndexedReady {core capacity : ℕ} {S : Type}
    {D : LayeredSemiUnboundedCircuit (Fin N)} {level : ℕ}
    (layout : ReplayVisitLayout core)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input)
    (target : LayerGate D level) (seed : List Bool) (bound : ℕ)
    (r : LayerScanRegisters) : Prop where
  tapes : NativeLayerScanReady (N := N) layout cfg r seed
  limit : r.limit = N
  layer : r.layer = level
  target_eq : r.target = target.val.val
  bounded : r.Bounded bound
  saved : ∃ weight ≤ bound, nativeLayerHasWeight layout cfg seed weight

private def initialLayerScanRegisters (limit level target : ℕ) : LayerScanRegisters :=
  ⟨limit, 0, level, target, ⟨0, 0, none⟩⟩

open MultiTapeTM in
/-- The persistent replay tapes start with two marked gate words, a success bit and
the requested seed with a zero weight total. -/
private def initialReplayCfg {core : ℕ} {S : Type}
    (layout : ReplayVisitLayout core) (count : ℕ) (seed : List Bool) :
    AuxPDA.Cfg core Bool Bool S input :=
  let words (i : Fin core) :=
    if i = layout.gate.frame ∨ i = layout.gate.guess then List.replicate count.size true
    else if i = layout.gate.status then encBool true
    else if i = layout.weight then encReplayWeightState ⟨seed, 0⟩
    else []
  let heads (i : Fin core) := if i ∈ layout.scratch then layout.origin i else 0
  ⟨⟨none, 0, fun i => tapeOfList (words i), heads, []⟩, []⟩

open MultiTapeTM in
private theorem initialReplayCfg_ready {core : ℕ} {S : Type}
    (layout : ReplayVisitLayout core) (count : ℕ) (seed : List Bool) :
    ReplayVisitReady layout (initialReplayCfg (input := input) (S := S) layout count seed)
      ([] : List (Fin count)) ⟨seed, 0⟩ := by
  let c := initialReplayCfg (input := input) (S := S) layout count seed
  have hnodup := layout.registers_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnodup
  obtain ⟨hf, hg, hs, _⟩ := hnodup
  have hframe : layout.gate.frame ∉ layout.scratch := layout.scratch_separate _ (by simp)
  have hguess : layout.gate.guess ∉ layout.scratch := layout.scratch_separate _ (by simp)
  have hstatus : layout.gate.status ∉ layout.scratch := layout.scratch_separate _ (by simp)
  have hweight : layout.weight ∉ layout.scratch := layout.scratch_separate _ (by simp)
  have hstatusWord : c.tapes.workTapes layout.gate.status = tapeOfList (encBool true) := by
    have hne : layout.gate.status ≠ layout.gate.frame ∧ layout.gate.status ≠ layout.gate.guess :=
      ⟨fun e => hf (Or.inr (Or.inl e.symm)), fun e => hg (Or.inl e.symm)⟩
    simp [c, initialReplayCfg, hne.1, hne.2]
  have hstatusPos : c.tapes.workTapePos layout.gate.status = 0 := by
    simp [c, initialReplayCfg, hstatus]
  refine ⟨⟨rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_, hstatusPos⟩, ?_, ?_, ?_, ?_⟩
  · change c.tapes.workTapes layout.gate.status (c.tapes.workTapePos layout.gate.status) = _
    rw [hstatusPos, hstatusWord]
    simp [encBool_apply, tapeOfList_zero]
  · exact ⟨List.replicate count.size true, List.length_replicate, by simp [initialReplayCfg]⟩
  · simp [initialReplayCfg, hframe]
  · have hne : layout.weight ≠ layout.gate.frame ∧ layout.weight ≠ layout.gate.guess :=
      ⟨fun e => hf (Or.inr (Or.inr e.symm)), fun e => hg (Or.inr e.symm)⟩
    simp [initialReplayCfg, hne.1, hne.2, Ne.symm hs]
  · simp [initialReplayCfg, hweight]
  · exact ⟨List.replicate count.size true, List.length_replicate, by simp [initialReplayCfg]⟩
  · simp [initialReplayCfg, hguess]
  · intro i hi
    have hne : ∀ j ∈ [layout.gate.frame, layout.gate.guess, layout.gate.status, layout.weight],
        i ≠ j := fun j hj he => layout.scratch_separate j hj (he ▸ hi)
    simp [initialReplayCfg, hne layout.gate.frame (by simp), hne layout.gate.guess (by simp),
      hne layout.gate.status (by simp), hne layout.weight (by simp)]
  · intro i hi
    simp [initialReplayCfg, hi]

open MultiTapeTM in
/-- The sweep's initial cursor, its loop guard, and all framing origins, on top of the
initial replay workspace. -/
private def initialNativeLayerScan {core capacity : ℕ} {S : Type}
    (layout : ReplayVisitLayout core) (limit level target : ℕ) (seed : List Bool) :
    AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input :=
  let base := core + 2
  let cursor := layerFrameLayout base capacity 1
  let framingTape := layerFrameLayout base capacity 0
  let guard := layerRegisterStoreLayout base capacity (layerScanFlag (core := core)).castSucc 0
  let words (i : Fin (base + 4 + capacity)) :=
    if i = cursor then encLayerScanRegisters (initialLayerScanRegisters limit level target)
    else if i = guard then encBool (decide (0 < limit))
    else []
  (initialReplayCfg layout limit seed).embedTapes (layerReplayTapes core capacity)
    (fun i => tapeOfList (words i)) (fun i => if i = framingTape then 1 else 0)

open MultiTapeTM in
private theorem initialNativeLayerScan_ready {core capacity : ℕ} {S : Type}
    {D : LayeredSemiUnboundedCircuit (Fin N)} {level : ℕ}
    (layout : ReplayVisitLayout core) (target : LayerGate D level) (seed : List Bool)
    (bound : ℕ) :
    NativeLayerIndexedReady layout
      (initialNativeLayerScan (input := input) (capacity := capacity) (S := S)
        layout N level target.val.val seed) target seed bound
      (initialLayerScanRegisters N level target.val.val) := by
  let base := core + 2
  let m := base + 4 + capacity
  let lift := layerReplayTapes core capacity
  let cursor := layerFrameLayout base capacity 1
  let framingTape := layerFrameLayout base capacity 0
  let guard := layerRegisterStoreLayout base capacity (layerScanFlag (core := core)).castSucc 0
  let init := initialLayerScanRegisters N level target.val.val
  let c := initialReplayCfg (input := input) (S := S) layout N seed
  let out := initialNativeLayerScan (input := input) (capacity := capacity) (S := S)
    layout N level target.val.val seed
  let words (i : Fin m) :=
    if i = cursor then encLayerScanRegisters init
    else if i = guard then encBool (decide (0 < N))
    else []
  let heads (i : Fin m) : ℤ := if i = framingTape then 1 else 0
  have hge {i : Fin m} (hi : core ≤ i.val) : i ∉ Set.range lift := by
    rintro ⟨j, rfl⟩
    exact (Nat.not_le_of_lt j.isLt) hi
  have hword {i : Fin m} (hi : core ≤ i.val) : out.tapes.workTapes i = tapeOfList (words i) :=
    embed_workTapes_of_notMem_range _ _ _ _ (hge hi)
  have hpos {i : Fin m} (hi : core ≤ i.val) : out.tapes.workTapePos i = heads i :=
    embed_workTapePos_of_notMem_range _ _ _ _ (hge hi)
  have hc : core ≤ cursor.val := by change core ≤ core + 2; omega
  have hg : core ≤ guard.val := le_rfl
  have hgc : guard ≠ cursor := Fin.ne_of_val_ne (by change core ≠ core + 2; omega)
  have hgp : guard ≠ framingTape :=
    Fin.ne_of_val_ne (by change core ≠ core + 2 + 2; omega)
  have hcp : cursor ≠ framingTape :=
    (layerFrameLayout base capacity).injective.ne (by decide : (1 : Fin 3) ≠ 0)
  have hinit := initialReplayCfg_ready (input := input) (S := S) layout N seed
  have hv : viewCfg lift out.tapes = c.tapes :=
    viewCfg_embed lift c.tapes (fun i => tapeOfList (words i)) heads
  let mark := List.replicate N.size true
  have hmark : c.tapes.workTapes layout.gate.frame = tapeOfList mark := by
    simp [c, initialReplayCfg, mark]
  have hcore : maskIdleReplayFrame layout N
      ⟨viewCfg lift out.tapes, out.stack⟩ = c := by
    rw [hv]
    refine AuxPDA.Cfg.ext (Cfg.ext rfl rfl ?_ rfl rfl) rfl
    change Function.update c.tapes.workTapes layout.gate.frame (tapeOfList mark) = _
    rw [← hmark, Function.update_eq_self]
  refine ⟨?_, rfl, rfl, rfl, ?_, ⟨0, Nat.zero_le _, ?_⟩⟩
  · refine ⟨⟨0, hcore ▸ hinit⟩,
      ⟨mark, by simp [mark], (embed_workTapes_embed lift c.tapes _ _ _).trans hmark⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · simpa [words] using hword hc
    · simpa [heads, hcp] using hpos hc
    · change out.tapes.workTapes guard = tapeOfList (encBool (decide (0 < N)))
      rw [hword hg]
      simp only [words, ite_eq_right hgc, ite_true]
    · simpa [heads, hgp] using hpos hg
    · intro i hi hic
      have hig : i ≠ guard := by
        intro he
        change core + 1 ≤ i.val at hi
        rw [he] at hi
        exact (Nat.not_succ_le_self core) hi
      refine ⟨?_, hpos (Nat.le_of_succ_le hi)⟩
      change i ≠ cursor at hic
      change out.tapes.workTapes i = _
      rw [hword (Nat.le_of_succ_le hi)]
      simp only [words, ite_eq_right hic, ite_eq_right hig, tapeOfList_nil]
  · constructor <;> simp [initialLayerScanRegisters]
  · exact (embed_workTapes_embed lift c.tapes _ _ _).trans hinit.weight_word

private structure LayerSweepRequest where
  /-- Number of gate IDs in the compiled circuit. -/
  limit : ℕ
  /-- Layer to sweep. -/
  level : ℕ
  /-- Gate in that layer whose minimum weight is requested. -/
  target : ℕ
  /-- The retained isolation seed. -/
  seed : List Bool
  /-- Number of true gates expected in the layer. -/
  expectedCount : ℕ
  /-- Sum of minimum weights expected in the layer. -/
  expectedTotal : ℕ

open MultiTapeTM in
/-- The gate count, layer, gate ID, seed and count are framed before the binary weight sum. -/
private enc_structure encLayerSweepRequest : LayerSweepRequest where
  limit : encNat, level : encNat, target : encNat, seed : encBits,
  expectedCount : encNat, expectedTotal : encNat

/-- Select the next child while retaining the layer, seed and expected tally. -/
private def LayerSweepRequest.retarget (r : LayerSweepRequest) (child : ℕ) : LayerSweepRequest :=
  { r with target := child }

open MultiTapeTM in
/-- The controller word contains the framed binary child ID followed by the
previous-layer context. -/
private abbrev encLayerSweepRetarget :=
  encProd encNat encLayerSweepRequest

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem layerSweepRetarget_inSpace :
    ComputableInSpace (fun p : ℕ × LayerSweepRequest => p.2.retarget p.1)
      encLayerSweepRetarget encLayerSweepRequest (fun p => (encLayerSweepRetarget p).length) := by
  have hp := budget_id (enc := encLayerSweepRetarget) (.refl _)
  have hr := hp.snd'
  exact encLayerSweepRequest_mk_budget (encLayerSweepRequest_limit_budget hr)
    (encLayerSweepRequest_level_budget hr) hp.fst' (encLayerSweepRequest_seed_budget hr)
    (encLayerSweepRequest_expectedCount_budget hr) (encLayerSweepRequest_expectedTotal_budget hr)

section LayerControllerCommand

open MultiTapeTM MultiTapeTM.ComputableInSpace

private structure LayerChildCommand where
  /-- Saved state for the deterministic reply handler. -/
  resume : LayerReplyContext
  /-- Complete request for the previous-layer sweep. -/
  request : LayerSweepRequest

/-- The framed continuation followed by the sweep request with its selected target. -/
private enc_structure encLayerChildCommand : LayerChildCommand where
  resume : encLayerReplyContext, request : encLayerSweepRequest

private inductive LayerControllerCommand where
  | advance (next : NextLayerState ℕ)
  | child (call : LayerChildCommand)
  | done (tally : Option LayerScanTally)

private abbrev encLayerControllerPayload :=
  encSum encNextLayerState (encSum encLayerChildCommand (encSilentOption encNativeLayerTally))

/-- Tag bits precede a new state, a prepared sweep call, or a final tally. -/
private def encLayerControllerCommand : LayerControllerCommand ↪ List Bool :=
  (⟨(fun
    | .advance next => .inl next
    | .child call => .inr (.inl call)
    | .done tally => .inr (.inr tally)),
    fun a b h => by cases a <;> cases b <;> cases h <;> rfl⟩ :
      LayerControllerCommand ↪ NextLayerState ℕ ⊕ (LayerChildCommand ⊕ Option LayerScanTally)).trans
    encLayerControllerPayload

private structure LayerCommandContext where
  /-- The current previous-layer tally and retained seed. -/
  sweep : LayerSweepRequest
  /-- The parent cursor saved before requesting a child. -/
  parent : ℕ
  /-- The next-layer tally saved before requesting a child. -/
  tally : Option LayerScanTally

/-- The framed sweep word and parent cursor followed by the saved next-layer tally. -/
private enc_structure encLayerCommandContext : LayerCommandContext where
  sweep : encLayerSweepRequest, parent : encNat, tally : (encSilentOption encNativeLayerTally)

private def LayerCommandContext.prepare (r : LayerCommandContext) :
    NextLayerAction ℕ → LayerControllerCommand
  | .advance next => .advance next
  | .query child resume => .child ⟨⟨r.parent, r.tally, resume⟩, r.sweep.retarget child⟩
  | .done tally => .done tally

/-- The retained sweep context is framed before the current action's tagged word. -/
private abbrev encLayerCommandPreparation := encProd encLayerCommandContext encNextLayerAction

private theorem layerCommandPrepare_inSpace :
    ComputableInSpace (fun p : LayerCommandContext × NextLayerAction ℕ => p.1.prepare p.2)
      encLayerCommandPreparation encLayerControllerCommand
      (fun p => (encLayerCommandPreparation p).length) := by
  let encQ := encProd encNat encNextLayerResume
  let encT := encSilentOption encNativeLayerTally
  let encC := encLayerCommandContext
  have hadvance : ComputableInSpace
      (fun p : LayerCommandContext × NextLayerState ℕ => LayerControllerCommand.advance p.2)
      (encProd encC encNextLayerState) encLayerControllerCommand
      (fun p => (encProd encC encNextLayerState p).length) :=
    (budget_sumInl (encC := encSum encLayerChildCommand encT)
      (snd encC encNextLayerState)).of_enc_eq fun _ => rfl
  have hchild : ComputableInSpace
      (fun (⟨ctx, target, resume⟩ : LayerCommandContext × (ℕ × NextLayerResume ℕ)) =>
        ctx.prepare (.query target resume))
      (encProd encC encQ) encLayerControllerCommand (fun p => (encProd encC encQ p).length) := by
    have h := budget_id (enc := encProd encC encQ) (.refl _)
    have hresume := encLayerReplyContext_mk_budget (encLayerCommandContext_parent_budget h.fst')
      (encLayerCommandContext_tally_budget h.fst') h.snd'.snd'
    have hreq := budget_comp_linear layerSweepRetarget_inSpace
      (budget_prod h.snd'.fst' (encLayerCommandContext_sweep_budget h.fst'))
    exact (budget_sumInr (encB := encNextLayerState) (budget_sumInl (encC := encT)
      (encLayerChildCommand_mk_budget hresume hreq))).of_enc_eq fun _ => rfl
  have hdone : ComputableInSpace
      (fun p : LayerCommandContext × Option LayerScanTally => LayerControllerCommand.done p.2)
      (encProd encC encT) encLayerControllerCommand (fun p => (encProd encC encT p).length) :=
    (budget_sumInr (encB := encNextLayerState) (budget_sumInr (encB := encLayerChildCommand)
      (snd encC encT))).of_enc_eq fun _ => rfl
  refine ((sumElimSnd hadvance (sumElimSnd hchild hdone)).of_encIn_eq
    (fun p : LayerCommandContext × NextLayerAction ℕ => (p.1, nextLayerActionPayload p.2))
    (fun _ => rfl)).of_enc_eq ?_
  rintro ⟨_, action⟩
  cases action <;> rfl

/-- The buffered sweep request and the scan state, absent if the preceding sweep failed. -/
private structure LayerControllerRegisters where
  request : LayerSweepRequest
  state : Option (NextLayerState ℕ)

/-- Frame the preceding sweep request before the optional next-layer scan state. -/
private enc_structure encLayerControllerRegisters : LayerControllerRegisters where
  request : encLayerSweepRequest, state : (encSilentOption encNextLayerState)

private def LayerSweepRequest.command (r : LayerSweepRequest)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild] (hN : 0 < N)
    (state : Option (NextLayerState ℕ)) : Option LayerControllerCommand :=
  state.map fun scan =>
    (⟨r, scan.parent, scan.tally⟩ : LayerCommandContext).prepare
      ((⟨scan, r.level, r.seed⟩ : LayerActionRequest).forCircuit C hN)

/-- Preparing a command preserves the indexed action and frames its child request, if any,
with the retained seed, tally, and continuation. -/
private theorem LayerSweepRequest.command_of_indexed (r : LayerSweepRequest)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild] (hN : 0 < N)
    (seed : Fin (Cslib.Code.JustesenFamily.codeLength N 0) → Bool) (hs : r.seed = List.ofFn seed)
    (state : NextLayerState (Fin N)) :
    r.command C hN (some (state.mapIndex Fin.val)) =
      some ((⟨r, state.parent, state.tally⟩ : LayerCommandContext).prepare
        ((C.nextLayerAction r.level (C.generatedGateWeight seed) state).mapIndex Fin.val)) := by
  unfold LayerSweepRequest.command
  simp only [Option.map_some, hs, LayerActionRequest.forCircuit_of_indexed]
  rfl

open AuxPDA AuxPDACompiler in
/-- A deterministic buffered query selects and prepares a command from the retained
sweep context and the optional scan state. A failed child response yields no command. -/
private theorem exists_compiledLayerCommandQuery {A : Type} (encA : A ↪ List Bool)
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (spaceFactor timeFactor timeDegree factor : ℕ) :
    let s (a : A) := spaceFactor * ((encA a).length.log2 + 1)
    let t (a : A) := timeFactor * ((encA a).length + 1) ^ timeDegree
    ∃ (d : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (d + 1) Bool Q) (B D W outputFactor : ℕ),
      ∀ (r : LayerControllerRegisters) a,
        (encLayerControllerRegisters r).length ≤ factor * ((encA a).length.log2 + 1) →
        let command := @LayerSweepRequest.command _ r.request
          (compileAuxPDA M eStack eState (encA a) (s a) (t a))
          (fun _ _ => Classical.propDecidable _) (Nat.zero_lt_succ _) r.state
        let answer := encSilentOption encLayerControllerCommand command
        ReplayBufferedQuery tm (encA a) (encLayerControllerRegisters r) answer
          (B * ((encA a).length + 1) ^ D) (W * ((encA a).length.log2 + 1)) ∧
        answer.length ≤ outputFactor * ((encA a).length.log2 + 1) := by
  classical
  intro s t
  obtain ⟨hs, ht⟩ := compileAuxPDA_window_clock_inSpace encA spaceFactor timeFactor timeDegree
  have hRadius : s ≼ fun a => (encA a).length.log2 + 1 :=
    .of_le_linear spaceFactor 0 fun _ => by simp [s]
  let circuit (p : LayerControllerRegisters × A) :=
    compileAuxPDA M eStack eState (encA p.2) (s p.2) (t p.2)
  refine exists_replayBufferedQuery_of_budget encLayerControllerRegisters encA
    (encSilentOption encLayerControllerCommand) s t hs ht hRadius
    (f := fun p => p.1.request.command (circuit p) (Nat.zero_lt_succ _) p.1.state) factor ?_
  intro _ hctx hs' hRadius' ht'
  have hreg := budget_registers hctx
  have hc := encLayerControllerRegisters_request_budget hreg
  have hsuspended := encLayerControllerRegisters_state_budget hreg
  have hscan := budget_optionGetD (⟨0, none, .inspect⟩ : NextLayerState ℕ) hsuspended
  have hreq := encLayerActionRequest_mk_budget hscan (encLayerSweepRequest_level_budget hc)
    (encLayerSweepRequest_seed_budget hc)
  have haction := compiledLayerAction_inSpace M eStack eState hctx hs' hRadius' ht' hreq
  have hprepare := encLayerCommandContext_mk_budget hc (encNextLayerState_parent_budget hscan)
    (encNextLayerState_tally_budget hscan)
  have hcommand := budget_comp_linear layerCommandPrepare_inSpace
    (budget_prod hprepare haction)
  exact (budget_ite (budget_optionIsSome hsuspended) (budget_optionSome hcommand)
    (budget_const none)).of_enc_eq fun p => by
    obtain ⟨⟨_, _ | _⟩, _⟩ := p <;> rfl

/-- The next state after the selected handler returns. Completion and failed sweeps
leave the state register blank. -/
private def LayerControllerCommand.nextState (command : LayerControllerCommand)
    (reply : Option (Option ℕ)) : Option (NextLayerState ℕ) :=
  match command with
  | .advance next => some next
  | .child c => applyLayerReply (c.resume, reply)
  | .done _ => none

/-- Every resumed command has a bounded-index state with smaller rank. The bound uses the
same rank as the indexed controller, so changing an identifier's encoding has no cost. -/
private theorem LayerSweepRequest.command_nextState_rank_lt (r : LayerSweepRequest)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild] (hN : 0 < N)
    (seed : Fin (Cslib.Code.JustesenFamily.codeLength N 0) → Bool) (hs : r.seed = List.ofFn seed)
    (state : NextLayerState (Fin N)) (command : LayerControllerCommand)
    (hc : r.command C hN (some (state.mapIndex Fin.val)) = some command)
    (reply : Option (Option ℕ)) :
    match command.nextState reply with
    | none => True
    | some next =>
      ∃ indexed : NextLayerState (Fin N),
        next = indexed.mapIndex Fin.val ∧ indexed.rank N < state.rank N := by
  rw [r.command_of_indexed C hN seed hs state, Option.some.injEq] at hc
  subst command
  have hd := C.nextLayerAction_decreases r.level (C.generatedGateWeight seed) state
  cases ha : C.nextLayerAction r.level (C.generatedGateWeight seed) state with
  | advance next =>
    rw [ha] at hd
    exact ⟨next, rfl, hd⟩
  | query child resume =>
    rw [ha] at hd
    cases reply with
    | none => trivial
    | some reply =>
      change match applyLayerReply (⟨state.parent, state.tally, resume.mapIndex Fin.val⟩,
          some reply) with
        | none => True
        | some next => ∃ indexed : NextLayerState (Fin N),
            next = indexed.mapIndex Fin.val ∧ indexed.rank N < state.rank N
      rw [applyLayerReply_of_indexed state resume reply]
      exact ⟨state.continueQuery resume reply, rfl, hd reply⟩
  | done _ => trivial

private inductive LayerCommandRoute where
  | reject
  | advance
  | child
  | done

private def layerCommandRoute : Option LayerControllerCommand → LayerCommandRoute
  | none => .reject
  | some (.advance _) => .advance
  | some (.child _) => .child
  | some (.done _) => .done

private def LayerCommandRoute.flag (route : LayerCommandRoute) (high : Bool) : Bool :=
  match route with
  | .reject => false
  | .advance => !high
  | .child => high
  | .done => true

/-- Advance the prefix reader, or identify the branch as soon as its tag is complete. -/
private def readLayerCommandTag (i : Fin 3) (bit : Bool) : Fin 3 ⊕ LayerCommandRoute :=
  if i = 0 then (if bit then .inl 1 else .inr .reject)
  else if i = 1 then (if bit then .inl 2 else .inr .advance)
  else .inr (if bit then .done else .child)

open Internal.FrameMachines in
/-- Skip the child-command tag, then project one component of the framed payload. -/
private def layerChildPayloadT (resume : Bool) :
    Transducer Bool (Fin 3 ⊕ Option FrameState) where
  q₀ := .inl 0
  step
    | .inl i, bit =>
      match readLayerCommandTag i bit with
      | .inl next => (.inl next, [])
      | .inr .child => (.inr (some .marker), [])
      | .inr _ => (.inr none, [])
    | .inr none, _ => (.inr none, [])
    | .inr (some state), bit =>
      let out := (readFrameT resume).step state bit
      (.inr (some out.1), out.2)
  final _ := []
  length_step_le q bit := by
    cases q with
    | inl i => fin_cases i <;> cases bit <;> exact Nat.zero_le _
    | inr state =>
      cases state with
      | none => exact Nat.zero_le _
      | some state => exact (readFrameT resume).length_step_le state bit
  length_final_le _ := by decide

open Internal.FrameMachines in
private theorem layerChildPayloadT_run_frame (resume : Bool) (state : FrameState)
    (w : List Bool) :
    (layerChildPayloadT resume).run (.inr (some state)) w = (readFrameT resume).run state w := by
  induction w generalizing state with
  | nil => rfl
  | cons bit w ih =>
    change ((readFrameT resume).step state bit).2 ++
      (layerChildPayloadT resume).run (.inr (some ((readFrameT resume).step state bit).1)) w =
        ((readFrameT resume).step state bit).2 ++
          (readFrameT resume).run ((readFrameT resume).step state bit).1 w
    rw [ih]

private def LayerChildCommand.payloadWord (c : LayerChildCommand) (resume : Bool) : List Bool :=
  if resume then encLayerReplyContext c.resume else encLayerSweepRequest c.request

open Internal.FrameMachines in
private theorem layerChildPayloadT_run (resume : Bool) (c : LayerChildCommand) :
    (layerChildPayloadT resume).run (layerChildPayloadT resume).q₀
      (encSilentOption encLayerControllerCommand (some (.child c))) = c.payloadWord resume := by
  let left := encLayerReplyContext c.resume
  let right := encLayerSweepRequest c.request
  have hword : encSilentOption encLayerControllerCommand (some (.child c)) =
      true :: true :: false :: (delimit left ++ right) := rfl
  rw [hword]
  have htag : (layerChildPayloadT resume).run (layerChildPayloadT resume).q₀
      (true :: true :: false :: (delimit left ++ right)) =
      (layerChildPayloadT resume).run (.inr (some .marker)) (delimit left ++ right) := rfl
  rw [htag, layerChildPayloadT_run_frame]
  cases resume with
  | false => exact (readFrameT_run_false _).trans (dropDelimited_delimit_append left right)
  | true => exact (readFrameT_run_true _).trans (undelimit_delimit_append left right)

open Internal.FrameMachines in
/-- Project either the saved continuation or the complete request from a stored child command. -/
private noncomputable def projectLayerChildPayload {m : ℕ}
    (resume : Bool) (e : Fin 3 ↪ Fin m) :=
  (layerChildPayloadT resume).projectWorkWord true e

open Internal.FrameMachines in
/-- The projected word starts at cell zero. The source command, scratch tape, other
work tapes and input position are preserved. -/
private theorem transformsWordsAt_projectLayerChildPayload {m : ℕ}
    (resume : Bool) (e : Fin 3 ↪ Fin m) (c : LayerChildCommand) (input : List Bool)
    (pos : ℕ) (ws : Fin m → List Bool)
    (hsource : ws (e 1) = encSilentOption encLayerControllerCommand (some (.child c)))
    (hdest : ws (e 0) = []) (hscratch : ws (e 2) = []) :
    let word := encSilentOption encLayerControllerCommand (some (.child c))
    let answer := c.payloadWord resume
    TransformsWordsAt (projectLayerChildPayload resume e) input pos pos ws
      (Function.update ws (e 0) answer) []
      (4 * word.length + answer.length + 14)
      (2 * word.length + 2 * answer.length + 18 + (m - 3)) := by
  simpa only [projectLayerChildPayload, hsource, layerChildPayloadT_run] using
    (layerChildPayloadT resume).transformsWordsAt_projectWorkWord true e input pos ws hdest hscratch

private def layerChildResumeTapes {m : ℕ} (e : Fin 4 ↪ Fin m) : Fin 3 ↪ Fin m :=
  ((1 : Fin 4).succAboveEmb).trans e

private def layerChildRequestTapes {m : ℕ} (e : Fin 4 ↪ Fin m) : Fin 3 ↪ Fin m :=
  ((0 : Fin 4).succAboveEmb).trans e

/-- Install the continuation and child request on separate work tapes. -/
private noncomputable def loadLayerChildCommand {m : ℕ} (e : Fin 4 ↪ Fin m) :=
  (projectLayerChildPayload true (layerChildResumeTapes e)).seq
    (projectLayerChildPayload false (layerChildRequestTapes e))

/-- The packet is read from tape 2. Tapes 0 and 1 receive the continuation and request,
respectively, with the source and scratch tape preserved. -/
private theorem transformsWordsAt_loadLayerChildCommand {m : ℕ} (e : Fin 4 ↪ Fin m)
    (c : LayerChildCommand) (input : List Bool) (pos : ℕ) (ws : Fin m → List Bool)
    (hresume : ws (e 0) = []) (hrequest : ws (e 1) = [])
    (hsource : ws (e 2) = encSilentOption encLayerControllerCommand (some (.child c)))
    (hscratch : ws (e 3) = []) :
    let word := encSilentOption encLayerControllerCommand (some (.child c))
    let resume := encLayerReplyContext c.resume
    let request := encLayerSweepRequest c.request
    TransformsWordsAt (loadLayerChildCommand e) input pos pos ws
      (Function.update (Function.update ws (e 0) resume) (e 1) request) []
      (8 * word.length + resume.length + request.length + 28)
      (4 * word.length + 2 * resume.length + 2 * request.length + 36 + 2 * (m - 3)) := by
  intro word resume request
  let done := Function.update ws (e 0) resume
  have hkeep (i : Fin 4) (hi : i ≠ 0) : done (e i) = ws (e i) :=
    Function.update_of_ne (e.injective.ne hi) ..
  have h₁ := transformsWordsAt_projectLayerChildPayload true (layerChildResumeTapes e)
    c input pos ws hsource hresume hscratch
  have h₂ := transformsWordsAt_projectLayerChildPayload false (layerChildRequestTapes e)
    c input pos done ((hkeep 2 (by decide)).trans hsource) ((hkeep 1 (by decide)).trans hrequest)
    ((hkeep 3 (by decide)).trans hscratch)
  have hLeft : c.payloadWord true = resume := rfl
  have hRight : c.payloadWord false = request := rfl
  apply (h₁.seq h₂).mono <;>
    simp only [hLeft, hRight, word, resume, request] <;> omega

/-- Recognize exactly the outer option and command tags. The payload is passed over
without emitting more bits. -/
private def layerRouteFlagT (high : Bool) : Transducer Bool (Option (Fin 3)) where
  q₀ := some 0
  step
    | none, _ => (none, [])
    | some i, bit =>
      match readLayerCommandTag i bit with
      | .inl next => (some next, [])
      | .inr route => (none, [route.flag high])
  final state := if state.isSome then [false] else []
  length_step_le q b := by
    cases q with
    | none => exact Nat.zero_le _
    | some i => fin_cases i <;> cases b <;> decide +revert
  length_final_le state := by cases state <;> decide +revert

private theorem layerRouteFlagT_done (high : Bool) (word : List Bool) :
    (layerRouteFlagT high).run none word = [] := by
  induction word with
  | nil => rfl
  | cons b rest ih =>
    change (layerRouteFlagT high).run none rest = []
    exact ih

private theorem layerRouteFlagT_run (high : Bool) (command : Option LayerControllerCommand) :
    (layerRouteFlagT high).run (layerRouteFlagT high).q₀
      (encSilentOption encLayerControllerCommand command)
        = [(layerCommandRoute command).flag high] := by
  cases command with
  | none => rfl
  | some command =>
    cases command with
    | advance next =>
      have hword : encSilentOption encLayerControllerCommand (some (.advance next)) =
          true :: false :: encNextLayerState next := rfl
      rw [hword]
      change (LayerCommandRoute.advance.flag high) ::
        (layerRouteFlagT high).run none (encNextLayerState next) = _
      rw [layerRouteFlagT_done]
      rfl
    | child c =>
      have hword : encSilentOption encLayerControllerCommand (some (.child c)) =
          true :: true :: false :: encLayerChildCommand c := rfl
      rw [hword]
      change (LayerCommandRoute.child.flag high) ::
        (layerRouteFlagT high).run none (encLayerChildCommand c) = _
      rw [layerRouteFlagT_done]
      rfl
    | done tally =>
      have hword : encSilentOption encLayerControllerCommand (some (.done tally)) =
          true :: true :: true :: encSilentOption encNativeLayerTally tally := rfl
      rw [hword]
      change (LayerCommandRoute.done.flag high) ::
        (layerRouteFlagT high).run none (encSilentOption encNativeLayerTally tally) = _
      rw [layerRouteFlagT_done]
      rfl

private noncomputable def loadLayerCommandRoute {m : ℕ} (e : Fin 4 ↪ Fin m) :=
  ((layerRouteFlagT true).projectWorkWord true (layerChildResumeTapes e)).seq
    ((layerRouteFlagT false).projectWorkWord true (layerChildRequestTapes e))

private def layerCommandRouteWords {m : ℕ} (e : Fin 4 ↪ Fin m)
    (command : Option LayerControllerCommand) (ws : Fin m → List Bool) : Fin m → List Bool :=
  Function.update (Function.update ws (e 0) [(layerCommandRoute command).flag true])
    (e 1) [(layerCommandRoute command).flag false]

/-- The source and scratch words are preserved while the two routing flags are written. -/
private theorem transformsWordsAt_loadLayerCommandRoute {m : ℕ} (e : Fin 4 ↪ Fin m)
    (command : Option LayerControllerCommand) (input : List Bool) (pos : ℕ)
    (ws : Fin m → List Bool)
    (hHigh : ws (e 0) = []) (hLow : ws (e 1) = [])
    (hSource : ws (e 2) = encSilentOption encLayerControllerCommand command)
      (hScratch : ws (e 3) = []) :
    let n := (encSilentOption encLayerControllerCommand command).length
    TransformsWordsAt (loadLayerCommandRoute e) input pos pos ws
      (layerCommandRouteWords e command ws) [] (8 * n + 30) (4 * n + 40 + 2 * (m - 3)) := by
  intro n
  let high := layerChildResumeTapes e
  let low := layerChildRequestTapes e
  let mid := Function.update ws (e 0) [(layerCommandRoute command).flag true]
  have hHighSource : ws (high 1) = encSilentOption encLayerControllerCommand command := hSource
  have hLowSource : mid (low 1) = encSilentOption encLayerControllerCommand command :=
    (Function.update_of_ne (e.injective.ne (by decide : (2 : Fin 4) ≠ 0)) ..).trans hSource
  have hLowBlank : mid (low 0) = [] :=
    (Function.update_of_ne (e.injective.ne (by decide : (1 : Fin 4) ≠ 0)) ..).trans hLow
  have hLowScratch : mid (low 2) = [] :=
    (Function.update_of_ne (e.injective.ne (by decide : (3 : Fin 4) ≠ 0)) ..).trans hScratch
  have h₁ := (layerRouteFlagT true).transformsWordsAt_projectWorkWord true high input pos ws
    hHigh hScratch
  have h₂ := (layerRouteFlagT false).transformsWordsAt_projectWorkWord true low input pos mid
    hLowBlank hLowScratch
  rw [hHighSource] at h₁
  rw [hLowSource] at h₂
  dsimp only at h₁ h₂
  rw [layerRouteFlagT_run] at h₁ h₂
  apply (h₁.seq h₂).mono <;> dsimp only [n, List.length_singleton] <;> omega

private def selectLayerCommand {m : ℕ} (e : Fin 4 ↪ Fin m) (_ : Option Bool)
    (work : Fin m → Option Bool) (_ : Option Bool) : LayerCommandRoute :=
  match work (e 0), work (e 1) with
  | some false, some true => .advance
  | some true, some false => .child
  | some true, some true => .done
  | _, _ => .reject

private theorem selectLayerCommand_of_flags {m : ℕ} (e : Fin 4 ↪ Fin m)
    (command : Option LayerControllerCommand) (work : Fin m → Option Bool)
    (hHigh : work (e 0) = some ((layerCommandRoute command).flag true))
    (hLow : work (e 1) = some ((layerCommandRoute command).flag false))
    (input stack : Option Bool) :
    selectLayerCommand e input work stack = layerCommandRoute command := by
  rw [selectLayerCommand, hHigh, hLow]
  cases command with
  | none => rfl
  | some command => cases command <;> rfl

/-- Route a stored command through a deterministic preparation and one native selector.
The phase receives the original command and the prepared flags. -/
private noncomputable def dispatchLayerCommand {m : ℕ} {Phase : LayerCommandRoute → Type}
    (e : Fin 4 ↪ Fin m)
    (phase : (tag : LayerCommandRoute) → CountingAuxPDA m Bool Bool (Phase tag)) :=
  let localTM := loadLayerCommandRoute (Function.Embedding.refl (Fin 4))
  let prepare := ofMultiTapeCTM (StackSym := Bool)
    (MultiTapeCTM.ofDeterministic (localTM.extendTapes e))
  prepare.seq (dispatch phase (selectLayerCommand e))

private theorem dispatchLayerCommand_finite {m : ℕ} {Phase : LayerCommandRoute → Type}
    [∀ tag, Finite (Phase tag)] (e : Fin 4 ↪ Fin m)
    (phase : (tag : LayerCommandRoute) → CountingAuxPDA m Bool Bool (Phase tag)) :
    Finite (layerMachineState (dispatchLayerCommand e phase)) := by
  have : Finite LayerCommandRoute :=
    Finite.of_injective (fun tag => (tag.flag true, tag.flag false)) (by
      intro a b h
      cases a <;> cases b <;> cases h <;> rfl)
  dsimp only [dispatchLayerCommand, layerMachineState]
  infer_instance

section LiveLayerCommandDispatch

open MultiTapeTM

private abbrev layerCommandRouteEntry (command : Option LayerControllerCommand) :
    Fin 4 → List Bool :=
  ![[], [], encSilentOption encLayerControllerCommand command, []]

/-- The selected handler receives the flags together with the command word. External
work tapes, the input head, the output and the stack come from the live configuration. -/
private def layerCommandHandlerEntry {m : ℕ} {S : Type}
    (route : Fin 4 ↪ Fin m) (command : Option LayerControllerCommand)
    (cfg : AuxPDA.Cfg m Bool Bool S input) : AuxPDA.Cfg m Bool Bool Unit input :=
  let ws := layerCommandRouteWords (Function.Embedding.refl (Fin 4)) command
    (layerCommandRouteEntry command)
  ⟨embed route (wordsCfgAt input cfg.tapes.inputPos none ws cfg.tapes.output)
    cfg.tapes.workTapes cfg.tapes.workTapePos, cfg.stack⟩

private theorem layerCommandHandlerEntry_tapes {m : ℕ} {S : Type}
    (route : Fin 4 ↪ Fin m) (command : Option LayerControllerCommand)
    (cfg : AuxPDA.Cfg m Bool Bool S input) :
    let entry := layerCommandHandlerEntry route command cfg
    let tag := layerCommandRoute command
    let words : Fin 4 → List Bool :=
      ![[tag.flag true], [tag.flag false], encSilentOption encLayerControllerCommand command, []]
    (∀ j, entry.tapes.workTapes (route j) = tapeOfList (words j) ∧
      entry.tapes.workTapePos (route j) = 0) ∧
    ∀ i ∉ Set.range route, entry.tapes.workTapes i = cfg.tapes.workTapes i ∧
      entry.tapes.workTapePos i = cfg.tapes.workTapePos i := by
  intro entry tag words
  let ws := layerCommandRouteWords (Function.Embedding.refl (Fin 4)) command
    (layerCommandRouteEntry command)
  let localCfg := wordsCfgAt input cfg.tapes.inputPos (none : Option Unit) ws cfg.tapes.output
  refine ⟨?_, ?_⟩
  · intro j
    refine ⟨(embed_workTapes_embed route localCfg _ _ j).trans ?_,
      embed_workTapePos_embed route localCfg _ _ j⟩
    fin_cases j <;> rfl
  · intro i hi
    exact ⟨embed_workTapes_of_notMem_range route localCfg _ _ hi,
      embed_workTapePos_of_notMem_range route localCfg _ _ hi⟩

/-- Routing rewrites the prepared registers at their current origins. -/
private theorem layerCommandHandlerEntry_heads_eq {m : ℕ} {S : Type}
    (route : Fin 4 ↪ Fin m) (command : Option LayerControllerCommand)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (hOrigin : ∀ j, cfg.tapes.workTapePos (route j) = 0) :
    (layerCommandHandlerEntry route command cfg).tapes.workTapePos = cfg.tapes.workTapePos := by
  obtain ⟨selected, other⟩ := layerCommandHandlerEntry_tapes route command cfg
  funext i
  by_cases hi : i ∈ Set.range route
  · obtain ⟨j, rfl⟩ := hi
    exact (selected j).2.trans (hOrigin j).symm
  · exact (other i hi).2

private theorem layerCommandHandlerEntry_update {m : ℕ} {S : Type}
    (route : Fin 4 ↪ Fin m) (command : Option LayerControllerCommand)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (slot : Fin 4) (cells : ℤ → Option Bool) :
    let raw : AuxPDA.Cfg m Bool Bool Unit input :=
      ⟨{ cfg.tapes.withState (none : Option Unit) with
        workTapes := Function.update cfg.tapes.workTapes (route slot) cells }, cfg.stack⟩
    layerCommandHandlerEntry route command raw = layerCommandHandlerEntry route command cfg := by
  intro raw
  let ws := layerCommandRouteWords (Function.Embedding.refl (Fin 4)) command
    (layerCommandRouteEntry command)
  let localCfg := wordsCfgAt input cfg.tapes.inputPos (none : Option Unit) ws cfg.tapes.output
  refine AuxPDA.Cfg.ext (Cfg.ext rfl rfl (funext fun i => ?_) rfl rfl) rfl
  change (embed route localCfg raw.tapes.workTapes cfg.tapes.workTapePos).workTapes i =
    (embed route localCfg cfg.tapes.workTapes cfg.tapes.workTapePos).workTapes i
  by_cases hi : i ∈ Set.range route
  · obtain ⟨j, rfl⟩ := hi
    simp only [embed_workTapes_embed]
  · rw [embed_workTapes_of_notMem_range _ _ _ _ hi, embed_workTapes_of_notMem_range _ _ _ _ hi]
    exact Function.update_of_ne (fun he => hi ⟨slot, he.symm⟩) _ _

/-- Routing from a live configuration preserves the selected handler's complete traces
with just one common prefix. The handler bound applies to every branch. -/
private theorem dispatchLayerCommand_fromCfg {m : ℕ} {Phase : LayerCommandRoute → Type}
    {S : Type} (route : Fin 4 ↪ Fin m)
    (phase : (tag : LayerCommandRoute) → CountingAuxPDA m Bool Bool (Phase tag))
    (command : Option LayerControllerCommand) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (hWords : ∀ i, cfg.tapes.workTapes (route i) = tapeOfList (layerCommandRouteEntry command i))
    (hHeads : ∀ i, cfg.tapes.workTapePos (route i) = 0) (fuel : ℕ) :
    let tag := layerCommandRoute command
    let entry := Dispatch.start phase tag (layerCommandHandlerEntry route command cfg)
    let machine := dispatchLayerCommand route phase
    let start := Sequential.start machine cfg
    let overhead := 8 * (encSilentOption encLayerControllerCommand command).length + 30
    ((phase tag).HaltsWithin fuel entry → machine.HaltsWithin (overhead + (fuel + 1)) start) ∧
    (∀ radius span : ℕ, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
      radius + overhead ≤ span →
      (∀ trace out, (phase tag).runBranch entry trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (span : ℤ)) →
      ∀ trace out, machine.runBranch start trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (span : ℤ)) ∧
    ∃ before, ∀ trace (out : AuxPDA.Cfg m Bool Bool (Option (Σ tag, Phase tag)) input),
      out.Halted → (machine.runBranch start trace = some (Sequential.right out) ↔
        ∃ after reached, trace = before ++ after ∧
          (phase tag).runBranch entry after = some reached ∧
          Dispatch.embed tag reached = out) := by
  intro tag entry machine start overhead
  let idTapes := Function.Embedding.refl (Fin 4)
  let loader := loadLayerCommandRoute idTapes
  let tm := loader.extendTapes route
  let prepare := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic tm)
  let select := selectLayerCommand route
  let dispatch := CountingAuxPDA.dispatch phase select
  let ws := layerCommandRouteEntry command
  let beforeLocal := wordsCfgAt input cfg.tapes.inputPos (some loader.q₀) ws cfg.tapes.output
  let afterLocal := wordsCfgAt input cfg.tapes.inputPos (none : Option (layerMachineState prepare))
    (layerCommandRouteWords idTapes command ws) cfg.tapes.output
  let raw := Sequential.start prepare cfg
  let middle : AuxPDA.Cfg m Bool Bool (layerMachineState prepare) input :=
    ⟨embed route afterLocal cfg.tapes.workTapes cfg.tapes.workTapePos, cfg.stack⟩
  have hStart : Sequential.left dispatch raw = start := by
    exact (Sequential.start_seq prepare dispatch cfg).symm
  have hWork (i : Fin 4) : cfg.tapes.workTapes (route i) = beforeLocal.workTapes i := hWords i
  have hPos (i : Fin 4) : cfg.tapes.workTapePos (route i) = beforeLocal.workTapePos i := hHeads i
  have hEntry : embed route beforeLocal cfg.tapes.workTapes cfg.tapes.workTapePos = raw.tapes := by
    rw [embed_eq_of_forall_embed route _ hWork hPos]
    rfl
  have h := transformsWordsAt_loadLayerCommandRoute idTapes command input cfg.tapes.inputPos.val
    ws rfl rfl rfl rfl
  have hrun := (runsBetween_of_wordsAt cfg.tapes.output h).1
  have hfinish : tm.runFrom raw.tapes overhead = middle.tapes := by
    rw [← hEntry, runFrom_extendTapes_embed,
      show loader.runFrom beforeLocal overhead = afterLocal from hrun]
  obtain ⟨ht, before, hrunBefore, _⟩ :=
    deterministicAux_runFrom tm raw middle.tapes hfinish rfl
  have hdet := ofDeterministic_actions_length_le_one (Stack := Bool) tm (input := input)
  have hsel : Dispatch.selected select middle = tag := by
    refine selectLayerCommand_of_flags route command middle.tapes.workTapeSymbols ?_ ?_
      middle.tapes.inputSymbol middle.topSym
    · change (embed route afterLocal _ _).workTapeSymbols (route 0) = _
      rw [embed_workTapeSymbols_embed]
      change tapeOfList (layerCommandRouteWords idTapes command ws 0) 0 = _
      simp [layerCommandRouteWords, idTapes, tapeOfList_zero]
    · change (embed route afterLocal _ _).workTapeSymbols (route 1) = _
      rw [embed_workTapeSymbols_embed]
      change tapeOfList (layerCommandRouteWords idTapes command ws 1) 0 = _
      simp [layerCommandRouteWords, idTapes, tapeOfList_zero]
  have hCase (index : ℕ) (rest : List ℕ)
      (out : AuxPDA.Cfg m Bool Bool (Option (Σ tag, Phase tag)) input) :
      dispatch.runBranch (Dispatch.entry Phase middle) (index :: rest) = some out ↔
        index = 0 ∧ ∃ reached, (phase tag).runBranch entry rest = some reached ∧
          Dispatch.embed tag reached = out := by
    have h := Dispatch.runBranch_entry_eq_some_iff phase select middle index rest out
    rw [hsel] at h
    exact h
  refine ⟨?_, ?_, before ++ [0], ?_⟩
  · intro hphase
    rw [← hStart]
    change (prepare.seq dispatch).HaltsWithin _ _
    apply Sequential.haltsWithin_left_of_deterministic_first prepare dispatch hdet ht
      hrunBefore rfl
    change dispatch.HaltsWithin (fuel + 1) (Sequential.start dispatch middle)
    apply Dispatch.haltsWithin_entry
    rwa [hsel]
  · intro radius span hRadius hSpan hPhase trace out hr
    rw [← hStart] at hr
    have hLen := ht.length_le hrunBefore
    have hNext (rest out) (hFinal :
        dispatch.runBranch (Sequential.start dispatch middle) rest = some out) :
        ∀ i, |out.tapes.workTapePos i| ≤ (span : ℤ) := by
      cases rest with
      | nil =>
        obtain rfl := Option.some.inj hFinal
        exact fun i => (abs_workTapePos_le_of_length_le hrunBefore hRadius hLen i).trans
          (Int.ofNat_le.mpr hSpan)
      | cons index rest =>
        change dispatch.runBranch (Dispatch.entry Phase middle) (index :: rest) = _ at hFinal
        obtain ⟨_, reached, hReached, rfl⟩ := (hCase index rest out).mp hFinal
        exact hPhase rest reached hReached
    have hBound := Sequential.abs_workTapePos_le_of_deterministic_first prepare dispatch
      (n := overhead) (q := span) hdet hrunBefore rfl hLen hRadius hNext hr
    simpa only [max_eq_right hSpan] using hBound
  · intro trace out ho
    change ((prepare.seq dispatch).runBranch start trace = _ ↔ _)
    rw [← hStart, Sequential.runBranch_eq_some_iff_after_deterministic_first prepare dispatch
      hdet hrunBefore rfl out ho]
    simp only [List.append_assoc before [0], List.singleton_append]
    constructor
    · rintro ⟨rest, htrace, hr⟩
      cases rest with
      | nil =>
        obtain rfl : Dispatch.entry Phase middle = out := Option.some.inj hr
        change some none = none at ho
        contradiction
      | cons index after =>
        change dispatch.runBranch (Dispatch.entry Phase middle) (index :: after) = _ at hr
        obtain ⟨rfl, reached, hReached, rfl⟩ := (hCase index after out).mp hr
        exact ⟨after, reached, htrace, hReached, rfl⟩
    · rintro ⟨after, reached, htrace, hReached, rfl⟩
      exact ⟨0 :: after, htrace, (hCase 0 after _).mpr ⟨rfl, reached, hReached, rfl⟩⟩

end LiveLayerCommandDispatch

private abbrev LayerCommandValue := NextLayerState ℕ ⊕ Option LayerScanTally

private def layerCommandOfValue : LayerCommandValue → LayerControllerCommand :=
  Sum.elim LayerControllerCommand.advance LayerControllerCommand.done

/-- A completion tag followed by the optional tally. Blank denotes an unfinished or
rejected scan, and a lone true tag records completion with a tied minimum. -/
private abbrev encLayerControllerTally := encSilentOption (encSilentOption encNativeLayerTally)

private def layerCommandValueWord : LayerCommandValue → List Bool :=
  Sum.elim (fun state => encSilentOption encNextLayerState (some state))
    (fun tally => encLayerControllerTally (some tally))

/-- Write the next state or the completed tally, keeping a success tag in both cases. -/
private def layerCommandValueT (advance : Bool) : Transducer Bool (Fin 3 ⊕ Bool) where
  q₀ := .inl 0
  step
    | .inl i, bit =>
      match readLayerCommandTag i bit with
      | .inl next => (.inl next, [])
      | .inr route =>
        match route, advance with
        | .advance, true => (.inr true, [true])
        | .done, false => (.inr true, [true])
        | _, _ => (.inr false, [])
    | .inr copy, bit => (.inr copy, if copy then [bit] else [])
  final _ := []
  length_step_le q b := by
    cases q with
    | inl i => fin_cases i <;> cases b <;> cases advance <;> decide
    | inr copy => cases copy <;> cases b <;> decide +revert
  length_final_le _ := by decide

private theorem layerCommandValueT_run (value : LayerCommandValue) :
    (layerCommandValueT value.isLeft).run (layerCommandValueT value.isLeft).q₀
      (encSilentOption encLayerControllerCommand (some (layerCommandOfValue value))) =
        layerCommandValueWord value := by
  cases value with
  | inl state =>
    have hword : encSilentOption encLayerControllerCommand
      (some (layerCommandOfValue (.inl state))) =
        true :: false :: encNextLayerState state := rfl
    rw [hword]
    change true :: (layerCommandValueT true).run (.inr true) (encNextLayerState state) =
      true :: encNextLayerState state
    rw [MultiTapeTM.Transducer.run_eq_self _ _ (fun _ => rfl) rfl]
  | inr tally =>
    have hword : encSilentOption encLayerControllerCommand
      (some (layerCommandOfValue (.inr tally))) =
        true :: true :: true :: encSilentOption encNativeLayerTally tally := rfl
    rw [hword]
    change true ::
      (layerCommandValueT false).run (.inr true) (encSilentOption encNativeLayerTally tally) =
        true :: encSilentOption encNativeLayerTally tally
    rw [MultiTapeTM.Transducer.run_eq_self _ _ (fun _ => rfl) rfl]

private noncomputable def projectLayerCommandValue {m : ℕ}
    (advance : Bool) (e : Fin 3 ↪ Fin m) :=
  (layerCommandValueT advance).projectWorkWord true e

/-- Copy the next state or the completed tally to the destination tape. The input,
source, scratch and other tapes are preserved. -/
private theorem transformsWordsAt_projectLayerCommandValue {m : ℕ} (e : Fin 3 ↪ Fin m)
    (value : LayerCommandValue) (input : List Bool) (pos : ℕ) (ws : Fin m → List Bool)
    (hsource : ws (e 1) = encSilentOption encLayerControllerCommand
      (some (layerCommandOfValue value)))
    (hdest : ws (e 0) = []) (hscratch : ws (e 2) = []) :
    let word := encSilentOption encLayerControllerCommand (some (layerCommandOfValue value))
    let answer := layerCommandValueWord value
    TransformsWordsAt (projectLayerCommandValue value.isLeft e) input pos pos ws
      (Function.update ws (e 0) answer) []
      (4 * word.length + answer.length + 14)
      (2 * word.length + 2 * answer.length + 18 + (m - 3)) := by
  simpa only [projectLayerCommandValue, hsource, layerCommandValueT_run] using
    (layerCommandValueT value.isLeft).transformsWordsAt_projectWorkWord true e input pos ws
      hdest hscratch

/-- Run the buffered projection on three selected live tapes. -/
private noncomputable def projectLiveLayerCommandValue {m : ℕ}
    (advance : Bool) (e : Fin 3 ↪ Fin m) :=
  (projectLayerCommandValue advance (Function.Embedding.refl (Fin 3))).extendTapes e

private def layerCommandValueData {m : ℕ} (e : Fin 3 ↪ Fin m) (cfg : Cfg m Bool Unit input)
    (value : LayerCommandValue) : Cfg m Bool Unit input :=
  { cfg with
    state := none
    workTapes := Function.update cfg.workTapes (e 0) (tapeOfList (layerCommandValueWord value)) }

private def layerCommandProjectionClock (value : LayerCommandValue) : ℕ :=
  4 * (encSilentOption encLayerControllerCommand (some (layerCommandOfValue value))).length +
    (layerCommandValueWord value).length + 14

/-- Project the advance state or completed tally on the actual caller tapes. -/
private theorem runsBetween_projectLiveLayerCommandValue {m : ℕ} (e : Fin 3 ↪ Fin m)
    (cfg : Cfg m Bool Unit input) (value : LayerCommandValue)
    (hWords : ∀ i, cfg.workTapes (e i) = tapeOfList
      (![[], encSilentOption encLayerControllerCommand (some (layerCommandOfValue value)), []] i))
    (hOrigins : ∀ i, cfg.workTapePos (e i) = 0) :
    let clock := layerCommandProjectionClock value
    RunsBetween (projectLiveLayerCommandValue value.isLeft e) cfg
      (layerCommandValueData e cfg value) clock (m * (clock + 1)) := by
  intro clock
  let localTapes := Function.Embedding.refl (Fin 3)
  let word := encSilentOption encLayerControllerCommand (some (layerCommandOfValue value))
  let ws : Fin 3 → List Bool := ![[], word, []]
  let updated := Function.update ws 0 (layerCommandValueWord value)
  let a := wordsCfgAt input cfg.inputPos (none : Option Unit) ws cfg.output
  let b := wordsCfgAt input cfg.inputPos (none : Option Unit) updated cfg.output
  have hv : viewCfg e cfg = a.withState cfg.state :=
    Cfg.ext rfl rfl (funext hWords) (funext hOrigins) rfl
  have hlocal : RunsBetween (projectLayerCommandValue value.isLeft localTapes)
      (viewCfg e cfg) b clock
      (2 * word.length + 2 * (layerCommandValueWord value).length + 18 + (3 - 3)) := by
    rw [hv]
    exact runsBetween_of_wordsAt cfg.output
      (transformsWordsAt_projectLayerCommandValue localTapes value input cfg.inputPos.val ws
        rfl rfl rfl)
  have h := hlocal.extendTapes e
  have hFinish : embed e b cfg.workTapes cfg.workTapePos = layerCommandValueData e cfg value := by
    refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl
    · by_cases hi : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi
        rw [embed_workTapes_embed]
        change tapeOfList (updated j) =
          Function.update cfg.workTapes (e 0) (tapeOfList (layerCommandValueWord value)) (e j)
        by_cases hj : j = 0
        · subst j
          simp only [updated, Function.update_self]
        · rw [Function.update_of_ne (e.injective.ne hj), hWords j]
          rw [show updated j = ws j from Function.update_of_ne hj _ _]
      · rw [embed_workTapes_of_notMem_range _ _ _ _ hi]
        exact (Function.update_of_ne (fun he => hi ⟨0, he.symm⟩) _ _).symm
    · by_cases hi : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi
        rw [embed_workTapePos_embed]
        exact (hOrigins j).symm
      · exact embed_workTapePos_of_notMem_range _ _ _ _ hi
  rw [hFinish] at h
  exact RunsBetween.of_runFrom h.1

end LayerControllerCommand

/-- Writable words of the layer call. One mark word initializes both replay frames. -/
private inductive LayerSweepEntryWord where
  | mark | replayWeight | cursor | guard | expectedTally

open MultiTapeTM in
private def LayerSweepRequest.entryWord (r : LayerSweepRequest) : LayerSweepEntryWord → List Bool
  | .mark => List.replicate r.limit.size true
  | .replayWeight => encReplayWeightState ⟨r.seed, 0⟩
  | .cursor => encLayerScanRegisters (initialLayerScanRegisters r.limit r.level r.target)
  | .guard => encBool (decide (0 < r.limit))
  | .expectedTally => encProd encNat encNat (r.expectedCount, r.expectedTotal)

open MultiTapeTM in
private theorem LayerSweepRequest.length_le (r : LayerSweepRequest) :
    (encLayerSweepRequest r).length ≤
      (encLayerScanRegisters (initialLayerScanRegisters r.limit r.level r.target)).length +
        (encReplayWeightState ⟨r.seed, 0⟩).length +
        (encProd encNat encNat (r.expectedCount, r.expectedTotal)).length := by
  change (encProd encNat (encProd encNat (encProd encNat (encProd encBits
      (encProd encNat encNat))))
      (r.limit, r.level, r.target, r.seed, r.expectedCount, r.expectedTotal)).length ≤
    (encProd encNat (encProd encNat (encProd encNat (encProd encNat
      (encProd encNat (encProd encNat (encSilentOption encNat))))))
      (r.limit, 0, r.level, r.target, 0, 0, none)).length +
    (encProd encBits encNat (r.seed, 0)).length +
    (encProd encNat encNat (r.expectedCount, r.expectedTotal)).length
  simp only [length_encProd]
  omega

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem layerSweepEntryWord_inSpace (word : LayerSweepEntryWord) :
    ComputableInSpace (fun r => r.entryWord word) encLayerSweepRequest encBits
      (fun r => (encLayerSweepRequest r).length) := by
  have hr := budget_id (enc := encLayerSweepRequest) (.refl _)
  have hn := encLayerSweepRequest_limit_budget hr
  cases word
  · exact budget_bitsReplicate true (budget_comp_linear natSizeUnary hn)
  · exact (encReplayWeightState_mk_budget (encLayerSweepRequest_seed_budget hr)
      (budget_const 0)).of_enc_eq fun _ => rfl
  · exact (encLayerScanRegisters_mk_budget hn (budget_const 0)
      (encLayerSweepRequest_level_budget hr) (encLayerSweepRequest_target_budget hr)
      (budget_const (⟨0, 0, none⟩ : LayerScanTally))).of_enc_eq fun _ => rfl
  · exact (budget_natLt (budget_const 0) hn).of_enc_eq fun _ => rfl
  · exact (budget_prod (encLayerSweepRequest_expectedCount_budget hr)
      (encLayerSweepRequest_expectedTotal_budget hr)).of_enc_eq fun _ => rfl

open MultiTapeTM in
/-- Each of the words for the layer call is available by a deterministic buffered query.
All words come from the same retained request. -/
private theorem exists_layerSweepEntryQuery {A : Type} (encA : A ↪ List Bool)
    (word : LayerSweepEntryWord) (factor : ℕ) :
    ∃ (d : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (d + 1) Bool Q) (B D W outputFactor : ℕ),
      ∀ (r : LayerSweepRequest) a,
        (encLayerSweepRequest r).length ≤ factor * ((encA a).length.log2 + 1) →
        ReplayBufferedQuery tm (encA a) (encLayerSweepRequest r) (r.entryWord word)
          (B * ((encA a).length + 1) ^ D) (W * ((encA a).length.log2 + 1)) ∧
        (r.entryWord word).length ≤ outputFactor * ((encA a).length.log2 + 1) := by
  have hf := layerSweepEntryWord_inSpace word
  obtain ⟨C, hC⟩ := hf.length_le
  obtain ⟨d, Q, hQ, tm, B, D, W, hrun⟩ := exists_replayRegisterQuery encA factor hf
  refine ⟨d, Q, hQ, tm, B, D, W, C * (factor + 1), fun r a hr => ⟨hrun r a hr, ?_⟩⟩
  let L := (encA a).length.log2 + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hOut : (r.entryWord word).length ≤ C * ((encLayerSweepRequest r).length + 1) := by
    simpa only [encBits_apply] using hC r
  refine hOut.trans ?_
  rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  exact Nat.mul_le_mul_left C (Nat.add_le_add hr hL)

open MultiTapeTM in
/-- A certified indexed gate and the buffered guard query give an iteration of the actual
layer scan, with a uniform clock and a bound on every prefix. -/
private theorem exists_nativeLayerIteration
    {core capacity km : ℕ} {GateStep Qm : Type}
    {D : LayeredSemiUnboundedCircuit (Fin N)} {level : ℕ}
    (layout : ReplayVisitLayout core)
    (gate : CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool GateStep)
    (moreTM : MultiTapeTM (km + 1) Bool Qm) (hm : km ≤ capacity)
    (w : Fin N → ℕ) (target : LayerGate D level) (seed : List Bool) (bound : ℕ)
    (hweight : ∀ (g : LayerGate D level) (p : ProofTree D g.val), p.weight w ≤ bound)
    (gateClock gateRadius moreClock moreSpace moreLimit moreRadius : ℕ) :
    let m := core + 2 + 4 + capacity
    let status := layerReplayTapes core capacity layout.gate.status
    let guardTape := layerRegisterStoreLayout (core + 2) capacity
      (layerScanFlag (core := core)).castSucc 0
    let guard := nativeLayerScanGuard status guardTape
    let body := nativeLayerScanBody gate layout.gate.status moreTM hm
    let ready (cfg : AuxPDA.Cfg m Bool Bool (layerMachineState body) input)
        (gates : List (LayerSlot D level)) (tally : LayerScanTally) :=
      ∃ r, NativeLayerIndexedReady layout cfg target seed bound r ∧
        (indexedLayerSlots D level).drop r.cursor = gates ∧ r.tally = tally
    (∀ (cfg : AuxPDA.Cfg m Bool Bool (layerMachineState body) input) r,
      NativeLayerIndexedReady layout cfg target seed bound r → ∀ hcursor : r.cursor < N,
      NativeLayerGateAt layout gate (Sequential.start gate cfg) r w
        (layerSlotOfGate D level ⟨r.cursor, hcursor⟩) seed
        (if (r.prepare D).isSome then [true] else []) bound gateClock gateRadius) →
    (∀ (r : LayerScanRegisters) (flag : List Bool), r.limit = N → r.layer = level →
      r.target = target.val.val → r.Bounded bound → flag.length ≤ 1 →
      ReplayBufferedQuery moreTM input (encLayerScanRegisters r)
          (encBool (decide (r.cursor < r.limit))) moreClock moreSpace ∧
        layerGuardClock r flag moreClock ≤ moreLimit ∧
        layerGuardRadius r flag (m - (km + 1 + 1)) moreSpace gateRadius ≤ moreRadius) →
    ∃ step : LayerIteration (input := input) (D := D) (level := level) body guard status w target,
      step.ready = ready ∧
      ∀ cfg g rest tally, step.ready cfg (g :: rest) tally →
        body.HaltsWithin (gateClock + (max moreLimit 1 + 1)) (Loop.enter body cfg) ∧
        ∀ trace out, body.runBranch (Loop.enter body cfg) trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (max (gateRadius + 1) moreRadius : ℕ) := by
  intro m status guardTape guard body ready hgate hmore
  let CfgBody := AuxPDA.Cfg m Bool Bool (layerMachineState body) input
  have hcursor {r : LayerScanRegisters} {g : LayerSlot D level} {rest : List (LayerSlot D level)}
      (hg : (indexedLayerSlots D level).drop r.cursor = g :: rest) : r.cursor < N := by
    by_contra h
    have hn : (indexedLayerSlots D level).length ≤ r.cursor := by
      simpa [indexedLayerSlots] using Nat.le_of_not_gt h
    rw [List.drop_eq_nil_of_le hn] at hg
    contradiction
  have hslots {cfg : CfgBody} {r : LayerScanRegisters}
      (hr : NativeLayerIndexedReady layout cfg target seed bound r)
      (hlt : r.cursor < N) {g : LayerSlot D level} {rest : List (LayerSlot D level)}
      (hg : (indexedLayerSlots D level).drop r.cursor = g :: rest) :
      g = layerSlotOfGate D level ⟨r.cursor, hlt⟩ ∧
        (indexedLayerSlots D level).drop r.skip.cursor = rest := by
    have he := (indexedLayerSlots_at_cursor D r hlt).1
    rw [hr.layer] at he
    obtain ⟨hg', ht⟩ := List.cons.inj (hg.symm.trans he)
    exact ⟨hg', ht.symm⟩
  let checkedBody (cfg : CfgBody) (r : LayerScanRegisters)
      (hr : NativeLayerIndexedReady layout cfg target seed bound r) (hlt : r.cursor < N) :=
    let checked := hgate cfg r hr hlt
    nativeLayerScanBody_runBranch (N := N) layout gate moreTM hm cfg seed
      (if (r.prepare D).isSome then [true] else []) gateClock gateRadius
      moreClock moreSpace moreLimit moreRadius checked.halts checked.space
      (fun trace mid hrun hh hs => by
        obtain ⟨choice, hd, _⟩ := checked.sound trace mid hrun hh hs
        exact ⟨_, hd⟩)
      (by
        rintro registers trace ⟨mid, hrun, hh, hd⟩
        obtain ⟨choice, hn, _⟩ := checked.sound trace mid hrun hh hd.success
        obtain rfl := hd.register_eq hn
        obtain ⟨hlimit, hlayer, htarget, _⟩ :=
          r.nextFor_indices w (layerSlotOfGate D level ⟨r.cursor, hlt⟩) choice
        exact hmore _ _ (hlimit.trans hr.limit) (hlayer.trans hr.layer)
          (htarget.trans hr.target_eq) (hr.bounded.nextFor (hr.limit ▸ hlt) w hweight _ choice)
          (by split <;> decide))
  have hnext {cfg out : CfgBody} {r : LayerScanRegisters}
      (hr : NativeLayerIndexedReady layout cfg target seed bound r)
      (hlt : r.cursor < N) {g : LayerSlot D level} {rest : List (LayerSlot D level)}
      (hg : (indexedLayerSlots D level).drop r.cursor = g :: rest)
      (choice : Option g.Tree)
      (htapes : NativeLayerScanReady (N := N) layout out (r.nextFor w g choice) seed)
      (hweightOut : ∃ weight ≤ bound, nativeLayerHasWeight layout out seed weight) :
      ready out rest (recordLayerTree w target r.tally g choice) := by
    obtain ⟨hlimit, hlayer, htarget, hcur⟩ := r.nextFor_indices w g choice
    have hs := hslots hr hlt hg
    exact ⟨_, ⟨htapes, hlimit.trans hr.limit, hlayer.trans hr.layer,
      htarget.trans hr.target_eq, hr.bounded.nextFor (hr.limit ▸ hlt) w hweight g choice,
      hweightOut⟩, hcur ▸ hs.2,
      r.nextFor_tally w target g choice hlt hr.layer hr.target_eq hs.1.symm⟩
  have hsame {out : CfgBody} {r s : LayerScanRegisters}
      (hr : NativeLayerIndexedReady layout out target seed bound r)
      (hl : s.limit = N) (hlayer : s.layer = level) (ht : s.target = target.val.val)
      (hb : s.Bounded bound)
      (hslots : (indexedLayerSlots D level).drop r.cursor =
        (indexedLayerSlots D level).drop s.cursor) (htally : r.tally = s.tally) : r = s := by
    have hlen := congrArg List.length hslots
    simp only [List.length_drop, indexedLayerSlots, List.length_map, List.length_finRange] at hlen
    have hc₁ : r.cursor ≤ N := hr.limit ▸ hr.bounded.cursor_le
    have hc₂ : s.cursor ≤ N := hl ▸ hb.cursor_le
    have hc : r.cursor = s.cursor := by omega
    have hl' := hr.limit.trans hl.symm
    have hd' := hr.layer.trans hlayer.symm
    have ht' := hr.target_eq.trans ht.symm
    cases r
    cases s
    simp_all
  refine ⟨⟨ready, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_⟩
  · rintro cfg gates tally ⟨r, hr, _, _⟩
    exact hr.tapes.success
  · rintro cfg gates tally ⟨r, hr, hg, _⟩
    have ht := hr.tapes.guard_test D hr.limit
    rw [hr.layer, hg] at ht
    exact ht
  · rintro cfg g rest tally ⟨r, hr, hg, rfl⟩ trace out hrun hh
    have hlt : r.cursor < N := hcursor hg
    obtain ⟨rfl, _⟩ := hslots hr hlt hg
    obtain ⟨_, _, hs, _, _⟩ := checkedBody cfg r hr hlt
    rcases hs trace out hrun hh with bad | ⟨before, mid, registers, hb, hm', hp, hd, he⟩
    · exact Or.inl bad
    · obtain ⟨choice, hnextData, weight, hw, hword⟩ :=
        (hgate cfg r hr hlt).sound before mid hb hm' hp.success
      obtain rfl := hp.register_eq hnextData
      exact Or.inr ⟨choice, hnext hr hlt hg choice hd ⟨weight, hw, he.trans hword⟩⟩
  · rintro cfg g rest tally ⟨r, hr, hg, rfl⟩ choice
    have hlt : r.cursor < N := hcursor hg
    obtain ⟨rfl, _⟩ := hslots hr hlt hg
    obtain ⟨_, _, hs, hc, _⟩ := checkedBody cfg r hr hlt
    obtain ⟨before, mid, hb, hm', hd⟩ := (hgate cfg r hr hlt).complete choice
    obtain ⟨trace, out, ht, hh, hready⟩ := hc _ before ⟨mid, hb, hm', hd⟩
    rcases hs trace out ht hh with bad | ⟨initial, stopped, registers, hs', hh', hp, hn, he⟩
    · exact (bad.1 hready.success).elim
    · obtain ⟨other, hother, weight, hw, hword⟩ :=
        (hgate cfg r hr hlt).sound initial stopped hs' hh' hp.success
      exact ⟨trace, out, ht, hh, hnext hr hlt hg choice hready
        ⟨weight, hw, he.trans hword⟩⟩
  · rintro cfg g rest tally ⟨r, hr, hg, rfl⟩ choice hmin indices other out out'
      hrun hh ⟨s, hs, hsr, hst⟩ hrun' hh' ⟨t, ht, htr, htt⟩
    have hlt : r.cursor < N := hcursor hg
    obtain ⟨rfl, hrest⟩ := hslots hr hlt hg
    let next := r.nextFor w _ choice
    obtain ⟨hl, hla, hta, hcu⟩ := r.nextFor_indices w _ choice
    have hbound := hr.bounded.nextFor (hr.limit ▸ hlt) w hweight _ choice
    have hdrop : (indexedLayerSlots D level).drop next.cursor = rest := hcu ▸ hrest
    have htally := r.nextFor_tally w target _ choice hlt hr.layer hr.target_eq rfl
    have hes := hsame hs (hl.trans hr.limit) (hla.trans hr.layer) (hta.trans hr.target_eq)
      hbound (hsr.trans hdrop.symm) (hst.trans htally.symm)
    have het := hsame ht (hl.trans hr.limit) (hla.trans hr.layer) (hta.trans hr.target_eq)
      hbound (htr.trans hdrop.symm) (htt.trans htally.symm)
    obtain ⟨_, _, _, _, hu⟩ := checkedBody cfg r hr hlt
    obtain ⟨trace, _, hunique⟩ := hu next ((hgate cfg r hr hlt).unique choice hmin)
    have hs' : NativeLayerScanReady (N := N) layout out next seed := by
      change s = next at hes
      rw [← hes]
      exact hs.tapes
    have ht' : NativeLayerScanReady (N := N) layout out' next seed := by
      change t = next at het
      rw [← het]
      exact ht.tapes
    exact (hunique other ⟨out', hrun', hh', ht'⟩).trans
      (hunique indices ⟨out, hrun, hh, hs'⟩).symm
  · rintro cfg g rest tally ⟨r, hr, hg, _⟩
    obtain ⟨hclock, hspace, _, _, _⟩ := checkedBody cfg r hr (hcursor hg)
    exact ⟨hclock, hspace⟩

variable {body : CountingAuxPDA q Bool Bool State}
  {guard : Option Bool → (Fin q → Option Bool) → Option Bool → Bool}
  {status : Fin q} {w : Fin N → ℕ} {target : {g : Fin N // D.layer g = level}}

private inductive NativeLayerTrace
    (step : LayerIteration (input := input) (D := D) (level := level) body guard status w target)
    (t : LayerTranscript D level) : AuxPDA.Cfg q Bool Bool State input →
      List (LayerSlot D level) → LayerScanTally → List ℕ →
        AuxPDA.Cfg q Bool Bool State input → LayerScanTally → Prop
  | done {cfg tally} (hr : step.ready cfg [] tally) :
      NativeLayerTrace step t cfg [] tally [0] cfg tally
  | visit {cfg middle final g rest tally result before after}
      (ready : step.ready cfg (g :: rest) tally)
      (hr : body.runBranch (Loop.enter body cfg) before = some middle) (hh : middle.Halted)
      (tail : NativeLayerTrace step t middle rest
        (recordLayerTree w target tally g (LayerSlot.selection t g)) after final result) :
      NativeLayerTrace step t cfg (g :: rest) tally (0 :: (before ++ after)) final result

private theorem NativeLayerTrace.entry_ready
    {step : LayerIteration (input := input) (D := D) (level := level) body guard status w target}
    {t : LayerTranscript D level}
    {cfg final : AuxPDA.Cfg q Bool Bool State input} {gates : List (LayerSlot D level)}
    {tally result : LayerScanTally} {indices : List ℕ}
    (h : NativeLayerTrace step t cfg gates tally indices final result) :
    step.ready cfg gates tally := by
  cases h with
  | done hr => exact hr
  | visit hr _ _ _ => exact hr

private theorem NativeLayerTrace.exit_ready
    {step : LayerIteration (input := input) (D := D) (level := level) body guard status w target}
    {t : LayerTranscript D level}
    {cfg final : AuxPDA.Cfg q Bool Bool State input} {gates : List (LayerSlot D level)}
    {tally result : LayerScanTally} {indices : List ℕ}
    (h : NativeLayerTrace step t cfg gates tally indices final result) :
    step.ready final [] result := by
  induction h with
  | done hr => exact hr
  | visit _ _ _ _ ih => exact ih

private theorem NativeLayerTrace.congr
    {step : LayerIteration (input := input) (D := D) (level := level) body guard status w target}
    {t u : LayerTranscript D level}
    {cfg final : AuxPDA.Cfg q Bool Bool State input} {gates : List (LayerSlot D level)}
    {tally result : LayerScanTally} {indices : List ℕ}
    (h : NativeLayerTrace step t cfg gates tally indices final result)
    (he : ∀ g ∈ gates.filterMap id, t g = u g) :
    NativeLayerTrace step u cfg gates tally indices final result := by
  induction h with
  | done hr => exact .done hr
  | @visit cfg mid out g rest tally result before after hs hr hh tail ih =>
    have hsel : LayerSlot.selection t g = LayerSlot.selection u g := by
      cases g with
      | none => rfl
      | some g => exact he g (List.mem_cons_self (l := rest.filterMap id))
    refine .visit hs hr hh ?_
    rw [← hsel]
    apply ih
    intro a ha
    apply he a
    cases g with
    | none => exact ha
    | some g => exact List.mem_cons_of_mem _ ha

private theorem NativeLayerTrace.runBranch
    {step : LayerIteration (input := input) (D := D) (level := level) body guard status w target}
    {t : LayerTranscript D level}
    {cfg final : AuxPDA.Cfg q Bool Bool State input} {gates : List (LayerSlot D level)}
    {tally result : LayerScanTally} {indices : List ℕ}
    (h : NativeLayerTrace step t cfg gates tally indices final result) :
    (body.repeatWhile guard).runBranch (Loop.check cfg) indices = some (Loop.finish final) := by
  induction h with
  | done hr =>
    exact Loop.runBranch_done body guard _ (step.test _ [] _ hr)
  | visit hs hr hh tail ih =>
    exact (Loop.runBranch_iteration body guard (step.test _ (_ :: _) _ hs) hr hh _).trans ih

private theorem NativeLayerTrace.scan
    {step : LayerIteration (input := input) (D := D) (level := level) body guard status w target}
    {t : LayerTranscript D level}
    {cfg final : AuxPDA.Cfg q Bool Bool State input} {gates : List (LayerSlot D level)}
    {tally result : LayerScanTally} {indices : List ℕ}
    (h : NativeLayerTrace step t cfg gates tally indices final result) :
    t.scan w target (gates.filterMap id) tally = some result := by
  induction h with
  | done => rfl
  | @visit cfg mid out slot rest tally result before after hs hr hh tail ih =>
    cases slot with
    | none => exact ih
    | some g =>
      change t.scan w target (g :: rest.filterMap id) tally = _
      cases hchoice : t g <;>
        simpa only [LayerTranscript.scan, scanWeights, hchoice, Option.map_none,
          Option.map_some, LayerSlot.selection, recordLayerTree, Option.elim] using ih

private theorem NativeLayerTrace.realizes
    {step : LayerIteration (input := input) (D := D) (level := level) body guard status w target}
    (t : LayerTranscript D level)
    (cfg : AuxPDA.Cfg q Bool Bool State input) (gates : List (LayerSlot D level))
    (tally : LayerScanTally) (h : step.ready cfg gates tally) :
    ∃ indices final result, NativeLayerTrace step t cfg gates tally indices final result := by
  induction gates generalizing cfg tally with
  | nil => exact ⟨[0], cfg, tally, .done h⟩
  | cons g rest ih =>
    obtain ⟨before, mid, hr, hh, hm⟩ :=
      step.complete cfg g rest tally h (LayerSlot.selection t g)
    obtain ⟨after, final, result, ht⟩ := ih mid _ hm
    exact ⟨0 :: (before ++ after), final, result, .visit h hr hh ht⟩

private theorem NativeLayerTrace.of_success
    {step : LayerIteration (input := input) (D := D) (level := level) body guard status w target}
    (cfg : AuxPDA.Cfg q Bool Bool State input) (gates : List (LayerSlot D level))
    (tally : LayerScanTally) (hready : step.ready cfg gates tally)
    (hn : (gates.filterMap id).Nodup)
    {indices : List ℕ} {out : AuxPDA.Cfg q Bool Bool (Option State) input}
    (hr : (body.repeatWhile guard).runBranch (Loop.check cfg) indices = some out)
    (hh : out.Halted) (hf : out.tapes.workTapeSymbols status = some true) :
    ∃ t final result, NativeLayerTrace step t cfg gates tally indices final result ∧
      Loop.finish final = out := by
  induction gates generalizing cfg tally indices with
  | nil =>
    obtain ⟨rfl, he⟩ :=
      (Loop.runBranch_eq_some_iff_of_test_false body guard cfg out hh indices
        (step.test cfg [] tally hready)).mp hr
    exact ⟨fun _ => none, cfg, tally, .done hready, he.symm⟩
  | cons g rest ih =>
    obtain ⟨before, ⟨middle, after, rfl, hb, hm, ha⟩, _⟩ :=
      (Loop.runBranch_eq_some_iff_of_test_true body guard cfg out hh indices
        (step.test cfg (g :: rest) tally hready)).mp hr
    rcases step.sound cfg g rest tally hready before middle hb hm with he | ⟨choice, hs⟩
    · have he' := (Loop.runBranch_eq_some_iff_of_test_false body guard middle out hh after
        he.2).mp ha
      rw [he'.2] at hf
      exact (he.1 hf).elim
    · cases g with
      | none =>
        obtain ⟨t, final, result, ht, he⟩ := ih middle tally hs hn ha
        exact ⟨t, final, result, .visit hready hb hm ht, he⟩
      | some g =>
        change (g :: rest.filterMap id).Nodup at hn
        obtain ⟨t, final, result, ht, he⟩ := ih middle _ hs (List.nodup_cons.mp hn).2 ha
        let sel : Option (ProofTree D g.val) := choice
        let t' := Function.update t g sel
        have hg : LayerSlot.selection t' (some g) = choice := by
          change t' g = sel
          exact Function.update_self g sel t
        have ht' :
            NativeLayerTrace step t' middle rest (recordLayerTree w target tally (some g) choice)
              after final result := ht.congr fun a ha => by
          have hne : a ≠ g := fun he => (List.nodup_cons.mp hn).1 (he ▸ ha)
          exact (Function.update_of_ne hne sel t).symm
        rw [← hg] at ht'
        exact ⟨t', final, result, .visit hready hb hm ht', he⟩

private theorem NativeLayerTrace.indices_eq
    {step : LayerIteration (input := input) (D := D) (level := level) body guard status w target}
    {t : LayerTranscript D level}
    {cfg final : AuxPDA.Cfg q Bool Bool State input} {gates : List (LayerSlot D level)}
    {tally result : LayerScanTally} {indices : List ℕ}
    (h : NativeLayerTrace step t cfg gates tally indices final result)
    {other : List ℕ} {final' : AuxPDA.Cfg q Bool Bool State input} {result' : LayerScanTally}
    (h' : NativeLayerTrace step t cfg gates tally other final' result')
    (hmin : ∀ g p, t g = some p → IsMinOn (ProofTree.weight w) Set.univ p ∧
      ∀ p', IsMinOn (ProofTree.weight w) Set.univ p' → p' = p) :
    other = indices := by
  induction h generalizing other final' result' with
  | done hr =>
    cases h'
    rfl
  | @visit cfg mid final g rest tally result before after hready hr hh tail ih =>
    cases h' with
    | @visit _ mid' _ _ _ _ _ before' after' hready' hr' hh' tail' =>
      have hs : LayerSlot.HasUniqueMinimum w g (LayerSlot.selection t g) := by
        cases g with
        | none => trivial
        | some g => exact hmin g
      have he := step.unique cfg g rest tally hready (LayerSlot.selection t g) hs
        before before' mid mid' hr hh tail.entry_ready hr' hh' tail'.entry_ready
      subst before'
      have hmid := Option.some.inj (hr.symm.trans hr')
      subst mid'
      rw [ih tail']

/-- Collecting one branch per gate preserves the layer's exact accepting trace count.
This composes the per-iteration certificates. The circuit queries and physical cursor implement
those certificates separately. -/
private theorem LayerIteration.existsUnique_passing_trace
    (step : LayerIteration (input := input) (D := D) (level := level) body guard status w target)
    (readTally : (Fin q → ℤ → Option Bool) → LayerScanTally)
    (hread : ∀ cfg gates tally, step.ready cfg gates tally → readTally cfg.tapes.workTapes = tally)
    (cfg : AuxPDA.Cfg q Bool Bool State input) (gates : List (LayerSlot D level))
    (hcfg : step.ready cfg gates ⟨0, 0, none⟩)
    (hn : (gates.filterMap id).Nodup) (hall : ∀ g, g ∈ gates.filterMap id)
    (hisolated : ∀ g : LayerGate D level, D.Eval g.val →
      ∃! p : ProofTree D g.val, IsMinOn (ProofTree.weight w) Set.univ p) :
    let reference := LayerTranscript.minimum D level w
    let passes (out : AuxPDA.Cfg q Bool Bool (Option State) input) :=
      (readTally out.tapes.workTapes).count = reference.selected.card ∧
      (readTally out.tapes.workTapes).total = ∑ g ∈ reference.selected, reference.weightAt w g
    let result (indices : List ℕ) (out : AuxPDA.Cfg q Bool Bool (Option State) input) :=
      (body.repeatWhile guard).runBranch (Loop.check cfg) indices = some out ∧ out.Halted ∧
      out.tapes.workTapeSymbols status = some true ∧ passes out
    (∃! indices, ∃ out, result indices out) ∧
      (∀ indices out, result indices out →
        (readTally out.tapes.workTapes).targetWeight =
          (reference target).map (ProofTree.weight w)) := by
  classical
  intro reference passes result
  obtain ⟨t, ht, hu⟩ := existsUnique_layerTranscript_of_min_isolation D level w hisolated
  have he : t = reference := (hu reference ⟨rfl, rfl⟩).symm
  subst t
  have hmin (g : LayerGate D level) (p : ProofTree D g.val) (hp : reference g = some p) :
      IsMinOn (ProofTree.weight w) Set.univ p ∧
        ∀ p', IsMinOn (ProofTree.weight w) Set.univ p' → p' = p := by
    have hw : (reference g).map (ProofTree.weight w) = some (p.weight w) := by rw [hp]; rfl
    obtain ⟨r, hr, he⟩ := (LayerTranscript.minimum_map_weight_eq_some_iff w g _).mp hw
    have hmp : IsMinOn (ProofTree.weight w) Set.univ p :=
      isMinOn_univ_iff.mpr fun q => he ▸ isMinOn_univ_iff.mp hr q
    obtain ⟨r, -, hr⟩ := hisolated g ((D.eval_iff_nonempty_proofTree _).mpr ⟨p⟩)
    exact ⟨hmp, fun p' h => (hr p' h).trans (hr p hmp).symm⟩
  have analyse (indices out) (h : result indices out) :
      ∃ final tally, NativeLayerTrace step reference cfg gates ⟨0, 0, none⟩ indices final tally ∧
        (readTally out.tapes.workTapes).targetWeight =
          (reference target).map (ProofTree.weight w) := by
    obtain ⟨hr, hh, hf, hc, hs⟩ := h
    obtain ⟨t, final, tally, trace, rfl⟩ :=
      NativeLayerTrace.of_success cfg gates _ hcfg hn hr hh hf
    obtain ⟨hcount, hsum, htarget⟩ :=
      (LayerTranscript.scan_eq_some_iff t w target (gates.filterMap id) hn hall tally).mp trace.scan
    have hread' : readTally (Loop.finish final).tapes.workTapes = tally :=
      hread final [] tally trace.exit_ready
    rw [hread'] at hc hs
    have he := hu t ⟨hcount.symm.trans hc, hsum.symm.trans hs⟩
    subst t
    exact ⟨final, tally, trace, hread'.symm ▸ htarget⟩
  obtain ⟨indices, final, tally, trace⟩ := NativeLayerTrace.realizes reference cfg gates _ hcfg
  have hf := step.flag final [] tally trace.exit_ready
  have hread' : readTally (Loop.finish final).tapes.workTapes = tally :=
    hread final [] tally trace.exit_ready
  obtain ⟨hcount, hsum, _⟩ :=
    (LayerTranscript.scan_eq_some_iff reference w target (gates.filterMap id) hn hall tally).mp
      trace.scan
  refine ⟨⟨indices, ⟨Loop.finish final, trace.runBranch, rfl, hf, ?_⟩, ?_⟩, ?_⟩
  · change (readTally (Loop.finish final).tapes.workTapes).count = _ ∧
      (readTally (Loop.finish final).tapes.workTapes).total = _
    rw [hread']
    exact ⟨hcount, hsum⟩
  · rintro other ⟨out, ho⟩
    obtain ⟨_, _, htrace, _⟩ := analyse other out ho
    exact trace.indices_eq htrace hmin
  · intro other out ho
    exact (analyse other out ho).choose_spec.choose_spec.2

/-- The layer cursor is a decreasing rank. The head bound is shared by all iteration prefixes,
including prefixes on branches that reject before reaching the end of the layer. -/
private theorem LayerIteration.bounds
    (step : LayerIteration (input := input) (D := D) (level := level) body guard status w target)
    (remaining : (Fin q → ℤ → Option Bool) → ℕ) (clock radius : ℕ)
    (hremain : ∀ cfg gates tally, step.ready cfg gates tally →
      remaining cfg.tapes.workTapes = gates.length)
    (hentry : ∀ cfg gates tally, step.ready cfg gates tally →
      ∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ))
    (hbody : ∀ cfg g rest tally, step.ready cfg (g :: rest) tally →
      body.HaltsWithin clock (Loop.enter body cfg))
    (hprefix : ∀ cfg g rest tally, step.ready cfg (g :: rest) tally → ∀ indices out,
      body.runBranch (Loop.enter body cfg) indices = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ))
    (cfg : AuxPDA.Cfg q Bool Bool State input) (gates : List (LayerSlot D level))
    (tally : LayerScanTally) (hcfg : step.ready cfg gates tally) :
    (body.repeatWhile guard).HaltsWithin (gates.length * (clock + 1) + 1) (Loop.check cfg) ∧
      ∀ trace out, (body.repeatWhile guard).runBranch (Loop.check cfg) trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ) := by
  let valid (c : AuxPDA.Cfg q Bool Bool State input) :=
    (∃ pending sum, step.ready c pending sum) ∨
      (c.tapes.workTapeSymbols status ≠ some true ∧ Loop.test guard c = false ∧
        ∀ i, |c.tapes.workTapePos i| ≤ (radius : ℤ))
  let rank (c : AuxPDA.Cfg q Bool Bool State input) :=
    if c.tapes.workTapeSymbols status = some true then remaining c.tapes.workTapes else 0
  have hRank c pending sum (h : step.ready c pending sum) :
      rank c = pending.length := by
    unfold rank
    rw [step.flag c pending sum h]
    exact hremain c pending sum h
  have hactive c (h : valid c) (ht : Loop.test guard c = true) :
      ∃ g rest sum, step.ready c (g :: rest) sum := by
    rcases h with ⟨pending, sum, hp⟩ | ⟨_, hf, _⟩
    · cases pending with
      | nil =>
        rw [step.test c [] sum hp] at ht
        contradiction
      | cons g rest => exact ⟨g, rest, sum, hp⟩
    · rw [hf] at ht
      contradiction
  have hnext c (h : valid c) (ht : Loop.test guard c = true) indices out
      (hr : body.runBranch (Loop.enter body c) indices = some out) (hh : out.Halted) :
      valid out ∧ rank out < rank c := by
    obtain ⟨g, rest, sum, hs⟩ := hactive c h ht
    rw [hRank c (g :: rest) sum hs, List.length_cons]
    rcases step.sound c g rest sum hs indices out hr hh with ⟨hf, ht'⟩ | ⟨choice, ho⟩
    · exact ⟨Or.inr ⟨hf, ht', hprefix c g rest sum hs indices out hr⟩,
        by simp only [rank, hf, ite_false, Nat.zero_lt_succ]⟩
    · exact ⟨Or.inl ⟨rest, _, ho⟩, (hRank out rest _ ho).symm ▸ Nat.lt_succ_self _⟩
  have hin : valid cfg := Or.inl ⟨gates, tally, hcfg⟩
  refine ⟨?_, ?_⟩
  · have hclock := Loop.haltsWithin_of_rank body guard valid rank clock (fun c h ht => by
      obtain ⟨g, rest, sum, hs⟩ := hactive c h ht
      exact hbody c g rest sum hs)
      hnext cfg hin
    simpa only [hRank cfg gates tally hcfg] using hclock
  · have hpos c (hc : valid c) : ∀ i, |c.tapes.workTapePos i| ≤ (radius : ℤ) := by
      rcases hc with ⟨pending, sum, h⟩ | ⟨_, _, h⟩
      · exact hentry c pending sum h
      · exact h
    intro trace out hrun
    exact Loop.runBranch_workTapePos_of_invariant body guard valid
      (P := fun _ z => |z| ≤ (radius : ℤ)) hpos
      (fun c h ht indices out hr => by
        obtain ⟨g, rest, sum, hs⟩ := hactive c h ht
        exact hprefix c g rest sum hs indices out hr)
      (fun c h ht indices out hr hh => (hnext c h ht indices out hr hh).1) cfg hin hrun

open MultiTapeTM in
/-- Read an encoded value for trace specifications. Native decisions use tape operations. -/
private noncomputable def encodedValueOnTape {A : Type} (enc : A ↪ List Bool)
    (tape : ℤ → Option Bool) : Option A := by
  classical
  exact if h : ∃ a, tape = tapeOfList (enc a) then some (Classical.choose h) else none

open MultiTapeTM in
private theorem encodedValueOnTape_eq {A : Type} (enc : A ↪ List Bool) (a : A) :
    encodedValueOnTape enc (tapeOfList (enc a)) = some a := by
  have he : ∃ b, tapeOfList (enc a) = tapeOfList (enc b) := ⟨a, rfl⟩
  unfold encodedValueOnTape
  rw [dite_eq_left he, Option.some.injEq]
  exact enc.injective (tapeOfList_injective (Classical.choose_spec he).symm)

open MultiTapeTM in
/-- The actual compiled layer sweep runs within the sum of its iteration clocks. For
an isolating seed, its unique passing trace carries the distinguished gate's minimum
weight on the cursor tape. -/
private theorem nativeLayerScan_correct
    {core capacity km : ℕ} {GateStep Qm : Type}
    {D : LayeredSemiUnboundedCircuit (Fin N)} {level : ℕ}
    (layout : ReplayVisitLayout core) (horigin : ∀ i, |layout.origin i| ≤ 1)
    (gate : CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool GateStep)
    (moreTM : MultiTapeTM (km + 1) Bool Qm) (hm : km ≤ capacity)
    (w : Fin N → ℕ) (target : LayerGate D level) (seed : List Bool) (bound : ℕ)
    (hweight : ∀ (g : LayerGate D level) (p : ProofTree D g.val), p.weight w ≤ bound)
    (gateClock gateRadius moreClock moreSpace moreLimit moreRadius : ℕ) :
    let m := core + 2 + 4 + capacity
    let status := layerReplayTapes core capacity layout.gate.status
    let clock := gateClock + (max moreLimit 1 + 1)
    let radius := max (gateRadius + 1) moreRadius
    let body := nativeLayerScanBody gate layout.gate.status moreTM hm
    let scan := runNativeLayerScan gate layout.gate.status moreTM hm
    let cursor := layerFrameLayout (core + 2) capacity 1
    let readTally (tapes : Fin m → ℤ → Option Bool) :=
      (encodedValueOnTape encLayerScanRegisters (tapes cursor)).elim
        ⟨0, 0, none⟩ LayerScanRegisters.tally
    let reference := LayerTranscript.minimum D level w
    ∀ (cfg : AuxPDA.Cfg m Bool Bool (layerMachineState body) input),
      NativeLayerIndexedReady layout cfg target seed bound
        (initialLayerScanRegisters N level target.val.val) →
      (∀ (c : AuxPDA.Cfg m Bool Bool (layerMachineState body) input) r,
        NativeLayerIndexedReady layout c target seed bound r → ∀ hcursor : r.cursor < N,
        NativeLayerGateAt layout gate (Sequential.start gate c) r w
          (layerSlotOfGate D level ⟨r.cursor, hcursor⟩) seed
          (if (r.prepare D).isSome then [true] else []) bound gateClock gateRadius) →
      (∀ (r : LayerScanRegisters) (flag : List Bool), r.limit = N → r.layer = level →
        r.target = target.val.val → r.Bounded bound → flag.length ≤ 1 →
        ReplayBufferedQuery moreTM input (encLayerScanRegisters r)
            (encBool (decide (r.cursor < r.limit))) moreClock moreSpace ∧
          layerGuardClock r flag moreClock ≤ moreLimit ∧
          layerGuardRadius r flag (m - (km + 1 + 1)) moreSpace gateRadius ≤ moreRadius) →
      let result (indices : List ℕ)
          (out : AuxPDA.Cfg m Bool Bool (layerMachineState scan) input) :=
        scan.runBranch (Loop.check cfg) indices = some out ∧ out.Halted ∧
        out.tapes.workTapeSymbols status = some true ∧
        (readTally out.tapes.workTapes).count = reference.selected.card ∧
        (readTally out.tapes.workTapes).total = ∑ g ∈ reference.selected, reference.weightAt w g
      scan.HaltsWithin (N * (clock + 1) + 1) (Loop.check cfg) ∧
        (∀ trace out, scan.runBranch (Loop.check cfg) trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) ∧
        (∀ trace out, scan.runBranch (Loop.check cfg) trace = some out → out.Halted →
          out.tapes.workTapeSymbols status = some true →
          ∃ final r, out = Loop.finish final ∧
            NativeLayerIndexedReady layout final target seed bound r ∧ r.cursor = N) ∧
        ((∀ g : LayerGate D level, D.Eval g.val →
          ∃! p : ProofTree D g.val, IsMinOn (ProofTree.weight w) Set.univ p) →
          (∃! trace, ∃ out, result trace out) ∧
          ∀ trace out, result trace out →
            (readTally out.tapes.workTapes).targetWeight =
              (reference target).map (ProofTree.weight w)) := by
  classical
  intro m status clock radius body scan cursor readTally reference
    cfg hcfg hgate hmore result
  obtain ⟨step, he, hbody⟩ := exists_nativeLayerIteration layout gate moreTM hm w target seed
    bound hweight gateClock gateRadius moreClock moreSpace moreLimit moreRadius hgate hmore
  have hready (state : AuxPDA.Cfg m Bool Bool (layerMachineState body) input)
      (gates : List (LayerSlot D level)) (tally : LayerScanTally) :
      step.ready state gates tally ↔
        ∃ r, NativeLayerIndexedReady layout state target seed bound r ∧
          (indexedLayerSlots D level).drop r.cursor = gates ∧ r.tally = tally := by
    rw [he]
  have hrad : 1 ≤ radius := (Nat.le_add_left 1 gateRadius).trans (le_max_left _ _)
  let gates := indexedLayerSlots D level
  let initial := initialLayerScanRegisters N level target.val.val
  have hstart : step.ready cfg gates ⟨0, 0, none⟩ :=
    (hready cfg gates _).mpr ⟨initial, hcfg, rfl, rfl⟩
  have hread (state) (remaining : List (LayerSlot D level)) (tally : LayerScanTally)
      (hr : step.ready state remaining tally) : readTally state.tapes.workTapes = tally := by
    obtain ⟨r, h, _, ht⟩ := (hready _ _ _).mp hr
    change (encodedValueOnTape encLayerScanRegisters (state.tapes.workTapes cursor)).elim _ _ =
      tally
    rw [h.tapes.cursor_word, encodedValueOnTape_eq]
    exact ht
  let remaining (tapes : Fin m → ℤ → Option Bool) :=
    (encodedValueOnTape encLayerScanRegisters (tapes cursor)).elim 0 fun r => r.limit - r.cursor
  have hremain (state) (slots : List (LayerSlot D level)) (tally : LayerScanTally)
      (hr : step.ready state slots tally) : remaining state.tapes.workTapes = slots.length := by
    obtain ⟨r, h, hs, _⟩ := (hready _ _ _).mp hr
    change (encodedValueOnTape encLayerScanRegisters (state.tapes.workTapes cursor)).elim _ _ =
      slots.length
    rw [h.tapes.cursor_word, encodedValueOnTape_eq, ← hs, List.length_drop]
    simp [indexedLayerSlots, h.limit]
  have hposition (state) (slots : List (LayerSlot D level)) (tally : LayerScanTally)
      (hr : step.ready state slots tally) (i : Fin m) :
      |state.tapes.workTapePos i| ≤ (radius : ℤ) := by
    obtain ⟨r, hi, _⟩ := (hready _ _ _).mp hr
    exact (hi.tapes.compiled_head_bound horigin i).trans (Int.ofNat_le.mpr hrad)
  obtain ⟨ht, hs⟩ := step.bounds remaining clock radius hremain hposition
    (fun c g rest tally h => (hbody c g rest tally h).1)
    (fun c g rest tally h => (hbody c g rest tally h).2) cfg gates _ hstart
  have hlen : gates.length = N := by simp [gates, indexedLayerSlots]
  rw [hlen] at ht
  obtain ⟨hn, hall⟩ := indexedLayerSlots_spec D level
  refine ⟨ht, hs, ?_, ?_⟩
  · intro trace out hrun hhalt hstatus
    obtain ⟨_, final, tally, htrace, heq⟩ :=
      NativeLayerTrace.of_success (step := step) cfg gates _ hstart hn hrun hhalt hstatus
    obtain ⟨r, h, hrest, _⟩ := (hready final [] tally).mp htrace.exit_ready
    have hlen := congrArg List.length hrest
    simp only [List.length_drop, indexedLayerSlots, List.length_map, List.length_finRange,
      List.length_nil] at hlen
    have hle : r.cursor ≤ N := h.limit ▸ h.bounded.cursor_le
    exact ⟨final, r, heq.symm, h, by omega⟩
  · intro hisolated
    exact step.existsUnique_passing_trace readTally hread cfg gates hstart hn hall hisolated

private def compiledLayerClock (count width queryClock replayClock : ℕ) : ℕ :=
  let pad := layerQueryPadding width
  let gateClock := 3 * queryClock + replayClock + 4 * pad + 3
  let moreLimit := queryClock + pad
  count * (gateClock + (max moreLimit 1 + 1) + 1) + 1

private def compiledLayerRadius (width querySpace replaySpace tapes : ℕ) : ℕ :=
  let pad := layerQueryPadding width
  let gateRadius := (1 + replaySpace) + querySpace + tapes + 2 * pad + 1
  let moreRadius := gateRadius + querySpace + tapes + pad
  max (gateRadius + 1) moreRadius

open MultiTapeTM in
/-- A width bound for the live registers suffices for all five buffered callbacks of the
compiled layer sweep. Its clock and space bounds hold for every seed; isolation gives the
unique passing trace at the end. -/
private theorem compiledLayerScan_of_width
    {core capacity kc ks kz kr km : ℕ} {Replay Qc Qs Qz Qr Qm : Type}
    (layout : ReplayVisitLayout core) (replay : CountingAuxPDA core Bool Bool Replay)
    (horigin : ∀ i, |layout.origin i| ≤ 1)
    (cursorTM : MultiTapeTM (kc + 1) Bool Qc) (skipTM : MultiTapeTM (ks + 1) Bool Qs)
    (resetTM : MultiTapeTM (kz + 1) Bool Qz) (recordTM : MultiTapeTM (kr + 1) Bool Qr)
    (moreTM : MultiTapeTM (km + 1) Bool Qm)
    (hc : kc ≤ capacity) (hs : ks ≤ capacity) (hz : kz ≤ capacity)
    (hr : kr ≤ capacity) (hm : km ≤ capacity)
    (D : LayeredSemiUnboundedCircuit (Fin N)) {level : ℕ}
    (w : Fin N → ℕ) (target : LayerGate D level) (seed : List Bool)
    (bound readWidth width queryClock querySpace replayClock replaySpace : ℕ)
    (hsize : N.size ≤ width)
    (hweight : ∀ (g : LayerGate D level) (p : ProofTree D g.val), p.weight w ≤ bound)
    (hreg : ∀ r : LayerScanRegisters, r.limit = N → r.layer = level →
      r.target = target.val.val → r.Bounded bound → (encLayerScanRegisters r).length ≤ width)
    (hweightWord : ∀ total ≤ bound, (encReplayWeightState ⟨seed, total⟩).length ≤ width)
    (hcursor : ∀ r : LayerScanRegisters, (encLayerScanRegisters r).length ≤ width →
      ReplayBufferedQuery cursorTM input (encLayerScanRegisters r)
        (encSilentOption encBits (r.prepare D)) queryClock querySpace)
    (hskip : ∀ r : LayerScanRegisters, (encLayerScanRegisters r).length ≤ width →
      ReplayBufferedQuery skipTM input (encLayerScanRegisters r)
        (encLayerScanRegisters r.skip) queryClock querySpace)
    (hreset : ∀ weight : ReplayWeightState, (encReplayWeightState weight).length ≤ width →
      ReplayBufferedQuery resetTM input (encReplayWeightState weight)
        (encReplayWeightState weight.resetTotal) queryClock querySpace)
    (hrecord : ∀ p : ReplayWeightState × LayerScanRegisters,
      (encLayerScanRecord p).length ≤ 3 * width + 1 →
      ReplayBufferedQuery recordTM input (encLayerScanRecord p)
        (encLayerScanRegisters (p.2.record p.1.total)) queryClock querySpace)
    (hmore : ∀ r : LayerScanRegisters, (encLayerScanRegisters r).length ≤ width →
      ReplayBufferedQuery moreTM input (encLayerScanRegisters r)
        (encBool (decide (r.cursor < r.limit))) queryClock querySpace) :
    let m := core + 2 + 4 + capacity
    let gate := (nativeLayerScanGate replay layout cursorTM skipTM resetTM recordTM hc hs hz hr).2
    let body := nativeLayerScanBody gate layout.gate.status moreTM hm
    let scan := nativeLayerScan replay layout cursorTM skipTM resetTM recordTM moreTM
      hc hs hz hr hm
    let status := layerReplayTapes core capacity layout.gate.status
    let cursor := layerFrameLayout (core + 2) capacity 1
    let readTally (tapes : Fin m → ℤ → Option Bool) :=
      (encodedValueOnTape encLayerScanRegisters (tapes cursor)).elim
        ⟨0, 0, none⟩ LayerScanRegisters.tally
    let reference := LayerTranscript.minimum D level w
    (∀ g (root : AuxPDA.Cfg core Bool Bool (layerMachineState replay) input),
      ReplayVisitReady layout root ([] : List (Fin N)) ⟨seed, 0⟩ →
      root.tapes.state = some replay.q₀ →
      root.tapes.workTapes layout.gate.frame = tapeOfList (finWord g).reverse →
      NativeLayerRootAt (D := D) layout replay root g w seed bound replayClock
        (1 + replaySpace) (replayReadTotal layout readWidth)) →
    ∀ (cfg : AuxPDA.Cfg m Bool Bool (layerMachineState body) input),
      NativeLayerIndexedReady layout cfg target seed bound
        (initialLayerScanRegisters N level target.val.val) →
      let result (indices : List ℕ) (out : AuxPDA.Cfg m Bool Bool scan.1 input) :=
        scan.2.runBranch (Loop.check cfg) indices = some out ∧ out.Halted ∧
        out.tapes.workTapeSymbols status = some true ∧
        (readTally out.tapes.workTapes).count = reference.selected.card ∧
        (readTally out.tapes.workTapes).total = ∑ g ∈ reference.selected, reference.weightAt w g
      scan.2.HaltsWithin (compiledLayerClock N width queryClock replayClock) (Loop.check cfg) ∧
        (∀ trace out, scan.2.runBranch (Loop.check cfg) trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤
            (compiledLayerRadius width querySpace replaySpace m : ℤ)) ∧
        (∀ trace out, scan.2.runBranch (Loop.check cfg) trace = some out → out.Halted →
          out.tapes.workTapeSymbols status = some true →
          ∃ final r, out = Loop.finish final ∧
            NativeLayerIndexedReady layout final target seed bound r ∧ r.cursor = N) ∧
        ((∀ g : LayerGate D level, D.Eval g.val →
          ∃! p : ProofTree D g.val, IsMinOn (ProofTree.weight w) Set.univ p) →
          (∃! trace, ∃ out, result trace out) ∧
          ∀ trace out, result trace out →
            (readTally out.tapes.workTapes).targetWeight =
              (reference target).map (ProofTree.weight w)) := by
  intro m gate body scan status cursor readTally reference hroot cfg hcfg result
  let pad := layerQueryPadding width
  let queryLimit := queryClock + pad
  let replayRadius := 1 + replaySpace
  let visitRadius := replayRadius + querySpace + m + pad
  let gateClock := 3 * queryClock + replayClock + 4 * pad + 3
  let gateRadius := replayRadius + querySpace + m + 2 * pad + 1
  let moreRadius := gateRadius + querySpace + m + pad
  have hcheckedGate (c : AuxPDA.Cfg m Bool Bool (layerMachineState body) input)
      (r : LayerScanRegisters) (h : NativeLayerIndexedReady layout c target seed bound r)
      (hlive : r.cursor < N) :
      NativeLayerGateAt layout gate (Sequential.start gate c) r w
        (layerSlotOfGate D level ⟨r.cursor, hlive⟩) seed
        (if (r.prepare D).isSome then [true] else []) bound gateClock gateRadius := by
    have hlt : r.cursor < r.limit := h.limit ▸ hlive
    have hw := hreg r h.limit h.layer h.target_eq h.bounded
    have hskipWord := hreg r.skip h.limit h.layer h.target_eq (h.bounded.skip hlt)
    have hchecked := h.tapes.nativeGate_runBranch D hlive replay cursorTM skipTM resetTM recordTM
      hc hs hz hr queryClock querySpace queryClock querySpace (hcursor r hw) (hskip r hw)
      queryClock querySpace queryLimit visitRadius replayClock replayRadius queryClock querySpace
      queryLimit visitRadius 1 (h.tapes.compiled_head_bound horigin)
      (Nat.le_add_right 1 replaySpace)
      (replayReadTotal layout readWidth) w bound h.saved
      (by
        intro total htotal
        obtain ⟨saved, hb, hsave⟩ := h.saved
        have he : total = saved := congrArg ReplayWeightState.total
          (encReplayWeightState.injective (tapeOfList_injective (htotal.symm.trans hsave)))
        have hw := hweightWord total (he ▸ hb)
        obtain ⟨ht, hp⟩ := layerReset_bounds ⟨seed, total⟩ width queryClock querySpace
          (m - (kz + 1 + 1)) hw
        refine ⟨hreset _ hw, ht, hp.trans ?_⟩
        exact Nat.add_le_add_right
          (Nat.add_le_add (Nat.add_le_add_right (Nat.le_add_right 1 replaySpace) querySpace)
            (Nat.sub_le _ _)) pad)
      (fun g _ hready hword => hroot g.val _ hready rfl hword)
      (by
        intro trace out hrun hh hstatus htotal
        let weight : ReplayWeightState := ⟨seed, replayReadTotal layout readWidth out⟩
        have hl := hweightWord weight.total htotal
        have ha := hreg (r.record weight.total) h.limit h.layer h.target_eq
          (h.bounded.record hlt htotal)
        have hpair : (encLayerScanRecord (weight, r)).length ≤ 3 * width + 1 := by
          change (encReplayWeightState weight).length ≤ width at hl
          simp only [encLayerScanRecord, length_encProd]
          omega
        obtain ⟨ht, hp⟩ := layerRecord_bounds weight r width queryClock querySpace
          (m - (kr + 1 + 1)) replayRadius hl hw ha
        exact ⟨hrecord _ hpair, ht, hp.trans (Nat.add_le_add_right
          (Nat.add_le_add_left (Nat.sub_le _ _) (replayRadius + querySpace)) pad)⟩)
    have hbounds := layerGate_bounds r D width queryClock querySpace replayClock replaySpace m
      (m - (kc + 1 + 1)) (m - (ks + 1 + 1)) (Nat.sub_le _ _) (Nat.sub_le _ _) hsize hw hskipWord
    rw [h.layer] at hchecked
    exact ⟨hchecked.halts.mono hbounds.1,
      fun trace out hrun i => (hchecked.space trace out hrun i).trans (Int.ofNat_le.mpr hbounds.2),
      hchecked.sound, hchecked.complete, hchecked.unique⟩
  apply nativeLayerScan_correct layout horigin gate moreTM hm w target seed bound hweight
    gateClock gateRadius queryClock querySpace queryLimit moreRadius cfg hcfg hcheckedGate
  intro r flag hlimit hlayer htarget hb hflag
  have hw := hreg r hlimit hlayer htarget hb
  obtain ⟨hc, hs⟩ := layerGuard_bounds r flag width queryClock querySpace
    (m - (km + 1 + 1)) gateRadius hw hflag
  exact ⟨hmore r hw, hc, hs.trans (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.sub_le _ _) (gateRadius + querySpace)) pad)⟩

open AuxPDA AuxPDACompiler MultiTapeTM in
/-- Synthesize the five buffered layer callbacks once for the compiled circuit family.
A common polynomial clock and logarithmic space bound cover all five machines. -/
private theorem exists_compiledLayerQueries {A : Type} (encA : A ↪ List Bool)
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (spaceWindow timeFactor timeDegree factor : ℕ) :
    let n (a : A) := (encA a).length
    let width (a : A) := factor * ((n a).log2 + 1)
    let C (a : A) := compileAuxPDA M eStack eState (encA a)
      (spaceWindow * ((n a).log2 + 1)) (timeFactor * (n a + 1) ^ timeDegree)
    ∃ (kc ks kz kr km : ℕ) (Qc Qs Qz Qr Qm : Type)
      (_ : Finite Qc) (_ : Finite Qs) (_ : Finite Qz) (_ : Finite Qr) (_ : Finite Qm)
      (cursorTM : MultiTapeTM (kc + 1) Bool Qc) (skipTM : MultiTapeTM (ks + 1) Bool Qs)
      (resetTM : MultiTapeTM (kz + 1) Bool Qz) (recordTM : MultiTapeTM (kr + 1) Bool Qr)
      (moreTM : MultiTapeTM (km + 1) Bool Qm) (clock : ℕ → ℕ) (spaceFactor : ℕ),
      Cslib.PolynomiallyBounded clock ∧
      ∀ a,
        let q := clock (n a)
        let s := spaceFactor * ((n a).log2 + 1)
        (∀ r : LayerScanRegisters, (encLayerScanRegisters r).length ≤ width a →
          ReplayBufferedQuery cursorTM (encA a) (encLayerScanRegisters r)
            (encSilentOption encBits (r.prepare (C a))) q s) ∧
        (∀ r : LayerScanRegisters, (encLayerScanRegisters r).length ≤ width a →
          ReplayBufferedQuery skipTM (encA a) (encLayerScanRegisters r)
            (encLayerScanRegisters r.skip) q s) ∧
        (∀ weight : ReplayWeightState, (encReplayWeightState weight).length ≤ width a →
          ReplayBufferedQuery resetTM (encA a) (encReplayWeightState weight)
            (encReplayWeightState weight.resetTotal) q s) ∧
        (∀ p : ReplayWeightState × LayerScanRegisters,
          (encLayerScanRecord p).length ≤ 3 * width a + 1 →
          ReplayBufferedQuery recordTM (encA a) (encLayerScanRecord p)
            (encLayerScanRegisters (p.2.record p.1.total)) q s) ∧
        ∀ r : LayerScanRegisters, (encLayerScanRegisters r).length ≤ width a →
          ReplayBufferedQuery moreTM (encA a) (encLayerScanRegisters r)
            (encBool (decide (r.cursor < r.limit))) q s := by
  intro n width C
  obtain ⟨kc, Qc, fc, cursorTM, Bc, dc, Wc, runC⟩ :=
    exists_layerGateQuery encA M eStack eState spaceWindow timeFactor timeDegree factor
  obtain ⟨ks, Qs, fs, skipTM, Bs, ds, Ws, runS⟩ := exists_layerSkipQuery encA factor
  obtain ⟨kz, Qz, fz, resetTM, Bz, dz, Wz, runZ⟩ := exists_replayWeightResetQuery encA factor
  obtain ⟨kr, Qr, fr, recordTM, Br, dr, Wr, runR⟩ :=
    exists_layerRecordQuery encA (3 * factor + 1)
  obtain ⟨km, Qm, fm, moreTM, Bm, dm, Wm, runM⟩ := exists_layerMoreQuery encA factor
  let time (b d n : ℕ) := b * (n + 1) ^ d
  let clock (n : ℕ) := time Bc dc n + time Bs ds n + time Bz dz n + time Br dr n + time Bm dm n
  let spaceFactor := Wc + Ws + Wz + Wr + Wm
  have htime (b d : ℕ) : Cslib.PolynomiallyBounded (time b d) :=
    (Cslib.PolynomiallyBounded.const b).mul
      ((Cslib.PolynomiallyBounded.id.add (Cslib.PolynomiallyBounded.const 1)).pow d)
  have hclock := ((((htime Bc dc).add (htime Bs ds)).add (htime Bz dz)).add
    (htime Br dr)).add (htime Bm dm)
  refine ⟨kc, ks, kz, kr, km, Qc, Qs, Qz, Qr, Qm, fc, fs, fz, fr, fm,
    cursorTM, skipTM, resetTM, recordTM, moreTM, clock, spaceFactor, hclock, ?_⟩
  intro a q s
  have hrecordWidth (p : ReplayWeightState × LayerScanRegisters)
      (hp : (encLayerScanRecord p).length ≤ 3 * width a + 1) :
      (encLayerScanRecord p).length ≤ (3 * factor + 1) * ((n a).log2 + 1) := by
    apply hp.trans
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le (n a).log2)) _
  have hmono {d B degree W : ℕ} {Q : Type} {tm : MultiTapeTM (d + 1) Bool Q}
      {word answer : List Bool}
      (h : ReplayBufferedQuery tm (encA a) word answer
        (time B degree (n a)) (W * ((n a).log2 + 1)))
      (hTime : time B degree (n a) ≤ q) (hSpace : W ≤ spaceFactor) :
      ReplayBufferedQuery tm (encA a) word answer q s :=
    h.mono hTime (Nat.mul_le_mul_right _ hSpace)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact hmono (runC r a hr) (by dsimp only [q, clock]; omega)
      (by dsimp only [spaceFactor]; omega)
  · intro r hr
    exact hmono (runS r a hr) (by dsimp only [q, clock]; omega)
      (by dsimp only [spaceFactor]; omega)
  · intro weight hw
    exact hmono (runZ weight a hw) (by dsimp only [q, clock]; omega)
      (by dsimp only [spaceFactor]; omega)
  · intro p hp
    exact hmono (runR p a (hrecordWidth p hp)) (by dsimp only [q, clock]; omega)
      (by dsimp only [spaceFactor]; omega)
  · intro r hr
    exact hmono (runM r a hr) (by dsimp only [q, clock]; omega)
      (by dsimp only [spaceFactor]; omega)

private theorem exists_log2_size_factor {f : ℕ → ℕ} (hf : Cslib.PolynomiallyBounded f) :
    ∃ factor, ∀ n, (f n).log2 + 1 ≤ factor * (n.log2 + 1) := by
  obtain ⟨d, hd⟩ := hf.exists_clog_le_mul_log
  refine ⟨d + 1, fun n => ?_⟩
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add ((Nat.log_le_clog 2 (f n)).trans (hd n)) (Nat.succ_pos _)

private theorem size_le_log2_add_one (n : ℕ) : n.size ≤ n.log2 + 1 := by
  rw [Nat.log2_eq_log_two]
  exact Nat.size_le_log_two_add_one n

private theorem justesenLength_le_natLog (count : ℕ) :
    Cslib.Code.JustesenFamily.codeLength count 0 ≤ 268435456 * (count.log2 + 1) := by
  have h := (Cslib.Code.JustesenFamily.codeLength_bounds count 0).2
  rwa [Nat.zero_add, Nat.mul_one, ← Nat.log2_eq_log_two] at h

open MultiTapeTM in
/-- A single logarithmic width covers the gate index, retained seed and total, and live
cursor registers throughout the layer sweep. -/
private theorem exists_compiledLayerWordFactor (count bound layers : ℕ → ℕ)
    (hc : Cslib.PolynomiallyBounded count) (hb : Cslib.PolynomiallyBounded bound)
    (hl : Cslib.PolynomiallyBounded layers) :
    ∃ factor, ∀ n,
      (count n).size ≤ factor * (n.log2 + 1) ∧
      replayWeightWordWidth (count n) (bound n) ≤ factor * (n.log2 + 1) ∧
      2 * (count n).size + (count n * bound n).size + 1 ≤ factor * (n.log2 + 1) ∧
      ∀ r : LayerScanRegisters, r.limit = count n → r.layer ≤ layers n → r.target < count n →
        r.Bounded (bound n) → (encLayerScanRegisters r).length ≤ factor * (n.log2 + 1) := by
  obtain ⟨cf, hcf⟩ := exists_log2_size_factor hc
  obtain ⟨bf, hbf⟩ := exists_log2_size_factor hb
  obtain ⟨lf, hlf⟩ := exists_log2_size_factor hl
  obtain ⟨sf, hsf⟩ := exists_log2_size_factor (hc.mul hb)
  let seedFactor := 268435456 * cf
  let factor := 8 * cf + 2 * lf + 2 * sf + bf + 7 + 2 * seedFactor + bf + 1
  refine ⟨factor, fun n => ?_⟩
  let L := n.log2 + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hsize : (count n).size ≤ cf * L := (size_le_log2_add_one _).trans (hcf n)
  have hbound : (bound n).size ≤ bf * L := (size_le_log2_add_one _).trans (hbf n)
  have hlayer : (layers n).size ≤ lf * L := (size_le_log2_add_one _).trans (hlf n)
  have hsum : (count n * bound n).size ≤ sf * L :=
    (size_le_log2_add_one _).trans (hsf n)
  have hseed : Cslib.Code.JustesenFamily.codeLength (count n) 0 ≤ seedFactor * L := by
    apply (justesenLength_le_natLog (count n)).trans
    rw [show seedFactor * L = 268435456 * (cf * L) from Nat.mul_assoc _ _ _]
    exact Nat.mul_le_mul_left _ (hcf n)
  have hf : factor * L =
      8 * (cf * L) + 2 * (lf * L) + 2 * (sf * L) + bf * L + 7 * L +
        2 * (seedFactor * L) + bf * L + L := by
    simp only [factor, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (count n).size ≤ factor * L
    rw [hf]
    omega
  · change replayWeightWordWidth (count n) (bound n) ≤ factor * L
    rw [hf]
    unfold replayWeightWordWidth
    omega
  · change 2 * (count n).size + (count n * bound n).size + 1 ≤ factor * L
    rw [hf]
    omega
  · intro r hlimit hlevel htarget hr
    have hlen := hr.length_le
    rw [hlimit] at hlen
    have hl := (Nat.size_le_size hlevel).trans hlayer
    have ht := (Nat.size_le_size htarget.le).trans hsize
    change (encLayerScanRegisters r).length ≤ factor * L
    rw [hf]
    omega

open AuxPDA AuxPDACompiler in
private theorem compiledLayer_index_le
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (word : List Bool) (s t : ℕ)
    (g : Fin (compiledGateCount mStack mState k word.length s t)) :
    (compileAuxPDA M eStack eState word s t).layer g ≤ 2 * compiledRounds t + 4 := by
  change ((balancedGateEquivFin (compiledSurfaceCount mStack mState k word.length s)
    (compiledRounds t)).symm g).layer ≤ _
  cases (balancedGateEquivFin (compiledSurfaceCount mStack mState k word.length s)
    (compiledRounds t)).symm g <;> simp only [BalancedGate.layer] <;> omega

private def compiledLayerWeightBound (count depth : ℕ) : ℕ :=
  (2 * (count + 1)) ^ (2 * depth + 2) *
    generatedGateWeightBound count (depth * (count.log2 + 1))

private theorem compiledLayerWeightBound_poly {count : ℕ → ℕ}
    (hc : Cslib.PolynomiallyBounded count) (depth : ℕ) :
    Cslib.PolynomiallyBounded (fun n => compiledLayerWeightBound (count n) depth) := by
  let const := Cslib.PolynomiallyBounded.const
  have hbase := (const 2).mul (hc.add (const 1))
  obtain ⟨D, hD⟩ := generatedGateWeightBound_le_poly depth
  apply (hbase.pow _).mul
  exact (hbase.pow D).mono_of_le fun n => hD (count n) _
    (by rw [← Nat.log2_eq_log_two])

private theorem generatedProofTree_weight_le
    (D : LayeredSemiUnboundedCircuit (Fin N)) (depth : ℕ)
    (hdepth : ∀ g, D.andLevel g ≤ depth * (N.log2 + 1))
    (seed : Fin (Cslib.Code.JustesenFamily.codeLength N 0) → Bool)
    {g : Fin N} (p : ProofTree D g) :
    p.weight (D.generatedGateWeight seed) ≤ compiledLayerWeightBound N depth := by
  classical
  let cap := generatedGateWeightBound N (depth * (N.log2 + 1))
  have hweights (i) : D.generatedGateWeight seed i ≤ cap :=
    (D.generatedGateWeight_lt_bound seed i (hdepth i)).le
  have hr := replayProofTreeFrom_weight_le hweights
    (p.replay_choices_of_layer (D.generatedGateWeight seed))
  have hvisits : 2 ^ (D.layer g + 1) - 1 ≤ (2 * (N + 1)) ^ (2 * depth + 2) := by
    simpa [pendingVisitBound] using D.pendingVisitBound_singleton_le_of_andLevel_le g N depth
      (hdepth g)
  exact (Nat.zero_add _ ▸ hr).trans (Nat.mul_le_mul_right cap hvisits)

private abbrev layerAppendEmbedding (m : ℕ) : Fin m ↪ Fin (m + 1) :=
  Fin.castLEEmb (Nat.le_succ m)

private theorem layerAppend_last_notMem (m : ℕ) :
    Fin.last m ∉ Set.range (layerAppendEmbedding m) := by
  rintro ⟨i, hi⟩
  exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val hi)

open MultiTapeTM in
private def appendLayerTallyTape {m : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg m Bool Bool S input) (word : List Bool) :
    AuxPDA.Cfg (m + 1) Bool Bool S input :=
  cfg.embedTapes (layerAppendEmbedding m) (fun _ => tapeOfList word) (fun _ => 0)

open MultiTapeTM in
private theorem appendLayerTallyTape_abs_workTapePos_le {m radius : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg m Bool Bool S input) (word : List Bool)
    (h : ∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) (i : Fin (m + 1)) :
    |(appendLayerTallyTape cfg word).tapes.workTapePos i| ≤ (radius : ℤ) :=
  abs_workTapePos_embed_le (layerAppendEmbedding m) cfg.tapes _ _ radius h
    (fun _ _ => by simp) i

private def layerComparisonRegisters (base capacity : ℕ) :
    Fin 4 ↪ Fin (base + 4 + capacity + 1) :=
  let m := base + 4 + capacity
  let lift := layerAppendEmbedding m
  let frame := layerFrameLayout base capacity
  ⟨Fin.lastCases (Fin.last m) (lift ∘ frame), by
    intro i j he
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · rfl
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply] at he
      exact ((layerAppend_last_notMem m) ⟨_, he.symm⟩).elim
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply] at he
      exact ((layerAppend_last_notMem m) ⟨_, he⟩).elim
    · simp only [Fin.lastCases_castSucc, Function.comp_apply] at he
      exact congrArg Fin.castSucc (frame.injective (lift.injective he))⟩

private def layerComparisonCopy (base capacity : ℕ) :
    Fin 3 ↪ Fin (base + 4 + capacity + 1) :=
  let m := base + 4 + capacity
  let lift := layerAppendEmbedding m
  let store := layerStoreLayout base capacity
  ⟨Fin.cases (Fin.last m) (fun i : Fin 2 => lift (store i.succ)), by
    intro i j he
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · simp only [Fin.cases_zero, Fin.cases_succ] at he
      exact ((layerAppend_last_notMem m) ⟨_, he.symm⟩).elim
    · simp only [Fin.cases_zero, Fin.cases_succ] at he
      exact ((layerAppend_last_notMem m) ⟨_, he⟩).elim
    · simp only [Fin.cases_succ] at he
      exact store.injective (lift.injective he)⟩

private abbrev layerComparisonQuery (base capacity k : ℕ) (h : k ≤ capacity) :
    Fin (k + 1 + 1) ↪ Fin (base + 4 + capacity + 1) :=
  (layerQueryLayout base capacity k h).trans (layerAppendEmbedding _)

/-- The cursor is written last because it initially contains the saved request. -/
private def layerSweepEntryWord (slot : Fin 6) : LayerSweepEntryWord :=
  ![.mark, .mark, .replayWeight, .guard, .expectedTally, .cursor] slot

private def layerSweepEntryRegister {core : ℕ} (layout : ReplayVisitLayout core)
    (slot : Fin 6) : Option (Fin (core + 2 + 1)) :=
  let keep : Fin core ↪ Fin (core + 2 + 1) := Fin.castLEEmb (Nat.le_add_right core 3)
  ![some (keep layout.gate.frame), some (keep layout.gate.guess), some (keep layout.weight),
    some (layerScanFlag (core := core)).castSucc, none, some (Fin.last (core + 2))] slot

private def layerSweepEntryCopy (base capacity : ℕ) :
    Option (Fin (base + 1)) → Fin 3 ↪ Fin (base + 4 + capacity + 1)
  | some i => (layerRegisterStoreLayout base capacity i).trans (layerAppendEmbedding _)
  | none => layerComparisonCopy base capacity

private abbrev layerSweepEntryDestination {core : ℕ}
    (layout : ReplayVisitLayout core) (capacity : ℕ) (slot : Fin 6) :=
  layerSweepEntryCopy (core + 2) capacity (layerSweepEntryRegister layout slot) 0

open MultiTapeTM in
private noncomputable def writeLayerSweepEntry {core capacity k : ℕ} {Q : Type}
    (layout : ReplayVisitLayout core) (slot : Fin 6)
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) :=
  updateFramedReplayRegister tm (layerComparisonQuery (core + 2) capacity k h)
    ((layerFrameLayout (core + 2) capacity).trans (layerAppendEmbedding _))
    (layerSweepEntryCopy (core + 2) capacity (layerSweepEntryRegister layout slot))

open MultiTapeTM in
/-- Write one sweep-entry word from the retained request, leaving all other work tapes,
heads, and input data intact. The ordered last write may replace the request itself. -/
private theorem writeLayerSweepEntry_runBranch {core capacity k : ℕ} {S Q : Type}
    (layout : ReplayVisitLayout core) (slot : Fin 6)
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity)
    (request : LayerSweepRequest) (old : List Bool) (clock space width : ℕ)
    (hquery : ReplayBufferedQuery tm input (encLayerSweepRequest request)
      (request.entryWord (layerSweepEntryWord slot)) clock space)
    (hrequest : (encLayerSweepRequest request).length ≤ width) (hold : old.length ≤ width)
    (hanswer : (request.entryWord (layerSweepEntryWord slot)).length ≤ width) :
    let base := core + 2
    let m := base + 4 + capacity
    let lift := layerAppendEmbedding m
    let query := layerComparisonQuery base capacity k h
    let framing := (layerFrameLayout base capacity).trans lift
    let copy := layerSweepEntryCopy base capacity (layerSweepEntryRegister layout slot)
    let raw := encLayerSweepRequest request
    let answer := request.entryWord (layerSweepEntryWord slot)
    ∀ (cfg : AuxPDA.Cfg (m + 1) Bool Bool S input),
      cfg.tapes.inputPos = 0 → cfg.tapes.output = [] →
      (∀ i : Fin 3, cfg.tapes.workTapes (framing i) =
        (fun z => tapeOfList (![[], raw, []] i) (z - (![1, 0, 0] i : ℤ))) ∧
          cfg.tapes.workTapePos (framing i) = ![1, 0, 0] i) →
      (∀ i : Fin (k + 1), cfg.tapes.workTapes (query i.castSucc) = (fun _ => none) ∧
        cfg.tapes.workTapePos (query i.castSucc) = 0) →
      cfg.tapes.workTapes (copy 0) = tapeOfList old → cfg.tapes.workTapePos (copy 0) = 0 →
      let writer := writeLayerSweepEntry layout slot tm h
      let entry := Sequential.start writer cfg
      let data := { cfg.tapes with
        workTapes := Function.update cfg.tapes.workTapes (copy 0) (tapeOfList answer) }
      let done := ⟨data.withState none, cfg.stack⟩
      writer.HaltsWithin (clock + layerQueryPadding width) entry ∧
        (∃ trace, writer.runBranch entry trace = some done ∧
          ∀ other out, writer.runBranch entry other = some out → out.Halted →
            other = trace ∧ out = done) ∧
        ∀ {radius : ℕ}, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
          ∀ trace out, writer.runBranch entry trace = some out → ∀ i,
            |out.tapes.workTapePos i| ≤
              (radius + space + (m + 1 - (k + 1 + 1)) + layerQueryPadding width : ℕ) := by
  intro base m lift query framing copy raw answer cfg hin hout hframing hblank hword hpos
    writer entry done
  let register := layerSweepEntryRegister layout slot
  have hshared : framing 0 = query (Fin.last (k + 1)) := congrArg lift
    (Fin.ext (layerQueryLayout_prefix_val base capacity k h).symm)
  have hsep (i : Fin (k + 1)) : query i.castSucc ∉ Set.range framing := by
    rintro ⟨j, hj⟩
    exact layerQueryLayout_separate base capacity k h (Fin.last base) i ⟨j, lift.injective hj⟩
  have hreg : copy 0 ∉ Set.range query := by
    change layerSweepEntryCopy base capacity register 0 ∉ Set.range query
    cases register with
    | none =>
      rintro ⟨j, hj⟩
      exact layerAppend_last_notMem m ⟨_, hj⟩
    | some reg =>
      rintro ⟨j, hj⟩
      exact layerQueryLayout_target_outside base capacity k h reg ⟨j, lift.injective hj⟩
  have hsource : copy 1 = query (Fin.last k).castSucc := by
    change layerSweepEntryCopy base capacity register 1 = _
    cases register <;> exact congrArg lift
      (Fin.ext (layerQueryLayout_answer_val base capacity k h).symm)
  have hscratch : copy 2 = framing 2 := by
    change layerSweepEntryCopy base capacity register 2 = _
    cases register <;> rfl
  obtain ⟨ht, ⟨trace, htrace, _⟩, hp⟩ := updateFramedReplayRegister_fromCfg tm query framing copy
    hshared hsep hreg hsource hscratch raw old answer clock space hquery cfg hin hout
    (fun i => (hframing i).1) (fun i => (hframing i).2) hword hpos (fun i => (hblank i).1)
    (fun i => (hblank i).2)
  change raw.length ≤ width at hrequest
  change answer.length ≤ width at hanswer
  have hTime : (6 * raw.length + 15) + clock +
      ((2 + 3 * (old.length + 1) + 1) + (3 * answer.length + 10) +
        replayReplyClearClock answer (delimit raw)) ≤ clock + layerQueryPadding width := by
    simp only [layerQueryPadding, replayReplyClearClock, length_delimit]
    omega
  refine ⟨ht.mono hTime, ⟨trace, htrace, ?_⟩, ?_⟩
  · intro other out ho hh
    have he := runBranch_unique_of_actions_length_le_one writer
      (updateFramedReplayRegister_actions_length_le_one tm query framing copy) ho htrace hh rfl
    exact ⟨he, Option.some.inj ((he ▸ ho).symm.trans htrace)⟩
  · intro radius hrad trace out hr i
    have hi := hp hrad trace out hr i
    change |out.tapes.workTapePos i| ≤ ((max (radius + (6 * raw.length + 15))
      (max 1 radius + (space + (m + 1 - (k + 1 + 1)))) +
      ((2 + 3 * (old.length + 1) + 1) + (3 * answer.length + 10) +
        replayReplyClearClock answer (delimit raw)) : ℕ) : ℤ) at hi
    refine hi.trans (Int.ofNat_le.mpr ?_)
    simp only [layerQueryPadding, replayReplyClearClock, length_delimit]
    omega

open MultiTapeTM in
private noncomputable def closeNativeLayerScan {base capacity k : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) :=
  updatePackedReplayRegister tm (layerComparisonQuery base capacity k h)
    (layerComparisonRegisters base capacity) (layerComparisonCopy base capacity)

open MultiTapeTM in
/-- Run the closing comparison on the actual sweep configuration. The extra tape
contains the expected tally on entry and the tagged weight reply on exit. -/
private theorem NativeLayerScanData.close_runBranch
    {core capacity k : ℕ} {S Q : Type} {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity)
    (expectedCount expectedTotal clock space width : ℕ)
    (hcheck : ReplayBufferedQuery tm input
      (encLayerTallyComparison ⟨r, expectedCount, expectedTotal⟩)
      (LayerTallyComparison.replyWord ⟨r, expectedCount, expectedTotal⟩) clock space)
    (hactual : (encLayerScanRegisters r).length ≤ width)
    (hexpected : (encProd encNat encNat (expectedCount, expectedTotal)).length ≤ width) :
    let base := core + 2
    let m := base + 4 + capacity
    let expected := encProd encNat encNat (expectedCount, expectedTotal)
    let answer := LayerTallyComparison.replyWord ⟨r, expectedCount, expectedTotal⟩
    let live := appendLayerTallyTape cfg expected
    let machine := closeNativeLayerScan (base := base) tm h
    let start := Sequential.start machine live
    let done : AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState machine) input :=
      appendLayerTallyTape ⟨cfg.tapes.withState none, cfg.stack⟩ answer
    machine.HaltsWithin (clock + layerQueryPadding width) start ∧
      (∃ trace, machine.runBranch start trace = some done ∧
        ∀ other out, machine.runBranch start other = some out → out.Halted →
          other = trace ∧ out = done) ∧
      ∀ radius : ℕ, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤
            (radius + space + (m + 1 - (k + 1 + 1)) + layerQueryPadding width : ℕ) := by
  intro base m expected answer live machine start done
  let lift := layerAppendEmbedding m
  let query := layerComparisonQuery base capacity k h
  let regs := layerComparisonRegisters base capacity
  let copy := layerComparisonCopy base capacity
  let frame := layerFrameLayout base capacity
  let actual := encLayerScanRegisters r
  have hregister (i : Fin 3) : regs i.castSucc = lift (frame i) := by
    change Fin.lastCases (motive := fun _ => Fin (m + 1))
      (Fin.last m) (lift ∘ frame) i.castSucc = _
    rw [Fin.lastCases_castSucc]
    rfl
  have hReady : PackedReplayRegistersReady regs live actual expected := by
    obtain ⟨_, hr⟩ := ready.replay
    refine ⟨hr.input_pos, hr.output_nil, ?_, ?_⟩
    · intro i
      change (embed lift cfg.tapes (fun _ => tapeOfList expected) (fun _ => 0)).workTapes
        (regs i) = _
      cases i using Fin.lastCases with
      | last => exact embed_workTapes_of_notMem_range _ _ _ _ (layerAppend_last_notMem m)
      | cast i =>
        rw [hregister i, embed_workTapes_embed]
        fin_cases i
        · simpa [tapeOfList_nil] using (ready.framing 0).1
        · simpa [actual] using (ready.framing 1).1
        · simpa [tapeOfList_nil] using (ready.framing 2).1
    · intro i
      change (embed lift cfg.tapes (fun _ => tapeOfList expected) (fun _ => 0)).workTapePos
        (regs i) = _
      cases i using Fin.lastCases with
      | last => exact embed_workTapePos_of_notMem_range _ _ _ _ (layerAppend_last_notMem m)
      | cast i =>
        rw [hregister i, embed_workTapePos_embed]
        fin_cases i
        · exact (ready.framing 0).2
        · exact (ready.framing 1).2
        · exact (ready.framing 2).2
  let data : Cfg (m + 1) Bool Unit input := { live.tapes.withState (none : Option Unit) with
    workTapes := Function.update live.tapes.workTapes (regs 3) (tapeOfList answer) }
  let stopped : AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState machine) input :=
    ⟨data.withState none, live.stack⟩
  have hdone : stopped = done := by
    refine AuxPDA.Cfg.ext (Cfg.ext rfl rfl ?_ rfl rfl) rfl
    funext i
    change Function.update (embed lift cfg.tapes (fun _ => tapeOfList expected)
      (fun _ => 0)).workTapes (Fin.last m) (tapeOfList answer) i =
        (embed lift (cfg.tapes.withState none) (fun _ => tapeOfList answer)
          (fun _ => 0)).workTapes i
    by_cases hi : i = Fin.last m
    · rw [hi, Function.update_self,
        embed_workTapes_of_notMem_range _ _ _ _ (layerAppend_last_notMem m)]
    · rw [Function.update_of_ne hi]
      have hv : i.val < m := by
        have := i.isLt
        have hn : i.val ≠ m := fun he => hi (Fin.ext he)
        omega
      have he : i = lift ⟨i.val, hv⟩ := Fin.ext rfl
      rw [he, embed_workTapes_embed, embed_workTapes_embed]
      rfl
  have hshared : regs 0 = query (Fin.last (k + 1)) :=
    Fin.ext (layerQueryLayout_prefix_val base capacity k h).symm
  have hsource : copy 1 = query (Fin.last k).castSucc :=
    Fin.ext (layerQueryLayout_answer_val base capacity k h).symm
  have hsep (i : Fin (k + 1)) : query i.castSucc ∉ Set.range regs := by
    rintro ⟨j, he⟩
    cases j using Fin.lastCases with
    | last => exact layerAppend_last_notMem m ⟨_, he.symm⟩
    | cast j =>
      rw [hregister j] at he
      exact layerQueryLayout_separate base capacity k h (Fin.last base) i
        ⟨j, lift.injective he⟩
  have hblank (i : Fin (k + 1)) : live.tapes.workTapes (query i.castSucc) = fun _ => none :=
    (embed_workTapes_embed lift cfg.tapes _ _ _).trans (ready.query_bank h i).1
  have hhead (i : Fin (k + 1)) : live.tapes.workTapePos (query i.castSucc) = 0 :=
    (embed_workTapePos_embed lift cfg.tapes _ _ _).trans (ready.query_bank h i).2
  obtain ⟨hc, ⟨trace, hrun, hall⟩, hprefix⟩ := updatePackedReplayRegister_fromCfg tm query regs copy
    hshared hsep rfl hsource rfl actual expected answer clock space hcheck live hReady hblank hhead
  change machine.HaltsWithin _ start at hc
  change machine.runBranch start trace = some stopped at hrun
  change ∀ other out, machine.runBranch start other = some out → out.Halted →
    other = trace ∧ out = stopped at hall
  rw [hdone] at hrun hall
  have hanswer : answer.length ≤ width :=
    (LayerTallyComparison.reply_length_le ⟨r, expectedCount, expectedTotal⟩).trans hactual
  have bounds (radius : ℕ) := packedLayerUpdate_bounds actual expected answer width clock space
    (m + 1 - (k + 1 + 1)) radius hactual hexpected hanswer
  refine ⟨hc.mono (bounds 0).1, ⟨trace, hrun, hall⟩, ?_⟩
  intro radius hrad indices out hr i
  have hlive := appendLayerTallyTape_abs_workTapePos_le cfg expected hrad
  exact (hprefix radius hlive indices out hr i).trans (Int.ofNat_le.mpr (bounds radius).2)

open MultiTapeTM in
private theorem appendLayerTallyTape_symbol {m : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg m Bool Bool S input) (word : List Bool) (i : Fin m) :
    (appendLayerTallyTape cfg word).tapes.workTapeSymbols (layerAppendEmbedding m i) =
      cfg.tapes.workTapeSymbols i := by
  change (embed (layerAppendEmbedding m) cfg.tapes (fun _ => tapeOfList word)
    (fun _ => 0)).workTapeSymbols (layerAppendEmbedding m i) = _
  simp only [Cfg.workTapeSymbols, embed_workTapes_embed, embed_workTapePos_embed]

open MultiTapeTM in
private theorem appendLayerTallyTape_last {m : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg m Bool Bool S input) (word : List Bool) :
    let out := appendLayerTallyTape cfg word
    out.tapes.workTapes (Fin.last m) = tapeOfList word ∧
      out.tapes.workTapePos (Fin.last m) = 0 := by
  intro out
  let lift := layerAppendEmbedding m
  change (embed lift cfg.tapes (fun _ => tapeOfList word) (fun _ => 0)).workTapes
      (Fin.last m) = _ ∧
    (embed lift cfg.tapes (fun _ => tapeOfList word) (fun _ => 0)).workTapePos
      (Fin.last m) = 0
  exact ⟨embed_workTapes_of_notMem_range _ _ _ _ (layerAppend_last_notMem m),
    embed_workTapePos_of_notMem_range _ _ _ _ (layerAppend_last_notMem m)⟩

open MultiTapeTM in
private theorem appendLayerTallyTape_reply_accepts {m : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg m Bool Bool S input) (tally : LayerTallyComparison) :
    (appendLayerTallyTape cfg (encLayerWeightReply tally.reply)).tapes.workTapeSymbols
      (Fin.last m) = some true ↔ tally.passes = true := by
  have hb := appendLayerTallyTape_last cfg (encLayerWeightReply tally.reply)
  change _ = _ ∧ _ = _ at hb
  rw [Cfg.workTapeSymbols, hb.2, hb.1, tapeOfList_zero]
  cases h : tally.passes <;> simp [LayerTallyComparison.reply, encLayerWeightReply, h]

open MultiTapeTM in
/-- The entry configuration expected after the six request-dependent writes.
The auxiliary stack and output tape are empty at this boundary. -/
private def LayerSweepRequest.initialCfg {core capacity : ℕ} {S : Type}
    (r : LayerSweepRequest) (layout : ReplayVisitLayout core) :
    AuxPDA.Cfg (core + 2 + 4 + capacity + 1) Bool Bool S input :=
  appendLayerTallyTape
    (initialNativeLayerScan layout r.limit r.level r.target r.seed)
    (r.entryWord .expectedTally)

open MultiTapeTM in
/-- The native entry queries compute exactly the words on the six initialized tapes. -/
private theorem LayerSweepRequest.initialCfg_words
    {core capacity : ℕ} {S : Type} (r : LayerSweepRequest) (layout : ReplayVisitLayout core) :
    let cfg := r.initialCfg (input := input) (capacity := capacity) (S := S) layout
    let destination (slot : Fin 6) :=
      layerSweepEntryCopy (core + 2) capacity (layerSweepEntryRegister layout slot) 0
    ∀ slot, cfg.tapes.workTapes (destination slot) =
      tapeOfList (r.entryWord (layerSweepEntryWord slot)) := by
  intro cfg destination slot
  let m := core + 2 + 4 + capacity
  let lift := layerAppendEmbedding m
  let keep := (layerReplayTapes core capacity).trans lift
  let c := initialReplayCfg (input := input) (S := S) layout r.limit r.seed
  let scan := initialNativeLayerScan (input := input) (capacity := capacity) (S := S)
    layout r.limit r.level r.target r.seed
  let base := core + 2
  let cursor := layerFrameLayout base capacity 1
  let guard := layerRegisterStoreLayout base capacity (layerScanFlag (core := core)).castSucc 0
  let words (i : Fin m) :=
    if i = cursor then r.entryWord .cursor else if i = guard then r.entryWord .guard else []
  have hguard : guard ≠ cursor := by
    intro he
    have hv := congrArg Fin.val he
    change core = core + 2 at hv
    omega
  have hcore (i : Fin core) : cfg.tapes.workTapes (keep i) = c.tapes.workTapes i :=
    (embed_workTapes_embed lift scan.tapes _ _ _).trans
      (embed_workTapes_embed (layerReplayTapes core capacity) c.tapes _ _ _)
  have hextra {i : Fin m} (hi : core ≤ i.val) :
      cfg.tapes.workTapes (lift i) = tapeOfList (words i) := by
    have ho : i ∉ Set.range (layerReplayTapes core capacity) := by
      rintro ⟨j, rfl⟩
      exact (Nat.not_le_of_lt j.isLt) hi
    exact (embed_workTapes_embed lift scan.tapes _ _ _).trans
      (embed_workTapes_of_notMem_range _ _ _ _ ho)
  have hb := initialReplayCfg_ready (input := input) (S := S) layout r.limit r.seed
  fin_cases slot
  · change cfg.tapes.workTapes (keep layout.gate.frame) = tapeOfList (r.entryWord .mark)
    refine (hcore _).trans ?_
    simp [c, initialReplayCfg, LayerSweepRequest.entryWord]
  · change cfg.tapes.workTapes (keep layout.gate.guess) = tapeOfList (r.entryWord .mark)
    refine (hcore _).trans ?_
    simp [c, initialReplayCfg, LayerSweepRequest.entryWord]
  · exact (hcore _).trans hb.weight_word
  · change cfg.tapes.workTapes (lift guard) = tapeOfList (r.entryWord .guard)
    rw [hextra (show core ≤ guard.val from le_rfl)]
    simp only [words, ite_eq_right hguard, ite_true]
  · exact embed_workTapes_of_notMem_range _ _ _ _ (layerAppend_last_notMem m)
  · change cfg.tapes.workTapes (lift cursor) = tapeOfList (r.entryWord .cursor)
    rw [hextra (show core ≤ cursor.val by change core ≤ core + 2; omega)]
    simp [words]

private theorem layerSweepEntry_destination_injective {core capacity : ℕ}
    (layout : ReplayVisitLayout core) :
    Function.Injective (layerSweepEntryDestination layout capacity) := by
  let indices := [layout.gate.frame.val, layout.gate.guess.val, layout.weight.val,
    core, core + 2 + 4 + capacity, core + 2]
  have hn := layout.registers_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
  obtain ⟨hf, hg, _⟩ := hn
  have hfg : layout.gate.frame.val ≠ layout.gate.guess.val := fun h => hf (Or.inl (Fin.ext h))
  have hfw : layout.gate.frame.val ≠ layout.weight.val :=
    fun h => hf (Or.inr (Or.inr (Fin.ext h)))
  have hgw : layout.gate.guess.val ≠ layout.weight.val := fun h => hg (Or.inr (Fin.ext h))
  have hfLt := layout.gate.frame.isLt
  have hgLt := layout.gate.guess.isLt
  have hwLt := layout.weight.isLt
  have hd : indices.Nodup := by
    simp [indices, List.nodup_cons]
    omega
  have hget (slot : Fin 6) :
      (layerSweepEntryCopy (core + 2) capacity (layerSweepEntryRegister layout slot) 0).val =
        indices[slot.val]'slot.isLt := by
    fin_cases slot <;> rfl
  intro i j he
  exact Fin.ext (hd.getElem_inj_iff.mp
    ((hget i).symm.trans ((congrArg Fin.val he).trans (hget j))))

private theorem layerSweepEntry_outsideBank {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (tape : Fin (core + 2 + 4 + capacity + 1))
    (hlo : core + 2 < tape.val) (hhi : tape.val < core + 2 + 4 + capacity) :
    tape ∉ Set.range (layerSweepEntryDestination layout capacity) := by
  rintro ⟨slot, he⟩
  have hv := congrArg Fin.val he
  fin_cases slot
  · change layout.gate.frame.val = tape.val at hv
    have := layout.gate.frame.isLt
    omega
  · change layout.gate.guess.val = tape.val at hv
    have := layout.gate.guess.isLt
    omega
  · change layout.weight.val = tape.val at hv
    have := layout.weight.isLt
    omega
  · change core = tape.val at hv
    omega
  · change core + 2 + 4 + capacity = tape.val at hv
    omega
  · change core + 2 = tape.val at hv
    omega

open MultiTapeTM in
/-- The configuration after a prefix of the entry writes. Unwritten destinations still
hold their incoming words. Scratch tapes and heads already have their entry origins. -/
private noncomputable def LayerSweepRequest.loadingCfg
    {core capacity : ℕ} (r : LayerSweepRequest) (layout : ReplayVisitLayout core)
    (incoming : Fin 6 → List Bool) (written : ℕ) :
    AuxPDA.Cfg (core + 2 + 4 + capacity + 1) Bool Bool Unit input := by
  classical
  let ready := r.initialCfg (input := input) (capacity := capacity) (S := Unit) layout
  let words (tape : Fin (core + 2 + 4 + capacity + 1)) :=
    if h : ∃ slot, layerSweepEntryDestination layout capacity slot = tape ∧ written ≤ slot.val
    then tapeOfList (incoming h.choose) else ready.tapes.workTapes tape
  exact { ready with tapes := { ready.tapes with workTapes := words } }

open MultiTapeTM in
private theorem LayerSweepRequest.loadingCfg_pending
    {core capacity : ℕ} (r : LayerSweepRequest) (layout : ReplayVisitLayout core)
    (incoming : Fin 6 → List Bool) {written : ℕ} (slot : Fin 6) (h : written ≤ slot.val) :
    (r.loadingCfg (input := input) layout incoming written).tapes.workTapes
      (layerSweepEntryDestination layout capacity slot) = tapeOfList (incoming slot) := by
  classical
  let dest := layerSweepEntryDestination layout capacity
  have hex : ∃ j, dest j = dest slot ∧ written ≤ j.val := ⟨slot, rfl, h⟩
  change (if hx : ∃ j, dest j = dest slot ∧ written ≤ j.val
    then tapeOfList (incoming hx.choose) else _) = _
  rw [dite_eq_left hex]
  exact congrArg (fun i => tapeOfList (incoming i))
    (layerSweepEntry_destination_injective layout hex.choose_spec.1)

open MultiTapeTM in
private theorem LayerSweepRequest.loadingCfg_preserves
    {core capacity : ℕ} (r : LayerSweepRequest) (layout : ReplayVisitLayout core)
    (incoming : Fin 6 → List Bool) (written : ℕ)
    (tape : Fin (core + 2 + 4 + capacity + 1))
    (ht : tape ∉ Set.range (layerSweepEntryDestination layout capacity)) :
    (r.loadingCfg (input := input) layout incoming written).tapes.workTapes tape =
      (r.initialCfg (input := input) (S := Unit) layout).tapes.workTapes tape := by
  classical
  change (if h : ∃ j, layerSweepEntryDestination layout capacity j = tape ∧ written ≤ j.val
    then _ else _) = _
  exact dite_eq_right (fun ⟨j, he, _⟩ => ht ⟨j, he⟩)

/-- A replay tape outside the reusable entry slots carries neither candidate nor weight data. -/
private theorem layerSweepEntryDestination_offReplay {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (i : Fin core)
    (ht : layerAppendEmbedding _ (layerReplayTapes core capacity i) ∉
      Set.range (layerSweepEntryDestination layout capacity)) :
    i ≠ layout.gate.frame ∧ i ≠ layout.gate.guess ∧ i ≠ layout.weight := by
  let lift := layerAppendEmbedding (core + 2 + 4 + capacity)
  let keep := layerReplayTapes core capacity
  exact ⟨fun h => ht ⟨0, congrArg (lift ∘ keep) h.symm⟩,
    fun h => ht ⟨1, congrArg (lift ∘ keep) h.symm⟩,
    fun h => ht ⟨2, congrArg (lift ∘ keep) h.symm⟩⟩

/-- Neither the cursor nor the visit flag lies outside the reusable entry slots. -/
private theorem layerSweepEntryDestination_offScan {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (i : Fin (core + 2 + 4 + capacity))
    (ht : layerAppendEmbedding _ i ∉ Set.range (layerSweepEntryDestination layout capacity)) :
    i ≠ layerFrameLayout (core + 2) capacity 1 ∧
    i ≠ layerRegisterStoreLayout (core + 2) capacity
      (layerScanFlag (core := core)).castSucc 0 :=
  ⟨fun h => ht ⟨5, congrArg (layerAppendEmbedding _) h.symm⟩,
    fun h => ht ⟨3, congrArg (layerAppendEmbedding _) h.symm⟩⟩

open MultiTapeTM in
/-- Before the first write, the caller's six words and the fixed tape layout determine
the entire configuration. The request parameters enter the machine only as tape data. -/
private theorem LayerSweepRequest.loadingCfg_entry_eq {core capacity : ℕ}
    (r s : LayerSweepRequest) (layout : ReplayVisitLayout core) (incoming : Fin 6 → List Bool) :
    r.loadingCfg (input := input) (capacity := capacity) layout incoming 0 =
      s.loadingCfg layout incoming 0 := by
  let m := core + 2 + 4 + capacity
  let lift := layerAppendEmbedding m
  let keep := layerReplayTapes core capacity
  let dest := layerSweepEntryDestination layout capacity
  refine AuxPDA.Cfg.ext (Cfg.ext rfl rfl (funext fun tape => ?_) rfl rfl) rfl
  by_cases ht : tape ∈ Set.range dest
  · obtain ⟨slot, rfl⟩ := ht
    exact (r.loadingCfg_pending layout incoming slot (Nat.zero_le _)).trans
      (s.loadingCfg_pending layout incoming slot (Nat.zero_le _)).symm
  rw [r.loadingCfg_preserves layout incoming 0 tape ht,
    s.loadingCfg_preserves layout incoming 0 tape ht]
  cases tape using Fin.lastCases with
  | last => exact (ht ⟨4, rfl⟩).elim
  | cast j =>
    change (r.initialCfg layout).tapes.workTapes (lift j) =
      (s.initialCfg layout).tapes.workTapes (lift j)
    have hLift (q : LayerSweepRequest) :
        (q.initialCfg (input := input) (capacity := capacity) (S := Unit) layout).tapes.workTapes
          (lift j) =
        (initialNativeLayerScan (input := input) (capacity := capacity) (S := Unit) layout
          q.limit q.level q.target q.seed).tapes.workTapes j :=
      embed_workTapes_embed lift _ _ _ _
    rw [hLift r, hLift s]
    by_cases hj : j ∈ Set.range keep
    · obtain ⟨i, rfl⟩ := hj
      obtain ⟨hf, hg, hw⟩ := layerSweepEntryDestination_offReplay layout i ht
      change (embed keep _ _ _).workTapes (keep i) = (embed keep _ _ _).workTapes (keep i)
      rw [embed_workTapes_embed, embed_workTapes_embed]
      simp only [initialReplayCfg, hf, hg, hw, or_self, ite_false]
    · obtain ⟨hc, hg⟩ := layerSweepEntryDestination_offScan layout j ht
      change (embed keep _ _ _).workTapes j = (embed keep _ _ _).workTapes j
      rw [embed_workTapes_of_notMem_range _ _ _ _ hj, embed_workTapes_of_notMem_range _ _ _ _ hj]
      simp only [ite_eq_right hc, ite_eq_right hg]

/-- The loading layout uses a fixed seed and tally until the incoming words are installed. -/
private def layerSweepEntryRequest : LayerSweepRequest := ⟨0, 0, 0, [], 0, 0⟩

private abbrev layerSweepEntryReplay {core : ℕ} (layout : ReplayVisitLayout core) :
    AuxPDA.Cfg core Bool Bool Unit input :=
  initialReplayCfg layout layerSweepEntryRequest.limit layerSweepEntryRequest.seed

private abbrev layerSweepEntryScan {core capacity : ℕ} (layout : ReplayVisitLayout core) :
    AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool Unit input :=
  initialNativeLayerScan layout layerSweepEntryRequest.limit layerSweepEntryRequest.level
    layerSweepEntryRequest.target layerSweepEntryRequest.seed

/-- The caller supplies the words on the reusable registers. The other tapes and
head positions are fixed by the entry layout. -/
private noncomputable def layerSweepLoadEntry {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (incoming : Fin 6 → List Bool) :
    AuxPDA.Cfg (core + 2 + 4 + capacity + 1) Bool Bool Unit input :=
  layerSweepEntryRequest.loadingCfg layout incoming 0

open MultiTapeTM in
private theorem layerSweepLoadEntry_word {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (words : Fin 6 → List Bool) (slot : Fin 6) :
    (layerSweepLoadEntry (input := input) layout words).tapes.workTapes
      (layerSweepEntryDestination layout capacity slot) = tapeOfList (words slot) :=
  layerSweepEntryRequest.loadingCfg_pending layout words slot (Nat.zero_le _)

open MultiTapeTM in
private theorem layerSweepLoadEntry_nonSlotWord {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (words : Fin 6 → List Bool)
    (tape : Fin (core + 2 + 4 + capacity + 1))
    (ht : tape ∉ Set.range (layerSweepEntryDestination layout capacity)) :
    (layerSweepLoadEntry (input := input) layout words).tapes.workTapes tape =
      (layerSweepEntryRequest.initialCfg (input := input)
        (S := Unit) layout).tapes.workTapes tape :=
  layerSweepEntryRequest.loadingCfg_preserves layout words 0 tape ht



open MultiTapeTM in
private theorem LayerSweepRequest.loadingCfg_step
    {core capacity : ℕ} {S : Type} (r : LayerSweepRequest) (layout : ReplayVisitLayout core)
    (incoming : Fin 6 → List Bool) (slot : Fin 6) :
    let dest := layerSweepEntryDestination layout capacity
    let prev := r.loadingCfg (input := input) (capacity := capacity) layout incoming slot.val
    let next := r.loadingCfg (input := input) (capacity := capacity) layout incoming (slot.val + 1)
    let written := { prev.tapes with
      workTapes := Function.update prev.tapes.workTapes (dest slot)
        (tapeOfList (r.entryWord (layerSweepEntryWord slot))) }
    (⟨next.tapes.withState none, next.stack⟩ : AuxPDA.Cfg _ Bool Bool S input) =
      ⟨written.withState none, prev.stack⟩ := by
  classical
  intro dest prev next written
  refine AuxPDA.Cfg.ext (Cfg.ext rfl rfl (funext fun tape => ?_) rfl rfl) rfl
  change next.tapes.workTapes tape = Function.update prev.tapes.workTapes
    (dest slot) (tapeOfList (r.entryWord (layerSweepEntryWord slot))) tape
  let lookup (n : ℕ) := ∃ j, dest j = tape ∧ n ≤ j.val
  let ready := r.initialCfg (input := input) (capacity := capacity) (S := Unit) layout
  have hnext : next.tapes.workTapes tape =
      if h : lookup (slot.val + 1) then tapeOfList (incoming h.choose)
      else ready.tapes.workTapes tape := rfl
  have hprev : prev.tapes.workTapes tape =
      if h : lookup slot.val then tapeOfList (incoming h.choose)
      else ready.tapes.workTapes tape := rfl
  rw [hnext]
  by_cases hTape : tape = dest slot
  · have hnone : ¬ lookup (slot.val + 1) := by
      rintro ⟨j, he, hj⟩
      have heq := layerSweepEntry_destination_injective layout (he.trans hTape)
      exact (Nat.not_succ_le_self _) (heq ▸ hj)
    rw [dite_eq_right hnone, hTape, Function.update_self]
    exact r.initialCfg_words layout slot
  · rw [Function.update_of_ne hTape, hprev]
    by_cases hn : lookup (slot.val + 1)
    · have ho : lookup slot.val :=
        ⟨hn.choose, hn.choose_spec.1, Nat.le_of_succ_le hn.choose_spec.2⟩
      rw [dite_eq_left hn, dite_eq_left ho]
      exact congrArg (fun j => tapeOfList (incoming j))
        (layerSweepEntry_destination_injective layout
          (hn.choose_spec.1.trans ho.choose_spec.1.symm))
    · have ho : ¬ lookup slot.val := by
        rintro ⟨j, he, hj⟩
        have hne : j.val ≠ slot.val := fun hv => hTape (he.symm.trans (congrArg dest (Fin.ext hv)))
        exact hn ⟨j, he, by omega⟩
      rw [dite_eq_right hn, dite_eq_right ho]

open MultiTapeTM in
private theorem LayerSweepRequest.loadingCfg_done
    {core capacity : ℕ} (r : LayerSweepRequest) (layout : ReplayVisitLayout core)
    (incoming : Fin 6 → List Bool) :
    r.loadingCfg (input := input) (capacity := capacity) layout incoming 6 =
      r.initialCfg (S := Unit) layout := by
  classical
  refine AuxPDA.Cfg.ext (Cfg.ext rfl rfl (funext fun tape => ?_) rfl rfl) rfl
  change (if h : ∃ j, layerSweepEntryDestination layout capacity j = tape ∧ 6 ≤ j.val
    then _ else _) = _
  exact dite_eq_right (fun ⟨j, _, hj⟩ => (Nat.not_le_of_lt j.isLt) hj)

open MultiTapeTM in
/-- Execute finitely many counting AuxPDA phases in increasing index order. -/
private noncomputable def sequenceAuxPhases {m : ℕ} :
    (n : ℕ) → (Fin n → Σ Q : Type, CountingAuxPDA m Bool Bool Q) →
      Σ Q : Type, CountingAuxPDA m Bool Bool Q
  | 0, _ => ⟨Unit, ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (nop m Bool))⟩
  | n + 1, phase =>
    let prefixPhase := sequenceAuxPhases n (fun i => phase i.castSucc)
    let lastPhase := phase (Fin.last n)
    ⟨_, prefixPhase.2.seq lastPhase.2⟩

private theorem sequenceAuxPhases_finite {m n : ℕ}
    (phase : Fin n → Σ Q : Type, CountingAuxPDA m Bool Bool Q)
    (hphase : ∀ slot, Finite (phase slot).1) : Finite (sequenceAuxPhases n phase).1 := by
  induction n with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ n ih =>
    let F := sequenceAuxPhases n (fun i => phase i.castSucc)
    let _ : Finite F.1 := ih _ (fun i => hphase i.castSucc)
    let _ : Finite (phase (Fin.last n)).1 := hphase _
    change Finite (F.1 ⊕ (phase (Fin.last n)).1)
    infer_instance

open MultiTapeTM in
/-- Fixed deterministic phases preserve their entry data at each handoff. Their clocks
add, and a common bound on work heads in each phase also bounds the sequence. -/
private theorem sequenceAuxPhases_correct {m n : ℕ}
    (phase : Fin n → Σ Q : Type, CountingAuxPDA m Bool Bool Q)
    (cfg : Fin (n + 1) → AuxPDA.Cfg m Bool Bool Unit input) (clock radius : ℕ)
    (hstart : ∀ j i, |(cfg j).tapes.workTapePos i| ≤ (radius : ℤ))
    (hdet : ∀ j (c : AuxPDA.Cfg m Bool Bool (phase j).1 input),
      ((phase j).2.actions c).length ≤ 1)
    (hclock : ∀ j, (phase j).2.HaltsWithin clock (Sequential.start (phase j).2 (cfg j.castSucc)))
    (htrace : ∀ j, ∃ trace, (phase j).2.runBranch (Sequential.start (phase j).2 (cfg j.castSucc))
      trace = some ⟨(cfg j.succ).tapes.withState none, (cfg j.succ).stack⟩)
    (hprefix : ∀ j trace c,
      (phase j).2.runBranch (Sequential.start (phase j).2 (cfg j.castSucc)) trace = some c →
      ∀ i, |c.tapes.workTapePos i| ≤ (radius : ℤ)) :
    let chain := sequenceAuxPhases n phase
    let entry := Sequential.start chain.2 (cfg 0)
    (∀ c : AuxPDA.Cfg m Bool Bool chain.1 input, (chain.2.actions c).length ≤ 1) ∧
      chain.2.HaltsWithin (n * clock + 1) entry ∧
      (∃ trace, chain.2.runBranch entry trace =
        some ⟨(cfg (Fin.last n)).tapes.withState none, (cfg (Fin.last n)).stack⟩) ∧
      ∀ trace c, chain.2.runBranch entry trace = some c →
        ∀ i, |c.tapes.workTapePos i| ≤ ((radius + 1 : ℕ) : ℤ) := by
  induction n with
  | zero =>
    simp only [sequenceAuxPhases]
    let idle := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic (nop m Bool))
    have hIdle := layerContinuationCase_rejected idle (cfg 0)
    change idle.HaltsWithin 1 (Sequential.start idle (cfg 0)) ∧ _ at hIdle
    obtain ⟨ht, trace, hr, _⟩ := hIdle
    have hd := ofDeterministic_actions_length_le_one (input := input) (Stack := Bool) (nop m Bool)
    refine ⟨hd, by simpa only [Nat.zero_mul, Nat.zero_add] using ht, ⟨trace, hr⟩, ?_⟩
    intro other out ho i
    exact abs_workTapePos_le_of_length_le ho (hstart 0) (ht.length_le ho) i
  | succ n ih =>
    simp only [sequenceAuxPhases]
    let past (j : Fin n) := phase j.castSucc
    let data (j : Fin (n + 1)) := cfg j.castSucc
    let first := sequenceAuxPhases n past
    let last := phase (Fin.last n)
    let mid : AuxPDA.Cfg m Bool Bool first.1 input :=
      ⟨(data (Fin.last n)).tapes.withState none, (data (Fin.last n)).stack⟩
    have hclock' (j : Fin n) :
        (past j).2.HaltsWithin clock (Sequential.start (past j).2 (data j.castSucc)) :=
      hclock j.castSucc
    have htrace' (j : Fin n) :
        ∃ trace, (past j).2.runBranch (Sequential.start (past j).2 (data j.castSucc)) trace =
          some ⟨(data j.succ).tapes.withState none, (data j.succ).stack⟩ :=
      htrace j.castSucc
    obtain ⟨hd, ht, ⟨before, hr⟩, hp⟩ := ih past data
      (fun j => hstart j.castSucc) (fun j => hdet j.castSucc) hclock' htrace'
      (fun j => hprefix j.castSucc)
    change first.2.runBranch (Sequential.start first.2 (cfg 0)) before = some mid at hr
    have hmid : mid.Halted := rfl
    have hlastClock : last.2.HaltsWithin clock (Sequential.start last.2 mid) :=
      hclock (Fin.last n)
    obtain ⟨after, ha⟩ := htrace (Fin.last n)
    let final : AuxPDA.Cfg m Bool Bool last.1 input :=
      ⟨(cfg (Fin.last (n + 1))).tapes.withState none, (cfg (Fin.last (n + 1))).stack⟩
    change last.2.runBranch (Sequential.start last.2 mid) after = some final at ha
    have hentry : Sequential.start (first.2.seq last.2) (cfg 0) =
        Sequential.left last.2 (Sequential.start first.2 (cfg 0)) := by
      exact Sequential.start_seq first.2 last.2 _
    have hfinish : Sequential.right (First := first.1) final =
        ⟨(cfg (Fin.last (n + 1))).tapes.withState none, (cfg (Fin.last (n + 1))).stack⟩ := rfl
    have hdone (indices out) (hu : first.2.runBranch (Sequential.start first.2 (cfg 0))
        indices = some out) (hf : out.Halted) : out = mid := by
      have he := runBranch_unique_of_actions_length_le_one first.2 hd hu hr hf hmid
      rw [he] at hu
      exact Option.some.inj (hu.symm.trans hr)
    change (∀ c, ((first.2.seq last.2).actions c).length ≤ 1) ∧ _
    refine ⟨seq_actions_length_le_one first.2 last.2 hd (hdet (Fin.last n)), ?_, ?_, ?_⟩
    · rw [hentry, Nat.succ_mul, Nat.add_right_comm _ clock 1]
      exact Sequential.haltsWithin_left_of_deterministic_first first.2 last.2 hd ht hr hmid
        hlastClock
    · rw [hentry]
      exact ⟨before ++ after, hfinish ▸ Sequential.runBranch_append first.2 last.2 hr hmid ha⟩
    · intro trace c hc
      rw [hentry] at hc
      exact Sequential.runBranch_workTapePos first.2 last.2 (Sequential.start first.2 (cfg 0))
        (fun heads => ∀ i, |heads i| ≤ ((radius + 1 : ℕ) : ℤ))
        (fun indices out ho => hp indices out ho)
        (fun indices out hu hf after done hd' i => by
          obtain rfl := hdone indices out hu hf
          exact (hprefix (Fin.last n) after done hd' i).trans
            (Int.ofNat_le.mpr (Nat.le_succ _))) hc

open MultiTapeTM in
private theorem LayerSweepRequest.initialCfg_targetHead
    {core capacity : ℕ} (r : LayerSweepRequest) (layout : ReplayVisitLayout core) (slot : Fin 6) :
    (r.initialCfg (input := input) (S := Unit) layout).tapes.workTapePos
      (layerSweepEntryDestination layout capacity slot) = 0 := by
  let m := core + 2 + 4 + capacity
  let lift := layerAppendEmbedding m
  let keep := layerReplayTapes core capacity
  let c := initialReplayCfg (input := input) (S := Unit) layout r.limit r.seed
  let scan := initialNativeLayerScan (input := input) (capacity := capacity) (S := Unit)
    layout r.limit r.level r.target r.seed
  let out := r.initialCfg (input := input) (capacity := capacity) (S := Unit) layout
  let fr := layerFrameLayout (core + 2) capacity
  let guard := layerRegisterStoreLayout (core + 2) capacity layerScanFlag.castSucc 0
  have hb := initialReplayCfg_ready (input := input) (S := Unit) layout r.limit r.seed
  have hcore (i : Fin core) : out.tapes.workTapePos (lift (keep i)) = c.tapes.workTapePos i :=
    (embed_workTapePos_embed lift scan.tapes _ _ _).trans
      (embed_workTapePos_embed keep c.tapes _ _ _)
  have houter (i : Fin m) (hi : core ≤ i.val) : out.tapes.workTapePos (lift i) =
      if i = fr 0 then 1 else 0 := by
    have hs : i ∉ Set.range keep := by
      rintro ⟨j, rfl⟩
      exact (Nat.not_le_of_lt j.isLt) hi
    exact (embed_workTapePos_embed lift scan.tapes _ _ _).trans
      (embed_workTapePos_of_notMem_range _ _ _ _ hs)
  fin_cases slot
  · exact (hcore _).trans hb.frame_pos
  · exact (hcore _).trans hb.guess_pos
  · exact (hcore _).trans hb.weight_pos
  · have hs : guard ≠ fr 0 := by
      intro he
      have hv := congrArg Fin.val he
      change core = core + 2 + 2 at hv
      omega
    exact (houter guard le_rfl).trans (ite_eq_right hs)
  · exact (appendLayerTallyTape_last scan (r.entryWord .expectedTally)).2
  · exact (houter (fr 1) (by change core ≤ core + 2; omega)).trans
      (ite_eq_right (fr.injective.ne (by decide : (1 : Fin 3) ≠ 0)))

open MultiTapeTM in
private theorem layerSweepLoadEntry_head {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (words : Fin 6 → List Bool) (slot : Fin 6) :
    (layerSweepLoadEntry (input := input) layout words).tapes.workTapePos
      (layerSweepEntryDestination layout capacity slot) = 0 :=
  layerSweepEntryRequest.initialCfg_targetHead layout slot

open MultiTapeTM in
private structure LayerSweepEntryQuery (capacity : ℕ) where
  work : ℕ
  Control : Type
  machine : MultiTapeTM (work + 1) Bool Control
  fits : work ≤ capacity
  finite : Finite Control

open MultiTapeTM in
/-- Synthesize the six deterministic entry queries with one polynomial clock and common
logarithmic input, output, and work-space bounds. -/
private theorem exists_layerSweepEntryQueries {A : Type} (encA : A ↪ List Bool) (factor : ℕ) :
    ∃ (capacity : ℕ) (query : Fin 6 → LayerSweepEntryQuery capacity)
      (clock : ℕ → ℕ) (spaceFactor outputFactor : ℕ),
      Cslib.PolynomiallyBounded clock ∧
      ∀ (r : LayerSweepRequest) a,
        (encLayerSweepRequest r).length ≤ factor * ((encA a).length.log2 + 1) →
        ∀ slot : Fin 6,
          ReplayBufferedQuery (query slot).machine (encA a) (encLayerSweepRequest r)
            (r.entryWord (layerSweepEntryWord slot)) (clock (encA a).length)
            (spaceFactor * ((encA a).length.log2 + 1)) ∧
          (r.entryWord (layerSweepEntryWord slot)).length ≤
            outputFactor * ((encA a).length.log2 + 1) := by
  have h (slot : Fin 6) := exists_layerSweepEntryQuery encA (layerSweepEntryWord slot) factor
  choose work Q finite tm B degree W O run using h
  have hle (f : Fin 6 → ℕ) (slot : Fin 6) : f slot ≤ ∑ i, f i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (f i)) (Finset.mem_univ slot)
  let capacity := ∑ slot, work slot
  let query (slot : Fin 6) : LayerSweepEntryQuery capacity :=
    ⟨work slot, Q slot, tm slot, hle work slot, finite slot⟩
  let B' := ∑ slot, B slot
  let degree' := ∑ slot, degree slot
  let clock (n : ℕ) := B' * (n + 1) ^ degree'
  let spaceFactor := ∑ slot, W slot
  let outputFactor := ∑ slot, O slot
  have hclock : Cslib.PolynomiallyBounded clock :=
    (Cslib.PolynomiallyBounded.const B').mul
      ((Cslib.PolynomiallyBounded.id.add (Cslib.PolynomiallyBounded.const 1)).pow degree')
  refine ⟨capacity, query, clock, spaceFactor, outputFactor, hclock, ?_⟩
  intro r a hr slot
  obtain ⟨hc, ho⟩ := run slot r a hr
  refine ⟨hc.mono ?_ (Nat.mul_le_mul_right _ (hle W slot)),
    ho.trans (Nat.mul_le_mul_right _ (hle O slot))⟩
  exact Nat.mul_le_mul (hle B slot)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (hle degree slot))

open MultiTapeTM in
/-- Write the marks, replay weight, guard, expected tally, and final cursor from the
same stored layer request, in that order. -/
private noncomputable def loadNativeLayerSweep {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (query : Fin 6 → LayerSweepEntryQuery capacity) :=
  sequenceAuxPhases 6 fun slot =>
    ⟨_, writeLayerSweepEntry layout slot (query slot).machine (query slot).fits⟩

open MultiTapeTM in
private theorem loadNativeLayerSweep_finite {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (query : Fin 6 → LayerSweepEntryQuery capacity) :
    Finite (loadNativeLayerSweep layout query).1 := by
  apply sequenceAuxPhases_finite
  intro slot
  let _ : Finite (query slot).Control := (query slot).finite
  change Finite (layerMachineState
    (writeLayerSweepEntry layout slot (query slot).machine (query slot).fits))
  dsimp only [writeLayerSweepEntry, updateFramedReplayRegister, frameReplayQuery, layerMachineState]
  infer_instance

open MultiTapeTM in
/-- Starting on normalized scratch tapes, all six writes have one complete trace to
the canonical sweep entry. The query reads the same request through the last write. -/
private theorem loadNativeLayerSweep_correct {core capacity : ℕ}
    {D : LayeredSemiUnboundedCircuit (Fin N)} {level : ℕ}
    (layout : ReplayVisitLayout core) (target : LayerGate D level)
    (query : Fin 6 → LayerSweepEntryQuery capacity)
    (seed : List Bool) (expectedCount expectedTotal : ℕ)
    (incoming : Fin 6 → List Bool) (clock space width radius : ℕ) :
    let m := core + 2 + 4 + capacity
    let request : LayerSweepRequest :=
      ⟨N, level, target.val.val, seed, expectedCount, expectedTotal⟩
    let prepared := request.initialCfg (input := input) (capacity := capacity) (S := Unit) layout
    incoming 5 = encLayerSweepRequest request →
    (encLayerSweepRequest request).length ≤ width →
    (∀ slot, (incoming slot).length ≤ width) →
    (∀ slot, (request.entryWord (layerSweepEntryWord slot)).length ≤ width) →
    (∀ i, |prepared.tapes.workTapePos i| ≤ (radius : ℤ)) →
    (∀ slot, ReplayBufferedQuery (query slot).machine input (encLayerSweepRequest request)
      (request.entryWord (layerSweepEntryWord slot)) clock space) →
    let loader := loadNativeLayerSweep layout query
    let entry := Sequential.start loader.2 (request.loadingCfg layout incoming 0)
    (∀ c : AuxPDA.Cfg (m + 1) Bool Bool loader.1 input, (loader.2.actions c).length ≤ 1) ∧
      loader.2.HaltsWithin (6 * (clock + layerQueryPadding width) + 1) entry ∧
      (∃ trace, loader.2.runBranch entry trace =
        some ⟨prepared.tapes.withState none, prepared.stack⟩) ∧
      ∀ trace c, loader.2.runBranch entry trace = some c →
        ∀ i, |c.tapes.workTapePos i| ≤
          ((radius + space + (m + 1) + layerQueryPadding width + 1 : ℕ) : ℤ) := by
  intro m request prepared hreq hw hold hanswer hpos hquery loader entry
  let lift := layerAppendEmbedding m
  let fr := layerFrameLayout (core + 2) capacity
  let baseCfg := initialNativeLayerScan (input := input) (capacity := capacity) (S := Unit)
    layout N level target.val.val seed
  let cfg (i : Fin 7) := request.loadingCfg (input := input) (capacity := capacity)
    layout incoming i.val
  let data (slot : Fin 6) := cfg slot.castSucc
  let writer (slot : Fin 6) :=
    writeLayerSweepEntry layout slot (query slot).machine (query slot).fits
  let radius' := radius + space + (m + 1) + layerQueryPadding width
  have hbase := (initialNativeLayerScan_ready (input := input) (capacity := capacity) (S := Unit)
    layout target seed 0).tapes
  have hwork (slot : Fin 6) (i : Fin m) (hi : core + 2 < i.val) :
      (data slot).tapes.workTapes (lift i) = baseCfg.tapes.workTapes i := by
    have he := request.loadingCfg_preserves (input := input) layout incoming slot.val (lift i)
      (layerSweepEntry_outsideBank layout (lift i) hi i.isLt)
    exact he.trans (embed_workTapes_embed lift baseCfg.tapes _ _ _)
  have hheads (slot : Fin 6) (i : Fin m) :
      (data slot).tapes.workTapePos (lift i) = baseCfg.tapes.workTapePos i := by
    change (embed lift baseCfg.tapes (fun _ => tapeOfList (request.entryWord .expectedTally))
      (fun _ => 0)).workTapePos (lift i) = _
    exact embed_workTapePos_embed lift baseCfg.tapes _ _ i
  have hframe (slot : Fin 6) (i : Fin 3) :
      (data slot).tapes.workTapes (lift (fr i)) =
        (fun z => tapeOfList (![[], encLayerSweepRequest request, []] i)
          (z - (![1, 0, 0] i : ℤ))) ∧
        (data slot).tapes.workTapePos (lift (fr i)) = ![1, 0, 0] i := by
    refine ⟨?_, (hheads slot (fr i)).trans (hbase.framing i).2⟩
    fin_cases i
    · exact (hwork slot (fr 0) (by change core + 2 < core + 2 + 2; omega)).trans
        (hbase.framing 0).1
    · have ho := request.loadingCfg_pending (input := input) (capacity := capacity)
        layout incoming (written := slot.val) (5 : Fin 6) (Nat.le_of_lt_succ slot.isLt)
      rw [hreq] at ho
      change (data slot).tapes.workTapes (lift (fr 1)) =
        tapeOfList (encLayerSweepRequest request) at ho
      change (data slot).tapes.workTapes (lift (fr 1)) = fun z =>
        tapeOfList (encLayerSweepRequest request) (z - 0)
      simpa only [sub_zero] using ho
    · exact (hwork slot (fr 2) (by change core + 2 < core + 2 + 1; omega)).trans
        (hbase.framing 2).1
  have hbank (slot : Fin 6) (i : Fin ((query slot).work + 1)) :
      let tape := layerComparisonQuery (core + 2) capacity (query slot).work (query slot).fits
        i.castSucc
      (data slot).tapes.workTapes tape = (fun _ => none) ∧
        (data slot).tapes.workTapePos tape = 0 := by
    intro tape
    let small := layerQueryLayout (core + 2) capacity (query slot).work (query slot).fits
      i.castSucc
    have hsmall : core + 2 < small.val :=
      Nat.lt_of_lt_of_le (by omega) (layerQueryLayout_val_ge (core + 2) capacity
        (query slot).work (query slot).fits i)
    exact ⟨(hwork slot small hsmall).trans (hbase.query_bank (query slot).fits i).1,
      (hheads slot small).trans (hbase.query_bank (query slot).fits i).2⟩
  have hresults (slot : Fin 6) :
      let machine := writer slot
      let writerStart := Sequential.start machine (data slot)
      let writerFinish := ⟨(cfg slot.succ).tapes.withState none, (cfg slot.succ).stack⟩
      machine.HaltsWithin (clock + layerQueryPadding width) writerStart ∧
        (∃ trace, machine.runBranch writerStart trace = some writerFinish) ∧
        ∀ trace out, machine.runBranch writerStart trace = some out → ∀ i,
          |out.tapes.workTapePos i| ≤ (radius' : ℤ) := by
    intro machine writerStart writerFinish
    have oldWord := request.loadingCfg_pending (input := input) (capacity := capacity)
      layout incoming slot le_rfl
    have hzero := request.initialCfg_targetHead (input := input) (capacity := capacity) layout slot
    obtain ⟨ht, ⟨trace, hr, _⟩, hp⟩ := writeLayerSweepEntry_runBranch layout slot
      (query slot).machine (query slot).fits request (incoming slot) clock space width
      (hquery slot) hw (hold slot) (hanswer slot) (data slot) rfl rfl (hframe slot) (hbank slot)
      oldWord hzero
    refine ⟨ht, ⟨trace, ?_⟩, ?_⟩
    · exact hr.trans (congrArg some (request.loadingCfg_step (capacity := capacity)
        (S := layerMachineState machine) layout incoming slot).symm)
    · intro t c hc i
      exact (hp hpos t c hc i).trans (Int.ofNat_le.mpr
        (Nat.add_le_add_right (Nat.add_le_add_left (Nat.sub_le _ _) (radius + space)) _))
  let phase (slot : Fin 6) : Σ Q : Type, CountingAuxPDA (m + 1) Bool Bool Q :=
    ⟨_, writer slot⟩
  have hDet (slot : Fin 6) (out : AuxPDA.Cfg (m + 1) Bool Bool (phase slot).1 input) :
      ((phase slot).2.actions out).length ≤ 1 :=
    updateFramedReplayRegister_actions_length_le_one _ _ _ _ out
  have hStart (j : Fin 7) (i : Fin (m + 1)) :
      |(cfg j).tapes.workTapePos i| ≤ (radius' : ℤ) :=
    (hpos i).trans (Int.ofNat_le.mpr (by unfold radius'; omega))
  obtain ⟨hd, ht, ⟨trace, hr⟩, hp⟩ := sequenceAuxPhases_correct
    phase cfg (clock + layerQueryPadding width) radius' hStart hDet
    (fun slot => (hresults slot).1) (fun slot => (hresults slot).2.1)
    (fun slot => (hresults slot).2.2)
  refine ⟨hd, ht, ⟨trace, ?_⟩, hp⟩
  change loader.2.runBranch entry trace =
    some ⟨(request.loadingCfg layout incoming 6).tapes.withState none,
      (request.loadingCfg layout incoming 6).stack⟩ at hr
  rwa [request.loadingCfg_done] at hr

open MultiTapeTM in
/-- A stored layer request runs the deterministic loader before the sweep. Every complete
trace is the same loading trace followed by the exact corresponding sweep trace. -/
private theorem loadNativeLayerSweep_then {core capacity : ℕ} {Control : Type}
    {D : LayeredSemiUnboundedCircuit (Fin N)} {level : ℕ}
    (layout : ReplayVisitLayout core) (target : LayerGate D level)
    (query : Fin 6 → LayerSweepEntryQuery capacity)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1) Bool Bool Control)
    (seed : List Bool) (expectedCount expectedTotal : ℕ)
    (incoming : Fin 6 → List Bool) (clock space width radius sweepClock sweepRadius : ℕ) :
    let m := core + 2 + 4 + capacity
    let request : LayerSweepRequest :=
      ⟨N, level, target.val.val, seed, expectedCount, expectedTotal⟩
    let prepared := request.initialCfg (input := input) (capacity := capacity) (S := Unit) layout
    let sweepStart := Sequential.start sweep prepared
    incoming 5 = encLayerSweepRequest request →
    (encLayerSweepRequest request).length ≤ width →
    (∀ slot, (incoming slot).length ≤ width) →
    (∀ slot, (request.entryWord (layerSweepEntryWord slot)).length ≤ width) →
    (∀ i, |prepared.tapes.workTapePos i| ≤ (radius : ℤ)) →
    (∀ slot, ReplayBufferedQuery (query slot).machine input (encLayerSweepRequest request)
      (request.entryWord (layerSweepEntryWord slot)) clock space) →
    sweep.HaltsWithin sweepClock sweepStart →
    (∀ trace out, sweep.runBranch sweepStart trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (sweepRadius : ℤ)) →
    let loader := loadNativeLayerSweep layout query
    let call := loader.2.seq sweep
    let entry := Sequential.start call (layerSweepLoadEntry layout incoming)
    let callRadius := max (radius + space + (m + 1) + layerQueryPadding width + 1) sweepRadius
    call.HaltsWithin (6 * (clock + layerQueryPadding width) + 1 + sweepClock) entry ∧
      (∀ trace out, call.runBranch entry trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (callRadius : ℤ)) ∧
      ∃ prefixTrace, ∀ trace out, out.Halted → (call.runBranch entry trace = some out ↔
        ∃ suffix reply, trace = prefixTrace ++ suffix ∧
          sweep.runBranch sweepStart suffix = some reply ∧ reply.Halted ∧
          Sequential.right reply = out) := by
  intro m request prepared sweepStart hreq hw hold hanswer hpos hquery hsweep hprefix
    loader call entry callRadius
  let initial := request.loadingCfg (input := input) (capacity := capacity) layout incoming 0
  let loadStart := Sequential.start loader.2 initial
  let loaded : AuxPDA.Cfg (m + 1) Bool Bool loader.1 input :=
    ⟨prepared.tapes.withState none, prepared.stack⟩
  obtain ⟨hd, ht, ⟨prefixTrace, hr⟩, hp⟩ := loadNativeLayerSweep_correct layout target query
    seed expectedCount expectedTotal incoming clock space width radius
    hreq hw hold hanswer hpos hquery
  change loader.2.runBranch loadStart prefixTrace = some loaded at hr
  have hloaded : loaded.Halted := rfl
  have hboundary : layerSweepLoadEntry (input := input) (capacity := capacity) layout incoming =
      initial :=
    LayerSweepRequest.loadingCfg_entry_eq _ request layout incoming
  have hentry : entry = Sequential.left sweep loadStart := by
    change Sequential.start call (layerSweepLoadEntry layout incoming) = _
    rw [hboundary]
    exact Sequential.start_seq loader.2 sweep _
  have hs : Sequential.start sweep loaded = sweepStart := rfl
  have hmid (trace out) (hu : loader.2.runBranch loadStart trace = some out)
      (hf : out.Halted) : out = loaded := by
    have he := runBranch_unique_of_actions_length_le_one loader.2 hd hu hr hf hloaded
    rw [he] at hu
    exact Option.some.inj (hu.symm.trans hr)
  refine ⟨?_, ?_, prefixTrace, ?_⟩
  · rw [hentry]
    exact Sequential.haltsWithin_left_of_deterministic_first loader.2 sweep hd ht hr hloaded
      (hs.symm ▸ hsweep)
  · intro trace out hu
    rw [hentry] at hu
    apply Sequential.runBranch_workTapePos loader.2 sweep loadStart
      (fun heads => ∀ i, |heads i| ≤ (callRadius : ℤ)) _ _ hu
    · intro js c hr i
      exact (hp js c hr i).trans (Int.ofNat_le.mpr (le_max_left _ _))
    · intro js c hc hh rest final hf i
      rw [hmid js c hc hh, hs] at hf
      exact (hprefix rest final hf i).trans (Int.ofNat_le.mpr (le_max_right _ _))
  · intro trace out hh
    rw [hentry]
    exact (Sequential.runBranch_eq_some_iff_halted_after_deterministic_first loader.2 sweep hd
      hr hloaded out hh trace).trans (by rw [hs])

/-- The replay success tape is separate from the six words supplied by the caller. -/
private abbrev layerSweepStatusTape {core : ℕ} (layout : ReplayVisitLayout core)
    (capacity : ℕ) : Fin (core + 2 + 4 + capacity + 1) :=
  layerAppendEmbedding _ (layerReplayTapes core capacity layout.gate.status)

private theorem layerSweepEntryDestination_ne_status {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (slot : Fin 6) :
    layerSweepEntryDestination layout capacity slot ≠ layerSweepStatusTape layout capacity := by
  let m := core + 2 + 4 + capacity
  let lift := layerAppendEmbedding m
  let keep := layerReplayTapes core capacity
  have hcore (i : Fin core) (h : i ≠ layout.gate.status) :
      lift (keep i) ≠ layerSweepStatusTape layout capacity :=
    fun he => h (keep.injective (lift.injective he))
  have houter (i : Fin m) (h : core ≤ i.val) :
      lift i ≠ layerSweepStatusTape layout capacity := by
    intro he
    have hv := congrArg Fin.val (lift.injective he)
    exact (Nat.not_le_of_lt layout.gate.status.isLt) (h.trans_eq hv)
  have hn := layout.registers_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
  obtain ⟨hf, hg, hs, _⟩ := hn
  fin_cases slot
  · exact hcore _ (fun h => hf (Or.inr (Or.inl h)))
  · exact hcore _ (fun h => hg (Or.inl h))
  · exact hcore _ (Ne.symm hs)
  · exact houter _ le_rfl
  · exact fun he => layerAppend_last_notMem m ⟨keep layout.gate.status, he.symm⟩
  · exact houter _ (Nat.le_add_right _ _)

open MultiTapeTM in
private theorem layerSweepLoadEntry_status {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (words : Fin 6 → List Bool) :
    (layerSweepLoadEntry (input := input) layout words).tapes.workTapes
      (layerSweepStatusTape layout capacity) = tapeOfList (encBool true) ∧
    (layerSweepLoadEntry (input := input) layout words).tapes.workTapePos
      (layerSweepStatusTape layout capacity) = 0 := by
  let m := core + 2 + 4 + capacity
  let lift := layerAppendEmbedding m
  let keep := layerReplayTapes core capacity
  let status := layerSweepStatusTape layout capacity
  let request := layerSweepEntryRequest
  let base := layerSweepEntryReplay (input := input) layout
  let scan := layerSweepEntryScan (input := input) (capacity := capacity) layout
  constructor
  swap
  · change (appendLayerTallyTape scan (request.entryWord .expectedTally)).tapes.workTapePos
      (lift (keep layout.gate.status)) = 0
    have hkeep := (embed_workTapePos_embed lift scan.tapes
      (fun _ => tapeOfList (request.entryWord .expectedTally)) (fun _ => 0)
      (keep layout.gate.status)).trans
        (embed_workTapePos_embed keep base.tapes _ _ layout.gate.status)
    refine hkeep.trans ?_
    have hn := layout.scratch_separate layout.gate.status (by simp)
    simp [base, initialReplayCfg, hn]
  have hsep : status ∉ Set.range (layerSweepEntryDestination layout capacity) := by
    rintro ⟨slot, h⟩
    exact layerSweepEntryDestination_ne_status layout slot h
  rw [layerSweepLoadEntry_nonSlotWord layout words status hsep]
  have he :
      (appendLayerTallyTape scan (request.entryWord .expectedTally)).tapes.workTapes status =
        base.tapes.workTapes layout.gate.status :=
    (embed_workTapes_embed lift scan.tapes _ _ _).trans
      (embed_workTapes_embed keep base.tapes _ _ _)
  change (appendLayerTallyTape scan (request.entryWord .expectedTally)).tapes.workTapes status = _
  rw [he]
  have hn := layout.registers_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
  obtain ⟨hf, hg, _, _⟩ := hn
  have hF : layout.gate.status ≠ layout.gate.frame := fun h => hf (Or.inr (Or.inl h.symm))
  have hG : layout.gate.status ≠ layout.gate.guess := fun h => hg (Or.inl h.symm)
  simp [base, initialReplayCfg, hF, hG]

open MultiTapeTM in
/-- The entry status word occupies only the origin of its work tape. -/
private theorem layerSweepLoadEntry_status_blank {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (words : Fin 6 → List Bool) {cell : ℤ} (hc : cell ≠ 0) :
    (layerSweepLoadEntry (input := input) layout words).tapes.workTapes
      (layerSweepStatusTape layout capacity) cell = none := by
  rw [(layerSweepLoadEntry_status layout words).1, encBool_apply, tapeOfList_eq_none_iff]
  simp only [List.length_singleton]
  omega

open MultiTapeTM in
/-- View the returned workspace in the caller's control type, with the status tape set to
its entry word. The other tapes, all head positions, and the stack are read from the run. -/
private def layerSweepWorkspaceWithStatus {core capacity : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity + 1) Bool Bool S input) :
    AuxPDA.Cfg (core + 2 + 4 + capacity + 1) Bool Bool Unit input :=
  ⟨{ cfg.tapes.withState none with
    workTapes := Function.update cfg.tapes.workTapes (layerSweepStatusTape layout capacity)
      (tapeOfList (encBool true)) }, cfg.stack⟩

open MultiTapeTM in
/-- Each layer starts and finishes with the same reusable work-head origins. -/
private theorem NativeLayerScanData.reentry_heads {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (reply : List Bool) (words : Fin 6 → List Bool) :
    (appendLayerTallyTape cfg reply).tapes.workTapePos =
      (layerSweepLoadEntry (input := input) layout words).tapes.workTapePos := by
  let m := core + 2 + 4 + capacity
  let lift := layerAppendEmbedding m
  let keep := layerReplayTapes core capacity
  let fr := layerFrameLayout (core + 2) capacity
  let guard := layerRegisterStoreLayout (core + 2) capacity
    (layerScanFlag (core := core)).castSucc 0
  let base := layerSweepEntryReplay (input := input) layout
  let scan := layerSweepEntryScan (input := input) (capacity := capacity) layout
  let blank := layerSweepEntryRequest
  let out := appendLayerTallyTape cfg reply
  obtain ⟨_, hready⟩ := ready.replay
  have hp (i : Fin m) : out.tapes.workTapePos (lift i) = cfg.tapes.workTapePos i :=
    embed_workTapePos_embed lift _ _ _ _
  have hblankPos (i : Fin m) :
      (appendLayerTallyTape scan (blank.entryWord .expectedTally)).tapes.workTapePos (lift i) =
        scan.tapes.workTapePos i :=
    embed_workTapePos_embed lift _ _ _ _
  funext i
  cases i using Fin.lastCases with
  | last =>
    exact (appendLayerTallyTape_last cfg reply).2.trans
      (appendLayerTallyTape_last scan (blank.entryWord .expectedTally)).2.symm
  | cast j =>
    change out.tapes.workTapePos (lift j) =
      (appendLayerTallyTape scan (blank.entryWord .expectedTally)).tapes.workTapePos (lift j)
    rw [hp, hblankPos]
    by_cases hj : j ∈ Set.range keep
    · obtain ⟨i, rfl⟩ := hj
      change _ = (embed keep base.tapes _ _).workTapePos (keep i)
      rw [embed_workTapePos_embed]
      rcases layout.cover i with hc | hc
      · have hn := layout.scratch_separate i hc
        have hzero : cfg.tapes.workTapePos (keep i) = 0 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl
          · exact hready.frame_pos
          · exact hready.guess_pos
          · exact hready.status_pos
          · exact hready.weight_pos
        simpa [base, initialReplayCfg, hn] using hzero
      · have hs := hready.scratch_pos i hc
        change cfg.tapes.workTapePos (keep i) = layout.origin i at hs
        simpa only [base, initialReplayCfg, hc, ite_true] using hs
    · change _ = (embed keep _ _ _).workTapePos j
      rw [embed_workTapePos_of_notMem_range _ _ _ _ hj]
      by_cases hg : j = guard
      · subst j
        have hne : guard ≠ fr 0 := by
          intro he
          have hval := congrArg Fin.val he
          change core = core + 2 + 2 at hval
          omega
        exact ready.flag_pos.trans (ite_eq_right hne).symm
      by_cases hc : j = fr 1
      · subst j
        exact ready.cursor_pos.trans
          (ite_eq_right (fr.injective.ne (by decide : (1 : Fin 3) ≠ 0))).symm
      have hj' : core + 1 ≤ j.val := by
        have hnot : ¬ j.val < core := fun hl => hj ⟨⟨j.val, hl⟩, Fin.ext rfl⟩
        have hne : j.val ≠ core := fun h => hg (Fin.ext h)
        omega
      exact (ready.scratch j hj' hc).2

open MultiTapeTM in
/-- Apart from the replay status tape, a completed layer scan has the shape of an entry
configuration. The six words may carry results from the previous scan. -/
private theorem NativeLayerScanData.reentry {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (reply : List Bool) (width : ℕ) (hsize : N.size ≤ width) (hflag : flag.length ≤ width)
    (hcursor : (encLayerScanRegisters r).length ≤ width) (hreply : reply.length ≤ width)
    (hsaved : ∃ total, nativeLayerHasWeight layout cfg seed total ∧
      (encReplayWeightState ⟨seed, total⟩).length ≤ width) :
    ∃ words : Fin 6 → List Bool, (∀ slot, (words slot).length ≤ width) ∧
      layerSweepWorkspaceWithStatus layout (appendLayerTallyTape cfg reply) =
        layerSweepLoadEntry layout words := by
  let m := core + 2 + 4 + capacity
  let lift := layerAppendEmbedding m
  let keep := layerReplayTapes core capacity
  let dest := layerSweepEntryDestination layout capacity
  let status := layerSweepStatusTape layout capacity
  obtain ⟨total, htotal, htotalWidth⟩ := hsaved
  obtain ⟨_, hready⟩ := ready.replay
  obtain ⟨frameWord, hframeWidth, hframeWord⟩ := ready.frame_word
  obtain ⟨guessWord, hguessWidth, hguessWord⟩ := hready.guess_word
  have hret (i : Fin core) (hi : i ≠ layout.gate.frame) :
      (maskIdleReplayFrame layout N
        ⟨viewCfg keep cfg.tapes, cfg.stack⟩).tapes.workTapes i =
        cfg.tapes.workTapes (keep i) :=
    Function.update_of_ne hi _ _
  have hguess := (hret layout.gate.guess (layout.retained_ne_frame (by simp))).symm.trans hguessWord
  let words : Fin 6 → List Bool :=
    ![frameWord, guessWord, encReplayWeightState ⟨seed, total⟩, flag, reply,
      encLayerScanRegisters r]
  let blank := layerSweepEntryRequest
  let base := layerSweepEntryReplay (input := input) layout
  let scan := layerSweepEntryScan (input := input) (capacity := capacity) layout
  let loaded := layerSweepLoadEntry (input := input) (capacity := capacity) layout words
  let out := appendLayerTallyTape cfg reply
  let norm := layerSweepWorkspaceWithStatus layout out
  have hlast := appendLayerTallyTape_last cfg reply
  have hl (i : Fin m) : out.tapes.workTapes (lift i) = cfg.tapes.workTapes i :=
    embed_workTapes_embed lift _ _ _ _
  have hblank (i : Fin m) :
      (appendLayerTallyTape scan (blank.entryWord .expectedTally)).tapes.workTapes (lift i) =
        scan.tapes.workTapes i :=
    embed_workTapes_embed lift _ _ _ _
  have hslots (i : Fin 6) : norm.tapes.workTapes (dest i) = tapeOfList (words i) := by
    change Function.update out.tapes.workTapes status (tapeOfList (encBool true)) (dest i) = _
    rw [Function.update_of_ne (layerSweepEntryDestination_ne_status layout i)]
    fin_cases i
    · exact (hl _).trans hframeWord
    · exact (hl _).trans hguess
    · exact (hl _).trans htotal
    · exact (hl _).trans ready.flag_word
    · exact hlast.1
    · exact (hl _).trans ready.cursor_word
  refine ⟨words, ?_, AuxPDA.Cfg.ext (Cfg.ext rfl hready.input_pos ?_
    (ready.reentry_heads reply words) hready.output_nil) hready.stack_eq⟩
  · intro i
    fin_cases i
    · exact hframeWidth.trans hsize
    · exact hguessWidth.le.trans hsize
    · exact htotalWidth
    · exact hflag
    · exact hreply
    · exact hcursor
  · funext i
    by_cases hi : i ∈ Set.range dest
    · obtain ⟨slot, rfl⟩ := hi
      exact (hslots slot).trans (layerSweepLoadEntry_word layout words slot).symm
    by_cases hs : i = status
    · subst i
      change Function.update out.tapes.workTapes status (tapeOfList (encBool true)) status = _
      rw [Function.update_self]
      exact (layerSweepLoadEntry_status layout words).1.symm
    change norm.tapes.workTapes i = loaded.tapes.workTapes i
    rw [show loaded.tapes.workTapes i = _ from layerSweepLoadEntry_nonSlotWord layout words i hi]
    cases i using Fin.lastCases with
    | last => exact (hi ⟨4, rfl⟩).elim
    | cast j =>
      change norm.tapes.workTapes (lift j) = (appendLayerTallyTape scan _).tapes.workTapes (lift j)
      have hLift : lift j ≠ status := hs
      rw [hblank]
      change Function.update out.tapes.workTapes status (tapeOfList (encBool true)) (lift j) =
        scan.tapes.workTapes j
      by_cases hj : j ∈ Set.range keep
      · obtain ⟨i, rfl⟩ := hj
        change _ = (embed keep base.tapes _ _).workTapes (keep i)
        rw [embed_workTapes_embed]
        obtain ⟨hf, hg, hw⟩ := layerSweepEntryDestination_offReplay layout i hi
        have hne : i ≠ layout.gate.status := fun he => hs (congrArg (lift ∘ keep) he)
        have hc : i ∈ layout.scratch := by
          rcases layout.cover i with h | h
          · simp [hf, hg, hne, hw] at h
          · exact h
        rw [Function.update_of_ne hLift, hl, ← hret i hf, hready.scratch_blank i hc]
        simp [base, initialReplayCfg, hf, hg, hne, hw]
      · obtain ⟨hc, hg⟩ := layerSweepEntryDestination_offScan layout j hi
        have hjval : core ≤ j.val := by
          by_contra! hl
          exact hj ⟨⟨j.val, hl⟩, Fin.ext rfl⟩
        rw [Function.update_of_ne hLift, hl]
        change _ = (embed keep _ _ _).workTapes j
        rw [embed_workTapes_of_notMem_range _ _ _ _ hj]
        have hj' : core + 1 ≤ j.val := by
          have he : j.val ≠ core := fun h => hg (Fin.ext h)
          omega
        rw [(ready.scratch j hj' hc).1]
        simp [hc, hg]

private noncomputable def checkedNativeLayerSweep {base capacity k : ℕ} {State Q : Type}
    (sweep : CountingAuxPDA (base + 4 + capacity) Bool Bool State)
    (status : Fin (base + 4 + capacity)) (tm : MultiTapeTM (k + 1) Bool Q)
    (h : k ≤ capacity) :=
  finishLayerStepIfSuccessful (sweep.extendTapes (layerAppendEmbedding _))
    (layerAppendEmbedding _ status) (closeNativeLayerScan tm h)

open MultiTapeTM in
/-- The accepted scan stores a tagged optional weight for the predecessor-layer caller.
A true leading bit marks acceptance even when the gate has no proof tree. -/
private structure NativeLayerSweepReply {core capacity : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity + 1) Bool Bool S input)
    (width : ℕ) (weight : Option ℕ) : Prop where
  word : cfg.tapes.workTapes (Fin.last (core + 2 + 4 + capacity)) =
    tapeOfList (encLayerWeightReply (some weight))
  width_le : (encLayerWeightReply (some weight)).length ≤ width
  workspace : ∃ words : Fin 6 → List Bool, (∀ slot, (words slot).length ≤ width) ∧
    layerSweepWorkspaceWithStatus layout cfg = layerSweepLoadEntry layout words

/-- Give the reset machine the replay status tape and a separate persistent marker tape. -/
private def layerSweepResetTapes {core : ℕ} (layout : ReplayVisitLayout core) (capacity : ℕ) :
    Fin 2 ↪ Fin (core + 2 + 4 + capacity + 1 + 1) where
  toFun := ![layerAppendEmbedding _ (layerSweepStatusTape layout capacity), Fin.last _]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (layerAppend_last_notMem _ ⟨layerSweepStatusTape layout capacity, h⟩).elim
    · exact (layerAppend_last_notMem _ ⟨layerSweepStatusTape layout capacity, h.symm⟩).elim
    · rfl

open MultiTapeTM in
private noncomputable def restoreNativeLayerSweepStatus {core capacity : ℕ}
    (layout : ReplayVisitLayout core) :=
  let machine := ofMultiTapeCTM (StackSym := Bool)
    (MultiTapeCTM.ofDeterministic (resetMarkedWorkWindow true))
  machine.extendTapes (layerSweepResetTapes layout capacity)

open MultiTapeTM in
/-- Restore the exact workspace for another sweep. The marker can stay on the extra tape
across calls, since the reset leaves its word and head untouched. -/
private theorem NativeLayerSweepReply.restore_workspace {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity + 1) Bool Bool S input}
    {width : ℕ} {weight : Option ℕ} (ready : NativeLayerSweepReply layout cfg width weight)
    (marker : List Bool)
    (hstatus : ∀ cell, (marker.length : ℤ) < |cell| →
      cfg.tapes.workTapes (layerSweepStatusTape layout capacity) cell = none) :
    let start := Sequential.start (restoreNativeLayerSweepStatus layout)
      (appendLayerTallyTape cfg marker)
    let machine := restoreNativeLayerSweepStatus (capacity := capacity) layout
    let clock := 4 * marker.length + 5
    machine.HaltsWithin clock start ∧
      (∀ c : AuxPDA.Cfg (core + 2 + 4 + capacity + 1 + 1) Bool Bool WorkWindowResetState input,
        (machine.actions c).length ≤ 1) ∧
      (∃ trace, machine.runBranch start trace = some
        ⟨(appendLayerTallyTape (layerSweepWorkspaceWithStatus layout cfg) marker).tapes.withState
          none, cfg.stack⟩) ∧
      ∀ trace reached, machine.runBranch start trace = some reached →
        ∀ i, |reached.tapes.workTapePos i - start.tapes.workTapePos i| ≤ (clock : ℤ) := by
  intro start machine clock
  let m := core + 2 + 4 + capacity + 1
  let lift := layerAppendEmbedding m
  let status := layerSweepStatusTape layout capacity
  let e := layerSweepResetTapes layout capacity
  let fat := appendLayerTallyTape cfg marker
  let normalized := layerSweepWorkspaceWithStatus layout cfg
  let target := appendLayerTallyTape normalized marker
  let tapes := resetMarkedWorkWindow true
  let small : CountingAuxPDA 2 Bool Bool WorkWindowResetState :=
    ofMultiTapeCTM (MultiTapeCTM.ofDeterministic tapes)
  let entry : AuxPDA.Cfg 2 Bool Bool WorkWindowResetState input :=
    ⟨⟨some tapes.q₀, cfg.tapes.inputPos, ![cfg.tapes.workTapes status, tapeOfList marker],
      ![0, 0], cfg.tapes.output⟩, cfg.stack⟩
  let done : AuxPDA.Cfg 2 Bool Bool WorkWindowResetState input :=
    ⟨⟨none, cfg.tapes.inputPos, ![tapeOfList [true], tapeOfList marker],
      ![0, 0], cfg.tapes.output⟩, cfg.stack⟩
  obtain ⟨words, _, hshape⟩ := ready.workspace
  have hpos : cfg.tapes.workTapePos status = 0 := calc
    _ = (layerSweepLoadEntry (input := input) layout words).tapes.workTapePos status :=
      congrArg (fun c => c.tapes.workTapePos status) hshape
    _ = 0 := (layerSweepLoadEntry_status (input := input) layout words).2
  have hRun : tapes.runFrom entry.tapes clock = done.tapes :=
    runFrom_resetMarkedWorkWindow true _ _ marker _ hstatus
  obtain ⟨hSmallClock, trace, htrace, _⟩ :=
    deterministicAux_runFrom tapes entry done.tapes hRun rfl
  have hsmall := ofDeterministic_actions_length_le_one (Stack := Bool) (input := input) tapes
  have hEntryWords : ∀ i, entry.tapes.workTapes i = fat.tapes.workTapes (e i) := by
    intro i
    fin_cases i
    · exact (embed_workTapes_embed lift cfg.tapes _ _ status).symm
    · exact (appendLayerTallyTape_last cfg marker).1.symm
  have hEntryPos : ∀ i, entry.tapes.workTapePos i = fat.tapes.workTapePos (e i) := by
    intro i
    fin_cases i
    · exact hpos.symm.trans (embed_workTapePos_embed lift cfg.tapes _ _ status).symm
    · exact (appendLayerTallyTape_last cfg marker).2.symm
  have hentry : start = entry.embedTapes e fat.tapes.workTapes fat.tapes.workTapePos := by
    refine AuxPDA.Cfg.ext ?_ rfl
    change start.tapes = embed e entry.tapes fat.tapes.workTapes fat.tapes.workTapePos
    rw [embed_eq_of_forall_embed e _ (fun i => (hEntryWords i).symm)
      (fun i => (hEntryPos i).symm)]
    rfl
  have hTarget : target.tapes.workTapes = Function.update fat.tapes.workTapes
      (lift status) (tapeOfList (encBool true)) :=
    embed_workTapes_replace lift cfg.tapes normalized.tapes (fun _ => tapeOfList marker)
      (fun _ => 0) status _ rfl
  have hTargetWords (i : Fin 2) : done.tapes.workTapes i = target.tapes.workTapes (e i) := by
    fin_cases i
    · change tapeOfList [true] = target.tapes.workTapes (lift status)
      rw [hTarget, Function.update_self, encBool_apply]
    · exact (appendLayerTallyTape_last normalized marker).1.symm
  have hOff (i) (hi : i ∉ Set.range e) :
      target.tapes.workTapes i = fat.tapes.workTapes i := by
    have hne : i ≠ lift status := fun he => hi ⟨0, he.symm⟩
    rw [hTarget, Function.update_of_ne hne]
  have hdone : done.embedTapes e fat.tapes.workTapes fat.tapes.workTapePos =
      ⟨target.tapes.withState none, cfg.stack⟩ := by
    refine AuxPDA.Cfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl
    · funext i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi
        exact (embed_workTapes_embed e _ _ _ j).trans (hTargetWords j)
      · exact (embed_workTapes_of_notMem_range e _ _ _ hi).trans (hOff i hi).symm
    · exact congrArg (fun c => c.tapes.workTapePos) hentry.symm
  have hClock : machine.HaltsWithin clock start := by
    rw [hentry]
    exact hSmallClock.embedTapes e fat.tapes.workTapes fat.tapes.workTapePos
  refine ⟨hClock, extendTapes_actions_length_le_one small e hsmall, ⟨trace, ?_⟩, ?_⟩
  · rw [hentry, show machine = small.extendTapes e from rfl, runBranch_embedTapes, htrace]
    change some (done.embedTapes e fat.tapes.workTapes fat.tapes.workTapePos) = _
    rw [hdone]
  · intro trace reached hrun i
    exact (machine.abs_workTapePos_sub_le_length hrun i).trans
      (Int.ofNat_le.mpr (hClock.length_le hrun))

/-- Continue after both the replay and its tally comparison have succeeded. -/
private noncomputable def nativeLayerSweepWithReset {core capacity : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1) Bool Bool S) :=
  let m := core + 2 + 4 + capacity + 1
  let lift := layerAppendEmbedding m
  let reset := restoreNativeLayerSweepStatus (capacity := capacity) layout
  let select := nativeLayerScanGuard (lift (layerSweepStatusTape layout capacity))
    (lift (Fin.last (core + 2 + 4 + capacity)))
  (sweep.extendTapes lift).seq (dispatch (layerContinuationCase reset) select)

open MultiTapeTM in
/-- The exact data left by the deterministic reset. -/
private def nativeLayerSweepResetResult {core capacity : ℕ} {S T : Type}
    (layout : ReplayVisitLayout core) (marker : List Bool)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity + 1) Bool Bool S input) :
    AuxPDA.Cfg (core + 2 + 4 + capacity + 1 + 1) Bool Bool T input :=
  ⟨(appendLayerTallyTape (layerSweepWorkspaceWithStatus layout cfg) marker).tapes.withState
    none, cfg.stack⟩

open MultiTapeTM in
private theorem nativeLayerSweepResetResult_reply_word {core capacity : ℕ} {S T : Type}
    (layout : ReplayVisitLayout core) (marker : List Bool)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity + 1) Bool Bool S input) :
    let reply := Fin.last (core + 2 + 4 + capacity)
    (nativeLayerSweepResetResult (T := T) layout marker cfg).tapes.workTapes
      (layerAppendEmbedding _ reply) = cfg.tapes.workTapes reply := by
  intro reply
  let normalized := layerSweepWorkspaceWithStatus layout cfg
  have he : normalized.tapes.workTapes reply = cfg.tapes.workTapes reply :=
    Function.update_of_ne (layerSweepEntryDestination_ne_status layout (capacity := capacity) 4)
      _ _
  exact (embed_workTapes_embed (layerAppendEmbedding _) normalized.tapes
    (fun _ => tapeOfList marker) (fun _ => 0) reply).trans he

open MultiTapeTM in
/-- Extending a sweep with the marker tape leaves its traces unchanged. A successful
trace then has one deterministic reset suffix, with the reply preserved. Rejection skips
the reset. The time and head bounds include both cases. -/
private theorem nativeLayerSweepWithReset_correct {core capacity : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1) Bool Bool S)
    (start : AuxPDA.Cfg (core + 2 + 4 + capacity + 1) Bool Bool S input)
    (marker : List Bool) (sweepClock radius width : ℕ)
    (htime : sweep.HaltsWithin sweepClock start)
    (hheads : ∀ trace out, sweep.runBranch start trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) :
    let m := core + 2 + 4 + capacity + 1
    let lift := layerAppendEmbedding m
    let status := layerSweepStatusTape layout capacity
    let reply := Fin.last (core + 2 + 4 + capacity)
    let select := nativeLayerScanGuard (lift status) (lift reply)
    let reset := restoreNativeLayerSweepStatus (capacity := capacity) layout
    let finish := dispatch (layerContinuationCase reset) select
    let call := nativeLayerSweepWithReset layout sweep
    let entry := Sequential.left finish (appendLayerTallyTape start marker)
    let passing (trace : List ℕ) (out : AuxPDA.Cfg m Bool Bool S input) :=
      sweep.runBranch start trace = some out ∧ out.Halted ∧
        out.tapes.workTapeSymbols status = some true ∧ out.tapes.workTapeSymbols reply = some true
    let accepts (trace : List ℕ)
        (out : AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState call) input) :=
      call.runBranch entry trace = some out ∧ out.Halted ∧ Dispatch.selected select out = true
    (∀ trace out, passing trace out →
      (∃ weight, NativeLayerSweepReply layout out width weight) ∧
      ∀ cell, (marker.length : ℤ) < |cell| → out.tapes.workTapes status cell = none) →
    call.HaltsWithin (sweepClock + (4 * marker.length + 6)) entry ∧
      (∀ trace out, call.runBranch entry trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (radius + (4 * marker.length + 6) : ℕ)) ∧
      (∀ trace out, accepts trace out →
        ∃ before mid after, passing before mid ∧ trace = before ++ (0 :: after) ∧
          reset.runBranch (Sequential.start reset (appendLayerTallyTape mid marker)) after =
            some (nativeLayerSweepResetResult layout marker mid) ∧
          out = nativeLayerSweepResetResult layout marker mid) ∧
      ∀ before mid, passing before mid →
        ∃! after, reset.runBranch (Sequential.start reset (appendLayerTallyTape mid marker)) after =
          some (nativeLayerSweepResetResult layout marker mid) ∧
          accepts (before ++ (0 :: after)) (nativeLayerSweepResetResult layout marker mid) := by
  intro m lift status reply select reset finish call entry passing accepts hready
  let extended := sweep.extendTapes lift
  let fresh := appendLayerTallyTape start marker
  let phase := layerContinuationCase reset
  let tick := 4 * marker.length + 5
  let tailClock := tick + 1
  have hRun (trace) : extended.runBranch fresh trace =
      (sweep.runBranch start trace).map (fun c => appendLayerTallyTape c marker) :=
    sweep.runBranch_embedTapes lift (fun _ => tapeOfList marker) (fun _ => 0) start trace
  have hFlag {T : Type} (c : AuxPDA.Cfg (m + 1) Bool Bool T input) :
      Dispatch.selected select c = true ↔
        c.tapes.workTapeSymbols (lift status) = some true ∧
        c.tapes.workTapeSymbols (lift reply) = some true :=
    nativeLayerScanGuard_test (lift status) (lift reply) c
  have hMarked (mid : AuxPDA.Cfg m Bool Bool S input) :
      Dispatch.selected select (appendLayerTallyTape mid marker) = true ↔
        mid.tapes.workTapeSymbols status = some true ∧
          mid.tapes.workTapeSymbols reply = some true :=
    (hFlag _).trans (by rw [appendLayerTallyTape_symbol, appendLayerTallyTape_symbol])
  have hReset before mid (hp : passing before mid) :=
    let ⟨⟨_, ready⟩, bounded⟩ := hready before mid hp
    ready.restore_workspace marker bounded
  have hFinish (trace mid) (hr : extended.runBranch fresh trace = some mid)
      (hh : mid.Halted) : finish.HaltsWithin tailClock (Sequential.start finish mid) := by
    rw [hRun] at hr
    obtain ⟨raw, hRaw, rfl⟩ := Option.map_eq_some_iff.mp hr
    have he : max tick 1 = tick := max_eq_left (by unfold tick; omega)
    change (dispatch phase select).HaltsWithin (tick + 1) (Dispatch.entry _ _)
    rw [← he]
    apply layerContinuation_haltsWithin
    intro accepted
    obtain ⟨hs, hq⟩ := (hMarked raw).mp accepted
    exact (hReset trace raw ⟨hRaw, hh, hs, hq⟩).1
  have hExtended : extended.HaltsWithin sweepClock fresh :=
    htime.embedTapes lift (fun _ => tapeOfList marker) (fun _ => 0)
  have hExtendedHeads (trace out) (hr : extended.runBranch fresh trace = some out) :
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ) := by
    rw [hRun] at hr
    obtain ⟨mid, hmid, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact appendLayerTallyTape_abs_workTapePos_le mid marker (hheads trace mid hmid)
  refine ⟨Sequential.haltsWithin_left extended finish hExtended hFinish, ?_, ?_, ?_⟩
  · intro trace out hr
    exact Sequential.abs_workTapePos_le_of_second_haltsWithin extended finish
      hExtendedHeads hFinish hr
  · intro trace out hOut
    rcases finishLayerContinuation_trace_cases extended select reset fresh trace out
        hOut.2.1 hOut.1 with hRejected | ⟨before, padded, after, stopped, he, hBefore, hHalt,
          hSelected, hAfter, hStop, hEmbed⟩
    · exact (Bool.false_ne_true (hRejected.symm.trans hOut.2.2)).elim
    rw [hRun] at hBefore
    obtain ⟨raw, hRaw, rfl⟩ := Option.map_eq_some_iff.mp hBefore
    obtain ⟨hs, hq⟩ := (hMarked raw).mp hSelected
    have hp : passing before raw := ⟨hRaw, hHalt, hs, hq⟩
    obtain ⟨_, hdet, ⟨suffix, hSuffix⟩, _⟩ := hReset before raw hp
    have hEq := reset.runBranch_unique_of_actions_length_le_one hdet hAfter hSuffix hStop rfl
    have hStopped := Option.some.inj ((hEq ▸ hAfter).symm.trans hSuffix)
    refine ⟨before, raw, after, hp, he, hEq.symm ▸ hSuffix, ?_⟩
    rw [hEmbed, hStopped]
    rfl
  · intro before mid hp
    obtain ⟨_, hdet, ⟨after, hAfter⟩, _⟩ := hReset before mid hp
    let padded := appendLayerTallyTape mid marker
    let done : AuxPDA.Cfg (m + 1) Bool Bool WorkWindowResetState input :=
      nativeLayerSweepResetResult layout marker mid
    have hbefore : extended.runBranch fresh before = some padded := by
      rw [hRun, hp.1]
      rfl
    have hTag : Dispatch.selected select padded = true := (hMarked mid).mpr hp.2.2
    let endCfg := Dispatch.embed (State := LayerContinuationState WorkWindowResetState) true done
    have hOutFlags : Dispatch.selected select done = true := by
      apply (hFlag done).mpr
      have hstatus : mid.tapes.workTapePos status = 0 := by
        obtain ⟨⟨_, ready⟩, _⟩ := hready before mid hp
        obtain ⟨words, _, shape⟩ := ready.workspace
        exact (congrArg (fun c => c.tapes.workTapePos status) shape).trans
          (layerSweepLoadEntry_status layout words).2
      let ncfg := layerSweepWorkspaceWithStatus layout mid
      have hPos (i : Fin m) : done.tapes.workTapePos (lift i) = mid.tapes.workTapePos i :=
        embed_workTapePos_embed lift ncfg.tapes (fun _ => tapeOfList marker) (fun _ => 0) i
      constructor
      · change done.tapes.workTapes (lift status) (done.tapes.workTapePos (lift status)) = _
        have hTape : done.tapes.workTapes (lift status) = ncfg.tapes.workTapes status :=
          embed_workTapes_embed lift ncfg.tapes (fun _ => tapeOfList marker) (fun _ => 0) status
        rw [hTape, hPos, hstatus]
        change Function.update mid.tapes.workTapes status (tapeOfList (encBool true)) status 0 = _
        rw [Function.update_self, encBool_apply, tapeOfList_zero]
        rfl
      · change done.tapes.workTapes (lift reply) (done.tapes.workTapePos (lift reply)) = _
        rw [nativeLayerSweepResetResult_reply_word, hPos]
        exact hp.2.2.2
    refine ⟨after, ⟨hAfter, ?_⟩, ?_⟩
    · refine ⟨?_, rfl, hOutFlags⟩
      change (extended.seq finish).runBranch (Sequential.left finish fresh)
        (before ++ (0 :: after)) = some (Sequential.right endCfg)
      apply (finishLayerContinuation_runBranch_iff extended select reset fresh endCfg rfl _).mpr
      refine ⟨before, padded, after, ?_⟩
      rw [hTag]
      exact ⟨done, rfl, hbefore, hp.2.1, hAfter, rfl⟩
    · intro other ho
      exact reset.runBranch_unique_of_actions_length_le_one hdet ho.1 hAfter rfl rfl

open MultiTapeTM in
/-- Append the tally check to a native sweep. The comparison runs only after a completed
sweep and contributes exactly one possible completed suffix to each such trace. -/
private theorem checkedNativeLayerSweep_correct
    {core capacity k : ℕ} {State Q : Type} {layout : ReplayVisitLayout core}
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool State)
    (status : Fin (core + 2 + 4 + capacity)) (tm : MultiTapeTM (k + 1) Bool Q)
    (h : k ≤ capacity)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool State input)
    (seed flag : List Bool) (expectedCount expectedTotal sweepClock sweepRadius : ℕ)
    (clock space width : ℕ)
    (hsize : N.size ≤ width) (hflag : flag.length ≤ width)
    (hsweep : sweep.HaltsWithin sweepClock cfg)
    (hspace : ∀ trace out, sweep.runBranch cfg trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (sweepRadius : ℤ))
    (hready : ∀ trace mid, sweep.runBranch cfg trace = some mid → mid.Halted →
      mid.tapes.workTapeSymbols status = some true →
      ∃ r, NativeLayerScanData (N := N) layout mid r seed flag ∧
        (encLayerScanRegisters r).length ≤ width ∧
        (∃ total, nativeLayerHasWeight layout mid seed total ∧
          (encReplayWeightState ⟨seed, total⟩).length ≤ width) ∧
        ReplayBufferedQuery tm input (encLayerTallyComparison ⟨r, expectedCount, expectedTotal⟩)
          (LayerTallyComparison.replyWord ⟨r, expectedCount, expectedTotal⟩) clock space)
    (hexpected : (encProd encNat encNat (expectedCount, expectedTotal)).length ≤ width) :
    let m := core + 2 + 4 + capacity
    let lift := layerAppendEmbedding m
    let expected := encProd encNat encNat (expectedCount, expectedTotal)
    let checked := checkedNativeLayerSweep sweep status tm h
    let start := Sequential.left (runIfLayerStepSucceeded (lift status) (closeNativeLayerScan tm h))
      (appendLayerTallyTape cfg expected)
    let report (c : AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState checked) input) :=
      c.tapes.workTapeSymbols (lift status) = some true ∧
      c.tapes.workTapeSymbols (Fin.last m) = some true
    let qualifies (r : LayerScanRegisters) (trace : List ℕ) :=
      ∃ mid, sweep.runBranch cfg trace = some mid ∧ mid.Halted ∧
        mid.tapes.workTapeSymbols status = some true ∧
        NativeLayerScanData (N := N) layout mid r seed flag ∧
        LayerTallyComparison.passes ⟨r, expectedCount, expectedTotal⟩ = true
    checked.HaltsWithin (sweepClock + (max (clock + layerQueryPadding width) 1 + 1)) start ∧
      (∀ trace out, checked.runBranch start trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (max (sweepRadius + 1)
          (sweepRadius + space + (m + 1 - (k + 1 + 1)) + layerQueryPadding width) : ℕ)) ∧
      (∀ trace out, checked.runBranch start trace = some out → out.Halted → report out →
        ∃ before after r, trace = before ++ (0 :: after) ∧ qualifies r before ∧
          NativeLayerSweepReply layout out width r.tally.targetWeight) ∧
      ∀ r before, qualifies r before →
        ∃ after, (∃ out, checked.runBranch start (before ++ (0 :: after)) = some out ∧
          out.Halted ∧ report out) ∧
          ∀ other out, checked.runBranch start (before ++ (0 :: other)) = some out →
            out.Halted → other = after := by
  intro m lift expected checked start report qualifies
  let replay := sweep.extendTapes lift
  let close := closeNativeLayerScan (base := core + 2) tm h
  let status' := lift status
  let CaseState := LayerContinuationState (layerMachineState close)
  let finish := runIfLayerStepSucceeded status' close
  let entry := appendLayerTallyTape cfg expected
  let wrap (out : AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState close) input) :
      AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState checked) input :=
    Sequential.right (Dispatch.embed (State := CaseState) true out)
  have hrunEmbed (trace) : replay.runBranch entry trace =
      (sweep.runBranch cfg trace).map (fun out => appendLayerTallyTape out expected) :=
    sweep.runBranch_embedTapes lift (fun _ => tapeOfList expected) (fun _ => 0) cfg trace
  have hextClock : replay.HaltsWithin sweepClock entry :=
    hsweep.embedTapes lift (fun _ => tapeOfList expected) (fun _ => 0)
  have hextSpace (trace out) (hr : replay.runBranch entry trace = some out) :
      ∀ i, |out.tapes.workTapePos i| ≤ (sweepRadius : ℤ) := by
    rw [hrunEmbed] at hr
    obtain ⟨mid, hm, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact appendLayerTallyTape_abs_workTapePos_le mid expected (hspace trace mid hm)
  have hcallback {trace mid} (hr : replay.runBranch entry trace = some mid)
      (hh : mid.Halted) (hs : mid.tapes.workTapeSymbols status' = some true) :
      ∃ initial r, mid = appendLayerTallyTape initial expected ∧
        sweep.runBranch cfg trace = some initial ∧ initial.Halted ∧
        initial.tapes.workTapeSymbols status = some true ∧
        NativeLayerScanData (N := N) layout initial r seed flag ∧
        (encLayerScanRegisters r).length ≤ width ∧
        (∃ total, nativeLayerHasWeight layout initial seed total ∧
          (encReplayWeightState ⟨seed, total⟩).length ≤ width) ∧
        ReplayBufferedQuery tm input (encLayerTallyComparison ⟨r, expectedCount, expectedTotal⟩)
          (LayerTallyComparison.replyWord ⟨r, expectedCount, expectedTotal⟩)
          clock space := by
    rw [hrunEmbed] at hr
    obtain ⟨initial, hi, rfl⟩ := Option.map_eq_some_iff.mp hr
    rw [appendLayerTallyTape_symbol] at hs
    obtain ⟨r, hd, hw, hsaved, hq⟩ := hready trace initial hi hh hs
    exact ⟨initial, r, rfl, hi, hh, hs, hd, hw, hsaved, hq⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply finishLayerStepIfSuccessful_haltsWithin replay status' close entry
      sweepClock (clock + layerQueryPadding width) hextClock
    intro trace mid hr hh hs
    obtain ⟨initial, r, rfl, _, _, _, hd, hw, _, hq⟩ := hcallback hr hh hs
    exact (hd.close_runBranch tm h expectedCount expectedTotal clock space width hq hw
      hexpected).1
  · refine finishLayerStepIfSuccessful_abs_workTapePos_le replay status' close entry _ _
      hextSpace ?_
    intro trace mid hr hh hs
    obtain ⟨initial, r, rfl, hi, _, _, hd, hw, _, hq⟩ := hcallback hr hh hs
    exact (hd.close_runBranch tm h expectedCount expectedTotal clock space width hq hw
      hexpected).2.2 sweepRadius (hspace trace initial hi)
  · intro trace out hr hh hreport
    rcases finishLayerStepIfSuccessful_trace_cases replay status' close entry trace out hh hr with
      bad | ⟨before, mid, after, last, ht, hm, hi, hs, hu, hl, rfl⟩
    · exact (bad hreport.1).elim
    obtain ⟨initial, r, rfl, hinit, hhalt, hstatus, hd, hw, hsaved, hq⟩ := hcallback hm hi hs
    obtain ⟨_, ⟨_, _, hall⟩, _⟩ := hd.close_runBranch tm h expectedCount expectedTotal
      clock space width hq hw hexpected
    obtain ⟨_, he⟩ := hall after last hu hl
    let tally : LayerTallyComparison := ⟨r, expectedCount, expectedTotal⟩
    have hpass : tally.passes = true := by
      have hb := hreport.2
      change last.tapes.workTapeSymbols (Fin.last m) = some true at hb
      rw [he] at hb
      exact (appendLayerTallyTape_reply_accepts _ tally).mp hb
    refine ⟨before, after, r, ht, ⟨initial, hinit, hhalt, hstatus, hd, hpass⟩, ?_⟩
    · have hAnswer : tally.reply = some r.tally.targetWeight := by
        simp [LayerTallyComparison.reply, hpass, tally]
      have hWord : (wrap last).tapes.workTapes (Fin.last m) =
          tapeOfList (encLayerWeightReply (some r.tally.targetWeight)) := by
        change last.tapes.workTapes (Fin.last m) = _
        rw [he]
        exact (appendLayerTallyTape_last _ (encLayerWeightReply tally.reply)).1.trans
          (congrArg (fun w => tapeOfList (encLayerWeightReply w)) hAnswer)
      have hLength : (encLayerWeightReply (some r.tally.targetWeight)).length ≤ width := by
        rw [← hAnswer]
        exact tally.reply_length_le.trans hw
      refine ⟨hWord, hLength, ?_⟩
      change ∃ words : Fin 6 → List Bool, _ ∧
        layerSweepWorkspaceWithStatus layout last = layerSweepLoadEntry layout words
      rw [he]
      change ∃ words : Fin 6 → List Bool, _ ∧
        layerSweepWorkspaceWithStatus layout
          (appendLayerTallyTape initial (encLayerWeightReply tally.reply)) =
            layerSweepLoadEntry layout words
      rw [hAnswer]
      exact hd.reentry _ width hsize hflag hw hLength hsaved
  · intro r before hr
    obtain ⟨mid, hm, hh, hs, hd, hpass⟩ := hr
    obtain ⟨r', hd', hw', _, hq'⟩ := hready before mid hm hh hs
    have hre : r' = r := hd'.register_eq hd
    subst r'
    obtain ⟨_, ⟨after, ha, hall⟩, _⟩ := hd.close_runBranch tm h expectedCount expectedTotal
      clock space width hq' hw' hexpected
    let initial := appendLayerTallyTape mid expected
    let last : AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState close) input :=
      appendLayerTallyTape ⟨mid.tapes.withState none, mid.stack⟩
        (LayerTallyComparison.replyWord ⟨r, expectedCount, expectedTotal⟩)
    have hbefore : replay.runBranch entry before = some initial := by rw [hrunEmbed, hm]; rfl
    have hstatus : initial.tapes.workTapeSymbols status' = some true :=
      (appendLayerTallyTape_symbol mid expected status).trans hs
    have hselect : Dispatch.selected (layerSucceededChoice status') initial = true :=
      beq_iff_eq.mpr hstatus
    let final := Dispatch.embed (State := CaseState) true last
    have hfinal : final.Halted := (Dispatch.embed_halted_iff true (State := CaseState) last).mpr rfl
    have hwrapHalted : (wrap last).Halted := by
      change final.tapes.state.map (Sum.inr : _ → State ⊕ _) = none
      exact congrArg (Option.map (Sum.inr : _ → State ⊕ _)) hfinal
    refine ⟨after, ⟨wrap last, ?_, hwrapHalted, ?_⟩, ?_⟩
    · apply (finishLayerStepIfSuccessful_runBranch_iff replay status' close entry final
        hfinal _).mpr
      refine ⟨before, initial, after, ?_⟩
      rw [hselect]
      exact ⟨last, rfl, hbefore, hh, ha, rfl⟩
    · constructor
      · exact (appendLayerTallyTape_symbol _ _ status).trans hs
      · exact (appendLayerTallyTape_reply_accepts _ ⟨r, expectedCount, expectedTotal⟩).mpr hpass
    · intro other out hout hhalt
      obtain ⟨last, hrun, hdone, _⟩ :=
        finishLayerStepIfSuccessful_suffix replay status' close hbefore hh hselect out hout hhalt
      exact (hall other last hrun hdone).1

open MultiTapeTM in
private theorem checkedNativeLayerSweep_finite {base capacity k : ℕ} {State Q : Type}
    [Finite State] [Finite Q]
    (sweep : CountingAuxPDA (base + 4 + capacity) Bool Bool State)
    (status : Fin (base + 4 + capacity)) (tm : MultiTapeTM (k + 1) Bool Q)
    (h : k ≤ capacity) :
    Finite (layerMachineState (checkedNativeLayerSweep sweep status tm h)) := by
  change Finite (State ⊕ Option (Σ b : Bool, LayerContinuationState _ b))
  let _ : Finite (layerMachineState (closeNativeLayerScan (base := base) tm h)) := by
    dsimp only [closeNativeLayerScan, updatePackedReplayRegister, layerMachineState]
    simp only [ite_true]
    infer_instance
  let _ : ∀ b, Finite (LayerContinuationState
    (layerMachineState (closeNativeLayerScan (base := base) tm h)) b) :=
    layerContinuationState_finite
  infer_instance

open MultiTapeTM in
private theorem checkedNativeLayerSweep_unique
    {core capacity k : ℕ} {State Q : Type} {layout : ReplayVisitLayout core}
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool State)
    (status : Fin (core + 2 + 4 + capacity)) (tm : MultiTapeTM (k + 1) Bool Q)
    (h : k ≤ capacity)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool State input)
    (seed flag : List Bool) (expectedCount expectedTotal width : ℕ)
    (weight : Option ℕ) :
    let m := core + 2 + 4 + capacity
    let lift := layerAppendEmbedding m
    let cursor := layerFrameLayout (core + 2) capacity 1
    let expected := encProd encNat encNat (expectedCount, expectedTotal)
    let checked := checkedNativeLayerSweep sweep status tm h
    let start := Sequential.left (runIfLayerStepSucceeded (lift status) (closeNativeLayerScan tm h))
      (appendLayerTallyTape cfg expected)
    let report (c : AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState checked) input) :=
      c.tapes.workTapeSymbols (lift status) = some true ∧
      c.tapes.workTapeSymbols (Fin.last m) = some true
    let qualifies (r : LayerScanRegisters) (trace : List ℕ) :=
      ∃ mid, sweep.runBranch cfg trace = some mid ∧ mid.Halted ∧
        mid.tapes.workTapeSymbols status = some true ∧
        NativeLayerScanData (N := N) layout mid r seed flag ∧
        LayerTallyComparison.passes ⟨r, expectedCount, expectedTotal⟩ = true
    let accepts (trace : List ℕ) (out : AuxPDA.Cfg (m + 1) Bool Bool
        (layerMachineState checked) input) :=
      checked.runBranch start trace = some out ∧ out.Halted ∧ report out
    (∀ trace out, accepts trace out → ∃ before after r, trace = before ++ (0 :: after) ∧
      qualifies r before ∧ NativeLayerSweepReply layout out width r.tally.targetWeight) →
    (∀ r before, qualifies r before →
      ∃ after, (∃ out, accepts (before ++ (0 :: after)) out) ∧
        ∀ other out, checked.runBranch start (before ++ (0 :: other)) = some out →
          out.Halted → other = after) →
    (∀ trace mid, sweep.runBranch cfg trace = some mid → mid.Halted →
      mid.tapes.workTapeSymbols status = some true →
      ∃ r, NativeLayerScanData (N := N) layout mid r seed flag) →
    let readTally (tape : ℤ → Option Bool) :=
      (encodedValueOnTape encLayerScanRegisters tape).elim ⟨0, 0, none⟩ LayerScanRegisters.tally
    let passes (trace : List ℕ) (mid : AuxPDA.Cfg m Bool Bool State input) :=
      sweep.runBranch cfg trace = some mid ∧ mid.Halted ∧
      mid.tapes.workTapeSymbols status = some true ∧
      (readTally (mid.tapes.workTapes cursor)).count = expectedCount ∧
      (readTally (mid.tapes.workTapes cursor)).total = expectedTotal
    (∃! trace, ∃ mid, passes trace mid) →
    (∀ trace mid, passes trace mid → (readTally (mid.tapes.workTapes cursor)).targetWeight =
      weight) →
    (∃! trace, ∃ out, accepts trace out) ∧
      ∀ trace out, accepts trace out →
        NativeLayerSweepReply layout out width weight := by
  intro m lift cursor expected checked start report qualifies accepts sound complete ready
    readTally passes unique readWeight
  have hdecode {mid : AuxPDA.Cfg m Bool Bool State input} {r}
      (hd : NativeLayerScanData (N := N) layout mid r seed flag) :
      readTally (mid.tapes.workTapes cursor) = r.tally := by
    change (encodedValueOnTape encLayerScanRegisters (mid.tapes.workTapes cursor)).elim _ _ = _
    rw [hd.cursor_word, encodedValueOnTape_eq]
    rfl
  have hpasses (r) (trace) (hr : qualifies r trace) :
      ∃ mid, passes trace mid ∧ readTally (mid.tapes.workTapes cursor) = r.tally := by
    obtain ⟨mid, hrun, hh, hs, hd, hc⟩ := hr
    obtain ⟨hn, ht⟩ : r.tally.count = expectedCount ∧ r.tally.total = expectedTotal := by
      simpa only [LayerTallyComparison.passes, Bool.and_eq_true, decide_eq_true_eq] using hc
    have he := hdecode hd
    exact ⟨mid, ⟨hrun, hh, hs, he ▸ hn, he ▸ ht⟩, he⟩
  obtain ⟨before, ⟨mid, hr, hh, hs, hn, ht⟩, hunique⟩ := unique
  obtain ⟨r, hd⟩ := ready before mid hr hh hs
  have hp : LayerTallyComparison.passes ⟨r, expectedCount, expectedTotal⟩ = true := by
    have he := hdecode hd
    simp [LayerTallyComparison.passes, ← he, hn, ht]
  obtain ⟨after, hafter, hdet⟩ := complete r before ⟨mid, hr, hh, hs, hd, hp⟩
  refine ⟨⟨before ++ (0 :: after), hafter, ?_⟩, ?_⟩
  · rintro trace ⟨out, hout⟩
    obtain ⟨b, a, r', rfl, hq, _⟩ := sound trace out hout
    obtain ⟨last, hl, _⟩ := hpasses r' b hq
    obtain rfl := hunique b ⟨last, hl⟩
    obtain rfl := hdet a out hout.1 hout.2.1
    rfl
  · intro trace out hout
    obtain ⟨b, a, r', _, hq, hreply⟩ := sound trace out hout
    obtain ⟨last, hl, he⟩ := hpasses r' b hq
    have hw := readWeight b last hl
    rw [he] at hw
    exact hw ▸ hreply

/-- Reserve one unary marker per cell of the reset radius. The extra digit covers
empty input as well as inputs with a nonempty binary length. -/
private def layerSweepResetMarker (factor length : ℕ) : List Bool :=
  List.replicate (factor * (length.size + 1)) true

private theorem layerSweepResetMarker_length_ge (factor length : ℕ) :
    factor * (length.log2 + 1) ≤ (layerSweepResetMarker factor length).length := by
  rw [layerSweepResetMarker, List.length_replicate]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log2_le_size _) _)

private theorem layerSweepResetMarker_length_le (factor length : ℕ) :
    (layerSweepResetMarker factor length).length ≤ 2 * factor * (length.log2 + 1) := by
  rw [layerSweepResetMarker, List.length_replicate]
  have hn := size_le_log2_add_one length
  calc
    _ ≤ factor * (2 * (length.log2 + 1)) := Nat.mul_le_mul_left factor (by omega)
    _ = _ := by ac_rfl

open MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- Materialize the unary marks of a count already bounded by the work-space budget. -/
private theorem computableInSpace_replicateTrue {A : Type} {encA : A ↪ List Bool}
    {count budget : A → ℕ} (hCount : ComputableInSpace count encA encNat budget)
    (hBound : count ≼ budget) :
    ComputableInSpace (fun a => List.replicate (count a) true) encA encBits budget :=
  (budget_comp (of_inO ComputableInO.natToUnary) hCount hBound).of_enc_eq fun _ => rfl

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem layerSweepResetMarker_inSpace {A : Type}
    (encA : A ↪ List Bool) (factor : ℕ) :
    ComputableInSpace (fun a => layerSweepResetMarker factor (encA a).length) encA encBits
      (fun a => (encA a).length.log2) := by
  let S (a : A) := (encA a).length.log2
  have hSize := budget_comp_linear natSize (inputLength encA)
  have hRadius : ComputableInSpace (fun a => factor * ((encA a).length.size + 1)) encA encNat S :=
    budget_natMul (budget_const factor) (budget_natAdd hSize (budget_const 1))
  have hBound : (fun a => factor * ((encA a).length.size + 1)) ≼ S := by
    refine ⟨2 * factor, fun a => ?_⟩
    simpa only [layerSweepResetMarker, List.length_replicate] using
      layerSweepResetMarker_length_le factor (encA a).length
  exact computableInSpace_replicateTrue hRadius hBound

open MultiTapeTM MultiTapeTM.ComputableInSpace AuxPDACompiler in
/-- One mark per nonfinal circuit layer. The cursor advances after each such scan and reads
a blank when the final layer is reached. -/
private theorem compiledLayerMarks_inSpace {A : Type} (encA : A ↪ List Bool)
    (timeFactor timeDegree : ℕ) :
    let budget (a : A) := (encA a).length.log2 + 1
    let t (a : A) := timeFactor * ((encA a).length + 1) ^ timeDegree
    let count (a : A) := 2 * compiledRounds (t a) + 3
    ComputableInSpace (fun a => List.replicate (count a) true) encA encBits budget ∧
      ∃ factor, ∀ a, count a ≤ factor * budget a := by
  intro budget t count
  obtain ⟨_, ht⟩ := compileAuxPDA_window_clock_inSpace encA 0 timeFactor timeDegree
  have hClock : ComputableInSpace t encA encNat budget := ht
  have hCount : ComputableInSpace count encA encNat budget :=
    budget_natAdd (budget_natMul (budget_const 2) (compiledRounds_inSpace hClock)) (budget_const 3)
  obtain ⟨C, hC⟩ := compiledRounds_le_budget hClock
  have hBound (a) : count a ≤ (4 * C + 3) * budget a := by
    change 2 * compiledRounds (t a) + 3 ≤ (4 * C + 3) * budget a
    have hRound : compiledRounds (t a) ≤ C * (budget a + 1) := hC a
    have hBudget : 1 ≤ budget a := Nat.succ_pos _
    have hScale : compiledRounds (t a) ≤ 2 * (C * budget a) := calc
      _ ≤ C * (budget a + 1) := hRound
      _ ≤ C * (2 * budget a) :=
        Nat.mul_le_mul_left C (show budget a + 1 ≤ 2 * budget a by omega)
      _ = 2 * (C * budget a) := by rw [← Nat.mul_assoc, Nat.mul_comm C 2, Nat.mul_assoc]
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  refine ⟨computableInSpace_replicateTrue hCount ?_, 4 * C + 3, hBound⟩
  exact .of_le_linear (4 * C + 3) 0 fun a => by
    simpa only [Nat.add_zero] using hBound a

open AuxPDACompiler in
private theorem compiledLayerCount_polynomiallyBounded {time : ℕ → ℕ}
    (hTime : Cslib.PolynomiallyBounded time) :
    Cslib.PolynomiallyBounded (fun n => 2 * compiledRounds (time n) + 4) := by
  let const := Cslib.PolynomiallyBounded.const
  apply ((const 12).mul (((const 4).mul hTime).add (const 4))).add (const 4) |>.mono_of_le
  intro n
  have h := Nat.log2_le_self (4 * time n + 3)
  change 2 * (6 * ((4 * time n + 3).log2 + 1)) + 4 ≤ 12 * (4 * time n + 4) + 4
  omega

/-- A positive logarithmic scale also pays for the constant padding cost. -/
private theorem layerQueryPadding_le_scale (factor L : ℕ) (hL : 1 ≤ L) :
    layerQueryPadding (factor * L) ≤ (96 * factor + 96) * L := by
  simp only [layerQueryPadding, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
  exact Nat.add_le_add_left
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 96 hL) _

/-- If the width and query and replay spaces scale with `L`, so does the sweep radius. -/
private theorem compiledLayerRadius_le (factor querySpace replaySpace tapes L : ℕ)
    (hL : 1 ≤ L) :
    compiledLayerRadius (factor * L) (querySpace * L) (replaySpace * L) tapes ≤
      (replaySpace + 2 * querySpace + 2 * tapes + 288 * (factor + 1) + 3) * L := by
  have hp := layerQueryPadding_le_scale factor L hL
  have ht := Nat.mul_le_mul_left tapes hL
  simp only [compiledLayerRadius, Nat.add_mul, Nat.mul_assoc]
  simp only [Nat.mul_assoc, Nat.add_mul, Nat.mul_one] at hp ht
  omega

open AuxPDA AuxPDACompiler MultiTapeTM in
/-- A fixed counting AuxPDA loads a stored request and runs the checked layer sweep.
With an isolating seed and the correct tally, exactly one complete trace sets both
acceptance flags and supplies the target's minimum weight. The resource bounds include
the loader and apply to every branch. The returned words fit in the same entry budget,
and the replay status tape has no contents outside the stated logarithmic window. -/
private theorem exists_compiledNativeLayerScan {A : Type} {encA : A ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (spaceWindow timeFactor timeDegree : ℕ) :
    let n (a : A) := (encA a).length
    let s (n : ℕ) := spaceWindow * (n.log2 + 1)
    let t (n : ℕ) := timeFactor * (n + 1) ^ timeDegree
    let count (n : ℕ) := compiledGateCount mStack mState k n (s n) (t n)
    let C (a : A) := compileAuxPDA M eStack eState (encA a) (s (n a)) (t (n a))
    let depth := depthConstant timeFactor timeDegree
    let bound (n : ℕ) := compiledLayerWeightBound (count n) depth
    ∃ (core capacity : ℕ) (layout : ReplayVisitLayout core) (Control : Type)
      (machine : CountingAuxPDA (core + 2 + 4 + capacity + 1) Bool Bool Control)
      (clock : ℕ → ℕ) (spaceFactor wordFactor : ℕ),
      let m := core + 2 + 4 + capacity
      let lift := layerAppendEmbedding m
      let status := lift (layerReplayTapes core capacity layout.gate.status)
      let replyWidth (a : A) := Nat.mul wordFactor (Nat.succ (Nat.log2 (encA a).length))
      Finite Control ∧ Cslib.PolynomiallyBounded clock ∧
        (∀ i, |layout.origin i| ≤ 1) ∧
        ∀ (a : A) (level : ℕ) (target : LayerGate (C a) level)
          (seed : Fin (Cslib.Code.JustesenFamily.codeLength (count (n a)) 0) → Bool)
          (expectedCount expectedTotal : ℕ) (incoming : Fin 6 → List Bool),
          expectedCount ≤ count (n a) → expectedTotal ≤ count (n a) * bound (n a) →
          let request : LayerSweepRequest :=
            ⟨count (n a), level, target.val.val, List.ofFn seed, expectedCount, expectedTotal⟩
          let start := Sequential.start machine (layerSweepLoadEntry layout incoming)
          let w := (C a).generatedGateWeight seed
          let reference := LayerTranscript.minimum (C a) level w
          let result (trace : List ℕ) (out : AuxPDA.Cfg (m + 1) Bool Bool Control (encA a)) :=
            machine.runBranch start trace = some out ∧ out.Halted ∧
              out.tapes.workTapeSymbols status = some true ∧
              out.tapes.workTapeSymbols (Fin.last m) = some true
          incoming 5 = encLayerSweepRequest request →
          (∀ slot, slot ≠ 5 → (incoming slot).length ≤ 3 * replyWidth a) →
          machine.HaltsWithin (clock (n a)) start ∧
            (∀ trace out, machine.runBranch start trace = some out →
              ∀ i, |out.tapes.workTapePos i| ≤ (spaceFactor * ((n a).log2 + 1) : ℕ)) ∧
            (∀ trace out, result trace out →
              (∃ weight, NativeLayerSweepReply layout out (replyWidth a) weight) ∧
              ∀ cell, ((layerSweepResetMarker spaceFactor (n a)).length : ℤ) < |cell| →
                out.tapes.workTapes status cell = none) ∧
            ((∀ g : LayerGate (C a) level, (C a).Eval g.val →
              ∃! p : ProofTree (C a) g.val, IsMinOn (ProofTree.weight w) Set.univ p) →
              expectedCount = reference.selected.card →
              expectedTotal = ∑ g ∈ reference.selected, reference.weightAt w g →
              (∃! trace, ∃ out, result trace out) ∧
              ∀ trace out, result trace out →
                NativeLayerSweepReply layout out
                  (replyWidth a) ((reference target).map (ProofTree.weight w))) := by
  intro n s t count C depth bound
  let const := Cslib.PolynomiallyBounded.const
  let layers (n : ℕ) := 2 * compiledRounds (t n) + 4
  have hcount : Cslib.PolynomiallyBounded count :=
    compileAuxPDA_gateCount_polynomiallyBounded mStack mState k spaceWindow timeFactor timeDegree
  have hbound : Cslib.PolynomiallyBounded bound := compiledLayerWeightBound_poly hcount depth
  have htime : Cslib.PolynomiallyBounded t :=
    (const timeFactor).mul ((Cslib.PolynomiallyBounded.id.add (const 1)).pow timeDegree)
  have hlayers : Cslib.PolynomiallyBounded layers := compiledLayerCount_polynomiallyBounded htime
  obtain ⟨factor, hwidth⟩ := exists_compiledLayerWordFactor count bound layers hcount hbound hlayers
  obtain ⟨core, Replay, fReplay, layout, replay, replayClock, replaySpace,
    replayClockPoly, horigin, runRoot⟩ :=
      exists_compiledReplayRoot (encA := encA) M eStack eState
        spaceWindow timeFactor timeDegree
  obtain ⟨kc, ks, kz, kr, km, Qc, Qs, Qz, Qr, Qm, fc, fs, fz, fr, fm, cursorTM, skipTM,
    resetTM, recordTM, moreTM, queryClock, querySpace, queryClockPoly, runQueries⟩ :=
      exists_compiledLayerQueries encA M eStack eState spaceWindow timeFactor timeDegree factor
  obtain ⟨kt, Qt, ft, closeTM, closeSteps, closeDegree, closeSpace, runClose⟩ :=
    exists_layerTallyComparisonQuery encA (3 * factor + 1)
  obtain ⟨loadWork, entryQuery, loadClock, loadSpace, loadOutput, loadClockPoly, runLoader⟩ :=
    exists_layerSweepEntryQueries encA (3 * factor)
  let capacity := kc + ks + kz + kr + km + kt + loadWork
  let query (slot : Fin 6) : LayerSweepEntryQuery capacity :=
    { entryQuery slot with fits := (entryQuery slot).fits.trans (Nat.le_add_left _ _) }
  have hc : kc ≤ capacity := by dsimp [capacity]; omega
  have hs : ks ≤ capacity := by dsimp [capacity]; omega
  have hz : kz ≤ capacity := by dsimp [capacity]; omega
  have hr : kr ≤ capacity := by dsimp [capacity]; omega
  have hm : km ≤ capacity := by dsimp [capacity]; omega
  have ht : kt ≤ capacity := by dsimp [capacity]; omega
  let m := core + 2 + 4 + capacity
  let width (n : ℕ) := factor * (n.log2 + 1)
  let pad (n : ℕ) := layerQueryPadding (width n)
  let sweepClock (n : ℕ) :=
    compiledLayerClock (count n) (width n) (queryClock n) (replayClock n)
  let closeClock (n : ℕ) := closeSteps * (n + 1) ^ closeDegree
  let clock (n : ℕ) := sweepClock n + (max (closeClock n + pad n) 1 + 1)
  let sweepFactor := replaySpace + 2 * querySpace + 2 * m + 288 * (factor + 1) + 3
  let radiusFactor := sweepFactor + closeSpace + (m + 1) + 96 * (factor + 1) + 1
  let loadWidthFactor := max (3 * factor) loadOutput
  let loadWidth (n : ℕ) := loadWidthFactor * (n.log2 + 1)
  let loadPadding (n : ℕ) := layerQueryPadding (loadWidth n)
  let callClock (n : ℕ) := 6 * (loadClock n + loadPadding n) + 1 + clock n
  let callFactor := max radiusFactor (loadSpace + (m + 1) + 96 * (loadWidthFactor + 1) + 2)
  have hpad : Cslib.PolynomiallyBounded pad := layerQueryPadding_polynomiallyBounded factor
  have hsweepClock : Cslib.PolynomiallyBounded sweepClock := by
    change Cslib.PolynomiallyBounded (fun n => count n *
      (3 * queryClock n + replayClock n + 4 * pad n + 3 +
        (max (queryClock n + pad n) 1 + 1) + 1) + 1)
    fun_prop
  have hcloseClock : Cslib.PolynomiallyBounded closeClock := by
    dsimp only [closeClock]
    fun_prop
  have hclock : Cslib.PolynomiallyBounded clock := by
    dsimp only [clock]
    fun_prop
  have hLoadPad : Cslib.PolynomiallyBounded loadPadding :=
    layerQueryPadding_polynomiallyBounded loadWidthFactor
  have hCallClock : Cslib.PolynomiallyBounded callClock := by
    dsimp only [callClock]
    fun_prop
  let sweepRadius (n : ℕ) :=
    compiledLayerRadius (width n) (querySpace * (n.log2 + 1)) (replaySpace * (n.log2 + 1)) m
  let radius (n : ℕ) := max (sweepRadius n + 1)
    (sweepRadius n + closeSpace * (n.log2 + 1) + (m + 1 - (kt + 1 + 1)) + pad n)
  have hSweepRadius (n : ℕ) : radius n ≤ radiusFactor * (n.log2 + 1) := by
    let L := n.log2 + 1
    have hL : 1 ≤ L := Nat.succ_pos _
    have hp : pad n ≤ 96 * (factor + 1) * L := by
      simpa only [Nat.mul_add, Nat.mul_one] using layerQueryPadding_le_scale factor L hL
    have hSweep : sweepRadius n ≤ sweepFactor * L :=
      compiledLayerRadius_le factor querySpace replaySpace m L hL
    have hExtra : m + 1 - (kt + 1 + 1) ≤ (m + 1) * L :=
      (Nat.sub_le _ _).trans (by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (m + 1) hL)
    change max (sweepRadius n + 1)
      (sweepRadius n + closeSpace * L + (m + 1 - (kt + 1 + 1)) + pad n) ≤ radiusFactor * L
    simp only [sweepFactor, Nat.add_mul, Nat.mul_assoc] at hSweep
    simp only [Nat.mul_assoc, Nat.add_mul] at hp hExtra
    simp only [radiusFactor, sweepFactor, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    omega
  let callRadius (n : ℕ) := max
    (1 + loadSpace * (n.log2 + 1) + (m + 1) + loadPadding n + 1) (radius n)
  have hCallRadius (n : ℕ) : callRadius n ≤ callFactor * (n.log2 + 1) := by
    let L := n.log2 + 1
    have hL : 1 ≤ L := Nat.succ_pos _
    have hTape : m + 1 ≤ (m + 1) * L := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (m + 1) hL
    have hPad : loadPadding n ≤ 96 * (loadWidthFactor + 1) * L := by
      simpa only [Nat.mul_add, Nat.mul_one] using layerQueryPadding_le_scale loadWidthFactor L hL
    have hLeft :
        1 + loadSpace * L + (m + 1) + loadPadding n + 1 ≤
          (loadSpace + (m + 1) + 96 * (loadWidthFactor + 1) + 2) * L := by
      calc
        _ ≤ L + loadSpace * L + (m + 1) * L + 96 * (loadWidthFactor + 1) * L + L :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hL le_rfl) hTape) hPad) hL
        _ = _ := by simp only [Nat.add_mul]; omega
    exact max_le (hLeft.trans (Nat.mul_le_mul_right L (le_max_right _ _)))
      ((hSweepRadius n).trans (Nat.mul_le_mul_right L (le_max_left _ _)))
  let _ : Finite Replay := fReplay
  let _ : Finite Qc := fc
  let _ : Finite Qs := fs
  let _ : Finite Qz := fz
  let _ : Finite Qr := fr
  let _ : Finite Qm := fm
  let _ : Finite Qt := ft
  let gate := (nativeLayerScanGate replay layout cursorTM skipTM resetTM recordTM hc hs hz hr).2
  let body := nativeLayerScanBody gate layout.gate.status moreTM hm
  let scan := nativeLayerScan replay layout cursorTM skipTM resetTM recordTM moreTM hc hs hz hr hm
  let status := layerReplayTapes core capacity layout.gate.status
  let machine := checkedNativeLayerSweep scan.2 status closeTM ht
  let _ : Finite scan.1 :=
    nativeLayerScan_finite replay layout cursorTM skipTM resetTM recordTM moreTM hc hs hz hr hm
  let _ : Finite (layerMachineState machine) :=
    checkedNativeLayerSweep_finite scan.2 status closeTM ht
  let loader := loadNativeLayerSweep layout query
  let _ : Finite loader.1 := loadNativeLayerSweep_finite layout query
  let call := loader.2.seq machine
  refine ⟨core, capacity, layout, layerMachineState call, call, callClock, callFactor, factor,
    inferInstanceAs (Finite (loader.1 ⊕ layerMachineState machine)), hCallClock,
    horigin, ?_⟩
  intro a level target seed expectedCount expectedTotal incoming hCount hTotal
    request start w reference result hRequest hIncoming
  let length := n a
  let cfg : AuxPDA.Cfg m Bool Bool (layerMachineState body) (encA a) :=
    initialNativeLayerScan layout request.limit request.level request.target request.seed
  let expected := request.entryWord .expectedTally
  have hcfg := initialNativeLayerScan_ready (input := encA a) (capacity := capacity)
    (S := layerMachineState body) layout target (List.ofFn seed) (bound length)
  let readWidth := replayWeightWordWidth (count length) (bound length)
  have hdepth (g : Fin (count length)) :
      (C a).andLevel g ≤ depth * ((count length).log2 + 1) :=
    compileAuxPDA_andLevel_le_log_gateCount M eStack eState (encA a) _ _ timeFactor timeDegree
      le_rfl g
  have hlevel : level ≤ layers length := target.property ▸
    compiledLayer_index_le M eStack eState (encA a) (s length) (t length) target.val
  obtain ⟨hcountSize, hweightWidth, hTallyWidth, hregWidth⟩ := hwidth length
  obtain ⟨checkCursor, checkSkip, checkReset, checkRecord, checkMore⟩ := runQueries a
  obtain ⟨hsweep, hprefix, hfinal, hresult⟩ := compiledLayerScan_of_width layout replay horigin
    cursorTM skipTM resetTM recordTM moreTM hc hs hz hr hm (C a) w target (List.ofFn seed)
    (bound length) readWidth (width length) (queryClock length)
    (querySpace * (length.log2 + 1)) (replayClock length) (replaySpace * (length.log2 + 1))
    hcountSize (fun g p => generatedProofTree_weight_le (C a) depth hdepth seed p)
    (fun r hlimit hlayer htarget hb =>
      hregWidth r hlimit (hlayer.symm ▸ hlevel) (htarget.symm ▸ target.val.isLt) hb)
    (fun total hb => (length_encReplayWeightState_le seed hb).trans hweightWidth)
    checkCursor checkSkip checkReset checkRecord checkMore
    (fun g root hready hstate hword => compiledLayerRoot_at_entry layout replay horigin
      (C a) g w (List.ofFn seed) (bound length) readWidth (replayClock length)
      (replaySpace * (length.log2 + 1)) (runRoot a g seed) root hready hstate hword)
    cfg hcfg
  let L := length.log2 + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hExpected : expected.length ≤ width length :=
    (layerExpectedTally_length_le hCount hTotal).trans hTallyWidth
  have hReady trace (mid : AuxPDA.Cfg m Bool Bool scan.1 (encA a))
      (hrun : scan.2.runBranch (Loop.check cfg) trace = some mid)
      (hh : mid.Halted) (hs : mid.tapes.workTapeSymbols status = some true) :
      ∃ r, NativeLayerScanData (N := count length) layout mid r (List.ofFn seed) (encBool false) ∧
        (encLayerScanRegisters r).length ≤ width length ∧
        (∃ total, nativeLayerHasWeight layout mid (List.ofFn seed) total ∧
          (encReplayWeightState ⟨List.ofFn seed, total⟩).length ≤ width length) ∧
        ReplayBufferedQuery closeTM (encA a) (encLayerTallyComparison ⟨r, expectedCount,
          expectedTotal⟩) (LayerTallyComparison.replyWord ⟨r, expectedCount, expectedTotal⟩)
          (closeClock length) (closeSpace * L) := by
    obtain ⟨final, r, rfl, hInv, hcursor⟩ := hfinal trace mid hrun hh hs
    have hflag : decide (r.cursor < r.limit) = false := by rw [hcursor, hInv.limit]; simp
    have hd := hInv.tapes.withState (none : Option scan.1)
    rw [hflag] at hd
    have hw := hregWidth r hInv.limit (hInv.layer.symm ▸ hlevel)
      (hInv.target_eq.symm ▸ target.val.isLt) hInv.bounded
    obtain ⟨total, hbound, hword⟩ := hInv.saved
    refine ⟨r, hd, hw, ⟨total, hword, (length_encReplayWeightState_le seed hbound).trans
      hweightWidth⟩, runClose _ a ?_⟩
    have hWord := layerTallyComparison_word_bounds ⟨r, expectedCount, expectedTotal⟩
      (width length) hw hExpected
    refine hWord.trans ?_
    change 3 * (factor * L) + 1 ≤ (3 * factor + 1) * L
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  have hFlagWidth : (encBool false).length ≤ width length := by
    rw [encBool_apply, List.length_singleton]
    exact (Nat.le_add_left 1 _).trans hTallyWidth
  obtain ⟨hTime, hHeads, hSound, hComplete⟩ :=
    checkedNativeLayerSweep_correct scan.2 status closeTM ht (Loop.check cfg)
      (List.ofFn seed) (encBool false) expectedCount expectedTotal
      (sweepClock length) (sweepRadius length) (closeClock length) (closeSpace * L)
      (width length) hcountSize hFlagWidth
      hsweep hprefix hReady hExpected
  let sweepStart := Sequential.start machine
    (request.initialCfg (input := encA a) (S := Unit) layout)
  have hStart : sweepStart = Sequential.left
      (runIfLayerStepSucceeded (layerAppendEmbedding m status) (closeNativeLayerScan closeTM ht))
      (appendLayerTallyTape (Loop.check cfg) expected) := by
    rw [show sweepStart = Sequential.start
      ((scan.2.extendTapes (layerAppendEmbedding m)).seq
        (runIfLayerStepSucceeded (layerAppendEmbedding m status) (closeNativeLayerScan closeTM ht)))
      (request.initialCfg (input := encA a) (S := Unit) layout) from rfl, Sequential.start_seq]
    congr 1
    refine AuxPDA.Cfg.ext (Cfg.ext ?_ rfl rfl rfl rfl) rfl
    change some scan.2.q₀ = some none
    simp only [scan, nativeLayerScan, runNativeLayerScan, repeatWhile_q₀]
  have hRequestWidth : (encLayerSweepRequest request).length ≤ 3 * width length := by
    have hR := hregWidth (initialLayerScanRegisters (count length) level target.val.val) rfl
      hlevel target.val.isLt hcfg.bounded
    have hSeed := (length_encReplayWeightState_le seed (Nat.zero_le (bound length))).trans
      hweightWidth
    change (encLayerSweepRequest request).length ≤ 3 * width length
    refine request.length_le.trans (le_trans ?_ (show
      width length + width length + width length ≤ 3 * width length by omega))
    exact Nat.add_le_add (Nat.add_le_add hR hSeed) hExpected
  have hInputWidth : 3 * width length ≤ loadWidth length := by
    change 3 * (factor * L) ≤ loadWidthFactor * L
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right L (le_max_left _ _)
  have hEntryHeads :
      ∀ i, |(request.initialCfg (capacity := capacity) (S := Unit) layout
        (input := encA a)).tapes.workTapePos i| ≤ (1 : ℤ) :=
    appendLayerTallyTape_abs_workTapePos_le cfg expected (hcfg.tapes.compiled_head_bound horigin)
  have hLoader := runLoader request a ((Nat.mul_assoc 3 factor L) ▸ hRequestWidth)
  have hIncomingWidth (slot : Fin 6) : (incoming slot).length ≤ loadWidth length := by
    by_cases he : slot = 5
    · rw [he, hRequest]
      exact hRequestWidth.trans hInputWidth
    · exact (hIncoming slot he).trans hInputWidth
  have hSweepTime : machine.HaltsWithin (clock length) sweepStart := by
    rw [hStart]
    exact hTime
  obtain ⟨hCallTime, hCallHeads, prefixTrace, hCallTrace⟩ :=
    loadNativeLayerSweep_then layout target query machine (List.ofFn seed)
      expectedCount expectedTotal incoming (loadClock length) (loadSpace * L) (loadWidth length) 1
      (clock length) (radius length) hRequest (hRequestWidth.trans hInputWidth) hIncomingWidth
      (fun slot => (hLoader slot).2.trans (Nat.mul_le_mul_right L (le_max_right _ _)))
      hEntryHeads (fun slot => (hLoader slot).1) hSweepTime
      (fun trace out hr => hHeads trace out (hStart ▸ hr))
  have hCallTail (trace out) (hOut : result trace out) :
      ∃ suffix reply, trace = prefixTrace ++ suffix ∧
        machine.runBranch sweepStart suffix = some reply ∧ reply.Halted ∧
        reply.tapes.workTapeSymbols (layerAppendEmbedding m status) = some true ∧
        reply.tapes.workTapeSymbols (Fin.last m) = some true ∧ Sequential.right reply = out := by
    obtain ⟨suffix, reply, he, hr, hh, rfl⟩ := (hCallTrace trace out hOut.2.1).mp hOut.1
    exact ⟨suffix, reply, he, hr, hh, hOut.2.2.1, hOut.2.2.2, rfl⟩
  have hRadius : callRadius length ≤ callFactor * L := hCallRadius length
  refine ⟨hCallTime, ?_, ?_, ?_⟩
  · intro trace out hr i
    exact (hCallHeads trace out hr i).trans (Int.ofNat_le.mpr hRadius)
  · intro trace out hOut
    constructor
    · obtain ⟨tail, readback, _, hb, hd, hs, hq, rfl⟩ := hCallTail trace out hOut
      obtain ⟨_, _, r, _, _, hw⟩ := hSound tail readback (hStart ▸ hb) hd ⟨hs, hq⟩
      exact ⟨r.tally.targetWeight, hw.word, hw.width_le, hw.workspace⟩
    · intro cell hCell
      let tape := layerSweepStatusTape layout capacity
      have hMarker := hRadius.trans (layerSweepResetMarker_length_ge callFactor length)
      have hall : ∀ initialTrace reached, call.runBranch start initialTrace = some reached →
          cell ≠ reached.tapes.workTapePos tape := by
        intro initialTrace reached hr he
        have hp := (hCallHeads initialTrace reached hr tape).trans (Int.ofNat_le.mpr hMarker)
        rw [← he] at hp
        exact (not_le_of_gt hCell) hp
      change out.tapes.workTapes tape cell = none
      rw [call.runBranch_workTapes_eq_of_unvisited hOut.1 tape cell hall]
      change (layerSweepLoadEntry (input := encA a) layout incoming).tapes.workTapes tape cell =
        none
      apply layerSweepLoadEntry_status_blank layout incoming
      intro hc
      rw [hc, abs_zero] at hCell
      exact (not_lt_of_ge (Int.natCast_nonneg _)) hCell
  · intro hIso heCount heTotal
    obtain ⟨hUnique, hWeight⟩ := hresult hIso
    have hRealized := checkedNativeLayerSweep_unique (N := count length) (layout := layout)
      scan.2 status closeTM ht (Loop.check cfg)
      (List.ofFn seed) (encBool false) expectedCount expectedTotal (width length)
      ((reference target).map (ProofTree.weight w))
      (fun trace out hOut => hSound trace out hOut.1 hOut.2.1 hOut.2.2) hComplete
      (fun trace mid hr hh hs => by
        obtain ⟨r, hd, _, _, _⟩ := hReady trace mid hr hh hs
        exact ⟨r, hd⟩)
      (by simpa only [heCount, heTotal] using hUnique)
      (by simpa only [heCount, heTotal] using hWeight)
    obtain ⟨⟨suffix, ⟨reply, hr, hh, hStatus, hReply⟩, unique⟩, reads⟩ := hRealized
    have hHalted : (Sequential.right (First := loader.1) reply).Halted := by
      change reply.tapes.state = none at hh
      change Option.map Sum.inr reply.tapes.state = none
      rw [hh]
      rfl
    refine ⟨⟨prefixTrace ++ suffix, ⟨Sequential.right reply, ?_, hHalted, hStatus, hReply⟩,
      ?_⟩, ?_⟩
    · have hSweepRun : machine.runBranch sweepStart suffix = some reply := by
        rw [hStart]
        exact hr
      exact (hCallTrace _ _ hHalted).mpr ⟨suffix, reply, rfl, hSweepRun, hh, rfl⟩
    · rintro trace ⟨out, hOut⟩
      obtain ⟨tail, readback, rfl, hb, hd, hs, hq, _⟩ := hCallTail trace out hOut
      exact congrArg (prefixTrace ++ ·) (unique tail ⟨readback, hStart ▸ hb, hd, hs, hq⟩)
    · intro trace out hOut
      obtain ⟨tail, readback, _, hb, hd, hs, hq, rfl⟩ := hCallTail trace out hOut
      obtain ⟨hword, hwidth, hworkspace⟩ := reads tail readback ⟨hStart ▸ hb, hd, hs, hq⟩
      exact ⟨hword, hwidth, hworkspace⟩

open MultiTapeTM in
/-- A deterministic writer followed by a sweep on selected tapes. The writer establishes
the entry configuration. The sweep preserves all tapes outside its selected layout. -/
private theorem nativeLayerSweepAfterSetup_correct {small big : ℕ} {Cold Ready Init State : Type}
    (embedInto : Fin small ↪ Fin big) (extra : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ)
    (writer : CountingAuxPDA big Bool Bool Init) (sweep : CountingAuxPDA small Bool Bool State)
    (cold : AuxPDA.Cfg big Bool Bool Cold input) (marked : AuxPDA.Cfg small Bool Bool Ready input)
    (writerClock sweepClock radius : ℕ)
    (hExtra : ∀ i, |heads i| ≤ (radius : ℤ))
    (det : ∀ c : AuxPDA.Cfg big Bool Bool Init input, (writer.actions c).length ≤ 1) :
    let setup := Sequential.start writer cold
    let ready := Sequential.start sweep marked
    let loaded : AuxPDA.Cfg big Bool Bool Init input :=
      ⟨(marked.embedTapes embedInto extra heads).tapes.withState none, marked.stack⟩
    writer.HaltsWithin writerClock setup →
    (∃ trace, writer.runBranch setup trace = some loaded) →
    (∀ trace out, writer.runBranch setup trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    sweep.HaltsWithin sweepClock ready →
    (∀ trace out, sweep.runBranch ready trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    let program := writer.seq (sweep.extendTapes embedInto)
    let entry := Sequential.start program cold
    program.HaltsWithin (writerClock + sweepClock) entry ∧
      (∀ trace out, program.runBranch entry trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) ∧
      ∃ setupTrace, ∀ trace out, out.Halted →
        (program.runBranch entry trace = some out ↔
          ∃ tail reached, trace = setupTrace ++ tail ∧
            sweep.runBranch ready tail = some reached ∧ reached.Halted ∧
            out = Sequential.right (reached.embedTapes embedInto extra heads)) := by
  intro setup ready loaded hWriter ⟨setupTrace, hSetup⟩ hWriterHeads hSweep hSweepHeads
    program entry
  let extended := sweep.extendTapes embedInto
  let carry (c : AuxPDA.Cfg small Bool Bool State input) := c.embedTapes embedInto extra heads
  let readyLarge := carry ready
  have hEntry : entry = Sequential.left extended setup := by
    exact Sequential.start_seq writer extended _
  have hLoaded : Sequential.start extended loaded = readyLarge := rfl
  have hStop : loaded.Halted := rfl
  have hFinish : ∀ trace out, writer.runBranch setup trace = some out → out.Halted →
      out = loaded := by
    intro trace out hr hh
    have he := runBranch_unique_of_actions_length_le_one writer det hr hSetup hh hStop
    rw [he, hSetup] at hr
    exact Option.some.inj hr.symm
  have hLargeClock : extended.HaltsWithin sweepClock readyLarge :=
    hSweep.embedTapes embedInto extra heads
  have hRun (tail : List ℕ) :
      extended.runBranch readyLarge tail = (sweep.runBranch ready tail).map
        carry :=
    sweep.runBranch_embedTapes embedInto extra heads ready tail
  refine ⟨?_, ?_, setupTrace, ?_⟩
  · rw [hEntry]
    exact Sequential.haltsWithin_left_of_deterministic_first writer extended det hWriter hSetup
      hStop (hLoaded.symm ▸ hLargeClock)
  · intro trace c hr
    rw [hEntry] at hr
    apply Sequential.runBranch_workTapePos writer extended setup
      (fun pos => ∀ i, |pos i| ≤ (radius : ℤ)) hWriterHeads _ hr
    intro before mid hb hh tail out ht
    rw [hFinish before mid hb hh, hLoaded, hRun] at ht
    obtain ⟨small, hs, rfl⟩ := Option.map_eq_some_iff.mp ht
    exact abs_workTapePos_embed_le embedInto small.tapes extra heads radius
      (hSweepHeads tail small hs) (fun i _ => hExtra i)
  · intro trace out hh
    rw [hEntry, Sequential.runBranch_eq_some_iff_halted_after_deterministic_first writer extended
      det hSetup hStop out hh trace, hLoaded]
    constructor
    · rintro ⟨tail, final, he, ht, hfinal, rfl⟩
      rw [hRun] at ht
      obtain ⟨small, hs, rfl⟩ := Option.map_eq_some_iff.mp ht
      exact ⟨tail, small, he, hs, hfinal, rfl⟩
    · rintro ⟨tail, reached, he, hr, hhalt, rfl⟩
      exact ⟨tail, carry reached, he, by rw [hRun, hr, Option.map_some], hhalt, rfl⟩

open MultiTapeTM in
private theorem layerSweepLoadEntry_replace {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (incoming : Fin 6 → List Bool)
    (slot : Fin 6) (word : List Bool) :
    let old := layerSweepLoadEntry (input := input) (capacity := capacity) layout incoming
    let next := layerSweepLoadEntry (input := input) (capacity := capacity) layout
      (Function.update incoming slot word)
    next.tapes.workTapes = Function.update old.tapes.workTapes
      (layerSweepEntryDestination layout capacity slot) (tapeOfList word) := by
  intro old next
  let dest := layerSweepEntryDestination layout capacity
  let empty := layerSweepEntryRequest
  funext tape
  by_cases ht : tape ∈ Set.range dest
  · obtain ⟨j, rfl⟩ := ht
    rw [show next.tapes.workTapes (dest j) = tapeOfList (Function.update incoming slot word j)
      from empty.loadingCfg_pending layout _ j (Nat.zero_le _)]
    by_cases hj : j = slot
    · subst j
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj,
        Function.update_of_ne ((layerSweepEntry_destination_injective layout).ne hj)]
      exact (empty.loadingCfg_pending layout incoming j (Nat.zero_le _)).symm
  · rw [Function.update_of_ne (fun h => ht ⟨slot, h.symm⟩)]
    exact (empty.loadingCfg_preserves layout _ 0 tape ht).trans
      (empty.loadingCfg_preserves layout incoming 0 tape ht).symm

private theorem replaceLayerSweepEntry_embedded {core capacity big : ℕ}
    (layout : ReplayVisitLayout core) (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big)
    (extras : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ)
    (incoming : Fin 6 → List Bool) (marker : List Bool) (slot : Fin 6) (word : List Bool) :
    let lift := layerAppendEmbedding (core + 2 + 4 + capacity + 1)
    let old := layerSweepLoadEntry (input := input) (capacity := capacity) layout incoming
    let next := layerSweepLoadEntry (input := input) (capacity := capacity) layout
      (Function.update incoming slot word)
    let before := (appendLayerTallyTape old marker).embedTapes pad extras heads
    let after := (appendLayerTallyTape next marker).embedTapes pad extras heads
    after.tapes.workTapes = Function.update before.tapes.workTapes
      (pad (lift (layerSweepEntryDestination layout capacity slot))) (tapeOfList word) := by
  intro lift old next before after
  let dest := layerSweepEntryDestination layout capacity slot
  let blank : Fin (core + 2 + 4 + capacity + 1 + 1) → ℤ := fun _ => 0
  have hwork := embed_workTapes_replace lift old.tapes next.tapes (fun _ => tapeOfList marker)
    blank dest (tapeOfList word) (layerSweepLoadEntry_replace layout incoming slot word)
  exact embed_workTapes_replace pad (appendLayerTallyTape old marker).tapes
    (appendLayerTallyTape next marker).tapes extras heads (lift dest) (tapeOfList word) hwork

open MultiTapeTM in
/-- Copy the request from a caller tape, then invoke the sweep with its marker retained. -/
private noncomputable def nativeLayerSweepNextCall {m big : ℕ} {S : Type}
    (pad : Fin (m + 1) ↪ Fin big) (copy : Fin 3 ↪ Fin big)
    (sweep : CountingAuxPDA (m + 1) Bool Bool S) :=
  (ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (replaceWorkWord copy true))).seq
    (sweep.extendTapes pad)

open MultiTapeTM in
private theorem nativeLayerSweepNextCall_finite {m big : ℕ} {S : Type} [Finite S]
    (pad : Fin (m + 1) ↪ Fin big) (copy : Fin 3 ↪ Fin big)
    (sweep : CountingAuxPDA (m + 1) Bool Bool S) :
    Finite (layerMachineState (nativeLayerSweepNextCall pad copy sweep)) := by
  dsimp only [nativeLayerSweepNextCall, replaceWorkWord, layerMachineState]
  infer_instance

/-- A deterministic setup contributes a fixed prefix to the traces of a sweep call. -/
private structure NativeSweepCallRun {m : ℕ} {S T : Type} {input : List Bool}
    (machine : CountingAuxPDA m Bool Bool S) (start : AuxPDA.Cfg m Bool Bool S input)
    (clock radius : ℕ) (suffix : List ℕ → T → AuxPDA.Cfg m Bool Bool S input → Prop) : Prop where
  finite : Finite S
  halts : machine.HaltsWithin clock start
  headBound : ∀ trace out, machine.runBranch start trace = some out →
    ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)
  traces : ∃ setupTrace, ∀ trace out, out.Halted →
    (machine.runBranch start trace = some out ↔
      ∃ tail reached, trace = setupTrace ++ tail ∧ suffix tail reached out)

open MultiTapeTM in
private abbrev NativeLayerSweepNextCallSpec {core capacity big : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big) (copy : Fin 3 ↪ Fin big)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S) (input : List Bool)
    (request : LayerSweepRequest) (incoming : Fin 6 → List Bool) (marker : List Bool)
    (extras : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ)
    (sweepClock copyWidth radius : ℕ) : Prop :=
  let raw := encLayerSweepRequest request
  let old := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout incoming) marker
  let next := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout
    (Function.update incoming 5 raw)) marker
  let entry := Sequential.start sweep next
  let program := nativeLayerSweepNextCall pad copy sweep
  let start := Sequential.start program (old.embedTapes pad extras heads)
  let copyClock := 6 * copyWidth + 16
  NativeSweepCallRun program start (copyClock + sweepClock) (radius + copyClock)
    (fun tail reached out => sweep.runBranch entry tail = some reached ∧ reached.Halted ∧
      out = Sequential.right (reached.embedTapes pad extras heads))

open MultiTapeTM in
/-- Install a request on a previously normalized sweep workspace and execute the next call.
The source and marker are preserved, and the deterministic copy only adds a fixed trace prefix.
The workspace bound includes both phases and applies to every valid prefix. -/
private theorem nativeLayerSweepNextCall_correct {core capacity big : ℕ}
    {S : Type} [Finite S]
    (layout : ReplayVisitLayout core)
    (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big) (copy : Fin 3 ↪ Fin big)
    (hDest : copy 0 = pad (layerAppendEmbedding _ (layerSweepEntryDestination layout capacity 5)))
    (hSource : copy 1 ∉ Set.range pad) (hScratch : copy 2 ∉ Set.range pad)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (request : LayerSweepRequest) (incoming : Fin 6 → List Bool) (marker : List Bool)
    (extras : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ)
    (hSourceWord : extras (copy 1) = tapeOfList (encLayerSweepRequest request))
    (hBlank : extras (copy 2) = tapeOfList [])
    (sweepClock copyWidth radius : ℕ)
    (hSourcePos : heads (copy 1) = 0) (hScratchPos : heads (copy 2) = 0)
    (hOutside : ∀ i, |heads i| ≤ (radius : ℤ))
    (hOld : (incoming 5).length ≤ copyWidth)
    (hNew : (encLayerSweepRequest request).length ≤ copyWidth) :
    let raw := encLayerSweepRequest request
    let next := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout
      (Function.update incoming 5 raw)) marker
    let entry := Sequential.start sweep next
    sweep.HaltsWithin sweepClock entry →
    (∀ trace out, sweep.runBranch entry trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    NativeLayerSweepNextCallSpec layout pad copy sweep input request incoming marker extras heads
      sweepClock copyWidth radius := by
  intro raw next entry hSweep hSweepHeads
  unfold NativeLayerSweepNextCallSpec
  intro _ old _ _ program start copyClock
  let m := core + 2 + 4 + capacity + 1
  let lift := layerAppendEmbedding m
  let slot := layerSweepEntryDestination layout capacity 5
  let base := layerSweepLoadEntry (input := input) (capacity := capacity) layout incoming
  let cold := old.embedTapes pad extras heads
  let loaded := next.embedTapes pad extras heads
  let tm := replaceWorkWord copy true
  let writer := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic tm)
  let cost := (2 + 3 * ((incoming 5).length + 1) + 1) + (3 * raw.length + 10)
  have hInputWord : base.tapes.workTapes slot = tapeOfList (incoming 5) :=
    layerSweepLoadEntry_word layout incoming 5
  have hSlot : base.tapes.workTapePos slot = 0 :=
    layerSweepLoadEntry_head layout incoming 5
  have hData (i : Fin 3) :
      cold.tapes.workTapes (copy i) = tapeOfList (![incoming 5, raw, []] i) := by
    fin_cases i
    · change cold.tapes.workTapes (copy 0) = tapeOfList (incoming 5)
      rw [hDest]
      exact (embed_workTapes_embed pad old.tapes extras heads _).trans
        ((embed_workTapes_embed lift base.tapes (fun _ => tapeOfList marker) (fun _ => 0)
          slot).trans hInputWord)
    · change (embed pad old.tapes extras heads).workTapes (copy 1) = _
      rw [embed_workTapes_of_notMem_range _ _ _ _ hSource]
      exact hSourceWord
    · change (embed pad old.tapes extras heads).workTapes (copy 2) = _
      rw [embed_workTapes_of_notMem_range _ _ _ _ hScratch]
      exact hBlank
  have hPos (i : Fin 3) : cold.tapes.workTapePos (copy i) = 0 := by
    fin_cases i
    · change cold.tapes.workTapePos (copy 0) = 0
      rw [hDest]
      exact (embed_workTapePos_embed pad old.tapes extras heads _).trans
        ((embed_workTapePos_embed lift base.tapes (fun _ => tapeOfList marker) (fun _ => 0)
          slot).trans hSlot)
    · exact (embed_workTapePos_of_notMem_range pad old.tapes extras heads hSource).trans hSourcePos
    · exact (embed_workTapePos_of_notMem_range pad old.tapes extras heads hScratch).trans
        hScratchPos
  have hLarge : loaded.tapes.workTapes =
      Function.update cold.tapes.workTapes (copy 0) (tapeOfList raw) := by
    rw [hDest]
    exact replaceLayerSweepEntry_embedded layout pad extras heads incoming marker 5 raw
  let installed : Cfg big Bool Unit input := { cold.tapes with
    workTapes := Function.update cold.tapes.workTapes (copy 0) (tapeOfList raw) }
  have hFinish : installed = loaded.tapes := Cfg.ext rfl rfl hLarge.symm rfl rfl
  have hRun : tm.runFrom (cold.tapes.withState (some tm.q₀)) cost =
      loaded.tapes.withState none := by
    rw [← hFinish]
    exact (runsBetween_replaceWorkWord copy true cold.tapes (incoming 5) raw hData hPos).1
  let setup := Sequential.start writer cold
  let done : AuxPDA.Cfg big Bool Bool (layerMachineState writer) input :=
    ⟨loaded.tapes.withState none, loaded.stack⟩
  obtain ⟨hTime, trace, hw, _⟩ :=
    deterministicAux_runFrom tm setup done.tapes hRun rfl
  have hCost : cost ≤ copyClock := by
    change raw.length ≤ copyWidth at hNew
    change (2 + 3 * ((incoming 5).length + 1) + 1) + (3 * raw.length + 10) ≤ 6 * copyWidth + 16
    omega
  have det := ofDeterministic_actions_length_le_one (Stack := Bool) tm (input := input)
  have hClock : writer.HaltsWithin copyClock setup :=
    hTime.mono hCost
  have hSetupHeads (i) : |setup.tapes.workTapePos i| ≤ (radius : ℤ) :=
    abs_workTapePos_embed_le pad old.tapes extras heads radius (hSweepHeads [] entry rfl)
      (fun j _ => hOutside j) i
  obtain ⟨halts, headsBound, traces⟩ :=
    nativeLayerSweepAfterSetup_correct pad extras heads writer sweep cold next
    copyClock sweepClock (radius + copyClock)
    (fun i => (hOutside i).trans (Int.ofNat_le.mpr (Nat.le_add_right _ _)))
    det hClock ⟨trace, hw⟩
    (fun _ _ hr => abs_workTapePos_le_of_length_le hr hSetupHeads (hClock.length_le hr))
    hSweep fun tr out hr i =>
      (hSweepHeads tr out hr i).trans (Int.ofNat_le.mpr (Nat.le_add_right _ _))
  exact ⟨nativeLayerSweepNextCall_finite pad copy sweep, halts, headsBound, traces⟩

open MultiTapeTM in
private def layerChildCallCells {big : ℕ} (bank : Fin 4 ↪ Fin big) (c : LayerChildCommand)
    (cells : Fin big → ℤ → Option Bool) : Fin big → ℤ → Option Bool :=
  Function.update (Function.update cells (bank 0) (tapeOfList (encLayerReplyContext c.resume)))
    (bank 1) (tapeOfList (encLayerSweepRequest c.request))

open MultiTapeTM in
private noncomputable def nativeLayerChildCall {small big : ℕ} {S : Type}
    (pad : Fin (small + 1) ↪ Fin big) (bank : Fin 4 ↪ Fin big) (copy : Fin 3 ↪ Fin big)
    (sweep : CountingAuxPDA (small + 1) Bool Bool S) :=
  let loader := loadLayerChildCommand (Function.Embedding.refl (Fin 4))
  (ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (loader.extendTapes bank))).seq
    (nativeLayerSweepNextCall pad copy sweep)

open MultiTapeTM in
private abbrev NativeLayerChildCallSpec {core capacity big : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big) (bank : Fin 4 ↪ Fin big)
    (copy : Fin 3 ↪ Fin big) (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (input : List Bool) (command : LayerChildCommand) (incoming : Fin 6 → List Bool)
    (marker : List Bool) (extras : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ)
    (sweepClock width radius : ℕ) : Prop :=
  let raw := encLayerSweepRequest command.request
  let old := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout incoming) marker
  let next := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout
    (Function.update incoming 5 raw)) marker
  let entry := Sequential.start sweep next
  let program := nativeLayerChildCall pad bank copy sweep
  let start := Sequential.start program (old.embedTapes pad extras heads)
  let loaded := layerChildCallCells bank command extras
  let loadClock := 9 * width + 28
  let copyClock := 6 * width + 16
  NativeSweepCallRun program start (loadClock + (copyClock + sweepClock))
    (radius + max loadClock copyClock)
    (fun tail reached out => sweep.runBranch entry tail = some reached ∧ reached.Halted ∧
      out = Sequential.right (Sequential.right (reached.embedTapes pad loaded heads)))

open MultiTapeTM in
private def layerChildControllerPacketWord (command : LayerChildCommand) : List Bool :=
  encSilentOption encLayerControllerCommand (some (.child command))

open MultiTapeTM in
/-- The width of a child packet also bounds each payload and each routing flag. -/
private theorem layerChildControllerWidths (command : LayerChildCommand) (width : ℕ)
    (hPacket : (layerChildControllerPacketWord command).length ≤ width) :
    1 ≤ width ∧ (encLayerReplyContext command.resume).length ≤ width ∧
      (encLayerSweepRequest command.request).length ≤ width := by
  change (true :: true :: false :: (delimit (encLayerReplyContext command.resume) ++
    encLayerSweepRequest command.request)).length ≤ width at hPacket
  simp only [List.length_cons, List.length_append, length_delimit] at hPacket
  omega

open MultiTapeTM in
/-- A stored child command runs the native sweep after installing its request.
The continuation and the original command remain on the caller's tapes. -/
private theorem nativeLayerChildCall_correct {core capacity big : ℕ} {S : Type} [Finite S]
    (layout : ReplayVisitLayout core)
    (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big) (bank : Fin 4 ↪ Fin big)
    (copy : Fin 3 ↪ Fin big) (hBank : ∀ i, bank i ∉ Set.range pad)
    (hDest : copy 0 = pad (layerAppendEmbedding _ (layerSweepEntryDestination layout capacity 5)))
    (hSource : copy 1 = bank 1) (hScratch : copy 2 = bank 3)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (command : LayerChildCommand) (incoming : Fin 6 → List Bool) (marker : List Bool)
    (extras : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ) (sweepClock width radius : ℕ)
    (hOutside : ∀ i, |heads i| ≤ (radius : ℤ))
    (hBankPos : ∀ i, heads (bank i) = 0)
    (hResume : extras (bank 0) = tapeOfList [])
    (hRequest : extras (bank 1) = tapeOfList [])
    (hPacket : extras (bank 2) = tapeOfList (encSilentOption encLayerControllerCommand
      (some (.child command))))
    (hBlank : extras (bank 3) = tapeOfList [])
    (hOld : (incoming 5).length ≤ width)
    (hWidth : (encSilentOption encLayerControllerCommand (some (.child command))).length ≤ width) :
    let raw := encLayerSweepRequest command.request
    let next := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout
      (Function.update incoming 5 raw)) marker
    let entry := Sequential.start sweep next
    sweep.HaltsWithin sweepClock entry →
    (∀ trace out, sweep.runBranch entry trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    NativeLayerChildCallSpec layout pad bank copy sweep input command incoming marker extras heads
      sweepClock width radius := by
  intro _ _ _ hSweep hHeads
  unfold NativeLayerChildCallSpec
  intro raw old next entry program start loaded loadClock copyClock
  let e := Function.Embedding.refl (Fin 4)
  let localTM := loadLayerChildCommand e
  let tm := localTM.extendTapes bank
  let loader := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic tm)
  let call := nativeLayerSweepNextCall pad copy sweep
  let cold := old.embedTapes pad extras heads
  let ready := old.embedTapes pad loaded heads
  let packet := encSilentOption encLayerControllerCommand (some (.child command))
  let continuation := encLayerReplyContext command.resume
  let ws : Fin 4 → List Bool := ![[], [], packet, []]
  let ws' := Function.update (Function.update ws (e 0) continuation) (e 1) raw
  let source := wordsCfgAt input 0 (some localTM.q₀) ws []
  let result := wordsCfgAt input 0 (none : Option (layerMachineState loader)) ws' []
  let cost := 8 * packet.length + continuation.length + raw.length + 28
  have hSplit : continuation.length + raw.length ≤ packet.length := by
    change continuation.length + raw.length ≤
      (true :: true :: false :: (delimit continuation ++ raw)).length
    simp only [List.length_cons, List.length_append, length_delimit]
    omega
  have hCost : cost ≤ loadClock := by
    change packet.length ≤ width at hWidth
    change 8 * packet.length + continuation.length + raw.length + 28 ≤ 9 * width + 28
    omega
  have hRaw : raw.length ≤ width := (layerChildControllerWidths command width hWidth).2.2
  have hBefore (i : Fin 4) : extras (bank i) = tapeOfList (ws i) := by
    fin_cases i
    · exact hResume
    · exact hRequest
    · exact hPacket
    · exact hBlank
  have hAfter (i : Fin 4) : loaded (bank i) = tapeOfList (ws' i) := by
    change layerChildCallCells bank command extras (bank i) = _
    dsimp only [layerChildCallCells, ws', e]
    fin_cases i <;> simp [bank.injective.eq_iff, hBefore, continuation, raw]
  have hView {Q : Type} (state : Option Q) (words : Fin 4 → List Bool)
      (cells : Fin big → ℤ → Option Bool) (hCells : ∀ i, cells (bank i) = tapeOfList (words i)) :
      let base := (old.embedTapes pad cells heads).tapes
      embed bank (wordsCfgAt input 0 state words []) base.workTapes base.workTapePos =
        base.withState state := by
    intro base
    have hw (i : Fin 4) : base.workTapes (bank i) =
        (wordsCfgAt input 0 state words []).workTapes i := by
      change (embed pad old.tapes cells heads).workTapes (bank i) = _
      rw [embed_workTapes_of_notMem_range _ _ _ _ (hBank i)]
      exact hCells i
    have hp (i : Fin 4) : base.workTapePos (bank i) =
        (wordsCfgAt input 0 state words []).workTapePos i :=
      (embed_workTapePos_of_notMem_range pad old.tapes cells heads (hBank i)).trans
        (hBankPos i)
    rw [embed_eq_of_forall_embed bank _ hw hp]
    exact Cfg.ext rfl rfl rfl rfl rfl
  obtain ⟨pos, _, _, hLocal, ⟨_, hp, rfl, rfl⟩, _⟩ :=
    transformsWordsAt_loadLayerChildCommand e command input 0 ws rfl rfl rfl rfl
      input 0 ws [] ⟨rfl, rfl, rfl⟩
  rw [show pos = 0 from Fin.ext hp, List.append_nil] at hLocal
  have hLocal' : localTM.runFrom source cost = result := hLocal
  let setup := Sequential.start loader cold
  let installed : AuxPDA.Cfg big Bool Bool (layerMachineState loader) input :=
    ⟨ready.tapes.withState none, ready.stack⟩
  have hInitial : embed bank source cold.tapes.workTapes cold.tapes.workTapePos = setup.tapes :=
    hView (some localTM.q₀) ws extras hBefore
  have hFinal :
      embed bank result cold.tapes.workTapes cold.tapes.workTapePos = installed.tapes := by
    have hh := hView (none : Option (layerMachineState loader)) ws' loaded hAfter
    have hOutside (j : Fin big) (hj : j ∉ Set.range bank) :
        cold.tapes.workTapes j = ready.tapes.workTapes j := by
      by_cases hpad : j ∈ Set.range pad
      · obtain ⟨i, rfl⟩ := hpad
        exact (embed_workTapes_embed pad old.tapes extras heads i).trans
          (embed_workTapes_embed pad old.tapes loaded heads i).symm
      · change (embed pad old.tapes extras heads).workTapes j =
          (embed pad old.tapes loaded heads).workTapes j
        rw [embed_workTapes_of_notMem_range _ _ _ _ hpad,
          embed_workTapes_of_notMem_range _ _ _ _ hpad]
        have h0 : j ≠ bank 0 := fun he => hj ⟨0, he.symm⟩
        have h1 : j ≠ bank 1 := fun he => hj ⟨1, he.symm⟩
        simp [loaded, layerChildCallCells, Function.update_of_ne h0, Function.update_of_ne h1]
    change _ = (old.embedTapes pad loaded heads).tapes.withState none
    rw [← hh]
    refine Cfg.ext rfl rfl (funext fun i => ?_) rfl rfl
    by_cases hi : i ∈ Set.range bank
    · obtain ⟨j, rfl⟩ := hi
      rw [embed_workTapes_embed, embed_workTapes_embed]
    · rw [embed_workTapes_of_notMem_range _ _ _ _ hi, embed_workTapes_of_notMem_range _ _ _ _ hi]
      exact hOutside i hi
  have hRun : tm.runFrom setup.tapes cost = installed.tapes := by
    rw [← hInitial, runFrom_extendTapes_embed, hLocal', hFinal]
  obtain ⟨hLoadClock, loadTrace, hLoad', _⟩ :=
    deterministicAux_runFrom tm setup installed.tapes hRun rfl
  change loader.runBranch setup loadTrace = some installed at hLoad'
  have hDet := ofDeterministic_actions_length_le_one (Stack := Bool) tm (input := input)
  have hLoadTime : loader.HaltsWithin loadClock setup := hLoadClock.mono hCost
  have hLoadedReq : loaded (copy 1) = tapeOfList raw := hSource ▸ hAfter 1
  have hLoadedScratch : loaded (copy 2) = tapeOfList [] := hScratch ▸ hAfter 3
  have hCall := nativeLayerSweepNextCall_correct (input := input) layout pad copy hDest
    (hSource ▸ hBank 1) (hScratch ▸ hBank 3) sweep command.request incoming marker loaded heads
    hLoadedReq hLoadedScratch sweepClock width radius
    (hSource ▸ hBankPos 1) (hScratch ▸ hBankPos 3) hOutside hOld hRaw hSweep hHeads
  obtain ⟨hFinite, hCallTime, hCallHeads, copyTrace, hCallTrace⟩ := hCall
  let afterLoad := Sequential.start call ready
  have hAfterLoad : Sequential.start call installed = afterLoad := rfl
  have hStart : start = Sequential.left call setup := by
    exact Sequential.start_seq loader call _
  refine ⟨?_, ?_, ?_, loadTrace ++ copyTrace, ?_⟩
  · have : Finite (layerMachineState call) := hFinite
    exact inferInstanceAs (Finite (layerMachineState loader ⊕ layerMachineState call))
  · rw [hStart]
    exact Sequential.haltsWithin_left_of_deterministic_first loader call hDet hLoadTime
      hLoad' rfl (hAfterLoad.symm ▸ hCallTime)
  · intro trace out hr
    have hInitialHeads (i : Fin big) : |setup.tapes.workTapePos i| ≤ (radius : ℤ) :=
      abs_workTapePos_embed_le pad old.tapes extras heads radius (hHeads [] entry rfl)
        (fun j _ => hOutside j) i
    rw [hStart] at hr
    have hBound := Sequential.abs_workTapePos_le_of_deterministic_first loader call
      (n := loadClock) (q := radius + copyClock) hDet hLoad' rfl
      (hLoadTime.length_le hLoad') hInitialHeads
      (fun tail out ht => hCallHeads tail out (hAfterLoad ▸ ht)) hr
    exact fun i => (hBound i).trans (Int.ofNat_le.mpr (max_le
      (Nat.add_le_add_left (le_max_left _ _) _) (Nat.add_le_add_left (le_max_right _ _) _)))
  · intro trace out hh
    change (loader.seq call).runBranch start trace = some out ↔ _
    rw [hStart, Sequential.runBranch_eq_some_iff_halted_after_deterministic_first loader call
      hDet hLoad' rfl out hh trace, hAfterLoad]
    constructor
    · rintro ⟨tail, final, he, ht, hf, rfl⟩
      obtain ⟨rest, reached, hTrace, hBranch, hHalt, rfl⟩ := (hCallTrace tail final hf).mp ht
      exact ⟨rest, reached, by rw [he, hTrace, List.append_assoc], hBranch, hHalt, rfl⟩
    · rintro ⟨tail, reached, hTrace, hBranch, hHalt, rfl⟩
      have hPadded : (Sequential.right (First := layerMachineState
        (ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic
          (replaceWorkWord copy true)))) (reached.embedTapes pad loaded heads)).Halted :=
        Option.map_eq_none_iff.mpr hHalt
      refine ⟨copyTrace ++ tail, Sequential.right (reached.embedTapes pad loaded heads),
        ?_, (hCallTrace _ _ hPadded).mpr ⟨tail, reached, rfl, hBranch, hHalt, rfl⟩,
        hPadded, rfl⟩
      rw [hTrace, List.append_assoc]

/-- Read the initial consecutive word, up to the caller's workspace bound. -/
private def readSweepWord (cell : ℤ → Option Bool) (pos : ℤ) : ℕ → List Bool
  | 0 => []
  | fuel + 1 => match cell pos with
    | none => []
    | some bit => bit :: readSweepWord cell (pos + 1) fuel

open MultiTapeTM in
private theorem readSweepWord_tapeOfList (word : List Bool) (pos fuel : ℕ) :
    readSweepWord (tapeOfList word) (pos : ℤ) fuel = (word.drop pos).take fuel := by
  induction fuel generalizing pos with
  | zero => simp [readSweepWord]
  | succ fuel ih =>
    have hhead : word[pos]? = (word.drop pos)[0]? := by simp [List.getElem?_drop]
    have htail : word.drop (pos + 1) = (word.drop pos).drop 1 := by
      rw [List.drop_drop, Nat.add_comm]
    rw [readSweepWord, tapeOfList_ofNat, ← Int.natCast_succ, ih, hhead, htail]
    cases word.drop pos <;> rfl

open MultiTapeTM in
/-- Observe the sweep's reply only if both success flags were set. A successful reply
with no finite weight remains distinct from an unsuccessful branch. -/
private def nativeLayerSweepObserve {m : ℕ} {S : Type}
    (status reply : Fin m) (width : ℕ) (cfg : AuxPDA.Cfg m Bool Bool S input) :
    Option (Option ℕ) :=
  if cfg.tapes.workTapeSymbols status = some true ∧
      cfg.tapes.workTapeSymbols reply = some true then
    (Decoder.nat.option.option).decode (readSweepWord (cfg.tapes.workTapes reply) 0 width)
  else none

private structure LayerReplyTapes (k m : ℕ) where
  query : Fin (k + 1 + 1) ↪ Fin m
  registers : Fin 4 ↪ Fin m
  copy : Fin 3 ↪ Fin m
  shared : registers 0 = query (Fin.last (k + 1))
  separate : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range registers
  dest : copy 0 = registers 3
  source : copy 1 = query (Fin.last k).castSucc
  scratch : copy 2 = registers 2

open MultiTapeTM in
private noncomputable def nativeLayerReply {k m : ℕ} {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (bank : LayerReplyTapes k m) (status : Fin m) :=
  let update := updatePackedReplayRegister tm bank.query bank.registers bank.copy
  dispatch (layerContinuationCase update) (nativeLayerScanGuard status (bank.registers 3))

open MultiTapeTM in
private theorem nativeLayerReply_deterministic {k m : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (bank : LayerReplyTapes k m) (status : Fin m)
    (cfg : AuxPDA.Cfg m Bool Bool (layerMachineState (nativeLayerReply tm bank status)) input) :
    ((nativeLayerReply tm bank status).actions cfg).length ≤ 1 := by
  apply Dispatch.actions_length_le_one
  intro tag c
  cases tag with
  | false => exact ofDeterministic_actions_length_le_one (nop m Bool) c
  | true => exact updatePackedReplayRegister_deterministic tm bank.query bank.registers bank.copy c

open MultiTapeTM in
private theorem nativeLayerReply_finite {k m : ℕ} {Q : Type} [Finite Q]
    (tm : MultiTapeTM (k + 1) Bool Q) (bank : LayerReplyTapes k m) (status : Fin m) :
    Finite (layerMachineState (nativeLayerReply tm bank status)) := by
  let update := updatePackedReplayRegister tm bank.query bank.registers bank.copy
  have : Finite (layerMachineState update) :=
    updatePackedReplayRegister_finite tm bank.query bank.registers bank.copy
  let _ : ∀ b, Finite (LayerContinuationState (layerMachineState update) b) :=
    layerContinuationState_finite
  exact inferInstanceAs (Finite (Option (Σ b, LayerContinuationState (layerMachineState update) b)))

open MultiTapeTM in
private structure NativeLayerReplyReady {k m : ℕ} {Q S : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (bank : LayerReplyTapes k m)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (resume : LayerReplyContext) (answer : Option ℕ)
    (clock space width : ℕ) : Prop where
  packed : PackedReplayRegistersReady bank.registers cfg (encLayerReplyContext resume)
    (encLayerWeightReply (some answer))
  blank : ∀ i : Fin (k + 1), cfg.tapes.workTapes (bank.query i.castSucc) = fun _ => none
  origins : ∀ i : Fin (k + 1), cfg.tapes.workTapePos (bank.query i.castSucc) = 0
  query : ReplayBufferedQuery tm input (encLayerReplyInput (resume, some answer))
    (encSilentOption encNextLayerState (applyLayerReply (resume, some answer))) clock space
  inputWidth : (encLayerReplyInput (resume, some answer)).length ≤ width
  outputWidth : (encSilentOption encNextLayerState (applyLayerReply (resume, some answer))).length
    ≤ width

section LayerReplySuccess

open MultiTapeTM

/-- The decoded reply and the geometry needed by the next phase on an accepting exit. -/
private structure NativeLayerReplySuccess {m : ℕ} {S : Type}
    (status reply : Fin m) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (resume : LayerReplyContext) (width : ℕ) (answer : Option ℕ) : Prop where
  observed : nativeLayerSweepObserve status reply width cfg = some answer
  atOrigin : cfg.tapes.workTapePos reply = 0
  width_le : (encSilentOption encNextLayerState (applyLayerReply (resume, some answer))).length
    ≤ width

private theorem nativeLayerSweepObserve_of_reply {m : ℕ} {S : Type}
    (out : AuxPDA.Cfg m Bool Bool S input) (status reply : Fin m) (width : ℕ)
    (expected : Option ℕ)
    (flags : out.tapes.workTapeSymbols status = some true ∧
      out.tapes.workTapeSymbols reply = some true)
    (word : out.tapes.workTapes reply = tapeOfList (encLayerWeightReply (some expected)))
    (fits : (encLayerWeightReply (some expected)).length ≤ width) :
    nativeLayerSweepObserve status reply width out = some expected := by
  unfold nativeLayerSweepObserve
  rw [ite_eq_left flags, word]
  have hZero : (0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
  rw [hZero, readSweepWord_tapeOfList, List.drop_zero, List.take_of_length_le fits]
  exact (Decoder.nat.option.option).decode_enc (some expected)

/-- Reading the reply under its guard gives its exact outer success tag and inner weight. -/
private theorem NativeLayerReplyReady.success {k m : ℕ} {Q S : Type}
    {tm : MultiTapeTM (k + 1) Bool Q} {bank : LayerReplyTapes k m}
    {cfg : AuxPDA.Cfg m Bool Bool S input} {resume : LayerReplyContext} {answer : Option ℕ}
    {clock space width : ℕ} (ready : NativeLayerReplyReady tm bank cfg resume answer
      clock space width) (status : Fin m)
    (hGuard : Loop.test (nativeLayerScanGuard status (bank.registers 3)) cfg = true) :
    NativeLayerReplySuccess status (bank.registers 3) cfg resume width answer := by
  refine ⟨?_, ready.packed.origins 3, ready.outputWidth⟩
  have hWord : cfg.tapes.workTapes (bank.registers 3) =
      tapeOfList (encLayerWeightReply (some answer)) := ready.packed.words 3
  have hLen : (encLayerWeightReply (some answer)).length ≤ width := by
    have hh := ready.inputWidth
    simp only [encLayerReplyInput, length_encProd] at hh
    omega
  exact nativeLayerSweepObserve_of_reply cfg status (bank.registers 3) width answer
    ((nativeLayerScanGuard_test status _ cfg).mp hGuard) hWord hLen

end LayerReplySuccess

open MultiTapeTM in
private def nativeLayerReplyData {m : ℕ} {S : Type} (status reply : Fin m)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (resume : LayerReplyContext) (width : ℕ) :
    Cfg m Bool Unit input :=
  let base := cfg.tapes.withState (none : Option Unit)
  if Loop.test (nativeLayerScanGuard status reply) cfg then
    let state := applyLayerReply (resume, nativeLayerSweepObserve status reply width cfg)
    let word := encSilentOption encNextLayerState state
    { base with workTapes := Function.update base.workTapes reply (tapeOfList word) }
  else base

open MultiTapeTM in
/-- Processing a reply can overwrite its tape, while preserving the other tapes,
all head positions, and input and output. -/
private theorem nativeLayerReplyData_frame {m : ℕ} {S : Type} (status reply : Fin m)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (resume : LayerReplyContext) (width : ℕ) :
    let data := nativeLayerReplyData status reply cfg resume width
    data.inputPos = cfg.tapes.inputPos ∧ data.output = cfg.tapes.output ∧
      data.workTapePos = cfg.tapes.workTapePos ∧
      ∀ i, i ≠ reply → data.workTapes i = cfg.tapes.workTapes i := by
  dsimp only [nativeLayerReplyData]
  split
  · exact ⟨rfl, rfl, rfl, fun _ hi => Function.update_of_ne hi _ _⟩
  · exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

open MultiTapeTM in
/-- Resume on the actual reply tape. A rejected sweep takes a deterministic no-op.
An accepted reply, including a false child, writes the next state at the same tape origin. -/
private theorem nativeLayerReply_correct {k m : ℕ} {Q S : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (bank : LayerReplyTapes k m) (status : Fin m)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (resume : LayerReplyContext) (clock space width : ℕ)
    (hReady : Loop.test (nativeLayerScanGuard status (bank.registers 3)) cfg = true →
      ∃ answer, NativeLayerReplyReady tm bank cfg resume answer clock space width) :
    let reply := bank.registers 3
    let machine := nativeLayerReply tm bank status
    let entry := Sequential.start machine cfg
    let cost := clock + layerQueryPadding width
    let data := nativeLayerReplyData status reply cfg resume width
    machine.HaltsWithin (max cost 1 + 1) entry ∧
      (∃ trace out, machine.runBranch entry trace = some out ∧ out.Halted ∧
        out.tapes.withState (none : Option Unit) = data ∧ out.stack = cfg.stack) ∧
      ∀ radius : ℕ, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch entry trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤
            (radius + space + (m - (k + 1 + 1)) + layerQueryPadding width : ℕ) := by
  intro reply machine entry cost data
  let update := updatePackedReplayRegister tm bank.query bank.registers bank.copy
  let phase := layerContinuationCase update
  let select := nativeLayerScanGuard status reply
  let tag := Dispatch.selected select cfg
  let span (r : ℕ) := r + space + (m - (k + 1 + 1)) + layerQueryPadding width
  suffices ∃ (trace : List ℕ) (done : AuxPDA.Cfg m Bool Bool (LayerContinuationState
      (layerMachineState update) tag) input),
      (phase tag).HaltsWithin (max cost 1) (Dispatch.start phase tag cfg) ∧
      (phase tag).runBranch (Dispatch.start phase tag cfg) trace = some done ∧
      done.Halted ∧ done.tapes.withState (none : Option Unit) = data ∧ done.stack = cfg.stack ∧
      ∀ radius : ℕ, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ indices out, (phase tag).runBranch (Dispatch.start phase tag cfg) indices = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (span radius : ℤ) by
    obtain ⟨trace, done, ht, hr, hh, hd, hs, hb⟩ := this
    refine ⟨Dispatch.haltsWithin_entry phase select cfg _ ht, ?_, ?_⟩
    · refine ⟨0 :: trace, Dispatch.embed tag done, ?_, (Dispatch.embed_halted_iff tag done).mpr hh,
        hd, hs⟩
      change (dispatch phase select).runBranch (Dispatch.entry _ cfg) (0 :: trace) = _
      rw [Dispatch.runBranch_entry]
      change ((phase tag).runBranch (Dispatch.start phase tag cfg) trace).map
        (Dispatch.embed tag) = _
      rw [hr, Option.map_some]
    · intro radius hRadius indices out hr i
      change (dispatch phase select).runBranch (Dispatch.entry _ cfg) indices = some out at hr
      cases indices with
      | nil =>
        have he : Dispatch.entry (LayerContinuationState (layerMachineState update)) cfg = out :=
          Option.some.inj hr
        rw [← he]
        exact (hRadius i).trans (Int.ofNat_le.mpr (by omega))
      | cons n tail =>
        rw [Dispatch.runBranch_entry] at hr
        cases n with
        | zero =>
          change ((phase tag).runBranch (Dispatch.start phase tag cfg) tail).map
            (Dispatch.embed tag) = some out at hr
          obtain ⟨mid, hm, rfl⟩ := Option.map_eq_some_iff.mp hr
          exact hb radius hRadius tail mid hm i
        | succ n => simp at hr
  have hTag : tag = Loop.test (nativeLayerScanGuard status reply) cfg := rfl
  by_cases h : tag = true
  · have hs : Loop.test (nativeLayerScanGuard status reply) cfg = true := hTag.symm.trans h
    obtain ⟨answer, ready⟩ := hReady hs
    have hObserve : nativeLayerSweepObserve status reply width cfg = some answer :=
      (ready.success status hs).observed
    let word := encSilentOption encNextLayerState (applyLayerReply (resume, some answer))
    have hData : data = { cfg.tapes.withState (none : Option Unit) with
        workTapes := Function.update cfg.tapes.workTapes reply (tapeOfList word) } := by
      simp only [data, nativeLayerReplyData, hs, ite_true, hObserve, word]
      rfl
    obtain ⟨ht, ⟨trace, hr, _⟩, hHeads⟩ := updateEncodedReplayRegister_fromCfg
      tm bank.query bank.registers bank.copy bank.shared bank.separate
      bank.dest bank.source bank.scratch encLayerReplyContext encLayerWeightReply
      (encSilentOption encNextLayerState) (resume, some answer)
        (applyLayerReply (resume, some answer))
      clock space width ready.query ready.inputWidth ready.outputWidth cfg ready.packed
      ready.blank ready.origins
    rw [h]
    refine ⟨trace, _, ht.mono (le_max_left _ _), hr, rfl, hData.symm, rfl, ?_⟩
    exact hHeads
  · have hf : tag = false := Bool.eq_false_iff.mpr h
    have hs : Loop.test (nativeLayerScanGuard status reply) cfg = false := hTag.symm.trans hf
    obtain ⟨ht, trace, hr, _⟩ := layerContinuationCase_rejected update cfg
    rw [hf]
    refine ⟨trace, _, ht.mono (le_max_right _ _), hr, rfl, ?_, rfl, ?_⟩
    · simp only [data, nativeLayerReplyData, hs, Bool.false_eq_true, ite_false]
      rfl
    · intro radius hRadius indices out hrun i
      exact (abs_workTapePos_le_of_length_le hrun hRadius (ht.length_le hrun) i).trans
        (Int.ofNat_le.mpr (by dsimp only [span, layerQueryPadding]; omega))

open MultiTapeTM in
private noncomputable def nativeLayerChildWithReply {small big k : ℕ} {S Q : Type}
    (pad : Fin (small + 1) ↪ Fin big) (bank : Fin 4 ↪ Fin big) (copy : Fin 3 ↪ Fin big)
    (sweep : CountingAuxPDA (small + 1) Bool Bool S) (tm : MultiTapeTM (k + 1) Bool Q)
    (replyBank : LayerReplyTapes k big) (status : Fin big) :=
  (nativeLayerChildCall pad bank copy sweep).seq (nativeLayerReply tm replyBank status)

open MultiTapeTM in
private def NativeLayerChildWithReplySpec {core capacity big k : ℕ} {S Q : Type}
    (layout : ReplayVisitLayout core)
    (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big) (bank : Fin 4 ↪ Fin big)
    (copy : Fin 3 ↪ Fin big) (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (tm : MultiTapeTM (k + 1) Bool Q) (replyBank : LayerReplyTapes k big) (status : Fin big)
    (input : List Bool) (command : LayerChildCommand) (incoming : Fin 6 → List Bool)
    (marker : List Bool) (extras : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ)
    (sweepClock width radius queryClock querySpace replyWidth : ℕ) : Prop :=
  let old := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout incoming) marker
  let base := old.embedTapes pad extras heads
  let child := nativeLayerChildCall pad bank copy sweep
  let reply := nativeLayerReply tm replyBank status
  let first := Sequential.start child base
  let program := nativeLayerChildWithReply pad bank copy sweep tm replyBank status
  let start := Sequential.start program base
  let fuel := (9 * width + 28) + ((6 * width + 16) + sweepClock)
  let replyCost := max (queryClock + layerQueryPadding replyWidth) 1 + 1
  let childRadius := radius + max (9 * width + 28) (6 * width + 16)
  Finite (layerMachineState program) ∧
  program.HaltsWithin (fuel + replyCost) start ∧
    (∀ trace out, program.runBranch start trace = some out → ∀ i,
      |out.tapes.workTapePos i| ≤
        (childRadius + querySpace + (big - (k + 1 + 1)) + layerQueryPadding replyWidth : ℕ)) ∧
    ∃ correspondence : ↥(child.branches fuel first) ≃
        ↥(program.branches (fuel + replyCost) start),
      ∀ trace, ∃ mid after final,
        child.runBranch first trace.val = some mid ∧ mid.Halted ∧
        reply.runBranch (Sequential.start reply mid) after = some final ∧ final.Halted ∧
        final.tapes.withState (none : Option Unit) =
          nativeLayerReplyData status (replyBank.registers 3) mid command.resume replyWidth ∧
        final.stack = mid.stack ∧
        (Loop.test (nativeLayerScanGuard status (replyBank.registers 3)) mid = true →
          ∃ answer, NativeLayerReplySuccess status (replyBank.registers 3) mid
            command.resume replyWidth answer) ∧
        (correspondence trace).val = trace.val ++ after

open MultiTapeTM in
/-- Run a child sweep and consume its reply in place. Each complete child trace has
exactly one extension through the guarded reply update. The readiness hypothesis
describes the reserved query tapes and the encodings on successful sweep exits. -/
private theorem nativeLayerChildWithReply_correct {core capacity big k : ℕ} {S Q : Type} [Finite Q]
    (layout : ReplayVisitLayout core)
    (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big) (bank : Fin 4 ↪ Fin big)
    (copy : Fin 3 ↪ Fin big) (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (tm : MultiTapeTM (k + 1) Bool Q) (replyBank : LayerReplyTapes k big) (status : Fin big)
    (command : LayerChildCommand) (incoming : Fin 6 → List Bool) (marker : List Bool)
    (extras : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ)
    (sweepClock width radius queryClock querySpace replyWidth : ℕ)
    (hChild : NativeLayerChildCallSpec layout pad bank copy sweep input command incoming marker
      extras heads sweepClock width radius) :
    let old := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout incoming) marker
    let base := old.embedTapes pad extras heads
    let child := nativeLayerChildCall pad bank copy sweep
    let first := Sequential.start child base
    (∀ trace out, child.runBranch first trace = some out → out.Halted →
      Loop.test (nativeLayerScanGuard status (replyBank.registers 3)) out = true →
      ∃ answer, NativeLayerReplyReady tm replyBank out command.resume answer
        queryClock querySpace replyWidth) →
    NativeLayerChildWithReplySpec layout pad bank copy sweep tm replyBank status
      input command incoming marker extras heads sweepClock width radius
      queryClock querySpace replyWidth := by
  intro _ _ _ _ hReady
  unfold NativeLayerChildWithReplySpec
  intro old base child reply first program start fuel replyCost childRadius
  obtain ⟨hFinite, hClock, hHeads, _, _⟩ := hChild
  let _ : Finite (layerMachineState child) := hFinite
  let _ : Finite (layerMachineState reply) := nativeLayerReply_finite tm replyBank status
  have hFinite' : Finite (layerMachineState program) :=
    inferInstanceAs (Finite (layerMachineState child ⊕ layerMachineState reply))
  have step (trace) (out) (hr : child.runBranch first trace = some out) (hh : out.Halted) :=
    nativeLayerReply_correct tm replyBank status out command.resume queryClock querySpace replyWidth
      (hReady trace out hr hh)
  have hDet := nativeLayerReply_deterministic (input := input) tm replyBank status
  have hClock' (trace out) (hr : child.runBranch first trace = some out) (hh : out.Halted) :
      reply.HaltsWithin replyCost (Sequential.start reply out) := (step trace out hr hh).1
  have hStart : start = Sequential.left reply first := by
    exact Sequential.start_seq child reply _
  rw [hStart]
  refine ⟨hFinite', Sequential.haltsWithin_left child reply hClock hClock', ?_, ?_⟩
  · intro trace out hr
    apply Sequential.runBranch_workTapePos child reply first
      (fun pos => ∀ i, |pos i| ≤
        (childRadius + querySpace + (big - (k + 1 + 1)) + layerQueryPadding replyWidth : ℕ))
      _ _ hr
    · intro trace out hr i
      exact (hHeads trace out hr i).trans (Int.ofNat_le.mpr (by omega))
    · intro before mid hRun hMid after out hAfter
      exact (step before mid hRun hMid).2.2 childRadius (hHeads before mid hRun) after out hAfter
  · obtain ⟨correspondence, hc⟩ :=
      Sequential.branches_equiv_of_deterministic_second child reply first hClock hDet hClock'
    refine ⟨correspondence, ?_⟩
    intro trace
    obtain ⟨mid, after, final, hMid, hHalt, hAfter, hFinal, hJoined⟩ := hc trace
    obtain ⟨_, ⟨expectedTrace, expected, he, hh, hd, hs⟩, _⟩ :=
      step trace.val mid hMid hHalt
    have hEq := runBranch_unique_of_actions_length_le_one reply hDet hAfter he hFinal hh
    have hf : final = expected := Option.some.inj ((hEq ▸ hAfter).symm.trans he)
    refine ⟨mid, after, final, hMid, hHalt, hAfter, hFinal, hf.symm ▸ hd, hf.symm ▸ hs,
      ?_, hJoined⟩
    intro hGuard
    obtain ⟨answer, hReply⟩ := hReady trace.val mid hMid hHalt hGuard
    exact ⟨answer, hReply.success status hGuard⟩

section LayerControllerTapeReset

open MultiTapeTM

/-- The tapes used to install the next command state and clear transient words. -/
private structure LayerControllerResetTapes (m : ℕ) where
  /-- The state register, the candidate next state, and a blank copy scratch tape. -/
  copy : Fin 3 ↪ Fin m
  /-- Transient words to remove once the next state has been installed. -/
  clear : List (Fin m)
  clearDistinct : clear.Nodup
  keepState : copy 0 ∉ clear

/-- Install the optional next state at the controller's origin and clear its temporary words.
A blank candidate terminates the scan. A completed tally can stay on a separate tape. -/
private noncomputable def resetLayerController {m : ℕ} (layout : LayerControllerResetTapes m) :=
  (replaceWorkWord layout.copy true).seq (clearWorkTapes Bool layout.clear)

private def resetLayerControllerData {m : ℕ} (layout : LayerControllerResetTapes m)
    (cfg : Cfg m Bool Unit input) (next : List Bool) : Cfg m Bool Unit input :=
  { cfg with
    workTapes := fun i => if i ∈ layout.clear then fun _ => none else
      Function.update cfg.workTapes (layout.copy 0) (tapeOfList next) i
    workTapePos := fun i => if i ∈ layout.clear then 0 else cfg.workTapePos i }

private def layerControllerResetCost {m : ℕ} (layout : LayerControllerResetTapes m)
    (old next : List Bool) (words : Fin m → List Bool) (offsets : Fin m → ℕ) : ℕ :=
  (2 + 3 * (old.length + 1) + 1) + (3 * next.length + 10) +
    ((layout.clear.map fun i => offsets i + 2 + 3 * ((words i).length + 1)).sum + 1)

private structure LayerControllerResetReady {m : ℕ} (layout : LayerControllerResetTapes m)
    (cfg : Cfg m Bool Unit input) (old next : List Bool)
    (words : Fin m → List Bool) (offsets : Fin m → ℕ) : Prop where
  copyWords : ∀ i, cfg.workTapes (layout.copy i) = tapeOfList (![old, next, []] i)
  copyOrigins : ∀ i, cfg.workTapePos (layout.copy i) = 0
  clearWords : ∀ i ∈ layout.clear, cfg.workTapes i = tapeOfList (words i)
  clearPositions : ∀ i ∈ layout.clear, cfg.workTapePos i = (offsets i : ℤ)
  clearOffsets : ∀ i ∈ layout.clear, offsets i ≤ (words i).length

private theorem runsBetween_resetLayerController {m : ℕ} (layout : LayerControllerResetTapes m)
    (cfg : Cfg m Bool Unit input) (old next : List Bool)
    (words : Fin m → List Bool) (offsets : Fin m → ℕ)
    (hReady : LayerControllerResetReady layout cfg old next words offsets) :
    let cost := layerControllerResetCost layout old next words offsets
    RunsBetween (resetLayerController layout) cfg (resetLayerControllerData layout cfg next)
      cost (m * (cost + 1)) := by
  intro cost
  let loaded : Cfg m Bool Unit input :=
    { cfg with workTapes := Function.update cfg.workTapes (layout.copy 0) (tapeOfList next) }
  have hOther (i : Fin m) (hi : i ∈ layout.clear) : i ≠ layout.copy 0 := by
    intro he
    exact layout.keepState (he ▸ hi)
  have hCopy := runsBetween_replaceWorkWord layout.copy true cfg old next
    hReady.copyWords hReady.copyOrigins
  have hClear := runsBetween_clearWorkTapes layout.clear layout.clearDistinct loaded words
    (fun _ => 0) offsets (fun i hi => by
      change Function.update cfg.workTapes (layout.copy 0) (tapeOfList next) i = _
      rw [Function.update_of_ne (hOther i hi)]
      simpa only [sub_zero] using hReady.clearWords i hi)
    (fun i hi => by simpa only [loaded, add_zero] using hReady.clearPositions i hi)
    hReady.clearOffsets
  exact RunsBetween.of_runFrom (hCopy.seq hClear).1

/-- The reset adds one complete continuation to a handler exit. Its work heads stay within
the exit's initial radius plus the reset's clock. -/
private theorem resetLayerController_fromCfg {m : ℕ} {S : Type}
    (layout : LayerControllerResetTapes m) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (old next : List Bool) (words : Fin m → List Bool) (offsets : Fin m → ℕ)
    (hReady : LayerControllerResetReady layout (cfg.tapes.withState none) old next words offsets) :
    let tm := resetLayerController layout
    let machine := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic tm)
    let cost := layerControllerResetCost layout old next words offsets
    let start := Sequential.start machine cfg
    let data := resetLayerControllerData layout (cfg.tapes.withState none) next
    let final := (⟨data.withState none, cfg.stack⟩ :
      AuxPDA.Cfg m Bool Bool (layerMachineState machine) input)
    machine.HaltsWithin cost start ∧
    (∃ trace, machine.runBranch start trace = some final ∧
      ∀ other out, machine.runBranch start other = some out → out.Halted →
        other = trace ∧ out = final) ∧
    ∀ radius : ℕ, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
      ∀ trace out, machine.runBranch start trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (radius + cost : ℕ) := by
  intro tm machine cost start data final
  have hf : tm.runFrom start.tapes cost = final.tapes :=
    (runsBetween_resetLayerController layout _ old next words offsets hReady).1
  obtain ⟨hTime, hDone⟩ := deterministicAux_runFrom tm start (data.withState none) hf rfl
  refine ⟨hTime, hDone, ?_⟩
  · intro radius hRadius indices out hr
    exact abs_workTapePos_le_of_length_le hr hRadius (hTime.length_le hr)

end LayerControllerTapeReset

section LayerChildStatePublication

open MultiTapeTM

private def layerChildPublicationReset {m : ℕ} (copy : Fin 3 ↪ Fin m) :
    LayerControllerResetTapes m where
  copy := copy
  clear := [copy 1]
  clearDistinct := List.nodup_singleton _
  keepState := by
    exact fun h => (copy.injective.ne (by decide : (0 : Fin 3) ≠ 1)) (List.mem_singleton.mp h)

/-- Move a resumed state from the sweep's reply to the caller's candidate. The rejected
branch leaves the blank candidate in place and never reads the reply word. -/
private noncomputable def publishLayerChildState {m : ℕ} (copy : Fin 3 ↪ Fin m)
    (status : Fin m) :=
  let save := ofMultiTapeCTM (StackSym := Bool)
    (MultiTapeCTM.ofDeterministic (resetLayerController (layerChildPublicationReset copy)))
  dispatch (layerContinuationCase save) (nativeLayerScanGuard status (copy 1))

private theorem publishLayerChildState_deterministic {m : ℕ} (copy : Fin 3 ↪ Fin m)
    (status : Fin m) (cfg : AuxPDA.Cfg m Bool Bool
      (layerMachineState (publishLayerChildState copy status)) input) :
    ((publishLayerChildState copy status).actions cfg).length ≤ 1 := by
  apply Dispatch.actions_length_le_one
  intro b c
  cases b
  · exact ofDeterministic_actions_length_le_one (nop m Bool) c
  · exact ofDeterministic_actions_length_le_one
      (resetLayerController (layerChildPublicationReset copy)) c

private theorem publishLayerChildState_finite {m : ℕ} (copy : Fin 3 ↪ Fin m)
    (status : Fin m) : Finite (layerMachineState (publishLayerChildState copy status)) := by
  let save := ofMultiTapeCTM (StackSym := Bool)
    (MultiTapeCTM.ofDeterministic (resetLayerController (layerChildPublicationReset copy)))
  have : Finite (layerMachineState save) := by
    dsimp only [save, resetLayerController, replaceWorkWord, layerMachineState]
    infer_instance
  let _ : ∀ b, Finite (LayerContinuationState (layerMachineState save) b) :=
    layerContinuationState_finite
  exact inferInstanceAs (Finite (Option (Σ b, LayerContinuationState (layerMachineState save) b)))

private structure LayerChildPublicationReady {m : ℕ} {S : Type}
    (copy : Fin 3 ↪ Fin m) (status : Fin m)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (next : Option (NextLayerState ℕ)) : Prop where
  blank : cfg.tapes.workTapes (copy 0) = tapeOfList []
  selected : Loop.test (nativeLayerScanGuard status (copy 1)) cfg = next.isSome
  words : next.isSome = true → ∀ i, cfg.tapes.workTapes (copy i) =
    tapeOfList (![[], encSilentOption encNextLayerState next, []] i)
  origins : next.isSome = true → ∀ i, cfg.tapes.workTapePos (copy i) = 0

private def publishLayerChildStateData {m : ℕ} {S : Type} (copy : Fin 3 ↪ Fin m)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (next : Option (NextLayerState ℕ)) :
    Cfg m Bool Unit input :=
  let data := cfg.tapes.withState (none : Option Unit)
  let word := encSilentOption encNextLayerState next
  if next.isSome then resetLayerControllerData (layerChildPublicationReset copy) data word
  else { data with workTapes := Function.update data.workTapes (copy 0) (tapeOfList word) }

/-- A fixed publication trace writes the exact optional successor. Failed sweeps can
leave arbitrary data and head positions on their own tapes. -/
private theorem publishLayerChildState_fromCfg {m : ℕ} {S : Type}
    (copy : Fin 3 ↪ Fin m) (status : Fin m)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (next : Option (NextLayerState ℕ))
    (width : ℕ) (hWidth : (encSilentOption encNextLayerState next).length ≤ width)
    (hReady : LayerChildPublicationReady copy status cfg next) :
    let machine := publishLayerChildState copy status
    let entry := Sequential.start machine cfg
    let data := publishLayerChildStateData copy cfg next
    let final : AuxPDA.Cfg m Bool Bool (layerMachineState machine) input :=
      ⟨data.withState none, cfg.stack⟩
    let cost := 6 * width + 23
    machine.HaltsWithin cost entry ∧
      (∃ trace, machine.runBranch entry trace = some final ∧
        ∀ other out, machine.runBranch entry other = some out → out.Halted →
          other = trace ∧ out = final) ∧
      ∀ radius : ℕ, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch entry trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (radius + cost : ℕ) := by
  intro machine entry data final cost
  let layout := layerChildPublicationReset copy
  let tm := resetLayerController layout
  let save := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic tm)
  let phase := layerContinuationCase save
  let select := nativeLayerScanGuard status (copy 1)
  let tag := Dispatch.selected select cfg
  have hTag : tag = next.isSome := hReady.selected
  have det := publishLayerChildState_deterministic (input := input) copy status
  have hBranch :
      ∃ (trace : List ℕ) (out : AuxPDA.Cfg m Bool Bool (LayerContinuationState
          (layerMachineState save) tag) input),
        trace.length ≤ 6 * width + 22 ∧
        (phase tag).runBranch (Dispatch.start phase tag cfg) trace = some out ∧
        out.Halted ∧ out.tapes.withState (none : Option Unit) = data ∧ out.stack = cfg.stack := by
    cases next with
    | none =>
      have hTagFalse : tag = false := hTag
      have hData : data = cfg.tapes.withState none := by
        refine Cfg.ext rfl rfl ?_ rfl rfl
        change Function.update cfg.tapes.workTapes (copy 0) (tapeOfList []) = _
        rw [← hReady.blank, Function.update_eq_self]
        rfl
      obtain ⟨ht, trace, hr, _⟩ := layerContinuationCase_rejected save cfg
      rw [hTagFalse]
      exact ⟨trace, _, (ht.length_le hr).trans (by omega), hr, rfl, hData.symm, rfl⟩
    | some state =>
      have hTagTrue : tag = true := hTag
      let word := encSilentOption encNextLayerState (some state)
      have hReset : LayerControllerResetReady layout (cfg.tapes.withState none)
          [] word (fun _ => word) (fun _ => 0) := by
        refine ⟨hReady.words rfl, hReady.origins rfl, ?_, ?_, fun _ _ => Nat.zero_le _⟩
        · intro i hi
          have he : i = copy 1 := List.mem_singleton.mp hi
          subst i
          exact hReady.words rfl 1
        · intro i hi
          have he : i = copy 1 := List.mem_singleton.mp hi
          subst i
          exact hReady.origins rfl 1
      obtain ⟨ht, ⟨trace, hr, _⟩, _⟩ :=
        resetLayerController_fromCfg layout cfg [] word _ _ hReset
      have hLen : trace.length ≤ 6 * width + 22 := by
        have h := ht.length_le hr
        change trace.length ≤ (2 + 3 * (([] : List Bool).length + 1) + 1) +
          (3 * word.length + 10) + (0 + 2 + 3 * (word.length + 1) + 1) at h
        simp only [List.length_nil] at h
        dsimp only [word] at h
        omega
      rw [hTagTrue]
      exact ⟨trace, _, hLen, hr, rfl, rfl, rfl⟩
  obtain ⟨trace, out, hLen, hr, hh, hd, hs⟩ := hBranch
  have hOut : Dispatch.embed tag out = final :=
    AuxPDA.Cfg.ext (Cfg.ext ((Dispatch.embed_halted_iff tag out).mpr hh)
      (congrArg (fun c : Cfg m Bool Unit input => c.inputPos) hd)
      (congrArg (fun c : Cfg m Bool Unit input => c.workTapes) hd)
      (congrArg (fun c : Cfg m Bool Unit input => c.workTapePos) hd)
      (congrArg (fun c : Cfg m Bool Unit input => c.output) hd)) hs
  have hRun : machine.runBranch entry (0 :: trace) = some final := by
    change (dispatch phase select).runBranch (Dispatch.entry _ cfg) (0 :: trace) = _
    rw [Dispatch.runBranch_entry]
    change ((phase tag).runBranch (Dispatch.start phase tag cfg) trace).map
      (Dispatch.embed tag) = _
    rw [hr, Option.map_some, hOut]
  have ht : machine.HaltsWithin cost entry :=
    (haltsWithin_of_runBranch_of_actions_length_le_one machine det hRun rfl).mono
      (by change trace.length + 1 ≤ 6 * width + 23; omega)
  refine ⟨ht, ⟨0 :: trace, hRun, ?_⟩, ?_⟩
  · intro other endCfg hRun' hHalt
    have he := runBranch_unique_of_actions_length_le_one machine det hRun' hRun hHalt rfl
    exact ⟨he, Option.some.inj ((he ▸ hRun').symm.trans hRun)⟩
  · intro radius hRadius indices endCfg hr'
    exact abs_workTapePos_le_of_length_le hr' hRadius (ht.length_le hr')



/-- The in-place update preserves selection and leaves a safe source for publishing the
next state. An unsuccessful sweep may leave an arbitrary reply word and head position. -/
private theorem nativeLayerReplyData_publicationReady {m : ℕ} {S T : Type}
    (copy : Fin 3 ↪ Fin m) (status : Fin m)
    (raw : AuxPDA.Cfg m Bool Bool S input) (out : AuxPDA.Cfg m Bool Bool T input)
    (resume : LayerReplyContext) (width : ℕ) (hStatus : status ≠ copy 1)
    (hCandidate : raw.tapes.workTapes (copy 0) = tapeOfList [] ∧ raw.tapes.workTapePos (copy 0) = 0)
    (hScratch : raw.tapes.workTapes (copy 2) = tapeOfList [] ∧ raw.tapes.workTapePos (copy 2) = 0)
    (hAccepted : Loop.test (nativeLayerScanGuard status (copy 1)) raw = true →
      ∃ answer, NativeLayerReplySuccess status (copy 1) raw resume width answer)
    (hPost : out.tapes.withState (none : Option Unit) =
      nativeLayerReplyData status (copy 1) raw resume width) :
    let next := applyLayerReply (resume, nativeLayerSweepObserve status (copy 1) width raw)
    LayerChildPublicationReady copy status out next ∧
      (encSilentOption encNextLayerState next).length ≤ width := by
  intro next
  obtain ⟨_, _, hPos, hTapes⟩ := nativeLayerReplyData_frame status (copy 1) raw resume width
  have hHeads : out.tapes.workTapePos = raw.tapes.workTapePos :=
    (congrArg Cfg.workTapePos hPost).trans hPos
  have hKeep (i : Fin m) (hi : i ≠ copy 1) :
      out.tapes.workTapes i = raw.tapes.workTapes i :=
    (congrArg (fun c => c.workTapes i) hPost).trans (hTapes i hi)
  have hBlank : out.tapes.workTapes (copy 0) = tapeOfList [] :=
    (hKeep _ (copy.injective.ne (by decide))).trans hCandidate.1
  by_cases h : Loop.test (nativeLayerScanGuard status (copy 1)) raw = true
  · obtain ⟨answer, hGood⟩ := hAccepted h
    have hNext : next = some (resume.advance answer) := by
      dsimp only [next]
      rw [hGood.observed]
      rfl
    have hReply : out.tapes.workTapes (copy 1)
      = tapeOfList (encSilentOption encNextLayerState next) := by
      change (out.tapes.withState (none : Option Unit)).workTapes (copy 1) = _
      rw [hPost]
      simp only [nativeLayerReplyData, h, ite_true, Function.update_self]
      rfl
    have hTag : Loop.test (nativeLayerScanGuard status (copy 1)) out = true := by
      apply (nativeLayerScanGuard_test status (copy 1) out).mpr
      refine ⟨?_, ?_⟩
      · change out.tapes.workTapes status (out.tapes.workTapePos status) = _
        rw [hKeep status hStatus, hHeads]
        exact ((nativeLayerScanGuard_test status (copy 1) raw).mp h).1
      · change out.tapes.workTapes (copy 1) (out.tapes.workTapePos (copy 1)) = _
        rw [hReply, hHeads, hGood.atOrigin, hNext, tapeOfList_zero]
        rfl
    refine ⟨⟨hBlank, hTag.trans ?_, ?_, ?_⟩, ?_⟩
    · rw [hNext]
      rfl
    · intro _ i
      fin_cases i
      · exact hBlank
      · exact hReply
      · exact (hKeep _ (copy.injective.ne (by decide))).trans hScratch.1
    · intro _ i
      rw [hHeads]
      fin_cases i
      · exact hCandidate.2
      · exact hGood.atOrigin
      · exact hScratch.2
    · dsimp only [next]
      rw [hGood.observed]
      exact hGood.width_le
  · have hc : ¬(raw.tapes.workTapeSymbols status = some true ∧
        raw.tapes.workTapeSymbols (copy 1) = some true) :=
      fun he => h ((nativeLayerScanGuard_test status (copy 1) raw).mpr he)
    have hObs : nativeLayerSweepObserve status (copy 1) width raw = none := by
      simp [nativeLayerSweepObserve, hc]
    have hNext : next = none := by
      dsimp only [next]
      rw [hObs]
      rfl
    have hCells : out.tapes.workTapes = raw.tapes.workTapes := by
      change (out.tapes.withState (none : Option Unit)).workTapes = _
      rw [hPost]
      simp [nativeLayerReplyData, h, Cfg.withState]
    have hTag : Loop.test (nativeLayerScanGuard status (copy 1)) out =
        Loop.test (nativeLayerScanGuard status (copy 1)) raw := by
      simp only [Loop.test, nativeLayerScanGuard, Cfg.workTapeSymbols, hCells, hHeads]
    refine ⟨⟨hBlank, ?_, ?_, ?_⟩, ?_⟩
    · rw [hTag, hNext]
      exact Bool.eq_false_iff.mpr h
    · rw [hNext]
      intro hn
      cases hn
    · rw [hNext]
      intro hn
      cases hn
    · rw [hNext]
      exact Nat.zero_le _

/-- The nested view is a sweep entry on six bounded words with its reset marker in place. -/
private def LayerSweepWorkspaceOn {core capacity big : ℕ} {S : Type}
    (layout : ReplayVisitLayout core) (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big)
    (marker : List Bool) (width : ℕ) (cfg : AuxPDA.Cfg big Bool Bool S input) : Prop :=
  ∃ words : Fin 6 → List Bool, (∀ j, (words j).length ≤ width) ∧
    (⟨viewCfg pad (cfg.tapes.withState (none : Option Unit)), cfg.stack⟩ :
      AuxPDA.Cfg _ Bool Bool Unit input) =
      appendLayerTallyTape (layerSweepLoadEntry (capacity := capacity) layout words) marker

/-- The sweep uses register four for the reply. In the enclosing machine the
corresponding physical tape is reached through both workspace embeddings. -/
private abbrev layerSweepReplySlot {core capacity : ℕ} (layout : ReplayVisitLayout core) :
    Fin (core + 2 + 4 + capacity + 1 + 1) :=
  layerAppendEmbedding _ (layerSweepEntryDestination layout capacity 4)

/-- Publishing a successful reply restores the nested workspace with the reply
slot blank. The other five words and the marker retain their original bounds. -/
private theorem LayerSweepWorkspaceOn.publish {core capacity big : ℕ} {S : Type}
    {layout : ReplayVisitLayout core} {pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big}
    {marker : List Bool} {width : ℕ} {cfg : AuxPDA.Cfg big Bool Bool S input}
    (ready : LayerSweepWorkspaceOn layout pad marker width cfg)
    (pub : Fin 3 ↪ Fin big) (status : Fin big) (resume : LayerReplyContext) (replyWidth : ℕ)
    (hSource : pub 1 = pad (layerSweepReplySlot (capacity := capacity) layout))
    (hDest : pub 0 ∉ Set.range pad)
    (hLive : (applyLayerReply (resume, nativeLayerSweepObserve status (pub 1)
      replyWidth cfg)).isSome = true) :
    let next := applyLayerReply (resume, nativeLayerSweepObserve status (pub 1) replyWidth cfg)
    let raw : AuxPDA.Cfg big Bool Bool Unit input :=
      ⟨nativeLayerReplyData status (pub 1) cfg resume replyWidth, cfg.stack⟩
    let out : AuxPDA.Cfg big Bool Bool Unit input :=
      ⟨publishLayerChildStateData pub raw next, cfg.stack⟩
    LayerSweepWorkspaceOn layout pad marker width out := by
  intro next raw out
  obtain ⟨words, hWidth, hShape⟩ := ready
  let prev := appendLayerTallyTape (layerSweepLoadEntry (input := input) (capacity := capacity)
    layout words) marker
  let words' := Function.update words (4 : Fin 6) []
  let base := appendLayerTallyTape (layerSweepLoadEntry (input := input) (capacity := capacity)
    layout words') marker
  let slot := layerSweepReplySlot (capacity := capacity) layout
  have hWord (j : Fin 6) : (words' j).length ≤ width := by
    by_cases hj : j = 4
    · subst j
      rw [show words' 4 = [] from Function.update_self ..]
      exact Nat.zero_le _
    · rw [show words' j = words j from Function.update_of_ne hj ..]
      exact hWidth j
  have hBase : base.tapes.workTapes =
      Function.update prev.tapes.workTapes slot (tapeOfList []) :=
    embed_workTapes_replace (layerAppendEmbedding _) _ _ _ _ _ _
      (layerSweepLoadEntry_replace layout words 4 [])
  have hRawWord (i : Fin (core + 2 + 4 + capacity + 1 + 1)) :
      cfg.tapes.workTapes (pad i) = prev.tapes.workTapes i :=
    congrArg (fun c => c.tapes.workTapes i) hShape
  have hRawHead (i : Fin (core + 2 + 4 + capacity + 1 + 1)) :
      cfg.tapes.workTapePos (pad i) = prev.tapes.workTapePos i :=
    congrArg (fun c => c.tapes.workTapePos i) hShape
  have hOrigin : base.tapes.workTapePos slot = 0 := by
    let initial := layerSweepLoadEntry (input := input) (capacity := capacity) layout words'
    change (embed (layerAppendEmbedding _) initial.tapes _ _).workTapePos slot = _
    rw [embed_workTapePos_embed]
    exact layerSweepEntryRequest.initialCfg_targetHead layout 4
  obtain ⟨hRawInput, hRawOutput, hRawPositions, hRawTapes⟩ :=
    nativeLayerReplyData_frame status (pub 1) cfg resume replyWidth
  have hKeep (i : Fin _) (hi : i ≠ slot) :
      out.tapes.workTapes (pad i) = cfg.tapes.workTapes (pad i) ∧
        out.tapes.workTapePos (pad i) = cfg.tapes.workTapePos (pad i) := by
    have hSrc : pad i ≠ pub 1 := by rw [hSource]; exact pad.injective.ne hi
    have hTgt : pad i ≠ pub 0 := fun he => hDest ⟨i, he⟩
    have hLive' : next.isSome = true := hLive
    change (publishLayerChildStateData pub raw next).workTapes (pad i) = _ ∧
      (publishLayerChildStateData pub raw next).workTapePos (pad i) = _
    unfold publishLayerChildStateData
    rw [ite_eq_left hLive']
    have hp : pad i ∉ (layerChildPublicationReset pub).clear :=
      fun he => hSrc (List.mem_singleton.mp he)
    simp only [resetLayerControllerData, hp, ite_false]
    rw [show (layerChildPublicationReset pub).copy 0 = pub 0 from rfl,
      Function.update_of_ne hTgt]
    exact ⟨hRawTapes _ hSrc, congrFun hRawPositions _⟩
  have hClear : out.tapes.workTapes (pub 1) = tapeOfList [] ∧
      out.tapes.workTapePos (pub 1) = 0 := by
    have hLive' : next.isSome = true := hLive
    change (publishLayerChildStateData pub raw next).workTapes (pub 1) = _ ∧
      (publishLayerChildStateData pub raw next).workTapePos (pub 1) = _
    simp [publishLayerChildStateData, hLive', resetLayerControllerData,
      layerChildPublicationReset, tapeOfList_nil]
  have hIO : out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output := by
    change (publishLayerChildStateData pub raw next).inputPos = _ ∧
      (publishLayerChildStateData pub raw next).output = _
    unfold publishLayerChildStateData
    split <;> exact ⟨hRawInput, hRawOutput⟩
  refine ⟨words', hWord, AuxPDA.Cfg.ext (Cfg.ext ?_ ?_ ?_ ?_ ?_) ?_⟩
  · exact congrArg (fun c => c.tapes.state) hShape
  · exact hIO.1.trans (congrArg (fun c => c.tapes.inputPos) hShape)
  · funext i
    change out.tapes.workTapes (pad i) = base.tapes.workTapes i
    rw [hBase]
    by_cases hi : i = slot
    · subst i
      rw [← hSource, Function.update_self]
      exact hClear.1
    · rw [Function.update_of_ne hi]
      exact (hKeep i hi).1.trans (hRawWord i)
  · funext i
    change out.tapes.workTapePos (pad i) = base.tapes.workTapePos i
    by_cases hi : i = slot
    · subst i
      rw [← hSource]
      exact hClear.2.trans hOrigin.symm
    · exact (hKeep i hi).2.trans (hRawHead i)
  · exact hIO.2.trans (congrArg (fun c => c.tapes.output) hShape)
  · have hs := congrArg AuxPDA.Cfg.stack hShape
    exact hs

/-- The bounded nested view reconstructs a live controller configuration at a sweep entry. -/
private theorem LayerSweepWorkspaceOn.reembed {core capacity big : ℕ} {S : Type}
    {layout : ReplayVisitLayout core} {pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big}
    {marker : List Bool} {width : ℕ} {cfg : AuxPDA.Cfg big Bool Bool S input}
    (h : LayerSweepWorkspaceOn layout pad marker width cfg) :
    ∃ words : Fin 6 → List Bool, (∀ j, (words j).length ≤ width) ∧
      (⟨cfg.tapes.withState (none : Option Unit), cfg.stack⟩ :
        AuxPDA.Cfg _ Bool Bool Unit input) =
        (appendLayerTallyTape (layerSweepLoadEntry layout words) marker).embedTapes pad
          cfg.tapes.workTapes cfg.tapes.workTapePos := by
  obtain ⟨words, bounded, hs⟩ := h
  refine ⟨words, bounded, ?_⟩
  rw [← hs]
  exact AuxPDA.Cfg.ext (embed_viewCfg pad (cfg.tapes.withState none)).symm rfl

/-- The restored sweep entry has the initial input position and empty output. -/
private theorem LayerSweepWorkspaceOn.inputOutput {core capacity big : ℕ} {S : Type}
    {layout : ReplayVisitLayout core} {pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big}
    {marker : List Bool} {width : ℕ} {cfg : AuxPDA.Cfg big Bool Bool S input}
    (h : LayerSweepWorkspaceOn layout pad marker width cfg) :
    cfg.tapes.inputPos = 0 ∧ cfg.tapes.output = [] := by
  obtain ⟨_, _, hs⟩ := h
  exact ⟨congrArg (fun c => c.tapes.inputPos) hs, congrArg (fun c => c.tapes.output) hs⟩

/-- The nested sweep entry has the same head positions for every choice of bounded words. -/
private theorem LayerSweepWorkspaceOn.heads_eq {core capacity big : ℕ} {S T : Type}
    {layout : ReplayVisitLayout core} {pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big}
    {marker : List Bool} {width : ℕ}
    {before : AuxPDA.Cfg big Bool Bool S input} {after : AuxPDA.Cfg big Bool Bool T input}
    (hBefore : LayerSweepWorkspaceOn layout pad marker width before)
    (hAfter : LayerSweepWorkspaceOn layout pad marker width after)
    (i : Fin (core + 2 + 4 + capacity + 1 + 1)) :
    after.tapes.workTapePos (pad i) = before.tapes.workTapePos (pad i) := by
  obtain ⟨prior, _, hp⟩ := hBefore
  obtain ⟨written, _, hw⟩ := hAfter
  have he : (appendLayerTallyTape (layerSweepLoadEntry (input := input)
      (capacity := capacity) layout written) marker).tapes.workTapePos i =
        (appendLayerTallyTape (layerSweepLoadEntry (input := input)
          (capacity := capacity) layout prior) marker).tapes.workTapePos i := rfl
  exact (congrArg (fun c => c.tapes.workTapePos i) hw).trans
    (he.trans (congrArg (fun c => c.tapes.workTapePos i) hp).symm)

private theorem LayerSweepWorkspaceOn.congr {core capacity big : ℕ} {S T : Type}
    {layout : ReplayVisitLayout core} {pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big}
    {marker : List Bool} {width : ℕ}
    {old : AuxPDA.Cfg big Bool Bool S input} {new : AuxPDA.Cfg big Bool Bool T input}
    (h : LayerSweepWorkspaceOn layout pad marker width old)
    (ht : viewCfg pad (new.tapes.withState (none : Option Unit)) =
      viewCfg pad (old.tapes.withState (none : Option Unit)))
    (hs : new.stack = old.stack) :
    LayerSweepWorkspaceOn layout pad marker width new := by
  obtain ⟨words, bounded, hOld⟩ := h
  exact ⟨words, bounded, (AuxPDA.Cfg.ext ht hs).trans hOld⟩

private theorem LayerSweepWorkspaceOn.of_embedding {core capacity big : ℕ} {S T : Type}
    (layout : ReplayVisitLayout core) (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big)
    (marker : List Bool) (width : ℕ)
    (small : AuxPDA.Cfg (core + 2 + 4 + capacity + 1 + 1) Bool Bool S input)
    (large : AuxPDA.Cfg big Bool Bool T input)
    (cells : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ)
    (hTapes : large.tapes.withState (none : Option Unit) =
      (small.embedTapes pad cells heads).tapes.withState none)
    (hStack : large.stack = small.stack) :
    (∃ words : Fin 6 → List Bool, (∀ j, (words j).length ≤ width) ∧
      (⟨small.tapes.withState (none : Option Unit), small.stack⟩ :
        AuxPDA.Cfg _ Bool Bool Unit input) =
      appendLayerTallyTape (layerSweepLoadEntry (capacity := capacity) layout words) marker) →
    LayerSweepWorkspaceOn layout pad marker width large := by
  rintro ⟨words, bounded, hShape⟩
  refine ⟨words, bounded, ?_⟩
  rw [← hShape]
  refine AuxPDA.Cfg.ext ?_ hStack
  rw [hTapes]
  exact viewCfg_embed pad (small.tapes.withState (none : Option Unit)) cells heads

/-- The candidate and publication scratch sit outside the nested sweep.
The source is the sweep's actual resumed reply tape. -/
private structure LayerChildPublicationPlacement {small m : ℕ}
    (pad : Fin small ↪ Fin m) (pub : Fin 3 ↪ Fin m) (reply status : Fin m)
    (loaded : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) : Prop where
  source : pub 1 = reply
  sourceInside : pub 1 ∈ Set.range pad
  statusSeparate : status ≠ pub 1
  candidateOutside : pub 0 ∉ Set.range pad
  candidateBlank : loaded (pub 0) = tapeOfList []
  candidateOrigin : heads (pub 0) = 0
  scratchOutside : pub 2 ∉ Set.range pad
  scratchBlank : loaded (pub 2) = tapeOfList []
  scratchOrigin : heads (pub 2) = 0

private noncomputable def nativeLayerChildWithPublication {small big k : ℕ} {S Q : Type}
    (pad : Fin (small + 1) ↪ Fin big) (bank : Fin 4 ↪ Fin big) (copy pub : Fin 3 ↪ Fin big)
    (sweep : CountingAuxPDA (small + 1) Bool Bool S) (tm : MultiTapeTM (k + 1) Bool Q)
    (replyBank : LayerReplyTapes k big) (status : Fin big) :=
  (nativeLayerChildWithReply pad bank copy sweep tm replyBank status).seq
    (publishLayerChildState pub status)

private def NativeLayerChildWithPublicationSpec {core capacity big k : ℕ} {S Q : Type}
    (layout : ReplayVisitLayout core)
    (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big) (bank : Fin 4 ↪ Fin big)
    (copy pub : Fin 3 ↪ Fin big)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (tm : MultiTapeTM (k + 1) Bool Q) (replyBank : LayerReplyTapes k big) (status : Fin big)
    (input : List Bool) (command : LayerChildCommand) (incoming : Fin 6 → List Bool)
    (marker : List Bool)
    (extras : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ)
    (sweepClock width radius queryClock querySpace replyWidth workspaceWidth : ℕ) : Prop :=
    let old := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout incoming) marker
    let base := old.embedTapes pad extras heads
    let raw := nativeLayerChildCall pad bank copy sweep
    let first := Sequential.start raw base
    let program := nativeLayerChildWithPublication pad bank copy pub sweep tm replyBank status
    let start := Sequential.start program base
    let fuel := (9 * width + 28) + ((6 * width + 16) + sweepClock)
    let replyCost := max (queryClock + layerQueryPadding replyWidth) 1 + 1
    let pubCost := 6 * replyWidth + 23
    let preSpan := radius + max (9 * width + 28) (6 * width + 16) +
      querySpace + (big - (k + 1 + 1)) + layerQueryPadding replyWidth
    Finite (layerMachineState program) ∧
    program.HaltsWithin (fuel + replyCost + pubCost) start ∧
    (∀ trace out, program.runBranch start trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (preSpan + pubCost : ℕ)) ∧
    ∃ correspondence : ↥(raw.branches fuel first) ≃
      ↥(program.branches (fuel + replyCost + pubCost) start),
      ∀ trace, ∃ mid final,
        raw.runBranch first trace.val = some mid ∧ mid.Halted ∧
        program.runBranch start (correspondence trace).val = some final ∧ final.Halted ∧
        let observed := nativeLayerSweepObserve status (replyBank.registers 3) replyWidth mid
        let next := applyLayerReply (command.resume, observed)
        let after : AuxPDA.Cfg big Bool Bool Unit input :=
          ⟨nativeLayerReplyData status (replyBank.registers 3) mid command.resume replyWidth,
            mid.stack⟩
        final.tapes.withState (none : Option Unit) = publishLayerChildStateData pub after next ∧
          final.stack = mid.stack ∧
          (encSilentOption encNextLayerState next).length ≤ replyWidth ∧
          (next.isSome = true → LayerSweepWorkspaceOn layout pad marker workspaceWidth final) ∧
          ∀ i ∉ Set.range pad,
            final.tapes.workTapes i = Function.update (layerChildCallCells bank command extras)
              (pub 0) (tapeOfList (encSilentOption encNextLayerState next)) i ∧
            final.tapes.workTapePos i = heads i

/-- Recover a completed trace through a branch equivalence. Its image has the
observed trace and the same final configuration. -/
private theorem branches_equiv_symm_runBranch {m fuel : ℕ} {S : Type} {traces : Set (List ℕ)}
    {machine : CountingAuxPDA m Bool Bool S} {start out : AuxPDA.Cfg m Bool Bool S input}
    (equiv : traces ≃ machine.branches fuel start) (clock : machine.HaltsWithin fuel start)
    {trace : List ℕ} (hr : machine.runBranch start trace = some out) (hh : out.Halted) :
    ∃ source, (equiv source).val = trace ∧
      ∀ final, machine.runBranch start (equiv source).val = some final → final = out := by
  let actual : ↥(machine.branches fuel start) :=
    ⟨trace, (mem_branches_iff machine start fuel trace).2 ⟨clock.length_le hr, out, hr, hh⟩⟩
  let source := equiv.symm actual
  have he : (equiv source).val = trace := congrArg Subtype.val (equiv.apply_symm_apply actual)
  refine ⟨source, he, fun final hRun => ?_⟩
  rw [he, hr] at hRun
  exact Option.some.inj hRun.symm

/-- A child call and its native reply leave a candidate state for the controller.
Every complete child trace has one extension through reply handling and publication. -/
private theorem nativeLayerChildWithPublication_correct {core capacity big k : ℕ} {S Q : Type}
    (layout : ReplayVisitLayout core)
    (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big) (bank : Fin 4 ↪ Fin big)
    (copy pub : Fin 3 ↪ Fin big)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (tm : MultiTapeTM (k + 1) Bool Q) (replyBank : LayerReplyTapes k big) (status : Fin big)
    (command : LayerChildCommand) (incoming : Fin 6 → List Bool) (marker : List Bool)
    (extras : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ)
    (sweepClock width radius queryClock querySpace replyWidth workspaceWidth : ℕ)
    (hChild : NativeLayerChildCallSpec layout pad bank copy sweep input command incoming marker
      extras heads sweepClock width radius)
    (hReplied : NativeLayerChildWithReplySpec layout pad bank copy sweep tm replyBank status
      input command incoming marker extras heads sweepClock width radius
      queryClock querySpace replyWidth)
    (hPlacement : LayerChildPublicationPlacement pad pub (replyBank.registers 3) status
      (layerChildCallCells bank command extras) heads)
    (hSource : pub 1 = pad (layerSweepReplySlot (capacity := capacity) layout))
    (hWorkspace :
      let old := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout incoming) marker
      let raw := nativeLayerChildCall pad bank copy sweep
      let first := Sequential.start raw (old.embedTapes pad extras heads)
      ∀ trace out, raw.runBranch first trace = some out → out.Halted →
        Loop.test (nativeLayerScanGuard status (replyBank.registers 3)) out = true →
        LayerSweepWorkspaceOn layout pad marker workspaceWidth out) :
    NativeLayerChildWithPublicationSpec layout pad bank copy pub sweep tm replyBank status
      input command incoming marker extras heads sweepClock width radius
      queryClock querySpace replyWidth workspaceWidth := by
  unfold NativeLayerChildWithPublicationSpec
  intro old base raw first program start fuel replyCost pubCost preSpan
  let reply := nativeLayerReply tm replyBank status
  let prior := nativeLayerChildWithReply pad bank copy sweep tm replyBank status
  let ready := Sequential.start prior base
  let save := publishLayerChildState pub status
  let replyTape := replyBank.registers 3
  let next (c : AuxPDA.Cfg big Bool Bool (layerMachineState raw) input) :=
    applyLayerReply (command.resume, nativeLayerSweepObserve status replyTape replyWidth c)
  let snapshot (c : AuxPDA.Cfg big Bool Bool (layerMachineState raw) input) :
      AuxPDA.Cfg big Bool Bool Unit input :=
    ⟨nativeLayerReplyData status replyTape c command.resume replyWidth, c.stack⟩
  obtain ⟨hFinite, hTime, hHeads, replyEquiv, hReplay⟩ := hReplied
  let _ : Finite (layerMachineState prior) := hFinite
  let _ : Finite (layerMachineState save) := publishLayerChildState_finite pub status
  have hFinite' : Finite (layerMachineState program) :=
    inferInstanceAs (Finite (layerMachineState prior ⊕ layerMachineState save))
  obtain ⟨_, _, _, _, rawSpec⟩ := hChild
  have hOutside (trace mid) (hr : raw.runBranch first trace = some mid) (hh : mid.Halted)
      (i : Fin big) (hi : i ∉ Set.range pad) :
      mid.tapes.workTapes i = layerChildCallCells bank command extras i ∧
        mid.tapes.workTapePos i = heads i := by
    obtain ⟨_, reached, _, _, _, hm⟩ := (rawSpec trace mid hh).mp hr
    subst mid
    let loaded := layerChildCallCells bank command extras
    exact ⟨embed_workTapes_of_notMem_range pad reached.tapes loaded heads hi,
      embed_workTapePos_of_notMem_range pad reached.tapes loaded heads hi⟩
  have hPlacements (trace mid) (hr : raw.runBranch first trace = some mid) (hh : mid.Halted) :
      (mid.tapes.workTapes (pub 0) = tapeOfList [] ∧ mid.tapes.workTapePos (pub 0) = 0) ∧
      (mid.tapes.workTapes (pub 2) = tapeOfList [] ∧ mid.tapes.workTapePos (pub 2) = 0) := by
    obtain ⟨hCandidate, hCandidatePos⟩ := hOutside trace mid hr hh _ hPlacement.candidateOutside
    obtain ⟨hScratch, hScratchPos⟩ := hOutside trace mid hr hh _ hPlacement.scratchOutside
    exact ⟨⟨hCandidate.trans hPlacement.candidateBlank,
        hCandidatePos.trans hPlacement.candidateOrigin⟩,
      ⟨hScratch.trans hPlacement.scratchBlank, hScratchPos.trans hPlacement.scratchOrigin⟩⟩
  have houtcomes (r : ↥(raw.branches fuel first)) :
      ∃ mid out, raw.runBranch first r.val = some mid ∧ mid.Halted ∧
        prior.runBranch ready (replyEquiv r).val = some out ∧ out.Halted ∧
        out.tapes.withState (none : Option Unit) = (snapshot mid).tapes ∧
        out.stack = mid.stack ∧ LayerChildPublicationReady pub status out (next mid) ∧
        (encSilentOption encNextLayerState (next mid)).length ≤ replyWidth := by
    obtain ⟨mid, after, final, hMid, hHalt, hAfter, hFinal, hPost, hStack, hSuccess, hTrace⟩ :=
      hReplay r
    let out := Sequential.right (First := layerMachineState raw) final
    have hStart : ready = Sequential.left reply first := by
      exact Sequential.start_seq raw reply _
    have hRun : prior.runBranch ready (replyEquiv r).val = some out := by
      rw [hStart, hTrace]
      exact Sequential.runBranch_append raw reply hMid hHalt hAfter
    have hOut : out.Halted := Option.map_eq_none_iff.mpr hFinal
    obtain ⟨hCandidate, hScratch⟩ := hPlacements r.val mid hMid hHalt
    have hn := nativeLayerReplyData_publicationReady pub status mid out command.resume replyWidth
      hPlacement.statusSeparate hCandidate hScratch (by rw [hPlacement.source]; exact hSuccess)
      (by rw [hPlacement.source]; exact hPost)
    have hn' : LayerChildPublicationReady pub status out (next mid) ∧
        (encSilentOption encNextLayerState (next mid)).length ≤ replyWidth := by
      simpa only [next, hPlacement.source] using hn
    exact ⟨mid, out, hMid, hHalt, hRun, hOut, hPost, hStack, hn'.1, hn'.2⟩
  have hBefore (trace out) (hr : prior.runBranch ready trace = some out) (hh : out.Halted) :
      ∃ mid, out.tapes.withState (none : Option Unit) = (snapshot mid).tapes ∧
        out.stack = mid.stack ∧ LayerChildPublicationReady pub status out (next mid) ∧
        (encSilentOption encNextLayerState (next mid)).length ≤ replyWidth := by
    obtain ⟨r, _, hFinal⟩ := branches_equiv_symm_runBranch replyEquiv hTime hr hh
    obtain ⟨mid, expected, _, _, he, _, hData, hs, hReady, hWidth⟩ := houtcomes r
    obtain rfl := hFinal expected he
    exact ⟨mid, hData, hs, hReady, hWidth⟩
  have hClock (trace out) (hr : prior.runBranch ready trace = some out) (hh : out.Halted) :
      save.HaltsWithin pubCost (Sequential.start save out) := by
    obtain ⟨mid, _, _, hReady, hWidth⟩ := hBefore trace out hr hh
    exact (publishLayerChildState_fromCfg pub status out (next mid) replyWidth hWidth hReady).1
  have hStart : start = Sequential.left save ready := by
    exact Sequential.start_seq prior save _
  rw [hStart]
  refine ⟨hFinite', Sequential.haltsWithin_left prior save hTime hClock, ?_, ?_⟩
  · intro trace out hr
    exact Sequential.abs_workTapePos_le_of_second_haltsWithin prior save hHeads hClock hr
  · obtain ⟨publishEquiv, hPublished⟩ := Sequential.branches_equiv_of_deterministic_second
      prior save ready hTime (publishLayerChildState_deterministic pub status) hClock
    refine ⟨replyEquiv.trans publishEquiv, ?_⟩
    intro r
    obtain ⟨mid, expected, hMid, hHalt, hExpected, _, hData, hs, hReady, hWidth⟩ := houtcomes r
    obtain ⟨out, after, final, hOut, hh, hSave, hFinal, hTrace⟩ := hPublished (replyEquiv r)
    have he : out = expected := Option.some.inj (hOut.symm.trans hExpected)
    subst out
    obtain ⟨_, ⟨_, _, hUnique⟩, _⟩ :=
      publishLayerChildState_fromCfg pub status expected (next mid) replyWidth hWidth hReady
    obtain ⟨_, hf⟩ := hUnique after final hSave hFinal
    have hStack : final.stack = mid.stack := by rw [hf]; exact hs
    have hPublishedData : final.tapes.withState (none : Option Unit) =
        publishLayerChildStateData pub (snapshot mid) (next mid) := by
      rw [hf]
      let data := publishLayerChildStateData pub expected (next mid)
      have he : data.withState (none : Option Unit) = data := by
        unfold data publishLayerChildStateData
        split <;> rfl
      change data.withState (none : Option Unit) = _
      rw [he]
      exact congrArg (fun c : Cfg big Bool Unit input =>
        publishLayerChildStateData pub ⟨c, []⟩ (next mid)) hData
    refine ⟨mid, Sequential.right final, hMid, hHalt, ?_,
      Option.map_eq_none_iff.mpr hFinal, hPublishedData, hStack, hWidth, ?_, ?_⟩
    · change (prior.seq save).runBranch (Sequential.left save ready)
        (publishEquiv (replyEquiv r)).val = _
      rw [hTrace]
      exact Sequential.runBranch_append prior save hExpected hh hSave
    · intro hLive
      change (next mid).isSome = true at hLive
      have hGuard : Loop.test (nativeLayerScanGuard status replyTape) mid = true := by
        apply (nativeLayerScanGuard_test status replyTape mid).mpr
        by_contra hFlags
        simp [next, nativeLayerSweepObserve, applyLayerReply, hFlags] at hLive
      have hReady := hWorkspace r.val mid hMid hHalt hGuard
      have hReady' := hReady.publish pub status command.resume replyWidth hSource
        hPlacement.candidateOutside (by simpa only [hPlacement.source, next] using hLive)
      rw [hPlacement.source] at hReady'
      refine hReady'.congr (congrArg (viewCfg pad) ?_) hStack
      change final.tapes.withState none =
        (publishLayerChildStateData pub (snapshot mid) (next mid)).withState none
      rw [hPublishedData]
      unfold publishLayerChildStateData
      split <;> rfl
    · intro i hi
      obtain ⟨hRawWord, hRawPos⟩ := hOutside r.val mid hMid hHalt i hi
      have hReplyInside : replyTape ∈ Set.range pad := by
        change replyBank.registers 3 ∈ Set.range pad
        rw [← hPlacement.source]
        exact hPlacement.sourceInside
      have hReply : i ≠ replyTape := fun he => hi (he.symm ▸ hReplyInside)
      obtain ⟨_, _, hPositions, hTapes⟩ :=
        nativeLayerReplyData_frame status replyTape mid command.resume replyWidth
      have hWord : (snapshot mid).tapes.workTapes i = mid.tapes.workTapes i := hTapes i hReply
      have hPos : (snapshot mid).tapes.workTapePos i = mid.tapes.workTapePos i :=
        congrFun hPositions i
      have hSrc : i ≠ pub 1 := fun he => hi (he.symm ▸ hPlacement.sourceInside)
      let word := encSilentOption encNextLayerState (next mid)
      let data := publishLayerChildStateData pub (snapshot mid) (next mid)
      have hEffect : data.workTapes i = Function.update (snapshot mid).tapes.workTapes
          (pub 0) (tapeOfList word) i ∧
          data.workTapePos i = (snapshot mid).tapes.workTapePos i := by
        unfold data publishLayerChildStateData
        split
        · simp only [resetLayerControllerData, layerChildPublicationReset, List.mem_singleton,
            ite_eq_right hSrc]
          exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      have hp := congrArg (fun c : Cfg big Bool Unit input => c.workTapePos i) hPublishedData
      refine ⟨?_, hp.trans (hEffect.2.trans (hPos.trans hRawPos))⟩
      change (final.tapes.withState (none : Option Unit)).workTapes i = _
      rw [hPublishedData, hEffect.1]
      by_cases hTarget : i = pub 0
      · subst i
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hTarget, Function.update_of_ne hTarget, hWord, hRawWord]

end LayerChildStatePublication

open MultiTapeTM in
private structure LayerSweepReplyExit {small : ℕ} {S : Type}
    (reply : Fin small) (out : AuxPDA.Cfg small Bool Bool S input) (answer : Option ℕ) : Prop where
  inputOrigin : out.tapes.inputPos = 0
  outputBlank : out.tapes.output = []
  replyOrigin : out.tapes.workTapePos reply = 0
  replyWord : out.tapes.workTapes reply = tapeOfList (encLayerWeightReply (some answer))

open MultiTapeTM in
/-- The request loader supplies the continuation. The sweep owns the reply tape and
leaves the prefix, framing scratch and query workspace to the caller. -/
private structure LayerChildReplyPlacement {small big k : ℕ}
    (pad : Fin small ↪ Fin big) (bank : Fin 4 ↪ Fin big) (reply : Fin small)
    (r : LayerReplyTapes k big) (loaded : Fin big → ℤ → Option Bool)
    (heads : Fin big → ℤ) : Prop where
  continuation : r.registers 1 = bank 0
  reply : r.registers 3 = pad reply
  continuationOutside : bank 0 ∉ Set.range pad
  continuationOrigin : heads (bank 0) = 0
  prefixOutside : r.registers 0 ∉ Set.range pad
  prefixBlank : loaded (r.registers 0) = tapeOfList []
  prefixOrigin : heads (r.registers 0) = 1
  scratchOutside : r.registers 2 ∉ Set.range pad
  scratchBlank : loaded (r.registers 2) = tapeOfList []
  scratchOrigin : heads (r.registers 2) = 0
  queryOutside : ∀ i : Fin (k + 1), r.query i.castSucc ∉ Set.range pad
  queryBlank : ∀ i : Fin (k + 1), loaded (r.query i.castSucc) = fun _ => none
  queryOrigin : ∀ i : Fin (k + 1), heads (r.query i.castSucc) = 0

open MultiTapeTM in
private theorem LayerChildReplyPlacement.ready {small big k : ℕ} {F G S Q : Type}
    (pad : Fin small ↪ Fin big) (bank : Fin 4 ↪ Fin big) (reply : Fin small)
    (r : LayerReplyTapes k big) (cmd : LayerChildCommand)
    (extras : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ)
    (placement : LayerChildReplyPlacement pad bank reply r
      (layerChildCallCells bank cmd extras) heads)
    (out : AuxPDA.Cfg small Bool Bool S input) (answer : Option ℕ)
    (hExit : LayerSweepReplyExit reply out answer)
    (tm : MultiTapeTM (k + 1) Bool Q) (clock space width : ℕ)
    (hQuery : ReplayBufferedQuery tm input (encLayerReplyInput (cmd.resume, some answer))
      (encSilentOption encNextLayerState (applyLayerReply (cmd.resume, some answer))) clock space)
    (hInput : (encLayerReplyInput (cmd.resume, some answer)).length ≤ width)
    (hOutput : (encSilentOption encNextLayerState
      (applyLayerReply (cmd.resume, some answer))).length ≤ width) :
    let loaded := layerChildCallCells bank cmd extras
    let large := Sequential.right (First := F)
      (Sequential.right (First := G) (out.embedTapes pad loaded heads))
    NativeLayerReplyReady tm r large cmd.resume answer clock space width := by
  intro loaded large
  let tapes := embed pad out.tapes loaded heads
  have hResume : loaded (bank 0) = tapeOfList (encLayerReplyContext cmd.resume) := by
    simp [loaded, layerChildCallCells, bank.injective.eq_iff]
  have hWord (i : Fin 4) : tapes.workTapes (r.registers i) =
      tapeOfList (![[], encLayerReplyContext cmd.resume, [], encLayerWeightReply (some answer)] i)
      := by
    fin_cases i
    · exact (embed_workTapes_of_notMem_range _ _ _ _ placement.prefixOutside).trans
        placement.prefixBlank
    · change tapes.workTapes (r.registers 1) = _
      rw [placement.continuation]
      exact (embed_workTapes_of_notMem_range _ _ _ _ placement.continuationOutside).trans hResume
    · exact (embed_workTapes_of_notMem_range _ _ _ _ placement.scratchOutside).trans
        placement.scratchBlank
    · change tapes.workTapes (r.registers 3) = _
      rw [placement.reply]
      exact (embed_workTapes_embed _ _ _ _ _).trans hExit.replyWord
  have hPosition (i : Fin 4) : tapes.workTapePos (r.registers i) = ![1, 0, 0, 0] i := by
    fin_cases i
    · exact (embed_workTapePos_of_notMem_range _ _ _ _ placement.prefixOutside).trans
        placement.prefixOrigin
    · change tapes.workTapePos (r.registers 1) = _
      rw [placement.continuation]
      exact (embed_workTapePos_of_notMem_range _ _ _ _ placement.continuationOutside).trans
        placement.continuationOrigin
    · exact (embed_workTapePos_of_notMem_range _ _ _ _ placement.scratchOutside).trans
        placement.scratchOrigin
    · change tapes.workTapePos (r.registers 3) = _
      rw [placement.reply]
      exact (embed_workTapePos_embed _ _ _ _ _).trans hExit.replyOrigin
  refine ⟨⟨hExit.inputOrigin, hExit.outputBlank, hWord, hPosition⟩, ?_, ?_, hQuery, hInput, hOutput⟩
  · intro i
    exact (embed_workTapes_of_notMem_range pad out.tapes loaded heads
      (placement.queryOutside i)).trans (placement.queryBlank i)
  · intro i
    exact (embed_workTapePos_of_notMem_range pad out.tapes loaded heads
      (placement.queryOutside i)).trans (placement.queryOrigin i)

open MultiTapeTM in
/-- The scan guard reads only its two mapped work tapes. -/
private theorem nativeLayerScanGuard_embedTapes {small big : ℕ} {S : Type}
    (pad : Fin small ↪ Fin big) (status reply : Fin small)
    (out : AuxPDA.Cfg small Bool Bool S input)
    (cells : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ) :
    Loop.test (nativeLayerScanGuard (pad status) (pad reply)) (out.embedTapes pad cells heads) =
      Loop.test (nativeLayerScanGuard status reply) out := by
  simp only [Loop.test, nativeLayerScanGuard, AuxPDA.Cfg.embedTapes, embed_workTapeSymbols_embed]

open MultiTapeTM in
/-- Run the reply update on the cells reached by the sweep. Only the accepted sweep exits
need supply the declared reply word and its origin. -/
private theorem nativeLayerChildWithReply_of_sweep_exit {core capacity big k : ℕ}
    {S Q : Type} [Finite Q] (layout : ReplayVisitLayout core)
    (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big) (bank : Fin 4 ↪ Fin big)
    (copy : Fin 3 ↪ Fin big) (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (tm : MultiTapeTM (k + 1) Bool Q) (r : LayerReplyTapes k big)
    (status reply : Fin (core + 2 + 4 + capacity + 1 + 1))
    (cmd : LayerChildCommand) (incoming : Fin 6 → List Bool) (marker : List Bool)
    (extras : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ)
    (sweepClock width radius clock space replyWidth : ℕ) (answer : Option ℕ)
    (hChild : NativeLayerChildCallSpec layout pad bank copy sweep input cmd incoming marker
      extras heads sweepClock width radius)
    (placement : LayerChildReplyPlacement pad bank reply r
      (layerChildCallCells bank cmd extras) heads)
    (hQuery : ReplayBufferedQuery tm input (encLayerReplyInput (cmd.resume, some answer))
      (encSilentOption encNextLayerState (applyLayerReply (cmd.resume, some answer))) clock space)
    (hInput : (encLayerReplyInput (cmd.resume, some answer)).length ≤ replyWidth)
    (hOutput : (encSilentOption encNextLayerState
      (applyLayerReply (cmd.resume, some answer))).length ≤ replyWidth) :
    let next := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout
      (Function.update incoming 5 (encLayerSweepRequest cmd.request))) marker
    let start := Sequential.start sweep next
    (∀ trace out, sweep.runBranch start trace = some out → out.Halted →
      Loop.test (nativeLayerScanGuard status reply) out = true →
      LayerSweepReplyExit reply out answer) →
    NativeLayerChildWithReplySpec layout pad bank copy sweep tm r (pad status)
      input cmd incoming marker extras heads sweepClock width radius clock space replyWidth := by
  intro next start hExit
  have hTrace := hChild.traces
  obtain ⟨setupTrace, hTrace⟩ := hTrace
  apply nativeLayerChildWithReply_correct layout pad bank copy sweep tm r (pad status)
    cmd incoming marker extras heads sweepClock width radius clock space replyWidth hChild
  intro trace out hRun hDone hAccept
  obtain ⟨tail, reached, _, hReached, hHalt, rfl⟩ := (hTrace trace out hDone).mp hRun
  change Loop.test (nativeLayerScanGuard (pad status) (r.registers 3))
    (reached.embedTapes pad (layerChildCallCells bank cmd extras) heads) = true at hAccept
  rw [placement.reply, nativeLayerScanGuard_embedTapes] at hAccept
  exact ⟨answer, placement.ready pad bank reply r cmd extras heads reached answer
    (hExit tail reached hReached hHalt hAccept) tm clock space replyWidth hQuery hInput hOutput⟩

open MultiTapeTM in
private theorem LayerSweepReplyExit.of_normalized {core capacity : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (out : AuxPDA.Cfg (core + 2 + 4 + capacity + 1 + 1) Bool Bool S input)
    (words : Fin 6 → List Bool) (marker : List Bool) (answer : Option ℕ)
    (shape : ⟨out.tapes.withState (none : Option Unit), out.stack⟩ =
      appendLayerTallyTape (layerSweepLoadEntry (capacity := capacity) layout words) marker)
    (hWord : out.tapes.workTapes (layerAppendEmbedding _ (Fin.last (core + 2 + 4 + capacity))) =
      tapeOfList (encLayerWeightReply (some answer))) :
    LayerSweepReplyExit (layerAppendEmbedding _ (Fin.last (core + 2 + 4 + capacity)))
      out answer := by
  let lift := layerAppendEmbedding (core + 2 + 4 + capacity + 1)
  let reply := Fin.last (core + 2 + 4 + capacity)
  have hPos : (layerSweepLoadEntry (input := input) (capacity := capacity) layout
      words).tapes.workTapePos reply = 0 :=
    layerSweepLoadEntry_head layout words 4
  have hBase : (appendLayerTallyTape (layerSweepLoadEntry (input := input) (capacity := capacity)
      layout words) marker).tapes.workTapePos (lift reply) = 0 :=
    (embed_workTapePos_embed lift (layerSweepLoadEntry layout words).tapes _ _ reply).trans hPos
  refine ⟨?_, ?_, ?_, hWord⟩
  · exact (congrArg (fun c => c.tapes.inputPos) shape).trans rfl
  · exact (congrArg (fun c => c.tapes.output) shape).trans rfl
  · exact (congrArg (fun c => c.tapes.workTapePos (lift reply)) shape).trans hBase

open MultiTapeTM in
private theorem nativeLayerSweepObserve_padded {small big : ℕ} {F G S : Type}
    (pad : Fin small ↪ Fin big) (status reply : Fin small) (width : ℕ)
    (out : AuxPDA.Cfg small Bool Bool S input)
    (cells : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ) :
    nativeLayerSweepObserve (pad status) (pad reply) width
      (Sequential.right (First := F)
        (Sequential.right (First := G) (out.embedTapes pad cells heads))) =
      nativeLayerSweepObserve status reply width out := by
  let tapes := embed pad out.tapes cells heads
  have hStatus : tapes.workTapeSymbols (pad status) = out.tapes.workTapeSymbols status :=
    embed_workTapeSymbols_embed _ _ _ _ _
  have hReply : tapes.workTapeSymbols (pad reply) = out.tapes.workTapeSymbols reply :=
    embed_workTapeSymbols_embed _ _ _ _ _
  have hWord : tapes.workTapes (pad reply) = out.tapes.workTapes reply :=
    embed_workTapes_embed _ _ _ _ _
  change (if tapes.workTapeSymbols (pad status) = some true ∧
      tapes.workTapeSymbols (pad reply) = some true then
      (Decoder.nat.option.option).decode (readSweepWord (tapes.workTapes (pad reply)) 0 width)
    else none) = nativeLayerSweepObserve status reply width out
  rw [hStatus, hReply, hWord]
  rfl

open MultiTapeTM in
/-- The fixed setup prefix leaves the same tagged reply on every complete sweep trace.
In particular, a rejected trace and a successful false-child reply remain distinct. -/
private theorem NativeLayerChildCallSpec.replies {core capacity big : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big) (bank : Fin 4 ↪ Fin big)
    (copy : Fin 3 ↪ Fin big) (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (input : List Bool) (command : LayerChildCommand) (incoming : Fin 6 → List Bool)
    (marker : List Bool) (extras : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ)
    (sweepClock width radius : ℕ)
    (status reply : Fin (core + 2 + 4 + capacity + 1 + 1)) (replyWidth : ℕ)
    (hCall : NativeLayerChildCallSpec layout pad bank copy sweep input command incoming marker
      extras heads sweepClock width radius) :
    let old := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout incoming) marker
    let next := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout
      (Function.update incoming 5 (encLayerSweepRequest command.request))) marker
    let entry := Sequential.start sweep next
    let program := nativeLayerChildCall pad bank copy sweep
    let start := Sequential.start program (old.embedTapes pad extras heads)
    ∃ setupTrace, ∀ trace answer,
      (∃ out, program.runBranch start trace = some out ∧ out.Halted ∧
        nativeLayerSweepObserve (pad status) (pad reply) replyWidth out = answer) ↔
      ∃ tail reached, trace = setupTrace ++ tail ∧ sweep.runBranch entry tail = some reached ∧
        reached.Halted ∧ nativeLayerSweepObserve status reply replyWidth reached = answer := by
  intro old next entry program start
  obtain ⟨_, _, _, setupTrace, hTrace⟩ := hCall
  refine ⟨setupTrace, fun trace answer => ?_⟩
  constructor
  · rintro ⟨out, hRun, hHalted, hAnswer⟩
    obtain ⟨tail, reached, hPrefix, hBranch, hDone, rfl⟩ := (hTrace trace out hHalted).mp hRun
    exact ⟨tail, reached, hPrefix, hBranch, hDone,
      ((nativeLayerSweepObserve_padded pad status reply replyWidth reached _ _).symm.trans
        hAnswer)⟩
  · rintro ⟨tail, reached, rfl, hBranch, hHalted, hAnswer⟩
    let large := reached.embedTapes pad (layerChildCallCells bank command extras) heads
    let final : AuxPDA.Cfg big Bool Bool (layerMachineState program) input :=
      Sequential.right (Sequential.right large)
    have hFinal : final.Halted :=
      Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mpr hHalted)
    refine ⟨final, (hTrace _ final hFinal).mpr ⟨tail, reached, rfl, hBranch, hHalted, rfl⟩,
      hFinal, ?_⟩
    exact (nativeLayerSweepObserve_padded pad status reply replyWidth reached _ _).trans hAnswer

section ExactLayerChildReply

open MultiTapeTM

/-- A readable reply on a complete trace. The outer option distinguishes an
unsuccessful trace from a successful reply with no finite weight. -/
private def NativeLayerReplyTrace {m : ℕ} {S : Type}
    (sweep : CountingAuxPDA m Bool Bool S) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (status reply : Fin m) (width : ℕ) (answer : Option ℕ) (trace : List ℕ) : Prop :=
  ∃ out, sweep.runBranch cfg trace = some out ∧ out.Halted ∧
    nativeLayerSweepObserve status reply width out = some answer

/-- Exactly one complete trace reports the expected reply. Other complete traces
report no reply. -/
private def NativeLayerExactReply {m : ℕ} {S : Type}
    (sweep : CountingAuxPDA m Bool Bool S) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (status reply : Fin m) (width : ℕ) (expected : Option ℕ) : Prop :=
  (∃! trace, NativeLayerReplyTrace sweep cfg status reply width expected trace) ∧
    ∀ trace ans, NativeLayerReplyTrace sweep cfg status reply width ans trace → ans = expected

private theorem nativeLayerSweepObserve_flags {m : ℕ} {S : Type}
    {out : AuxPDA.Cfg m Bool Bool S input} {status reply : Fin m} {width : ℕ}
    {ans : Option ℕ} (h : nativeLayerSweepObserve status reply width out = some ans) :
    out.tapes.workTapeSymbols status = some true ∧ out.tapes.workTapeSymbols reply = some true := by
  unfold nativeLayerSweepObserve at h
  split at h
  · assumption
  · cases h

private theorem NativeLayerExactReply.of_flags {m : ℕ} {S : Type}
    (sweep : CountingAuxPDA m Bool Bool S) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (status reply : Fin m) (width : ℕ) (expected : Option ℕ)
    (fits : (encLayerWeightReply (some expected)).length ≤ width) :
    let accepts (trace : List ℕ) (out : AuxPDA.Cfg m Bool Bool S input) :=
      sweep.runBranch cfg trace = some out ∧ out.Halted ∧
        out.tapes.workTapeSymbols status = some true ∧ out.tapes.workTapeSymbols reply = some true
    (∃! trace, ∃ out, accepts trace out) →
    (∀ trace out, accepts trace out →
      out.tapes.workTapes reply = tapeOfList (encLayerWeightReply (some expected))) →
    NativeLayerExactReply sweep cfg status reply width expected := by
  intro accepts hUnique hWord
  have hEquiv (trace) :
      NativeLayerReplyTrace sweep cfg status reply width expected trace ↔
        ∃ out, accepts trace out := by
    constructor
    · rintro ⟨out, hr, hh, ho⟩
      exact ⟨out, hr, hh, nativeLayerSweepObserve_flags ho⟩
    · rintro ⟨out, h⟩
      exact ⟨out, h.1, h.2.1,
        nativeLayerSweepObserve_of_reply out status reply width expected h.2.2
          (hWord trace out h) fits⟩
  refine ⟨(existsUnique_congr hEquiv).mpr hUnique, ?_⟩
  rintro trace ans ⟨out, hr, hh, ho⟩
  have h := nativeLayerSweepObserve_of_reply out status reply width expected
    (nativeLayerSweepObserve_flags ho)
    (hWord trace out ⟨hr, hh, nativeLayerSweepObserve_flags ho⟩) fits
  exact Option.some.inj (ho.symm.trans h)

/-- A child call adds its fixed setup prefix to the single successful sweep trace. -/
private theorem NativeLayerChildCallSpec.exactReply {core capacity big : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big) (bank : Fin 4 ↪ Fin big)
    (copy : Fin 3 ↪ Fin big) (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (command : LayerChildCommand) (incoming : Fin 6 → List Bool) (marker : List Bool)
    (extras : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ)
    (clock width radius : ℕ) (status reply : Fin (core + 2 + 4 + capacity + 1 + 1))
    (replyWidth : ℕ) (expected : Option ℕ)
    (hCall : NativeLayerChildCallSpec layout pad bank copy sweep input command incoming marker
      extras heads clock width radius) :
    let old := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout incoming) marker
    let prepared := Function.update incoming 5 (encLayerSweepRequest command.request)
    let next := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout prepared) marker
    let entry := Sequential.start sweep next
    let raw := nativeLayerChildCall pad bank copy sweep
    let start := Sequential.start raw (old.embedTapes pad extras heads)
    NativeLayerExactReply sweep entry status reply replyWidth expected →
    NativeLayerExactReply raw start (pad status) (pad reply) replyWidth expected := by
  intro old prepared next entry raw start hExact
  obtain ⟨fixed, split⟩ := NativeLayerChildCallSpec.replies layout pad bank copy sweep input
    command incoming marker extras heads clock width radius status reply replyWidth hCall
  have hSplit (trace ans) :
      NativeLayerReplyTrace raw start (pad status) (pad reply) replyWidth ans trace ↔
        ∃ tail, trace = fixed ++ tail ∧ NativeLayerReplyTrace sweep entry status reply
          replyWidth ans tail := by
    constructor
    · intro h
      obtain ⟨tail, out, he, hr, hh, ho⟩ := (split trace (some ans)).mp h
      exact ⟨tail, he, out, hr, hh, ho⟩
    · rintro ⟨tail, he, out, hr, hh, ho⟩
      exact (split trace (some ans)).mpr ⟨tail, out, he, hr, hh, ho⟩
  obtain ⟨⟨trace, hTrace, hUnique⟩, hValue⟩ := hExact
  refine ⟨⟨fixed ++ trace, (hSplit _ _).mpr ⟨trace, rfl, hTrace⟩, ?_⟩, ?_⟩
  · intro other hOther
    obtain ⟨tail, he, ht⟩ := (hSplit other expected).mp hOther
    exact he.trans (congrArg (fixed ++ ·) (hUnique tail ht))
  · intro other ans hOther
    obtain ⟨tail, _, ht⟩ := (hSplit other ans).mp hOther
    exact hValue tail ans ht

end ExactLayerChildReply

open MultiTapeTM in
/-- Clocks and reply guarantees needed by the controller for one prepared sweep request. -/
private def CompiledReusableLayerScanAt {N core capacity replyWork : ℕ} {S Q : Type}
    (C : LayeredSemiUnboundedCircuit (Fin N)) (layout : ReplayVisitLayout core)
    (machine : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (replyTM : MultiTapeTM (replyWork + 1) Bool Q)
    (clock radius width bound packetWidth replyClock replySpace replyWidth : ℕ)
    (marker : List Bool) (level : ℕ)
    (seed : Fin (Cslib.Code.JustesenFamily.codeLength N 0) → Bool) : Prop :=
  let m := core + 2 + 4 + capacity + 1
  let lift := layerAppendEmbedding m
  let status := layerSweepStatusTape layout capacity
  let reply := Fin.last (core + 2 + 4 + capacity)
  ∀ (target : LayerGate C level)
    (expectedCount expectedTotal : ℕ) (incoming : Fin 6 → List Bool),
    expectedCount ≤ N → expectedTotal ≤ N * bound →
    let request : LayerSweepRequest :=
      ⟨N, level, target.val.val, List.ofFn seed, expectedCount, expectedTotal⟩
    let base := layerSweepLoadEntry (input := input) (capacity := capacity) layout incoming
    let start := Sequential.start machine (appendLayerTallyTape base marker)
    let w := C.generatedGateWeight seed
    let reference := LayerTranscript.minimum C level w
    incoming 5 = encLayerSweepRequest request →
    (∀ slot, slot ≠ 5 → (incoming slot).length ≤ 3 * width) →
    (machine.HaltsWithin clock start ∧
      (∀ trace out, machine.runBranch start trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℕ))) ∧
      ((∀ g : LayerGate C level, C.Eval g.val →
        ∃! p : ProofTree C g.val, IsMinOn (ProofTree.weight w) Set.univ p) →
        expectedCount = reference.selected.card →
        expectedTotal = ∑ g ∈ reference.selected, reference.weightAt w g →
        let weight := (reference target).map (ProofTree.weight w)
        ∀ (big : ℕ) (pad : Fin (m + 1) ↪ Fin big) (bank : Fin 4 ↪ Fin big)
          (copy pub : Fin 3 ↪ Fin big) (r : LayerReplyTapes replyWork big)
          (extras : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ)
          (prior : List Bool) (resume : LayerReplyContext) (childWidth : ℕ),
          let command : LayerChildCommand := ⟨resume, request⟩
          (encSilentOption encLayerControllerCommand (some (.child command))).length ≤
            packetWidth →
          NativeLayerChildCallSpec layout pad bank copy machine input command
            (Function.update incoming 5 prior) marker extras heads
            clock childWidth radius →
          LayerChildReplyPlacement pad bank (lift reply) r
            (layerChildCallCells bank command extras) heads →
          LayerChildPublicationPlacement pad pub (r.registers 3) (pad (lift status))
            (layerChildCallCells bank command extras) heads →
          NativeLayerChildWithPublicationSpec layout pad bank copy pub machine replyTM r
            (pad (lift status)) input command (Function.update incoming 5 prior)
            marker extras heads clock childWidth radius replyClock replySpace replyWidth width ∧
          let base := appendLayerTallyTape
            (layerSweepLoadEntry (input := input) layout
              (Function.update incoming 5 prior)) marker
          let raw := nativeLayerChildCall pad bank copy machine
          let start := Sequential.start raw (base.embedTapes pad extras heads)
          NativeLayerExactReply raw start (pad (lift status)) (pad (lift reply))
            replyWidth weight)

open AuxPDA AuxPDACompiler MultiTapeTM in
/-- Each child call loads its request into the saved workspace, verifies the sweep,
and makes the reply available to the controller. -/
private theorem exists_compiledReusableLayerScan {A : Type} {encA : A ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (spaceWindow timeFactor timeDegree controllerFactor : ℕ) :
    let n (a : A) := (encA a).length
    let s (n : ℕ) := spaceWindow * (n.log2 + 1)
    let t (n : ℕ) := timeFactor * (n + 1) ^ timeDegree
    let count (n : ℕ) := compiledGateCount mStack mState k n (s n) (t n)
    let C (a : A) := compileAuxPDA M eStack eState (encA a) (s (n a)) (t (n a))
    let depth := depthConstant timeFactor timeDegree
    let bound (n : ℕ) := compiledLayerWeightBound (count n) depth
    ∃ (core capacity : ℕ) (layout : ReplayVisitLayout core) (Control : Type)
      (machine : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool Control)
      (clock : ℕ → ℕ) (spaceFactor wordFactor markerFactor : ℕ)
      (replyWork : ℕ) (ReplyControl : Type)
      (replyTM : MultiTapeTM (replyWork + 1) Bool ReplyControl)
      (replyClock : ℕ → ℕ) (replySpace replyFactor : ℕ),
      let marker (a : A) := layerSweepResetMarker markerFactor (n a)
      let width (a : A) := wordFactor * ((n a).log2 + 1)
      Finite Control ∧ Finite ReplyControl ∧
        (∀ i, |layout.origin i| ≤ 1) ∧ 1 ≤ spaceFactor ∧
        Cslib.PolynomiallyBounded replyClock ∧ Cslib.PolynomiallyBounded clock ∧
        ∀ (a : A) (level : ℕ)
          (seed : Fin (Cslib.Code.JustesenFamily.codeLength (count (n a)) 0) → Bool),
          CompiledReusableLayerScanAt (input := encA a) (C a) layout machine replyTM
            (clock (n a)) (spaceFactor * ((n a).log2 + 1)) (width a) (bound (n a))
            (controllerFactor * ((n a).log2 + 1)) (replyClock (n a))
            (replySpace * ((n a).log2 + 1)) (replyFactor * ((n a).log2 + 1))
            (marker a) level seed := by
  intro n s t count C depth bound
  obtain ⟨core, capacity, layout, S, sweep, sweepClock, markerFactor, wordFactor,
    hFinite, hClock, hOrigin, hsweep⟩ :=
    exists_compiledNativeLayerScan (encA := encA) M eStack eState spaceWindow timeFactor timeDegree
  let m := core + 2 + 4 + capacity + 1
  let replyInputFactor := 2 * controllerFactor + wordFactor + 1
  obtain ⟨replyWork, ReplyControl, hReplyFinite, replyTM, replyB, replyD, replySpace, readReply⟩ :=
    exists_layerReplyQuery encA replyInputFactor
  obtain ⟨outputFactor, hReplyOutput⟩ := layerReplyWord_length_le
  let replyFactor := max replyInputFactor (outputFactor * (replyInputFactor + 1))
  let replyClock (n : ℕ) := replyB * (n + 1) ^ replyD
  have hReplyClock : Cslib.PolynomiallyBounded replyClock := by
    dsimp only [replyClock]
    fun_prop
  let lift := layerAppendEmbedding m
  let status := layerSweepStatusTape layout capacity
  let reply := Fin.last (core + 2 + 4 + capacity)
  let reset := restoreNativeLayerSweepStatus (capacity := capacity) layout
  let finish := dispatch (layerContinuationCase reset)
    (nativeLayerScanGuard (lift status) (lift reply))
  let call := nativeLayerSweepWithReset layout sweep
  let clock (n : ℕ) := sweepClock n + (4 * (layerSweepResetMarker markerFactor n).length + 6)
  let radiusFactor := markerFactor + (4 * (2 * markerFactor) + 6)
  have hbound (n : ℕ) : (layerSweepResetMarker markerFactor n).length ≤
      2 * markerFactor * (n.log2 + 1) :=
    layerSweepResetMarker_length_le markerFactor n
  have hmarkerPoly : Cslib.PolynomiallyBounded (fun n =>
      (layerSweepResetMarker markerFactor n).length) :=
    (Cslib.polynomiallyBounded_mul_log2_add_one (2 * markerFactor)).mono_of_le hbound
  have hpoly : Cslib.PolynomiallyBounded clock := by
    dsimp only [clock]
    fun_prop
  let _ : Finite S := hFinite
  let _ : ∀ b, Finite (LayerContinuationState WorkWindowResetState b) :=
    layerContinuationState_finite
  have hCallFinite : Finite (layerMachineState call) :=
    inferInstanceAs (Finite (S ⊕ Option (Σ b, LayerContinuationState WorkWindowResetState b)))
  refine ⟨core, capacity, layout, layerMachineState call, call, clock, radiusFactor, wordFactor,
    markerFactor,
    replyWork, ReplyControl, replyTM, replyClock, replySpace, replyFactor,
    hCallFinite, hReplyFinite, hOrigin,
    (by dsimp only [radiusFactor]; omega),
    hReplyClock, hpoly, ?_⟩
  intro a level seed
  unfold CompiledReusableLayerScanAt
  intro _ _ _ _ target expectedCount expectedTotal incoming hCount hTotal
    request base start w reference hRequest hIncoming
  let accepts (trace : List ℕ)
      (out : AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState call) (encA a)) :=
    call.runBranch start trace = some out ∧ out.Halted ∧
      out.tapes.workTapeSymbols (lift status) = some true ∧
      out.tapes.workTapeSymbols (lift reply) = some true
  let L := (n a).log2 + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  let marker := layerSweepResetMarker markerFactor (n a)
  let rawStart := Sequential.start sweep (layerSweepLoadEntry (input := encA a) layout incoming)
  have hEntry : start = Sequential.left finish (appendLayerTallyTape rawStart marker) := by
    exact Sequential.start_seq (sweep.extendTapes lift) finish _
  obtain ⟨hTime, hHeads, hReady, hPass⟩ :=
    hsweep a level target seed expectedCount expectedTotal incoming hCount hTotal hRequest hIncoming
  obtain ⟨hCallTime, hCallHeads, sound, complete⟩ :=
    nativeLayerSweepWithReset_correct layout sweep rawStart marker (sweepClock (n a))
      (markerFactor * L) (wordFactor * L) hTime hHeads hReady
  have hSelected (out : AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState call) (encA a)) :
      Dispatch.selected (nativeLayerScanGuard (lift status) (lift reply)) out = true ↔
        out.tapes.workTapeSymbols (lift status) = some true ∧
          out.tapes.workTapeSymbols (lift reply) = some true :=
    nativeLayerScanGuard_test (lift status) (lift reply) out
  have replaceRequest (prior : List Bool) :
      Function.update (Function.update incoming 5 prior) 5
        (encLayerSweepRequest request) = incoming := by
    rw [Function.update_idem, ← hRequest, Function.update_eq_self]
  have hReadyTrace (trace out) (hp : accepts trace out) :=
    sound trace out ⟨hEntry ▸ hp.1, hp.2.1, (hSelected out).mpr hp.2.2⟩
  have hWorkspaceExit (trace out) (ho : accepts trace out) :
      ∃ words : Fin 6 → List Bool, (∀ i, (words i).length ≤ wordFactor * L) ∧
        (⟨out.tapes.withState (none : Option Unit), out.stack⟩ :
          AuxPDA.Cfg _ Bool Bool Unit (encA a)) =
          appendLayerTallyTape (layerSweepLoadEntry layout words) marker := by
    obtain ⟨before, mid, _, hm, _, _, rfl⟩ := hReadyTrace trace out ho
    obtain ⟨⟨_, ready⟩, _⟩ := hReady before mid hm
    obtain ⟨words, hw, shape⟩ := ready.workspace
    refine ⟨words, hw, ?_⟩
    change appendLayerTallyTape (layerSweepWorkspaceWithStatus layout mid) marker = _
    rw [shape]
  have hRadius : markerFactor * L + (4 * marker.length + 6) ≤ radiusFactor * L := by
    have hM : marker.length ≤ 2 * markerFactor * L := hbound (n a)
    have h4 := Nat.mul_le_mul_left 4 hM
    dsimp only [radiusFactor]
    simp only [Nat.add_mul, Nat.mul_assoc] at h4 ⊢
    omega
  have hTime' : call.HaltsWithin (clock (n a)) start := by
    rw [hEntry]
    exact hCallTime
  have hStartHeads (trace out) (hr : call.runBranch start trace = some out) (i) :
      |out.tapes.workTapePos i| ≤ (radiusFactor * L : ℕ) :=
    (hCallHeads trace out (hEntry ▸ hr) i).trans
      (Int.ofNat_le.mpr hRadius)
  refine ⟨⟨hTime', hStartHeads⟩, ?_⟩
  · intro hIso hCount' hTotal' weight
    obtain ⟨⟨before, ⟨mid, hm⟩, unique⟩, reads⟩ := hPass hIso hCount' hTotal'
    obtain ⟨after, ⟨_, hr, hh, hf⟩, uniqueAfter⟩ := complete before mid hm
    let done : AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState call) (encA a) :=
      nativeLayerSweepResetResult layout marker mid
    have hRun : call.runBranch start (before ++ (0 :: after)) = some done := by
      rw [hEntry]
      exact hr
    have hDone : accepts (before ++ (0 :: after)) done := ⟨hRun, hh, (hSelected done).mp hf⟩
    have hUnique : ∃! trace, ∃ out, accepts trace out := by
      refine ⟨before ++ (0 :: after), ⟨done, hDone⟩, ?_⟩
      rintro trace ⟨out, ho⟩
      obtain ⟨prefixTrace, raw, suffix, hp, rfl, hs, rfl⟩ := hReadyTrace trace out ho
      have hPrefix := unique prefixTrace ⟨raw, hp⟩
      subst prefixTrace
      have hMid : raw = mid := Option.some.inj (hp.1.symm.trans hm.1)
      subst raw
      exact congrArg (fun tail => before ++ (0 :: tail))
        (uniqueAfter suffix ⟨hs, hEntry ▸ ho.1, ho.2.1, (hSelected _).mpr ho.2.2⟩)
    have hWord (trace out) (ho : accepts trace out) :
        out.tapes.workTapes (lift reply) = tapeOfList (encLayerWeightReply (some weight)) := by
      obtain ⟨prefixTrace, raw, _, hraw, _, _, rfl⟩ := hReadyTrace trace out ho
      rw [nativeLayerSweepResetResult_reply_word]
      exact (reads prefixTrace raw hraw).word
    let _ : Finite ReplyControl := hReplyFinite
    intro big pad bank copy pub r extras heads prior resume childWidth command hPacket hChild
      hPlace hPublication
    let p := (resume, some weight)
    have hResume : (encLayerReplyContext resume).length ≤ controllerFactor * L :=
      (layerChildControllerWidths command (controllerFactor * L) hPacket).2.1
    have hInput : (encLayerReplyInput p).length ≤ replyInputFactor * L := by
      have hReply := (reads before mid hm).width_le
      change (encLayerWeightReply (some weight)).length ≤ wordFactor * L at hReply
      simp only [encLayerReplyInput, length_encProd, p]
      dsimp only [replyInputFactor]
      simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      omega
    have hMaxInput : (encLayerReplyInput p).length ≤ replyFactor * L :=
      hInput.trans (Nat.mul_le_mul_right L (le_max_left _ _))
    have hMaxOutput : (encSilentOption encNextLayerState (applyLayerReply p)).length
      ≤ replyFactor * L :=
      (hReplyOutput p).trans (by
        have hBound : (encLayerReplyInput p).length + 1 ≤ (replyInputFactor + 1) * L := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        apply (Nat.mul_le_mul_left outputFactor hBound).trans
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right L (le_max_right _ _))
    have hNormalized (trace out) (ho : accepts trace out) :
        LayerSweepReplyExit (lift reply) out weight := by
      obtain ⟨words, _, hShape⟩ := hWorkspaceExit trace out ho
      exact LayerSweepReplyExit.of_normalized layout out words marker weight hShape
        (hWord trace out ho)
    have hSource : pub 1 = pad (layerSweepReplySlot (capacity := capacity) layout) :=
      hPublication.source.trans hPlace.reply
    refine ⟨?_, ?_⟩
    · refine nativeLayerChildWithPublication_correct layout pad bank copy pub call replyTM r
        (pad (lift status)) command (Function.update incoming 5 prior) marker extras heads
        (clock (n a)) childWidth (radiusFactor * L) (replyClock (n a))
        (replySpace * L) (replyFactor * L) (wordFactor * L) hChild ?_ hPublication hSource ?_
      · refine nativeLayerChildWithReply_of_sweep_exit layout pad bank copy call replyTM r
          (lift status) (lift reply) command (Function.update incoming 5 prior) marker
          extras heads (clock (n a)) childWidth (radiusFactor * L) (replyClock (n a))
          (replySpace * L) (replyFactor * L) weight hChild hPlace (readReply p a hInput)
          hMaxInput hMaxOutput ?_
        dsimp only [command]
        intro trace out hr hh hs
        rw [replaceRequest prior] at hr
        exact hNormalized trace out ⟨hr, hh, (nativeLayerScanGuard_test (lift status) (lift reply)
          out).mp hs⟩
      · dsimp only
        intro trace out hr hh hg
        obtain ⟨_, hTrace⟩ := hChild.traces
        obtain ⟨tail, reached, _, hRun, hHalt, rfl⟩ := (hTrace trace out hh).mp hr
        change Loop.test (nativeLayerScanGuard (pad (lift status)) (r.registers 3))
          (reached.embedTapes pad (layerChildCallCells bank command extras) heads) = true at hg
        rw [hPlace.reply, nativeLayerScanGuard_embedTapes] at hg
        dsimp only [command] at hRun
        rw [replaceRequest prior] at hRun
        exact LayerSweepWorkspaceOn.of_embedding layout pad marker (wordFactor * L) reached _
          (layerChildCallCells bank command extras) heads rfl rfl
          (hWorkspaceExit tail reached ⟨hRun, hHalt, (hSelected reached).mp hg⟩)
    · have hFits : (encLayerWeightReply (some weight)).length ≤ replyFactor * L := by
        apply (reads before mid hm).width_le.trans
        apply Nat.mul_le_mul_right L
        exact (show wordFactor ≤ replyInputFactor by dsimp [replyInputFactor]; omega).trans
          (le_max_left _ _)
      apply NativeLayerChildCallSpec.exactReply layout pad bank copy call command
        (Function.update incoming 5 prior) marker extras heads (clock (n a)) childWidth
        (radiusFactor * L) (lift status) (lift reply) (replyFactor * L) weight hChild
      dsimp only [command]
      rw [replaceRequest prior]
      exact NativeLayerExactReply.of_flags call start (lift status) (lift reply)
        (replyFactor * L) weight hFits hUnique hWord


private def trueLeafKind {G : Type} : GateKind G → Bool
  | .leaf value => value
  | _ => false

private def trueLeafAt (D : LayeredSemiUnboundedCircuit (Fin N)) (i : ℕ) : Bool :=
  if h : i < N then trueLeafKind (D.kind ⟨i, h⟩) else false

private theorem trueLeafAt_eq_true {D : LayeredSemiUnboundedCircuit (Fin N)}
    {i : ℕ} (hi : i < N) :
    trueLeafAt D i = true ↔ D.kind ⟨i, hi⟩ = .leaf true := by
  rw [trueLeafAt, dite_eq_left hi]
  cases D.kind ⟨i, hi⟩ <;> simp [trueLeafKind]

open Classical in
/-- The initial tally is the number of true leaves and has zero total under every seed.
The initial layer is min-isolated because a true leaf has only its leaf proof tree. -/
private theorem baseLayerTally_spec (D : LayeredSemiUnboundedCircuit (Fin N))
    (hnorm : D.InNormalForm) (seed : Fin (Cslib.Code.JustesenFamily.codeLength N 0) → Bool) :
    let w := D.generatedGateWeight seed
    let reference := LayerTranscript.minimum D 0 w
    ((List.range N).countP (trueLeafAt D) = reference.selected.card) ∧
      (∑ g ∈ reference.selected, reference.weightAt w g) = 0 ∧
      ∀ g : LayerGate D 0, D.Eval g.val →
        ∃! p : ProofTree D g.val, IsMinOn (ProofTree.weight w) Set.univ p := by
  intro w reference
  have htrue (g : LayerGate D 0) (he : D.Eval g.val) : D.kind g.val = .leaf true := by
    obtain ⟨b, hb⟩ := hnorm.leaf_of_layer_zero g.property
    exact ((D.eval_leaf hb).mp he) ▸ hb
  have hselected (g : LayerGate D 0) : g ∈ reference.selected ↔ D.Eval g.val := by
    change g ∈ (LayerTranscript.minimum D 0 w).selected ↔ _
    rw [LayerTranscript.selected_minimum]
    simp
  have hexact (g : LayerGate D 0) (he : D.Eval g.val) :
      ∃! p : ProofTree D g.val, IsMinOn (ProofTree.weight w) Set.univ p := by
    let p : ProofTree D g.val := .leaf (htrue g he)
    let _ := ProofTree.subsingleton_of_leaf (htrue g he)
    exact ⟨p, isMinOn_univ_iff.mpr (fun q => (congrArg (ProofTree.weight w)
      (Subsingleton.elim p q)).le), fun q _ => Subsingleton.elim q p⟩
  refine ⟨?_, ?_, hexact⟩
  · let trueLeaves := (List.range N).filter (trueLeafAt D)
    have hn : trueLeaves.Nodup := List.nodup_range.filter _
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hn]
    have hindex {i} (hi : i ∈ trueLeaves.toFinset) : i < N :=
      List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
    have hkind {i} (hi : i ∈ trueLeaves.toFinset) : D.kind ⟨i, hindex hi⟩ = .leaf true :=
      (trueLeafAt_eq_true (hindex hi)).mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
    let toLayer (i : ℕ) (hi : i ∈ trueLeaves.toFinset) : LayerGate D 0 :=
      ⟨⟨i, hindex hi⟩, hnorm.layer_zero_of_leaf (hkind hi)⟩
    refine Finset.card_bij toLayer ?_ ?_ ?_
    · intro i hi
      exact (hselected _).mpr ((D.eval_leaf (hkind hi)).mpr rfl)
    · intro i _ j _ he
      exact congrArg (fun g : LayerGate D 0 => g.val.val) he
    · intro g hg
      refine ⟨g.val.val, ?_, Subtype.ext (Fin.ext rfl)⟩
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr g.val.isLt,
          (trueLeafAt_eq_true g.val.isLt).mpr (htrue g ((hselected g).mp hg))⟩)
  · apply Finset.sum_eq_zero
    intro g hg
    obtain ⟨p, _, hw⟩ := LayerTranscript.weightAt_minimum (w := w) g ((hselected g).mp hg)
    let _ := ProofTree.subsingleton_of_leaf (htrue g ((hselected g).mp hg))
    rw [hw, Subsingleton.elim p (.leaf (htrue g ((hselected g).mp hg)))]
    simp [ProofTree.weight, w, generatedGateWeight, seededGateWeight,
      htrue g ((hselected g).mp hg)]

section LayerControllerIteration

open MultiTapeTM

private abbrev LayerCommandHandlerState (Child : Type) : LayerCommandRoute → Type
  | .reject => Unit
  | .advance | .done => WorkWordProjectionState Bool (Fin 3 ⊕ Bool)
  | .child => Child

private noncomputable def layerCommandHandlers {m : ℕ} {Child : Type}
    (value : Fin 3 ↪ Fin m) (child : CountingAuxPDA m Bool Bool Child) :
    (tag : LayerCommandRoute) → CountingAuxPDA m Bool Bool (LayerCommandHandlerState Child tag)
  | .reject => ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (nop m Bool))
  | .advance =>
    ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (projectLiveLayerCommandValue true value))
  | .child => child
  | .done =>
    ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (projectLiveLayerCommandValue false value))

private theorem layerCommandHandlerState_finite {Child : Type} [Finite Child]
    (tag : LayerCommandRoute) : Finite (LayerCommandHandlerState Child tag) := by
  cases tag <;> infer_instance

/-- The controller's query workspace and route buffers are blank at entry. -/
private structure LayerControllerEntryReady {k m : ℕ} {S : Type}
    (bank : LayerReplyTapes k m) (route : Fin 4 ↪ Fin m)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (r : LayerControllerRegisters) : Prop where
  packed : PackedReplayRegistersReady bank.registers cfg (encLayerSweepRequest r.request)
    (encSilentOption encNextLayerState r.state)
  queryBlank : ∀ i : Fin (k + 1), cfg.tapes.workTapes (bank.query i.castSucc) = fun _ => none
  queryOrigin : ∀ i : Fin (k + 1), cfg.tapes.workTapePos (bank.query i.castSucc) = 0
  routeBlank : ∀ i : Fin 4, i ≠ 2 → cfg.tapes.workTapes (route i) = fun _ => none
  routeOrigin : ∀ i : Fin 4, cfg.tapes.workTapePos (route i) = 0

private theorem LayerControllerEntryReady.withState {k m : ℕ} {S T : Type}
    {bank : LayerReplyTapes k m} {route : Fin 4 ↪ Fin m}
    {cfg : AuxPDA.Cfg m Bool Bool S input} {r : LayerControllerRegisters}
    (h : LayerControllerEntryReady bank route cfg r) (state : Option T) :
    LayerControllerEntryReady bank route ⟨cfg.tapes.withState state, cfg.stack⟩ r :=
  ⟨⟨h.packed.inputOrigin, h.packed.outputBlank, h.packed.words, h.packed.origins⟩,
    h.queryBlank, h.queryOrigin, h.routeBlank, h.routeOrigin⟩

private def LayerControllerBlankTape {k m : ℕ} (bank : LayerReplyTapes k m)
    (route : Fin 4 ↪ Fin m) (tape : Fin m) : Prop :=
  tape = bank.registers 2 ∨ (∃ i : Fin (k + 1), tape = bank.query i.castSucc) ∨
    ∃ i : Fin 4, i ≠ 2 ∧ tape = route i

private theorem LayerControllerBlankTape.ne_state {k m : ℕ}
    {bank : LayerReplyTapes k m} {route : Fin 4 ↪ Fin m} {i : Fin m}
    (hi : LayerControllerBlankTape bank route i) (hState : route 2 = bank.registers 3) :
    i ≠ bank.registers 3 := by
  rcases hi with rfl | ⟨j, rfl⟩ | ⟨j, hj, rfl⟩
  · exact bank.registers.injective.ne (by decide)
  · intro he
    exact bank.separate j ⟨3, he.symm⟩
  · rw [← hState]
    exact route.injective.ne hj

/-- Reuse the packed query and routing interface after replacing the live controller state.
The input head and output are reset, and the other interface tapes keep their contents and heads. -/
private theorem LayerControllerEntryReady.resume {k m : ℕ} {S T : Type}
    {bank : LayerReplyTapes k m} {route : Fin 4 ↪ Fin m}
    {cfg : AuxPDA.Cfg m Bool Bool S input} {r : LayerControllerRegisters}
    (ready : LayerControllerEntryReady bank route cfg r)
    (final : AuxPDA.Cfg m Bool Bool T input) (next : Option (NextLayerState ℕ))
    (hRoute : route 2 = bank.registers 3)
    (hInput : final.tapes.inputPos = 0) (hOutput : final.tapes.output = [])
    (hState : final.tapes.workTapes (bank.registers 3) =
      tapeOfList (encSilentOption encNextLayerState next) ∧
        final.tapes.workTapePos (bank.registers 3) = 0)
    (hKeep : ∀ i, i = bank.registers 0 ∨ i = bank.registers 1 ∨
      LayerControllerBlankTape bank route i →
      final.tapes.workTapes i = cfg.tapes.workTapes i ∧
        final.tapes.workTapePos i = cfg.tapes.workTapePos i) :
    LayerControllerEntryReady bank route final ⟨r.request, next⟩ := by
  have hFirst := hKeep (bank.registers 0) (.inl rfl)
  have hContext := hKeep (bank.registers 1) (.inr (.inl rfl))
  have hBlank (i) (hi : LayerControllerBlankTape bank route i) := hKeep i (.inr (.inr hi))
  have hScratch := hBlank (bank.registers 2) (.inl rfl)
  have hQuery (i : Fin (k + 1)) := hBlank (bank.query i.castSucc) (.inr (.inl ⟨i, rfl⟩))
  have hBuffer (i : Fin 4) (hi : i ≠ 2) := hBlank (route i) (.inr (.inr ⟨i, hi, rfl⟩))
  refine ⟨⟨hInput, hOutput, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hFirst.1.trans (ready.packed.words 0)
    · exact hContext.1.trans (ready.packed.words 1)
    · exact hScratch.1.trans (ready.packed.words 2)
    · exact hState.1
  · intro i
    fin_cases i
    · exact hFirst.2.trans (ready.packed.origins 0)
    · exact hContext.2.trans (ready.packed.origins 1)
    · exact hScratch.2.trans (ready.packed.origins 2)
    · exact hState.2
  · exact fun i => (hQuery i).1.trans (ready.queryBlank i)
  · exact fun i => (hQuery i).2.trans (ready.queryOrigin i)
  · exact fun i hi => (hBuffer i hi).1.trans (ready.routeBlank i hi)
  · intro i
    by_cases hi : i = 2
    · rw [hi, hRoute]
      exact hState.2
    · exact (hBuffer i hi).2.trans (ready.routeOrigin i)

/-- The guard reads the outer option tag at the state word's origin. -/
private theorem layerControllerGuard_of_word {m : ℕ} {S : Type} (tape : Fin m)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (state : Option (NextLayerState ℕ))
    (hWord : cfg.tapes.workTapes tape = tapeOfList (encSilentOption encNextLayerState state))
    (hPos : cfg.tapes.workTapePos tape = 0) :
    Loop.test (layerSucceededChoice tape) cfg = state.isSome := by
  change (cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape) == some true) = _
  rw [hWord, hPos, tapeOfList_zero]
  cases state <;> rfl

private theorem layerControllerResetCost_le {m : ℕ} (layout : LayerControllerResetTapes m)
    (old next : List Bool) (words : Fin m → List Bool) (offsets : Fin m → ℕ)
    (width : ℕ) (ho : old.length ≤ width) (hn : next.length ≤ width)
    (hw : ∀ i ∈ layout.clear, (words i).length ≤ width)
    (hf : ∀ i ∈ layout.clear, offsets i ≤ (words i).length) :
    layerControllerResetCost layout old next words offsets ≤
      (6 * width + 17) + layout.clear.length * (4 * width + 5) := by
  let cost (i : Fin m) := offsets i + 2 + 3 * ((words i).length + 1)
  have hs : (layout.clear.map cost).sum ≤ layout.clear.length * (4 * width + 5) := by
    simpa only [List.length_map, nsmul_eq_mul, Nat.cast_id] using
      List.sum_le_length_nsmul (layout.clear.map cost) (4 * width + 5) (fun n hn => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
        have hw' := hw i hi
        have hf' := hf i hi
        dsimp only [cost]
        omega)
  change (2 + 3 * (old.length + 1) + 1) + (3 * next.length + 10) +
    ((layout.clear.map cost).sum + 1) ≤ _
  omega

/-- Each command handler installs its successor or clears the state word for termination.
The choice of cleanup tapes is fixed by the command route. -/
private noncomputable def layerCommandWithReset {m : ℕ} {Child : Type}
    (value : Fin 3 ↪ Fin m) (child : CountingAuxPDA m Bool Bool Child)
    (layout : LayerCommandRoute → LayerControllerResetTapes m) (tag : LayerCommandRoute) :=
  (layerCommandHandlers value child tag).seq
    (ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (resetLayerController (layout tag))))

private theorem layerCommandWithReset_finite {m : ℕ} {Child : Type} [Finite Child]
    (value : Fin 3 ↪ Fin m) (child : CountingAuxPDA m Bool Bool Child)
    (layout : LayerCommandRoute → LayerControllerResetTapes m) (tag : LayerCommandRoute) :
    Finite (layerMachineState (layerCommandWithReset value child layout tag)) := by
  let _ := layerCommandHandlerState_finite (Child := Child) tag
  dsimp only [layerCommandWithReset, resetLayerController, replaceWorkWord, layerMachineState]
  infer_instance

/-- Appending the reset extends each complete handler trace uniquely. Its final tapes are given
by the reset on the actual handler exit and its workspace is bounded throughout the continuation. -/
private theorem layerCommandWithReset_fromCfg {m : ℕ} {Child S : Type}
    (value : Fin 3 ↪ Fin m) (child : CountingAuxPDA m Bool Bool Child)
    (layouts : LayerCommandRoute → LayerControllerResetTapes m) (tag : LayerCommandRoute)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (fuel bound radius : ℕ)
    (next : AuxPDA.Cfg m Bool Bool (LayerCommandHandlerState Child tag) input →
      Option (NextLayerState ℕ)) :
    let handler := layerCommandHandlers value child tag
    let layout := layouts tag
    let base := Sequential.start handler cfg
    let machine := layerCommandWithReset value child layouts tag
    let start := Sequential.start machine cfg
    handler.HaltsWithin fuel base →
    (∀ trace out, handler.runBranch base trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    (∀ trace out, handler.runBranch base trace = some out → out.Halted →
      let word := encSilentOption encNextLayerState (next out)
      ∃ old words offsets,
        LayerControllerResetReady layout (out.tapes.withState none) old word words offsets ∧
        layerControllerResetCost layout old word words offsets ≤ bound) →
    machine.HaltsWithin (fuel + bound) start ∧
    (∀ trace out, machine.runBranch start trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius + bound : ℕ)) ∧
    ∃ correspondence : ↥(handler.branches fuel base) ≃ ↥(machine.branches (fuel + bound) start),
      ∀ trace, ∃ mid last,
        handler.runBranch base trace.val = some mid ∧ mid.Halted ∧
        machine.runBranch start (correspondence trace).val = some last ∧ last.Halted ∧
        last.tapes.withState (none : Option Unit) =
          resetLayerControllerData layout (mid.tapes.withState none)
            (encSilentOption encNextLayerState (next mid)) ∧
        last.stack = mid.stack := by
  intro handler layout base machine start hTime hRadius hReady
  let cleanup := ofMultiTapeCTM (StackSym := Bool)
    (MultiTapeCTM.ofDeterministic (resetLayerController layout))
  have hStart : start = Sequential.left cleanup base := by
    exact Sequential.start_seq handler cleanup _
  have hDet := ofDeterministic_actions_length_le_one (input := input) (Stack := Bool)
    (resetLayerController layout)
  have hBound (trace out) (hr : handler.runBranch base trace = some out) (hh : out.Halted) :
      cleanup.HaltsWithin bound (Sequential.start cleanup out) := by
    obtain ⟨old, words, offsets, hRaw, hCost⟩ := hReady trace out hr hh
    exact (resetLayerController_fromCfg layout out old _ words offsets hRaw).1.mono hCost
  rw [hStart]
  refine ⟨Sequential.haltsWithin_left handler cleanup hTime hBound, ?_, ?_⟩
  · intro trace out hr
    apply Sequential.runBranch_workTapePos handler cleanup base
      (fun pos => ∀ i, |pos i| ≤ (radius + bound : ℕ)) ?_ ?_ hr
    · intro tr c hc i
      exact (hRadius tr c hc i).trans (Int.ofNat_le.mpr (Nat.le_add_right _ _))
    · intro before mid hm hh after out ho i
      obtain ⟨old, words, offsets, hRaw, hCost⟩ := hReady before mid hm hh
      have hHeads := (resetLayerController_fromCfg layout mid old _ words offsets hRaw).2.2
      exact (hHeads radius (hRadius before mid hm) after out ho i).trans
        (Int.ofNat_le.mpr (Nat.add_le_add_left hCost radius))
  · obtain ⟨equiv, hEquiv⟩ :=
      Sequential.branches_equiv_of_deterministic_second handler cleanup base hTime hDet hBound
    refine ⟨equiv, ?_⟩
    intro trace
    obtain ⟨mid, after, final, hm, hh, ha, hf, he⟩ := hEquiv trace
    obtain ⟨old, words, offsets, hRaw, _⟩ := hReady trace.val mid hm hh
    obtain ⟨_, ⟨_, _, hu⟩, _⟩ :=
      resetLayerController_fromCfg layout mid old _ words offsets hRaw
    obtain ⟨_, hFinal⟩ := hu after final ha hf
    refine ⟨mid, Sequential.right final, hm, hh, ?_, Option.map_eq_none_iff.mpr hf, ?_, ?_⟩
    · change (handler.seq cleanup).runBranch (Sequential.left cleanup base)
        (equiv trace).val = _
      rw [he]
      exact Sequential.runBranch_append handler cleanup hm hh ha
    · rw [hFinal]
      rfl
    · exact congrArg AuxPDA.Cfg.stack hFinal

/-- The route tapes followed by the projected value and the cleanup scratch tape. -/
private def layerValueRoute {m : ℕ} (e : Fin 6 ↪ Fin m) : Fin 4 ↪ Fin m :=
  (Fin.castLEEmb (by decide : 4 ≤ 6)).trans e

private def layerValueProjection {m : ℕ} (e : Fin 6 ↪ Fin m) : Fin 3 ↪ Fin m :=
  (⟨![4, 2, 3], by decide⟩ : Fin 3 ↪ Fin 6).trans e

private def layerValueResetTapes {m : ℕ} (e : Fin 6 ↪ Fin m) :
    Bool → LayerControllerResetTapes m
  | true => {
      copy := (⟨![2, 4, 3], by decide⟩ : Fin 3 ↪ Fin 6).trans e
      clear := [e 0, e 1, e 4]
      clearDistinct := by simp [e.injective.eq_iff]
      keepState := by
        change e 2 ∉ [e 0, e 1, e 4]
        simp only [List.mem_cons, List.not_mem_nil, or_false, e.injective.eq_iff]
        decide }
  | false => {
      copy := (⟨![2, 3, 5], by decide⟩ : Fin 3 ↪ Fin 6).trans e
      clear := [e 0, e 1]
      clearDistinct := by simp [e.injective.eq_iff]
      keepState := by
        change e 2 ∉ [e 0, e 1]
        simp only [List.mem_cons, List.not_mem_nil, or_false, e.injective.eq_iff]
        decide }

private theorem layerValueReset_mem_range {m : ℕ} (e : Fin 6 ↪ Fin m)
    (advance : Bool) {i : Fin m} (hi : i ∈ (layerValueResetTapes e advance).clear) :
    i ∈ Set.range e := by
  cases advance with
  | false =>
    change i ∈ [0, 1].map e at hi
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hi
    exact ⟨j, hj⟩
  | true =>
    change i ∈ [0, 1, 4].map e at hi
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hi
    exact ⟨j, hj⟩

private def layerValueResets {m : ℕ} (e : Fin 6 ↪ Fin m)
    (child : LayerControllerResetTapes m) : LayerCommandRoute → LayerControllerResetTapes m
  | .advance => layerValueResetTapes e true
  | .child => child
  | .done | .reject => layerValueResetTapes e false

/-- The four routed tapes and the two blank value buffers at handler entry. -/
private def layerValueEntryWords (v : LayerCommandValue) : Fin 6 → List Bool :=
  let command := some (layerCommandOfValue v)
  let tag := layerCommandRoute command
  ![[tag.flag true], [tag.flag false],
    encSilentOption encLayerControllerCommand command, [], [], []]

private theorem layerValueCommand_projectionReady {m : ℕ}
    (e : Fin 6 ↪ Fin m) (v : LayerCommandValue) (cfg : Cfg m Bool Unit input)
    (hWords : ∀ i, cfg.workTapes (e i) = tapeOfList (layerValueEntryWords v i))
    (hHeads : ∀ i, cfg.workTapePos (e i) = 0) :
    let pe := layerValueProjection e
    (∀ i, cfg.workTapes (pe i) =
      tapeOfList (![[], encSilentOption encLayerControllerCommand
        (some (layerCommandOfValue v)), []] i))
      ∧ ∀ i, cfg.workTapePos (pe i) = 0 := by
  refine ⟨?_, fun i => hHeads _⟩
  intro i
  fin_cases i
  · exact hWords 4
  · exact hWords 2
  · exact hWords 3

private noncomputable abbrev layerValueClearWords {m : ℕ} (e : Fin 6 ↪ Fin m)
    (v : LayerCommandValue) : Fin m → List Bool :=
  Function.extend e (Function.update (layerValueEntryWords v) 4
    (layerCommandValueWord v)) (fun _ => [])

private theorem layerValueCommand_resetReady {m : ℕ}
    (e : Fin 6 ↪ Fin m) (v : LayerCommandValue) (cfg : Cfg m Bool Unit input)
    (hWords : ∀ i, cfg.workTapes (e i) = tapeOfList (layerValueEntryWords v i))
    (hHeads : ∀ i, cfg.workTapePos (e i) = 0) :
    let pe := layerValueProjection e
    let data := layerCommandValueData pe cfg v
    let layout := layerValueResetTapes e v.isLeft
    let old := encSilentOption encLayerControllerCommand (some (layerCommandOfValue v))
    let next := encSilentOption encNextLayerState ((layerCommandOfValue v).nextState none)
    let words := layerValueClearWords e v
    LayerControllerResetReady layout data old next words (fun _ => 0) := by
  intro pe data layout old next words
  have hword (i : Fin 6) : data.workTapes (e i) = tapeOfList (words (e i)) := by
    rw [show words (e i) = Function.update (layerValueEntryWords v) 4
        (layerCommandValueWord v) i from e.injective.extend_apply _ _ i]
    change Function.update cfg.workTapes (e 4) (tapeOfList (layerCommandValueWord v)) (e i) = _
    by_cases hi : i = 4
    · subst i
      simp only [Function.update_self]
    · rw [Function.update_of_ne (e.injective.ne hi), Function.update_of_ne hi, hWords]
  have hKnown (i : Fin 6) (hi : i ≠ 4) :
      data.workTapes (e i) = tapeOfList (layerValueEntryWords v i) := by
    change Function.update cfg.workTapes (e 4) (tapeOfList (layerCommandValueWord v)) (e i) = _
    rw [Function.update_of_ne (e.injective.ne hi), hWords]
  have hProjected : data.workTapes (e 4) = tapeOfList (layerCommandValueWord v) :=
    Function.update_self _ _ _
  refine ⟨?_, ?_, ?_, ?_, fun _ _ => Nat.zero_le _⟩
  · intro i
    cases v with
    | inl state =>
      fin_cases i
      · exact hKnown 2 (by decide)
      · exact hProjected
      · exact hKnown 3 (by decide)
    | inr tally =>
      fin_cases i
      · exact hKnown 2 (by decide)
      · exact hKnown 3 (by decide)
      · exact hKnown 5 (by decide)
  · intro i
    cases v <;> apply hHeads
  · intro i hi
    obtain ⟨j, rfl⟩ := layerValueReset_mem_range e v.isLeft hi
    exact hword j
  · intro i hi
    obtain ⟨j, rfl⟩ := layerValueReset_mem_range e v.isLeft hi
    exact hHeads j


/-- Read the native entry words directly from the dispatcher's configuration. -/
private theorem layerValueCommandEntry {m : ℕ} {S : Type}
    (e : Fin 6 ↪ Fin m) (v : LayerCommandValue) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (hValue : cfg.tapes.workTapes (e 4) = tapeOfList [] ∧ cfg.tapes.workTapePos (e 4) = 0)
    (hScratch : cfg.tapes.workTapes (e 5) = tapeOfList [] ∧ cfg.tapes.workTapePos (e 5) = 0) :
    let entry := layerCommandHandlerEntry (layerValueRoute e) (some (layerCommandOfValue v)) cfg
    (∀ i, entry.tapes.workTapes (e i) = tapeOfList (layerValueEntryWords v i)) ∧
      ∀ i, entry.tapes.workTapePos (e i) = 0 := by
  intro entry
  let route := layerValueRoute e
  obtain ⟨hInside, hOutside⟩ := layerCommandHandlerEntry_tapes route
    (some (layerCommandOfValue v)) cfg
  have hSep (i : Fin 6) (hi : 4 ≤ i.val) : e i ∉ Set.range route := by
    rintro ⟨j, hj⟩
    have he := congrArg Fin.val (e.injective hj)
    exact (Nat.not_le_of_gt j.isLt) (he ▸ hi)
  have hTapes (i : Fin 6) : entry.tapes.workTapes (e i) =
      tapeOfList (layerValueEntryWords v i) ∧ entry.tapes.workTapePos (e i) = 0 := by
    fin_cases i
    · exact hInside 0
    · exact hInside 1
    · exact hInside 2
    · exact hInside 3
    · obtain ⟨hw, hp⟩ := hOutside (e 4) (hSep 4 (by decide))
      exact ⟨hw.trans hValue.1, hp.trans hValue.2⟩
    · obtain ⟨hw, hp⟩ := hOutside (e 5) (hSep 5 (by decide))
      exact ⟨hw.trans hScratch.1, hp.trans hScratch.2⟩
  exact ⟨fun i => (hTapes i).1, fun i => (hTapes i).2⟩

private def layerValueExitData {m : ℕ} (e : Fin 6 ↪ Fin m) (v : LayerCommandValue)
    (cfg : Cfg m Bool Unit input) : Cfg m Bool Unit input :=
  resetLayerControllerData (layerValueResetTapes e v.isLeft)
    (layerCommandValueData (layerValueProjection e) cfg v)
    (encSilentOption encNextLayerState ((layerCommandOfValue v).nextState none))

private noncomputable def layerValueExitClock {m : ℕ} (e : Fin 6 ↪ Fin m)
    (v : LayerCommandValue) : ℕ :=
  layerCommandProjectionClock v + layerControllerResetCost (layerValueResetTapes e v.isLeft)
    (encSilentOption encLayerControllerCommand (some (layerCommandOfValue v)))
    (encSilentOption encNextLayerState ((layerCommandOfValue v).nextState none))
    (layerValueClearWords e v) (fun _ => 0)

private theorem layerCommandValueWord_length_le (v : LayerCommandValue) :
    (layerCommandValueWord v).length ≤
      (encSilentOption encLayerControllerCommand (some (layerCommandOfValue v))).length := by
  cases v with
  | inl state =>
    change (true :: encNextLayerState state).length ≤
      (true :: false :: encNextLayerState state).length
    simp
  | inr tally =>
    change (true :: encSilentOption encNativeLayerTally tally).length ≤
      (true :: true :: true :: encSilentOption encNativeLayerTally tally).length
    simp

/-- The value routes project a suffix of the command and clear at most three tapes. -/
private theorem layerValueExitClock_le {m : ℕ} (e : Fin 6 ↪ Fin m)
    (v : LayerCommandValue) (width : ℕ)
    (hPacket : (encSilentOption encLayerControllerCommand (some (layerCommandOfValue v))).length
      ≤ width) :
    layerValueExitClock e v ≤ 23 * width + 46 := by
  let layout := layerValueResetTapes e v.isLeft
  let old := encSilentOption encLayerControllerCommand (some (layerCommandOfValue v))
  let next := encSilentOption encNextLayerState ((layerCommandOfValue v).nextState none)
  let words := layerValueClearWords e v
  have hValue := (layerCommandValueWord_length_le v).trans hPacket
  have hPos : 1 ≤ width := by
    have hn := hPacket
    rw [encSilentOption_some, List.length_cons] at hn
    omega
  have hNext : next.length ≤ width := by
    cases v with
    | inl state => exact hValue
    | inr tally => exact Nat.zero_le _
  have hWords (i) (hi : i ∈ layout.clear) : (words i).length ≤ width := by
    obtain ⟨j, rfl⟩ := layerValueReset_mem_range e v.isLeft hi
    rw [show words (e j) = Function.update (layerValueEntryWords v) 4
      (layerCommandValueWord v) j from e.injective.extend_apply _ _ j]
    fin_cases j
    · exact hPos
    · exact hPos
    · exact hPacket
    · exact Nat.zero_le _
    · exact hValue
    · exact Nat.zero_le _
  have hClear : layout.clear.length ≤ 3 := by
    cases v with
    | inl _ => exact le_rfl
    | inr _ => exact (by decide : 2 ≤ 3)
  have hReset := (layerControllerResetCost_le layout old next words (fun _ => 0) width
    hPacket hNext hWords (fun _ _ => Nat.zero_le _)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right (4 * width + 5) hClear) _)
  change 4 * old.length + (layerCommandValueWord v).length + 14 +
    layerControllerResetCost layout old next words (fun _ => 0) ≤ _
  change old.length ≤ width at hPacket
  omega

/-- The native projection and cleanup have one complete trace, preserving the caller's
stack and writing exactly the projected successor or the completed tally. -/
private theorem layerValueCommand_fromCfg {m : ℕ} {S : Type}
    (e : Fin 6 ↪ Fin m) (v : LayerCommandValue) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (hWords : ∀ i, cfg.tapes.workTapes (e i) = tapeOfList (layerValueEntryWords v i))
    (hHeads : ∀ i, cfg.tapes.workTapePos (e i) = 0) :
    let p := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic
      (projectLiveLayerCommandValue v.isLeft (layerValueProjection e)))
    let resume := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic
      (resetLayerController (layerValueResetTapes e v.isLeft)))
    let machine := p.seq resume
    let start := Sequential.start machine cfg
    let cost := layerValueExitClock e v
    let final := (⟨(layerValueExitData e v (cfg.tapes.withState none)).withState none, cfg.stack⟩ :
      AuxPDA.Cfg m Bool Bool (layerMachineState machine) input)
    machine.HaltsWithin cost start ∧
    (∀ radius : ℕ, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
      ∀ trace out, machine.runBranch start trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (radius + cost : ℕ)) ∧
    ∃ trace, machine.runBranch start trace = some final ∧
      ∀ other out, machine.runBranch start other = some out → out.Halted →
        other = trace ∧ out = final := by
  intro proj resume machine start cost final
  let c := cfg.tapes.withState (none : Option Unit)
  let tm := projectLiveLayerCommandValue v.isLeft (layerValueProjection e)
  let layout := layerValueResetTapes e v.isLeft
  let first := Sequential.start proj cfg
  let data := layerCommandValueData (layerValueProjection e) c v
  let mid : AuxPDA.Cfg m Bool Bool (layerMachineState proj) input :=
    ⟨data.withState none, cfg.stack⟩
  obtain ⟨hw, hp⟩ := layerValueCommand_projectionReady e v c hWords hHeads
  have hProjection : tm.runFrom first.tapes (layerCommandProjectionClock v) = mid.tapes :=
    (runsBetween_projectLiveLayerCommandValue (layerValueProjection e) c v hw hp).1
  obtain ⟨hProjTime, before, hProjected, _⟩ :=
    deterministicAux_runFrom tm first mid.tapes hProjection rfl
  have hDetP := ofDeterministic_actions_length_le_one (input := input) (Stack := Bool) tm
  have hDetR := ofDeterministic_actions_length_le_one (input := input) (Stack := Bool)
    (resetLayerController layout)
  have hDet (out : AuxPDA.Cfg m Bool Bool (layerMachineState machine) input) :
      (machine.actions out).length ≤ 1 := seq_actions_length_le_one proj resume hDetP hDetR out
  let old := encSilentOption encLayerControllerCommand (some (layerCommandOfValue v))
  let next := encSilentOption encNextLayerState ((layerCommandOfValue v).nextState none)
  have hReady : LayerControllerResetReady layout (mid.tapes.withState none) old next
      (layerValueClearWords e v) (fun _ => 0) :=
    layerValueCommand_resetReady e v c hWords hHeads
  obtain ⟨hResetTime, ⟨after, hReset, _⟩, _⟩ :=
    resetLayerController_fromCfg layout mid old next _ _ hReady
  have hStart : Sequential.left resume first = start := by
    exact (Sequential.start_seq proj resume _).symm
  have hRun : machine.runBranch start (before ++ after) = some final := by
    rw [← hStart]
    exact Sequential.runBranch_append proj resume hProjected rfl hReset
  have hTime : machine.HaltsWithin cost start := by
    apply (haltsWithin_of_runBranch_of_actions_length_le_one machine hDet hRun rfl).mono
    rw [List.length_append]
    exact Nat.add_le_add (hProjTime.length_le hProjected) (hResetTime.length_le hReset)
  refine ⟨hTime, ?_, before ++ after, hRun, ?_⟩
  · intro radius hRad trace out hr
    exact abs_workTapePos_le_of_length_le hr hRad (hTime.length_le hr)
  · intro other out hr hh
    have he := runBranch_unique_of_actions_length_le_one machine hDet hr hRun hh rfl
    exact ⟨he, Option.some.inj ((he ▸ hr).symm.trans hRun)⟩


private def layerValueTallyWord : LayerCommandValue → List Bool :=
  Sum.elim (fun _ => []) (fun tally => layerCommandValueWord (.inr tally))

private theorem layerValueExit_selected {m : ℕ}
    (e : Fin 6 ↪ Fin m) (v : LayerCommandValue) (cfg : Cfg m Bool Unit input)
    (hWords : ∀ i, cfg.workTapes (e i) = tapeOfList (layerValueEntryWords v i)) :
    let next := encSilentOption encNextLayerState ((layerCommandOfValue v).nextState none)
    ∀ i, (layerValueExitData e v cfg).workTapes (e i) =
      tapeOfList (![[], [], next, [], layerValueTallyWord v, []] i) := by
  intro next i
  cases v <;> fin_cases i <;>
    simp [next, layerValueExitData, resetLayerControllerData, layerCommandValueData,
      layerValueResetTapes, layerValueProjection, layerValueEntryWords, layerValueTallyWord,
      layerCommandValueWord, layerCommandOfValue, LayerControllerCommand.nextState,
      e.injective.eq_iff, hWords, tapeOfList_nil]

private theorem layerValueExit_heads {m : ℕ}
    (e : Fin 6 ↪ Fin m) (v : LayerCommandValue) (cfg : Cfg m Bool Unit input)
    (hHeads : ∀ i, cfg.workTapePos (e i) = 0) :
    (layerValueExitData e v cfg).workTapePos = cfg.workTapePos := by
  funext i
  change (if i ∈ (layerValueResetTapes e v.isLeft).clear then 0 else cfg.workTapePos i) = _
  split
  · rename_i hi
    obtain ⟨j, rfl⟩ := layerValueReset_mem_range e v.isLeft hi
    exact (hHeads j).symm
  · rfl

private theorem layerValueExit_outside {m : ℕ}
    (e : Fin 6 ↪ Fin m) (v : LayerCommandValue) (cfg : Cfg m Bool Unit input)
    {i : Fin m} (hi : i ∉ Set.range e) :
    (layerValueExitData e v cfg).workTapes i = cfg.workTapes i := by
  have ne (j) : i ≠ e j := fun he => hi ⟨j, he.symm⟩
  cases v <;>
    simp [layerValueExitData, resetLayerControllerData, layerCommandValueData,
      layerValueResetTapes, layerValueProjection, ne]


/-- The projected handler puts the controller back at its query interface and
retains the result word on the dedicated tally tape. -/
private theorem layerValueExit_reentry {k m : ℕ} {S : Type}
    (e : Fin 6 ↪ Fin m) (bank : LayerReplyTapes k m) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (r : LayerControllerRegisters) (v : LayerCommandValue)
    (hState : e 2 = bank.registers 3)
    (hReady : LayerControllerEntryReady bank (layerValueRoute e) cfg r)
    (hValue : cfg.tapes.workTapes (e 4) = tapeOfList [] ∧ cfg.tapes.workTapePos (e 4) = 0)
    (hScratch : cfg.tapes.workTapes (e 5) = tapeOfList [] ∧ cfg.tapes.workTapePos (e 5) = 0)
    (hTally : e 4 ≠ bank.registers 0 ∧ e 4 ≠ bank.registers 1 ∧
      ¬ LayerControllerBlankTape bank (layerValueRoute e) (e 4)) :
    let entry := layerCommandHandlerEntry (layerValueRoute e) (some (layerCommandOfValue v)) cfg
    let data := layerValueExitData e v entry.tapes
    let next := (layerCommandOfValue v).nextState none
    LayerControllerEntryReady bank (layerValueRoute e) ⟨data, cfg.stack⟩ ⟨r.request, next⟩ ∧
      data.workTapes (e 4) = tapeOfList (layerValueTallyWord v) ∧
      data.workTapePos = cfg.tapes.workTapePos ∧
      ∀ i, i ≠ e 2 → i ≠ e 4 → data.workTapes i = cfg.tapes.workTapes i := by
  intro entry data next
  let route := layerValueRoute e
  obtain ⟨ht, hp⟩ := layerValueCommandEntry e v cfg hValue hScratch
  have hTapes := layerValueExit_selected e v entry.tapes ht
  have hStateWord : data.workTapes (e 2) = tapeOfList (encSilentOption encNextLayerState next) :=
    hTapes 2
  have hNotRoute {i : Fin m} (hi : i ∉ Set.range e) : i ∉ Set.range route := by
    rintro ⟨j, rfl⟩
    exact hi ⟨j.castLE (by decide : 4 ≤ 6), rfl⟩
  have hKeep (i : Fin m) (hs : i ≠ e 2) (hv : i ≠ e 4) :
      data.workTapes i = cfg.tapes.workTapes i := by
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      fin_cases j
      · exact (hTapes 0).trans (tapeOfList_nil.trans (hReady.routeBlank 0 (by decide)).symm)
      · exact (hTapes 1).trans (tapeOfList_nil.trans (hReady.routeBlank 1 (by decide)).symm)
      · exact (hs rfl).elim
      · exact (hTapes 3).trans (tapeOfList_nil.trans (hReady.routeBlank 3 (by decide)).symm)
      · exact (hv rfl).elim
      · exact (hTapes 5).trans hScratch.1.symm
    · have he : entry.tapes.workTapes i = cfg.tapes.workTapes i :=
        embed_workTapes_of_notMem_range _ _ _ _ (hNotRoute hi)
      exact (layerValueExit_outside e v entry.tapes hi).trans he
  have hHead : data.workTapePos = cfg.tapes.workTapePos := by
    rw [layerValueExit_heads e v entry.tapes hp]
    exact layerCommandHandlerEntry_heads_eq route (some (layerCommandOfValue v))
      cfg hReady.routeOrigin
  have hRoute : route 2 = bank.registers 3 := hState
  refine ⟨hReady.resume ⟨data, cfg.stack⟩ next hRoute hReady.packed.inputOrigin
    hReady.packed.outputBlank ?_ ?_, hTapes 4, hHead, hKeep⟩
  · rw [← hState]
    exact ⟨hStateWord, (congrFun hHead (e 2)).trans (hReady.routeOrigin 2)⟩
  · intro i hi
    have hn : i ≠ e 2 := by
      rw [hState]
      rcases hi with rfl | rfl | hi
      · exact bank.registers.injective.ne (by decide)
      · exact bank.registers.injective.ne (by decide)
      · exact hi.ne_state hRoute
    have htally : i ≠ e 4 := by
      rcases hi with rfl | rfl | hi
      · exact hTally.1.symm
      · exact hTally.2.1.symm
      · exact fun he => hTally.2.2 (he ▸ hi)
    exact ⟨hKeep i hn htally, congrFun hHead i⟩

/-- Both value routes implement the concrete controller phase. At a ready entry the
advance or completion has one trace, restores the controller, and stores the tagged result. -/
private theorem layerValuePhase_fromCfg {k m : ℕ} {Child S : Type}
    (e : Fin 6 ↪ Fin m) (bank : LayerReplyTapes k m)
    (child : CountingAuxPDA m Bool Bool Child) (childReset : LayerControllerResetTapes m)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (r : LayerControllerRegisters) (v : LayerCommandValue)
    (hState : e 2 = bank.registers 3)
    (hReady : LayerControllerEntryReady bank (layerValueRoute e) cfg r)
    (hValue : cfg.tapes.workTapes (e 4) = tapeOfList [] ∧ cfg.tapes.workTapePos (e 4) = 0)
    (hScratch : cfg.tapes.workTapes (e 5) = tapeOfList [] ∧ cfg.tapes.workTapePos (e 5) = 0)
    (hTally : e 4 ≠ bank.registers 0 ∧ e 4 ≠ bank.registers 1 ∧
      ¬ LayerControllerBlankTape bank (layerValueRoute e) (e 4)) :
    let command := some (layerCommandOfValue v)
    let entry := layerCommandHandlerEntry (layerValueRoute e) command cfg
    let machine := layerCommandWithReset (layerValueProjection e) child (layerValueResets e
      childReset) (layerCommandRoute command)
    let start := Sequential.start machine entry
    let data := layerValueExitData e v entry.tapes
    let next := (layerCommandOfValue v).nextState none
    let cost := layerValueExitClock e v
    let final : AuxPDA.Cfg m Bool Bool (layerMachineState machine) input :=
      ⟨data.withState none, cfg.stack⟩
    LayerControllerEntryReady bank (layerValueRoute e) final ⟨r.request, next⟩ ∧
    final.tapes.workTapes (e 4) = tapeOfList (layerValueTallyWord v) ∧
    final.tapes.workTapePos = cfg.tapes.workTapePos ∧
    (∀ i, i ≠ e 2 → i ≠ e 4 → final.tapes.workTapes i = cfg.tapes.workTapes i) ∧
    machine.HaltsWithin cost start ∧
    (∀ radius : ℕ, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
      ∀ trace out, machine.runBranch start trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (radius + cost : ℕ)) ∧
    ∃ trace, machine.runBranch start trace = some final ∧
      ∀ other out, machine.runBranch start other = some out → out.Halted →
        other = trace ∧ out = final := by
  intro command entry machine start data next cost final
  obtain ⟨hWords, hOrigins⟩ := layerValueCommandEntry e v cfg hValue hScratch
  obtain ⟨hReentry, hOutput, hHeads, hOtherWords⟩ :=
    layerValueExit_reentry e bank cfg r v hState hReady hValue hScratch hTally
  refine ⟨hReentry.withState none, hOutput, hHeads, hOtherWords, ?_⟩
  have hEntryHeads : entry.tapes.workTapePos = cfg.tapes.workTapePos := by
    rw [← hHeads]
    exact (layerValueExit_heads e v entry.tapes hOrigins).symm
  have h := layerValueCommand_fromCfg e v entry hWords hOrigins
  rw [hEntryHeads] at h
  cases v <;> exact h

/-- The controller retains six common tapes and adds two packet buffers for a child call. -/
private def layerControllerChildPacketTapes {m : ℕ} (e : Fin 8 ↪ Fin m) : Fin 4 ↪ Fin m :=
  (⟨![6, 7, 2, 3], by decide⟩ : Fin 4 ↪ Fin 8).trans e

private def layerChildControllerReset {m : ℕ} (e : Fin 8 ↪ Fin m) :
    LayerControllerResetTapes m where
  copy := (⟨![2, 4, 3], by decide⟩ : Fin 3 ↪ Fin 8).trans e
  clear := [e 0, e 1, e 4, e 6, e 7]
  clearDistinct := by simp [e.injective.eq_iff]
  keepState := by
    change e 2 ∉ [e 0, e 1, e 4, e 6, e 7]
    simp only [List.mem_cons, List.not_mem_nil, or_false, e.injective.eq_iff]
    decide

private def layerChildControllerExitWords (command : LayerChildCommand)
    (next : Option (NextLayerState ℕ)) : Fin 8 → List Bool :=
  ![[true], [false], layerChildControllerPacketWord command, [],
    encSilentOption encNextLayerState next, [], encLayerReplyContext command.resume,
    encLayerSweepRequest command.request]

private noncomputable abbrev layerChildControllerResetWords {m : ℕ} (e : Fin 8 ↪ Fin m)
    (command : LayerChildCommand) (next : Option (NextLayerState ℕ)) : Fin m → List Bool :=
  Function.extend e (layerChildControllerExitWords command next) (fun _ => [])

/-- A published child exit has contiguous words at the reset's source and cleared tapes.
On success the source is the resumed state, and on rejection its blank word closes the loop. -/
private theorem layerChildController_resetReady {small m : ℕ} {S : Type}
    (e : Fin 8 ↪ Fin m) (pad : Fin small ↪ Fin m)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (command : LayerChildCommand)
    (next : Option (NextLayerState ℕ))
    (extras : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ)
    (hOutside : ∀ j, e j ∉ Set.range pad)
    (hEntry : ∀ j, extras (e j) = tapeOfList
      (![[true], [false], layerChildControllerPacketWord command, [], [], [], [], []] j))
    (hHeads : ∀ j, heads (e j) = 0)
    (hExit : ∀ i ∉ Set.range pad,
      cfg.tapes.workTapes i = Function.update
        (layerChildCallCells (layerControllerChildPacketTapes e) command extras)
        (e 4) (tapeOfList (encSilentOption encNextLayerState next)) i ∧
      cfg.tapes.workTapePos i = heads i) :
    let layout := layerChildControllerReset e
    let words := layerChildControllerResetWords e command next
    LayerControllerResetReady layout (cfg.tapes.withState none)
      (layerChildControllerPacketWord command) (encSilentOption encNextLayerState next)
      words (fun _ => 0) := by
  intro layout words
  have hw (j : Fin 8) :
      cfg.tapes.workTapes (e j) = tapeOfList (layerChildControllerExitWords command next j) := by
    rw [(hExit (e j) (hOutside j)).1]
    fin_cases j <;>
      simp [layerChildCallCells, layerControllerChildPacketTapes, layerChildControllerExitWords,
        hEntry, e.injective.eq_iff]
  have hp (j : Fin 8) : cfg.tapes.workTapePos (e j) = 0 :=
    (hExit (e j) (hOutside j)).2.trans (hHeads j)
  have hClear {i : Fin m} (hi : i ∈ layout.clear) : i ∈ Set.range e := by
    change i ∈ [0, 1, 4, 6, 7].map e at hi
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hi
    exact ⟨j, hj⟩
  refine ⟨?_, fun _ => hp _, ?_, ?_, fun _ _ => Nat.zero_le _⟩
  · intro i
    fin_cases i
    · exact hw 2
    · exact hw 4
    · exact hw 3
  · intro i hi
    obtain ⟨j, rfl⟩ := hClear hi
    rw [show words (e j) = layerChildControllerExitWords command next j from
      e.injective.extend_apply _ _ j]
    exact hw j
  · intro i hi
    obtain ⟨j, rfl⟩ := hClear hi
    exact hp j

private def layerControllerValueTapes {m : ℕ} (tapes : Fin 8 ↪ Fin m) : Fin 6 ↪ Fin m :=
  (Fin.castLEEmb (by decide : 6 ≤ 8)).trans tapes

/-- Routing a child command prepares exactly the packet and two flags. The buffers
used by the child call and its reply keep their blank words and origin. -/
private theorem layerChildController_entryTapes {m : ℕ} {S : Type}
    (e : Fin 8 ↪ Fin m) (command : LayerChildCommand) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (hExtra : ∀ j : Fin 8, 4 ≤ j.val → cfg.tapes.workTapes (e j) = tapeOfList [] ∧
      cfg.tapes.workTapePos (e j) = 0) :
    let route := layerValueRoute (layerControllerValueTapes e)
    let entry := layerCommandHandlerEntry route (some (.child command)) cfg
    let words : Fin 8 → List Bool :=
      ![[true], [false], layerChildControllerPacketWord command, [], [], [], [], []]
    ∀ j, entry.tapes.workTapes (e j) = tapeOfList (words j) ∧
      entry.tapes.workTapePos (e j) = 0 := by
  intro route entry words j
  obtain ⟨hInside, hOutside⟩ := layerCommandHandlerEntry_tapes route (some (.child command)) cfg
  have hSep (j : Fin 8) (hj : 4 ≤ j.val) : e j ∉ Set.range route := by
    rintro ⟨i, hi⟩
    have he := congrArg Fin.val (e.injective hi)
    exact (Nat.not_le_of_gt i.isLt) (he ▸ hj)
  have hKeep (j : Fin 8) (hj : 4 ≤ j.val) :
      entry.tapes.workTapes (e j) = tapeOfList [] ∧ entry.tapes.workTapePos (e j) = 0 := by
    have h := hOutside (e j) (hSep j hj)
    exact ⟨h.1.trans (hExtra j hj).1, h.2.trans (hExtra j hj).2⟩
  fin_cases j
  · exact hInside 0
  · exact hInside 1
  · exact hInside 2
  · exact hInside 3
  · exact hKeep 4 (by decide)
  · exact hKeep 5 (by decide)
  · exact hKeep 6 (by decide)
  · exact hKeep 7 (by decide)

/-- A command dispatched on external tapes preserves the nested sweep configuration.
The child phase may use the routed entry's arrays as the external tape contents. -/
private theorem layerChildController_embeddedEntry {small big : ℕ} {T : Type}
    (e : Fin 8 ↪ Fin big) (pad : Fin small ↪ Fin big)
    (base : AuxPDA.Cfg small Bool Bool Unit input) (command : LayerChildCommand)
    (extras : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ)
    (hOutside : ∀ j, e j ∉ Set.range pad)
    (phase : CountingAuxPDA big Bool Bool T) :
    let cfg := base.embedTapes pad extras heads
    let route := layerValueRoute (layerControllerValueTapes e)
    let entry := layerCommandHandlerEntry route (some (.child command)) cfg
    Sequential.start phase (base.embedTapes pad entry.tapes.workTapes entry.tapes.workTapePos) =
      Sequential.start phase entry := by
  intro cfg route entry
  obtain ⟨_, hKeep⟩ := layerCommandHandlerEntry_tapes route (some (.child command)) cfg
  have hSep (i : Fin small) : pad i ∉ Set.range route := by
    rintro ⟨j, hj⟩
    exact hOutside (⟨j.val, by omega⟩ : Fin 8) ⟨i, hj.symm⟩
  have hData (i : Fin small) :
      entry.tapes.workTapes (pad i) = base.tapes.workTapes i ∧
        entry.tapes.workTapePos (pad i) = base.tapes.workTapePos i := by
    obtain ⟨hw, hp⟩ := hKeep (pad i) (hSep i)
    exact ⟨hw.trans (embed_workTapes_embed pad base.tapes extras heads i),
      hp.trans (embed_workTapePos_embed pad base.tapes extras heads i)⟩
  refine AuxPDA.Cfg.ext ?_ rfl
  change (embed pad base.tapes entry.tapes.workTapes entry.tapes.workTapePos).withState
    (some phase.q₀) = entry.tapes.withState (some phase.q₀)
  rw [embed_eq_of_forall_embed pad _ (fun i => (hData i).1) (fun i => (hData i).2)]
  exact Cfg.ext rfl rfl rfl rfl rfl

private def layerChildControllerResetClock (width replyWidth : ℕ) : ℕ :=
  26 * max width replyWidth + 42

private theorem layerChildController_resetCost_le {m : ℕ}
    (e : Fin 8 ↪ Fin m) (command : LayerChildCommand) (next : Option (NextLayerState ℕ))
    (width replyWidth : ℕ) (hPacket : (layerChildControllerPacketWord command).length ≤ width)
    (hNext : (encSilentOption encNextLayerState next).length ≤ replyWidth) :
    layerControllerResetCost (layerChildControllerReset e) (layerChildControllerPacketWord command)
      (encSilentOption encNextLayerState next) (layerChildControllerResetWords e command next)
      (fun _ => 0) ≤ layerChildControllerResetClock width replyWidth := by
  let w := max width replyWidth
  obtain ⟨hf, hr, hq⟩ := layerChildControllerWidths command width hPacket
  have hw₁ : width ≤ w := le_max_left _ _
  have hw₂ : replyWidth ≤ w := le_max_right _ _
  have hWords (i : Fin m) (hi : i ∈ (layerChildControllerReset e).clear) :
      ((layerChildControllerResetWords e command next) i).length ≤ w := by
    change i ∈ [0, 1, 4, 6, 7].map e at hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    rw [show layerChildControllerResetWords e command next (e j) =
      layerChildControllerExitWords command next j from e.injective.extend_apply _ _ j]
    fin_cases j
    · exact hf.trans hw₁
    · exact hf.trans hw₁
    · exact hPacket.trans hw₁
    · exact Nat.zero_le _
    · exact hNext.trans hw₂
    · exact Nat.zero_le _
    · exact hr.trans hw₁
    · exact hq.trans hw₁
  refine (layerControllerResetCost_le _ _ _ _ _ w (hPacket.trans hw₁) (hNext.trans hw₂)
    hWords (fun _ _ => Nat.zero_le _)).trans ?_
  change (6 * w + 17) + 5 * (4 * w + 5) ≤ 26 * w + 42
  omega

private theorem layerChildController_reset_state {m : ℕ} {S : Type}
    (e : Fin 8 ↪ Fin m) (mid : AuxPDA.Cfg m Bool Bool S input)
    (next : Option (NextLayerState ℕ)) (hHead : mid.tapes.workTapePos (e 2) = 0) :
    let data := resetLayerControllerData (layerChildControllerReset e) (mid.tapes.withState none)
      (encSilentOption encNextLayerState next)
    data.workTapes (e 2) = tapeOfList (encSilentOption encNextLayerState next) ∧
      data.workTapePos (e 2) = 0 := by
  intro data
  have hn : e 2 ∉ (layerChildControllerReset e).clear :=
    (layerChildControllerReset e).keepState
  exact ⟨by
    change (if e 2 ∈ (layerChildControllerReset e).clear then fun _ => none else
      Function.update mid.tapes.workTapes (e 2)
        (tapeOfList (encSilentOption encNextLayerState next))
        (e 2)) = _
    rw [ite_eq_right hn, Function.update_self],
    by
      change (if e 2 ∈ (layerChildControllerReset e).clear then 0 else
        mid.tapes.workTapePos (e 2)) = 0
      rw [ite_eq_right hn, hHead]⟩


/-- Outside the nested sweep, child cleanup changes only the controller's state tape.
Every cleared buffer was blank at controller entry. -/
private theorem layerChildController_resetOutside {small big : ℕ} {S T : Type}
    (e : Fin 8 ↪ Fin big) (pad : Fin small ↪ Fin big)
    (cfg : AuxPDA.Cfg big Bool Bool S input) (published : AuxPDA.Cfg big Bool Bool T input)
    (command : LayerChildCommand) (next : Option (NextLayerState ℕ))
    (hRouteReady : ∀ j : Fin 4, j ≠ 2 →
      cfg.tapes.workTapes (layerValueRoute (layerControllerValueTapes e) j) = tapeOfList [] ∧
        cfg.tapes.workTapePos (layerValueRoute (layerControllerValueTapes e) j) = 0)
    (hExtra : ∀ j : Fin 8, 4 ≤ j.val →
      cfg.tapes.workTapes (e j) = tapeOfList [] ∧ cfg.tapes.workTapePos (e j) = 0)
    (hExit :
      let route := layerValueRoute (layerControllerValueTapes e)
      let entry := layerCommandHandlerEntry route (some (.child command)) cfg
      let bank := layerControllerChildPacketTapes e
      ∀ i ∉ Set.range pad,
        published.tapes.workTapes i = Function.update (layerChildCallCells bank command
          entry.tapes.workTapes) (e 4) (tapeOfList (encSilentOption encNextLayerState next)) i ∧
        published.tapes.workTapePos i = entry.tapes.workTapePos i) :
    let data := resetLayerControllerData (layerChildControllerReset e)
      (published.tapes.withState none) (encSilentOption encNextLayerState next)
    ∀ i ∉ Set.range pad, i ≠ e 2 →
      data.workTapes i = cfg.tapes.workTapes i ∧ data.workTapePos i = cfg.tapes.workTapePos i := by
  intro data i hi hState
  let reset := layerChildControllerReset e
  let word := encSilentOption encNextLayerState next
  change (if i ∈ reset.clear then fun _ => none else
      Function.update published.tapes.workTapes (e 2) (tapeOfList word) i) =
        cfg.tapes.workTapes i ∧
    (if i ∈ reset.clear then 0 else published.tapes.workTapePos i) = cfg.tapes.workTapePos i
  by_cases hc : i ∈ reset.clear
  · rw [ite_eq_left hc, ite_eq_left hc]
    change i ∈ ([0, 1, 4, 6, 7] : List (Fin 8)).map e at hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    obtain ⟨hw, hp⟩ : cfg.tapes.workTapes (e j) = tapeOfList [] ∧
        cfg.tapes.workTapePos (e j) = 0 := by
      rcases hj with rfl | rfl | rfl | rfl | rfl
      · exact hRouteReady 0 (by decide)
      · exact hRouteReady 1 (by decide)
      · exact hExtra 4 (by decide)
      · exact hExtra 6 (by decide)
      · exact hExtra 7 (by decide)
    exact ⟨tapeOfList_nil.symm.trans hw.symm, hp.symm⟩
  · rw [ite_eq_right hc, ite_eq_right hc, Function.update_of_ne hState]
    have hClear (j : Fin 8) (hj : j ∈ ([0, 1, 4, 6, 7] : List (Fin 8))) :
        i ≠ e j := fun he => hc (he ▸ List.mem_map.mpr ⟨j, hj, rfl⟩)
    let route := layerValueRoute (layerControllerValueTapes e)
    let entry := layerCommandHandlerEntry route (some (.child command)) cfg
    let bank := layerControllerChildPacketTapes e
    obtain ⟨hw, hp⟩ := hExit i hi
    change published.tapes.workTapes i = Function.update (layerChildCallCells bank command
      entry.tapes.workTapes) (e 4) (tapeOfList word) i at hw
    change published.tapes.workTapePos i = entry.tapes.workTapePos i at hp
    rw [Function.update_of_ne (hClear 4 (by decide)), layerChildCallCells,
      Function.update_of_ne (show i ≠ bank 1 from hClear 7 (by decide)),
      Function.update_of_ne (show i ≠ bank 0 from hClear 6 (by decide))] at hw
    obtain ⟨hInside, hOutside⟩ :=
      layerCommandHandlerEntry_tapes route (some (.child command)) cfg
    have hEntry : entry.tapes.workTapes i = cfg.tapes.workTapes i ∧
        entry.tapes.workTapePos i = cfg.tapes.workTapePos i := by
      by_cases hr : i ∈ Set.range route
      · obtain ⟨j, hj⟩ := hr
        subst i
        fin_cases j
        · exact (hClear 0 (by decide) rfl).elim
        · exact (hClear 1 (by decide) rfl).elim
        · exact (hState rfl).elim
        · obtain ⟨ht, hh⟩ := hInside 3
          obtain ⟨ht', hh'⟩ := hRouteReady 3 (by decide)
          exact ⟨ht.trans ht'.symm, hh.trans hh'.symm⟩
      · exact hOutside i hr
    exact ⟨hw.trans hEntry.1, hp.trans hEntry.2⟩

/-- Running the nested sweep leaves the controller query and routing tapes available. -/
private structure LayerControllerSweepPlacement {big small k : ℕ} (bank : LayerReplyTapes k big)
    (tapes : Fin 8 ↪ Fin big) (pad : Fin small ↪ Fin big) : Prop where
  routeOutside : ∀ i, tapes i ∉ Set.range pad
  registerOutside : ∀ i, bank.registers i ∉ Set.range pad
  queryOutside : ∀ i : Fin (k + 1), bank.query i.castSucc ∉ Set.range pad
  state : tapes 2 = bank.registers 3

/-- A controller entry keeps its command registers, bounded nested workspace, and
scratch buffers ready for the next dispatch. -/
private structure LayerControllerWorkspaceReady {core capacity big k : ℕ} {S : Type}
    (layout : ReplayVisitLayout core) (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big)
    (bank : LayerReplyTapes k big) (tapes : Fin 8 ↪ Fin big) (marker : List Bool)
    (width : ℕ) (cfg : AuxPDA.Cfg big Bool Bool S input)
    (regs : LayerControllerRegisters) : Prop where
  registers : LayerControllerEntryReady bank (layerValueRoute (layerControllerValueTapes tapes))
    cfg regs
  sweep : LayerSweepWorkspaceOn layout pad marker width cfg
  scratch : ∀ j : Fin 8, 4 ≤ j.val →
    cfg.tapes.workTapes (tapes j) = tapeOfList [] ∧ cfg.tapes.workTapePos (tapes j) = 0

/-- Recover the six bounded scratch words from a live controller. Re-embedding them
leaves the routed handler entry and the outer command-query registers unchanged. -/
private theorem layerChildController_entryFromWorkspace {core capacity big k : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big)
    (e : Fin 8 ↪ Fin big) (bank : LayerReplyTapes k big) (regs : LayerControllerRegisters)
    (marker : List Bool) (width : ℕ) (cfg : AuxPDA.Cfg big Bool Bool S input)
    (command : LayerChildCommand)
    (hWorkspace : LayerSweepWorkspaceOn layout pad marker width cfg)
    (hReady : LayerControllerEntryReady bank (layerValueRoute (layerControllerValueTapes e))
      cfg regs) :
    let route := layerValueRoute (layerControllerValueTapes e)
    ∃ words : Fin 6 → List Bool, (∀ j, (words j).length ≤ width) ∧
      let outer := (appendLayerTallyTape (layerSweepLoadEntry layout words) marker).embedTapes pad
        cfg.tapes.workTapes cfg.tapes.workTapePos
      LayerControllerEntryReady bank route outer regs ∧
        layerCommandHandlerEntry route (some (.child command)) outer =
          layerCommandHandlerEntry route (some (.child command)) cfg := by
  intro route
  obtain ⟨words, hWidth, he⟩ := hWorkspace.reembed
  refine ⟨words, hWidth, ?_⟩
  rw [← he]
  exact ⟨hReady.withState none, rfl⟩

/-- Every child sweep trace extends uniquely to a complete controller child phase.
The reset installs the reply-derived state at the tape origin, preserving the stack. -/
private theorem layerChildPhase_fromPublication {core capacity big k commandWork : ℕ} {S Q : Type}
    (layout : ReplayVisitLayout core)
    (e : Fin 8 ↪ Fin big) (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big)
    (copy pub : Fin 3 ↪ Fin big)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (tm : MultiTapeTM (k + 1) Bool Q) (replyBank : LayerReplyTapes k big) (status : Fin big)
    (commandBank : LayerReplyTapes commandWork big) (regs : LayerControllerRegisters)
    (command : LayerChildCommand) (incoming : Fin 6 → List Bool) (marker : List Bool)
    (outerTapes : Fin big → ℤ → Option Bool) (outerHeads : Fin big → ℤ)
    (sweepClock width radius queryClock querySpace replyWidth workspaceWidth : ℕ)
    (placement : LayerControllerSweepPlacement commandBank e pad) (hPub : pub 0 = e 4)
    (hExtra : ∀ j : Fin 8, 4 ≤ j.val →
      outerTapes (e j) = tapeOfList [] ∧ outerHeads (e j) = 0)
    (hPacket : (layerChildControllerPacketWord command).length ≤ width) :
    let nested := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout incoming) marker
    let outer := nested.embedTapes pad outerTapes outerHeads
    let route := layerValueRoute (layerControllerValueTapes e)
    LayerControllerEntryReady commandBank route outer regs →
    let entry := layerCommandHandlerEntry route (some (.child command)) outer
    let extras := entry.tapes.workTapes
    let heads := entry.tapes.workTapePos
    let bank := layerControllerChildPacketTapes e
    NativeLayerChildWithPublicationSpec layout pad bank copy pub sweep tm replyBank status
      input command incoming marker extras heads sweepClock width radius
      queryClock querySpace replyWidth workspaceWidth →
    let base := nested.embedTapes pad extras heads
    let raw := nativeLayerChildCall pad bank copy sweep
    let first := Sequential.start raw base
    let child := nativeLayerChildWithPublication pad bank copy pub sweep tm replyBank status
    let value := layerControllerValueTapes e
    let reset := layerChildControllerReset e
    let phase := layerCommandWithReset (layerValueProjection value) child
      (layerValueResets value reset) .child
    let start := Sequential.start phase entry
    let fuel := (9 * width + 28) + ((6 * width + 16) + sweepClock)
    let replyCost := max (queryClock + layerQueryPadding replyWidth) 1 + 1
    let pubCost := 6 * replyWidth + 23
    let childClock := fuel + replyCost + pubCost
    let resetClock := layerChildControllerResetClock width replyWidth
    let span := radius + max (9 * width + 28) (6 * width + 16) + querySpace +
      (big - (k + 1 + 1)) + layerQueryPadding replyWidth + pubCost
    phase.HaltsWithin (childClock + resetClock) start ∧
    (∀ trace out, phase.runBranch start trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (span + resetClock : ℕ)) ∧
    ∃ correspondence : ↥(raw.branches fuel first) ≃
      ↥(phase.branches (childClock + resetClock) start),
      ∀ trace, ∃ mid last,
        raw.runBranch first trace.val = some mid ∧ mid.Halted ∧
        phase.runBranch start (correspondence trace).val = some last ∧ last.Halted ∧
        let observed := nativeLayerSweepObserve status (replyBank.registers 3) replyWidth mid
        let next := applyLayerReply (command.resume, observed)
        last.stack = mid.stack ∧
        last.tapes.workTapes (e 2) = tapeOfList (encSilentOption encNextLayerState next) ∧
        last.tapes.workTapePos (e 2) = 0 ∧
        (next.isSome = true →
          LayerSweepWorkspaceOn layout pad marker workspaceWidth last ∧
            LayerControllerEntryReady commandBank route last ⟨regs.request, next⟩) ∧
        ∀ i ∉ Set.range pad, i ≠ e 2 →
          last.tapes.workTapes i = outerTapes i ∧ last.tapes.workTapePos i = outerHeads i := by
  intro nested outer route hController entry extras heads bank hPublished base raw first child
    value reset phase start fuel replyCost pubCost childClock resetClock span
  have hOutside := placement.routeOutside
  have hRoute : route 2 = commandBank.registers 3 := placement.state
  have hExtraBlank (j : Fin 8) (hj : 4 ≤ j.val) :
      outer.tapes.workTapes (e j) = tapeOfList [] ∧ outer.tapes.workTapePos (e j) = 0 := by
    obtain ⟨hw, hp⟩ := hExtra j hj
    exact ⟨(embed_workTapes_of_notMem_range pad nested.tapes outerTapes outerHeads
      (hOutside j)).trans hw, (embed_workTapePos_of_notMem_range pad nested.tapes
      outerTapes outerHeads (hOutside j)).trans hp⟩
  have hRouted := layerChildController_entryTapes e command outer hExtraBlank
  have hStart : Sequential.start phase base = start :=
    layerChildController_embeddedEntry e pad nested command outerTapes outerHeads hOutside phase
  rw [← hStart]
  let childStart := Sequential.start child base
  let reported (mid : AuxPDA.Cfg big Bool Bool (layerMachineState raw) input) :=
    applyLayerReply (command.resume,
      nativeLayerSweepObserve status (replyBank.registers 3) replyWidth mid)
  let readNext (out : AuxPDA.Cfg big Bool Bool (layerMachineState child) input) :=
    (encodedValueOnTape (encSilentOption encNextLayerState) (out.tapes.workTapes (e 4))).join
  obtain ⟨_, hTime, hRadius, childEquiv, hEquiv⟩ := hPublished
  have hRealize (mid : AuxPDA.Cfg big Bool Bool (layerMachineState raw) input)
      (out : AuxPDA.Cfg big Bool Bool (layerMachineState child) input)
      (hExit : ∀ i ∉ Set.range pad,
        out.tapes.workTapes i = Function.update (layerChildCallCells bank command extras)
          (pub 0) (tapeOfList (encSilentOption encNextLayerState (reported mid))) i ∧
        out.tapes.workTapePos i = heads i) :
      readNext out = reported mid ∧ out.tapes.workTapePos (e 2) = 0 ∧
      LayerControllerResetReady reset (out.tapes.withState none)
        (layerChildControllerPacketWord command) (encSilentOption encNextLayerState (reported mid))
        (layerChildControllerResetWords e command (reported mid)) (fun _ => 0) := by
    have hw := (hExit (e 4) (hOutside 4)).1
    rw [hPub, Function.update_self] at hw
    refine ⟨?_, (hExit (e 2) (hOutside 2)).2.trans (hRouted 2).2, ?_⟩
    · dsimp only [readNext]
      rw [hw, encodedValueOnTape_eq]
      rfl
    · exact layerChildController_resetReady e pad out command (reported mid) extras heads
        hOutside (fun j => (hRouted j).1) (fun j => (hRouted j).2)
        (fun i hi => by simpa only [hPub] using hExit i hi)
  have hReady (trace out) (hr : child.runBranch childStart trace = some out) (hh : out.Halted) :
      ∃ old words offsets,
        LayerControllerResetReady reset (out.tapes.withState none) old
          (encSilentOption encNextLayerState (readNext out)) words offsets ∧
        layerControllerResetCost reset old (encSilentOption encNextLayerState (readNext out)) words
          offsets ≤ resetClock := by
    obtain ⟨r, _, hFinal⟩ := branches_equiv_symm_runBranch childEquiv hTime hr hh
    obtain ⟨mid, pubExit, _, _, hRun, _, hReport⟩ := hEquiv r
    obtain rfl := (hFinal pubExit hRun).symm
    obtain ⟨_, _, hWidth, _, hExit⟩ := hReport
    obtain ⟨hRead, _, hReset⟩ := hRealize mid out hExit
    rw [hRead]
    exact ⟨_, _, _, hReset, layerChildController_resetCost_le e command (reported mid)
      width replyWidth hPacket hWidth⟩
  obtain ⟨ht, hp, resetEquiv, hResetEquiv⟩ := layerCommandWithReset_fromCfg
    (layerValueProjection value) child (layerValueResets value reset) .child base
    childClock resetClock span readNext hTime hRadius hReady
  refine ⟨ht, hp, childEquiv.trans resetEquiv, ?_⟩
  intro trace
  obtain ⟨mid, pubExit, hm, hh, hPubRun, _, hPubReport⟩ := hEquiv trace
  obtain ⟨out, last, ho, _, hl, hLast, hData, hStack⟩ := hResetEquiv (childEquiv trace)
  have hSame : out = pubExit := Option.some.inj (ho.symm.trans hPubRun)
  subst out
  obtain ⟨_, hPubStack, _, hWorkspace, hExit⟩ := hPubReport
  obtain ⟨hRead, hOrigin, _⟩ := hRealize mid pubExit hExit
  change last.tapes.withState (none : Option Unit) = resetLayerControllerData reset
    (pubExit.tapes.withState none) (encSilentOption encNextLayerState (readNext pubExit)) at hData
  rw [hRead] at hData
  have hState := layerChildController_reset_state e pubExit (reported mid) hOrigin
  have hStateWord : last.tapes.workTapes (e 2) =
      tapeOfList (encSilentOption encNextLayerState (reported mid)) :=
    (congrArg (fun c : Cfg big Bool Unit input => c.workTapes (e 2)) hData).trans hState.1
  have hStateOrigin : last.tapes.workTapePos (e 2) = 0 :=
    (congrArg (fun c : Cfg big Bool Unit input => c.workTapePos (e 2)) hData).trans hState.2
  have hNested (hLive : (reported mid).isSome = true) :
      LayerSweepWorkspaceOn layout pad marker workspaceWidth last := by
    refine (hWorkspace hLive).congr ((congrArg (viewCfg pad) hData).trans ?_) hStack
    have hKeep (i : Fin _) : pad i ∉ reset.clear := by
      intro hi
      change pad i ∈ [0, 1, 4, 6, 7].map e at hi
      obtain ⟨j, _, hj⟩ := List.mem_map.mp hi
      exact hOutside j ⟨i, hj.symm⟩
    refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl
    · have hDest : pad i ≠ e 2 := fun he => hOutside 2 ⟨i, he⟩
      change (if pad i ∈ reset.clear then fun _ => none else
        Function.update pubExit.tapes.workTapes (e 2)
          (tapeOfList (encSilentOption encNextLayerState (reported mid))) (pad i)) =
          pubExit.tapes.workTapes (pad i)
      rw [ite_eq_right (hKeep i), Function.update_of_ne hDest]
    · change (if pad i ∈ reset.clear then 0 else pubExit.tapes.workTapePos (pad i)) =
        pubExit.tapes.workTapePos (pad i)
      rw [ite_eq_right (hKeep i)]
  have hKeep (i) (hi : i ∉ Set.range pad) (hStateTape : i ≠ e 2) :
      last.tapes.workTapes i = outer.tapes.workTapes i ∧
        last.tapes.workTapePos i = outer.tapes.workTapePos i := by
    have hRouteBlank (j : Fin 4) (hj : j ≠ 2) :
        outer.tapes.workTapes (route j) = tapeOfList [] ∧
          outer.tapes.workTapePos (route j) = 0 :=
      ⟨(hController.routeBlank j hj).trans tapeOfList_nil.symm, hController.routeOrigin j⟩
    have hClean := layerChildController_resetOutside e pad outer pubExit command (reported mid)
      hRouteBlank hExtraBlank (by rw [← hPub]; exact hExit) i hi hStateTape
    have hw := congrArg (fun c : Cfg big Bool Unit input => c.workTapes i) hData
    have hp := congrArg (fun c : Cfg big Bool Unit input => c.workTapePos i) hData
    exact ⟨hw.trans hClean.1, hp.trans hClean.2⟩
  refine ⟨mid, last, hm, hh, hl, hLast, hStack.trans hPubStack, hStateWord, hStateOrigin, ?_, ?_⟩
  · intro hLive
    have hReentry := hNested hLive
    obtain ⟨hInput, hOutput⟩ := hReentry.inputOutput
    refine ⟨hReentry, hController.resume last (reported mid) hRoute hInput hOutput ?_ ?_⟩
    · rw [← placement.state]
      exact ⟨hStateWord, hStateOrigin⟩
    · intro i hi
      have hSep : i ∉ Set.range pad := by
        rcases hi with rfl | rfl | (rfl | ⟨j, rfl⟩ | ⟨j, _, rfl⟩)
        · exact placement.registerOutside 0
        · exact placement.registerOutside 1
        · exact placement.registerOutside 2
        · exact placement.queryOutside j
        · exact hOutside ⟨j.val, by omega⟩
      have hNe : i ≠ e 2 := by
        rw [placement.state]
        rcases hi with rfl | rfl | hi
        · exact commandBank.registers.injective.ne (by decide)
        · exact commandBank.registers.injective.ne (by decide)
        · exact hi.ne_state hRoute
      exact hKeep i hSep hNe
  · intro i hi hn
    obtain ⟨hw, hp⟩ := hKeep i hi hn
    exact ⟨hw.trans (embed_workTapes_of_notMem_range pad nested.tapes outerTapes outerHeads hi),
      hp.trans (embed_workTapePos_of_notMem_range pad nested.tapes outerTapes outerHeads hi)⟩

/-- Write and dispatch a live command, then restore the controller tapes for another guard
check. The child handler includes the native update from the sweep reply. -/
private noncomputable def nativeLayerControllerStep {k m : ℕ} {Q Child : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (bank : LayerReplyTapes k m)
    (tapes : Fin 8 ↪ Fin m) (child : CountingAuxPDA m Bool Bool Child) :=
  (updatePackedReplayRegister tm bank.query bank.registers bank.copy).seq
    (dispatchLayerCommand (layerValueRoute (layerControllerValueTapes tapes))
      (layerCommandWithReset (layerValueProjection (layerControllerValueTapes tapes)) child
        (layerValueResets (layerControllerValueTapes tapes) (layerChildControllerReset tapes))))

private theorem nativeLayerControllerStep_finite {k m : ℕ} {Q Child : Type} [Finite Q]
    [Finite Child] (tm : MultiTapeTM (k + 1) Bool Q) (bank : LayerReplyTapes k m)
    (tapes : Fin 8 ↪ Fin m) (child : CountingAuxPDA m Bool Bool Child) :
    Finite (layerMachineState (nativeLayerControllerStep tm bank tapes child)) := by
  let value := layerValueProjection (layerControllerValueTapes tapes)
  let layouts := layerValueResets (layerControllerValueTapes tapes)
    (layerChildControllerReset tapes)
  let route := layerValueRoute (layerControllerValueTapes tapes)
  let write := updatePackedReplayRegister tm bank.query bank.registers bank.copy
  let send := dispatchLayerCommand route (layerCommandWithReset value child layouts)
  let _ : Finite (layerMachineState write) :=
    updatePackedReplayRegister_finite tm bank.query bank.registers bank.copy
  let _ : ∀ tag, Finite (layerMachineState (layerCommandWithReset value child layouts tag)) :=
    layerCommandWithReset_finite value child layouts
  let _ : Finite (layerMachineState send) := dispatchLayerCommand_finite route _
  exact inferInstanceAs (Finite (layerMachineState write ⊕ layerMachineState send))

/-- A live controller iteration computes the encoded command and enters the matching
handler with its actual tape and stack data. A fixed prefix accounts for the query and
dispatch, so they add no multiplicity to the handler's branches. -/
private theorem nativeLayerControllerStep_fromCfg {k m : ℕ} {Q Child S : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (bank : LayerReplyTapes k m)
    (tapes : Fin 8 ↪ Fin m) (child : CountingAuxPDA m Bool Bool Child)
    (hRoute : (layerValueRoute (layerControllerValueTapes tapes)) 2 = bank.registers 3)
    (r : LayerControllerRegisters) (command : Option LayerControllerCommand)
    (clock space width fuel : ℕ)
    (hQuery : ReplayBufferedQuery tm input (encLayerControllerRegisters r)
      (encSilentOption encLayerControllerCommand command) clock space)
    (hWord : (encLayerControllerRegisters r).length ≤ width)
    (hCommand : (encSilentOption encLayerControllerCommand command).length ≤ width)
    (cfg : AuxPDA.Cfg m Bool Bool S input)
    (hReady : LayerControllerEntryReady bank
      (layerValueRoute (layerControllerValueTapes tapes)) cfg r) :
    let route := layerValueRoute (layerControllerValueTapes tapes)
    let word := encSilentOption encLayerControllerCommand command
    let tag := layerCommandRoute command
    let phase := layerCommandWithReset (layerValueProjection (layerControllerValueTapes tapes))
      child (layerValueResets (layerControllerValueTapes tapes) (layerChildControllerReset tapes))
    let entry := Dispatch.start phase tag (layerCommandHandlerEntry route command cfg)
    let machine := nativeLayerControllerStep tm bank tapes child
    let start := Sequential.start machine cfg
    let overhead := clock + layerQueryPadding width + (8 * word.length + 30 + 1)
    ((phase tag).HaltsWithin fuel entry → machine.HaltsWithin (overhead + fuel) start) ∧
    (∀ radius span : ℕ, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
      radius + max (space + (m - (k + 1 + 1)) + layerQueryPadding width)
        (8 * word.length + 30) ≤ span →
      (∀ trace out, (phase tag).runBranch entry trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (span : ℤ)) →
      ∀ trace out, machine.runBranch start trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (span : ℤ)) ∧
    ∃ before, ∀ trace out, out.Halted →
      (machine.runBranch start trace = some out ↔
        ∃ after reached, trace = before ++ after ∧
          (phase tag).runBranch entry after = some reached ∧
          out = Sequential.right (Sequential.right (Dispatch.embed tag reached))) := by
  intro route word tag phase entry machine start overhead
  let data : Cfg m Bool Unit input := { cfg.tapes.withState (none : Option Unit) with
    workTapes := Function.update cfg.tapes.workTapes (bank.registers 3) (tapeOfList word) }
  let ready : AuxPDA.Cfg m Bool Bool Unit input := ⟨data, cfg.stack⟩
  let dispatch := dispatchLayerCommand route phase
  let write := updatePackedReplayRegister tm bank.query bank.registers bank.copy
  let written : AuxPDA.Cfg m Bool Bool (layerMachineState write) input :=
    ⟨data.withState none, cfg.stack⟩
  have hInit : Sequential.left dispatch (Sequential.start write cfg) = start := by
    exact (Sequential.start_seq write dispatch _).symm
  have hdet (c : AuxPDA.Cfg m Bool Bool (layerMachineState write) input) :
      (write.actions c).length ≤ 1 :=
    updatePackedReplayRegister_deterministic tm bank.query bank.registers bank.copy c
  obtain ⟨hw, ⟨writeTrace, hwrite, hUnique⟩, hWriteSpace⟩ :=
    updateEncodedReplayRegister_fromCfg tm bank.query bank.registers bank.copy bank.shared
      bank.separate bank.dest bank.source bank.scratch encLayerSweepRequest
      (encSilentOption encNextLayerState) (encSilentOption encLayerControllerCommand)
      (r.request, r.state) command clock space width hQuery hWord hCommand cfg hReady.packed
      hReady.queryBlank hReady.queryOrigin
  change write.runBranch (Sequential.start write cfg) writeTrace = some written at hwrite
  have hwords (i : Fin 4) :
      ready.tapes.workTapes (route i) = tapeOfList (layerCommandRouteEntry command i) := by
    change Function.update cfg.tapes.workTapes (bank.registers 3) (tapeOfList word) (route i) = _
    rw [← hRoute]
    by_cases hi : i = 2
    · subst i
      exact Function.update_self ..
    · change Function.update cfg.tapes.workTapes (route 2) (tapeOfList word) (route i) = _
      rw [Function.update_of_ne (route.injective.ne hi)]
      have hEntry : layerCommandRouteEntry command i = [] := by
        fin_cases i <;> first | rfl | exact (hi rfl).elim
      rw [hEntry, tapeOfList_nil]
      exact hReady.routeBlank i hi
  obtain ⟨hd, hDispatchSpace, dispatchTrace, hDispatch⟩ :=
    dispatchLayerCommand_fromCfg route phase command ready hwords hReady.routeOrigin fuel
  have hHandler : layerCommandHandlerEntry route command ready =
      layerCommandHandlerEntry route command cfg := by
    dsimp only [ready, data]
    rw [← hRoute]
    exact layerCommandHandlerEntry_update route command cfg 2 (tapeOfList word)
  rw [hHandler] at hd hDispatchSpace hDispatch
  have hStart : Sequential.start dispatch written = Sequential.start dispatch ready := by
    rfl
  refine ⟨?_, ?_, writeTrace ++ dispatchTrace, ?_⟩
  · intro hPhase
    rw [← hInit]
    have h := Sequential.haltsWithin_left_of_deterministic_first write dispatch hdet hw
      hwrite rfl (hStart.symm ▸ hd hPhase)
    change (write.seq dispatch).HaltsWithin (overhead + fuel) _
    have he : overhead + fuel = (clock + layerQueryPadding width) +
        (8 * word.length + 30 + (fuel + 1)) := by dsimp only [overhead]; omega
    rw [he]
    exact h
  · intro radius span hRadius hSpan hPhase trace out hr
    rw [← hInit] at hr
    have hWrite (tr c) (hRun : write.runBranch (Sequential.start write cfg) tr = some c) :
        ∀ i, |c.tapes.workTapePos i| ≤ (span : ℤ) := fun i =>
      (hWriteSpace radius hRadius tr c hRun i).trans (Int.ofNat_le.mpr (by omega))
    apply Sequential.runBranch_workTapePos write dispatch (Sequential.start write cfg)
      (fun pos => ∀ i, |pos i| ≤ (span : ℤ)) hWrite _ hr
    intro tr c hRun hc rest final hFinal
    obtain ⟨_, he⟩ := hUnique tr c hRun hc
    change c = written at he
    rw [he, hStart] at hFinal
    have hRoom : radius + (8 * word.length + 30) ≤ span :=
      (Nat.add_le_add_left (le_max_right _ _) _).trans hSpan
    exact hDispatchSpace radius span hRadius hRoom hPhase rest final hFinal
  · intro trace out ho
    change ((write.seq dispatch).runBranch start trace = _ ↔ _)
    rw [← hInit, Sequential.runBranch_eq_some_iff_halted_after_deterministic_first write dispatch
      hdet hwrite rfl out ho trace, hStart]
    constructor
    · rintro ⟨tail, final, ht, hr, hf, rfl⟩
      let stopped : AuxPDA.Cfg m Bool Bool
          (Option (Σ case, layerMachineState (phase case))) input :=
        ⟨final.tapes.withState none, final.stack⟩
      have eqFinal : Sequential.right stopped = final :=
        AuxPDA.Cfg.ext (Cfg.ext hf.symm rfl rfl rfl rfl) rfl
      rw [← eqFinal] at hr
      obtain ⟨after, reached, hTail, hRun, hEq⟩ := (hDispatch tail stopped rfl).mp hr
      exact ⟨after, reached, by rw [ht, hTail, List.append_assoc], hRun,
        by rw [hEq, eqFinal]⟩
    · rintro ⟨after, reached, ht, hrun, rfl⟩
      have hInner : (Sequential.right (Dispatch.embed tag reached) :
          AuxPDA.Cfg m Bool Bool (layerMachineState dispatch) input).Halted :=
        Option.map_eq_none_iff.mp ho
      have hHalted := Option.map_eq_none_iff.mp hInner
      exact ⟨dispatchTrace ++ after, Sequential.right (Dispatch.embed tag reached),
        by rw [ht, List.append_assoc],
        (hDispatch _ _ hHalted).mpr ⟨after, reached, rfl, hrun, rfl⟩, hInner, rfl⟩

/-- The controller query, dispatch and value handler have one complete trace. Advancing
keeps the nested sweep ready, and completion writes the tagged tally at the tape origin. -/
private theorem nativeLayerControllerValue_fromCfg {core capacity m k : ℕ} {Q Child S : Type}
    (layout : ReplayVisitLayout core)
    (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin m)
    (tapes : Fin 8 ↪ Fin m) (bank : LayerReplyTapes k m)
    (tm : MultiTapeTM (k + 1) Bool Q) (child : CountingAuxPDA m Bool Bool Child)
    (placement : LayerControllerSweepPlacement bank tapes pad)
    (marker : List Bool) (workspaceWidth : ℕ) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (regs : LayerControllerRegisters) (v : LayerCommandValue) (clock space width : ℕ)
    (hQuery : ReplayBufferedQuery tm input (encLayerControllerRegisters regs)
      (encSilentOption encLayerControllerCommand (some (layerCommandOfValue v))) clock space)
    (hWords : (encLayerControllerRegisters regs).length ≤ width)
    (hCommand : (encSilentOption encLayerControllerCommand (some (layerCommandOfValue v))).length
      ≤ width)
    (hReady : LayerControllerWorkspaceReady layout pad bank tapes marker workspaceWidth cfg regs)
    (hTally : tapes 4 ≠ bank.registers 0 ∧ tapes 4 ≠ bank.registers 1 ∧
      ¬ LayerControllerBlankTape bank
        (layerValueRoute (layerControllerValueTapes tapes)) (tapes 4)) :
    let e := layerControllerValueTapes tapes
    let route := layerValueRoute e
    let command := some (layerCommandOfValue v)
    let word := encSilentOption encLayerControllerCommand command
    let cost := layerValueExitClock e v
    let machine := nativeLayerControllerStep tm bank tapes child
    let start := Sequential.start machine cfg
    let next := (layerCommandOfValue v).nextState none
    machine.HaltsWithin (clock + layerQueryPadding width + (8 * word.length + 30 + 1) + cost)
      start ∧
    (∀ radius span : ℕ, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
      radius + max (space + (m - (k + 1 + 1)) + layerQueryPadding width)
        (8 * word.length + 30) ≤ span → radius + cost ≤ span →
      ∀ trace out, machine.runBranch start trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (span : ℤ)) ∧
    ∃ trace final, machine.runBranch start trace = some final ∧ final.Halted ∧
      LayerControllerEntryReady bank route final ⟨regs.request, next⟩ ∧
      LayerSweepWorkspaceOn layout pad marker workspaceWidth final ∧
      final.tapes.workTapes (tapes 4) = tapeOfList (layerValueTallyWord v) ∧
      final.tapes.workTapePos = cfg.tapes.workTapePos ∧
      (∀ i, i ≠ tapes 2 → i ≠ tapes 4 → final.tapes.workTapes i = cfg.tapes.workTapes i) ∧
      ∀ other out, machine.runBranch start other = some out → out.Halted →
        other = trace ∧ out = final := by
  intro e route command word cost machine start next
  let reset := layerChildControllerReset tapes
  let phase := layerCommandWithReset (layerValueProjection e) child (layerValueResets e reset)
  let tag := layerCommandRoute command
  let entry := layerCommandHandlerEntry route command cfg
  let reached : AuxPDA.Cfg m Bool Bool (layerMachineState (phase tag)) input :=
    ⟨(layerValueExitData e v entry.tapes).withState none, cfg.stack⟩
  let final : AuxPDA.Cfg m Bool Bool (layerMachineState machine) input :=
    Sequential.right (Sequential.right (Dispatch.embed tag reached))
  have hRoute : route 2 = bank.registers 3 := placement.state
  obtain ⟨hResume, hOut, hHeads, hKeep, hPhaseTime, hPhaseSpace, after, hPhase, hUnique⟩ :=
    layerValuePhase_fromCfg e bank child reset cfg regs v placement.state hReady.registers
      (hReady.scratch 4 (by decide)) (hReady.scratch 5 (by decide)) hTally
  obtain ⟨hTime, hSpace, before, hSplit⟩ :=
    nativeLayerControllerStep_fromCfg tm bank tapes child hRoute regs command clock space width
      cost hQuery hWords hCommand cfg hReady.registers
  refine ⟨hTime hPhaseTime, ?_, before ++ after, final, ?_, rfl, hResume.withState none,
    ?_, hOut, hHeads, hKeep, ?_⟩
  · intro radius span hRadius hSpan hPhaseSpan
    apply hSpace radius span hRadius hSpan
    intro trace out hr i
    exact (hPhaseSpace radius hRadius trace out hr i).trans (Int.ofNat_le.mpr hPhaseSpan)
  · exact (hSplit (before ++ after) final rfl).mpr ⟨after, reached, rfl, hPhase, rfl⟩
  · refine hReady.sweep.congr
      (Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl) rfl
    · have hState : pad i ≠ tapes 2 := fun he => placement.routeOutside 2 ⟨i, he⟩
      have hTally : pad i ≠ tapes 4 := fun he => placement.routeOutside 4 ⟨i, he⟩
      exact hKeep (pad i) hState hTally
    · exact congrFun hHeads (pad i)
  · intro other out hr hh
    obtain ⟨tail, endpoint, ht, run, rfl⟩ := (hSplit other out hh).mp hr
    let dispatch := dispatchLayerCommand route phase
    let dispatched : AuxPDA.Cfg m Bool Bool
        (Option (Σ case, layerMachineState (phase case))) input :=
      Dispatch.embed tag endpoint
    have hh' : (Sequential.right (Sequential.right dispatched) :
        AuxPDA.Cfg m Bool Bool (layerMachineState machine) input).Halted := hh
    have hInner : (Sequential.right dispatched :
        AuxPDA.Cfg m Bool Bool (layerMachineState dispatch) input).Halted :=
      Option.map_eq_none_iff.mp hh'
    have hEmbed : dispatched.Halted := Option.map_eq_none_iff.mp hInner
    have hEnd : endpoint.Halted :=
      (Dispatch.embed_halted_iff (State := fun case => layerMachineState (phase case))
        tag endpoint).mp hEmbed
    obtain ⟨rfl, rfl⟩ := hUnique tail endpoint run hEnd
    exact ⟨ht, rfl⟩

/-- The complete traces of a child iteration correspond to the underlying sweep traces.
Each successful reply restores the live controller invariant and each failed reply clears
the guard word. The deterministic command query and both resets preserve multiplicity. -/
private theorem nativeLayerControllerChild_fromCfg {core capacity m k q : ℕ} {S Q R C : Type}
    (layout : ReplayVisitLayout core)
    (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin m)
    (tapes : Fin 8 ↪ Fin m) (bank : LayerReplyTapes k m) (tm : MultiTapeTM (k + 1) Bool Q)
    (copy pub : Fin 3 ↪ Fin m)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (replyTM : MultiTapeTM (q + 1) Bool R) (replyBank : LayerReplyTapes q m) (status : Fin m)
    (placement : LayerControllerSweepPlacement bank tapes pad)
    (marker : List Bool) (cfg : AuxPDA.Cfg m Bool Bool C input)
    (regs : LayerControllerRegisters) (command : LayerChildCommand)
    (clock space width sweepClock radius replyClock replySpace replyWidth workspaceWidth : ℕ)
    (hPub : pub 0 = tapes 4)
    (hQuery : ReplayBufferedQuery tm input (encLayerControllerRegisters regs)
      (layerChildControllerPacketWord command) clock space)
    (hWords : (encLayerControllerRegisters regs).length ≤ width)
    (hPacket : (layerChildControllerPacketWord command).length ≤ width)
    (hReady : LayerControllerWorkspaceReady layout pad bank tapes marker workspaceWidth cfg regs)
    (hPrepare :
      let entry := layerCommandHandlerEntry (layerValueRoute (layerControllerValueTapes tapes))
        (some (.child command)) cfg
      ∀ words : Fin 6 → List Bool, (∀ i, (words i).length ≤ workspaceWidth) →
        NativeLayerChildWithPublicationSpec layout pad (layerControllerChildPacketTapes tapes)
          copy pub sweep replyTM replyBank status input command words marker
          entry.tapes.workTapes entry.tapes.workTapePos sweepClock width radius
          replyClock replySpace replyWidth workspaceWidth) :
    let value := layerControllerValueTapes tapes
    let route := layerValueRoute value
    let packet := layerChildControllerPacketWord command
    let e := layerControllerChildPacketTapes tapes
    let child := nativeLayerChildWithPublication pad e copy pub sweep replyTM replyBank status
    let machine := nativeLayerControllerStep tm bank tapes child
    let start := Sequential.start machine cfg
    let sweepFuel := (9 * width + 28) + ((6 * width + 16) + sweepClock)
    let replyCost := max (replyClock + layerQueryPadding replyWidth) 1 + 1
    let pubCost := 6 * replyWidth + 23
    let resetCost := layerChildControllerResetClock width replyWidth
    let phaseCost := sweepFuel + replyCost + pubCost + resetCost
    let stepCost := clock + layerQueryPadding width + (8 * packet.length + 30 + 1) + phaseCost
    let phaseSpan := radius + max (9 * width + 28) (6 * width + 16) + replySpace +
      (m - (q + 1 + 1)) + layerQueryPadding replyWidth + pubCost + resetCost
    machine.HaltsWithin stepCost start ∧
    (∀ headBound span : ℕ, (∀ i, |cfg.tapes.workTapePos i| ≤ (headBound : ℤ)) →
      headBound + max (space + (m - (k + 1 + 1)) + layerQueryPadding width)
        (8 * packet.length + 30) ≤ span → phaseSpan ≤ span →
      ∀ trace out, machine.runBranch start trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (span : ℤ)) ∧
    ∃ incoming : Fin 6 → List Bool, (∀ i, (incoming i).length ≤ workspaceWidth) ∧
      let entry := layerCommandHandlerEntry route (some (.child command)) cfg
      let nested := appendLayerTallyTape
        (layerSweepLoadEntry (input := input) (capacity := capacity) layout incoming) marker
      let raw := nativeLayerChildCall pad e copy sweep
      let first := Sequential.start raw
        (nested.embedTapes pad entry.tapes.workTapes entry.tapes.workTapePos)
      ∃ correspondence : ↥(raw.branches sweepFuel first) ≃ ↥(machine.branches stepCost start),
        ∀ trace, ∃ mid out,
          raw.runBranch first trace.val = some mid ∧ mid.Halted ∧
          machine.runBranch start (correspondence trace).val = some out ∧ out.Halted ∧
          let observed := nativeLayerSweepObserve status (replyBank.registers 3) replyWidth mid
          let next := (.child command : LayerControllerCommand).nextState observed
          out.stack = mid.stack ∧
          out.tapes.workTapes (tapes 2) = tapeOfList (encSilentOption encNextLayerState next) ∧
          out.tapes.workTapePos (tapes 2) = 0 ∧
          (next.isSome = true →
            LayerControllerWorkspaceReady layout pad bank tapes marker workspaceWidth out
              ⟨regs.request, next⟩ ∧ out.tapes.workTapePos = cfg.tapes.workTapePos) ∧
          ∀ i ∉ Set.range pad, i ≠ tapes 2 →
            out.tapes.workTapes i = cfg.tapes.workTapes i ∧
              out.tapes.workTapePos i = cfg.tapes.workTapePos i := by
  intro value route packet e child machine start sweepFuel replyCost pubCost resetCost
    phaseCost stepCost phaseSpan
  let selected := some (LayerControllerCommand.child command)
  let entry := layerCommandHandlerEntry route selected cfg
  let phase := layerCommandWithReset (layerValueProjection value) child
    (layerValueResets value (layerChildControllerReset tapes))
  let phaseStart := Dispatch.start phase .child entry
  have hRoute : route 2 = bank.registers 3 := placement.state
  obtain ⟨incoming, hBound, hOuter, hEntry⟩ :=
    layerChildController_entryFromWorkspace layout pad tapes bank regs marker workspaceWidth
      cfg command hReady.sweep hReady.registers
  let nested := appendLayerTallyTape
    (layerSweepLoadEntry (input := input) (capacity := capacity) layout incoming) marker
  let outer := nested.embedTapes pad cfg.tapes.workTapes cfg.tapes.workTapePos
  let routed := layerCommandHandlerEntry route selected outer
  have hRouted : routed = entry := hEntry
  have hPrepared : NativeLayerChildWithPublicationSpec layout pad e copy pub sweep replyTM
      replyBank status input command incoming marker routed.tapes.workTapes
      routed.tapes.workTapePos sweepClock width radius replyClock replySpace replyWidth
      workspaceWidth := by
    rw [hRouted]
    exact hPrepare incoming hBound
  have hChild := layerChildPhase_fromPublication layout tapes pad copy pub sweep replyTM
    replyBank status bank regs command incoming marker cfg.tapes.workTapes cfg.tapes.workTapePos
    sweepClock width radius replyClock replySpace replyWidth workspaceWidth placement hPub
    hReady.scratch hPacket hOuter hPrepared
  dsimp only at hChild
  change _ ∧ _ ∧ _ at hChild
  have hStart : Sequential.start (phase .child) routed = phaseStart :=
    congrArg (Dispatch.start phase .child) hRouted
  let raw := nativeLayerChildCall pad e copy sweep
  let first := Sequential.start raw
    (nested.embedTapes pad entry.tapes.workTapes entry.tapes.workTapePos)
  have hOn : Sequential.start raw
      (nested.embedTapes pad routed.tapes.workTapes routed.tapes.workTapePos) = first := by
    rw [hRouted]
  rw [hStart, hOn] at hChild
  obtain ⟨hPhaseTime, hPhaseSpace, correspondence, hEffect⟩ := hChild
  obtain ⟨hTime, hSpace, before, hSplit⟩ :=
    nativeLayerControllerStep_fromCfg tm bank tapes child hRoute regs selected clock space width
      phaseCost hQuery hWords hPacket cfg hReady.registers
  let liftExit (c : AuxPDA.Cfg m Bool Bool (layerMachineState (phase .child)) input) :
      AuxPDA.Cfg m Bool Bool (layerMachineState machine) input :=
    Sequential.right (Sequential.right (Dispatch.embed .child c))
  have hHalt (c) : (liftExit c).Halted ↔ c.Halted := by
    simp only [liftExit, AuxPDA.Cfg.Halted, Sequential.right, Dispatch.embed, Cfg.mapState,
      Cfg.Halted, Option.map_eq_none_iff]
  have hStepTime := hTime hPhaseTime
  obtain ⟨extendTrace, hExtend⟩ := branches_equiv_of_prefix (phase .child) machine
    phaseStart start phaseCost stepCost before liftExit hPhaseTime hStepTime hHalt hSplit
  refine ⟨hStepTime, ?_, incoming, hBound, correspondence.trans extendTrace, ?_⟩
  · intro headBound span hHead hSpan hPhaseSpan
    apply hSpace headBound span hHead hSpan
    intro trace out hr i
    exact (hPhaseSpace trace out hr i).trans (Int.ofNat_le.mpr hPhaseSpan)
  · intro trace
    obtain ⟨mid, out, hMid, hMidHalt, hRun, hOutHalt, hStack, hState, hOrigin, hLive, hKeep⟩ :=
      hEffect trace
    let final := liftExit out
    have hh : final.Halted := (hHalt out).mpr hOutHalt
    have hr : machine.runBranch start (extendTrace (correspondence trace)).val = some final :=
      (hSplit _ final hh).mpr ⟨_, out, hExtend _, hRun, rfl⟩
    refine ⟨mid, final, hMid, hMidHalt, hr, hh, hStack, hState, hOrigin, ?_, hKeep⟩
    intro hl
    obtain ⟨hWorkspace, hRegisters⟩ := hLive hl
    have he : final = ⟨out.tapes.withState none, out.stack⟩ :=
      AuxPDA.Cfg.ext (Cfg.ext hh rfl rfl rfl rfl) rfl
    have hSweep : LayerSweepWorkspaceOn layout pad marker workspaceWidth final :=
      hWorkspace.congr rfl rfl
    have hScratch (j : Fin 8) (hj : 4 ≤ j.val) :
        final.tapes.workTapes (tapes j) = tapeOfList [] ∧
          final.tapes.workTapePos (tapes j) = 0 := by
      have hNe : j ≠ 2 := by
        intro eq
        subst j
        exact (by decide : ¬ (4 ≤ (2 : Fin 8).val)) hj
      obtain ⟨hw, hp⟩ := hKeep (tapes j) (placement.routeOutside j) (tapes.injective.ne hNe)
      exact ⟨hw.trans (hReady.scratch j hj).1, hp.trans (hReady.scratch j hj).2⟩
    refine ⟨⟨he.symm ▸ hRegisters.withState none, hSweep, hScratch⟩, funext fun i => ?_⟩
    by_cases hi : i ∈ Set.range pad
    · obtain ⟨j, rfl⟩ := hi
      exact hReady.sweep.heads_eq hSweep j
    · by_cases hn : i = tapes 2
      · subst i
        exact hOrigin.trans (hReady.registers.routeOrigin 2).symm
      · exact (hKeep i hi hn).2

/-- A live indexed successor has the rank of its encoded state. -/
private theorem LayerSweepRequest.command_resumes_rank_lt (context : LayerSweepRequest)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild] (hN : 0 < N)
    (seed : Fin (Cslib.Code.JustesenFamily.codeLength N 0) → Bool)
    (hSeed : context.seed = List.ofFn seed) (state successor : NextLayerState (Fin N))
    (cmd : LayerControllerCommand) (reply : Option (Option ℕ))
    (hCommand : context.command C hN (some (state.mapIndex Fin.val)) = some cmd)
    (hNext : cmd.nextState reply = some (successor.mapIndex Fin.val)) :
    successor.rank N < state.rank N := by
  have hd := context.command_nextState_rank_lt C hN seed hSeed state cmd hCommand reply
  rw [hNext] at hd
  obtain ⟨mapped, hMapped, hd⟩ := hd
  have he := congrArg (fun st : NextLayerState ℕ => st.rank N) hMapped
  simp only [NextLayerState.rank_mapIndex] at he
  rwa [he]

/-- A native controller loop has a quadratic iteration bound and a common workspace bound
once each handler realizes its indexed successor. A cleared state closes the guard. -/
private theorem nativeLayerControllerLoop_bounds {k m : ℕ} {Q Child : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (bank : LayerReplyTapes k m)
    (tapes : Fin 8 ↪ Fin m) (child : CountingAuxPDA m Bool Bool Child)
    (context : LayerSweepRequest) (C : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel C.orChild] (hN : 0 < N)
    (seed : Fin (Cslib.Code.JustesenFamily.codeLength N 0) → Bool)
    (hs : context.seed = List.ofFn seed) (clock radius : ℕ) :
    let route := layerValueRoute (layerControllerValueTapes tapes)
    let body := nativeLayerControllerStep tm bank tapes child
    let guard := layerSucceededChoice (bank.registers 3)
    let machine := body.repeatWhile guard
    ∀ (cfg : AuxPDA.Cfg m Bool Bool (layerMachineState body) input)
      (valid : AuxPDA.Cfg m Bool Bool (layerMachineState body) input →
        Option (NextLayerState (Fin N)) → Prop),
    (∀ c state, valid c (some state) → LayerControllerEntryReady bank route c
      ⟨context, some (state.mapIndex Fin.val)⟩) →
    (∀ c, valid c none → c.tapes.workTapes (bank.registers 3) = tapeOfList [] ∧
      c.tapes.workTapePos (bank.registers 3) = 0) →
    (∀ c state, valid c state → ∀ i, |c.tapes.workTapePos i| ≤ (radius : ℤ)) →
    (∀ c state, valid c (some state) →
      body.HaltsWithin clock (Loop.enter body c) ∧
        ∀ trace out, body.runBranch (Loop.enter body c) trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    (∀ c state, valid c (some state) → ∀ trace out,
      body.runBranch (Loop.enter body c) trace = some out → out.Halted →
      ∃ command reply next,
        context.command C hN (some (state.mapIndex Fin.val)) = some command ∧
        command.nextState reply = next.map (NextLayerState.mapIndex Fin.val) ∧ valid out next) →
    (∃ state, valid cfg state) →
    machine.HaltsWithin ((N * (N + 3) + (N + 2)) * (clock + 1) + 1) (Loop.check cfg) ∧
      (∀ p : machine.toAuxPDA.RunPath input, p.head = Loop.check cfg →
        p.space ≤ m * (2 * radius + 1)) ∧
      ∀ trace out, machine.runBranch (Loop.check cfg) trace = some out → out.Halted →
        ∃ last, valid last none ∧ out = Loop.finish last := by
  intro route body guard machine cfg valid hReady hStopped hHeads hBody hNext hCfg
  let inv (c : AuxPDA.Cfg m Bool Bool (layerMachineState body) input) := ∃ state, valid c state
  let rank (c : AuxPDA.Cfg m Bool Bool (layerMachineState body) input) :=
    let word := encodedValueOnTape (encSilentOption encNextLayerState)
      (c.tapes.workTapes (bank.registers 3))
    word.join.elim 0 (fun state => state.rank N)
  have hWord (c state) (hv : valid c state) :
      c.tapes.workTapes (bank.registers 3) =
        tapeOfList (encSilentOption encNextLayerState
          (state.map (NextLayerState.mapIndex Fin.val))) := by
    cases state with
    | none => exact (hStopped c hv).1
    | some state => exact (hReady c state hv).packed.words 3
  have hRank (c state) (hv : valid c state) : rank c = state.elim 0 (fun s => s.rank N) := by
    dsimp only [rank]
    rw [hWord c state hv, encodedValueOnTape_eq]
    cases state with
    | none => rfl
    | some s => exact NextLayerState.rank_mapIndex Fin.val s N
  have hActive (c) (hi : inv c) (hg : Loop.test guard c = true) :
      ∃ st, valid c (some st) := by
    obtain ⟨state, hv⟩ := hi
    cases state with
    | some st => exact ⟨st, hv⟩
    | none =>
      have he := layerControllerGuard_of_word (bank.registers 3) c none (hWord c none hv)
        (hStopped c hv).2
      change Loop.test guard c = false at he
      simp [he] at hg
  have hStep (c) (hi : inv c) (hg : Loop.test guard c = true) trace out
      (hr : body.runBranch (Loop.enter body c) trace = some out) (hh : out.Halted) :
      inv out ∧ rank out < rank c := by
    obtain ⟨st, hv⟩ := hActive c hi hg
    obtain ⟨cmd, reply, next, hc, hn, hout⟩ := hNext c st hv trace out hr hh
    refine ⟨⟨next, hout⟩, ?_⟩
    rw [hRank out next hout, hRank c (some st) hv]
    cases next with
    | none => exact st.rank_pos N
    | some successor =>
      exact context.command_resumes_rank_lt C hN seed hs st successor cmd reply hc hn
  refine ⟨?_, ?_, ?_⟩
  · have hTime := Loop.haltsWithin_of_rank body guard inv rank clock (fun c hi hg => by
      obtain ⟨st, hv⟩ := hActive c hi hg
      exact (hBody c st hv).1)
      hStep cfg hCfg
    apply hTime.mono
    obtain ⟨state, hv⟩ := hCfg
    rw [hRank cfg state hv]
    apply Nat.add_le_add_right (Nat.mul_le_mul_right (clock + 1) _)
    cases state with
    | none => exact Nat.zero_le _
    | some st => exact st.rank_le N
  · intro path hPath
    apply machine.space_le_of_runBranch_headRadius path (fun _ => 0) radius
    intro trace out hr i
    rw [hPath] at hr
    have h := Loop.runBranch_workTapePos_of_invariant body guard inv
      (P := fun _ z => |z| ≤ (radius : ℤ))
      (fun c ⟨st, hv⟩ j => hHeads c st hv j)
      (fun c hi hg tr endCfg hEnd j => by
        obtain ⟨st, hv⟩ := hActive c hi hg
        exact (hBody c st hv).2 tr endCfg hEnd j)
      (fun c hi hg tr endCfg hEnd hf => (hStep c hi hg tr endCfg hEnd hf).1) cfg hCfg hr i
    simpa only [sub_zero] using h
  · intro trace out hr hh
    obtain ⟨last, ⟨st, hv⟩, hFalse, he⟩ := Loop.exists_finish_of_runBranch body guard inv
      (fun c hInv hGuard tr next hRun hHalt => (hStep c hInv hGuard tr next hRun hHalt).1)
      hCfg hr hh
    cases st with
    | none => exact ⟨last, hv, he⟩
    | some st =>
      have h := layerControllerGuard_of_word (bank.registers 3) last
        (some (st.mapIndex Fin.val)) (hWord last (some st) hv)
        ((hReady last st hv).packed.origins 3)
      exact Bool.noConfusion (h.symm.trans hFalse)

end LayerControllerIteration

end LayerExecution

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
