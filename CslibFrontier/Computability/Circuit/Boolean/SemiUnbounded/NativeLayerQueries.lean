/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Computability.Machines.AuxPDA.PrefixQuery
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.WorkWord
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.LayerScan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.CodecWordMachines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordMoves
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size

-- The layer controller composes the internal replay visit and reuses its buffered-query bounds.
import all CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.NativeReplay

/-!
# Buffered queries for native layer sweeps

This implementation module provides the stored-prefix machines for selecting a gate, saving
a child replay result, and updating the running layer tally. The sweep works directly with
these machines and their run, clock and work-tape specifications.
-/

-- NativeLayerSweep and NativeEvaluation compose these internal machines through import all.
set_option linter.privateModule false

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

open _root_.Turing _root_.Turing.CountingAuxPDA
open Cslib.BitString

variable {N k : ℕ} {input : List Bool}

open MultiTapeTM in
private theorem embed_workTapes_replace {a b : ℕ} {Symbol Before After : Type}
    {input : List Symbol} (e : Fin a ↪ Fin b) (old : Cfg a Symbol Before input)
    (next : Cfg a Symbol After input)
    (extras : Fin b → ℤ → Option Symbol) (heads : Fin b → ℤ)
    (slot : Fin a) (word : ℤ → Option Symbol)
    (h : next.workTapes = Function.update old.workTapes slot word) :
    (embed e next extras heads).workTapes =
      Function.update (embed e old extras heads).workTapes (e slot) word := by
  funext tape
  by_cases ht : tape ∈ Set.range e
  · obtain ⟨j, rfl⟩ := ht
    rw [embed_workTapes_embed, h]
    by_cases hj : j = slot
    · subst j
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne (e.injective.ne hj),
        embed_workTapes_embed]
  · rw [embed_workTapes_of_notMem_range _ _ _ _ ht, Function.update_of_ne
      (fun he => ht ⟨slot, he.symm⟩), embed_workTapes_of_notMem_range _ _ _ _ ht]

open MultiTapeTM in
/-- Replacing the accumulator word preserves readiness for the same pending gates. -/
private theorem ReplayVisitReady.writeWeight {S : Type} {layout : ReplayVisitLayout k}
    {cfg : AuxPDA.Cfg k Bool Bool S input} {pending : List (Fin N)} {weight : ReplayWeightState}
    (ready : ReplayVisitReady layout cfg pending weight) (next : ReplayWeightState) :
    ReplayVisitReady layout
      { cfg with
        tapes := { cfg.tapes with
          workTapes := Function.update cfg.tapes.workTapes layout.weight
            (tapeOfList (encReplayWeightState next)) } }
      pending next := by
  have hframes := List.nodup_cons.mp layout.registers_nodup
  have hguesses := List.nodup_cons.mp hframes.2
  have hstatuses := List.nodup_cons.mp hguesses.2
  have hf : layout.gate.frame ≠ layout.weight := fun h => hframes.1 (by simp [h])
  have hg : layout.gate.guess ≠ layout.weight := fun h => hguesses.1 (by simp [h])
  have hs : layout.gate.status ≠ layout.weight := by
    simpa only [List.mem_singleton] using hstatuses.1
  obtain ⟨marks, hlen, hmark⟩ := ready.frame_word
  obtain ⟨guess, hguess, hguessWord⟩ := ready.guess_word
  refine ⟨⟨ready.stack_eq, ?_, ready.input_pos, ready.output_nil, ⟨marks, hlen, ?_⟩,
    ready.frame_pos, Function.update_self _ _ _, ready.weight_pos, ready.status_pos⟩,
    ⟨guess, hguess, ?_⟩, ready.guess_pos, ?_, ready.scratch_pos⟩
  · change Function.update cfg.tapes.workTapes layout.weight
      (tapeOfList (encReplayWeightState next)) layout.gate.status
      (cfg.tapes.workTapePos layout.gate.status) = _
    rw [Function.update_of_ne hs]
    exact ready.success
  · exact (Function.update_of_ne hf _ _).trans hmark
  · exact (Function.update_of_ne hg _ _).trans hguessWord
  · intro i hi
    have hne : i ≠ layout.weight := fun h => layout.scratch_separate _ (by simp) (h ▸ hi)
    exact (Function.update_of_ne hne _ _).trans (ready.scratch_blank i hi)

open MultiTapeTM in
private noncomputable def frameReplayQuery {k m : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (framing : Fin 3 ↪ Fin m) :=
  (ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic
    (frameWorkWord.extendTapes framing))).seq (prefixQuery tm query)

open MultiTapeTM in
private theorem frameReplayQuery_actions_length_le_one {k m : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (framing : Fin 3 ↪ Fin m) :
    ∀ cfg : AuxPDA.Cfg m Bool Bool _ input,
      ((frameReplayQuery tm query framing).actions cfg).length ≤ 1 :=
  seq_actions_length_le_one _ _ (ofDeterministic_actions_length_le_one _)
    (prefixQuery_actions_length_le_one _ _)

open MultiTapeTM in
/-- Run a buffered query from its raw register word, preserving the surrounding tapes and
stack. The frame construction and the query both contribute to the work-head bound. -/
private theorem frameReplayQuery_runBranch {k m : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (framing : Fin 3 ↪ Fin m) (hshared : framing 0 = query (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range framing)
    (word answer : List Bool) (clock space : ℕ)
    (hbuffered : ReplayBufferedQuery tm input word answer clock space)
    (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) (stack : List Bool)
    (hblank : ∀ i : Fin (k + 1), cells (query i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (query i.castSucc) = 0) :
    let pre := delimit word
    let raw := embed framing
      ((wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0]) cells heads
    let packed := embed framing
      ((wordsCfgAt input 0 (some ()) ![pre, word, []] []).shift ![1, 0, 0]) cells heads
    let result := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
      (Function.update (fun _ => []) (Fin.last k) answer) [])
    let buffered := embed query result packed.workTapes packed.workTapePos
    let machine := frameReplayQuery tm query framing
    let start := Sequential.start machine (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)
    let done := Sequential.right (First := _) (⟨buffered, stack⟩ : AuxPDA.Cfg m Bool Bool _ input)
    let packing := 6 * word.length + 15
    machine.HaltsWithin (packing + clock) start ∧ done.Halted ∧
      (∃! trace, machine.runBranch start trace = some done) ∧
      ∀ {radius : ℕ}, (∀ i, |raw.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (radius + packing) (max 1 radius + (space + (m - (k + 1 + 1)))) : ℕ) := by
  intro pre raw packed result buffered machine start done packing
  obtain ⟨fuel, hfuel, hclock, _, queryTrace, hquery⟩ :=
    hbuffered query packed.workTapes packed.workTapePos stack
  have hhalt : buffered.Halted := (InputPrefix.config_halted_iff pre _).mpr
    (show (wordsCfg (pre ++ input) (none : Option Q)
      (Function.update (fun _ => []) (Fin.last k) answer) []).Halted from rfl)
  obtain ⟨hframe, htrace, hspace'⟩ := frameWorkWord_prefixQuery_runBranch tm query framing
    hshared hsep word 0 cells heads hblank hhead stack hquery hhalt
  let prep := ofMultiTapeCTM (StackSym := Bool)
    (MultiTapeCTM.ofDeterministic (frameWorkWord.extendTapes framing))
  have hstart : start = Sequential.left (prefixQuery tm query)
      (⟨raw.withState (some prep.q₀), stack⟩ : AuxPDA.Cfg m Bool Bool _ input) := by
    exact Sequential.start_seq prep (prefixQuery tm query) _
  rw [hstart]
  exact ⟨hframe.mono (Nat.add_le_add_left ((hclock.length_le hquery).trans hfuel) packing),
    Option.map_eq_none_iff.mpr hhalt, htrace, fun {_} hr trace out hrun i => by
      obtain ⟨_, _, _, hHeads⟩ := hbuffered.headBound query packed.workTapes packed.workTapePos
        stack hr
      exact hspace' hr hHeads trace out hrun i⟩

open MultiTapeTM in
private def clearedReplayReply {m : ℕ} {S : Type} (answerTape prefixTape : Fin m)
    (c : Cfg m Bool S input) : Cfg m Bool S input :=
  { c with workTapes := fun i =>
      if i ∈ [answerTape, prefixTape] then fun _ => none else c.workTapes i }

open MultiTapeTM in
/-- Clearing the answer and prefix leaves each work tape in the query bank blank. -/
private theorem clearedReplayReply_embed_inputPrefix {k m : ℕ} {S : Type}
    (query : Fin (k + 1 + 1) ↪ Fin m) (pre answer : List Bool) (state : Option S)
    (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) (i : Fin (k + 1)) :
    let result := InputPrefix.config pre (wordsCfg (pre ++ input) state
      (Function.update (fun _ => []) (Fin.last k) answer) [])
    let cfg := embed query result cells heads
    (clearedReplayReply (query (Fin.last k).castSucc) (query (Fin.last (k + 1))) cfg).workTapes
      (query i.castSucc) = fun _ => none := by
  intro result cfg
  change (if query i.castSucc ∈ [query (Fin.last k).castSucc, query (Fin.last (k + 1))]
    then _ else cfg.workTapes (query i.castSucc)) = _
  by_cases hi : i = Fin.last k
  · subst i
    exact ite_eq_left List.mem_cons_self
  · have ha : query i.castSucc ≠ query (Fin.last k).castSucc := fun h =>
      hi (Fin.castSucc_inj.mp (query.injective h))
    have hp : query i.castSucc ≠ query (Fin.last (k + 1)) := fun h =>
      Fin.castSucc_ne_last _ (query.injective h)
    rw [ite_eq_right (by simp [ha, hp])]
    change (embed query result cells heads).workTapes (query i.castSucc) = _
    rw [embed_workTapes_embed]
    simp [result, InputPrefix.config_workTapes, wordsCfg, Function.update_of_ne hi, tapeOfList_nil]

open MultiTapeTM in
/-- Clearing the two temporary words of a framed unary query restores the whole entry
configuration, with its original head coordinates. -/
private theorem clearedFramedQuery_eq {k m : ℕ} {Q : Type}
    (query : Fin (k + 1 + 1) ↪ Fin m) (framing : Fin 3 ↪ Fin m)
    (hshared : framing 0 = query (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range framing)
    (word answer : List Bool)
    (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ)
    (hblank : ∀ i : Fin (k + 1), cells (query i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (query i.castSucc) = 0) :
    let pre := delimit word
    let raw := embed framing
      ((wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0]) cells heads
    let packed := embed framing
      ((wordsCfgAt input 0 (some ()) ![pre, word, []] []).shift ![1, 0, 0]) cells heads
    let result := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
      (Function.update (fun _ => []) (Fin.last k) answer) [])
    let buffered := embed query result packed.workTapes packed.workTapePos
    let cleared := clearedReplayReply (query (Fin.last k).castSucc) (query (Fin.last (k + 1)))
      buffered
    cleared.withState (some ()) = raw := by
  intro pre raw packed result buffered cleared
  let reply := query (Fin.last k).castSucc
  let preTape := query (Fin.last (k + 1))
  have hr : result = _ := InputPrefix.config_wordsCfg (input := input) pre (delimit_ne_nil word)
    (none : Option Q) (Function.update (fun _ => []) (Fin.last k) answer) []
  have hin := congrArg (fun c => c.inputPos) hr
  have hout := congrArg (fun c => c.output) hr
  refine Cfg.ext rfl hin ?_ ?_ hout
  · funext i
    change (if i ∈ [reply, preTape] then fun _ => none else buffered.workTapes i) = raw.workTapes i
    by_cases hi : i ∈ Set.range query
    · obtain ⟨j, rfl⟩ := hi
      cases j using Fin.lastCases with
      | last =>
        change (if preTape ∈ [reply, preTape] then fun _ => none else _) = raw.workTapes preTape
        rw [ite_eq_left (by simp), show preTape = framing 0 from hshared.symm,
          embed_workTapes_embed]
        simp [Cfg.shift, wordsCfgAt, tapeOfList_nil]
      | cast j =>
        rw [embed_workTapes_of_notMem_range _ _ _ _ (hsep j), hblank j]
        exact clearedReplayReply_embed_inputPrefix query pre answer (none : Option Q)
          packed.workTapes packed.workTapePos j
    · have hr' : i ≠ reply := fun he => hi ⟨(Fin.last k).castSucc, he.symm⟩
      have hp' : i ≠ preTape := fun he => hi ⟨Fin.last (k + 1), he.symm⟩
      rw [ite_eq_right (by simp [hr', hp']), embed_workTapes_of_notMem_range _ _ _ _ hi]
      by_cases hj : i ∈ Set.range framing
      · obtain ⟨j, rfl⟩ := hj
        have hj' : j ≠ 0 := fun he => hp' ((congrArg framing he).trans hshared)
        rw [embed_workTapes_embed, embed_workTapes_embed]
        fin_cases j <;> first | rfl | exact (hj' rfl).elim
      · rw [embed_workTapes_of_notMem_range _ _ _ _ hj,
          embed_workTapes_of_notMem_range _ _ _ _ hj]
  · funext i
    change buffered.workTapePos i = raw.workTapePos i
    by_cases hi : i ∈ Set.range query
    · obtain ⟨j, rfl⟩ := hi
      rw [embed_workTapePos_embed, hr]
      cases j using Fin.lastCases with
      | last =>
        rw [← hshared, embed_workTapePos_embed]
        simp [Cfg.shift, wordsCfgAt]
      | cast j =>
        rw [embed_workTapePos_of_notMem_range _ _ _ _ (hsep j), hhead j]
        simp
    · rw [embed_workTapePos_of_notMem_range _ _ _ _ hi]
      rfl

open MultiTapeTM in
/-- Clearing the buffered reply after installing it amounts to leaving the source tape
blank in the installed words. The input-prefix tape lies outside the installer. -/
private theorem clearedReplayReply_embedWords {p m : ℕ} {S T : Type}
    (e : Fin p ↪ Fin m) (source : Fin p) (prefixTape : Fin m) (hsep : prefixTape ∉ Set.range e)
    (cfg : Cfg m Bool T input) (pos : Fin (input.length + 2)) (state : Option S)
    (ws : Fin p → List Bool) (output : List Bool) :
    let background := clearedReplayReply (e source) prefixTape cfg
    clearedReplayReply (e source) prefixTape
      (embed e (wordsCfgAt input pos state ws output) cfg.workTapes cfg.workTapePos) =
      embed e (wordsCfgAt input pos state (Function.update ws source []) output)
        background.workTapes background.workTapePos := by
  intro background
  refine Cfg.ext rfl rfl ?_ rfl rfl
  funext i
  change (if i ∈ [e source, prefixTape] then fun _ => none else
      (embed e (wordsCfgAt input pos state ws output) cfg.workTapes
        cfg.workTapePos).workTapes i) = _
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    rw [embed_workTapes_embed]
    have hp : e j ≠ prefixTape := fun he => hsep ⟨j, he⟩
    by_cases hj : j = source
    · subst j
      rw [ite_eq_left List.mem_cons_self]
      simp [wordsCfgAt]
    · have hn : e j ≠ e source := e.injective.ne hj
      rw [ite_eq_right (by simp [hp, hn]), embed_workTapes_embed]
      simp [wordsCfgAt, Function.update_of_ne hj]
  · rw [embed_workTapes_of_notMem_range _ _ _ _ hi,
      embed_workTapes_of_notMem_range _ _ _ _ hi]
    rfl

private def replayReplyClearClock (answer pre : List Bool) : ℕ :=
  (2 + 3 * (answer.length + 1)) + (2 + 3 * (pre.length + 1)) + 1

open MultiTapeTM in
/-- Erase the buffered answer at zero and the framed request at one, keeping the heads in place. -/
private theorem runsBetween_clearReplayReply {m : ℕ} (reply prefixTape : Fin m)
    (hne : reply ≠ prefixTape) (c : Cfg m Bool Unit input) (answer pre : List Bool)
    (hr : c.workTapes reply = tapeOfList answer)
    (hp : c.workTapes prefixTape = fun z => tapeOfList pre (z - 1))
    (hrPos : c.workTapePos reply = 0) (hpPos : c.workTapePos prefixTape = 1) :
    let cost := replayReplyClearClock answer pre
    RunsBetween (clearWorkTapes Bool [reply, prefixTape]) c
      { c with workTapes := fun i =>
          if i ∈ [reply, prefixTape] then fun _ => none else c.workTapes i }
      cost (m * (cost + 1)) := by
  let words (i : Fin m) := if i = prefixTape then pre else answer
  let origins (i : Fin m) : ℤ := if i = prefixTape then 1 else 0
  have hw (i : Fin m) (hi : i ∈ [reply, prefixTape]) :
      c.workTapes i = fun z => tapeOfList (words i) (z - origins i) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · simpa [words, origins, hne] using hr
    · simpa [words, origins] using hp
  have hh (i : Fin m) (hi : i ∈ [reply, prefixTape]) :
      c.workTapePos i = ((0 : ℕ) : ℤ) + origins i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · simpa [origins, hne] using hrPos
    · simpa [origins] using hpPos
  have hhead : (fun i => if i ∈ [reply, prefixTape] then origins i else c.workTapePos i) =
      c.workTapePos := by
    funext i
    by_cases hi : i ∈ [reply, prefixTape]
    · simpa only [hi, ite_true, Nat.cast_zero, zero_add] using (hh i hi).symm
    · exact ite_eq_right hi
  have hclean := runsBetween_clearWorkTapes [reply, prefixTape] (by simp [hne]) c
    words origins (fun _ => 0) hw hh (fun _ _ => Nat.zero_le _)
  rw [hhead] at hclean
  simpa [words, hne, replayReplyClearClock] using hclean

open MultiTapeTM in
private noncomputable def updateFramedReplayRegister {k m : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (framing copy : Fin 3 ↪ Fin m) :=
  (frameReplayQuery tm query framing).seq
    (ofMultiTapeCTM (MultiTapeCTM.ofDeterministic ((replaceWorkWord copy true).seq
      (clearWorkTapes Bool [copy 1, query (Fin.last (k + 1))]))))

open MultiTapeTM in
private theorem updateFramedReplayRegister_actions_length_le_one {k m : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (framing copy : Fin 3 ↪ Fin m) :
    ∀ cfg : AuxPDA.Cfg m Bool Bool _ input,
      ((updateFramedReplayRegister tm query framing copy).actions cfg).length ≤ 1 :=
  seq_actions_length_le_one _ _ (frameReplayQuery_actions_length_le_one tm query framing)
    (ofDeterministic_actions_length_le_one _)

open MultiTapeTM in
private noncomputable def clearReplayReplyAux {m : ℕ} (answerTape prefixTape : Fin m) :=
  ofMultiTapeCTM (StackSym := Bool)
    (MultiTapeCTM.ofDeterministic (clearWorkTapes Bool [answerTape, prefixTape]))

/-- Viewing the original tapes preserves the bound of one offered transition. -/
private theorem extendTapes_actions_length_le_one {k m : ℕ} {S : Type}
    (machine : CountingAuxPDA k Bool Bool S) (pad : Fin k ↪ Fin m)
    (hDet : ∀ c : AuxPDA.Cfg k Bool Bool S input, (machine.actions c).length ≤ 1)
    (c : AuxPDA.Cfg m Bool Bool S input) : ((machine.extendTapes pad).actions c).length ≤ 1 := by
  simpa only [actions_extendTapes_view, List.length_map] using hDet (c.viewTapes pad)

open MultiTapeTM in
/-- Advance an already embedded tape configuration, leaving the ambient tapes and heads fixed. -/
private theorem runFrom_extendTapes_embed {k m : ℕ} {S : Type}
    (tm : MultiTapeTM k Bool S) (e : Fin k ↪ Fin m) (cfg : Cfg k Bool S input)
    (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) (clock : ℕ) :
    (tm.extendTapes e).runFrom (embed e cfg cells heads) clock =
      embed e (tm.runFrom cfg clock) cells heads := by
  rw [← embedHom_apply tm, runFrom_map, embedHom_apply]

open MultiTapeTM in
/-- A halted tape run gives an all-branches clock and a unique completed auxiliary trace. -/
private theorem deterministicAux_runFrom {m : ℕ} {Q : Type}
    (tm : MultiTapeTM m Bool Q) (start : AuxPDA.Cfg m Bool Bool Q input)
    (data : Cfg m Bool Q input) {clock : ℕ}
    (hRun : tm.runFrom start.tapes clock = data) (hHalt : data.Halted) :
    let machine := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic tm)
    let out : AuxPDA.Cfg m Bool Bool Q input := ⟨data, start.stack⟩
    machine.HaltsWithin clock start ∧
      (∃ trace, machine.runBranch start trace = some out ∧
        ∀ other final, machine.runBranch start other = some final → final.Halted →
          other = trace ∧ final = out) := by
  intro machine out
  have hh : (tm.runFrom start.tapes clock).Halted := hRun.symm ▸ hHalt
  have hTime := (ofMultiTapeCTM_haltsWithin_iff (MultiTapeCTM.ofDeterministic tm)
    clock start.tapes start.stack).mpr
      ((MultiTapeCTM.haltsWithin_ofDeterministic_iff tm _ _).mpr hh)
  obtain ⟨trace, ⟨_, hTrace⟩, _⟩ := existsUnique_runBranch_ofDeterministic tm start clock hh
  rw [hRun] at hTrace
  change machine.runBranch start trace = some out at hTrace
  have hDet := ofDeterministic_actions_length_le_one (input := input) (Stack := Bool) tm
  refine ⟨hTime, trace, hTrace, ?_⟩
  intro other final hr hf
  have he := runBranch_unique_of_actions_length_le_one machine hDet hr hTrace hf hHalt
  exact ⟨he, Option.some.inj ((he ▸ hr).symm.trans hTrace)⟩

open MultiTapeTM in
/-- Start a deterministic auxiliary routine on the given tapes and retain the original stack. -/
private theorem deterministicAux_runBetween {m : ℕ} {Q S : Type}
    (tm : MultiTapeTM m Bool Q) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (data : Cfg m Bool Unit input) {clock space : ℕ}
    (hRun : RunsBetween tm (cfg.tapes.withState (none : Option Unit)) data clock space) :
    let machine := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic tm)
    let start := Sequential.start machine cfg
    let out : AuxPDA.Cfg m Bool Bool Q input := ⟨data.withState none, cfg.stack⟩
    machine.HaltsWithin clock start ∧
      (∃ trace, machine.runBranch start trace = some out ∧
        ∀ other final, machine.runBranch start other = some final → final.Halted →
          other = trace ∧ final = out) := by
  intro machine start out
  obtain ⟨hclock, trace, ⟨_, hTrace⟩, _⟩ :=
    ofDeterministic_runBranch_of_runsBetween tm hRun cfg.stack
  refine ⟨hclock, trace, hTrace, ?_⟩
  intro other final hr hh
  have hdet := ofDeterministic_actions_length_le_one (Stack := Bool) (input := input) tm
  have he := runBranch_unique_of_actions_length_le_one machine hdet hr hTrace hh rfl
  exact ⟨he, Option.some.inj ((he ▸ hr).symm.trans hTrace)⟩

open MultiTapeTM in
private theorem clearReplayReplyAux_runBranch {m : ℕ} {S : Type}
    (reply prefixTape : Fin m) (hne : reply ≠ prefixTape)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (answer pre : List Bool)
    (hr : cfg.tapes.workTapes reply = tapeOfList answer)
    (hp : cfg.tapes.workTapes prefixTape = fun z => tapeOfList pre (z - 1))
    (hrPos : cfg.tapes.workTapePos reply = 0) (hpPos : cfg.tapes.workTapePos prefixTape = 1) :
    let clock := replayReplyClearClock answer pre
    let clear := clearReplayReplyAux reply prefixTape
    let entry := Sequential.start clear cfg
    let finish := ⟨(clearedReplayReply reply prefixTape cfg.tapes).withState none, cfg.stack⟩
    clear.HaltsWithin clock entry ∧ ∃! trace, clear.runBranch entry trace = some finish := by
  intro clock clear entry finish
  have hruns := runsBetween_clearReplayReply reply prefixTape hne
    (cfg.tapes.withState (none : Option Unit)) answer pre hr hp hrPos hpPos
  obtain ⟨hc, trace, hTrace, hUnique⟩ :=
    deterministicAux_runBetween (clearWorkTapes Bool [reply, prefixTape]) cfg _ hruns
  exact ⟨hc, trace, hTrace, fun other ho => (hUnique other finish ho rfl).1⟩

open MultiTapeTM in
/-- The selected prefix tape holds the stored prefix and its head is at the first stored bit. -/
private theorem embed_inputPrefix_prefixTape {k m : ℕ} {Q : Type}
    (query : Fin (k + 1) ↪ Fin m) (pre : List Bool) (hpre : pre ≠ [])
    (state : Option Q) (words : Fin k → List Bool) (output : List Bool)
    (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) :
    let prefixTape := query (Fin.last k)
    let cfg := embed query (InputPrefix.config pre (wordsCfg (pre ++ input) state words output))
      cells heads
    cfg.workTapes prefixTape = (fun z => tapeOfList pre (z - 1)) ∧
      cfg.workTapePos prefixTape = 1 := by
  intro prefixTape cfg
  have h := InputPrefix.config_wordsCfg (input := input) pre hpre state words output
  constructor
  · rw [show cfg.workTapes prefixTape = _ from embed_workTapes_embed query _ _ _ (Fin.last k)]
    simp only [h, Fin.lastCases_last]
  · rw [show cfg.workTapePos prefixTape = _ from embed_workTapePos_embed query _ _ _ (Fin.last k)]
    simp only [h, Fin.lastCases_last]

open MultiTapeTM in
/-- Apply a unary query, write its answer to a retained register, then clear the answer
and input-prefix buffers at their respective origins. -/
private theorem updateFramedReplayRegister_runBranch {k m : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (framing copy : Fin 3 ↪ Fin m)
    (hshared : framing 0 = query (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range framing)
    (hregister : copy 0 ∉ Set.range query) (hsource : copy 1 = query (Fin.last k).castSucc)
    (hscratch : copy 2 = framing 2)
    (word old answer : List Bool) (clock space : ℕ)
    (hquery : ReplayBufferedQuery tm input word answer clock space)
    (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) (stack : List Bool)
    (hblank : ∀ i : Fin (k + 1), cells (query i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (query i.castSucc) = 0) :
    let pre := delimit word
    let raw := embed framing
      ((wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0]) cells heads
    raw.workTapes (copy 0) = tapeOfList old → raw.workTapePos (copy 0) = 0 →
    let machine := updateFramedReplayRegister tm query framing copy
    let start := Sequential.start machine (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)
    let packCost := 6 * word.length + 15
    let commitCost := (2 + 3 * (old.length + 1) + 1) + (3 * answer.length + 10)
    let clearCost := (2 + 3 * (answer.length + 1)) + (2 + 3 * (pre.length + 1)) + 1
    machine.HaltsWithin (packCost + clock + (commitCost + clearCost)) start ∧
      (∃! trace, ∃ out, machine.runBranch start trace = some out ∧ out.Halted ∧
        out.stack = stack ∧ out.tapes.inputPos = 0 ∧ out.tapes.output = [] ∧
        out.tapes.workTapePos = raw.workTapePos ∧
        out.tapes.workTapes = Function.update raw.workTapes (copy 0) (tapeOfList answer)) ∧
      ∀ {r : ℕ}, (∀ i, |raw.workTapePos i| ≤ (r : ℤ)) →
        ∀ indices out, machine.runBranch start indices = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (r + packCost) (max 1 r + (space + (m - (k + 1 + 1)))) +
              (commitCost + clearCost) : ℕ) := by
  intro pre raw hold hopos machine start packCost commitCost clearCost
  let prefixTape := query (Fin.last (k + 1))
  let packed := embed framing
    ((wordsCfgAt input 0 (some ()) ![pre, word, []] []).shift ![1, 0, 0]) cells heads
  let reply := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
    (Function.update (fun _ => []) (Fin.last k) answer) [])
  let buffered := embed query reply packed.workTapes packed.workTapePos
  let read := frameReplayQuery tm query framing
  let c := buffered.withState (none : Option Unit)
  let commit := replaceWorkWord copy true
  let clear := clearWorkTapes Bool [copy 1, prefixTape]
  let tm' := commit.seq clear
  let store := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic tm')
  obtain ⟨hclock, hdone, ⟨before, hbefore, _⟩, hspan⟩ :=
    frameReplayQuery_runBranch tm query framing hshared hsep word answer clock space
      hquery cells heads stack hblank hhead
  have hm : prefixTape ≠ copy 0 := fun he => hregister ⟨_, he⟩
  have hn : copy 1 ≠ prefixTape := fun he =>
    Fin.castSucc_ne_last _ (query.injective (hsource.symm.trans he))
  have hreply := InputPrefix.config_wordsCfg (input := input) pre (delimit_ne_nil word)
    (none : Option Q) (Function.update (fun _ => []) (Fin.last k) answer) []
  have hrestored : (clearedReplayReply (copy 1) prefixTape buffered).withState (some ()) = raw := by
    rw [hsource]
    exact clearedFramedQuery_eq (Q := Q) query framing hshared hsep word answer
      cells heads hblank hhead
  have hnormalHeads : buffered.workTapePos = raw.workTapePos := congrArg Cfg.workTapePos hrestored
  have hUnchanged (i : Fin m) (hi : i ≠ copy 1) (hp : i ≠ prefixTape) :
      buffered.workTapes i = raw.workTapes i := by
    have h := congrArg (fun c => c.workTapes i) hrestored
    change (if i ∈ [copy 1, prefixTape] then fun _ => none else buffered.workTapes i) =
      raw.workTapes i at h
    simpa only [List.mem_cons, List.not_mem_nil, or_false, hi, hp, ite_false] using h
  have hAnswer := replayQuery_outputWord (input := input) (Q := Q)
    query pre answer (delimit_ne_nil word)
    packed.workTapes packed.workTapePos
  have hAnswerHead := replayQuery_outputHead (input := input) (Q := Q)
    query pre (delimit_ne_nil word)
    (Function.update (fun _ => []) (Fin.last k) answer) packed.workTapes packed.workTapePos
  have hword (i : Fin 3) : c.workTapes (copy i) = tapeOfList (![old, answer, []] i) := by
    change buffered.workTapes (copy i) = _
    fin_cases i
    · change buffered.workTapes (copy 0) = _
      exact (hUnchanged _ (copy.injective.ne (by decide)) hm.symm).trans hold
    · change buffered.workTapes (copy 1) = _
      rw [hsource]
      exact hAnswer
    · change buffered.workTapes (copy 2) = _
      have hne : copy 2 ≠ prefixTape := by
        change copy 2 ≠ query (Fin.last (k + 1))
        rw [← hshared, hscratch]
        exact framing.injective.ne (by decide)
      rw [hUnchanged _ (copy.injective.ne (by decide)) hne, hscratch, embed_workTapes_embed]
      simp [Cfg.shift, wordsCfgAt]
  have hpos (i : Fin 3) : c.workTapePos (copy i) = 0 := by
    change buffered.workTapePos (copy i) = 0
    fin_cases i
    · exact congrFun hnormalHeads (copy 0) |>.trans hopos
    · change buffered.workTapePos (copy 1) = 0
      rw [hsource]
      exact hAnswerHead
    · change buffered.workTapePos (copy 2) = 0
      rw [hnormalHeads, hscratch, embed_workTapePos_embed]
      rfl
  obtain ⟨hprefix, hprefixPos⟩ :=
    embed_inputPrefix_prefixTape (input := input) query pre (delimit_ne_nil word) (none : Option Q)
      (Function.update (fun _ => []) (Fin.last k) answer) [] packed.workTapes packed.workTapePos
  let after := { c with workTapes := Function.update c.workTapes (copy 0) (tapeOfList answer) }
  have hclean := runsBetween_clearReplayReply (copy 1) prefixTape hn after answer pre
    (by simpa [after, copy.injective.eq_iff] using hword 1)
    (by
      change Function.update c.workTapes (copy 0) (tapeOfList answer) prefixTape = _
      rw [Function.update_of_ne hm]
      exact hprefix) (hpos 1) hprefixPos
  let finish : Cfg m Bool Unit input := { after with
    workTapes := fun i => if i ∈ [copy 1, prefixTape] then fun _ => none else after.workTapes i }
  have hnormalTapes : finish.workTapes =
      Function.update raw.workTapes (copy 0) (tapeOfList answer) := by
    rw [← hrestored]
    funext i
    change (if i ∈ [copy 1, prefixTape] then fun _ => none
      else Function.update buffered.workTapes (copy 0) (tapeOfList answer) i) =
      Function.update (clearedReplayReply (copy 1) prefixTape buffered).workTapes
        (copy 0) (tapeOfList answer) i
    by_cases hi : i = copy 0
    · subst i
      have hne : copy 0 ≠ copy 1 := copy.injective.ne (by decide)
      rw [ite_eq_right (by simp [hne, hm.symm]), Function.update_self, Function.update_self]
    · simp only [Function.update_of_ne hi, clearedReplayReply]
  have hstore := (runsBetween_replaceWorkWord copy true c old answer hword hpos).seq hclean
  have hstart : start = Sequential.left store (Sequential.start read
      (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)) := by
    exact Sequential.start_seq read store _
  rw [hstart]
  have hdet := frameReplayQuery_actions_length_le_one (input := input) tm query framing
  have hstoreDet := ofDeterministic_actions_length_le_one (input := input) (Stack := Bool) tm'
  let readDone := Sequential.right
    (First := MarkWorkState ⊕ ((Unit × Option Bool × Bool ⊕ RewindState) ⊕ RewindWorkState) ⊕
      MarkWorkState) (⟨buffered, stack⟩ : AuxPDA.Cfg m Bool Bool _ input)
  obtain ⟨hstoreClock, tail, hlive, _⟩ :=
    deterministicAux_runBetween tm' readDone finish hstore
  refine ⟨?_, ?_, ?_⟩
  · exact Sequential.haltsWithin_left_of_deterministic_first read store hdet hclock
      hbefore hdone hstoreClock
  · obtain ⟨_, htrace, hUnique, _⟩ :=
      seq_det_runBranch read store hdet hstoreDet hbefore hdone hlive rfl
    refine ⟨before ++ tail, ⟨_, htrace, rfl, rfl, ?_, ?_, hnormalHeads, hnormalTapes⟩, ?_⟩
    · exact congrArg Cfg.inputPos hreply
    · exact congrArg Cfg.output hreply
    · intro indices ⟨out, hout, hh, _⟩
      exact hUnique indices out hout hh
  · intro r hraw indices out hout
    exact Sequential.abs_workTapePos_le_of_short_second read store hdet hbefore hdone
      (hspan hraw) hstoreClock hout

open MultiTapeTM in
private def packedReplayRegistersAt {m : ℕ} (registers : Fin 4 ↪ Fin m)
    (first second : List Bool) (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) :
    Cfg m Bool Unit input :=
  let origins : Fin 4 → ℤ := ![1, 0, 0, 0]
  embed registers (FreezeInput.atPos 0
    (tapesCfg [] ![[], first, [], second] origins origins [])) cells heads

open MultiTapeTM in
private theorem packedReplayRegistersAt_replaceSecond {m : ℕ} (registers : Fin 4 ↪ Fin m)
    (first old answer : List Bool) (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) :
    packedReplayRegistersAt (input := input) registers first answer cells heads =
      { packedReplayRegistersAt registers first old cells heads with
        workTapes := Function.update
          (packedReplayRegistersAt (input := input) registers first old cells heads).workTapes
          (registers 3) (tapeOfList answer) } := by
  refine Cfg.ext rfl rfl ?_ rfl rfl
  funext i
  dsimp only [packedReplayRegistersAt]
  by_cases hi : i ∈ Set.range registers
  · obtain ⟨j, rfl⟩ := hi
    fin_cases j <;>
      simp [embed_workTapes_embed, registers.injective.eq_iff, FreezeInput.atPos, tapesCfg]
  · have hne : i ≠ registers 3 := fun he => hi ⟨3, he.symm⟩
    rw [Function.update_of_ne hne, embed_workTapes_of_notMem_range _ _ _ _ hi,
      embed_workTapes_of_notMem_range _ _ _ _ hi]

open MultiTapeTM in
private noncomputable def updatePackedReplayRegister {k m : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (registers : Fin 4 ↪ Fin m) (copy : Fin 3 ↪ Fin m) :=
  (advanceNativeReplayWeight tm query registers copy).seq
    (clearReplayReplyAux (copy 1) (query (Fin.last (k + 1))))

private def layerQueryPadding (wordWidth : ℕ) : ℕ := 96 * (wordWidth + 1)

private theorem layerQueryPadding_polynomiallyBounded (factor : ℕ) :
    Cslib.PolynomiallyBounded (fun n => layerQueryPadding (factor * (n.log2 + 1))) :=
  (Cslib.PolynomiallyBounded.const 96).mul
    ((Cslib.polynomiallyBounded_mul_log2_add_one factor).add (Cslib.PolynomiallyBounded.const 1))

open MultiTapeTM in
private def packedLayerUpdateClock (first old answer : List Bool) (clock : ℕ) : ℕ :=
  let word := encProd encBits encBits (first, old)
  let packing := 6 * first.length + 15 +
    ((delimit first).length + 1 + ((delimit first).length + 2))
  let framing := 6 * word.length + 15
  let install := (2 * first.length + 1) + ((0 + 2 + 3 * (old.length + 1) + 1) +
    (3 * answer.length + 10))
  packing + (framing + clock) + install + replayReplyClearClock answer (delimit word)

open MultiTapeTM in
private def packedLayerUpdateRadius (first old answer : List Bool)
    (extra space radius : ℕ) : ℕ :=
  let word := encProd encBits encBits (first, old)
  let packing := 6 * first.length + 15 +
    ((delimit first).length + 1 + ((delimit first).length + 2))
  let framing := 6 * word.length + 15
  let install := (2 * first.length + 1) + ((0 + 2 + 3 * (old.length + 1) + 1) +
    (3 * answer.length + 10))
  max (radius + packing + framing) (max 1 (max radius (delimit first).length) + (space + extra)) +
    install + replayReplyClearClock answer (delimit word)

open MultiTapeTM in
private theorem packedLayerUpdate_bounds (first old answer : List Bool)
    (width clock space extra radius : ℕ)
    (hf : first.length ≤ width) (ho : old.length ≤ width) (ha : answer.length ≤ width) :
    packedLayerUpdateClock first old answer clock ≤ clock + layerQueryPadding width ∧
      packedLayerUpdateRadius first old answer extra space radius ≤
        radius + space + extra + layerQueryPadding width := by
  simp only [packedLayerUpdateClock, packedLayerUpdateRadius, layerQueryPadding,
    replayReplyClearClock, length_delimit, length_encProd, encBits_apply]
  omega

open MultiTapeTM in
/-- Read two retained work words, replace only the second word by the query's answer, and
clear the answer and input-prefix buffers. -/
private theorem updatePackedReplayRegister_runBranch {k m : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (regs : Fin 4 ↪ Fin m) (copy : Fin 3 ↪ Fin m)
    (hshared : regs 0 = query (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range regs)
    (hstate : copy 0 = regs 3) (hsource : copy 1 = query (Fin.last k).castSucc)
    (hscratch : copy 2 = regs 2)
    (first old answer : List Bool) (clock space : ℕ)
    (hbuffered : ReplayBufferedQuery tm input (encProd encBits encBits (first, old)) answer
      clock space)
    (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) (stack : List Bool)
    (hblank : ∀ i : Fin (k + 1), cells (query i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (query i.castSucc) = 0) :
    let raw := packedReplayRegistersAt (input := input) regs first old cells heads
    let done := packedReplayRegistersAt (input := input) regs first answer cells heads
    let machine := updatePackedReplayRegister tm query regs copy
    let start := Sequential.start machine (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)
    machine.HaltsWithin (packedLayerUpdateClock first old answer clock) start ∧
      (∃ trace, machine.runBranch start trace = some ⟨done.withState none, stack⟩ ∧
        ∀ other out, machine.runBranch start other = some out → out.Halted →
          other = trace ∧ out = ⟨done.withState none, stack⟩) ∧
      ∀ {r : ℕ}, (∀ i, |raw.workTapePos i| ≤ (r : ℤ)) →
        (∀ i, |heads i| ≤ (r : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (packedLayerUpdateRadius first old answer (m - (k + 1 + 1)) space r : ℕ) := by
  intro raw done machine start
  let word := encProd encBits encBits (first, old)
  let pre := delimit word
  let packing := 6 * first.length + 15 +
    ((delimit first).length + 1 + ((delimit first).length + 2))
  let framing := 6 * word.length + 15
  let install := (2 * first.length + 1) + ((0 + 2 + 3 * (old.length + 1) + 1) +
    (3 * answer.length + 10))
  let ready := packedPrefixQueryReady (input := input) regs first old cells heads
  let reply := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
    (Function.update (fun _ => []) (Fin.last k) answer) [])
  let buffered := embed query reply ready.workTapes ready.workTapePos
  let read := advanceNativeReplayWeight tm query regs copy
  let prefixTape := query (Fin.last (k + 1))
  let clearTM := clearWorkTapes Bool [copy 1, prefixTape]
  let scrub := clearReplayReplyAux (copy 1) prefixTape
  obtain ⟨fuel, hfuel, hclock, _, queryTrace, hquery⟩ :=
    hbuffered query ready.workTapes ready.workTapePos stack
  obtain ⟨hread, ⟨before, ⟨mid, hbefore, hmh, hstack, hin, hout, ht, hp, _, _⟩, _⟩, hspan⟩ :=
    advanceNativeReplayWeight_runBranch tm query regs copy hshared hsep hstate hsource hscratch
      first old answer cells heads hblank hhead stack hquery
  have hdet : ∀ c : AuxPDA.Cfg m Bool Bool _ input, (read.actions c).length ≤ 1 :=
    seq_actions_length_le_one _ _ (packedPrefixQuery_actions_length_le_one tm query regs)
      (ofDeterministic_actions_length_le_one (commitReplayWeight copy))
  have hd : copy 1 ≠ prefixTape := fun he =>
    Fin.castSucc_ne_last _ (query.injective (hsource.symm.trans he))
  have hn : prefixTape ≠ copy 0 := by
    change query (Fin.last (k + 1)) ≠ copy 0
    rw [← hshared, hstate, regs.injective.ne_iff]
    decide
  have hPrefix := embed_inputPrefix_prefixTape (input := input) query pre (delimit_ne_nil word)
    (none : Option Q) (Function.update (fun _ => []) (Fin.last k) answer) []
    ready.workTapes ready.workTapePos
  have hAnswer := replayQuery_outputWord (input := input) (Q := Q)
    query pre answer (delimit_ne_nil word)
    ready.workTapes ready.workTapePos
  have hAnswerHead := replayQuery_outputHead (input := input) (Q := Q)
    query pre (delimit_ne_nil word)
    (Function.update (fun _ => []) (Fin.last k) answer) ready.workTapes ready.workTapePos
  let c := mid.tapes.withState (none : Option Unit)
  obtain ⟨hclear, after, hafter, _⟩ := clearReplayReplyAux_runBranch (copy 1) prefixTape hd
    mid answer pre
    (by
      rw [ht, Function.update_of_ne (copy.injective.ne (by decide)), hsource]
      exact hAnswer)
    (by rw [ht, Function.update_of_ne hn]; exact hPrefix.1)
    (by
      rw [hp, Function.update_of_ne (copy.injective.ne (by decide)), hsource]
      exact hAnswerHead)
    (by rw [hp, Function.update_of_ne hn]; exact hPrefix.2)
  have hoverlay (i : Fin m) :
      (if i ∈ [copy 1, prefixTape] then fun _ => none else c.workTapes i) = done.workTapes i ∧
      c.workTapePos i = done.workTapePos i := by
    change (if i ∈ [copy 1, prefixTape] then fun _ => none else mid.tapes.workTapes i) = _ ∧
      mid.tapes.workTapePos i = _
    rw [ht, hp]
    dsimp only [done, packedReplayRegistersAt]
    by_cases hq : i ∈ Set.range query
    · obtain ⟨j, rfl⟩ := hq
      have hs : query j ≠ copy 0 := by
        intro he
        cases j using Fin.lastCases with
        | last => exact hn he
        | cast j => exact hsep j ⟨3, hstate.symm.trans he.symm⟩
      rw [Function.update_of_ne hs, Function.update_of_ne hs]
      cases j using Fin.lastCases with
      | last =>
        change (if prefixTape ∈ [copy 1, prefixTape] then fun _ => none else _) = _ ∧ _ = _
        rw [ite_eq_left (by simp)]
        constructor
        · rw [← hshared, embed_workTapes_embed]
          simp [FreezeInput.atPos, tapesCfg]
        · rw [hPrefix.2, ← hshared, embed_workTapePos_embed]
          simp [FreezeInput.atPos, tapesCfg]
      | cast j =>
        rw [embed_workTapes_of_notMem_range _ _ _ _ (hsep j), hblank j,
          embed_workTapePos_of_notMem_range _ _ _ _ (hsep j), hhead j,
          embed_workTapePos_embed, InputPrefix.config_workTapePos]
        refine ⟨?_, rfl⟩
        rw [hsource]
        exact clearedReplayReply_embed_inputPrefix query pre answer (none : Option Q)
          ready.workTapes ready.workTapePos j
    · have hne : i ≠ copy 1 := fun he => hq ⟨(Fin.last k).castSucc, hsource.symm.trans he.symm⟩
      have hnp : i ≠ prefixTape := fun he => hq ⟨Fin.last (k + 1), he.symm⟩
      rw [ite_eq_right (by simp [hne, hnp])]
      by_cases hi : i ∈ Set.range regs
      · obtain ⟨j, rfl⟩ := hi
        obtain ⟨_, _, hblank', hmark, hfirst, hfirstPos⟩ :=
          packedPrefixQueryReady_registers (input := input) regs first old cells heads
        rw [hstate, embed_workTapes_embed (e := regs), embed_workTapePos_embed (e := regs)]
        fin_cases j
        · exact (hnp hshared).elim
        · rw [Function.update_of_ne (regs.injective.ne (by decide)),
            Function.update_of_ne (regs.injective.ne (by decide)),
            embed_workTapes_of_notMem_range _ _ _ _ hq,
            embed_workTapePos_of_notMem_range _ _ _ _ hq]
          change ready.workTapes (regs 1) =
            (fun z => tapeOfList first (z - 0)) ∧
            ready.workTapePos (regs 1) = 0
          simpa only [sub_zero] using And.intro hfirst hfirstPos
        · rw [Function.update_of_ne (regs.injective.ne (by decide)),
            Function.update_of_ne (regs.injective.ne (by decide)),
            embed_workTapes_of_notMem_range _ _ _ _ hq,
            embed_workTapePos_of_notMem_range _ _ _ _ hq]
          change ready.workTapes (regs 2) =
            (fun z => tapeOfList [] (z - 0)) ∧
            ready.workTapePos (regs 2) = 0
          simpa only [sub_zero] using And.intro hblank' hmark
        · change Function.update buffered.workTapes (regs 3) (tapeOfList answer) (regs 3) =
              (fun z => tapeOfList answer (z - 0)) ∧
            Function.update buffered.workTapePos (regs 3) 0 (regs 3) = 0
          simp
      · have hns : i ≠ copy 0 := fun he => hi ⟨3, hstate.symm.trans he.symm⟩
        rw [Function.update_of_ne hns, Function.update_of_ne hns,
          embed_workTapes_of_notMem_range _ _ _ _ hq, embed_workTapePos_of_notMem_range _ _ _ _ hq,
          embed_workTapes_of_notMem_range _ _ _ _ hi, embed_workTapePos_of_notMem_range _ _ _ _ hi]
        exact packedPrefixQueryReady_preserves (input := input) regs first old cells heads hi
  have hfinish : (clearedReplayReply (copy 1) prefixTape c).withState
      (none : Option (ClearWorkTapesState [copy 1, prefixTape])) = done.withState none :=
    Cfg.ext rfl hin (funext fun i => (hoverlay i).1) (funext fun i => (hoverlay i).2) hout
  change scrub.runBranch (Sequential.start scrub mid) after = some
    ⟨(clearedReplayReply (copy 1) prefixTape c).withState none, mid.stack⟩ at hafter
  rw [hfinish, hstack] at hafter
  have hlen := (hclock.length_le hquery).trans hfuel
  have hread' := hread.mono (show packing + (framing + queryTrace.length) + install ≤
    packing + (framing + clock) + install by omega)
  let pack := packedPrefixQuery tm query regs Bool
  let write := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic
    (commitReplayWeight copy))
  let entry := Sequential.left write (⟨raw.withState (some pack.q₀), stack⟩ :
    AuxPDA.Cfg m Bool Bool _ input)
  have hstart : start = Sequential.left scrub entry := by
    rw [show start = Sequential.start (read.seq scrub) (⟨raw, stack⟩ :
      AuxPDA.Cfg m Bool Bool Unit input) from rfl, Sequential.start_seq]
    congr 1
    exact Sequential.start_seq pack write _
  rw [hstart]
  refine ⟨?_, ?_, ?_⟩
  · exact Sequential.haltsWithin_left_of_deterministic_first read scrub hdet hread'
      hbefore hmh hclear
  · obtain ⟨_, full, hUnique, _⟩ := seq_det_runBranch read scrub hdet
      (ofDeterministic_actions_length_le_one clearTM) hbefore hmh hafter rfl
    refine ⟨before ++ after, full, ?_⟩
    intro other out ho hh
    have he := hUnique other out ho hh
    exact ⟨he, Option.some.inj ((he ▸ ho).symm.trans full)⟩
  · intro r hraw houter trace out hrun
    have hready := packedPrefixQueryReady_abs_workTapePos_le (input := input) regs first old
      cells heads houter
    obtain ⟨_, _, _, hQueryHeads⟩ :=
      hbuffered.headBound query ready.workTapes ready.workTapePos stack hready
    apply Sequential.abs_workTapePos_le_of_short_second read scrub hdet hbefore hmh _ hclear hrun
    exact hspan hraw hQueryHeads

private abbrev layerMachineState {q : ℕ} {S : Type} (_ : CountingAuxPDA q Bool Bool S) :=
  S

open MultiTapeTM in
private theorem updatePackedReplayRegister_finite {k m : ℕ} {Q : Type} [Finite Q]
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (regs : Fin 4 ↪ Fin m) (copy : Fin 3 ↪ Fin m) :
    Finite (layerMachineState (updatePackedReplayRegister tm query regs copy)) := by
  dsimp only [updatePackedReplayRegister, advanceNativeReplayWeight, packedPrefixQuery,
    layerMachineState]
  simp only [ite_true]
  infer_instance

open MultiTapeTM in
private theorem updatePackedReplayRegister_deterministic {k m : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (regs : Fin 4 ↪ Fin m) (copy : Fin 3 ↪ Fin m)
    (c : AuxPDA.Cfg m Bool Bool
      (layerMachineState (updatePackedReplayRegister tm query regs copy)) input) :
    ((updatePackedReplayRegister tm query regs copy).actions c).length ≤ 1 :=
  seq_actions_length_le_one _ _
    (seq_actions_length_le_one _ _ (packedPrefixQuery_actions_length_le_one tm query regs)
      (ofDeterministic_actions_length_le_one (commitReplayWeight copy)))
    (ofDeterministic_actions_length_le_one _) c

open MultiTapeTM in
private structure PackedReplayRegistersReady {m : ℕ} {S : Type} (regs : Fin 4 ↪ Fin m)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (first old : List Bool) : Prop where
  inputOrigin : cfg.tapes.inputPos = 0
  outputBlank : cfg.tapes.output = []
  words : ∀ i, cfg.tapes.workTapes (regs i) = tapeOfList (![[], first, [], old] i)
  origins : ∀ i, cfg.tapes.workTapePos (regs i) = ![1, 0, 0, 0] i

open MultiTapeTM in
/-- Run the packed query directly on a live configuration. It updates the second register
in place and retains the first word, the remaining tapes, and the stack. -/
private theorem updatePackedReplayRegister_fromCfg {k m : ℕ} {Q S : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (regs : Fin 4 ↪ Fin m) (copy : Fin 3 ↪ Fin m)
    (hshared : regs 0 = query (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range regs)
    (hstate : copy 0 = regs 3) (hsource : copy 1 = query (Fin.last k).castSucc)
    (hscratch : copy 2 = regs 2)
    (first old answer : List Bool) (clock space : ℕ)
    (hquery : ReplayBufferedQuery tm input (encProd encBits encBits (first, old))
      answer clock space)
    (cfg : AuxPDA.Cfg m Bool Bool S input)
    (hready : PackedReplayRegistersReady regs cfg first old)
    (hblank : ∀ i : Fin (k + 1), cfg.tapes.workTapes (query i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), cfg.tapes.workTapePos (query i.castSucc) = 0) :
    let machine := updatePackedReplayRegister tm query regs copy
    let start := Sequential.start machine cfg
    let data : Cfg m Bool Unit input := { cfg.tapes.withState (none : Option Unit) with
      workTapes := Function.update cfg.tapes.workTapes (regs 3) (tapeOfList answer) }
    let final := ⟨data.withState none, cfg.stack⟩
    machine.HaltsWithin (packedLayerUpdateClock first old answer clock) start ∧
      (∃ trace, machine.runBranch start trace = some final ∧
        ∀ other out, machine.runBranch start other = some out → out.Halted →
          other = trace ∧ out = final) ∧
      ∀ radius : ℕ, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤
            (packedLayerUpdateRadius first old answer (m - (k + 1 + 1)) space radius : ℕ) := by
  intro machine start data final
  let raw := packedReplayRegistersAt (input := input) regs first old
    cfg.tapes.workTapes cfg.tapes.workTapePos
  have hraw : raw = cfg.tapes.withState (none : Option Unit) := by
    let origins : Fin 4 → ℤ := ![1, 0, 0, 0]
    let localCfg := FreezeInput.atPos (input := input) 0
      (tapesCfg [] ![[], first, [], old] origins origins [])
    change embed regs localCfg cfg.tapes.workTapes cfg.tapes.workTapePos = _
    have hw (i : Fin 4) : cfg.tapes.workTapes (regs i) = localCfg.workTapes i := by
      rw [hready.words i]
      fin_cases i <;> funext z <;> simp [localCfg, FreezeInput.atPos, tapesCfg, origins]
    have hp (i : Fin 4) : cfg.tapes.workTapePos (regs i) = localCfg.workTapePos i :=
      hready.origins i
    rw [embed_eq_of_forall_embed regs _ hw hp]
    exact Cfg.ext rfl hready.inputOrigin.symm rfl rfl hready.outputBlank.symm
  have hStart : Sequential.start machine (⟨raw, cfg.stack⟩ : AuxPDA.Cfg m Bool Bool Unit input) =
      start := by rw [hraw]; rfl
  obtain ⟨ht, hTrace, hSpace⟩ := updatePackedReplayRegister_runBranch tm query regs copy
    hshared hsep hstate hsource hscratch first old answer clock space hquery
    cfg.tapes.workTapes cfg.tapes.workTapePos cfg.stack hblank hhead
  rw [packedReplayRegistersAt_replaceSecond regs first old answer] at hTrace
  change machine.HaltsWithin _ (Sequential.start machine
    (⟨raw, cfg.stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)) at ht
  rw [hStart] at ht
  refine ⟨ht, ?_, ?_⟩
  · let rawData := { raw with
      workTapes := Function.update raw.workTapes (regs 3) (tapeOfList answer) }
    let rawFinal : AuxPDA.Cfg m Bool Bool (layerMachineState machine) input :=
      ⟨rawData.withState none, cfg.stack⟩
    have hFinal : rawFinal = final := by
      dsimp only [rawFinal, rawData, final, data]
      rw [hraw]
      rfl
    change ∃ trace, machine.runBranch
      (Sequential.start machine (⟨raw, cfg.stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)) trace =
      some rawFinal ∧ ∀ other out, machine.runBranch (Sequential.start machine
        (⟨raw, cfg.stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)) other = some out →
        out.Halted → other = trace ∧ out = rawFinal at hTrace
    rwa [hStart, hFinal] at hTrace
  · intro radius hcfg trace out hr
    have hrawPos : ∀ i, |raw.workTapePos i| ≤ (radius : ℤ) := by
      rw [hraw]
      exact hcfg
    apply hSpace hrawPos hcfg trace out
    rwa [hStart]

open MultiTapeTM in
/-- A typed packed update has linear overhead in a common register width. -/
private theorem updateEncodedReplayRegister_fromCfg {k m : ℕ} {Q R V O S : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (regs : Fin 4 ↪ Fin m) (copy : Fin 3 ↪ Fin m)
    (hshared : regs 0 = query (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range regs)
    (hstate : copy 0 = regs 3) (hsource : copy 1 = query (Fin.last k).castSucc)
    (hscratch : copy 2 = regs 2)
    (encR : R ↪ List Bool) (encV : V ↪ List Bool) (encO : O ↪ List Bool)
    (p : R × V) (value : O) (clock space width : ℕ)
    (hquery : ReplayBufferedQuery tm input (encProd encR encV p) (encO value) clock space)
    (hword : (encProd encR encV p).length ≤ width) (hanswer : (encO value).length ≤ width)
    (cfg : AuxPDA.Cfg m Bool Bool S input)
    (hready : PackedReplayRegistersReady regs cfg (encR p.1) (encV p.2))
    (hblank : ∀ i : Fin (k + 1), cfg.tapes.workTapes (query i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), cfg.tapes.workTapePos (query i.castSucc) = 0) :
    let machine := updatePackedReplayRegister tm query regs copy
    let start := Sequential.start machine cfg
    let data : Cfg m Bool Unit input := { cfg.tapes.withState (none : Option Unit) with
      workTapes := Function.update cfg.tapes.workTapes (regs 3) (tapeOfList (encO value)) }
    let final := ⟨data.withState none, cfg.stack⟩
    machine.HaltsWithin (clock + layerQueryPadding width) start ∧
      (∃ trace, machine.runBranch start trace = some final ∧
        ∀ other out, machine.runBranch start other = some out → out.Halted →
          other = trace ∧ out = final) ∧
      ∀ radius : ℕ, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤
            (radius + space + (m - (k + 1 + 1)) + layerQueryPadding width : ℕ) := by
  intro machine start data final
  have hlength : 2 * (encR p.1).length + 1 + (encV p.2).length ≤ width := by
    simpa only [length_encProd] using hword
  have hf : (encR p.1).length ≤ width := by omega
  have ho : (encV p.2).length ≤ width := by omega
  have bounds (radius : ℕ) := packedLayerUpdate_bounds (encR p.1) (encV p.2) (encO value)
    width clock space (m - (k + 1 + 1)) radius hf ho hanswer
  obtain ⟨hTime, hTrace, hSpace⟩ := updatePackedReplayRegister_fromCfg tm query regs copy
    hshared hsep hstate hsource hscratch (encR p.1) (encV p.2) (encO value) clock space
    hquery cfg hready hblank hhead
  refine ⟨hTime.mono (bounds 0).1, hTrace, ?_⟩
  intro radius hcfg trace out hr i
  exact (hSpace radius hcfg trace out hr i).trans (Int.ofNat_le.mpr (bounds radius).2)

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem exists_replayRegisterQuery {R O A : Type}
    {encR : R ↪ List Bool} {encO : O ↪ List Bool} {f : R → O}
    (encA : A ↪ List Bool) (factor : ℕ)
    (h : ComputableInSpace f encR encO (fun r => (encR r).length)) :
    ∃ (d : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (d + 1) Bool Q) (B D W : ℕ),
      ∀ (r : R) a, (encR r).length ≤ factor * ((encA a).length.log2 + 1) →
        ReplayBufferedQuery tm (encA a) (encR r) (encO (f r))
          (B * ((encA a).length + 1) ^ D) (W * ((encA a).length.log2 + 1)) := by
  let live (p : R × A) := (encR p.1).length ≤ factor * ((encA p.2).length.log2 + 1)
  have hctx := replayQueryBudget_covers encR encA
  have hf := budget_comp_linear h (budget_registers hctx)
  obtain ⟨k, Q, hQ, tm, B, D, W, hrun⟩ :=
    exists_replayBufferedQuery_of_inSpace live factor hf hctx (fun _ hp => hp)
  exact ⟨k, Q, hQ, tm, B, D, W, fun r a hl => @hrun (r, a) hl⟩

/-- Each gate replays the same seed from total zero. -/
private def ReplayWeightState.resetTotal (w : ReplayWeightState) : ReplayWeightState :=
  { w with total := 0 }

open MultiTapeTM in
private theorem ReplayWeightState.resetTotal_length_le (w : ReplayWeightState) :
    (encReplayWeightState w.resetTotal).length ≤ (encReplayWeightState w).length := by
  change (delimit w.seed ++ encNat 0).length ≤ (delimit w.seed ++ encNat w.total).length
  simpa only [List.length_append, encNat_apply, ← Nat.size_eq_bits_len] using
    Nat.add_le_add_left (Nat.size_le_size (Nat.zero_le w.total)) (delimit w.seed).length

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem replayWeightReset_inSpace :
    ComputableInSpace ReplayWeightState.resetTotal encReplayWeightState encReplayWeightState
      (fun w => (encReplayWeightState w).length) := by
  have hw := budget_id (enc := encReplayWeightState) (.refl _)
  exact encReplayWeightState_mk_budget (encReplayWeightState_seed_budget hw) (budget_const 0)

open MultiTapeTM in
/-- Reset the total directly from the saved word, preserving the chosen seed. -/
private theorem exists_replayWeightResetQuery {A : Type} (encA : A ↪ List Bool) (factor : ℕ) :
    ∃ (d : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (d + 1) Bool Q) (B D W : ℕ),
      ∀ (w : ReplayWeightState) a,
        (encReplayWeightState w).length ≤ factor * ((encA a).length.log2 + 1) →
        ReplayBufferedQuery tm (encA a) (encReplayWeightState w) (encReplayWeightState w.resetTotal)
          (B * ((encA a).length + 1) ^ D) (W * ((encA a).length.log2 + 1)) :=
  exists_replayRegisterQuery encA factor replayWeightReset_inSpace

open MultiTapeTM in
/-- The framed count and total followed by the optional distinguished weight. -/
private enc_structure encNativeLayerTally : LayerScanTally where
  count : encNat,
  total : encNat,
  targetWeight : (encSilentOption encNat)

/-- Registers shared by the cursor query, both advance phases and the final tally. -/
private structure LayerScanRegisters where
  /-- The gate count, and the first cursor value past the scan. -/
  limit : ℕ
  /-- The current position in the indexed circuit. -/
  cursor : ℕ
  /-- The layer selected by the caller. -/
  layer : ℕ
  /-- The numeric ID whose weight the caller requests. -/
  target : ℕ
  /-- The counts and distinguished result accumulated so far. -/
  tally : LayerScanTally

open MultiTapeTM in
/-- Four framed binary registers followed by the running tally. -/
private enc_structure encLayerScanRegisters : LayerScanRegisters where
  limit : encNat, cursor : encNat, layer : encNat, target : encNat, tally : encNativeLayerTally

private def LayerScanRegisters.skip (r : LayerScanRegisters) : LayerScanRegisters :=
  { r with cursor := r.cursor + 1 }

private def LayerScanRegisters.record (r : LayerScanRegisters) (weight : ℕ) : LayerScanRegisters :=
  { r.skip with tally := r.tally.record weight (decide (r.cursor = r.target)) }

private theorem LayerScanRegisters.record_injective (r : LayerScanRegisters) :
    Function.Injective r.record := by
  intro first second h
  exact Nat.add_left_cancel (congrArg (fun registers => registers.tally.total) h)

private theorem LayerScanRegisters.record_ne_skip (r : LayerScanRegisters) (weight : ℕ) :
    r.record weight ≠ r.skip := by
  intro h
  exact Nat.succ_ne_self _ (congrArg (fun registers => registers.tally.count) h)

/-- The counters charge only processed gates and each selected tree weighs at most `bound`. -/
private structure LayerScanRegisters.Bounded (r : LayerScanRegisters) (bound : ℕ) : Prop where
  cursor_le : r.cursor ≤ r.limit
  count_le : r.tally.count ≤ r.cursor
  total_le : r.tally.total ≤ r.cursor * bound
  weight_le : ∀ weight ∈ r.tally.targetWeight, weight ≤ bound

private theorem LayerScanRegisters.Bounded.skip {r : LayerScanRegisters} {bound : ℕ}
    (h : r.Bounded bound) (hlive : r.cursor < r.limit) : r.skip.Bounded bound :=
  ⟨Nat.succ_le_of_lt hlive, h.count_le.trans (Nat.le_succ _),
    h.total_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), h.weight_le⟩

private theorem LayerScanRegisters.Bounded.record {r : LayerScanRegisters} {bound weight : ℕ}
    (h : r.Bounded bound) (hlive : r.cursor < r.limit) (hw : weight ≤ bound) :
    (r.record weight).Bounded bound := by
  refine ⟨Nat.succ_le_of_lt hlive, Nat.succ_le_succ h.count_le, ?_, ?_⟩
  · exact (Nat.add_le_add h.total_le hw).trans_eq (Nat.succ_mul _ _).symm
  · intro out hout
    by_cases he : r.cursor = r.target
    · have hoe : weight = out := by
        simpa [LayerScanRegisters.record, LayerScanTally.record, he] using hout
      exact hoe ▸ hw
    · apply h.weight_le out
      simpa [LayerScanRegisters.record, LayerScanTally.record, he] using hout


open MultiTapeTM in
private theorem LayerScanRegisters.Bounded.length_le {r : LayerScanRegisters} {bound : ℕ}
    (h : r.Bounded bound) :
    (encLayerScanRegisters r).length ≤ 6 * r.limit.size + 2 * r.layer.size + 2 * r.target.size +
      2 * (r.limit * bound).size + bound.size + 7 := by
  have hcursor := Nat.size_le_size h.cursor_le
  have hcount := Nat.size_le_size (h.count_le.trans h.cursor_le)
  have htotal := Nat.size_le_size (h.total_le.trans (Nat.mul_le_mul_right bound h.cursor_le))
  have htarget : (encSilentOption encNat r.tally.targetWeight).length ≤ bound.size + 1 := by
    cases he : r.tally.targetWeight with
    | none => simp [encSilentOption_none]
    | some weight =>
      rw [encSilentOption_some, List.length_cons, length_encNat_eq_size]
      exact Nat.succ_le_succ (Nat.size_le_size (h.weight_le weight (by simp [he])))
  change (encProd encNat (encProd encNat (encProd encNat (encProd encNat
    (encProd encNat (encProd encNat (encSilentOption encNat))))))
    (r.limit, r.cursor, r.layer, r.target,
      r.tally.count, r.tally.total, r.tally.targetWeight)).length ≤ _
  simp only [length_encProd, length_encNat_eq_size]
  omega

open MultiTapeTM in
/-- The framed seed/total word left by replay, followed by the live scan registers. -/
private abbrev encLayerScanRecord :=
  encProd encReplayWeightState encLayerScanRegisters

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem layerSkip_inSpace :
    ComputableInSpace LayerScanRegisters.skip encLayerScanRegisters encLayerScanRegisters
      (fun r => (encLayerScanRegisters r).length) := by
  have hr := budget_id (enc := encLayerScanRegisters) (.refl _)
  exact encLayerScanRegisters_mk_budget (encLayerScanRegisters_limit_budget hr)
    (budget_natSucc (encLayerScanRegisters_cursor_budget hr))
    (encLayerScanRegisters_layer_budget hr) (encLayerScanRegisters_target_budget hr)
    (encLayerScanRegisters_tally_budget hr)

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem layerRecord_inSpace :
    ComputableInSpace (fun p : ReplayWeightState × LayerScanRegisters => p.2.record p.1.total)
      encLayerScanRecord encLayerScanRegisters (fun p => (encLayerScanRecord p).length) := by
  have hr := snd encReplayWeightState encLayerScanRegisters
  have hc := encLayerScanRegisters_cursor_budget hr
  have ht := encLayerScanRegisters_target_budget hr
  have hsum := encLayerScanRegisters_tally_budget hr
  have hw := encReplayWeightState_total_budget (fst encReplayWeightState encLayerScanRegisters)
  have hnew := encNativeLayerTally_mk_budget
    (budget_natSucc (encNativeLayerTally_count_budget hsum))
    (budget_natAdd (encNativeLayerTally_total_budget hsum) hw)
    (budget_ite (budget_natEq hc ht) (budget_optionSome hw)
      (encNativeLayerTally_targetWeight_budget hsum))
  have hupdate := encLayerScanRegisters_mk_budget (encLayerScanRegisters_limit_budget hr)
    (budget_natSucc hc) (encLayerScanRegisters_layer_budget hr) ht hnew
  exact hupdate

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem layerMore_inSpace :
    ComputableInSpace (fun r : LayerScanRegisters => decide (r.cursor < r.limit))
      encLayerScanRegisters encBool (fun r => (encLayerScanRegisters r).length) := by
  have hr := budget_id (enc := encLayerScanRegisters) (.refl _)
  exact budget_natLt (encLayerScanRegisters_cursor_budget hr)
    (encLayerScanRegisters_limit_budget hr)

open MultiTapeTM in
/-- The native guard bit depends on whether any indexed gates remain in the sweep. -/
private theorem exists_layerMoreQuery {A : Type} (encA : A ↪ List Bool) (factor : ℕ) :
    ∃ (d : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (d + 1) Bool Q) (B D W : ℕ),
      ∀ (r : LayerScanRegisters) a,
        (encLayerScanRegisters r).length ≤ factor * ((encA a).length.log2 + 1) →
        ReplayBufferedQuery tm (encA a) (encLayerScanRegisters r)
          (encBool (decide (r.cursor < r.limit)))
          (B * ((encA a).length + 1) ^ D) (W * ((encA a).length.log2 + 1)) :=
  exists_replayRegisterQuery encA factor layerMore_inSpace

open MultiTapeTM in
/-- The skip query advances the same encoded cursor that the gate query reads. -/
private theorem exists_layerSkipQuery {A : Type} (encA : A ↪ List Bool) (factor : ℕ) :
    ∃ (d : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (d + 1) Bool Q) (B D W : ℕ),
      ∀ (r : LayerScanRegisters) a,
        (encLayerScanRegisters r).length ≤ factor * ((encA a).length.log2 + 1) →
        ReplayBufferedQuery tm (encA a) (encLayerScanRegisters r) (encLayerScanRegisters r.skip)
          (B * ((encA a).length + 1) ^ D) (W * ((encA a).length.log2 + 1)) :=
  exists_replayRegisterQuery encA factor layerSkip_inSpace

/-- The register, framing mark, input prefix, and answer have fixed locations.
A query's temporary tapes use the bank after those four registers. -/
private def layerQueryLayout (base capacity k : ℕ) (h : k ≤ capacity) :
    Fin (k + 1 + 1) ↪ Fin (base + 4 + capacity) where
  toFun := Fin.lastCases ⟨base + 2, by omega⟩
    (Fin.lastCases ⟨base + 3, by omega⟩ fun i => ⟨base + 4 + i.val, by have := i.isLt; omega⟩)
  inj' := by
    intro i j h
    have he := congrArg Fin.val h
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => rfl
      | cast j =>
        cases j using Fin.lastCases <;>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at he <;> omega
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        cases i using Fin.lastCases <;>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at he <;> omega
      | cast j =>
        congr 1
        cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at he
        · rfl
        · omega
        · omega
        · exact congrArg Fin.castSucc (Fin.ext (Nat.add_left_cancel he))

private theorem layerQueryLayout_prefix_val (base capacity k : ℕ) (h : k ≤ capacity) :
    (layerQueryLayout base capacity k h (Fin.last (k + 1))).val = base + 2 := by
  change ((layerQueryLayout base capacity k h).toFun (Fin.last (k + 1))).val = _
  dsimp only [layerQueryLayout]
  rw [Fin.lastCases_last]

private theorem layerQueryLayout_answer_val (base capacity k : ℕ) (h : k ≤ capacity) :
    (layerQueryLayout base capacity k h (Fin.last k).castSucc).val = base + 3 := by
  change ((layerQueryLayout base capacity k h).toFun (Fin.last k).castSucc).val = _
  dsimp only [layerQueryLayout]
  rw [Fin.lastCases_castSucc, Fin.lastCases_last]

private theorem layerQueryLayout_val_ge (base capacity k : ℕ) (h : k ≤ capacity)
    (i : Fin (k + 1)) : base + 3 ≤ (layerQueryLayout base capacity k h i.castSucc).val := by
  change base + 3 ≤ ((layerQueryLayout base capacity k h).toFun i.castSucc).val
  dsimp only [layerQueryLayout]
  cases i using Fin.lastCases with
  | last => simp
  | cast j =>
    simp only [Fin.lastCases_castSucc]
    exact Nat.le_add_right_of_le (Nat.le_succ _)

/-- A unary callback can update any retained register, including the layer cursor at
the last retained tape. The prefix, buffer, and framing mark have fixed locations. -/
private def layerRegisterFrameLayout (base capacity : ℕ) (register : Fin (base + 1)) :
    Fin 3 ↪ Fin (base + 4 + capacity) :=
  ⟨![⟨base + 2, by omega⟩, ⟨register.val, by have := register.isLt; omega⟩,
    ⟨base + 1, by omega⟩], by
    intro i j he
    have hv := congrArg Fin.val he
    have h := register.isLt
    have h1 : register.val ≠ base + 1 := by omega
    have h2 : register.val ≠ base + 2 := by omega
    fin_cases i <;> fin_cases j <;> first | rfl | exact (by simp [h1, h2, h1.symm, h2.symm] at hv)⟩

private def layerRegisterStoreLayout (base capacity : ℕ) (register : Fin (base + 1)) :
    Fin 3 ↪ Fin (base + 4 + capacity) :=
  ⟨![⟨register.val, by have := register.isLt; omega⟩, ⟨base + 3, by omega⟩,
    ⟨base + 1, by omega⟩], by
    intro i j he
    have hv := congrArg Fin.val he
    have h := register.isLt
    have h1 : register.val ≠ base + 1 := by omega
    have h3 : register.val ≠ base + 3 := by omega
    fin_cases i <;> fin_cases j <;> first | rfl | exact (by simp [h1, h3, h1.symm, h3.symm] at hv)⟩

private abbrev layerFrameLayout (base capacity : ℕ) :=
  layerRegisterFrameLayout base capacity (Fin.last base)

private abbrev layerStoreLayout (base capacity : ℕ) :=
  layerRegisterStoreLayout base capacity (Fin.last base)

private theorem layerQueryLayout_target_outside (base capacity k : ℕ) (h : k ≤ capacity)
    (register : Fin (base + 1)) :
    layerRegisterStoreLayout base capacity register 0 ∉
      Set.range (layerQueryLayout base capacity k h) := by
  rintro ⟨j, he⟩
  have hv := congrArg Fin.val he
  change (layerQueryLayout base capacity k h j).val = register.val at hv
  have hlt := register.isLt
  cases j using Fin.lastCases with
  | last => rw [layerQueryLayout_prefix_val] at hv; omega
  | cast j => have hge := layerQueryLayout_val_ge base capacity k h j; omega

private theorem layerQueryLayout_separate (base capacity k : ℕ) (h : k ≤ capacity)
    (register : Fin (base + 1)) (i : Fin (k + 1)) :
    layerQueryLayout base capacity k h i.castSucc ∉
      Set.range (layerRegisterFrameLayout base capacity register) := by
  rintro ⟨j, he⟩
  have hv := congrArg Fin.val he.symm
  change ((layerQueryLayout base capacity k h).toFun i.castSucc).val =
    ((layerRegisterFrameLayout base capacity register).toFun j).val at hv
  have hreg := register.isLt
  dsimp only [layerQueryLayout, layerRegisterFrameLayout] at hv
  cases i using Fin.lastCases <;> fin_cases j <;> simp at hv <;> omega

open MultiTapeTM in
private noncomputable def updateNativeLayerRegister {base capacity k : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) (register : Fin (base + 1)) :=
  updateFramedReplayRegister tm (layerQueryLayout base capacity k h)
    (layerRegisterFrameLayout base capacity register)
    (layerRegisterStoreLayout base capacity register)

open MultiTapeTM in
private noncomputable def skipNativeLayerSlot {base capacity k : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) :=
  updateNativeLayerRegister tm h (Fin.last base)

open MultiTapeTM in
/-- Run the shared register update from live tapes with the bank at its entry origins. -/
private theorem updateFramedReplayRegister_fromCfg {m k : ℕ} {Q S : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (framing copy : Fin 3 ↪ Fin m)
    (hshared : framing 0 = query (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range framing)
    (hregister : copy 0 ∉ Set.range query) (hsource : copy 1 = query (Fin.last k).castSucc)
    (hscratch : copy 2 = framing 2)
    (word old answer : List Bool) (clock space : ℕ)
    (hquery : ReplayBufferedQuery tm input word answer clock space)
    (cfg : AuxPDA.Cfg m Bool Bool S input)
    (hin : cfg.tapes.inputPos = 0) (hout : cfg.tapes.output = [])
    (hwords : ∀ i : Fin 3, cfg.tapes.workTapes (framing i) =
      fun z => tapeOfList (![[], word, []] i) (z - (![1, 0, 0] i : ℤ)))
    (hpos : ∀ i : Fin 3, cfg.tapes.workTapePos (framing i) = ![1, 0, 0] i)
    (hold : cfg.tapes.workTapes (copy 0) = tapeOfList old)
    (holdPos : cfg.tapes.workTapePos (copy 0) = 0)
    (hblank : ∀ i : Fin (k + 1), cfg.tapes.workTapes (query i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), cfg.tapes.workTapePos (query i.castSucc) = 0) :
    let machine := updateFramedReplayRegister tm query framing copy
    let start := Sequential.start machine cfg
    let data := { cfg.tapes with
      workTapes := Function.update cfg.tapes.workTapes (copy 0) (tapeOfList answer) }
    let done := ⟨data.withState none, cfg.stack⟩
    let pack := 6 * word.length + 15
    let store := (2 + 3 * (old.length + 1) + 1) + (3 * answer.length + 10)
    let clear := replayReplyClearClock answer (delimit word)
    machine.HaltsWithin (pack + clock + (store + clear)) start ∧
      (∃! trace, machine.runBranch start trace = some done) ∧
      ∀ {radius : ℕ}, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ indices out, machine.runBranch start indices = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (radius + pack)
              (max 1 radius + (space + (m - (k + 1 + 1)))) +
              (store + clear) : ℕ) := by
  intro machine start data done pack store clear
  let raw := (wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0]
  let initial := embed framing raw cfg.tapes.workTapes cfg.tapes.workTapePos
  have hraw : initial = cfg.tapes.withState (some ()) := by
    dsimp only [initial]
    have hp (i : Fin 3) : cfg.tapes.workTapePos (framing i) = raw.workTapePos i := by
      simpa [raw, Cfg.shift, wordsCfgAt] using hpos i
    rw [embed_eq_of_forall_embed framing raw (fun i => hwords i) hp]
    exact Cfg.ext rfl hin.symm rfl rfl hout.symm
  have hw : initial.workTapes (copy 0) = tapeOfList old := by
    rw [hraw]
    exact hold
  have hp : initial.workTapePos (copy 0) = 0 := by
    rw [hraw]
    exact holdPos
  obtain ⟨hc, hrun, hs⟩ := updateFramedReplayRegister_runBranch tm query framing copy
    hshared hsep hregister hsource hscratch word old answer clock space hquery
    cfg.tapes.workTapes cfg.tapes.workTapePos cfg.stack hblank hhead hw hp
  have hstart : Sequential.start machine
      (⟨initial, cfg.stack⟩ : AuxPDA.Cfg _ Bool Bool Unit input) = start := by
    rw [hraw]
    rfl
  change machine.HaltsWithin _ (Sequential.start machine
    (⟨initial, cfg.stack⟩ : AuxPDA.Cfg _ Bool Bool Unit input)) at hc
  rw [hstart] at hc
  refine ⟨hc, ?_, ?_⟩
  · apply (existsUnique_congr (fun trace => ?_)).mp hrun
    change (∃ out, machine.runBranch (Sequential.start machine
      (⟨initial, cfg.stack⟩ : AuxPDA.Cfg _ Bool Bool Unit input)) trace = some out ∧
      out.Halted ∧ out.stack = cfg.stack ∧ out.tapes.inputPos = 0 ∧ out.tapes.output = [] ∧
      out.tapes.workTapePos = initial.workTapePos ∧
      out.tapes.workTapes = Function.update initial.workTapes (copy 0) (tapeOfList answer)) ↔ _
    rw [hstart, hraw]
    constructor
    · rintro ⟨out, hr, hh, hstack, hi, ho, hp, hw⟩
      have he : out = done := AuxPDA.Cfg.ext
        (Cfg.ext hh (hi.trans hin.symm) hw hp (ho.trans hout.symm)) hstack
      exact he ▸ hr
    · intro hr
      exact ⟨done, hr, rfl, rfl, hin, hout, rfl, rfl⟩
  · intro radius hrad indices out hr
    have hinit : ∀ i, |initial.workTapePos i| ≤ (radius : ℤ) := by
      rw [hraw]
      exact hrad
    exact hs hinit indices out (hstart.symm ▸ hr)

open MultiTapeTM in
private noncomputable def resetNativeLayerReplayWeight {base capacity k : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) (weight : Fin base) :=
  updateNativeLayerRegister tm h weight.castSucc

open MultiTapeTM in
/-- The weight reset changes the total on the retained replay tape, without changing
the prepared root or any other part of the live replay configuration. -/
private theorem resetNativeLayerReplayWeight_runBranch
    {core base capacity k count : ℕ} {Q S : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity)
    (kept : Fin core ↪ Fin base) (layout : ReplayVisitLayout core)
    (cfg : AuxPDA.Cfg core Bool Bool S input) (weight : ReplayWeightState)
    (hready : ReplayVisitReady layout cfg ([] : List (Fin count)) weight)
    (cells : Fin (base + 4 + capacity) → ℤ → Option Bool)
    (heads : Fin (base + 4 + capacity) → ℤ)
    (hblank : ∀ i : Fin (k + 1), cells (layerQueryLayout base capacity k h i.castSucc) =
      fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (layerQueryLayout base capacity k h i.castSucc) = 0)
    (hclear : ∀ i : Fin 3, i ≠ 1 → cells (layerFrameLayout base capacity i) = fun _ => none)
    (hpos : ∀ i : Fin 3, i ≠ 1 → heads (layerFrameLayout base capacity i) = ![1, 0, 0] i)
    (clock space : ℕ)
    (hquery : ReplayBufferedQuery tm input (encReplayWeightState weight)
      (encReplayWeightState weight.resetTotal) clock space) :
    let lift : Fin core ↪ Fin (base + 4 + capacity) := kept.trans (Fin.castLEEmb (by omega))
    let before := cfg.embedTapes lift cells heads
    let next := { cfg with
      tapes := { cfg.tapes with
        workTapes := Function.update cfg.tapes.workTapes layout.weight
          (tapeOfList (encReplayWeightState weight.resetTotal)) } }
    let after := next.embedTapes lift cells heads
    let machine := resetNativeLayerReplayWeight tm h (kept layout.weight)
    let start := Sequential.start machine before
    let word := encReplayWeightState weight
    let answer := encReplayWeightState weight.resetTotal
    let pack := 6 * word.length + 15
    let store := (2 + 3 * (word.length + 1) + 1) + (3 * answer.length + 10)
    let clear := replayReplyClearClock answer (delimit word)
    ReplayVisitReady layout next ([] : List (Fin count)) weight.resetTotal ∧
      machine.HaltsWithin (pack + clock + (store + clear)) start ∧
      (∃! trace, machine.runBranch start trace = some ⟨after.tapes.withState none, after.stack⟩) ∧
      ∀ {radius : ℕ}, (∀ i, |before.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (radius + pack)
              (max 1 radius + (space + (base + 4 + capacity - (k + 1 + 1)))) +
              (store + clear) : ℕ) := by
  intro lift before next after machine start word answer pack store clear
  let reg := (kept layout.weight).castSucc
  let framing := layerRegisterFrameLayout base capacity reg
  let query := layerQueryLayout base capacity k h
  let copy := layerRegisterStoreLayout base capacity reg
  have houtside (i : Fin (base + 4 + capacity)) (hi : base ≤ i.val) : i ∉ Set.range lift := by
    rintro ⟨j, rfl⟩
    exact (Nat.not_le_of_lt (kept j).isLt) hi
  have hqueryTape (i : Fin (k + 1)) : query i.castSucc ∉ Set.range lift :=
    houtside _ ((Nat.le_add_right base 3).trans (layerQueryLayout_val_ge base capacity k h i))
  have hblank' (i : Fin (k + 1)) : before.tapes.workTapes (query i.castSucc) = fun _ => none :=
    (embed_workTapes_of_notMem_range _ _ _ _ (hqueryTape i)).trans (hblank i)
  have hhead' (i : Fin (k + 1)) : before.tapes.workTapePos (query i.castSucc) = 0 :=
    (embed_workTapePos_of_notMem_range _ _ _ _ (hqueryTape i)).trans (hhead i)
  have hframe : framing 1 = lift layout.weight := rfl
  have hprefix : framing 0 = layerFrameLayout base capacity 0 := rfl
  have hmark : framing 2 = layerFrameLayout base capacity 2 := rfl
  have hframe0 : framing 0 ∉ Set.range lift := houtside _ (by change base ≤ base + 2; omega)
  have hframe2 : framing 2 ∉ Set.range lift := houtside _ (by change base ≤ base + 1; omega)
  have hw (i : Fin 3) : before.tapes.workTapes (framing i) =
      fun z => tapeOfList (![[], word, []] i) (z - (![1, 0, 0] i : ℤ)) := by
    change (embed lift cfg.tapes cells heads).workTapes (framing i) = _
    fin_cases i
    · change (embed lift cfg.tapes cells heads).workTapes (framing 0) = _
      rw [embed_workTapes_of_notMem_range _ _ _ _ hframe0, hprefix, hclear 0 (by decide)]
      simp
    · change (embed lift cfg.tapes cells heads).workTapes (framing 1) = _
      rw [hframe, embed_workTapes_embed, hready.weight_word]
      change tapeOfList word = fun z => tapeOfList word (z - 0)
      simp
    · change (embed lift cfg.tapes cells heads).workTapes (framing 2) = _
      rw [embed_workTapes_of_notMem_range _ _ _ _ hframe2, hmark, hclear 2 (by decide)]
      simp
  have hh (i : Fin 3) : before.tapes.workTapePos (framing i) = ![1, 0, 0] i := by
    change (embed lift cfg.tapes cells heads).workTapePos (framing i) = _
    fin_cases i
    · change (embed lift cfg.tapes cells heads).workTapePos (framing 0) = _
      rw [embed_workTapePos_of_notMem_range _ _ _ _ hframe0, hprefix]
      exact hpos 0 (by decide)
    · change (embed lift cfg.tapes cells heads).workTapePos (framing 1) = _
      rw [hframe, embed_workTapePos_embed]
      exact hready.weight_pos
    · change (embed lift cfg.tapes cells heads).workTapePos (framing 2) = _
      rw [embed_workTapePos_of_notMem_range _ _ _ _ hframe2, hmark]
      exact hpos 2 (by decide)
  have ht : Function.update before.tapes.workTapes (framing 1) (tapeOfList answer) =
      after.tapes.workTapes := by
    rw [hframe]
    exact (embed_workTapes_replace lift cfg.tapes next.tapes cells heads layout.weight
      (tapeOfList answer) rfl).symm
  have hshared : framing 0 = query (Fin.last (k + 1)) :=
    Fin.ext (layerQueryLayout_prefix_val base capacity k h).symm
  have hsource : copy 1 = query (Fin.last k).castSucc :=
    Fin.ext (layerQueryLayout_answer_val base capacity k h).symm
  obtain ⟨hc, hr, hs⟩ := updateFramedReplayRegister_fromCfg tm query framing copy hshared
    (layerQueryLayout_separate base capacity k h reg)
    (layerQueryLayout_target_outside base capacity k h reg) hsource rfl word word answer
    clock space hquery before hready.input_pos hready.output_nil hw hh
      (by
        have h := hw 1
        change before.tapes.workTapes (copy 0) = (fun z => tapeOfList word (z - 0)) at h
        simpa only [sub_zero] using h)
      (hh 1) hblank' hhead'
  let written : Cfg _ Bool S input := { before.tapes with
    workTapes := Function.update before.tapes.workTapes (framing 1) (tapeOfList answer) }
  have he : written = after.tapes := Cfg.ext rfl rfl ht rfl rfl
  change (∃! trace, machine.runBranch start trace =
    some ⟨written.withState none, before.stack⟩) at hr
  rw [he] at hr
  exact ⟨hready.writeWeight weight.resetTotal, hc, hr, hs⟩

open MultiTapeTM in
/-- Compute the next loop test from the physical scan register, keeping the register intact. -/
private noncomputable def writeNativeLayerMore {base capacity k : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) (flag : Fin base) :=
  updateFramedReplayRegister tm (layerQueryLayout base capacity k h)
    (layerFrameLayout base capacity) (layerRegisterStoreLayout base capacity flag.castSucc)

open MultiTapeTM in
/-- A guard refresh writes the single Boolean result on the flag tape. It restores
the bank without modifying the scan registers, replay tapes, or stack. -/
private theorem writeNativeLayerMore_runBranch {base capacity k : ℕ} {Q S : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) (flag : Fin base)
    (r : LayerScanRegisters) (old : List Bool) (clock space : ℕ)
    (hquery : ReplayBufferedQuery tm input (encLayerScanRegisters r)
      (encBool (decide (r.cursor < r.limit))) clock space)
    (cfg : AuxPDA.Cfg (base + 4 + capacity) Bool Bool S input)
    (hin : cfg.tapes.inputPos = 0) (hout : cfg.tapes.output = [])
    (hwords : ∀ i : Fin 3, cfg.tapes.workTapes (layerFrameLayout base capacity i) =
      fun z => tapeOfList (![[], encLayerScanRegisters r, []] i) (z - (![1, 0, 0] i : ℤ)))
    (hpos : ∀ i : Fin 3, cfg.tapes.workTapePos (layerFrameLayout base capacity i) = ![1, 0, 0] i)
    (hold : cfg.tapes.workTapes (layerRegisterStoreLayout base capacity flag.castSucc 0) =
      tapeOfList old)
    (holdPos : cfg.tapes.workTapePos (layerRegisterStoreLayout base capacity flag.castSucc 0) = 0)
    (hblank : ∀ i : Fin (k + 1),
      cfg.tapes.workTapes (layerQueryLayout base capacity k h i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1),
      cfg.tapes.workTapePos (layerQueryLayout base capacity k h i.castSucc) = 0) :
    let word := encLayerScanRegisters r
    let answer := encBool (decide (r.cursor < r.limit))
    let guardTape := layerRegisterStoreLayout base capacity flag.castSucc 0
    let machine := writeNativeLayerMore tm h flag
    let start := Sequential.start machine cfg
    let data := { cfg.tapes with
      workTapes := Function.update cfg.tapes.workTapes guardTape (tapeOfList answer) }
    let done := ⟨data.withState none, cfg.stack⟩
    let pack := 6 * word.length + 15
    let store := (2 + 3 * (old.length + 1) + 1) + (3 * answer.length + 10)
    let clear := replayReplyClearClock answer (delimit word)
    machine.HaltsWithin (pack + clock + (store + clear)) start ∧
      (∃! trace, machine.runBranch start trace = some done) ∧
      done.tapes.workTapeSymbols guardTape = some (decide (r.cursor < r.limit)) ∧
      ∀ {radius : ℕ}, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (radius + pack)
              (max 1 radius + (space + (base + 4 + capacity - (k + 1 + 1)))) +
              (store + clear) : ℕ) := by
  intro word answer guardTape machine start data done pack store clear
  let query := layerQueryLayout base capacity k h
  let framing := layerFrameLayout base capacity
  let copy := layerRegisterStoreLayout base capacity flag.castSucc
  have hshared : framing 0 = query (Fin.last (k + 1)) :=
    Fin.ext (layerQueryLayout_prefix_val base capacity k h).symm
  have hsource : copy 1 = query (Fin.last k).castSucc :=
    Fin.ext (layerQueryLayout_answer_val base capacity k h).symm
  obtain ⟨hc, hr, hs⟩ := updateFramedReplayRegister_fromCfg tm query framing copy hshared
    (layerQueryLayout_separate base capacity k h (Fin.last base))
    (layerQueryLayout_target_outside base capacity k h flag.castSucc) hsource rfl
    word old answer clock space hquery cfg hin hout hwords hpos hold holdPos hblank hhead
  refine ⟨hc, hr, ?_, hs⟩
  change Function.update cfg.tapes.workTapes guardTape (tapeOfList answer) guardTape
    (cfg.tapes.workTapePos guardTape) = _
  rw [Function.update_self, holdPos]
  simp [answer, encBool_apply, tapeOfList_zero]

open MultiTapeTM in
/-- The selected branch advances the cursor and records the weight straight from the final
replay word. The seed part is retained in the request. -/
private theorem exists_layerRecordQuery {A : Type} (encA : A ↪ List Bool) (factor : ℕ) :
    ∃ (d : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (d + 1) Bool Q) (B D W : ℕ),
      ∀ (p : ReplayWeightState × LayerScanRegisters) a,
        (encLayerScanRecord p).length ≤ factor * ((encA a).length.log2 + 1) →
        ReplayBufferedQuery tm (encA a) (encLayerScanRecord p)
          (encLayerScanRegisters (p.2.record p.1.total))
          (B * ((encA a).length + 1) ^ D) (W * ((encA a).length.log2 + 1)) :=
  exists_replayRegisterQuery encA factor layerRecord_inSpace


/-- The packed tally query adds the replay's retained weight tape to the framing layout. -/
private def layerRecordLayout {base capacity : ℕ} (weightTape : Fin base) :
    Fin 4 ↪ Fin (base + 4 + capacity) :=
  ⟨![⟨base + 2, by omega⟩, ⟨weightTape.val, by have := weightTape.isLt; omega⟩,
    ⟨base + 1, by omega⟩, ⟨base, by omega⟩], by
    intro i j he
    have hv := congrArg Fin.val he
    have hw := weightTape.isLt
    have h0 : weightTape.val ≠ base := by omega
    have h1 : weightTape.val ≠ base + 1 := by omega
    have h2 : weightTape.val ≠ base + 2 := by omega
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (by simp [h0, h1, h2, h0.symm, h1.symm, h2.symm] at hv)⟩

private theorem layerQueryLayout_separateRecord {base capacity k : ℕ} (weightTape : Fin base)
    (h : k ≤ capacity) (i : Fin (k + 1)) :
    layerQueryLayout base capacity k h i.castSucc ∉
      Set.range (layerRecordLayout (capacity := capacity) weightTape) := by
  rintro ⟨j, he⟩
  have hv := congrArg Fin.val he.symm
  have hw := weightTape.isLt
  change ((layerQueryLayout base capacity k h).toFun i.castSucc).val =
    ((layerRecordLayout (capacity := capacity) weightTape).toFun j).val at hv
  dsimp only [layerQueryLayout, layerRecordLayout] at hv
  cases i using Fin.lastCases <;> fin_cases j <;> simp at hv <;> omega

open MultiTapeTM in
private noncomputable def recordNativeLayerSlot {base capacity k : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (weightTape : Fin base) (h : k ≤ capacity) :=
  updatePackedReplayRegister tm (layerQueryLayout base capacity k h)
    (layerRecordLayout weightTape) (layerStoreLayout base capacity)

open MultiTapeTM in
/-- A halted successful replay supplies the first packed word directly from its weight
register. No caller-side decoding or re-encoding of the replay output is needed. -/
private theorem recordNativeLayerSlot_afterReplay {core base capacity k count : ℕ} {Q S : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity)
    (kept : Fin core ↪ Fin base) (layout : ReplayVisitLayout core) (r : LayerScanRegisters)
    (weight : ReplayWeightState)
    (cfg : AuxPDA.Cfg core Bool Bool S input)
    (ready : ReplayVisitReady layout cfg ([] : List (Fin count)) weight)
    (clock space : ℕ)
    (hquery : ReplayBufferedQuery tm input (encLayerScanRecord (weight, r))
      (encLayerScanRegisters (r.record weight.total)) clock space)
    (cells : Fin (base + 4 + capacity) → ℤ → Option Bool)
    (heads : Fin (base + 4 + capacity) → ℤ)
    (hblank : ∀ i : Fin (k + 1), cells (layerQueryLayout base capacity k h i.castSucc) =
      fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (layerQueryLayout base capacity k h i.castSucc) = 0)
    (hstate : cells (layerFrameLayout base capacity 1) = tapeOfList (encLayerScanRegisters r))
    (hclear : ∀ i : Fin 3, i ≠ 1 → cells (layerFrameLayout base capacity i) = fun _ => none)
    (hpos : ∀ i : Fin 3, heads (layerFrameLayout base capacity i) = ![1, 0, 0] i) :
    let extend : Fin core ↪ Fin (base + 4 + capacity) :=
      kept.trans (Fin.castLEEmb (by omega))
    let live := cfg.embedTapes extend cells heads
    let machine := recordNativeLayerSlot tm (kept layout.weight) h
    let start := Sequential.start machine live
    let first := encReplayWeightState weight
    let old := encLayerScanRegisters r
    let answer := encLayerScanRegisters (r.record weight.total)
    let done := { live.tapes with
      workTapes := Function.update live.tapes.workTapes (layerFrameLayout base capacity 1)
        (tapeOfList answer) }
    machine.HaltsWithin (packedLayerUpdateClock first old answer clock) start ∧
      (∃ trace, machine.runBranch start trace = some ⟨done.withState none, live.stack⟩ ∧
        ∀ other out, machine.runBranch start other = some out → out.Halted →
          other = trace ∧ out = ⟨done.withState none, live.stack⟩) ∧
      ∀ {radius : ℕ}, (∀ i, |live.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (packedLayerUpdateRadius first old answer
              (base + 4 + capacity - (k + 1 + 1)) space radius : ℕ) := by
  intro extend live machine start first old answer done
  let packed := layerRecordLayout (capacity := capacity) (kept layout.weight)
  let query := layerQueryLayout base capacity k h
  let frameTapes := layerFrameLayout base capacity
  have houtside {i : Fin (base + 4 + capacity)} (hi : base ≤ i.val) : i ∉ Set.range extend := by
    rintro ⟨j, rfl⟩
    exact (Nat.not_le_of_lt (kept j).isLt) hi
  have hqueryTape (i : Fin (k + 1)) : (query i.castSucc) ∉ Set.range extend :=
    houtside ((Nat.le_add_right base 3).trans (layerQueryLayout_val_ge base capacity k h i))
  have hblank' (i : Fin (k + 1)) : live.tapes.workTapes (query i.castSucc) = fun _ => none := by
    change (embed extend cfg.tapes cells heads).workTapes (query i.castSucc) = _
    rw [embed_workTapes_of_notMem_range _ _ _ _ (hqueryTape i)]
    exact hblank i
  have hhead' (i : Fin (k + 1)) : live.tapes.workTapePos (query i.castSucc) = 0 := by
    change (embed extend cfg.tapes cells heads).workTapePos (query i.castSucc) = _
    rw [embed_workTapePos_of_notMem_range _ _ _ _ (hqueryTape i)]
    exact hhead i
  have hFrame (i : Fin 3) (hi : base ≤ (frameTapes i).val) :
      live.tapes.workTapes (frameTapes i) = cells (frameTapes i) ∧
        live.tapes.workTapePos (frameTapes i) = heads (frameTapes i) :=
    ⟨embed_workTapes_of_notMem_range _ _ _ _ (houtside hi),
      embed_workTapePos_of_notMem_range _ _ _ _ (houtside hi)⟩
  have hReady : PackedReplayRegistersReady packed live first old := by
    refine ⟨ready.input_pos, ready.output_nil, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact (hFrame 0 (Nat.le_add_right base 2)).1.trans
          ((hclear 0 (by decide)).trans tapeOfList_nil.symm)
      · exact (embed_workTapes_embed extend cfg.tapes cells heads layout.weight).trans
          ready.weight_word
      · exact (hFrame 2 (Nat.le_add_right base 1)).1.trans
          ((hclear 2 (by decide)).trans tapeOfList_nil.symm)
      · exact (hFrame 1 le_rfl).1.trans hstate
    · intro i
      fin_cases i
      · exact (hFrame 0 (Nat.le_add_right base 2)).2.trans (hpos 0)
      · exact (embed_workTapePos_embed extend cfg.tapes cells heads layout.weight).trans
          ready.weight_pos
      · exact (hFrame 2 (Nat.le_add_right base 1)).2.trans (hpos 2)
      · exact (hFrame 1 le_rfl).2.trans (hpos 1)
  let copy := layerStoreLayout base capacity
  have hshared : packed 0 = query (Fin.last (k + 1)) :=
    Fin.ext (layerQueryLayout_prefix_val base capacity k h).symm
  have hsource : copy 1 = query (Fin.last k).castSucc :=
    Fin.ext (layerQueryLayout_answer_val base capacity k h).symm
  exact updatePackedReplayRegister_fromCfg tm query packed copy hshared
    (layerQueryLayout_separateRecord (kept layout.weight) h) rfl hsource rfl first old answer
    clock space hquery live hReady hblank' hhead'

private def LayerContinuationState (State : Type) : Bool → Type
  | false => Unit
  | true => State

private theorem layerContinuationState_finite {State : Type} [Finite State] (success : Bool) :
    Finite (LayerContinuationState State success) := by
  cases success
  · exact inferInstanceAs (Finite Unit)
  · exact inferInstanceAs (Finite State)

open MultiTapeTM in
private noncomputable def layerContinuationCase {m : ℕ} {State : Type}
    (record : CountingAuxPDA m Bool Bool State) :
    (success : Bool) → CountingAuxPDA m Bool Bool (LayerContinuationState State success)
  | false => ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (nop m Bool))
  | true => record

private def layerSucceededChoice {m : ℕ} (status : Fin m) (_ : Option Bool)
    (work : Fin m → Option Bool) (_ : Option Bool) : Bool :=
  work status == some true

private noncomputable def runIfLayerStepSucceeded {m : ℕ} {State : Type}
    (status : Fin m) (record : CountingAuxPDA m Bool Bool State) :=
  dispatch (layerContinuationCase record) (layerSucceededChoice status)

open MultiTapeTM in
private theorem layerContinuationCase_rejected {m : ℕ} {State S : Type}
    (record : CountingAuxPDA m Bool Bool State) (cfg : AuxPDA.Cfg m Bool Bool S input) :
    let machine := layerContinuationCase record false
    let start := Dispatch.start (layerContinuationCase record) false cfg
    let stop := ⟨cfg.tapes.withState none, cfg.stack⟩
    machine.HaltsWithin 1 start ∧
      ∃ trace, machine.runBranch start trace = some stop ∧
        ∀ other out, machine.runBranch start other = some out → out.Halted →
          other = trace ∧ out = stop := by
  intro machine start stop
  let tm := nop m Bool
  have hr : tm.runFrom start.tapes 1 = stop.tapes := runFrom_nop_withState cfg.tapes
  exact deterministicAux_runFrom tm start stop.tapes hr rfl

private theorem layerContinuation_haltsWithin {m : ℕ} {State S : Type}
    (select : Option Bool → (Fin m → Option Bool) → Option Bool → Bool)
    (record : CountingAuxPDA m Bool Bool State) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (bound : ℕ) (hbound : Dispatch.selected select cfg = true →
      record.HaltsWithin bound (Sequential.start record cfg)) :
    (dispatch (layerContinuationCase record) select).HaltsWithin (max bound 1 + 1)
      (Dispatch.entry _ cfg) := by
  apply Dispatch.haltsWithin_entry
  by_cases hb : Dispatch.selected select cfg
  · rw [hb]
    exact (hbound hb).mono (le_max_left _ _)
  · rw [Bool.eq_false_iff.mpr hb]
    exact (layerContinuationCase_rejected record cfg).1.mono (le_max_right _ _)

/-- A completed replay takes a deterministic continuation. On rejection the continuation
leaves the tally and all other machine data intact. -/
private noncomputable def finishLayerStepIfSuccessful {m : ℕ} {Replay Record : Type}
    (replay : CountingAuxPDA m Bool Bool Replay) (status : Fin m)
    (record : CountingAuxPDA m Bool Bool Record) :=
  replay.seq (runIfLayerStepSucceeded status record)

private theorem finishLayerStepIfSuccessful_haltsWithin {m : ℕ} {Replay Record : Type}
    (replay : CountingAuxPDA m Bool Bool Replay) (status : Fin m)
    (record : CountingAuxPDA m Bool Bool Record)
    (start : AuxPDA.Cfg m Bool Bool Replay input) (replayClock recordClock : ℕ)
    (hreplay : replay.HaltsWithin replayClock start)
    (hrecord : ∀ indices mid, replay.runBranch start indices = some mid → mid.Halted →
      mid.tapes.workTapeSymbols status = some true →
      record.HaltsWithin recordClock (Sequential.start record mid)) :
    (finishLayerStepIfSuccessful replay status record).HaltsWithin
      (replayClock + (max recordClock 1 + 1))
      (Sequential.left (runIfLayerStepSucceeded status record) start) := by
  apply Sequential.haltsWithin_left replay (runIfLayerStepSucceeded status record)
    hreplay
  intro indices mid hr hh
  exact layerContinuation_haltsWithin (layerSucceededChoice status) record mid recordClock
    (fun hs => hrecord indices mid hr hh (beq_iff_eq.mp hs))

open MultiTapeTM in
/-- Prefixes of the conditional continuation stay within the replay or callback radius.
The rejecting continuation makes only one step. -/
private theorem finishLayerStepIfSuccessful_abs_workTapePos_le
    {m : ℕ} {Replay Record : Type}
    (replay : CountingAuxPDA m Bool Bool Replay) (status : Fin m)
    (record : CountingAuxPDA m Bool Bool Record)
    (start : AuxPDA.Cfg m Bool Bool Replay input) (before after : ℕ)
    (hreplay : ∀ trace out, replay.runBranch start trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (before : ℤ))
    (hrecord : ∀ trace mid, replay.runBranch start trace = some mid → mid.Halted →
      mid.tapes.workTapeSymbols status = some true →
      ∀ suffix out, record.runBranch (Sequential.start record mid) suffix = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (after : ℤ)) :
    let finish := runIfLayerStepSucceeded status record
    ∀ indices out, (finishLayerStepIfSuccessful replay status record).runBranch
      (Sequential.left finish start) indices = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (max (before + 1) after : ℕ) := by
  intro finish indices out hrun
  let phase := layerContinuationCase record
  let select := layerSucceededChoice status
  let bound := max (before + 1) after
  change ∀ i, |out.tapes.workTapePos i| ≤ (bound : ℤ)
  apply Sequential.runBranch_workTapePos replay finish start
    (P := fun pos => ∀ i, |pos i| ≤ (bound : ℤ)) _ _ hrun
  · intro trace out ho i
    exact (hreplay trace out ho i).trans (Int.ofNat_le.mpr
      ((Nat.le_succ _).trans (le_max_left _ _)))
  · intro trace mid hr hh tail out ho i
    change (dispatch phase select).runBranch (Dispatch.entry _ mid) tail = some out at ho
    cases tail with
    | nil =>
      obtain rfl := Option.some.inj ho
      exact (hreplay trace mid hr i).trans (Int.ofNat_le.mpr
        ((Nat.le_succ _).trans (le_max_left _ _)))
    | cons n tail =>
      rw [Dispatch.runBranch_entry_eq_some_iff] at ho
      have hselect : Dispatch.selected select mid = true ↔
          mid.tapes.workTapeSymbols status = some true := beq_iff_eq
      by_cases htag : Dispatch.selected select mid = true
      · rw [htag] at ho
        obtain ⟨_, stopped, hs, rfl⟩ := ho
        exact (hrecord trace mid hr hh (hselect.mp htag) tail stopped hs i).trans
          (Int.ofNat_le.mpr (le_max_right _ _))
      · rw [Bool.eq_false_iff.mpr htag] at ho
        obtain ⟨_, stopped, hs, rfl⟩ := ho
        have hlen := (layerContinuationCase_rejected record mid).1.length_le hs
        exact (abs_workTapePos_le_of_length_le hs (hreplay trace mid hr) hlen i).trans
          (Int.ofNat_le.mpr (le_max_left _ _))

/-- A completed continuation consists of a replay, one dispatch occurrence, and the
suffix for the selected route. -/
private theorem finishLayerContinuation_runBranch_iff {m : ℕ} {Replay Record : Type}
    (replay : CountingAuxPDA m Bool Bool Replay)
    (select : Option Bool → (Fin m → Option Bool) → Option Bool → Bool)
    (record : CountingAuxPDA m Bool Bool Record)
    (start : AuxPDA.Cfg m Bool Bool Replay input)
    (final : AuxPDA.Cfg m Bool Bool (Option (Σ b : Bool, LayerContinuationState Record b)) input)
    (hf : final.Halted) (indices : List ℕ) :
    let finish := dispatch (layerContinuationCase record) select
    (replay.seq finish).runBranch (Sequential.left finish start)
      indices = some (Sequential.right final) ↔
      ∃ (before : List ℕ) (mid : AuxPDA.Cfg m Bool Bool Replay input) (after : List ℕ)
        (out : AuxPDA.Cfg m Bool Bool
          (LayerContinuationState Record (Dispatch.selected select mid))
          input),
        indices = before ++ (0 :: after) ∧
        replay.runBranch start before = some mid ∧ mid.Halted ∧
        (layerContinuationCase record
          (Dispatch.selected select mid)).runBranch
          (Dispatch.start (layerContinuationCase record)
            (Dispatch.selected select mid) mid) after = some out ∧
        Dispatch.embed (Dispatch.selected select mid) out = final := by
  intro finish
  let phase := layerContinuationCase record
  change (replay.seq finish).runBranch (Sequential.left finish start) indices =
    some (Sequential.right final) ↔ _
  rw [Sequential.runBranch_eq_some_iff_unique_prefix replay finish start final hf indices]
  constructor
  · rintro ⟨before, ⟨mid, suffix, rfl, hr, hm, hs⟩, _⟩
    cases suffix with
    | nil =>
      change some (Dispatch.entry _ mid) = some final at hs
      obtain rfl := Option.some.inj hs
      contradiction
    | cons i after =>
      change (dispatch phase select).runBranch (Dispatch.entry _ mid) (i :: after) =
        some final at hs
      obtain ⟨rfl, out, htail, rfl⟩ := (Dispatch.runBranch_entry_eq_some_iff
        phase select mid i after final).mp hs
      exact ⟨before, mid, after, out, rfl, hr, hm, htail, rfl⟩
  · rintro ⟨before, mid, after, out, rfl, hr, hm, hrun, rfl⟩
    apply (Sequential.runBranch_eq_some_iff_unique_prefix replay finish start _ hf _).mp
    apply Sequential.runBranch_append replay finish hr hm
    change (dispatch phase select).runBranch (Dispatch.entry _ mid) (0 :: after) = _
    exact (Dispatch.runBranch_entry_eq_some_iff phase select mid 0 after _).mpr
      ⟨rfl, out, hrun, rfl⟩

private theorem finishLayerStepIfSuccessful_runBranch_iff {m : ℕ} {Replay Record : Type}
    (replay : CountingAuxPDA m Bool Bool Replay) (status : Fin m)
    (record : CountingAuxPDA m Bool Bool Record)
    (start : AuxPDA.Cfg m Bool Bool Replay input)
    (final : AuxPDA.Cfg m Bool Bool (Option (Σ b : Bool, LayerContinuationState Record b)) input)
    (hf : final.Halted) (indices : List ℕ) :
    let finish := runIfLayerStepSucceeded status record
    (finishLayerStepIfSuccessful replay status record).runBranch (Sequential.left finish start)
      indices = some (Sequential.right final) ↔
      ∃ (before : List ℕ) (mid : AuxPDA.Cfg m Bool Bool Replay input) (after : List ℕ)
        (out : AuxPDA.Cfg m Bool Bool
          (LayerContinuationState Record (Dispatch.selected (layerSucceededChoice status) mid))
          input),
        indices = before ++ (0 :: after) ∧
        replay.runBranch start before = some mid ∧ mid.Halted ∧
        (layerContinuationCase record
          (Dispatch.selected (layerSucceededChoice status) mid)).runBranch
          (Dispatch.start (layerContinuationCase record)
            (Dispatch.selected (layerSucceededChoice status) mid) mid) after = some out ∧
        Dispatch.embed (Dispatch.selected (layerSucceededChoice status) mid) out = final :=
  finishLayerContinuation_runBranch_iff replay (layerSucceededChoice status) record
    start final hf indices

/-- After a fixed successful prefix, a halted branch has a completed record suffix. -/
private theorem finishLayerStepIfSuccessful_suffix {m : ℕ} {Replay Record : Type}
    (replay : CountingAuxPDA m Bool Bool Replay) (status : Fin m)
    (record : CountingAuxPDA m Bool Bool Record)
    {start mid : AuxPDA.Cfg m Bool Bool Replay input} {before after : List ℕ}
    (hBefore : replay.runBranch start before = some mid) (hMid : mid.Halted)
    (hSelect : Dispatch.selected (layerSucceededChoice status) mid = true) :
    let finish := runIfLayerStepSucceeded status record
    ∀ out, (finishLayerStepIfSuccessful replay status record).runBranch
      (Sequential.left finish start) (before ++ (0 :: after)) = some out → out.Halted →
      ∃ last, record.runBranch (Sequential.start record mid) after = some last ∧
        last.Halted ∧ out = Sequential.right
          (Dispatch.embed (State := LayerContinuationState Record) true last) := by
  intro finish out hRun hHalt
  change (replay.seq finish).runBranch (Sequential.left finish start)
    (before ++ (0 :: after)) = some out at hRun
  rw [Sequential.runBranch_suffix replay finish hBefore hMid] at hRun
  obtain ⟨dispatched, hDispatch, rfl⟩ := Option.map_eq_some_iff.mp hRun
  have hDone : dispatched.Halted := Option.map_eq_none_iff.mp hHalt
  change (dispatch (layerContinuationCase record) (layerSucceededChoice status)).runBranch
    (Dispatch.entry _ mid) (0 :: after) = some dispatched at hDispatch
  have hSuffix := (Dispatch.runBranch_entry_eq_some_iff
    (layerContinuationCase record) (layerSucceededChoice status) mid 0 after dispatched).mp
    hDispatch
  rw [hSelect] at hSuffix
  obtain ⟨_, last, hTail, rfl⟩ := hSuffix
  exact ⟨last, hTail, (Dispatch.embed_halted_iff true last).mp hDone, rfl⟩

open MultiTapeTM in
private noncomputable def replayAndRecordNativeLayerSlot
    {core base capacity k : ℕ} {Replay Q : Type} (replay : CountingAuxPDA core Bool Bool Replay)
    (kept : Fin core ↪ Fin base) (status weightTape : Fin core)
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) :=
  let lift : Fin core ↪ Fin (base + 4 + capacity) :=
    kept.trans (Fin.castLEEmb (by omega))
  finishLayerStepIfSuccessful (replay.extendTapes lift) (lift status)
    (recordNativeLayerSlot tm (kept weightTape) h)

private structure LayerTallyComparison where
  /-- The accumulated tally including the distinguished result. -/
  actual : LayerScanRegisters
  /-- The required number of selected gates. -/
  expectedCount : ℕ
  /-- The required sum of certificate weights. -/
  expectedTotal : ℕ

open MultiTapeTM in
/-- The framed actual tally and expected count followed by the binary expected total. -/
private enc_structure encLayerTallyComparison : LayerTallyComparison where
  actual : encLayerScanRegisters, expectedCount : encNat, expectedTotal : encNat

private def LayerTallyComparison.passes (r : LayerTallyComparison) : Bool :=
  decide (r.actual.tally.count = r.expectedCount) && decide (r.actual.tally.total = r.expectedTotal)

-- The outer option marks acceptance. A successful reply can carry an absent weight.
open MultiTapeTM in
private abbrev encLayerWeightReply := encSilentOption (encSilentOption encNat)

section NextLayerReply

open MultiTapeTM MultiTapeTM.ComputableInSpace

/-- The framed binary minimum followed by its tie bit. -/
private enc_structure encOrMinimum : OrMinimum where
  weight : encNat, tied : encBool

/-- The gate cursor, parent weight and running minimum used by an OR scan. -/
private structure NextLayerOrPayload where
  cursor : ℕ
  weight : ℕ
  best : Option OrMinimum

/-- The binary child cursor and parent weight are framed before the optional OR minimum. -/
private enc_structure encNextLayerOrPayload : NextLayerOrPayload where
  cursor : encNat, weight : encNat, best : (encSilentOption encOrMinimum)

private abbrev encNextLayerPhasePayload :=
  encSum encUnit (encSum (encProd encNat encNat) encNextLayerOrPayload)

private def nextLayerPhasePayload : NextLayerPhase ℕ ↪ Unit ⊕ ((ℕ × ℕ) ⊕ NextLayerOrPayload) :=
  ⟨(fun
    | .inspect => .inl ()
    | .andRight child weight => .inr (.inl (child, weight))
    | .orChildren cursor weight best => .inr (.inr ⟨cursor, weight, best⟩)),
    fun a b h => by cases a <;> cases b <;> cases h <;> rfl⟩

/-- Tag bits select inspection, the right AND child, or the OR cursor and minimum. -/
private def encNextLayerPhase : NextLayerPhase ℕ ↪ List Bool :=
  nextLayerPhasePayload.trans encNextLayerPhasePayload

/-- Begin a new scan at the first gate with an empty tally. -/
private def initialLayerControllerState {Index : Type} : NextLayerState Index :=
  ⟨0, some ⟨0, 0, none⟩, .inspect⟩

/-- The framed binary parent and optional tally followed by the tagged phase. -/
private enc_structure encNextLayerState : NextLayerState ℕ where
  parent : encNat, tally : (encSilentOption encNativeLayerTally), phase : encNextLayerPhase

private abbrev encNextLayerResumePayload :=
  encSum encNat (encSum (encProd encNat encNat) encNextLayerOrPayload)

private def nextLayerResumePayload : NextLayerResume ℕ ↪ ℕ ⊕ ((ℕ × ℕ) ⊕ NextLayerOrPayload) :=
  ⟨(fun
    | .record weight => .inl weight
    | .andFirst child weight => .inr (.inl (child, weight))
    | .orChild cursor weight best => .inr (.inr ⟨cursor, weight, best⟩)),
    fun a b h => by cases a <;> cases b <;> cases h <;> rfl⟩

/-- Tag bits select recording, the first AND reply, or an OR child reply. -/
private def encNextLayerResume : NextLayerResume ℕ ↪ List Bool :=
  nextLayerResumePayload.trans encNextLayerResumePayload

private structure LayerReplyContext where
  /-- The parent currently being evaluated. -/
  parent : ℕ
  /-- The tally before the current parent. -/
  tally : Option LayerScanTally
  /-- The suspended continuation for the pending child. -/
  resume : NextLayerResume ℕ

/-- The framed parent and optional tally followed by the suspended continuation. -/
private enc_structure encLayerReplyContext : LayerReplyContext where
  parent : encNat, tally : (encSilentOption encNativeLayerTally), resume : encNextLayerResume

/-- The framed controller registers followed by the sweep's exact tagged reply word. -/
private abbrev encLayerReplyInput := encProd encLayerReplyContext encLayerWeightReply

private def LayerReplyContext.advance (ctx : LayerReplyContext) (answer : Option ℕ) :
    NextLayerState ℕ :=
  (⟨ctx.parent, ctx.tally, .inspect⟩ : NextLayerState ℕ).continueQuery ctx.resume answer

private def applyLayerReply (p : LayerReplyContext × Option (Option ℕ)) :
    Option (NextLayerState ℕ) :=
  p.2.map (p.1.advance ·)

private theorem applyLayerReply_of_indexed {N : ℕ}
    (state : NextLayerState (Fin N)) (resume : NextLayerResume (Fin N)) (answer : Option ℕ) :
    applyLayerReply (⟨state.parent, state.tally, resume.mapIndex Fin.val⟩, some answer) =
      some ((state.continueQuery resume answer).mapIndex Fin.val) := by
  rw [NextLayerState.mapIndex_continueQuery]
  cases resume <;> cases answer <;> rfl

private theorem nextOrMinimum_inSpace :
    ComputableInSpace (fun p : Option OrMinimum × Option ℕ => OrMinimum.step p.1 p.2)
      (encProd (encSilentOption encOrMinimum) (encSilentOption encNat))
        (encSilentOption encOrMinimum)
      (fun p => (encProd (encSilentOption encOrMinimum) (encSilentOption encNat) p).length) := by
  have h := budget_id (enc := encProd (encSilentOption encOrMinimum)
    (encSilentOption encNat)) (.refl _)
  have hm := h.fst'
  have hc := h.snd'
  have old := budget_optionGetD (⟨0, false⟩ : OrMinimum) hm
  have weight := budget_optionGetD 0 hc
  have oldWeight := encOrMinimum_weight_budget old
  have fresh := budget_optionSome (encOrMinimum_mk_budget weight (budget_const false))
  have tied := budget_optionSome (encOrMinimum_mk_budget weight (budget_const true))
  exact (budget_ite (budget_optionIsSome hc)
    (budget_ite (budget_optionIsSome hm)
      (budget_ite (budget_natLt weight oldWeight) fresh
        (budget_ite (budget_natEq weight oldWeight) tied hm))
      fresh) hm).of_enc_eq fun
    | ⟨none, none⟩ | ⟨some _, none⟩ | ⟨none, some _⟩ => rfl
    | ⟨some old, some w⟩ => by simp [OrMinimum.step]

private theorem nextLayerTallyAdd_inSpace :
    ComputableInSpace
      (fun p : Option LayerScanTally × Option ℕ => LayerScanTally.extendNext p.1 (some p.2))
      (encProd (encSilentOption encNativeLayerTally) (encSilentOption encNat))
        (encSilentOption encNativeLayerTally)
      (fun p => (encProd (encSilentOption encNativeLayerTally)
        (encSilentOption encNat) p).length) := by
  have h := budget_id (enc := encProd (encSilentOption encNativeLayerTally)
    (encSilentOption encNat)) (.refl _)
  have ht := h.fst'
  have hw := h.snd'
  have old := budget_optionGetD (⟨0, 0, none⟩ : LayerScanTally) ht
  have count := budget_natSucc (encNativeLayerTally_count_budget old)
  have total := budget_natAdd (encNativeLayerTally_total_budget old) (budget_optionGetD 0 hw)
  have updated := budget_optionSome
    (encNativeLayerTally_mk_budget count total (encNativeLayerTally_targetWeight_budget old))
  exact (budget_ite (budget_optionIsSome hw)
    (budget_ite (budget_optionIsSome ht) updated (budget_const none)) ht).of_enc_eq fun
    | ⟨none, none⟩ | ⟨some _, none⟩ | ⟨none, some _⟩ | ⟨some _, some _⟩ => rfl

private structure LayerReplyRegisters where
  parent : ℕ
  tally : Option LayerScanTally
  answer : Option ℕ

/-- The framed parent and optional tally followed by an admitted optional child weight. -/
private enc_structure encLayerReplyRegisters : LayerReplyRegisters where
  parent : encNat, tally : (encSilentOption encNativeLayerTally), answer : (encSilentOption encNat)

private def LayerReplyRegisters.advance (r : LayerReplyRegisters) (resume : NextLayerResume ℕ) :
    NextLayerState ℕ :=
  LayerReplyContext.advance ⟨r.parent, r.tally, resume⟩ r.answer

private theorem nextLayerAndRight_budget {A : Type} {enc : A ↪ List Bool} {B : A → ℕ}
    {child weight : A → ℕ}
    (hc : ComputableInSpace child enc encNat B) (hw : ComputableInSpace weight enc encNat B) :
    ComputableInSpace (fun p => NextLayerPhase.andRight (child p) (weight p))
      enc encNextLayerPhase B := by
  exact (budget_sumInr (encB := encUnit) (budget_sumInl (encC := encNextLayerOrPayload)
    (budget_prod hc hw))).of_enc_eq fun _ => rfl

private theorem nextLayerOrChildren_budget {A : Type} {enc : A ↪ List Bool} {B : A → ℕ}
    {cursor weight : A → ℕ} {best : A → Option OrMinimum}
    (hc : ComputableInSpace cursor enc encNat B) (hw : ComputableInSpace weight enc encNat B)
    (hb : ComputableInSpace best enc (encSilentOption encOrMinimum) B) :
    ComputableInSpace
      (fun p => NextLayerPhase.orChildren (Index := ℕ) (cursor p) (weight p) (best p))
      enc encNextLayerPhase B := by
  exact (budget_sumInr (encB := encUnit) (budget_sumInr (encB := encProd encNat encNat)
    (encNextLayerOrPayload_mk_budget hc hw hb))).of_enc_eq fun _ => rfl

private theorem recordNextLayerReply_inSpace :
    ComputableInSpace (fun p : LayerReplyRegisters × ℕ => p.1.advance (.record p.2))
      (encProd encLayerReplyRegisters encNat) encNextLayerState
      (fun p => (encProd encLayerReplyRegisters encNat p).length) := by
  have h := budget_id (enc := encProd encLayerReplyRegisters encNat) (.refl _)
  have hp := encLayerReplyRegisters_parent_budget h.fst'
  have ht := encLayerReplyRegisters_tally_budget h.fst'
  have ha := encLayerReplyRegisters_answer_budget h.fst'
  have weight := budget_natAdd h.snd' (budget_optionGetD 0 ha)
  have answer := budget_ite (budget_optionIsSome ha) (budget_optionSome weight) (budget_const none)
  have tally := budget_comp_linear nextLayerTallyAdd_inSpace (budget_prod ht answer)
  exact (encNextLayerState_mk_budget (budget_natSucc hp) tally
    (budget_const (.inspect : NextLayerPhase ℕ))).of_enc_eq fun p => by
    cases hanswer : p.1.answer <;>
      simp [LayerReplyRegisters.advance, LayerReplyContext.advance, NextLayerState.continueQuery,
        NextLayerState.finishGate, hanswer]

private theorem andNextLayerReply_inSpace :
    ComputableInSpace
      (fun (⟨regs, child, weight⟩ : LayerReplyRegisters × (ℕ × ℕ)) =>
        regs.advance (.andFirst child weight))
      (encProd encLayerReplyRegisters (encProd encNat encNat)) encNextLayerState
      (fun p => (encProd encLayerReplyRegisters (encProd encNat encNat) p).length) := by
  have h := budget_id (enc := encProd encLayerReplyRegisters (encProd encNat encNat)) (.refl _)
  have hp := encLayerReplyRegisters_parent_budget h.fst'
  have ht := encLayerReplyRegisters_tally_budget h.fst'
  have ha := encLayerReplyRegisters_answer_budget h.fst'
  have weight := budget_natAdd h.snd'.snd' (budget_optionGetD 0 ha)
  have phase := nextLayerAndRight_budget h.snd'.fst' weight
  have keep := encNextLayerState_mk_budget hp ht phase
  have skip := encNextLayerState_mk_budget (budget_natSucc hp) ht
    (budget_const (.inspect : NextLayerPhase ℕ))
  exact (budget_ite (budget_optionIsSome ha) keep skip).of_enc_eq fun p => by
    cases hanswer : p.1.answer with
    | none =>
      cases htally : p.1.tally <;>
        simp [LayerReplyRegisters.advance, LayerReplyContext.advance, NextLayerState.continueQuery,
          NextLayerState.finishGate, LayerScanTally.extendNext, hanswer, htally]
    | some weight =>
      simp [LayerReplyRegisters.advance, LayerReplyContext.advance, NextLayerState.continueQuery,
        hanswer]

private theorem orNextLayerReply_inSpace :
    ComputableInSpace
      (fun p : LayerReplyRegisters × NextLayerOrPayload =>
        p.1.advance (.orChild p.2.cursor p.2.weight p.2.best))
      (encProd encLayerReplyRegisters encNextLayerOrPayload) encNextLayerState
      (fun p => (encProd encLayerReplyRegisters encNextLayerOrPayload p).length) := by
  have h := budget_id (enc := encProd encLayerReplyRegisters encNextLayerOrPayload) (.refl _)
  have hp := encLayerReplyRegisters_parent_budget h.fst'
  have ht := encLayerReplyRegisters_tally_budget h.fst'
  have ha := encLayerReplyRegisters_answer_budget h.fst'
  have cursor := encNextLayerOrPayload_cursor_budget h.snd'
  have weight := encNextLayerOrPayload_weight_budget h.snd'
  have oldBest := encNextLayerOrPayload_best_budget h.snd'
  have best := budget_comp_linear nextOrMinimum_inSpace (budget_prod oldBest ha)
  exact (encNextLayerState_mk_budget hp ht
    (nextLayerOrChildren_budget (budget_natSucc cursor) weight best)).of_enc_eq
    fun _ => rfl

private theorem advanceLayerReply_inSpace :
    ComputableInSpace (fun p : LayerReplyContext × Option ℕ => p.1.advance p.2)
      (encProd encLayerReplyContext (encSilentOption encNat)) encNextLayerState
      (fun p => (encProd encLayerReplyContext (encSilentOption encNat) p).length) := by
  have branches : ComputableInSpace
      (fun p : LayerReplyRegisters × NextLayerResume ℕ => p.1.advance p.2)
      (encProd encLayerReplyRegisters encNextLayerResume) encNextLayerState
      (fun p => (encProd encLayerReplyRegisters encNextLayerResume p).length) := by
    refine ((sumElimSnd recordNextLayerReply_inSpace
      (sumElimSnd andNextLayerReply_inSpace orNextLayerReply_inSpace)).of_encIn_eq
      (fun p : LayerReplyRegisters × NextLayerResume ℕ => (p.1, nextLayerResumePayload p.2))
      (fun _ => rfl)).of_enc_eq ?_
    rintro ⟨_, resume⟩
    cases resume <;> rfl
  have h := budget_id (enc := encProd encLayerReplyContext (encSilentOption encNat)) (.refl _)
  have registers := encLayerReplyRegisters_mk_budget
    (encLayerReplyContext_parent_budget h.fst') (encLayerReplyContext_tally_budget h.fst') h.snd'
  exact (budget_comp_linear branches
    (budget_prod registers (encLayerReplyContext_resume_budget h.fst'))).of_enc_eq fun _ => rfl

private theorem applyLayerReply_inSpace :
    ComputableInSpace applyLayerReply encLayerReplyInput (encSilentOption encNextLayerState)
      (fun p => (encLayerReplyInput p).length) :=
  (optionElimSnd
    (budget_const (encIn := encLayerReplyContext) (encB := encSilentOption encNextLayerState) none)
    (budget_optionSome advanceLayerReply_inSpace)).of_enc_eq fun
    | ⟨_, none⟩ | ⟨_, some _⟩ => rfl

/-- Consume the sweep's tagged answer and emit the next controller word in one buffered query. -/
private theorem exists_layerReplyQuery {A : Type} (encA : A ↪ List Bool) (factor : ℕ) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (k + 1) Bool Q) (B D W : ℕ),
      ∀ (p : LayerReplyContext × Option (Option ℕ)) a,
        (encLayerReplyInput p).length ≤ factor * ((encA a).length.log2 + 1) →
        ReplayBufferedQuery tm (encA a) (encLayerReplyInput p)
          (encSilentOption encNextLayerState (applyLayerReply p))
          (B * ((encA a).length + 1) ^ D) (W * ((encA a).length.log2 + 1)) :=
  exists_replayRegisterQuery encA factor applyLayerReply_inSpace

/-- The next controller word is linear in the packed continuation and reply width. -/
private theorem layerReplyWord_length_le :
    (fun p => (encSilentOption encNextLayerState (applyLayerReply p)).length) ≼
      (fun p => (encLayerReplyInput p).length) :=
  applyLayerReply_inSpace.length_le

end NextLayerReply

section NextLayerSelection

open MultiTapeTM MultiTapeTM.ComputableInSpace

private abbrev encNextLayerActionPayload :=
  encSum encNextLayerState
    (encSum (encProd encNat encNextLayerResume) (encSilentOption encNativeLayerTally))

private abbrev NextLayerActionPayload :=
  NextLayerState ℕ ⊕ ((ℕ × NextLayerResume ℕ) ⊕ Option LayerScanTally)

private def nextLayerActionPayload : NextLayerAction ℕ ↪ NextLayerActionPayload :=
  ⟨(fun
    | .advance next => .inl next
    | .query child resume => .inr (.inl (child, resume))
    | .done tally => .inr (.inr tally)),
    fun a b h => by cases a <;> cases b <;> cases h <;> rfl⟩

/-- Tags select an updated state, a framed child ID with its continuation, or a final tally. -/
private def encNextLayerAction : NextLayerAction ℕ ↪ List Bool :=
  nextLayerActionPayload.trans encNextLayerActionPayload

private structure LayerActionContext where
  parent : ℕ
  tally : Option LayerScanTally
  count : ℕ
  kind : Option (GateKind ℕ)
  weight : ℕ
  child : Option ℕ

/-- Framed parent, tally, gate count, optional kind and weight before the optional child ID. -/
private enc_structure encLayerActionContext : LayerActionContext where
  parent : encNat, tally : (encSilentOption encNativeLayerTally), count : encNat,
  kind : (encSilentOption (encGateKind encNat)), weight : encNat, child : (encSilentOption encNat)

private def LayerActionContext.state (r : LayerActionContext) (phase : NextLayerPhase ℕ) :
    NextLayerState ℕ :=
  ⟨r.parent, r.tally, phase⟩

private def LayerActionContext.active (r : LayerActionContext) (phase : NextLayerPhase ℕ) :
    NextLayerAction ℕ :=
  (r.state phase).selectActive r.count r.kind r.weight (fun _ => r.child)

private def LayerActionContext.action (r : LayerActionContext) (phase : NextLayerPhase ℕ) :
    NextLayerAction ℕ :=
  (r.state phase).selectAction r.count (fun _ => r.kind) (fun _ => r.weight) (fun _ _ => r.child)

private theorem nextLayerAdvance_budget {A : Type} {enc : A ↪ List Bool} {B : A → ℕ}
    {next : A → NextLayerState ℕ} (hn : ComputableInSpace next enc encNextLayerState B) :
    ComputableInSpace (fun a => NextLayerAction.advance (next a)) enc encNextLayerAction B :=
  (budget_sumInl
    (encC := encSum (encProd encNat encNextLayerResume) (encSilentOption encNativeLayerTally))
    hn).of_enc_eq fun _ => rfl

private theorem nextLayerQuery_budget {A : Type} {enc : A ↪ List Bool} {B : A → ℕ}
    {child : A → ℕ} {resume : A → NextLayerResume ℕ}
    (hc : ComputableInSpace child enc encNat B)
    (hr : ComputableInSpace resume enc encNextLayerResume B) :
    ComputableInSpace (fun a => NextLayerAction.query (child a) (resume a))
      enc encNextLayerAction B :=
  (budget_sumInr (encB := encNextLayerState)
    (budget_sumInl (encC := encSilentOption encNativeLayerTally) (budget_prod hc hr))).of_enc_eq
      fun _ => rfl

private theorem nextLayerRecordResume_budget {A : Type} {enc : A ↪ List Bool} {B : A → ℕ}
    {weight : A → ℕ} (hw : ComputableInSpace weight enc encNat B) :
    ComputableInSpace (fun a => NextLayerResume.record (Index := ℕ) (weight a))
      enc encNextLayerResume B :=
  (budget_sumInl (encC := encSum (encProd encNat encNat) encNextLayerOrPayload) hw).of_enc_eq
    fun _ => rfl

private theorem nextLayerFinishGate_budget {A : Type} {enc : A ↪ List Bool} {B : A → ℕ}
    {parent : A → ℕ} {tally : A → Option LayerScanTally} {weight : A → Option (Option ℕ)}
    (hp : ComputableInSpace parent enc encNat B)
    (ht : ComputableInSpace tally enc (encSilentOption encNativeLayerTally) B)
    (hw : ComputableInSpace weight enc (encSilentOption (encSilentOption encNat)) B) :
    ComputableInSpace (fun a => NextLayerAction.advance
      ((⟨parent a, tally a, .inspect⟩ : NextLayerState ℕ).finishGate (weight a)))
      enc encNextLayerAction B := by
  have extend := optionElimSnd (budget_const (encIn := encSilentOption encNativeLayerTally)
    (encB := encSilentOption encNativeLayerTally) none) nextLayerTallyAdd_inSpace
  have hnew := budget_comp_linear extend (budget_prod ht hw)
  refine (nextLayerAdvance_budget (encNextLayerState_mk_budget (budget_natSucc hp) hnew
    (budget_const (.inspect : NextLayerPhase ℕ)))).of_enc_eq fun a => ?_
  cases weight a <;> simp [NextLayerState.finishGate, LayerScanTally.extendNext]

private theorem nextLayerInspect_inSpace :
    ComputableInSpace (fun p : LayerActionContext × Option (GateKind ℕ) =>
      (p.1.state .inspect).selectActive p.1.count p.2 p.1.weight (fun _ => p.1.child))
      (encProd encLayerActionContext (encSilentOption (encGateKind encNat))) encNextLayerAction
      (fun p => (encProd encLayerActionContext
        (encSilentOption (encGateKind encNat)) p).length) := by
  let encK := encGateKind encNat
  let encR := encLayerActionContext
  have hid := budget_id (enc := encR) (.refl _)
  have hnone : ComputableInSpace
      (fun r : LayerActionContext => NextLayerAction.advance ((r.state .inspect).finishGate
        (some none))) encR encNextLayerAction (fun r => (encR r).length) :=
    nextLayerFinishGate_budget (encLayerActionContext_parent_budget hid)
      (encLayerActionContext_tally_budget hid) (budget_const (some none))
  have hleaf : ComputableInSpace (fun p : LayerActionContext × Bool => NextLayerAction.advance
      ((p.1.state .inspect).finishGate (some (if p.2 then some p.1.weight else none))))
      (encProd encR encBool) encNextLayerAction (fun p => (encProd encR encBool p).length) :=
    nextLayerFinishGate_budget (encLayerActionContext_parent_budget (fst encR encBool))
      (encLayerActionContext_tally_budget (fst encR encBool))
      (budget_optionSome (budget_ite (snd encR encBool) (budget_optionSome
        (encLayerActionContext_weight_budget (fst encR encBool))) (budget_const none)))
  have hunary : ComputableInSpace (fun p : LayerActionContext × ℕ =>
      NextLayerAction.query p.2 (.record p.1.weight)) (encProd encR encNat) encNextLayerAction
      (fun p => (encProd encR encNat p).length) :=
    nextLayerQuery_budget (snd encR encNat) (nextLayerRecordResume_budget
      (encLayerActionContext_weight_budget (fst encR encNat)))
  let encChildren := encProd encNat encNat
  have hbinary : ComputableInSpace (fun (⟨ctx, left, right⟩ : LayerActionContext × (ℕ × ℕ)) =>
      NextLayerAction.query left (.andFirst right ctx.weight))
      (encProd encR encChildren) encNextLayerAction
      (fun p => (encProd encR encChildren p).length) := by
    have h := budget_id (enc := encProd encR encChildren) (.refl _)
    have res := budget_sumInr (encB := encNat) (budget_sumInl (encC := encNextLayerOrPayload)
      (budget_prod h.snd'.snd' (encLayerActionContext_weight_budget h.fst')))
    exact nextLayerQuery_budget h.snd'.fst' (res.of_enc_eq fun _ => rfl)
  have hor : ComputableInSpace (fun p : LayerActionContext × Unit =>
      NextLayerAction.advance (p.1.state (.orChildren 0 p.1.weight none)))
      (encProd encR encUnit) encNextLayerAction (fun p => (encProd encR encUnit p).length) := by
    have h := fst encR encUnit
    exact nextLayerAdvance_budget (encNextLayerState_mk_budget
      (encLayerActionContext_parent_budget h) (encLayerActionContext_tally_budget h)
      (nextLayerOrChildren_budget (budget_const 0)
        (encLayerActionContext_weight_budget h) (budget_const none)))
  have hsome : ComputableInSpace (fun p : LayerActionContext × GateKind ℕ =>
      (p.1.state .inspect).selectActive p.1.count (some p.2) p.1.weight (fun _ => p.1.child))
      (encProd encR encK) encNextLayerAction (fun p => (encProd encR encK p).length) := by
    refine ((sumElimSnd hleaf (sumElimSnd (sumElimSnd hunary hbinary) hor)).of_encIn_eq
      (fun p : LayerActionContext × GateKind ℕ => (p.1, GateKind.equivSum ℕ p.2))
      (fun _ => rfl)).of_enc_eq ?_
    rintro ⟨_, kind⟩
    cases kind with
    | leaf b => rfl
    | or => rfl
    | and inputs => cases inputs <;> rfl
  exact (optionElimSnd hnone hsome).of_enc_eq fun
    | ⟨_, none⟩ | ⟨_, some _⟩ => rfl

private theorem orMinimumFinish_inSpace :
    ComputableInSpace (fun p : ℕ × Option OrMinimum => OrMinimum.finish p.1 p.2)
      (encProd encNat (encSilentOption encOrMinimum)) (encSilentOption (encSilentOption encNat))
      (fun p => (encProd encNat (encSilentOption encOrMinimum) p).length) := by
  have h := budget_id (enc := encProd encNat (encSilentOption encOrMinimum)) (.refl _)
  have best := budget_optionGetD (⟨0, false⟩ : OrMinimum) h.snd'
  have weight := budget_natAdd h.fst' (encOrMinimum_weight_budget best)
  exact (budget_ite (budget_optionIsSome h.snd')
    (budget_ite (encOrMinimum_tied_budget best) (budget_const none)
      (budget_optionSome (budget_optionSome weight))) (budget_const (some none))).of_enc_eq fun
    | ⟨_, none⟩ => rfl
    | ⟨_, some ⟨_, false⟩⟩ | ⟨_, some ⟨_, true⟩⟩ => rfl

private theorem nextLayerOrCursor_inSpace :
    ComputableInSpace (fun p : LayerActionContext × NextLayerOrPayload =>
      p.1.active (.orChildren p.2.cursor p.2.weight p.2.best))
      (encProd encLayerActionContext encNextLayerOrPayload) encNextLayerAction
      (fun p => (encProd encLayerActionContext encNextLayerOrPayload p).length) := by
  have h := budget_id (enc := encProd encLayerActionContext encNextLayerOrPayload) (.refl _)
  have parent := encLayerActionContext_parent_budget h.fst'
  have tally := encLayerActionContext_tally_budget h.fst'
  have count := encLayerActionContext_count_budget h.fst'
  have child := encLayerActionContext_child_budget h.fst'
  have cursor := encNextLayerOrPayload_cursor_budget h.snd'
  have weight := encNextLayerOrPayload_weight_budget h.snd'
  have best := encNextLayerOrPayload_best_budget h.snd'
  have inc := nextLayerAdvance_budget (encNextLayerState_mk_budget parent tally
    (nextLayerOrChildren_budget (budget_natSucc cursor) weight best))
  have resume := (budget_sumInr (encB := encNat)
    (budget_sumInr (encB := encProd encNat encNat) h.snd')).of_enc_eq
    (encC := encNextLayerResume)
    (g := fun p => NextLayerResume.orChild (Index := ℕ) p.2.cursor p.2.weight p.2.best) fun _ => rfl
  have query := nextLayerQuery_budget (budget_optionGetD 0 child) resume
  have finish := nextLayerFinishGate_budget parent tally
    (budget_comp_linear orMinimumFinish_inSpace (budget_prod weight best))
  refine (budget_ite (budget_natLt cursor count)
    (budget_ite (budget_optionIsSome child) query inc) finish).of_enc_eq fun p => ?_
  by_cases hp : p.2.cursor < p.1.count
  · cases hc : p.1.child <;>
      simp [LayerActionContext.active, LayerActionContext.state, NextLayerState.selectActive,
        hp, hc]
  · simp [LayerActionContext.active, LayerActionContext.state, NextLayerState.selectActive,
      NextLayerState.finishGate, hp]

/-- The framed metadata registers precede the tagged controller phase. -/
private abbrev encLayerActionInput := encProd encLayerActionContext encNextLayerPhase

private theorem nextLayerActive_inSpace :
    ComputableInSpace (fun p : LayerActionContext × NextLayerPhase ℕ => p.1.active p.2)
      encLayerActionInput encNextLayerAction (fun p => (encLayerActionInput p).length) := by
  let encR := encLayerActionContext
  have hinspect : ComputableInSpace (fun p : LayerActionContext × Unit => p.1.active .inspect)
      (encProd encR encUnit) encNextLayerAction (fun p => (encProd encR encUnit p).length) :=
    budget_comp_linear nextLayerInspect_inSpace
      (budget_prod (fst encR encUnit) (encLayerActionContext_kind_budget (fst encR encUnit)))
  let encAnd := encProd encNat encNat
  have hand : ComputableInSpace (fun (⟨ctx, child, weight⟩ : LayerActionContext × (ℕ × ℕ)) =>
      ctx.active (.andRight child weight))
      (encProd encR encAnd) encNextLayerAction (fun p => (encProd encR encAnd p).length) := by
    have h := budget_id (enc := encProd encR encAnd) (.refl _)
    exact nextLayerQuery_budget h.snd'.fst' (nextLayerRecordResume_budget h.snd'.snd')
  refine ((sumElimSnd hinspect (sumElimSnd hand nextLayerOrCursor_inSpace)).of_encIn_eq
    (fun p : LayerActionContext × NextLayerPhase ℕ => (p.1, nextLayerPhasePayload p.2))
    (fun _ => rfl)).of_enc_eq ?_
  rintro ⟨_, phase⟩
  cases phase <;> rfl

private theorem nextLayerSelect_inSpace :
    ComputableInSpace (fun p : LayerActionContext × NextLayerPhase ℕ => p.1.action p.2)
      encLayerActionInput encNextLayerAction (fun p => (encLayerActionInput p).length) := by
  have h := budget_id (enc := encLayerActionInput) (.refl _)
  have hp := encLayerActionContext_parent_budget h.fst'
  have ht := encLayerActionContext_tally_budget h.fst'
  have hc := encLayerActionContext_count_budget h.fst'
  have hskip := nextLayerFinishGate_budget hp ht (budget_const none)
  have hdone := (budget_sumInr (encB := encNextLayerState)
    (budget_sumInr (encB := encProd encNat encNextLayerResume) ht)).of_enc_eq
      (encC := encNextLayerAction)
      (g := fun p => NextLayerAction.done (Index := ℕ) p.1.tally) fun _ => rfl
  refine (budget_ite (budget_natLt hp hc) (budget_ite (budget_optionIsSome ht)
    nextLayerActive_inSpace hskip) hdone).of_enc_eq fun p => ?_
  by_cases hp : p.1.parent < p.1.count
  · cases ht : p.1.tally <;>
      simp [LayerActionContext.action, LayerActionContext.active, LayerActionContext.state,
        NextLayerState.selectAction, NextLayerState.finishGate, hp, ht]
  · simp [LayerActionContext.action, LayerActionContext.state, NextLayerState.selectAction, hp]

private def layerActionCursor : NextLayerPhase ℕ → ℕ
  | .orChildren cursor _ _ => cursor
  | _ => 0

private theorem layerActionCursor_inSpace :
    ComputableInSpace layerActionCursor encNextLayerPhase encNat
      (fun p => (encNextLayerPhase p).length) := by
  have hand : ComputableInSpace (fun _ : ℕ × ℕ => 0) (encProd encNat encNat) encNat
      (fun p => (encProd encNat encNat p).length) := budget_const 0
  have hor := encNextLayerOrPayload_cursor_budget
    (budget_id (enc := encNextLayerOrPayload) (.refl _))
  refine ((sumElim (budget_const (encIn := encUnit) (encB := encNat) 0)
    (sumElim hand hor)).of_encIn_eq nextLayerPhasePayload fun _ => rfl).of_enc_eq ?_
  intro phase
  cases phase <;> rfl

private structure LayerActionRequest where
  /-- The suspended parent scan. -/
  scan : NextLayerState ℕ
  /-- The preceding layer where child weights are queried. -/
  level : ℕ
  /-- The raw Justesen seed in index order. -/
  seed : List Bool

/-- The framed scan state and previous layer followed by the raw seed bits. -/
private enc_structure encLayerActionRequest : LayerActionRequest where
  scan : encNextLayerState, level : encNat, seed : encBits

private def layerActionGate {count : ℕ} (positive : 0 < count) (id : ℕ) : Fin count :=
  if h : id < count then ⟨id, h⟩ else ⟨0, positive⟩

private def LayerActionRequest.forCircuit (r : LayerActionRequest)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild] (hN : 0 < N) :
    NextLayerAction ℕ :=
  let parent := layerActionGate hN r.scan.parent
  let child := layerActionGate hN (layerActionCursor r.scan.phase)
  let context : LayerActionContext :=
    ⟨r.scan.parent, r.scan.tally, N,
      if C.layer parent = r.level + 1 then some ((C.kind parent).map Fin.val) else none,
      WeightGenerator.evalInput ⟨⟨N, C.andLevel parent, C.isAndGate parent, parent.val⟩, r.seed⟩,
      if C.orChild parent child then some child.val else none⟩
  context.action r.scan.phase

/-- The binary controller issues exactly the indexed controller's action for the canonical seed. -/
private theorem LayerActionRequest.forCircuit_of_indexed
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild] (hN : 0 < N)
    (level : ℕ) (seed : Fin (Cslib.Code.JustesenFamily.codeLength N 0) → Bool)
    (state : NextLayerState (Fin N)) :
    (⟨state.mapIndex Fin.val, level, List.ofFn seed⟩ : LayerActionRequest).forCircuit C hN =
      (C.nextLayerAction level (C.generatedGateWeight seed) state).mapIndex Fin.val := by
  rw [nextLayerAction, NextLayerState.mapIndex_selectAction]
  obtain ⟨parent, tally, phase⟩ := state
  by_cases hp : parent < N
  · cases tally with
    | none =>
      simp [LayerActionRequest.forCircuit, LayerActionContext.action, LayerActionContext.state,
        NextLayerState.selectAction, NextLayerState.mapIndex, hp]
    | some tally =>
      cases phase with
      | inspect =>
        let g : Fin N := ⟨parent, hp⟩
        have hw := WeightGenerator.evalInput_canonicalInput C seed g
        by_cases hl : C.layer g = level + 1
        · simpa [LayerActionRequest.forCircuit, LayerActionContext.action,
            LayerActionContext.state,
            NextLayerState.mapIndex, NextLayerState.selectAction, NextLayerState.selectActive,
            layerActionGate, hp, hl, g, WeightGenerator.canonicalInput] using
              (congrArg (fun wt =>
                (⟨parent, some tally, .inspect⟩ : NextLayerState ℕ).selectActive N
                  (some ((C.kind g).map Fin.val)) wt (fun _ => none)) hw)
        · simp [LayerActionRequest.forCircuit, LayerActionContext.action,
            LayerActionContext.state,
            NextLayerState.mapIndex, NextLayerState.selectAction, NextLayerState.selectActive,
            layerActionGate, hp, hl, g]
      | andRight child weight =>
        simp [LayerActionRequest.forCircuit, LayerActionContext.action, LayerActionContext.state,
          NextLayerState.mapIndex, NextLayerState.selectAction, NextLayerState.selectActive, hp]
      | orChildren cursor weight best =>
        by_cases hc : cursor < N
        · by_cases he : C.orChild ⟨parent, hp⟩ ⟨cursor, hc⟩ <;>
            simp [LayerActionRequest.forCircuit, LayerActionContext.action,
              LayerActionContext.state,
              NextLayerState.mapIndex, NextLayerState.selectAction, NextLayerState.selectActive,
              layerActionGate, layerActionCursor, hp, hc, he]
        · simp [LayerActionRequest.forCircuit, LayerActionContext.action,
            LayerActionContext.state,
            NextLayerState.mapIndex, NextLayerState.selectAction, NextLayerState.selectActive,
            hp, hc]
  · simp [LayerActionRequest.forCircuit, LayerActionContext.action, LayerActionContext.state,
      NextLayerState.selectAction, NextLayerState.mapIndex, hp]

open AuxPDA AuxPDACompiler in
/-- Select a compiled family's next action from a stored controller request and
the original input. The request can itself be computed from enclosing registers. -/
private theorem compiledLayerAction_inSpace {R A : Type} {encR : R ↪ List Bool}
    {encA : A ↪ List Bool} {budget s t : R × A → ℕ} {request : R × A → LayerActionRequest}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (hctx : CoversContext encR encA budget)
    (hs : ComputableInSpace s (encProd encR encA) encNat budget) (hRadius : s ≼ budget)
    (ht : ComputableInSpace t (encProd encR encA) encNat budget)
    (hreq : ComputableInSpace request (encProd encR encA) encLayerActionRequest budget) :
    ComputableInSpace (fun p => @LayerActionRequest.forCircuit _ (request p)
      (compileAuxPDA M eStack eState (encA p.2) (s p) (t p))
      (fun _ _ => Classical.propDecidable _) (Nat.zero_lt_succ _))
      (encProd encR encA) encNextLayerAction budget := by
  classical
  let count (p : R × A) :=
    compiledGateCount mStack mState k (encA p.2).length (s p) (t p)
  let circuit (p : R × A) :=
    compileAuxPDA M eStack eState (encA p.2) (s p) (t p)
  let parent (p : R × A) : Fin (count p) :=
    layerActionGate (Nat.zero_lt_succ _) (request p).scan.parent
  let candidate (p : R × A) : Fin (count p) :=
    layerActionGate (Nat.zero_lt_succ _) (layerActionCursor (request p).scan.phase)
  have hn := budget_inputLength hctx
  have hcount := compiledGateCount_inSpace mStack mState k hn hs hRadius ht
  have hstate := encLayerActionRequest_scan_budget hreq
  have hp := encNextLayerState_parent_budget hstate
  have hphase := encNextLayerState_phase_budget hstate
  have hcursor := budget_comp_linear layerActionCursor_inSpace hphase
  have hbounded {id : R × A → ℕ}
      (hi : ComputableInSpace id (encProd encR encA) encNat budget) :
      ComputableInSpace (fun p => (layerActionGate (Nat.zero_lt_succ _) (id p) :
        Fin (count p)).val) (encProd encR encA) encNat budget :=
    (budget_ite (budget_natLt hi hcount) hi (budget_const 0)).of_enc_eq fun p =>
      congrArg encNat (by
        change (layerActionGate (count := count p) _ (id p)).val =
          (if decide (id p < count p) = true then id p else 0)
        by_cases h : id p < count p <;> simp [layerActionGate, h])
  have hg : ComputableInSpace (fun p => (parent p).val) _ encNat budget := hbounded hp
  have hc : ComputableInSpace (fun p => (candidate p).val) _ encNat budget := hbounded hcursor
  have hl := compileAuxPDA_layer_inSpace M eStack eState hn hs hRadius ht hg
  have hk := compileAuxPDA_kind_inSpace M eStack eState hn hs hRadius ht hg
  have hw := compileAuxPDA_weightAt_inSpace M eStack eState hn hs hRadius ht hg
    (encLayerActionRequest_seed_budget hreq)
  have he := compileAuxPDA_orChild_inSpace M eStack eState hctx hs hRadius ht hg hc
  have hkind : ComputableInSpace (fun p =>
      if (circuit p).layer (parent p) = (request p).level + 1
        then some (((circuit p).kind (parent p)).map Fin.val) else none)
      (encProd encR encA) (encSilentOption (encGateKind encNat)) budget :=
    (budget_ite (budget_natEq hl (budget_natSucc (encLayerActionRequest_level_budget hreq)))
      (budget_optionSome hk) (budget_const none)).of_enc_eq fun p => by
      by_cases h : (circuit p).layer (parent p) = (request p).level + 1 <;>
        simp [circuit, h]
  have hchild : ComputableInSpace (fun p =>
      if (circuit p).orChild (parent p) (candidate p) then some (candidate p).val else none)
      (encProd encR encA) (encSilentOption encNat) budget :=
    (budget_ite he (budget_optionSome hc) (budget_const none)).of_enc_eq fun p => by
      by_cases h : (circuit p).orChild (parent p) (candidate p) <;> simp [circuit, h]
  have hmetadata := encLayerActionContext_mk_budget hp (encNextLayerState_tally_budget hstate)
    hcount hkind hw hchild
  exact (budget_comp_linear nextLayerSelect_inSpace (budget_prod hmetadata hphase)).of_enc_eq
    fun _ => rfl

end NextLayerSelection

private def LayerTallyComparison.reply (r : LayerTallyComparison) : Option (Option ℕ) :=
  if r.passes then some r.actual.tally.targetWeight else none

open MultiTapeTM in
private abbrev LayerTallyComparison.replyWord (r : LayerTallyComparison) :=
  encLayerWeightReply r.reply

open MultiTapeTM in
private theorem LayerTallyComparison.reply_length_le (r : LayerTallyComparison) :
    (encLayerWeightReply r.reply).length ≤ (encLayerScanRegisters r.actual).length := by
  unfold LayerTallyComparison.reply
  split
  · change (true :: (encSilentOption encNat) r.actual.tally.targetWeight).length ≤
      (encProd encNat (encProd encNat (encProd encNat (encProd encNat
        (encProd encNat (encProd encNat (encSilentOption encNat))))))
        (r.actual.limit, r.actual.cursor, r.actual.layer, r.actual.target,
          r.actual.tally.count, r.actual.tally.total, r.actual.tally.targetWeight)).length
    simp only [List.length_cons, length_encProd]
    omega
  · simp [encLayerWeightReply]

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem layerTallyComparison_inSpace :
    ComputableInSpace LayerTallyComparison.reply encLayerTallyComparison encLayerWeightReply
      (fun r => (encLayerTallyComparison r).length) := by
  have hr := budget_id (enc := encLayerTallyComparison) (.refl _)
  have ha := encLayerScanRegisters_tally_budget (encLayerTallyComparison_actual_budget hr)
  have hpass := budget_boolAnd
    (budget_natEq (encNativeLayerTally_count_budget ha)
      (encLayerTallyComparison_expectedCount_budget hr))
    (budget_natEq (encNativeLayerTally_total_budget ha)
      (encLayerTallyComparison_expectedTotal_budget hr))
  exact budget_ite hpass (budget_optionSome (encNativeLayerTally_targetWeight_budget ha))
    (budget_const none)

open MultiTapeTM in
/-- One buffered query checks the tally and writes the requested weight with a success tag. -/
private theorem exists_layerTallyComparisonQuery {A : Type} (encA : A ↪ List Bool) (factor : ℕ) :
    ∃ (d : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (d + 1) Bool Q) (B D W : ℕ),
      ∀ (r : LayerTallyComparison) a,
        (encLayerTallyComparison r).length ≤ factor * ((encA a).length.log2 + 1) →
        ReplayBufferedQuery tm (encA a) (encLayerTallyComparison r) (encLayerWeightReply r.reply)
          (B * ((encA a).length + 1) ^ D) (W * ((encA a).length.log2 + 1)) :=
  exists_replayRegisterQuery encA factor layerTallyComparison_inSpace

private theorem LayerTranscript.tally_bounds {D : LayeredSemiUnboundedCircuit (Fin N)} {level : ℕ}
    (t : LayerTranscript D level) (w : Fin N → ℕ) (bound : ℕ)
    (hweight : ∀ (g : {g : Fin N // D.layer g = level}) (p : ProofTree D g.val),
      p.weight w ≤ bound) :
    t.selected.card ≤ N ∧ ∑ g ∈ t.selected, t.weightAt w g ≤ N * bound := by
  classical
  have hcount : t.selected.card ≤ N :=
    (Finset.card_le_univ _).trans
      ((Fintype.card_subtype_le (fun g : Fin N => D.layer g = level)).trans_eq (Fintype.card_fin N))
  refine ⟨hcount, ?_⟩
  calc
    ∑ g ∈ t.selected, t.weightAt w g ≤ ∑ _ ∈ t.selected, bound := by
      apply Finset.sum_le_sum
      intro g _
      cases he : t g with
      | none => simp [LayerTranscript.weightAt, he]
      | some p => simpa [LayerTranscript.weightAt, he] using hweight g p
    _ = t.selected.card * bound := by simp
    _ ≤ N * bound := Nat.mul_le_mul_right bound hcount

open MultiTapeTM in
private theorem layerExpectedTally_length_le {count total countCap totalCap : ℕ}
    (hc : count ≤ countCap) (ht : total ≤ totalCap) :
    (encProd encNat encNat (count, total)).length ≤ 2 * countCap.size + totalCap.size + 1 := by
  have hc' := Nat.size_le_size hc
  have ht' := Nat.size_le_size ht
  simp only [length_encProd, length_encNat_eq_size]
  omega

open MultiTapeTM in
private theorem layerTallyComparison_word_bounds (request : LayerTallyComparison) (width : ℕ)
    (hactual : (encLayerScanRegisters request.actual).length ≤ width)
    (hexpected : (encProd encNat encNat (request.expectedCount, request.expectedTotal)).length ≤
      width) :
    (encLayerTallyComparison request).length ≤ 3 * width + 1 := by
  change (encProd encLayerScanRegisters (encProd encNat encNat)
    (request.actual, request.expectedCount, request.expectedTotal)).length ≤ _
  rw [length_encProd]
  change 2 * (encLayerScanRegisters request.actual).length + 1 +
    (encProd encNat encNat (request.expectedCount, request.expectedTotal)).length ≤ _
  omega

private def LayerScanRegisters.prepare (C : LayeredSemiUnboundedCircuit (Fin N))
    (req : LayerScanRegisters) : Option (List Bool) :=
  if h : req.cursor < N then
    let g : Fin N := ⟨req.cursor, h⟩
    if C.layer g = req.layer then some (finWord g).reverse else none
  else none

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- Decode a numeric cursor against the compiled gate count. The reply is blank outside the
requested layer, or contains the replay selector's true flag followed by the reversed root. -/
private theorem exists_layerGateQuery {A : Type} (encA : A ↪ List Bool)
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (spaceFactor timeFactor timeDegree factor : ℕ) :
    let s (a : A) := spaceFactor * ((encA a).length.log2 + 1)
    let t (a : A) := timeFactor * ((encA a).length + 1) ^ timeDegree
    ∃ (d : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (d + 1) Bool Q) (B D W : ℕ),
      ∀ (req : LayerScanRegisters) a,
        (encLayerScanRegisters req).length ≤ factor * ((encA a).length.log2 + 1) →
        ReplayBufferedQuery tm (encA a) (encLayerScanRegisters req)
          (encSilentOption encBits
            (req.prepare (compileAuxPDA M eStack eState (encA a) (s a) (t a))))
          (B * ((encA a).length + 1) ^ D) (W * ((encA a).length.log2 + 1)) := by
  intro s t
  obtain ⟨hs, ht⟩ := compileAuxPDA_window_clock_inSpace encA spaceFactor timeFactor timeDegree
  have hRadius : s ≼ fun a => (encA a).length.log2 + 1 :=
    .of_le_linear spaceFactor 0 fun _ => by simp [s]
  let count (p : LayerScanRegisters × A) :=
    compiledGateCount mStack mState k (encA p.2).length (s p.2) (t p.2)
  let gate (p : LayerScanRegisters × A) : Fin (count p) :=
    if h : p.1.cursor < count p then ⟨p.1.cursor, h⟩ else ⟨0, Nat.zero_lt_succ _⟩
  let circuit (p : LayerScanRegisters × A) :=
    compileAuxPDA M eStack eState (encA p.2) (s p.2) (t p.2)
  have hquery := exists_replayBufferedQuery_of_budget encLayerScanRegisters encA
    (encSilentOption encBits) s t hs ht hRadius
    (f := fun p : LayerScanRegisters × A => p.1.prepare (circuit p)) factor (by
    intro budget hctx hs' hRadius' ht'
    have hn := budget_inputLength hctx
    have hcount := compiledGateCount_inSpace mStack mState k hn hs' hRadius' ht'
    have hr := budget_registers hctx
    have hi := encLayerScanRegisters_cursor_budget hr
    have hvalid := budget_natLt hi hcount
    have hgate : ComputableInSpace (fun p => (gate p).val) _ encNat budget :=
      (budget_ite hvalid hi (budget_const 0)).of_enc_eq fun p => congrArg encNat (by
        by_cases h : p.1.cursor < count p <;> simp [gate, count, h])
    have hl := compileAuxPDA_layer_inSpace M eStack eState hn hs' hRadius' ht' hgate
    have hword := reversedGateWord_budget hcount hi
    apply (budget_ite hvalid (budget_ite (budget_natEq hl (encLayerScanRegisters_layer_budget hr))
      (budget_optionSome hword) (budget_const none)) (budget_const none)).of_enc_eq
    intro p
    apply congrArg (encSilentOption encBits)
    by_cases h : p.1.cursor < count p
    · have hframe : (finWord (⟨p.1.cursor, h⟩ : Fin (count p))).reverse =
          Cslib.BitString.lowBits (count p).size p.1.cursor :=
        Cslib.BitString.binaryWord_reverse_eq_lowBits (h.trans (Nat.lt_size_self (count p)))
      simp [LayerScanRegisters.prepare, circuit, gate, count, h, hframe]
    · simp [LayerScanRegisters.prepare, count, h])
  obtain ⟨d, Q, hQ, tm, B, D, W, _, hrun⟩ := hquery
  exact ⟨d, Q, hQ, tm, B, D, W, fun r a hr => (hrun r a hr).1⟩

/-- Every indexed gate has one skip occurrence. The yes flag from the layer query enables
one additional occurrence for replaying a certificate at the current gate. -/
private def layerGateChoices {q : ℕ} (eligible : Fin q) (_ : Option Bool)
    (work : Fin q → Option Bool) (_ : Option Bool) : List Bool :=
  if work eligible = some true then [false, true] else [false]

private def layerGateVisit {q : ℕ} {State : Bool → Type} (eligible : Fin q)
    (phase : (choose : Bool) → CountingAuxPDA q Bool Bool (State choose)) :
    CountingAuxPDA q Bool Bool (Option (Σ choose, State choose)) :=
  dispatchMany phase (layerGateChoices eligible)

private theorem layerGateVisit_runBranch {q : ℕ} {State : Bool → Type} {First : Type}
    (eligible : Fin q) (phase : (choose : Bool) → CountingAuxPDA q Bool Bool (State choose))
    (cfg : AuxPDA.Cfg q Bool Bool First input) (index : ℕ) (rest : List ℕ) :
    (layerGateVisit eligible phase).runBranch (Dispatch.entry State cfg) (index :: rest) =
      match index with
      | 0 => ((phase false).runBranch (Dispatch.start phase false cfg) rest).map
        (Dispatch.embed false)
      | 1 => if cfg.tapes.workTapeSymbols eligible = some true then
          ((phase true).runBranch (Dispatch.start phase true cfg) rest).map (Dispatch.embed true)
        else none
      | _ + 2 => none := by
  unfold layerGateVisit
  rw [Dispatch.runBranch_many_entry]
  cases index with
  | zero => by_cases h : cfg.tapes.workTapeSymbols eligible = some true <;>
      simp [layerGateChoices, h]
  | succ index =>
    cases index with
    | zero => by_cases h : cfg.tapes.workTapeSymbols eligible = some true <;>
        simp [layerGateChoices, h]
    | succ index => by_cases h : cfg.tapes.workTapeSymbols eligible = some true <;>
        simp [layerGateChoices, h]

private theorem layerGateVisit_runBranch_cons_iff {q : ℕ} {State : Bool → Type} {First : Type}
    (eligible : Fin q) (phase : (choose : Bool) → CountingAuxPDA q Bool Bool (State choose))
    (cfg : AuxPDA.Cfg q Bool Bool First input) (after : List ℕ) (hne : after ≠ [])
    (final : AuxPDA.Cfg q Bool Bool (Option (Σ choose, State choose)) input) :
    (layerGateVisit eligible phase).runBranch (Dispatch.entry State cfg) after = some final ↔
      ∃ (take : Bool) (rest : List ℕ) (out : AuxPDA.Cfg q Bool Bool (State take) input),
        (take = true → cfg.tapes.workTapeSymbols eligible = some true) ∧
        after = (if take then 1 else 0) :: rest ∧
        (phase take).runBranch (Dispatch.start phase take cfg) rest = some out ∧
        Dispatch.embed take out = final := by
  constructor
  · intro hr
    cases after with
    | nil => exact (hne rfl).elim
    | cons index rest =>
      rw [layerGateVisit_runBranch] at hr
      cases index with
      | zero =>
        obtain ⟨out, hp, he⟩ := Option.map_eq_some_iff.mp hr
        exact ⟨false, rest, out, by intro h; contradiction, rfl, hp, he⟩
      | succ index =>
        cases index with
        | zero =>
          by_cases h : cfg.tapes.workTapeSymbols eligible = some true
          · rw [ite_eq_left h] at hr
            obtain ⟨out, hp, he⟩ := Option.map_eq_some_iff.mp hr
            exact ⟨true, rest, out, fun _ => h, rfl, hp, he⟩
          · rw [ite_eq_right h] at hr
            contradiction
        | succ index => contradiction
  · rintro ⟨take, rest, out, ht, rfl, hr, rfl⟩
    cases take with
    | false =>
      change (layerGateVisit eligible phase).runBranch (Dispatch.entry State cfg)
        (0 :: rest) = some (Dispatch.embed false out)
      rw [layerGateVisit_runBranch, hr]
      rfl
    | true =>
      change (layerGateVisit eligible phase).runBranch (Dispatch.entry State cfg)
        (1 :: rest) = some (Dispatch.embed true out)
      rw [layerGateVisit_runBranch]
      simp only [ht rfl, ite_true, hr, Option.map_some]

private theorem layerGateVisit_haltsWithin {q : ℕ} {State : Bool → Type} {First : Type}
    (eligible : Fin q) (phase : (choose : Bool) → CountingAuxPDA q Bool Bool (State choose))
    (cfg : AuxPDA.Cfg q Bool Bool First input) (clock : ℕ)
    (hskip : (phase false).HaltsWithin clock (Dispatch.start phase false cfg))
    (hreplay : cfg.tapes.workTapeSymbols eligible = some true →
      (phase true).HaltsWithin clock (Dispatch.start phase true cfg)) :
    (layerGateVisit eligible phase).HaltsWithin (clock + 1) (Dispatch.entry State cfg) := by
  unfold layerGateVisit
  apply Dispatch.haltsWithin_many_entry
  · by_cases h : cfg.tapes.workTapeSymbols eligible = some true <;> simp [layerGateChoices, h]
  · intro choice hm
    cases choice with
    | false => exact hskip
    | true =>
      apply hreplay
      by_contra h
      simp [layerGateChoices, h] at hm

open MultiTapeTM in
private theorem runsBetween_of_wordsAt {m : ℕ} {S : Type}
    {tm : MultiTapeTM m Bool S} {pos : Fin (input.length + 2)} {ws ws' : Fin m → List Bool}
    {clock space : ℕ} (output : List Bool)
    (h : TransformsWordsAt tm input pos.val pos.val ws ws' [] clock space) :
    RunsBetween tm (wordsCfgAt input pos (some ()) ws output)
      (wordsCfgAt input pos (some ()) ws' output) clock space := by
  obtain ⟨p', _, _, hr, ⟨_, hp, rfl, rfl⟩, hs⟩ :=
    h input pos ws output ⟨rfl, rfl, rfl⟩
  have he : p' = pos := Fin.ext hp
  rw [he, List.append_nil] at hr
  exact ⟨hr, hs⟩

private def rootFlagProjectionTapes : Fin 3 ↪ Fin 4 := Fin.succEmb 3

private def rootPayloadProjectionTapes : Fin 3 ↪ Fin 4 :=
  ⟨![0, 2, 3], by decide⟩

open MultiTapeTM in
private abbrev InstallLayerReplyState :=
  ClearWorkTapesState ([0, 1] : List (Fin 4)) ⊕
    (WorkWordProjectionState Bool Bool ⊕ WorkWordProjectionState Bool Bool)

open MultiTapeTM in
/-- The tapes hold a reusable root register, an eligibility flag, the buffered
cursor reply, and scratch. The installer replaces the first two from the reply. -/
private noncomputable def installLayerReply : MultiTapeTM 4 Bool InstallLayerReplyState :=
  (clearWorkTapes Bool [0, 1]).seq
    (((Encodings.headT (some true)).projectWorkWord true rootFlagProjectionTapes).seq
      ((Encodings.headT (some false)).projectWorkWord true rootPayloadProjectionTapes))

private def installedLayerReplyWords (ws : Fin 4 → List Bool) : Fin 4 → List Bool :=
  Function.update (Function.update ws 1 ((ws 2).take 1)) 0 (ws 2).tail

private def installLayerReplyClock (ws : Fin 4 → List Bool) : ℕ :=
  (3 * (ws 0).length + 3 * (ws 1).length + 11) +
    ((4 * (ws 2).length + ((ws 2).take 1).length + 14) +
      (4 * (ws 2).length + (ws 2).tail.length + 14))

private theorem installLayerReplyClock_le (ws : Fin 4 → List Bool) (width : ℕ)
    (hroot : (ws 0).length ≤ width) (hflag : (ws 1).length ≤ 1)
    (hanswer : (ws 2).length ≤ width + 1) :
    installLayerReplyClock ws ≤ 12 * width + 53 := by
  have htag : ((ws 2).take 1).length ≤ 1 := by rw [List.length_take]; exact min_le_left _ _
  have htail : (ws 2).tail.length ≤ (ws 2).length := by
    rw [List.length_tail]
    exact Nat.sub_le _ _
  unfold installLayerReplyClock
  omega

open MultiTapeTM in
private theorem runsBetween_installLayerReply
    (pos : Fin (input.length + 2)) (ws : Fin 4 → List Bool) (output : List Bool)
    (hscratch : ws 3 = []) :
    RunsBetween installLayerReply (wordsCfgAt input pos (some ()) ws output)
      (wordsCfgAt input pos (some ()) (installedLayerReplyWords ws) output)
      (installLayerReplyClock ws) (4 * (installLayerReplyClock ws + 1)) := by
  let start := wordsCfgAt input pos (some ()) ws output
  let blank := Function.update (Function.update ws 0 []) 1 []
  let tagged := Function.update blank 1 ((ws 2).take 1)
  let done := installedLayerReplyWords ws
  let clock := installLayerReplyClock ws
  have hclear := runsBetween_clearWorkTapes ([0, 1] : List (Fin 4)) (by decide)
    start ws (fun _ => 0) (fun _ => 0) (by intro i hi; simp [start, wordsCfgAt])
    (by intro i hi; rfl) (by intro i hi; exact Nat.zero_le _)
  have hclearTime :
      (([0, 1] : List (Fin 4)).map fun i => 0 + 2 + 3 * ((ws i).length + 1)).sum + 1 =
        3 * (ws 0).length + 3 * (ws 1).length + 11 := by simp; omega
  have hcleared : ({ start with
      workTapes := fun i => if i ∈ ([0, 1] : List (Fin 4)) then fun _ => none else start.workTapes i
      workTapePos := fun i => if i ∈ ([0, 1] : List (Fin 4)) then 0 else start.workTapePos i } :
        Cfg 4 Bool Unit input) = wordsCfgAt input pos (some ()) blank output := by
    refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl <;>
      fin_cases i <;> simp [start, wordsCfgAt, blank]
  dsimp only at hclear
  rw [hcleared, hclearTime] at hclear
  have hFlag := (Encodings.headT (some true)).transformsWordsAt_projectWorkWord true
    rootFlagProjectionTapes input pos.val blank
    (by change blank 1 = []; simp [blank]) (by change blank 3 = []; simp [blank, hscratch])
  have hFlag' :
      TransformsWordsAt ((Encodings.headT (some true)).projectWorkWord true rootFlagProjectionTapes)
        input pos.val pos.val blank tagged []
        (4 * (ws 2).length + ((ws 2).take 1).length + 14)
        (2 * (ws 2).length + 2 * ((ws 2).take 1).length + 18 + (4 - 3)) := by
    have hsrc : blank (rootFlagProjectionTapes 1) = ws 2 := by
      change blank 2 = ws 2
      simp [blank]
    dsimp only at hFlag
    rw [hsrc, Encodings.headT_some_true_run] at hFlag
    exact hFlag
  have hTail := (Encodings.headT (some false)).transformsWordsAt_projectWorkWord true
    rootPayloadProjectionTapes input pos.val tagged
    (by change tagged 0 = []; simp [tagged, blank])
    (by change tagged 3 = []; simp [tagged, blank, hscratch])
  have hTail' :
      TransformsWordsAt
        ((Encodings.headT (some false)).projectWorkWord true rootPayloadProjectionTapes)
        input pos.val pos.val tagged done []
        (4 * (ws 2).length + (ws 2).tail.length + 14)
        (2 * (ws 2).length + 2 * (ws 2).tail.length + 18 + (4 - 3)) := by
    have hsrc : tagged (rootPayloadProjectionTapes 1) = ws 2 := by
      change tagged 2 = ws 2
      simp [tagged, blank]
    dsimp only at hTail
    rw [hsrc, Encodings.headT_some_false_run] at hTail
    have he : Function.update tagged (rootPayloadProjectionTapes 0) (ws 2).tail = done := by
      change Function.update tagged 0 (ws 2).tail = done
      funext i
      fin_cases i <;> simp [done, installedLayerReplyWords, tagged, blank]
    rw [he] at hTail
    exact hTail
  have hfull := hclear.seq
    ((runsBetween_of_wordsAt output hFlag').seq (runsBetween_of_wordsAt output hTail'))
  exact RunsBetween.of_runFrom hfull.1

open MultiTapeTM in
private noncomputable def installLayerReplyAux {m : ℕ} (e : Fin 4 ↪ Fin m) :
    CountingAuxPDA m Bool Bool InstallLayerReplyState :=
  ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (installLayerReply.extendTapes e))

open MultiTapeTM in
/-- Install the optional reply without touching the stack, the input cursor or any unselected
tape. A present reply yields a true eligibility cell and stores just the reversed root word. -/
private theorem installLayerReplyAux_runBranch {m : ℕ} (e : Fin 4 ↪ Fin m)
    (pos : Fin (input.length + 2)) (ws : Fin 4 → List Bool)
    (output stack : List Bool) (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ)
    (answer : Option (List Bool)) (hreply : ws 2 = encSilentOption encBits answer)
    (hscratch : ws 3 = []) :
    let machine := installLayerReplyAux e
    let start := embed e (wordsCfgAt input pos (some machine.q₀) ws output) cells heads
    let finish := embed e (wordsCfgAt input pos (none : Option InstallLayerReplyState)
      (installedLayerReplyWords ws) output) cells heads
    machine.HaltsWithin (installLayerReplyClock ws) ⟨start, stack⟩ ∧
      (∃! trace, trace.length ≤ installLayerReplyClock ws ∧
        machine.runBranch ⟨start, stack⟩ trace = some ⟨finish, stack⟩) ∧
      finish.workTapeSymbols (e 1) = (if answer.isSome then some true else none) ∧
      finish.workTapes (e 0) = tapeOfList (answer.getD []) := by
  intro machine start finish
  let clk := installLayerReplyClock ws
  let tm := installLayerReply.extendTapes e
  let before := wordsCfgAt input pos (some installLayerReply.q₀) ws output
  let after := wordsCfgAt input pos (none : Option InstallLayerReplyState)
    (installedLayerReplyWords ws) output
  have hm : machine.q₀ = installLayerReply.q₀ := by
    simp [machine, installLayerReplyAux, ofMultiTapeCTM, MultiTapeCTM.ofDeterministic,
      MultiTapeTM.extendTapes, MultiTapeTM.adapt]
  have hrun : tm.runFrom start clk = finish := by
    change tm.runFrom
      (embed e (wordsCfgAt input pos (some machine.q₀) ws output) cells heads) clk = _
    rw [hm]
    change tm.runFrom (embed e before cells heads) clk = embed e after cells heads
    rw [runFrom_extendTapes_embed]
    exact congrArg (fun c => embed e c cells heads)
      (runsBetween_installLayerReply pos ws output hscratch).1
  obtain ⟨hc, trace, hr, hUnique⟩ :=
    deterministicAux_runFrom tm ⟨start, stack⟩ finish hrun rfl
  refine ⟨hc, ⟨trace, ⟨hc.length_le hr, hr⟩, ?_⟩, ?_, ?_⟩
  · intro other h
    exact (hUnique other _ h.2 rfl).1
  · change (embed e after cells heads).workTapeSymbols (e 1) = _
    rw [embed_workTapeSymbols_embed]
    change tapeOfList (installedLayerReplyWords ws 1) 0 = _
    cases answer <;> simp [installedLayerReplyWords, hreply, tapeOfList_zero, encBits_apply]
  · change (embed e after cells heads).workTapes (e 0) = _
    rw [embed_workTapes_embed]
    change tapeOfList (installedLayerReplyWords ws 0) = _
    cases answer <;> simp [installedLayerReplyWords, hreply, encBits_apply]

private noncomputable def prepareLayerReply {m : ℕ} (e : Fin 4 ↪ Fin m) (prefixTape : Fin m) :=
  (installLayerReplyAux e).seq (clearReplayReplyAux (e 2) prefixTape)

open MultiTapeTM in
/-- Copy the eligibility flag and root from the buffer, then return the callback's scratch
tapes to their entry contents and head positions. -/
private theorem prepareLayerReply_runBranch {m : ℕ} (e : Fin 4 ↪ Fin m)
    (prefixTape : Fin m) (pre : List Bool) (hsep : prefixTape ∉ Set.range e)
    (pos : Fin (input.length + 2)) (ws : Fin 4 → List Bool)
    (output stack : List Bool) (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ)
    (hpre : cells prefixTape = fun z => tapeOfList pre (z - 1))
    (hprePos : heads prefixTape = 1)
    (answer : Option (List Bool)) (hreply : ws 2 = encSilentOption encBits answer)
    (hscratch : ws 3 = []) :
    let machine := prepareLayerReply e prefixTape
    let raw := embed e (wordsCfgAt input pos (some ()) ws output) cells heads
    let installed := embed e (wordsCfgAt input pos (none : Option InstallLayerReplyState)
      (installedLayerReplyWords ws) output) cells heads
    let entry := Sequential.start machine (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)
    let finish := ⟨(clearedReplayReply (e 2) prefixTape installed).withState none, stack⟩
    let clock := installLayerReplyClock ws + replayReplyClearClock (ws 2) pre
    machine.HaltsWithin clock entry ∧
      (∃! trace, machine.runBranch entry trace = some finish) ∧
      finish.tapes.workTapeSymbols (e 1) = (if answer.isSome then some true else none) := by
  intro machine raw installed entry finish clock
  let install := installLayerReplyAux e
  let scrub := clearReplayReplyAux (e 2) prefixTape
  let start : AuxPDA.Cfg m Bool Bool _ input := ⟨raw.withState (some install.q₀), stack⟩
  let middle : AuxPDA.Cfg m Bool Bool _ input := ⟨installed, stack⟩
  obtain ⟨hc, ⟨before, ⟨_, hb⟩, _⟩, hflag, _⟩ := installLayerReplyAux_runBranch
    e pos ws output stack cells heads answer hreply hscratch
  have hb' : install.runBranch start before = some middle := hb
  have hh : middle.Halted := rfl
  have hdet := ofDeterministic_actions_length_le_one (input := input) (Stack := Bool)
    (installLayerReply.extendTapes e)
  have hne : e 2 ≠ prefixTape := fun he => hsep ⟨2, he⟩
  obtain ⟨hclear, ⟨after, ha, _⟩⟩ := clearReplayReplyAux_runBranch (e 2) prefixTape hne
    middle (ws 2) pre
    (by
      change installed.workTapes (e 2) = _
      rw [embed_workTapes_embed]
      change tapeOfList (installedLayerReplyWords ws 2) = _
      simp [installedLayerReplyWords])
    (by
      change installed.workTapes prefixTape = _
      rw [embed_workTapes_of_notMem_range _ _ _ _ hsep]
      exact hpre)
    (by
      change installed.workTapePos (e 2) = _
      rw [embed_workTapePos_embed]
      rfl)
    (by
      change installed.workTapePos prefixTape = _
      rw [embed_workTapePos_of_notMem_range _ _ _ _ hsep]
      exact hprePos)
  have he : entry = Sequential.left scrub start := by
    exact Sequential.start_seq install scrub _
  rw [he]
  have hrun := Sequential.runBranch_append install scrub hb' hh ha
  have hfull : machine.runBranch (Sequential.left scrub start) (before ++ after) =
      some finish := hrun
  refine ⟨?_, ⟨before ++ after, hfull, ?_⟩, ?_⟩
  · change install.HaltsWithin (installLayerReplyClock ws) start at hc
    exact Sequential.haltsWithin_left_of_deterministic_first install scrub hdet hc hb' hh hclear
  · intro other hother
    exact runBranch_unique_of_actions_length_le_one _ (seq_actions_length_le_one _ _ hdet
      (ofDeterministic_actions_length_le_one _)) hother hfull rfl rfl
  · have hne' : e 1 ≠ prefixTape := fun he => hsep ⟨1, he⟩
    have hi : e 1 ∉ [e 2, prefixTape] := by
      simp [e.injective.ne (by decide : (1 : Fin 4) ≠ 2), hne']
    change (if e 1 ∈ [e 2, prefixTape] then fun _ => none else installed.workTapes (e 1))
      (installed.workTapePos (e 1)) = _
    rw [ite_eq_right hi]
    exact hflag

private noncomputable def installAndChooseLayerGate {m : ℕ} {Phase : Bool → Type}
    (e : Fin 4 ↪ Fin m) (prefixTape : Fin m)
    (phase : (choose : Bool) → CountingAuxPDA m Bool Bool (Phase choose)) :=
  (prepareLayerReply e prefixTape).seq (layerGateVisit (e 1) phase)

open MultiTapeTM in
/-- The cursor reply is installed before an occurrence can select a phase. The installation
is a fixed deterministic prefix, and only a present reply enables the replay phase. -/
private theorem installAndChooseLayerGate_correct {m : ℕ} {Phase : Bool → Type}
    (e : Fin 4 ↪ Fin m) (prefixTape : Fin m)
    (pre : List Bool) (hsep : prefixTape ∉ Set.range e)
    (phase : (choose : Bool) → CountingAuxPDA m Bool Bool (Phase choose))
    (pos : Fin (input.length + 2)) (ws : Fin 4 → List Bool)
    (output stack : List Bool) (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ)
    (hpre : cells prefixTape = fun z => tapeOfList pre (z - 1))
    (hprePos : heads prefixTape = 1)
    (answer : Option (List Bool)) (hreply : ws 2 = encSilentOption encBits answer)
    (hscratch : ws 3 = []) (phaseClock : ℕ) :
    let install := prepareLayerReply e prefixTape
    let select := layerGateVisit (e 1) phase
    let raw := embed e (wordsCfgAt input pos (some ()) ws output) cells heads
    let entry := Sequential.start install (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)
    let installed := embed e (wordsCfgAt input pos (none : Option InstallLayerReplyState)
      (installedLayerReplyWords ws) output) cells heads
    let middle := ⟨(clearedReplayReply (e 2) prefixTape installed).withState
      (none : Option (InstallLayerReplyState ⊕ ClearWorkTapesState [e 2, prefixTape])), stack⟩
    let cost := installLayerReplyClock ws + replayReplyClearClock (ws 2) pre
    let machine := installAndChooseLayerGate e prefixTape phase
    let start := Sequential.left select entry
    ∃ beforeTrace,
      ((phase false).HaltsWithin phaseClock (Dispatch.start phase false middle) →
        (answer.isSome = true → (phase true).HaltsWithin phaseClock
          (Dispatch.start phase true middle)) →
        machine.HaltsWithin (cost + (phaseClock + 1)) start) ∧
      (∀ trace (final : AuxPDA.Cfg m Bool Bool (Option (Σ choose, Phase choose)) input),
        final.Halted →
        (machine.runBranch start trace = some (Sequential.right final) ↔
          ∃ (take : Bool) (rest : List ℕ) (out : AuxPDA.Cfg m Bool Bool (Phase take) input),
            (take = true → answer.isSome = true) ∧
            trace = beforeTrace ++ ((if take then 1 else 0) :: rest) ∧
            (phase take).runBranch (Dispatch.start phase take middle) rest = some out ∧
            Dispatch.embed take out = final)) ∧
      ∀ {r q : ℕ}, (∀ i, |entry.tapes.workTapePos i| ≤ (r : ℤ)) →
        (∀ take, (take = true → answer.isSome = true) →
          ∀ trace out, (phase take).runBranch (Dispatch.start phase take middle) trace =
            some out → ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (max (r + cost) q : ℕ) := by
  intro install select raw entry installed middle cost machine start
  obtain ⟨hc, ⟨beforeTrace, hrun, _⟩, hflag⟩ :=
    prepareLayerReply_runBranch e prefixTape pre hsep pos ws output stack cells heads
      hpre hprePos answer hreply hscratch
  have hdet : ∀ c : AuxPDA.Cfg m Bool Bool _ input, (install.actions c).length ≤ 1 :=
    seq_actions_length_le_one _ _
      (ofDeterministic_actions_length_le_one (installLayerReply.extendTapes e))
      (ofDeterministic_actions_length_le_one (clearWorkTapes Bool [e 2, prefixTape]))
  have hmid : middle.Halted := rfl
  change install.runBranch entry beforeTrace = some middle at hrun
  have hlen := hc.length_le hrun
  have hflag' : middle.tapes.workTapeSymbols (e 1) = some true ↔ answer.isSome = true := by
    change (clearedReplayReply (e 2) prefixTape installed).workTapeSymbols (e 1) =
      (if answer.isSome then some true else none) at hflag
    change (clearedReplayReply (e 2) prefixTape installed).workTapeSymbols (e 1) = some true ↔ _
    rw [hflag]
    cases answer <;> simp
  refine ⟨beforeTrace, ?_, ?_, ?_⟩
  · intro hskip hreplay
    have hselect : select.HaltsWithin (phaseClock + 1) (Sequential.start select middle) :=
      layerGateVisit_haltsWithin (e 1) phase middle phaseClock hskip
        (fun hf => hreplay (hflag'.mp hf))
    exact Sequential.haltsWithin_left_of_deterministic_first install select hdet hc hrun hmid
      hselect
  · intro trace final hf
    change (install.seq select).runBranch (Sequential.left select entry) trace =
      some (Sequential.right final) ↔ _
    rw [Sequential.runBranch_eq_some_iff_after_deterministic_first install select hdet
      hrun hmid final hf trace]
    constructor
    · rintro ⟨after, rfl, hs⟩
      cases after with
      | nil =>
        have he : Sequential.start select middle = final := Option.some.inj hs
        subst final
        contradiction
      | cons index rest =>
        obtain ⟨take, tail, out, ht, he, hr, rfl⟩ :=
          (layerGateVisit_runBranch_cons_iff (e 1) phase middle (index :: rest)
            (List.cons_ne_nil _ _) final).mp hs
        exact ⟨take, tail, out, fun h => hflag'.mp (ht h),
          congrArg (beforeTrace ++ ·) he, hr, rfl⟩
    · rintro ⟨take, rest, out, ht, rfl, hr, rfl⟩
      refine ⟨_, rfl, (layerGateVisit_runBranch_cons_iff (e 1) phase middle _
        (List.cons_ne_nil _ _) _).mpr ?_⟩
      exact ⟨take, rest, out, fun h => hflag'.mpr (ht h), rfl, hr, rfl⟩
  · intro r q hr hphase trace final htrace
    have bound := Sequential.abs_workTapePos_le_of_deterministic_first install select
      (n := cost) (q := max (r + cost) q) hdet hrun hmid hlen hr ?_ htrace
    · simpa only [max_eq_right (le_max_left (r + cost) q)] using bound
    · intro after out hafter
      cases after with
      | nil =>
        obtain rfl := Option.some.inj hafter
        exact fun i => (abs_workTapePos_le_of_length_le hrun hr hlen i).trans
          (Int.ofNat_le.mpr (le_max_left _ _))
      | cons index rest =>
        obtain ⟨take, tail, done, ht, _, hrunPhase, rfl⟩ :=
          (layerGateVisit_runBranch_cons_iff (e 1) phase middle (index :: rest)
            (List.cons_ne_nil _ _) out).mp hafter
        exact fun i => (hphase take (fun h => hflag'.mp (ht h)) tail done hrunPhase i).trans
          (Int.ofNat_le.mpr (le_max_right _ _))

open MultiTapeTM in
private noncomputable def queryAndChooseLayerGate {k m : ℕ} {Q : Type} {Phase : Bool → Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (framing : Fin 3 ↪ Fin m) (install : Fin 4 ↪ Fin m)
    (phase : (choose : Bool) → CountingAuxPDA m Bool Bool (Phase choose)) :=
  (frameReplayQuery tm query framing).seq
    (installAndChooseLayerGate install (query (Fin.last (k + 1))) phase)

open MultiTapeTM in
/-- Running the cursor query from the retained registers prefixes the same deterministic
trace to every visit. The only available steps after it are the certified skip and replay
steps for the queried gate. -/
private theorem queryAndChooseLayerGate_correct {k m : ℕ} {Q : Type} {Phase : Bool → Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (framing : Fin 3 ↪ Fin m) (e : Fin 4 ↪ Fin m)
    (hshared : framing 0 = query (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range framing)
    (hsource : e 2 = query (Fin.last k).castSucc)
    (hdisjoint : ∀ i : Fin 4, i ≠ 2 → e i ∉ Set.range query ∧ e i ∉ Set.range framing)
    (phase : (choose : Bool) → CountingAuxPDA m Bool Bool (Phase choose))
    (registers : LayerScanRegisters) (answer : Option (List Bool)) (clock space phaseClock : ℕ)
    (hquery : ReplayBufferedQuery tm input (encLayerScanRegisters registers)
      (encSilentOption encBits answer) clock space)
    (ws : Fin 4 → List Bool) (hanswer : ws 2 = encSilentOption encBits answer)
      (hscratch : ws 3 = [])
    (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) (stack : List Bool)
    (hblank : ∀ i : Fin (k + 1), cells (query i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (query i.castSucc) = 0)
    (hcells : ∀ i : Fin 4, i ≠ 2 → cells (e i) = tapeOfList (ws i))
    (hheads : ∀ i : Fin 4, i ≠ 2 → heads (e i) = 0) :
    let word := encLayerScanRegisters registers
    let pre := delimit word
    let raw := embed framing
      ((wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0]) cells heads
    let prefixTape := query (Fin.last (k + 1))
    let middle := ⟨embed e (wordsCfgAt input 0
      (none : Option (InstallLayerReplyState ⊕ ClearWorkTapesState [e 2, prefixTape]))
      (Function.update (installedLayerReplyWords ws) 2 []) []) raw.workTapes raw.workTapePos, stack⟩
    let cost := installLayerReplyClock ws + replayReplyClearClock (ws 2) pre
    let machine := queryAndChooseLayerGate tm query framing e phase
    let start := Sequential.start machine (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)
    let queryRadius (r : ℕ) := max (r + (6 * word.length + 15))
      (max 1 r + (space + (m - (k + 1 + 1))))
    ∃ beforeTrace,
      ((phase false).HaltsWithin phaseClock (Dispatch.start phase false middle) →
        (answer.isSome = true → (phase true).HaltsWithin phaseClock
          (Dispatch.start phase true middle)) →
        machine.HaltsWithin
          ((6 * word.length + 15 + clock) + (cost + (phaseClock + 1))) start) ∧
      (∀ trace (final : AuxPDA.Cfg m Bool Bool (Option (Σ choose, Phase choose)) input),
        final.Halted →
        (machine.runBranch start trace = some (Sequential.right (Sequential.right final)) ↔
          ∃ (take : Bool) (rest : List ℕ) (out : AuxPDA.Cfg m Bool Bool (Phase take) input),
            (take = true → answer.isSome = true) ∧
            trace = beforeTrace ++ ((if take then 1 else 0) :: rest) ∧
            (phase take).runBranch (Dispatch.start phase take middle) rest = some out ∧
            Dispatch.embed take out = final)) ∧
      ∀ {r q : ℕ}, (∀ i, |raw.workTapePos i| ≤ (r : ℤ)) →
        (∀ take, (take = true → answer.isSome = true) →
          ∀ trace out, (phase take).runBranch (Dispatch.start phase take middle) trace =
            some out → ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out → ∀ i,
          |out.tapes.workTapePos i| ≤ (max (queryRadius r + cost) q : ℕ) := by
  intro word pre raw prefixTape middle cost machine start queryRadius
  let packed := embed framing
    ((wordsCfgAt input 0 (some ()) ![pre, word, []] []).shift ![1, 0, 0]) cells heads
  let result := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
    (Function.update (fun _ => []) (Fin.last k) (encSilentOption encBits answer)) [])
  let buffered := embed query result packed.workTapes packed.workTapePos
  let choose := installAndChooseLayerGate e prefixTape phase
  let read := frameReplayQuery tm query framing
  obtain ⟨hclock, hdone, ⟨queryTrace, hrun, _⟩, hspan⟩ :=
    frameReplayQuery_runBranch tm query framing hshared hsep word (encSilentOption encBits answer)
      clock space hquery cells heads stack hblank hhead
  let readDone := Sequential.right
    (First := MarkWorkState ⊕ ((Unit × Option Bool × Bool ⊕ RewindState) ⊕ RewindWorkState) ⊕
      MarkWorkState) (⟨buffered, stack⟩ : AuxPDA.Cfg m Bool Bool _ input)
  let install := prepareLayerReply e prefixTape
  let selector := layerGateVisit (e 1) phase
  let ready := wordsCfgAt input 0 (some install.q₀) ws []
  let reply := encSilentOption encBits answer
  have hAnswer := replayQuery_outputWord (input := input) (Q := Q)
    query pre reply (delimit_ne_nil word)
    packed.workTapes packed.workTapePos
  have hAnswerHead := replayQuery_outputHead (input := input) (Q := Q)
    query pre (delimit_ne_nil word)
    (Function.update (fun _ => []) (Fin.last k) reply) packed.workTapes packed.workTapePos
  have hcells' (i : Fin 4) : buffered.workTapes (e i) = ready.workTapes i := by
    change _ = tapeOfList (ws i)
    by_cases hi : i = 2
    · subst i
      rw [hsource, hanswer]
      exact hAnswer
    · rw [embed_workTapes_of_notMem_range _ _ _ _ (hdisjoint i hi).1,
        embed_workTapes_of_notMem_range _ _ _ _ (hdisjoint i hi).2]
      exact hcells i hi
  have hheads' (i : Fin 4) : buffered.workTapePos (e i) = ready.workTapePos i := by
    change _ = 0
    by_cases hi : i = 2
    · subst i
      rw [hsource]
      exact hAnswerHead
    · rw [embed_workTapePos_of_notMem_range _ _ _ _ (hdisjoint i hi).1,
        embed_workTapePos_of_notMem_range _ _ _ _ (hdisjoint i hi).2]
      exact hheads i hi
  have hnormalized := InputPrefix.config_wordsCfg (input := input) pre (delimit_ne_nil word)
    (none : Option Q)
      (Function.update (fun _ => []) (Fin.last k) (encSilentOption encBits answer)) []
  have hdata : embed e ready buffered.workTapes buffered.workTapePos =
      buffered.withState (some install.q₀) := by
    rw [embed_eq_of_forall_embed e _ hcells' hheads']
    refine Cfg.ext rfl ?_ rfl rfl ?_
    · exact (congrArg Cfg.inputPos hnormalized).symm
    · exact (congrArg Cfg.output hnormalized).symm
  have hentry : Sequential.left selector
      (⟨embed e ready buffered.workTapes buffered.workTapePos, stack⟩ :
        AuxPDA.Cfg m Bool Bool _ input) = Sequential.start choose readDone := by
    rw [hdata]
    change Sequential.left selector (Sequential.start install readDone) =
      Sequential.start (install.seq selector) readDone
    exact (Sequential.start_seq install selector readDone).symm
  have hpreSep : prefixTape ∉ Set.range e := by
    rintro ⟨i, hi⟩
    by_cases he : i = 2
    · subst i
      exact Fin.castSucc_ne_last _ (query.injective (hsource.symm.trans hi))
    · exact (hdisjoint i he).1 ⟨_, hi.symm⟩
  obtain ⟨hpre, hprePos⟩ :=
    embed_inputPrefix_prefixTape (input := input) query pre (delimit_ne_nil word) (none : Option Q)
      (Function.update (fun _ => []) (Fin.last k) (encSilentOption encBits answer)) []
      packed.workTapes packed.workTapePos
  have hrestored : (clearedReplayReply (e 2) prefixTape buffered).withState (some ()) = raw := by
    rw [hsource]
    exact clearedFramedQuery_eq (Q := Q) query framing hshared hsep word
      (encSilentOption encBits answer)
      cells heads hblank hhead
  have hmiddle :
      (⟨(clearedReplayReply (e 2) prefixTape (embed e (wordsCfgAt input 0
        (none : Option InstallLayerReplyState) (installedLayerReplyWords ws) [])
        buffered.workTapes buffered.workTapePos)).withState none, stack⟩ : AuxPDA.Cfg _ Bool Bool
          (InstallLayerReplyState ⊕ ClearWorkTapesState [e 2, prefixTape]) input) = middle := by
    unfold middle
    congr 1
    rw [clearedReplayReply_embedWords _ _ _ hpreSep]
    rw [← hrestored]
    rfl
  obtain ⟨installTrace, hchoose, hselect, hchooseSpace⟩ :=
    installAndChooseLayerGate_correct e prefixTape pre hpreSep phase 0 ws [] stack
      buffered.workTapes buffered.workTapePos hpre hprePos answer hanswer hscratch phaseClock
  rw [hmiddle] at hselect hchooseSpace
  have hstart : start = Sequential.left choose (Sequential.start read
      (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)) := by
    exact Sequential.start_seq read choose _
  rw [hstart]
  have hdet := frameReplayQuery_actions_length_le_one (input := input) tm query framing
  refine ⟨queryTrace ++ installTrace, ?_, ?_, ?_⟩
  · intro hskip hreplay
    have hbound := hchoose (hmiddle ▸ hskip) (hmiddle ▸ hreplay)
    change choose.HaltsWithin _ (Sequential.left selector
      (⟨embed e ready buffered.workTapes buffered.workTapePos, stack⟩ :
        AuxPDA.Cfg m Bool Bool _ input)) at hbound
    rw [hentry] at hbound
    exact Sequential.haltsWithin_left_of_deterministic_first read choose hdet hclock hrun hdone
      hbound
  · intro trace final hf
    change (read.seq choose).runBranch (Sequential.left choose (Sequential.start read
      (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input))) trace =
      some (Sequential.right (Sequential.right final)) ↔ _
    have hfinal : (Sequential.right
        (First := InstallLayerReplyState ⊕ ClearWorkTapesState [e 2, prefixTape]) final).Halted :=
      Option.map_eq_none_iff.mpr hf
    rw [Sequential.runBranch_eq_some_iff_after_deterministic_first read choose hdet
      hrun hdone _ hfinal]
    constructor
    · rintro ⟨after, rfl, hafter⟩
      have hr := (hselect after final hf).mp (hentry.symm ▸ hafter)
      obtain ⟨take, rest, out, ht, rfl, hp, he⟩ := hr
      exact ⟨take, rest, out, ht, List.append_assoc _ _ _ |>.symm, hp, he⟩
    · rintro ⟨take, rest, out, ht, rfl, hp, he⟩
      refine ⟨installTrace ++ ((if take then 1 else 0) :: rest), List.append_assoc _ _ _, ?_⟩
      have hr := (hselect _ final hf).mpr ⟨take, rest, out, ht, rfl, hp, he⟩
      exact hentry ▸ hr
  · intro r q hraw hphase trace out htrace
    have hread := hspan hraw
    apply Sequential.runBranch_workTapePos read choose
      (Sequential.start read (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input))
      (P := fun pos => ∀ i, |pos i| ≤ (max (queryRadius r + cost) q : ℕ))
      _ _ htrace
    · intro indices other hother i
      exact (hread indices other hother i).trans (Int.ofNat_le.mpr
        ((Nat.le_add_right _ _).trans (le_max_left _ _)))
    · intro indices other hother hhalt after final hafter
      have he := runBranch_unique_of_actions_length_le_one read hdet hother hrun hhalt hdone
      rw [he, hrun, Option.some.injEq] at hother
      subst other
      change choose.runBranch (Sequential.start choose readDone) after = some final at hafter
      rw [← hentry] at hafter
      have hready (i : Fin m) :
          |(embed e ready buffered.workTapes buffered.workTapePos).workTapePos i| ≤
            (queryRadius r : ℤ) := by
        rw [hdata]
        exact hread queryTrace readDone hrun i
      exact hchooseSpace hready hphase after final hafter

/-- The layer reserves an eligibility cell and installation scratch after the replay tapes.
The buffered query's answer supplies the flag and the root word. -/
private def layerGateInstallLayout {core capacity : ℕ} (root : Fin core) :
    Fin 4 ↪ Fin (core + 2 + 4 + capacity) :=
  ⟨![⟨root.val, by have := root.isLt; omega⟩, ⟨core, by omega⟩,
    ⟨core + 5, by omega⟩, ⟨core + 1, by omega⟩], by
    intro i j he
    have hv := congrArg Fin.val he
    have h0 : root.val ≠ core := Nat.ne_of_lt root.isLt
    have h1 : root.val ≠ core + 1 := by have := root.isLt; omega
    have h5 : root.val ≠ core + 5 := by have := root.isLt; omega
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (by simp [h0, h1, h5, h0.symm, h1.symm, h5.symm] at hv)⟩

private def layerScanPhase {q : ℕ} {Skip Visit : Type}
    (skip : CountingAuxPDA q Bool Bool Skip) (visit : CountingAuxPDA q Bool Bool Visit) :
    (take : Bool) → CountingAuxPDA q Bool Bool (if take then Visit else Skip)
  | false => skip
  | true => visit

open MultiTapeTM in
/-- A native layer step reads the current cursor, prepares the reply, and selects a skip
or a fresh root replay followed by conditional tallying. All callbacks share the scratch bank. -/
private noncomputable def nativeLayerScanGate
    {core capacity kc ks kz kr : ℕ} {Qc Qs Qz Qr Replay : Type}
    (replay : CountingAuxPDA core Bool Bool Replay) (layout : ReplayVisitLayout core)
    (cursorTM : MultiTapeTM (kc + 1) Bool Qc) (skipTM : MultiTapeTM (ks + 1) Bool Qs)
    (resetTM : MultiTapeTM (kz + 1) Bool Qz) (recordTM : MultiTapeTM (kr + 1) Bool Qr)
    (hc : kc ≤ capacity) (hs : ks ≤ capacity) (hz : kz ≤ capacity) (hr : kr ≤ capacity) :
    Σ State : Type, CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool State :=
  let kept : Fin core ↪ Fin (core + 2) := Fin.castLEEmb (by omega)
  let reset := resetNativeLayerReplayWeight resetTM hz (kept layout.weight)
  let visit := reset.seq (replayAndRecordNativeLayerSlot replay kept layout.gate.status
    layout.weight recordTM hr)
  let skip := skipNativeLayerSlot (base := core + 2) skipTM hs
  let machine := queryAndChooseLayerGate
    (Phase := fun take => if take then layerMachineState visit else layerMachineState skip)
    cursorTM (layerQueryLayout (core + 2) capacity kc hc)
    (layerFrameLayout (core + 2) capacity) (layerGateInstallLayout layout.gate.frame)
    (@layerScanPhase _ (layerMachineState skip) (layerMachineState visit) skip visit)
  ⟨_, machine⟩

private def layerScanFlag {core : ℕ} : Fin (core + 2) :=
  ⟨core, by omega⟩

private def nativeLayerScanGuard {m : ℕ} (status more : Fin m) (_ : Option Bool)
    (work : Fin m → Option Bool) (_ : Option Bool) : Bool :=
  (work status == some true) && (work more == some true)

private theorem nativeLayerScanGuard_test {m : ℕ} {S : Type} (status more : Fin m)
    (cfg : AuxPDA.Cfg m Bool Bool S input) :
    Loop.test (nativeLayerScanGuard status more) cfg = true ↔
      cfg.tapes.workTapeSymbols status = some true ∧
        cfg.tapes.workTapeSymbols more = some true := by
  simp [Loop.test, nativeLayerScanGuard]

open MultiTapeTM in
/-- Refresh the numeric cursor's guard only after a successful gate step. A failed replay
closes the guard through its status, independently of the cursor. -/
private noncomputable def nativeLayerScanBody {core capacity km : ℕ} {GateStep Qm : Type}
    (gate : CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool GateStep) (status : Fin core)
    (moreTM : MultiTapeTM (km + 1) Bool Qm) (hm : km ≤ capacity) :=
  let lift : Fin core ↪ Fin (core + 2 + 4 + capacity) := Fin.castLEEmb (by omega)
  finishLayerStepIfSuccessful gate (lift status)
    (writeNativeLayerMore moreTM hm (layerScanFlag (core := core)))

open MultiTapeTM in
/-- The repeated scan visits indexed slots until the cursor reaches the gate count or a
replay rejects. The caller prepares the initial scan register and its guard bit. -/
private noncomputable def runNativeLayerScan {core capacity km : ℕ} {GateStep Qm : Type}
    (gate : CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool GateStep) (status : Fin core)
    (moreTM : MultiTapeTM (km + 1) Bool Qm) (hm : km ≤ capacity) :=
  let lift : Fin core ↪ Fin (core + 2 + 4 + capacity) := Fin.castLEEmb (by omega)
  let more := layerRegisterStoreLayout (core + 2) capacity (layerScanFlag (core := core)).castSucc 0
  (nativeLayerScanBody gate status moreTM hm).repeatWhile (nativeLayerScanGuard (lift status) more)

open MultiTapeTM in
/-- Assemble the cursor, skip, reset, record, and guard callbacks into the repeated scan. -/
private noncomputable def nativeLayerScan {core capacity kc ks kz kr km : ℕ}
    {Replay Qc Qs Qz Qr Qm : Type}
    (replay : CountingAuxPDA core Bool Bool Replay) (layout : ReplayVisitLayout core)
    (cursorTM : MultiTapeTM (kc + 1) Bool Qc) (skipTM : MultiTapeTM (ks + 1) Bool Qs)
    (resetTM : MultiTapeTM (kz + 1) Bool Qz) (recordTM : MultiTapeTM (kr + 1) Bool Qr)
    (moreTM : MultiTapeTM (km + 1) Bool Qm)
    (hc : kc ≤ capacity) (hs : ks ≤ capacity) (hz : kz ≤ capacity) (hr : kr ≤ capacity)
    (hm : km ≤ capacity) :
    Σ State : Type, CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool State :=
  let gate := nativeLayerScanGate replay layout cursorTM skipTM resetTM recordTM hc hs hz hr
  let scan := runNativeLayerScan gate.2 layout.gate.status moreTM hm
  ⟨_, scan⟩

open MultiTapeTM in
private theorem nativeLayerScan_finite {core capacity kc ks kz kr km : ℕ}
    {Replay Qc Qs Qz Qr Qm : Type}
    [Finite Replay] [Finite Qc] [Finite Qs] [Finite Qz] [Finite Qr] [Finite Qm]
    (replay : CountingAuxPDA core Bool Bool Replay) (layout : ReplayVisitLayout core)
    (cursorTM : MultiTapeTM (kc + 1) Bool Qc) (skipTM : MultiTapeTM (ks + 1) Bool Qs)
    (resetTM : MultiTapeTM (kz + 1) Bool Qz) (recordTM : MultiTapeTM (kr + 1) Bool Qr)
    (moreTM : MultiTapeTM (km + 1) Bool Qm)
    (hc : kc ≤ capacity) (hs : ks ≤ capacity) (hz : kz ≤ capacity) (hr : kr ≤ capacity)
    (hm : km ≤ capacity) :
    Finite
      (nativeLayerScan replay layout cursorTM skipTM resetTM recordTM moreTM hc hs hz hr hm).1 := by
  let finiteOption {A : Type} (h : Finite A) : Finite (Option A) := by
    let := h
    infer_instance
  change Finite (Option (_ ⊕ Option (Σ b : Bool, LayerContinuationState _ b)))
  dsimp only [nativeLayerScanGate, layerMachineState]
  simp only [ite_true]
  repeat' first
    | exact inferInstance
    | apply finiteOption
    | refine @Finite.instSum _ _ ?_ ?_
    | refine @Finite.instSigma Bool _ inferInstance ?_
      intro b
      first
      | exact layerContinuationState_finite b
      | cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true]

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
