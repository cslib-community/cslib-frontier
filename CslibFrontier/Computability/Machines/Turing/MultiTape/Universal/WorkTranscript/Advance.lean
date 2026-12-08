/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Control
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.CopyWord
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Tactic.FinCases

/-!
# Advancing transcript control

Use the selected response to move the input cursor, record the next state, and update the
first two output symbols. These phases only operate on registers bounded by the description,
even when the full output or the transcript has grown.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib Cslib.Encoding

/-- The projections share the response tape used to pack the output request. -/
public structure ResponseControlTapes (K stateScratch moveScratch outputScratch : ℕ) where
  /-- Registers for the next-state projection. -/
  stateRegs : Fin (stateScratch + 3) ↪ Fin K
  /-- Registers for the movement projection. -/
  moveRegs : Fin (moveScratch + 3) ↪ Fin K
  /-- The old output prefix, response, packing marker and packed request. -/
  pack : Fin 4 ↪ Fin K
  /-- Registers for the next output prefix. -/
  outputRegs : Fin (outputScratch + 3) ↪ Fin K
  /-- The same response supplies the next state and the output request. -/
  stateSource : stateRegs (Fin.natAdd (stateScratch + 1) (0 : Fin 2)) = pack 1
  /-- The same response supplies the input direction. -/
  moveSource : moveRegs (Fin.natAdd (moveScratch + 1) (0 : Fin 2)) = pack 1
  /-- The state result does not interfere with the movement projection. -/
  stateFrame : stateRegs ((Fin.last stateScratch).castAdd 2) ∉ Set.range moveRegs
  /-- The output update reads registers unaffected by the two earlier projections. -/
  outputFrame : ∀ i ∈ Set.range pack ∪ Set.range outputRegs,
    i ≠ stateRegs ((Fin.last stateScratch).castAdd 2) ∧
      i ≠ moveRegs ((Fin.last moveScratch).castAdd 2)
  /-- The output encoder reads the packed request. -/
  outputSource : outputRegs (Fin.natAdd (outputScratch + 1) (0 : Fin 2)) = pack 3
  /-- The previous prefix is separate from all registers used by the projections. -/
  priorSeparate : pack 0 ∉ Set.range stateRegs ∪ Set.range moveRegs ∪ Set.range outputRegs

/-- The state, movement and output registers, including the shared inputs. -/
@[expose] public def ResponseControlTapes.registers {K s m o : ℕ}
    (layout : ResponseControlTapes K s m o) : Set (Fin K) :=
  Set.range layout.stateRegs ∪ Set.range layout.moveRegs ∪ Set.range layout.pack ∪
    Set.range layout.outputRegs

/-- Allocate the advance phase around a response and a previous output prefix in the
existing block. Its scratch, markers, and result words are in fresh slots. -/
public theorem ResponseControlTapes.exists_standard {b : ℕ} (prior response : Fin b)
    (h : prior ≠ response) (s m o : ℕ) :
    let n := s + m + o
    let base : Fin b ↪ Fin (n + (b + 8)) := (Fin.castAddEmb 8).trans (Fin.natAddEmb n)
    ∃ layout : ResponseControlTapes (n + (b + 8)) s m o,
      layout.pack 0 = base prior ∧ layout.pack 1 = base response ∧
      layout.pack 1 ∉ Set.range layout.outputRegs ∧
      ∀ i ∈ layout.registers, ∀ j, i = base j → j = prior ∨ j = response := by
  intro n base
  let old : Fin b ↪ Fin (b + 8) := Fin.castAddEmb 8
  let new : Fin 8 ↪ Fin (b + 8) := Fin.natAddEmb b
  let fixed : Fin (b + 8) ↪ Fin (n + (b + 8)) := Fin.natAddEmb n
  let S : Fin s ↪ Fin n := (Fin.castAddEmb m).trans (Fin.castAddEmb o)
  let M : Fin m ↪ Fin n := (Fin.natAddEmb s).trans (Fin.castAddEmb o)
  let O : Fin o ↪ Fin n := Fin.natAddEmb (s + m)
  have separate (i : Fin 8) (j : Fin b) : new i ≠ old j := (Fin.castAdd_ne_natAdd j i).symm
  let state := threeTapes (new 0) (old response) (new 3)
    (separate _ _) (new.injective.ne (by decide)) (separate _ _).symm
  let move := threeTapes (new 1) (old response) (new 4)
    (separate _ _) (new.injective.ne (by decide)) (separate _ _).symm
  let output := (⟨![2, 5, 7], by decide⟩ : Fin 3 ↪ Fin 8).trans new
  let pair := (Function.Embedding.embFinTwo h).trans old
  let tail := (⟨![6, 5], by decide⟩ : Fin 2 ↪ Fin 8).trans new
  let pack := Fin.Embedding.append (x := pair) (y := tail) (by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact separate _ _ hj)
  let layout : ResponseControlTapes (n + (b + 8)) s m o := by
    refine {
      stateRegs := onWordsTapes S state
      moveRegs := onWordsTapes M move
      pack := pack.trans fixed
      outputRegs := onWordsTapes O output
      stateSource := onWordsTapes_source S state
      moveSource := onWordsTapes_source M move
      stateFrame := ?_
      outputFrame := ?_
      outputSource := onWordsTapes_source O output
      priorSeparate := ?_ }
    · rintro ⟨i, hi⟩
      rw [onWordsTapes_target] at hi
      apply onWordsTapes_avoids M move (new 0) _ i hi
      intro j
      fin_cases j
      · exact new.injective.ne (by decide)
      · exact (separate _ _).symm
      · exact new.injective.ne (by decide)
    · intro i hi
      rw [onWordsTapes_target, onWordsTapes_target]
      rcases hi with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · constructor <;> apply fixed.injective.ne <;> fin_cases j
        all_goals first | exact (separate _ _).symm | exact new.injective.ne (by decide)
      · constructor <;> apply onWordsTapes_avoids O output <;> intro j <;> fin_cases j <;>
          exact new.injective.ne (by decide)
    · rintro ((⟨j, hj⟩ | ⟨j, hj⟩) | ⟨j, hj⟩)
      · apply onWordsTapes_avoids S state (old prior) _ j hj
        intro i
        fin_cases i
        · exact separate _ _
        · exact old.injective.ne h.symm
        · exact separate _ _
      · apply onWordsTapes_avoids M move (old prior) _ j hj
        intro i
        fin_cases i
        · exact separate _ _
        · exact old.injective.ne h.symm
        · exact separate _ _
      · exact onWordsTapes_avoids O output (old prior) (fun k => separate _ _) j hj
  have reach {k : ℕ} (scratch : Fin k ↪ Fin n) (ports : Fin 3 ↪ Fin (b + 8))
      (hp : ∀ i j, ports i = old j → j = prior ∨ j = response)
      (i : Fin (k + 3)) (j : Fin b) (he : onWordsTapes scratch ports i = base j) :
      j = prior ∨ j = response := by
    induction i using Fin.addCases with
    | left i =>
      rw [onWordsTapes_left] at he
      exact (Fin.castAdd_ne_natAdd (scratch i) (old j) he).elim
    | right i =>
      rw [onWordsTapes_right] at he
      exact hp i j (fixed.injective he)
  refine ⟨layout, rfl, rfl, ?_, ?_⟩
  · rintro ⟨i, hi⟩
    exact onWordsTapes_avoids O output (old response) (fun k => separate _ _) i hi
  · rintro _ (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) j hj
    · apply reach S state ?_ i j hj
      intro i j hh
      fin_cases i
      · exact (separate _ _ hh).elim
      · exact Or.inr (old.injective hh).symm
      · exact (separate _ _ hh).elim
    · apply reach M move ?_ i j hj
      intro i j hh
      fin_cases i
      · exact (separate _ _ hh).elim
      · exact Or.inr (old.injective hh).symm
      · exact (separate _ _ hh).elim
    · have he := fixed.injective hj
      fin_cases i
      · exact Or.inl (old.injective he).symm
      · exact Or.inr (old.injective he).symm
      · exact (separate _ _ he).elim
      · exact (separate _ _ he).elim
    · exact (onWordsTapes_avoids O output (old j) (fun i => separate _ _) i hj).elim

/-- The buffered prefix contains only bounded output symbols after appending a response. -/
public theorem mem_advanceOutputPrefix_le (d : Desc) (k : Key) (prior : List ℕ)
    (hprior : ∀ a ∈ prior, a ≤ descLen d) (a : ℕ)
    (ha : a ∈ ((prior ++ ((lookupAction (d, k)).elim none Act.output).toList).take 2)) :
    a ≤ descLen d := by
  let response := lookupAction (d, k)
  rcases List.mem_append.mp (List.mem_of_mem_take ha) with hp | hm
  · exact hprior a hp
  · change a ∈ (response.elim none Act.output).toList at hm
    cases h : response with
    | none =>
      rw [h] at hm
      exact nomatch hm
    | some a' =>
      obtain ⟨entry, hentry, rfl⟩ := exists_entry_of_lookupAction h
      rw [h] at hm
      have he : entry.2.output = some a := Option.mem_toList.mp hm
      simpa only [he, Option.getD_some] using output_le hentry

/-- The successor state selected by a lookup fits inside the description. -/
public theorem lookupAction_state_getD_le (d : Desc) (k : Key) :
    ((lookupAction (d, k)).elim none Act.state).getD 0 ≤ descLen d := by
  cases h : lookupAction (d, k) with
  | none => exact Nat.zero_le _
  | some a =>
    obtain ⟨entry, hentry, rfl⟩ := exists_entry_of_lookupAction h
    exact state_le hentry

/-- The response and the words it generates are bounded by the description length. -/
public theorem responseLengths_le (d : Desc) (k : Key) (prior : List ℕ)
    (hlen : prior.length ≤ 2) (hprior : ∀ a ∈ prior, a ≤ descLen d) :
    let response := lookupAction (d, k)
    let size := 12 * (descLen d + 1)
    (encOption eAct response).length ≤ size ∧
      (eSym (response.elim none Act.state)).length ≤ size ∧
      (eResponsePrefix (prior, response)).length ≤ size ∧
      (encList encUnary ((prior ++ (response.elim none Act.output).toList).take 2)).length ≤
        size := by
  intro response size
  have ha : (encOption eAct response).length ≤ descLen d + 1 := by
    cases h : response with
    | none => exact Nat.zero_le _
    | some a =>
      obtain ⟨entry, hentry, rfl⟩ := exists_entry_of_lookupAction h
      exact Nat.add_le_add_right (length_act_le hentry) 1
  have hq : (eSym (response.elim none Act.state)).length ≤ descLen d + 1 :=
    length_eSym_le (lookupAction_state_getD_le d k)
  have hc := length_encList_le encUnary prior (b := descLen d) fun a hm => by
    simpa only [encUnary_apply, List.length_replicate] using hprior a hm
  have hd := length_encList_le encUnary ((prior ++ (response.elim none Act.output).toList).take 2)
    (b := descLen d) fun a hm => by
      simpa only [encUnary_apply, List.length_replicate] using
        mem_advanceOutputPrefix_le d k prior hprior a hm
  have he := Nat.mul_le_mul_right (2 * descLen d + 1)
    (List.length_take_le 2 (prior ++ (response.elim none Act.output).toList))
  have hf := Nat.mul_le_mul_right (2 * descLen d + 1) hlen
  refine ⟨ha.trans (by dsimp only [size]; omega), hq.trans (by dsimp only [size]; omega), ?_, ?_⟩
  · rw [eResponsePrefix, length_encProd]
    dsimp only [size]
    omega
  · exact hd.trans (he.trans (by dsimp only [size]; omega))

variable {K s m o : ℕ} {input : List Bool}

/-- The exact endpoint after a successful row's response updates the control registers. -/
@[expose] public def advanceControlCfg (layout : ResponseControlTapes K s m o)
    (c : Cfg K Bool Unit input) (response : Option Act) (prior : List ℕ) : Cfg K Bool Unit input :=
  let state := layout.stateRegs ((Fin.last s).castAdd 2)
  let motion := layout.moveRegs ((Fin.last m).castAdd 2)
  let next := layout.outputRegs ((Fin.last o).castAdd 2)
  let direction := response.elim 0 Act.inputTape
  let out := (prior ++ (response.elim none Act.output).toList).take 2
  { c with
    inputPos := moveInputPos c.inputPos direction
    workTapes := Function.update
      (Function.update (Function.update (Function.update c.workTapes state
        (tapeOfList (eSym (response.elim none Act.state)))) motion (tapeOfList (encSign direction)))
        (layout.pack 3) (tapeOfList (eResponsePrefix (prior, response)))) next
      (tapeOfList (encList encUnary out)) }

/-- The advance phase changes only its four destination registers. -/
@[expose] public def ResponseControlTapes.writes (layout : ResponseControlTapes K s m o) :
    List (Fin K) :=
  [layout.stateRegs ((Fin.last s).castAdd 2), layout.moveRegs ((Fin.last m).castAdd 2),
    layout.pack 3, layout.outputRegs ((Fin.last o).castAdd 2)]

/-- Advance writes only to selected local registers. -/
public theorem ResponseControlTapes.writes_subset_registers (layout : ResponseControlTapes K s m o)
    (i : Fin K) (hi : i ∈ layout.writes) : i ∈ layout.registers := by
  simp only [ResponseControlTapes.writes, List.mem_cons, List.not_mem_nil, or_false] at hi
  simp only [ResponseControlTapes.registers, Set.mem_union, Set.mem_range]
  aesop

/-- Work tapes outside those destinations, including a separate clock or a transcript,
retain their tape contents and head positions. -/
public theorem advanceControlCfg_frame (layout : ResponseControlTapes K s m o)
    (c : Cfg K Bool Unit input) (response : Option Act) (prior : List ℕ)
    (tape : Fin K) (h : tape ∉ layout.writes) :
    let after := advanceControlCfg layout c response prior
    after.workTapes tape = c.workTapes tape ∧ after.workTapePos tape = c.workTapePos tape := by
  simp only [ResponseControlTapes.writes, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp only [advanceControlCfg, Function.update_of_ne h.1, Function.update_of_ne h.2.1,
    Function.update_of_ne h.2.2.1, Function.update_of_ne h.2.2.2, and_self]

/-- The state result holds the tagged optional state, with its head unchanged. -/
public theorem advanceControlCfg_state_word (layout : ResponseControlTapes K s m o)
    (c : Cfg K Bool Unit input) (response : Option Act) (prior : List ℕ) :
    (advanceControlCfg layout c response prior).workTapes
      (layout.stateRegs ((Fin.last s).castAdd 2)) =
        tapeOfList (eSym (response.elim none Act.state)) := by
  let tape := layout.stateRegs ((Fin.last s).castAdd 2)
  have hm : tape ≠ layout.moveRegs ((Fin.last m).castAdd 2) :=
    fun h => layout.stateFrame ⟨_, h.symm⟩
  have hp : tape ≠ layout.pack 3 := ((layout.outputFrame _ (Or.inl ⟨3, rfl⟩)).1).symm
  have ho : tape ≠ layout.outputRegs ((Fin.last o).castAdd 2) :=
    ((layout.outputFrame _ (Or.inr ⟨_, rfl⟩)).1).symm
  dsimp only [tape] at hm hp ho
  simp only [advanceControlCfg, Function.update_self, Function.update_of_ne hm,
    Function.update_of_ne hp, Function.update_of_ne ho]

/-- The output result holds the encoded prefix after emitting the response's output. -/
public theorem advanceControlCfg_output_word (layout : ResponseControlTapes K s m o)
    (c : Cfg K Bool Unit input) (response : Option Act) (prior : List ℕ) :
    (advanceControlCfg layout c response prior).workTapes
      (layout.outputRegs ((Fin.last o).castAdd 2)) =
        tapeOfList
          (encList encUnary ((prior ++ (response.elim none Act.output).toList).take 2)) := by
  simp only [advanceControlCfg, Function.update_self]

/-- At the origin, the projected state is nonblank exactly when the selected action has
a next state. State zero is stored with its tag. -/
public theorem advanceControlCfg_state_flag (layout : ResponseControlTapes K s m o)
    (c : Cfg K Bool Unit input) (response : Option Act) (prior : List ℕ)
    (hhead : c.workTapePos (layout.stateRegs ((Fin.last s).castAdd 2)) = 0) :
    (advanceControlCfg layout c response prior).workTapeSymbols
      (layout.stateRegs ((Fin.last s).castAdd 2)) =
        (response.elim none Act.state).map (fun _ => true) := by
  have hp : (advanceControlCfg layout c response prior).workTapePos
      (layout.stateRegs ((Fin.last s).castAdd 2)) = 0 := hhead
  simp only [Cfg.workTapeSymbols, advanceControlCfg_state_word, tapeOfList_zero, hp]
  cases response.elim none Act.state <;> rfl

/-- The buffered response, parked output prefix, and blank scratch for the advance phase. -/
public structure ResponseControlReady (layout : ResponseControlTapes K s m o)
    (d : Desc) (response : Option Act) (prior : List ℕ) (c : Cfg K Bool Unit input) : Prop where
  /-- Only the first two output symbols are carried between rounds. -/
  prefixLength : prior.length ≤ 2
  /-- These symbols come from the description. -/
  prefixBound : ∀ a ∈ prior, a ≤ descLen d
  /-- The state projector has no old result or scratch data. -/
  stateBlank : ∀ i ≠ Fin.natAdd (s + 1) (0 : Fin 2),
    c.workTapes (layout.stateRegs i) = tapeOfList []
  /-- The state projector is parked. -/
  stateHeads : ∀ i, c.workTapePos (layout.stateRegs i) = 0
  /-- The movement projector has no old result or scratch data. -/
  moveBlank : ∀ i ≠ Fin.natAdd (m + 1) (0 : Fin 2),
    c.workTapes (layout.moveRegs i) = tapeOfList []
  /-- The movement projector is parked. -/
  moveHeads : ∀ i, c.workTapePos (layout.moveRegs i) = 0
  /-- The packing ports hold the prior prefix and the exact lookup result. -/
  packWords : ∀ i, c.workTapes (layout.pack i) =
    tapeOfList (responsePrefixWords prior response [] i)
  /-- The packing ports are parked. -/
  packHeads : ∀ i, c.workTapePos (layout.pack i) = 0
  /-- The output projector starts with blank local registers. -/
  outputBlank : ∀ i, c.workTapes (layout.outputRegs i) = tapeOfList []
  /-- The output projector is parked. -/
  outputHeads : ∀ i, c.workTapePos (layout.outputRegs i) = 0

/-- A deterministic native continuation advances the control for a buffered lookup response.
Its clock is polynomial in the fixed description length, including lookup failure. -/
public theorem exists_advanceControl :
    ∃ (stateScratch moveScratch outputScratch : ℕ),
      ∀ {K : ℕ} (layout : ResponseControlTapes K stateScratch moveScratch outputScratch),
        ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State)
          (time space : ℕ → ℕ), PolynomiallyBounded time ∧ PolynomiallyBounded space ∧
          ∀ {input : List Bool} (c : Cfg K Bool Unit input) (d : Desc) (key : Key) (prior : List ℕ),
            let response := lookupAction (d, key)
            ResponseControlReady layout d response prior c →
            RunsBetween tm c (advanceControlCfg layout c response prior)
              (time (descLen d)) (space (descLen d)) := by
  obtain ⟨s, m, hexAdvance⟩ := exists_advanceResponse
  obtain ⟨o, hexOutput⟩ := exists_advanceOutputPrefix
  refine ⟨s, m, o, fun {K} layout => ?_⟩
  obtain ⟨Q, hQ, advance, T, S, hT, hS, hadvance⟩ :=
    hexAdvance layout.stateRegs layout.moveRegs layout.stateFrame
  obtain ⟨R, hR, finish, U, V, hU, hV, hfinish⟩ :=
    hexOutput layout.pack layout.outputRegs layout.outputSource
  let size (n : ℕ) := 12 * (n + 1)
  let time (n : ℕ) := T (size n) + U (size n)
  let space (n : ℕ) := S (size n) + V (size n)
  refine ⟨_, inferInstance, advance.seq finish, time, space,
    by dsimp only [time, size]; fun_prop,
    by dsimp only [space, size]; fun_prop, ?_⟩
  intro input c d key prior response ready
  obtain ⟨hw, hn, hp, ho⟩ := responseLengths_le d key prior ready.prefixLength ready.prefixBound
  have source := ready.packWords 1
  change c.workTapes (layout.pack 1) = tapeOfList (encOption eAct response) at source
  have words {k : ℕ} (registers : Fin (k + 3) ↪ Fin K)
      (hs : registers (Fin.natAdd (k + 1) (0 : Fin 2)) = layout.pack 1)
      (hb : ∀ i ≠ Fin.natAdd (k + 1) (0 : Fin 2), c.workTapes (registers i) = tapeOfList [])
      (i : Fin (k + 3)) :
      c.workTapes (registers i) = tapeOfList (onWordsRegisters k (encOption eAct response) i) := by
    by_cases h : i = Fin.natAdd (k + 1) (0 : Fin 2)
    · subst i
      simpa only [hs, onWordsRegisters, Function.update_self] using source
    · simpa only [onWordsRegisters, Function.update_of_ne h] using hb i h
  have ha := hadvance c response (size (descLen d)) hw hn
    (words layout.stateRegs layout.stateSource ready.stateBlank) ready.stateHeads
    (words layout.moveRegs layout.moveSource ready.moveBlank) ready.moveHeads
  let mid := { c with
    inputPos := moveInputPos c.inputPos (response.elim 0 Act.inputTape)
    workTapes := Function.update (Function.update c.workTapes
      (layout.stateRegs ((Fin.last s).castAdd 2))
      (tapeOfList (eSym (response.elim none Act.state))))
      (layout.moveRegs ((Fin.last m).castAdd 2))
      (tapeOfList (encSign (response.elim 0 Act.inputTape))) }
  have frame (i) (hi : i ∈ Set.range layout.pack ∪ Set.range layout.outputRegs) :
      mid.workTapes i = c.workTapes i := by
    simp only [mid, Function.update_of_ne (layout.outputFrame i hi).2,
      Function.update_of_ne (layout.outputFrame i hi).1]
  have hb := hfinish mid response prior (size (descLen d)) hp ho
    (fun i => (frame _ (Or.inl ⟨i, rfl⟩)).trans (ready.packWords i)) ready.packHeads
    (fun i => (frame _ (Or.inr ⟨i, rfl⟩)).trans (ready.outputBlank i)) ready.outputHeads
  exact ha.seq hb

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
