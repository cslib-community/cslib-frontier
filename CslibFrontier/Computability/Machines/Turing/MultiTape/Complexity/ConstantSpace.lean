/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Languages.RegularLanguage
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Nondeterministic
import Cslib.Computability.Machines.Turing.MultiTape.ConfigBound

/-!
# Constant-space multi-tape Turing machines and regular languages

A finite-state multi-tape Turing machine with a read-only two-way input tape, `k` two-way work
tapes and a write-only output tape recognizes a language within constant work-tape space `B` if and
only if the language is regular (`Language.IsRegular`).

* **Upper bound (`Turing.MultiTapeTM.decidableInTimeAndSpace_zeroSpace_of_isRegular`):** every
  regular binary language is decided by a zero-work-tape deterministic machine (`k = 0`) in time
  `n + 1` and space `0` by scanning the input once from left to right and emitting the acceptance
  bit at the right input boundary.
* **Lower bound (`Turing.MultiTapeNTM.isRegular_of_constSpace`):** any nondeterministic (hence also
  any deterministic) finite-state multi-tape machine whose computation paths visit at most `B`
  work-tape cells on every input `w` is simulated by a finite-state two-way nondeterministic
  automaton (`Cslib.Automata.TwoWayNA`) over the input alphabet augmented with left and right
  endmarkers. Its states record the bounded work-tape storage (`Turing.BoundedStorage`) together
  with the emitted output clamped to length at most one (`[]`, `[s]`, or length `≥ 2`), which
  suffices to check `output = [yes]`. Upstream `Cslib.Language.IsRegular.iff_twoWayNA` gives
  regularity of the endmarked language, and a finite-state DFA pullback strips the endmarkers.

## Main results

* `Turing.MultiTapeTM.decidableInTimeAndSpace_zeroSpace_of_isRegular`: every regular binary
  language is decidable in linear time `n + 1` and zero work-tape space.
* `Turing.MultiTapeNTM.isRegular_of_constSpace`: any language recognized by a finite-state
  `MultiTapeNTM` within constant work-tape space `B` (halting with output `[yes]`) is regular.
* `Turing.MultiTapeTM.isRegular_of_constSpace`: specialization to `DecidableInTimeAndSpace` on
  raw bit words (`encBits`).

## References

* [J. C. Shepherdson, *The reduction of two-way automata to one-way automata*][Shepherdson1959]
* [M. Y. Vardi, *A Note on the Reduction of Two-Way Automata to One-Way Automata*][Vardi1989]
* [C. S. Calude, J. Hromkovič, *Complexity: A Language-Theoretic Point of View*,
  Section 3][CaludeHromkovic1997]
-/

public section

open Cslib Cslib.Automata Cslib.Automata.Acceptor

namespace Turing

/-! ### Regular languages in zero work-tape space -/

namespace MultiTapeTM

/-- A zero-work-tape deterministic machine that simulates a DFA over `Bool` by scanning the input
tape once left to right and emitting the acceptance bit at the right boundary. -/
private def ofDFA {State : Type*} (M : DFA Bool State) [DecidablePred (· ∈ M.accept)] :
    MultiTapeTM 0 Bool State :=
  MultiTapeTM.ofTr M.start fun q inp _ =>
    match inp with
    | some b =>
      { inputTape := .pos
        workTapes := Fin.elim0
        output := none
        state := some (M.step q b) }
    | none =>
      { inputTape := 0
        workTapes := Fin.elim0
        output := some (decide (q ∈ M.accept))
        state := none }

private lemma runFrom_ofDFA {State : Type*} (M : DFA Bool State) [DecidablePred (· ∈ M.accept)]
    (w : List Bool) :
    ∀ i (hi : i ≤ w.length),
      (ofDFA M).runFrom ((ofDFA M).initCfg w) i =
        ⟨some (M.evalFrom M.start (w.take i)), ⟨1 + i, by omega⟩,
          Fin.elim0, Fin.elim0, []⟩ := by
  intro i hi
  induction i with
  | zero =>
    change (ofDFA M).initCfg w = _
    apply Cfg.ext_zero_tapes
    · rfl
    · simp [MultiTapeNTM.initCfg, Cfg.init]
    · rfl
  | succ i ih =>
    have hi' : i < w.length := by omega
    rw [runFrom_succ, ih (by omega), step_of_state rfl]
    have hsym : (⟨some (M.evalFrom M.start (w.take i)), ⟨1 + i, by omega⟩,
        Fin.elim0, Fin.elim0, []⟩ : Cfg 0 Bool State w).inputSymbol = some w[i] :=
      inputSymbolInner i rfl hi'
    rw [hsym]
    apply Cfg.ext_zero_tapes
    · simp only [ofDFA, tr_ofTr, Action.apply_state, List.take_succ_eq_append_getElem hi',
        DFA.evalFrom_append_singleton]
    · simp only [ofDFA, tr_ofTr, Action.apply_inputPos]
      rw [moveInputPos_pos_of_ne_right _ (by simp; omega)]
      exact Fin.ext (by simp; omega)
    · simp only [ofDFA, tr_ofTr, Action.apply_output, Option.toList_none, List.append_nil]

/-- Every regular binary language is decidable by a zero-work-tape deterministic machine in linear
time `n + 1` and zero work-tape space. -/
theorem decidableInTimeAndSpace_zeroSpace_of_isRegular {L : Language Bool} (hL : L.IsRegular) :
    DecidableInTimeAndSpace L encBits (fun w => w.length + 1) (fun _ => 0) := by
  classical
  obtain ⟨State, hfin, M, rfl⟩ := hL
  refine ⟨0, State, Fintype.finite hfin, ofDFA M, fun w => ?_⟩
  have hlen := runFrom_ofDFA M w w.length le_rfl
  have hhalt : (ofDFA M).runFrom ((ofDFA M).initCfg w) (w.length + 1) =
      ⟨none, ⟨1 + w.length, by omega⟩, Fin.elim0, Fin.elim0,
        [decide (M.eval w ∈ M.accept)]⟩ := by
    rw [runFrom_succ, hlen, step_of_state rfl]
    have hsym : (⟨some (M.evalFrom M.start (w.take w.length)), ⟨1 + w.length, by omega⟩,
        Fin.elim0, Fin.elim0, []⟩ : Cfg 0 Bool State w).inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (Or.inr (by simp; omega))
    rw [hsym]
    apply Cfg.ext_zero_tapes
    · simp only [ofDFA, tr_ofTr, Action.apply_state]
    · simp only [ofDFA, tr_ofTr, Action.apply_inputPos]
      exact moveInputPos_zero _
    · simp only [ofDFA, tr_ofTr, Action.apply_output, List.take_length, Option.toList_some,
        List.nil_append, DFA.eval]
      rfl
  have hind : [decide (M.eval w ∈ M.accept)] = [indicator M.accepts w] := by
    simp only [indicator]
    split_ifs with h
    · have h' : M.eval w ∈ M.accept := h
      simp [h']
    · have h' : M.eval w ∉ M.accept := h
      simp [h']
  have hstate : ((ofDFA M).runFrom ((ofDFA M).initCfg w) (w.length + 1)).Halted := by
    change ((ofDFA M).runFrom ((ofDFA M).initCfg w) (w.length + 1)).state = none
    rw [hhalt]
  have hout : ((ofDFA M).runFrom ((ofDFA M).initCfg w) (w.length + 1)).output =
      [indicator M.accepts w] := by
    rw [hhalt, hind]
  refine ⟨⟨w.length + 1, hstate, hout⟩, runsInTime_of_halted hstate,
    MultiTapeNTM.runsInSpace_zero_tapes _ _ _⟩

end MultiTapeTM

/-! ### Constant-space nondeterministic machines decide only regular languages -/

namespace MultiTapeNTM

section ConstSpace

/-- Input alphabet augmented with distinct left and right endmarkers. -/
private inductive Marked (Symbol : Type*) where
  | leftEnd
  | sym (a : Symbol)
  | rightEnd

/-- Surround a word with left and right endmarkers. -/
private def mark {Symbol : Type*} (w : List Symbol) : List (Marked Symbol) :=
  .leftEnd :: w.map .sym ++ [.rightEnd]

private lemma length_mark {Symbol : Type*} (w : List Symbol) :
    (mark w).length = w.length + 2 := by
  simp [mark]

/-- The marked tape cell at input head position `p : Fin (w.length + 2)`. -/
private def markAt {Symbol : Type*} (w : List Symbol) (p : Fin (w.length + 2)) : Marked Symbol :=
  if h₀ : p.val = 0 then .leftEnd
  else if h₁ : p.val = w.length + 1 then .rightEnd
  else .sym w[p.val - 1]

private lemma getElem?_mark {Symbol : Type*} (w : List Symbol) (p : Fin (w.length + 2)) :
    (mark w)[p.val]? = some (markAt w p) := by
  have hlt : p.val < (mark w).length := by rw [length_mark]; exact p.isLt
  rw [List.getElem?_eq_getElem hlt]
  congr 1
  rcases p with ⟨i, hi⟩
  dsimp only [markAt]
  split_ifs with h₀ h₁
  · subst h₀; rfl
  · subst h₁
    simp [mark, List.getElem_append_right]
  · have hi' : i - 1 < w.length := by omega
    simp only [mark, List.cons_append]
    cases i with
    | zero => exact absurd rfl h₀
    | succ j =>
      simp only [List.getElem_cons_succ, Nat.add_sub_cancel]
      rw [List.getElem_append_left (by simp; omega), List.getElem_map]

/-- The input symbol read by a `MultiTapeNTM` at a marked tape cell. -/
private def Marked.toInputSymbol {Symbol : Type*} : Marked Symbol → Option Symbol
  | .leftEnd => none
  | .sym a => some a
  | .rightEnd => none

/-- Movement clamped at the left and right endmarkers to match `Turing.moveInputPos`. -/
private def Marked.clampMove {Symbol : Type*} : Marked Symbol → SignType → SignType
  | .leftEnd, .neg => .zero
  | .rightEnd, .pos => .zero
  | _, m => m

private lemma toInputSymbol_mark {k : ℕ} {Symbol State : Type*} {w : List Symbol}
    (c : Cfg k Symbol State w) :
    (markAt w c.inputPos).toInputSymbol = c.inputSymbol := by
  dsimp only [markAt]
  split_ifs with h₀ h₁
  · exact (inputSymbol_eq_none_of_boundary (Or.inl h₀)).symm
  · exact (inputSymbol_eq_none_of_boundary (Or.inr h₁)).symm
  · have hpos : c.inputPos.val = 1 + (c.inputPos.val - 1) := by omega
    have hlt : c.inputPos.val - 1 < w.length := by have := c.inputPos.isLt; omega
    exact (inputSymbolInner (c.inputPos.val - 1) hpos hlt).symm

private lemma clampMove_mark {Symbol : Type*} (w : List Symbol) (p : Fin (w.length + 2))
    (m : SignType) :
    ((moveInputPos p m).val : ℤ) =
      (p.val : ℤ) + ((Marked.clampMove (markAt w p) m).cast : ℤ) := by
  have hval := val_moveInputPos_eq p m
  dsimp only [markAt]
  split_ifs with h₀ h₁
  · cases m <;> simp [Marked.clampMove, h₀]
  · cases m <;> simp [Marked.clampMove, h₁]
  · have := p.isLt
    cases m <;> simp [Marked.clampMove] <;> omega

/-- Output tape contents clamped to length at most one (`[]`, `[s]`, or length `≥ 2`). -/
private inductive ClampedOut (Symbol : Type*) where
  | empty
  | single (s : Symbol)
  | long

private def ClampedOut.push {Symbol : Type*} : ClampedOut Symbol → Option Symbol → ClampedOut Symbol
  | o, none => o
  | .empty, some s => .single s
  | .single _, some _ => .long
  | .long, some _ => .long

private def ClampedOut.ofList {Symbol : Type*} : List Symbol → ClampedOut Symbol
  | [] => .empty
  | [s] => .single s
  | _ :: _ :: _ => .long

private lemma ClampedOut.ofList_append_toList {Symbol : Type*} (l : List Symbol)
    (o : Option Symbol) :
    ClampedOut.ofList (l ++ o.toList) = (ClampedOut.ofList l).push o := by
  cases l with
  | nil => cases o <;> rfl
  | cons a t =>
    cases t with
    | nil => cases o <;> rfl
    | cons b t' => cases o <;> rfl

private lemma ClampedOut.ofList_eq_single_iff {Symbol : Type*} {l : List Symbol} {s : Symbol} :
    ClampedOut.ofList l = .single s ↔ l = [s] := by
  cases l with
  | nil => simp [ClampedOut.ofList]
  | cons a t =>
    cases t with
    | nil => simp [ClampedOut.ofList]
    | cons b t' => simp [ClampedOut.ofList]

private instance {Symbol : Type*} [Finite Symbol] : Finite (ClampedOut Symbol) := by
  refine Finite.of_injective (fun o : ClampedOut Symbol =>
    match o with
    | .empty => (none : Option (Option Symbol))
    | .single s => some (some s)
    | .long => some none) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

/-- Reconstruct a `Storage` from a `BoundedStorage` over constant window `B`. -/
private def Storage.ofBounded {k : ℕ} {Symbol State : Type*} {B : ℕ}
    (b : BoundedStorage Symbol State (fun _ : Fin k => B)) : Storage Symbol State k where
  state := b.1
  workTapes i z := if h : z ∈ window B then b.2.1 i ⟨z, h⟩ else none
  workTapePos i := (b.2.2 i).val

private lemma Storage.ofBounded_toBounded {k : ℕ} {Symbol State : Type*} {B : ℕ}
    {s : Storage Symbol State k} (hs : s.FitsIn (fun _ : Fin k => B)) :
    Storage.ofBounded (s.toBounded (fun _ : Fin k => B)) = s := by
  apply Storage.ext
  · rfl
  · funext i z
    simp only [Storage.ofBounded, Storage.toBounded]
    split_ifs with hz
    · rfl
    · by_contra hne
      exact hz (mem_window.mpr (hs.cell_le i z (Ne.symm hne)))
  · funext i
    have hmem : s.workTapePos i ∈ window B := mem_window.mpr (hs.pos_le i)
    simp [Storage.ofBounded, Storage.toBounded, hmem]

/-- The effect of an `Action` on the `Storage` component of a configuration. -/
private def applyStorage {k : ℕ} {Symbol State : Type*}
    (action : Action k Symbol State) (s : Storage Symbol State k) : Storage Symbol State k where
  state := action.state
  workTapes i := match (action.workTapes i).1 with
    | none => s.workTapes i
    | some sym => Function.update (s.workTapes i) (s.workTapePos i) sym
  workTapePos i := s.workTapePos i + (action.workTapes i).2

/-- The initial storage of a machine, independent of the input word. -/
private def initStorage {k : ℕ} {Symbol State : Type*} (ntm : MultiTapeNTM k Symbol State) :
    Storage Symbol State k where
  state := some ntm.q₀
  workTapes _ _ := none
  workTapePos _ := 0

private lemma initStorage_fitsIn {k : ℕ} {Symbol State : Type*} (ntm : MultiTapeNTM k Symbol State)
    (B : ℕ) : (initStorage ntm).FitsIn (fun _ : Fin k => B) :=
  ⟨fun _ => by simp [initStorage], fun _ _ h => absurd rfl h⟩

/-- Control states of the two-way nondeterministic automaton simulating a space-`B` machine. -/
private inductive SimState (k : ℕ) (Symbol State : Type*) (B : ℕ) where
  | init
  | run (st : BoundedStorage Symbol State (fun _ : Fin k => B)) (out : ClampedOut Symbol)
  | sweep
  | done

private instance {k : ℕ} {Symbol State : Type*} {B : ℕ} [Finite Symbol] [Finite State] :
    Finite (SimState k Symbol State B) := by
  refine Finite.of_injective (fun q : SimState k Symbol State B =>
    match q with
    | .init => Sum.inl false
    | .sweep => Sum.inl true
    | .done => Sum.inr none
    | .run st out => Sum.inr (some (st, out))) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

/-- Two-way nondeterministic automaton simulating `ntm` within work-tape window `B` on endmarked
words `mark w`. -/
private def simTwoWayNA {k : ℕ} {Symbol State : Type*} (ntm : MultiTapeNTM k Symbol State)
    (B : ℕ) (yes : Symbol) : TwoWayNA (SimState k Symbol State B) (Marked Symbol) where
  start := {.init}
  accept := {.done}
  Tr q x m q' :=
    match q, q' with
    | .init, .run b .empty =>
      x = .leftEnd ∧ m = .pos ∧ b = (initStorage ntm).toBounded (fun _ : Fin k => B)
    | .run b out, .run b' out' =>
      ∃ (st : State) (action : Action k Symbol State),
        let s := Storage.ofBounded b
        s.state = some st ∧
        ntm.Tr st x.toInputSymbol (fun i => s.workTapes i (s.workTapePos i)) action ∧
        m = x.clampMove action.inputTape ∧
        (applyStorage action s).FitsIn (fun _ : Fin k => B) ∧
        b' = (applyStorage action s).toBounded (fun _ : Fin k => B) ∧
        out' = out.push action.output
    | .run b (.single s), .sweep => b.1 = none ∧ s = yes ∧ m = .zero
    | .sweep, .sweep => (x = .leftEnd ∨ ∃ a, x = .sym a) ∧ m = .pos
    | .sweep, .done => x = .rightEnd ∧ m = .pos
    | _, _ => False

private lemma simTwoWayNA_sweep_accept {k : ℕ} {Symbol State : Type*}
    (ntm : MultiTapeNTM k Symbol State) (B : ℕ) (yes : Symbol) (w : List Symbol) :
    ∀ (d : ℕ) (p : Fin ((mark w).length + 1)),
      p.val < (mark w).length → p.val + d = (mark w).length →
      ∃ μs, ((simTwoWayNA ntm B yes).toCfgNA (mark w)).MTr
        ⟨mark w, .sweep, p⟩ μs ⟨mark w, .done, Fin.last _⟩ := by
  intro d
  induction d with
  | zero =>
    intro p hp hd
    omega
  | succ d ih =>
    intro p hp hd
    have hlen : (mark w).length = w.length + 2 := length_mark w
    by_cases hlast : d = 0
    · subst hlast
      have hp_eq : p.val = w.length + 1 := by omega
      have hget : (mark w)[p.val]? = some .rightEnd := by
        simpa [hp_eq, markAt] using getElem?_mark w ⟨p.val, by omega⟩
      have htr : ((simTwoWayNA ntm B yes).toCfgNA (mark w)).Tr
          ⟨mark w, .sweep, p⟩ (.rightEnd, .pos) ⟨mark w, .done, Fin.last _⟩ :=
        ⟨rfl, hget.symm, ⟨rfl, rfl⟩, by simp [Fin.val_last, hlen, hp_eq]; omega⟩
      exact ⟨[(.rightEnd, .pos)], LTS.MTr.stepL htr LTS.MTr.refl⟩
    · have hp_lt : p.val < w.length + 1 := by omega
      let x := markAt w ⟨p.val, by omega⟩
      have hget : (mark w)[p.val]? = some x := getElem?_mark w ⟨p.val, by omega⟩
      have hx : x = .leftEnd ∨ ∃ a, x = .sym a := by
        dsimp only [x, markAt]
        split_ifs with h₀ h₁
        · exact Or.inl rfl
        · omega
        · exact Or.inr ⟨_, rfl⟩
      let p' : Fin ((mark w).length + 1) := ⟨p.val + 1, by omega⟩
      obtain ⟨μs, hμs⟩ := ih p' (by simp [p']; omega) (by simp [p']; omega)
      have htr : ((simTwoWayNA ntm B yes).toCfgNA (mark w)).Tr
          ⟨mark w, .sweep, p⟩ (x, .pos) ⟨mark w, .sweep, p'⟩ :=
        ⟨rfl, hget.symm, ⟨hx, rfl⟩, by simp [p']⟩
      exact ⟨(x, .pos) :: μs, LTS.MTr.stepL htr hμs⟩

/-- Map a `MultiTapeNTM` configuration on `w` to the corresponding `.run` configuration of
`simTwoWayNA` on `mark w`. -/
private def toSimCfg {k : ℕ} {Symbol State : Type*} {B : ℕ} {w : List Symbol}
    (c : Cfg k Symbol State w) :
    TwoWayNACfg (SimState k Symbol State B) (Marked Symbol) :=
  ⟨mark w, .run (c.storage.toBounded (fun _ => B)) (ClampedOut.ofList c.output),
    ⟨c.inputPos.val, by rw [length_mark]; omega⟩⟩

private lemma simTwoWayNA_forward {k : ℕ} {Symbol State : Type*}
    {ntm : MultiTapeNTM k Symbol State} {B : ℕ} {yes : Symbol} {w : List Symbol}
    (hSpace : ntm.RunsInSpace w B)
    (p : ntm.ComputationPath w) (hhalt : p.last.Halted) (hout : p.last.output = [yes]) :
    Acceptor.Accepts (simTwoWayNA ntm B yes) (mark w) := by
  have hfits : ∀ c ∈ p.toRunPath, c.storage.FitsIn (fun _ : Fin k => B) := by
    rintro _ ⟨i, rfl⟩
    let pref : ntm.ComputationPath w :=
      ⟨p.toRunPath.take i, by rw [RelSeries.head_take]; exact p.head_eq⟩
    have hlast : pref.last = p.toRunPath i := RelSeries.last_take _ _
    have hsp : ∀ j, pref.spaceUsedByTape j ≤ B := fun j =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (hSpace pref)
    exact hlast ▸ Storage.FitsIn_mono hsp pref.storage_fitsIn
  obtain ⟨q, hq_head, hq_last, -, hq_sub⟩ := RunPath.exists_running p.toRunPath hhalt
  have hrun_mtr : ∀ (r : RelSeries (ntm.runningStepRel w)),
      (∀ c ∈ r, c ∈ p.toRunPath) →
      ∃ μs, ((simTwoWayNA ntm B yes).toCfgNA (mark w)).MTr
        (toSimCfg (B := B) r.head) μs (toSimCfg (B := B) r.last) := by
    intro r hr
    induction r using RelSeries.inductionOn' with
    | singleton c => exact ⟨[], LTS.MTr.refl⟩
    | snoc r c' hstep ih =>
      obtain ⟨μs, hμs⟩ := ih fun d hd => hr d (RelSeries.mem_snoc.mpr (Or.inl hd))
      obtain ⟨hnot_halt, hstep_ntm⟩ := hstep
      rcases hst : r.last.state with _ | st
      · exact absurd hst hnot_halt
      simp only [Step, hst] at hstep_ntm
      obtain ⟨action, hTr, rfl⟩ := hstep_ntm
      have hfits_last := hfits r.last
        (hr r.last (RelSeries.mem_snoc.mpr (Or.inl (RelSeries.last_mem _))))
      have hfits_next := hfits (action.apply r.last)
        (hr _ (RelSeries.mem_snoc.mpr (Or.inr rfl)))
      let x := markAt w r.last.inputPos
      have hget : (mark w)[r.last.inputPos.val]? = some x := getElem?_mark w r.last.inputPos
      have hsym : x.toInputSymbol = r.last.inputSymbol := toInputSymbol_mark r.last
      have hmove := clampMove_mark w r.last.inputPos action.inputTape
      have htr_step : ((simTwoWayNA ntm B yes).toCfgNA (mark w)).Tr
          (toSimCfg (B := B) r.last) (x, x.clampMove action.inputTape)
          (toSimCfg (B := B) (action.apply r.last)) := by
        refine ⟨rfl, hget.symm, ?_, ?_⟩
        · refine ⟨st, action, ?_, ?_, rfl, ?_, ?_, ?_⟩
          · rw [Storage.ofBounded_toBounded hfits_last]; exact hst
          · rw [Storage.ofBounded_toBounded hfits_last, hsym]; exact hTr
          · rw [Storage.ofBounded_toBounded hfits_last]; exact hfits_next
          · rw [Storage.ofBounded_toBounded hfits_last]; rfl
          · exact ClampedOut.ofList_append_toList _ _
        · simpa only [toSimCfg, Action.apply_inputPos] using hmove
      refine ⟨μs ++ [(x, x.clampMove action.inputTape)], ?_⟩
      simpa only [RelSeries.head_snoc, RelSeries.last_snoc] using LTS.MTr.stepR _ hμs htr_step
  obtain ⟨μs_run, hμs_run⟩ := hrun_mtr q hq_sub
  rw [hq_head, p.head_eq, hq_last] at hμs_run
  have hstep0 : ((simTwoWayNA ntm B yes).toCfgNA (mark w)).Tr
      ⟨mark w, .init, 0⟩ (.leftEnd, .pos) (toSimCfg (B := B) (ntm.initCfg w)) := by
    refine ⟨rfl, ?_, ⟨rfl, rfl, rfl⟩, ?_⟩
    · change some Marked.leftEnd = (mark w)[0]?
      rfl
    · simp [toSimCfg, initCfg, Cfg.init]
  let xlast := markAt w p.last.inputPos
  have hget_last : (mark w)[p.last.inputPos.val]? = some xlast := getElem?_mark w p.last.inputPos
  have hstep_sweep : ((simTwoWayNA ntm B yes).toCfgNA (mark w)).Tr
      (toSimCfg (B := B) p.last) (xlast, .zero)
      ⟨mark w, .sweep, ⟨p.last.inputPos.val, by rw [length_mark]; omega⟩⟩ := by
    refine ⟨rfl, hget_last.symm, ?_, by simp [toSimCfg]⟩
    dsimp only [toSimCfg]
    have hout' : ClampedOut.ofList p.last.output = .single yes :=
      ClampedOut.ofList_eq_single_iff.mpr hout
    rw [hout']
    exact ⟨hhalt, rfl, rfl⟩
  have hd_pos : p.last.inputPos.val < (mark w).length := by
    rw [length_mark]; exact p.last.inputPos.isLt
  obtain ⟨μs_sw, hμs_sw⟩ := simTwoWayNA_sweep_accept ntm B yes w
    ((mark w).length - p.last.inputPos.val) ⟨p.last.inputPos.val, by omega⟩ hd_pos
    (by dsimp only; omega)
  refine ⟨(.leftEnd, .pos) :: (μs_run ++ (xlast, .zero) :: μs_sw),
    ⟨mark w, .init, 0⟩, ⟨rfl, rfl, rfl⟩, ⟨mark w, .done, Fin.last _⟩, ⟨rfl, rfl⟩, ?_⟩
  exact LTS.MTr.stepL hstep0 (hμs_run.comp _ (LTS.MTr.stepL hstep_sweep hμs_sw))

/-- Invariant for decoding a run of `simTwoWayNA` back into a `ComputationPath` of `ntm`. -/
private def SimInv {k : ℕ} {Symbol State : Type*} (ntm : MultiTapeNTM k Symbol State)
    (B : ℕ) (yes : Symbol) (w : List Symbol)
    (cfg : TwoWayNACfg (SimState k Symbol State B) (Marked Symbol)) : Prop :=
  cfg.input = mark w ∧
  match cfg.state with
  | .init => cfg.pos.val = 0
  | .run b out =>
    ∃ (p : ntm.ComputationPath w),
      p.last.inputPos.val = cfg.pos.val ∧
      p.last.storage = Storage.ofBounded b ∧
      ClampedOut.ofList p.last.output = out
  | .sweep | .done =>
    ∃ (p : ntm.ComputationPath w), p.last.Halted ∧ p.last.output = [yes]

private lemma simTwoWayNA_backward {k : ℕ} {Symbol State : Type*}
    {ntm : MultiTapeNTM k Symbol State} {B : ℕ} {yes : Symbol} {w : List Symbol}
    (hacc : Acceptor.Accepts (simTwoWayNA ntm B yes) (mark w)) :
    ∃ p : ntm.ComputationPath w, p.last.Halted ∧ p.last.output = [yes] := by
  obtain ⟨μs, c₀, ⟨hc₀_st, hc₀_pos, hc₀_in⟩, c₁, ⟨hc₁_acc, -⟩, hmtr⟩ := hacc
  have hst₀ : c₀.state = .init := hc₀_st
  have hst₁ : c₁.state = .done := hc₁_acc
  have hinv₀ : SimInv ntm B yes w c₀ := by
    refine ⟨hc₀_in, ?_⟩
    rw [hst₀, hc₀_pos]
    rfl
  have hpres : ((simTwoWayNA ntm B yes).toCfgNA (mark w)).TrInv (SimInv ntm B yes w) := by
    rintro c ⟨x, m⟩ c' ⟨hin, hget, htr, hpos⟩ ⟨hc_in, hc_inv⟩
    have hc'_in : c'.input = mark w := hin.symm.trans hc_in
    refine ⟨hc'_in, ?_⟩
    rcases hcs : c.state with _ | ⟨b, out⟩ | _ | _ <;>
      rcases hc's : c'.state with _ | ⟨b', out'⟩ | _ | _ <;>
      simp only [hcs, hc's, simTwoWayNA] at htr hc_inv ⊢
    · cases out' with
      | empty =>
        obtain ⟨rfl, rfl, rfl⟩ := htr
        refine ⟨⟨RelSeries.singleton _ (ntm.initCfg w), rfl⟩, ?_, ?_, rfl⟩
        · simp only [RelSeries.last_singleton, initCfg, Cfg.init]
          have h1 : (c'.pos.val : ℤ) = 1 := by simpa [hc_inv] using hpos
          have h2 : ((1 : Fin (w.length + 2)).val : ℕ) = 1 := by simp
          omega
        · exact (Storage.ofBounded_toBounded (initStorage_fitsIn ntm B)).symm
      | single _ => exact False.elim htr
      | long => exact False.elim htr
    · obtain ⟨p, hp_pos, hp_st, hp_out⟩ := hc_inv
      obtain ⟨st, action, hst, hTr, rfl, hfits', rfl, rfl⟩ := htr
      have hpos_lt : c.pos.val < w.length + 2 := by rw [← hp_pos]; exact p.last.inputPos.isLt
      have hget' : some x = (mark w)[p.last.inputPos.val]? := by
        simpa [hc_in, hp_pos] using hget
      have hx_eq : x = markAt w p.last.inputPos :=
        Option.some.inj (hget'.trans (getElem?_mark w p.last.inputPos))
      have hsym : x.toInputSymbol = p.last.inputSymbol := hx_eq ▸ toInputSymbol_mark p.last
      have hstep_ntm : ntm.Step p.last (action.apply p.last) := by
        have hst' : p.last.state = some st := by rw [← hp_st] at hst; exact hst
        simp only [Step, hst']
        refine ⟨action, ?_, rfl⟩
        rw [← hsym]
        change ntm.Tr st x.toInputSymbol (fun i => p.last.workTapes i (p.last.workTapePos i)) action
        simpa only [← hp_st, Cfg.storage] using hTr
      refine ⟨⟨p.toRunPath.snoc (action.apply p.last) hstep_ntm, by simpa using p.head_eq⟩,
        ?_, ?_, ?_⟩
      · have hmv := clampMove_mark w p.last.inputPos action.inputTape
        rw [← hx_eq] at hmv
        simp only [RelSeries.last_snoc, Action.apply_inputPos]
        omega
      · simp only [RelSeries.last_snoc]
        rw [Storage.ofBounded_toBounded hfits', ← hp_st]
        rfl
      · simp only [RelSeries.last_snoc, Action.apply_output]
        rw [ClampedOut.ofList_append_toList, hp_out]
    · cases out with
      | empty => exact False.elim htr
      | single s =>
        obtain ⟨hb, rfl, -⟩ := htr
        obtain ⟨p, -, hp_st, hp_out⟩ := hc_inv
        refine ⟨p, ?_, ClampedOut.ofList_eq_single_iff.mp hp_out⟩
        change p.last.state = none
        have := congrArg Storage.state hp_st
        exact this.trans hb
      | long => exact False.elim htr
    · exact hc_inv
    · exact hc_inv
  have hinv₁ := LTS.mtrInv_of_trInv hpres c₀ μs c₁ hmtr hinv₀
  unfold SimInv at hinv₁
  rw [hst₁] at hinv₁
  exact hinv₁.2

/-- Pulling back a regular language along `mark` (`w ↦ leftEnd :: w.map sym ++ [rightEnd]`)
preserves regularity. -/
private lemma isRegular_preimage_mark {Symbol : Type*} {L : Language Symbol}
    {R : Language (Marked Symbol)} (hR : R.IsRegular)
    (hiff : ∀ w : List Symbol, w ∈ L ↔ mark w ∈ R) : L.IsRegular := by
  obtain ⟨Q, hQ, D, rfl⟩ := hR
  refine ⟨Q, hQ, ⟨fun q a => D.step q (.sym a), D.step D.start .leftEnd,
    {q | D.step q .rightEnd ∈ D.accept}⟩, ?_⟩
  ext w
  rw [hiff w, DFA.mem_accepts, DFA.mem_accepts, DFA.eval, DFA.eval]
  have heval : ∀ (q : Q) (u : List Symbol),
      DFA.evalFrom ⟨fun q a => D.step q (.sym a), D.step D.start .leftEnd,
        {q | D.step q .rightEnd ∈ D.accept}⟩ q u = D.evalFrom q (u.map .sym) := by
    intro q u
    induction u generalizing q with
    | nil => rfl
    | cons a u ih => exact ih (D.step q (.sym a))
  simp [mark, heval]

/-- Transport a `TwoWayNA` along a state equivalence without changing its accepted language. -/
private def reindexTwoWayNA {State State' Symbol : Type*} (a : TwoWayNA State Symbol)
    (e : State ≃ State') : TwoWayNA State' Symbol where
  Tr q x m q' := a.Tr (e.symm q) x m (e.symm q')
  start := e '' a.start
  accept := e '' a.accept

private lemma language_reindexTwoWayNA {State State' Symbol : Type*} (a : TwoWayNA State Symbol)
    (e : State ≃ State') : language (reindexTwoWayNA a e) = language a := by
  ext input
  simp only [Acceptor.mem_language, Acceptor.Accepts]
  constructor
  · rintro ⟨μs, c, ⟨⟨s, hs, hse⟩, hpos, rfl⟩, c', ⟨⟨t, ht, hte⟩, hlast⟩, hmtr⟩
    refine ⟨μs, ⟨c.input, s, c.pos⟩, ⟨hs, hpos, rfl⟩, ⟨c'.input, t, c'.pos⟩, ⟨ht, hlast⟩, ?_⟩
    have hmap : ∀ {u v : TwoWayNACfg State' Symbol} {l},
        ((reindexTwoWayNA a e).toCfgNA c.input).MTr u l v →
        (a.toCfgNA c.input).MTr ⟨u.input, e.symm u.state, u.pos⟩ l
          ⟨v.input, e.symm v.state, v.pos⟩ := by
      intro u v l h
      induction h with
      | refl => exact LTS.MTr.refl
      | stepL htr _ ih =>
        refine LTS.MTr.stepL ⟨htr.1, htr.2.1, ?_, htr.2.2.2⟩ ih
        simpa [reindexTwoWayNA] using htr.2.2.1
    simpa [← hse, ← hte] using hmap hmtr
  · rintro ⟨μs, c, ⟨hs, hpos, rfl⟩, c', ⟨ht, hlast⟩, hmtr⟩
    refine ⟨μs, ⟨c.input, e c.state, c.pos⟩, ⟨⟨_, hs, rfl⟩, hpos, rfl⟩,
      ⟨c'.input, e c'.state, c'.pos⟩, ⟨⟨_, ht, rfl⟩, hlast⟩, ?_⟩
    have hmap : ∀ {u v : TwoWayNACfg State Symbol} {l},
        (a.toCfgNA c.input).MTr u l v →
        ((reindexTwoWayNA a e).toCfgNA c.input).MTr ⟨u.input, e u.state, u.pos⟩ l
          ⟨v.input, e v.state, v.pos⟩ := by
      intro u v l h
      induction h with
      | refl => exact LTS.MTr.refl
      | stepL htr _ ih =>
        refine LTS.MTr.stepL ⟨htr.1, htr.2.1, ?_, htr.2.2.2⟩ ih
        simpa [reindexTwoWayNA] using htr.2.2.1
    exact hmap hmtr

/-- **Constant-space nondeterministic machines recognize only regular languages.**
If a finite-state `MultiTapeNTM` visits at most `B` work-tape cells on every computation path of
every input word `w`, and accepts `L` by halting with output `[yes]`, then `L` is regular. -/
theorem isRegular_of_constSpace {k : ℕ} {Symbol State : Type*} [Finite Symbol] [Finite State]
    {ntm : MultiTapeNTM k Symbol State} {B : ℕ} {yes : Symbol} {L : Language Symbol}
    (hSpace : ∀ w : List Symbol, ntm.RunsInSpace w B)
    (hAcc : ∀ w : List Symbol,
      w ∈ L ↔ ∃ p : ntm.ComputationPath w, p.last.Halted ∧ p.last.output = [yes]) :
    L.IsRegular := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (SimState k Symbol State B)
  let a := reindexTwoWayNA (simTwoWayNA ntm B yes) e
  have hreg : (language a).IsRegular :=
    Cslib.Language.IsRegular.iff_twoWayNA.mpr ⟨Fin N, inferInstance, a, rfl⟩
  refine isRegular_preimage_mark hreg fun w => ?_
  rw [show language a = language (simTwoWayNA ntm B yes) from language_reindexTwoWayNA _ e,
    Acceptor.mem_language, hAcc w]
  exact ⟨fun ⟨p, hh, ho⟩ => simTwoWayNA_forward (hSpace w) p hh ho, simTwoWayNA_backward⟩

end ConstSpace

end MultiTapeNTM

/-- **Constant-space deterministic deciders recognize only regular languages.**
Specialization of `Turing.MultiTapeNTM.isRegular_of_constSpace` to `DecidableInTimeAndSpace` on raw
binary words (`encBits`). -/
theorem MultiTapeTM.isRegular_of_constSpace {L : Language Bool} {t : List Bool → ℕ} {B : ℕ}
    (h : MultiTapeTM.DecidableInTimeAndSpace L encBits t (fun _ => B)) : L.IsRegular := by
  obtain ⟨k, State, hfin, ntm, hntm⟩ :=
    MultiTapeTM.ComputableInTimeAndSpace.exists_decidesInSpace (A := L) h
      (fun w => by simp [MultiTapeTM.indicator])
  exact MultiTapeNTM.isRegular_of_constSpace (B := B) (yes := true)
    (fun w => (hntm.1 w).1) (fun w => (hntm.1 w).2)

private example :
    MultiTapeTM.DecidableInTimeAndSpace ({w : List Bool | w = [] ∨ w.head? = some true} :
      Language Bool) MultiTapeTM.encBits (fun w => w.length + 1) (fun _ => 0) := by
  apply MultiTapeTM.decidableInTimeAndSpace_zeroSpace_of_isRegular
  refine ⟨Option Bool, inferInstance,
    ⟨fun s b => match s with | none => some b | some b₀ => some b₀, none,
      {s | s = none ∨ s = some true}⟩, ?_⟩
  ext w
  cases w with
  | nil =>
    simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_nil]
    exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
  | cons b t =>
    have hconst : ∀ (u : List Bool),
        DFA.evalFrom ⟨fun s b => match s with | none => some b | some b₀ => some b₀, none,
          {s | s = none ∨ s = some true}⟩ (some b) u = some b := by
      intro u
      induction u with
      | nil => rfl
      | cons _ _ ih => exact ih
    simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons, hconst]
    change (some b = none ∨ some b = some true) ↔ (b :: t = [] ∨ some b = some true)
    simp

end Turing
