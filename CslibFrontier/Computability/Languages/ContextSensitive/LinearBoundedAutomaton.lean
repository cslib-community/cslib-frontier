/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.MultiTape.Space
public import Mathlib.Computability.Language
import CslibFrontier.Computability.Machines.Turing.MultiTape.Space

/-!
# Linear-bounded automata

A linear-bounded automaton (LBA) is defined as a bounded specialization of Frontier's native
nondeterministic multi-tape Turing machine `Turing.MultiTapeNTM` with one work tape, finite tape
alphabet and finite control, explicit left and right endmarkers framing every input word, and an
explicit linear bound `spaceCoeff * w.length + spaceConst` on visited work-tape cells
(`Turing.MultiTapeNTM.RunsInSpace`) [Mateescu and Salomaa, Section 2.4][MateescuSalomaa1997].

An input `w : List T` is presented on the read-only input tape framed by the distinct endmarkers
`leftEnd` and `rightEnd` (neither in the range of `embed : T ↪ Symbol`) as
`leftEnd :: w.map embed ++ [rightEnd]`. Acceptance follows `Turing.MultiTapeNTM`: some
computation path ends halted (`state = none`) with output `[acceptSymbol]`.

## Main definitions

* `Cslib.LinearBoundedAutomaton`: a finite-alphabet, finite-state 1-work-tape `Turing.MultiTapeNTM`
  with explicit input endmarkers and an explicit linear `RunsInSpace` bound.
* `Cslib.LinearBoundedAutomaton.framedInput`: the endmarked input word
  `leftEnd :: w.map embed ++ [rightEnd]`.
* `Cslib.LinearBoundedAutomaton.Accepts`, `Cslib.LinearBoundedAutomaton.language`: nondeterministic
  acceptance and recognized language.
* `Cslib.Language.IsLinearBounded`: languages recognized by a linear-bounded automaton.

## Main results

* `Cslib.LinearBoundedAutomaton.finiteInput`: the input alphabet of any LBA is finite.
* `Cslib.LinearBoundedAutomaton.one_le_spaceConst`: the additive space constant is at least `1`.
* `Cslib.LinearBoundedAutomaton.accepts_iff_exists_running`: acceptance is witnessed by a running
  step path terminating at a halted configuration with output `[acceptSymbol]`.

## References

* [A. Mateescu and A. Salomaa, *Aspects of Classical Language Theory*,
  Section 2.4][MateescuSalomaa1997]
-/

public section

namespace Cslib

open _root_.Turing

/-- A linear-bounded automaton over input alphabet `T`: a finite-alphabet, finite-state 1-work-tape
nondeterministic Turing machine (`Turing.MultiTapeNTM 1`) reading the endmarked input
`leftEnd :: w.map embed ++ [rightEnd]` and obeying an explicit linear work-tape space bound
`spaceCoeff * w.length + spaceConst` along every computation prefix. -/
structure LinearBoundedAutomaton (T : Type*) where
  /-- The finite tape alphabet. -/
  Symbol : Type
  /-- Finiteness of the tape alphabet. -/
  finiteSymbol : Finite Symbol
  /-- The finite control state type. -/
  State : Type
  /-- Finiteness of the control state type. -/
  finiteState : Finite State
  /-- Embedding of input terminals into the tape alphabet. -/
  embed : T ↪ Symbol
  /-- Left input endmarker. -/
  leftEnd : Symbol
  /-- Right input endmarker. -/
  rightEnd : Symbol
  /-- The left and right endmarkers are distinct. -/
  leftEnd_ne_rightEnd : leftEnd ≠ rightEnd
  /-- The left endmarker is not an embedded input symbol. -/
  leftEnd_notMem_range : leftEnd ∉ Set.range embed
  /-- The right endmarker is not an embedded input symbol. -/
  rightEnd_notMem_range : rightEnd ∉ Set.range embed
  /-- Output symbol marking acceptance. -/
  acceptSymbol : Symbol
  /-- The underlying 1-work-tape nondeterministic Turing machine. -/
  ntm : MultiTapeNTM 1 Symbol State
  /-- Linear tape-bound slope. -/
  spaceCoeff : ℕ
  /-- Linear tape-bound additive constant. -/
  spaceConst : ℕ
  /-- Every computation prefix on the endmarked input visits at most
  `spaceCoeff * w.length + spaceConst` work-tape cells. -/
  runsInLinearSpace : ∀ w : List T,
    ntm.RunsInSpace (leftEnd :: w.map embed ++ [rightEnd]) (spaceCoeff * w.length + spaceConst)

namespace LinearBoundedAutomaton

variable {T : Type*} (M : LinearBoundedAutomaton T)

/-- The endmarked input word `¢ w $` placed on the read-only input tape. -/
@[expose] def framedInput (w : List T) : List M.Symbol :=
  M.leftEnd :: w.map M.embed ++ [M.rightEnd]

@[simp]
theorem length_framedInput (w : List T) : (M.framedInput w).length = w.length + 2 := by
  simp [framedInput]

/-- `M` accepts `w` when some computation path on `M.framedInput w` ends halted with output
`[M.acceptSymbol]`. -/
@[expose] def Accepts (w : List T) : Prop :=
  ∃ p : M.ntm.ComputationPath (M.framedInput w), p.last.Halted ∧ p.last.output = [M.acceptSymbol]

/-- The language recognized by `M`. -/
@[expose] def language : Language T :=
  {w | M.Accepts w}

@[simp]
theorem mem_language_iff {w : List T} : w ∈ M.language ↔ M.Accepts w := Iff.rfl

/-- Because `embed : T ↪ M.Symbol` injects into a finite tape alphabet, `T` is finite. -/
theorem finiteInput (M : LinearBoundedAutomaton T) : Finite T :=
  haveI : Finite M.Symbol := M.finiteSymbol
  Finite.of_injective M.embed M.embed.injective

/-- Every LBA has additive space constant at least `1`, since the initial configuration on `[]`
already visits cell `0` of the work tape. -/
theorem one_le_spaceConst : 1 ≤ M.spaceConst := by
  have h := (M.runsInLinearSpace []).le
  simpa using h

/-- Every computation prefix on `M.framedInput w` obeys the linear space bound. -/
theorem runsInSpace (w : List T) :
    M.ntm.RunsInSpace (M.framedInput w) (M.spaceCoeff * w.length + M.spaceConst) :=
  M.runsInLinearSpace w

/-- Acceptance is equivalent to the existence of a running step series from the initial
configuration to a halted configuration with output `[M.acceptSymbol]`. -/
theorem accepts_iff_exists_running {w : List T} :
    M.Accepts w ↔
      ∃ q : RelSeries (M.ntm.runningStepRel (M.framedInput w)),
        q.head = M.ntm.initCfg (M.framedInput w) ∧ q.last.Halted ∧
          q.last.output = [M.acceptSymbol] := by
  constructor
  · rintro ⟨p, hhalt, hout⟩
    obtain ⟨q, hhead, hlast, -, -⟩ := MultiTapeNTM.RunPath.exists_running p.toRunPath hhalt
    exact ⟨q, hhead.trans p.head_eq, hlast ▸ hhalt, hlast ▸ hout⟩
  · rintro ⟨q, hhead, hhalt, hout⟩
    let p : M.ntm.RunPath (M.framedInput w) :=
      ⟨q.length, q.toFun, fun i => (q.step i).2⟩
    exact ⟨⟨p, hhead⟩, hhalt, hout⟩

end LinearBoundedAutomaton

namespace Language

/-- The class of languages recognized by a linear-bounded automaton. -/
@[expose] def IsLinearBounded {T : Type*} (L : Language T) : Prop :=
  ∃ M : LinearBoundedAutomaton T, M.language = L

end Language

/-! ### Non-vacuity and input-reading witness -/

/-- An input-reading LBA over `Bool` recognizing `{w | w.head? = some true}` using 1 work-tape
cell, verifying both an accepted word (`[true, false]`) and a rejected word (`[false]`). -/
private example :
    Language.IsLinearBounded ({w : List Bool | w.head? = some true} : Language Bool) := by
  let symEmbed : Bool ↪ Fin 4 :=
    ⟨fun b => if b then 3 else 2, fun a b h => by cases a <;> cases b <;> simp at h ⊢⟩
  let ntm : MultiTapeNTM 1 (Fin 4) Bool := {
    q₀ := false
    Tr := fun q inp _ act =>
      (q = false ∧ inp = some 0 ∧ act = ⟨.pos, fun _ => (none, .zero), none, some true⟩) ∨
      (q = true ∧ inp = some 3 ∧ act = ⟨.zero, fun _ => (none, .zero), some 0, none⟩)
  }
  let M : LinearBoundedAutomaton Bool := {
    Symbol := Fin 4, finiteSymbol := inferInstance
    State := Bool, finiteState := inferInstance
    embed := symEmbed, leftEnd := 0, rightEnd := 1, acceptSymbol := 0
    leftEnd_ne_rightEnd := by decide
    leftEnd_notMem_range := by rintro ⟨b, hb⟩; cases b <;> exact absurd hb (by decide)
    rightEnd_notMem_range := by rintro ⟨b, hb⟩; cases b <;> exact absurd hb (by decide)
    ntm := ntm, spaceCoeff := 0, spaceConst := 1
    runsInLinearSpace := fun w p => by
      have hpos : ∀ c ∈ p.toRunPath, c.workTapePos 0 ∈ ({0} : Finset ℤ) := by
        rintro c ⟨i, rfl⟩
        induction i using Fin.induction with
        | zero =>
          change p.toRunPath.head.workTapePos 0 ∈ _
          rw [p.head_eq]; simp [MultiTapeNTM.initCfg, Cfg.init]
        | succ i ih =>
          have hstep : ntm.Step (p.toRunPath i.castSucc) (p.toRunPath i.succ) := p.toRunPath.step i
          rcases hst : (p.toRunPath i.castSucc).state with _ | q
          · rw [(MultiTapeNTM.step_of_halt hst).mp hstep]; exact ih
          · simp only [MultiTapeNTM.Step, hst] at hstep
            obtain ⟨act, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩, hnext⟩ := hstep <;>
              simpa [hnext, Action.apply] using ih
      have hcard := MultiTapeNTM.RunPath.space_le_sum_card p.toRunPath (S := fun _ => {0})
        (fun c hc i => by obtain rfl := Fin.eq_zero i; exact hpos c hc)
      simpa [MultiTapeNTM.ComputationPath.space] using hcard
  }
  refine ⟨M, Set.ext fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨p, hhalt, _⟩
    have hinv : ∀ i : Fin (p.length + 1),
        let c := p.toRunPath i
        c = M.ntm.initCfg (M.framedInput w) ∨
        (c.state = some true ∧ c.inputPos.val = 2) ∨
        (c.state = none ∧ w.head? = some true) := by
      intro i
      induction i using Fin.induction with
      | zero => exact Or.inl p.head_eq
      | succ i ih =>
        have hstep : M.ntm.Step (p.toRunPath i.castSucc) (p.toRunPath i.succ) := p.toRunPath.step i
        rcases ih with h0 | ⟨hq, hpos⟩ | ⟨hq, hhead⟩
        · rw [h0] at hstep
          simp only [MultiTapeNTM.Step, MultiTapeNTM.initCfg, Cfg.init, M, ntm] at hstep
          obtain ⟨act, ⟨_, _, rfl⟩ | ⟨hfalse, _, _⟩, hnext⟩ := hstep
          · refine Or.inr (Or.inl ⟨by simp [hnext, Action.apply], ?_⟩)
            simp [hnext, Action.apply, moveInputPos, SignType.cast,
              LinearBoundedAutomaton.framedInput]
          · cases hfalse
        · simp only [MultiTapeNTM.Step, hq, M, ntm] at hstep
          obtain ⟨act, ⟨hfalse, _, _⟩ | ⟨_, hinp, rfl⟩, hnext⟩ := hstep
          · cases hfalse
          · refine Or.inr (Or.inr ⟨by simp [hnext, Action.apply], ?_⟩)
            have hsym := inputSymbolInner (cfg := p.toRunPath i.castSucc) 1 (by omega)
              (by rw [M.length_framedInput]; omega)
            rw [hsym] at hinp
            cases w with
            | nil => simp [LinearBoundedAutomaton.framedInput, M] at hinp
            | cons b bs =>
              cases b
              · simp only [LinearBoundedAutomaton.framedInput, M, List.map_cons, List.cons_append,
                  List.getElem_cons_succ, List.getElem_cons_zero, Option.some.injEq] at hinp
                exact absurd hinp (by decide)
              · rfl
        · rw [(MultiTapeNTM.step_of_halt hq).mp hstep]; exact Or.inr (Or.inr ⟨hq, hhead⟩)
    change (p.toRunPath (Fin.last p.length)).state = none at hhalt
    rcases hinv (Fin.last _) with h0 | ⟨hq, _⟩ | ⟨_, hhead⟩
    · rw [h0] at hhalt; cases hhalt
    · rw [hq] at hhalt; cases hhalt
    · exact hhead
  · intro hhead
    cases w with
    | nil => cases hhead
    | cons b bs =>
      obtain rfl : b = true := Option.some.inj hhead
      let x := M.framedInput (true :: bs)
      let c0 := M.ntm.initCfg x
      let c1 := (⟨.pos, fun _ => (none, .zero), none, some true⟩ : Action 1 _ _).apply c0
      let c2 := (⟨.zero, fun _ => (none, .zero), some 0, none⟩ : Action 1 _ _).apply c1
      have hlen : x.length = (true :: bs).length + 2 := M.length_framedInput (true :: bs)
      have hmod : (1 : ℕ) % (x.length + 2) = 1 := Nat.mod_eq_of_lt (by omega)
      have h01 : M.ntm.Step c0 c1 := ⟨_, Or.inl ⟨rfl, by
        rw [inputSymbolInner 0 (by simp [c0, MultiTapeNTM.initCfg, Cfg.init, hmod]) (by omega)]
        rfl, rfl⟩, rfl⟩
      have h12 : M.ntm.Step c1 c2 := ⟨_, Or.inr ⟨rfl, by
        rw [inputSymbolInner 1 (by
          simp [c1, c0, Action.apply, moveInputPos, MultiTapeNTM.initCfg, Cfg.init,
            SignType.cast, hmod, show (2 : ℕ) < x.length + 2 by omega]) (by omega)]
        rfl, rfl⟩, rfl⟩
      let s1 := (RelSeries.singleton (M.ntm.stepRel x) c0).snoc c1 h01
      let s2 := s1.snoc c2 (by
        change M.ntm.Step s1.last c2
        simp only [s1]
        exact h12)
      exact ⟨⟨s2, (RelSeries.head_snoc _ _ _).trans (RelSeries.head_snoc _ _ _)⟩,
        by simp [s2, c2, Action.apply, Cfg.Halted],
        by simp [s2, c2, c1, c0, Action.apply, MultiTapeNTM.initCfg, Cfg.init, M]⟩

end Cslib
