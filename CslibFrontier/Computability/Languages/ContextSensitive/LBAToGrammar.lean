/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextSensitive.Grammar
public import CslibFrontier.Computability.Languages.ContextSensitive.LinearBoundedAutomaton
import CslibFrontier.Computability.Languages.ContextSensitive.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Space
import Mathlib.Tactic.FinCases

/-!
# Translating linear-bounded automata to context-sensitive grammars

Every linear-bounded automaton `M : LinearBoundedAutomaton T` is simulated by a noncontracting
grammar (with all rules of left-hand-side length at most `2`), and hence by a context-sensitive
grammar via `Cslib.PhraseStructureGrammar.IsNoncontracting.exists_contextSensitive`
[Mateescu and Salomaa, Section 2.4][MateescuSalomaa1997].

For any nonempty input `w : List T` of length `n ≥ 1`, every reachable configuration of `M.ntm`
on `M.framedInput w` visits at most `s(n) = M.spaceCoeff * n + M.spaceConst` work-tape cells;
hence every work-head position and every non-blank work cell lies at distance strictly less than
`s(n)` from `0` (`Turing.MultiTapeNTM.RunPath.natAbs_lt_spaceUsedByTape`). Setting the constant
block size `K = M.spaceCoeff + M.spaceConst + 1`, we have `s(n) < K * n`, so the folded interval
`[-(K * n), K * n - 1]` fits into `n` grammar cells each carrying two tracks of `K` work cells
(nonnegative and negative) together with the original terminal symbol `w[j]`, boundary tags
(`left`/`mid`/`right`/`both`), and head-presence markers for the input and work heads.

A single token sweeps left-to-right and right-to-left across the `n` cells to verify the read
symbols, apply one transition of `M.ntm`, and transfer any head crossing a cell boundary. When
the simulated machine halts with output `[M.acceptSymbol]` (tracked via `Turing.OutputSummary`),
a cleanup sweep replaces every cell by its original terminal symbol `w[j]`. Empty-word acceptance
is handled directly by the chapter's `S → ε` convention.

## Main results

* `Cslib.LinearBoundedAutomaton.exists_noncontractingGrammar`: every linear-bounded automaton has
  an equivalent noncontracting grammar.
* `Cslib.LinearBoundedAutomaton.exists_contextSensitiveGrammar`: every linear-bounded automaton has
  an equivalent context-sensitive grammar.

## References

* [A. Mateescu and A. Salomaa, *Aspects of Classical Language Theory*,
  Section 2.4][MateescuSalomaa1997]
-/

public section

namespace Cslib

open _root_.Turing PostCorrespondence Relation PhraseStructureGrammar

section LBAToGrammar

variable {T : Type}

/-! ### Folded work-tape coordinates and input-head locations -/

/-- Block size `K` per grammar cell: satisfies `M.spaceCoeff * n + M.spaceConst < K * n` for
every `n ≥ 1`. -/
private abbrev blockSize (M : LinearBoundedAutomaton T) : ℕ :=
  M.spaceCoeff + M.spaceConst + 1

private theorem blockSize_pos (M : LinearBoundedAutomaton T) : 0 < blockSize M :=
  Nat.succ_pos _

private theorem spaceBound_lt_mul_blockSize (M : LinearBoundedAutomaton T) {n : ℕ} (hn : 1 ≤ n) :
    M.spaceCoeff * n + M.spaceConst < blockSize M * n := by
  have h1 : M.spaceConst ≤ M.spaceConst * n := Nat.le_mul_of_pos_right _ hn
  unfold blockSize
  nlinarith

/-- Folded work-tape coordinate: cell `j`, track `neg` (`false` for `≥ 0`, `true` for `< 0`),
and slot `r : Fin K`. -/
private def slotToInt (K : ℕ) (j : ℕ) (neg : Bool) (r : Fin K) : ℤ :=
  if neg then -((j * K + r.val + 1 : ℕ) : ℤ) else ((j * K + r.val : ℕ) : ℤ)

private theorem slotToInt_injective {K : ℕ} {j₁ j₂ : ℕ} {neg₁ neg₂ : Bool} {r₁ r₂ : Fin K}
    (h : slotToInt K j₁ neg₁ r₁ = slotToInt K j₂ neg₂ r₂) :
    j₁ = j₂ ∧ neg₁ = neg₂ ∧ r₁ = r₂ := by
  have hpair : neg₁ = neg₂ ∧ K * j₁ + r₁.val = K * j₂ + r₂.val := by
    cases neg₁ <;> cases neg₂ <;> simp only [slotToInt, Bool.false_eq_true, ↓reduceIte] at h
    · refine ⟨rfl, ?_⟩
      have : j₁ * K + r₁.val = j₂ * K + r₂.val := by omega
      linarith
    · omega
    · omega
    · refine ⟨rfl, ?_⟩
      have : j₁ * K + r₁.val = j₂ * K + r₂.val := by omega
      linarith
  have hK : 0 < K := Nat.pos_of_ne_zero fun h0 => by
    have := r₁.isLt
    omega
  have hdiv := congrArg (· / K) hpair.2
  have hmod := congrArg (· % K) hpair.2
  rw [Nat.mul_add_div hK, Nat.mul_add_div hK, Nat.div_eq_of_lt r₁.isLt,
    Nat.div_eq_of_lt r₂.isLt, Nat.add_zero, Nat.add_zero] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt r₁.isLt,
    Nat.mod_eq_of_lt r₂.isLt] at hmod
  exact ⟨hdiv, hpair.1, Fin.ext hmod⟩

/-- Boundary classification of a grammar cell inside a word of length `n ≥ 1`. -/
private inductive CellPos where
  | left
  | mid
  | right
  | both
deriving DecidableEq

private def CellPos.isLeft : CellPos → Bool
  | .left | .both => true
  | .mid | .right => false

private def CellPos.isRight : CellPos → Bool
  | .right | .both => true
  | .left | .mid => false

/-- Input head location stored inside a cell. `leavingLeft` is transient during a right-to-left
transfer. -/
private inductive InHeadLoc where
  | leftBlank
  | leftEnd
  | onCell
  | rightEnd
  | rightBlank
  | leavingLeft
deriving DecidableEq

/-- Work head location stored inside a cell. -/
private inductive WorkHeadLoc (K : ℕ) where
  | atSlot (neg : Bool) (r : Fin K)
  | leavingLeft (neg : Bool)
deriving DecidableEq

private def inHeadToPos (j : ℕ) : InHeadLoc → ℕ
  | .leftBlank => 0
  | .leftEnd => 1
  | .onCell => j + 2
  | .rightEnd => j + 3
  | .rightBlank => j + 4
  | .leavingLeft => j + 2

private def inHeadValidPos (pos : CellPos) : InHeadLoc → Prop
  | .leftBlank | .leftEnd => pos.isLeft = true
  | .onCell => True
  | .rightEnd | .rightBlank => pos.isRight = true
  | .leavingLeft => False

private def inHeadSymbol (M : LinearBoundedAutomaton T) (orig : T) :
    InHeadLoc → Option M.Symbol
  | .leftBlank => none
  | .leftEnd => some M.leftEnd
  | .onCell => some (M.embed orig)
  | .rightEnd => some M.rightEnd
  | .rightBlank => none
  | .leavingLeft => none

/-- Output-word summary for arbitrary `M.Symbol`, reusing `Turing.OutputSummary`. -/
private noncomputable def outSummaryOf (M : LinearBoundedAutomaton T) (out : List M.Symbol) :
    OutputSummary :=
  open Classical in
  OutputSummary.ofList (out.map fun s => decide (s = M.acceptSymbol))

private noncomputable def outAppend (M : LinearBoundedAutomaton T) (o : OutputSummary)
    (sym : Option M.Symbol) : OutputSummary :=
  open Classical in
  o.append (sym.map fun s => decide (s = M.acceptSymbol))

private theorem outSummaryOf_nil (M : LinearBoundedAutomaton T) :
    outSummaryOf M [] = .empty := rfl

private theorem outSummaryOf_append (M : LinearBoundedAutomaton T) (out : List M.Symbol)
    (sym : Option M.Symbol) :
    outSummaryOf M (out ++ sym.toList) = outAppend M (outSummaryOf M out) sym := by
  classical
  simp only [outSummaryOf, outAppend, List.map_append, ← OutputSummary.ofList_append]
  cases sym <;> rfl

private theorem outSummaryOf_eq_accept_iff (M : LinearBoundedAutomaton T) (out : List M.Symbol) :
    outSummaryOf M out = .accept ↔ out = [M.acceptSymbol] := by
  classical
  rw [outSummaryOf, OutputSummary.ofList_eq_accept_iff]
  cases out with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b rs => simp

/-! ### Grammar cells, tokens, and local transition functions -/

private structure CellData (M : LinearBoundedAutomaton T) where
  orig : T
  pos : CellPos
  inHead : Option InHeadLoc
  workTrack : Bool → Fin (blockSize M) → Option M.Symbol
  workHead : Option (WorkHeadLoc (blockSize M))

private inductive Token (M : LinearBoundedAutomaton T) where
  | idle (q : M.State) (out : OutputSummary)
  | scanRightStep (inSym workSym : Option M.Symbol)
      (act : Action 1 M.Symbol M.State) (out : OutputSummary)
      (seenIn seenWork : Bool)
  | scanRightMove (inSym workSym : Option M.Symbol)
      (act : Action 1 M.Symbol M.State) (out : OutputSummary)
      (seenIn seenWork carryIn : Bool) (carryWork : Option Bool)
  | scanLeftStep (nextState : Option M.State) (nextOut : OutputSummary)
  | scanLeftMove (nextState : Option M.State) (nextOut : OutputSummary)
      (carryIn : Bool) (carryWork : Option Bool)
  | cleanup

private inductive LbaNT (T : Type) (M : LinearBoundedAutomaton T) where
  | start
  | gen
  | cell (tok : Option (Token M)) (data : CellData M)

private theorem finite_lbaNT (M : LinearBoundedAutomaton T) : Finite (LbaNT T M) := by
  have : Finite T := M.finiteInput
  have : Finite M.Symbol := M.finiteSymbol
  have : Finite M.State := M.finiteState
  let _ : Fintype T := Fintype.ofFinite T
  let _ : Fintype M.Symbol := Fintype.ofFinite M.Symbol
  let _ : Fintype M.State := Fintype.ofFinite M.State
  have : Finite SignType := Finite.of_injective
    (fun s : SignType => match s with | .neg => (0 : Fin 3) | .zero => 1 | .pos => 2)
    (fun x y h => by cases x <;> cases y <;> simp_all)
  have : Finite CellPos := Finite.of_injective
    (fun p : CellPos => match p with | .left => (0 : Fin 4) | .mid => 1 | .right => 2 | .both => 3)
    (fun x y h => by cases x <;> cases y <;> simp_all)
  have : Finite InHeadLoc := Finite.of_injective
    (fun l : InHeadLoc => match l with
      | .leftBlank => (0 : Fin 6) | .leftEnd => 1 | .onCell => 2
      | .rightEnd => 3 | .rightBlank => 4 | .leavingLeft => 5)
    (fun x y h => by cases x <;> cases y <;> simp_all)
  have : Finite (WorkHeadLoc (blockSize M)) := Finite.of_injective
    (fun l : WorkHeadLoc (blockSize M) => match l with
      | .atSlot neg r => Sum.inl (neg, r)
      | .leavingLeft neg => Sum.inr neg)
    (fun x y h => by cases x <;> cases y <;> simp_all)
  have : Finite (Action 1 M.Symbol M.State) := Finite.of_injective
    (fun a : Action 1 M.Symbol M.State => (a.inputTape, a.workTapes 0, a.output, a.state))
    (fun a b h => by
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, hw, rfl, rfl⟩
      congr 1
      funext i; fin_cases i; exact hw)
  have : Finite (CellData M) := Finite.of_injective
    (fun d : CellData M => (d.orig, d.pos, d.inHead, d.workTrack, d.workHead))
    (fun a b h => by cases a; cases b; simp_all)
  have : Finite (Token M) := Finite.of_injective
    (fun t : Token M => match t with
      | .idle q o => Sum.inl (Sum.inl (q, o))
      | .scanRightStep i w a o si sw => Sum.inl (Sum.inr (i, w, a, o, si, sw))
      | .scanRightMove i w a o si sw ci cw => Sum.inr (Sum.inl (i, w, a, o, si, sw, ci, cw))
      | .scanLeftStep q o => Sum.inr (Sum.inr (Sum.inl (q, o)))
      | .scanLeftMove q o ci cw => Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, o, ci, cw))))
      | .cleanup => Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
    (fun x y h => by cases x <;> cases y <;> simp_all)
  exact Finite.of_injective
    (fun x : LbaNT T M => match x with
      | .start => Sum.inl false
      | .gen => Sum.inl true
      | .cell tok d => Sum.inr (tok, d))
    (fun x y h => by cases x <;> cases y <;> simp_all)

private def blankTrack (M : LinearBoundedAutomaton T) :
    Bool → Fin (blockSize M) → Option M.Symbol :=
  fun _ _ => none

private def initCell (M : LinearBoundedAutomaton T) (a : T) (pos : CellPos) : CellData M where
  orig := a
  pos := pos
  inHead := some .leftEnd
  workTrack := blankTrack M
  workHead := some (.atSlot false ⟨0, blockSize_pos M⟩)

private def blankCell (M : LinearBoundedAutomaton T) (a : T) (pos : CellPos) : CellData M where
  orig := a
  pos := pos
  inHead := none
  workTrack := blankTrack M
  workHead := none

/-- Local input-head update during the left-to-right sweep. -/
private noncomputable def stepInHead (M : LinearBoundedAutomaton T) (orig : T) (pos : CellPos)
    (inSym : Option M.Symbol) (move : SignType) (seenIn : Bool) (cur : Option InHeadLoc) :
    Option (Option InHeadLoc × Bool × Bool) :=
  open Classical in
  if seenIn then some (cur, true, false)
  else match cur with
  | none => some (none, false, false)
  | some .leavingLeft => none
  | some loc =>
    if inHeadValidPos pos loc ∧ inHeadSymbol M orig loc = inSym then
      match loc, move with
      | .leftBlank, .neg | .leftBlank, .zero => some (some .leftBlank, true, false)
      | .leftBlank, .pos => some (some .leftEnd, true, false)
      | .leftEnd, .neg => some (some .leftBlank, true, false)
      | .leftEnd, .zero => some (some .leftEnd, true, false)
      | .leftEnd, .pos => some (some .onCell, true, false)
      | .onCell, .zero => some (some .onCell, true, false)
      | .onCell, .neg =>
        if pos.isLeft then some (some .leftEnd, true, false)
        else some (some .leavingLeft, true, false)
      | .onCell, .pos =>
        if pos.isRight then some (some .rightEnd, true, false)
        else some (none, true, true)
      | .rightEnd, .neg => some (some .onCell, true, false)
      | .rightEnd, .zero => some (some .rightEnd, true, false)
      | .rightEnd, .pos => some (some .rightBlank, true, false)
      | .rightBlank, .neg => some (some .rightEnd, true, false)
      | .rightBlank, .zero | .rightBlank, .pos => some (some .rightBlank, true, false)
      | .leavingLeft, _ => none
    else none

/-- Local work-head update during the left-to-right sweep. -/
private noncomputable def stepWorkHead (M : LinearBoundedAutomaton T) (pos : CellPos)
    (workSym : Option M.Symbol) (wAct : Option (Option M.Symbol) × SignType) (seenWork : Bool)
    (track : Bool → Fin (blockSize M) → Option M.Symbol)
    (cur : Option (WorkHeadLoc (blockSize M))) :
    Option ((Bool → Fin (blockSize M) → Option M.Symbol) ×
      Option (WorkHeadLoc (blockSize M)) × Bool × Option Bool) :=
  open Classical in
  if seenWork then some (track, cur, true, none)
  else match cur with
  | none => some (track, none, false, none)
  | some (.leavingLeft _) => none
  | some (.atSlot neg r) =>
    if track neg r = workSym then
      let track' : Bool → Fin (blockSize M) → Option M.Symbol :=
        match wAct.1 with
        | none => track
        | some v => fun b s => if b = neg ∧ s = r then v else track b s
      match wAct.2 with
      | .zero => some (track', some (.atSlot neg r), true, none)
      | .pos =>
        if neg = false then
          if h : r.val + 1 < blockSize M then
            some (track', some (.atSlot false ⟨r.val + 1, h⟩), true, none)
          else some (track', none, true, some false)
        else
          if h : 0 < r.val then
            some (track', some (.atSlot true ⟨r.val - 1, by omega⟩), true, none)
          else if pos.isLeft then
            some (track', some (.atSlot false ⟨0, blockSize_pos M⟩), true, none)
          else some (track', some (.leavingLeft true), true, none)
      | .neg =>
        if neg = false then
          if h : 0 < r.val then
            some (track', some (.atSlot false ⟨r.val - 1, by omega⟩), true, none)
          else if pos.isLeft then
            some (track', some (.atSlot true ⟨0, blockSize_pos M⟩), true, none)
          else some (track', some (.leavingLeft false), true, none)
        else
          if h : r.val + 1 < blockSize M then
            some (track', some (.atSlot true ⟨r.val + 1, h⟩), true, none)
          else some (track', none, true, some true)
    else none

private theorem stepInHead_some_false {M : LinearBoundedAutomaton T} {orig : T} {pos : CellPos}
    {inSym : Option M.Symbol} {move : SignType} {loc₀ : InHeadLoc}
    {inHead' : Option InHeadLoc} {seenIn' carryIn' : Bool}
    (h : stepInHead M orig pos inSym move false (some loc₀) =
      some (inHead', seenIn', carryIn')) :
    inHeadValidPos pos loc₀ ∧ inHeadSymbol M orig loc₀ = inSym ∧
    seenIn' = true ∧
    ((∃ loc', inHead' = some loc' ∧ carryIn' = false) ∨
     (inHead' = none ∧ carryIn' = true)) := by
  unfold stepInHead at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases hcond : inHeadValidPos pos loc₀ ∧ inHeadSymbol M orig loc₀ = inSym
  · cases loc₀ with
    | leavingLeft => cases h
    | leftBlank | leftEnd | rightEnd | rightBlank =>
      simp only [hcond] at h
      cases move <;>
        (simp only at h;
         rcases h with ⟨rfl, rfl, rfl⟩;
         exact ⟨hcond.1, hcond.2, rfl, Or.inl ⟨_, rfl, rfl⟩⟩)
    | onCell =>
      simp only [hcond] at h
      cases move with
      | zero =>
        simp only at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨hcond.1, hcond.2, rfl, Or.inl ⟨_, rfl, rfl⟩⟩
      | neg | pos =>
        split_ifs at h <;>
          (simp only [Option.some.injEq, Prod.mk.injEq] at h;
           rcases h with ⟨rfl, rfl, rfl⟩;
           exact ⟨hcond.1, hcond.2, rfl,
             by first | exact Or.inl ⟨_, rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩⟩)
  · cases loc₀ <;> simp only [hcond, ↓reduceIte] at h <;> cases h

private theorem stepWorkHead_some_false {M : LinearBoundedAutomaton T} {pos : CellPos}
    {workSym : Option M.Symbol} {wAct : Option (Option M.Symbol) × SignType}
    {track track' : Bool → Fin (blockSize M) → Option M.Symbol}
    {neg₁ : Bool} {r₁ : Fin (blockSize M)}
    {workHead' : Option (WorkHeadLoc (blockSize M))} {seenWork' : Bool}
    {carryWork' : Option Bool}
    (h : stepWorkHead M pos workSym wAct false track (some (.atSlot neg₁ r₁)) =
      some (track', workHead', seenWork', carryWork')) :
    track neg₁ r₁ = workSym ∧
    track' = (match wAct.1 with
      | none => track
      | some v => fun b s => if b = neg₁ ∧ s = r₁ then v else track b s) ∧
    seenWork' = true ∧
    ((∃ loc', workHead' = some loc' ∧ carryWork' = none) ∨
     (∃ neg', workHead' = none ∧ carryWork' = some neg')) := by
  rcases wAct with ⟨w1, w2⟩
  unfold stepWorkHead at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases hcond : track neg₁ r₁ = workSym
  · simp only [hcond, ↓reduceIte] at h
    cases w2 with
    | zero =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨hcond, rfl, rfl, Or.inl ⟨_, rfl, rfl⟩⟩
    | pos | neg =>
      cases neg₁ <;> simp only [Bool.true_eq_false, ↓reduceIte] at h <;>
        split_ifs at h <;>
        (simp only [Option.some.injEq, Prod.mk.injEq] at h;
         rcases h with ⟨rfl, rfl, rfl, rfl⟩;
         exact ⟨hcond, rfl, rfl,
           by first | exact Or.inl ⟨_, rfl, rfl⟩ | exact Or.inr ⟨_, rfl, rfl⟩⟩)
  · simp only [hcond, ↓reduceIte] at h; cases h

private noncomputable def scanRightLocal (M : LinearBoundedAutomaton T)
    (inSym workSym : Option M.Symbol) (act : Action 1 M.Symbol M.State)
    (seenIn seenWork : Bool) (d : CellData M) :
    Option (CellData M × Bool × Bool × Bool × Option Bool) := do
  let (inHead', seenIn', carryIn) ← stepInHead M d.orig d.pos inSym act.inputTape seenIn d.inHead
  let (track', workHead', seenWork', carryWork) ←
    stepWorkHead M d.pos workSym (act.workTapes 0) seenWork d.workTrack d.workHead
  pure ({ d with inHead := inHead', workTrack := track', workHead := workHead' },
    seenIn', seenWork', carryIn, carryWork)

private def depositWorkHead (M : LinearBoundedAutomaton T) (carryWork : Option Bool)
    (slot : Fin (blockSize M)) (cur : Option (WorkHeadLoc (blockSize M))) :
    Option (Option (WorkHeadLoc (blockSize M))) :=
  match carryWork with
  | none => some cur
  | some neg => match cur with | none => some (some (.atSlot neg slot)) | some _ => none

private def depositRight (M : LinearBoundedAutomaton T) (carryIn : Bool)
    (carryWork : Option Bool) (d : CellData M) : Option (CellData M) :=
  Option.bind (if carryIn then
      match d.inHead with | none => some (some .onCell) | some _ => none
    else some d.inHead) fun inHead' =>
  Option.bind (depositWorkHead M carryWork ⟨0, blockSize_pos M⟩ d.workHead) fun workHead' =>
    some { d with inHead := inHead', workHead := workHead' }

private def scanLeftLocal (M : LinearBoundedAutomaton T) (d : CellData M) :
    CellData M × Bool × Option Bool :=
  let (inHead', carryIn) := match d.inHead with
    | some .leavingLeft => (none, true)
    | other => (other, false)
  let (workHead', carryWork) := match d.workHead with
    | some (.leavingLeft neg) => (none, some neg)
    | other => (other, none)
  ({ d with inHead := inHead', workHead := workHead' }, carryIn, carryWork)

private def depositLeft (M : LinearBoundedAutomaton T) (carryIn : Bool)
    (carryWork : Option Bool) (d : CellData M) : Option (CellData M) :=
  Option.bind (if carryIn then
      match d.inHead with | none => some (some .onCell) | some _ => none
    else some d.inHead) fun inHead' =>
  Option.bind
    (depositWorkHead M carryWork ⟨blockSize M - 1, by unfold blockSize; omega⟩ d.workHead)
    fun workHead' =>
    some { d with inHead := inHead', workHead := workHead' }

private theorem depositRight_eq_some {M : LinearBoundedAutomaton T} {carryIn : Bool}
    {carryWork : Option Bool} {d d' : CellData M} :
    depositRight M carryIn carryWork d = some d' ↔
      ∃ inH' wh',
        (if carryIn then match d.inHead with | none => some (some .onCell) | some _ => none
         else some d.inHead) = some inH' ∧
        depositWorkHead M carryWork ⟨0, blockSize_pos M⟩ d.workHead = some wh' ∧
        { d with inHead := inH', workHead := wh' } = d' := by
  simp [depositRight, Option.bind_eq_some_iff]

private theorem depositLeft_eq_some {M : LinearBoundedAutomaton T} {carryIn : Bool}
    {carryWork : Option Bool} {d d' : CellData M} :
    depositLeft M carryIn carryWork d = some d' ↔
      ∃ inH' wh',
        (if carryIn then match d.inHead with | none => some (some .onCell) | some _ => none
         else some d.inHead) = some inH' ∧
        depositWorkHead M carryWork ⟨blockSize M - 1, by unfold blockSize; omega⟩ d.workHead =
          some wh' ∧
        { d with inHead := inH', workHead := wh' } = d' := by
  simp [depositLeft, Option.bind_eq_some_iff]

/-! ### Grammar rules -/

private inductive LbaRule (M : LinearBoundedAutomaton T) :
    Domino (Symbol T (LbaNT T M)) → Prop where
  | eps (h : M.Accepts []) : LbaRule M ⟨[.nonterminal .start], []⟩
  | genSingle (a : T) :
      LbaRule M ⟨[.nonterminal .start],
        [.nonterminal (.cell (some (.idle M.ntm.q₀ .empty)) (initCell M a .both))]⟩
  | genRight (a : T) :
      LbaRule M ⟨[.nonterminal .start],
        [.nonterminal .gen, .nonterminal (.cell none (blankCell M a .right))]⟩
  | genMid (a : T) :
      LbaRule M ⟨[.nonterminal .gen],
        [.nonterminal .gen, .nonterminal (.cell none (blankCell M a .mid))]⟩
  | genLeft (a : T) :
      LbaRule M ⟨[.nonterminal .gen],
        [.nonterminal (.cell (some (.idle M.ntm.q₀ .empty)) (initCell M a .left))]⟩
  | startStep (q : M.State) (out : OutputSummary) (inSym workSym : Option M.Symbol)
      (act : Action 1 M.Symbol M.State) (d : CellData M)
      (htr : M.ntm.Tr q inSym (fun _ => workSym) act) (hL : d.pos.isLeft = true) :
      LbaRule M ⟨[.nonterminal (.cell (some (.idle q out)) d)],
        [.nonterminal (.cell (some (.scanRightStep inSym workSym act out false false)) d)]⟩
  | rightLocal (inSym workSym : Option M.Symbol) (act : Action 1 M.Symbol M.State)
      (out : OutputSummary) (seenIn seenWork : Bool) (d d' : CellData M)
      (seenIn' seenWork' carryIn : Bool) (carryWork : Option Bool)
      (hupd : scanRightLocal M inSym workSym act seenIn seenWork d =
        some (d', seenIn', seenWork', carryIn, carryWork)) :
      LbaRule M
        ⟨[.nonterminal (.cell (some (.scanRightStep inSym workSym act out seenIn seenWork)) d)],
          [.nonterminal (.cell (some (.scanRightMove inSym workSym act out seenIn' seenWork'
            carryIn carryWork)) d')]⟩
  | rightMove (inSym workSym : Option M.Symbol) (act : Action 1 M.Symbol M.State)
      (out : OutputSummary) (seenIn seenWork carryIn : Bool) (carryWork : Option Bool)
      (d₁ d₂ d₂' : CellData M) (hR : d₁.pos.isRight = false)
      (hdep : depositRight M carryIn carryWork d₂ = some d₂') :
      LbaRule M ⟨[.nonterminal (.cell (some (.scanRightMove inSym workSym act out seenIn seenWork
          carryIn carryWork)) d₁), .nonterminal (.cell none d₂)],
        [.nonterminal (.cell none d₁),
         .nonterminal (.cell (some (.scanRightStep inSym workSym act out seenIn seenWork)) d₂')]⟩
  | turnLeft (inSym workSym : Option M.Symbol) (act : Action 1 M.Symbol M.State)
      (out : OutputSummary) (d : CellData M) (hR : d.pos.isRight = true) :
      LbaRule M ⟨[.nonterminal (.cell (some (.scanRightMove inSym workSym act out true true
          false none)) d)],
        [.nonterminal (.cell (some (.scanLeftStep act.state (outAppend M out act.output))) d)]⟩
  | leftLocal (q' : Option M.State) (out' : OutputSummary) (d d' : CellData M)
      (carryIn : Bool) (carryWork : Option Bool)
      (hupd : scanLeftLocal M d = (d', carryIn, carryWork)) :
      LbaRule M ⟨[.nonterminal (.cell (some (.scanLeftStep q' out')) d)],
        [.nonterminal (.cell (some (.scanLeftMove q' out' carryIn carryWork)) d')]⟩
  | leftMove (q' : Option M.State) (out' : OutputSummary) (carryIn : Bool)
      (carryWork : Option Bool) (d₁ d₁' d₂ : CellData M) (hL : d₂.pos.isLeft = false)
      (hdep : depositLeft M carryIn carryWork d₁ = some d₁') :
      LbaRule M ⟨[.nonterminal (.cell none d₁),
         .nonterminal (.cell (some (.scanLeftMove q' out' carryIn carryWork)) d₂)],
        [.nonterminal (.cell (some (.scanLeftStep q' out')) d₁'),
         .nonterminal (.cell none d₂)]⟩
  | finishContinue (q' : M.State) (out' : OutputSummary) (d : CellData M)
      (hL : d.pos.isLeft = true) :
      LbaRule M ⟨[.nonterminal (.cell (some (.scanLeftMove (some q') out' false none)) d)],
        [.nonterminal (.cell (some (.idle q' out')) d)]⟩
  | finishAccept (d : CellData M) (hL : d.pos.isLeft = true) :
      LbaRule M ⟨[.nonterminal (.cell (some (.scanLeftMove none .accept false none)) d)],
        [.nonterminal (.cell (some .cleanup) d)]⟩
  | cleanupStep (d₁ d₂ : CellData M) (hR : d₁.pos.isRight = false) :
      LbaRule M ⟨[.nonterminal (.cell (some .cleanup) d₁), .nonterminal (.cell none d₂)],
        [.terminal d₁.orig, .nonterminal (.cell (some .cleanup) d₂)]⟩
  | cleanupEnd (d : CellData M) (hR : d.pos.isRight = true) :
      LbaRule M ⟨[.nonterminal (.cell (some .cleanup) d)], [.terminal d.orig]⟩

private theorem finite_lbaRule (M : LinearBoundedAutomaton T) :
    Set.Finite {d : Domino (Symbol T (LbaNT T M)) | LbaRule M d} := by
  have : Finite T := M.finiteInput
  have : Finite (LbaNT T M) := finite_lbaNT M
  have : Finite (Symbol T (LbaNT T M)) := Finite.of_injective
    (fun s : Symbol T (LbaNT T M) =>
      match s with | .terminal a => Sum.inl a | .nonterminal n => Sum.inr n)
    (fun x y h => by cases x <;> cases y <;> simp_all)
  let encShort (xs : List (Symbol T (LbaNT T M))) :
      Unit ⊕ Symbol T (LbaNT T M) ⊕ (Symbol T (LbaNT T M) × Symbol T (LbaNT T M)) :=
    match xs with
    | [] => .inl ()
    | [x] => .inr (.inl x)
    | [x, y] => .inr (.inr (x, y))
    | _ => .inl ()
  have hlen : ∀ d, LbaRule M d → d.top.length ≤ 2 ∧ d.bottom.length ≤ 2 := by
    intro d hd
    cases hd <;> simp
  have hsub : Set.InjOn
      (fun d : Domino (Symbol T (LbaNT T M)) => (encShort d.top, encShort d.bottom))
      {d | LbaRule M d} := by
    intro d₁ hd₁ d₂ hd₂ h
    have hl₁ := hlen d₁ hd₁
    have hl₂ := hlen d₂ hd₂
    have hshort : ∀ xs ys : List (Symbol T (LbaNT T M)),
        xs.length ≤ 2 → ys.length ≤ 2 → encShort xs = encShort ys → xs = ys := by
      intro xs ys hx hy heq
      rcases xs with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨_, _⟩⟩⟩ <;>
        rcases ys with _ | ⟨y₁, _ | ⟨y₂, _ | ⟨_, _⟩⟩⟩ <;>
        simp only [encShort, List.length_cons, List.length_nil] at hx hy heq <;>
        try omega
      all_goals try rfl
      all_goals cases heq
      all_goals rfl
    cases d₁; cases d₂
    simp only [Prod.mk.injEq] at h
    exact congrArg₂ Domino.mk (hshort _ _ hl₁.1 hl₂.1 h.1) (hshort _ _ hl₁.2 hl₂.2 h.2)
  exact Set.Finite.of_finite_image (Set.toFinite _) hsub

@[reducible] private noncomputable def lbaGrammar (M : LinearBoundedAutomaton T) :
    PhraseStructureGrammar T :=
  open Classical in
  { NT := LbaNT T M
    finiteNT := finite_lbaNT M
    initial := .start
    rules := (finite_lbaRule M).toFinset.toList
    hasNonterminal := by
      intro d hd
      have hr : LbaRule M d := by
        simpa [Finset.mem_toList, Set.Finite.mem_toFinset] using hd
      cases hr <;> exact ⟨_, List.mem_cons_self⟩ }

private theorem mem_lbaGrammar_rules {M : LinearBoundedAutomaton T}
    {d : Domino (Symbol T (LbaNT T M))} :
    d ∈ (lbaGrammar M).rules ↔ LbaRule M d := by
  classical
  simp [lbaGrammar, Finset.mem_toList, Set.Finite.mem_toFinset]

private theorem lbaGrammar_isNoncontracting (M : LinearBoundedAutomaton T) :
    (lbaGrammar M).IsNoncontracting := by
  have hno : ∀ d ∈ (lbaGrammar M).rules, Symbol.nonterminal LbaNT.start ∉ d.bottom := by
    intro d hd
    rw [mem_lbaGrammar_rules] at hd
    cases hd <;> simp
  refine ⟨fun d hd => ?_, fun _ => hno⟩
  rw [mem_lbaGrammar_rules] at hd
  cases hd
  · exact Or.inr ⟨rfl, rfl⟩
  all_goals exact Or.inl (by simp)

/-! ### Cell array representation and token-position uniqueness -/

private def cellsWithToken {M : LinearBoundedAutomaton T} (cells : List (CellData M))
    (idx : ℕ) (tok : Token M) : List (Symbol T (LbaNT T M)) :=
  cells.zipIdx.map fun ⟨d, i⟩ =>
    Symbol.nonterminal (.cell (if i = idx then some tok else none) d)

private def PosValid {M : LinearBoundedAutomaton T} (cells : List (CellData M)) : Prop :=
  ∀ (i : ℕ) (hi : i < cells.length),
    cells[i].pos.isLeft = decide (i = 0) ∧
    cells[i].pos.isRight = decide (i + 1 = cells.length)

private theorem length_cellsWithToken {M : LinearBoundedAutomaton T} (cells : List (CellData M))
    (idx : ℕ) (tok : Token M) : (cellsWithToken cells idx tok).length = cells.length := by
  simp [cellsWithToken]

private theorem getElem_cellsWithToken {M : LinearBoundedAutomaton T} (cells : List (CellData M))
    (idx : ℕ) (tok : Token M) {i : ℕ} (hi : i < cells.length) :
    (cellsWithToken cells idx tok)[i]'(by rw [length_cellsWithToken]; exact hi) =
      Symbol.nonterminal (.cell (if i = idx then some tok else none) cells[i]) := by
  simp [cellsWithToken]

private def cellSyms {M : LinearBoundedAutomaton T} (cells : List (CellData M)) :
    List (Symbol T (LbaNT T M)) :=
  cells.map fun d => .nonterminal (.cell none d)

@[simp]
private theorem length_cellSyms {M : LinearBoundedAutomaton T} (cells : List (CellData M)) :
    (cellSyms cells).length = cells.length :=
  List.length_map _

private theorem cellsWithToken_eq_split {M : LinearBoundedAutomaton T}
    (cells : List (CellData M)) {idx : ℕ} (hidx : idx < cells.length) (tok : Token M) :
    cellsWithToken cells idx tok =
      cellSyms (cells.take idx) ++ [.nonterminal (.cell (some tok) cells[idx])] ++
        cellSyms (cells.drop (idx + 1)) := by
  apply List.ext_getElem
  · simp only [length_cellsWithToken, List.length_append, length_cellSyms, List.length_take,
      List.length_singleton, List.length_drop]
    omega
  · intro i hi1 _
    rw [length_cellsWithToken] at hi1
    rw [getElem_cellsWithToken cells idx tok hi1]
    have hmin : min idx cells.length = idx := Nat.min_eq_left (Nat.le_of_lt hidx)
    by_cases hlt : i < idx
    · rw [List.getElem_append_left (by simp [hmin]; omega),
        List.getElem_append_left (by simp [hmin]; omega)]
      simp [cellSyms, Nat.ne_of_lt hlt]
    · by_cases heq : i = idx
      · subst i
        rw [List.getElem_append_left (by simp [hmin]), List.getElem_append_right (by simp [hmin])]
        simp [hmin]
      · rw [List.getElem_append_right (by simp [hmin]; omega)]
        simp [cellSyms, hmin, heq, show idx + 1 + (i - (idx + 1)) = i by omega]

private theorem cellsWithToken_set_same {M : LinearBoundedAutomaton T}
    (cells : List (CellData M)) {idx : ℕ} (hidx : idx < cells.length) (tok₁ tok₂ : Token M)
    (d' : CellData M) :
    ∃ p s,
      cellsWithToken cells idx tok₁ = p ++ [.nonterminal (.cell (some tok₁) cells[idx])] ++ s ∧
      cellsWithToken (cells.set idx d') idx tok₂ =
        p ++ [.nonterminal (.cell (some tok₂) d')] ++ s := by
  refine ⟨cellSyms (cells.take idx), cellSyms (cells.drop (idx + 1)),
    cellsWithToken_eq_split cells hidx tok₁, ?_⟩
  rw [cellsWithToken_eq_split (cells.set idx d') (by simpa using hidx) tok₂,
    List.take_set_of_le (le_refl _), List.drop_set_of_lt (Nat.lt_succ_self _),
    List.getElem_set_self]

private theorem cellsWithToken_set_right {M : LinearBoundedAutomaton T}
    (cells : List (CellData M)) {idx : ℕ} (hidx : idx + 1 < cells.length) (tok₁ tok₂ : Token M)
    (d₂' : CellData M) :
    ∃ p s,
      cellsWithToken cells idx tok₁ =
        p ++ [.nonterminal (.cell (some tok₁) cells[idx]),
              .nonterminal (.cell none cells[idx + 1])] ++ s ∧
      cellsWithToken (cells.set (idx + 1) d₂') (idx + 1) tok₂ =
        p ++ [.nonterminal (.cell none cells[idx]),
              .nonterminal (.cell (some tok₂) d₂')] ++ s := by
  refine ⟨cellSyms (cells.take idx), cellSyms (cells.drop (idx + 2)), ?_, ?_⟩
  · rw [cellsWithToken_eq_split cells (by omega) tok₁, List.drop_eq_getElem_cons hidx]
    simp only [cellSyms, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
  · rw [cellsWithToken_eq_split (cells.set (idx + 1) d₂') (by simpa using hidx) tok₂,
      List.take_add_one,
      List.getElem?_eq_getElem (by simpa using (show idx < cells.length by omega)),
      List.take_set_of_le (Nat.le_succ _), List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_succ_self _)),
      List.getElem_set_self, List.drop_set_of_lt (Nat.lt_succ_self _)]
    simp only [cellSyms, Option.toList_some, List.map_append, List.map_singleton,
      List.append_assoc, List.cons_append, List.nil_append]

private theorem cellsWithToken_set_left {M : LinearBoundedAutomaton T}
    (cells : List (CellData M)) {idx : ℕ} (hidx0 : 0 < idx) (hidx : idx < cells.length)
    (tok₁ tok₂ : Token M) (d₁' : CellData M) :
    ∃ p s,
      cellsWithToken cells idx tok₁ =
        p ++ [.nonterminal (.cell none cells[idx - 1]),
              .nonterminal (.cell (some tok₁) cells[idx])] ++ s ∧
      cellsWithToken (cells.set (idx - 1) d₁') (idx - 1) tok₂ =
        p ++ [.nonterminal (.cell (some tok₂) d₁'),
              .nonterminal (.cell none cells[idx])] ++ s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hidx0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  refine ⟨cellSyms (cells.take m), cellSyms (cells.drop (m + 2)), ?_, ?_⟩
  · rw [cellsWithToken_eq_split cells hidx tok₁, List.take_add_one,
      List.getElem?_eq_getElem (by omega)]
    simp only [cellSyms, Option.toList_some, List.map_append, List.map_singleton,
      List.append_assoc, List.cons_append, List.nil_append]
  · rw [cellsWithToken_eq_split (cells.set m d₁') (by simp; omega) tok₂,
      List.drop_eq_getElem_cons (by simp; omega), List.take_set_of_le (le_refl _),
      List.getElem_set_self, List.getElem_set_ne (Nat.ne_of_lt (Nat.lt_succ_self _)),
      List.drop_set_of_lt (by omega)]
    simp only [cellSyms, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]

private theorem cellsWithToken_split_of_eq {M : LinearBoundedAutomaton T}
    {cells : List (CellData M)} {idx : ℕ} (hidx : idx < cells.length) {tok tok' : Token M}
    {d : CellData M} {a b : List (Symbol T (LbaNT T M))}
    (heq : cellsWithToken cells idx tok = a ++ [.nonterminal (.cell (some tok') d)] ++ b) :
    a.length = idx ∧ tok' = tok ∧ d = cells[idx] ∧
      a = cellSyms (cells.take idx) ∧ b = cellSyms (cells.drop (idx + 1)) := by
  have haLt : a.length < cells.length := by
    have := congrArg List.length heq
    simp [length_cellsWithToken] at this
    omega
  have hget := congrArg (·[a.length]?) heq
  rw [List.getElem?_eq_getElem (by rw [length_cellsWithToken]; exact haLt),
    getElem_cellsWithToken cells idx tok haLt,
    List.getElem?_append_left (by simp), List.getElem?_append_right le_rfl] at hget
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Symbol.nonterminal.injEq,
    LbaNT.cell.injEq] at hget
  have haIdx : a.length = idx := by
    by_contra hne
    simp [hne] at hget
  subst haIdx
  simp only [↓reduceIte, Option.some.injEq] at hget
  rcases hget with ⟨htok, hd⟩
  subst htok hd
  have hsplit := cellsWithToken_eq_split cells hidx tok
  rw [hsplit, List.append_assoc, List.append_assoc] at heq
  have hlenEq : (cellSyms (cells.take a.length)).length = a.length := by
    simp [Nat.min_eq_left (Nat.le_of_lt haLt)]
  obtain ⟨haEq, htail⟩ := List.append_inj heq hlenEq
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at htail
  exact ⟨rfl, rfl, rfl, haEq.symm, htail.symm⟩

private theorem cellsWithToken_match_one {M : LinearBoundedAutomaton T}
    {cells : List (CellData M)} {idx : ℕ} (hidx : idx < cells.length) {tok tok' : Token M}
    {p s : List (Symbol T (LbaNT T M))} {d : CellData M}
    (heq : cellsWithToken cells idx tok = p ++ [.nonterminal (.cell (some tok') d)] ++ s) :
    p.length = idx ∧ tok' = tok ∧ d = cells[idx] ∧
      ∀ (tok₂ : Token M) (d' : CellData M),
        p ++ [.nonterminal (.cell (some tok₂) d')] ++ s =
          cellsWithToken (cells.set idx d') idx tok₂ := by
  obtain ⟨hpIdx, htok, hd, hpEq, hsEq⟩ := cellsWithToken_split_of_eq hidx heq
  refine ⟨hpIdx, htok, hd, fun tok₂ d' => ?_⟩
  rw [hpEq, hsEq, cellsWithToken_eq_split (cells.set idx d') (by simpa using hidx) tok₂,
    List.take_set_of_le (le_refl _), List.drop_set_of_lt (Nat.lt_succ_self _),
    List.getElem_set_self]

private theorem cellsWithToken_match_right {M : LinearBoundedAutomaton T}
    {cells : List (CellData M)} {idx : ℕ} (hidx : idx < cells.length) {tok tok' : Token M}
    {p s : List (Symbol T (LbaNT T M))} {d₁ d₂ : CellData M}
    (heq : cellsWithToken cells idx tok =
      p ++ [.nonterminal (.cell (some tok') d₁), .nonterminal (.cell none d₂)] ++ s) :
    p.length = idx ∧ ∃ hidx1 : idx + 1 < cells.length, tok' = tok ∧ d₁ = cells[idx] ∧
      d₂ = cells[idx + 1]'hidx1 ∧
      ∀ (tok₂ : Token M) (d₂' : CellData M),
        p ++ [.nonterminal (.cell none d₁), .nonterminal (.cell (some tok₂) d₂')] ++ s =
          cellsWithToken (cells.set (idx + 1) d₂') (idx + 1) tok₂ := by
  have heq' : cellsWithToken cells idx tok =
      p ++ [.nonterminal (.cell (some tok') d₁)] ++ (.nonterminal (.cell none d₂) :: s) := by
    simpa [List.append_assoc] using heq
  obtain ⟨hpIdx, htok, hd1, hpEq, hsEq⟩ := cellsWithToken_split_of_eq hidx heq'
  have hidx1 : idx + 1 < cells.length := by
    have := congrArg List.length hsEq
    simp at this
    omega
  rw [List.drop_eq_getElem_cons hidx1] at hsEq
  simp only [cellSyms, List.map_cons, List.cons.injEq, Symbol.nonterminal.injEq,
    LbaNT.cell.injEq, true_and] at hsEq
  refine ⟨hpIdx, hidx1, htok, hd1, hsEq.1, fun tok₂ d₂' => ?_⟩
  rw [hpEq, hsEq.2, hd1,
    cellsWithToken_eq_split (cells.set (idx + 1) d₂') (by simpa using hidx1) tok₂,
    List.take_add_one, List.getElem?_eq_getElem (by simpa using hidx),
    List.take_set_of_le (Nat.le_succ _), List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_succ_self _)),
    List.getElem_set_self, List.drop_set_of_lt (Nat.lt_succ_self _)]
  simp only [cellSyms, Option.toList_some, List.map_append, List.map_singleton,
    List.append_assoc, List.cons_append, List.nil_append]

private theorem cellsWithToken_match_left {M : LinearBoundedAutomaton T}
    {cells : List (CellData M)} {idx : ℕ} (hidx : idx < cells.length) {tok tok' : Token M}
    {p s : List (Symbol T (LbaNT T M))} {d₁ d₂ : CellData M}
    (heq : cellsWithToken cells idx tok =
      p ++ [.nonterminal (.cell none d₁), .nonterminal (.cell (some tok') d₂)] ++ s) :
    p.length + 1 = idx ∧ 0 < idx ∧ tok' = tok ∧
      d₁ = cells[idx - 1]'(by omega) ∧ d₂ = cells[idx] ∧
      ∀ (tok₂ : Token M) (d₁' : CellData M),
        p ++ [.nonterminal (.cell (some tok₂) d₁'), .nonterminal (.cell none d₂)] ++ s =
          cellsWithToken (cells.set (idx - 1) d₁') (idx - 1) tok₂ := by
  have heq' : cellsWithToken cells idx tok =
      (p ++ [.nonterminal (.cell none d₁)]) ++ [.nonterminal (.cell (some tok') d₂)] ++ s := by
    simpa [List.append_assoc] using heq
  obtain ⟨hp1Idx, htok, hd2, hpEq, hsEq⟩ := cellsWithToken_split_of_eq hidx heq'
  simp only [List.length_append, List.length_singleton] at hp1Idx
  subst hp1Idx
  rw [List.take_add_one, List.getElem?_eq_getElem (by omega)] at hpEq
  simp only [cellSyms, Option.toList_some, List.map_append, List.map_singleton] at hpEq
  obtain ⟨hpEq', hd1Eq⟩ := List.append_inj hpEq
    (by simp [Nat.min_eq_left (show p.length ≤ cells.length by omega)])
  simp only [List.cons.injEq, Symbol.nonterminal.injEq, LbaNT.cell.injEq, true_and,
    and_true] at hd1Eq
  refine ⟨rfl, Nat.succ_pos _, htok, by simpa using hd1Eq, hd2, fun tok₂ d₁' => ?_⟩
  simp only [Nat.add_sub_cancel]
  conv_lhs => rw [hpEq', hsEq, hd2]
  rw [cellsWithToken_eq_split (cells.set p.length d₁') (by simp; omega) tok₂,
    List.drop_eq_getElem_cons (l := cells.set p.length d₁') (by simpa using hidx),
    List.take_set_of_le (le_refl _),
    List.getElem_set_self, List.getElem_set_ne (Nat.ne_of_lt (Nat.lt_succ_self _)),
    List.drop_set_of_lt (by omega)]
  simp only [cellSyms, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]

private theorem cellsWithToken_drop_zero {M : LinearBoundedAutomaton T}
    (cells : List (CellData M)) {m : ℕ} (hm : m < cells.length) (tok : Token M) :
    cellsWithToken (cells.drop m) 0 tok =
      .nonterminal (.cell (some tok) cells[m]) :: cellSyms (cells.drop (m + 1)) := by
  rw [cellsWithToken_eq_split (cells.drop m) (by simp; omega) tok]
  simp [cellSyms, List.drop_drop]

private def UniqueAt {α β : Type*} (f : α → Option β) (xs : List α)
    (j₀ : Fin xs.length) (v : β) : Prop :=
  ∀ j : Fin xs.length, f xs[j] = if j = j₀ then some v else none

private def AllNone {α β : Type*} (f : α → Option β) (xs : List α) : Prop :=
  ∀ j : Fin xs.length, f xs[j] = none

private theorem UniqueAt.get_eq {α β : Type*} {f : α → Option β} {xs : List α}
    {j₀ : Fin xs.length} {v : β} (h : UniqueAt f xs j₀ v) {m : ℕ} (hm : m < xs.length)
    (heq : j₀.val = m) : f xs[m] = some v := by
  have := h j₀
  simpa [Fin.getElem_fin, heq] using this

private theorem UniqueAt.get_ne {α β : Type*} {f : α → Option β} {xs : List α}
    {j₀ : Fin xs.length} {v : β} (h : UniqueAt f xs j₀ v) {m : ℕ} (hm : m < xs.length)
    (hne : j₀.val ≠ m) : f xs[m] = none := by
  have := h ⟨m, hm⟩
  have hne' : (⟨m, hm⟩ : Fin xs.length) ≠ j₀ := fun e => hne (congrArg Fin.val e).symm
  simpa [hne'] using this

private theorem UniqueAt.set_unchanged {α β : Type*} {f : α → Option β} {xs : List α}
    {j₀ : Fin xs.length} {v : β} (h : UniqueAt f xs j₀ v) {m : ℕ} (hm : m < xs.length)
    {d' : α} (hd : f d' = f xs[m]) :
    UniqueAt f (xs.set m d') ⟨j₀.val, by simp⟩ v := by
  intro j
  simp only [Fin.getElem_fin]
  by_cases hjm : j.val = m
  · simp only [hjm, List.getElem_set_self, hd]
    have := h ⟨m, hm⟩
    simpa [Fin.ext_iff, hjm] using this
  · rw [List.getElem_set_ne (Ne.symm hjm)]
    have := h ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
    simpa [Fin.ext_iff] using this

private theorem UniqueAt.set_target {α β : Type*} {f : α → Option β} {xs : List α}
    {j₀ : Fin xs.length} {v : β} (h : UniqueAt f xs j₀ v) {m : ℕ} (_hm : m < xs.length)
    (heq : j₀.val = m) {d' : α} {v' : β} (hd : f d' = some v') :
    UniqueAt f (xs.set m d') ⟨j₀.val, by simp⟩ v' := by
  intro j
  simp only [Fin.getElem_fin]
  by_cases hjm : j.val = m
  · have hjEq : j = ⟨j₀.val, by simp⟩ := Fin.ext (by dsimp only; omega)
    simp [hjEq, heq, List.getElem_set_self, hd]
  · rw [List.getElem_set_ne (Ne.symm hjm)]
    have := h ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
    simpa [Fin.ext_iff, show j.val ≠ j₀.val by omega] using this

private theorem UniqueAt.set_clear {α β : Type*} {f : α → Option β} {xs : List α}
    {j₀ : Fin xs.length} {v : β} (h : UniqueAt f xs j₀ v) {m : ℕ} (_hm : m < xs.length)
    (heq : j₀.val = m) {d' : α} (hd : f d' = none) :
    AllNone f (xs.set m d') := by
  intro j
  simp only [Fin.getElem_fin]
  by_cases hjm : j.val = m
  · simp [hjm, List.getElem_set_self, hd]
  · rw [List.getElem_set_ne (Ne.symm hjm)]
    have := h ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
    simpa [Fin.ext_iff, show j.val ≠ j₀.val by omega] using this

private theorem AllNone.set_some {α β : Type*} {f : α → Option β} {xs : List α}
    (h : AllNone f xs) {m : ℕ} (_hm : m < xs.length) {d' : α} {k : ℕ}
    (hk : k < (xs.set m d').length) (hkm : k = m) {v' : β} (hd : f d' = some v') :
    UniqueAt f (xs.set m d') ⟨k, hk⟩ v' := by
  subst hkm
  intro j
  simp only [Fin.getElem_fin]
  by_cases hjm : j.val = k
  · have hjEq : j = ⟨k, hk⟩ := Fin.ext hjm
    simp [hjEq, List.getElem_set_self, hd]
  · have hne : j ≠ ⟨k, hk⟩ := fun e => hjm (congrArg Fin.val e)
    have hnone := h ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
    simp only [Fin.getElem_fin] at hnone
    rw [List.getElem_set_ne (Ne.symm hjm), hnone]
    simp [hne]

private theorem getElem_set_field_eq {α β : Type*} (g : α → β) {xs : List α} {m : ℕ}
    (hm : m < xs.length) {d' : α} (hd : g d' = g xs[m]) {j : ℕ} (hj : j < xs.length) :
    g ((xs.set m d')[j]'(by simpa using hj)) = g xs[j] := by
  by_cases hjm : j = m
  · subst hjm
    simp [List.getElem_set_self, hd]
  · simp [List.getElem_set_ne (Ne.symm hjm)]

private theorem getElem_set_fin_field_eq {α β : Type*} (g : α → β) {xs : List α} {m : ℕ}
    (hm : m < xs.length) {d' : α} (hd : g d' = g xs[m]) (j : Fin xs.length) :
    g (xs.set m d')[(⟨j.val, by simp⟩ : Fin (xs.set m d').length)] = g xs[j] :=
  getElem_set_field_eq g hm hd j.isLt

private theorem workTracks_set_unchanged {M : LinearBoundedAutomaton T}
    {cells : List (CellData M)} {m : ℕ} (hm : m < cells.length) {d' : CellData M}
    (hd : d'.workTrack = cells[m].workTrack) {tape : ℤ → Option M.Symbol}
    (htracks : ∀ (j : ℕ) (hj : j < cells.length) neg r,
      cells[j].workTrack neg r = tape (slotToInt (blockSize M) j neg r)) :
    ∀ (j : ℕ) (hj : j < (cells.set m d').length) neg r,
      (cells.set m d')[j].workTrack neg r = tape (slotToInt (blockSize M) j neg r) := by
  intro j hj neg r
  have hj' : j < cells.length := by rwa [List.length_set] at hj
  rw [getElem_set_field_eq CellData.workTrack hm hd hj']
  exact htracks j hj' neg r

/-! ### Configuration representation and sweep correctness -/

private structure TapeRep (M : LinearBoundedAutomaton T) {w : List T}
    (cells : List (CellData M))
    (c : Cfg 1 M.Symbol M.State (M.framedInput w)) : Prop where
  orig : cells.map CellData.orig = w
  nonempty : 1 ≤ cells.length
  posValid : PosValid cells
  workCells : ∀ (j : ℕ) (hj : j < cells.length) (neg : Bool) (r : Fin (blockSize M)),
    cells[j].workTrack neg r = c.workTapes 0 (slotToInt (blockSize M) j neg r)
  inHead : ∃ (j₀ : Fin cells.length) (loc₀ : InHeadLoc),
    inHeadValidPos cells[j₀].pos loc₀ ∧
    inHeadToPos j₀.val loc₀ = c.inputPos.val ∧
    UniqueAt CellData.inHead cells j₀ loc₀
  workHead : ∃ (j₁ : Fin cells.length) (neg₁ : Bool) (r₁ : Fin (blockSize M)),
    slotToInt (blockSize M) j₁.val neg₁ r₁ = c.workTapePos 0 ∧
    UniqueAt CellData.workHead cells j₁ (.atSlot neg₁ r₁)

private theorem inHeadSymbol_eq_inputSymbol {M : LinearBoundedAutomaton T} {w : List T}
    {cells : List (CellData M)} {c : Cfg 1 M.Symbol M.State (M.framedInput w)}
    (horig : cells.map CellData.orig = w) (hposV : PosValid cells) {j₀ : Fin cells.length}
    {loc₀ : InHeadLoc} (hval : inHeadValidPos cells[j₀].pos loc₀)
    (hpos : inHeadToPos j₀.val loc₀ = c.inputPos.val) :
    inHeadSymbol M cells[j₀].orig loc₀ = c.inputSymbol := by
  have hlen : cells.length = w.length := by simpa using congrArg List.length horig
  have hfl : (M.framedInput w).length = w.length + 2 := M.length_framedInput w
  have hpv := hposV j₀.val j₀.isLt
  cases loc₀ with
  | leftBlank =>
    simp only [inHeadToPos] at hpos
    rw [inHeadSymbol, inputSymbol_eq_none_of_boundary (Or.inl hpos.symm)]
  | leftEnd =>
    simp only [inHeadToPos] at hpos
    rw [inHeadSymbol, inputSymbolInner 0 (by omega) (by omega)]
    rfl
  | onCell =>
    simp only [inHeadToPos] at hpos
    rw [inHeadSymbol, inputSymbolInner (j₀.val + 1) (by omega) (by omega)]
    have hwj : w[j₀.val]'(by omega) = cells[j₀].orig := by
      have h := congrArg (·[j₀.val]?) horig
      rw [List.getElem?_map, List.getElem?_eq_getElem j₀.isLt,
        List.getElem?_eq_getElem (by omega)] at h
      simpa using h.symm
    simp [LinearBoundedAutomaton.framedInput, List.getElem_append_left,
      show j₀.val < w.length by omega, hwj]
  | rightEnd =>
    have hjR : j₀.val + 1 = cells.length := by
      simp only [inHeadValidPos, Fin.getElem_fin] at hval
      rw [hpv.2] at hval
      exact of_decide_eq_true hval
    simp only [inHeadToPos] at hpos
    rw [inHeadSymbol, inputSymbolInner (w.length + 1) (by omega) (by omega)]
    simp [LinearBoundedAutomaton.framedInput, List.getElem_append_right]
  | rightBlank =>
    have hjR : j₀.val + 1 = cells.length := by
      simp only [inHeadValidPos, Fin.getElem_fin] at hval
      rw [hpv.2] at hval
      exact of_decide_eq_true hval
    simp only [inHeadToPos] at hpos
    rw [inHeadSymbol, inputSymbol_eq_none_of_boundary (Or.inr (by omega))]
  | leavingLeft => cases hval

private theorem moveInputPos_of_stepInHead {M : LinearBoundedAutomaton T} {w : List T}
    {cells : List (CellData M)} {c : Cfg 1 M.Symbol M.State (M.framedInput w)}
    (horig : cells.map CellData.orig = w) (hposV : PosValid cells) {j₀ : Fin cells.length}
    {loc₀ : InHeadLoc} (hval : inHeadValidPos cells[j₀].pos loc₀)
    (hpos : inHeadToPos j₀.val loc₀ = c.inputPos.val)
    (move : SignType) :
    match stepInHead M cells[j₀].orig cells[j₀].pos c.inputSymbol move false (some loc₀) with
    | some (some .leavingLeft, true, false) =>
      0 < j₀.val ∧ inHeadToPos (j₀.val - 1) .onCell = (moveInputPos c.inputPos move).val
    | some (some loc', true, false) =>
      inHeadValidPos cells[j₀].pos loc' ∧
        inHeadToPos j₀.val loc' = (moveInputPos c.inputPos move).val
    | some (none, true, true) =>
      j₀.val + 1 < cells.length ∧
        inHeadToPos (j₀.val + 1) .onCell = (moveInputPos c.inputPos move).val
    | _ => False := by
  have hlen : cells.length = w.length := by simpa using congrArg List.length horig
  have hfl : (M.framedInput w).length = w.length + 2 := M.length_framedInput w
  have hpv := hposV j₀.val j₀.isLt
  have hsym := inHeadSymbol_eq_inputSymbol horig hposV hval hpos
  have hmv := val_moveInputPos_eq c.inputPos move
  have hfl' : ((M.framedInput w).length : ℤ) + 1 = (cells.length : ℤ) + 3 := by omega
  rw [hfl'] at hmv
  unfold stepInHead
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases loc₀ with
  | leavingLeft => cases hval
  | leftBlank =>
    have hj0 : j₀.val = 0 := of_decide_eq_true (hpv.1.symm.trans hval)
    simp only [hval, hsym, and_self, ↓reduceIte]
    cases move with
    | neg | zero | pos =>
      simp only [inHeadToPos, inHeadValidPos, SignType.cast] at hpos hmv ⊢
      exact ⟨hval, by omega⟩
  | leftEnd =>
    have hj0 : j₀.val = 0 := of_decide_eq_true (hpv.1.symm.trans hval)
    simp only [hval, hsym, and_self, ↓reduceIte]
    cases move with
    | neg =>
      simp only [inHeadToPos, inHeadValidPos, SignType.cast] at hpos hmv ⊢
      exact ⟨hval, by omega⟩
    | zero =>
      simp only [inHeadToPos, inHeadValidPos, SignType.cast] at hpos hmv ⊢
      exact ⟨hval, by omega⟩
    | pos =>
      simp only [inHeadToPos, inHeadValidPos, SignType.cast] at hpos hmv ⊢
      exact ⟨trivial, by omega⟩
  | onCell =>
    simp only [hval, hsym, and_self, ↓reduceIte]
    cases move with
    | neg =>
      simp only [inHeadToPos, SignType.cast] at hpos hmv ⊢
      cases hL : cells[j₀].pos.isLeft
      · have hjPos : 0 < j₀.val := by
          simp only [Fin.getElem_fin] at hL
          rw [hpv.1] at hL
          simp only [decide_eq_false_iff_not] at hL
          omega
        exact ⟨hjPos, by omega⟩
      · have hj0 : j₀.val = 0 := of_decide_eq_true (hpv.1.symm.trans hL)
        exact ⟨hL, by dsimp only; omega⟩
    | zero =>
      simp only [inHeadToPos, inHeadValidPos, SignType.cast] at hpos hmv ⊢
      exact ⟨trivial, by omega⟩
    | pos =>
      simp only [inHeadToPos, SignType.cast] at hpos hmv ⊢
      cases hR : cells[j₀].pos.isRight
      · have hjLt : j₀.val + 1 < cells.length := by
          simp only [Fin.getElem_fin] at hR
          rw [hpv.2] at hR
          simp only [decide_eq_false_iff_not] at hR
          omega
        exact ⟨hjLt, by omega⟩
      · have hjEnd : j₀.val + 1 = cells.length := of_decide_eq_true (hpv.2.symm.trans hR)
        exact ⟨hR, by dsimp only; omega⟩
  | rightEnd =>
    have hjEnd : j₀.val + 1 = cells.length := of_decide_eq_true (hpv.2.symm.trans hval)
    simp only [hval, hsym, and_self, ↓reduceIte]
    cases move with
    | neg =>
      simp only [inHeadToPos, inHeadValidPos, SignType.cast] at hpos hmv ⊢
      exact ⟨trivial, by omega⟩
    | zero =>
      simp only [inHeadToPos, inHeadValidPos, SignType.cast] at hpos hmv ⊢
      exact ⟨hval, by omega⟩
    | pos =>
      simp only [inHeadToPos, inHeadValidPos, SignType.cast] at hpos hmv ⊢
      exact ⟨hval, by omega⟩
  | rightBlank =>
    have hjEnd : j₀.val + 1 = cells.length := of_decide_eq_true (hpv.2.symm.trans hval)
    simp only [hval, hsym, and_self, ↓reduceIte]
    cases move with
    | neg | zero | pos =>
      simp only [inHeadToPos, inHeadValidPos, SignType.cast] at hpos hmv ⊢
      exact ⟨hval, by omega⟩

private theorem workHead_of_stepWorkHead {M : LinearBoundedAutomaton T} {w : List T}
    {cells : List (CellData M)} {c : Cfg 1 M.Symbol M.State (M.framedInput w)}
    (hposV : PosValid cells) {j₁ : Fin cells.length} {neg₁ : Bool}
    {r₁ : Fin (blockSize M)} {track : Bool → Fin (blockSize M) → Option M.Symbol}
    (htrack : ∀ b s, track b s = c.workTapes 0 (slotToInt (blockSize M) j₁.val b s))
    (hpos : slotToInt (blockSize M) j₁.val neg₁ r₁ = c.workTapePos 0)
    (wAct : Option (Option M.Symbol) × SignType) :
    let newPos : ℤ := c.workTapePos 0 + wAct.2
    match stepWorkHead M cells[j₁].pos (c.workTapeSymbols 0) wAct false
        track (some (.atSlot neg₁ r₁)) with
    | some (track', some (.atSlot neg' r'), true, none) =>
      slotToInt (blockSize M) j₁.val neg' r' = newPos ∧
      ∀ b s, track' b s =
        (wAct.1.elim (c.workTapes 0) (fun v => Function.update (c.workTapes 0) (c.workTapePos 0) v))
          (slotToInt (blockSize M) j₁.val b s)
    | some (track', some (.leavingLeft neg'), true, none) =>
      0 < j₁.val ∧
      slotToInt (blockSize M) (j₁.val - 1) neg' ⟨blockSize M - 1, by unfold blockSize; omega⟩ =
        newPos ∧
      ∀ b s, track' b s =
        (wAct.1.elim (c.workTapes 0) (fun v => Function.update (c.workTapes 0) (c.workTapePos 0) v))
          (slotToInt (blockSize M) j₁.val b s)
    | some (track', none, true, some neg') =>
      slotToInt (blockSize M) (j₁.val + 1) neg' ⟨0, blockSize_pos M⟩ = newPos ∧
      ∀ b s, track' b s =
        (wAct.1.elim (c.workTapes 0) (fun v => Function.update (c.workTapes 0) (c.workTapePos 0) v))
          (slotToInt (blockSize M) j₁.val b s)
    | _ => False := by
  have hpv := hposV j₁.val j₁.isLt
  have hsym : track neg₁ r₁ = c.workTapeSymbols 0 := by
    rw [htrack neg₁ r₁, hpos]
    rfl
  have htrackEq : ∀ b s,
      (match wAct.1 with
        | none => track
        | some v => fun b' s' => if b' = neg₁ ∧ s' = r₁ then v else track b' s') b s =
      (wAct.1.elim (c.workTapes 0) (fun v => Function.update (c.workTapes 0) (c.workTapePos 0) v))
        (slotToInt (blockSize M) j₁.val b s) := by
    intro b s
    cases hw1 : wAct.1 with
    | none => exact htrack b s
    | some v =>
      simp only [Option.elim_some, Function.update_apply]
      by_cases hbs : b = neg₁ ∧ s = r₁
      · rcases hbs with ⟨rfl, rfl⟩
        simp [hpos]
      · have hne : slotToInt (blockSize M) j₁.val b s ≠ c.workTapePos 0 := by
          intro heq
          rw [← hpos] at heq
          obtain ⟨-, hb, hr⟩ := slotToInt_injective heq
          exact hbs ⟨hb, hr⟩
        simp [hbs, hne, htrack b s]
  have hprev : 0 < j₁.val →
      (j₁.val - 1) * blockSize M + (blockSize M - 1) + 1 = j₁.val * blockSize M := fun hjPos => by
    have := Nat.sub_add_cancel hjPos
    have hK' := Nat.sub_add_cancel (blockSize_pos M)
    nlinarith
  have hnext : ¬ r₁.val + 1 < blockSize M →
      (j₁.val + 1) * blockSize M = j₁.val * blockSize M + r₁.val + 1 := fun hr => by
    have h1 : r₁.val + 1 = blockSize M := by
      have := r₁.isLt
      omega
    nlinarith
  have hjPos_of : cells[j₁].pos.isLeft = false → 0 < j₁.val := fun hL => by
    simp only [Fin.getElem_fin] at hL
    rw [hpv.1] at hL
    simp only [decide_eq_false_iff_not] at hL
    omega
  unfold stepWorkHead
  simp only [Bool.false_eq_true, hsym, ↓reduceIte]
  cases hd : wAct.2 with
  | zero =>
    refine ⟨?_, htrackEq⟩
    simp [SignType.cast, hpos]
  | neg =>
    cases neg₁
    · simp only [↓reduceIte]
      split_ifs with hr hL
      · refine ⟨?_, htrackEq⟩
        simp only [slotToInt, Bool.false_eq_true, ↓reduceIte, SignType.cast] at hpos ⊢
        omega
      · have hj0 : j₁.val = 0 := of_decide_eq_true (hpv.1.symm.trans hL)
        refine ⟨?_, htrackEq⟩
        simp only [slotToInt, Bool.false_eq_true, ↓reduceIte, SignType.cast, hj0] at hpos ⊢
        omega
      · have hjPos := hjPos_of (Bool.eq_false_iff.mpr hL)
        have h1 := hprev hjPos
        refine ⟨hjPos, ?_, htrackEq⟩
        simp only [slotToInt, Bool.false_eq_true, ↓reduceIte, SignType.cast] at hpos ⊢
        omega
    · simp only [Bool.true_eq_false, ↓reduceIte]
      split_ifs with hr
      · refine ⟨?_, htrackEq⟩
        simp only [slotToInt, ↓reduceIte, SignType.cast] at hpos ⊢
        omega
      · have h1 := hnext hr
        refine ⟨?_, htrackEq⟩
        simp only [slotToInt, ↓reduceIte, SignType.cast] at hpos ⊢
        omega
  | pos =>
    cases neg₁
    · simp only [↓reduceIte]
      split_ifs with hr
      · refine ⟨?_, htrackEq⟩
        simp only [slotToInt, Bool.false_eq_true, ↓reduceIte, SignType.cast] at hpos ⊢
        omega
      · have h1 := hnext hr
        refine ⟨?_, htrackEq⟩
        simp only [slotToInt, Bool.false_eq_true, ↓reduceIte, SignType.cast] at hpos ⊢
        omega
    · simp only [Bool.true_eq_false, ↓reduceIte]
      split_ifs with hr hL
      · refine ⟨?_, htrackEq⟩
        simp only [slotToInt, ↓reduceIte, SignType.cast] at hpos ⊢
        omega
      · have hj0 : j₁.val = 0 := of_decide_eq_true (hpv.1.symm.trans hL)
        refine ⟨?_, htrackEq⟩
        simp only [slotToInt, Bool.false_eq_true, ↓reduceIte, SignType.cast, hj0] at hpos ⊢
        omega
      · have hjPos := hjPos_of (Bool.eq_false_iff.mpr hL)
        have h1 := hprev hjPos
        refine ⟨hjPos, ?_, htrackEq⟩
        simp only [slotToInt, ↓reduceIte, SignType.cast] at hpos ⊢
        omega

/-! ### Deterministic sweep invariants (for soundness and completeness together) -/

/-- State of the input head after processing the prefix `< m` (or `≤ m` when `isMove = true`)
during a right sweep. -/
private def InRightInv (M : LinearBoundedAutomaton T) {w : List T}
    (cells : List (CellData M)) (c : Cfg 1 M.Symbol M.State (M.framedInput w))
    (inSym : Option M.Symbol) (move : SignType)
    (m : ℕ) (isMove : Bool) (seenIn carryIn : Bool) : Prop :=
  ∃ (j₀ : Fin cells.length) (loc₀ : InHeadLoc),
    inHeadValidPos cells[j₀].pos loc₀ ∧
    inHeadToPos j₀.val loc₀ = c.inputPos.val ∧
    let passed : Bool := if isMove then decide (j₀.val ≤ m) else decide (j₀.val < m)
    seenIn = passed ∧
    (passed = false → carryIn = false ∧ UniqueAt CellData.inHead cells j₀ loc₀) ∧
    (passed = true →
      inSym = c.inputSymbol ∧
      match stepInHead M cells[j₀].orig cells[j₀].pos c.inputSymbol move false (some loc₀) with
      | some (some loc', true, false) =>
        carryIn = false ∧ UniqueAt CellData.inHead cells j₀ loc'
      | some (none, true, true) =>
        if isMove = true ∧ m = j₀.val then
          carryIn = true ∧ AllNone CellData.inHead cells
        else
          carryIn = false ∧ ∃ hj : j₀.val + 1 < cells.length,
            UniqueAt CellData.inHead cells ⟨j₀.val + 1, hj⟩ .onCell
      | _ => False)

/-- State of the work tape and work head after processing the prefix `< m` (or `≤ m` when
`isMove = true`) during a right sweep. -/
private def WorkRightInv (M : LinearBoundedAutomaton T) {w : List T}
    (cells : List (CellData M)) (c : Cfg 1 M.Symbol M.State (M.framedInput w))
    (workSym : Option M.Symbol) (wAct : Option (Option M.Symbol) × SignType)
    (m : ℕ) (isMove : Bool) (seenWork : Bool) (carryWork : Option Bool) : Prop :=
  ∃ (j₁ : Fin cells.length) (neg₁ : Bool) (r₁ : Fin (blockSize M)),
    slotToInt (blockSize M) j₁.val neg₁ r₁ = c.workTapePos 0 ∧
    let passed : Bool := if isMove then decide (j₁.val ≤ m) else decide (j₁.val < m)
    seenWork = passed ∧
    (passed = false →
      carryWork = none ∧
      (∀ (j : ℕ) (hj : j < cells.length) neg r,
        cells[j].workTrack neg r = c.workTapes 0 (slotToInt (blockSize M) j neg r)) ∧
      UniqueAt CellData.workHead cells j₁ (.atSlot neg₁ r₁)) ∧
    (passed = true →
      workSym = c.workTapeSymbols 0 ∧
      (∀ (j : ℕ) (hj : j < cells.length) neg r,
        cells[j].workTrack neg r =
          (wAct.1.elim (c.workTapes 0)
            (fun v => Function.update (c.workTapes 0) (c.workTapePos 0) v))
            (slotToInt (blockSize M) j neg r)) ∧
      match stepWorkHead M cells[j₁].pos (c.workTapeSymbols 0) wAct false
          (fun b s => c.workTapes 0 (slotToInt (blockSize M) j₁.val b s))
          (some (.atSlot neg₁ r₁)) with
      | some (_, some loc', true, none) =>
        carryWork = none ∧ UniqueAt CellData.workHead cells j₁ loc'
      | some (_, none, true, some neg') =>
        if isMove = true ∧ m = j₁.val then
          carryWork = some neg' ∧ AllNone CellData.workHead cells
        else
          carryWork = none ∧ ∃ hj : j₁.val + 1 < cells.length,
            UniqueAt CellData.workHead cells ⟨j₁.val + 1, hj⟩ (.atSlot neg' ⟨0, blockSize_pos M⟩)
      | _ => False)

/-- State of the input head during a left sweep at index `m`. -/
private def InLeftInv (M : LinearBoundedAutomaton T) {w : List T}
    (cells : List (CellData M)) (c' : Cfg 1 M.Symbol M.State (M.framedInput w))
    (m : ℕ) (isMove : Bool) (carryIn : Bool) : Prop :=
  ∃ (j₀ : Fin cells.length) (loc₀ : InHeadLoc),
    inHeadValidPos cells[j₀].pos loc₀ ∧
    inHeadToPos j₀.val loc₀ = c'.inputPos.val ∧
    ((carryIn = false ∧ UniqueAt CellData.inHead cells j₀ loc₀) ∨
    (loc₀ = .onCell ∧
      ∃ hj : j₀.val + 1 < cells.length,
        (isMove = true ∧ m = j₀.val + 1 ∧ carryIn = true ∧ AllNone CellData.inHead cells) ∨
        ((if isMove then j₀.val + 1 < m else j₀.val + 1 ≤ m) ∧ carryIn = false ∧
          UniqueAt CellData.inHead cells ⟨j₀.val + 1, hj⟩ .leavingLeft)))

/-- State of the work head during a left sweep at index `m`. -/
private def WorkLeftInv (M : LinearBoundedAutomaton T) {w : List T}
    (cells : List (CellData M)) (c' : Cfg 1 M.Symbol M.State (M.framedInput w))
    (m : ℕ) (isMove : Bool) (carryWork : Option Bool) : Prop :=
  (∀ (j : ℕ) (hj : j < cells.length) neg r,
    cells[j].workTrack neg r = c'.workTapes 0 (slotToInt (blockSize M) j neg r)) ∧
  ∃ (j₁ : Fin cells.length) (neg₁ : Bool) (r₁ : Fin (blockSize M)),
    slotToInt (blockSize M) j₁.val neg₁ r₁ = c'.workTapePos 0 ∧
    ((carryWork = none ∧ UniqueAt CellData.workHead cells j₁ (.atSlot neg₁ r₁)) ∨
    (r₁.val = blockSize M - 1 ∧
      ∃ hj : j₁.val + 1 < cells.length,
        (isMove = true ∧ m = j₁.val + 1 ∧ carryWork = some neg₁ ∧
          AllNone CellData.workHead cells) ∨
        ((if isMove then j₁.val + 1 < m else j₁.val + 1 ≤ m) ∧ carryWork = none ∧
          UniqueAt CellData.workHead cells ⟨j₁.val + 1, hj⟩ (.leavingLeft neg₁))))

/-! ### Global invariant of `lbaGrammar M` -/

private inductive LbaInv (M : LinearBoundedAutomaton T) :
    List (Symbol T (LbaNT T M)) → Prop where
  | start : LbaInv M [.nonterminal .start]
  | eps (hacc : M.Accepts []) : LbaInv M []
  | gen (mid : List T) (b : T) :
      LbaInv M (.nonterminal .gen ::
        (mid.map (fun c => .nonterminal (.cell none (blankCell M c .mid))) ++
          [.nonterminal (.cell none (blankCell M b .right))]))
  | idle (w : List T) (cells : List (CellData M))
      (path : M.ntm.ComputationPath (M.framedInput w)) (q : M.State)
      (hq : path.last.state = some q) (hrep : TapeRep M cells path.last) :
      LbaInv M (cellsWithToken cells 0 (.idle q (outSummaryOf M path.last.output)))
  | scanRight (w : List T) (cells : List (CellData M))
      (path : M.ntm.ComputationPath (M.framedInput w)) (q : M.State)
      (inSym workSym : Option M.Symbol) (act : Action 1 M.Symbol M.State)
      (m : ℕ) (hm : m < cells.length) (isMove seenIn seenWork carryIn : Bool)
      (carryWork : Option Bool)
      (hq : path.last.state = some q) (htr : M.ntm.Tr q inSym (fun _ => workSym) act)
      (horig : cells.map CellData.orig = w) (hne : 1 ≤ cells.length) (hpv : PosValid cells)
      (hcarry0 : isMove = false → carryIn = false ∧ carryWork = none)
      (hinR : InRightInv M cells path.last inSym act.inputTape m isMove seenIn carryIn)
      (hworkR : WorkRightInv M cells path.last workSym (act.workTapes 0) m isMove seenWork
        carryWork) :
      LbaInv M (cellsWithToken cells m
        (if isMove then
          .scanRightMove inSym workSym act (outSummaryOf M path.last.output) seenIn seenWork
            carryIn carryWork
        else .scanRightStep inSym workSym act (outSummaryOf M path.last.output) seenIn seenWork))
  | scanLeft (w : List T) (cells : List (CellData M))
      (path : M.ntm.ComputationPath (M.framedInput w))
      (m : ℕ) (hm : m < cells.length) (isMove carryIn : Bool) (carryWork : Option Bool)
      (horig : cells.map CellData.orig = w) (hne : 1 ≤ cells.length) (hpv : PosValid cells)
      (hcarry0 : isMove = false → carryIn = false ∧ carryWork = none)
      (hinL : InLeftInv M cells path.last m isMove carryIn)
      (hworkL : WorkLeftInv M cells path.last m isMove carryWork) :
      LbaInv M (cellsWithToken cells m
        (if isMove then .scanLeftMove path.last.state (outSummaryOf M path.last.output)
          carryIn carryWork
        else .scanLeftStep path.last.state (outSummaryOf M path.last.output)))
  | cleanup (w : List T) (cells : List (CellData M)) (m : ℕ)
      (hacc : M.Accepts w) (horig : cells.map CellData.orig = w)
      (hne : 1 ≤ cells.length) (hpv : PosValid cells) (_hmle : m ≤ cells.length) :
      LbaInv M ((w.take m).map Symbol.terminal ++
        (if m < cells.length then cellsWithToken (cells.drop m) 0 .cleanup else []))

/-! ### Sweep preservation lemmas -/

private theorem posValid_set_same_pos {M : LinearBoundedAutomaton T} {cells : List (CellData M)}
    (hpv : PosValid cells) {m : ℕ} (hm : m < cells.length) {d' : CellData M}
    (hpos : d'.pos = cells[m].pos) : PosValid (cells.set m d') := by
  intro i hi
  have hi' : i < cells.length := by rwa [List.length_set] at hi
  rw [List.length_set, getElem_set_field_eq CellData.pos hm hpos hi']
  exact hpv i hi'

private theorem map_orig_set_same {M : LinearBoundedAutomaton T} {cells : List (CellData M)}
    {m : ℕ} (hm : m < cells.length) {d' : CellData M} (horig : d'.orig = cells[m].orig) :
    (cells.set m d').map CellData.orig = cells.map CellData.orig := by
  apply List.ext_getElem (by simp)
  intro i hi1 _
  have hi' : i < cells.length := by rwa [List.length_map, List.length_set] at hi1
  rw [List.getElem_map, List.getElem_map]
  exact getElem_set_field_eq CellData.orig hm horig hi'

private theorem inRightInv_local {M : LinearBoundedAutomaton T} {w : List T}
    {cells : List (CellData M)} {c : Cfg 1 M.Symbol M.State (M.framedInput w)}
    {inSym : Option M.Symbol} {move : SignType} {m : ℕ} (hm : m < cells.length)
    {seenIn seenIn' carryIn' : Bool} {inHead' : Option InHeadLoc} {d' : CellData M}
    (hrep : cells.map CellData.orig = w ∧ PosValid cells)
    (hinv : InRightInv M cells c inSym move m false seenIn false)
    (hstep : stepInHead M cells[m].orig cells[m].pos inSym move seenIn cells[m].inHead =
      some (inHead', seenIn', carryIn'))
    (hd' : d'.orig = cells[m].orig ∧ d'.pos = cells[m].pos ∧ d'.inHead = inHead') :
    InRightInv M (cells.set m d') c inSym move m true seenIn' carryIn' := by
  obtain ⟨j₀, loc₀, hval, hpos, hseen, hnot, hyes⟩ := hinv
  have hpos_j0 := getElem_set_fin_field_eq CellData.pos hm hd'.2.1 j₀
  have horig_j0 := getElem_set_fin_field_eq CellData.orig hm hd'.1 j₀
  refine ⟨⟨j₀.val, by simp⟩, loc₀, hpos_j0.symm ▸ hval, hpos, ?_, ?_, ?_⟩
  · by_cases hlt : j₀.val < m
    · rw [show seenIn = true by simpa [hlt] using hseen] at hstep
      simp only [stepInHead, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨-, rfl, -⟩
      simp [show j₀.val ≤ m by omega]
    · obtain ⟨-, hcells⟩ := hnot (by simp [hlt])
      rw [show seenIn = false by simpa [hlt] using hseen] at hstep
      by_cases heq : j₀.val = m
      · rw [hcells.get_eq hm heq] at hstep
        obtain ⟨-, -, rfl, -⟩ := stepInHead_some_false hstep
        simp [heq]
      · rw [hcells.get_ne hm heq] at hstep
        simp only [stepInHead, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at hstep
        rcases hstep with ⟨-, rfl, -⟩
        simp [show ¬ j₀.val ≤ m by omega]
  · intro hnot'
    have hgt : m < j₀.val := by
      simp only [↓reduceIte, decide_eq_false_iff_not] at hnot'
      omega
    obtain ⟨-, hcells⟩ := hnot (by simp [show ¬ j₀.val < m by omega])
    rw [show seenIn = false by simpa [show ¬ j₀.val < m by omega] using hseen,
      hcells.get_ne hm (by omega)] at hstep
    simp only [stepInHead, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, -, rfl⟩
    exact ⟨rfl, hcells.set_unchanged hm (hd'.2.2.trans (hcells.get_ne hm (by omega)).symm)⟩
  · intro hyes'
    have hle : j₀.val ≤ m := by simpa using hyes'
    by_cases hlt : j₀.val < m
    · rw [show seenIn = true by simpa [hlt] using hseen] at hstep
      simp only [stepInHead, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, -, rfl⟩
      obtain ⟨hinEq, hmatch⟩ := hyes (by simp [hlt])
      refine ⟨hinEq, ?_⟩
      rw [horig_j0, hpos_j0]
      split at hmatch
      · rename_i loc' heqS
        rw [heqS]
        exact ⟨rfl, hmatch.2.set_unchanged hm hd'.2.2⟩
      · rename_i heqS
        rw [heqS]
        simp only [Bool.false_eq_true, false_and, ↓reduceIte] at hmatch
        simp only [show m ≠ j₀.val by omega, and_false, ↓reduceIte]
        obtain ⟨-, hj1, hcells⟩ := hmatch
        exact ⟨trivial, by simpa using hj1, hcells.set_unchanged hm hd'.2.2⟩
      · exact False.elim hmatch
    · have heq : j₀.val = m := by omega
      obtain ⟨-, hcells⟩ := hnot (by simp [hlt])
      rw [show seenIn = false by simpa [hlt] using hseen, hcells.get_eq hm heq] at hstep
      have horigEq : cells[j₀].orig = cells[m].orig := by simp only [Fin.getElem_fin, heq]
      have hposEq : cells[j₀].pos = cells[m].pos := by simp only [Fin.getElem_fin, heq]
      obtain ⟨-, hsymCond, rfl, hres⟩ := stepInHead_some_false hstep
      have hinEq : inSym = c.inputSymbol :=
        hsymCond.symm.trans (horigEq ▸ inHeadSymbol_eq_inputSymbol hrep.1 hrep.2 hval hpos)
      refine ⟨hinEq, ?_⟩
      rw [horig_j0, hpos_j0]
      have hstep' : stepInHead M cells[j₀].orig cells[j₀].pos c.inputSymbol move false (some loc₀) =
          some (inHead', true, carryIn') := by
        rw [horigEq, hposEq, ← hinEq]
        exact hstep
      rw [hstep']
      rcases hres with ⟨loc', rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, hcells.set_target hm heq hd'.2.2⟩
      · simp only [heq, and_self, ↓reduceIte]
        exact ⟨trivial, hcells.set_clear hm heq hd'.2.2⟩

private theorem inRightInv_move {M : LinearBoundedAutomaton T} {w : List T}
    {cells : List (CellData M)} {c : Cfg 1 M.Symbol M.State (M.framedInput w)}
    {inSym : Option M.Symbol} {move : SignType} {m : ℕ} (hm1 : m + 1 < cells.length)
    {seenIn carryIn : Bool} {d₂' : CellData M}
    (hinv : InRightInv M cells c inSym move m true seenIn carryIn)
    (hdep : (if carryIn then
        match cells[m + 1].inHead with | none => some (some .onCell) | some _ => none
      else some cells[m + 1].inHead) = some d₂'.inHead)
    (hd2 : d₂'.orig = cells[m + 1].orig ∧ d₂'.pos = cells[m + 1].pos) :
    InRightInv M (cells.set (m + 1) d₂') c inSym move (m + 1) false seenIn false := by
  obtain ⟨j₀, loc₀, hval, hpos, hseen, hnot, hyes⟩ := hinv
  have hpos_j0 := getElem_set_fin_field_eq CellData.pos hm1 hd2.2 j₀
  have horig_j0 := getElem_set_fin_field_eq CellData.orig hm1 hd2.1 j₀
  have heqPass : decide (j₀.val < m + 1) = decide (j₀.val ≤ m) := by simp
  refine ⟨⟨j₀.val, by simp⟩, loc₀, hpos_j0.symm ▸ hval, hpos,
    by simpa [heqPass] using hseen, ?_, ?_⟩
  · intro hnot'
    obtain ⟨hcarry, hcells⟩ := hnot (heqPass ▸ hnot')
    rw [hcarry] at hdep
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdep
    exact ⟨rfl, hcells.set_unchanged hm1 hdep.symm⟩
  · intro hyes'
    obtain ⟨hinEq, hmatch⟩ := hyes (heqPass ▸ hyes')
    refine ⟨hinEq, ?_⟩
    rw [horig_j0, hpos_j0]
    split at hmatch
    · rename_i loc' heqS
      rw [heqS]
      obtain ⟨hcarry, hcells⟩ := hmatch
      rw [hcarry] at hdep
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdep
      exact ⟨rfl, hcells.set_unchanged hm1 hdep.symm⟩
    · rename_i heqS
      rw [heqS]
      simp only [Bool.false_eq_true, false_and, ↓reduceIte]
      by_cases hmj : m = j₀.val
      · simp only [hmj, and_self, ↓reduceIte] at hmatch
        obtain ⟨hcarry, hcells⟩ := hmatch
        have hnone : cells[m + 1].inHead = none := hcells ⟨m + 1, hm1⟩
        rw [hcarry, hnone] at hdep
        simp only [↓reduceIte, Option.some.injEq] at hdep
        exact ⟨trivial, by rw [List.length_set]; omega,
          hcells.set_some hm1 (by rw [List.length_set]; omega) (by omega) hdep.symm⟩
      · simp only [hmj, and_false, ↓reduceIte] at hmatch
        obtain ⟨hcarry, hj1, hcells⟩ := hmatch
        rw [hcarry] at hdep
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdep
        exact ⟨trivial, by simpa using hj1, hcells.set_unchanged hm1 hdep.symm⟩
    · exact False.elim hmatch

private theorem workRightInv_local {M : LinearBoundedAutomaton T} {w : List T}
    {cells : List (CellData M)} {c : Cfg 1 M.Symbol M.State (M.framedInput w)}
    {workSym : Option M.Symbol} {wAct : Option (Option M.Symbol) × SignType}
    {m : ℕ} (hm : m < cells.length)
    {seenWork seenWork' : Bool} {carryWork' : Option Bool}
    {track' : Bool → Fin (blockSize M) → Option M.Symbol}
    {workHead' : Option (WorkHeadLoc (blockSize M))} {d' : CellData M}
    (hinv : WorkRightInv M cells c workSym wAct m false seenWork none)
    (hstep : stepWorkHead M cells[m].pos workSym wAct seenWork
      cells[m].workTrack cells[m].workHead =
      some (track', workHead', seenWork', carryWork'))
    (hd' : d'.pos = cells[m].pos ∧ d'.workTrack = track' ∧ d'.workHead = workHead') :
    WorkRightInv M (cells.set m d') c workSym wAct m true seenWork' carryWork' := by
  obtain ⟨j₁, neg₁, r₁, hpos, hseen, hnot, hyes⟩ := hinv
  have hpos_j1 := getElem_set_fin_field_eq CellData.pos hm hd'.1 j₁
  refine ⟨⟨j₁.val, by simp⟩, neg₁, r₁, hpos, ?_, ?_, ?_⟩
  · by_cases hlt : j₁.val < m
    · rw [show seenWork = true by simpa [hlt] using hseen] at hstep
      simp only [stepWorkHead, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨-, -, rfl, -⟩
      simp [show j₁.val ≤ m by omega]
    · obtain ⟨-, -, hcells⟩ := hnot (by simp [hlt])
      rw [show seenWork = false by simpa [hlt] using hseen] at hstep
      by_cases heq : j₁.val = m
      · rw [hcells.get_eq hm heq] at hstep
        obtain ⟨-, -, rfl, -⟩ := stepWorkHead_some_false hstep
        simp [heq]
      · rw [hcells.get_ne hm heq] at hstep
        simp only [stepWorkHead, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at hstep
        rcases hstep with ⟨-, -, rfl, -⟩
        simp [show ¬ j₁.val ≤ m by omega]
  · intro hnot'
    have hgt : m < j₁.val := by
      simp only [↓reduceIte, decide_eq_false_iff_not] at hnot'
      omega
    obtain ⟨-, htracks, hcells⟩ := hnot (by simp [show ¬ j₁.val < m by omega])
    rw [show seenWork = false by simpa [show ¬ j₁.val < m by omega] using hseen,
      hcells.get_ne hm (by omega)] at hstep
    simp only [stepWorkHead, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, rfl, -, rfl⟩
    exact ⟨rfl, workTracks_set_unchanged hm hd'.2.1 htracks,
      hcells.set_unchanged hm (hd'.2.2.trans (hcells.get_ne hm (by omega)).symm)⟩
  · intro hyes'
    have hle : j₁.val ≤ m := by simpa using hyes'
    by_cases hlt : j₁.val < m
    · rw [show seenWork = true by simpa [hlt] using hseen] at hstep
      simp only [stepWorkHead, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl, -, rfl⟩
      obtain ⟨hwsEq, htracks, hmatch⟩ := hyes (by simp [hlt])
      refine ⟨hwsEq, workTracks_set_unchanged hm hd'.2.1 htracks, ?_⟩
      rw [hpos_j1]
      split at hmatch
      · rename_i tr loc' heqS
        rw [heqS]
        exact ⟨rfl, hmatch.2.set_unchanged hm hd'.2.2⟩
      · rename_i tr neg' heqS
        rw [heqS]
        simp only [Bool.false_eq_true, false_and, ↓reduceIte] at hmatch
        simp only [show m ≠ j₁.val by omega, and_false, ↓reduceIte]
        obtain ⟨-, hj2, hcells⟩ := hmatch
        exact ⟨trivial, by simpa using hj2, hcells.set_unchanged hm hd'.2.2⟩
      · exact False.elim hmatch
    · have heq : j₁.val = m := by omega
      obtain ⟨-, htracks, hcells⟩ := hnot (by simp [hlt])
      rw [show seenWork = false by simpa [hlt] using hseen, hcells.get_eq hm heq] at hstep
      have htr_eq : cells[m].workTrack =
          fun b s => c.workTapes 0 (slotToInt (blockSize M) j₁.val b s) := by
        funext b s
        rw [htracks m hm b s, heq]
      rw [htr_eq] at hstep
      obtain ⟨hwsCond, htr_body, rfl, hres⟩ := stepWorkHead_some_false hstep
      have hwsEq : workSym = c.workTapeSymbols 0 := hwsCond.symm.trans (by rw [hpos]; rfl)
      have hposEq : cells[j₁].pos = cells[m].pos := by simp only [Fin.getElem_fin, heq]
      have hstep' : stepWorkHead M cells[j₁].pos (c.workTapeSymbols 0) wAct false
          (fun b s => c.workTapes 0 (slotToInt (blockSize M) j₁.val b s))
          (some (.atSlot neg₁ r₁)) = some (track', workHead', true, carryWork') := by
        rw [hposEq, ← hwsEq]
        exact hstep
      have htrackUpd : ∀ b s, track' b s =
          (wAct.1.elim (c.workTapes 0)
            (fun v => Function.update (c.workTapes 0) (c.workTapePos 0) v))
            (slotToInt (blockSize M) j₁.val b s) := by
        rw [htr_body]
        intro b s
        cases hw1 : wAct.1 with
        | none => rfl
        | some v =>
          simp only [Option.elim_some, Function.update_apply]
          by_cases hbs : b = neg₁ ∧ s = r₁
          · rcases hbs with ⟨rfl, rfl⟩
            simp [hpos]
          · have hne : slotToInt (blockSize M) j₁.val b s ≠ c.workTapePos 0 := by
              intro h
              rw [← hpos] at h
              obtain ⟨-, hb, hr⟩ := slotToInt_injective h
              exact hbs ⟨hb, hr⟩
            simp [hbs, hne]
      refine ⟨hwsEq, fun j hj neg r => ?_, ?_⟩
      · have hj' : j < cells.length := by rwa [List.length_set] at hj
        by_cases hjm : j = m
        · subst j
          simp only [List.getElem_set_self, hd'.2.1, ← heq]
          exact htrackUpd neg r
        · rw [List.getElem_set_ne (Ne.symm hjm), htracks j hj' neg r]
          cases hw1 : wAct.1 with
          | none => rfl
          | some v =>
            have hne : slotToInt (blockSize M) j neg r ≠ c.workTapePos 0 := by
              intro h
              rw [← hpos] at h
              obtain ⟨hj', -, -⟩ := slotToInt_injective h
              omega
            simp [Function.update_of_ne hne]
      · rw [hpos_j1, hstep']
        rcases hres with ⟨loc', rfl, rfl⟩ | ⟨neg', rfl, rfl⟩
        · exact ⟨rfl, hcells.set_target hm heq hd'.2.2⟩
        · simp only [heq, and_self, ↓reduceIte]
          exact ⟨trivial, hcells.set_clear hm heq hd'.2.2⟩

private theorem workRightInv_move {M : LinearBoundedAutomaton T} {w : List T}
    {cells : List (CellData M)} {c : Cfg 1 M.Symbol M.State (M.framedInput w)}
    {workSym : Option M.Symbol} {wAct : Option (Option M.Symbol) × SignType}
    {m : ℕ} (hm1 : m + 1 < cells.length) {seenWork : Bool} {carryWork : Option Bool}
    {d₂' : CellData M}
    (hinv : WorkRightInv M cells c workSym wAct m true seenWork carryWork)
    (hdep : depositWorkHead M carryWork ⟨0, blockSize_pos M⟩ cells[m + 1].workHead =
      some d₂'.workHead)
    (hd2 : d₂'.pos = cells[m + 1].pos ∧ d₂'.workTrack = cells[m + 1].workTrack) :
    WorkRightInv M (cells.set (m + 1) d₂') c workSym wAct (m + 1) false seenWork none := by
  obtain ⟨j₁, neg₁, r₁, hpos, hseen, hnot, hyes⟩ := hinv
  have hpos_j1 := getElem_set_fin_field_eq CellData.pos hm1 hd2.1 j₁
  have heqPass : decide (j₁.val < m + 1) = decide (j₁.val ≤ m) := by simp
  refine ⟨⟨j₁.val, by simp⟩, neg₁, r₁, hpos, by simpa [heqPass] using hseen, ?_, ?_⟩
  · intro hnot'
    obtain ⟨hcarry, htracks, hcells⟩ := hnot (heqPass ▸ hnot')
    rw [hcarry, depositWorkHead] at hdep
    simp only [Option.some.injEq] at hdep
    exact ⟨rfl, workTracks_set_unchanged hm1 hd2.2 htracks, hcells.set_unchanged hm1 hdep.symm⟩
  · intro hyes'
    obtain ⟨hwsEq, htracks, hmatch⟩ := hyes (heqPass ▸ hyes')
    refine ⟨hwsEq, workTracks_set_unchanged hm1 hd2.2 htracks, ?_⟩
    rw [hpos_j1]
    split at hmatch
    · rename_i tr loc' heqS
      rw [heqS]
      obtain ⟨hcarry, hcells⟩ := hmatch
      rw [hcarry, depositWorkHead] at hdep
      simp only [Option.some.injEq] at hdep
      exact ⟨rfl, hcells.set_unchanged hm1 hdep.symm⟩
    · rename_i tr neg' heqS
      rw [heqS]
      simp only [Bool.false_eq_true, false_and, ↓reduceIte]
      by_cases hmj : m = j₁.val
      · simp only [hmj, and_self, ↓reduceIte] at hmatch
        obtain ⟨hcarry, hcells⟩ := hmatch
        have hnone : cells[m + 1].workHead = none := hcells ⟨m + 1, hm1⟩
        rw [hcarry] at hdep
        simp only [depositWorkHead, hnone, Option.some.injEq] at hdep
        exact ⟨trivial, by rw [List.length_set]; omega,
          hcells.set_some hm1 (by rw [List.length_set]; omega) (by omega) hdep.symm⟩
      · simp only [hmj, and_false, ↓reduceIte] at hmatch
        obtain ⟨hcarry, hj2, hcells⟩ := hmatch
        rw [hcarry, depositWorkHead] at hdep
        simp only [Option.some.injEq] at hdep
        exact ⟨trivial, by simpa using hj2, hcells.set_unchanged hm1 hdep.symm⟩
    · exact False.elim hmatch

private theorem inLeftInv_local {M : LinearBoundedAutomaton T} {w : List T}
    {cells : List (CellData M)} {c' : Cfg 1 M.Symbol M.State (M.framedInput w)}
    {m : ℕ} (hm : m < cells.length) {d' : CellData M}
    (hinv : InLeftInv M cells c' m false false)
    (hd' : d'.pos = cells[m].pos ∧
      (d'.inHead, (scanLeftLocal M cells[m]).2.1) =
        match cells[m].inHead with | some .leavingLeft => (none, true) | other => (other, false)) :
    InLeftInv M (cells.set m d') c' m true (scanLeftLocal M cells[m]).2.1 := by
  obtain ⟨j₀, loc₀, hval, hpos, hcase⟩ := hinv
  have hpos_j0 := getElem_set_fin_field_eq CellData.pos hm hd'.1 j₀
  refine ⟨⟨j₀.val, by simp⟩, loc₀, hpos_j0.symm ▸ hval, hpos, ?_⟩
  rcases hcase with ⟨-, hcells⟩ | ⟨rfl, hj1, ⟨habs, -⟩ | ⟨hle, -, hcells⟩⟩
  · left
    have hcur : cells[m].inHead ≠ some .leavingLeft := by
      have h1 := hcells ⟨m, hm⟩
      simp only [Fin.getElem_fin] at h1
      rw [h1]
      split_ifs with heq
      · intro h
        injection h with hloc
        subst hloc
        cases hval
      · simp
    have hres : d'.inHead = cells[m].inHead ∧ (scanLeftLocal M cells[m]).2.1 = false := by
      cases h : cells[m].inHead with
      | none => simpa [h] using hd'.2
      | some l =>
        cases l with
        | leavingLeft => exact absurd h hcur
        | leftBlank | leftEnd | onCell | rightEnd | rightBlank => simpa [h] using hd'.2
    exact ⟨hres.2, hcells.set_unchanged hm hres.1⟩
  · cases habs
  · right
    refine ⟨rfl, by dsimp only; rwa [List.length_set], ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at hle
    by_cases hmeq : m = j₀.val + 1
    · left
      have hres : d'.inHead = none ∧ (scanLeftLocal M cells[m]).2.1 = true := by
        simpa [hcells.get_eq hm hmeq.symm] using hd'.2
      exact ⟨rfl, hmeq, hres.2, hcells.set_clear hm hmeq.symm hres.1⟩
    · right
      have hres : d'.inHead = none ∧ (scanLeftLocal M cells[m]).2.1 = false := by
        simpa [hcells.get_ne hm (Ne.symm hmeq)] using hd'.2
      exact ⟨by simp; omega, hres.2,
        hcells.set_unchanged hm (hres.1.trans (hcells.get_ne hm (Ne.symm hmeq)).symm)⟩

private theorem inLeftInv_move {M : LinearBoundedAutomaton T} {w : List T}
    {cells : List (CellData M)} {c' : Cfg 1 M.Symbol M.State (M.framedInput w)}
    {m : ℕ} (hm0 : 0 < m) (hm : m < cells.length) {carryIn : Bool} {d₁' : CellData M}
    (hinv : InLeftInv M cells c' m true carryIn)
    (hdep : (if carryIn then
        match cells[m - 1].inHead with | none => some (some .onCell) | some _ => none
      else some cells[m - 1].inHead) = some d₁'.inHead)
    (hd1 : d₁'.pos = cells[m - 1].pos) :
    InLeftInv M (cells.set (m - 1) d₁') c' (m - 1) false false := by
  obtain ⟨j₀, loc₀, hval, hpos, hcase⟩ := hinv
  have hm1 : m - 1 < cells.length := by omega
  have hpos_j0 := getElem_set_fin_field_eq CellData.pos hm1 hd1 j₀
  refine ⟨⟨j₀.val, by simp⟩, loc₀, hpos_j0.symm ▸ hval, hpos, ?_⟩
  rcases hcase with ⟨hcarry, hcells⟩ | ⟨rfl, hj1, ⟨-, hmeq, hcarry, hcells⟩ | ⟨hlt, hcarry, hcells⟩⟩
  · left
    rw [hcarry] at hdep
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdep
    exact ⟨rfl, hcells.set_unchanged hm1 hdep.symm⟩
  · left
    have hnone : cells[m - 1].inHead = none := hcells ⟨m - 1, hm1⟩
    rw [hcarry, hnone] at hdep
    simp only [↓reduceIte, Option.some.injEq] at hdep
    exact ⟨rfl, hcells.set_some hm1 (by simp) (by omega) hdep.symm⟩
  · right
    rw [hcarry] at hdep
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdep
    simp only [↓reduceIte] at hlt
    exact ⟨rfl, by dsimp only; rwa [List.length_set],
      Or.inr ⟨by simp; omega, rfl, hcells.set_unchanged hm1 hdep.symm⟩⟩

private theorem workLeftInv_local {M : LinearBoundedAutomaton T} {w : List T}
    {cells : List (CellData M)} {c' : Cfg 1 M.Symbol M.State (M.framedInput w)}
    {m : ℕ} (hm : m < cells.length) {d' : CellData M}
    (hinv : WorkLeftInv M cells c' m false none)
    (hd' : d'.workTrack = cells[m].workTrack ∧
      (d'.workHead, (scanLeftLocal M cells[m]).2.2) =
        match cells[m].workHead with
        | some (.leavingLeft neg) => (none, some neg)
        | other => (other, none)) :
    WorkLeftInv M (cells.set m d') c' m true (scanLeftLocal M cells[m]).2.2 := by
  obtain ⟨htracks, j₁, neg₁, r₁, hpos, hcase⟩ := hinv
  refine ⟨workTracks_set_unchanged hm hd'.1 htracks,
    ⟨j₁.val, by simp⟩, neg₁, r₁, hpos, ?_⟩
  rcases hcase with ⟨-, hcells⟩ | ⟨hr1, hj1, ⟨habs, -⟩ | ⟨hle, -, hcells⟩⟩
  · left
    have hcur : ∀ neg, cells[m].workHead ≠ some (.leavingLeft neg) := fun neg => by
      have h1 := hcells ⟨m, hm⟩
      simp only [Fin.getElem_fin] at h1
      rw [h1]
      split_ifs <;> simp
    have hres : d'.workHead = cells[m].workHead ∧ (scanLeftLocal M cells[m]).2.2 = none := by
      cases h : cells[m].workHead with
      | none => simpa [h] using hd'.2
      | some l =>
        cases l with
        | atSlot _ _ => simpa [h] using hd'.2
        | leavingLeft neg => exact absurd h (hcur neg)
    exact ⟨hres.2, hcells.set_unchanged hm hres.1⟩
  · cases habs
  · right
    refine ⟨hr1, by dsimp only; rwa [List.length_set], ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at hle
    by_cases hmeq : m = j₁.val + 1
    · left
      have hres : d'.workHead = none ∧ (scanLeftLocal M cells[m]).2.2 = some neg₁ := by
        simpa [hcells.get_eq hm hmeq.symm] using hd'.2
      exact ⟨rfl, hmeq, hres.2, hcells.set_clear hm hmeq.symm hres.1⟩
    · right
      have hres : d'.workHead = none ∧ (scanLeftLocal M cells[m]).2.2 = none := by
        simpa [hcells.get_ne hm (Ne.symm hmeq)] using hd'.2
      exact ⟨by simp; omega, hres.2,
        hcells.set_unchanged hm (hres.1.trans (hcells.get_ne hm (Ne.symm hmeq)).symm)⟩

private theorem workLeftInv_move {M : LinearBoundedAutomaton T} {w : List T}
    {cells : List (CellData M)} {c' : Cfg 1 M.Symbol M.State (M.framedInput w)}
    {m : ℕ} (hm0 : 0 < m) (hm : m < cells.length) {carryWork : Option Bool} {d₁' : CellData M}
    (hinv : WorkLeftInv M cells c' m true carryWork)
    (hdep : depositWorkHead M carryWork ⟨blockSize M - 1, by unfold blockSize; omega⟩
      cells[m - 1].workHead = some d₁'.workHead)
    (hd1 : d₁'.workTrack = cells[m - 1].workTrack) :
    WorkLeftInv M (cells.set (m - 1) d₁') c' (m - 1) false none := by
  obtain ⟨htracks, j₁, neg₁, r₁, hpos, hcase⟩ := hinv
  have hm1 : m - 1 < cells.length := by omega
  refine ⟨workTracks_set_unchanged hm1 hd1 htracks,
    ⟨j₁.val, by simp⟩, neg₁, r₁, hpos, ?_⟩
  rcases hcase with
        ⟨hcarry, hcells⟩ | ⟨hr1, hj1, ⟨-, hmeq, hcarry, hcells⟩ | ⟨hlt, hcarry, hcells⟩⟩
  · left
    rw [hcarry, depositWorkHead] at hdep
    simp only [Option.some.injEq] at hdep
    exact ⟨rfl, hcells.set_unchanged hm1 hdep.symm⟩
  · left
    have hnone : cells[m - 1].workHead = none := hcells ⟨m - 1, hm1⟩
    rw [hcarry] at hdep
    simp only [depositWorkHead, hnone, Option.some.injEq] at hdep
    have hrEq : r₁ = ⟨blockSize M - 1, by unfold blockSize; omega⟩ := Fin.ext hr1
    exact ⟨rfl, hcells.set_some hm1 (by simp) (by omega) (hrEq ▸ hdep.symm)⟩
  · right
    rw [hcarry, depositWorkHead] at hdep
    simp only [Option.some.injEq] at hdep
    simp only [↓reduceIte] at hlt
    exact ⟨hr1, by dsimp only; rwa [List.length_set],
      Or.inr ⟨by simp; omega, rfl, hcells.set_unchanged hm1 hdep.symm⟩⟩

/-! ### Initial cells and soundness (`lbaGrammar M` language ⊆ `M.language`) -/

private def initCells (M : LinearBoundedAutomaton T) (w : List T) : List (CellData M) :=
  w.zipIdx.map fun ⟨a, i⟩ =>
    let pos : CellPos :=
      if i = 0 then (if w.length = 1 then .both else .left)
      else if i + 1 = w.length then .right else .mid
    if i = 0 then initCell M a pos else blankCell M a pos

private theorem tapeRep_initCells (M : LinearBoundedAutomaton T) {w : List T} (hw : 1 ≤ w.length) :
    TapeRep M (initCells M w) (M.ntm.initCfg (M.framedInput w)) := by
  have hlen : (initCells M w).length = w.length := by simp [initCells]
  refine ⟨?_, by omega, ?_, ?_, ?_, ?_⟩
  · apply List.ext_getElem (by simp [initCells])
    intro i hi1 hi2
    simp only [List.getElem_map, initCells, List.getElem_zipIdx, Nat.zero_add]
    split_ifs <;> rfl
  · intro i hi
    simp only [initCells, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    by_cases h0 : i = 0
    · by_cases h1 : w.length = 1
      · simp [initCell, CellPos.isLeft, CellPos.isRight, h0, h1]
      · simp [initCell, CellPos.isLeft, CellPos.isRight, h0, h1, show 1 ≠ w.length by omega]
    · by_cases h2 : i + 1 = w.length
      · simp [blankCell, CellPos.isLeft, CellPos.isRight, h0, h2]
      · simp [blankCell, CellPos.isLeft, CellPos.isRight, h0, h2]
  · intro j hj neg r
    simp only [initCells, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    split_ifs <;> rfl
  · refine ⟨⟨0, by omega⟩, .leftEnd, ?_, ?_, fun j => ?_⟩
    · simp only [Fin.getElem_fin]
      simp only [initCells, List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
        ↓reduceIte, inHeadValidPos, initCell]
      split_ifs <;> rfl
    · simp only [inHeadToPos, MultiTapeNTM.initCfg, Cfg.init, Fin.val_one']
      exact (Nat.mod_eq_of_lt (by rw [M.length_framedInput]; omega)).symm
    · conv_lhs =>
        rw [Fin.getElem_fin]
        simp only [initCells, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
      by_cases hj0 : j.val = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
        simp [hj, initCell]
      · have hj : j ≠ ⟨0, by omega⟩ := fun h => hj0 (congrArg Fin.val h)
        simp [hj0, hj, blankCell]
  · refine ⟨⟨0, by omega⟩, false, ⟨0, blockSize_pos M⟩,
      by simp [slotToInt, MultiTapeNTM.initCfg, Cfg.init], fun j => ?_⟩
    conv_lhs =>
      rw [Fin.getElem_fin]
      simp only [initCells, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    by_cases hj0 : j.val = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
      simp [hj, initCell]
    · have hj : j ≠ ⟨0, by omega⟩ := fun h => hj0 (congrArg Fin.val h)
      simp [hj0, hj, blankCell]

private theorem cellsWithToken_no_start_gen {M : LinearBoundedAutomaton T}
    (cells : List (CellData M)) (idx : ℕ) (tok : Token M) :
    Symbol.nonterminal LbaNT.start ∉ cellsWithToken cells idx tok ∧
    Symbol.nonterminal LbaNT.gen ∉ cellsWithToken cells idx tok := by
  simp [cellsWithToken]

private theorem turnLeft_inLeftInv {M : LinearBoundedAutomaton T} {w : List T}
    {cells : List (CellData M)} {c : Cfg 1 M.Symbol M.State (M.framedInput w)}
    {inSym : Option M.Symbol} {act : Action 1 M.Symbol M.State}
    (hrep : cells.map CellData.orig = w ∧ 1 ≤ cells.length ∧ PosValid cells)
    (hinR : InRightInv M cells c inSym act.inputTape (cells.length - 1) true true false) :
    inSym = c.inputSymbol ∧
    InLeftInv M cells (act.apply c) (cells.length - 1) false false := by
  obtain ⟨j₀, loc₀, hval, hpos, -, -, hyes⟩ := hinR
  have hle : j₀.val ≤ cells.length - 1 := by omega
  obtain ⟨hinEq, hmatch⟩ := hyes (by simp [hle])
  refine ⟨hinEq, ?_⟩
  have hstepCases := moveInputPos_of_stepInHead hrep.1 hrep.2.2 hval hpos act.inputTape
  split at hmatch
  · rename_i loc' heqS
    rw [heqS] at hstepCases
    cases loc' with
    | leavingLeft =>
      obtain ⟨hjPos, hmv'⟩ := hstepCases
      refine ⟨⟨j₀.val - 1, by omega⟩, .onCell, trivial, by simpa [Action.apply] using hmv',
        Or.inr ⟨rfl, by dsimp only; omega, Or.inr ⟨by simp; omega, rfl, fun j => ?_⟩⟩⟩
      have hEq : (⟨(⟨j₀.val - 1, by omega⟩ : Fin cells.length).val + 1, by dsimp only; omega⟩ :
          Fin cells.length) = j₀ := Fin.ext (by dsimp only; omega)
      rw [hEq]; exact hmatch.2 j
    | leftBlank | leftEnd | onCell | rightEnd | rightBlank =>
      obtain ⟨hval', hmv'⟩ := hstepCases
      exact ⟨j₀, _, hval', by simpa [Action.apply] using hmv', Or.inl ⟨rfl, hmatch.2⟩⟩
  · rename_i heqS
    rw [heqS] at hstepCases
    obtain ⟨hj1, hmv'⟩ := hstepCases
    have hne : cells.length - 1 ≠ j₀.val := by omega
    simp only [hne, and_false, ↓reduceIte] at hmatch
    obtain ⟨-, hj1', hcells⟩ := hmatch
    exact ⟨⟨j₀.val + 1, hj1⟩, .onCell, trivial, by simpa [Action.apply] using hmv',
      Or.inl ⟨rfl, hcells⟩⟩
  · exact False.elim hmatch

private theorem turnLeft_workLeftInv {M : LinearBoundedAutomaton T} {w : List T}
    {cells : List (CellData M)} {c : Cfg 1 M.Symbol M.State (M.framedInput w)}
    {workSym : Option M.Symbol} {act : Action 1 M.Symbol M.State}
    (hrep : 1 ≤ cells.length ∧ PosValid cells)
    (hworkR : WorkRightInv M cells c workSym (act.workTapes 0) (cells.length - 1) true true none) :
    workSym = c.workTapeSymbols 0 ∧
    WorkLeftInv M cells (act.apply c) (cells.length - 1) false none := by
  obtain ⟨j₁, neg₁, r₁, hpos, -, -, hyes⟩ := hworkR
  have hle : j₁.val ≤ cells.length - 1 := by omega
  obtain ⟨hwsEq, htracks, hmatch⟩ := hyes (by simp [hle])
  refine ⟨hwsEq, fun j hj neg r => by
    cases hw1 : (act.workTapes 0).1 <;> simpa [Action.apply, hw1] using htracks j hj neg r, ?_⟩
  have hstepCases := workHead_of_stepWorkHead hrep.2 (j₁ := j₁) (neg₁ := neg₁) (r₁ := r₁)
    (fun _ _ => rfl) hpos (act.workTapes 0)
  split at hmatch
  · rename_i tr loc' heqS
    rw [heqS] at hstepCases
    cases loc' with
    | atSlot neg' r' =>
      exact ⟨j₁, neg', r', by simpa [Action.apply] using hstepCases.1, Or.inl ⟨rfl, hmatch.2⟩⟩
    | leavingLeft neg' =>
      obtain ⟨hjPos, hmv', -⟩ := hstepCases
      refine ⟨⟨j₁.val - 1, by omega⟩, neg', ⟨blockSize M - 1, by unfold blockSize; omega⟩,
        by simpa [Action.apply] using hmv',
        Or.inr ⟨rfl, by dsimp only; omega, Or.inr ⟨by simp; omega, rfl, fun j => ?_⟩⟩⟩
      have hEq : (⟨(⟨j₁.val - 1, by omega⟩ : Fin cells.length).val + 1, by dsimp only; omega⟩ :
          Fin cells.length) = j₁ := Fin.ext (by dsimp only; omega)
      rw [hEq]; exact hmatch.2 j
  · rename_i tr neg' heqS
    rw [heqS] at hstepCases
    by_cases hmeq : cells.length - 1 = j₁.val
    · simp only [hmeq, and_self, ↓reduceIte] at hmatch
      cases hmatch.1
    · simp only [hmeq, and_false, ↓reduceIte] at hmatch
      obtain ⟨-, hj2, hcells⟩ := hmatch
      exact ⟨⟨j₁.val + 1, hj2⟩, neg', ⟨0, blockSize_pos M⟩,
        by simpa [Action.apply] using hstepCases.1, Or.inl ⟨rfl, hcells⟩⟩
  · exact False.elim hmatch

private theorem lbaRule_token_contradiction {M : LinearBoundedAutomaton T}
    {cells : List (CellData M)} {m : ℕ} {tok : Token M}
    {p s : List (Symbol T (LbaNT T M))} {d : Domino (Symbol T (LbaNT T M))}
    (hd : LbaRule M d) (heq : cellsWithToken cells m tok = p ++ d.top ++ s)
    (hno : ∀ d₀, .nonterminal (.cell (some tok) d₀) ∉ d.top) : False := by
  have hmem : ∀ x ∈ d.top, x ∈ cellsWithToken cells m tok := fun x hx => by
    rw [heq]
    exact List.mem_append_left _ (List.mem_append_right _ hx)
  have htok : ∀ {t : Token M} {d₀ : CellData M},
      Symbol.nonterminal (LbaNT.cell (some t) d₀) ∈ d.top → False := fun {t d₀} hx => by
    have h := hmem _ hx
    simp only [cellsWithToken, List.mem_map] at h
    obtain ⟨⟨_, i⟩, -, hi⟩ := h
    split_ifs at hi with hEq
    · injection hi with hi
      injection hi with ht hd0
      injection ht with ht
      exact hno d₀ (ht ▸ hx)
    · cases hi
  cases hd with
  | eps _ | genSingle _ | genRight _ =>
    exact (cellsWithToken_no_start_gen cells m tok).1 (hmem _ List.mem_cons_self)
  | genMid _ | genLeft _ =>
    exact (cellsWithToken_no_start_gen cells m tok).2 (hmem _ List.mem_cons_self)
  | leftMove _ _ _ _ _ _ _ _ _ =>
    exact htok (List.mem_cons_of_mem _ List.mem_cons_self)
  | startStep _ _ _ _ _ _ _ _ | rightLocal _ _ _ _ _ _ _ _ _ _ _ _ _
  | rightMove _ _ _ _ _ _ _ _ _ _ _ _ _ | turnLeft _ _ _ _ _ _
  | leftLocal _ _ _ _ _ _ _ | finishContinue _ _ _ _ | finishAccept _ _
  | cleanupStep _ _ _ | cleanupEnd _ _ =>
    exact htok List.mem_cons_self

private theorem cellsWithToken_initCells_cons_append {M : LinearBoundedAutomaton T}
    (a : T) (mid : List T) (b : T) :
    cellsWithToken (initCells M (a :: (mid ++ [b]))) 0 (.idle M.ntm.q₀ .empty) =
      .nonterminal (.cell (some (.idle M.ntm.q₀ .empty)) (initCell M a .left)) ::
        (mid.map (fun c => .nonterminal (.cell none (blankCell M c .mid))) ++
          [.nonterminal (.cell none (blankCell M b .right))]) := by
  apply List.ext_getElem
  · simp [initCells, cellsWithToken]
  · intro i hi1 _
    simp only [initCells, cellsWithToken, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    cases i with
    | zero => simp [List.length_cons, List.length_append]
    | succ i' =>
      by_cases hlast : i' = mid.length
      · subst hlast
        rw [List.getElem_cons_succ, List.getElem_append_right (by simp)]
        simp [List.getElem_cons_succ, List.getElem_append_right]
      · have hi' : i' < mid.length := by
          simp [cellsWithToken, initCells] at hi1
          omega
        rw [List.getElem_cons_succ, List.getElem_append_left hi']
        simp [List.getElem_cons_succ, List.getElem_append_left, hi', hlast]

private theorem lbaInv_step_start {M : LinearBoundedAutomaton T}
    {p s : List (Symbol T (LbaNT T M))} {d : Domino (Symbol T (LbaNT T M))}
    (hd : LbaRule M d) (heq : [.nonterminal .start] = p ++ d.top ++ s) :
    LbaInv M (p ++ d.bottom ++ s) := by
  have hps : d.top = [.nonterminal .start] → p = [] ∧ s = [] := fun htop => by
    have hlen := congrArg List.length heq
    simp only [htop, List.length_append, List.length_singleton] at hlen
    exact ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
  cases hd with
  | eps hacc =>
    obtain ⟨rfl, rfl⟩ := hps rfl
    exact .eps hacc
  | genSingle a =>
    obtain ⟨rfl, rfl⟩ := hps rfl
    have heq' : [.nonterminal (.cell (some (.idle M.ntm.q₀ .empty)) (initCell M a .both))] =
        cellsWithToken (initCells M [a]) 0 (.idle M.ntm.q₀ (outSummaryOf M [])) := by
      simp [initCells, cellsWithToken, outSummaryOf_nil]
    simpa [heq'] using LbaInv.idle [a] (initCells M [a]) ⟨RelSeries.singleton _ _, rfl⟩
      M.ntm.q₀ rfl (tapeRep_initCells M (by simp))
  | genRight b =>
    obtain ⟨rfl, rfl⟩ := hps rfl
    exact .gen [] b
  | genMid _ | genLeft _ =>
    have h1 : (Symbol.nonterminal LbaNT.gen : Symbol T (LbaNT T M)) ∈
        ([Symbol.nonterminal LbaNT.start] : List (Symbol T (LbaNT T M))) := by
      rw [heq]
      simp
    simp at h1
  | _ =>
    have h1 : ∃ (t : Option (Token M)) (d0 : CellData M),
        (Symbol.nonterminal (LbaNT.cell t d0) : Symbol T (LbaNT T M)) ∈
          ([Symbol.nonterminal LbaNT.start] : List (Symbol T (LbaNT T M))) := by
      rw [heq]
      exact ⟨_, _, List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)⟩
    simp at h1

private theorem lbaInv_step_gen {M : LinearBoundedAutomaton T} {mid : List T} {b : T}
    {p s : List (Symbol T (LbaNT T M))} {d : Domino (Symbol T (LbaNT T M))}
    (hd : LbaRule M d)
    (heq : .nonterminal .gen ::
        (mid.map (fun c => .nonterminal (.cell none (blankCell M c .mid))) ++
          [.nonterminal (.cell none (blankCell M b .right))]) = p ++ d.top ++ s) :
    LbaInv M (p ++ d.bottom ++ s) := by
  let tail : List (Symbol T (LbaNT T M)) :=
    mid.map (fun c => .nonterminal (.cell none (blankCell M c .mid))) ++
      [.nonterminal (.cell none (blankCell M b .right))]
  have hgenOnly : p ++ [.nonterminal .gen] ++ s = .nonterminal .gen :: tail →
      p = [] ∧ s = tail := by
    intro h
    cases p with
    | nil => simpa using h
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at h
      have hmem : (Symbol.nonterminal LbaNT.gen : Symbol T (LbaNT T M)) ∈ tail := by
        rw [← h.2]
        simp
      simp [tail] at hmem
  have hbad : (Symbol.nonterminal LbaNT.gen : Symbol T (LbaNT T M)) ∉ d.top → False := by
    have hmem : ∀ x ∈ d.top, x ∈ Symbol.nonterminal LbaNT.gen :: tail := fun x hx => by
      rw [heq]
      exact List.mem_append_left _ (List.mem_append_right _ hx)
    intro hno
    cases hd with
    | genMid _ | genLeft _ => exact hno List.mem_cons_self
    | eps _ | genSingle _ | genRight _ =>
      have := hmem _ List.mem_cons_self
      simp [tail] at this
    | leftMove _ _ _ _ _ _ _ _ _ =>
      have := hmem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp [tail] at this
    | _ =>
      have := hmem _ List.mem_cons_self
      simp [tail] at this
  cases hd with
  | genMid a =>
    obtain ⟨rfl, rfl⟩ := hgenOnly heq.symm
    exact .gen (a :: mid) b
  | genLeft a =>
    obtain ⟨rfl, rfl⟩ := hgenOnly heq.symm
    set w := a :: (mid ++ [b])
    have heq' := (cellsWithToken_initCells_cons_append (M := M) a mid b).symm
    simpa [tail, outSummaryOf_nil, heq'] using
      LbaInv.idle w (initCells M w) ⟨RelSeries.singleton _ _, rfl⟩ M.ntm.q₀ rfl
        (tapeRep_initCells M (by simp [w]))
  | _ => exact False.elim (hbad (by simp))

private theorem lbaInv_step_idle {M : LinearBoundedAutomaton T} {w : List T}
    {cells : List (CellData M)} {path : M.ntm.ComputationPath (M.framedInput w)} {q : M.State}
    (hq : path.last.state = some q) (hrep : TapeRep M cells path.last)
    {p s : List (Symbol T (LbaNT T M))} {d : Domino (Symbol T (LbaNT T M))}
    (hd : LbaRule M d)
    (heq : cellsWithToken cells 0 (.idle q (outSummaryOf M path.last.output)) = p ++ d.top ++ s) :
    LbaInv M (p ++ d.bottom ++ s) := by
  have hbad := lbaRule_token_contradiction hd heq
  cases hd with
  | startStep q' out' inSym workSym act d0 htr hL =>
    obtain ⟨-, htok, hd0, hrep_eq⟩ := cellsWithToken_match_one hrep.nonempty heq
    injection htok with hq' hout'
    subst hq' hout' hd0
    have h0 : 0 < cells.length := hrep.nonempty
    rw [hrep_eq (.scanRightStep inSym workSym act (outSummaryOf M path.last.output) false false)
      cells[0], List.set_getElem_self h0]
    obtain ⟨j₀, loc₀, hval₀, hpos₀, hcells₀⟩ := hrep.inHead
    obtain ⟨j₁, neg₁, r₁, hpos₁, hcells₁⟩ := hrep.workHead
    exact .scanRight w cells path q' inSym workSym act 0 hrep.nonempty false false false false none
      hq htr hrep.orig hrep.nonempty hrep.posValid (fun _ => ⟨rfl, rfl⟩)
      ⟨j₀, loc₀, hval₀, hpos₀, by simp, fun _ => ⟨rfl, hcells₀⟩, fun h => by simp at h⟩
      ⟨j₁, neg₁, r₁, hpos₁, by simp, fun _ => ⟨rfl, hrep.workCells, hcells₁⟩, fun h => by simp at h⟩
  | _ => exact False.elim (hbad (by simp))

private theorem lbaInv_step_scanRight {M : LinearBoundedAutomaton T} {w : List T}
    {cells : List (CellData M)} {path : M.ntm.ComputationPath (M.framedInput w)} {q : M.State}
    {inSym workSym : Option M.Symbol} {act : Action 1 M.Symbol M.State}
    {m : ℕ} (hm : m < cells.length) {isMove seenIn seenWork carryIn : Bool}
    {carryWork : Option Bool}
    (hq : path.last.state = some q) (htr : M.ntm.Tr q inSym (fun _ => workSym) act)
    (horig : cells.map CellData.orig = w) (hne : 1 ≤ cells.length) (hpv : PosValid cells)
    (hcarry0 : isMove = false → carryIn = false ∧ carryWork = none)
    (hinR : InRightInv M cells path.last inSym act.inputTape m isMove seenIn carryIn)
    (hworkR : WorkRightInv M cells path.last workSym (act.workTapes 0) m isMove seenWork carryWork)
    {p s : List (Symbol T (LbaNT T M))} {d : Domino (Symbol T (LbaNT T M))}
    (hd : LbaRule M d)
    (heq : cellsWithToken cells m (if isMove then
        .scanRightMove inSym workSym act (outSummaryOf M path.last.output) seenIn seenWork
          carryIn carryWork
      else .scanRightStep inSym workSym act (outSummaryOf M path.last.output) seenIn seenWork) =
      p ++ d.top ++ s) :
    LbaInv M (p ++ d.bottom ++ s) := by
  cases isMove
  · simp only [Bool.false_eq_true, ↓reduceIte] at heq
    have hbad := lbaRule_token_contradiction hd heq
    cases hd with
    | rightLocal inSym' workSym' act' out' seenIn' seenWork' d0 d' seenIn2 seenWork2 carryIn2
        carryWork2 hupd =>
      obtain ⟨rfl, rfl⟩ := hcarry0 rfl
      obtain ⟨-, htok, hd0, hrep_eq⟩ := cellsWithToken_match_one hm heq
      injection htok with h1 h2 h3 h4 h5 h6
      subst h1 h2 h3 h4 h5 h6 hd0
      unfold scanRightLocal at hupd
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at hupd
      obtain ⟨⟨inHead', si', ci'⟩, hstepIn, ⟨tr', wh', sw', cw'⟩, hstepWork, hdEq,
        rfl, rfl, rfl, rfl⟩ := hupd
      have hinR' := inRightInv_local (d' := d') hm ⟨horig, hpv⟩ hinR hstepIn
        ⟨by rw [← hdEq], by rw [← hdEq], by rw [← hdEq]⟩
      have hworkR' := workRightInv_local (d' := d') hm hworkR hstepWork
        ⟨by rw [← hdEq], by rw [← hdEq], by rw [← hdEq]⟩
      rw [hrep_eq _ d']
      exact .scanRight w (cells.set m d') path q inSym' workSym' act' m
        (by rw [List.length_set]; exact hm) true si' sw' ci' cw' hq htr
        ((map_orig_set_same hm (by rw [← hdEq])).trans horig) (by rw [List.length_set]; exact hne)
        (posValid_set_same_pos hpv hm (by rw [← hdEq])) (fun h => Bool.noConfusion h) hinR' hworkR'
    | _ => exact False.elim (hbad (by simp))
  · simp only [↓reduceIte] at heq
    have hbad := lbaRule_token_contradiction hd heq
    cases hd with
    | rightMove inSym' workSym' act' out' seenIn' seenWork' carryIn' carryWork' d₁ d₂ d₂'
        hR hdep =>
      obtain ⟨-, hm1, htok, hd1, hd2, hrep_eq⟩ := cellsWithToken_match_right hm heq
      injection htok with h1 h2 h3 h4 h5 h6 h7 h8
      subst h1 h2 h3 h4 h5 h6 h7 h8 hd1 hd2
      obtain ⟨inH', wh', hdepIn, hdepWork, hd2Eq⟩ := depositRight_eq_some.mp hdep
      have hinR' := inRightInv_move (d₂' := d₂') hm1 hinR (by rw [← hd2Eq]; exact hdepIn)
        ⟨by rw [← hd2Eq], by rw [← hd2Eq]⟩
      have hworkR' := workRightInv_move (d₂' := d₂') hm1 hworkR (by rw [← hd2Eq]; exact hdepWork)
        ⟨by rw [← hd2Eq], by rw [← hd2Eq]⟩
      rw [hrep_eq _ d₂']
      exact .scanRight w (cells.set (m + 1) d₂') path q inSym' workSym' act' (m + 1)
        (by rw [List.length_set]; exact hm1) false seenIn' seenWork' false none hq htr
        ((map_orig_set_same hm1 (by rw [← hd2Eq])).trans horig) (by rw [List.length_set]; exact hne)
        (posValid_set_same_pos hpv hm1 (by rw [← hd2Eq])) (fun _ => ⟨rfl, rfl⟩) hinR' hworkR'
    | turnLeft inSym' workSym' act' out' d0 hR =>
      obtain ⟨-, htok, hd0, hrep_eq⟩ := cellsWithToken_match_one hm heq
      injection htok with h1 h2 h3 h4 h5 h6 h7 h8
      subst h1 h2 h3 h4 h5 h6 h7 h8 hd0
      have hmEnd : m = cells.length - 1 := by
        have := (hpv m hm).2
        rw [hR] at this
        have := of_decide_eq_true this.symm
        omega
      subst hmEnd
      obtain ⟨hinEq, hinL'⟩ := turnLeft_inLeftInv ⟨horig, hne, hpv⟩ hinR
      obtain ⟨hwsEq, hworkL'⟩ := turnLeft_workLeftInv ⟨hne, hpv⟩ hworkR
      have hstepM : M.ntm.Step path.last (act'.apply path.last) := by
        simp only [MultiTapeNTM.Step, hq]
        refine ⟨act', ?_, rfl⟩
        rw [hinEq] at htr
        have hfun : (fun _ : Fin 1 => workSym') = path.last.workTapeSymbols := by
          funext i
          fin_cases i
          exact hwsEq
        rwa [hfun] at htr
      let path' : M.ntm.ComputationPath (M.framedInput w) :=
        ⟨path.toRunPath.snoc _ hstepM, by simpa using path.head_eq⟩
      have hlast : path'.last = act'.apply path.last :=
        RelSeries.last_snoc path.toRunPath _ hstepM
      have houtEq : outAppend M (outSummaryOf M path.last.output) act'.output =
          outSummaryOf M path'.last.output := by
        rw [hlast, Action.apply_output, outSummaryOf_append]
      rw [hrep_eq _ cells[cells.length - 1], List.set_getElem_self hm, houtEq]
      have hstEq : act'.state = path'.last.state := by
        rw [hlast]
        rfl
      rw [hstEq]
      exact .scanLeft w cells path' (cells.length - 1) hm false false none horig hne hpv
        (fun _ => ⟨rfl, rfl⟩) (hlast.symm ▸ hinL') (hlast.symm ▸ hworkL')
    | _ => exact False.elim (hbad (by simp))

private theorem lbaInv_step_scanLeft {M : LinearBoundedAutomaton T} {w : List T}
    {cells : List (CellData M)} {path : M.ntm.ComputationPath (M.framedInput w)}
    {m : ℕ} (hm : m < cells.length) {isMove carryIn : Bool} {carryWork : Option Bool}
    (horig : cells.map CellData.orig = w) (hne : 1 ≤ cells.length) (hpv : PosValid cells)
    (hcarry0 : isMove = false → carryIn = false ∧ carryWork = none)
    (hinL : InLeftInv M cells path.last m isMove carryIn)
    (hworkL : WorkLeftInv M cells path.last m isMove carryWork)
    {p s : List (Symbol T (LbaNT T M))} {d : Domino (Symbol T (LbaNT T M))}
    (hd : LbaRule M d)
    (heq : cellsWithToken cells m (if isMove then
        .scanLeftMove path.last.state (outSummaryOf M path.last.output) carryIn carryWork
      else .scanLeftStep path.last.state (outSummaryOf M path.last.output)) = p ++ d.top ++ s) :
    LbaInv M (p ++ d.bottom ++ s) := by
  cases isMove
  · simp only [Bool.false_eq_true, ↓reduceIte] at heq
    have hbad := lbaRule_token_contradiction hd heq
    cases hd with
    | leftLocal q' out' d0 d' ci' cw' hupd =>
      obtain ⟨rfl, rfl⟩ := hcarry0 rfl
      obtain ⟨-, htok, hd0, hrep_eq⟩ := cellsWithToken_match_one hm heq
      injection htok with h1 h2
      subst h1 h2 hd0
      have hci : ci' = (scanLeftLocal M cells[m]).2.1 := by rw [hupd]
      have hcw : cw' = (scanLeftLocal M cells[m]).2.2 := by rw [hupd]
      have hd'Eq : d' = (scanLeftLocal M cells[m]).1 := by rw [hupd]
      have hd'Pos : d'.pos = cells[m].pos := by
        rw [hd'Eq]
        rfl
      have hd'Orig : d'.orig = cells[m].orig := by
        rw [hd'Eq]
        rfl
      have hd'Track : d'.workTrack = cells[m].workTrack := by
        rw [hd'Eq]
        rfl
      have hinL' := inLeftInv_local (d' := d') hm hinL ⟨hd'Pos, by
        rw [hd'Eq]
        unfold scanLeftLocal
        cases cells[m].inHead <;> simp⟩
      have hworkL' := workLeftInv_local (d' := d') hm hworkL ⟨hd'Track, by
        rw [hd'Eq]
        unfold scanLeftLocal
        cases cells[m].workHead <;> simp⟩
      rw [hrep_eq _ d', hci, hcw]
      exact .scanLeft w (cells.set m d') path m (List.length_set.symm ▸ hm) true
        (scanLeftLocal M cells[m]).2.1 (scanLeftLocal M cells[m]).2.2
        ((map_orig_set_same hm hd'Orig).trans horig)
        (List.length_set.symm ▸ hne)
        (posValid_set_same_pos hpv hm hd'Pos) (fun h => Bool.noConfusion h)
        hinL' hworkL'
    | _ => exact False.elim (hbad (by simp))
  · simp only [↓reduceIte] at heq
    have hbad := lbaRule_token_contradiction hd heq
    cases hd with
    | leftMove q' out' ci' cw' d₁ d₁' d₂ hL hdep =>
      obtain ⟨-, hm0, htok, hd1, hd2, hrep_eq⟩ := cellsWithToken_match_left hm heq
      injection htok with h1 h2 h3 h4
      subst h1 h2 h3 h4 hd1 hd2
      obtain ⟨inH', wh', hdepIn, hdepWork, hd1Eq⟩ := depositLeft_eq_some.mp hdep
      have hinL' := inLeftInv_move (d₁' := d₁') hm0 hm hinL
        (by
          rw [← hd1Eq]
          exact hdepIn)
        (by rw [← hd1Eq])
      have hworkL' := workLeftInv_move (d₁' := d₁') hm0 hm hworkL
        (by
          rw [← hd1Eq]
          exact hdepWork)
        (by rw [← hd1Eq])
      have hm1Len : m - 1 < (cells.set (m - 1) d₁').length := by
        rw [List.length_set]
        omega
      rw [hrep_eq _ d₁']
      exact .scanLeft w (cells.set (m - 1) d₁') path (m - 1) hm1Len
        false false none ((map_orig_set_same (by omega) (by rw [← hd1Eq])).trans horig)
        (List.length_set.symm ▸ hne)
        (posValid_set_same_pos hpv (by omega) (by rw [← hd1Eq])) (fun _ => ⟨rfl, rfl⟩)
        hinL' hworkL'
    | finishContinue q' out' d0 hL =>
      obtain ⟨-, htok, hd0, hrep_eq⟩ := cellsWithToken_match_one hm heq
      injection htok with h1 h2 h3 h4
      subst h2 h3 h4 hd0
      have hm0 : m = 0 := of_decide_eq_true ((hpv m hm).1.symm.trans hL)
      subst hm0
      rw [hrep_eq _ cells[0], List.set_getElem_self hm]
      obtain ⟨j₀, loc₀, hval₀, hpos₀, hcase₀⟩ := hinL
      have hinH : UniqueAt CellData.inHead cells j₀ loc₀ := by
        rcases hcase₀ with ⟨-, h⟩ | ⟨-, _, ⟨-, h0, -⟩ | ⟨h0, -⟩⟩
        · exact h
        · omega
        · simp at h0
      obtain ⟨htracks, j₁, neg₁, r₁, hpos₁, hcase₁⟩ := hworkL
      have hworkH : UniqueAt CellData.workHead cells j₁ (.atSlot neg₁ r₁) := by
        rcases hcase₁ with ⟨-, h⟩ | ⟨-, _, ⟨-, h0, -⟩ | ⟨h0, -⟩⟩
        · exact h
        · omega
        · simp at h0
      exact .idle w cells path q' h1.symm
        ⟨horig, hne, hpv, htracks, ⟨j₀, loc₀, hval₀, hpos₀, hinH⟩, ⟨j₁, neg₁, r₁, hpos₁, hworkH⟩⟩
    | finishAccept d0 hL =>
      obtain ⟨-, htok, hd0, hrep_eq⟩ := cellsWithToken_match_one hm heq
      injection htok with h1 h2 h3 h4
      subst h3 h4 hd0
      have hm0 : m = 0 := of_decide_eq_true ((hpv m hm).1.symm.trans hL)
      subst hm0
      have haccW : M.Accepts w := ⟨path, h1.symm, (outSummaryOf_eq_accept_iff M _).mp h2.symm⟩
      rw [hrep_eq _ cells[0], List.set_getElem_self hm]
      simpa [hm] using LbaInv.cleanup w cells 0 haccW horig hne hpv (Nat.zero_le _)
    | _ => exact False.elim (hbad (by simp))

private theorem lbaInv_step_cleanup {M : LinearBoundedAutomaton T} {w : List T}
    {cells : List (CellData M)} {m : ℕ}
    (hacc : M.Accepts w) (horig : cells.map CellData.orig = w)
    (hne : 1 ≤ cells.length) (hpv : PosValid cells) (_hmle : m ≤ cells.length)
    {p s : List (Symbol T (LbaNT T M))} {d : Domino (Symbol T (LbaNT T M))}
    (hd : LbaRule M d)
    (heq : (w.take m).map Symbol.terminal ++
        (if m < cells.length then cellsWithToken (cells.drop m) 0 .cleanup else []) =
      p ++ d.top ++ s) :
    LbaInv M (p ++ d.bottom ++ s) := by
  by_cases hmlt : m < cells.length
  · simp only [hmlt, ↓reduceIte] at heq
    have hwLen : w.length = cells.length := by rw [← horig, List.length_map]
    have htopNT : ∃ n, d.top[0]'(by cases hd <;> simp) = Symbol.nonterminal n := by
      cases hd <;> exact ⟨_, rfl⟩
    have hpGe : m ≤ p.length := by
      by_contra hlt
      have hpLt : p.length < m := by omega
      have htopPos : 0 < d.top.length := by cases hd <;> simp
      have hg := congrArg (·[p.length]?) heq
      rw [List.getElem?_append_left (by simp [hwLen]; omega),
        List.getElem?_append_left (by simp; omega), List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_map, List.getElem?_take_of_lt hpLt,
        List.getElem?_eq_getElem (l := w) (by omega),
        List.getElem?_eq_getElem (l := d.top) htopPos] at hg
      obtain ⟨n, hn⟩ := htopNT
      rw [hn] at hg
      simp at hg
    have hmLen : ((w.take m).map (Symbol.terminal (N := LbaNT T M))).length = m := by
      simp [hwLen, Nat.min_eq_left (Nat.le_of_lt hmlt)]
    have hpSplit : p = (w.take m).map Symbol.terminal ++ p.drop m := by
      have h1 := congrArg (List.take m) heq
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length hpGe] at h1
      rw [h1, List.take_append_drop]
    have hrest : cellsWithToken (cells.drop m) 0 .cleanup = p.drop m ++ d.top ++ s := by
      have h1 := congrArg (List.drop m) heq
      rw [List.drop_append, hmLen, Nat.sub_self, List.drop_zero,
        List.drop_eq_nil_of_le (by omega), List.nil_append,
        List.drop_append_of_le_length (by simp; omega), List.drop_append_of_le_length hpGe] at h1
      exact h1
    have hdropPos : 0 < (cells.drop m).length := by
      simp only [List.length_drop]
      omega
    have hresAppend : p ++ d.bottom ++ s =
        (w.take m).map Symbol.terminal ++ (p.drop m ++ d.bottom ++ s) := by
      conv_lhs => rw [hpSplit]
      simp [List.append_assoc]
    have hwm : w[m]'(by omega) = cells[m].orig := by
      have h := congrArg (·[m]?) horig
      rw [List.getElem?_map, List.getElem?_eq_getElem hmlt,
        List.getElem?_eq_getElem (by omega)] at h
      simpa using h.symm
    have hbad := lbaRule_token_contradiction hd hrest
    cases hd with
    | cleanupStep d₁ d₂ hR =>
      obtain ⟨hpDrop0, h1lt, -, hd1, hd2, -⟩ := cellsWithToken_match_right hdropPos hrest
      have hpDropNil : p.drop m = [] := List.length_eq_zero_iff.mp hpDrop0
      have hm1 : m + 1 < cells.length := by
        simp only [List.length_drop] at h1lt
        omega
      have hd1Eq : d₁ = cells[m] := by simpa [List.getElem_drop] using hd1
      have hd2Eq : d₂ = cells[m + 1] := by simpa [List.getElem_drop] using hd2
      have hsplit := cellsWithToken_drop_zero cells hmlt .cleanup
      rw [List.drop_eq_getElem_cons hm1] at hsplit
      simp only [cellSyms, List.map_cons, hpDropNil, List.nil_append,
        List.cons_append] at hsplit hrest
      rw [hsplit] at hrest
      have hsEq : s = cellSyms (cells.drop (m + 2)) := by
        injection hrest with _ htail
        injection htail with _ hs
        exact hs.symm
      rw [hresAppend, hpDropNil, List.nil_append]
      have hgoal : (w.take m).map Symbol.terminal ++
            ([.terminal d₁.orig, .nonterminal (.cell (some .cleanup) d₂)] ++ s) =
          (w.take (m + 1)).map Symbol.terminal ++
            cellsWithToken (cells.drop (m + 1)) 0 .cleanup := by
        rw [cellsWithToken_drop_zero cells hm1 .cleanup, hsEq, hd1Eq, hd2Eq, ← hwm,
          List.take_add_one, List.getElem?_eq_getElem (show m < w.length by omega)]
        simp only [Option.toList_some, List.map_append, List.map_singleton, List.append_assoc,
          List.cons_append, List.nil_append]
      have hnext := LbaInv.cleanup w cells (m + 1) hacc horig hne hpv (by omega)
      simp only [hm1, ↓reduceIte] at hnext
      exact hgoal ▸ hnext
    | cleanupEnd d0 hR =>
      obtain ⟨hpDrop0, -, hd0, -⟩ := cellsWithToken_match_one hdropPos hrest
      have hpDropNil : p.drop m = [] := List.length_eq_zero_iff.mp hpDrop0
      have hd0Eq : d0 = cells[m] := by simpa [List.getElem_drop] using hd0
      have hmEnd : m + 1 = cells.length := by
        have := (hpv m hmlt).2
        rw [← hd0Eq, hR] at this
        exact of_decide_eq_true this.symm
      have hsNil : s = [] := by
        have := congrArg List.length hrest
        simp only [hpDropNil, length_cellsWithToken, List.length_append, List.length_nil,
          List.length_singleton, List.length_drop, zero_add] at this
        exact List.length_eq_zero_iff.mp (by omega)
      rw [hresAppend, hpDropNil, hsNil, List.nil_append, List.append_nil]
      have hgoal : (w.take m).map (Symbol.terminal (N := LbaNT T M)) ++ [.terminal d0.orig] =
          (w.take (m + 1)).map Symbol.terminal := by
        rw [hd0Eq, ← hwm, List.take_add_one, List.getElem?_eq_getElem (show m < w.length by omega)]
        simp only [Option.toList_some, List.map_append, List.map_singleton]
      have hnotlt : ¬ m + 1 < cells.length := by omega
      have hnext := LbaInv.cleanup w cells (m + 1) hacc horig hne hpv (by omega)
      simp only [hnotlt, ↓reduceIte, List.append_nil] at hnext
      exact hgoal ▸ hnext
    | _ => exact False.elim (hbad (by simp))
  · simp only [hmlt, ↓reduceIte, List.append_nil] at heq
    exact absurd ⟨p, d, s, mem_lbaGrammar_rules.mpr hd, heq, rfl⟩
      ((lbaGrammar M).not_produces_map_terminal (w.take m) _)

private theorem lbaInv_step {M : LinearBoundedAutomaton T} {u v : List (Symbol T (LbaNT T M))}
    (hinv : LbaInv M u) (hstep : (lbaGrammar M).Produces u v) : LbaInv M v := by
  obtain ⟨p, d, s, hd, heq, rfl⟩ := hstep
  rw [mem_lbaGrammar_rules] at hd
  cases hinv with
  | start => exact lbaInv_step_start hd heq
  | eps _ =>
    exact absurd ⟨p, d, s, mem_lbaGrammar_rules.mpr hd, heq, rfl⟩
      ((lbaGrammar M).not_produces_nil _)
  | gen _ _ => exact lbaInv_step_gen hd heq
  | idle _ _ _ _ hq hrep => exact lbaInv_step_idle hq hrep hd heq
  | scanRight _ _ _ _ _ _ _ _ hm _ _ _ _ _ hq htr horig hne hpv hcarry0 hinR hworkR =>
    exact lbaInv_step_scanRight hm hq htr horig hne hpv hcarry0 hinR hworkR hd heq
  | scanLeft _ _ _ _ hm _ _ _ horig hne hpv hcarry0 hinL hworkL =>
    exact lbaInv_step_scanLeft hm horig hne hpv hcarry0 hinL hworkL hd heq
  | cleanup _ _ _ hacc horig hne hpv hmle =>
    exact lbaInv_step_cleanup hacc horig hne hpv hmle hd heq

private theorem lbaGrammar_sound (M : LinearBoundedAutomaton T) {w : List T}
    (hw : w ∈ (lbaGrammar M).language) : M.Accepts w := by
  have hinvAll : ∀ u, (lbaGrammar M).Derives [.nonterminal .start] u → LbaInv M u := by
    intro u hu
    induction hu with
    | refl => exact .start
    | tail _ hstep ih => exact lbaInv_step ih hstep
  have hinv : LbaInv M (w.map Symbol.terminal) := hinvAll _ hw
  have hnotNT : ∀ n : LbaNT T M, Symbol.nonterminal n ∉ w.map Symbol.terminal := fun n h => by
    obtain ⟨_, -, h⟩ := List.mem_map.mp h
    cases h
  have hcells_not_term : ∀ (cs : List (CellData M)) (idx : ℕ) (tok : Token M),
      0 < cs.length → cellsWithToken cs idx tok ≠ w.map Symbol.terminal := fun cs idx tok h0 h => by
    have hmem : (cellsWithToken cs idx tok)[0]'(by rw [length_cellsWithToken]; exact h0) ∈
        w.map Symbol.terminal := by
      rw [← h]
      exact List.getElem_mem _
    rw [getElem_cellsWithToken cs idx tok h0] at hmem
    exact hnotNT _ hmem
  generalize hu : w.map Symbol.terminal = u at hinv
  cases hinv with
  | start => exact absurd (hu ▸ List.mem_cons_self) (hnotNT .start)
  | eps hacc => exact (List.map_eq_nil_iff.mp hu) ▸ hacc
  | gen _ _ => exact absurd (hu ▸ List.mem_cons_self) (hnotNT .gen)
  | idle _ cells _ _ _ hrep =>
    exact False.elim (hcells_not_term cells _ _ hrep.nonempty hu.symm)
  | scanRight _ cells _ _ _ _ _ _ hm _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact False.elim (hcells_not_term cells _ _ (by omega) hu.symm)
  | scanLeft _ cells _ _ hm _ _ _ _ _ _ _ _ _ =>
    exact False.elim (hcells_not_term cells _ _ (by omega) hu.symm)
  | cleanup w' cells m hacc horig _ _ hmle =>
    by_cases hmlt : m < cells.length
    · simp only [hmlt, ↓reduceIte] at hu
      have h0 : 0 < (cells.drop m).length := by
        simp only [List.length_drop]
        omega
      have hmem :
          (cellsWithToken (cells.drop m) 0 .cleanup)[0]'(by rw [length_cellsWithToken]; exact h0) ∈
          w.map Symbol.terminal := by
        rw [hu]
        exact List.mem_append_right _ (List.getElem_mem _)
      rw [getElem_cellsWithToken (cells.drop m) 0 .cleanup h0] at hmem
      exact absurd hmem (hnotNT _)
    · simp only [hmlt, ↓reduceIte, List.append_nil] at hu
      have hmeq : m = cells.length := by omega
      have hwLen : w'.length = cells.length := by rw [← horig, List.length_map]
      rw [hmeq, ← hwLen, List.take_length] at hu
      have hwEq : w = w' :=
        List.map_injective_iff.mpr (fun _ _ h => by cases h; rfl) hu
      exact hwEq ▸ hacc

/-! ### Completeness: every accepting computation of `M` is derived by `lbaGrammar M` -/

private theorem derives_initCells (M : LinearBoundedAutomaton T) {w : List T} (hw : 1 ≤ w.length) :
    (lbaGrammar M).Derives [.nonterminal .start]
      (cellsWithToken (initCells M w) 0 (.idle M.ntm.q₀ .empty)) := by
  cases w with
  | nil => simp at hw
  | cons a rest =>
    cases rest with
    | nil =>
      refine ReflTransGen.single ⟨[], _, [], mem_lbaGrammar_rules.mpr (.genSingle a), rfl, ?_⟩
      simp [initCells, cellsWithToken]
    | cons b bs =>
      obtain ⟨mid, last, hsplit⟩ : ∃ mid last, b :: bs = mid ++ [last] :=
        ⟨(b :: bs).dropLast, (b :: bs).getLast (List.cons_ne_nil _ _),
          (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm⟩
      rw [hsplit]
      have hStart : (lbaGrammar M).Produces [.nonterminal .start]
          [.nonterminal .gen, .nonterminal (.cell none (blankCell M last .right))] :=
        ⟨[], _, [], mem_lbaGrammar_rules.mpr (.genRight last), rfl, rfl⟩
      have hMidLoop : ∀ ms : List T,
          (lbaGrammar M).Derives
            [.nonterminal .gen, .nonterminal (.cell none (blankCell M last .right))]
            (.nonterminal .gen ::
              (ms.map (fun c => .nonterminal (.cell none (blankCell M c .mid))) ++
                [.nonterminal (.cell none (blankCell M last .right))])) := by
        intro ms
        induction ms with
        | nil => exact ReflTransGen.refl
        | cons c ms ih =>
          exact ih.tail ⟨[], _,
            ms.map (fun d => .nonterminal (.cell none (blankCell M d .mid))) ++
              [.nonterminal (.cell none (blankCell M last .right))],
            mem_lbaGrammar_rules.mpr (.genMid c), rfl, rfl⟩
      have hFinish : (lbaGrammar M).Produces
          (.nonterminal .gen ::
            (mid.map (fun c => .nonterminal (.cell none (blankCell M c .mid))) ++
              [.nonterminal (.cell none (blankCell M last .right))]))
          (cellsWithToken (initCells M (a :: (mid ++ [last]))) 0 (.idle M.ntm.q₀ .empty)) :=
        ⟨[], _, mid.map (fun c => .nonterminal (.cell none (blankCell M c .mid))) ++
            [.nonterminal (.cell none (blankCell M last .right))],
          mem_lbaGrammar_rules.mpr (.genLeft a), rfl,
          cellsWithToken_initCells_cons_append a mid last⟩
      exact (ReflTransGen.head hStart (hMidLoop mid)).tail hFinish

private theorem scanRightLocal_exists {M : LinearBoundedAutomaton T} {w : List T}
    {cells : List (CellData M)} {c : Cfg 1 M.Symbol M.State (M.framedInput w)}
    {act : Action 1 M.Symbol M.State} {m : ℕ} (hm : m < cells.length)
    {seenIn seenWork : Bool} (horig : cells.map CellData.orig = w) (hpv : PosValid cells)
    (hin : InRightInv M cells c c.inputSymbol act.inputTape m false seenIn false)
    (hwork : WorkRightInv M cells c (c.workTapeSymbols 0) (act.workTapes 0) m false seenWork none) :
    ∃ (d' : CellData M) (si' sw' ci' : Bool) (cw' : Option Bool),
      scanRightLocal M c.inputSymbol (c.workTapeSymbols 0) act seenIn seenWork cells[m] =
        some (d', si', sw', ci', cw') ∧
      d'.orig = cells[m].orig ∧ d'.pos = cells[m].pos ∧
      InRightInv M (cells.set m d') c c.inputSymbol act.inputTape m true si' ci' ∧
      WorkRightInv M (cells.set m d') c (c.workTapeSymbols 0) (act.workTapes 0) m true sw' cw' := by
  have hInSome : ∃ res, stepInHead M cells[m].orig cells[m].pos c.inputSymbol act.inputTape
      seenIn cells[m].inHead = some res := by
    obtain ⟨j₀, loc₀, hval₀, hpos₀, hseen₀, hnot₀, -⟩ := hin
    by_cases hlt : j₀.val < m
    · exact ⟨(cells[m].inHead, true, false),
        by simp [stepInHead, show seenIn = true by simpa [hlt] using hseen₀]⟩
    · obtain ⟨-, hcells₀⟩ := hnot₀ (by simp [hlt])
      have hse : seenIn = false := by simpa [hlt] using hseen₀
      by_cases heq : j₀.val = m
      · have hmv := moveInputPos_of_stepInHead horig hpv hval₀ hpos₀ act.inputTape
        have horigEq : cells[j₀].orig = cells[m].orig := by simp only [Fin.getElem_fin, heq]
        have hposEq : cells[j₀].pos = cells[m].pos := by simp only [Fin.getElem_fin, heq]
        cases hs : stepInHead M cells[j₀].orig cells[j₀].pos c.inputSymbol act.inputTape
            false (some loc₀) with
        | none =>
          rw [hs] at hmv
          exact False.elim hmv
        | some res =>
          refine ⟨res, ?_⟩
          rw [hse, hcells₀.get_eq hm heq, ← horigEq, ← hposEq]
          exact hs
      · exact ⟨(none, false, false), by simp [stepInHead, hse, hcells₀.get_ne hm heq]⟩
  have hWorkSome : ∃ res, stepWorkHead M cells[m].pos (c.workTapeSymbols 0) (act.workTapes 0)
      seenWork cells[m].workTrack cells[m].workHead = some res := by
    obtain ⟨j₁, neg₁, r₁, hpos₁, hseen₁, hnot₁, -⟩ := hwork
    by_cases hlt : j₁.val < m
    · exact ⟨(cells[m].workTrack, cells[m].workHead, true, none),
        by simp [stepWorkHead, show seenWork = true by simpa [hlt] using hseen₁]⟩
    · obtain ⟨-, htracks₁, hcells₁⟩ := hnot₁ (by simp [hlt])
      have hse : seenWork = false := by simpa [hlt] using hseen₁
      by_cases heq : j₁.val = m
      · have hwh := workHead_of_stepWorkHead hpv (j₁ := j₁) (neg₁ := neg₁) (r₁ := r₁)
          (track := cells[m].workTrack) (fun b s => by rw [heq]; exact htracks₁ m hm b s)
          hpos₁ (act.workTapes 0)
        have hposEq : cells[j₁].pos = cells[m].pos := by simp only [Fin.getElem_fin, heq]
        cases hs : stepWorkHead M cells[j₁].pos (c.workTapeSymbols 0) (act.workTapes 0)
            false cells[m].workTrack (some (.atSlot neg₁ r₁)) with
        | none =>
          rw [hs] at hwh
          exact False.elim hwh
        | some res =>
          refine ⟨res, ?_⟩
          rw [hse, hcells₁.get_eq hm heq, ← hposEq]
          exact hs
      · exact ⟨(cells[m].workTrack, none, false, none),
          by simp [stepWorkHead, hse, hcells₁.get_ne hm heq]⟩
  obtain ⟨⟨inH', si', ci'⟩, hInEq⟩ := hInSome
  obtain ⟨⟨tr', wh', sw', cw'⟩, hWorkEq⟩ := hWorkSome
  let d' : CellData M := { cells[m] with inHead := inH', workTrack := tr', workHead := wh' }
  exact ⟨d', si', sw', ci', cw', by simp [scanRightLocal, hInEq, hWorkEq, d'], rfl, rfl,
    inRightInv_local hm ⟨horig, hpv⟩ hin hInEq ⟨rfl, rfl, rfl⟩,
    workRightInv_local hm hwork hWorkEq ⟨rfl, rfl, rfl⟩⟩

private theorem depositRight_exists {M : LinearBoundedAutomaton T} {w : List T}
    {cells : List (CellData M)} {c : Cfg 1 M.Symbol M.State (M.framedInput w)}
    {act : Action 1 M.Symbol M.State} {m : ℕ} (hm1 : m + 1 < cells.length)
    {si sw ci : Bool} {cw : Option Bool}
    (hin : InRightInv M cells c c.inputSymbol act.inputTape m true si ci)
    (hwork : WorkRightInv M cells c (c.workTapeSymbols 0) (act.workTapes 0) m true sw cw) :
    ∃ d₂' : CellData M,
      depositRight M ci cw cells[m + 1] = some d₂' ∧
      d₂'.orig = cells[m + 1].orig ∧ d₂'.pos = cells[m + 1].pos ∧
      InRightInv M (cells.set (m + 1) d₂') c c.inputSymbol act.inputTape (m + 1) false si false ∧
      WorkRightInv M (cells.set (m + 1) d₂') c (c.workTapeSymbols 0) (act.workTapes 0)
        (m + 1) false sw none := by
  have hDepIn : ∃ inH', (if ci then
      match cells[m + 1].inHead with | none => some (some .onCell) | some _ => none
    else some cells[m + 1].inHead) = some inH' := by
    cases hci : ci
    · exact ⟨_, rfl⟩
    · obtain ⟨j₀, _, _, _, _, hnot₀, hyes₀⟩ := hin
      by_cases hle : j₀.val ≤ m
      · obtain ⟨-, hmatch⟩ := hyes₀ (by simp [hle])
        split at hmatch
        · rw [hci] at hmatch
          cases hmatch.1
        · split_ifs at hmatch with hmj
          · have hnone : cells[m + 1].inHead = none := hmatch.2 ⟨m + 1, hm1⟩
            exact ⟨some .onCell, by simp [hnone]⟩
          · rw [hci] at hmatch
            cases hmatch.1
        · exact False.elim hmatch
      · obtain ⟨h0, -⟩ := hnot₀ (by simp [hle])
        rw [hci] at h0
        cases h0
  have hDepWork : ∃ wh',
      depositWorkHead M cw ⟨0, blockSize_pos M⟩ cells[m + 1].workHead = some wh' := by
    cases hcw : cw with
    | none => exact ⟨_, rfl⟩
    | some neg =>
      obtain ⟨j₁, _, _, _, _, hnot₁, hyes₁⟩ := hwork
      by_cases hle : j₁.val ≤ m
      · obtain ⟨-, -, hmatch⟩ := hyes₁ (by simp [hle])
        split at hmatch
        · rw [hcw] at hmatch
          cases hmatch.1
        · split_ifs at hmatch with hmj
          · have hnone : cells[m + 1].workHead = none := hmatch.2 ⟨m + 1, hm1⟩
            exact ⟨some (.atSlot neg ⟨0, blockSize_pos M⟩), by simp [depositWorkHead, hnone]⟩
          · rw [hcw] at hmatch
            cases hmatch.1
        · exact False.elim hmatch
      · obtain ⟨h0, -⟩ := hnot₁ (by simp [hle])
        rw [hcw] at h0
        cases h0
  obtain ⟨inH', hDepInEq⟩ := hDepIn
  obtain ⟨wh', hDepWorkEq⟩ := hDepWork
  let d₂' : CellData M := { cells[m + 1] with inHead := inH', workHead := wh' }
  exact ⟨d₂', depositRight_eq_some.mpr ⟨inH', wh', hDepInEq, hDepWorkEq, rfl⟩, rfl, rfl,
    inRightInv_move (d₂' := d₂') hm1 hin hDepInEq ⟨rfl, rfl⟩,
    workRightInv_move (d₂' := d₂') hm1 hwork hDepWorkEq ⟨rfl, rfl⟩⟩

private theorem derives_rightSweep {M : LinearBoundedAutomaton T} {w : List T}
    {cells : List (CellData M)} {c : Cfg 1 M.Symbol M.State (M.framedInput w)}
    {act : Action 1 M.Symbol M.State} (hrep : TapeRep M cells c) :
    ∀ m : ℕ, (hm : m < cells.length) →
      ∃ (cellsR : List (CellData M)) (si sw ci : Bool) (cw : Option Bool),
        cellsR.length = cells.length ∧ cellsR.map CellData.orig = w ∧ PosValid cellsR ∧
        InRightInv M cellsR c c.inputSymbol act.inputTape m true si ci ∧
        WorkRightInv M cellsR c (c.workTapeSymbols 0) (act.workTapes 0) m true sw cw ∧
        (lbaGrammar M).Derives
          (cellsWithToken cells 0
            (.scanRightStep c.inputSymbol (c.workTapeSymbols 0) act
              (outSummaryOf M c.output) false false))
          (cellsWithToken cellsR m
            (.scanRightMove c.inputSymbol (c.workTapeSymbols 0) act
              (outSummaryOf M c.output) si sw ci cw)) := by
  intro m
  induction m with
  | zero =>
    intro h0
    obtain ⟨j₀, loc₀, hval₀, hpos₀, hcells₀⟩ := hrep.inHead
    obtain ⟨j₁, neg₁, r₁, hpos₁, hcells₁⟩ := hrep.workHead
    have hin0 : InRightInv M cells c c.inputSymbol act.inputTape 0 false false false :=
      ⟨j₀, loc₀, hval₀, hpos₀, by simp, fun _ => ⟨rfl, hcells₀⟩, fun h => by simp at h⟩
    have hwork0 :
        WorkRightInv M cells c (c.workTapeSymbols 0) (act.workTapes 0) 0 false false none :=
      ⟨j₁, neg₁, r₁, hpos₁, by simp, fun _ => ⟨rfl, hrep.workCells, hcells₁⟩, fun h => by simp at h⟩
    obtain ⟨d', si', sw', ci', cw', hupd, horig', hpos', hin', hwork'⟩ :=
      scanRightLocal_exists h0 hrep.orig hrep.posValid hin0 hwork0
    obtain ⟨p, s, h1, h2⟩ := cellsWithToken_set_same cells h0
      (.scanRightStep c.inputSymbol (c.workTapeSymbols 0) act (outSummaryOf M c.output) false false)
      (.scanRightMove c.inputSymbol (c.workTapeSymbols 0) act (outSummaryOf M c.output)
        si' sw' ci' cw') d'
    exact ⟨cells.set 0 d', si', sw', ci', cw', List.length_set,
      (map_orig_set_same h0 horig').trans hrep.orig, posValid_set_same_pos hrep.posValid h0 hpos',
      hin', hwork', ReflTransGen.single ⟨p, _, s, mem_lbaGrammar_rules.mpr
        (.rightLocal c.inputSymbol (c.workTapeSymbols 0) act (outSummaryOf M c.output)
          false false cells[0] d' si' sw' ci' cw' hupd), h1, h2⟩⟩
  | succ m ih =>
    intro hm1
    obtain ⟨cellsR, si, sw, ci, cw, hlenR, horigR, hpvR, hinR, hworkR, hderR⟩ := ih (by omega)
    have hm1' : m + 1 < cellsR.length := by omega
    obtain ⟨d₂', hDep, horig2, hpos2, hinM, hworkM⟩ := depositRight_exists hm1' hinR hworkR
    have hNotR : cellsR[m].pos.isRight = false := by
      rw [(hpvR m (by omega)).2]
      simp only [decide_eq_false_iff_not]
      omega
    obtain ⟨pM, sM, hM1, hM2⟩ := cellsWithToken_set_right cellsR hm1'
      (.scanRightMove c.inputSymbol (c.workTapeSymbols 0) act (outSummaryOf M c.output) si sw ci cw)
      (.scanRightStep c.inputSymbol (c.workTapeSymbols 0) act (outSummaryOf M c.output) si sw) d₂'
    have hStepMove : (lbaGrammar M).Produces
        (cellsWithToken cellsR m
          (.scanRightMove c.inputSymbol (c.workTapeSymbols 0) act (outSummaryOf M c.output)
            si sw ci cw))
        (cellsWithToken (cellsR.set (m + 1) d₂') (m + 1)
          (.scanRightStep c.inputSymbol (c.workTapeSymbols 0) act (outSummaryOf M c.output)
            si sw)) :=
      ⟨pM, _, sM, mem_lbaGrammar_rules.mpr
        (.rightMove c.inputSymbol (c.workTapeSymbols 0) act (outSummaryOf M c.output)
          si sw ci cw cellsR[m] cellsR[m + 1] d₂' hNotR hDep), hM1, hM2⟩
    have horigM := (map_orig_set_same hm1' horig2).trans horigR
    have hpvM := posValid_set_same_pos hpvR hm1' hpos2
    obtain ⟨d', si', sw', ci', cw', hupd, horig', hpos', hin', hwork'⟩ :=
      scanRightLocal_exists (by rw [List.length_set]; exact hm1') horigM hpvM hinM hworkM
    obtain ⟨pL, sL, hL1, hL2⟩ := cellsWithToken_set_same (cellsR.set (m + 1) d₂')
      (by rw [List.length_set]; exact hm1')
      (.scanRightStep c.inputSymbol (c.workTapeSymbols 0) act (outSummaryOf M c.output) si sw)
      (.scanRightMove c.inputSymbol (c.workTapeSymbols 0) act (outSummaryOf M c.output)
        si' sw' ci' cw') d'
    have hStepLoc : (lbaGrammar M).Produces
        (cellsWithToken (cellsR.set (m + 1) d₂') (m + 1)
          (.scanRightStep c.inputSymbol (c.workTapeSymbols 0) act (outSummaryOf M c.output) si sw))
        (cellsWithToken ((cellsR.set (m + 1) d₂').set (m + 1) d') (m + 1)
          (.scanRightMove c.inputSymbol (c.workTapeSymbols 0) act (outSummaryOf M c.output)
            si' sw' ci' cw')) :=
      ⟨pL, _, sL, mem_lbaGrammar_rules.mpr
        (.rightLocal c.inputSymbol (c.workTapeSymbols 0) act (outSummaryOf M c.output)
          si sw _ d' si' sw' ci' cw' hupd), hL1, hL2⟩
    exact ⟨(cellsR.set (m + 1) d₂').set (m + 1) d', si', sw', ci', cw', by simp [hlenR],
      (map_orig_set_same (by rw [List.length_set]; exact hm1') horig').trans horigM,
      posValid_set_same_pos hpvM (by rw [List.length_set]; exact hm1') hpos',
      hin', hwork', (hderR.tail hStepMove).tail hStepLoc⟩

private theorem rightSweep_end_carries {M : LinearBoundedAutomaton T} {w : List T}
    {cellsR : List (CellData M)} {c : Cfg 1 M.Symbol M.State (M.framedInput w)}
    {act : Action 1 M.Symbol M.State} {si sw ci : Bool} {cw : Option Bool}
    (horigR : cellsR.map CellData.orig = w) (hne : 1 ≤ cellsR.length) (hpvR : PosValid cellsR)
    (hinR : InRightInv M cellsR c c.inputSymbol act.inputTape (cellsR.length - 1) true si ci)
    (hworkR : WorkRightInv M cellsR c (c.workTapeSymbols 0) (act.workTapes 0)
      (cellsR.length - 1) true sw cw)
    (hbound : ((act.apply c).workTapePos 0).natAbs < blockSize M * cellsR.length) :
    si = true ∧ sw = true ∧ ci = false ∧ cw = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨j₀, -, -, -, hseen, -⟩ := hinR
    simpa [show j₀.val ≤ cellsR.length - 1 by omega] using hseen
  · obtain ⟨j₁, -, -, -, hseen, -⟩ := hworkR
    simpa [show j₁.val ≤ cellsR.length - 1 by omega] using hseen
  · obtain ⟨j₀, loc₀, hval₀, hpos₀, -, -, hyes₀⟩ := hinR
    obtain ⟨-, hmatch⟩ := hyes₀ (by simp [show j₀.val ≤ cellsR.length - 1 by omega])
    have hstep := moveInputPos_of_stepInHead horigR hpvR hval₀ hpos₀ act.inputTape
    split at hmatch
    · exact hmatch.1
    · rename_i heqS
      rw [heqS] at hstep
      have hne' : cellsR.length - 1 ≠ j₀.val := by omega
      simp only [hne', and_false, ↓reduceIte] at hmatch
      exact hmatch.1
    · exact False.elim hmatch
  · obtain ⟨j₁, neg₁, r₁, hpos₁, -, -, hyes₁⟩ := hworkR
    obtain ⟨-, -, hmatch⟩ := hyes₁ (by simp [show j₁.val ≤ cellsR.length - 1 by omega])
    have hstep := workHead_of_stepWorkHead hpvR (j₁ := j₁) (neg₁ := neg₁) (r₁ := r₁)
      (fun _ _ => rfl) hpos₁ (act.workTapes 0)
    split at hmatch
    · exact hmatch.1
    · rename_i tr neg' heqS
      rw [heqS] at hstep
      by_cases hmeq : cellsR.length - 1 = j₁.val
      · exfalso
        have hposNew : slotToInt (blockSize M) (j₁.val + 1) neg' ⟨0, blockSize_pos M⟩ =
            (act.apply c).workTapePos 0 := by
          simpa [Action.apply] using hstep.1
        have hge : blockSize M * cellsR.length ≤ ((act.apply c).workTapePos 0).natAbs := by
          rw [← hposNew, show j₁.val + 1 = cellsR.length by omega]
          cases neg' <;> simp only [slotToInt, Bool.false_eq_true, ↓reduceIte] <;>
            · rw [mul_comm]
              omega
        omega
      · simp only [hmeq, and_false, ↓reduceIte] at hmatch
        exact hmatch.1
    · exact False.elim hmatch

private theorem depositLeft_exists {M : LinearBoundedAutomaton T} {w : List T}
    {cellsL : List (CellData M)} {c' : Cfg 1 M.Symbol M.State (M.framedInput w)}
    {m : ℕ} (hm0 : 0 < m) (hmLt : m < cellsL.length) {ciL : Bool} {cwL : Option Bool}
    (hinL : InLeftInv M cellsL c' m true ciL) (hworkL : WorkLeftInv M cellsL c' m true cwL) :
    ∃ d₁' : CellData M,
      depositLeft M ciL cwL cellsL[m - 1] = some d₁' ∧
      d₁'.orig = cellsL[m - 1].orig ∧ d₁'.pos = cellsL[m - 1].pos ∧
      InLeftInv M (cellsL.set (m - 1) d₁') c' (m - 1) false false ∧
      WorkLeftInv M (cellsL.set (m - 1) d₁') c' (m - 1) false none := by
  have hDepIn : ∃ inH', (if ciL then
      match cellsL[m - 1].inHead with | none => some (some .onCell) | some _ => none
    else some cellsL[m - 1].inHead) = some inH' := by
    cases hci : ciL
    · exact ⟨_, rfl⟩
    · obtain ⟨_, _, _, _, hcase⟩ := hinL
      rcases hcase with ⟨h0, -⟩ | ⟨-, _, ⟨-, -, -, hcells⟩ | ⟨-, h0, -⟩⟩
      · rw [hci] at h0
        cases h0
      · have hnone : cellsL[m - 1].inHead = none := hcells ⟨m - 1, by omega⟩
        exact ⟨some .onCell, by simp [hnone]⟩
      · rw [hci] at h0
        cases h0
  have hDepWork : ∃ wh',
      depositWorkHead M cwL ⟨blockSize M - 1, by unfold blockSize; omega⟩ cellsL[m - 1].workHead =
        some wh' := by
    cases hcw : cwL with
    | none => exact ⟨_, rfl⟩
    | some neg =>
      obtain ⟨_, _, _, _, _, hcase⟩ := hworkL
      rcases hcase with ⟨h0, -⟩ | ⟨-, _, ⟨-, -, -, hcells⟩ | ⟨-, h0, -⟩⟩
      · rw [hcw] at h0
        cases h0
      · have hnone : cellsL[m - 1].workHead = none := hcells ⟨m - 1, by omega⟩
        exact ⟨some (.atSlot neg ⟨blockSize M - 1, by unfold blockSize; omega⟩),
          by simp [depositWorkHead, hnone]⟩
      · rw [hcw] at h0
        cases h0
  obtain ⟨inH', hDepInEq⟩ := hDepIn
  obtain ⟨wh', hDepWorkEq⟩ := hDepWork
  let d₁' : CellData M := { cellsL[m - 1] with inHead := inH', workHead := wh' }
  exact ⟨d₁', depositLeft_eq_some.mpr ⟨inH', wh', hDepInEq, hDepWorkEq, rfl⟩, rfl, rfl,
    inLeftInv_move (d₁' := d₁') hm0 hmLt hinL hDepInEq rfl,
    workLeftInv_move (d₁' := d₁') hm0 hmLt hworkL hDepWorkEq rfl⟩

private theorem derives_leftSweep {M : LinearBoundedAutomaton T} {w : List T}
    {cellsR : List (CellData M)} {c' : Cfg 1 M.Symbol M.State (M.framedInput w)}
    (horigR : cellsR.map CellData.orig = w) (hpvR : PosValid cellsR)
    (hinL0 : InLeftInv M cellsR c' (cellsR.length - 1) false false)
    (hworkL0 : WorkLeftInv M cellsR c' (cellsR.length - 1) false none) :
    ∀ k : ℕ, (hk : k < cellsR.length) →
      ∃ (cellsL : List (CellData M)) (ciL : Bool) (cwL : Option Bool),
        cellsL.length = cellsR.length ∧ cellsL.map CellData.orig = w ∧ PosValid cellsL ∧
        InLeftInv M cellsL c' (cellsR.length - 1 - k) true ciL ∧
        WorkLeftInv M cellsL c' (cellsR.length - 1 - k) true cwL ∧
        (lbaGrammar M).Derives
          (cellsWithToken cellsR (cellsR.length - 1)
            (.scanLeftStep c'.state (outSummaryOf M c'.output)))
          (cellsWithToken cellsL (cellsR.length - 1 - k)
            (.scanLeftMove c'.state (outSummaryOf M c'.output) ciL cwL)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    set idx := cellsR.length - 1
    let res := scanLeftLocal M cellsR[idx]
    obtain ⟨pL, sL, hL1, hL2⟩ := cellsWithToken_set_same cellsR (idx := idx) (by omega)
      (.scanLeftStep c'.state (outSummaryOf M c'.output))
      (.scanLeftMove c'.state (outSummaryOf M c'.output) res.2.1 res.2.2) res.1
    exact ⟨cellsR.set idx res.1, res.2.1, res.2.2, List.length_set,
      (map_orig_set_same (m := idx) (d' := res.1) (by omega) rfl).trans horigR,
      posValid_set_same_pos hpvR (m := idx) (d' := res.1) (by omega) rfl,
      inLeftInv_local (d' := res.1) (by omega) hinL0 ⟨rfl, by
        cases h : cellsR[idx].inHead <;> simp [res, scanLeftLocal, h]⟩,
      workLeftInv_local (d' := res.1) (by omega) hworkL0 ⟨rfl, by
        cases h : cellsR[idx].workHead <;> simp [res, scanLeftLocal, h]⟩,
      ReflTransGen.single ⟨pL, _, sL, mem_lbaGrammar_rules.mpr
        (.leftLocal c'.state (outSummaryOf M c'.output) cellsR[idx] res.1 res.2.1 res.2.2 rfl),
        hL1, hL2⟩⟩
  | succ k ih =>
    intro hk
    obtain ⟨cellsL, ciL, cwL, hlenL, horigL, hpvL, hinL, hworkL, hderL⟩ := ih (by omega)
    set m := cellsR.length - 1 - k
    have hm0 : 0 < m := by omega
    have hmLt : m < cellsL.length := by omega
    have hmSub : m - 1 = cellsR.length - 1 - (k + 1) := by omega
    obtain ⟨d₁', hDep, horig1, hpos1, hinM, hworkM⟩ := depositLeft_exists hm0 hmLt hinL hworkL
    have hNotL : cellsL[m].pos.isLeft = false := by
      rw [(hpvL m hmLt).1]
      simp only [decide_eq_false_iff_not]
      omega
    obtain ⟨pM, sM, hM1, hM2⟩ := cellsWithToken_set_left cellsL hm0 hmLt
      (.scanLeftMove c'.state (outSummaryOf M c'.output) ciL cwL)
      (.scanLeftStep c'.state (outSummaryOf M c'.output)) d₁'
    have hStepMove : (lbaGrammar M).Produces
        (cellsWithToken cellsL m (.scanLeftMove c'.state (outSummaryOf M c'.output) ciL cwL))
        (cellsWithToken (cellsL.set (m - 1) d₁') (m - 1)
          (.scanLeftStep c'.state (outSummaryOf M c'.output))) :=
      ⟨pM, _, sM, mem_lbaGrammar_rules.mpr
        (.leftMove c'.state (outSummaryOf M c'.output) ciL cwL cellsL[m - 1] d₁' cellsL[m]
          hNotL hDep), hM1, hM2⟩
    let cellsM := cellsL.set (m - 1) d₁'
    have hm1Lt : m - 1 < cellsM.length := by
      simp only [cellsM, List.length_set]
      omega
    have horigM := (map_orig_set_same (m := m - 1) (by omega) horig1).trans horigL
    have hpvM := posValid_set_same_pos hpvL (m := m - 1) (by omega) hpos1
    let res := scanLeftLocal M cellsM[m - 1]
    obtain ⟨pL, sL, hL1, hL2⟩ := cellsWithToken_set_same cellsM hm1Lt
      (.scanLeftStep c'.state (outSummaryOf M c'.output))
      (.scanLeftMove c'.state (outSummaryOf M c'.output) res.2.1 res.2.2) res.1
    have hStepLoc : (lbaGrammar M).Produces
        (cellsWithToken cellsM (m - 1) (.scanLeftStep c'.state (outSummaryOf M c'.output)))
        (cellsWithToken (cellsM.set (m - 1) res.1) (m - 1)
          (.scanLeftMove c'.state (outSummaryOf M c'.output) res.2.1 res.2.2)) :=
      ⟨pL, _, sL, mem_lbaGrammar_rules.mpr
        (.leftLocal c'.state (outSummaryOf M c'.output) cellsM[m - 1] res.1 res.2.1 res.2.2 rfl),
        hL1, hL2⟩
    rw [← hmSub]
    exact ⟨cellsM.set (m - 1) res.1, res.2.1, res.2.2, by simp [cellsM, hlenL],
      (map_orig_set_same (m := m - 1) (d' := res.1) hm1Lt rfl).trans horigM,
      posValid_set_same_pos hpvM (m := m - 1) (d' := res.1) hm1Lt rfl,
      inLeftInv_local (d' := res.1) hm1Lt hinM ⟨rfl, by
        cases h : cellsM[m - 1].inHead <;> simp [res, scanLeftLocal, h]⟩,
      workLeftInv_local (d' := res.1) hm1Lt hworkM ⟨rfl, by
        cases h : cellsM[m - 1].workHead <;> simp [res, scanLeftLocal, h]⟩,
      (hderL.tail hStepMove).tail hStepLoc⟩

private theorem derives_simulate_step (M : LinearBoundedAutomaton T) {w : List T}
    {cells : List (CellData M)} {c : Cfg 1 M.Symbol M.State (M.framedInput w)}
    {q : M.State} {act : Action 1 M.Symbol M.State}
    (_hq : c.state = some q)
    (htr : M.ntm.Tr q c.inputSymbol c.workTapeSymbols act)
    (hrep : TapeRep M cells c)
    (hbound : ((act.apply c).workTapePos 0).natAbs < blockSize M * cells.length) :
    ∃ cells' : List (CellData M),
      TapeRep M cells' (act.apply c) ∧
      (lbaGrammar M).Derives
        (cellsWithToken cells 0 (.idle q (outSummaryOf M c.output)))
        (cellsWithToken cells' 0
          (match act.state with
           | some q' => .idle q' (outSummaryOf M (act.apply c).output)
           | none =>
             if outSummaryOf M (act.apply c).output = .accept then .cleanup
             else .scanLeftMove none (outSummaryOf M (act.apply c).output) false none)) := by
  have h0 : 0 < cells.length := hrep.nonempty
  set out := outSummaryOf M c.output
  have htr' : M.ntm.Tr q c.inputSymbol (fun _ => c.workTapeSymbols 0) act := by
    have hfun : (fun _ : Fin 1 => c.workTapeSymbols 0) = c.workTapeSymbols := by
      funext i
      fin_cases i
      rfl
    rwa [hfun]
  have hStart : (lbaGrammar M).Produces (cellsWithToken cells 0 (.idle q out))
      (cellsWithToken cells 0
        (.scanRightStep c.inputSymbol (c.workTapeSymbols 0) act out false false)) := by
    obtain ⟨p, s, h1, h2⟩ := cellsWithToken_set_same cells h0 (.idle q out)
      (.scanRightStep c.inputSymbol (c.workTapeSymbols 0) act out false false) cells[0]
    rw [List.set_getElem_self] at h2
    exact ⟨p, _, s, mem_lbaGrammar_rules.mpr
      (.startStep q out c.inputSymbol (c.workTapeSymbols 0) act cells[0] htr'
        (by simpa using (hrep.posValid 0 h0).1)), h1, h2⟩
  obtain ⟨cellsR, si, sw, ci, cw, hlenR, horigR, hpvR, hinR, hworkR, hderR⟩ :=
    derives_rightSweep (act := act) hrep (cells.length - 1) (by omega)
  have hmEndR : cellsR.length - 1 = cells.length - 1 := by omega
  obtain ⟨rfl, rfl, rfl, rfl⟩ := rightSweep_end_carries horigR (by omega) hpvR
    (hmEndR.symm ▸ hinR) (hmEndR.symm ▸ hworkR) (hlenR.symm ▸ hbound)
  have hTurn : (lbaGrammar M).Produces
      (cellsWithToken cellsR (cells.length - 1)
        (.scanRightMove c.inputSymbol (c.workTapeSymbols 0) act out true true false none))
      (cellsWithToken cellsR (cells.length - 1)
        (.scanLeftStep act.state (outSummaryOf M (act.apply c).output))) := by
    have hIsR : (cellsR[cells.length - 1]'(by omega)).pos.isRight = true := by
      rw [(hpvR (cells.length - 1) (by omega)).2]
      simp only [decide_eq_true_eq]
      omega
    obtain ⟨pT, sT, hT1, hT2⟩ := cellsWithToken_set_same cellsR (idx := cells.length - 1) (by omega)
      (.scanRightMove c.inputSymbol (c.workTapeSymbols 0) act out true true false none)
      (.scanLeftStep act.state (outAppend M out act.output)) cellsR[cells.length - 1]
    rw [Action.apply_output, outSummaryOf_append M c.output act.output]
    rw [List.set_getElem_self] at hT2
    exact ⟨pT, _, sT, mem_lbaGrammar_rules.mpr
      (.turnLeft c.inputSymbol (c.workTapeSymbols 0) act out _ hIsR), hT1, hT2⟩
  obtain ⟨cellsL, ciL, cwL, hlenL, horigL, hpvL, hinL, hworkL, hderL⟩ :=
    derives_leftSweep horigR hpvR
      (turnLeft_inLeftInv ⟨horigR, by omega, hpvR⟩ (hmEndR.symm ▸ hinR)).2
      (turnLeft_workLeftInv ⟨by omega, hpvR⟩ (hmEndR.symm ▸ hworkR)).2
      (cellsR.length - 1) (by omega)
  rw [Nat.sub_self] at hinL hworkL hderL
  obtain ⟨j₀, loc₀, hval₀, hpos₀, hcase₀⟩ := hinL
  have hciL : ciL = false ∧ UniqueAt CellData.inHead cellsL j₀ loc₀ := by
    rcases hcase₀ with h | ⟨-, _, ⟨-, h0, -⟩ | ⟨h0, -⟩⟩
    · exact h
    · omega
    · simp at h0
  obtain ⟨htracksL, j₁, neg₁, r₁, hpos₁, hcase₁⟩ := hworkL
  have hcwL : cwL = none ∧ UniqueAt CellData.workHead cellsL j₁ (.atSlot neg₁ r₁) := by
    rcases hcase₁ with h | ⟨-, _, ⟨-, h0, -⟩ | ⟨h0, -⟩⟩
    · exact h
    · omega
    · simp at h0
  rw [hciL.1, hcwL.1] at hderL
  have hToLeftMove : (lbaGrammar M).Derives (cellsWithToken cells 0 (.idle q out))
      (cellsWithToken cellsL 0
        (.scanLeftMove act.state (outSummaryOf M (act.apply c).output) false none)) :=
    ((ReflTransGen.head hStart hderR).tail hTurn).trans (hmEndR ▸ hderL)
  have hIsL : (cellsL[0]'(by omega)).pos.isLeft = true := by
    rw [(hpvL 0 (by omega)).1]
    rfl
  refine ⟨cellsL, ⟨horigL, by omega, hpvL, htracksL, ⟨j₀, loc₀, hval₀, hpos₀, hciL.2⟩,
    ⟨j₁, neg₁, r₁, hpos₁, hcwL.2⟩⟩, ?_⟩
  cases hst : act.state with
  | some q' =>
    rw [hst] at hToLeftMove
    obtain ⟨pF, sF, hF1, hF2⟩ := cellsWithToken_set_same cellsL (idx := 0) (by omega)
      (.scanLeftMove (some q') (outSummaryOf M (act.apply c).output) false none)
      (.idle q' (outSummaryOf M (act.apply c).output)) cellsL[0]
    rw [List.set_getElem_self] at hF2
    exact hToLeftMove.tail ⟨pF, _, sF, mem_lbaGrammar_rules.mpr
      (.finishContinue q' (outSummaryOf M (act.apply c).output) cellsL[0] hIsL), hF1, hF2⟩
  | none =>
    rw [hst] at hToLeftMove
    by_cases haccOut : outSummaryOf M (act.apply c).output = .accept
    · simp only [haccOut, ↓reduceIte]
      rw [haccOut] at hToLeftMove
      obtain ⟨pF, sF, hF1, hF2⟩ := cellsWithToken_set_same cellsL (idx := 0) (by omega)
        (.scanLeftMove none .accept false none) .cleanup cellsL[0]
      rw [List.set_getElem_self] at hF2
      exact hToLeftMove.tail ⟨pF, _, sF, mem_lbaGrammar_rules.mpr (.finishAccept cellsL[0] hIsL),
        hF1, hF2⟩
    · simp only [haccOut, ↓reduceIte]
      exact hToLeftMove

private theorem derives_cleanup (M : LinearBoundedAutomaton T) {w : List T}
    {cells : List (CellData M)} (horig : cells.map CellData.orig = w)
    (hne : 1 ≤ cells.length) (hpv : PosValid cells) :
    (lbaGrammar M).Derives (cellsWithToken cells 0 .cleanup) (w.map Symbol.terminal) := by
  have hLoop : ∀ m : ℕ, m ≤ cells.length →
      (lbaGrammar M).Derives (cellsWithToken cells 0 .cleanup)
        ((w.take m).map Symbol.terminal ++
          if m < cells.length then cellsWithToken (cells.drop m) 0 .cleanup else []) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [List.take_zero, List.map_nil, List.nil_append, List.drop_zero,
        show 0 < cells.length by omega, ↓reduceIte]
      exact ReflTransGen.refl
    | succ m ih =>
      intro hm
      have hmlt : m < cells.length := by omega
      have hwLen : w.length = cells.length := by rw [← horig, List.length_map]
      have hprev := ih (by omega)
      simp only [hmlt, ↓reduceIte] at hprev
      have hwm : w[m]'(by omega) = cells[m].orig := by
        have h := congrArg (·[m]?) horig
        rw [List.getElem?_map, List.getElem?_eq_getElem hmlt,
          List.getElem?_eq_getElem (by omega)] at h
        simpa using h.symm
      by_cases hlast : m + 1 < cells.length
      · have hNotR : cells[m].pos.isRight = false := by
          rw [(hpv m hmlt).2]
          simp only [decide_eq_false_iff_not]
          omega
        have hsplit := cellsWithToken_drop_zero cells hmlt .cleanup
        rw [List.drop_eq_getElem_cons hlast] at hsplit
        simp only [cellSyms, List.map_cons] at hsplit
        have hstep : (lbaGrammar M).Produces
            ((w.take m).map Symbol.terminal ++ cellsWithToken (cells.drop m) 0 .cleanup)
            ((w.take (m + 1)).map Symbol.terminal ++
              cellsWithToken (cells.drop (m + 1)) 0 .cleanup) := by
          refine ⟨(w.take m).map Symbol.terminal, _, cellSyms (cells.drop (m + 2)),
            mem_lbaGrammar_rules.mpr (.cleanupStep cells[m] cells[m + 1] hNotR), ?_, ?_⟩
          · rw [hsplit]
            simp only [cellSyms, List.append_assoc, List.cons_append, List.nil_append]
          rw [cellsWithToken_drop_zero cells hlast .cleanup, List.take_add_one,
            List.getElem?_eq_getElem (show m < w.length by omega), hwm]
          simp [List.append_assoc]
        simp only [hlast, ↓reduceIte]
        exact hprev.tail hstep
      · have hmEnd : m + 1 = cells.length := by omega
        have hIsR : cells[m].pos.isRight = true := by
          rw [(hpv m hmlt).2]
          simp [hmEnd]
        have hdrop1 : cellsWithToken (cells.drop m) 0 .cleanup =
            [.nonterminal (.cell (some .cleanup) cells[m])] := by
          rw [cellsWithToken_drop_zero cells hmlt .cleanup,
            List.drop_eq_nil_of_le (by omega)]
          rfl
        have hstep : (lbaGrammar M).Produces
            ((w.take m).map Symbol.terminal ++ cellsWithToken (cells.drop m) 0 .cleanup)
            ((w.take (m + 1)).map Symbol.terminal) := by
          refine ⟨(w.take m).map Symbol.terminal, _, [],
            mem_lbaGrammar_rules.mpr (.cleanupEnd cells[m] hIsR),
            by rw [hdrop1, List.append_nil], ?_⟩
          simp [List.take_add_one, List.getElem?_eq_getElem (show m < w.length by omega), hwm]
        simp only [hlast, ↓reduceIte, List.append_nil]
        exact hprev.tail hstep
  have h := hLoop cells.length le_rfl
  have hwLen : w.length = cells.length := by rw [← horig, List.length_map]
  simp only [lt_irrefl, ↓reduceIte, List.append_nil, ← hwLen, List.take_length] at h
  exact h

private theorem exists_noncontractingGrammar_type (M : LinearBoundedAutomaton T) :
    ∃ G : PhraseStructureGrammar T, G.IsNoncontracting ∧ G.language = M.language := by
  refine ⟨lbaGrammar M, lbaGrammar_isNoncontracting M, ?_⟩
  ext w
  simp only [LinearBoundedAutomaton.mem_language_iff]
  constructor
  · exact lbaGrammar_sound M
  · intro hacc
    cases w with
    | nil =>
      exact ReflTransGen.single ⟨[], _, [], mem_lbaGrammar_rules.mpr (.eps hacc), rfl, rfl⟩
    | cons a rest =>
      set w := a :: rest
      have hw : 1 ≤ w.length := by simp [w]
      obtain ⟨q, hhead, hhalt, hout⟩ := M.accepts_iff_exists_running.mp hacc
      have hRunBound : ∀ i : Fin (q.length + 1),
          ((q i).workTapePos 0).natAbs < blockSize M * w.length := by
        intro i
        let p : M.ntm.RunPath (M.framedInput w) := ⟨i.val, fun j => q ⟨j.val, by omega⟩,
          fun j => (q.step ⟨j.val, by omega⟩).2⟩
        have hpHead : p.head = M.ntm.initCfg (M.framedInput w) := hhead
        let cp : M.ntm.ComputationPath (M.framedInput w) := ⟨p, hpHead⟩
        have hspace := M.runsInLinearSpace w cp
        have hlt := MultiTapeNTM.RunPath.natAbs_lt_spaceUsedByTape p 0
          (fun _ => by rw [hpHead]; rfl) (by rw [hpHead]; rfl)
        have hle1 : p.spaceUsedByTape 0 ≤ p.space := by
          simp [MultiTapeNTM.RunPath.space]
        exact (hlt.1.trans_le (hle1.trans hspace)).trans (spaceBound_lt_mul_blockSize M hw)
      have hSim : ∀ i : Fin (q.length + 1),
          ∃ cells : List (CellData M),
            TapeRep M cells (q i) ∧
            (lbaGrammar M).Derives [.nonterminal .start]
              (cellsWithToken cells 0
                (match (q i).state with
                 | some st => .idle st (outSummaryOf M (q i).output)
                 | none =>
                   if outSummaryOf M (q i).output = .accept then .cleanup
                   else .scanLeftMove none (outSummaryOf M (q i).output) false none)) := by
        intro i
        induction i using Fin.induction with
        | zero =>
          have h0 : q 0 = M.ntm.initCfg (M.framedInput w) := hhead
          refine ⟨initCells M w, ?_, ?_⟩
          · rw [h0]
            exact tapeRep_initCells M hw
          · rw [h0]
            exact derives_initCells M hw
        | succ i ih =>
          obtain ⟨cells, hrep, hder⟩ := ih
          obtain ⟨hrunning, hstepM⟩ := q.step i
          obtain ⟨st, hst⟩ := Option.ne_none_iff_exists'.mp hrunning
          rw [hst] at hder
          change M.ntm.Step _ _ at hstepM
          simp only [MultiTapeNTM.Step, hst] at hstepM
          obtain ⟨act, htr, hnext⟩ := hstepM
          have hlenEq : cells.length = w.length := by rw [← hrep.orig, List.length_map]
          have hbd :
              ((act.apply (q i.castSucc)).workTapePos 0).natAbs < blockSize M * cells.length := by
            rw [hlenEq, ← hnext]
            exact hRunBound i.succ
          obtain ⟨cells', hrep', hstepDer⟩ := derives_simulate_step M hst htr hrep hbd
          refine ⟨cells', hnext ▸ hrep', hder.trans ?_⟩
          rw [hnext]
          exact hstepDer
      obtain ⟨cellsF, hrepF, hderF⟩ := hSim (Fin.last q.length)
      have hstL : (q (Fin.last q.length)).state = none := hhalt
      have houtL : (q (Fin.last q.length)).output = [M.acceptSymbol] := hout
      rw [hstL, houtL] at hderF
      have haccSum : outSummaryOf M [M.acceptSymbol] = .accept :=
        (outSummaryOf_eq_accept_iff M [M.acceptSymbol]).mpr rfl
      simp only [haccSum, ↓reduceIte] at hderF
      exact hderF.trans (derives_cleanup M hrepF.orig hrepF.nonempty hrepF.posValid)

end LBAToGrammar

section UniverseLift

private def mapSymTerm {T₁ T₂ N : Type*} (f : T₁ → T₂) : Symbol T₁ N → Symbol T₂ N
  | .terminal a => .terminal (f a)
  | .nonterminal n => .nonterminal n

@[reducible] private def mapGrammarEquiv {T₁ T₂ : Type*} (e : T₁ ≃ T₂)
    (G : PhraseStructureGrammar T₁) : PhraseStructureGrammar T₂ where
  NT := G.NT
  finiteNT := G.finiteNT
  initial := G.initial
  rules := G.rules.map fun d => ⟨d.top.map (mapSymTerm e), d.bottom.map (mapSymTerm e)⟩
  hasNonterminal := fun d hd => by
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
    obtain ⟨n, hn⟩ := G.hasNonterminal d₀ hd₀
    exact ⟨n, List.mem_map.mpr ⟨.nonterminal n, hn, rfl⟩⟩

private theorem derives_mapGrammarEquiv {T₁ T₂ : Type*} (e : T₁ ≃ T₂)
    {G : PhraseStructureGrammar T₁} {u v : List (Symbol T₁ G.NT)} (h : G.Derives u v) :
    (mapGrammarEquiv e G).Derives (u.map (mapSymTerm e)) (v.map (mapSymTerm e)) := by
  refine ReflTransGen.lift (List.map (mapSymTerm e)) (fun a b hab => ?_) _ _ h
  obtain ⟨p, d, s, hd, rfl, rfl⟩ := hab
  exact ⟨p.map (mapSymTerm e), ⟨d.top.map (mapSymTerm e), d.bottom.map (mapSymTerm e)⟩,
    s.map (mapSymTerm e), List.mem_map.mpr ⟨d, hd, rfl⟩,
    by simp [List.map_append], by simp [List.map_append]⟩

/-- **LBA-to-noncontracting-grammar translation**
[Mateescu and Salomaa, Section 2.4][MateescuSalomaa1997]: every linear-bounded automaton has an
equivalent noncontracting grammar generating the exact same language. -/
theorem LinearBoundedAutomaton.exists_noncontractingGrammar {T : Type*}
    (M : LinearBoundedAutomaton T) :
    ∃ G : PhraseStructureGrammar T, G.IsNoncontracting ∧ G.language = M.language := by
  have : Finite T := M.finiteInput
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  let M₀ : LinearBoundedAutomaton (Fin n) := {
    Symbol := M.Symbol
    finiteSymbol := M.finiteSymbol
    State := M.State
    finiteState := M.finiteState
    embed := e.symm.toEmbedding.trans M.embed
    leftEnd := M.leftEnd
    rightEnd := M.rightEnd
    leftEnd_ne_rightEnd := M.leftEnd_ne_rightEnd
    leftEnd_notMem_range := fun ⟨a, ha⟩ => M.leftEnd_notMem_range ⟨e.symm a, ha⟩
    rightEnd_notMem_range := fun ⟨a, ha⟩ => M.rightEnd_notMem_range ⟨e.symm a, ha⟩
    acceptSymbol := M.acceptSymbol
    ntm := M.ntm
    spaceCoeff := M.spaceCoeff
    spaceConst := M.spaceConst
    runsInLinearSpace := fun w => by
      have h := M.runsInLinearSpace (w.map e.symm)
      simpa [List.map_map] using h
  }
  obtain ⟨G₀, hnc₀, hlang₀⟩ := exists_noncontractingGrammar_type M₀
  have hcomp : ∀ l : List (_root_.Symbol (Fin n) G₀.NT),
      (l.map (mapSymTerm e.symm)).map (mapSymTerm e) = l := fun l => by
    rw [List.map_map]
    exact List.map_id'' (fun x => by cases x <;> simp [mapSymTerm]) l
  refine ⟨mapGrammarEquiv e.symm G₀, ⟨fun d hd => ?_, fun ⟨d, hd, htop, hbot⟩ d' hd' => ?_⟩, ?_⟩
  · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
    rcases hnc₀.1 d₀ hd₀ with hlen | ⟨ht, hb⟩
    · exact Or.inl (by simpa [List.length_map] using hlen)
    · exact Or.inr ⟨by simp [ht, mapSymTerm], by simp [hb]⟩
  · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
    obtain ⟨d₁, hd₁, rfl⟩ := List.mem_map.mp hd'
    have hd₀_eps : G₀.IsEpsRule d₀ := by
      refine ⟨?_, List.map_eq_nil_iff.mp hbot⟩
      have h1 := congrArg (List.map (mapSymTerm e)) htop
      rw [hcomp] at h1
      simpa [mapSymTerm] using h1
    intro hmem
    obtain ⟨x, hx, hxEq⟩ := List.mem_map.mp hmem
    have : x = .nonterminal G₀.initial := by
      cases x with
      | terminal _ => simp [mapSymTerm] at hxEq
      | nonterminal _ =>
        simp only [mapSymTerm, Symbol.nonterminal.injEq] at hxEq
        exact congrArg Symbol.nonterminal hxEq
    exact hnc₀.2 ⟨d₀, hd₀, hd₀_eps⟩ d₁ hd₁ (this ▸ hx)
  · ext w
    have hframed : M₀.framedInput (w.map e) = M.framedInput w := by
      simp [LinearBoundedAutomaton.framedInput, M₀, List.map_map, Function.comp_def]
    have hacc : w ∈ M.language ↔ w.map e ∈ M₀.language := by
      simp only [LinearBoundedAutomaton.mem_language_iff, LinearBoundedAutomaton.Accepts, M₀]
      rw [hframed]
    rw [hacc, ← hlang₀]
    constructor
    · intro h
      have h1 : G₀.Derives ([.nonterminal G₀.initial].map (mapSymTerm e))
          ((w.map .terminal).map (mapSymTerm e)) := by
        refine ReflTransGen.lift (List.map (mapSymTerm e)) (fun a b hab => ?_) _ _ h
        obtain ⟨p, d, s, hd, rfl, rfl⟩ := hab
        obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
        exact ⟨p.map (mapSymTerm e), d₀, s.map (mapSymTerm e), hd₀,
          by simp [List.map_append, hcomp], by simp [List.map_append, hcomp]⟩
      change G₀.Derives _ _
      simpa [List.map_map, Function.comp_def, mapSymTerm] using h1
    · intro h
      have h1 := derives_mapGrammarEquiv e.symm h
      change (mapGrammarEquiv e.symm G₀).Derives _ _
      simpa [List.map_map, Function.comp_def, mapSymTerm] using h1

/-- **LBA-to-context-sensitive-grammar translation**
[Mateescu and Salomaa, Section 2.4][MateescuSalomaa1997]: every linear-bounded automaton has an
equivalent context-sensitive grammar generating the exact same language. -/
theorem LinearBoundedAutomaton.exists_contextSensitiveGrammar {T : Type*}
    (M : LinearBoundedAutomaton T) :
    ∃ G : PhraseStructureGrammar T, G.IsContextSensitive ∧ G.language = M.language := by
  obtain ⟨G, hnc, hlang⟩ := M.exists_noncontractingGrammar
  obtain ⟨G', hcs, hlang'⟩ := hnc.exists_contextSensitive
  exact ⟨G', hcs, hlang'.trans hlang⟩

end UniverseLift

end Cslib
