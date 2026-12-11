/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextSensitive.Grammar
public import CslibFrontier.Computability.Languages.ContextSensitive.LinearBoundedAutomaton
public import CslibFrontier.Computability.Languages.ContextSensitive.NormalForm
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
  cases neg₁ <;> cases neg₂ <;> simp only [slotToInt, Bool.false_eq_true, ↓reduceIte] at h
  · have hnat : K * j₁ + r₁.val = K * j₂ + r₂.val := by
      have : j₁ * K + r₁.val = j₂ * K + r₂.val := by omega
      linarith
    have hK : 0 < K := Nat.pos_of_ne_zero (by intro h0; have := r₁.isLt; omega)
    have hdiv := congrArg (· / K) hnat
    have hmod := congrArg (· % K) hnat
    rw [Nat.mul_add_div hK, Nat.mul_add_div hK, Nat.div_eq_of_lt r₁.isLt,
      Nat.div_eq_of_lt r₂.isLt, Nat.add_zero, Nat.add_zero] at hdiv
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt r₁.isLt,
      Nat.mod_eq_of_lt r₂.isLt] at hmod
    exact ⟨hdiv, rfl, Fin.ext hmod⟩
  · omega
  · omega
  · have hnat : K * j₁ + r₁.val = K * j₂ + r₂.val := by
      have : j₁ * K + r₁.val = j₂ * K + r₂.val := by omega
      linarith
    have hK : 0 < K := Nat.pos_of_ne_zero (by intro h0; have := r₁.isLt; omega)
    have hdiv := congrArg (· / K) hnat
    have hmod := congrArg (· % K) hnat
    rw [Nat.mul_add_div hK, Nat.mul_add_div hK, Nat.div_eq_of_lt r₁.isLt,
      Nat.div_eq_of_lt r₂.isLt, Nat.add_zero, Nat.add_zero] at hdiv
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt r₁.isLt,
      Nat.mod_eq_of_lt r₂.isLt] at hmod
    exact ⟨hdiv, rfl, Fin.ext hmod⟩

private theorem exists_slot_of_natAbs_lt {K n : ℕ} (hK : 0 < K) {z : ℤ}
    (hz : z.natAbs < K * n) :
    ∃ (j : Fin n) (neg : Bool) (r : Fin K), slotToInt K j.val neg r = z := by
  by_cases hnonneg : 0 ≤ z
  · have hm : z.toNat < K * n := by omega
    have hj : z.toNat / K < n := (Nat.div_lt_iff_lt_mul hK).mpr (by rw [mul_comm]; exact hm)
    refine ⟨⟨z.toNat / K, hj⟩, false, ⟨z.toNat % K, Nat.mod_lt _ hK⟩, ?_⟩
    simp only [slotToInt, Bool.false_eq_true, ↓reduceIte]
    have hdm := Nat.div_add_mod z.toNat K
    rw [mul_comm] at hdm
    omega
  · have hpos : 0 < z.natAbs := by omega
    have hm : z.natAbs - 1 < K * n := by omega
    have hj : (z.natAbs - 1) / K < n := (Nat.div_lt_iff_lt_mul hK).mpr (by rw [mul_comm]; exact hm)
    refine ⟨⟨(z.natAbs - 1) / K, hj⟩, true, ⟨(z.natAbs - 1) % K, Nat.mod_lt _ hK⟩, ?_⟩
    simp only [slotToInt, ↓reduceIte]
    have hdm := Nat.div_add_mod (z.natAbs - 1) K
    rw [mul_comm] at hdm
    omega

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

private theorem cellsWithToken_set_same {M : LinearBoundedAutomaton T}
    (cells : List (CellData M)) {idx : ℕ} (hidx : idx < cells.length) (tok₁ tok₂ : Token M)
    (d' : CellData M) :
    ∃ p s,
      cellsWithToken cells idx tok₁ = p ++ [.nonterminal (.cell (some tok₁) cells[idx])] ++ s ∧
      cellsWithToken (cells.set idx d') idx tok₂ =
        p ++ [.nonterminal (.cell (some tok₂) d')] ++ s := by
  refine ⟨(cellsWithToken cells idx tok₁).take idx,
    (cellsWithToken cells idx tok₁).drop (idx + 1), ?_, ?_⟩
  · apply List.ext_getElem
    · simp [length_cellsWithToken]; omega
    · intro i hi1 hi2
      rw [length_cellsWithToken] at hi1
      by_cases hlt : i < idx
      · rw [List.getElem_append_left (by simp [length_cellsWithToken]; omega),
          List.getElem_append_left (by simp [length_cellsWithToken]; omega), List.getElem_take]
      · by_cases heq : i = idx
        · subst i
          rw [List.getElem_append_left (by simp [length_cellsWithToken]; omega),
            List.getElem_append_right (by simp [length_cellsWithToken]),
            getElem_cellsWithToken cells idx tok₁ hi1]
          simp [length_cellsWithToken, Nat.min_eq_left (Nat.le_of_lt hi1)]
        · rw [List.getElem_append_right (by simp [length_cellsWithToken]; omega), List.getElem_drop]
          congr 1; simp [length_cellsWithToken, Nat.min_eq_left (Nat.le_of_lt hidx)]; omega
  · apply List.ext_getElem
    · simp [length_cellsWithToken]; omega
    · intro i hi1 hi2
      rw [length_cellsWithToken, List.length_set] at hi1
      rw [getElem_cellsWithToken (cells.set idx d') idx tok₂ (by simpa using hi1)]
      by_cases hlt : i < idx
      · rw [List.getElem_append_left (by simp [length_cellsWithToken]; omega),
          List.getElem_append_left (by simp [length_cellsWithToken]; omega), List.getElem_take,
          getElem_cellsWithToken cells idx tok₁ hi1, List.getElem_set_ne (by omega)]
        simp [Nat.ne_of_lt hlt]
      · by_cases heq : i = idx
        · subst i
          rw [List.getElem_append_left (by simp [length_cellsWithToken]; omega),
            List.getElem_append_right (by simp [length_cellsWithToken])]
          simp [length_cellsWithToken, Nat.min_eq_left (Nat.le_of_lt hi1)]
        · have h1 : idx + 1 + (i - (min idx cells.length + 1)) = i := by omega
          rw [List.getElem_append_right (by simp [length_cellsWithToken]; omega), List.getElem_drop,
            getElem_cellsWithToken cells idx tok₁ (by simp [length_cellsWithToken]; omega),
            List.getElem_set_ne (by omega)]
          simp [length_cellsWithToken, h1, heq]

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
  refine ⟨(cellsWithToken cells idx tok₁).take idx,
    (cellsWithToken cells idx tok₁).drop (idx + 2), ?_, ?_⟩
  · apply List.ext_getElem
    · simp [length_cellsWithToken]; omega
    · intro i hi1 hi2
      rw [length_cellsWithToken] at hi1
      by_cases hlt : i < idx
      · rw [List.getElem_append_left (by simp [length_cellsWithToken]; omega),
          List.getElem_append_left (by simp [length_cellsWithToken]; omega), List.getElem_take]
      · by_cases heq : i = idx
        · subst i
          rw [List.getElem_append_left (by simp [length_cellsWithToken]; omega),
            List.getElem_append_right (by simp [length_cellsWithToken]),
            getElem_cellsWithToken cells idx tok₁ hi1]
          simp [length_cellsWithToken, Nat.min_eq_left (Nat.le_of_lt hi1)]
        · by_cases heq1 : i = idx + 1
          · subst i
            rw [List.getElem_append_left (by simp [length_cellsWithToken]; omega),
              List.getElem_append_right (by rw [List.length_take, length_cellsWithToken]; omega),
              getElem_cellsWithToken cells idx tok₁ hi1]
            simp [length_cellsWithToken, Nat.min_eq_left (show idx ≤ cells.length by omega)]
          · rw [List.getElem_append_right (by simp [length_cellsWithToken]; omega),
              List.getElem_drop]
            congr 1
            simp [length_cellsWithToken, Nat.min_eq_left (show idx ≤ cells.length by omega)]
            omega
  · apply List.ext_getElem
    · simp [length_cellsWithToken]; omega
    · intro i hi1 hi2
      rw [length_cellsWithToken, List.length_set] at hi1
      rw [getElem_cellsWithToken (cells.set (idx + 1) d₂') (idx + 1) tok₂ (by simpa using hi1)]
      by_cases hlt : i < idx
      · rw [List.getElem_append_left (by simp [length_cellsWithToken]; omega),
          List.getElem_append_left (by simp [length_cellsWithToken]; omega), List.getElem_take,
          getElem_cellsWithToken cells idx tok₁ hi1, List.getElem_set_ne (by omega)]
        simp [show i ≠ idx + 1 by omega, show i ≠ idx by omega]
      · by_cases heq : i = idx
        · subst i
          rw [List.getElem_append_left (by simp [length_cellsWithToken]; omega),
            List.getElem_append_right (by simp [length_cellsWithToken]),
            List.getElem_set_ne (by omega)]
          simp [length_cellsWithToken, Nat.min_eq_left (Nat.le_of_lt hi1)]
        · by_cases heq1 : i = idx + 1
          · subst i
            rw [List.getElem_append_left (by simp [length_cellsWithToken]; omega),
              List.getElem_append_right (by rw [List.length_take, length_cellsWithToken]; omega)]
            simp [length_cellsWithToken, Nat.min_eq_left (show idx ≤ cells.length by omega)]
          · have h1 : idx + 2 + (i - (min idx cells.length + 2)) = i := by omega
            rw [List.getElem_append_right (by simp [length_cellsWithToken]; omega),
              List.getElem_drop,
              getElem_cellsWithToken cells idx tok₁ (by simp [length_cellsWithToken]; omega),
              List.getElem_set_ne (by omega)]
            simp [length_cellsWithToken, h1, show i ≠ idx + 1 by omega, show i ≠ idx by omega]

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
  refine ⟨(cellsWithToken cells (m + 1) tok₁).take m,
    (cellsWithToken cells (m + 1) tok₁).drop (m + 2), ?_, ?_⟩
  · apply List.ext_getElem
    · simp [length_cellsWithToken]; omega
    · intro i hi1 hi2
      rw [length_cellsWithToken] at hi1
      by_cases hlt : i < m
      · rw [List.getElem_append_left (by simp [length_cellsWithToken]; omega),
          List.getElem_append_left (by simp [length_cellsWithToken]; omega), List.getElem_take]
      · by_cases heq : i = m
        · subst i
          rw [List.getElem_append_left (by simp [length_cellsWithToken]; omega),
            List.getElem_append_right (by simp [length_cellsWithToken]),
            getElem_cellsWithToken cells (m + 1) tok₁ hi1]
          simp [length_cellsWithToken, Nat.min_eq_left (show m ≤ cells.length by omega)]
        · by_cases heq1 : i = m + 1
          · subst i
            rw [List.getElem_append_left (by simp [length_cellsWithToken]; omega),
              List.getElem_append_right (by rw [List.length_take, length_cellsWithToken]; omega),
              getElem_cellsWithToken cells (m + 1) tok₁ hi1]
            simp [length_cellsWithToken, Nat.min_eq_left (show m ≤ cells.length by omega)]
          · rw [List.getElem_append_right (by simp [length_cellsWithToken]; omega),
              List.getElem_drop]
            congr 1; simp [length_cellsWithToken, Nat.min_eq_left (show m ≤ cells.length by omega)]
            omega
  · apply List.ext_getElem
    · simp [length_cellsWithToken]; omega
    · intro i hi1 hi2
      rw [length_cellsWithToken, List.length_set] at hi1
      rw [getElem_cellsWithToken (cells.set m d₁') m tok₂ (by simpa using hi1)]
      by_cases hlt : i < m
      · rw [List.getElem_append_left (by simp [length_cellsWithToken]; omega),
          List.getElem_append_left (by simp [length_cellsWithToken]; omega), List.getElem_take,
          getElem_cellsWithToken cells (m + 1) tok₁ hi1, List.getElem_set_ne (by omega)]
        simp [show i ≠ m by omega, show i ≠ m + 1 by omega]
      · by_cases heq : i = m
        · subst i
          rw [List.getElem_append_left (by simp [length_cellsWithToken]; omega),
            List.getElem_append_right (by simp [length_cellsWithToken])]
          simp [length_cellsWithToken, Nat.min_eq_left (show m ≤ cells.length by omega)]
        · by_cases heq1 : i = m + 1
          · subst i
            rw [List.getElem_append_left (by simp [length_cellsWithToken]; omega),
              List.getElem_append_right (by rw [List.length_take, length_cellsWithToken]; omega),
              List.getElem_set_ne (by omega)]
            simp [length_cellsWithToken, Nat.min_eq_left (show m ≤ cells.length by omega)]
          · have h1 : m + 2 + (i - (min m cells.length + 2)) = i := by omega
            rw [List.getElem_append_right (by simp [length_cellsWithToken]; omega),
              List.getElem_drop,
              getElem_cellsWithToken cells (m + 1) tok₁ (by simp [length_cellsWithToken]; omega),
              List.getElem_set_ne (by omega)]
            simp [length_cellsWithToken, h1, show i ≠ m by omega, show i ≠ m + 1 by omega]

private theorem cellsWithToken_match_one {M : LinearBoundedAutomaton T}
    {cells : List (CellData M)} {idx : ℕ} (hidx : idx < cells.length) {tok tok' : Token M}
    {p s : List (Symbol T (LbaNT T M))} {d : CellData M}
    (heq : cellsWithToken cells idx tok = p ++ [.nonterminal (.cell (some tok') d)] ++ s) :
    p.length = idx ∧ tok' = tok ∧ d = cells[idx] ∧
      ∀ (tok₂ : Token M) (d' : CellData M),
        p ++ [.nonterminal (.cell (some tok₂) d')] ++ s =
          cellsWithToken (cells.set idx d') idx tok₂ := by
  have hpLt : p.length < cells.length := by
    have := congrArg List.length heq
    simp [length_cellsWithToken] at this
    omega
  have hget := congrArg (·[p.length]?) heq
  rw [List.getElem?_eq_getElem (by rw [length_cellsWithToken]; exact hpLt),
    getElem_cellsWithToken cells idx tok hpLt,
    List.getElem?_append_left (by simp), List.getElem?_append_right le_rfl] at hget
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Symbol.nonterminal.injEq,
    LbaNT.cell.injEq] at hget
  have hpIdx : p.length = idx := by
    by_contra hne
    simp [hne] at hget
  subst hpIdx
  simp only [↓reduceIte, Option.some.injEq] at hget
  rcases hget with ⟨htok, hd⟩
  refine ⟨rfl, htok.symm, hd.symm, fun tok₂ d' => ?_⟩
  apply List.ext_getElem
  · have := congrArg List.length heq
    simp [length_cellsWithToken] at this ⊢
    omega
  · intro i hi1 hi2
    rw [length_cellsWithToken, List.length_set] at hi2
    rw [getElem_cellsWithToken (cells.set p.length d') p.length tok₂ (by simpa using hi2)]
    by_cases hlt : i < p.length
    · have h1 := congrArg (·[i]?) heq
      rw [List.getElem?_eq_getElem (by rw [length_cellsWithToken]; exact hi2),
        getElem_cellsWithToken cells p.length tok hi2,
        List.getElem?_append_left (by simp; omega), List.getElem?_append_left hlt,
        List.getElem?_eq_getElem hlt] at h1
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt,
        ← Option.some.inj h1, List.getElem_set_ne (by omega)]
      simp [Nat.ne_of_lt hlt]
    · by_cases heqi : i = p.length
      · subst heqi
        rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]
        simp
      · have h1 := congrArg (·[i]?) heq
        rw [List.getElem?_eq_getElem (by rw [length_cellsWithToken]; exact hi2),
          getElem_cellsWithToken cells p.length tok hi2,
          List.getElem?_append_right (by simp; omega),
          List.getElem?_eq_getElem (by
            have := congrArg List.length heq
            simp [length_cellsWithToken] at this ⊢; omega)] at h1
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_cons, List.length_nil] at h1 ⊢
        rw [← Option.some.inj h1, List.getElem_set_ne (by omega)]
        simp [heqi]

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
  have hlen : p.length + 1 < cells.length := by
    have := congrArg List.length heq; simp [length_cellsWithToken] at this; omega
  have hget0 := congrArg (·[p.length]?) heq
  rw [List.getElem?_eq_getElem (by rw [length_cellsWithToken]; omega),
    getElem_cellsWithToken cells idx tok (by omega),
    List.getElem?_append_left (by simp), List.getElem?_append_right le_rfl] at hget0
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Symbol.nonterminal.injEq,
    LbaNT.cell.injEq] at hget0
  have hpIdx : p.length = idx := by by_contra hne; simp [hne] at hget0
  subst hpIdx
  simp only [↓reduceIte, Option.some.injEq] at hget0
  have hget1 := congrArg (·[p.length + 1]?) heq
  rw [List.getElem?_eq_getElem (by rw [length_cellsWithToken]; exact hlen),
    getElem_cellsWithToken cells p.length tok hlen,
    List.getElem?_append_left (by simp), List.getElem?_append_right (by omega)] at hget1
  simp only [Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq, Symbol.nonterminal.injEq, LbaNT.cell.injEq] at hget1
  refine ⟨rfl, hlen, hget0.1.symm, hget0.2.symm, hget1.2.symm, fun tok₂ d₂' => ?_⟩
  apply List.ext_getElem
  · have := congrArg List.length heq; simp [length_cellsWithToken] at this ⊢; omega
  · intro i hi1 hi2
    rw [length_cellsWithToken, List.length_set] at hi2
    rw [getElem_cellsWithToken (cells.set (p.length + 1) d₂') (p.length + 1) tok₂
      (by simpa using hi2)]
    by_cases hlt : i < p.length
    · have h1 := congrArg (·[i]?) heq
      rw [List.getElem?_eq_getElem (by rw [length_cellsWithToken]; exact hi2),
        getElem_cellsWithToken cells p.length tok hi2,
        List.getElem?_append_left (by simp; omega), List.getElem?_append_left hlt,
        List.getElem?_eq_getElem hlt] at h1
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt,
        ← Option.some.inj h1, List.getElem_set_ne (by omega)]
      simp [show i ≠ p.length by omega, show i ≠ p.length + 1 by omega]
    · by_cases heq0 : i = p.length
      · subst heq0
        rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl,
          List.getElem_set_ne (by omega)]
        simp [hget0.2]
      · by_cases heq1 : i = p.length + 1
        · subst heq1
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
          simp
        · have h1 := congrArg (·[i]?) heq
          rw [List.getElem?_eq_getElem (by rw [length_cellsWithToken]; exact hi2),
            getElem_cellsWithToken cells p.length tok hi2,
            List.getElem?_append_right (by simp; omega),
            List.getElem?_eq_getElem (by
              have := congrArg List.length heq
              simp [length_cellsWithToken] at this ⊢; omega)] at h1
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_cons, List.length_nil] at h1 ⊢
          rw [← Option.some.inj h1, List.getElem_set_ne (by omega)]
          simp [show i ≠ p.length by omega, show i ≠ p.length + 1 by omega]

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
  have hlen : p.length + 1 < cells.length := by
    have := congrArg List.length heq; simp [length_cellsWithToken] at this; omega
  have hget1 := congrArg (·[p.length + 1]?) heq
  rw [List.getElem?_eq_getElem (by rw [length_cellsWithToken]; exact hlen),
    getElem_cellsWithToken cells idx tok hlen,
    List.getElem?_append_left (by simp), List.getElem?_append_right (by omega)] at hget1
  simp only [Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq, Symbol.nonterminal.injEq, LbaNT.cell.injEq] at hget1
  have hpIdx : p.length + 1 = idx := by by_contra hne; simp [hne] at hget1
  subst hpIdx
  simp only [Nat.add_sub_cancel] at *
  simp only [↓reduceIte, Option.some.injEq] at hget1
  have hget0 := congrArg (·[p.length]?) heq
  rw [List.getElem?_eq_getElem (by rw [length_cellsWithToken]; omega),
    getElem_cellsWithToken cells (p.length + 1) tok (by omega),
    List.getElem?_append_left (by simp), List.getElem?_append_right le_rfl] at hget0
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Symbol.nonterminal.injEq,
    LbaNT.cell.injEq] at hget0
  refine ⟨trivial, Nat.succ_pos _, hget1.1.symm, hget0.2.symm, hget1.2.symm, fun tok₂ d₁' => ?_⟩
  apply List.ext_getElem
  · have := congrArg List.length heq; simp [length_cellsWithToken] at this ⊢; omega
  · intro i hi1 hi2
    rw [length_cellsWithToken, List.length_set] at hi2
    rw [getElem_cellsWithToken (cells.set p.length d₁') p.length tok₂ (by simpa using hi2)]
    by_cases hlt : i < p.length
    · have h1 := congrArg (·[i]?) heq
      rw [List.getElem?_eq_getElem (by rw [length_cellsWithToken]; exact hi2),
        getElem_cellsWithToken cells (p.length + 1) tok hi2,
        List.getElem?_append_left (by simp; omega), List.getElem?_append_left hlt,
        List.getElem?_eq_getElem hlt] at h1
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt,
        ← Option.some.inj h1, List.getElem_set_ne (by omega)]
      simp [show i ≠ p.length by omega, show i ≠ p.length + 1 by omega]
    · by_cases heq0 : i = p.length
      · subst heq0
        rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]
        simp
      · by_cases heq1 : i = p.length + 1
        · subst heq1
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega),
            List.getElem_set_ne (by omega)]
          simp [hget1.2]
        · have h1 := congrArg (·[i]?) heq
          rw [List.getElem?_eq_getElem (by rw [length_cellsWithToken]; exact hi2),
            getElem_cellsWithToken cells (p.length + 1) tok hi2,
            List.getElem?_append_right (by simp; omega),
            List.getElem?_eq_getElem (by
              have := congrArg List.length heq
              simp [length_cellsWithToken] at this ⊢; omega)] at h1
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_cons, List.length_nil] at h1 ⊢
          rw [← Option.some.inj h1, List.getElem_set_ne (by omega)]
          simp [show i ≠ p.length by omega, show i ≠ p.length + 1 by omega]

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
    ∀ (j : Fin cells.length), cells[j].inHead = if j = j₀ then some loc₀ else none
  workHead : ∃ (j₁ : Fin cells.length) (neg₁ : Bool) (r₁ : Fin (blockSize M)),
    slotToInt (blockSize M) j₁.val neg₁ r₁ = c.workTapePos 0 ∧
    ∀ (j : Fin cells.length), cells[j].workHead = if j = j₁ then some (.atSlot neg₁ r₁) else none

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
          simp only [Fin.getElem_fin] at hL; rw [hpv.1] at hL; simp at hL; omega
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
          simp only [Fin.getElem_fin] at hR; rw [hpv.2] at hR; simp at hR; omega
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
        simp only [slotToInt, Bool.false_eq_true, ↓reduceIte, SignType.cast] at hpos ⊢; omega
      · have hj0 : j₁.val = 0 := of_decide_eq_true (hpv.1.symm.trans hL)
        refine ⟨?_, htrackEq⟩
        simp only [slotToInt, Bool.false_eq_true, ↓reduceIte, SignType.cast, hj0] at hpos ⊢; omega
      · have hjPos : 0 < j₁.val := by
          simp only [Fin.getElem_fin] at hL; rw [hpv.1] at hL; simp at hL; omega
        refine ⟨hjPos, ?_, htrackEq⟩
        simp only [slotToInt, Bool.false_eq_true, ↓reduceIte, SignType.cast] at hpos ⊢
        have h1 : (j₁.val - 1) * blockSize M + (blockSize M - 1) + 1 = j₁.val * blockSize M := by
          have := Nat.sub_add_cancel hjPos
          have hK := blockSize_pos M
          have hK' := Nat.sub_add_cancel hK
          nlinarith
        omega
    · simp only [Bool.true_eq_false, ↓reduceIte]
      split_ifs with hr
      · refine ⟨?_, htrackEq⟩
        simp only [slotToInt, ↓reduceIte, SignType.cast] at hpos ⊢; omega
      · refine ⟨?_, htrackEq⟩
        simp only [slotToInt, ↓reduceIte, SignType.cast] at hpos ⊢
        have h1 : r₁.val + 1 = blockSize M := by have := r₁.isLt; omega
        have h2 : (j₁.val + 1) * blockSize M = j₁.val * blockSize M + blockSize M := by ring
        omega
  | pos =>
    cases neg₁
    · simp only [↓reduceIte]
      split_ifs with hr
      · refine ⟨?_, htrackEq⟩
        simp only [slotToInt, Bool.false_eq_true, ↓reduceIte, SignType.cast] at hpos ⊢; omega
      · refine ⟨?_, htrackEq⟩
        simp only [slotToInt, Bool.false_eq_true, ↓reduceIte, SignType.cast] at hpos ⊢
        have h1 : r₁.val + 1 = blockSize M := by have := r₁.isLt; omega
        have h2 : (j₁.val + 1) * blockSize M = j₁.val * blockSize M + blockSize M := by ring
        omega
    · simp only [Bool.true_eq_false, ↓reduceIte]
      split_ifs with hr hL
      · refine ⟨?_, htrackEq⟩
        simp only [slotToInt, ↓reduceIte, SignType.cast] at hpos ⊢; omega
      · have hj0 : j₁.val = 0 := of_decide_eq_true (hpv.1.symm.trans hL)
        refine ⟨?_, htrackEq⟩
        simp only [slotToInt, Bool.false_eq_true, ↓reduceIte, SignType.cast, hj0] at hpos ⊢; omega
      · have hjPos : 0 < j₁.val := by
          simp only [Fin.getElem_fin] at hL; rw [hpv.1] at hL; simp at hL; omega
        refine ⟨hjPos, ?_, htrackEq⟩
        simp only [slotToInt, ↓reduceIte, SignType.cast] at hpos ⊢
        have h1 : (j₁.val - 1) * blockSize M + (blockSize M - 1) + 1 = j₁.val * blockSize M := by
          have := Nat.sub_add_cancel hjPos
          have hK := blockSize_pos M
          have hK' := Nat.sub_add_cancel hK
          nlinarith
        omega

/-! ### Deterministic sweep invariants (for soundness and completeness together) -/

/-- State of the input head after processing the prefix `< m` (or `≤ m` when `moved = true`)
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
    (passed = false →
      carryIn = false ∧
      ∀ j : Fin cells.length, cells[j].inHead = if j = j₀ then some loc₀ else none) ∧
    (passed = true →
      inSym = c.inputSymbol ∧
      match stepInHead M cells[j₀].orig cells[j₀].pos c.inputSymbol move false (some loc₀) with
      | some (some loc', true, false) =>
        carryIn = false ∧
        ∀ j : Fin cells.length, cells[j].inHead = if j = j₀ then some loc' else none
      | some (none, true, true) =>
        if isMove = true ∧ m = j₀.val then
          carryIn = true ∧ ∀ j : Fin cells.length, cells[j].inHead = none
        else
          carryIn = false ∧ ∃ hj : j₀.val + 1 < cells.length,
            ∀ j : Fin cells.length,
              cells[j].inHead = if j = ⟨j₀.val + 1, hj⟩ then some .onCell else none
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
      ∀ j : Fin cells.length, cells[j].workHead = if j = j₁ then some (.atSlot neg₁ r₁) else none) ∧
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
        carryWork = none ∧
        ∀ j : Fin cells.length, cells[j].workHead = if j = j₁ then some loc' else none
      | some (_, none, true, some neg') =>
        if isMove = true ∧ m = j₁.val then
          carryWork = some neg' ∧ ∀ j : Fin cells.length, cells[j].workHead = none
        else
          carryWork = none ∧ ∃ hj : j₁.val + 1 < cells.length,
            ∀ j : Fin cells.length,
              cells[j].workHead =
                if j = ⟨j₁.val + 1, hj⟩ then some (.atSlot neg' ⟨0, blockSize_pos M⟩) else none
      | _ => False)

/-- State of the input head during a left sweep at index `m`. -/
private def InLeftInv (M : LinearBoundedAutomaton T) {w : List T}
    (cells : List (CellData M)) (c' : Cfg 1 M.Symbol M.State (M.framedInput w))
    (m : ℕ) (isMove : Bool) (carryIn : Bool) : Prop :=
  ∃ (j₀ : Fin cells.length) (loc₀ : InHeadLoc),
    inHeadValidPos cells[j₀].pos loc₀ ∧
    inHeadToPos j₀.val loc₀ = c'.inputPos.val ∧
    ((carryIn = false ∧
      ∀ j : Fin cells.length, cells[j].inHead = if j = j₀ then some loc₀ else none) ∨
    (loc₀ = .onCell ∧
      ∃ hj : j₀.val + 1 < cells.length,
        (isMove = true ∧ m = j₀.val + 1 ∧ carryIn = true ∧
          ∀ j : Fin cells.length, cells[j].inHead = none) ∨
        ((if isMove then j₀.val + 1 < m else j₀.val + 1 ≤ m) ∧ carryIn = false ∧
          ∀ j : Fin cells.length,
            cells[j].inHead = if j = ⟨j₀.val + 1, hj⟩ then some .leavingLeft else none)))

/-- State of the work head during a left sweep at index `m`. -/
private def WorkLeftInv (M : LinearBoundedAutomaton T) {w : List T}
    (cells : List (CellData M)) (c' : Cfg 1 M.Symbol M.State (M.framedInput w))
    (m : ℕ) (isMove : Bool) (carryWork : Option Bool) : Prop :=
  (∀ (j : ℕ) (hj : j < cells.length) neg r,
    cells[j].workTrack neg r = c'.workTapes 0 (slotToInt (blockSize M) j neg r)) ∧
  ∃ (j₁ : Fin cells.length) (neg₁ : Bool) (r₁ : Fin (blockSize M)),
    slotToInt (blockSize M) j₁.val neg₁ r₁ = c'.workTapePos 0 ∧
    ((carryWork = none ∧
      ∀ j : Fin cells.length, cells[j].workHead = if j = j₁ then some (.atSlot neg₁ r₁) else none) ∨
    (r₁.val = blockSize M - 1 ∧
      ∃ hj : j₁.val + 1 < cells.length,
        (isMove = true ∧ m = j₁.val + 1 ∧ carryWork = some neg₁ ∧
          ∀ j : Fin cells.length, cells[j].workHead = none) ∨
        ((if isMove then j₁.val + 1 < m else j₁.val + 1 ≤ m) ∧ carryWork = none ∧
          ∀ j : Fin cells.length,
            cells[j].workHead = if j = ⟨j₁.val + 1, hj⟩ then some (.leavingLeft neg₁) else none)))

/-! ### Global invariant of `lbaGrammar M` -/

private def LbaInv (M : LinearBoundedAutomaton T) (u : List (Symbol T (LbaNT T M))) : Prop :=
  u = [.nonterminal .start] ∨
  (u = [] ∧ M.Accepts []) ∨
  (∃ (mid : List T) (b : T),
    u = .nonterminal .gen ::
      (mid.map (fun c => .nonterminal (.cell none (blankCell M c .mid))) ++
        [.nonterminal (.cell none (blankCell M b .right))])) ∨
  (∃ (w : List T) (cells : List (CellData M)) (p : M.ntm.ComputationPath (M.framedInput w))
      (q : M.State),
    p.last.state = some q ∧ TapeRep M cells p.last ∧
    u = cellsWithToken cells 0 (.idle q (outSummaryOf M p.last.output))) ∨
  (∃ (w : List T) (cells : List (CellData M)) (p : M.ntm.ComputationPath (M.framedInput w))
      (q : M.State) (inSym workSym : Option M.Symbol) (act : Action 1 M.Symbol M.State)
      (m : ℕ) (_hm : m < cells.length) (isMove : Bool) (seenIn seenWork carryIn : Bool)
      (carryWork : Option Bool),
    p.last.state = some q ∧ M.ntm.Tr q inSym (fun _ => workSym) act ∧
    cells.map CellData.orig = w ∧ 1 ≤ cells.length ∧ PosValid cells ∧
    (isMove = false → carryIn = false ∧ carryWork = none) ∧
    InRightInv M cells p.last inSym act.inputTape m isMove seenIn carryIn ∧
    WorkRightInv M cells p.last workSym (act.workTapes 0) m isMove seenWork carryWork ∧
    u = cellsWithToken cells m
      (if isMove then
        .scanRightMove inSym workSym act (outSummaryOf M p.last.output) seenIn seenWork
          carryIn carryWork
      else .scanRightStep inSym workSym act (outSummaryOf M p.last.output) seenIn seenWork)) ∨
  (∃ (w : List T) (cells : List (CellData M)) (p : M.ntm.ComputationPath (M.framedInput w))
      (m : ℕ) (_hm : m < cells.length) (isMove : Bool) (carryIn : Bool) (carryWork : Option Bool),
    cells.map CellData.orig = w ∧ 1 ≤ cells.length ∧ PosValid cells ∧
    (isMove = false → carryIn = false ∧ carryWork = none) ∧
    InLeftInv M cells p.last m isMove carryIn ∧
    WorkLeftInv M cells p.last m isMove carryWork ∧
    u = cellsWithToken cells m
      (if isMove then .scanLeftMove p.last.state (outSummaryOf M p.last.output) carryIn carryWork
       else .scanLeftStep p.last.state (outSummaryOf M p.last.output))) ∨
  (∃ (w : List T) (cells : List (CellData M)) (m : ℕ),
    M.Accepts w ∧ cells.map CellData.orig = w ∧ 1 ≤ cells.length ∧ PosValid cells ∧
    m ≤ cells.length ∧
    u = (w.take m).map Symbol.terminal ++
      (if m < cells.length then cellsWithToken (cells.drop m) 0 .cleanup else []))

/-! ### Sweep preservation lemmas -/

private theorem posValid_set_same_pos {M : LinearBoundedAutomaton T} {cells : List (CellData M)}
    (hpv : PosValid cells) {m : ℕ} (hm : m < cells.length) {d' : CellData M}
    (hpos : d'.pos = cells[m].pos) : PosValid (cells.set m d') := by
  intro i hi
  have hi' : i < cells.length := by rwa [List.length_set] at hi
  rw [List.length_set]
  by_cases him : i = m
  · subst him
    simpa [List.getElem_set_self, hpos] using hpv i hi'
  · simpa [List.getElem_set_ne (Ne.symm him)] using hpv i hi'

private theorem map_orig_set_same {M : LinearBoundedAutomaton T} {cells : List (CellData M)}
    {m : ℕ} (hm : m < cells.length) {d' : CellData M} (horig : d'.orig = cells[m].orig) :
    (cells.set m d').map CellData.orig = cells.map CellData.orig := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  rw [List.getElem_map, List.getElem_map]
  by_cases him : i = m
  · subst him; simp [List.getElem_set_self, horig]
  · simp [List.getElem_set_ne (Ne.symm him)]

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
  have hj₀_len : j₀.val < (cells.set m d').length := by rw [List.length_set]; exact j₀.isLt
  have hpos_j0 : (cells.set m d')[(⟨j₀.val, hj₀_len⟩ : Fin _)].pos = cells[j₀].pos := by
    simp only [Fin.getElem_fin]
    by_cases h : j₀.val = m
    · simp [h, List.getElem_set_self, hd'.2.1]
    · simp [List.getElem_set_ne (Ne.symm h)]
  have horig_j0 : (cells.set m d')[(⟨j₀.val, hj₀_len⟩ : Fin _)].orig = cells[j₀].orig := by
    simp only [Fin.getElem_fin]
    by_cases h : j₀.val = m
    · simp [h, List.getElem_set_self, hd'.1]
    · simp [List.getElem_set_ne (Ne.symm h)]
  refine ⟨⟨j₀.val, hj₀_len⟩, loc₀, hpos_j0.symm ▸ hval, hpos, ?_, ?_, ?_⟩
  · by_cases hlt : j₀.val < m
    · have hse : seenIn = true := by simpa [hlt] using hseen
      rw [hse] at hstep
      simp only [stepInHead, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨-, rfl, -⟩
      simp [show j₀.val ≤ m by omega]
    · by_cases heq : j₀.val = m
      · have hse : seenIn = false := by simpa [hlt] using hseen
        obtain ⟨-, hcells⟩ := hnot (by simp [hlt])
        have hcur : cells[m].inHead = some loc₀ := by
          have := hcells j₀; simp only [↓reduceIte, Fin.getElem_fin, heq] at this; exact this
        rw [hse, hcur] at hstep
        obtain ⟨-, -, rfl, -⟩ := stepInHead_some_false hstep
        simp [heq]
      · have hse : seenIn = false := by simpa [hlt] using hseen
        obtain ⟨-, hcells⟩ := hnot (by simp [hlt])
        have hcur : cells[m].inHead = none := by
          have := hcells ⟨m, hm⟩
          have hne : (⟨m, hm⟩ : Fin cells.length) ≠ j₀ := fun h => heq (congrArg Fin.val h).symm
          simpa [hne] using this
        rw [hse, hcur] at hstep
        simp only [stepInHead, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at hstep
        rcases hstep with ⟨-, rfl, -⟩
        simp [show ¬ j₀.val ≤ m by omega]
  · intro hnot'
    have hgt : m < j₀.val := by simp at hnot'; omega
    have hse : seenIn = false := by simpa [show ¬ j₀.val < m by omega] using hseen
    obtain ⟨-, hcells⟩ := hnot (by simp [show ¬ j₀.val < m by omega])
    have hcur : cells[m].inHead = none := by
      have := hcells ⟨m, hm⟩
      have hne : (⟨m, hm⟩ : Fin cells.length) ≠ j₀ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      simpa [hne] using this
    rw [hse, hcur] at hstep
    simp only [stepInHead, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, -, rfl⟩
    refine ⟨rfl, fun j => ?_⟩
    simp only [Fin.getElem_fin]
    by_cases hjm : j.val = m
    · have hne : j ≠ ⟨j₀.val, hj₀_len⟩ :=
        fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      simp [hjm, List.getElem_set_self, hd'.2.2, hne]
    · rw [List.getElem_set_ne (Ne.symm hjm)]
      have h1 := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
      simpa [Fin.ext_iff] using h1
  · intro hyes'
    have hle : j₀.val ≤ m := by simpa using hyes'
    by_cases hlt : j₀.val < m
    · have hse : seenIn = true := by simpa [hlt] using hseen
      rw [hse] at hstep
      simp only [stepInHead, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, -, rfl⟩
      obtain ⟨hinEq, hmatch⟩ := hyes (by simp [hlt])
      refine ⟨hinEq, ?_⟩
      rw [horig_j0, hpos_j0]
      split at hmatch
      · rename_i loc' heqS
        rw [heqS]
        refine ⟨rfl, fun j => ?_⟩
        simp only [Fin.getElem_fin]
        by_cases hjm : j.val = m
        · simp only [hjm, List.getElem_set_self, hd'.2.2]
          have := hmatch.2 ⟨m, hm⟩
          simpa [Fin.ext_iff, show m ≠ j₀.val by omega, show j.val ≠ j₀.val by omega] using this
        · rw [List.getElem_set_ne (Ne.symm hjm)]
          have := hmatch.2 ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
          simpa [Fin.ext_iff] using this
      · rename_i heqS
        rw [heqS]
        simp only [Bool.false_eq_true, false_and, ↓reduceIte] at hmatch
        have hne_mj : m ≠ j₀.val := by omega
        simp only [hne_mj, and_false, ↓reduceIte]
        obtain ⟨-, hj1, hcells⟩ := hmatch
        refine ⟨trivial, by rw [List.length_set]; exact hj1, fun j => ?_⟩
        simp only [Fin.getElem_fin]
        by_cases hjm : j.val = m
        · simp only [hjm, List.getElem_set_self, hd'.2.2]
          have := hcells ⟨m, hm⟩
          simpa [Fin.ext_iff, hjm] using this
        · rw [List.getElem_set_ne (Ne.symm hjm)]
          have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
          simpa [Fin.ext_iff] using this
      · exact False.elim hmatch
    · have heq : j₀.val = m := by omega
      have hse : seenIn = false := by simpa [hlt] using hseen
      obtain ⟨-, hcells⟩ := hnot (by simp [hlt])
      have hcur : cells[m].inHead = some loc₀ := by
        have := hcells j₀; simp only [↓reduceIte, Fin.getElem_fin, heq] at this; exact this
      rw [hse, hcur] at hstep
      have horigEq : cells[j₀].orig = cells[m].orig := by simp only [Fin.getElem_fin, heq]
      have hposEq : cells[j₀].pos = cells[m].pos := by simp only [Fin.getElem_fin, heq]
      have hsym_eq : inHeadSymbol M cells[m].orig loc₀ = c.inputSymbol := by
        rw [← horigEq]
        exact inHeadSymbol_eq_inputSymbol hrep.1 hrep.2 hval hpos
      obtain ⟨-, hsymCond, rfl, hres⟩ := stepInHead_some_false hstep
      have hinEq : inSym = c.inputSymbol := hsymCond.symm.trans hsym_eq
      refine ⟨hinEq, ?_⟩
      rw [horig_j0, hpos_j0]
      have hstep' : stepInHead M cells[j₀].orig cells[j₀].pos c.inputSymbol move false (some loc₀) =
          some (inHead', true, carryIn') := by
        rw [horigEq, hposEq, ← hinEq]
        exact hstep
      rw [hstep']
      rcases hres with ⟨loc', rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨rfl, fun j => ?_⟩
        simp only [Fin.getElem_fin]
        by_cases hjm : j.val = m
        · have hjEq : j = ⟨j₀.val, hj₀_len⟩ := Fin.ext (by dsimp only; omega)
          simp only [hjm, List.getElem_set_self]
          simp [hjEq, hd'.2.2]
        · have hne : j ≠ ⟨j₀.val, hj₀_len⟩ := fun h => hjm (by
            have := congrArg Fin.val h; dsimp only at this; omega)
          rw [List.getElem_set_ne (Ne.symm hjm)]
          have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
          simpa [Fin.ext_iff, show j.val ≠ j₀.val by omega] using this
      · simp only [heq, and_self, ↓reduceIte]
        refine ⟨trivial, fun j => ?_⟩
        simp only [Fin.getElem_fin]
        by_cases hjm : j.val = m
        · simp [hjm, List.getElem_set_self, hd'.2.2]
        · rw [List.getElem_set_ne (Ne.symm hjm)]
          have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
          simpa [Fin.ext_iff, show j.val ≠ j₀.val by omega] using this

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
  have hj₀_len : j₀.val < (cells.set (m + 1) d₂').length := by rw [List.length_set]; exact j₀.isLt
  have hpos_j0 : (cells.set (m + 1) d₂')[(⟨j₀.val, hj₀_len⟩ : Fin _)].pos = cells[j₀].pos := by
    simp only [Fin.getElem_fin]
    by_cases h : j₀.val = m + 1
    · simp [h, List.getElem_set_self, hd2.2]
    · simp [List.getElem_set_ne (Ne.symm h)]
  have horig_j0 : (cells.set (m + 1) d₂')[(⟨j₀.val, hj₀_len⟩ : Fin _)].orig = cells[j₀].orig := by
    simp only [Fin.getElem_fin]
    by_cases h : j₀.val = m + 1
    · simp [h, List.getElem_set_self, hd2.1]
    · simp [List.getElem_set_ne (Ne.symm h)]
  have heqPass : decide (j₀.val < m + 1) = decide (j₀.val ≤ m) := by simp
  refine ⟨⟨j₀.val, hj₀_len⟩, loc₀, hpos_j0.symm ▸ hval, hpos,
    by simpa [heqPass] using hseen, ?_, ?_⟩
  · intro hnot'
    rw [heqPass] at hnot'
    obtain ⟨hcarry, hcells⟩ := hnot hnot'
    rw [hcarry] at hdep
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdep
    refine ⟨rfl, fun j => ?_⟩
    simp only [Fin.getElem_fin]
    by_cases hjm : j.val = m + 1
    · simp only [hjm, List.getElem_set_self, ← hdep]
      have := hcells ⟨m + 1, hm1⟩
      simpa [Fin.ext_iff, hjm] using this
    · rw [List.getElem_set_ne (Ne.symm hjm)]
      have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
      simpa [Fin.ext_iff] using this
  · intro hyes'
    rw [heqPass] at hyes'
    obtain ⟨hinEq, hmatch⟩ := hyes hyes'
    refine ⟨hinEq, ?_⟩
    rw [horig_j0, hpos_j0]
    split at hmatch
    · rename_i loc' heqS
      rw [heqS]
      obtain ⟨hcarry, hcells⟩ := hmatch
      rw [hcarry] at hdep
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdep
      refine ⟨rfl, fun j => ?_⟩
      simp only [Fin.getElem_fin]
      by_cases hjm : j.val = m + 1
      · simp only [hjm, List.getElem_set_self, ← hdep]
        have := hcells ⟨m + 1, hm1⟩
        simpa [Fin.ext_iff, hjm] using this
      · rw [List.getElem_set_ne (Ne.symm hjm)]
        have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
        simpa [Fin.ext_iff] using this
    · rename_i heqS
      rw [heqS]
      simp only [Bool.false_eq_true, false_and, ↓reduceIte]
      by_cases hmj : m = j₀.val
      · simp only [hmj, and_self, ↓reduceIte] at hmatch
        obtain ⟨hcarry, hcells⟩ := hmatch
        have hnone : cells[m + 1].inHead = none := hcells ⟨m + 1, hm1⟩
        rw [hcarry, hnone] at hdep
        simp only [↓reduceIte, Option.some.injEq] at hdep
        refine ⟨trivial, by rw [List.length_set]; omega, fun j => ?_⟩
        simp only [Fin.getElem_fin]
        by_cases hjm : j.val = m + 1
        · have hjEq : j = ⟨j₀.val + 1, by rw [List.length_set]; omega⟩ :=
            Fin.ext (by dsimp only; omega)
          simp only [hjm, List.getElem_set_self]
          simp [hjEq, ← hdep]
        · have hne : j ≠ ⟨j₀.val + 1, by rw [List.length_set]; omega⟩ := fun h => hjm (by
            have := congrArg Fin.val h; dsimp only at this; omega)
          have h1 := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
          simp only [Fin.getElem_fin] at h1
          rw [List.getElem_set_ne (Ne.symm hjm), h1]
          simp [hne]
      · simp only [hmj, and_false, ↓reduceIte] at hmatch
        obtain ⟨hcarry, hj1, hcells⟩ := hmatch
        rw [hcarry] at hdep
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdep
        refine ⟨trivial, by rw [List.length_set]; exact hj1, fun j => ?_⟩
        simp only [Fin.getElem_fin]
        by_cases hjm : j.val = m + 1
        · simp only [hjm, List.getElem_set_self, ← hdep]
          have := hcells ⟨m + 1, hm1⟩
          simpa [Fin.ext_iff, hjm] using this
        · rw [List.getElem_set_ne (Ne.symm hjm)]
          have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
          simpa [Fin.ext_iff] using this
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
  have hj₁_len : j₁.val < (cells.set m d').length := by rw [List.length_set]; exact j₁.isLt
  have hpos_j1 : (cells.set m d')[(⟨j₁.val, hj₁_len⟩ : Fin _)].pos = cells[j₁].pos := by
    simp only [Fin.getElem_fin]
    by_cases h : j₁.val = m
    · simp [h, List.getElem_set_self, hd'.1]
    · simp [List.getElem_set_ne (Ne.symm h)]
  refine ⟨⟨j₁.val, hj₁_len⟩, neg₁, r₁, hpos, ?_, ?_, ?_⟩
  · by_cases hlt : j₁.val < m
    · have hse : seenWork = true := by simpa [hlt] using hseen
      rw [hse] at hstep
      simp only [stepWorkHead, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨-, -, rfl, -⟩
      simp [show j₁.val ≤ m by omega]
    · by_cases heq : j₁.val = m
      · have hse : seenWork = false := by simpa [hlt] using hseen
        obtain ⟨-, -, hcells⟩ := hnot (by simp [hlt])
        have hcur : cells[m].workHead = some (.atSlot neg₁ r₁) := by
          have := hcells j₁; simp only [↓reduceIte, Fin.getElem_fin, heq] at this; exact this
        rw [hse, hcur] at hstep
        obtain ⟨-, -, rfl, -⟩ := stepWorkHead_some_false hstep
        simp [heq]
      · have hse : seenWork = false := by simpa [hlt] using hseen
        obtain ⟨-, -, hcells⟩ := hnot (by simp [hlt])
        have hcur : cells[m].workHead = none := by
          have := hcells ⟨m, hm⟩
          have hne : (⟨m, hm⟩ : Fin cells.length) ≠ j₁ := fun h => heq (congrArg Fin.val h).symm
          simpa [hne] using this
        rw [hse, hcur] at hstep
        simp only [stepWorkHead, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at hstep
        rcases hstep with ⟨-, -, rfl, -⟩
        simp [show ¬ j₁.val ≤ m by omega]
  · intro hnot'
    have hgt : m < j₁.val := by simp at hnot'; omega
    have hse : seenWork = false := by simpa [show ¬ j₁.val < m by omega] using hseen
    obtain ⟨-, htracks, hcells⟩ := hnot (by simp [show ¬ j₁.val < m by omega])
    have hcur : cells[m].workHead = none := by
      have := hcells ⟨m, hm⟩
      have hne : (⟨m, hm⟩ : Fin cells.length) ≠ j₁ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      simpa [hne] using this
    rw [hse, hcur] at hstep
    simp only [stepWorkHead, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, rfl, -, rfl⟩
    refine ⟨rfl, fun j hj neg r => ?_, fun j => ?_⟩
    · have hj' : j < cells.length := by rwa [List.length_set] at hj
      by_cases hjm : j = m
      · subst j; simp [List.getElem_set_self, hd'.2.1, htracks m hm]
      · rw [List.getElem_set_ne (Ne.symm hjm)]; exact htracks j hj' neg r
    · simp only [Fin.getElem_fin]
      by_cases hjm : j.val = m
      · have hne : j ≠ ⟨j₁.val, hj₁_len⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp [hjm, List.getElem_set_self, hd'.2.2, hne]
      · rw [List.getElem_set_ne (Ne.symm hjm)]
        have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
        simpa [Fin.ext_iff] using this
  · intro hyes'
    have hle : j₁.val ≤ m := by simpa using hyes'
    by_cases hlt : j₁.val < m
    · have hse : seenWork = true := by simpa [hlt] using hseen
      rw [hse] at hstep
      simp only [stepWorkHead, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl, -, rfl⟩
      obtain ⟨hwsEq, htracks, hmatch⟩ := hyes (by simp [hlt])
      refine ⟨hwsEq, fun j hj neg r => ?_, ?_⟩
      · have hj' : j < cells.length := by rwa [List.length_set] at hj
        by_cases hjm : j = m
        · subst j; simp [List.getElem_set_self, hd'.2.1, htracks m hm]
        · rw [List.getElem_set_ne (Ne.symm hjm)]; exact htracks j hj' neg r
      · rw [hpos_j1]
        split at hmatch
        · rename_i tr loc' heqS
          rw [heqS]
          refine ⟨rfl, fun j => ?_⟩
          simp only [Fin.getElem_fin]
          by_cases hjm : j.val = m
          · simp only [hjm, List.getElem_set_self, hd'.2.2]
            have := hmatch.2 ⟨m, hm⟩
            simpa [Fin.ext_iff, show m ≠ j₁.val by omega, show j.val ≠ j₁.val by omega] using this
          · rw [List.getElem_set_ne (Ne.symm hjm)]
            have := hmatch.2 ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
            simpa [Fin.ext_iff] using this
        · rename_i tr neg' heqS
          rw [heqS]
          simp only [Bool.false_eq_true, false_and, ↓reduceIte] at hmatch
          have hne_mj : m ≠ j₁.val := by omega
          simp only [hne_mj, and_false, ↓reduceIte]
          obtain ⟨-, hj2, hcells⟩ := hmatch
          refine ⟨trivial, by rw [List.length_set]; exact hj2, fun j => ?_⟩
          simp only [Fin.getElem_fin]
          by_cases hjm : j.val = m
          · simp only [hjm, List.getElem_set_self, hd'.2.2]
            have := hcells ⟨m, hm⟩
            simpa [Fin.ext_iff, hjm] using this
          · rw [List.getElem_set_ne (Ne.symm hjm)]
            have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
            simpa [Fin.ext_iff] using this
        · exact False.elim hmatch
    · have heq : j₁.val = m := by omega
      have hse : seenWork = false := by simpa [hlt] using hseen
      obtain ⟨-, htracks, hcells⟩ := hnot (by simp [hlt])
      have hcur : cells[m].workHead = some (.atSlot neg₁ r₁) := by
        have := hcells j₁; simp only [↓reduceIte, Fin.getElem_fin, heq] at this; exact this
      have htr_eq : cells[m].workTrack =
          fun b s => c.workTapes 0 (slotToInt (blockSize M) j₁.val b s) := by
        funext b s; rw [heq]; exact htracks m hm b s
      rw [hse, hcur, htr_eq] at hstep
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
          · rcases hbs with ⟨rfl, rfl⟩; simp [hpos]
          · have hne : slotToInt (blockSize M) j₁.val b s ≠ c.workTapePos 0 := by
              intro h; rw [← hpos] at h
              obtain ⟨-, hb, hr⟩ := slotToInt_injective h; exact hbs ⟨hb, hr⟩
            simp [hbs, hne]
      refine ⟨hwsEq, fun j hj neg r => ?_, ?_⟩
      · have hj' : j < cells.length := by rwa [List.length_set] at hj
        by_cases hjm : j = m
        · subst j; simp only [List.getElem_set_self, hd'.2.1, ← heq]; exact htrackUpd neg r
        · rw [List.getElem_set_ne (Ne.symm hjm), htracks j hj' neg r]
          cases hw1 : wAct.1 with
          | none => rfl
          | some v =>
            have hne : slotToInt (blockSize M) j neg r ≠ c.workTapePos 0 := by
              intro h; rw [← hpos] at h; obtain ⟨hj', -, -⟩ := slotToInt_injective h; omega
            simp [Function.update_of_ne hne]
      · rw [hpos_j1, hstep']
        rcases hres with ⟨loc', rfl, rfl⟩ | ⟨neg', rfl, rfl⟩
        · refine ⟨rfl, fun j => ?_⟩
          simp only [Fin.getElem_fin]
          by_cases hjm : j.val = m
          · have hjEq : j = ⟨j₁.val, hj₁_len⟩ := Fin.ext (by dsimp only; omega)
            simp only [hjm, List.getElem_set_self]
            simp [hjEq, hd'.2.2]
          · rw [List.getElem_set_ne (Ne.symm hjm)]
            have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
            simpa [Fin.ext_iff, show j.val ≠ j₁.val by omega] using this
        · simp only [heq, and_self, ↓reduceIte]
          refine ⟨trivial, fun j => ?_⟩
          simp only [Fin.getElem_fin]
          by_cases hjm : j.val = m
          · simp [hjm, List.getElem_set_self, hd'.2.2]
          · rw [List.getElem_set_ne (Ne.symm hjm)]
            have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
            simpa [Fin.ext_iff, show j.val ≠ j₁.val by omega] using this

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
  have hj₁_len : j₁.val < (cells.set (m + 1) d₂').length := by rw [List.length_set]; exact j₁.isLt
  have hpos_j1 : (cells.set (m + 1) d₂')[(⟨j₁.val, hj₁_len⟩ : Fin _)].pos = cells[j₁].pos := by
    simp only [Fin.getElem_fin]
    by_cases h : j₁.val = m + 1
    · simp [h, List.getElem_set_self, hd2.1]
    · simp [List.getElem_set_ne (Ne.symm h)]
  have heqPass : decide (j₁.val < m + 1) = decide (j₁.val ≤ m) := by simp
  refine ⟨⟨j₁.val, hj₁_len⟩, neg₁, r₁, hpos, by simpa [heqPass] using hseen, ?_, ?_⟩
  · intro hnot'
    rw [heqPass] at hnot'
    obtain ⟨hcarry, htracks, hcells⟩ := hnot hnot'
    rw [hcarry, depositWorkHead] at hdep
    simp only [Option.some.injEq] at hdep
    refine ⟨rfl, fun j hj neg r => ?_, fun j => ?_⟩
    · have hj' : j < cells.length := by rwa [List.length_set] at hj
      by_cases hjm : j = m + 1
      · subst j; simp [List.getElem_set_self, hd2.2, htracks (m + 1) hm1]
      · rw [List.getElem_set_ne (Ne.symm hjm)]; exact htracks j hj' neg r
    · simp only [Fin.getElem_fin]
      by_cases hjm : j.val = m + 1
      · simp only [hjm, List.getElem_set_self, ← hdep]
        have := hcells ⟨m + 1, hm1⟩
        simpa [Fin.ext_iff, hjm] using this
      · rw [List.getElem_set_ne (Ne.symm hjm)]
        have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
        simpa [Fin.ext_iff] using this
  · intro hyes'
    rw [heqPass] at hyes'
    obtain ⟨hwsEq, htracks, hmatch⟩ := hyes hyes'
    refine ⟨hwsEq, fun j hj neg r => ?_, ?_⟩
    · have hj' : j < cells.length := by rwa [List.length_set] at hj
      by_cases hjm : j = m + 1
      · subst j; simp [List.getElem_set_self, hd2.2, htracks (m + 1) hm1]
      · rw [List.getElem_set_ne (Ne.symm hjm)]; exact htracks j hj' neg r
    · rw [hpos_j1]
      split at hmatch
      · rename_i tr loc' heqS
        rw [heqS]
        obtain ⟨hcarry, hcells⟩ := hmatch
        rw [hcarry, depositWorkHead] at hdep
        simp only [Option.some.injEq] at hdep
        refine ⟨rfl, fun j => ?_⟩
        simp only [Fin.getElem_fin]
        by_cases hjm : j.val = m + 1
        · simp only [hjm, List.getElem_set_self, ← hdep]
          have := hcells ⟨m + 1, hm1⟩
          simpa [Fin.ext_iff, hjm] using this
        · rw [List.getElem_set_ne (Ne.symm hjm)]
          have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
          simpa [Fin.ext_iff] using this
      · rename_i tr neg' heqS
        rw [heqS]
        simp only [Bool.false_eq_true, false_and, ↓reduceIte]
        by_cases hmj : m = j₁.val
        · simp only [hmj, and_self, ↓reduceIte] at hmatch
          obtain ⟨hcarry, hcells⟩ := hmatch
          have hnone : cells[m + 1].workHead = none := hcells ⟨m + 1, hm1⟩
          rw [hcarry] at hdep
          simp only [depositWorkHead, hnone, Option.some.injEq] at hdep
          refine ⟨trivial, by rw [List.length_set]; omega, fun j => ?_⟩
          simp only [Fin.getElem_fin]
          by_cases hjm : j.val = m + 1
          · have hjEq : j = ⟨j₁.val + 1, by rw [List.length_set]; omega⟩ :=
              Fin.ext (by dsimp only; omega)
            simp only [hjm, List.getElem_set_self]
            simp [hjEq, ← hdep]
          · have hne : j ≠ ⟨j₁.val + 1, by rw [List.length_set]; omega⟩ := fun h => hjm (by
              have := congrArg Fin.val h; dsimp only at this; omega)
            have h1 := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
            simp only [Fin.getElem_fin] at h1
            rw [List.getElem_set_ne (Ne.symm hjm), h1]
            simp [hne]
        · simp only [hmj, and_false, ↓reduceIte] at hmatch
          obtain ⟨hcarry, hj2, hcells⟩ := hmatch
          rw [hcarry, depositWorkHead] at hdep
          simp only [Option.some.injEq] at hdep
          refine ⟨trivial, by rw [List.length_set]; exact hj2, fun j => ?_⟩
          simp only [Fin.getElem_fin]
          by_cases hjm : j.val = m + 1
          · simp only [hjm, List.getElem_set_self, ← hdep]
            have := hcells ⟨m + 1, hm1⟩
            simpa [Fin.ext_iff, hjm] using this
          · rw [List.getElem_set_ne (Ne.symm hjm)]
            have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
            simpa [Fin.ext_iff] using this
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
  have hj₀_len : j₀.val < (cells.set m d').length := by rw [List.length_set]; exact j₀.isLt
  have hpos_j0 : ((cells.set m d')[j₀.val]'hj₀_len).pos = cells[j₀].pos := by
    by_cases h : j₀.val = m
    · simp [h, List.getElem_set_self, hd'.1]
    · simp [List.getElem_set_ne (Ne.symm h)]
  refine ⟨⟨j₀.val, hj₀_len⟩, loc₀, hpos_j0.symm ▸ hval, hpos, ?_⟩
  rcases hcase with ⟨-, hcells⟩ | ⟨rfl, hj1, ⟨habs, -⟩ | ⟨hle, -, hcells⟩⟩
  · left
    have hcur : cells[m].inHead ≠ some .leavingLeft := by
      have h1 := hcells ⟨m, hm⟩
      simp only [Fin.getElem_fin] at h1
      rw [h1]
      split_ifs with heq
      · intro h; injection h with hloc; subst hloc; cases hval
      · simp
    have hres : d'.inHead = cells[m].inHead ∧ (scanLeftLocal M cells[m]).2.1 = false := by
      cases h : cells[m].inHead with
      | none => simpa [h] using hd'.2
      | some l =>
        cases l with
        | leavingLeft => exact absurd h hcur
        | leftBlank | leftEnd | onCell | rightEnd | rightBlank => simpa [h] using hd'.2
    refine ⟨hres.2, fun j => ?_⟩
    simp only [Fin.getElem_fin]
    by_cases hjm : j.val = m
    · simp only [hjm, List.getElem_set_self, hres.1]
      have := hcells ⟨m, hm⟩
      simpa [Fin.ext_iff, hjm] using this
    · rw [List.getElem_set_ne (Ne.symm hjm)]
      have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
      simpa [Fin.ext_iff] using this
  · cases habs
  · right
    refine ⟨rfl, by dsimp only; rwa [List.length_set], ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at hle
    by_cases hmeq : m = j₀.val + 1
    · left
      have hcur : cells[m].inHead = some .leavingLeft := by
        have := hcells ⟨m, hm⟩; simpa [Fin.ext_iff, hmeq] using this
      have hres : d'.inHead = none ∧ (scanLeftLocal M cells[m]).2.1 = true := by
        simpa [hcur] using hd'.2
      refine ⟨rfl, hmeq, hres.2, fun j => ?_⟩
      simp only [Fin.getElem_fin]
      by_cases hjm : j.val = m
      · simp [hjm, List.getElem_set_self, hres.1]
      · rw [List.getElem_set_ne (Ne.symm hjm)]
        have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
        simpa [Fin.ext_iff, show j.val ≠ j₀.val + 1 by omega] using this
    · right
      have hcur : cells[m].inHead = none := by
        have := hcells ⟨m, hm⟩; simpa [Fin.ext_iff, hmeq] using this
      have hres : d'.inHead = none ∧ (scanLeftLocal M cells[m]).2.1 = false := by
        simpa [hcur] using hd'.2
      refine ⟨by simp; omega, hres.2, fun j => ?_⟩
      simp only [Fin.getElem_fin]
      by_cases hjm : j.val = m
      · simp [hjm, List.getElem_set_self, hres.1, Fin.ext_iff, show m ≠ j₀.val + 1 by omega]
      · rw [List.getElem_set_ne (Ne.symm hjm)]
        have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
        simpa [Fin.ext_iff] using this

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
  have hj₀_len : j₀.val < (cells.set (m - 1) d₁').length := by rw [List.length_set]; exact j₀.isLt
  have hpos_j0 : ((cells.set (m - 1) d₁')[j₀.val]'hj₀_len).pos = cells[j₀].pos := by
    by_cases h : j₀.val = m - 1
    · simp [h, List.getElem_set_self, hd1]
    · simp [List.getElem_set_ne (Ne.symm h)]
  refine ⟨⟨j₀.val, hj₀_len⟩, loc₀, hpos_j0.symm ▸ hval, hpos, ?_⟩
  rcases hcase with ⟨hcarry, hcells⟩ | ⟨rfl, hj1, ⟨-, hmeq, hcarry, hcells⟩ | ⟨hlt, hcarry, hcells⟩⟩
  · left
    rw [hcarry] at hdep
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdep
    refine ⟨rfl, fun j => ?_⟩
    simp only [Fin.getElem_fin]
    by_cases hjm : j.val = m - 1
    · simp only [hjm, List.getElem_set_self, ← hdep]
      have := hcells ⟨m - 1, by omega⟩
      simpa [Fin.ext_iff, hjm] using this
    · rw [List.getElem_set_ne (Ne.symm hjm)]
      have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
      simpa [Fin.ext_iff] using this
  · left
    have hnone : cells[m - 1].inHead = none := hcells ⟨m - 1, by omega⟩
    rw [hcarry, hnone] at hdep
    simp only [↓reduceIte, Option.some.injEq] at hdep
    refine ⟨rfl, fun j => ?_⟩
    simp only [Fin.getElem_fin]
    by_cases hjm : j.val = m - 1
    · have hjEq : j = ⟨j₀.val, hj₀_len⟩ := Fin.ext (by dsimp only; omega)
      simp only [hjm, List.getElem_set_self]
      simp [hjEq, ← hdep]
    · have hne : j ≠ ⟨j₀.val, hj₀_len⟩ := fun h => hjm (by
        have := congrArg Fin.val h; dsimp only at this; omega)
      have h1 := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
      simp only [Fin.getElem_fin] at h1
      rw [List.getElem_set_ne (Ne.symm hjm), h1]
      simp [hne]
  · right
    rw [hcarry] at hdep
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdep
    simp only [↓reduceIte] at hlt
    refine ⟨rfl, by dsimp only; rwa [List.length_set], Or.inr ⟨by simp; omega, rfl, fun j => ?_⟩⟩
    simp only [Fin.getElem_fin]
    by_cases hjm : j.val = m - 1
    · simp only [hjm, List.getElem_set_self, ← hdep]
      have := hcells ⟨m - 1, by omega⟩
      simpa [Fin.ext_iff, hjm] using this
    · rw [List.getElem_set_ne (Ne.symm hjm)]
      have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
      simpa [Fin.ext_iff] using this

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
  have hj₁_len : j₁.val < (cells.set m d').length := by rw [List.length_set]; exact j₁.isLt
  refine ⟨fun j hj neg r => ?_, ⟨j₁.val, hj₁_len⟩, neg₁, r₁, hpos, ?_⟩
  · have hj' : j < cells.length := by rwa [List.length_set] at hj
    by_cases hjm : j = m
    · subst j; simp [List.getElem_set_self, hd'.1, htracks m hm]
    · rw [List.getElem_set_ne (Ne.symm hjm)]; exact htracks j hj' neg r
  · rcases hcase with ⟨-, hcells⟩ | ⟨hr1, hj1, ⟨habs, -⟩ | ⟨hle, -, hcells⟩⟩
    · left
      have hcur : ∀ neg, cells[m].workHead ≠ some (.leavingLeft neg) := by
        intro neg
        have h1 := hcells ⟨m, hm⟩
        simp only [Fin.getElem_fin] at h1
        rw [h1]; split_ifs <;> simp
      have hres : d'.workHead = cells[m].workHead ∧ (scanLeftLocal M cells[m]).2.2 = none := by
        cases h : cells[m].workHead with
        | none => simpa [h] using hd'.2
        | some l =>
          cases l with
          | atSlot _ _ => simpa [h] using hd'.2
          | leavingLeft neg => exact absurd h (hcur neg)
      refine ⟨hres.2, fun j => ?_⟩
      simp only [Fin.getElem_fin]
      by_cases hjm : j.val = m
      · simp only [hjm, List.getElem_set_self, hres.1]
        have := hcells ⟨m, hm⟩; simpa [Fin.ext_iff, hjm] using this
      · rw [List.getElem_set_ne (Ne.symm hjm)]
        have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
        simpa [Fin.ext_iff] using this
    · cases habs
    · right
      refine ⟨hr1, by dsimp only; rwa [List.length_set], ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hle
      by_cases hmeq : m = j₁.val + 1
      · left
        have hcur : cells[m].workHead = some (.leavingLeft neg₁) := by
          have := hcells ⟨m, hm⟩; simpa [Fin.ext_iff, hmeq] using this
        have hres : d'.workHead = none ∧ (scanLeftLocal M cells[m]).2.2 = some neg₁ := by
          simpa [hcur] using hd'.2
        refine ⟨rfl, hmeq, hres.2, fun j => ?_⟩
        simp only [Fin.getElem_fin]
        by_cases hjm : j.val = m
        · simp [hjm, List.getElem_set_self, hres.1]
        · rw [List.getElem_set_ne (Ne.symm hjm)]
          have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
          simpa [Fin.ext_iff, show j.val ≠ j₁.val + 1 by omega] using this
      · right
        have hcur : cells[m].workHead = none := by
          have := hcells ⟨m, hm⟩; simpa [Fin.ext_iff, hmeq] using this
        have hres : d'.workHead = none ∧ (scanLeftLocal M cells[m]).2.2 = none := by
          simpa [hcur] using hd'.2
        refine ⟨by simp; omega, hres.2, fun j => ?_⟩
        simp only [Fin.getElem_fin]
        by_cases hjm : j.val = m
        · simp [hjm, List.getElem_set_self, hres.1, Fin.ext_iff, show m ≠ j₁.val + 1 by omega]
        · rw [List.getElem_set_ne (Ne.symm hjm)]
          have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
          simpa [Fin.ext_iff] using this

private theorem workLeftInv_move {M : LinearBoundedAutomaton T} {w : List T}
    {cells : List (CellData M)} {c' : Cfg 1 M.Symbol M.State (M.framedInput w)}
    {m : ℕ} (hm0 : 0 < m) (hm : m < cells.length) {carryWork : Option Bool} {d₁' : CellData M}
    (hinv : WorkLeftInv M cells c' m true carryWork)
    (hdep : depositWorkHead M carryWork ⟨blockSize M - 1, by unfold blockSize; omega⟩
      cells[m - 1].workHead = some d₁'.workHead)
    (hd1 : d₁'.workTrack = cells[m - 1].workTrack) :
    WorkLeftInv M (cells.set (m - 1) d₁') c' (m - 1) false none := by
  obtain ⟨htracks, j₁, neg₁, r₁, hpos, hcase⟩ := hinv
  have hj₁_len : j₁.val < (cells.set (m - 1) d₁').length := by rw [List.length_set]; exact j₁.isLt
  refine ⟨fun j hj neg r => ?_, ⟨j₁.val, hj₁_len⟩, neg₁, r₁, hpos, ?_⟩
  · have hj' : j < cells.length := by rwa [List.length_set] at hj
    by_cases hjm : j = m - 1
    · subst j; simp [List.getElem_set_self, hd1, htracks (m - 1) hj']
    · rw [List.getElem_set_ne (Ne.symm hjm)]; exact htracks j hj' neg r
  · rcases hcase with
        ⟨hcarry, hcells⟩ | ⟨hr1, hj1, ⟨-, hmeq, hcarry, hcells⟩ | ⟨hlt, hcarry, hcells⟩⟩
    · left
      rw [hcarry, depositWorkHead] at hdep
      simp only [Option.some.injEq] at hdep
      refine ⟨rfl, fun j => ?_⟩
      simp only [Fin.getElem_fin]
      by_cases hjm : j.val = m - 1
      · simp only [hjm, List.getElem_set_self, ← hdep]
        have := hcells ⟨m - 1, by omega⟩; simpa [Fin.ext_iff, hjm] using this
      · rw [List.getElem_set_ne (Ne.symm hjm)]
        have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
        simpa [Fin.ext_iff] using this
    · left
      have hnone : cells[m - 1].workHead = none := hcells ⟨m - 1, by omega⟩
      rw [hcarry] at hdep
      simp only [depositWorkHead, hnone, Option.some.injEq] at hdep
      refine ⟨rfl, fun j => ?_⟩
      simp only [Fin.getElem_fin]
      by_cases hjm : j.val = m - 1
      · have hjEq : j = ⟨j₁.val, hj₁_len⟩ := Fin.ext (by dsimp only; omega)
        have hrEq : r₁ = ⟨blockSize M - 1, by unfold blockSize; omega⟩ := Fin.ext hr1
        simp only [hjm, List.getElem_set_self]
        simp [hjEq, hrEq, ← hdep]
      · have hne : j ≠ ⟨j₁.val, hj₁_len⟩ := fun h => hjm (by
          have := congrArg Fin.val h; dsimp only at this; omega)
        have h1 := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
        simp only [Fin.getElem_fin] at h1
        rw [List.getElem_set_ne (Ne.symm hjm), h1]
        simp [hne]
    · right
      rw [hcarry, depositWorkHead] at hdep
      simp only [Option.some.injEq] at hdep
      simp only [↓reduceIte] at hlt
      refine ⟨hr1, by dsimp only; rwa [List.length_set], Or.inr ⟨by simp; omega, rfl, fun j => ?_⟩⟩
      simp only [Fin.getElem_fin]
      by_cases hjm : j.val = m - 1
      · simp only [hjm, List.getElem_set_self, ← hdep]
        have := hcells ⟨m - 1, by omega⟩; simpa [Fin.ext_iff, hjm] using this
      · rw [List.getElem_set_ne (Ne.symm hjm)]
        have := hcells ⟨j.val, by simpa only [List.length_set] using j.isLt⟩
        simpa [Fin.ext_iff] using this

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

private theorem lbaInv_step {M : LinearBoundedAutomaton T} {u v : List (Symbol T (LbaNT T M))}
    (hinv : LbaInv M u) (hstep : (lbaGrammar M).Produces u v) : LbaInv M v := by
  obtain ⟨p, d, s, hd, heq, rfl⟩ := hstep
  rw [mem_lbaGrammar_rules] at hd
  rcases hinv with rfl | ⟨rfl, _⟩ | ⟨mid, b, rfl⟩ |
      ⟨w, cells, path, q, hq, hrep, rfl⟩ |
      ⟨w, cells, path, q, inSym, workSym, act, m, hm, isMove, seenIn, seenWork, carryIn, carryWork,
        hq, htr, horig, hne, hpv, hcarry0, hinR, hworkR, rfl⟩ |
      ⟨w, cells, path, m, hm, isMove, carryIn, carryWork,
        horig, hne, hpv, hcarry0, hinL, hworkL, rfl⟩ |
      ⟨w, cells, m, hacc, horig, hne, hpv, hmle, rfl⟩
  · -- Shape 1: `[start]`
    cases hd with
    | eps hacc =>
      have hlen := congrArg List.length heq; simp at hlen
      have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
      have hs : s = [] := List.length_eq_zero_iff.mp (by omega)
      subst hp hs; exact Or.inr (Or.inl ⟨rfl, hacc⟩)
    | genSingle a =>
      have hlen := congrArg List.length heq; simp at hlen
      have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
      have hs : s = [] := List.length_eq_zero_iff.mp (by omega)
      subst hp hs
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨[a], initCells M [a],
        ⟨RelSeries.singleton _ _, rfl⟩, M.ntm.q₀, rfl, tapeRep_initCells M (by simp), ?_⟩)))
      simp [initCells, cellsWithToken, outSummaryOf_nil]
    | genRight b =>
      have hlen := congrArg List.length heq; simp at hlen
      have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
      have hs : s = [] := List.length_eq_zero_iff.mp (by omega)
      subst hp hs
      exact Or.inr (Or.inr (Or.inl ⟨[], b, rfl⟩))
    | genMid _ | genLeft _ =>
      have h1 : (Symbol.nonterminal LbaNT.gen : Symbol T (LbaNT T M)) ∈
          ([Symbol.nonterminal LbaNT.start] : List (Symbol T (LbaNT T M))) := by
        rw [heq]; simp
      simp at h1
    | _ =>
      have h1 : ∃ (t : Option (Token M)) (d0 : CellData M),
          (Symbol.nonterminal (LbaNT.cell t d0) : Symbol T (LbaNT T M)) ∈
            ([Symbol.nonterminal LbaNT.start] : List (Symbol T (LbaNT T M))) := by
        rw [heq]
        exact ⟨_, _, List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)⟩
      simp at h1
  · -- Shape 2: `[]`
    exact absurd ⟨p, d, s, mem_lbaGrammar_rules.mpr hd, heq, rfl⟩
      ((lbaGrammar M).not_produces_nil _)
  · -- Shape 3: generating `.gen :: mid ++ [right]`
    have hnoTok : ∀ (tok : Token M) (d0 : CellData M),
        (Symbol.nonterminal (LbaNT.cell (some tok) d0) : Symbol T (LbaNT T M)) ∉
          (.nonterminal .gen ::
            (mid.map (fun c => .nonterminal (.cell none (blankCell M c .mid))) ++
              [.nonterminal (.cell none (blankCell M b .right))]) :
            List (Symbol T (LbaNT T M))) := by
      intro tok d0; simp
    have hnoStart : (Symbol.nonterminal LbaNT.start : Symbol T (LbaNT T M)) ∉
        (.nonterminal .gen ::
          (mid.map (fun c => .nonterminal (.cell none (blankCell M c .mid))) ++
            [.nonterminal (.cell none (blankCell M b .right))]) :
          List (Symbol T (LbaNT T M))) := by simp
    have hgenOnly : p ++ [.nonterminal .gen] ++ s =
        .nonterminal .gen ::
          (mid.map (fun c => .nonterminal (.cell none (blankCell M c .mid))) ++
            [.nonterminal (.cell none (blankCell M b .right))]) →
        p = [] ∧ s = mid.map (fun c => .nonterminal (.cell none (blankCell M c .mid))) ++
          [.nonterminal (.cell none (blankCell M b .right))] := by
      intro h
      cases p with
      | nil => simpa using h
      | cons x xs =>
        simp only [List.cons_append, List.cons.injEq] at h
        have hmem : (Symbol.nonterminal LbaNT.gen : Symbol T (LbaNT T M)) ∈
            (mid.map (fun c => .nonterminal (.cell none (blankCell M c .mid))) ++
              [.nonterminal (.cell none (blankCell M b .right))] :
              List (Symbol T (LbaNT T M))) := by
          rw [← h.2]; simp
        simp at hmem
    cases hd with
    | genMid a =>
      obtain ⟨rfl, rfl⟩ := hgenOnly heq.symm
      exact Or.inr (Or.inr (Or.inl ⟨a :: mid, b, by simp⟩))
    | genLeft a =>
      obtain ⟨rfl, rfl⟩ := hgenOnly heq.symm
      set w := a :: (mid ++ [b])
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨w, initCells M w, ⟨RelSeries.singleton _ _, rfl⟩,
        M.ntm.q₀, rfl, tapeRep_initCells M (by simp [w]), ?_⟩)))
      apply List.ext_getElem
      · simp [w, initCells, cellsWithToken]
      · intro i hi1 hi2
        simp only [w, initCells, cellsWithToken, List.getElem_map, List.getElem_zipIdx,
          Nat.zero_add, List.nil_append, List.cons_append]
        cases i with
        | zero =>
          simp [List.length_cons, List.length_append, outSummaryOf_nil]
        | succ i' =>
          by_cases hlast : i' = mid.length
          · subst hlast
            rw [List.getElem_cons_succ, List.getElem_append_right (by simp)]
            simp [List.getElem_cons_succ, List.getElem_append_right]
          · have hi' : i' < mid.length := by simp at hi1; omega
            rw [List.getElem_cons_succ, List.getElem_append_left (by simp; omega)]
            simp [List.getElem_cons_succ, List.getElem_append_left, hi', hlast]
    | eps _ | genSingle _ | genRight _ =>
      exact absurd (by rw [heq]; simp) hnoStart
    | leftMove _ _ _ _ _ _ _ _ _ =>
      exact absurd (by
        rw [heq]
        exact List.mem_append_left _
          (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))) (hnoTok _ _)
    | startStep _ _ _ _ _ _ _ _ | rightLocal _ _ _ _ _ _ _ _ _ _ _ _ _
    | rightMove _ _ _ _ _ _ _ _ _ _ _ _ _ | turnLeft _ _ _ _ _ _
    | leftLocal _ _ _ _ _ _ _
    | finishContinue _ _ _ _ | finishAccept _ _ | cleanupStep _ _ _ | cleanupEnd _ _ =>
      exact absurd (by
        rw [heq]
        exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)) (hnoTok _ _)
  · -- Shape 4: idle at index 0
    have h0 : 0 < cells.length := hrep.nonempty
    cases hd with
    | startStep q' out' inSym workSym act d0 htr hL =>
      obtain ⟨hp0, htok, hd0, hrep_eq⟩ := cellsWithToken_match_one h0 heq
      injection htok with hq' hout'
      subst hq' hout' hd0
      have hsetSelf : cells.set 0 cells[0] = cells := List.set_getElem_self h0
      rw [hrep_eq (.scanRightStep inSym workSym act (outSummaryOf M path.last.output) false false)
        cells[0], hsetSelf]
      obtain ⟨j₀, loc₀, hval₀, hpos₀, hcells₀⟩ := hrep.inHead
      obtain ⟨j₁, neg₁, r₁, hpos₁, hcells₁⟩ := hrep.workHead
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, cells, path, q', inSym, workSym, act,
        0, h0, false, false, false, false, none, hq, htr, hrep.orig, hrep.nonempty, hrep.posValid,
        fun _ => ⟨rfl, rfl⟩,
        ⟨j₀, loc₀, hval₀, hpos₀, by simp, fun _ => ⟨rfl, hcells₀⟩, fun h => by simp at h⟩,
        ⟨j₁, neg₁, r₁, hpos₁, by simp,
          fun _ => ⟨rfl, hrep.workCells, hcells₁⟩, fun h => by simp at h⟩,
        rfl⟩))))
    | eps _ | genSingle _ | genRight _ =>
      exact absurd (by rw [heq]; simp) (cellsWithToken_no_start_gen cells 0 _).1
    | genMid _ | genLeft _ =>
      exact absurd (by rw [heq]; simp) (cellsWithToken_no_start_gen cells 0 _).2
    | rightLocal _ _ _ _ _ _ _ _ _ _ _ _ _ | turnLeft _ _ _ _ _ _
    | leftLocal _ _ _ _ _ _ _ | finishContinue _ _ _ _ | finishAccept _ _ | cleanupEnd _ _ =>
      obtain ⟨-, htok, -, -⟩ := cellsWithToken_match_one h0 heq; cases htok
    | rightMove _ _ _ _ _ _ _ _ _ _ _ _ _ | cleanupStep _ _ _ =>
      obtain ⟨-, -, htok, -, -, -⟩ := cellsWithToken_match_right h0 heq; cases htok
    | leftMove _ _ _ _ _ _ _ _ _ =>
      obtain ⟨-, -, htok, -, -, -⟩ := cellsWithToken_match_left h0 heq; cases htok
  · -- Shape 5: scanRight (isMove = false or true)
    cases isMove
    · simp only [Bool.false_eq_true, ↓reduceIte] at heq
      cases hd with
      | rightLocal inSym' workSym' act' out' seenIn' seenWork' d0 d' seenIn2 seenWork2 carryIn2
          carryWork2 hupd =>
        obtain ⟨rfl, rfl⟩ := hcarry0 rfl
        obtain ⟨-, htok, hd0, hrep_eq⟩ := cellsWithToken_match_one hm heq
        injection htok with h1 h2 h3 h4 h5 h6
        subst h1 h2 h3 h4 h5 h6 hd0
        -- Split `scanRightLocal` into `stepInHead` and `stepWorkHead`:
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
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, cells.set m d', path, q, inSym', workSym',
          act', m, by rw [List.length_set]; exact hm, true, si', sw', ci', cw', hq, htr,
          (map_orig_set_same hm (by rw [← hdEq])).trans horig, by rw [List.length_set]; exact hne,
          posValid_set_same_pos hpv hm (by rw [← hdEq]), fun h => Bool.noConfusion h,
          hinR', hworkR', rfl⟩))))
      | eps _ | genSingle _ | genRight _ =>
        exact absurd (by rw [heq]; simp) (cellsWithToken_no_start_gen cells m _).1
      | genMid _ | genLeft _ =>
        exact absurd (by rw [heq]; simp) (cellsWithToken_no_start_gen cells m _).2
      | startStep _ _ _ _ _ _ _ _ | turnLeft _ _ _ _ _ _
      | leftLocal _ _ _ _ _ _ _ | finishContinue _ _ _ _ | finishAccept _ _ | cleanupEnd _ _ =>
        obtain ⟨-, htok, -, -⟩ := cellsWithToken_match_one hm heq; cases htok
      | rightMove _ _ _ _ _ _ _ _ _ _ _ _ _ | cleanupStep _ _ _ =>
        obtain ⟨-, -, htok, -, -, -⟩ := cellsWithToken_match_right hm heq; cases htok
      | leftMove _ _ _ _ _ _ _ _ _ =>
        obtain ⟨-, -, htok, -, -, -⟩ := cellsWithToken_match_left hm heq; cases htok
    · simp only [↓reduceIte] at heq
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
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, cells.set (m + 1) d₂', path, q, inSym',
          workSym', act', m + 1, by rw [List.length_set]; exact hm1, false, seenIn', seenWork',
          false, none, hq, htr, (map_orig_set_same hm1 (by rw [← hd2Eq])).trans horig,
          by rw [List.length_set]; exact hne, posValid_set_same_pos hpv hm1 (by rw [← hd2Eq]),
          fun _ => ⟨rfl, rfl⟩, hinR', hworkR', rfl⟩))))
      | turnLeft inSym' workSym' act' out' d0 hR =>
        obtain ⟨-, htok, hd0, hrep_eq⟩ := cellsWithToken_match_one hm heq
        injection htok with h1 h2 h3 h4 h5 h6 h7 h8
        subst h1 h2 h3 h4 h5 h6 h7 h8 hd0
        have hmEnd : m = cells.length - 1 := by
          have := (hpv m hm).2; rw [hR] at this; have := of_decide_eq_true this.symm; omega
        subst hmEnd
        obtain ⟨hinEq, hinL'⟩ := turnLeft_inLeftInv ⟨horig, hne, hpv⟩ hinR
        obtain ⟨hwsEq, hworkL'⟩ := turnLeft_workLeftInv ⟨hne, hpv⟩ hworkR
        have hstepM : M.ntm.Step path.last (act'.apply path.last) := by
          simp only [MultiTapeNTM.Step, hq]
          refine ⟨act', ?_, rfl⟩
          rw [hinEq] at htr
          have hfun : (fun _ : Fin 1 => workSym') = path.last.workTapeSymbols := by
            funext i; fin_cases i; exact hwsEq
          rwa [hfun] at htr
        let path' : M.ntm.ComputationPath (M.framedInput w) :=
          ⟨path.toRunPath.snoc _ hstepM, by simpa using path.head_eq⟩
        have hlast : path'.last = act'.apply path.last :=
          RelSeries.last_snoc path.toRunPath _ hstepM
        have houtEq : outAppend M (outSummaryOf M path.last.output) act'.output =
            outSummaryOf M path'.last.output := by
          rw [hlast, Action.apply_output, outSummaryOf_append]
        have hsetSelf : cells.set (cells.length - 1) cells[cells.length - 1] = cells :=
          List.set_getElem_self hm
        rw [hrep_eq _ cells[cells.length - 1], hsetSelf, houtEq]
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, cells, path', cells.length - 1,
          hm, false, false, none, horig, hne, hpv, fun _ => ⟨rfl, rfl⟩,
          hlast.symm ▸ hinL', hlast.symm ▸ hworkL', by rw [hlast]; rfl⟩)))))
      | eps _ | genSingle _ | genRight _ =>
        exact absurd (by rw [heq]; simp) (cellsWithToken_no_start_gen cells m _).1
      | genMid _ | genLeft _ =>
        exact absurd (by rw [heq]; simp) (cellsWithToken_no_start_gen cells m _).2
      | startStep _ _ _ _ _ _ _ _ | rightLocal _ _ _ _ _ _ _ _ _ _ _ _ _
      | leftLocal _ _ _ _ _ _ _ | finishContinue _ _ _ _ | finishAccept _ _ | cleanupEnd _ _ =>
        obtain ⟨-, htok, -, -⟩ := cellsWithToken_match_one hm heq; cases htok
      | cleanupStep _ _ _ =>
        obtain ⟨-, -, htok, -, -, -⟩ := cellsWithToken_match_right hm heq; cases htok
      | leftMove _ _ _ _ _ _ _ _ _ =>
        obtain ⟨-, -, htok, -, -, -⟩ := cellsWithToken_match_left hm heq; cases htok
  · -- Shape 6: scanLeft (isMove = false or true)
    cases isMove
    · simp only [Bool.false_eq_true, ↓reduceIte] at heq
      cases hd with
      | leftLocal q' out' d0 d' ci' cw' hupd =>
        obtain ⟨rfl, rfl⟩ := hcarry0 rfl
        obtain ⟨-, htok, hd0, hrep_eq⟩ := cellsWithToken_match_one hm heq
        injection htok with h1 h2
        subst h1 h2 hd0
        have hci : ci' = (scanLeftLocal M cells[m]).2.1 := by rw [hupd]
        have hcw : cw' = (scanLeftLocal M cells[m]).2.2 := by rw [hupd]
        have hd'Eq : d' = (scanLeftLocal M cells[m]).1 := by rw [hupd]
        have hinL' := inLeftInv_local (d' := d') hm hinL ⟨by rw [hd'Eq]; rfl, by
          rw [hd'Eq]; unfold scanLeftLocal; cases cells[m].inHead <;> simp⟩
        have hworkL' := workLeftInv_local (d' := d') hm hworkL ⟨by rw [hd'Eq]; rfl, by
          rw [hd'Eq]; unfold scanLeftLocal; cases cells[m].workHead <;> simp⟩
        rw [hrep_eq _ d', hci, hcw]
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, cells.set m d', path, m,
          by rw [List.length_set]; exact hm, true, (scanLeftLocal M cells[m]).2.1,
          (scanLeftLocal M cells[m]).2.2,
          (map_orig_set_same hm (by rw [hd'Eq]; rfl)).trans horig,
          by rw [List.length_set]; exact hne,
          posValid_set_same_pos hpv hm (by rw [hd'Eq]; rfl), fun h => Bool.noConfusion h,
          hinL', hworkL', rfl⟩)))))
      | eps _ | genSingle _ | genRight _ =>
        exact absurd (by rw [heq]; simp) (cellsWithToken_no_start_gen cells m _).1
      | genMid _ | genLeft _ =>
        exact absurd (by rw [heq]; simp) (cellsWithToken_no_start_gen cells m _).2
      | startStep _ _ _ _ _ _ _ _ | rightLocal _ _ _ _ _ _ _ _ _ _ _ _ _
      | turnLeft _ _ _ _ _ _ | finishContinue _ _ _ _ | finishAccept _ _ | cleanupEnd _ _ =>
        obtain ⟨-, htok, -, -⟩ := cellsWithToken_match_one hm heq; cases htok
      | rightMove _ _ _ _ _ _ _ _ _ _ _ _ _ | cleanupStep _ _ _ =>
        obtain ⟨-, -, htok, -, -, -⟩ := cellsWithToken_match_right hm heq; cases htok
      | leftMove _ _ _ _ _ _ _ _ _ =>
        obtain ⟨-, -, htok, -, -, -⟩ := cellsWithToken_match_left hm heq; cases htok
    · simp only [↓reduceIte] at heq
      cases hd with
      | leftMove q' out' ci' cw' d₁ d₁' d₂ hL hdep =>
        obtain ⟨-, hm0, htok, hd1, hd2, hrep_eq⟩ := cellsWithToken_match_left hm heq
        injection htok with h1 h2 h3 h4
        subst h1 h2 h3 h4 hd1 hd2
        obtain ⟨inH', wh', hdepIn, hdepWork, hd1Eq⟩ := depositLeft_eq_some.mp hdep
        have hinL' := inLeftInv_move (d₁' := d₁') hm0 hm hinL
          (by rw [← hd1Eq]; exact hdepIn) (by rw [← hd1Eq])
        have hworkL' := workLeftInv_move (d₁' := d₁') hm0 hm hworkL
          (by rw [← hd1Eq]; exact hdepWork) (by rw [← hd1Eq])
        rw [hrep_eq _ d₁']
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, cells.set (m - 1) d₁', path,
          m - 1, by rw [List.length_set]; omega, false, false, none,
          (map_orig_set_same (by omega) (by rw [← hd1Eq])).trans horig,
          by rw [List.length_set]; exact hne,
          posValid_set_same_pos hpv (by omega) (by rw [← hd1Eq]), fun _ => ⟨rfl, rfl⟩,
          hinL', hworkL', rfl⟩)))))
      | finishContinue q' out' d0 hL =>
        obtain ⟨-, htok, hd0, hrep_eq⟩ := cellsWithToken_match_one hm heq
        injection htok with h1 h2 h3 h4
        subst h2 h3 h4 hd0
        have hm0 : m = 0 := of_decide_eq_true ((hpv m hm).1.symm.trans hL)
        subst hm0
        have hsetSelf : cells.set 0 cells[0] = cells := List.set_getElem_self hm
        rw [hrep_eq _ cells[0], hsetSelf]
        obtain ⟨j₀, loc₀, hval₀, hpos₀, hcase₀⟩ := hinL
        have hinH : ∀ j : Fin cells.length,
            cells[j].inHead = if j = j₀ then some loc₀ else none := by
          rcases hcase₀ with ⟨-, h⟩ | ⟨-, _, ⟨-, h0, -⟩ | ⟨h0, -⟩⟩
          · exact h
          · omega
          · simp at h0
        obtain ⟨htracks, j₁, neg₁, r₁, hpos₁, hcase₁⟩ := hworkL
        have hworkH : ∀ j : Fin cells.length,
            cells[j].workHead = if j = j₁ then some (.atSlot neg₁ r₁) else none := by
          rcases hcase₁ with ⟨-, h⟩ | ⟨-, _, ⟨-, h0, -⟩ | ⟨h0, -⟩⟩
          · exact h
          · omega
          · simp at h0
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨w, cells, path, q', h1.symm,
          ⟨horig, hne, hpv, htracks, ⟨j₀, loc₀, hval₀, hpos₀, hinH⟩,
            ⟨j₁, neg₁, r₁, hpos₁, hworkH⟩⟩, rfl⟩)))
      | finishAccept d0 hL =>
        obtain ⟨-, htok, hd0, hrep_eq⟩ := cellsWithToken_match_one hm heq
        injection htok with h1 h2 h3 h4
        subst h3 h4 hd0
        have hm0 : m = 0 := of_decide_eq_true ((hpv m hm).1.symm.trans hL)
        subst hm0
        have haccW : M.Accepts w :=
          ⟨path, h1.symm, (outSummaryOf_eq_accept_iff M _).mp h2.symm⟩
        have hsetSelf : cells.set 0 cells[0] = cells := List.set_getElem_self hm
        rw [hrep_eq _ cells[0], hsetSelf]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨w, cells, 0, haccW, horig, hne,
          hpv, Nat.zero_le _, by simp [hm]⟩)))))
      | eps _ | genSingle _ | genRight _ =>
        exact absurd (by rw [heq]; simp) (cellsWithToken_no_start_gen cells m _).1
      | genMid _ | genLeft _ =>
        exact absurd (by rw [heq]; simp) (cellsWithToken_no_start_gen cells m _).2
      | startStep _ _ _ _ _ _ _ _ | rightLocal _ _ _ _ _ _ _ _ _ _ _ _ _
      | turnLeft _ _ _ _ _ _ | leftLocal _ _ _ _ _ _ _ | cleanupEnd _ _ =>
        obtain ⟨-, htok, -, -⟩ := cellsWithToken_match_one hm heq; cases htok
      | rightMove _ _ _ _ _ _ _ _ _ _ _ _ _ | cleanupStep _ _ _ =>
        obtain ⟨-, -, htok, -, -, -⟩ := cellsWithToken_match_right hm heq; cases htok
  · -- Shape 7: cleanup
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
          List.getElem?_append_left (by simp; omega),
          List.getElem?_append_right le_rfl, Nat.sub_self,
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
          List.take_append_of_le_length (by simp; omega),
          List.take_append_of_le_length hpGe] at h1
        rw [h1, List.take_append_drop]
      have hrest : cellsWithToken (cells.drop m) 0 .cleanup = p.drop m ++ d.top ++ s := by
        have h1 := congrArg (List.drop m) heq
        rw [List.drop_append, hmLen, Nat.sub_self, List.drop_zero,
          List.drop_eq_nil_of_le (by omega), List.nil_append,
          List.drop_append_of_le_length (by simp; omega),
          List.drop_append_of_le_length hpGe] at h1
        exact h1
      have hdropPos : 0 < (cells.drop m).length := by simp; omega
      have hresAppend : p ++ d.bottom ++ s =
          (w.take m).map Symbol.terminal ++ (p.drop m ++ d.bottom ++ s) := by
        conv_lhs => rw [hpSplit]
        simp [List.append_assoc]
      cases hd with
      | cleanupStep d₁ d₂ hR =>
        obtain ⟨hpDrop0, h1lt, -, hd1, hd2, hrep_eq⟩ := cellsWithToken_match_right hdropPos hrest
        have hpDropNil : p.drop m = [] := List.length_eq_zero_iff.mp hpDrop0
        have hm1 : m + 1 < cells.length := by simp at h1lt; omega
        have hd1Eq : d₁ = cells[m] := by simpa [List.getElem_drop] using hd1
        have hwm : w[m]'(by omega) = d₁.orig := by
          have h := congrArg (·[m]?) horig
          rw [List.getElem?_map, List.getElem?_eq_getElem hmlt,
            List.getElem?_eq_getElem (by omega)] at h
          simpa [hd1Eq] using h.symm
        have hsEq : s = (cellsWithToken (cells.drop m) 0 .cleanup).drop 2 := by
          have := congrArg (List.drop 2) hrest
          simpa [hpDropNil] using this.symm
        have htail : .nonterminal (.cell (some .cleanup) d₂) :: s =
            cellsWithToken (cells.drop (m + 1)) 0 .cleanup := by
          rw [hsEq]
          apply List.ext_getElem
          · simp [length_cellsWithToken]; omega
          · intro i hi1 hi2
            have hi2' : i < (cells.drop (m + 1)).length := by rwa [length_cellsWithToken] at hi2
            rw [getElem_cellsWithToken (cells.drop (m + 1)) 0 .cleanup hi2']
            cases i with
            | zero => simp [List.getElem_drop, hd2]
            | succ i' =>
              simp only [List.getElem_cons_succ, List.getElem_drop]
              have hidx : 2 + i' < (cells.drop m).length := by simp at hi2' ⊢; omega
              rw [getElem_cellsWithToken (cells.drop m) 0 .cleanup hidx]
              simp [List.getElem_drop, show m + (2 + i') = m + 1 + (i' + 1) by omega]
        rw [hresAppend, hpDropNil, List.nil_append]
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨w, cells, m + 1, hacc, horig, hne,
          hpv, by omega, ?_⟩)))))
        simp only [hm1, ↓reduceIte, List.take_add_one,
          List.getElem?_eq_getElem (show m < w.length by omega),
          Option.toList_some, List.map_append, List.map_singleton, hwm]
        rw [List.append_assoc, ← htail]
        simp
      | cleanupEnd d0 hR =>
        obtain ⟨hpDrop0, -, hd0, -⟩ := cellsWithToken_match_one hdropPos hrest
        have hpDropNil : p.drop m = [] := List.length_eq_zero_iff.mp hpDrop0
        have hd0Eq : d0 = cells[m] := by simpa [List.getElem_drop] using hd0
        have hmEnd : m + 1 = cells.length := by
          have := (hpv m hmlt).2; rw [← hd0Eq, hR] at this; exact of_decide_eq_true this.symm
        have hsNil : s = [] := by
          have := congrArg List.length hrest
          simp only [hpDropNil, length_cellsWithToken, List.length_append, List.length_nil,
            List.length_singleton, List.length_drop, zero_add] at this
          exact List.length_eq_zero_iff.mp (by omega)
        have hwm : w[m]'(by omega) = d0.orig := by
          have h := congrArg (·[m]?) horig
          rw [List.getElem?_map, List.getElem?_eq_getElem hmlt,
            List.getElem?_eq_getElem (by omega)] at h
          simpa [hd0Eq] using h.symm
        rw [hresAppend, hpDropNil, hsNil, List.nil_append, List.append_nil]
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨w, cells, m + 1, hacc, horig, hne,
          hpv, by omega, ?_⟩)))))
        simp only [hmEnd, lt_irrefl, ↓reduceIte, List.append_nil]
        rw [← hmEnd, List.take_add_one, List.getElem?_eq_getElem (show m < w.length by omega)]
        simp [hwm]
      | eps _ | genSingle _ | genRight _ =>
        exact absurd (by rw [hrest]; simp) (cellsWithToken_no_start_gen (cells.drop m) 0 _).1
      | genMid _ | genLeft _ =>
        exact absurd (by rw [hrest]; simp) (cellsWithToken_no_start_gen (cells.drop m) 0 _).2
      | startStep _ _ _ _ _ _ _ _ | rightLocal _ _ _ _ _ _ _ _ _ _ _ _ _
      | turnLeft _ _ _ _ _ _ | leftLocal _ _ _ _ _ _ _
      | finishContinue _ _ _ _ | finishAccept _ _ =>
        obtain ⟨-, htok, -, -⟩ := cellsWithToken_match_one hdropPos hrest; cases htok
      | rightMove _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        obtain ⟨-, -, htok, -, -, -⟩ := cellsWithToken_match_right hdropPos hrest; cases htok
      | leftMove _ _ _ _ _ _ _ _ _ =>
        obtain ⟨-, -, htok, -, -, -⟩ := cellsWithToken_match_left hdropPos hrest; cases htok
    · simp only [hmlt, ↓reduceIte, List.append_nil] at heq
      exact absurd ⟨p, d, s, mem_lbaGrammar_rules.mpr hd, heq, rfl⟩
        ((lbaGrammar M).not_produces_map_terminal (w.take m) _)

private theorem lbaGrammar_sound (M : LinearBoundedAutomaton T) {w : List T}
    (hw : w ∈ (lbaGrammar M).language) : M.Accepts w := by
  have hinvAll : ∀ u, (lbaGrammar M).Derives [.nonterminal .start] u → LbaInv M u := by
    intro u hu
    induction hu with
    | refl => exact Or.inl rfl
    | tail _ hstep ih => exact lbaInv_step ih hstep
  have hinv : LbaInv M (w.map Symbol.terminal) := hinvAll _ hw
  have hnotNT : ∀ n : LbaNT T M, Symbol.nonterminal n ∉ w.map Symbol.terminal := by
    intro n h; obtain ⟨_, -, h⟩ := List.mem_map.mp h; cases h
  have hcells_not_term : ∀ (cs : List (CellData M)) (idx : ℕ) (tok : Token M),
      0 < cs.length → cellsWithToken cs idx tok ≠ w.map Symbol.terminal := by
    intro cs idx tok h0 heq
    have hmem : (cellsWithToken cs idx tok)[0]'(by rw [length_cellsWithToken]; exact h0) ∈
        w.map Symbol.terminal := by rw [← heq]; exact List.getElem_mem _
    rw [getElem_cellsWithToken cs idx tok h0] at hmem
    exact hnotNT _ hmem
  rcases hinv with h1 | ⟨h1, hacc⟩ | ⟨mid, b, h1⟩ | ⟨_, cells, _, _, _, hrep, h1⟩ |
      ⟨_, cells, _, _, _, _, _, m, hm, _, _, _, _, _, _, _, _, _, _, _, _, _, h1⟩ |
      ⟨_, cells, _, m, hm, _, _, _, _, _, _, _, _, _, h1⟩ |
      ⟨w', cells, m, hacc, horig, _, _, hmle, h1⟩
  · exact absurd (by rw [h1]; simp) (hnotNT .start)
  · have hnil : w = [] := by simpa using h1
    exact hnil ▸ hacc
  · exact absurd (by rw [h1]; simp) (hnotNT .gen)
  · exact False.elim (hcells_not_term cells _ _ hrep.nonempty h1.symm)
  · exact False.elim (hcells_not_term cells _ _ (by omega) h1.symm)
  · exact False.elim (hcells_not_term cells _ _ (by omega) h1.symm)
  · by_cases hmlt : m < cells.length
    · simp only [hmlt, ↓reduceIte] at h1
      have h0 : 0 < (cells.drop m).length := by simp; omega
      have hmem :
          (cellsWithToken (cells.drop m) 0 .cleanup)[0]'(by rw [length_cellsWithToken]; exact h0) ∈
          w.map Symbol.terminal := by rw [h1]; exact List.mem_append_right _ (List.getElem_mem _)
      rw [getElem_cellsWithToken (cells.drop m) 0 .cleanup h0] at hmem
      exact absurd hmem (hnotNT _)
    · simp only [hmlt, ↓reduceIte, List.append_nil] at h1
      have hmeq : m = cells.length := by omega
      have hwLen : w'.length = cells.length := by rw [← horig, List.length_map]
      rw [hmeq, ← hwLen, List.take_length] at h1
      have hwEq : w = w' := List.map_injective_iff.mpr (fun _ _ h => by cases h; rfl) h1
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
          refine ih.tail ?_
          exact ⟨[], _, ms.map (fun d => .nonterminal (.cell none (blankCell M d .mid))) ++
            [.nonterminal (.cell none (blankCell M last .right))],
            mem_lbaGrammar_rules.mpr (.genMid c), rfl, rfl⟩
      have hFinish : (lbaGrammar M).Produces
          (.nonterminal .gen ::
            (mid.map (fun c => .nonterminal (.cell none (blankCell M c .mid))) ++
              [.nonterminal (.cell none (blankCell M last .right))]))
          (cellsWithToken (initCells M (a :: (mid ++ [last]))) 0 (.idle M.ntm.q₀ .empty)) := by
        refine ⟨[], _, mid.map (fun c => .nonterminal (.cell none (blankCell M c .mid))) ++
            [.nonterminal (.cell none (blankCell M last .right))],
          mem_lbaGrammar_rules.mpr (.genLeft a), rfl, ?_⟩
        apply List.ext_getElem
        · simp [initCells, cellsWithToken]
        · intro i hi1 hi2
          simp only [initCells, cellsWithToken, List.getElem_map, List.getElem_zipIdx,
            Nat.zero_add, List.nil_append, List.cons_append]
          cases i with
          | zero => simp [List.length_cons, List.length_append]
          | succ i' =>
            by_cases hlast : i' = mid.length
            · subst hlast
              rw [List.getElem_cons_succ, List.getElem_append_right (by simp)]
              simp [List.getElem_cons_succ, List.getElem_append_right]
            · have hi' : i' < mid.length := by simp [cellsWithToken, initCells] at hi1; omega
              rw [List.getElem_cons_succ, List.getElem_append_left hi']
              simp [List.getElem_cons_succ, List.getElem_append_left, hi', hlast]
      exact (ReflTransGen.head hStart (hMidLoop mid)).tail hFinish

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
  set inSym := c.inputSymbol
  set workSym := c.workTapeSymbols 0
  set out := outSummaryOf M c.output
  have htr' : M.ntm.Tr q inSym (fun _ => workSym) act := by
    have hfun : (fun _ : Fin 1 => workSym) = c.workTapeSymbols := by
      funext i; fin_cases i; rfl
    rwa [hfun]
  -- 1. `startStep` at cell 0
  have hStart : (lbaGrammar M).Produces
      (cellsWithToken cells 0 (.idle q out))
      (cellsWithToken cells 0 (.scanRightStep inSym workSym act out false false)) := by
    obtain ⟨p, s, h1, h2⟩ := cellsWithToken_set_same cells h0 (.idle q out)
      (.scanRightStep inSym workSym act out false false) cells[0]
    rw [List.set_getElem_self] at h2
    exact ⟨p, _, s, mem_lbaGrammar_rules.mpr
      (.startStep q out inSym workSym act cells[0] htr' (by simpa using (hrep.posValid 0 h0).1)),
      h1, h2⟩
  -- 2. Right sweep loop: for m = 0 .. cells.length - 1, reach `scanRightMove` at m
  have hRightLoop : ∀ m : ℕ, (hm : m < cells.length) →
      ∃ (cellsR : List (CellData M)) (seenIn seenWork carryIn : Bool) (carryWork : Option Bool),
        cellsR.length = cells.length ∧ cellsR.map CellData.orig = w ∧ PosValid cellsR ∧
        InRightInv M cellsR c inSym act.inputTape m true seenIn carryIn ∧
        WorkRightInv M cellsR c workSym (act.workTapes 0) m true seenWork carryWork ∧
        (lbaGrammar M).Derives
          (cellsWithToken cells 0 (.scanRightStep inSym workSym act out false false))
          (cellsWithToken cellsR m
            (.scanRightMove inSym workSym act out seenIn seenWork carryIn carryWork)) := by
    have hDoLocal : ∀ (m : ℕ) (cellsC : List (CellData M)) (hm : m < cellsC.length)
        (seenIn seenWork : Bool),
        cellsC.map CellData.orig = w → PosValid cellsC →
        InRightInv M cellsC c inSym act.inputTape m false seenIn false →
        WorkRightInv M cellsC c workSym (act.workTapes 0) m false seenWork none →
        ∃ (d' : CellData M) (si' sw' ci' : Bool) (cw' : Option Bool),
          scanRightLocal M inSym workSym act seenIn seenWork cellsC[m] =
            some (d', si', sw', ci', cw') ∧
          d'.orig = cellsC[m].orig ∧ d'.pos = cellsC[m].pos ∧
          InRightInv M (cellsC.set m d') c inSym act.inputTape m true si' ci' ∧
          WorkRightInv M (cellsC.set m d') c workSym (act.workTapes 0) m true sw' cw' := by
      intro m cellsC hm seenIn seenWork horigC hpvC hinC hworkC
      have hInSome : ∃ res, stepInHead M cellsC[m].orig cellsC[m].pos inSym act.inputTape
          seenIn cellsC[m].inHead = some res := by
        obtain ⟨j₀, loc₀, hval₀, hpos₀, hseen₀, hnot₀, hyes₀⟩ := hinC
        by_cases hlt : j₀.val < m
        · have hse : seenIn = true := by simpa [hlt] using hseen₀
          exact ⟨(cellsC[m].inHead, true, false), by simp [stepInHead, hse]⟩
        · have hse : seenIn = false := by simpa [hlt] using hseen₀
          obtain ⟨-, hcells₀⟩ := hnot₀ (by simp [hlt])
          by_cases heq : j₀.val = m
          · have hcur : cellsC[m].inHead = some loc₀ := by
              have := hcells₀ j₀; simp only [↓reduceIte, Fin.getElem_fin, heq] at this; exact this
            have hmv := moveInputPos_of_stepInHead horigC hpvC hval₀ hpos₀ act.inputTape
            have horigEq : cellsC[j₀].orig = cellsC[m].orig := by simp only [Fin.getElem_fin, heq]
            have hposEq : cellsC[j₀].pos = cellsC[m].pos := by simp only [Fin.getElem_fin, heq]
            cases hs : stepInHead M cellsC[j₀].orig cellsC[j₀].pos c.inputSymbol act.inputTape
                false (some loc₀) with
            | none => rw [hs] at hmv; exact False.elim hmv
            | some res =>
              refine ⟨res, ?_⟩
              rw [hse, hcur, ← horigEq, ← hposEq]
              exact hs
          · have hcur : cellsC[m].inHead = none := by
              have := hcells₀ ⟨m, hm⟩
              have hne : (⟨m, hm⟩ : Fin cellsC.length) ≠ j₀ :=
                fun h => heq (congrArg Fin.val h).symm
              simpa [hne] using this
            exact ⟨(none, false, false), by simp [stepInHead, hse, hcur]⟩
      have hWorkSome : ∃ res, stepWorkHead M cellsC[m].pos workSym (act.workTapes 0)
          seenWork cellsC[m].workTrack cellsC[m].workHead = some res := by
        obtain ⟨j₁, neg₁, r₁, hpos₁, hseen₁, hnot₁, hyes₁⟩ := hworkC
        by_cases hlt : j₁.val < m
        · have hse : seenWork = true := by simpa [hlt] using hseen₁
          exact ⟨(cellsC[m].workTrack, cellsC[m].workHead, true, none), by simp [stepWorkHead, hse]⟩
        · have hse : seenWork = false := by simpa [hlt] using hseen₁
          obtain ⟨-, htracks₁, hcells₁⟩ := hnot₁ (by simp [hlt])
          by_cases heq : j₁.val = m
          · have hcur : cellsC[m].workHead = some (.atSlot neg₁ r₁) := by
              have := hcells₁ j₁; simp only [↓reduceIte, Fin.getElem_fin, heq] at this; exact this
            have hwh := workHead_of_stepWorkHead hpvC (j₁ := j₁) (neg₁ := neg₁) (r₁ := r₁)
              (track := cellsC[m].workTrack) (fun b s => by rw [heq]; exact htracks₁ m hm b s)
              hpos₁ (act.workTapes 0)
            have hposEq : cellsC[j₁].pos = cellsC[m].pos := by simp only [Fin.getElem_fin, heq]
            cases hs : stepWorkHead M cellsC[j₁].pos (c.workTapeSymbols 0) (act.workTapes 0)
                false cellsC[m].workTrack (some (.atSlot neg₁ r₁)) with
            | none => rw [hs] at hwh; exact False.elim hwh
            | some res =>
              refine ⟨res, ?_⟩
              rw [hse, hcur, ← hposEq]
              exact hs
          · have hcur : cellsC[m].workHead = none := by
              have := hcells₁ ⟨m, hm⟩
              have hne : (⟨m, hm⟩ : Fin cellsC.length) ≠ j₁ :=
                fun h => heq (congrArg Fin.val h).symm
              simpa [hne] using this
            exact ⟨(cellsC[m].workTrack, none, false, none), by simp [stepWorkHead, hse, hcur]⟩
      obtain ⟨⟨inH', si', ci'⟩, hInEq⟩ := hInSome
      obtain ⟨⟨tr', wh', sw', cw'⟩, hWorkEq⟩ := hWorkSome
      let d' : CellData M := { cellsC[m] with inHead := inH', workTrack := tr', workHead := wh' }
      refine ⟨d', si', sw', ci', cw', ?_, rfl, rfl,
        inRightInv_local hm ⟨horigC, hpvC⟩ hinC hInEq ⟨rfl, rfl, rfl⟩,
        workRightInv_local hm hworkC hWorkEq ⟨rfl, rfl, rfl⟩⟩
      simp [scanRightLocal, hInEq, hWorkEq, d']
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨j₀, loc₀, hval₀, hpos₀, hcells₀⟩ := hrep.inHead
      obtain ⟨j₁, neg₁, r₁, hpos₁, hcells₁⟩ := hrep.workHead
      have hin0 : InRightInv M cells c inSym act.inputTape 0 false false false :=
        ⟨j₀, loc₀, hval₀, hpos₀, by simp, fun _ => ⟨rfl, hcells₀⟩, fun h => by simp at h⟩
      have hwork0 : WorkRightInv M cells c workSym (act.workTapes 0) 0 false false none :=
        ⟨j₁, neg₁, r₁, hpos₁, by simp,
          fun _ => ⟨rfl, hrep.workCells, hcells₁⟩, fun h => by simp at h⟩
      obtain ⟨d', si', sw', ci', cw', hupd, horig', hpos', hin', hwork'⟩ :=
        hDoLocal 0 cells h0 false false hrep.orig hrep.posValid hin0 hwork0
      obtain ⟨p, s, h1, h2⟩ := cellsWithToken_set_same cells h0
        (.scanRightStep inSym workSym act out false false)
        (.scanRightMove inSym workSym act out si' sw' ci' cw') d'
      exact ⟨cells.set 0 d', si', sw', ci', cw', List.length_set,
        (map_orig_set_same h0 horig').trans hrep.orig, posValid_set_same_pos hrep.posValid h0 hpos',
        hin', hwork',
        ReflTransGen.single ⟨p, _, s, mem_lbaGrammar_rules.mpr
          (.rightLocal inSym workSym act out false false cells[0] d' si' sw' ci' cw' hupd), h1, h2⟩⟩
    | succ m ih =>
      intro hm1
      obtain ⟨cellsR, si, sw, ci, cw, hlenR, horigR, hpvR, hinR, hworkR, hderR⟩ := ih (by omega)
      have hm1' : m + 1 < cellsR.length := by omega
      have hDepIn : ∃ inH', (if ci then
          match cellsR[m + 1].inHead with | none => some (some .onCell) | some _ => none
        else some cellsR[m + 1].inHead) = some inH' := by
        cases hci : ci
        · exact ⟨_, rfl⟩
        · obtain ⟨j₀, loc₀, -, -, -, hnot₀, hyes₀⟩ := hinR
          by_cases hle : j₀.val ≤ m
          · obtain ⟨-, hmatch⟩ := hyes₀ (by simp [hle])
            split at hmatch
            · rw [hci] at hmatch; cases hmatch.1
            · split_ifs at hmatch with hmj
              · have h1 := hmatch.2 ⟨m + 1, hm1'⟩
                simp only [Fin.getElem_fin] at h1
                exact ⟨some .onCell, by simp [h1]⟩
              · rw [hci] at hmatch; cases hmatch.1
            · exact False.elim hmatch
          · obtain ⟨h0, -⟩ := hnot₀ (by simp [hle]); rw [hci] at h0; cases h0
      have hDepWork : ∃ wh',
          depositWorkHead M cw ⟨0, blockSize_pos M⟩ cellsR[m + 1].workHead = some wh' := by
        cases hcw : cw with
        | none => exact ⟨_, rfl⟩
        | some neg =>
          obtain ⟨j₁, neg₁, r₁, -, -, hnot₁, hyes₁⟩ := hworkR
          by_cases hle : j₁.val ≤ m
          · obtain ⟨-, -, hmatch⟩ := hyes₁ (by simp [hle])
            split at hmatch
            · rw [hcw] at hmatch; cases hmatch.1
            · split_ifs at hmatch with hmj
              · have h1 := hmatch.2 ⟨m + 1, hm1'⟩
                simp only [Fin.getElem_fin] at h1
                exact ⟨some (.atSlot neg ⟨0, blockSize_pos M⟩), by simp [depositWorkHead, h1]⟩
              · rw [hcw] at hmatch; cases hmatch.1
            · exact False.elim hmatch
          · obtain ⟨h0, -⟩ := hnot₁ (by simp [hle]); rw [hcw] at h0; cases h0
      obtain ⟨inH', hDepInEq⟩ := hDepIn
      obtain ⟨wh', hDepWorkEq⟩ := hDepWork
      let d₂' : CellData M := { cellsR[m + 1] with inHead := inH', workHead := wh' }
      have hDep : depositRight M ci cw cellsR[m + 1] = some d₂' :=
        depositRight_eq_some.mpr ⟨inH', wh', hDepInEq, hDepWorkEq, rfl⟩
      have hNotR : cellsR[m].pos.isRight = false := by
        rw [(hpvR m (by omega)).2]; simp; omega
      obtain ⟨pM, sM, hM1, hM2⟩ := cellsWithToken_set_right cellsR hm1'
        (.scanRightMove inSym workSym act out si sw ci cw)
        (.scanRightStep inSym workSym act out si sw) d₂'
      have hStepMove : (lbaGrammar M).Produces
          (cellsWithToken cellsR m (.scanRightMove inSym workSym act out si sw ci cw))
          (cellsWithToken (cellsR.set (m + 1) d₂') (m + 1)
            (.scanRightStep inSym workSym act out si sw)) :=
        ⟨pM, _, sM, mem_lbaGrammar_rules.mpr
          (.rightMove inSym workSym act out si sw ci cw cellsR[m] cellsR[m + 1] d₂' hNotR hDep),
          hM1, hM2⟩
      have hinM := inRightInv_move (d₂' := d₂') hm1' hinR hDepInEq ⟨rfl, rfl⟩
      have hworkM := workRightInv_move (d₂' := d₂') hm1' hworkR hDepWorkEq ⟨rfl, rfl⟩
      have horigM : (cellsR.set (m + 1) d₂').map CellData.orig = w :=
        (map_orig_set_same (d' := d₂') hm1' rfl).trans horigR
      have hpvM : PosValid (cellsR.set (m + 1) d₂') :=
        posValid_set_same_pos hpvR (d' := d₂') hm1' rfl
      obtain ⟨d', si', sw', ci', cw', hupd, horig', hpos', hin', hwork'⟩ :=
        hDoLocal (m + 1) (cellsR.set (m + 1) d₂') (by rw [List.length_set]; exact hm1')
          si sw horigM hpvM hinM hworkM
      obtain ⟨pL, sL, hL1, hL2⟩ := cellsWithToken_set_same (cellsR.set (m + 1) d₂')
        (by rw [List.length_set]; exact hm1')
        (.scanRightStep inSym workSym act out si sw)
        (.scanRightMove inSym workSym act out si' sw' ci' cw') d'
      have hStepLoc : (lbaGrammar M).Produces
          (cellsWithToken (cellsR.set (m + 1) d₂') (m + 1)
            (.scanRightStep inSym workSym act out si sw))
          (cellsWithToken ((cellsR.set (m + 1) d₂').set (m + 1) d') (m + 1)
            (.scanRightMove inSym workSym act out si' sw' ci' cw')) :=
        ⟨pL, _, sL, mem_lbaGrammar_rules.mpr
          (.rightLocal inSym workSym act out si sw _ d' si' sw' ci' cw' hupd), hL1, hL2⟩
      exact ⟨(cellsR.set (m + 1) d₂').set (m + 1) d', si', sw', ci', cw', by simp [hlenR],
        (map_orig_set_same (by rw [List.length_set]; exact hm1') horig').trans horigM,
        posValid_set_same_pos hpvM (by rw [List.length_set]; exact hm1') hpos',
        hin', hwork', (hderR.tail hStepMove).tail hStepLoc⟩
  -- Apply `hRightLoop` at `cells.length - 1`:
  obtain ⟨cellsR, si, sw, ci, cw, hlenR, horigR, hpvR, hinR, hworkR, hderR⟩ :=
    hRightLoop (cells.length - 1) (by omega)
  have hsi : si = true := by
    obtain ⟨j₀, -, -, -, hseen, -⟩ := hinR
    simpa [show j₀.val ≤ cells.length - 1 by omega] using hseen
  have hsw : sw = true := by
    obtain ⟨j₁, -, -, -, hseen, -⟩ := hworkR
    simpa [show j₁.val ≤ cells.length - 1 by omega] using hseen
  have hci : ci = false := by
    obtain ⟨j₀, loc₀, hval₀, hpos₀, -, -, hyes₀⟩ := hinR
    obtain ⟨-, hmatch⟩ := hyes₀ (by simp; omega)
    have hstep := moveInputPos_of_stepInHead horigR hpvR hval₀ hpos₀ act.inputTape
    split at hmatch
    · exact hmatch.1
    · rename_i heqS
      rw [heqS] at hstep
      have hne : cells.length - 1 ≠ j₀.val := by omega
      simp only [hne, and_false, ↓reduceIte] at hmatch
      exact hmatch.1
    · exact False.elim hmatch
  have hcw : cw = none := by
    obtain ⟨j₁, neg₁, r₁, hpos₁, -, -, hyes₁⟩ := hworkR
    obtain ⟨-, -, hmatch⟩ := hyes₁ (by simp; omega)
    have hstep := workHead_of_stepWorkHead hpvR (j₁ := j₁) (neg₁ := neg₁) (r₁ := r₁)
      (fun _ _ => rfl) hpos₁ (act.workTapes 0)
    split at hmatch
    · exact hmatch.1
    · rename_i tr neg' heqS
      rw [heqS] at hstep
      by_cases hmeq : cells.length - 1 = j₁.val
      · exfalso
        have hposNew : slotToInt (blockSize M) (j₁.val + 1) neg' ⟨0, blockSize_pos M⟩ =
            (act.apply c).workTapePos 0 := by
          simpa [Action.apply] using hstep.1
        have hge : blockSize M * cells.length ≤ ((act.apply c).workTapePos 0).natAbs := by
          rw [← hposNew, show j₁.val + 1 = cells.length by omega]
          cases neg' <;> simp only [slotToInt, Bool.false_eq_true, ↓reduceIte] <;>
            (rw [mul_comm]; omega)
        omega
      · simp only [hmeq, and_false, ↓reduceIte] at hmatch
        exact hmatch.1
    · exact False.elim hmatch
  subst hsi hsw hci hcw
  -- 3. `turnLeft` at `cells.length - 1`
  have hmEndR : cellsR.length - 1 = cells.length - 1 := by omega
  have hTurn : (lbaGrammar M).Produces
      (cellsWithToken cellsR (cells.length - 1)
        (.scanRightMove inSym workSym act out true true false none))
      (cellsWithToken cellsR (cells.length - 1)
        (.scanLeftStep act.state (outSummaryOf M (act.apply c).output))) := by
    have hIsR : (cellsR[cells.length - 1]'(by omega)).pos.isRight = true := by
      rw [(hpvR (cells.length - 1) (by omega)).2]; simp; omega
    obtain ⟨pT, sT, hT1, hT2⟩ := cellsWithToken_set_same cellsR (idx := cells.length - 1) (by omega)
      (.scanRightMove inSym workSym act out true true false none)
      (.scanLeftStep act.state (outAppend M out act.output)) cellsR[cells.length - 1]
    have houtEq : outSummaryOf M (act.apply c).output = outAppend M out act.output :=
      outSummaryOf_append M c.output act.output
    rw [houtEq]
    rw [List.set_getElem_self] at hT2
    exact ⟨pT, _, sT, mem_lbaGrammar_rules.mpr (.turnLeft inSym workSym act out _ hIsR), hT1, hT2⟩
  have hinL0 : InLeftInv M cellsR (act.apply c) (cellsR.length - 1) false false :=
    (turnLeft_inLeftInv ⟨horigR, by omega, hpvR⟩ (hmEndR.symm ▸ hinR)).2
  have hworkL0 : WorkLeftInv M cellsR (act.apply c) (cellsR.length - 1) false none :=
    (turnLeft_workLeftInv ⟨by omega, hpvR⟩ (hmEndR.symm ▸ hworkR)).2
  -- 4. Left sweep loop: from `cellsR.length - 1` down to `0`, reaching `scanLeftMove` at `0`
  have hLeftLoop : ∀ k : ℕ, (hk : k < cellsR.length) →
      ∃ (cellsL : List (CellData M)) (ciL : Bool) (cwL : Option Bool),
        cellsL.length = cellsR.length ∧ cellsL.map CellData.orig = w ∧ PosValid cellsL ∧
        InLeftInv M cellsL (act.apply c) (cellsR.length - 1 - k) true ciL ∧
        WorkLeftInv M cellsL (act.apply c) (cellsR.length - 1 - k) true cwL ∧
        (lbaGrammar M).Derives
          (cellsWithToken cellsR (cellsR.length - 1)
            (.scanLeftStep act.state (outSummaryOf M (act.apply c).output)))
          (cellsWithToken cellsL (cellsR.length - 1 - k)
            (.scanLeftMove act.state (outSummaryOf M (act.apply c).output) ciL cwL)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      set idx := cellsR.length - 1
      let res := scanLeftLocal M cellsR[idx]
      obtain ⟨pL, sL, hL1, hL2⟩ := cellsWithToken_set_same cellsR (idx := idx) (by omega)
        (.scanLeftStep act.state (outSummaryOf M (act.apply c).output))
        (.scanLeftMove act.state (outSummaryOf M (act.apply c).output) res.2.1 res.2.2) res.1
      have hStepLoc : (lbaGrammar M).Produces
          (cellsWithToken cellsR idx
            (.scanLeftStep act.state (outSummaryOf M (act.apply c).output)))
          (cellsWithToken (cellsR.set idx res.1) idx
            (.scanLeftMove act.state (outSummaryOf M (act.apply c).output) res.2.1 res.2.2)) :=
        ⟨pL, _, sL, mem_lbaGrammar_rules.mpr
          (.leftLocal act.state (outSummaryOf M (act.apply c).output) cellsR[idx] res.1 res.2.1
            res.2.2 rfl), hL1, hL2⟩
      exact ⟨cellsR.set idx res.1, res.2.1, res.2.2, List.length_set,
        (map_orig_set_same (m := idx) (d' := res.1) (by omega) rfl).trans horigR,
        posValid_set_same_pos hpvR (m := idx) (d' := res.1) (by omega) rfl,
        inLeftInv_local (d' := res.1) (by omega) hinL0 ⟨rfl, by
          cases h : cellsR[idx].inHead <;> simp [res, scanLeftLocal, h]⟩,
        workLeftInv_local (d' := res.1) (by omega) hworkL0 ⟨rfl, by
          cases h : cellsR[idx].workHead <;> simp [res, scanLeftLocal, h]⟩,
        ReflTransGen.single hStepLoc⟩
    | succ k ih =>
      intro hk
      obtain ⟨cellsL, ciL, cwL, hlenL, horigL, hpvL, hinL, hworkL, hderL⟩ := ih (by omega)
      set m := cellsR.length - 1 - k
      have hm0 : 0 < m := by omega
      have hmLt : m < cellsL.length := by omega
      have hmSub : m - 1 = cellsR.length - 1 - (k + 1) := by omega
      have hDepIn : ∃ inH', (if ciL then
          match cellsL[m - 1].inHead with | none => some (some .onCell) | some _ => none
        else some cellsL[m - 1].inHead) = some inH' := by
        cases hci : ciL
        · exact ⟨_, rfl⟩
        · obtain ⟨j₀, loc₀, -, -, hcase⟩ := hinL
          rcases hcase with ⟨h0, -⟩ | ⟨-, _, ⟨-, -, -, hcells⟩ | ⟨-, h0, -⟩⟩
          · rw [hci] at h0; cases h0
          · have h1 := hcells ⟨m - 1, by omega⟩
            simp only [Fin.getElem_fin] at h1
            exact ⟨some .onCell, by simp [h1]⟩
          · rw [hci] at h0; cases h0
      have hDepWork : ∃ wh',
          depositWorkHead M cwL ⟨blockSize M - 1, by unfold blockSize; omega⟩
            cellsL[m - 1].workHead = some wh' := by
        cases hcw : cwL with
        | none => exact ⟨_, rfl⟩
        | some neg =>
          obtain ⟨-, j₁, neg₁, r₁, -, hcase⟩ := hworkL
          rcases hcase with ⟨h0, -⟩ | ⟨-, _, ⟨-, -, -, hcells⟩ | ⟨-, h0, -⟩⟩
          · rw [hcw] at h0; cases h0
          · have h1 := hcells ⟨m - 1, by omega⟩
            simp only [Fin.getElem_fin] at h1
            exact ⟨some (.atSlot neg ⟨blockSize M - 1, by unfold blockSize; omega⟩),
              by simp [depositWorkHead, h1]⟩
          · rw [hcw] at h0; cases h0
      obtain ⟨inH', hDepInEq⟩ := hDepIn
      obtain ⟨wh', hDepWorkEq⟩ := hDepWork
      let d₁' : CellData M := { cellsL[m - 1] with inHead := inH', workHead := wh' }
      have hDep : depositLeft M ciL cwL cellsL[m - 1] = some d₁' :=
        depositLeft_eq_some.mpr ⟨inH', wh', hDepInEq, hDepWorkEq, rfl⟩
      have hNotL : cellsL[m].pos.isLeft = false := by
        rw [(hpvL m hmLt).1]; simp; omega
      obtain ⟨pM, sM, hM1, hM2⟩ := cellsWithToken_set_left cellsL hm0 hmLt
        (.scanLeftMove act.state (outSummaryOf M (act.apply c).output) ciL cwL)
        (.scanLeftStep act.state (outSummaryOf M (act.apply c).output)) d₁'
      have hStepMove : (lbaGrammar M).Produces
          (cellsWithToken cellsL m
            (.scanLeftMove act.state (outSummaryOf M (act.apply c).output) ciL cwL))
          (cellsWithToken (cellsL.set (m - 1) d₁') (m - 1)
            (.scanLeftStep act.state (outSummaryOf M (act.apply c).output))) :=
        ⟨pM, _, sM, mem_lbaGrammar_rules.mpr
          (.leftMove act.state (outSummaryOf M (act.apply c).output) ciL cwL cellsL[m - 1] d₁'
            cellsL[m] hNotL hDep), hM1, hM2⟩
      have hinM := inLeftInv_move (d₁' := d₁') hm0 hmLt hinL hDepInEq rfl
      have hworkM := workLeftInv_move (d₁' := d₁') hm0 hmLt hworkL hDepWorkEq rfl
      have horigM := (map_orig_set_same (m := m - 1) (d' := d₁') (by omega) rfl).trans horigL
      have hpvM := posValid_set_same_pos hpvL (m := m - 1) (d' := d₁') (by omega) rfl
      let cellsM := cellsL.set (m - 1) d₁'
      have hm1Lt : m - 1 < cellsM.length := by simp [cellsM]; omega
      let res := scanLeftLocal M cellsM[m - 1]
      obtain ⟨pL, sL, hL1, hL2⟩ := cellsWithToken_set_same cellsM hm1Lt
        (.scanLeftStep act.state (outSummaryOf M (act.apply c).output))
        (.scanLeftMove act.state (outSummaryOf M (act.apply c).output) res.2.1 res.2.2) res.1
      have hStepLoc : (lbaGrammar M).Produces
          (cellsWithToken cellsM (m - 1)
            (.scanLeftStep act.state (outSummaryOf M (act.apply c).output)))
          (cellsWithToken (cellsM.set (m - 1) res.1) (m - 1)
            (.scanLeftMove act.state (outSummaryOf M (act.apply c).output) res.2.1 res.2.2)) :=
        ⟨pL, _, sL, mem_lbaGrammar_rules.mpr
          (.leftLocal act.state (outSummaryOf M (act.apply c).output) cellsM[m - 1] res.1
            res.2.1 res.2.2 rfl), hL1, hL2⟩
      rw [← hmSub]
      exact ⟨cellsM.set (m - 1) res.1, res.2.1, res.2.2, by simp [cellsM, hlenL],
        (map_orig_set_same (m := m - 1) (d' := res.1) hm1Lt rfl).trans horigM,
        posValid_set_same_pos hpvM (m := m - 1) (d' := res.1) hm1Lt rfl,
        inLeftInv_local (d' := res.1) hm1Lt hinM ⟨rfl, by
          cases h : cellsM[m - 1].inHead <;> simp [res, scanLeftLocal, h]⟩,
        workLeftInv_local (d' := res.1) hm1Lt hworkM ⟨rfl, by
          cases h : cellsM[m - 1].workHead <;> simp [res, scanLeftLocal, h]⟩,
        (hderL.tail hStepMove).tail hStepLoc⟩
  obtain ⟨cellsL, ciL, cwL, hlenL, horigL, hpvL, hinL, hworkL, hderL⟩ :=
    hLeftLoop (cellsR.length - 1) (by omega)
  have hsub0 : cellsR.length - 1 - (cellsR.length - 1) = 0 := Nat.sub_self _
  rw [hsub0] at hinL hworkL hderL
  obtain ⟨j₀, loc₀, hval₀, hpos₀, hcase₀⟩ := hinL
  have hciL : ciL = false ∧
      ∀ j : Fin cellsL.length, cellsL[j].inHead = if j = j₀ then some loc₀ else none := by
    rcases hcase₀ with h | ⟨-, _, ⟨-, h0, -⟩ | ⟨h0, -⟩⟩
    · exact h
    · omega
    · simp at h0
  obtain ⟨htracksL, j₁, neg₁, r₁, hpos₁, hcase₁⟩ := hworkL
  have hcwL : cwL = none ∧ ∀ j : Fin cellsL.length,
      cellsL[j].workHead = if j = j₁ then some (.atSlot neg₁ r₁) else none := by
    rcases hcase₁ with h | ⟨-, _, ⟨-, h0, -⟩ | ⟨h0, -⟩⟩
    · exact h
    · omega
    · simp at h0
  have hrep' : TapeRep M cellsL (act.apply c) :=
    ⟨horigL, by omega, hpvL, htracksL, ⟨j₀, loc₀, hval₀, hpos₀, hciL.2⟩,
      ⟨j₁, neg₁, r₁, hpos₁, hcwL.2⟩⟩
  rw [hciL.1, hcwL.1] at hderL
  have hToLeftMove : (lbaGrammar M).Derives
      (cellsWithToken cells 0 (.idle q out))
      (cellsWithToken cellsL 0
        (.scanLeftMove act.state (outSummaryOf M (act.apply c).output) false none)) :=
    ((ReflTransGen.head hStart hderR).tail hTurn).trans (hmEndR ▸ hderL)
  have hIsL : (cellsL[0]'(by omega)).pos.isLeft = true := by
    rw [(hpvL 0 (by omega)).1]; rfl
  refine ⟨cellsL, hrep', ?_⟩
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
      · have hNotR : cells[m].pos.isRight = false := by rw [(hpv m hmlt).2]; simp; omega
        have hstep : (lbaGrammar M).Produces
            ((w.take m).map Symbol.terminal ++ cellsWithToken (cells.drop m) 0 .cleanup)
            ((w.take (m + 1)).map Symbol.terminal ++
              cellsWithToken (cells.drop (m + 1)) 0 .cleanup) := by
          refine ⟨(w.take m).map Symbol.terminal, _,
            (cellsWithToken (cells.drop m) 0 .cleanup).drop 2,
            mem_lbaGrammar_rules.mpr (.cleanupStep cells[m] cells[m + 1] hNotR), ?_, ?_⟩
          · rw [List.append_assoc]; congr 1
            apply List.ext_getElem
            · simp [length_cellsWithToken]; omega
            · intro i hi1 hi2
              have hi1' : i < (cells.drop m).length := by rwa [length_cellsWithToken] at hi1
              rw [getElem_cellsWithToken (cells.drop m) 0 .cleanup hi1']
              cases i with
              | zero => simp [List.getElem_drop]
              | succ i' =>
                cases i' with
                | zero => simp [List.getElem_drop]
                | succ i'' =>
                  simp only [List.cons_append, List.nil_append, List.getElem_cons_succ,
                    List.getElem_drop]
                  have hidx : 2 + i'' < (cells.drop m).length := by simp at hi1' ⊢; omega
                  rw [getElem_cellsWithToken (cells.drop m) 0 .cleanup hidx]
                  simp [List.getElem_drop, show m + (2 + i'') = m + (i'' + 1 + 1) by omega]
          · have htail : cellsWithToken (cells.drop (m + 1)) 0 .cleanup =
                .nonterminal (.cell (some .cleanup) cells[m + 1]) ::
                  (cellsWithToken (cells.drop m) 0 .cleanup).drop 2 := by
              apply List.ext_getElem
              · simp [length_cellsWithToken]; omega
              · intro i hi1 hi2
                have hi1' : i < (cells.drop (m + 1)).length := by
                  rwa [length_cellsWithToken] at hi1
                rw [getElem_cellsWithToken (cells.drop (m + 1)) 0 .cleanup hi1']
                cases i with
                | zero => simp [List.getElem_drop]
                | succ i' =>
                  simp only [List.getElem_cons_succ, List.getElem_drop]
                  have hidx : 2 + i' < (cells.drop m).length := by simp at hi1' ⊢; omega
                  rw [getElem_cellsWithToken (cells.drop m) 0 .cleanup hidx]
                  simp [List.getElem_drop, show m + (2 + i') = m + 1 + (i' + 1) by omega]
            simp only [List.take_add_one, List.getElem?_eq_getElem (show m < w.length by omega),
              Option.toList_some, List.map_append, List.map_singleton, hwm]
            rw [List.append_assoc, htail]
            simp [List.append_assoc]
        simp only [hlast, ↓reduceIte]
        exact hprev.tail hstep
      · have hmEnd : m + 1 = cells.length := by omega
        have hIsR : cells[m].pos.isRight = true := by rw [(hpv m hmlt).2]; simp [hmEnd]
        have hdrop1 : cellsWithToken (cells.drop m) 0 .cleanup =
            [.nonterminal (.cell (some .cleanup) cells[m])] := by
          apply List.ext_getElem
          · simp [length_cellsWithToken]; omega
          · intro i hi1 hi2
            have hi0 : i = 0 := by simp at hi2; omega
            subst hi0
            rw [getElem_cellsWithToken (cells.drop m) 0 .cleanup (by simp; omega)]
            simp [List.getElem_drop]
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

/-- **LBA-to-noncontracting-grammar translation**
[Mateescu and Salomaa, Section 2.4][MateescuSalomaa1997]: every linear-bounded automaton has an
equivalent noncontracting grammar generating the exact same language. -/
theorem LinearBoundedAutomaton.exists_noncontractingGrammar (M : LinearBoundedAutomaton T) :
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
        have hlt := MultiTapeNTM.RunPath.natAbs_lt_spaceUsedByTape p
          (fun _ _ => by rw [hpHead]; rfl) (fun _ => by rw [hpHead]; rfl) 0
        have hle1 : p.spaceUsedByTape 0 ≤ p.space := by
          simp [MultiTapeNTM.RunPath.space]
        have hlt2 := spaceBound_lt_mul_blockSize M hw
        exact hlt.1.trans_le (hle1.trans (hspace.trans hlt2.le)) |> fun h =>
          lt_of_lt_of_le hlt.1 (hle1.trans hspace) |>.trans hlt2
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
          have hstep := q.step i
          obtain ⟨hrunning, hstepM⟩ := hstep
          obtain ⟨st, hst⟩ := Option.ne_none_iff_exists'.mp hrunning
          rw [hst] at hder
          change M.ntm.Step _ _ at hstepM
          simp only [MultiTapeNTM.Step, hst] at hstepM
          obtain ⟨act, htr, hnext⟩ := hstepM
          have hlenEq : cells.length = w.length := by rw [← hrep.orig, List.length_map]
          have hbd :
              ((act.apply (q i.castSucc)).workTapePos 0).natAbs < blockSize M * cells.length := by
            rw [hlenEq, ← hnext]; exact hRunBound i.succ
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

/-- **LBA-to-context-sensitive-grammar translation**
[Mateescu and Salomaa, Section 2.4][MateescuSalomaa1997]: every linear-bounded automaton has an
equivalent context-sensitive grammar generating the exact same language. -/
theorem LinearBoundedAutomaton.exists_contextSensitiveGrammar (M : LinearBoundedAutomaton T) :
    ∃ G : PhraseStructureGrammar T, G.IsContextSensitive ∧ G.language = M.language := by
  obtain ⟨G, hnc, hlang⟩ := M.exists_noncontractingGrammar
  obtain ⟨G', hcs, hlang'⟩ := hnc.exists_contextSensitive
  exact ⟨G', hcs, hlang'.trans hlang⟩

end LBAToGrammar

end Cslib
