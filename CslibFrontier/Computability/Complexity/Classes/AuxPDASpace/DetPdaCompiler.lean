/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.AuxPDASpace.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.PushdownPassCompiler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Tactic.Space

/-!
# Deterministic pushdown query machine compiler

Compiles an abstract deterministic pushdown query machine (`DetPushdownQueryMachine`) over stack
alphabet `Option Bool` (`none` = frame delimiter, `some b` = data bit) into a native deterministic
`Turing.AuxPDA` (`Turing.AuxPDA.IsDeterministic`) preserving work-tape space up to a constant
factor.

## Main definitions

* `Cslib.Complexity.DetPdaOp`, `Cslib.Complexity.detPdaApply`: stack operations (`halt`, `stay`,
  `pop`, `pushDelim`, `pushFalse`, `pushTrue`) and their action on `List (Option Bool)`.
* `Cslib.Complexity.DetPushdownQueryMachine`: deterministic pushdown query machine over an
  abstract state space `σ` and stack alphabet `Option Bool`, with `halted`, `step`, `run`,
  `Reachable`, and `ValidStep`.

## Main results

* `Cslib.Complexity.exists_detAuxPDA_decidesInSpace`: any `DetPushdownQueryMachine` whose query,
  transition, stack-operation, and acceptance maps are computable in linear space of the encoded
  state, whose reachable states have length `O(S a)`, and whose runs halt cleanly without popping
  an empty stack compiles to a deterministic native `Turing.AuxPDA` deciding the same language in
  work space `O(S a)`.

## Implementation notes

* The compiler lowers the abstract machine through `PushdownPassCompiler` into an initializer `I`,
  a top-of-stack-indexed pass family `P top`, and a finalizer `F`, then wraps them in a native
  deterministic `AuxPDA` (`detPdaMachine`) that reads a 0-to-3-bit flag word on control tape `C`
  to perform the encoded stack operation deterministically.
* Step-level validity (non-halting and non-empty stack before `.pop`) is bundled in the
  `Prop`-valued structure `DetPushdownQueryMachine.ValidStep`.
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.MultiTapeTM
  _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput _root_.Turing.QueryMachine.Simulation

/-! ### 1. Abstract deterministic pushdown query machines -/

/-- Stack operations for a deterministic pushdown query machine over stack alphabet `Option Bool`
(`none` = frame delimiter, `some b` = bit `b`). -/
inductive DetPdaOp where
  | halt
  | stay
  | pop
  | pushDelim
  | pushFalse
  | pushTrue
  deriving DecidableEq

instance : Fintype DetPdaOp where
  elems := {.halt, .stay, .pop, .pushDelim, .pushFalse, .pushTrue}
  complete x := by cases x <;> simp

/-- Action of a `DetPdaOp` on a pushdown stack over `Option Bool`. -/
@[expose] def detPdaApply : DetPdaOp → List (Option Bool) → List (Option Bool)
  | .halt, st => st
  | .stay, st => st
  | .pop, st => st.tail
  | .pushDelim, st => none :: st
  | .pushFalse, st => some false :: st
  | .pushTrue, st => some true :: st

private def detFlagWord : DetPdaOp → List Bool
  | .halt => []
  | .stay => [false, false]
  | .pop => [false, true]
  | .pushDelim => [true, false]
  | .pushFalse => [true, true, false]
  | .pushTrue => [true, true, true]

private theorem detFlagWord_length_le (op : DetPdaOp) : (detFlagWord op).length ≤ 3 := by
  cases op <;> decide

/-- A deterministic pushdown query machine over abstract state `σ` and stack alphabet
`Option Bool`. -/
structure DetPushdownQueryMachine (σ : Type) where
  /-- Default initial state (may be overridden per input by a `start` map). -/
  init : σ
  /-- Input index queried from the current abstract state. -/
  query : σ → ℕ
  /-- Deterministic state transition given current state, queried input bit, and stack top. -/
  next : σ × Option Bool × Option (Option Bool) → σ
  /-- Stack operation (or `.halt`) encoded by the new state. -/
  pdaOp : σ → DetPdaOp
  /-- Acceptance decision read off a halted state. -/
  accept : σ → Bool

namespace DetPushdownQueryMachine

variable {σ : Type}

/-- Whether state `s` is halted (`M.pdaOp s = .halt`). -/
@[expose] def halted (M : DetPushdownQueryMachine σ) (s : σ) : Bool :=
  decide (M.pdaOp s = DetPdaOp.halt)

private def toQM (M : DetPushdownQueryMachine σ) (top : Option (Option Bool)) :
    QueryMachine σ where
  init := M.init
  query := M.query
  next p := M.next (p.1, p.2, top)
  emit _ := []
  halted := M.halted
  finish s := [M.accept s]

/-- One deterministic step of `M` on `input` from abstract state `s` and stack `st`. -/
@[expose] def step (M : DetPushdownQueryMachine σ) (input : List Bool) (s : σ)
    (st : List (Option Bool)) : σ × List (Option Bool) :=
  if M.halted s then (s, st)
  else
    let s' := M.next (s, input[M.query s]?, st.head?)
    (s', detPdaApply (M.pdaOp s') st)

/-- Iterate `M.step` for `n` steps starting from `(s, st)`. -/
@[expose] def run (M : DetPushdownQueryMachine σ) (input : List Bool) :
    ℕ → σ → List (Option Bool) → σ × List (Option Bool)
  | 0, s, st => (s, st)
  | n + 1, s, st =>
    let r := M.step input s st
    M.run input n r.1 r.2

/-- Running `m + n` steps equals running `m` steps followed by `n` steps. -/
theorem run_add (M : DetPushdownQueryMachine σ) (input : List Bool)
    (m n : ℕ) (s : σ) (st : List (Option Bool)) :
    M.run input (m + n) s st = M.run input n (M.run input m s st).1 (M.run input m s st).2 := by
  induction m generalizing s st with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add, run, run, ih]

/-- `(s, st)` is reachable from `(start, [])` on `input` in finitely many steps. -/
@[expose] def Reachable (M : DetPushdownQueryMachine σ) (input : List Bool)
    (start : σ) (s : σ) (st : List (Option Bool)) : Prop :=
  ∃ n, M.run input n start [] = (s, st)

/-- A configuration `(s, st)` takes a valid live step when `s` is not halted and any `.pop`
operation requested by the next state sees a non-empty stack. -/
structure ValidStep (M : DetPushdownQueryMachine σ) (input : List Bool)
    (s : σ) (st : List (Option Bool)) : Prop where
  /-- The current state is not halted. -/
  not_halted : M.halted s = false
  /-- If the transition requests `.pop`, the stack is non-empty. -/
  pop_nonempty : M.pdaOp (M.next (s, input[M.query s]?, st.head?)) = .pop → st ≠ []

end DetPushdownQueryMachine

/-! ### 2. Native deterministic `AuxPDA` flag-dispatch machine -/

private inductive DetPdaState (SI : Type) (SP : Option (Option Bool) → Type) (SF : Type) where
  | init (q : SI)
  | dispatch
  | pass (top : Option (Option Bool)) (q : SP top)
  | check0
  | check1 (b0 : Bool)
  | check2
  | back1
  | back1Fail
  | finish (q : SF)

private instance {SI SF : Type} {SP : Option (Option Bool) → Type}
    [Finite SI] [∀ t, Finite (SP t)] [Finite SF] :
    Finite (DetPdaState SI SP SF) :=
  Finite.of_injective
    (fun q : DetPdaState SI SP SF => match q with
      | .init q => (Sum.inl q :
          SI ⊕ (Unit ⊕ ((Σ t : Option (Option Bool), SP t) ⊕
            (Unit ⊕ (Bool ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ SF))))))))
      | .dispatch => .inr (.inl ())
      | .pass t q => .inr (.inr (.inl ⟨t, q⟩))
      | .check0 => .inr (.inr (.inr (.inl ())))
      | .check1 b0 => .inr (.inr (.inr (.inr (.inl b0))))
      | .check2 => .inr (.inr (.inr (.inr (.inr (.inl ())))))
      | .back1 => .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
      | .back1Fail => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
      | .finish q => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr q))))))))
    (by
      intro q q' h
      cases q <;> cases q' <;> simp_all)

section NativeDetPda

variable {k : ℕ} {SI SF : Type} {SP : Option (Option Bool) → Type}
  (I : MultiTapeTM k Bool SI)
  (P : (t : Option (Option Bool)) → MultiTapeTM k Bool (SP t))
  (F : MultiTapeTM k Bool SF) (C : Fin k)

private def detPdaRelabel {S S' : Type} (φ : Option S → Option S') (a : Turing.Action k Bool S) :
    AuxPDA.Action k Bool (Option Bool) S' :=
  ⟨⟨a.inputTape, a.workTapes, a.output, φ a.state⟩, .stay⟩

private def detPdaMove (move : SignType) (q : Option (DetPdaState SI SP SF))
    (sop : AuxPDA.StackOp (Option Bool)) :
    AuxPDA.Action k Bool (Option Bool) (DetPdaState SI SP SF) :=
  ⟨⟨0, Function.update (fun _ => (none, 0)) C (none, move), none, q⟩, sop⟩

private def detInitMap : Option SI → Option (DetPdaState SI SP SF) :=
  fun q => some (q.elim .check0 .init)

private def detPassMap (t : Option (Option Bool)) : Option (SP t) → Option (DetPdaState SI SP SF) :=
  fun q => some (q.elim .check0 (.pass t))

private def detFinishMap : Option SF → Option (DetPdaState SI SP SF) :=
  Option.map .finish

/-- Deterministic native `AuxPDA` executing `I`, then deterministic stack-aware passes `P top`
with 3-cell flag dispatch on tape `C`, and deterministic finalizer `F`. -/
private def detPdaMachine : AuxPDA k Bool (Option Bool) (DetPdaState SI SP SF) where
  q₀ := .init I.q₀
  Tr q inp work top act :=
    match q with
    | .init qI => act = detPdaRelabel detInitMap (I.tr qI inp work)
    | .dispatch => act = ⟨⟨0, fun _ => (none, 0), none, some (.pass top (P top).q₀)⟩, .stay⟩
    | .pass t qP => act = detPdaRelabel (detPassMap t) ((P t).tr qP inp work)
    | .check0 =>
      match work C with
      | none => act = ⟨⟨0, fun _ => (none, 0), none, some (.finish F.q₀)⟩, .stay⟩
      | some b0 => act = detPdaMove C .pos (some (.check1 b0)) .stay
    | .check1 false =>
      match work C with
      | some false => act = detPdaMove C .neg (some .dispatch) .stay
      | some true =>
        if top.isSome then act = detPdaMove C .neg (some .dispatch) .pop
        else act = detPdaMove C .neg (some (.finish F.q₀)) .stay
      | none => act = detPdaMove C .neg (some (.finish F.q₀)) .stay
    | .check1 true =>
      match work C with
      | some false => act = detPdaMove C .neg (some .dispatch) (.push none)
      | some true => act = detPdaMove C .pos (some .check2) .stay
      | none => act = detPdaMove C .neg (some (.finish F.q₀)) .stay
    | .check2 =>
      match work C with
      | some b2 => act = detPdaMove C .neg (some .back1) (.push (some b2))
      | none => act = detPdaMove C .neg (some .back1Fail) .stay
    | .back1 => act = detPdaMove C .neg (some .dispatch) .stay
    | .back1Fail => act = detPdaMove C .neg (some (.finish F.q₀)) .stay
    | .finish qF => act = detPdaRelabel detFinishMap (F.tr qF inp work)

private theorem detPdaMachine_isDeterministic : (detPdaMachine I P F C).IsDeterministic := by
  intro q inp work top act₁ act₂ h₁ h₂
  cases q with
  | check0 | check2 =>
    cases hw : work C <;> simp only [detPdaMachine, hw] at h₁ h₂ <;> exact h₁.trans h₂.symm
  | check1 b0 =>
    cases b0 <;> rcases hw : work C with _ | (_ | _) <;>
      simp only [detPdaMachine, hw] at h₁ h₂ <;>
      (try split_ifs at h₁ h₂) <;> exact h₁.trans h₂.symm
  | _ => exact h₁.trans h₂.symm

/-- Existence of a `detPdaMachine` run path from `a` to `b` whose work-tape heads stay in
`window W`. -/
private def DetPdaPath {input : List Bool} (W : ℕ)
    (a b : AuxPDA.Cfg k Bool (Option Bool) (DetPdaState SI SP SF) input) : Prop :=
  ∃ p : (detPdaMachine I P F C).RunPath input,
    p.head = a ∧ p.last = b ∧ ∀ c ∈ p, ∀ i, c.tapes.workTapePos i ∈ window W

private theorem DetPdaPath.trans {I : MultiTapeTM k Bool SI}
    {P : (t : Option (Option Bool)) → MultiTapeTM k Bool (SP t)} {F : MultiTapeTM k Bool SF}
    {C : Fin k} {input : List Bool} {W : ℕ}
    {a b c : AuxPDA.Cfg k Bool (Option Bool) (DetPdaState SI SP SF) input}
    (h₁ : DetPdaPath I P F C W a b) (h₂ : DetPdaPath I P F C W b c) :
    DetPdaPath I P F C W a c := by
  obtain ⟨p₁, h₁h, h₁l, h₁w⟩ := h₁
  obtain ⟨p₂, h₂h, h₂l, h₂w⟩ := h₂
  refine ⟨p₁.smash p₂ (h₁l.trans h₂h.symm), by rw [RelSeries.head_smash, h₁h],
    by rw [RelSeries.last_smash, h₂l], fun x hx i => ?_⟩
  rcases hx with ⟨j, rfl⟩
  refine j.addCases (m := p₁.length) (n := p₂.length + 1) (fun j₁ => ?_) (fun j₂ => ?_)
  · simpa only [RelSeries.smash, Fin.addCases_left, Function.comp_apply] using
      h₁w _ ⟨j₁.castSucc, rfl⟩ i
  · simpa only [RelSeries.smash, Fin.addCases_right] using h₂w _ ⟨j₂, rfl⟩ i

private theorem DetPdaPath.mono {I : MultiTapeTM k Bool SI}
    {P : (t : Option (Option Bool)) → MultiTapeTM k Bool (SP t)} {F : MultiTapeTM k Bool SF}
    {C : Fin k} {input : List Bool} {W₁ W₂ : ℕ}
    {a b : AuxPDA.Cfg k Bool (Option Bool) (DetPdaState SI SP SF) input}
    (h : DetPdaPath I P F C W₁ a b) (hW : W₁ ≤ W₂) : DetPdaPath I P F C W₂ a b := by
  obtain ⟨p, hh, hl, hw⟩ := h
  exact ⟨p, hh, hl, fun c hc i =>
    mem_window.mpr ((mem_window.mp (hw c hc i)).trans (by exact_mod_cast hW))⟩

private theorem detPdaPath_step {input : List Bool} {W : ℕ}
    {a b : AuxPDA.Cfg k Bool (Option Bool) (DetPdaState SI SP SF) input}
    (hs : (detPdaMachine I P F C).Step a b)
    (ha : ∀ i, a.tapes.workTapePos i ∈ window W)
    (hb : ∀ i, b.tapes.workTapePos i ∈ window W) : DetPdaPath I P F C W a b := by
  let p : (detPdaMachine I P F C).RunPath input := ⟨1, ![a, b], fun i => by
    fin_cases i
    exact hs⟩
  refine ⟨p, by simp [p, RelSeries.head], by simp [p, RelSeries.last, Fin.last], fun c hc j => ?_⟩
  rcases hc with ⟨i, rfl⟩
  fin_cases i
  · exact ha j
  · exact hb j

private theorem detPdaStep_dispatch {input : List Bool} (ws : Fin k → List Bool) (out : List Bool)
    (st : List (Option Bool)) :
    (detPdaMachine I P F C).Step ⟨wordsCfg input (some .dispatch) ws out, st⟩
      ⟨wordsCfg input (some (.pass st.head? (P st.head?).q₀)) ws out, st⟩ := by
  simp only [AuxPDA.Step, detPdaMachine, AuxPDA.Cfg.topSym, wordsCfg,
    AuxPDA.Action.apply?_eq_some_iff]
  refine ⟨_, rfl, st, rfl, AuxPDA.Cfg.ext ?_ rfl⟩
  tm_step []

private def detPdaCfgAt {input : List Bool} (C : Fin k) (ws : Fin k → List Bool)
    (out : List Bool) (q : DetPdaState SI SP SF) (pos : ℤ) :
    Turing.Cfg k Bool (DetPdaState SI SP SF) input :=
  { wordsCfg input (some q) ws out with workTapePos := Function.update (fun _ => 0) C pos }

private theorem detPdaCfgAt_zero {input : List Bool} (C : Fin k) (ws : Fin k → List Bool)
    (out : List Bool) (q : DetPdaState SI SP SF) :
    detPdaCfgAt (SI := SI) (SP := SP) (SF := SF) (input := input) C ws out q 0 =
      wordsCfg input (some q) ws out := by
  refine Turing.Cfg.ext rfl rfl rfl (funext fun j => ?_) rfl
  by_cases hj : j = C <;> simp [detPdaCfgAt, wordsCfg, hj]

private theorem detPdaMove_apply_cfgAt {input : List Bool} (C : Fin k) (ws : Fin k → List Bool)
    (out : List Bool) (q q' : DetPdaState SI SP SF) (pos : ℤ) (mv : SignType)
    (sop : AuxPDA.StackOp (Option Bool)) :
    (detPdaMove (SI := SI) (SP := SP) (SF := SF) C mv (some q') sop).tape.apply
        (detPdaCfgAt (input := input) C ws out q pos) =
      detPdaCfgAt (input := input) C ws out q' (pos + mv) := by
  refine Turing.Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_)
    (by simp [Turing.Action.apply, detPdaMove, detPdaCfgAt, wordsCfg]) <;>
    (by_cases hj : j = C <;> simp [Turing.Action.apply, detPdaMove, detPdaCfgAt, wordsCfg, hj])

private theorem detPdaCfgAt_workTapePos_mem {input : List Bool} (C : Fin k)
    (ws : Fin k → List Bool) (out : List Bool) (q : DetPdaState SI SP SF) {pos : ℤ}
    (hp : pos.natAbs ≤ 2) (i : Fin k) :
    (detPdaCfgAt (SI := SI) (SP := SP) (SF := SF) (input := input) C ws out q pos).workTapePos i ∈
      window 2 := by
  by_cases hi : i = C <;> simp [detPdaCfgAt, mem_window, hi, hp]

private theorem detPdaCfgAt_workTapeSymbols_C {input : List Bool} (ws : Fin k → List Bool)
    (out : List Bool) (q : DetPdaState SI SP SF) (pos : ℤ) (hpos : 0 ≤ pos) (op : DetPdaOp)
    (hC : ws C = detFlagWord op) :
    (detPdaCfgAt (input := input) C ws out q pos).workTapeSymbols C =
      (detFlagWord op)[pos.toNat]? := by
  cases pos with
  | ofNat n => simp [Cfg.workTapeSymbols, detPdaCfgAt, wordsCfg, tapeOfList, hC]
  | negSucc _ => omega

private theorem detPdaPath_move {input : List Bool} {ws : Fin k → List Bool} {out : List Bool}
    {q : DetPdaState SI SP SF} (q' : DetPdaState SI SP SF) {pos : ℤ} (pos' : ℤ)
    (mv : SignType) (sop : AuxPDA.StackOp (Option Bool)) {st st' : List (Option Bool)}
    (htr : (detPdaMachine I P F C).Tr q
      (detPdaCfgAt (input := input) C ws out q pos).inputSymbol
      (detPdaCfgAt (input := input) C ws out q pos).workTapeSymbols st.head?
      (detPdaMove C mv (some q') sop))
    (hp : pos.natAbs ≤ 2 := by decide) (hp' : pos'.natAbs ≤ 2 := by decide)
    (hpos : pos + mv = pos' := by rfl) (hsop : sop.apply? st = some st' := by rfl) :
    DetPdaPath I P F C 2
      ⟨detPdaCfgAt (input := input) C ws out q pos, st⟩
      ⟨detPdaCfgAt (input := input) C ws out q' pos', st'⟩ :=
  detPdaPath_step I P F C
    ⟨_, htr, AuxPDA.Action.apply?_eq_some_iff.mpr
      ⟨st', hsop, AuxPDA.Cfg.ext (by rw [detPdaMove_apply_cfgAt, hpos]) rfl⟩⟩
    (detPdaCfgAt_workTapePos_mem C ws out q hp)
    (detPdaCfgAt_workTapePos_mem C ws out q' hp')

private theorem detPdaRun_check {input : List Bool} (ws : Fin k → List Bool) (out : List Bool)
    (st : List (Option Bool)) (op : DetPdaOp) (hC : ws C = detFlagWord op)
    (hpop : op = .pop → st ≠ []) :
    DetPdaPath I P F C 2 ⟨wordsCfg input (some .check0) ws out, st⟩
      (if op = .halt then ⟨wordsCfg input (some (.finish F.q₀)) ws out, st⟩
        else ⟨wordsCfg input (some .dispatch) ws out, detPdaApply op st⟩) := by
  have hCAt (q : DetPdaState SI SP SF) (pos : ℤ) (h : 0 ≤ pos) :
      (detPdaCfgAt (input := input) C ws out q pos).workTapeSymbols C =
        (detFlagWord op)[pos.toNat]? :=
    detPdaCfgAt_workTapeSymbols_C C ws out q pos h op hC
  let mv {q pos st st'} (q' : DetPdaState SI SP SF) (pos' : ℤ) (m : SignType)
      (sop : AuxPDA.StackOp (Option Bool))
      (htr : (detPdaMachine I P F C).Tr q
        (detPdaCfgAt (input := input) C ws out q pos).inputSymbol
        (detPdaCfgAt (input := input) C ws out q pos).workTapeSymbols st.head?
        (detPdaMove C m (some q') sop) := by simp [detPdaMachine, hCAt, detFlagWord])
      (hp : pos.natAbs ≤ 2 := by decide) (hp' : pos'.natAbs ≤ 2 := by decide)
      (hpos : pos + m = pos' := by rfl) (hsop : sop.apply? st = some st' := by rfl) :=
    detPdaPath_move I P F C q' pos' m sop htr hp hp' hpos hsop
  cases op with
  | halt =>
    refine detPdaPath_step I P F C ?_ (fun _ => by simp [wordsCfg, mem_window])
      (fun _ => by simp [wordsCfg, mem_window])
    have hsym0 : (wordsCfg input (some (.check0 : DetPdaState SI SP SF)) ws out).workTapeSymbols C =
        none := by
      rw [← detPdaCfgAt_zero C, hCAt .check0 0 le_rfl]
      rfl
    exact ⟨⟨⟨0, fun _ => (none, 0), none, some (.finish F.q₀)⟩, .stay⟩,
      by simp [detPdaMachine, hsym0],
      AuxPDA.Action.apply?_eq_some_iff.mpr ⟨st, rfl, AuxPDA.Cfg.ext (by tm_step []) rfl⟩⟩
  | stay =>
    simp only [reduceCtorEq, ↓reduceIte, detPdaApply, ← detPdaCfgAt_zero C]
    exact (mv (.check1 false) 1 .pos .stay).trans (mv .dispatch 0 .neg .stay)
  | pop =>
    cases st with
    | nil => exact absurd rfl (hpop rfl)
    | cons _ _ =>
      simp only [reduceCtorEq, ↓reduceIte, detPdaApply, List.tail_cons, ← detPdaCfgAt_zero C]
      exact (mv (.check1 false) 1 .pos .stay).trans (mv .dispatch 0 .neg .pop)
  | pushDelim =>
    simp only [reduceCtorEq, ↓reduceIte, detPdaApply, ← detPdaCfgAt_zero C]
    exact (mv (.check1 true) 1 .pos .stay).trans (mv .dispatch 0 .neg (.push none))
  | pushFalse | pushTrue =>
    simp only [reduceCtorEq, ↓reduceIte, detPdaApply, ← detPdaCfgAt_zero C]
    exact (mv (.check1 true) 1 .pos .stay).trans ((mv .check2 2 .pos .stay).trans
      ((mv .back1 1 .neg (.push (some _)) (by
          simp only [detPdaMachine, hCAt .check2 2 (by decide), detFlagWord]
          rfl)).trans
        (mv .dispatch 0 .neg .stay rfl)))

end NativeDetPda

/-! ### 3. Compiling pass routines into a halting deterministic `AuxPDA` -/

private structure DetPdaRoutines {α σ : Type} (M : DetPushdownQueryMachine σ) (start : α → σ)
    (enc : α ↪ List Bool) (S : α → ℕ) where
  k : ℕ
  SI : Type
  SP : Option (Option Bool) → Type
  SF : Type
  finiteI : Finite SI
  finiteP : ∀ t, Finite (SP t)
  finiteF : Finite SF
  I : MultiTapeTM k Bool SI
  P : (t : Option (Option Bool)) → MultiTapeTM k Bool (SP t)
  F : MultiTapeTM k Bool SF
  C : Fin k
  boundary : σ → List Bool → (Fin k → List Bool)
  boundary_flag : ∀ s fl, boundary s fl C = fl
  c : ℕ
  initial_spec : ∀ a, ∃ t, TransformsTapes I
    (fun inp ws => inp = enc a ∧ ws = fun _ => [])
    (fun _ _ ws' e => ws' = boundary (start a) (detFlagWord (M.pdaOp (start a))) ∧ e = [])
    t (c * S a)
  pass_spec : ∀ a s st, M.Reachable (enc a) (start a) s st → M.halted s = false →
    ∀ fl, fl.length ≤ 3 → ∃ t, TransformsTapes (P st.head?)
      (fun inp ws => inp = enc a ∧ ws = boundary s fl)
      (fun _ _ ws' e =>
        let s' := M.next (s, (enc a)[M.query s]?, st.head?)
        ws' = boundary s' (detFlagWord (M.pdaOp s')) ∧ e = []) t (c * S a)
  final_spec : ∀ a s st, M.Reachable (enc a) (start a) s st → ∀ fl, fl.length ≤ 3 → ∃ t,
    TransformsTapes F (fun inp ws => inp = enc a ∧ ws = boundary s fl)
      (fun _ _ _ e => e = [M.accept s]) t (c * S a)

/-- Canonical `AuxPDA` configuration at a pass boundary for abstract state/stack pair `r`. -/
private def detPdaPassCfg {α σ : Type} {M : DetPushdownQueryMachine σ} {start : α → σ}
    {enc : α ↪ List Bool} {S : α → ℕ} (R : DetPdaRoutines M start enc S) (a : α)
    (q : DetPdaState R.SI R.SP R.SF) (r : σ × List (Option Bool)) :
    AuxPDA.Cfg R.k Bool (Option Bool) (DetPdaState R.SI R.SP R.SF) (enc a) :=
  ⟨wordsCfg (enc a) (some q) (R.boundary r.1 (detFlagWord (M.pdaOp r.1))) [], r.2⟩

private theorem detPda_lift_transforms {k : ℕ} {SI SF S : Type} {SP : Option (Option Bool) → Type}
    {I : MultiTapeTM k Bool SI} {P : (t : Option (Option Bool)) → MultiTapeTM k Bool (SP t)}
    {F : MultiTapeTM k Bool SF} {C : Fin k} {D : MultiTapeTM k Bool S}
    {input : List Bool} {ws : Fin k → List Bool} {st : List (Option Bool)} {t s W : ℕ}
    {Pr : List Bool → (Fin k → List Bool) → Prop}
    {Q : List Bool → (Fin k → List Bool) → (Fin k → List Bool) → List Bool → Prop}
    (φ : Option S → Option (DetPdaState SI SP SF)) (ψ : S → DetPdaState SI SP SF)
    (hφ : ∀ q, φ (some q) = some (ψ q))
    (hTr : ∀ q inp work top,
      (detPdaMachine I P F C).Tr (ψ q) inp work top (detPdaRelabel φ (D.tr q inp work)))
    (htr : TransformsTapes D Pr Q t s) (hpre : Pr input ws) (hsW : s ≤ W) :
    ∃ (ws' : Fin k → List Bool) (e' : List Bool),
      Q input ws ws' e' ∧
      DetPdaPath I P F C W
        ⟨wordsCfg input (φ (some D.q₀)) ws [], st⟩
        ⟨wordsCfg input (φ none) ws' e', st⟩ := by
  obtain ⟨ws', e', hQ, q₀, hq₀h, hq₀l, -, hq₀s⟩ := htr input ws [] hpre
  obtain ⟨q, hqh, hql, -, hqmem⟩ := q₀.exists_running (hq₀l ▸ rfl)
  have hw := MultiTapeNTM.RunPath.inWindow_of_space_le (p := q₀) (by simp [hq₀h]) hq₀s
  let p : (detPdaMachine I P F C).RunPath input := ⟨q.length, fun i => ⟨(q i).mapState φ, st⟩,
    fun i => by
      obtain ⟨hnh, hst⟩ := q.step i
      obtain ⟨qs, hqs⟩ := Option.ne_none_iff_exists'.mp hnh
      simp only [Turing.Cfg.mapState, hqs, hφ]
      refine ⟨_, hTr qs _ _ st.head?, AuxPDA.Action.apply?_eq_some_iff.mpr ⟨st, rfl, ?_⟩⟩
      congr 1
      rw [← MultiTapeTM.step_iff.mp hst, MultiTapeTM.step_of_state hqs]
      rfl⟩
  refine ⟨ws', e', hQ, p,
    by rw [show p.head = ⟨q.head.mapState φ, st⟩ from rfl, hqh, hq₀h, mapState_wordsCfg],
    by rw [show p.last = ⟨q.last.mapState φ, st⟩ from rfl, hql, hq₀l, mapState_wordsCfg,
      List.nil_append],
    fun c hc j => ?_⟩
  rcases hc with ⟨i, rfl⟩
  exact mem_window.mpr ((mem_window.mp (hw (q i) (hqmem _ ⟨i, rfl⟩) j)).trans
    (by exact_mod_cast hsW))

private theorem detPda_run_one_pass {α σ : Type}
    {M : DetPushdownQueryMachine σ} {start : α → σ} {enc : α ↪ List Bool} {S : α → ℕ}
    (R : DetPdaRoutines M start enc S) (a : α) (N m : ℕ)
    (hvp : M.ValidStep (enc a) (M.run (enc a) m (start a) []).1 (M.run (enc a) m (start a) []).2)
    (hnext_halt : m + 1 = N → M.halted (M.run (enc a) (m + 1) (start a) []).1 = true)
    (hnext_live : m + 1 ≠ N → M.halted (M.run (enc a) (m + 1) (start a) []).1 = false) :
    DetPdaPath R.I R.P R.F R.C (max (R.c * S a) 2)
      (detPdaPassCfg R a .dispatch (M.run (enc a) m (start a) []))
      (if m + 1 = N then
          detPdaPassCfg R a (.finish R.F.q₀) (M.run (enc a) (m + 1) (start a) [])
        else
          detPdaPassCfg R a .dispatch (M.run (enc a) (m + 1) (start a) [])) := by
  set rm := M.run (enc a) m (start a) []
  set s' := M.next (rm.1, (enc a)[M.query rm.1]?, rm.2.head?)
  have hrm1 : M.run (enc a) (m + 1) (start a) [] = (s', detPdaApply (M.pdaOp s') rm.2) := by
    rw [M.run_add]
    simp [DetPushdownQueryMachine.run, DetPushdownQueryMachine.step, hvp.not_halted, rm, s']
  obtain ⟨tP, hP⟩ := R.pass_spec a rm.1 rm.2 ⟨m, rfl⟩ hvp.not_halted _ (detFlagWord_length_le _)
  obtain ⟨_, _, ⟨rfl, rfl⟩, hpP⟩ :=
    detPda_lift_transforms (detPassMap rm.2.head?) (.pass rm.2.head?) (fun _ => rfl)
      (fun _ _ _ _ => rfl) hP ⟨rfl, rfl⟩ (le_max_left (R.c * S a) 2)
  have hpDisp : DetPdaPath R.I R.P R.F R.C (max (R.c * S a) 2)
      (detPdaPassCfg R a .dispatch rm)
      ⟨wordsCfg (enc a) (detPassMap rm.2.head? (some (R.P rm.2.head?).q₀))
        (R.boundary rm.1 (detFlagWord (M.pdaOp rm.1))) [], rm.2⟩ :=
    detPdaPath_step R.I R.P R.F R.C (detPdaStep_dispatch R.I R.P R.F R.C _ [] rm.2)
      (fun _ => by simp [detPdaPassCfg, wordsCfg, mem_window])
      (fun _ => by simp [wordsCfg, mem_window])
  have hpChk := (detPdaRun_check (input := enc a) R.I R.P R.F R.C
    (R.boundary s' (detFlagWord (M.pdaOp s'))) [] rm.2 (M.pdaOp s') (R.boundary_flag _ _)
    hvp.pop_nonempty).mono (le_max_right (R.c * S a) 2)
  have htot := hpDisp.trans (hpP.trans hpChk)
  by_cases hdone : m + 1 = N
  · have hhalt' : M.pdaOp s' = .halt := by
      simpa [DetPushdownQueryMachine.halted, hrm1] using hnext_halt hdone
    rw [ite_eq_left hdone, hrm1]
    simpa [hhalt', detPdaPassCfg, detPdaApply] using htot
  · have hlive' : M.pdaOp s' ≠ .halt := by
      simpa [DetPushdownQueryMachine.halted, hrm1] using hnext_live hdone
    rw [ite_eq_right hdone, hrm1]
    simpa [hlive', detPdaPassCfg] using htot

private theorem detPdaRoutines_exists_haltingPath {α σ : Type}
    {M : DetPushdownQueryMachine σ} {start : α → σ} {enc : α ↪ List Bool} {S : α → ℕ}
    (R : DetPdaRoutines M start enc S) (a : α) (N : ℕ)
    (hinit : M.pdaOp (start a) = .stay)
    (hvp : ∀ i < N, M.ValidStep (enc a) (M.run (enc a) i (start a) []).1
      (M.run (enc a) i (start a) []).2)
    (hhalt : M.halted (M.run (enc a) N (start a) []).1 = true) :
    ∃ q : (detPdaMachine R.I R.P R.F R.C).ComputationPath (enc a),
      q.last.Halted ∧ q.space ≤ R.k * (2 * max (R.c * S a) 2 + 1) ∧
      q.last.tapes.output = [M.accept (M.run (enc a) N (start a) []).1] := by
  let mach := detPdaMachine R.I R.P R.F R.C
  set W := max (R.c * S a) 2
  obtain ⟨_, hI⟩ := R.initial_spec a
  obtain ⟨_, _, ⟨rfl, rfl⟩, hpI⟩ := detPda_lift_transforms detInitMap .init
    (fun _ => rfl) (fun _ _ _ _ => rfl) hI ⟨rfl, rfl⟩ (le_max_left _ _)
  have hpChk0 : DetPdaPath R.I R.P R.F R.C W
      ⟨wordsCfg (enc a) (detInitMap none)
        (R.boundary (start a) (detFlagWord (M.pdaOp (start a)))) [], []⟩
      (detPdaPassCfg R a .dispatch (start a, [])) := by
    simpa [detInitMap, detPdaPassCfg, hinit, detPdaApply] using
      (detPdaRun_check R.I R.P R.F R.C _ [] [] (M.pdaOp (start a)) (R.boundary_flag _ _)
        (by simp [hinit])).mono (le_max_right (R.c * S a) 2)
  have hpasses : ∀ m ≤ N, DetPdaPath R.I R.P R.F R.C W
      (detPdaPassCfg R a .dispatch (start a, []))
      (if m = N then detPdaPassCfg R a (.finish R.F.q₀) (M.run (enc a) m (start a) [])
        else detPdaPassCfg R a .dispatch (M.run (enc a) m (start a) [])) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0N : 0 ≠ N := by
        rintro rfl
        simp [DetPushdownQueryMachine.halted, DetPushdownQueryMachine.run, hinit] at hhalt
      exact ⟨RelSeries.singleton _ _, rfl,
        by simp [h0N, DetPushdownQueryMachine.run, detPdaPassCfg],
        fun _ ⟨_, hj⟩ _ => hj ▸ by simp [RelSeries.singleton, wordsCfg, mem_window]⟩
    | succ m ihm =>
      intro hm
      have hpre := ihm (by omega)
      simp only [show m ≠ N by omega, ↓reduceIte] at hpre
      exact hpre.trans (detPda_run_one_pass R a N m (hvp m (by omega)) (fun h => h ▸ hhalt)
        (fun h => (hvp (m + 1) (by omega)).not_halted))
  have hpMid := hpasses N le_rfl
  simp only [↓reduceIte] at hpMid
  set rN := M.run (enc a) N (start a) []
  obtain ⟨_, hF⟩ := R.final_spec a rN.1 rN.2 ⟨N, rfl⟩ _ (detFlagWord_length_le _)
  obtain ⟨_, _, rfl, hpF⟩ := detPda_lift_transforms detFinishMap .finish
    (fun _ => rfl) (fun _ _ _ _ => rfl) hF ⟨rfl, rfl⟩ (le_max_left _ _)
  obtain ⟨pAll, hpAll_h, hpAll_l, hpAll_w⟩ := hpI.trans (hpChk0.trans (hpMid.trans hpF))
  have hpAll_head : pAll.head = mach.initCfg (enc a) := by
    rw [hpAll_h]
    exact AuxPDA.Cfg.ext (by simp [mach, detPdaMachine, detInitMap, AuxPDA.initCfg,
      AuxPDA.Cfg.init, wordsCfg, Turing.Cfg.init]) rfl
  refine ⟨⟨pAll, hpAll_head⟩, hpAll_l ▸ rfl, ?_, hpAll_l ▸ rfl⟩
  have hsum : ∑ i : Fin R.k, (AuxPDA.RunPath.visitedByTapeHead pAll i).card ≤
      ∑ _ : Fin R.k, (window W).card :=
    Finset.sum_le_sum fun i _ => Finset.card_le_card fun z hz => by
      obtain ⟨c, hc, rfl⟩ := (AuxPDA.RunPath.mem_visitedByTapeHead pAll).mp hz
      exact hpAll_w c hc i
  simpa [AuxPDA.ComputationPath.space, AuxPDA.RunPath.space, AuxPDA.RunPath.spaceUsedByTape,
    card_window] using hsum

/-- Compile a deterministic pushdown query machine via `PushdownPassCompiler`. -/
private theorem exists_detPdaRoutines {α σ : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    (M : DetPushdownQueryMachine σ)
    (hquery : ComputableInSpaceWithOutput M.query encS encNat fun s => (encS s).length)
    (hnext : ∀ top : Option (Option Bool),
      ComputableInSpaceWithOutput (fun p : σ × Option Bool => M.next (p.1, p.2, top))
        (encProd encS (encSilentOption encBool)) encS
        fun p => (encProd encS (encSilentOption encBool) p).length)
    (hpdaOp : ComputableInSpaceWithOutput M.pdaOp encS (encFinite DetPdaOp) fun s =>
      (encS s).length)
    (haccept : ComputableInSpaceWithOutput M.accept encS encBool fun s => (encS s).length)
    (start : α → σ) (S : α → ℕ) (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (hstart : ComputableInSpaceWithOutput start enc encS S)
    (hsize : ∃ c, ∀ a s st, M.Reachable (enc a) (start a) s st → (encS s).length ≤ c * S a) :
    Nonempty (DetPdaRoutines M start enc S) := by
  obtain ⟨cS, hS⟩ := hsize
  have hhalted : ComputableInSpaceWithOutput M.halted encS encBool fun s => (encS s).length := by
    have := hpdaOp
    space [DetPushdownQueryMachine.halted]
  have hflag : ComputableInSpaceWithOutput (fun p : PassState σ => detFlagWord (M.pdaOp p.state))
      (encPass encS) encBits fun p => (encPass encS p).length :=
    budget_finite (encC := encBits) detFlagWord (by
      have := hpdaOp
      space)
  let spec : Turing.QueryMachine.PassMachineSpec (Option (Option Bool)) enc encS start S := {
    qm₀ := M.toQM none, qm := M.toQM
    nextState := fun a s top => M.next (s, (enc a)[M.query s]?, top)
    flagWord := fun s => detFlagWord (M.pdaOp s), acc := M.accept
    flagBound := 3, hflagBound := by decide
    hflag_len := fun s => detFlagWord_length_le (M.pdaOp s), hqm₀_finish := fun _ => rfl
    hend := fun a s top hlive => by
      rw [QueryMachine.Simulation.streamState_passNext_length]
      simp [QueryMachine.Simulation.passEnd, QueryMachine.read, DetPushdownQueryMachine.toQM,
        show M.halted s = false by simpa [DetPushdownQueryMachine.toQM] using hlive]
    hpassNext := QueryMachine.Simulation.passNext_inSpace (M' := M.toQM none) hquery
    hpassEnd := fun top =>
      QueryMachine.Simulation.passEnd_inSpace (M' := M.toQM top) (hnext top) hhalted
    hflag, hstart
    hpassFinish := QueryMachine.Simulation.passFinish_inSpace (M' := M.toQM none)
      (haccept.of_enc_eq fun _ => rfl) }
  obtain ⟨C⟩ := Turing.QueryMachine.compile_pushdownPassTMs spec hlog cS
  exact ⟨{
    k := C.k, SI := C.SI, SP := C.SP, SF := C.SF
    finiteI := C.finiteI, finiteP := C.finiteP, finiteF := C.finiteF
    I := C.I, P := C.P, F := C.F, C := C.C, c := C.c
    boundary := fun s fl =>
      passTapes C.V C.C (delimit (encPass encS (⟨s, 0, none⟩ : PassState σ))) fl
    boundary_flag := fun _ _ => by simp [passTapes]
    initial_spec := fun a => C.initial_spec a (hS a (start a) [] ⟨0, rfl⟩)
    pass_spec := fun a s st hr hlive fl hfl =>
      let s' := M.next (s, (enc a)[M.query s]?, st.head?)
      C.pass_spec a s st.head? (hS a s st hr)
        (hS a s' (detPdaApply (M.pdaOp s') st) (let ⟨n, hn⟩ := hr; ⟨n + 1, by
          rw [M.run_add, hn]
          simp [DetPushdownQueryMachine.run, DetPushdownQueryMachine.step, hlive, s']⟩))
        hlive fl hfl
    final_spec := fun a s st hr fl hfl => C.final_spec a s (hS a s st hr) fl hfl }⟩

/-- Compile a halting, space-bounded `DetPushdownQueryMachine` into a deterministic native
`Turing.AuxPDA` deciding the same language `A` in work space `O(S a)`. -/
theorem exists_detAuxPDA_decidesInSpace {α σ : Type} {enc : α ↪ List Bool}
    {encS : σ ↪ List Bool} (M : DetPushdownQueryMachine σ)
    (hquery : ComputableInSpaceWithOutput M.query encS encNat fun s => (encS s).length)
    (hnext : ∀ top : Option (Option Bool),
      ComputableInSpaceWithOutput (fun p : σ × Option Bool => M.next (p.1, p.2, top))
        (encProd encS (encSilentOption encBool)) encS
        fun p => (encProd encS (encSilentOption encBool) p).length)
    (hpdaOp : ComputableInSpaceWithOutput M.pdaOp encS (encFinite DetPdaOp) fun s =>
      (encS s).length)
    (haccept : ComputableInSpaceWithOutput M.accept encS encBool fun s => (encS s).length)
    (start : α → σ) (S : α → ℕ) (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (hstart : ComputableInSpaceWithOutput start enc encS S)
    (hinit : ∀ a, M.pdaOp (start a) = .stay)
    (hsize : ∃ c, ∀ a s st, M.Reachable (enc a) (start a) s st → (encS s).length ≤ c * S a)
    {A : Set α}
    (hrun : ∀ a, ∃ N,
      (∀ i < N, M.ValidStep (enc a) (M.run (enc a) i (start a) []).1
        (M.run (enc a) i (start a) []).2) ∧
      M.halted (M.run (enc a) N (start a) []).1 = true ∧
      (a ∈ A ↔ M.accept (M.run (enc a) N (start a) []).1 = true)) :
    ∃ (k : ℕ) (StackSym State : Type) (_ : Finite StackSym) (_ : Finite State)
      (P : AuxPDA k Bool StackSym State) (C : ℕ),
      P.IsDeterministic ∧ P.DecidesInSpace enc A fun a => C * S a := by
  obtain ⟨R⟩ := exists_detPdaRoutines M hquery hnext hpdaOp haccept start S hlog hstart hsize
  let : Finite R.SI := R.finiteI
  let : ∀ t, Finite (R.SP t) := R.finiteP
  let : Finite R.SF := R.finiteF
  have hdet := detPdaMachine_isDeterministic R.I R.P R.F R.C
  refine ⟨R.k, Option Bool, DetPdaState R.SI R.SP R.SF, inferInstance, inferInstance,
    detPdaMachine R.I R.P R.F R.C, R.k * (2 * R.c + 5), hdet, fun a => ?_, fun a => ?_⟩
  · obtain ⟨N, hvp, hhalt, hacc⟩ := hrun a
    obtain ⟨q, hqH, hqSp, hqOut⟩ := detPdaRoutines_exists_haltingPath R a N (hinit a) hvp hhalt
    have hS1 : 1 ≤ S a := (Nat.le_add_left _ _).trans (hlog a)
    have hle : R.k * (2 * max (R.c * S a) 2 + 1) ≤ R.k * (2 * R.c + 5) * S a := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by
        rcases le_total (R.c * S a) 2 with h | h <;> simp [h] <;> nlinarith)
    exact ⟨(hdet.runsInSpace_of_haltingPath q hqH).mono (hqSp.trans hle),
      hacc.trans (by simp [hdet.accepts_iff_of_haltingPath q hqH, hqOut])⟩
  · obtain ⟨N, hvp, hhalt, -⟩ := hrun a
    obtain ⟨q, hqH, -, -⟩ := detPdaRoutines_exists_haltingPath R a N (hinit a) hvp hhalt
    exact ⟨q.time, hdet.runsInTime_of_haltingPath q hqH⟩

end Cslib.Complexity
