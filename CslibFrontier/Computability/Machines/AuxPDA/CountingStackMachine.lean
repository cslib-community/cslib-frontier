/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.AuxPDA.Counting
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.Native
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import Cslib.Computability.Machines.Turing.MultiTape.ConfigBound
import CslibFrontier.Computability.Machines.AuxPDA.BoundedSurface
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Comp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.MultiPass
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyZeroSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelOnWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.SpaceNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.OutputToTape
import CslibFrontier.Foundations.Data.Fin.Embedding
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Native compilation of stack-augmented counting query machines to `CountingAuxPDA`

Compiles an abstract stack-augmented binary-choice query machine (`Turing.CountingStackMachine`)
whose abstract states have `O(log n)` binary encodings, whose local callbacks run in workspace
linear in the encoded state, and whose branches halt within `poly(n)` abstract steps, into a single
native `Turing.CountingAuxPDA` with:

* logarithmic work-tape space `O(log n)` (stack uncharged);
* a uniform polynomial all-branches halting clock (`CountingAuxPDA.HaltsWithin`, derived from
  pigeonhole configuration counting on the deterministic `MultiTapeTM` pass routines);
* exact preservation of accepting branch counts (`CountingAuxPDA.acceptCount = countAccept`).

Unlike `Turing.NondeterministicQueryMachine.Native`, the machine inspects the top stack symbol
`Option BitStackSym` at each boundary, branches only when `branches s = true`, and executes the
state's `AuxPDA.StackOp BitStackSym` (encoded on two 1-cell flag tapes `O₁, O₂`, with empty-stack
pops clamped to `.stay` to guarantee zero underflow) at the end of every pass.

## Main definitions

* `Turing.BitStackSym`: 3-symbol binary-frame stack alphabet (`Option Bool`: `none` = delimiter,
  `some b` = bit `b`).
* `Turing.CountingStackMachine`: abstract stack-augmented counting query machine.
* `Turing.CountingStackMachine.HaltsIn`, `Turing.CountingStackMachine.countAccept`,
  `Turing.CountingStackMachine.Reachable`: abstract all-branches halting, exact accepting branch
  count, and reachable configurations.

## Main results

* `Turing.CountingStackMachine.exists_countingAuxPDA_logSpace`: end-to-end compilation from
  `ComputableInSpace` callbacks + `O(log n)` state length + `PolyBounded` abstract clock into a
  native `CountingAuxPDA` witnessing `CountsInTimeAndSpace` in `O(log n)` work space and `poly(n)`
  all-branches time.
-/

public section

namespace Turing

open MultiTapeTM QueryMachine.Simulation NondeterministicQueryMachine.Native

/-! ### 3-symbol binary-frame stack alphabet and underflow-free operations -/

/-- Elementary stack alphabet for binary-encoded stack frames: `none` delimits frames while
`some false` and `some true` store bits. -/
abbrev BitStackSym : Type := Option Bool

/-- Clamp `.pop` on an empty stack (`top = none`) to `.stay` so no transition ever underflows. -/
@[expose] def safeStackOp (op : AuxPDA.StackOp BitStackSym) (top : Option BitStackSym) :
    AuxPDA.StackOp BitStackSym :=
  match op, top with
  | .pop, none => .stay
  | _, _ => op

/-- Total stack transition corresponding to `safeStackOp`. -/
@[expose] def applySafeStackOp (op : AuxPDA.StackOp BitStackSym) (stk : List BitStackSym) :
    List BitStackSym :=
  match op, stk with
  | .stay, stk => stk
  | .push sym, stk => sym :: stk
  | .pop, [] => []
  | .pop, _ :: rest => rest

theorem apply?_safeStackOp (op : AuxPDA.StackOp BitStackSym) (stk : List BitStackSym) :
    (safeStackOp op stk.head?).apply? stk = some (applySafeStackOp op stk) := by
  cases op <;> cases stk <;> rfl

/-- First 1-cell flag word encoding `AuxPDA.StackOp BitStackSym` on work tape `O₁`. -/
@[expose] def opWord1 : AuxPDA.StackOp BitStackSym → List Bool
  | .stay => []
  | .pop => []
  | .push none => [false]
  | .push (some false) => [true]
  | .push (some true) => [true]

/-- Second 1-cell flag word encoding `AuxPDA.StackOp BitStackSym` on work tape `O₂`. -/
@[expose] def opWord2 : AuxPDA.StackOp BitStackSym → List Bool
  | .stay => []
  | .pop => [false]
  | .push none => []
  | .push (some false) => [false]
  | .push (some true) => [true]

/-- Decode a `StackOp BitStackSym` from the head symbols of tapes `(O₁, O₂)`. -/
@[expose] def decodeStackOp : Option Bool → Option Bool → AuxPDA.StackOp BitStackSym
  | none, some false => .pop
  | some false, none => .push none
  | some true, some false => .push (some false)
  | some true, some true => .push (some true)
  | _, _ => .stay

theorem decodeStackOp_opWords (op : AuxPDA.StackOp BitStackSym) :
    decodeStackOp (opWord1 op).head? (opWord2 op).head? = op := by
  cases op with
  | stay | pop => rfl
  | push sym => cases sym with | none => rfl | some b => cases b <;> rfl

theorem length_opWord1_le (op : AuxPDA.StackOp BitStackSym) : (opWord1 op).length ≤ 1 := by
  cases op with
  | stay | pop => simp [opWord1]
  | push sym => cases sym with | none => simp [opWord1] | some b => cases b <;> simp [opWord1]

theorem length_opWord2_le (op : AuxPDA.StackOp BitStackSym) : (opWord2 op).length ≤ 1 := by
  cases op with
  | stay | pop => simp [opWord2]
  | push sym => cases sym with | none => simp [opWord2] | some b => cases b <;> simp [opWord2]

/-- 1-cell continuation/branching word on tape `C`: `[]` = halted, `[false]` = deterministic step,
`[true]` = binary branching step. -/
@[expose] def contWord (halted branches : Bool) : List Bool :=
  if halted then [] else [branches]

theorem length_contWord_le (h b : Bool) : (contWord h b).length ≤ 1 := by
  cases h <;> simp [contWord]

/-- Binary encoding of `AuxPDA.StackOp BitStackSym` as `0..4`. -/
@[expose] def stackOpCode : AuxPDA.StackOp BitStackSym → ℕ
  | .stay => 0
  | .pop => 1
  | .push none => 2
  | .push (some false) => 3
  | .push (some true) => 4

theorem stackOpCode_injective : Function.Injective stackOpCode := by
  intro a b h
  cases a with
  | stay => cases b with
    | stay => rfl
    | pop => cases h
    | push s => cases s with | none => cases h | some x => cases x <;> cases h
  | pop => cases b with
    | pop => rfl
    | stay => cases h
    | push s => cases s with | none => cases h | some x => cases x <;> cases h
  | push s₁ => cases s₁ with
    | none => cases b with
      | stay | pop => cases h
      | push s₂ => cases s₂ with | none => rfl | some x => cases x <;> cases h
    | some b₁ => cases b₁ <;> cases b with
      | stay | pop => cases h
      | push s₂ => cases s₂ with
        | none => cases h
        | some b₂ => cases b₂ <;> first | rfl | cases h

/-- Canonical binary encoding of `AuxPDA.StackOp BitStackSym`. -/
@[expose] def encStackOp : AuxPDA.StackOp BitStackSym ↪ List Bool :=
  ⟨fun op => encNat (stackOpCode op), encNat.injective.comp stackOpCode_injective⟩

/-- Canonical binary encoding of `Option BitStackSym` (top of stack), using silent option encoding
(`none` as `[]`, `some x` as `true :: enc x`). -/
abbrev encTopStack : Option BitStackSym ↪ List Bool :=
  encSilentOption (encSilentOption encBool)

/-- Canonical encoding of `(readBit, topStack, choice)` passed to `CountingStackMachine.next`:
delimited `readBit` (`encSilentOption encBool`), followed by delimited `topStack` (`encTopStack`),
followed by the 1-bit `choice` (`encBool`). -/
abbrev encStepEnv : Option Bool × Option BitStackSym × Bool ↪ List Bool :=
  encProd (encSilentOption encBool) (encProd encTopStack encBool)

/-! ### Abstract stack-augmented counting query machine -/

/-- Abstract stack-augmented counting query machine over `BitStackSym`.
At each live step, the machine inspects `s`, `input[query s]?`, `stk.head?`, and (when
`branches s = true`) a binary choice `b : Bool`, transitions to `s' := next (s, read, top, b)`,
and applies `applySafeStackOp (stackOp s')` to the pushdown stack. -/
structure CountingStackMachine (σ : Type*) where
  /-- Initial state (may be overridden per input via `start`). -/
  init : σ
  /-- Queried input bit position (`none` past the end of input). -/
  query : σ → ℕ
  /-- Whether `s` is halted. -/
  halted : σ → Bool
  /-- Whether a halted state accepts (ignored while live). -/
  accept : σ → Bool
  /-- Whether a live state takes a binary branch (`true`) or a deterministic step (`false`). -/
  branches : σ → Bool
  /-- Stack operation applied upon entering state `s'`. -/
  stackOp : σ → AuxPDA.StackOp BitStackSym
  /-- Next abstract state given `(s, readBit, topStack, choice)`. -/
  next : σ × Option Bool × Option BitStackSym × Bool → σ

namespace CountingStackMachine

variable {σ : Type*} (M : CountingStackMachine σ) (input : List Bool)

/-- One step from `(s, stk)` with choice `b` (for live states). -/
@[expose] def stepState (s : σ) (stk : List BitStackSym) (b : Bool) : σ :=
  M.next (s, input[M.query s]?, stk.head?, b)

/-- Inductive all-branches halting predicate within `t` abstract steps. -/
inductive HaltsIn : ℕ → σ → List BitStackSym → Prop
  | halt {t s stk} (hh : M.halted s = true) : HaltsIn t s stk
  | det {t s stk} (hlive : M.halted s = false) (hdet : M.branches s = false)
      (hnext : HaltsIn t (M.stepState input s stk false)
        (applySafeStackOp (M.stackOp (M.stepState input s stk false)) stk)) :
      HaltsIn (t + 1) s stk
  | branch {t s stk} (hlive : M.halted s = false) (hbr : M.branches s = true)
      (hnext : ∀ b : Bool,
        HaltsIn t (M.stepState input s stk b)
          (applySafeStackOp (M.stackOp (M.stepState input s stk b)) stk)) :
      HaltsIn (t + 1) s stk

/-- Exact accepting branch count within `fuel` abstract steps. -/
@[expose] def countAccept : ℕ → σ → List BitStackSym → ℕ
  | fuel, s, stk =>
    if M.halted s then if M.accept s then 1 else 0
    else match fuel with
      | 0 => 0
      | fuel + 1 =>
        if M.branches s then
          let s0 := M.stepState input s stk false
          let s1 := M.stepState input s stk true
          countAccept fuel s0 (applySafeStackOp (M.stackOp s0) stk) +
          countAccept fuel s1 (applySafeStackOp (M.stackOp s1) stk)
        else
          let s0 := M.stepState input s stk false
          countAccept fuel s0 (applySafeStackOp (M.stackOp s0) stk)

/-- Reachable `(state, stack)` configurations starting from `(start, [])`. -/
inductive Reachable (start : σ) : σ → List BitStackSym → Prop
  | init : Reachable start start []
  | det {s stk} (h : Reachable start s stk) (hlive : M.halted s = false)
      (hdet : M.branches s = false) :
      Reachable start (M.stepState input s stk false)
        (applySafeStackOp (M.stackOp (M.stepState input s stk false)) stk)
  | branch {s stk} (h : Reachable start s stk) (hlive : M.halted s = false)
      (hbr : M.branches s = true) (b : Bool) :
      Reachable start (M.stepState input s stk b)
        (applySafeStackOp (M.stackOp (M.stepState input s stk b)) stk)

theorem HaltsIn.mono {t t' : ℕ} {s : σ} {stk : List BitStackSym}
    (h : M.HaltsIn input t s stk) (hle : t ≤ t') : M.HaltsIn input t' s stk := by
  induction h generalizing t' with
  | halt hh => exact .halt hh
  | det hlive hdet _ ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact Nat.add_right_comm _ 1 d ▸ .det hlive hdet (ih (Nat.le_add_right _ d))
  | branch hlive hbr _ ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact Nat.add_right_comm _ 1 d ▸ .branch hlive hbr fun b => ih b (Nat.le_add_right _ d)

theorem HaltsIn.countAccept_eq {t t' : ℕ} {s : σ} {stk : List BitStackSym}
    (h : M.HaltsIn input t s stk) (hle : t ≤ t') :
    M.countAccept input t' s stk = M.countAccept input t s stk := by
  induction h generalizing t' with
  | halt hh =>
    unfold countAccept
    simp only [hh, ↓reduceIte]
  | det hlive hdet _ ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_right_comm]
    simp only [countAccept, hlive, Bool.false_eq_true, ↓reduceIte, hdet]
    exact ih (Nat.le_add_right _ d)
  | branch hlive hbr _ ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_right_comm]
    simp only [countAccept, hlive, Bool.false_eq_true, ↓reduceIte, hbr]
    rw [ih false (Nat.le_add_right _ d), ih true (Nat.le_add_right _ d)]

end CountingStackMachine

/-! ### Deterministic `MultiTapeTM` pigeonhole running-time bound in a fixed window -/

section WindowTimeBound

variable {k : ℕ} {S : Type}

/-- Configurations with identical `inputPos` and `storage` step identically on `inputPos` and
`storage`. -/
private theorem step_storage_eq_of_eq (D : MultiTapeTM k Bool S) {input : List Bool}
    {c₁ c₂ : Cfg k Bool S input} (hip : c₁.inputPos = c₂.inputPos)
    (hst : c₁.storage = c₂.storage) :
    (D.step c₁).inputPos = (D.step c₂).inputPos ∧ (D.step c₁).storage = (D.step c₂).storage := by
  have hst' : c₁.state = c₂.state := congrArg Storage.state hst
  have hwt : c₁.workTapes = c₂.workTapes := congrArg Storage.workTapes hst
  have hwp : c₁.workTapePos = c₂.workTapePos := congrArg Storage.workTapePos hst
  cases hs : c₁.state with
  | none =>
    have hs2 : c₂.state = none := hst'.symm.trans hs
    have h1 : D.step c₁ = c₁ := MultiTapeTM.step_iff.mp (by simp [MultiTapeNTM.Step, hs])
    have h2 : D.step c₂ = c₂ := MultiTapeTM.step_iff.mp (by simp [MultiTapeNTM.Step, hs2])
    rw [h1, h2]
    exact ⟨hip, hst⟩
  | some q =>
    have hs2 : c₂.state = some q := hst'.symm.trans hs
    rw [MultiTapeTM.step_of_state hs, MultiTapeTM.step_of_state hs2]
    have hin : c₁.inputSymbol = c₂.inputSymbol := by simp [Cfg.inputSymbol, hip]
    have hws : c₁.workTapeSymbols = c₂.workTapeSymbols := by
      funext i; simp [Cfg.workTapeSymbols, hwt, hwp]
    rw [hin, hws]
    refine ⟨by simp [Action.apply, hip], ?_⟩
    apply Storage.ext
    · rfl
    · funext i z
      simp only [Cfg.storage, Action.apply_workTapes, hwt, hwp]
    · funext i
      simp only [Cfg.storage, Action.apply, hwp]

private theorem runFrom_storage_eq_of_eq (D : MultiTapeTM k Bool S) {input : List Bool}
    (d : ℕ) {c₁ c₂ : Cfg k Bool S input} (hip : c₁.inputPos = c₂.inputPos)
    (hst : c₁.storage = c₂.storage) :
    (D.runFrom c₁ d).inputPos = (D.runFrom c₂ d).inputPos ∧
      (D.runFrom c₁ d).storage = (D.runFrom c₂ d).storage := by
  induction d with
  | zero => exact ⟨hip, hst⟩
  | succ d ih =>
    simp only [MultiTapeTM.runFrom, Function.iterate_succ_apply']
    exact step_storage_eq_of_eq D ih.1 ih.2

private theorem runningPath_eq_runFrom (D : MultiTapeTM k Bool S) {input : List Bool}
    (q : RelSeries (D.runningStepRel input)) (i : Fin (q.length + 1)) (d : ℕ)
    (hd : i.val + d < q.length + 1) :
    q ⟨i.val + d, hd⟩ = D.runFrom (q i) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hstep := q.step ⟨i.val + d, by omega⟩
    have hdet : q ⟨i.val + (d + 1), hd⟩ = D.step (q ⟨i.val + d, by omega⟩) := by
      have h1 : (⟨i.val + (d + 1), hd⟩ : Fin (q.length + 1)) =
          (⟨i.val + d, by omega⟩ : Fin q.length).succ := Fin.ext (by simp; omega)
      rw [h1]
      exact (MultiTapeTM.step_iff.mp hstep.2).symm
    simp only [MultiTapeTM.runFrom, Function.iterate_succ_apply']
    rw [hdet, ih (by omega)]
    rfl

private theorem runningPath_cell_none_outside (D : MultiTapeTM k Bool S) {input : List Bool} {s : ℕ}
    (q : RelSeries (D.runningStepRel input))
    (hwin : ∀ c ∈ q, ∀ j, c.workTapePos j ∈ window s)
    (hhead : ∀ j z, z ∉ window s → q.head.workTapes j z = none)
    (n : Fin (q.length + 1)) (j : Fin k) (z : ℤ) (hz : z ∉ window s) :
    (q n).workTapes j z = none := by
  rcases n with ⟨n, hn⟩
  induction n with
  | zero => exact hhead j z hz
  | succ n ih =>
    have hstep := q.step ⟨n, by omega⟩
    have hpos : (q ⟨n, by omega⟩).workTapePos j ∈ window s := hwin _ ⟨⟨n, by omega⟩, rfl⟩ j
    have hne : z ≠ (q ⟨n, by omega⟩).workTapePos j := fun heq => hz (heq ▸ hpos)
    have hdet : q ⟨n + 1, hn⟩ = D.step (q ⟨n, by omega⟩) :=
      (MultiTapeTM.step_iff.mp hstep.2).symm
    have hprev := ih (by omega)
    rcases hs : (q ⟨n, by omega⟩).state with _ | state
    · exact absurd hs hstep.1
    · rw [hdet, MultiTapeTM.step_workTapes_of_state hs j]
      cases ((D.tr state (q ⟨n, by omega⟩).inputSymbol
        (q ⟨n, by omega⟩).workTapeSymbols).workTapes j).1 with
      | none => exact hprev
      | some sym => simp [Function.update_of_ne hne, hprev]

/-- **Deterministic window pigeonhole bound**: any halted running path of a finite-state
deterministic `MultiTapeTM` whose heads stay in `window s` and whose initial non-blank cells lie in
`window s` has length at most `(n + 2) * (|S| + 1) * (3 ^ (2*s + 1))^k * (2*s + 1)^k`. -/
theorem runningLength_le_of_inWindow [Fintype S] (D : MultiTapeTM k Bool S) {input : List Bool}
    {s : ℕ} (q : RelSeries (D.runningStepRel input)) (hhalt : q.last.Halted)
    (hwin : ∀ c ∈ q, ∀ j, c.workTapePos j ∈ window s)
    (hhead : ∀ j z, z ∉ window s → q.head.workTapes j z = none) :
    q.length ≤ (input.length + 2) * (Fintype.card S + 1) *
      (3 ^ (2 * s + 1)) ^ k * (2 * s + 1) ^ k := by
  have hfits (n : Fin (q.length + 1)) : (q n).storage.FitsIn (fun _ => s) := by
    refine ⟨fun j => mem_window.mp (hwin _ ⟨n, rfl⟩ j), fun j z hne => ?_⟩
    by_contra hout
    exact hne (runningPath_cell_none_outside D q hwin hhead n j z (mt mem_window.mp hout))
  let proj : Fin q.length → Fin (input.length + 2) × BoundedStorage Bool S (fun _ => s) :=
    fun i => ((q i.castSucc).inputPos, (q i.castSucc).storage.toBounded (fun _ => s))
  have hno_dup (a b : Fin q.length) (hlt : a.val < b.val) (hab : proj a = proj b) : False := by
    have haLt : a.val < q.length := a.isLt
    have hbLt : b.val < q.length := b.isLt
    obtain ⟨hip, hbd⟩ := Prod.mk.inj hab
    have hst : (q a.castSucc).storage = (q b.castSucc).storage :=
      Storage.toBounded_injOn (fun _ => s) (hfits a.castSucc) (hfits b.castSucc) hbd
    set period := b.val - a.val with hper_def
    have hper_pos : 0 < period := by omega
    have hstep_per : ∀ m : ℕ,
        (D.runFrom (q a.castSucc) (m + period)).inputPos =
          (D.runFrom (q a.castSucc) m).inputPos ∧
        (D.runFrom (q a.castSucc) (m + period)).storage =
          (D.runFrom (q a.castSucc) m).storage := by
      intro m
      have hrunB : D.runFrom (q a.castSucc) period = q b.castSucc := by
        have hlt1 : a.castSucc.val + period < q.length + 1 := by
          simp only [Fin.val_castSucc]; omega
        have := runningPath_eq_runFrom D q a.castSucc period hlt1
        have hidx : (⟨a.castSucc.val + period, hlt1⟩ : Fin (q.length + 1)) = b.castSucc :=
          Fin.ext (by simp [period]; omega)
        rw [hidx] at this
        exact this.symm
      rw [Nat.add_comm m period, MultiTapeTM.runFrom_add, hrunB]
      exact runFrom_storage_eq_of_eq D m hip.symm hst.symm
    have hmod : ∀ d : ℕ,
        (D.runFrom (q a.castSucc) d).storage.state =
          (D.runFrom (q a.castSucc) (d % period)).storage.state := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        by_cases hdp : d < period
        · rw [Nat.mod_eq_of_lt hdp]
        · have hge : period ≤ d := Nat.not_lt.mp hdp
          have hsub : d - period < d := Nat.sub_lt (by omega) hper_pos
          have h1 := congrArg Storage.state (hstep_per (d - period)).2
          rw [Nat.sub_add_cancel hge] at h1
          rw [h1, ih (d - period) hsub, Nat.mod_eq_sub_mod hge]
    set rem := (q.length - a.val) % period
    have hremLt : rem < period := Nat.mod_lt _ hper_pos
    have hlast_eq : q.last = D.runFrom (q a.castSucc) (q.length - a.val) := by
      have hlt2 : a.castSucc.val + (q.length - a.val) < q.length + 1 := by
        simp only [Fin.val_castSucc]; omega
      have := runningPath_eq_runFrom D q a.castSucc (q.length - a.val) hlt2
      have hidx : (⟨a.castSucc.val + (q.length - a.val), hlt2⟩ : Fin (q.length + 1)) =
          Fin.last q.length := Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_last]; omega)
      rw [hidx] at this
      exact this
    have hrem_eq : q ⟨a.val + rem, by omega⟩ = D.runFrom (q a.castSucc) rem := by
      have hlt3 : a.castSucc.val + rem < q.length + 1 := by simp only [Fin.val_castSucc]; omega
      simpa only [Fin.val_castSucc] using runningPath_eq_runFrom D q a.castSucc rem hlt3
    have hst_last : q.last.state = (q ⟨a.val + rem, by omega⟩).state := by
      change q.last.storage.state = (q ⟨a.val + rem, by omega⟩).storage.state
      rw [hlast_eq, hrem_eq]
      exact hmod (q.length - a.val)
    exact (q.step ⟨a.val + rem, by omega⟩).1 (hst_last.symm.trans hhalt)
  have hinj : Function.Injective proj := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hno_dup a b hlt hab
    · exact hno_dup b a hlt hab.symm
  have hcard := Fintype.card_le_of_injective proj hinj
  have hwinCard : Fintype.card (window s) = 2 * s + 1 := by
    rw [Fintype.card_coe]; dsimp only [window]; rw [Int.card_Icc]; omega
  simp only [Fintype.card_fin, Fintype.card_prod, BoundedStorage, Fintype.card_option,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, hwinCard, Fintype.card_bool] at hcard
  calc q.length
      ≤ (input.length + 2) * ((Fintype.card S + 1) * ((3 ^ (2 * s + 1)) ^ k * (2 * s + 1) ^ k)) :=
        hcard
    _ = (input.length + 2) * (Fintype.card S + 1) * (3 ^ (2 * s + 1)) ^ k * (2 * s + 1) ^ k := by
        ring

private theorem polynomiallyBounded_windowTime (k mS c : ℕ) :
    Cslib.PolynomiallyBounded fun n =>
      (n + 2) * (mS + 1) * (3 ^ (2 * (c * (Nat.log2 n + 1)) + 1)) ^ k *
        (2 * (c * (Nat.log2 n + 1)) + 1) ^ k :=
  (AuxPDA.boundedSurfaceCard_log_polynomiallyBounded 0 mS k c).mono_of_le fun n => by
    have h :
        (n + 2) * (mS + 1) * (3 ^ (2 * (c * (Nat.log2 n + 1)) + 1)) ^ k *
          (2 * (c * (Nat.log2 n + 1)) + 1) ^ k * 3 =
          AuxPDA.boundedSurfaceCard 0 mS k n (c * (Nat.log2 n + 1)) := by
      unfold AuxPDA.boundedSurfaceCard
      ring
    dsimp only
    rw [← h]
    exact Nat.le_mul_of_pos_right _ (by decide)

end WindowTimeBound

/-! ### Native `CountingAuxPDA` control and exact step-by-step simulation -/

namespace StackNative

/-- Native finite control for a compiled `CountingStackMachine`. -/
inductive State (SI : Type) (SP : Option BitStackSym → Bool → Type) (SF : Type) where
  | init (q : SI)
  | check
  | pass (top : Option BitStackSym) (choice : Bool) (q : SP top choice)
  | applyOp
  | finish (q : SF)

instance {SI SF : Type} {SP : Option BitStackSym → Bool → Type}
    [Finite SI] [∀ top b, Finite (SP top b)] [Finite SF] :
    Finite (State SI SP SF) :=
  Finite.of_injective
    (fun q : State SI SP SF => match q with
      | .init q => (Sum.inl q : SI ⊕ (Unit ⊕ ((Σ p : Option BitStackSym × Bool, SP p.1 p.2) ⊕
          (Unit ⊕ SF))))
      | .check => .inr (.inl ())
      | .pass top b q => .inr (.inr (.inl ⟨(top, b), q⟩))
      | .applyOp => .inr (.inr (.inr (.inl ())))
      | .finish q => .inr (.inr (.inr (.inr q))))
    (by intro q q' h; cases q <;> cases q' <;> simp_all)

variable {k : ℕ} {SI SF : Type} {SP : Option BitStackSym → Bool → Type}
  (I : MultiTapeTM k Bool SI)
  (P : (top : Option BitStackSym) → (b : Bool) → MultiTapeTM k Bool (SP top b))
  (F : MultiTapeTM k Bool SF) (C O₁ O₂ : Fin k)

private def initState : Option SI → Option (State SI SP SF) :=
  fun q => some (q.elim .check .init)

private def passState (top : Option BitStackSym) (b : Bool) :
    Option (SP top b) → Option (State SI SP SF) :=
  fun q => some (q.elim .applyOp (.pass top b))

private def finishState : Option SF → Option (State SI SP SF) := Option.map .finish

/-- The compiled native `CountingAuxPDA`. Every transition occurrence is underflow-free. -/
noncomputable def countingAuxPDA : CountingAuxPDA k Bool BitStackSym (State SI SP SF) where
  q₀ := .init I.q₀
  tr q input work top :=
    match q with
    | .init q => [⟨relabelAction initState (I.tr q input work), .stay⟩]
    | .check =>
      match work C with
      | none => [⟨routeAction (some (.finish F.q₀)), .stay⟩]
      | some false => [⟨routeAction (some (.pass top false (P top false).q₀)), .stay⟩]
      | some true =>
        [⟨routeAction (some (.pass top false (P top false).q₀)), .stay⟩,
         ⟨routeAction (some (.pass top true (P top true).q₀)), .stay⟩]
    | .pass top' b q => [⟨relabelAction (passState top' b) ((P top' b).tr q input work), .stay⟩]
    | .applyOp =>
      [⟨routeAction (some .check), safeStackOp (decodeStackOp (work O₁) (work O₂)) top⟩]
    | .finish q => [⟨relabelAction finishState (F.tr q input work), .stay⟩]

private theorem auxStep_apply_list {input : List Bool}
    {cfg : AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input}
    {pairs : List (AuxPDA.Action k Bool BitStackSym (State SI SP SF) ×
      AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input)}
    (hne : pairs ≠ [])
    (hactions : (countingAuxPDA I P F C O₁ O₂).actions cfg = pairs.map Prod.fst)
    (happly : ∀ p ∈ pairs, p.1.apply? cfg = some p.2) :
    (∀ c', (countingAuxPDA I P F C O₁ O₂).toAuxPDA.Step cfg c' ↔ c' ∈ pairs.map Prod.snd) ∧
    (∀ fuel, (∀ p ∈ pairs, (countingAuxPDA I P F C O₁ O₂).HaltsWithin fuel p.2) →
      (countingAuxPDA I P F C O₁ O₂).HaltsWithin (fuel + 1) cfg) ∧
    (∀ fuel, (countingAuxPDA I P F C O₁ O₂).acceptCount (fuel + 1) cfg =
      (pairs.map fun p => (countingAuxPDA I P F C O₁ O₂).acceptCount fuel p.2).sum) := by
  let A := countingAuxPDA I P F C O₁ O₂
  have hlive : ¬cfg.Halted := by
    intro hh
    rw [A.actions_of_halted hh] at hactions
    exact hne (List.map_eq_nil_iff.mp hactions.symm)
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hlive
  have hlen : (A.actions cfg).length = pairs.length := by rw [hactions, List.length_map]
  have hact_get (i : ℕ) (hi : i < (A.actions cfg).length) :
      (A.actions cfg)[i].apply? cfg = some (pairs[i]'(hlen ▸ hi)).2 := by
    have heq : (A.actions cfg)[i] = (pairs[i]'(hlen ▸ hi)).1 := by simp [A, hactions]
    rw [heq]
    exact happly _ (List.getElem_mem (hlen ▸ hi))
  refine ⟨fun c' => ?_, fun fuel hall => ?_, fun fuel => ?_⟩
  · rw [A.step_toAuxPDA_iff hlive]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨hlt, ha⟩ := (A.step?_eq_some_iff _ _ _).mp hi
      rw [hact_get i hlt, Option.some.injEq] at ha
      exact List.mem_map.mpr ⟨pairs[i]'(hlen ▸ hlt), List.getElem_mem _, ha⟩
    · intro hc'
      obtain ⟨p, hmem, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨i, hi, hp⟩ := List.getElem_of_mem hmem
      refine ⟨i, (A.step?_eq_some_iff _ _ _).mpr ⟨hlen.symm ▸ hi, ?_⟩⟩
      rw [hact_get i (hlen.symm ▸ hi), hp]
  · refine CountingAuxPDA.HaltsWithin.step (by rw [hactions]; simp [hne]) (fun idx => ?_)
      (fun idx nextCfg hnext => ?_)
    · rw [hact_get idx.val idx.isLt]
      rfl
    · rw [hact_get idx.val idx.isLt, Option.some.injEq] at hnext
      exact hnext ▸ hall _ (List.getElem_mem (hlen ▸ idx.isLt))
  · unfold CountingAuxPDA.acceptCount
    rw [CountingAuxPDA.branchCount_succ _ _ _ _ q hq]
    trans ∑ idx : Fin pairs.length, A.acceptCount fuel (pairs[idx.val]).2
    · refine Fintype.sum_equiv (finCongr hlen) _ _ fun idx => ?_
      rw [hact_get idx.val idx.isLt]
      rfl
    · rw [← List.sum_ofFn]
      congr 1
      exact List.ext_getElem (by simp) fun i h₁ h₂ => by simp [A, CountingAuxPDA.acceptCount]

private theorem auxStep_apply_single {input : List Bool}
    {cfg next : AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input}
    {act : AuxPDA.Action k Bool BitStackSym (State SI SP SF)}
    (hactions : (countingAuxPDA I P F C O₁ O₂).actions cfg = [act])
    (happly : act.apply? cfg = some next) :
    (∀ c', (countingAuxPDA I P F C O₁ O₂).toAuxPDA.Step cfg c' ↔ c' = next) ∧
    (∀ fuel, (countingAuxPDA I P F C O₁ O₂).HaltsWithin fuel next →
      (countingAuxPDA I P F C O₁ O₂).HaltsWithin (fuel + 1) cfg) ∧
    (∀ fuel, (countingAuxPDA I P F C O₁ O₂).acceptCount (fuel + 1) cfg =
      (countingAuxPDA I P F C O₁ O₂).acceptCount fuel next) := by
  have h := auxStep_apply_list I P F C O₁ O₂ (pairs := [(act, next)]) (by simp)
    (by simpa using hactions) (by simpa using happly)
  exact ⟨fun c' => by simpa using h.1 c', fun fuel hn => h.2.1 fuel (by simpa using hn),
    fun fuel => by simpa using h.2.2 fuel⟩

private theorem auxStep_apply_pair {input : List Bool}
    {cfg next0 next1 : AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input}
    {act0 act1 : AuxPDA.Action k Bool BitStackSym (State SI SP SF)}
    (hactions : (countingAuxPDA I P F C O₁ O₂).actions cfg = [act0, act1])
    (happly0 : act0.apply? cfg = some next0) (happly1 : act1.apply? cfg = some next1) :
    (∀ c', (countingAuxPDA I P F C O₁ O₂).toAuxPDA.Step cfg c' ↔ c' = next0 ∨ c' = next1) ∧
    (∀ fuel, (countingAuxPDA I P F C O₁ O₂).HaltsWithin fuel next0 →
      (countingAuxPDA I P F C O₁ O₂).HaltsWithin fuel next1 →
      (countingAuxPDA I P F C O₁ O₂).HaltsWithin (fuel + 1) cfg) ∧
    (∀ fuel, (countingAuxPDA I P F C O₁ O₂).acceptCount (fuel + 1) cfg =
      (countingAuxPDA I P F C O₁ O₂).acceptCount fuel next0 +
      (countingAuxPDA I P F C O₁ O₂).acceptCount fuel next1) := by
  have h := auxStep_apply_list I P F C O₁ O₂ (pairs := [(act0, next0), (act1, next1)]) (by simp)
    (by simpa using hactions) fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption
  exact ⟨fun c' => by simpa using h.1 c',
    fun fuel h0 h1 => h.2.1 fuel fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption,
    fun fuel => by simpa [add_zero] using h.2.2 fuel⟩

private lemma apply?_routeAction {input : List Bool} (q q' : Option (State SI SP SF))
    (ws : Fin k → List Bool) (out : List Bool) (op : AuxPDA.StackOp BitStackSym)
    (stk : List BitStackSym) :
    (⟨routeAction q', safeStackOp op stk.head?⟩ :
        AuxPDA.Action k Bool BitStackSym (State SI SP SF)).apply?
      ⟨wordsCfg input q ws out, stk⟩ =
      some ⟨wordsCfg input q' ws out, applySafeStackOp op stk⟩ := by
  rw [AuxPDA.Action.apply?, apply?_safeStackOp, Option.map_some, apply_routeAction,
    withState_wordsCfg]

private lemma apply?_routeAction_stay {input : List Bool} (q q' : Option (State SI SP SF))
    (ws : Fin k → List Bool) (out : List Bool) (stk : List BitStackSym) :
    (⟨routeAction q', .stay⟩ :
        AuxPDA.Action k Bool BitStackSym (State SI SP SF)).apply?
      ⟨wordsCfg input q ws out, stk⟩ =
      some ⟨wordsCfg input q' ws out, stk⟩ := by
  rw [AuxPDA.Action.apply?, AuxPDA.StackOp.apply?_stay, Option.map_some, apply_routeAction,
    withState_wordsCfg]

/-- Helper running a deterministic `MultiTapeTM` prefix inside `countingAuxPDA` with constant stack
`stk`, propagating `HaltsWithin`, `acceptCount`, and exact `toAuxPDA.RunPath` prefix agreement. -/
private theorem run_det_routine {S : Type} {input : List Bool}
    (D : MultiTapeTM k Bool S) (φ : Option S → Option (State SI SP SF))
    (hstep_act : ∀ (c : Cfg k Bool S input) (_hlive : ¬c.Halted) (stk : List BitStackSym),
      ∃ act, (countingAuxPDA I P F C O₁ O₂).actions ⟨c.mapState φ, stk⟩ = [act] ∧
        act.apply? ⟨c.mapState φ, stk⟩ = some ⟨(D.step c).mapState φ, stk⟩)
    (q : RelSeries (D.runningStepRel input)) (stk : List BitStackSym) :
    (∀ fuel, (countingAuxPDA I P F C O₁ O₂).HaltsWithin fuel ⟨q.last.mapState φ, stk⟩ →
      (countingAuxPDA I P F C O₁ O₂).HaltsWithin (q.length + fuel) ⟨q.head.mapState φ, stk⟩) ∧
    (∀ fuel, (countingAuxPDA I P F C O₁ O₂).acceptCount (q.length + fuel) ⟨q.head.mapState φ, stk⟩ =
      (countingAuxPDA I P F C O₁ O₂).acceptCount fuel ⟨q.last.mapState φ, stk⟩) ∧
    (∀ (p : (countingAuxPDA I P F C O₁ O₂).toAuxPDA.RunPath input),
      p.head = ⟨q.head.mapState φ, stk⟩ →
      ∀ n (hn : n < p.length + 1) (hq : n < q.length + 1),
        p ⟨n, hn⟩ = ⟨(q ⟨n, hq⟩).mapState φ, stk⟩) := by
  have hsingle (c : Cfg k Bool S input) (hlive : ¬c.Halted) :=
    let ⟨act, ha, happ⟩ := hstep_act c hlive stk
    auxStep_apply_single I P F C O₁ O₂ ha happ
  refine ⟨?_, ?_, ?_⟩
  · intro fuel hlast
    induction q using RelSeries.inductionOn with
    | singleton c => simpa using hlast
    | cons q c hrel ih =>
      have hdet := MultiTapeTM.step_iff.mp hrel.2
      rw [RelSeries.cons_length, RelSeries.head_cons, Nat.add_right_comm]
      exact (hsingle c hrel.1).2.1 _ (by simpa only [hdet] using ih (by simpa using hlast))
  · intro fuel
    induction q using RelSeries.inductionOn with
    | singleton c => simp
    | cons q c hrel ih =>
      have hdet := MultiTapeTM.step_iff.mp hrel.2
      rw [RelSeries.cons_length, RelSeries.head_cons, RelSeries.last_cons, Nat.add_right_comm]
      rw [(hsingle c hrel.1).2.2 _]
      simpa only [hdet] using ih
  · intro p hhead n hn hq
    induction n with
    | zero => exact hhead
    | succ n ih =>
      have hrel := q.step ⟨n, by omega⟩
      have hdet : D.step (q ⟨n, by omega⟩) = q ⟨n + 1, hq⟩ := MultiTapeTM.step_iff.mp hrel.2
      have hstep : (countingAuxPDA I P F C O₁ O₂).toAuxPDA.Step
          (p ⟨n, by omega⟩) (p ⟨n + 1, hn⟩) := p.step ⟨n, by omega⟩
      rw [ih (by omega) (by omega)] at hstep
      have hres := ((hsingle _ hrel.1).1 _).mp hstep
      exact hres.trans (congrArg (fun x : Cfg k Bool S input =>
        (⟨x.mapState φ, stk⟩ : AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input)) hdet)

private theorem relabel_step_act {S : Type} {input : List Bool}
    (D : MultiTapeTM k Bool S) (φ : Option S → Option (State SI SP SF))
    (c : Cfg k Bool S input) (hlive : ¬c.Halted) (stk : List BitStackSym)
    (hact : ∀ q : S, c.state = some q →
      (countingAuxPDA I P F C O₁ O₂).actions ⟨c.mapState φ, stk⟩ =
        [⟨relabelAction φ (D.tr q c.inputSymbol c.workTapeSymbols), .stay⟩]) :
    ∃ act, (countingAuxPDA I P F C O₁ O₂).actions ⟨c.mapState φ, stk⟩ = [act] ∧
      act.apply? ⟨c.mapState φ, stk⟩ = some ⟨(D.step c).mapState φ, stk⟩ := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hlive
  refine ⟨_, hact q hq, ?_⟩
  rw [AuxPDA.Action.apply?, AuxPDA.StackOp.apply?_stay, Option.map_some,
    MultiTapeTM.step_of_state hq]
  rfl

private theorem init_step_act {input : List Bool} (c : Cfg k Bool SI input) (hlive : ¬c.Halted)
    (stk : List BitStackSym) :
    ∃ act, (countingAuxPDA I P F C O₁ O₂).actions ⟨c.mapState initState, stk⟩ = [act] ∧
      act.apply? ⟨c.mapState initState, stk⟩ = some ⟨(I.step c).mapState initState, stk⟩ :=
  relabel_step_act I P F C O₁ O₂ I initState c hlive stk fun q hq => by
    simp only [CountingAuxPDA.actions, countingAuxPDA, Cfg.mapState, initState, hq,
      Option.elim_some]
    rfl

private theorem pass_step_act {input : List Bool} (top : Option BitStackSym) (b : Bool)
    (c : Cfg k Bool (SP top b) input) (hlive : ¬c.Halted) (stk : List BitStackSym) :
    ∃ act, (countingAuxPDA I P F C O₁ O₂).actions ⟨c.mapState (passState top b), stk⟩ = [act] ∧
      act.apply? ⟨c.mapState (passState top b), stk⟩ =
        some ⟨((P top b).step c).mapState (passState top b), stk⟩ :=
  relabel_step_act I P F C O₁ O₂ (P top b) (passState top b) c hlive stk fun q hq => by
    simp only [CountingAuxPDA.actions, countingAuxPDA, Cfg.mapState, passState, hq,
      Option.elim_some]
    rfl

private theorem finish_step_act {input : List Bool} (c : Cfg k Bool SF input) (hlive : ¬c.Halted)
    (stk : List BitStackSym) :
    ∃ act, (countingAuxPDA I P F C O₁ O₂).actions ⟨c.mapState finishState, stk⟩ = [act] ∧
      act.apply? ⟨c.mapState finishState, stk⟩ = some ⟨(F.step c).mapState finishState, stk⟩ :=
  relabel_step_act I P F C O₁ O₂ F finishState c hlive stk fun q hq => by
    simp only [CountingAuxPDA.actions, countingAuxPDA, Cfg.mapState, finishState, hq,
      Option.map_some]
    rfl

private theorem check_actions_none {input : List Bool} {ws : Fin k → List Bool} {out : List Bool}
    (hC : ws C = []) (stk : List BitStackSym) :
    (countingAuxPDA I P F C O₁ O₂).actions ⟨wordsCfg input (some .check) ws out, stk⟩ =
      [⟨routeAction (some (.finish F.q₀)), .stay⟩] := by
  simp [CountingAuxPDA.actions, countingAuxPDA, wordsCfg, Cfg.workTapeSymbols, tapeOfList_zero, hC]

private theorem check_actions_false {input : List Bool} {ws : Fin k → List Bool} {out : List Bool}
    (hC : ws C = [false]) (stk : List BitStackSym) :
    (countingAuxPDA I P F C O₁ O₂).actions ⟨wordsCfg input (some .check) ws out, stk⟩ =
      [⟨routeAction (some (.pass stk.head? false (P stk.head? false).q₀)), .stay⟩] := by
  simp [CountingAuxPDA.actions, countingAuxPDA, wordsCfg, Cfg.workTapeSymbols, tapeOfList_zero,
    AuxPDA.Cfg.topSym, hC]

private theorem check_actions_true {input : List Bool} {ws : Fin k → List Bool} {out : List Bool}
    (hC : ws C = [true]) (stk : List BitStackSym) :
    (countingAuxPDA I P F C O₁ O₂).actions ⟨wordsCfg input (some .check) ws out, stk⟩ =
      [⟨routeAction (some (.pass stk.head? false (P stk.head? false).q₀)), .stay⟩,
       ⟨routeAction (some (.pass stk.head? true (P stk.head? true).q₀)), .stay⟩] := by
  simp [CountingAuxPDA.actions, countingAuxPDA, wordsCfg, Cfg.workTapeSymbols, tapeOfList_zero,
    AuxPDA.Cfg.topSym, hC]

private theorem applyOp_actions {input : List Bool} {ws : Fin k → List Bool} {out : List Bool}
    {op : AuxPDA.StackOp BitStackSym}
    (hO1 : ws O₁ = opWord1 op) (hO2 : ws O₂ = opWord2 op) (stk : List BitStackSym) :
    (countingAuxPDA I P F C O₁ O₂).actions ⟨wordsCfg input (some .applyOp) ws out, stk⟩ =
      [⟨routeAction (some .check), safeStackOp op stk.head?⟩] := by
  simp only [CountingAuxPDA.actions, countingAuxPDA, wordsCfg, Cfg.workTapeSymbols,
    tapeOfList_zero, AuxPDA.Cfg.topSym, hO1, hO2, decodeStackOp_opWords]

/-- Every work-tape position along an `AuxPDA.RunPath` lies in `window s`. -/
private def AuxInWindow {input : List Bool}
    (p : (countingAuxPDA I P F C O₁ O₂).toAuxPDA.RunPath input) (s : ℕ) : Prop :=
  ∀ c ∈ p, ∀ i : Fin k, c.tapes.workTapePos i ∈ window s

private theorem auxSpace_le_of_inWindow {input : List Bool}
    {p : (countingAuxPDA I P F C O₁ O₂).toAuxPDA.RunPath input} {s : ℕ}
    (h : AuxInWindow I P F C O₁ O₂ p s) : p.space ≤ k * (2 * s + 1) := by
  unfold AuxPDA.RunPath.space AuxPDA.RunPath.spaceUsedByTape
  calc ∑ i : Fin k, (p.visitedByTapeHead i).card
      ≤ ∑ _ : Fin k, (window s).card := Finset.sum_le_sum fun i _ =>
        Finset.card_le_card fun z hz => by
          obtain ⟨c, hc, rfl⟩ := (AuxPDA.RunPath.mem_visitedByTapeHead p).mp hz
          exact h c hc i
    _ = k * (2 * s + 1) := by
        simp [window, Int.card_Icc]; omega

private theorem auxInWindow_of_drop {input : List Bool}
    (p : (countingAuxPDA I P F C O₁ O₂).toAuxPDA.RunPath input) (cut : Fin (p.length + 1)) {s : ℕ}
    (hpre : ∀ j : Fin (p.length + 1), j.val < cut.val →
      ∀ i, (p j).tapes.workTapePos i ∈ window s)
    (htail : AuxInWindow I P F C O₁ O₂ (p.drop cut) s) :
    AuxInWindow I P F C O₁ O₂ p s := by
  rintro _ ⟨j, rfl⟩ i
  by_cases hj : j.val < cut.val
  · exact hpre j hj i
  · have hidx : j.val - cut.val < (p.drop cut).length + 1 := by
      simp only [RelSeries.drop_length]; omega
    simpa [RelSeries.drop, Nat.sub_add_cancel (Nat.not_lt.mp hj)] using
      htail _ ⟨⟨j.val - cut.val, hidx⟩, rfl⟩ i

private theorem finish_inWindow {input : List Bool} {ws : Fin k → List Bool} {out : List Bool}
    {stk : List BitStackSym} {t s : ℕ}
    (hF : TransformsTapes F (fun inp w => inp = input ∧ w = ws) (fun _ _ _ _ => True) t s)
    (p : (countingAuxPDA I P F C O₁ O₂).toAuxPDA.RunPath input)
    (hhead : p.head = ⟨wordsCfg input (some (.finish F.q₀)) ws out, stk⟩) :
    AuxInWindow I P F C O₁ O₂ p s := by
  obtain ⟨ws', e, _, q₀, hqhead, hqlast, _, hspace⟩ := hF input ws out ⟨rfl, rfl⟩
  obtain ⟨q, hhead', hlast', _, hmem⟩ := q₀.exists_running (by rw [hqlast]; rfl)
  have hwin := MultiTapeNTM.RunPath.inWindow_of_space_le (p := q₀) (by simp [hqhead]) hspace
  have hrun := (run_det_routine I P F C O₁ O₂ F finishState
    (finish_step_act I P F C O₁ O₂) q stk).2.2
  have hpHead : p.head = ⟨q.head.mapState finishState, stk⟩ :=
    hhead.trans (by simp [hhead', hqhead, mapState_wordsCfg, finishState])
  rintro _ ⟨n, rfl⟩ i
  by_cases hn : n.val ≤ q.length
  · rw [hrun p hpHead n n.isLt (by omega)]
    exact hwin _ (hmem _ ⟨_, rfl⟩) i
  · have hq : q.length < p.length + 1 := by omega
    have hfinal : p ⟨q.length, hq⟩ = ⟨wordsCfg input none ws' (out ++ e), stk⟩ := by
      have h := hrun p hpHead q.length hq (Nat.lt_succ_self _)
      have hql : q ⟨q.length, Nat.lt_succ_self _⟩ = q.last := rfl
      rw [hql, hlast', hqlast] at h
      simpa [mapState_wordsCfg, finishState] using h
    have hhalt : (p ⟨q.length, hq⟩).Halted := by rw [hfinal]; rfl
    have heq : p n = p ⟨q.length, hq⟩ :=
      AuxPDA.RunPath.last_eq_of_halted (p.take n) ⟨q.length, by simp; omega⟩
        (show ((p.take n) ⟨q.length, by simp; omega⟩).Halted from hhalt)
    simp [heq, hfinal, mem_window]

/-- Along a single live `.pass` + `.applyOp` round from `.check`, any `RunPath` prefix either
remains within `window s` throughout, or reaches `.check` again at a strictly positive cut `cut`
with `Inv` preserved and every earlier configuration within `window s`. -/
private theorem check_pass_inWindow {input : List Bool}
    (Inv : (Fin k → List Bool) → List BitStackSym → Prop) {s tP : ℕ}
    (p : (countingAuxPDA I P F C O₁ O₂).toAuxPDA.RunPath input)
    {ws : Fin k → List Bool} {out : List Bool} {stk : List BitStackSym} {b : Bool}
    (hone : 1 < p.length + 1)
    (hhead : p.head = ⟨wordsCfg input (some .check) ws out, stk⟩)
    (hb : p ⟨1, hone⟩ =
      ⟨wordsCfg input (some (.pass stk.head? b (P stk.head? b).q₀)) ws out, stk⟩)
    (htP : TransformsTapes (P stk.head? b) (fun inp w => inp = input ∧ w = ws)
      (fun _ _ w' _ => ∃ op', w' O₁ = opWord1 op' ∧ w' O₂ = opWord2 op' ∧
        Inv w' (applySafeStackOp op' stk)) tP s) :
    AuxInWindow I P F C O₁ O₂ p s ∨
      ∃ (cut : Fin (p.length + 1)) (ws' : Fin k → List Bool) (out' : List Bool)
        (stk' : List BitStackSym),
        0 < cut.val ∧
        (∀ j : Fin (p.length + 1), j < cut → ∀ i, (p j).tapes.workTapePos i ∈ window s) ∧
        Inv ws' stk' ∧
        (p.drop cut).head = ⟨wordsCfg input (some .check) ws' out', stk'⟩ := by
  let p₁ := p.drop ⟨1, hone⟩
  obtain ⟨ws', e, ⟨op', hO1', hO2', hInv'⟩, q₀, hqhead, hqlast, _, hspace⟩ :=
    htP input ws out ⟨rfl, rfl⟩
  obtain ⟨q, hhead', hlast', _, hmem⟩ := q₀.exists_running (by rw [hqlast]; rfl)
  have hwin := MultiTapeNTM.RunPath.inWindow_of_space_le (p := q₀) (by simp [hqhead]) hspace
  have hrun := (run_det_routine I P F C O₁ O₂ (P stk.head? b) (passState stk.head? b)
    (pass_step_act I P F C O₁ O₂ stk.head? b) q stk).2.2
  have hp1Head : p₁.head = ⟨q.head.mapState (passState stk.head? b), stk⟩ := by
    rw [show p₁.head = p ⟨1, hone⟩ from rfl, hb, hhead', hqhead, mapState_wordsCfg]
    rfl
  have hstep (j : ℕ) (hj : j + 1 < p.length + 1) (hj' : j < q.length + 1) :
      p ⟨j + 1, hj⟩ = ⟨(q ⟨j, hj'⟩).mapState (passState stk.head? b), stk⟩ := by
    have hpj : p ⟨j + 1, hj⟩ = p₁ ⟨j, by simp only [p₁, RelSeries.drop_length]; omega⟩ :=
      congrArg p (Fin.ext (by dsimp [p₁, RelSeries.drop]))
    exact hpj.trans (hrun p₁ hp1Head j (by simp only [p₁, RelSeries.drop_length]; omega) hj')
  have hbefore (j : ℕ) (hj : j < p.length + 1) (hj' : j ≤ q.length + 1) :
      ∀ i, (p ⟨j, hj⟩).tapes.workTapePos i ∈ window s := by
    cases j with
    | zero =>
      intro i
      rw [show p ⟨0, hj⟩ = p.head from rfl, hhead]
      simp [wordsCfg, mem_window]
    | succ j =>
      intro i
      rw [hstep j hj (Nat.lt_of_succ_le hj')]
      exact hwin _ (hmem _ ⟨_, rfl⟩) i
  by_cases hshort : p.length ≤ q.length + 1
  · refine Or.inl ?_
    rintro _ ⟨j, rfl⟩ i
    exact hbefore j j.isLt (by omega) i
  have hcfgApp : p ⟨q.length + 1, by omega⟩ =
      ⟨wordsCfg input (some .applyOp) ws' (out ++ e), stk⟩ := by
    rw [hstep q.length (by omega) (Nat.lt_succ_self _),
      show q ⟨q.length, Nat.lt_succ_self _⟩ = q.last from rfl, hlast', hqlast, mapState_wordsCfg]
    rfl
  have hstepApp : (countingAuxPDA I P F C O₁ O₂).toAuxPDA.Step
      (p ⟨q.length + 1, by omega⟩) (p ⟨q.length + 2, by omega⟩) :=
    p.step ⟨q.length + 1, by omega⟩
  have hactApp := applyOp_actions I P F C O₁ O₂ (input := input) (out := out ++ e) hO1' hO2' stk
  have hnextCheck : p ⟨q.length + 2, by omega⟩ =
      ⟨wordsCfg input (some .check) ws' (out ++ e), applySafeStackOp op' stk⟩ :=
    ((auxStep_apply_single I P F C O₁ O₂ hactApp
      (apply?_routeAction (some .applyOp) (some .check) ws' (out ++ e) op' stk)).1 _).mp
      (hcfgApp ▸ hstepApp)
  exact Or.inr ⟨⟨q.length + 2, by omega⟩, ws', out ++ e, applySafeStackOp op' stk, Nat.succ_pos _,
    fun j hj i => hbefore j j.isLt (Nat.le_of_lt_succ hj) i, hInv', by simpa using hnextCheck⟩

/-- **Common window for every `countingAuxPDA` prefix from `.check`**, independent of stack height
or step count. -/
private theorem check_inWindow {input : List Bool}
    (Inv : (Fin k → List Bool) → List BitStackSym → Prop) {s : ℕ}
    (hValid : ∀ ws stk, Inv ws stk →
      (ws C = [] ∨ ws C = [false] ∨ ws C = [true]) ∧
      ∃ op, ws O₁ = opWord1 op ∧ ws O₂ = opWord2 op)
    (hP : ∀ top b ws stk, Inv ws stk → top = stk.head? →
      ((ws C = [false] ∧ b = false) ∨ ws C = [true]) →
      ∃ t, TransformsTapes (P top b) (fun inp w => inp = input ∧ w = ws)
        (fun _ _ w' _ => ∃ op', w' O₁ = opWord1 op' ∧ w' O₂ = opWord2 op' ∧
          Inv w' (applySafeStackOp op' stk)) t s)
    (hF : ∀ ws stk, Inv ws stk →
      ∃ t, TransformsTapes F (fun inp w => inp = input ∧ w = ws) (fun _ _ _ _ => True) t s)
    (p : (countingAuxPDA I P F C O₁ O₂).toAuxPDA.RunPath input)
    {ws : Fin k → List Bool} {out : List Bool} {stk : List BitStackSym}
    (hInv : Inv ws stk) (hhead : p.head = ⟨wordsCfg input (some .check) ws out, stk⟩) :
    AuxInWindow I P F C O₁ O₂ p s := by
  generalize hlen : p.length = n
  induction n using Nat.strong_induction_on generalizing p ws out stk with
  | ind n ih =>
    have hheadWin (i : Fin k) : (p 0).tapes.workTapePos i ∈ window s := by
      rw [show p 0 = p.head from rfl, hhead]
      simp [wordsCfg, mem_window]
    by_cases hzero : p.length = 0
    · rintro _ ⟨j, rfl⟩ i
      obtain rfl : j = 0 := by omega
      exact hheadWin i
    have hone : 1 < p.length + 1 := by omega
    have hfirst : (countingAuxPDA I P F C O₁ O₂).toAuxPDA.Step p.head (p ⟨1, hone⟩) :=
      p.step ⟨0, by omega⟩
    rcases (hValid ws stk hInv).1 with hC | hLive
    · -- Halted -> finish
      have hact := check_actions_none I P F C O₁ O₂ (input := input) (out := out) hC stk
      have h1 : p ⟨1, hone⟩ = ⟨wordsCfg input (some (.finish F.q₀)) ws out, stk⟩ :=
        ((auxStep_apply_single I P F C O₁ O₂ hact
          (apply?_routeAction_stay (some .check) (some (.finish F.q₀)) ws out stk)).1 _).mp
          (hhead ▸ hfirst)
      obtain ⟨tF, htF⟩ := hF ws stk hInv
      refine auxInWindow_of_drop I P F C O₁ O₂ p ⟨1, hone⟩
        (fun j hj i => (Fin.ext (Nat.lt_one_iff.mp hj) : j = 0).symm ▸ hheadWin i)
        (finish_inWindow I P F C O₁ O₂ htF (p.drop ⟨1, hone⟩) (by simpa using h1))
    · -- Live deterministic (`ws C = [false]`) or branching (`ws C = [true]`) pass
      have hb : ∃ b : Bool,
          ((ws C = [false] ∧ b = false) ∨ ws C = [true]) ∧
          p ⟨1, hone⟩ =
            ⟨wordsCfg input (some (.pass stk.head? b (P stk.head? b).q₀)) ws out, stk⟩ := by
        rcases hLive with hC | hC
        · have hact := check_actions_false I P F C O₁ O₂ (input := input) (out := out) hC stk
          exact ⟨false, Or.inl ⟨hC, rfl⟩,
            ((auxStep_apply_single I P F C O₁ O₂ hact
              (apply?_routeAction_stay (some .check)
                (some (.pass stk.head? false (P stk.head? false).q₀)) ws out stk)).1 _).mp
              (hhead ▸ hfirst)⟩
        · have hactT := check_actions_true I P F C O₁ O₂ (input := input) (out := out) hC stk
          have hpair := (auxStep_apply_pair I P F C O₁ O₂ hactT
            (apply?_routeAction_stay (some .check)
              (some (.pass stk.head? false (P stk.head? false).q₀)) ws out stk)
            (apply?_routeAction_stay (some .check)
              (some (.pass stk.head? true (P stk.head? true).q₀)) ws out stk)).1
          rcases (hpair _).mp (hhead ▸ hfirst) with h0 | h1
          · exact ⟨false, Or.inr hC, h0⟩
          · exact ⟨true, Or.inr hC, h1⟩
      obtain ⟨b, hbrC, hb⟩ := hb
      obtain ⟨tP, htP⟩ := hP stk.head? b ws stk hInv rfl hbrC
      rcases check_pass_inWindow I P F C O₁ O₂ Inv p hone hhead hb htP with
        hwin | ⟨cut, ws', out', stk', hpos, hpre, hInv', hdrop⟩
      · exact hwin
      · have hlt : (p.drop cut).length < n := by
          rw [RelSeries.drop_length, ← hlen]
          exact Nat.sub_lt (Nat.pos_of_ne_zero hzero) hpos
        exact auxInWindow_of_drop I P F C O₁ O₂ p cut hpre (ih _ hlt (p.drop cut) hInv' hdrop rfl)

/-- Complete space bound for `countingAuxPDA` starting from `initCfg`. -/
theorem runsInSpace_of_transforms {input : List Bool}
    (Inv : (Fin k → List Bool) → List BitStackSym → Prop) {s tI : ℕ}
    (hValid : ∀ ws stk, Inv ws stk →
      (ws C = [] ∨ ws C = [false] ∨ ws C = [true]) ∧
      ∃ op, ws O₁ = opWord1 op ∧ ws O₂ = opWord2 op)
    (hI : TransformsTapes I (fun inp ws => inp = input ∧ ws = fun _ => [])
      (fun _ _ ws' _ => Inv ws' []) tI s)
    (hP : ∀ top b ws stk, Inv ws stk → top = stk.head? →
      ((ws C = [false] ∧ b = false) ∨ ws C = [true]) →
      ∃ t, TransformsTapes (P top b) (fun inp w => inp = input ∧ w = ws)
        (fun _ _ w' _ => ∃ op', w' O₁ = opWord1 op' ∧ w' O₂ = opWord2 op' ∧
          Inv w' (applySafeStackOp op' stk)) t s)
    (hF : ∀ ws stk, Inv ws stk →
      ∃ t, TransformsTapes F (fun inp w => inp = input ∧ w = ws) (fun _ _ _ _ => True) t s) :
    (countingAuxPDA I P F C O₁ O₂).toAuxPDA.RunsInSpace input (k * (2 * s + 1)) := by
  intro p
  obtain ⟨ws, e, hInv, q₀, hqhead, hqlast, _, hspace⟩ := hI input (fun _ => []) [] ⟨rfl, rfl⟩
  obtain ⟨q, hhead', hlast', _, hmem⟩ := q₀.exists_running (by rw [hqlast]; rfl)
  have hwin := MultiTapeNTM.RunPath.inWindow_of_space_le (p := q₀) (by simp [hqhead]) hspace
  have hrun := (run_det_routine I P F C O₁ O₂ I initState (init_step_act I P F C O₁ O₂) q []).2.2
  have hmap : p.head = ⟨q.head.mapState initState, []⟩ := by
    rw [p.head_eq, hhead', hqhead, mapState_wordsCfg]
    change AuxPDA.Cfg.init (.init I.q₀ : State SI SP SF) input = _
    simp [AuxPDA.Cfg.init, initState, wordsCfg]
  have hpre (j : Fin (p.length + 1)) (hj : j.val ≤ q.length) :
      ∀ i, (p.toRunPath j).tapes.workTapePos i ∈ window s := fun i => by
    rw [hrun p.toRunPath hmap j j.isLt (by omega)]
    exact hwin _ (hmem _ ⟨_, rfl⟩) i
  refine auxSpace_le_of_inWindow I P F C O₁ O₂ ?_
  by_cases hq : q.length < p.length + 1
  · let cut : Fin (p.length + 1) := ⟨q.length, hq⟩
    have hcfg : p.toRunPath cut = ⟨wordsCfg input (some .check) ws e, []⟩ := by
      have h := hrun p.toRunPath hmap q.length hq (Nat.lt_succ_self _)
      have hql : q ⟨q.length, Nat.lt_succ_self _⟩ = q.last := rfl
      rw [hql, hlast', hqlast] at h
      simpa [cut, mapState_wordsCfg, initState] using h
    exact auxInWindow_of_drop I P F C O₁ O₂ p.toRunPath cut (fun j hj => hpre j hj.le)
      (check_inWindow I P F C O₁ O₂ Inv hValid hP hF (p.toRunPath.drop cut) hInv
        (by simpa [cut] using hcfg))
  · rintro _ ⟨j, rfl⟩; exact hpre j (by omega)

/-- Exact `HaltsWithin` and `acceptCount` simulation from `.check`, by structural induction on
`M.HaltsIn`. -/
theorem check_haltsWithin_and_acceptCount {σ : Type*} (M : CountingStackMachine σ)
    {input : List Bool} (start : σ) (boundary : σ → Fin k → List Bool)
    (hC_eq : ∀ s, boundary s C = contWord (M.halted s) (M.branches s))
    (hO1_eq : ∀ s, boundary s O₁ = opWord1 (M.stackOp s))
    (hO2_eq : ∀ s, boundary s O₂ = opWord2 (M.stackOp s))
    {T_pass T_fin : ℕ}
    (hP_run : ∀ s stk b, M.Reachable input start s stk → M.halted s = false →
      (M.branches s = false ∧ b = false ∨ M.branches s = true) →
      ∃ q : RelSeries ((P stk.head? b).runningStepRel input),
        q.head = wordsCfg input (some (P stk.head? b).q₀) (boundary s) [] ∧
        q.last = wordsCfg input none (boundary (M.stepState input s stk b)) [] ∧
        q.length ≤ T_pass)
    (hF_run : ∀ s stk, M.Reachable input start s stk → M.halted s = true →
      ∃ q : RelSeries (F.runningStepRel input),
        q.head = wordsCfg input (some F.q₀) (boundary s) [] ∧
        ∃ ws', q.last = wordsCfg input none ws' [M.accept s] ∧
        q.length ≤ T_fin) :
    ∀ {t s stk}, M.Reachable input start s stk → M.HaltsIn input t s stk →
      let cfg : AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input :=
        ⟨wordsCfg input (some .check) (boundary s) [], stk⟩
      (countingAuxPDA I P F C O₁ O₂).HaltsWithin (t * (T_pass + 2) + (T_fin + 1)) cfg ∧
      (countingAuxPDA I P F C O₁ O₂).acceptCount (t * (T_pass + 2) + (T_fin + 1)) cfg =
        M.countAccept input t s stk := by
  let A := countingAuxPDA I P F C O₁ O₂
  have hpass_step (s : σ) (stk : List BitStackSym) (b : Bool)
      (hreach : M.Reachable input start s stk) (hlive : M.halted s = false)
      (hbr : M.branches s = false ∧ b = false ∨ M.branches s = true)
      {fuel : ℕ}
      (hhalt' : A.HaltsWithin fuel
        ⟨wordsCfg input (some .check) (boundary (M.stepState input s stk b)) [],
          applySafeStackOp (M.stackOp (M.stepState input s stk b)) stk⟩) :
      A.HaltsWithin (T_pass + 1 + fuel)
        ⟨wordsCfg input (some (.pass stk.head? b (P stk.head? b).q₀)) (boundary s) [], stk⟩ ∧
      A.acceptCount (T_pass + 1 + fuel)
        ⟨wordsCfg input (some (.pass stk.head? b (P stk.head? b).q₀)) (boundary s) [], stk⟩ =
        A.acceptCount fuel
          ⟨wordsCfg input (some .check) (boundary (M.stepState input s stk b)) [],
            applySafeStackOp (M.stackOp (M.stepState input s stk b)) stk⟩ := by
    let s' := M.stepState input s stk b
    let stk' := applySafeStackOp (M.stackOp s') stk
    obtain ⟨q, hqhead, hqlast, hqlen⟩ := hP_run s stk b hreach hlive hbr
    have hdet := run_det_routine I P F C O₁ O₂ (P stk.head? b) (passState stk.head? b)
      (pass_step_act I P F C O₁ O₂ stk.head? b) q stk
    have hactApp := applyOp_actions I P F C O₁ O₂ (input := input) (out := [])
      (hO1_eq s') (hO2_eq s') stk
    have happApp := auxStep_apply_single I P F C O₁ O₂ hactApp
      (apply?_routeAction (some .applyOp) (some .check) (boundary s') [] (M.stackOp s') stk)
    have hAppHalt : A.HaltsWithin (fuel + 1)
        ⟨wordsCfg input (some .applyOp) (boundary s') [], stk⟩ :=
      happApp.2.1 fuel hhalt'
    have hHeadEq : (⟨q.head.mapState (passState stk.head? b), stk⟩ :
        AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input) =
        ⟨wordsCfg input (some (.pass stk.head? b (P stk.head? b).q₀)) (boundary s) [], stk⟩ := by
      simp [hqhead, mapState_wordsCfg, passState]
    have hLastEq : (⟨q.last.mapState (passState stk.head? b), stk⟩ :
        AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input) =
        ⟨wordsCfg input (some .applyOp) (boundary s') [], stk⟩ := by
      simp [hqlast, mapState_wordsCfg, passState, s']
    have hHaltQ : A.HaltsWithin (q.length + (fuel + 1))
        ⟨wordsCfg input (some (.pass stk.head? b (P stk.head? b).q₀)) (boundary s) [], stk⟩ :=
      hHeadEq ▸ hdet.1 (fuel + 1) (hLastEq ▸ hAppHalt)
    have hle : q.length + (fuel + 1) ≤ T_pass + 1 + fuel := by omega
    refine ⟨hHaltQ.mono hle, ?_⟩
    rw [CountingAuxPDA.acceptCount, hHaltQ.branchCount_eq hle, ← CountingAuxPDA.acceptCount,
      ← hHeadEq, hdet.2.1 (fuel + 1), hLastEq, happApp.2.2 fuel]
  intro t s stk hreach hH
  induction hH with
  | @halt t s stk hh =>
    dsimp only
    obtain ⟨q, hqhead, ws', hqlast, hqlen⟩ := hF_run s stk hreach hh
    have hdet := run_det_routine I P F C O₁ O₂ F finishState
      (finish_step_act I P F C O₁ O₂) q stk
    have hHeadEq : (⟨q.head.mapState finishState, stk⟩ :
        AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input) =
        ⟨wordsCfg input (some (.finish F.q₀)) (boundary s) [], stk⟩ := by
      simp [hqhead, mapState_wordsCfg, finishState]
    have hLastEq : (⟨q.last.mapState finishState, stk⟩ :
        AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input) =
        ⟨wordsCfg input none ws' [M.accept s], stk⟩ := by
      simp [hqlast, mapState_wordsCfg, finishState]
    have hFinHalt : A.HaltsWithin q.length
        ⟨wordsCfg input (some (.finish F.q₀)) (boundary s) [], stk⟩ :=
      hHeadEq ▸ hdet.1 0 (hLastEq ▸ CountingAuxPDA.HaltsWithin.halt rfl)
    have hC0 : boundary s C = [] := by simp [hC_eq s, contWord, hh]
    have hact := check_actions_none I P F C O₁ O₂ (input := input) (out := []) hC0 stk
    have happ := auxStep_apply_single I P F C O₁ O₂ hact
      (apply?_routeAction_stay (some .check) (some (.finish F.q₀)) (boundary s) [] stk)
    have hHaltSmall : A.HaltsWithin (q.length + 1)
        ⟨wordsCfg input (some .check) (boundary s) [], stk⟩ := happ.2.1 _ hFinHalt
    have hle : q.length + 1 ≤ t * (T_pass + 2) + (T_fin + 1) := by omega
    refine ⟨hHaltSmall.mono hle, ?_⟩
    rw [CountingAuxPDA.acceptCount, hHaltSmall.branchCount_eq hle, ← CountingAuxPDA.acceptCount,
      happ.2.2 q.length, ← hHeadEq, show q.length = q.length + 0 from rfl, hdet.2.1 0, hLastEq]
    have hterm : A.acceptCount 0 ⟨wordsCfg input none ws' [M.accept s], stk⟩ =
        if M.accept s then 1 else 0 := by
      unfold CountingAuxPDA.acceptCount CountingAuxPDA.branchCount
      rw [A.branches_of_halted rfl, Finset.card_filter, Finset.sum_singleton,
        CountingAuxPDA.runBranch_nil]
      cases hacc : M.accept s <;> simp [wordsCfg]
    rw [hterm]
    unfold CountingStackMachine.countAccept
    simp only [hh, ↓reduceIte]
  | @det t s stk hlive hdet_br hnext ih =>
    dsimp only at ih ⊢
    obtain ⟨ihHalt, ihCnt⟩ := ih (CountingStackMachine.Reachable.det hreach hlive hdet_br)
    obtain ⟨hP_halt, hP_cnt⟩ := hpass_step s stk false hreach hlive (Or.inl ⟨hdet_br, rfl⟩) ihHalt
    have hCf : boundary s C = [false] := by simp [hC_eq s, contWord, hlive, hdet_br]
    have hact := check_actions_false I P F C O₁ O₂ (input := input) (out := []) hCf stk
    have happ := auxStep_apply_single I P F C O₁ O₂ hact
      (apply?_routeAction_stay (some .check)
        (some (.pass stk.head? false (P stk.head? false).q₀)) (boundary s) [] stk)
    have hStepEq : (t + 1) * (T_pass + 2) + (T_fin + 1) =
        (T_pass + 1 + (t * (T_pass + 2) + (T_fin + 1))) + 1 := by ring
    rw [hStepEq]
    refine ⟨happ.2.1 _ hP_halt, ?_⟩
    rw [happ.2.2 _, hP_cnt, ihCnt]
    simp [CountingStackMachine.countAccept, hlive, hdet_br]
  | @branch t s stk hlive hbr hnext ih =>
    dsimp only at ih ⊢
    obtain ⟨hP0_halt, hP0_cnt⟩ := hpass_step s stk false hreach hlive (Or.inr hbr)
      (ih false (CountingStackMachine.Reachable.branch hreach hlive hbr false)).1
    obtain ⟨hP1_halt, hP1_cnt⟩ := hpass_step s stk true hreach hlive (Or.inr hbr)
      (ih true (CountingStackMachine.Reachable.branch hreach hlive hbr true)).1
    have hCt : boundary s C = [true] := by simp [hC_eq s, contWord, hlive, hbr]
    have hact := check_actions_true I P F C O₁ O₂ (input := input) (out := []) hCt stk
    have hStepEq : (t + 1) * (T_pass + 2) + (T_fin + 1) =
        (T_pass + 1 + (t * (T_pass + 2) + (T_fin + 1))) + 1 := by ring
    rw [hStepEq]
    have hpair := auxStep_apply_pair I P F C O₁ O₂ hact
      (apply?_routeAction_stay (some .check)
        (some (.pass stk.head? false (P stk.head? false).q₀)) (boundary s) [] stk)
      (apply?_routeAction_stay (some .check)
        (some (.pass stk.head? true (P stk.head? true).q₀)) (boundary s) [] stk)
    refine ⟨hpair.2.1 _ hP0_halt hP1_halt, ?_⟩
    rw [hpair.2.2 _, hP0_cnt, hP1_cnt,
      (ih false (CountingStackMachine.Reachable.branch hreach hlive hbr false)).2,
      (ih true (CountingStackMachine.Reachable.branch hreach hlive hbr true)).2]
    simp [CountingStackMachine.countAccept, hlive, hbr]

end StackNative

/-! ### Disjoint tape-embedding plumbing and end-to-end compilation -/

section Compiler

/-- Embed the `k + 3` tapes of `tm.onWords` into `Fin K` so scratch tapes stay `< m`, input lands
at `V ≥ m`, and output lands at `O ≥ m` (`V ≠ O`). -/
private def embedScratchIO (k m K : ℕ) (hk : k + 1 ≤ m) (hK : m ≤ K)
    (V O : Fin K) (hV : m ≤ V.val) (hO : m ≤ O.val) (hVO : V ≠ O) :
    Fin (k + 1 + 2) ↪ Fin K where
  toFun j :=
    if h1 : j.val < k then ⟨j.val, by omega⟩
    else if j.val = k then O
    else if j.val = k + 1 then V
    else ⟨k, by omega⟩
  inj' := by
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    dsimp only at hab
    split_ifs at hab with ha1 ha2 ha3 hb1 hb2 hb3
    all_goals first
      | exact absurd hab hVO
      | exact absurd hab.symm hVO
      | (apply Fin.ext; omega)
      | (apply Fin.ext; have hval := congrArg Fin.val hab; dsimp only at hval; omega)

private theorem embedScratchIO_in (k m K : ℕ) (hk : k + 1 ≤ m) (hK : m ≤ K)
    (V O : Fin K) (hV : m ≤ V.val) (hO : m ≤ O.val) (hVO : V ≠ O) :
    embedScratchIO k m K hk hK V O hV hO hVO (Fin.natAdd (k + 1) 0) = V := by
  change (if h1 : (Fin.natAdd (k + 1) (0 : Fin 2)).val < k then _ else _) = V
  simp

private theorem embedScratchIO_out (k m K : ℕ) (hk : k + 1 ≤ m) (hK : m ≤ K)
    (V O : Fin K) (hV : m ≤ V.val) (hO : m ≤ O.val) (hVO : V ≠ O) :
    embedScratchIO k m K hk hK V O hV hO hVO ((Fin.last k).castAdd 2) = O := by
  change (if h1 : ((Fin.last k).castAdd 2).val < k then _ else _) = O
  simp

private theorem embedScratchIO_lt_m_of_ne {k m K : ℕ} (hk : k + 1 ≤ m) (hK : m ≤ K)
    {V O : Fin K} (hV : m ≤ V.val) (hO : m ≤ O.val) (hVO : V ≠ O)
    (j : Fin (k + 1 + 2)) (hj1 : j ≠ Fin.natAdd (k + 1) 0) (hj2 : j ≠ (Fin.last k).castAdd 2) :
    (embedScratchIO k m K hk hK V O hV hO hVO j).val < m := by
  change (if h1 : j.val < k then (⟨j.val, by omega⟩ : Fin K)
    else if j.val = k then O
    else if j.val = k + 1 then V
    else ⟨k, by omega⟩).val < m
  have h1 : j.val ≠ k + 1 := fun h => hj1 (Fin.ext h)
  have h2 : j.val ≠ k := fun h => hj2 (Fin.ext h)
  split_ifs <;> simp <;> omega

/-- Run `tm.onWords true` via `embedScratchIO`, preserving every tape outside `{0..m-1, V, O}`. -/
private theorem onWords_embedScratchIO {k m K : ℕ} {State : Type}
    {tm : MultiTapeTM k Bool State} {input output : List Bool} {t s : ℕ}
    (h : tm.ComputesTidilyInTimeAndSpace input output t s)
    (hk : k + 1 ≤ m) (hK : m ≤ K) {V O : Fin K} (hV : m ≤ V.val) (hO : m ≤ O.val) (hVO : V ≠ O) :
    let e := embedScratchIO k m K hk hK V O hV hO hVO
    TransformsTapes ((tm.onWords true).extendTapes e)
      (fun _ ws => ws V = input ∧ ws O = [] ∧ ∀ l : Fin K, l.val < m → ws l = [])
      (fun _ ws ws' em => ws' = Function.update ws O output ∧ em = [])
      (t + output.length + 6)
      (s + 2 * input.length + 2 * output.length + 3 * k + 18 + (K - (k + 1 + 2))) := by
  intro e
  have hbase := (h.onWords true).extendTapes e
  refine hbase.imp (fun _ ws ⟨hVeq, hOeq, hlt⟩ => ?_) ?_ le_rfl le_rfl
  · funext j
    by_cases hj : j = Fin.natAdd (k + 1) 0
    · subst hj
      simpa [e, embedScratchIO_in] using hVeq
    · by_cases hjo : j = (Fin.last k).castAdd 2
      · subst hjo
        simp [Function.update_of_ne hj, e, embedScratchIO_out, hOeq]
      · rw [Function.update_of_ne hj]
        exact hlt (e j) (embedScratchIO_lt_m_of_ne hk hK hV hO hVO j hj hjo)
  · rintro _ ws ws' em _ ⟨⟨hws', rfl⟩, hrest⟩
    refine ⟨funext fun l => ?_, rfl⟩
    by_cases hl : l ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hl
      have hjeq := congrFun hws' j
      by_cases hjo : j = (Fin.last k).castAdd 2
      · subst hjo
        simpa [e, embedScratchIO_out] using hjeq
      · simp only [Function.update_of_ne hjo] at hjeq
        have hne : e j ≠ O := fun h => hjo (e.injective (h.trans (embedScratchIO_out ..).symm))
        rw [Function.update_of_ne hne]
        exact hjeq
    · have hne : l ≠ O := fun h => hl ⟨(Fin.last k).castAdd 2, (embedScratchIO_out ..).trans h.symm⟩
      rw [hrest l hl, Function.update_of_ne hne]

/-- Boundary tape layout holding framed `PassState` on `V`, continuation word on `C`, and stack-op
words on `O₁, O₂`, with all other tapes blank. -/
private def stackTapes {K : ℕ} (V C O₁ O₂ : Fin K) (v c o1 o2 : List Bool) : Fin K → List Bool :=
  Function.update (Function.update (Function.update (Function.update (fun _ => []) V v) C c)
    O₁ o1) O₂ o2

/-- Fixed-`(top, b)` `QueryMachine` view of a `CountingStackMachine`. -/
private def toQueryMachine {σ : Type*} (M : CountingStackMachine σ)
    (top : Option BitStackSym) (b : Bool) : QueryMachine σ where
  init := M.init
  query := M.query
  next p := M.next (p.1, p.2, top, b)
  emit _ := []
  halted := M.halted
  finish s := [M.accept s]

private theorem passEnd_streamState_stack {σ : Type*} (M : CountingStackMachine σ)
    (w : List Bool) (top : Option BitStackSym) (b : Bool) (s : σ) :
    passEnd (toQueryMachine M top b)
      (streamState ((s, 0, none) : PassState σ)
        (passNext (toQueryMachine M none false)) w w.length) =
      (if M.halted s then s else M.next (s, w[M.query s]?, top, b), 0, none) := by
  have h1 := streamState_passNext_length (toQueryMachine M none false) w s
  rw [h1]
  rfl

private theorem clearTape_update_spec {K : ℕ} (T : Fin K) (w : List Bool)
    (f : Fin K → List Bool) (hf : f T = []) (P : List Bool → Prop) :
    TransformsTapes ((clearWork Bool).extendTapes (tapeEmb T))
      (fun inp ws => P inp ∧ ws = Function.update f T w)
      (fun _ _ ws' em => ws' = f ∧ em = [])
      (3 * (w.length + 1)) (w.length + 1 + K) := by
  refine (transformsTapes_clearWork_tapeEmb T w).imp (fun _ _ h => by simp [h.2])
    (fun _ _ _ _ hP ⟨hws', hem⟩ => ⟨?_, hem⟩) le_rfl le_rfl
  rw [hws', hP.2]
  funext l
  by_cases hl : l = T
  · subst hl
    simp [hf]
  · simp [hl]

private abbrev stackSlot (m d : ℕ) (hd : d < 6 := by omega) : Fin (m + 6) := ⟨m + d, by omega⟩

private theorem stackSlot_ne {m d₁ d₂ : ℕ} {h₁ : d₁ < 6} {h₂ : d₂ < 6} (h : d₁ ≠ d₂) :
    stackSlot m d₁ h₁ ≠ stackSlot m d₂ h₂ := by
  intro heq
  have hval : m + d₁ = m + d₂ := congrArg Fin.val heq
  omega

private theorem stackSlot_ge (m d : ℕ) (hd : d < 6 := by omega) : m ≤ (stackSlot m d hd).val :=
  Nat.le_add_right m d

private theorem reachable_step_of_live {σ : Type*} {M : CountingStackMachine σ}
    {input : List Bool} {start s : σ} {stk : List BitStackSym} {b : Bool}
    (hreach : M.Reachable input start s stk) (hlive : M.halted s = false)
    (hbr : M.branches s = false ∧ b = false ∨ M.branches s = true) :
    M.Reachable input start (M.stepState input s stk b)
      (applySafeStackOp (M.stackOp (M.stepState input s stk b)) stk) := by
  rcases hbr with ⟨hdet, rfl⟩ | hbrt
  · exact .det hreach hlive hdet
  · exact .branch hreach hlive hbrt b

private theorem length_streamState_passNext_le {σ : Type} {encS : σ ↪ List Bool}
    (M : CountingStackMachine σ) {w : List Bool} {s : σ} {L : ℕ}
    (hlen : ∀ {j : ℕ}, j ≤ w.length → ∀ ans : Option Bool,
      (encPass encS ((s, j, ans) : PassState σ)).length ≤ L) :
    (encPass encS (streamState ((s, 0, none) : PassState σ)
      (passNext (toQueryMachine M none false)) w w.length)).length ≤ L := by
  rw [QueryMachine.Simulation.streamState_passNext _ _ _ le_rfl]
  exact hlen le_rfl _

private theorem update_lt_empty {m : ℕ} {T : Fin (m + 6)} (hT : m ≤ T.val)
    {f : Fin (m + 6) → List Bool} (hf : ∀ l : Fin (m + 6), l.val < m → f l = [])
    (v : List Bool) (l : Fin (m + 6)) (hl : l.val < m) :
    Function.update f T v l = [] := by
  have hne : l ≠ T := fun h => by subst h; omega
  rw [Function.update_of_ne hne, hf l hl]

private structure StackRoutines {α σ : Type} (enc : α ↪ List Bool)
    (M : CountingStackMachine σ) (start : α → σ) where
  k : ℕ
  SI : Type
  SP : Option BitStackSym → Bool → Type
  SF : Type
  [finiteI : Finite SI]
  [finiteP : ∀ top b, Finite (SP top b)]
  [finiteF : Finite SF]
  InitTM : MultiTapeTM k Bool SI
  PassTM : ∀ top b, MultiTapeTM k Bool (SP top b)
  FinTM : MultiTapeTM k Bool SF
  C : Fin k
  O₁ : Fin k
  O₂ : Fin k
  B : σ → Fin k → List Bool
  hB_C : ∀ s, B s C = contWord (M.halted s) (M.branches s)
  hB_O1 : ∀ s, B s O₁ = opWord1 (M.stackOp s)
  hB_O2 : ∀ s, B s O₂ = opWord2 (M.stackOp s)
  G : ℕ
  hB_len : ∀ a s stk, M.Reachable (enc a) (start a) s stk →
    ∀ i, (B s i).length ≤ G * (Nat.log2 (enc a).length + 1)
  hInit_spec : ∀ a, ∃ t, TransformsTapes InitTM
    (fun inp ws => inp = enc a ∧ ws = fun _ => [])
    (fun _ _ ws' em => ws' = B (start a) ∧ em = []) t (G * (Nat.log2 (enc a).length + 1))
  hPass_spec : ∀ a s stk, M.Reachable (enc a) (start a) s stk →
    ∀ b, M.halted s = false →
      (M.branches s = false ∧ b = false ∨ M.branches s = true) →
      ∃ t, TransformsTapes (PassTM stk.head? b)
        (fun inp ws => inp = enc a ∧ ws = B s)
        (fun _ _ ws' em => ws' = B (M.stepState (enc a) s stk b) ∧ em = [])
        t (G * (Nat.log2 (enc a).length + 1))
  hFin_spec : ∀ a s stk, M.Reachable (enc a) (start a) s stk →
    ∃ t, TransformsTapes FinTM
      (fun inp ws => inp = enc a ∧ ws = B s)
      (fun _ _ _ em => em = [M.accept s]) t (G * (Nat.log2 (enc a).length + 1))

private structure StackAtoms {α σ : Type} (enc : α ↪ List Bool) (encS : σ ↪ List Bool)
    (M : CountingStackMachine σ) (start : α → σ) where
  m : ℕ
  SI : Type
  SE : Type
  SN : Type
  SF : Type
  SPE : Type
  SC : Type
  SO1 : Type
  SO2 : Type
  SPN : Option BitStackSym × Bool → Type
  [finI : Finite SI]
  [finE : Finite SE]
  [finN : Finite SN]
  [finF : Finite SF]
  [finPE : Finite SPE]
  [finPN : ∀ p, Finite (SPN p)]
  [finC : Finite SC]
  [finO1 : Finite SO1]
  [finO2 : Finite SO2]
  tmI_ext : MultiTapeTM (m + 6) Bool SI
  tmE_ext : MultiTapeTM (m + 6) Bool SE
  tmN_ext : MultiTapeTM (m + 6) Bool SN
  tmF_ext : MultiTapeTM (m + 6) Bool SF
  tmPE_ext : MultiTapeTM (m + 6) Bool SPE
  tmPN_ext : ∀ p, MultiTapeTM (m + 6) Bool (SPN p)
  tmC_ext : MultiTapeTM (m + 6) Bool SC
  tmO1_ext : MultiTapeTM (m + 6) Bool SO1
  tmO2_ext : MultiTapeTM (m + 6) Bool SO2
  L : α → ℕ
  U : α → ℕ
  G : ℕ
  cS : ℕ
  hS : ∀ a s stk, M.Reachable (enc a) (start a) s stk →
    (encS s).length ≤ cS * (Nat.log2 (enc a).length + 1)
  hSL : ∀ a, Nat.log2 (enc a).length + 1 ≤ L a
  hG_le : ∀ a {coef : ℕ}, coef ≤ 2000 * (m + 6 + 5) →
    coef * U a ≤ G * (Nat.log2 (enc a).length + 1)
  hU_large : ∀ a, 200 * (L a + 1) + (m + 6) ≤ U a
  hlen_pass : ∀ a s, (encS s).length ≤ cS * (Nat.log2 (enc a).length + 1) →
    ∀ {j : ℕ}, j ≤ (enc a).length → ∀ ans : Option Bool,
      (encPass encS ((s, j, ans) : PassState σ)).length ≤ L a
  hI_spec : ∀ a, ∃ t, TransformsTapes tmI_ext
    (fun inp ws => inp = enc a ∧ ws = fun _ => [])
    (fun _ _ ws' em =>
      ws' = Function.update (fun _ => []) ⟨m, by omega⟩
        (delimit (encPass encS ((start a, 0, none) : PassState σ))) ∧ em = [])
    t (50 * U a)
  hC_spec : ∀ a s, (encS s).length ≤ cS * (Nat.log2 (enc a).length + 1) →
    ∃ t, TransformsTapes tmC_ext
      (fun _ ws => ws ⟨m, by omega⟩ = delimit (encPass encS ((s, 0, none) : PassState σ)) ∧
        ws ⟨m + 3, by omega⟩ = [] ∧ ∀ l : Fin (m + 6), l.val < m → ws l = [])
      (fun _ ws ws' em => ws' = Function.update ws ⟨m + 3, by omega⟩
        (contWord (M.halted s) (M.branches s)) ∧ em = []) t (50 * U a)
  hO1_spec : ∀ a s, (encS s).length ≤ cS * (Nat.log2 (enc a).length + 1) →
    ∃ t, TransformsTapes tmO1_ext
      (fun _ ws => ws ⟨m, by omega⟩ = delimit (encPass encS ((s, 0, none) : PassState σ)) ∧
        ws ⟨m + 4, by omega⟩ = [] ∧ ∀ l : Fin (m + 6), l.val < m → ws l = [])
      (fun _ ws ws' em => ws' = Function.update ws ⟨m + 4, by omega⟩
        (opWord1 (M.stackOp s)) ∧ em = []) t (50 * U a)
  hO2_spec : ∀ a s, (encS s).length ≤ cS * (Nat.log2 (enc a).length + 1) →
    ∃ t, TransformsTapes tmO2_ext
      (fun _ ws => ws ⟨m, by omega⟩ = delimit (encPass encS ((s, 0, none) : PassState σ)) ∧
        ws ⟨m + 5, by omega⟩ = [] ∧ ∀ l : Fin (m + 6), l.val < m → ws l = [])
      (fun _ ws ws' em => ws' = Function.update ws ⟨m + 5, by omega⟩
        (opWord2 (M.stackOp s)) ∧ em = []) t (50 * U a)
  hF_spec : ∀ a s, (encS s).length ≤ cS * (Nat.log2 (enc a).length + 1) →
    ∃ t, TransformsTapes tmF_ext
      (fun _ ws => ws = Function.update (fun _ => []) ⟨m, by omega⟩
        (delimit (encPass encS ((s, 0, none) : PassState σ))))
      (fun _ _ _ em => em = [M.accept s]) t (50 * U a)
  hLoop_spec : ∀ a s stk, M.Reachable (enc a) (start a) s stk →
    ∃ t, TransformsTapesAt
      (whileInput (streamRound (⟨(), fun _ bit => (none, some bit)⟩ : InputReader Bool Unit)
        tmE_ext tmN_ext ⟨m, by omega⟩ ⟨m + 1, by omega⟩ ⟨m + 2, by omega⟩
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
      (fun inp p ws => inp = enc a ∧ p.val = 1 ∧
        ws = Function.update (fun _ => []) ⟨m, by omega⟩
          (delimit (encPass encS ((s, 0, none) : PassState σ))))
      (fun inp _ _ p' ws' em => inp = enc a ∧ p'.val = 1 + (enc a).length ∧
        ws' = Function.update (fun _ => []) ⟨m, by omega⟩
          (delimit (encPass encS (streamState ((s, 0, none) : PassState σ)
            (passNext (toQueryMachine M none false)) (enc a) (enc a).length))) ∧
        em = [])
      t (2 * (m + 6) * (40 * U a) + (m + 6))
  hPE_spec : ∀ a s stk, M.Reachable (enc a) (start a) s stk →
    ∃ t, TransformsTapes tmPE_ext
      (fun _ ws => ws = Function.update (fun _ => []) ⟨m, by omega⟩
        (delimit (encPass encS (streamState ((s, 0, none) : PassState σ)
          (passNext (toQueryMachine M none false)) (enc a) (enc a).length))))
      (fun _ ws ws' em => ws' = ws ∧ em = []) t (20 * U a)
  hPN_spec : ∀ a s stk, M.Reachable (enc a) (start a) s stk →
    ∀ b, M.halted s = false →
      (M.branches s = false ∧ b = false ∨ M.branches s = true) →
      ∃ t, TransformsTapes (tmPN_ext (stk.head?, b))
        (fun _ ws => ws = Function.update (fun _ => []) ⟨m, by omega⟩
          (delimit (encPass encS (streamState ((s, 0, none) : PassState σ)
            (passNext (toQueryMachine M none false)) (enc a) (enc a).length))))
        (fun _ ws ws' em => ws' = Function.update ws ⟨m + 1, by omega⟩
          (delimit (encPass encS ((M.stepState (enc a) s stk b, 0, none) : PassState σ))) ∧
          em = []) t (40 * U a)

private theorem stackAtoms_loop_spec {α σ SE SN : Type} {enc : α ↪ List Bool}
    {encS : σ ↪ List Bool} (M : CountingStackMachine σ) (start : α → σ)
    {m : ℕ} (tmE_ext : MultiTapeTM (m + 6) Bool SE) (tmN_ext : MultiTapeTM (m + 6) Bool SN)
    {cS : ℕ} {L U : α → ℕ}
    {tE sE tN sN : PassState σ × Bool → ℕ}
    (hS : ∀ a s stk, M.Reachable (enc a) (start a) s stk →
      (encS s).length ≤ cS * (Nat.log2 (enc a).length + 1))
    (hSL : ∀ a, Nat.log2 (enc a).length + 1 ≤ L a)
    (hU_large : ∀ a, 200 * (L a + 1) + (m + 6) ≤ U a)
    (hlen_pass : ∀ a s, (encS s).length ≤ cS * (Nat.log2 (enc a).length + 1) →
      ∀ {j : ℕ}, j ≤ (enc a).length → ∀ ans : Option Bool,
        (encPass encS ((s, j, ans) : PassState σ)).length ≤ L a)
    (hE₀ : ∀ x : PassState σ × Bool, TransformsTapes tmE_ext
      (fun _ ws => ws = Function.update (fun _ => []) ⟨m, by omega⟩
        (encProd (encPass encS) encBool x))
      (fun _ ws ws' em => ws' = ws ∧ em = []) (tE x) (sE x))
    (hN₀ : ∀ x : PassState σ × Bool, TransformsTapes tmN_ext
      (fun _ ws => ws = Function.update (fun _ => []) ⟨m, by omega⟩
        (encProd (encPass encS) encBool x))
      (fun _ ws ws' em =>
        ws' = Function.update ws ⟨m + 1, by omega⟩
          (delimit (encPass encS (passNext (toQueryMachine M none false) x))) ∧ em = [])
      (tN x) (sN x))
    (hsE_le : ∀ a q bit, (encPass encS q).length ≤ L a → sE (q, bit) ≤ 5 * U a)
    (hsN_le : ∀ a q bit, (encPass encS q).length ≤ L a →
      (encPass encS (passNext (toQueryMachine M none false) (q, bit))).length ≤ L a →
      sN (q, bit) ≤ 15 * U a)
    (a : α) (s : σ) (stk : List BitStackSym) (hreach : M.Reachable (enc a) (start a) s stk) :
    ∃ t, TransformsTapesAt
      (whileInput (streamRound (⟨(), fun _ bit => (none, some bit)⟩ : InputReader Bool Unit)
        tmE_ext tmN_ext ⟨m, by omega⟩ ⟨m + 1, by omega⟩ ⟨m + 2, by omega⟩
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
      (fun inp p ws => inp = enc a ∧ p.val = 1 ∧
        ws = Function.update (fun _ => []) ⟨m, by omega⟩
          (delimit (encPass encS ((s, 0, none) : PassState σ))))
      (fun inp _ _ p' ws' em => inp = enc a ∧ p'.val = 1 + (enc a).length ∧
        ws' = Function.update (fun _ => []) ⟨m, by omega⟩
          (delimit (encPass encS (streamState ((s, 0, none) : PassState σ)
            (passNext (toQueryMachine M none false)) (enc a) (enc a).length))) ∧
        em = [])
      t (2 * (m + 6) * (40 * U a) + (m + 6)) := by
  have hs := hS a s stk hreach
  let q (j : ℕ) := streamState ((s, 0, none) : PassState σ)
    (passNext (toQueryMachine M none false)) (enc a) j
  have hq (j : ℕ) (hj : j ≤ (enc a).length) : (encPass encS (q j)).length ≤ L a := by
    dsimp only [q]
    rw [QueryMachine.Simulation.streamState_passNext _ _ _ hj]
    exact hlen_pass a s hs hj _
  have hlg := hU_large a
  obtain ⟨T, hT_eq⟩ : ∃ T, T = ∑ j ∈ Finset.range (enc a).length,
      (tE (q j, (enc a).getD j false) + tN (q j, (enc a).getD j false)) := ⟨_, rfl⟩
  have hT (j : ℕ) (hj : j < (enc a).length) :
      tE (q j, (enc a)[j]) + tN (q j, (enc a)[j]) ≤ T := by
    rw [hT_eq, ← List.getD_eq_getElem _ false hj]
    exact Finset.single_le_sum
      (f := fun j => tE (q j, (enc a).getD j false) + tN (q j, (enc a).getD j false))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
  clear hT_eq
  have hloop := transformsTapesAt_streamLoop_encoded
    (⟨(), fun _ bit => (none, some bit)⟩ : InputReader Bool Unit)
    (fun bit => [bit]) (fun _ => List.cons_ne_nil _ _)
    (fun bit rest => by simp [InputReader.read])
    (V := (⟨m, by omega⟩ : Fin (m + 6))) (N := ⟨m + 1, by omega⟩) (F := ⟨m + 2, by omega⟩)
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    ((s, 0, none) : PassState σ) (enc a) (passNext (toQueryMachine M none false))
    (fun _ => ([] : List Bool)) hE₀ hN₀
    (roundCost := fun _ => T + 10 * U a)
    (sMax := 30 * U a) (lMax := L a)
    (fun j hj => by
      have ht := hT j hj
      have h₀ := hq j hj.le
      have h₁ := hq (j + 1) hj
      dsimp only [q] at ht h₀ h₁
      simp only [encBool_apply, List.length_singleton]
      omega)
    (fun j hj => by
      have h₀ := hq j hj.le
      have h₁ := hq (j + 1) hj
      have hE1 := hsE_le a (q j) (enc a)[j] h₀
      have hN1 := hsN_le a (q j) (enc a)[j] h₀ (by
        simpa only [q, ← streamState_succ ((s, 0, none) : PassState σ) _ _ hj] using h₁)
      dsimp only [q] at h₀ h₁ hE1 hN1
      omega)
    hq (fun _ _ => by
      simp only [encBool_apply, List.length_singleton]
      exact (Nat.succ_le_succ (Nat.zero_le _)).trans (hSL a))
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, List.flatMap_singleton',
    streamEmit_const_nil] at hloop
  exact ⟨_, hloop.imp (fun _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h) le_rfl (by
    have : 30 * U a + 16 * L a + 4 * (m + 6) + 26 ≤ 40 * U a := by omega
    exact Nat.add_le_add_right (Nat.mul_le_mul_left (2 * (m + 6)) this) (m + 6))⟩

private theorem exists_stackAtoms {α σ : Type}
    {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    (M : CountingStackMachine σ)
    (hquery : ComputableInSpace M.query encS encNat fun s => (encS s).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length)
    (haccept : ComputableInSpace M.accept encS encBool fun s => (encS s).length)
    (hbranches : ComputableInSpace M.branches encS encBool fun s => (encS s).length)
    (hstackOp : ComputableInSpace M.stackOp encS encStackOp fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (encProd encS encStepEnv) encS
      fun p => (encProd encS encStepEnv p).length)
    (start : α → σ)
    (hstart : ComputableInSpace start enc encS fun a => Nat.log2 (enc a).length + 1)
    (hsize : ∃ c, ∀ a s stk, M.Reachable (enc a) (start a) s stk →
      (encS s).length ≤ c * (Nat.log2 (enc a).length + 1)) :
    Nonempty (StackAtoms enc encS M start) := by
  classical
  let S : α → ℕ := fun a => Nat.log2 (enc a).length + 1
  obtain ⟨cS, hS⟩ := hsize
  have hS1 (a : α) : 1 ≤ S a := Nat.succ_pos _
  have hstart' : ComputableInSpace (fun a => ((start a, 0, none) : PassState σ)) enc
      (encPass encS) S :=
    (hstart.prod ((ComputableInSpace.constZero 0).prod (.constZero none))).mono_le fun _ => le_rfl
  obtain ⟨TI, cI, hI, -⟩ := Internal.NormalForm.space hstart'
  obtain ⟨cE, hE⟩ := computableInTimeAndSpace_of_const
    (encIn := encProd (encPass encS) encBool) (encOut := encBits) ([] : List Bool)
  obtain ⟨cPE, hPE⟩ := computableInTimeAndSpace_of_const
    (encIn := encPass encS) (encOut := encBits) ([] : List Bool)
  obtain ⟨TN, cN, hN, -⟩ := Internal.NormalForm.space
    (QueryMachine.Simulation.passNext_inSpace (M' := toQueryMachine M none false) hquery)
  have hnextFixed (top : Option BitStackSym) (b : Bool) :
      ComputableInSpace (toQueryMachine M top b).next (encProd encS (encSilentOption encBool)) encS
        fun p => (encProd encS (encSilentOption encBool) p).length :=
    (ComputableInSpace.budget_comp_linear hnext
      (ComputableInSpace.budget_prod (.fst _ _)
        (ComputableInSpace.budget_prod (.snd _ _)
          (ComputableInSpace.budget_prod (ComputableInSpace.budget_const top)
            (ComputableInSpace.budget_const b))))).of_enc_eq fun _ => rfl
  choose TPN cPN hPN _ using fun (p : Option BitStackSym × Bool) =>
    Internal.NormalForm.space
      (QueryMachine.Simulation.passEnd_inSpace (M' := toQueryMachine M p.1 p.2)
        (hnextFixed p.1 p.2) hhalted)
  have hfstPass : ComputableInSpace (fun q : PassState σ => q.1) (encPass encS) encS
      fun q => (encPass encS q).length :=
    ComputableInSpace.fst encS (encProd encNat (encSilentOption encBool))
  have hcontInSpace : ComputableInSpace
      (fun q : PassState σ => contWord (M.halted q.1) (M.branches q.1))
      (encPass encS) encBits fun q => (encPass encS q).length := by
    have h1 := ComputableInSpace.budget_comp_linear hhalted hfstPass
    have h2 := ComputableInSpace.budget_comp_linear hbranches hfstPass
    exact (ComputableInSpace.budget_ite h1 (ComputableInSpace.budget_const ([] : List Bool))
      (ComputableInSpace.budget_ite h2 (ComputableInSpace.budget_const [true])
        (ComputableInSpace.budget_const [false]))).of_enc_eq fun q => by
          cases M.halted q.1 <;> cases M.branches q.1 <;> rfl
  obtain ⟨TC, cC, hC, -⟩ := Internal.NormalForm.space hcontInSpace
  have hopInSpace (f : AuxPDA.StackOp BitStackSym → List Bool) :
      ComputableInSpace (fun q : PassState σ => f (M.stackOp q.1))
        (encPass encS) encBits fun q => (encPass encS q).length :=
    ComputableInSpace.budget_comp_linear (g := fun s => f (M.stackOp s))
      (ComputableInSpace.budget_finite (encC := encBits) f hstackOp) hfstPass
  obtain ⟨TO1, cO1, hO1, -⟩ := Internal.NormalForm.space (hopInSpace opWord1)
  obtain ⟨TO2, cO2, hO2, -⟩ := Internal.NormalForm.space (hopInSpace opWord2)
  have hfinInSpace : ComputableInSpace (fun q : PassState σ => [M.accept q.1])
      (encPass encS) encBits fun q => (encPass encS q).length :=
    ComputableInSpace.budget_comp_linear (haccept.of_enc_eq fun _ => rfl) hfstPass
  obtain ⟨TF, cF, hF, -⟩ := Internal.NormalForm.space hfinInSpace
  obtain ⟨cfr, hfr⟩ := Internal.NormalForm.linear <| ComputableInDegree.of_delimit (f := id)
    (encIn := encPass encS) (encMid := encDelimited (encPass encS)) fun _ => rfl
  obtain ⟨cuf, huf⟩ := Internal.NormalForm.linear <| ComputableInDegree.of_undelimit (f := id)
    (encIn := encDelimited (encPass encS)) (encMid := encPass encS) fun s => by simp
  obtain ⟨cI', hI'⟩ := ComputableTidilyInTimeAndSpace.comp_linear hfr hI
  obtain ⟨cN', hN'⟩ := ComputableTidilyInTimeAndSpace.comp_linear hfr hN
  obtain ⟨cF', hF'⟩ := ComputableTidilyInTimeAndSpace.comp_linear hF huf
  obtain ⟨cPE', hPE'⟩ := ComputableTidilyInTimeAndSpace.comp_linear
    (ComputableInTimeAndSpace.computableTidilyInTimeAndSpace hPE) huf
  choose cPN₁ hPN₁ using fun p => ComputableTidilyInTimeAndSpace.comp_linear (hPN p) huf
  choose cPN' hPN' using fun p => ComputableTidilyInTimeAndSpace.comp_linear hfr (hPN₁ p)
  obtain ⟨cC', hC'⟩ := ComputableTidilyInTimeAndSpace.comp_linear hC huf
  obtain ⟨cO1', hO1'⟩ := ComputableTidilyInTimeAndSpace.comp_linear hO1 huf
  obtain ⟨cO2', hO2'⟩ := ComputableTidilyInTimeAndSpace.comp_linear hO2 huf
  obtain ⟨kI, SI, _, tmI, htmI⟩ := hI'
  obtain ⟨kE, SE, _, tmE, htmE⟩ := (ComputableInTimeAndSpace.computableTidilyInTimeAndSpace hE)
  obtain ⟨kN, SN, _, tmN, htmN⟩ := hN'
  obtain ⟨kF, SF, _, tmF, htmF⟩ := hF'
  obtain ⟨kPE, SPE, _, tmPE, htmPE⟩ := hPE'
  choose kPN SPN finitePN tmPN htmPN using hPN'
  let : ∀ p, Finite (SPN p) := finitePN
  obtain ⟨kC, SC, _, tmC, htmC⟩ := hC'
  obtain ⟨kO1, SO1, _, tmO1, htmO1⟩ := hO1'
  obtain ⟨kO2, SO2, _, tmO2, htmO2⟩ := hO2'
  let kPNmax : ℕ := Finset.univ.sup fun p : Option BitStackSym × Bool => kPN p
  have hkPN_le (p : Option BitStackSym × Bool) : kPN p ≤ kPNmax :=
    Finset.le_sup (f := kPN) (Finset.mem_univ p)
  obtain ⟨m, hm_eq⟩ : ∃ m, m = kI + kE + kN + kF + kPE + kPNmax + kC + kO1 + kO2 + 12 := ⟨_, rfl⟩
  have hm_kI : kI + 1 ≤ m := by omega
  have hm_kE : kE + 2 ≤ m := by omega
  have hm_kN : kN + 3 ≤ m := by omega
  have hm_kF : kF + 2 ≤ m := by omega
  have hm_kPE : kPE + 2 ≤ m := by omega
  have hm_kPN (p : Option BitStackSym × Bool) : kPN p + 3 ≤ m := by have := hkPN_le p; omega
  have hm_kC : kC + 1 ≤ m := by omega
  have hm_kO1 : kO1 + 1 ≤ m := by omega
  have hm_kO2 : kO2 + 1 ≤ m := by omega
  clear hm_eq
  let K : ℕ := m + 6
  have hVN : stackSlot m 0 ≠ stackSlot m 1 := stackSlot_ne (by decide)
  have hVC : stackSlot m 0 ≠ stackSlot m 3 := stackSlot_ne (by decide)
  have hVO1 : stackSlot m 0 ≠ stackSlot m 4 := stackSlot_ne (by decide)
  have hVO2 : stackSlot m 0 ≠ stackSlot m 5 := stackSlot_ne (by decide)
  obtain ⟨eI, heI⟩ := Fin.exists_embedding_eq (K := K) (by omega) (Fin.last kI) (stackSlot m 0)
  obtain ⟨eE, heE⟩ := Fin.exists_embedding_eq (K := K) (by omega)
    (Fin.natAdd kE (0 : Fin 2)) (stackSlot m 0)
  obtain ⟨eN, heN, heN'⟩ := Fin.exists_embedding_eq₂ (K := K) (by omega)
    (i := Fin.natAdd (kN + 1) (0 : Fin 2)) (o := (Fin.last kN).castAdd 2)
    (by simp [Fin.ext_iff]) hVN
  obtain ⟨eF, heF⟩ := Fin.exists_embedding_eq (K := K) (by omega)
    (Fin.natAdd kF (0 : Fin 2)) (stackSlot m 0)
  obtain ⟨ePE, hePE⟩ := Fin.exists_embedding_eq (K := K) (by omega)
    (Fin.natAdd kPE (0 : Fin 2)) (stackSlot m 0)
  choose ePN hePN hePN' using fun p : Option BitStackSym × Bool =>
    Fin.exists_embedding_eq₂ (K := K) (by have := hm_kPN p; omega)
      (i := Fin.natAdd (kPN p + 1) (0 : Fin 2)) (o := (Fin.last (kPN p)).castAdd 2)
      (by simp [Fin.ext_iff]) hVN
  let eC := embedScratchIO kC m K hm_kC (by omega) (stackSlot m 0) (stackSlot m 3)
    (stackSlot_ge m 0) (stackSlot_ge m 3) hVC
  let eO1 := embedScratchIO kO1 m K hm_kO1 (by omega) (stackSlot m 0) (stackSlot m 4)
    (stackSlot_ge m 0) (stackSlot_ge m 4) hVO1
  let eO2 := embedScratchIO kO2 m K hm_kO2 (by omega) (stackSlot m 0) (stackSlot m 5)
    (stackSlot_ge m 0) (stackSlot_ge m 5) hVO2
  have hI₀ := fun a => (htmI a).outputToWord_onTape heI
  have hE₀ := fun x => (htmE x).inputFromWord_extendTapes true heE
  have hN₀ := fun x => (htmN x).onWords_extendTapes true heN heN'
  have hF₀ := fun x => (htmF x).inputFromWord_extendTapes true heF
  have hPE₀ := fun x => (htmPE x).inputFromWord_extendTapes true hePE
  have hPN₀ := fun p x => (htmPN p x).onWords_extendTapes true (hePN p) (hePN' p)
  have hC₀ := fun x =>
    onWords_embedScratchIO (htmC x) hm_kC (by omega) (stackSlot_ge m 0) (stackSlot_ge m 3) hVC
  have hO1₀ := fun x =>
    onWords_embedScratchIO (htmO1 x) hm_kO1 (by omega) (stackSlot_ge m 0) (stackSlot_ge m 4) hVO1
  have hO2₀ := fun x =>
    onWords_embedScratchIO (htmO2 x) hm_kO2 (by omega) (stackSlot_ge m 0) (stackSlot_ge m 5) hVO2
  clear hquery hhalted haccept hbranches hstackOp hnext hstart hstart' hnextFixed hfstPass
    hcontInSpace hopInSpace hfinInSpace
    hI hE hPE hN hPN hC hO1 hO2 hF hfr huf hPN₁
    htmI htmE htmN htmF htmPE htmPN htmC htmO1 htmO2
    heI heE heN heN' heF hePE hePN hePN'
  let cPNmax : ℕ := Finset.univ.sup fun p : Option BitStackSym × Bool =>
    cPN p + cPN₁ p + cPN' p
  obtain ⟨D, hD_eq⟩ : ∃ D, D = cfr + cuf + cI + cE + cPE + cN + cF + cC + cO1 + cO2 +
      cI' + cN' + cF' + cPE' + cC' + cO1' + cO2' + cPNmax + m + 250 := ⟨_, rfl⟩
  have hcfr_D : cfr ≤ D := by omega
  have hcuf_D : cuf ≤ D := by omega
  have hcI_D : cI ≤ D := by omega
  have hcE_D : cE ≤ D := by omega
  have hcPE_D : cPE ≤ D := by omega
  have hcI'_D : cI' ≤ D := by omega
  have hcN_D : cN ≤ D := by omega
  have hcN'_D : cN' ≤ D := by omega
  have hcF_D : cF ≤ D := by omega
  have hcF'_D : cF' ≤ D := by omega
  have hcPE'_D : cPE' ≤ D := by omega
  have hcC_D : cC ≤ D := by omega
  have hcC'_D : cC' ≤ D := by omega
  have hcO1_D : cO1 ≤ D := by omega
  have hcO1'_D : cO1' ≤ D := by omega
  have hcO2_D : cO2 ≤ D := by omega
  have hcO2'_D : cO2' ≤ D := by omega
  have hcPN_D (p : Option BitStackSym × Bool) : cPN p ≤ D ∧ cPN₁ p ≤ D ∧ cPN' p ≤ D := by
    have hle : cPN p + cPN₁ p + cPN' p ≤ cPNmax :=
      Finset.le_sup (f := fun p : Option BitStackSym × Bool => cPN p + cPN₁ p + cPN' p)
        (Finset.mem_univ p)
    omega
  have hDm_D : 200 + K ≤ D := by dsimp only [K]; omega
  clear hD_eq
  obtain ⟨L, hL_eq⟩ : ∃ L : α → ℕ, ∀ a, L a = (2 * cS + 7) * S a := ⟨_, fun _ => rfl⟩
  obtain ⟨U, hU_eq⟩ : ∃ U : α → ℕ, ∀ a, U a = D * (L a + 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨G, hG_eq⟩ : ∃ G, G = 2000 * (K + 5) * D * (2 * cS + 8) := ⟨_, rfl⟩
  have hSL (a : α) : S a ≤ L a := by rw [hL_eq]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hG_le (a : α) {coef : ℕ} (hc : coef ≤ 2000 * (K + 5)) : coef * U a ≤ G * S a := by
    have hLin : L a + 1 ≤ (2 * cS + 8) * S a := by rw [hL_eq]; linarith [hS1 a]
    rw [hU_eq, hG_eq]
    calc coef * (D * (L a + 1)) ≤ 2000 * (K + 5) * (D * ((2 * cS + 8) * S a)) := by gcongr
      _ = 2000 * (K + 5) * D * (2 * cS + 8) * S a := by ring
  have hU_large (a : α) : 200 * (L a + 1) + K ≤ U a := by
    rw [hU_eq]
    have hL1 : 1 ≤ L a + 1 := Nat.succ_pos _
    nlinarith
  have hU_mul (a : α) {c n : ℕ} (hc : c ≤ D) (hn : n ≤ L a) : c * (n + 1) ≤ U a := by
    rw [hU_eq]; exact Nat.mul_le_mul hc (by omega)
  have hU_two (a : α) {c n : ℕ} (hc : c ≤ D) (hn : n ≤ L a) : c * (2 * n + 1 + 1) ≤ 2 * U a := by
    have h1 := hU_mul a hc hn
    calc c * (2 * n + 1 + 1) = 2 * (c * (n + 1)) := by ring
      _ ≤ 2 * U a := Nat.mul_le_mul_left 2 h1
  have hU_three (a : α) {c n : ℕ} (hc : c ≤ D) (hn : n ≤ 2 * L a + 2) : c * (n + 1) ≤ 3 * U a := by
    have h1 := hU_mul a hc le_rfl
    calc c * (n + 1) ≤ c * (3 * (L a + 1)) := Nat.mul_le_mul_left c (by omega)
      _ = 3 * (c * (L a + 1)) := by ring
      _ ≤ 3 * U a := Nat.mul_le_mul_left 3 h1
  have hU_le (a : α) {c : ℕ} (hc : c ≤ D) : c ≤ U a :=
    (Nat.le_mul_of_pos_right c (Nat.succ_pos (L a))).trans (hU_mul a hc le_rfl)
  clear hU_eq hG_eq
  have hlen_pass (a : α) (s : σ) (hs : (encS s).length ≤ cS * S a)
      {j : ℕ} (hj : j ≤ (enc a).length) (ans : Option Bool) :
      (encPass encS ((s, j, ans) : PassState σ)).length ≤ L a := by
    have h1 := NondeterministicQueryMachine.length_passState_le (enc a) hs (le_refl (S a)) hj ans
    have := hS1 a
    rw [hL_eq]; nlinarith
  have hflag_spec {kF : ℕ} {SF' : Type} {tmF' : MultiTapeTM (kF + 1 + 2) Bool SF'}
      {eF' : Fin (kF + 1 + 2) ↪ Fin K} {T : Fin K} {f : σ → List Bool} {c1 c2 : ℕ}
      (hkF : kF + 1 ≤ m) (hc1 : c1 ≤ D) (hc2 : c2 ≤ D) (hf : ∀ s, (f s).length ≤ 1)
      {tF' : PassState σ → ℕ}
      (hT : ∀ x : PassState σ, TransformsTapes (tmF'.extendTapes eF')
        (fun _ ws => ws (stackSlot m 0) = delimit (encPass encS x) ∧ ws T = [] ∧
          ∀ l : Fin K, l.val < m → ws l = [])
        (fun _ ws ws' em => ws' = Function.update ws T (f x.1) ∧ em = [])
        (tF' x)
        (cuf * ((delimit (encPass encS x)).length + 1) + c1 * ((encPass encS x).length + 1) +
          c2 * ((encPass encS x).length + 1) + 2 * (delimit (encPass encS x)).length +
          2 * (f x.1).length + 3 * kF + 18 + (K - (kF + 1 + 2)))) :
      ∀ a s, (encS s).length ≤ cS * S a →
        ∃ t, TransformsTapes (tmF'.extendTapes eF')
          (fun _ ws => ws (stackSlot m 0) = delimit (encPass encS ((s, 0, none) : PassState σ)) ∧
            ws T = [] ∧ ∀ l : Fin K, l.val < m → ws l = [])
          (fun _ ws ws' em => ws' = Function.update ws T (f s) ∧ em = []) t (50 * U a) := by
    intro a s hs
    have hq := hlen_pass a s hs (Nat.zero_le _) none
    refine ⟨_, (hT (s, 0, none)).imp (fun _ _ h => h) (fun _ _ _ _ _ h => h) le_rfl ?_⟩
    have h1 := hU_mul a hc1 hq
    have h2 := hU_two a hcuf_D hq
    have h3 := hU_mul a hc2 hq
    have hfw := hf s
    have hlg := hU_large a
    simp only [length_delimit] at h1 h2 h3 ⊢
    omega
  have hfinSum {A B : Type} (hA : Finite A) (hB : Finite B) : Finite (A ⊕ B) := inferInstance
  refine ⟨{ m := m
            SI := _
            SE := _
            SN := _
            SF := _
            SPE := _
            SC := _
            SO1 := _
            SO2 := _
            SPN := fun p => _
            finI := by repeat (first | apply hfinSum | exact inferInstance)
            finE := by repeat (first | apply hfinSum | exact inferInstance)
            finN := by repeat (first | apply hfinSum | exact inferInstance)
            finF := by repeat (first | apply hfinSum | exact inferInstance)
            finPE := by repeat (first | apply hfinSum | exact inferInstance)
            finPN := fun p => by repeat (first | apply hfinSum | exact inferInstance)
            finC := by repeat (first | apply hfinSum | exact inferInstance)
            finO1 := by repeat (first | apply hfinSum | exact inferInstance)
            finO2 := by repeat (first | apply hfinSum | exact inferInstance)
            tmI_ext := tmI.outputToWord.extendTapes eI
            tmE_ext := (tmE.inputFromWord true).extendTapes eE
            tmN_ext := (tmN.onWords true).extendTapes eN
            tmF_ext := (tmF.inputFromWord true).extendTapes eF
            tmPE_ext := (tmPE.inputFromWord true).extendTapes ePE
            tmPN_ext := fun p => ((tmPN p).onWords true).extendTapes (ePN p)
            tmC_ext := (tmC.onWords true).extendTapes eC
            tmO1_ext := (tmO1.onWords true).extendTapes eO1
            tmO2_ext := (tmO2.onWords true).extendTapes eO2
            L := L
            U := U
            G := G
            cS := cS
            hS := hS
            hSL := hSL
            hG_le := hG_le
            hU_large := hU_large
            hlen_pass := hlen_pass
            hI_spec := ?_
            hC_spec := ?_
            hO1_spec := ?_
            hO2_spec := ?_
            hF_spec := ?_
            hLoop_spec := ?_
            hPE_spec := ?_
            hPN_spec := ?_ }⟩
  · intro a
    have hs0 : (encS (start a)).length ≤ cS * S a := hS a _ _ .init
    have hq0 := hlen_pass a (start a) hs0 (Nat.zero_le _) none
    refine ⟨_, (hI₀ a).imp
      (Q' := fun _ _ ws' em =>
        ws' = Function.update (fun _ => []) (stackSlot m 0)
          (delimit (encPass encS ((start a, 0, none) : PassState σ))) ∧
        em = []) (fun _ _ h => h) (fun _ _ _ _ _ h => h) le_rfl ?_⟩
    have h1 := hU_mul a hcI_D (hSL a)
    have h2 := hU_mul a hcfr_D hq0
    have h3 := hU_mul a hcI'_D hq0
    have hlg := hU_large a
    simp only [Function.comp_apply, id_eq, encDelimited_apply, length_delimit] at h2 h3 ⊢
    omega
  · exact hflag_spec hm_kC hcC_D hcC'_D
      (fun s => length_contWord_le (M.halted s) (M.branches s)) hC₀
  · exact hflag_spec hm_kO1 hcO1_D hcO1'_D (fun s => length_opWord1_le (M.stackOp s)) hO1₀
  · exact hflag_spec hm_kO2 hcO2_D hcO2'_D (fun s => length_opWord2_le (M.stackOp s)) hO2₀
  · intro a s hs
    have hq0 := hlen_pass a s hs (Nat.zero_le _) none
    refine ⟨_, (hF₀ (s, 0, none)).imp (fun _ _ h => h) (fun _ _ _ _ _ ⟨_, hem⟩ => hem) le_rfl ?_⟩
    have h1 := hU_mul a hcF_D hq0
    have h2 := hU_two a hcuf_D hq0
    have h3 := hU_mul a hcF'_D hq0
    have hlg := hU_large a
    simp only [id_eq, encDelimited_apply, length_delimit] at h1 h2 h3 ⊢
    omega
  · intro a s stk hreach
    exact stackAtoms_loop_spec M start _ _ hS hSL hU_large hlen_pass hE₀ hN₀
      (fun a q bit hq => by
        have hE1 := hU_le a hcE_D
        have hlg := hU_large a
        have hkE := hm_kE
        rw [length_encProd]
        simp only [encBool_apply, List.length_singleton]
        omega)
      (fun a q bit hq hq1 => by
        have hlenP : (encProd (encPass encS) encBool (q, bit)).length ≤ 2 * L a + 2 := by
          rw [length_encProd]; simp only [encBool_apply, List.length_singleton]; omega
        have hN_sp := hU_three a hcN_D hlenP
        have hN1 := hU_mul a hcN'_D hq1
        have hfr1 := hU_mul a hcfr_D hq1
        have hlg := hU_large a
        simp only [Function.comp_apply, id_eq, encDelimited_apply, length_delimit] at hN1 hfr1 ⊢
        omega)
      a s stk hreach
  · intro a s stk hreach
    have hs : (encS s).length ≤ cS * S a := hS a s stk hreach
    have hqn := length_streamState_passNext_le M (hlen_pass a s hs)
    refine ⟨_, (hPE₀ _).imp (fun _ _ h => h) (fun _ _ _ _ _ h => h) le_rfl ?_⟩
    have h1 := hU_two a hcuf_D hqn
    have h2 := hU_mul a hcPE'_D hqn
    have h3 := hU_le a hcPE_D
    have hlg := hU_large a
    simp only [id_eq, encDelimited_apply, length_delimit] at h1 h2 ⊢
    omega
  · intro a s stk hreach b hlive hbr
    have hs : (encS s).length ≤ cS * S a := hS a s stk hreach
    have hreach' := reachable_step_of_live hreach hlive hbr
    have hs' : (encS (M.stepState (enc a) s stk b)).length ≤ cS * S a := hS a _ _ hreach'
    have hqn := length_streamState_passNext_le M (hlen_pass a s hs)
    have hq' : (encPass encS ((M.stepState (enc a) s stk b, 0, none) : PassState σ)).length ≤ L a :=
      hlen_pass a _ hs' (Nat.zero_le _) none
    have hend : passEnd (toQueryMachine M stk.head? b) (streamState ((s, 0, none) : PassState σ)
        (passNext (toQueryMachine M none false)) (enc a) (enc a).length) =
        ((M.stepState (enc a) s stk b, 0, none) : PassState σ) := by
      have h := passEnd_streamState_stack M (enc a) stk.head? b s
      simpa [hlive, CountingStackMachine.stepState] using h
    obtain ⟨hcPN0, hcPN1, hcPN2⟩ := hcPN_D (stk.head?, b)
    refine ⟨_, (hPN₀ (stk.head?, b) _).imp (fun _ _ h => h)
      (fun _ _ _ _ _ h => by
        simpa only [Function.comp_apply, id_eq, encDelimited_apply, hend] using h)
      le_rfl ?_⟩
    have h1 := hU_mul a hcPN0 hqn
    have h2 := hU_two a hcuf_D hqn
    have h3 := hU_mul a hcPN1 hqn
    have h4 := hU_mul a hcfr_D hq'
    have h5 := hU_mul a hcPN2 hq'
    have hkpn := hm_kPN (stk.head?, b)
    have hlg := hU_large a
    simp only [Function.comp_apply, id_eq, encDelimited_apply, length_delimit, hend]
      at h1 h2 h3 h4 h5 ⊢
    omega

private theorem exists_stackRoutines {α σ : Type}
    {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    (M : CountingStackMachine σ)
    (hquery : ComputableInSpace M.query encS encNat fun s => (encS s).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length)
    (haccept : ComputableInSpace M.accept encS encBool fun s => (encS s).length)
    (hbranches : ComputableInSpace M.branches encS encBool fun s => (encS s).length)
    (hstackOp : ComputableInSpace M.stackOp encS encStackOp fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (encProd encS encStepEnv) encS
      fun p => (encProd encS encStepEnv p).length)
    (start : α → σ)
    (hstart : ComputableInSpace start enc encS fun a => Nat.log2 (enc a).length + 1)
    (hsize : ∃ c, ∀ a s stk, M.Reachable (enc a) (start a) s stk →
      (encS s).length ≤ c * (Nat.log2 (enc a).length + 1)) :
    Nonempty (StackRoutines enc M start) := by
  classical
  obtain ⟨A⟩ := exists_stackAtoms M hquery hhalted haccept hbranches hstackOp hnext
    start hstart hsize
  have : Finite A.SI := A.finI
  have : Finite A.SE := A.finE
  have : Finite A.SN := A.finN
  have : Finite A.SF := A.finF
  have : Finite A.SPE := A.finPE
  have : ∀ p, Finite (A.SPN p) := A.finPN
  have : Finite A.SC := A.finC
  have : Finite A.SO1 := A.finO1
  have : Finite A.SO2 := A.finO2
  let K : ℕ := A.m + 6
  let V := stackSlot A.m 0
  let N := stackSlot A.m 1
  let W := stackSlot A.m 2
  let C := stackSlot A.m 3
  let O₁ := stackSlot A.m 4
  let O₂ := stackSlot A.m 5
  have hVN : V ≠ N := stackSlot_ne (by decide)
  have hVW : V ≠ W := stackSlot_ne (by decide)
  have hNW : N ≠ W := stackSlot_ne (by decide)
  have hVC : V ≠ C := stackSlot_ne (by decide)
  have hVO1 : V ≠ O₁ := stackSlot_ne (by decide)
  have hVO2 : V ≠ O₂ := stackSlot_ne (by decide)
  have hCO1 : C ≠ O₁ := stackSlot_ne (by decide)
  have hCO2 : C ≠ O₂ := stackSlot_ne (by decide)
  have hO1O2 : O₁ ≠ O₂ := stackSlot_ne (by decide)
  let InitTM := (A.tmI_ext.seq A.tmC_ext).seq (A.tmO1_ext.seq A.tmO2_ext)
  let PassTM (top : Option BitStackSym) (b : Bool) :=
    (((clearWork Bool).extendTapes (tapeEmb O₂)).seq
      ((clearWork Bool).extendTapes (tapeEmb O₁))).seq
      ((passTM (⟨(), fun _ bit => (none, some bit)⟩ : InputReader Bool Unit)
        A.tmE_ext A.tmN_ext A.tmPE_ext (A.tmPN_ext (top, b))
        A.tmC_ext V N W C hVN hVW hNW).seq
        (A.tmO1_ext.seq A.tmO2_ext))
  let FinTM :=
    ((((clearWork Bool).extendTapes (tapeEmb O₂)).seq
      ((clearWork Bool).extendTapes (tapeEmb O₁))).seq
      ((clearWork Bool).extendTapes (tapeEmb C))).seq A.tmF_ext
  let B (s : σ) : Fin K → List Bool :=
    stackTapes V C O₁ O₂
      (delimit (encPass encS ((s, 0, none) : PassState σ)))
      (contWord (M.halted s) (M.branches s))
      (opWord1 (M.stackOp s)) (opWord2 (M.stackOp s))
  have hB_C (s : σ) : B s C = contWord (M.halted s) (M.branches s) := by
    simp [B, stackTapes, hCO1, hCO2]
  have hB_O1 (s : σ) : B s O₁ = opWord1 (M.stackOp s) := by
    simp [B, stackTapes, hO1O2]
  have hB_O2 (s : σ) : B s O₂ = opWord2 (M.stackOp s) := by
    simp [B, stackTapes]
  have hB_V (s : σ) : B s V = delimit (encPass encS ((s, 0, none) : PassState σ)) := by
    simp [B, stackTapes, hVC, hVO1, hVO2]
  have hC_from_V (a : α) (s : σ) (hs : (encS s).length ≤ A.cS * (Nat.log2 (enc a).length + 1)) :
      ∃ t, TransformsTapes A.tmC_ext
        (fun _ ws => ws = Function.update (fun _ => []) V
          (delimit (encPass encS ((s, 0, none) : PassState σ))))
        (fun _ ws ws' em => ws' = Function.update ws C
          (contWord (M.halted s) (M.branches s)) ∧ em = []) t (50 * A.U a) := by
    obtain ⟨tC, hCs⟩ := A.hC_spec a s hs
    refine ⟨tC, hCs.imp (fun _ ws h => ⟨by change ws V = _; simp [h],
      by change ws C = _; simp [h, hVC.symm],
      fun l hl => h ▸ update_lt_empty (stackSlot_ge A.m 0) (fun _ _ => rfl) _ l hl⟩)
      (fun _ _ _ _ _ h => h) le_rfl le_rfl⟩
  have hO12_spec (a : α) (s : σ) (hs : (encS s).length ≤ A.cS * (Nat.log2 (enc a).length + 1)) :
      ∃ t, TransformsTapes (A.tmO1_ext.seq A.tmO2_ext)
        (fun _ ws => ws = passTapes V C
          (delimit (encPass encS ((s, 0, none) : PassState σ)))
          (contWord (M.halted s) (M.branches s)))
        (fun _ _ ws' em => ws' = B s ∧ em = []) t (100 * A.U a) := by
    obtain ⟨tO1, hO1s⟩ := A.hO1_spec a s hs
    obtain ⟨tO2, hO2s⟩ := A.hO2_spec a s hs
    have hlt_pass : ∀ l : Fin K, l.val < A.m →
        passTapes V C (delimit (encPass encS ((s, 0, none) : PassState σ)))
          (contWord (M.halted s) (M.branches s)) l = [] :=
      update_lt_empty (stackSlot_ge A.m 3)
        (update_lt_empty (stackSlot_ge A.m 0) (fun _ _ => rfl) _) _
    have hO12 := (hO1s.imp
      (P' := fun _ ws => ws = passTapes V C
        (delimit (encPass encS ((s, 0, none) : PassState σ)))
        (contWord (M.halted s) (M.branches s)))
      (Q' := fun _ _ ws' em => ws' = Function.update
        (passTapes V C (delimit (encPass encS ((s, 0, none) : PassState σ)))
          (contWord (M.halted s) (M.branches s))) O₁ (opWord1 (M.stackOp s)) ∧ em = [])
      (fun _ ws h => ⟨by change ws V = _; simp [h, passTapes, hVC],
        by change ws O₁ = _; simp [h, passTapes, hCO1.symm, hVO1.symm],
        fun l hl => h ▸ hlt_pass l hl⟩)
      (fun _ ws ws' em hP ⟨hws', hem⟩ => ⟨by rw [hws', hP], hem⟩) le_rfl le_rfl).seq_eq
      (hO2s.imp
        (P' := fun _ ws => ws = Function.update
          (passTapes V C (delimit (encPass encS ((s, 0, none) : PassState σ)))
            (contWord (M.halted s) (M.branches s))) O₁ (opWord1 (M.stackOp s)))
        (Q' := fun _ _ ws' em => ws' = B s ∧ em = [])
        (fun _ ws h => ⟨by change ws V = _; simp [h, passTapes, hVO1, hVC],
          by change ws O₂ = _; simp [h, passTapes, hO1O2.symm, hCO2.symm, hVO2.symm],
          fun l hl => h ▸ update_lt_empty (stackSlot_ge A.m 4) hlt_pass _ l hl⟩)
        (fun _ ws ws' em hP ⟨hws', hem⟩ => ⟨by rw [hws', hP]; rfl, hem⟩) le_rfl le_rfl)
    exact ⟨_, hO12.imp (fun _ _ h => h) (fun _ _ _ _ _ ⟨hws, hem⟩ => ⟨hws, by simpa using hem⟩)
      le_rfl (by omega)⟩
  have hclr21_spec (a : α) (s : σ) :
      TransformsTapes (((clearWork Bool).extendTapes (tapeEmb O₂)).seq
        ((clearWork Bool).extendTapes (tapeEmb O₁)))
        (fun inp ws => inp = enc a ∧ ws = B s)
        (fun _ _ ws' em =>
          ws' = passTapes V C (delimit (encPass encS ((s, 0, none) : PassState σ)))
            (contWord (M.halted s) (M.branches s)) ∧ em = [])
        (3 * ((opWord2 (M.stackOp s)).length + 1) + 3 * ((opWord1 (M.stackOp s)).length + 1))
        ((opWord2 (M.stackOp s)).length + 1 + K + ((opWord1 (M.stackOp s)).length + 1 + K)) := by
    let pT := passTapes V C (delimit (encPass encS ((s, 0, none) : PassState σ)))
      (contWord (M.halted s) (M.branches s))
    have h1 := clearTape_update_spec O₂ (opWord2 (M.stackOp s))
      (Function.update pT O₁ (opWord1 (M.stackOp s)))
      (by simp [pT, passTapes, hO1O2.symm, hCO2.symm, hVO2.symm]) (· = enc a)
    have h2 := clearTape_update_spec O₁ (opWord1 (M.stackOp s)) pT
      (by simp [pT, passTapes, hCO1.symm, hVO1.symm]) (fun _ => True)
    exact (h1.seq_eq (h2.imp (fun _ _ h => ⟨trivial, h⟩) (fun _ _ _ _ _ h => h) le_rfl le_rfl)).imp
      (fun _ _ h => h) (fun _ _ _ _ _ ⟨hws, hem⟩ => ⟨hws, by simpa using hem⟩) le_rfl le_rfl
  have hfinSum {X Y : Type} (hX : Finite X) (hY : Finite Y) : Finite (X ⊕ Y) := inferInstance
  refine ⟨{ k := K
            SI := _
            SP := fun top b => _
            SF := _
            finiteI := by repeat (first | apply hfinSum | exact inferInstance)
            finiteP := fun top b => by repeat (first | apply hfinSum | exact inferInstance)
            finiteF := by repeat (first | apply hfinSum | exact inferInstance)
            InitTM := InitTM
            PassTM := PassTM
            FinTM := FinTM
            C := C
            O₁ := O₁
            O₂ := O₂
            B := B
            hB_C := hB_C
            hB_O1 := hB_O1
            hB_O2 := hB_O2
            G := A.G
            hB_len := ?_
            hInit_spec := ?_
            hPass_spec := ?_
            hFin_spec := ?_ }⟩
  · intro a s stk hreach i
    have hs := A.hS a s stk hreach
    have hq := A.hlen_pass a s hs (Nat.zero_le _) none
    have hc1 := length_contWord_le (M.halted s) (M.branches s)
    have ho1 := length_opWord1_le (M.stackOp s)
    have ho2 := length_opWord2_le (M.stackOp s)
    have hlg := A.hU_large a
    have hG1 := A.hG_le a (coef := 1) (by omega)
    by_cases h1 : i = O₂
    · subst h1; rw [hB_O2]; omega
    · by_cases h2 : i = O₁
      · subst h2; rw [hB_O1]; omega
      · by_cases h3 : i = C
        · subst h3; rw [hB_C]; omega
        · by_cases h4 : i = V
          · subst h4; rw [hB_V, length_delimit]; omega
          · have hnil : B s i = [] := by
              simp only [B, stackTapes, Function.update_of_ne h1,
                Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h4]
            rw [hnil]; exact Nat.zero_le _
  · intro a
    have hs0 := A.hS a _ _ .init
    obtain ⟨tI, hI0⟩ := A.hI_spec a
    obtain ⟨tC, hCm⟩ := hC_from_V a (start a) hs0
    obtain ⟨tO12, hO12⟩ := hO12_spec a (start a) hs0
    have hIC := hI0.seq_eq (hCm.imp (fun _ _ h => h)
      (fun _ ws ws' em hP ⟨hws', hem⟩ => ⟨by rw [hws', hP], hem⟩) le_rfl le_rfl)
    refine ⟨_, (hIC.seq_eq hO12).imp (fun _ _ h => h)
      (fun _ _ _ _ _ ⟨hws, hem⟩ => ⟨hws, by simpa using hem⟩) le_rfl
      (le_trans (by omega) (A.hG_le a (coef := 200) (by omega)))⟩
  · intro a s stk hreach b hlive hbr
    let s' := M.stepState (enc a) s stk b
    have hreach' := reachable_step_of_live hreach hlive hbr
    have hs := A.hS a s stk hreach
    have hs' := A.hS a _ _ hreach'
    have hq0 := A.hlen_pass a s hs (Nat.zero_le _) none
    have hqn := length_streamState_passNext_le M (A.hlen_pass a s hs)
    have hq' := A.hlen_pass a s' hs' (Nat.zero_le _) none
    obtain ⟨tL, hloop'⟩ := A.hLoop_spec a s stk hreach
    obtain ⟨tPE, hEe⟩ := A.hPE_spec a s stk hreach
    obtain ⟨tPN, hNe⟩ := A.hPN_spec a s stk hreach b hlive hbr
    obtain ⟨tC, hCm⟩ := hC_from_V a s' hs'
    obtain ⟨tO12, hO12⟩ := hO12_spec a s' hs'
    have hpass := transformsTapes_passTM hVN hVW hNW hVC (enc a)
      (delimit (encPass encS ((s, 0, none) : PassState σ)))
      (delimit (encPass encS (streamState ((s, 0, none) : PassState σ)
        (passNext (toQueryMachine M none false)) (enc a) (enc a).length))) [] []
      (delimit (encPass encS ((s', 0, none) : PassState σ)))
      (contWord (M.halted s) (M.branches s)) (contWord (M.halted s') (M.branches s'))
      hloop' hEe hNe hCm
    have hbody := (hpass.imp (fun _ _ h => h)
      (fun _ _ _ _ _ ⟨hws, hem⟩ => ⟨hws, by simpa using hem⟩) le_rfl le_rfl).seq_eq hO12
    have hfull := transformsTapes_seq (hclr21_spec a s) hbody
      (fun _ _ _ _ hP hQ => ⟨hP.1, hQ.1⟩)
    refine ⟨_, hfull.imp (fun _ _ h => h)
      (fun _ _ ws' em _ ⟨_, _, _, ⟨_, rfl⟩, ⟨hws, hem⟩, rfl⟩ => ⟨hws, by simpa using hem⟩)
      le_rfl ?_⟩
    have hc1 := length_contWord_le (M.halted s) (M.branches s)
    have ho1 := length_opWord1_le (M.stackOp s)
    have ho2 := length_opWord2_le (M.stackOp s)
    have hlg := A.hU_large a
    have h2K : 2 * (A.m + 6) * (40 * A.U a) ≤ 80 * (A.m + 6) * A.U a := by ring_nf; exact le_rfl
    have hsum : 80 * (A.m + 6) * A.U a + 500 * A.U a ≤ 2000 * (A.m + 6 + 5) * A.U a := by
      have : (80 * (A.m + 6) + 500) * A.U a ≤ 2000 * (A.m + 6 + 5) * A.U a :=
        Nat.mul_le_mul_right _ (by omega)
      linarith
    have hG := A.hG_le a (coef := 2000 * (A.m + 6 + 5)) le_rfl
    simp only [length_delimit]
    omega
  · intro a s stk hreach
    have hs := A.hS a s stk hreach
    have hclrC := clearTape_update_spec C (contWord (M.halted s) (M.branches s))
      (Function.update (fun _ => []) V (delimit (encPass encS ((s, 0, none) : PassState σ))))
      (by simp [hVC.symm]) (fun _ => True)
    have hclrAll := (hclr21_spec a s).seq_eq
      (hclrC.imp (fun _ _ h => ⟨trivial, h⟩) (fun _ _ _ _ _ h => h) le_rfl le_rfl)
    obtain ⟨tF, hF0⟩ := A.hF_spec a s hs
    have hfull := transformsTapes_seq hclrAll hF0 (fun _ _ _ _ _ hQ => hQ.1)
    have hc1 := length_contWord_le (M.halted s) (M.branches s)
    have ho1 := length_opWord1_le (M.stackOp s)
    have ho2 := length_opWord2_le (M.stackOp s)
    have hlg := A.hU_large a
    refine ⟨_, hfull.imp (fun _ _ h => h)
      (fun _ _ _ em _ ⟨_, _, _, ⟨_, h1⟩, h2, h3⟩ => by simpa [h1, h2] using h3) le_rfl
      (le_trans (by omega) (A.hG_le a (coef := 200) (by omega)))⟩

/-- **End-to-end native compilation of a logarithmic-space, polynomial-time
`CountingStackMachine` to a native `CountingAuxPDA`.** -/
public theorem CountingStackMachine.exists_countingAuxPDA_logSpace {α σ : Type}
    {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    (M : CountingStackMachine σ)
    (hquery : ComputableInSpace M.query encS encNat fun s => (encS s).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length)
    (haccept : ComputableInSpace M.accept encS encBool fun s => (encS s).length)
    (hbranches : ComputableInSpace M.branches encS encBool fun s => (encS s).length)
    (hstackOp : ComputableInSpace M.stackOp encS encStackOp fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (encProd encS encStepEnv) encS
      fun p => (encProd encS encStepEnv p).length)
    (start : α → σ)
    (hstart : ComputableInSpace start enc encS fun a => Nat.log2 (enc a).length + 1)
    (hsize : ∃ c, ∀ a s stk, M.Reachable (enc a) (start a) s stk →
      (encS s).length ≤ c * (Nat.log2 (enc a).length + 1))
    (time : α → ℕ)
    (hpoly : PolyBounded (fun a => (enc a).length) time)
    (hhalt : ∀ a, M.HaltsIn (enc a) (time a) (start a) []) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State)
      (A : CountingAuxPDA k Bool BitStackSym State) (c : ℕ) (tNat : α → ℕ),
      PolyBounded (fun a => (enc a).length) tNat ∧
      A.CountsInTimeAndSpace enc
        (fun a => M.countAccept (enc a) (time a) (start a) [])
        (fun a => c * (Nat.log2 (enc a).length + 1)) tNat := by
  classical
  obtain ⟨R⟩ := exists_stackRoutines M hquery hhalted haccept hbranches hstackOp hnext
    start hstart hsize
  let S : α → ℕ := fun a => Nat.log2 (enc a).length + 1
  have hS1 (a : α) : 1 ≤ S a := Nat.succ_pos _
  let A_nat := StackNative.countingAuxPDA R.InitTM R.PassTM R.FinTM R.C R.O₁ R.O₂
  have : Finite R.SI := R.finiteI
  have : ∀ top b, Finite (R.SP top b) := R.finiteP
  have : Finite R.SF := R.finiteF
  let _ : Fintype R.SI := Fintype.ofFinite R.SI
  let _ : Fintype R.SF := Fintype.ofFinite R.SF
  let mI := Fintype.card R.SI
  let mF := Fintype.card R.SF
  let mP := Finset.univ.sup fun p : Option BitStackSym × Bool =>
    @Fintype.card (R.SP p.1 p.2) (Fintype.ofFinite (R.SP p.1 p.2))
  let M_max := max (max mI mF) mP
  let polyDet (n : ℕ) : ℕ :=
    (n + 2) * (M_max + 1) * (3 ^ (2 * (R.G * (Nat.log2 n + 1)) + 1)) ^ R.k *
      (2 * (R.G * (Nat.log2 n + 1)) + 1) ^ R.k
  have hpolyDet : PolyBounded (fun a => (enc a).length) (fun a => polyDet (enc a).length) :=
    PolyBounded.of_polynomiallyBounded _ (polynomiallyBounded_windowTime R.k M_max R.G)
  let tNat (a : α) : ℕ := polyDet (enc a).length + (time a * (polyDet (enc a).length + 2) +
    (polyDet (enc a).length + 1))
  have htNatPoly : PolyBounded (fun a => (enc a).length) tNat :=
    hpolyDet.add ((hpoly.mul (hpolyDet.add (.const 2))).add (hpolyDet.add (.const 1)))
  have hdetBound {St : Type} [Fintype St] (hm : Fintype.card St ≤ M_max)
      (D_tm : MultiTapeTM R.k Bool St) {a : α} {ws : Fin R.k → List Bool} {out : List Bool}
      (hwsLen : ∀ i, (ws i).length ≤ R.G * S a)
      {Q : List Bool → (Fin R.k → List Bool) → (Fin R.k → List Bool) → List Bool → Prop} {t : ℕ}
      (hT : TransformsTapes D_tm (fun inp w => inp = enc a ∧ w = ws) Q t (R.G * S a)) :
      ∃ ws' e, Q (enc a) ws ws' e ∧
        ∃ q : RelSeries (D_tm.runningStepRel (enc a)),
          q.head = wordsCfg (enc a) (some D_tm.q₀) ws out ∧
          q.last = wordsCfg (enc a) none ws' (out ++ e) ∧
          q.length ≤ polyDet (enc a).length := by
    obtain ⟨ws', e, hQ, q₀, hqhead, hqlast, _, hspace⟩ := hT (enc a) ws out ⟨rfl, rfl⟩
    obtain ⟨q, hhead', hlast', _, hmem⟩ := q₀.exists_running (by rw [hqlast]; rfl)
    have hwin := MultiTapeNTM.RunPath.inWindow_of_space_le (p := q₀) (by simp [hqhead]) hspace
    have hlen := runningLength_le_of_inWindow D_tm q (by rw [hlast', hqlast]; rfl)
      (fun c hc j => hwin c (hmem c hc) j)
      (fun j z hz => by
        rw [hhead', hqhead]
        simp only [wordsCfg, tapeOfList]
        cases z with
        | ofNat n =>
          exact List.getElem?_eq_none (by
            have hle := hwsLen j
            have hnot : ¬(n ≤ R.G * S a) := fun h => hz (mem_window.mpr (by simpa using h))
            omega)
        | negSucc _ => rfl)
    have hleM : q.length ≤ polyDet (enc a).length :=
      hlen.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.succ_le_succ hm))))
    exact ⟨ws', e, hQ, q, hhead'.trans hqhead, hlast'.trans hqlast, hleM⟩
  refine ⟨R.k, _, inferInstance, A_nat, R.k * (2 * R.G + 1), tNat, htNatPoly, fun a => ?_⟩
  let Inv (ws : Fin R.k → List Bool) (stk : List BitStackSym) : Prop :=
    ∃ s, M.Reachable (enc a) (start a) s stk ∧ ws = R.B s
  have hSpace : A_nat.toAuxPDA.RunsInSpace (enc a) (R.k * (2 * R.G + 1) * S a) := by
    refine (StackNative.runsInSpace_of_transforms R.InitTM R.PassTM R.FinTM R.C R.O₁ R.O₂ Inv
      (fun ws stk ⟨s, _, hws⟩ => ⟨by rw [hws, R.hB_C]; cases M.halted s <;> cases M.branches s <;>
          simp [contWord], M.stackOp s, by rw [hws, R.hB_O1], by rw [hws, R.hB_O2]⟩)
      ((R.hInit_spec a).choose_spec.imp (fun _ _ h => h)
        (fun _ _ _ _ _ ⟨hws, _⟩ => ⟨start a, .init, hws⟩) le_rfl le_rfl)
      (fun top b ws stk ⟨s, hreach, hws⟩ htop hbr => by
        subst hws; subst htop
        rw [R.hB_C] at hbr
        have hlive : M.halted s = false := by
          cases hh : M.halted s <;> simp [contWord, hh] at hbr ⊢
        have hbr' : M.branches s = false ∧ b = false ∨ M.branches s = true := by
          rcases hbr with ⟨hC, rfl⟩ | hC
          · exact Or.inl ⟨by simpa [contWord, hlive] using hC, rfl⟩
          · exact Or.inr (by simpa [contWord, hlive] using hC)
        have hreach' := reachable_step_of_live hreach hlive hbr'
        obtain ⟨tP, htP⟩ := R.hPass_spec a s stk hreach b hlive hbr'
        refine ⟨tP, htP.imp (fun _ _ h => h) (fun _ _ _ _ _ ⟨hws', _⟩ => ?_) le_rfl le_rfl⟩
        exact ⟨M.stackOp (M.stepState (enc a) s stk b), hws'.symm ▸ R.hB_O1 _,
          hws'.symm ▸ R.hB_O2 _, M.stepState (enc a) s stk b, hreach', hws'⟩)
      (fun ws stk ⟨s, hreach, hws⟩ => by
        subst hws
        obtain ⟨tF, htF⟩ := R.hFin_spec a s stk hreach
        exact ⟨tF, htF.imp (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl le_rfl⟩)).mono ?_
    have hS1a : 1 ≤ Nat.log2 (enc a).length + 1 := Nat.succ_pos _
    dsimp only [S]
    nlinarith
  have hCheck := StackNative.check_haltsWithin_and_acceptCount R.InitTM R.PassTM R.FinTM
    R.C R.O₁ R.O₂ M (start a) R.B R.hB_C R.hB_O1 R.hB_O2
    (T_pass := polyDet (enc a).length) (T_fin := polyDet (enc a).length)
    (fun s stk b hreach hlive hbr => by
      obtain ⟨tP, htP⟩ := R.hPass_spec a s stk hreach b hlive hbr
      let _ : Fintype (R.SP stk.head? b) := Fintype.ofFinite (R.SP stk.head? b)
      have hmP : Fintype.card (R.SP stk.head? b) ≤ M_max :=
        (Finset.le_sup (f := fun p : Option BitStackSym × Bool =>
          @Fintype.card (R.SP p.1 p.2) (Fintype.ofFinite (R.SP p.1 p.2)))
          (Finset.mem_univ (stk.head?, b))).trans (le_max_right _ _)
      obtain ⟨ws', e, ⟨hws', he⟩, q, hqhead, hqlast, hqlen⟩ :=
        hdetBound hmP (R.PassTM stk.head? b) (R.hB_len a s stk hreach) htP
      exact ⟨q, hqhead, by simpa [hws', he] using hqlast, hqlen⟩)
    (fun s stk hreach _ => by
      obtain ⟨tF, htF⟩ := R.hFin_spec a s stk hreach
      have hmF : Fintype.card R.SF ≤ M_max := (le_max_right mI mF).trans (le_max_left _ _)
      obtain ⟨ws', e, he, q, hqhead, hqlast, hqlen⟩ :=
        hdetBound hmF R.FinTM (R.hB_len a s stk hreach) htF
      exact ⟨q, hqhead, ws', by simpa [he] using hqlast, hqlen⟩)
    .init (hhalt a)
  obtain ⟨tI, htI⟩ := R.hInit_spec a
  have hmI : Fintype.card R.SI ≤ M_max := (le_max_left mI mF).trans (le_max_left _ _)
  obtain ⟨wsI, eI', ⟨hwsI, heI'⟩, qI, hqIhead, hqIlast, hqIlen⟩ :=
    hdetBound hmI R.InitTM (ws := fun _ => []) (out := []) (fun _ => Nat.zero_le _) htI
  have hdetI := StackNative.run_det_routine R.InitTM R.PassTM R.FinTM R.C R.O₁ R.O₂ R.InitTM
    StackNative.initState (StackNative.init_step_act R.InitTM R.PassTM R.FinTM R.C R.O₁ R.O₂) qI []
  have hIHeadEq : (⟨qI.head.mapState StackNative.initState, []⟩ :
      AuxPDA.Cfg R.k Bool BitStackSym _ (enc a)) = A_nat.toAuxPDA.initCfg (enc a) := by
    rw [hqIhead, mapState_wordsCfg]
    refine congrArg (AuxPDA.Cfg.mk · []) ?_
    simp only [wordsCfg, CountingAuxPDA.toAuxPDA, A_nat,
      StackNative.countingAuxPDA, StackNative.initState]
    congr 1
    funext i z; cases z <;> rfl
  have hILastEq : (⟨qI.last.mapState (StackNative.initState (SP := R.SP) (SF := R.SF)), []⟩ :
      AuxPDA.Cfg R.k Bool BitStackSym (StackNative.State R.SI R.SP R.SF) (enc a)) =
      ⟨wordsCfg (enc a) (some .check) (R.B (start a)) [], []⟩ := by
    rw [hqIlast, hwsI, heI', List.nil_append, mapState_wordsCfg]; rfl
  have hInitHalt : A_nat.HaltsWithin (qI.length + (time a * (polyDet (enc a).length + 2) +
      (polyDet (enc a).length + 1))) (A_nat.toAuxPDA.initCfg (enc a)) :=
    hIHeadEq ▸ hdetI.1 _ (hILastEq ▸ hCheck.1)
  have hInitLe : qI.length + (time a * (polyDet (enc a).length + 2) +
      (polyDet (enc a).length + 1)) ≤ tNat a := by
    dsimp only [tNat]; omega
  refine ⟨hSpace, hInitHalt.mono hInitLe, ?_⟩
  exact (by
    rw [CountingAuxPDA.acceptCount, hInitHalt.branchCount_eq hInitLe, ← CountingAuxPDA.acceptCount,
      ← hIHeadEq, hdetI.2.1 _, hILastEq, hCheck.2] :
    A_nat.acceptCount (tNat a) (A_nat.toAuxPDA.initCfg (enc a)) =
      M.countAccept (enc a) (time a) (start a) []).symm

end Compiler

end Turing
