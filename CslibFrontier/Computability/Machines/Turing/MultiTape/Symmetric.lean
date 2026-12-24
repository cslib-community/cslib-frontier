/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-!
# Symmetric multi-tape Turing machines

Formalizes Lewis and Papadimitriou's peeking multi-tape Turing machine model and its syntactic
symmetry condition (`Turing.PeekingMultiTapeNTM.IsSymmetric`, `Turing.MultiTapeSTM`)
[LewisPapadimitriou1982].

Each transition specifies a local two-cell peeking move on the read-only input tape (with distinct
left and right endmarkers `InputSym.leftEnd`, `InputSym.rightEnd`) and on each of the `k`
bi-infinite work tapes (`WorkMove`). Every transition has a syntactic inverse `SymTransition.inv`
that exactly transposes its one-step configuration relation (`SymTransition.step_inv_iff`). A
machine is symmetric (`PeekingMultiTapeNTM.IsSymmetric`) when its transition relation is closed
under `SymTransition.inv`, which immediately makes its configuration graph undirected
(`PeekingMultiTapeNTM.IsSymmetric.step_iff`).

## Main definitions

* `Turing.InputSym`, `Turing.inputSymAt`: input-tape symbols with explicit left/right endmarkers.
* `Turing.InputMove`, `Turing.WorkMove`, `Turing.SymTransition`: peeking local moves and their
  syntactic inverses.
* `Turing.SymCfg`: configurations of a peeking multi-tape machine.
* `Turing.PeekingMultiTapeNTM`, `Turing.PeekingMultiTapeNTM.IsSymmetric`, `Turing.MultiTapeSTM`:
  peeking nondeterministic and symmetric multi-tape Turing machines.
* `Turing.PeekingMultiTapeNTM.RunsInSpace`, `Turing.PeekingMultiTapeNTM.Accepts`,
  `Turing.PeekingMultiTapeNTM.RecognizesInSpace`: space bounds and recognition.
* `Turing.symmetrizeTM`: symmetric multi-tape machine simulating a reversible `MultiTapeTM`.

## Main results

* `Turing.SymTransition.step_inv_iff`: syntactic inversion transposes single-step transitions.
* `Turing.PeekingMultiTapeNTM.IsSymmetric.step_iff`: symmetric machines have undirected
  configuration graphs.
* `Turing.PeekingMultiTapeNTM.RunPath.natAbs_lt_workTapeSpace`: reachable head positions and
  non-blank cells lie strictly within the space used per tape.
* `Turing.symmetrizeTM_reachable_iff`: exact connected component of `initCfg` for a symmetrized
  reversible `MultiTapeTM` whose initial state is not re-entered.

## References

* [H. R. Lewis, C. H. Papadimitriou, *Symmetric space-bounded computation*, Theoretical Computer
  Science 19(2):161–187, 1982][LewisPapadimitriou1982]
-/

@[expose] public section

namespace Turing

variable {k : ℕ} {Symbol State : Type*}

/-! ### Peeking input and work-tape moves -/

/-- Symbols visible on the read-only input tape, distinguishing left and right endmarkers from
interior input symbols [LewisPapadimitriou1982]. -/
inductive InputSym (Symbol : Type*) where
  /-- Left endmarker at position `0`. -/
  | leftEnd
  /-- Right endmarker at position `input.length + 1`. -/
  | rightEnd
  /-- Interior input symbol `a`. -/
  | sym (a : Symbol)
deriving DecidableEq

/-- Forget the left/right endmarker distinction to match `MultiTapeTM`'s `Option Symbol`. -/
def InputSym.toOption : InputSym Symbol → Option Symbol
  | .leftEnd => none
  | .rightEnd => none
  | .sym a => some a

@[simp]
theorem InputSym.toOption_leftEnd : (InputSym.leftEnd : InputSym Symbol).toOption = none := rfl

@[simp]
theorem InputSym.toOption_rightEnd : (InputSym.rightEnd : InputSym Symbol).toOption = none := rfl

@[simp]
theorem InputSym.toOption_sym (a : Symbol) : (InputSym.sym a).toOption = some a := rfl

/-- The symbol at input-head position `p : Fin (input.length + 2)`, with `.leftEnd` at `0` and
`.rightEnd` at `input.length + 1`. -/
def inputSymAt (input : List Symbol) (p : Fin (input.length + 2)) : InputSym Symbol :=
  if h0 : p.val = 0 then .leftEnd
  else if h : p.val ≤ input.length then .sym (input[p.val - 1]'(by omega))
  else .rightEnd

/-- `inputSymAt` refines `Turing.inputAt` by distinguishing the two endmarkers. -/
theorem inputSymAt_toOption (input : List Symbol) (p : Fin (input.length + 2)) :
    (inputSymAt input p).toOption = inputAt input p.val := by
  unfold inputSymAt inputAt
  split_ifs with h0 hle
  · rfl
  · simp only [InputSym.toOption]
    rw [List.getElem?_eq_getElem (by omega)]
  · simp only [InputSym.toOption]
    rw [List.getElem?_eq_none (by omega)]

/-- A peeking local move on the read-only input tape [LewisPapadimitriou1982]. -/
inductive InputMove (Symbol : Type*) where
  /-- Stay in place, reading `a`. -/
  | stay (a : InputSym Symbol)
  /-- Move right by `1`, seeing `a` at the source cell and `b` at the destination cell. -/
  | right (a b : InputSym Symbol)
  /-- Move left by `1`, seeing `a` at the source cell and `b` at the destination cell. -/
  | left (a b : InputSym Symbol)
deriving DecidableEq

/-- Syntactic inverse of a peeking input-tape move. -/
def InputMove.inv (m : InputMove Symbol) : InputMove Symbol :=
  m.casesOn InputMove.stay (fun a b => .left b a) (fun a b => .right b a)

@[simp]
theorem InputMove.inv_inv (m : InputMove Symbol) : m.inv.inv = m := by
  cases m <;> rfl

/-- Relational semantics of a peeking input-tape move from `p₁` to `p₂`. -/
def InputMove.Applies (m : InputMove Symbol) (input : List Symbol)
    (p₁ p₂ : Fin (input.length + 2)) : Prop :=
  m.casesOn
    (fun a => p₂ = p₁ ∧ inputSymAt input p₁ = a)
    (fun a b => p₂.val = p₁.val + 1 ∧ inputSymAt input p₁ = a ∧ inputSymAt input p₂ = b)
    (fun a b => p₁.val = p₂.val + 1 ∧ inputSymAt input p₁ = a ∧ inputSymAt input p₂ = b)

@[simp]
theorem InputMove.applies_inv_iff (m : InputMove Symbol) (input : List Symbol)
    (p₁ p₂ : Fin (input.length + 2)) :
    m.inv.Applies input p₂ p₁ ↔ m.Applies input p₁ p₂ := by
  cases m <;> simp only [inv, Applies]
  · constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩
  · constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩
  · constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩

/-- A peeking two-cell move on a bi-infinite work tape [LewisPapadimitriou1982]. -/
inductive WorkMove (Symbol : Type*) where
  /-- Stay in place, replacing `a` with `b`. -/
  | stay (a b : Option Symbol)
  /-- Move right by `1`, replacing `(a, b)` at `(p, p + 1)` with `(c, d)`. -/
  | right (a b c d : Option Symbol)
  /-- Move left by `1`, replacing `(a, b)` at `(p, p - 1)` with `(c, d)`. -/
  | left (a b c d : Option Symbol)
deriving DecidableEq

/-- Syntactic inverse of a peeking work-tape move. -/
def WorkMove.inv (m : WorkMove Symbol) : WorkMove Symbol :=
  m.casesOn (fun a b => .stay b a) (fun a b c d => .left d c b a) (fun a b c d => .right d c b a)

@[simp]
theorem WorkMove.inv_inv (m : WorkMove Symbol) : m.inv.inv = m := by
  cases m <;> rfl

/-- Relational semantics of a peeking work-tape move from `(t₁, p₁)` to `(t₂, p₂)`. -/
def WorkMove.Applies (m : WorkMove Symbol) (t₁ : ℤ → Option Symbol) (p₁ : ℤ)
    (t₂ : ℤ → Option Symbol) (p₂ : ℤ) : Prop :=
  m.casesOn
    (fun a b => p₂ = p₁ ∧ t₁ p₁ = a ∧ t₂ p₁ = b ∧ ∀ z, z ≠ p₁ → t₂ z = t₁ z)
    (fun a b c d => p₂ = p₁ + 1 ∧ t₁ p₁ = a ∧ t₁ p₂ = b ∧ t₂ p₁ = c ∧ t₂ p₂ = d ∧
      ∀ z, z ≠ p₁ → z ≠ p₂ → t₂ z = t₁ z)
    (fun a b c d => p₁ = p₂ + 1 ∧ t₁ p₁ = a ∧ t₁ p₂ = b ∧ t₂ p₁ = c ∧ t₂ p₂ = d ∧
      ∀ z, z ≠ p₁ → z ≠ p₂ → t₂ z = t₁ z)

@[simp]
theorem WorkMove.applies_inv_iff (m : WorkMove Symbol) (t₁ : ℤ → Option Symbol) (p₁ : ℤ)
    (t₂ : ℤ → Option Symbol) (p₂ : ℤ) :
    m.inv.Applies t₂ p₂ t₁ p₁ ↔ m.Applies t₁ p₁ t₂ p₂ := by
  cases m <;> simp only [inv, Applies]
  · constructor
    · rintro ⟨rfl, h1, h2, h3⟩
      exact ⟨rfl, h2, h1, fun z hz => (h3 z hz).symm⟩
    · rintro ⟨rfl, h1, h2, h3⟩
      exact ⟨rfl, h2, h1, fun z hz => (h3 z hz).symm⟩
  · constructor
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩
      exact ⟨h0, h4, h3, h2, h1, fun z hz1 hz2 => (h5 z hz2 hz1).symm⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩
      exact ⟨h0, h4, h3, h2, h1, fun z hz1 hz2 => (h5 z hz2 hz1).symm⟩
  · constructor
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩
      exact ⟨h0, h4, h3, h2, h1, fun z hz1 hz2 => (h5 z hz2 hz1).symm⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩
      exact ⟨h0, h4, h3, h2, h1, fun z hz1 hz2 => (h5 z hz2 hz1).symm⟩

/-- A peeking work-tape move moves the head by at most one cell. -/
theorem WorkMove.Applies.abs_sub_le_one {m : WorkMove Symbol} {t₁ t₂ : ℤ → Option Symbol}
    {p₁ p₂ : ℤ} (h : m.Applies t₁ p₁ t₂ p₂) : |p₂ - p₁| ≤ 1 := by
  cases m <;> simp only [Applies] at h <;> exact abs_le.mpr (by omega)

/-- A peeking work-tape move only modifies cells at the source or destination head position. -/
theorem WorkMove.Applies.eq_of_ne {m : WorkMove Symbol} {t₁ t₂ : ℤ → Option Symbol}
    {p₁ p₂ z : ℤ} (h : m.Applies t₁ p₁ t₂ p₂) (h1 : z ≠ p₁) (h2 : z ≠ p₂) : t₂ z = t₁ z := by
  cases m <;> simp only [Applies] at h
  · exact h.2.2.2 z h1
  · exact h.2.2.2.2.2 z h1 h2
  · exact h.2.2.2.2.2 z h1 h2

/-! ### Peeking transitions, configurations, and finite instances -/

/-- A single peeking transition of a `k`-work-tape machine [LewisPapadimitriou1982]. -/
@[ext]
structure SymTransition (k : ℕ) (Symbol State : Type*) where
  /-- Source control state. -/
  fromState : State
  /-- Target control state. -/
  toState : State
  /-- Peeking move on the read-only input tape. -/
  inputMove : InputMove Symbol
  /-- Peeking moves on the `k` work tapes. -/
  workMove : Fin k → WorkMove Symbol
deriving DecidableEq

/-- Syntactic inverse of a peeking transition. -/
def SymTransition.inv (t : SymTransition k Symbol State) : SymTransition k Symbol State where
  fromState := t.toState
  toState := t.fromState
  inputMove := t.inputMove.inv
  workMove i := (t.workMove i).inv

@[simp]
theorem SymTransition.inv_inv (t : SymTransition k Symbol State) : t.inv.inv = t := by
  ext <;> simp [inv]

instance [Fintype Symbol] : Fintype (InputSym Symbol) :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ Symbol)
    { toFun := fun | .inl () => .leftEnd | .inr (.inl ()) => .rightEnd | .inr (.inr a) => .sym a
      invFun := fun | .leftEnd => .inl () | .rightEnd => .inr (.inl ()) | .sym a => .inr (.inr a)
      left_inv := fun x => by rcases x with ⟨⟩ | ⟨⟩ | a <;> rfl
      right_inv := fun x => by cases x <;> rfl }

instance [Fintype Symbol] : Fintype (InputMove Symbol) :=
  Fintype.ofEquiv (InputSym Symbol ⊕ (InputSym Symbol × InputSym Symbol) ⊕
      (InputSym Symbol × InputSym Symbol))
    { toFun := fun
        | .inl a => .stay a
        | .inr (.inl (a, b)) => .right a b
        | .inr (.inr (a, b)) => .left a b
      invFun := fun
        | .stay a => .inl a
        | .right a b => .inr (.inl (a, b))
        | .left a b => .inr (.inr (a, b))
      left_inv := fun x => by rcases x with a | ⟨a, b⟩ | ⟨a, b⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

instance [Fintype Symbol] : Fintype (WorkMove Symbol) :=
  Fintype.ofEquiv ((Option Symbol × Option Symbol) ⊕
      ((Option Symbol × Option Symbol) × (Option Symbol × Option Symbol)) ⊕
      ((Option Symbol × Option Symbol) × (Option Symbol × Option Symbol)))
    { toFun := fun
        | .inl (a, b) => .stay a b
        | .inr (.inl ((a, b), (c, d))) => .right a b c d
        | .inr (.inr ((a, b), (c, d))) => .left a b c d
      invFun := fun
        | .stay a b => .inl (a, b)
        | .right a b c d => .inr (.inl ((a, b), (c, d)))
        | .left a b c d => .inr (.inr ((a, b), (c, d)))
      left_inv := fun x => by
        rcases x with ⟨a, b⟩ | ⟨⟨a, b⟩, ⟨c, d⟩⟩ | ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

instance [Fintype Symbol] [Fintype State] : Fintype (SymTransition k Symbol State) :=
  Fintype.ofEquiv (State × State × InputMove Symbol × (Fin k → WorkMove Symbol))
    { toFun := fun ⟨f, t, im, wm⟩ => ⟨f, t, im, wm⟩
      invFun := fun t => ⟨t.fromState, t.toState, t.inputMove, t.workMove⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Configuration of a peeking `k`-work-tape Turing machine on `input`. -/
@[ext]
structure SymCfg (k : ℕ) (Symbol State : Type*) (input : List Symbol) where
  /-- Control state. -/
  state : State
  /-- Input head position in `Fin (input.length + 2)` (`0` left endmarker, `1..n` input,
  `n + 1` right endmarker). -/
  inputPos : Fin (input.length + 2)
  /-- Contents of the `k` bi-infinite work tapes. -/
  workTapes : Fin k → ℤ → Option Symbol
  /-- Head positions on the `k` work tapes. -/
  workTapePos : Fin k → ℤ

/-- Initial configuration starting at `q₀` with input head at `1` (matching `Cfg.init`) and all
work tapes blank with heads at `0`. -/
@[simp]
def SymCfg.init (q₀ : State) (input : List Symbol) : SymCfg k Symbol State input where
  state := q₀
  inputPos := 1
  workTapes _ _ := none
  workTapePos _ := 0

/-- Single-step configuration relation induced by a peeking transition `t`. -/
def SymTransition.Step (t : SymTransition k Symbol State) {input : List Symbol}
    (c₁ c₂ : SymCfg k Symbol State input) : Prop :=
  c₁.state = t.fromState ∧ c₂.state = t.toState ∧
    t.inputMove.Applies input c₁.inputPos c₂.inputPos ∧
    ∀ i, (t.workMove i).Applies (c₁.workTapes i) (c₁.workTapePos i)
      (c₂.workTapes i) (c₂.workTapePos i)

@[simp]
theorem SymTransition.step_inv_iff (t : SymTransition k Symbol State) {input : List Symbol}
    (c₁ c₂ : SymCfg k Symbol State input) :
    t.inv.Step c₂ c₁ ↔ t.Step c₁ c₂ := by
  simp only [Step, inv, InputMove.applies_inv_iff, WorkMove.applies_inv_iff]
  tauto

/-! ### Peeking nondeterministic and symmetric multi-tape Turing machines -/

/-- A nondeterministic `k`-work-tape peeking Turing machine with an accepting state predicate. -/
structure PeekingMultiTapeNTM (k : ℕ) (Symbol State : Type*) where
  /-- Initial control state. -/
  q₀ : State
  /-- Accepting state predicate. -/
  accept : State → Bool
  /-- Allowed peeking transitions. -/
  Tr : SymTransition k Symbol State → Prop

namespace PeekingMultiTapeNTM

variable {input : List Symbol} {M : PeekingMultiTapeNTM k Symbol State}

/-- One-step configuration relation of a peeking machine. -/
def Step (M : PeekingMultiTapeNTM k Symbol State) (c₁ c₂ : SymCfg k Symbol State input) : Prop :=
  ∃ t, M.Tr t ∧ t.Step c₁ c₂

/-- **Syntactic symmetry** [LewisPapadimitriou1982]: the transition relation is closed under
syntactic transition inversion. -/
def IsSymmetric (M : PeekingMultiTapeNTM k Symbol State) : Prop :=
  ∀ t, M.Tr t → M.Tr t.inv

/-- A syntactically symmetric machine has a symmetric configuration step relation. -/
theorem IsSymmetric.step_symm (hsym : M.IsSymmetric) {c₁ c₂ : SymCfg k Symbol State input}
    (h : M.Step c₁ c₂) : M.Step c₂ c₁ :=
  let ⟨t, ht, hstep⟩ := h
  ⟨t.inv, hsym t ht, (t.step_inv_iff c₁ c₂).mpr hstep⟩

/-- The configuration step relation of a symmetric machine is undirected. -/
theorem IsSymmetric.step_iff (hsym : M.IsSymmetric) (c₁ c₂ : SymCfg k Symbol State input) :
    M.Step c₁ c₂ ↔ M.Step c₂ c₁ :=
  ⟨hsym.step_symm, hsym.step_symm⟩

/-- Initial configuration of `M` on `input`. -/
@[simp]
def initCfg (M : PeekingMultiTapeNTM k Symbol State) (input : List Symbol) :
    SymCfg k Symbol State input :=
  SymCfg.init M.q₀ input

/-- One-step relation as a `SetRel`. -/
abbrev stepRel (M : PeekingMultiTapeNTM k Symbol State) (input : List Symbol) :
    SetRel (SymCfg k Symbol State input) (SymCfg k Symbol State input) :=
  {(c, c') | M.Step c c'}

/-- A finite path of consecutive steps of `M`. -/
abbrev RunPath (M : PeekingMultiTapeNTM k Symbol State) (input : List Symbol) :=
  RelSeries (M.stepRel input)

/-- A run path starting from `M.initCfg input`. -/
structure ComputationPath (M : PeekingMultiTapeNTM k Symbol State) (input : List Symbol) where
  /-- Underlying run path. -/
  toRunPath : M.RunPath input
  /-- Starts at the initial configuration. -/
  head_eq : toRunPath.head = M.initCfg input

/-- Every configuration along a `ComputationPath` is reachable from `M.initCfg input`. -/
theorem ComputationPath.reachable_at (p : M.ComputationPath input)
    (idx : Fin (p.toRunPath.length + 1)) :
    Relation.ReflTransGen M.Step (M.initCfg input) (p.toRunPath idx) := by
  rcases idx with ⟨m, hm⟩
  induction m with
  | zero => exact (show p.toRunPath ⟨0, hm⟩ = _ from p.head_eq) ▸ .refl
  | succ m ih => exact (ih (by omega)).tail (p.toRunPath.step ⟨m, by omega⟩)

namespace RunPath

/-- Distinct cells visited by work-tape head `i` along `p`. -/
noncomputable def visitedWorkCells (p : M.RunPath input) (i : Fin k) : Finset ℤ :=
  Finset.univ.image fun j => (p j).workTapePos i

/-- Number of distinct cells visited on work tape `i` along `p`. -/
noncomputable def workTapeSpace (p : M.RunPath input) (i : Fin k) : ℕ :=
  (p.visitedWorkCells i).card

/-- Total work-tape space used along `p`, summed across all `k` work tapes. -/
noncomputable def totalWorkSpace (p : M.RunPath input) : ℕ :=
  ∑ i : Fin k, p.workTapeSpace i

/-- Every cell visited along a prefix `p.take j` is visited along `p`. -/
private theorem visitedWorkCells_take_subset (p : M.RunPath input) (j : Fin (p.length + 1))
    (i : Fin k) : RunPath.visitedWorkCells (p.take j) i ⊆ RunPath.visitedWorkCells p i := by
  intro z hz
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hz
  have hm := m.isLt
  simp only [RelSeries.take_length] at hm
  exact Finset.mem_image.mpr ⟨⟨m.val, by have := j.isLt; omega⟩, Finset.mem_univ _, rfl⟩

/-- Appending a step preserves all previously visited tape cells. -/
private theorem visitedWorkCells_snoc_subset (p : M.RunPath input)
    (c : SymCfg k Symbol State input) (hc : (p.last, c) ∈ M.stepRel input) (i : Fin k) :
    RunPath.visitedWorkCells p i ⊆ RunPath.visitedWorkCells (p.snoc c hc) i := by
  intro w hw
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
  exact Finset.mem_image.mpr
    ⟨Fin.cast (congrArg (· + 1) (RelSeries.snoc_length p c hc).symm) j.castSucc, Finset.mem_univ _,
      congrArg (fun cfg => cfg.workTapePos i) (RelSeries.snoc_castSucc p c hc j)⟩

/-- Discrete intermediate value theorem: every integer between the first and last head position of
`p` on tape `i` is visited along `p`. -/
private theorem uIcc_subset_visitedWorkCells (p : M.RunPath input) (i : Fin k) :
    (Finset.uIcc (p.head.workTapePos i) (p.last.workTapePos i) : Finset ℤ) ⊆
      RunPath.visitedWorkCells p i := by
  induction p using RelSeries.inductionOn' with
  | singleton c =>
    intro z hz
    rw [RelSeries.head_singleton, RelSeries.last_singleton, Finset.uIcc_self,
      Finset.mem_singleton] at hz
    subst hz
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  | snoc p c hc ih =>
    intro z hz
    have hdiff : -1 ≤ c.workTapePos i - p.last.workTapePos i ∧
        c.workTapePos i - p.last.workTapePos i ≤ 1 := by
      obtain ⟨t, _, hstep⟩ := hc
      exact abs_le.mp (hstep.2.2.2 i).abs_sub_le_one
    have hlast : c.workTapePos i ∈ RunPath.visitedWorkCells (p.snoc c hc) i :=
      Finset.mem_image.mpr
        ⟨Fin.last _, Finset.mem_univ _, by rw [← RelSeries.last, RelSeries.last_snoc]⟩
    rw [RelSeries.head_snoc, RelSeries.last_snoc, Finset.mem_uIcc] at hz
    by_cases hzc : z = c.workTapePos i
    · exact hzc ▸ hlast
    · exact visitedWorkCells_snoc_subset p c hc i (ih (Finset.mem_uIcc.mpr (by omega)))

/-- Every non-blank cell at the end of a run from blank tapes was visited by the head. -/
private theorem mem_visitedWorkCells_of_ne_none (p : M.RunPath input) (i : Fin k)
    (hblank : ∀ z, p.head.workTapes i z = none) {z : ℤ} (hz : p.last.workTapes i z ≠ none) :
    z ∈ RunPath.visitedWorkCells p i := by
  induction p using RelSeries.inductionOn' with
  | singleton c =>
    exact absurd (hblank z) (by simpa using hz)
  | snoc p c hc ih =>
    by_cases h1 : z = p.last.workTapePos i
    · exact visitedWorkCells_snoc_subset p c hc i
        (h1 ▸ Finset.mem_image.mpr ⟨Fin.last _, Finset.mem_univ _, rfl⟩)
    · by_cases h2 : z = c.workTapePos i
      · exact h2 ▸ Finset.mem_image.mpr
          ⟨Fin.last _, Finset.mem_univ _, by rw [← RelSeries.last, RelSeries.last_snoc]⟩
      · have heq : c.workTapes i z = p.last.workTapes i z := by
          obtain ⟨t, _, hstep⟩ := hc
          exact (hstep.2.2.2 i).eq_of_ne h1 h2
        rw [RelSeries.last_snoc, heq] at hz
        exact visitedWorkCells_snoc_subset p c hc i (ih (by simpa using hblank) hz)

/-- Along any run starting from blank tapes with head at `0`, the final head position and every
non-blank cell have absolute value strictly less than `workTapeSpace`. -/
theorem natAbs_lt_workTapeSpace (p : M.RunPath input) (i : Fin k)
    (hblank : ∀ z, p.head.workTapes i z = none) (hpos : p.head.workTapePos i = 0) :
    (p.last.workTapePos i).natAbs < RunPath.workTapeSpace p i ∧
      ∀ z, p.last.workTapes i z ≠ none → z.natAbs < RunPath.workTapeSpace p i := by
  have boundOfVisit {z : ℤ} (hz : z ∈ RunPath.visitedWorkCells p i) :
      z.natAbs < RunPath.workTapeSpace p i := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
    have hcard := Finset.card_le_card
      ((uIcc_subset_visitedWorkCells (p.take j) i).trans (visitedWorkCells_take_subset p j i))
    rw [RelSeries.head_take, RelSeries.last_take, hpos, Int.card_uIcc, sub_zero] at hcard
    exact Nat.lt_of_succ_le hcard
  refine ⟨boundOfVisit (Finset.mem_image.mpr ⟨Fin.last _, Finset.mem_univ _, rfl⟩), fun z hz => ?_⟩
  exact boundOfVisit (mem_visitedWorkCells_of_ne_none p i hblank hz)

end RunPath

/-- Every computation prefix on `input` uses at most `s` total work-tape cells. -/
def RunsInSpace (M : PeekingMultiTapeNTM k Symbol State) (input : List Symbol) (s : ℕ) : Prop :=
  ∀ p : M.ComputationPath input, p.toRunPath.totalWorkSpace ≤ s

/-- `M` accepts `input` when some configuration with `M.accept c.state = true` is reachable from
`M.initCfg input`. -/
def Accepts (M : PeekingMultiTapeNTM k Symbol State) (input : List Symbol) : Prop :=
  ∃ c, Relation.ReflTransGen (M.Step) (M.initCfg input) c ∧ M.accept c.state = true

/-- `M` recognizes `A` within space `s` under `enc`: every computation prefix stays within `s a`,
and `a ∈ A` iff `M` accepts `enc a`. -/
def RecognizesInSpace {α : Type*} (M : PeekingMultiTapeNTM k Symbol State)
    (enc : α ↪ List Symbol) (A : Set α) (s : α → ℕ) : Prop :=
  ∀ a, M.RunsInSpace (enc a) (s a) ∧ (a ∈ A ↔ M.Accepts (enc a))

/-- Any reachable configuration is the endpoint of a `ComputationPath`. -/
theorem exists_computationPath_of_reflTransGen {c : SymCfg k Symbol State input}
    (h : Relation.ReflTransGen (M.Step) (M.initCfg input) c) :
    ∃ p : M.ComputationPath input, p.toRunPath.last = c := by
  induction h with
  | refl => exact ⟨⟨RelSeries.singleton _ (M.initCfg input), rfl⟩, rfl⟩
  | @tail b d _ hbd ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨⟨p.toRunPath.snoc d (hp ▸ hbd), by simpa using p.head_eq⟩, by simp⟩

end PeekingMultiTapeNTM

/-- A symmetric multi-tape Turing machine: a peeking nondeterministic machine whose transition
relation is closed under syntactic inversion [LewisPapadimitriou1982]. -/
structure MultiTapeSTM (k : ℕ) (Symbol State : Type*)
    extends PeekingMultiTapeNTM k Symbol State where
  /-- Syntactic symmetry of the transition relation. -/
  symmetric : toPeekingMultiTapeNTM.IsSymmetric

instance : CoeOut (MultiTapeSTM k Symbol State) (PeekingMultiTapeNTM k Symbol State) :=
  ⟨MultiTapeSTM.toPeekingMultiTapeNTM⟩

/-! ### Symmetrizing a reversible deterministic multi-tape TM -/

section SymmetrizeTM

variable {input : List Symbol}

/-- Embed a `SymCfg` as a running `MultiTapeTM` configuration with empty output. -/
def SymCfg.toCfg (c : SymCfg k Symbol State input) : Cfg k Symbol State input where
  state := some c.state
  inputPos := c.inputPos
  workTapes := c.workTapes
  workTapePos := c.workTapePos
  output := []

/-- Forward peeking transitions realizing non-halting steps of `tm` that do not enter `tm.q₀`. -/
def FwdTransitionOfTM (tm : MultiTapeTM k Symbol State)
    (t : SymTransition k Symbol State) : Prop :=
  t.toState ≠ tm.q₀ ∧
  ∃ (inp : InputSym Symbol) (w : Fin k → Option Symbol),
    let act := tm.tr t.fromState inp.toOption w
    act.state = some t.toState ∧
    (match act.inputTape with
      | .zero => t.inputMove = .stay inp
      | .pos => ∃ b, t.inputMove = .right inp b
      | .neg => ∃ b, t.inputMove = .left inp b) ∧
    ∀ i, let w' := (act.workTapes i).1.getD (w i)
      match (act.workTapes i).2 with
      | .zero => t.workMove i = .stay (w i) w'
      | .pos => ∃ b, t.workMove i = .right (w i) b w' b
      | .neg => ∃ b, t.workMove i = .left (w i) b w' b

/-- Symmetrization of a deterministic `MultiTapeTM`: includes every non-halting, non-initial-target
peeking forward transition of `tm` together with its syntactic inverse. -/
def symmetrizeTM (tm : MultiTapeTM k Symbol State) (accept : State → Bool) :
    MultiTapeSTM k Symbol State where
  q₀ := tm.q₀
  accept := accept
  Tr t := FwdTransitionOfTM tm t ∨ FwdTransitionOfTM tm t.inv
  symmetric t ht := ht.elim (fun h => Or.inr (by simpa using h)) Or.inl

private theorem SymCfg.toCfg_injective {c₁ c₂ : SymCfg k Symbol State input}
    (h : c₁.toCfg = c₂.toCfg) : c₁ = c₂ :=
  SymCfg.ext (Option.some.inj (congrArg Cfg.state h)) (congrArg Cfg.inputPos h)
    (congrArg Cfg.workTapes h) (congrArg Cfg.workTapePos h)

private theorem fwdInputMove_step {input : List Symbol} {p₁ p₂ : Fin (input.length + 2)}
    {d : SignType} {inp : InputSym Symbol} {im : InputMove Symbol}
    (hin : match d with
      | .zero => im = .stay inp
      | .pos => ∃ b, im = .right inp b
      | .neg => ∃ b, im = .left inp b)
    (him : im.Applies input p₁ p₂) :
    inp = inputSymAt input p₁ ∧
      ((p₁.val = 0 → d ≠ .neg) ∧ (p₁.val = input.length + 1 → d ≠ .pos)) ∧
      moveInputPos p₁ d = p₂ := by
  cases d with
  | zero =>
    subst hin
    exact ⟨him.2.symm, ⟨fun _ => by decide, fun _ => by decide⟩, by simpa using him.1.symm⟩
  | neg_one =>
    rcases hin with ⟨_, rfl⟩
    have h1 : p₁.val = p₂.val + 1 := him.1
    exact ⟨him.2.1.symm, ⟨fun h => by omega, fun _ => by decide⟩,
      Fin.ext (by rw [MultiTapeTM.val_moveInputPos_neg]; omega)⟩
  | one =>
    rcases hin with ⟨_, rfl⟩
    have h1 : p₂.val = p₁.val + 1 := him.1
    exact ⟨him.2.1.symm, ⟨fun _ => by decide, fun h => by have := p₂.isLt; omega⟩,
      Fin.ext (by rw [MultiTapeTM.val_moveInputPos_pos]; have := p₂.isLt; omega)⟩

private theorem fwdWorkMove_step {t₁ t₂ : ℤ → Option Symbol} {p₁ p₂ : ℤ}
    {w : Option Symbol} {wr : Option (Option Symbol)} {d : SignType} {wm : WorkMove Symbol}
    (hwk : match d with
      | .zero => wm = .stay w (wr.getD w)
      | .pos => ∃ b, wm = .right w b (wr.getD w) b
      | .neg => ∃ b, wm = .left w b (wr.getD w) b)
    (hwm : wm.Applies t₁ p₁ t₂ p₂) :
    t₁ p₁ = w ∧ p₁ + (d : ℤ) = p₂ ∧
      ∀ z, (if z = p₁ then wr.getD (t₁ z) else t₁ z) = t₂ z := by
  cases d with
  | zero =>
    subst hwk
    refine ⟨hwm.2.1, by simpa using hwm.1.symm, fun z => ?_⟩
    by_cases hz : z = p₁
    · subst hz
      simp [hwm.2.1, hwm.2.2.1]
    · simp [hz, hwm.2.2.2 z hz]
  | neg_one | one =>
    rcases hwk with ⟨_, rfl⟩
    refine ⟨hwm.2.1, ?_, fun z => ?_⟩
    · have h1 := hwm.1
      first | (change p₁ + (-1 : ℤ) = p₂; omega) | (change p₁ + (1 : ℤ) = p₂; omega)
    · by_cases hz : z = p₁
      · subst hz
        simp [hwm.2.1, hwm.2.2.2.1]
      · by_cases hz2 : z = p₂
        · subst hz2
          simp [hz, hwm.2.2.1, hwm.2.2.2.2.1]
        · simp [hz, hwm.2.2.2.2.2 z hz hz2]

private theorem fwdTransitionOfTM_step_mp {tm : MultiTapeTM k Symbol State}
    (hout : ∀ q inp w, (tm.tr q inp w).state.isSome = true → (tm.tr q inp w).output = none)
    {c₁ c₂ : SymCfg k Symbol State input} {t : SymTransition k Symbol State}
    (ht : FwdTransitionOfTM tm t) (hstep : t.Step c₁ c₂) :
    tm.NoInputClamp c₁.toCfg ∧ c₂.state ≠ tm.q₀ ∧ tm.step c₁.toCfg = c₂.toCfg := by
  rcases t with ⟨q₁, q₂, im, wm⟩
  rcases ht with ⟨hne0, inp, w, hst, hin, hwk⟩
  rcases hstep with ⟨hfrom, hto, him, hwm⟩
  dsimp only at hne0 hst hin hwk hfrom hto him hwm
  subst hfrom hto
  obtain ⟨hinp_eq, hnc, hpos⟩ := fwdInputMove_step hin him
  have hws (i : Fin k) := fwdWorkMove_step (hwk i) (hwm i)
  have hact_eq : tm.tr c₁.state c₁.toCfg.inputSymbol c₁.toCfg.workTapeSymbols =
      tm.tr c₁.state inp.toOption w := by
    rw [Cfg.inputSymbol_eq_inputAt, hinp_eq, inputSymAt_toOption]
    exact congrArg (tm.tr c₁.state _) (funext fun i => (hws i).1)
  refine ⟨by change _ ∧ _; rw [hact_eq]; exact hnc, hne0, ?_⟩
  rw [MultiTapeTM.step_of_state (q := c₁.state) rfl, hact_eq]
  refine Cfg.ext hst hpos (funext fun i => funext fun z => ?_) (funext fun i => (hws i).2.1) ?_
  · rw [Action.apply_workTapes_eq_ite]
    exact (hws i).2.2 z
  · simp [Action.apply, hout _ _ _ (by rw [hst]; rfl), SymCfg.toCfg]

private theorem fwdInputMove_applies {input : List Symbol} {p₁ p₂ : Fin (input.length + 2)}
    {d : SignType} (hnc : (p₁.val = 0 → d ≠ .neg) ∧ (p₁.val = input.length + 1 → d ≠ .pos))
    (hpos : moveInputPos p₁ d = p₂) :
    (match d with
      | .zero => InputMove.stay (inputSymAt input p₁)
      | .pos => .right (inputSymAt input p₁) (inputSymAt input p₂)
      | .neg => .left (inputSymAt input p₁) (inputSymAt input p₂)).Applies input p₁ p₂ := by
  cases d with
  | zero => exact ⟨by simpa using hpos.symm, rfl⟩
  | neg_one =>
    have hne : p₁.val ≠ 0 := fun h => hnc.1 h rfl
    have hval := congrArg Fin.val hpos
    rw [MultiTapeTM.val_moveInputPos_neg] at hval
    exact ⟨by omega, rfl, rfl⟩
  | one =>
    have hne : p₁.val ≠ input.length + 1 := fun h => hnc.2 h rfl
    have hval := congrArg Fin.val hpos
    rw [MultiTapeTM.val_moveInputPos_pos] at hval
    exact ⟨by have := p₁.isLt; omega, rfl, rfl⟩

private theorem fwdWorkMove_applies {t₁ t₂ : ℤ → Option Symbol} {p₁ p₂ : ℤ}
    {wr : Option (Option Symbol)} {d : SignType}
    (hp : p₁ + (d : ℤ) = p₂)
    (ht : ∀ z, (if z = p₁ then wr.getD (t₁ z) else t₁ z) = t₂ z) :
    (match d with
      | .zero => WorkMove.stay (t₁ p₁) (wr.getD (t₁ p₁))
      | .pos => .right (t₁ p₁) (t₁ p₂) (wr.getD (t₁ p₁)) (t₁ p₂)
      | .neg => .left (t₁ p₁) (t₁ p₂) (wr.getD (t₁ p₁)) (t₁ p₂)).Applies t₁ p₁ t₂ p₂ := by
  cases d with
  | zero =>
    exact ⟨by simpa using hp.symm, rfl, by simpa using (ht p₁).symm,
      fun z hz => by simpa [hz] using (ht z).symm⟩
  | neg_one | one =>
    have hne : p₂ ≠ p₁ := by
      first | (change p₁ + (-1 : ℤ) = p₂ at hp; omega) | (change p₁ + (1 : ℤ) = p₂ at hp; omega)
    refine ⟨?_, rfl, rfl, by simpa using (ht p₁).symm,
      by simpa [hne] using (ht p₂).symm, fun z hz1 _ => by simpa [hz1] using (ht z).symm⟩
    first | (change p₁ + (-1 : ℤ) = p₂ at hp; omega) | (change p₁ + (1 : ℤ) = p₂ at hp; omega)

private noncomputable def fwdTransitionOfCfg (tm : MultiTapeTM k Symbol State)
    (c₁ c₂ : SymCfg k Symbol State input) : SymTransition k Symbol State :=
  let inp := inputSymAt input c₁.inputPos
  let w := c₁.toCfg.workTapeSymbols
  let act := tm.tr c₁.state inp.toOption w
  { fromState := c₁.state
    toState := c₂.state
    inputMove := match act.inputTape with
      | .zero => .stay inp
      | .pos => .right inp (inputSymAt input c₂.inputPos)
      | .neg => .left inp (inputSymAt input c₂.inputPos)
    workMove := fun i =>
      let w' := (act.workTapes i).1.getD (w i)
      match (act.workTapes i).2 with
      | .zero => .stay (w i) w'
      | .pos =>
        .right (w i) (c₁.workTapes i (c₂.workTapePos i)) w' (c₁.workTapes i (c₂.workTapePos i))
      | .neg =>
        .left (w i) (c₁.workTapes i (c₂.workTapePos i)) w' (c₁.workTapes i (c₂.workTapePos i)) }

private theorem fwdTransitionOfTM_step_mpr {tm : MultiTapeTM k Symbol State}
    {c₁ c₂ : SymCfg k Symbol State input}
    (hnc : tm.NoInputClamp c₁.toCfg) (hne0 : c₂.state ≠ tm.q₀)
    (hstep : tm.step c₁.toCfg = c₂.toCfg) :
    ∃ t, FwdTransitionOfTM tm t ∧ t.Step c₁ c₂ := by
  rw [MultiTapeTM.step_of_state (q := c₁.state) rfl] at hstep
  have hact : tm.tr c₁.state c₁.toCfg.inputSymbol c₁.toCfg.workTapeSymbols =
      tm.tr c₁.state (inputSymAt input c₁.inputPos).toOption c₁.toCfg.workTapeSymbols := by
    rw [Cfg.inputSymbol_eq_inputAt, inputSymAt_toOption]; rfl
  rw [hact] at hstep
  refine ⟨fwdTransitionOfCfg tm c₁ c₂,
    ⟨hne0, inputSymAt input c₁.inputPos, c₁.toCfg.workTapeSymbols, congrArg Cfg.state hstep, ?_,
      fun i => ?_⟩, rfl, rfl, fwdInputMove_applies (hact ▸ hnc) (congrArg Cfg.inputPos hstep),
    fun i => fwdWorkMove_applies (congrFun (congrArg Cfg.workTapePos hstep) i) fun z => ?_⟩
  · dsimp only [fwdTransitionOfCfg]
    cases (tm.tr c₁.state (inputSymAt input c₁.inputPos).toOption
      c₁.toCfg.workTapeSymbols).inputTape <;> simp
  · dsimp only [fwdTransitionOfCfg]
    cases ((tm.tr c₁.state (inputSymAt input c₁.inputPos).toOption
      c₁.toCfg.workTapeSymbols).workTapes i).2 <;> simp
  · have h := congrFun (congrFun (congrArg Cfg.workTapes hstep) i) z
    rwa [Action.apply_workTapes_eq_ite] at h

private theorem runFrom_output_nil {tm : MultiTapeTM k Symbol State}
    (hout : ∀ q inp w, (tm.tr q inp w).state.isSome = true → (tm.tr q inp w).output = none)
    {T : ℕ} (hnotHalt : ∀ j ≤ T, ¬ (tm.runFrom (tm.initCfg input) j).Halted) :
    ∀ j ≤ T, (tm.runFrom (tm.initCfg input) j).output = [] := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j ≤ T := by omega
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (hnotHalt j hj')
    have hlive1 := hnotHalt (j + 1) hj
    rw [MultiTapeTM.runFrom_succ, MultiTapeTM.step_of_state hq] at hlive1 ⊢
    have ho := hout q _ _ (Option.isSome_iff_ne_none.mpr hlive1)
    simp only [Action.apply, ho, Option.toList_none, List.append_nil]
    exact ih hj'

/-- Exact connected component of `initCfg input` in `symmetrizeTM tm accept`: when `tm` is
reversible, emits no running output, and runs non-haltingly for `T` steps without re-entering
`tm.q₀` before halting at step `T + 1`, the reachable symmetric configurations are exactly the
trajectory `{tm.runFrom (tm.initCfg input) j | j ≤ T}`. -/
theorem symmetrizeTM_reachable_iff {tm : MultiTapeTM k Symbol State} (accept : State → Bool)
    (hrev : tm.IsReversible)
    (hout : ∀ q inp w, (tm.tr q inp w).state.isSome = true → (tm.tr q inp w).output = none)
    {T : ℕ}
    (hnotHalt : ∀ j ≤ T, ¬ (tm.runFrom (tm.initCfg input) j).Halted)
    (hnb : ∀ j, 0 < j → j ≤ T → (tm.runFrom (tm.initCfg input) j).state ≠ some tm.q₀)
    (hhalt : (tm.runFrom (tm.initCfg input) (T + 1)).Halted)
    (c : SymCfg k Symbol State input) :
    Relation.ReflTransGen (symmetrizeTM tm accept).Step
        ((symmetrizeTM tm accept).initCfg input) c ↔
      ∃ j ≤ T, c.toCfg = tm.runFrom (tm.initCfg input) j := by
  have hout_nil := runFrom_output_nil hout hnotHalt
  constructor
  · intro hreach
    induction hreach with
    | refl => exact ⟨0, Nat.zero_le T, by rfl⟩
    | @tail a b _ hab ih =>
      obtain ⟨j, hj, ha⟩ := ih
      rcases hab with ⟨t, ht, hts⟩
      rcases ht with ht | htinv
      · obtain ⟨_, _, hst⟩ := fwdTransitionOfTM_step_mp hout ht hts
        have hlt : j < T := by
          by_contra hge
          obtain rfl : j = T := by omega
          rw [ha, ← MultiTapeTM.runFrom_succ] at hst
          exact Option.some_ne_none _ ((congrArg Cfg.state hst.symm).trans hhalt)
        exact ⟨j + 1, hlt, by rw [MultiTapeTM.runFrom_succ, ← ha, hst]⟩
      · have hts' : t.inv.Step b a := (t.step_inv_iff a b).mpr hts
        obtain ⟨hnc_b, hne0_a, hst⟩ := fwdTransitionOfTM_step_mp hout htinv hts'
        have hpos : 0 < j := by
          rcases Nat.eq_zero_or_pos j with rfl | hpos
          · exact absurd (Option.some.inj (congrArg Cfg.state ha)) hne0_a
          · exact hpos
        have hprev : tm.step (tm.runFrom (tm.initCfg input) (j - 1)) = a.toCfg := by
          rw [ha, ← MultiTapeTM.runFrom_succ, Nat.sub_add_cancel hpos]
        have heq := hrev.2 (c₁ := b.toCfg) (c₂ := tm.runFrom (tm.initCfg input) (j - 1))
          (by simp [SymCfg.toCfg]) (hnotHalt (j - 1) (by omega)) hnc_b (hrev.1 input (j - 1))
          (hst.trans hprev.symm)
        exact ⟨j - 1, by omega, heq⟩
  · rintro ⟨j, hj, hc⟩
    induction j generalizing c with
    | zero =>
      have hce : c = (symmetrizeTM tm accept).initCfg input := SymCfg.toCfg_injective hc
      exact hce ▸ .refl
    | succ j ih =>
      obtain ⟨q₁, hq₁⟩ := Option.ne_none_iff_exists'.mp (hnotHalt j (by omega))
      let r₁ := tm.runFrom (tm.initCfg input) j
      let c₁ : SymCfg k Symbol State input := ⟨q₁, r₁.inputPos, r₁.workTapes, r₁.workTapePos⟩
      have hc₁ : c₁.toCfg = r₁ := Cfg.ext hq₁.symm rfl rfl rfl (hout_nil j (by omega)).symm
      have hne0 : c.state ≠ tm.q₀ := fun h =>
        hnb (j + 1) (Nat.succ_pos j) hj ((congrArg Cfg.state hc).symm.trans (congrArg some h))
      obtain ⟨t, ht, hts⟩ := fwdTransitionOfTM_step_mpr (c₁ := c₁) (c₂ := c)
        (hc₁.symm ▸ hrev.1 input j) hne0 (by rw [hc₁, hc, MultiTapeTM.runFrom_succ])
      exact (ih c₁ (by omega) hc₁).tail ⟨t, Or.inl ht, hts⟩

end SymmetrizeTM

end Turing
