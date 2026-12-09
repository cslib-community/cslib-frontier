/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Defs

/-!
# Shared Core Definitions for Sakoda–Sipser Disproof

Shared types used across all helper modules:
- `Rel h`: the monoid of binary relations on `Fin h` under path-order composition.
- `GenTapeSym`, `GenMove`, `GenDFA2`: two-way deterministic finite automata over an
  arbitrary alphabet `α` with partial transitions, stay moves, and reachability acceptance.
-/

@[expose] public section

namespace Cslib.Automata.SakodaSipser.Internal

/-- Binary relations on `Fin h`, represented as Boolean matrices. -/
@[ext]
structure Rel (h : ℕ) where
  /-- Adjacency predicate of the binary relation. -/
  rel : Fin h → Fin h → Bool
  deriving DecidableEq

instance (h : ℕ) : Fintype (Rel h) :=
  Fintype.ofEquiv (Fin h → Fin h → Bool)
    { toFun := Rel.mk
      invFun := Rel.rel
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Path-order relation composition: `(x, z) ∈ A * B ↔ ∃ y, (x, y) ∈ A ∧ (y, z) ∈ B`. -/
def Rel.mul {h : ℕ} (A B : Rel h) : Rel h :=
  ⟨fun x z => decide (∃ y : Fin h, A.rel x y = true ∧ B.rel y z = true)⟩

/-- Identity relation on `Fin h`. -/
def Rel.one (h : ℕ) : Rel h :=
  ⟨fun x y => decide (x = y)⟩

/-- Empty (zero) relation on `Fin h`. -/
def Rel.zero (h : ℕ) : Rel h :=
  ⟨fun _ _ => false⟩

/-- Partial identity relation `I_F = {(x, x) | x ∈ F}` for a `Finset (Fin h)`. -/
def Rel.idOn {h : ℕ} (F : Finset (Fin h)) : Rel h :=
  ⟨fun x y => decide (x = y ∧ x ∈ F)⟩

/-- Single off-diagonal addition `I_H ∪ {(x, y)}`. -/
def Rel.addEdge {h : ℕ} (x y : Fin h) : Rel h :=
  ⟨fun a b => decide (a = b ∨ (a = x ∧ b = y))⟩

/-- Graph relation of a permutation `π : Equiv.Perm (Fin h)` in path order: `(a, π a)`. -/
def Rel.ofPerm {h : ℕ} (π : Equiv.Perm (Fin h)) : Rel h :=
  ⟨fun a b => decide (π a = b)⟩

instance (h : ℕ) : Monoid (Rel h) where
  mul := Rel.mul
  one := Rel.one h
  mul_assoc A B C := by
    apply Rel.ext; funext x w
    change (Rel.mul (Rel.mul A B) C).rel x w = (Rel.mul A (Rel.mul B C)).rel x w
    simp only [Rel.mul, decide_eq_true_eq, decide_eq_decide]
    constructor
    · rintro ⟨z, ⟨y, hxy, hyz⟩, hzw⟩
      exact ⟨y, hxy, z, hyz, hzw⟩
    · rintro ⟨y, hxy, z, hyz, hzw⟩
      exact ⟨z, ⟨y, hxy, hyz⟩, hzw⟩
  one_mul A := by
    apply Rel.ext; funext x y
    change (Rel.mul (Rel.one h) A).rel x y = A.rel x y
    simp only [Rel.mul, Rel.one, decide_eq_true_eq]
    by_cases hA : A.rel x y = true
    · simp only [hA, decide_eq_true_eq]
      exact ⟨x, rfl, hA⟩
    · have hAf : A.rel x y = false := Bool.eq_false_iff.mpr hA
      simp only [hAf, decide_eq_false_iff_not]
      rintro ⟨z, rfl, hzy⟩
      exact hA hzy
  mul_one A := by
    apply Rel.ext; funext x y
    change (Rel.mul A (Rel.one h)).rel x y = A.rel x y
    simp only [Rel.mul, Rel.one, decide_eq_true_eq]
    by_cases hA : A.rel x y = true
    · simp only [hA, decide_eq_true_eq]
      exact ⟨y, hA, rfl⟩
    · have hAf : A.rel x y = false := Bool.eq_false_iff.mpr hA
      simp only [hAf, decide_eq_false_iff_not]
      rintro ⟨z, hxz, rfl⟩
      exact hA hxz

@[simp]
lemma Rel.mul_rel {h : ℕ} (A B : Rel h) (x z : Fin h) :
    (A * B).rel x z = decide (∃ y : Fin h, A.rel x y = true ∧ B.rel y z = true) := rfl

@[simp]
lemma Rel.one_rel {h : ℕ} (x y : Fin h) :
    (1 : Rel h).rel x y = decide (x = y) := rfl

@[simp]
lemma Rel.zero_rel {h : ℕ} (x y : Fin h) :
    (Rel.zero h).rel x y = false := rfl

/-- Ordered product of a list of relations (empty list gives `1`). -/
def Rel.wordProd {h : ℕ} (W : List (Rel h)) : Rel h :=
  W.prod

/-- A word of relations is live iff its ordered product is nonempty (not `Rel.zero h`). -/
def Rel.isLive {h : ℕ} (W : List (Rel h)) : Prop :=
  W.prod ≠ Rel.zero h

instance {h : ℕ} (W : List (Rel h)) : Decidable (Rel.isLive W) :=
  inferInstanceAs (Decidable (W.prod ≠ Rel.zero h))

/-- Tape symbols for a general 2DFA over alphabet `α`. -/
inductive GenTapeSym (α : Type) where
  | leftEnd
  | rightEnd
  | sym (a : α)
  deriving DecidableEq

/-- Head movement directions for a general 2DFA. -/
inductive GenMove where
  | left
  | stay
  | right
  deriving DecidableEq

/-- Read tape symbol at position `pos ∈ [0, w.length + 1]` on `⊢ w ⊣`. -/
def genTapeAt {α : Type} (w : List α) (pos : ℕ) : GenTapeSym α :=
  if pos = 0 then .leftEnd
  else if h : pos - 1 < w.length then .sym w[pos - 1]
  else .rightEnd

/-- Move head position on a tape of length `len` (clamping at `0` and `len + 1`). -/
def genMovePos (len pos : ℕ) (mv : GenMove) : ℕ :=
  match mv with
  | .left => pos - 1
  | .stay => pos
  | .right => min (pos + 1) (len + 1)

/-- General 2DFA over alphabet `α` with partial transitions, stay moves, and
time-zero acceptance (reaching any state with `isAccept q = true`). -/
structure GenDFA2 (α : Type) where
  /-- Number of states. -/
  states : ℕ
  /-- Initial state. -/
  start : Fin states
  /-- Predicate selecting accepting states. -/
  isAccept : Fin states → Bool
  /-- Partial deterministic transition function returning the next state and head move. -/
  step : Fin states → GenTapeSym α → Option (Fin states × GenMove)

/-- Single non-accepting step of `M` on `w`. Returns `none` if `q` is accepting or
if `M.step` is undefined. -/
def GenDFA2.nextConfig {α : Type} (M : GenDFA2 α) (w : List α)
    (cfg : Fin M.states × ℕ) : Option (Fin M.states × ℕ) :=
  if M.isAccept cfg.1 then none
  else
    match M.step cfg.1 (genTapeAt w cfg.2) with
    | none => none
    | some (q', mv) => some (q', genMovePos w.length cfg.2 mv)

/-- Whether `M` reaches an accepting state within `n` steps from `(q, pos)` on `w`. -/
def GenDFA2.reachesAcceptIn {α : Type} (M : GenDFA2 α) (w : List α) :
    ℕ → Fin M.states → ℕ → Prop
  | 0, q, _ => M.isAccept q = true
  | n + 1, q, pos =>
      M.isAccept q = true ∨
        ∃ q' pos', M.nextConfig w (q, pos) = some (q', pos') ∧ M.reachesAcceptIn w n q' pos'

/-- A `GenDFA2` accepts `w` iff it reaches an accepting state in finitely many steps from
`(M.start, 0)` (head starting at `⊢`). -/
def GenDFA2.Accepts {α : Type} (M : GenDFA2 α) (w : List α) : Prop :=
  ∃ n, M.reachesAcceptIn w n M.start 0

end Cslib.Automata.SakodaSipser.Internal

end
