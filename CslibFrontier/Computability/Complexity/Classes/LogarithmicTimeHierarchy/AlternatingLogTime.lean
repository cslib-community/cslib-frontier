/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy
public import CslibFrontier.Foundations.Data.BitString.Counter
public import Mathlib.Basic.Sign.Defs
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Logics.FirstOrder.Ordered.BitSum
import CslibFrontier.Logics.FirstOrder.Ordered.Division
import CslibFrontier.Logics.FirstOrder.Ordered.Packing
import CslibFrontier.Tactic.FirstOrder
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Random-access alternating logarithmic time (`BoundedAltLogTime = LH`)

This module formalizes random-access alternating Turing machines with bounded alternations and
logarithmic time (`Cslib.Complexity.RandomAccessAltMachine`, `Cslib.Complexity.BoundedAltLogTime`),
matching [BarringtonImmermanStraubing1990] and [Immerman1999, Theorem 5.30], and
proves the complete Barrington–Immerman–Straubing machine characterization of the logarithmic-time
hierarchy `BoundedAltLogTime enc = LH enc` (`Cslib.Complexity.BoundedAltLogTime_eq_LH`).

## Machine model

A `RandomAccessAltMachine k State` has `k` binary read-write work tapes, one binary read-write
index (address) tape over `Option Bool` (where `none` is blank), and a finite state set whose
states are classified as `existential`, `universal`, `accept`, or `reject`. Unlike sequential
multi-tape machines (`Turing.MultiTapeATM`), the input `x : List Bool` is accessed solely by
random-access query `x[addr]?`, where `addr : ℕ` is the little-endian natural number encoded by
the maximal contiguous non-blank prefix on the index tape starting at cell `0`.

A language lies in `BoundedAltLogTime enc` when some finite-state `RandomAccessAltMachine`
decides it within time `c₁ * (Nat.log2 |enc a| + 1) + c₂` and at most `alt` alternations between
`existential` and `universal` states along every computation path.

## Proof outline

1. **Internal `FO(≤, BIT)` packed-stream engine**:
   in a canonical ordered universe `Fin n` with `h = Nat.log2 (n - 1)`, a fixed tuple of `B`
   universe elements stores `B * h = Ω(log n)` bits via `Ordered.packedBit`. Using `Ordered.bitSum`
   on per-word masked prefixes, prefix-counting formulas count set bits in `[0, t)`, which computes
   exact tape head positions `R(t) - L(t)` and last-write cell contents in plain `FO(≤, BIT)`.
2. **`BoundedAltLogTime ⊆ LH`**:
   decompose an `alt`-alternation `O(log n)`-step computation into `alt + 1` single-mode phases.
   Each phase existentially or universally quantifies a packed trace `tr` on `[0, t_next]`
   extending the previous phase's trace `[0, t_prev]`, checking transition legality, work/index tape
   last-write consistency, and random-access queries `x[addr]?` via `Ordered.bit` and
   `wordLanguage`.
   Finitely many small lengths `2 ≤ n < N₀` are handled by a finite disjunction `smallWordFormula`.
3. **`LH ⊆ BoundedAltLogTime`**:
   convert an ordered first-order sentence over `language (wordLanguage Bool)` to negation normal
   form (`NNF`) and compile it compositionally into a `RandomAccessAltMachine`. On `n ≥ 2`, the
   machine first computes `n - 1` in little-endian binary via exponential doubling plus binary
   search
   in `O(log n)` deterministic steps, then evaluates `∃`/`∀` by guessing `L`-bit values `≤ n - 1`,
   `∧`/`∨` by single universal/existential branches, and atomic `=`, `≤`, `<`, `P_b`, and `BIT`
   deterministically in `O(log n)` steps (evaluating `BIT(u, v)` via an amortized `O(L)` binary
   decrement counter).

## Main definitions

* `Cslib.Complexity.AltStateKind`: state mode (`existential`, `universal`, `accept`, `reject`).
* `Cslib.Complexity.RandomAccessAltAction`, `Cslib.Complexity.RandomAccessAltMachine`,
  `Cslib.Complexity.RandomAccessAltCfg`: random-access alternating Turing machines and their
  configurations.
* `Cslib.Complexity.BoundedAltLogTime`: languages decided in `O(1)` alternations and `O(log n)`
  random-access time.

## Main results

* `Cslib.Complexity.BoundedAltLogTime_eq_LH`: `BoundedAltLogTime enc = LH enc` for every binary
  encoding `enc : α ↪ List Bool` (in particular `BoundedAltLogTime encBits = LH encBits`).

## References

* [D. A. M. Barrington, N. Immerman, H. Straubing, *On Uniformity within NC¹*]
  [BarringtonImmermanStraubing1990].
* [N. Immerman, *Descriptive Complexity*][Immerman1999], Theorem 5.30 (p. 112).
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999].
-/

public section

open FirstOrder Language Structure
open Cslib Cslib.BitString Cslib.Logic.FO.Ordered
open Cslib.Logic.WordMSO (wordLanguage wordStructure)
open scoped BigOperators

namespace Cslib.Complexity

/-! ### Random-access alternating Turing machines -/

/-- Control-state classification for a random-access alternating Turing machine. -/
inductive AltStateKind where
  /-- Existential branching state (`∃`). -/
  | existential
  /-- Universal branching state (`∀`). -/
  | universal
  /-- Halting accepting state. -/
  | accept
  /-- Halting rejecting state. -/
  | reject
  deriving DecidableEq, Repr

/-- One step action of a `k`-work-tape random-access alternating machine. -/
structure RandomAccessAltAction (k : ℕ) (State : Type) where
  /-- Next control state. -/
  nextState : State
  /-- Symbol written to the index tape at the current index head position. -/
  indexWrite : Option Bool
  /-- Head movement on the index tape (`-1`, `0`, or `+1`). -/
  indexDir : SignType
  /-- Symbol written to each work tape at its current head position. -/
  workWrite : Fin k → Option Bool
  /-- Head movement on each work tape (`-1`, `0`, or `+1`). -/
  workDir : Fin k → SignType

/-- A finite-state random-access alternating Turing machine with `k` binary work tapes and one
binary index (address) tape [BarringtonImmermanStraubing1990],
[Immerman1999, Theorem 5.30]. -/
structure RandomAccessAltMachine (k : ℕ) (State : Type) where
  /-- Initial control state. -/
  q₀ : State
  /-- Classification of each state as existential, universal, accept, or reject. -/
  kind : State → AltStateKind
  /-- Transition function taking current state, random-access input query `x[addr]?`, symbol under
  the index head, symbols under the `k` work heads, and the binary branch choice `b : Bool`. -/
  tr : State → Option Bool → Option Bool → (Fin k → Option Bool) → Bool →
    RandomAccessAltAction k State

/-- Configuration of a `k`-work-tape random-access alternating machine. -/
structure RandomAccessAltCfg (k : ℕ) (State : Type) where
  /-- Current control state. -/
  state : State
  /-- Contents of the index (address) tape (`none` = blank). -/
  indexTape : ℤ → Option Bool
  /-- Head position on the index tape. -/
  indexPos : ℤ
  /-- Contents of the `k` work tapes (`none` = blank). -/
  workTapes : Fin k → ℤ → Option Bool
  /-- Head positions on the `k` work tapes. -/
  workTapePos : Fin k → ℤ
  /-- Number of steps elapsed since initialization (bounds the non-blank support of `indexTape`). -/
  steps : ℕ

/-- Read the maximal contiguous non-blank prefix of `tape` starting at cell `i`, bounded by `fuel`.
-/
@[expose] def readIndexBits (tape : ℤ → Option Bool) : ℕ → ℕ → List Bool
  | 0, _ => []
  | fuel + 1, i => match tape i with
    | none => []
    | some b => b :: readIndexBits tape fuel (i + 1)

namespace RandomAccessAltCfg

/-- The natural-number address currently encoded on the index tape in little-endian binary. -/
@[expose] def indexAddr {k : ℕ} {State : Type} (cfg : RandomAccessAltCfg k State) : ℕ :=
  lsbValue (readIndexBits cfg.indexTape (cfg.steps + 1) 0)

end RandomAccessAltCfg

namespace RandomAccessAltMachine

variable {k : ℕ} {State : Type}

/-- Whether state `q` is a halting (`accept` or `reject`) state. -/
@[expose] def IsHalted (M : RandomAccessAltMachine k State) (q : State) : Prop :=
  M.kind q = .accept ∨ M.kind q = .reject

/-- Initial configuration with blank tapes, heads at `0`, and `steps = 0`. -/
@[expose] def initCfg (M : RandomAccessAltMachine k State) : RandomAccessAltCfg k State where
  state := M.q₀
  indexTape := fun _ => none
  indexPos := 0
  workTapes := fun _ _ => none
  workTapePos := fun _ => 0
  steps := 0

/-- Execute one step of `M` on `input` with alternating choice bit `b : Bool`. Halted
configurations remain fixed. -/
@[expose] def next (M : RandomAccessAltMachine k State) (input : List Bool) (b : Bool)
    (cfg : RandomAccessAltCfg k State) : RandomAccessAltCfg k State :=
  match M.kind cfg.state with
  | .accept | .reject => cfg
  | .existential | .universal =>
    let act := M.tr cfg.state (input[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
      (fun i => cfg.workTapes i (cfg.workTapePos i)) b
    { state := act.nextState
      indexTape := Function.update cfg.indexTape cfg.indexPos act.indexWrite
      indexPos := cfg.indexPos + (act.indexDir : ℤ)
      workTapes := fun i => Function.update (cfg.workTapes i) (cfg.workTapePos i) (act.workWrite i)
      workTapePos := fun i => cfg.workTapePos i + (act.workDir i : ℤ)
      steps := cfg.steps + 1 }

/-- Replay a sequence of alternating choice bits starting from `cfg`. -/
@[expose] def stepCoins (M : RandomAccessAltMachine k State) (input : List Bool) :
    List Bool → RandomAccessAltCfg k State → RandomAccessAltCfg k State
  | [], cfg => cfg
  | b :: bs, cfg => M.stepCoins input bs (M.next input b cfg)

/-- Number of alternations (`0` or `1`) incurred by transitioning from `q` to `q'`. -/
@[expose] def altStep (M : RandomAccessAltMachine k State) (q q' : State) : ℕ :=
  match M.kind q, M.kind q' with
  | .existential, .universal => 1
  | .universal, .existential => 1
  | _, _ => 0

/-- Total number of alternations along the path `coins` starting at `cfg`. -/
@[expose] def altCount (M : RandomAccessAltMachine k State) (input : List Bool) :
    List Bool → RandomAccessAltCfg k State → ℕ
  | [], _ => 0
  | b :: bs, cfg =>
    M.altStep cfg.state (M.next input b cfg).state + M.altCount input bs (M.next input b cfg)

/-- Exact alternating acceptance of `cfg` within `t` steps on `input`. -/
@[expose] def AcceptsWithin (M : RandomAccessAltMachine k State) (input : List Bool) :
    ℕ → RandomAccessAltCfg k State → Prop
  | 0, cfg => M.kind cfg.state = .accept
  | t + 1, cfg =>
    match M.kind cfg.state with
    | .accept => True
    | .reject => False
    | .existential => ∃ b : Bool, M.AcceptsWithin input t (M.next input b cfg)
    | .universal => ∀ b : Bool, M.AcceptsWithin input t (M.next input b cfg)

/-- Every branch of length `t` from `initCfg` halts and incurs at most `alt` alternations. -/
@[expose] def RunsInTimeAndAlt (M : RandomAccessAltMachine k State) (input : List Bool)
    (t alt : ℕ) : Prop :=
  ∀ coins : List Bool, coins.length = t →
    M.IsHalted (M.stepCoins input coins M.initCfg).state ∧
    M.altCount input coins M.initCfg ≤ alt

/-- `M` decides `A` (under encoding `enc`) within time `t` and alternation bound `alt`. -/
@[expose] def DecidesInTimeAndAlt {α : Type} (M : RandomAccessAltMachine k State)
    (enc : α ↪ List Bool) (A : Set α) (t : α → ℕ) (alt : ℕ) : Prop :=
  ∀ a, M.RunsInTimeAndAlt (enc a) (t a) alt ∧
    (a ∈ A ↔ M.AcceptsWithin (enc a) (t a) M.initCfg)

end RandomAccessAltMachine

/-- **Bounded-alternation logarithmic random-access time (`ATIME_{O(1)}(O(log n))`)**
[BarringtonImmermanStraubing1990], [Immerman1999, Theorem 5.30]:
languages decided by a finite-state random-access alternating machine in `O(log n)` steps and
`O(1)` alternations along every computation path. -/
@[expose] def BoundedAltLogTime {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State)
    (M : RandomAccessAltMachine k State) (c₁ c₂ alt : ℕ),
    M.DecidesInTimeAndAlt enc A (fun a => c₁ * (Nat.log2 (enc a).length + 1) + c₂) alt}

/-! ### Basic properties of index-tape decoding and `RandomAccessAltMachine` runs -/

private theorem readIndexBits_getElem?_eq (tape : ℤ → Option Bool) (fuel i j : ℕ) {b : Bool}
    (hj : (readIndexBits tape fuel i)[j]? = some b) :
    tape (i + j : ℕ) = some b := by
  induction fuel generalizing i j with
  | zero => simp only [readIndexBits, List.getElem?_nil, reduceCtorEq] at hj
  | succ fuel ih =>
    simp only [readIndexBits] at hj
    cases hti : tape i with
    | none => simp only [hti, List.getElem?_nil, reduceCtorEq] at hj
    | some a =>
      simp only [hti] at hj
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        simp only [Nat.add_zero, hti, hj]
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj
        have hrec := ih (i + 1) j hj
        have heq : (i + 1 + j : ℕ) = (i + (j + 1) : ℕ) := by omega
        rwa [heq] at hrec

private theorem readIndexBits_getElem_eq (tape : ℤ → Option Bool) (fuel i j : ℕ)
    (hj : j < (readIndexBits tape fuel i).length) :
    tape (i + j : ℕ) = some ((readIndexBits tape fuel i)[j]'hj) :=
  readIndexBits_getElem?_eq tape fuel i j (List.getElem?_eq_getElem hj)

private theorem readIndexBits_end_eq_none (tape : ℤ → Option Bool) (fuel i : ℕ)
    (hnone : ∃ m < fuel, tape (i + m : ℕ) = none) :
    tape (i + (readIndexBits tape fuel i).length : ℕ) = none := by
  induction fuel generalizing i with
  | zero => obtain ⟨m, hm, _⟩ := hnone; omega
  | succ fuel ih =>
    obtain ⟨m, hm, htm⟩ := hnone
    simp only [readIndexBits]
    cases ht : tape i with
    | none => simp only [List.length_nil, Nat.add_zero, ht]
    | some b =>
      cases m with
      | zero => simp only [Nat.add_zero] at htm; rw [ht] at htm; cases htm
      | succ m =>
        simp only [List.length_cons]
        have hrec := ih (i + 1) ⟨m, by omega, by
          simpa only [Nat.add_assoc, Nat.add_comm 1 m] using htm⟩
        simpa only [Nat.add_assoc, Nat.add_comm 1] using hrec

private theorem readIndexBits_spec_unique (tape : ℤ → Option Bool) (fuel : ℕ)
    (L : ℕ) (hL : L < fuel) (hEnd : tape (L : ℤ) = none)
    (hPre : ∀ c < L, tape (c : ℤ) ≠ none) :
    (readIndexBits tape fuel 0).length = L ∧
    ∀ c < L, tape (c : ℤ) = some ((readIndexBits tape fuel 0).getD c false) := by
  have hlen : (readIndexBits tape fuel 0).length = L := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := readIndexBits_end_eq_none tape fuel 0 ⟨L, hL, by simpa only [zero_add] using hEnd⟩
      simp only [zero_add] at h0
      exact hPre _ hlt h0
    · have h1 := readIndexBits_getElem_eq tape fuel 0 L hgt
      simp only [zero_add] at h1
      rw [hEnd] at h1
      cases h1
  refine ⟨hlen, fun c hc => ?_⟩
  have hcl : c < (readIndexBits tape fuel 0).length := hlen ▸ hc
  have hg := readIndexBits_getElem_eq tape fuel 0 c hcl
  simp only [zero_add] at hg
  rw [List.getD_eq_getElem _ _ hcl]
  exact hg

private theorem next_steps_le {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) (b : Bool) (cfg : RandomAccessAltCfg k State) :
    (M.next input b cfg).steps ≤ cfg.steps + 1 := by
  unfold RandomAccessAltMachine.next
  cases M.kind cfg.state <;> simp only [le_rfl, Nat.le_succ]

private theorem index_support_invariant {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) (b : Bool) (cfg : RandomAccessAltCfg k State)
    (hpos : cfg.indexPos ≤ cfg.steps)
    (hsupp : ∀ z : ℤ, (cfg.steps : ℤ) ≤ z → cfg.indexTape z = none) :
    (M.next input b cfg).indexPos ≤ (M.next input b cfg).steps ∧
    ∀ z : ℤ, ((M.next input b cfg).steps : ℤ) ≤ z → (M.next input b cfg).indexTape z = none := by
  unfold RandomAccessAltMachine.next
  cases M.kind cfg.state with
  | accept | reject => exact ⟨hpos, hsupp⟩
  | existential | universal =>
    dsimp only
    constructor
    · have hd : (((M.tr cfg.state (input[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
          (fun i => cfg.workTapes i (cfg.workTapePos i)) b).indexDir : ℤ)) ≤ 1 := by
        cases (M.tr cfg.state (input[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
          (fun i => cfg.workTapes i (cfg.workTapePos i)) b).indexDir <;> decide
      push_cast
      omega
    · intro z hz
      have hne : z ≠ cfg.indexPos := by push_cast at hz; omega
      rw [Function.update_of_ne hne]
      exact hsupp z (by push_cast at hz; omega)

private theorem stepCoins_index_support {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) (coins : List Bool) (cfg : RandomAccessAltCfg k State)
    (hpos : cfg.indexPos ≤ cfg.steps)
    (hsupp : ∀ z : ℤ, (cfg.steps : ℤ) ≤ z → cfg.indexTape z = none) :
    (M.stepCoins input coins cfg).indexPos ≤ (M.stepCoins input coins cfg).steps ∧
    ∀ z : ℤ, ((M.stepCoins input coins cfg).steps : ℤ) ≤ z →
      (M.stepCoins input coins cfg).indexTape z = none := by
  induction coins generalizing cfg with
  | nil => exact ⟨hpos, hsupp⟩
  | cons b bs ih =>
    obtain ⟨hp', hs'⟩ := index_support_invariant M input b cfg hpos hsupp
    exact ih _ hp' hs'

/-- A halted configuration is fixed by `RandomAccessAltMachine.next`. -/
theorem next_of_halted {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) (b : Bool) {cfg : RandomAccessAltCfg k State}
    (h : M.IsHalted cfg.state) : M.next input b cfg = cfg := by
  unfold RandomAccessAltMachine.next
  rcases h with h | h <;> simp only [h]

/-- A halted configuration is fixed by `RandomAccessAltMachine.stepCoins`. -/
theorem stepCoins_of_halted {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) (coins : List Bool) {cfg : RandomAccessAltCfg k State}
    (h : M.IsHalted cfg.state) : M.stepCoins input coins cfg = cfg := by
  induction coins with
  | nil => rfl
  | cons b bs ih =>
    rw [RandomAccessAltMachine.stepCoins, next_of_halted M input b h, ih]

/-- `RandomAccessAltMachine.stepCoins` composes along list concatenation. -/
theorem stepCoins_append {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    {input : List Bool} (l₁ l₂ : List Bool) (cfg : RandomAccessAltCfg k State) :
    M.stepCoins input (l₁ ++ l₂) cfg = M.stepCoins input l₂ (M.stepCoins input l₁ cfg) := by
  induction l₁ generalizing cfg with
  | nil => rfl
  | cons b bs ih => exact ih _

/-- `RandomAccessAltMachine.altCount` adds along list concatenation. -/
theorem altCount_append {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    {input : List Bool} (l₁ l₂ : List Bool) (cfg : RandomAccessAltCfg k State) :
    M.altCount input (l₁ ++ l₂) cfg =
      M.altCount input l₁ cfg + M.altCount input l₂ (M.stepCoins input l₁ cfg) := by
  induction l₁ generalizing cfg with
  | nil => simp only [List.nil_append, RandomAccessAltMachine.altCount, zero_add,
      RandomAccessAltMachine.stepCoins]
  | cons b bs ih =>
    simp only [List.cons_append, RandomAccessAltMachine.altCount, RandomAccessAltMachine.stepCoins,
      ih, Nat.add_assoc]

/-- A halted configuration incurs zero further alternations. -/
theorem altCount_of_halted {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) (coins : List Bool) {cfg : RandomAccessAltCfg k State}
    (h : M.IsHalted cfg.state) : M.altCount input coins cfg = 0 := by
  induction coins with
  | nil => rfl
  | cons b bs ih =>
    rw [RandomAccessAltMachine.altCount, next_of_halted M input b h, ih]
    rcases h with h | h <;> simp only [RandomAccessAltMachine.altStep, h, Nat.add_zero]

private theorem acceptsWithin_of_accept {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) (t : ℕ) {cfg : RandomAccessAltCfg k State}
    (h : M.kind cfg.state = .accept) : M.AcceptsWithin input t cfg := by
  cases t with
  | zero => exact h
  | succ t => simp only [RandomAccessAltMachine.AcceptsWithin, h]

private theorem not_acceptsWithin_of_reject {k : ℕ} {State : Type}
    (M : RandomAccessAltMachine k State) (input : List Bool) (t : ℕ)
    {cfg : RandomAccessAltCfg k State} (h : M.kind cfg.state = .reject) :
    ¬ M.AcceptsWithin input t cfg := by
  cases t with
  | zero => simp only [RandomAccessAltMachine.AcceptsWithin, h, reduceCtorEq, not_false_eq_true]
  | succ t => simp only [RandomAccessAltMachine.AcceptsWithin, h, not_false_eq_true]

/-- Acceptance within `t₁` steps is monotone in the time bound `t₁ ≤ t₂`. -/
theorem acceptsWithin_mono {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) {t₁ t₂ : ℕ} {cfg : RandomAccessAltCfg k State}
    (ht : t₁ ≤ t₂) (h : M.AcceptsWithin input t₁ cfg) : M.AcceptsWithin input t₂ cfg := by
  induction t₁ generalizing t₂ cfg with
  | zero => exact acceptsWithin_of_accept M input t₂ h
  | succ t₁ ih =>
    obtain ⟨t₂, rfl⟩ : ∃ m, t₂ = m + 1 := ⟨t₂ - 1, by omega⟩
    simp only [RandomAccessAltMachine.AcceptsWithin] at h ⊢
    cases hq : M.kind cfg.state with
    | accept => trivial
    | reject => simp only [hq] at h
    | existential =>
      simp only [hq] at h
      exact h.imp fun b hb => ih (by omega) hb
    | universal =>
      simp only [hq] at h
      exact fun b => ih (by omega) (h b)

/-- If every `t₁`-coin path from `cfg` halts, then acceptance within any `t₂` steps already holds
within `t₁` steps. -/
theorem acceptsWithin_of_halted_stepCoins {k : ℕ} {State : Type}
    (M : RandomAccessAltMachine k State) (input : List Bool) {t₁ t₂ : ℕ}
    {cfg : RandomAccessAltCfg k State}
    (hhalt : ∀ coins : List Bool,
      coins.length = t₁ → M.IsHalted (M.stepCoins input coins cfg).state)
    (h : M.AcceptsWithin input t₂ cfg) : M.AcceptsWithin input t₁ cfg := by
  induction t₁ generalizing t₂ cfg with
  | zero =>
    rcases hhalt [] rfl with ha | hr
    · exact ha
    · exact absurd h (not_acceptsWithin_of_reject M input t₂ hr)
  | succ t₁ ih =>
    cases hq : M.kind cfg.state with
    | accept => exact acceptsWithin_of_accept M input (t₁ + 1) hq
    | reject => exact absurd h (not_acceptsWithin_of_reject M input t₂ hq)
    | existential =>
      cases t₂ with
      | zero => simp only [RandomAccessAltMachine.AcceptsWithin, hq, reduceCtorEq] at h
      | succ t₂ =>
        simp only [RandomAccessAltMachine.AcceptsWithin, hq] at h ⊢
        obtain ⟨b, hb⟩ := h
        exact ⟨b, ih (fun bs hbs => hhalt (b :: bs) (by simp only [List.length_cons, hbs])) hb⟩
    | universal =>
      cases t₂ with
      | zero => simp only [RandomAccessAltMachine.AcceptsWithin, hq, reduceCtorEq] at h
      | succ t₂ =>
        simp only [RandomAccessAltMachine.AcceptsWithin, hq] at h ⊢
        intro b
        exact ih (fun bs hbs => hhalt (b :: bs) (by simp only [List.length_cons, hbs])) (h b)

/-! ### Internal `FO(≤, BIT)` packed-stream prefix counting and tape-tracking helpers -/

namespace LogTimeFO

/-- Realization of `packedBit` in terms of `readPackedBit`. -/
private theorem realize_packedBit_iff {L : Language} {n B : ℕ} [Fact (2 ≤ n)]
    [L.Structure (Fin n)] {α : Type*} (h : (language L).Term α)
    (w : Fin B → (language L).Term α) (a : (language L).Term α) (v : α → Fin n) :
    (packedBit L h w a).Realize v ↔
      readPackedBit (h.realize v).val (fun r => ((w r).realize v).val) (a.realize v).val = true :=
        by
  rw [realize_packedBit, readPackedBit, decide_eq_true_eq]
  constructor
  · rintro ⟨r, b, heq, hbh, hbit⟩
    exact ⟨r, ⟨b.val, hbh⟩, heq, hbit⟩
  · rintro ⟨r, b, heq, hbit⟩
    exact ⟨r, ⟨b.val, lt_trans b.isLt (h.realize v).isLt⟩, heq, b.isLt, hbit⟩

/-- Fixed-arity sum formula `z = ∑ r : Fin B, c r` over `Ordered.addEq`. -/
private noncomputable def sumFinEq (L : Language) :
    (B : ℕ) → {α : Type*} → (Fin B → (language L).Term α) → (language L).Term α →
      (language L).Formula α
  | 0, _, _, z => natEq L 0 z
  | B + 1, _, c, z => Formula.iExs Unit
      (sumFinEq L B (fun r => (c r.castSucc).relabel Sum.inl) (.var (.inr ())) ⊓
        addEq L (.var (.inr ())) ((c (Fin.last B)).relabel Sum.inl) (z.relabel Sum.inl))

/-- Realization of `sumFinEq`: exact natural-number sum over `Fin B`. -/
private theorem realize_sumFinEq {L : Language} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    {B : ℕ} {α : Type*} (c : Fin B → (language L).Term α) (z : (language L).Term α)
    (v : α → Fin n) :
    (sumFinEq L B c z).Realize v ↔ (z.realize v).val = ∑ r : Fin B, ((c r).realize v).val := by
  induction B generalizing α with
  | zero =>
    fo_simp [sumFinEq, Finset.univ_eq_empty, Finset.sum_empty]
  | succ B ih =>
    fo_simp [sumFinEq, ih, Fin.sum_univ_castSucc]
    constructor
    · rintro ⟨a, ha, hadd⟩
      omega
    · intro hz
      have hlt : (∑ r : Fin B, ((c r.castSucc).realize v).val) < n := by
        have := (z.realize v).isLt
        omega
      exact ⟨fun _ => ⟨_, hlt⟩, rfl, by dsimp only; omega⟩

/-- Count set bits strictly below index `t` across `B` packed words `w : Fin B → Term α` of width
`h`, using `Ordered.bitSum` on each per-word masked prefix. -/
private noncomputable def packedPrefixCount (L : Language) (B : ℕ) {α : Type*}
    (h : (language L).Term α) (w : Fin B → (language L).Term α)
    (t z : (language L).Term α) : (language L).Formula α :=
  Formula.iExs (Fin B ⊕ Fin B) (
    let m := fun r : Fin B => Term.var (α := α ⊕ (Fin B ⊕ Fin B)) (.inr (.inl r))
    let c := fun r : Fin B => Term.var (α := α ⊕ (Fin B ⊕ Fin B)) (.inr (.inr r))
    (Formula.iInf fun r : Fin B =>
      Formula.iAlls Unit (
        (bit L ((m r).relabel Sum.inl) (.var (.inr ()))).iff (
          (le L (h.relabel (Sum.inl ∘ Sum.inl)) (.var (.inr ()))).not ⊓
          bit L ((w r).relabel (Sum.inl ∘ Sum.inl)) (.var (.inr ())) ⊓
          Formula.iExs (Fin 2) (
            scaleEq L r.val (h.relabel (Sum.inl ∘ Sum.inl ∘ Sum.inl)) (.var (.inr 0)) ⊓
            addEq L (.var (.inr 0)) (.var (.inl (.inr ()))) (.var (.inr 1)) ⊓
            (le L (t.relabel (Sum.inl ∘ Sum.inl ∘ Sum.inl)) (.var (.inr 1))).not))) ⊓
      (bitSum L).subst ![m r, c r]) ⊓
    sumFinEq L B c (z.relabel Sum.inl))

/-- Exact prefix popcount of a `B`-word packed bit stream up to index `t`. -/
private def packedPrefixCountVal {B : ℕ} (h : ℕ) (w : Fin B → ℕ) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t, (readPackedBit h w s).toNat

private theorem packedPrefixCount_mask_iff {B n hv tv : ℕ} (hhv_lt : hv < n)
    (hspace : B * hv < n) (wv : Fin B → ℕ) (r : Fin B) (m : Fin n) :
    (∀ b : Fin n, m.val.testBit b.val = true ↔
      b.val < hv ∧ (wv r).testBit b.val = true ∧
        ∃ u : Fin 2 → Fin n, r.val * hv = (u 0).val ∧ (u 0).val + b.val = (u 1).val ∧
          (u 1).val < tv) ↔
    m.val = Nat.ofBits (fun b : Fin hv =>
      decide (r.val * hv + b.val < tv) && (wv r).testBit b.val) := by
  have hbit_iff {b : ℕ} (hb : b < hv) :
      (b < hv ∧ (wv r).testBit b = true ∧
        ∃ u : Fin 2 → Fin n, r.val * hv = (u 0).val ∧ (u 0).val + b = (u 1).val ∧
          (u 1).val < tv) ↔
      (decide (r.val * hv + b < tv) && (wv r).testBit b) = true := by
    have hrh : r.val * hv < n := lt_of_le_of_lt (Nat.mul_le_mul_right hv r.isLt.le) hspace
    have hrhb : r.val * hv + b < n := by
      have : r.val * hv + b < (r.val + 1) * hv := by
        rw [Nat.succ_mul]
        omega
      exact (lt_of_lt_of_le this (Nat.mul_le_mul_right hv r.isLt)).trans hspace
    rw [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hwb, u, h0, h1, h2⟩
      have hsum : r.val * hv + b = (u 1).val := by rw [h0, h1]
      exact ⟨hsum.symm ▸ h2, hwb⟩
    · rintro ⟨hlt, hwb⟩
      exact ⟨hb, hwb, ![⟨_, hrh⟩, ⟨_, hrhb⟩], rfl, rfl, hlt⟩
  constructor
  · intro hm
    apply Nat.eq_of_testBit_eq
    intro b
    apply Bool.eq_iff_iff.mpr
    by_cases hb : b < hv
    · rw [Nat.testBit_ofBits_lt _ _ hb, hm ⟨b, lt_trans hb hhv_lt⟩, hbit_iff hb]
    · rw [Nat.testBit_ofBits_ge _ _ (Nat.le_of_not_gt hb)]
      refine ⟨fun hbit => ?_, fun h => by cases h⟩
      have hbn : b < n := lt_trans (lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.ge_two_pow_of_testBit hbit)) m.isLt
      exact absurd ((hm ⟨b, hbn⟩).mp hbit).1 hb
  · intro hm b
    rw [hm]
    by_cases hb : b.val < hv
    · rw [Nat.testBit_ofBits_lt _ _ hb, hbit_iff hb]
    · rw [Nat.testBit_ofBits_ge _ _ (Nat.le_of_not_gt hb)]
      exact ⟨fun h => (by cases h), fun ⟨h1, _⟩ => absurd h1 hb⟩

private theorem packedPrefixCount_sum_eq {B hv tv : ℕ} (hhpos : 0 < hv) (ht : tv ≤ B * hv)
    (wv : Fin B → ℕ) :
    (∑ r : Fin B,
      (Nat.ofBits (fun b : Fin hv =>
        decide (r.val * hv + b.val < tv) && (wv r).testBit b.val)).bitIndices.length) =
    packedPrefixCountVal hv wv tv := by
  have hdivmod (r b : ℕ) (hb : b < hv) :
      (r * hv + b) / hv = r ∧ (r * hv + b) % hv = b := by
    refine ⟨?_, ?_⟩
    · rw [Nat.mul_comm, Nat.mul_add_div hhpos, Nat.div_eq_of_lt hb, Nat.add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hb]
  have hterm (r : Fin B) :
      (Nat.ofBits (fun b : Fin hv =>
        decide (r.val * hv + b.val < tv) && (wv r).testBit b.val)).bitIndices.length =
      ∑ b ∈ Finset.range hv,
        (decide (r.val * hv + b < tv) && (wv r).testBit b).toNat := by
    rw [← Nat.sum_testBit_eq_length_bitIndices (Nat.ofBits_lt_two_pow _)]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Nat.testBit_ofBits_lt _ _ (Finset.mem_range.mp hb)]
  simp only [hterm, packedPrefixCountVal]
  have hsplit : ∑ r : Fin B, ∑ b ∈ Finset.range hv,
      (decide (r.val * hv + b < tv) && (wv r).testBit b).toNat =
      ∑ s ∈ Finset.range (B * hv), (decide (s < tv) && readPackedBit hv wv s).toNat := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun (p : Fin B × ℕ) _ => p.1.val * hv + p.2) ?_ ?_ ?_ ?_
    · rintro ⟨r, b⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hp ⊢
      have : r.val * hv + b < (r.val + 1) * hv := by
        rw [Nat.succ_mul]
        omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right hv r.isLt)
    · rintro ⟨r₁, b₁⟩ hp₁ ⟨r₂, b₂⟩ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hp₁ hp₂
      obtain ⟨hq₁, hr₁⟩ := hdivmod r₁.val b₁ hp₁
      obtain ⟨hq₂, hr₂⟩ := hdivmod r₂.val b₂ hp₂
      exact Prod.ext (Fin.ext (by rw [← hq₁, ← hq₂, heq])) (by rw [← hr₁, ← hr₂, heq])
    · intro s hs
      refine ⟨(⟨s / hv, (Nat.div_lt_iff_lt_mul hhpos).mpr (Finset.mem_range.mp hs)⟩, s % hv), ?_,
        by simpa only [Nat.mul_comm] using Nat.div_add_mod s hv⟩
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
      exact Nat.mod_lt s hhpos
    · rintro ⟨r, b⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hp
      have ha : r.val * hv + b < B * hv := by
        have : r.val * hv + b < (r.val + 1) * hv := by
          rw [Nat.succ_mul]
          omega
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right hv r.isLt)
      obtain ⟨hq, hr⟩ := hdivmod r.val b hp
      rw [readPackedBit_eq_word hhpos wv ha,
        show (⟨(r.val * hv + b) / hv, _⟩ : Fin B) = r from Fin.ext hq, hr]
  rw [hsplit, ← Finset.sum_subset (Finset.range_mono ht)]
  · refine Finset.sum_congr rfl fun s hs => ?_
    simp only [Finset.mem_range.mp hs, decide_true, Bool.true_and]
  · intro s _ hs
    rw [Finset.mem_range] at hs
    simp only [hs, decide_false, Bool.false_and, Bool.toNat_false]

/-- Realization of `packedPrefixCount` whenever `0 < h`, `2 ^ h < n`, `B * h < n`, and
`t ≤ B * h`. -/
private theorem realize_packedPrefixCount {L : Language} {n : ℕ} [Fact (2 ≤ n)]
    [L.Structure (Fin n)]
    {B : ℕ} {α : Type*} (h : (language L).Term α) (w : Fin B → (language L).Term α)
    (t z : (language L).Term α) (v : α → Fin n)
    (hhpos : 0 < (h.realize v).val)
    (hpow : 2 ^ (h.realize v).val < n)
    (hspace : B * (h.realize v).val < n)
    (ht : (t.realize v).val ≤ B * (h.realize v).val) :
    (packedPrefixCount L B h w t z).Realize v ↔
      (z.realize v).val =
        packedPrefixCountVal (h.realize v).val (fun r => ((w r).realize v).val)
          (t.realize v).val := by
  set hv := (h.realize v).val
  set wv : Fin B → ℕ := fun r => ((w r).realize v).val
  set tv := (t.realize v).val
  have hmask_iff := packedPrefixCount_mask_iff (tv := tv) (h.realize v).isLt hspace wv
  have hsum_eq := packedPrefixCount_sum_eq hhpos ht wv
  fo_simp [packedPrefixCount, realize_sumFinEq, not_le, and_assoc]
  constructor
  · rintro ⟨u, hall, hz⟩
    have hmc (r : Fin B) :
        (u (.inr r)).val =
          (Nat.ofBits (fun b : Fin hv =>
            decide (r.val * hv + b.val < tv) && (wv r).testBit b.val)).bitIndices.length := by
      obtain ⟨hm, hc⟩ := hall r
      have hm' : ∀ b : Fin n, (u (.inl r)).val.testBit b.val = true ↔
          b.val < hv ∧ (wv r).testBit b.val = true ∧
            ∃ u' : Fin 2 → Fin n, r.val * hv = (u' 0).val ∧ (u' 0).val + b.val = (u' 1).val ∧
              (u' 1).val < tv := fun b => by
        simpa only [Fin.lt_def, hv, wv, tv] using hm (fun _ => b)
      rw [hc, (hmask_iff r (u (.inl r))).mp hm']
    rw [hz]
    simpa only [hmc] using hsum_eq
  · intro hz
    let mVal (r : Fin B) : ℕ :=
      Nat.ofBits (fun b : Fin hv => decide (r.val * hv + b.val < tv) && (wv r).testBit b.val)
    have hmLt (r : Fin B) : mVal r < n := lt_trans (Nat.ofBits_lt_two_pow _) hpow
    have hcLt (r : Fin B) : (mVal r).bitIndices.length < n := by
      have hle : (mVal r).bitIndices.length ≤ hv := by
        rw [← Nat.sum_testBit_eq_length_bitIndices (Nat.ofBits_lt_two_pow _)]
        calc ∑ b ∈ Finset.range hv, ((mVal r).testBit b).toNat
            ≤ ∑ _b ∈ Finset.range hv,
              1 := Finset.sum_le_sum fun _ _ => by cases (mVal r).testBit _ <;> decide
          _ = hv := by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      exact lt_of_le_of_lt hle (h.realize v).isLt
    let u : Fin B ⊕ Fin B → Fin n := Sum.elim (fun r => ⟨mVal r, hmLt r⟩)
      (fun r => ⟨(mVal r).bitIndices.length, hcLt r⟩)
    refine ⟨u, fun r => ⟨fun b => ?_, rfl⟩, ?_⟩
    · have := (hmask_iff r ⟨mVal r, hmLt r⟩).mpr rfl (b ())
      simpa only [u, Sum.elim_inl, Fin.lt_def, hv, wv, tv] using this
    · change (z.realize v).val = ∑ r : Fin B, (mVal r).bitIndices.length
      rw [hz, ← hsum_eq]

/-- Two steps `s` and `t` have the same head position on a tape driven by packed `moveRight` /
`moveLeft` streams: `R(s) + L(t) = R(t) + L(s)`. -/
private noncomputable def sameTapePos (L : Language) (B : ℕ) {α : Type*}
    (h : (language L).Term α) (moveR moveL : Fin B → (language L).Term α)
    (s t : (language L).Term α) : (language L).Formula α :=
  Formula.iExs (Fin 5) (
    packedPrefixCount L B (h.relabel Sum.inl) (fun r => (moveR r).relabel Sum.inl)
      (s.relabel Sum.inl) (.var (.inr 0)) ⊓
    packedPrefixCount L B (h.relabel Sum.inl) (fun r => (moveL r).relabel Sum.inl)
      (s.relabel Sum.inl) (.var (.inr 1)) ⊓
    packedPrefixCount L B (h.relabel Sum.inl) (fun r => (moveR r).relabel Sum.inl)
      (t.relabel Sum.inl) (.var (.inr 2)) ⊓
    packedPrefixCount L B (h.relabel Sum.inl) (fun r => (moveL r).relabel Sum.inl)
      (t.relabel Sum.inl) (.var (.inr 3)) ⊓
    addEq L (.var (.inr 0)) (.var (.inr 3)) (.var (.inr 4)) ⊓
    addEq L (.var (.inr 2)) (.var (.inr 1)) (.var (.inr 4)))

private theorem packedPrefixCountVal_succ {B : ℕ} (h : ℕ) (w : Fin B → ℕ) (t : ℕ) :
    packedPrefixCountVal h w (t + 1) = packedPrefixCountVal h w t + (readPackedBit h w t).toNat :=
  Finset.sum_range_succ _ t

private theorem packedPrefixCountVal_le {B : ℕ} (h : ℕ) (w : Fin B → ℕ) (t : ℕ) :
    packedPrefixCountVal h w t ≤ t := by
  unfold packedPrefixCountVal
  calc ∑ s ∈ Finset.range t, (readPackedBit h w s).toNat
      ≤ ∑ _s ∈ Finset.range t,
        1 := Finset.sum_le_sum fun _ _ => by cases readPackedBit h w _ <;> decide
    _ = t := by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

private theorem realize_packedPrefixCount_relabel {L : Language} {n : ℕ} [Fact (2 ≤ n)]
    [L.Structure (Fin n)] {B : ℕ} {α γ : Type*} (h : (language L).Term α)
    (ws : Fin B → (language L).Term α) (tm : (language L).Term α) (v : α → Fin n)
    (u : γ → Fin n) (i : γ)
    (hhpos : 0 < (h.realize v).val) (hpow : 2 ^ (h.realize v).val < n)
    (hspace : B * (h.realize v).val < n) (htm : (tm.realize v).val ≤ B * (h.realize v).val) :
    (packedPrefixCount L B (h.relabel Sum.inl) (fun r => (ws r).relabel Sum.inl)
      (tm.relabel Sum.inl) (.var (.inr i))).Realize (Sum.elim v u) ↔
    (u i).val = packedPrefixCountVal (h.realize v).val (fun r => ((ws r).realize v).val)
      (tm.realize v).val := by
  rw [realize_packedPrefixCount _ _ _ _ _ (by simpa using hhpos) (by simpa using hpow)
    (by simpa using hspace) (by simpa using htm)]
  fo_simp

/-- Realization of `sameTapePos`: `R(s) - L(s) = R(t) - L(t)` as integers. -/
private theorem realize_sameTapePos {L : Language} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    {B : ℕ} {α : Type*} (h : (language L).Term α)
    (moveR moveL : Fin B → (language L).Term α) (s t : (language L).Term α)
    (v : α → Fin n)
    (hhpos : 0 < (h.realize v).val) (hpow : 2 ^ (h.realize v).val < n)
    (h2space : 2 * (B * (h.realize v).val) < n)
    (hs : (s.realize v).val ≤ B * (h.realize v).val)
    (ht : (t.realize v).val ≤ B * (h.realize v).val) :
    (sameTapePos L B h moveR moveL s t).Realize v ↔
      (packedPrefixCountVal (h.realize v).val (fun r => ((moveR r).realize v).val) (s.realize
        v).val : ℤ) -
        (packedPrefixCountVal (h.realize v).val (fun r => ((moveL r).realize v).val) (s.realize
          v).val : ℤ) =
      (packedPrefixCountVal (h.realize v).val (fun r => ((moveR r).realize v).val) (t.realize
        v).val : ℤ) -
        (packedPrefixCountVal (h.realize v).val (fun r => ((moveL r).realize v).val) (t.realize
          v).val : ℤ) := by
  have hspace : B * (h.realize v).val < n := by omega
  fo_simp [sameTapePos, and_assoc]
  set Rs := packedPrefixCountVal (h.realize v).val (fun r => ((moveR r).realize v).val) (s.realize
      v).val
  set Ls := packedPrefixCountVal (h.realize v).val (fun r => ((moveL r).realize v).val) (s.realize
      v).val
  set Rt := packedPrefixCountVal (h.realize v).val (fun r => ((moveR r).realize v).val) (t.realize
      v).val
  set Lt := packedPrefixCountVal (h.realize v).val (fun r => ((moveL r).realize v).val) (t.realize
      v).val
  have hRs : Rs < n := lt_of_le_of_lt ((packedPrefixCountVal_le ..).trans hs) hspace
  have hLs : Ls < n := lt_of_le_of_lt ((packedPrefixCountVal_le ..).trans hs) hspace
  have hRt : Rt < n := lt_of_le_of_lt ((packedPrefixCountVal_le ..).trans ht) hspace
  have hLt : Lt < n := lt_of_le_of_lt ((packedPrefixCountVal_le ..).trans ht) hspace
  have hsum : Rs + Lt < n := by
    have := (packedPrefixCountVal_le (h.realize v).val (fun r => ((moveR r).realize v).val)
        (s.realize v).val).trans hs
    have := (packedPrefixCountVal_le (h.realize v).val (fun r => ((moveL r).realize v).val)
        (t.realize v).val).trans ht
    omega
  constructor
  · rintro ⟨u, h0, h1, h2, h3, h4, h5⟩
    rw [realize_packedPrefixCount_relabel h moveR s v u 0 hhpos hpow hspace hs] at h0
    rw [realize_packedPrefixCount_relabel h moveL s v u 1 hhpos hpow hspace hs] at h1
    rw [realize_packedPrefixCount_relabel h moveR t v u 2 hhpos hpow hspace ht] at h2
    rw [realize_packedPrefixCount_relabel h moveL t v u 3 hhpos hpow hspace ht] at h3
    omega
  · intro heq
    let u : Fin 5 → Fin n := ![⟨Rs, hRs⟩, ⟨Ls, hLs⟩, ⟨Rt, hRt⟩, ⟨Lt, hLt⟩, ⟨Rs + Lt, hsum⟩]
    refine ⟨u,
      (realize_packedPrefixCount_relabel h moveR s v u 0 hhpos hpow hspace hs).mpr rfl,
      (realize_packedPrefixCount_relabel h moveL s v u 1 hhpos hpow hspace hs).mpr rfl,
      (realize_packedPrefixCount_relabel h moveR t v u 2 hhpos hpow hspace ht).mpr rfl,
      (realize_packedPrefixCount_relabel h moveL t v u 3 hhpos hpow hspace ht).mpr rfl, rfl, ?_⟩
    dsimp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega

/-- Head position at step `t` equals the nonnegative integer `c`: `L(t) + c = R(t)`. -/
private noncomputable def tapePosEqNat (L : Language) (B : ℕ) {α : Type*}
    (h : (language L).Term α) (moveR moveL : Fin B → (language L).Term α)
    (t c : (language L).Term α) : (language L).Formula α :=
  Formula.iExs (Fin 2) (
    packedPrefixCount L B (h.relabel Sum.inl) (fun r => (moveR r).relabel Sum.inl)
      (t.relabel Sum.inl) (.var (.inr 0)) ⊓
    packedPrefixCount L B (h.relabel Sum.inl) (fun r => (moveL r).relabel Sum.inl)
      (t.relabel Sum.inl) (.var (.inr 1)) ⊓
    addEq L (.var (.inr 1)) (c.relabel Sum.inl) (.var (.inr 0)))

/-- Realization of `tapePosEqNat`: `(R(t) : ℤ) - L(t) = c`. -/
private theorem realize_tapePosEqNat {L : Language} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    {B : ℕ} {α : Type*} (h : (language L).Term α)
    (moveR moveL : Fin B → (language L).Term α) (t c : (language L).Term α)
    (v : α → Fin n)
    (hhpos : 0 < (h.realize v).val) (hpow : 2 ^ (h.realize v).val < n)
    (hspace : B * (h.realize v).val < n)
    (ht : (t.realize v).val ≤ B * (h.realize v).val) :
    (tapePosEqNat L B h moveR moveL t c).Realize v ↔
      (packedPrefixCountVal (h.realize v).val (fun r => ((moveR r).realize v).val) (t.realize
        v).val : ℤ) -
        (packedPrefixCountVal (h.realize v).val (fun r => ((moveL r).realize v).val) (t.realize
          v).val : ℤ) =
      ((c.realize v).val : ℤ) := by
  fo_simp [tapePosEqNat, and_assoc]
  set Rt := packedPrefixCountVal (h.realize v).val (fun r => ((moveR r).realize v).val) (t.realize
      v).val
  set Lt := packedPrefixCountVal (h.realize v).val (fun r => ((moveL r).realize v).val) (t.realize
      v).val
  have hRt : Rt < n := lt_of_le_of_lt ((packedPrefixCountVal_le ..).trans ht) hspace
  have hLt : Lt < n := lt_of_le_of_lt ((packedPrefixCountVal_le ..).trans ht) hspace
  constructor
  · rintro ⟨u, h0, h1, hadd⟩
    rw [realize_packedPrefixCount_relabel h moveR t v u 0 hhpos hpow hspace ht] at h0
    rw [realize_packedPrefixCount_relabel h moveL t v u 1 hhpos hpow hspace ht] at h1
    omega
  · intro heq
    let u : Fin 2 → Fin n := ![⟨Rt, hRt⟩, ⟨Lt, hLt⟩]
    refine ⟨u,
      (realize_packedPrefixCount_relabel h moveR t v u 0 hhpos hpow hspace ht).mpr rfl,
      (realize_packedPrefixCount_relabel h moveL t v u 1 hhpos hpow hspace ht).mpr rfl, ?_⟩
    dsimp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

/-- Test that a 2-bit `(present, bit)` channel at step `s` equals a concrete `sym : Option Bool`. -/
private noncomputable def optBoolAt (L : Language) {B : ℕ} {α : Type*}
    (h : (language L).Term α) (pres bitW : Fin B → (language L).Term α)
    (s : (language L).Term α) : Option Bool → (language L).Formula α
  | none => (packedBit L h pres s).not
  | some false => packedBit L h pres s ⊓ (packedBit L h bitW s).not
  | some true => packedBit L h pres s ⊓ packedBit L h bitW s

/-- Decode a 2-bit `(present, bit)` packed stream at step `s` to `Option Bool`. -/
private def readOptBool {B : ℕ} (h : ℕ) (pres bitW : Fin B → ℕ) (s : ℕ) : Option Bool :=
  if readPackedBit h pres s then some (readPackedBit h bitW s) else none

/-- Realization of `optBoolAt`. -/
private theorem realize_optBoolAt {L : Language} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    {B : ℕ} {α : Type*} (h : (language L).Term α)
    (pres bitW : Fin B → (language L).Term α) (s : (language L).Term α)
    (sym : Option Bool) (v : α → Fin n) :
    (optBoolAt L h pres bitW s sym).Realize v ↔
      readOptBool (h.realize v).val (fun r => ((pres r).realize v).val)
        (fun r => ((bitW r).realize v).val) (s.realize v).val = sym := by
  have hpb (w : Fin B → (language L).Term α) :
      (packedBit L h w s).Realize v ↔
        readPackedBit (h.realize v).val (fun r => ((w r).realize v).val) (s.realize v).val =
          true := by
    rw [realize_packedBit, readPackedBit, decide_eq_true_eq]
    constructor
    · rintro ⟨r, b, heq, hbh, hbit⟩
      exact ⟨r, ⟨b.val, hbh⟩, heq, hbit⟩
    · rintro ⟨r, b, heq, hbit⟩
      exact ⟨r, ⟨b.val, lt_trans b.isLt (h.realize v).isLt⟩, heq, b.isLt, hbit⟩
  unfold optBoolAt readOptBool
  cases sym with
  | none =>
    fo_simp [hpb]
    cases readPackedBit (h.realize v).val (fun r => ((pres r).realize v).val) (s.realize v).val <;>
      simp only [Bool.false_eq_true, not_false_eq_true, not_true_eq_false, reduceCtorEq, ↓reduceIte]
  | some b =>
    cases b <;> fo_simp [hpb] <;>
      cases readPackedBit (h.realize v).val (fun r => ((pres r).realize v).val) (s.realize
        v).val <;>
      cases readPackedBit (h.realize v).val (fun r => ((bitW r).realize v).val) (s.realize
        v).val <;>
      simp only [Bool.false_eq_true, not_false_eq_true, not_true_eq_false, reduceCtorEq, ↓reduceIte,
        Option.some.injEq, and_self, and_false, and_true]

/-- The symbol under the tape head at step `t` (determined by the last previous step `s < t` at
the same head position, or `none` if never previously visited) equals `sym`. -/
private noncomputable def lastTapeWrite (L : Language) (B : ℕ) {α : Type*}
    (h : (language L).Term α)
    (moveR moveL cellPres cellBit : Fin B → (language L).Term α)
    (t : (language L).Term α) (sym : Option Bool) : (language L).Formula α :=
  (Formula.iExs Unit (
    (le L (t.relabel Sum.inl) (.var (.inr ()))).not ⊓
    sameTapePos L B (h.relabel Sum.inl)
      (fun r => (moveR r).relabel Sum.inl) (fun r => (moveL r).relabel Sum.inl)
      (.var (.inr ())) (t.relabel Sum.inl) ⊓
    Formula.iAlls Unit (
      ((le L (.var (.inr ())) (.var (.inl (.inr ())))).not ⊓
       (le L (t.relabel (Sum.inl ∘ Sum.inl)) (.var (.inr ()))).not).imp
      (sameTapePos L B (h.relabel (Sum.inl ∘ Sum.inl))
        (fun r => (moveR r).relabel (Sum.inl ∘ Sum.inl))
        (fun r => (moveL r).relabel (Sum.inl ∘ Sum.inl))
        (.var (.inr ())) (t.relabel (Sum.inl ∘ Sum.inl))).not) ⊓
    optBoolAt L (h.relabel Sum.inl)
      (fun r => (cellPres r).relabel Sum.inl) (fun r => (cellBit r).relabel Sum.inl)
      (.var (.inr ())) sym)) ⊔
  (match sym with
   | none =>
     Formula.iAlls Unit (
       (le L (t.relabel Sum.inl) (.var (.inr ()))).not.imp
       (sameTapePos L B (h.relabel Sum.inl)
         (fun r => (moveR r).relabel Sum.inl) (fun r => (moveL r).relabel Sum.inl)
         (.var (.inr ())) (t.relabel Sum.inl)).not)
   | some _ => ⊥)

/-- The symbol at nonnegative cell `c` on a tape at step `t` equals `sym`. -/
private noncomputable def cellAtNat (L : Language) (B : ℕ) {α : Type*}
    (h : (language L).Term α)
    (moveR moveL cellPres cellBit : Fin B → (language L).Term α)
    (t c : (language L).Term α) (sym : Option Bool) : (language L).Formula α :=
  (Formula.iExs Unit (
    (le L (t.relabel Sum.inl) (.var (.inr ()))).not ⊓
    tapePosEqNat L B (h.relabel Sum.inl)
      (fun r => (moveR r).relabel Sum.inl) (fun r => (moveL r).relabel Sum.inl)
      (.var (.inr ())) (c.relabel Sum.inl) ⊓
    Formula.iAlls Unit (
      ((le L (.var (.inr ())) (.var (.inl (.inr ())))).not ⊓
       (le L (t.relabel (Sum.inl ∘ Sum.inl)) (.var (.inr ()))).not).imp
      (tapePosEqNat L B (h.relabel (Sum.inl ∘ Sum.inl))
        (fun r => (moveR r).relabel (Sum.inl ∘ Sum.inl))
        (fun r => (moveL r).relabel (Sum.inl ∘ Sum.inl))
        (.var (.inr ())) (c.relabel (Sum.inl ∘ Sum.inl))).not) ⊓
    optBoolAt L (h.relabel Sum.inl)
      (fun r => (cellPres r).relabel Sum.inl) (fun r => (cellBit r).relabel Sum.inl)
      (.var (.inr ())) sym)) ⊔
  (match sym with
   | none =>
     Formula.iAlls Unit (
       (le L (t.relabel Sum.inl) (.var (.inr ()))).not.imp
       (tapePosEqNat L B (h.relabel Sum.inl)
         (fun r => (moveR r).relabel Sum.inl) (fun r => (moveL r).relabel Sum.inl)
         (.var (.inr ())) (c.relabel Sum.inl)).not)
   | some _ => ⊥)

/-- Reconstruct the tape contents at step `t` from a sequence of positions and writes. -/
private def replayTape (pos : ℕ → ℤ) (write : ℕ → Option Bool) : ℕ → ℤ → Option Bool
  | 0 => fun _ => none
  | t + 1 => Function.update (replayTape pos write t) (pos t) (write t)

/-- `replayTape` at `(t, z)` is determined by the last `s < t` with `pos s = z`, or `none`. -/
private theorem replayTape_eq_iff (pos : ℕ → ℤ) (write : ℕ → Option Bool) (t : ℕ) (z : ℤ)
    (sym : Option Bool) :
    replayTape pos write t z = sym ↔
      (∃ s < t, pos s = z ∧ (∀ u, s < u → u < t → pos u ≠ z) ∧ write s = sym) ∨
      ((∀ s < t, pos s ≠ z) ∧ sym = none) := by
  induction t with
  | zero =>
    simp only [replayTape, Nat.not_lt_zero, false_and, exists_false, false_or, IsEmpty.forall_iff,
      implies_true, true_and, eq_comm]
  | succ t ih =>
    simp only [replayTape]
    by_cases hz : z = pos t
    · rw [hz, Function.update_self]
      constructor
      · intro h
        exact Or.inl ⟨t, Nat.lt_succ_self t, rfl, fun u hu1 hu2 => by omega, h⟩
      · rintro (⟨s, hs, hps, hlast, hws⟩ | ⟨hnone, _⟩)
        · have hst : s = t := by
            by_contra hne
            exact hlast t (by omega) (Nat.lt_succ_self t) rfl
          exact hst ▸ hws
        · exact absurd rfl (hnone t (Nat.lt_succ_self t))
    · rw [Function.update_of_ne hz, ih]
      constructor
      · rintro (⟨s, hs, hps, hlast, hws⟩ | ⟨hnone, hsym⟩)
        · refine Or.inl ⟨s, Nat.lt_succ_of_lt hs, hps, fun u hu1 hu2 => ?_, hws⟩
          by_cases hut : u = t
          · exact hut ▸ Ne.symm hz
          · exact hlast u hu1 (by omega)
        · refine Or.inr ⟨fun s hs => ?_, hsym⟩
          by_cases hst : s = t
          · exact hst ▸ Ne.symm hz
          · exact hnone s (by omega)
      · rintro (⟨s, hs, hps, hlast, hws⟩ | ⟨hnone, hsym⟩)
        · have hst : s < t := by
            by_contra hge
            have : s = t := by omega
            exact hz (this ▸ hps).symm
          exact Or.inl ⟨s, hst, hps, fun u hu1 hu2 => hlast u hu1 (Nat.lt_succ_of_lt hu2), hws⟩
        · exact Or.inr ⟨fun s hs => hnone s (Nat.lt_succ_of_lt hs), hsym⟩

/-- Head position at step `s` decoded from packed `moveR`/`moveL` streams. -/
private def tapePosOf {B : ℕ} (h : ℕ) (moveR moveL : Fin B → ℕ) (s : ℕ) : ℤ :=
  (packedPrefixCountVal h moveR s : ℤ) - (packedPrefixCountVal h moveL s : ℤ)

/-- Generic realization lemma unifying `lastTapeWrite` and `cellAtNat`: given a 1-step predicate
`posAt1`/`posAt2` checking `pos s = target`, the last-write disjunction equals `replayTape`. -/
private theorem realize_lastWriteFormula {L : Language} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    {B : ℕ} {α : Type*} (h : (language L).Term α)
    (cellPres cellBit : Fin B → (language L).Term α)
    (t : (language L).Term α) (sym : Option Bool) (v : α → Fin n)
    (pos : ℕ → ℤ) (target : ℤ)
    (posAt1 : (language L).Formula (α ⊕ Unit))
    (posAt2 : (language L).Formula ((α ⊕ Unit) ⊕ Unit))
    (hpos1 : ∀ (u : Unit → Fin n), (u ()).val < (t.realize v).val →
      (posAt1.Realize (Sum.elim v u) ↔ pos (u ()).val = target))
    (hpos2 : ∀ (u₁ u₂ : Unit → Fin n), (u₂ ()).val < (t.realize v).val →
      (posAt2.Realize (Sum.elim (Sum.elim v u₁) u₂) ↔ pos (u₂ ()).val = target)) :
    ((Formula.iExs Unit (
      (le L (t.relabel Sum.inl) (.var (.inr ()))).not ⊓
      posAt1 ⊓
      Formula.iAlls Unit (
        ((le L (.var (.inr ())) (.var (.inl (.inr ())))).not ⊓
         (le L (t.relabel (Sum.inl ∘ Sum.inl)) (.var (.inr ()))).not).imp
        posAt2.not) ⊓
      optBoolAt L (h.relabel Sum.inl)
        (fun r => (cellPres r).relabel Sum.inl) (fun r => (cellBit r).relabel Sum.inl)
        (.var (.inr ())) sym)) ⊔
    (match sym with
     | none =>
       Formula.iAlls Unit (
         (le L (t.relabel Sum.inl) (.var (.inr ()))).not.imp posAt1.not)
     | some _ => ⊥)).Realize v ↔
      replayTape pos
        (readOptBool (h.realize v).val (fun r => ((cellPres r).realize v).val)
          (fun r => ((cellBit r).realize v).val))
        (t.realize v).val target = sym := by
  rw [replayTape_eq_iff, Formula.realize_sup]
  refine or_congr ?_ ?_
  · fo_simp [not_le, and_assoc]
    constructor
    · rintro ⟨s, hst, hsp, hlast, hwr⟩
      rw [hpos1 s hst] at hsp
      rw [realize_optBoolAt] at hwr
      fo_simp at hwr
      refine ⟨(s ()).val, hst, hsp, fun u hu1 hu2 => ?_, hwr⟩
      have hun : u < n := lt_trans hu2 (t.realize v).isLt
      have := hlast (fun _ => ⟨u, hun⟩) ⟨hu1, hu2⟩
      rwa [hpos2 s (fun _ => ⟨u, hun⟩) hu2] at this
    · rintro ⟨s, hst, hsp, hlast, hwr⟩
      have hsn : s < n := lt_trans hst (t.realize v).isLt
      refine ⟨fun _ => ⟨s, hsn⟩, hst, (hpos1 _ hst).mpr hsp, fun u ⟨hu1, hu2⟩ => ?_, ?_⟩
      · rw [hpos2 _ u hu2]
        exact hlast (u ()).val hu1 hu2
      · rw [realize_optBoolAt]
        fo_simp
        exact hwr
  · cases sym with
    | some _ => simp only [Formula.realize_bot, reduceCtorEq, and_false]
    | none =>
      fo_simp [not_le]
      constructor
      · intro hall s hst
        have hsn : s < n := lt_trans hst (t.realize v).isLt
        have := hall (fun _ => ⟨s, hsn⟩) hst
        rwa [hpos1 _ hst] at this
      · intro hall s hst
        rw [hpos1 s hst]
        exact hall (s ()).val hst

/-- Realization of `lastTapeWrite` equals `replayTape` at `(t, pos t)`. -/
private theorem realize_lastTapeWrite {L : Language} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    {B : ℕ} {α : Type*} (h : (language L).Term α)
    (moveR moveL cellPres cellBit : Fin B → (language L).Term α)
    (t : (language L).Term α) (sym : Option Bool) (v : α → Fin n)
    (hhpos : 0 < (h.realize v).val) (hpow : 2 ^ (h.realize v).val < n)
    (h2space : 2 * (B * (h.realize v).val) < n)
    (ht : (t.realize v).val ≤ B * (h.realize v).val) :
    (lastTapeWrite L B h moveR moveL cellPres cellBit t sym).Realize v ↔
      replayTape
        (tapePosOf (h.realize v).val (fun r => ((moveR r).realize v).val)
          (fun r => ((moveL r).realize v).val))
        (readOptBool (h.realize v).val (fun r => ((cellPres r).realize v).val)
          (fun r => ((cellBit r).realize v).val))
        (t.realize v).val
        (tapePosOf (h.realize v).val (fun r => ((moveR r).realize v).val)
          (fun r => ((moveL r).realize v).val) (t.realize v).val) = sym := by
  rw [lastTapeWrite.eq_def]
  refine realize_lastWriteFormula h cellPres cellBit t sym v _ _ _ _ (fun u hu => ?_)
    (fun u₁ u₂ hu => ?_)
  · rw [realize_sameTapePos _ _ _ _ _ _ (by fo_simp; exact hhpos) (by fo_simp; exact hpow)
      (by fo_simp; exact h2space) (by fo_simp; exact le_trans hu.le ht) (by fo_simp; exact ht)]
    fo_simp [tapePosOf]
  · rw [realize_sameTapePos _ _ _ _ _ _ (by fo_simp; exact hhpos) (by fo_simp; exact hpow)
      (by fo_simp; exact h2space) (by fo_simp; exact le_trans hu.le ht) (by fo_simp; exact ht)]
    fo_simp [tapePosOf]

/-- Realization of `cellAtNat` equals `replayTape` at `(t, c)`. -/
private theorem realize_cellAtNat {L : Language} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    {B : ℕ} {α : Type*} (h : (language L).Term α)
    (moveR moveL cellPres cellBit : Fin B → (language L).Term α)
    (t c : (language L).Term α) (sym : Option Bool) (v : α → Fin n)
    (hhpos : 0 < (h.realize v).val) (hpow : 2 ^ (h.realize v).val < n)
    (hspace : B * (h.realize v).val < n)
    (ht : (t.realize v).val ≤ B * (h.realize v).val) :
    (cellAtNat L B h moveR moveL cellPres cellBit t c sym).Realize v ↔
      replayTape
        (tapePosOf (h.realize v).val (fun r => ((moveR r).realize v).val)
          (fun r => ((moveL r).realize v).val))
        (readOptBool (h.realize v).val (fun r => ((cellPres r).realize v).val)
          (fun r => ((cellBit r).realize v).val))
        (t.realize v).val ((c.realize v).val : ℤ) = sym := by
  rw [cellAtNat.eq_def]
  refine realize_lastWriteFormula h cellPres cellBit t sym v _ _ _ _ (fun u hu => ?_)
    (fun u₁ u₂ hu => ?_)
  · rw [realize_tapePosEqNat _ _ _ _ _ _ (by fo_simp; exact hhpos) (by fo_simp; exact hpow)
      (by fo_simp; exact hspace) (by fo_simp; exact le_trans hu.le ht)]
    fo_simp [tapePosOf]
  · rw [realize_tapePosEqNat _ _ _ _ _ _ (by fo_simp; exact hhpos) (by fo_simp; exact hpow)
      (by fo_simp; exact hspace) (by fo_simp; exact le_trans hu.le ht)]
    fo_simp [tapePosOf]

/-- Finite disjunction sentence over all words of length `2 ≤ n < N₀` belonging to `A`. -/
private noncomputable def smallWordFormula (A : Set (List Bool)) (N₀ : ℕ) :
    (language (wordLanguage Bool)).Sentence :=
  letI := Classical.propDecidable
  Formula.iSup fun n : Fin N₀ =>
    if 2 ≤ n.val then
      Formula.iSup fun w : Fin n.val → Bool =>
        if List.ofFn w ∈ A then
          natEq (wordLanguage Bool) (n.val - 1) (max (wordLanguage Bool)) ⊓
          Formula.iInf fun i : Fin n.val =>
            Formula.iExs Unit (
              natEq (wordLanguage Bool) i.val (.var (.inr ())) ⊓
              Relations.formula₁
                ((LHom.sumInl : wordLanguage Bool →ᴸ language (wordLanguage Bool)).onRelation
                  (wordLanguage.letterSymb (w i)))
                (.var (.inr ())))
        else ⊥
    else ⊥

/-- `smallWordFormula A N₀` holds on `ofWord w hw` iff `w.length < N₀` and `w ∈ A`. -/
private theorem realize_smallWordFormula (A : Set (List Bool)) (N₀ : ℕ) (w : List Bool)
    (hw : 2 ≤ w.length) :
    (smallWordFormula A N₀).Realize (ofWord w hw) ↔ w.length < N₀ ∧ w ∈ A := by
  classical
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  change Formula.Realize (smallWordFormula A N₀) (default : Empty → Fin w.length) ↔ _
  fo_simp [smallWordFormula]
  constructor
  · rintro ⟨n, h⟩
    split_ifs at h with hn2
    · fo_simp at h
      obtain ⟨f, hf⟩ := h
      split_ifs at hf with hfA
      · fo_simp at hf
        obtain ⟨hmax, hpos⟩ := hf
        have hlen : w.length = n.val := by omega
        have heq : List.ofFn f = w := by
          refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i hi _ => ?_
          rw [List.getElem_ofFn]
          obtain ⟨u, hu, hlet⟩ := hpos ⟨i, by omega⟩
          rw [LHom.map_onRelation] at hlet
          have hlet' : w[u ()] = f ⟨i, by omega⟩ :=
            (wordStructure.relMap_letterSymb w (f ⟨i, by omega⟩) _).mp hlet
          have hui : (u ()).val = i := hu
          rw [← hlet']
          simp only [Fin.getElem_fin, hui]
        exact ⟨hlen ▸ n.isLt, heq ▸ hfA⟩
      · exact False.elim hf
    · exact False.elim h
  · rintro ⟨hlt, hwA⟩
    refine ⟨⟨w.length, hlt⟩, ?_⟩
    simp only [hw, ↓reduceIte]
    fo_simp
    let f : Fin w.length → Bool := fun i => w[i]
    have hof : List.ofFn f = w := List.ofFn_getElem
    refine ⟨f, ?_⟩
    simp only [hof, hwA, ↓reduceIte]
    fo_simp
    refine fun i => ⟨fun _ => i, rfl, ?_⟩
    rw [LHom.map_onRelation]
    exact (wordStructure.relMap_letterSymb w (f i) _).mpr rfl

/-- Sentence asserting `N₀ ≤ w.length` on `ofWord w hw`. -/
private noncomputable def largeLengthSentence (N₀ : ℕ) : (language (wordLanguage Bool)).Sentence :=
  (ltNat (wordLanguage Bool) (N₀ - 1) (max (wordLanguage Bool))).not

/-- `largeLengthSentence N₀` holds on `ofWord w hw` iff `N₀ ≤ w.length` (for `1 ≤ N₀`). -/
private theorem realize_largeLengthSentence {N₀ : ℕ} (hN : 1 ≤ N₀) (w : List Bool)
    (hw : 2 ≤ w.length) :
    (largeLengthSentence N₀).Realize (ofWord w hw) ↔ N₀ ≤ w.length := by
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  change Formula.Realize (largeLengthSentence N₀) (default : Empty → Fin w.length) ↔ _
  fo_simp [largeLengthSentence]
  omega

/-- Elementary growth bound: `2 * B * m + 2 < 2 ^ m` for `m ≥ 2 * B + 4`. -/
private theorem two_mul_add_two_lt_two_pow (B m : ℕ) (hm : 2 * B + 4 ≤ m) :
    2 * B * m + 2 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    induction B with
    | zero => decide
    | succ B ih =>
      have h1 : 2 * (B + 1) + 4 = (2 * B + 4) + 2 := by omega
      rw [h1, pow_add]
      have h2 : 2 ^ 2 = 4 := by decide
      rw [h2]
      have h3 : (2 * B + 4) ≤ 2 ^ (2 * B + 4) := Nat.lt_two_pow_self.le
      nlinarith
  | succ m hm ih =>
    rw [pow_succ]
    have h4 : 2 * B ≤ 2 ^ m := by
      have : 2 * B < m := by omega
      exact lt_trans this Nat.lt_two_pow_self |>.le
    nlinarith

/-- Explicit threshold `N₀ ≥ 5` such that for all `n ≥ N₀`, letting `h = Nat.log2 (n - 1)`,
we have `2 ≤ h`, `2 ^ h < n`, `Nat.log2 n + 1 ≤ 2 * h`, and `2 * (B * h) + 2 < n`. -/
private theorem exists_large_threshold (B : ℕ) :
    ∃ N₀ : ℕ, 5 ≤ N₀ ∧ ∀ n ≥ N₀,
      let h := Nat.log2 (n - 1)
      2 ≤ h ∧ 2 ^ h < n ∧ Nat.log2 n + 1 ≤ 2 * h ∧ 2 * (B * h) + 2 < n := by
  have h16 : 16 ≤ 2 ^ (2 * B + 4) := by
    have : 2 ^ 4 ≤ 2 ^ (2 * B + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨2 ^ (2 * B + 4) + 1, by omega, fun n hn => ?_⟩
  intro h
  have hn1 : n - 1 ≠ 0 := by omega
  have hhge : 2 * B + 4 ≤ h := (Nat.le_log2 hn1).mpr (by omega)
  have h2h : 2 ^ h ≤ n - 1 := Nat.log2_self_le hn1
  have hlt : n - 1 < 2 ^ (h + 1) := (Nat.log2_lt hn1).mp (by omega)
  have hlogn : Nat.log2 n ≤ h + 1 := by
    by_cases hn0 : n = 0
    · omega
    · exact Nat.le_of_lt_succ ((Nat.log2_lt hn0).mpr (by rw [pow_succ]; omega))
  have hbound := two_mul_add_two_lt_two_pow B h hhge
  refine ⟨by omega, by omega, by omega, ?_⟩
  have : 2 * (B * h) = 2 * B * h := by ring
  omega

end LogTimeFO

/-! ### `BoundedAltLogTime ⊆ LH` via constant-alternation packed-trace simulation -/

section MachineToFO

open LogTimeFO

variable {k : ℕ} {State : Type} [Finite State] (M : RandomAccessAltMachine k State)

/-- Tape indices: `inl ()` is the index tape, `inr i` is work tape `i`. -/
private abbrev TapeIdx (k : ℕ) := Unit ⊕ Fin k

/-- Channels stored in a packed trace of `B` words of `h` bits each:
* `stateBit b`: bit `b` of the state index (`Fin S`),
* `tapeMoveR t`, `tapeMoveL t`: head movement bits `+1` / `-1` for each tape `t : TapeIdx k`,
* `tapeWritePres t`, `tapeWriteBit t`: written symbol (`Option Bool`) on each tape `t`,
* `choice`: alternating branch bit at each step,
* `inPres`, `inBit`: queried random-access input bit `x[addr]?` at each step. -/
private inductive TraceChan (k S : ℕ) where
  | stateBit (b : Fin S)
  | tapeMoveR (t : TapeIdx k)
  | tapeMoveL (t : TapeIdx k)
  | tapeWritePres (t : TapeIdx k)
  | tapeWriteBit (t : TapeIdx k)
  | choice
  | inPres
  | inBit
  deriving DecidableEq

private instance (k S : ℕ) : Fintype (TraceChan k S) :=
  Fintype.ofEquiv
    (Fin S ⊕ (TapeIdx k ⊕ TapeIdx k ⊕ TapeIdx k ⊕ TapeIdx k) ⊕ Fin 3)
    { toFun
        | .inl b => .stateBit b
        | .inr (.inl (.inl t)) => .tapeMoveR t
        | .inr (.inl (.inr (.inl t))) => .tapeMoveL t
        | .inr (.inl (.inr (.inr (.inl t)))) => .tapeWritePres t
        | .inr (.inl (.inr (.inr (.inr t)))) => .tapeWriteBit t
        | .inr (.inr 0) => .choice
        | .inr (.inr 1) => .inPres
        | .inr (.inr 2) => .inBit
      invFun
        | .stateBit b => .inl b
        | .tapeMoveR t => .inr (.inl (.inl t))
        | .tapeMoveL t => .inr (.inl (.inr (.inl t)))
        | .tapeWritePres t => .inr (.inl (.inr (.inr (.inl t))))
        | .tapeWriteBit t => .inr (.inl (.inr (.inr (.inr t))))
        | .choice => .inr (.inr 0)
        | .inPres => .inr (.inr 1)
        | .inBit => .inr (.inr 2)
      left_inv := by
        rintro (b | ((t | (t | (t | t))) | i))
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · fin_cases i <;> rfl
      right_inv := by
        rintro (b | t | t | t | t | _ | _ | _) <;> rfl }

/-- Variable type for a packed trace of `B` words per channel. -/
private abbrev TraceVar (k S B : ℕ) := TraceChan k S × Fin B

private noncomputable def traceStream {α : Type*} {k S B : ℕ}
    (tr : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (ch : TraceChan k S) : Fin B → (language (wordLanguage Bool)).Term α :=
  fun r => tr (ch, r)

/-- Formula asserting that step `s` of trace `tr` has control state `q`. -/
private noncomputable def stateAtFormula {α : Type*} {Q S B : ℕ}
    (eState : State ≃ Fin Q)
    (h : (language (wordLanguage Bool)).Term α)
    (tr : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (s : (language (wordLanguage Bool)).Term α) (q : State) :
    (language (wordLanguage Bool)).Formula α :=
  Formula.iInf fun b : Fin S =>
    if (eState q).val.testBit b.val then
      packedBit (wordLanguage Bool) h (traceStream tr (.stateBit b)) s
    else
      (packedBit (wordLanguage Bool) h (traceStream tr (.stateBit b)) s).not

omit [Finite State] in
private theorem realize_stateAtFormula {n Q S B : ℕ} [Fact (2 ≤ n)]
    [(wordLanguage Bool).Structure (Fin n)] {α : Type*}
    (eState : State ≃ Fin Q)
    (h : (language (wordLanguage Bool)).Term α)
    (tr : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (s : (language (wordLanguage Bool)).Term α) (q : State) (v : α → Fin n) :
    (stateAtFormula (k := k) eState h tr s q).Realize v ↔
      ∀ b : Fin S,
        readPackedBit (h.realize v).val
          (fun r => ((tr (.stateBit b, r)).realize v).val) (s.realize v).val =
          (eState q).val.testBit b.val := by
  fo_simp [stateAtFormula]
  refine forall_congr' fun b => ?_
  cases htb : (eState q).val.testBit b.val
  · simp only [Bool.false_eq_true, ↓reduceIte, Formula.realize_not, realize_packedBit_iff,
      traceStream]
    exact Bool.eq_false_iff.symm
  · simp only [↓reduceIte, realize_packedBit_iff, traceStream]

/-- Formula asserting that step `s` has a state of the given `AltStateKind`. -/
private noncomputable def kindAtFormula {α : Type*} {Q S B : ℕ}
    (eState : State ≃ Fin Q)
    (h : (language (wordLanguage Bool)).Term α)
    (tr : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (s : (language (wordLanguage Bool)).Term α) (kd : AltStateKind) :
    (language (wordLanguage Bool)).Formula α :=
  letI : Fintype State := Fintype.ofFinite State
  Formula.iSup fun q : State =>
    if M.kind q = kd then stateAtFormula (k := k) eState h tr s q else ⊥

/-- Formula asserting that the direction channel `(moveR, moveL)` at step `s` matches `d :
SignType`. -/
private noncomputable def dirAtFormula {α : Type*} {S B : ℕ}
    (h : (language (wordLanguage Bool)).Term α)
    (tr : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (tp : TapeIdx k) (s : (language (wordLanguage Bool)).Term α) :
    SignType → (language (wordLanguage Bool)).Formula α
  | .pos => packedBit (wordLanguage Bool) h (traceStream tr (.tapeMoveR tp)) s ⊓
      (packedBit (wordLanguage Bool) h (traceStream tr (.tapeMoveL tp)) s).not
  | .neg => (packedBit (wordLanguage Bool) h (traceStream tr (.tapeMoveR tp)) s).not ⊓
      packedBit (wordLanguage Bool) h (traceStream tr (.tapeMoveL tp)) s
  | .zero => (packedBit (wordLanguage Bool) h (traceStream tr (.tapeMoveR tp)) s).not ⊓
      (packedBit (wordLanguage Bool) h (traceStream tr (.tapeMoveL tp)) s).not

private theorem realize_dirAtFormula {n S B : ℕ} [Fact (2 ≤ n)]
    [(wordLanguage Bool).Structure (Fin n)] {α : Type*}
    (h : (language (wordLanguage Bool)).Term α)
    (tr : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (tp : TapeIdx k) (s : (language (wordLanguage Bool)).Term α) (d : SignType) (v : α → Fin n) :
    (dirAtFormula (k := k) h tr tp s d).Realize v ↔
      readPackedBit (h.realize v).val (fun r => ((tr (.tapeMoveR tp, r)).realize v).val)
          (s.realize v).val = decide (d = .pos) ∧
      readPackedBit (h.realize v).val (fun r => ((tr (.tapeMoveL tp, r)).realize v).val)
          (s.realize v).val = decide (d = .neg) := by
  cases d with
  | zero =>
    simp only [dirAtFormula, Formula.realize_inf, Formula.realize_not, realize_packedBit_iff,
      traceStream, show decide (SignType.zero = .pos) = false from rfl,
      show decide (SignType.zero = .neg) = false from rfl, Bool.eq_false_iff, ne_eq]
  | neg =>
    simp only [dirAtFormula, Formula.realize_inf, Formula.realize_not, realize_packedBit_iff,
      traceStream, show decide (SignType.neg = .pos) = false from rfl]
    exact and_congr Bool.eq_false_iff.symm Iff.rfl
  | pos =>
    simp only [dirAtFormula, Formula.realize_inf, Formula.realize_not, realize_packedBit_iff,
      traceStream, show decide (SignType.pos = .neg) = false from rfl]
    exact and_congr Iff.rfl Bool.eq_false_iff.symm

/-- Formula asserting that the random-access input query at step `s` (reading the index tape of `tr`
at step `s` and querying the word structure `w`) agrees with `(inPres, inBit)` at step `s`. -/
private noncomputable def indexQueryFormula {α : Type*} {S B : ℕ}
    (h : (language (wordLanguage Bool)).Term α)
    (tr : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (s : (language (wordLanguage Bool)).Term α) :
    (language (wordLanguage Bool)).Formula α :=
  Formula.iExs Unit (
    -- `L` (`var (.inr ())`) is the first blank index cell `≥ 0` at step `s`.
    cellAtNat (wordLanguage Bool) B (h.relabel Sum.inl)
      (fun r => (tr (.tapeMoveR (.inl ()), r)).relabel Sum.inl)
      (fun r => (tr (.tapeMoveL (.inl ()), r)).relabel Sum.inl)
      (fun r => (tr (.tapeWritePres (.inl ()), r)).relabel Sum.inl)
      (fun r => (tr (.tapeWriteBit (.inl ()), r)).relabel Sum.inl)
      (s.relabel Sum.inl) (.var (.inr ())) none ⊓
    Formula.iAlls Unit (
      (le (wordLanguage Bool) (.var (.inl (.inr ()))) (.var (.inr ()))).not.imp
      (cellAtNat (wordLanguage Bool) B (h.relabel (Sum.inl ∘ Sum.inl))
        (fun r => (tr (.tapeMoveR (.inl ()), r)).relabel (Sum.inl ∘ Sum.inl))
        (fun r => (tr (.tapeMoveL (.inl ()), r)).relabel (Sum.inl ∘ Sum.inl))
        (fun r => (tr (.tapeWritePres (.inl ()), r)).relabel (Sum.inl ∘ Sum.inl))
        (fun r => (tr (.tapeWriteBit (.inl ()), r)).relabel (Sum.inl ∘ Sum.inl))
        (s.relabel (Sum.inl ∘ Sum.inl)) (.var (.inr ())) none).not) ⊓
    -- Either `∃ a < n` whose bits match the length-`L` index tape and `w[a]` matches `(inPres,
    -- inBit)`,
    -- or no such `a < n` exists and `(inPres, inBit) = none`.
    let addrEq : (language (wordLanguage Bool)).Formula ((α ⊕ Unit) ⊕ Unit) :=
      Formula.iAlls Unit (
        (bit (wordLanguage Bool) (.var (.inl (.inr ()))) (.var (.inr ()))).iff (
          (le (wordLanguage Bool) (.var (.inl (.inl (.inr ())))) (.var (.inr ()))).not ⊓
          cellAtNat (wordLanguage Bool) B (h.relabel (Sum.inl ∘ Sum.inl ∘ Sum.inl))
            (fun r => (tr (.tapeMoveR (.inl ()), r)).relabel (Sum.inl ∘ Sum.inl ∘ Sum.inl))
            (fun r => (tr (.tapeMoveL (.inl ()), r)).relabel (Sum.inl ∘ Sum.inl ∘ Sum.inl))
            (fun r => (tr (.tapeWritePres (.inl ()), r)).relabel (Sum.inl ∘ Sum.inl ∘ Sum.inl))
            (fun r => (tr (.tapeWriteBit (.inl ()), r)).relabel (Sum.inl ∘ Sum.inl ∘ Sum.inl))
            (s.relabel (Sum.inl ∘ Sum.inl ∘ Sum.inl)) (.var (.inr ())) (some true)))
    (Formula.iExs Unit (
      addrEq ⊓
      ((Relations.formula₁
          ((LHom.sumInl : wordLanguage Bool →ᴸ language (wordLanguage Bool)).onRelation
            (wordLanguage.letterSymb true))
          (.var (.inr ())) ⊓
        optBoolAt (wordLanguage Bool) (h.relabel (Sum.inl ∘ Sum.inl))
          (fun r => (tr (.inPres, r)).relabel (Sum.inl ∘ Sum.inl))
          (fun r => (tr (.inBit, r)).relabel (Sum.inl ∘ Sum.inl))
          (s.relabel (Sum.inl ∘ Sum.inl)) (some true)) ⊔
       (Relations.formula₁
          ((LHom.sumInl : wordLanguage Bool →ᴸ language (wordLanguage Bool)).onRelation
            (wordLanguage.letterSymb false))
          (.var (.inr ())) ⊓
        optBoolAt (wordLanguage Bool) (h.relabel (Sum.inl ∘ Sum.inl))
          (fun r => (tr (.inPres, r)).relabel (Sum.inl ∘ Sum.inl))
          (fun r => (tr (.inBit, r)).relabel (Sum.inl ∘ Sum.inl))
          (s.relabel (Sum.inl ∘ Sum.inl)) (some false))))) ⊔
    ((Formula.iExs Unit addrEq).not ⊓
      optBoolAt (wordLanguage Bool) (h.relabel Sum.inl)
        (fun r => (tr (.inPres, r)).relabel Sum.inl)
        (fun r => (tr (.inBit, r)).relabel Sum.inl)
        (s.relabel Sum.inl) none))

/-- One-step transition legality formula at step `s` (`s + 1 = s'`), checking state transition,
read symbols, written symbols, head movements, and the random-access input query. -/
private noncomputable def stepValidFormula {α : Type*} {Q S B : ℕ}
    (eState : State ≃ Fin Q)
    (h : (language (wordLanguage Bool)).Term α)
    (tr : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (s s' : (language (wordLanguage Bool)).Term α) :
    (language (wordLanguage Bool)).Formula α :=
  letI : Fintype State := Fintype.ofFinite State
  indexQueryFormula (k := k) h tr s ⊓
  Formula.iSup fun q : State =>
    Formula.iSup fun ib : Option Bool =>
      Formula.iSup fun idxSym : Option Bool =>
        Formula.iSup fun wSyms : Fin k → Option Bool =>
          Formula.iSup fun b : Bool =>
            let act := M.tr q ib idxSym wSyms b
            stateAtFormula (k := k) eState h tr s q ⊓
            optBoolAt (wordLanguage Bool) h (traceStream tr .inPres) (traceStream tr .inBit) s ib ⊓
            (if b then packedBit (wordLanguage Bool) h (traceStream tr .choice) s
             else (packedBit (wordLanguage Bool) h (traceStream tr .choice) s).not) ⊓
            lastTapeWrite (wordLanguage Bool) B h
              (traceStream tr (.tapeMoveR (.inl ()))) (traceStream tr (.tapeMoveL (.inl ())))
              (traceStream tr (.tapeWritePres (.inl ()))) (traceStream tr (.tapeWriteBit (.inl ())))
              s idxSym ⊓
            (Formula.iInf fun i : Fin k =>
              lastTapeWrite (wordLanguage Bool) B h
                (traceStream tr (.tapeMoveR (.inr i))) (traceStream tr (.tapeMoveL (.inr i)))
                (traceStream tr (.tapeWritePres (.inr i))) (traceStream tr (.tapeWriteBit (.inr i)))
                s (wSyms i)) ⊓
            stateAtFormula (k := k) eState h tr s' act.nextState ⊓
            dirAtFormula (k := k) h tr (.inl ()) s act.indexDir ⊓
            optBoolAt (wordLanguage Bool) h
              (traceStream tr (.tapeWritePres (.inl ()))) (traceStream tr (.tapeWriteBit (.inl ())))
              s act.indexWrite ⊓
            (Formula.iInf fun i : Fin k =>
              dirAtFormula (k := k) h tr (.inr i) s (act.workDir i) ⊓
              optBoolAt (wordLanguage Bool) h
                (traceStream tr (.tapeWritePres (.inr i))) (traceStream tr (.tapeWriteBit (.inr i)))
                s (act.workWrite i))

/-- Agreement of two packed traces `tr₁` and `tr₂` on all steps `s < tPrev` and on the state at
step `tPrev`. -/
private noncomputable def traceAgreeFormula {α : Type*} {S B : ℕ}
    (h : (language (wordLanguage Bool)).Term α)
    (tPrev : (language (wordLanguage Bool)).Term α)
    (tr₁ tr₂ : TraceVar k S B → (language (wordLanguage Bool)).Term α) :
    (language (wordLanguage Bool)).Formula α :=
  Formula.iAlls Unit (
    (le (wordLanguage Bool) (tPrev.relabel Sum.inl) (.var (.inr ()))).not.imp
      (Formula.iInf fun ch : TraceChan k S =>
        (packedBit (wordLanguage Bool) (h.relabel Sum.inl)
          (fun r => (tr₁ (ch, r)).relabel Sum.inl) (.var (.inr ()))).iff
        (packedBit (wordLanguage Bool) (h.relabel Sum.inl)
          (fun r => (tr₂ (ch, r)).relabel Sum.inl) (.var (.inr ()))))) ⊓
  Formula.iInf fun b : Fin S =>
    (packedBit (wordLanguage Bool) h (traceStream tr₁ (.stateBit b)) tPrev).iff
    (packedBit (wordLanguage Bool) h (traceStream tr₂ (.stateBit b)) tPrev)

/-- Validity of extending `(tPrev, trPrev)` through a single phase in mode `mode`
(`false` = existential, `true` = universal) to `(tNext, trNext)` with `tPrev ≤ tNext ≤ T`. -/
private noncomputable def validPhaseFormula {α : Type*} {Q S B : ℕ}
    (eState : State ≃ Fin Q)
    (h T : (language (wordLanguage Bool)).Term α)
    (mode : Bool)
    (tPrev : (language (wordLanguage Bool)).Term α)
    (trPrev : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (tNext : (language (wordLanguage Bool)).Term α)
    (trNext : TraceVar k S B → (language (wordLanguage Bool)).Term α) :
    (language (wordLanguage Bool)).Formula α :=
  let phaseKind : AltStateKind := if mode then .universal else .existential
  le (wordLanguage Bool) tPrev tNext ⊓
  le (wordLanguage Bool) tNext T ⊓
  traceAgreeFormula (k := k) h tPrev trPrev trNext ⊓
  Formula.iAlls Unit (
    (le (wordLanguage Bool) (tPrev.relabel Sum.inl) (.var (.inr ())) ⊓
     (le (wordLanguage Bool) (tNext.relabel Sum.inl) (.var (.inr ()))).not).imp (
      kindAtFormula M eState (h.relabel Sum.inl)
        (fun p => (trNext p).relabel Sum.inl) (.var (.inr ())) phaseKind ⊓
      Formula.iExs Unit (
        addEq (wordLanguage Bool) (.var (.inl (.inr ()))) (one (wordLanguage Bool)) (.var (.inr
          ())) ⊓
        stepValidFormula M eState (h.relabel (Sum.inl ∘ Sum.inl))
          (fun p => (trNext p).relabel (Sum.inl ∘ Sum.inl))
          (.var (.inl (.inr ()))) (.var (.inr ()))))) ⊓
  (kindAtFormula M eState h trNext tNext phaseKind).not

/-- Recursive alternating phase formula with `remAlt` remaining alternations, parameterized by
`(h, T, tPrev, trPrev)`. -/
private noncomputable def phaseFormula {Q S B : ℕ} (eState : State ≃ Fin Q) :
    ℕ → Bool → (language (wordLanguage Bool)).Formula (Fin 3 ⊕ TraceVar k S B)
  | 0, mode =>
    let h := Term.var (L := language (wordLanguage Bool)) (α :=
        (Fin 3 ⊕ TraceVar k S B) ⊕ (Unit ⊕ TraceVar k S B)) (.inl (.inl 0))
    let T := Term.var (.inl (.inl 1))
    let tPrev := Term.var (.inl (.inl 2))
    let trPrev := fun p => Term.var (.inl (.inr p))
    let tNext := Term.var (.inr (.inl ()))
    let trNext := fun p => Term.var (.inr (.inr p))
    let valid := validPhaseFormula M eState h T mode tPrev trPrev tNext trNext
    let acc := kindAtFormula M eState h trNext tNext .accept
    if mode then Formula.iAlls (Unit ⊕ TraceVar k S B) (valid.imp acc)
    else Formula.iExs (Unit ⊕ TraceVar k S B) (valid ⊓ acc)
  | remAlt + 1, mode =>
    let h := Term.var (L := language (wordLanguage Bool)) (α :=
        (Fin 3 ⊕ TraceVar k S B) ⊕ (Unit ⊕ TraceVar k S B)) (.inl (.inl 0))
    let T := Term.var (.inl (.inl 1))
    let tPrev := Term.var (.inl (.inl 2))
    let trPrev := fun p => Term.var (.inl (.inr p))
    let tNext := Term.var (.inr (.inl ()))
    let trNext := fun p => Term.var (.inr (.inr p))
    let valid := validPhaseFormula M eState h T mode tPrev trPrev tNext trNext
    let acc := kindAtFormula M eState h trNext tNext .accept
    let nextKind : AltStateKind := if !mode then .universal else .existential
    let cont : (language (wordLanguage Bool)).Formula ((Fin 3 ⊕ TraceVar k S B) ⊕ (Unit ⊕ TraceVar
        k S B)) :=
      (phaseFormula eState remAlt (!mode)).relabel fun
        | .inl 0 => .inl (.inl 0)
        | .inl 1 => .inl (.inl 1)
        | .inl 2 => .inr (.inl ())
        | .inr p => .inr (.inr p)
    let body := acc ⊔ (kindAtFormula M eState h trNext tNext nextKind ⊓ cont)
    if mode then Formula.iAlls (Unit ⊕ TraceVar k S B) (valid.imp body)
    else Formula.iExs (Unit ⊕ TraceVar k S B) (valid ⊓ body)

/-- Top-level `FO(≤, BIT)` sentence simulating `M` for `T = B * h - 1` steps and `alt` alternations
on words of length `n ≥ N₀`. -/
private noncomputable def largeMachineSentence {Q S : ℕ} (eState : State ≃ Fin Q)
    (B alt : ℕ) : (language (wordLanguage Bool)).Sentence :=
  match M.kind M.q₀ with
  | .accept => ⊤
  | .reject => ⊥
  | .existential =>
    Formula.iExs (Fin 3 ⊕ TraceVar k S B) (
      let h : (language (wordLanguage Bool)).Term (Empty ⊕ (Fin 3 ⊕ TraceVar k S B)) :=
        .var (.inr (.inl 0))
      let T : (language (wordLanguage Bool)).Term (Empty ⊕ (Fin 3 ⊕ TraceVar k S B)) :=
        .var (.inr (.inl 1))
      let t0 : (language (wordLanguage Bool)).Term (Empty ⊕ (Fin 3 ⊕ TraceVar k S B)) :=
        .var (.inr (.inl 2))
      let tr0 : TraceVar k S B →
          (language (wordLanguage Bool)).Term (Empty ⊕ (Fin 3 ⊕ TraceVar k S B)) :=
        fun p => .var (.inr (.inr p))
      highestBit (wordLanguage Bool) (max (wordLanguage Bool)) h ⊓
      Formula.iExs Unit (scaleEq (wordLanguage Bool) B (h.relabel Sum.inl) (.var (.inr ())) ⊓
        addEq (wordLanguage Bool) (T.relabel Sum.inl) (one (wordLanguage Bool)) (.var (.inr ()))) ⊓
      t0.equal (zero (wordLanguage Bool)) ⊓
      stateAtFormula (k := k) eState h tr0 t0 M.q₀ ⊓
      (phaseFormula M eState alt false).relabel Sum.inr)
  | .universal =>
    Formula.iExs (Fin 3 ⊕ TraceVar k S B) (
      let h : (language (wordLanguage Bool)).Term (Empty ⊕ (Fin 3 ⊕ TraceVar k S B)) :=
        .var (.inr (.inl 0))
      let T : (language (wordLanguage Bool)).Term (Empty ⊕ (Fin 3 ⊕ TraceVar k S B)) :=
        .var (.inr (.inl 1))
      let t0 : (language (wordLanguage Bool)).Term (Empty ⊕ (Fin 3 ⊕ TraceVar k S B)) :=
        .var (.inr (.inl 2))
      let tr0 : TraceVar k S B →
          (language (wordLanguage Bool)).Term (Empty ⊕ (Fin 3 ⊕ TraceVar k S B)) :=
        fun p => .var (.inr (.inr p))
      highestBit (wordLanguage Bool) (max (wordLanguage Bool)) h ⊓
      Formula.iExs Unit (scaleEq (wordLanguage Bool) B (h.relabel Sum.inl) (.var (.inr ())) ⊓
        addEq (wordLanguage Bool) (T.relabel Sum.inl) (one (wordLanguage Bool)) (.var (.inr ()))) ⊓
      t0.equal (zero (wordLanguage Bool)) ⊓
      stateAtFormula (k := k) eState h tr0 t0 M.q₀ ⊓
      (phaseFormula M eState alt true).relabel Sum.inr)

/-- Extract the step-by-step configuration history along a coin sequence `coins : ℕ → Bool`. -/
private def runAt (input : List Bool) (coins : ℕ → Bool) : ℕ → RandomAccessAltCfg k State
  | 0 => M.initCfg
  | t + 1 => M.next input (coins t) (runAt input coins t)

omit [Finite State] in
private theorem runAt_add (input : List Bool) (coins : ℕ → Bool) (t d : ℕ) :
    runAt M input coins (t + d) =
      M.stepCoins input (List.ofFn fun i : Fin d => coins (t + i.val)) (runAt M input coins t) := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    rw [show t + (d + 1) = (t + 1) + d by omega, ih (t + 1), List.ofFn_succ]
    simp [RandomAccessAltMachine.stepCoins, runAt, Nat.add_assoc, Nat.add_comm 1]

omit [Finite State] in
private theorem runAt_eq_stepCoins (input : List Bool) (coins : ℕ → Bool) (t : ℕ) :
    runAt M input coins t =
      M.stepCoins input (List.ofFn fun i : Fin t => coins i.val) M.initCfg := by
  simpa only [Nat.zero_add, runAt] using runAt_add M input coins 0 t

omit [Finite State] in
private theorem runAt_congr (input : List Bool) {c₁ c₂ : ℕ → Bool} {t : ℕ}
    (hc : ∀ s < t, c₁ s = c₂ s) : runAt M input c₁ t = runAt M input c₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [runAt, ih (fun s hs => hc s (Nat.lt_succ_of_lt hs)), hc t (Nat.lt_succ_self t)]

/-- Predicate saying a packed trace `trVal : TraceVar k S B → Fin n` encodes the exact live
computation `runAt M w coins` on steps `[0, tEnd]`. -/
private def TraceMatchesRun {n Q S B : ℕ} (eState : State ≃ Fin Q)
    (w : List Bool) (h : ℕ) (coins : ℕ → Bool) (tEnd : ℕ)
    (trVal : TraceVar k S B → Fin n) : Prop :=
  (∀ s ≤ tEnd, ∀ b : Fin S,
    readPackedBit h (fun r => (trVal (.stateBit b, r)).val) s =
      (eState (runAt M w coins s).state).val.testBit b.val) ∧
  (∀ s < tEnd,
    ¬ M.IsHalted (runAt M w coins s).state ∧
    let cfg := runAt M w coins s
    let act := M.tr cfg.state (w[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
      (fun i => cfg.workTapes i (cfg.workTapePos i)) (coins s)
    readPackedBit h (fun r => (trVal (.choice, r)).val) s = coins s ∧
    readOptBool h (fun r => (trVal (.inPres, r)).val) (fun r => (trVal (.inBit, r)).val) s =
      w[cfg.indexAddr]? ∧
    readPackedBit h (fun r => (trVal (.tapeMoveR (.inl ()),
      r)).val) s = decide (act.indexDir = .pos) ∧
    readPackedBit h (fun r => (trVal (.tapeMoveL (.inl ()),
      r)).val) s = decide (act.indexDir = .neg) ∧
    readOptBool h (fun r => (trVal (.tapeWritePres (.inl ()), r)).val)
      (fun r => (trVal (.tapeWriteBit (.inl ()), r)).val) s = act.indexWrite ∧
    ∀ i : Fin k,
      readPackedBit h (fun r => (trVal (.tapeMoveR (.inr i),
        r)).val) s = decide (act.workDir i = .pos) ∧
      readPackedBit h (fun r => (trVal (.tapeMoveL (.inr i),
        r)).val) s = decide (act.workDir i = .neg) ∧
      readOptBool h (fun r => (trVal (.tapeWritePres (.inr i), r)).val)
        (fun r => (trVal (.tapeWriteBit (.inr i), r)).val) s = act.workWrite i)

omit [Finite State] in
private theorem traceMatchesRun_pos_and_tapes {n Q S B : ℕ} {eState : State ≃ Fin Q}
    {w : List Bool} {h : ℕ} {coins : ℕ → Bool} {tEnd : ℕ}
    {trVal : TraceVar k S B → Fin n}
    (hmatch : TraceMatchesRun M eState w h coins tEnd trVal) :
    ∀ s ≤ tEnd,
      tapePosOf h (fun r => (trVal (.tapeMoveR (.inl ()), r)).val)
        (fun r => (trVal (.tapeMoveL (.inl ()), r)).val) s =
        (runAt M w coins s).indexPos ∧
      replayTape
        (tapePosOf h (fun r => (trVal (.tapeMoveR (.inl ()), r)).val)
          (fun r => (trVal (.tapeMoveL (.inl ()), r)).val))
        (readOptBool h (fun r => (trVal (.tapeWritePres (.inl ()), r)).val)
          (fun r => (trVal (.tapeWriteBit (.inl ()), r)).val))
        s = (runAt M w coins s).indexTape ∧
      ∀ i : Fin k,
        tapePosOf h (fun r => (trVal (.tapeMoveR (.inr i), r)).val)
          (fun r => (trVal (.tapeMoveL (.inr i), r)).val) s =
          (runAt M w coins s).workTapePos i ∧
        replayTape
          (tapePosOf h (fun r => (trVal (.tapeMoveR (.inr i), r)).val)
            (fun r => (trVal (.tapeMoveL (.inr i), r)).val))
          (readOptBool h (fun r => (trVal (.tapeWritePres (.inr i), r)).val)
            (fun r => (trVal (.tapeWriteBit (.inr i), r)).val))
          s = (runAt M w coins s).workTapes i := by
  intro s hs
  induction s with
  | zero =>
    refine ⟨by simp only [tapePosOf, packedPrefixCountVal, Finset.range_zero, Finset.sum_empty,
        Nat.cast_zero, sub_self, runAt, RandomAccessAltMachine.initCfg],
      rfl, fun i => ⟨by simp only [tapePosOf, packedPrefixCountVal, Finset.range_zero,
        Finset.sum_empty, Nat.cast_zero, sub_self, runAt, RandomAccessAltMachine.initCfg], rfl⟩⟩
  | succ s ih =>
    obtain ⟨hipos, hitape, hwork⟩ := ih (Nat.le_of_succ_le hs)
    obtain ⟨hnhalt, _, _, hidxR, hidxL, hidxW, hwi⟩ := hmatch.2 s hs
    have hdirSign (d : SignType) :
        ((decide (d = .pos)).toNat : ℤ) - ((decide (d = .neg)).toNat : ℤ) = (d : ℤ) := by
      cases d <;> decide
    have hstep : runAt M w coins (s + 1) = M.next w (coins s) (runAt M w coins s) := rfl
    have hkind : M.kind (runAt M w coins s).state = .existential ∨
        M.kind (runAt M w coins s).state = .universal := by
      cases hk : M.kind (runAt M w coins s).state with
      | accept => exact absurd (Or.inl hk) hnhalt
      | reject => exact absurd (Or.inr hk) hnhalt
      | existential => exact Or.inl rfl
      | universal => exact Or.inr rfl
    have hnext_eq : M.next w (coins s) (runAt M w coins s) =
        let cfg := runAt M w coins s
        let act := M.tr cfg.state (w[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
          (fun i => cfg.workTapes i (cfg.workTapePos i)) (coins s)
        { state := act.nextState
          indexTape := Function.update cfg.indexTape cfg.indexPos act.indexWrite
          indexPos := cfg.indexPos + (act.indexDir : ℤ)
          workTapes := fun i => Function.update (cfg.workTapes i) (cfg.workTapePos i)
            (act.workWrite i)
          workTapePos := fun i => cfg.workTapePos i + (act.workDir i : ℤ)
          steps := cfg.steps + 1 } := by
      unfold RandomAccessAltMachine.next
      rcases hkind with hk | hk <;> simp only [hk]
    rw [hstep, hnext_eq]
    dsimp only
    set act := M.tr (runAt M w coins s).state (w[(runAt M w coins s).indexAddr]?)
      ((runAt M w coins s).indexTape (runAt M w coins s).indexPos)
      (fun i => (runAt M w coins s).workTapes i ((runAt M w coins s).workTapePos i)) (coins s)
    refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
    · simp only [tapePosOf] at hipos ⊢
      rw [packedPrefixCountVal_succ, packedPrefixCountVal_succ, Nat.cast_add, Nat.cast_add,
        hidxR, hidxL, ← hipos, ← hdirSign act.indexDir]
      ring
    · simp only [replayTape, hipos, hitape, hidxW]
    · obtain ⟨hwpos, _⟩ := hwork i
      obtain ⟨hwR, hwL, _⟩ := hwi i
      simp only [tapePosOf] at hwpos ⊢
      rw [packedPrefixCountVal_succ, packedPrefixCountVal_succ, Nat.cast_add, Nat.cast_add,
        hwR, hwL, ← hwpos, ← hdirSign (act.workDir i)]
      ring
    · obtain ⟨hwpos, hwtape⟩ := hwork i
      obtain ⟨_, _, hwW⟩ := hwi i
      simp only [replayTape, hwpos, hwtape, hwW]

/-- Channel bit function unpacked from `runAt M w coins`. -/
private def runTraceBit {Q S : ℕ} (eState : State ≃ Fin Q)
    (w : List Bool) (coins : ℕ → Bool) (ch : TraceChan k S) (s : ℕ) : Bool :=
  let cfg := runAt M w coins s
  let act := M.tr cfg.state (w[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
    (fun i => cfg.workTapes i (cfg.workTapePos i)) (coins s)
  match ch with
  | .stateBit b => (eState cfg.state).val.testBit b.val
  | .choice => coins s
  | .inPres => (w[cfg.indexAddr]?).isSome
  | .inBit => (w[cfg.indexAddr]?).getD false
  | .tapeMoveR (.inl ()) => decide (act.indexDir = .pos)
  | .tapeMoveR (.inr i) => decide (act.workDir i = .pos)
  | .tapeMoveL (.inl ()) => decide (act.indexDir = .neg)
  | .tapeMoveL (.inr i) => decide (act.workDir i = .neg)
  | .tapeWritePres (.inl ()) => act.indexWrite.isSome
  | .tapeWritePres (.inr i) => (act.workWrite i).isSome
  | .tapeWriteBit (.inl ()) => act.indexWrite.getD false
  | .tapeWriteBit (.inr i) => (act.workWrite i).getD false

/-- Pack a live computation `runAt M w coins` on `[0, tEnd]` into a concrete `Fin n`-valued trace.
-/
private def packRunTrace {n Q S B : ℕ} (eState : State ≃ Fin Q)
    (w : List Bool) (h : ℕ) (hpow : 2 ^ h < n) (coins : ℕ → Bool) :
    TraceVar k S B → Fin n := fun (ch, r) =>
  ⟨packWords (runTraceBit M eState w coins ch) h B r, lt_trans (packWords_lt ..) hpow⟩

omit [Finite State] in
private theorem readPackedBit_packRunTrace {n Q S B : ℕ} (eState : State ≃ Fin Q)
    (w : List Bool) (h : ℕ) (hpow : 2 ^ h < n) (coins : ℕ → Bool)
    (ch : TraceChan k S) {s : ℕ} (hs : s < B * h) :
    readPackedBit h (fun r => (packRunTrace M (S := S) (B := B) eState w h hpow coins (ch,
      r)).val) s =
      runTraceBit M eState w coins ch s :=
  readPackedBit_packWords (runTraceBit M eState w coins ch) hs

omit [Finite State] in
private theorem traceMatchesRun_packRunTrace {n Q S B : ℕ} (eState : State ≃ Fin Q)
    (w : List Bool) (h : ℕ) (hpow : 2 ^ h < n) (coins : ℕ → Bool) (tEnd : ℕ)
    (ht : tEnd < B * h)
    (hlive : ∀ s < tEnd, ¬ M.IsHalted (runAt M w coins s).state) :
    TraceMatchesRun M (S := S) (B := B) eState w h coins tEnd
      (packRunTrace M (S := S) (B := B) eState w h hpow coins) := by
  have hrb (ch : TraceChan k S) {s : ℕ} (hs : s < B * h) :=
    readPackedBit_packRunTrace M (S := S) (B := B) eState w h hpow coins ch hs
  have hopt (c1 c2 : TraceChan k S) {s : ℕ} (hs : s < B * h) (o : Option Bool)
      (h1 : runTraceBit M eState w coins c1 s = o.isSome)
      (h2 : runTraceBit M eState w coins c2 s = o.getD false) :
      readOptBool h
        (fun r => (packRunTrace M (S := S) (B := B) eState w h hpow coins (c1, r)).val)
        (fun r => (packRunTrace M (S := S) (B := B) eState w h hpow coins (c2, r)).val) s = o := by
    unfold readOptBool
    rw [hrb c1 hs, hrb c2 hs, h1, h2]
    cases o <;> rfl
  refine ⟨fun s hs b => hrb (.stateBit b) (lt_of_le_of_lt hs ht), fun s hs => ?_⟩
  have hsb : s < B * h := lt_trans hs ht
  exact ⟨hlive s hs, hrb .choice hsb, hopt .inPres .inBit hsb _ rfl rfl,
    hrb (.tapeMoveR (.inl ())) hsb, hrb (.tapeMoveL (.inl ())) hsb,
    hopt (.tapeWritePres (.inl ())) (.tapeWriteBit (.inl ())) hsb _ rfl rfl,
    fun i => ⟨hrb (.tapeMoveR (.inr i)) hsb, hrb (.tapeMoveL (.inr i)) hsb,
      hopt (.tapeWritePres (.inr i)) (.tapeWriteBit (.inr i)) hsb _ rfl rfl⟩⟩

omit [Finite State] in
private theorem runAt_steps_le (input : List Bool) (coins : ℕ → Bool) (s : ℕ) :
    (runAt M input coins s).steps ≤ s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih => exact (next_steps_le M input (coins s) _).trans (Nat.add_le_add_right ih 1)

omit [Finite State] in
private theorem runAt_index_support (input : List Bool) (coins : ℕ → Bool) (s : ℕ) :
    (runAt M input coins s).indexPos ≤ (runAt M input coins s).steps ∧
    ∀ z : ℤ, ((runAt M input coins s).steps : ℤ) ≤ z →
      (runAt M input coins s).indexTape z = none := by
  rw [runAt_eq_stepCoins]
  exact stepCoins_index_support M input _ M.initCfg (by simp only [RandomAccessAltMachine.initCfg,
    Nat.cast_zero, le_rfl]) (fun _ _ => rfl)

omit [Finite State] in
/-- Pure arithmetic characterization of the index-tape length `L0` and decoded address
`cfg.indexAddr` at step `s` of `runAt M w coins s`. -/
private theorem indexTape_length_and_addr_iff {w : List Bool} {coins : ℕ → Bool} {s : ℕ}
    (hs : s < w.length) :
    let cfg := runAt M w coins s
    let L0 := (readIndexBits cfg.indexTape (cfg.steps + 1) 0).length
    L0 < w.length ∧
    (∀ L : Fin w.length,
      (cfg.indexTape (L.val : ℤ) = none ∧ ∀ c : Fin w.length,
        c.val < L.val → cfg.indexTape (c.val : ℤ) ≠ none) ↔ L.val = L0) ∧
    (∀ a : Fin w.length,
      (∀ c : Fin w.length, a.val.testBit c.val = true ↔
        c.val < L0 ∧ cfg.indexTape (c.val : ℤ) = some true) ↔ a.val = cfg.indexAddr) := by
  intro cfg L0
  have hsteps_le : cfg.steps ≤ s := runAt_steps_le M w coins s
  have hsupp := (runAt_index_support M w coins s).2
  have hL0_le : L0 ≤ cfg.steps := by
    by_contra hgt
    have h1 := readIndexBits_getElem_eq cfg.indexTape (cfg.steps + 1) 0 cfg.steps (by omega)
    simp only [zero_add] at h1
    rw [hsupp (cfg.steps : ℤ) le_rfl] at h1
    cases h1
  have hL0_lt : L0 < w.length := lt_of_le_of_lt (hL0_le.trans hsteps_le) hs
  have hL0_none : cfg.indexTape (L0 : ℤ) = none := by
    have := readIndexBits_end_eq_none cfg.indexTape (cfg.steps + 1) 0
      ⟨cfg.steps, Nat.lt_succ_self _, by simpa only [zero_add] using hsupp (cfg.steps : ℤ) le_rfl⟩
    simpa only [zero_add] using this
  have hL0_pre (c : ℕ) (hc : c < L0) : cfg.indexTape (c : ℤ) ≠ none := by
    have := readIndexBits_getElem_eq cfg.indexTape (cfg.steps + 1) 0 c hc
    simp only [zero_add] at this
    rw [this]
    exact Option.some_ne_none _
  refine ⟨hL0_lt, fun L => ⟨?_, fun heq => heq ▸ ⟨hL0_none, fun c hc => hL0_pre c.val hc⟩⟩,
    fun a => ?_⟩
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hL0_pre L.val hlt h1
    · exact h2 ⟨L0, hL0_lt⟩ hgt hL0_none
  · have hspec := readIndexBits_spec_unique cfg.indexTape (cfg.steps + 1) L0 (by omega)
      hL0_none hL0_pre
    have hbit (c : ℕ) : cfg.indexAddr.testBit c = true ↔
        c < L0 ∧ cfg.indexTape (c : ℤ) = some true := by
      rw [RandomAccessAltCfg.indexAddr, testBit_lsbValue]
      by_cases hc : c < L0
      · rw [hspec.2 c hc]
        simp only [hc, true_and, Option.some.injEq]
      · rw [List.getD_eq_default _ _ (by omega)]
        simp only [Bool.false_eq_true, hc, false_and]
    refine ⟨fun ha => Nat.eq_of_testBit_eq fun c => Bool.eq_iff_iff.mpr ?_,
      fun ha c => by rw [ha, hbit c.val]⟩
    by_cases hc : c < w.length
    · rw [ha ⟨c, hc⟩, hbit c]
    · have h1 : a.val.testBit c = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt
          (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))))
      have h2 : cfg.indexAddr.testBit c = false := by
        apply Bool.eq_false_iff.mpr
        rw [ne_eq, hbit c]
        rintro ⟨hcl, _⟩
        omega
      simp only [h1, h2]

omit [Finite State] in
/-- Realization of `indexQueryFormula` at arbitrary terms `(hT, trT, sT)` evaluating to
`(h, trVal, s)` on a trace matching `runAt` up to `s`. -/
private theorem realize_indexQueryFormula.{u} {Q S B : ℕ} {eState : State ≃ Fin Q}
    {w : List Bool} (hw : 2 ≤ w.length)
    {h : ℕ} (hhpos : 0 < h) (hpow : 2 ^ h < w.length) (hspace : B * h < w.length)
    {coins : ℕ → Bool} {s : ℕ} (hs : s < B * h)
    {trVal : TraceVar k S B → Fin w.length}
    (hmatch : TraceMatchesRun M eState w h coins s trVal)
    {α : Type u} (hT : (language (wordLanguage Bool)).Term α)
    (trT : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (sT : (language (wordLanguage Bool)).Term α) (v : α → Fin w.length) :
    letI : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
    letI : Fact (2 ≤ w.length) := ⟨hw⟩
    (hT.realize v).val = h → (sT.realize v).val = s → (∀ p, (trT p).realize v = trVal p) →
    ((indexQueryFormula (k := k) hT trT sT).Realize v ↔
      readOptBool h (fun r => (trVal (.inPres, r)).val) (fun r => (trVal (.inBit, r)).val) s =
        w[(runAt M w coins s).indexAddr]?) := by
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  intro hhv hsv htrv
  obtain ⟨-, hitape, -⟩ := traceMatchesRun_pos_and_tapes M hmatch s le_rfl
  set cfg := runAt M w coins s
  set L0 := (readIndexBits cfg.indexTape (cfg.steps + 1) 0).length
  obtain ⟨hL0_lt, hL_unique, haddr_iff⟩ := indexTape_length_and_addr_iff M (lt_trans hs hspace)
  let mkCell {β : Type u} (g : α → β) (v' : β → Fin w.length) (sym : Option Bool)
      (u : Unit → Fin w.length) : Prop :=
    (cellAtNat (wordLanguage Bool) B (hT.relabel (Sum.inl ∘ g))
      (fun r => (trT (.tapeMoveR (.inl ()), r)).relabel (Sum.inl ∘ g))
      (fun r => (trT (.tapeMoveL (.inl ()), r)).relabel (Sum.inl ∘ g))
      (fun r => (trT (.tapeWritePres (.inl ()), r)).relabel (Sum.inl ∘ g))
      (fun r => (trT (.tapeWriteBit (.inl ()), r)).relabel (Sum.inl ∘ g))
      (sT.relabel (Sum.inl ∘ g)) (.var (.inr ())) sym).Realize (Sum.elim v' u)
  have hcell {β : Type u} (g : α → β) (v' : β → Fin w.length) (hg : ∀ x, v' (g x) = v x)
      (sym : Option Bool) (u : Unit → Fin w.length) :
      mkCell g v' sym u ↔ cfg.indexTape ((u ()).val : ℤ) = sym := by
    have hr (tm : (language (wordLanguage Bool)).Term α) :
        (tm.relabel (Sum.inl ∘ g)).realize (Sum.elim v' u) = tm.realize v := by
      rw [Term.realize_relabel]
      exact congrArg (Term.realize · tm) (funext fun x => by simp [hg])
    have hhr : ((hT.relabel (Sum.inl ∘ g)).realize (Sum.elim v' u)).val = h := by rw [hr, hhv]
    dsimp only [mkCell]
    rw [realize_cellAtNat _ _ _ _ _ _ _ _ _ (hhr ▸ hhpos) (hhr ▸ hpow) (hhr ▸ hspace)
      (by rw [hr, hhr, hsv]; exact hs.le)]
    simp only [hr, hhv, hsv, htrv, Term.realize_var, Sum.elim_inr]
    exact iff_of_eq (congrArg (· = sym) (congrFun hitape ((u ()).val : ℤ)))
  fo_simp [indexQueryFormula, not_le, and_assoc]
  have hL_branch (uL : Unit → Fin w.length) :
      mkCell id v none uL ∧
      (∀ uc : Unit → Fin w.length, (uc ()).val < (uL ()).val →
        ¬ mkCell Sum.inl (Sum.elim v uL) none uc) ↔ (uL ()).val = L0 := by
    simp_rw [hcell id v (fun _ => rfl) none, hcell Sum.inl (Sum.elim v uL) (fun _ => rfl) none]
    rw [← hL_unique (uL ())]
    exact and_congr_right fun _ => ⟨fun h c hc => h (fun _ => c) hc, fun h uc => h (uc ())⟩
  have haEq (uL : Unit → Fin w.length) (hLeq : (uL ()).val = L0) (ua : Unit → Fin w.length) :
      (∀ uc : Unit → Fin w.length,
        (ua ()).val.testBit (uc ()).val = true ↔
          (uc ()).val < (uL ()).val ∧
          mkCell (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.elim v uL) ua) (some true) uc) ↔
      (ua ()).val = cfg.indexAddr := by
    simp_rw [hLeq, hcell (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.elim v uL) ua) (fun _ => rfl)
      (some true)]
    rw [← haddr_iff (ua ())]
    exact ⟨fun h c => h (fun _ => c), fun h uc => h (uc ())⟩
  have hletOpt (uL ua : Unit → Fin w.length) (b : Bool) :
      ((wordStructure w).RelMap (wordLanguage.letterSymb b) ![ua ()] ∧
        (optBoolAt (wordLanguage Bool) (hT.relabel (fun x => Sum.inl (Sum.inl x)))
          (fun r => (trT (.inPres, r)).relabel (fun x => Sum.inl (Sum.inl x)))
          (fun r => (trT (.inBit, r)).relabel (fun x => Sum.inl (Sum.inl x)))
          (sT.relabel (fun x => Sum.inl (Sum.inl x))) (some b)).Realize
            (Sum.elim (Sum.elim v uL) ua)) ↔
      w[(ua ()).val] = b ∧
        readOptBool h (fun r => (trVal (.inPres, r)).val) (fun r => (trVal (.inBit, r)).val) s =
          some b := by
    rw [realize_optBoolAt]
    fo_simp [hhv, hsv, htrv]
    exact and_congr_left fun _ => wordStructure.relMap_letterSymb w b _
  constructor
  · rintro ⟨uL, hL1, hL2, hcase⟩
    have hLeq : (uL ()).val = L0 := (hL_branch uL).mp ⟨hL1, hL2⟩
    rcases hcase with ⟨ua, ha, hres⟩ | ⟨hnoa, hnone⟩
    · have haVal : (ua ()).val = cfg.indexAddr := (haEq uL hLeq ua).mp ha
      rw [List.getElem?_eq_getElem (haVal ▸ (ua ()).isLt)]
      rcases hres with h | h <;>
        · obtain ⟨hb, hopt⟩ := (hletOpt uL ua _).mp (by simpa only [LHom.map_onRelation] using h)
          exact hopt.trans (congrArg some (by simpa only [haVal] using hb.symm))
    · rw [realize_optBoolAt] at hnone
      fo_simp [hhv, hsv, htrv] at hnone
      have hge : w.length ≤ cfg.indexAddr := by
        by_contra hlt
        exact hnoa ⟨fun _ => ⟨cfg.indexAddr, by omega⟩,
          (haEq uL hLeq (fun _ => ⟨cfg.indexAddr, by omega⟩)).mpr rfl⟩
      rw [hnone, List.getElem?_eq_none hge]
  · intro hin
    let uL : Unit → Fin w.length := fun _ => ⟨L0, hL0_lt⟩
    obtain ⟨hL1, hL2⟩ := (hL_branch uL).mpr rfl
    refine ⟨uL, hL1, hL2, ?_⟩
    by_cases hlt : cfg.indexAddr < w.length
    · left
      let ua : Unit → Fin w.length := fun _ => ⟨cfg.indexAddr, hlt⟩
      refine ⟨ua, (haEq uL rfl ua).mpr rfl, ?_⟩
      rw [List.getElem?_eq_getElem hlt] at hin
      cases hb : w[cfg.indexAddr]
      · exact Or.inr (by simpa only [LHom.map_onRelation] using
          (hletOpt uL ua false).mpr ⟨hb, hin.trans (congrArg some hb)⟩)
      · exact Or.inl (by simpa only [LHom.map_onRelation] using
          (hletOpt uL ua true).mpr ⟨hb, hin.trans (congrArg some hb)⟩)
    · right
      refine ⟨fun ⟨ua, hua⟩ => hlt ((haEq uL rfl ua).mp hua ▸ (ua ()).isLt), ?_⟩
      rw [realize_optBoolAt]
      fo_simp [hhv, hsv, htrv]
      exact hin.trans (List.getElem?_eq_none (by omega))

omit [Finite State] in
private theorem stateAt_unique {Q S B : ℕ} (eState : State ≃ Fin Q)
    (hS : ∀ q : State, (eState q).val < 2 ^ S) (h s : ℕ)
    (w : Fin S → Fin B → ℕ) {q₁ q₂ : State}
    (h₁ : ∀ b : Fin S, readPackedBit h (w b) s = (eState q₁).val.testBit b.val)
    (h₂ : ∀ b : Fin S, readPackedBit h (w b) s = (eState q₂).val.testBit b.val) : q₁ = q₂ := by
  apply eState.injective
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < S
  · rw [← h₁ ⟨b, hb⟩, h₂ ⟨b, hb⟩]
  · have hge : S ≤ b := Nat.le_of_not_gt hb
    have h1 : (eState q₁).val.testBit b = false :=
      Nat.testBit_lt_two_pow ((hS q₁).trans_le (Nat.pow_le_pow_right (by decide) hge))
    have h2 : (eState q₂).val.testBit b = false :=
      Nat.testBit_lt_two_pow ((hS q₂).trans_le (Nat.pow_le_pow_right (by decide) hge))
    rw [h1, h2]

private theorem realize_kindAtFormula {n Q S B : ℕ} [Fact (2 ≤ n)]
    [(wordLanguage Bool).Structure (Fin n)] {α : Type*}
    (eState : State ≃ Fin Q) (hS : ∀ q : State, (eState q).val < 2 ^ S)
    {h : (language (wordLanguage Bool)).Term α}
    {tr : TraceVar k S B → (language (wordLanguage Bool)).Term α}
    {s : (language (wordLanguage Bool)).Term α} {kd : AltStateKind} {v : α → Fin n}
    {hv sv : ℕ} {trv : TraceVar k S B → Fin n} {q0 : State}
    (hq0 : ∀ b : Fin S,
      readPackedBit hv (fun r => (trv (.stateBit b, r)).val) sv = (eState q0).val.testBit b.val)
    (hh : (h.realize v).val = hv) (hs : (s.realize v).val = sv)
    (htr : ∀ p, (tr p).realize v = trv p) :
    (kindAtFormula M eState h tr s kd).Realize v ↔ M.kind q0 = kd := by
  let : Fintype State := Fintype.ofFinite State
  have hq0' : ∀ b : Fin S,
      readPackedBit (h.realize v).val (fun r => ((tr (.stateBit b, r)).realize v).val)
        (s.realize v).val = (eState q0).val.testBit b.val := by
    intro b
    rw [hh, hs]
    simpa only [htr] using hq0 b
  fo_simp [kindAtFormula]
  constructor
  · rintro ⟨q, hq⟩
    split_ifs at hq with hkq
    · rw [realize_stateAtFormula] at hq
      have heq := stateAt_unique eState hS (h.realize v).val (s.realize v).val
        (fun b r => ((tr (.stateBit b, r)).realize v).val) hq0' hq
      exact heq ▸ hkq
    · exact False.elim hq
  · intro hkd
    refine ⟨q0, ?_⟩
    simp only [hkd, ↓reduceIte]
    exact (realize_stateAtFormula eState h tr s q0 v).mpr hq0'

omit [Finite State] in
/-- Transfer single-step trace-matching fields at step `s` between two traces that agree on all
channels at `s`, given matching configurations and coins. -/
private theorem traceMatchesRun_step_congr {Q S B : ℕ} {eState : State ≃ Fin Q}
    {w : List Bool} {h s : ℕ} {coins₁ coins₂ : ℕ → Bool}
    {tr₁ tr₂ : TraceVar k S B → Fin w.length}
    (hrun : runAt M w coins₂ s = runAt M w coins₁ s) (hcoin : coins₂ s = coins₁ s)
    (hch : ∀ ch : TraceChan k S,
      readPackedBit h (fun r => (tr₂ (ch, r)).val) s =
        readPackedBit h (fun r => (tr₁ (ch, r)).val) s)
    {t₁ : ℕ} (hs : s < t₁) (hmatch : TraceMatchesRun M eState w h coins₁ t₁ tr₁) :
    let cfg := runAt M w coins₂ s
    let act := M.tr cfg.state w[cfg.indexAddr]? (cfg.indexTape cfg.indexPos)
      (fun i => cfg.workTapes i (cfg.workTapePos i)) (coins₂ s)
    ¬ M.IsHalted cfg.state ∧
    readPackedBit h (fun r => (tr₂ (.choice, r)).val) s = coins₂ s ∧
    readOptBool h (fun r => (tr₂ (.inPres, r)).val) (fun r => (tr₂ (.inBit, r)).val) s =
      w[cfg.indexAddr]? ∧
    readPackedBit h (fun r => (tr₂ (.tapeMoveR (.inl ()), r)).val) s =
      decide (act.indexDir = .pos) ∧
    readPackedBit h (fun r => (tr₂ (.tapeMoveL (.inl ()), r)).val) s =
      decide (act.indexDir = .neg) ∧
    readOptBool h (fun r => (tr₂ (.tapeWritePres (.inl ()), r)).val)
      (fun r => (tr₂ (.tapeWriteBit (.inl ()), r)).val) s = act.indexWrite ∧
    ∀ i : Fin k,
      readPackedBit h (fun r => (tr₂ (.tapeMoveR (.inr i), r)).val) s =
        decide (act.workDir i = .pos) ∧
      readPackedBit h (fun r => (tr₂ (.tapeMoveL (.inr i), r)).val) s =
        decide (act.workDir i = .neg) ∧
      readOptBool h (fun r => (tr₂ (.tapeWritePres (.inr i), r)).val)
        (fun r => (tr₂ (.tapeWriteBit (.inr i), r)).val) s = act.workWrite i := by
  have hro (c1 c2 : TraceChan k S) :
      readOptBool h (fun r => (tr₂ (c1, r)).val) (fun r => (tr₂ (c2, r)).val) s =
        readOptBool h (fun r => (tr₁ (c1, r)).val) (fun r => (tr₁ (c2, r)).val) s := by
    simp only [readOptBool, hch c1, hch c2]
  have hp := hmatch.2 s hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i => ⟨?_, ?_, ?_⟩⟩
  · simpa only [hrun] using hp.1
  · simpa only [hcoin, hch .choice] using hp.2.1
  · simpa only [hrun, hro .inPres .inBit] using hp.2.2.1
  · simpa only [hrun, hcoin, hch (.tapeMoveR (.inl ()))] using hp.2.2.2.1
  · simpa only [hrun, hcoin, hch (.tapeMoveL (.inl ()))] using hp.2.2.2.2.1
  · simpa only [hrun, hcoin, hro (.tapeWritePres (.inl ())) (.tapeWriteBit (.inl ()))] using
      hp.2.2.2.2.2.1
  · simpa only [hrun, hcoin, hch (.tapeMoveR (.inr i))] using (hp.2.2.2.2.2.2 i).1
  · simpa only [hrun, hcoin, hch (.tapeMoveL (.inr i))] using (hp.2.2.2.2.2.2 i).2.1
  · simpa only [hrun, hcoin, hro (.tapeWritePres (.inr i)) (.tapeWriteBit (.inr i))] using
      (hp.2.2.2.2.2.2 i).2.2

/-- Soundness of a single `stepValidFormula` transition step `m → m + 1` inside `validPhase_sound`.
-/
private theorem stepValidFormula_sound {Q S B : ℕ} (eState : State ≃ Fin Q)
    (hS : ∀ q : State, (eState q).val < 2 ^ S)
    {w : List Bool} (hw : 2 ≤ w.length)
    {h m : ℕ} (hhpos : 0 < h) (hpow : 2 ^ h < w.length) (h2space : 2 * (B * h) + 2 < w.length)
    (hmB : m < B * h) {mode : Bool} {coins' : ℕ → Bool}
    {trNext : TraceVar k S B → Fin w.length}
    (hmatchM : TraceMatchesRun M eState w h coins' m trNext)
    (hkm : M.kind (runAt M w coins' m).state = (if mode then .universal else .existential))
    (hcoinM : coins' m = readPackedBit h (fun r => (trNext (.choice, r)).val) m)
    {α : Type*} (hT : (language (wordLanguage Bool)).Term α)
    (trT : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (sT sNextT : (language (wordLanguage Bool)).Term α) (v : α → Fin w.length) :
    letI : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
    letI : Fact (2 ≤ w.length) := ⟨hw⟩
    (hT.realize v).val = h → (sT.realize v).val = m → (sNextT.realize v).val = m + 1 →
    (∀ p, (trT p).realize v = trNext p) →
    (stepValidFormula M eState hT trT sT sNextT).Realize v →
    TraceMatchesRun M eState w h coins' (m + 1) trNext := by
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  intro hhv hsv hsNv htrv hsvF
  have hnhaltM : ¬ M.IsHalted (runAt M w coins' m).state := by
    cases mode <;> simp only [Bool.false_eq_true, ↓reduceIte] at hkm <;>
      simp only [RandomAccessAltMachine.IsHalted, hkm, reduceCtorEq, or_self, not_false_eq_true]
  rw [stepValidFormula, Formula.realize_inf] at hsvF
  obtain ⟨hiq, htr⟩ := hsvF
  have hinM : readOptBool h (fun r => (trNext (.inPres, r)).val)
      (fun r => (trNext (.inBit, r)).val) m = w[(runAt M w coins' m).indexAddr]? :=
    (realize_indexQueryFormula M (eState := eState) hw hhpos hpow (by omega) hmB hmatchM
      hT trT sT v hhv hsv htrv).mp hiq
  let : Fintype State := Fintype.ofFinite State
  simp only [Formula.realize_iSup, Formula.realize_inf, Formula.realize_iInf] at htr
  obtain ⟨q, ib, idxSym, wSyms, b, ⟨⟨⟨⟨⟨⟨⟨⟨hqst, hib⟩, hchb⟩, hidxR⟩, hwR⟩, hqnext⟩, hidxDir⟩,
    hidxWr⟩, hwWr⟩⟩ := htr
  rw [realize_stateAtFormula] at hqst hqnext
  simp only [hhv, hsv, hsNv, htrv] at hqst hqnext
  have hqeq : q = (runAt M w coins' m).state :=
    (stateAt_unique eState hS h m (fun b' r => (trNext (.stateBit b', r)).val)
      (hmatchM.1 m le_rfl) hqst).symm
  subst hqeq
  rw [realize_optBoolAt] at hib
  simp only [traceStream, hhv, hsv, htrv] at hib
  have hib_eq : ib = w[(runAt M w coins' m).indexAddr]? := by
    rw [← hinM]
    exact hib.symm
  subst hib_eq
  have hch_eq : b = coins' m := by
    rw [hcoinM]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Formula.realize_not, realize_packedBit_iff,
        traceStream, hhv, hsv, htrv] at hchb
      exact (Bool.eq_false_iff.mpr hchb).symm
    · simp only [↓reduceIte, realize_packedBit_iff, traceStream, hhv, hsv, htrv] at hchb
      exact hchb.symm
  subst hch_eq
  obtain ⟨hipos, hitape, hwork⟩ := traceMatchesRun_pos_and_tapes M hmatchM m le_rfl
  rw [realize_lastTapeWrite _ _ _ _ _ _ _ _ (hhv ▸ hhpos) (hhv ▸ hpow) (by rw [hhv]; omega)
    (hhv ▸ hsv ▸ hmB.le)] at hidxR
  have hidxSym_eq : idxSym = (runAt M w coins' m).indexTape (runAt M w coins' m).indexPos := by
    rw [← hidxR]
    simp only [traceStream, hhv, hsv, htrv, hipos, hitape]
  subst hidxSym_eq
  have hwSyms_eq : wSyms =
      fun i => (runAt M w coins' m).workTapes i ((runAt M w coins' m).workTapePos i) := by
    funext i
    have hi := hwR i
    rw [realize_lastTapeWrite _ _ _ _ _ _ _ _ (hhv ▸ hhpos) (hhv ▸ hpow) (by rw [hhv]; omega)
      (hhv ▸ hsv ▸ hmB.le)] at hi
    obtain ⟨hwpos, hwtape⟩ := hwork i
    rw [← hi]
    simp only [traceStream, hhv, hsv, htrv, hwpos, hwtape]
  subst hwSyms_eq
  rw [realize_dirAtFormula] at hidxDir
  rw [realize_optBoolAt] at hidxWr
  simp only [traceStream, hhv, hsv, htrv] at hidxDir hidxWr
  have hnextState : (runAt M w coins' (m + 1)).state =
      (M.tr (runAt M w coins' m).state (w[(runAt M w coins' m).indexAddr]?)
        ((runAt M w coins' m).indexTape (runAt M w coins' m).indexPos)
        (fun i => (runAt M w coins' m).workTapes i ((runAt M w coins' m).workTapePos i))
        (coins' m)).nextState := by
    change (M.next w (coins' m) (runAt M w coins' m)).state = _
    unfold RandomAccessAltMachine.next
    cases mode <;> simp only [Bool.false_eq_true, ↓reduceIte] at hkm <;> simp only [hkm]
  refine ⟨fun s hs b' => ?_, fun s hs => ?_⟩
  · by_cases hsm : s ≤ m
    · exact hmatchM.1 s hsm b'
    · have heq : s = m + 1 := by omega
      rw [heq, hnextState]
      exact hqnext b'
  · by_cases hsm : s < m
    · exact hmatchM.2 s hsm
    · have heq : s = m := by omega
      rw [heq]
      refine ⟨hnhaltM, hcoinM.symm, hinM, hidxDir.1, hidxDir.2, hidxWr, fun i => ?_⟩
      obtain ⟨hdw, hww⟩ := hwWr i
      rw [realize_dirAtFormula] at hdw
      rw [realize_optBoolAt] at hww
      simp only [traceStream, hhv, hsv, htrv] at hdw hww
      exact ⟨hdw.1, hdw.2, hww⟩

/-- Soundness of `validPhaseFormula`: any satisfying `(tNext, trNext)` defines a coin extension
whose single-mode run matches `trNext` through `tNext`. -/
private theorem validPhase_sound {Q S B : ℕ} (eState : State ≃ Fin Q)
    (hS : ∀ q : State, (eState q).val < 2 ^ S)
    {w : List Bool} (hw : 2 ≤ w.length)
    {h T : ℕ} (hhpos : 0 < h) (hpow : 2 ^ h < w.length) (h2space : 2 * (B * h) + 2 < w.length)
    (hTB : T < B * h)
    {mode : Bool} {tPrev : ℕ} (htPrev : tPrev ≤ T)
    {coins : ℕ → Bool}
    {trPrev trNext : TraceVar k S B → Fin w.length}
    {tNext : Fin w.length}
    (hmatchPrev : TraceMatchesRun M eState w h coins tPrev trPrev)
    (hvalid :
      letI : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
      letI : Fact (2 ≤ w.length) := ⟨hw⟩
      (validPhaseFormula M eState
        (.var (.inl (.inl 0))) (.var (.inl (.inl 1))) mode
        (.var (.inl (.inl 2))) (fun p => .var (.inl (.inr p)))
        (.var (.inr (.inl ()))) (fun p => .var (.inr (.inr p)))).Realize
        (Sum.elim
          (Sum.elim ![⟨h, lt_trans Nat.lt_two_pow_self hpow⟩,
            ⟨T, lt_trans hTB (by omega)⟩, ⟨tPrev, lt_trans (lt_of_le_of_lt htPrev hTB) (by omega)⟩]
            trPrev)
          (Sum.elim (fun _ => tNext) trNext))) :
    let coins' : ℕ → Bool := fun s =>
      if s < tPrev then coins s else readPackedBit h (fun r => (trNext (.choice, r)).val) s
    let phaseKind : AltStateKind := if mode then .universal else .existential
    tPrev ≤ tNext.val ∧ tNext.val ≤ T ∧
    (∀ s < tPrev, coins' s = coins s) ∧
    (∀ s, tPrev ≤ s → s < tNext.val → M.kind (runAt M w coins' s).state = phaseKind) ∧
    M.kind (runAt M w coins' tNext.val).state ≠ phaseKind ∧
    TraceMatchesRun M eState w h coins' tNext.val trNext := by
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  intro coins' phaseKind
  rw [validPhaseFormula] at hvalid
  simp only [Formula.realize_inf, Formula.realize_not, realize_le, Term.realize_var,
    Fin.le_def] at hvalid
  obtain ⟨⟨⟨⟨hpt, htT⟩, hagree⟩, hsteps⟩, hnotEnd⟩ := hvalid
  change tPrev ≤ tNext.val at hpt
  change tNext.val ≤ T at htT
  have hcoins_lt : ∀ s < tPrev, coins' s = coins s := fun s hs => by
    simp only [coins', hs, ↓reduceIte]
  have hrun_prev : ∀ s ≤ tPrev, runAt M w coins' s = runAt M w coins s := fun s hs =>
    runAt_congr M w fun u hu => hcoins_lt u (lt_of_lt_of_le hu hs)
  rw [traceAgreeFormula] at hagree
  simp only [Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_not,
    realize_le, Term.realize_relabel, Term.realize_var, Fin.le_def, not_le,
    Formula.realize_iInf, Formula.realize_iff, realize_packedBit_iff, traceStream] at hagree
  have hch_agree (s : ℕ) (hs : s < tPrev) (ch : TraceChan k S) :
      readPackedBit h (fun r => (trNext (ch, r)).val) s =
        readPackedBit h (fun r => (trPrev (ch, r)).val) s := by
    have hsn : s < w.length := lt_trans (lt_trans hs (lt_of_le_of_lt htPrev hTB)) (by omega)
    exact Bool.eq_iff_iff.mpr (hagree.1 (fun _ => ⟨s, hsn⟩) hs ch).symm
  have hst_agree (b : Fin S) :
      readPackedBit h (fun r => (trNext (.stateBit b, r)).val) tPrev =
        readPackedBit h (fun r => (trPrev (.stateBit b, r)).val) tPrev :=
    Bool.eq_iff_iff.mpr (hagree.2 b).symm
  have hmatch_at (m : ℕ) (hm1 : tPrev ≤ m) (hm2 : m ≤ tNext.val) :
      TraceMatchesRun M eState w h coins' m trNext ∧
      (∀ s, tPrev ≤ s → s < m → M.kind (runAt M w coins' s).state = phaseKind) := by
    induction m, hm1 using Nat.le_induction with
    | base =>
      refine ⟨⟨fun s hs b => ?_, fun s hs => traceMatchesRun_step_congr M (hrun_prev s hs.le)
        (hcoins_lt s hs) (hch_agree s hs) hs hmatchPrev⟩, fun s hs1 hs2 => by omega⟩
      rw [hrun_prev s hs]
      by_cases hslt : s < tPrev
      · rw [hch_agree s hslt (.stateBit b)]
        exact hmatchPrev.1 s hs b
      · have heq : s = tPrev := by omega
        rw [heq, hst_agree b]
        exact hmatchPrev.1 tPrev le_rfl b
    | succ m hm1 ih =>
      obtain ⟨hmatchM, hkM⟩ := ih (Nat.le_of_succ_le hm2)
      have hmn : m < w.length := lt_trans (lt_of_lt_of_le hm2 (htT.trans hTB.le)) (by omega)
      have hmB : m < B * h := lt_of_lt_of_le hm2 (htT.trans hTB.le)
      rw [Formula.realize_iAlls] at hsteps
      have hstepM := hsteps (fun _ => ⟨m, hmn⟩)
      simp only [Formula.realize_imp, Formula.realize_inf, Formula.realize_not, realize_le,
        Term.realize_relabel, Term.realize_var, Sum.elim_inr, Fin.le_def, not_le] at hstepM
      obtain ⟨hkindM, hstepEx⟩ := hstepM ⟨hm1, hm2⟩
      have hkm : M.kind (runAt M w coins' m).state = phaseKind :=
        (realize_kindAtFormula M eState hS (hmatchM.1 m le_rfl) rfl rfl (fun _ => rfl)).mp hkindM
      rw [Formula.realize_iExs] at hstepEx
      obtain ⟨uSucc, hstepInf⟩ := hstepEx
      rw [Formula.realize_inf] at hstepInf
      obtain ⟨hadd, hsv⟩ := hstepInf
      simp only [realize_addEq, realize_one_val, Term.realize_var, Sum.elim_inl,
        Sum.elim_inr] at hadd
      have hmatchNext := stepValidFormula_sound M eState hS hw hhpos hpow h2space hmB
        hmatchM hkm (by simp only [coins', show ¬ m < tPrev by omega, ↓reduceIte])
        _ _ _ _ _ rfl rfl (by simpa only [Term.realize_var, Sum.elim_inr] using hadd.symm)
        (fun _ => rfl) hsv
      refine ⟨hmatchNext, fun s hs1 hs2 => ?_⟩
      by_cases hsm : s < m
      · exact hkM s hs1 hsm
      · exact (show s = m by omega) ▸ hkm
  obtain ⟨hmatchEnd, hkindRange⟩ := hmatch_at tNext.val hpt le_rfl
  have hnotEnd' : M.kind (runAt M w coins' tNext.val).state ≠ phaseKind := fun hkeq =>
    hnotEnd ((realize_kindAtFormula M eState hS
      (hmatchEnd.1 tNext.val le_rfl) rfl rfl (fun _ => rfl)).mpr hkeq)
  exact ⟨hpt, htT, hcoins_lt, hkindRange, hnotEnd', hmatchEnd⟩

/-- Pack an extension of `trPrev` (keeping `trPrev` verbatim for `s < tPrev` and packing
`runAt M w coins'` for `s ≥ tPrev`). -/
private def packExtTrace {n Q S B : ℕ} (eState : State ≃ Fin Q)
    (w : List Bool) (h : ℕ) (hpow : 2 ^ h < n) (tPrev : ℕ)
    (trPrev : TraceVar k S B → Fin n) (coins' : ℕ → Bool) :
    TraceVar k S B → Fin n := fun (ch, r) =>
  let fresh : TraceVar k S B → Fin n := packRunTrace M (S := S) (B := B) eState w h hpow coins'
  let f : ℕ → Bool := fun s =>
    if s < tPrev then readPackedBit h (fun r' => (trPrev (ch, r')).val) s
    else readPackedBit h (fun r' => (fresh (ch, r')).val) s
  ⟨packWords f h B r, lt_trans (packWords_lt f h B r) hpow⟩

/-- Completeness of a single `stepValidFormula` transition step at `s < tNext`. -/
private theorem stepValidFormula_complete {Q S B : ℕ} (eState : State ≃ Fin Q)
    {w : List Bool} (hw : 2 ≤ w.length)
    {h s tNext : ℕ} (hhpos : 0 < h) (hpow : 2 ^ h < w.length) (h2space : 2 * (B * h) + 2 < w.length)
    (hs2 : s < tNext) (hsB : s < B * h) {mode : Bool} {coins' : ℕ → Bool}
    {trNext : TraceVar k S B → Fin w.length}
    (hmatchNext : TraceMatchesRun M eState w h coins' tNext trNext)
    (hks : M.kind (runAt M w coins' s).state = (if mode then .universal else .existential))
    {α : Type*} (hT : (language (wordLanguage Bool)).Term α)
    (trT : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (sT sNextT : (language (wordLanguage Bool)).Term α) (v : α → Fin w.length) :
    letI : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
    letI : Fact (2 ≤ w.length) := ⟨hw⟩
    (hT.realize v).val = h → (sT.realize v).val = s → (sNextT.realize v).val = s + 1 →
    (∀ p, (trT p).realize v = trNext p) →
    (stepValidFormula M eState hT trT sT sNextT).Realize v := by
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  intro hhv hsv hsNv htrv
  rw [stepValidFormula, Formula.realize_inf]
  refine ⟨?_, ?_⟩
  · have hmatchS : TraceMatchesRun M eState w h coins' s trNext :=
      ⟨fun u hu => hmatchNext.1 u (hu.trans hs2.le), fun u hu => hmatchNext.2 u (lt_trans hu hs2)⟩
    exact (realize_indexQueryFormula M (eState := eState) hw hhpos hpow (by omega) hsB hmatchS
      hT trT sT v hhv hsv htrv).mpr (hmatchNext.2 s hs2).2.2.1
  · let : Fintype State := Fintype.ofFinite State
    simp only [Formula.realize_iSup, Formula.realize_inf, Formula.realize_iInf]
    set cfg := runAt M w coins' s
    refine ⟨cfg.state, w[cfg.indexAddr]?, cfg.indexTape cfg.indexPos,
      fun i => cfg.workTapes i (cfg.workTapePos i), coins' s, ?_⟩
    obtain ⟨_, hch, hin, hidxR, hidxL, hidxW, hwi⟩ := hmatchNext.2 s hs2
    obtain ⟨hipos, hitape, hwork⟩ := traceMatchesRun_pos_and_tapes M hmatchNext s hs2.le
    have hnextState : (runAt M w coins' (s + 1)).state =
        (M.tr cfg.state (w[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
          (fun i => cfg.workTapes i (cfg.workTapePos i)) (coins' s)).nextState := by
      change (M.next w (coins' s) cfg).state = _
      unfold RandomAccessAltMachine.next
      cases mode <;> simp only [Bool.false_eq_true, ↓reduceIte] at hks <;> simp only [hks]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [realize_stateAtFormula]
      simpa only [hhv, hsv, htrv] using hmatchNext.1 s hs2.le
    · rw [realize_optBoolAt]
      simpa only [traceStream, hhv, hsv, htrv] using hin
    · cases hb : coins' s
      · simp only [Bool.false_eq_true, ↓reduceIte, Formula.realize_not, realize_packedBit_iff,
          traceStream, hhv, hsv, htrv]
        rw [hb] at hch
        exact Bool.eq_false_iff.mp hch
      · simp only [↓reduceIte, realize_packedBit_iff, traceStream, hhv, hsv, htrv]
        rw [hb] at hch
        exact hch
    · rw [realize_lastTapeWrite _ _ _ _ _ _ _ _ (hhv ▸ hhpos) (hhv ▸ hpow) (by rw [hhv]; omega)
        (hhv ▸ hsv ▸ hsB.le)]
      simp only [traceStream, hhv, hsv, htrv, hipos, hitape, cfg]
    · intro i
      rw [realize_lastTapeWrite _ _ _ _ _ _ _ _ (hhv ▸ hhpos) (hhv ▸ hpow) (by rw [hhv]; omega)
        (hhv ▸ hsv ▸ hsB.le)]
      obtain ⟨hwpos, hwtape⟩ := hwork i
      simp only [traceStream, hhv, hsv, htrv, hwpos, hwtape, cfg]
    · rw [realize_stateAtFormula, ← hnextState]
      simpa only [hhv, hsNv, htrv] using hmatchNext.1 (s + 1) hs2
    · rw [realize_dirAtFormula]
      simpa only [traceStream, hhv, hsv, htrv] using ⟨hidxR, hidxL⟩
    · rw [realize_optBoolAt]
      simpa only [traceStream, hhv, hsv, htrv] using hidxW
    · intro i
      rw [realize_dirAtFormula, realize_optBoolAt]
      simpa only [traceStream, hhv, hsv, htrv] using ⟨⟨(hwi i).1, (hwi i).2.1⟩, (hwi i).2.2⟩

/-- Completeness of `validPhaseFormula`: any valid coin extension halting by `T` produces a
satisfying `(tNext, trNext)` at the first exit from `mode`. -/
private theorem validPhase_complete {Q S B : ℕ} (eState : State ≃ Fin Q)
    (hS : ∀ q : State, (eState q).val < 2 ^ S)
    {w : List Bool} (hw : 2 ≤ w.length)
    {h T : ℕ} (hhpos : 0 < h) (hpow : 2 ^ h < w.length) (h2space : 2 * (B * h) + 2 < w.length)
    (hTB : T < B * h)
    {mode : Bool} {tPrev tNext : ℕ} (htPrev : tPrev ≤ tNext) (htNext : tNext ≤ T)
    {coins coins' : ℕ → Bool}
    (hcoins : ∀ s < tPrev, coins' s = coins s)
    {trPrev : TraceVar k S B → Fin w.length}
    (hmatchPrev : TraceMatchesRun M eState w h coins tPrev trPrev)
    (hstay : ∀ s, tPrev ≤ s → s < tNext →
      M.kind (runAt M w coins' s).state = (if mode then .universal else .existential))
    (hexit : M.kind (runAt M w coins' tNext).state ≠ (if mode then .universal else .existential)) :
    let trNext := packExtTrace M eState w h hpow tPrev trPrev coins'
    TraceMatchesRun M eState w h coins' tNext trNext ∧
    (letI : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
     letI : Fact (2 ≤ w.length) := ⟨hw⟩
     (validPhaseFormula M eState
       (.var (.inl (.inl 0))) (.var (.inl (.inl 1))) mode
       (.var (.inl (.inl 2))) (fun p => .var (.inl (.inr p)))
       (.var (.inr (.inl ()))) (fun p => .var (.inr (.inr p)))).Realize
       (Sum.elim
         (Sum.elim ![⟨h, lt_trans Nat.lt_two_pow_self hpow⟩,
           ⟨T, lt_trans hTB (by omega)⟩, ⟨tPrev,
             lt_trans (lt_of_le_of_lt (htPrev.trans htNext) hTB) (by omega)⟩]
           trPrev)
         (Sum.elim (fun _ => ⟨tNext,
           lt_trans (lt_of_le_of_lt htNext hTB) (by omega)⟩) trNext))) := by
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  set trNext := packExtTrace M eState w h hpow tPrev trPrev coins'
  have hrun_prev : ∀ s ≤ tPrev, runAt M w coins' s = runAt M w coins s := fun s hs =>
    runAt_congr M w fun u hu => hcoins u (lt_of_lt_of_le hu hs)
  have hlive : ∀ s < tNext, ¬ M.IsHalted (runAt M w coins' s).state := by
    intro s hs
    by_cases hsp : s < tPrev
    · rw [hrun_prev s hsp.le]
      exact (hmatchPrev.2 s hsp).1
    · have hk := hstay s (by omega) hs
      cases mode <;> simp only [Bool.false_eq_true, ↓reduceIte] at hk <;>
        simp only [RandomAccessAltMachine.IsHalted, hk, reduceCtorEq, or_self, not_false_eq_true]
  have hfresh := traceMatchesRun_packRunTrace M (S := S) (B := B) eState w h hpow coins' tNext
    (lt_of_le_of_lt htNext hTB) hlive
  have hbit_lt (ch : TraceChan k S) {s : ℕ} (hs : s < tPrev) :
      readPackedBit h (fun r => (trNext (ch, r)).val) s =
        readPackedBit h (fun r => (trPrev (ch, r)).val) s := by
    have hsb : s < B * h := lt_of_lt_of_le hs (htPrev.trans (htNext.trans hTB.le))
    dsimp only [trNext, packExtTrace]
    rw [readPackedBit_packWords _ hsb]
    simp only [hs, ↓reduceIte]
  have hbit_ge (ch : TraceChan k S) {s : ℕ} (hs1 : tPrev ≤ s) (hs2 : s < B * h) :
      readPackedBit h (fun r => (trNext (ch, r)).val) s =
        readPackedBit h (fun r => (packRunTrace M (S := S) (B := B) eState w h hpow coins' (ch,
          r)).val) s := by
    dsimp only [trNext, packExtTrace]
    rw [readPackedBit_packWords _ hs2]
    simp only [show ¬ s < tPrev by omega, ↓reduceIte]
  have hmatchNext : TraceMatchesRun M eState w h coins' tNext trNext := by
    refine ⟨fun s hs b => ?_, fun s hs => ?_⟩
    · by_cases hsp : s < tPrev
      · rw [hbit_lt (.stateBit b) hsp, hrun_prev s hsp.le]
        exact hmatchPrev.1 s hsp.le b
      · rw [hbit_ge (.stateBit b) (by omega) (lt_of_le_of_lt hs (lt_of_le_of_lt htNext hTB))]
        exact hfresh.1 s hs b
    · by_cases hsp : s < tPrev
      · exact traceMatchesRun_step_congr M (hrun_prev s hsp.le) (hcoins s hsp)
          (fun ch => hbit_lt ch hsp) hsp hmatchPrev
      · have hsb : s < B * h := lt_trans hs (lt_of_le_of_lt htNext hTB)
        exact traceMatchesRun_step_congr M rfl rfl (fun ch => hbit_ge ch (by omega) hsb) hs hfresh
  refine ⟨hmatchNext, ?_⟩
  rw [validPhaseFormula]
  simp only [Formula.realize_inf, Formula.realize_not, realize_le, Term.realize_var, Fin.le_def]
  refine ⟨⟨⟨⟨htPrev, htNext⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [traceAgreeFormula]
    simp only [Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_not,
      realize_le, Term.realize_relabel, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.le_def,
      not_le, Formula.realize_iInf, Formula.realize_iff, realize_packedBit_iff, traceStream]
    refine ⟨fun u hu ch => ?_, fun b => ?_⟩
    · simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
      rw [hbit_lt ch hu]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val]
      have h1 := hmatchPrev.1 tPrev le_rfl b
      have h2 := hmatchNext.1 tPrev htPrev b
      rw [hrun_prev tPrev le_rfl] at h2
      rw [h1, h2]
  · rw [Formula.realize_iAlls]
    intro us
    simp only [Formula.realize_imp, Formula.realize_inf, Formula.realize_not, realize_le,
      Term.realize_relabel, Term.realize_var, Sum.elim_inr, Fin.le_def, not_le]
    rintro ⟨hs1, hs2⟩
    set s := (us ()).val
    have hsB : s < B * h := lt_trans hs2 (lt_of_le_of_lt htNext hTB)
    have hs1n : s + 1 < w.length :=
      lt_trans (lt_of_le_of_lt hs2 (lt_of_le_of_lt htNext hTB)) (by omega)
    refine ⟨(realize_kindAtFormula M eState hS
      (hmatchNext.1 s hs2.le) rfl rfl (fun _ => rfl)).mpr (hstay s hs1 hs2), ?_⟩
    rw [Formula.realize_iExs]
    refine ⟨fun _ => ⟨s + 1, hs1n⟩, ?_⟩
    rw [Formula.realize_inf]
    refine ⟨?_, stepValidFormula_complete M eState hw hhpos hpow h2space hs2 hsB hmatchNext
      (hstay s hs1 hs2) _ _ _ _ _ rfl rfl rfl (fun _ => rfl)⟩
    simp only [realize_addEq, realize_one_val, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
    rfl
  · intro hkeq
    exact hexit ((realize_kindAtFormula M eState hS
      (hmatchNext.1 tNext le_rfl) rfl rfl (fun _ => rfl)).mp hkeq)

omit [Finite State] in
private theorem altCount_ge_one_of_mode_switch {input : List Bool} {coins : List Bool}
    {cfg : RandomAccessAltCfg k State} {kd₁ kd₂ : AltStateKind}
    (hsw : (kd₁ = .existential ∧ kd₂ = .universal) ∨ (kd₁ = .universal ∧ kd₂ = .existential))
    (hstart : M.kind cfg.state = kd₁)
    (hend : M.kind (M.stepCoins input coins cfg).state = kd₂) :
    1 ≤ M.altCount input coins cfg := by
  induction coins generalizing cfg with
  | nil =>
    simp only [RandomAccessAltMachine.stepCoins] at hend
    rw [hstart] at hend
    rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hend
  | cons b bs ih =>
    simp only [RandomAccessAltMachine.altCount, RandomAccessAltMachine.stepCoins] at hend ⊢
    cases hk' : M.kind (M.next input b cfg).state with
    | accept =>
      rw [stepCoins_of_halted M input bs (Or.inl hk')] at hend
      rw [hk'] at hend
      rcases hsw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hend
    | reject =>
      rw [stepCoins_of_halted M input bs (Or.inr hk')] at hend
      rw [hk'] at hend
      rcases hsw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hend
    | existential =>
      rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := ih hk' hend; omega
      · simp only [RandomAccessAltMachine.altStep, hstart, hk']; omega
    | universal =>
      rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [RandomAccessAltMachine.altStep, hstart, hk']; omega
      · have := ih hk' hend; omega

omit [Finite State] in
private theorem acceptsWithin_phase_stay {input : List Bool} {coins : ℕ → Bool}
    {mode : Bool} {tPrev tNext T : ℕ} (h1 : tPrev ≤ tNext) (h2 : tNext ≤ T)
    (hstay : ∀ s, tPrev ≤ s → s < tNext →
      M.kind (runAt M input coins s).state = if mode then .universal else .existential) :
    if mode then
      M.AcceptsWithin input (T - tPrev) (runAt M input coins tPrev) →
        M.AcceptsWithin input (T - tNext) (runAt M input coins tNext)
    else
      M.AcceptsWithin input (T - tNext) (runAt M input coins tNext) →
        M.AcceptsWithin input (T - tPrev) (runAt M input coins tPrev) := by
  obtain ⟨d, rfl⟩ : ∃ d, tNext = tPrev + d := ⟨tNext - tPrev, by omega⟩
  clear h1
  induction d generalizing tPrev with
  | zero => cases mode <;> exact fun h => by simpa only [Nat.add_zero] using h
  | succ d ih =>
    have hstep : T - tPrev = (T - (tPrev + 1)) + 1 := by omega
    have hih := ih (tPrev := tPrev + 1) (by omega) (fun s hs1 hs2 => hstay s (by omega) (by omega))
    cases mode with
    | false =>
      intro hacc
      rw [hstep, RandomAccessAltMachine.AcceptsWithin, hstay tPrev le_rfl (by omega)]
      exact ⟨coins tPrev, hih (by simpa only [Nat.add_assoc, Nat.add_comm 1 d] using hacc)⟩
    | true =>
      intro hacc
      rw [hstep, RandomAccessAltMachine.AcceptsWithin, hstay tPrev le_rfl (by omega)] at hacc
      simpa only [Nat.add_assoc, Nat.add_comm 1 d] using hih (hacc (coins tPrev))

omit [Finite State] in
private theorem isHalted_ne_mode {q : State} (h : M.IsHalted q) (mode : Bool) :
    M.kind q ≠ if mode then .universal else .existential := by
  rcases h with h | h <;> cases mode <;> simp [h]

omit [Finite State] in
private theorem runAt_update_coin_step {input : List Bool} (coins : ℕ → Bool) (tPrev T : ℕ)
    (b : Bool) (hd : tPrev < T)
    (hhalt : ∀ bs : List Bool, bs.length = T - tPrev →
      M.IsHalted (M.stepCoins input bs (runAt M input coins tPrev)).state) :
    let coins1 : ℕ → Bool := fun s => if s = tPrev then b else coins s
    runAt M input coins1 (tPrev + 1) = M.next input b (runAt M input coins tPrev) ∧
    (∀ bs : List Bool, bs.length = T - (tPrev + 1) →
      M.IsHalted (M.stepCoins input bs (runAt M input coins1 (tPrev + 1))).state) := by
  intro coins1
  have hcongr : runAt M input coins1 tPrev = runAt M input coins tPrev :=
    runAt_congr M input fun s hs => by simp only [coins1, ne_of_lt hs, ↓reduceIte]
  have hnext1 : runAt M input coins1 (tPrev + 1) = M.next input b (runAt M input coins tPrev) := by
    simp only [runAt, hcongr, coins1, ↓reduceIte]
  refine ⟨hnext1, fun bs hbs => ?_⟩
  rw [hnext1]
  exact hhalt (b :: bs) (by simp only [List.length_cons, hbs]; omega)

omit [Finite State] in
private theorem exists_existential_exit {input : List Bool} {coins : ℕ → Bool}
    {tPrev T : ℕ} (h1 : tPrev ≤ T)
    (hhalt : ∀ bs : List Bool, bs.length = T - tPrev →
      M.IsHalted (M.stepCoins input bs (runAt M input coins tPrev)).state)
    (hacc : M.AcceptsWithin input (T - tPrev) (runAt M input coins tPrev)) :
    ∃ (tNext : ℕ) (coins' : ℕ → Bool),
      tPrev ≤ tNext ∧ tNext ≤ T ∧
      (∀ s < tPrev, coins' s = coins s) ∧
      (∀ s, tPrev ≤ s → s < tNext → M.kind (runAt M input coins' s).state = .existential) ∧
      M.kind (runAt M input coins' tNext).state ≠ .existential ∧
      M.AcceptsWithin input (T - tNext) (runAt M input coins' tNext) := by
  obtain ⟨d, hd⟩ : ∃ d, T - tPrev = d := ⟨T - tPrev, rfl⟩
  induction d generalizing tPrev coins with
  | zero =>
    have hne := isHalted_ne_mode M (hhalt [] (by simp only [List.length_nil, hd])) false
    exact ⟨tPrev, coins, le_rfl, h1, fun _ _ => rfl, fun _ h1' h2' => by omega, hne, hacc⟩
  | succ d ih =>
    by_cases hk : M.kind (runAt M input coins tPrev).state = .existential
    · rw [hd, RandomAccessAltMachine.AcceptsWithin, hk] at hacc
      obtain ⟨b, hb⟩ := hacc
      let coins1 : ℕ → Bool := fun s => if s = tPrev then b else coins s
      obtain ⟨hnext1, hhalt1⟩ := runAt_update_coin_step M coins tPrev T b (by omega) hhalt
      have hacc1 : M.AcceptsWithin input (T - (tPrev + 1)) (runAt M input coins1 (tPrev + 1)) := by
        rw [hnext1, show T - (tPrev + 1) = d by omega]
        exact hb
      obtain ⟨tNext, coins', ht1, ht2, hca, hstay, hexit, hacc'⟩ :=
        ih (tPrev := tPrev + 1) (coins := coins1) (by omega) hhalt1 hacc1 (by omega)
      refine ⟨tNext, coins', by omega, ht2, fun s hs => ?_, fun s hs1 hs2 => ?_, hexit, hacc'⟩
      · rw [hca s (by omega)]
        simp only [coins1, ne_of_lt hs, ↓reduceIte]
      · by_cases hsp : s = tPrev
        · subst hsp
          have hc' : runAt M input coins' s = runAt M input coins s :=
            runAt_congr M input fun u hu => by
              rw [hca u (by omega)]
              simp only [coins1, ne_of_lt hu, ↓reduceIte]
          rw [hc']
          exact hk
        · exact hstay s (by omega) hs2
    · exact ⟨tPrev, coins, le_rfl, h1, fun _ _ => rfl, fun _ h1' h2' => by omega, hk, hacc⟩

omit [Finite State] in
private theorem acceptsWithin_of_forall_universal_exit {input : List Bool} {coins : ℕ → Bool}
    {tPrev T : ℕ} (h1 : tPrev ≤ T)
    (hhalt : ∀ bs : List Bool, bs.length = T - tPrev →
      M.IsHalted (M.stepCoins input bs (runAt M input coins tPrev)).state)
    (hall : ∀ (tNext : ℕ) (coins' : ℕ → Bool),
      tPrev ≤ tNext → tNext ≤ T →
      (∀ s < tPrev, coins' s = coins s) →
      (∀ s, tPrev ≤ s → s < tNext → M.kind (runAt M input coins' s).state = .universal) →
      M.kind (runAt M input coins' tNext).state ≠ .universal →
      M.AcceptsWithin input (T - tNext) (runAt M input coins' tNext)) :
    M.AcceptsWithin input (T - tPrev) (runAt M input coins tPrev) := by
  obtain ⟨d, hd⟩ : ∃ d, T - tPrev = d := ⟨T - tPrev, rfl⟩
  induction d generalizing tPrev coins with
  | zero =>
    have hne := isHalted_ne_mode M (hhalt [] (by simp only [List.length_nil, hd])) true
    exact hall tPrev coins le_rfl h1 (fun _ _ => rfl) (fun _ h1' h2' => by omega) hne
  | succ d ih =>
    by_cases hk : M.kind (runAt M input coins tPrev).state = .universal
    · rw [hd, RandomAccessAltMachine.AcceptsWithin, hk]
      intro b
      let coins1 : ℕ → Bool := fun s => if s = tPrev then b else coins s
      obtain ⟨hnext1, hhalt1⟩ := runAt_update_coin_step M coins tPrev T b (by omega) hhalt
      have hacc1 := ih (tPrev := tPrev + 1) (coins := coins1) (by omega) hhalt1
        (fun tNext coins' ht1 ht2 hca hstay hexit =>
          hall tNext coins' (by omega) ht2
            (fun s hs => by
              rw [hca s (by omega)]
              simp only [coins1, ne_of_lt hs, ↓reduceIte])
            (fun s hs1 hs2 => by
              by_cases hsp : s = tPrev
              · subst hsp
                have hc' : runAt M input coins' s = runAt M input coins s :=
                  runAt_congr M input fun u hu => by
                    rw [hca u (by omega)]
                    simp only [coins1, ne_of_lt hu, ↓reduceIte]
                rw [hc']
                exact hk
              · exact hstay s (by omega) hs2)
            hexit)
        (by omega)
      rwa [hnext1, show T - (tPrev + 1) = d by omega] at hacc1
    · exact hall tPrev coins le_rfl h1 (fun _ _ => rfl) (fun _ h1' h2' => by omega) hk

/-- Shared outer quantifier lift for both `phaseFormula_iff_zero` and `phaseFormula_iff_succ`:
lifts a continuation equivalence `hbody` at the phase exit `(tNext, trNext)` through
`validPhaseFormula` and the mode's existential or universal quantifier. -/
private theorem phaseQuant_iff {Q S B : ℕ} (eState : State ≃ Fin Q)
    (hS : ∀ q : State, (eState q).val < 2 ^ S)
    {w : List Bool} (hw : 2 ≤ w.length)
    {h T : ℕ} (hhpos : 0 < h) (hpow : 2 ^ h < w.length) (h2space : 2 * (B * h) + 2 < w.length)
    (hTB : T < B * h) (mode : Bool) (tPrev : ℕ) (htPrev : tPrev ≤ T)
    (coins : ℕ → Bool) (trPrev : TraceVar k S B → Fin w.length)
    (hmatchPrev : TraceMatchesRun M eState w h coins tPrev trPrev)
    (hhalt : ∀ bs : List Bool, bs.length = T - tPrev →
      M.IsHalted (M.stepCoins w bs (runAt M w coins tPrev)).state)
    (body : (language (wordLanguage Bool)).Formula
      ((Fin 3 ⊕ TraceVar k S B) ⊕ (Unit ⊕ TraceVar k S B)))
    (hbody : ∀ (tNext : Fin w.length) (trNext : TraceVar k S B → Fin w.length)
      (coins' : ℕ → Bool), tPrev ≤ tNext.val → tNext.val ≤ T →
      (∀ s < tPrev, coins' s = coins s) →
      M.kind (runAt M w coins' tNext.val).state ≠ (if mode then .universal else .existential) →
      TraceMatchesRun M eState w h coins' tNext.val trNext →
      ((letI : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
        letI : Fact (2 ≤ w.length) := ⟨hw⟩
        body.Realize (Sum.elim
          (Sum.elim ![⟨h, lt_trans Nat.lt_two_pow_self hpow⟩, ⟨T, lt_trans hTB (by omega)⟩,
            ⟨tPrev, lt_trans (lt_of_le_of_lt htPrev hTB) (by omega)⟩] trPrev)
          (Sum.elim (fun _ => tNext) trNext))) ↔
        M.AcceptsWithin w (T - tNext.val) (runAt M w coins' tNext.val))) :
    letI : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
    letI : Fact (2 ≤ w.length) := ⟨hw⟩
    let valid := validPhaseFormula M eState (.var (.inl (.inl 0))) (.var (.inl (.inl 1))) mode
      (.var (.inl (.inl 2))) (fun p => .var (.inl (.inr p))) (.var (.inr (.inl ())))
      (fun p => .var (.inr (.inr p)))
    ((if mode then Formula.iAlls (Unit ⊕ TraceVar k S B) (valid.imp body)
      else Formula.iExs (Unit ⊕ TraceVar k S B) (valid ⊓ body)).Realize
        (Sum.elim ![⟨h, lt_trans Nat.lt_two_pow_self hpow⟩, ⟨T, lt_trans hTB (by omega)⟩,
          ⟨tPrev, lt_trans (lt_of_le_of_lt htPrev hTB) (by omega)⟩] trPrev)) ↔
      M.AcceptsWithin w (T - tPrev) (runAt M w coins tPrev) := by
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  have hu_split (u : Unit ⊕ TraceVar k S B → Fin w.length) :
      u = Sum.elim (fun _ => u (.inl ())) (fun p => u (.inr p)) := funext fun x => by
    rcases x with ⟨⟩ | p <;> rfl
  cases mode with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Formula.realize_iExs, Formula.realize_inf]
    constructor
    · rintro ⟨u, hval, hb⟩
      rw [hu_split u] at hval hb
      obtain ⟨hpt, htT, hca, hstay, hexit, hmatchEnd⟩ :=
        validPhase_sound M eState hS hw hhpos hpow h2space hTB (mode := false) htPrev hmatchPrev
          (tNext := u (.inl ())) (trNext := fun p => u (.inr p)) hval
      rw [← runAt_congr M w hca]
      exact acceptsWithin_phase_stay M (mode := false) hpt htT hstay
        ((hbody (u (.inl ())) (fun p => u (.inr p)) _ hpt htT hca hexit hmatchEnd).mp hb)
    · intro hacc
      obtain ⟨tNext, coins', ht1, ht2, hca, hstay, hexit, haccEnd⟩ :=
        exists_existential_exit M htPrev hhalt hacc
      obtain ⟨hmatchNext, hval⟩ :=
        validPhase_complete M eState hS hw hhpos hpow h2space hTB (mode := false)
          ht1 ht2 hca hmatchPrev hstay hexit
      let tFin : Fin w.length := ⟨tNext, lt_trans (lt_of_le_of_lt ht2 hTB) (by omega)⟩
      exact ⟨Sum.elim (fun _ => tFin) (packExtTrace M eState w h hpow tPrev trPrev coins'), hval,
        (hbody tFin _ coins' ht1 ht2 hca hexit hmatchNext).mpr haccEnd⟩
  | true =>
    simp only [↓reduceIte, Formula.realize_iAlls, Formula.realize_imp]
    constructor
    · intro hall
      refine acceptsWithin_of_forall_universal_exit M htPrev hhalt
        fun tNext coins' ht1 ht2 hca hstay hexit => ?_
      obtain ⟨hmatchNext, hval⟩ :=
        validPhase_complete M eState hS hw hhpos hpow h2space hTB (mode := true)
          ht1 ht2 hca hmatchPrev hstay hexit
      let tFin : Fin w.length := ⟨tNext, lt_trans (lt_of_le_of_lt ht2 hTB) (by omega)⟩
      exact (hbody tFin _ coins' ht1 ht2 hca hexit hmatchNext).mp
        (hall (Sum.elim (fun _ => tFin) (packExtTrace M eState w h hpow tPrev trPrev coins')) hval)
    · intro hacc u hval
      rw [hu_split u] at hval ⊢
      obtain ⟨hpt, htT, hca, hstay, hexit, hmatchEnd⟩ :=
        validPhase_sound M eState hS hw hhpos hpow h2space hTB (mode := true) htPrev hmatchPrev
          (tNext := u (.inl ())) (trNext := fun p => u (.inr p)) hval
      have haccEnd := acceptsWithin_phase_stay M (mode := true) hpt htT hstay
        ((runAt_congr M w hca).symm ▸ hacc)
      exact (hbody (u (.inl ())) (fun p => u (.inr p)) _ hpt htT hca hexit hmatchEnd).mpr haccEnd

omit [Finite State] in
/-- Crossing from one alternating mode to the opposite mode consumes at least one alternation
from the remaining budget. -/
private theorem remRuns_of_mode_switch {w : List Bool} {T remAlt : ℕ} {mode : Bool}
    {tPrev tNext : ℕ} {coins coins' : ℕ → Bool}
    (ht1 : tPrev ≤ tNext) (ht2 : tNext ≤ T) (hca : ∀ s < tPrev, coins' s = coins s)
    (hkPrev : M.kind (runAt M w coins tPrev).state = (if mode then .universal else .existential))
    (hnextMode : M.kind (runAt M w coins' tNext).state =
      (if !mode then .universal else .existential))
    (hruns : ∀ bs : List Bool, bs.length = T - tPrev →
      M.IsHalted (M.stepCoins w bs (runAt M w coins tPrev)).state ∧
      M.altCount w bs (runAt M w coins tPrev) ≤ remAlt + 1) :
    ∀ bs : List Bool, bs.length = T - tNext →
      M.IsHalted (M.stepCoins w bs (runAt M w coins' tNext)).state ∧
      M.altCount w bs (runAt M w coins' tNext) ≤ remAlt := by
  intro bs hbs
  let seg := List.ofFn fun i : Fin (tNext - tPrev) => coins' (tPrev + i.val)
  have hlen : (seg ++ bs).length = T - tPrev := by
    simp only [List.length_append, seg, List.length_ofFn, hbs]
    omega
  have hstep : M.stepCoins w seg (runAt M w coins tPrev) = runAt M w coins' tNext := by
    rw [← runAt_congr M w hca, ← runAt_add, Nat.add_sub_of_le ht1]
  obtain ⟨hh, ha⟩ := hruns (seg ++ bs) hlen
  rw [stepCoins_append, hstep] at hh
  rw [altCount_append, hstep] at ha
  have hge1 : 1 ≤ M.altCount w seg (runAt M w coins tPrev) := by
    cases mode with
    | false =>
      exact altCount_ge_one_of_mode_switch M (Or.inl ⟨rfl, rfl⟩) hkPrev (hstep.symm ▸ hnextMode)
    | true =>
      exact altCount_ge_one_of_mode_switch M (Or.inr ⟨rfl, rfl⟩) hkPrev (hstep.symm ▸ hnextMode)
  exact ⟨hh, by omega⟩

/-- Main phase-induction equivalence: `phaseFormula M eState remAlt mode` holds on a valid prefix
`(tPrev, trPrev)` iff `M` accepts within the remaining `T - tPrev` steps. -/
private theorem phaseFormula_iff {Q S B : ℕ} (eState : State ≃ Fin Q)
    (hS : ∀ q : State, (eState q).val < 2 ^ S)
    {w : List Bool} (hw : 2 ≤ w.length)
    {h T : ℕ} (hhpos : 0 < h) (hpow : 2 ^ h < w.length) (h2space : 2 * (B * h) + 2 < w.length)
    (hTB : T < B * h) :
    ∀ (remAlt : ℕ) (mode : Bool) (tPrev : ℕ) (htPrev : tPrev ≤ T)
      (coins : ℕ → Bool) (trPrev : TraceVar k S B → Fin w.length),
      TraceMatchesRun M eState w h coins tPrev trPrev →
      M.kind (runAt M w coins tPrev).state = (if mode then .universal else .existential) →
      (∀ bs : List Bool, bs.length = T - tPrev →
        M.IsHalted (M.stepCoins w bs (runAt M w coins tPrev)).state ∧
        M.altCount w bs (runAt M w coins tPrev) ≤ remAlt) →
      ((letI : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
        letI : Fact (2 ≤ w.length) := ⟨hw⟩
        (phaseFormula M eState remAlt mode).Realize
          (Sum.elim ![⟨h, lt_trans Nat.lt_two_pow_self hpow⟩,
            ⟨T, lt_trans hTB (by omega)⟩, ⟨tPrev, lt_trans (lt_of_le_of_lt htPrev hTB) (by omega)⟩]
            trPrev)) ↔
        M.AcceptsWithin w (T - tPrev) (runAt M w coins tPrev)) := by
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  have hquant := phaseQuant_iff M eState hS hw hhpos hpow h2space hTB
  intro remAlt
  induction remAlt with
  | zero =>
    intro mode tPrev htPrev coins trPrev hmatchPrev hkPrev hruns
    refine hquant mode tPrev htPrev coins trPrev hmatchPrev (fun bs hbs => (hruns bs hbs).1) _
      fun tNext trNext coins' ht1 ht2 hca hexit hmatchEnd => ?_
    rw [realize_kindAtFormula M eState hS (hmatchEnd.1 tNext.val le_rfl) rfl rfl (fun _ => rfl)]
    refine ⟨acceptsWithin_of_accept M w _, fun haccEnd => ?_⟩
    cases hkn : M.kind (runAt M w coins' tNext.val).state with
    | accept => rfl
    | reject => exact absurd haccEnd (not_acceptsWithin_of_reject M w _ hkn)
    | existential | universal =>
      have hsw : ((if mode then AltStateKind.universal else .existential) = .existential ∧
          M.kind (runAt M w coins' tNext.val).state = .universal) ∨
          ((if mode then AltStateKind.universal else .existential) = .universal ∧
          M.kind (runAt M w coins' tNext.val).state = .existential) := by
        cases mode <;> simp only [Bool.false_eq_true, ↓reduceIte] at hexit <;>
          first | exact absurd hkn hexit | exact Or.inl ⟨rfl, hkn⟩ | exact Or.inr ⟨rfl, hkn⟩
      let seg := List.ofFn fun i : Fin (tNext.val - tPrev) => coins' (tPrev + i.val)
      let pad := List.replicate (T - tNext.val) false
      have hlen : (seg ++ pad).length = T - tPrev := by
        simp only [List.length_append, seg, List.length_ofFn, pad, List.length_replicate]
        omega
      have halt0 := (hruns (seg ++ pad) hlen).2
      rw [altCount_append] at halt0
      have hstep : M.stepCoins w seg (runAt M w coins tPrev) = runAt M w coins' tNext.val := by
        rw [← runAt_congr M w hca, ← runAt_add, Nat.add_sub_of_le ht1]
      have hge1 := altCount_ge_one_of_mode_switch M hsw hkPrev (by rw [hstep])
      omega
  | succ remAlt ih =>
    intro mode tPrev htPrev coins trPrev hmatchPrev hkPrev hruns
    refine hquant mode tPrev htPrev coins trPrev hmatchPrev (fun bs hbs => (hruns bs hbs).1) _
      fun tNext trNext coins' hpt htT hca hexit hmatchEnd => ?_
    simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_relabel]
    have hrelabel :
        (phaseFormula M eState remAlt (!mode)).Realize
          (Sum.elim (Sum.elim ![⟨h, lt_trans Nat.lt_two_pow_self hpow⟩,
            ⟨T, lt_trans hTB (by omega)⟩,
            ⟨tPrev, lt_trans (lt_of_le_of_lt htPrev hTB) (by omega)⟩] trPrev)
            (Sum.elim (fun _ => tNext) trNext) ∘
            fun x => match x with
              | .inl 0 => .inl (.inl 0)
              | .inl 1 => .inl (.inl 1)
              | .inl 2 => .inr (.inl ())
              | .inr p => .inr (.inr p)) ↔
        (phaseFormula M eState remAlt (!mode)).Realize
          (Sum.elim ![⟨h, lt_trans Nat.lt_two_pow_self hpow⟩, ⟨T, lt_trans hTB (by omega)⟩,
            ⟨tNext.val, lt_trans (lt_of_le_of_lt htT hTB) (by omega)⟩] trNext) :=
      iff_of_eq (congrArg _ (funext fun x => by
        rcases x with i | p
        · fin_cases i <;> rfl
        · rfl))
    have hkd (kd : AltStateKind) :=
      realize_kindAtFormula M eState hS (hmatchEnd.1 tNext.val le_rfl)
        (h := .var (.inl (.inl 0))) (tr := fun p => .var (.inr (.inr p)))
        (s := .var (.inr (.inl ())))
        (v := Sum.elim (Sum.elim ![⟨h, lt_trans Nat.lt_two_pow_self hpow⟩,
          ⟨T, lt_trans hTB (by omega)⟩, ⟨tPrev, lt_trans (lt_of_le_of_lt htPrev hTB) (by omega)⟩]
          trPrev) (Sum.elim (fun _ => tNext) trNext)) (kd := kd) rfl rfl (fun _ => rfl)
    constructor
    · rintro (haccF | ⟨hnextK, hcont⟩)
      · exact acceptsWithin_of_accept M w _ ((hkd .accept).mp haccF)
      · have hnk := (hkd _).mp hnextK
        exact (ih (!mode) tNext.val htT coins' trNext hmatchEnd hnk
          (remRuns_of_mode_switch M hpt htT hca hkPrev hnk hruns)).mp (hrelabel.mp hcont)
    · intro haccEnd
      cases hkn : M.kind (runAt M w coins' tNext.val).state with
      | accept => exact Or.inl ((hkd .accept).mpr hkn)
      | reject => exact absurd haccEnd (not_acceptsWithin_of_reject M w _ hkn)
      | existential | universal =>
        have hnk : M.kind (runAt M w coins' tNext.val).state =
            (if !mode then .universal else .existential) := by
          cases mode <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true,
            ↓reduceIte] at hexit ⊢ <;> first | exact absurd hkn hexit | exact hkn
        exact Or.inr ⟨(hkd _).mpr hnk, hrelabel.mpr ((ih (!mode) tNext.val htT coins' trNext
          hmatchEnd hnk (remRuns_of_mode_switch M hpt htT hca hkPrev hnk hruns)).mpr haccEnd)⟩

/-- Realization of `largeMachineSentence` on any word `w` large enough to fit `B`-word packed
traces: holds iff `M` accepts `w` within `T = B * Nat.log2 (w.length - 1) - 1` steps. -/
private theorem largeMachineSentence_realize_iff {Q S B alt : ℕ} (eState : State ≃ Fin Q)
    (hS : ∀ q : State, (eState q).val < 2 ^ S) (hBpos : 1 ≤ B)
    {w : List Bool} (hw : 2 ≤ w.length)
    (hh2 : 2 ≤ Nat.log2 (w.length - 1)) (hpow : 2 ^ Nat.log2 (w.length - 1) < w.length)
    (h2space : 2 * (B * Nat.log2 (w.length - 1)) + 2 < w.length)
    (hrunsT : M.RunsInTimeAndAlt w (B * Nat.log2 (w.length - 1) - 1) alt) :
    M.AcceptsWithin w (B * Nat.log2 (w.length - 1) - 1) M.initCfg ↔
      (largeMachineSentence M (S := S) eState B alt).Realize (ofWord w hw) := by
  set h := Nat.log2 (w.length - 1)
  set T := B * h - 1
  have hBh_pos : 1 ≤ B * h := by nlinarith
  have hTB : T < B * h := by dsimp only [T]; omega
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  have hmode_branch (mode : Bool)
      (hkq : M.kind M.q₀ = (if mode then .universal else .existential)) :
      M.AcceptsWithin w T M.initCfg ↔
        Sentence.Realize (L := language (wordLanguage Bool)) (ofWord w hw)
          (Formula.iExs (Fin 3 ⊕ TraceVar k S B) (
            let h' : (language (wordLanguage Bool)).Term (Empty ⊕ (Fin 3 ⊕ TraceVar k S B)) :=
              .var (.inr (.inl 0))
            let T' : (language (wordLanguage Bool)).Term (Empty ⊕ (Fin 3 ⊕ TraceVar k S B)) :=
              .var (.inr (.inl 1))
            let t0 : (language (wordLanguage Bool)).Term (Empty ⊕ (Fin 3 ⊕ TraceVar k S B)) :=
              .var (.inr (.inl 2))
            let tr0 : TraceVar k S B →
                (language (wordLanguage Bool)).Term (Empty ⊕ (Fin 3 ⊕ TraceVar k S B)) :=
              fun p => .var (.inr (.inr p))
            highestBit (wordLanguage Bool) (max (wordLanguage Bool)) h' ⊓
            Formula.iExs Unit (scaleEq (wordLanguage Bool) B (h'.relabel Sum.inl) (.var (.inr ())) ⊓
              addEq (wordLanguage Bool) (T'.relabel Sum.inl) (one (wordLanguage Bool))
                (.var (.inr ()))) ⊓
            t0.equal (zero (wordLanguage Bool)) ⊓
            stateAtFormula (k := k) eState h' tr0 t0 M.q₀ ⊓
            (phaseFormula M eState alt mode).relabel Sum.inr)) := by
    rw [Sentence.Realize]
    fo_simp [and_assoc, ← Fin.val_inj]
    have hparams (u : Fin 3 ⊕ TraceVar k S B → Fin w.length) :
        (2 ^ (u (.inl 0)).val ≤ w.length - 1 ∧ w.length - 1 < 2 ^ ((u (.inl 0)).val + 1) ∧
         (∃ bhu : Unit → Fin w.length, B * (u (.inl 0)).val = (bhu ()).val ∧
           (u (.inl 1)).val + 1 = (bhu ()).val) ∧
         (u (.inl 2)).val = 0) ↔
        (u (.inl 0)).val = h ∧ (u (.inl 1)).val = T ∧ (u (.inl 2)).val = 0 := by
      have hn1 : w.length - 1 ≠ 0 := by omega
      constructor
      · rintro ⟨h1, h2, ⟨bhu, hb1, hb2⟩, h3⟩
        have hh_eq : (u (.inl 0)).val = h :=
          le_antisymm ((Nat.le_log2 hn1).mpr h1) (Nat.le_of_lt_succ ((Nat.log2_lt hn1).mpr h2))
        have hBh : (u (.inl 1)).val + 1 = B * h := by rw [hb2, ← hb1, hh_eq]
        exact ⟨hh_eq, by dsimp only [T]; omega, h3⟩
      · rintro ⟨h0, h1, h2⟩
        exact ⟨h0 ▸ Nat.log2_self_le hn1, h0 ▸ (Nat.log2_lt hn1).mp (Nat.lt_succ_self h),
          ⟨fun _ => ⟨B * h, by omega⟩, by dsimp only; rw [h0],
            by dsimp only [T] at h1 ⊢; omega⟩, h2⟩
    constructor
    · intro hacc
      let tr0 : TraceVar k S B → Fin w.length :=
        packRunTrace M (S := S) (B := B) eState w h hpow (fun _ => false)
      have hm0 : TraceMatchesRun M (S := S) (B := B) eState w h (fun _ => false) 0 tr0 :=
        traceMatchesRun_packRunTrace M (S := S) (B := B) eState w h hpow (fun _ => false) 0
          (by omega) (fun _ hs => by omega)
      let p0 : Fin 3 → Fin w.length :=
        ![⟨h, lt_trans Nat.lt_two_pow_self hpow⟩, ⟨T, by dsimp only [T]; omega⟩, ⟨0, by omega⟩]
      refine ⟨Sum.elim p0 tr0, ?_⟩
      obtain ⟨hp1, hp2, hp3, hp4⟩ := (hparams (Sum.elim p0 tr0)).mpr ⟨rfl, rfl, rfl⟩
      refine ⟨hp1, hp2, hp3, hp4, (realize_stateAtFormula eState _ _ _ M.q₀ _).mpr (hm0.1 0 le_rfl),
        ?_⟩
      have hiff := phaseFormula_iff M eState hS hw (by omega) hpow h2space hTB alt mode 0
        (Nat.zero_le T) (fun _ => false) tr0 hm0 hkq
        (by simpa only [Nat.sub_zero, runAt, RandomAccessAltMachine.RunsInTimeAndAlt] using hrunsT)
      exact hiff.mpr (by simpa only [Nat.sub_zero, runAt] using hacc)
    · rintro ⟨u, hp1, hp2, hp3, hp4, hst0, hph⟩
      obtain ⟨hu0, hu1, hu2⟩ := (hparams u).mp ⟨hp1, hp2, hp3, hp4⟩
      rw [realize_stateAtFormula] at hst0
      fo_simp [hu0, hu2] at hst0
      have hu_eq : u = Sum.elim ![⟨h, lt_trans Nat.lt_two_pow_self hpow⟩, ⟨T, by omega⟩,
          ⟨0, by omega⟩] (fun p => u (.inr p)) := funext fun x => by
        rcases x with i | p
        · fin_cases i <;> exact Fin.ext (by assumption)
        · rfl
      have hm0 : TraceMatchesRun M (S := S) (B := B) eState w h (fun _ => false) 0
          (fun p => u (.inr p)) :=
        ⟨fun s hs b => (show s = 0 by omega) ▸ hst0 b, fun _ hs => by omega⟩
      rw [hu_eq] at hph
      have hiff := phaseFormula_iff M eState hS hw (by omega) hpow h2space hTB alt mode 0
        (Nat.zero_le T) (fun _ => false) (fun p => u (.inr p)) hm0 hkq
        (by simpa only [Nat.sub_zero, runAt, RandomAccessAltMachine.RunsInTimeAndAlt] using hrunsT)
      simpa only [Nat.sub_zero, runAt] using hiff.mp hph
  unfold largeMachineSentence
  cases hkq : M.kind M.q₀ with
  | accept =>
    simp only [Sentence.realize_top, iff_true]
    exact acceptsWithin_of_accept M w T hkq
  | reject =>
    change _ ↔ Formula.Realize (⊥ : (language (wordLanguage Bool)).Formula Empty) default
    simp only [Formula.realize_bot, iff_false]
    exact not_acceptsWithin_of_reject M w T (cfg := M.initCfg) hkq
  | existential => exact hmode_branch false hkq
  | universal => exact hmode_branch true hkq

/-- **`BoundedAltLogTime ⊆ LH`**: every language decided by a bounded-alternation logarithmic-time
random-access machine is definable in `FO(≤, BIT)`. -/
private theorem BoundedAltLogTime_subset_LH {α : Type} (enc : α ↪ List Bool) :
    BoundedAltLogTime enc ⊆ LH enc := by
  rintro A ⟨k, State, hfin, M, c₁, c₂, alt, hdec⟩
  let Q := Nat.card State
  let eState : State ≃ Fin Q := Finite.equivFin State
  let S := Nat.size Q
  have hS (q : State) : (eState q).val < 2 ^ S :=
    lt_trans (eState q).isLt (Nat.lt_size_self Q)
  let B := 2 * c₁ + c₂ + 2
  obtain ⟨N₀, hN₀5, hN₀⟩ := exists_large_threshold B
  let imgA : Set (List Bool) := {w | ∃ a, enc a = w ∧ a ∈ A}
  refine ⟨smallWordFormula imgA N₀ ⊔
      (largeLengthSentence N₀ ⊓ largeMachineSentence M (S := S) eState B alt),
    fun a ha => ?_⟩
  have haux : ∀ (w : List Bool) (hw : 2 ≤ w.length), enc a = w →
      (a ∈ A ↔ (smallWordFormula imgA N₀ ⊔
        (largeLengthSentence N₀ ⊓ largeMachineSentence M (S := S) eState B alt)).Realize
        (ofWord w hw)) := by
    intro w hw hw_eq
    have hmem_img : w ∈ imgA ↔ a ∈ A :=
      ⟨fun ⟨a', heq, ha'⟩ => (enc.injective (heq.trans hw_eq.symm)) ▸ ha',
        fun ha' => ⟨a, hw_eq, ha'⟩⟩
    rw [Sentence.realize_sup, realize_smallWordFormula, Sentence.realize_inf,
      realize_largeLengthSentence (by omega : 1 ≤ N₀)]
    by_cases hlt : w.length < N₀
    · simp only [hlt, true_and, hmem_img, show ¬ N₀ ≤ w.length by omega, false_and, or_false]
    · have hge : N₀ ≤ w.length := by omega
      simp only [hlt, false_and, false_or, hge, true_and]
      obtain ⟨hh2, hpow, hlogn, h2space⟩ := hN₀ w.length hge
      set h := Nat.log2 (w.length - 1)
      set T := B * h - 1
      have htLeT : c₁ * (Nat.log2 w.length + 1) + c₂ ≤ T := by
        have h1 : c₁ * (Nat.log2 w.length + 1) ≤ c₁ * (2 * h) := Nat.mul_le_mul_left c₁ hlogn
        have h2 : c₁ * (2 * h) + c₂ + 1 ≤ B * h := by dsimp only [B]; nlinarith
        dsimp only [T]
        omega
      obtain ⟨hruns0, hacc0⟩ := hdec a
      dsimp only at hruns0 hacc0
      rw [hw_eq] at hruns0 hacc0
      have hrunsT : M.RunsInTimeAndAlt w T alt := by
        intro coins hclen
        have hsplit : coins = coins.take (c₁ * (Nat.log2 w.length + 1) + c₂) ++
            coins.drop (c₁ * (Nat.log2 w.length + 1) + c₂) := (List.take_append_drop _ _).symm
        have hlen1 : (coins.take (c₁ * (Nat.log2 w.length + 1) + c₂)).length =
            c₁ * (Nat.log2 w.length + 1) + c₂ := by
          rw [List.length_take]
          omega
        obtain ⟨hh1, ha1⟩ := hruns0 _ hlen1
        rw [hsplit, stepCoins_append, stepCoins_of_halted M w _ hh1, altCount_append,
          altCount_of_halted M w _ hh1, Nat.add_zero]
        exact ⟨hh1, ha1⟩
      have haccT : a ∈ A ↔ M.AcceptsWithin w T M.initCfg := by
        rw [hacc0]
        exact ⟨acceptsWithin_mono M w htLeT,
          acceptsWithin_of_halted_stepCoins M w (fun bs hbs => (hruns0 bs hbs).1)⟩
      rw [haccT]
      exact largeMachineSentence_realize_iff M eState hS (by dsimp only [B]; omega) hw hh2 hpow
        h2space hrunsT
  exact haux (enc a) ha rfl

end MachineToFO

/-! ### `LH ⊆ BoundedAltLogTime` via compositional `NNF` compilation -/

section FOToMachine

/-- Terms in `language (wordLanguage Bool)` with `m` bound variables and no free variables. -/
private inductive NNFTerm (m : ℕ) where
  | var (i : Fin m)
  | zero
  | one
  | max

private def NNFTerm.ofTerm {m : ℕ} :
    (language (wordLanguage Bool)).Term (Empty ⊕ Fin m) → NNFTerm m
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => .var i
  | .func (.inl f) _ => Empty.elim f
  | .func (.inr .zero) _ => .zero
  | .func (.inr .one) _ => .one
  | .func (.inr .max) _ => .max

private def NNFTerm.eval {n m : ℕ} (env : Fin m → Fin n) : NNFTerm m → ℕ
  | .var i => (env i).val
  | .zero => 0
  | .one => 1
  | .max => n - 1

private theorem NNFTerm.eval_lt {n m : ℕ} (hn : 2 ≤ n) (env : Fin m → Fin n) (t : NNFTerm m) :
    t.eval env < n := by
  cases t with
  | var i => exact (env i).isLt
  | zero => simp only [NNFTerm.eval]; omega
  | one => simp only [NNFTerm.eval]; omega
  | max => simp only [NNFTerm.eval]; omega

private theorem NNFTerm.eval_ofTerm {w : List Bool} (hw : 2 ≤ w.length) {m : ℕ}
    (t : (language (wordLanguage Bool)).Term (Empty ⊕ Fin m)) (v : Fin m → Fin w.length) :
    (NNFTerm.ofTerm t).eval v =
      (@Term.realize _ (ofWord w hw) _ _ (Sum.elim Empty.elim v) t).val := by
  cases t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · rfl
  | func f ts =>
    rcases f with f | f
    · exact f.elim
    · cases f <;> rfl

/-- Atomic formulas over `language (wordLanguage Bool)` with `m` bound variables. -/
private inductive NNFAtom (m : ℕ) where
  | falsum
  | eq (t₁ t₂ : NNFTerm m)
  | lt (t₁ t₂ : NNFTerm m)
  | le (t₁ t₂ : NNFTerm m)
  | bit (t₁ t₂ : NNFTerm m)
  | letter (b : Bool) (t : NNFTerm m)

private def NNFAtom.eval (w : List Bool) (hw : 2 ≤ w.length) {m : ℕ}
    (env : Fin m → Fin w.length) : NNFAtom m → Bool
  | .falsum => false
  | .eq t₁ t₂ => decide (t₁.eval env = t₂.eval env)
  | .lt t₁ t₂ => decide (t₁.eval env < t₂.eval env)
  | .le t₁ t₂ => decide (t₁.eval env ≤ t₂.eval env)
  | .bit t₁ t₂ => (t₁.eval env).testBit (t₂.eval env)
  | .letter b t => decide (w[t.eval env]'(t.eval_lt hw env) = b)

/-- Negation-normal-form AST for `FO(≤, BIT)` formulas over binary words. -/
private inductive NNF : ℕ → Type where
  | lit {m : ℕ} (pos : Bool) (a : NNFAtom m) : NNF m
  | and {m : ℕ} (ψ₁ ψ₂ : NNF m) : NNF m
  | or {m : ℕ} (ψ₁ ψ₂ : NNF m) : NNF m
  | ex {m : ℕ} (ψ : NNF (m + 1)) : NNF m
  | all {m : ℕ} (ψ : NNF (m + 1)) : NNF m

private def NNF.maxVars : {m : ℕ} → NNF m → ℕ
  | m, .lit _ _ => m
  | _, .and ψ₁ ψ₂ => max ψ₁.maxVars ψ₂.maxVars
  | _, .or ψ₁ ψ₂ => max ψ₁.maxVars ψ₂.maxVars
  | _, .ex ψ => ψ.maxVars
  | _, .all ψ => ψ.maxVars

private theorem NNF.le_maxVars : {m : ℕ} → (ψ : NNF m) → m ≤ ψ.maxVars
  | _, .lit _ _ => le_rfl
  | _, .and ψ₁ _ => le_trans ψ₁.le_maxVars (le_max_left _ _)
  | _, .or ψ₁ _ => le_trans ψ₁.le_maxVars (le_max_left _ _)
  | _, .ex ψ => Nat.le_of_succ_le ψ.le_maxVars
  | _, .all ψ => Nat.le_of_succ_le ψ.le_maxVars

private def NNF.ofBoundedFormula :
    {m : ℕ} → Bool → (language (wordLanguage Bool)).BoundedFormula Empty m → NNF m
  | _, pos, .falsum => .lit pos .falsum
  | _, pos, .equal t₁ t₂ => .lit pos (.eq (.ofTerm t₁) (.ofTerm t₂))
  | _, pos, .rel (.inl .lt) ts => .lit pos (.lt (.ofTerm (ts 0)) (.ofTerm (ts 1)))
  | _, pos, .rel (.inl (.letter b)) ts => .lit pos (.letter b (.ofTerm (ts 0)))
  | _, pos, .rel (.inr .le) ts => .lit pos (.le (.ofTerm (ts 0)) (.ofTerm (ts 1)))
  | _, pos, .rel (.inr .bit) ts => .lit pos (.bit (.ofTerm (ts 0)) (.ofTerm (ts 1)))
  | _, true, .imp φ₁ φ₂ => .or (ofBoundedFormula false φ₁) (ofBoundedFormula true φ₂)
  | _, false, .imp φ₁ φ₂ => .and (ofBoundedFormula true φ₁) (ofBoundedFormula false φ₂)
  | _, true, .all ψ => .all (ofBoundedFormula true ψ)
  | _, false, .all ψ => .ex (ofBoundedFormula false ψ)

private def NNF.eval (w : List Bool) (hw : 2 ≤ w.length) :
    {m : ℕ} → NNF m → (Fin m → Fin w.length) → Prop
  | _, .lit pos a, env => (a.eval w hw env == pos) = true
  | _, .and ψ₁ ψ₂, env => ψ₁.eval w hw env ∧ ψ₂.eval w hw env
  | _, .or ψ₁ ψ₂, env => ψ₁.eval w hw env ∨ ψ₂.eval w hw env
  | _, .ex ψ, env => ∃ j : Fin w.length, ψ.eval w hw (Fin.snoc env j)
  | _, .all ψ, env => ∀ j : Fin w.length, ψ.eval w hw (Fin.snoc env j)

private theorem beq_bool_iff {b pos : Bool} {P : Prop} (h : b = true ↔ P) :
    (b == pos) = true ↔ if pos then P else ¬ P := by
  cases pos <;> cases b <;> simp_all

private theorem beq_decide_iff {P Q : Prop} [Decidable P] {pos : Bool} (h : P ↔ Q) :
    (decide P == pos) = true ↔ if pos then Q else ¬ Q :=
  beq_bool_iff (decide_eq_true_iff.trans h)

private theorem NNF.eval_ofBoundedFormula {w : List Bool} (hw : 2 ≤ w.length) :
    ∀ {m : ℕ} (pos : Bool)
      (φ : (language (wordLanguage Bool)).BoundedFormula Empty m)
      (v : Fin m → Fin w.length),
      (NNF.ofBoundedFormula pos φ).eval w hw v ↔
        if pos then @BoundedFormula.Realize _ (ofWord w hw) _ _ _ φ Empty.elim v
        else ¬ @BoundedFormula.Realize _ (ofWord w hw) _ _ _ φ Empty.elim v
  | _, pos, .falsum, _ =>
    beq_bool_iff (by simp only [NNFAtom.eval, Bool.false_eq_true, BoundedFormula.Realize])
  | _, pos, .equal t₁ t₂, v =>
    beq_decide_iff (by
      change (NNFTerm.ofTerm t₁).eval v = (NNFTerm.ofTerm t₂).eval v ↔
        @Term.realize _ (ofWord w hw) _ _ (Sum.elim Empty.elim v) t₁ =
          @Term.realize _ (ofWord w hw) _ _ (Sum.elim Empty.elim v) t₂
      rw [← Fin.val_inj, NNFTerm.eval_ofTerm hw t₁ v, NNFTerm.eval_ofTerm hw t₂ v])
  | _, pos, .rel (Sum.inl .lt) ts, v =>
    beq_decide_iff (by
      let xs : Fin 2 → Fin w.length := fun i =>
        @Term.realize _ (ofWord w hw) _ _ (Sum.elim Empty.elim v) (ts i)
      have hlt : @BoundedFormula.Realize _ (ofWord w hw) _ _ _
          (BoundedFormula.rel (L := language (wordLanguage Bool)) (Sum.inl .lt) ts) Empty.elim v ↔
          xs 0 < xs 1 := wordStructure.relMap_ltSymb w xs
      rw [hlt, Fin.lt_def, NNFTerm.eval_ofTerm hw (ts 0) v, NNFTerm.eval_ofTerm hw (ts 1) v])
  | _, pos, .rel (Sum.inl (.letter b)) ts, v =>
    beq_decide_iff (by
      let xs : Fin 1 → Fin w.length := fun i =>
        @Term.realize _ (ofWord w hw) _ _ (Sum.elim Empty.elim v) (ts i)
      have hrel : @BoundedFormula.Realize _ (ofWord w hw) _ _ _
          (BoundedFormula.rel (L := language (wordLanguage Bool)) (Sum.inl (.letter b)) ts)
          Empty.elim v ↔ w[(xs 0).val]'(xs 0).isLt = b :=
        wordStructure.relMap_letterSymb w b xs
      have hget : w[(NNFTerm.ofTerm (ts 0)).eval v]'((NNFTerm.ofTerm (ts 0)).eval_lt hw v) =
          w[(xs 0).val]'(xs 0).isLt := by
        congr 1
        exact NNFTerm.eval_ofTerm hw (ts 0) v
      exact (hrel.trans (by rw [hget])).symm)
  | _, pos, .rel (Sum.inr .le) ts, v =>
    beq_decide_iff (show (NNFTerm.ofTerm (ts 0)).eval v ≤ (NNFTerm.ofTerm (ts 1)).eval v ↔
        @BoundedFormula.Realize _ (ofWord w hw) _ _ _
          (BoundedFormula.rel (L := language (wordLanguage Bool)) (Sum.inr .le) ts) Empty.elim v by
      rw [NNFTerm.eval_ofTerm hw (ts 0) v, NNFTerm.eval_ofTerm hw (ts 1) v]
      exact Fin.le_def.symm)
  | _, pos, .rel (Sum.inr .bit) ts, v =>
    beq_bool_iff (show ((NNFTerm.ofTerm (ts 0)).eval v).testBit
          ((NNFTerm.ofTerm (ts 1)).eval v) = true ↔
        @BoundedFormula.Realize _ (ofWord w hw) _ _ _
          (BoundedFormula.rel (L := language (wordLanguage Bool)) (Sum.inr .bit) ts) Empty.elim v by
      rw [NNFTerm.eval_ofTerm hw (ts 0) v, NNFTerm.eval_ofTerm hw (ts 1) v]
      rfl)
  | _, true, .imp φ₁ φ₂, v => by
    have h1 := NNF.eval_ofBoundedFormula hw false φ₁ v
    have h2 := NNF.eval_ofBoundedFormula hw true φ₂ v
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    simp only [NNF.ofBoundedFormula, NNF.eval, ↓reduceIte, h1, h2]
    exact imp_iff_not_or.symm
  | _, false, .imp φ₁ φ₂, v => by
    have h1 := NNF.eval_ofBoundedFormula hw true φ₁ v
    have h2 := NNF.eval_ofBoundedFormula hw false φ₂ v
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    simp only [NNF.ofBoundedFormula, NNF.eval, Bool.false_eq_true, ↓reduceIte, h1, h2]
    exact not_imp.symm
  | _, true, .all ψ, v => by
    change (∀ j : Fin w.length, (NNF.ofBoundedFormula true ψ).eval w hw (Fin.snoc v j)) ↔
      ∀ j : Fin w.length, @BoundedFormula.Realize _ (ofWord w hw) _ _ _ ψ Empty.elim (Fin.snoc v j)
    refine forall_congr' fun j => ?_
    have ih := NNF.eval_ofBoundedFormula hw true ψ (Fin.snoc v j)
    simp only [↓reduceIte] at ih
    exact ih
  | _, false, .all ψ, v => by
    change (∃ j : Fin w.length, (NNF.ofBoundedFormula false ψ).eval w hw (Fin.snoc v j)) ↔
      ¬ ∀ j : Fin w.length,
        @BoundedFormula.Realize _ (ofWord w hw) _ _ _ ψ Empty.elim (Fin.snoc v j)
    rw [not_forall]
    refine exists_congr fun j => ?_
    have ih := NNF.eval_ofBoundedFormula hw false ψ (Fin.snoc v j)
    simp only [Bool.false_eq_true, ↓reduceIte] at ih
    exact ih

/-! #### Tape encoding, LSB-first comparison, and amortized binary decrement -/

/-- Canonical `L`-bit little-endian tape image of `v : ℕ` on cells `0 .. L - 1` (`none` elsewhere).
-/
private def tapeBits (L v : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < L then some (v.testBit z.toNat) else none

private theorem readIndexBits_tapeBits (L v fuel : ℕ) (hf : L < fuel) :
    readIndexBits (tapeBits L v) fuel 0 = List.ofFn (fun i : Fin L => v.testBit i.val) := by
  have hspec := readIndexBits_spec_unique (tapeBits L v) fuel L hf
    (by simp only [tapeBits, show ¬ (0 ≤ (L : ℤ) ∧ (L : ℤ) < L) by omega, ↓reduceIte])
    (fun c hc => by simp only [tapeBits, Nat.cast_nonneg, Nat.cast_lt.mpr hc, and_self,
      ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true])
  refine List.ext_getElem (by rw [hspec.1, List.length_ofFn]) fun i hi _ => ?_
  have hiL : i < L := hspec.1 ▸ hi
  have hg := hspec.2 i hiL
  simp only [tapeBits, Nat.cast_nonneg, Nat.cast_lt.mpr hiL, and_self, ↓reduceIte,
    Int.toNat_natCast, Option.some.injEq] at hg
  rw [List.getD_eq_getElem _ _ hi] at hg
  rw [List.getElem_ofFn]
  exact hg.symm

private theorem tapeBits_zero (v : ℕ) : tapeBits 0 v = fun _ => none := by
  funext z; simp only [tapeBits]; rw [ite_eq_right_iff]; intro h; omega

private theorem tapeBits_at {L v i : ℕ} (hi : i < L) :
    tapeBits L v (i : ℤ) = some (v.testBit i) := by
  simp only [tapeBits, Nat.cast_nonneg, Nat.cast_lt.mpr hi, and_self, ↓reduceIte,
    Int.toNat_natCast]

private theorem tapeBits_none {L v : ℕ} {z : ℤ} (hz : ¬ (0 ≤ z ∧ z < L)) :
    tapeBits L v z = none :=
  ite_eq_right_iff.mpr fun h => absurd h hz

private theorem lsbValue_readIndexBits_tapeBits {L v fuel : ℕ} (hf : L < fuel) (hv : v < 2 ^ L) :
    lsbValue (readIndexBits (tapeBits L v) fuel 0) = v := by
  rw [readIndexBits_tapeBits L v fuel hf, ← lowBits_eq_ofFn, lsbValue_lowBits hv]

private theorem tapeBits_eq_of_mod_eq {L u v : ℕ} (h : u % 2 ^ L = v % 2 ^ L) :
    tapeBits L u = tapeBits L v := by
  funext z
  simp only [tapeBits]
  split_ifs with hz
  · have hlt : z.toNat < L := by omega
    have hu : u.testBit z.toNat = (u % 2 ^ L).testBit z.toNat := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and]
    have hv : v.testBit z.toNat = (v % 2 ^ L).testBit z.toNat := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and]
    rw [hu, hv, h]
  · rfl

private theorem tapeBits_update_bit {i v : ℕ} :
    Function.update (tapeBits i v) (i : ℤ) (some (v.testBit i)) = tapeBits (i + 1) v := by
  funext z
  by_cases hz : z = (i : ℤ)
  · subst hz; rw [Function.update_self, tapeBits_at (Nat.lt_succ_self i)]
  · rw [Function.update_of_ne hz, tapeBits, tapeBits]
    simp only [show (0 ≤ z ∧ z < (i : ℕ)) ↔ (0 ≤ z ∧ z < (i + 1 : ℕ)) by omega]

private theorem tapeBits_update_none {i v : ℕ} :
    Function.update (tapeBits (i + 1) v) (i : ℤ) none = tapeBits i v := by
  funext z
  by_cases hz : z = (i : ℤ)
  · subst hz; rw [Function.update_self, tapeBits_none (by omega)]
  · rw [Function.update_of_ne hz, tapeBits, tapeBits]
    simp only [show (0 ≤ z ∧ z < (i + 1 : ℕ)) ↔ (0 ≤ z ∧ z < (i : ℕ)) by omega]

private theorem tapeBits_update_cell {L u v j : ℕ} {b : Bool} (hj : j < L)
    (hb : v.testBit j = b) (hrest : ∀ i < L, i ≠ j → v.testBit i = u.testBit i) :
    Function.update (tapeBits L u) (j : ℤ) (some b) = tapeBits L v := by
  funext z
  by_cases hz : z = (j : ℤ)
  · subst hz; rw [Function.update_self, tapeBits_at hj, hb]
  · rw [Function.update_of_ne hz]
    by_cases hL : 0 ≤ z ∧ z < (L : ℕ)
    · have hi : z.toNat < L := by omega
      have hne : z.toNat ≠ j := by omega
      simp only [tapeBits, hL, hrest z.toNat hi hne]
    · simp only [tapeBits_none hL]

private theorem nat_mod_pow_succ_eq (x k : ℕ) :
    x % 2 ^ (k + 1) = x % 2 ^ k + (x.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm (2 ^ k), Nat.add_comm]

/-- LSB-first streaming comparison update (`b₁` vs `b₂`, higher bits override lower bits). -/
private def updateCmp (cmp : Ordering) (b₁ b₂ : Bool) : Ordering :=
  if b₁ = b₂ then cmp else if b₁ then .gt else .lt

private def foldCmp (u v : ℕ) : ℕ → Ordering
  | 0 => .eq
  | k + 1 => updateCmp (foldCmp u v k) (u.testBit k) (v.testBit k)

private theorem foldCmp_eq_compare (u v k : ℕ) :
    foldCmp u v k = Ord.compare (u % 2 ^ k) (v % 2 ^ k) := by
  induction k with
  | zero => simp only [foldCmp, pow_zero, Nat.mod_one]; rfl
  | succ k ih =>
    rw [foldCmp, ih]
    have hu := nat_mod_pow_succ_eq u k
    have hv := nat_mod_pow_succ_eq v k
    have hu_lt : u % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hv_lt : v % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    rw [hu, hv]
    cases u.testBit k <;> cases v.testBit k <;>
      simp only [updateCmp, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero, Ord.compare,
        compareOfLessAndEq] <;>
      split_ifs <;> first | rfl | omega

/-- Trailing zero count of a positive natural number (0 for 0). -/
private def tz : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then 1 + tz ((n + 1) / 2) else 0

private theorem tz_testBit_lt {c j : ℕ} (hc : 0 < c) (hj : j < tz c) : c.testBit j = false := by
  induction c using Nat.strong_induction_on generalizing j with
  | _ c ih =>
    cases c with
    | zero => omega
    | succ c =>
      unfold tz at hj
      split_ifs at hj with heven
      · cases j with
        | zero =>
          simp only [Nat.testBit_zero, heven]; rfl
        | succ j =>
          rw [Nat.testBit_succ]
          exact ih ((c + 1) / 2) (by omega) (by omega) (by omega)
      · omega

private theorem tz_testBit_self {c : ℕ} (hc : 0 < c) : c.testBit (tz c) = true := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    cases c with
    | zero => omega
    | succ c =>
      unfold tz
      split_ifs with heven
      · rw [Nat.add_comm 1, Nat.testBit_succ]
        exact ih ((c + 1) / 2) (by omega) (by omega)
      · simp only [Nat.testBit_zero]
        have : (c + 1) % 2 = 1 := by omega
        simp only [this]; rfl

private theorem tz_lt_of_lt_two_pow {c L : ℕ} (hc : 0 < c) (hL : c < 2 ^ L) : tz c < L := by
  by_contra hge
  have hbit := tz_testBit_self hc
  have hge' : 2 ^ L ≤ 2 ^ tz c := Nat.pow_le_pow_right (by decide) (by omega)
  have hle := Nat.ge_two_pow_of_testBit hbit
  omega

private theorem two_pow_dvd_iff_le_tz {c r : ℕ} (hc : 0 < c) : 2 ^ r ∣ c ↔ r ≤ tz c := by
  induction c using Nat.strong_induction_on generalizing r with
  | _ c ih =>
    cases c with
    | zero => omega
    | succ c =>
      cases r with
      | zero => simp only [pow_zero, one_dvd, Nat.zero_le]
      | succ r =>
        unfold tz
        split_ifs with heven
        · have hdiv : 2 ^ (r + 1) ∣ c + 1 ↔ 2 ^ r ∣ (c + 1) / 2 := by
            rw [pow_succ', Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mod_eq_zero heven), Nat.mul_comm]
          rw [hdiv, ih ((c + 1) / 2) (by omega) (by omega)]
          omega
        · constructor
          · intro hdvd
            have h2 : 2 ∣ c + 1 := dvd_trans (by rw [pow_succ']; exact dvd_mul_right 2 _) hdvd
            omega
          · intro hle; omega

private theorem pred_testBit_eq {c j : ℕ} (hc : 0 < c) :
    (c - 1).testBit j =
      if j < tz c then true else if j = tz c then false else c.testBit j := by
  induction c using Nat.strong_induction_on generalizing j with
  | _ c ih =>
    cases c with
    | zero => omega
    | succ c =>
      have htz : tz (c + 1) = if (c + 1) % 2 = 0 then 1 + tz ((c + 1) / 2) else 0 := by rw [tz]
      by_cases heven : (c + 1) % 2 = 0
      · simp only [htz, heven, ↓reduceIte]
        cases j with
        | zero =>
          simp only [Nat.add_sub_cancel, Nat.testBit_zero]
          have h1 : c % 2 = 1 := by omega
          simp only [h1, show 0 < 1 + tz ((c + 1) / 2) by omega, ↓reduceIte]; rfl
        | succ j =>
          have hdiv : c / 2 = (c + 1) / 2 - 1 := by omega
          have h1 : j + 1 < 1 + tz ((c + 1) / 2) ↔ j < tz ((c + 1) / 2) := by omega
          have h2 : j + 1 = 1 + tz ((c + 1) / 2) ↔ j = tz ((c + 1) / 2) := by omega
          have hih := ih ((c + 1) / 2) (by omega) (j := j) (by omega)
          simp only [Nat.add_sub_cancel, Nat.testBit_succ, hdiv, h1, h2]
          exact hih
      · simp only [htz, heven, ↓reduceIte]
        cases j with
        | zero =>
          simp only [Nat.add_sub_cancel, Nat.testBit_zero, Nat.not_lt_zero, ↓reduceIte]
          have h0 : c % 2 = 0 := by omega
          simp only [h0]; rfl
        | succ j =>
          have hdiv : c / 2 = (c + 1) / 2 := by omega
          simp only [Nat.add_sub_cancel, Nat.testBit_succ, hdiv, Nat.not_lt_zero,
            Nat.succ_ne_zero, ↓reduceIte]

private theorem sum_div_two_pow_le (k L : ℕ) :
    ∑ r ∈ Finset.range L, k / 2 ^ (r + 1) ≤ k := by
  induction L generalizing k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_le]
  | succ L ih =>
    rw [Finset.sum_range_succ']
    simp only [zero_add, pow_one]
    have hshift (r : ℕ) : k / 2 ^ (r + 1 + 1) = (k / 2) / 2 ^ (r + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    simp only [hshift]
    have := ih (k / 2)
    omega

/-- Amortized binary-decrement bound: decrementing any `v < 2 ^ L` up to `k ≤ v` times incurs
total trailing-zero scan length at most `k + L`. -/
private theorem sum_tz_le {v L k : ℕ} (hv : v < 2 ^ L) (hk : k ≤ v) :
    ∑ t ∈ Finset.range k, tz (v - t) ≤ k + L := by
  have htz_sum (t : ℕ) (ht : t < k) :
      tz (v - t) = ∑ r ∈ Finset.range L, if 2 ^ (r + 1) ∣ v - t then 1 else 0 := by
    have hpos : 0 < v - t := by omega
    have hltL : tz (v - t) < L := tz_lt_of_lt_two_pow hpos (lt_of_le_of_lt (Nat.sub_le _ _) hv)
    have heq : (Finset.range L).filter (fun r => 2 ^ (r + 1) ∣ v - t) =
        Finset.range (tz (v - t)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, two_pow_dvd_iff_le_tz hpos]
      omega
    rw [← Finset.sum_filter, heq, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  calc ∑ t ∈ Finset.range k, tz (v - t)
      = ∑ t ∈ Finset.range k, ∑ r ∈ Finset.range L, if 2 ^ (r + 1) ∣ v - t then 1 else 0 :=
        Finset.sum_congr rfl fun t ht => htz_sum t (Finset.mem_range.mp ht)
    _ = ∑ r ∈ Finset.range L, ∑ t ∈ Finset.range k, if 2 ^ (r + 1) ∣ v - t then 1 else 0 :=
        Finset.sum_comm
    _ ≤ ∑ r ∈ Finset.range L, (k / 2 ^ (r + 1) + 1) := by
        refine Finset.sum_le_sum fun r _ => ?_
        set d := 2 ^ (r + 1)
        have hd : 0 < d := Nat.two_pow_pos _
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        -- Map each `t ∈ range k` with `d ∣ v - t` injectively into `range (k / d + 1)` via `t / d`
        -- or bound via quotient image `(v - t) / d ∈ Icc ((v - k) / d + 1) (v / d)`.
        have hinj : Set.InjOn (fun t => (v - t) / d)
            ↑((Finset.range k).filter (fun t => d ∣ v - t)) := by
          intro t₁ ht₁ t₂ ht₂ heq
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at ht₁ ht₂
          dsimp only at heq
          have h1 := Nat.mul_div_cancel' ht₁.2
          have h2 := Nat.mul_div_cancel' ht₂.2
          have : v - t₁ = v - t₂ := by rw [← h1, ← h2, heq]
          omega
        have hsub : ((Finset.range k).filter (fun t => d ∣ v - t)).image (fun t => (v - t) / d) ⊆
            Finset.Ioc ((v - k) / d) (v / d) := by
          intro q hq
          rw [Finset.mem_image] at hq
          obtain ⟨t, ht, rfl⟩ := hq
          rw [Finset.mem_filter, Finset.mem_range] at ht
          rw [Finset.mem_Ioc]
          refine ⟨?_, Nat.div_le_div_right (Nat.sub_le _ _)⟩
          have hmul : d * ((v - t) / d) = v - t := Nat.mul_div_cancel' ht.2
          have hlt : d * ((v - k) / d) < d * ((v - t) / d) := by
            have := Nat.mul_div_le (v - k) d
            omega
          exact Nat.lt_of_mul_lt_mul_left hlt
        have hcard : ((Finset.range k).filter (fun t => d ∣ v - t)).card ≤
            (Finset.Ioc ((v - k) / d) (v / d)).card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card hsub
        have hdiv_le : v / d - (v - k) / d ≤ k / d + 1 := by
          have h1 := Nat.div_add_mod (v - k) d
          have h2 := Nat.div_add_mod k d
          have h3 := Nat.div_add_mod v d
          have hm1 : (v - k) % d < d := Nat.mod_lt _ hd
          have hm2 : k % d < d := Nat.mod_lt _ hd
          have hm3 : v % d < d := Nat.mod_lt _ hd
          have hv_eq : (v - k) + k = v := Nat.sub_add_cancel hk
          have hmul : d * (v / d) < d * ((v - k) / d + k / d + 2) := by
            have heq : d * (v / d) + v % d =
                d * ((v - k) / d) + (v - k) % d + (d * (k / d) + k % d) := by
              rw [h1, h2, h3, hv_eq]
            rw [Nat.mul_add, Nat.mul_add]
            omega
          have hle : v / d < (v - k) / d + k / d + 2 := Nat.lt_of_mul_lt_mul_left hmul
          exact Nat.sub_le_of_le_add (by
            have hle' : v / d ≤ (v - k) / d + k / d + 1 := Nat.le_of_lt_succ hle
            linarith)
        rw [Nat.card_Ioc] at hcard
        omega
    _ = (∑ r ∈ Finset.range L, k / 2 ^ (r + 1)) + L := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    _ ≤ k + L := Nat.add_le_add_right (sum_div_two_pow_le k L) L

/-! #### Compositional `RandomAccessAltMachine` compiler for `NNF` -/

/-- Standard machine-state tape invariant before entering an `NNF m` sub-machine. -/
private def ValidEnvCfg {State : Type} (K m L n : ℕ) (env : Fin m → Fin n)
    (cfg : RandomAccessAltCfg (K + 2) State) : Prop :=
  cfg.indexPos = 0 ∧
  (∀ z, cfg.indexTape z = none) ∧
  cfg.workTapePos ⟨0, by omega⟩ = 0 ∧
  (∀ z, cfg.workTapes ⟨0, by omega⟩ z = tapeBits L (n - 1) z) ∧
  (∀ r : Fin m, ∃ hr : r.val + 1 < K + 2,
    cfg.workTapePos ⟨r.val + 1, hr⟩ = 0 ∧
    ∀ z, cfg.workTapes ⟨r.val + 1, hr⟩ z = tapeBits L (env r).val z) ∧
  (∀ j : Fin (K + 2), m + 1 ≤ j.val →
    cfg.workTapePos j = 0 ∧ ∀ z, cfg.workTapes j z = none)

private theorem validEnvCfg_workTapePos_zero {State : Type} {K m L n : ℕ}
    {env : Fin m → Fin n} {cfg : RandomAccessAltCfg (K + 2) State}
    (hvalid : ValidEnvCfg K m L n env cfg) (j : Fin (K + 2)) : cfg.workTapePos j = 0 := by
  obtain ⟨_, _, ht0p, _, hvr, hrest⟩ := hvalid
  by_cases hj0 : j.val = 0
  · exact (Fin.ext hj0 : j = ⟨0, by omega⟩) ▸ ht0p
  · by_cases hjm : j.val ≤ m
    · obtain ⟨hr, hp, _⟩ := hvr ⟨j.val - 1, by omega⟩
      exact (Fin.ext (by dsimp only; omega) : j = ⟨(j.val - 1) + 1, hr⟩) ▸ hp
    · exact (hrest j (by omega)).1

/-- Correctness, halting, and alternation specification for a compiled `NNF m` machine. -/
private def CompiledNNFSpec {K m : ℕ} {State : Type} (M : RandomAccessAltMachine (K + 2) State)
    (cL c0 alt : ℕ) (ψ : NNF m) : Prop :=
  ∀ (w : List Bool) (hw : 2 ≤ w.length) (env : Fin m → Fin w.length)
      (cfg : RandomAccessAltCfg (K + 2) State),
      let L := Nat.size (w.length - 1)
      cfg.state = M.q₀ →
      ValidEnvCfg K m L w.length env cfg →
      (∀ coins : List Bool, coins.length = cL * L + c0 →
        M.IsHalted (M.stepCoins w coins cfg).state ∧ M.altCount w coins cfg ≤ alt) ∧
      (M.AcceptsWithin w (cL * L + c0) cfg ↔ ψ.eval w hw env)

/-- Bundled compiled `RandomAccessAltMachine` for an `NNF m` formula with linear `O(L)` time and
constant alternation bounds. -/
private structure CompiledNNF (K m : ℕ) (ψ : NNF m) where
  State : Type
  fin : Finite State
  M : RandomAccessAltMachine (K + 2) State
  cL : ℕ
  c0 : ℕ
  alt : ℕ
  spec : CompiledNNFSpec M cL c0 alt ψ

/-- Lift a configuration's state along an injective map `f : S₁ → S₂`. -/
private def mapCfgState {k : ℕ} {S₁ S₂ : Type} (f : S₁ → S₂) (cfg : RandomAccessAltCfg k S₁) :
    RandomAccessAltCfg k S₂ where
  state := f cfg.state
  indexTape := cfg.indexTape
  indexPos := cfg.indexPos
  workTapes := cfg.workTapes
  workTapePos := cfg.workTapePos
  steps := cfg.steps

/-- Simulation helper: if `M₂` embeds `M₁` along `f` (preserving kind and transitions on the
image of `f`), then `stepCoins`, `altCount`, and `AcceptsWithin` transfer verbatim. -/
private theorem embed_machine_sim {k : ℕ} {S₁ S₂ : Type}
    (M₁ : RandomAccessAltMachine k S₁) (M₂ : RandomAccessAltMachine k S₂)
    (f : S₁ → S₂)
    (hkind : ∀ q, M₂.kind (f q) = M₁.kind q)
    (htr : ∀ q ib is ws b,
      M₂.tr (f q) ib is ws b =
        let a := M₁.tr q ib is ws b
        { nextState := f a.nextState
          indexWrite := a.indexWrite
          indexDir := a.indexDir
          workWrite := a.workWrite
          workDir := a.workDir })
    (input : List Bool) :
    (∀ b cfg, M₂.next input b (mapCfgState f cfg) = mapCfgState f (M₁.next input b cfg)) ∧
    (∀ coins cfg, M₂.stepCoins input coins (mapCfgState f cfg) =
        mapCfgState f (M₁.stepCoins input coins cfg)) ∧
    (∀ coins cfg, M₂.altCount input coins (mapCfgState f cfg) = M₁.altCount input coins cfg) ∧
    (∀ t cfg, M₂.AcceptsWithin input t (mapCfgState f cfg) ↔ M₁.AcceptsWithin input t cfg) := by
  have hnext (b : Bool) (cfg : RandomAccessAltCfg k S₁) :
      M₂.next input b (mapCfgState f cfg) = mapCfgState f (M₁.next input b cfg) := by
    unfold RandomAccessAltMachine.next
    simp only [mapCfgState, hkind]
    cases M₁.kind cfg.state with
    | accept | reject => rfl
    | existential | universal =>
      have hi : (mapCfgState f cfg).indexAddr = cfg.indexAddr := rfl
      simp only [RandomAccessAltCfg.indexAddr] at hi ⊢
      rw [htr]
  have hstep (coins : List Bool) (cfg : RandomAccessAltCfg k S₁) :
      M₂.stepCoins input coins (mapCfgState f cfg) =
        mapCfgState f (M₁.stepCoins input coins cfg) := by
    induction coins generalizing cfg with
    | nil => rfl
    | cons b bs ih =>
      simp only [RandomAccessAltMachine.stepCoins, hnext, ih]
  have halt (coins : List Bool) (cfg : RandomAccessAltCfg k S₁) :
      M₂.altCount input coins (mapCfgState f cfg) = M₁.altCount input coins cfg := by
    induction coins generalizing cfg with
    | nil => rfl
    | cons b bs ih =>
      simp only [RandomAccessAltMachine.altCount, hnext, ih, RandomAccessAltMachine.altStep]
      dsimp only [mapCfgState]
      rw [hkind, hkind]
  have hacc (t : ℕ) (cfg : RandomAccessAltCfg k S₁) :
      M₂.AcceptsWithin input t (mapCfgState f cfg) ↔ M₁.AcceptsWithin input t cfg := by
    induction t generalizing cfg with
    | zero => simp only [RandomAccessAltMachine.AcceptsWithin, mapCfgState, hkind]
    | succ t ih =>
      simp only [RandomAccessAltMachine.AcceptsWithin, mapCfgState, hkind]
      cases M₁.kind cfg.state with
      | accept | reject => exact Iff.rfl
      | existential => exact exists_congr fun b => by rw [← mapCfgState, hnext, ih]
      | universal => exact forall_congr' fun b => by rw [← mapCfgState, hnext, ih]
  exact ⟨hnext, hstep, halt, hacc⟩

/-- Extend a machine's time bound from `t₁` to `t₂ ≥ t₁` once every `t₁`-coin path halts within
`alt` alternations. -/
theorem stepCoins_altCount_extend {k : ℕ} {State : Type}
    (M : RandomAccessAltMachine k State) (input : List Bool) {t₁ t₂ alt : ℕ}
    {cfg : RandomAccessAltCfg k State} (ht : t₁ ≤ t₂)
    (h : ∀ coins : List Bool, coins.length = t₁ →
      M.IsHalted (M.stepCoins input coins cfg).state ∧ M.altCount input coins cfg ≤ alt) :
    ∀ coins : List Bool, coins.length = t₂ →
      M.IsHalted (M.stepCoins input coins cfg).state ∧ M.altCount input coins cfg ≤ alt := by
  intro coins hlen
  have hsp : coins = coins.take t₁ ++ coins.drop t₁ := (List.take_append_drop t₁ coins).symm
  have hlen1 : (coins.take t₁).length = t₁ := by rw [List.length_take]; omega
  obtain ⟨hh, ha⟩ := h _ hlen1
  rw [hsp, stepCoins_append, stepCoins_of_halted M input _ hh, altCount_append,
    altCount_of_halted M input _ hh, Nat.add_zero]
  exact ⟨hh, ha⟩

/-- Read bit `i` of term `t : NNFTerm m` from `atZero : Bool` and the current work tape symbols. -/
private def readTermBit {K m : ℕ} (atZero : Bool) (ws : Fin (K + 2) → Option Bool) :
    NNFTerm m → Bool
  | .zero => false
  | .one => atZero
  | .max => (ws ⟨0, by omega⟩).getD false
  | .var r => if h : r.val + 1 < K + 2 then (ws ⟨r.val + 1, h⟩).getD false else false

private theorem readTermBit_eq {K m L n : ℕ} (_hn : 2 ≤ n) (env : Fin m → Fin n)
    (ws : Fin (K + 2) → Option Bool) {i : ℕ} (hi : i < L)
    (hw0 : ws ⟨0, by omega⟩ = tapeBits L (n - 1) i)
    (hwr : ∀ r : Fin m, ∃ hr : r.val + 1 < K + 2, ws ⟨r.val + 1, hr⟩ = tapeBits L (env r).val i)
    (t : NNFTerm m) :
    readTermBit (decide (i = 0)) ws t = (t.eval env).testBit i := by
  cases t with
  | zero => simp only [readTermBit, NNFTerm.eval, Nat.zero_testBit]
  | one =>
    cases i with
    | zero => simp only [readTermBit, NNFTerm.eval, decide_true]; rfl
    | succ i =>
      simp only [readTermBit, NNFTerm.eval, Nat.succ_ne_zero, decide_false, Nat.testBit_succ,
        Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]
  | max =>
    simp only [readTermBit, NNFTerm.eval, hw0, tapeBits_at hi, Option.getD_some]
  | var r =>
    obtain ⟨hr, hws⟩ := hwr r
    simp only [readTermBit, hr, ↓reduceDIte, hws, tapeBits_at hi, Option.getD_some, NNFTerm.eval]

/-- No-op action transitioning to `q'`, keeping all tape heads stationary and preserving symbols. -/
private def stayAction {k : ℕ} {State : Type} (q' : State)
    (is : Option Bool) (ws : Fin k → Option Bool) : RandomAccessAltAction k State where
  nextState := q'
  indexWrite := is
  indexDir := 0
  workWrite := ws
  workDir := fun _ => 0

private theorem stayAction_next {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) (b : Bool) (cfg : RandomAccessAltCfg k State) (q' : State)
    (hlive : M.kind cfg.state = .existential ∨ M.kind cfg.state = .universal)
    (htr : M.tr cfg.state (input[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
      (fun i => cfg.workTapes i (cfg.workTapePos i)) b =
      stayAction q' (cfg.indexTape cfg.indexPos) (fun i => cfg.workTapes i (cfg.workTapePos i))) :
    M.next input b cfg =
      { cfg with state := q', steps := cfg.steps + 1 } := by
  unfold RandomAccessAltMachine.next
  rcases hlive with h | h <;> simp only [h, htr, stayAction, SignType.coe_zero, add_zero,
    Function.update_eq_self]

private theorem altStep_le_one {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (q₁ q₂ : State) : M.altStep q₁ q₂ ≤ 1 := by
  unfold RandomAccessAltMachine.altStep
  cases M.kind q₁ <;> cases M.kind q₂ <;> decide

private def DetExRun {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) (n : ℕ) (c₁ c₂ : RandomAccessAltCfg k State) : Prop :=
  (∀ bs : List Bool, bs.length = n →
    M.stepCoins input bs c₁ = c₂ ∧
    M.altCount input bs c₁ ≤ if M.kind c₂.state = .universal then 1 else 0) ∧
  (∀ rem, M.AcceptsWithin input (n + rem) c₁ ↔ M.AcceptsWithin input rem c₂)

private theorem DetExRun.rfl {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) (c : RandomAccessAltCfg k State) : DetExRun M input 0 c c := by
  refine ⟨fun bs hbs => ?_, fun rem => by simp only [zero_add]⟩
  cases bs with
  | nil =>
    simp only [RandomAccessAltMachine.stepCoins, RandomAccessAltMachine.altCount, Nat.zero_le,
      and_self]
  | cons _ _ => simp only [List.length_cons] at hbs; omega

private theorem DetExRun.single {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) {c₁ c₂ : RandomAccessAltCfg k State}
    (hk : M.kind c₁.state = .existential) (hnext : ∀ b, M.next input b c₁ = c₂) :
    DetExRun M input 1 c₁ c₂ := by
  refine ⟨fun bs hbs => ?_, fun rem => ?_⟩
  · rcases bs with _ | ⟨b, _ | ⟨_, _⟩⟩
    · simp only [List.length_nil] at hbs; omega
    · simp only [RandomAccessAltMachine.stepCoins, RandomAccessAltMachine.altCount, hnext b,
        Nat.add_zero, true_and]
      cases hq₂ : M.kind c₂.state <;>
        simp only [RandomAccessAltMachine.altStep, hk, hq₂, ↓reduceIte, le_rfl, Nat.zero_le]
    · simp only [List.length_cons] at hbs; omega
  · rw [Nat.add_comm 1 rem, RandomAccessAltMachine.AcceptsWithin, hk]
    simp only [hnext, exists_const]

private theorem DetExRun.trans {k : ℕ} {State : Type} {M : RandomAccessAltMachine k State}
    {input : List Bool} {n₁ n₂ : ℕ} {c₁ c₂ c₃ : RandomAccessAltCfg k State}
    (h₁ : DetExRun M input n₁ c₁ c₂) (h₂ : DetExRun M input n₂ c₂ c₃)
    (hk₂ : M.kind c₂.state = .existential) :
    DetExRun M input (n₁ + n₂) c₁ c₃ := by
  refine ⟨fun bs hbs => ?_, fun rem => ?_⟩
  · have hsp : bs = bs.take n₁ ++ bs.drop n₁ := (List.take_append_drop n₁ bs).symm
    have hlen₁ : (bs.take n₁).length = n₁ := by rw [List.length_take]; omega
    have hlen₂ : (bs.drop n₁).length = n₂ := by rw [List.length_drop]; omega
    obtain ⟨hs₁, ha₁⟩ := h₁.1 _ hlen₁
    obtain ⟨hs₂, ha₂⟩ := h₂.1 _ hlen₂
    rw [hk₂] at ha₁
    simp only [reduceCtorEq, ↓reduceIte, Nat.le_zero] at ha₁
    rw [hsp, stepCoins_append, hs₁, hs₂, altCount_append, hs₁, ha₁, zero_add]
    exact ⟨_root_.rfl, ha₂⟩
  · rw [Nat.add_assoc, h₁.2, h₂.2]

private theorem DetExRun.iterate_sum {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) (stride : ℕ → ℕ) (cfg : ℕ → RandomAccessAltCfg k State) (r : ℕ)
    (hk : ∀ i < r, M.kind (cfg i).state = .existential)
    (hstep : ∀ i < r, DetExRun M input (stride i) (cfg i) (cfg (i + 1))) :
    DetExRun M input (∑ i ∈ Finset.range r, stride i) (cfg 0) (cfg r) := by
  induction r with
  | zero => simpa only [Finset.range_zero, Finset.sum_empty] using DetExRun.rfl M input (cfg 0)
  | succ r ih =>
    rw [Finset.sum_range_succ]
    exact (ih (fun i hi => hk i (Nat.lt_succ_of_lt hi))
      (fun i hi => hstep i (Nat.lt_succ_of_lt hi))).trans
      (hstep r (Nat.lt_succ_self r)) (hk r (Nat.lt_succ_self r))

private theorem DetExRun.iterate {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) (stride : ℕ) (cfg : ℕ → RandomAccessAltCfg k State) (r : ℕ)
    (hk : ∀ i < r, M.kind (cfg i).state = .existential)
    (hstep : ∀ i < r, DetExRun M input stride (cfg i) (cfg (i + 1))) :
    DetExRun M input (stride * r) (cfg 0) (cfg r) := by
  simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm] using
    DetExRun.iterate_sum M input (fun _ => stride) cfg r hk hstep

private theorem DetExRun.iterate_down {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) (stride : ℕ) (cfg : ℕ → RandomAccessAltCfg k State) (r : ℕ)
    (hk : ∀ i < r, M.kind (cfg (i + 1)).state = .existential)
    (hstep : ∀ i < r, DetExRun M input stride (cfg (i + 1)) (cfg i)) :
    DetExRun M input (stride * r) (cfg r) (cfg 0) := by
  have h := DetExRun.iterate M input stride (fun i => cfg (r - i)) r
    (fun i hi => by
      rw [show r - i = (r - 1 - i) + 1 by omega]
      exact hk (r - 1 - i) (by omega))
    (fun i hi => by
      have h1 : r - i = (r - 1 - i) + 1 := by omega
      have h2 : r - (i + 1) = r - 1 - i := by omega
      rw [h1, h2]
      exact hstep (r - 1 - i) (by omega))
  simpa only [Nat.sub_zero, Nat.sub_self] using h

private theorem halted_detPrefix_spec {k : ℕ} {State : Type}
    (M : RandomAccessAltMachine k State) (input : List Bool) {n Ttot alt : ℕ}
    {cfg cfgEnd : RandomAccessAltCfg k State} (res : Bool) (hT : n ≤ Ttot)
    (hrun : DetExRun M input n cfg cfgEnd)
    (hkind : M.kind cfgEnd.state = if res then .accept else .reject) :
    (∀ coins : List Bool, coins.length = Ttot →
      M.IsHalted (M.stepCoins input coins cfg).state ∧ M.altCount input coins cfg ≤ alt) ∧
    (M.AcceptsWithin input Ttot cfg ↔ res = true) := by
  have hhalt : M.IsHalted cfgEnd.state := by
    cases res <;> simp only [RandomAccessAltMachine.IsHalted, hkind, Bool.false_eq_true, ↓reduceIte,
      true_or, or_true]
  have hne_univ : M.kind cfgEnd.state ≠ .universal := by
    cases res <;> simp only [hkind, Bool.false_eq_true, ↓reduceIte, ne_eq, reduceCtorEq,
      not_false_eq_true]
  refine ⟨stepCoins_altCount_extend M input hT (fun bs hbs => ?_), ?_⟩
  · obtain ⟨hs, ha⟩ := hrun.1 bs hbs
    rw [hs]
    simp only [hne_univ, ↓reduceIte] at ha
    exact ⟨hhalt, Nat.le_trans ha (Nat.zero_le _)⟩
  · rw [show Ttot = n + (Ttot - n) by omega, hrun.2]
    cases res with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hkind
      simp only [Bool.false_eq_true, iff_false]
      exact not_acceptsWithin_of_reject M input _ hkind
    | true =>
      simp only [↓reduceIte] at hkind
      simp only [acceptsWithin_of_accept M input _ hkind]

/-- Compile binary connective (`isUniv = true` for `and`, `false` for `or`). -/
private abbrev binMachine {K m : ℕ} {ψ₁ ψ₂ : NNF m} (isUniv : Bool)
    (C₁ : CompiledNNF K m ψ₁) (C₂ : CompiledNNF K m ψ₂) :
    RandomAccessAltMachine (K + 2) (Unit ⊕ (C₁.State ⊕ C₂.State)) :=
  { q₀ := .inl ()
    kind := fun
      | .inl () => if isUniv then .universal else .existential
      | .inr (.inl q) => C₁.M.kind q
      | .inr (.inr q) => C₂.M.kind q
    tr := fun q ib is ws b => match q with
      | .inl () => stayAction (if b then .inr (.inr C₂.M.q₀) else .inr (.inl C₁.M.q₀)) is ws
      | .inr (.inl q₁) =>
        let a := C₁.M.tr q₁ ib is ws b
        { nextState := .inr (.inl a.nextState), indexWrite := a.indexWrite,
          indexDir := a.indexDir, workWrite := a.workWrite, workDir := a.workDir }
      | .inr (.inr q₂) =>
        let a := C₂.M.tr q₂ ib is ws b
        { nextState := .inr (.inr a.nextState), indexWrite := a.indexWrite,
          indexDir := a.indexDir, workWrite := a.workWrite, workDir := a.workDir } }

private theorem compileBin_spec {K m : ℕ} {ψ₁ ψ₂ : NNF m} (isUniv : Bool)
    (C₁ : CompiledNNF K m ψ₁) (C₂ : CompiledNNF K m ψ₂) :
    CompiledNNFSpec (binMachine isUniv C₁ C₂) (max C₁.cL C₂.cL) (max C₁.c0 C₂.c0 + 1)
      (max C₁.alt C₂.alt + 1) (if isUniv then .and ψ₁ ψ₂ else .or ψ₁ ψ₂) := by
  intro w hw env cfg L hst hvalid
  set M := binMachine isUniv C₁ C₂
  have hem1 := embed_machine_sim C₁.M M (fun q => .inr (.inl q)) (fun _ => rfl)
    (fun _ _ _ _ _ => rfl) w
  have hem2 := embed_machine_sim C₂.M M (fun q => .inr (.inr q)) (fun _ => rfl)
    (fun _ _ _ _ _ => rfl) w
  have hlive : M.kind cfg.state = .existential ∨ M.kind cfg.state = .universal := by
    rw [hst]; cases isUniv with
    | false => exact Or.inl rfl
    | true => exact Or.inr rfl
  have hnext_b (b : Bool) : M.next w b cfg =
      if b then mapCfgState (fun q => .inr (.inr q))
        { state := C₂.M.q₀, indexTape := cfg.indexTape, indexPos := cfg.indexPos,
          workTapes := cfg.workTapes, workTapePos := cfg.workTapePos, steps := cfg.steps + 1 }
      else mapCfgState (fun q => .inr (.inl q))
        { state := C₁.M.q₀, indexTape := cfg.indexTape, indexPos := cfg.indexPos,
          workTapes := cfg.workTapes, workTapePos := cfg.workTapePos,
          steps := cfg.steps + 1 } := by
    have hn := stayAction_next M w b cfg
      (if b then .inr (.inr C₂.M.q₀) else .inr (.inl C₁.M.q₀)) hlive (by rw [hst])
    rw [hn]
    cases b <;> rfl
  set cfg1 : RandomAccessAltCfg (K + 2) C₁.State :=
    { state := C₁.M.q₀, indexTape := cfg.indexTape, indexPos := cfg.indexPos,
      workTapes := cfg.workTapes, workTapePos := cfg.workTapePos, steps := cfg.steps + 1 }
  set cfg2 : RandomAccessAltCfg (K + 2) C₂.State :=
    { state := C₂.M.q₀, indexTape := cfg.indexTape, indexPos := cfg.indexPos,
      workTapes := cfg.workTapes, workTapePos := cfg.workTapePos, steps := cfg.steps + 1 }
  obtain ⟨hruns1, hacc1⟩ := C₁.spec w hw env cfg1 rfl hvalid
  obtain ⟨hruns2, hacc2⟩ := C₂.spec w hw env cfg2 rfl hvalid
  have ht1 : C₁.cL * L + C₁.c0 ≤ max C₁.cL C₂.cL * L + max C₁.c0 C₂.c0 :=
    Nat.add_le_add (Nat.mul_le_mul_right L (le_max_left _ _)) (le_max_left _ _)
  have ht2 : C₂.cL * L + C₂.c0 ≤ max C₁.cL C₂.cL * L + max C₁.c0 C₂.c0 :=
    Nat.add_le_add (Nat.mul_le_mul_right L (le_max_right _ _)) (le_max_right _ _)
  constructor
  · intro coins hlen
    cases coins with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons b bs =>
      simp only [List.length_cons] at hlen
      have hbs : bs.length = max C₁.cL C₂.cL * L + max C₁.c0 C₂.c0 := by omega
      simp only [RandomAccessAltMachine.stepCoins, RandomAccessAltMachine.altCount, hnext_b]
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hem1.2.1 bs cfg1, hem1.2.2.1 bs cfg1]
        obtain ⟨hh, ha⟩ := stepCoins_altCount_extend C₁.M w ht1 hruns1 bs hbs
        have h1 := altStep_le_one M cfg.state (mapCfgState (fun q => .inr (.inl q)) cfg1).state
        refine ⟨by simpa only [RandomAccessAltMachine.IsHalted, mapCfgState] using hh, ?_⟩
        have := le_max_left C₁.alt C₂.alt; omega
      | true =>
        simp only [↓reduceIte]
        rw [hem2.2.1 bs cfg2, hem2.2.2.1 bs cfg2]
        obtain ⟨hh, ha⟩ := stepCoins_altCount_extend C₂.M w ht2 hruns2 bs hbs
        have h1 := altStep_le_one M cfg.state (mapCfgState (fun q => .inr (.inr q)) cfg2).state
        refine ⟨by simpa only [RandomAccessAltMachine.IsHalted, mapCfgState] using hh, ?_⟩
        have := le_max_right C₁.alt C₂.alt; omega
  · have hacc1' : M.AcceptsWithin w (max C₁.cL C₂.cL * L + max C₁.c0 C₂.c0)
        (mapCfgState (fun q => .inr (.inl q)) cfg1) ↔ ψ₁.eval w hw env := by
      rw [hem1.2.2.2, ← hacc1]
      exact ⟨acceptsWithin_of_halted_stepCoins C₁.M w (fun bs hbs => (hruns1 bs hbs).1),
        acceptsWithin_mono C₁.M w ht1⟩
    have hacc2' : M.AcceptsWithin w (max C₁.cL C₂.cL * L + max C₁.c0 C₂.c0)
        (mapCfgState (fun q => .inr (.inr q)) cfg2) ↔ ψ₂.eval w hw env := by
      rw [hem2.2.2.2, ← hacc2]
      exact ⟨acceptsWithin_of_halted_stepCoins C₂.M w (fun bs hbs => (hruns2 bs hbs).1),
        acceptsWithin_mono C₂.M w ht2⟩
    have hsum : max C₁.cL C₂.cL * L + (max C₁.c0 C₂.c0 + 1) =
        (max C₁.cL C₂.cL * L + max C₁.c0 C₂.c0) + 1 := by omega
    change M.AcceptsWithin w (max C₁.cL C₂.cL * L + (max C₁.c0 C₂.c0 + 1)) cfg ↔ _
    rw [hsum, RandomAccessAltMachine.AcceptsWithin, hst]
    have hkind0 : M.kind (.inl ()) = (if isUniv then .universal else .existential) := rfl
    rw [hkind0]
    cases isUniv with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, NNF.eval]
      exact ⟨fun ⟨b, hb⟩ => by
          rw [hnext_b b] at hb; cases b with
          | false => exact Or.inl (hacc1'.mp hb)
          | true => exact Or.inr (hacc2'.mp hb),
        fun h => h.elim (fun h1 => ⟨false, by rw [hnext_b false]; exact hacc1'.mpr h1⟩)
          (fun h2 => ⟨true, by rw [hnext_b true]; exact hacc2'.mpr h2⟩)⟩
    | true =>
      simp only [↓reduceIte, NNF.eval]
      refine ⟨fun hall => ⟨hacc1'.mp ?_, hacc2'.mp ?_⟩, fun h b => ?_⟩
      · simpa only [hnext_b false, Bool.false_eq_true, ↓reduceIte] using hall false
      · simpa only [hnext_b true, ↓reduceIte] using hall true
      · rw [hnext_b b]; cases b with
        | false => exact hacc1'.mpr h.1
        | true => exact hacc2'.mpr h.2

private def compileBin {K m : ℕ} {ψ₁ ψ₂ : NNF m} (isUniv : Bool)
    (C₁ : CompiledNNF K m ψ₁) (C₂ : CompiledNNF K m ψ₂) :
    CompiledNNF K m (if isUniv then .and ψ₁ ψ₂ else .or ψ₁ ψ₂) where
  State := Unit ⊕ (C₁.State ⊕ C₂.State)
  fin := letI := C₁.fin; letI := C₂.fin; inferInstance
  M := binMachine isUniv C₁ C₂
  cL := max C₁.cL C₂.cL
  c0 := max C₁.c0 C₂.c0 + 1
  alt := max C₁.alt C₂.alt + 1
  spec := compileBin_spec isUniv C₁ C₂

/-- States for the quantifier-guessing wrapper (`∃` or `∀`). -/
private inductive QuantState where
  | guess (cmp : Ordering)
  | rewind
  | acc
  | rej
  deriving DecidableEq

private instance : Finite QuantState :=
  Finite.of_equiv (Option Ordering ⊕ Bool)
    { toFun
        | .inl (some c) => .guess c
        | .inl none => .rewind
        | .inr true => .acc
        | .inr false => .rej
      invFun
        | .guess c => .inl (some c)
        | .rewind => .inl none
        | .acc => .inr true
        | .rej => .inr false
      left_inv := by rintro ((c | _) | (_ | _)) <;> rfl
      right_inv := by rintro (c | _ | _ | _) <;> rfl }

/-- Compile a quantifier (`isUniv = true` for `all`, `false` for `ex`) by guessing an `L`-bit value
on work tape `m + 1`, checking `≤ n - 1` against work tape `0`, rewinding, and entering `C`. -/
private abbrev quantMachine {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool)
    (C : CompiledNNF K (m + 1) ψ) (t0 tm : Fin (K + 2)) :
    RandomAccessAltMachine (K + 2) (QuantState ⊕ C.State) :=
  { q₀ := .inl (.guess .eq)
    kind
      | .inl (.guess _) | .inl .rewind => if isUniv then .universal else .existential
      | .inl .acc => .accept
      | .inl .rej => .reject
      | .inr q => C.M.kind q
    tr q ib is ws b := match q with
      | .inl (.guess cmp) =>
        match ws t0 with
        | some mb =>
          { nextState := .inl (.guess (updateCmp cmp b mb))
            indexWrite := is
            indexDir := 0
            workWrite := Function.update ws tm (some b)
            workDir := fun j => if j = t0 ∨ j = tm then 1 else 0 }
        | none =>
          if cmp = .gt then
            stayAction (if isUniv then .inl .acc else .inl .rej) is ws
          else
            { nextState := .inl .rewind
              indexWrite := is
              indexDir := 0
              workWrite := ws
              workDir := fun j => if j = t0 ∨ j = tm then -1 else 0 }
      | .inl .rewind =>
        match ws t0 with
        | some _ =>
          { nextState := .inl .rewind
            indexWrite := is
            indexDir := 0
            workWrite := ws
            workDir := fun j => if j = t0 ∨ j = tm then -1 else 0 }
        | none =>
          { nextState := .inr C.M.q₀
            indexWrite := is
            indexDir := 0
            workWrite := ws
            workDir := fun j => if j = t0 ∨ j = tm then 1 else 0 }
      | .inl .acc => stayAction (.inl .acc) is ws
      | .inl .rej => stayAction (.inl .rej) is ws
      | .inr q' =>
        let a := C.M.tr q' ib is ws b
        { nextState := .inr a.nextState, indexWrite := a.indexWrite,
          indexDir := a.indexDir, workWrite := a.workWrite, workDir := a.workDir } }

private def quantGuessCfg {K : ℕ} {S : Type} (cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ S))
    (t0 tm : Fin (K + 2)) (i val : ℕ) (cmp : Ordering) (st : ℕ) :
    RandomAccessAltCfg (K + 2) (QuantState ⊕ S) :=
  { state := .inl (.guess cmp), indexTape := cfg.indexTape, indexPos := 0
    workTapes := fun j => if j = tm then tapeBits i val else cfg.workTapes j
    workTapePos := fun j => if j = t0 ∨ j = tm then (i : ℤ) else cfg.workTapePos j, steps := st }

private def quantRewindCfg {K : ℕ} {S : Type} (cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ S))
    (t0 tm : Fin (K + 2)) (L val : ℕ) (p : ℤ) (st : ℕ) :
    RandomAccessAltCfg (K + 2) (QuantState ⊕ S) :=
  { state := .inl .rewind, indexTape := cfg.indexTape, indexPos := 0
    workTapes := fun j => if j = tm then tapeBits L val else cfg.workTapes j
    workTapePos := fun j => if j = t0 ∨ j = tm then p else cfg.workTapePos j, steps := st }

private def quantExitCfg {K m : ℕ} {ψ : NNF (m + 1)} (C : CompiledNNF K (m + 1) ψ)
    (cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State))
    (t0 tm : Fin (K + 2)) (L val st : ℕ) : RandomAccessAltCfg (K + 2) C.State :=
  { state := C.M.q₀, indexTape := cfg.indexTape, indexPos := 0
    workTapes := fun j => if j = tm then tapeBits L val else cfg.workTapes j
    workTapePos := fun j => if j = t0 ∨ j = tm then 0 else cfg.workTapePos j, steps := st }

private theorem quantMachine_altStep_same {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool)
    (C : CompiledNNF K (m + 1) ψ) (t0 tm : Fin (K + 2)) (q₁ q₂ : QuantState)
    (h1 : q₁ = .rewind ∨ ∃ c, q₁ = .guess c) (h2 : q₂ = .rewind ∨ ∃ c, q₂ = .guess c) :
    (quantMachine isUniv C t0 tm).altStep (.inl q₁) (.inl q₂) = 0 := by
  have hk (q : QuantState) (hq : q = .rewind ∨ ∃ c, q = .guess c) :
      (quantMachine isUniv C t0 tm).kind (.inl q) = if isUniv then .universal else .existential :=
    by rcases hq with rfl | ⟨c, rfl⟩ <;> rfl
  unfold RandomAccessAltMachine.altStep
  rw [hk q₁ h1, hk q₂ h2]; cases isUniv <;> rfl

private theorem compileQuant_guess_step {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool)
    (C : CompiledNNF K (m + 1) ψ) {w : List Bool} {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)} {tm : Fin (K + 2)}
    (ht0_ne_tm : (⟨0, by omega⟩ : Fin (K + 2)) ≠ tm)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg)
    (i : ℕ) (hi : i < Nat.size (w.length - 1)) (val : ℕ) (hval_lt : val < 2 ^ i) (b : Bool)
    (st : ℕ) :
    (quantMachine isUniv C ⟨0, by omega⟩ tm).next w b
        (quantGuessCfg cfg ⟨0, by omega⟩ tm i val (foldCmp val (w.length - 1) i) st) =
      quantGuessCfg cfg ⟨0, by omega⟩ tm (i + 1) (val + b.toNat * 2 ^ i)
        (foldCmp (val + b.toNat * 2 ^ i) (w.length - 1) (i + 1)) (st + 1) := by
  set t0 : Fin (K + 2) := ⟨0, by omega⟩
  set M := quantMachine isUniv C t0 tm
  have hval_bit_self : (val + b.toNat * 2 ^ i).testBit i = b := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i),
      Nat.div_eq_of_lt hval_lt, zero_add]
    cases b <;> decide
  have hmod : (val + b.toNat * 2 ^ i) % 2 ^ i = val % 2 ^ i := by
    rw [Nat.mul_comm, Nat.add_mul_mod_self_left]
  have hnext_fold : foldCmp (val + b.toNat * 2 ^ i) (w.length - 1) (i + 1) =
      updateCmp (foldCmp val (w.length - 1) i) b ((w.length - 1).testBit i) := by
    rw [foldCmp, foldCmp_eq_compare, foldCmp_eq_compare, hmod, ← foldCmp_eq_compare, hval_bit_self]
  rw [hnext_fold]; unfold RandomAccessAltMachine.next
  have hwt0 : (quantGuessCfg cfg t0 tm i val (foldCmp val (w.length - 1) i) st).workTapes t0
      ((quantGuessCfg cfg t0 tm i val (foldCmp val (w.length - 1) i) st).workTapePos t0) =
      some ((w.length - 1).testBit i) := by
    have ht0z : cfg.workTapes t0 (i : ℤ) = tapeBits (Nat.size (w.length - 1)) (w.length - 1) i :=
      hvalid.2.2.2.1 i
    simp only [quantGuessCfg, ht0_ne_tm, ↓reduceIte, true_or, ht0z, tapeBits_at hi]
  cases isUniv <;> (
    dsimp only [M]; rw [hwt0]
    simp only [Bool.false_eq_true, ↓reduceIte, quantGuessCfg, SignType.coe_zero, add_zero,
      Function.update_eq_self]
    congr 1
    · funext j
      by_cases hjm : j = tm
      · subst hjm; simp only [Function.update_self, or_true, ↓reduceIte]
        have hb' : some b = some ((val + b.toNat * 2 ^ i).testBit i) :=
          congrArg some hval_bit_self.symm
        rw [hb', tapeBits_eq_of_mod_eq hmod.symm, tapeBits_update_bit]
      · simp only [Function.update_of_ne hjm, hjm, ↓reduceIte, Function.update_eq_self]
    · funext j; split_ifs <;>
        simp only [SignType.coe_zero, SignType.coe_one, add_zero, Nat.cast_add, Nat.cast_one])

private theorem compileQuant_guess_run {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool)
    (C : CompiledNNF K (m + 1) ψ) {w : List Bool} {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)} {tm : Fin (K + 2)}
    (ht0_ne_tm : (⟨0, by omega⟩ : Fin (K + 2)) ≠ tm)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg)
    (i : ℕ) (hi : i ≤ Nat.size (w.length - 1)) (val : ℕ) (hval_lt : val < 2 ^ i) (st : ℕ)
    (bs : List Bool) (hbs : bs.length = Nat.size (w.length - 1) - i) :
    (quantMachine isUniv C ⟨0, by omega⟩ tm).stepCoins w bs
        (quantGuessCfg cfg ⟨0, by omega⟩ tm i val (foldCmp val (w.length - 1) i) st) =
      quantGuessCfg cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) (val + lsbValue bs * 2 ^ i)
        (foldCmp (val + lsbValue bs * 2 ^ i) (w.length - 1) (Nat.size (w.length - 1)))
        (st + (Nat.size (w.length - 1) - i)) ∧
    (quantMachine isUniv C ⟨0, by omega⟩ tm).altCount w bs
        (quantGuessCfg cfg ⟨0, by omega⟩ tm i val (foldCmp val (w.length - 1) i) st) = 0 := by
  let t0 : Fin (K + 2) := ⟨0, by omega⟩
  set L := Nat.size (w.length - 1)
  obtain ⟨r, hr⟩ : ∃ r, L - i = r := ⟨L - i, rfl⟩
  induction r generalizing i val st bs with
  | zero =>
    cases bs with
    | nil =>
      have hiL : i = L := by omega
      subst hiL
      simp only [RandomAccessAltMachine.stepCoins, RandomAccessAltMachine.altCount, lsbValue,
        zero_mul, add_zero, Nat.sub_self, and_self]
    | cons _ _ => simp only [List.length_cons] at hbs; omega
  | succ r ih =>
    cases bs with
    | nil => simp only [List.length_nil] at hbs; omega
    | cons b bs =>
      simp only [List.length_cons] at hbs
      have hval1 : val + b.toNat * 2 ^ i < 2 ^ (i + 1) := by
        have hb1 : b.toNat ≤ 1 := by cases b <;> decide
        rw [pow_succ']; nlinarith
      have hstep := compileQuant_guess_step isUniv C ht0_ne_tm hvalid i
        (show i < L by omega) val hval_lt b st
      obtain ⟨hs, ha⟩ := ih (i + 1) (val + b.toNat * 2 ^ i) hval1 (st + 1) bs (by omega)
        (by omega) (by omega)
      have hval_eq : val + b.toNat * 2 ^ i + lsbValue bs * 2 ^ (i + 1) =
          val + lsbValue (b :: bs) * 2 ^ i := by simp only [lsbValue, pow_succ']; ring
      have hst_eq : st + 1 + (L - (i + 1)) = st + (L - i) := by omega
      simp only [RandomAccessAltMachine.stepCoins, RandomAccessAltMachine.altCount, hstep]
      refine ⟨by rw [hs, hval_eq, hst_eq], ?_⟩
      rw [ha, Nat.add_zero]
      exact quantMachine_altStep_same isUniv C t0 tm _ _ (Or.inr ⟨_, rfl⟩) (Or.inr ⟨_, rfl⟩)

private theorem compileQuant_rewind_step {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool)
    (C : CompiledNNF K (m + 1) ψ) {w : List Bool} {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)} {tm : Fin (K + 2)}
    (ht0_ne_tm : (⟨0, by omega⟩ : Fin (K + 2)) ≠ tm)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg)
    (val i : ℕ) (hi : i < Nat.size (w.length - 1)) (b : Bool) (st : ℕ) :
    (quantMachine isUniv C ⟨0, by omega⟩ tm).next w b
        (quantRewindCfg cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) val (i : ℤ) st) =
      quantRewindCfg cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) val ((i : ℤ) - 1) (st + 1) := by
  set t0 : Fin (K + 2) := ⟨0, by omega⟩
  set L := Nat.size (w.length - 1)
  set M := quantMachine isUniv C t0 tm
  unfold RandomAccessAltMachine.next
  have hwt0 : (quantRewindCfg cfg t0 tm L val (i : ℤ) st).workTapes t0
      ((quantRewindCfg cfg t0 tm L val (i : ℤ) st).workTapePos t0) =
      some ((w.length - 1).testBit i) := by
    have ht0z : cfg.workTapes t0 (i : ℤ) = tapeBits L (w.length - 1) i := hvalid.2.2.2.1 i
    simp only [quantRewindCfg, ht0_ne_tm, ↓reduceIte, true_or, ht0z, tapeBits_at hi]
  cases isUniv <;> (
    dsimp only [M]; rw [hwt0]
    simp only [Bool.false_eq_true, ↓reduceIte, quantRewindCfg, SignType.coe_zero, add_zero,
      Function.update_eq_self]
    congr 1; funext j; split_ifs <;>
      simp only [SignType.coe_zero, SignType.coe_neg_one, add_zero, sub_eq_add_neg])

private theorem compileQuant_rewind_done {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool)
    (C : CompiledNNF K (m + 1) ψ) {w : List Bool} {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)} {tm : Fin (K + 2)}
    (ht0_ne_tm : (⟨0, by omega⟩ : Fin (K + 2)) ≠ tm)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg)
    (val st : ℕ) (b : Bool) :
    (quantMachine isUniv C ⟨0, by omega⟩ tm).next w b
        (quantRewindCfg cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) val (-1) st) =
      mapCfgState Sum.inr
        (quantExitCfg C cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) val (st + 1)) := by
  set t0 : Fin (K + 2) := ⟨0, by omega⟩
  set L := Nat.size (w.length - 1)
  set M := quantMachine isUniv C t0 tm
  unfold RandomAccessAltMachine.next
  have hwt0 : (quantRewindCfg cfg t0 tm L val (-1) st).workTapes t0
      ((quantRewindCfg cfg t0 tm L val (-1) st).workTapePos t0) = none := by
    have ht0z : cfg.workTapes t0 (-1 : ℤ) = tapeBits L (w.length - 1) (-1) := hvalid.2.2.2.1 (-1)
    simp only [quantRewindCfg, ht0_ne_tm, ↓reduceIte, true_or]
    rw [ht0z, tapeBits_none (by omega)]
  cases isUniv <;> (
    dsimp only [M]; rw [hwt0]
    simp only [Bool.false_eq_true, ↓reduceIte, quantRewindCfg, quantExitCfg, mapCfgState,
      SignType.coe_zero, add_zero, Function.update_eq_self]
    congr 1; funext j; split_ifs <;>
      simp only [SignType.coe_zero, SignType.coe_one, add_zero, neg_add_cancel])

private theorem compileQuant_rewind_run {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool)
    (C : CompiledNNF K (m + 1) ψ) {w : List Bool} {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)} {tm : Fin (K + 2)}
    (ht0_ne_tm : (⟨0, by omega⟩ : Fin (K + 2)) ≠ tm)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg)
    (k' : ℕ) (hk' : k' ≤ Nat.size (w.length - 1)) (val st : ℕ) (bs : List Bool)
    (hbs : bs.length = k') :
    (quantMachine isUniv C ⟨0, by omega⟩ tm).stepCoins w bs
        (quantRewindCfg cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) val ((k' : ℤ) - 1) st) =
      quantRewindCfg cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) val (-1) (st + k') ∧
    (quantMachine isUniv C ⟨0, by omega⟩ tm).altCount w bs
        (quantRewindCfg cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) val ((k' : ℤ) - 1) st) =
      0 := by
  induction k' generalizing st bs with
  | zero =>
    cases bs with
    | nil => simp only [RandomAccessAltMachine.stepCoins, RandomAccessAltMachine.altCount,
        Nat.cast_zero, zero_sub, add_zero, and_self]
    | cons _ _ => simp only [List.length_cons] at hbs; omega
  | succ k' ih =>
    set t0 : Fin (K + 2) := ⟨0, by omega⟩
    set L := Nat.size (w.length - 1)
    cases bs with
    | nil => simp only [List.length_nil] at hbs; omega
    | cons b bs =>
      simp only [List.length_cons] at hbs
      have hstep := compileQuant_rewind_step isUniv C ht0_ne_tm hvalid val k'
        (show k' < L by omega) b st
      change (quantMachine isUniv C t0 tm).next w b (quantRewindCfg cfg t0 tm L val (k' : ℤ) st) =
        quantRewindCfg cfg t0 tm L val ((k' : ℤ) - 1) (st + 1) at hstep
      have hcast : ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) := by push_cast; omega
      rw [hcast]
      obtain ⟨hs, ha⟩ := ih (st := st + 1) (bs := bs) (hk' := by omega) (hbs := by omega)
      simp only [RandomAccessAltMachine.stepCoins, RandomAccessAltMachine.altCount, hstep]
      refine ⟨by rw [hs]; congr 1; omega, ?_⟩
      rw [ha, Nat.add_zero]
      exact quantMachine_altStep_same isUniv C t0 tm _ _ (Or.inl rfl) (Or.inl rfl)

private theorem compileQuant_check_step {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool)
    (C : CompiledNNF K (m + 1) ψ) {w : List Bool} (hw : 2 ≤ w.length) {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)} {tm : Fin (K + 2)}
    (ht0_ne_tm : (⟨0, by omega⟩ : Fin (K + 2)) ≠ tm)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg)
    {v : ℕ} (hv_lt2 : v < 2 ^ Nat.size (w.length - 1)) (b : Bool) (st : ℕ) :
    if v < w.length then
      (quantMachine isUniv C ⟨0, by omega⟩ tm).next w b
        (quantGuessCfg cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) v
          (foldCmp v (w.length - 1) (Nat.size (w.length - 1))) st) =
        quantRewindCfg cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) v
          ((Nat.size (w.length - 1) : ℤ) - 1) (st + 1)
    else
      (quantMachine isUniv C ⟨0, by omega⟩ tm).next w b
        (quantGuessCfg cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) v
          (foldCmp v (w.length - 1) (Nat.size (w.length - 1))) st) =
        { (quantGuessCfg cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) v .gt st) with
          state := if isUniv then .inl .acc else .inl .rej, steps := st + 1 } := by
  set t0 : Fin (K + 2) := ⟨0, by omega⟩
  set L := Nat.size (w.length - 1)
  set M := quantMachine isUniv C t0 tm
  have hcmp : foldCmp v (w.length - 1) L = Ord.compare v (w.length - 1) := by
    rw [foldCmp_eq_compare, Nat.mod_eq_of_lt hv_lt2,
      Nat.mod_eq_of_lt (Nat.lt_size_self (w.length - 1))]
  have hwt0L : (quantGuessCfg cfg t0 tm L v (foldCmp v (w.length - 1) L) st).workTapes t0
      ((quantGuessCfg cfg t0 tm L v (foldCmp v (w.length - 1) L) st).workTapePos t0) = none := by
    have ht0z : cfg.workTapes t0 (L : ℤ) = tapeBits L (w.length - 1) L := hvalid.2.2.2.1 L
    simp only [quantGuessCfg, ht0_ne_tm, ↓reduceIte, true_or]
    rw [ht0z, tapeBits_none (by omega)]
  by_cases hv : v < w.length
  · simp only [hv, ↓reduceIte]
    have hne_gt : foldCmp v (w.length - 1) L ≠ .gt := by
      rw [hcmp]; simp only [Ord.compare, compareOfLessAndEq]
      split_ifs <;> first | decide | omega
    unfold RandomAccessAltMachine.next
    cases isUniv <;> (
      dsimp only [M]; rw [hwt0L]
      simp only [Bool.false_eq_true, ↓reduceIte, hne_gt, quantGuessCfg, quantRewindCfg,
        SignType.coe_zero, add_zero, Function.update_eq_self]
      congr 1; funext j; split_ifs <;>
        simp only [SignType.coe_zero, SignType.coe_neg_one, add_zero, sub_eq_add_neg])
  · simp only [hv, ↓reduceIte]
    have heq_gt : foldCmp v (w.length - 1) L = .gt := by
      rw [hcmp]; simp only [Ord.compare, compareOfLessAndEq]
      split_ifs <;> first | rfl | omega
    have hwt0L' : (quantGuessCfg cfg t0 tm L v .gt st).workTapes t0
        ((quantGuessCfg cfg t0 tm L v .gt st).workTapePos t0) = none := hwt0L
    rw [heq_gt]
    exact stayAction_next M w b (quantGuessCfg cfg t0 tm L v .gt st)
      (if isUniv then .inl .acc else .inl .rej)
      (by cases isUniv with | false => exact Or.inl rfl | true => exact Or.inr rfl)
      (by
        dsimp only [M]
        rw [show (quantGuessCfg cfg t0 tm L v .gt st).state = .inl (.guess .gt) from rfl, hwt0L']
        simp only [↓reduceIte])

private theorem compileQuant_valid_exit {K m : ℕ} {ψ : NNF (m + 1)} (hm : m < K)
    (C : CompiledNNF K (m + 1) ψ) {L n : ℕ} {env : Fin m → Fin n}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)}
    (hvalid : ValidEnvCfg K m L n env cfg) {v : ℕ} (hv : v < n) (st : ℕ) :
    ValidEnvCfg K (m + 1) L n (Fin.snoc env ⟨v, hv⟩)
      (quantExitCfg C cfg ⟨0, by omega⟩ ⟨m + 1, by omega⟩ L v st) := by
  set t0 : Fin (K + 2) := ⟨0, by omega⟩
  set tm : Fin (K + 2) := ⟨m + 1, by omega⟩
  have ht0_ne_tm : t0 ≠ tm := Fin.ne_of_val_ne (Nat.zero_ne_add_one m)
  have ht0_eq : (⟨0, by omega⟩ : Fin (K + 2)) = t0 := rfl
  obtain ⟨_, hi2, _, ht0t, hvr, hrest⟩ := hvalid
  refine ⟨rfl, hi2, by simp only [quantExitCfg, ht0_eq, true_or, ↓reduceIte],
    fun z => by
      simp only [quantExitCfg, ht0_eq, ht0_ne_tm, ↓reduceIte]
      exact ht0t z,
    fun r => ?_, fun j hj => ?_⟩
  · by_cases hrm : r.val < m
    · obtain ⟨hr, hp, ht⟩ := hvr ⟨r.val, hrm⟩
      have hne0 : (⟨r.val + 1, hr⟩ : Fin (K + 2)) ≠ t0 :=
        Fin.ne_of_val_ne (Nat.succ_ne_zero r.val)
      have hnem : (⟨r.val + 1, hr⟩ : Fin (K + 2)) ≠ tm :=
        Fin.ne_of_val_ne (by dsimp only [tm]; omega)
      have hr_cast : r = (⟨r.val, hrm⟩ : Fin m).castSucc := Fin.ext rfl
      refine ⟨hr, ?_, fun z => ?_⟩
      · simp only [quantExitCfg, hne0, hnem, or_self, ↓reduceIte]
        exact hp
      · simp only [quantExitCfg, hnem, ↓reduceIte, ht z]
        conv_rhs => rw [hr_cast, Fin.snoc_castSucc]
    · have hreq : r = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hreq
      have htm_eq : (⟨(Fin.last m).val + 1, by simp only [Fin.val_last]; omega⟩ : Fin (K + 2)) =
          tm := rfl
      refine ⟨by simp only [Fin.val_last]; omega,
        by simp only [quantExitCfg, htm_eq, or_true, ↓reduceIte],
        fun z => by simp only [quantExitCfg, htm_eq, ↓reduceIte, Fin.snoc_last]⟩
  · have hne0 : j ≠ t0 := Fin.ne_of_val_ne (by dsimp only [t0]; omega)
    have hnem : j ≠ tm := Fin.ne_of_val_ne (by dsimp only [tm]; omega)
    have hjm : m + 1 ≤ j.val := by omega
    refine ⟨?_, fun z => ?_⟩
    · simp only [quantExitCfg, hne0, hnem, or_self, ↓reduceIte]
      exact (hrest j hjm).1
    · simp only [quantExitCfg, hnem, ↓reduceIte]
      exact (hrest j hjm).2 z

private theorem quantGuessCfg_init_eq {K m L n : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool)
    (hm : m < K) (C : CompiledNNF K (m + 1) ψ) {env : Fin m → Fin n}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)}
    (hst : cfg.state = (quantMachine isUniv C ⟨0, by omega⟩ ⟨m + 1, by omega⟩).q₀)
    (hvalid : ValidEnvCfg K m L n env cfg) :
    cfg = quantGuessCfg cfg ⟨0, by omega⟩ ⟨m + 1, by omega⟩ 0 0 .eq cfg.steps := by
  set t0 : Fin (K + 2) := ⟨0, by omega⟩
  set tm : Fin (K + 2) := ⟨m + 1, by omega⟩
  cases cfg
  obtain ⟨hi1, _, ht0p, _, _, hrest⟩ := hvalid
  dsimp only at hst hi1 ht0p hrest
  simp only [quantGuessCfg, Nat.cast_zero]
  congr 1
  · funext j z
    by_cases hjm : j = tm
    · subst hjm
      simp only [tapeBits_zero, ↓reduceIte]
      exact (hrest tm le_rfl).2 z
    · simp only [hjm, ↓reduceIte]
  · funext j
    by_cases hj : j = t0 ∨ j = tm
    · simp only [hj, ↓reduceIte]
      rcases hj with rfl | rfl
      · exact ht0p
      · exact (hrest tm le_rfl).1
    · simp only [hj, ↓reduceIte]

private theorem compileQuant_guess_acc {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool)
    (C : CompiledNNF K (m + 1) ψ) {w : List Bool} {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)} {tm : Fin (K + 2)}
    (ht0_ne_tm : (⟨0, by omega⟩ : Fin (K + 2)) ≠ tm)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg)
    (r i : ℕ) (hi : i + r = Nat.size (w.length - 1)) (val : ℕ) (hval : val < 2 ^ i) (st rem : ℕ) :
    (quantMachine isUniv C ⟨0, by omega⟩ tm).AcceptsWithin w (r + rem)
        (quantGuessCfg cfg ⟨0, by omega⟩ tm i val (foldCmp val (w.length - 1) i) st) ↔
      if isUniv then
        ∀ bs : List Bool, bs.length = r →
          (quantMachine isUniv C ⟨0, by omega⟩ tm).AcceptsWithin w rem
            (quantGuessCfg cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1))
              (val + lsbValue bs * 2 ^ i)
              (foldCmp (val + lsbValue bs * 2 ^ i) (w.length - 1) (Nat.size (w.length - 1)))
              (st + r))
      else
        ∃ bs : List Bool, bs.length = r ∧
          (quantMachine isUniv C ⟨0, by omega⟩ tm).AcceptsWithin w rem
            (quantGuessCfg cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1))
              (val + lsbValue bs * 2 ^ i)
              (foldCmp (val + lsbValue bs * 2 ^ i) (w.length - 1) (Nat.size (w.length - 1)))
              (st + r)) := by
  induction r generalizing i val st with
  | zero =>
    have hiL : i = Nat.size (w.length - 1) := by omega
    subst hiL
    cases isUniv <;> simp only [zero_add, add_zero, Bool.false_eq_true, ↓reduceIte,
      List.length_eq_zero_iff, exists_eq_left, forall_eq, lsbValue, zero_mul]
  | succ r ih =>
    let t0 : Fin (K + 2) := ⟨0, by omega⟩
    set L := Nat.size (w.length - 1)
    set M := quantMachine isUniv C t0 tm
    rw [show r + 1 + rem = (r + rem) + 1 by omega, RandomAccessAltMachine.AcceptsWithin]
    have hsub (b : Bool) := ih (i := i + 1) (val := val + b.toNat * 2 ^ i) (st := st + 1)
      (hi := by omega)
      (hval := by
        have hb1 : b.toNat ≤ 1 := by cases b <;> decide
        rw [pow_succ']; nlinarith)
    have hval_eq (b : Bool) (bs : List Bool) :
        val + b.toNat * 2 ^ i + lsbValue bs * 2 ^ (i + 1) = val + lsbValue (b :: bs) * 2 ^ i := by
      simp only [lsbValue, pow_succ']; ring
    have hst_eq : st + 1 + r = st + (r + 1) := by omega
    have hstep (b : Bool) :=
      compileQuant_guess_step isUniv C ht0_ne_tm hvalid i (by omega) val hval b st
    have hk : M.kind (quantGuessCfg cfg t0 tm i val (foldCmp val (w.length - 1) i) st).state =
        if isUniv then .universal else .existential := rfl
    rw [hk]
    cases isUniv with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨b, hb⟩
        rw [hstep b, hsub b] at hb; simp only [Bool.false_eq_true, ↓reduceIte] at hb
        obtain ⟨bs, hbs, ha⟩ := hb
        exact ⟨b :: bs, by simp only [List.length_cons, hbs], by rwa [hval_eq, hst_eq] at ha⟩
      · rintro ⟨_ | ⟨b, bs⟩, hbs, ha⟩
        · simp only [List.length_nil] at hbs; omega
        · simp only [List.length_cons] at hbs
          refine ⟨b, ?_⟩
          rw [hstep b, hsub b]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨bs, by omega, by rwa [hval_eq, hst_eq]⟩
    | true =>
      simp only [↓reduceIte]
      constructor
      · rintro hall (_ | ⟨b, bs⟩) hbs
        · simp only [List.length_nil] at hbs; omega
        · simp only [List.length_cons] at hbs
          have h1 := hall b; rw [hstep b, hsub b] at h1; simp only [↓reduceIte] at h1
          have h2 := h1 bs (by omega); rwa [hval_eq, hst_eq] at h2
      · intro hall b
        rw [hstep b, hsub b]; simp only [↓reduceIte]
        intro bs hbs
        have h1 := hall (b :: bs) (by simp only [List.length_cons, hbs])
        rwa [hval_eq, hst_eq]

private theorem compileQuant_runs {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool) (hm : m < K)
    (C : CompiledNNF K (m + 1) ψ) {w : List Bool} (hw : 2 ≤ w.length) {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)}
    (hst : cfg.state = (quantMachine isUniv C ⟨0, by omega⟩ ⟨m + 1, by omega⟩).q₀)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg)
    (coins : List Bool) (hlen : coins.length = (C.cL + 2) * Nat.size (w.length - 1) + (C.c0 + 2)) :
    (quantMachine isUniv C ⟨0, by omega⟩ ⟨m + 1, by omega⟩).IsHalted
      ((quantMachine isUniv C ⟨0, by omega⟩ ⟨m + 1, by omega⟩).stepCoins w coins cfg).state ∧
    (quantMachine isUniv C ⟨0, by omega⟩ ⟨m + 1, by omega⟩).altCount w coins cfg ≤ C.alt + 1 := by
  set t0 : Fin (K + 2) := ⟨0, by omega⟩
  set tm : Fin (K + 2) := ⟨m + 1, by omega⟩
  set L := Nat.size (w.length - 1)
  set M := quantMachine isUniv C t0 tm
  have ht0_ne_tm : t0 ≠ tm := Fin.ne_of_val_ne (Nat.zero_ne_add_one m)
  have hem := embed_machine_sim C.M M Sum.inr (fun _ => rfl) (fun _ _ _ _ _ => rfl) w
  have hcfg_eq : cfg = quantGuessCfg cfg t0 tm 0 0 .eq cfg.steps :=
    quantGuessCfg_init_eq isUniv hm C hst hvalid
  have htotal : (C.cL + 2) * L + (C.c0 + 2) = L + 1 + (L + 1) + (C.cL * L + C.c0) := by ring
  have hsp1 : coins = coins.take L ++ coins.drop L := (List.take_append_drop L coins).symm
  set bs₁ := coins.take L
  set rem1 := coins.drop L
  have hbs₁ : bs₁.length = L := by
    rw [List.length_take]
    omega
  have hrem1 : rem1.length = 1 + (L + 1) + (C.cL * L + C.c0) := by
    rw [List.length_drop]
    omega
  cases hrem1_eq : rem1 with
  | nil =>
    simp only [hrem1_eq, List.length_nil] at hrem1
    omega
  | cons b_chk rem2 =>
    rw [hrem1_eq, List.length_cons] at hrem1
    obtain ⟨hgs, hga⟩ := compileQuant_guess_run isUniv C ht0_ne_tm hvalid 0 (Nat.zero_le L) 0
      (by simp only [pow_zero, Nat.zero_lt_one]) cfg.steps bs₁
      (by simpa only [Nat.sub_zero] using hbs₁)
    simp only [zero_add, pow_zero, mul_one, Nat.sub_zero] at hgs hga
    change M.stepCoins w bs₁ (quantGuessCfg cfg t0 tm 0 0 .eq cfg.steps) = _ at hgs
    change M.altCount w bs₁ (quantGuessCfg cfg t0 tm 0 0 .eq cfg.steps) = 0 at hga
    have hchk := compileQuant_check_step isUniv C hw ht0_ne_tm hvalid
      (hbs₁ ▸ lsbValue_lt bs₁) b_chk (cfg.steps + L)
    by_cases hv : lsbValue bs₁ < w.length
    · simp only [hv, ↓reduceIte] at hchk
      set bs₂ := rem2.take (L + 1)
      set bs₃ := rem2.drop (L + 1)
      have hbs₂ : bs₂.length = L + 1 := by
        rw [List.length_take]
        omega
      have hbs₃ : bs₃.length = C.cL * L + C.c0 := by
        rw [List.length_drop]
        omega
      have hne : bs₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
      set bs₂a := bs₂.dropLast
      set b_end := bs₂.getLast hne
      have hbs₂_eq : bs₂ = bs₂a ++ [b_end] := (List.dropLast_append_getLast hne).symm
      have hbs₂a : bs₂a.length = L := by
        rw [hbs₂_eq, List.length_append, List.length_singleton] at hbs₂
        omega
      obtain ⟨hrs, hra⟩ := compileQuant_rewind_run isUniv C ht0_ne_tm hvalid L le_rfl (lsbValue bs₁)
        (cfg.steps + L + 1) bs₂a hbs₂a
      have hdone := compileQuant_rewind_done isUniv C ht0_ne_tm hvalid (lsbValue bs₁)
        (cfg.steps + L + 1 + L) b_end
      have hfull : coins = (bs₁ ++ b_chk :: (bs₂a ++ [b_end])) ++ bs₃ := by
        rw [hsp1, hrem1_eq, ← List.take_append_drop (L + 1) rem2, ← hbs₂_eq]
        simp only [List.append_assoc, List.cons_append]
        rfl
      have hst' : M.stepCoins w (bs₁ ++ b_chk :: (bs₂a ++ [b_end])) cfg =
          mapCfgState Sum.inr
            (quantExitCfg C cfg t0 tm L (lsbValue bs₁) (cfg.steps + L + 1 + L + 1)) := by
        conv_lhs => rw [hcfg_eq]
        rw [stepCoins_append, hgs, RandomAccessAltMachine.stepCoins, hchk,
          stepCoins_append, hrs, RandomAccessAltMachine.stepCoins, hdone,
          RandomAccessAltMachine.stepCoins]
      have halt' : M.altCount w (bs₁ ++ b_chk :: (bs₂a ++ [b_end])) cfg ≤ 1 := by
        conv_lhs => rw [hcfg_eq]
        rw [altCount_append, hga, hgs, zero_add, RandomAccessAltMachine.altCount, hchk]
        rw [show M.altStep
            (quantGuessCfg cfg t0 tm L (lsbValue bs₁) (foldCmp (lsbValue bs₁) (w.length - 1) L)
              (cfg.steps + L)).state
            (quantRewindCfg cfg t0 tm L (lsbValue bs₁) ((L : ℤ) - 1) (cfg.steps + L + 1)).state =
            0 from quantMachine_altStep_same isUniv C t0 tm _ _ (Or.inr ⟨_, rfl⟩) (Or.inl rfl),
          zero_add, altCount_append, hra, hrs, zero_add, RandomAccessAltMachine.altCount, hdone,
          RandomAccessAltMachine.altCount, Nat.add_zero]
        exact altStep_le_one M _ _
      obtain ⟨hrunsC, _⟩ := C.spec w hw (Fin.snoc env ⟨lsbValue bs₁, hv⟩) _ rfl
        (compileQuant_valid_exit hm C hvalid hv _)
      obtain ⟨hhC, haC⟩ := hrunsC bs₃ hbs₃
      have haC' : C.M.altCount w bs₃
          (quantExitCfg C cfg t0 tm L (lsbValue bs₁) (cfg.steps + L + 1 + L + 1)) ≤ C.alt := haC
      rw [hfull, stepCoins_append, hst', hem.2.1, altCount_append, hst', hem.2.2.1]
      exact ⟨by simpa only [RandomAccessAltMachine.IsHalted, mapCfgState] using hhC, by omega⟩
    · simp only [hv, ↓reduceIte] at hchk
      have hfull' : coins = (bs₁ ++ [b_chk]) ++ rem2 := by
        rw [hsp1, hrem1_eq]
        simp only [List.append_assoc, List.singleton_append]
      have hst' : M.stepCoins w (bs₁ ++ [b_chk]) cfg =
          { (quantGuessCfg cfg t0 tm L (lsbValue bs₁) .gt (cfg.steps + L)) with
            state := if isUniv then .inl .acc else .inl .rej, steps := cfg.steps + L + 1 } := by
        conv_lhs => rw [hcfg_eq]
        rw [stepCoins_append, hgs, RandomAccessAltMachine.stepCoins, hchk,
          RandomAccessAltMachine.stepCoins]
      have halt' : M.altCount w (bs₁ ++ [b_chk]) cfg = 0 := by
        conv_lhs => rw [hcfg_eq]
        rw [altCount_append, hga, hgs, zero_add, RandomAccessAltMachine.altCount, hchk,
          RandomAccessAltMachine.altCount, Nat.add_zero]
        unfold RandomAccessAltMachine.altStep
        cases isUniv <;> rfl
      have hhalt_rej : M.IsHalted (if isUniv then .inl .acc else .inl .rej) := by
        cases isUniv <;> simp only [RandomAccessAltMachine.IsHalted, M,
          Bool.false_eq_true, ↓reduceIte, true_or, or_true]
      rw [hfull', stepCoins_append, hst', stepCoins_of_halted M w _ hhalt_rej,
        altCount_append, hst', halt', altCount_of_halted M w _ hhalt_rej]
      exact ⟨hhalt_rej, Nat.zero_le _⟩

private theorem compileQuant_spec {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool) (hm : m < K)
    (C : CompiledNNF K (m + 1) ψ) :
    CompiledNNFSpec (quantMachine isUniv C ⟨0, by omega⟩ ⟨m + 1, by omega⟩)
      (C.cL + 2) (C.c0 + 2) (C.alt + 1) (if isUniv then .all ψ else .ex ψ) := by
  intro w hw env cfg L hst hvalid
  refine ⟨compileQuant_runs isUniv hm C hw hst hvalid, ?_⟩
  set t0 : Fin (K + 2) := ⟨0, by omega⟩
  set tm : Fin (K + 2) := ⟨m + 1, by omega⟩
  set M := quantMachine isUniv C t0 tm
  have ht0_ne_tm : t0 ≠ tm := Fin.ne_of_val_ne (Nat.zero_ne_add_one m)
  have hem := embed_machine_sim C.M M Sum.inr (fun _ => rfl) (fun _ _ _ _ _ => rfl) w
  have hn_lt : w.length - 1 < 2 ^ L := Nat.lt_size_self (w.length - 1)
  have hcfg_eq : cfg = quantGuessCfg cfg t0 tm 0 0 .eq cfg.steps :=
    quantGuessCfg_init_eq isUniv hm C hst hvalid
  have hdet_acc {t : ℕ} {c c' : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)}
      (hk : M.kind c.state = if isUniv then .universal else .existential)
      (hnext : ∀ b, M.next w b c = c') :
      M.AcceptsWithin w (t + 1) c ↔ M.AcceptsWithin w t c' := by
    rw [RandomAccessAltMachine.AcceptsWithin, hk]
    cases isUniv <;> simp only [Bool.false_eq_true, ↓reduceIte, hnext, exists_const, forall_const]
  have hrewind_acc (v : ℕ) : ∀ (k' : ℕ), k' ≤ L → ∀ (st rem : ℕ),
      M.AcceptsWithin w (k' + 1 + rem) (quantRewindCfg cfg t0 tm L v ((k' : ℤ) - 1) st) ↔
        M.AcceptsWithin w rem
          (mapCfgState Sum.inr (quantExitCfg C cfg t0 tm L v (st + k' + 1))) := by
    intro k'
    induction k' with
    | zero =>
      intro _ st rem
      rw [show 0 + 1 + rem = rem + 1 by omega]
      simpa only [Nat.cast_zero, zero_sub, add_zero] using
        hdet_acc (c := quantRewindCfg cfg t0 tm L v (-1) st) rfl
          (fun b => compileQuant_rewind_done isUniv C ht0_ne_tm hvalid v st b)
    | succ k' ih =>
      intro hk' st rem
      have hcast : ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) := by
        push_cast
        omega
      rw [hcast, show k' + 1 + 1 + rem = (k' + 1 + rem) + 1 by omega,
        hdet_acc (c := quantRewindCfg cfg t0 tm L v (k' : ℤ) st) rfl
          (fun b => compileQuant_rewind_step isUniv C ht0_ne_tm hvalid v k' (by omega) b st)]
      simpa only [Nat.add_assoc, Nat.add_comm 1 k'] using ih (by omega) (st + 1) rem
  have hleaf_acc (bs₁ : List Bool) (hbs₁ : bs₁.length = L) :
      M.AcceptsWithin w (1 + (L + 1) + (C.cL * L + C.c0))
        (quantGuessCfg cfg t0 tm L (lsbValue bs₁) (foldCmp (lsbValue bs₁) (w.length - 1) L)
          (cfg.steps + L)) ↔
      if hv : lsbValue bs₁ < w.length then ψ.eval w hw (Fin.snoc env ⟨lsbValue bs₁, hv⟩)
      else isUniv = true := by
    have hchk (b : Bool) := compileQuant_check_step isUniv C hw ht0_ne_tm hvalid
      (hbs₁ ▸ lsbValue_lt bs₁) b (cfg.steps + L)
    rw [show 1 + (L + 1) + (C.cL * L + C.c0) = (L + 1 + (C.cL * L + C.c0)) + 1 by omega]
    by_cases hv : lsbValue bs₁ < w.length
    · simp only [hv, ↓reduceDIte, ↓reduceIte] at hchk ⊢
      rw [hdet_acc rfl hchk, hrewind_acc (lsbValue bs₁) L le_rfl (cfg.steps + L + 1) _, hem.2.2.2]
      exact (C.spec w hw (Fin.snoc env ⟨lsbValue bs₁, hv⟩) _ rfl
        (compileQuant_valid_exit hm C hvalid hv _)).2
    · simp only [hv, ↓reduceDIte, ↓reduceIte] at hchk ⊢
      rw [hdet_acc rfl hchk]
      cases isUniv with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
        exact not_acceptsWithin_of_reject M w _ rfl
      | true =>
        simp only [↓reduceIte, iff_true]
        exact acceptsWithin_of_accept M w _ rfl
  rw [hcfg_eq, show (C.cL + 2) * L + (C.c0 + 2) = L + (1 + (L + 1) + (C.cL * L + C.c0)) by ring]
  change M.AcceptsWithin w (L + (1 + (L + 1) + (C.cL * L + C.c0)))
      (quantGuessCfg cfg t0 tm 0 0 (foldCmp 0 (w.length - 1) 0) cfg.steps) ↔ _
  rw [compileQuant_guess_acc isUniv C ht0_ne_tm hvalid L 0 (zero_add L) 0
    (by simp only [pow_zero, Nat.zero_lt_one]) cfg.steps _]
  simp only [zero_add, pow_zero, mul_one]
  cases isUniv with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, NNF.eval]
    refine ⟨fun ⟨bs, hbs, ha⟩ => ?_, fun ⟨j, hj⟩ => ?_⟩
    · rw [hleaf_acc bs hbs] at ha
      by_cases hv : lsbValue bs < w.length
      · simp only [hv, ↓reduceDIte] at ha
        exact ⟨⟨lsbValue bs, hv⟩, ha⟩
      · simp only [hv, ↓reduceDIte, Bool.false_eq_true] at ha
    · refine ⟨lowBits L j.val, length_lowBits L j.val, ?_⟩
      rw [hleaf_acc _ (length_lowBits L j.val)]
      simp only [lsbValue_lowBits (lt_of_le_of_lt (Nat.le_sub_one_of_lt j.isLt) hn_lt),
        j.isLt, ↓reduceDIte, Fin.eta]
      exact hj
  | true =>
    simp only [↓reduceIte, NNF.eval]
    refine ⟨fun hall j => ?_, fun hall bs hbs => ?_⟩
    · have h1 := hall (lowBits L j.val) (length_lowBits L j.val)
      rw [hleaf_acc _ (length_lowBits L j.val)] at h1
      simpa only [lsbValue_lowBits (lt_of_le_of_lt (Nat.le_sub_one_of_lt j.isLt) hn_lt),
        j.isLt, ↓reduceDIte, Fin.eta] using h1
    · rw [hleaf_acc bs hbs]
      split_ifs with hv
      · exact hall ⟨lsbValue bs, hv⟩
      · rfl

private def compileQuant {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool) (hm : m < K)
    (C : CompiledNNF K (m + 1) ψ) :
    CompiledNNF K m (if isUniv then .all ψ else .ex ψ) where
  State := QuantState ⊕ C.State
  fin := letI := C.fin; inferInstance
  M := quantMachine isUniv C ⟨0, by omega⟩ ⟨m + 1, by omega⟩
  cL := C.cL + 2
  c0 := C.c0 + 2
  alt := C.alt + 1
  spec := compileQuant_spec isUniv hm C

/-- Leaf 0: compile `lit pos falsum`. -/
private def compileFalsum {K m : ℕ} (pos : Bool) : CompiledNNF K m (.lit pos .falsum) where
  State := Bool
  fin := inferInstance
  M :=
    { q₀ := !pos
      kind b := if b then .accept else .reject
      tr q _ is ws _ := stayAction q is ws }
  cL := 0
  c0 := 0
  alt := 0
  spec := by
    intro w hw env cfg L hst _
    constructor
    · intro coins hlen
      cases coins with
      | nil =>
        refine ⟨?_, Nat.zero_le _⟩
        rw [RandomAccessAltMachine.stepCoins, hst]
        cases pos <;> simp only [RandomAccessAltMachine.IsHalted, Bool.not_false, Bool.not_true,
          ↓reduceIte, Bool.false_eq_true, true_or, or_true]
      | cons _ _ => simp only [List.length_cons] at hlen; omega
    · simp only [zero_mul, add_zero, RandomAccessAltMachine.AcceptsWithin, hst, NNF.eval,
        NNFAtom.eval]
      cases pos <;> decide

/-- Comparison mode for `compileCmp`. -/
private inductive CmpMode where
  | eq | lt | le
  deriving DecidableEq

private def CmpMode.check (mode : CmpMode) (cmp : Ordering) : Bool :=
  match mode, cmp with
  | .eq, .eq => true
  | .lt, .lt => true
  | .le, .lt => true
  | .le, .eq => true
  | _, _ => false

private def CmpMode.atom {m : ℕ} (t₁ t₂ : NNFTerm m) : CmpMode → NNFAtom m
  | .eq => .eq t₁ t₂
  | .lt => .lt t₁ t₂
  | .le => .le t₁ t₂

private theorem CmpMode.check_compare (mode : CmpMode) (u v : ℕ) :
    mode.check (Ord.compare u v) =
      match mode with
      | .eq => decide (u = v)
      | .lt => decide (u < v)
      | .le => decide (u ≤ v) := by
  cases mode <;> simp only [Ord.compare, compareOfLessAndEq] <;>
    split_ifs <;> simp only [CmpMode.check] <;>
    first | (symm; exact decide_eq_true (by omega)) | (symm; exact decide_eq_false (by omega))

private inductive CmpState where
  | scan (atZero : Bool) (cmp : Ordering)
  | acc
  | rej
  deriving DecidableEq

private instance : Finite CmpState :=
  Finite.of_equiv ((Bool × Ordering) ⊕ Bool)
    { toFun
        | .inl (b, c) => .scan b c
        | .inr true => .acc
        | .inr false => .rej
      invFun
        | .scan b c => .inl (b, c)
        | .acc => .inr true
        | .rej => .inr false
      left_inv := by rintro (⟨b, c⟩ | (_ | _)) <;> rfl
      right_inv := by rintro (⟨b, c⟩ | _ | _) <;> rfl }

/-- Leaf 1: compile `=`, `<`, or `≤` in `L + 1` deterministic steps and `0` alternations. -/
private abbrev cmpMachine {K m : ℕ} (pos : Bool) (mode : CmpMode) (t₁ t₂ : NNFTerm m)
    (t0 : Fin (K + 2)) : RandomAccessAltMachine (K + 2) CmpState :=
  { q₀ := .scan true .eq
    kind
      | .scan _ _ => .existential
      | .acc => .accept
      | .rej => .reject
    tr q _ is ws _ := match q with
      | .scan atZero cmp =>
        match ws t0 with
        | some _ =>
          let b₁ := readTermBit atZero ws t₁
          let b₂ := readTermBit atZero ws t₂
          { nextState := .scan false (updateCmp cmp b₁ b₂)
            indexWrite := is
            indexDir := 0
            workWrite := ws
            workDir := fun _ => 1 }
        | none =>
          stayAction (if (mode.check cmp == pos) then .acc else .rej) is ws
      | .acc => stayAction .acc is ws
      | .rej => stayAction .rej is ws }

private theorem readTermBit_of_validEnvCfg_on {K m L : ℕ} {State : Type}
    {w : List Bool} (hw : 2 ≤ w.length) {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) State}
    (hvalid : ValidEnvCfg K m L w.length env cfg)
    {i : ℕ} (hi : i < L) {ws : Fin (K + 2) → Option Bool}
    (hagree : ∀ j : Fin (K + 2), j.val ≤ m → ws j = cfg.workTapes j (i : ℤ))
    (t : NNFTerm m) :
    readTermBit (decide (i = 0)) ws t = (t.eval env).testBit i := by
  refine readTermBit_eq hw env ws hi ?_ ?_ t
  · rw [hagree ⟨0, by omega⟩ (Nat.zero_le m)]
    exact hvalid.2.2.2.1 i
  · intro r
    obtain ⟨hr, _, ht⟩ := hvalid.2.2.2.2.1 r
    exact ⟨hr, by rw [hagree ⟨r.val + 1, hr⟩ (Nat.succ_le_of_lt r.isLt)]; exact ht i⟩

private theorem compileCmp_spec {K m : ℕ} (pos : Bool) (mode : CmpMode) (t₁ t₂ : NNFTerm m) :
    CompiledNNFSpec (cmpMachine (K := K) pos mode t₁ t₂ ⟨0, by omega⟩) 1 1 0
      (.lit pos (mode.atom t₁ t₂)) := by
  intro w hw env cfg L hst hvalid
  let t0 : Fin (K + 2) := ⟨0, by omega⟩
  set M := cmpMachine (K := K) pos mode t₁ t₂ t0
  set u := t₁.eval env
  set v := t₂.eval env
  have hn_lt : w.length - 1 < 2 ^ L := Nat.lt_size_self (w.length - 1)
  have hu_lt : u < 2 ^ L := lt_of_le_of_lt (Nat.le_sub_one_of_lt (t₁.eval_lt hw env)) hn_lt
  have hv_lt : v < 2 ^ L := lt_of_le_of_lt (Nat.le_sub_one_of_lt (t₂.eval_lt hw env)) hn_lt
  let scanCfg (i st : ℕ) : RandomAccessAltCfg (K + 2) CmpState :=
    { state := .scan (decide (i = 0)) (foldCmp u v i), indexTape := cfg.indexTape, indexPos := 0
      workTapes := cfg.workTapes, workTapePos := fun _ => (i : ℤ), steps := st }
  have hcfg_eq : cfg = scanCfg 0 cfg.steps := by
    have hp := validEnvCfg_workTapePos_zero hvalid
    have hi1 := hvalid.1
    cases cfg
    dsimp only at hst hi1 hp
    simp only [scanCfg, decide_true, foldCmp, Nat.cast_zero]
    congr 1
    exact funext hp
  have hscan_step (i : ℕ) (hi : i < L) (b : Bool) (st : ℕ) :
      M.next w b (scanCfg i st) = scanCfg (i + 1) (st + 1) := by
    unfold RandomAccessAltMachine.next
    simp only [M, scanCfg]
    have ht0_some : cfg.workTapes t0 (i : ℤ) = some ((w.length - 1).testBit i) := by
      rw [hvalid.2.2.2.1 i, tapeBits_at hi]
    have hb1 := readTermBit_of_validEnvCfg_on hw hvalid hi (fun _ _ => rfl) t₁
    have hb2 := readTermBit_of_validEnvCfg_on hw hvalid hi (fun _ _ => rfl) t₂
    simp only [ht0_some, hb1, hb2, foldCmp, u, v, Nat.succ_ne_zero, decide_false,
      SignType.coe_zero, SignType.coe_one, add_zero, Function.update_eq_self,
      Nat.cast_add, Nat.cast_one]
  have hfinish (b : Bool) (st : ℕ) :
      M.next w b (scanCfg L st) =
        { (scanCfg L st) with
          state := if (mode.check (foldCmp u v L) == pos) then .acc else .rej
          steps := st + 1 } := by
    have hw0 : cfg.workTapes t0 (L : ℤ) = none := by
      rw [hvalid.2.2.2.1 L, tapeBits_none (by omega)]
    exact stayAction_next M w b (scanCfg L st) _ (Or.inl _root_.rfl)
      (by simp only [M, scanCfg, hw0])
  have hscan : DetExRun M w L (scanCfg 0 cfg.steps) (scanCfg L (cfg.steps + L)) := by
    simpa only [Nat.one_mul, add_zero] using
      DetExRun.iterate M w 1 (fun i => scanCfg i (cfg.steps + i)) L (fun _ _ => _root_.rfl)
        (fun i hi => DetExRun.single M w _root_.rfl (fun b => hscan_step i hi b (cfg.steps + i)))
  have hrun : DetExRun M w (L + 1) cfg
      { (scanCfg L (cfg.steps + L)) with
        state := if (mode.check (foldCmp u v L) == pos) then .acc else .rej,
        steps := cfg.steps + L + 1 } := by
    rw [hcfg_eq]
    exact hscan.trans (DetExRun.single M w _root_.rfl (fun b => hfinish b (cfg.steps + L)))
      _root_.rfl
  have hspec := halted_detPrefix_spec M w (mode.check (foldCmp u v L) == pos)
    (Ttot := 1 * L + 1) (alt := 0) (by omega) hrun
    (by cases (mode.check (foldCmp u v L) == pos) <;> rfl)
  refine ⟨by simpa only [one_mul] using hspec.1, ?_⟩
  rw [hspec.2, foldCmp_eq_compare, Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt hv_lt,
    CmpMode.check_compare]
  simp only [NNF.eval]
  have hatom : (mode.atom t₁ t₂).eval w hw env =
      match mode with | .eq => decide (u = v) | .lt => decide (u < v) | .le => decide (u ≤ v) := by
    cases mode <;> rfl
  rw [hatom]
  cases mode <;> cases (_ == pos) <;> decide

private def compileCmp {K m : ℕ} (pos : Bool) (mode : CmpMode) (t₁ t₂ : NNFTerm m) :
    CompiledNNF K m (.lit pos (mode.atom t₁ t₂)) where
  State := CmpState
  fin := inferInstance
  M := cmpMachine pos mode t₁ t₂ ⟨0, by omega⟩
  cL := 1
  c0 := 1
  alt := 0
  spec := compileCmp_spec pos mode t₁ t₂

private inductive LetterState where
  | copy (atZero : Bool)
  | query
  | acc
  | rej
  deriving DecidableEq

private instance : Finite LetterState :=
  Finite.of_equiv (Option Bool ⊕ Bool)
    { toFun
        | .inl (some b) => .copy b
        | .inl none => .query
        | .inr true => .acc
        | .inr false => .rej
      invFun
        | .copy b => .inl (some b)
        | .query => .inl none
        | .acc => .inr true
        | .rej => .inr false
      left_inv := by rintro ((b | _) | (_ | _)) <;> rfl
      right_inv := by rintro (b | _ | _ | _) <;> rfl }

/-- Leaf 2: compile `letter b t` by copying `t` onto the index tape and querying `w[addr]?`. -/
private abbrev letterMachine {K m : ℕ} (pos b0 : Bool) (t : NNFTerm m) (t0 : Fin (K + 2)) :
    RandomAccessAltMachine (K + 2) LetterState :=
  { q₀ := .copy true
    kind
      | .copy _ | .query => .existential
      | .acc => .accept
      | .rej => .reject
    tr q ib is ws _ := match q with
      | .copy atZero =>
        match ws t0 with
        | some _ =>
          { nextState := .copy false
            indexWrite := some (readTermBit atZero ws t)
            indexDir := 1
            workWrite := ws
            workDir := fun _ => 1 }
        | none => stayAction .query is ws
      | .query => stayAction (if ((ib == some b0) == pos) then .acc else .rej) is ws
      | .acc => stayAction .acc is ws
      | .rej => stayAction .rej is ws }

private theorem compileLetter_spec {K m : ℕ} (pos b0 : Bool) (t : NNFTerm m) :
    CompiledNNFSpec (letterMachine (K := K) pos b0 t ⟨0, by omega⟩) 1 2 0
      (.lit pos (.letter b0 t)) := by
  intro w hw env cfg L hst hvalid
  let t0 : Fin (K + 2) := ⟨0, by omega⟩
  set M := letterMachine (K := K) pos b0 t t0
  set u := t.eval env
  have hu_lt_n : u < w.length := t.eval_lt hw env
  have hu_lt : u < 2 ^ L :=
    lt_of_le_of_lt (Nat.le_sub_one_of_lt hu_lt_n) (Nat.lt_size_self (w.length - 1))
  let copyCfg (i st : ℕ) : RandomAccessAltCfg (K + 2) LetterState :=
    { state := .copy (decide (i = 0)), indexTape := tapeBits i u, indexPos := (i : ℤ)
      workTapes := cfg.workTapes, workTapePos := fun _ => (i : ℤ), steps := st }
  have hcfg_eq : cfg = copyCfg 0 cfg.steps := by
    have hp := validEnvCfg_workTapePos_zero hvalid
    have hi1 := hvalid.1
    have hi2 := hvalid.2.1
    cases cfg
    dsimp only at hst hi1 hi2 hp
    simp only [copyCfg, decide_true, Nat.cast_zero]
    congr 1
    · funext z
      rw [tapeBits_zero]
      exact hi2 z
    · exact funext hp
  have hcopy_step (i : ℕ) (hi : i < L) (b : Bool) (st : ℕ) :
      M.next w b (copyCfg i st) = copyCfg (i + 1) (st + 1) := by
    unfold RandomAccessAltMachine.next
    simp only [M, copyCfg]
    have ht0_some : cfg.workTapes t0 (i : ℤ) = some ((w.length - 1).testBit i) := by
      rw [hvalid.2.2.2.1 i, tapeBits_at hi]
    have hbt := readTermBit_of_validEnvCfg_on hw hvalid hi (fun _ _ => rfl) t
    simp only [ht0_some, hbt, Nat.succ_ne_zero, decide_false, SignType.coe_one,
      Function.update_eq_self, Nat.cast_add, Nat.cast_one]
    congr 1
    exact tapeBits_update_bit
  have hto_query (b : Bool) (st : ℕ) :
      M.next w b (copyCfg L st) = { (copyCfg L st) with state := .query, steps := st + 1 } := by
    have hw0 : cfg.workTapes t0 (L : ℤ) = none := by
      rw [hvalid.2.2.2.1 L, tapeBits_none (by omega)]
    exact stayAction_next M w b (copyCfg L st) .query (Or.inl _root_.rfl)
      (by simp only [M, copyCfg, hw0])
  have hquery_step (b : Bool) (st : ℕ) (hstL : L ≤ st) :
      M.next w b { (copyCfg L st) with state := .query, steps := st + 1 } =
        { (copyCfg L st) with
          state := if ((decide (w[u]'hu_lt_n = b0)) == pos) then .acc else .rej,
          steps := st + 2 } := by
    have haddr : ({ (copyCfg L st) with state := .query, steps := st + 1 } :
        RandomAccessAltCfg (K + 2) LetterState).indexAddr = u := by
      simp only [RandomAccessAltCfg.indexAddr, copyCfg]
      exact lsbValue_readIndexBits_tapeBits (by omega) hu_lt
    have hib : w[({ (copyCfg L st) with state := .query, steps := st + 1 } :
        RandomAccessAltCfg (K + 2) LetterState).indexAddr]? = some (w[u]'hu_lt_n) := by
      rw [haddr, List.getElem?_eq_getElem hu_lt_n]
    have hbeq : (some (w[u]'hu_lt_n) == some b0) = decide (w[u]'hu_lt_n = b0) := by
      cases w[u]'hu_lt_n <;> cases b0 <;> decide
    exact stayAction_next M w b { (copyCfg L st) with state := .query, steps := st + 1 } _
      (Or.inl _root_.rfl) (by simp only [M, hib, hbeq])
  have hcopy : DetExRun M w L (copyCfg 0 cfg.steps) (copyCfg L (cfg.steps + L)) := by
    simpa only [Nat.one_mul, add_zero] using
      DetExRun.iterate M w 1 (fun i => copyCfg i (cfg.steps + i)) L (fun _ _ => _root_.rfl)
        (fun i hi => DetExRun.single M w _root_.rfl (fun b => hcopy_step i hi b (cfg.steps + i)))
  have hrun : DetExRun M w (L + 2) cfg
      { (copyCfg L (cfg.steps + L)) with
        state := if ((decide (w[u]'hu_lt_n = b0)) == pos) then .acc else .rej,
        steps := cfg.steps + L + 2 } := by
    rw [hcfg_eq, show L + 2 = L + 1 + 1 by omega]
    exact (hcopy.trans (DetExRun.single M w _root_.rfl (fun b => hto_query b (cfg.steps + L)))
      _root_.rfl).trans
      (DetExRun.single M w _root_.rfl (fun b => hquery_step b (cfg.steps + L) (by omega)))
        _root_.rfl
  have hspec := halted_detPrefix_spec M w (decide (w[u]'hu_lt_n = b0) == pos)
    (Ttot := 1 * L + 2) (alt := 0) (by omega) hrun
    (by cases (decide (w[u]'hu_lt_n = b0) == pos) <;> rfl)
  refine ⟨by simpa only [one_mul] using hspec.1, ?_⟩
  rw [hspec.2]
  simp only [NNF.eval, NNFAtom.eval]
  cases (decide (w[u]'hu_lt_n = b0) == pos) <;> decide

private def compileLetter {K m : ℕ} (pos b0 : Bool) (t : NNFTerm m) :
    CompiledNNF K m (.lit pos (.letter b0 t)) where
  State := LetterState
  fin := inferInstance
  M := letterMachine pos b0 t ⟨0, by omega⟩
  cL := 1
  c0 := 2
  alt := 0
  spec := compileLetter_spec pos b0 t

private inductive BitState where
  | copy (atZero : Bool)
  | rewind
  | decScan
  | decBack
  | acc
  | rej
  deriving DecidableEq

private instance : Finite BitState :=
  Finite.of_equiv (Option Bool ⊕ Fin 4)
    { toFun
        | .inl (some b) => .copy b
        | .inl none => .rewind
        | .inr 0 => .decScan
        | .inr 1 => .decBack
        | .inr 2 => .acc
        | .inr 3 => .rej
      invFun
        | .copy b => .inl (some b)
        | .rewind => .inl none
        | .decScan => .inr 0
        | .decBack => .inr 1
        | .acc => .inr 2
        | .rej => .inr 3
      left_inv := by
        rintro ((b | _) | i)
        · rfl
        · rfl
        · fin_cases i <;> rfl
      right_inv := by rintro (b | _ | _ | _ | _ | _) <;> rfl }

/-- Leaf 3: compile `BIT(t₁, t₂)` via amortized binary decrement on scratch tape `K + 1` in
`≤ 9 * L + 6` deterministic steps and `0` alternations. -/
private abbrev bitMachine {K m : ℕ} (pos : Bool) (t₁ t₂ : NNFTerm m) (t0 tS : Fin (K + 2)) :
    RandomAccessAltMachine (K + 2) BitState :=
  { q₀ := .copy true
    kind
      | .acc => .accept
      | .rej => .reject
      | _ => .existential
    tr q _ is ws _ := match q with
      | .copy atZero =>
        match ws t0 with
        | some _ =>
          { nextState := .copy false
            indexWrite := some (readTermBit atZero ws t₁)
            indexDir := 1
            workWrite := Function.update ws tS (some (readTermBit atZero ws t₂))
            workDir := fun _ => 1 }
        | none =>
          { nextState := .rewind
            indexWrite := is
            indexDir := -1
            workWrite := ws
            workDir := fun j => if j = tS then -1 else 0 }
      | .rewind =>
        match is with
        | some _ =>
          { nextState := .rewind
            indexWrite := is
            indexDir := -1
            workWrite := ws
            workDir := fun j => if j = tS then -1 else 0 }
        | none =>
          { nextState := .decScan
            indexWrite := is
            indexDir := 1
            workWrite := ws
            workDir := fun j => if j = tS then 1 else 0 }
      | .decScan =>
        match ws tS with
        | some false =>
          { nextState := .decScan
            indexWrite := is
            indexDir := 0
            workWrite := Function.update ws tS (some true)
            workDir := fun j => if j = tS then 1 else 0 }
        | some true =>
          { nextState := .decBack
            indexWrite := is
            indexDir := 1
            workWrite := Function.update ws tS (some false)
            workDir := fun j => if j = tS then -1 else 0 }
        | none =>
          stayAction (if ((is == some true) == pos) then .acc else .rej) is ws
      | .decBack =>
        match is with
        | none => stayAction (if !pos then .acc else .rej) is ws
        | some _ =>
          match ws tS with
          | some _ =>
            { nextState := .decBack
              indexWrite := is
              indexDir := 0
              workWrite := ws
              workDir := fun j => if j = tS then -1 else 0 }
          | none =>
            { nextState := .decScan
              indexWrite := is
              indexDir := 0
              workWrite := ws
              workDir := fun j => if j = tS then 1 else 0 }
      | .acc => stayAction .acc is ws
      | .rej => stayAction .rej is ws }

private def bitCopyCfg {K : ℕ} (cfg : RandomAccessAltCfg (K + 2) BitState)
    (tS : Fin (K + 2)) (u v i st : ℕ) : RandomAccessAltCfg (K + 2) BitState :=
  { state := .copy (decide (i = 0)), indexTape := tapeBits i u, indexPos := (i : ℤ)
    workTapes := fun j => if j = tS then tapeBits i v else cfg.workTapes j
    workTapePos := fun _ => (i : ℤ), steps := st }

private def bitRewCfg {K : ℕ} (cfg : RandomAccessAltCfg (K + 2) BitState)
    (tS : Fin (K + 2)) (L u : ℕ) (q : BitState) (pU pS : ℤ) (cTape : ℤ → Option Bool)
    (st : ℕ) : RandomAccessAltCfg (K + 2) BitState :=
  { state := q, indexTape := tapeBits L u, indexPos := pU
    workTapes := fun j => if j = tS then cTape else cfg.workTapes j
    workTapePos := fun j => if j = tS then pS else (L : ℤ), steps := st }

private def bitFlippedTape (L c j : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < j then some true else tapeBits L c z

private theorem compileBit_prefix_run {K m : ℕ} (hm : m ≤ K) (pos : Bool) (t₁ t₂ : NNFTerm m)
    {w : List Bool} (hw : 2 ≤ w.length) {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) BitState}
    (hst : cfg.state = (bitMachine (K := K) pos t₁ t₂ ⟨0, by omega⟩ ⟨K + 1, by omega⟩).q₀)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg) :
    DetExRun (bitMachine (K := K) pos t₁ t₂ ⟨0, by omega⟩ ⟨K + 1, by omega⟩) w
      (2 * Nat.size (w.length - 1) + 2) cfg
      (bitRewCfg cfg ⟨K + 1, by omega⟩ (Nat.size (w.length - 1)) (t₁.eval env) .decScan 0 0
        (tapeBits (Nat.size (w.length - 1)) (t₂.eval env))
        (cfg.steps + 2 * Nat.size (w.length - 1) + 2)) := by
  let t0 : Fin (K + 2) := ⟨0, by omega⟩
  let tS : Fin (K + 2) := ⟨K + 1, by omega⟩
  set L := Nat.size (w.length - 1)
  set M := bitMachine (K := K) pos t₁ t₂ t0 tS
  set u := t₁.eval env
  set v := t₂.eval env
  have ht0_ne_tS : t0 ≠ tS := Fin.ne_of_val_ne (Nat.zero_ne_add_one K)
  have hcfg_eq : cfg = bitCopyCfg cfg tS u v 0 cfg.steps := by
    have hp := validEnvCfg_workTapePos_zero hvalid
    have hi1 := hvalid.1
    have hi2 := hvalid.2.1
    have hrest := hvalid.2.2.2.2.2
    cases cfg
    dsimp only at hst hi1 hi2 hp hrest
    simp only [bitCopyCfg, decide_true, Nat.cast_zero]
    congr 1
    · funext z
      rw [tapeBits_zero]
      exact hi2 z
    · funext j z
      split_ifs with hj
      · subst hj
        rw [tapeBits_zero]
        exact (hrest tS (show m + 1 ≤ K + 1 by omega)).2 z
      · rfl
    · exact funext hp
  have hcopy_step (i : ℕ) (hi : i < L) (b : Bool) (st : ℕ) :
      M.next w b (bitCopyCfg cfg tS u v i st) = bitCopyCfg cfg tS u v (i + 1) (st + 1) := by
    unfold RandomAccessAltMachine.next
    simp only [M, bitCopyCfg]
    have hagree : ∀ j : Fin (K + 2), j.val ≤ m →
        (if j = tS then tapeBits i v else cfg.workTapes j) (i : ℤ) = cfg.workTapes j (i : ℤ) :=
      fun j hj => by
        have hne : j ≠ tS := Fin.ne_of_val_ne (by dsimp only [tS]; omega)
        simp only [hne, ↓reduceIte]
    have ht0_some : (if t0 = tS then tapeBits i v else cfg.workTapes t0) (i : ℤ) =
        some ((w.length - 1).testBit i) := by
      rw [hagree t0 (Nat.zero_le m), hvalid.2.2.2.1 i, tapeBits_at hi]
    have hb1 := readTermBit_of_validEnvCfg_on hw hvalid hi hagree t₁
    have hb2 := readTermBit_of_validEnvCfg_on hw hvalid hi hagree t₂
    simp only [ht0_some, hb1, hb2, Nat.succ_ne_zero, decide_false, SignType.coe_one,
      Nat.cast_add, Nat.cast_one]
    congr 1
    · exact tapeBits_update_bit
    · funext j
      by_cases hj : j = tS
      · subst hj
        simp only [Function.update_self, ↓reduceIte]
        exact tapeBits_update_bit
      · simp only [Function.update_of_ne hj, hj, ↓reduceIte, Function.update_eq_self]
  have hcopy_to_rew (b : Bool) (st : ℕ) :
      M.next w b (bitCopyCfg cfg tS u v L st) =
        bitRewCfg cfg tS L u .rewind ((L : ℤ) - 1) ((L : ℤ) - 1) (tapeBits L v) (st + 1) := by
    unfold RandomAccessAltMachine.next
    have hw0 : (if t0 = tS then tapeBits L v else cfg.workTapes t0) (L : ℤ) = none := by
      simp only [ht0_ne_tS, ↓reduceIte]
      rw [hvalid.2.2.2.1 L, tapeBits_none (by omega)]
    simp only [M, bitCopyCfg, hw0, bitRewCfg, SignType.coe_neg_one, Function.update_eq_self]
    congr 1
    funext j
    split_ifs <;> simp only [SignType.coe_zero, SignType.coe_neg_one, add_zero, sub_eq_add_neg]
  have hrew_step (i : ℕ) (hi : i < L) (b : Bool) (st : ℕ) :
      M.next w b (bitRewCfg cfg tS L u .rewind (i : ℤ) (i : ℤ) (tapeBits L v) st) =
        bitRewCfg cfg tS L u .rewind ((i : ℤ) - 1) ((i : ℤ) - 1) (tapeBits L v) (st + 1) := by
    unfold RandomAccessAltMachine.next
    have his : tapeBits L u (i : ℤ) = some (u.testBit i) := tapeBits_at hi
    simp only [M, bitRewCfg]
    rw [his]
    simp only [← his, Function.update_eq_self]
    congr 1
    funext j
    split_ifs <;> simp only [SignType.coe_zero, SignType.coe_neg_one, add_zero, sub_eq_add_neg]
  have hrew_done (b : Bool) (st : ℕ) :
      M.next w b (bitRewCfg cfg tS L u .rewind (-1) (-1) (tapeBits L v) st) =
        bitRewCfg cfg tS L u .decScan 0 0 (tapeBits L v) (st + 1) := by
    unfold RandomAccessAltMachine.next
    have his : tapeBits L u (-1 : ℤ) = none := tapeBits_none (by omega)
    simp only [M, bitRewCfg]
    rw [his]
    simp only [← his, SignType.coe_one, Function.update_eq_self]
    congr 1
    funext j
    split_ifs <;> simp only [SignType.coe_zero, SignType.coe_one, add_zero, neg_add_cancel]
  have hcopy : DetExRun M w L (bitCopyCfg cfg tS u v 0 cfg.steps)
      (bitCopyCfg cfg tS u v L (cfg.steps + L)) := by
    simpa only [Nat.one_mul, add_zero] using
      DetExRun.iterate M w 1 (fun i => bitCopyCfg cfg tS u v i (cfg.steps + i)) L
        (fun _ _ => _root_.rfl)
        (fun i hi => DetExRun.single M w _root_.rfl (fun b => hcopy_step i hi b (cfg.steps + i)))
  have hrew : DetExRun M w L
      (bitRewCfg cfg tS L u .rewind ((L : ℤ) - 1) ((L : ℤ) - 1) (tapeBits L v) (cfg.steps + L + 1))
      (bitRewCfg cfg tS L u .rewind (-1) (-1) (tapeBits L v) (cfg.steps + L + 1 + L)) := by
    have h := DetExRun.iterate_down M w 1
      (fun k => bitRewCfg cfg tS L u .rewind ((k : ℤ) - 1) ((k : ℤ) - 1) (tapeBits L v)
        (cfg.steps + L + 1 + (L - k))) L
      (fun _ _ => _root_.rfl)
      (fun k hk => DetExRun.single M w _root_.rfl (fun b => by
        have hcast : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by
          push_cast
          omega
        rw [hcast, hrew_step k hk b _,
          show cfg.steps + L + 1 + (L - (k + 1)) + 1 = cfg.steps + L + 1 + (L - k) by omega]))
    simpa only [Nat.one_mul, Nat.sub_self, add_zero, Nat.cast_zero, zero_sub, Nat.sub_zero] using h
  have hchain := ((hcopy.trans
    (DetExRun.single M w _root_.rfl (fun b => hcopy_to_rew b (cfg.steps + L))) _root_.rfl).trans
    hrew _root_.rfl).trans
    (DetExRun.single M w _root_.rfl (fun b => hrew_done b (cfg.steps + L + 1 + L))) _root_.rfl
  rw [show L + 1 + L + 1 = 2 * L + 2 by omega,
    show cfg.steps + L + 1 + L + 1 = cfg.steps + 2 * L + 2 by omega] at hchain
  rwa [← hcfg_eq] at hchain

private theorem compileBit_scan_false {K m : ℕ} (pos : Bool) (t₁ t₂ : NNFTerm m)
    (t0 tS : Fin (K + 2)) (w : List Bool) (cfg : RandomAccessAltCfg (K + 2) BitState)
    (L u pU c target : ℕ) (htarget : target ≤ L) (hfalse : ∀ i < target, c.testBit i = false)
    (st : ℕ) :
    DetExRun (bitMachine pos t₁ t₂ t0 tS) w target
      (bitRewCfg cfg tS L u .decScan (pU : ℤ) 0 (tapeBits L c) st)
      (bitRewCfg cfg tS L u .decScan (pU : ℤ) (target : ℤ) (bitFlippedTape L c target)
        (st + target)) := by
  have hfl0 : bitFlippedTape L c 0 = tapeBits L c := by
    funext z; simp only [bitFlippedTape, show ¬ (0 ≤ z ∧ z < (0 : ℕ)) by omega, ↓reduceIte]
  rw [← hfl0]
  have h := DetExRun.iterate (bitMachine pos t₁ t₂ t0 tS) w 1
    (fun j => bitRewCfg cfg tS L u .decScan (pU : ℤ) (j : ℤ) (bitFlippedTape L c j) (st + j)) target
    (fun _ _ => _root_.rfl)
    (fun j hj => DetExRun.single _ w _root_.rfl (fun b => by
      have hjL : j < L := lt_of_lt_of_le hj htarget
      unfold RandomAccessAltMachine.next
      have hcur : bitFlippedTape L c j (j : ℤ) = some false := by
        simp only [bitFlippedTape, lt_irrefl, and_false, ↓reduceIte, tapeBits_at hjL, hfalse j hj]
      simp only [bitRewCfg, ↓reduceIte, hcur, SignType.coe_zero, add_zero, Function.update_eq_self]
      congr 1
      · funext t z; by_cases ht : t = tS
        · subst ht; simp only [Function.update_self, ↓reduceIte]
          by_cases hzj : z = (j : ℤ)
          · subst hzj; rw [Function.update_self]; dsimp only [bitFlippedTape]
            simp only [show 0 ≤ (j : ℤ) ∧ (j : ℤ) < (j + 1 : ℕ) by omega, and_self, ↓reduceIte]
          · rw [Function.update_of_ne hzj]; dsimp only [bitFlippedTape]
            simp only [show (0 ≤ z ∧ z < (j : ℕ)) ↔ (0 ≤ z ∧ z < (j + 1 : ℕ)) by omega]
        · simp only [Function.update_of_ne ht, ht, ↓reduceIte, Function.update_eq_self]
      · funext t; split_ifs <;>
          simp only [SignType.coe_zero, SignType.coe_one, add_zero, Nat.cast_add, Nat.cast_one]))
  simpa only [Nat.one_mul, Nat.cast_zero, add_zero] using h

private theorem compileBit_flip_one {K m : ℕ} (pos : Bool) (t₁ t₂ : NNFTerm m)
    (t0 tS : Fin (K + 2)) (w : List Bool) (cfg : RandomAccessAltCfg (K + 2) BitState)
    (L u pU c : ℕ) (hc : 0 < c) (hcL : c < 2 ^ L) (b : Bool) (st : ℕ) :
    (bitMachine pos t₁ t₂ t0 tS).next w b
        (bitRewCfg cfg tS L u .decScan (pU : ℤ) (tz c : ℤ) (bitFlippedTape L c (tz c)) st) =
      bitRewCfg cfg tS L u .decBack ((pU + 1 : ℕ) : ℤ) ((tz c : ℤ) - 1) (tapeBits L (c - 1))
        (st + 1) := by
  have htzL : tz c < L := tz_lt_of_lt_two_pow hc hcL
  unfold RandomAccessAltMachine.next
  have hcur : bitFlippedTape L c (tz c) (tz c : ℤ) = some true := by
    simp only [bitFlippedTape, lt_irrefl, and_false, ↓reduceIte, tapeBits_at htzL,
      tz_testBit_self hc]
  simp only [bitRewCfg, ↓reduceIte, hcur, SignType.coe_one,
    Function.update_eq_self, Nat.cast_add, Nat.cast_one]
  congr 1
  · funext t z; by_cases ht : t = tS
    · subst ht; simp only [Function.update_self, ↓reduceIte]
      by_cases hzt : z = (tz c : ℤ)
      · subst hzt; rw [Function.update_self, tapeBits_at htzL, pred_testBit_eq hc]
        simp only [lt_irrefl, ↓reduceIte]
      · rw [Function.update_of_ne hzt]
        by_cases hz : 0 ≤ z ∧ z < (L : ℕ)
        · simp only [bitFlippedTape, tapeBits, hz, and_self, ↓reduceIte, pred_testBit_eq hc]
          have hne : z.toNat ≠ tz c := by omega
          have hlt_iff : z < (tz c : ℤ) ↔ z.toNat < tz c := by omega
          simp only [true_and, hlt_iff, hne, ↓reduceIte]; split_ifs <;> rfl
        · simp only [bitFlippedTape, tapeBits_none hz,
            show ¬ (0 ≤ z ∧ z < (tz c : ℕ)) by omega, ↓reduceIte]
    · simp only [Function.update_of_ne ht, ht, ↓reduceIte, Function.update_eq_self]
  · funext t; split_ifs <;>
      simp only [SignType.coe_zero, SignType.coe_neg_one, add_zero, sub_eq_add_neg]

private theorem compileBit_decLoop {K m : ℕ} (pos : Bool) (t₁ t₂ : NNFTerm m)
    (t0 tS : Fin (K + 2)) (w : List Bool) (cfg : RandomAccessAltCfg (K + 2) BitState)
    (L u v : ℕ) (hv_lt : v < 2 ^ L) (k : ℕ) (hkL : k < L) (hkv : k ≤ v) (st : ℕ) :
    DetExRun (bitMachine pos t₁ t₂ t0 tS) w (∑ t ∈ Finset.range k, (2 * tz (v - t) + 2))
      (bitRewCfg cfg tS L u .decScan 0 0 (tapeBits L v) st)
      (bitRewCfg cfg tS L u .decScan (k : ℤ) 0 (tapeBits L (v - k))
        (st + ∑ t ∈ Finset.range k, (2 * tz (v - t) + 2))) := by
  let M := bitMachine pos t₁ t₂ t0 tS
  have hback_run (pU : ℕ) (hpU : pU < L) (c' r : ℕ) (hrL : r ≤ L) (st' : ℕ) :
      DetExRun M w r (bitRewCfg cfg tS L u .decBack (pU : ℤ) ((r : ℤ) - 1) (tapeBits L c') st')
        (bitRewCfg cfg tS L u .decBack (pU : ℤ) (-1) (tapeBits L c') (st' + r)) := by
    have h := DetExRun.iterate_down M w 1
      (fun k' => bitRewCfg cfg tS L u .decBack (pU : ℤ) ((k' : ℤ) - 1) (tapeBits L c')
        (st' + (r - k'))) r (fun _ _ => _root_.rfl)
      (fun k' hk' => DetExRun.single M w _root_.rfl (fun b => by
        rw [show ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) by push_cast; omega]
        unfold RandomAccessAltMachine.next
        have his : tapeBits L u (pU : ℤ) = some (u.testBit pU) := tapeBits_at hpU
        have hws : tapeBits L c' (k' : ℤ) = some (c'.testBit k') := tapeBits_at (by omega)
        simp only [M, bitRewCfg, ↓reduceIte]; rw [his, hws]
        simp only [← his, SignType.coe_zero, add_zero, Function.update_eq_self]
        congr 1
        · funext t; split_ifs <;>
            simp only [SignType.coe_zero, SignType.coe_neg_one, add_zero, sub_eq_add_neg]
        · omega))
    simpa only [Nat.one_mul, Nat.sub_self, add_zero, Nat.cast_zero, zero_sub, Nat.sub_zero] using h
  have hback_done (pU : ℕ) (hpU : pU < L) (c' : ℕ) (b : Bool) (st' : ℕ) :
      M.next w b (bitRewCfg cfg tS L u .decBack (pU : ℤ) (-1) (tapeBits L c') st') =
        bitRewCfg cfg tS L u .decScan (pU : ℤ) 0 (tapeBits L c') (st' + 1) := by
    unfold RandomAccessAltMachine.next
    have his : tapeBits L u (pU : ℤ) = some (u.testBit pU) := tapeBits_at hpU
    have hws : tapeBits L c' (-1 : ℤ) = none := tapeBits_none (by omega)
    simp only [M, bitRewCfg, ↓reduceIte]; rw [his, hws]
    simp only [← his, Function.update_eq_self]
    congr 1; funext t; split_ifs <;>
      simp only [SignType.coe_zero, SignType.coe_one, add_zero, neg_add_cancel]
  have h := DetExRun.iterate_sum M w (fun t => 2 * tz (v - t) + 2)
    (fun t => bitRewCfg cfg tS L u .decScan (t : ℤ) 0 (tapeBits L (v - t))
      (st + ∑ s ∈ Finset.range t, (2 * tz (v - s) + 2))) k (fun _ _ => _root_.rfl)
    (fun t ht => by
      set c := v - t
      have hc : 0 < c := by omega
      have hcL : c < 2 ^ L := lt_of_le_of_lt (Nat.sub_le _ _) hv_lt
      have htzL : tz c < L := tz_lt_of_lt_two_pow hc hcL
      set st' := st + ∑ s ∈ Finset.range t, (2 * tz (v - s) + 2)
      have hchain := ((compileBit_scan_false pos t₁ t₂ t0 tS w cfg L u t c (tz c) htzL.le
        (fun _ hi => tz_testBit_lt hc hi) st').trans
        (DetExRun.single M w _root_.rfl
          (fun b => compileBit_flip_one pos t₁ t₂ t0 tS w cfg L u t c hc hcL b (st' + tz c)))
        _root_.rfl).trans
        (hback_run (t + 1) (by omega) (c - 1) (tz c) htzL.le (st' + tz c + 1)) _root_.rfl |>.trans
        (DetExRun.single M w _root_.rfl (fun b => hback_done (t + 1) (by omega) (c - 1) b
          (st' + tz c + 1 + tz c))) _root_.rfl
      simpa only [show tz c + 1 + tz c + 1 = 2 * tz (v - t) + 2 by dsimp only [c]; omega,
        show c - 1 = v - (t + 1) by dsimp only [c]; omega, Nat.cast_add, Nat.cast_one,
        Finset.sum_range_succ,
        show st' + tz c + 1 + tz c + 1 =
          st + (∑ s ∈ Finset.range t, (2 * tz (v - s) + 2) + (2 * tz (v - t) + 2)) by
          dsimp only [st', c]; omega] using hchain)
  simpa only [Nat.cast_zero, Nat.sub_zero, Finset.range_zero, Finset.sum_empty, add_zero] using h

private theorem compileBit_spec {K m : ℕ} (hm : m ≤ K) (pos : Bool) (t₁ t₂ : NNFTerm m) :
    CompiledNNFSpec (bitMachine (K := K) pos t₁ t₂ ⟨0, by omega⟩ ⟨K + 1, by omega⟩) 9 6 0
      (.lit pos (.bit t₁ t₂)) := by
  intro w hw env cfg L hst hvalid
  let t0 : Fin (K + 2) := ⟨0, by omega⟩
  let tS : Fin (K + 2) := ⟨K + 1, by omega⟩
  set M := bitMachine (K := K) pos t₁ t₂ t0 tS
  set u := t₁.eval env; set v := t₂.eval env
  have hLpos : 1 ≤ L := Nat.size_pos.mpr (by omega)
  have hn_lt : w.length - 1 < 2 ^ L := Nat.lt_size_self (w.length - 1)
  have hu_lt : u < 2 ^ L := lt_of_le_of_lt (Nat.le_sub_one_of_lt (t₁.eval_lt hw env)) hn_lt
  have hv_lt : v < 2 ^ L := lt_of_le_of_lt (Nat.le_sub_one_of_lt (t₂.eval_lt hw env)) hn_lt
  have hpre := compileBit_prefix_run hm pos t₁ t₂ hw hst hvalid
  by_cases hvL : v < L
  · set decSteps := ∑ t ∈ Finset.range v, (2 * tz (v - t) + 2)
    have hdec_le : decSteps ≤ 4 * L + 2 * v := by
      have hsum : decSteps = 2 * (∑ t ∈ Finset.range v, tz (v - t)) + 2 * v := by
        simp only [decSteps, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, smul_eq_mul, Nat.mul_comm v 2]
      have htz := sum_tz_le hv_lt le_rfl; omega
    have hTle : (2 * L + 2) + decSteps + L + 1 ≤ 9 * L + 6 := by omega
    let stEnd := cfg.steps + 2 * L + 2 + decSteps + L
    let endCfg : RandomAccessAltCfg (K + 2) BitState :=
      { (bitRewCfg cfg tS L u .decScan (v : ℤ) (L : ℤ) (bitFlippedTape L 0 L) stEnd) with
        state := if (u.testBit v == pos) then .acc else .rej, steps := stEnd + 1 }
    have hfinal (b : Bool) : M.next w b
        (bitRewCfg cfg tS L u .decScan (v : ℤ) (L : ℤ) (bitFlippedTape L 0 L) stEnd) = endCfg := by
      have hfinal_none : bitFlippedTape L 0 L (L : ℤ) = none := by
        simp only [bitFlippedTape, lt_irrefl, and_false, ↓reduceIte]
        exact tapeBits_none (by omega)
      have hfinal_u : tapeBits L u (v : ℤ) = some (u.testBit v) := tapeBits_at hvL
      have hbeq : (some (u.testBit v) == some true) = u.testBit v := by
        cases u.testBit v <;> decide
      exact stayAction_next M w b _ _ (Or.inl _root_.rfl)
        (by simp only [M, bitRewCfg, ↓reduceIte, hfinal_none, hfinal_u, hbeq])
    have hrun : DetExRun M w ((2 * L + 2) + decSteps + L + 1) cfg endCfg := by
      have hdec := compileBit_decLoop pos t₁ t₂ t0 tS w cfg L u v hv_lt v hvL le_rfl
        (cfg.steps + 2 * L + 2)
      rw [Nat.sub_self] at hdec
      have hscan := compileBit_scan_false pos t₁ t₂ t0 tS w cfg L u v 0 L le_rfl
        (fun _ _ => Nat.zero_testBit _) (cfg.steps + 2 * L + 2 + decSteps)
      exact ((hpre.trans hdec _root_.rfl).trans hscan _root_.rfl).trans
        (DetExRun.single M w _root_.rfl hfinal) _root_.rfl
    exact halted_detPrefix_spec M w (u.testBit v == pos) hTle hrun
      (by dsimp only [endCfg]; cases (u.testBit v == pos) <;> rfl)
  · have hbit_false : u.testBit v = false :=
      Nat.testBit_lt_two_pow (hu_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    have hres_eq : (u.testBit v == pos) = !pos := by rw [hbit_false]; cases pos <;> decide
    set decSteps := ∑ t ∈ Finset.range (L - 1), (2 * tz (v - t) + 2)
    set lastC := v - (L - 1)
    have hlastC_pos : 0 < lastC := by omega
    have hlastC_lt : lastC < 2 ^ L := lt_of_le_of_lt (Nat.sub_le _ _) hv_lt
    have htz_last : tz lastC < L := tz_lt_of_lt_two_pow hlastC_pos hlastC_lt
    have hdec_le : decSteps + tz lastC ≤ 7 * L := by
      have hsum : decSteps = 2 * (∑ t ∈ Finset.range (L - 1), tz (v - t)) + 2 * (L - 1) := by
        simp only [decSteps, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, smul_eq_mul, Nat.mul_comm (L - 1) 2]
      have htz := sum_tz_le hv_lt (by omega : L - 1 ≤ v); omega
    have hTle : (2 * L + 2) + decSteps + tz lastC + 2 ≤ 9 * L + 6 := by omega
    let stBack := cfg.steps + 2 * L + 2 + decSteps + tz lastC + 1
    let backCfg := bitRewCfg cfg tS L u .decBack (L : ℤ) ((tz lastC : ℤ) - 1)
      (tapeBits L (lastC - 1)) stBack
    let endCfg : RandomAccessAltCfg (K + 2) BitState :=
      { backCfg with state := if !pos then .acc else .rej, steps := stBack + 1 }
    have hflip_last (b : Bool) : M.next w b (bitRewCfg cfg tS L u .decScan ((L - 1 : ℕ) : ℤ)
        (tz lastC : ℤ) (bitFlippedTape L lastC (tz lastC))
        (cfg.steps + 2 * L + 2 + decSteps + tz lastC)) = backCfg := by
      simpa only [backCfg, stBack, show L - 1 + 1 = L by omega] using
        compileBit_flip_one pos t₁ t₂ t0 tS w cfg L u (L - 1) lastC hlastC_pos hlastC_lt b _
    have hfinal (b : Bool) : M.next w b backCfg = endCfg :=
      stayAction_next M w b backCfg _ (Or.inl _root_.rfl)
        (by simp only [M, backCfg, bitRewCfg,
          tapeBits_none (by omega : ¬ (0 ≤ (L : ℤ) ∧ (L : ℤ) < L))])
    have hrun : DetExRun M w ((2 * L + 2) + decSteps + tz lastC + 2) cfg endCfg := by
      have hdec := compileBit_decLoop pos t₁ t₂ t0 tS w cfg L u v hv_lt (L - 1) (by omega)
        (by omega) (cfg.steps + 2 * L + 2)
      have hscan := compileBit_scan_false pos t₁ t₂ t0 tS w cfg L u (L - 1) lastC (tz lastC)
        htz_last.le (fun _ hi => tz_testBit_lt hlastC_pos hi) (cfg.steps + 2 * L + 2 + decSteps)
      rw [show (2 * L + 2) + decSteps + tz lastC + 2 =
        (2 * L + 2) + decSteps + tz lastC + 1 + 1 by omega]
      exact (((hpre.trans hdec _root_.rfl).trans hscan _root_.rfl).trans
        (DetExRun.single M w _root_.rfl hflip_last) _root_.rfl).trans
        (DetExRun.single M w _root_.rfl hfinal) _root_.rfl
    exact halted_detPrefix_spec M w (u.testBit v == pos) hTle hrun
      (by dsimp only [endCfg]; rw [hres_eq]; cases !pos <;> rfl)

private def compileBit {K m : ℕ} (hm : m ≤ K) (pos : Bool) (t₁ t₂ : NNFTerm m) :
    CompiledNNF K m (.lit pos (.bit t₁ t₂)) where
  State := BitState
  fin := inferInstance
  M := bitMachine pos t₁ t₂ ⟨0, by omega⟩ ⟨K + 1, by omega⟩
  cL := 9
  c0 := 6
  alt := 0
  spec := compileBit_spec hm pos t₁ t₂

/-- Compositional compiler from any `NNF m` formula with `ψ.maxVars ≤ K` into a
`RandomAccessAltMachine (K + 2)`. -/
private def compileNNF {K : ℕ} : {m : ℕ} → (ψ : NNF m) → ψ.maxVars ≤ K → CompiledNNF K m ψ
  | _, .lit pos .falsum, _ => compileFalsum pos
  | _, .lit pos (.eq t₁ t₂), _ => compileCmp pos .eq t₁ t₂
  | _, .lit pos (.lt t₁ t₂), _ => compileCmp pos .lt t₁ t₂
  | _, .lit pos (.le t₁ t₂), _ => compileCmp pos .le t₁ t₂
  | _, .lit pos (.letter b t), _ => compileLetter pos b t
  | _, .lit pos (.bit t₁ t₂), h => compileBit h pos t₁ t₂
  | _, .and ψ₁ ψ₂, h =>
    compileBin true (compileNNF ψ₁ (le_trans (le_max_left _ _) h))
      (compileNNF ψ₂ (le_trans (le_max_right _ _) h))
  | _, .or ψ₁ ψ₂, h =>
    compileBin false (compileNNF ψ₁ (le_trans (le_max_left _ _) h))
      (compileNNF ψ₂ (le_trans (le_max_right _ _) h))
  | _, .ex ψ, h =>
    compileQuant false (lt_of_lt_of_le (Nat.lt_of_succ_le ψ.le_maxVars) h) (compileNNF ψ h)
  | _, .all ψ, h =>
    compileQuant true (lt_of_lt_of_le (Nat.lt_of_succ_le ψ.le_maxVars) h) (compileNNF ψ h)

/-! #### `findMax` prefix machine (`n < 2` finite dispatch + `O(log n)` binary search for `n - 1`)
-/

private inductive FindMaxState where
  | checkZero
  | checkOne (b : Bool)
  | dblWrite
  | dblCheck
  | bsInit
  | bsSet
  | bsTest
  | copyOut
  | eraseBack
  | acc
  | rej
  deriving DecidableEq

private instance : Finite FindMaxState :=
  Finite.of_equiv (Bool ⊕ Fin 10)
    { toFun
        | .inl b => .checkOne b
        | .inr 0 => .checkZero
        | .inr 1 => .dblWrite
        | .inr 2 => .dblCheck
        | .inr 3 => .bsInit
        | .inr 4 => .bsSet
        | .inr 5 => .bsTest
        | .inr 6 => .copyOut
        | .inr 7 => .eraseBack
        | .inr 8 => .acc
        | .inr 9 => .rej
      invFun
        | .checkOne b => .inl b
        | .checkZero => .inr 0
        | .dblWrite => .inr 1
        | .dblCheck => .inr 2
        | .bsInit => .inr 3
        | .bsSet => .inr 4
        | .bsTest => .inr 5
        | .copyOut => .inr 6
        | .eraseBack => .inr 7
        | .acc => .inr 8
        | .rej => .inr 9
      left_inv := by
        rintro (b | i)
        · rfl
        · fin_cases i <;> rfl
      right_inv := by rintro (_ | b | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl }

/-- Top-level `RandomAccessAltMachine` deciding `A` for any `FO(≤, BIT)` sentence `φ` and
finite-length bits `(b0, b10, b11)` for lengths `0` and `1`. -/
private def foSentenceMachine {K : ℕ} {ψ : NNF 0} (b0 b10 b11 : Bool) (C : CompiledNNF K 0 ψ) :
    RandomAccessAltMachine (K + 2) (FindMaxState ⊕ C.State) :=
  let t0 : Fin (K + 2) := ⟨0, by omega⟩
  { q₀ := .inl .checkZero
    kind
      | .inl .acc => .accept
      | .inl .rej => .reject
      | .inl _ => .existential
      | .inr q => C.M.kind q
    tr q ib is ws b := match q with
      | .inl .checkZero =>
        match ib with
        | none => stayAction (if b0 then .inl .acc else .inl .rej) is ws
        | some bFirst =>
          { nextState := .inl (.checkOne bFirst)
            indexWrite := some true
            indexDir := 0
            workWrite := ws
            workDir := fun _ => 0 }
      | .inl (.checkOne bFirst) =>
        match ib with
        | none => stayAction (if (if bFirst then b11 else b10) then .inl .acc else .inl .rej) is ws
        | some _ =>
          { nextState := .inl .dblWrite
            indexWrite := some false
            indexDir := 1
            workWrite := ws
            workDir := fun _ => 0 }
      | .inl .dblWrite =>
        { nextState := .inl .dblCheck
          indexWrite := some true
          indexDir := 0
          workWrite := ws
          workDir := fun _ => 0 }
      | .inl .dblCheck =>
        match ib with
        | some _ =>
          { nextState := .inl .dblWrite
            indexWrite := some false
            indexDir := 1
            workWrite := ws
            workDir := fun _ => 0 }
        | none =>
          { nextState := .inl .bsInit
            indexWrite := none
            indexDir := -1
            workWrite := ws
            workDir := fun _ => 0 }
      | .inl .bsInit =>
        { nextState := .inl .bsSet
          indexWrite := some true
          indexDir := -1
          workWrite := ws
          workDir := fun _ => 0 }
      | .inl .bsSet =>
        match is with
        | some _ =>
          { nextState := .inl .bsTest
            indexWrite := some true
            indexDir := 0
            workWrite := ws
            workDir := fun _ => 0 }
        | none =>
          { nextState := .inl .copyOut
            indexWrite := is
            indexDir := 1
            workWrite := ws
            workDir := fun _ => 0 }
      | .inl .bsTest =>
        { nextState := .inl .bsSet
          indexWrite := some ib.isSome
          indexDir := -1
          workWrite := ws
          workDir := fun _ => 0 }
      | .inl .copyOut =>
        match is with
        | some bit =>
          { nextState := .inl .copyOut
            indexWrite := some bit
            indexDir := 1
            workWrite := Function.update ws t0 (some bit)
            workDir := fun j => if j = t0 then 1 else 0 }
        | none =>
          { nextState := .inl .eraseBack
            indexWrite := none
            indexDir := -1
            workWrite := ws
            workDir := fun j => if j = t0 then -1 else 0 }
      | .inl .eraseBack =>
        match ws t0 with
        | some _ =>
          { nextState := .inl .eraseBack
            indexWrite := none
            indexDir := -1
            workWrite := ws
            workDir := fun j => if j = t0 then -1 else 0 }
        | none =>
          { nextState := .inr C.M.q₀
            indexWrite := none
            indexDir := 1
            workWrite := ws
            workDir := fun j => if j = t0 then 1 else 0 }
      | .inl .acc => stayAction (.inl .acc) is ws
      | .inl .rej => stayAction (.inl .rej) is ws
      | .inr q' =>
        let a := C.M.tr q' ib is ws b
        { nextState := .inr a.nextState, indexWrite := a.indexWrite,
          indexDir := a.indexDir, workWrite := a.workWrite, workDir := a.workDir } }

/-- Configuration of `foSentenceMachine` during the `FindMaxState` deterministic prefix. -/
private def fmCfg {K : ℕ} {State : Type} (q : FindMaxState) (idxT : ℤ → Option Bool) (pI : ℤ)
    (w0T : ℤ → Option Bool) (p0 : ℤ) (st : ℕ) :
    RandomAccessAltCfg (K + 2) (FindMaxState ⊕ State) where
  state := .inl q
  indexTape := idxT
  indexPos := pI
  workTapes j := if j = ⟨0, by omega⟩ then w0T else fun _ => none
  workTapePos j := if j = ⟨0, by omega⟩ then p0 else 0
  steps := st

/-- Binary-search prefix value `⌊(n - 1) / 2^p⌋ * 2^p` maintained by `foSentenceMachine`. -/
private def bsVal (n p : ℕ) : ℕ := ((n - 1) / 2 ^ p) * 2 ^ p

private theorem bsVal_bit (n p j : ℕ) :
    (bsVal n p).testBit j = if p ≤ j then (n - 1).testBit j else false := by
  dsimp only [bsVal]
  rw [Nat.testBit_mul_two_pow]
  by_cases hpj : p ≤ j
  · simp only [hpj, decide_true, Bool.true_and, Nat.testBit_div_two_pow,
      Nat.sub_add_cancel hpj, ↓reduceIte]
  · simp only [hpj, decide_false, Bool.false_and, ↓reduceIte]

/-- Phase 1 of the `FindMaxState` prefix of `foSentenceMachine` on inputs `w` of length `≥ 2`:
checks indices `0, 1`, doubles `2^j` up to `L = Nat.size (w.length - 1)`, and initializes
the binary search with `2^(L - 1)`. -/
private theorem foSentenceMachine_doubling {K : ℕ} {ψ : NNF 0} (b0 b10 b11 : Bool)
    (C : CompiledNNF K 0 ψ) {bFirst bSecond : Bool} {w'' : List Bool} :
    let w := bFirst :: bSecond :: w''
    let M := foSentenceMachine b0 b10 b11 C
    let L := Nat.size (w.length - 1)
    DetExRun M w (2 + 2 * (L - 1) + 3) M.initCfg
      (fmCfg (K := K) (State := C.State) .bsSet (tapeBits L (bsVal w.length (L - 1)))
        ((L - 1 : ℕ) - 1 : ℤ) (fun _ => none) 0 (2 + 2 * (L - 1) + 3)) := by
  intro w M L
  have hw : 2 ≤ w.length := Nat.le_add_left 2 w''.length
  have hLpos : 1 ≤ L := Nat.size_pos.mpr (by omega)
  have hpow_hi : w.length - 1 < 2 ^ L := Nat.lt_size_self (w.length - 1)
  have hpow_lo : 2 ^ (L - 1) ≤ w.length - 1 :=
    Nat.not_lt.mp fun hlt => Nat.not_lt.mpr (Nat.size_le.mpr hlt) (Nat.sub_lt hLpos Nat.zero_lt_one)
  have hupd_pow2 (j : ℕ) :
      Function.update (tapeBits j 0) (j : ℤ) (some true) = tapeBits (j + 1) (2 ^ j) := by
    rw [tapeBits_eq_of_mod_eq (v := 2 ^ j) (by simp only [Nat.zero_mod, Nat.mod_self]),
      ← (by simp only [Nat.testBit_two_pow, decide_true] : (2 ^ j).testBit j = true),
      tapeBits_update_bit]
  have hclear_pow2 (j : ℕ) :
      Function.update (tapeBits (j + 1) (2 ^ j)) (j : ℤ) (some false) = tapeBits (j + 1) 0 :=
    tapeBits_update_cell (Nat.lt_succ_self j) (Nat.zero_testBit _) fun i _ hne => by
      simp only [Nat.zero_testBit, Nat.testBit_two_pow, decide_eq_false hne.symm]
  have hdbl_addr (j st : ℕ) (hj : j ≤ st) (q : FindMaxState) :
      (fmCfg (K := K) (State := C.State) q (tapeBits (j + 1) (2 ^ j)) (j : ℤ)
        (fun _ => none) 0 (st + 1)).indexAddr = 2 ^ j :=
    lsbValue_readIndexBits_tapeBits (Nat.lt_succ_of_le (Nat.succ_le_succ hj))
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self j))
  have h01 (b : Bool) : M.next w b M.initCfg =
      fmCfg (.checkOne bFirst) (tapeBits 1 1) 0 (fun _ => none) 0 1 := by
    unfold RandomAccessAltMachine.next
    rw [show w[M.initCfg.indexAddr]? = some bFirst from rfl]
    simp only [M, foSentenceMachine, RandomAccessAltMachine.initCfg, fmCfg, SignType.coe_zero,
      add_zero, Function.update_eq_self]
    congr 1
    · simpa only [tapeBits_zero, pow_zero, Nat.zero_add, Nat.cast_zero] using hupd_pow2 0
    · exact funext fun _ => by split_ifs <;> rfl
    · exact funext fun _ => by split_ifs <;> rfl
  have h12 (b : Bool) :
      M.next w b (fmCfg (.checkOne bFirst) (tapeBits 1 1) 0 (fun _ => none) 0 1) =
        fmCfg .dblWrite (tapeBits 1 0) 1 (fun _ => none) 0 2 := by
    unfold RandomAccessAltMachine.next
    rw [show (fmCfg (K := K) (State := C.State) (.checkOne bFirst) (tapeBits 1 1) 0
        (fun _ => none) 0 1).indexAddr = 1 by
      simpa only [Nat.zero_add, pow_zero, Nat.cast_zero] using hdbl_addr 0 0 le_rfl _]
    simp only [w, List.getElem?_cons_succ, List.getElem?_cons_zero, M, foSentenceMachine, fmCfg,
      SignType.coe_zero, SignType.coe_one, add_zero, Function.update_eq_self]
    exact congrArg (fmCfg .dblWrite · 1 (fun _ => none) 0 2) (hclear_pow2 0)
  have hdbl_write (j st : ℕ) (b : Bool) :
      M.next w b (fmCfg .dblWrite (tapeBits j 0) (j : ℤ) (fun _ => none) 0 st) =
        fmCfg .dblCheck (tapeBits (j + 1) (2 ^ j)) (j : ℤ) (fun _ => none) 0 (st + 1) := by
    unfold RandomAccessAltMachine.next
    simp only [M, foSentenceMachine, fmCfg, SignType.coe_zero, add_zero, Function.update_eq_self]
    exact congrArg (fmCfg .dblCheck · (j : ℤ) (fun _ => none) 0 (st + 1)) (hupd_pow2 j)
  have hdbl_run : DetExRun M w (2 * (L - 1))
      (fmCfg .dblWrite (tapeBits 1 0) 1 (fun _ => none) 0 2)
      (fmCfg .dblWrite (tapeBits L 0) (L : ℤ) (fun _ => none) 0 (2 + 2 * (L - 1))) := by
    have h := DetExRun.iterate M w 2
      (fun r => fmCfg .dblWrite (tapeBits (1 + r) 0) ((1 + r : ℕ) : ℤ) (fun _ => none) 0
        (2 + 2 * r)) (L - 1) (fun _ _ => rfl) fun r hr =>
        (DetExRun.single M w rfl (hdbl_write (1 + r) (2 + 2 * r))).trans
          (DetExRun.single M w rfl fun b₂ => by
            unfold RandomAccessAltMachine.next
            have hlt : 2 ^ (1 + r) < w.length :=
              lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : 1 + r ≤ L - 1))
                (by omega)
            rw [hdbl_addr (1 + r) (2 + 2 * r) (by omega), List.getElem?_eq_getElem hlt]
            simp only [M, foSentenceMachine, fmCfg, SignType.coe_zero, SignType.coe_one,
              add_zero, Function.update_eq_self]
            congr 1
            exact hclear_pow2 (1 + r)) rfl
    simpa only [Nat.add_zero, Nat.cast_one, mul_zero, show 1 + (L - 1) = L by omega] using h
  have h2 (b₂ : Bool) : M.next w b₂ (fmCfg .dblCheck (tapeBits (L + 1) (2 ^ L)) (L : ℤ)
      (fun _ => none) 0 (2 + 2 * (L - 1) + 1)) =
      fmCfg .bsInit (tapeBits L 0) ((L - 1 : ℕ) : ℤ) (fun _ => none) 0 (2 + 2 * (L - 1) + 2) := by
    unfold RandomAccessAltMachine.next
    rw [hdbl_addr L (2 + 2 * (L - 1)) (by omega), List.getElem?_eq_none (by omega)]
    simp only [M, foSentenceMachine, fmCfg, SignType.coe_zero, SignType.coe_neg_one,
      add_zero, Function.update_eq_self]
    congr 1
    · rw [tapeBits_update_none]
      exact tapeBits_eq_of_mod_eq (by simp only [Nat.mod_self, Nat.zero_mod])
    · omega
  have h3 (b₃ : Bool) : M.next w b₃ (fmCfg .bsInit (tapeBits L 0) ((L - 1 : ℕ) : ℤ)
      (fun _ => none) 0 (2 + 2 * (L - 1) + 2)) =
      fmCfg .bsSet (tapeBits L (bsVal w.length (L - 1))) ((L - 1 : ℕ) - 1 : ℤ)
        (fun _ => none) 0 (2 + 2 * (L - 1) + 3) := by
    unfold RandomAccessAltMachine.next
    simp only [M, foSentenceMachine, fmCfg, SignType.coe_zero, SignType.coe_neg_one,
      add_zero, sub_eq_add_neg, Function.update_eq_self]
    have hdiv : (w.length - 1) / 2 ^ (L - 1) = 1 :=
      Nat.div_eq_of_lt_le (by simpa only [one_mul] using hpow_lo)
        (hpow_hi.trans_eq (by rw [← pow_succ', Nat.sub_add_cancel hLpos]))
    rw [show bsVal w.length (L - 1) = 2 ^ (L - 1) by simp only [bsVal, hdiv, one_mul] ]
    congr 1
    exact tapeBits_update_cell (by omega : L - 1 < L)
      (by simp only [Nat.testBit_two_pow, decide_true]) fun i _ hne => by
        simp only [Nat.zero_testBit, Nat.testBit_two_pow, decide_eq_false hne.symm]
  exact (show 1 + 1 + 2 * (L - 1) + 1 + 1 + 1 = 2 + 2 * (L - 1) + 3 by omega) ▸
    (((((DetExRun.single M w rfl h01).trans (DetExRun.single M w rfl h12) rfl).trans
      hdbl_run rfl).trans (DetExRun.single M w rfl (hdbl_write L (2 + 2 * (L - 1)))) rfl).trans
      (DetExRun.single M w rfl h2) rfl).trans (DetExRun.single M w rfl h3) rfl

/-- Phase 2 of the `FindMaxState` prefix of `foSentenceMachine`: binary search determining the
lower `L - 1` bits of `w.length - 1` in `2 * (L - 1)` steps. -/
private theorem foSentenceMachine_binsearch {K : ℕ} {ψ : NNF 0} (b0 b10 b11 : Bool)
    (C : CompiledNNF K 0 ψ) {w : List Bool} (hw : 2 ≤ w.length) :
    let M := foSentenceMachine b0 b10 b11 C
    let L := Nat.size (w.length - 1)
    DetExRun M w (2 * (L - 1))
      (fmCfg (K := K) (State := C.State) .bsSet (tapeBits L (bsVal w.length (L - 1)))
        ((L - 1 : ℕ) - 1 : ℤ) (fun _ => none) 0 (2 + 2 * (L - 1) + 3))
      (fmCfg (K := K) (State := C.State) .bsSet (tapeBits L (w.length - 1)) (-1)
        (fun _ => none) 0 (2 + 2 * (L - 1) + 3 + 2 * (L - 1))) := by
  intro M L
  have hpow_hi : w.length - 1 < 2 ^ L := Nat.lt_size_self (w.length - 1)
  have hbs_step (p st : ℕ) (hp : p < L) (hst : L ≤ st) :
      DetExRun M w 2
        (fmCfg .bsSet (tapeBits L (bsVal w.length (p + 1))) (p : ℤ) (fun _ => none) 0 st)
        (fmCfg .bsSet (tapeBits L (bsVal w.length p)) ((p : ℤ) - 1)
          (fun _ => none) 0 (st + 2)) := by
    let candVal : ℕ := bsVal w.length (p + 1) + 2 ^ p
    have hlow : (2 ^ p : ℕ) < 2 ^ (p + 1) :=
      Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self p)
    have hcand_lt : candVal < 2 ^ L := by
      have hdiv_lt : (w.length - 1) / 2 ^ (p + 1) < 2 ^ (L - (p + 1)) :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
          (by rwa [← pow_add, show L - (p + 1) + (p + 1) = L by omega])
      have h1' : candVal < ((w.length - 1) / 2 ^ (p + 1) + 1) * 2 ^ (p + 1) := by
        dsimp only [candVal, bsVal]
        rw [Nat.succ_mul]
        omega
      exact h1'.trans_le ((Nat.mul_le_mul_right _ hdiv_lt).trans_eq
        (by rw [← pow_add, show L - (p + 1) + (p + 1) = L by omega]))
    have hcand_bit (j : ℕ) :
        candVal.testBit j = if j = p then true else (bsVal w.length (p + 1)).testBit j := by
      dsimp only [candVal]
      conv_lhs =>
        rw [show bsVal w.length (p + 1) = 2 ^ (p + 1) * ((w.length - 1) / 2 ^ (p + 1)) from
          Nat.mul_comm _ _, Nat.testBit_two_pow_mul_add _ hlow]
      by_cases hjp : j = p
      · subst hjp
        simp only [Nat.lt_succ_self, ↓reduceIte, Nat.testBit_two_pow, decide_true]
      · simp only [hjp, ↓reduceIte, bsVal_bit]
        by_cases hj : j < p + 1
        · simp only [hj, ↓reduceIte, Nat.testBit_two_pow, decide_eq_false (Ne.symm hjp),
            show ¬ (p + 1 ≤ j) by omega]
        · simp only [hj, ↓reduceIte, show p + 1 ≤ j by omega, Nat.testBit_div_two_pow,
            Nat.sub_add_cancel (by omega : p + 1 ≤ j)]
    have h1 (b₁ : Bool) :
        M.next w b₁ (fmCfg .bsSet (tapeBits L (bsVal w.length (p + 1))) (p : ℤ)
            (fun _ => none) 0 st) =
          fmCfg .bsTest (tapeBits L candVal) (p : ℤ) (fun _ => none) 0 (st + 1) := by
      unfold RandomAccessAltMachine.next
      simp only [M, foSentenceMachine, fmCfg, tapeBits_at hp, bsVal_bit,
        ite_eq_right (by omega : ¬ p + 1 ≤ p), SignType.coe_zero, add_zero, Function.update_eq_self]
      exact congrArg (fmCfg .bsTest · (p : ℤ) (fun _ => none) 0 (st + 1))
        (tapeBits_update_cell hp (by simp only [hcand_bit, ↓reduceIte])
          (fun i _ hne => by simp only [hcand_bit, hne, ↓reduceIte]))
    have hcand_iff : candVal < w.length ↔ (w.length - 1).testBit p = true := by
      have hrem : (w.length - 1) / 2 ^ (p + 1) * 2 ^ (p + 1) +
          (w.length - 1) % 2 ^ (p + 1) = w.length - 1 := by
        simpa only [Nat.mul_comm] using Nat.div_add_mod (w.length - 1) (2 ^ (p + 1))
      have hmod := nat_mod_pow_succ_eq (w.length - 1) p
      have hm_lt : (w.length - 1) % 2 ^ p < 2 ^ p := Nat.mod_lt _ (Nat.two_pow_pos p)
      have hcv : candVal + (w.length - 1) % 2 ^ (p + 1) = (w.length - 1) + 2 ^ p := by
        dsimp only [candVal, bsVal]
        omega
      cases hbit : (w.length - 1).testBit p <;>
        simp only [hbit, Bool.false_eq_true, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul,
          add_zero] at hmod ⊢
      · rw [hmod] at hcv
        exact iff_false_intro (by omega)
      · rw [hmod] at hcv
        exact iff_true_intro (by omega)
    have hisSome : (w[candVal]?).isSome = (w.length - 1).testBit p := by
      by_cases hlt : candVal < w.length
      · rw [List.getElem?_eq_getElem hlt, Option.isSome_some, (hcand_iff.mp hlt).symm]
      · rw [List.getElem?_eq_none (by omega), Option.isSome_none,
          (Bool.eq_false_iff.mpr (mt hcand_iff.mpr hlt)).symm]
    have h2 (b₂ : Bool) :
        M.next w b₂ (fmCfg .bsTest (tapeBits L candVal) (p : ℤ) (fun _ => none) 0 (st + 1)) =
          fmCfg .bsSet (tapeBits L (bsVal w.length p)) ((p : ℤ) - 1)
            (fun _ => none) 0 (st + 2) := by
      unfold RandomAccessAltMachine.next
      have haddr : (fmCfg (K := K) (State := C.State) .bsTest (tapeBits L candVal) (p : ℤ)
          (fun _ => none) 0 (st + 1)).indexAddr = candVal :=
        lsbValue_readIndexBits_tapeBits (by dsimp only [fmCfg]; omega) hcand_lt
      rw [haddr]
      simp only [M, foSentenceMachine, fmCfg, hisSome, SignType.coe_zero,
        SignType.coe_neg_one, add_zero, Function.update_eq_self]
      congr 1
      exact tapeBits_update_cell hp (by simp only [bsVal_bit, le_rfl, ↓reduceIte])
        (fun i _ hne => by
          rw [hcand_bit, bsVal_bit, bsVal_bit]
          simp only [hne, ↓reduceIte]
          by_cases hi1 : p + 1 ≤ i <;> by_cases hi0 : p ≤ i <;>
            simp only [hi1, hi0, ↓reduceIte] <;> omega)
    exact (DetExRun.single M w rfl h1).trans (DetExRun.single M w rfl h2) rfl
  have h := DetExRun.iterate_down M w 2
    (fun k' => fmCfg .bsSet (tapeBits L (bsVal w.length k')) ((k' : ℤ) - 1) (fun _ => none) 0
      (2 + 2 * (L - 1) + 3 + 2 * ((L - 1) - k'))) (L - 1) (fun _ _ => rfl) fun k' hk' => by
      simpa only [show ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) by push_cast; omega,
        show 2 + 2 * (L - 1) + 3 + 2 * ((L - 1) - (k' + 1)) + 2 =
          2 + 2 * (L - 1) + 3 + 2 * ((L - 1) - k') by omega] using
        hbs_step k' (2 + 2 * (L - 1) + 3 + 2 * ((L - 1) - (k' + 1))) (by omega) (by omega)
  simpa only [Nat.sub_self, mul_zero, add_zero, Nat.cast_zero, zero_sub, Nat.sub_zero,
    bsVal, pow_zero, Nat.div_one, mul_one] using h

/-- Phase 3 of the `FindMaxState` prefix of `foSentenceMachine`: copies `w.length - 1` from
`indexTape` onto work tape `0`, erases `indexTape`, and hands off to the compiled formula
machine `C.M`. -/
private theorem foSentenceMachine_copy_and_erase {K : ℕ} {ψ : NNF 0} (b0 b10 b11 : Bool)
    (C : CompiledNNF K 0 ψ) {w : List Bool} (hw : 2 ≤ w.length) :
    let M := foSentenceMachine b0 b10 b11 C
    let L := Nat.size (w.length - 1)
    let st0 := 2 + 2 * (L - 1) + 3 + 2 * (L - 1)
    let rootCfg : RandomAccessAltCfg (K + 2) C.State :=
      { state := C.M.q₀
        indexTape := fun _ => none
        indexPos := 0
        workTapes := fun j => if j = ⟨0, by omega⟩ then tapeBits L (w.length - 1) else fun _ => none
        workTapePos := fun _ => 0
        steps := 6 * L + 4 }
    DetExRun M w (1 + L + 1 + L + 1)
      (fmCfg (K := K) (State := C.State) .bsSet (tapeBits L (w.length - 1)) (-1)
        (fun _ => none) 0 st0)
      (mapCfgState Sum.inr rootCfg) := by
  intro M L st0 rootCfg
  have hLpos : 1 ≤ L := Nat.size_pos.mpr (by omega)
  let t0 : Fin (K + 2) := ⟨0, by omega⟩
  have ht0_def : (⟨0, by omega⟩ : Fin (K + 2)) = t0 := rfl
  have hbs_to_copy (b : Bool) :
      M.next w b (fmCfg .bsSet (tapeBits L (w.length - 1)) (-1) (fun _ => none) 0 st0) =
        fmCfg .copyOut (tapeBits L (w.length - 1)) 0 (tapeBits 0 (w.length - 1)) 0 (st0 + 1) := by
    unfold RandomAccessAltMachine.next
    have his : tapeBits L (w.length - 1) (-1 : ℤ) = none := tapeBits_none (by omega)
    have hupd : Function.update (tapeBits L (w.length - 1)) (-1 : ℤ) none =
        tapeBits L (w.length - 1) := by rw [← his, Function.update_eq_self]
    simp only [M, foSentenceMachine, fmCfg, his, hupd, SignType.coe_zero, SignType.coe_one,
      add_zero, neg_add_cancel, Function.update_eq_self]
    congr 1
    funext j
    split_ifs <;> simp only [tapeBits_zero]
  have hcopyOut_run : DetExRun M w L
      (fmCfg .copyOut (tapeBits L (w.length - 1)) 0 (tapeBits 0 (w.length - 1)) 0 (st0 + 1))
      (fmCfg .copyOut (tapeBits L (w.length - 1)) (L : ℤ) (tapeBits L (w.length - 1)) (L : ℤ)
        (st0 + 1 + L)) := by
    have h := DetExRun.iterate M w 1
      (fun i => fmCfg .copyOut (tapeBits L (w.length - 1)) (i : ℤ) (tapeBits i (w.length - 1))
        (i : ℤ) (st0 + 1 + i)) L
      (fun _ _ => rfl) fun i hi => DetExRun.single M w rfl fun b => by
        unfold RandomAccessAltMachine.next
        have his : tapeBits L (w.length - 1) (i : ℤ) = some ((w.length - 1).testBit i) :=
          tapeBits_at hi
        have hupd : Function.update (tapeBits L (w.length - 1)) (i : ℤ)
            (some ((w.length - 1).testBit i)) = tapeBits L (w.length - 1) := by
          rw [← his, Function.update_eq_self]
        simp only [M, foSentenceMachine, fmCfg, ht0_def, his, hupd, SignType.coe_one,
          Nat.cast_add, Nat.cast_one]
        congr 1
        · funext j
          by_cases hj : j = t0
          · subst hj
            simpa only [Function.update_self, ↓reduceIte] using tapeBits_update_bit
          · simp only [Function.update_of_ne hj, hj, ↓reduceIte, Function.update_eq_self]
        · funext j
          split_ifs <;> simp only [SignType.coe_zero, SignType.coe_one, add_zero]
    simpa only [Nat.one_mul, Nat.cast_zero, add_zero] using h
  have hcopy_to_erase (b : Bool) :
      M.next w b (fmCfg .copyOut (tapeBits L (w.length - 1)) (L : ℤ)
          (tapeBits L (w.length - 1)) (L : ℤ) (st0 + 1 + L)) =
        fmCfg .eraseBack (tapeBits L (w.length - 1)) ((L : ℤ) - 1)
          (tapeBits L (w.length - 1)) ((L : ℤ) - 1) (st0 + 1 + L + 1) := by
    unfold RandomAccessAltMachine.next
    have his : tapeBits L (w.length - 1) (L : ℤ) = none := tapeBits_none (by omega)
    have hupd : Function.update (tapeBits L (w.length - 1)) (L : ℤ) none =
        tapeBits L (w.length - 1) := by rw [← his, Function.update_eq_self]
    simp only [M, foSentenceMachine, fmCfg, ht0_def, his, hupd, SignType.coe_neg_one,
      sub_eq_add_neg, Function.update_eq_self]
    congr 1
    funext j
    split_ifs <;> simp only [SignType.coe_zero, SignType.coe_neg_one, add_zero]
  have herase_run : DetExRun M w L
      (fmCfg .eraseBack (tapeBits L (w.length - 1)) ((L : ℤ) - 1)
        (tapeBits L (w.length - 1)) ((L : ℤ) - 1) (st0 + 1 + L + 1))
      (fmCfg .eraseBack (tapeBits 0 (w.length - 1)) (-1)
        (tapeBits L (w.length - 1)) (-1) (st0 + 1 + L + 1 + L)) := by
    have h := DetExRun.iterate_down M w 1
      (fun k' => fmCfg .eraseBack (tapeBits k' (w.length - 1)) ((k' : ℤ) - 1)
        (tapeBits L (w.length - 1)) ((k' : ℤ) - 1) (st0 + 1 + L + 1 + (L - k'))) L
      (fun _ _ => rfl) fun k' hk' => DetExRun.single M w rfl fun b => by
        rw [show ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) by rw [Nat.cast_add, Nat.cast_one]; omega]
        unfold RandomAccessAltMachine.next
        simp only [M, foSentenceMachine, fmCfg, ht0_def, ↓reduceIte, tapeBits_at hk',
          SignType.coe_neg_one, Function.update_eq_self]
        congr 1
        · exact tapeBits_update_none
        · funext j
          split_ifs <;>
            simp only [SignType.coe_zero, SignType.coe_neg_one, add_zero, sub_eq_add_neg]
        · omega
    simpa only [Nat.one_mul, Nat.sub_self, add_zero, Nat.cast_zero, zero_sub, Nat.sub_zero] using h
  have herase_done (b : Bool) :
      M.next w b (fmCfg .eraseBack (tapeBits 0 (w.length - 1)) (-1)
          (tapeBits L (w.length - 1)) (-1) (st0 + 1 + L + 1 + L)) =
        mapCfgState Sum.inr rootCfg := by
    unfold RandomAccessAltMachine.next
    simp only [M, foSentenceMachine, fmCfg, ht0_def, ↓reduceIte,
      tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < L)), mapCfgState, rootCfg,
      SignType.coe_one, Function.update_eq_self]
    congr 1
    · rw [tapeBits_zero, Function.update_eq_self]
    · funext j
      split_ifs <;> simp only [SignType.coe_zero, SignType.coe_one, add_zero, neg_add_cancel]
    · dsimp only [st0]; omega
  exact ((((DetExRun.single M w rfl hbs_to_copy).trans hcopyOut_run rfl).trans
    (DetExRun.single M w rfl hcopy_to_erase) rfl).trans herase_run rfl).trans
    (DetExRun.single M w rfl herase_done) rfl

/-- Lookup table bit for short inputs (`|w| ≤ 1`) of `foSentenceMachine`. -/
private def shortWordBit (b0 b10 b11 : Bool) : List Bool → Bool
  | [] => b0
  | [false] => b10
  | [true] => b11
  | _ => false

/-- Short-input (`|w| ≤ 1`) correctness of `foSentenceMachine`: halts in at most 2 steps with
0 alternations and accepts iff `shortWordBit b0 b10 b11 w = true`. -/
private theorem foSentenceMachine_short {K : ℕ} {ψ : NNF 0} (b0 b10 b11 : Bool)
    (C : CompiledNNF K 0 ψ) {w : List Bool} {Ttot : ℕ} (hT : 2 ≤ Ttot) (hw : w.length < 2) :
    let M := foSentenceMachine b0 b10 b11 C
    M.RunsInTimeAndAlt w Ttot (C.alt + 1) ∧
      (M.AcceptsWithin w Ttot M.initCfg ↔ shortWordBit b0 b10 b11 w = true) := by
  intro M
  rcases w with _ | ⟨bFirst, _ | ⟨_, _⟩⟩
  · have hstep1 (b : Bool) : M.next [] b M.initCfg =
        { M.initCfg with state := if b0 then .inl .acc else .inl .rej, steps := 1 } :=
      stayAction_next M [] b M.initCfg _ (Or.inl rfl) rfl
    exact halted_detPrefix_spec M [] b0 (Ttot := Ttot) (alt := C.alt + 1) (by omega)
      (DetExRun.single M [] rfl hstep1) (by cases b0 <;> rfl)
  · let c1 : RandomAccessAltCfg (K + 2) (FindMaxState ⊕ C.State) :=
      { M.initCfg with
        state := .inl (.checkOne bFirst)
        indexTape := Function.update (fun _ => none) 0 (some true)
        steps := 1 }
    have hstep1 (b : Bool) : M.next [bFirst] b M.initCfg = c1 := by
      unfold RandomAccessAltMachine.next
      simp only [M, foSentenceMachine, RandomAccessAltMachine.initCfg, c1,
        RandomAccessAltCfg.indexAddr, readIndexBits, lsbValue, List.getElem?_cons_zero,
        SignType.coe_zero, add_zero, Function.update_eq_self]
    have hstep2 (b : Bool) : M.next [bFirst] b c1 =
        { c1 with
          state := if (if bFirst then b11 else b10) then .inl .acc else .inl .rej
          steps := 2 } :=
      stayAction_next M [bFirst] b c1 _ (Or.inl rfl) (by
        rw [show c1.indexAddr = 1 from rfl]
        simp only [M, foSentenceMachine, c1, List.getElem?_cons_succ, List.getElem?_nil])
    have hbit : shortWordBit b0 b10 b11 [bFirst] = if bFirst then b11 else b10 := by
      cases bFirst <;> rfl
    rw [hbit]
    exact halted_detPrefix_spec M [bFirst] (if bFirst then b11 else b10) (Ttot := Ttot)
      (alt := C.alt + 1) hT
      ((DetExRun.single M [bFirst] rfl hstep1).trans (DetExRun.single M [bFirst] rfl hstep2) rfl)
      (by cases bFirst <;> cases b10 <;> cases b11 <;> rfl)
  · simp only [List.length_cons] at hw
    omega

/-- **`LH ⊆ BoundedAltLogTime`**: every ordered `FO(≤, BIT)` language is decided in constant
alternations and `O(log n)` time by a finite-state `RandomAccessAltMachine`. -/
private theorem LH_subset_BoundedAltLogTime {α : Type} (enc : α ↪ List Bool) :
    LH enc ⊆ BoundedAltLogTime enc := by
  classical
  rintro A ⟨φ, hφ⟩
  let ψ : NNF 0 := NNF.ofBoundedFormula true φ
  let K := ψ.maxVars
  let C : CompiledNNF K 0 ψ := compileNNF ψ le_rfl
  let b0 : Bool := decide (∃ a, enc a = [] ∧ a ∈ A)
  let b10 : Bool := decide (∃ a, enc a = [false] ∧ a ∈ A)
  let b11 : Bool := decide (∃ a, enc a = [true] ∧ a ∈ A)
  let M := foSentenceMachine b0 b10 b11 C
  have : Finite (FindMaxState ⊕ C.State) := letI := C.fin; inferInstance
  refine ⟨K + 2, FindMaxState ⊕ C.State, inferInstance, M,
    C.cL + 6, C.c0 + 6, C.alt + 1, fun a => ?_⟩
  set w := enc a with hw_def
  set Ttot := (C.cL + 6) * (Nat.log2 w.length + 1) + (C.c0 + 6)
  change M.RunsInTimeAndAlt w Ttot (C.alt + 1) ∧ (a ∈ A ↔ M.AcceptsWithin w Ttot M.initCfg)
  have hmem_dec {w₀ : List Bool} (hw₀ : enc a = w₀) :
      a ∈ A ↔ decide (∃ a', enc a' = w₀ ∧ a' ∈ A) = true := by
    simp only [decide_eq_true_eq]
    exact ⟨fun ha => ⟨a, hw₀, ha⟩, fun ⟨a', ha', h⟩ => enc.injective (ha'.trans hw₀.symm) ▸ h⟩
  by_cases hshort : w.length < 2
  · obtain ⟨hrunsS, haccS⟩ := foSentenceMachine_short b0 b10 b11 C (Ttot := Ttot)
      (by dsimp only [Ttot]; omega) hshort
    refine ⟨hrunsS, ?_⟩
    rcases hw_eq : w with _ | ⟨bFirst, _ | ⟨_, _⟩⟩
    · rw [hw_eq] at haccS
      exact (hmem_dec (hw_def.symm.trans hw_eq)).trans haccS.symm
    · rw [hw_eq] at haccS
      cases bFirst <;> exact (hmem_dec (hw_def.symm.trans hw_eq)).trans haccS.symm
    · rw [hw_eq] at hshort
      simp only [List.length_cons] at hshort
      omega
  · rcases hw_eq : w with _ | ⟨bFirst, _ | ⟨bSecond, w''⟩⟩
    · simp only [hw_eq, List.length_nil] at hshort; omega
    · simp only [hw_eq, List.length_cons, List.length_nil] at hshort; omega
    · rw [← hw_eq]
      have hw : 2 ≤ w.length := by omega
      set L := Nat.size (w.length - 1)
      have hem := embed_machine_sim C.M M Sum.inr (fun _ => rfl) (fun _ _ _ _ _ => rfl) w
      let rootCfg : RandomAccessAltCfg (K + 2) C.State :=
        { state := C.M.q₀, indexTape := fun _ => none, indexPos := 0,
          workTapes := fun j =>
            if j = ⟨0, by omega⟩ then tapeBits L (w.length - 1) else fun _ => none,
          workTapePos := fun _ => 0, steps := 6 * L + 4 }
      have hroot_valid : ValidEnvCfg K 0 L w.length Fin.elim0 rootCfg :=
        ⟨rfl, fun _ => rfl, rfl, fun _ => by simp only [rootCfg, ↓reduceIte], fun r => r.elim0,
          fun j hj => ⟨rfl, fun _ => by
            simp only [rootCfg, show j ≠ ⟨0, by omega⟩ from fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega, ↓reduceIte]⟩⟩
      have hprefix : DetExRun M w (6 * L + 4) M.initCfg (mapCfgState Sum.inr rootCfg) := by
        have hLpos : 1 ≤ L := Nat.size_pos.mpr (by omega)
        have hchain := ((hw_eq.symm ▸ foSentenceMachine_doubling b0 b10 b11 C (bFirst := bFirst)
          (bSecond := bSecond) (w'' := w'')).trans (foSentenceMachine_binsearch b0 b10 b11 C hw)
          rfl).trans (foSentenceMachine_copy_and_erase b0 b10 b11 C hw) rfl
        exact (show 2 + 2 * (L - 1) + 3 + 2 * (L - 1) + (1 + L + 1 + L + 1) = 6 * L + 4 by
          omega) ▸ hchain
      have hTge : (6 * L + 4) + (C.cL * L + C.c0) ≤ Ttot := by
        have hL_le : L ≤ Nat.log2 w.length + 1 :=
          Nat.size_le.mpr (lt_of_le_of_lt (Nat.sub_le _ _) Nat.lt_log2_self)
        dsimp only [Ttot]
        nlinarith [Nat.mul_le_mul_left (C.cL + 6) hL_le]
      obtain ⟨hrunsC, haccC⟩ := C.spec w hw Fin.elim0 rootCfg rfl hroot_valid
      have hT_runs : M.RunsInTimeAndAlt w ((6 * L + 4) + (C.cL * L + C.c0)) (C.alt + 1) := by
        intro coins hlen
        obtain ⟨hstep1, halt1⟩ :=
          hprefix.1 (coins.take (6 * L + 4)) (by rw [List.length_take]; omega)
        obtain ⟨hhC, haC⟩ := hrunsC (coins.drop (6 * L + 4))
          (by rw [List.length_drop, hlen]; dsimp only [L]; omega)
        rw [← List.take_append_drop (6 * L + 4) coins, stepCoins_append, hstep1, hem.2.1,
          altCount_append, hstep1, hem.2.2.1]
        exact ⟨by simpa only [RandomAccessAltMachine.IsHalted, mapCfgState, M,
          foSentenceMachine] using hhC, by split_ifs at halt1 <;> omega⟩
      refine ⟨stepCoins_altCount_extend M w hTge hT_runs, ?_⟩
      have hacc_tot : M.AcceptsWithin w Ttot M.initCfg ↔ ψ.eval w hw Fin.elim0 :=
        ⟨fun h => ((hprefix.2 _).trans ((hem.2.2.2 _ _).trans haccC)).mp
            (acceptsWithin_of_halted_stepCoins M w (fun bs hbs => (hT_runs bs hbs).1) h),
         fun h => acceptsWithin_mono M w hTge
            (((hprefix.2 _).trans ((hem.2.2.2 _ _).trans haccC)).mpr h)⟩
      rw [hacc_tot, hφ a (hw_def ▸ hw),
        (by simpa only [↓reduceIte] using NNF.eval_ofBoundedFormula hw true φ Fin.elim0 :
          ψ.eval w hw Fin.elim0 ↔ _)]
      simp only [Sentence.Realize, Formula.Realize]
      rw [Subsingleton.elim (default : Empty → _) Empty.elim,
        Subsingleton.elim (default : Fin 0 → _) Fin.elim0]
      exact Iff.rfl

end FOToMachine

/-- **Barrington–Immerman–Straubing (1990) Machine Characterization of `LH`**
[BarringtonImmermanStraubing1990], [Immerman1999, Theorem 5.30]:
for every binary encoding `enc : α ↪ List Bool`, constant-alternation logarithmic random-access
time (`BoundedAltLogTime enc`) equals ordered first-order logic with `BIT` (`LH enc`). -/
theorem BoundedAltLogTime_eq_LH {α : Type} (enc : α ↪ List Bool) :
    BoundedAltLogTime enc = LH enc :=
  Set.Subset.antisymm (BoundedAltLogTime_subset_LH enc) (LH_subset_BoundedAltLogTime enc)

end Cslib.Complexity
