/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Syntax.PrefixParser
public import CslibFrontier.Logics.Propositional.QBF
public import Mathlib.Data.Fintype.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Primitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Tactic.EncLen

/-!
# The problem of true quantified Boolean formulas

`TQBF` is the set of true closed quantified Boolean formulas over variables numbered by `ℕ`:
formulas without free variables whose value is `true` [Sipser, Section 8.3][Sipser2013]
[Arora and Barak, Section 4.2][AroraBarak09]. A closed formula has the same value under every
assignment (`Cslib.Logic.PL.QBF.eval_eq_of_closed`), so the assignment `fun _ => false` in the
definition is immaterial. Instances are formulas, not words, and every formula is an instance:
formulas with a free variable are simply not in `TQBF`. Formulas are not required to be in prenex
form; the prenex formulas of the textbooks are among them.

A formula is encoded by its tokens in prefix (Polish) order (`Cslib.Logic.PL.QBF.tokens`): the
kind of each node, with its variable for variables and quantifiers and `0` otherwise, as a framed
list of framed pairs of the kind in unary and the variable in binary (`Cslib.Complexity.encQBF`).
The prefix order makes the encoding injective without delimiters
(`Cslib.Logic.PL.QBF.tokens_append_inj`), and every node takes at least three bits, so a formula
with `n` nodes has an encoding of length at least `3 * n`.

Boundary cases: the empty list is the tokens of no formula; the formulas without variables are
built from `top` and `bot`, and `top ∈ TQBF` while `bot ∉ TQBF`; a variable on its own is never
closed, so `var v ∉ TQBF`, while `ex v (var v) ∈ TQBF` and `all v (var v) ∉ TQBF`.

## Main definitions

* `Cslib.Logic.PL.QBF.Kind`, `Cslib.Logic.PL.QBF.tokens`: the tokens of a formula.
* `Cslib.Logic.PL.QBF.Kind.isQuantifier`: whether a kind of nodes is a quantifier.
* `Cslib.Complexity.TQBF.wellFormed`: whether a token list is the token list of a formula.
* `Cslib.Complexity.encQBF`: the encoding of formulas.
* `Cslib.Complexity.TQBF`: the true closed formulas.

## Main results

* `Cslib.Logic.PL.QBF.tokens_append_inj`: tokens in prefix order determine the formula.
* `Cslib.Logic.PL.QBF.length_tokens`: one token for each node.
* `Cslib.Complexity.TQBF.foldl_wfStep_eq_iff`: the pending-root check recognizes token forests.
* `Cslib.Complexity.mem_TQBF`, `Cslib.Complexity.top_mem_TQBF`, `Cslib.Complexity.bot_notMem_TQBF`,
  `Cslib.Complexity.var_notMem_TQBF`: membership and the boundary cases.

## References

* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Logic.PL.QBF

/-! ### Tokens -/

/-- The kinds of nodes of a quantified Boolean formula. -/
inductive Kind where
  /-- A variable. -/
  | var
  /-- The constant true. -/
  | top
  /-- The constant false. -/
  | bot
  /-- Negation. -/
  | not
  /-- Conjunction. -/
  | and
  /-- Disjunction. -/
  | or
  /-- Existential quantification. -/
  | ex
  /-- Universal quantification. -/
  | all
  deriving DecidableEq, Inhabited

instance : Fintype Kind :=
  ⟨{.var, .top, .bot, .not, .and, .or, .ex, .all}, fun k => by cases k <;> simp⟩

/-- Whether a kind of nodes is a quantifier. -/
def Kind.isQuantifier : Kind → Bool
  | .ex => true
  | .all => true
  | _ => false

/-- The tokens of a formula in prefix order: the kind of each node, with its variable for
variables and quantifiers, and `0` for the other nodes. -/
def tokens : QBF ℕ → List (Kind × ℕ)
  | .var v => [(.var, v)]
  | .top => [(.top, 0)]
  | .bot => [(.bot, 0)]
  | .not φ => (.not, 0) :: tokens φ
  | .and φ ψ => (.and, 0) :: (tokens φ ++ tokens ψ)
  | .or φ ψ => (.or, 0) :: (tokens φ ++ tokens ψ)
  | .ex v φ => (.ex, v) :: tokens φ
  | .all v φ => (.all, v) :: tokens φ

/-- Interpret an existing formula token as its constructor. Nonzero payloads on constants and
connectives are rejected. Variables and quantifiers retain their binary-encoded variable. -/
def readToken : Kind × ℕ → Option (Cslib.PrefixParser.Step (QBF ℕ))
  | (.var, v) => some (.atom (.var v))
  | (.top, 0) => some (.atom .top)
  | (.bot, 0) => some (.atom .bot)
  | (.not, 0) => some (.unary .not)
  | (.and, 0) => some (.binary .and)
  | (.or, 0) => some (.binary .or)
  | (.ex, v) => some (.unary (.ex v))
  | (.all, v) => some (.unary (.all v))
  | _ => none

/-- Parsing a formula's tokens recovers it and leaves the following suffix untouched. -/
theorem parseFuel_tokens (φ : QBF ℕ) (rest : List (Kind × ℕ)) (fuel : ℕ)
    (hf : φ.tokens.length ≤ fuel) :
    Cslib.PrefixParser.parseFuel readToken fuel (φ.tokens ++ rest) = some (φ, rest) := by
  induction φ generalizing fuel rest with
  | var _ | top | bot =>
    cases fuel <;> simp_all [tokens, Cslib.PrefixParser.parseFuel, readToken]
  | not φ ih | ex _ φ ih | all _ φ ih =>
    cases fuel with
    | zero => simp [tokens] at hf
    | succ fuel =>
      simp only [tokens, List.length_cons] at hf
      simp only [tokens, List.cons_append, Cslib.PrefixParser.parseFuel, readToken]
      rw [ih rest fuel (Nat.le_of_succ_le_succ hf)]
      rfl
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    cases fuel with
    | zero => simp [tokens] at hf
    | succ fuel =>
      simp only [tokens, List.length_cons, List.length_append] at hf
      simp only [tokens, List.cons_append, List.append_assoc,
        Cslib.PrefixParser.parseFuel, readToken]
      rw [ihφ (ψ.tokens ++ rest) fuel
        ((Nat.le_add_right _ _).trans (Nat.le_of_succ_le_succ hf))]
      dsimp only [Bind.bind, Option.bind]
      rw [ihψ rest fuel ((Nat.le_add_left _ _).trans (Nat.le_of_succ_le_succ hf))]
      rfl

/-- **Tokens in prefix order determine the formula**, and what follows them. -/
theorem tokens_append_inj {φ ψ : QBF ℕ} {r r' : List (Kind × ℕ)}
    (h : φ.tokens ++ r = ψ.tokens ++ r') : φ = ψ ∧ r = r' :=
  Cslib.PrefixParser.append_injective parseFuel_tokens h

theorem tokens_injective : Function.Injective tokens := fun φ ψ h =>
  (tokens_append_inj (r := []) (r' := []) (by simpa using h)).1

/-- Every formula has a token. -/
theorem tokens_ne_nil (φ : QBF ℕ) : φ.tokens ≠ [] := by
  cases φ <;> simp [tokens]

/-- A formula has one token for each of its nodes. -/
theorem length_tokens (φ : QBF ℕ) : φ.tokens.length = φ.size := by
  induction φ <;> simp [tokens, size, *]

end Cslib.Logic.PL.QBF

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

namespace TQBF

/-- The index of a kind, from `0` for variables to `7` for universal quantifiers. -/
def kindIndex : QBF.Kind → ℕ
  | .var => 0
  | .top => 1
  | .bot => 2
  | .not => 3
  | .and => 4
  | .or => 5
  | .ex => 6
  | .all => 7

theorem kindIndex_injective : Function.Injective kindIndex :=
  fun a b h => by cases a <;> cases b <;> simp_all [kindIndex]

/-- The kind of a given index, `all` from `7` on. -/
def kindOfIndex : ℕ → QBF.Kind
  | 0 => .var
  | 1 => .top
  | 2 => .bot
  | 3 => .not
  | 4 => .and
  | 5 => .or
  | 6 => .ex
  | _ => .all

/-- Kinds encoded by their index in unary. -/
def encKind : QBF.Kind ↪ List Bool :=
  ⟨fun k => encUnary (kindIndex k), encUnary.injective.comp kindIndex_injective⟩

/-- Tokens encoded as framed pairs of the kind in unary and the variable in binary. -/
abbrev encToken : QBF.Kind × ℕ ↪ List Bool := encProd encKind encNat

/-! ### Well-formed token lists -/

/-- The number of operands of a node of the kind. -/
def arity : QBF.Kind → ℕ
  | .var | .top | .bot => 0
  | .not | .ex | .all => 1
  | .and | .or => 2

/-- Whether the token can occur in a formula: only variables and quantifiers carry a variable. -/
def tokenOk (t : QBF.Kind × ℕ) : Bool :=
  match t.1 with
  | .var | .ex | .all => true
  | _ => decide (t.2 = 0)

/-- A step of the well-formedness check: whether every token so far has been expected, and the
number of formulas still expected. -/
def wfStep (s : Bool × ℕ) (t : QBF.Kind × ℕ) : Bool × ℕ :=
  (s.1 && decide (s.2 ≠ 0) && tokenOk t, s.2 - 1 + arity t.1)

/-- Once a token is rejected, the rest of the token stream cannot make the check succeed. -/
theorem foldl_wfStep_false (ts : List (QBF.Kind × ℕ)) (n : ℕ) :
    (ts.foldl wfStep (false, n)).1 = false := by
  induction ts generalizing n with
  | nil => rfl
  | cons t ts ih => exact ih (n - 1 + arity t.1)

/-- Reading the tokens of a formula consumes one expected formula. -/
private theorem foldl_wfStep_tokens (φ : QBF ℕ) (n : ℕ) (rest : List (QBF.Kind × ℕ)) :
    (φ.tokens ++ rest).foldl wfStep (true, n + 1) = rest.foldl wfStep (true, n) := by
  induction φ generalizing n rest with
  | var _ | top | bot => simp [QBF.tokens, wfStep, tokenOk, arity]
  | not φ ih | ex _ φ ih | all _ φ ih =>
    simp only [QBF.tokens, List.cons_append, List.foldl_cons, wfStep, tokenOk, arity]
    simpa using ih n rest
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    simp only [QBF.tokens, List.cons_append, List.foldl_cons, wfStep, tokenOk, arity,
      List.append_assoc]
    have e : (true && decide (n + 1 ≠ 0) && decide True, n + 1 - 1 + 2) = (true, n + 1 + 1) := by
      simp
    rw [e, ihφ, ihψ]

/-- The concatenated tokens of `n` formulas are accepted. -/
private theorem foldl_wfStep_flatten (φs : List (QBF ℕ)) :
    (φs.map QBF.tokens).flatten.foldl wfStep (true, φs.length) = (true, 0) := by
  induction φs with
  | nil => rfl
  | cons φ φs ih =>
    rw [List.map_cons, List.flatten_cons, List.length_cons, foldl_wfStep_tokens, ih]

/-- **The check accepts exactly the concatenated tokens of `n` formulas.** -/
theorem foldl_wfStep_eq_iff (ts : List (QBF.Kind × ℕ)) (n : ℕ) :
    ts.foldl wfStep (true, n) = (true, 0) ↔
      ∃ φs : List (QBF ℕ), φs.length = n ∧ ts = (φs.map QBF.tokens).flatten := by
  refine ⟨fun h => ?_, fun ⟨φs, hlen, hts⟩ => hlen ▸ hts ▸ foldl_wfStep_flatten φs⟩
  induction ts generalizing n with
  | nil =>
    simp only [List.foldl_nil, Prod.mk.injEq, true_and] at h
    exact ⟨[], h.symm, rfl⟩
  | cons t ts ih =>
    simp only [List.foldl_cons, wfStep] at h
    obtain ⟨k, v⟩ := t
    by_cases hok : (true && decide (n ≠ 0) && tokenOk (k, v)) = true
    · rw [hok] at h
      obtain ⟨φs, hlen, hts⟩ := ih _ h
      simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hn, hok⟩ := hok
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have unary (ctor : QBF ℕ → QBF ℕ) (htok : ∀ φ, (ctor φ).tokens = (k, v) :: φ.tokens)
          (hl : φs.length = n + 1) :
          ∃ ψs : List (QBF ℕ), ψs.length = n + 1 ∧ (k, v) :: ts = (ψs.map QBF.tokens).flatten := by
        obtain ⟨φ, φs, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
        exact ⟨ctor φ :: φs, by simpa using hl, by simp [htok, hts]⟩
      have binary (ctor : QBF ℕ → QBF ℕ → QBF ℕ)
          (htok : ∀ φ ψ, (ctor φ ψ).tokens = (k, v) :: φ.tokens ++ ψ.tokens)
          (hl : φs.length = n + 2) :
          ∃ ψs : List (QBF ℕ), ψs.length = n + 1 ∧ (k, v) :: ts = (ψs.map QBF.tokens).flatten := by
        obtain ⟨φ, φs, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
        obtain ⟨ψ, φs, rfl⟩ := List.exists_cons_of_length_eq_add_one (by simpa using hl)
        exact ⟨ctor φ ψ :: φs, by simpa using hl, by simp [htok, hts]⟩
      cases k <;> simp only [arity, tokenOk, decide_eq_true_eq] at hlen hok
      · exact ⟨.var v :: φs, by simpa using hlen, by simp [QBF.tokens, hts]⟩
      · subst hok; exact ⟨.top :: φs, by simpa using hlen, by simp [QBF.tokens, hts]⟩
      · subst hok; exact ⟨.bot :: φs, by simpa using hlen, by simp [QBF.tokens, hts]⟩
      · subst hok; exact unary .not (fun _ => rfl) (by simpa using hlen)
      · subst hok; exact binary .and (fun _ _ => rfl) (by simpa using hlen)
      · subst hok; exact binary .or (fun _ _ => rfl) (by simpa using hlen)
      · exact unary (.ex v) (fun _ => rfl) (by simpa using hlen)
      · exact unary (.all v) (fun _ => rfl) (by simpa using hlen)
    · rw [Bool.not_eq_true] at hok
      have h1 := congrArg Prod.fst (hok ▸ h)
      simp [foldl_wfStep_false] at h1

/-- Whether a token list is the token list of a formula. -/
def wellFormed (ts : List (QBF.Kind × ℕ)) : Bool := decide (ts.foldl wfStep (true, 1) = (true, 0))

/-- `wellFormed ts` holds exactly when `ts` is the token list of a formula. -/
theorem wellFormed_iff (ts : List (QBF.Kind × ℕ)) :
    wellFormed ts = true ↔ ∃ φ : QBF ℕ, φ.tokens = ts := by
  rw [wellFormed, decide_eq_true_iff, foldl_wfStep_eq_iff]
  refine ⟨fun ⟨φs, hlen, hts⟩ => ?_, fun ⟨φ, hφ⟩ => ⟨[φ], rfl, by simp [hφ]⟩⟩
  obtain ⟨φ, rfl⟩ := List.length_eq_one_iff.mp hlen
  exact ⟨φ, by simpa using hts.symm⟩

end TQBF

/-- Formulas encoded by their tokens in prefix order (`Cslib.Logic.PL.QBF.tokens`), as a list of
framed tokens. -/
def encQBF : QBF ℕ ↪ List Bool :=
  ⟨fun φ => encList TQBF.encToken φ.tokens,
    fun _ _ h => QBF.tokens_injective ((encList TQBF.encToken).injective h)⟩

/-- A formula is encoded as the list of its framed tokens in prefix order. -/
theorem encQBF_apply (φ : QBF ℕ) : encQBF φ = encList TQBF.encToken φ.tokens := rfl

/-- Every node takes at least three bits. -/
theorem three_mul_length_tokens_le (φ : QBF ℕ) : 3 * φ.tokens.length ≤ (encQBF φ).length := by
  rw [encQBF_apply]
  induction φ.tokens with
  | nil => simp
  | cons _ _ ih => enc_len

/-! ### True closed formulas -/

/-- **The true closed quantified Boolean formulas** over variables numbered by natural numbers
[Sipser, Section 8.3][Sipser2013], [Arora and Barak, Section 4.2][AroraBarak09]. -/
def TQBF : Set (QBF ℕ) := {φ | φ.Closed ∧ φ.eval (fun _ => false) = true}

/-- A formula is in `TQBF` exactly when it is closed and true under the assignment
`fun _ => false`. -/
theorem mem_TQBF {φ : QBF ℕ} : φ ∈ TQBF ↔ φ.Closed ∧ φ.eval (fun _ => false) = true := Iff.rfl

/-- A closed formula is in `TQBF` exactly when it is true under some, equivalently every,
assignment. -/
theorem mem_TQBF_iff_of_closed {φ : QBF ℕ} (hφ : φ.Closed) (σ : ℕ → Bool) :
    φ ∈ TQBF ↔ φ.eval σ = true := by
  rw [mem_TQBF, QBF.eval_eq_of_closed hφ _ σ]
  exact and_iff_right hφ

/-- The constant true is a true closed formula. -/
theorem top_mem_TQBF : QBF.top ∈ TQBF := ⟨rfl, rfl⟩

/-- The constant false is not true. -/
theorem bot_notMem_TQBF : QBF.bot ∉ TQBF := fun h => absurd h.2 (by simp)

/-- A variable on its own is not closed. -/
theorem var_notMem_TQBF (v : ℕ) : QBF.var v ∉ TQBF := fun h =>
  absurd h.1 (by simp [QBF.Closed])

end Cslib.Complexity
