/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Computability.Primrec.Basic

/-!
# Syntax and Denumerable Encoding of the Imperative Language IMP

This module defines the abstract syntax of the minimal imperative programming language `IMP`
(arithmetic expressions `AExp`, Boolean expressions `BExp`, and statements `Stmt` with assignment,
sequential composition, conditional, and `while` loops), equips each syntactic sort with a
canonical bijective Gödel numbering (`Denumerable`), and proves primitive recursiveness of all
syntax constructors.

## Main definitions

* `Cslib.Languages.Imp.AExp`, `BExp`, `Stmt`: abstract syntax of `IMP`.
* `Cslib.Languages.Imp.AExp.ofNat`, `Stmt.noop`: numeral encoding and no-op statement.
* `Cslib.Languages.Imp.encodeAExp`, `encodeBExp`, `encodeStmt` and their inverses
  `decodeAExp`, `decodeBExp`, `decodeStmt`, yielding `Denumerable` instances.

## Main results

* `Cslib.Languages.Imp.decodeStmt_encodeStmt`, `encodeStmt_decodeStmt`: exact bijection.
* `Cslib.Languages.Imp.primrec_aexp_*`, `primrec_bexp_*`, `primrec_stmt_*`: primitive
  recursiveness of all syntactic constructors.
-/

public section

open Encodable Denumerable

namespace Cslib.Languages.Imp

/-! ### Syntax of the target language IMP -/

/-- Arithmetic expressions of `IMP`: `0`, `1`, variables, and binary `+`, `-`, `*`,
`/`. -/
inductive AExp : Type
  /-- The integer literal `0`. -/
  | zero
  /-- Variable `x_v`. -/
  | var (v : ℕ)
  /-- The integer literal `1`. -/
  | one
  /-- Addition `e₁ + e₂`. -/
  | add (e₁ e₂ : AExp)
  /-- Subtraction `e₁ - e₂`. -/
  | sub (e₁ e₂ : AExp)
  /-- Multiplication `e₁ * e₂`. -/
  | mul (e₁ e₂ : AExp)
  /-- Integer division `e₁ / e₂`. -/
  | div (e₁ e₂ : AExp)
  deriving DecidableEq, Repr

/-- Boolean expressions of `IMP`: `true`, `false`, `!b`, `b₁ ∧ b₂`, `e₁ < e₂`,
`e₁ = e₂`. -/
inductive BExp : Type
  /-- Boolean literal `true`. -/
  | tt
  /-- Boolean literal `false`. -/
  | ff
  /-- Logical negation `!b`. -/
  | not (b : BExp)
  /-- Logical conjunction `b₁ ∧ b₂`. -/
  | and (b₁ b₂ : BExp)
  /-- Strict integer comparison `e₁ < e₂`. -/
  | lt (e₁ e₂ : AExp)
  /-- Integer equality `e₁ = e₂`. -/
  | eq (e₁ e₂ : AExp)
  deriving DecidableEq, Repr

/-- Imperative statements of `IMP`: assignment, sequential composition, one-branch
conditional `if b then s`, and `while b do s`. Every operator has arity at most `2`. -/
inductive Stmt : Type
  /-- Variable assignment `v := e`. -/
  | assign (v : ℕ) (e : AExp)
  /-- Sequential composition `s₁; s₂`. -/
  | seq (s₁ s₂ : Stmt)
  /-- Conditional `if b then s`. -/
  | ifThen (b : BExp) (s : Stmt)
  /-- Loop `while b do s`. -/
  | whileDo (b : BExp) (s : Stmt)
  deriving DecidableEq, Repr

/-- Encode any natural number `n` as an `AExp` built from `0`, `1`, and `+`. -/
@[expose]
def AExp.ofNat : ℕ → AExp
  | 0 => .zero
  | 1 => .one
  | n + 2 => .add (AExp.ofNat (n + 1)) .one

/-- A no-op statement in `IMP` (`x₀ := x₀`). -/
@[expose]
def Stmt.noop : Stmt :=
  .assign 0 (.var 0)

/-! ### Exact denumerable encodings of IMP syntax -/

/-- Canonical bijection `AExp → ℕ`. -/
@[expose]
def encodeAExp : AExp → ℕ
  | .zero => 0
  | .one => 1
  | .var v => 5 * v + 2
  | .add e₁ e₂ => 5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 3
  | .sub e₁ e₂ => 5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 4
  | .mul e₁ e₂ => 5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 5
  | .div e₁ e₂ => 5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 6

/-- Inverse of `encodeAExp`. -/
@[expose]
def decodeAExp : ℕ → AExp
  | 0 => .zero
  | 1 => .one
  | n + 2 =>
    let q := n / 5
    have hq : q < n + 2 := by omega
    have _h1 : q.unpair.1 < n + 2 := lt_of_le_of_lt q.unpair_left_le hq
    have _h2 : q.unpair.2 < n + 2 := lt_of_le_of_lt q.unpair_right_le hq
    match n % 5 with
    | 0 => .var q
    | 1 => .add (decodeAExp q.unpair.1) (decodeAExp q.unpair.2)
    | 2 => .sub (decodeAExp q.unpair.1) (decodeAExp q.unpair.2)
    | 3 => .mul (decodeAExp q.unpair.1) (decodeAExp q.unpair.2)
    | _ => .div (decodeAExp q.unpair.1) (decodeAExp q.unpair.2)

/-- `decodeAExp` is a left inverse of `encodeAExp`. -/
theorem decodeAExp_encodeAExp (e : AExp) : decodeAExp (encodeAExp e) = e := by
  induction e with
  | zero => simp [encodeAExp, decodeAExp]
  | one => simp [encodeAExp, decodeAExp]
  | var v =>
    change decodeAExp (5 * v + 2) = .var v
    simp [decodeAExp, Nat.mul_div_right _ (by decide : 0 < 5), Nat.mul_mod_right]
  | add e₁ e₂ ih₁ ih₂ =>
    have hq : (5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 1) / 5 =
        Nat.pair (encodeAExp e₁) (encodeAExp e₂) := by omega
    have hr : (5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 1) % 5 = 1 := by omega
    change decodeAExp ((5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 1) + 2) = .add e₁ e₂
    simp [decodeAExp, hq, hr, ih₁, ih₂]
  | sub e₁ e₂ ih₁ ih₂ =>
    have hq : (5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 2) / 5 =
        Nat.pair (encodeAExp e₁) (encodeAExp e₂) := by omega
    have hr : (5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 2) % 5 = 2 := by omega
    change decodeAExp ((5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 2) + 2) = .sub e₁ e₂
    simp [decodeAExp, hq, hr, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ =>
    have hq : (5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 3) / 5 =
        Nat.pair (encodeAExp e₁) (encodeAExp e₂) := by omega
    have hr : (5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 3) % 5 = 3 := by omega
    change decodeAExp ((5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 3) + 2) = .mul e₁ e₂
    simp [decodeAExp, hq, hr, ih₁, ih₂]
  | div e₁ e₂ ih₁ ih₂ =>
    have hq : (5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 4) / 5 =
        Nat.pair (encodeAExp e₁) (encodeAExp e₂) := by omega
    have hr : (5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 4) % 5 = 4 := by omega
    change decodeAExp ((5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 4) + 2) = .div e₁ e₂
    simp [decodeAExp, hq, hr, ih₁, ih₂]

/-- `decodeAExp` is a right inverse of `encodeAExp`. -/
theorem encodeAExp_decodeAExp (n : ℕ) : encodeAExp (decodeAExp n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [decodeAExp, encodeAExp]
    | 1 => simp [decodeAExp, encodeAExp]
    | m + 2 =>
      let q := m / 5
      have hq : q < m + 2 := by omega
      have h1 : q.unpair.1 < m + 2 := lt_of_le_of_lt q.unpair_left_le hq
      have h2 : q.unpair.2 < m + 2 := lt_of_le_of_lt q.unpair_right_le hq
      have ih1 := ih q.unpair.1 h1
      have ih2 := ih q.unpair.2 h2
      have hlt : m % 5 < 5 := Nat.mod_lt m (by decide)
      have hdiv : 5 * q + m % 5 = m := by omega
      unfold decodeAExp
      generalize hr : m % 5 = r at hlt hdiv
      match r with
      | 0 => simp [encodeAExp]; omega
      | 1 => simp [encodeAExp, ih1, ih2, q]; omega
      | 2 => simp [encodeAExp, ih1, ih2, q]; omega
      | 3 => simp [encodeAExp, ih1, ih2, q]; omega
      | 4 => simp [encodeAExp, ih1, ih2, q]; omega
      | k + 5 => omega

/-- Denumerable (and hence primitive-codable) instance for `AExp`. -/
instance instDenumerableAExp : Denumerable AExp :=
  Denumerable.mk'
    { toFun := encodeAExp
      invFun := decodeAExp
      left_inv := decodeAExp_encodeAExp
      right_inv := encodeAExp_decodeAExp }

/-- Canonical bijection `BExp → ℕ`. -/
@[expose]
def encodeBExp : BExp → ℕ
  | .tt => 0
  | .ff => 1
  | .not b => 4 * encodeBExp b + 2
  | .and b₁ b₂ => 4 * Nat.pair (encodeBExp b₁) (encodeBExp b₂) + 3
  | .lt e₁ e₂ => 4 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 4
  | .eq e₁ e₂ => 4 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 5

/-- Inverse of `encodeBExp`. -/
@[expose]
def decodeBExp : ℕ → BExp
  | 0 => .tt
  | 1 => .ff
  | n + 2 =>
    let q := n / 4
    have hq : q < n + 2 := by omega
    have _h1 : q.unpair.1 < n + 2 := lt_of_le_of_lt q.unpair_left_le hq
    have _h2 : q.unpair.2 < n + 2 := lt_of_le_of_lt q.unpair_right_le hq
    match n % 4 with
    | 0 => .not (decodeBExp q)
    | 1 => .and (decodeBExp q.unpair.1) (decodeBExp q.unpair.2)
    | 2 => .lt (decodeAExp q.unpair.1) (decodeAExp q.unpair.2)
    | _ => .eq (decodeAExp q.unpair.1) (decodeAExp q.unpair.2)

/-- `decodeBExp` is a left inverse of `encodeBExp`. -/
theorem decodeBExp_encodeBExp (b : BExp) : decodeBExp (encodeBExp b) = b := by
  induction b with
  | tt => simp [encodeBExp, decodeBExp]
  | ff => simp [encodeBExp, decodeBExp]
  | not b ih =>
    have hq : (4 * encodeBExp b) / 4 = encodeBExp b := by omega
    have hr : (4 * encodeBExp b) % 4 = 0 := by omega
    change decodeBExp (4 * encodeBExp b + 2) = .not b
    simp [decodeBExp, hq, hr, ih]
  | and b₁ b₂ ih₁ ih₂ =>
    have hq : (4 * Nat.pair (encodeBExp b₁) (encodeBExp b₂) + 1) / 4 =
        Nat.pair (encodeBExp b₁) (encodeBExp b₂) := by omega
    have hr : (4 * Nat.pair (encodeBExp b₁) (encodeBExp b₂) + 1) % 4 = 1 := by omega
    change decodeBExp ((4 * Nat.pair (encodeBExp b₁) (encodeBExp b₂) + 1) + 2) = .and b₁ b₂
    simp [decodeBExp, hq, hr, ih₁, ih₂]
  | lt e₁ e₂ =>
    have hq : (4 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 2) / 4 =
        Nat.pair (encodeAExp e₁) (encodeAExp e₂) := by omega
    have hr : (4 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 2) % 4 = 2 := by omega
    change decodeBExp ((4 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 2) + 2) = .lt e₁ e₂
    simp [decodeBExp, hq, hr, decodeAExp_encodeAExp]
  | eq e₁ e₂ =>
    have hq : (4 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 3) / 4 =
        Nat.pair (encodeAExp e₁) (encodeAExp e₂) := by omega
    have hr : (4 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 3) % 4 = 3 := by omega
    change decodeBExp ((4 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 3) + 2) = .eq e₁ e₂
    simp [decodeBExp, hq, hr, decodeAExp_encodeAExp]

/-- `decodeBExp` is a right inverse of `encodeBExp`. -/
theorem encodeBExp_decodeBExp (n : ℕ) : encodeBExp (decodeBExp n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [decodeBExp, encodeBExp]
    | 1 => simp [decodeBExp, encodeBExp]
    | m + 2 =>
      let q := m / 4
      have hq : q < m + 2 := by omega
      have h1 : q.unpair.1 < m + 2 := lt_of_le_of_lt q.unpair_left_le hq
      have h2 : q.unpair.2 < m + 2 := lt_of_le_of_lt q.unpair_right_le hq
      have ihq := ih q hq
      have ih1 := ih q.unpair.1 h1
      have ih2 := ih q.unpair.2 h2
      have hlt : m % 4 < 4 := Nat.mod_lt m (by decide)
      have hdiv : 4 * q + m % 4 = m := by omega
      unfold decodeBExp
      generalize hr : m % 4 = r at hlt hdiv
      match r with
      | 0 => simp [encodeBExp, ihq, q]; omega
      | 1 => simp [encodeBExp, ih1, ih2, q]; omega
      | 2 => simp [encodeBExp, encodeAExp_decodeAExp]; omega
      | 3 => simp [encodeBExp, encodeAExp_decodeAExp]; omega
      | k + 4 => omega

/-- Denumerable (and hence primitive-codable) instance for `BExp`. -/
instance instDenumerableBExp : Denumerable BExp :=
  Denumerable.mk'
    { toFun := encodeBExp
      invFun := decodeBExp
      left_inv := decodeBExp_encodeBExp
      right_inv := encodeBExp_decodeBExp }

/-- Canonical bijection `Stmt → ℕ`. -/
@[expose]
def encodeStmt : Stmt → ℕ
  | .assign v e => 4 * Nat.pair v (encodeAExp e)
  | .seq s₁ s₂ => 4 * Nat.pair (encodeStmt s₁) (encodeStmt s₂) + 1
  | .ifThen b s => 4 * Nat.pair (encodeBExp b) (encodeStmt s) + 2
  | .whileDo b s => 4 * Nat.pair (encodeBExp b) (encodeStmt s) + 3

/-- Inverse of `encodeStmt`. -/
@[expose]
def decodeStmt (n : ℕ) : Stmt :=
  let q := n / 4
  match h : n % 4 with
  | 0 => .assign q.unpair.1 (decodeAExp q.unpair.2)
  | 1 =>
    have hq : q < n := by omega
    have _h1 : q.unpair.1 < n := lt_of_le_of_lt q.unpair_left_le hq
    have _h2 : q.unpair.2 < n := lt_of_le_of_lt q.unpair_right_le hq
    .seq (decodeStmt q.unpair.1) (decodeStmt q.unpair.2)
  | 2 =>
    have hq : q < n := by omega
    have _h2 : q.unpair.2 < n := lt_of_le_of_lt q.unpair_right_le hq
    .ifThen (decodeBExp q.unpair.1) (decodeStmt q.unpair.2)
  | _ + 3 =>
    have hq : q < n := by omega
    have _h2 : q.unpair.2 < n := lt_of_le_of_lt q.unpair_right_le hq
    .whileDo (decodeBExp q.unpair.1) (decodeStmt q.unpair.2)

/-- `decodeStmt` is a left inverse of `encodeStmt`. -/
theorem decodeStmt_encodeStmt (s : Stmt) : decodeStmt (encodeStmt s) = s := by
  induction s with
  | assign v e =>
    have hq : (4 * Nat.pair v (encodeAExp e)) / 4 = Nat.pair v (encodeAExp e) := by omega
    have hr : (4 * Nat.pair v (encodeAExp e)) % 4 = 0 := by omega
    rw [encodeStmt, decodeStmt]
    split
    · simp [hq, decodeAExp_encodeAExp]
    · omega
    · omega
    · omega
  | seq s₁ s₂ ih₁ ih₂ =>
    have hq : (4 * Nat.pair (encodeStmt s₁) (encodeStmt s₂) + 1) / 4 =
        Nat.pair (encodeStmt s₁) (encodeStmt s₂) := by omega
    have hr : (4 * Nat.pair (encodeStmt s₁) (encodeStmt s₂) + 1) % 4 = 1 := by omega
    rw [encodeStmt, decodeStmt]
    split
    · omega
    · simp [hq, ih₁, ih₂]
    · omega
    · omega
  | ifThen b s ih =>
    have hq : (4 * Nat.pair (encodeBExp b) (encodeStmt s) + 2) / 4 =
        Nat.pair (encodeBExp b) (encodeStmt s) := by omega
    have hr : (4 * Nat.pair (encodeBExp b) (encodeStmt s) + 2) % 4 = 2 := by omega
    rw [encodeStmt, decodeStmt]
    split
    · omega
    · omega
    · simp [hq, decodeBExp_encodeBExp, ih]
    · omega
  | whileDo b s ih =>
    have hq : (4 * Nat.pair (encodeBExp b) (encodeStmt s) + 3) / 4 =
        Nat.pair (encodeBExp b) (encodeStmt s) := by omega
    have hr : (4 * Nat.pair (encodeBExp b) (encodeStmt s) + 3) % 4 = 3 := by omega
    rw [encodeStmt, decodeStmt]
    split
    · omega
    · omega
    · omega
    · simp [hq, decodeBExp_encodeBExp, ih]

/-- `decodeStmt` is a right inverse of `encodeStmt`. -/
theorem encodeStmt_decodeStmt (n : ℕ) : encodeStmt (decodeStmt n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
    have hdiv : 4 * (n / 4) + n % 4 = n := by omega
    unfold decodeStmt
    split
    · next h0 =>
      simp only [encodeStmt, encodeAExp_decodeAExp, Nat.pair_unpair]
      omega
    · next h1 =>
      have hq : n / 4 < n := by omega
      have ih1 := ih (n / 4).unpair.1 (lt_of_le_of_lt (n / 4).unpair_left_le hq)
      have ih2 := ih (n / 4).unpair.2 (lt_of_le_of_lt (n / 4).unpair_right_le hq)
      simp only [encodeStmt, ih1, ih2, Nat.pair_unpair]
      omega
    · next h2 =>
      have hq : n / 4 < n := by omega
      have ih2 := ih (n / 4).unpair.2 (lt_of_le_of_lt (n / 4).unpair_right_le hq)
      simp only [encodeStmt, encodeBExp_decodeBExp, ih2, Nat.pair_unpair]
      omega
    · next r h3 =>
      have h3' : n % 4 = 3 := by omega
      have hq : n / 4 < n := by omega
      have ih2 := ih (n / 4).unpair.2 (lt_of_le_of_lt (n / 4).unpair_right_le hq)
      simp only [encodeStmt, encodeBExp_decodeBExp, ih2, Nat.pair_unpair]
      omega

/-- Denumerable (and hence primitive-codable) instance for `Stmt`. -/
instance instDenumerableStmt : Denumerable Stmt :=
  Denumerable.mk'
    { toFun := encodeStmt
      invFun := decodeStmt
      left_inv := decodeStmt_encodeStmt
      right_inv := encodeStmt_decodeStmt }

/-- Primitive recursiveness of `AExp.var`. -/
theorem primrec_aexp_var : Primrec AExp.var := by
  refine (Primrec.ofNat (α := AExp)).comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) Primrec.id)
      (Primrec.const 2)) |>.of_eq fun v ↦ ?_
  exact decodeAExp_encodeAExp (.var v)

/-- Primitive recursiveness of `AExp.add`. -/
theorem primrec_aexp_add : Primrec₂ AExp.add := by
  refine ((Primrec.ofNat (α := AExp)).comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 5)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 3))).of_eq fun p ↦ ?_
  exact decodeAExp_encodeAExp (.add p.1 p.2)

/-- Primitive recursiveness of `AExp.sub`. -/
theorem primrec_aexp_sub : Primrec₂ AExp.sub := by
  refine ((Primrec.ofNat (α := AExp)).comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 5)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 4))).of_eq fun p ↦ ?_
  exact decodeAExp_encodeAExp (.sub p.1 p.2)

/-- Primitive recursiveness of `AExp.mul`. -/
theorem primrec_aexp_mul : Primrec₂ AExp.mul := by
  refine ((Primrec.ofNat (α := AExp)).comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 5)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 5))).of_eq fun p ↦ ?_
  exact decodeAExp_encodeAExp (.mul p.1 p.2)

/-- Primitive recursiveness of `AExp.div`. -/
theorem primrec_aexp_div : Primrec₂ AExp.div := by
  refine ((Primrec.ofNat (α := AExp)).comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 5)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 6))).of_eq fun p ↦ ?_
  exact decodeAExp_encodeAExp (.div p.1 p.2)

/-- Primitive recursiveness of `AExp.ofNat`. -/
theorem primrec_aexp_ofNat : Primrec AExp.ofNat := by
  have hstep : Primrec₂ (fun (_ : ℕ) (p : ℕ × AExp) ↦
      if p.1 = 0 then AExp.one else AExp.add p.2 AExp.one) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
      (Primrec.const AExp.one)
      (primrec_aexp_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const AExp.one))
  refine ((Primrec.nat_rec (Primrec.const AExp.zero) hstep).comp Primrec.id Primrec.id).of_eq
    fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      simpa [AExp.ofNat] using congrArg (fun e ↦ AExp.add e AExp.one) ih

/-- Primitive recursiveness of `BExp.not`. -/
theorem primrec_bexp_not : Primrec BExp.not := by
  refine ((Primrec.ofNat (α := BExp)).comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode)
      (Primrec.const 2))).of_eq fun b ↦ ?_
  exact decodeBExp_encodeBExp (.not b)

/-- Primitive recursiveness of `BExp.and`. -/
theorem primrec_bexp_and : Primrec₂ BExp.and := by
  refine ((Primrec.ofNat (α := BExp)).comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 3))).of_eq fun p ↦ ?_
  exact decodeBExp_encodeBExp (.and p.1 p.2)

/-- Primitive recursiveness of `BExp.lt`. -/
theorem primrec_bexp_lt : Primrec₂ BExp.lt := by
  refine ((Primrec.ofNat (α := BExp)).comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 4))).of_eq fun p ↦ ?_
  exact decodeBExp_encodeBExp (.lt p.1 p.2)

/-- Primitive recursiveness of `BExp.eq`. -/
theorem primrec_bexp_eq : Primrec₂ BExp.eq := by
  refine ((Primrec.ofNat (α := BExp)).comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 5))).of_eq fun p ↦ ?_
  exact decodeBExp_encodeBExp (.eq p.1 p.2)

/-- Primitive recursiveness of `Stmt.assign`. -/
theorem primrec_stmt_assign : Primrec₂ Stmt.assign := by
  refine ((Primrec.ofNat (α := Stmt)).comp
    (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec₂.natPair.comp Primrec.fst (Primrec.encode.comp Primrec.snd)))).of_eq fun p ↦ ?_
  exact decodeStmt_encodeStmt (.assign p.1 p.2)

/-- Primitive recursiveness of `Stmt.seq`. -/
theorem primrec_stmt_seq : Primrec₂ Stmt.seq := by
  refine ((Primrec.ofNat (α := Stmt)).comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 1))).of_eq fun p ↦ ?_
  exact decodeStmt_encodeStmt (.seq p.1 p.2)

/-- Primitive recursiveness of `Stmt.ifThen`. -/
theorem primrec_stmt_ifThen : Primrec₂ Stmt.ifThen := by
  refine ((Primrec.ofNat (α := Stmt)).comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 2))).of_eq fun p ↦ ?_
  exact decodeStmt_encodeStmt (.ifThen p.1 p.2)

/-- Primitive recursiveness of `Stmt.whileDo`. -/
theorem primrec_stmt_whileDo : Primrec₂ Stmt.whileDo := by
  refine ((Primrec.ofNat (α := Stmt)).comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 3))).of_eq fun p ↦ ?_
  exact decodeStmt_encodeStmt (.whileDo p.1 p.2)


end Cslib.Languages.Imp
