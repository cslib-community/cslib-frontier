/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
public import CslibFrontier.Computability.Complexity.AcceptCount
public import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.Verifier
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Reduction.Turing
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Lattice.Fold
import CslibFrontier.Computability.Circuit.Boolean.Advice
import CslibFrontier.Computability.Circuit.Boolean.Encoding.Certificate
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Computability.Complexity.Classes.PP.SumCheck
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
import CslibFrontier.Computability.Complexity.Problems.TQBF.Closed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.EncLen
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Downward-self-reducible, Shamir instance-checkable `PSPACE`-hard language

This module constructs an explicit bitstring language `Cslib.Complexity.downwardQBFValueLanguage`
in the style of Trevisan and Vadhan [TrevisanVadhan2007] (built on Shamir's arithmetization with
Shen's linearization [Shamir1992], [Shen1992]) that simultaneously satisfies:

1. **`PSPACE`-hardness** (`Cslib.Complexity.downwardQBFValueLanguage_pspaceHard`): every bitstring
   language in `PSPACE` many-one reduces to `downwardQBFValueLanguage` in polynomial time (via
   `Cslib.Complexity.TQBF_pspaceHard`).
2. **Smooth linear downward self-reducibility**
   (`Cslib.Complexity.exists_smoothGrowth_downwardQBFValueLanguage`): there exists `growthExp : ℕ`
   such that for every `m ≥ 1`, the Boolean circuit complexity of
   `downwardQBFValueLanguage.slice m` is at most
   `(m + 1) ^ growthExp * (max_{j < m} s(j) + 1)`.
3. **Shamir instance checkability** (`Cslib.Complexity.computableInPolyTime_downwardQBFVerifier`,
   `Cslib.Complexity.exists_selfCheck_downwardQBFValueLanguage`): a deterministic polynomial-time
   `Turing.MultiTapeTM` verifier `downwardQBFVerifier ((z, u), coins)` with polynomial advice bound
   `advicePoly (|z| + max_{j ≤ |z|} s(j))` and polynomial coin length `coinPoly |z| = |z| ^ 2`
   that achieves **perfect completeness** (`acceptCount = 2 ^ |coins|`) on true instances given
   `Circuits.Boolean.familyAdvice`, and soundness error at most `1 / 3`
   (`3 * acceptCount ≤ 2 ^ |coins|`) on false instances against every advice string `u`.

## Encoding convention

An instance `(ψ, pos, vals, bitIdx)` where `ψ : QBF ℕ` has `L = (encQBF ψ).length`,
`toks₀ = (ψ.arithmetize (QBFProtocol.linVars ψ)).tokens`, `pos < toks₀.length` starts a prefix
`ArithQBF` subformula `e` of exact token length `h` (`1 ≤ h ≤ L * (L + 1)`),
`vals : List ℕ` has `vals.length = ψ.tokens.length` with every entry below
`p = QBFProtocol.modulus ψ`, and `bitIdx < QBFProtocol.width p`, is laid out in fixed-width
little-endian fields (`Cslib.BitString.lowBits`) and padded with `false` to exact length
`downwardQBFBase L + h` where `downwardQBFBase L := 32 * (L + 1) ^ 4`. Because
`downwardQBFBase L + L * (L + 1) < downwardQBFBase (L + 1)`, every bit-length `m` determines at
most one `(L, h)`; inactive lengths have empty slice (`slice m = fun _ => false`), and every
strict subformula `e'` of `e` has strictly smaller token length `h' < h`, placing its encoded
queries at strictly smaller length `downwardQBFBase L + h' < m`.

## Non-claims

This module proves `PSPACE`-hardness (and does not claim a `PSPACE` upper bound or unconditional
circuit lower bounds on its own); it is designed to discharge the `SelfCheckablePSPACE` interface
consumed by the Murray–Williams `NQP` Easy-Witness Lemma.

## Main definitions

* `Cslib.Complexity.downwardQBFBase`, `Cslib.Complexity.downwardQBFMaxTokens`:
  length-grading band parameters.
* `Cslib.Complexity.encodeDownwardQBF`: canonical fixed-width length-graded bitstring encoder.
* `Cslib.Complexity.downwardQBFValueLanguage`: the downward-self-reducible `PSPACE`-hard language.
* `Cslib.Complexity.downwardQBFVerifier`: polynomial-time Shamir instance-checking verifier.

## Main results

* `Cslib.Complexity.downwardQBFValueLanguage_pspaceHard`: `PSPACE`-hardness.
* `Cslib.Complexity.exists_smoothGrowth_downwardQBFValueLanguage`: linear downward self-reducibility
  at every length `m ≥ 1`.
* `Cslib.Complexity.computableInPolyTime_downwardQBFVerifier`: native `MultiTapeTM` polynomial time.
* `Cslib.Complexity.exists_selfCheck_downwardQBFValueLanguage`: perfect completeness and `≤ 1 / 3`
  soundness.

## References

* [A. Shamir, *IP = PSPACE*][Shamir1992]
* [A. Shen, *IP = SPACE: simplified proof*][Shen1992]
* [L. Trevisan and S. Vadhan, *Pseudorandomness and average-case complexity via uniform
  reductions*][TrevisanVadhan2007]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity.QBFProtocol
open Cslib.Complexity.QBFProtocol.Machine Turing.MultiTapeTM Polynomial

/-! ### 1. Length-grading parameters and arithmetic bounds -/

/-- Upper bound `L * (L + 1)` on the number of arithmetized tokens of a `QBF` whose `encQBF`
encoding has length `L`. -/
@[expose] def downwardQBFMaxTokens (L : ℕ) : ℕ := L * (L + 1)

/-- Upper bound `4 * L + 16` on `QBFProtocol.width (QBFProtocol.modulus ψ)` when
`(encQBF ψ).length = L`. -/
private def downwardQBFMaxWidth (L : ℕ) : ℕ := 4 * L + 16

/-- Fixed little-endian bit-width for the subformula offset `pos`. -/
private def downwardQBFPosWidth (L : ℕ) : ℕ := Nat.log 2 (downwardQBFMaxTokens L) + 1

/-- Fixed little-endian bit-width for the padded point coordinate table `vals`. -/
private def downwardQBFValsWidth (L : ℕ) : ℕ := L * downwardQBFMaxWidth L

/-- Fixed little-endian bit-width for the extracted bit position `bitIdx`. -/
private def downwardQBFBitWidth (L : ℕ) : ℕ := Nat.log 2 (downwardQBFMaxWidth L) + 1

/-- Unpadded fixed-width payload length for formulas with `(encQBF ψ).length = L`. -/
private def downwardQBFPayloadLen (L : ℕ) : ℕ :=
  L + downwardQBFPosWidth L + downwardQBFValsWidth L + downwardQBFBitWidth L

/-- Base bit-length `32 * (L + 1) ^ 4` for the length band of formulas with `(encQBF ψ).length = L`.
A subformula of token length `h` (`1 ≤ h ≤ downwardQBFMaxTokens L`) occupies exact bit-length
`downwardQBFBase L + h`. -/
@[expose] def downwardQBFBase (L : ℕ) : ℕ := 32 * (L + 1) ^ 4

private theorem downwardQBFPayloadLen_le_base (L : ℕ) :
    downwardQBFPayloadLen L ≤ downwardQBFBase L := by
  have hp : downwardQBFPosWidth L ≤ L * (L + 1) + 1 :=
    Nat.add_le_add_right (Nat.log_le_self 2 _) 1
  have hb : downwardQBFBitWidth L ≤ 4 * L + 17 :=
    Nat.add_le_add_right (Nat.log_le_self 2 _) 1
  have hpoly : L + (L * (L + 1) + 1) + L * (4 * L + 16) + (4 * L + 17) ≤ 32 * (L + 1) ^ 4 := by
    have h1 : 32 * (L + 1) ^ 4 =
        32 * L ^ 4 + 128 * L ^ 3 + 192 * L ^ 2 + 128 * L + 32 := by ring
    have h2 : L + (L * (L + 1) + 1) + L * (4 * L + 16) + (4 * L + 17) =
        5 * L ^ 2 + 22 * L + 18 := by ring
    omega
  unfold downwardQBFPayloadLen downwardQBFValsWidth downwardQBFMaxWidth downwardQBFBase
  omega

private theorem downwardQBFMaxWidth_le_base (L : ℕ) :
    downwardQBFMaxWidth L ≤ downwardQBFBase L := by
  have h1 : 32 * (L + 1) ^ 4 =
      32 * L ^ 4 + 128 * L ^ 3 + 192 * L ^ 2 + 128 * L + 32 := by ring
  unfold downwardQBFMaxWidth downwardQBFBase
  omega

theorem downwardQBFBase_add_maxTokens_lt_succ (L : ℕ) :
    downwardQBFBase L + downwardQBFMaxTokens L < downwardQBFBase (L + 1) := by
  have h1 : 32 * (L + 1 + 1) ^ 4 =
      32 * (L + 1) ^ 4 + 128 * (L + 1) ^ 3 + 192 * (L + 1) ^ 2 + 128 * (L + 1) + 32 := by ring
  have h2 : L * (L + 1) ≤ (L + 1) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_right _ (Nat.le_succ L)
  unfold downwardQBFBase downwardQBFMaxTokens
  omega

private theorem lt_downwardQBFBase (L : ℕ) : L < downwardQBFBase L := by
  have h1 : 32 * (L + 1) ^ 4 =
      32 * L ^ 4 + 128 * L ^ 3 + 192 * L ^ 2 + 128 * L + 32 := by ring
  unfold downwardQBFBase
  omega

private theorem downwardQBFBase_strictMono : StrictMono downwardQBFBase :=
  strictMono_nat_of_lt_succ fun L =>
    lt_of_le_of_lt (Nat.le_add_right _ _) (downwardQBFBase_add_maxTokens_lt_succ L)

theorem downwardQBFBand_unique {L₁ L₂ m : ℕ}
    (h1 : downwardQBFBase L₁ + 1 ≤ m ∧ m ≤ downwardQBFBase L₁ + downwardQBFMaxTokens L₁)
    (h2 : downwardQBFBase L₂ + 1 ≤ m ∧ m ≤ downwardQBFBase L₂ + downwardQBFMaxTokens L₂) :
    L₁ = L₂ := by
  rcases lt_trichotomy L₁ L₂ with hlt | rfl | hgt
  · have hstep := downwardQBFBase_add_maxTokens_lt_succ L₁
    have hmono : downwardQBFBase (L₁ + 1) ≤ downwardQBFBase L₂ :=
      downwardQBFBase_strictMono.monotone hlt
    omega
  · rfl
  · have hstep := downwardQBFBase_add_maxTokens_lt_succ L₂
    have hmono : downwardQBFBase (L₂ + 1) ≤ downwardQBFBase L₁ :=
      downwardQBFBase_strictMono.monotone hgt
    omega

private theorem findBand_eq_some_iff (m L : ℕ) :
    ((List.range m).find? fun k =>
        decide (downwardQBFBase k + 1 ≤ m) &&
          decide (m ≤ downwardQBFBase k + downwardQBFMaxTokens k)) = some L ↔
      downwardQBFBase L + 1 ≤ m ∧ m ≤ downwardQBFBase L + downwardQBFMaxTokens L := by
  constructor
  · intro h
    have hpred := List.find?_some h
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using hpred
  · rintro ⟨hlo, hhi⟩
    have hmem : L ∈ List.range m :=
      List.mem_range.mpr (lt_of_lt_of_le (lt_downwardQBFBase L) (by omega))
    have htrue : (decide (downwardQBFBase L + 1 ≤ m) &&
        decide (m ≤ downwardQBFBase L + downwardQBFMaxTokens L)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
    cases hf : (List.range m).find? (fun k =>
        decide (downwardQBFBase k + 1 ≤ m) &&
          decide (m ≤ downwardQBFBase k + downwardQBFMaxTokens k)) with
    | none =>
      exact absurd htrue (List.find?_eq_none.mp hf L hmem)
    | some k =>
      have hk := List.find?_some hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      rw [downwardQBFBand_unique hk ⟨hlo, hhi⟩]

/-! ### 2. Token arity, prefix span, and subformula structure -/

private def qbfTokenArity : QBF.Kind × ℕ → Option ℕ
  | (.var, _) => some 0
  | (.top, 0) => some 0
  | (.bot, 0) => some 0
  | (.not, 0) => some 1
  | (.and, 0) => some 2
  | (.or, 0) => some 2
  | (.ex, _) => some 1
  | (.all, _) => some 1
  | _ => none

private def arithTokenArity : ArithQBF.Kind × ℕ → Option ℕ
  | (.var, _) => some 0
  | (.top, 0) => some 0
  | (.bot, 0) => some 0
  | (.not, 0) => some 1
  | (.and, 0) => some 2
  | (.or, 0) => some 2
  | (.ex, _) => some 1
  | (.all, _) => some 1
  | (.lin, _) => some 1
  | _ => none

/-- Compute the exact token count of the first complete prefix expression in `toks`. -/
private def prefixSpanStep {α : Type} (arity : α → Option ℕ)
    (st : Option (ℕ × ℕ)) (t : α) : Option (ℕ × ℕ) :=
  match st with
  | none => none
  | some (0, cnt) => some (0, cnt)
  | some (p + 1, cnt) =>
    match arity t with
    | none => none
    | some a => some (p + a, cnt + 1)

private def prefixSpan {α : Type} (arity : α → Option ℕ) (toks : List α) : Option ℕ :=
  match toks.foldl (prefixSpanStep arity) (some (1, 0)) with
  | some (0, cnt) => some cnt
  | _ => none

private theorem foldl_prefixSpanStep_none {α : Type} (arity : α → Option ℕ) (toks : List α) :
    toks.foldl (prefixSpanStep arity) none = none := by
  induction toks with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem foldl_prefixSpanStep_zero {α : Type} (arity : α → Option ℕ) (cnt : ℕ)
    (toks : List α) :
    toks.foldl (prefixSpanStep arity) (some (0, cnt)) = some (0, cnt) := by
  induction toks with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem foldl_prefixSpanStep_qbf (φ : QBF ℕ) (p cnt : ℕ) :
    φ.tokens.foldl (prefixSpanStep qbfTokenArity) (some (p + 1, cnt)) =
      some (p, cnt + φ.tokens.length) := by
  induction φ generalizing p cnt with
  | var _ | top | bot => rfl
  | not φ ih =>
    simp only [QBF.tokens, List.foldl_cons, prefixSpanStep, qbfTokenArity, List.length_cons]
    simpa only [Nat.add_assoc, Nat.add_comm 1] using ih p (cnt + 1)
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [QBF.tokens, List.foldl_cons, List.foldl_append, prefixSpanStep, qbfTokenArity,
      List.length_cons, List.length_append]
    rw [show p + 2 = (p + 1) + 1 by omega, ih₁ (p + 1) (cnt + 1), ih₂ p _]
    congr 2; omega
  | ex _ φ ih | all _ φ ih =>
    simp only [QBF.tokens, List.foldl_cons, prefixSpanStep, qbfTokenArity, List.length_cons]
    simpa only [Nat.add_assoc, Nat.add_comm 1] using ih p (cnt + 1)

private theorem prefixSpan_qbf_tokens (φ : QBF ℕ) (rest : List (QBF.Kind × ℕ)) :
    prefixSpan qbfTokenArity (φ.tokens ++ rest) = some φ.tokens.length := by
  unfold prefixSpan
  rw [List.foldl_append, foldl_prefixSpanStep_qbf φ 0 0, foldl_prefixSpanStep_zero, Nat.zero_add]
  rfl

private theorem foldl_prefixSpanStep_arith (e : ArithQBF ℕ) (p cnt : ℕ) :
    e.tokens.foldl (prefixSpanStep arithTokenArity) (some (p + 1, cnt)) =
      some (p, cnt + e.tokens.length) := by
  induction e generalizing p cnt with
  | var _ | top | bot => rfl
  | not e ih =>
    simp only [ArithQBF.tokens, List.foldl_cons, prefixSpanStep, arithTokenArity, List.length_cons]
    simpa only [Nat.add_assoc, Nat.add_comm 1] using ih p (cnt + 1)
  | bin o e₁ e₂ ih₁ ih₂ =>
    cases o <;>
    · simp only [ArithQBF.tokens, List.foldl_cons, List.foldl_append, prefixSpanStep,
        arithTokenArity, List.length_cons, List.length_append]
      rw [show p + 2 = (p + 1) + 1 by omega, ih₁ (p + 1) (cnt + 1), ih₂ p _]
      congr 2; omega
  | op o _ e ih =>
    cases o <;>
    · simp only [ArithQBF.tokens, List.foldl_cons, prefixSpanStep, arithTokenArity,
        List.length_cons]
      simpa only [Nat.add_assoc, Nat.add_comm 1] using ih p (cnt + 1)

private theorem prefixSpan_arith_tokens (e : ArithQBF ℕ) (rest : List (ArithQBF.Kind × ℕ)) :
    prefixSpan arithTokenArity (e.tokens ++ rest) = some e.tokens.length := by
  unfold prefixSpan
  rw [List.foldl_append, foldl_prefixSpanStep_arith e 0 0, foldl_prefixSpanStep_zero, Nat.zero_add]
  rfl

/-- Generic Polish-prefix expression recovery from a terminating `prefixSpanStep` fold for any
token alphabet whose valid arities lie in `{0, 1, 2}`. -/
private theorem exists_of_foldl_prefixSpanStep {α Expr : Type}
    (arity : α → Option ℕ) (toTokens : Expr → List α)
    (hle2 : ∀ t a, arity t = some a → a ≤ 2)
    (mk0 : ∀ t, arity t = some 0 → ∃ e : Expr, toTokens e = [t])
    (mk1 : ∀ t, arity t = some 1 → ∀ e₁ : Expr, ∃ e : Expr, toTokens e = t :: toTokens e₁)
    (mk2 : ∀ t, arity t = some 2 → ∀ e₁ e₂ : Expr,
      ∃ e : Expr, toTokens e = t :: (toTokens e₁ ++ toTokens e₂)) :
    ∀ (n : ℕ) (toks : List α) (p cnt k : ℕ),
      toks.length ≤ n →
      toks.foldl (prefixSpanStep arity) (some (p + 1, cnt)) = some (0, k) →
      ∃ (e : Expr) (rest : List α),
        toks = toTokens e ++ rest ∧
        rest.foldl (prefixSpanStep arity) (some (p, cnt + (toTokens e).length)) =
          some (0, k) := by
  intro n
  induction n with
  | zero =>
    intro toks _ _ _ hlen h
    cases toks with
    | nil => cases h
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro toks p cnt k hlen h
    cases toks with
    | nil => cases h
    | cons t ts =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen
      simp only [List.foldl_cons, prefixSpanStep] at h
      cases ha : arity t with
      | none =>
        rw [ha, foldl_prefixSpanStep_none] at h
        cases h
      | some a =>
        rw [ha] at h
        have ha2 : a ≤ 2 := hle2 t a ha
        match a, ha, ha2 with
        | 0, ha, _ =>
          obtain ⟨e, he⟩ := mk0 t ha
          exact ⟨e, ts, by rw [he, List.singleton_append], by
            simpa only [he, List.length_singleton, Nat.add_zero] using h⟩
        | 1, ha, _ =>
          obtain ⟨e₁, rest, rfl, hrest⟩ := ih ts p (cnt + 1) k hlen h
          obtain ⟨e, he⟩ := mk1 t ha e₁
          exact ⟨e, rest, by rw [he, List.cons_append], by
            simpa only [he, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hrest⟩
        | 2, ha, _ =>
          obtain ⟨e₁, rest₁, rfl, hrest₁⟩ := ih ts (p + 1) (cnt + 1) k hlen h
          have hlen₁ : rest₁.length ≤ n := by rw [List.length_append] at hlen; omega
          obtain ⟨e₂, rest₂, rfl, hrest₂⟩ :=
            ih rest₁ p (cnt + 1 + (toTokens e₁).length) k hlen₁ hrest₁
          obtain ⟨e, he⟩ := mk2 t ha e₁ e₂
          exact ⟨e, rest₂, by rw [he, List.cons_append, List.append_assoc], by
            simpa only [he, List.length_cons, List.length_append,
              show cnt + 1 + (toTokens e₁).length + (toTokens e₂).length =
                cnt + ((toTokens e₁).length + (toTokens e₂).length + 1) by omega] using hrest₂⟩

private theorem exists_of_prefixSpan {α Expr : Type}
    (arity : α → Option ℕ) (toTokens : Expr → List α)
    (hle2 : ∀ t a, arity t = some a → a ≤ 2)
    (mk0 : ∀ t, arity t = some 0 → ∃ e : Expr, toTokens e = [t])
    (mk1 : ∀ t, arity t = some 1 → ∀ e₁ : Expr, ∃ e : Expr, toTokens e = t :: toTokens e₁)
    (mk2 : ∀ t, arity t = some 2 → ∀ e₁ e₂ : Expr,
      ∃ e : Expr, toTokens e = t :: (toTokens e₁ ++ toTokens e₂))
    {toks : List α} {k : ℕ} (h : prefixSpan arity toks = some k) :
    ∃ (e : Expr) (rest : List α), toks = toTokens e ++ rest ∧ (toTokens e).length = k := by
  unfold prefixSpan at h
  cases hf : toks.foldl (prefixSpanStep arity) (some (1, 0)) with
  | none => rw [hf] at h; cases h
  | some st =>
    rcases st with ⟨p, cnt⟩
    rw [hf] at h
    cases p with
    | succ _ => cases h
    | zero =>
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨e, rest, htok, hrest⟩ :=
        exists_of_foldl_prefixSpanStep arity toTokens hle2 mk0 mk1 mk2
          toks.length toks 0 0 cnt le_rfl hf
      rw [foldl_prefixSpanStep_zero, Option.some.injEq, Prod.mk.injEq, Nat.zero_add] at hrest
      exact ⟨e, rest, htok, hrest.2⟩

private theorem exists_qbf_of_prefixSpan_eq_length {toks : List (QBF.Kind × ℕ)}
    (h : prefixSpan qbfTokenArity toks = some toks.length) :
    ∃ φ : QBF ℕ, toks = φ.tokens := by
  obtain ⟨φ, rest, htok, hlen⟩ := exists_of_prefixSpan qbfTokenArity (fun φ : QBF ℕ => φ.tokens)
    (fun ⟨kd, v⟩ a ha => by cases kd <;> cases v <;> simp [qbfTokenArity] at ha <;> omega)
    (fun
      | (.var, v), _ => ⟨.var v, rfl⟩
      | (.top, 0), _ => ⟨.top, rfl⟩
      | (.bot, 0), _ => ⟨.bot, rfl⟩
      | (.top, _ + 1), ha | (.bot, _ + 1), ha | (.ex, _), ha | (.all, _), ha => by cases ha
      | (.not, v), ha | (.and, v), ha | (.or, v), ha => by cases v <;> cases ha)
    (fun
      | (.not, 0), _, e₁ => ⟨.not e₁, rfl⟩
      | (.ex, v), _, e₁ => ⟨.ex v e₁, rfl⟩
      | (.all, v), _, e₁ => ⟨.all v e₁, rfl⟩
      | (.var, _), ha, _ | (.not, _ + 1), ha, _ => by cases ha
      | (.top, v), ha, _ | (.bot, v), ha, _ | (.and, v), ha, _ | (.or, v), ha, _ => by
        cases v <;> cases ha)
    (fun
      | (.and, 0), _, e₁, e₂ => ⟨.and e₁ e₂, rfl⟩
      | (.or, 0), _, e₁, e₂ => ⟨.or e₁ e₂, rfl⟩
      | (.var, _), ha, _, _ | (.and, _ + 1), ha, _, _ | (.or, _ + 1), ha, _, _
      | (.ex, _), ha, _, _ | (.all, _), ha, _, _ => by cases ha
      | (.top, v), ha, _, _ | (.bot, v), ha, _, _ | (.not, v), ha, _, _ => by
        cases v <;> cases ha)
    h
  have hr : rest = [] := by
    have := congrArg List.length htok
    rw [List.length_append] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hr
  exact ⟨φ, by simpa only [List.append_nil] using htok⟩

private theorem exists_arith_of_prefixSpan {toks : List (ArithQBF.Kind × ℕ)} {k : ℕ}
    (h : prefixSpan arithTokenArity toks = some k) :
    ∃ (e : ArithQBF ℕ) (rest : List (ArithQBF.Kind × ℕ)),
      toks = e.tokens ++ rest ∧ e.tokens.length = k :=
  exists_of_prefixSpan arithTokenArity (fun e : ArithQBF ℕ => e.tokens)
    (fun ⟨kd, v⟩ a ha => by cases kd <;> cases v <;> simp [arithTokenArity] at ha <;> omega)
    (fun
      | (.var, v), _ => ⟨.var v, rfl⟩
      | (.top, 0), _ => ⟨.top, rfl⟩
      | (.bot, 0), _ => ⟨.bot, rfl⟩
      | (.top, _ + 1), ha | (.bot, _ + 1), ha
      | (.ex, _), ha | (.all, _), ha | (.lin, _), ha => by cases ha
      | (.not, v), ha | (.and, v), ha | (.or, v), ha => by cases v <;> cases ha)
    (fun
      | (.not, 0), _, e₁ => ⟨.not e₁, rfl⟩
      | (.ex, v), _, e₁ => ⟨.op .ex v e₁, rfl⟩
      | (.all, v), _, e₁ => ⟨.op .all v e₁, rfl⟩
      | (.lin, v), _, e₁ => ⟨.op .lin v e₁, rfl⟩
      | (.var, _), ha, _ | (.not, _ + 1), ha, _ => by cases ha
      | (.top, v), ha, _ | (.bot, v), ha, _ | (.and, v), ha, _ | (.or, v), ha, _ => by
        cases v <;> cases ha)
    (fun
      | (.and, 0), _, e₁, e₂ => ⟨.bin .and e₁ e₂, rfl⟩
      | (.or, 0), _, e₁, e₂ => ⟨.bin .or e₁ e₂, rfl⟩
      | (.var, _), ha, _, _ | (.and, _ + 1), ha, _, _ | (.or, _ + 1), ha, _, _
      | (.ex, _), ha, _, _ | (.all, _), ha, _, _ | (.lin, _), ha, _, _ => by cases ha
      | (.top, v), ha, _, _ | (.bot, v), ha, _, _ | (.not, v), ha, _, _ => by
        cases v <;> cases ha)
    h

private theorem length_arithTokens_pos (e : ArithQBF ℕ) : 0 < e.tokens.length := by
  cases e with
  | var _ | top | bot | not _ => simp [ArithQBF.tokens]
  | bin o _ _ => cases o <;> simp [ArithQBF.tokens]
  | op o _ _ => cases o <;> simp [ArithQBF.tokens]

private theorem ops_le_length_tokens (e : ArithQBF ℕ) : e.ops ≤ e.tokens.length := by
  induction e with
  | var _ | top | bot => simp [ArithQBF.ops, ArithQBF.tokens]
  | not _ ih => simp only [ArithQBF.ops, ArithQBF.tokens, List.length_cons]; omega
  | bin o _ _ ih₁ ih₂ =>
    cases o <;>
    · simp only [ArithQBF.ops, ArithQBF.tokens, List.length_cons, List.length_append]; omega
  | op o _ _ ih =>
    cases o <;>
    · simp only [ArithQBF.ops, ArithQBF.tokens, List.length_cons]; omega

/-- Subformula properties extracted from a suffix decomposition `(e₀.tokens ++ tail).drop pos`. -/
private theorem subformula_bounds_of_drop :
    ∀ (e₀ : ArithQBF ℕ) (tail : List (ArithQBF.Kind × ℕ)) (pos : ℕ)
      {e : ArithQBF ℕ} {rest : List (ArithQBF.Kind × ℕ)},
      pos < e₀.tokens.length →
      (e₀.tokens ++ tail).drop pos = e.tokens ++ rest →
      e.maxRoundDegree ≤ e₀.maxRoundDegree ∧
        e.tokens.length ≤ e₀.tokens.length ∧
        ∀ t ∈ e.tokens, t ∈ e₀.tokens := by
  intro e₀
  induction e₀ with
  | var v | top | bot =>
    intro tail pos e rest hpos hdrop
    have h0 : pos = 0 := by simp [ArithQBF.tokens] at hpos; omega
    subst h0
    simp only [List.drop_zero] at hdrop
    obtain ⟨rfl, _⟩ := ArithQBF.tokens_append_inj hdrop
    exact ⟨le_rfl, le_rfl, fun _ h => h⟩
  | not e₁ ih =>
    intro tail pos e rest hpos hdrop
    cases pos with
    | zero =>
      simp only [List.drop_zero] at hdrop
      obtain ⟨rfl, _⟩ := ArithQBF.tokens_append_inj hdrop
      exact ⟨le_rfl, le_rfl, fun _ h => h⟩
    | succ p =>
      simp only [ArithQBF.tokens, List.length_cons, Nat.succ_lt_succ_iff] at hpos
      simp only [ArithQBF.tokens, List.cons_append, List.drop_succ_cons] at hdrop
      obtain ⟨h1, h2, h3⟩ := ih tail p hpos hdrop
      exact ⟨h1, by simp [ArithQBF.tokens]; omega,
        fun t ht => List.mem_cons_of_mem _ (h3 t ht)⟩
  | bin o e₁ e₂ ih₁ ih₂ =>
    intro tail pos e rest hpos hdrop
    cases pos with
    | zero =>
      simp only [List.drop_zero] at hdrop
      obtain ⟨rfl, _⟩ := ArithQBF.tokens_append_inj hdrop
      exact ⟨le_rfl, le_rfl, fun _ h => h⟩
    | succ p =>
      have htk : (ArithQBF.bin o e₁ e₂).tokens =
          (match o with | .and => (.and, 0) | .or => (.or, 0)) :: (e₁.tokens ++ e₂.tokens) := by
        cases o <;> rfl
      rw [htk, List.length_cons, List.length_append, Nat.succ_lt_succ_iff] at hpos
      rw [htk, List.cons_append, List.drop_succ_cons, List.append_assoc] at hdrop
      by_cases hp : p < e₁.tokens.length
      · obtain ⟨h1, h2, h3⟩ := ih₁ (e₂.tokens ++ tail) p hp hdrop
        exact ⟨h1.trans (le_max_left _ _), by rw [htk]; simp; omega,
          fun t ht => by rw [htk]; exact List.mem_cons_of_mem _ (List.mem_append_left _ (h3 t ht))⟩
      · have hp2 : p - e₁.tokens.length < e₂.tokens.length := by omega
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append] at hdrop
        obtain ⟨h1, h2, h3⟩ := ih₂ tail (p - e₁.tokens.length) hp2 hdrop
        exact ⟨h1.trans (le_max_right _ _), by rw [htk]; simp; omega,
          fun t ht => by rw [htk]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (h3 t ht))⟩
  | op o v e₁ ih =>
    intro tail pos e rest hpos hdrop
    cases pos with
    | zero =>
      simp only [List.drop_zero] at hdrop
      obtain ⟨rfl, _⟩ := ArithQBF.tokens_append_inj hdrop
      exact ⟨le_rfl, le_rfl, fun _ h => h⟩
    | succ p =>
      have htk : (ArithQBF.op o v e₁).tokens =
          (match o with | .ex => (.ex, v) | .all => (.all, v) | .lin => (.lin, v)) ::
            e₁.tokens := by
        cases o <;> rfl
      rw [htk, List.length_cons, Nat.succ_lt_succ_iff] at hpos
      rw [htk, List.cons_append, List.drop_succ_cons] at hdrop
      obtain ⟨h1, h2, h3⟩ := ih tail p hpos hdrop
      exact ⟨h1.trans (le_max_right _ _), by rw [htk]; simp; omega,
        fun t ht => by rw [htk]; exact List.mem_cons_of_mem _ (h3 t ht)⟩

private theorem mem_linVars {ψ : QBF ℕ} {v : ℕ} (hv : v ∈ ψ.vars) : v ∈ linVars ψ := by
  unfold linVars
  induction ψ with
  | var w => simp_all [QBF.vars, QBF.tokens]
  | top | bot => simp_all [QBF.vars]
  | not φ ih => exact List.mem_cons_of_mem _ (ih hv)
  | and φ χ ihφ ihχ | or φ χ ihφ ihχ =>
    simpa only [QBF.tokens, List.map_cons, List.map_append, List.mem_cons, List.mem_append] using
      Or.inr ((List.mem_append.1 hv).imp ihφ ihχ)
  | ex w φ ih | all w φ ih =>
    simpa only [QBF.tokens, List.map_cons, List.mem_cons] using (List.mem_cons.1 hv).imp id ih

private theorem snd_mem_linVars_of_mem_arithTokens (ψ : QBF ℕ) {t : ArithQBF.Kind × ℕ}
    (ht : t ∈ (ψ.arithmetize (linVars ψ)).tokens)
    (hk : t.1 = .var ∨ t.1 = .ex ∨ t.1 = .all ∨ t.1 = .lin) :
    t.2 ∈ linVars ψ := by
  rw [QBF.tokens_arithmetize, List.mem_flatMap] at ht
  obtain ⟨qt, hqt, hmem⟩ := ht
  unfold QBF.expandToken at hmem
  rw [List.mem_append] at hmem
  rcases hmem with hlin | hsingle
  · split_ifs at hlin
    · rw [List.mem_map] at hlin
      obtain ⟨x, hx, rfl⟩ := hlin
      exact hx
    · cases hlin
  · rw [List.mem_singleton] at hsingle
    subst hsingle
    exact List.mem_map.mpr ⟨qt, hqt, rfl⟩

private theorem length_arithTokens_le (ψ : QBF ℕ) :
    (ψ.arithmetize (linVars ψ)).tokens.length ≤
      ψ.tokens.length * (ψ.tokens.length + 1) := by
  rw [QBF.tokens_arithmetize, List.length_flatMap]
  have hxs : (linVars ψ).length = ψ.tokens.length := List.length_map ..
  have hle : ∀ t ∈ ψ.tokens, (QBF.expandToken (linVars ψ) t).length ≤ ψ.tokens.length + 1 := by
    intro t _
    unfold QBF.expandToken
    rw [List.length_append, List.length_singleton]
    split_ifs <;> simp [hxs]
  calc (ψ.tokens.map (fun t => (QBF.expandToken (linVars ψ) t).length)).sum
      ≤ ψ.tokens.length * (ψ.tokens.length + 1) := by
        simpa only [smul_eq_mul, List.length_map] using
          List.sum_le_length_nsmul (ψ.tokens.map fun t => (QBF.expandToken (linVars ψ) t).length)
            (ψ.tokens.length + 1) (fun a ha => by
              obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
              exact hle t ht)

private theorem length_arithTokens_le_maxTokens (ψ : QBF ℕ) :
    (ψ.arithmetize (linVars ψ)).tokens.length ≤ downwardQBFMaxTokens (encQBF ψ).length := by
  have hs : ψ.tokens.length ≤ (encQBF ψ).length := by
    have := three_mul_length_tokens_le ψ; omega
  exact (length_arithTokens_le ψ).trans (Nat.mul_le_mul hs (Nat.add_le_add_right hs 1))

private theorem modulus_le_bound (ψ : QBF ℕ) :
    modulus ψ ≤ 24 * ((encQBF ψ).length + 1) ^ 3 := by
  have hs : ψ.tokens.length ≤ (encQBF ψ).length := by
    have := three_mul_length_tokens_le ψ; omega
  have hfg : modulus ψ ≤ 2 * primeBound ψ := Nat.findGreatest_le _
  have hp : 2 * primeBound ψ = 24 * ψ.tokens.length ^ 2 * (ψ.tokens.length + 1) := by
    unfold primeBound; ring
  have h1 : ψ.tokens.length ^ 2 * (ψ.tokens.length + 1) ≤ ((encQBF ψ).length + 1) ^ 3 := by
    have hsq : ψ.tokens.length ^ 2 ≤ ((encQBF ψ).length + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    calc ψ.tokens.length ^ 2 * (ψ.tokens.length + 1)
        ≤ ((encQBF ψ).length + 1) ^ 2 * ((encQBF ψ).length + 1) :=
          Nat.mul_le_mul hsq (Nat.add_le_add_right hs 1)
      _ = ((encQBF ψ).length + 1) ^ 3 := by ring
  calc modulus ψ ≤ 2 * primeBound ψ := hfg
    _ = 24 * (ψ.tokens.length ^ 2 * (ψ.tokens.length + 1)) := by rw [hp]; ring
    _ ≤ 24 * ((encQBF ψ).length + 1) ^ 3 := Nat.mul_le_mul_left 24 h1

private theorem width_modulus_lt_maxWidth (ψ : QBF ℕ) :
    width (modulus ψ) < downwardQBFMaxWidth (encQBF ψ).length := by
  set L := (encQBF ψ).length
  have hpow : ∀ k : ℕ, 24 * (k + 1) ^ 3 < 2 ^ (4 * k + 15) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hcube : (k + 2) ^ 3 ≤ 8 * (k + 1) ^ 3 := by
        have : 8 * (k + 1) ^ 3 = (2 * (k + 1)) ^ 3 := by ring
        rw [this]
        exact Nat.pow_le_pow_left (by omega) 3
      calc 24 * (k + 1 + 1) ^ 3 = 24 * (k + 2) ^ 3 := rfl
        _ ≤ 24 * (8 * (k + 1) ^ 3) := Nat.mul_le_mul_left 24 hcube
        _ = 8 * (24 * (k + 1) ^ 3) := by ring
        _ < 8 * 2 ^ (4 * k + 15) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ ≤ 16 * 2 ^ (4 * k + 15) := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ (4 * (k + 1) + 15) := by
            rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add,
              show 4 + (4 * k + 15) = 4 * (k + 1) + 15 by omega]
  have hlt : modulus ψ < 2 ^ (4 * L + 15) := (modulus_le_bound ψ).trans_lt (hpow L)
  have hpos : 0 < modulus ψ := (prime_modulus ψ).1.pos
  have hlog : Nat.log 2 (modulus ψ) < 4 * L + 15 := Nat.log_lt_of_lt_pow hpos.ne' hlt
  unfold width downwardQBFMaxWidth
  omega

/-! ### 3. Point lookup and update (handling duplicate names in `linVars`) -/

private def updateVals (xs vals : List ℕ) (x z : ℕ) : List ℕ :=
  (xs.zip vals).map fun q => if q.1 == x then z else q.2

private theorem length_updateVals {xs vals : List ℕ} (hlen : vals.length = xs.length) (x z : ℕ) :
    (updateVals xs vals x z).length = xs.length := by
  simp [updateVals, hlen]

private theorem lt_of_mem_updateVals {xs vals : List ℕ} {x z p : ℕ}
    (hvals : ∀ v ∈ vals, v < p) (hz : z < p) :
    ∀ v ∈ updateVals xs vals x z, v < p := by
  intro v hv
  rw [updateVals, List.mem_map] at hv
  obtain ⟨q, hq, rfl⟩ := hv
  split_ifs
  · exact hz
  · exact hvals q.2 (List.of_mem_zip hq).2

private theorem lookupPt_cons (q : ℕ × ℕ) (pt : List (ℕ × ℕ)) (w : ℕ) :
    lookupPt (q :: pt) w = if q.1 = w then q.2 else lookupPt pt w := by
  unfold lookupPt
  by_cases h : q.1 = w <;> simp [h]

private theorem lookupPt_zip_updateVals {xs vals : List ℕ} (hlen : vals.length = xs.length)
    (x z w : ℕ) :
    lookupPt (xs.zip (updateVals xs vals x z)) w =
      if w = x then (if x ∈ xs then z else 0) else lookupPt (xs.zip vals) w := by
  induction xs generalizing vals with
  | nil => simp [updateVals, lookupPt]
  | cons a xs ih =>
    cases vals with
    | nil => simp at hlen
    | cons b vals =>
      have hlen' : vals.length = xs.length := by simpa using hlen
      simp only [updateVals, List.zip_cons_cons, List.map_cons, lookupPt_cons]
      rw [show ((xs.zip vals).map fun q => if (q.1 == x) = true then z else q.2) =
          updateVals xs vals x z from rfl, ih hlen']
      by_cases hax : a = x
      · subst hax
        by_cases haw : a = w
        · simp_all
        · have hwa : w ≠ a := fun h => haw h.symm
          simp_all
      · have hxa : x ≠ a := Ne.symm hax
        by_cases haw : a = w <;> by_cases hwx : w = x <;> simp_all

private def modulusOfTokens (toks : List (QBF.Kind × ℕ)) : ℕ :=
  bertrandPrime (12 * toks.length ^ 2 * (toks.length + 1))

private theorem modulusOfTokens_tokens (ψ : QBF ℕ) :
    modulusOfTokens ψ.tokens = modulus ψ := rfl

private theorem computableInPolyTime_modulusOfTokens :
    ComputableInPolyTime modulusOfTokens (encList TQBF.encToken) encUnary := by
  unfold modulusOfTokens
  exact ComputableInPolyTime.unary_bertrandPrime (by fun_prop)

private def ptFun (p : ℕ) (xs vals : List ℕ) : ℕ → ZMod p :=
  fun w => (lookupPt (xs.zip vals) w : ZMod p)

private theorem ptFun_updateVals {p : ℕ} {xs vals : List ℕ} (hlen : vals.length = xs.length)
    {x : ℕ} (hx : x ∈ xs) (z : ℕ) :
    ptFun p xs (updateVals xs vals x z) = Function.update (ptFun p xs vals) x (z : ZMod p) := by
  funext w
  unfold ptFun
  rw [lookupPt_zip_updateVals hlen x z w]
  by_cases hwx : w = x
  · subst hwx; simp [hx]
  · simp [hwx]

/-! ### 4. Canonical fixed-width encoding, decoding, and `downwardQBFValueLanguage` -/

/-- Raw fixed-width bitstring layout of `(qbfToks, pos, vals, bitIdx)` padded to length
`downwardQBFBase L + h` where `L = (encList TQBF.encToken qbfToks).length`. -/
private def encodeDownwardQBFRaw (qbfToks : List (QBF.Kind × ℕ)) (pos : ℕ)
    (vals : List ℕ) (bitIdx h : ℕ) : List Bool :=
  let qbfWord := encList TQBF.encToken qbfToks
  let L := qbfWord.length
  let p := modulusOfTokens qbfToks
  let w := width p
  let valsRaw := vals.flatMap fun v => BitString.lowBits w v
  qbfWord ++
    BitString.lowBits (downwardQBFPosWidth L) pos ++
    (valsRaw ++ List.replicate (downwardQBFValsWidth L - valsRaw.length) false) ++
    BitString.lowBits (downwardQBFBitWidth L) bitIdx ++
    List.replicate (downwardQBFBase L + h - downwardQBFPayloadLen L) false

/-- Canonical fixed-width length-graded bitstring encoding of `(ψ, pos, vals, bitIdx)` padded to
`downwardQBFBase (encQBF ψ).length + h`. -/
def encodeDownwardQBF (ψ : QBF ℕ) (pos : ℕ) (vals : List ℕ)
    (bitIdx h : ℕ) : List Bool :=
  encodeDownwardQBFRaw ψ.tokens pos vals bitIdx h

private theorem length_encodeDownwardQBFRaw {qbfToks : List (QBF.Kind × ℕ)} {pos : ℕ}
    {vals : List ℕ} {bitIdx h : ℕ}
    (hv : vals.length * width (modulusOfTokens qbfToks) ≤
      downwardQBFValsWidth (encList TQBF.encToken qbfToks).length) :
    (encodeDownwardQBFRaw qbfToks pos vals bitIdx h).length =
      downwardQBFBase (encList TQBF.encToken qbfToks).length + h := by
  set L := (encList TQBF.encToken qbfToks).length
  set w := width (modulusOfTokens qbfToks)
  have hvr : (vals.flatMap fun v => BitString.lowBits w v).length = vals.length * w := by
    simp [List.length_flatMap, BitString.length_lowBits]
  have hpay := downwardQBFPayloadLen_le_base L
  simp only [encodeDownwardQBFRaw, List.length_append, BitString.length_lowBits,
    List.length_replicate, downwardQBFPayloadLen] at hpay ⊢
  rw [hvr]
  change L + downwardQBFPosWidth L +
      (vals.length * w + (downwardQBFValsWidth L - vals.length * w)) +
      downwardQBFBitWidth L +
      (downwardQBFBase L + h -
        (L + downwardQBFPosWidth L + downwardQBFValsWidth L + downwardQBFBitWidth L)) =
    downwardQBFBase L + h
  have hv' : vals.length * w ≤ downwardQBFValsWidth L := hv
  omega

/-- Decoded components of a valid `downwardQBFValueLanguage` instance. -/
private structure DecodedQBF where
  qbfLen : ℕ
  span : ℕ
  qbfToks : List (QBF.Kind × ℕ)
  pos : ℕ
  vals : List ℕ
  bitIdx : ℕ
  deriving DecidableEq

private enc_structure encDecodedQBF : DecodedQBF where
  qbfLen : encUnary,
  span : encUnary,
  qbfToks : (encList TQBF.encToken),
  pos : encUnary,
  vals : (encList encUnary),
  bitIdx : encUnary

private def kindOfIndex : ℕ → Option QBF.Kind
  | 0 => some .var
  | 1 => some .top
  | 2 => some .bot
  | 3 => some .not
  | 4 => some .and
  | 5 => some .or
  | 6 => some .ex
  | 7 => some .all
  | _ => none

private theorem kindOfIndex_kindIndex (k : QBF.Kind) : kindOfIndex (TQBF.kindIndex k) = some k := by
  cases k <;> rfl

private theorem computableInPolyTime_kindOfIndex :
    ComputableInPolyTime kindOfIndex encUnary (encOption TQBF.encKind) := by
  open ComputableInPolyTime in
  have h : kindOfIndex = fun n =>
      if n == 0 then some .var
      else if n == 1 then some .top
      else if n == 2 then some .bot
      else if n == 3 then some .not
      else if n == 4 then some .and
      else if n == 5 then some .or
      else if n == 6 then some .ex
      else if n == 7 then some .all
      else none := by
    funext n
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl
  rw [h]
  fun_prop

private def partialDecoderQBFKind : PartialDecoder TQBF.encKind :=
  let uDec := PartialDecoder.ofDecoder Decoder.unary
  PartialDecoder.checked
    (fun word => (uDec.decode word).bind kindOfIndex)
    (fun k => by
      change (uDec.decode (encUnary (TQBF.kindIndex k))).bind kindOfIndex = some k
      rw [uDec.decode_enc, Option.bind_some, kindOfIndex_kindIndex])
    (by
      have hu := uDec.computable
      exact (ComputableInPolyTime.optionElimWithInput hu (ComputableInPolyTime.const none)
        (computableInPolyTime_kindOfIndex.comp (.snd _ _))).of_enc_eq fun word => by
          cases uDec.decode word <;> rfl)

private def partialDecoderQBFTokens : PartialDecoder (encList TQBF.encToken) :=
  PartialDecoder.list
    (PartialDecoder.pair partialDecoderQBFKind (PartialDecoder.ofDecoder Decoder.nat))

private def readBoundedLowBits (cap : ℕ) (bits : List Bool) : ℕ :=
  BitString.boundedBinaryValue cap bits.reverse

private theorem readBoundedLowBits_eq {cap x w : ℕ} (hx : x < 2 ^ w) (hcap : x ≤ cap) :
    readBoundedLowBits cap (BitString.lowBits w x) = x := by
  rw [readBoundedLowBits, BitString.boundedBinaryValue_eq, ← ofBits_reverse, List.reverse_reverse,
    ofBits, ← BitString.lsbValue_eq_foldr_bit, BitString.lsbValue_lowBits hx,
    Nat.min_eq_right hcap]

private def allFalse (bs : List Bool) : Bool := bs.all (!·)

private theorem allFalse_eq_true_iff (bs : List Bool) :
    allFalse bs = true ↔ bs = List.replicate bs.length false := by
  unfold allFalse
  rw [List.all_eq_true]
  constructor
  · intro h
    refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
    have hb := h bs[i] (List.getElem_mem hi₁)
    simp only [Bool.not_eq_true'] at hb
    simp [hb]
  · intro h b hb
    rw [h, List.mem_replicate] at hb
    simp [hb.2]

private def decodeDownwardQBFStage2 (z : List Bool) (L : ℕ)
    (qbfToks : List (QBF.Kind × ℕ)) : Option DecodedQBF :=
  let h := z.length - downwardQBFBase L
  if prefixSpan qbfTokenArity qbfToks == some qbfToks.length then
    let s := qbfToks.length
    let xs := qbfToks.map Prod.snd
    let p := modulusOfTokens qbfToks
    let w := width p
    let arithToks := qbfToks.flatMap (QBF.expandToken xs)
    let offPos := L
    let offVals := offPos + downwardQBFPosWidth L
    let offBit := offVals + downwardQBFValsWidth L
    let offPad := offBit + downwardQBFBitWidth L
    let posBits := (z.drop offPos).take (downwardQBFPosWidth L)
    let valsBits := (z.drop offVals).take (downwardQBFValsWidth L)
    let bitBits := (z.drop offBit).take (downwardQBFBitWidth L)
    let padBits := z.drop offPad
    let pos := readBoundedLowBits (downwardQBFMaxTokens L) posBits
    let vals := (List.range s).map fun i =>
      readBoundedLowBits p ((valsBits.drop (i * w)).take w)
    let bitIdx := readBoundedLowBits (downwardQBFMaxWidth L) bitBits
    if decide (pos < arithToks.length) &&
        (prefixSpan arithTokenArity (arithToks.drop pos) == some h) &&
        (vals.all fun v => decide (v < p)) &&
        allFalse (valsBits.drop (s * w)) &&
        decide (bitIdx < w) &&
        allFalse padBits then
      some ⟨L, h, qbfToks, pos, vals, bitIdx⟩
    else none
  else none

private def decodeDownwardQBF (z : List Bool) : Option DecodedQBF :=
  let m := z.length
  match (List.range m).find? fun k =>
      decide (downwardQBFBase k + 1 ≤ m) &&
        decide (m ≤ downwardQBFBase k + downwardQBFMaxTokens k) with
  | none => none
  | some L =>
    match partialDecoderQBFTokens.decode (z.take L) with
    | none => none
    | some qbfToks => decodeDownwardQBFStage2 z L qbfToks

private theorem decodeDownwardQBF_encode {ψ : QBF ℕ} {pos : ℕ} {vals : List ℕ}
    {bitIdx : ℕ} {e : ArithQBF ℕ} {rest : List (ArithQBF.Kind × ℕ)}
    (hpos : pos < (ψ.arithmetize (linVars ψ)).tokens.length)
    (hdrop : (ψ.arithmetize (linVars ψ)).tokens.drop pos = e.tokens ++ rest)
    (hvals_len : vals.length = ψ.tokens.length)
    (hvals_lt : ∀ v ∈ vals, v < modulus ψ)
    (hbit : bitIdx < width (modulus ψ)) :
    decodeDownwardQBF (encodeDownwardQBF ψ pos vals bitIdx e.tokens.length) =
      some ⟨(encQBF ψ).length, e.tokens.length, ψ.tokens, pos, vals, bitIdx⟩ := by
  set L := (encQBF ψ).length
  set s := ψ.tokens.length
  set p := modulus ψ
  set w := width p
  set h := e.tokens.length
  have hs_le : s ≤ L := by have := three_mul_length_tokens_le ψ; omega
  have hw_lt : w < downwardQBFMaxWidth L := width_modulus_lt_maxWidth ψ
  have hv_le : vals.length * w ≤ downwardQBFValsWidth L := by
    rw [hvals_len, downwardQBFValsWidth]
    exact Nat.mul_le_mul hs_le hw_lt.le
  set z := encodeDownwardQBF ψ pos vals bitIdx h
  have hz_len : z.length = downwardQBFBase L + h := length_encodeDownwardQBFRaw hv_le
  have hh_pos : 1 ≤ h := length_arithTokens_pos e
  have hh_le : h ≤ downwardQBFMaxTokens L := by
    have hsub := (subformula_bounds_of_drop (ψ.arithmetize (linVars ψ)) [] pos hpos
      (by simpa only [List.append_nil] using hdrop)).2.1
    exact hsub.trans (length_arithTokens_le_maxTokens ψ)
  have hband : ((List.range z.length).find? fun k =>
      decide (downwardQBFBase k + 1 ≤ z.length) &&
        decide (z.length ≤ downwardQBFBase k + downwardQBFMaxTokens k)) = some L :=
    (findBand_eq_some_iff z.length L).mpr (by omega)
  have hvr_len : (vals.flatMap fun v => BitString.lowBits w v).length = s * w := by
    simp [List.length_flatMap, BitString.length_lowBits, hvals_len]
  have hqbf_len : (encList TQBF.encToken ψ.tokens).length = L := rfl
  have hp_raw : modulusOfTokens ψ.tokens = p := rfl
  have hpos_len : (BitString.lowBits (downwardQBFPosWidth L) pos).length =
      downwardQBFPosWidth L := BitString.length_lowBits _ _
  have hvals_field_len : ((vals.flatMap fun v => BitString.lowBits w v) ++
      List.replicate (downwardQBFValsWidth L - s * w) false).length = downwardQBFValsWidth L := by
    rw [List.length_append, hvr_len, List.length_replicate]
    rw [hvals_len] at hv_le
    omega
  have hbit_len : (BitString.lowBits (downwardQBFBitWidth L) bitIdx).length =
      downwardQBFBitWidth L := BitString.length_lowBits _ _
  have hslice_qbf : z.take L = encList TQBF.encToken ψ.tokens := by
    simp only [z, encodeDownwardQBF, encodeDownwardQBFRaw, List.append_assoc, hqbf_len]
    rw [List.take_append_of_le_length (by rw [hqbf_len]), List.take_of_length_le (by rw [hqbf_len])]
  have hslice_pos : (z.drop L).take (downwardQBFPosWidth L) =
      BitString.lowBits (downwardQBFPosWidth L) pos := by
    simp only [z, encodeDownwardQBF, encodeDownwardQBFRaw, List.append_assoc, hqbf_len]
    rw [List.drop_left' hqbf_len, List.take_append_of_le_length hpos_len.ge,
      List.take_of_length_le hpos_len.le]
  have hslice_vals : (z.drop (L + downwardQBFPosWidth L)).take (downwardQBFValsWidth L) =
      (vals.flatMap fun v => BitString.lowBits w v) ++
        List.replicate (downwardQBFValsWidth L - s * w) false := by
    simp only [z, encodeDownwardQBF, encodeDownwardQBFRaw, List.append_assoc, hqbf_len, hp_raw]
    rw [← List.drop_drop, List.drop_left' hqbf_len, List.drop_left' hpos_len, hvr_len]
    rw [← List.append_assoc (vals.flatMap _), List.take_append_of_le_length hvals_field_len.ge,
      List.take_of_length_le hvals_field_len.le]
  have hslice_bit : (z.drop (L + downwardQBFPosWidth L + downwardQBFValsWidth L)).take
      (downwardQBFBitWidth L) = BitString.lowBits (downwardQBFBitWidth L) bitIdx := by
    simp only [z, encodeDownwardQBF, encodeDownwardQBFRaw, List.append_assoc, hqbf_len, hp_raw]
    rw [← List.drop_drop, ← List.drop_drop, List.drop_left' hqbf_len, List.drop_left' hpos_len,
      hvr_len, ← List.append_assoc (vals.flatMap _), List.drop_left' hvals_field_len,
      List.take_append_of_le_length hbit_len.ge, List.take_of_length_le hbit_len.le]
  have hslice_pad : z.drop (L + downwardQBFPosWidth L + downwardQBFValsWidth L +
      downwardQBFBitWidth L) =
      List.replicate (downwardQBFBase L + h - downwardQBFPayloadLen L) false := by
    simp only [z, encodeDownwardQBF, encodeDownwardQBFRaw, List.append_assoc, hqbf_len, hp_raw]
    rw [← List.drop_drop, ← List.drop_drop, ← List.drop_drop, List.drop_left' hqbf_len,
      List.drop_left' hpos_len, hvr_len, ← List.append_assoc (vals.flatMap _),
      List.drop_left' hvals_field_len, List.drop_left' hbit_len]
  have hpos_le : pos ≤ downwardQBFMaxTokens L :=
    hpos.le.trans (length_arithTokens_le_maxTokens ψ)
  have hpos_lt2 : pos < 2 ^ downwardQBFPosWidth L :=
    hpos_le.trans_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two _)
  have hpos_dec : readBoundedLowBits (downwardQBFMaxTokens L)
      (BitString.lowBits (downwardQBFPosWidth L) pos) = pos :=
    readBoundedLowBits_eq hpos_lt2 hpos_le
  have hbit_lt2 : bitIdx < 2 ^ downwardQBFBitWidth L :=
    hw_lt.trans (Nat.lt_pow_succ_log_self Nat.one_lt_two _) |> fun h' => hbit.trans h'
  have hbit_dec : readBoundedLowBits (downwardQBFMaxWidth L)
      (BitString.lowBits (downwardQBFBitWidth L) bitIdx) = bitIdx :=
    readBoundedLowBits_eq hbit_lt2 (hbit.le.trans hw_lt.le)
  have hvals_dec : ((List.range s).map fun i =>
      readBoundedLowBits p
        ((((vals.flatMap fun v => BitString.lowBits w v) ++
          List.replicate (downwardQBFValsWidth L - s * w) false).drop (i * w)).take w)) = vals := by
    refine List.ext_getElem (by simp [hvals_len]) fun i hi₁ hi₂ => ?_
    rw [List.getElem_map, List.getElem_range]
    have hchunk : (((vals.flatMap fun v => BitString.lowBits w v) ++
        List.replicate (downwardQBFValsWidth L - s * w) false).drop (i * w)).take w =
        BitString.lowBits w vals[i] := by
      have hpre : ((vals.take i).flatMap fun v => BitString.lowBits w v).length = i * w := by
        simp [List.length_flatMap, BitString.length_lowBits, Nat.min_eq_left (Nat.le_of_lt hi₂)]
      have hsplit : vals = vals.take i ++ vals[i] :: vals.drop (i + 1) := by
        simpa only [List.getElem_cons_drop] using (List.take_append_drop i vals).symm
      conv_lhs => rw [hsplit]
      rw [List.flatMap_append, List.flatMap_cons, List.append_assoc, List.append_assoc,
        List.drop_left' hpre, List.take_append_of_le_length (by rw [BitString.length_lowBits]),
        List.take_of_length_le (by rw [BitString.length_lowBits])]
    rw [hchunk]
    have hv_p : vals[i] < p := hvals_lt vals[i] (List.getElem_mem hi₂)
    exact readBoundedLowBits_eq (hv_p.trans (Nat.lt_pow_succ_log_self Nat.one_lt_two p)) hv_p.le
  have hvals_pad : allFalse (((vals.flatMap fun v => BitString.lowBits w v) ++
      List.replicate (downwardQBFValsWidth L - s * w) false).drop (s * w)) = true := by
    rw [List.drop_left' hvr_len, allFalse_eq_true_iff, List.length_replicate]
  have hpad_ok : allFalse
      (List.replicate (downwardQBFBase L + h - downwardQBFPayloadLen L) false) = true := by
    rw [allFalse_eq_true_iff, List.length_replicate]
  have hps_qbf : prefixSpan qbfTokenArity ψ.tokens = some ψ.tokens.length := by
    simpa only [List.append_nil] using prefixSpan_qbf_tokens ψ []
  have harith_eq : ψ.tokens.flatMap (QBF.expandToken (ψ.tokens.map Prod.snd)) =
      (ψ.arithmetize (linVars ψ)).tokens := (QBF.tokens_arithmetize (linVars ψ) ψ).symm
  have hps_arith : prefixSpan arithTokenArity
      ((ψ.arithmetize (linVars ψ)).tokens.drop pos) = some h := by
    rw [hdrop, prefixSpan_arith_tokens]
  unfold decodeDownwardQBF decodeDownwardQBFStage2
  dsimp only
  rw [hband]
  dsimp only
  rw [hz_len, Nat.add_sub_cancel_left, hslice_qbf, partialDecoderQBFTokens.decode_enc]
  dsimp only
  rw [hps_qbf]
  simp only [beq_self_eq_true, ↓reduceIte, modulusOfTokens_tokens, hslice_pos, hslice_vals,
    hslice_bit, hslice_pad, hpos_dec, hbit_dec, hpad_ok, harith_eq, hpos, decide_true,
    Bool.true_and, hps_arith]
  dsimp only [s, p, w] at hvals_dec hvals_pad hbit ⊢
  simp only [hvals_dec, hvals_pad, hbit, decide_true, Bool.and_true]
  split_ifs with hc
  · rfl
  · exact absurd (List.all_eq_true.mpr fun v hv => decide_eq_true (hvals_lt v hv)) hc

private theorem decodeDownwardQBF_sound {z : List Bool} {d : DecodedQBF}
    (hd : decodeDownwardQBF z = some d) :
    ∃ (ψ : QBF ℕ) (e : ArithQBF ℕ) (rest : List (ArithQBF.Kind × ℕ)),
      d.qbfToks = ψ.tokens ∧
      d.qbfLen = (encQBF ψ).length ∧
      z.length = downwardQBFBase d.qbfLen + d.span ∧
      1 ≤ d.span ∧ d.span ≤ downwardQBFMaxTokens d.qbfLen ∧
      d.pos < (ψ.arithmetize (linVars ψ)).tokens.length ∧
      (ψ.arithmetize (linVars ψ)).tokens.drop d.pos = e.tokens ++ rest ∧
      e.tokens.length = d.span ∧
      d.vals.length = ψ.tokens.length ∧
      (∀ v ∈ d.vals, v < modulus ψ) ∧
      d.bitIdx < width (modulus ψ) ∧
      z = encodeDownwardQBF ψ d.pos d.vals d.bitIdx d.span := by
  unfold decodeDownwardQBF decodeDownwardQBFStage2 at hd
  dsimp only at hd
  cases hf : (List.range z.length).find? (fun k =>
      decide (downwardQBFBase k + 1 ≤ z.length) &&
        decide (z.length ≤ downwardQBFBase k + downwardQBFMaxTokens k)) with
  | none => rw [hf] at hd; cases hd
  | some L =>
    rw [hf] at hd; dsimp only at hd
    have hband := (findBand_eq_some_iff z.length L).mp hf
    cases hdec : partialDecoderQBFTokens.decode (z.take L) with
    | none => rw [hdec] at hd; cases hd
    | some qbfToks =>
      rw [hdec] at hd; dsimp only at hd
      have hqbf_eq : encList TQBF.encToken qbfToks = z.take L :=
        (partialDecoderQBFTokens.decode_eq_some_iff _ _).mp hdec
      split_ifs at hd with hps hok
      · simp only [Option.some.injEq] at hd
        subst hd
        simp only [beq_iff_eq] at hps
        obtain ⟨ψ, rfl⟩ := exists_qbf_of_prefixSpan_eq_length hps
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hok
        obtain ⟨⟨⟨⟨⟨hpos, harith_ps⟩, hvals_all⟩, hvals_pad⟩, hbit⟩, hpad_ok⟩ := hok
        have harith_eq : ψ.tokens.flatMap (QBF.expandToken (ψ.tokens.map Prod.snd)) =
            (ψ.arithmetize (linVars ψ)).tokens := (QBF.tokens_arithmetize (linVars ψ) ψ).symm
        rw [harith_eq] at hpos harith_ps
        obtain ⟨e, rest, hdrop, helen⟩ := exists_arith_of_prefixSpan harith_ps
        have hL_eq : L = (encQBF ψ).length := by
          rw [encQBF_apply, hqbf_eq, List.length_take_of_le (by
            have := lt_downwardQBFBase L; omega)]
        set s := ψ.tokens.length
        set p := modulus ψ
        set w := width p
        have hvals_len : ((List.range s).map fun i =>
            readBoundedLowBits p
              ((((z.drop (L + downwardQBFPosWidth L)).take (downwardQBFValsWidth L)).drop
                (i * w)).take w)).length = s := by simp
        have hvals_lt : ∀ v ∈ ((List.range s).map fun i =>
            readBoundedLowBits p
              ((((z.drop (L + downwardQBFPosWidth L)).take (downwardQBFValsWidth L)).drop
                (i * w)).take w)), v < p := hvals_all
        have hz_eq : z = encodeDownwardQBF ψ
            (readBoundedLowBits (downwardQBFMaxTokens L)
              ((z.drop L).take (downwardQBFPosWidth L)))
            ((List.range s).map fun i =>
              readBoundedLowBits p
                ((((z.drop (L + downwardQBFPosWidth L)).take (downwardQBFValsWidth L)).drop
                  (i * w)).take w))
            (readBoundedLowBits (downwardQBFMaxWidth L)
              ((z.drop (L + downwardQBFPosWidth L + downwardQBFValsWidth L)).take
                (downwardQBFBitWidth L)))
            (z.length - downwardQBFBase L) := by
          have hpay_le : downwardQBFPayloadLen L ≤ z.length :=
            (downwardQBFPayloadLen_le_base L).trans (by omega)
          have hlow_eq : ∀ {cap W : ℕ} (bs : List Bool), bs.length = W →
              readBoundedLowBits cap bs < cap →
              BitString.lowBits W (readBoundedLowBits cap bs) = bs := by
            intro cap W bs hbs hlt
            have hob : ofBits bs = readBoundedLowBits cap bs := by
              rw [readBoundedLowBits, BitString.boundedBinaryValue_eq, ← ofBits_reverse,
                List.reverse_reverse] at hlt ⊢
              exact (Nat.min_eq_right (by omega)).symm
            rw [← hob, ← hbs]
            refine List.ext_getElem (by simp [BitString.length_lowBits]) fun i hi₁ hi₂ => ?_
            simp only [BitString.lowBits, List.getElem_map, List.getElem_range]
            clear hlt hob hbs hi₁
            induction bs generalizing i with
            | nil => cases hi₂
            | cons b bs ih =>
              cases i with
              | zero => simp [ofBits]
              | succ i =>
                simp only [ofBits, List.foldr_cons, Nat.testBit_bit_succ, List.getElem_cons_succ]
                exact ih i (Nat.lt_of_succ_lt_succ hi₂)
          have hpos_bs : ((z.drop L).take (downwardQBFPosWidth L)).length =
              downwardQBFPosWidth L := by
            rw [List.length_take_of_le]
            simp only [List.length_drop, downwardQBFPayloadLen] at hpay_le ⊢
            omega
          have hpos_cap : readBoundedLowBits (downwardQBFMaxTokens L)
              ((z.drop L).take (downwardQBFPosWidth L)) < downwardQBFMaxTokens L := by
            have := hpos.trans_le (hL_eq ▸ length_arithTokens_le_maxTokens ψ); exact this
          have hbit_bs : ((z.drop (L + downwardQBFPosWidth L + downwardQBFValsWidth L)).take
              (downwardQBFBitWidth L)).length = downwardQBFBitWidth L := by
            rw [List.length_take_of_le]
            simp only [List.length_drop, downwardQBFPayloadLen] at hpay_le ⊢
            omega
          have hbit_cap : readBoundedLowBits (downwardQBFMaxWidth L)
              ((z.drop (L + downwardQBFPosWidth L + downwardQBFValsWidth L)).take
                (downwardQBFBitWidth L)) < downwardQBFMaxWidth L :=
            hbit.trans (hL_eq ▸ width_modulus_lt_maxWidth ψ)
          set vb := (z.drop (L + downwardQBFPosWidth L)).take (downwardQBFValsWidth L)
          have hvb_len : vb.length = downwardQBFValsWidth L := by
            rw [List.length_take_of_le]
            simp only [List.length_drop, downwardQBFPayloadLen] at hpay_le ⊢
            omega
          have hsw_le : s * w ≤ downwardQBFValsWidth L := by
            have hs_le : s ≤ L := by have := three_mul_length_tokens_le ψ; omega
            have hw_lt := hL_eq ▸ width_modulus_lt_maxWidth ψ
            rw [downwardQBFValsWidth]; exact Nat.mul_le_mul hs_le hw_lt.le
          have hvb_eq : ((List.range s).map fun i =>
              readBoundedLowBits p ((vb.drop (i * w)).take w)).flatMap
                (fun v => BitString.lowBits w v) = vb.take (s * w) := by
            have hgen : ∀ k ≤ s,
                ((List.range k).map fun i =>
                  readBoundedLowBits p ((vb.drop (i * w)).take w)).flatMap
                    (fun v => BitString.lowBits w v) = vb.take (k * w) := by
              intro k hk
              induction k with
              | zero => simp
              | succ k ih =>
                rw [List.range_succ, List.map_append, List.flatMap_append, List.map_singleton,
                  List.flatMap_singleton, ih (Nat.le_of_succ_le hk)]
                have hchunk_len : ((vb.drop (k * w)).take w).length = w := by
                  rw [List.length_take_of_le]
                  rw [List.length_drop, hvb_len]
                  have : (k + 1) * w ≤ s * w := Nat.mul_le_mul_right w hk
                  rw [Nat.succ_mul] at this; omega
                have hchunk_lt : readBoundedLowBits p ((vb.drop (k * w)).take w) < p :=
                  hvals_lt _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
                rw [hlow_eq _ hchunk_len hchunk_lt, Nat.succ_mul, ← List.take_add]
            exact hgen s le_rfl
          have hvb_full : (((List.range s).map fun i =>
              readBoundedLowBits p ((vb.drop (i * w)).take w)).flatMap
                (fun v => BitString.lowBits w v) ++
              List.replicate (downwardQBFValsWidth L -
                (((List.range s).map fun i =>
                  readBoundedLowBits p ((vb.drop (i * w)).take w)).flatMap
                    (fun v => BitString.lowBits w v)).length) false) = vb := by
            rw [hvb_eq, List.length_take_of_le (by rw [hvb_len]; exact hsw_le)]
            have hpad := (allFalse_eq_true_iff _).mp hvals_pad
            rw [List.length_drop, hvb_len] at hpad
            exact (congrArg (vb.take (s * w) ++ ·) hpad.symm).trans (List.take_append_drop _ _)
          have hpad_full : List.replicate
              (downwardQBFBase L + (z.length - downwardQBFBase L) - downwardQBFPayloadLen L)
              false = z.drop (L + downwardQBFPosWidth L + downwardQBFValsWidth L +
                downwardQBFBitWidth L) := by
            have hpad := (allFalse_eq_true_iff _).mp hpad_ok
            rw [List.length_drop] at hpad
            simpa only [downwardQBFPayloadLen,
              Nat.add_sub_cancel' (by omega : downwardQBFBase L ≤ z.length)] using hpad.symm
          simp only [encodeDownwardQBF, encodeDownwardQBFRaw]
          rw [show (encList TQBF.encToken ψ.tokens).length = L from hL_eq.symm]
          rw [hqbf_eq, hlow_eq _ hpos_bs hpos_cap]
          have hvb_full' : (((List.range s).map fun i =>
              readBoundedLowBits p ((vb.drop (i * w)).take w)).flatMap
                (fun v => BitString.lowBits w v) ++
              List.replicate (downwardQBFValsWidth L -
                (((List.range s).map fun i =>
                  readBoundedLowBits p ((vb.drop (i * w)).take w)).flatMap
                    (fun v => BitString.lowBits w v)).length) false) = vb := hvb_full
          rw [show modulusOfTokens ψ.tokens = p from rfl, hvb_full', hlow_eq _ hbit_bs hbit_cap,
            hpad_full]
          simp only [List.append_assoc, vb]
          rw [show z.drop (L + downwardQBFPosWidth L + downwardQBFValsWidth L +
                downwardQBFBitWidth L) =
              (z.drop (L + downwardQBFPosWidth L + downwardQBFValsWidth L)).drop
                (downwardQBFBitWidth L) from (List.drop_drop ..).symm,
            List.take_append_drop,
            show z.drop (L + downwardQBFPosWidth L + downwardQBFValsWidth L) =
              (z.drop (L + downwardQBFPosWidth L)).drop (downwardQBFValsWidth L)
              from (List.drop_drop ..).symm,
            List.take_append_drop,
            show z.drop (L + downwardQBFPosWidth L) =
              (z.drop L).drop (downwardQBFPosWidth L) from (List.drop_drop ..).symm,
            List.take_append_drop, List.take_append_drop]
        refine ⟨ψ, e, rest, rfl, hL_eq, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega, hpos, hdrop, helen, hvals_len, hvals_lt, hbit, hz_eq⟩

/-- **The downward-self-reducible, Shamir instance-checkable `PSPACE`-hard language.**
A bitstring `z` belongs to `downwardQBFValueLanguage` iff it is the canonical fixed-width
length-graded encoding `encodeDownwardQBF ψ pos vals bitIdx e.tokens.length` of a prefix
`ArithQBF` subformula `e` of `ψ.arithmetize (QBFProtocol.linVars ψ)` whose evaluation modulo
`QBFProtocol.modulus ψ` at `ptFun (modulus ψ) (linVars ψ) vals` has bit `bitIdx` equal to `true`. -/
@[expose] def downwardQBFValueLanguage : Language Bool :=
  {z | ∃ (ψ : QBF ℕ) (pos : ℕ) (vals : List ℕ) (bitIdx : ℕ)
      (e : ArithQBF ℕ) (rest : List (ArithQBF.Kind × ℕ)),
      pos < (ψ.arithmetize (linVars ψ)).tokens.length ∧
      (ψ.arithmetize (linVars ψ)).tokens.drop pos = e.tokens ++ rest ∧
      vals.length = ψ.tokens.length ∧
      (∀ v ∈ vals, v < modulus ψ) ∧
      bitIdx < width (modulus ψ) ∧
      z = encodeDownwardQBF ψ pos vals bitIdx e.tokens.length ∧
      (e.eval fun w => (lookupPt ((linVars ψ).zip vals) w : ZMod (modulus ψ))).val.testBit bitIdx =
        true}

theorem mem_downwardQBFValueLanguage_encode_iff {ψ : QBF ℕ} {pos : ℕ} {vals : List ℕ}
    {bitIdx : ℕ} {e : ArithQBF ℕ} {rest : List (ArithQBF.Kind × ℕ)}
    (hpos : pos < (ψ.arithmetize (linVars ψ)).tokens.length)
    (hdrop : (ψ.arithmetize (linVars ψ)).tokens.drop pos = e.tokens ++ rest)
    (hvals_len : vals.length = ψ.tokens.length)
    (hvals_lt : ∀ v ∈ vals, v < modulus ψ)
    (hbit : bitIdx < width (modulus ψ)) :
    encodeDownwardQBF ψ pos vals bitIdx e.tokens.length ∈ downwardQBFValueLanguage ↔
      (e.eval fun w => (lookupPt ((linVars ψ).zip vals) w : ZMod (modulus ψ))).val.testBit bitIdx =
        true := by
  constructor
  · rintro ⟨ψ', pos', vals', bitIdx', e', rest', hpos', hdrop', hvlen', hvlt', hbit', heq, hval⟩
    have h1 := decodeDownwardQBF_encode hpos hdrop hvals_len hvals_lt hbit
    have h2 := decodeDownwardQBF_encode hpos' hdrop' hvlen' hvlt' hbit'
    rw [← heq, h1, Option.some.injEq] at h2
    have hψ : ψ' = ψ := QBF.tokens_injective (by
      have := congrArg DecodedQBF.qbfToks h2; exact this.symm)
    subst hψ
    have hp : pos' = pos := (congrArg DecodedQBF.pos h2).symm
    have hv : vals' = vals := (congrArg DecodedQBF.vals h2).symm
    have hb : bitIdx' = bitIdx := (congrArg DecodedQBF.bitIdx h2).symm
    subst hp; subst hv; subst hb
    rw [hdrop] at hdrop'
    obtain ⟨rfl, _⟩ := ArithQBF.tokens_append_inj hdrop'
    exact hval
  · intro hval
    exact ⟨ψ, pos, vals, bitIdx, e, rest, hpos, hdrop, hvals_len, hvals_lt, hbit, rfl, hval⟩

private theorem notMem_downwardQBFValueLanguage_of_decode_none {z : List Bool}
    (h : decodeDownwardQBF z = none) : z ∉ downwardQBFValueLanguage := by
  rintro ⟨ψ, pos, vals, bitIdx, e, rest, hpos, hdrop, hvlen, hvlt, hbit, rfl, _⟩
  rw [decodeDownwardQBF_encode hpos hdrop hvlen hvlt hbit] at h
  cases h

theorem slice_downwardQBFValueLanguage_eq_false_of_inactive {m : ℕ}
    (h : ∀ L, ¬ (downwardQBFBase L + 1 ≤ m ∧ m ≤ downwardQBFBase L + downwardQBFMaxTokens L)) :
    downwardQBFValueLanguage.slice m = fun _ => false := by
  funext x
  rw [Bool.eq_false_iff]
  intro htrue
  rw [Language.slice_eq_true_iff] at htrue
  obtain ⟨ψ, pos, vals, bitIdx, e, rest, hpos, hdrop, hvlen, hvlt, hbit, heq, _⟩ := htrue
  have hd := decodeDownwardQBF_encode hpos hdrop hvlen hvlt hbit
  rw [← heq] at hd
  obtain ⟨_, _, _, _, _, hzlen, h1, h2, _⟩ := decodeDownwardQBF_sound hd
  rw [List.length_ofFn] at hzlen
  dsimp only at hzlen h1 h2
  exact h (encQBF ψ).length ⟨by omega, by omega⟩

/-! ### 5. `ComputableInPolyTime` for encoding, decoding, and `PSPACE`-hardness -/


private theorem pt_binary_eq :
    ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) (encProd encNat encNat) encBool :=
  (ComputableInPolyTime.fst encNat encNat).decide_eq' (ComputableInPolyTime.snd encNat encNat)

private theorem pt_option_beq {α : Type} [DecidableEq α] (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : Option α × Option α => p.1 == p.2)
      (encProd (encOption enc) (encOption enc)) encBool :=
  ((ComputableInPolyTime.fst (encOption enc) (encOption enc)).decide_eq'
    (ComputableInPolyTime.snd (encOption enc) (encOption enc))).of_enc_eq fun p =>
      congrArg encBool (by by_cases h : p.1 = p.2 <;> simp [h])

private theorem pt_bitsTake {γ : Type} {encIn : γ ↪ List Bool}
    {count : γ → ℕ} {list : γ → List Bool}
    (hcount : ComputableInPolyTime count encIn encUnary)
    (hlist : ComputableInPolyTime list encIn encBits) :
    ComputableInPolyTime (fun a => (list a).take (count a)) encIn encBits :=
  ComputableInPolyTime.bitsTakeWithInput hlist hcount

private theorem pt_bitsDrop {γ : Type} {encIn : γ ↪ List Bool}
    {count : γ → ℕ} {list : γ → List Bool}
    (hcount : ComputableInPolyTime count encIn encUnary)
    (hlist : ComputableInPolyTime list encIn encBits) :
    ComputableInPolyTime (fun a => (list a).drop (count a)) encIn encBits :=
  ComputableInPolyTime.bitsDropWithInput hlist hcount

private theorem pt_bitsTakeWhileTrue {γ : Type} {encIn : γ ↪ List Bool}
    {list : γ → List Bool} (hlist : ComputableInPolyTime list encIn encBits) :
    ComputableInPolyTime (fun a => (list a).takeWhile (· == true)) encIn encBits :=
  ComputableInPolyTime.listToBits.comp
    (ComputableInPolyTime.takeWhileWithInput (ComputableInPolyTime.bitsToList.comp hlist)
      ((ComputableInPolyTime.of_finite fun b : Bool => b == true).comp (.snd _ _)))

private theorem computableInPolyTime_maxTokens :
    ComputableInPolyTime downwardQBFMaxTokens encUnary encUnary := by
  unfold downwardQBFMaxTokens; fun_prop

private theorem computableInPolyTime_maxWidth :
    ComputableInPolyTime downwardQBFMaxWidth encUnary encUnary := by
  unfold downwardQBFMaxWidth; fun_prop

private theorem computableInPolyTime_posWidth :
    ComputableInPolyTime downwardQBFPosWidth encUnary encUnary := by
  open ComputableInPolyTime in
  have hlog : ComputableInPolyTime (fun L => Nat.log 2 (downwardQBFMaxTokens L))
      encUnary encUnary :=
    binary_log_two.comp (unary_to_binary.comp computableInPolyTime_maxTokens)
  unfold downwardQBFPosWidth
  exact unary_add.comp (hlog.prod (const 1))

private theorem computableInPolyTime_valsWidth :
    ComputableInPolyTime downwardQBFValsWidth encUnary encUnary := by
  unfold downwardQBFValsWidth
  exact ComputableInPolyTime.unary_mul.comp
    (ComputableInPolyTime.id'.prod computableInPolyTime_maxWidth)

private theorem computableInPolyTime_bitWidth :
    ComputableInPolyTime downwardQBFBitWidth encUnary encUnary := by
  open ComputableInPolyTime in
  have hlog : ComputableInPolyTime (fun L => Nat.log 2 (downwardQBFMaxWidth L))
      encUnary encUnary :=
    binary_log_two.comp (unary_to_binary.comp computableInPolyTime_maxWidth)
  unfold downwardQBFBitWidth
  exact unary_add.comp (hlog.prod (const 1))

private theorem computableInPolyTime_payloadLen :
    ComputableInPolyTime downwardQBFPayloadLen encUnary encUnary := by
  open ComputableInPolyTime in
  unfold downwardQBFPayloadLen
  have h1 := unary_add.comp (id'.prod computableInPolyTime_posWidth)
  have h2 := unary_add.comp (h1.prod computableInPolyTime_valsWidth)
  exact unary_add.comp (h2.prod computableInPolyTime_bitWidth)

private theorem computableInPolyTime_base :
    ComputableInPolyTime downwardQBFBase encUnary encUnary := by
  open ComputableInPolyTime in
  have hs : ComputableInPolyTime (fun L => L + 1) encUnary encUnary :=
    unary_add.comp (id'.prod (const 1))
  have hsq : ComputableInPolyTime (fun L => (L + 1) * (L + 1)) encUnary encUnary :=
    unary_mul.comp (hs.prod hs)
  have hq : ComputableInPolyTime (fun L => ((L + 1) * (L + 1)) * ((L + 1) * (L + 1)))
      encUnary encUnary := unary_mul.comp (hsq.prod hsq)
  exact (unary_mul.comp ((const 32).prod hq)).of_enc_eq fun L =>
    congrArg encUnary (by unfold downwardQBFBase; dsimp only [Function.comp_apply]; ring)

private theorem computableInPolyTime_arithTokens :
    ComputableInPolyTime
      (fun toks : List (QBF.Kind × ℕ) => toks.flatMap (QBF.expandToken (toks.map Prod.snd)))
      (encList TQBF.encToken) (encList encArithToken) := by
  open ComputableInPolyTime in
  have hq : ComputableInPolyTime QBF.Kind.isQuantifier TQBF.encKind encBool := of_finite _
  have ha : ComputableInPolyTime QBF.Kind.arith TQBF.encKind (encFinEnum ArithQBF.Kind) :=
    of_finite _
  have hl : ComputableInPolyTime (fun _ : (List (QBF.Kind × ℕ) × (QBF.Kind × ℕ)) × ℕ =>
      ArithQBF.Kind.lin)
      (encProd (encProd (encList TQBF.encToken) TQBF.encToken) encNat)
      (encFinEnum ArithQBF.Kind) := const _
  have hexp : ComputableInPolyTime
      (fun p : List (QBF.Kind × ℕ) × (QBF.Kind × ℕ) => QBF.expandToken (p.1.map Prod.snd) p.2)
      (encProd (encList TQBF.encToken) TQBF.encToken) (encList encArithToken) := by
    unfold QBF.expandToken
    have hxs : ComputableInPolyTime (fun p : List (QBF.Kind × ℕ) × (QBF.Kind × ℕ) =>
        p.1.map Prod.snd) (encProd (encList TQBF.encToken) TQBF.encToken) (encList encNat) := by
      fun_prop
    have hmap : ComputableInPolyTime
        (fun p : List (QBF.Kind × ℕ) × (QBF.Kind × ℕ) =>
          (p.1.map Prod.snd).map fun x => (ArithQBF.Kind.lin, x))
        (encProd (encList TQBF.encToken) TQBF.encToken) (encList encArithToken) :=
      mapWithInput hxs (hl.prod (.snd _ _))
    have hcond : ComputableInPolyTime
        (fun p : List (QBF.Kind × ℕ) × (QBF.Kind × ℕ) => p.2.1.isQuantifier)
        (encProd (encList TQBF.encToken) TQBF.encToken) encBool :=
      hq.comp ((fst TQBF.encKind encNat).comp (.snd _ _))
    have hpre := hcond.ite hmap (const [])
    have hsng : ComputableInPolyTime
        (fun p : List (QBF.Kind × ℕ) × (QBF.Kind × ℕ) => [(p.2.1.arith, p.2.2)])
        (encProd (encList TQBF.encToken) TQBF.encToken) (encList encArithToken) :=
      cons' ((ha.comp ((fst TQBF.encKind encNat).comp (.snd _ _))).prod
        ((snd TQBF.encKind encNat).comp (.snd _ _))) (const [])
    exact listAppend' hpre hsng
  exact flatMapWithInput id' hexp

private theorem computableInPolyTime_prefixSpan {α : Type} {enc : α ↪ List Bool}
    {arity : α → Option ℕ} (har : ComputableInPolyTime arity enc (encOption encUnary))
    (hbar : ∀ t a, arity t = some a → a ≤ 2) :
    ComputableInPolyTime (prefixSpan arity) (encList enc) (encOption encUnary) := by
  open ComputableInPolyTime in
  let encSt := encOption (encProd encUnary encUnary)
  have hstep : ComputableInPolyTime
      (fun q : Option (ℕ × ℕ) × α => prefixSpanStep arity q.1 q.2)
      (encProd encSt enc) encSt := by
    have heq : (fun q : Option (ℕ × ℕ) × α => prefixSpanStep arity q.1 q.2) = fun q =>
        q.1.elim none fun st =>
          if st.1 == 0 then some (0, st.2)
          else (arity q.2).elim none fun a => some ((st.1 - 1) + a, st.2 + 1) := by
      funext ⟨st, t⟩
      rcases st with _ | ⟨p, cnt⟩
      · rfl
      · cases p <;> simp [prefixSpanStep]
        cases arity t <;> rfl
    rw [heq]
    have hinner : ComputableInPolyTime
        (fun r : (Option (ℕ × ℕ) × α) × (ℕ × ℕ) =>
          if r.2.1 == 0 then some (0, r.2.2)
          else (arity r.1.2).elim none fun a => some ((r.2.1 - 1) + a, r.2.2 + 1))
        (encProd (encProd encSt enc) (encProd encUnary encUnary)) encSt := by
      have har_r := har.comp
        ((snd encSt enc).comp (fst (encProd encSt enc) (encProd encUnary encUnary)))
      let encR := encProd (encProd encSt enc) (encProd encUnary encUnary)
      have hr21 : ComputableInPolyTime
          (fun r : (Option (ℕ × ℕ) × α) × (ℕ × ℕ) => r.2.1) encR encUnary :=
        (fst encUnary encUnary).comp (snd (encProd encSt enc) (encProd encUnary encUnary))
      have hr22 : ComputableInPolyTime
          (fun r : (Option (ℕ × ℕ) × α) × (ℕ × ℕ) => r.2.2) encR encUnary :=
        (snd encUnary encUnary).comp (snd (encProd encSt enc) (encProd encUnary encUnary))
      have hpair2 : ComputableInPolyTime
          (fun x : ((Option (ℕ × ℕ) × α) × (ℕ × ℕ)) × ℕ => ((x.1.2.1 - 1) + x.2, x.1.2.2 + 1))
          (encProd encR encUnary) (encProd encUnary encUnary) :=
        (unary_add.comp ((unary_sub.comp ((hr21.comp (.fst _ _)).prod (const 1))).prod
          (.snd _ _))).prod
          (unary_add.comp ((hr22.comp (.fst _ _)).prod (const 1)))
      have hbr2 : ComputableInPolyTime
          (fun r : (Option (ℕ × ℕ) × α) × (ℕ × ℕ) =>
            (arity r.1.2).elim none fun a => some ((r.2.1 - 1) + a, r.2.2 + 1))
          encR encSt :=
        har_r.optionElimWithInput (const none)
          ((optionSome (encProd encUnary encUnary)).comp hpair2)
      have hcond0 : ComputableInPolyTime
          (fun r : (Option (ℕ × ℕ) × α) × (ℕ × ℕ) => r.2.1 == 0) encR encBool :=
        (unary_decide_eq hr21 (const 0)).of_enc_eq fun r =>
          congrArg encBool (by by_cases h : r.2.1 = 0 <;> simp [h])
      exact hcond0.ite
        ((optionSome (encProd encUnary encUnary)).comp ((const 0).prod hr22)) hbr2
    exact (fst encSt enc).optionElimWithInput (const none) hinner
  have hgrowth : ∀ (st : Option (ℕ × ℕ)) (t : α),
      (encSt (prefixSpanStep arity st t)).length ≤ (encSt st).length + 6 := by
    intro st t
    rcases st with _ | ⟨p, cnt⟩
    · simp [prefixSpanStep, encSt]
    · cases p with
      | zero => simp [prefixSpanStep, encSt]
      | succ p =>
        simp only [prefixSpanStep]
        cases ha : arity t with
        | none =>
          simp only [encSt, encOption_none, encOption_some, List.length_cons, List.length_nil]
          omega
        | some a =>
          have ha2 := hbar t a ha
          simp only [encSt, encOption_some, List.length_cons, length_encProd, encUnary_apply,
            List.length_replicate]
          omega
  have hfold : ComputableInPolyTime
      (fun toks : List α => toks.foldl (prefixSpanStep arity) (some (1, 0)))
      (encList enc) encSt :=
    foldl_of_bounded_growth id' (const (some (1, 0))) hstep (growth := 6) hgrowth
  have hout : prefixSpan arity = fun toks =>
      (toks.foldl (prefixSpanStep arity) (some (1, 0))).elim none fun st =>
        if st.1 == 0 then some st.2 else none := by
    funext toks
    unfold prefixSpan
    cases toks.foldl (prefixSpanStep arity) (some (1, 0)) with
    | none => rfl
    | some st => rcases st with ⟨p, cnt⟩; cases p <;> rfl
  rw [hout]
  have hcond_out : ComputableInPolyTime
      (fun r : List α × (ℕ × ℕ) => r.2.1 == 0)
      (encProd (encList enc) (encProd encUnary encUnary)) encBool :=
    (unary_decide_eq ((fst encUnary encUnary).comp (.snd _ _)) (const 0)).of_enc_eq fun r =>
      congrArg encBool (by by_cases h : r.2.1 = 0 <;> simp [h])
  exact hfold.optionElimWithInput (const none)
    (hcond_out.ite ((optionSome encUnary).comp ((snd encUnary encUnary).comp (.snd _ _)))
      (const none))

private theorem computableInPolyTime_qbfTokenArity :
    ComputableInPolyTime qbfTokenArity TQBF.encToken (encOption encUnary) := by
  open ComputableInPolyTime in
  have hk : ComputableInPolyTime
      (fun k : QBF.Kind => match k with
        | .var | .top | .bot => 0
        | .not | .ex | .all => 1
        | .and | .or => 2) TQBF.encKind encUnary := of_finite _
  have hneeds : ComputableInPolyTime
      (fun k : QBF.Kind => match k with
        | .top | .bot | .not | .and | .or => true
        | .var | .ex | .all => false) TQBF.encKind encBool := of_finite _
  have hz : ComputableInPolyTime (fun t : QBF.Kind × ℕ => !(t.2 == 0)) TQBF.encToken encBool := by
    have h0 := pt_binary_eq.comp ((snd TQBF.encKind encNat).prod (const 0))
    exact bool_not.comp (h0.of_enc_eq fun t =>
      congrArg encBool (by by_cases h : t.2 = 0 <;> simp [h]))
  exact ((bool_and.comp ((hneeds.comp (fst TQBF.encKind encNat)).prod hz)).ite
    (const none) ((optionSome encUnary).comp (hk.comp (fst TQBF.encKind encNat)))).of_enc_eq
      fun ⟨k, v⟩ => congrArg (encOption encUnary) (by cases k <;> cases v <;> rfl)

private theorem computableInPolyTime_arithTokenArity :
    ComputableInPolyTime arithTokenArity encArithToken (encOption encUnary) := by
  open ComputableInPolyTime in
  have hk : ComputableInPolyTime
      (fun k : ArithQBF.Kind => match k with
        | .var | .top | .bot => 0
        | .not | .ex | .all | .lin => 1
        | .and | .or => 2) (encFinEnum ArithQBF.Kind) encUnary := of_finite _
  have hneeds : ComputableInPolyTime
      (fun k : ArithQBF.Kind => match k with
        | .top | .bot | .not | .and | .or => true
        | .var | .ex | .all | .lin => false) (encFinEnum ArithQBF.Kind) encBool := of_finite _
  have hz : ComputableInPolyTime (fun t : ArithQBF.Kind × ℕ => !(t.2 == 0))
      encArithToken encBool := by
    have h0 := pt_binary_eq.comp ((snd (encFinEnum ArithQBF.Kind) encNat).prod (const 0))
    exact bool_not.comp (h0.of_enc_eq fun t =>
      congrArg encBool (by by_cases h : t.2 = 0 <;> simp [h]))
  exact ((bool_and.comp ((hneeds.comp (fst (encFinEnum ArithQBF.Kind) encNat)).prod hz)).ite
    (const none)
    ((optionSome encUnary).comp (hk.comp (fst (encFinEnum ArithQBF.Kind) encNat)))).of_enc_eq
      fun ⟨k, v⟩ => congrArg (encOption encUnary) (by cases k <;> cases v <;> rfl)

private theorem computableInPolyTime_encodeDownwardQBFRaw {γ : Type} {encIn : γ ↪ List Bool}
    {toks : γ → List (QBF.Kind × ℕ)} {pos : γ → ℕ} {vals : γ → List ℕ}
    {bitIdx h : γ → ℕ}
    (htoks : ComputableInPolyTime toks encIn (encList TQBF.encToken))
    (hpos : ComputableInPolyTime pos encIn encUnary)
    (hvals : ComputableInPolyTime vals encIn (encList encUnary))
    (hbit : ComputableInPolyTime bitIdx encIn encUnary)
    (hh : ComputableInPolyTime h encIn encUnary) :
    ComputableInPolyTime (fun a => encodeDownwardQBFRaw (toks a) (pos a) (vals a) (bitIdx a) (h a))
      encIn encBits := by
  open ComputableInPolyTime in
  have hqw : ComputableInPolyTime (fun a => encList TQBF.encToken (toks a)) encIn encBits :=
    (of_eq (f := encList TQBF.encToken) (encOut := encBits) fun _ => rfl).comp htoks
  have hL : ComputableInPolyTime (fun a => (encList TQBF.encToken (toks a)).length)
      encIn encUnary := length_bits.comp hqw
  have hp : ComputableInPolyTime (fun a => modulusOfTokens (toks a)) encIn encUnary :=
    computableInPolyTime_modulusOfTokens.comp htoks
  have hw : ComputableInPolyTime (fun a => width (modulusOfTokens (toks a))) encIn encUnary :=
    computableInPolyTime_width hp
  have hposB : ComputableInPolyTime
      (fun a => BitString.lowBits (downwardQBFPosWidth (encList TQBF.encToken (toks a)).length)
        (pos a)) encIn encBits :=
    bitsLow (computableInPolyTime_posWidth.comp hL) (unary_to_binary.comp hpos)
  have hvr : ComputableInPolyTime
      (fun a => (vals a).flatMap fun v => BitString.lowBits (width (modulusOfTokens (toks a))) v)
      encIn encBits :=
    flatMapToBitsWithInput hvals
      (bitsLow (hw.comp (.fst _ _)) (unary_to_binary.comp (.snd _ _)))
  have hvpad : ComputableInPolyTime
      (fun a => List.replicate
        (downwardQBFValsWidth (encList TQBF.encToken (toks a)).length -
          ((vals a).flatMap fun v => BitString.lowBits (width (modulusOfTokens (toks a))) v).length)
        false) encIn encBits :=
    (bitsReplicate false).comp
      (unary_sub.comp ((computableInPolyTime_valsWidth.comp hL).prod (length_bits.comp hvr)))
  have hbitB : ComputableInPolyTime
      (fun a => BitString.lowBits (downwardQBFBitWidth (encList TQBF.encToken (toks a)).length)
        (bitIdx a)) encIn encBits :=
    bitsLow (computableInPolyTime_bitWidth.comp hL) (unary_to_binary.comp hbit)
  have hpad : ComputableInPolyTime
      (fun a => List.replicate
        (downwardQBFBase (encList TQBF.encToken (toks a)).length + h a -
          downwardQBFPayloadLen (encList TQBF.encToken (toks a)).length) false) encIn encBits :=
    (bitsReplicate false).comp
      (unary_sub.comp ((unary_add.comp ((computableInPolyTime_base.comp hL).prod hh)).prod
        (computableInPolyTime_payloadLen.comp hL)))
  unfold encodeDownwardQBFRaw
  have h1 := bitsAppend hqw hposB
  have h2 := bitsAppend h1 (bitsAppend hvr hvpad)
  have h3 := bitsAppend h2 hbitB
  exact bitsAppend h3 hpad

private theorem computableInPolyTime_allFalse {γ : Type} {encIn : γ ↪ List Bool}
    {bs : γ → List Bool} (hbs : ComputableInPolyTime bs encIn encBits) :
    ComputableInPolyTime (fun a => allFalse (bs a)) encIn encBool := by
  open ComputableInPolyTime in
  unfold allFalse
  have hfn : ComputableInPolyTime (fun p : γ × Bool => !p.2) (encProd encIn encBool) encBool :=
    (bool_not.comp (.snd _ _)).of_enc_eq fun _ => rfl
  have hnot := bitsMapWithInput (f := fun _ b => !b) hbs hfn
  exact (allWithInput (test := fun _ b => b) (bitsToList.comp hnot) (snd _ _)).of_enc_eq fun a =>
    congrArg encBool (by dsimp only [Function.comp_apply]; rw [List.all_map]; rfl)

private theorem computableInPolyTime_readBoundedLowBits {γ : Type} {encIn : γ ↪ List Bool}
    {cap : γ → ℕ} {bs : γ → List Bool}
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hbs : ComputableInPolyTime bs encIn encBits) :
    ComputableInPolyTime (fun a => readBoundedLowBits (cap a) (bs a)) encIn encUnary := by
  unfold readBoundedLowBits
  exact ComputableInPolyTime.bitsBoundedBinaryValueWithInput hcap
    (ComputableInPolyTime.bitsReverse.comp hbs)

private theorem computableInPolyTime_decodeDownwardQBF :
    ComputableInPolyTime decodeDownwardQBF encBits (encOption encDecodedQBF) := by
  open ComputableInPolyTime in
  have hps_qbf := computableInPolyTime_prefixSpan computableInPolyTime_qbfTokenArity fun t a h => by
    rcases t with ⟨k, v⟩; cases k <;> cases v <;> simp [qbfTokenArity] at h <;> omega
  have hps_arith := computableInPolyTime_prefixSpan computableInPolyTime_arithTokenArity
    fun t a h => by
      rcases t with ⟨k, v⟩; cases k <;> cases v <;> simp [arithTokenArity] at h <;> omega
  have hband : ComputableInPolyTime
      (fun z : List Bool =>
        (List.range z.length).find? fun k =>
          decide (downwardQBFBase k + 1 ≤ z.length) &&
            decide (z.length ≤ downwardQBFBase k + downwardQBFMaxTokens k))
      encBits (encOption encUnary) := by
    have hpred : ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          decide (downwardQBFBase p.2 + 1 ≤ p.1.length) &&
            decide (p.1.length ≤ downwardQBFBase p.2 + downwardQBFMaxTokens p.2))
        (encProd encBits encUnary) encBool := by
      have hbl := computableInPolyTime_base.comp (snd encBits encUnary)
      have hmt := computableInPolyTime_maxTokens.comp (snd encBits encUnary)
      have hm := length_bits.comp (fst encBits encUnary)
      have h1 := unary_le.comp ((unary_add.comp (hbl.prod (const 1))).prod hm)
      have h2 := unary_le.comp (hm.prod (unary_add.comp (hbl.prod hmt)))
      exact bool_and.comp (h1.prod h2)
    exact findWithInput (range.comp length_bits) hpred
  -- Stage 2: given `(z, L)` decode `qbfToks` and check all fields.
  let encZL := encProd encBits encUnary
  let encZLT := encProd encZL (encList TQBF.encToken)
  have hstage2 : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List (QBF.Kind × ℕ) =>
        decodeDownwardQBFStage2 q.1.1 q.1.2 q.2) encZLT (encOption encDecodedQBF) := by
    have hz : ComputableInPolyTime (fun q : (List Bool × ℕ) × List (QBF.Kind × ℕ) => q.1.1)
        encZLT encBits := (fst encBits encUnary).comp (.fst _ _)
    have hL : ComputableInPolyTime (fun q : (List Bool × ℕ) × List (QBF.Kind × ℕ) => q.1.2)
        encZLT encUnary := (snd encBits encUnary).comp (.fst _ _)
    have hqt : ComputableInPolyTime (fun q : (List Bool × ℕ) × List (QBF.Kind × ℕ) => q.2)
        encZLT (encList TQBF.encToken) := snd _ _
    have hh : ComputableInPolyTime (fun q : (List Bool × ℕ) × List (QBF.Kind × ℕ) =>
        q.1.1.length - downwardQBFBase q.1.2) encZLT encUnary :=
      unary_sub.comp ((length_bits.comp hz).prod (computableInPolyTime_base.comp hL))
    have hs : ComputableInPolyTime (fun q : (List Bool × ℕ) × List (QBF.Kind × ℕ) => q.2.length)
        encZLT encUnary := (length TQBF.encToken).comp hqt
    have hp : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × List (QBF.Kind × ℕ) => modulusOfTokens q.2) encZLT encUnary :=
      computableInPolyTime_modulusOfTokens.comp hqt
    have hw : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × List (QBF.Kind × ℕ) => width (modulusOfTokens q.2))
        encZLT encUnary := computableInPolyTime_width hp
    have harith : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × List (QBF.Kind × ℕ) =>
          q.2.flatMap (QBF.expandToken (q.2.map Prod.snd))) encZLT (encList encArithToken) :=
      computableInPolyTime_arithTokens.comp hqt
    have hpw := computableInPolyTime_posWidth.comp hL
    have hvw := computableInPolyTime_valsWidth.comp hL
    have hbw := computableInPolyTime_bitWidth.comp hL
    have hoffV := unary_add.comp (hL.prod hpw)
    have hoffB := unary_add.comp (hoffV.prod hvw)
    have hoffP := unary_add.comp (hoffB.prod hbw)
    have hposB := pt_bitsTake hpw (pt_bitsDrop hL hz)
    have hvalsB := pt_bitsTake hvw (pt_bitsDrop hoffV hz)
    have hbitB := pt_bitsTake hbw (pt_bitsDrop hoffB hz)
    have hpadB := pt_bitsDrop hoffP hz
    have hpos := computableInPolyTime_readBoundedLowBits
      (computableInPolyTime_maxTokens.comp hL) hposB
    have hvals : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × List (QBF.Kind × ℕ) =>
          (List.range q.2.length).map fun i =>
            readBoundedLowBits (modulusOfTokens q.2)
              ((((q.1.1.drop (q.1.2 + downwardQBFPosWidth q.1.2)).take
                (downwardQBFValsWidth q.1.2)).drop (i * width (modulusOfTokens q.2))).take
                  (width (modulusOfTokens q.2))))
        encZLT (encList encUnary) :=
      mapWithInput (range.comp hs)
        (computableInPolyTime_readBoundedLowBits (hp.comp (.fst _ _))
          (pt_bitsTake (hw.comp (.fst _ _))
            (pt_bitsDrop (unary_mul.comp ((snd _ _).prod (hw.comp (.fst _ _))))
              (hvalsB.comp (.fst _ _)))))
    have hbit := computableInPolyTime_readBoundedLowBits
      (computableInPolyTime_maxWidth.comp hL) hbitB
    have hc_qbf : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × List (QBF.Kind × ℕ) =>
          prefixSpan qbfTokenArity q.2 == some q.2.length) encZLT encBool :=
      (pt_option_beq encUnary).comp
        ((hps_qbf.comp hqt).prod ((optionSome encUnary).comp hs))
    have hc1 := unary_lt.comp (hpos.prod ((length encArithToken).comp harith))
    have hc2 : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × List (QBF.Kind × ℕ) =>
          prefixSpan arithTokenArity
            ((q.2.flatMap (QBF.expandToken (q.2.map Prod.snd))).drop
              (readBoundedLowBits (downwardQBFMaxTokens q.1.2)
                ((q.1.1.drop q.1.2).take (downwardQBFPosWidth q.1.2)))) ==
            some (q.1.1.length - downwardQBFBase q.1.2)) encZLT encBool :=
      (pt_option_beq encUnary).comp
        ((hps_arith.comp (listDropWithInput harith hpos)).prod ((optionSome encUnary).comp hh))
    have hc3_test : ComputableInPolyTime
        (fun r : ((List Bool × ℕ) × List (QBF.Kind × ℕ)) × ℕ =>
          decide (r.2 < modulusOfTokens r.1.2)) (encProd encZLT encUnary) encBool :=
      (unary_lt.comp ((snd _ _).prod (hp.comp (.fst _ _)))).of_enc_eq fun _ => rfl
    have hc3 := allWithInput (test := fun q v => decide (v < modulusOfTokens q.2)) hvals hc3_test
    have hc4 := computableInPolyTime_allFalse (pt_bitsDrop (unary_mul.comp (hs.prod hw)) hvalsB)
    have hc5 := unary_lt.comp (hbit.prod hw)
    have hc6 := computableInPolyTime_allFalse hpadB
    have hcond := bool_and.comp
      ((bool_and.comp ((bool_and.comp ((bool_and.comp ((bool_and.comp
        (hc1.prod hc2)).prod hc3)).prod hc4)).prod hc5)).prod hc6)
    have hmk : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × List (QBF.Kind × ℕ) =>
          DecodedQBF.mk q.1.2 (q.1.1.length - downwardQBFBase q.1.2) q.2
            (readBoundedLowBits (downwardQBFMaxTokens q.1.2)
              ((q.1.1.drop q.1.2).take (downwardQBFPosWidth q.1.2)))
            ((List.range q.2.length).map fun i =>
              readBoundedLowBits (modulusOfTokens q.2)
                ((((q.1.1.drop (q.1.2 + downwardQBFPosWidth q.1.2)).take
                  (downwardQBFValsWidth q.1.2)).drop (i * width (modulusOfTokens q.2))).take
                    (width (modulusOfTokens q.2))))
            (readBoundedLowBits (downwardQBFMaxWidth q.1.2)
              ((q.1.1.drop (q.1.2 + downwardQBFPosWidth q.1.2 + downwardQBFValsWidth q.1.2)).take
                (downwardQBFBitWidth q.1.2))))
        encZLT encDecodedQBF :=
      encDecodedQBF_mk_polyTime hL hh hqt hpos hvals hbit
    exact (hc_qbf.ite (hcond.ite ((optionSome encDecodedQBF).comp hmk) (const none))
      (const none)).of_enc_eq fun _ => rfl
  have hstage1 : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        (partialDecoderQBFTokens.decode (p.1.take p.2)).elim none (decodeDownwardQBFStage2 p.1 p.2))
      encZL (encOption encDecodedQBF) :=
    (partialDecoderQBFTokens.computable.comp (pt_bitsTake (snd _ _) (fst _ _))).optionElimWithInput
      (const none) hstage2
  have hfull := hband.optionElimWithInput (const none)
    (body := fun z L =>
      (partialDecoderQBFTokens.decode (z.take L)).elim none (decodeDownwardQBFStage2 z L))
    (hstage1.of_enc_eq fun _ => rfl)
  exact hfull.of_enc_eq fun z => by
    unfold decodeDownwardQBF
    dsimp only [Function.comp_apply]
    cases hf : (List.range z.length).find? (fun k =>
        decide (downwardQBFBase k + 1 ≤ z.length) &&
          decide (z.length ≤ downwardQBFBase k + downwardQBFMaxTokens k)) with
    | none => simp only [Option.elim_none]
    | some L =>
      simp only [Option.elim_some]
      cases partialDecoderQBFTokens.decode (z.take L) <;> rfl

/-- Polynomial-time many-one reduction from `TQBF` to `downwardQBFValueLanguage`.
Open formulas map to `[]` (inactive length `0`, outside `downwardQBFValueLanguage`). -/
private def tqbfToDownwardQBF (φ : QBF ℕ) : List Bool :=
  if φ.Closed then
    let arithLen := (φ.tokens.flatMap (QBF.expandToken (φ.tokens.map Prod.snd))).length
    encodeDownwardQBFRaw φ.tokens 0 (List.replicate φ.tokens.length 0) 0 arithLen
  else []

private theorem tqbfToDownwardQBF_mem_iff (φ : QBF ℕ) :
    φ ∈ TQBF ↔ tqbfToDownwardQBF φ ∈ downwardQBFValueLanguage := by
  by_cases hcl : φ.Closed
  · simp only [tqbfToDownwardQBF, hcl, ↓reduceIte]
    have harith : φ.tokens.flatMap (QBF.expandToken (φ.tokens.map Prod.snd)) =
        (φ.arithmetize (linVars φ)).tokens := (QBF.tokens_arithmetize (linVars φ) φ).symm
    rw [harith]
    have hpos : 0 < (φ.arithmetize (linVars φ)).tokens.length := length_arithTokens_pos _
    have hdrop : (φ.arithmetize (linVars φ)).tokens.drop 0 =
        (φ.arithmetize (linVars φ)).tokens ++ [] := by simp
    have hp_pos : 0 < modulus φ := (prime_modulus φ).1.pos
    have hvals_lt : ∀ v ∈ List.replicate φ.tokens.length 0, v < modulus φ := by
      intro v hv; rcases List.mem_replicate.mp hv with ⟨_, rfl⟩; exact hp_pos
    have hbit : 0 < width (modulus φ) := Nat.succ_pos _
    rw [show encodeDownwardQBFRaw φ.tokens 0 (List.replicate φ.tokens.length 0) 0
          (φ.arithmetize (linVars φ)).tokens.length =
        encodeDownwardQBF φ 0 (List.replicate φ.tokens.length 0) 0
          (φ.arithmetize (linVars φ)).tokens.length from rfl,
      mem_downwardQBFValueLanguage_encode_iff hpos hdrop (List.length_replicate ..) hvals_lt hbit]
    have hpt0 : (fun w => (lookupPt ((linVars φ).zip (List.replicate φ.tokens.length 0)) w :
        ZMod (modulus φ))) = 0 := by
      funext w
      simp only [Pi.zero_apply]
      have hlu : lookupPt ((linVars φ).zip (List.replicate φ.tokens.length 0)) w = 0 := by
        unfold lookupPt
        cases hf : ((linVars φ).zip (List.replicate φ.tokens.length 0)).find?
            (fun q => q.1 == w) with
        | none => rfl
        | some q =>
          have hmem := (List.of_mem_zip (List.mem_of_find?_eq_some hf)).2
          rw [List.mem_replicate] at hmem
          exact hmem.2
      rw [hlu, Nat.cast_zero]
    rw [hpt0, QBF.eval_arithmetize_zero (linVars φ) hcl (fun _ => false), mem_TQBF,
      and_iff_right hcl]
    have : Fact (modulus φ).Prime := ⟨(prime_modulus φ).1⟩
    have : NeZero (modulus φ) := ⟨hp_pos.ne'⟩
    cases φ.eval (fun _ => false) with
    | false => simp
    | true =>
      simp only [↓reduceIte, ZMod.val_one]
      simp
  · simp only [tqbfToDownwardQBF, hcl, ↓reduceIte, mem_TQBF, false_and, false_iff]
    exact notMem_downwardQBFValueLanguage_of_decode_none (by simp [decodeDownwardQBF])

/-- **`downwardQBFValueLanguage` is `PSPACE`-hard** (under polynomial-time many-one reductions on
`Turing.MultiTapeTM`). -/
theorem downwardQBFValueLanguage_pspaceHard :
    ∀ A : Set (List Bool), A ∈ PSPACE encBits →
      PolyTimeReducible encBits encBits A (downwardQBFValueLanguage : Set (List Bool)) := by
  intro A hA
  have hred_tqbf : PolyTimeReducible encBits encQBF A TQBF := TQBF_pspaceHard encBits A hA
  have hcomp : ComputableInPolyTime tqbfToDownwardQBF encQBF encBits := by
    open ComputableInPolyTime in
    have htoks : ComputableInPolyTime QBF.tokens encQBF (encList TQBF.encToken) :=
      of_eq (f := QBF.tokens) (encIn := encQBF) (encOut := encList TQBF.encToken) fun _ => rfl
    have hlen : ComputableInPolyTime (fun φ : QBF ℕ =>
        (φ.tokens.flatMap (QBF.expandToken (φ.tokens.map Prod.snd))).length) encQBF encUnary :=
      (length encArithToken).comp (computableInPolyTime_arithTokens.comp htoks)
    have hrep : ComputableInPolyTime (fun φ : QBF ℕ => List.replicate φ.tokens.length 0)
        encQBF (encList encUnary) :=
      replicate ((length TQBF.encToken).comp htoks) (const 0)
    have henc := computableInPolyTime_encodeDownwardQBFRaw htoks (const 0) hrep (const 0) hlen
    unfold tqbfToDownwardQBF
    exact (TQBF.computableInPolyTime_decide_closed.ite henc (const [])).of_enc_eq fun φ => by
      by_cases h : φ.Closed <;> simp [h]
  exact hred_tqbf.trans ⟨tqbfToDownwardQBF, hcomp, tqbfToDownwardQBF_mem_iff⟩

/-! ### 6. Shamir instance-checking verifier, perfect completeness, and pure-`ℕ` soundness -/

/-- Query an advice string `u = 1^s ++ 0 ++ familyAdvice m s C` for all `w` bits of the encoded
value at `(qbfToks, pos, vals, ·, h)`. -/
private def queryOracleVal (s adviceWidth : ℕ) (adviceBody : List Bool)
    (qbfToks : List (QBF.Kind × ℕ)) (p w pos : ℕ) (vals : List ℕ) (h : ℕ) : ℕ :=
  let bits := (List.range w).map fun b =>
    evalAdvice s adviceWidth adviceBody (encodeDownwardQBFRaw qbfToks pos vals b h)
  readBoundedLowBits p bits

private theorem queryOracleVal_eq_true_val {m s : ℕ} {C : ∀ j, Circuit signature j 1}
    (hs : ∀ j ≤ m, (C j).size ≤ s)
    (hC : ∀ j ≤ m, (C j).Computes interpretation (single (downwardQBFValueLanguage.slice j)))
    {ψ : QBF ℕ} {pos : ℕ} {vals : List ℕ} {e : ArithQBF ℕ}
    {rest : List (ArithQBF.Kind × ℕ)}
    (hpos : pos < (ψ.arithmetize (linVars ψ)).tokens.length)
    (hdrop : (ψ.arithmetize (linVars ψ)).tokens.drop pos = e.tokens ++ rest)
    (hvals_len : vals.length = ψ.tokens.length)
    (hvals_lt : ∀ v ∈ vals, v < modulus ψ)
    (hlen_le : downwardQBFBase (encQBF ψ).length + e.tokens.length ≤ m) :
    queryOracleVal s (certLength m s) (familyAdvice m s C) ψ.tokens (modulus ψ)
        (width (modulus ψ)) pos vals e.tokens.length =
      (e.eval (ptFun (modulus ψ) (linVars ψ) vals)).val := by
  set p := modulus ψ
  set w := width p
  set val := (e.eval (ptFun p (linVars ψ) vals)).val
  have : NeZero p := ⟨(prime_modulus ψ).1.pos.ne'⟩
  have hval_lt : val < p := ZMod.val_lt _
  have hv_le : vals.length * w ≤ downwardQBFValsWidth (encQBF ψ).length := by
    have hs_le : ψ.tokens.length ≤ (encQBF ψ).length := by
      have := three_mul_length_tokens_le ψ; omega
    rw [hvals_len, downwardQBFValsWidth]
    exact Nat.mul_le_mul hs_le (width_modulus_lt_maxWidth ψ).le
  have hbits : ((List.range w).map fun b =>
      evalAdvice s (certLength m s) (familyAdvice m s C)
        (encodeDownwardQBFRaw ψ.tokens pos vals b e.tokens.length)) =
      BitString.lowBits w val := by
    refine List.ext_getElem (by simp [BitString.length_lowBits]) fun b hb₁ hb₂ => ?_
    simp only [List.getElem_map, List.getElem_range, BitString.lowBits]
    have hq_len : (encodeDownwardQBFRaw ψ.tokens pos vals b e.tokens.length).length =
        downwardQBFBase (encQBF ψ).length + e.tokens.length :=
      length_encodeDownwardQBFRaw hv_le
    rw [evalAdvice_familyAdvice hs (hq_len.le.trans hlen_le)]
    have hc := (Circuit.computes_single_iff.mp (hC _ (hq_len.le.trans hlen_le)))
      (fun i => (encodeDownwardQBFRaw ψ.tokens pos vals b e.tokens.length)[i])
    rw [hc, Bool.eq_iff_iff, Language.slice_eq_true_iff,
      show (List.ofFn fun i : Fin _ =>
        (encodeDownwardQBFRaw ψ.tokens pos vals b e.tokens.length)[i]) =
          encodeDownwardQBFRaw ψ.tokens pos vals b e.tokens.length from
        List.ofFn_getElem]
    exact mem_downwardQBFValueLanguage_encode_iff hpos hdrop hvals_len hvals_lt
      (by simp only [List.length_map, List.length_range] at hb₁; exact hb₁)
  unfold queryOracleVal
  rw [hbits]
  exact readBoundedLowBits_eq
    (hval_lt.trans (Nat.lt_pow_succ_log_self Nat.one_lt_two p)) hval_lt.le

/-- A pending claim in the Shamir stack checker: token offset, variable values, and residue. -/
private structure CheckClaim where
  /-- Starting token index inside `arithToks`. -/
  pos : ℕ
  /-- Field values assigned along `xs`. -/
  vals : List ℕ
  /-- Claimed value modulo `modP`. -/
  claim : ℕ
  deriving DecidableEq

private enc_structure encCheckClaim : CheckClaim where
  pos : encUnary,
  vals : (encList encUnary),
  claim : encUnary

/-- Immutable context passed to each step of the deterministic Shamir stack checker. -/
private structure CheckCtx where
  qbfToks : List (QBF.Kind × ℕ)
  xs : List ℕ
  arithToks : List (ArithQBF.Kind × ℕ)
  modP : ℕ
  widthW : ℕ
  degD : ℕ
  advSize : ℕ
  advWidth : ℕ
  advBody : List Bool
  coins : List Bool

private enc_structure encCheckCtx : CheckCtx where
  qbfToks : (encList TQBF.encToken),
  xs : (encList encNat),
  arithToks : (encList encArithToken),
  modP : encUnary,
  widthW : encUnary,
  degD : encUnary,
  advSize : encUnary,
  advWidth : encUnary,
  advBody : encBits,
  coins : encBits

/-- Mutable stack state of the deterministic Shamir stack checker. -/
private structure CheckState where
  stack : List CheckClaim
  ok : Bool
  coinOff : ℕ

private enc_structure encCheckState : CheckState where
  stack : (encList encCheckClaim),
  ok : encBool,
  coinOff : encUnary

private def checkStepBinLeaf (o : ArithQBF.Connective)
    (ctx : CheckCtx) (top : CheckClaim) (rest : List CheckClaim) (coinOff h₁ h₂ : ℕ) :
    CheckState :=
  let pos := top.pos; let vals := top.vals; let c := top.claim
  let nextOff := coinOff + ctx.widthW
  let c₁ := queryOracleVal ctx.advSize ctx.advWidth ctx.advBody ctx.qbfToks
    ctx.modP ctx.widthW (pos + 1) vals h₁
  let c₂ := queryOracleVal ctx.advSize ctx.advWidth ctx.advBody ctx.qbfToks
    ctx.modP ctx.widthW (pos + 1 + h₁) vals h₂
  if decide (vals.length ≤ ctx.xs.length) &&
      (vals.all fun y => decide (y < ctx.modP)) &&
      decide (c₁ < ctx.modP) && decide (c₂ < ctx.modP) &&
      decide (connectiveMod ctx.modP o c₁ c₂ = c) then
    ⟨⟨pos + 1, vals, c₁⟩ :: ⟨pos + 1 + h₁, vals, c₂⟩ :: rest, true, nextOff⟩
  else ⟨[], false, nextOff⟩

private def checkStepBinInner (o : ArithQBF.Connective)
    (ctx : CheckCtx) (top : CheckClaim) (rest : List CheckClaim) (coinOff h₁ : ℕ) : CheckState :=
  let nextOff := coinOff + ctx.widthW
  match prefixSpan arithTokenArity (ctx.arithToks.drop (top.pos + 1 + h₁)) with
  | none => ⟨[], false, nextOff⟩
  | some h₂ => checkStepBinLeaf o ctx top rest coinOff h₁ h₂

private def checkStepBin (o : ArithQBF.Connective)
    (ctx : CheckCtx) (top : CheckClaim) (rest : List CheckClaim) (coinOff : ℕ) : CheckState :=
  let nextOff := coinOff + ctx.widthW
  match prefixSpan arithTokenArity (ctx.arithToks.drop (top.pos + 1)) with
  | none => ⟨[], false, nextOff⟩
  | some h₁ => checkStepBinInner o ctx top rest coinOff h₁

private def checkStepOpBody (o : ArithQBF.Operator)
    (ctx : CheckCtx) (top : CheckClaim) (rest : List CheckClaim) (coinOff v h₁ : ℕ) : CheckState :=
  let pos := top.pos; let vals := top.vals; let c := top.claim
  let nextOff := coinOff + ctx.widthW
  let ys := (List.range (ctx.degD + 1)).map fun a =>
    queryOracleVal ctx.advSize ctx.advWidth ctx.advBody ctx.qbfToks
      ctx.modP ctx.widthW (pos + 1) (updateVals ctx.xs vals v a) h₁
  if (ys.all fun y => decide (y < ctx.modP)) &&
      decide (operatorMod ctx.modP o (lookupPt (ctx.xs.zip vals) v)
        (ys.getD 0 0) (ys.getD 1 0) = c) then
    let rawZ := readBoundedLowBits (2 * ctx.modP)
      ((ctx.coins.drop coinOff).take ctx.widthW)
    let zRand := rawZ % ctx.modP
    let c' := SumCheck.lagrangeEvalMod ctx.modP ctx.degD zRand ys
    ⟨⟨pos + 1, updateVals ctx.xs vals v zRand, c'⟩ :: rest, true, nextOff⟩
  else ⟨[], false, nextOff⟩

private def checkStepOp (o : ArithQBF.Operator)
    (ctx : CheckCtx) (top : CheckClaim) (rest : List CheckClaim) (coinOff v : ℕ) : CheckState :=
  let nextOff := coinOff + ctx.widthW
  match prefixSpan arithTokenArity (ctx.arithToks.drop (top.pos + 1)) with
  | none => ⟨[], false, nextOff⟩
  | some h₁ => checkStepOpBody o ctx top rest coinOff v h₁

private def checkStepTok (ctx : CheckCtx) (top : CheckClaim) (rest : List CheckClaim)
    (coinOff : ℕ) (tk : ArithQBF.Kind × ℕ) : CheckState :=
  let pos := top.pos; let vals := top.vals; let c := top.claim
  let nextOff := coinOff + ctx.widthW
  match tk with
  | (.var, v) => ⟨rest, decide (lookupPt (ctx.xs.zip vals) v % ctx.modP = c), nextOff⟩
  | (.top, _) => ⟨rest, decide (1 % ctx.modP = c), nextOff⟩
  | (.bot, _) => ⟨rest, decide (0 = c), nextOff⟩
  | (.not, _) => ⟨⟨pos + 1, vals, subMod ctx.modP 1 c⟩ :: rest, true, nextOff⟩
  | (.and, _) => checkStepBin .and ctx top rest coinOff
  | (.or, _) => checkStepBin .or ctx top rest coinOff
  | (.ex, v) => checkStepOp .ex ctx top rest coinOff v
  | (.all, v) => checkStepOp .all ctx top rest coinOff v
  | (.lin, v) => checkStepOp .lin ctx top rest coinOff v

private def checkStep (ctx : CheckCtx) (st : CheckState) : CheckState :=
  if !st.ok then ⟨[], false, st.coinOff⟩
  else
    match st.stack with
    | [] => st
    | top :: rest =>
      match ctx.arithToks[top.pos]? with
      | none => ⟨[], false, st.coinOff + ctx.widthW⟩
      | some tk => checkStepTok ctx top rest st.coinOff tk

private def downwardQBFVerifierBody (p : (List Bool × List Bool) × List Bool) (d : DecodedQBF) :
    Bool :=
  let z := p.1.1; let u := p.1.2; let coins := p.2
  let advSize := (u.takeWhile (· == true)).length
  if u[advSize]? != some false then false
  else
    let advBody := u.drop (advSize + 1)
    let m := z.length
    let advWidth := certLength m advSize
    let xs := d.qbfToks.map Prod.snd
    let p := modulusOfTokens d.qbfToks
    let w := width p
    let degD := 2 * d.qbfToks.length
    let arithToks := d.qbfToks.flatMap (QBF.expandToken xs)
    let c := queryOracleVal advSize advWidth advBody d.qbfToks p w d.pos d.vals d.span
    if decide (c < p) && c.testBit d.bitIdx then
      let ctx : CheckCtx := ⟨d.qbfToks, xs, arithToks, p, w, degD, advSize, advWidth,
        advBody, coins⟩
      let st0 : CheckState := ⟨[⟨d.pos, d.vals, c⟩], true, 0⟩
      ((checkStep ctx)^[d.span] st0).ok
    else false

/-- **Deterministic polynomial-time Shamir instance-checking verifier** for
`downwardQBFValueLanguage`.
Takes `((z, u), coins)` where `u` is parsed as `1^s ++ [false] ++ adviceBody` (`s ≤ u.length`),
queries `u` at length `|z|` for the claimed value `c < p` with `c.testBit bitIdx = true`, and
executes `h` deterministic Shamir stack steps reading `width p`-bit blocks from `coins`. -/
def downwardQBFVerifier : (List Bool × List Bool) × List Bool → Bool
  | ((z, u), coins) => (decodeDownwardQBF z).elim false (downwardQBFVerifierBody ((z, u), coins))

private def binHeadToken : ArithQBF.Connective → ArithQBF.Kind × ℕ
  | .and => (.and, 0)
  | .or => (.or, 0)

private def opHeadToken (o : ArithQBF.Operator) (v : ℕ) : ArithQBF.Kind × ℕ :=
  match o with
  | .ex => (.ex, v)
  | .all => (.all, v)
  | .lin => (.lin, v)

private theorem checkStep_iterate_false (ctx : CheckCtx) :
    ∀ (k : ℕ) (st : CheckState), st.ok = false → ((checkStep ctx)^[k] st).ok = false := by
  intro k
  induction k with
  | zero => intro st h; exact h
  | succ k ih =>
    intro st h
    rw [Function.iterate_succ_apply]
    exact ih _ (by simp [checkStep, h])

private theorem checkStep_iterate_append (ctx : CheckCtx) {e : ArithQBF ℕ}
    {pos : ℕ} {rest : List (ArithQBF.Kind × ℕ)}
    (hdrop : ctx.arithToks.drop pos = e.tokens ++ rest) :
    ∀ (vals : List ℕ) (c : ℕ) (tail : List CheckClaim) (coinOff : ℕ),
      (((checkStep ctx)^[e.tokens.length] ⟨⟨pos, vals, c⟩ :: tail, true, coinOff⟩).ok = true →
        ((checkStep ctx)^[e.tokens.length] ⟨⟨pos, vals, c⟩ :: tail, true, coinOff⟩) =
          ⟨tail, true, coinOff + e.tokens.length * ctx.widthW⟩) ∧
      ((checkStep ctx)^[e.tokens.length] ⟨⟨pos, vals, c⟩ :: tail, true, coinOff⟩).ok =
        ((checkStep ctx)^[e.tokens.length] ⟨[⟨pos, vals, c⟩], true, coinOff⟩).ok := by
  induction e generalizing pos rest with
  | var v =>
    intro vals c tail coinOff
    have hget : ctx.arithToks[pos]? = some (.var, v) := by
      have := congrArg List.head? hdrop; simpa [ArithQBF.tokens, List.head?_drop] using this
    simp only [ArithQBF.tokens, List.length_singleton, Function.iterate_one, checkStep,
      checkStepTok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hget, one_mul]
    exact ⟨fun h => by rw [h], trivial⟩
  | top =>
    intro vals c tail coinOff
    have hget : ctx.arithToks[pos]? = some (.top, 0) := by
      have := congrArg List.head? hdrop; simpa [ArithQBF.tokens, List.head?_drop] using this
    simp only [ArithQBF.tokens, List.length_singleton, Function.iterate_one, checkStep,
      checkStepTok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hget, one_mul]
    exact ⟨fun h => by rw [h], trivial⟩
  | bot =>
    intro vals c tail coinOff
    have hget : ctx.arithToks[pos]? = some (.bot, 0) := by
      have := congrArg List.head? hdrop; simpa [ArithQBF.tokens, List.head?_drop] using this
    simp only [ArithQBF.tokens, List.length_singleton, Function.iterate_one, checkStep,
      checkStepTok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hget, one_mul]
    exact ⟨fun h => by rw [h], trivial⟩
  | not e₁ ih =>
    intro vals c tail coinOff
    have hget : ctx.arithToks[pos]? = some (.not, 0) := by
      have := congrArg List.head? hdrop; simpa [ArithQBF.tokens, List.head?_drop] using this
    have hdrop₁ : ctx.arithToks.drop (pos + 1) = e₁.tokens ++ rest := by
      rw [← List.drop_drop, hdrop]; rfl
    have hstep_eq : ∀ t, (checkStep ctx)^[(ArithQBF.not e₁).tokens.length]
        ⟨⟨pos, vals, c⟩ :: t, true, coinOff⟩ =
        (checkStep ctx)^[e₁.tokens.length]
          ⟨⟨pos + 1, vals, subMod ctx.modP 1 c⟩ :: t, true, coinOff + ctx.widthW⟩ := by
      intro t
      rw [show (ArithQBF.not e₁).tokens.length = e₁.tokens.length + 1 from rfl,
        Function.iterate_succ_apply]
      simp [checkStep, checkStepTok, hget]
    rw [hstep_eq tail, hstep_eq []]
    obtain ⟨h1, h2⟩ := ih hdrop₁ vals (subMod ctx.modP 1 c) tail (coinOff + ctx.widthW)
    refine ⟨fun h => (h1 h).trans ?_, h2⟩
    congr 1; simp only [ArithQBF.tokens, List.length_cons]; ring
  | bin o e₁ e₂ ih₁ ih₂ =>
    intro vals c tail coinOff
    have htk : (ArithQBF.bin o e₁ e₂).tokens = binHeadToken o :: (e₁.tokens ++ e₂.tokens) := by
      cases o <;> rfl
    have hget : ctx.arithToks[pos]? = some (binHeadToken o) := by
      have := congrArg List.head? hdrop; rw [htk] at this
      simpa [List.head?_drop] using this
    have hdrop₁ : ctx.arithToks.drop (pos + 1) = e₁.tokens ++ (e₂.tokens ++ rest) := by
      rw [← List.drop_drop, hdrop, htk]; simp [List.append_assoc]
    have hdrop₂ : ctx.arithToks.drop (pos + 1 + e₁.tokens.length) = e₂.tokens ++ rest := by
      rw [← List.drop_drop, hdrop₁, List.drop_left]
    have hps₁ : prefixSpan arithTokenArity (ctx.arithToks.drop (pos + 1)) =
        some e₁.tokens.length := by rw [hdrop₁, prefixSpan_arith_tokens]
    have hps₂ : prefixSpan arithTokenArity (ctx.arithToks.drop (pos + 1 + e₁.tokens.length)) =
        some e₂.tokens.length := by rw [hdrop₂, prefixSpan_arith_tokens]
    set c₁ := queryOracleVal ctx.advSize ctx.advWidth ctx.advBody ctx.qbfToks
      ctx.modP ctx.widthW (pos + 1) vals e₁.tokens.length
    set c₂ := queryOracleVal ctx.advSize ctx.advWidth ctx.advBody ctx.qbfToks
      ctx.modP ctx.widthW (pos + 1 + e₁.tokens.length) vals e₂.tokens.length
    set ok' := decide (vals.length ≤ ctx.xs.length) &&
      (vals.all fun y => decide (y < ctx.modP)) &&
      decide (c₁ < ctx.modP) && decide (c₂ < ctx.modP) &&
      decide (connectiveMod ctx.modP o c₁ c₂ = c)
    have hstep1 : ∀ t, checkStep ctx ⟨⟨pos, vals, c⟩ :: t, true, coinOff⟩ =
        if ok' then
          ⟨⟨pos + 1, vals, c₁⟩ :: ⟨pos + 1 + e₁.tokens.length, vals, c₂⟩ :: t, true,
            coinOff + ctx.widthW⟩
        else ⟨[], false, coinOff + ctx.widthW⟩ := by
      intro t
      cases o <;> simp [checkStep, checkStepTok, checkStepBin, checkStepBinInner,
        checkStepBinLeaf, hget, binHeadToken, hps₁, hps₂, c₁, c₂, ok']
    have hlen : (ArithQBF.bin o e₁ e₂).tokens.length =
        (e₂.tokens.length + e₁.tokens.length) + 1 := by
      rw [htk]; simp; omega
    rw [hlen, Function.iterate_succ_apply, Function.iterate_succ_apply, hstep1 tail, hstep1 []]
    by_cases hok : ok' = true
    · simp only [hok, ↓reduceIte, Function.iterate_add_apply]
      obtain ⟨ha1, ha2⟩ := ih₁ hdrop₁ vals c₁
        (⟨pos + 1 + e₁.tokens.length, vals, c₂⟩ :: tail) (coinOff + ctx.widthW)
      obtain ⟨ha1', ha2'⟩ := ih₁ hdrop₁ vals c₁
        [⟨pos + 1 + e₁.tokens.length, vals, c₂⟩] (coinOff + ctx.widthW)
      cases hmid : ((checkStep ctx)^[e₁.tokens.length]
          ⟨[⟨pos + 1, vals, c₁⟩], true, coinOff + ctx.widthW⟩).ok with
      | false =>
        have hf1 := checkStep_iterate_false ctx e₂.tokens.length _ (ha2.trans hmid)
        have hf2 := checkStep_iterate_false ctx e₂.tokens.length _ (ha2'.trans hmid)
        rw [hf1, hf2]
        exact ⟨(fun h => by cases h), rfl⟩
      | true =>
        rw [ha1 (ha2.trans hmid), ha1' (ha2'.trans hmid)]
        obtain ⟨hb1, hb2⟩ := ih₂ hdrop₂ vals c₂ tail
          (coinOff + ctx.widthW + e₁.tokens.length * ctx.widthW)
        refine ⟨fun h => (hb1 h).trans ?_, hb2⟩
        congr 1; ring
    · simp only [Bool.not_eq_true] at hok
      simp only [hok, Bool.false_eq_true, ↓reduceIte]
      have hf := checkStep_iterate_false ctx (e₂.tokens.length + e₁.tokens.length)
        ⟨[], false, coinOff + ctx.widthW⟩ rfl
      rw [hf]
      exact ⟨(fun h => by cases h), trivial⟩
  | op o v e₁ ih =>
    intro vals c tail coinOff
    have htk : (ArithQBF.op o v e₁).tokens = opHeadToken o v :: e₁.tokens := by
      cases o <;> rfl
    have hget : ctx.arithToks[pos]? = some (opHeadToken o v) := by
      have := congrArg List.head? hdrop; rw [htk] at this
      simpa [List.head?_drop] using this
    have hdrop₁ : ctx.arithToks.drop (pos + 1) = e₁.tokens ++ rest := by
      rw [← List.drop_drop, hdrop, htk]; rfl
    have hps₁ : prefixSpan arithTokenArity (ctx.arithToks.drop (pos + 1)) =
        some e₁.tokens.length := by rw [hdrop₁, prefixSpan_arith_tokens]
    set ys := (List.range (ctx.degD + 1)).map fun a =>
      queryOracleVal ctx.advSize ctx.advWidth ctx.advBody ctx.qbfToks
        ctx.modP ctx.widthW (pos + 1) (updateVals ctx.xs vals v a) e₁.tokens.length
    set ok' := (ys.all fun y => decide (y < ctx.modP)) &&
      decide (operatorMod ctx.modP o (lookupPt (ctx.xs.zip vals) v)
        (ys.getD 0 0) (ys.getD 1 0) = c)
    set zRand := readBoundedLowBits (2 * ctx.modP)
      ((ctx.coins.drop coinOff).take ctx.widthW) % ctx.modP
    set c' := SumCheck.lagrangeEvalMod ctx.modP ctx.degD zRand ys
    have hstep1 : ∀ t, checkStep ctx ⟨⟨pos, vals, c⟩ :: t, true, coinOff⟩ =
        if ok' then
          ⟨⟨pos + 1, updateVals ctx.xs vals v zRand, c'⟩ :: t, true, coinOff + ctx.widthW⟩
        else ⟨[], false, coinOff + ctx.widthW⟩ := by
      intro t
      cases o <;> simp [checkStep, checkStepTok, checkStepOp, checkStepOpBody,
        hget, opHeadToken, hps₁, ys, ok', zRand, c']
    have hlen : (ArithQBF.op o v e₁).tokens.length = e₁.tokens.length + 1 := by
      rw [htk]; rfl
    rw [hlen, Function.iterate_succ_apply, Function.iterate_succ_apply, hstep1 tail, hstep1 []]
    by_cases hok : ok' = true
    · simp only [hok, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih hdrop₁ (updateVals ctx.xs vals v zRand) c' tail (coinOff + ctx.widthW)
      refine ⟨fun h => (h1 h).trans ?_, h2⟩
      congr 1; ring
    · simp only [Bool.not_eq_true] at hok
      simp only [hok, Bool.false_eq_true, ↓reduceIte]
      have hf := checkStep_iterate_false ctx e₁.tokens.length ⟨[], false, coinOff + ctx.widthW⟩ rfl
      rw [hf]
      exact ⟨(fun h => by cases h), trivial⟩

/-- `checkStep` iterated over `e.tokens.length` reads `ctx.coins` only at positions
`≥ coinOff`. -/
private theorem checkStep_iterate_coins_congr (ctx₁ ctx₂ : CheckCtx)
    (hsame : ctx₁.qbfToks = ctx₂.qbfToks ∧ ctx₁.xs = ctx₂.xs ∧ ctx₁.arithToks = ctx₂.arithToks ∧
      ctx₁.modP = ctx₂.modP ∧ ctx₁.widthW = ctx₂.widthW ∧ ctx₁.degD = ctx₂.degD ∧
      ctx₁.advSize = ctx₂.advSize ∧ ctx₁.advWidth = ctx₂.advWidth ∧ ctx₁.advBody = ctx₂.advBody) :
    ∀ (k : ℕ) (st : CheckState),
      ctx₁.coins.drop st.coinOff = ctx₂.coins.drop st.coinOff →
      (checkStep ctx₁)^[k] st = (checkStep ctx₂)^[k] st := by
  rcases ctx₁ with ⟨qt1, xs1, at1, p1, w1, d1, as1, aw1, ab1, co1⟩
  rcases ctx₂ with ⟨qt2, xs2, at2, p2, w2, d2, as2, aw2, ab2, co2⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hsame
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro st hdrop
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep : checkStep ⟨qt1, xs1, at1, p1, w1, d1, as1, aw1, ab1, co1⟩ st =
        checkStep ⟨qt1, xs1, at1, p1, w1, d1, as1, aw1, ab1, co2⟩ st := by
      rcases st with ⟨stk, okv, off⟩
      cases okv with
      | false => rfl
      | true =>
        cases stk with
        | nil => rfl
        | cons hd tl =>
          rcases hd with ⟨pos, vals, c⟩
          simp only [checkStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hgt : at1[pos]? with
          | none => rfl
          | some tk =>
            rcases tk with ⟨kd, v⟩
            cases kd with
            | var | top | bot | not => rfl
            | and | or =>
              simp only [checkStepTok, checkStepBin, checkStepBinInner, checkStepBinLeaf]
            | ex | all | lin =>
              simp only [checkStepTok, checkStepOp, checkStepOpBody, hdrop]
    have hoff : st.coinOff ≤
        (checkStep ⟨qt1, xs1, at1, p1, w1, d1, as1, aw1, ab1, co1⟩ st).coinOff := by
      rcases st with ⟨stk, okv, off⟩
      cases okv with
      | false => exact le_rfl
      | true =>
        cases stk with
        | nil => exact le_rfl
        | cons hd tl =>
          rcases hd with ⟨pos, vals, c⟩
          simp only [checkStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hgt : at1[pos]? with
          | none => exact Nat.le_add_right _ _
          | some tk =>
            rcases tk with ⟨kd, v⟩
            dsimp only [checkStepTok]
            cases kd with
            | var | top | bot | not => exact Nat.le_add_right _ _
            | and | or =>
              dsimp only [checkStepBin, checkStepBinInner, checkStepBinLeaf]
              cases prefixSpan arithTokenArity (at1.drop (pos + 1)) with
              | none => exact Nat.le_add_right _ _
              | some h₁ =>
                dsimp only
                cases prefixSpan arithTokenArity (at1.drop (pos + 1 + h₁)) with
                | none => exact Nat.le_add_right _ _
                | some _ => dsimp only; split_ifs <;> exact Nat.le_add_right _ _
            | ex | all | lin =>
              dsimp only [checkStepOp, checkStepOpBody]
              cases prefixSpan arithTokenArity (at1.drop (pos + 1)) with
              | none => exact Nat.le_add_right _ _
              | some _ => dsimp only; split_ifs <;> exact Nat.le_add_right _ _
    rw [hstep]
    refine ih _ ?_
    obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_le (hstep ▸ hoff)
    rw [hδ, ← List.drop_drop, hdrop, List.drop_drop]

/-- Shared prefix unpacking for a binary subformula `.bin o e₁ e₂` at position `pos`. -/
private theorem arith_drop_bin_spec {ψ : QBF ℕ} {o : ArithQBF.Connective} {e₁ e₂ : ArithQBF ℕ}
    {pos : ℕ} {rest : List (ArithQBF.Kind × ℕ)}
    (hdrop : (ψ.arithmetize (linVars ψ)).tokens.drop pos = (ArithQBF.bin o e₁ e₂).tokens ++ rest) :
    (ArithQBF.bin o e₁ e₂).tokens = binHeadToken o :: (e₁.tokens ++ e₂.tokens) ∧
    (ψ.arithmetize (linVars ψ)).tokens[pos]? = some (binHeadToken o) ∧
    (ψ.arithmetize (linVars ψ)).tokens.drop (pos + 1) = e₁.tokens ++ (e₂.tokens ++ rest) ∧
    (ψ.arithmetize (linVars ψ)).tokens.drop (pos + 1 + e₁.tokens.length) = e₂.tokens ++ rest ∧
    pos + 1 < (ψ.arithmetize (linVars ψ)).tokens.length ∧
    pos + 1 + e₁.tokens.length < (ψ.arithmetize (linVars ψ)).tokens.length ∧
    prefixSpan arithTokenArity ((ψ.arithmetize (linVars ψ)).tokens.drop (pos + 1)) =
      some e₁.tokens.length ∧
    prefixSpan arithTokenArity
        ((ψ.arithmetize (linVars ψ)).tokens.drop (pos + 1 + e₁.tokens.length)) =
      some e₂.tokens.length ∧
    (ArithQBF.bin o e₁ e₂).tokens.length = (e₂.tokens.length + e₁.tokens.length) + 1 := by
  have htk : (ArithQBF.bin o e₁ e₂).tokens = binHeadToken o :: (e₁.tokens ++ e₂.tokens) := by
    cases o <;> rfl
  have hget : (ψ.arithmetize (linVars ψ)).tokens[pos]? = some (binHeadToken o) := by
    have := congrArg List.head? hdrop; rw [htk] at this
    simpa [List.head?_drop] using this
  have hdrop₁ : (ψ.arithmetize (linVars ψ)).tokens.drop (pos + 1) =
      e₁.tokens ++ (e₂.tokens ++ rest) := by
    rw [← List.drop_drop, hdrop, htk]; simp [List.append_assoc]
  have hdrop₂ : (ψ.arithmetize (linVars ψ)).tokens.drop (pos + 1 + e₁.tokens.length) =
      e₂.tokens ++ rest := by
    rw [← List.drop_drop, hdrop₁, List.drop_left]
  have htot := congrArg List.length hdrop
  rw [List.length_drop, htk, List.cons_append, List.length_cons, List.length_append,
    List.length_append] at htot
  have hpos₁ : pos + 1 < (ψ.arithmetize (linVars ψ)).tokens.length := by
    have := length_arithTokens_pos e₁; omega
  have hpos₂ : pos + 1 + e₁.tokens.length < (ψ.arithmetize (linVars ψ)).tokens.length := by
    have := length_arithTokens_pos e₂; omega
  exact ⟨htk, hget, hdrop₁, hdrop₂, hpos₁, hpos₂, by rw [hdrop₁, prefixSpan_arith_tokens],
    by rw [hdrop₂, prefixSpan_arith_tokens], by rw [htk]; simp; omega⟩

/-- Shared prefix unpacking and degree/variable bounds for an operator subformula `.op o v e₁`. -/
private theorem arith_drop_op_spec {ψ : QBF ℕ} {o : ArithQBF.Operator} {v : ℕ} {e₁ : ArithQBF ℕ}
    {pos : ℕ} {rest : List (ArithQBF.Kind × ℕ)}
    (hpos : pos < (ψ.arithmetize (linVars ψ)).tokens.length)
    (hdrop : (ψ.arithmetize (linVars ψ)).tokens.drop pos = (ArithQBF.op o v e₁).tokens ++ rest) :
    (ArithQBF.op o v e₁).tokens = opHeadToken o v :: e₁.tokens ∧
    (ψ.arithmetize (linVars ψ)).tokens[pos]? = some (opHeadToken o v) ∧
    (ψ.arithmetize (linVars ψ)).tokens.drop (pos + 1) = e₁.tokens ++ rest ∧
    pos + 1 < (ψ.arithmetize (linVars ψ)).tokens.length ∧
    prefixSpan arithTokenArity ((ψ.arithmetize (linVars ψ)).tokens.drop (pos + 1)) =
      some e₁.tokens.length ∧
    v ∈ linVars ψ ∧
    e₁.degBound v ≤ degreeBound ψ ∧
    (ArithQBF.op o v e₁).tokens.length = e₁.tokens.length + 1 := by
  have htk : (ArithQBF.op o v e₁).tokens = opHeadToken o v :: e₁.tokens := by cases o <;> rfl
  have hget : (ψ.arithmetize (linVars ψ)).tokens[pos]? = some (opHeadToken o v) := by
    have := congrArg List.head? hdrop; rw [htk] at this; simpa [List.head?_drop] using this
  have hdrop₁ : (ψ.arithmetize (linVars ψ)).tokens.drop (pos + 1) = e₁.tokens ++ rest := by
    rw [← List.drop_drop, hdrop, htk]; rfl
  have htot := congrArg List.length hdrop
  rw [List.length_drop, htk, List.cons_append, List.length_cons, List.length_append] at htot
  have hpos₁ : pos + 1 < (ψ.arithmetize (linVars ψ)).tokens.length := by
    have := length_arithTokens_pos e₁; omega
  have hsub := subformula_bounds_of_drop (ψ.arithmetize (linVars ψ)) [] pos hpos
    (by simpa only [List.append_nil] using hdrop)
  have hv_mem : v ∈ linVars ψ := by
    have ht_mem : opHeadToken o v ∈ (ψ.arithmetize (linVars ψ)).tokens :=
      hsub.2.2 _ (by rw [htk]; exact List.mem_cons_self)
    have hk_op : (opHeadToken o v).1 = .var ∨ (opHeadToken o v).1 = .ex ∨
        (opHeadToken o v).1 = .all ∨ (opHeadToken o v).1 = .lin := by
      cases o <;> simp [opHeadToken]
    have hsnd : (opHeadToken o v).2 = v := by cases o <;> rfl
    rw [← hsnd]; exact snd_mem_linVars_of_mem_arithTokens ψ ht_mem hk_op
  have hdeg_e₁ : e₁.degBound v ≤ degreeBound ψ := by
    have h1 : e₁.degBound v ≤ (ArithQBF.op o v e₁).maxRoundDegree := le_max_left _ _
    have h3 : (ψ.arithmetize (linVars ψ)).maxRoundDegree ≤ 2 * ψ.size :=
      QBF.maxRoundDegree_arithmetize_le (fun _ => mem_linVars)
    rw [← QBF.length_tokens] at h3
    exact h1.trans (hsub.1.trans h3)
  exact ⟨htk, hget, hdrop₁, hpos₁, by rw [hdrop₁, prefixSpan_arith_tokens], hv_mem, hdeg_e₁,
    by rw [htk]; rfl⟩

/-- Perfect completeness of the deterministic stack loop against the honest circuit family. -/
private theorem checkStep_iterate_honest {m s : ℕ} {C : ∀ j, Circuit signature j 1}
    (hs : ∀ j ≤ m, (C j).size ≤ s)
    (hC : ∀ j ≤ m, (C j).Computes interpretation (single (downwardQBFValueLanguage.slice j)))
    (ψ : QBF ℕ) (coins : List Bool) :
    let p := modulus ψ
    let ctx : CheckCtx := ⟨ψ.tokens, linVars ψ, (ψ.arithmetize (linVars ψ)).tokens,
      p, width p, degreeBound ψ, s, certLength m s, familyAdvice m s C, coins⟩
    ∀ (e : ArithQBF ℕ) (pos : ℕ) (rest : List (ArithQBF.Kind × ℕ))
      (vals : List ℕ) (coinOff : ℕ),
      pos < (ψ.arithmetize (linVars ψ)).tokens.length →
      (ψ.arithmetize (linVars ψ)).tokens.drop pos = e.tokens ++ rest →
      vals.length = ψ.tokens.length →
      (∀ v ∈ vals, v < p) →
      downwardQBFBase (encQBF ψ).length + e.tokens.length ≤ m →
      ((checkStep ctx)^[e.tokens.length]
        ⟨[⟨pos, vals, (e.eval (ptFun p (linVars ψ) vals)).val⟩], true, coinOff⟩).ok = true := by
  intro p ctx e
  have : Fact p.Prime := ⟨(prime_modulus ψ).1⟩
  have : NeZero p := ⟨(prime_modulus ψ).1.pos.ne'⟩
  have hD_lt_p : degreeBound ψ < p := by
    have hlt : primeBound ψ < p := lt_modulus ψ
    have hs1 : 1 ≤ ψ.tokens.length := List.length_pos_of_ne_nil (QBF.tokens_ne_nil ψ)
    unfold degreeBound
    unfold primeBound at hlt
    nlinarith
  have hxs_len : (linVars ψ).length = ψ.tokens.length := List.length_map ..
  induction e with
  | var v =>
    intro pos rest vals coinOff hpos hdrop hvlen hvlt _
    have hget : ctx.arithToks[pos]? = some (.var, v) := by
      have := congrArg List.head? hdrop; simpa [ctx, ArithQBF.tokens, List.head?_drop] using this
    simp only [ArithQBF.tokens, List.length_singleton, Function.iterate_one, checkStep,
      checkStepTok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hget, decide_eq_true_eq]
    rw [ArithQBF.eval_var, ptFun, ZMod.val_natCast]
  | top =>
    intro pos rest vals coinOff hpos hdrop _ _ _
    have hget : ctx.arithToks[pos]? = some (.top, 0) := by
      have := congrArg List.head? hdrop; simpa [ctx, ArithQBF.tokens, List.head?_drop] using this
    simp only [ArithQBF.tokens, List.length_singleton, Function.iterate_one, checkStep,
      checkStepTok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hget, decide_eq_true_eq]
    rw [ArithQBF.eval_top, ← Nat.cast_one (R := ZMod p), ZMod.val_natCast]
  | bot =>
    intro pos rest vals coinOff hpos hdrop _ _ _
    have hget : ctx.arithToks[pos]? = some (.bot, 0) := by
      have := congrArg List.head? hdrop; simpa [ctx, ArithQBF.tokens, List.head?_drop] using this
    simp only [ArithQBF.tokens, List.length_singleton, Function.iterate_one, checkStep,
      checkStepTok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hget, decide_eq_true_eq]
    simp [ArithQBF.eval_bot]
  | not e₁ ih =>
    intro pos rest vals coinOff hpos hdrop hvlen hvlt hlen_le
    have hget : ctx.arithToks[pos]? = some (.not, 0) := by
      have := congrArg List.head? hdrop; simpa [ctx, ArithQBF.tokens, List.head?_drop] using this
    have hdrop₁ : (ψ.arithmetize (linVars ψ)).tokens.drop (pos + 1) = e₁.tokens ++ rest := by
      rw [← List.drop_drop, hdrop]; rfl
    have hpos₁ : pos + 1 < (ψ.arithmetize (linVars ψ)).tokens.length := by
      have := congrArg List.length hdrop
      simp only [List.length_drop, ArithQBF.tokens, List.length_cons, List.length_append] at this
      have := length_arithTokens_pos e₁; omega
    have hsub_eq : subMod p 1 ((ArithQBF.not e₁).eval (ptFun p (linVars ψ) vals)).val =
        (e₁.eval (ptFun p (linVars ψ) vals)).val := by
      rw [← ZMod.val_natCast_of_lt (subMod_lt (p := p) 1 _)]
      congr 1
      rw [natCast_subMod, Nat.cast_one, ZMod.natCast_zmod_val,
        ArithQBF.eval_not, sub_sub_cancel]
    rw [show (ArithQBF.not e₁).tokens.length = e₁.tokens.length + 1 from rfl,
      Function.iterate_succ_apply]
    simp only [checkStep, checkStepTok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hget]
    change ((checkStep ctx)^[e₁.tokens.length]
      ⟨[⟨pos + 1, vals, subMod p 1 _⟩], true, coinOff + width p⟩).ok = true
    rw [hsub_eq]
    exact ih (pos + 1) rest vals (coinOff + width p) hpos₁ hdrop₁ hvlen hvlt (by
      simp only [ArithQBF.tokens, List.length_cons] at hlen_le; omega)
  | bin o e₁ e₂ ih₁ ih₂ =>
    intro pos rest vals coinOff hpos hdrop hvlen hvlt hlen_le
    obtain ⟨htk, hget, hdrop₁, hdrop₂, hpos₁, hpos₂, hps₁, hps₂, hlen⟩ := arith_drop_bin_spec hdrop
    have hl1 : downwardQBFBase (encQBF ψ).length + e₁.tokens.length ≤ m := by
      rw [htk] at hlen_le; simp at hlen_le; omega
    have hl2 : downwardQBFBase (encQBF ψ).length + e₂.tokens.length ≤ m := by
      rw [htk] at hlen_le; simp at hlen_le; omega
    have hq₁ := queryOracleVal_eq_true_val hs hC hpos₁ hdrop₁ hvlen hvlt hl1
    have hq₂ := queryOracleVal_eq_true_val hs hC hpos₂ hdrop₂ hvlen hvlt hl2
    have hconn : connectiveMod p o (e₁.eval (ptFun p (linVars ψ) vals)).val
        (e₂.eval (ptFun p (linVars ψ) vals)).val =
        ((ArithQBF.bin o e₁ e₂).eval (ptFun p (linVars ψ) vals)).val := by
      rw [← ZMod.val_natCast_of_lt (connectiveMod_lt (p := p) o _ _)]
      congr 1
      rw [natCast_connectiveMod, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ArithQBF.eval_bin]
    have hok : (decide (vals.length ≤ (linVars ψ).length) &&
        (vals.all fun y => decide (y < p)) &&
        decide ((e₁.eval (ptFun p (linVars ψ) vals)).val < p) &&
        decide ((e₂.eval (ptFun p (linVars ψ) vals)).val < p) &&
        decide (connectiveMod p o (e₁.eval (ptFun p (linVars ψ) vals)).val
          (e₂.eval (ptFun p (linVars ψ) vals)).val =
          ((ArithQBF.bin o e₁ e₂).eval (ptFun p (linVars ψ) vals)).val)) = true := by
      have hvall : (vals.all fun y => decide (y < p)) = true :=
        List.all_eq_true.mpr fun v hv => decide_eq_true (hvlt v hv)
      simp [hvlen, hxs_len, hvall, ZMod.val_lt, hconn]
    rw [hlen, Function.iterate_succ_apply]
    have hstep : checkStep ctx
        ⟨[⟨pos, vals, ((ArithQBF.bin o e₁ e₂).eval (ptFun p (linVars ψ) vals)).val⟩],
          true, coinOff⟩ =
        ⟨[⟨pos + 1, vals, (e₁.eval (ptFun p (linVars ψ) vals)).val⟩,
          ⟨pos + 1 + e₁.tokens.length, vals, (e₂.eval (ptFun p (linVars ψ) vals)).val⟩],
          true, coinOff + width p⟩ := by
      have hq₁' : queryOracleVal s (certLength m s) (familyAdvice m s C) ψ.tokens p (width p)
          (pos + 1) vals e₁.tokens.length = (e₁.eval (ptFun p (linVars ψ) vals)).val := hq₁
      have hq₂' : queryOracleVal s (certLength m s) (familyAdvice m s C) ψ.tokens p (width p)
          (pos + 1 + e₁.tokens.length) vals e₂.tokens.length =
          (e₂.eval (ptFun p (linVars ψ) vals)).val := hq₂
      cases o <;>
        (unfold checkStep; dsimp only [ctx];
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hget,
            checkStepTok, checkStepBin, checkStepBinInner, checkStepBinLeaf,
            binHeadToken, hps₁, hps₂]; rw [hq₁', hq₂', hok]; rfl)
    rw [hstep, Function.iterate_add_apply]
    obtain ⟨ha1, ha2⟩ := checkStep_iterate_append ctx hdrop₁ vals
      (e₁.eval (ptFun p (linVars ψ) vals)).val
      [⟨pos + 1 + e₁.tokens.length, vals, (e₂.eval (ptFun p (linVars ψ) vals)).val⟩]
      (coinOff + width p)
    have h1_ok : ((checkStep ctx)^[e₁.tokens.length]
        ⟨[⟨pos + 1, vals, (e₁.eval (ptFun p (linVars ψ) vals)).val⟩],
          true, coinOff + width p⟩).ok = true :=
      ih₁ (pos + 1) (e₂.tokens ++ rest) vals (coinOff + width p) hpos₁ hdrop₁ hvlen hvlt hl1
    rw [ha1 (ha2.trans h1_ok)]
    exact ih₂ (pos + 1 + e₁.tokens.length) rest vals _ hpos₂ hdrop₂ hvlen hvlt hl2
  | op o v e₁ ih =>
    intro pos rest vals coinOff hpos hdrop hvlen hvlt hlen_le
    obtain ⟨htk, hget, hdrop₁, hpos₁, hps₁, hv_mem, hdeg_e₁, hlen⟩ := arith_drop_op_spec hpos hdrop
    have hl1 : downwardQBFBase (encQBF ψ).length + e₁.tokens.length ≤ m := by
      rw [htk] at hlen_le; simp at hlen_le; omega
    set ys := (List.range (degreeBound ψ + 1)).map fun a =>
      queryOracleVal s (certLength m s) (familyAdvice m s C) ψ.tokens p (width p)
        (pos + 1) (updateVals (linVars ψ) vals v a) e₁.tokens.length
    have hys_at : ∀ a ≤ degreeBound ψ,
        ys.getD a 0 =
          (e₁.eval (Function.update (ptFun p (linVars ψ) vals) v (a : ZMod p))).val := by
      intro a ha
      have ha_lt : a < ys.length := by simp [ys]; omega
      rw [List.getD_eq_getElem _ _ ha_lt]
      simp only [ys, List.getElem_map, List.getElem_range]
      have ha_p : a < p := lt_of_le_of_lt ha hD_lt_p
      rw [queryOracleVal_eq_true_val hs hC hpos₁ hdrop₁
        ((length_updateVals (hvlen.trans hxs_len.symm) v a).trans hxs_len)
        (lt_of_mem_updateVals hvlt ha_p) hl1,
        ptFun_updateVals (hvlen.trans hxs_len.symm) hv_mem a]
    have hys_all : (ys.all fun y => decide (y < p)) = true := by
      rw [List.all_eq_true]
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      have ha' : a ≤ degreeBound ψ := Nat.lt_succ_iff.mp (List.mem_range.mp ha)
      have ha_p : a < p := lt_of_le_of_lt ha' hD_lt_p
      rw [queryOracleVal_eq_true_val hs hC hpos₁ hdrop₁
        ((length_updateVals (hvlen.trans hxs_len.symm) v a).trans hxs_len)
        (lt_of_mem_updateVals hvlt ha_p) hl1]
      exact decide_eq_true (ZMod.val_lt _)
    have hD2 : 2 ≤ degreeBound ψ := by
      have := List.length_pos_of_ne_nil (QBF.tokens_ne_nil ψ)
      unfold degreeBound; omega
    have hop_eq : operatorMod p o (lookupPt ((linVars ψ).zip vals) v)
        (ys.getD 0 0) (ys.getD 1 0) =
        ((ArithQBF.op o v e₁).eval (ptFun p (linVars ψ) vals)).val := by
      rw [← ZMod.val_natCast_of_lt (operatorMod_lt (p := p) o _ _ _)]
      congr 1
      rw [natCast_operatorMod, hys_at 0 (by omega), hys_at 1 (by omega),
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_zero, Nat.cast_one,
        ArithQBF.eval_op]
      rfl
    set zRand := readBoundedLowBits (2 * p) ((coins.drop coinOff).take (width p)) % p
    have hz_lt : zRand < p := Nat.mod_lt _ (prime_modulus ψ).1.pos
    have hlag_eq : SumCheck.lagrangeEvalMod p (degreeBound ψ) zRand ys =
        (e₁.eval (ptFun p (linVars ψ) (updateVals (linVars ψ) vals v zRand))).val := by
      rw [← ZMod.val_natCast_of_lt
        (SumCheck.lagrangeEvalMod_lt (prime_modulus ψ).1.pos (degreeBound ψ) zRand ys)]
      congr 1
      rw [SumCheck.natCast_lagrangeEvalMod hD_lt_p,
        ptFun_updateVals (hvlen.trans hxs_len.symm) hv_mem zRand, ← ArithQBF.eval_restrict]
      congr 1
      have hinj : Set.InjOn (fun i : ℕ => (i : ZMod p))
          (Finset.range (degreeBound ψ + 1) : Finset ℕ) :=
        SumCheck.natCast_injOn_range hD_lt_p
      have hdeg_lt : (e₁.restrict (ptFun p (linVars ψ) vals) v).degree <
          (Finset.range (degreeBound ψ + 1)).card := by
        rw [Finset.card_range]
        exact (Polynomial.degree_le_natDegree.trans
          (WithBot.coe_le_coe.mpr
            ((ArithQBF.natDegree_restrict_le (ptFun p (linVars ψ) vals) e₁ v).trans
              hdeg_e₁))).trans_lt
          (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
      have heq_f : ∀ i ∈ Finset.range (degreeBound ψ + 1),
          (e₁.restrict (ptFun p (linVars ψ) vals) v).eval (i : ZMod p) =
            (ys.getD i 0 : ZMod p) := by
        intro i hi
        rw [hys_at i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), ZMod.natCast_zmod_val,
          ArithQBF.eval_restrict]
      exact (Lagrange.eq_interpolate_of_eval_eq (fun u => (ys.getD u 0 : ZMod p))
        hinj hdeg_lt heq_f).symm
    rw [hlen, Function.iterate_succ_apply]
    have hstep : checkStep ctx
        ⟨[⟨pos, vals, ((ArithQBF.op o v e₁).eval (ptFun p (linVars ψ) vals)).val⟩],
          true, coinOff⟩ =
        ⟨[⟨pos + 1, updateVals (linVars ψ) vals v zRand,
          SumCheck.lagrangeEvalMod p (degreeBound ψ) zRand ys⟩], true, coinOff + width p⟩ := by
      cases o <;>
        (unfold checkStep; dsimp only [ctx];
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hget,
            checkStepTok, checkStepOp, checkStepOpBody, opHeadToken, hps₁];
          change (if (ys.all fun y => decide (y < p)) &&
              decide (operatorMod p _ (lookupPt ((linVars ψ).zip vals) v)
                (ys.getD 0 0) (ys.getD 1 0) =
                  ((ArithQBF.op _ v e₁).eval (ptFun p (linVars ψ) vals)).val) then _ else _) = _;
          rw [hys_all, hop_eq]; simp only [decide_true, Bool.and_self, ↓reduceIte]; rfl)
    rw [hstep, hlag_eq]
    exact ih (pos + 1) rest (updateVals (linVars ψ) vals v zRand) (coinOff + width p)
      hpos₁ hdrop₁ ((length_updateVals (hvlen.trans hxs_len.symm) v zRand).trans hxs_len)
      (lt_of_mem_updateVals hvlt hz_lt) hl1

/-- At most two `w`-bit blocks map to a given residue `a : ZMod p` when `w = width p`. -/
private theorem card_filter_block_mod_le_two {p : ℕ} [NeZero p] (a : ZMod p) :
    (Finset.univ.filter fun b : Fin (width p) → Bool =>
      ((readBoundedLowBits (2 * p) (List.ofFn b) % p : ℕ) : ZMod p) = a).card ≤ 2 := by
  have hp_pos : 0 < p := NeZero.pos p
  have hpow_le : 2 ^ width p ≤ 2 * p := by
    unfold width
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hp_pos.ne')
  have hof_lt : ∀ b : Fin (width p) → Bool, ofBits (List.ofFn b) < 2 ^ width p := by
    intro b
    have hgen : ∀ l : List Bool, ofBits l < 2 ^ l.length := by
      intro l
      induction l with
      | nil => decide
      | cons x xs ih =>
        simp only [ofBits, List.foldr_cons, List.length_cons, pow_succ, Nat.bit_val] at ih ⊢
        cases x <;> simp only [Bool.toNat_false, Bool.toNat_true, add_zero] <;> omega
    simpa only [List.length_ofFn] using hgen (List.ofFn b)
  have hrb : ∀ b : Fin (width p) → Bool,
      readBoundedLowBits (2 * p) (List.ofFn b) = ofBits (List.ofFn b) := by
    intro b
    rw [readBoundedLowBits, BitString.boundedBinaryValue_eq, ← ofBits_reverse,
      List.reverse_reverse, Nat.min_eq_right ((hof_lt b).le.trans hpow_le)]
  have hof_inj : Function.Injective (fun b : Fin (width p) → Bool => ofBits (List.ofFn b)) := by
    intro b₁ b₂ h
    funext i
    have htb : ∀ (l : List Bool) (j : ℕ) (hj : j < l.length), (ofBits l).testBit j = l[j]'hj := by
      intro l
      induction l with
      | nil => intro j hj; cases hj
      | cons x xs ih =>
        intro j hj
        cases j with
        | zero => simp [ofBits]
        | succ j =>
          simp only [ofBits, List.foldr_cons, Nat.testBit_bit_succ, List.getElem_cons_succ]
          exact ih j (Nat.lt_of_succ_lt_succ hj)
    have h1 := htb (List.ofFn b₁) i.val (by simp)
    have h2 := htb (List.ofFn b₂) i.val (by simp)
    dsimp only at h
    rw [h, List.getElem_ofFn] at h1
    rw [List.getElem_ofFn] at h2
    exact h1.symm.trans h2
  calc (Finset.univ.filter fun b : Fin (width p) → Bool =>
        ((readBoundedLowBits (2 * p) (List.ofFn b) % p : ℕ) : ZMod p) = a).card
      ≤ (Finset.range 2).card := by
        refine Finset.card_le_card_of_injOn (fun b => ofBits (List.ofFn b) / p) (fun b _ => ?_)
          (fun b₁ hb₁ b₂ hb₂ hdiv => ?_)
        · simp only [Finset.coe_range, Set.mem_Iio]
          exact (Nat.div_lt_iff_lt_mul hp_pos).mpr ((hof_lt b).trans_le (by omega))
        · simp only [Finset.coe_filter, Finset.mem_univ, true_and, hrb] at hb₁ hb₂
          have hm1 : ofBits (List.ofFn b₁) % p = a.val := by
            have := congrArg ZMod.val hb₁
            rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp_pos)] at this
          have hm2 : ofBits (List.ofFn b₂) % p = a.val := by
            have := congrArg ZMod.val hb₂
            rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp_pos)] at this
          apply hof_inj
          dsimp only at hdiv ⊢
          have d1 := Nat.div_add_mod (ofBits (List.ofFn b₁)) p
          have d2 := Nat.div_add_mod (ofBits (List.ofFn b₂)) p
          rw [← d1, ← d2, hdiv, hm1, hm2]
    _ = 2 := Finset.card_range 2

/-- Overwrite the `w`-bit block `[coinOff, coinOff + w)` of `r` with `b`. -/
private def overwriteBlock {C_len coinOff w : ℕ} (b : Fin w → Bool) (r : Fin C_len → Bool) :
    Fin C_len → Bool :=
  fun i => if h : coinOff ≤ i.val ∧ i.val < coinOff + w then
    b ⟨i.val - coinOff, by omega⟩ else r i

/-- Any `S : Finset (Fin C_len → Bool)` invariant under overwriting `[coinOff, coinOff + w)`
splits evenly across all `2 ^ w` values of that block. -/
private theorem two_pow_mul_card_filter_block_eq {C_len coinOff w : ℕ} (hle : coinOff + w ≤ C_len)
    (S : Finset (Fin C_len → Bool))
    (hinv : ∀ r ∈ S, ∀ b : Fin w → Bool, overwriteBlock (coinOff := coinOff) b r ∈ S)
    (b : Fin w → Bool) :
    let blk : (Fin C_len → Bool) → (Fin w → Bool) := fun r i => r ⟨coinOff + i.val, by omega⟩
    2 ^ w * (S.filter fun r => blk r = b).card = S.card := by
  intro blk
  have heq : ∀ b₁ b₂ : Fin w → Bool,
      (S.filter fun r => blk r = b₁).card = (S.filter fun r => blk r = b₂).card := by
    intro b₁ b₂
    refine Finset.card_bij (fun r _ => overwriteBlock (coinOff := coinOff) b₂ r)
      (fun r hr => ?_) (fun r₁ hr₁ r₂ hr₂ h => ?_) (fun r hr => ?_)
    · simp only [Finset.mem_filter] at hr ⊢
      refine ⟨hinv r hr.1 b₂, by funext j; simp [blk, overwriteBlock]⟩
    · simp only [Finset.mem_filter] at hr₁ hr₂
      funext i
      by_cases hi : coinOff ≤ i.val ∧ i.val < coinOff + w
      · have h1 := congrFun hr₁.2 ⟨i.val - coinOff, by omega⟩
        have h2 := congrFun hr₂.2 ⟨i.val - coinOff, by omega⟩
        simp only [blk, show coinOff + (i.val - coinOff) = i.val by omega] at h1 h2
        exact h1.trans h2.symm
      · have := congrFun h i; simpa [overwriteBlock, hi] using this
    · refine ⟨overwriteBlock (coinOff := coinOff) b₁ r, ?_, ?_⟩
      · simp only [Finset.mem_filter] at hr ⊢
        refine ⟨hinv r hr.1 b₁, by funext j; simp [blk, overwriteBlock]⟩
      · simp only [Finset.mem_filter] at hr
        funext i
        by_cases hi : coinOff ≤ i.val ∧ i.val < coinOff + w
        · simp only [overwriteBlock, hi]
          have := congrFun hr.2 ⟨i.val - coinOff, by omega⟩
          simpa [blk, show coinOff + (i.val - coinOff) = i.val by omega] using this.symm
        · simp [overwriteBlock, hi]
  have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := S) (t := Finset.univ) (g := blk)
  rw [Finset.sum_congr rfl fun b' _ => heq b' b, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul] at hfib
  simpa using hfib

/-- Pure-`ℕ` soundness induction on the deterministic Shamir stack checker. -/
private theorem checkStep_iterate_sound_card (ψ : QBF ℕ) (advSize advWidth : ℕ)
    (advBody : List Bool) (C_len : ℕ) :
    let p := modulus ψ
    let w := width p
    let mkCtx : (Fin C_len → Bool) → CheckCtx := fun r =>
      ⟨ψ.tokens, linVars ψ, (ψ.arithmetize (linVars ψ)).tokens,
        p, w, degreeBound ψ, advSize, advWidth, advBody, List.ofFn r⟩
    ∀ (e : ArithQBF ℕ) (pos : ℕ) (rest : List (ArithQBF.Kind × ℕ))
      (vals : List ℕ) (c coinOff : ℕ),
      pos < (ψ.arithmetize (linVars ψ)).tokens.length →
      (ψ.arithmetize (linVars ψ)).tokens.drop pos = e.tokens ++ rest →
      vals.length = ψ.tokens.length →
      (∀ v ∈ vals, v < p) →
      c < p →
      coinOff + e.tokens.length * w ≤ C_len →
      (c : ZMod p) ≠ e.eval (ptFun p (linVars ψ) vals) →
      p * (Finset.univ.filter fun r : Fin C_len → Bool =>
        ((checkStep (mkCtx r))^[e.tokens.length] ⟨[⟨pos, vals, c⟩], true, coinOff⟩).ok = true).card
          ≤ 2 * (e.ops * degreeBound ψ) * 2 ^ C_len := by
  intro p w mkCtx e
  have : Fact p.Prime := ⟨(prime_modulus ψ).1⟩
  have : NeZero p := ⟨(prime_modulus ψ).1.pos.ne'⟩
  have hD_lt_p : degreeBound ψ < p := by
    have hlt : primeBound ψ < p := lt_modulus ψ
    have hs1 : 1 ≤ ψ.tokens.length := List.length_pos_of_ne_nil (QBF.tokens_ne_nil ψ)
    unfold degreeBound
    unfold primeBound at hlt
    nlinarith
  have hD2 : 2 ≤ degreeBound ψ := by
    have := List.length_pos_of_ne_nil (QBF.tokens_ne_nil ψ)
    unfold degreeBound; omega
  have hxs_len : (linVars ψ).length = ψ.tokens.length := List.length_map ..
  induction e with
  | var v =>
    intro pos rest vals c coinOff hpos hdrop _ _ hc _ hne
    have hget : (ψ.arithmetize (linVars ψ)).tokens[pos]? = some (.var, v) := by
      have := congrArg List.head? hdrop; simpa [ArithQBF.tokens, List.head?_drop] using this
    have hempty : (Finset.univ.filter fun r : Fin C_len → Bool =>
        ((checkStep (mkCtx r))^[1] ⟨[⟨pos, vals, c⟩], true, coinOff⟩).ok = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ hok
      simp only [Function.iterate_one, checkStep, checkStepTok,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, mkCtx, hget, decide_eq_true_eq] at hok
      apply hne
      rw [← hok, ZMod.natCast_mod, ArithQBF.eval_var, ptFun]
    rw [show (ArithQBF.var v).tokens.length = 1 from rfl, hempty]
    simp
  | top =>
    intro pos rest vals c coinOff hpos hdrop _ _ hc _ hne
    have hget : (ψ.arithmetize (linVars ψ)).tokens[pos]? = some (.top, 0) := by
      have := congrArg List.head? hdrop; simpa [ArithQBF.tokens, List.head?_drop] using this
    have hempty : (Finset.univ.filter fun r : Fin C_len → Bool =>
        ((checkStep (mkCtx r))^[1] ⟨[⟨pos, vals, c⟩], true, coinOff⟩).ok = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ hok
      simp only [Function.iterate_one, checkStep, checkStepTok,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, mkCtx, hget, decide_eq_true_eq] at hok
      apply hne
      rw [← hok, ZMod.natCast_mod, Nat.cast_one, ArithQBF.eval_top]
    rw [show (ArithQBF.top : ArithQBF ℕ).tokens.length = 1 from rfl, hempty]
    simp
  | bot =>
    intro pos rest vals c coinOff hpos hdrop _ _ hc _ hne
    have hget : (ψ.arithmetize (linVars ψ)).tokens[pos]? = some (.bot, 0) := by
      have := congrArg List.head? hdrop; simpa [ArithQBF.tokens, List.head?_drop] using this
    have hempty : (Finset.univ.filter fun r : Fin C_len → Bool =>
        ((checkStep (mkCtx r))^[1] ⟨[⟨pos, vals, c⟩], true, coinOff⟩).ok = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ hok
      simp only [Function.iterate_one, checkStep, checkStepTok,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, mkCtx, hget, decide_eq_true_eq] at hok
      apply hne
      rw [← hok, Nat.cast_zero, ArithQBF.eval_bot]
    rw [show (ArithQBF.bot : ArithQBF ℕ).tokens.length = 1 from rfl, hempty]
    simp
  | not e₁ ih =>
    intro pos rest vals c coinOff hpos hdrop hvlen hvlt hc hclen hne
    have hget : (ψ.arithmetize (linVars ψ)).tokens[pos]? = some (.not, 0) := by
      have := congrArg List.head? hdrop; simpa [ArithQBF.tokens, List.head?_drop] using this
    have hdrop₁ : (ψ.arithmetize (linVars ψ)).tokens.drop (pos + 1) = e₁.tokens ++ rest := by
      rw [← List.drop_drop, hdrop]; rfl
    have hpos₁ : pos + 1 < (ψ.arithmetize (linVars ψ)).tokens.length := by
      have := congrArg List.length hdrop
      simp only [List.length_drop, ArithQBF.tokens, List.length_cons, List.length_append] at this
      have := length_arithTokens_pos e₁; omega
    have hne₁ : (subMod p 1 c : ZMod p) ≠ e₁.eval (ptFun p (linVars ψ) vals) := by
      intro heq; apply hne
      rw [natCast_subMod, Nat.cast_one] at heq
      rw [ArithQBF.eval_not, ← heq, sub_sub_cancel]
    have hfilt : (Finset.univ.filter fun r : Fin C_len → Bool =>
        ((checkStep (mkCtx r))^[(ArithQBF.not e₁).tokens.length]
          ⟨[⟨pos, vals, c⟩], true, coinOff⟩).ok = true) =
        (Finset.univ.filter fun r : Fin C_len → Bool =>
          ((checkStep (mkCtx r))^[e₁.tokens.length]
            ⟨[⟨pos + 1, vals, subMod p 1 c⟩], true, coinOff + w⟩).ok = true) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show (ArithQBF.not e₁).tokens.length = e₁.tokens.length + 1 from rfl,
        Function.iterate_succ_apply]
      simp [checkStep, checkStepTok, mkCtx, hget]
    rw [hfilt]
    exact ih (pos + 1) rest vals (subMod p 1 c) (coinOff + w) hpos₁ hdrop₁ hvlen hvlt
      (subMod_lt 1 c) (by simp only [ArithQBF.tokens, List.length_cons, Nat.add_mul,
        one_mul] at hclen; omega) hne₁
  | bin o e₁ e₂ ih₁ ih₂ =>
    intro pos rest vals c coinOff hpos hdrop hvlen hvlt hc hclen hne
    obtain ⟨htk, hget, hdrop₁, hdrop₂, hpos₁, hpos₂, hps₁, hps₂, hlen⟩ := arith_drop_bin_spec hdrop
    set c₁ := queryOracleVal advSize advWidth advBody ψ.tokens p w (pos + 1) vals e₁.tokens.length
    set c₂ := queryOracleVal advSize advWidth advBody ψ.tokens p w
      (pos + 1 + e₁.tokens.length) vals e₂.tokens.length
    set ok' := decide (vals.length ≤ (linVars ψ).length) &&
      (vals.all fun y => decide (y < p)) &&
      decide (c₁ < p) && decide (c₂ < p) && decide (connectiveMod p o c₁ c₂ = c)
    by_cases hok : ok' = true
    · simp only [ok', Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨_, _⟩, hc₁_lt⟩, hc₂_lt⟩, hconn⟩ := hok
      have hor : (c₁ : ZMod p) ≠ e₁.eval (ptFun p (linVars ψ) vals) ∨
          (c₂ : ZMod p) ≠ e₂.eval (ptFun p (linVars ψ) vals) := by
        by_contra! hall
        apply hne
        rw [← hconn, natCast_connectiveMod, hall.1, hall.2, ArithQBF.eval_bin]
      have hstep_r : ∀ r : Fin C_len → Bool,
          checkStep (mkCtx r) ⟨[⟨pos, vals, c⟩], true, coinOff⟩ =
            ⟨[⟨pos + 1, vals, c₁⟩, ⟨pos + 1 + e₁.tokens.length, vals, c₂⟩],
              true, coinOff + w⟩ := by
        intro r
        have hok_b : (decide (vals.length ≤ (linVars ψ).length) &&
            (vals.all fun y => decide (y < p)) &&
            decide (c₁ < p) && decide (c₂ < p) &&
            decide (connectiveMod p o c₁ c₂ = c)) = true := by
          have hvall : (vals.all fun y => decide (y < p)) = true :=
            List.all_eq_true.mpr fun v hv => decide_eq_true (hvlt v hv)
          simp [hvlen, hxs_len, hvall, hc₁_lt, hc₂_lt, hconn]
        cases o <;> simp [checkStep, checkStepTok, checkStepBin, checkStepBinInner,
          checkStepBinLeaf, mkCtx, hget, binHeadToken, hps₁, hps₂, c₁, c₂, hok_b]
      rcases hor with hne₁ | hne₂
      · have hsub_f : (Finset.univ.filter fun r : Fin C_len → Bool =>
            ((checkStep (mkCtx r))^[(ArithQBF.bin o e₁ e₂).tokens.length]
              ⟨[⟨pos, vals, c⟩], true, coinOff⟩).ok = true) ⊆
            (Finset.univ.filter fun r : Fin C_len → Bool =>
              ((checkStep (mkCtx r))^[e₁.tokens.length]
                ⟨[⟨pos + 1, vals, c₁⟩], true, coinOff + w⟩).ok = true) := by
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          rw [hlen, Function.iterate_succ_apply, hstep_r r, Function.iterate_add_apply] at hr
          have ha2 := (checkStep_iterate_append (mkCtx r) hdrop₁ vals c₁
            [⟨pos + 1 + e₁.tokens.length, vals, c₂⟩] (coinOff + w)).2
          by_contra hfalse
          rw [Bool.not_eq_true] at hfalse
          have := checkStep_iterate_false (mkCtx r) e₂.tokens.length _ (ha2.trans hfalse)
          rw [this] at hr; cases hr
        have hbd₁ := ih₁ (pos + 1) (e₂.tokens ++ rest) vals c₁ (coinOff + w) hpos₁ hdrop₁ hvlen
          hvlt hc₁_lt (by rw [htk] at hclen; simp only [List.length_cons, List.length_append,
            Nat.add_mul, one_mul] at hclen; omega) hne₁
        calc p * _ ≤ p * _ := Nat.mul_le_mul_left p (Finset.card_le_card hsub_f)
          _ ≤ 2 * (e₁.ops * degreeBound ψ) * 2 ^ C_len := hbd₁
          _ ≤ 2 * ((ArithQBF.bin o e₁ e₂).ops * degreeBound ψ) * 2 ^ C_len := by
              simp only [ArithQBF.ops]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
                (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
      · have hsub_f : (Finset.univ.filter fun r : Fin C_len → Bool =>
            ((checkStep (mkCtx r))^[(ArithQBF.bin o e₁ e₂).tokens.length]
              ⟨[⟨pos, vals, c⟩], true, coinOff⟩).ok = true) ⊆
            (Finset.univ.filter fun r : Fin C_len → Bool =>
              ((checkStep (mkCtx r))^[e₂.tokens.length]
                ⟨[⟨pos + 1 + e₁.tokens.length, vals, c₂⟩], true,
                  coinOff + w + e₁.tokens.length * w⟩).ok = true) := by
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          rw [hlen, Function.iterate_succ_apply, hstep_r r, Function.iterate_add_apply] at hr
          have ha1 := (checkStep_iterate_append (mkCtx r) hdrop₁ vals c₁
            [⟨pos + 1 + e₁.tokens.length, vals, c₂⟩] (coinOff + w)).1
          cases hmid : ((checkStep (mkCtx r))^[e₁.tokens.length]
              ⟨[⟨pos + 1, vals, c₁⟩, ⟨pos + 1 + e₁.tokens.length, vals, c₂⟩],
                true, coinOff + w⟩).ok with
          | false =>
            rw [checkStep_iterate_false (mkCtx r) e₂.tokens.length _ hmid] at hr; cases hr
          | true =>
            rw [ha1 hmid] at hr; exact hr
        have hbd₂ := ih₂ (pos + 1 + e₁.tokens.length) rest vals c₂
          (coinOff + w + e₁.tokens.length * w) hpos₂ hdrop₂ hvlen hvlt hc₂_lt
          (by rw [htk] at hclen; simp only [List.length_cons, List.length_append,
            Nat.add_mul, one_mul] at hclen; omega) hne₂
        calc p * _ ≤ p * _ := Nat.mul_le_mul_left p (Finset.card_le_card hsub_f)
          _ ≤ 2 * (e₂.ops * degreeBound ψ) * 2 ^ C_len := hbd₂
          _ ≤ 2 * ((ArithQBF.bin o e₁ e₂).ops * degreeBound ψ) * 2 ^ C_len := by
              simp only [ArithQBF.ops]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
                (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
    · have hempty : (Finset.univ.filter fun r : Fin C_len → Bool =>
          ((checkStep (mkCtx r))^[(ArithQBF.bin o e₁ e₂).tokens.length]
            ⟨[⟨pos, vals, c⟩], true, coinOff⟩).ok = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r _ hr
        rw [hlen, Function.iterate_succ_apply] at hr
        have hst : checkStep (mkCtx r) ⟨[⟨pos, vals, c⟩], true, coinOff⟩ =
            ⟨[], false, coinOff + w⟩ := by
          cases o <;> simp [checkStep, checkStepTok, checkStepBin, checkStepBinInner,
            checkStepBinLeaf, mkCtx, hget, binHeadToken, hps₁, hps₂, c₁, c₂, ok', hok]
        rw [hst, checkStep_iterate_false _ _ _ rfl] at hr
        cases hr
      simp [hempty]
  | op o v e₁ ih =>
    intro pos rest vals c coinOff hpos hdrop hvlen hvlt hc hclen hne
    obtain ⟨htk, hget, hdrop₁, hpos₁, hps₁, hv_mem, hdeg_e₁, hlen⟩ := arith_drop_op_spec hpos hdrop
    set ys := (List.range (degreeBound ψ + 1)).map fun a =>
      queryOracleVal advSize advWidth advBody ψ.tokens p w
        (pos + 1) (updateVals (linVars ψ) vals v a) e₁.tokens.length
    set ok' := (ys.all fun y => decide (y < p)) &&
      decide (operatorMod p o (lookupPt ((linVars ψ).zip vals) v)
        (ys.getD 0 0) (ys.getD 1 0) = c)
    have hclen₁ : coinOff + w + e₁.tokens.length * w ≤ C_len := by
      rw [htk] at hclen; simp only [List.length_cons, Nat.add_mul, one_mul] at hclen; omega
    have hw_le_C : w ≤ C_len := by omega
    by_cases hok : ok' = true
    · simp only [ok', Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hys_all, hop_eq⟩ := hok
      let sPoly : Polynomial (ZMod p) := Lagrange.interpolate (Finset.range (degreeBound ψ + 1))
        (fun i : ℕ => (i : ZMod p)) (fun u => (ys.getD u 0 : ZMod p))
      let tPoly : Polynomial (ZMod p) := e₁.restrict (ptFun p (linVars ψ) vals) v
      have hinj : Set.InjOn (fun i : ℕ => (i : ZMod p))
          (Finset.range (degreeBound ψ + 1) : Finset ℕ) :=
        SumCheck.natCast_injOn_range hD_lt_p
      have hs_eval_i : ∀ i ≤ degreeBound ψ,
          sPoly.eval (i : ZMod p) = (ys.getD i 0 : ZMod p) := fun i hi =>
        Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      have hs_ne_t : sPoly - tPoly ≠ 0 := by
        intro hzero
        have heq_p : sPoly = tPoly := sub_eq_zero.mp hzero
        have h0 := hs_eval_i 0 (Nat.zero_le _)
        have h1 := hs_eval_i 1 (by omega)
        rw [heq_p] at h0 h1
        dsimp only [tPoly] at h0 h1
        rw [Nat.cast_zero, ArithQBF.eval_restrict] at h0
        rw [Nat.cast_one, ArithQBF.eval_restrict] at h1
        apply hne
        rw [← hop_eq, natCast_operatorMod, ← h0, ← h1, ArithQBF.eval_op]
        rfl
      have hs_deg : sPoly.natDegree ≤ degreeBound ψ := by
        have hlt := Lagrange.degree_interpolate_lt
          (fun u => (ys.getD u 0 : ZMod p)) hinj
        rw [Finset.card_range] at hlt
        by_cases h0 : sPoly = 0
        · simp [h0]
        · exact Nat.lt_succ_iff.mp ((Polynomial.natDegree_lt_iff_degree_lt h0).mpr hlt)
      have hdiff_deg : (sPoly - tPoly).natDegree ≤ degreeBound ψ :=
        (Polynomial.natDegree_sub_le _ _).trans
          (max_le hs_deg
            ((ArithQBF.natDegree_restrict_le (ptFun p (linVars ψ) vals) e₁ v).trans hdeg_e₁))
      let blk : (Fin C_len → Bool) → (Fin w → Bool) :=
        fun r i => r ⟨coinOff + i.val, by omega⟩
      let zOf : (Fin w → Bool) → ℕ := fun b => readBoundedLowBits (2 * p) (List.ofFn b) % p
      have hslice_eq : ∀ r : Fin C_len → Bool,
          ((List.ofFn r).drop coinOff).take w = List.ofFn (blk r) := by
        intro r
        refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => ?_
        simp [blk]
      let badBlk : Finset (Fin w → Bool) :=
        Finset.univ.filter fun b =>
          (SumCheck.lagrangeEvalMod p (degreeBound ψ) (zOf b) ys : ZMod p) =
            e₁.eval (ptFun p (linVars ψ) (updateVals (linVars ψ) vals v (zOf b)))
      have hbad_card : badBlk.card ≤ 2 * degreeBound ψ := by
        have hsub_r : badBlk ⊆ (sPoly - tPoly).roots.toFinset.biUnion fun a =>
            Finset.univ.filter fun b : Fin w → Bool => ((zOf b : ℕ) : ZMod p) = a := by
          intro b hb
          simp only [badBlk, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          rw [Finset.mem_biUnion]
          refine ⟨(zOf b : ZMod p), ?_, by simp⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hs_ne_t, Polynomial.IsRoot.def,
            Polynomial.eval_sub, sub_eq_zero]
          have hlag := SumCheck.natCast_lagrangeEvalMod hD_lt_p (zOf b) ys
          rw [hlag, ptFun_updateVals (hvlen.trans hxs_len.symm) hv_mem (zOf b),
            ← ArithQBF.eval_restrict] at hb
          exact hb
        calc badBlk.card
            ≤ ((sPoly - tPoly).roots.toFinset.biUnion fun a =>
                Finset.univ.filter fun b : Fin w → Bool => ((zOf b : ℕ) : ZMod p) = a).card :=
              Finset.card_le_card hsub_r
          _ ≤ ∑ a ∈ (sPoly - tPoly).roots.toFinset,
                (Finset.univ.filter fun b : Fin w → Bool => ((zOf b : ℕ) : ZMod p) = a).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _a ∈ (sPoly - tPoly).roots.toFinset, 2 :=
              Finset.sum_le_sum fun a _ => card_filter_block_mod_le_two a
          _ = (sPoly - tPoly).roots.toFinset.card * 2 := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (sPoly - tPoly).roots.card * 2 :=
              Nat.mul_le_mul_right 2 (Multiset.toFinset_card_le _)
          _ ≤ (sPoly - tPoly).natDegree * 2 :=
              Nat.mul_le_mul_right 2 (Polynomial.card_roots' _)
          _ ≤ degreeBound ψ * 2 := Nat.mul_le_mul_right 2 hdiff_deg
          _ = 2 * degreeBound ψ := by ring
      -- Partition `good` coins by `blk r`.
      let good : Finset (Fin C_len → Bool) := Finset.univ.filter fun r : Fin C_len → Bool =>
        ((checkStep (mkCtx r))^[(ArithQBF.op o v e₁).tokens.length]
          ⟨[⟨pos, vals, c⟩], true, coinOff⟩).ok = true
      have hfiber_card : ∀ b : Fin w → Bool,
          (Finset.univ.filter fun r : Fin C_len → Bool => blk r = b).card = 2 ^ (C_len - w) := by
        intro b
        have heq := two_pow_mul_card_filter_block_eq (by omega : coinOff + w ≤ C_len)
          Finset.univ (fun _ _ _ => Finset.mem_univ _) b
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at heq
        have hpow : 2 ^ C_len = 2 ^ w * 2 ^ (C_len - w) := by
          rw [← pow_add, Nat.add_sub_cancel' hw_le_C]
        exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ w) (heq.trans hpow)
      have hgood_split : good.card =
          ∑ b : Fin w → Bool, (good.filter fun r => blk r = b).card := by
        symm
        simpa using Finset.sum_card_fiberwise_eq_card_filter (s := good) (t := Finset.univ)
          (g := blk)
      have hterm_le : ∀ b : Fin w → Bool,
          p * (good.filter fun r => blk r = b).card ≤
            (if b ∈ badBlk then 2 ^ w else 2 * (e₁.ops * degreeBound ψ)) * 2 ^ (C_len - w) := by
        intro b
        by_cases hb : b ∈ badBlk
        · simp only [hb, ↓reduceIte]
          have hsub_f : (good.filter fun r => blk r = b) ⊆
              (Finset.univ.filter fun r : Fin C_len → Bool => blk r = b) :=
            fun r hr => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.2
          have hp_le : p ≤ 2 ^ w := (Nat.lt_pow_succ_log_self Nat.one_lt_two p).le
          calc p * (good.filter fun r => blk r = b).card
              ≤ p * (Finset.univ.filter fun r : Fin C_len → Bool => blk r = b).card :=
                Nat.mul_le_mul_left p (Finset.card_le_card hsub_f)
            _ = p * 2 ^ (C_len - w) := by rw [hfiber_card b]
            _ ≤ 2 ^ w * 2 ^ (C_len - w) := Nat.mul_le_mul_right _ hp_le
        · simp only [hb, ↓reduceIte]
          simp only [badBlk, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          set c'_b := SumCheck.lagrangeEvalMod p (degreeBound ψ) (zOf b) ys
          set vals'_b := updateVals (linVars ψ) vals v (zOf b)
          have hrec_eq : ∀ r : Fin C_len → Bool, blk r = b →
              (((checkStep (mkCtx r))^[(ArithQBF.op o v e₁).tokens.length]
                ⟨[⟨pos, vals, c⟩], true, coinOff⟩).ok = true ↔
               ((checkStep (mkCtx r))^[e₁.tokens.length]
                ⟨[⟨pos + 1, vals'_b, c'_b⟩], true, coinOff + w⟩).ok = true) := by
            intro r hrb
            rw [hlen, Function.iterate_succ_apply]
            have hst : checkStep (mkCtx r) ⟨[⟨pos, vals, c⟩], true, coinOff⟩ =
                ⟨[⟨pos + 1, vals'_b, c'_b⟩], true, coinOff + w⟩ := by
              have hsl : (List.take w (List.drop coinOff (List.ofFn r))) = List.ofFn b := by
                rw [hslice_eq r, hrb]
              cases o <;>
                (unfold checkStep; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mkCtx,
                  hget, checkStepTok, checkStepOp, checkStepOpBody, opHeadToken, hps₁];
                  change (if (ys.all fun y => decide (y < p)) &&
                      decide (operatorMod p _ (lookupPt ((linVars ψ).zip vals) v)
                        (ys.getD 0 0) (ys.getD 1 0) = c) then _ else _) = _;
                  rw [hys_all, hop_eq]; simp only [decide_true, Bool.and_self, ↓reduceIte, hsl];
                  rfl)
            rw [hst]
          let good₁ : Finset (Fin C_len → Bool) := Finset.univ.filter fun r =>
            ((checkStep (mkCtx r))^[e₁.tokens.length]
              ⟨[⟨pos + 1, vals'_b, c'_b⟩], true, coinOff + w⟩).ok = true
          have hfilt_eq : (good.filter fun r => blk r = b) = good₁.filter fun r => blk r = b := by
            ext r
            simp only [good, good₁, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨h1, h2⟩ => ⟨(hrec_eq r h2).mp h1, h2⟩,
              fun ⟨h1, h2⟩ => ⟨(hrec_eq r h2).mpr h1, h2⟩⟩
          -- Every `blk` fiber of `good₁` has equal cardinality (ignores `[coinOff, coinOff + w)`).
          have hsum_g : 2 ^ w * (good₁.filter fun r => blk r = b).card = good₁.card :=
            two_pow_mul_card_filter_block_eq (by omega : coinOff + w ≤ C_len) good₁
              (fun r hr b' => by
                simp only [good₁, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
                have hdrop_ow : (List.ofFn (overwriteBlock (coinOff := coinOff) b' r)).drop
                    (coinOff + w) = (List.ofFn r).drop (coinOff + w) := by
                  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
                  simp only [List.getElem_drop, List.getElem_ofFn, overwriteBlock]
                  split_ifs with h <;> [omega; rfl]
                rw [checkStep_iterate_coins_congr (mkCtx (overwriteBlock (coinOff := coinOff) b' r))
                  (mkCtx r) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                  e₁.tokens.length ⟨[⟨pos + 1, vals'_b, c'_b⟩], true, coinOff + w⟩ hdrop_ow]
                exact hr) b
          have hih := ih (pos + 1) rest vals'_b c'_b (coinOff + w) hpos₁ hdrop₁
            ((length_updateVals (hvlen.trans hxs_len.symm) v (zOf b)).trans hxs_len)
            (lt_of_mem_updateVals hvlt (Nat.mod_lt _ (prime_modulus ψ).1.pos))
            (SumCheck.lagrangeEvalMod_lt (prime_modulus ψ).1.pos _ _ _) hclen₁ hb
          have hpow : 2 ^ C_len = 2 ^ w * 2 ^ (C_len - w) := by
            rw [← pow_add, Nat.add_sub_cancel' hw_le_C]
          rw [hfilt_eq]
          refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 ^ w)
          calc 2 ^ w * (p * (good₁.filter fun r => blk r = b).card)
              = p * (2 ^ w * (good₁.filter fun r => blk r = b).card) := by ring
            _ = p * good₁.card := by rw [hsum_g]
            _ ≤ 2 * (e₁.ops * degreeBound ψ) * 2 ^ C_len := hih
            _ = 2 ^ w * (2 * (e₁.ops * degreeBound ψ) * 2 ^ (C_len - w)) := by
                rw [hpow]; ring
      have hpow : 2 ^ w * 2 ^ (C_len - w) = 2 ^ C_len := by
        rw [← pow_add, Nat.add_sub_cancel' hw_le_C]
      calc p * good.card
          = ∑ b : Fin w → Bool, p * (good.filter fun r => blk r = b).card := by
              rw [hgood_split, Finset.mul_sum]
        _ ≤ ∑ b : Fin w → Bool,
              (if b ∈ badBlk then 2 ^ w else 2 * (e₁.ops * degreeBound ψ)) * 2 ^ (C_len - w) :=
              Finset.sum_le_sum fun b _ => hterm_le b
        _ ≤ ∑ b : Fin w → Bool,
              ((if b ∈ badBlk then 2 ^ w else 0) + 2 * (e₁.ops * degreeBound ψ)) *
                2 ^ (C_len - w) :=
              Finset.sum_le_sum fun b _ => Nat.mul_le_mul_right _ (by split_ifs <;> omega)
        _ = (∑ b : Fin w → Bool, if b ∈ badBlk then 2 ^ w else 0) * 2 ^ (C_len - w) +
              (∑ _b : Fin w → Bool, 2 * (e₁.ops * degreeBound ψ)) * 2 ^ (C_len - w) := by
              rw [← Finset.sum_mul, Finset.sum_add_distrib, add_mul]
        _ = badBlk.card * (2 ^ w * 2 ^ (C_len - w)) +
              2 * (e₁.ops * degreeBound ψ) * (2 ^ w * 2 ^ (C_len - w)) := by
              have h1 : (∑ b : Fin w → Bool, if b ∈ badBlk then 2 ^ w else 0) =
                  badBlk.card * 2 ^ w := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                  Finset.sum_const, smul_eq_mul]
              have h2 : (∑ _b : Fin w → Bool, 2 * (e₁.ops * degreeBound ψ)) =
                  2 ^ w * (2 * (e₁.ops * degreeBound ψ)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                  Fintype.card_fin, smul_eq_mul]
              rw [h1, h2]; ring
        _ = (badBlk.card + 2 * (e₁.ops * degreeBound ψ)) * 2 ^ C_len := by rw [hpow]; ring
        _ ≤ (2 * degreeBound ψ + 2 * (e₁.ops * degreeBound ψ)) * 2 ^ C_len :=
              Nat.mul_le_mul_right _ (Nat.add_le_add_right hbad_card _)
        _ = 2 * ((ArithQBF.op o v e₁).ops * degreeBound ψ) * 2 ^ C_len := by
              simp only [ArithQBF.ops]; ring
    · have hempty : (Finset.univ.filter fun r : Fin C_len → Bool =>
          ((checkStep (mkCtx r))^[(ArithQBF.op o v e₁).tokens.length]
            ⟨[⟨pos, vals, c⟩], true, coinOff⟩).ok = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r _ hr
        rw [hlen, Function.iterate_succ_apply] at hr
        have hst : checkStep (mkCtx r) ⟨[⟨pos, vals, c⟩], true, coinOff⟩ =
            ⟨[], false, coinOff + w⟩ := by
          simp only [Bool.not_eq_true] at hok
          cases o <;>
            (unfold checkStep; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mkCtx,
              hget, checkStepTok, checkStepOp, checkStepOpBody, opHeadToken, hps₁];
              change (if ok' = true then _ else _) = _; rw [hok]; rfl)
        rw [hst, checkStep_iterate_false _ _ _ rfl] at hr
        cases hr
      simp [hempty]

/-- **Shamir instance-checkability of `downwardQBFValueLanguage`**: polynomial advice bound
`advicePoly = 4 * (X + 1) ^ 3`, polynomial coin length `coinPoly = X ^ 2`, **perfect completeness**
(`acceptCount = 2 ^ coinPoly.eval |z|`), and soundness error at most `1 / 3`
(`3 * acceptCount ≤ 2 ^ coinPoly.eval |z|`) against every advice string `u`. -/
theorem exists_selfCheck_downwardQBFValueLanguage :
    ∃ (advicePoly coinPoly : Polynomial ℕ),
      (∀ z : List Bool, z ∈ downwardQBFValueLanguage →
        ∃ u : List Bool,
          u.length ≤ advicePoly.eval
            (z.length + (Finset.range (z.length + 1)).sup
              (fun j => complexity interpretation (single (downwardQBFValueLanguage.slice j)))) ∧
          acceptCount (fun p => downwardQBFVerifier ((p.1, u), p.2)) z
            (coinPoly.eval z.length) = 2 ^ (coinPoly.eval z.length)) ∧
      (∀ z : List Bool, z ∉ downwardQBFValueLanguage → ∀ u : List Bool,
        3 * acceptCount (fun p => downwardQBFVerifier ((p.1, u), p.2)) z
          (coinPoly.eval z.length) ≤ 2 ^ (coinPoly.eval z.length)) := by
  refine ⟨4 * (Polynomial.X + 1) ^ 3, Polynomial.X ^ 2, ?_, ?_⟩
  · -- Perfect completeness
    intro z hz
    obtain ⟨ψ, pos, vals, bitIdx, e, rest, hpos, hdrop, hvlen, hvlt, hbit, rfl, hval_bit⟩ := hz
    set m := (encodeDownwardQBF ψ pos vals bitIdx e.tokens.length).length
    set s := (Finset.range (m + 1)).sup
      (fun j => complexity interpretation (single (downwardQBFValueLanguage.slice j)))
    choose C hC_comp hC_size using fun j : ℕ =>
      exists_computes_size_eq_complexity (I := interpretation)
        (f := single (downwardQBFValueLanguage.slice j))
    have hs_le : ∀ j ≤ m, (C j).size ≤ s := fun j hj => by
      rw [hC_size j]
      exact Finset.le_sup (f := fun j =>
        complexity interpretation (single (downwardQBFValueLanguage.slice j)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    let u : List Bool := List.replicate s true ++ [false] ++ familyAdvice m s C
    refine ⟨u, ?_, ?_⟩
    · have hu_len : u.length = s + 1 + (m + 1) * certLength m s := by
        simp only [u, List.length_append, List.length_replicate, List.length_singleton,
          length_familyAdvice hs_le]
      have hcl := certLength_le_three_mul_sq m s
      have heval : (4 * (Polynomial.X + 1) ^ 3).eval (m + s) = 4 * (m + s + 1) ^ 3 := by
        simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add]
      rw [hu_len, heval]
      have h1 : (m + 1) * certLength m s ≤ (m + s + 1) * (3 * (m + s + 1) ^ 2) :=
        Nat.mul_le_mul (by omega) hcl
      have h2 : s + 1 ≤ (m + s + 1) ^ 3 := by
        have hpos1 : 1 ≤ m + s + 1 := by omega
        calc s + 1 ≤ m + s + 1 := by omega
          _ ≤ (m + s + 1) ^ 3 := Nat.le_self_pow (by decide) _
      have h3 : (m + s + 1) * (3 * (m + s + 1) ^ 2) = 3 * (m + s + 1) ^ 3 := by ring
      omega
    · have hdec := decodeDownwardQBF_encode hpos hdrop hvlen hvlt hbit
      have htw : (u.takeWhile (· == true)).length = s := by
        simp only [u, List.append_assoc]
        rw [List.takeWhile_append_of_pos (fun b hmem => by
          rw [List.mem_replicate] at hmem; simp [hmem.2])]
        simp
      have hget_f : u[s]? = some false := by
        simp only [u, List.append_assoc]
        rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
          List.singleton_append, List.getElem?_cons_zero]
      have hdrop_u : u.drop (s + 1) = familyAdvice m s C := by
        simp only [u, List.append_assoc]
        rw [show s + 1 = (List.replicate s true).length + 1 by simp,
          ← List.drop_drop, List.drop_left, List.singleton_append,
          List.drop_one, List.tail_cons]
      have hm_eq : m = downwardQBFBase (encQBF ψ).length + e.tokens.length := by
        have hv_le : vals.length * width (modulus ψ) ≤ downwardQBFValsWidth (encQBF ψ).length := by
          have hs' : ψ.tokens.length ≤ (encQBF ψ).length := by
            have := three_mul_length_tokens_le ψ; omega
          rw [hvlen, downwardQBFValsWidth]
          exact Nat.mul_le_mul hs' (width_modulus_lt_maxWidth ψ).le
        exact length_encodeDownwardQBFRaw hv_le
      have hq := queryOracleVal_eq_true_val hs_le (fun j _ => hC_comp j)
        hpos hdrop hvlen hvlt hm_eq.ge
      have : NeZero (modulus ψ) := ⟨(prime_modulus ψ).1.pos.ne'⟩
      rw [acceptCount]
      have hall : ∀ r : Fin ((Polynomial.X ^ 2).eval m) → Bool,
          downwardQBFVerifier ((encodeDownwardQBF ψ pos vals bitIdx e.tokens.length, u),
            List.ofFn r) = true := by
        intro r
        have hq' : queryOracleVal s (certLength m s) (familyAdvice m s C) ψ.tokens
            (modulus ψ) (width (modulus ψ)) pos vals e.tokens.length =
            (e.eval (ptFun (modulus ψ) (linVars ψ) vals)).val := hq
        have hval_lt : (e.eval (ptFun (modulus ψ) (linVars ψ) vals)).val < modulus ψ :=
          ZMod.val_lt _
        have hval_b : (e.eval (ptFun (modulus ψ) (linVars ψ) vals)).val.testBit bitIdx = true :=
          hval_bit
        have harith : ψ.tokens.flatMap (QBF.expandToken (ψ.tokens.map Prod.snd)) =
            (ψ.arithmetize (linVars ψ)).tokens := (QBF.tokens_arithmetize (linVars ψ) ψ).symm
        unfold downwardQBFVerifier downwardQBFVerifierBody
        dsimp only
        rw [hdec]
        dsimp only [Option.elim_some]
        rw [htw, hget_f]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdrop_u,
          modulusOfTokens_tokens]
        change (if decide (queryOracleVal s (certLength m s) (familyAdvice m s C) ψ.tokens
              (modulus ψ) (width (modulus ψ)) pos vals e.tokens.length < modulus ψ) &&
            (queryOracleVal s (certLength m s) (familyAdvice m s C) ψ.tokens
              (modulus ψ) (width (modulus ψ)) pos vals e.tokens.length).testBit bitIdx then _
          else false) = true
        rw [hq', decide_eq_true hval_lt, hval_b, Bool.and_self]
        simp only [↓reduceIte]
        simpa only [harith, linVars, degreeBound] using
          checkStep_iterate_honest hs_le (fun j _ => hC_comp j) ψ (List.ofFn r)
            e pos rest vals 0 hpos hdrop hvlen hvlt hm_eq.ge
      rw [Finset.filter_true_of_mem fun r _ => hall r, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
  · -- Soundness ≤ 1/3
    intro z hnot u
    cases hdec : decodeDownwardQBF z with
    | none =>
      have h0 : acceptCount (fun p => downwardQBFVerifier ((p.1, u), p.2)) z
          ((Polynomial.X ^ 2).eval z.length) = 0 := by
        rw [acceptCount_eq_zero_iff]; intro r; simp [downwardQBFVerifier, hdec]
      rw [h0, mul_zero]; exact Nat.zero_le _
    | some d =>
      obtain ⟨ψ, e, rest, hd_toks, hd_len, hz_len, _, _, hpos, hdrop, helen, hvlen, hvlt,
        hbit, hz_eq⟩ := decodeDownwardQBF_sound hdec
      set advSize := (u.takeWhile (· == true)).length
      by_cases hflag : (u[advSize]? != some false) = true
      · have h0 : acceptCount (fun p => downwardQBFVerifier ((p.1, u), p.2)) z
            ((Polynomial.X ^ 2).eval z.length) = 0 := by
          rw [acceptCount_eq_zero_iff]; intro r
          unfold downwardQBFVerifier downwardQBFVerifierBody
          dsimp only; rw [hdec]; dsimp only [Option.elim_some]
          change (if (u[advSize]? != some false) = true then false else _) = false
          simp only [hflag, ↓reduceIte]
        rw [h0, mul_zero]; exact Nat.zero_le _
      · simp only [Bool.not_eq_true] at hflag
        set advBody := u.drop (advSize + 1)
        set advWidth := certLength z.length advSize
        set p := modulus ψ
        set w := width p
        set c := queryOracleVal advSize advWidth advBody ψ.tokens p w d.pos d.vals e.tokens.length
        by_cases hcb : (decide (c < p) && c.testBit d.bitIdx) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcb
          obtain ⟨hc_lt, hc_bit⟩ := hcb
          have hne : (c : ZMod p) ≠ e.eval (ptFun p (linVars ψ) d.vals) := by
            intro heq
            apply hnot
            rw [hz_eq, ← helen, mem_downwardQBFValueLanguage_encode_iff hpos hdrop hvlen hvlt hbit]
            have hval_eq : (e.eval (ptFun p (linVars ψ) d.vals)).val = c := by
              rw [← heq, ZMod.val_natCast_of_lt hc_lt]
            change (e.eval (ptFun p (linVars ψ) d.vals)).val.testBit d.bitIdx = true
            rw [hval_eq]
            exact hc_bit
          have : NeZero p := ⟨(prime_modulus ψ).1.pos.ne'⟩
          have hclen : 0 + e.tokens.length * w ≤ (Polynomial.X ^ 2).eval z.length := by
            simp only [Nat.zero_add, Polynomial.eval_pow, Polynomial.eval_X]
            rw [sq]
            have hw_le : w ≤ z.length := by
              have h1 := width_modulus_lt_maxWidth ψ
              have h2 := downwardQBFMaxWidth_le_base (encQBF ψ).length
              rw [← hd_len] at h1 h2
              dsimp only [w, p]
              omega
            have he_le : e.tokens.length ≤ z.length := by omega
            exact Nat.mul_le_mul he_le hw_le
          have hbd := checkStep_iterate_sound_card ψ advSize advWidth advBody
            ((Polynomial.X ^ 2).eval z.length) e d.pos rest d.vals c 0 hpos hdrop hvlen hvlt
            hc_lt hclen hne
          have harith : ψ.tokens.flatMap (QBF.expandToken (ψ.tokens.map Prod.snd)) =
              (ψ.arithmetize (linVars ψ)).tokens := (QBF.tokens_arithmetize (linVars ψ) ψ).symm
          have hsp_eq : d.span = e.tokens.length := helen.symm
          have hacc_eq : acceptCount (fun q => downwardQBFVerifier ((q.1, u), q.2)) z
              ((Polynomial.X ^ 2).eval z.length) =
              (Finset.univ.filter fun r : Fin ((Polynomial.X ^ 2).eval z.length) → Bool =>
                ((checkStep ⟨ψ.tokens, linVars ψ, (ψ.arithmetize (linVars ψ)).tokens,
                  p, w, degreeBound ψ, advSize, advWidth, advBody, List.ofFn r⟩)^[e.tokens.length]
                  ⟨[⟨d.pos, d.vals, c⟩], true, 0⟩).ok = true).card := by
            unfold acceptCount
            congr 1; ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            unfold downwardQBFVerifier downwardQBFVerifierBody
            dsimp only; rw [hdec]; dsimp only [Option.elim_some]
            change ((if (u[advSize]? != some false) = true then false else _) = true) ↔ _
            simp only [hflag, Bool.false_eq_true, ↓reduceIte, hd_toks, modulusOfTokens_tokens,
              hsp_eq]
            change ((if decide (c < p) && c.testBit d.bitIdx then _ else false) = true) ↔ _
            simp only [decide_eq_true hc_lt, hc_bit, Bool.and_self, ↓reduceIte, harith, linVars,
              degreeBound, advBody, advWidth, p, w]
            rfl
          have h6_le_p : 6 * (e.ops * degreeBound ψ) ≤ p := by
            have hops : e.ops ≤ ψ.tokens.length * (ψ.tokens.length + 1) :=
              (ops_le_length_tokens e).trans
                ((subformula_bounds_of_drop (ψ.arithmetize (linVars ψ)) [] d.pos hpos
                  (by simpa only [List.append_nil] using hdrop)).2.1.trans
                  (length_arithTokens_le ψ))
            have hlt := lt_modulus ψ
            calc 6 * (e.ops * degreeBound ψ)
                ≤ 6 * ((ψ.tokens.length * (ψ.tokens.length + 1)) * (2 * ψ.tokens.length)) :=
                  Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right _ hops)
              _ = primeBound ψ := by unfold primeBound; ring
              _ ≤ p := hlt.le
          rw [hacc_eq]
          refine Nat.le_of_mul_le_mul_left ?_ (prime_modulus ψ).1.pos
          calc p * (3 * _) = 3 * (p * _) := by ring
            _ ≤ 3 * (2 * (e.ops * degreeBound ψ) * 2 ^ ((Polynomial.X ^ 2).eval z.length)) :=
                Nat.mul_le_mul_left 3 hbd
            _ = (6 * (e.ops * degreeBound ψ)) * 2 ^ ((Polynomial.X ^ 2).eval z.length) := by ring
            _ ≤ p * 2 ^ ((Polynomial.X ^ 2).eval z.length) := Nat.mul_le_mul_right _ h6_le_p
        · have h0 : acceptCount (fun q => downwardQBFVerifier ((q.1, u), q.2)) z
              ((Polynomial.X ^ 2).eval z.length) = 0 := by
            rw [acceptCount_eq_zero_iff]; intro r
            unfold downwardQBFVerifier downwardQBFVerifierBody
            dsimp only; rw [hdec]; dsimp only [Option.elim_some]
            change (if (u[advSize]? != some false) = true then false else _) = false
            simp only [hflag, Bool.false_eq_true, ↓reduceIte, hd_toks, modulusOfTokens_tokens,
              ← helen]
            change (if (decide (c < p) && c.testBit d.bitIdx) = true then _ else false) = false
            simp only [Bool.not_eq_true] at hcb
            rw [hcb]
            rfl
          rw [h0, mul_zero]; exact Nat.zero_le _

private def checkStepGrowth (ctx : CheckCtx) : ℕ :=
  32 * (ctx.arithToks.length + ctx.xs.length * (2 * ctx.modP + 2) + ctx.modP + ctx.widthW + 8)

private theorem polyBounded_checkStepGrowth :
    PolyBounded (fun ctx => (encCheckCtx ctx).length) checkStepGrowth := by
  have hctx_len : ∀ ctx : CheckCtx,
      (encCheckCtx ctx).length =
        2 * (encList TQBF.encToken ctx.qbfToks).length + 1 +
        (2 * (encList encNat ctx.xs).length + 1 +
        (2 * (encList encArithToken ctx.arithToks).length + 1 +
        (2 * ctx.modP + 1 +
        (2 * ctx.widthW + 1 +
        (2 * ctx.degD + 1 +
        (2 * ctx.advSize + 1 +
        (2 * ctx.advWidth + 1 +
        (2 * ctx.advBody.length + 1 + ctx.coins.length)))))))) := by
    intro ctx
    rw [encCheckCtx_apply]
    simp only [encCheckCtxFields, length_encProd, encUnary_apply, List.length_replicate,
      encBits_apply]
  have hlen_at : ∀ ctx, ctx.arithToks.length ≤ (encCheckCtx ctx).length := by
    intro ctx
    have h1 : ctx.arithToks.length ≤ (encList encArithToken ctx.arithToks).length := by
      rw [length_encList]
      induction ctx.arithToks with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    rw [hctx_len]; omega
  have hlen_xs : ∀ ctx, ctx.xs.length ≤ (encCheckCtx ctx).length := by
    intro ctx
    have h1 : ctx.xs.length ≤ (encList encNat ctx.xs).length := by
      rw [length_encList]
      induction ctx.xs with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    rw [hctx_len]; omega
  have hlen_p : ∀ ctx, ctx.modP ≤ (encCheckCtx ctx).length := by
    intro ctx; rw [hctx_len]; omega
  have hlen_w : ∀ ctx, ctx.widthW ≤ (encCheckCtx ctx).length := by
    intro ctx; rw [hctx_len]; omega
  refine ⟨fun L => 512 * (L + 1) ^ 2,
    Cslib.polynomiallyBounded_iff_le.mpr ⟨512, 2, fun _ => le_rfl⟩, fun ctx => ?_⟩
  set L := (encCheckCtx ctx).length
  have h1 := hlen_at ctx; have h2 := hlen_xs ctx; have h3 := hlen_p ctx; have h4 := hlen_w ctx
  have hmul : ctx.xs.length * (2 * ctx.modP + 2) ≤ (L + 1) * (2 * (L + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hlin : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by decide) _
  have hsq : (L + 1) * (2 * (L + 1)) = 2 * (L + 1) ^ 2 := by ring
  have h1sq : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  change checkStepGrowth ctx ≤ 512 * (L + 1) ^ 2
  dsimp only [checkStepGrowth]; omega

private theorem checkStep_enc_length_le (ctx : CheckCtx) (st : CheckState) :
    (encCheckState (checkStep ctx st)).length ≤
      (encCheckState st).length + checkStepGrowth ctx := by
  have hclaim_len : ∀ (pos : ℕ) (vals : List ℕ) (c : ℕ),
      (encCheckClaim ⟨pos, vals, c⟩).length =
        2 * pos + 1 + (2 * (encList encUnary vals).length + 1 + c) := by
    intro pos vals c
    simp only [encCheckClaim_apply, encCheckClaimFields, length_encProd, encUnary_apply,
      List.length_replicate]
  have hvals_enc_le : ∀ (p : ℕ) (vals : List ℕ), (∀ v ∈ vals, v < p) →
      (encList encUnary vals).length ≤ vals.length * (2 * p + 1) := by
    intro p vals hv
    rw [length_encList]
    induction vals with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, encUnary_apply, List.length_replicate,
        List.length_cons, add_mul, one_mul, add_comm (l.length * _)]
      have ha := hv a List.mem_cons_self
      have hl := ih fun b hb => hv b (List.mem_cons_of_mem _ hb)
      exact Nat.add_le_add (by omega) hl
  have hst_len : ∀ s : CheckState, (encCheckState s).length =
      2 * (encList encCheckClaim s.stack).length + 1 + (3 + s.coinOff) := by
    intro s
    rw [encCheckState_apply]
    simp only [encCheckStateFields, length_encProd, encBool_apply, encUnary_apply,
      List.length_replicate]
    cases s.ok <;> simp
  have hfail_le : ∀ s : CheckState,
      (encCheckState ⟨[], false, s.coinOff + ctx.widthW⟩).length ≤
        (encCheckState s).length + checkStepGrowth ctx := by
    intro s
    rw [hst_len, hst_len, encList_nil, List.length_nil]
    dsimp only [checkStepGrowth]; omega
  rcases st with ⟨stk, okv, off⟩
  cases okv with
  | false =>
    simp only [checkStep, Bool.not_false, ↓reduceIte]
    rw [hst_len, hst_len, encList_nil, List.length_nil]
    dsimp only [checkStepGrowth]; omega
  | true =>
    cases stk with
    | nil =>
      simp only [checkStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_add_right _ _
    | cons hd tl =>
      rcases hd with ⟨pos, vals, c⟩
      simp only [checkStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hgt : ctx.arithToks[pos]? with
      | none => exact hfail_le ⟨⟨pos, vals, c⟩ :: tl, true, off⟩
      | some tk =>
        have hpos_lt : pos < ctx.arithToks.length := (List.getElem?_eq_some_iff.mp hgt).1
        rcases tk with ⟨kd, v⟩
        cases kd with
        | var | top | bot =>
          dsimp only [checkStepTok]
          rw [hst_len, hst_len, encList_cons, List.length_append, length_delimit]
          dsimp only [checkStepGrowth]; omega
        | not =>
          dsimp only [checkStepTok]
          rw [hst_len, hst_len, encList_cons, encList_cons, List.length_append,
            List.length_append, length_delimit, length_delimit, hclaim_len, hclaim_len]
          have hsub_le : subMod ctx.modP 1 c ≤ ctx.modP + 1 := by
            by_cases hp0 : ctx.modP = 0
            · simp [subMod, hp0]
            · have : NeZero ctx.modP := ⟨hp0⟩; exact (subMod_lt 1 c).le.trans (Nat.le_succ _)
          dsimp only [checkStepGrowth]; omega
        | and | or =>
          dsimp only [checkStepTok, checkStepBin, checkStepBinInner, checkStepBinLeaf]
          cases hsp1 : prefixSpan arithTokenArity (ctx.arithToks.drop (pos + 1)) with
          | none => exact hfail_le ⟨⟨pos, vals, c⟩ :: tl, true, off⟩
          | some h₁ =>
            dsimp only
            cases hsp2 : prefixSpan arithTokenArity (ctx.arithToks.drop (pos + 1 + h₁)) with
            | none => exact hfail_le ⟨⟨pos, vals, c⟩ :: tl, true, off⟩
            | some h₂ =>
              dsimp only
              have hh1_le : h₁ ≤ ctx.arithToks.length := by
                obtain ⟨e₁, r₁, heq, rfl⟩ := exists_arith_of_prefixSpan hsp1
                have := congrArg List.length heq
                simp only [List.length_drop, List.length_append] at this; omega
              split_ifs with hok
              · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
                obtain ⟨⟨⟨⟨hvl, hva⟩, hc1⟩, hc2⟩, _⟩ := hok
                have hvenc : (encList encUnary vals).length ≤
                    ctx.xs.length * (2 * ctx.modP + 2) :=
                  (hvals_enc_le ctx.modP vals hva).trans
                    (Nat.mul_le_mul hvl (by omega))
                rw [hst_len, hst_len, encList_cons, encList_cons, encList_cons,
                  List.length_append, List.length_append, List.length_append,
                  length_delimit, length_delimit, length_delimit,
                  hclaim_len, hclaim_len, hclaim_len]
                dsimp only [checkStepGrowth]
                omega
              · exact hfail_le ⟨⟨pos, vals, c⟩ :: tl, true, off⟩
        | ex | all | lin =>
          dsimp only [checkStepTok, checkStepOp, checkStepOpBody]
          cases hsp1 : prefixSpan arithTokenArity (ctx.arithToks.drop (pos + 1)) with
          | none => exact hfail_le ⟨⟨pos, vals, c⟩ :: tl, true, off⟩
          | some h₁ =>
            dsimp only
            split_ifs with hok
            · by_cases hp0 : ctx.modP = 0
              · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_map, List.mem_range,
                  forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
                  decide_eq_true_eq] at hok
                have hlt0 := hok.1 0 (Nat.zero_lt_succ _)
                omega
              · have hp_pos : 0 < ctx.modP := Nat.pos_of_ne_zero hp0
                have hlag_lt := SumCheck.lagrangeEvalMod_lt hp_pos ctx.degD
                  (readBoundedLowBits (2 * ctx.modP) ((ctx.coins.drop off).take ctx.widthW) %
                    ctx.modP)
                  ((List.range (ctx.degD + 1)).map fun a =>
                    queryOracleVal ctx.advSize ctx.advWidth ctx.advBody ctx.qbfToks
                      ctx.modP ctx.widthW (pos + 1) (updateVals ctx.xs vals v a) h₁)
                have hz_lt : readBoundedLowBits (2 * ctx.modP)
                    ((ctx.coins.drop off).take ctx.widthW) % ctx.modP < ctx.modP :=
                  Nat.mod_lt _ hp_pos
                have hu_enc : (encList encUnary (updateVals ctx.xs vals v
                    (readBoundedLowBits (2 * ctx.modP)
                      ((ctx.coins.drop off).take ctx.widthW) % ctx.modP))).length ≤
                    (encList encUnary vals).length + ctx.xs.length * (2 * ctx.modP + 2) := by
                  have hgen : ∀ (xs' vals' : List ℕ) (z : ℕ), z < ctx.modP →
                      (encList encUnary (updateVals xs' vals' v z)).length ≤
                        (encList encUnary vals').length + xs'.length * (2 * ctx.modP + 2) := by
                    intro xs'
                    induction xs' with
                    | nil => intro vals' _ _; simp [updateVals]
                    | cons a xs' ih =>
                      intro vals' z hz
                      cases vals' with
                      | nil => simp [updateVals]
                      | cons b vals' =>
                        rw [updateVals, List.zip_cons_cons, List.map_cons, encList_cons,
                          encList_cons, List.length_append, List.length_append, length_delimit,
                          length_delimit, List.length_cons, add_mul, one_mul]
                        have hrec := ih vals' z hz
                        rw [updateVals] at hrec
                        by_cases hax : (a == v) = true
                        · simp only [hax, ↓reduceIte, encUnary_apply, List.length_replicate]
                          omega
                        · simp only [hax, Bool.false_eq_true, ↓reduceIte]
                          omega
                  exact hgen ctx.xs vals _ hz_lt
                rw [hst_len, hst_len, encList_cons, encList_cons, List.length_append,
                  List.length_append, length_delimit, length_delimit, hclaim_len, hclaim_len]
                dsimp only [checkStepGrowth]; omega
            · exact hfail_le ⟨⟨pos, vals, c⟩ :: tl, true, off⟩

private theorem computableInPolyTime_updateVals {γ : Type} {encIn : γ ↪ List Bool}
    {xs : γ → List ℕ} {vals : γ → List ℕ} {x z : γ → ℕ}
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hvals : ComputableInPolyTime vals encIn (encList encUnary))
    (hx : ComputableInPolyTime x encIn encNat)
    (hz : ComputableInPolyTime z encIn encUnary) :
    ComputableInPolyTime (fun a => updateVals (xs a) (vals a) (x a) (z a))
      encIn (encList encUnary) := by
  open ComputableInPolyTime in
  unfold updateVals
  have hzip := (zip encNat encUnary).comp (hxs.prod hvals)
  have hcond : ComputableInPolyTime
      (fun p : γ × (ℕ × ℕ) => p.2.1 == x p.1)
      (encProd encIn (encProd encNat encUnary)) encBool :=
    (pt_binary_eq.comp
      (((fst encNat encUnary).comp (.snd _ _)).prod (hx.comp (.fst _ _)))).of_enc_eq fun p =>
        congrArg encBool (by by_cases h : p.2.1 = x p.1 <;> simp [h])
  exact mapWithInput hzip
    (hcond.ite (hz.comp (.fst _ _)) ((snd encNat encUnary).comp (.snd _ _)))

private theorem computableInPolyTime_queryOracleVal {γ : Type} {encIn : γ ↪ List Bool}
    {s aw : γ → ℕ} {ab : γ → List Bool} {qt : γ → List (QBF.Kind × ℕ)}
    {p w pos : γ → ℕ} {vals : γ → List ℕ} {h : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encUnary)
    (haw : ComputableInPolyTime aw encIn encUnary)
    (hab : ComputableInPolyTime ab encIn encBits)
    (hqt : ComputableInPolyTime qt encIn (encList TQBF.encToken))
    (hp : ComputableInPolyTime p encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hpos : ComputableInPolyTime pos encIn encUnary)
    (hvals : ComputableInPolyTime vals encIn (encList encUnary))
    (hh : ComputableInPolyTime h encIn encUnary) :
    ComputableInPolyTime
      (fun a => queryOracleVal (s a) (aw a) (ab a) (qt a) (p a) (w a) (pos a) (vals a) (h a))
      encIn encUnary := by
  open ComputableInPolyTime in
  unfold queryOracleVal
  have hbits : ComputableInPolyTime
      (fun a => (List.range (w a)).map fun b =>
        evalAdvice (s a) (aw a) (ab a) (encodeDownwardQBFRaw (qt a) (pos a) (vals a) b (h a)))
      encIn encBits :=
    mapToBitsWithInput (range.comp hw)
      (computableInPolyTime_evalAdvice (hs.comp (.fst _ _)) (haw.comp (.fst _ _))
        (hab.comp (.fst _ _))
        (computableInPolyTime_encodeDownwardQBFRaw (hqt.comp (.fst _ _)) (hpos.comp (.fst _ _))
          (hvals.comp (.fst _ _)) (.snd _ _) (hh.comp (.fst _ _))))
  exact computableInPolyTime_readBoundedLowBits hp hbits

private theorem computableInPolyTime_prefixSpan_arith :
    ComputableInPolyTime (prefixSpan arithTokenArity)
      (encList encArithToken) (encOption encUnary) :=
  computableInPolyTime_prefixSpan computableInPolyTime_arithTokenArity fun t a h => by
    rcases t with ⟨k, v⟩; cases k <;> cases v <;> simp [arithTokenArity] at h <;> omega

private theorem computableInPolyTime_checkStep_bin_leaf (o : ArithQBF.Connective) :
    ComputableInPolyTime
      (fun r : (((CheckCtx × CheckState) × (ArithQBF.Kind × ℕ)) × ℕ) × ℕ =>
        checkStepBinLeaf o r.1.1.1.1 (r.1.1.1.2.stack.headD ⟨0, [], 0⟩) r.1.1.1.2.stack.tail
          r.1.1.1.2.coinOff r.1.2 r.2)
      (encProd (encProd (encProd (encProd encCheckCtx encCheckState) encArithToken) encUnary)
        encUnary)
      encCheckState := by
  open ComputableInPolyTime in
  let encCS := encProd encCheckCtx encCheckState
  let encB := encProd encCS encArithToken
  let encB1 := encProd encB encUnary
  let encB2 := encProd encB1 encUnary
  have hf_ctx := (fst encCheckCtx encCheckState).comp (fst encCS encArithToken)
  have hf_st := (snd encCheckCtx encCheckState).comp (fst encCS encArithToken)
  have hb' := (fst encB encUnary).comp (fst encB1 encUnary)
  have hh1' := (snd encB encUnary).comp (fst encB1 encUnary)
  have hh2 := snd encB1 encUnary
  have hctx := hf_ctx.comp hb'
  have hst := hf_st.comp hb'
  have hqt := encCheckCtx_qbfToks_polyTime hctx
  have hxs := encCheckCtx_xs_polyTime hctx
  have hp := encCheckCtx_modP_polyTime hctx
  have hw := encCheckCtx_widthW_polyTime hctx
  have has := encCheckCtx_advSize_polyTime hctx
  have haw := encCheckCtx_advWidth_polyTime hctx
  have hab := encCheckCtx_advBody_polyTime hctx
  have hstk := encCheckState_stack_polyTime hst
  have hoff := encCheckState_coinOff_polyTime hst
  have hnoff := unary_add.comp (hoff.prod hw)
  have htop := (headD (encA := encCheckClaim) ⟨0, [], 0⟩).comp hstk
  have hrest := (tail (encA := encCheckClaim)).comp hstk
  have hpos := encCheckClaim_pos_polyTime htop
  have hvals := encCheckClaim_vals_polyTime htop
  have hc := encCheckClaim_claim_polyTime htop
  have hp1' := unary_add.comp (hpos.prod (const 1))
  have hp2' := unary_add.comp (hp1'.prod hh1')
  have hc1 := computableInPolyTime_queryOracleVal has haw hab hqt hp hw hp1' hvals hh1'
  have hc2 := computableInPolyTime_queryOracleVal has haw hab hqt hp hw hp2' hvals hh2
  have hvlen_c := unary_le.comp (((length encUnary).comp hvals).prod ((length encNat).comp hxs))
  have hvall_t : ComputableInPolyTime
      (fun r : ((((CheckCtx × CheckState) × (ArithQBF.Kind × ℕ)) × ℕ) × ℕ) × ℕ =>
        decide (r.2 < r.1.1.1.1.1.modP))
      (encProd encB2 encUnary) encBool :=
    (unary_lt.comp ((snd encB2 encUnary).prod (hp.comp (fst encB2 encUnary)))).of_enc_eq
      fun _ => rfl
  have hvall_c := allWithInput
    (test := fun q y => decide (y < q.1.1.1.1.modP)) hvals hvall_t
  have hok := bool_and.comp
    ((bool_and.comp ((bool_and.comp ((bool_and.comp (hvlen_c.prod hvall_c)).prod
      (unary_lt.comp (hc1.prod hp)))).prod (unary_lt.comp (hc2.prod hp)))).prod
    (unary_decide_eq (computableInPolyTime_connectiveMod o hp hc1 hc2) hc))
  have hpush := encCheckState_mk_polyTime
    (cons' (encCheckClaim_mk_polyTime hp1' hvals hc1)
      (cons' (encCheckClaim_mk_polyTime hp2' hvals hc2) hrest))
    (const true) hnoff
  have hfail := encCheckState_mk_polyTime (const []) (const false) hnoff
  exact (hok.ite hpush hfail).of_enc_eq fun _ => congrArg encCheckState rfl

private theorem computableInPolyTime_checkStep_bin_inner (o : ArithQBF.Connective) :
    ComputableInPolyTime
      (fun q : ((CheckCtx × CheckState) × (ArithQBF.Kind × ℕ)) × ℕ =>
        checkStepBinInner o q.1.1.1 (q.1.1.2.stack.headD ⟨0, [], 0⟩) q.1.1.2.stack.tail
          q.1.1.2.coinOff q.2)
      (encProd (encProd (encProd encCheckCtx encCheckState) encArithToken) encUnary)
      encCheckState := by
  open ComputableInPolyTime in
  let encCS := encProd encCheckCtx encCheckState
  let encB := encProd encCS encArithToken
  have hf_ctx := (fst encCheckCtx encCheckState).comp (fst encCS encArithToken)
  have hf_st := (snd encCheckCtx encCheckState).comp (fst encCS encArithToken)
  have hb := fst encB encUnary
  have hh1 := snd encB encUnary
  have hctx := hf_ctx.comp hb
  have hst := hf_st.comp hb
  have hat := encCheckCtx_arithToks_polyTime hctx
  have hw := encCheckCtx_widthW_polyTime hctx
  have hstk := encCheckState_stack_polyTime hst
  have hoff := encCheckState_coinOff_polyTime hst
  have hnoff := unary_add.comp (hoff.prod hw)
  have hpos := encCheckClaim_pos_polyTime ((headD (encA := encCheckClaim) ⟨0, [], 0⟩).comp hstk)
  have hp2 := unary_add.comp ((unary_add.comp (hpos.prod (const 1))).prod hh1)
  have hsp2 := computableInPolyTime_prefixSpan_arith.comp (listDropWithInput hat hp2)
  have hfail := encCheckState_mk_polyTime (const []) (const false) hnoff
  exact (hsp2.optionElimWithInput hfail
    (body := fun q h₂ => checkStepBinLeaf o q.1.1.1 (q.1.1.2.stack.headD ⟨0, [], 0⟩)
      q.1.1.2.stack.tail q.1.1.2.coinOff q.2 h₂)
    (computableInPolyTime_checkStep_bin_leaf o)).of_enc_eq fun q => congrArg encCheckState (by
      unfold checkStepBinInner; dsimp only [Function.comp_apply]
      cases prefixSpan arithTokenArity
        (q.1.1.1.arithToks.drop ((q.1.1.2.stack.headD ⟨0, [], 0⟩).pos + 1 + q.2)) <;> rfl)

private theorem computableInPolyTime_checkStep_bin (o : ArithQBF.Connective) :
    ComputableInPolyTime
      (fun b : (CheckCtx × CheckState) × (ArithQBF.Kind × ℕ) =>
        checkStepBin o b.1.1 (b.1.2.stack.headD ⟨0, [], 0⟩) b.1.2.stack.tail b.1.2.coinOff)
      (encProd (encProd encCheckCtx encCheckState) encArithToken) encCheckState := by
  open ComputableInPolyTime in
  let encCS := encProd encCheckCtx encCheckState
  have hf_ctx := (fst encCheckCtx encCheckState).comp (fst encCS encArithToken)
  have hf_st := (snd encCheckCtx encCheckState).comp (fst encCS encArithToken)
  have hat := encCheckCtx_arithToks_polyTime hf_ctx
  have hw := encCheckCtx_widthW_polyTime hf_ctx
  have hstk := encCheckState_stack_polyTime hf_st
  have hoff := encCheckState_coinOff_polyTime hf_st
  have hnoff := unary_add.comp (hoff.prod hw)
  have hpos := encCheckClaim_pos_polyTime ((headD (encA := encCheckClaim) ⟨0, [], 0⟩).comp hstk)
  have hpos1 := unary_add.comp (hpos.prod (const 1))
  have hfail := encCheckState_mk_polyTime (const []) (const false) hnoff
  have hsp1 := computableInPolyTime_prefixSpan_arith.comp (listDropWithInput hat hpos1)
  exact (hsp1.optionElimWithInput hfail
    (body := fun b h₁ => checkStepBinInner o b.1.1 (b.1.2.stack.headD ⟨0, [], 0⟩)
      b.1.2.stack.tail b.1.2.coinOff h₁)
    (computableInPolyTime_checkStep_bin_inner o)).of_enc_eq fun b => congrArg encCheckState (by
      unfold checkStepBin; dsimp only [Function.comp_apply]
      cases prefixSpan arithTokenArity
        (b.1.1.arithToks.drop ((b.1.2.stack.headD ⟨0, [], 0⟩).pos + 1)) <;> rfl)

private theorem computableInPolyTime_checkStep_op (o : ArithQBF.Operator) :
    ComputableInPolyTime
      (fun b : (CheckCtx × CheckState) × (ArithQBF.Kind × ℕ) =>
        checkStepOp o b.1.1 (b.1.2.stack.headD ⟨0, [], 0⟩) b.1.2.stack.tail b.1.2.coinOff b.2.2)
      (encProd (encProd encCheckCtx encCheckState) encArithToken) encCheckState := by
  open ComputableInPolyTime in
  let encCS := encProd encCheckCtx encCheckState
  let encB := encProd encCS encArithToken
  have hf_ctx := (fst encCheckCtx encCheckState).comp (fst encCS encArithToken)
  have hf_st := (snd encCheckCtx encCheckState).comp (fst encCS encArithToken)
  have hqt := encCheckCtx_qbfToks_polyTime hf_ctx
  have hxs := encCheckCtx_xs_polyTime hf_ctx
  have hat := encCheckCtx_arithToks_polyTime hf_ctx
  have hp := encCheckCtx_modP_polyTime hf_ctx
  have hw := encCheckCtx_widthW_polyTime hf_ctx
  have hd := encCheckCtx_degD_polyTime hf_ctx
  have has := encCheckCtx_advSize_polyTime hf_ctx
  have haw := encCheckCtx_advWidth_polyTime hf_ctx
  have hab := encCheckCtx_advBody_polyTime hf_ctx
  have hco := encCheckCtx_coins_polyTime hf_ctx
  have hstk := encCheckState_stack_polyTime hf_st
  have hoff := encCheckState_coinOff_polyTime hf_st
  have hnoff := unary_add.comp (hoff.prod hw)
  have htop := (headD (encA := encCheckClaim) ⟨0, [], 0⟩).comp hstk
  have hrest := (tail (encA := encCheckClaim)).comp hstk
  have hpos := encCheckClaim_pos_polyTime htop
  have hvals := encCheckClaim_vals_polyTime htop
  have hc := encCheckClaim_claim_polyTime htop
  have hv := (snd _ _).comp (snd encCS encArithToken)
  have hpos1 := unary_add.comp (hpos.prod (const 1))
  have hpt := (zip encNat encUnary).comp (hxs.prod hvals)
  have hlu := computableInPolyTime_lookupPt hpt hv
  have hfail := encCheckState_mk_polyTime (const []) (const false) hnoff
  have hsp1 := computableInPolyTime_prefixSpan_arith.comp (listDropWithInput hat hpos1)
  have hb' := fst encB encUnary
  have hh1 := snd encB encUnary
  let encB1 := encProd encB encUnary
  have hys_body : ComputableInPolyTime
      (fun r : (((CheckCtx × CheckState) × (ArithQBF.Kind × ℕ)) × ℕ) × ℕ =>
        queryOracleVal r.1.1.1.1.advSize r.1.1.1.1.advWidth r.1.1.1.1.advBody
          r.1.1.1.1.qbfToks r.1.1.1.1.modP r.1.1.1.1.widthW
          ((r.1.1.1.2.stack.headD ⟨0, [], 0⟩).pos + 1)
          (updateVals r.1.1.1.1.xs (r.1.1.1.2.stack.headD ⟨0, [], 0⟩).vals r.1.1.2.2 r.2)
          r.1.2)
      (encProd encB1 encUnary) encUnary :=
    (computableInPolyTime_queryOracleVal (has.comp (hb'.comp (fst encB1 encUnary)))
      (haw.comp (hb'.comp (fst encB1 encUnary)))
      (hab.comp (hb'.comp (fst encB1 encUnary)))
      (hqt.comp (hb'.comp (fst encB1 encUnary)))
      (hp.comp (hb'.comp (fst encB1 encUnary)))
      (hw.comp (hb'.comp (fst encB1 encUnary)))
      (hpos1.comp (hb'.comp (fst encB1 encUnary)))
      (computableInPolyTime_updateVals (hxs.comp (hb'.comp (fst encB1 encUnary)))
        (hvals.comp (hb'.comp (fst encB1 encUnary)))
        (hv.comp (hb'.comp (fst encB1 encUnary))) (snd encB1 encUnary))
      (hh1.comp (fst encB1 encUnary))).of_enc_eq fun _ => rfl
  have hys := mapWithInput
    (f := fun q a =>
      queryOracleVal q.1.1.1.advSize q.1.1.1.advWidth q.1.1.1.advBody
        q.1.1.1.qbfToks q.1.1.1.modP q.1.1.1.widthW
        ((q.1.1.2.stack.headD ⟨0, [], 0⟩).pos + 1)
        (updateVals q.1.1.1.xs (q.1.1.2.stack.headD ⟨0, [], 0⟩).vals q.1.2.2 a) q.2)
    (range.comp (unary_add.comp ((hd.comp hb').prod (const 1)))) hys_body
  have hall_t : ComputableInPolyTime
      (fun r : (((CheckCtx × CheckState) × (ArithQBF.Kind × ℕ)) × ℕ) × ℕ =>
        decide (r.2 < r.1.1.1.1.modP))
      (encProd encB1 encUnary) encBool :=
    (unary_lt.comp
      ((snd encB1 encUnary).prod (hp.comp (hb'.comp (fst encB1 encUnary))))).of_enc_eq fun _ => rfl
  have hall := allWithInput (test := fun q y => decide (y < q.1.1.1.modP)) hys hall_t
  have hy0 := listGetDWithInput hys (const 0) 0
  have hy1 := listGetDWithInput hys (const 1) 0
  have hchk := unary_decide_eq
    (computableInPolyTime_operatorMod o (hp.comp hb') (hlu.comp hb') hy0 hy1) (hc.comp hb')
  have hok := bool_and.comp (hall.prod hchk)
  have hrawZ := computableInPolyTime_readBoundedLowBits
    (unary_mul.comp ((const 2).prod (hp.comp hb')))
    (pt_bitsTake (hw.comp hb') (pt_bitsDrop (hoff.comp hb') (hco.comp hb')))
  have hzR := unary_mod.comp (hrawZ.prod (hp.comp hb'))
  have hc' := SumCheck.computableInPolyTime_lagrangeEvalMod (hp.comp hb') (hd.comp hb') hzR hys
  have hvals' := computableInPolyTime_updateVals (hxs.comp hb') (hvals.comp hb') (hv.comp hb') hzR
  have hpush := encCheckState_mk_polyTime
    (cons' (encCheckClaim_mk_polyTime (hpos1.comp hb') hvals' hc') (hrest.comp hb'))
    (const true) (hnoff.comp hb')
  have hsp1_body : ComputableInPolyTime
      (fun q : ((CheckCtx × CheckState) × (ArithQBF.Kind × ℕ)) × ℕ =>
        checkStepOpBody o q.1.1.1 (q.1.1.2.stack.headD ⟨0, [], 0⟩) q.1.1.2.stack.tail
          q.1.1.2.coinOff q.1.2.2 q.2)
      (encProd encB encUnary) encCheckState :=
    (hok.ite hpush (hfail.comp hb')).of_enc_eq fun _ => congrArg encCheckState rfl
  exact (hsp1.optionElimWithInput hfail
    (body := fun b h₁ => checkStepOpBody o b.1.1 (b.1.2.stack.headD ⟨0, [], 0⟩)
      b.1.2.stack.tail b.1.2.coinOff b.2.2 h₁)
    hsp1_body).of_enc_eq fun b => congrArg encCheckState (by
      unfold checkStepOp; dsimp only [Function.comp_apply]
      cases prefixSpan arithTokenArity
        (b.1.1.arithToks.drop ((b.1.2.stack.headD ⟨0, [], 0⟩).pos + 1)) <;> rfl)

private theorem computableInPolyTime_checkStep :
    ComputableInPolyTime (fun p : CheckCtx × CheckState => checkStep p.1 p.2)
      (encProd encCheckCtx encCheckState) encCheckState := by
  open ComputableInPolyTime in
  let encCS := encProd encCheckCtx encCheckState
  let encB := encProd encCS encArithToken
  have hf_ctx := (fst encCheckCtx encCheckState).comp (fst encCS encArithToken)
  have hf_st := (snd encCheckCtx encCheckState).comp (fst encCS encArithToken)
  have hxs := encCheckCtx_xs_polyTime hf_ctx
  have hp := encCheckCtx_modP_polyTime hf_ctx
  have hw := encCheckCtx_widthW_polyTime hf_ctx
  have hstk := encCheckState_stack_polyTime hf_st
  have hoff := encCheckState_coinOff_polyTime hf_st
  have hnoff := unary_add.comp (hoff.prod hw)
  have htop := (headD (encA := encCheckClaim) ⟨0, [], 0⟩).comp hstk
  have hrest := (tail (encA := encCheckClaim)).comp hstk
  have hpos := encCheckClaim_pos_polyTime htop
  have hvals := encCheckClaim_vals_polyTime htop
  have hc := encCheckClaim_claim_polyTime htop
  have hkd := (fst _ _).comp (snd encCS encArithToken)
  have hv := (snd _ _).comp (snd encCS encArithToken)
  have hpos1 := unary_add.comp (hpos.prod (const 1))
  have hpt := (zip encNat encUnary).comp (hxs.prod hvals)
  have hlu := computableInPolyTime_lookupPt hpt hv
  have hvar := encCheckState_mk_polyTime hrest
    (unary_decide_eq (unary_mod.comp (hlu.prod hp)) hc) hnoff
  have htop_b := encCheckState_mk_polyTime hrest
    (unary_decide_eq (unary_mod.comp ((const 1).prod hp)) hc) hnoff
  have hbot := encCheckState_mk_polyTime hrest (unary_decide_eq (const 0) hc) hnoff
  have hnot := encCheckState_mk_polyTime
    (cons' (encCheckClaim_mk_polyTime hpos1 hvals (computableInPolyTime_subMod hp (const 1) hc))
      hrest)
    (const true) hnoff
  have hkeq : ∀ k : ArithQBF.Kind, ComputableInPolyTime
      (fun b : (CheckCtx × CheckState) × (ArithQBF.Kind × ℕ) => b.2.1 == k) encB encBool :=
    fun k => (of_finite (fun x : ArithQBF.Kind => x == k)).comp hkd
  have hdisp := (hkeq .var).ite hvar
    ((hkeq .top).ite htop_b
      ((hkeq .bot).ite hbot
        ((hkeq .not).ite hnot
          ((hkeq .and).ite (computableInPolyTime_checkStep_bin .and)
            ((hkeq .or).ite (computableInPolyTime_checkStep_bin .or)
              ((hkeq .ex).ite (computableInPolyTime_checkStep_op .ex)
                ((hkeq .all).ite (computableInPolyTime_checkStep_op .all)
                  (computableInPolyTime_checkStep_op .lin))))))))
  have hstk0 := encCheckState_stack_polyTime (snd encCheckCtx encCheckState)
  have hok0 := encCheckState_ok_polyTime (snd encCheckCtx encCheckState)
  have hoff0 := encCheckState_coinOff_polyTime (snd encCheckCtx encCheckState)
  have hnoff0 := unary_add.comp
    (hoff0.prod (encCheckCtx_widthW_polyTime (fst _ _)))
  have hpos0 := encCheckClaim_pos_polyTime ((headD (encA := encCheckClaim) ⟨0, [], 0⟩).comp hstk0)
  have hget0 := ComputableInPolyTime.getElem? (encA := encArithToken)
    (encCheckCtx_arithToks_polyTime (fst _ _)) hpos0
  have hnonempty := hget0.optionElimWithInput
    (encCheckState_mk_polyTime (const []) (const false) hnoff0)
    (body := fun p tk =>
      checkStepTok p.1 (p.2.stack.headD ⟨0, [], 0⟩) p.2.stack.tail p.2.coinOff tk)
    (hdisp.of_enc_eq fun ⟨⟨ctx, st⟩, ⟨kd, v⟩⟩ =>
      congrArg encCheckState (by cases kd <;> rfl))
  have hisNil := unary_decide_eq ((length encCheckClaim).comp hstk0) (const 0)
  have hmain := (bool_not.comp hok0).ite
    (encCheckState_mk_polyTime (const []) (const false) hoff0)
    (hisNil.ite (snd encCheckCtx encCheckState) hnonempty)
  exact hmain.of_enc_eq fun ⟨ctx, st⟩ => by
    rcases st with ⟨stk, okv, off⟩
    cases okv with
    | false =>
      simp only [checkStep, Function.comp_apply, Bool.not_false, ↓reduceIte]
    | true =>
      cases stk with
      | nil =>
        simp only [checkStep, Function.comp_apply, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.length_nil, decide_true]
      | cons hd tl =>
        rcases hd with ⟨pos, vals, c⟩
        simp only [checkStep, Function.comp_apply, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, Nat.succ_ne_zero, decide_false, List.headD_cons, List.tail_cons]
        cases ctx.arithToks[pos]? <;> rfl

private theorem computableInPolyTime_downwardQBFVerifier_body :
    ComputableInPolyTime (fun q : ((List Bool × List Bool) × List Bool) × DecodedQBF =>
        downwardQBFVerifierBody q.1 q.2)
      (encProd (encProd (encProd encBits encBits) encBits) encDecodedQBF) encBool := by
  open ComputableInPolyTime in
  let encIn := encProd (encProd encBits encBits) encBits
  let encPD := encProd encIn encDecodedQBF
  have hz' := ((fst encBits encBits).comp (fst (encProd encBits encBits) encBits)).comp
    (fst encIn encDecodedQBF)
  have hu' := ((snd encBits encBits).comp (fst (encProd encBits encBits) encBits)).comp
    (fst encIn encDecodedQBF)
  have hco' := (snd (encProd encBits encBits) encBits).comp (fst encIn encDecodedQBF)
  have hd_span : ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × List Bool) × DecodedQBF => q.2.span) encPD encUnary :=
    encDecodedQBF_span_polyTime (snd encIn encDecodedQBF)
  have hd_qt : ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × List Bool) × DecodedQBF => q.2.qbfToks)
      encPD (encList TQBF.encToken) :=
    encDecodedQBF_qbfToks_polyTime (snd encIn encDecodedQBF)
  have hd_pos : ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × List Bool) × DecodedQBF => q.2.pos) encPD encUnary :=
    encDecodedQBF_pos_polyTime (snd encIn encDecodedQBF)
  have hd_vals : ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × List Bool) × DecodedQBF => q.2.vals)
      encPD (encList encUnary) :=
    encDecodedQBF_vals_polyTime (snd encIn encDecodedQBF)
  have hd_bit : ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × List Bool) × DecodedQBF => q.2.bitIdx)
      encPD encUnary :=
    encDecodedQBF_bitIdx_polyTime (snd encIn encDecodedQBF)
  have has' : ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × List Bool) × DecodedQBF =>
        (q.1.1.2.takeWhile (· == true)).length) encPD encUnary :=
    length_bits.comp (pt_bitsTakeWhileTrue hu')
  have hflag' : ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × List Bool) × DecodedQBF =>
        q.1.1.2[(q.1.1.2.takeWhile (· == true)).length]? != some false) encPD encBool :=
    bool_not.comp
      ((pt_option_beq encBool).comp ((bitsGetElem? hu' has').prod (const (some false))))
  have hab' := pt_bitsDrop (unary_add.comp (has'.prod (const 1))) hu'
  have haw' : ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × List Bool) × DecodedQBF =>
        certLength q.1.1.1.length (q.1.1.2.takeWhile (· == true)).length) encPD encUnary := by
    unfold certLength
    have hm' := length_bits.comp hz'
    fun_prop
  have hxs' : ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × List Bool) × DecodedQBF =>
        q.2.qbfToks.map Prod.snd) encPD (encList encNat) :=
    (map (snd TQBF.encKind encNat)).comp hd_qt
  have hp' := computableInPolyTime_modulusOfTokens.comp hd_qt
  have hw' := computableInPolyTime_width hp'
  have hdeg' := unary_mul.comp ((const 2).prod ((length TQBF.encToken).comp hd_qt))
  have harith' := computableInPolyTime_arithTokens.comp hd_qt
  have hc' := computableInPolyTime_queryOracleVal has' haw' hab' hd_qt hp' hw' hd_pos hd_vals
    hd_span
  have htb' : ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × List Bool) × DecodedQBF =>
        (queryOracleVal (q.1.1.2.takeWhile (· == true)).length
          (certLength q.1.1.1.length (q.1.1.2.takeWhile (· == true)).length)
          (q.1.1.2.drop ((q.1.1.2.takeWhile (· == true)).length + 1))
          q.2.qbfToks (modulusOfTokens q.2.qbfToks) (width (modulusOfTokens q.2.qbfToks))
          q.2.pos q.2.vals q.2.span).testBit q.2.bitIdx) encPD encBool :=
    unary_testBit' hc' hd_bit
  have hcb' := bool_and.comp ((unary_lt.comp (hc'.prod hp')).prod htb')
  have hctx_mk : ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × List Bool) × DecodedQBF =>
        CheckCtx.mk q.2.qbfToks (q.2.qbfToks.map Prod.snd)
          (q.2.qbfToks.flatMap (QBF.expandToken (q.2.qbfToks.map Prod.snd)))
          (modulusOfTokens q.2.qbfToks) (width (modulusOfTokens q.2.qbfToks))
          (2 * q.2.qbfToks.length)
          (q.1.1.2.takeWhile (· == true)).length
          (certLength q.1.1.1.length (q.1.1.2.takeWhile (· == true)).length)
          (q.1.1.2.drop ((q.1.1.2.takeWhile (· == true)).length + 1)) q.1.2)
      encPD encCheckCtx :=
    encCheckCtx_mk_polyTime hd_qt hxs' harith' hp' hw' hdeg' has' haw' hab' hco'
  have hst0_mk := encCheckState_mk_polyTime
    (cons' (encCheckClaim_mk_polyTime hd_pos hd_vals hc') (const [])) (const true) (const 0)
  obtain ⟨C_ctx, d_ctx, hC_ctx⟩ := hctx_mk.polyBounded_length.exists_le
  have hgrowth_pd : PolyBounded (fun q => (encPD q).length)
      (fun q => checkStepGrowth (CheckCtx.mk q.2.qbfToks (q.2.qbfToks.map Prod.snd)
        (q.2.qbfToks.flatMap (QBF.expandToken (q.2.qbfToks.map Prod.snd)))
        (modulusOfTokens q.2.qbfToks) (width (modulusOfTokens q.2.qbfToks))
        (2 * q.2.qbfToks.length)
        (q.1.1.2.takeWhile (· == true)).length
        (certLength q.1.1.1.length (q.1.1.2.takeWhile (· == true)).length)
        (q.1.1.2.drop ((q.1.1.2.takeWhile (· == true)).length + 1)) q.1.2)) := by
    obtain ⟨Cg, dg, hCg⟩ := polyBounded_checkStepGrowth.exists_le
    refine ⟨fun L => Cg * (C_ctx + 1) ^ dg * (L + 1) ^ (d_ctx * dg),
      Cslib.polynomiallyBounded_iff_le.mpr
        ⟨Cg * (C_ctx + 1) ^ dg, d_ctx * dg, fun _ => le_rfl⟩,
      fun q => ?_⟩
    have h1 := hCg (CheckCtx.mk q.2.qbfToks (q.2.qbfToks.map Prod.snd)
      (q.2.qbfToks.flatMap (QBF.expandToken (q.2.qbfToks.map Prod.snd)))
      (modulusOfTokens q.2.qbfToks) (width (modulusOfTokens q.2.qbfToks))
      (2 * q.2.qbfToks.length)
      (q.1.1.2.takeWhile (· == true)).length
      (certLength q.1.1.1.length (q.1.1.2.takeWhile (· == true)).length)
      (q.1.1.2.drop ((q.1.1.2.takeWhile (· == true)).length + 1)) q.1.2)
    have h2 := hC_ctx q
    have h1_le : 1 ≤ ((encPD q).length + 1) ^ d_ctx := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hlen_le : (encCheckCtx (CheckCtx.mk q.2.qbfToks (q.2.qbfToks.map Prod.snd)
        (q.2.qbfToks.flatMap (QBF.expandToken (q.2.qbfToks.map Prod.snd)))
        (modulusOfTokens q.2.qbfToks) (width (modulusOfTokens q.2.qbfToks))
        (2 * q.2.qbfToks.length)
        (q.1.1.2.takeWhile (· == true)).length
        (certLength q.1.1.1.length (q.1.1.2.takeWhile (· == true)).length)
        (q.1.1.2.drop ((q.1.1.2.takeWhile (· == true)).length + 1)) q.1.2)).length + 1 ≤
        (C_ctx + 1) * ((encPD q).length + 1) ^ d_ctx := by
      rw [add_mul, one_mul]; omega
    calc _ ≤ Cg * ((C_ctx + 1) * ((encPD q).length + 1) ^ d_ctx) ^ dg :=
          h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen_le _))
      _ = Cg * (C_ctx + 1) ^ dg * ((encPD q).length + 1) ^ (d_ctx * dg) := by
          rw [mul_pow, ← pow_mul]; ring
  have hrun := iterateWith_of_bounded_growth hctx_mk hd_span hst0_mk
    computableInPolyTime_checkStep hgrowth_pd fun q st => checkStep_enc_length_le _ st
  exact (hflag'.ite (const false)
    (hcb'.ite (encCheckState_ok_polyTime hrun) (const false))).of_enc_eq fun _ => rfl

/-- `downwardQBFVerifier` is computable in deterministic polynomial time on `Turing.MultiTapeTM`. -/
theorem computableInPolyTime_downwardQBFVerifier :
    ComputableInPolyTime downwardQBFVerifier
      (encProd (encProd encBits encBits) encBits) encBool := by
  open ComputableInPolyTime in
  have hdec := computableInPolyTime_decodeDownwardQBF.comp
    ((fst encBits encBits).comp (fst (encProd encBits encBits) encBits))
  exact (hdec.optionElimWithInput (const false)
    (body := downwardQBFVerifierBody)
    computableInPolyTime_downwardQBFVerifier_body).of_enc_eq fun ⟨⟨_, _⟩, _⟩ => congrArg encBool rfl

/-! ### 7. Smooth linear downward self-reducibility (`smoothGrowth`) -/

/-- Uniform poly-time decider for leaf (`span = 1`) instances of `downwardQBFValueLanguage`. -/
private def leafDecideDownwardQBF (z : List Bool) : Bool :=
  match decodeDownwardQBF z with
  | none => false
  | some d =>
    if d.span != 1 then false
    else
      let xs := d.qbfToks.map Prod.snd
      let p := modulusOfTokens d.qbfToks
      let arithToks := d.qbfToks.flatMap (QBF.expandToken xs)
      match arithToks[d.pos]? with
      | some (.var, v) => (lookupPt (xs.zip d.vals) v % p).testBit d.bitIdx
      | some (.top, 0) => (1 % p).testBit d.bitIdx
      | some (.bot, 0) => (0 : ℕ).testBit d.bitIdx
      | _ => false

private theorem leafDecideDownwardQBF_eq_true_iff {z : List Bool}
    (h1 : ∀ d, decodeDownwardQBF z = some d → d.span = 1) :
    leafDecideDownwardQBF z = true ↔ z ∈ downwardQBFValueLanguage := by
  cases hdec : decodeDownwardQBF z with
  | none =>
    simp only [leafDecideDownwardQBF, hdec, Bool.false_eq_true, false_iff]
    exact notMem_downwardQBFValueLanguage_of_decode_none hdec
  | some d =>
    have hsp := h1 d hdec
    obtain ⟨ψ, e, rest, hd_toks, _, _, _, _, hpos, hdrop, helen, hvlen, hvlt, hbit, hz_eq⟩ :=
      decodeDownwardQBF_sound hdec
    have harith : ψ.tokens.flatMap (QBF.expandToken (ψ.tokens.map Prod.snd)) =
        (ψ.arithmetize (linVars ψ)).tokens := (QBF.tokens_arithmetize (linVars ψ) ψ).symm
    have he1 : e.tokens.length = 1 := helen.trans hsp
    have : NeZero (modulus ψ) := ⟨(prime_modulus ψ).1.pos.ne'⟩
    conv_rhs =>
      rw [hz_eq, ← helen, mem_downwardQBFValueLanguage_encode_iff hpos hdrop hvlen hvlt hbit]
    cases e with
    | var v =>
      have hget : (ψ.arithmetize (linVars ψ)).tokens[d.pos]? = some (.var, v) := by
        have := congrArg List.head? hdrop; simpa [ArithQBF.tokens, List.head?_drop] using this
      simp only [leafDecideDownwardQBF, hdec, hsp, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, hd_toks, modulusOfTokens_tokens, harith, hget, ArithQBF.eval_var,
        ZMod.val_natCast]
      rfl
    | top =>
      have hget : (ψ.arithmetize (linVars ψ)).tokens[d.pos]? = some (.top, 0) := by
        have := congrArg List.head? hdrop; simpa [ArithQBF.tokens, List.head?_drop] using this
      simp only [leafDecideDownwardQBF, hdec, hsp, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, hd_toks, modulusOfTokens_tokens, harith, hget, ArithQBF.eval_top]
      rw [← Nat.cast_one (R := ZMod (modulus ψ)), ZMod.val_natCast]
    | bot =>
      have hget : (ψ.arithmetize (linVars ψ)).tokens[d.pos]? = some (.bot, 0) := by
        have := congrArg List.head? hdrop; simpa [ArithQBF.tokens, List.head?_drop] using this
      simp only [leafDecideDownwardQBF, hdec, hsp, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, hd_toks, harith, hget, ArithQBF.eval_bot, ZMod.val_zero]
    | not e₁ =>
      have := length_arithTokens_pos e₁
      simp only [ArithQBF.tokens, List.length_cons] at he1; omega
    | bin o e₁ e₂ =>
      have := length_arithTokens_pos e₁
      cases o <;>
        (simp only [ArithQBF.tokens, List.length_cons, List.length_append] at he1; omega)
    | op o _ e₁ =>
      have := length_arithTokens_pos e₁
      cases o <;> (simp only [ArithQBF.tokens, List.length_cons] at he1; omega)

private def childQueryWordBinInner (d : DecodedQBF) (side : Bool) (b h₁ : ℕ) : List Bool :=
  let arithToks := d.qbfToks.flatMap (QBF.expandToken (d.qbfToks.map Prod.snd))
  if !side then encodeDownwardQBFRaw d.qbfToks (d.pos + 1) d.vals b h₁
  else
    (prefixSpan arithTokenArity (arithToks.drop (d.pos + 1 + h₁))).elim [] fun h₂ =>
      encodeDownwardQBFRaw d.qbfToks (d.pos + 1 + h₁) d.vals b h₂

private def childQueryWordBin (d : DecodedQBF) (side : Bool) (b : ℕ) : List Bool :=
  let arithToks := d.qbfToks.flatMap (QBF.expandToken (d.qbfToks.map Prod.snd))
  (prefixSpan arithTokenArity (arithToks.drop (d.pos + 1))).elim []
    (childQueryWordBinInner d side b)

private def childQueryWordTok (d : DecodedQBF) (side : Bool) (b : ℕ)
    (tk : ArithQBF.Kind × ℕ) : List Bool :=
  match tk with
  | (.not, 0) =>
    if !side then encodeDownwardQBFRaw d.qbfToks (d.pos + 1) d.vals b (d.span - 1) else []
  | (.and, 0) | (.or, 0) => childQueryWordBin d side b
  | (.ex, v) | (.all, v) | (.lin, v) =>
    let xs := d.qbfToks.map Prod.snd
    encodeDownwardQBFRaw d.qbfToks (d.pos + 1)
      (updateVals xs d.vals v (if side then 1 else 0)) b (d.span - 1)
  | _ => []

/-- Child query word `(side = false` for left/`0`, `side = true` for right/`1`) at bit `b`. -/
private def childQueryWord (d : DecodedQBF) (side : Bool) (b : ℕ) : List Bool :=
  let arithToks := d.qbfToks.flatMap (QBF.expandToken (d.qbfToks.map Prod.snd))
  (arithToks[d.pos]?).elim [] (childQueryWordTok d side b)

/-- Length of the child query word for `side ∈ {false, true}` (independent of bit `b`). -/
private def childQueryLen (d : DecodedQBF) (side : Bool) : ℕ :=
  (childQueryWord d side 0).length

/-- Single `k`-th bit of the `(side, b)`-th child query of `z`. -/
private def childQueryBit : List Bool × (ℕ × Bool × ℕ) → Bool
  | (z, (b, side, k)) =>
    match decodeDownwardQBF z with
    | none => false
    | some d => (childQueryWord d side b).getD k false

private def combineInternalReadVal (z ansBits : List Bool) (d : DecodedQBF) (side : Bool) : ℕ :=
  let m := z.length
  let p := modulusOfTokens d.qbfToks
  let w := width p
  let off := childQueryLen d side * (2 * m) + (if side then m else 0)
  readBoundedLowBits p ((List.range w).map fun b => ansBits.getD (off + b) false)

private def combineInternalTok (z ansBits : List Bool) (d : DecodedQBF)
    (tk : ArithQBF.Kind × ℕ) : Bool :=
  let xs := d.qbfToks.map Prod.snd
  let p := modulusOfTokens d.qbfToks
  let c₀ := combineInternalReadVal z ansBits d false
  let c₁ := combineInternalReadVal z ansBits d true
  match tk with
  | (.not, 0) => (subMod p 1 c₀).testBit d.bitIdx
  | (.and, 0) => (connectiveMod p .and c₀ c₁).testBit d.bitIdx
  | (.or, 0) => (connectiveMod p .or c₀ c₁).testBit d.bitIdx
  | (.ex, v) => (operatorMod p .ex (lookupPt (xs.zip d.vals) v) c₀ c₁).testBit d.bitIdx
  | (.all, v) => (operatorMod p .all (lookupPt (xs.zip d.vals) v) c₀ c₁).testBit d.bitIdx
  | (.lin, v) => (operatorMod p .lin (lookupPt (xs.zip d.vals) v) c₀ c₁).testBit d.bitIdx
  | _ => false

private def combineInternalBody (p : List Bool × List Bool) (d : DecodedQBF) : Bool :=
  let arithToks := d.qbfToks.flatMap (QBF.expandToken (d.qbfToks.map Prod.snd))
  (arithToks[d.pos]?).elim false (combineInternalTok p.1 p.2 d)

/-- Uniform polynomial-time combiner turning `(z, ansBits)` into `z ∈ downwardQBFValueLanguage`
for internal (`span ≥ 2`) nodes. Here `ansBits` has length `2 * m * m` (`m = z.length`), where slot
`j * (2 * m) + (if side then m else 0) + b` holds `lang.slice j` on the first `j` bits of
`childQueryWord d side b`. -/
private def combineInternalDownwardQBF (p : List Bool × List Bool) : Bool :=
  (decodeDownwardQBF p.1).elim false (combineInternalBody p)

/-- Substitution wiring `z : Fin m → Bool` to `frame (List.ofFn z) ++ tail`. -/
private def frameAppendConstWiring (m : ℕ) (tail : List Bool)
    (j : Fin (2 * m + 1 + tail.length)) : Fin m ⊕ Bool :=
  if h : j.val < 2 * m then
    if j.val % 2 = 0 then .inr true else .inl ⟨j.val / 2, by omega⟩
  else if h2 : j.val = 2 * m then .inr false
  else .inr (tail[j.val - (2 * m + 1)]'(by have := j.isLt; omega))

private theorem ofFn_substitute_frameAppendConstWiring {m : ℕ} (tail : List Bool)
    (z : Fin m → Bool) :
    List.ofFn (substitute (frameAppendConstWiring m tail) z) = delimit (List.ofFn z) ++ tail := by
  let t : Fin tail.length → Bool := fun i => tail[i]
  have h1 := ofFn_substitute_frameWiring z t
  have ht : List.ofFn t = tail := List.ofFn_getElem
  rw [ht] at h1
  rw [← h1]
  congr 1
  funext j
  unfold substitute frameAppendConstWiring frameWiring
  by_cases hj : j.val < 2 * m
  · simp only [hj, ↓reduceDIte]
    by_cases hev : j.val % 2 = 0
    · simp [hev]
    · simp only [hev, ↓reduceIte]
      exact (Fin.append_left z t ⟨j.val / 2, by omega⟩).symm
  · simp only [hj, ↓reduceDIte]
    by_cases heq : j.val = 2 * m
    · simp [heq]
    · simp only [heq, ↓reduceDIte]
      exact (Fin.append_right z t ⟨j.val - (2 * m + 1), by have := j.isLt; omega⟩).symm

private theorem computableInPolyTime_leafDecideDownwardQBF :
    ComputableInPolyTime leafDecideDownwardQBF encBits encBool := by
  open ComputableInPolyTime in
  have hdec := computableInPolyTime_decodeDownwardQBF
  refine (hdec.optionElimWithInput (const false) ?_).of_enc_eq fun z => by
    unfold leafDecideDownwardQBF; cases decodeDownwardQBF z <;> rfl
  let encZD := encProd encBits encDecodedQBF
  have hd_span : ComputableInPolyTime (fun q : List Bool × DecodedQBF => q.2.span) encZD encUnary :=
    encDecodedQBF_span_polyTime (snd _ _)
  have hd_qt : ComputableInPolyTime (fun q : List Bool × DecodedQBF => q.2.qbfToks)
      encZD (encList TQBF.encToken) :=
    encDecodedQBF_qbfToks_polyTime (snd _ _)
  have hd_pos : ComputableInPolyTime (fun q : List Bool × DecodedQBF => q.2.pos) encZD encUnary :=
    encDecodedQBF_pos_polyTime (snd _ _)
  have hd_vals : ComputableInPolyTime (fun q : List Bool × DecodedQBF => q.2.vals)
      encZD (encList encUnary) :=
    encDecodedQBF_vals_polyTime (snd _ _)
  have hd_bit : ComputableInPolyTime (fun q : List Bool × DecodedQBF => q.2.bitIdx)
      encZD encUnary :=
    encDecodedQBF_bitIdx_polyTime (snd _ _)
  have hxs : ComputableInPolyTime (fun q : List Bool × DecodedQBF => q.2.qbfToks.map Prod.snd)
      encZD (encList encNat) := (map (snd TQBF.encKind encNat)).comp hd_qt
  have hp := computableInPolyTime_modulusOfTokens.comp hd_qt
  have harith := computableInPolyTime_arithTokens.comp hd_qt
  have hget := ComputableInPolyTime.getElem? (encA := encArithToken) harith hd_pos
  have hbranch : ComputableInPolyTime
      (fun r : (List Bool × DecodedQBF) × (ArithQBF.Kind × ℕ) =>
        let d := r.1.2
        let p := modulusOfTokens d.qbfToks
        let xs := d.qbfToks.map Prod.snd
        if r.2.1 == .var then (lookupPt (xs.zip d.vals) r.2.2 % p).testBit d.bitIdx
        else if (r.2.1 == .top) && (r.2.2 == 0) then (1 % p).testBit d.bitIdx
        else if (r.2.1 == .bot) && (r.2.2 == 0) then (0 : ℕ).testBit d.bitIdx
        else false) (encProd encZD encArithToken) encBool := by
    have hf_z := fst encZD encArithToken
    have hs_z := snd encZD encArithToken
    have hpt := (zip encNat encUnary).comp ((hxs.comp hf_z).prod (hd_vals.comp hf_z))
    have hlu := computableInPolyTime_lookupPt hpt ((snd _ _).comp hs_z)
    have hpr := hp.comp hf_z
    have hbr := hd_bit.comp hf_z
    have htb : ∀ {v : (List Bool × DecodedQBF) × (ArithQBF.Kind × ℕ) → ℕ},
        ComputableInPolyTime v (encProd encZD encArithToken) encUnary →
        ComputableInPolyTime (fun r => (v r).testBit r.1.2.bitIdx)
          (encProd encZD encArithToken) encBool := fun hv =>
      unary_testBit' hv hbr
    have hkeq : ∀ k : ArithQBF.Kind, ComputableInPolyTime
        (fun r : (List Bool × DecodedQBF) × (ArithQBF.Kind × ℕ) => r.2.1 == k)
        (encProd encZD encArithToken) encBool :=
      fun k => (of_finite (fun x : ArithQBF.Kind => x == k)).comp ((fst _ _).comp hs_z)
    have hv0 : ComputableInPolyTime
        (fun r : (List Bool × DecodedQBF) × (ArithQBF.Kind × ℕ) => r.2.2 == 0)
        (encProd encZD encArithToken) encBool :=
      (pt_binary_eq.comp (((snd _ _).comp hs_z).prod (const 0))).of_enc_eq fun r =>
        congrArg encBool (by by_cases h : r.2.2 = 0 <;> simp [h])
    exact (hkeq .var).ite (htb (unary_mod.comp (hlu.prod hpr)))
      ((bool_and.comp ((hkeq .top).prod hv0)).ite (htb (unary_mod.comp ((const 1).prod hpr)))
        ((bool_and.comp ((hkeq .bot).prod hv0)).ite (htb (const 0)) (const false)))
  have hbody := hget.optionElimWithInput (const false)
    (body := fun q tk =>
      let d := q.2; let p := modulusOfTokens d.qbfToks; let xs := d.qbfToks.map Prod.snd
      if tk.1 == .var then (lookupPt (xs.zip d.vals) tk.2 % p).testBit d.bitIdx
      else if (tk.1 == .top) && (tk.2 == 0) then (1 % p).testBit d.bitIdx
      else if (tk.1 == .bot) && (tk.2 == 0) then (0 : ℕ).testBit d.bitIdx
      else false) hbranch
  have hne1 := bool_not.comp (unary_decide_eq hd_span (const 1))
  exact (hne1.ite (const false) hbody).of_enc_eq fun ⟨z, d⟩ => by
    dsimp only [Function.comp_apply]
    by_cases hs : d.span = 1
    · have h1 : (!(decide (d.span = 1))) = false := by simp [hs]
      have h2 : (d.span != 1) = false := by simp [hs]
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      cases hgt : (d.qbfToks.flatMap (QBF.expandToken (d.qbfToks.map Prod.snd)))[d.pos]? with
      | none => simp only [Option.elim_none]
      | some tk =>
        rcases tk with ⟨kd, v⟩
        simp only [Option.elim_some]
        cases kd <;> cases v <;> rfl
    · simp [hs]

private theorem computableInPolyTime_childQueryWord_base :
    ComputableInPolyTime (fun q : DecodedQBF × Bool × ℕ => childQueryWord q.1 q.2.1 q.2.2)
      (encProd encDecodedQBF (encProd encBool encUnary)) encBits := by
  open ComputableInPolyTime in
  let encIn := encProd encDecodedQBF (encProd encBool encUnary)
  have hd : ComputableInPolyTime (fun q : DecodedQBF × Bool × ℕ => q.1) encIn encDecodedQBF :=
    fst _ _
  have hside : ComputableInPolyTime (fun q : DecodedQBF × Bool × ℕ => q.2.1) encIn encBool :=
    (fst _ _).comp (snd _ _)
  have hb : ComputableInPolyTime (fun q : DecodedQBF × Bool × ℕ => q.2.2) encIn encUnary :=
    (snd _ _).comp (snd _ _)
  have hd_span : ComputableInPolyTime (fun q : DecodedQBF × Bool × ℕ => q.1.span)
      encIn encUnary := encDecodedQBF_span_polyTime hd
  have hd_qt : ComputableInPolyTime (fun q : DecodedQBF × Bool × ℕ => q.1.qbfToks)
      encIn (encList TQBF.encToken) := encDecodedQBF_qbfToks_polyTime hd
  have hd_pos : ComputableInPolyTime (fun q : DecodedQBF × Bool × ℕ => q.1.pos) encIn encUnary :=
    encDecodedQBF_pos_polyTime hd
  have hd_vals : ComputableInPolyTime (fun q : DecodedQBF × Bool × ℕ => q.1.vals)
      encIn (encList encUnary) := encDecodedQBF_vals_polyTime hd
  have hxs : ComputableInPolyTime (fun q : DecodedQBF × Bool × ℕ => q.1.qbfToks.map Prod.snd)
      encIn (encList encNat) := (map (snd TQBF.encKind encNat)).comp hd_qt
  have harith := computableInPolyTime_arithTokens.comp hd_qt
  have hget := ComputableInPolyTime.getElem? (encA := encArithToken) harith hd_pos
  let encAT := encProd encIn encArithToken
  have hf := fst encIn encArithToken
  have hkd := (fst _ _).comp (snd encIn encArithToken)
  have hv := (snd _ _).comp (snd encIn encArithToken)
  have hp1 := unary_add.comp ((hd_pos.comp hf).prod (const 1))
  have hsm1 := unary_sub.comp ((hd_span.comp hf).prod (const 1))
  have hnot_br := (bool_not.comp (hside.comp hf)).ite
    (computableInPolyTime_encodeDownwardQBFRaw (hd_qt.comp hf) hp1 (hd_vals.comp hf)
      (hb.comp hf) hsm1) (const [])
  have hbin_br : ComputableInPolyTime
      (fun r : (DecodedQBF × Bool × ℕ) × (ArithQBF.Kind × ℕ) =>
        childQueryWordBin r.1.1 r.1.2.1 r.1.2.2)
      encAT encBits := by
    have hsp1 := computableInPolyTime_prefixSpan_arith.comp
      (listDropWithInput (harith.comp hf) hp1)
    have hr := fst encAT encUnary
    have hh1 := snd encAT encUnary
    have ha := hf.comp hr
    have hp1' := hp1.comp hr
    have hp2' := unary_add.comp (hp1'.prod hh1)
    have hsp2 := computableInPolyTime_prefixSpan_arith.comp
      (listDropWithInput (harith.comp ha) hp2')
    have hright := hsp2.optionElimWithInput (const [])
      (body := fun p h₂ =>
        encodeDownwardQBFRaw p.1.1.1.qbfToks (p.1.1.1.pos + 1 + p.2) p.1.1.1.vals
          p.1.1.2.2 h₂)
      (computableInPolyTime_encodeDownwardQBFRaw (hd_qt.comp (ha.comp (.fst _ _)))
        (hp2'.comp (.fst _ _)) (hd_vals.comp (ha.comp (.fst _ _)))
        (hb.comp (ha.comp (.fst _ _))) (.snd _ _))
    have hsp1_body : ComputableInPolyTime
        (fun r : ((DecodedQBF × Bool × ℕ) × (ArithQBF.Kind × ℕ)) × ℕ =>
          childQueryWordBinInner r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.2)
        (encProd encAT encUnary) encBits :=
      ((bool_not.comp (hside.comp ha)).ite
        (computableInPolyTime_encodeDownwardQBFRaw (hd_qt.comp ha) hp1' (hd_vals.comp ha)
          (hb.comp ha) hh1) hright).of_enc_eq fun _ => congrArg encBits rfl
    exact (hsp1.optionElimWithInput (const [])
      (body := fun r h₁ => childQueryWordBinInner r.1.1 r.1.2.1 r.1.2.2 h₁)
      hsp1_body).of_enc_eq fun _ => congrArg encBits rfl
  have hop_br : ComputableInPolyTime
      (fun r : (DecodedQBF × Bool × ℕ) × (ArithQBF.Kind × ℕ) =>
        encodeDownwardQBFRaw r.1.1.qbfToks (r.1.1.pos + 1)
          (updateVals (r.1.1.qbfToks.map Prod.snd) r.1.1.vals r.2.2
            (if r.1.2.1 then 1 else 0)) r.1.2.2 (r.1.1.span - 1)) encAT encBits := by
    have hupd := computableInPolyTime_updateVals (hxs.comp hf) (hd_vals.comp hf) hv
      ((hside.comp hf).ite (const 1) (const 0))
    exact computableInPolyTime_encodeDownwardQBFRaw (hd_qt.comp hf) hp1 hupd (hb.comp hf) hsm1
  have hkeq : ∀ k : ArithQBF.Kind, ComputableInPolyTime
      (fun r : (DecodedQBF × Bool × ℕ) × (ArithQBF.Kind × ℕ) => r.2.1 == k) encAT encBool :=
    fun k => (of_finite (fun x : ArithQBF.Kind => x == k)).comp hkd
  have hv0 : ComputableInPolyTime
      (fun r : (DecodedQBF × Bool × ℕ) × (ArithQBF.Kind × ℕ) => r.2.2 == 0) encAT encBool :=
    (pt_binary_eq.comp (hv.prod (const 0))).of_enc_eq fun r =>
      congrArg encBool (by by_cases h : r.2.2 = 0 <;> simp [h])
  have hfull := (bool_and.comp ((hkeq .not).prod hv0)).ite hnot_br
    ((bool_and.comp ((bool_or.comp ((hkeq .and).prod (hkeq .or))).prod hv0)).ite hbin_br
      ((bool_or.comp ((bool_or.comp ((hkeq .ex).prod (hkeq .all))).prod (hkeq .lin))).ite
        hop_br (const [])))
  have hbody_cw : ComputableInPolyTime
      (fun r : (DecodedQBF × Bool × ℕ) × (ArithQBF.Kind × ℕ) =>
        childQueryWordTok r.1.1 r.1.2.1 r.1.2.2 r.2) encAT encBits :=
    hfull.of_enc_eq fun ⟨a, kd, v⟩ => congrArg encBits (by
      cases kd with
      | var | top | bot | not | and | or => cases v <;> rfl
      | ex | all | lin => rfl)
  exact (hget.optionElimWithInput (const [])
    (body := fun a tk => childQueryWordTok a.1 a.2.1 a.2.2 tk) hbody_cw).of_enc_eq
    fun _ => congrArg encBits rfl

private theorem computableInPolyTime_childQueryWord {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → DecodedQBF} {side : γ → Bool} {b : γ → ℕ}
    (hd : ComputableInPolyTime d encIn encDecodedQBF)
    (hside : ComputableInPolyTime side encIn encBool)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun a => childQueryWord (d a) (side a) (b a)) encIn encBits :=
  computableInPolyTime_childQueryWord_base.comp (hd.prod (hside.prod hb))

private theorem computableInPolyTime_childQueryBit :
    ComputableInPolyTime childQueryBit
      (encProd encBits (encProd encUnary (encProd encBool encUnary))) encBool := by
  open ComputableInPolyTime in
  let encIn := encProd encBits (encProd encUnary (encProd encBool encUnary))
  have hdec := computableInPolyTime_decodeDownwardQBF.comp
    (fst encBits (encProd encUnary (encProd encBool encUnary)))
  let encPD := encProd encIn encDecodedQBF
  have hb := (fst _ _).comp ((snd _ _).comp (fst encIn encDecodedQBF))
  have hside := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (fst encIn encDecodedQBF)))
  have hk := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst encIn encDecodedQBF)))
  have hword := computableInPolyTime_childQueryWord (snd encIn encDecodedQBF) hside hb
  have hbody_qb : ComputableInPolyTime
      (fun q : (List Bool × ℕ × Bool × ℕ) × DecodedQBF =>
        (childQueryWord q.2 q.1.2.2.1 q.1.2.1).getD q.1.2.2.2 false) encPD encBool :=
    ((bitsGetElem? hword hk).optionElimWithInput (const false)
      (body := fun _ b => b) (snd encPD encBool)).of_enc_eq fun q =>
        congrArg encBool (by
          dsimp only [Function.comp_apply]
          cases hge : (childQueryWord q.2 q.1.2.2.1 q.1.2.1)[q.1.2.2.2]? <;>
            simp [List.getD_eq_getElem?_getD, hge])
  exact (hdec.optionElimWithInput (const false)
    (body := fun p d => (childQueryWord d p.2.2.1 p.2.1).getD p.2.2.2 false)
    hbody_qb).of_enc_eq fun ⟨z, b, side, k⟩ => by
      unfold childQueryBit
      dsimp only [Function.comp_apply]
      cases decodeDownwardQBF z <;> rfl

private theorem computableInPolyTime_combineInternalReadVal (side : Bool) :
    ComputableInPolyTime
      (fun q : (List Bool × List Bool) × DecodedQBF =>
        combineInternalReadVal q.1.1 q.1.2 q.2 side)
      (encProd (encProd encBits encBits) encDecodedQBF) encUnary := by
  open ComputableInPolyTime in
  let encIn := encProd encBits encBits
  let encPD := encProd encIn encDecodedQBF
  have hz := (fst encBits encBits).comp (fst encIn encDecodedQBF)
  have hans := (snd encBits encBits).comp (fst encIn encDecodedQBF)
  have hd := snd encIn encDecodedQBF
  have hm := length_bits.comp hz
  have hd_qt : ComputableInPolyTime (fun q : (List Bool × List Bool) × DecodedQBF => q.2.qbfToks)
      encPD (encList TQBF.encToken) := encDecodedQBF_qbfToks_polyTime hd
  have hp := computableInPolyTime_modulusOfTokens.comp hd_qt
  have hw := computableInPolyTime_width hp
  have hj : ComputableInPolyTime (fun q : (List Bool × List Bool) × DecodedQBF =>
      childQueryLen q.2 side) encPD encUnary :=
    length_bits.comp (computableInPolyTime_childQueryWord hd (const side) (const 0))
  have hoff : ComputableInPolyTime (fun q : (List Bool × List Bool) × DecodedQBF =>
      childQueryLen q.2 side * (2 * q.1.1.length) + (if side then q.1.1.length else 0))
      encPD encUnary := by
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact unary_mul.comp (hj.prod (unary_mul.comp ((const 2).prod hm)))
    · simp only [↓reduceIte]
      exact unary_add.comp
        ((unary_mul.comp (hj.prod (unary_mul.comp ((const 2).prod hm)))).prod hm)
  have hbit_at : ComputableInPolyTime
      (fun r : ((List Bool × List Bool) × DecodedQBF) × ℕ =>
        r.1.1.2.getD (childQueryLen r.1.2 side * (2 * r.1.1.1.length) +
          (if side then r.1.1.1.length else 0) + r.2) false)
      (encProd encPD encUnary) encBool :=
    ((bitsGetElem? (hans.comp (fst encPD encUnary))
      (unary_add.comp ((hoff.comp (fst encPD encUnary)).prod
        (snd encPD encUnary)))).optionElimWithInput (const false)
          (body := fun _ b => b) (snd (encProd encPD encUnary) encBool)).of_enc_eq fun r =>
            congrArg encBool (by
              dsimp only [Function.comp_apply]
              cases hge : r.1.1.2[(childQueryLen r.1.2 side * (2 * r.1.1.1.length) +
                (if side then r.1.1.1.length else 0)) + r.2]? <;>
                simp [List.getD_eq_getElem?_getD, hge])
  have hbits := mapToBitsWithInput
    (f := fun q b => q.1.2.getD (childQueryLen q.2 side * (2 * q.1.1.length) +
      (if side then q.1.1.length else 0) + b) false)
    (range.comp hw) hbit_at
  exact (computableInPolyTime_readBoundedLowBits hp hbits).of_enc_eq fun _ =>
    congrArg encUnary rfl

private theorem computableInPolyTime_combineInternalTok :
    ComputableInPolyTime
      (fun r : ((List Bool × List Bool) × DecodedQBF) × (ArithQBF.Kind × ℕ) =>
        combineInternalTok r.1.1.1 r.1.1.2 r.1.2 r.2)
      (encProd (encProd (encProd encBits encBits) encDecodedQBF) encArithToken) encBool := by
  open ComputableInPolyTime in
  let encIn := encProd encBits encBits
  let encPD := encProd encIn encDecodedQBF
  let encPDT := encProd encPD encArithToken
  have hd := snd encIn encDecodedQBF
  have hd_qt : ComputableInPolyTime (fun q : (List Bool × List Bool) × DecodedQBF => q.2.qbfToks)
      encPD (encList TQBF.encToken) := encDecodedQBF_qbfToks_polyTime hd
  have hd_vals : ComputableInPolyTime (fun q : (List Bool × List Bool) × DecodedQBF => q.2.vals)
      encPD (encList encUnary) := encDecodedQBF_vals_polyTime hd
  have hd_bit : ComputableInPolyTime (fun q : (List Bool × List Bool) × DecodedQBF => q.2.bitIdx)
      encPD encUnary := encDecodedQBF_bitIdx_polyTime hd
  have hxs : ComputableInPolyTime (fun q : (List Bool × List Bool) × DecodedQBF =>
      q.2.qbfToks.map Prod.snd) encPD (encList encNat) :=
    (map (snd TQBF.encKind encNat)).comp hd_qt
  have hp := computableInPolyTime_modulusOfTokens.comp hd_qt
  have hc0 := computableInPolyTime_combineInternalReadVal false
  have hc1 := computableInPolyTime_combineInternalReadVal true
  have hf := fst encPD encArithToken
  have hkd := (fst _ _).comp (snd encPD encArithToken)
  have hv := (snd _ _).comp (snd encPD encArithToken)
  have hpt := (zip encNat encUnary).comp ((hxs.comp hf).prod (hd_vals.comp hf))
  have hlu := computableInPolyTime_lookupPt hpt hv
  have hpr := hp.comp hf
  have hbr := hd_bit.comp hf
  have htb : ∀ {v : ((List Bool × List Bool) × DecodedQBF) × (ArithQBF.Kind × ℕ) → ℕ},
      ComputableInPolyTime v encPDT encUnary →
      ComputableInPolyTime (fun r => (v r).testBit r.1.2.bitIdx) encPDT encBool := fun hv =>
    unary_testBit' hv hbr
  have hkeq : ∀ k : ArithQBF.Kind, ComputableInPolyTime
      (fun r : ((List Bool × List Bool) × DecodedQBF) × (ArithQBF.Kind × ℕ) => r.2.1 == k)
      encPDT encBool :=
    fun k => (of_finite (fun x : ArithQBF.Kind => x == k)).comp hkd
  have hv0 : ComputableInPolyTime
      (fun r : ((List Bool × List Bool) × DecodedQBF) × (ArithQBF.Kind × ℕ) => r.2.2 == 0)
      encPDT encBool :=
    (pt_binary_eq.comp (hv.prod (const 0))).of_enc_eq fun r =>
      congrArg encBool (by by_cases h : r.2.2 = 0 <;> simp [h])
  have hfull := (bool_and.comp ((hkeq .not).prod hv0)).ite
    (htb (computableInPolyTime_subMod hpr (const 1) (hc0.comp hf)))
    ((bool_and.comp ((hkeq .and).prod hv0)).ite
      (htb (computableInPolyTime_connectiveMod .and hpr (hc0.comp hf) (hc1.comp hf)))
      ((bool_and.comp ((hkeq .or).prod hv0)).ite
        (htb (computableInPolyTime_connectiveMod .or hpr (hc0.comp hf) (hc1.comp hf)))
        ((hkeq .ex).ite
          (htb (computableInPolyTime_operatorMod .ex hpr hlu (hc0.comp hf) (hc1.comp hf)))
          ((hkeq .all).ite
            (htb (computableInPolyTime_operatorMod .all hpr hlu (hc0.comp hf) (hc1.comp hf)))
            ((hkeq .lin).ite
              (htb (computableInPolyTime_operatorMod .lin hpr hlu (hc0.comp hf) (hc1.comp hf)))
              (const false))))))
  exact hfull.of_enc_eq fun ⟨q, kd, v⟩ => congrArg encBool (by
    unfold combineInternalTok; dsimp only [Function.comp_apply]
    cases kd with
    | var | top | bot | not | and | or => cases v <;> rfl
    | ex | all | lin => rfl)

attribute [local irreducible] combineInternalTok in
private theorem computableInPolyTime_combineInternalDownwardQBF :
    ComputableInPolyTime combineInternalDownwardQBF (encProd encBits encBits) encBool := by
  open ComputableInPolyTime in
  let encIn := encProd encBits encBits
  have hdec := computableInPolyTime_decodeDownwardQBF.comp (fst encBits encBits)
  let encPD := encProd encIn encDecodedQBF
  have hbody_comb : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × DecodedQBF => combineInternalBody q.1 q.2)
      encPD encBool := by
    have hd := snd encIn encDecodedQBF
    have hd_qt := encDecodedQBF_qbfToks_polyTime hd
    have hd_pos := encDecodedQBF_pos_polyTime hd
    have harith := computableInPolyTime_arithTokens.comp hd_qt
    have hget := ComputableInPolyTime.getElem? (encA := encArithToken) harith hd_pos
    exact (hget.optionElimWithInput (const false)
      (body := fun q tk => combineInternalTok q.1.1 q.1.2 q.2 tk)
      computableInPolyTime_combineInternalTok).of_enc_eq
      fun _ => congrArg encBool rfl
  exact (hdec.optionElimWithInput (const false) (body := combineInternalBody)
    hbody_comb).of_enc_eq fun _ => congrArg encBool rfl

private theorem childQueryWord_not {d : DecodedQBF} {ψ : QBF ℕ} {h : ℕ}
    (htoks : d.qbfToks = ψ.tokens)
    (hget : (ψ.arithmetize (linVars ψ)).tokens[d.pos]? = some (.not, 0))
    (hsp : d.span - 1 = h) (b : ℕ) :
    childQueryWord d false b = encodeDownwardQBF ψ (d.pos + 1) d.vals b h := by
  have harith : ψ.tokens.flatMap (QBF.expandToken (ψ.tokens.map Prod.snd)) =
      (ψ.arithmetize (linVars ψ)).tokens := (QBF.tokens_arithmetize (linVars ψ) ψ).symm
  unfold childQueryWord childQueryWordTok
  simp only [htoks, harith, hget, Option.elim_some, Bool.not_false, ↓reduceIte, hsp,
    encodeDownwardQBF]

private theorem childQueryWord_bin {d : DecodedQBF} {ψ : QBF ℕ} {o : ArithQBF.Connective}
    {h₁ h₂ : ℕ} (htoks : d.qbfToks = ψ.tokens)
    (hget : (ψ.arithmetize (linVars ψ)).tokens[d.pos]? = some (binHeadToken o))
    (hps₁ : prefixSpan arithTokenArity
      ((ψ.arithmetize (linVars ψ)).tokens.drop (d.pos + 1)) = some h₁)
    (hps₂ : prefixSpan arithTokenArity
      ((ψ.arithmetize (linVars ψ)).tokens.drop (d.pos + 1 + h₁)) = some h₂)
    (b : ℕ) :
    childQueryWord d false b = encodeDownwardQBF ψ (d.pos + 1) d.vals b h₁ ∧
    childQueryWord d true b = encodeDownwardQBF ψ (d.pos + 1 + h₁) d.vals b h₂ := by
  have harith : ψ.tokens.flatMap (QBF.expandToken (ψ.tokens.map Prod.snd)) =
      (ψ.arithmetize (linVars ψ)).tokens := (QBF.tokens_arithmetize (linVars ψ) ψ).symm
  unfold childQueryWord childQueryWordTok childQueryWordBin childQueryWordBinInner encodeDownwardQBF
  dsimp only
  rw [htoks, harith, hget]
  cases o <;>
  · dsimp only [binHeadToken, Option.elim_some]
    rw [hps₁]
    dsimp only [Option.elim_some]
    rw [hps₂]
    simp only [Option.elim_some, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, trivial⟩

private theorem childQueryWord_op {d : DecodedQBF} {ψ : QBF ℕ} {o : ArithQBF.Operator}
    {v h : ℕ} (htoks : d.qbfToks = ψ.tokens)
    (hget : (ψ.arithmetize (linVars ψ)).tokens[d.pos]? = some (opHeadToken o v))
    (hsp : d.span - 1 = h) (b : ℕ) :
    childQueryWord d false b =
      encodeDownwardQBF ψ (d.pos + 1) (updateVals (linVars ψ) d.vals v 0) b h ∧
    childQueryWord d true b =
      encodeDownwardQBF ψ (d.pos + 1) (updateVals (linVars ψ) d.vals v 1) b h := by
  have harith : ψ.tokens.flatMap (QBF.expandToken (ψ.tokens.map Prod.snd)) =
      (ψ.arithmetize (linVars ψ)).tokens := (QBF.tokens_arithmetize (linVars ψ) ψ).symm
  unfold childQueryWord childQueryWordTok encodeDownwardQBF
  dsimp only
  rw [htoks, harith, hget]
  cases o <;>
  · dsimp only [opHeadToken, Option.elim_some]
    simp only [Bool.false_eq_true, ↓reduceIte, hsp, linVars]
    exact ⟨trivial, trivial⟩

private theorem readChild_combineInternal {m L : ℕ}
    {z : BitString m} {d : DecodedQBF} (hdec : decodeDownwardQBF (List.ofFn z) = some d)
    {ψ : QBF ℕ} (hd_len : d.qbfLen = (encQBF ψ).length)
    (hz_len : m = downwardQBFBase L + d.span) (hLeq : d.qbfLen = L)
    (hw_lt_m : width (modulus ψ) < m)
    {e : ArithQBF ℕ} (helen : e.tokens.length = d.span)
    {side : Bool} {ec : ArithQBF ℕ} {posc : ℕ} {valsc : List ℕ}
    {restc : List (ArithQBF.Kind × ℕ)}
    (hposc : posc < (ψ.arithmetize (linVars ψ)).tokens.length)
    (hdropc : (ψ.arithmetize (linVars ψ)).tokens.drop posc = ec.tokens ++ restc)
    (hvlc : valsc.length = ψ.tokens.length) (hvltc : ∀ v ∈ valsc, v < modulus ψ)
    (hlt_ec : ec.tokens.length < e.tokens.length)
    (hword : ∀ b, childQueryWord d side b = encodeDownwardQBF ψ posc valsc b ec.tokens.length) :
    readBoundedLowBits (modulus ψ)
      ((List.range (width (modulus ψ))).map fun b =>
        (List.ofFn fun idx : Fin (2 * m * m) =>
          let j := idx.val / (2 * m)
          let rem := idx.val % (2 * m)
          downwardQBFValueLanguage.slice j fun k : Fin j =>
            childQueryBit (List.ofFn z, (rem % m, decide (m ≤ rem), k.val))).getD
          (childQueryLen d side * (2 * m) + (if side then m else 0) + b) false) =
      (ec.eval (ptFun (modulus ψ) (linVars ψ) valsc)).val := by
  have : NeZero (modulus ψ) := ⟨(prime_modulus ψ).1.pos.ne'⟩
  have hvc_le : valsc.length * width (modulus ψ) ≤ downwardQBFValsWidth (encQBF ψ).length := by
    have hs' : ψ.tokens.length ≤ (encQBF ψ).length := by
      have := three_mul_length_tokens_le ψ; omega
    rw [hvlc, downwardQBFValsWidth]
    exact Nat.mul_le_mul hs' (width_modulus_lt_maxWidth ψ).le
  have hj_eq : childQueryLen d side = downwardQBFBase (encQBF ψ).length + ec.tokens.length := by
    rw [childQueryLen, hword 0]; exact length_encodeDownwardQBFRaw hvc_le
  set jc := downwardQBFBase (encQBF ψ).length + ec.tokens.length
  have hjc_lt : jc < m := by
    have hbase_eq : downwardQBFBase (encQBF ψ).length = downwardQBFBase L := by
      rw [← hd_len, hLeq]
    omega
  have hbits : ((List.range (width (modulus ψ))).map fun b =>
      (List.ofFn fun idx : Fin (2 * m * m) =>
        let j := idx.val / (2 * m)
        let rem := idx.val % (2 * m)
        downwardQBFValueLanguage.slice j fun k : Fin j =>
          childQueryBit (List.ofFn z, (rem % m, decide (m ≤ rem), k.val))).getD
        (childQueryLen d side * (2 * m) + (if side then m else 0) + b) false) =
      BitString.lowBits (width (modulus ψ))
        (ec.eval (ptFun (modulus ψ) (linVars ψ) valsc)).val := by
    refine List.ext_getElem (by simp [BitString.length_lowBits]) fun b hb₁ hb₂ => ?_
    simp only [List.getElem_map, List.getElem_range, BitString.lowBits]
    have hb_w : b < width (modulus ψ) := by
      simp only [List.length_map, List.length_range] at hb₁; exact hb₁
    have hb_m : b < m := hb_w.trans hw_lt_m
    have hidx_lt : jc * (2 * m) + (if side then m else 0) + b < 2 * m * m := by
      cases side <;> simp <;> nlinarith
    rw [hj_eq, List.getD_eq_getElem _ _ (by simp [hidx_lt]), List.getElem_ofFn]
    have hdiv : (jc * (2 * m) + (if side then m else 0) + b) / (2 * m) = jc := by
      have hrem_lt : (if side then m else 0) + b < 2 * m := by
        cases side <;> simp <;> omega
      rw [add_assoc, mul_comm jc (2 * m), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt hrem_lt, add_zero]
    have hmod : (jc * (2 * m) + (if side then m else 0) + b) % (2 * m) =
        (if side then m else 0) + b := by
      have hrem_lt : (if side then m else 0) + b < 2 * m := by
        cases side <;> simp <;> omega
      rw [add_assoc, mul_comm jc (2 * m), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    have hside_eq : decide (m ≤ (if side then m else 0) + b) = side := by
      cases side <;> simp [Nat.not_le_of_lt hb_m]
    have hb_eq : ((if side then m else 0) + b) % m = b := by
      cases side <;> simp [Nat.mod_eq_of_lt hb_m]
    rw [Bool.eq_iff_iff]
    simp only [hmod, hside_eq, hb_eq, Language.slice_eq_true_iff]
    have hof : (List.ofFn fun k : Fin ((jc * (2 * m) + (if side then m else 0) + b) / (2 * m)) =>
          childQueryBit (List.ofFn z, (b, side, k.val))) =
        encodeDownwardQBF ψ posc valsc b ec.tokens.length := by
      have hlen_w : (encodeDownwardQBF ψ posc valsc b ec.tokens.length).length = jc :=
        length_encodeDownwardQBFRaw hvc_le
      refine List.ext_getElem (by simp [hdiv, hlen_w]) fun k hk₁ hk₂ => ?_
      rw [List.getElem_ofFn]
      simp only [childQueryBit, hdec, hword b, List.getD_eq_getElem _ _ hk₂]
    rw [hof]
    exact mem_downwardQBFValueLanguage_encode_iff hposc hdropc hvlc hvltc hb_w
  rw [hbits]
  have hvl : (ec.eval (ptFun (modulus ψ) (linVars ψ) valsc)).val < modulus ψ := ZMod.val_lt _
  exact readBoundedLowBits_eq
    (hvl.trans (Nat.lt_pow_succ_log_self Nat.one_lt_two _)) hvl.le

private theorem combineInternalDownwardQBF_sem {m L : ℕ}
    (hlo : downwardQBFBase L + 1 ≤ m)
    (hhi : m ≤ downwardQBFBase L + downwardQBFMaxTokens L)
    (hh2 : 2 ≤ m - downwardQBFBase L) (z : BitString m) :
    let qbitFn : ℕ → Bool → ℕ → BitString m → Bool :=
      fun b side k z => childQueryBit (List.ofFn z, (b, side, k))
    let ansBit : Fin (2 * m * m) → BitString m → Bool := fun idx z =>
      let j := idx.val / (2 * m)
      let rem := idx.val % (2 * m)
      let side := decide (m ≤ rem)
      let b := rem % m
      downwardQBFValueLanguage.slice j fun k : Fin j => qbitFn b side k.val z
    List.ofFn z ∈ downwardQBFValueLanguage ↔
      combineInternalDownwardQBF (List.ofFn z, List.ofFn fun idx => ansBit idx z) = true := by
  intro qbitFn ansBit
  cases hdec : decodeDownwardQBF (List.ofFn z) with
  | none =>
    simp only [combineInternalDownwardQBF, hdec, Option.elim_none, Bool.false_eq_true, iff_false]
    exact notMem_downwardQBFValueLanguage_of_decode_none hdec
  | some d =>
    obtain ⟨ψ, e, rest, hd_toks, hd_len, hz_len, _, _, hpos, hdrop, helen, hvlen, hvlt,
      hbit, hz_eq⟩ := decodeDownwardQBF_sound hdec
    rw [List.length_ofFn] at hz_len
    have hLeq : d.qbfLen = L := downwardQBFBand_unique ⟨by omega, by omega⟩ ⟨hlo, hhi⟩
    rw [hLeq] at hz_len
    have hsp_eq : d.span = m - downwardQBFBase L := by omega
    have he_ge2 : 2 ≤ e.tokens.length := by omega
    have : NeZero (modulus ψ) := ⟨(prime_modulus ψ).1.pos.ne'⟩
    have harith : ψ.tokens.flatMap (QBF.expandToken (ψ.tokens.map Prod.snd)) =
        (ψ.arithmetize (linVars ψ)).tokens := (QBF.tokens_arithmetize (linVars ψ) ψ).symm
    have hxs_len : (linVars ψ).length = ψ.tokens.length := List.length_map ..
    have hw_lt_m : width (modulus ψ) < m := by
      have h1 := width_modulus_lt_maxWidth ψ
      have h2 := downwardQBFMaxWidth_le_base (encQBF ψ).length
      rw [← hd_len, hLeq] at h1 h2
      omega
    conv_lhs =>
      rw [hz_eq, ← helen, mem_downwardQBFValueLanguage_encode_iff hpos hdrop hvlen hvlt hbit]
    simp only [combineInternalDownwardQBF, combineInternalBody, hdec, Option.elim_some, hd_toks,
      harith, ansBit, qbitFn]
    cases e with
    | var _ | top | bot => simp [ArithQBF.tokens] at he_ge2
    | not e₁ =>
      have hget : (ψ.arithmetize (linVars ψ)).tokens[d.pos]? = some (.not, 0) := by
        have := congrArg List.head? hdrop; simpa [ArithQBF.tokens, List.head?_drop] using this
      have hdrop₁ : (ψ.arithmetize (linVars ψ)).tokens.drop (d.pos + 1) =
          e₁.tokens ++ rest := by rw [← List.drop_drop, hdrop]; rfl
      have hpos₁ : d.pos + 1 < (ψ.arithmetize (linVars ψ)).tokens.length := by
        have := congrArg List.length hdrop
        simp [ArithQBF.tokens] at this; have := length_arithTokens_pos e₁; omega
      have hsp1 : d.span - 1 = e₁.tokens.length := by
        simp [← helen, ArithQBF.tokens]
      have hrc := readChild_combineInternal hdec hd_len hz_len hLeq hw_lt_m helen
        (side := false) hpos₁ hdrop₁ hvlen hvlt (by simp [ArithQBF.tokens])
        (childQueryWord_not hd_toks hget hsp1)
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hrc
      rw [hget]
      simp only [Option.elim_some, combineInternalTok, combineInternalReadVal, List.length_ofFn,
        hd_toks, modulusOfTokens_tokens, Bool.false_eq_true, ↓reduceIte, add_zero, hrc]
      have heq_v : subMod (modulus ψ) 1 (e₁.eval (ptFun (modulus ψ) (linVars ψ) d.vals)).val =
          ((ArithQBF.not e₁).eval (ptFun (modulus ψ) (linVars ψ) d.vals)).val := by
        rw [← ZMod.val_natCast_of_lt (subMod_lt (p := modulus ψ) 1 _)]
        congr 1
        rw [natCast_subMod, Nat.cast_one, ZMod.natCast_zmod_val, ArithQBF.eval_not]
      rw [heq_v]
      rfl
    | bin o e₁ e₂ =>
      obtain ⟨htk, hget, hdrop₁, hdrop₂, hpos₁, hpos₂, hps₁, hps₂, _⟩ := arith_drop_bin_spec hdrop
      have hrc0 := readChild_combineInternal hdec hd_len hz_len hLeq hw_lt_m helen
        (side := false) hpos₁ hdrop₁ hvlen hvlt (by rw [htk]; simp)
        (fun b => (childQueryWord_bin hd_toks hget hps₁ hps₂ b).1)
      have hrc1 := readChild_combineInternal hdec hd_len hz_len hLeq hw_lt_m helen
        (side := true) hpos₂ hdrop₂ hvlen hvlt (by rw [htk]; simp)
        (fun b => (childQueryWord_bin hd_toks hget hps₁ hps₂ b).2)
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hrc0
      simp only [↓reduceIte] at hrc1
      have heq_v : connectiveMod (modulus ψ) o
          (e₁.eval (ptFun (modulus ψ) (linVars ψ) d.vals)).val
          (e₂.eval (ptFun (modulus ψ) (linVars ψ) d.vals)).val =
          ((ArithQBF.bin o e₁ e₂).eval (ptFun (modulus ψ) (linVars ψ) d.vals)).val := by
        rw [← ZMod.val_natCast_of_lt (connectiveMod_lt (p := modulus ψ) o _ _)]
        congr 1
        rw [natCast_connectiveMod, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val, ArithQBF.eval_bin]
      cases o <;>
      · rw [hget]
        dsimp only [binHeadToken, Option.elim_some]
        simp only [combineInternalTok, combineInternalReadVal, List.length_ofFn, hd_toks,
          modulusOfTokens_tokens, Bool.false_eq_true, ↓reduceIte, add_zero, hrc0, hrc1, heq_v]
        rfl
    | op o v e₁ =>
      obtain ⟨htk, hget, hdrop₁, hpos₁, _, hv_mem, _, _⟩ := arith_drop_op_spec hpos hdrop
      have hsp1 : d.span - 1 = e₁.tokens.length := by
        rw [← helen, htk]; simp
      have hp1 : 1 < modulus ψ := (prime_modulus ψ).1.one_lt
      have hrc0 := readChild_combineInternal hdec hd_len hz_len hLeq hw_lt_m helen
        (side := false) hpos₁ hdrop₁
        ((length_updateVals (hvlen.trans hxs_len.symm) v 0).trans hxs_len)
        (lt_of_mem_updateVals hvlt (prime_modulus ψ).1.pos)
        (by rw [htk]; simp) (fun b => (childQueryWord_op hd_toks hget hsp1 b).1)
      have hrc1 := readChild_combineInternal hdec hd_len hz_len hLeq hw_lt_m helen
        (side := true) hpos₁ hdrop₁
        ((length_updateVals (hvlen.trans hxs_len.symm) v 1).trans hxs_len)
        (lt_of_mem_updateVals hvlt hp1)
        (by rw [htk]; simp) (fun b => (childQueryWord_op hd_toks hget hsp1 b).2)
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hrc0
      simp only [↓reduceIte] at hrc1
      have heq_v : operatorMod (modulus ψ) o (lookupPt ((linVars ψ).zip d.vals) v)
          (e₁.eval (ptFun (modulus ψ) (linVars ψ) (updateVals (linVars ψ) d.vals v 0))).val
          (e₁.eval (ptFun (modulus ψ) (linVars ψ) (updateVals (linVars ψ) d.vals v 1))).val =
          ((ArithQBF.op o v e₁).eval (ptFun (modulus ψ) (linVars ψ) d.vals)).val := by
        rw [← ZMod.val_natCast_of_lt (operatorMod_lt (p := modulus ψ) o _ _ _)]
        congr 1
        rw [natCast_operatorMod, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val, ptFun_updateVals (hvlen.trans hxs_len.symm) hv_mem 0,
          ptFun_updateVals (hvlen.trans hxs_len.symm) hv_mem 1, Nat.cast_zero, Nat.cast_one,
          ArithQBF.eval_op]
        rfl
      cases o <;>
      · rw [hget]
        dsimp only [opHeadToken, Option.elim_some]
        simp only [combineInternalTok, combineInternalReadVal, List.length_ofFn, hd_toks,
          modulusOfTokens_tokens, Bool.false_eq_true, ↓reduceIte, add_zero, hrc0, hrc1]
        rw [show ψ.tokens.map Prod.snd = linVars ψ from rfl, heq_v]
        rfl

/-- **Smooth linear downward self-reducibility of `downwardQBFValueLanguage`**: there exists a
fixed exponent `growthExp : ℕ` such that for every input length `m ≥ 1`, the De Morgan Boolean
circuit complexity of `downwardQBFValueLanguage.slice m` is bounded by
`(m + 1) ^ growthExp * (max_{j < m} s(j) + 1)`. -/
theorem exists_smoothGrowth_downwardQBFValueLanguage :
    ∃ growthExp : ℕ, ∀ m ≥ 1,
      complexity interpretation (single (downwardQBFValueLanguage.slice m)) ≤
        (m + 1) ^ growthExp *
          ((Finset.range m).sup (fun j =>
            complexity interpretation (single (downwardQBFValueLanguage.slice j))) + 1) := by
  obtain ⟨L_leaf, hL_leaf_pp, hL_leaf⟩ :=
    PPoly.exists_of_polyTime computableInPolyTime_leafDecideDownwardQBF
  obtain ⟨L_qbit, hL_qbit_pp, hL_qbit⟩ :=
    PPoly.exists_of_polyTime computableInPolyTime_childQueryBit
  obtain ⟨L_comb, hL_comb_pp, hL_comb⟩ :=
    PPoly.exists_of_polyTime computableInPolyTime_combineInternalDownwardQBF
  have hpp_bound : ∀ {L : Language Bool}, L ∈ PPoly →
      ∃ C d, ∀ n, complexity interpretation (single (L.slice n)) ≤ C * (n + 1) ^ d := by
    intro L hL
    obtain ⟨d, hd⟩ := mem_PPoly.mp hL
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hd
    refine ⟨max 1 ((Finset.range N).sup
      fun n => complexity interpretation (single (L.slice n))), d, fun n => ?_⟩
    by_cases hn : N ≤ n
    · have h1 := hN n hn
      have hpow : n ^ d ≤ (n + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ n) d
      exact (h1.trans hpow).trans (Nat.le_mul_of_pos_left _ (by positivity))
    · have hlt : n < N := by omega
      have hsup : complexity interpretation (single (L.slice n)) ≤
          max 1 ((Finset.range N).sup fun k => complexity interpretation (single (L.slice k))) :=
        (Finset.le_sup (f := fun k => complexity interpretation (single (L.slice k)))
          (Finset.mem_range.mpr hlt)).trans (le_max_right _ _)
      exact hsup.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos n)))
  obtain ⟨C₁, d₁, hC₁⟩ := hpp_bound hL_leaf_pp
  obtain ⟨C₂, d₂, hC₂⟩ := hpp_bound hL_qbit_pp
  obtain ⟨C₃, d₃, hC₃⟩ := hpp_bound hL_comb_pp
  -- Pick `growthExp` large enough to dominate every polynomial overhead for `m ≥ 1` (`m + 1 ≥ 2`).
  let D_poly : ℕ := max d₁ (max (d₂ + 3) (2 * d₃ + 2))
  let C_tot : ℕ := C₁ + 2 * (C₂ * 6 ^ d₂ + 3) + (C₃ * 4 ^ d₃ + 4) + 4
  let growthExp : ℕ := D_poly + Nat.clog 2 C_tot + 2
  refine ⟨growthExp, fun m hm => ?_⟩
  set S := (Finset.range m).sup
    (fun j => complexity interpretation (single (downwardQBFValueLanguage.slice j)))
  have hm2 : 2 ≤ m + 1 := by omega
  have hC_le_pow : C_tot ≤ (m + 1) ^ (Nat.clog 2 C_tot + 2) := by
    calc C_tot ≤ 2 ^ Nat.clog 2 C_tot := Nat.le_pow_clog Nat.one_lt_two C_tot
      _ ≤ 2 ^ (Nat.clog 2 C_tot + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ (m + 1) ^ (Nat.clog 2 C_tot + 2) := Nat.pow_le_pow_left hm2 _
  have hpoly_dom : C_tot * (m + 1) ^ D_poly ≤ (m + 1) ^ growthExp := by
    calc C_tot * (m + 1) ^ D_poly
        ≤ (m + 1) ^ (Nat.clog 2 C_tot + 2) * (m + 1) ^ D_poly :=
          Nat.mul_le_mul_right _ hC_le_pow
      _ = (m + 1) ^ growthExp := by rw [← pow_add]; congr 1; dsimp only [growthExp]; omega
  have h1_pow : 1 ≤ (m + 1) ^ growthExp := Nat.one_le_pow _ _ (by omega)
  by_cases hact : ∃ L, downwardQBFBase L + 1 ≤ m ∧ m ≤ downwardQBFBase L + downwardQBFMaxTokens L
  · obtain ⟨L, hlo, hhi⟩ := hact
    set h := m - downwardQBFBase L
    by_cases hh1 : h = 1
    · -- Leaf band (`h = 1`): decided directly by `L_leaf.slice m`
      have hslice : downwardQBFValueLanguage.slice m = L_leaf.slice m := by
        funext z
        rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, Language.slice_eq_true_iff,
          show List.ofFn z = encBits (List.ofFn z) from rfl, ← hL_leaf]
        symm
        refine leafDecideDownwardQBF_eq_true_iff fun d hd => ?_
        obtain ⟨_, _, _, _, _, hzlen, h1, h2, _⟩ := decodeDownwardQBF_sound hd
        rw [List.length_ofFn] at hzlen
        have hLeq : d.qbfLen = L := downwardQBFBand_unique ⟨by omega, by omega⟩ ⟨hlo, hhi⟩
        rw [hLeq] at hzlen
        omega
      rw [hslice]
      calc complexity interpretation (single (L_leaf.slice m))
          ≤ C₁ * (m + 1) ^ d₁ := hC₁ m
        _ ≤ C_tot * (m + 1) ^ D_poly := Nat.mul_le_mul (by dsimp only [C_tot]; omega)
            (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
        _ ≤ (m + 1) ^ growthExp := hpoly_dom
        _ ≤ (m + 1) ^ growthExp * (S + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos S)
    · -- Internal band (`2 ≤ h ≤ downwardQBFMaxTokens L`)
      have hh2 : 2 ≤ h := by omega
      let encParam := encProd encUnary (encProd encBool encUnary)
      let qbitFn : ℕ → Bool → ℕ → BitString m → Bool :=
        fun b side k z => childQueryBit (List.ofFn z, (b, side, k))
      have hqbit_comp : ∀ b side k, b < m → k < m →
          complexity interpretation (single (qbitFn b side k)) ≤
            C₂ * 6 ^ d₂ * (m + 1) ^ d₂ + 2 := by
        intro b side k hb hk
        let tail := encParam (b, side, k)
        have htail_len : tail.length ≤ 3 * m + 4 := by
          simp only [tail, encParam, length_encProd, encUnary_apply, encBool_apply,
            List.length_replicate]
          cases side <;> simp <;> omega
        have heq_fn : qbitFn b side k = fun z =>
            L_qbit.slice (2 * m + 1 + tail.length)
              (substitute (frameAppendConstWiring m tail) z) := by
          funext z
          rw [Bool.eq_iff_iff, Language.slice_eq_true_iff,
            ofFn_substitute_frameAppendConstWiring,
            show delimit (List.ofFn z) ++ tail =
              encProd encBits encParam (List.ofFn z, (b, side, k)) from rfl, ← hL_qbit]
        rw [heq_fn]
        have hsub := complexity_substitute_le (frameAppendConstWiring m tail)
          (L_qbit.slice (2 * m + 1 + tail.length))
        have hN_le : 2 * m + 1 + tail.length + 1 ≤ 6 * (m + 1) := by omega
        calc complexity interpretation (single _)
            ≤ complexity interpretation (single (L_qbit.slice (2 * m + 1 + tail.length))) + 2 :=
              hsub
          _ ≤ C₂ * (2 * m + 1 + tail.length + 1) ^ d₂ + 2 := Nat.add_le_add_right (hC₂ _) 2
          _ ≤ C₂ * (6 * (m + 1)) ^ d₂ + 2 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN_le _)) 2
          _ = C₂ * 6 ^ d₂ * (m + 1) ^ d₂ + 2 := by rw [mul_pow]; ring
      -- Answer bit vector `ansFn : BitString m → BitString (2 * m * m)`
      let ansBit : Fin (2 * m * m) → BitString m → Bool := fun idx z =>
        let j := idx.val / (2 * m)
        let rem := idx.val % (2 * m)
        let side := decide (m ≤ rem)
        let b := rem % m
        downwardQBFValueLanguage.slice j fun k : Fin j => qbitFn b side k.val z
      have hans_bit_comp : ∀ idx : Fin (2 * m * m),
          complexity interpretation (single (ansBit idx)) ≤
            m * (C₂ * 6 ^ d₂ * (m + 1) ^ d₂ + 2) + S := by
        intro idx
        set j := idx.val / (2 * m)
        set rem := idx.val % (2 * m)
        set side := decide (m ≤ rem)
        set b := rem % m
        have hj_lt : j < m := by
          have := idx.isLt
          exact (Nat.div_lt_iff_lt_mul (by omega)).mpr
            (by rw [show m * (2 * m) = 2 * m * m by ring]; exact this)
        have hb_lt : b < m := Nat.mod_lt rem (by omega)
        have hcomp := complexity_comp_le (I := interpretation)
          (f := fun z (k : Fin j) => qbitFn b side k.val z)
          (g := single (downwardQBFValueLanguage.slice j))
        have hpi := complexity_pi_le (I := interpretation)
          (f := fun (k : Fin j) z => qbitFn b side k.val z)
        have hsum_q : (∑ k : Fin j, complexity interpretation (single (qbitFn b side k.val))) ≤
            m * (C₂ * 6 ^ d₂ * (m + 1) ^ d₂ + 2) := by
          calc _ ≤ ∑ _k : Fin j, (C₂ * 6 ^ d₂ * (m + 1) ^ d₂ + 2) :=
                Finset.sum_le_sum fun k _ => hqbit_comp b side k.val hb_lt (k.isLt.trans hj_lt)
            _ = j * (C₂ * 6 ^ d₂ * (m + 1) ^ d₂ + 2) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            _ ≤ m * (C₂ * 6 ^ d₂ * (m + 1) ^ d₂ + 2) := Nat.mul_le_mul_right _ hj_lt.le
        have hS_j : complexity interpretation (single (downwardQBFValueLanguage.slice j)) ≤ S :=
          Finset.le_sup (f := fun j =>
            complexity interpretation (single (downwardQBFValueLanguage.slice j)))
            (Finset.mem_range.mpr hj_lt)
        exact hcomp.trans (Nat.add_le_add (hpi.trans hsum_q) hS_j)
      -- Full vector `vecFn : BitString m → BitString (m + 2 * m * m)` = `Fin.append z (ans z)`
      let vecFn : BitString m → BitString (m + 2 * m * m) :=
        fun z => Fin.append z fun idx => ansBit idx z
      have hvec_comp : complexity interpretation vecFn ≤
          2 * m * m * (m * (C₂ * 6 ^ d₂ * (m + 1) ^ d₂ + 2) + S) := by
        have hpi := complexity_pi_le (I := interpretation) (f := fun i z => vecFn z i)
        refine hpi.trans ?_
        rw [Fin.sum_univ_add]
        have hleft : (∑ i : Fin m, complexity interpretation
            (single fun z : BitString m => vecFn z (Fin.castAdd (2 * m * m) i))) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          simp [vecFn, Fin.append_left]
        have hright : (∑ idx : Fin (2 * m * m), complexity interpretation
            (single fun z : BitString m => vecFn z (Fin.natAdd m idx))) ≤
            2 * m * m * (m * (C₂ * 6 ^ d₂ * (m + 1) ^ d₂ + 2) + S) := by
          calc _ = ∑ idx : Fin (2 * m * m), complexity interpretation (single (ansBit idx)) :=
                Finset.sum_congr rfl fun idx _ => by simp [vecFn, Fin.append_right]
            _ ≤ ∑ _idx : Fin (2 * m * m), (m * (C₂ * 6 ^ d₂ * (m + 1) ^ d₂ + 2) + S) :=
                Finset.sum_le_sum fun idx _ => hans_bit_comp idx
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [hleft, zero_add]
        exact hright
      -- Combiner circuit on `BitString (m + 2 * m * m)`
      let combFn : BitString (m + 2 * m * m) → Bool := fun za =>
        L_comb.slice (2 * m + 1 + 2 * m * m) (substitute (frameWiring m (2 * m * m)) za)
      have hcomb_comp : complexity interpretation (single combFn) ≤
          C₃ * 4 ^ d₃ * (m + 1) ^ (2 * d₃) + 2 := by
        have hsub := complexity_substitute_le (frameWiring m (2 * m * m))
          (L_comb.slice (2 * m + 1 + 2 * m * m))
        have hN_le : 2 * m + 1 + 2 * m * m + 1 ≤ 4 * (m + 1) ^ 2 := by
          have : 4 * (m + 1) ^ 2 = 4 * m ^ 2 + 8 * m + 4 := by ring
          rw [this, sq]; nlinarith
        calc complexity interpretation (single combFn)
            ≤ complexity interpretation (single (L_comb.slice (2 * m + 1 + 2 * m * m))) + 2 :=
              hsub
          _ ≤ C₃ * (2 * m + 1 + 2 * m * m + 1) ^ d₃ + 2 := Nat.add_le_add_right (hC₃ _) 2
          _ ≤ C₃ * (4 * (m + 1) ^ 2) ^ d₃ + 2 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN_le _)) 2
          _ = C₃ * 4 ^ d₃ * (m + 1) ^ (2 * d₃) + 2 := by rw [mul_pow, ← pow_mul]; ring
      -- Semantic identity: `downwardQBFValueLanguage.slice m = combFn ∘ vecFn`
      have hsem : downwardQBFValueLanguage.slice m = fun z => combFn (vecFn z) := by
        funext z
        rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
        have hcb_iff : combFn (vecFn z) = true ↔
            combineInternalDownwardQBF (List.ofFn z, List.ofFn fun idx => ansBit idx z) = true := by
          simp only [combFn, vecFn, Language.slice_eq_true_iff, ofFn_substitute_frameWiring]
          rw [show delimit (List.ofFn z) ++ (List.ofFn fun idx => ansBit idx z) =
              encProd encBits encBits (List.ofFn z, List.ofFn fun idx => ansBit idx z) from rfl,
            ← hL_comb]
        rw [hcb_iff]
        exact combineInternalDownwardQBF_sem hlo hhi hh2 z
      -- Final arithmetic combining `hvec_comp` and `hcomb_comp`
      have htot_c : complexity interpretation (single (downwardQBFValueLanguage.slice m)) ≤
          2 * m * m * (m * (C₂ * 6 ^ d₂ * (m + 1) ^ d₂ + 2) + S) +
            (C₃ * 4 ^ d₃ * (m + 1) ^ (2 * d₃) + 2) := by
        rw [hsem]
        exact (complexity_comp_le (I := interpretation) vecFn (single combFn)).trans
          (Nat.add_le_add hvec_comp hcomb_comp)
      have hm_le : m ≤ m + 1 := Nat.le_succ m
      have hpow_d2 : (m + 1) ^ (d₂ + 3) ≤ (m + 1) ^ D_poly :=
        Nat.pow_le_pow_right (by omega) ((le_max_left _ _).trans (le_max_right _ _))
      have hpow_d3 : (m + 1) ^ (2 * d₃) ≤ (m + 1) ^ D_poly :=
        Nat.pow_le_pow_right (by omega)
          ((by omega : 2 * d₃ ≤ 2 * d₃ + 2).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hpow_2 : (m + 1) ^ 2 ≤ (m + 1) ^ D_poly :=
        Nat.pow_le_pow_right (by omega)
          ((by omega : 2 ≤ 2 * d₃ + 2).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have h1_d2 : 1 ≤ (m + 1) ^ d₂ := Nat.one_le_pow _ _ (by omega)
      have h1_d3 : 1 ≤ (m + 1) ^ (2 * d₃) := Nat.one_le_pow _ _ (by omega)
      have hterm1 : 2 * m * m * (m * (C₂ * 6 ^ d₂ * (m + 1) ^ d₂ + 2)) ≤
          2 * (C₂ * 6 ^ d₂ + 2) * (m + 1) ^ D_poly := by
        have hinner : C₂ * 6 ^ d₂ * (m + 1) ^ d₂ + 2 ≤ (C₂ * 6 ^ d₂ + 2) * (m + 1) ^ d₂ := by
          rw [add_mul]; omega
        calc 2 * m * m * (m * (C₂ * 6 ^ d₂ * (m + 1) ^ d₂ + 2))
            ≤ 2 * (m + 1) * (m + 1) * ((m + 1) * ((C₂ * 6 ^ d₂ + 2) * (m + 1) ^ d₂)) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm_le) hm_le)
                (Nat.mul_le_mul hm_le hinner)
          _ = 2 * (C₂ * 6 ^ d₂ + 2) * (m + 1) ^ (d₂ + 3) := by
              rw [show d₂ + 3 = d₂ + 1 + 1 + 1 by omega, pow_succ, pow_succ, pow_succ]; ring
          _ ≤ 2 * (C₂ * 6 ^ d₂ + 2) * (m + 1) ^ D_poly := Nat.mul_le_mul_left _ hpow_d2
      have hterm2 : 2 * m * m * S ≤ 2 * (m + 1) ^ D_poly * S := by
        have : 2 * m * m ≤ 2 * (m + 1) ^ 2 := by
          rw [sq, ← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm_le) hm_le
        exact Nat.mul_le_mul_right S (this.trans (Nat.mul_le_mul_left 2 hpow_2))
      have hterm3 : C₃ * 4 ^ d₃ * (m + 1) ^ (2 * d₃) + 2 ≤
          (C₃ * 4 ^ d₃ + 2) * (m + 1) ^ D_poly := by
        have : C₃ * 4 ^ d₃ * (m + 1) ^ (2 * d₃) + 2 ≤ (C₃ * 4 ^ d₃ + 2) * (m + 1) ^ (2 * d₃) := by
          rw [add_mul]; omega
        exact this.trans (Nat.mul_le_mul_left _ hpow_d3)
      have hdist : 2 * m * m * (m * (C₂ * 6 ^ d₂ * (m + 1) ^ d₂ + 2) + S) =
          2 * m * m * (m * (C₂ * 6 ^ d₂ * (m + 1) ^ d₂ + 2)) + 2 * m * m * S := by ring
      have hcomb_all : (2 * (C₂ * 6 ^ d₂ + 2) + (C₃ * 4 ^ d₃ + 2)) * (m + 1) ^ D_poly ≤
          (m + 1) ^ growthExp :=
        (Nat.mul_le_mul_right _ (by dsimp only [C_tot]; omega)).trans hpoly_dom
      have hS_all : 2 * (m + 1) ^ D_poly ≤ (m + 1) ^ growthExp :=
        (Nat.mul_le_mul_right _ (by dsimp only [C_tot]; omega)).trans hpoly_dom
      calc complexity interpretation (single (downwardQBFValueLanguage.slice m))
          ≤ (2 * (C₂ * 6 ^ d₂ + 2) + (C₃ * 4 ^ d₃ + 2)) * (m + 1) ^ D_poly +
              2 * (m + 1) ^ D_poly * S := by
              rw [add_mul]; omega
        _ ≤ (m + 1) ^ growthExp + (m + 1) ^ growthExp * S :=
              Nat.add_le_add hcomb_all (Nat.mul_le_mul_right S hS_all)
        _ = (m + 1) ^ growthExp * (S + 1) := by ring
  · -- Inactive length: `slice m = fun _ => false` has circuit complexity `≤ 1`.
    push Not at hact
    rw [slice_downwardQBFValueLanguage_eq_false_of_inactive
      fun L ⟨h1, h2⟩ => (hact L h1).not_ge h2]
    have hconst : complexity interpretation (single fun _ : BitString m => false) ≤ 1 := by
      let c : Circuit signature m 1 :=
        ⟨Program.empty.gate ⟨.const false, fun i => i.elim0⟩, fun _ => .gate ⟨0, Nat.zero_lt_one⟩⟩
      exact complexity_le_of_computes (I := interpretation) (c := c) (by
        rw [Circuit.computes_single_iff]; intro _; rfl)
    exact hconst.trans (h1_pow.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos S)))

end Cslib.Complexity
