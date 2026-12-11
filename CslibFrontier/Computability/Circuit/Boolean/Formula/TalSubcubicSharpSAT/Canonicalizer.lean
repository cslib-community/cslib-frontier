/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.Simplification
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import Mathlib.Data.Nat.NthRoot.Defs

import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Tactic.Ring

/-!
# Prefix-token NNF engine and small-subformula canonicalizer for Tal (2015) `#FormulaSAT`

Internal prefix-token negation-normal-form (NNF) representation, single-pass constant simplifier,
dynamic-programming exact leaf-minimal small-subformula canonicalizer (`buildMinNnfTable`,
`canonWithTable`), and algorithm parameter schedules (`talK`, `talA`, `talM`, `talStop`,
`talGuardBool`) supporting
`CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT`.

## Main definitions

* `FormulaTok`, `deMorganTokens`, `encTalFormula`: internal Polish-prefix De Morgan formula
  serialization and binary-tape encoding.
* `NnfTok`, `nnfToTokens`, `simplifyNnfToks`, `restrictNnfToks`: prefix-token NNF engine and
  constant-propagating restriction.
* `buildMinNnfTable`, `canonWithTable`: exact leaf-minimal canonicalizer for small subformulas.
* `talK`, `talA`, `talM`, `talStop`, `talGuardBool`: subcubic `#FormulaSAT` parameter schedules.

## Main results

* `le_length_encTalFormula`: encoding length lower bounds for `encTalFormula`.
* `canonWithTable_spec`: soundness, minimality, and size guarantees for the dynamic-programming
  canonicalizer.
-/

public section

namespace Cslib.Circuits.Boolean.TalSubcubicSharpSAT

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Circuits.Formula.Hastad
open Turing.MultiTapeTM Finset Function
open scoped BigOperators

/-- Internal Polish-prefix token representing one node of a De Morgan `Formula signature n`:
`tag = 0` is `input varIdx`, `1` is `const false`, `2` is `const true`, `3` is `not`,
`4` is `and`, and `5` is `or` (with `varIdx = 0` on gate tokens). -/
structure FormulaTok where
  /-- Operator or leaf tag (`0` input, `1`/`2` const, `3` not, `4` and, `5` or). -/
  tag : ℕ
  /-- Variable index for input tokens (`0` for constants and gates). -/
  varIdx : ℕ
  deriving DecidableEq

instance : Inhabited FormulaTok := ⟨⟨0, 0⟩⟩

/-- Internal binary-tape encoding of `FormulaTok`: unary `tag` paired with binary `varIdx`. -/
enc_structure encFormulaTok : FormulaTok where
  tag : encUnary,
  varIdx : encNat

/-- Internal Polish-prefix token serialization of a De Morgan `Formula signature n`. -/
@[expose]
def deMorganTokens {n : ℕ} : Formula signature n → List FormulaTok
  | .input i => [⟨0, i.val⟩]
  | .gate op args =>
    match op with
    | .const false => [⟨1, 0⟩]
    | .const true => [⟨2, 0⟩]
    | .not => ⟨3, 0⟩ :: deMorganTokens (args 0)
    | .and => ⟨4, 0⟩ :: deMorganTokens (args 0) ++ deMorganTokens (args 1)
    | .or => ⟨5, 0⟩ :: deMorganTokens (args 0) ++ deMorganTokens (args 1)

private theorem deMorganTokens_append_inj {n : ℕ} :
    ∀ {F₁ F₂ : Formula signature n} {r₁ r₂ : List FormulaTok},
      deMorganTokens F₁ ++ r₁ = deMorganTokens F₂ ++ r₂ → F₁ = F₂ ∧ r₁ = r₂ := by
  intro F₁
  induction F₁ with
  | input i =>
    intro F₂ r₁ r₂ h
    cases F₂ with
    | input j =>
      simp only [deMorganTokens, List.singleton_append, List.cons.injEq,
        FormulaTok.mk.injEq, true_and] at h
      exact ⟨congrArg Formula.input (Fin.ext h.1), h.2⟩
    | gate op₂ _ =>
      cases op₂ with
      | const c => cases c <;> simp [deMorganTokens] at h
      | _ => simp [deMorganTokens] at h
  | gate op₁ args₁ ih₁ =>
    intro F₂ r₁ r₂ h
    cases F₂ with
    | input _ =>
      cases op₁ with
      | const c => cases c <;> simp [deMorganTokens] at h
      | _ => simp [deMorganTokens] at h
    | gate op₂ args₂ =>
      cases op₁ <;> cases op₂
      case const.const c₁ c₂ =>
        cases c₁ <;> cases c₂ <;> simp only [deMorganTokens, List.singleton_append, List.cons.injEq,
          FormulaTok.mk.injEq, true_and] at h
        · exact ⟨congrArg (Formula.gate _) (funext fun j => j.elim0), h⟩
        · exact absurd h.1 (by decide)
        · exact absurd h.1 (by decide)
        · exact ⟨congrArg (Formula.gate _) (funext fun j => j.elim0), h⟩
      case not.not =>
        simp only [deMorganTokens, List.cons_append, List.cons.injEq, true_and] at h
        obtain ⟨h0, hr⟩ := ih₁ 0 h
        exact ⟨by rw [gate_not_eq, gate_not_eq, h0], hr⟩
      case and.and =>
        simp only [deMorganTokens, List.cons_append, List.append_assoc,
          List.cons.injEq, true_and] at h
        obtain ⟨h0, hrest⟩ := ih₁ 0 h; obtain ⟨h1, hr⟩ := ih₁ 1 hrest
        exact ⟨by rw [gate_and_eq, gate_and_eq, h0, h1], hr⟩
      case or.or =>
        simp only [deMorganTokens, List.cons_append, List.append_assoc,
          List.cons.injEq, true_and] at h
        obtain ⟨h0, hrest⟩ := ih₁ 0 h; obtain ⟨h1, hr⟩ := ih₁ 1 hrest
        exact ⟨by rw [gate_or_eq, gate_or_eq, h0, h1], hr⟩
      all_goals (try cases ‹Bool›) <;> simp [deMorganTokens] at h

private theorem deMorganTokens_injective {n : ℕ} :
    Function.Injective (deMorganTokens (n := n)) := fun _ _ h =>
  (deMorganTokens_append_inj (r₁ := []) (r₂ := []) (by simpa using h)).1

/-- Internal binary-tape encoding of De Morgan formulas `(Σ n, Formula signature n)`:
the input count `n` in unary (`encUnary`), paired with the framed Polish-prefix token list
`deMorganTokens F` (`encList encFormulaTok`, unary op-tag and binary variable index). -/
def encTalFormula : (Σ n, Formula signature n) ↪ List Bool :=
  ⟨fun x => encProd encUnary (encList encFormulaTok) (x.1, deMorganTokens x.2), by
    rintro ⟨n₁, F₁⟩ ⟨n₂, F₂⟩ h
    have hp := (encProd encUnary (encList encFormulaTok)).injective h
    obtain ⟨hn, htoks⟩ := Prod.mk.inj hp
    subst hn
    exact congrArg (Sigma.mk _) (deMorganTokens_injective htoks)⟩

theorem encTalFormula_apply (x : Σ n, Formula signature n) :
    encTalFormula x = encProd encUnary (encList encFormulaTok) (x.1, deMorganTokens x.2) := by
  rfl

private theorem length_deMorganTokens {n : ℕ} (F : Formula signature n) :
    (deMorganTokens F).length = F.leafSize + F.size := by
  induction F with
  | input i => simp [deMorganTokens]
  | gate op args ih =>
    cases op with
    | const c =>
      have heq : Formula.gate (Op.const c) args = Formula.const c :=
        congrArg (Formula.gate _) (funext fun j => j.elim0)
      rw [heq]
      cases c <;> simp [deMorganTokens, Formula.const]
    | not =>
      rw [gate_not_eq]
      have h0 := ih 0
      change (⟨3, 0⟩ :: deMorganTokens (args 0)).length = _
      simp only [List.length_cons, Formula.leafSize_not, Formula.size_not]
      omega
    | and =>
      rw [gate_and_eq]
      have h0 := ih 0
      have h1 := ih 1
      change (⟨4, 0⟩ :: deMorganTokens (args 0) ++ deMorganTokens (args 1)).length = _
      simp only [List.cons_append, List.length_cons, List.length_append,
        Formula.leafSize_and, Formula.size_and]
      omega
    | or =>
      rw [gate_or_eq]
      have h0 := ih 0
      have h1 := ih 1
      change (⟨5, 0⟩ :: deMorganTokens (args 0) ++ deMorganTokens (args 1)).length = _
      simp only [List.cons_append, List.length_cons, List.length_append,
        Formula.leafSize_or, Formula.size_or]
      omega

theorem le_length_encTalFormula (x : Σ n, Formula signature n) :
    x.1 ≤ (encTalFormula x).length ∧
      x.2.leafSize + x.2.size ≤ (encTalFormula x).length := by
  rw [encTalFormula_apply, length_encProd]
  dsimp only
  rw [encUnary_apply, List.length_replicate]
  have hlen := Turing.MultiTapeTM.length_le_length_encList encFormulaTok (deMorganTokens x.2)
  rw [length_deMorganTokens] at hlen
  omega

/-- Constant-folding NNF conjunction constructor. -/
@[expose]
def nnfMkAnd {n : ℕ} : DMFormula n → DMFormula n → DMFormula n
  | .const false, _ => .const false
  | .const true, G => G
  | _, .const false => .const false
  | F, .const true => F
  | F, G => .and F G

/-- Constant-folding NNF disjunction constructor. -/
@[expose]
def nnfMkOr {n : ℕ} : DMFormula n → DMFormula n → DMFormula n
  | .const true, _ => .const true
  | .const false, G => G
  | _, .const true => .const true
  | F, .const false => F
  | F, G => .or F G

/-- Bottom-up constant-folding simplifier on `DMFormula`. -/
@[expose]
def nnfSimplify {n : ℕ} : DMFormula n → DMFormula n
  | .const c => .const c
  | .lit i neg => .lit i neg
  | .and F G => nnfMkAnd (nnfSimplify F) (nnfSimplify G)
  | .or F G => nnfMkOr (nnfSimplify F) (nnfSimplify G)

theorem eval_nnfSimplify {n : ℕ} (F : DMFormula n) (x : BitString n) :
    (nnfSimplify F).eval x = F.eval x := by
  induction F with
  | const _ => rfl
  | lit _ _ => rfl
  | and A B ihA ihB =>
    simp only [nnfSimplify, DMFormula.eval_and, ← ihA, ← ihB]
    cases nnfSimplify A with
    | const c => cases c <;> simp [nnfMkAnd]
    | lit _ _ | and _ _ | or _ _ =>
      cases nnfSimplify B with
      | const d => cases d <;> simp [nnfMkAnd]
      | lit _ _ | and _ _ | or _ _ => simp [nnfMkAnd]
  | or A B ihA ihB =>
    simp only [nnfSimplify, DMFormula.eval_or, ← ihA, ← ihB]
    cases nnfSimplify A with
    | const c => cases c <;> simp [nnfMkOr]
    | lit _ _ | and _ _ | or _ _ =>
      cases nnfSimplify B with
      | const d => cases d <;> simp [nnfMkOr]
      | lit _ _ | and _ _ | or _ _ => simp [nnfMkOr]

private theorem leafSize_nnfMkAnd_le {n : ℕ} (A B : DMFormula n) :
    (nnfMkAnd A B).leafSize ≤ A.leafSize + B.leafSize := by
  cases A with
  | const c => cases c <;> simp [nnfMkAnd]
  | lit _ _ | and _ _ | or _ _ =>
    cases B with
    | const d => cases d <;> simp [nnfMkAnd]
    | lit _ _ | and _ _ | or _ _ => simp [nnfMkAnd]

private theorem leafSize_nnfMkOr_le {n : ℕ} (A B : DMFormula n) :
    (nnfMkOr A B).leafSize ≤ A.leafSize + B.leafSize := by
  cases A with
  | const c => cases c <;> simp [nnfMkOr]
  | lit _ _ | and _ _ | or _ _ =>
    cases B with
    | const d => cases d <;> simp [nnfMkOr]
    | lit _ _ | and _ _ | or _ _ => simp [nnfMkOr]

theorem leafSize_nnfSimplify_le {n : ℕ} (F : DMFormula n) :
    (nnfSimplify F).leafSize ≤ F.leafSize := by
  induction F with
  | const _ => exact le_rfl
  | lit _ _ => exact le_rfl
  | and A B ihA ihB =>
    exact (leafSize_nnfMkAnd_le _ _).trans (by simp only [DMFormula.leafSize_and]; omega)
  | or A B ihA ihB =>
    exact (leafSize_nnfMkOr_le _ _).trans (by simp only [DMFormula.leafSize_or]; omega)

theorem nnfSimplify_const_or_noConst {n : ℕ} (F : DMFormula n) :
    (∃ c, nnfSimplify F = .const c) ∨ (nnfSimplify F).NoConst := by
  induction F with
  | const c => exact Or.inl ⟨c, rfl⟩
  | lit _ _ => exact Or.inr trivial
  | and A B ihA ihB =>
    simp only [nnfSimplify]
    cases hA : nnfSimplify A with
    | const c => cases c <;> [exact Or.inl ⟨false, rfl⟩; exact ihB]
    | lit _ _ | and _ _ | or _ _ =>
      have hAcf : (nnfSimplify A).NoConst := ihA.resolve_left fun ⟨_, hc⟩ => by
        rw [hA] at hc; cases hc
      rw [hA] at hAcf
      cases hB : nnfSimplify B with
      | const d => cases d <;> [exact Or.inl ⟨false, rfl⟩; exact Or.inr hAcf]
      | lit _ _ | and _ _ | or _ _ =>
        have hBcf : (nnfSimplify B).NoConst := ihB.resolve_left fun ⟨_, hd⟩ => by
          rw [hB] at hd; cases hd
        rw [hB] at hBcf
        exact Or.inr ⟨hAcf, hBcf⟩
  | or A B ihA ihB =>
    simp only [nnfSimplify]
    cases hA : nnfSimplify A with
    | const c => cases c <;> [exact ihB; exact Or.inl ⟨true, rfl⟩]
    | lit _ _ | and _ _ | or _ _ =>
      have hAcf : (nnfSimplify A).NoConst := ihA.resolve_left fun ⟨_, hc⟩ => by
        rw [hA] at hc; cases hc
      rw [hA] at hAcf
      cases hB : nnfSimplify B with
      | const d => cases d <;> [exact Or.inr hAcf; exact Or.inl ⟨true, rfl⟩]
      | lit _ _ | and _ _ | or _ _ =>
        have hBcf : (nnfSimplify B).NoConst := ihB.resolve_left fun ⟨_, hd⟩ => by
          rw [hB] at hd; cases hd
        rw [hB] at hBcf
        exact Or.inr ⟨hAcf, hBcf⟩

/-- Number of leaves of a `DMFormula n` labelled by `i`. -/
@[expose]
def nnfLeafCountVar {n : ℕ} (i : Fin n) : DMFormula n → ℕ
  | .const _ => 0
  | .lit j _ => if j = i then 1 else 0
  | .and A B => nnfLeafCountVar i A + nnfLeafCountVar i B
  | .or A B => nnfLeafCountVar i A + nnfLeafCountVar i B

private theorem nnfLeafCountVar_mkAnd_le {n : ℕ} (i : Fin n) (A B : DMFormula n) :
    nnfLeafCountVar i (nnfMkAnd A B) ≤ nnfLeafCountVar i A + nnfLeafCountVar i B := by
  cases A with
  | const c => cases c <;> simp [nnfMkAnd, nnfLeafCountVar]
  | lit _ _ | and _ _ | or _ _ =>
    cases B with
    | const d => cases d <;> simp [nnfMkAnd, nnfLeafCountVar]
    | lit _ _ | and _ _ | or _ _ => simp [nnfMkAnd, nnfLeafCountVar]

private theorem nnfLeafCountVar_mkOr_le {n : ℕ} (i : Fin n) (A B : DMFormula n) :
    nnfLeafCountVar i (nnfMkOr A B) ≤ nnfLeafCountVar i A + nnfLeafCountVar i B := by
  cases A with
  | const c => cases c <;> simp [nnfMkOr, nnfLeafCountVar]
  | lit _ _ | and _ _ | or _ _ =>
    cases B with
    | const d => cases d <;> simp [nnfMkOr, nnfLeafCountVar]
    | lit _ _ | and _ _ | or _ _ => simp [nnfMkOr, nnfLeafCountVar]

theorem nnfLeafCountVar_simplify_le {n : ℕ} (i : Fin n) (F : DMFormula n) :
    nnfLeafCountVar i (nnfSimplify F) ≤ nnfLeafCountVar i F := by
  induction F with
  | const _ => exact le_rfl
  | lit _ _ => exact le_rfl
  | and A B ihA ihB =>
    exact (nnfLeafCountVar_mkAnd_le i _ _).trans (by simp only [nnfLeafCountVar]; omega)
  | or A B ihA ihB =>
    exact (nnfLeafCountVar_mkOr_le i _ _).trans (by simp only [nnfLeafCountVar]; omega)

theorem sum_nnfLeafCountVar {n : ℕ} (F : DMFormula n) :
    ∑ i : Fin n, nnfLeafCountVar i F = F.leafSize := by
  induction F with
  | const _ => simp [nnfLeafCountVar]
  | lit j _ => simp [nnfLeafCountVar]
  | and A B ihA ihB => simp [nnfLeafCountVar, Finset.sum_add_distrib, ihA, ihB]
  | or A B ihA ihB => simp [nnfLeafCountVar, Finset.sum_add_distrib, ihA, ihB]

/-- Internal Polish-prefix token for negation-normal-form formulas:
`tag = 0` is `lit varIdx true` (`¬x_i`), `1` is `lit varIdx false` (`x_i`), `2` is `const false`,
`3` is `const true`, `4` is `and`, `5` is `or`. -/
structure NnfTok where
  /-- NNF token tag (`0` neg-lit, `1` pos-lit, `2`/`3` const, `4` and, `5` or). -/
  tag : ℕ
  /-- Variable index for literal tokens (`0` for constants and gates). -/
  varIdx : ℕ
  deriving DecidableEq

instance : Inhabited NnfTok := ⟨⟨0, 0⟩⟩

/-- Binary-tape encoding of `NnfTok`: unary `tag` paired with binary `varIdx`. -/
enc_structure encNnfTok : NnfTok where
  tag : encUnary,
  varIdx : encNat

theorem length_encNnfTok (t : NnfTok) :
    (encNnfTok t).length = 2 * t.tag + 1 + t.varIdx.size := by
  rw [encNnfTok_apply, encNnfTokFields, length_encProd, encUnary_apply, List.length_replicate,
    encNat_apply, Nat.size_eq_bits_len]

/-- Framed list encoding of Polish-prefix `NnfTok` streams. -/
abbrev encNnfToks : List NnfTok ↪ List Bool := encList encNnfTok

/-- Polish-prefix token list of a `DMFormula n`. -/
@[expose]
def nnfToTokens {n : ℕ} : DMFormula n → List NnfTok
  | .const false => [⟨2, 0⟩]
  | .const true => [⟨3, 0⟩]
  | .lit i true => [⟨0, i.val⟩]
  | .lit i false => [⟨1, i.val⟩]
  | .and F G => ⟨4, 0⟩ :: nnfToTokens F ++ nnfToTokens G
  | .or F G => ⟨5, 0⟩ :: nnfToTokens F ++ nnfToTokens G

/-- Convert a De Morgan `Formula signature n` into an equivalent `DMFormula n` without constant
folding (matching `formulaToksToNnf ∘ deMorganTokens`). -/
@[expose]
def nnfOfDeMorgan {n : ℕ} : Formula signature n → DMFormula n
  | .input i => .lit i false
  | .gate op args =>
    match op with
    | .const c => .const c
    | .not => (nnfOfDeMorgan (args 0)).dual
    | .and => .and (nnfOfDeMorgan (args 0)) (nnfOfDeMorgan (args 1))
    | .or => .or (nnfOfDeMorgan (args 0)) (nnfOfDeMorgan (args 1))

theorem eval_nnfOfDeMorgan {n : ℕ} (F : Formula signature n) (x : BitString n) :
    (nnfOfDeMorgan F).eval x = F.eval interpretation x := by
  induction F with
  | input i => simp [nnfOfDeMorgan]
  | gate op args ih =>
    cases op with
    | const c =>
      have heq : Formula.gate (Op.const c) args = Formula.const c :=
        congrArg (Formula.gate _) (funext fun j => j.elim0)
      rw [heq, Formula.eval_const]; simp [nnfOfDeMorgan, Formula.const]
    | not =>
      rw [gate_not_eq, Formula.eval_not]
      change (nnfOfDeMorgan (args 0)).dual.eval x = _
      rw [DMFormula.eval_dual, ih 0]
    | and =>
      rw [gate_and_eq, Formula.eval_and]
      change (DMFormula.and (nnfOfDeMorgan (args 0)) (nnfOfDeMorgan (args 1))).eval x = _
      simp [ih 0, ih 1]
    | or =>
      rw [gate_or_eq, Formula.eval_or]
      change (DMFormula.or (nnfOfDeMorgan (args 0)) (nnfOfDeMorgan (args 1))).eval x = _
      simp [ih 0, ih 1]

theorem leafSize_nnfOfDeMorgan {n : ℕ} (F : Formula signature n) :
    (nnfOfDeMorgan F).leafSize = F.leafSize := by
  induction F with
  | input i => simp [nnfOfDeMorgan]
  | gate op args ih =>
    cases op with
    | const c =>
      have heq : Formula.gate (Op.const c) args = Formula.const c :=
        congrArg (Formula.gate _) (funext fun j => j.elim0)
      rw [heq]; simp [nnfOfDeMorgan, Formula.const]
    | not =>
      rw [gate_not_eq, Formula.leafSize_not]
      change (nnfOfDeMorgan (args 0)).dual.leafSize = _
      rw [DMFormula.leafSize_dual, ih 0]
    | and =>
      rw [gate_and_eq, Formula.leafSize_and]
      change (DMFormula.and (nnfOfDeMorgan (args 0)) (nnfOfDeMorgan (args 1))).leafSize = _
      simp [ih 0, ih 1]
    | or =>
      rw [gate_or_eq, Formula.leafSize_or]
      change (DMFormula.or (nnfOfDeMorgan (args 0)) (nnfOfDeMorgan (args 1))).leafSize = _
      simp [ih 0, ih 1]

/-- Token-level negation corresponding to `DMFormula.dual`. -/
@[expose]
def negateNnfTok (t : NnfTok) : NnfTok :=
  if t.tag = 0 then ⟨1, t.varIdx⟩
  else if t.tag = 1 then ⟨0, t.varIdx⟩
  else if t.tag = 2 then ⟨3, 0⟩
  else if t.tag = 3 then ⟨2, 0⟩
  else if t.tag = 4 then ⟨5, 0⟩
  else ⟨4, 0⟩

/-- De Morgan negation of a Polish-prefix `NnfTok` list. -/
@[expose]
def negateNnfToks (toks : List NnfTok) : List NnfTok :=
  toks.map negateNnfTok

/-- Token serialization commutes with NNF negation (`DMFormula.dual` ↔ `negateNnfToks`). -/
theorem nnfToTokens_dual {n : ℕ} (F : DMFormula n) :
    nnfToTokens F.dual = negateNnfToks (nnfToTokens F) := by
  induction F with
  | const c => cases c <;> rfl
  | lit i p => cases p <;> rfl
  | and A B ihA ihB =>
    simp only [DMFormula.dual, nnfToTokens, negateNnfToks, List.map_cons, List.map_append,
      negateNnfTok] at ihA ihB ⊢
    rw [ihA, ihB]
    rfl
  | or A B ihA ihB =>
    simp only [DMFormula.dual, nnfToTokens, negateNnfToks, List.map_cons, List.map_append,
      negateNnfTok] at ihA ihB ⊢
    rw [ihA, ihB]
    rfl

/-- Stack step converting Polish-prefix `FormulaTok` list to `NnfTok` list (right-to-left). -/
@[expose]
def toNnfStep (stk : List (List NnfTok)) (tok : FormulaTok) : List (List NnfTok) :=
  if tok.tag = 0 then [⟨1, tok.varIdx⟩] :: stk
  else if tok.tag = 1 then [⟨2, 0⟩] :: stk
  else if tok.tag = 2 then [⟨3, 0⟩] :: stk
  else if tok.tag = 3 then
    match stk with
    | a :: rest => negateNnfToks a :: rest
    | [] => stk
  else if tok.tag = 4 then
    match stk with
    | a :: b :: rest => (⟨4, 0⟩ :: a ++ b) :: rest
    | _ => stk
  else
    match stk with
    | a :: b :: rest => (⟨5, 0⟩ :: a ++ b) :: rest
    | _ => stk

/-- Translate a Polish-prefix `FormulaTok` stream into `NnfTok` via a stack fold. -/
@[expose]
def formulaToksToNnf (toks : List FormulaTok) : List NnfTok :=
  (toks.reverse.foldl toNnfStep []).headD [⟨2, 0⟩]

private theorem foldl_toNnfStep_eq {n : ℕ} (F : Formula signature n) (stk : List (List NnfTok)) :
    (deMorganTokens F).reverse.foldl toNnfStep stk =
      nnfToTokens (nnfOfDeMorgan F) :: stk := by
  induction F generalizing stk with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | const c =>
      have heq : Formula.gate (Op.const c) args = Formula.const c :=
        congrArg (Formula.gate _) (funext fun j => j.elim0)
      rw [heq]
      cases c <;> rfl
    | not =>
      rw [gate_not_eq]
      change (⟨3, 0⟩ :: deMorganTokens (args 0)).reverse.foldl toNnfStep stk =
        nnfToTokens (nnfOfDeMorgan (args 0)).dual :: stk
      rw [List.reverse_cons, List.foldl_append, ih 0 stk, List.foldl_cons, List.foldl_nil]
      simp only [toNnfStep, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, nnfToTokens_dual]
    | and =>
      rw [gate_and_eq]
      change (⟨4, 0⟩ :: deMorganTokens (args 0) ++ deMorganTokens (args 1)).reverse.foldl
        toNnfStep stk =
        nnfToTokens (DMFormula.and (nnfOfDeMorgan (args 0))
          (nnfOfDeMorgan (args 1))) :: stk
      rw [List.cons_append, List.reverse_cons, List.reverse_append, List.foldl_append,
        List.foldl_append, ih 1 stk, ih 0 _, List.foldl_cons, List.foldl_nil]
      simp only [toNnfStep, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
        show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, nnfToTokens]
    | or =>
      rw [gate_or_eq]
      change (⟨5, 0⟩ :: deMorganTokens (args 0) ++ deMorganTokens (args 1)).reverse.foldl
        toNnfStep stk =
        nnfToTokens (DMFormula.or (nnfOfDeMorgan (args 0))
          (nnfOfDeMorgan (args 1))) :: stk
      rw [List.cons_append, List.reverse_cons, List.reverse_append, List.foldl_append,
        List.foldl_append, ih 1 stk, ih 0 _, List.foldl_cons, List.foldl_nil]
      simp only [toNnfStep, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
        show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide,
        ↓reduceIte, nnfToTokens]

theorem formulaToksToNnf_eq {n : ℕ} (F : Formula signature n) :
    formulaToksToNnf (deMorganTokens F) = nnfToTokens (nnfOfDeMorgan F) := by
  rw [formulaToksToNnf, foldl_toNnfStep_eq]; rfl

/-- Bottom-up constant simplification on Polish-prefix `NnfTok` lists. -/
@[expose]
def mkAndNnfToks (a b : List NnfTok) : List NnfTok :=
  if a = [⟨2, 0⟩] then [⟨2, 0⟩]
  else if a = [⟨3, 0⟩] then b
  else if b = [⟨2, 0⟩] then [⟨2, 0⟩]
  else if b = [⟨3, 0⟩] then a
  else ⟨4, 0⟩ :: a ++ b

/-- Constant-folding token-level NNF disjunction. -/
@[expose]
def mkOrNnfToks (a b : List NnfTok) : List NnfTok :=
  if a = [⟨3, 0⟩] then [⟨3, 0⟩]
  else if a = [⟨2, 0⟩] then b
  else if b = [⟨3, 0⟩] then [⟨3, 0⟩]
  else if b = [⟨2, 0⟩] then a
  else ⟨5, 0⟩ :: a ++ b

/-- Single reverse-Polish stack step for `simplifyNnfToks`. -/
@[expose]
def simplifyNnfStep (stk : List (List NnfTok)) (tok : NnfTok) : List (List NnfTok) :=
  if tok.tag = 4 then
    match stk with
    | a :: b :: rest => mkAndNnfToks a b :: rest
    | _ => stk
  else if tok.tag = 5 then
    match stk with
    | a :: b :: rest => mkOrNnfToks a b :: rest
    | _ => stk
  else [tok] :: stk

/-- Single-pass token-level constant-folding simplifier for `NnfTok` streams. -/
@[expose]
def simplifyNnfToks (toks : List NnfTok) : List NnfTok :=
  (toks.reverse.foldl simplifyNnfStep []).headD [⟨2, 0⟩]

private theorem mkAndNnfToks_eq {n : ℕ} (A B : DMFormula n) :
    mkAndNnfToks (nnfToTokens A) (nnfToTokens B) = nnfToTokens (nnfMkAnd A B) := by
  cases A <;> (try cases ‹Bool›) <;> cases B <;> (try cases ‹Bool›) <;>
    simp [mkAndNnfToks, nnfToTokens, nnfMkAnd]

private theorem mkOrNnfToks_eq {n : ℕ} (A B : DMFormula n) :
    mkOrNnfToks (nnfToTokens A) (nnfToTokens B) = nnfToTokens (nnfMkOr A B) := by
  cases A <;> (try cases ‹Bool›) <;> cases B <;> (try cases ‹Bool›) <;>
    simp [mkOrNnfToks, nnfToTokens, nnfMkOr]

private theorem foldl_simplifyNnfStep_eq {n : ℕ} (F : DMFormula n) (stk : List (List NnfTok)) :
    (nnfToTokens F).reverse.foldl simplifyNnfStep stk =
      nnfToTokens (nnfSimplify F) :: stk := by
  induction F generalizing stk with
  | const c => cases c <;> rfl
  | lit i p => cases p <;> rfl
  | and A B ihA ihB =>
    simp only [nnfToTokens, List.cons_append, List.reverse_cons, List.reverse_append,
      List.foldl_append, ihB, ihA, List.foldl_cons, List.foldl_nil, simplifyNnfStep, ↓reduceIte,
      nnfSimplify, mkAndNnfToks_eq]
  | or A B ihA ihB =>
    simp only [nnfToTokens, List.cons_append, List.reverse_cons, List.reverse_append,
      List.foldl_append, ihB, ihA, List.foldl_cons, List.foldl_nil, simplifyNnfStep,
      show (5 : ℕ) ≠ 4 by decide, ↓reduceIte, nnfSimplify, mkOrNnfToks_eq]

theorem simplifyNnfToks_eq {n : ℕ} (F : DMFormula n) :
    simplifyNnfToks (nnfToTokens F) = nnfToTokens (nnfSimplify F) := by
  rw [simplifyNnfToks, foldl_simplifyNnfStep_eq]; rfl

/-- Right-to-left stack evaluator for Polish-prefix `NnfTok` lists on a bit-list assignment. -/
@[expose]
def evalNnfStep (assign : List Bool) (stk : List Bool) (tok : NnfTok) : List Bool :=
  if tok.tag = 0 then (!(assign.getD tok.varIdx false)) :: stk
  else if tok.tag = 1 then assign.getD tok.varIdx false :: stk
  else if tok.tag = 2 then false :: stk
  else if tok.tag = 3 then true :: stk
  else if tok.tag = 4 then
    match stk with | a :: b :: rest => (a && b) :: rest | _ => stk
  else
    match stk with | a :: b :: rest => (a || b) :: rest | _ => stk

/-- Evaluate a Polish-prefix `NnfTok` stream under a raw bit-list assignment. -/
@[expose]
def evalNnfToks (assign : List Bool) (toks : List NnfTok) : Bool :=
  (toks.reverse.foldl (evalNnfStep assign) []).headD false

private theorem foldl_evalNnfStep_eq {n : ℕ} (F : DMFormula n) (x : BitString n)
    (assign : List Bool) (hassign : ∀ i : Fin n, assign.getD i.val false = x i)
    (stk : List Bool) :
    (nnfToTokens F).reverse.foldl (evalNnfStep assign) stk = F.eval x :: stk := by
  induction F generalizing stk with
  | const c => cases c <;> simp [nnfToTokens, evalNnfStep]
  | lit i p =>
    cases p
    · simp only [nnfToTokens, List.reverse_singleton, List.foldl_cons, List.foldl_nil,
        evalNnfStep, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hassign i, DMFormula.eval_lit]
      cases x i <;> rfl
    · simp only [nnfToTokens, List.reverse_singleton, List.foldl_cons, List.foldl_nil,
        evalNnfStep, ↓reduceIte, hassign i, DMFormula.eval_lit]
      cases x i <;> rfl
  | and A B ihA ihB =>
    simp only [nnfToTokens, List.cons_append, List.reverse_cons, List.reverse_append,
      List.foldl_append, ihB, ihA, List.foldl_cons, List.foldl_nil, evalNnfStep,
      show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
      show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, DMFormula.eval_and]
  | or A B ihA ihB =>
    simp only [nnfToTokens, List.cons_append, List.reverse_cons, List.reverse_append,
      List.foldl_append, ihB, ihA, List.foldl_cons, List.foldl_nil, evalNnfStep,
      show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide,
      show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceIte, DMFormula.eval_or]

theorem evalNnfToks_eq {n : ℕ} (F : DMFormula n) (x : BitString n)
    (assign : List Bool) (hassign : ∀ i : Fin n, assign.getD i.val false = x i) :
    evalNnfToks assign (nnfToTokens F) = F.eval x := by
  rw [evalNnfToks, foldl_evalNnfStep_eq F x assign hassign]; rfl

/-- Number of literal tokens in an `NnfTok` list. -/
@[expose]
def leafCountToks (toks : List NnfTok) : ℕ :=
  toks.countP fun t => decide (t.tag = 0) || decide (t.tag = 1)

theorem leafCountToks_nnfToTokens {n : ℕ} (F : DMFormula n) :
    leafCountToks (nnfToTokens F) = F.leafSize := by
  induction F with
  | const c => cases c <;> simp [leafCountToks, nnfToTokens]
  | lit i p => cases p <;> simp [leafCountToks, nnfToTokens]
  | and A B ihA ihB =>
    simp only [leafCountToks, nnfToTokens, List.cons_append, List.countP_cons, List.countP_append,
      DMFormula.leafSize_and, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
      decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ihA ihB ⊢
    omega
  | or A B ihA ihB =>
    simp only [leafCountToks, nnfToTokens, List.cons_append, List.countP_cons, List.countP_append,
      DMFormula.leafSize_or, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
      decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ihA ihB ⊢
    omega

theorem length_nnfToTokens_of_noConst {n : ℕ} {F : DMFormula n}
    (h : F.NoConst) : (nnfToTokens F).length + 1 = 2 * F.leafSize := by
  induction F with
  | const _ => exact h.elim
  | lit i p => cases p <;> simp [nnfToTokens]
  | and A B ihA ihB =>
    have hA := ihA h.1
    have hB := ihB h.2
    simp only [nnfToTokens, List.length_cons, List.length_append, DMFormula.leafSize_and]
    omega
  | or A B ihA ihB =>
    have hA := ihA h.1
    have hB := ihB h.2
    simp only [nnfToTokens, List.length_cons, List.length_append, DMFormula.leafSize_or]
    omega

/-- Distinct variables occurring in literal tokens of `toks`, in first-appearance order. -/
@[expose]
def varsOfNnfToks (toks : List NnfTok) : List ℕ :=
  ((toks.filter fun t => decide (t.tag = 0) || decide (t.tag = 1)).map (·.varIdx)).eraseDupsBy
    fun a b => decide (a = b)

theorem length_varsOfNnfToks_le (toks : List NnfTok) :
    (varsOfNnfToks toks).length ≤ leafCountToks toks := by
  unfold varsOfNnfToks leafCountToks
  refine (List.eraseDupsBy_sublist).length_le.trans ?_
  rw [List.length_map, List.countP_eq_length_filter]

theorem nodup_varsOfNnfToks (toks : List NnfTok) : (varsOfNnfToks toks).Nodup :=
  List.nodup_eraseDupsBy_eq _

theorem mem_varsOfNnfToks_iff {toks : List NnfTok} {v : ℕ} :
    v ∈ varsOfNnfToks toks ↔
      ∃ t ∈ toks, (t.tag = 0 ∨ t.tag = 1) ∧ t.varIdx = v := by
  simp only [varsOfNnfToks, List.mem_eraseDupsBy_eq, List.mem_map, List.mem_filter,
    Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨t, ⟨ht, htag⟩, hv⟩ => ⟨t, ht, htag, hv⟩,
    fun ⟨t, ht, htag, hv⟩ => ⟨t, ⟨ht, htag⟩, hv⟩⟩

theorem mem_varsOfNnfToks_of_nnfToTokens {n : ℕ} {F : DMFormula n} {v : ℕ}
    (hv : v ∈ varsOfNnfToks (nnfToTokens F)) : v < n := by
  rw [mem_varsOfNnfToks_iff] at hv
  obtain ⟨t, ht, htag, rfl⟩ := hv
  induction F with
  | const c =>
    cases c <;> simp only [nnfToTokens, List.mem_singleton] at ht <;> subst ht <;> simp at htag
  | lit i p =>
    cases p <;> simp only [nnfToTokens, List.mem_singleton] at ht <;> subst ht <;> exact i.isLt
  | and A B ihA ihB =>
    simp only [nnfToTokens, List.cons_append, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | hA | hB
    · simp at htag
    · exact ihA hA
    · exact ihB hB
  | or A B ihA ihB =>
    simp only [nnfToTokens, List.cons_append, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | hA | hB
    · simp at htag
    · exact ihA hA
    · exact ihB hB

/-- Substitute fixed variable assignments `(v, b) ∈ rho` into `toks` and simplify constants. -/
@[expose]
def substTok (rho : List (ℕ × Bool)) (t : NnfTok) : NnfTok :=
  if t.tag = 0 || t.tag = 1 then
    match rho.find? (fun p => decide (p.1 = t.varIdx)) with
    | some (_, b) => if (b == decide (t.tag = 1)) then ⟨3, 0⟩ else ⟨2, 0⟩
    | none => t
  else t

/-- Substitute partial assignment `rho` into `toks` and constant-fold. -/
@[expose]
def restrictNnfToks (rho : List (ℕ × Bool)) (toks : List NnfTok) : List NnfTok :=
  simplifyNnfToks (toks.map (substTok rho))

/-- Rename literal variables of `toks` via `v ↦ vars.idxOf v`. -/
@[expose]
def renameTok (vars : List ℕ) (t : NnfTok) : NnfTok :=
  if t.tag = 0 || t.tag = 1 then ⟨t.tag, vars.idxOf t.varIdx⟩ else t

/-- Rename variables of `toks` to local indices according to `vars`. -/
@[expose]
def renameNnfToks (vars : List ℕ) (toks : List NnfTok) : List NnfTok :=
  toks.map (renameTok vars)

/-- Un-rename local variable `j ↦ vars.getD j 0`. -/
@[expose]
def unrenameTok (vars : List ℕ) (t : NnfTok) : NnfTok :=
  if t.tag = 0 || t.tag = 1 then ⟨t.tag, vars.getD t.varIdx 0⟩ else t

/-- Map local variable indices in `toks` back to global indices via `vars`. -/
@[expose]
def unrenameNnfToks (vars : List ℕ) (toks : List NnfTok) : List NnfTok :=
  toks.map (unrenameTok vars)

/-- Restrict a `DMFormula n` by a `PartialAssignment (Fin n)` syntactically. -/
@[expose]
def nnfRestrict {n : ℕ} (ρ : PartialAssignment (Fin n)) : DMFormula n → DMFormula n
  | .const c => .const c
  | .lit i neg => match ρ i with | none => .lit i neg | some b => .const (b != neg)
  | .and F G => .and (nnfRestrict ρ F) (nnfRestrict ρ G)
  | .or F G => .or (nnfRestrict ρ F) (nnfRestrict ρ G)

theorem eval_nnfRestrict {n : ℕ} (ρ : PartialAssignment (Fin n)) (F : DMFormula n)
    (x : BitString n) : (nnfRestrict ρ F).eval x = F.eval (ρ.fill x) := by
  induction F with
  | const c => simp [nnfRestrict]
  | lit i neg =>
    simp only [nnfRestrict, DMFormula.eval_lit]
    cases h : ρ i with
    | none => simp [PartialAssignment.fill_of_eq_none h]
    | some b => simp [PartialAssignment.fill_of_eq_some h]
  | and A B ihA ihB => simp [nnfRestrict, ihA, ihB]
  | or A B ihA ihB => simp [nnfRestrict, ihA, ihB]

private theorem map_substTok_nnfToTokens {n : ℕ} (ρ : PartialAssignment (Fin n))
    (rho : List (ℕ × Bool))
    (hrho : ∀ i : Fin n, (rho.find? fun p => decide (p.1 = i.val)).map Prod.snd = ρ i)
    (F : DMFormula n) :
    (nnfToTokens F).map (substTok rho) = nnfToTokens (nnfRestrict ρ F) := by
  induction F with
  | const c => cases c <;> rfl
  | lit i neg =>
    have hi := hrho i
    cases hfind : rho.find? (fun p => decide (p.1 = i.val)) with
    | none =>
      rw [hfind] at hi
      cases neg <;> simp [nnfToTokens, substTok, hfind, nnfRestrict, ← hi]
    | some p =>
      rcases p with ⟨v, b⟩
      rw [hfind] at hi
      cases neg <;> cases b <;> simp [nnfToTokens, substTok, hfind, nnfRestrict, ← hi]
  | and A B ihA ihB =>
    simp only [nnfToTokens, List.map_cons, List.map_append, substTok, nnfRestrict] at ihA ihB ⊢
    rw [ihA, ihB]
    rfl
  | or A B ihA ihB =>
    simp only [nnfToTokens, List.map_cons, List.map_append, substTok, nnfRestrict] at ihA ihB ⊢
    rw [ihA, ihB]
    rfl

theorem restrictNnfToks_eq {n : ℕ} (ρ : PartialAssignment (Fin n))
    (rho : List (ℕ × Bool))
    (hrho : ∀ i : Fin n, (rho.find? fun p => decide (p.1 = i.val)).map Prod.snd = ρ i)
    (F : DMFormula n) :
    restrictNnfToks rho (nnfToTokens F) = nnfToTokens (nnfSimplify (nnfRestrict ρ F)) := by
  rw [restrictNnfToks, map_substTok_nnfToTokens ρ rho hrho F, simplifyNnfToks_eq]

/-- Rename variables of a `DMFormula n` along a map `σ : Fin n → Fin m`. -/
@[expose]
def nnfRename {n m : ℕ} (σ : Fin n → Fin m) : DMFormula n → DMFormula m
  | .const c => .const c
  | .lit i neg => .lit (σ i) neg
  | .and A B => .and (nnfRename σ A) (nnfRename σ B)
  | .or A B => .or (nnfRename σ A) (nnfRename σ B)

theorem eval_nnfRename {n m : ℕ} (σ : Fin n → Fin m) (F : DMFormula n) (x : BitString m) :
    (nnfRename σ F).eval x = F.eval (x ∘ σ) := by
  induction F with
  | const _ => simp [nnfRename]
  | lit _ _ => simp [nnfRename]
  | and _ _ ihA ihB => simp [nnfRename, ihA, ihB]
  | or _ _ ihA ihB => simp [nnfRename, ihA, ihB]

private theorem leafSize_nnfRename {n m : ℕ} (σ : Fin n → Fin m) (F : DMFormula n) :
    (nnfRename σ F).leafSize = F.leafSize := by
  induction F with
  | const _ => simp [nnfRename]
  | lit _ _ => simp [nnfRename]
  | and _ _ ihA ihB => simp [nnfRename, ihA, ihB]
  | or _ _ ihA ihB => simp [nnfRename, ihA, ihB]

/-- Truth table of an `NnfTok` list on `v` variables in `BitString.enumList v` order
(length `2 ^ v`). -/
@[expose]
def nnfTruthTable (v : ℕ) (toks : List NnfTok) : List Bool :=
  (BitString.enumList v).map fun a => evalNnfToks a toks

theorem length_nnfTruthTable (v : ℕ) (toks : List NnfTok) :
    (nnfTruthTable v toks).length = 2 ^ v := by
  simp [nnfTruthTable, BitString.length_enumList]

/-- Bitwise conjunction and disjunction of equal-length truth tables. -/
@[expose]
def ttAnd (a b : List Bool) : List Bool := List.zipWith (· && ·) a b

/-- Bitwise OR of two truth-table bit lists. -/
@[expose]
def ttOr (a b : List Bool) : List Bool := List.zipWith (· || ·) a b

private theorem ttAnd_nnfTruthTable {v : ℕ} (A B : DMFormula v) :
    ttAnd (nnfTruthTable v (nnfToTokens A)) (nnfTruthTable v (nnfToTokens B)) =
      nnfTruthTable v (nnfToTokens (A.and B)) := by
  simp only [ttAnd, nnfTruthTable, List.zipWith_map_left, List.zipWith_map_right]
  rw [List.zipWith_self]
  refine List.map_congr_left fun a _ => ?_
  let x : BitString v := fun i => a.getD i.val false
  rw [evalNnfToks_eq A x a (fun _ => rfl), evalNnfToks_eq B x a (fun _ => rfl),
    evalNnfToks_eq (A.and B) x a (fun _ => rfl), DMFormula.eval_and]

private theorem ttOr_nnfTruthTable {v : ℕ} (A B : DMFormula v) :
    ttOr (nnfTruthTable v (nnfToTokens A)) (nnfTruthTable v (nnfToTokens B)) =
      nnfTruthTable v (nnfToTokens (A.or B)) := by
  simp only [ttOr, nnfTruthTable, List.zipWith_map_left, List.zipWith_map_right]
  rw [List.zipWith_self]
  refine List.map_congr_left fun a _ => ?_
  let x : BitString v := fun i => a.getD i.val false
  rw [evalNnfToks_eq A x a (fun _ => rfl), evalNnfToks_eq B x a (fun _ => rfl),
    evalNnfToks_eq (A.or B) x a (fun _ => rfl), DMFormula.eval_or]

private theorem eval_eq_of_nnfTruthTable_eq {v : ℕ} {A B : DMFormula v}
    (h : nnfTruthTable v (nnfToTokens A) = nnfTruthTable v (nnfToTokens B)) :
    A.eval = B.eval := by
  funext x
  let a : List Bool := List.ofFn x
  have ha : a ∈ BitString.enumList v := BitString.mem_enumList.2 (List.length_ofFn)
  obtain ⟨idx, hidx, haeq⟩ := List.mem_iff_getElem.1 ha
  have hget := congrArg (fun l : List Bool => l[idx]?) h
  simp only [nnfTruthTable, List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some,
    Option.some.injEq, haeq] at hget
  have hassign : ∀ i : Fin v, a.getD i.val false = x i := fun i => by
    simp [a, List.getD_eq_getElem?_getD, i.isLt]
  rw [evalNnfToks_eq A x a hassign, evalNnfToks_eq B x a hassign] at hget
  exact hget

private theorem nnfTruthTable_eq_of_eval_eq {v : ℕ} {A B : DMFormula v}
    (h : A.eval = B.eval) :
    nnfTruthTable v (nnfToTokens A) = nnfTruthTable v (nnfToTokens B) := by
  simp only [nnfTruthTable]
  refine List.map_congr_left fun a _ => ?_
  let x : BitString v := fun i => a.getD i.val false
  rw [evalNnfToks_eq A x a (fun _ => rfl), evalNnfToks_eq B x a (fun _ => rfl), h]

/-- An entry of the small-subformula canonicalizer table: truth table, minimum leaf size,
and realizing constant/constant-free `NnfTok` list. -/
structure MinNnfEntry where
  /-- Truth table on `v` local variables in `BitString.enumList` order. -/
  tt : List Bool
  /-- Minimum leaf count achieving truth table `tt`. -/
  leafSz : ℕ
  /-- Canonical Polish-prefix `NnfTok` representation of leaf size `leafSz`. -/
  toks : List NnfTok
  deriving DecidableEq

instance : Inhabited MinNnfEntry := ⟨⟨[], 0, []⟩⟩

/-- Binary-tape encoding of `MinNnfEntry`: truth table, unary leaf size, and token stream. -/
enc_structure encMinNnfEntry : MinNnfEntry where
  tt : encBits,
  leafSz : encUnary,
  toks : encNnfToks

/-- One DP level `ℓ ≥ 2` of `buildMinNnfTable`: combine all pairs from sizes `ℓ₁ + ℓ₂ = ℓ`
(`1 ≤ ℓ₁ < ℓ`), filter out truth tables already present in `seen`, deduplicate by truth table,
and cap total table size at `cap`. -/
@[expose]
def minNnfLevelCandidates (seen : List MinNnfEntry) (ℓ : ℕ) : List MinNnfEntry :=
  (List.range ℓ).flatMap fun ℓ₁ =>
    if ℓ₁ = 0 then []
    else
      let ℓ₂ := ℓ - ℓ₁
      let lefts := seen.filter fun e => decide (e.leafSz = ℓ₁)
      let rights := seen.filter fun e => decide (e.leafSz = ℓ₂)
      lefts.flatMap fun e₁ =>
        rights.flatMap fun e₂ =>
          [⟨ttAnd e₁.tt e₂.tt, ℓ, ⟨4, 0⟩ :: e₁.toks ++ e₂.toks⟩,
           ⟨ttOr e₁.tt e₂.tt, ℓ, ⟨5, 0⟩ :: e₁.toks ++ e₂.toks⟩]

/-- One dynamic-programming level update of `buildMinNnfTable`. -/
@[expose]
def minNnfStep (cap : ℕ) (seen : List MinNnfEntry) (ℓ : ℕ) : List MinNnfEntry :=
  let fresh := (minNnfLevelCandidates seen ℓ).filter fun e =>
    !(seen.any fun s => decide (s.tt = e.tt))
  let dedup := fresh.eraseDupsBy fun a b => decide (a.tt = b.tt)
  (seen ++ dedup).take cap

/-- Precompute minimum-leaf `NnfTok` formulas on `v` variables up to leaf size `v`, capped at
`cap` entries (`v = 2 * k` in the main algorithm). -/
@[expose]
def buildMinNnfTable (v cap : ℕ) : List MinNnfEntry :=
  let base0 : List MinNnfEntry :=
    [⟨List.replicate (2 ^ v) false, 0, [⟨2, 0⟩]⟩,
     ⟨List.replicate (2 ^ v) true, 0, [⟨3, 0⟩]⟩]
  let base1 : List MinNnfEntry :=
    (List.range v).flatMap fun j =>
      [⟨nnfTruthTable v [⟨0, j⟩], 1, [⟨0, j⟩]⟩,
       ⟨nnfTruthTable v [⟨1, j⟩], 1, [⟨1, j⟩]⟩]
  let init := ((base0 ++ base1).eraseDupsBy fun a b => decide (a.tt = b.tt)).take cap
  ((List.range (v + 1)).drop 2).foldl (minNnfStep cap) init

/-- Look up the minimum-leaf canonical formula for `toks` (which mentions variables in `vars`,
length `≤ v`) in `table`, un-renaming back to original variables. Falls back to `toks` if absent. -/
@[expose]
def canonWithTable (v : ℕ) (table : List MinNnfEntry) (toks : List NnfTok) : List NnfTok :=
  let vs := varsOfNnfToks toks
  let loc := renameNnfToks vs toks
  let tt := nnfTruthTable v loc
  match table.find? fun e => decide (e.tt = tt) with
  | some e => unrenameNnfToks vs e.toks
  | none => toks

/-- Every entry produced by `buildMinNnfTable v cap` represents a genuine `DMFormula v` whose
truth table is `e.tt`, leaf size is `e.leafSz ≤ bound`, and form is `const` or `NoConst`. -/
private def ValidMinEntry (v bound : ℕ) (e : MinNnfEntry) : Prop :=
  ∃ G : DMFormula v, e.toks = nnfToTokens G ∧ e.tt = nnfTruthTable v (nnfToTokens G) ∧
    e.leafSz = G.leafSize ∧ G.leafSize ≤ bound ∧ ((∃ c, G = .const c) ∨ G.NoConst)

private theorem validMinEntry_mono {v b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) {e : MinNnfEntry}
    (h : ValidMinEntry v b₁ e) : ValidMinEntry v b₂ e := by
  obtain ⟨G, h1, h2, h3, h4, h5⟩ := h
  exact ⟨G, h1, h2, h3, h4.trans hb, h5⟩

/-- Encode a valid token of a `v`-variable NNF formula into `Fin (2 * v + 4)`. -/
private def nnfTokCode (v : ℕ) (t : NnfTok) : Fin (2 * v + 4) :=
  if h : t.tag = 0 ∧ t.varIdx < v then ⟨4 + 2 * t.varIdx, by omega⟩
  else if h1 : t.tag = 1 ∧ t.varIdx < v then ⟨4 + 2 * t.varIdx + 1, by omega⟩
  else if t.tag = 2 then ⟨0, by omega⟩
  else if t.tag = 3 then ⟨1, by omega⟩
  else if t.tag = 4 then ⟨2, by omega⟩
  else ⟨3, by omega⟩

private def decodeNnfTokCode (c : ℕ) : NnfTok :=
  if c = 0 then ⟨2, 0⟩
  else if c = 1 then ⟨3, 0⟩
  else if c = 2 then ⟨4, 0⟩
  else if c = 3 then ⟨5, 0⟩
  else ⟨(c - 4) % 2, (c - 4) / 2⟩

private theorem decodeNnfTokCode_nnfTokCode {v : ℕ} {t : NnfTok}
    (ht : (t.tag = 0 ∧ t.varIdx < v) ∨ (t.tag = 1 ∧ t.varIdx < v) ∨
      t = ⟨2, 0⟩ ∨ t = ⟨3, 0⟩ ∨ t = ⟨4, 0⟩ ∨ t = ⟨5, 0⟩) :
    decodeNnfTokCode (nnfTokCode v t).val = t := by
  have hge4 : ∀ c, 4 ≤ c → decodeNnfTokCode c = ⟨(c - 4) % 2, (c - 4) / 2⟩ := fun c hc => by
    unfold decodeNnfTokCode; split_ifs <;> first | omega | rfl
  rcases ht with ⟨h0, hv⟩ | ⟨h1, hv⟩ | rfl | rfl | rfl | rfl
  · cases t with | mk tag idx =>
    simp only at h0 hv; subst h0
    simp only [nnfTokCode, hv, and_self, ↓reduceDIte]
    rw [hge4 _ (by omega)]; simp only [NnfTok.mk.injEq]; omega
  · cases t with | mk tag idx =>
    simp only at h1 hv; subst h1
    simp only [nnfTokCode, hv, and_self, show (1 : ℕ) ≠ 0 by decide, false_and, ↓reduceDIte]
    rw [hge4 _ (by omega)]; simp only [NnfTok.mk.injEq]; omega
  all_goals simp [nnfTokCode, decodeNnfTokCode]

private theorem nnfTokCode_inj_on_valid {v : ℕ} {t₁ t₂ : NnfTok}
    (h₁ : (t₁.tag = 0 ∧ t₁.varIdx < v) ∨ (t₁.tag = 1 ∧ t₁.varIdx < v) ∨
      t₁ = ⟨2, 0⟩ ∨ t₁ = ⟨3, 0⟩ ∨ t₁ = ⟨4, 0⟩ ∨ t₁ = ⟨5, 0⟩)
    (h₂ : (t₂.tag = 0 ∧ t₂.varIdx < v) ∨ (t₂.tag = 1 ∧ t₂.varIdx < v) ∨
      t₂ = ⟨2, 0⟩ ∨ t₂ = ⟨3, 0⟩ ∨ t₂ = ⟨4, 0⟩ ∨ t₂ = ⟨5, 0⟩)
    (heq : nnfTokCode v t₁ = nnfTokCode v t₂) : t₁ = t₂ := by
  rw [← decodeNnfTokCode_nnfTokCode h₁, ← decodeNnfTokCode_nnfTokCode h₂, heq]

private theorem mem_nnfToTokens_valid {v : ℕ} (G : DMFormula v) {t : NnfTok}
    (ht : t ∈ nnfToTokens G) :
    (t.tag = 0 ∧ t.varIdx < v) ∨ (t.tag = 1 ∧ t.varIdx < v) ∨
      t = ⟨2, 0⟩ ∨ t = ⟨3, 0⟩ ∨ t = ⟨4, 0⟩ ∨ t = ⟨5, 0⟩ := by
  induction G with
  | const c =>
    cases c <;> simp only [nnfToTokens, List.mem_singleton] at ht <;> subst ht <;> simp
  | lit i p =>
    cases p <;> simp only [nnfToTokens, List.mem_singleton] at ht <;> subst ht
    · exact Or.inr (Or.inl ⟨rfl, i.isLt⟩)
    · exact Or.inl ⟨rfl, i.isLt⟩
  | and _ _ ihA ihB | or _ _ ihA ihB =>
    simp only [nnfToTokens, List.cons_append, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | hA | hB
    · simp
    · exact ihA hA
    · exact ihB hB

/-- Pigeonhole cardinality bound: any list of distinct truth tables realized by constant or
constant-free `DMFormula v` of leaf size `≤ L` has length at most `(2 * v + 5) ^ (2 * L + 1)`. -/
private theorem length_le_pow_of_nodup_valid {v L : ℕ} {l : List MinNnfEntry}
    (hnd : (l.map (·.tt)).Nodup) (hval : ∀ e ∈ l, ValidMinEntry v L e) :
    l.length ≤ (2 * v + 5) ^ (2 * L + 1) := by
  classical
  let T := Σ len : Fin (2 * L + 2), Fin len.val → Fin (2 * v + 4)
  have hcode : ∀ i : Fin l.length, ∃ G : DMFormula v,
      l[i.val].tt = nnfTruthTable v (nnfToTokens G) ∧ (nnfToTokens G).length < 2 * L + 2 := by
    intro i
    obtain ⟨G, _, htt, _, hL, hcf⟩ := hval l[i.val] (List.getElem_mem i.isLt)
    refine ⟨G, htt, ?_⟩
    rcases hcf with ⟨c, rfl⟩ | hcf
    · cases c <;> simp [nnfToTokens]
    · have := length_nnfToTokens_of_noConst hcf
      omega
  choose G hGtt hGlen using hcode
  let enc : Fin l.length → T := fun i =>
    ⟨⟨(nnfToTokens (G i)).length, hGlen i⟩, fun j => nnfTokCode v (nnfToTokens (G i))[j.val]⟩
  have hinj : Function.Injective enc := by
    intro i₁ i₂ heq
    have hlen : (nnfToTokens (G i₁)).length = (nnfToTokens (G i₂)).length :=
      congrArg (fun p : T => p.1.val) heq
    have htoks : nnfToTokens (G i₁) = nnfToTokens (G i₂) := by
      refine List.ext_getElem hlen fun j hj₁ hj₂ => ?_
      have hheq : HEq (enc i₁).2 (enc i₂).2 := (Sigma.mk.inj_iff.1 heq).2
      have hcode_eq : nnfTokCode v (nnfToTokens (G i₁))[j] =
          nnfTokCode v (nnfToTokens (G i₂))[j] := by
        have happly : ∀ {m₁ m₂ : ℕ} {f₁ : Fin m₁ → Fin (2 * v + 4)} {f₂ : Fin m₂ → Fin (2 * v + 4)},
            m₁ = m₂ → HEq f₁ f₂ → ∀ h₁ h₂, f₁ ⟨j, h₁⟩ = f₂ ⟨j, h₂⟩ := by
          rintro _ _ f₁ f₂ rfl h _ _
          cases eq_of_heq h
          rfl
        exact happly hlen hheq hj₁ hj₂
      exact nnfTokCode_inj_on_valid
        (mem_nnfToTokens_valid (G i₁) (List.getElem_mem hj₁))
        (mem_nnfToTokens_valid (G i₂) (List.getElem_mem hj₂)) hcode_eq
    have htt_eq : l[i₁.val].tt = l[i₂.val].tt := by rw [hGtt i₁, hGtt i₂, htoks]
    have hidx := List.nodup_iff_injective_getElem.1 hnd
      (a₁ := ⟨i₁.val, by simp⟩) (a₂ := ⟨i₂.val, by simp⟩) (by simpa using htt_eq)
    exact Fin.ext (congrArg (fun k : Fin (l.map (·.tt)).length => k.val) hidx)
  have hcard : l.length ≤ Fintype.card T := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective enc hinj
  have hcardT : Fintype.card T ≤ (2 * v + 5) ^ (2 * L + 1) := by
    dsimp only [T]
    rw [Fintype.card_sigma]
    have hpt : ∀ k : Fin (2 * L + 2),
        Fintype.card (Fin k.val → Fin (2 * v + 4)) = (2 * v + 4) ^ k.val := fun k => by
      simp [Fintype.card_fin]
    simp_rw [hpt]
    rw [Fin.sum_univ_eq_sum_range]
    have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (2 * v + 4) ^ k ≤ (2 * v + 5) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hle : (2 * v + 4) ^ (m + 1) ≤ (2 * v + 4) * (2 * v + 5) ^ m := by
          rw [pow_succ']
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) m)
        have hpow : (2 * v + 5) ^ (m + 1) = (2 * v + 4) * (2 * v + 5) ^ m + (2 * v + 5) ^ m := by
          rw [pow_succ']
          ring
        omega
    exact hgeom (2 * L + 1)
  exact hcard.trans hcardT

private theorem nodup_map_tt_minNnfStep {cap ℓ : ℕ} {seen : List MinNnfEntry}
    (hnd : (seen.map (·.tt)).Nodup) :
    ((minNnfStep cap seen ℓ).map (·.tt)).Nodup := by
  unfold minNnfStep
  refine ((List.take_sublist cap _).map _).nodup ?_
  rw [List.map_append, List.nodup_append]
  refine ⟨hnd, List.nodup_map_eraseDupsBy (fun e : MinNnfEntry => e.tt) _,
    fun tt htt₁ tt' htt₂ heq => ?_⟩
  subst heq
  rw [List.mem_map] at htt₂
  obtain ⟨e, he, rfl⟩ := htt₂
  have hf := (List.mem_filter.1 ((List.eraseDupsBy_sublist).subset he)).2
  rw [Bool.not_eq_true', List.any_eq_false] at hf
  rw [List.mem_map] at htt₁
  obtain ⟨s, hs, hstt⟩ := htt₁
  have := hf s hs
  simp [hstt] at this

private theorem validMinEntry_minNnfStep {v cap ℓ B : ℕ} (hℓB : ℓ ≤ B) {seen : List MinNnfEntry}
    (hseen : ∀ e ∈ seen, ValidMinEntry v B e) :
    ∀ e ∈ minNnfStep cap seen ℓ, ValidMinEntry v B e := by
  intro e he
  have hmem := List.mem_of_mem_take he
  rw [List.mem_append] at hmem
  rcases hmem with h1 | h2
  · exact hseen e h1
  · have h3 := List.mem_filter.1 ((List.eraseDupsBy_sublist).subset h2)
    rw [minNnfLevelCandidates, List.mem_flatMap] at h3
    obtain ⟨⟨ℓ₁, hℓ₁r, hcand⟩, _⟩ := h3
    have hlt : ℓ₁ < ℓ := List.mem_range.1 hℓ₁r
    split_ifs at hcand with h0
    · simp at hcand
    · rw [List.mem_flatMap] at hcand
      obtain ⟨e₁, he₁, hcand⟩ := hcand
      rw [List.mem_flatMap] at hcand
      obtain ⟨e₂, he₂, hcand⟩ := hcand
      have h1 := List.mem_filter.1 he₁
      have h2' := List.mem_filter.1 he₂
      obtain ⟨G₁, ht₁, htt₁, hl₁, _, hcf₁⟩ := hseen e₁ h1.1
      obtain ⟨G₂, ht₂, htt₂, hl₂, _, hcf₂⟩ := hseen e₂ h2'.1
      have hl₁_eq : G₁.leafSize = ℓ₁ := by
        have := of_decide_eq_true h1.2; omega
      have hl₂_eq : G₂.leafSize = ℓ - ℓ₁ := by
        have := of_decide_eq_true h2'.2; omega
      have hcf1' : G₁.NoConst := hcf₁.resolve_left fun ⟨c, hc⟩ => by
        subst hc; simp at hl₁_eq; omega
      have hcf2' : G₂.NoConst := hcf₂.resolve_left fun ⟨c, hc⟩ => by
        subst hc; simp at hl₂_eq; omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcand
      rcases hcand with rfl | rfl
      · refine ⟨G₁.and G₂, ?_, ?_, ?_, ?_, Or.inr ⟨hcf1', hcf2'⟩⟩
        · simp [nnfToTokens, ht₁, ht₂]
        · rw [htt₁, htt₂, ttAnd_nnfTruthTable]
        · simp only [DMFormula.leafSize_and]; omega
        · simp only [DMFormula.leafSize_and]; omega
      · refine ⟨G₁.or G₂, ?_, ?_, ?_, ?_, Or.inr ⟨hcf1', hcf2'⟩⟩
        · simp [nnfToTokens, ht₁, ht₂]
        · rw [htt₁, htt₂, ttOr_nnfTruthTable]
        · simp only [DMFormula.leafSize_or]; omega
        · simp only [DMFormula.leafSize_or]; omega

private theorem nnfTruthTable_const (v : ℕ) (c : Bool) :
    nnfTruthTable v (nnfToTokens (.const c : DMFormula v)) = List.replicate (2 ^ v) c := by
  unfold nnfTruthTable
  rw [← BitString.length_enumList v, List.map_eq_replicate_iff]
  intro a _
  cases c <;> rfl

private theorem validMinEntry_minNnfBase {v : ℕ} :
    let base0 : List MinNnfEntry :=
      [⟨List.replicate (2 ^ v) false, 0, [⟨2, 0⟩]⟩,
       ⟨List.replicate (2 ^ v) true, 0, [⟨3, 0⟩]⟩]
    let base1 : List MinNnfEntry :=
      (List.range v).flatMap fun j =>
        [⟨nnfTruthTable v [⟨0, j⟩], 1, [⟨0, j⟩]⟩,
         ⟨nnfTruthTable v [⟨1, j⟩], 1, [⟨1, j⟩]⟩]
    ∀ e ∈ base0 ++ base1, ValidMinEntry v 1 e := by
  intro base0 base1 e hmem
  rw [List.mem_append] at hmem
  rcases hmem with h0 | h1
  · simp only [base0, List.mem_cons, List.not_mem_nil, or_false] at h0
    rcases h0 with rfl | rfl
    · exact ⟨.const false, rfl, (nnfTruthTable_const v false).symm, by simp, by simp,
        Or.inl ⟨false, rfl⟩⟩
    · exact ⟨.const true, rfl, (nnfTruthTable_const v true).symm, by simp, by simp,
        Or.inl ⟨true, rfl⟩⟩
  · rw [List.mem_flatMap] at h1
    obtain ⟨j, hj, hmemj⟩ := h1
    have hjv : j < v := List.mem_range.1 hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemj
    rcases hmemj with rfl | rfl
    · exact ⟨.lit ⟨j, hjv⟩ true, rfl, rfl, by simp, by simp, Or.inr trivial⟩
    · exact ⟨.lit ⟨j, hjv⟩ false, rfl, rfl, by simp, by simp, Or.inr trivial⟩

private theorem foldl_minNnfStep_nodup {cap : ℕ} (ls : List ℕ) (acc : List MinNnfEntry)
    (hnd : (acc.map (·.tt)).Nodup) :
    ((ls.foldl (minNnfStep cap) acc).map (·.tt)).Nodup := by
  induction ls generalizing acc with
  | nil => exact hnd
  | cons _ _ ih => exact ih _ (nodup_map_tt_minNnfStep hnd)

private theorem foldl_minNnfStep_valid {v cap B : ℕ} (ls : List ℕ) (acc : List MinNnfEntry)
    (hls : ∀ ℓ ∈ ls, ℓ ≤ B) (hacc : ∀ e ∈ acc, ValidMinEntry v B e) :
    ∀ e ∈ ls.foldl (minNnfStep cap) acc, ValidMinEntry v B e := by
  induction ls generalizing acc with
  | nil => exact hacc
  | cons ℓ ls ih =>
    exact ih _ (fun x hx => hls x (List.mem_cons_of_mem _ hx))
      (validMinEntry_minNnfStep (hls ℓ (List.mem_cons_self ..)) hacc)

private theorem validMinEntry_buildMinNnfTable {v cap : ℕ} (hv : 1 ≤ v) :
    ∀ e ∈ buildMinNnfTable v cap, ValidMinEntry v v e := by
  refine foldl_minNnfStep_valid _ _ (fun ℓ hℓ => ?_) fun e he =>
    validMinEntry_mono hv (validMinEntry_minNnfBase e
      (List.eraseDupsBy_sublist.subset (List.mem_of_mem_take he)))
  have := List.mem_range.1 (List.mem_of_mem_drop hℓ)
  omega

/-- Completeness of `buildMinNnfTable v cap` whenever `cap ≥ (2 * v + 5) ^ (2 * v + 1)` and
`1 ≤ v`: every `G : DMFormula v` with `G.leafSize ≤ v` has a representative entry in the table
with the exact same truth table and `e.leafSz ≤ G.leafSize`. -/
private theorem exists_mem_buildMinNnfTable_le {v cap : ℕ} (hv : 1 ≤ v)
    (hcap : (2 * v + 5) ^ (2 * v + 1) ≤ cap) :
    ∀ (G : DMFormula v), G.leafSize ≤ v →
      ∃ e ∈ buildMinNnfTable v cap,
        e.tt = nnfTruthTable v (nnfToTokens G) ∧ e.leafSz ≤ G.leafSize := by
  let base0 : List MinNnfEntry :=
    [⟨List.replicate (2 ^ v) false, 0, [⟨2, 0⟩]⟩,
     ⟨List.replicate (2 ^ v) true, 0, [⟨3, 0⟩]⟩]
  let base1 : List MinNnfEntry :=
    (List.range v).flatMap fun j =>
      [⟨nnfTruthTable v [⟨0, j⟩], 1, [⟨0, j⟩]⟩,
       ⟨nnfTruthTable v [⟨1, j⟩], 1, [⟨1, j⟩]⟩]
  let rawInit := (base0 ++ base1).eraseDupsBy fun a b => decide (a.tt = b.tt)
  have hrawInit_nd : (rawInit.map (·.tt)).Nodup :=
    List.nodup_map_eraseDupsBy (fun e : MinNnfEntry => e.tt) (base0 ++ base1)
  have hrawInit_val1 : ∀ e ∈ rawInit, ValidMinEntry v 1 e := fun e he =>
    validMinEntry_minNnfBase e (List.eraseDupsBy_sublist.subset he)
  have hrawInit_len : rawInit.length ≤ cap :=
    (length_le_pow_of_nodup_valid hrawInit_nd fun e he =>
      validMinEntry_mono hv (hrawInit_val1 e he)).trans hcap
  let tab (L : ℕ) : List MinNnfEntry :=
    ((List.range (L + 1)).drop 2).foldl (minNnfStep cap) (rawInit.take cap)
  have htab_init : tab 1 = rawInit := by
    change [].foldl (minNnfStep cap) (rawInit.take cap) = rawInit
    exact List.take_of_length_le hrawInit_len
  have htab_props : ∀ L, 1 ≤ L → L ≤ v →
      ((tab L).map (·.tt)).Nodup ∧ (∀ e ∈ tab L, ValidMinEntry v L e) := fun L hL1 _ =>
    ⟨foldl_minNnfStep_nodup _ _ (by rwa [List.take_of_length_le hrawInit_len]),
      foldl_minNnfStep_valid _ _
        (fun ℓ hℓ => Nat.le_of_lt_succ (List.mem_range.1 (List.mem_of_mem_drop hℓ)))
        (by
          rw [List.take_of_length_le hrawInit_len]
          exact fun e he => validMinEntry_mono hL1 (hrawInit_val1 e he))⟩
  have htab_step_eq : ∀ L, 1 ≤ L → L < v →
      let fresh := (minNnfLevelCandidates (tab L) (L + 1)).filter fun e =>
        !((tab L).any fun s => decide (s.tt = e.tt))
      tab (L + 1) = tab L ++ (fresh.eraseDupsBy fun a b => decide (a.tt = b.tt)) := by
    intro L hL1 hLv fresh
    let dedup := fresh.eraseDupsBy fun a b => decide (a.tt = b.tt)
    have hsucc : tab (L + 1) = minNnfStep cap (tab L) (L + 1) := by
      dsimp only [tab]
      rw [List.range_succ, List.drop_append_of_le_length (by rw [List.length_range]; omega),
        List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsucc]
    have hprops := htab_props L hL1 hLv.le
    have hnd_full : ((tab L ++ dedup).map (·.tt)).Nodup := by
      have h := nodup_map_tt_minNnfStep (cap := (tab L ++ dedup).length) (ℓ := L + 1) hprops.1
      rwa [minNnfStep, List.take_length] at h
    have hval_full : ∀ e ∈ tab L ++ dedup, ValidMinEntry v v e := by
      have h := validMinEntry_minNnfStep (cap := (tab L ++ dedup).length) (ℓ := L + 1) (B := v)
        (by omega) (fun e he => validMinEntry_mono hLv.le (hprops.2 e he))
      rwa [minNnfStep, List.take_length] at h
    exact List.take_of_length_le ((length_le_pow_of_nodup_valid hnd_full hval_full).trans hcap)
  have htab_sub : ∀ {L₁ L₂ : ℕ}, 1 ≤ L₁ → L₁ ≤ L₂ → L₂ ≤ v → ∀ e ∈ tab L₁, e ∈ tab L₂ := by
    intro L₁ L₂ hL1 hle hL2
    induction L₂ with
    | zero => omega
    | succ L₂ ih =>
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact fun _ h => h
      · intro e he
        rw [htab_step_eq L₂ (by omega) (by omega)]
        exact List.mem_append_left _ (ih (by omega) (by omega) e he)
  have hcand_step : ∀ {L : ℕ} (hL1 : 1 ≤ L) (hLv : L < v) (cand : MinNnfEntry)
      (hcand : cand ∈ minNnfLevelCandidates (tab L) (L + 1)),
      ∃ e ∈ tab (L + 1), e.tt = cand.tt ∧ e.leafSz ≤ L + 1 := by
    intro L hL1 hLv cand hcand
    by_cases halready : (tab L).any fun s => decide (s.tt = cand.tt)
    · obtain ⟨s, hs, hstt⟩ := List.any_eq_true.1 halready
      obtain ⟨_, _, _, hGs, hGLs, _⟩ := (htab_props L hL1 hLv.le).2 s hs
      exact ⟨s, htab_sub hL1 (Nat.le_succ L) hLv s hs, of_decide_eq_true hstt, by omega⟩
    · have hfresh : cand ∈ (minNnfLevelCandidates (tab L) (L + 1)).filter fun e =>
          !((tab L).any fun s => decide (s.tt = e.tt)) :=
        List.mem_filter.2 ⟨hcand, by simp [halready]⟩
      obtain ⟨e, he, hre⟩ := List.exists_mem_eraseDupsBy
        (r := fun a b : MinNnfEntry => decide (a.tt = b.tt)) hfresh
      have he_tab : e ∈ tab (L + 1) := by
        rw [htab_step_eq L hL1 hLv]
        exact List.mem_append_right _ he
      obtain ⟨_, _, _, hGe, hGL, _⟩ := (htab_props (L + 1) (by omega) hLv).2 e he_tab
      exact ⟨e, he_tab, hre.elim (fun h => h ▸ rfl) (fun h => (of_decide_eq_true h).symm), by omega⟩
  have hcomplete : ∀ L, 1 ≤ L → L ≤ v → ∀ (G : DMFormula v), G.leafSize ≤ L →
      ∃ e ∈ tab L, e.tt = nnfTruthTable v (nnfToTokens G) ∧ e.leafSz ≤ G.leafSize := by
    intro L hL1 hLv
    induction L with
    | zero => omega
    | succ L ih =>
      intro G hGL
      have httG : nnfTruthTable v (nnfToTokens (nnfSimplify G)) =
          nnfTruthTable v (nnfToTokens G) :=
        nnfTruthTable_eq_of_eval_eq (funext (eval_nnfSimplify G))
      have hszG : (nnfSimplify G).leafSize ≤ G.leafSize := leafSize_nnfSimplify_le G
      suffices h : ∃ e ∈ tab (L + 1),
          e.tt = nnfTruthTable v (nnfToTokens (nnfSimplify G)) ∧
          e.leafSz ≤ (nnfSimplify G).leafSize by
        obtain ⟨e, he, htt, hsz⟩ := h
        exact ⟨e, he, htt.trans httG, hsz.trans hszG⟩
      rcases nnfSimplify_const_or_noConst G with ⟨c, hc⟩ | hcf
      · rw [hc]
        have hmem_raw : ⟨List.replicate (2 ^ v) c, 0, [⟨if c then 3 else 2, 0⟩]⟩ ∈
            base0 ++ base1 := by cases c <;> simp [base0]
        obtain ⟨e, he, hre⟩ := List.exists_mem_eraseDupsBy
          (r := fun a b : MinNnfEntry => decide (a.tt = b.tt)) hmem_raw
        have htt_e : e.tt = List.replicate (2 ^ v) c :=
          hre.elim (fun h => h ▸ rfl) (fun h => (of_decide_eq_true h).symm)
        have hsz0 : e.leafSz = 0 := by
          rcases List.mem_append.1 (List.eraseDupsBy_sublist.subset he) with hb0 | hb1
          · simp only [base0, List.mem_cons, List.not_mem_nil, or_false] at hb0
            rcases hb0 with rfl | rfl <;> rfl
          · obtain ⟨j, hj, hmemj⟩ := List.mem_flatMap.1 hb1
            have hlit_ne : ∀ neg : Bool,
                nnfTruthTable v (nnfToTokens (.lit ⟨j, List.mem_range.1 hj⟩ neg)) ≠
                  List.replicate (2 ^ v) c := fun neg heq => by
              have hev := eval_eq_of_nnfTruthTable_eq (heq.trans (nnfTruthTable_const v c).symm)
              have h0 := congrFun hev (fun _ => false)
              have h1 := congrFun hev (fun _ => true)
              cases neg <;> cases c <;> simp at h0 h1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemj
            rcases hmemj with rfl | rfl
            · exact absurd htt_e (hlit_ne true)
            · exact absurd htt_e (hlit_ne false)
        exact ⟨e, htab_sub le_rfl hL1 hLv e (htab_init ▸ he),
          htt_e.trans (nnfTruthTable_const v c).symm, by simp [hsz0]⟩
      · have hHL : (nnfSimplify G).leafSize ≤ L + 1 := hszG.trans hGL
        generalize nnfSimplify G = H at hcf hHL ⊢
        rcases Nat.eq_or_lt_of_le hHL with hHeq | hHlt
        · by_cases hL0 : L = 0
          · subst hL0
            cases H with
            | const _ => exact hcf.elim
            | and _ _ | or _ _ =>
              have := hcf.1.one_le_leafSize
              have := hcf.2.one_le_leafSize
              simp at hHeq
              omega
            | lit i neg =>
              have hmem_base : ⟨nnfTruthTable v (nnfToTokens (.lit i neg)), 1,
                  nnfToTokens (.lit i neg)⟩ ∈ base0 ++ base1 :=
                List.mem_append_right _ (List.mem_flatMap.2 ⟨i.val, List.mem_range.2 i.isLt,
                  by cases neg <;> simp [nnfToTokens]⟩)
              obtain ⟨e, he, hre⟩ := List.exists_mem_eraseDupsBy
                (r := fun a b : MinNnfEntry => decide (a.tt = b.tt)) hmem_base
              have htt_e : e.tt = nnfTruthTable v (nnfToTokens (.lit i neg)) :=
                hre.elim (fun h => h ▸ rfl) (fun h => (of_decide_eq_true h).symm)
              obtain ⟨_, _, _, hGe, hle1, _⟩ := hrawInit_val1 e he
              exact ⟨e, htab_init ▸ he, htt_e, by simp; omega⟩
          · have hL1' : 1 ≤ L := Nat.pos_of_ne_zero hL0
            have hbin : ∀ (isOr : Bool) (A B : DMFormula v),
                A.NoConst → B.NoConst → A.leafSize + B.leafSize = L + 1 →
                ∃ e ∈ tab (L + 1),
                  e.tt = nnfTruthTable v (nnfToTokens (if isOr then A.or B else A.and B)) ∧
                  e.leafSz ≤ (if isOr then A.or B else A.and B).leafSize := by
              intro isOr A B hAcf hBcf hsum
              have hA1 := hAcf.one_le_leafSize
              have hB1 := hBcf.one_le_leafSize
              obtain ⟨e₁, he₁, htt₁, hsz₁⟩ := ih hL1' (by omega) A (by omega)
              obtain ⟨e₂, he₂, htt₂, hsz₂⟩ := ih hL1' (by omega) B (by omega)
              obtain ⟨G₁, _, httG₁, hG₁sz, _, _⟩ := (htab_props L hL1' (by omega)).2 e₁ he₁
              obtain ⟨G₂, _, httG₂, hG₂sz, _, _⟩ := (htab_props L hL1' (by omega)).2 e₂ he₂
              have hAB_tt : nnfTruthTable v (nnfToTokens (if isOr then G₁.or G₂ else G₁.and G₂)) =
                  nnfTruthTable v (nnfToTokens (if isOr then A.or B else A.and B)) := by
                cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte]
                · rw [← ttAnd_nnfTruthTable, ← ttAnd_nnfTruthTable, ← httG₁, ← httG₂, htt₁, htt₂]
                · rw [← ttOr_nnfTruthTable, ← ttOr_nnfTruthTable, ← httG₁, ← httG₂, htt₁, htt₂]
              by_cases hstrict : e₁.leafSz + e₂.leafSz < L + 1
              · obtain ⟨e, he, htt, hsz⟩ := ih hL1' (by omega)
                  (if isOr then G₁.or G₂ else G₁.and G₂) (by cases isOr <;> simp <;> omega)
                exact ⟨e, htab_sub hL1' (Nat.le_succ L) hLv e he, htt.trans hAB_tt,
                  hsz.trans (by cases isOr <;> simp <;> omega)⟩
              · let cand : MinNnfEntry := if isOr then
                  ⟨ttOr e₁.tt e₂.tt, L + 1, ⟨5, 0⟩ :: e₁.toks ++ e₂.toks⟩
                else ⟨ttAnd e₁.tt e₂.tt, L + 1, ⟨4, 0⟩ :: e₁.toks ++ e₂.toks⟩
                have hcand : cand ∈ minNnfLevelCandidates (tab L) (L + 1) := by
                  rw [minNnfLevelCandidates, List.mem_flatMap]
                  refine ⟨e₁.leafSz, List.mem_range.2 (by omega), ?_⟩
                  rw [ite_eq_right (by omega)]
                  refine List.mem_flatMap.2 ⟨e₁, List.mem_filter.2 ⟨he₁, by simp⟩,
                    List.mem_flatMap.2 ⟨e₂, List.mem_filter.2 ⟨he₂, by simp; omega⟩,
                      by cases isOr <;> simp [cand]⟩⟩
                obtain ⟨e, he, htt, hsz⟩ := hcand_step hL1' (by omega) cand hcand
                refine ⟨e, he, htt.trans ?_, by cases isOr <;> simp <;> omega⟩
                cases isOr <;> simp only [cand, Bool.false_eq_true, ↓reduceIte]
                · rw [htt₁, htt₂, ttAnd_nnfTruthTable]
                · rw [htt₁, htt₂, ttOr_nnfTruthTable]
            cases H with
            | const _ => exact hcf.elim
            | lit _ _ =>
              simp at hHeq
              omega
            | and A B => exact hbin false A B hcf.1 hcf.2 (by simpa using hHeq)
            | or A B => exact hbin true A B hcf.1 hcf.2 (by simpa using hHeq)
        · have hL1' : 1 ≤ L := by
            have := hcf.one_le_leafSize
            omega
          obtain ⟨e, he, htt, hsz⟩ := ih hL1' (by omega) H (by omega)
          exact ⟨e, htab_sub hL1' (Nat.le_succ L) hLv e he, htt, hsz⟩
  exact hcomplete v hv le_rfl

/-- Lookup just the leaf size in `table` for `toks` (used during conditional expectations). -/
@[expose]
def canonLeafSize (v : ℕ) (table : List MinNnfEntry) (toks : List NnfTok) : ℕ :=
  let vs := varsOfNnfToks toks
  let loc := renameNnfToks vs toks
  let tt := nnfTruthTable v loc
  match table.find? fun e => decide (e.tt = tt) with
  | some e => e.leafSz
  | none => leafCountToks toks

private theorem nodup_map_tt_buildMinNnfTable (v cap : ℕ) :
    ((buildMinNnfTable v cap).map (·.tt)).Nodup :=
  foldl_minNnfStep_nodup _ _ (((List.take_sublist cap _).map _).nodup
    (List.nodup_map_eraseDupsBy (fun e : MinNnfEntry => e.tt) _))

private theorem find?_buildMinNnfTable_eq_some {v cap : ℕ} {e : MinNnfEntry} {tt : List Bool}
    (he_mem : e ∈ buildMinNnfTable v cap) (he_tt : e.tt = tt) :
    (buildMinNnfTable v cap).find? (fun e' => decide (e'.tt = tt)) = some e := by
  have hnd := nodup_map_tt_buildMinNnfTable v cap
  cases hf : (buildMinNnfTable v cap).find? (fun e' => decide (e'.tt = tt)) with
  | none => exact absurd (decide_eq_true he_tt) (by simpa using List.find?_eq_none.1 hf e he_mem)
  | some e' =>
    have he'_mem := List.mem_of_find?_eq_some hf
    have he'_tt : e'.tt = e.tt :=
      (of_decide_eq_true (List.find?_eq_some_iff_append.1 hf).1).trans he_tt.symm
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.1 he'_mem
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.1 he_mem
    have hidx := List.nodup_iff_injective_getElem.1 hnd
      (a₁ := ⟨i₁, by simp [hi₁]⟩) (a₂ := ⟨i₂, by simp [hi₂]⟩) (by simpa using he'_tt)
    have hi : i₁ = i₂ :=
      congrArg (fun k : Fin ((buildMinNnfTable v cap).map (·.tt)).length => k.val) hidx
    subst hi; rfl

private theorem nnfToTokens_rename_eq {n m : ℕ} (σ : Fin n → Fin m) (F : DMFormula n)
    (f : ℕ → ℕ) (hf : ∀ i : Fin n, nnfLeafCountVar i F ≠ 0 → f i.val = (σ i).val) :
    (nnfToTokens F).map (fun t => if t.tag = 0 || t.tag = 1 then ⟨t.tag, f t.varIdx⟩ else t) =
      nnfToTokens (nnfRename σ F) := by
  induction F with
  | const c => cases c <;> rfl
  | lit i p =>
    have hne : nnfLeafCountVar i (.lit i p) ≠ 0 := by simp [nnfLeafCountVar]
    have hi := hf i hne
    cases p <;> simp [nnfToTokens, nnfRename, hi]
  | and _ _ ihA ihB | or _ _ ihA ihB =>
    simp only [nnfToTokens, List.cons_append, List.map_cons, List.map_append, nnfRename]
    rw [ihA fun i hi => hf i (by simp only [nnfLeafCountVar]; omega),
      ihB fun i hi => hf i (by simp only [nnfLeafCountVar]; omega)]; rfl

theorem nnfLeafCountVar_eq_zero_of_not_mem_vars {n : ℕ} {F : DMFormula n} {i : Fin n}
    (hi : i.val ∉ varsOfNnfToks (nnfToTokens F)) : nnfLeafCountVar i F = 0 := by
  induction F with
  | const _ => rfl
  | lit j p =>
    simp only [nnfLeafCountVar]
    split_ifs with hji
    · subst hji
      exfalso
      apply hi
      rw [mem_varsOfNnfToks_iff]
      cases p
      · exact ⟨⟨1, j.val⟩, by simp [nnfToTokens], Or.inr rfl, rfl⟩
      · exact ⟨⟨0, j.val⟩, by simp [nnfToTokens], Or.inl rfl, rfl⟩
    · rfl
  | and A B ihA ihB =>
    simp only [nnfLeafCountVar]
    have hA : i.val ∉ varsOfNnfToks (nnfToTokens A) := fun h => hi (by
      rw [mem_varsOfNnfToks_iff] at h ⊢
      obtain ⟨t, ht, htag, hv⟩ := h
      exact ⟨t, by simp [nnfToTokens, ht], htag, hv⟩)
    have hB : i.val ∉ varsOfNnfToks (nnfToTokens B) := fun h => hi (by
      rw [mem_varsOfNnfToks_iff] at h ⊢
      obtain ⟨t, ht, htag, hv⟩ := h
      exact ⟨t, by simp [nnfToTokens, ht], htag, hv⟩)
    rw [ihA hA, ihB hB]
  | or A B ihA ihB =>
    simp only [nnfLeafCountVar]
    have hA : i.val ∉ varsOfNnfToks (nnfToTokens A) := fun h => hi (by
      rw [mem_varsOfNnfToks_iff] at h ⊢
      obtain ⟨t, ht, htag, hv⟩ := h
      exact ⟨t, by simp [nnfToTokens, ht], htag, hv⟩)
    have hB : i.val ∉ varsOfNnfToks (nnfToTokens B) := fun h => hi (by
      rw [mem_varsOfNnfToks_iff] at h ⊢
      obtain ⟨t, ht, htag, hv⟩ := h
      exact ⟨t, by simp [nnfToTokens, ht], htag, hv⟩)
    rw [ihA hA, ihB hB]

/-- Local transparent conversion `DMFormula n → Formula signature n`. -/
private def nnfToDeMorgan {n : ℕ} : DMFormula n → Formula signature n
  | .const c => Formula.const c
  | .lit i false => Formula.input i
  | .lit i true => (Formula.input i).not
  | .and A B => (nnfToDeMorgan A).and (nnfToDeMorgan B)
  | .or A B => (nnfToDeMorgan A).or (nnfToDeMorgan B)

private theorem eval_nnfToDeMorgan {n : ℕ} (F : DMFormula n) (x : BitString n) :
    (nnfToDeMorgan F).eval interpretation x = F.eval x := by
  induction F with
  | const c => simp [nnfToDeMorgan]
  | lit i p => cases p <;> simp [nnfToDeMorgan]
  | and A B ihA ihB => simp [nnfToDeMorgan, ihA, ihB]
  | or A B ihA ihB => simp [nnfToDeMorgan, ihA, ihB]

private theorem leafSize_nnfToDeMorgan {n : ℕ} (F : DMFormula n) :
    (nnfToDeMorgan F).leafSize = F.leafSize := by
  induction F with
  | const c => simp [nnfToDeMorgan]
  | lit i p => cases p <;> simp [nnfToDeMorgan]
  | and A B ihA ihB => simp [nnfToDeMorgan, ihA, ihB]
  | or A B ihA ihB => simp [nnfToDeMorgan, ihA, ihB]

private theorem formulaSize_eval_le_dm {n : ℕ} (F : DMFormula n) :
    Boolean.formulaSize F.eval ≤ F.leafSize := by
  rw [← leafSize_nnfToDeMorgan F]
  exact formulaSize_le fun x => eval_nnfToDeMorgan F x

private theorem leafSizeIn_nnfToDeMorgan_eq_sum {n : ℕ} (S : Finset (Fin n)) (F : DMFormula n) :
    (nnfToDeMorgan F).leafSizeIn S = ∑ i ∈ S, nnfLeafCountVar i F := by
  induction F with
  | const c => simp [nnfToDeMorgan, nnfLeafCountVar]
  | lit j p =>
    have h1 : (nnfToDeMorgan (DMFormula.lit j p)).leafSizeIn S = if j ∈ S then 1 else 0 := by
      cases p <;> simp [nnfToDeMorgan]
    rw [h1]
    simp only [nnfLeafCountVar]
    rw [Finset.sum_ite_eq S j]
  | and A B ihA ihB =>
    simp only [nnfToDeMorgan, Formula.leafSizeIn_and, ihA, ihB, nnfLeafCountVar,
      Finset.sum_add_distrib]
  | or A B ihA ihB =>
    simp only [nnfToDeMorgan, Formula.leafSizeIn_or, ihA, ihB, nnfLeafCountVar,
      Finset.sum_add_distrib]

private theorem nnfLeafCountVar_eq_zero_of_leafSizeIn_eq {n : ℕ} {S : Finset (Fin n)}
    {F : DMFormula n} (h : (nnfToDeMorgan F).leafSizeIn S = F.leafSize)
    {i : Fin n} (hi : i ∉ S) : nnfLeafCountVar i F = 0 := by
  rw [leafSizeIn_nnfToDeMorgan_eq_sum, ← sum_nnfLeafCountVar F] at h
  have hcompl : ∑ j ∈ Sᶜ, nnfLeafCountVar j F = 0 := by
    have hadd := Finset.sum_add_sum_compl S (fun j => nnfLeafCountVar j F)
    omega
  exact Finset.sum_eq_zero_iff.1 hcompl i (Finset.mem_compl.2 hi)

theorem dependsOn_nnf_of_leafCount_zero {n : ℕ} {S : Finset (Fin n)} {F : DMFormula n}
    (h : ∀ i : Fin n, i ∉ S → nnfLeafCountVar i F = 0) : DependsOn F.eval S := by
  intro x y hxy
  induction F with
  | const _ => simp
  | lit j p =>
    simp only [DMFormula.eval_lit]
    by_cases hj : j ∈ S
    · rw [hxy j hj]
    · have := h j hj; simp [nnfLeafCountVar] at this
  | and A B ihA ihB =>
    simp only [DMFormula.eval_and]
    rw [ihA (fun i hi => by have := h i hi; simp only [nnfLeafCountVar] at this; omega),
      ihB (fun i hi => by have := h i hi; simp only [nnfLeafCountVar] at this; omega)]
  | or A B ihA ihB =>
    simp only [DMFormula.eval_or]
    rw [ihA (fun i hi => by have := h i hi; simp only [nnfLeafCountVar] at this; omega),
      ihB (fun i hi => by have := h i hi; simp only [nnfLeafCountVar] at this; omega)]

/-- **Exact small-subformula canonicalization theorem**: for `1 ≤ v`,
`(2 * v + 5) ^ (2 * v + 1) ≤ cap`, and any `G : DMFormula n` with `G.leafSize ≤ v`,
looking up `nnfToTokens G` in `buildMinNnfTable v cap` returns a constant or constant-free
`DMFormula n` computing `G.eval` with **exact** minimum leaf size `Boolean.formulaSize G.eval`,
mentioning only variables already in `varsOfNnfToks (nnfToTokens G)`. -/
theorem canonWithTable_spec {n v cap : ℕ} (hv : 1 ≤ v)
    (hcap : (2 * v + 5) ^ (2 * v + 1) ≤ cap) (G : DMFormula n) (hGv : G.leafSize ≤ v) :
    ∃ H : DMFormula n,
      canonWithTable v (buildMinNnfTable v cap) (nnfToTokens G) = nnfToTokens H ∧
      canonLeafSize v (buildMinNnfTable v cap) (nnfToTokens G) = Boolean.formulaSize G.eval ∧
      H.eval = G.eval ∧
      H.leafSize = Boolean.formulaSize G.eval ∧
      ((∃ c, H = .const c) ∨ H.NoConst) ∧
      ∀ i : Fin n, nnfLeafCountVar i H ≠ 0 → i.val ∈ varsOfNnfToks (nnfToTokens G) := by
  set vs := varsOfNnfToks (nnfToTokens G) with hvs_def
  have hvs_len : vs.length ≤ v :=
    ((length_varsOfNnfToks_le (nnfToTokens G)).trans_eq (leafCountToks_nnfToTokens G)).trans hGv
  let locMap : Fin n → Fin v := fun i =>
    if h : vs.idxOf i.val < v then ⟨vs.idxOf i.val, h⟩ else ⟨0, hv⟩
  have hlocMap_mem : ∀ i : Fin n, i.val ∈ vs → (locMap i).val = vs.idxOf i.val := fun i hi => by
    have hlt : vs.idxOf i.val < v := (List.idxOf_lt_length_of_mem hi).trans_le hvs_len
    simp [locMap, hlt]
  let Gloc : DMFormula v := nnfRename locMap G
  have hGloc_toks : renameNnfToks vs (nnfToTokens G) = nnfToTokens Gloc :=
    nnfToTokens_rename_eq locMap G (fun idx => vs.idxOf idx) fun i hi =>
      (hlocMap_mem i (by_contra fun hnot => hi (nnfLeafCountVar_eq_zero_of_not_mem_vars hnot))).symm
  by_cases hvs_emp : vs = []
  · have hdep : DependsOn G.eval (∅ : Finset (Fin n)) :=
      dependsOn_nnf_of_leafCount_zero fun i _ =>
        nnfLeafCountVar_eq_zero_of_not_mem_vars (by rw [← hvs_def, hvs_emp]; simp)
    have hconst : ∃ c : Bool, ∀ x : BitString n, G.eval x = c := by
      by_cases hn0 : n = 0
      · subst hn0
        exact ⟨G.eval Fin.elim0, fun x => congrArg G.eval (funext fun i => i.elim0)⟩
      · exact ⟨G.eval (fun _ => false), fun x => hdep fun i hi => by simp at hi⟩
    obtain ⟨c, hc⟩ := hconst
    have hfs0 : Boolean.formulaSize G.eval = 0 := by
      rw [show G.eval = fun _ => c from funext hc, formulaSize_const]
    have hGloc_tt : nnfTruthTable v (nnfToTokens Gloc) =
        nnfTruthTable v (nnfToTokens (.const c : DMFormula v)) :=
      nnfTruthTable_eq_of_eval_eq (funext fun y => by simp [Gloc, eval_nnfRename, hc])
    obtain ⟨e, he_mem, he_tt, he_sz⟩ := exists_mem_buildMinNnfTable_le hv hcap
      (.const c : DMFormula v) (by simp)
    obtain ⟨Ge, hGe_tok, hGe_tt, hGe_sz, _, hGe_cf⟩ := validMinEntry_buildMinNnfTable hv e he_mem
    have hGe_const : Ge = .const c := by
      rcases hGe_cf with ⟨d, rfl⟩ | hcf
      · exact congrArg DMFormula.const (congrFun (eval_eq_of_nnfTruthTable_eq
          (hGe_tt.symm.trans he_tt)) (fun _ => false))
      · have := hcf.one_le_leafSize
        simp at he_sz
        omega
    have hfind := find?_buildMinNnfTable_eq_some he_mem (he_tt.trans hGloc_tt.symm)
    refine ⟨.const c, ?_, ?_, funext fun x => by simp [hc x], by simp [hfs0], Or.inl ⟨c, rfl⟩,
      fun i hi => by simp [nnfLeafCountVar] at hi⟩
    · simp only [canonWithTable, ← hvs_def, hGloc_toks, hfind, hGe_tok, hGe_const]
      cases c <;> rfl
    · simp only [canonLeafSize, ← hvs_def, hGloc_toks, hfind, hfs0]
      simp at he_sz
      omega
  · obtain ⟨v0, vs', hvs_cons⟩ := List.exists_cons_of_ne_nil hvs_emp
    have hv0_lt : v0 < n := mem_varsOfNnfToks_of_nnfToTokens (by rw [← hvs_def, hvs_cons]; simp)
    let globMap : Fin v → Fin n := fun j =>
      if h : j.val < vs.length then
        ⟨vs[j.val], mem_varsOfNnfToks_of_nnfToTokens (List.getElem_mem h)⟩
      else ⟨v0, hv0_lt⟩
    have hglob_loc : ∀ i : Fin n, i.val ∈ vs → globMap (locMap i) = i := fun i hi => by
      have hidx_lt : vs.idxOf i.val < vs.length := List.idxOf_lt_length_of_mem hi
      have hloc : (locMap i).val = vs.idxOf i.val := hlocMap_mem i hi
      ext
      simp only [globMap, hloc, hidx_lt, ↓reduceDIte, List.getElem_idxOf]
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val ∈ vs
    have hG_dep : DependsOn G.eval S := dependsOn_nnf_of_leafCount_zero fun i hi =>
      nnfLeafCountVar_eq_zero_of_not_mem_vars (by simpa [S, ← hvs_def] using hi)
    have hpull : ∀ (F : DMFormula v), F.eval = Gloc.eval → (nnfRename globMap F).eval = G.eval := by
      intro F hF
      funext x
      simp only [eval_nnfRename, hF, Gloc]
      exact hG_dep fun i hi => by
        simp only [Function.comp_apply, hglob_loc i (by simpa [S] using hi)]
    obtain ⟨Fmin, hFmin_comp, hFmin_sz⟩ := exists_computes_leafSize_eq G.eval
    let Mloc : DMFormula v := nnfRename locMap (nnfOfDeMorgan Fmin)
    have hMloc_sz : Mloc.leafSize = Boolean.formulaSize G.eval := by
      rw [leafSize_nnfRename, leafSize_nnfOfDeMorgan, hFmin_sz]
    have hMloc_ev : Mloc.eval = Gloc.eval := funext fun y => by
      simp only [Mloc, Gloc, eval_nnfRename, eval_nnfOfDeMorgan]
      exact hFmin_comp (y ∘ locMap)
    obtain ⟨e, he_mem, he_tt, he_sz⟩ := exists_mem_buildMinNnfTable_le hv hcap Mloc
      (hMloc_sz.le.trans ((formulaSize_eval_le_dm G).trans hGv))
    have he_tt_Gloc : e.tt = nnfTruthTable v (nnfToTokens Gloc) :=
      he_tt.trans (nnfTruthTable_eq_of_eval_eq hMloc_ev)
    obtain ⟨Ge, hGe_tok, hGe_tt, hGe_sz, _, hGe_cf⟩ := validMinEntry_buildMinNnfTable hv e he_mem
    have hGe_ev_Gloc : Ge.eval = Gloc.eval :=
      eval_eq_of_nnfTruthTable_eq (hGe_tt.symm.trans he_tt_Gloc)
    let H : DMFormula n := nnfRename globMap Ge
    have hH_ev : H.eval = G.eval := hpull Ge hGe_ev_Gloc
    have hfs_le_H : Boolean.formulaSize G.eval ≤ H.leafSize :=
      hH_ev ▸ formulaSize_eval_le_dm H
    have hH_sz_Ge : H.leafSize = Ge.leafSize := leafSize_nnfRename globMap Ge
    have hGe_sz_eq : Ge.leafSize = Boolean.formulaSize G.eval := by omega
    let Sloc : Finset (Fin v) := Finset.univ.filter fun j : Fin v => j.val < vs.length
    have hGloc_dep : DependsOn Gloc.eval Sloc := fun y₁ y₂ hy => by
      simp only [Gloc, eval_nnfRename]
      exact hG_dep fun i hi => by
        have himem : i.val ∈ vs := by simpa [S] using hi
        have hlt : (locMap i).val < vs.length := by
          rw [hlocMap_mem i himem]
          exact List.idxOf_lt_length_of_mem himem
        exact hy (locMap i) (by simp [Sloc, hlt])
    have hGe_min : Ge.leafSize = Boolean.formulaSize Gloc.eval := by
      refine le_antisymm ?_ (hGe_ev_Gloc ▸ formulaSize_eval_le_dm Ge)
      rw [hGe_sz_eq]
      obtain ⟨F1, hF1c, hF1sz⟩ := exists_computes_leafSize_eq Gloc.eval
      let K : DMFormula n := nnfRename globMap (nnfOfDeMorgan F1)
      have hKc : K.eval = G.eval :=
        hpull (nnfOfDeMorgan F1) (funext fun y => (eval_nnfOfDeMorgan F1 y).trans (hF1c y))
      have hKsz : K.leafSize = Boolean.formulaSize Gloc.eval := by
        rw [leafSize_nnfRename, leafSize_nnfOfDeMorgan, hF1sz]
      exact hKsz ▸ hKc ▸ formulaSize_eval_le_dm K
    have hGe_inSloc : (nnfToDeMorgan Ge).leafSizeIn Sloc = Ge.leafSize := by
      have h := leafSizeIn_eq_leafSize_of_dependsOn hGloc_dep (F := nnfToDeMorgan Ge)
        (fun y => (eval_nnfToDeMorgan Ge y).trans (congrFun hGe_ev_Gloc y))
        ((leafSize_nnfToDeMorgan Ge).trans hGe_min)
      rwa [leafSize_nnfToDeMorgan] at h
    have hGe_vars_lt : ∀ j : Fin v, nnfLeafCountVar j Ge ≠ 0 → j.val < vs.length := fun j hj =>
      by_contra fun hnot =>
        hj (nnfLeafCountVar_eq_zero_of_leafSizeIn_eq hGe_inSloc (by simp [Sloc, hnot]))
    have hunren : unrenameNnfToks vs e.toks = nnfToTokens H := by
      rw [hGe_tok]
      refine nnfToTokens_rename_eq globMap Ge (fun idx => vs.getD idx 0) fun j hj => ?_
      simp [globMap, hGe_vars_lt j hj, List.getD_eq_getElem?_getD]
    have hfind := find?_buildMinNnfTable_eq_some he_mem he_tt_Gloc
    have hH_cf : (∃ c, H = .const c) ∨ H.NoConst :=
      hGe_cf.imp (fun ⟨c, hc⟩ => ⟨c, by simp [H, hc, nnfRename]⟩) fun hcf => by
        have hren : ∀ (F : DMFormula v), F.NoConst → (nnfRename globMap F).NoConst := by
          intro F hF
          induction F with
          | const _ => exact hF.elim
          | lit _ _ => trivial
          | and _ _ ihA ihB | or _ _ ihA ihB => exact ⟨ihA hF.1, ihB hF.2⟩
        exact hren Ge hcf
    have hH_vars : ∀ i : Fin n, nnfLeafCountVar i H ≠ 0 → i.val ∈ vs := fun i hi => by
      have haux : ∀ (F : DMFormula v),
          (∀ j : Fin v, nnfLeafCountVar j F ≠ 0 → j.val < vs.length) →
          nnfLeafCountVar i (nnfRename globMap F) ≠ 0 → i.val ∈ vs := by
        intro F
        induction F with
        | const _ => intro _ h0; exact absurd h0 (by simp [nnfRename, nnfLeafCountVar])
        | lit j _ =>
          intro hlt hne
          have hgi : globMap j = i := by simpa [nnfRename, nnfLeafCountVar] using hne
          rw [← hgi]
          simp [globMap, hlt j (by simp [nnfLeafCountVar])]
        | and A B ihA ihB | or A B ihA ihB =>
          intro hlt hne
          simp only [nnfRename, nnfLeafCountVar] at hne
          by_cases hA : nnfLeafCountVar i (nnfRename globMap A) ≠ 0
          · exact ihA (fun j hj => hlt j (by simp only [nnfLeafCountVar]; omega)) hA
          · exact ihB (fun j hj => hlt j (by simp only [nnfLeafCountVar]; omega)) (by omega)
      exact haux Ge hGe_vars_lt hi
    refine ⟨H, ?_, ?_, hH_ev, by omega, hH_cf, hH_vars⟩
    · simpa only [canonWithTable, ← hvs_def, hGloc_toks, hfind] using hunren
    · simp only [canonLeafSize, ← hvs_def, hGloc_toks, hfind, hGe_sz, hGe_sz_eq]

/-- Block-size parameter `k = Θ(log n / log log n)` ensuring `2 ^ (2 k) ≤ n + 4`,
`3 ^ (2 k) ≤ n + 16`, and `(4 k + 5) ^ (4 k + 1) ≤ n + 64` for large `n`. -/
@[expose]
def talK (n : ℕ) : ℕ :=
  max 1 (Nat.log 2 (n + 4) / (32 * (Nat.log 2 (Nat.log 2 (n + 4) + 2) + 1)))

/-- Per-round restriction exponent `a = max 1 (3 * log₂ k / 8)`, giving `p_step = 2 ^ (-a)`. -/
@[expose]
def talA (n : ℕ) : ℕ :=
  max 1 (3 * Nat.log 2 (talK n) / 8)

/-- Final surviving-variable target `m = (Nat.nthRoot q n) ^ 2 ≈ n ^ (2 / q)`. -/
@[expose]
def talM (q n : ℕ) : ℕ :=
  (Nat.nthRoot q n) ^ 2

/-- Shrinkage stop threshold `n_stop = 200 * m * k ^ 5`. -/
@[expose]
def talStop (q n : ℕ) : ℕ :=
  200 * talM q n * (talK n) ^ 5

/-- Computable Boolean check for the subcubic leaf-size bound
`x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16)`. -/
@[expose]
def talGuardBool (q : ℕ) (x : Σ n, Formula signature n) : Bool :=
  decide ((leafCountToks (formulaToksToNnf (deMorganTokens x.2))) ^ q ≤ x.1 ^ (3 * q - 16))

theorem talGuardBool_eq_leafSize (q : ℕ) (x : Σ n, Formula signature n) :
    talGuardBool q x = true ↔ x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16) := by
  unfold talGuardBool
  rw [formulaToksToNnf_eq, leafCountToks_nnfToTokens, leafSize_nnfOfDeMorgan, decide_eq_true_eq]

theorem two_mul_talK_le_log (n : ℕ) :
    2 * talK n ≤ Nat.log 2 (n + 4) := by
  unfold talK
  set ℓ := Nat.log 2 (n + 4)
  have hℓ2 : 2 ≤ ℓ := by
    have : 2 ^ 2 ≤ n + 4 := by omega
    exact Nat.le_log_of_pow_le (by decide) this
  set d := 32 * (Nat.log 2 (ℓ + 2) + 1)
  have hd : 32 ≤ d := by dsimp [d]; omega
  rcases le_total 1 (ℓ / d) with h | h
  · rw [max_eq_right h]
    have hdiv : ℓ / d ≤ ℓ / 32 := Nat.div_le_div_left hd (by omega)
    omega
  · rw [max_eq_left h]; omega

theorem two_pow_two_mul_talK_le (n : ℕ) :
    2 ^ (2 * talK n) ≤ n + 4 :=
  (Nat.pow_le_pow_right (by decide) (two_mul_talK_le_log n)).trans
    (Nat.pow_log_le_self 2 (by omega))

private theorem four_mul_talK_le_log16 (n : ℕ) :
    4 * talK n ≤ Nat.log 2 (n + 16) := by
  unfold talK
  set ℓ := Nat.log 2 (n + 4)
  have hℓ16 : 4 ≤ Nat.log 2 (n + 16) :=
    Nat.le_log_of_pow_le (by decide) (show 2 ^ 4 ≤ n + 16 by omega)
  have hℓ_le : ℓ ≤ Nat.log 2 (n + 16) := Nat.log_mono_right (by omega)
  set d := 32 * (Nat.log 2 (ℓ + 2) + 1)
  have hd : 32 ≤ d := by dsimp [d]; omega
  rcases le_total 1 (ℓ / d) with h | h
  · rw [max_eq_right h]
    have hdiv : ℓ / d ≤ ℓ / 32 := Nat.div_le_div_left hd (by omega)
    omega
  · rw [max_eq_left h]; omega

theorem three_pow_two_mul_talK_le (n : ℕ) :
    3 ^ (2 * talK n) ≤ n + 16 := by
  calc 3 ^ (2 * talK n) ≤ 4 ^ (2 * talK n) := Nat.pow_le_pow_left (by decide) _
    _ = (2 ^ 2) ^ (2 * talK n) := by norm_num
    _ = 2 ^ (4 * talK n) := by rw [← pow_mul, show 2 * (2 * talK n) = 4 * talK n by ring]
    _ ≤ 2 ^ Nat.log 2 (n + 16) := Nat.pow_le_pow_right (by decide) (four_mul_talK_le_log16 n)
    _ ≤ n + 16 := Nat.pow_log_le_self 2 (by omega)

theorem talK_le (n : ℕ) : talK n ≤ n + 4 := by
  have h := two_pow_two_mul_talK_le n
  have hlt : 2 * talK n < 2 ^ (2 * talK n) := Nat.lt_two_pow_self
  omega

private theorem talA_le_log (n : ℕ) : talA n ≤ max 1 (Nat.log 2 (talK n)) := by
  unfold talA; omega

theorem two_pow_talA_le (n : ℕ) : 2 ^ talA n ≤ 2 * talK n := by
  have h1 : 1 ≤ talK n := le_max_left _ _
  have ha := talA_le_log n
  rcases le_total 1 (Nat.log 2 (talK n)) with h | h
  · rw [max_eq_right h] at ha
    calc 2 ^ talA n ≤ 2 ^ Nat.log 2 (talK n) := Nat.pow_le_pow_right (by decide) ha
      _ ≤ talK n := Nat.pow_log_le_self 2 (by omega)
      _ ≤ 2 * talK n := by omega
  · rw [max_eq_left h] at ha
    calc 2 ^ talA n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) ha
      _ = 2 := rfl
      _ ≤ 2 * talK n := by omega

theorem encList_nnfToks_le_of_bound {stk : List (List NnfTok)} {M B : ℕ}
    (hlen : (stk.map List.length).sum ≤ M) (hstk : stk.length ≤ M)
    (htok : ∀ l ∈ stk, ∀ t ∈ l, (encNnfTok t).length ≤ B) :
    (encList encNnfToks stk).length ≤ M * (2 * (M * (2 * B + 1)) + 1) := by
  refine (length_encList_le encNnfToks stk (b := M * (2 * B + 1)) fun l hl => ?_).trans
    (Nat.mul_le_mul_right _ hstk)
  have hl_len : l.length ≤ M :=
    (List.le_sum_of_mem (List.mem_map.2 ⟨l, hl, rfl⟩)).trans hlen
  exact (length_encList_le encNnfTok l (b := B) (htok l hl)).trans
    (Nat.mul_le_mul_right _ hl_len)

private theorem mkBinNnfToks_bounds (isOr : Bool) {M : ℕ} (h11 : 11 ≤ M)
    {a b : List NnfTok}
    (ha : ∀ t ∈ a, (encNnfTok t).length ≤ M) (hb : ∀ t ∈ b, (encNnfTok t).length ≤ M) :
    let res := if isOr then mkOrNnfToks a b else mkAndNnfToks a b
    res.length ≤ a.length + b.length + 1 ∧ ∀ t ∈ res, (encNnfTok t).length ≤ M := by
  have hconst : ∀ tag : ℕ, tag ≤ 5 → (encNnfTok ⟨tag, 0⟩).length ≤ M := fun tag ht => by
    rw [length_encNnfTok]
    simp only [Nat.size_zero]
    omega
  cases isOr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, fun t ht => ?_⟩
    · unfold mkAndNnfToks
      split_ifs <;>
        (try simp only [List.length_cons, List.length_nil, List.length_append]) <;> omega
    · unfold mkAndNnfToks at ht
      split_ifs at ht
      · rw [List.mem_singleton] at ht
        exact ht ▸ hconst 2 (by omega)
      · exact hb t ht
      · rw [List.mem_singleton] at ht
        exact ht ▸ hconst 2 (by omega)
      · exact ha t ht
      · rcases List.mem_cons.1 ht with rfl | ht'
        · exact hconst 4 (by omega)
        · exact (List.mem_append.1 ht').elim (ha t) (hb t)
  · simp only [↓reduceIte]
    refine ⟨?_, fun t ht => ?_⟩
    · unfold mkOrNnfToks
      split_ifs <;>
        (try simp only [List.length_cons, List.length_nil, List.length_append]) <;> omega
    · unfold mkOrNnfToks at ht
      split_ifs at ht
      · rw [List.mem_singleton] at ht
        exact ht ▸ hconst 3 (by omega)
      · exact hb t ht
      · rw [List.mem_singleton] at ht
        exact ht ▸ hconst 3 (by omega)
      · exact ha t ht
      · rcases List.mem_cons.1 ht with rfl | ht'
        · exact hconst 5 (by omega)
        · exact (List.mem_append.1 ht').elim (ha t) (hb t)

private theorem simplifyNnfStep_foldl_bounds (l : List NnfTok) {M : ℕ} (h11 : 11 ≤ M)
    (hl : ∀ t ∈ l, (encNnfTok t).length ≤ M) :
    ∀ (stk : List (List NnfTok)),
      (∀ a ∈ stk, ∀ t ∈ a, (encNnfTok t).length ≤ M) →
      let res := l.foldl simplifyNnfStep stk
      res.length ≤ stk.length + l.length ∧
      (res.map List.length).sum ≤ (stk.map List.length).sum + l.length ∧
      ∀ a ∈ res, ∀ t ∈ a, (encNnfTok t).length ≤ M := by
  induction l with
  | nil =>
    intro stk htok
    exact ⟨le_rfl, le_rfl, htok⟩
  | cons tok rest ih =>
    intro stk htok
    have ht0 := hl tok (List.mem_cons_self ..)
    have hstep : (simplifyNnfStep stk tok).length ≤ stk.length + 1 ∧
        ((simplifyNnfStep stk tok).map List.length).sum ≤ (stk.map List.length).sum + 1 ∧
        ∀ a ∈ simplifyNnfStep stk tok, ∀ t ∈ a, (encNnfTok t).length ≤ M := by
      have hbin : ∀ (isOr : Bool),
          let next := match stk with
            | a :: b :: r' => (if isOr then mkOrNnfToks a b else mkAndNnfToks a b) :: r'
            | _ => stk
          next.length ≤ stk.length + 1 ∧
          (next.map List.length).sum ≤ (stk.map List.length).sum + 1 ∧
          ∀ c ∈ next, ∀ t ∈ c, (encNnfTok t).length ≤ M := by
        intro isOr
        cases stk with
        | nil => exact ⟨Nat.le_succ _, Nat.le_succ _, htok⟩
        | cons a r =>
          cases r with
          | nil => exact ⟨Nat.le_succ _, Nat.le_succ _, htok⟩
          | cons b r' =>
            obtain ⟨hlen, htok'⟩ := mkBinNnfToks_bounds isOr h11
              (htok a (List.mem_cons_self ..))
              (htok b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            refine ⟨by simp, by simp only [List.map_cons, List.sum_cons]; omega,
              fun c hc t ht => ?_⟩
            rcases List.mem_cons.1 hc with rfl | hc'
            · exact htok' t ht
            · exact htok c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc')) t ht
      unfold simplifyNnfStep
      split_ifs
      · exact hbin false
      · exact hbin true
      · refine ⟨by simp, by simp; omega, fun c hc t ht => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hc'
        · rw [List.mem_singleton] at ht
          exact ht ▸ ht0
        · exact htok c hc' t ht
    obtain ⟨h1, h2, h3⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (simplifyNnfStep stk tok) hstep.2.2
    refine ⟨?_, ?_, h3⟩
    · simp only [List.foldl_cons, List.length_cons]
      omega
    · simp only [List.foldl_cons, List.length_cons]
      omega

theorem simplifyNnfStep_bounds (l : List NnfTok) (B : ℕ)
    (hl : ∀ t ∈ l, (encNnfTok t).length ≤ B) :
    ∀ (stk : List (List NnfTok)),
      (∀ a ∈ stk, ∀ t ∈ a, (encNnfTok t).length ≤ B + 11) →
      let res := l.foldl simplifyNnfStep stk
      res.length ≤ stk.length + l.length ∧
      (res.map List.length).sum ≤ (stk.map List.length).sum + l.length ∧
      ∀ a ∈ res, ∀ t ∈ a, (encNnfTok t).length ≤ B + 11 :=
  simplifyNnfStep_foldl_bounds l (by omega) fun t ht => (hl t ht).trans (by omega)

theorem length_simplifyNnfToks_le (toks : List NnfTok) :
    (simplifyNnfToks toks).length ≤ max 1 toks.length := by
  unfold simplifyNnfToks
  set B := listMax (fun t => (encNnfTok t).length) toks
  obtain ⟨_, h2, _⟩ := simplifyNnfStep_bounds toks.reverse B
    (fun t ht => le_listMax (f := fun t => (encNnfTok t).length) (List.mem_reverse.1 ht))
    [] (fun _ h => by simp at h)
  cases h : toks.reverse.foldl simplifyNnfStep [] with
  | nil => simp
  | cons a rest =>
    rw [h] at h2
    simp only [List.headD_cons, List.map_cons, List.sum_cons, List.length_reverse,
      List.map_nil, List.sum_nil, Nat.zero_add] at h2 ⊢
    omega

theorem mem_simplifyNnfToks_enc_le_of_eleven (toks : List NnfTok) {M : ℕ}
    (h11 : 11 ≤ M) (hM : ∀ t ∈ toks, (encNnfTok t).length ≤ M) :
    ∀ t ∈ simplifyNnfToks toks, (encNnfTok t).length ≤ M := by
  obtain ⟨_, _, h3⟩ := simplifyNnfStep_foldl_bounds toks.reverse h11
    (fun t ht => hM t (List.mem_reverse.1 ht)) [] (fun _ h => by simp at h)
  intro t ht
  unfold simplifyNnfToks at ht
  cases hfd : toks.reverse.foldl simplifyNnfStep [] with
  | nil =>
    rw [hfd] at ht
    simp only [List.headD_nil, List.mem_singleton] at ht
    rw [ht, length_encNnfTok]
    simp only [Nat.size_zero]
    omega
  | cons a rest' =>
    rw [hfd] at ht
    exact h3 a (hfd ▸ List.mem_cons_self ..) t ht

end Cslib.Circuits.Boolean.TalSubcubicSharpSAT
