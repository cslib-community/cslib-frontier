/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.Simplification
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Foundations.Data.BitString.Enumeration

import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# Prefix-token NNF engine and small-subformula canonicalizer for Tal (2015) `#FormulaSAT`

Internal prefix-token negation-normal-form (NNF) representation, single-pass constant simplifier,
and dynamic-programming exact leaf-minimal small-subformula canonicalizer (`buildMinNnfTable`,
`canonWithTable`, `canonLeafSize`) supporting Tal's deterministic subexponential-savings
`#FormulaSAT` algorithm for subcubic De Morgan formulas.

## Main definitions

* `nnfSimplify`, `nnfRestrict`, `nnfRename`: constant-folding simplification, syntactic
  restriction, and variable renaming on `DMFormula`.
* `NnfTok`, `encNnfTok`, `encNnfToks`, `nnfToTokens`, `simplifyNnfToks`, `restrictNnfToks`,
  `evalNnfToks`: Polish-prefix NNF token representation, constant-folding simplification,
  restriction, and stack evaluation.
* `MinNnfEntry`, `buildMinNnfTable`, `canonWithTable`, `canonLeafSize`: exact leaf-minimal
  dynamic-programming canonicalizer for small subformulas.

## Main results

* `simplifyNnfToks_eq`, `evalNnfToks_eq`, `restrictNnfToks_eq`: token-level correctness of
  simplification, evaluation, and syntactic restriction.
* `canonWithTable_spec`: soundness, exact `Boolean.formulaSize` minimality, and variable-set
  preservation for the dynamic-programming canonicalizer.
* `simplifyNnfStep_bounds`, `length_simplifyNnfToks_le`, `mem_simplifyNnfToks_enc_le`:
  length and encoding-width bounds for single-pass token simplification.

## References

* Avishay Tal, *#SAT Algorithms from Shrinkage*, Electronic Colloquium on Computational Complexity
  (ECCC), TR15-114, 2015.
* [J. Håstad, *The Shrinkage Exponent of de Morgan Formulas is 2*][Hastad1998]
-/

public section

namespace Cslib.Circuits.Boolean.TalSubcubicSharpSAT

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Circuits.Formula.Hastad
open Turing.MultiTapeTM Finset Function
open scoped BigOperators

/-- Bottom-up constant-folding simplifier on `DMFormula`. -/
@[expose]
def nnfSimplify {n : ℕ} : DMFormula n → DMFormula n
  | .const c => .const c
  | .lit i neg => .lit i neg
  | .and F G => DMFormula.mkAndConst (nnfSimplify F) (nnfSimplify G)
  | .or F G => DMFormula.mkOrConst (nnfSimplify F) (nnfSimplify G)

theorem eval_nnfSimplify {n : ℕ} (F : DMFormula n) (x : BitString n) :
    (nnfSimplify F).eval x = F.eval x := by
  induction F with
  | const _ | lit _ _ => rfl
  | and _ _ ihA ihB =>
    simp [nnfSimplify, DMFormula.eval_mkAndConst, ihA, ihB]
  | or _ _ ihA ihB =>
    simp [nnfSimplify, DMFormula.eval_mkOrConst, ihA, ihB]

theorem leafSize_nnfSimplify_le {n : ℕ} (F : DMFormula n) :
    (nnfSimplify F).leafSize ≤ F.leafSize := by
  induction F with
  | const _ | lit _ _ => exact le_rfl
  | and _ _ ihA ihB =>
    exact (DMFormula.leafSize_mkAndConst_le _ _).trans
      (by simp only [DMFormula.leafSize_and]; omega)
  | or _ _ ihA ihB =>
    exact (DMFormula.leafSize_mkOrConst_le _ _).trans
      (by simp only [DMFormula.leafSize_or]; omega)

theorem nnfSimplify_isConstOrNoConst {n : ℕ} (F : DMFormula n) :
    (nnfSimplify F).IsConstOrNoConst := by
  induction F with
  | const c => exact Or.inl ⟨c, rfl⟩
  | lit _ _ => exact Or.inr trivial
  | and _ _ ihA ihB => exact ihA.mkAndConst ihB
  | or _ _ ihA ihB => exact ihA.mkOrConst ihB

theorem occ_nnfSimplify_le {n : ℕ} (i : Fin n) (F : DMFormula n) :
    (nnfSimplify F).occ i ≤ F.occ i := by
  induction F with
  | const _ | lit _ _ => exact le_rfl
  | and _ _ ihA ihB =>
    exact (DMFormula.occ_mkAndConst_le i _ _).trans (by simp only [DMFormula.occ_and]; omega)
  | or _ _ ihA ihB =>
    exact (DMFormula.occ_mkOrConst_le i _ _).trans (by simp only [DMFormula.occ_or]; omega)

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
    mkAndNnfToks (nnfToTokens A) (nnfToTokens B) = nnfToTokens (DMFormula.mkAndConst A B) := by
  cases A <;> (try cases ‹Bool›) <;> cases B <;> (try cases ‹Bool›) <;>
    simp [mkAndNnfToks, nnfToTokens, DMFormula.mkAndConst]

private theorem mkOrNnfToks_eq {n : ℕ} (A B : DMFormula n) :
    mkOrNnfToks (nnfToTokens A) (nnfToTokens B) = nnfToTokens (DMFormula.mkOrConst A B) := by
  cases A <;> (try cases ‹Bool›) <;> cases B <;> (try cases ‹Bool›) <;>
    simp [mkOrNnfToks, nnfToTokens, DMFormula.mkOrConst]

private theorem foldl_simplifyNnfStep_eq {n : ℕ} (F : DMFormula n) (stk : List (List NnfTok)) :
    (nnfToTokens F).reverse.foldl simplifyNnfStep stk =
      nnfToTokens (nnfSimplify F) :: stk := by
  induction F generalizing stk with
  | const c => cases c <;> rfl
  | lit _ p => cases p <;> rfl
  | and _ _ ihA ihB =>
    simp only [nnfToTokens, List.cons_append, List.reverse_cons, List.reverse_append,
      List.foldl_append, ihB, ihA, List.foldl_cons, List.foldl_nil, simplifyNnfStep, ↓reduceIte,
      nnfSimplify, mkAndNnfToks_eq]
  | or _ _ ihA ihB =>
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
    cases p <;>
    · simp only [nnfToTokens, List.reverse_singleton, List.foldl_cons, List.foldl_nil,
        evalNnfStep, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hassign i, DMFormula.eval_lit]
      cases x i <;> rfl
  | and _ _ ihA ihB =>
    simp only [nnfToTokens, List.cons_append, List.reverse_cons, List.reverse_append,
      List.foldl_append, ihB, ihA, List.foldl_cons, List.foldl_nil, evalNnfStep,
      show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
      show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, DMFormula.eval_and]
  | or _ _ ihA ihB =>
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
  | lit _ p => cases p <;> simp [leafCountToks, nnfToTokens]
  | and _ _ ihA ihB | or _ _ ihA ihB =>
    simp only [leafCountToks, nnfToTokens, List.cons_append, List.countP_cons, List.countP_append,
      DMFormula.leafSize_and, DMFormula.leafSize_or,
      show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
      show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
      decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ihA ihB ⊢
    omega

theorem length_nnfToTokens_of_noConst {n : ℕ} {F : DMFormula n}
    (h : F.NoConst) : (nnfToTokens F).length + 1 = 2 * F.leafSize := by
  induction F with
  | const _ => exact h.elim
  | lit _ p => cases p <;> simp [nnfToTokens]
  | and _ _ ihA ihB | or _ _ ihA ihB =>
    have hA := ihA h.1
    have hB := ihB h.2
    simp only [nnfToTokens, List.length_cons, List.length_append, DMFormula.leafSize_and,
      DMFormula.leafSize_or]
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
  | and _ _ ihA ihB | or _ _ ihA ihB =>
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
  | const _ => simp [nnfRestrict]
  | lit i neg =>
    simp only [nnfRestrict, DMFormula.eval_lit]
    cases h : ρ i with
    | none => simp [PartialAssignment.fill_of_eq_none h]
    | some b => simp [PartialAssignment.fill_of_eq_some h]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [nnfRestrict, ihA, ihB]

theorem leafSize_nnfRestrict_le {n : ℕ} (ρ : PartialAssignment (Fin n)) (G : DMFormula n) :
    (nnfRestrict ρ G).leafSize ≤ G.leafSize := by
  induction G with
  | const _ => simp [nnfRestrict]
  | lit i _ => cases hρ : ρ i <;> simp [nnfRestrict, hρ]
  | and _ _ ihA ihB | or _ _ ihA ihB =>
    simp only [nnfRestrict, DMFormula.leafSize_and, DMFormula.leafSize_or]; omega

theorem occ_nnfRestrict_eq_zero {n : ℕ} (ρ : PartialAssignment (Fin n))
    {i : Fin n} (hi : ρ i ≠ none) (G : DMFormula n) :
    (nnfRestrict ρ G).occ i = 0 := by
  induction G with
  | const _ => simp [nnfRestrict]
  | lit j _ =>
    by_cases hji : j = i
    · subst hji
      cases hρ : ρ j with
      | none => exact absurd hρ hi
      | some _ => simp [nnfRestrict, hρ]
    · cases hρ : ρ j <;> simp [nnfRestrict, hρ, hji]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [nnfRestrict, ihA, ihB]

/-- Syntactic restriction never increases the occurrence count of any variable. -/
theorem occ_nnfRestrict_le {n : ℕ} (ρ : PartialAssignment (Fin n))
    (i : Fin n) (G : DMFormula n) :
    (nnfRestrict ρ G).occ i ≤ G.occ i := by
  induction G with
  | const _ => simp [nnfRestrict, DMFormula.occ]
  | lit j p => cases h : ρ j <;> simp [nnfRestrict, h, DMFormula.occ]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [nnfRestrict, DMFormula.occ]; omega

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
  | and _ _ ihA ihB | or _ _ ihA ihB =>
    simp only [nnfToTokens, List.map_cons, List.map_append, substTok, nnfRestrict] at ihA ihB ⊢
    rw [ihA, ihB]; rfl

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
  | const _ | lit _ _ => simp [nnfRename]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [nnfRename, ihA, ihB]

private theorem leafSize_nnfRename {n m : ℕ} (σ : Fin n → Fin m) (F : DMFormula n) :
    (nnfRename σ F).leafSize = F.leafSize := by
  induction F with
  | const _ | lit _ _ => simp [nnfRename]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [nnfRename, ihA, ihB]

private theorem noConst_nnfRename {n m : ℕ} (σ : Fin n → Fin m) {F : DMFormula n}
    (h : F.NoConst) : (nnfRename σ F).NoConst := by
  induction F with
  | const _ => exact h.elim
  | lit _ _ => trivial
  | and _ _ ihA ihB | or _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩

private theorem isConstOrNoConst_nnfRename {n m : ℕ} (σ : Fin n → Fin m) {F : DMFormula n}
    (h : F.IsConstOrNoConst) : (nnfRename σ F).IsConstOrNoConst :=
  h.imp (fun ⟨c, hc⟩ => ⟨c, hc ▸ rfl⟩) (noConst_nnfRename σ)

private theorem exists_of_occ_nnfRename_ne_zero {n m : ℕ} (σ : Fin n → Fin m)
    {F : DMFormula n} {i : Fin m} (h : (nnfRename σ F).occ i ≠ 0) :
    ∃ j : Fin n, σ j = i ∧ F.occ j ≠ 0 := by
  induction F with
  | const _ => simp [nnfRename] at h
  | lit j _ =>
    exact ⟨j, by simpa [nnfRename] using h, by simp⟩
  | and A B ihA ihB | or A B ihA ihB =>
    simp only [nnfRename, DMFormula.occ_and, DMFormula.occ_or] at h
    by_cases hA : (nnfRename σ A).occ i ≠ 0
    · obtain ⟨j, hj, hc⟩ := ihA hA
      exact ⟨j, hj, by simp only [DMFormula.occ_and, DMFormula.occ_or]; omega⟩
    · obtain ⟨j, hj, hc⟩ := ihB (by omega)
      exact ⟨j, hj, by simp only [DMFormula.occ_and, DMFormula.occ_or]; omega⟩

/-- Truth table of an `NnfTok` list on `v` variables in `BitString.enumList v` order
(length `2 ^ v`). -/
@[expose]
def nnfTruthTable (v : ℕ) (toks : List NnfTok) : List Bool :=
  (BitString.enumList v).map fun a => evalNnfToks a toks

theorem length_nnfTruthTable (v : ℕ) (toks : List NnfTok) :
    (nnfTruthTable v toks).length = 2 ^ v := by
  simp [nnfTruthTable, BitString.length_enumList]

/-- Bitwise conjunction of equal-length truth tables. -/
@[expose]
def ttAnd (a b : List Bool) : List Bool := List.zipWith (· && ·) a b

/-- Bitwise disjunction of equal-length truth tables. -/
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
  have ha : a ∈ BitString.enumList v := BitString.mem_enumList.2 List.length_ofFn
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

/-- Base entries (`const false`, `const true`, and all `2 * v` single-variable literals) for
`buildMinNnfTable`. -/
@[expose]
def minNnfBase (v : ℕ) : List MinNnfEntry :=
  [⟨List.replicate (2 ^ v) false, 0, [⟨2, 0⟩]⟩,
   ⟨List.replicate (2 ^ v) true, 0, [⟨3, 0⟩]⟩] ++
  (List.range v).flatMap fun j =>
    [⟨nnfTruthTable v [⟨0, j⟩], 1, [⟨0, j⟩]⟩,
     ⟨nnfTruthTable v [⟨1, j⟩], 1, [⟨1, j⟩]⟩]

/-- One DP level `ℓ ≥ 2` of `buildMinNnfTable`: combine all pairs from sizes `ℓ₁ + ℓ₂ = ℓ`
(`1 ≤ ℓ₁ < ℓ`). -/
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
  let init := ((minNnfBase v).eraseDupsBy fun a b => decide (a.tt = b.tt)).take cap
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

/-- Lookup just the leaf size in `table` for `toks` (used during conditional expectations). -/
@[expose]
def canonLeafSize (v : ℕ) (table : List MinNnfEntry) (toks : List NnfTok) : ℕ :=
  let vs := varsOfNnfToks toks
  let loc := renameNnfToks vs toks
  let tt := nnfTruthTable v loc
  match table.find? fun e => decide (e.tt = tt) with
  | some e => e.leafSz
  | none => leafCountToks toks

/-- Every entry produced by `buildMinNnfTable v cap` represents a genuine `DMFormula v` whose
truth table is `e.tt`, leaf size is `e.leafSz ≤ bound`, and form is `IsConstOrNoConst`. -/
private def ValidMinEntry (v bound : ℕ) (e : MinNnfEntry) : Prop :=
  ∃ G : DMFormula v, e.toks = nnfToTokens G ∧ e.tt = nnfTruthTable v (nnfToTokens G) ∧
    e.leafSz = G.leafSize ∧ G.leafSize ≤ bound ∧ G.IsConstOrNoConst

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

/-- Every token appearing in `nnfToTokens G` is either a positive/negative literal for a variable
occurring in `G` (`G.occ i ≠ 0`, `varIdx = i.val < v`) or one of the four constant/connective
tokens `⟨2, 0⟩`, `⟨3, 0⟩`, `⟨4, 0⟩`, `⟨5, 0⟩`. -/
theorem mem_nnfToTokens_valid {v : ℕ} (G : DMFormula v) {t : NnfTok}
    (ht : t ∈ nnfToTokens G) :
    (∃ i : Fin v, G.occ i ≠ 0 ∧ (t.tag = 0 ∨ t.tag = 1) ∧ t.varIdx = i.val) ∨
      t = ⟨2, 0⟩ ∨ t = ⟨3, 0⟩ ∨ t = ⟨4, 0⟩ ∨ t = ⟨5, 0⟩ := by
  induction G with
  | const c =>
    cases c <;> simp only [nnfToTokens, List.mem_singleton] at ht <;> subst ht <;> simp
  | lit i p =>
    cases p <;> simp only [nnfToTokens, List.mem_singleton] at ht <;> subst ht <;>
      exact Or.inl ⟨i, by simp [DMFormula.occ], by simp, rfl⟩
  | and _ _ ihA ihB | or _ _ ihA ihB =>
    simp only [nnfToTokens, List.cons_append, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | hA | hB
    · simp
    · rcases ihA hA with ⟨i, hi, h1, h2⟩ | h
      · exact Or.inl ⟨i, by simp [DMFormula.occ]; omega, h1, h2⟩
      · exact Or.inr h
    · rcases ihB hB with ⟨i, hi, h1, h2⟩ | h
      · exact Or.inl ⟨i, by simp [DMFormula.occ]; omega, h1, h2⟩
      · exact Or.inr h

/-- Pigeonhole cardinality bound: any list `l` mapping injectively into `List NnfTok` streams of
length at most `B` over valid `v`-variable NNF tokens has length at most `(2 * v + 5) ^ B`. -/
theorem length_le_pow_of_valid_nnfToks_inj {α : Type*} {v B : ℕ} (l : List α)
    (f : Fin l.length → List NnfTok)
    (hlen : ∀ i, (f i).length ≤ B)
    (hval : ∀ i, ∀ t ∈ f i,
      (t.tag = 0 ∧ t.varIdx < v) ∨ (t.tag = 1 ∧ t.varIdx < v) ∨
        t = ⟨2, 0⟩ ∨ t = ⟨3, 0⟩ ∨ t = ⟨4, 0⟩ ∨ t = ⟨5, 0⟩)
    (hinj : ∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂) :
    l.length ≤ (2 * v + 5) ^ B := by
  classical
  let enc : Fin l.length → Fin B → Option (Fin (2 * v + 4)) := fun i j =>
    (f i)[j.val]?.map (nnfTokCode v)
  have henc_inj : Function.Injective enc := fun i₁ i₂ heq => hinj i₁ i₂ <|
    List.ext_getElem? fun j => by
      by_cases hj : j < B
      · have h := congrFun heq ⟨j, hj⟩
        dsimp only [enc] at h
        cases h1 : (f i₁)[j]? <;> cases h2 : (f i₂)[j]? <;>
          simp only [h1, h2, Option.map_none, Option.map_some, reduceCtorEq,
            Option.some.injEq] at h ⊢
        exact nnfTokCode_inj_on_valid
          (hval i₁ _ (List.mem_of_getElem? h1))
          (hval i₂ _ (List.mem_of_getElem? h2)) h
      · have := hlen i₁; have := hlen i₂
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  simpa [Fintype.card_fun, Fintype.card_option, Fintype.card_fin] using
    Fintype.card_le_of_injective enc henc_inj

/-- Pigeonhole cardinality bound: any list of distinct truth tables realized by constant or
constant-free `DMFormula v` of leaf size `≤ L` has length at most `(2 * v + 5) ^ (2 * L + 1)`. -/
private theorem length_le_pow_of_nodup_valid {v L : ℕ} {l : List MinNnfEntry}
    (hnd : (l.map (·.tt)).Nodup) (hval : ∀ e ∈ l, ValidMinEntry v L e) :
    l.length ≤ (2 * v + 5) ^ (2 * L + 1) := by
  classical
  have hcode : ∀ i : Fin l.length, ∃ G : DMFormula v,
      l[i.val].tt = nnfTruthTable v (nnfToTokens G) ∧ (nnfToTokens G).length ≤ 2 * L + 1 := by
    intro i
    obtain ⟨G, _, htt, _, hL, hcf⟩ := hval l[i.val] (List.getElem_mem i.isLt)
    refine ⟨G, htt, ?_⟩
    rcases hcf with ⟨c, rfl⟩ | hcf
    · cases c <;> simp [nnfToTokens]
    · have := length_nnfToTokens_of_noConst hcf; omega
  choose G hGtt hGlen using hcode
  refine length_le_pow_of_valid_nnfToks_inj l (fun i => nnfToTokens (G i)) hGlen (fun i t ht => ?_)
    fun i₁ i₂ htoks => ?_
  · rcases mem_nnfToTokens_valid (G i) ht with ⟨k, _, h0 | h1, hv⟩ | h
    · exact Or.inl ⟨h0, hv ▸ k.isLt⟩
    · exact Or.inr (Or.inl ⟨h1, hv ▸ k.isLt⟩)
    · exact Or.inr (Or.inr h)
  · have htt_eq : l[i₁.val].tt = l[i₂.val].tt := by rw [hGtt i₁, hGtt i₂, htoks]
    exact Fin.ext <| congrArg (fun k : Fin (l.map (·.tt)).length => k.val) <|
      List.nodup_iff_injective_getElem.1 hnd
        (a₁ := ⟨i₁.val, by simp⟩) (a₂ := ⟨i₂.val, by simp⟩) (by simpa using htt_eq)

private theorem nodup_map_tt_minNnfStep {cap ℓ : ℕ} {seen : List MinNnfEntry}
    (hnd : (seen.map (·.tt)).Nodup) :
    ((minNnfStep cap seen ℓ).map (·.tt)).Nodup := by
  unfold minNnfStep
  refine ((List.take_sublist cap _).map _).nodup ?_
  rw [List.map_append, List.nodup_append]
  refine ⟨hnd, List.nodup_map_eraseDupsBy (fun e : MinNnfEntry => e.tt) _,
    fun tt htt₁ tt' htt₂ heq => ?_⟩
  subst heq
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 htt₂
  have hf := (List.mem_filter.1 ((List.eraseDupsBy_sublist).subset he)).2
  rw [Bool.not_eq_true', List.any_eq_false] at hf
  obtain ⟨s, hs, hstt⟩ := List.mem_map.1 htt₁
  simpa [hstt] using hf s hs

private theorem validMinEntry_minNnfStep {v cap ℓ B : ℕ} (hℓB : ℓ ≤ B) {seen : List MinNnfEntry}
    (hseen : ∀ e ∈ seen, ValidMinEntry v B e) :
    ∀ e ∈ minNnfStep cap seen ℓ, ValidMinEntry v B e := by
  intro e he
  rcases List.mem_append.1 (List.mem_of_mem_take he) with h1 | h2
  · exact hseen e h1
  · have h3 := List.mem_filter.1 ((List.eraseDupsBy_sublist).subset h2)
    rw [minNnfLevelCandidates, List.mem_flatMap] at h3
    obtain ⟨⟨ℓ₁, hℓ₁r, hcand⟩, _⟩ := h3
    have hlt : ℓ₁ < ℓ := List.mem_range.1 hℓ₁r
    split_ifs at hcand with h0
    · simp at hcand
    · obtain ⟨e₁, he₁, hcand⟩ := List.mem_flatMap.1 hcand
      obtain ⟨e₂, he₂, hcand⟩ := List.mem_flatMap.1 hcand
      have h1 := List.mem_filter.1 he₁
      have h2' := List.mem_filter.1 he₂
      obtain ⟨G₁, ht₁, htt₁, hl₁, _, hcf₁⟩ := hseen e₁ h1.1
      obtain ⟨G₂, ht₂, htt₂, hl₂, _, hcf₂⟩ := hseen e₂ h2'.1
      have hl₁_eq : G₁.leafSize = ℓ₁ := by have := of_decide_eq_true h1.2; omega
      have hl₂_eq : G₂.leafSize = ℓ - ℓ₁ := by have := of_decide_eq_true h2'.2; omega
      have hcf1' : G₁.NoConst := hcf₁.noConst_of_one_le_leafSize (by omega)
      have hcf2' : G₂.NoConst := hcf₂.noConst_of_one_le_leafSize (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcand
      rcases hcand with rfl | rfl
      · exact ⟨G₁.and G₂, by simp [nnfToTokens, ht₁, ht₂], by rw [htt₁, htt₂, ttAnd_nnfTruthTable],
          by simp only [DMFormula.leafSize_and]; omega,
          by simp only [DMFormula.leafSize_and]; omega, Or.inr ⟨hcf1', hcf2'⟩⟩
      · exact ⟨G₁.or G₂, by simp [nnfToTokens, ht₁, ht₂], by rw [htt₁, htt₂, ttOr_nnfTruthTable],
          by simp only [DMFormula.leafSize_or]; omega,
          by simp only [DMFormula.leafSize_or]; omega, Or.inr ⟨hcf1', hcf2'⟩⟩

private theorem nnfTruthTable_const (v : ℕ) (c : Bool) :
    nnfTruthTable v (nnfToTokens (.const c : DMFormula v)) = List.replicate (2 ^ v) c := by
  unfold nnfTruthTable
  rw [← BitString.length_enumList v, List.map_eq_replicate_iff]
  intro a _
  cases c <;> rfl

private theorem validMinEntry_minNnfBase {v : ℕ} :
    ∀ e ∈ minNnfBase v, ValidMinEntry v 1 e := by
  intro e hmem
  rcases List.mem_append.1 hmem with h0 | h1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
    rcases h0 with rfl | rfl
    · exact ⟨.const false, rfl, (nnfTruthTable_const v false).symm, by simp, by simp,
        Or.inl ⟨false, rfl⟩⟩
    · exact ⟨.const true, rfl, (nnfTruthTable_const v true).symm, by simp, by simp,
        Or.inl ⟨true, rfl⟩⟩
  · obtain ⟨j, hj, hmemj⟩ := List.mem_flatMap.1 h1
    have hjv : j < v := List.mem_range.1 hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemj
    rcases hmemj with rfl | rfl
    · exact ⟨.lit ⟨j, hjv⟩ true, rfl, rfl, by simp, by simp, Or.inr trivial⟩
    · exact ⟨.lit ⟨j, hjv⟩ false, rfl, rfl, by simp, by simp, Or.inr trivial⟩

private theorem mem_eraseDupsBy_minNnfBase_const (v : ℕ) (c : Bool) :
    ⟨List.replicate (2 ^ v) c, 0, [⟨if c then 3 else 2, 0⟩]⟩ ∈
      (minNnfBase v).eraseDupsBy (fun a b => decide (a.tt = b.tt)) := by
  have hne : List.replicate (2 ^ v) true ≠ List.replicate (2 ^ v) false := fun h => by
    have h0 := congrArg (·[0]?) h
    simp [Nat.two_pow_pos v] at h0
  cases c
  · simp [minNnfBase, List.eraseDupsBy_cons]
  · simp [minNnfBase, List.eraseDupsBy_cons, hne]

private def buildMinNnfTableUpTo (v cap L : ℕ) : List MinNnfEntry :=
  let init := ((minNnfBase v).eraseDupsBy fun a b => decide (a.tt = b.tt)).take cap
  ((List.range (L + 1)).drop 2).foldl (minNnfStep cap) init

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

private theorem nodup_map_tt_buildMinNnfTableUpTo (v cap L : ℕ) :
    ((buildMinNnfTableUpTo v cap L).map (·.tt)).Nodup :=
  foldl_minNnfStep_nodup _ _ (((List.take_sublist cap _).map _).nodup
    (List.nodup_map_eraseDupsBy (fun e : MinNnfEntry => e.tt) _))

private theorem validMinEntry_buildMinNnfTableUpTo {v cap L : ℕ} (hL : 1 ≤ L) :
    ∀ e ∈ buildMinNnfTableUpTo v cap L, ValidMinEntry v L e :=
  foldl_minNnfStep_valid _ _
    (fun _ hℓ => Nat.le_of_lt_succ (List.mem_range.1 (List.mem_of_mem_drop hℓ))) fun e he =>
      validMinEntry_mono hL (validMinEntry_minNnfBase e
        (List.eraseDupsBy_sublist.subset (List.mem_of_mem_take he)))

/-- Length and entry specification of `buildMinNnfTable v cap`: the table has at most `cap`
entries, and every entry represents a constant or constant-free `DMFormula v` of leaf size at most
`v` with matching truth table, leaf count, and token stream. -/
theorem buildMinNnfTable_spec (v cap : ℕ) :
    (buildMinNnfTable v cap).length ≤ cap ∧
    ∀ e ∈ buildMinNnfTable v cap,
      ∃ G : DMFormula v, e.toks = nnfToTokens G ∧ e.tt = nnfTruthTable v (nnfToTokens G) ∧
        e.leafSz = G.leafSize ∧ G.leafSize ≤ v ∧ G.IsConstOrNoConst := by
  have hfold_len : ∀ (ls : List ℕ) (acc : List MinNnfEntry),
      acc.length ≤ cap → (ls.foldl (minNnfStep cap) acc).length ≤ cap := by
    intro ls
    induction ls with
    | nil => intro acc hacc; exact hacc
    | cons _ _ ih => intro acc _; exact ih _ (List.length_take_le _ _)
  refine ⟨hfold_len _ _ (List.length_take_le _ _), ?_⟩
  cases v with
  | zero =>
    intro e he
    have hmem := List.eraseDupsBy_sublist.subset (List.mem_of_mem_take he)
    simp only [minNnfBase, List.range_zero, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨.const false, rfl, (nnfTruthTable_const 0 false).symm, rfl, le_rfl,
        Or.inl ⟨false, rfl⟩⟩
    · exact ⟨.const true, rfl, (nnfTruthTable_const 0 true).symm, rfl, le_rfl,
        Or.inl ⟨true, rfl⟩⟩
  | succ v => exact validMinEntry_buildMinNnfTableUpTo (Nat.succ_pos v)

private theorem buildMinNnfTableUpTo_one {v cap : ℕ} (hv : 1 ≤ v)
    (hcap : (2 * v + 5) ^ (2 * v + 1) ≤ cap) :
    buildMinNnfTableUpTo v cap 1 =
      (minNnfBase v).eraseDupsBy fun a b => decide (a.tt = b.tt) := by
  have hlen : ((minNnfBase v).eraseDupsBy fun a b => decide (a.tt = b.tt)).length ≤ cap :=
    (length_le_pow_of_nodup_valid
      (List.nodup_map_eraseDupsBy (fun e : MinNnfEntry => e.tt) _)
      fun e he => validMinEntry_mono hv (validMinEntry_minNnfBase e
        (List.eraseDupsBy_sublist.subset he))).trans hcap
  exact List.take_of_length_le hlen

private theorem buildMinNnfTableUpTo_step_eq {v cap L : ℕ}
    (hcap : (2 * v + 5) ^ (2 * v + 1) ≤ cap) (hL1 : 1 ≤ L) (hLv : L < v) :
    let fresh := (minNnfLevelCandidates (buildMinNnfTableUpTo v cap L) (L + 1)).filter fun e =>
      !((buildMinNnfTableUpTo v cap L).any fun s => decide (s.tt = e.tt))
    buildMinNnfTableUpTo v cap (L + 1) =
      buildMinNnfTableUpTo v cap L ++ (fresh.eraseDupsBy fun a b => decide (a.tt = b.tt)) := by
  intro fresh
  let dedup := fresh.eraseDupsBy fun a b => decide (a.tt = b.tt)
  have hsucc : buildMinNnfTableUpTo v cap (L + 1) =
      minNnfStep cap (buildMinNnfTableUpTo v cap L) (L + 1) := by
    unfold buildMinNnfTableUpTo
    rw [List.range_succ, List.drop_append_of_le_length (by rw [List.length_range]; omega),
      List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hsucc]
  have hnd_full : ((buildMinNnfTableUpTo v cap L ++ dedup).map (·.tt)).Nodup := by
    have h := nodup_map_tt_minNnfStep
      (cap := (buildMinNnfTableUpTo v cap L ++ dedup).length) (ℓ := L + 1)
      (nodup_map_tt_buildMinNnfTableUpTo v cap L)
    rwa [minNnfStep, List.take_length] at h
  have hval_full : ∀ e ∈ buildMinNnfTableUpTo v cap L ++ dedup, ValidMinEntry v v e := by
    have h := validMinEntry_minNnfStep (v := v)
      (cap := (buildMinNnfTableUpTo v cap L ++ dedup).length) (ℓ := L + 1) (B := v)
      (seen := buildMinNnfTableUpTo v cap L) (by omega)
      (fun e he => validMinEntry_mono hLv.le (validMinEntry_buildMinNnfTableUpTo hL1 e he))
    rwa [minNnfStep, List.take_length] at h
  exact List.take_of_length_le ((length_le_pow_of_nodup_valid hnd_full hval_full).trans hcap)

private theorem mem_buildMinNnfTableUpTo_mono {v cap L₁ L₂ : ℕ}
    (hcap : (2 * v + 5) ^ (2 * v + 1) ≤ cap) (hL1 : 1 ≤ L₁) (hle : L₁ ≤ L₂) (hL2 : L₂ ≤ v)
    {e : MinNnfEntry} (he : e ∈ buildMinNnfTableUpTo v cap L₁) :
    e ∈ buildMinNnfTableUpTo v cap L₂ := by
  induction L₂ with
  | zero => omega
  | succ L₂ ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact he
    · rw [buildMinNnfTableUpTo_step_eq hcap (by omega) (by omega)]
      exact List.mem_append_left _ (ih (by omega) (by omega))

private theorem mem_buildMinNnfTable_const {v cap : ℕ}
    (hcap : (2 * v + 5) ^ (2 * v + 1) ≤ cap) (c : Bool) :
    ⟨List.replicate (2 ^ v) c, 0, [⟨if c then 3 else 2, 0⟩]⟩ ∈ buildMinNnfTable v cap := by
  cases v with
  | zero =>
    have hlen : ((minNnfBase 0).eraseDupsBy fun a b => decide (a.tt = b.tt)).length ≤ cap :=
      List.eraseDupsBy_sublist.length_le.trans (by simp [minNnfBase]; omega)
    simpa [buildMinNnfTable, List.take_of_length_le hlen] using mem_eraseDupsBy_minNnfBase_const 0 c
  | succ v =>
    exact mem_buildMinNnfTableUpTo_mono hcap le_rfl (Nat.succ_pos v) le_rfl
      (buildMinNnfTableUpTo_one (Nat.succ_pos v) hcap ▸ mem_eraseDupsBy_minNnfBase_const (v + 1) c)

private theorem exists_mem_buildMinNnfTableUpTo_of_cand {v cap L : ℕ}
    (hcap : (2 * v + 5) ^ (2 * v + 1) ≤ cap) (hL1 : 1 ≤ L) (hLv : L < v)
    {cand : MinNnfEntry}
    (hcand : cand ∈ minNnfLevelCandidates (buildMinNnfTableUpTo v cap L) (L + 1)) :
    ∃ e ∈ buildMinNnfTableUpTo v cap (L + 1), e.tt = cand.tt ∧ e.leafSz ≤ L + 1 := by
  by_cases halready : (buildMinNnfTableUpTo v cap L).any fun s => decide (s.tt = cand.tt)
  · obtain ⟨s, hs, hstt⟩ := List.any_eq_true.1 halready
    obtain ⟨_, _, _, _, hGLs, _⟩ := validMinEntry_buildMinNnfTableUpTo hL1 s hs
    exact ⟨s, mem_buildMinNnfTableUpTo_mono hcap hL1 (Nat.le_succ L) hLv hs,
      of_decide_eq_true hstt, by omega⟩
  · have hfresh : cand ∈ (minNnfLevelCandidates (buildMinNnfTableUpTo v cap L) (L + 1)).filter
        fun e => !((buildMinNnfTableUpTo v cap L).any fun s => decide (s.tt = e.tt)) :=
      List.mem_filter.2 ⟨hcand, by simp [halready]⟩
    obtain ⟨e, he, hre⟩ := List.exists_mem_eraseDupsBy
      (r := fun a b : MinNnfEntry => decide (a.tt = b.tt)) hfresh
    have he_tab : e ∈ buildMinNnfTableUpTo v cap (L + 1) :=
      (buildMinNnfTableUpTo_step_eq hcap hL1 hLv).symm ▸ List.mem_append_right _ he
    obtain ⟨_, _, _, _, hGL, _⟩ := validMinEntry_buildMinNnfTableUpTo (by omega) e he_tab
    exact ⟨e, he_tab, hre.elim (fun h => h ▸ rfl) (fun h => (of_decide_eq_true h).symm), by omega⟩

/-- Completeness of `buildMinNnfTable v cap` whenever `cap ≥ (2 * v + 5) ^ (2 * v + 1)` and
`1 ≤ v`: every `G : DMFormula v` with `G.leafSize ≤ v` has a representative entry in the table
with the exact same truth table and `e.leafSz ≤ G.leafSize`. -/
private theorem exists_mem_buildMinNnfTable_le {v cap : ℕ} (hv : 1 ≤ v)
    (hcap : (2 * v + 5) ^ (2 * v + 1) ≤ cap) :
    ∀ (G : DMFormula v), G.leafSize ≤ v →
      ∃ e ∈ buildMinNnfTable v cap,
        e.tt = nnfTruthTable v (nnfToTokens G) ∧ e.leafSz ≤ G.leafSize := by
  have hcomplete : ∀ L, 1 ≤ L → L ≤ v → ∀ (G : DMFormula v), G.leafSize ≤ L →
      ∃ e ∈ buildMinNnfTableUpTo v cap L,
        e.tt = nnfTruthTable v (nnfToTokens G) ∧ e.leafSz ≤ G.leafSize := by
    intro L hL1 hLv
    induction L with
    | zero => omega
    | succ L ih =>
      intro G hGL
      have httG : nnfTruthTable v (nnfToTokens (nnfSimplify G)) =
          nnfTruthTable v (nnfToTokens G) :=
        nnfTruthTable_eq_of_eval_eq (funext (eval_nnfSimplify G))
      have hszG : (nnfSimplify G).leafSize ≤ G.leafSize := leafSize_nnfSimplify_le G
      suffices h : ∃ e ∈ buildMinNnfTableUpTo v cap (L + 1),
          e.tt = nnfTruthTable v (nnfToTokens (nnfSimplify G)) ∧
          e.leafSz ≤ (nnfSimplify G).leafSize by
        obtain ⟨e, he, htt, hsz⟩ := h
        exact ⟨e, he, htt.trans httG, hsz.trans hszG⟩
      rcases nnfSimplify_isConstOrNoConst G with ⟨c, hc⟩ | hcf
      · rw [hc]
        have he := buildMinNnfTableUpTo_one hv hcap ▸ mem_eraseDupsBy_minNnfBase_const v c
        exact ⟨_, mem_buildMinNnfTableUpTo_mono hcap le_rfl hL1 hLv he,
          (nnfTruthTable_const v c).symm, by simp⟩
      · have hHL : (nnfSimplify G).leafSize ≤ L + 1 := hszG.trans hGL
        generalize nnfSimplify G = H at hcf hHL ⊢
        rcases Nat.eq_or_lt_of_le hHL with hHeq | hHlt
        · by_cases hL0 : L = 0
          · subst hL0
            obtain ⟨i, neg, rfl⟩ :=
              DMFormula.IsConstOrNoConst.eq_lit_of_leafSize_eq_one (Or.inr hcf) hHeq
            have hmem_base : ⟨nnfTruthTable v (nnfToTokens (.lit i neg)), 1,
                nnfToTokens (.lit i neg)⟩ ∈ minNnfBase v :=
              List.mem_append_right _ (List.mem_flatMap.2 ⟨i.val, List.mem_range.2 i.isLt,
                by cases neg <;> simp [nnfToTokens]⟩)
            obtain ⟨e, he, hre⟩ := List.exists_mem_eraseDupsBy
              (r := fun a b : MinNnfEntry => decide (a.tt = b.tt)) hmem_base
            have he' : e ∈ buildMinNnfTableUpTo v cap 1 := buildMinNnfTableUpTo_one hv hcap ▸ he
            obtain ⟨_, _, _, hGe, hle1, _⟩ := validMinEntry_buildMinNnfTableUpTo le_rfl e he'
            exact ⟨e, he', hre.elim (fun h => h ▸ rfl) (fun h => (of_decide_eq_true h).symm),
              by simp; omega⟩
          · have hL1' : 1 ≤ L := Nat.pos_of_ne_zero hL0
            have hbin : ∀ (isOr : Bool) (A B : DMFormula v),
                A.NoConst → B.NoConst → A.leafSize + B.leafSize = L + 1 →
                ∃ e ∈ buildMinNnfTableUpTo v cap (L + 1),
                  e.tt = nnfTruthTable v (nnfToTokens (if isOr then A.or B else A.and B)) ∧
                  e.leafSz ≤ (if isOr then A.or B else A.and B).leafSize := by
              intro isOr A B hAcf hBcf hsum
              have hA1 := hAcf.one_le_leafSize
              have hB1 := hBcf.one_le_leafSize
              obtain ⟨e₁, he₁, htt₁, hsz₁⟩ := ih hL1' (by omega) A (by omega)
              obtain ⟨e₂, he₂, htt₂, hsz₂⟩ := ih hL1' (by omega) B (by omega)
              obtain ⟨G₁, _, httG₁, hG₁sz, _, _⟩ := validMinEntry_buildMinNnfTableUpTo hL1' e₁ he₁
              obtain ⟨G₂, _, httG₂, hG₂sz, _, _⟩ := validMinEntry_buildMinNnfTableUpTo hL1' e₂ he₂
              have hAB_tt : nnfTruthTable v (nnfToTokens (if isOr then G₁.or G₂ else G₁.and G₂)) =
                  nnfTruthTable v (nnfToTokens (if isOr then A.or B else A.and B)) := by
                cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte]
                · rw [← ttAnd_nnfTruthTable, ← ttAnd_nnfTruthTable, ← httG₁, ← httG₂, htt₁, htt₂]
                · rw [← ttOr_nnfTruthTable, ← ttOr_nnfTruthTable, ← httG₁, ← httG₂, htt₁, htt₂]
              by_cases hstrict : e₁.leafSz + e₂.leafSz < L + 1
              · obtain ⟨e, he, htt, hsz⟩ := ih hL1' (by omega)
                  (if isOr then G₁.or G₂ else G₁.and G₂) (by cases isOr <;> simp <;> omega)
                exact ⟨e, mem_buildMinNnfTableUpTo_mono hcap hL1' (Nat.le_succ L) hLv he,
                  htt.trans hAB_tt, hsz.trans (by cases isOr <;> simp <;> omega)⟩
              · let cand : MinNnfEntry := if isOr then
                  ⟨ttOr e₁.tt e₂.tt, L + 1, ⟨5, 0⟩ :: e₁.toks ++ e₂.toks⟩
                else ⟨ttAnd e₁.tt e₂.tt, L + 1, ⟨4, 0⟩ :: e₁.toks ++ e₂.toks⟩
                have hcand : cand ∈ minNnfLevelCandidates (buildMinNnfTableUpTo v cap L) (L + 1) :=
                  List.mem_flatMap.2 ⟨e₁.leafSz, List.mem_range.2 (by omega), by
                    rw [ite_eq_right (by omega)]
                    exact List.mem_flatMap.2 ⟨e₁, List.mem_filter.2 ⟨he₁, by simp⟩,
                      List.mem_flatMap.2 ⟨e₂, List.mem_filter.2 ⟨he₂, by simp; omega⟩,
                        by cases isOr <;> simp [cand]⟩⟩⟩
                obtain ⟨e, he, htt, hsz⟩ :=
                  exists_mem_buildMinNnfTableUpTo_of_cand hcap hL1' (by omega) hcand
                refine ⟨e, he, htt.trans ?_, by cases isOr <;> simp <;> omega⟩
                cases isOr <;> simp only [cand, Bool.false_eq_true, ↓reduceIte]
                · rw [htt₁, htt₂, ttAnd_nnfTruthTable]
                · rw [htt₁, htt₂, ttOr_nnfTruthTable]
            cases H with
            | const _ => exact hcf.elim
            | lit _ _ => simp at hHeq; omega
            | and A B => exact hbin false A B hcf.1 hcf.2 (by simpa using hHeq)
            | or A B => exact hbin true A B hcf.1 hcf.2 (by simpa using hHeq)
        · have hL1' : 1 ≤ L := by have := hcf.one_le_leafSize; omega
          obtain ⟨e, he, htt, hsz⟩ := ih hL1' (by omega) H (by omega)
          exact ⟨e, mem_buildMinNnfTableUpTo_mono hcap hL1' (Nat.le_succ L) hLv he, htt, hsz⟩
  exact hcomplete v hv le_rfl

private theorem find?_buildMinNnfTable_eq_some {v cap : ℕ} {e : MinNnfEntry} {tt : List Bool}
    (he_mem : e ∈ buildMinNnfTable v cap) (he_tt : e.tt = tt) :
    (buildMinNnfTable v cap).find? (fun e' => decide (e'.tt = tt)) = some e := by
  have hnd : ((buildMinNnfTable v cap).map (·.tt)).Nodup :=
    nodup_map_tt_buildMinNnfTableUpTo v cap v
  cases hf : (buildMinNnfTable v cap).find? (fun e' => decide (e'.tt = tt)) with
  | none => exact absurd (decide_eq_true he_tt) (by simpa using List.find?_eq_none.1 hf e he_mem)
  | some e' =>
    have he'_mem := List.mem_of_find?_eq_some hf
    have he'_tt : e'.tt = e.tt :=
      (of_decide_eq_true (List.find?_eq_some_iff_append.1 hf).1).trans he_tt.symm
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.1 he'_mem
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.1 he_mem
    have hi : i₁ = i₂ :=
      congrArg (fun k : Fin ((buildMinNnfTable v cap).map (·.tt)).length => k.val) <|
        List.nodup_iff_injective_getElem.1 hnd
          (a₁ := ⟨i₁, by simp [hi₁]⟩) (a₂ := ⟨i₂, by simp [hi₂]⟩) (by simpa using he'_tt)
    subst hi; rfl

/-- Token-level variable renaming along `f` agrees with `nnfToTokens (nnfRename σ F)`. -/
theorem nnfToTokens_rename_eq {n m : ℕ} (σ : Fin n → Fin m) (F : DMFormula n)
    (f : ℕ → ℕ) (hf : ∀ i : Fin n, F.occ i ≠ 0 → f i.val = (σ i).val) :
    (nnfToTokens F).map (fun t => if t.tag = 0 || t.tag = 1 then ⟨t.tag, f t.varIdx⟩ else t) =
      nnfToTokens (nnfRename σ F) := by
  induction F with
  | const c => cases c <;> rfl
  | lit i p =>
    have hi := hf i (by simp)
    cases p <;> simp [nnfToTokens, nnfRename, hi]
  | and _ _ ihA ihB | or _ _ ihA ihB =>
    simp only [nnfToTokens, List.cons_append, List.map_cons, List.map_append, nnfRename]
    rw [ihA fun i hi => hf i (by simp only [DMFormula.occ_and, DMFormula.occ_or]; omega),
      ihB fun i hi => hf i (by simp only [DMFormula.occ_and, DMFormula.occ_or]; omega)]; rfl

theorem occ_eq_zero_of_not_mem_vars {n : ℕ} {F : DMFormula n} {i : Fin n}
    (hi : i.val ∉ varsOfNnfToks (nnfToTokens F)) : F.occ i = 0 := by
  induction F with
  | const _ => rfl
  | lit j p =>
    simp only [DMFormula.occ_lit]
    split_ifs with hji
    · subst hji
      exfalso; apply hi; rw [mem_varsOfNnfToks_iff]
      cases p
      · exact ⟨⟨1, j.val⟩, by simp [nnfToTokens], Or.inr rfl, rfl⟩
      · exact ⟨⟨0, j.val⟩, by simp [nnfToTokens], Or.inl rfl, rfl⟩
    · rfl
  | and A B ihA ihB | or A B ihA ihB =>
    have hsub : ∀ {X : DMFormula n}, (∀ t ∈ nnfToTokens X, t ∈ nnfToTokens A ∨ t ∈ nnfToTokens B) →
        i.val ∉ varsOfNnfToks (nnfToTokens X) := fun hX hmem => by
      obtain ⟨t, ht, htag, hv⟩ := mem_varsOfNnfToks_iff.1 hmem
      exact hi <| mem_varsOfNnfToks_iff.2 ⟨t, by
        rcases hX t ht with h | h <;> simp [nnfToTokens, h], htag, hv⟩
    simp only [DMFormula.occ_and, DMFormula.occ_or, ihA (hsub fun _ h => Or.inl h),
      ihB (hsub fun _ h => Or.inr h)]

/-- The Boolean formula size of `F.eval` is bounded by `F.leafSize`. -/
theorem formulaSize_eval_le_dm {n : ℕ} (F : DMFormula n) :
    Boolean.formulaSize F.eval ≤ F.leafSize := by
  rw [← DMFormula.leafSize_toFormula F]
  exact formulaSize_le fun x => DMFormula.eval_toFormula F x

private theorem leafSizeIn_toFormula_eq_sum {n : ℕ} (S : Finset (Fin n)) (F : DMFormula n) :
    F.toFormula.leafSizeIn S = ∑ i ∈ S, F.occ i := by
  induction F with
  | const _ => simp [DMFormula.toFormula]
  | lit j p =>
    have h1 : (DMFormula.lit j p).toFormula.leafSizeIn S = if j ∈ S then 1 else 0 := by
      cases p <;> simp [DMFormula.toFormula]
    rw [h1]; simp only [DMFormula.occ_lit]; rw [Finset.sum_ite_eq S j]
  | and _ _ ihA ihB | or _ _ ihA ihB =>
    simp only [DMFormula.toFormula, Formula.leafSizeIn_and, Formula.leafSizeIn_or,
      ihA, ihB, DMFormula.occ_and, DMFormula.occ_or, Finset.sum_add_distrib]

private theorem occ_eq_zero_of_leafSizeIn_eq {n : ℕ} {S : Finset (Fin n)}
    {F : DMFormula n} (h : F.toFormula.leafSizeIn S = F.leafSize)
    {i : Fin n} (hi : i ∉ S) : F.occ i = 0 := by
  rw [leafSizeIn_toFormula_eq_sum, ← F.sum_occ_eq_leafSize] at h
  have hcompl : ∑ j ∈ Sᶜ, F.occ j = 0 := by
    have := Finset.sum_add_sum_compl S (fun j => F.occ j); omega
  exact Finset.sum_eq_zero_iff.1 hcompl i (Finset.mem_compl.2 hi)

theorem dependsOn_nnf_of_occ_zero {n : ℕ} {S : Finset (Fin n)} {F : DMFormula n}
    (h : ∀ i : Fin n, i ∉ S → F.occ i = 0) : DependsOn F.eval S := by
  intro x y hxy
  induction F with
  | const _ => simp
  | lit j _ =>
    simp only [DMFormula.eval_lit]
    by_cases hj : j ∈ S
    · rw [hxy j hj]
    · have := h j hj; simp at this
  | and _ _ ihA ihB | or _ _ ihA ihB =>
    simp only [DMFormula.eval_and, DMFormula.eval_or]
    rw [ihA (fun i hi => by
        have := h i hi; simp only [DMFormula.occ_and, DMFormula.occ_or] at this; omega),
      ihB (fun i hi => by
        have := h i hi; simp only [DMFormula.occ_and, DMFormula.occ_or] at this; omega)]

/-- **Exact small-subformula canonicalization theorem**: for `(2 * v + 5) ^ (2 * v + 1) ≤ cap` and
any `G : DMFormula n` with `G.leafSize ≤ v`, looking up `nnfToTokens G` in `buildMinNnfTable v cap`
returns a constant or constant-free `DMFormula n` computing `G.eval` with **exact** minimum leaf
size `Boolean.formulaSize G.eval`, mentioning only variables already in
`varsOfNnfToks (nnfToTokens G)`. -/
theorem canonWithTable_spec {n v cap : ℕ}
    (hcap : (2 * v + 5) ^ (2 * v + 1) ≤ cap) (G : DMFormula n) (hGv : G.leafSize ≤ v) :
    ∃ H : DMFormula n,
      canonWithTable v (buildMinNnfTable v cap) (nnfToTokens G) = nnfToTokens H ∧
      canonLeafSize v (buildMinNnfTable v cap) (nnfToTokens G) = Boolean.formulaSize G.eval ∧
      H.eval = G.eval ∧
      H.leafSize = Boolean.formulaSize G.eval ∧
      H.IsConstOrNoConst ∧
      ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ varsOfNnfToks (nnfToTokens G) := by
  set vs := varsOfNnfToks (nnfToTokens G) with hvs_def
  have hvs_len : vs.length ≤ v :=
    ((length_varsOfNnfToks_le (nnfToTokens G)).trans_eq (leafCountToks_nnfToTokens G)).trans hGv
  by_cases hvs_emp : vs = []
  · have hG0 : G.leafSize = 0 := G.sum_occ_eq_leafSize.symm.trans <|
      Finset.sum_eq_zero fun i _ => occ_eq_zero_of_not_mem_vars
        ((hvs_def.symm.trans hvs_emp).symm ▸ List.not_mem_nil)
    obtain ⟨c, hc⟩ := (nnfSimplify_isConstOrNoConst G).leafSize_eq_zero_iff.1
      (Nat.le_zero.1 ((leafSize_nnfSimplify_le G).trans_eq hG0))
    have hGev : G.eval = fun _ => c := funext fun x => (eval_nnfSimplify G x).symm.trans (hc ▸ rfl)
    have hren : renameNnfToks vs (nnfToTokens G) = nnfToTokens G :=
      (List.map_congr_left fun t ht => by
        have hnot : (t.tag = 0 || t.tag = 1) = false := Bool.eq_false_iff.2 fun h =>
          List.not_mem_nil ((hvs_def.symm.trans hvs_emp) ▸ mem_varsOfNnfToks_iff.2
            ⟨t, ht, by simpa only [Bool.or_eq_true, decide_eq_true_eq] using h, rfl⟩)
        simp [renameTok, hnot]).trans (List.map_id _)
    have htt : nnfTruthTable v (nnfToTokens G) = List.replicate (2 ^ v) c := by
      rw [nnfTruthTable, ← BitString.length_enumList v, List.map_eq_replicate_iff]
      exact fun a _ => by rw [evalNnfToks_eq G (fun i => a.getD i.val false) a (fun _ => rfl), hGev]
    have hfind := find?_buildMinNnfTable_eq_some (mem_buildMinNnfTable_const hcap c) htt.symm
    refine ⟨.const c, ?_,
      by simp only [canonLeafSize, ← hvs_def, hren, hfind, hGev, formulaSize_const],
      hGev.symm, by simp [hGev, formulaSize_const], Or.inl ⟨c, rfl⟩, fun _ hi => by simp at hi⟩
    simp only [canonWithTable, ← hvs_def, hren, hfind]
    cases c <;> rfl
  · obtain ⟨v0, _, hvs_cons⟩ := List.exists_cons_of_ne_nil hvs_emp
    have hv : 1 ≤ v := by rw [hvs_cons] at hvs_len; simp at hvs_len; omega
    let locMap : Fin n → Fin v := fun i =>
      if h : vs.idxOf i.val < v then ⟨vs.idxOf i.val, h⟩ else ⟨0, hv⟩
    have hlocMap_mem (i : Fin n) (hi : i.val ∈ vs) : (locMap i).val = vs.idxOf i.val := by
      simp [locMap, (List.idxOf_lt_length_of_mem hi).trans_le hvs_len]
    let Gloc : DMFormula v := nnfRename locMap G
    have hGloc_toks : renameNnfToks vs (nnfToTokens G) = nnfToTokens Gloc :=
      nnfToTokens_rename_eq locMap G (fun idx => vs.idxOf idx) fun i hi =>
        (hlocMap_mem i (by_contra fun hnot => hi (occ_eq_zero_of_not_mem_vars hnot))).symm
    have hv0_lt : v0 < n :=
      mem_varsOfNnfToks_of_nnfToTokens ((hvs_def.symm.trans hvs_cons).symm ▸ List.mem_cons_self ..)
    let globMap : Fin v → Fin n := fun j => if h : j.val < vs.length then
      ⟨vs[j.val], mem_varsOfNnfToks_of_nnfToTokens (List.getElem_mem h)⟩ else ⟨v0, hv0_lt⟩
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val ∈ vs
    have hG_dep : DependsOn G.eval S := dependsOn_nnf_of_occ_zero fun i hi =>
      occ_eq_zero_of_not_mem_vars (by simpa [S, ← hvs_def] using hi)
    have hpull (F : DMFormula v) (hF : F.eval = Gloc.eval) : (nnfRename globMap F).eval = G.eval :=
      funext fun x => (eval_nnfRename _ _ _).trans <| (congrFun hF _).trans <|
        (eval_nnfRename _ _ _).trans <| hG_dep fun i hi => congrArg x <| Fin.ext <| by
          have himem : i.val ∈ vs := by simpa [S] using hi
          simp [globMap, hlocMap_mem i himem, List.idxOf_lt_length_of_mem himem]
    obtain ⟨Fmin, hFmin_comp, hFmin_sz⟩ := exists_computes_leafSize_eq G.eval
    let Mloc : DMFormula v := nnfRename locMap (DMFormula.ofFormula Fmin)
    have hMloc_sz : Mloc.leafSize ≤ Boolean.formulaSize G.eval :=
      (leafSize_nnfRename _ _).trans_le ((DMFormula.leafSize_ofFormula_le Fmin).trans_eq hFmin_sz)
    have hMloc_ev : Mloc.eval = Gloc.eval := funext fun y =>
      (eval_nnfRename _ _ y).trans <|
        (DMFormula.eval_ofFormula Fmin _).trans <| (hFmin_comp _).trans (eval_nnfRename _ _ y).symm
    obtain ⟨e, he_mem, he_tt, he_sz⟩ := exists_mem_buildMinNnfTable_le hv hcap Mloc
      (hMloc_sz.trans ((formulaSize_eval_le_dm G).trans hGv))
    have he_tt_Gloc := he_tt.trans (nnfTruthTable_eq_of_eval_eq hMloc_ev)
    obtain ⟨Ge, hGe_tok, hGe_tt, hGe_sz, _, hGe_cf⟩ :=
      validMinEntry_buildMinNnfTableUpTo hv e he_mem
    have hGe_ev_Gloc := eval_eq_of_nnfTruthTable_eq (hGe_tt.symm.trans he_tt_Gloc)
    have hH_ev : (nnfRename globMap Ge).eval = G.eval := hpull Ge hGe_ev_Gloc
    have hGe_sz_eq : Ge.leafSize = Boolean.formulaSize G.eval :=
      le_antisymm (by omega) ((hH_ev ▸ formulaSize_eval_le_dm _).trans_eq (leafSize_nnfRename _ _))
    let Sloc : Finset (Fin v) := Finset.univ.filter fun j : Fin v => j.val < vs.length
    have hGe_inSloc : Ge.toFormula.leafSizeIn Sloc = Ge.leafSize := by
      have hGloc_dep : DependsOn Gloc.eval Sloc := fun _ _ hy => (eval_nnfRename _ _ _).trans <|
        (hG_dep fun i hi => hy (locMap i) (by
          have him : i.val ∈ vs := by simpa [S] using hi
          simp [Sloc, hlocMap_mem i him, List.idxOf_lt_length_of_mem him])).trans
        (eval_nnfRename _ _ _).symm
      have hGe_min : Ge.leafSize = Boolean.formulaSize Gloc.eval := le_antisymm (by
        obtain ⟨F1, hF1c, hF1sz⟩ := exists_computes_leafSize_eq Gloc.eval
        have hKc := hpull (DMFormula.ofFormula F1) (funext fun y =>
          (DMFormula.eval_ofFormula F1 y).trans (hF1c y))
        exact hGe_sz_eq ▸ (hKc ▸ formulaSize_eval_le_dm _).trans ((leafSize_nnfRename _ _).trans_le
          ((DMFormula.leafSize_ofFormula_le F1).trans_eq hF1sz)))
        (hGe_ev_Gloc ▸ formulaSize_eval_le_dm Ge)
      simpa only [DMFormula.leafSize_toFormula] using leafSizeIn_eq_leafSize_of_dependsOn hGloc_dep
        (F := Ge.toFormula)
        (fun y => (DMFormula.eval_toFormula Ge y).trans (congrFun hGe_ev_Gloc y))
        ((DMFormula.leafSize_toFormula Ge).trans hGe_min)
    have hGe_vars_lt (j : Fin v) (hj : Ge.occ j ≠ 0) : j.val < vs.length :=
      by_contra fun h => hj (occ_eq_zero_of_leafSizeIn_eq hGe_inSloc (by simp [Sloc, h]))
    have hfind := find?_buildMinNnfTable_eq_some he_mem he_tt_Gloc
    refine ⟨nnfRename globMap Ge, ?_,
      by simp only [canonLeafSize, ← hvs_def, hGloc_toks, hfind, hGe_sz, hGe_sz_eq],
      hH_ev, (leafSize_nnfRename globMap Ge).trans hGe_sz_eq,
      isConstOrNoConst_nnfRename globMap hGe_cf, fun i hi => ?_⟩
    · simp only [canonWithTable, ← hvs_def, hGloc_toks, hfind, hGe_tok]
      exact nnfToTokens_rename_eq globMap Ge (fun idx => vs.getD idx 0) fun j hj => by
        simp [globMap, hGe_vars_lt j hj, List.getD_eq_getElem?_getD]
    · obtain ⟨j, rfl, hj⟩ := exists_of_occ_nnfRename_ne_zero globMap hi
      simp [globMap, hGe_vars_lt j hj]

private theorem mkBinNnfToks_bounds (isOr : Bool) {M : ℕ}
    (hM : (if isOr then 11 else 9) ≤ M)
    {a b : List NnfTok}
    (ha : ∀ t ∈ a, (encNnfTok t).length ≤ M) (hb : ∀ t ∈ b, (encNnfTok t).length ≤ M) :
    let res := if isOr then mkOrNnfToks a b else mkAndNnfToks a b
    res.length ≤ a.length + b.length + 1 ∧ ∀ t ∈ res, (encNnfTok t).length ≤ M := by
  have hconst : ∀ tag ≤ (if isOr then 5 else 4), (encNnfTok ⟨tag, 0⟩).length ≤ M := fun tag ht => by
    rw [length_encNnfTok]; simp only [Nat.size_zero]
    cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht hM <;> omega
  cases isOr <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mkAndNnfToks, mkOrNnfToks] at hconst ⊢ <;>
  · refine ⟨by
      split_ifs <;>
        (try simp only [List.length_cons, List.length_nil, List.length_append]) <;> omega,
      fun t ht => ?_⟩
    split_ifs at ht
    · exact (List.mem_singleton.1 ht) ▸ hconst _ (by decide)
    · exact hb t ht
    · exact (List.mem_singleton.1 ht) ▸ hconst _ (by decide)
    · exact ha t ht
    · rcases List.mem_cons.1 ht with rfl | ht'
      · exact hconst _ (by decide)
      · exact (List.mem_append.1 ht').elim (ha t) (hb t)

theorem simplifyNnfStep_bounds (l : List NnfTok) {M : ℕ}
    (hl : ∀ t ∈ l, (encNnfTok t).length ≤ M) :
    ∀ (stk : List (List NnfTok)),
      (∀ a ∈ stk, ∀ t ∈ a, (encNnfTok t).length ≤ M) →
      let res := l.foldl simplifyNnfStep stk
      res.length ≤ stk.length + l.length ∧
      (res.map List.length).sum ≤ (stk.map List.length).sum + l.length ∧
      ∀ a ∈ res, ∀ t ∈ a, (encNnfTok t).length ≤ M := by
  induction l with
  | nil => intro stk htok; exact ⟨le_rfl, le_rfl, htok⟩
  | cons tok rest ih =>
    intro stk htok
    have hstep : (simplifyNnfStep stk tok).length ≤ stk.length + 1 ∧
        ((simplifyNnfStep stk tok).map List.length).sum ≤ (stk.map List.length).sum + 1 ∧
        ∀ a ∈ simplifyNnfStep stk tok, ∀ t ∈ a, (encNnfTok t).length ≤ M := by
      have hbin : ∀ (isOr : Bool), (if isOr then 11 else 9) ≤ M →
          let next := match stk with
            | a :: b :: r' => (if isOr then mkOrNnfToks a b else mkAndNnfToks a b) :: r'
            | _ => stk
          next.length ≤ stk.length + 1 ∧
          (next.map List.length).sum ≤ (stk.map List.length).sum + 1 ∧
          ∀ c ∈ next, ∀ t ∈ c, (encNnfTok t).length ≤ M := fun isOr hM => by
        cases stk with
        | nil => exact ⟨Nat.le_succ _, Nat.le_succ _, htok⟩
        | cons a r =>
          cases r with
          | nil => exact ⟨Nat.le_succ _, Nat.le_succ _, htok⟩
          | cons b r' =>
            obtain ⟨hlen, htok'⟩ := mkBinNnfToks_bounds isOr hM
              (htok a (List.mem_cons_self ..))
              (htok b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            refine ⟨by simp, by simp only [List.map_cons, List.sum_cons]; omega,
              fun c hc t ht => ?_⟩
            rcases List.mem_cons.1 hc with rfl | hc'
            · exact htok' t ht
            · exact htok c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc')) t ht
      have htok_len := hl tok (List.mem_cons_self ..)
      rw [length_encNnfTok] at htok_len
      unfold simplifyNnfStep
      split_ifs with h4 h5
      · exact hbin false (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      · exact hbin true (by simp only [↓reduceIte]; omega)
      · refine ⟨by simp, by simp; omega, fun c hc t ht => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hc'
        · exact (List.mem_singleton.1 ht) ▸ hl tok (List.mem_cons_self ..)
        · exact htok c hc' t ht
    obtain ⟨h1, h2, h3⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (simplifyNnfStep stk tok) hstep.2.2
    exact ⟨by simp only [List.foldl_cons, List.length_cons]; omega,
      by simp only [List.foldl_cons, List.length_cons]; omega, h3⟩

theorem length_simplifyNnfToks_le (toks : List NnfTok) :
    (simplifyNnfToks toks).length ≤ max 1 toks.length := by
  unfold simplifyNnfToks
  set B := listMax (fun t => (encNnfTok t).length) toks
  obtain ⟨_, h2, _⟩ := simplifyNnfStep_bounds toks.reverse (M := B)
    (fun t ht => le_listMax (f := fun t => (encNnfTok t).length) (List.mem_reverse.1 ht))
    [] (fun _ h => by simp at h)
  cases h : toks.reverse.foldl simplifyNnfStep [] with
  | nil => simp
  | cons a rest =>
    rw [h] at h2
    simp only [List.headD_cons, List.map_cons, List.sum_cons, List.length_reverse,
      List.map_nil, List.sum_nil, Nat.zero_add] at h2 ⊢
    omega

theorem mem_simplifyNnfToks_enc_le (toks : List NnfTok) {M : ℕ}
    (hM : ∀ t ∈ toks, (encNnfTok t).length ≤ M) :
    ∀ t ∈ simplifyNnfToks toks, (encNnfTok t).length ≤ max 5 M := by
  obtain ⟨_, _, h3⟩ := simplifyNnfStep_bounds toks.reverse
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
    exact (h3 a (hfd ▸ List.mem_cons_self ..) t ht).trans (le_max_right 5 M)

end Cslib.Circuits.Boolean.TalSubcubicSharpSAT
