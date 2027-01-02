/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Logics.SecondOrder.GraphMSO.Interpret
public import CslibFrontier.Logics.SecondOrder.TreeMSO.FlatDFTA
public import CslibFrontier.Logics.SecondOrder.TreeMSO.ToRegular
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Tactic.Ring

/-!
# Computable Structural Compilation of `TreeMSO` and `MSO₂` to Flat Binary DFTAs

This module equips `ParseAlpha w` and `extAlphabet A m n` with canonical `EnumRankedAlphabet`
instances (reusing `Cslib.BitString.equivFin`), builds a 100% computable structural compiler from
monadic second-order logic over binary finite ranked trees (`Cslib.Logic.TreeMSO.Formula`) to
`Cslib.Logic.TreeMSO.FlatBinaryDFTA` with explicit elementary-tower state-count bounds, and
composes it with the `MSO₂`-to-`TreeMSO` interpretation in
`CslibFrontier.Logics.SecondOrder.GraphMSO.Interpret` to compile `MSO₂` and `MSO₁` graph sentences
over width-`w` boundaried parse trees [ThatcherWright1968], [Thomas1997], [ComonEtAl2008],
[Courcelle1990], [CourcelleEngelfriet2012, Theorem 6.3].

## Main definitions

* `Cslib.Logic.TreeMSO.EnumRankedAlphabet.instParseAlpha`,
  `Cslib.Logic.TreeMSO.EnumRankedAlphabet.instExtAlphabet`: canonical computable arity-partitioned
  symbol enumerations for `ParseAlpha w` and `extAlphabet A m n`.
* `Cslib.Logic.TreeMSO.towerBound`: elementary tower-of-twos upper bound `2 ↑↑ h` with top `b`.
* `Cslib.Logic.TreeMSO.compileCore`, `Cslib.Logic.TreeMSO.compileTreeMSO`,
  `Cslib.Logic.TreeMSO.compileSentence`: 100% computable exposed structural compilers from
  `TreeMSO.Formula` and `TreeMSO.Sentence` to `FlatBinaryDFTA`.
* `Cslib.Logic.GraphMSO.compileMSO2DFTA`, `Cslib.Logic.GraphMSO.compileMSO1DFTA`: computable
  exposed compilers from width-`w` `MSO₂` and `MSO₁` graph sentences to `FlatBinaryDFTA`.

## Main results

* `Cslib.Logic.TreeMSO.eval_compileCore_iff`,
  `Cslib.Logic.TreeMSO.compileTreeMSO_eval_iff`,
  `Cslib.Logic.TreeMSO.compileSentence_eval_iff`,
  `Cslib.Logic.TreeMSO.numStates_compileCore_le`,
  `Cslib.Logic.TreeMSO.numStates_compileTreeMSO_le`,
  `Cslib.Logic.TreeMSO.numStates_compileSentence_le`,
  `Cslib.Logic.GraphMSO.eval_compileMSO2DFTA_iff`,
  `Cslib.Logic.GraphMSO.eval_compileMSO1DFTA_iff`,
  `Cslib.Logic.GraphMSO.numStates_compileMSO2DFTA_le`,
  `Cslib.Logic.GraphMSO.numStates_compileMSO1DFTA_le`.

## References

* [H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison, M. Tommasi,
  *Tree Automata Techniques and Applications*][ComonEtAl2008]
* [B. Courcelle, *The Monadic Second-Order Logic of Graphs. I. Recognizable Sets of Finite
  Graphs*][Courcelle1990]
* [B. Courcelle, J. Engelfriet, *Graph Structure and Monadic Second-Order Logic: A
  Language-Theoretic Approach*, Theorem 6.3][CourcelleEngelfriet2012]
* [J. W. Thatcher, J. B. Wright, *Generalized finite automata theory with an application to a
  decision problem of second-order logic*][ThatcherWright1968]
* [W. Thomas, *Languages, automata, and logic*][Thomas1997]
* Builds directly on in-repo modules by Christian Reitwiessner and Samuel Schlesinger
  (`CslibFrontier/Logics/SecondOrder/TreeMSO/ToRegular.lean`,
  `CslibFrontier/Logics/SecondOrder/TreeMSO/FlatDFTA.lean`, and
  `CslibFrontier/Logics/SecondOrder/GraphMSO/Interpret.lean`), by Samuel Schlesinger and
  Renfei Zhou (`CslibFrontier/Foundations/Data/BitString/Binary.lean` and
  `CslibFrontier/Foundations/Data/BitString/Basic.lean`, reusing `Cslib.BitString.equivFin` and
  `Cslib.BitString.testBit_equivFin`), by Christian Reitwiessner, Samuel Schlesinger, and
  Anton Kovsharov (`CslibFrontier/Foundations/Data/List/Counting.lean`), by Erik Demaine and
  Christian Reitwiessner (`CslibFrontier/Foundations/Data/List/RowMajor.lean`), and transitively
  on `CslibFrontier/Logics/SecondOrder/GraphMSO/ParseTree.lean` and
  `CslibFrontier/Computability/Automata/Tree/Basic.lean` (Edward Lockhart). In particular,
  `exists_map_lift_iff`, `compileCore_ex_step`, and `compileCore_exSet_step` adapt the private
  helpers `mem_image_extLanguage_iff`, `extLanguage_ex`, and `extLanguage_exSet` from
  `CslibFrontier/Logics/SecondOrder/TreeMSO/ToRegular.lean`.
-/

public section

namespace Cslib.Logic.TreeMSO

open Cslib.Automata.Tree Cslib.Logic.GraphMSO

/-! ### Canonical `EnumRankedAlphabet` instances for `ParseAlpha w` and `extAlphabet` -/

namespace EnumRankedAlphabet

/-- Rank-`0` symbols of `ParseAlpha w`. -/
@[expose] def parseSyms0 (w : ℕ) : List (ParseSym w) := [.leaf]

/-- Rank-`1` symbols of `ParseAlpha w`: `introVertex`, `introEdge`, and `forget`. -/
@[expose] def parseSyms1 (w : ℕ) : List (ParseSym w) :=
  ((List.finRange (w + 1)).map .introVertex) ++
    (((List.finRange (w + 1)).flatMap fun a =>
      (List.finRange (w + 1)).map fun b => .introEdge a b) ++
      ((List.finRange (w + 1)).map .forget))

/-- Rank-`2` symbols of `ParseAlpha w`. -/
@[expose] def parseSyms2 (w : ℕ) : List (ParseSym w) := [.join]

/-- Flat arity-bucket index for `ParseSym w`. -/
@[expose] def parseSymIdx {w : ℕ} : ParseSym w → ℕ
  | .leaf | .join => 0
  | .introVertex a => a.val
  | .introEdge a b => (w + 1) + (a.val * (w + 1) + b.val)
  | .forget a => (w + 1) + (w + 1) * (w + 1) + a.val

private theorem getElem?_parseSyms1 {w : ℕ} (f : ParseSym w) (hf : f.rank = 1) :
    (parseSyms1 w)[parseSymIdx f]? = some f := by
  have hedges : ((List.finRange (w + 1)).flatMap fun a =>
      (List.finRange (w + 1)).map fun b => (ParseSym.introEdge a b : ParseSym w)).length =
      (w + 1) * (w + 1) := by
    rw [List.length_flatMap_of_forall_length_eq (k := w + 1) (fun _ _ => by simp),
      List.length_finRange]
  cases f with
  | leaf | join => simp [ParseSym.rank] at hf
  | introVertex a =>
    rw [parseSyms1, parseSymIdx, List.getElem?_append_left (by simp [a.isLt])]
    simp [a.isLt]
  | introEdge a b =>
    rw [parseSyms1, parseSymIdx, List.getElem?_append_right (by simp), List.length_map,
      List.length_finRange, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by
        rw [hedges]
        exact List.mul_add_lt_sq a.isLt b.isLt),
      List.getElem?_flatMap_mul_add (List.finRange (w + 1)) _ (w + 1) (fun _ _ => by simp)
        (by simpa using a.isLt) b.isLt]
    simp [b.isLt]
  | forget a =>
    rw [parseSyms1, parseSymIdx,
      List.getElem?_append_right (by
        simp
        omega),
      List.length_map, List.length_finRange,
      show (w + 1) + (w + 1) * (w + 1) + a.val - (w + 1) = (w + 1) * (w + 1) + a.val by omega,
      List.getElem?_append_right (by
        rw [hedges]
        omega),
      hedges, Nat.add_sub_cancel_left]
    simp [a.isLt]

/-- Canonical `EnumRankedAlphabet` instance for `ParseAlpha w`. -/
instance instParseAlpha (w : ℕ) : EnumRankedAlphabet (ParseAlpha w) where
  rank_le_two f := by cases f <;> simp [ParseSym.rank]
  syms0 := parseSyms0 w
  syms1 := parseSyms1 w
  syms2 := parseSyms2 w
  symIdx := parseSymIdx
  getElem?_syms0 f hf := by
    cases f <;> simp [ParseSym.rank] at hf
    rfl
  getElem?_syms1 f hf := by exact getElem?_parseSyms1 f hf
  getElem?_syms2 f hf := by
    cases f <;> simp [ParseSym.rank] at hf
    rfl

/-- Lift a symbol list of `A` to `ExtSymbol A m n` in row-major `(symbol, vars, sets)` order. -/
@[expose] def extSyms {A : RankedAlphabet.{0}} (syms : List A.Symbol) (m n : ℕ) :
    List (ExtSymbol A m n) :=
  syms.flatMap fun s => (List.range (2 ^ m)).flatMap fun iv =>
    (List.range (2 ^ n)).map fun is =>
      ⟨s, fun i => iv.testBit i.val, fun j => is.testBit j.val⟩

/-- Flat arity-bucket index for `ExtSymbol A m n`, reusing `Cslib.BitString.equivFin`. -/
@[expose] def extSymIdx {A : RankedAlphabet.{0}} [EnumRankedAlphabet A] {m n : ℕ}
    (e : ExtSymbol A m n) : ℕ :=
  (symIdx e.symbol * 2 ^ m + (Cslib.BitString.equivFin m e.vars).val) * 2 ^ n +
    (Cslib.BitString.equivFin n e.sets).val

private theorem length_extSyms {A : RankedAlphabet.{0}} (syms : List A.Symbol) (m n : ℕ) :
    (extSyms syms m n).length = syms.length * (2 ^ m * 2 ^ n) :=
  List.length_flatMap_of_forall_length_eq (k := 2 ^ m * 2 ^ n) fun _ _ => by
    rw [List.length_flatMap_of_forall_length_eq (k := 2 ^ n) (fun _ _ => by simp),
      List.length_range]

private theorem getElem?_extSyms {A : RankedAlphabet.{0}} [EnumRankedAlphabet A]
    {syms : List A.Symbol} {m n : ℕ} (e : ExtSymbol A m n)
    (hget : syms[symIdx e.symbol]? = some e.symbol) :
    (extSyms syms m n)[extSymIdx e]? = some e := by
  obtain ⟨hi, hsym⟩ := List.getElem?_eq_some_iff.mp hget
  have hv := (Cslib.BitString.equivFin m e.vars).isLt
  have hst := (Cslib.BitString.equivFin n e.sets).isLt
  have hvars : (fun i : Fin m => (Cslib.BitString.equivFin m e.vars : ℕ).testBit i.val) =
      e.vars := funext fun i => Cslib.BitString.testBit_equivFin e.vars i
  have hsets : (fun j : Fin n => (Cslib.BitString.equivFin n e.sets : ℕ).testBit j.val) =
      e.sets := funext fun j => Cslib.BitString.testBit_equivFin e.sets j
  rw [show extSymIdx e = symIdx e.symbol * (2 ^ m * 2 ^ n) +
      ((Cslib.BitString.equivFin m e.vars).val * 2 ^ n +
        (Cslib.BitString.equivFin n e.sets).val) by
      dsimp [extSymIdx]
      ring,
    extSyms,
    List.getElem?_flatMap_mul_add syms _ (2 ^ m * 2 ^ n)
      (fun _ _ => by
        rw [List.length_flatMap_of_forall_length_eq (k := 2 ^ n) (fun _ _ => by simp),
          List.length_range])
      hi (Nat.mul_comm _ (2 ^ n) ▸ Nat.mul_add_lt_mul_of_lt_of_lt hv hst),
    List.getElem?_flatMap_mul_add (List.range (2 ^ m)) _ (2 ^ n) (fun _ _ => by simp)
      (by simp) hst, hsym]
  simp [hst, hvars, hsets]

/-- Canonical `EnumRankedAlphabet` instance for `extAlphabet A m n`. -/
instance instExtAlphabet (A : RankedAlphabet.{0}) [EnumRankedAlphabet A] (m n : ℕ) :
    EnumRankedAlphabet (extAlphabet A m n) where
  rank_le_two e := EnumRankedAlphabet.rank_le_two e.symbol
  syms0 := extSyms (syms0 (A := A)) m n
  syms1 := extSyms (syms1 (A := A)) m n
  syms2 := extSyms (syms2 (A := A)) m n
  symIdx := extSymIdx
  getElem?_syms0 e he := by exact getElem?_extSyms e (getElem?_syms0 e.symbol he)
  getElem?_syms1 e he := by exact getElem?_extSyms e (getElem?_syms1 e.symbol he)
  getElem?_syms2 e he := by exact getElem?_extSyms e (getElem?_syms2 e.symbol he)

/-- Zero-variable lifted symbols have the same flat arity-bucket index as in `A`. -/
@[simp, scoped grind =] theorem symIdx_extZero {A : RankedAlphabet.{0}} [EnumRankedAlphabet A]
    (s : A.Symbol) : symIdx (A := extAlphabet A 0 0) ⟨s, Fin.elim0, Fin.elim0⟩ = symIdx s := by
  change (symIdx s * 2 ^ 0 + (Cslib.BitString.equivFin 0 Fin.elim0).val) * 2 ^ 0 +
    (Cslib.BitString.equivFin 0 Fin.elim0).val = symIdx s
  simp

end EnumRankedAlphabet

/-! ### Elementary-tower bound and computable structural `TreeMSO` compiler -/

/-- Elementary tower-of-twos: `towerBound 0 b = b` and `towerBound (h + 1) b = 2 ^ towerBound h b`.
-/
@[expose] def towerBound : ℕ → ℕ → ℕ
  | 0, b => b
  | h + 1, b => 2 ^ towerBound h b

@[simp, scoped grind =] theorem towerBound_zero (b : ℕ) : towerBound 0 b = b := rfl

@[simp, scoped grind =] theorem towerBound_succ (h b : ℕ) :
    towerBound (h + 1) b = 2 ^ towerBound h b := rfl

/-- `b ≤ towerBound h b` for every height `h`. -/
theorem le_towerBound (h b : ℕ) : b ≤ towerBound h b := by
  induction h with
  | zero => exact le_rfl
  | succ _ ih => exact ih.trans (Nat.le_of_lt Nat.lt_two_pow_self)

/-- Monotonicity of `towerBound` in its top argument `b`. -/
theorem towerBound_mono_right {h b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    towerBound h b₁ ≤ towerBound h b₂ := by
  induction h with
  | zero => exact hb
  | succ _ ih => exact Nat.pow_le_pow_right Nat.two_pos ih

/-- Monotonicity of `towerBound` in its height argument `h`. -/
theorem towerBound_mono_left {h₁ h₂ b : ℕ} (hh : h₁ ≤ h₂) :
    towerBound h₁ b ≤ towerBound h₂ b := by
  induction hh with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_of_lt Nat.lt_two_pow_self)

private theorem towerBound_add_le (h : ℕ) {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) :
    towerBound h a + towerBound h b ≤ towerBound h (a + b) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    simp only [towerBound_succ]
    have ha' : 1 ≤ towerBound h a := (by omega : 1 ≤ a).trans (le_towerBound h a)
    have hb' : 1 ≤ towerBound h b := (by omega : 1 ≤ b).trans (le_towerBound h b)
    have hsum : 2 ^ towerBound h a + 2 ^ towerBound h b ≤
        2 ^ (max (towerBound h a) (towerBound h b) + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add (Nat.pow_le_pow_right Nat.two_pos (le_max_left _ _))
        (Nat.pow_le_pow_right Nat.two_pos (le_max_right _ _))
    exact hsum.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))

section Compiler

private theorem mem_preDropVar_iff {A : RankedAlphabet.{0}} {m n : ℕ} (e : ExtSymbol A m n)
    (f : ExtSymbol A (m + 1) n) :
    f ∈ [⟨e.symbol, Fin.snoc e.vars false, e.sets⟩, ⟨e.symbol, Fin.snoc e.vars true, e.sets⟩] ↔
      (ExtSymbol.dropVar A m n).toFun f = e := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, ExtSymbol.dropVar]
  refine ⟨fun h => by rcases h with rfl | rfl <;> apply ExtSymbol.ext <;> simp, fun h => ?_⟩
  subst h
  cases hb : f.vars (Fin.last m)
  · exact Or.inl (ExtSymbol.ext rfl (hb ▸ (Fin.snoc_init_self f.vars).symm) rfl)
  · exact Or.inr (ExtSymbol.ext rfl (hb ▸ (Fin.snoc_init_self f.vars).symm) rfl)

private theorem mem_preDropSet_iff {A : RankedAlphabet.{0}} {m n : ℕ} (e : ExtSymbol A m n)
    (f : ExtSymbol A m (n + 1)) :
    f ∈ [⟨e.symbol, e.vars, Fin.snoc e.sets false⟩, ⟨e.symbol, e.vars, Fin.snoc e.sets true⟩] ↔
      (ExtSymbol.dropSet A m n).toFun f = e := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, ExtSymbol.dropSet]
  refine ⟨fun h => by rcases h with rfl | rfl <;> apply ExtSymbol.ext <;> simp, fun h => ?_⟩
  subst h
  cases hb : f.sets (Fin.last n)
  · exact Or.inl (ExtSymbol.ext rfl rfl (hb ▸ (Fin.snoc_init_self f.sets).symm))
  · exact Or.inr (ExtSymbol.ext rfl rfl (hb ▸ (Fin.snoc_init_self f.sets).symm))

variable {A : RankedAlphabet.{0}} [EnumRankedAlphabet A]

/-- Core computable exposed compiler from `TreeMSO.Formula A m n` to `FlatBinaryDFTA` over
`extAlphabet A m n`, agreeing with `Formula.Realize` on all valid variable-marking trees. -/
@[expose] def compileCore : {m n : ℕ} → Formula A m n → FlatBinaryDFTA
  | m, n, .symbol f x =>
      FlatBinaryDFTA.forallLabelDFTA (extAlphabet A m n) fun e => !e.vars x || decide (e.symbol = f)
  | m, n, .child k x y =>
      FlatBinaryDFTA.existsChildDFTA (extAlphabet A m n) k.val (fun e => e.vars x)
        (fun e => e.vars y)
  | m, n, .eq x y =>
      FlatBinaryDFTA.forallLabelDFTA (extAlphabet A m n) fun e => e.vars x == e.vars y
  | m, n, .mem x X =>
      FlatBinaryDFTA.forallLabelDFTA (extAlphabet A m n) fun e => !e.vars x || e.sets X
  | m, n, .falsum => FlatBinaryDFTA.constDFTA (extAlphabet A m n) false
  | m, n, .imp φ ψ =>
      FlatBinaryDFTA.prod (extAlphabet A m n) (compileCore φ) (compileCore ψ) fun a b => !a || b
  | m, n, .ex φ =>
      (FlatBinaryDFTA.prod (extAlphabet A (m + 1) n)
        (FlatBinaryDFTA.existsUniqueLabelDFTA (extAlphabet A (m + 1) n)
          fun e => e.vars (Fin.last m))
        (compileCore φ) (· && ·)).projectPowerset
        (A := extAlphabet A (m + 1) n) (B := extAlphabet A m n)
        fun e =>
          [⟨e.symbol, Fin.snoc e.vars false, e.sets⟩, ⟨e.symbol, Fin.snoc e.vars true, e.sets⟩]
  | m, n, .exSet φ =>
      (compileCore φ).projectPowerset
        (A := extAlphabet A m (n + 1)) (B := extAlphabet A m n)
        fun e =>
          [⟨e.symbol, e.vars, Fin.snoc e.sets false⟩, ⟨e.symbol, e.vars, Fin.snoc e.sets true⟩]

/-- 100% computable exposed structural compiler from `TreeMSO.Formula A m n` to `FlatBinaryDFTA`.
-/
@[expose] def compileTreeMSO {m n : ℕ} (φ : Formula A m n) : FlatBinaryDFTA :=
  FlatBinaryDFTA.prod (extAlphabet A m n)
    ((List.finRange m).foldr
      (fun x acc => FlatBinaryDFTA.prod (extAlphabet A m n)
        (FlatBinaryDFTA.existsUniqueLabelDFTA (extAlphabet A m n) fun e => e.vars x)
        acc (· && ·))
      (FlatBinaryDFTA.constDFTA (extAlphabet A m n) true))
    (compileCore φ) (· && ·)

/-- 100% computable exposed structural compiler from `TreeMSO.Sentence A` directly to
`FlatBinaryDFTA`. -/
@[expose] def compileSentence (φ : Sentence A) : FlatBinaryDFTA := compileCore φ

/-- Well-formedness of `compileCore`. -/
theorem validFor_compileCore : ∀ {m n : ℕ} (φ : Formula A m n),
    (compileCore φ).ValidFor (extAlphabet A m n)
  | m, n, .symbol _ _ => FlatBinaryDFTA.validFor_forallLabelDFTA (extAlphabet A m n) _
  | m, n, .child _ _ _ => FlatBinaryDFTA.validFor_existsChildDFTA (extAlphabet A m n) _ _ _
  | m, n, .eq _ _ => FlatBinaryDFTA.validFor_forallLabelDFTA (extAlphabet A m n) _
  | m, n, .mem _ _ => FlatBinaryDFTA.validFor_forallLabelDFTA (extAlphabet A m n) _
  | m, n, .falsum => FlatBinaryDFTA.validFor_constDFTA (extAlphabet A m n) false
  | _, _, .imp φ ψ => FlatBinaryDFTA.validFor_prod (validFor_compileCore φ).1
      (validFor_compileCore ψ).1 _
  | m, n, .ex φ => FlatBinaryDFTA.validFor_projectPowerset (FlatBinaryDFTA.validFor_prod
      (A := extAlphabet A (m + 1) n)
      (FlatBinaryDFTA.validFor_existsUniqueLabelDFTA (extAlphabet A (m + 1) n) _).1
      (validFor_compileCore φ).1 _).1 _
  | _, _, .exSet φ => FlatBinaryDFTA.validFor_projectPowerset (validFor_compileCore φ).1 _

private theorem validFor_validFold (m n : ℕ) (xs : List (Fin m)) :
    (xs.foldr
      (fun x acc => FlatBinaryDFTA.prod (extAlphabet A m n)
        (FlatBinaryDFTA.existsUniqueLabelDFTA (extAlphabet A m n) fun e => e.vars x)
        acc (· && ·))
      (FlatBinaryDFTA.constDFTA (extAlphabet A m n) true)).ValidFor (extAlphabet A m n) := by
  induction xs with
  | nil => exact FlatBinaryDFTA.validFor_constDFTA (extAlphabet A m n) true
  | cons _ _ ih =>
    exact FlatBinaryDFTA.validFor_prod
      (FlatBinaryDFTA.validFor_existsUniqueLabelDFTA (extAlphabet A m n) _).1 ih.1 _

/-- Well-formedness of `compileTreeMSO`. -/
theorem validFor_compileTreeMSO {m n : ℕ} (φ : Formula A m n) :
    (compileTreeMSO φ).ValidFor (extAlphabet A m n) :=
  FlatBinaryDFTA.validFor_prod (validFor_validFold m n (List.finRange m)).1
    (validFor_compileCore φ).1 _

/-- Well-formedness of `compileSentence`. -/
theorem validFor_compileSentence (φ : Sentence A) : (compileSentence φ).ValidFor A := by
  have h := validFor_compileCore φ
  have hl : ∀ l : List A.Symbol, (EnumRankedAlphabet.extSyms l 0 0).length = l.length := fun l => by
    rw [EnumRankedAlphabet.length_extSyms]
    simp
  exact ⟨h.1, h.2.1.trans (hl _), h.2.2.1.trans (hl _), h.2.2.2.trans (hl _)⟩

private theorem eval_validFold_iff {m n : ℕ} (u : RTree (extAlphabet A m n)) :
    ((List.finRange m).foldr
      (fun x acc => FlatBinaryDFTA.prod (extAlphabet A m n)
        (FlatBinaryDFTA.existsUniqueLabelDFTA (extAlphabet A m n) fun e => e.vars x)
        acc (· && ·))
      (FlatBinaryDFTA.constDFTA (extAlphabet A m n) true)).eval u = true ↔
      ∃ v : Fin m → u.Pos, ∀ (p : u.Pos) (x : Fin m), (u.label p).vars x = true ↔ v x = p := by
  have hfold : ∀ xs : List (Fin m),
      (xs.foldr
        (fun x acc => FlatBinaryDFTA.prod (extAlphabet A m n)
          (FlatBinaryDFTA.existsUniqueLabelDFTA (extAlphabet A m n) fun e => e.vars x)
          acc (· && ·))
        (FlatBinaryDFTA.constDFTA (extAlphabet A m n) true)).eval u = true ↔
        ∀ x ∈ xs, ∃! p : u.Pos, (u.label p).vars x = true := by
    intro xs
    induction xs with
    | nil => simp
    | cons x rest ih =>
      simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
      rw [FlatBinaryDFTA.eval_prod
        (FlatBinaryDFTA.validFor_existsUniqueLabelDFTA (extAlphabet A m n) _).1
        (validFor_validFold m n rest).1, Bool.and_eq_true,
        FlatBinaryDFTA.eval_existsUniqueLabelDFTA_iff, ih]
  rw [hfold]
  simp only [List.mem_finRange, true_implies]
  refine ⟨fun h => by
      choose v hv huniq using h
      exact ⟨v, fun p x => ⟨fun hp => (huniq x p hp).symm, fun hp => hp ▸ hv x⟩⟩,
    fun ⟨v, hv⟩ x => ⟨v x, (hv (v x) x).mpr rfl, fun p hp => ((hv p x).mp hp).symm⟩⟩

private def CoreSpec {m n : ℕ} (φ : Formula A m n) : Prop :=
  ∀ (u : RTree (extAlphabet A m n)) (v : Fin m → u.Pos),
    (∀ p x, (u.label p).vars x = true ↔ v x = p) →
    ((compileCore φ).eval u = true ↔
      φ.Realize (u.map (ExtSymbol.forget A m n)) (u.posEquivMap (ExtSymbol.forget A m n) ∘ v)
        (fun X => u.posEquivMap (ExtSymbol.forget A m n) '' {p | (u.label p).sets X = true}))

omit [EnumRankedAlphabet A] in
private theorem vars_pullback_iff {m₁ n₁ m₂ n₂ : ℕ}
    {ψ : RankedMap (extAlphabet A m₁ n₁) (extAlphabet A m₂ n₂)}
    {u : RTree (extAlphabet A m₁ n₁)} {v' : Fin m₂ → (u.map ψ).Pos}
    (hv' : ∀ p x, ((u.map ψ).label p).vars x = true ↔ v' x = p)
    {ι : Fin m₂ → Fin m₁} (hι : ∀ f x, (ψ.toFun f).vars x = f.vars (ι x))
    (p : u.Pos) (x : Fin m₂) :
    (u.label p).vars (ι x) = true ↔ (u.posEquivMap ψ).symm (v' x) = p := by
  have hl : ((u.map ψ).label (u.posEquivMap ψ p)).vars x = (u.label p).vars (ι x) := by
    rw [RTree.label_posEquivMap, hι]
  simpa only [Equiv.symm_apply_eq, ← hl] using hv' (u.posEquivMap ψ p) x

omit [EnumRankedAlphabet A] in
private theorem vars_unique_eq {m₁ n₁ m₂ n₂ : ℕ}
    {ψ : RankedMap (extAlphabet A m₁ n₁) (extAlphabet A m₂ n₂)}
    {u' : RTree (extAlphabet A m₂ n₂)} {g : u'.Pos → ExtSymbol A m₁ n₁}
    (hg : ∀ p, ψ.toFun (g p) = u'.label p) {v : Fin m₁ → u'.Pos} {v' : Fin m₂ → u'.Pos}
    (hv : ∀ p x, (g p).vars x = true ↔ v x = p)
    (hv' : ∀ p x, (u'.label p).vars x = true ↔ v' x = p)
    {ι : Fin m₂ → Fin m₁}
    (hι : ∀ (f : ExtSymbol A m₁ n₁) (x : Fin m₂), (ψ.toFun f).vars x = f.vars (ι x)) :
    v ∘ ι = v' :=
  funext fun x => ((hv' (v (ι x)) x).mp (by
    have h1 : (u'.label (v (ι x))).vars x = (ψ.toFun (g (v (ι x)))).vars x :=
      congrArg (fun e : ExtSymbol A m₂ n₂ => e.vars x) (hg (v (ι x))).symm
    rw [h1, hι]
    exact (hv (v (ι x)) (ι x)).mpr rfl)).symm

omit [EnumRankedAlphabet A] in
private theorem exists_map_lift_iff {m₁ n₁ m₂ n₂ : ℕ}
    (ψ : RankedMap (extAlphabet A m₁ n₁) (extAlphabet A m₂ n₂))
    (hψF : (ExtSymbol.forget A m₂ n₂).comp ψ = ExtSymbol.forget A m₁ n₁)
    (φ : Formula A m₁ n₁) (u' : RTree (extAlphabet A m₂ n₂))
    (P : RTree (extAlphabet A m₁ n₁) → Prop)
    (hP : ∀ u, u.map ψ = u' → (P u ↔ ∃ v : Fin m₁ → u.Pos,
      (∀ p x, (u.label p).vars x = true ↔ v x = p) ∧
      φ.Realize (u.map (ExtSymbol.forget A m₁ n₁)) (u.posEquivMap (ExtSymbol.forget A m₁ n₁) ∘ v)
        (fun X => u.posEquivMap (ExtSymbol.forget A m₁ n₁) '' {p | (u.label p).sets X = true}))) :
    (∃ u : RTree (extAlphabet A m₁ n₁), u.map ψ = u' ∧ P u) ↔
      ∃ (g : u'.Pos → ExtSymbol A m₁ n₁), (∀ p, ψ.toFun (g p) = u'.label p) ∧
        ∃ (v : Fin m₁ → u'.Pos), (∀ p x, (g p).vars x = true ↔ v x = p) ∧
          φ.Realize (u'.map (ExtSymbol.forget A m₂ n₂))
            (u'.posEquivMap (ExtSymbol.forget A m₂ n₂) ∘ v)
            (fun X => u'.posEquivMap (ExtSymbol.forget A m₂ n₂) '' {p | (g p).sets X = true}) := by
  have htr : ∀ {t₁ t₂ : RTree A} (h : t₁ = t₂) {v₁ : Fin m₁ → t₁.Pos} {v₂ : Fin m₁ → t₂.Pos}
      {V₁ : Fin n₁ → Set t₁.Pos} {V₂ : Fin n₁ → Set t₂.Pos},
      (∀ x, (v₁ x).val = (v₂ x).val) →
      (∀ X p₁ p₂, p₁.val = p₂.val → (p₁ ∈ V₁ X ↔ p₂ ∈ V₂ X)) →
      (φ.Realize t₁ v₁ V₁ ↔ φ.Realize t₂ v₂ V₂) := by
    rintro t₁ _ rfl v₁ v₂ V₁ V₂ hv hV
    rw [show v₁ = v₂ from funext fun x => Subtype.ext (hv x),
      show V₁ = V₂ from funext fun X => Set.ext fun p => hV X p p rfl]
  constructor
  · rintro ⟨u, rfl, hu⟩
    obtain ⟨v, hv, hφ⟩ := (hP u rfl).mp hu
    let e := u.posEquivMap ψ
    have hmap : u.map (ExtSymbol.forget A m₁ n₁) = (u.map ψ).map (ExtSymbol.forget A m₂ n₂) := by
      rw [RTree.map_map, hψF]
    refine ⟨fun p => u.label (e.symm p), fun p => by
        conv_rhs => rw [← e.apply_symm_apply p]
        exact (RTree.label_posEquivMap ψ u (e.symm p)).symm,
      e ∘ v, fun p x => by simpa [e.eq_symm_apply] using hv (e.symm p) x,
      (htr hmap (fun _ => rfl) (fun X _ _ hq => by
        rw [Set.mem_image_equiv, Set.mem_image_equiv]
        exact (congrArg (fun r => (u.label r).sets X = true) (Subtype.ext hq)).to_iff)).mp hφ⟩
  · rintro ⟨g, hg, v, hv, hφ⟩
    have hrank : ∀ p : u'.Pos, (extAlphabet A m₁ n₁).rank (g p) =
        (extAlphabet A m₂ n₂).rank (u'.label p) :=
      fun p => (ψ.rank_toFun (g p)).symm.trans (congrArg (extAlphabet A m₂ n₂).rank (hg p))
    let u := RTree.mapWithPos (B := extAlphabet A m₁ n₁) u' g hrank
    let ew := RTree.posEquivMapWithPos (B := extAlphabet A m₁ n₁) u' g hrank
    have hmapψ : u.map ψ = u' := u'.map_mapWithPos ψ g hrank hg
    have hmap : u.map (ExtSymbol.forget A m₁ n₁) = u'.map (ExtSymbol.forget A m₂ n₂) := by
      rw [← hmapψ, RTree.map_map, hψF]
    have hlab : ∀ p : u.Pos, u.label p = g (ew.symm p) := fun p => by
      conv_lhs => rw [← ew.apply_symm_apply p]
      exact RTree.label_posEquivMapWithPos (B := extAlphabet A m₁ n₁) u' g hrank (ew.symm p)
    refine ⟨u, hmapψ, (hP u hmapψ).mpr ⟨ew ∘ v,
      fun p x => by
        rw [hlab]
        simpa [ew.eq_symm_apply] using hv (ew.symm p) x,
      (htr hmap (fun _ => rfl) (fun X _ _ hq => by
        rw [Set.mem_image_equiv, Set.mem_image_equiv]
        change (u.label _).sets X = true ↔ _
        rw [hlab]
        exact (congrArg (fun r => (g r).sets X = true) (Subtype.ext hq)).to_iff)).mpr hφ⟩⟩

private theorem compileCore_ex_step {m n : ℕ} (φ : Formula A (m + 1) n) (ih : CoreSpec φ) :
    CoreSpec (.ex φ) := by
  classical
  intro u' v' hv'
  let hU := FlatBinaryDFTA.validFor_existsUniqueLabelDFTA (extAlphabet A (m + 1) n)
    fun e => e.vars (Fin.last m)
  let pf := u'.posEquivMap (ExtSymbol.forget A m n)
  rw [compileCore]
  refine (FlatBinaryDFTA.eval_projectPowerset_iff
    (FlatBinaryDFTA.validFor_prod (A := extAlphabet A (m + 1) n) hU.1 (validFor_compileCore φ).1
      _).1 (ExtSymbol.dropVar A m n) _ mem_preDropVar_iff u').trans ?_
  rw [exists_map_lift_iff (ExtSymbol.dropVar A m n) rfl φ u' _ fun u hmap => by
      subst hmap
      rw [FlatBinaryDFTA.eval_prod hU.1 (validFor_compileCore φ).1, Bool.and_eq_true,
        FlatBinaryDFTA.eval_existsUniqueLabelDFTA_iff]
      refine ⟨fun ⟨⟨q₀, hq₀, huniq⟩, hφ⟩ => ?_, fun ⟨w, hw, hφ⟩ =>
        ⟨⟨w (Fin.last m), (hw _ _).mpr rfl, fun p hp => ((hw p _).mp hp).symm⟩, (ih u w hw).mpr hφ⟩⟩
      let w : Fin (m + 1) → u.Pos :=
        Fin.snoc ((u.posEquivMap (ExtSymbol.dropVar A m n)).symm ∘ v') q₀
      have hv : ∀ p x, (u.label p).vars x = true ↔ w x = p := fun p => Fin.lastCases
        (by simpa [w, Fin.snoc_last] using ⟨fun hp => (huniq p hp).symm, (· ▸ hq₀)⟩)
        fun i => by simpa [w] using vars_pullback_iff hv' (fun _ _ => rfl) p i
      exact ⟨w, hv, (ih u w hv).mp hφ⟩]
  simp only [Formula.realize_ex]
  refine ⟨fun ⟨g, hg, v, hv, hφ⟩ => ⟨pf (v (Fin.last m)), ?_⟩, fun ⟨q, hφ⟩ =>
    ⟨fun p => ⟨(u'.label p).symbol, Fin.snoc (u'.label p).vars (decide (p = pf.symm q)),
        (u'.label p).sets⟩, fun _ => by apply ExtSymbol.ext <;> simp [ExtSymbol.dropVar],
      Fin.snoc v' (pf.symm q), fun p => Fin.lastCases (by simp [eq_comm])
        fun i => by simpa [Fin.snoc_castSucc] using hv' p i,
      by simpa only [pf, Fin.comp_snoc, Equiv.apply_symm_apply] using hφ⟩⟩
  have hinit : Fin.init v = v' := vars_unique_eq hg hv hv' (fun _ _ => rfl)
  simpa only [pf, ← hinit, ← Fin.comp_snoc, Fin.snoc_init_self, ← hg, ExtSymbol.dropVar] using hφ

private theorem compileCore_exSet_step {m n : ℕ} (φ : Formula A m (n + 1)) (ih : CoreSpec φ) :
    CoreSpec (.exSet φ) := by
  classical
  intro u' v' hv'
  let pf := u'.posEquivMap (ExtSymbol.forget A m n)
  rw [compileCore]
  refine (FlatBinaryDFTA.eval_projectPowerset_iff (validFor_compileCore φ).1
    (ExtSymbol.dropSet A m n) _ mem_preDropSet_iff u').trans ?_
  rw [exists_map_lift_iff (ExtSymbol.dropSet A m n) rfl φ u' _ fun u hmap => by
      subst hmap
      have hv := vars_pullback_iff (ψ := ExtSymbol.dropSet A m n) hv' (fun _ _ => rfl)
      exact ⟨fun hφ => ⟨_, hv, (ih u _ hv).mp hφ⟩, fun ⟨w, hw, hφ⟩ => (ih u w hw).mpr hφ⟩]
  simp only [Formula.realize_exSet]
  refine ⟨fun ⟨g, hg, v, hv, hφ⟩ => ⟨pf '' {p | (g p).sets (Fin.last n) = true}, ?_⟩, fun ⟨S, hφ⟩ =>
    ⟨fun p => ⟨(u'.label p).symbol, (u'.label p).vars,
        Fin.snoc (u'.label p).sets (decide (pf p ∈ S))⟩,
      fun _ => by apply ExtSymbol.ext <;> simp [ExtSymbol.dropSet], v', hv',
      (congrArg (φ.Realize _ _) (funext (Fin.lastCases
        (Set.ext fun _ => by simp [pf, Set.mem_image_equiv]) (fun _ => by simp)))).mpr hφ⟩⟩
  have hveq : v = v' := vars_unique_eq (ψ := ExtSymbol.dropSet A m n) hg hv hv' (fun _ _ => rfl)
  subst hveq
  rwa [show Fin.snoc (fun X => pf '' {p | (u'.label p).sets X = true})
      (pf '' {p | (g p).sets (Fin.last n) = true}) = fun X => pf '' {p | (g p).sets X = true} from
    funext (Fin.lastCases (by simp) fun X => by
      simp only [Fin.snoc_castSucc, ← hg, ExtSymbol.dropSet, Fin.init])]

omit [EnumRankedAlphabet A] in
private theorem forall_var_imp_iff {m n : ℕ} {u : RTree (extAlphabet A m n)} {v : Fin m → u.Pos}
    (hv : ∀ p x, (u.label p).vars x = true ↔ v x = p) (x : Fin m) (P : ExtSymbol A m n → Prop) :
    (∀ p : u.Pos, (u.label p).vars x = false ∨ P (u.label p)) ↔ P (u.label (v x)) :=
  ⟨fun h => (h (v x)).resolve_left (by simp [(hv (v x) x).mpr rfl]),
   fun h p => if hx : (u.label p).vars x = true then Or.inr ((hv p x).mp hx ▸ h)
     else Or.inl (Bool.eq_false_iff.mpr hx)⟩

/-- Exact evaluation semantics of `compileCore` on valid variable-marking trees. -/
theorem eval_compileCore_iff {m n : ℕ} (φ : Formula A m n)
    (u : RTree (extAlphabet A m n)) (v : Fin m → u.Pos)
    (hv : ∀ p x, (u.label p).vars x = true ↔ v x = p) :
    (compileCore φ).eval u = true ↔
      φ.Realize (u.map (ExtSymbol.forget A m n)) (u.posEquivMap (ExtSymbol.forget A m n) ∘ v)
        (fun X => u.posEquivMap (ExtSymbol.forget A m n) '' {p | (u.label p).sets X = true}) := by
  induction φ with
  | symbol f x =>
    rw [compileCore, FlatBinaryDFTA.eval_forallLabelDFTA_iff]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Formula.Realize,
      Function.comp_apply, RTree.label_posEquivMap]
    exact forall_var_imp_iff hv x (fun e => e.symbol = f)
  | child k x y =>
    rw [compileCore, FlatBinaryDFTA.eval_existsChildDFTA_iff]
    simp only [Formula.Realize, Function.comp_apply, RTree.val_posEquivMap]
    exact ⟨fun ⟨p, q, hxy, hp, hq⟩ => (hv p x).mp hp ▸ (hv q y).mp hq ▸ hxy,
      fun h => ⟨v x, v y, h, (hv (v x) x).mpr rfl, (hv (v y) y).mpr rfl⟩⟩
  | eq x y =>
    rw [compileCore, FlatBinaryDFTA.eval_forallLabelDFTA_iff]
    simp only [beq_iff_eq, Formula.Realize, Function.comp_apply, Equiv.apply_eq_iff_eq]
    exact ⟨fun h => ((hv (v x) y).mp ((h (v x)).symm.trans ((hv (v x) x).mpr rfl))).symm,
      fun h p => Bool.eq_iff_iff.mpr ((hv p x).trans (h ▸ (hv p y).symm))⟩
  | mem x X =>
    rw [compileCore, FlatBinaryDFTA.eval_forallLabelDFTA_iff]
    simp only [Bool.or_eq_true, Bool.not_eq_true', Formula.Realize, Function.comp_apply,
      Equiv.injective, Function.Injective.mem_set_image, Set.mem_ofPred_eq]
    exact forall_var_imp_iff hv x (fun e => e.sets X = true)
  | falsum => simp [compileCore, Formula.Realize]
  | imp φ ψ ih₁ ih₂ =>
    rw [compileCore, FlatBinaryDFTA.eval_prod (validFor_compileCore φ).1 (validFor_compileCore ψ).1,
      Bool.or_eq_true, Bool.not_eq_true', Formula.Realize, ← ih₁ u v hv, ← ih₂ u v hv]
    cases (compileCore φ).eval u <;> simp
  | ex φ ih => exact compileCore_ex_step φ ih u v hv
  | exSet φ ih => exact compileCore_exSet_step φ ih u v hv

/-- **Exact language correctness of `compileTreeMSO`**: `(compileTreeMSO φ).eval u = true` iff
`u ∈ φ.extLanguage`. -/
@[simp, scoped grind =] theorem compileTreeMSO_eval_iff {m n : ℕ} (φ : Formula A m n)
    (u : RTree (extAlphabet A m n)) : (compileTreeMSO φ).eval u = true ↔ u ∈ φ.extLanguage := by
  rw [compileTreeMSO, FlatBinaryDFTA.eval_prod (validFor_validFold m n (List.finRange m)).1
    (validFor_compileCore φ).1, Bool.and_eq_true, eval_validFold_iff, Formula.mem_extLanguage]
  exact ⟨fun ⟨⟨v, hv⟩, hcore⟩ => ⟨v, hv, (eval_compileCore_iff φ u v hv).mp hcore⟩,
    fun ⟨v, hv, hreal⟩ => ⟨⟨v, hv⟩, (eval_compileCore_iff φ u v hv).mpr hreal⟩⟩

private def liftZeroMap (A : RankedAlphabet.{0}) : RankedMap A (extAlphabet A 0 0) where
  toFun s := ⟨s, Fin.elim0, Fin.elim0⟩
  rank_toFun _ := rfl

private theorem evalState_liftZero (M : FlatBinaryDFTA) (t : RTree A) :
    M.evalState (t.map (liftZeroMap A)) = M.evalState t := by
  induction t with
  | node f ch ih =>
    have hcases : A.rank f = 0 ∨ A.rank f = 1 ∨ A.rank f = 2 := by
      have := EnumRankedAlphabet.rank_le_two f
      omega
    rw [RTree.map_node]
    rcases hcases with hr | hr | hr
    · rw [M.evalState_node_zero (f := (liftZeroMap A).toFun f) _ hr, M.evalState_node_zero ch hr]
      exact congrArg M.step0 (EnumRankedAlphabet.symIdx_extZero f)
    · rw [M.evalState_node_one (f := (liftZeroMap A).toFun f) _ hr, M.evalState_node_one ch hr]
      dsimp only [Fin.cast]
      rw [ih ⟨0, by omega⟩]
      exact congrArg (M.step1 · _) (EnumRankedAlphabet.symIdx_extZero f)
    · rw [M.evalState_node_two (f := (liftZeroMap A).toFun f) _ hr, M.evalState_node_two ch hr]
      dsimp only [Fin.cast]
      rw [ih ⟨0, by omega⟩, ih ⟨1, by omega⟩]
      exact congrArg (M.step2 · _ _) (EnumRankedAlphabet.symIdx_extZero f)

/-- **Exact language correctness of `compileSentence`**: `(compileSentence φ).eval t = true` iff
`t ∈ φ.language`. -/
@[simp, scoped grind =] theorem compileSentence_eval_iff (φ : Sentence A) (t : RTree A) :
    (compileSentence φ).eval t = true ↔ t ∈ φ.language := by
  have heval : (compileSentence φ).eval t = (compileCore φ).eval (t.map (liftZeroMap A)) := by
    rw [compileSentence, FlatBinaryDFTA.eval, FlatBinaryDFTA.eval, evalState_liftZero]
  rw [heval, eval_compileCore_iff φ (t.map (liftZeroMap A)) Fin.elim0 (fun _ x => x.elim0)]
  have hmap : (t.map (liftZeroMap A)).map (ExtSymbol.forget A 0 0) = t := by
    have hcomp : (ExtSymbol.forget A 0 0).comp (liftZeroMap A) = RankedMap.id A := rfl
    rw [RTree.map_map, hcomp, RTree.map_id]
  generalize (fun X => (t.map (liftZeroMap A)).posEquivMap (ExtSymbol.forget A 0 0) ''
    {p | ((t.map (liftZeroMap A)).label p).sets X = true}) = V
  generalize (t.map (liftZeroMap A)).posEquivMap (ExtSymbol.forget A 0 0) ∘ Fin.elim0 = v
  revert v V
  rw [hmap]
  intro v V
  rw [show v = Fin.elim0 from funext fun x => x.elim0,
    show V = Fin.elim0 from funext fun X => X.elim0]
  rfl

/-! ### Elementary-tower state-count upper bounds -/

private theorem numStates_validFold (m n : ℕ) (xs : List (Fin m)) :
    (xs.foldr
      (fun x acc => FlatBinaryDFTA.prod (extAlphabet A m n)
        (FlatBinaryDFTA.existsUniqueLabelDFTA (extAlphabet A m n) fun e => e.vars x)
        acc (· && ·))
      (FlatBinaryDFTA.constDFTA (extAlphabet A m n) true)).numStates = 3 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons _ rest ih =>
    simp only [List.foldr_cons, FlatBinaryDFTA.numStates_prod,
      FlatBinaryDFTA.numStates_existsUniqueLabelDFTA, ih, List.length_cons, Nat.pow_succ,
      Nat.mul_comm]

/-- Explicit elementary-tower state-count bound for `compileCore`. -/
theorem numStates_compileCore_le : ∀ {m n : ℕ} (φ : Formula A m n),
    (compileCore φ).numStates ≤ towerBound (φ.qdepth + 1) (4 * φ.size)
  | _, _, .symbol _ _ => show 2 ≤ towerBound 1 4 by decide
  | _, _, .child _ _ _ => show 4 ≤ towerBound 1 4 by decide
  | _, _, .eq _ _ => show 2 ≤ towerBound 1 4 by decide
  | _, _, .mem _ _ => show 2 ≤ towerBound 1 4 by decide
  | _, _, .falsum => show 1 ≤ towerBound 1 4 by decide
  | _, _, .imp φ ψ => by
    let d := max φ.qdepth ψ.qdepth
    have h₁ := (numStates_compileCore_le φ).trans
      (towerBound_mono_left (Nat.add_le_add_right (le_max_left _ ψ.qdepth) 1))
    have h₂ := (numStates_compileCore_le ψ).trans
      (towerBound_mono_left (Nat.add_le_add_right (le_max_right φ.qdepth _) 1))
    calc (compileCore (.imp φ ψ)).numStates
        = (compileCore φ).numStates * (compileCore ψ).numStates := rfl
      _ ≤ 2 ^ towerBound d (4 * φ.size) * 2 ^ towerBound d (4 * ψ.size) := Nat.mul_le_mul h₁ h₂
      _ = 2 ^ (towerBound d (4 * φ.size) + towerBound d (4 * ψ.size)) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ towerBound d (4 * φ.size + 4 * ψ.size) :=
          Nat.pow_le_pow_right Nat.two_pos (towerBound_add_le d
            (by
              have := φ.size_pos
              omega)
            (by
              have := ψ.size_pos
              omega))
      _ ≤ 2 ^ towerBound d (4 * (1 + φ.size + ψ.size)) :=
          Nat.pow_le_pow_right Nat.two_pos (towerBound_mono_right (by omega))
  | _, _, .ex φ => by
    refine Nat.pow_le_pow_right Nat.two_pos ?_
    calc 3 * (compileCore φ).numStates
        ≤ 4 * 2 ^ towerBound φ.qdepth (4 * φ.size) :=
          Nat.mul_le_mul (by omega) (numStates_compileCore_le φ)
      _ = 2 ^ (towerBound φ.qdepth (4 * φ.size) + 2) := by rw [Nat.pow_add, Nat.mul_comm]
      _ ≤ 2 ^ (towerBound φ.qdepth (4 * φ.size) + towerBound φ.qdepth 4) :=
          Nat.pow_le_pow_right Nat.two_pos
            (Nat.add_le_add_left ((by omega : 2 ≤ 4).trans (le_towerBound _ 4)) _)
      _ ≤ 2 ^ towerBound φ.qdepth (4 * φ.size + 4) :=
          Nat.pow_le_pow_right Nat.two_pos
            (towerBound_add_le _ (by
              have := φ.size_pos
              omega) le_rfl)
      _ = 2 ^ towerBound φ.qdepth (4 * (1 + φ.size)) := by
          congr 2
          omega
  | _, _, .exSet φ =>
    calc (compileCore (.exSet φ)).numStates = 2 ^ (compileCore φ).numStates := rfl
      _ ≤ 2 ^ towerBound (φ.qdepth + 1) (4 * φ.size) :=
          Nat.pow_le_pow_right Nat.two_pos (numStates_compileCore_le φ)
      _ ≤ 2 ^ towerBound (φ.qdepth + 1) (4 * (1 + φ.size)) :=
          Nat.pow_le_pow_right Nat.two_pos (towerBound_mono_right (by omega))

/-- Explicit elementary-tower state-count bound for `compileTreeMSO`. -/
theorem numStates_compileTreeMSO_le {m n : ℕ} (φ : Formula A m n) :
    (compileTreeMSO φ).numStates ≤ towerBound (φ.qdepth + 1) (4 * φ.size + 4 * m) := by
  have hval : ((List.finRange m).foldr
      (fun x acc => FlatBinaryDFTA.prod (extAlphabet A m n)
        (FlatBinaryDFTA.existsUniqueLabelDFTA (extAlphabet A m n) fun e => e.vars x)
        acc (· && ·))
      (FlatBinaryDFTA.constDFTA (extAlphabet A m n) true)).numStates ≤ 2 ^ (2 * m) := by
    rw [numStates_validFold, List.length_finRange, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by omega : 3 ≤ 2 ^ 2) m
  have hprod : (compileTreeMSO φ).numStates ≤ 2 ^ (2 * m + towerBound φ.qdepth (4 * φ.size)) :=
    calc (compileTreeMSO φ).numStates
        = _ * (compileCore φ).numStates := rfl
      _ ≤ 2 ^ (2 * m) * 2 ^ towerBound φ.qdepth (4 * φ.size) :=
          Nat.mul_le_mul hval (numStates_compileCore_le φ)
      _ = 2 ^ (2 * m + towerBound φ.qdepth (4 * φ.size)) := (Nat.pow_add _ _ _).symm
  refine hprod.trans (Nat.pow_le_pow_right Nat.two_pos ?_)
  cases m with
  | zero => simp
  | succ m =>
    calc 2 * (m + 1) + towerBound φ.qdepth (4 * φ.size)
        ≤ towerBound φ.qdepth (4 * (m + 1)) + towerBound φ.qdepth (4 * φ.size) :=
          Nat.add_le_add_right ((by omega : 2 * (m + 1) ≤ 4 * (m + 1)).trans (le_towerBound _ _)) _
      _ ≤ towerBound φ.qdepth (4 * (m + 1) + 4 * φ.size) :=
          towerBound_add_le _ (by omega) (by
            have := φ.size_pos
            omega)
      _ = towerBound φ.qdepth (4 * φ.size + 4 * (m + 1)) := by
          congr 1
          omega

/-- Explicit elementary-tower state-count bound for `compileSentence`. -/
theorem numStates_compileSentence_le (φ : Sentence A) :
    (compileSentence φ).numStates ≤ towerBound (φ.qdepth + 1) (4 * φ.size) :=
  numStates_compileCore_le φ

end Compiler

end Cslib.Logic.TreeMSO

/-! ### Composed computable `MSO₂` / `MSO₁` graph-sentence DFTA compiler -/

namespace Cslib.Logic.GraphMSO

open Cslib.Automata.Tree Cslib.Logic.TreeMSO

/-- Computable exposed compiler from an `MSO₂` graph sentence `φ` and width bound `w` to a flat
bottom-up binary DFTA over `ParseAlpha w`. -/
@[expose] def compileMSO2DFTA (w : ℕ) (φ : MSO2.Sentence) : FlatBinaryDFTA :=
  compileSentence (translateSentence w φ)

/-- Computable exposed compiler from an `MSO₁` graph sentence `φ` and width bound `w` to a flat
bottom-up binary DFTA over `ParseAlpha w`. -/
@[expose] def compileMSO1DFTA (w : ℕ) (φ : MSO1.Sentence) : FlatBinaryDFTA :=
  compileSentence (translateMSO1Sentence w φ)

/-- Well-formedness of `compileMSO2DFTA`. -/
theorem validFor_compileMSO2DFTA (w : ℕ) (φ : MSO2.Sentence) :
    (compileMSO2DFTA w φ).ValidFor (ParseAlpha w) :=
  validFor_compileSentence (translateSentence w φ)

/-- Well-formedness of `compileMSO1DFTA`. -/
theorem validFor_compileMSO1DFTA (w : ℕ) (φ : MSO1.Sentence) :
    (compileMSO1DFTA w φ).ValidFor (ParseAlpha w) :=
  validFor_compileSentence (translateMSO1Sentence w φ)

/-- **End-to-end correctness of `compileMSO2DFTA`**: for any width-`w` parse-tree certificate `C`
of a simple graph `G`, `(compileMSO2DFTA w φ).eval C.tree = true` iff `G ⊨ φ`. -/
@[simp, scoped grind =] theorem eval_compileMSO2DFTA_iff {V : Type*} {G : SimpleGraph V} {w : ℕ}
    (C : ParseTreeCert G w) (φ : MSO2.Sentence) :
    (compileMSO2DFTA w φ).eval C.tree = true ↔
      φ.Realize G Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 :=
  (compileSentence_eval_iff (translateSentence w φ) C.tree).trans
    (realize_translateSentence_iff C φ)

/-- **End-to-end correctness of `compileMSO1DFTA`**: for any width-`w` parse-tree certificate `C`
of a simple graph `G`, `(compileMSO1DFTA w φ).eval C.tree = true` iff `G ⊨ φ`. -/
@[simp, scoped grind =] theorem eval_compileMSO1DFTA_iff {V : Type*} {G : SimpleGraph V} {w : ℕ}
    (C : ParseTreeCert G w) (φ : MSO1.Sentence) :
    (compileMSO1DFTA w φ).eval C.tree = true ↔ φ.Realize G Fin.elim0 Fin.elim0 :=
  (compileSentence_eval_iff (translateMSO1Sentence w φ) C.tree).trans
    (realize_translateMSO1Sentence_iff C φ)

private theorem numStates_compileSentence_of_le {w q s c c' : ℕ}
    (ψ : TreeMSO.Sentence (ParseAlpha w)) (hq : ψ.qdepth ≤ q)
    (hs : ψ.size ≤ c * (w + 1) ^ 2 * s) (hc : 4 * c = c') :
    (compileSentence ψ).numStates ≤ towerBound (q + 1) (c' * (w + 1) ^ 2 * s) := by
  have hsz : 4 * ψ.size ≤ c' * (w + 1) ^ 2 * s := by
    have hmul : 4 * (c * (w + 1) ^ 2 * s) = c' * (w + 1) ^ 2 * s := by
      rw [← hc]
      ring
    exact hmul ▸ Nat.mul_le_mul_left 4 hs
  exact (numStates_compileSentence_le ψ).trans
    ((towerBound_mono_left (by omega)).trans (towerBound_mono_right hsz))

/-- Explicit elementary-tower state-count upper bound for `compileMSO2DFTA`. -/
theorem numStates_compileMSO2DFTA_le (w : ℕ) (φ : MSO2.Sentence) :
    (compileMSO2DFTA w φ).numStates ≤ towerBound (φ.qdepth + 5) (748 * (w + 1) ^ 2 * φ.size) :=
  numStates_compileSentence_of_le (translateSentence w φ)
    (qdepth_translateMSO2_le w φ) (size_translateMSO2_le w φ) rfl

/-- Explicit elementary-tower state-count upper bound for `compileMSO1DFTA`. -/
theorem numStates_compileMSO1DFTA_le (w : ℕ) (φ : MSO1.Sentence) :
    (compileMSO1DFTA w φ).numStates ≤
      towerBound (φ.qdepth + 6) (11968 * (w + 1) ^ 2 * φ.size) :=
  numStates_compileSentence_of_le (translateMSO1Sentence w φ)
    (qdepth_translateMSO1_le w φ) (size_translateMSO1_le w φ) rfl

/-! ### Executable `decide` witnesses and `K_3` vs `K_4` 3-colorability witness -/

section Witnesses

private def trivialRootedDecomp (n : ℕ) (G : SimpleGraph (Fin n)) :
    G.RootedTreeDecomposition 0 where
  parent _ := 0
  parent_zero := rfl
  parent_lt i hi := absurd (Fin.ext (by omega) : i = 0) hi
  bag _ := Finset.univ
  exists_mem_bag _ := ⟨0, Finset.mem_univ _⟩
  exists_adj_mem_bag _ _ _ := ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩
  top_unique _ i j _ _ _ _ := Fin.ext (by omega)

private theorem width_trivialRootedDecomp (n : ℕ) (G : SimpleGraph (Fin n)) :
    (trivialRootedDecomp n G).width ≤ n - 1 := by
  rw [SimpleGraph.RootedTreeDecomposition.width_le_iff]
  intro _
  simp [trivialRootedDecomp]
  omega

/-- Executable `decide` check: depth-1 existential `TreeMSO` sentence on a `ParseAlpha 0` leaf. -/
private example :
    let t : RTree (ParseAlpha 0) := .node .leaf Fin.elim0
    (compileSentence (A := ParseAlpha 0) (.ex .top)).eval t = true := by decide

/-- Executable `decide` check: `compileMSO2DFTA` on `MSO2.Formula.top` and `falsum`. -/
private example :
    let t : RTree (ParseAlpha 0) := .node .leaf Fin.elim0
    (compileMSO2DFTA 0 MSO2.Formula.top).eval t = true ∧
      (compileMSO2DFTA 0 MSO2.Formula.falsum).eval t = false := by decide

/-- End-to-end witness: `compileMSO1DFTA` accepts `K_3` for `MSO1.Sentence.colorable 3`. -/
private example :
    let G : SimpleGraph (Fin 3) := ⊤
    let C := toParseTreeCertOfRooted (trivialRootedDecomp 3 G) 2 (width_trivialRootedDecomp 3 G)
    (compileMSO1DFTA 2 (MSO1.Sentence.colorable 3)).eval C.tree = true := by
  intro G C
  rw [eval_compileMSO1DFTA_iff, MSO1.Sentence.realize_colorable_iff]
  exact ⟨SimpleGraph.Coloring.mk id fun h => h⟩

/-- End-to-end witness: `compileMSO1DFTA` rejects `K_4` for `MSO1.Sentence.colorable 3`. -/
private example :
    let G : SimpleGraph (Fin 4) := ⊤
    let C := toParseTreeCertOfRooted (trivialRootedDecomp 4 G) 3 (width_trivialRootedDecomp 4 G)
    (compileMSO1DFTA 3 (MSO1.Sentence.colorable 3)).eval C.tree = false := by
  intro G C
  rw [Bool.eq_false_iff]
  intro h
  rw [eval_compileMSO1DFTA_iff, MSO1.Sentence.realize_colorable_iff] at h
  obtain ⟨f⟩ := h
  have hle := Fintype.card_le_of_injective f fun a b hab => by
    by_contra hne
    exact f.valid hne hab
  simp at hle

end Witnesses

end Cslib.Logic.GraphMSO
