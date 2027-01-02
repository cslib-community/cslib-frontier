/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.SecondOrder.GraphMSO.Basic
public import CslibFrontier.Logics.SecondOrder.GraphMSO.ParseTree
public import CslibFrontier.Logics.SecondOrder.TreeMSO.Basic
import CslibFrontier.Logics.SecondOrder.TreeMSO.ToRegular
import Mathlib.Tactic.Ring

/-!
# Syntactic `MSO₂`-to-`TreeMSO` Interpretation and Parse-Tree Regularity

This module constructs the computable syntactic interpretation translating two-sorted graph
monadic second-order logic (`MSO₂`) and one-sorted graph monadic second-order logic (`MSO₁`) into
monadic second-order logic over finite ranked parse trees (`Cslib.Logic.TreeMSO`) on the
width-`w` boundaried parse-tree alphabet `ParseAlpha w` [Kreutzer2011, Lemma 3.28],
[CourcelleEngelfriet2012, Section 6.3.5].

Given a parse-tree certificate `C : ParseTreeCert G w`:

* vertex variables and vertex sets are relativized to `forget`-labeled positions via
  `isForgetFormula`;
* edge variables and edge sets are relativized to `introEdge`-labeled positions via
  `isIntroEdgeFormula`;
* graph incidence `inc e x` is translated by `incFormula` into the lowest-strict-prefix-`forget`
  tree predicate matching `ParseTreeCert.mem_edge_iff`.

The translation builds directly on the computable `Cslib.Logic.TreeMSO.Formula.{iSupList,
isPrefix, size, qdepth}` API in `CslibFrontier/Logics/SecondOrder/TreeMSO/Basic.lean`. Composing
the translation with `Cslib.Logic.TreeMSO.Sentence.isRegular_language` yields regularity
(`Cslib.Automata.Tree.IsRegular`) of `mso2ParseLanguage w φ := (translateSentence w φ).language`
and `mso1ParseLanguage w φ := (translateMSO1Sentence w φ).language` over all ranked trees
`RTree (ParseAlpha w)`.

**Scope and deviation from algebraic recognizability:** `mso2ParseLanguage w φ` and
`mso1ParseLanguage w φ` are languages of *all* `ParseAlpha w` ranked trees (including
syntactically ill-formed trees that do not arise from a `ParseTreeCert`), agreeing with graph
satisfaction of `φ` on every valid `ParseTreeCert G w` via `mem_mso2ParseLanguage_iff` and
`mem_mso1ParseLanguage_iff`. Thus `isRegular_mso2ParseLanguage` and `isRegular_mso1ParseLanguage`
are direct corollaries of `Cslib.Logic.TreeMSO.Sentence.isRegular_language` on the translated
parse-tree sentences, and are distinct from the algebraic HR-recognizability of `MSO₂`-definable
graph classes proved in [Courcelle1990, Theorem 4.4] and
[CourcelleEngelfriet2012, Theorem 5.68(2)] (cited below as background context only).

## Main definitions

* `Cslib.Logic.GraphMSO.isForgetFormula`, `Cslib.Logic.GraphMSO.isIntroEdgeFormula`,
  `Cslib.Logic.GraphMSO.isLowestStrictPrefixForgetFormula`, `Cslib.Logic.GraphMSO.incFormula`:
  computable `TreeMSO` formulas expressing vertex positions, edge positions, lowest strict
  `forget` ancestors, and graph incidence on `ParseAlpha w` trees.
* `Cslib.Logic.GraphMSO.translateMSO2`, `Cslib.Logic.GraphMSO.translateMSO1`,
  `Cslib.Logic.GraphMSO.translateSentence`, `Cslib.Logic.GraphMSO.translateMSO1Sentence`:
  computable syntactic interpretations from `MSO₂` and `MSO₁` into `TreeMSO` over `ParseAlpha w`.
* `Cslib.Logic.GraphMSO.mso2ParseLanguage`, `Cslib.Logic.GraphMSO.mso1ParseLanguage`: languages of
  all `ParseAlpha w` ranked trees satisfying `translateSentence w φ` and
  `translateMSO1Sentence w φ` (agreeing with graph satisfaction of `φ` on `ParseTreeCert` trees).

## Main results

* `Cslib.Logic.GraphMSO.realize_translateMSO2_iff`,
  `Cslib.Logic.GraphMSO.realize_translateMSO1_iff`,
  `Cslib.Logic.GraphMSO.realize_translateSentence_iff`,
  `Cslib.Logic.GraphMSO.realize_translateMSO1Sentence_iff`: fundamental interpretation equivalence
  between graph MSO satisfaction on `G` and `TreeMSO` satisfaction on `C.tree`
  [Kreutzer2011, Lemma 3.28], [CourcelleEngelfriet2012, Section 6.3.5].
* `Cslib.Logic.GraphMSO.mem_mso2ParseLanguage_iff`,
  `Cslib.Logic.GraphMSO.mem_mso1ParseLanguage_iff`: on valid `ParseTreeCert G w` trees, membership
  in `mso2ParseLanguage w φ` / `mso1ParseLanguage w φ` agrees with graph satisfaction of `φ`.
* `Cslib.Logic.GraphMSO.isRegular_mso2ParseLanguage`,
  `Cslib.Logic.GraphMSO.isRegular_mso1ParseLanguage`: regularity (`Cslib.Automata.Tree.IsRegular`)
  of `(translateSentence w φ).language` and `(translateMSO1Sentence w φ).language` over all
  `ParseAlpha w` ranked trees (distinct from algebraic HR-recognizability of `MSO₂`-definable
  graph classes in [Courcelle1990, Theorem 4.4] and [CourcelleEngelfriet2012, Theorem 5.68(2)]).
* `Cslib.Logic.GraphMSO.size_translateMSO2_le`, `Cslib.Logic.GraphMSO.qdepth_translateMSO2_le`,
  `Cslib.Logic.GraphMSO.size_translateMSO1_le`, `Cslib.Logic.GraphMSO.qdepth_translateMSO1_le`:
  explicit syntax-size and quantifier-depth upper bounds for the interpretation.

## References

* [S. Kreutzer, *Algorithmic Meta-Theorems*, Lemma 3.28][Kreutzer2011]
* [B. Courcelle, J. Engelfriet, *Graph Structure and Monadic Second-Order Logic: A
  Language-Theoretic Approach*, Section 6.3.5][CourcelleEngelfriet2012] (background context on
  algebraic HR-recognizability: Theorem 5.68(2))
* [B. Courcelle, *The Monadic Second-Order Logic of Graphs. I. Recognizable Sets of Finite
  Graphs*, Theorem 4.4][Courcelle1990] (background context on algebraic HR-recognizability)
* Builds directly on in-repo modules by Christian Reitwiessner and Samuel Schlesinger
  (`CslibFrontier/Logics/SecondOrder/TreeMSO/Basic.lean`,
  `CslibFrontier/Logics/SecondOrder/TreeMSO/ToRegular.lean`) and by Edward Lockhart and
  Samuel Schlesinger (`CslibFrontier/Logics/SecondOrder/GraphMSO/ParseTree.lean`).
-/

public section

/-! ### Syntactic `MSO₂` and `MSO₁` interpretation into `TreeMSO` over `ParseAlpha w` -/

namespace Cslib.Logic.GraphMSO

open Cslib.Automata.Tree Cslib.Logic.TreeMSO

section ParseTreeFormulas

variable {m n : ℕ}

/-- Computable `TreeMSO` formula testing whether position `x` carries a `ParseSym.forget` label. -/
@[expose] def isForgetFormula (w : ℕ) (x : Fin m) : TreeMSO.Formula (ParseAlpha w) m n :=
  TreeMSO.Formula.iSupList
    ((List.finRange (w + 1)).map fun c => TreeMSO.Formula.symbol (.forget c) x)

/-- Computable `TreeMSO` formula testing whether position `x` carries a `ParseSym.introEdge`
label. -/
@[expose] def isIntroEdgeFormula (w : ℕ) (x : Fin m) : TreeMSO.Formula (ParseAlpha w) m n :=
  TreeMSO.Formula.iSupList ((List.finRange (w + 1)).flatMap fun a =>
    (List.finRange (w + 1)).map fun b => TreeMSO.Formula.symbol (.introEdge a b) x)

/-- Computable `TreeMSO` formula testing whether position `e` carries an `introEdge` label using
boundary slot `c` as either endpoint. -/
@[expose] def edgeHasSlotFormula (w : ℕ) (c : Fin (w + 1)) (e : Fin m) :
    TreeMSO.Formula (ParseAlpha w) m n :=
  TreeMSO.Formula.iSupList ((List.finRange (w + 1)).map fun b =>
    TreeMSO.Formula.or
      (TreeMSO.Formula.symbol (.introEdge c b) e)
      (TreeMSO.Formula.symbol (.introEdge b c) e))

/-- Computable `TreeMSO` formula expressing `IsLowestStrictPrefixForget t c (v x) (v y)`. -/
@[expose] def isLowestStrictPrefixForgetFormula (w : ℕ) (c : Fin (w + 1)) (x y : Fin m) :
    TreeMSO.Formula (ParseAlpha w) m n :=
  TreeMSO.Formula.and (TreeMSO.Formula.symbol (.forget c) x)
    (TreeMSO.Formula.and (TreeMSO.Formula.isPrefix x y)
      (TreeMSO.Formula.and (TreeMSO.Formula.not (TreeMSO.Formula.eq x y))
        (TreeMSO.Formula.all (TreeMSO.Formula.imp
          (TreeMSO.Formula.and (TreeMSO.Formula.isPrefix x.castSucc (Fin.last m))
            (TreeMSO.Formula.and (TreeMSO.Formula.isPrefix (Fin.last m) y.castSucc)
              (TreeMSO.Formula.and
                (TreeMSO.Formula.not (TreeMSO.Formula.eq (Fin.last m) x.castSucc))
                (TreeMSO.Formula.not (TreeMSO.Formula.eq (Fin.last m) y.castSucc)))))
          (TreeMSO.Formula.not (TreeMSO.Formula.symbol (.forget c) (Fin.last m)))))))

/-- Computable `TreeMSO` formula expressing graph incidence `v ∈ (e : Sym2 V)` on a `ParseAlpha w`
parse tree via the lowest-strict-prefix-`forget` characterization. -/
@[expose] def incFormula (w : ℕ) (e x : Fin m) : TreeMSO.Formula (ParseAlpha w) m n :=
  TreeMSO.Formula.iSupList ((List.finRange (w + 1)).map fun c =>
    TreeMSO.Formula.and (edgeHasSlotFormula w c e)
      (isLowestStrictPrefixForgetFormula w c x e))

@[simp, scoped grind =] theorem realize_isForgetFormula {w : ℕ} {t : RTree (ParseAlpha w)}
    {v : Fin m → t.Pos} {V : Fin n → Set t.Pos} (x : Fin m) :
    (isForgetFormula w x : TreeMSO.Formula (ParseAlpha w) m n).Realize t v V ↔
      (t.label (v x)).isForget = true := by
  simp only [isForgetFormula, TreeMSO.Formula.realize_iSupList, List.mem_map, List.mem_finRange,
    true_and, exists_exists_eq_and, TreeMSO.Formula.realize_symbol, ParseSym.isForget_eq_true_iff]

@[simp, scoped grind =] theorem realize_isIntroEdgeFormula {w : ℕ} {t : RTree (ParseAlpha w)}
    {v : Fin m → t.Pos} {V : Fin n → Set t.Pos} (x : Fin m) :
    (isIntroEdgeFormula w x : TreeMSO.Formula (ParseAlpha w) m n).Realize t v V ↔
      (t.label (v x)).isIntroEdge = true := by
  simp only [isIntroEdgeFormula, TreeMSO.Formula.realize_iSupList, List.mem_flatMap, List.mem_map,
    List.mem_finRange, true_and, ParseSym.isIntroEdge_eq_true_iff]
  exact ⟨fun ⟨_, ⟨a, b, rfl⟩, h⟩ => ⟨a, b, h⟩, fun ⟨a, b, h⟩ => ⟨_, ⟨a, b, rfl⟩, h⟩⟩

@[simp, scoped grind =] theorem realize_edgeHasSlotFormula {w : ℕ} {t : RTree (ParseAlpha w)}
    {v : Fin m → t.Pos} {V : Fin n → Set t.Pos} (c : Fin (w + 1)) (e : Fin m) :
    (edgeHasSlotFormula w c e : TreeMSO.Formula (ParseAlpha w) m n).Realize t v V ↔
      ∃ b : Fin (w + 1), t.label (v e) = .introEdge c b ∨ t.label (v e) = .introEdge b c := by
  simp only [edgeHasSlotFormula, TreeMSO.Formula.realize_iSupList, List.mem_map, List.mem_finRange,
    true_and, exists_exists_eq_and, TreeMSO.Formula.realize_or, TreeMSO.Formula.realize_symbol]

@[simp, scoped grind =] theorem realize_isLowestStrictPrefixForgetFormula {w : ℕ}
    {t : RTree (ParseAlpha w)} {v : Fin m → t.Pos} {V : Fin n → Set t.Pos}
    (c : Fin (w + 1)) (x y : Fin m) :
    (isLowestStrictPrefixForgetFormula w c x y :
        TreeMSO.Formula (ParseAlpha w) m n).Realize t v V ↔
      IsLowestStrictPrefixForget t c (v x) (v y) := by
  simp only [isLowestStrictPrefixForgetFormula, isLowestStrictPrefixForget_iff,
    TreeMSO.Formula.realize_and, TreeMSO.Formula.realize_symbol,
    TreeMSO.Formula.realize_isPrefix, TreeMSO.Formula.realize_not, TreeMSO.Formula.realize_eq,
    TreeMSO.Formula.realize_all, TreeMSO.Formula.realize_imp, Fin.snoc_last, Fin.snoc_castSucc,
    and_imp]

@[simp, scoped grind =] theorem realize_incFormula {w : ℕ} {t : RTree (ParseAlpha w)}
    {v : Fin m → t.Pos} {V : Fin n → Set t.Pos} (e x : Fin m) :
    (incFormula w e x : TreeMSO.Formula (ParseAlpha w) m n).Realize t v V ↔
      ∃ a b : Fin (w + 1),
        t.label (v e) = .introEdge a b ∧
        (IsLowestStrictPrefixForget t a (v x) (v e) ∨
          IsLowestStrictPrefixForget t b (v x) (v e)) := by
  simp only [incFormula, TreeMSO.Formula.realize_iSupList, List.mem_map, List.mem_finRange,
    true_and, exists_exists_eq_and, TreeMSO.Formula.realize_and, realize_edgeHasSlotFormula,
    realize_isLowestStrictPrefixForgetFormula]
  constructor
  · rintro ⟨c, ⟨b, hlab | hlab⟩, hlow⟩
    · exact ⟨c, b, hlab, Or.inl hlow⟩
    · exact ⟨b, c, hlab, Or.inr hlow⟩
  · rintro ⟨a, b, hlab, hlow | hlow⟩
    · exact ⟨a, ⟨b, Or.inl hlab⟩, hlow⟩
    · exact ⟨b, ⟨a, Or.inr hlab⟩, hlow⟩

@[simp, scoped grind =] theorem size_isForgetFormula (w : ℕ) (x : Fin m) :
    (isForgetFormula w x : TreeMSO.Formula (ParseAlpha w) m n).size = 4 * (w + 1) + 1 := by
  simp only [isForgetFormula, TreeMSO.Formula.size_iSupList, List.map_map, Function.comp_def,
    TreeMSO.Formula.size_symbol, List.map_const', List.sum_replicate, smul_eq_mul,
    List.length_map, List.length_finRange]
  omega

@[simp, scoped grind =] theorem size_isIntroEdgeFormula (w : ℕ) (x : Fin m) :
    (isIntroEdgeFormula w x : TreeMSO.Formula (ParseAlpha w) m n).size =
      4 * ((w + 1) * (w + 1)) + 1 := by
  have hlen : ((List.finRange (w + 1)).flatMap fun a =>
      (List.finRange (w + 1)).map fun b =>
        (TreeMSO.Formula.symbol (.introEdge a b) x :
          TreeMSO.Formula (ParseAlpha w) m n)).length = (w + 1) * (w + 1) := by
    simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
      List.sum_replicate, smul_eq_mul]
  have hsum : (((List.finRange (w + 1)).flatMap fun a =>
      (List.finRange (w + 1)).map fun b =>
        (TreeMSO.Formula.symbol (.introEdge a b) x :
          TreeMSO.Formula (ParseAlpha w) m n)).map TreeMSO.Formula.size).sum =
      (w + 1) * (w + 1) := by
    rw [List.map_flatMap]
    simp only [List.map_map, Function.comp_def, TreeMSO.Formula.size_symbol, List.map_const',
      List.length_finRange]
    rw [List.flatMap_def, List.sum_flatten]
    simp only [List.map_const', List.length_finRange, List.map_replicate, List.sum_replicate,
      smul_eq_mul, mul_one]
  simp only [isIntroEdgeFormula, TreeMSO.Formula.size_iSupList, hsum, hlen]
  omega

@[simp, scoped grind =] theorem size_edgeHasSlotFormula (w : ℕ) (c : Fin (w + 1)) (e : Fin m) :
    (edgeHasSlotFormula w c e : TreeMSO.Formula (ParseAlpha w) m n).size = 8 * (w + 1) + 1 := by
  simp only [edgeHasSlotFormula, TreeMSO.Formula.size_iSupList, List.map_map, Function.comp_def,
    TreeMSO.Formula.size_or, TreeMSO.Formula.size_symbol, List.map_const', List.sum_replicate,
    smul_eq_mul, List.length_map, List.length_finRange]
  omega

@[simp, scoped grind =] theorem size_isLowestStrictPrefixForgetFormula (w : ℕ) (c : Fin (w + 1))
    (x y : Fin m) :
    (isLowestStrictPrefixForgetFormula w c x y : TreeMSO.Formula (ParseAlpha w) m n).size =
      169 := by
  simp only [isLowestStrictPrefixForgetFormula, TreeMSO.Formula.size_and,
    TreeMSO.Formula.size_symbol, TreeMSO.Formula.size_isPrefix, maxRank_parseAlpha,
    TreeMSO.Formula.size_not, TreeMSO.Formula.size_eq, TreeMSO.Formula.size_all,
    TreeMSO.Formula.size_imp]

@[simp, scoped grind =] theorem size_incFormula (w : ℕ) (e x : Fin m) :
    (incFormula w e x : TreeMSO.Formula (ParseAlpha w) m n).size =
      (8 * (w + 1) + 178) * (w + 1) + 1 := by
  simp only [incFormula, TreeMSO.Formula.size_iSupList, List.map_map, Function.comp_def,
    TreeMSO.Formula.size_and, size_edgeHasSlotFormula, size_isLowestStrictPrefixForgetFormula,
    List.map_const', List.sum_replicate, smul_eq_mul, List.length_map, List.length_finRange]
  ring

@[simp, scoped grind =] theorem qdepth_isForgetFormula (w : ℕ) (x : Fin m) :
    (isForgetFormula w x : TreeMSO.Formula (ParseAlpha w) m n).qdepth = 0 :=
  Nat.eq_zero_of_le_zero (TreeMSO.Formula.qdepth_iSupList_le_iff.mpr fun _ h => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    exact le_rfl)

@[simp, scoped grind =] theorem qdepth_isIntroEdgeFormula (w : ℕ) (x : Fin m) :
    (isIntroEdgeFormula w x : TreeMSO.Formula (ParseAlpha w) m n).qdepth = 0 :=
  Nat.eq_zero_of_le_zero (TreeMSO.Formula.qdepth_iSupList_le_iff.mpr fun _ h => by
    obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
    exact le_rfl)

@[simp, scoped grind =] theorem qdepth_edgeHasSlotFormula (w : ℕ) (c : Fin (w + 1)) (e : Fin m) :
    (edgeHasSlotFormula w c e : TreeMSO.Formula (ParseAlpha w) m n).qdepth = 0 :=
  Nat.eq_zero_of_le_zero (TreeMSO.Formula.qdepth_iSupList_le_iff.mpr fun _ h => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    simp)

@[simp, scoped grind =] theorem qdepth_isLowestStrictPrefixForgetFormula (w : ℕ)
    (c : Fin (w + 1)) (x y : Fin m) :
    (isLowestStrictPrefixForgetFormula w c x y : TreeMSO.Formula (ParseAlpha w) m n).qdepth =
      4 := by
  simp only [isLowestStrictPrefixForgetFormula, TreeMSO.Formula.qdepth_and,
    TreeMSO.Formula.qdepth_symbol, TreeMSO.Formula.qdepth_isPrefix, TreeMSO.Formula.qdepth_not,
    TreeMSO.Formula.qdepth_eq, TreeMSO.Formula.qdepth_all, TreeMSO.Formula.qdepth_imp]
  omega

@[simp, scoped grind =] theorem qdepth_incFormula (w : ℕ) (e x : Fin m) :
    (incFormula w e x : TreeMSO.Formula (ParseAlpha w) m n).qdepth = 4 := by
  apply le_antisymm
  · refine TreeMSO.Formula.qdepth_iSupList_le_iff.mpr fun _ h => ?_
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
    simp
  · rw [incFormula, List.finRange_succ, List.map_cons, TreeMSO.Formula.iSupList_cons,
      TreeMSO.Formula.qdepth_or, TreeMSO.Formula.qdepth_and, qdepth_edgeHasSlotFormula,
      qdepth_isLowestStrictPrefixForgetFormula]
    omega

end ParseTreeFormulas

section SyntacticTranslation

/-- Parameterized computable translation of an `MSO₂` formula into `TreeMSO` over `ParseAlpha w`,
mapping free vertex/edge variables and sets into `Fin m` and `Fin n` via explicit index maps. -/
@[expose] def translateMSO2Aux (w : ℕ) :
    {mV mE nV nE m n : ℕ} →
    (Fin mV → Fin m) → (Fin mE → Fin m) → (Fin nV → Fin n) → (Fin nE → Fin n) →
    MSO2.Formula mV mE nV nE → TreeMSO.Formula (ParseAlpha w) m n
  | _, _, _, _, _, _, ρV, ρE, _, _, .inc e x => incFormula w (ρE e) (ρV x)
  | _, _, _, _, _, _, ρV, _, _, _, .eqV x y => .eq (ρV x) (ρV y)
  | _, _, _, _, _, _, _, ρE, _, _, .eqE e₁ e₂ => .eq (ρE e₁) (ρE e₂)
  | _, _, _, _, _, _, ρV, _, σV, _, .memV x X => .mem (ρV x) (σV X)
  | _, _, _, _, _, _, _, ρE, _, σE, .memE e Y => .mem (ρE e) (σE Y)
  | _, _, _, _, _, _, _, _, _, _, .falsum => .falsum
  | _, _, _, _, _, _, ρV, ρE, σV, σE, .imp φ ψ =>
      .imp (translateMSO2Aux w ρV ρE σV σE φ) (translateMSO2Aux w ρV ρE σV σE ψ)
  | _, _, _, _, m, _, ρV, ρE, σV, σE, .exV φ =>
      .ex (.and (isForgetFormula w (Fin.last m))
        (translateMSO2Aux w (Fin.snoc (Fin.castSucc ∘ ρV) (Fin.last m))
          (Fin.castSucc ∘ ρE) σV σE φ))
  | _, _, _, _, m, _, ρV, ρE, σV, σE, .exE φ =>
      .ex (.and (isIntroEdgeFormula w (Fin.last m))
        (translateMSO2Aux w (Fin.castSucc ∘ ρV)
          (Fin.snoc (Fin.castSucc ∘ ρE) (Fin.last m)) σV σE φ))
  | _, _, _, _, m, n, ρV, ρE, σV, σE, .exVSet φ =>
      .exSet (.and
        (.all (.imp (.mem (Fin.last m) (Fin.last n)) (isForgetFormula w (Fin.last m))))
        (translateMSO2Aux w ρV ρE
          (Fin.snoc (Fin.castSucc ∘ σV) (Fin.last n)) (Fin.castSucc ∘ σE) φ))
  | _, _, _, _, m, n, ρV, ρE, σV, σE, .exESet φ =>
      .exSet (.and
        (.all (.imp (.mem (Fin.last m) (Fin.last n)) (isIntroEdgeFormula w (Fin.last m))))
        (translateMSO2Aux w ρV ρE
          (Fin.castSucc ∘ σV) (Fin.snoc (Fin.castSucc ∘ σE) (Fin.last n)) φ))

/-- Computable syntactic interpretation of an `MSO₂` formula into `TreeMSO` over `ParseAlpha w`,
mapping vertex variables to the first `mV` slots and edge variables to the last `mE` slots (and
similarly for set variables) [Kreutzer2011, Lemma 3.28], [CourcelleEngelfriet2012, Section 6.3.5].
-/
@[expose] def translateMSO2 (w : ℕ) {mV mE nV nE : ℕ} (φ : MSO2.Formula mV mE nV nE) :
    TreeMSO.Formula (ParseAlpha w) (mV + mE) (nV + nE) :=
  translateMSO2Aux w (Fin.castAdd mE) (Fin.natAdd mV) (Fin.castAdd nE) (Fin.natAdd nV) φ

/-- Computable syntactic interpretation of an `MSO₁` formula into `TreeMSO` over `ParseAlpha w`
via the `MSO₁`-into-`MSO₂` embedding `MSO2.Formula.ofMSO1`. -/
@[expose] def translateMSO1 (w : ℕ) {m n : ℕ} (φ : MSO1.Formula m n) :
    TreeMSO.Formula (ParseAlpha w) m n :=
  translateMSO2 w (MSO2.Formula.ofMSO1 φ)

/-- Computable syntactic interpretation of an `MSO₂` sentence into a `TreeMSO` sentence over
`ParseAlpha w`. -/
@[expose] def translateSentence (w : ℕ) (φ : MSO2.Sentence) : TreeMSO.Sentence (ParseAlpha w) :=
  translateMSO2 w φ

/-- Computable syntactic interpretation of an `MSO₁` sentence into a `TreeMSO` sentence over
`ParseAlpha w`. -/
@[expose] def translateMSO1Sentence (w : ℕ) (φ : MSO1.Sentence) :
    TreeMSO.Sentence (ParseAlpha w) :=
  translateMSO1 w φ

/-- Set-image correspondence along a subtype equivalence `e : α ≃ {p : β // P p}`. -/
private theorem exists_subset_iff_exists_image {α β : Type*} {P : β → Prop}
    (e : α ≃ {p : β // P p}) (Q : Set β → Prop) :
    (∃ S : Set β, (∀ p ∈ S, P p) ∧ Q S) ↔ ∃ A : Set α, Q ((fun a => (e a).val) '' A) := by
  constructor
  · rintro ⟨S, hS, hQ⟩
    refine ⟨(fun a => (e a).val) ⁻¹' S, ?_⟩
    have heq : (fun a => (e a).val) '' ((fun a => (e a).val) ⁻¹' S) = S := by
      ext p
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hp
        exact ⟨e.symm ⟨p, hS p hp⟩, by simpa using hp, by simp⟩
    rwa [heq]
  · rintro ⟨A, hQ⟩
    exact ⟨(fun a => (e a).val) '' A, fun _ ⟨a, _, ha⟩ => ha ▸ (e a).property, hQ⟩

/-- Element correspondence along a subtype equivalence `e : α ≃ {p : β // P p}`. -/
private theorem exists_elem_iff_exists_val {α β : Type*} {P : β → Prop}
    (e : α ≃ {p : β // P p}) (Q : β → Prop) :
    (∃ p : β, P p ∧ Q p) ↔ ∃ a : α, Q (e a).val :=
  (by simp [Subtype.exists] : (∃ p : β, P p ∧ Q p) ↔ ∃ p : {p : β // P p}, Q p.val).trans
    (e.exists_congr fun _ => Iff.rfl).symm

/-- Fundamental semantic equivalence for `translateMSO2Aux` under any consistent assignment
correspondence on a `ParseTreeCert G w`. -/
theorem realize_translateMSO2Aux_iff {V : Type*} {G : SimpleGraph V} {w : ℕ}
    (C : ParseTreeCert G w) {mV mE nV nE m n : ℕ}
    {ρV : Fin mV → Fin m} {ρE : Fin mE → Fin m} {σV : Fin nV → Fin n} {σE : Fin nE → Fin n}
    (φ : MSO2.Formula mV mE nV nE)
    {vPos : Fin m → C.tree.Pos} {VSet : Fin n → Set C.tree.Pos}
    {v : Fin mV → V} {f : Fin mE → G.edgeSet}
    {U : Fin nV → Set V} {F : Fin nE → Set G.edgeSet}
    (hv : ∀ x, vPos (ρV x) = (C.vertexPosEquiv (v x)).val)
    (hf : ∀ e, vPos (ρE e) = (C.edgePosEquiv (f e)).val)
    (hU : ∀ X, VSet (σV X) = (fun u => (C.vertexPosEquiv u).val) '' U X)
    (hF : ∀ Y, VSet (σE Y) = (fun e => (C.edgePosEquiv e).val) '' F Y) :
    (translateMSO2Aux w ρV ρE σV σE φ).Realize C.tree vPos VSet ↔ φ.Realize G v f U F := by
  have hinjV : Function.Injective (fun u : V => (C.vertexPosEquiv u).val) :=
    Subtype.val_injective.comp C.vertexPosEquiv.injective
  have hinjE : Function.Injective (fun e : G.edgeSet => (C.edgePosEquiv e).val) :=
    Subtype.val_injective.comp C.edgePosEquiv.injective
  induction φ generalizing m n with
  | inc e x =>
    simp only [translateMSO2Aux, realize_incFormula, hv x, hf e, MSO2.Formula.realize_inc]
    exact (C.mem_edge_iff (v x) (f e)).symm
  | eqV x y =>
    simp only [translateMSO2Aux, TreeMSO.Formula.realize_eq, hv x, hv y, hinjV.eq_iff,
      MSO2.Formula.realize_eqV]
  | eqE e₁ e₂ =>
    simp only [translateMSO2Aux, TreeMSO.Formula.realize_eq, hf e₁, hf e₂, hinjE.eq_iff,
      MSO2.Formula.realize_eqE]
  | memV x X =>
    simp only [translateMSO2Aux, TreeMSO.Formula.realize_mem, hv x, hU X, hinjV.mem_set_image,
      MSO2.Formula.realize_memV]
  | memE e Y =>
    simp only [translateMSO2Aux, TreeMSO.Formula.realize_mem, hf e, hF Y, hinjE.mem_set_image,
      MSO2.Formula.realize_memE]
  | falsum => simp [translateMSO2Aux]
  | imp φ ψ ih₁ ih₂ =>
    simp only [translateMSO2Aux, TreeMSO.Formula.realize_imp, MSO2.Formula.realize_imp,
      ih₁ hv hf hU hF, ih₂ hv hf hU hF]
  | exV φ ih =>
    simp only [translateMSO2Aux, TreeMSO.Formula.realize_ex, TreeMSO.Formula.realize_and,
      realize_isForgetFormula, Fin.snoc_last, MSO2.Formula.realize_exV]
    rw [exists_elem_iff_exists_val C.vertexPosEquiv]
    refine exists_congr fun u => ih (vPos := Fin.snoc vPos (C.vertexPosEquiv u).val) (VSet := VSet)
      (v := Fin.snoc v u) (f := f) (U := U) (F := F)
      (Fin.lastCases (by simp) fun x => by simpa [Function.comp_apply] using hv x)
      (fun e => by simpa [Function.comp_apply] using hf e) hU hF
  | exE φ ih =>
    simp only [translateMSO2Aux, TreeMSO.Formula.realize_ex, TreeMSO.Formula.realize_and,
      realize_isIntroEdgeFormula, Fin.snoc_last, MSO2.Formula.realize_exE]
    rw [exists_elem_iff_exists_val C.edgePosEquiv]
    refine exists_congr fun e => ih (vPos := Fin.snoc vPos (C.edgePosEquiv e).val) (VSet := VSet)
      (v := v) (f := Fin.snoc f e) (U := U) (F := F)
      (fun x => by simpa [Function.comp_apply] using hv x)
      (Fin.lastCases (by simp) fun e' => by simpa [Function.comp_apply] using hf e') hU hF
  | exVSet φ ih =>
    simp only [translateMSO2Aux, TreeMSO.Formula.realize_exSet, TreeMSO.Formula.realize_and,
      TreeMSO.Formula.realize_all, TreeMSO.Formula.realize_imp, TreeMSO.Formula.realize_mem,
      realize_isForgetFormula, Fin.snoc_last, MSO2.Formula.realize_exVSet]
    rw [exists_subset_iff_exists_image C.vertexPosEquiv]
    refine exists_congr fun S => ih (vPos := vPos)
      (VSet := Fin.snoc VSet ((fun u => (C.vertexPosEquiv u).val) '' S))
      (v := v) (f := f) (U := Fin.snoc U S) (F := F) hv hf
      (Fin.lastCases (by simp) fun X => by simpa [Function.comp_apply] using hU X)
      (fun Y => by simpa [Function.comp_apply] using hF Y)
  | exESet φ ih =>
    simp only [translateMSO2Aux, TreeMSO.Formula.realize_exSet, TreeMSO.Formula.realize_and,
      TreeMSO.Formula.realize_all, TreeMSO.Formula.realize_imp, TreeMSO.Formula.realize_mem,
      realize_isIntroEdgeFormula, Fin.snoc_last, MSO2.Formula.realize_exESet]
    rw [exists_subset_iff_exists_image C.edgePosEquiv]
    refine exists_congr fun E => ih (vPos := vPos)
      (VSet := Fin.snoc VSet ((fun e => (C.edgePosEquiv e).val) '' E))
      (v := v) (f := f) (U := U) (F := Fin.snoc F E) hv hf
      (fun X => by simpa [Function.comp_apply] using hU X)
      (Fin.lastCases (by simp) fun Y => by simpa [Function.comp_apply] using hF Y)

/-- **Fundamental interpretation equivalence for `MSO₂`** [Kreutzer2011, Lemma 3.28],
[CourcelleEngelfriet2012, Section 6.3.5]: `translateMSO2 w φ` holds in `C.tree` under the encoded
position and set assignments if and only if `φ` holds in `G`. -/
theorem realize_translateMSO2_iff {V : Type*} {G : SimpleGraph V} {w : ℕ}
    (C : ParseTreeCert G w) {mV mE nV nE : ℕ} (φ : MSO2.Formula mV mE nV nE)
    (v : Fin mV → V) (f : Fin mE → G.edgeSet)
    (U : Fin nV → Set V) (F : Fin nE → Set G.edgeSet) :
    (translateMSO2 w φ).Realize C.tree
        (Fin.append (fun x => (C.vertexPosEquiv (v x)).val)
          (fun e => (C.edgePosEquiv (f e)).val))
        (Fin.append (fun X => (fun u => (C.vertexPosEquiv u).val) '' U X)
          (fun Y => (fun e => (C.edgePosEquiv e).val) '' F Y)) ↔
      φ.Realize G v f U F :=
  realize_translateMSO2Aux_iff C φ
    (fun x => Fin.append_left _ _ x) (fun e => Fin.append_right _ _ e)
    (fun X => Fin.append_left _ _ X) (fun Y => Fin.append_right _ _ Y)

/-- **Fundamental interpretation equivalence for `MSO₁`**: `translateMSO1 w φ` holds in `C.tree`
if and only if `φ` holds in `G`. -/
theorem realize_translateMSO1_iff {V : Type*} {G : SimpleGraph V} {w : ℕ}
    (C : ParseTreeCert G w) {m n : ℕ} (φ : MSO1.Formula m n)
    (v : Fin m → V) (U : Fin n → Set V) :
    (translateMSO1 w φ).Realize C.tree
        (fun x => (C.vertexPosEquiv (v x)).val)
        (fun X => (fun u => (C.vertexPosEquiv u).val) '' U X) ↔
      φ.Realize G v U := by
  exact (realize_translateMSO2Aux_iff C (MSO2.Formula.ofMSO1 φ)
    (fun x => by simp) (fun e => e.elim0)
    (fun X => by simp) (fun Y => Y.elim0)).trans
    (MSO2.Formula.realize_ofMSO1_iff G φ v U)

/-- **Sentence interpretation equivalence for `MSO₂`**: `translateSentence w φ` holds in `C.tree`
if and only if `φ` holds in `G`. -/
@[simp, scoped grind =] theorem realize_translateSentence_iff {V : Type*} {G : SimpleGraph V}
    {w : ℕ} (C : ParseTreeCert G w) (φ : MSO2.Sentence) :
    (translateSentence w φ).Realize C.tree Fin.elim0 Fin.elim0 ↔
      φ.Realize G Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 :=
  realize_translateMSO2Aux_iff C φ
    (fun x => x.elim0) (fun e => e.elim0) (fun X => X.elim0) (fun Y => Y.elim0)

/-- **Sentence interpretation equivalence for `MSO₁`**: `translateMSO1Sentence w φ` holds in
`C.tree` if and only if `φ` holds in `G`. -/
@[simp, scoped grind =] theorem realize_translateMSO1Sentence_iff {V : Type*} {G : SimpleGraph V}
    {w : ℕ} (C : ParseTreeCert G w) (φ : MSO1.Sentence) :
    (translateMSO1Sentence w φ).Realize C.tree Fin.elim0 Fin.elim0 ↔
      φ.Realize G Fin.elim0 Fin.elim0 :=
  (realize_translateSentence_iff C (MSO2.Formula.ofMSO1 φ)).trans
    (MSO2.Formula.realize_ofMSO1_iff G φ Fin.elim0 Fin.elim0)

end SyntacticTranslation

/-! ### Regularity of translated parse-tree languages -/

section Recognizability

/-- The language of all `ParseAlpha w` ranked trees satisfying `translateSentence w φ`. This
includes syntactically ill-formed `ParseAlpha w` trees that do not arise from a `ParseTreeCert`; on
valid `ParseTreeCert G w` trees, membership agrees with graph satisfaction of `φ` via
`mem_mso2ParseLanguage_iff`. -/
@[expose] def mso2ParseLanguage (w : ℕ) (φ : MSO2.Sentence) : Set (RTree (ParseAlpha w)) :=
  (translateSentence w φ).language

/-- The language of all `ParseAlpha w` ranked trees satisfying `translateMSO1Sentence w φ`. This
includes syntactically ill-formed `ParseAlpha w` trees that do not arise from a `ParseTreeCert`; on
valid `ParseTreeCert G w` trees, membership agrees with graph satisfaction of `φ` via
`mem_mso1ParseLanguage_iff`. -/
@[expose] def mso1ParseLanguage (w : ℕ) (φ : MSO1.Sentence) : Set (RTree (ParseAlpha w)) :=
  (translateMSO1Sentence w φ).language

/-- A graph's parse-tree certificate belongs to `mso2ParseLanguage w φ` iff `G` satisfies `φ`. -/
@[simp, scoped grind =] theorem mem_mso2ParseLanguage_iff {V : Type*} {G : SimpleGraph V}
    {w : ℕ} (C : ParseTreeCert G w) (φ : MSO2.Sentence) :
    C.tree ∈ mso2ParseLanguage w φ ↔ φ.Realize G Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 :=
  realize_translateSentence_iff C φ

/-- A graph's parse-tree certificate belongs to `mso1ParseLanguage w φ` iff `G` satisfies `φ`. -/
@[simp, scoped grind =] theorem mem_mso1ParseLanguage_iff {V : Type*} {G : SimpleGraph V}
    {w : ℕ} (C : ParseTreeCert G w) (φ : MSO1.Sentence) :
    C.tree ∈ mso1ParseLanguage w φ ↔ φ.Realize G Fin.elim0 Fin.elim0 :=
  realize_translateMSO1Sentence_iff C φ

/-- Regularity of the translated `MSO₂` parse-tree language: for every width `w` and `MSO₂`
sentence `φ`, `mso2ParseLanguage w φ = (translateSentence w φ).language` is a regular tree language
(`Cslib.Automata.Tree.IsRegular`) over all `ParseAlpha w` ranked trees, agreeing with `φ` on valid
`ParseTreeCert G w` trees via `mem_mso2ParseLanguage_iff`.

Note that this is a direct corollary of `Cslib.Logic.TreeMSO.Sentence.isRegular_language` on the
translated sentence over all `ParseAlpha w` trees (including ill-formed trees), and is distinct
from the algebraic HR-recognizability of `MSO₂`-definable graph classes proved in
[Courcelle1990, Theorem 4.4] and [CourcelleEngelfriet2012, Theorem 5.68(2)] (cited here as
background context). -/
theorem isRegular_mso2ParseLanguage (w : ℕ) (φ : MSO2.Sentence) :
    IsRegular (mso2ParseLanguage w φ) :=
  (translateSentence w φ).isRegular_language

/-- Regularity of the translated `MSO₁` parse-tree language: for every width `w` and `MSO₁`
sentence `φ`, `mso1ParseLanguage w φ = (translateMSO1Sentence w φ).language` is a regular tree
language (`Cslib.Automata.Tree.IsRegular`) over all `ParseAlpha w` ranked trees, agreeing with `φ`
on valid `ParseTreeCert G w` trees via `mem_mso1ParseLanguage_iff`.

As with `isRegular_mso2ParseLanguage`, this is a direct corollary of
`Cslib.Logic.TreeMSO.Sentence.isRegular_language` on all `ParseAlpha w` trees (including ill-formed
trees) rather than algebraic HR-recognizability of `MSO₁`-definable graph classes
([Courcelle1990, Theorem 4.4], [CourcelleEngelfriet2012, Theorem 5.68(2)]). -/
theorem isRegular_mso1ParseLanguage (w : ℕ) (φ : MSO1.Sentence) :
    IsRegular (mso1ParseLanguage w φ) :=
  (translateMSO1Sentence w φ).isRegular_language

end Recognizability

/-! ### Explicit size and quantifier-depth bounds -/

section SizeAndDepthBounds

/-- Syntax-tree size upper bound for `translateMSO2Aux`: linear in `φ.size` and quadratic in
`w + 1`. -/
theorem size_translateMSO2Aux_le (w : ℕ) {mV mE nV nE m n : ℕ}
    (ρV : Fin mV → Fin m) (ρE : Fin mE → Fin m) (σV : Fin nV → Fin n) (σE : Fin nE → Fin n)
    (φ : MSO2.Formula mV mE nV nE) :
    (translateMSO2Aux w ρV ρE σV σE φ).size ≤ 187 * (w + 1) ^ 2 * φ.size := by
  have hw : 1 ≤ w + 1 := Nat.succ_pos w
  have hw2 : w + 1 ≤ (w + 1) ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right (w + 1) hw
  have h1 : 1 ≤ (w + 1) ^ 2 := hw.trans hw2
  induction φ generalizing m n with
  | inc e x =>
    simp only [translateMSO2Aux, size_incFormula, MSO2.Formula.size_inc, mul_one]
    have hEq : (8 * (w + 1) + 178) * (w + 1) + 1 = 8 * (w + 1) ^ 2 + 178 * (w + 1) + 1 := by ring
    omega
  | eqV _ _ | eqE _ _ | memV _ _ | memE _ _ | falsum =>
    simp only [translateMSO2Aux, TreeMSO.Formula.size_eq, TreeMSO.Formula.size_mem,
      TreeMSO.Formula.size_falsum, MSO2.Formula.size_eqV, MSO2.Formula.size_eqE,
      MSO2.Formula.size_memV, MSO2.Formula.size_memE, MSO2.Formula.size_falsum, mul_one]
    omega
  | imp φ ψ ih₁ ih₂ =>
    have h₁ := ih₁ ρV ρE σV σE
    have h₂ := ih₂ ρV ρE σV σE
    simp only [translateMSO2Aux, TreeMSO.Formula.size_imp, MSO2.Formula.size_imp, mul_add, mul_one]
    omega
  | exV φ ih =>
    have hφ := ih (Fin.snoc (Fin.castSucc ∘ ρV) (Fin.last m)) (Fin.castSucc ∘ ρE) σV σE
    simp only [translateMSO2Aux, TreeMSO.Formula.size_ex, TreeMSO.Formula.size_and,
      size_isForgetFormula, MSO2.Formula.size_exV, mul_add, mul_one]
    omega
  | exE φ ih =>
    have hφ := ih (Fin.castSucc ∘ ρV) (Fin.snoc (Fin.castSucc ∘ ρE) (Fin.last m)) σV σE
    simp only [translateMSO2Aux, TreeMSO.Formula.size_ex, TreeMSO.Formula.size_and,
      size_isIntroEdgeFormula, MSO2.Formula.size_exE, mul_add, mul_one, ← sq]
    omega
  | exVSet φ ih =>
    have hφ := ih ρV ρE (Fin.snoc (Fin.castSucc ∘ σV) (Fin.last n)) (Fin.castSucc ∘ σE)
    simp only [translateMSO2Aux, TreeMSO.Formula.size_exSet, TreeMSO.Formula.size_and,
      TreeMSO.Formula.size_all, TreeMSO.Formula.size_imp, TreeMSO.Formula.size_mem,
      size_isForgetFormula, MSO2.Formula.size_exVSet, mul_add, mul_one]
    omega
  | exESet φ ih =>
    have hφ := ih ρV ρE (Fin.castSucc ∘ σV) (Fin.snoc (Fin.castSucc ∘ σE) (Fin.last n))
    simp only [translateMSO2Aux, TreeMSO.Formula.size_exSet, TreeMSO.Formula.size_and,
      TreeMSO.Formula.size_all, TreeMSO.Formula.size_imp, TreeMSO.Formula.size_mem,
      size_isIntroEdgeFormula, MSO2.Formula.size_exESet, mul_add, mul_one, ← sq]
    omega

/-- Syntax-tree size upper bound for `translateMSO2`:
`(translateMSO2 w φ).size ≤ 187 * (w + 1) ^ 2 * φ.size`. -/
theorem size_translateMSO2_le (w : ℕ) {mV mE nV nE : ℕ} (φ : MSO2.Formula mV mE nV nE) :
    (translateMSO2 w φ).size ≤ 187 * (w + 1) ^ 2 * φ.size :=
  size_translateMSO2Aux_le w _ _ _ _ φ

/-- Syntax-tree size upper bound for `translateMSO1`:
`(translateMSO1 w φ).size ≤ 2992 * (w + 1) ^ 2 * φ.size`. -/
theorem size_translateMSO1_le (w : ℕ) {m n : ℕ} (φ : MSO1.Formula m n) :
    (translateMSO1 w φ).size ≤ 2992 * (w + 1) ^ 2 * φ.size := by
  have h1 := size_translateMSO2_le w (MSO2.Formula.ofMSO1 φ)
  have h2 := MSO2.Formula.size_ofMSO1_le φ
  calc (translateMSO1 w φ).size
      ≤ 187 * (w + 1) ^ 2 * (MSO2.Formula.ofMSO1 φ).size := h1
    _ ≤ 187 * (w + 1) ^ 2 * (16 * φ.size) := Nat.mul_le_mul_left _ h2
    _ = 2992 * (w + 1) ^ 2 * φ.size := by ring

/-- Quantifier-depth upper bound for `translateMSO2Aux`: additive overhead at most `4`. -/
theorem qdepth_translateMSO2Aux_le (w : ℕ) {mV mE nV nE m n : ℕ}
    (ρV : Fin mV → Fin m) (ρE : Fin mE → Fin m) (σV : Fin nV → Fin n) (σE : Fin nE → Fin n)
    (φ : MSO2.Formula mV mE nV nE) :
    (translateMSO2Aux w ρV ρE σV σE φ).qdepth ≤ φ.qdepth + 4 := by
  induction φ generalizing m n with
  | inc e x => simp [translateMSO2Aux]
  | eqV _ _ | eqE _ _ | memV _ _ | memE _ _ | falsum => simp [translateMSO2Aux]
  | imp φ ψ ih₁ ih₂ =>
    have h₁ := ih₁ ρV ρE σV σE
    have h₂ := ih₂ ρV ρE σV σE
    simp only [translateMSO2Aux, TreeMSO.Formula.qdepth_imp, MSO2.Formula.qdepth_imp]
    omega
  | exV φ ih =>
    have hφ := ih (Fin.snoc (Fin.castSucc ∘ ρV) (Fin.last m)) (Fin.castSucc ∘ ρE) σV σE
    simp only [translateMSO2Aux, TreeMSO.Formula.qdepth_ex, TreeMSO.Formula.qdepth_and,
      qdepth_isForgetFormula, MSO2.Formula.qdepth_exV]
    omega
  | exE φ ih =>
    have hφ := ih (Fin.castSucc ∘ ρV) (Fin.snoc (Fin.castSucc ∘ ρE) (Fin.last m)) σV σE
    simp only [translateMSO2Aux, TreeMSO.Formula.qdepth_ex, TreeMSO.Formula.qdepth_and,
      qdepth_isIntroEdgeFormula, MSO2.Formula.qdepth_exE]
    omega
  | exVSet φ ih =>
    have hφ := ih ρV ρE (Fin.snoc (Fin.castSucc ∘ σV) (Fin.last n)) (Fin.castSucc ∘ σE)
    simp only [translateMSO2Aux, TreeMSO.Formula.qdepth_exSet, TreeMSO.Formula.qdepth_and,
      TreeMSO.Formula.qdepth_all, TreeMSO.Formula.qdepth_imp, TreeMSO.Formula.qdepth_mem,
      qdepth_isForgetFormula, MSO2.Formula.qdepth_exVSet]
    omega
  | exESet φ ih =>
    have hφ := ih ρV ρE (Fin.castSucc ∘ σV) (Fin.snoc (Fin.castSucc ∘ σE) (Fin.last n))
    simp only [translateMSO2Aux, TreeMSO.Formula.qdepth_exSet, TreeMSO.Formula.qdepth_and,
      TreeMSO.Formula.qdepth_all, TreeMSO.Formula.qdepth_imp, TreeMSO.Formula.qdepth_mem,
      qdepth_isIntroEdgeFormula, MSO2.Formula.qdepth_exESet]
    omega

/-- Quantifier-depth upper bound for `translateMSO2`: `(translateMSO2 w φ).qdepth ≤ φ.qdepth + 4`.
-/
theorem qdepth_translateMSO2_le (w : ℕ) {mV mE nV nE : ℕ} (φ : MSO2.Formula mV mE nV nE) :
    (translateMSO2 w φ).qdepth ≤ φ.qdepth + 4 :=
  qdepth_translateMSO2Aux_le w _ _ _ _ φ

/-- Quantifier-depth upper bound for `translateMSO1`: `(translateMSO1 w φ).qdepth ≤ φ.qdepth + 5`.
-/
theorem qdepth_translateMSO1_le (w : ℕ) {m n : ℕ} (φ : MSO1.Formula m n) :
    (translateMSO1 w φ).qdepth ≤ φ.qdepth + 5 := by
  dsimp only [translateMSO1]
  have h1 := qdepth_translateMSO2_le w (MSO2.Formula.ofMSO1 φ)
  have h2 := MSO2.Formula.qdepth_ofMSO1_le φ
  omega

end SizeAndDepthBounds

/-! ### Non-vacuity and boundary witnesses -/

section Witnesses

private example :
    (TreeMSO.Formula.isPrefix (A := ParseAlpha 0) (n := 0)
      (0 : Fin 2) (1 : Fin 2)).size = 40 := rfl

private example :
    (TreeMSO.Formula.isPrefix (A := ParseAlpha 0) (n := 0)
      (0 : Fin 2) (1 : Fin 2)).qdepth = 3 := by decide

private example : (translateSentence 0 MSO2.Formula.falsum).size = 1 := rfl

private example :
    let G : SimpleGraph (Fin 2) := ⊤
    let T : Cslib.SimpleGraph.EdgeNiceTree (Fin 2) :=
      .forget 0 (.forget 1 (.introduceEdge 0 1 (.introduceVertex 1 (.introduceVertex 0 .leaf))))
    let E : Cslib.SimpleGraph.EdgeNiceTreeDecomposition G :=
      { tree := T
        localValid := by
          simp [T, G, Cslib.SimpleGraph.EdgeNiceTree.LocalValid,
            Cslib.SimpleGraph.EdgeNiceTree.bag, Cslib.SimpleGraph.EdgeNiceTree.subtreeVerts,
            Cslib.SimpleGraph.EdgeNiceTree.subtreeEdges]
        bag_root := by decide
        verts_eq := by decide
        edges_cover := by
          intro e
          induction e using Sym2.ind with
          | _ a b =>
            fin_cases a <;> fin_cases b <;>
              simp [T, G, Cslib.SimpleGraph.EdgeNiceTree.subtreeEdges] }
    (toParseTreeCert E 1 (by decide)).tree ∈ mso1ParseLanguage 1 (MSO1.Sentence.colorable 2) := by
  intro G T E
  rw [mem_mso1ParseLanguage_iff, MSO1.Sentence.realize_colorable_iff]
  exact ⟨SimpleGraph.Coloring.mk id (fun h => h)⟩

end Witnesses

end Cslib.Logic.GraphMSO
