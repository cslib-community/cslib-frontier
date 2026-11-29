/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.QuantifierRank
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Semantics
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Quantifier Number, Prenex Prefixes, and Pebbled Structures

This module develops syntactic and model-theoretic foundations for studying the total number of
quantifiers in first-order formulas and multi-structural games over relational-and-constant
vocabularies:

## Main definitions

* `Cslib.Logics.FirstOrder.MultiStructural.quantifierCount`: total number of quantifiers
  occurring in a bounded first-order formula.
* `Cslib.Logics.FirstOrder.MultiStructural.Quantifier`, `HasPrefix`, `applyPrefix`,
  `RealizePrefix`: existential/universal quantifier prefixes of prenex formulas and their
  semantics.
* `Cslib.Logics.FirstOrder.MultiStructural.HasNoHigherFunctions`: class of first-order
  languages with no function symbols of arity at least `1` (relations and constants only).
* `Cslib.Logics.FirstOrder.MultiStructural.PebbledStructure`, `MatchingPair`: nonempty
  `L`-structures equipped with `k` pebbles and partial isomorphisms preserving equality, constants,
  and relations.
* `Cslib.Logics.FirstOrder.MultiStructural.AtomFact`, `atomicType`, `atomicDiagramFormula`:
  atomic types and characterizing quantifier-free formulas over finite relational-and-constant
  vocabularies.

## Main results

* `Cslib.Logics.FirstOrder.MultiStructural.quantifierRank_le_quantifierCount`: quantifier
  rank never exceeds total quantifier count.
* `Cslib.Logics.FirstOrder.MultiStructural.quantifierCount_toPrenex`: Mathlib's prenex
  conversion preserves exact quantifier count.
* `Cslib.Logics.FirstOrder.MultiStructural.exists_hasPrefix_toPrenex`: every bounded
  formula has an equivalent prenex normal form whose prefix length equals its quantifier count.
* `Cslib.Logics.FirstOrder.MultiStructural.MatchingPair.satisfies_iff_of_isQF`: matching
  pairs satisfy the same quantifier-free formulas over languages without higher-arity functions.
* `Cslib.Logics.FirstOrder.MultiStructural.satisfies_atomicDiagramFormula`: over finite
  relational-and-constant vocabularies, atomic diagrams characterize atomic types up to
  quantifier-free satisfaction.

## References and Source Mapping

* Fagin, Lenchner, Regan, and Vyas, *Multi-structural games and number of quantifiers*, LMCS
  (https://lmcs.episciences.org/15161/pdf):
  - `msGameWins_iff_exists_quantifierCount_le`: Theorem 1.2 (quantifier-number equivalence for
    bounded formulas with an initial pebble assignment over finite relational-and-constant
    vocabularies).
  - `spoilerWinsWithPattern_iff_exists_hasPrefix`: Theorem 1.3 (fixed-prefix equivalence).
-/

public section

universe u v w w'

open FirstOrder Language Structure

namespace Cslib.Logics.FirstOrder.MultiStructural

/-! ### Quantifier count and prenex prefixes -/

section QuantifierCount

variable {L : Language.{u, v}} {α β : Type*}

/-- The total number of quantifiers occurring in a bounded first-order formula.
In Mathlib's `BoundedFormula`, negation, conjunction, and disjunction are built from `imp` and
`falsum`, and existential quantification is `φ.not.all.not`, so every quantifier contributes `1`
and Boolean connectives sum the counts of their subformulas. -/
def quantifierCount : ∀ {n : ℕ}, L.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => quantifierCount φ + quantifierCount ψ
  | _, .all φ => quantifierCount φ + 1

@[simp]
theorem quantifierCount_falsum {n : ℕ} :
    quantifierCount (.falsum : L.BoundedFormula α n) = 0 := by
  rw [quantifierCount]

@[simp]
theorem quantifierCount_bot {n : ℕ} :
    quantifierCount (⊥ : L.BoundedFormula α n) = 0 :=
  quantifierCount_falsum

@[simp]
theorem quantifierCount_equal {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    quantifierCount (.equal t₁ t₂ : L.BoundedFormula α n) = 0 := by
  rw [quantifierCount]

@[simp]
theorem quantifierCount_bdEqual {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    quantifierCount (t₁.bdEqual t₂) = 0 :=
  quantifierCount_equal t₁ t₂

@[simp]
theorem quantifierCount_rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    quantifierCount (.rel R ts : L.BoundedFormula α n) = 0 := by
  rw [quantifierCount]

@[simp]
theorem quantifierCount_relations_boundedFormula {n l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    quantifierCount (R.boundedFormula ts) = 0 :=
  quantifierCount_rel R ts

@[simp]
theorem quantifierCount_imp {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    quantifierCount (φ.imp ψ) = quantifierCount φ + quantifierCount ψ := by
  rw [quantifierCount]

@[simp]
theorem quantifierCount_all {n : ℕ} (φ : L.BoundedFormula α (n + 1)) :
    quantifierCount φ.all = quantifierCount φ + 1 := by
  rw [quantifierCount]

@[simp]
theorem quantifierCount_not {n : ℕ} (φ : L.BoundedFormula α n) :
    quantifierCount φ.not = quantifierCount φ := by
  simp only [BoundedFormula.not, quantifierCount_imp, quantifierCount_bot, add_zero]

@[simp]
theorem quantifierCount_ex {n : ℕ} (φ : L.BoundedFormula α (n + 1)) :
    quantifierCount φ.ex = quantifierCount φ + 1 := by
  simp only [BoundedFormula.ex, quantifierCount_not, quantifierCount_all]

@[simp]
theorem quantifierCount_top {n : ℕ} :
    quantifierCount (⊤ : L.BoundedFormula α n) = 0 := by
  simp only [Top.top, quantifierCount_not, quantifierCount_bot]

@[simp]
theorem quantifierCount_inf {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    quantifierCount (φ ⊓ ψ) = quantifierCount φ + quantifierCount ψ := by
  simp only [Min.min, quantifierCount_not, quantifierCount_imp]

@[simp]
theorem quantifierCount_sup {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    quantifierCount (φ ⊔ ψ) = quantifierCount φ + quantifierCount ψ := by
  simp only [Max.max, quantifierCount_imp, quantifierCount_not]

@[simp]
theorem quantifierCount_castLE {m m' : ℕ} (h : m ≤ m') (φ : L.BoundedFormula α m) :
    quantifierCount (φ.castLE h) = quantifierCount φ := by
  induction φ generalizing m' with
  | falsum => simp only [BoundedFormula.castLE, quantifierCount_falsum]
  | equal => simp only [BoundedFormula.castLE, quantifierCount_equal]
  | rel => simp only [BoundedFormula.castLE, quantifierCount_rel]
  | imp _ _ ih₁ ih₂ => simp only [BoundedFormula.castLE, quantifierCount_imp, ih₁, ih₂]
  | all _ ih => simp only [BoundedFormula.castLE, quantifierCount_all, ih]

theorem quantifierCount_mapTermRel {L' : Language} {g : ℕ → ℕ}
    (ft : ∀ n, L.Term (α ⊕ Fin n) → L'.Term (β ⊕ Fin (g n)))
    (fr : ∀ n, L.Relations n → L'.Relations n)
    (h : ∀ n, L'.BoundedFormula β (g (n + 1)) → L'.BoundedFormula β (g n + 1))
    (hh : ∀ n ψ, quantifierCount (h n ψ) = quantifierCount ψ)
    {n : ℕ} (φ : L.BoundedFormula α n) :
    quantifierCount (φ.mapTermRel ft fr h) = quantifierCount φ := by
  induction φ with
  | falsum => simp only [BoundedFormula.mapTermRel, quantifierCount_falsum]
  | equal => simp only [BoundedFormula.mapTermRel, quantifierCount_equal]
  | rel => simp only [BoundedFormula.mapTermRel, quantifierCount_rel]
  | imp _ _ ih₁ ih₂ => simp only [BoundedFormula.mapTermRel, quantifierCount_imp, ih₁, ih₂]
  | all _ ih => simp only [BoundedFormula.mapTermRel, quantifierCount_all, hh, ih]

@[simp]
theorem quantifierCount_liftAt {n : ℕ} (k m : ℕ) (φ : L.BoundedFormula α n) :
    quantifierCount (φ.liftAt k m) = quantifierCount φ :=
  quantifierCount_mapTermRel _ _ _ (fun _ _ => quantifierCount_castLE _ _) φ

@[simp]
theorem quantifierCount_relabel {n k : ℕ} (g : α → β ⊕ Fin n) (φ : L.BoundedFormula α k) :
    quantifierCount (φ.relabel g) = quantifierCount φ :=
  quantifierCount_mapTermRel _ _ _ (fun _ _ => quantifierCount_castLE _ _) φ

/-- Quantifier rank is always at most the total quantifier count. -/
theorem quantifierRank_le_quantifierCount {n : ℕ} (φ : L.BoundedFormula α n) :
    Cslib.Logic.FO.quantifierRank φ ≤ quantifierCount φ := by
  induction φ with
  | falsum => simp only [Cslib.Logic.FO.quantifierRank_falsum, quantifierCount_falsum, le_refl]
  | equal => simp only [Cslib.Logic.FO.quantifierRank_equal, quantifierCount_equal, le_refl]
  | rel => simp only [Cslib.Logic.FO.quantifierRank_rel, quantifierCount_rel, le_refl]
  | imp _ _ ih₁ ih₂ =>
    simp only [Cslib.Logic.FO.quantifierRank_imp, quantifierCount_imp, max_le_iff]
    omega
  | all _ ih =>
    simp only [Cslib.Logic.FO.quantifierRank_all, quantifierCount_all]
    omega

/-- A quantifier-free formula has quantifier count `0`. -/
theorem quantifierCount_eq_zero_of_isQF {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsQF) :
    quantifierCount φ = 0 := by
  induction h with
  | falsum => exact quantifierCount_falsum
  | of_isAtomic hA =>
    cases hA with
    | equal => exact quantifierCount_bdEqual _ _
    | rel => exact quantifierCount_relations_boundedFormula _ _
  | imp _ _ ih₁ ih₂ => simp only [quantifierCount_imp, ih₁, ih₂]

private theorem quantifierCount_toPrenexImpRight {n : ℕ} {φ ψ : L.BoundedFormula α n}
    (hφ : φ.IsQF) (hψ : ψ.IsPrenex) :
    quantifierCount (φ.toPrenexImpRight ψ) = quantifierCount ψ := by
  induction hψ with
  | of_isQF hψ =>
    rw [hψ.toPrenexImpRight, quantifierCount_imp, quantifierCount_eq_zero_of_isQF hφ, zero_add]
  | all _ ih =>
    rw [BoundedFormula.toPrenexImpRight, quantifierCount_all, quantifierCount_all, ih hφ.liftAt]
  | ex _ ih =>
    unfold BoundedFormula.toPrenexImpRight
    rw [quantifierCount_ex, quantifierCount_ex, ih hφ.liftAt]

private theorem quantifierCount_toPrenexImp {n : ℕ} {φ ψ : L.BoundedFormula α n}
    (hφ : φ.IsPrenex) (hψ : ψ.IsPrenex) :
    quantifierCount (φ.toPrenexImp ψ) = quantifierCount φ + quantifierCount ψ := by
  induction hφ with
  | of_isQF hφ =>
    rw [hφ.toPrenexImp, quantifierCount_toPrenexImpRight hφ hψ,
      quantifierCount_eq_zero_of_isQF hφ, zero_add]
  | all _ ih =>
    unfold BoundedFormula.toPrenexImp
    rw [quantifierCount_ex, quantifierCount_all, ih hψ.liftAt, quantifierCount_liftAt]
    omega
  | ex _ ih =>
    unfold BoundedFormula.toPrenexImp
    rw [quantifierCount_all, quantifierCount_ex, ih hψ.liftAt, quantifierCount_liftAt]
    omega

/-- Converting a bounded formula to prenex normal form via `BoundedFormula.toPrenex` preserves the
exact number of quantifiers. -/
@[simp]
theorem quantifierCount_toPrenex {n : ℕ} (φ : L.BoundedFormula α n) :
    quantifierCount φ.toPrenex = quantifierCount φ := by
  induction φ with
  | falsum => simp only [BoundedFormula.toPrenex, quantifierCount_bot, quantifierCount_falsum]
  | equal => simp only [BoundedFormula.toPrenex, quantifierCount_bdEqual, quantifierCount_equal]
  | rel => simp only [BoundedFormula.toPrenex, quantifierCount_rel]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [BoundedFormula.toPrenex, quantifierCount_toPrenexImp φ₁.toPrenex_isPrenex
      φ₂.toPrenex_isPrenex, ih₁, ih₂, quantifierCount_imp]
  | all φ ih =>
    rw [BoundedFormula.toPrenex, quantifierCount_all, quantifierCount_all, ih]

/-- A quantifier symbol in a prenex prefix or multi-structural game pattern (`∃` or `∀`). -/
inductive Quantifier : Type
  /-- Existential quantifier (`∃`, corresponding to Spoiler playing on the left side `𝒜`). -/
  | ex
  /-- Universal quantifier (`∀`, corresponding to Spoiler playing on the right side `ℬ`). -/
  | all
  deriving DecidableEq, Repr

/-- The dual quantifier (`∃ ↔ ∀`). -/
@[expose] def Quantifier.dual : Quantifier → Quantifier
  | .ex => .all
  | .all => .ex

@[simp]
theorem Quantifier.dual_ex : Quantifier.ex.dual = .all := rfl

@[simp]
theorem Quantifier.dual_all : Quantifier.all.dual = .ex := rfl

@[simp]
theorem Quantifier.dual_dual (q : Quantifier) : q.dual.dual = q := by
  cases q <;> rfl

/-- Equivalence between `Quantifier` and `Bool` for finite counting arguments. -/
def Quantifier.equivBool : Quantifier ≃ Bool where
  toFun
    | .ex => true
    | .all => false
  invFun
    | true => .ex
    | false => .all
  left_inv q := by cases q <;> rfl
  right_inv b := by cases b <;> rfl

instance instFintypeQuantifier : Fintype Quantifier :=
  Fintype.ofEquiv Bool Quantifier.equivBool.symm

@[simp]
theorem Fintype.card_quantifier : Fintype.card Quantifier = 2 := by
  rw [Fintype.card_congr Quantifier.equivBool, Fintype.card_bool]

/-- `HasPrefix P φ` asserts that `φ` is a prenex formula whose quantifier prefix is `P`. -/
inductive HasPrefix : List Quantifier → ∀ {k : ℕ}, L.BoundedFormula α k → Prop
  | qf {k : ℕ} {φ : L.BoundedFormula α k} (h : φ.IsQF) : HasPrefix [] φ
  | ex {P : List Quantifier} {k : ℕ} {φ : L.BoundedFormula α (k + 1)} (h : HasPrefix P φ) :
      HasPrefix (.ex :: P) φ.ex
  | all {P : List Quantifier} {k : ℕ} {φ : L.BoundedFormula α (k + 1)} (h : HasPrefix P φ) :
      HasPrefix (.all :: P) φ.all

theorem HasPrefix.isPrenex {P : List Quantifier} {k : ℕ} {φ : L.BoundedFormula α k}
    (h : HasPrefix P φ) : φ.IsPrenex := by
  induction h with
  | qf hqf => exact hqf.isPrenex
  | ex _ ih => exact ih.ex
  | all _ ih => exact ih.all

theorem HasPrefix.quantifierCount_eq {P : List Quantifier} {k : ℕ} {φ : L.BoundedFormula α k}
    (h : HasPrefix P φ) : quantifierCount φ = P.length := by
  induction h with
  | qf hqf => exact quantifierCount_eq_zero_of_isQF hqf
  | ex _ ih => simp only [quantifierCount_ex, ih, List.length_cons]
  | all _ ih => simp only [quantifierCount_all, ih, List.length_cons]

theorem HasPrefix.quantifierRank_eq {P : List Quantifier} {k : ℕ} {φ : L.BoundedFormula α k}
    (h : HasPrefix P φ) : Cslib.Logic.FO.quantifierRank φ = P.length := by
  induction h with
  | qf hqf =>
    induction hqf with
    | falsum => exact Cslib.Logic.FO.quantifierRank_falsum
    | of_isAtomic hA =>
      cases hA with
      | equal => exact Cslib.Logic.FO.quantifierRank_bdEqual _ _
      | rel => exact Cslib.Logic.FO.quantifierRank_relations_boundedFormula _ _
    | imp _ _ ih₁ ih₂ => simp only [Cslib.Logic.FO.quantifierRank_imp, ih₁, ih₂, max_self]
  | ex _ ih => simp only [Cslib.Logic.FO.quantifierRank_ex, ih, List.length_cons]
  | all _ ih => simp only [Cslib.Logic.FO.quantifierRank_all, ih, List.length_cons]

theorem isPrenex_iff_exists_hasPrefix {k : ℕ} {φ : L.BoundedFormula α k} :
    φ.IsPrenex ↔ ∃ P : List Quantifier, HasPrefix P φ := by
  constructor
  · intro h
    induction h with
    | of_isQF hqf => exact ⟨[], .qf hqf⟩
    | all _ ih =>
      obtain ⟨P, hP⟩ := ih
      exact ⟨.all :: P, .all hP⟩
    | ex _ ih =>
      obtain ⟨P, hP⟩ := ih
      exact ⟨.ex :: P, .ex hP⟩
  · rintro ⟨_, h⟩
    exact h.isPrenex

/-- Every bounded formula has an equivalent prenex normal form (`φ.toPrenex`) whose quantifier
prefix length equals `quantifierCount φ`. -/
theorem exists_hasPrefix_toPrenex {k : ℕ} (φ : L.BoundedFormula α k) :
    ∃ P : List Quantifier, HasPrefix P φ.toPrenex ∧ P.length = quantifierCount φ := by
  obtain ⟨P, hP⟩ := isPrenex_iff_exists_hasPrefix.1 φ.toPrenex_isPrenex
  exact ⟨P, hP, by rw [← hP.quantifierCount_eq, quantifierCount_toPrenex]⟩

/-- Apply a quantifier prefix `P` to a matrix formula `ψ`. -/
def applyPrefix : ∀ (P : List Quantifier) {k : ℕ},
    L.BoundedFormula α (k + P.length) → L.BoundedFormula α k
  | [], _, ψ => ψ
  | .ex :: P, k, ψ => (applyPrefix P (k := k + 1) (ψ.castLE (by simp; omega))).ex
  | .all :: P, k, ψ => (applyPrefix P (k := k + 1) (ψ.castLE (by simp; omega))).all

theorem hasPrefix_applyPrefix {P : List Quantifier} {k : ℕ}
    {ψ : L.BoundedFormula α (k + P.length)} (hψ : ψ.IsQF) :
    HasPrefix P (applyPrefix P ψ) := by
  induction P generalizing k with
  | nil => exact .qf hψ
  | cons q P ih =>
    cases q with
    | ex =>
      simp only [applyPrefix]
      exact .ex (ih hψ.castLE)
    | all =>
      simp only [applyPrefix]
      exact .all (ih hψ.castLE)

/-- Realization of a quantifier prefix `P` applied to a predicate `R` on `(k + P.length)`-tuples. -/
def RealizePrefix {M : Type w} :
    ∀ (P : List Quantifier) {k : ℕ}, ((Fin (k + P.length) → M) → Prop) → (Fin k → M) → Prop
  | [], _, R, xs => R xs
  | .ex :: P, k, R, xs =>
      ∃ a : M, RealizePrefix P (fun ys => R (ys ∘ Fin.cast (by simp; omega))) (Fin.snoc xs a)
  | .all :: P, k, R, xs =>
      ∀ a : M, RealizePrefix P (fun ys => R (ys ∘ Fin.cast (by simp; omega))) (Fin.snoc xs a)

theorem realize_applyPrefix {M : Type w} [L.Structure M] (P : List Quantifier) {k : ℕ}
    (ψ : L.BoundedFormula α (k + P.length)) (v : α → M) (xs : Fin k → M) :
    (applyPrefix P ψ).Realize v xs ↔
      RealizePrefix P (fun ys => ψ.Realize v ys) xs := by
  induction P generalizing k with
  | nil => rfl
  | cons q P ih =>
    have hlen : k + 1 + P.length = k + (q :: P).length := by simp only [List.length_cons]; omega
    cases q with
    | ex =>
      simp only [applyPrefix, RealizePrefix, BoundedFormula.realize_ex]
      refine exists_congr fun a => (ih (ψ.castLE hlen.symm.le) (Fin.snoc xs a)).trans ?_
      have hfun : (fun ys : Fin (k + 1 + P.length) → M => (ψ.castLE hlen.symm.le).Realize v ys) =
          (fun ys => ψ.Realize v (ys ∘ Fin.cast hlen.symm)) := by
        funext ys
        exact propext (BoundedFormula.realize_castLE_of_eq hlen.symm)
      rw [hfun]
    | all =>
      simp only [applyPrefix, RealizePrefix, BoundedFormula.realize_all]
      refine forall_congr' fun a => (ih (ψ.castLE hlen.symm.le) (Fin.snoc xs a)).trans ?_
      have hfun : (fun ys : Fin (k + 1 + P.length) → M => (ψ.castLE hlen.symm.le).Realize v ys) =
          (fun ys => ψ.Realize v (ys ∘ Fin.cast hlen.symm)) := by
        funext ys
        exact propext (BoundedFormula.realize_castLE_of_eq hlen.symm)
      rw [hfun]

theorem HasPrefix.exists_realizePrefix {P : List Quantifier} {k : ℕ} {φ : L.BoundedFormula α k}
    (h : HasPrefix P φ) :
    ∃ ψ : L.BoundedFormula α (k + P.length), ψ.IsQF ∧
      ∀ {M : Type w} [L.Structure M] (v : α → M) (xs : Fin k → M),
        φ.Realize v xs ↔ RealizePrefix P (fun ys => ψ.Realize v ys) xs := by
  induction h with
  | qf hqf => exact ⟨_, hqf, fun _ _ => Iff.rfl⟩
  | @ex P k φ _ ih =>
    obtain ⟨ψ, hψ, hiff⟩ := ih
    have hlen : k + 1 + P.length = k + (Quantifier.ex :: P).length := by
      simp only [List.length_cons]; omega
    refine ⟨ψ.castLE hlen.le, hψ.castLE, fun {M} _ v xs => ?_⟩
    simp only [RealizePrefix, BoundedFormula.realize_ex]
    refine exists_congr fun a => (hiff v (Fin.snoc xs a)).trans ?_
    have hfun : (fun ys : Fin (k + 1 + P.length) → M =>
        (ψ.castLE hlen.le).Realize v (ys ∘ Fin.cast hlen.symm)) =
        (fun ys => ψ.Realize v ys) := by
      funext ys
      exact propext (by
        rw [BoundedFormula.realize_castLE_of_eq hlen]
        have hcomp : (ys ∘ Fin.cast hlen.symm) ∘ Fin.cast hlen = ys := by
          funext i; simp
        rw [hcomp])
    rw [hfun]
  | @all P k φ _ ih =>
    obtain ⟨ψ, hψ, hiff⟩ := ih
    have hlen : k + 1 + P.length = k + (Quantifier.all :: P).length := by
      simp only [List.length_cons]; omega
    refine ⟨ψ.castLE hlen.le, hψ.castLE, fun {M} _ v xs => ?_⟩
    simp only [RealizePrefix, BoundedFormula.realize_all]
    refine forall_congr' fun a => (hiff v (Fin.snoc xs a)).trans ?_
    have hfun : (fun ys : Fin (k + 1 + P.length) → M =>
        (ψ.castLE hlen.le).Realize v (ys ∘ Fin.cast hlen.symm)) =
        (fun ys => ψ.Realize v ys) := by
      funext ys
      exact propext (by
        rw [BoundedFormula.realize_castLE_of_eq hlen]
        have hcomp : (ys ∘ Fin.cast hlen.symm) ∘ Fin.cast hlen = ys := by
          funext i; simp
        rw [hcomp])
    rw [hfun]

end QuantifierCount

/-! ### Pebbled structures and matching pairs -/

section PebbledStructures

/-- A vocabulary with no function symbols of arity `≥ 1` (only relation and constant symbols). -/
class HasNoHigherFunctions (L : Language.{u, v}) : Prop where
  /-- No function symbols of positive arity exist. -/
  isEmpty_functions : ∀ n : ℕ, IsEmpty (L.Functions (n + 1))

/-- A nonempty `L`-structure equipped with `k` pebbles. -/
structure PebbledStructure (L : Language.{u, v}) (k : ℕ) : Type (max u v (w + 1)) where
  /-- Underlying universe of the structure. -/
  carrier : Type w
  /-- Interpretation of `L` on `carrier`. -/
  struct : L.Structure carrier
  /-- Structures in multi-structural games have nonempty universes. -/
  nonempty : Nonempty carrier
  /-- Placement of the `k` pebbles. -/
  pebbles : Fin k → carrier

namespace PebbledStructure

variable {L : Language.{u, v}}

/-- Place a new pebble at element `a` of `A`. Exposed so `(A.addPebble a).carrier = A.carrier`
and `(A.addPebble a).struct = A.struct` hold definitionally. -/
@[expose] def addPebble {k : ℕ} (A : PebbledStructure.{u, v, w} L k) (a : A.carrier) :
    PebbledStructure.{u, v, w} L (k + 1) where
  carrier := A.carrier
  struct := A.struct
  nonempty := A.nonempty
  pebbles := Fin.snoc A.pebbles a

/-- Reindex the pebbles of a `k'`-pebbled structure along a map `σ : Fin k → Fin k'`. Exposed so
`carrier`, `struct`, and `nonempty` are definitionally unchanged. -/
@[expose] def reind {k k' : ℕ} (σ : Fin k → Fin k')
    (A : PebbledStructure.{u, v, w} L k') : PebbledStructure.{u, v, w} L k where
  carrier := A.carrier
  struct := A.struct
  nonempty := A.nonempty
  pebbles := A.pebbles ∘ σ

/-- Cast the pebble count of a pebbled structure along an equality `k = k'`. Exposed so
`carrier`, `struct`, and `nonempty` are definitionally unchanged. -/
@[expose] def castCount {k k' : ℕ} (h : k = k')
    (A : PebbledStructure.{u, v, w} L k) : PebbledStructure.{u, v, w} L k' where
  carrier := A.carrier
  struct := A.struct
  nonempty := A.nonempty
  pebbles := A.pebbles ∘ Fin.cast h.symm

theorem eq_of_pebbles_eq {k : ℕ} {A B : PebbledStructure.{u, v, w} L k}
    (hc : A.carrier = B.carrier) (hs : HEq A.struct B.struct)
    (hp : HEq A.pebbles B.pebbles) : A = B := by
  cases A; cases B; dsimp at hc; subst hc; cases hs; cases hp; rfl

theorem addPebble_pebbles {k : ℕ} (A : PebbledStructure.{u, v, w} L k) (a : A.carrier) :
    (A.addPebble a).pebbles = Fin.snoc A.pebbles a := rfl

theorem reind_pebbles {k k' : ℕ} (σ : Fin k → Fin k') (A : PebbledStructure.{u, v, w} L k') :
    (A.reind σ).pebbles = A.pebbles ∘ σ := rfl

theorem castCount_pebbles {k k' : ℕ} (h : k = k') (A : PebbledStructure.{u, v, w} L k) :
    (A.castCount h).pebbles = A.pebbles ∘ Fin.cast h.symm := rfl

theorem castCount_rfl {k : ℕ} (A : PebbledStructure.{u, v, w} L k) :
    A.castCount rfl = A := by
  cases A; rfl

theorem castCount_addPebble {k k' : ℕ} (h : k = k') (h' : k + 1 = k' + 1)
    (A : PebbledStructure.{u, v, w} L k) (a : A.carrier) :
    (A.addPebble a).castCount h' = (A.castCount h).addPebble a := by
  cases A with
  | mk carrier struct nonempty pebbles =>
    simp only [castCount, addPebble]
    congr 1
    funext i
    induction i using Fin.lastCases with
    | last =>
      have hl : Fin.cast h'.symm (Fin.last k') = Fin.last k := by ext; simp [h]
      simp only [Function.comp_apply, hl, Fin.snoc_last]
    | cast j =>
      have hc : Fin.cast h'.symm j.castSucc = (Fin.cast h.symm j).castSucc := by ext; simp
      simp only [Function.comp_apply, hc, Fin.snoc_castSucc]

theorem castCount_reind {k k' m m' : ℕ} (h1 : k = k') (h2 : m = m')
    (σ : Fin k' → Fin m') (τ : Fin k → Fin m)
    (hστ : ∀ i : Fin k', (σ i).val = (τ (Fin.cast h1.symm i)).val)
    (A : PebbledStructure.{u, v, w} L m) :
    (A.castCount h2).reind σ = (A.reind τ).castCount h1 := by
  cases A with
  | mk carrier struct nonempty pebbles =>
    simp only [castCount, reind]
    congr 1
    funext i
    simp only [Function.comp_apply]
    congr 1
    ext
    simpa only [Fin.val_cast] using hστ i

/-- Evaluate a pebble index or constant symbol in `A`. -/
def evalAtom {k : ℕ} (A : PebbledStructure.{u, v, w} L k) :
    Fin k ⊕ L.Constants → A.carrier
  | .inl i => A.pebbles i
  | .inr c => A.struct.funMap c Fin.elim0

@[simp]
theorem evalAtom_inl {k : ℕ} (A : PebbledStructure.{u, v, w} L k) (i : Fin k) :
    A.evalAtom (.inl i) = A.pebbles i := by
  rw [evalAtom]

@[simp]
theorem evalAtom_inr {k : ℕ} (A : PebbledStructure.{u, v, w} L k) (c : L.Constants) :
    A.evalAtom (.inr c) = A.struct.funMap c Fin.elim0 := by
  rw [evalAtom]

theorem evalAtom_addPebble_castSucc {k : ℕ} (A : PebbledStructure.{u, v, w} L k) (a : A.carrier)
    (i : Fin k) : (A.addPebble a).evalAtom (.inl i.castSucc) = A.evalAtom (.inl i) := by
  simp [evalAtom, addPebble]

theorem evalAtom_addPebble_last {k : ℕ} (A : PebbledStructure.{u, v, w} L k) (a : A.carrier) :
    (A.addPebble a).evalAtom (.inl (Fin.last k)) = a := by
  simp [evalAtom, addPebble]

theorem evalAtom_addPebble_inr {k : ℕ} (A : PebbledStructure.{u, v, w} L k) (a : A.carrier)
    (c : L.Constants) : (A.addPebble a).evalAtom (.inr c) = A.evalAtom (.inr c) := by
  cases A; rw [evalAtom_inr, evalAtom_inr]; rfl

/-- Satisfaction of a bounded formula with `k` bound variables on a `k`-pebbled structure. -/
def Satisfies {k : ℕ} (A : PebbledStructure.{u, v, w} L k)
    (φ : L.BoundedFormula Empty k) : Prop :=
  @BoundedFormula.Realize L A.carrier A.struct Empty k φ Empty.elim A.pebbles

theorem satisfies_iff_realize {k : ℕ} (A : PebbledStructure.{u, v, w} L k)
    (φ : L.BoundedFormula Empty k) :
    A.Satisfies φ ↔
      @BoundedFormula.Realize L A.carrier A.struct Empty k φ Empty.elim A.pebbles := Iff.rfl

theorem satisfies_ex_iff {k : ℕ} (A : PebbledStructure.{u, v, w} L k)
    (φ : L.BoundedFormula Empty (k + 1)) :
    A.Satisfies φ.ex ↔ ∃ a : A.carrier, (A.addPebble a).Satisfies φ := by
  let _ := A.struct
  exact BoundedFormula.realize_ex

theorem satisfies_all_iff {k : ℕ} (A : PebbledStructure.{u, v, w} L k)
    (φ : L.BoundedFormula Empty (k + 1)) :
    A.Satisfies φ.all ↔ ∀ a : A.carrier, (A.addPebble a).Satisfies φ := by
  let _ := A.struct
  exact BoundedFormula.realize_all

theorem satisfies_not_iff {k : ℕ} (A : PebbledStructure.{u, v, w} L k)
    (φ : L.BoundedFormula Empty k) :
    A.Satisfies φ.not ↔ ¬ A.Satisfies φ := by
  let _ := A.struct
  exact BoundedFormula.realize_not

theorem satisfies_imp_iff {k : ℕ} (A : PebbledStructure.{u, v, w} L k)
    (φ ψ : L.BoundedFormula Empty k) :
    A.Satisfies (φ.imp ψ) ↔ (A.Satisfies φ → A.Satisfies ψ) := by
  let _ := A.struct
  exact BoundedFormula.realize_imp

theorem satisfies_liftAt_one {k : ℕ} (A : PebbledStructure.{u, v, w} L k) (a : A.carrier)
    (φ : L.BoundedFormula Empty k) :
    (A.addPebble a).Satisfies (φ.liftAt 1 k) ↔ A.Satisfies φ := by
  let _ := A.struct
  change (φ.liftAt 1 k).Realize Empty.elim (Fin.snoc A.pebbles a) ↔ φ.Realize Empty.elim A.pebbles
  rw [BoundedFormula.realize_liftAt_one_self, Fin.snoc_comp_castSucc]

theorem satisfies_iSup_iff {k : ℕ} {ι : Type*} [Finite ι] (A : PebbledStructure.{u, v, w} L k)
    (f : ι → L.BoundedFormula Empty k) :
    A.Satisfies (BoundedFormula.iSup f) ↔ ∃ i, A.Satisfies (f i) := by
  let _ := A.struct
  exact BoundedFormula.realize_iSup

theorem satisfies_toPrenex_iff {k : ℕ} (A : PebbledStructure.{u, v, w} L k)
    (φ : L.BoundedFormula Empty k) :
    A.Satisfies φ.toPrenex ↔ A.Satisfies φ := by
  let _ := A.struct
  let _ := A.nonempty
  exact BoundedFormula.realize_toPrenex φ

/-- Lift a pebble index map `σ : Fin k → Fin k'` by appending the newly placed pebble at the end. -/
def liftIndexMap {k k' : ℕ} (σ : Fin k → Fin k') : Fin (k + 1) → Fin (k' + 1) :=
  Fin.lastCases (Fin.last k') (fun i => (σ i).castSucc)

@[simp]
theorem liftIndexMap_last {k k' : ℕ} (σ : Fin k → Fin k') :
    liftIndexMap σ (Fin.last k) = Fin.last k' := by
  simp only [liftIndexMap, Fin.lastCases_last]

@[simp]
theorem liftIndexMap_castSucc {k k' : ℕ} (σ : Fin k → Fin k') (i : Fin k) :
    liftIndexMap σ i.castSucc = (σ i).castSucc := by
  simp only [liftIndexMap, Fin.lastCases_castSucc]

theorem reind_addPebble {k k' : ℕ} (σ : Fin k → Fin k')
    (A : PebbledStructure.{u, v, w} L k') (a : A.carrier) :
    (A.addPebble a).reind (liftIndexMap σ) = (A.reind σ).addPebble a := by
  cases A with
  | mk carrier struct nonempty pebbles =>
    simp only [reind, addPebble]
    congr 1
    funext i
    induction i using Fin.lastCases with
    | last => simp [liftIndexMap]
    | cast j => simp [liftIndexMap]

theorem reind_castSucc_addPebble {k : ℕ}
    (A : PebbledStructure.{u, v, w} L k) (a : A.carrier) :
    (A.addPebble a).reind Fin.castSucc = A := by
  cases A with
  | mk carrier struct nonempty pebbles =>
    simp only [reind, addPebble]
    congr 1
    funext i
    simp

end PebbledStructure

/-- Two `k`-pebbled `L`-structures form a *matching pair* if sending each pebble `aᵢ ↦ bᵢ` and
each constant `cᴬ ↦ cᴮ` induces an isomorphism of substructures. -/
structure MatchingPair {L : Language.{u, v}} {k : ℕ}
    (A : PebbledStructure.{u, v, w} L k) (B : PebbledStructure.{u, v, w'} L k) : Prop where
  /-- Equalities among pebbles and constants agree. -/
  eq_iff : ∀ x y : Fin k ⊕ L.Constants,
    A.evalAtom x = A.evalAtom y ↔ B.evalAtom x = B.evalAtom y
  /-- Relations on pebbles and constants agree. -/
  rel_iff : ∀ {l : ℕ} (R : L.Relations l) (f : Fin l → Fin k ⊕ L.Constants),
    A.struct.RelMap R (A.evalAtom ∘ f) ↔ B.struct.RelMap R (B.evalAtom ∘ f)

theorem MatchingPair.refl {L : Language.{u, v}} {k : ℕ}
    (A : PebbledStructure.{u, v, w} L k) : MatchingPair A A :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem MatchingPair.symm {L : Language.{u, v}} {k : ℕ}
    {A : PebbledStructure.{u, v, w} L k} {B : PebbledStructure.{u, v, w'} L k}
    (h : MatchingPair A B) : MatchingPair B A :=
  ⟨fun x y => (h.eq_iff x y).symm, fun R f => (h.rel_iff R f).symm⟩

theorem MatchingPair.trans {L : Language.{u, v}} {k : ℕ}
    {A : PebbledStructure.{u, v, w} L k} {B : PebbledStructure.{u, v, w'} L k}
    {C : PebbledStructure.{u, v, w} L k}
    (h₁ : MatchingPair A B) (h₂ : MatchingPair B C) : MatchingPair A C :=
  ⟨fun x y => (h₁.eq_iff x y).trans (h₂.eq_iff x y),
    fun R f => (h₁.rel_iff R f).trans (h₂.rel_iff R f)⟩

theorem MatchingPair.reind {L : Language.{u, v}} {k k' : ℕ} (σ : Fin k → Fin k')
    {A : PebbledStructure.{u, v, w} L k'} {B : PebbledStructure.{u, v, w'} L k'}
    (h : MatchingPair A B) : MatchingPair (A.reind σ) (B.reind σ) := by
  rcases A with ⟨cA, sA, nA, pA⟩
  rcases B with ⟨cB, sB, nB, pB⟩
  let lift : Fin k ⊕ L.Constants → Fin k' ⊕ L.Constants := Sum.map σ id
  have hevalA : ∀ x,
      (PebbledStructure.reind σ ⟨cA, sA, nA, pA⟩).evalAtom x =
        (⟨cA, sA, nA, pA⟩ : PebbledStructure L k').evalAtom (lift x) := by
    rintro (i | c) <;> rfl
  have hevalB : ∀ x,
      (PebbledStructure.reind σ ⟨cB, sB, nB, pB⟩).evalAtom x =
        (⟨cB, sB, nB, pB⟩ : PebbledStructure L k').evalAtom (lift x) := by
    rintro (i | c) <;> rfl
  refine ⟨fun x y => ?_, fun R f => ?_⟩
  · simp only [hevalA, hevalB]
    exact h.eq_iff (lift x) (lift y)
  · have hA : (PebbledStructure.reind σ ⟨cA, sA, nA, pA⟩).evalAtom ∘ f =
        (⟨cA, sA, nA, pA⟩ : PebbledStructure L k').evalAtom ∘ (lift ∘ f) :=
      funext fun i => hevalA (f i)
    have hB : (PebbledStructure.reind σ ⟨cB, sB, nB, pB⟩).evalAtom ∘ f =
        (⟨cB, sB, nB, pB⟩ : PebbledStructure L k').evalAtom ∘ (lift ∘ f) :=
      funext fun i => hevalB (f i)
    exact (iff_of_eq (congrArg (sA.RelMap R) hA)).trans
      ((h.rel_iff R (lift ∘ f)).trans (iff_of_eq (congrArg (sB.RelMap R) hB)).symm)

/-- Removing the last pebble from a matching pair preserves being a matching pair. -/
theorem MatchingPair.of_addPebble {L : Language.{u, v}} {k : ℕ}
    {A : PebbledStructure.{u, v, w} L k} {B : PebbledStructure.{u, v, w'} L k}
    {a : A.carrier} {b : B.carrier}
    (h : MatchingPair (A.addPebble a) (B.addPebble b)) : MatchingPair A B := by
  have hre := h.reind Fin.castSucc
  rwa [PebbledStructure.reind_castSucc_addPebble, PebbledStructure.reind_castSucc_addPebble] at hre

theorem matchingPair_castCount_iff {L : Language.{u, v}} {k k' : ℕ} (h : k = k')
    (A : PebbledStructure.{u, v, w} L k) (B : PebbledStructure.{u, v, w'} L k) :
    MatchingPair (A.castCount h) (B.castCount h) ↔ MatchingPair A B := by
  subst h
  constructor
  · intro hm
    have h1 := hm.reind id
    have hA : (A.castCount rfl).reind id = A := by cases A; rfl
    have hB : (B.castCount rfl).reind id = B := by cases B; rfl
    rwa [hA, hB] at h1
  · intro hm
    have h1 := hm.reind id
    have hA : A.reind id = A.castCount rfl := by cases A; rfl
    have hB : B.reind id = B.castCount rfl := by cases B; rfl
    rwa [hA, hB] at h1

/-- Every term over a language with no higher-arity function symbols is either a variable or a
constant symbol. -/
private def termAtom {L : Language.{u, v}} [HasNoHigherFunctions L] {k : ℕ} :
    L.Term (Empty ⊕ Fin k) → Fin k ⊕ L.Constants
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => .inl i
  | .func (l := 0) c _ => .inr c
  | .func (l := _ + 1) f _ => (HasNoHigherFunctions.isEmpty_functions _).elim f

private theorem realize_term_eq_evalAtom {L : Language.{u, v}} [HasNoHigherFunctions L] {k : ℕ}
    (A : PebbledStructure.{u, v, w} L k) (t : L.Term (Empty ⊕ Fin k)) :
    @Term.realize L A.carrier A.struct (Empty ⊕ Fin k) (Sum.elim Empty.elim A.pebbles) t =
      A.evalAtom (termAtom t) := by
  cases t with
  | var x =>
    rcases x with e | i
    · exact Empty.elim e
    · rfl
  | @func l f ts =>
    cases l with
    | zero =>
      simp only [Term.realize, termAtom, PebbledStructure.evalAtom]
      congr 1
      funext i
      exact i.elim0
    | succ m => exact (HasNoHigherFunctions.isEmpty_functions m).elim f

/-- Matching pairs satisfy the same quantifier-free formulas when `L` has no function symbols of
arity `≥ 1`. -/
theorem MatchingPair.satisfies_iff_of_isQF {L : Language.{u, v}} [HasNoHigherFunctions L] {k : ℕ}
    {A : PebbledStructure.{u, v, w} L k} {B : PebbledStructure.{u, v, w'} L k}
    (h : MatchingPair A B) {φ : L.BoundedFormula Empty k} (hφ : φ.IsQF) :
    A.Satisfies φ ↔ B.Satisfies φ := by
  induction hφ with
  | falsum => exact Iff.rfl
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ =>
      simp only [PebbledStructure.Satisfies, BoundedFormula.realize_bdEqual,
        realize_term_eq_evalAtom]
      exact h.eq_iff (termAtom t₁) (termAtom t₂)
    | rel R ts =>
      simp only [PebbledStructure.Satisfies, BoundedFormula.realize_rel,
        realize_term_eq_evalAtom]
      exact h.rel_iff R (fun i => termAtom (ts i))
  | imp _ _ ih₁ ih₂ =>
    rw [PebbledStructure.satisfies_imp_iff, PebbledStructure.satisfies_imp_iff]
    exact imp_congr ih₁ ih₂

/-! ### Atomic diagrams for finite relational-constant vocabularies -/

section AtomicDiagram

/-- Indices of atomic facts (equalities and relations) over `k` pebbles and all constants of `L`. -/
abbrev AtomFact (L : Language.{u, v}) (k : ℕ) : Type (max u v) :=
  ULift.{v} ((Fin k ⊕ L.Constants) × (Fin k ⊕ L.Constants)) ⊕
    Σ R : Σ l, L.Relations l, Fin R.1 → Fin k ⊕ L.Constants

instance instFiniteAtomFact (L : Language.{u, v})
    [Finite (Σ l, L.Relations l)] [Finite L.Constants] (k : ℕ) :
    Finite (AtomFact L k) := by
  have : Finite (Fin k ⊕ L.Constants) := inferInstance
  have : Finite ((Fin k ⊕ L.Constants) × (Fin k ⊕ L.Constants)) := inferInstance
  have : Finite (ULift.{v} ((Fin k ⊕ L.Constants) × (Fin k ⊕ L.Constants))) :=
    Finite.of_equiv _ Equiv.ulift.symm
  have : Finite (Σ R : Σ l, L.Relations l, Fin R.1 → Fin k ⊕ L.Constants) := inferInstance
  exact inferInstanceAs (Finite (_ ⊕ _))

/-- Term representing a pebble index or constant symbol. -/
def atomTerm {L : Language.{u, v}} {k : ℕ} :
    Fin k ⊕ L.Constants → L.Term (Empty ⊕ Fin k)
  | .inl i => .var (.inr i)
  | .inr c => .func c Fin.elim0

private theorem realize_atomTerm {L : Language.{u, v}} {k : ℕ}
    (A : PebbledStructure.{u, v, w} L k) (x : Fin k ⊕ L.Constants) :
    @Term.realize L A.carrier A.struct (Empty ⊕ Fin k) (Sum.elim Empty.elim A.pebbles)
      (atomTerm x) = A.evalAtom x := by
  cases x with
  | inl i => rfl
  | inr c =>
    simp only [atomTerm, Term.realize, PebbledStructure.evalAtom]
    congr 1
    funext i
    exact i.elim0

/-- Atomic bounded formula corresponding to an `AtomFact`. -/
def AtomFact.formula {L : Language.{u, v}} {k : ℕ} :
    AtomFact L k → L.BoundedFormula Empty k
  | .inl ⟨(x, y)⟩ => (atomTerm x).bdEqual (atomTerm y)
  | .inr ⟨⟨_, R⟩, f⟩ => R.boundedFormula (fun i => atomTerm (f i))

theorem AtomFact.isAtomic {L : Language.{u, v}} {k : ℕ} (a : AtomFact L k) :
    a.formula.IsAtomic := by
  rcases a with ⟨⟨x, y⟩⟩ | ⟨⟨_, R⟩, f⟩
  · exact .equal _ _
  · exact .rel _ _

/-- Whether an atomic fact holds in a `k`-pebbled structure `A`. -/
def AtomFact.Holds {L : Language.{u, v}} {k : ℕ}
    (A : PebbledStructure.{u, v, w} L k) : AtomFact L k → Prop
  | .inl ⟨(x, y)⟩ => A.evalAtom x = A.evalAtom y
  | .inr ⟨⟨_, R⟩, f⟩ => A.struct.RelMap R (A.evalAtom ∘ f)

theorem AtomFact.satisfies_formula {L : Language.{u, v}} {k : ℕ}
    (A : PebbledStructure.{u, v, w} L k) (a : AtomFact L k) :
    A.Satisfies a.formula ↔ a.Holds A := by
  rcases a with ⟨⟨x, y⟩⟩ | ⟨⟨_, R⟩, f⟩
  · simp only [AtomFact.formula, AtomFact.Holds, PebbledStructure.Satisfies,
      BoundedFormula.realize_bdEqual, realize_atomTerm]
  · simp only [AtomFact.formula, AtomFact.Holds, PebbledStructure.Satisfies,
      BoundedFormula.realize_rel, realize_atomTerm]
    rfl

/-- The atomic type of a `k`-pebbled structure: the set of all atomic facts holding on it. -/
def atomicType {L : Language.{u, v}} {k : ℕ}
    (A : PebbledStructure.{u, v, w} L k) : Set (AtomFact L k) :=
  { a | a.Holds A }

theorem matchingPair_iff_atomicType_eq {L : Language.{u, v}} {k : ℕ}
    {A : PebbledStructure.{u, v, w} L k} {B : PebbledStructure.{u, v, w'} L k} :
    MatchingPair A B ↔ atomicType A = atomicType B := by
  rw [Set.ext_iff]
  constructor
  · rintro ⟨heq, hrel⟩ (⟨⟨x, y⟩⟩ | ⟨⟨_, R⟩, f⟩)
    · exact heq x y
    · exact hrel R f
  · intro h
    exact ⟨fun x y => h (.inl ⟨(x, y)⟩), fun R f => h (.inr ⟨⟨_, R⟩, f⟩)⟩

/-- A finite conjunction of quantifier-free formulas is quantifier-free. -/
theorem isQF_iInf {L : Language.{u, v}} {ι : Type*} [Finite ι] {k : ℕ}
    (f : ι → L.BoundedFormula Empty k) (h : ∀ i, (f i).IsQF) :
    (BoundedFormula.iInf f).IsQF := by
  unfold BoundedFormula.iInf
  suffices ∀ l : List ι, ((l.map f).foldr (· ⊓ ·) ⊤).IsQF from this _
  intro l
  induction l with
  | nil => exact .top
  | cons a l ih => exact (h a).inf ih

/-- A finite disjunction of quantifier-free formulas is quantifier-free. -/
theorem isQF_iSup {L : Language.{u, v}} {ι : Type*} [Finite ι] {k : ℕ}
    (f : ι → L.BoundedFormula Empty k) (h : ∀ i, (f i).IsQF) :
    (BoundedFormula.iSup f).IsQF := by
  unfold BoundedFormula.iSup
  suffices ∀ l : List ι, ((l.map f).foldr (· ⊔ ·) ⊥).IsQF from this _
  intro l
  induction l with
  | nil => exact BoundedFormula.isQF_bot
  | cons a l ih => exact (h a).sup ih

/-- The quantifier-free formula characterizing an atomic type `T : Set (AtomFact L k)`. -/
noncomputable def atomicDiagramFormula {L : Language.{u, v}}
    [Finite (Σ l, L.Relations l)] [Finite L.Constants] {k : ℕ}
    (T : Set (AtomFact L k)) : L.BoundedFormula Empty k :=
  let := Classical.decPred (· ∈ T)
  BoundedFormula.iInf fun a : AtomFact L k => if a ∈ T then a.formula else a.formula.not

theorem isQF_atomicDiagramFormula {L : Language.{u, v}}
    [Finite (Σ l, L.Relations l)] [Finite L.Constants] {k : ℕ}
    (T : Set (AtomFact L k)) : (atomicDiagramFormula T).IsQF := by
  refine isQF_iInf _ fun a => ?_
  split_ifs
  · exact a.isAtomic.isQF
  · exact a.isAtomic.isQF.not

theorem satisfies_atomicDiagramFormula {L : Language.{u, v}}
    [Finite (Σ l, L.Relations l)] [Finite L.Constants] {k : ℕ}
    (T : Set (AtomFact L k)) (A : PebbledStructure.{u, v, w} L k) :
    A.Satisfies (atomicDiagramFormula T) ↔ atomicType A = T := by
  let _ := A.struct
  simp only [atomicDiagramFormula, PebbledStructure.Satisfies, BoundedFormula.realize_iInf,
    atomicType, Set.ext_iff, Set.mem_ofPred_eq]
  refine forall_congr' fun a => ?_
  by_cases ha : a ∈ T
  · simp only [ha, ↓reduceIte, iff_true]
    exact a.satisfies_formula A
  · simp only [ha, ↓reduceIte, BoundedFormula.realize_not, iff_false]
    exact not_congr (a.satisfies_formula A)

end AtomicDiagram

end PebbledStructures

end Cslib.Logics.FirstOrder.MultiStructural
