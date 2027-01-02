/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.RSUV.SharpModel
import CslibFrontier.Tactic.FirstOrder.Simp

/-!
# Flat Syntactic Translation `φ ↦ φ^b` (`ℒ_A^2 → L_{S_2}`)

This module formalizes the polarity-aware syntactic flat translation `φ ↦ φ^b` from two-sorted
bounded formulas `BoundedFormula2` into single-sorted `L_{S_2}` formulas ([CookNguyen2010], §8H.3):

* `FlatCtx`: maps two-sorted number variables to `L_{S_2}` value terms paired with binary-length
  witness terms, and string variables to `L_{S_2}` terms.
* `flatNumTerm`, `flatNumWitness`, `bitSigma1`, `bitPi1`, `flatFormulaAux`, `flatSentence`:
  polarity-aware translation keeping `Σᵢᴮ` formulas in `Σ^b_{max 1 i}` and `Πᵢᴮ` formulas in
  `Π^b_{max 1 i}`.
* Satisfaction equivalence `realize_flatFormulaAux` and `realize_flatSentence` across `M^#` for
  every model `M ⊨ S^1_2`.

All `[CookNguyen2010]` locators follow the September 3, 2008 author draft numbering recorded in
`manual/sources/bounded-arithmetic.md`.

## Main definitions

* `Cslib.Logic.BoundedArithmetic.RSUV.FlatCtx`, `FlatCtx.empty`, `FlatCtx.consNum`,
  `FlatCtx.consStr`, `FlatCtx.Ok`: syntactic translation context and semantic validity predicate.
* `Cslib.Logic.BoundedArithmetic.RSUV.flatNumTerm`, `flatNumWitness`: flat translation of `ℒ_A^2`
  number terms and their syntactic length witnesses.
* `Cslib.Logic.BoundedArithmetic.RSUV.bitSigma1`, `bitPi1`: `Σ^b_1` and `Π^b_1` encodings of
  `Bit(y, X) = 1`.
* `Cslib.Logic.BoundedArithmetic.RSUV.flatFormulaAux`, `flatSentence`: polarity-aware flat
  translation of `BoundedFormula2` formulas and closed sentences.

## Main results

* `Cslib.Logic.BoundedArithmetic.RSUV.flatFormulaAux_hasBoundedRank`, `flatSentence_isSigmaB`:
  bounded quantifier rank preservation (`Σᵢᴮ → Σ^b_{max 1 i}`, `Πᵢᴮ → Π^b_{max 1 i}`).
* `Cslib.Logic.BoundedArithmetic.RSUV.realize_flatNumTerm`, `flatNumTerm_le_len_flatNumWitness`:
  evaluation soundness and witness-length bounding for `flatNumTerm`.
* `Cslib.Logic.BoundedArithmetic.RSUV.realize_bitSigma1`, `realize_bitPi1`,
  `realize_flatFormulaAux`, `realize_flatSentence`: satisfaction equivalence of `φ^b` in `M` with
  `φ` in `M^#`.

## References

* G. Takeuti, *RSUV Isomorphisms*, in *Arithmetic, Proof Theory, and Computational Complexity*
  (1993), pp. 364-386 (`Takeuti1993`); [S. Cook and P. Nguyen, *Logical Foundations of Proof
  Complexity*][CookNguyen2010] (September 3, 2008 author draft), §8H.3.
* Direct repository dependencies and references:
  * Edward Lockhart, `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
    Apache-2.0), `CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Models.lean` (co-authored with
    Samuel Schlesinger, commit `c43304dd18191cf53d0a74e49b3799b7a7a00786`) and
    `CslibFrontier/Logics/BoundedArithmetic/VPV.lean` (commit
    `aae92eda7e6abbb9c14209be41845f4b5377d89f`): `L2NumTerm`, `BoundedFormula2`, and `Env`.
  * Samuel Schlesinger, `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
    Apache-2.0), `CslibFrontier/Logics/BoundedArithmetic/SingleSorted/Basic.lean`: `ls2Lang`,
    `HasBoundedRank`, and `s2Theory`.
-/

namespace Cslib.Logic.BoundedArithmetic.RSUV

open FirstOrder Language Cslib.Logic.FO
open Cslib.Logic.BoundedArithmetic
open Cslib.Logic.BoundedArithmetic.SingleSorted

universe u

public section

local notation:max "z₀" => zVal (R := fun _ => PEmpty)
local notation:max "Sₘ" => sVal (R := fun _ => PEmpty)
local notation:max "o₀" => sVal (R := fun _ => PEmpty) (zVal (R := fun _ => PEmpty))
local infixl:65 " +ₘ " => addVal (R := fun _ => PEmpty)
local infixl:70 " *ₘ " => mulVal (R := fun _ => PEmpty)
local notation:max "lenₘ" => lenVal (R := fun _ => PEmpty)
local infixl:75 " #ₘ " => smashVal (R := fun _ => PEmpty)
local infix:50 " ≤ₘ " => leRel (R := fun _ => PEmpty)

/-! ### 1. Flat Translation Context and Syntax -/

/-- Context mapping two-sorted variables in `Γ` to `L_{S_2}` terms and length witnesses. -/
structure FlatCtx (Γ : List Sort2) (α : Type) (n : ℕ) where
  /-- Term representing each number variable. -/
  numVal : ScopedVar Γ .num → ls2Lang.Term (α ⊕ Fin n)
  /-- Witness string term whose binary length bounds each number variable. -/
  numWit : ScopedVar Γ .num → ls2Lang.Term (α ⊕ Fin n)
  /-- Term representing each string variable. -/
  strTerm : ScopedVar Γ .str → ls2Lang.Term (α ⊕ Fin n)

/-- Empty `FlatCtx` for closed two-sorted sentences. -/
@[expose] def FlatCtx.empty : FlatCtx [] Empty 0 where
  numVal v := nomatch v
  numWit v := nomatch v
  strTerm v := nomatch v

/-- Extend a `FlatCtx` with a bound number variable witnessed by `wit`. -/
@[expose] def FlatCtx.consNum {Γ : List Sort2} {α : Type} {n : ℕ}
    (wit : ls2Lang.Term (α ⊕ Fin n)) (ctx : FlatCtx Γ α n) : FlatCtx (.num :: Γ) α (n + 1) where
  numVal
    | .here => Term.var (Sum.inr (Fin.last n))
    | .there x => (ctx.numVal x).relabel (Sum.map id Fin.castSucc)
  numWit
    | .here => wit.relabel (Sum.map id Fin.castSucc)
    | .there x => (ctx.numWit x).relabel (Sum.map id Fin.castSucc)
  strTerm
    | .there X => (ctx.strTerm X).relabel (Sum.map id Fin.castSucc)

/-- Extend a `FlatCtx` with a bound string variable. -/
@[expose] def FlatCtx.consStr {Γ : List Sort2} {α : Type} {n : ℕ}
    (ctx : FlatCtx Γ α n) : FlatCtx (.str :: Γ) α (n + 1) where
  numVal
    | .there x => (ctx.numVal x).relabel (Sum.map id Fin.castSucc)
  numWit
    | .there x => (ctx.numWit x).relabel (Sum.map id Fin.castSucc)
  strTerm
    | .here => Term.var (Sum.inr (Fin.last n))
    | .there X => (ctx.strTerm X).relabel (Sum.map id Fin.castSucc)

/-- Semantic validity of a `FlatCtx` against an environment `ρ` in `M^#`. -/
@[expose] def FlatCtx.Ok {M : Type u} [ls2Lang.Structure M]
    {Γ : List Sort2} {α : Type} {n : ℕ} (ctx : FlatCtx Γ α n) (ρ : Env (Log M) M Γ)
    (v : α → M) (xs : Fin n → M) : Prop :=
  (∀ x : ScopedVar Γ .num, (ctx.numVal x).realize (Sum.elim v xs) = (ρ x).val ∧
    (ρ x).val ≤ₘ lenₘ ((ctx.numWit x).realize (Sum.elim v xs))) ∧
  (∀ X : ScopedVar Γ .str, (ctx.strTerm X).realize (Sum.elim v xs) = ρ X)

/-- Flat `L_{S_2}` translation of an `L2NumTerm`. -/
@[expose] def flatNumTerm {Γ : List Sort2} {α : Type} {n : ℕ} (ctx : FlatCtx Γ α n) :
    L2NumTerm Γ → ls2Lang.Term (α ⊕ Fin n)
  | .var x => ctx.numVal x
  | .zero => ls2Zero
  | .one => ls2Succ ls2Zero
  | .add a b => ls2Add (flatNumTerm ctx a) (flatNumTerm ctx b)
  | .mul a b => ls2Mul (flatNumTerm ctx a) (flatNumTerm ctx b)
  | .len X => ls2Len (ctx.strTerm X)

/-- Syntactic `L_{S_2}` witness term whose binary length bounds `flatNumTerm ctx t`. -/
@[expose] def flatNumWitness {Γ : List Sort2} {α : Type} {n : ℕ} (ctx : FlatCtx Γ α n) :
    L2NumTerm Γ → ls2Lang.Term (α ⊕ Fin n)
  | .var x => ctx.numWit x
  | .zero => ls2Zero
  | .one => ls2Succ ls2Zero
  | .add a b => ls2Smash (ls2Succ (flatNumWitness ctx a)) (ls2Succ (flatNumWitness ctx b))
  | .mul a b => ls2Smash (flatNumWitness ctx a) (flatNumWitness ctx b)
  | .len X => ctx.strTerm X

/-- `Σ^b_1` `L_{S_2}` encoding of `Bit(y, X) = 1` given a length witness `w` for `y ≤ |w|`. -/
@[expose] def bitSigma1 {α : Type} {n : ℕ} (X y w : ls2Lang.Term (α ⊕ Fin n)) :
    ls2Lang.BoundedFormula α n :=
  let lift3 (t : ls2Lang.Term (α ⊕ Fin n)) :=
    t.relabel (Sum.map id (fun i => i.castSucc.castSucc.castSucc))
  let vU2 : ls2Lang.Term (α ⊕ Fin (n + 2)) := Term.var (Sum.inr (Fin.last n).castSucc)
  let vU3 : ls2Lang.Term (α ⊕ Fin (n + 3)) := Term.var (Sum.inr (Fin.last n).castSucc.castSucc)
  let vQ3 : ls2Lang.Term (α ⊕ Fin (n + 3)) := Term.var (Sum.inr (Fin.last (n + 1)).castSucc)
  let vR3 : ls2Lang.Term (α ⊕ Fin (n + 3)) := Term.var (Sum.inr (Fin.last (n + 2)))
  let pU3 := ls2Smash (ls2Succ ls2Zero) vU3
  let cond := (ls2Len vU3).bdEqual (lift3 y) ⊓ (ls2LeBD vR3 pU3 ⊓ ∼(vR3.bdEqual pU3)) ⊓
    (lift3 X).bdEqual (ls2Add (ls2Mul vQ3 pU3) vR3)
  let oddQ := vQ3.bdEqual (ls2Succ (ls2Mul (ls2Succ (ls2Succ ls2Zero)) (ls2Half vQ3)))
  ls2BEx (ls2Smash (ls2Succ ls2Zero) w)
    (ls2BEx (X.relabel (Sum.map id Fin.castSucc))
      (ls2BEx (ls2Smash (ls2Succ ls2Zero) vU2) (cond ⊓ oddQ)))

/-- `Π^b_1` `L_{S_2}` encoding of `Bit(y, X) = 1` given a length witness `w` for `y ≤ |w|`. -/
@[expose] def bitPi1 {α : Type} {n : ℕ} (X y w : ls2Lang.Term (α ⊕ Fin n)) :
    ls2Lang.BoundedFormula α n :=
  let lift3 (t : ls2Lang.Term (α ⊕ Fin n)) :=
    t.relabel (Sum.map id (fun i => i.castSucc.castSucc.castSucc))
  let vU2 : ls2Lang.Term (α ⊕ Fin (n + 2)) := Term.var (Sum.inr (Fin.last n).castSucc)
  let vU3 : ls2Lang.Term (α ⊕ Fin (n + 3)) := Term.var (Sum.inr (Fin.last n).castSucc.castSucc)
  let vQ3 : ls2Lang.Term (α ⊕ Fin (n + 3)) := Term.var (Sum.inr (Fin.last (n + 1)).castSucc)
  let vR3 : ls2Lang.Term (α ⊕ Fin (n + 3)) := Term.var (Sum.inr (Fin.last (n + 2)))
  let pU3 := ls2Smash (ls2Succ ls2Zero) vU3
  let cond := (ls2Len vU3).bdEqual (lift3 y) ⊓ (ls2LeBD vR3 pU3 ⊓ ∼(vR3.bdEqual pU3)) ⊓
    (lift3 X).bdEqual (ls2Add (ls2Mul vQ3 pU3) vR3)
  let oddQ := vQ3.bdEqual (ls2Succ (ls2Mul (ls2Succ (ls2Succ ls2Zero)) (ls2Half vQ3)))
  ls2BAll (ls2Smash (ls2Succ ls2Zero) w)
    (ls2BAll (X.relabel (Sum.map id Fin.castSucc))
      (ls2BAll (ls2Smash (ls2Succ ls2Zero) vU2) (cond ⟹ oddQ)))

/-- Polarity-aware syntactic flat translation `φ ↦ φ^b` from `BoundedFormula2` into `L_{S_2}`
([CookNguyen2010], §8H.3). -/
@[expose] def flatFormulaAux (pol : Bool) {Γ : List Sort2} {α : Type} {n : ℕ}
    (ctx : FlatCtx Γ α n) : BoundedFormula2 Γ → ls2Lang.BoundedFormula α n
  | .eqNum a b => (flatNumTerm ctx a).bdEqual (flatNumTerm ctx b)
  | .eqStr X Y => (ctx.strTerm X).bdEqual (ctx.strTerm Y)
  | .leNum a b => ls2LeBD (flatNumTerm ctx a) (flatNumTerm ctx b)
  | .bit X a =>
      if pol then bitSigma1 (ctx.strTerm X) (flatNumTerm ctx a) (flatNumWitness ctx a)
      else bitPi1 (ctx.strTerm X) (flatNumTerm ctx a) (flatNumWitness ctx a)
  | .not φ => ∼(flatFormulaAux (!pol) ctx φ)
  | .and φ ψ => flatFormulaAux pol ctx φ ⊓ flatFormulaAux pol ctx ψ
  | .or φ ψ => flatFormulaAux pol ctx φ ⊔ flatFormulaAux pol ctx ψ
  | .imp φ ψ => flatFormulaAux (!pol) ctx φ ⟹ flatFormulaAux pol ctx ψ
  | .bAllNum t φ =>
      let w := flatNumWitness ctx t
      let t' := (flatNumTerm ctx t).relabel (Sum.map id Fin.castSucc)
      let v : ls2Lang.Term (α ⊕ Fin (n + 1)) := Term.var (Sum.inr (Fin.last n))
      ls2SBAll w ((ls2LeBD v t' ⊓ ∼(v.bdEqual t')) ⟹ flatFormulaAux pol (ctx.consNum w) φ)
  | .bExNum t φ =>
      let w := flatNumWitness ctx t
      let t' := (flatNumTerm ctx t).relabel (Sum.map id Fin.castSucc)
      let v : ls2Lang.Term (α ⊕ Fin (n + 1)) := Term.var (Sum.inr (Fin.last n))
      ls2SBEx w ((ls2LeBD v t' ⊓ ∼(v.bdEqual t')) ⊓ flatFormulaAux pol (ctx.consNum w) φ)
  | .bAllStr t φ =>
      let w := flatNumWitness ctx t
      let t' := (flatNumTerm ctx t).relabel (Sum.map id Fin.castSucc)
      let v : ls2Lang.Term (α ⊕ Fin (n + 1)) := Term.var (Sum.inr (Fin.last n))
      ls2BAll (ls2Smash (ls2Succ ls2Zero) w)
        (ls2LeBD (ls2Len v) t' ⟹ flatFormulaAux false ctx.consStr φ)
  | .bExStr t φ =>
      let w := flatNumWitness ctx t
      let t' := (flatNumTerm ctx t).relabel (Sum.map id Fin.castSucc)
      let v : ls2Lang.Term (α ⊕ Fin (n + 1)) := Term.var (Sum.inr (Fin.last n))
      ls2BEx (ls2Smash (ls2Succ ls2Zero) w)
        (ls2LeBD (ls2Len v) t' ⊓ flatFormulaAux true ctx.consStr φ)

/-- Syntactic flat translation of a closed two-sorted sentence `φ : BoundedFormula2 []` into an
`L_{S_2}` sentence `φ^b` ([CookNguyen2010], §8H.3). -/
@[expose] def flatSentence (φ : BoundedFormula2 []) : ls2Lang.Sentence :=
  flatFormulaAux true FlatCtx.empty φ

/-! ### 2. Bounded Quantifier Rank Preservation -/

/-- `bitSigma1` is `Σ^b_1`. -/
theorem bitSigma1_isSigmaB {α : Type} {n : ℕ} (X y w : ls2Lang.Term (α ⊕ Fin n)) :
    SingleSorted.IsSigmaB 1 (bitSigma1 X y w) :=
  .bEx _ (.bEx _ (.bEx _ (.inf (.inf (.inf (.equal _ _) (.inf (.rel _ _) (.not (.equal _ _))))
    (.equal _ _)) (.equal _ _))))

/-- `bitPi1` is `Π^b_1`. -/
theorem bitPi1_isPiB {α : Type} {n : ℕ} (X y w : ls2Lang.Term (α ⊕ Fin n)) :
    SingleSorted.IsPiB 1 (bitPi1 X y w) :=
  .bAll _ (.bAll _ (.bAll _ (.imp (.inf (.inf (.equal _ _) (.inf (.rel _ _) (.not (.equal _ _))))
    (.equal _ _)) (.equal _ _))))

/-- Rank preservation for `flatFormulaAux`: `Σᵢᴮ` maps into `Σ^b_{max 1 i}` and `Πᵢᴮ` into
`Π^b_{max 1 i}` ([CookNguyen2010], §8H.3). -/
theorem flatFormulaAux_hasBoundedRank {Γ : List Sort2} {α : Type} {n : ℕ} (φ : BoundedFormula2 Γ) :
    ∀ (s : Bool) (i : ℕ) (ctx : FlatCtx Γ α n), φ.hasRank s i →
      HasBoundedRank (fun _ => PEmpty) s (max 1 i) (flatFormulaAux s ctx φ) := by
  induction φ generalizing n with
  | eqNum _ _ | eqStr _ _ => exact fun _ _ _ _ => .equal _ _
  | leNum _ _ => exact fun _ _ _ _ => .rel _ _
  | bit _ _ =>
      intro s i ctx _
      cases s
      · exact (bitPi1_isPiB _ _ _).mono (Nat.le_max_left 1 i)
      · exact (bitSigma1_isSigmaB _ _ _).mono (Nat.le_max_left 1 i)
  | not _ ih => exact fun s i ctx h => .not (ih (!s) i ctx h)
  | and _ _ ih1 ih2 => exact fun s i ctx h => .inf (ih1 s i ctx h.1) (ih2 s i ctx h.2)
  | or _ _ ih1 ih2 => exact fun s i ctx h => .sup (ih1 s i ctx h.1) (ih2 s i ctx h.2)
  | imp _ _ ih1 ih2 => exact fun s i ctx h => .imp (ih1 (!s) i ctx h.1) (ih2 s i ctx h.2)
  | bAllNum _ _ ih =>
      exact fun s i ctx h => .sbAll _ (.imp (.inf (.rel _ _) (.not (.equal _ _))) (ih s i _ h))
  | bExNum _ _ ih =>
      exact fun s i ctx h => .sbEx _ (.inf (.inf (.rel _ _) (.not (.equal _ _))) (ih s i _ h))
  | bAllStr _ _ ih =>
      intro s i ctx h
      match s, i with
      | _, 0 | true, 1 => exact False.elim h
      | false, 1 => exact .bAll _ (.imp (.rel _ _) (ih false 1 _ h))
      | false, k + 2 =>
          have h1 := ih false (k + 2) ctx.consStr h
          rw [Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le _))] at h1 ⊢
          exact HasBoundedRank.bAll (i := k + 1) _ (.imp (.rel _ _) h1)
      | true, k + 2 =>
          have h1 := ih false (k + 1) ctx.consStr h
          rw [Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le k))] at h1
          rw [Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le _))]
          exact (HasBoundedRank.bAll (i := k) _ (.imp (.rel _ _) h1)).of_flip
  | bExStr _ _ ih =>
      intro s i ctx h
      match s, i with
      | _, 0 | false, 1 => exact False.elim h
      | true, 1 => exact .bEx _ (.inf (.rel _ _) (ih true 1 _ h))
      | true, k + 2 =>
          have h1 := ih true (k + 2) ctx.consStr h
          rw [Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le _))] at h1 ⊢
          exact HasBoundedRank.bEx (i := k + 1) _ (.inf (.rel _ _) h1)
      | false, k + 2 =>
          have h1 := ih true (k + 1) ctx.consStr h
          rw [Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le k))] at h1
          rw [Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le _))]
          exact (HasBoundedRank.bEx (i := k) _ (.inf (.rel _ _) h1)).of_flip

/-- `flatSentence` sends `Σᵢᴮ` sentences to `Σ^b_{max 1 i}` sentences. -/
theorem flatSentence_isSigmaB {i : ℕ} {φ : BoundedFormula2 []} (h : φ.IsSigmaB i) :
    SingleSorted.IsSigmaB (max 1 i) (flatSentence φ) :=
  flatFormulaAux_hasBoundedRank φ true i FlatCtx.empty h

/-! ### 3. Satisfaction Equivalence in `M^#` -/

section FlatSemantics
variable {M : Type u} [ls2Lang.Structure M] [hM : M ⊨ s2Theory 1]

omit hM in
private lemma realize_relabel_castSucc {α : Type} {n : ℕ} (t : ls2Lang.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) (a : M) :
    (t.relabel (Sum.map id Fin.castSucc)).realize (Sum.elim v (Fin.snoc xs a)) =
      t.realize (Sum.elim v xs) :=
  Term.realize_relabel.trans (congrArg t.realize (funext fun
    | .inl _ => rfl | .inr _ => by simp [Fin.snoc_castSucc]))

omit hM in
private lemma realize_relabel_castSucc3 {α : Type} {n : ℕ} (t : ls2Lang.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) (a b c : M) :
    (t.relabel (Sum.map id (fun i => i.castSucc.castSucc.castSucc))).realize
        (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c)) = t.realize (Sum.elim v xs) :=
  Term.realize_relabel.trans (congrArg t.realize (funext fun
    | .inl _ => rfl | .inr _ => by simp [Fin.snoc_castSucc]))

omit hM in
/-- Extending a valid `FlatCtx` with a witnessed number variable preserves `FlatCtx.Ok`. -/
theorem FlatCtx.ok_consNum {Γ : List Sort2} {α : Type} {n : ℕ} {ctx : FlatCtx Γ α n}
    {ρ : Env (Log M) M Γ} {v : α → M} {xs : Fin n → M} (hok : ctx.Ok ρ v xs)
    {wit : ls2Lang.Term (α ⊕ Fin n)} {z : Log M}
    (hz : z.val ≤ₘ lenₘ (wit.realize (Sum.elim v xs))) :
    (ctx.consNum wit).Ok (ScopedEnv.cons z ρ) v (Fin.snoc xs z.val) := by
  refine ⟨fun x => ?_, fun X => ?_⟩
  · cases x with
    | here =>
      simp only [FlatCtx.consNum, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
        realize_relabel_castSucc]
      exact ⟨rfl, hz⟩
    | there x =>
      simp only [FlatCtx.consNum, realize_relabel_castSucc]
      exact hok.1 x
  · cases X with
    | there X =>
      simp only [FlatCtx.consNum, realize_relabel_castSucc]
      exact hok.2 X

omit hM in
/-- Extending a valid `FlatCtx` with a string variable preserves `FlatCtx.Ok`. -/
theorem FlatCtx.ok_consStr {Γ : List Sort2} {α : Type} {n : ℕ} {ctx : FlatCtx Γ α n}
    {ρ : Env (Log M) M Γ} {v : α → M} {xs : Fin n → M} (hok : ctx.Ok ρ v xs) (X : M) :
    ctx.consStr.Ok (ScopedEnv.cons X ρ) v (Fin.snoc xs X) := by
  refine ⟨fun x => ?_, fun Y => ?_⟩
  · cases x with
    | there x =>
      simp only [FlatCtx.consStr, realize_relabel_castSucc]
      exact hok.1 x
  · cases Y with
    | here => simp [FlatCtx.consStr]
    | there Y =>
      simp only [FlatCtx.consStr, realize_relabel_castSucc]
      exact hok.2 Y

/-- Evaluating `flatNumTerm ctx t` in `M` agrees with `t.eval2 (toTwoSortedL2 M) ρ`. -/
theorem realize_flatNumTerm {Γ : List Sort2} {α : Type} {n : ℕ} {ctx : FlatCtx Γ α n}
    {ρ : Env (Log M) M Γ} {v : α → M} {xs : Fin n → M} (hok : ctx.Ok ρ v xs) (t : L2NumTerm Γ) :
    (flatNumTerm ctx t).realize (Sum.elim v xs) = (t.eval2 (toTwoSortedL2 M) ρ).val := by
  induction t with
  | var x => exact (hok.1 x).1
  | zero => exact realize_ls2Zero _
  | one =>
      fo_simp [flatNumTerm]
      rfl
  | add _ _ iha ihb => fo_simp [flatNumTerm, L2NumTerm.eval2, iha, ihb]
  | mul _ _ iha ihb => fo_simp [flatNumTerm, L2NumTerm.eval2, iha, ihb]
  | len X => fo_simp [flatNumTerm, L2NumTerm.eval2, hok.2 X]

private lemma s1_add_le_len_smash_succ {a b wa wb : M} (ha : a ≤ₘ lenₘ wa) (hb : b ≤ₘ lenₘ wb) :
    a +ₘ b ≤ₘ lenₘ (Sₘ wa #ₘ Sₘ wb) := by
  have _ : M ⊨ basicTheory := s1_basic
  have h1u : o₀ ≤ₘ lenₘ (Sₘ wa) := by
    rw [← basic_len_one (R := fun _ => PEmpty) (M := M)]
    exact basic_len_mono ((basic_one_le_iff_ne_zero _).mpr (basic_succ_ne_zero wa))
  have h1v : o₀ ≤ₘ lenₘ (Sₘ wb) := by
    rw [← basic_len_one (R := fun _ => PEmpty) (M := M)]
    exact basic_len_mono ((basic_one_le_iff_ne_zero _).mpr (basic_succ_ne_zero wb))
  obtain ⟨u', _, hu'⟩ := s1_exists_pred (M := M) ((basic_one_le_iff_ne_zero _).mp h1u)
  have hmul : u' +ₘ lenₘ (Sₘ wb) ≤ₘ lenₘ (Sₘ wa) *ₘ lenₘ (Sₘ wb) := by
    rw [← hu', basic_mul_comm (Sₘ u'), basic_mul_succ, basic_mul_comm (lenₘ (Sₘ wb)) u']
    have hu1 : u' ≤ₘ u' *ₘ lenₘ (Sₘ wb) := by
      have hm := basic_mul_le_mul (R := fun _ => PEmpty) (basic_le_refl u') h1v
      rwa [basic_mul_one] at hm
    exact basic_add_le_add hu1 (basic_le_refl _)
  have hle : lenₘ (Sₘ wa) +ₘ lenₘ (Sₘ wb) ≤ₘ lenₘ (Sₘ wa #ₘ Sₘ wb) := by
    rw [← hu', basic_succ_add, basic_len_smash,
      ← basic_add_one (R := fun _ => PEmpty) (u' +ₘ lenₘ (Sₘ wb)),
      ← basic_add_one (R := fun _ => PEmpty) (lenₘ (Sₘ wa) *ₘ lenₘ (Sₘ wb))]
    exact basic_add_le_add hmul (basic_le_refl o₀)
  exact basic_le_trans (basic_add_le_add (basic_le_trans ha (basic_len_mono
    (basic_le_succ_of_le (basic_le_refl wa)))) (basic_le_trans hb (basic_len_mono
      (basic_le_succ_of_le (basic_le_refl wb))))) hle

/-- `t.eval2` is bounded by `|flatNumWitness ctx t|` in every `M ⊨ S^1_2`. -/
theorem flatNumTerm_le_len_flatNumWitness {Γ : List Sort2} {α : Type} {n : ℕ} {ctx : FlatCtx Γ α n}
    {ρ : Env (Log M) M Γ} {v : α → M} {xs : Fin n → M} (hok : ctx.Ok ρ v xs) (t : L2NumTerm Γ) :
    (t.eval2 (toTwoSortedL2 M) ρ).val ≤ₘ lenₘ ((flatNumWitness ctx t).realize (Sum.elim v xs)) := by
  have _ : M ⊨ basicTheory := s1_basic
  induction t with
  | var x => exact (hok.1 x).2
  | zero =>
      fo_simp [flatNumWitness, L2NumTerm.eval2]
      exact basic_zero_le _
  | one => fo_simp [flatNumWitness, L2NumTerm.eval2, basic_len_one, basic_le_refl]
  | add _ _ iha ihb =>
      fo_simp [flatNumWitness, L2NumTerm.eval2]
      exact s1_add_le_len_smash_succ iha ihb
  | mul _ _ iha ihb =>
      fo_simp [flatNumWitness, L2NumTerm.eval2, basic_len_smash]
      exact basic_le_succ_of_le (basic_mul_le_mul (R := fun _ => PEmpty) iha ihb)
  | len X =>
      fo_simp [flatNumWitness, L2NumTerm.eval2, hok.2 X, basic_le_refl]

/-- Realization of the `Σ^b_1` bit formula `bitSigma1` equals `bitM`. -/
theorem realize_bitSigma1 {α : Type} {n : ℕ} (X y w : ls2Lang.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) (yLog : Log M) (hy : y.realize (Sum.elim v xs) = yLog.val)
    (hyw : yLog.val ≤ₘ lenₘ (w.realize (Sum.elim v xs))) :
    (bitSigma1 X y w).Realize v xs ↔ bitM (X.realize (Sum.elim v xs)) yLog := by
  have _ : M ⊨ basicTheory := s1_basic
  fo_simp [bitSigma1, ltRel, Fin.snoc_last, Fin.snoc_castSucc, realize_relabel_castSucc,
    realize_relabel_castSucc3, hy]
  constructor
  · rintro ⟨u, _, q, _, r, _, ⟨⟨hu, hr⟩, hX⟩, hodd⟩
    have hp := pow2M_eq_one_smash yLog hu
    exact (bitM_iff _ _).mpr ⟨q, r, hp.symm ▸ hr, hp.symm ▸ hX, hodd⟩
  · intro hbit
    obtain ⟨u, huw, hu⟩ := log_downward_closed hyw
    obtain ⟨q, hqX, r, hr, hX⟩ := s1_divMod_one_smash (X.realize (Sum.elim v xs)) u
    have hp := pow2M_eq_one_smash yLog hu
    exact ⟨u, huw, q, hqX, r, hr.1, ⟨⟨hu, hr⟩, hX⟩,
      (bitM_iff_forall _ yLog).mp hbit q r (hp ▸ hr) (hp ▸ hX)⟩

/-- Realization of the `Π^b_1` bit formula `bitPi1` equals `bitM`. -/
theorem realize_bitPi1 {α : Type} {n : ℕ} (X y w : ls2Lang.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) (yLog : Log M) (hy : y.realize (Sum.elim v xs) = yLog.val)
    (hyw : yLog.val ≤ₘ lenₘ (w.realize (Sum.elim v xs))) :
    (bitPi1 X y w).Realize v xs ↔ bitM (X.realize (Sum.elim v xs)) yLog := by
  have _ : M ⊨ basicTheory := s1_basic
  fo_simp [bitPi1, ltRel, Fin.snoc_last, Fin.snoc_castSucc, realize_relabel_castSucc,
    realize_relabel_castSucc3, hy]
  constructor
  · intro hall
    obtain ⟨u, huw, hu⟩ := log_downward_closed hyw
    obtain ⟨q, hqX, r, hr, hX⟩ := s1_divMod_one_smash (X.realize (Sum.elim v xs)) u
    have hp := pow2M_eq_one_smash yLog hu
    exact (bitM_iff _ _).mpr
      ⟨q, r, hp.symm ▸ hr, hp.symm ▸ hX, hall u huw q hqX r hr.1 ⟨⟨hu, hr⟩, hX⟩⟩
  · intro hbit u _ q _ r _ ⟨⟨hu, hr⟩, hX⟩
    have hp := pow2M_eq_one_smash yLog hu
    exact (bitM_iff_forall _ yLog).mp hbit q r (hp ▸ hr) (hp ▸ hX)

private lemma le_one_smash_of_len_le {X w : M} (h : lenₘ X ≤ₘ lenₘ w) : X ≤ₘ o₀ #ₘ w := by
  have _ : M ⊨ basicTheory := s1_basic
  refine basic_le_of_len_lt ?_
  rw [basic_len_smash, basic_len_one, basic_one_mul]
  exact basic_lt_of_le_of_lt h (basic_lt_succ_self _)

/-- Satisfaction equivalence for `flatFormulaAux` in `M^#` ([CookNguyen2010], §8H.3). -/
theorem realize_flatFormulaAux {Γ : List Sort2} {α : Type} {n : ℕ} (φ : BoundedFormula2 Γ)
    (pol : Bool) (ctx : FlatCtx Γ α n) (ρ : Env (Log M) M Γ) (v : α → M) (xs : Fin n → M)
    (hok : ctx.Ok ρ v xs) :
    (flatFormulaAux pol ctx φ).Realize v xs ↔ φ.Realize (toTwoSortedL2 M) ρ := by
  have _ : M ⊨ basicTheory := s1_basic
  induction φ generalizing n pol v xs with
  | eqNum a b =>
    fo_simp [flatFormulaAux, BoundedFormula2.Realize, realize_flatNumTerm hok, Subtype.ext_iff]
  | eqStr X Y =>
    fo_simp [flatFormulaAux, BoundedFormula2.Realize, hok.2]
    rfl
  | leNum a b =>
    fo_simp [flatFormulaAux, BoundedFormula2.Realize, realize_flatNumTerm hok]
  | bit X a =>
    cases pol <;> simp only [flatFormulaAux, BoundedFormula2.Realize, Bool.false_eq_true,
      ite_false, ite_true]
    · rw [realize_bitPi1 _ _ _ _ _ _ (realize_flatNumTerm hok a)
        (flatNumTerm_le_len_flatNumWitness hok a), hok.2 X]
    · rw [realize_bitSigma1 _ _ _ _ _ _ (realize_flatNumTerm hok a)
        (flatNumTerm_le_len_flatNumWitness hok a), hok.2 X]
  | not _ ih => exact not_congr (ih (!pol) _ _ _ _ hok)
  | and _ _ ih1 ih2 =>
    fo_simp [flatFormulaAux, BoundedFormula2.Realize, ih1 pol _ _ _ _ hok, ih2 pol _ _ _ _ hok]
  | or _ _ ih1 ih2 =>
    fo_simp [flatFormulaAux, BoundedFormula2.Realize, ih1 pol _ _ _ _ hok, ih2 pol _ _ _ _ hok]
  | imp _ _ ih1 ih2 => exact imp_congr (ih1 (!pol) _ _ _ _ hok) (ih2 pol _ _ _ _ hok)
  | bAllNum t _ ih =>
    have hwt := flatNumTerm_le_len_flatNumWitness hok t
    fo_simp [flatFormulaAux, BoundedFormula2.Realize, ltRel, Fin.snoc_last,
      realize_relabel_castSucc, realize_flatNumTerm hok, toTwoSortedL2_lt_iff]
    exact ⟨fun h z hzt => (ih pol _ _ _ _ (FlatCtx.ok_consNum hok (basic_le_trans hzt.1 hwt))).mp
        (h z.val (basic_le_trans hzt.1 hwt) hzt),
      fun h z hzw hzt => let ⟨u, _, hu⟩ := log_downward_closed hzw
        (ih pol _ _ _ _ (FlatCtx.ok_consNum hok hzw)).mpr (h ⟨z, u, hu.symm⟩ hzt)⟩
  | bExNum t _ ih =>
    have hwt := flatNumTerm_le_len_flatNumWitness hok t
    fo_simp [flatFormulaAux, BoundedFormula2.Realize, ltRel, Fin.snoc_last,
      realize_relabel_castSucc, realize_flatNumTerm hok, toTwoSortedL2_lt_iff]
    exact ⟨fun ⟨z, hzw, hzt, hφ⟩ => let ⟨u, _, hu⟩ := log_downward_closed hzw
        ⟨⟨z, u, hu.symm⟩, hzt, (ih pol _ _ _ _ (FlatCtx.ok_consNum hok hzw)).mp hφ⟩,
      fun ⟨z, hzt, hφ⟩ => ⟨z.val, basic_le_trans hzt.1 hwt, hzt,
        (ih pol _ _ _ _ (FlatCtx.ok_consNum hok (basic_le_trans hzt.1 hwt))).mpr hφ⟩⟩
  | bAllStr t _ ih =>
    have hwt := flatNumTerm_le_len_flatNumWitness hok t
    fo_simp [flatFormulaAux, BoundedFormula2.Realize, Fin.snoc_last, realize_relabel_castSucc,
      realize_flatNumTerm hok]
    exact ⟨fun h X hXt => (ih false _ _ _ _ (FlatCtx.ok_consStr hok X)).mp
        (h X (le_one_smash_of_len_le (basic_le_trans hXt hwt)) hXt),
      fun h X _ hXt => (ih false _ _ _ _ (FlatCtx.ok_consStr hok X)).mpr (h X hXt)⟩
  | bExStr t _ ih =>
    have hwt := flatNumTerm_le_len_flatNumWitness hok t
    fo_simp [flatFormulaAux, BoundedFormula2.Realize, Fin.snoc_last, realize_relabel_castSucc,
      realize_flatNumTerm hok]
    exact ⟨fun ⟨X, _, hXt, hφ⟩ => ⟨X, hXt, (ih true _ _ _ _ (FlatCtx.ok_consStr hok X)).mp hφ⟩,
      fun ⟨X, hXt, hφ⟩ => ⟨X, le_one_smash_of_len_le (basic_le_trans hXt hwt), hXt,
        (ih true _ _ _ _ (FlatCtx.ok_consStr hok X)).mpr hφ⟩⟩

/-- Satisfaction of a closed two-sorted sentence `φ` in `M^#` equals satisfaction of `φ^b` in `M`
([CookNguyen2010], §8H.3). -/
@[simp, scoped grind =]
theorem realize_flatSentence (φ : BoundedFormula2 []) :
    M ⊨ flatSentence φ ↔ φ.Realize (toTwoSortedL2 M) ScopedEnv.empty := by
  have h := realize_flatFormulaAux (M := M) φ true FlatCtx.empty ScopedEnv.empty Empty.elim
    Fin.elim0 ⟨(fun v => nomatch v), (fun v => nomatch v)⟩
  simpa only [Sentence.Realize, Formula.Realize, flatSentence,
    show (default : Empty → M) = Empty.elim from Subsingleton.elim _ _,
    show (default : Fin 0 → M) = Fin.elim0 from Subsingleton.elim _ _] using h

end FlatSemantics

end

end Cslib.Logic.BoundedArithmetic.RSUV
