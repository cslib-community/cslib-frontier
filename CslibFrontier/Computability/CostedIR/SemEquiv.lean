/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.Widths
import Mathlib.Data.List.Forall2

/-!
# Machine-Free Map-Order Semantic Equivalence for `CostedIR`

Defines the machine-free semantic equivalence layer over `CostedIR.Expr`, establishing that the
association-list order of finite maps (`Ty.map cap k v`) is unobservable through admissible
expressions (`UsesKeyOrd`), both in evaluated result (`Expr.eval_congr_envEquiv`) and in declared
input-specialized cost (`Expr.costAt_congr_envEquiv`), and that admissible expressions preserve map
well-formedness (`Expr.eval_wellFormed`).

This establishes the machine-free list-order irrelevance boundary (`#2205`) described in
`CslibFrontier/Computability/CostedIR/Core.lean` and
`CslibFrontier/Computability/CostedIR/Widths.lean`, for follow-up compilation work (`#2205`),
without referencing any `Cslib.WordRAM` representation, word width, or register realization:

1. **Comparator registration and map-free admissibility (`LawfulMapEqFamily`, `Ty.mapFree`,
   `UsesKeyOrd`):** registers at most one syntactic `(eqE, ltE : MapKeyOrd O k)` per key type `k`
   satisfying `LawfulMapEq OI ko.eqE`, and restricts admissible `.mEmpty`, `.mGet`, and `.mSet`
   nodes to non-nested map types (`k.mapFree = true`, `v.mapFree = true`) matching the registered
   comparator for `k` (retaining `ko.ltE = ltE` for the follow-up compiler in `#2205`).
2. **Well-formed values and map-order equivalence (`WellFormedVal`, `SemEquiv`, `EnvWellFormed`,
   `EnvEquiv`):** `WellFormedVal` lifts `MapWellFormed` structurally across value constructors
   (at `.map`, requiring `MapWellFormed` without descending into keys or values) and `SemEquiv`
   lifts `MapEquiv` (`List.Forall₂` on lists, structural on options, pairs, and sums, equality on
   base sorts, booleans, and naturals, without descending into `.map` keys or values). `SemEquiv`
   is reflexive on well-formed values (`SemEquiv.refl`), symmetric (`SemEquiv.symm`), and
   transitive (`SemEquiv.trans`).
3. **Atomic compatibility (`OpsMapCompatible`):** requires `OI.eval o` to preserve `WellFormedVal`
   and to respect `SemEquiv` on well-formed inputs (allowing operations that read a well-formed
   map's length via `MapEquiv.length_eq`), automatic whenever all operations have map-free domains
   and codomains (`OpsMapCompatible.of_mapFree`).
4. **Preservation and congruence (`Expr.eval_wellFormed`, `Expr.eval_congr_envEquiv`,
   `Expr.costAt_congr_envEquiv`):** every `UsesKeyOrd` expression maps well-formed environments to
   well-formed values and produces `SemEquiv` results and identical `Expr.costAt` annotations on
   `EnvEquiv` well-formed environments.

## Main definitions

* `Cslib.Computability.CostedIR.LawfulMapEqFamily`: key-equality lawfulness of registered map
  comparators.
* `Cslib.Computability.CostedIR.Ty.mapFree`, `Cslib.Computability.CostedIR.UsesKeyOrd`: map-free
  type predicate and syntactic comparator admissibility.
* `Cslib.Computability.CostedIR.WellFormedVal`, `Cslib.Computability.CostedIR.EnvWellFormed`:
  structural map well-formedness on values and environments.
* `Cslib.Computability.CostedIR.SemEquiv`, `Cslib.Computability.CostedIR.EnvEquiv`: value and
  environment equivalence modulo `MapEquiv`.
* `Cslib.Computability.CostedIR.OpsMapCompatible`: atomic operation well-formedness and equivalence
  compatibility.

## Main results

* `Cslib.Computability.CostedIR.SemEquiv.eq_of_mapFree`,
  `Cslib.Computability.CostedIR.WellFormedVal.of_mapFree`: map-free reductions.
* `Cslib.Computability.CostedIR.SemEquiv.refl`, `Cslib.Computability.CostedIR.SemEquiv.symm`,
  `Cslib.Computability.CostedIR.SemEquiv.trans`, `Cslib.Computability.CostedIR.EnvEquiv.refl`,
  `Cslib.Computability.CostedIR.EnvEquiv.get`: equivalence and lookup laws for values and
  environments.
* `Cslib.Computability.CostedIR.OpsMapCompatible.of_mapFree`: automatic compatibility for map-free
  operation signatures.
* `Cslib.Computability.CostedIR.Expr.eval_wellFormed`: well-formedness preservation.
* `Cslib.Computability.CostedIR.Expr.eval_congr_envEquiv`,
  `Cslib.Computability.CostedIR.Expr.costAt_congr_envEquiv`: list-order irrelevance of `Expr.eval`
  and `Expr.costAt` on `EnvEquiv` well-formed environments.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib

/-! ## 1. Registered Comparators, Map-Free Types, and Syntactic Admissibility -/

/-- Every key comparator registered in `keyOrd` satisfies `LawfulMapEq` under `OI`. -/
@[expose] def LawfulMapEqFamily {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (keyOrd : (k : Ty B) → Option (MapKeyOrd O k)) : Prop :=
  ∀ (k : Ty B) (ko : MapKeyOrd O k), keyOrd k = some ko → LawfulMapEq OI ko.eqE

/-- Whether a `CostedIR` type contains no `.map` constructors anywhere. -/
@[expose] def Ty.mapFree {B : Type} : Ty B → Bool
  | .base _ | .unit | .bool | .nat => true
  | .opt t => t.mapFree
  | .prod t u | .sum t u => t.mapFree && u.mapFree
  | .list t => t.mapFree
  | .map _ _ _ => false

/-- Syntactic admissibility of map comparators in `e`: every `.mEmpty` key has a registered
comparator with `k.mapFree = true` and `v.mapFree = true`, and every `.mGet`/`.mSet` requires
`k.mapFree = true`, `v.mapFree = true`, and `eqE`/`ltE` matching the registered comparator for
its key type `k` (retaining `ko.ltE = ltE` for the follow-up compiler in `#2205`). -/
@[expose] def UsesKeyOrd {B : Type} {O : OpSig B}
    (keyOrd : (k : Ty B) → Option (MapKeyOrd O k)) :
    {Γ : List (Ty B)} → {t : Ty B} → Expr O Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => True
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a
  | _, _, .len a => UsesKeyOrd keyOrd a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take _ a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => UsesKeyOrd keyOrd a ∧ UsesKeyOrd keyOrd b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c => UsesKeyOrd keyOrd a ∧ UsesKeyOrd keyOrd b ∧ UsesKeyOrd keyOrd c
  | _, _, .mEmpty (k := k) (v := v) =>
      (keyOrd k).isSome ∧ k.mapFree = true ∧ v.mapFree = true
  | _, _, .mGet (k := k) (v := v) eqE ltE m key =>
      (∃ ko, keyOrd k = some ko ∧ ko.eqE = eqE ∧ ko.ltE = ltE) ∧
      k.mapFree = true ∧ v.mapFree = true ∧ UsesKeyOrd keyOrd m ∧ UsesKeyOrd keyOrd key
  | _, _, .mSet (k := k) (v := v) eqE ltE m key val =>
      (∃ ko, keyOrd k = some ko ∧ ko.eqE = eqE ∧ ko.ltE = ltE) ∧
      k.mapFree = true ∧ v.mapFree = true ∧
      UsesKeyOrd keyOrd m ∧ UsesKeyOrd keyOrd key ∧ UsesKeyOrd keyOrd val

/-! ## 2. Value Equivalence, Well-Formedness, and Environments -/

/-- Value equivalence lifted structurally across value constructors up to `MapEquiv` at `.map`
nodes under registered comparators `keyOrd` (not descending into map keys or values, where entries
are compared by lookup equality and admissible maps have map-free keys and values). -/
@[expose] def SemEquiv {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (keyOrd : (k : Ty B) → Option (MapKeyOrd O k)) :
    (t : Ty B) → t.denote S → t.denote S → Prop
  | .base _, x, y => x = y
  | .unit, _, _ => True
  | .bool, x, y => x = y
  | .nat, x, y => x = y
  | .opt t, x, y =>
      (x = none ∧ y = none) ∨ ∃ a b, x = some a ∧ y = some b ∧ SemEquiv OI keyOrd t a b
  | .prod t u, x, y => SemEquiv OI keyOrd t x.1 y.1 ∧ SemEquiv OI keyOrd u x.2 y.2
  | .sum t u, x, y =>
      (∃ a b, x = .inl a ∧ y = .inl b ∧ SemEquiv OI keyOrd t a b) ∨
      (∃ a b, x = .inr a ∧ y = .inr b ∧ SemEquiv OI keyOrd u a b)
  | .list t, x, y => List.Forall₂ (SemEquiv OI keyOrd t) x y
  | .map _ k _, x, y => ∃ ko, keyOrd k = some ko ∧ MapEquiv OI ko.eqE x y

/-- Map well-formedness lifted structurally across value constructors (at `.map`, requiring
`MapWellFormed` under `keyOrd` without descending into keys or values). -/
@[expose] def WellFormedVal {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (keyOrd : (k : Ty B) → Option (MapKeyOrd O k)) :
    (t : Ty B) → t.denote S → Prop
  | .base _ | .unit | .bool | .nat => fun _ => True
  | .opt t => fun o => ∀ a ∈ o, WellFormedVal OI keyOrd t a
  | .prod t u => fun p => WellFormedVal OI keyOrd t p.1 ∧ WellFormedVal OI keyOrd u p.2
  | .sum t u => Sum.elim (WellFormedVal OI keyOrd t) (WellFormedVal OI keyOrd u)
  | .list t => fun l => ∀ a ∈ l, WellFormedVal OI keyOrd t a
  | .map cap k _ => fun l => ∃ ko, keyOrd k = some ko ∧ MapWellFormed OI cap ko.eqE l

/-- Every entry of `ρ : Env S Γ` satisfies `WellFormedVal`. -/
@[expose] def EnvWellFormed {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (keyOrd : (k : Ty B) → Option (MapKeyOrd O k)) :
    {Γ : List (Ty B)} → Env S Γ → Prop
  | _, .nil => True
  | _, .cons (t := t) x ρ => WellFormedVal OI keyOrd t x ∧ EnvWellFormed OI keyOrd ρ

/-- Entry-wise `SemEquiv` between two typed environments. -/
@[expose] def EnvEquiv {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (keyOrd : (k : Ty B) → Option (MapKeyOrd O k)) :
    {Γ : List (Ty B)} → Env S Γ → Env S Γ → Prop
  | _, .nil, .nil => True
  | _, .cons (t := t) x ρ, .cons y σ => SemEquiv OI keyOrd t x y ∧ EnvEquiv OI keyOrd ρ σ

/-- On map-free types, `SemEquiv` reduces to equality. -/
theorem SemEquiv.eq_of_mapFree {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} :
    ∀ {t : Ty B}, t.mapFree = true → ∀ {x y : t.denote S}, SemEquiv OI keyOrd t x y ↔ x = y
  | .base _, _, _, _ | .unit, _, (), () | .bool, _, _, _ | .nat, _, _, _ => by simp [SemEquiv]
  | .opt t, hmf, x, y => by
    simp only [Ty.mapFree] at hmf
    cases x <;> cases y <;> simp [SemEquiv, SemEquiv.eq_of_mapFree hmf]
  | .prod t u, hmf, (a₁, b₁), (a₂, b₂) => by
    simp only [Ty.mapFree, Bool.and_eq_true] at hmf
    simp [SemEquiv, SemEquiv.eq_of_mapFree hmf.1, SemEquiv.eq_of_mapFree hmf.2]
  | .sum t u, hmf, x, y => by
    simp only [Ty.mapFree, Bool.and_eq_true] at hmf
    cases x <;> cases y <;>
      simp [SemEquiv, SemEquiv.eq_of_mapFree hmf.1, SemEquiv.eq_of_mapFree hmf.2]
  | .list t, hmf, x, y => by
    simp only [Ty.mapFree] at hmf
    induction x generalizing y with
    | nil => cases y <;> simp [SemEquiv]
    | cons a xs ih =>
      cases y with
      | nil => simp [SemEquiv]
      | cons b ys =>
        simp only [SemEquiv, List.forall₂_cons] at ih ⊢
        simp [SemEquiv.eq_of_mapFree hmf, ih]
  | .map _ _ _, hmf, _, _ => by simp [Ty.mapFree] at hmf

/-- Every value of a map-free type is automatically `WellFormedVal`. -/
theorem WellFormedVal.of_mapFree {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} :
    ∀ {t : Ty B}, t.mapFree = true → ∀ x : t.denote S, WellFormedVal OI keyOrd t x
  | .base _, _, _ | .unit, _, () | .bool, _, _ | .nat, _, _ => trivial
  | .opt _, _, none => fun _ h => nomatch h
  | .opt _, hmf, some a => fun _ h => by
    simp only [Ty.mapFree] at hmf; cases h; exact WellFormedVal.of_mapFree hmf a
  | .prod _ _, hmf, (a, b) => by
    simp only [Ty.mapFree, Bool.and_eq_true] at hmf
    exact ⟨WellFormedVal.of_mapFree hmf.1 a, WellFormedVal.of_mapFree hmf.2 b⟩
  | .sum _ _, hmf, x => by
    simp only [Ty.mapFree, Bool.and_eq_true] at hmf
    cases x with
    | inl a => exact WellFormedVal.of_mapFree hmf.1 a
    | inr b => exact WellFormedVal.of_mapFree hmf.2 b
  | .list _, hmf, _ => fun a _ => by
    simp only [Ty.mapFree] at hmf; exact WellFormedVal.of_mapFree hmf a
  | .map _ _ _, hmf, _ => by simp [Ty.mapFree] at hmf

/-- `SemEquiv` is reflexive on well-formed values. -/
theorem SemEquiv.refl {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} :
    ∀ {t : Ty B} {x : t.denote S}, WellFormedVal OI keyOrd t x → SemEquiv OI keyOrd t x x
  | .base _, _, _ | .bool, _, _ | .nat, _, _ => rfl
  | .unit, (), _ => trivial
  | .opt _, none, _ => Or.inl ⟨rfl, rfl⟩
  | .opt _, some a, hx => Or.inr ⟨a, a, rfl, rfl, SemEquiv.refl (hx a rfl)⟩
  | .prod _ _, (_, _), ⟨ha, hb⟩ => ⟨SemEquiv.refl ha, SemEquiv.refl hb⟩
  | .sum _ _, .inl a, ha => Or.inl ⟨a, a, rfl, rfl, SemEquiv.refl ha⟩
  | .sum _ _, .inr b, hb => Or.inr ⟨b, b, rfl, rfl, SemEquiv.refl hb⟩
  | .list _, _, hx => List.forall₂_same.2 fun a ha => SemEquiv.refl (hx a ha)
  | .map _ _ _, _, ⟨ko, hko, _⟩ => ⟨ko, hko, fun _ => rfl⟩

private theorem semEquiv_list_trans {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {t : Ty B}
    (ih : ∀ {a b c : t.denote S},
      SemEquiv OI keyOrd t a b → SemEquiv OI keyOrd t b c → SemEquiv OI keyOrd t a c) :
    ∀ {x y z : List (t.denote S)},
      List.Forall₂ (SemEquiv OI keyOrd t) x y → List.Forall₂ (SemEquiv OI keyOrd t) y z →
      List.Forall₂ (SemEquiv OI keyOrd t) x z
  | [], [], [], .nil, .nil => List.Forall₂.nil
  | _ :: _, _ :: _, _ :: _, .cons a1 b1, .cons a2 b2 =>
    .cons (ih a1 a2) (semEquiv_list_trans ih b1 b2)

/-- `SemEquiv` is symmetric. -/
theorem SemEquiv.symm {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {t : Ty B} {x y : t.denote S} (h : SemEquiv OI keyOrd t x y) :
    SemEquiv OI keyOrd t y x := by
  match t with
  | .base _ | .bool | .nat => exact Eq.symm h
  | .unit => trivial
  | .opt _ =>
    rcases h with ⟨hx, hy⟩ | ⟨a, b, hx, hy, h⟩
    · exact Or.inl ⟨hy, hx⟩
    · exact Or.inr ⟨b, a, hy, hx, SemEquiv.symm h⟩
  | .prod _ _ => exact ⟨SemEquiv.symm h.1, SemEquiv.symm h.2⟩
  | .sum _ _ =>
    rcases h with ⟨a, b, hx, hy, h⟩ | ⟨a, b, hx, hy, h⟩
    · exact Or.inl ⟨b, a, hy, hx, SemEquiv.symm h⟩
    · exact Or.inr ⟨b, a, hy, hx, SemEquiv.symm h⟩
  | .list _ =>
    induction h with
    | nil => exact List.Forall₂.nil
    | cons h1 _ ih => exact .cons (SemEquiv.symm h1) ih
  | .map _ _ _ =>
    rcases h with ⟨ko, hko, hme⟩
    exact ⟨ko, hko, fun k => (hme k).symm⟩
termination_by t

/-- `SemEquiv` is transitive. -/
theorem SemEquiv.trans {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {t : Ty B} {x y z : t.denote S}
    (h1 : SemEquiv OI keyOrd t x y) (h2 : SemEquiv OI keyOrd t y z) :
    SemEquiv OI keyOrd t x z := by
  match t with
  | .base _ | .bool | .nat => exact Eq.trans h1 h2
  | .unit => trivial
  | .opt _ =>
    rcases h1 with ⟨hx, hy⟩ | ⟨a, b, hx, hy, h1⟩ <;> rcases h2 with ⟨hy', hz⟩ | ⟨b', c, hy', hz, h2⟩
    · exact Or.inl ⟨hx, hz⟩
    · rw [hy] at hy'; cases hy'
    · rw [hy] at hy'; cases hy'
    · rw [hy] at hy'; cases hy'; exact Or.inr ⟨a, c, hx, hz, SemEquiv.trans h1 h2⟩
  | .prod _ _ => exact ⟨SemEquiv.trans h1.1 h2.1, SemEquiv.trans h1.2 h2.2⟩
  | .sum _ _ =>
    rcases h1 with ⟨a, b, hx, hy, h1⟩ | ⟨a, b, hx, hy, h1⟩ <;>
      rcases h2 with ⟨b', c, hy', hz, h2⟩ | ⟨b', c, hy', hz, h2⟩
    · rw [hy] at hy'; cases hy'; exact Or.inl ⟨a, c, hx, hz, SemEquiv.trans h1 h2⟩
    · rw [hy] at hy'; cases hy'
    · rw [hy] at hy'; cases hy'
    · rw [hy] at hy'; cases hy'; exact Or.inr ⟨a, c, hx, hz, SemEquiv.trans h1 h2⟩
  | .list _ => exact semEquiv_list_trans (fun a b => SemEquiv.trans a b) h1 h2
  | .map _ _ _ =>
    rcases h1 with ⟨ko1, hko1, h1⟩; rcases h2 with ⟨ko2, hko2, h2⟩
    rw [hko1] at hko2; cases hko2; exact ⟨ko1, hko1, fun k => (h1 k).trans (h2 k)⟩
termination_by t

/-- `EnvEquiv` is reflexive on well-formed environments. -/
theorem EnvEquiv.refl {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} :
    ∀ {Γ : List (Ty B)} {ρ : Env S Γ}, EnvWellFormed OI keyOrd ρ → EnvEquiv OI keyOrd ρ ρ
  | _, .nil, _ => trivial
  | _, .cons _ _, h => ⟨SemEquiv.refl h.1, EnvEquiv.refl h.2⟩

/-- Variable lookup preserves `EnvEquiv`. -/
theorem EnvEquiv.get {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} :
    ∀ {Γ : List (Ty B)} {t : Ty B} {ρ₁ ρ₂ : Env S Γ} (v : Var Γ t),
      EnvEquiv OI keyOrd ρ₁ ρ₂ → SemEquiv OI keyOrd t (ρ₁.get v) (ρ₂.get v)
  | _, _, .cons _ _, .cons _ _, .zero, h => h.1
  | _, _, .cons _ _, .cons _ _, .succ v, h => EnvEquiv.get v h.2

/-! ## 3. Atomic Operation Compatibility (`OpsMapCompatible`) -/

/-- Semantic compatibility of an interpretation `OI : OpsInterp S O` with registered key comparators
`keyOrd`: atomic operations map well-formed inputs to well-formed outputs and respect `SemEquiv`
on well-formed inputs. -/
structure OpsMapCompatible {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (keyOrd : (k : Ty B) → Option (MapKeyOrd O k)) : Prop where
  /-- Atomic evaluations map well-formed inputs to well-formed outputs. -/
  wellFormed_cod : ∀ o x, WellFormedVal OI keyOrd (O.dom o) x →
    WellFormedVal OI keyOrd (O.cod o) (OI.eval o x)
  /-- Atomic evaluations respect `SemEquiv` on well-formed inputs. -/
  respects_equiv : ∀ o x y,
    WellFormedVal OI keyOrd (O.dom o) x → WellFormedVal OI keyOrd (O.dom o) y →
    SemEquiv OI keyOrd (O.dom o) x y →
    SemEquiv OI keyOrd (O.cod o) (OI.eval o x) (OI.eval o y)

/-- Any `OpsInterp` whose atomic operations have map-free domains and codomains is automatically
`OpsMapCompatible`. -/
theorem OpsMapCompatible.of_mapFree {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (keyOrd : (k : Ty B) → Option (MapKeyOrd O k))
    (hmf : ∀ o, (O.dom o).mapFree = true ∧ (O.cod o).mapFree = true) :
    OpsMapCompatible OI keyOrd where
  wellFormed_cod o _ _ := WellFormedVal.of_mapFree (hmf o).2 _
  respects_equiv o x y _ _ h := by
    rw [SemEquiv.eq_of_mapFree (hmf o).1] at h
    rw [SemEquiv.eq_of_mapFree (hmf o).2, h]

/-! ## 4. Well-Formedness Preservation (`Expr.eval_wellFormed`) -/

private theorem eval_wellFormed_list_foldr {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {t u : Ty B}
    {Γ : List (Ty B)} (f : Expr O (t :: u :: Γ) u) {ρ : Env S Γ}
    (hf : ∀ x acc, WellFormedVal OI keyOrd t x → WellFormedVal OI keyOrd u acc →
      WellFormedVal OI keyOrd u (f.eval OI (.cons x (.cons acc ρ))))
    {xs : List (t.denote S)} (hxs : ∀ a ∈ xs, WellFormedVal OI keyOrd t a)
    {z : u.denote S} (hz : WellFormedVal OI keyOrd u z) :
    WellFormedVal OI keyOrd u (xs.foldr (fun x acc => f.eval OI (.cons x (.cons acc ρ))) z) := by
  induction xs with
  | nil => exact hz
  | cons x _ ih =>
    exact hf x _ (hxs x List.mem_cons_self) (ih fun a ha => hxs a (List.mem_cons_of_mem _ ha))

private theorem eval_wellFormed_var {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} :
    ∀ {Γ : List (Ty B)} {t : Ty B} (v : Var Γ t) {ρ : Env S Γ},
      EnvWellFormed OI keyOrd ρ → WellFormedVal OI keyOrd t (ρ.get v)
  | _, _, .zero, .cons _ _, h => h.1
  | _, _, .succ v, .cons _ ρ, h => eval_wellFormed_var v (ρ := ρ) h.2

/-- Every admissible `CostedIR` expression preserves `WellFormedVal` from well-formed
environments. -/
theorem Expr.eval_wellFormed {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd) :
    ∀ {Γ : List (Ty B)} {t : Ty B} (e : Expr O Γ t),
      UsesKeyOrd keyOrd e → ∀ {ρ : Env S Γ}, EnvWellFormed OI keyOrd ρ →
        WellFormedVal OI keyOrd t (e.eval OI ρ) := by
  intro Γ t e
  induction e with
  | var v => intro _ _ hρ; exact eval_wellFormed_var v hρ
  | unit | bool _ | nat _ | add _ _ | sub _ _ | mulK _ _ | divK _ _ | modK _ _
  | lt _ _ | eqN _ _ | not _ | and _ _ | len _ | anyB _ _ _ => intro _ _ _; trivial
  | none | nil => intro _ _ _ _ h; exact nomatch h
  | some _ iha => intro hu _ hρ _ ha; cases ha; exact iha hu hρ
  | pair _ _ iha ihb => intro hu _ hρ; exact ⟨iha hu.1 hρ, ihb hu.2 hρ⟩
  | fst _ iha => intro hu _ hρ; exact (iha hu hρ).1
  | snd _ iha => intro hu _ hρ; exact (iha hu hρ).2
  | inl _ iha | inr _ iha => intro hu _ hρ; exact iha hu hρ
  | letE _ _ iha ihb => intro hu _ hρ; exact ihb hu.2 ⟨iha hu.1 hρ, hρ⟩
  | ite _ _ _ _ iha ihb =>
    intro hu _ hρ; simp only [Expr.eval]; split; exacts [iha hu.2.1 hρ, ihb hu.2.2 hρ]
  | caseOpt e _ _ ihe ihn ihs =>
    intro hu ρ hρ; simp only [Expr.eval]; cases h : e.eval OI ρ
    · exact ihn hu.2.1 hρ
    · exact ihs hu.2.2 ⟨ihe hu.1 hρ _ h, hρ⟩
  | caseSum e _ _ ihe ihl ihr =>
    intro hu ρ hρ; simp only [Expr.eval]; have he := ihe hu.1 hρ; cases h : e.eval OI ρ
    · rw [h] at he; exact ihl hu.2.1 ⟨he, hρ⟩
    · rw [h] at he; exact ihr hu.2.2 ⟨he, hρ⟩
  | op o _ iha => intro hu _ hρ; exact hcompat.wellFormed_cod o _ (iha hu hρ)
  | cons _ _ ihx ihl =>
    intro hu _ hρ y hy; rcases List.mem_cons.1 hy with rfl | hy
    exacts [ihx hu.1 hρ, ihl hu.2 hρ y hy]
  | take _ _ _ _ ihl => intro hu _ hρ y hy; exact ihl hu.2 hρ y (List.mem_of_mem_take hy)
  | appendL _ _ _ iha ihb =>
    intro hu _ hρ y hy; rcases List.mem_append.1 (List.mem_of_mem_take hy) with hy | hy
    exacts [iha hu.1 hρ y hy, ihb hu.2 hρ y hy]
  | findB _ _ _ ihl _ =>
    intro hu _ hρ y hy; exact ihl hu.1 hρ y (List.mem_of_mem_take (List.mem_of_find?_eq_some hy))
  | mapB _ _ _ ihl ihf =>
    intro hu ρ hρ y hy; simp only [Expr.eval, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ihf hu.2 (ρ := .cons x ρ) ⟨ihl hu.1 hρ x (List.mem_of_mem_take hx), hρ⟩
  | foldrB _ _ _ f ihl ihz ihf =>
    intro hu ρ hρ
    exact eval_wellFormed_list_foldr f
      (fun x acc hx ha => ihf hu.2.2 (ρ := .cons x (.cons acc ρ)) ⟨hx, ha, hρ⟩)
      (fun a ha => ihl hu.1 hρ a (List.mem_of_mem_take ha)) (ihz hu.2.1 hρ)
  | mEmpty =>
    intro hu _ _; obtain ⟨ko, hko⟩ := Option.isSome_iff_exists.1 hu.1
    exact ⟨ko, hko, Nat.zero_le _, .nil⟩
  | mGet _ _ _ _ => intro hu _ _; exact WellFormedVal.of_mapFree (t := .opt _) hu.2.2.1 _
  | mSet _ _ _ _ _ _ _ ihm _ _ =>
    intro hu _ hρ; obtain ⟨ko, hko, rfl, rfl⟩ := hu.1
    obtain ⟨ko', hko', hwf⟩ := ihm hu.2.2.2.1 hρ; rw [hko] at hko'; cases hko'
    exact ⟨ko, hko, hwf.mSetVal (hord _ ko hko) _ _⟩

/-! ## 5. Congruence of `Expr.eval` and `Expr.costAt` Modulo `EnvEquiv` -/

private theorem forall₂_find? {α : Type} {R : α → α → Prop} {p₁ p₂ : α → Bool} :
    ∀ {xs ys : List α}, List.Forall₂ R xs ys →
      (∀ x ∈ xs, ∀ y ∈ ys, R x y → p₁ x = p₂ y) →
      (xs.find? p₁ = none ∧ ys.find? p₂ = none) ∨
        ∃ a b, xs.find? p₁ = some a ∧ ys.find? p₂ = some b ∧ R a b
  | [], [], .nil, _ => Or.inl ⟨rfl, rfl⟩
  | x :: _, y :: _, .cons hxy htl, hp => by
    have hpe := hp x List.mem_cons_self y List.mem_cons_self hxy
    simp only [List.find?_cons, hpe]
    cases p₂ y
    · exact forall₂_find? htl fun a ha b hb hr =>
        hp a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hr
    · exact Or.inr ⟨x, y, rfl, rfl, hxy⟩

private theorem forall₂_any {α : Type} {R : α → α → Prop} {p₁ p₂ : α → Bool} :
    ∀ {xs ys : List α}, List.Forall₂ R xs ys →
      (∀ x ∈ xs, ∀ y ∈ ys, R x y → p₁ x = p₂ y) → xs.any p₁ = ys.any p₂
  | [], [], .nil, _ => rfl
  | x :: _, y :: _, .cons hxy htl, hp => by
    simp only [List.any_cons, hp x List.mem_cons_self y List.mem_cons_self hxy,
      forall₂_any htl fun a ha b hb hr =>
        hp a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hr]

private theorem forall₂_map {α β : Type} {R : α → α → Prop} {Q : β → β → Prop} {f₁ f₂ : α → β} :
    ∀ {xs ys : List α}, List.Forall₂ R xs ys →
      (∀ x ∈ xs, ∀ y ∈ ys, R x y → Q (f₁ x) (f₂ y)) →
      List.Forall₂ Q (xs.map f₁) (ys.map f₂)
  | [], [], .nil, _ => .nil
  | x :: _, y :: _, .cons hxy htl, hf => .cons (hf x List.mem_cons_self y List.mem_cons_self hxy)
    (forall₂_map htl fun a ha b hb hr =>
      hf a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hr)

private theorem forall₂_foldr {α β : Type} {R : α → α → Prop} {PA PB : β → Prop}
    {Q : β → β → Prop} {f₁ f₂ : α → β → β} {z₁ z₂ : β} :
    ∀ {xs ys : List α}, List.Forall₂ R xs ys → PA z₁ → PB z₂ → Q z₁ z₂ →
      (∀ x ∈ xs, ∀ a, PA a → PA (f₁ x a)) →
      (∀ y ∈ ys, ∀ b, PB b → PB (f₂ y b)) →
      (∀ x ∈ xs, ∀ y ∈ ys, ∀ a b, PA a → PB b → R x y → Q a b → Q (f₁ x a) (f₂ y b)) →
      PA (xs.foldr f₁ z₁) ∧ PB (ys.foldr f₂ z₂) ∧ Q (xs.foldr f₁ z₁) (ys.foldr f₂ z₂)
  | [], [], .nil, hpa, hpb, hz, _, _, _ => ⟨hpa, hpb, hz⟩
  | x :: _, y :: _, .cons hxy htl, hpa, hpb, hz, hf₁, hf₂, hf => by
    obtain ⟨iha, ihb, ihq⟩ := forall₂_foldr htl hpa hpb hz
      (fun a ha => hf₁ a (List.mem_cons_of_mem _ ha))
      (fun b hb => hf₂ b (List.mem_cons_of_mem _ hb))
      (fun a ha b hb s₁ s₂ hs₁ hs₂ hr hs =>
        hf a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) s₁ s₂ hs₁ hs₂ hr hs)
    exact ⟨hf₁ x List.mem_cons_self _ iha, hf₂ y List.mem_cons_self _ ihb,
      hf x List.mem_cons_self y List.mem_cons_self _ _ iha ihb hxy ihq⟩

private theorem eval_congr_mapPrep {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {cap : ℕ} {k v : Ty B} (m : Expr O Γ (.map cap k v))
    (hmu : UsesKeyOrd keyOrd m) {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (hm : SemEquiv OI keyOrd (.map cap k v) (m.eval OI ρ₁) (m.eval OI ρ₂))
    {ko : MapKeyOrd O k} (hko : keyOrd k = some ko) :
    MapWellFormed OI cap ko.eqE (m.eval OI ρ₁) ∧
    MapWellFormed OI cap ko.eqE (m.eval OI ρ₂) ∧
    MapEquiv OI ko.eqE (m.eval OI ρ₁) (m.eval OI ρ₂) := by
  obtain ⟨ko₁, hko₁, hmwf₁⟩ := Expr.eval_wellFormed hord hcompat m hmu hw₁
  obtain ⟨ko₂, hko₂, hmwf₂⟩ := Expr.eval_wellFormed hord hcompat m hmu hw₂
  obtain ⟨ko', hko', hm'⟩ := hm
  rw [hko] at hko₁ hko₂ hko'; cases hko₁; cases hko₂; cases hko'
  exact ⟨hmwf₁, hmwf₂, hm'⟩

private theorem eval_congr_mGet {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {cap : ℕ} {k v : Ty B}
    (eqE ltE : Expr O [k, k] .bool) (m : Expr O Γ (.map cap k v)) (key : Expr O Γ k)
    {ρ₁ ρ₂ : Env S Γ} (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (hu : UsesKeyOrd keyOrd (.mGet eqE ltE m key))
    (hm : SemEquiv OI keyOrd (.map cap k v) (m.eval OI ρ₁) (m.eval OI ρ₂))
    (hk : SemEquiv OI keyOrd k (key.eval OI ρ₁) (key.eval OI ρ₂)) :
    SemEquiv OI keyOrd (.opt v) ((Expr.mGet eqE ltE m key).eval OI ρ₁)
      ((Expr.mGet eqE ltE m key).eval OI ρ₂) := by
  obtain ⟨⟨ko, hko, rfl, _⟩, hkf, hvf, hmu, _⟩ := hu
  obtain ⟨hmwf₁, hmwf₂, hm'⟩ := eval_congr_mapPrep hord hcompat m hmu hw₁ hw₂ hm hko
  simp only [Expr.eval_mGet]
  rw [(SemEquiv.eq_of_mapFree hkf).1 hk, List.take_of_length_le hmwf₁.1,
    List.take_of_length_le hmwf₂.1, hm' (key.eval OI ρ₂)]
  exact (SemEquiv.eq_of_mapFree (t := .opt v) hvf).mpr rfl

private theorem eval_congr_mSet {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {cap : ℕ} {k v : Ty B}
    (eqE ltE : Expr O [k, k] .bool) (m : Expr O Γ (.map cap k v))
    (key : Expr O Γ k) (val : Expr O Γ v)
    {ρ₁ ρ₂ : Env S Γ} (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (hu : UsesKeyOrd keyOrd (.mSet eqE ltE m key val))
    (hm : SemEquiv OI keyOrd (.map cap k v) (m.eval OI ρ₁) (m.eval OI ρ₂))
    (hk : SemEquiv OI keyOrd k (key.eval OI ρ₁) (key.eval OI ρ₂))
    (hv : SemEquiv OI keyOrd v (val.eval OI ρ₁) (val.eval OI ρ₂)) :
    SemEquiv OI keyOrd (.map cap k v) ((Expr.mSet eqE ltE m key val).eval OI ρ₁)
      ((Expr.mSet eqE ltE m key val).eval OI ρ₂) := by
  obtain ⟨⟨ko, hko, rfl, _⟩, hkf, hvf, hmu, _⟩ := hu
  obtain ⟨hmwf₁, hmwf₂, hm'⟩ := eval_congr_mapPrep hord hcompat m hmu hw₁ hw₂ hm hko
  simp only [Expr.eval_mSet]
  rw [(SemEquiv.eq_of_mapFree hkf).1 hk, (SemEquiv.eq_of_mapFree hvf).1 hv]
  exact ⟨ko, hko, MapEquiv.mSetVal (hord k ko hko) hmwf₁ hmwf₂ hm' _ _⟩

private theorem eval_congr_take {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {Γ : List (Ty B)} {t : Ty B} (K : ℕ) (n : Expr O Γ .nat) (l : Expr O Γ (.list t))
    {ρ₁ ρ₂ : Env S Γ} (hn : SemEquiv OI keyOrd .nat (n.eval OI ρ₁) (n.eval OI ρ₂))
    (hl : SemEquiv OI keyOrd (.list t) (l.eval OI ρ₁) (l.eval OI ρ₂)) :
    SemEquiv OI keyOrd (.list t) ((Expr.take K n l).eval OI ρ₁)
      ((Expr.take K n l).eval OI ρ₂) := by
  have hn' : n.eval OI ρ₁ = n.eval OI ρ₂ := hn
  change List.Forall₂ _ ((l.eval OI ρ₁).take (min (n.eval OI ρ₁) K))
    ((l.eval OI ρ₂).take (min (n.eval OI ρ₂) K))
  rw [hn']
  exact List.forall₂_take (min (n.eval OI ρ₂) K) hl

private theorem eval_congr_appendL {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {Γ : List (Ty B)} {t : Ty B} (K : ℕ) (a b : Expr O Γ (.list t)) {ρ₁ ρ₂ : Env S Γ}
    (ha : SemEquiv OI keyOrd (.list t) (a.eval OI ρ₁) (a.eval OI ρ₂))
    (hb : SemEquiv OI keyOrd (.list t) (b.eval OI ρ₁) (b.eval OI ρ₂)) :
    SemEquiv OI keyOrd (.list t) ((Expr.appendL K a b).eval OI ρ₁)
      ((Expr.appendL K a b).eval OI ρ₂) :=
  List.forall₂_take K (List.rel_append (R := SemEquiv OI keyOrd t) ha hb)

private theorem eval_congr_listElem {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t u : Ty B} (K : ℕ) (l : Expr O Γ (.list t)) (hl : UsesKeyOrd keyOrd l)
    {f : Expr O (t :: Γ) u} {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (ihf : ∀ {ρ₁' ρ₂' : Env S (t :: Γ)}, EnvWellFormed OI keyOrd ρ₁' →
      EnvWellFormed OI keyOrd ρ₂' → EnvEquiv OI keyOrd ρ₁' ρ₂' →
      SemEquiv OI keyOrd u (f.eval OI ρ₁') (f.eval OI ρ₂'))
    {x y : t.denote S} (hx : x ∈ (l.eval OI ρ₁).take K) (hy : y ∈ (l.eval OI ρ₂).take K)
    (hxy : SemEquiv OI keyOrd t x y) :
    SemEquiv OI keyOrd u (f.eval OI (.cons x ρ₁)) (f.eval OI (.cons y ρ₂)) :=
  ihf ⟨Expr.eval_wellFormed hord hcompat l hl hw₁ _ (List.mem_of_mem_take hx), hw₁⟩
    ⟨Expr.eval_wellFormed hord hcompat l hl hw₂ _ (List.mem_of_mem_take hy), hw₂⟩ ⟨hxy, heq⟩

private theorem eval_congr_findB {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t : Ty B} (K : ℕ) (l : Expr O Γ (.list t)) (p : Expr O (t :: Γ) .bool)
    (hl : UsesKeyOrd keyOrd l) {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (ihl : SemEquiv OI keyOrd (.list t) (l.eval OI ρ₁) (l.eval OI ρ₂))
    (ihp : ∀ {ρ₁' ρ₂' : Env S (t :: Γ)}, EnvWellFormed OI keyOrd ρ₁' →
      EnvWellFormed OI keyOrd ρ₂' → EnvEquiv OI keyOrd ρ₁' ρ₂' →
      SemEquiv OI keyOrd .bool (p.eval OI ρ₁') (p.eval OI ρ₂')) :
    SemEquiv OI keyOrd (.opt t) ((Expr.findB K l p).eval OI ρ₁) ((Expr.findB K l p).eval OI ρ₂) :=
  forall₂_find? (List.forall₂_take K ihl) fun _ hx _ hy hxy =>
    eval_congr_listElem hord hcompat K l hl hw₁ hw₂ heq ihp hx hy hxy

private theorem eval_congr_anyB {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t : Ty B} (K : ℕ) (l : Expr O Γ (.list t)) (p : Expr O (t :: Γ) .bool)
    (hl : UsesKeyOrd keyOrd l) {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (ihl : SemEquiv OI keyOrd (.list t) (l.eval OI ρ₁) (l.eval OI ρ₂))
    (ihp : ∀ {ρ₁' ρ₂' : Env S (t :: Γ)}, EnvWellFormed OI keyOrd ρ₁' →
      EnvWellFormed OI keyOrd ρ₂' → EnvEquiv OI keyOrd ρ₁' ρ₂' →
      SemEquiv OI keyOrd .bool (p.eval OI ρ₁') (p.eval OI ρ₂')) :
    SemEquiv OI keyOrd .bool ((Expr.anyB K l p).eval OI ρ₁) ((Expr.anyB K l p).eval OI ρ₂) :=
  forall₂_any (List.forall₂_take K ihl) fun _ hx _ hy hxy =>
    eval_congr_listElem hord hcompat K l hl hw₁ hw₂ heq ihp hx hy hxy

private theorem eval_congr_mapB {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t u : Ty B} (K : ℕ) (l : Expr O Γ (.list t)) (f : Expr O (t :: Γ) u)
    (hl : UsesKeyOrd keyOrd l) {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (ihl : SemEquiv OI keyOrd (.list t) (l.eval OI ρ₁) (l.eval OI ρ₂))
    (ihf : ∀ {ρ₁' ρ₂' : Env S (t :: Γ)}, EnvWellFormed OI keyOrd ρ₁' →
      EnvWellFormed OI keyOrd ρ₂' → EnvEquiv OI keyOrd ρ₁' ρ₂' →
      SemEquiv OI keyOrd u (f.eval OI ρ₁') (f.eval OI ρ₂')) :
    SemEquiv OI keyOrd (.list u) ((Expr.mapB K l f).eval OI ρ₁) ((Expr.mapB K l f).eval OI ρ₂) :=
  forall₂_map (List.forall₂_take K ihl) fun _ hx _ hy hxy =>
    eval_congr_listElem hord hcompat K l hl hw₁ hw₂ heq ihf hx hy hxy

private theorem eval_congr_foldrB {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t u : Ty B}
    (K : ℕ) (l : Expr O Γ (.list t)) (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u)
    (hl : UsesKeyOrd keyOrd l) (hz : UsesKeyOrd keyOrd z)
    (hf : UsesKeyOrd keyOrd f) {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (ihl : SemEquiv OI keyOrd (.list t) (l.eval OI ρ₁) (l.eval OI ρ₂))
    (ihz : SemEquiv OI keyOrd u (z.eval OI ρ₁) (z.eval OI ρ₂))
    (ihf : ∀ {ρ₁' ρ₂' : Env S (t :: u :: Γ)}, EnvWellFormed OI keyOrd ρ₁' →
      EnvWellFormed OI keyOrd ρ₂' → EnvEquiv OI keyOrd ρ₁' ρ₂' →
      SemEquiv OI keyOrd u (f.eval OI ρ₁') (f.eval OI ρ₂')) :
    SemEquiv OI keyOrd u ((Expr.foldrB K l z f).eval OI ρ₁)
      ((Expr.foldrB K l z f).eval OI ρ₂) :=
  (forall₂_foldr (List.forall₂_take K ihl)
    (Expr.eval_wellFormed hord hcompat z hz hw₁) (Expr.eval_wellFormed hord hcompat z hz hw₂) ihz
    (fun x hx a ha => Expr.eval_wellFormed hord hcompat f hf (ρ := .cons x (.cons a ρ₁))
      ⟨Expr.eval_wellFormed hord hcompat l hl hw₁ x (List.mem_of_mem_take hx), ha, hw₁⟩)
    (fun y hy b hb => Expr.eval_wellFormed hord hcompat f hf (ρ := .cons y (.cons b ρ₂))
      ⟨Expr.eval_wellFormed hord hcompat l hl hw₂ y (List.mem_of_mem_take hy), hb, hw₂⟩)
    (fun x hx y hy a b ha hb hxy hab =>
      ihf (ρ₁' := .cons x (.cons a ρ₁)) (ρ₂' := .cons y (.cons b ρ₂))
      ⟨Expr.eval_wellFormed hord hcompat l hl hw₁ x (List.mem_of_mem_take hx), ha, hw₁⟩
      ⟨Expr.eval_wellFormed hord hcompat l hl hw₂ y (List.mem_of_mem_take hy), hb, hw₂⟩
      ⟨hxy, hab, heq⟩)).2.2

/-- Case split on `SemEquiv` at `.opt t`, lifting `EnvWellFormed` and `EnvEquiv` to the `some`
branch. -/
theorem SemEquiv.caseOpt_cases {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {Γ : List (Ty B)} {t : Ty B} {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    {x₁ x₂ : Option (t.denote S)}
    (hxw₁ : WellFormedVal OI keyOrd (.opt t) x₁)
    (hxw₂ : WellFormedVal OI keyOrd (.opt t) x₂)
    (hx : SemEquiv OI keyOrd (.opt t) x₁ x₂)
    (P : Option (t.denote S) → Option (t.denote S) → Prop)
    (hnone : P none none)
    (hsome : ∀ {a₁ a₂ : t.denote S},
      EnvWellFormed OI keyOrd (.cons a₁ ρ₁) →
      EnvWellFormed OI keyOrd (.cons a₂ ρ₂) →
      EnvEquiv OI keyOrd (.cons a₁ ρ₁) (.cons a₂ ρ₂) →
      P (some a₁) (some a₂)) :
    P x₁ x₂ := by
  simp only [SemEquiv] at hx
  rcases hx with ⟨rfl, rfl⟩ | ⟨a₁, a₂, rfl, rfl, ha⟩
  · exact hnone
  · exact hsome ⟨hxw₁ a₁ rfl, hw₁⟩ ⟨hxw₂ a₂ rfl, hw₂⟩ ⟨ha, heq⟩

/-- Case split on `SemEquiv` at `.sum t₁ t₂`, lifting `EnvWellFormed` and `EnvEquiv` to both
branches. -/
theorem SemEquiv.caseSum_cases {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {Γ : List (Ty B)} {t₁ t₂ : Ty B} {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    {x₁ x₂ : t₁.denote S ⊕ t₂.denote S}
    (hxw₁ : WellFormedVal OI keyOrd (.sum t₁ t₂) x₁)
    (hxw₂ : WellFormedVal OI keyOrd (.sum t₁ t₂) x₂)
    (hx : SemEquiv OI keyOrd (.sum t₁ t₂) x₁ x₂)
    (P : t₁.denote S ⊕ t₂.denote S → t₁.denote S ⊕ t₂.denote S → Prop)
    (hinl : ∀ {a₁ a₂ : t₁.denote S},
      EnvWellFormed OI keyOrd (.cons a₁ ρ₁) →
      EnvWellFormed OI keyOrd (.cons a₂ ρ₂) →
      EnvEquiv OI keyOrd (.cons a₁ ρ₁) (.cons a₂ ρ₂) →
      P (.inl a₁) (.inl a₂))
    (hinr : ∀ {b₁ b₂ : t₂.denote S},
      EnvWellFormed OI keyOrd (.cons b₁ ρ₁) →
      EnvWellFormed OI keyOrd (.cons b₂ ρ₂) →
      EnvEquiv OI keyOrd (.cons b₁ ρ₁) (.cons b₂ ρ₂) →
      P (.inr b₁) (.inr b₂)) :
    P x₁ x₂ := by
  simp only [SemEquiv] at hx
  rcases hx with ⟨a₁, a₂, rfl, rfl, ha⟩ | ⟨b₁, b₂, rfl, rfl, hb⟩
  · exact hinl ⟨hxw₁, hw₁⟩ ⟨hxw₂, hw₂⟩ ⟨ha, heq⟩
  · exact hinr ⟨hxw₁, hw₁⟩ ⟨hxw₂, hw₂⟩ ⟨hb, heq⟩

private theorem eval_congr_caseSum_arms {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {a b c : Ty B}
    (e : Expr O Γ (.sum a b)) (l : Expr O (a :: Γ) c) (r : Expr O (b :: Γ) c)
    (he : UsesKeyOrd keyOrd e) {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (ihe : SemEquiv OI keyOrd (.sum a b) (e.eval OI ρ₁) (e.eval OI ρ₂))
    (ihl : ∀ {ρ₁' ρ₂' : Env S (a :: Γ)}, EnvWellFormed OI keyOrd ρ₁' →
      EnvWellFormed OI keyOrd ρ₂' → EnvEquiv OI keyOrd ρ₁' ρ₂' →
      SemEquiv OI keyOrd c (l.eval OI ρ₁') (l.eval OI ρ₂'))
    (ihr : ∀ {ρ₁' ρ₂' : Env S (b :: Γ)}, EnvWellFormed OI keyOrd ρ₁' →
      EnvWellFormed OI keyOrd ρ₂' → EnvEquiv OI keyOrd ρ₁' ρ₂' →
      SemEquiv OI keyOrd c (r.eval OI ρ₁') (r.eval OI ρ₂')) :
    SemEquiv OI keyOrd c ((Expr.caseSum e l r).eval OI ρ₁) ((Expr.caseSum e l r).eval OI ρ₂) := by
  simp only [Expr.eval]
  exact SemEquiv.caseSum_cases hw₁ hw₂ heq
    (Expr.eval_wellFormed hord hcompat e he hw₁)
    (Expr.eval_wellFormed hord hcompat e he hw₂) ihe
    (fun x₁ x₂ => SemEquiv OI keyOrd c
      (match x₁ with | .inl x => l.eval OI (.cons x ρ₁) | .inr y => r.eval OI (.cons y ρ₁))
      (match x₂ with | .inl x => l.eval OI (.cons x ρ₂) | .inr y => r.eval OI (.cons y ρ₂)))
    (fun hw1' hw2' heq' => ihl hw1' hw2' heq')
    (fun hw1' hw2' heq' => ihr hw1' hw2' heq')

private theorem eval_congr_caseOpt_arm {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t u : Ty B}
    (e : Expr O Γ (.opt t)) (n : Expr O Γ u) (s : Expr O (t :: Γ) u)
    (he : UsesKeyOrd keyOrd e) {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (ihe : SemEquiv OI keyOrd (.opt t) (e.eval OI ρ₁) (e.eval OI ρ₂))
    (ihn : SemEquiv OI keyOrd u (n.eval OI ρ₁) (n.eval OI ρ₂))
    (ihs : ∀ {ρ₁' ρ₂' : Env S (t :: Γ)}, EnvWellFormed OI keyOrd ρ₁' →
      EnvWellFormed OI keyOrd ρ₂' → EnvEquiv OI keyOrd ρ₁' ρ₂' →
      SemEquiv OI keyOrd u (s.eval OI ρ₁') (s.eval OI ρ₂')) :
    SemEquiv OI keyOrd u ((Expr.caseOpt e n s).eval OI ρ₁) ((Expr.caseOpt e n s).eval OI ρ₂) := by
  simp only [Expr.eval]
  exact SemEquiv.caseOpt_cases hw₁ hw₂ heq
    (Expr.eval_wellFormed hord hcompat e he hw₁)
    (Expr.eval_wellFormed hord hcompat e he hw₂) ihe
    (fun o₁ o₂ => SemEquiv OI keyOrd u
      (match o₁ with | none => n.eval OI ρ₁ | some x => s.eval OI (.cons x ρ₁))
      (match o₂ with | none => n.eval OI ρ₂ | some x => s.eval OI (.cons x ρ₂)))
    ihn (fun hw1' hw2' heq' => ihs hw1' hw2' heq')

/-- Admissible expressions respect `EnvEquiv` modulo `SemEquiv`. -/
theorem Expr.eval_congr_envEquiv {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd) :
    ∀ {Γ : List (Ty B)} {t : Ty B} (e : Expr O Γ t),
      UsesKeyOrd keyOrd e → ∀ {ρ₁ ρ₂ : Env S Γ},
        EnvWellFormed OI keyOrd ρ₁ → EnvWellFormed OI keyOrd ρ₂ →
        EnvEquiv OI keyOrd ρ₁ ρ₂ → SemEquiv OI keyOrd t (e.eval OI ρ₁) (e.eval OI ρ₂) := by
  intro Γ t e; induction e <;> intro hu ρ₁ ρ₂ hw₁ hw₂ heq
  case var => exact heq.get _
  case add _ _ iha ihb => exact congrArg₂ (· + ·) (iha hu.1 hw₁ hw₂ heq) (ihb hu.2 hw₁ hw₂ heq)
  case sub _ _ iha ihb => exact congrArg₂ (· - ·) (iha hu.1 hw₁ hw₂ heq) (ihb hu.2 hw₁ hw₂ heq)
  case mulK k _ iha => exact congrArg (k * ·) (iha hu hw₁ hw₂ heq)
  case divK k _ iha => exact congrArg (· / k) (iha hu hw₁ hw₂ heq)
  case modK k _ iha => exact congrArg (· % k) (iha hu hw₁ hw₂ heq)
  case lt _ _ iha ihb =>
    exact congrArg₂ (fun x y => decide (x < y)) (iha hu.1 hw₁ hw₂ heq) (ihb hu.2 hw₁ hw₂ heq)
  case eqN _ _ iha ihb =>
    exact congrArg₂ (fun x y => decide (x = y)) (iha hu.1 hw₁ hw₂ heq) (ihb hu.2 hw₁ hw₂ heq)
  case not _ iha => exact congrArg (!·) (iha hu hw₁ hw₂ heq)
  case and _ _ iha ihb => exact congrArg₂ (· && ·) (iha hu.1 hw₁ hw₂ heq) (ihb hu.2 hw₁ hw₂ heq)
  case ite c a b ihc iha ihb =>
    have hc : c.eval OI ρ₁ = c.eval OI ρ₂ := ihc hu.1 hw₁ hw₂ heq
    simp only [Expr.eval, hc]
    split <;> [exact iha hu.2.1 hw₁ hw₂ heq; exact ihb hu.2.2 hw₁ hw₂ heq]
  case pair _ _ iha ihb => exact ⟨iha hu.1 hw₁ hw₂ heq, ihb hu.2 hw₁ hw₂ heq⟩
  case fst _ iha => exact (iha hu hw₁ hw₂ heq).1
  case snd _ iha => exact (iha hu hw₁ hw₂ heq).2
  case inl _ iha => exact Or.inl ⟨_, _, rfl, rfl, iha hu hw₁ hw₂ heq⟩
  case inr _ iha => exact Or.inr ⟨_, _, rfl, rfl, iha hu hw₁ hw₂ heq⟩
  case some _ iha => exact Or.inr ⟨_, _, rfl, rfl, iha hu hw₁ hw₂ heq⟩
  case caseOpt e n s ihe ihn ihs =>
    exact eval_congr_caseOpt_arm hord hcompat e n s hu.1 hw₁ hw₂ heq
      (ihe hu.1 hw₁ hw₂ heq) (ihn hu.2.1 hw₁ hw₂ heq) (ihs hu.2.2)
  case caseSum e l r ihe ihl ihr =>
    exact eval_congr_caseSum_arms hord hcompat e l r hu.1 hw₁ hw₂ heq
      (ihe hu.1 hw₁ hw₂ heq) (ihl hu.2.1) (ihr hu.2.2)
  case letE a _ iha ihb =>
    exact ihb hu.2 ⟨Expr.eval_wellFormed hord hcompat a hu.1 hw₁, hw₁⟩
      ⟨Expr.eval_wellFormed hord hcompat a hu.1 hw₂, hw₂⟩ ⟨iha hu.1 hw₁ hw₂ heq, heq⟩
  case op o a iha =>
    exact hcompat.respects_equiv o _ _ (Expr.eval_wellFormed hord hcompat a hu hw₁)
      (Expr.eval_wellFormed hord hcompat a hu hw₂) (iha hu hw₁ hw₂ heq)
  case cons _ _ iha ihl => exact .cons (iha hu.1 hw₁ hw₂ heq) (ihl hu.2 hw₁ hw₂ heq)
  case len _ ihl => exact (ihl hu hw₁ hw₂ heq).length_eq
  case take =>
    rename_i ihn ihl; exact eval_congr_take _ _ _ (ihn hu.1 hw₁ hw₂ heq) (ihl hu.2 hw₁ hw₂ heq)
  case appendL K a b iha ihb =>
    exact eval_congr_appendL K a b (iha hu.1 hw₁ hw₂ heq) (ihb hu.2 hw₁ hw₂ heq)
  case findB K l p ihl ihp =>
    exact eval_congr_findB hord hcompat K l p hu.1 hw₁ hw₂ heq (ihl hu.1 hw₁ hw₂ heq) (ihp hu.2)
  case anyB K l p ihl ihp =>
    exact eval_congr_anyB hord hcompat K l p hu.1 hw₁ hw₂ heq (ihl hu.1 hw₁ hw₂ heq) (ihp hu.2)
  case mapB K l f ihl ihf =>
    exact eval_congr_mapB hord hcompat K l f hu.1 hw₁ hw₂ heq (ihl hu.1 hw₁ hw₂ heq) (ihf hu.2)
  case foldrB K l z f ihl ihz ihf =>
    exact eval_congr_foldrB hord hcompat K l z f hu.1 hu.2.1 hu.2.2 hw₁ hw₂ heq
      (ihl hu.1 hw₁ hw₂ heq) (ihz hu.2.1 hw₁ hw₂ heq) (ihf hu.2.2)
  case mEmpty =>
    obtain ⟨ko, hko⟩ := Option.isSome_iff_exists.1 hu.1; exact ⟨ko, hko, fun _ => rfl⟩
  case mGet eqE ltE m key _ _ ihm ihk =>
    exact eval_congr_mGet hord hcompat eqE ltE m key hw₁ hw₂ hu
      (ihm hu.2.2.2.1 hw₁ hw₂ heq) (ihk hu.2.2.2.2 hw₁ hw₂ heq)
  case mSet eqE ltE m key val _ _ ihm ihk ihv =>
    exact eval_congr_mSet hord hcompat eqE ltE m key val hw₁ hw₂ hu
      (ihm hu.2.2.2.1 hw₁ hw₂ heq) (ihk hu.2.2.2.2.1 hw₁ hw₂ heq) (ihv hu.2.2.2.2.2 hw₁ hw₂ heq)
  all_goals simp [SemEquiv, Expr.eval]

private theorem costAt_congr_caseOpt {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t u : Ty B} (e : Expr O Γ (.opt t)) (n : Expr O Γ u)
    (s : Expr O (t :: Γ) u) (hu : UsesKeyOrd keyOrd (.caseOpt e n s))
    {ρ₁ ρ₂ : Env S Γ} (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂) (he : e.costAt OI ρ₁ = e.costAt OI ρ₂)
    (hn : n.costAt OI ρ₁ = n.costAt OI ρ₂)
    (hs : ∀ {a₁ a₂ : t.denote S},
      EnvWellFormed OI keyOrd (.cons a₁ ρ₁) → EnvWellFormed OI keyOrd (.cons a₂ ρ₂) →
      EnvEquiv OI keyOrd (.cons a₁ ρ₁) (.cons a₂ ρ₂) →
      s.costAt OI (.cons a₁ ρ₁) = s.costAt OI (.cons a₂ ρ₂)) :
    (Expr.caseOpt e n s).costAt OI ρ₁ = (Expr.caseOpt e n s).costAt OI ρ₂ := by
  simp only [Expr.costAt, he]
  exact congrArg (e.costAt OI ρ₂ + · + 1) <|
    SemEquiv.caseOpt_cases hw₁ hw₂ heq
      (Expr.eval_wellFormed hord hcompat e hu.1 hw₁)
      (Expr.eval_wellFormed hord hcompat e hu.1 hw₂)
      (Expr.eval_congr_envEquiv hord hcompat e hu.1 hw₁ hw₂ heq)
      (fun o₁ o₂ =>
        (match o₁ with | none => n.costAt OI ρ₁ | some x => s.costAt OI (.cons x ρ₁)) =
        (match o₂ with | none => n.costAt OI ρ₂ | some x => s.costAt OI (.cons x ρ₂)))
      hn hs

private theorem costAt_congr_caseSum {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t₁ t₂ u : Ty B} (e : Expr O Γ (.sum t₁ t₂))
    (l : Expr O (t₁ :: Γ) u) (r : Expr O (t₂ :: Γ) u)
    (hu : UsesKeyOrd keyOrd (.caseSum e l r)) {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂) (he : e.costAt OI ρ₁ = e.costAt OI ρ₂)
    (hl : ∀ {a₁ a₂ : t₁.denote S},
      EnvWellFormed OI keyOrd (.cons a₁ ρ₁) → EnvWellFormed OI keyOrd (.cons a₂ ρ₂) →
      EnvEquiv OI keyOrd (.cons a₁ ρ₁) (.cons a₂ ρ₂) →
      l.costAt OI (.cons a₁ ρ₁) = l.costAt OI (.cons a₂ ρ₂))
    (hr : ∀ {b₁ b₂ : t₂.denote S},
      EnvWellFormed OI keyOrd (.cons b₁ ρ₁) → EnvWellFormed OI keyOrd (.cons b₂ ρ₂) →
      EnvEquiv OI keyOrd (.cons b₁ ρ₁) (.cons b₂ ρ₂) →
      r.costAt OI (.cons b₁ ρ₁) = r.costAt OI (.cons b₂ ρ₂)) :
    (Expr.caseSum e l r).costAt OI ρ₁ = (Expr.caseSum e l r).costAt OI ρ₂ := by
  simp only [Expr.costAt, he]
  exact congrArg (e.costAt OI ρ₂ + · + 1) <|
    SemEquiv.caseSum_cases hw₁ hw₂ heq
      (Expr.eval_wellFormed hord hcompat e hu.1 hw₁)
      (Expr.eval_wellFormed hord hcompat e hu.1 hw₂)
      (Expr.eval_congr_envEquiv hord hcompat e hu.1 hw₁ hw₂ heq)
      (fun x₁ x₂ =>
        (match x₁ with | .inl x => l.costAt OI (.cons x ρ₁) | .inr y => r.costAt OI (.cons y ρ₁)) =
        (match x₂ with | .inl x => l.costAt OI (.cons x ρ₂) | .inr y => r.costAt OI (.cons y ρ₂)))
      hl hr

/-- Admissible expressions have identical `Expr.costAt` on `EnvEquiv` well-formed environments. -/
theorem Expr.costAt_congr_envEquiv {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd) :
    ∀ {Γ : List (Ty B)} {t : Ty B} (e : Expr O Γ t),
      UsesKeyOrd keyOrd e → ∀ {ρ₁ ρ₂ : Env S Γ},
        EnvWellFormed OI keyOrd ρ₁ → EnvWellFormed OI keyOrd ρ₂ →
        EnvEquiv OI keyOrd ρ₁ ρ₂ → e.costAt OI ρ₁ = e.costAt OI ρ₂ := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil | mEmpty => intro _ _ _ _ _ _; rfl
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | op _ _ iha | len _ iha =>
    intro hu _ _ hw₁ hw₂ heq; simp only [Expr.costAt, iha hu hw₁ hw₂ heq]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ _ iha ihb | appendL _ _ _ iha ihb =>
    intro hu _ _ hw₁ hw₂ heq; simp only [Expr.costAt, iha hu.1 hw₁ hw₂ heq, ihb hu.2 hw₁ hw₂ heq]
  | mGet _ _ _ _ _ _ ihm ihk =>
    intro hu _ _ hw₁ hw₂ heq
    simp only [Expr.costAt, ihm hu.2.2.2.1 hw₁ hw₂ heq, ihk hu.2.2.2.2 hw₁ hw₂ heq]
  | findB _ _ _ ihl _ | anyB _ _ _ ihl _ | mapB _ _ _ ihl _ =>
    intro hu _ _ hw₁ hw₂ heq; simp only [Expr.costAt, ihl hu.1 hw₁ hw₂ heq]
  | foldrB _ _ _ _ ihl ihz _ =>
    intro hu _ _ hw₁ hw₂ heq; simp only [Expr.costAt, ihl hu.1 hw₁ hw₂ heq, ihz hu.2.1 hw₁ hw₂ heq]
  | mSet _ _ _ _ _ _ _ ihm ihk ihv =>
    intro hu _ _ hw₁ hw₂ heq; simp only [Expr.costAt, ihm hu.2.2.2.1 hw₁ hw₂ heq,
      ihk hu.2.2.2.2.1 hw₁ hw₂ heq, ihv hu.2.2.2.2.2 hw₁ hw₂ heq]
  | letE a _ iha ihb =>
    intro hu ρ₁ ρ₂ hw₁ hw₂ heq; simp only [Expr.costAt, iha hu.1 hw₁ hw₂ heq,
      ihb (ρ₁ := .cons (a.eval OI ρ₁) ρ₁) (ρ₂ := .cons (a.eval OI ρ₂) ρ₂) hu.2
        ⟨Expr.eval_wellFormed hord hcompat a hu.1 hw₁, hw₁⟩
        ⟨Expr.eval_wellFormed hord hcompat a hu.1 hw₂, hw₂⟩
        ⟨Expr.eval_congr_envEquiv hord hcompat a hu.1 hw₁ hw₂ heq, heq⟩]
  | ite c _ _ ihc iha ihb =>
    intro hu _ _ hw₁ hw₂ heq; have hc' := Expr.eval_congr_envEquiv hord hcompat c hu.1 hw₁ hw₂ heq
    simp only [SemEquiv] at hc'; simp only [Expr.costAt, ihc hu.1 hw₁ hw₂ heq, hc']
    split <;> [exact congrArg (c.costAt OI _ + · + 1) (iha hu.2.1 hw₁ hw₂ heq);
      exact congrArg (c.costAt OI _ + · + 1) (ihb hu.2.2 hw₁ hw₂ heq)]
  | caseOpt e n s ihe ihn ihs =>
    intro hu _ _ hw₁ hw₂ heq
    exact costAt_congr_caseOpt hord hcompat e n s hu hw₁ hw₂ heq
      (ihe hu.1 hw₁ hw₂ heq) (ihn hu.2.1 hw₁ hw₂ heq) (fun hw1 hw2 heq' => ihs hu.2.2 hw1 hw2 heq')
  | caseSum e l r ihe ihl ihr =>
    intro hu _ _ hw₁ hw₂ heq
    exact costAt_congr_caseSum hord hcompat e l r hu hw₁ hw₂ heq
      (ihe hu.1 hw₁ hw₂ heq) (fun hw1 hw2 heq' => ihl hu.2.1 hw1 hw2 heq')
      (fun hw1 hw2 heq' => ihr hu.2.2 hw1 hw2 heq')

end Cslib.Computability.CostedIR
