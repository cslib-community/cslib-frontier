/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.Widths
import CslibFrontier.Foundations.Data.List.Forall2

/-!
# Machine-Free Map-Order Semantic Equivalence for `CostedIR`

Defines the machine-free semantic equivalence layer over `CostedIR.Expr`, establishing that the
association-list order of finite maps (`Ty.map cap k v`) is unobservable through admissible
expressions (`UsesKeyOrd`), in evaluated result (`Expr.eval_congr_envEquiv`), declared
input-specialized cost (`Expr.costAt_congr_envEquiv`), and the conservative width annotation
(`Expr.widthAt_congr_envEquiv`), and that admissible expressions preserve map well-formedness
(`Expr.eval_wellFormed`).

This establishes the machine-free list-order irrelevance boundary (`#2205`) described in
`CslibFrontier.Computability.CostedIR.Core` and `CslibFrontier.Computability.CostedIR.Widths`,
for follow-up compilation work (`#2205`), without referencing any `Cslib.WordRAM` representation,
word width, or register realization:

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
   `Expr.costAt_congr_envEquiv`, `Expr.widthAt_congr_envEquiv`):** every `UsesKeyOrd` expression
   maps well-formed environments to well-formed values and produces `SemEquiv` results and
   identical `Expr.costAt` and `Expr.widthAt` annotations on `EnvEquiv` well-formed environments.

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
* `Expr.eval_foldr_step_congr`, `Expr.eval_while_step_congr`: preservation of well-formed,
  equivalent states by fold and while steps.
* `WellFormedVal.forall₂`: well-formed equivalent lists have related entries.
* `Cslib.Computability.CostedIR.Expr.eval_wellFormed`: well-formedness preservation.
* `Cslib.Computability.CostedIR.Expr.eval_congr_envEquiv`,
  `Cslib.Computability.CostedIR.Expr.costAt_congr_envEquiv`,
  `Cslib.Computability.CostedIR.Expr.widthAt_congr_envEquiv`: list-order irrelevance of
  `Expr.eval`, `Expr.costAt`, and `Expr.widthAt` on `EnvEquiv` well-formed environments.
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
its key type `k` (retaining `ko.ltE = ltE` for the compiler in `#2205`). Comparator staticness
is a separate condition in `Expr.IsStatic`. -/
@[expose] def UsesKeyOrd {B : Type} {O : OpSig B}
    (keyOrd : (k : Ty B) → Option (MapKeyOrd O k)) :
    {Γ : List (Ty B)} → {t : Ty B} → Expr O Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => True
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a
  | _, _, .len a => UsesKeyOrd keyOrd a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b
  | _, _, .appendL a b | _, _, .findB a b | _, _, .anyB a b
  | _, _, .mapB a b => UsesKeyOrd keyOrd a ∧ UsesKeyOrd keyOrd b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .caseList a b c | _, _, .foldrB a b c
  | _, _, .whileB a b c => UsesKeyOrd keyOrd a ∧ UsesKeyOrd keyOrd b ∧ UsesKeyOrd keyOrd c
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

/-- Well-formed equivalent lists have well-formed, equivalent entries at each position. -/
theorem WellFormedVal.forall₂ {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {t : Ty B} {l₁ l₂ : List (t.denote S)}
    (hw₁ : WellFormedVal OI keyOrd (.list t) l₁) (hw₂ : WellFormedVal OI keyOrd (.list t) l₂)
    (hl : List.Forall₂ (SemEquiv OI keyOrd t) l₁ l₂) :
    List.Forall₂ (fun a b => WellFormedVal OI keyOrd t a ∧ WellFormedVal OI keyOrd t b ∧
      SemEquiv OI keyOrd t a b) l₁ l₂ :=
  List.forall₂_iff_get.2 ⟨hl.length_eq, fun i hi₁ hi₂ =>
    ⟨hw₁ _ (List.getElem_mem hi₁), hw₂ _ (List.getElem_mem hi₂),
     (List.forall₂_iff_get.1 hl).2 i hi₁ hi₂⟩⟩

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

private theorem eval_wellFormed_while {α : Type} {P : α → Prop} {step : α → Option α}
    (hstep : ∀ s, P s → ∀ s' ∈ step s, P s') :
    ∀ n s, P s → P (whileEval step n s)
  | 0, _, hs => hs
  | n + 1, s, hs => by
    simp only [whileEval]
    cases h : step s with
    | none => exact hs
    | some s' => exact eval_wellFormed_while hstep n s' (hstep s hs s' h)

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
  | lt _ _ | eqN _ _ | not _ | and _ _ | len _ | anyB _ _ => intro _ _ _; trivial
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
  | caseList e _ _ ihe ihn ihc =>
    intro hu ρ hρ; simp only [Expr.eval]; have he := ihe hu.1 hρ; cases h : e.eval OI ρ
    · exact ihn hu.2.1 hρ
    · rw [h] at he
      exact ihc hu.2.2 ⟨he _ List.mem_cons_self, fun a ha => he a (List.mem_cons_of_mem _ ha), hρ⟩
  | op o _ iha => intro hu _ hρ; exact hcompat.wellFormed_cod o _ (iha hu hρ)
  | cons _ _ ihx ihl =>
    intro hu _ hρ y hy; rcases List.mem_cons.1 hy with rfl | hy
    exacts [ihx hu.1 hρ, ihl hu.2 hρ y hy]
  | take _ _ _ ihl => intro hu _ hρ y hy; exact ihl hu.2 hρ y (List.mem_of_mem_take hy)
  | appendL _ _ iha ihb =>
    intro hu _ hρ y hy; rcases List.mem_append.1 hy with hy | hy
    exacts [iha hu.1 hρ y hy, ihb hu.2 hρ y hy]
  | findB _ _ ihl _ =>
    intro hu _ hρ y hy; exact ihl hu.1 hρ y (List.mem_of_find?_eq_some hy)
  | mapB _ _ ihl ihf =>
    intro hu ρ hρ y hy; simp only [Expr.eval, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ihf hu.2 (ρ := .cons x ρ) ⟨ihl hu.1 hρ x hx, hρ⟩
  | foldrB _ _ f ihl ihz ihf =>
    intro hu ρ hρ
    exact eval_wellFormed_list_foldr f
      (fun x acc hx ha => ihf hu.2.2 (ρ := .cons x (.cons acc ρ)) ⟨hx, ha, hρ⟩)
      (ihl hu.1 hρ) (ihz hu.2.1 hρ)
  | whileB _ _ _ _ ihi ihs =>
    intro hu ρ hρ
    exact eval_wellFormed_while
      (fun s hs s' hs' => ihs hu.2.2 (ρ := .cons s ρ) ⟨hs, hρ⟩ s' hs') _ _ (ihi hu.2.1 hρ)
  | mEmpty =>
    intro hu _ _; obtain ⟨ko, hko⟩ := Option.isSome_iff_exists.1 hu.1
    exact ⟨ko, hko, Nat.zero_le _, .nil⟩
  | mGet _ _ _ _ => intro hu _ _; exact WellFormedVal.of_mapFree (t := .opt _) hu.2.2.1 _
  | mSet _ _ _ _ _ _ _ ihm _ _ =>
    intro hu _ hρ; obtain ⟨ko, hko, rfl, rfl⟩ := hu.1
    obtain ⟨ko', hko', hwf⟩ := ihm hu.2.2.2.1 hρ; rw [hko] at hko'; cases hko'
    exact ⟨ko, hko, hwf.mSetVal (hord _ ko hko) _ _⟩

/-! ## 5. Congruence of `Expr.eval` Modulo `EnvEquiv` -/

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
    {Γ : List (Ty B)} {t : Ty B} (n : Expr O Γ .nat) (l : Expr O Γ (.list t))
    {ρ₁ ρ₂ : Env S Γ} (hn : SemEquiv OI keyOrd .nat (n.eval OI ρ₁) (n.eval OI ρ₂))
    (hl : SemEquiv OI keyOrd (.list t) (l.eval OI ρ₁) (l.eval OI ρ₂)) :
    SemEquiv OI keyOrd (.list t) ((Expr.take n l).eval OI ρ₁) ((Expr.take n l).eval OI ρ₂) := by
  have hn' : n.eval OI ρ₁ = n.eval OI ρ₂ := hn
  change List.Forall₂ _ ((l.eval OI ρ₁).take (n.eval OI ρ₁)) ((l.eval OI ρ₂).take (n.eval OI ρ₂))
  rw [hn']
  exact List.forall₂_take (n.eval OI ρ₂) hl

private theorem eval_congr_findB {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t : Ty B} (l : Expr O Γ (.list t)) (p : Expr O (t :: Γ) .bool)
    (hl : UsesKeyOrd keyOrd l) {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (ihl : SemEquiv OI keyOrd (.list t) (l.eval OI ρ₁) (l.eval OI ρ₂))
    (ihp : ∀ {ρ₁' ρ₂' : Env S (t :: Γ)}, EnvWellFormed OI keyOrd ρ₁' →
      EnvWellFormed OI keyOrd ρ₂' → EnvEquiv OI keyOrd ρ₁' ρ₂' →
      SemEquiv OI keyOrd .bool (p.eval OI ρ₁') (p.eval OI ρ₂')) :
    SemEquiv OI keyOrd (.opt t) ((Expr.findB l p).eval OI ρ₁) ((Expr.findB l p).eval OI ρ₂) := by
  have hrel := WellFormedVal.forall₂ (Expr.eval_wellFormed hord hcompat l hl hw₁)
    (Expr.eval_wellFormed hord hcompat l hl hw₂) ihl
  rcases hrel.find? (fun a b ⟨hx, hy, hxy⟩ =>
      ihp (ρ₁' := .cons a ρ₁) (ρ₂' := .cons b ρ₂) ⟨hx, hw₁⟩ ⟨hy, hw₂⟩ ⟨hxy, heq⟩)
    with h | ⟨a, b, h₁, h₂, hxy⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, b, h₁, h₂, hxy.2.2⟩

private theorem eval_congr_anyB {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t : Ty B} (l : Expr O Γ (.list t)) (p : Expr O (t :: Γ) .bool)
    (hl : UsesKeyOrd keyOrd l) {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (ihl : SemEquiv OI keyOrd (.list t) (l.eval OI ρ₁) (l.eval OI ρ₂))
    (ihp : ∀ {ρ₁' ρ₂' : Env S (t :: Γ)}, EnvWellFormed OI keyOrd ρ₁' →
      EnvWellFormed OI keyOrd ρ₂' → EnvEquiv OI keyOrd ρ₁' ρ₂' →
      SemEquiv OI keyOrd .bool (p.eval OI ρ₁') (p.eval OI ρ₂')) :
    SemEquiv OI keyOrd .bool ((Expr.anyB l p).eval OI ρ₁) ((Expr.anyB l p).eval OI ρ₂) :=
  (WellFormedVal.forall₂ (Expr.eval_wellFormed hord hcompat l hl hw₁)
    (Expr.eval_wellFormed hord hcompat l hl hw₂) ihl).any_eq
    fun _ _ ⟨hx, hy, hxy⟩ => ihp ⟨hx, hw₁⟩ ⟨hy, hw₂⟩ ⟨hxy, heq⟩

private theorem eval_congr_mapB {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t u : Ty B} (l : Expr O Γ (.list t)) (f : Expr O (t :: Γ) u)
    (hl : UsesKeyOrd keyOrd l) {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (ihl : SemEquiv OI keyOrd (.list t) (l.eval OI ρ₁) (l.eval OI ρ₂))
    (ihf : ∀ {ρ₁' ρ₂' : Env S (t :: Γ)}, EnvWellFormed OI keyOrd ρ₁' →
      EnvWellFormed OI keyOrd ρ₂' → EnvEquiv OI keyOrd ρ₁' ρ₂' →
      SemEquiv OI keyOrd u (f.eval OI ρ₁') (f.eval OI ρ₂')) :
    SemEquiv OI keyOrd (.list u) ((Expr.mapB l f).eval OI ρ₁) ((Expr.mapB l f).eval OI ρ₂) :=
  List.rel_map (fun {_ _} ⟨hx, hy, hxy⟩ => ihf ⟨hx, hw₁⟩ ⟨hy, hw₂⟩ ⟨hxy, heq⟩)
    (WellFormedVal.forall₂ (Expr.eval_wellFormed hord hcompat l hl hw₁)
      (Expr.eval_wellFormed hord hcompat l hl hw₂) ihl)

/-- A right-fold step preserves the relation of well-formed, equivalent accumulators whenever
it gives equivalent results on well-formed, equivalent extended environments. -/
theorem Expr.eval_foldr_step_congr {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t u : Ty B} (f : Expr O (t :: u :: Γ) u)
    (hf : UsesKeyOrd keyOrd f) {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (hEval : ∀ {η₁ η₂ : Env S (t :: u :: Γ)}, EnvWellFormed OI keyOrd η₁ →
      EnvWellFormed OI keyOrd η₂ → EnvEquiv OI keyOrd η₁ η₂ →
      SemEquiv OI keyOrd u (f.eval OI η₁) (f.eval OI η₂))
    {x y : t.denote S} {a b : u.denote S}
    (hxy : WellFormedVal OI keyOrd t x ∧ WellFormedVal OI keyOrd t y ∧ SemEquiv OI keyOrd t x y)
    (hab : WellFormedVal OI keyOrd u a ∧ WellFormedVal OI keyOrd u b ∧ SemEquiv OI keyOrd u a b) :
    WellFormedVal OI keyOrd u (f.eval OI (.cons x (.cons a ρ₁))) ∧
      WellFormedVal OI keyOrd u (f.eval OI (.cons y (.cons b ρ₂))) ∧
      SemEquiv OI keyOrd u (f.eval OI (.cons x (.cons a ρ₁))) (f.eval OI (.cons y (.cons b ρ₂))) :=
  ⟨Expr.eval_wellFormed hord hcompat f hf ⟨hxy.1, hab.1, hw₁⟩,
    Expr.eval_wellFormed hord hcompat f hf ⟨hxy.2.1, hab.2.1, hw₂⟩,
    hEval ⟨hxy.1, hab.1, hw₁⟩ ⟨hxy.2.1, hab.2.1, hw₂⟩ ⟨hxy.2.2, hab.2.2, heq⟩⟩

private theorem eval_congr_foldrB {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t u : Ty B}
    (l : Expr O Γ (.list t)) (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u)
    (hl : UsesKeyOrd keyOrd l) (hz : UsesKeyOrd keyOrd z)
    (hf : UsesKeyOrd keyOrd f) {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (ihl : SemEquiv OI keyOrd (.list t) (l.eval OI ρ₁) (l.eval OI ρ₂))
    (ihz : SemEquiv OI keyOrd u (z.eval OI ρ₁) (z.eval OI ρ₂))
    (ihf : ∀ {ρ₁' ρ₂' : Env S (t :: u :: Γ)}, EnvWellFormed OI keyOrd ρ₁' →
      EnvWellFormed OI keyOrd ρ₂' → EnvEquiv OI keyOrd ρ₁' ρ₂' →
      SemEquiv OI keyOrd u (f.eval OI ρ₁') (f.eval OI ρ₂')) :
    SemEquiv OI keyOrd u ((Expr.foldrB l z f).eval OI ρ₁) ((Expr.foldrB l z f).eval OI ρ₂) :=
  (List.rel_foldr (P := (fun a b =>
      WellFormedVal OI keyOrd u a ∧ WellFormedVal OI keyOrd u b ∧ SemEquiv OI keyOrd u a b))
    (fun {x y} hxy {a b} hab =>
      Expr.eval_foldr_step_congr hord hcompat f hf hw₁ hw₂ heq ihf
        (x := x) (y := y) (a := a) (b := b) hxy hab)
    ⟨Expr.eval_wellFormed hord hcompat z hz hw₁, Expr.eval_wellFormed hord hcompat z hz hw₂, ihz⟩
    (WellFormedVal.forall₂ (Expr.eval_wellFormed hord hcompat l hl hw₁)
      (Expr.eval_wellFormed hord hcompat l hl hw₂) ihl)).2.2

/-- A while step takes well-formed, equivalent states to matching stop decisions or to
well-formed, equivalent successor states. -/
theorem Expr.eval_while_step_congr {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {s : Ty B} (step : Expr O (s :: Γ) (.opt s))
    (hs : UsesKeyOrd keyOrd step) {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (hEval : ∀ {η₁ η₂ : Env S (s :: Γ)}, EnvWellFormed OI keyOrd η₁ →
      EnvWellFormed OI keyOrd η₂ → EnvEquiv OI keyOrd η₁ η₂ →
      SemEquiv OI keyOrd (.opt s) (step.eval OI η₁) (step.eval OI η₂))
    (a b : s.denote S)
    (hab : WellFormedVal OI keyOrd s a ∧ WellFormedVal OI keyOrd s b ∧ SemEquiv OI keyOrd s a b) :
    (step.eval OI (.cons a ρ₁) = Option.none ∧ step.eval OI (.cons b ρ₂) = Option.none) ∨
      ∃ a' b', step.eval OI (.cons a ρ₁) = Option.some a' ∧
        step.eval OI (.cons b ρ₂) = Option.some b' ∧
        WellFormedVal OI keyOrd s a' ∧ WellFormedVal OI keyOrd s b' ∧
        SemEquiv OI keyOrd s a' b' := by
  have hr := hEval (η₁ := .cons a ρ₁) (η₂ := .cons b ρ₂)
    ⟨hab.1, hw₁⟩ ⟨hab.2.1, hw₂⟩ ⟨hab.2.2, heq⟩
  rcases hr with hstop | ⟨a', b', h₁, h₂, hRel⟩
  · exact Or.inl hstop
  · exact Or.inr ⟨a', b', h₁, h₂,
      Expr.eval_wellFormed hord hcompat step hs (ρ := .cons a ρ₁) ⟨hab.1, hw₁⟩ a' h₁,
      Expr.eval_wellFormed hord hcompat step hs (ρ := .cons b ρ₂) ⟨hab.2.1, hw₂⟩ b' h₂, hRel⟩

private theorem eval_congr_whileB {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {s : Ty B}
    (b : Expr O Γ .nat) (init : Expr O Γ s) (step : Expr O (s :: Γ) (.opt s))
    (hi : UsesKeyOrd keyOrd init) (hs : UsesKeyOrd keyOrd step) {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (ihb : SemEquiv OI keyOrd .nat (b.eval OI ρ₁) (b.eval OI ρ₂))
    (ihi : SemEquiv OI keyOrd s (init.eval OI ρ₁) (init.eval OI ρ₂))
    (ihs : ∀ {ρ₁' ρ₂' : Env S (s :: Γ)}, EnvWellFormed OI keyOrd ρ₁' →
      EnvWellFormed OI keyOrd ρ₂' → EnvEquiv OI keyOrd ρ₁' ρ₂' →
      SemEquiv OI keyOrd (.opt s) (step.eval OI ρ₁') (step.eval OI ρ₂')) :
    SemEquiv OI keyOrd s ((Expr.whileB b init step).eval OI ρ₁)
      ((Expr.whileB b init step).eval OI ρ₂) := by
  have hb : b.eval OI ρ₁ = b.eval OI ρ₂ := ihb
  simp only [Expr.eval, hb]
  exact (whileEval_congr (R := (fun a b =>
      WellFormedVal OI keyOrd s a ∧ WellFormedVal OI keyOrd s b ∧ SemEquiv OI keyOrd s a b))
    (Expr.eval_while_step_congr hord hcompat step hs hw₁ hw₂ heq ihs) _
    ⟨Expr.eval_wellFormed hord hcompat init hi hw₁, Expr.eval_wellFormed hord hcompat init hi hw₂,
      ihi⟩).2.2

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

private theorem caseList_cases {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {Γ : List (Ty B)} {t : Ty B} {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    {xs₁ xs₂ : List (t.denote S)}
    (hxw₁ : WellFormedVal OI keyOrd (.list t) xs₁)
    (hxw₂ : WellFormedVal OI keyOrd (.list t) xs₂)
    (hx : SemEquiv OI keyOrd (.list t) xs₁ xs₂)
    (P : List (t.denote S) → List (t.denote S) → Prop)
    (hnil : P [] [])
    (hcons : ∀ {a₁ a₂ : t.denote S} {tl₁ tl₂ : List (t.denote S)},
      EnvWellFormed OI keyOrd (.cons a₁ (.cons (t := .list t) tl₁ ρ₁)) →
      EnvWellFormed OI keyOrd (.cons a₂ (.cons (t := .list t) tl₂ ρ₂)) →
      EnvEquiv OI keyOrd (.cons a₁ (.cons (t := .list t) tl₁ ρ₁))
        (.cons a₂ (.cons (t := .list t) tl₂ ρ₂)) →
      P (a₁ :: tl₁) (a₂ :: tl₂)) :
    P xs₁ xs₂ := by
  cases hx with
  | nil => exact hnil
  | cons ha htl =>
    exact hcons
      ⟨hxw₁ _ List.mem_cons_self, fun a hm => hxw₁ a (List.mem_cons_of_mem _ hm), hw₁⟩
      ⟨hxw₂ _ List.mem_cons_self, fun a hm => hxw₂ a (List.mem_cons_of_mem _ hm), hw₂⟩
      ⟨ha, htl, heq⟩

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

private theorem eval_congr_caseList_arm {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t u : Ty B}
    (e : Expr O Γ (.list t)) (n : Expr O Γ u) (c : Expr O (t :: .list t :: Γ) u)
    (he : UsesKeyOrd keyOrd e) {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (ihe : SemEquiv OI keyOrd (.list t) (e.eval OI ρ₁) (e.eval OI ρ₂))
    (ihn : SemEquiv OI keyOrd u (n.eval OI ρ₁) (n.eval OI ρ₂))
    (ihc : ∀ {ρ₁' ρ₂' : Env S (t :: .list t :: Γ)}, EnvWellFormed OI keyOrd ρ₁' →
      EnvWellFormed OI keyOrd ρ₂' → EnvEquiv OI keyOrd ρ₁' ρ₂' →
      SemEquiv OI keyOrd u (c.eval OI ρ₁') (c.eval OI ρ₂')) :
    SemEquiv OI keyOrd u ((Expr.caseList e n c).eval OI ρ₁)
      ((Expr.caseList e n c).eval OI ρ₂) := by
  simp only [Expr.eval]
  exact caseList_cases hw₁ hw₂ heq
    (Expr.eval_wellFormed hord hcompat e he hw₁)
    (Expr.eval_wellFormed hord hcompat e he hw₂) ihe
    (fun l₁ l₂ => SemEquiv OI keyOrd u
      (match l₁ with | [] => n.eval OI ρ₁ | x :: tl => c.eval OI (.cons x (.cons tl ρ₁)))
      (match l₂ with | [] => n.eval OI ρ₂ | x :: tl => c.eval OI (.cons x (.cons tl ρ₂))))
    ihn (fun hw1' hw2' heq' => ihc hw1' hw2' heq')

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
  case caseList e n c ihe ihn ihc =>
    exact eval_congr_caseList_arm hord hcompat e n c hu.1 hw₁ hw₂ heq
      (ihe hu.1 hw₁ hw₂ heq) (ihn hu.2.1 hw₁ hw₂ heq) (ihc hu.2.2)
  case letE a _ iha ihb =>
    exact ihb hu.2 ⟨Expr.eval_wellFormed hord hcompat a hu.1 hw₁, hw₁⟩
      ⟨Expr.eval_wellFormed hord hcompat a hu.1 hw₂, hw₂⟩ ⟨iha hu.1 hw₁ hw₂ heq, heq⟩
  case op o a iha =>
    exact hcompat.respects_equiv o _ _ (Expr.eval_wellFormed hord hcompat a hu hw₁)
      (Expr.eval_wellFormed hord hcompat a hu hw₂) (iha hu hw₁ hw₂ heq)
  case cons _ _ iha ihl => exact .cons (iha hu.1 hw₁ hw₂ heq) (ihl hu.2 hw₁ hw₂ heq)
  case len _ ihl => exact (ihl hu hw₁ hw₂ heq).length_eq
  case take =>
    rename_i ihn ihl; exact eval_congr_take _ _ (ihn hu.1 hw₁ hw₂ heq) (ihl hu.2 hw₁ hw₂ heq)
  case appendL _ _ iha ihb =>
    exact List.rel_append (R := SemEquiv OI keyOrd _) (iha hu.1 hw₁ hw₂ heq) (ihb hu.2 hw₁ hw₂ heq)
  case findB l p ihl ihp =>
    exact eval_congr_findB hord hcompat l p hu.1 hw₁ hw₂ heq (ihl hu.1 hw₁ hw₂ heq) (ihp hu.2)
  case anyB l p ihl ihp =>
    exact eval_congr_anyB hord hcompat l p hu.1 hw₁ hw₂ heq (ihl hu.1 hw₁ hw₂ heq) (ihp hu.2)
  case mapB l f ihl ihf =>
    exact eval_congr_mapB hord hcompat l f hu.1 hw₁ hw₂ heq (ihl hu.1 hw₁ hw₂ heq) (ihf hu.2)
  case foldrB l z f ihl ihz ihf =>
    exact eval_congr_foldrB hord hcompat l z f hu.1 hu.2.1 hu.2.2 hw₁ hw₂ heq
      (ihl hu.1 hw₁ hw₂ heq) (ihz hu.2.1 hw₁ hw₂ heq) (ihf hu.2.2)
  case whileB b init step ihb ihi ihs =>
    exact eval_congr_whileB hord hcompat b init step hu.2.1 hu.2.2 hw₁ hw₂ heq
      (ihb hu.1 hw₁ hw₂ heq) (ihi hu.2.1 hw₁ hw₂ heq) (ihs hu.2.2)
  case mEmpty =>
    obtain ⟨ko, hko⟩ := Option.isSome_iff_exists.1 hu.1; exact ⟨ko, hko, fun _ => rfl⟩
  case mGet eqE ltE m key _ _ ihm ihk =>
    exact eval_congr_mGet hord hcompat eqE ltE m key hw₁ hw₂ hu
      (ihm hu.2.2.2.1 hw₁ hw₂ heq) (ihk hu.2.2.2.2 hw₁ hw₂ heq)
  case mSet eqE ltE m key val _ _ ihm ihk ihv =>
    exact eval_congr_mSet hord hcompat eqE ltE m key val hw₁ hw₂ hu
      (ihm hu.2.2.2.1 hw₁ hw₂ heq) (ihk hu.2.2.2.2.1 hw₁ hw₂ heq) (ihv hu.2.2.2.2.2 hw₁ hw₂ heq)
  all_goals simp [SemEquiv, Expr.eval]

/-! ## 6. Congruence of `Expr.costAt` and `Expr.widthAt` Modulo `EnvEquiv` -/

private theorem eval_match_opt_congr {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t : Ty B} {α : Type} (e : Expr O Γ (.opt t)) (he : UsesKeyOrd keyOrd e)
    {ρ₁ ρ₂ : Env S Γ} (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (fn : Env S Γ → α) (fs : Env S (t :: Γ) → α)
    (hn : fn ρ₁ = fn ρ₂)
    (hs : ∀ {a₁ a₂ : t.denote S},
      EnvWellFormed OI keyOrd (.cons a₁ ρ₁) → EnvWellFormed OI keyOrd (.cons a₂ ρ₂) →
      EnvEquiv OI keyOrd (.cons a₁ ρ₁) (.cons a₂ ρ₂) →
      fs (.cons a₁ ρ₁) = fs (.cons a₂ ρ₂)) :
    (match e.eval OI ρ₁ with | Option.none => fn ρ₁ | Option.some x => fs (.cons x ρ₁)) =
    (match e.eval OI ρ₂ with | Option.none => fn ρ₂ | Option.some x => fs (.cons x ρ₂)) :=
  SemEquiv.caseOpt_cases hw₁ hw₂ heq
    (Expr.eval_wellFormed hord hcompat e he hw₁) (Expr.eval_wellFormed hord hcompat e he hw₂)
    (Expr.eval_congr_envEquiv hord hcompat e he hw₁ hw₂ heq)
    (fun o₁ o₂ =>
      (match o₁ with | Option.none => fn ρ₁ | Option.some x => fs (.cons x ρ₁)) =
      (match o₂ with | Option.none => fn ρ₂ | Option.some x => fs (.cons x ρ₂)))
    hn hs

private theorem eval_match_sum_congr {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t₁ t₂ : Ty B} {α : Type} (e : Expr O Γ (.sum t₁ t₂))
    (he : UsesKeyOrd keyOrd e) {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (fl : Env S (t₁ :: Γ) → α) (fr : Env S (t₂ :: Γ) → α)
    (hl : ∀ {a₁ a₂ : t₁.denote S},
      EnvWellFormed OI keyOrd (.cons a₁ ρ₁) → EnvWellFormed OI keyOrd (.cons a₂ ρ₂) →
      EnvEquiv OI keyOrd (.cons a₁ ρ₁) (.cons a₂ ρ₂) →
      fl (.cons a₁ ρ₁) = fl (.cons a₂ ρ₂))
    (hr : ∀ {b₁ b₂ : t₂.denote S},
      EnvWellFormed OI keyOrd (.cons b₁ ρ₁) → EnvWellFormed OI keyOrd (.cons b₂ ρ₂) →
      EnvEquiv OI keyOrd (.cons b₁ ρ₁) (.cons b₂ ρ₂) →
      fr (.cons b₁ ρ₁) = fr (.cons b₂ ρ₂)) :
    (match e.eval OI ρ₁ with | .inl x => fl (.cons x ρ₁) | .inr y => fr (.cons y ρ₁)) =
    (match e.eval OI ρ₂ with | .inl x => fl (.cons x ρ₂) | .inr y => fr (.cons y ρ₂)) :=
  SemEquiv.caseSum_cases hw₁ hw₂ heq
    (Expr.eval_wellFormed hord hcompat e he hw₁) (Expr.eval_wellFormed hord hcompat e he hw₂)
    (Expr.eval_congr_envEquiv hord hcompat e he hw₁ hw₂ heq)
    (fun x₁ x₂ =>
      (match x₁ with | .inl x => fl (.cons x ρ₁) | .inr y => fr (.cons y ρ₁)) =
      (match x₂ with | .inl x => fl (.cons x ρ₂) | .inr y => fr (.cons y ρ₂)))
    hl hr

private theorem eval_match_list_congr {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t : Ty B} {α : Type} (e : Expr O Γ (.list t)) (he : UsesKeyOrd keyOrd e)
    {ρ₁ ρ₂ : Env S Γ} (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (fn : Env S Γ → α) (fc : Env S (t :: .list t :: Γ) → α)
    (hn : fn ρ₁ = fn ρ₂)
    (hc : ∀ {a₁ a₂ : t.denote S} {tl₁ tl₂ : List (t.denote S)},
      EnvWellFormed OI keyOrd (.cons a₁ (.cons (t := .list t) tl₁ ρ₁)) →
      EnvWellFormed OI keyOrd (.cons a₂ (.cons (t := .list t) tl₂ ρ₂)) →
      EnvEquiv OI keyOrd (.cons a₁ (.cons (t := .list t) tl₁ ρ₁))
        (.cons a₂ (.cons (t := .list t) tl₂ ρ₂)) →
      fc (.cons a₁ (.cons (t := .list t) tl₁ ρ₁)) =
        fc (.cons a₂ (.cons (t := .list t) tl₂ ρ₂))) :
    (match e.eval OI ρ₁ with | [] => fn ρ₁ | x :: tl => fc (.cons x (.cons tl ρ₁))) =
    (match e.eval OI ρ₂ with | [] => fn ρ₂ | x :: tl => fc (.cons x (.cons tl ρ₂))) :=
  caseList_cases hw₁ hw₂ heq
    (Expr.eval_wellFormed hord hcompat e he hw₁) (Expr.eval_wellFormed hord hcompat e he hw₂)
    (Expr.eval_congr_envEquiv hord hcompat e he hw₁ hw₂ heq)
    (fun l₁ l₂ =>
      (match l₁ with | [] => fn ρ₁ | x :: tl => fc (.cons x (.cons tl ρ₁))) =
      (match l₂ with | [] => fn ρ₂ | x :: tl => fc (.cons x (.cons tl ρ₂))))
    hn hc

private theorem costAt_congr_foldrB {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t u : Ty B}
    (l : Expr O Γ (.list t)) (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u)
    (hu : UsesKeyOrd keyOrd (.foldrB l z f)) {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (hlc : l.costAt OI ρ₁ = l.costAt OI ρ₂) (hzc : z.costAt OI ρ₁ = z.costAt OI ρ₂)
    (ihf : ∀ {ρ₁' ρ₂' : Env S (t :: u :: Γ)}, EnvWellFormed OI keyOrd ρ₁' →
      EnvWellFormed OI keyOrd ρ₂' → EnvEquiv OI keyOrd ρ₁' ρ₂' →
      f.costAt OI ρ₁' = f.costAt OI ρ₂') :
    (Expr.foldrB l z f).costAt OI ρ₁ = (Expr.foldrB l z f).costAt OI ρ₂ := by
  have hfc := foldrCostAt_congr (Q := (fun a b =>
      WellFormedVal OI keyOrd u a ∧ WellFormedVal OI keyOrd u b ∧ SemEquiv OI keyOrd u a b))
    (f₁ := fun x a => f.eval OI (.cons x (.cons a ρ₁)))
    (f₂ := fun y b => f.eval OI (.cons y (.cons b ρ₂)))
    (WellFormedVal.forall₂ (Expr.eval_wellFormed hord hcompat l hu.1 hw₁)
      (Expr.eval_wellFormed hord hcompat l hu.1 hw₂)
      (Expr.eval_congr_envEquiv hord hcompat l hu.1 hw₁ hw₂ heq))
    ⟨Expr.eval_wellFormed hord hcompat z hu.2.1 hw₁, Expr.eval_wellFormed hord hcompat z hu.2.1 hw₂,
      Expr.eval_congr_envEquiv hord hcompat z hu.2.1 hw₁ hw₂ heq⟩
    (fun _ _ _ _ => Expr.eval_foldr_step_congr hord hcompat f hu.2.2 hw₁ hw₂ heq
      (Expr.eval_congr_envEquiv hord hcompat f hu.2.2))
    (fun x y a b ⟨hx, hy, hxy⟩ ⟨ha, hb, hab⟩ =>
      ihf (ρ₁' := .cons x (.cons a ρ₁)) (ρ₂' := .cons y (.cons b ρ₂))
        ⟨hx, ha, hw₁⟩ ⟨hy, hb, hw₂⟩ ⟨hxy, hab, heq⟩)
  simp only [Expr.costAt, hlc, hzc, hfc]

private theorem costAt_congr_whileB {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {s : Ty B}
    (b : Expr O Γ .nat) (init : Expr O Γ s) (step : Expr O (s :: Γ) (.opt s))
    (hu : UsesKeyOrd keyOrd (.whileB b init step)) {ρ₁ ρ₂ : Env S Γ}
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (hbc : b.costAt OI ρ₁ = b.costAt OI ρ₂) (hic : init.costAt OI ρ₁ = init.costAt OI ρ₂)
    (ihs : ∀ {ρ₁' ρ₂' : Env S (s :: Γ)}, EnvWellFormed OI keyOrd ρ₁' →
      EnvWellFormed OI keyOrd ρ₂' → EnvEquiv OI keyOrd ρ₁' ρ₂' →
      step.costAt OI ρ₁' = step.costAt OI ρ₂') :
    (Expr.whileB b init step).costAt OI ρ₁ = (Expr.whileB b init step).costAt OI ρ₂ := by
  have hb : b.eval OI ρ₁ = b.eval OI ρ₂ :=
    Expr.eval_congr_envEquiv hord hcompat b hu.1 hw₁ hw₂ heq
  have hwc := whileCostAt_congr (R := (fun a b =>
      WellFormedVal OI keyOrd s a ∧ WellFormedVal OI keyOrd s b ∧ SemEquiv OI keyOrd s a b))
    (Expr.eval_while_step_congr hord hcompat step hu.2.2 hw₁ hw₂ heq
      (Expr.eval_congr_envEquiv hord hcompat step hu.2.2))
    (fun a₁ a₂ ⟨ha₁, ha₂, hab⟩ => ihs (ρ₁' := .cons a₁ ρ₁) (ρ₂' := .cons a₂ ρ₂)
      ⟨ha₁, hw₁⟩ ⟨ha₂, hw₂⟩ ⟨hab, heq⟩)
    (b.eval OI ρ₂)
    ⟨Expr.eval_wellFormed hord hcompat init hu.2.1 hw₁,
      Expr.eval_wellFormed hord hcompat init hu.2.1 hw₂,
      Expr.eval_congr_envEquiv hord hcompat init hu.2.1 hw₁ hw₂ heq⟩
  simp only [Expr.costAt, hbc, hic, hb, hwc]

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
  | pair _ _ iha ihb | cons _ _ iha ihb =>
    intro hu _ _ hw₁ hw₂ heq; simp only [Expr.costAt, iha hu.1 hw₁ hw₂ heq, ihb hu.2 hw₁ hw₂ heq]
  | take n l ihn ihl =>
    intro hu _ _ hw₁ hw₂ heq
    have hn : n.eval OI _ = n.eval OI _ := Expr.eval_congr_envEquiv hord hcompat n hu.1 hw₁ hw₂ heq
    have hl := (Expr.eval_congr_envEquiv hord hcompat l hu.2 hw₁ hw₂ heq).length_eq
    simp only [Expr.costAt, ihn hu.1 hw₁ hw₂ heq, ihl hu.2 hw₁ hw₂ heq, hn, hl]
  | appendL a _ iha ihb =>
    intro hu _ _ hw₁ hw₂ heq
    have ha := (Expr.eval_congr_envEquiv hord hcompat a hu.1 hw₁ hw₂ heq).length_eq
    simp only [Expr.costAt, iha hu.1 hw₁ hw₂ heq, ihb hu.2 hw₁ hw₂ heq, ha]
  | mGet _ _ _ _ _ _ ihm ihk =>
    intro hu _ _ hw₁ hw₂ heq
    simp only [Expr.costAt, ihm hu.2.2.2.1 hw₁ hw₂ heq, ihk hu.2.2.2.2 hw₁ hw₂ heq]
  | findB l p ihl ihp | anyB l p ihl ihp =>
    intro hu ρ₁ ρ₂ hw₁ hw₂ heq
    have hl := WellFormedVal.forall₂ (Expr.eval_wellFormed hord hcompat l hu.1 hw₁)
      (Expr.eval_wellFormed hord hcompat l hu.1 hw₂)
      (Expr.eval_congr_envEquiv hord hcompat l hu.1 hw₁ hw₂ heq)
    have hfc := findCostAt_congr hl
      (fun x y ⟨hx, hy, hxy⟩ => Expr.eval_congr_envEquiv hord hcompat p hu.2
        (ρ₁ := .cons x ρ₁) (ρ₂ := .cons y ρ₂) ⟨hx, hw₁⟩ ⟨hy, hw₂⟩ ⟨hxy, heq⟩)
      (fun x y ⟨hx, hy, hxy⟩ => ihp hu.2 (ρ₁ := .cons x ρ₁) (ρ₂ := .cons y ρ₂)
        ⟨hx, hw₁⟩ ⟨hy, hw₂⟩ ⟨hxy, heq⟩)
    simp only [Expr.costAt, ihl hu.1 hw₁ hw₂ heq, hfc]
  | mapB l _ ihl ihf =>
    intro hu ρ₁ ρ₂ hw₁ hw₂ heq
    have hl := WellFormedVal.forall₂ (Expr.eval_wellFormed hord hcompat l hu.1 hw₁)
      (Expr.eval_wellFormed hord hcompat l hu.1 hw₂)
      (Expr.eval_congr_envEquiv hord hcompat l hu.1 hw₁ hw₂ heq)
    have hmc := mapCostAt_congr hl
      (fun x y ⟨hx, hy, hxy⟩ => ihf hu.2 (ρ₁ := .cons x ρ₁) (ρ₂ := .cons y ρ₂)
        ⟨hx, hw₁⟩ ⟨hy, hw₂⟩ ⟨hxy, heq⟩)
    simp only [Expr.costAt, ihl hu.1 hw₁ hw₂ heq, hmc]
  | foldrB l z f ihl ihz ihf =>
    intro hu _ _ hw₁ hw₂ heq
    exact costAt_congr_foldrB hord hcompat l z f hu hw₁ hw₂ heq
      (ihl hu.1 hw₁ hw₂ heq) (ihz hu.2.1 hw₁ hw₂ heq) (ihf hu.2.2)
  | whileB b init step ihb ihi ihs =>
    intro hu _ _ hw₁ hw₂ heq
    exact costAt_congr_whileB hord hcompat b init step hu hw₁ hw₂ heq
      (ihb hu.1 hw₁ hw₂ heq) (ihi hu.2.1 hw₁ hw₂ heq) (ihs hu.2.2)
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
    intro hu _ _ hw₁ hw₂ heq; simp only [Expr.costAt, ihe hu.1 hw₁ hw₂ heq]
    exact congrArg (e.costAt OI _ + · + 1) <|
      eval_match_opt_congr hord hcompat e hu.1 hw₁ hw₂ heq (n.costAt OI) (s.costAt OI)
        (ihn hu.2.1 hw₁ hw₂ heq) (fun hw1 hw2 heq' => ihs hu.2.2 hw1 hw2 heq')
  | caseSum e l r ihe ihl ihr =>
    intro hu _ _ hw₁ hw₂ heq; simp only [Expr.costAt, ihe hu.1 hw₁ hw₂ heq]
    exact congrArg (e.costAt OI _ + · + 1) <|
      eval_match_sum_congr hord hcompat e hu.1 hw₁ hw₂ heq (l.costAt OI) (r.costAt OI)
        (fun hw1 hw2 heq' => ihl hu.2.1 hw1 hw2 heq') (fun hw1 hw2 heq' => ihr hu.2.2 hw1 hw2 heq')
  | caseList e n c ihe ihn ihc =>
    intro hu _ _ hw₁ hw₂ heq; simp only [Expr.costAt, ihe hu.1 hw₁ hw₂ heq]
    exact congrArg (e.costAt OI _ + · + 1) <|
      eval_match_list_congr hord hcompat e hu.1 hw₁ hw₂ heq (n.costAt OI) (c.costAt OI)
        (ihn hu.2.1 hw₁ hw₂ heq) (fun hw1 hw2 heq' => ihc hu.2.2 hw1 hw2 heq')

private theorem widthAt_congr_foldrB {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t u : Ty B}
    (l : Expr O Γ (.list t)) (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u)
    (hu : UsesKeyOrd keyOrd (.foldrB l z f)) (W : ℕ) {ρ₁ ρ₂ : Env S Γ}
    (h₁ : EnvWellFormed OI keyOrd ρ₁) (h₂ : EnvWellFormed OI keyOrd ρ₂)
    (h : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (hlw : l.widthAt OI W ρ₁ = l.widthAt OI W ρ₂) (hzw : z.widthAt OI W ρ₁ = z.widthAt OI W ρ₂)
    (ihf : ∀ (W' : ℕ) {ρ₁' ρ₂' : Env S (t :: u :: Γ)}, EnvWellFormed OI keyOrd ρ₁' →
      EnvWellFormed OI keyOrd ρ₂' → EnvEquiv OI keyOrd ρ₁' ρ₂' →
      f.widthAt OI W' ρ₁' = f.widthAt OI W' ρ₂') :
    (Expr.foldrB l z f).widthAt OI W ρ₁ = (Expr.foldrB l z f).widthAt OI W ρ₂ := by
  simp only [Expr.widthAt, hlw, hzw]
  exact foldrWidthAt_congr (Q := (fun a b =>
      WellFormedVal OI keyOrd u a ∧ WellFormedVal OI keyOrd u b ∧ SemEquiv OI keyOrd u a b)) _
    (WellFormedVal.forall₂ (Expr.eval_wellFormed hord hcompat l hu.1 h₁)
      (Expr.eval_wellFormed hord hcompat l hu.1 h₂)
      (Expr.eval_congr_envEquiv hord hcompat l hu.1 h₁ h₂ h))
    ⟨Expr.eval_wellFormed hord hcompat z hu.2.1 h₁, Expr.eval_wellFormed hord hcompat z hu.2.1 h₂,
      Expr.eval_congr_envEquiv hord hcompat z hu.2.1 h₁ h₂ h⟩
    (fun _ _ _ _ => Expr.eval_foldr_step_congr hord hcompat f hu.2.2 h₁ h₂ h
      (Expr.eval_congr_envEquiv hord hcompat f hu.2.2))
    (fun W' x y a b ⟨hx, hy, hxy⟩ ⟨ha, hb, hab⟩ =>
      ihf W' (ρ₁' := .cons x (.cons a ρ₁)) (ρ₂' := .cons y (.cons b ρ₂))
        ⟨hx, ha, h₁⟩ ⟨hy, hb, h₂⟩ ⟨hxy, hab, h⟩)

private theorem widthAt_congr_whileB {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {s : Ty B}
    (b : Expr O Γ .nat) (init : Expr O Γ s) (step : Expr O (s :: Γ) (.opt s))
    (hu : UsesKeyOrd keyOrd (.whileB b init step)) (W : ℕ) {ρ₁ ρ₂ : Env S Γ}
    (h₁ : EnvWellFormed OI keyOrd ρ₁) (h₂ : EnvWellFormed OI keyOrd ρ₂)
    (h : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (hbw : b.widthAt OI W ρ₁ = b.widthAt OI W ρ₂)
    (hiw : init.widthAt OI W ρ₁ = init.widthAt OI W ρ₂)
    (ihs : ∀ (W' : ℕ) {ρ₁' ρ₂' : Env S (s :: Γ)}, EnvWellFormed OI keyOrd ρ₁' →
      EnvWellFormed OI keyOrd ρ₂' → EnvEquiv OI keyOrd ρ₁' ρ₂' →
      step.widthAt OI W' ρ₁' = step.widthAt OI W' ρ₂') :
    (Expr.whileB b init step).widthAt OI W ρ₁ = (Expr.whileB b init step).widthAt OI W ρ₂ := by
  have hb : b.eval OI ρ₁ = b.eval OI ρ₂ := Expr.eval_congr_envEquiv hord hcompat b hu.1 h₁ h₂ h
  simp only [Expr.widthAt, hbw, hiw, hb]
  exact whileWidthAt_congr
    (Expr.eval_while_step_congr hord hcompat step hu.2.2 h₁ h₂ h
      (Expr.eval_congr_envEquiv hord hcompat step hu.2.2))
    (fun W' a₁ a₂ ⟨ha₁, ha₂, hab⟩ => ihs W' (ρ₁' := .cons a₁ ρ₁) (ρ₂' := .cons a₂ ρ₂)
      ⟨ha₁, h₁⟩ ⟨ha₂, h₂⟩ ⟨hab, h⟩)
    (b.eval OI ρ₂) _
    ⟨Expr.eval_wellFormed hord hcompat init hu.2.1 h₁,
      Expr.eval_wellFormed hord hcompat init hu.2.1 h₂,
      Expr.eval_congr_envEquiv hord hcompat init hu.2.1 h₁ h₂ h⟩

/-- Admissible expressions have identical `Expr.widthAt` on `EnvEquiv` well-formed environments. -/
theorem Expr.widthAt_congr_envEquiv {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t : Ty B} (e : Expr O Γ t) (hu : UsesKeyOrd keyOrd e) (W : ℕ)
    {ρ₁ ρ₂ : Env S Γ} (h₁ : EnvWellFormed OI keyOrd ρ₁) (h₂ : EnvWellFormed OI keyOrd ρ₂)
    (h : EnvEquiv OI keyOrd ρ₁ ρ₂) : e.widthAt OI W ρ₁ = e.widthAt OI W ρ₂ := by
  induction e generalizing W with
  | var _ | unit | bool _ | nat _ | none | nil | mEmpty => rfl
  | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | op _ _ iha | len _ iha =>
    simp only [Expr.widthAt, iha hu W h₁ h₂ h]
  | mulK _ a iha =>
    have ha : a.eval OI ρ₁ = a.eval OI ρ₂ := Expr.eval_congr_envEquiv hord hcompat a hu h₁ h₂ h
    simp only [Expr.widthAt, iha hu W h₁ h₂ h, ha]
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | take _ _ iha ihb =>
    simp only [Expr.widthAt, iha hu.1 W h₁ h₂ h, ihb hu.2 W h₁ h₂ h]
  | add a b iha ihb =>
    have ha : a.eval OI ρ₁ = a.eval OI ρ₂ := Expr.eval_congr_envEquiv hord hcompat a hu.1 h₁ h₂ h
    have hb : b.eval OI ρ₁ = b.eval OI ρ₂ := Expr.eval_congr_envEquiv hord hcompat b hu.2 h₁ h₂ h
    simp only [Expr.widthAt, iha hu.1 W h₁ h₂ h, ihb hu.2 W h₁ h₂ h, ha, hb]
  | cons _ l ihx ihl =>
    have hl := (Expr.eval_congr_envEquiv hord hcompat l hu.2 h₁ h₂ h).length_eq
    simp only [Expr.widthAt, ihx hu.1 W h₁ h₂ h, ihl hu.2 W h₁ h₂ h, hl]
  | appendL a b iha ihb =>
    have ha := (Expr.eval_congr_envEquiv hord hcompat a hu.1 h₁ h₂ h).length_eq
    have hb := (Expr.eval_congr_envEquiv hord hcompat b hu.2 h₁ h₂ h).length_eq
    simp only [Expr.widthAt, iha hu.1 W h₁ h₂ h, ihb hu.2 W h₁ h₂ h, ha, hb]
  | mGet _ _ _ _ _ _ ihm ihk =>
    simp only [Expr.widthAt, ihm hu.2.2.2.1 W h₁ h₂ h, ihk hu.2.2.2.2 W h₁ h₂ h]
  | mSet _ _ _ _ _ _ _ ihm ihk ihv =>
    simp only [Expr.widthAt, ihm hu.2.2.2.1 W h₁ h₂ h, ihk hu.2.2.2.2.1 W h₁ h₂ h,
      ihv hu.2.2.2.2.2 W h₁ h₂ h]
  | letE a _ iha ihb =>
    simp only [Expr.widthAt, iha hu.1 W h₁ h₂ h]
    exact ihb hu.2 _ ⟨Expr.eval_wellFormed hord hcompat a hu.1 h₁, h₁⟩
      ⟨Expr.eval_wellFormed hord hcompat a hu.1 h₂, h₂⟩
      ⟨Expr.eval_congr_envEquiv hord hcompat a hu.1 h₁ h₂ h, h⟩
  | ite c _ _ ihc iha ihb =>
    have hc : c.eval OI ρ₁ = c.eval OI ρ₂ := Expr.eval_congr_envEquiv hord hcompat c hu.1 h₁ h₂ h
    simp only [Expr.widthAt, ihc hu.1 W h₁ h₂ h, hc]
    split <;> [rw [iha hu.2.1 W h₁ h₂ h]; rw [ihb hu.2.2 W h₁ h₂ h]]
  | caseOpt e n s ihe ihn ihs =>
    simp only [Expr.widthAt, ihe hu.1 W h₁ h₂ h]
    exact eval_match_opt_congr hord hcompat e hu.1 h₁ h₂ h (n.widthAt OI _) (s.widthAt OI _)
      (ihn hu.2.1 _ h₁ h₂ h) (fun hw1 hw2 heq => ihs hu.2.2 _ hw1 hw2 heq)
  | caseSum e l r ihe ihl ihr =>
    simp only [Expr.widthAt, ihe hu.1 W h₁ h₂ h]
    exact eval_match_sum_congr hord hcompat e hu.1 h₁ h₂ h (l.widthAt OI _) (r.widthAt OI _)
      (fun hw1 hw2 heq => ihl hu.2.1 _ hw1 hw2 heq) (fun hw1 hw2 heq => ihr hu.2.2 _ hw1 hw2 heq)
  | caseList e n c ihe ihn ihc =>
    simp only [Expr.widthAt, ihe hu.1 W h₁ h₂ h]
    exact eval_match_list_congr hord hcompat e hu.1 h₁ h₂ h (n.widthAt OI _) (c.widthAt OI _)
      (ihn hu.2.1 _ h₁ h₂ h) (fun hw1 hw2 heq => ihc hu.2.2 _ hw1 hw2 heq)
  | findB l p ihl ihp | anyB l p ihl ihp =>
    have hl := WellFormedVal.forall₂ (Expr.eval_wellFormed hord hcompat l hu.1 h₁)
      (Expr.eval_wellFormed hord hcompat l hu.1 h₂)
      (Expr.eval_congr_envEquiv hord hcompat l hu.1 h₁ h₂ h)
    simp only [Expr.widthAt, ihl hu.1 W h₁ h₂ h]
    exact findWidthAt_congr _ hl
      (fun x y ⟨hx, hy, hxy⟩ => Expr.eval_congr_envEquiv hord hcompat p hu.2
        (ρ₁ := .cons x ρ₁) (ρ₂ := .cons y ρ₂) ⟨hx, h₁⟩ ⟨hy, h₂⟩ ⟨hxy, h⟩)
      (fun x y ⟨hx, hy, hxy⟩ => ihp hu.2 _ (ρ₁ := .cons x ρ₁) (ρ₂ := .cons y ρ₂)
        ⟨hx, h₁⟩ ⟨hy, h₂⟩ ⟨hxy, h⟩)
  | mapB l _ ihl ihf =>
    have hl := WellFormedVal.forall₂ (Expr.eval_wellFormed hord hcompat l hu.1 h₁)
      (Expr.eval_wellFormed hord hcompat l hu.1 h₂)
      (Expr.eval_congr_envEquiv hord hcompat l hu.1 h₁ h₂ h)
    simp only [Expr.widthAt, ihl hu.1 W h₁ h₂ h]
    exact mapWidthAt_congr _ hl
      (fun x y ⟨hx, hy, hxy⟩ => ihf hu.2 _ (ρ₁ := .cons x ρ₁) (ρ₂ := .cons y ρ₂)
        ⟨hx, h₁⟩ ⟨hy, h₂⟩ ⟨hxy, h⟩)
  | foldrB l z f ihl ihz ihf =>
    exact widthAt_congr_foldrB hord hcompat l z f hu W h₁ h₂ h
      (ihl hu.1 W h₁ h₂ h) (ihz hu.2.1 W h₁ h₂ h) (ihf hu.2.2)
  | whileB b init step ihb ihi ihs =>
    exact widthAt_congr_whileB hord hcompat b init step hu W h₁ h₂ h
      (ihb hu.1 W h₁ h₂ h) (ihi hu.2.1 W h₁ h₂ h) (ihs hu.2.2)

end Cslib.Computability.CostedIR
