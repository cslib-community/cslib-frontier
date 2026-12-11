/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.CostedIR.SemEquiv

/-!
# Tests of `CostedIR.SemEquiv` through its public interface

This file is a `module` client with ordinary imports (`-- upstream: local-only (tests)`): it has
zero public declarations and checks the machine-free semantic equivalence layer over an opaque base
sort (`TestBase.tag`), a non-empty operation signature (`testOpSig`) with real key comparators and
a map-length reader (`TestOp.mapCount`), and differently ordered association lists representing the
same finite map:

1. `LawfulMapEqFamily` and non-vacuous `OpsMapCompatible` (plus `OpsMapCompatible.of_mapFree` on a
   map-free signature over the opaque base sort);
2. `WellFormedVal`, `SemEquiv`, `EnvEquiv`, `UsesKeyOrd` admissibility boundaries (rejecting
   unregistered comparators and nested map value types), and a sharpness witness showing
   `WellFormedVal` is required for `OpsMapCompatible.respects_equiv` / `Expr.eval_congr_envEquiv`;
3. concrete `rfl`/`decide` evaluations of `Expr.eval`, `Expr.costAt`, and `Expr.widthAt` agreeing on
   reordered maps while distinguishing branch costs and concrete output association lists;
4. `Expr.eval_wellFormed`, `Expr.eval_congr_envEquiv`, `Expr.costAt_congr_envEquiv`, and
   `Expr.widthAt_congr_envEquiv` applied to composite `.mGet`/`.mSet`/`.caseOpt`/`.ite`/`.op`,
   unclamped `.mapB`, `.caseList`, and `.whileB` expressions over the reordered maps.
-/

open Cslib Cslib.Computability.CostedIR

set_option linter.privateModule false

/-! ## 1. Opaque Base Sort, Non-Empty Operation Signature, and Compatibility -/

private inductive TestBase : Type
  | tag
  deriving DecidableEq, Repr

private structure TagKey : Type where
  id : ℕ
  deriving DecidableEq, Repr

private abbrev testSort : SortInterp TestBase where
  den | .tag => TagKey
  words | .tag, k => RAM.bitLength k.id

private inductive TestOp : Type
  | tagEq
  | tagLt
  | mapCount
  deriving DecidableEq

private def testOpSig : OpSig TestBase where
  Op := TestOp
  dom
    | .tagEq | .tagLt => .prod (.base .tag) (.base .tag)
    | .mapCount => .map 4 (.base .tag) .nat
  cod
    | .tagEq | .tagLt => .bool
    | .mapCount => .nat
  cost
    | .tagEq | .tagLt => 2
    | .mapCount => 1

private def testInterp : OpsInterp testSort testOpSig where
  eval
    | .tagEq, p => decide (p.1.id = p.2.id)
    | .tagLt, p => decide (p.1.id < p.2.id)
    | .mapCount, m => m.length

private def tagKeyOrd : MapKeyOrd testOpSig (.base .tag) where
  eqE := .op (O := testOpSig) TestOp.tagEq (.pair .v0 .v1)
  ltE := .op (O := testOpSig) TestOp.tagLt (.pair .v0 .v1)

private def testKeyOrd : (k : Ty TestBase) → Option (MapKeyOrd testOpSig k)
  | .base .tag => some tagKeyOrd
  | .nat => some (MapKeyOrd.nat testOpSig)
  | _ => none

private theorem tagKeyOrd_eval (a b : TagKey) :
    tagKeyOrd.eqE.eval testInterp (.cons a (.cons b .nil)) = decide (a.id = b.id) := rfl

private theorem tagKeyOrd_lawfulEq :
    LawfulMapEq testInterp tagKeyOrd.eqE where
  eq_refl x := by rw [tagKeyOrd_eval]; simp
  eq_symm x y := by
    rw [tagKeyOrd_eval, tagKeyOrd_eval]
    exact Bool.eq_iff_iff.mpr (by simp [eq_comm])
  eq_trans x y z hxy hyz := by
    rw [tagKeyOrd_eval] at hxy hyz ⊢
    simp only [decide_eq_true_eq] at hxy hyz ⊢
    exact hxy.trans hyz

private theorem test_ord_lawful : LawfulMapEqFamily testInterp testKeyOrd := by
  intro k ko hko
  cases k with
  | base b =>
    cases b
    simp only [testKeyOrd, Option.some.injEq] at hko
    subst ko
    exact tagKeyOrd_lawfulEq
  | nat =>
    simp only [testKeyOrd, Option.some.injEq] at hko
    subst ko
    exact (LawfulMapOrd.nat testInterp).toLawfulMapEq
  | unit | bool | opt _ | prod _ _ | sum _ _ | list _ | map _ _ _ =>
    simp [testKeyOrd] at hko

private theorem test_compat : OpsMapCompatible testInterp testKeyOrd where
  wellFormed_cod o _ _ := by
    cases o <;> trivial
  respects_equiv o x y hx hy h := by
    cases o with
    | tagEq | tagLt =>
      obtain rfl : x = y := Prod.ext h.1 h.2
      exact rfl
    | mapCount =>
      obtain ⟨ko₁, hko₁, hx'⟩ := hx
      obtain ⟨ko₂, hko₂, hy'⟩ := hy
      obtain ⟨ko, hko, hme⟩ := h
      simp only [testKeyOrd, Option.some.injEq] at hko₁ hko₂ hko
      subst ko₁; subst ko₂; subst ko
      exact hme.length_eq tagKeyOrd_lawfulEq hx'.2 hy'.2

/-- Automatic `OpsMapCompatible` for a map-free operation signature over the opaque base sort. -/
example :
    let O_mf : OpSig TestBase :=
      { Op := Unit
        dom := fun _ => .prod (.base .tag) (.base .tag)
        cod := fun _ => .bool
        cost := fun _ => 2 }
    let OI_mf : OpsInterp testSort O_mf :=
      { eval := fun _ p => decide (p.1.id = p.2.id) }
    OpsMapCompatible OI_mf (fun _ => none) := by
  intro O_mf OI_mf
  exact OpsMapCompatible.of_mapFree OI_mf (fun _ => none) fun _ => ⟨rfl, rfl⟩

/-! ## 2. Reordered Maps, Equivalence Laws, Admissibility, and Sharpness -/

private def m₁ : List (TagKey × ℕ) := [(⟨1⟩, 10), (⟨2⟩, 20)]
private def m₂ : List (TagKey × ℕ) := [(⟨2⟩, 20), (⟨1⟩, 10)]

private theorem m₁_wellFormed :
    WellFormedVal testInterp testKeyOrd (.map 4 (.base .tag) .nat) m₁ :=
  ⟨tagKeyOrd, rfl, by decide, List.pairwise_pair.2 rfl⟩

private theorem m₂_wellFormed :
    WellFormedVal testInterp testKeyOrd (.map 4 (.base .tag) .nat) m₂ :=
  ⟨tagKeyOrd, rfl, by decide, List.pairwise_pair.2 rfl⟩

private theorem m₁_m₂_semEquiv :
    SemEquiv testInterp testKeyOrd (.map 4 (.base .tag) .nat) m₁ m₂ := by
  refine ⟨tagKeyOrd, rfl, fun x => ?_⟩
  dsimp only [m₁, m₂]
  rw [mapLookup_cons, mapLookup_cons, mapLookup_cons, mapLookup_cons,
    tagKeyOrd_eval, tagKeyOrd_eval]
  change (if decide (1 = x.id) then some 10 else if decide (2 = x.id) then some 20 else none) =
    (if decide (2 = x.id) then some 20 else if decide (1 = x.id) then some 10 else none)
  by_cases hx1 : 1 = x.id <;> by_cases hx2 : 2 = x.id <;> simp [hx1, hx2]; omega

/-- Well-formedness and `SemEquiv` lifting over composite reordered maps, plus `UsesKeyOrd`
boundaries rejecting unregistered comparators and nested map value types. -/
example :
    let tPair : Ty TestBase :=
      .prod (.list (.map 4 (.base .tag) .nat)) (.opt (.sum (.base .tag) .nat))
    let p₁ : tPair.denote testSort := ([m₁], some (.inl ⟨7⟩))
    let p₂ : tPair.denote testSort := ([m₂], some (.inl ⟨7⟩))
    m₁ ≠ m₂ ∧ WellFormedVal testInterp testKeyOrd tPair p₁ ∧
      WellFormedVal testInterp testKeyOrd tPair p₂ ∧
      SemEquiv testInterp testKeyOrd tPair p₁ p₂ ∧
      ¬ UsesKeyOrd testKeyOrd
        (.mGet (Γ := [.base TestBase.tag, .map 4 (.base TestBase.tag) .nat]) (.bool true)
          tagKeyOrd.ltE .v1 .v0) ∧
      ¬ UsesKeyOrd testKeyOrd
        (.mEmpty (O := testOpSig) (Γ := []) (cap := 2) (k := .base .tag)
          (v := .map 4 (.base .tag) .nat)) := by
  intro tPair p₁ p₂
  have hp₁ : WellFormedVal testInterp testKeyOrd tPair p₁ :=
    ⟨fun a ha => by rw [List.mem_singleton.1 ha]; exact m₁_wellFormed,
      WellFormedVal.of_mapFree (t := .opt (.sum (.base TestBase.tag) .nat)) rfl _⟩
  have hp₂ : WellFormedVal testInterp testKeyOrd tPair p₂ :=
    ⟨fun a ha => by rw [List.mem_singleton.1 ha]; exact m₂_wellFormed,
      WellFormedVal.of_mapFree (t := .opt (.sum (.base TestBase.tag) .nat)) rfl _⟩
  have heq : SemEquiv testInterp testKeyOrd tPair p₁ p₂ :=
    ⟨.cons m₁_m₂_semEquiv .nil,
      Or.inr ⟨.inl ⟨7⟩, .inl ⟨7⟩, rfl, rfl, Or.inl ⟨⟨7⟩, ⟨7⟩, rfl, rfl, rfl⟩⟩⟩
  have hBadCmp : ¬ UsesKeyOrd testKeyOrd
      (.mGet (Γ := [.base TestBase.tag, .map 4 (.base TestBase.tag) .nat]) (.bool true)
        tagKeyOrd.ltE .v1 .v0) := by
    rintro ⟨⟨ko, hko, hke, _⟩, _⟩
    simp only [testKeyOrd, Option.some.injEq] at hko
    subst ko
    simp [tagKeyOrd] at hke
  have hNested : ¬ UsesKeyOrd testKeyOrd
      (.mEmpty (O := testOpSig) (Γ := []) (cap := 2) (k := .base .tag)
        (v := .map 4 (.base .tag) .nat)) := by
    intro ⟨_, _, h⟩
    cases h
  exact ⟨by decide, hp₁, hp₂, heq, hBadCmp, hNested⟩

/-- Sharpness witness: `[(⟨1⟩, 10), (⟨1⟩, 11)]` and `[(⟨1⟩, 10)]` are `SemEquiv`, the first fails
`WellFormedVal`, and `TestOp.mapCount` distinguishes them (`2 ≠ 1`), so the well-formedness
hypotheses of `OpsMapCompatible.respects_equiv` and `Expr.eval_congr_envEquiv` cannot be dropped. -/
example :
    let mBad : List (TagKey × ℕ) := [(⟨1⟩, 10), (⟨1⟩, 11)]
    let mGood : List (TagKey × ℕ) := [(⟨1⟩, 10)]
    let eCount : Expr testOpSig [.map 4 (.base .tag) .nat] .nat :=
      .op (O := testOpSig) TestOp.mapCount .v0
    SemEquiv testInterp testKeyOrd (.map 4 (.base .tag) .nat) mBad mGood ∧
      ¬ WellFormedVal testInterp testKeyOrd (.map 4 (.base .tag) .nat) mBad ∧
      WellFormedVal testInterp testKeyOrd (.map 4 (.base .tag) .nat) mGood ∧
      eCount.eval testInterp (.cons mBad .nil) = 2 ∧
      eCount.eval testInterp (.cons mGood .nil) = 1 := by
  intro mBad mGood eCount
  have hEquiv : SemEquiv testInterp testKeyOrd (.map 4 (.base .tag) .nat) mBad mGood := by
    refine ⟨tagKeyOrd, rfl, fun x => ?_⟩
    dsimp only [mBad, mGood]
    rw [mapLookup_cons, mapLookup_cons, mapLookup_cons, tagKeyOrd_eval]
    change (if decide (1 = x.id) then some 10 else
        if decide (1 = x.id) then some 11 else none) =
      (if decide (1 = x.id) then some 10 else none)
    cases decide (1 = x.id) <;> rfl
  have hNotWF : ¬ WellFormedVal testInterp testKeyOrd (.map 4 (.base .tag) .nat) mBad := by
    rintro ⟨ko, hko, _, hpw⟩
    simp only [testKeyOrd, Option.some.injEq] at hko
    subst ko
    dsimp only [mBad] at hpw
    have hHead := (List.pairwise_cons.1 hpw).1 (⟨1⟩, 11) List.mem_cons_self
    rw [tagKeyOrd_eval] at hHead
    cases hHead
  have hWF : WellFormedVal testInterp testKeyOrd (.map 4 (.base .tag) .nat) mGood :=
    ⟨tagKeyOrd, rfl, by decide, List.pairwise_cons.2 ⟨fun _ h => (by cases h), .nil⟩⟩
  exact ⟨hEquiv, hNotWF, hWF, rfl, rfl⟩

/-! ## 3. Concrete Evaluations and Congruence on Composite Expressions -/

private def eMap :
    Expr testOpSig [.base .tag, .map 4 (.base .tag) .nat] (.map 4 (.base .tag) .nat) :=
  .mSet tagKeyOrd.eqE tagKeyOrd.ltE .v1 .v0
    (.add (.op (O := testOpSig) TestOp.mapCount .v1) (.nat 100))

private def eObs : Expr testOpSig [.base .tag, .map 4 (.base .tag) .nat] .nat :=
  .caseOpt (.mGet tagKeyOrd.eqE tagKeyOrd.ltE .v1 .v0)
    (.op (O := testOpSig) TestOp.mapCount (.mSet tagKeyOrd.eqE tagKeyOrd.ltE .v1 .v0 (.nat 99)))
    (.ite (.eqN .v0 (.nat 10))
      (.add .v0 (.nat 1))
      (.mulK 2 (.op (O := testOpSig) TestOp.mapCount (.var (.succ (.succ .zero))))))

private theorem eMap_usesKeyOrd : UsesKeyOrd testKeyOrd eMap := by
  dsimp only [eMap, UsesKeyOrd]
  exact ⟨⟨tagKeyOrd, rfl, rfl, rfl⟩, rfl, rfl, trivial, trivial, ⟨trivial, trivial⟩⟩

private theorem eObs_usesKeyOrd : UsesKeyOrd testKeyOrd eObs := by
  dsimp only [eObs, UsesKeyOrd]
  exact ⟨⟨⟨tagKeyOrd, rfl, rfl, rfl⟩, rfl, rfl, trivial, trivial⟩,
    ⟨⟨tagKeyOrd, rfl, rfl, rfl⟩, rfl, rfl, trivial, trivial, trivial⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩⟩

/-- Concrete `eval` and `costAt` agree on `m₁` vs `m₂` across hit (`⟨1⟩`, `⟨2⟩`) and miss (`⟨3⟩`)
branches while distinguishing branch costs and yielding distinct well-formed association lists. -/
example :
    let ρ₁ : Env testSort [.base .tag, .map 4 (.base .tag) .nat] := .cons ⟨3⟩ (.cons m₁ .nil)
    let r₁ := eMap.eval testInterp ρ₁
    let r₂ := eMap.eval testInterp (.cons ⟨3⟩ (.cons m₂ .nil))
    r₁ = [(⟨3⟩, 102), (⟨1⟩, 10), (⟨2⟩, 20)] ∧
      r₂ = [(⟨3⟩, 102), (⟨2⟩, 20), (⟨1⟩, 10)] ∧ (r₁ : List (TagKey × ℕ)) ≠ r₂ ∧
      WellFormedVal testInterp testKeyOrd (.map 4 (.base .tag) .nat) r₁ ∧
      eObs.eval testInterp (.cons ⟨1⟩ (.cons m₁ .nil)) = 11 ∧
      eObs.eval testInterp (.cons ⟨1⟩ (.cons m₂ .nil)) = 11 ∧
      eObs.eval testInterp (.cons ⟨2⟩ (.cons m₁ .nil)) = 4 ∧
      eObs.eval testInterp (.cons ⟨2⟩ (.cons m₂ .nil)) = 4 ∧
      eObs.eval testInterp (.cons ⟨3⟩ (.cons m₁ .nil)) = 3 ∧
      eObs.eval testInterp (.cons ⟨3⟩ (.cons m₂ .nil)) = 3 ∧
      eObs.costAt testInterp (.cons ⟨1⟩ (.cons m₁ .nil)) =
        eObs.costAt testInterp (.cons ⟨1⟩ (.cons m₂ .nil)) ∧
      eObs.costAt testInterp (.cons ⟨2⟩ (.cons m₁ .nil)) =
        eObs.costAt testInterp (.cons ⟨2⟩ (.cons m₂ .nil)) ∧
      eObs.costAt testInterp (.cons ⟨3⟩ (.cons m₁ .nil)) =
        eObs.costAt testInterp (.cons ⟨3⟩ (.cons m₂ .nil)) ∧
      eObs.costAt testInterp (.cons ⟨1⟩ (.cons m₁ .nil)) ≠
        eObs.costAt testInterp (.cons ⟨2⟩ (.cons m₁ .nil)) ∧
      eObs.costAt testInterp (.cons ⟨1⟩ (.cons m₁ .nil)) ≠
        eObs.costAt testInterp (.cons ⟨3⟩ (.cons m₁ .nil)) := by
  intro ρ₁ r₁ r₂
  have h₁ : r₁ = [(⟨3⟩, 102), (⟨1⟩, 10), (⟨2⟩, 20)] := rfl
  have h₂ : r₂ = [(⟨3⟩, 102), (⟨2⟩, 20), (⟨1⟩, 10)] := rfl
  have hw₁ : EnvWellFormed testInterp testKeyOrd ρ₁ := ⟨trivial, m₁_wellFormed, trivial⟩
  exact ⟨h₁, h₂, by rw [h₁, h₂]; decide,
    Expr.eval_wellFormed test_ord_lawful test_compat eMap eMap_usesKeyOrd hw₁,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

/-- Parametric congruence over an arbitrary key `k : TagKey` and width `W : ℕ` on reordered
environments: `Expr.eval_wellFormed`, `Expr.eval_congr_envEquiv`, `Expr.costAt_congr_envEquiv`, and
`Expr.widthAt_congr_envEquiv`. -/
example (k : TagKey) (W : ℕ) :
    let ρ₁ : Env testSort [.base .tag, .map 4 (.base .tag) .nat] := .cons k (.cons m₁ .nil)
    let ρ₂ : Env testSort [.base .tag, .map 4 (.base .tag) .nat] := .cons k (.cons m₂ .nil)
    WellFormedVal testInterp testKeyOrd (.map 4 (.base .tag) .nat) (eMap.eval testInterp ρ₁) ∧
      WellFormedVal testInterp testKeyOrd (.map 4 (.base .tag) .nat) (eMap.eval testInterp ρ₂) ∧
      SemEquiv testInterp testKeyOrd (.map 4 (.base .tag) .nat)
        (eMap.eval testInterp ρ₁) (eMap.eval testInterp ρ₂) ∧
      eObs.eval testInterp ρ₁ = eObs.eval testInterp ρ₂ ∧
      eObs.costAt testInterp ρ₁ = eObs.costAt testInterp ρ₂ ∧
      eObs.widthAt testInterp W ρ₁ = eObs.widthAt testInterp W ρ₂ := by
  intro ρ₁ ρ₂
  have hw₁ : EnvWellFormed testInterp testKeyOrd ρ₁ := ⟨trivial, m₁_wellFormed, trivial⟩
  have hw₂ : EnvWellFormed testInterp testKeyOrd ρ₂ := ⟨trivial, m₂_wellFormed, trivial⟩
  have heq : EnvEquiv testInterp testKeyOrd ρ₁ ρ₂ := ⟨rfl, m₁_m₂_semEquiv, trivial⟩
  have hObs :=
    Expr.eval_congr_envEquiv test_ord_lawful test_compat eObs eObs_usesKeyOrd hw₁ hw₂ heq
  exact ⟨Expr.eval_wellFormed test_ord_lawful test_compat eMap eMap_usesKeyOrd hw₁,
    Expr.eval_wellFormed test_ord_lawful test_compat eMap eMap_usesKeyOrd hw₂,
    Expr.eval_congr_envEquiv test_ord_lawful test_compat eMap eMap_usesKeyOrd hw₁ hw₂ heq,
    hObs,
    Expr.costAt_congr_envEquiv test_ord_lawful test_compat eObs eObs_usesKeyOrd hw₁ hw₂ heq,
    Expr.widthAt_congr_envEquiv test_ord_lawful test_compat eObs eObs_usesKeyOrd W hw₁ hw₂ heq⟩

private def eListLoop :
    Expr testOpSig [.list (.base .tag), .map 4 (.base .tag) .nat] .nat :=
  .snd <| .whileB (.len .v0) (.pair (.mapB .v0 .v0) (.nat 0))
    (.caseList (.fst .v0) .none
      (.some (.pair .v1 (.add (.snd (.var (.succ (.succ .zero))))
        (.caseOpt
          (.mGet tagKeyOrd.eqE tagKeyOrd.ltE
            (.var (.succ (.succ (.succ (.succ .zero))))) .v0)
          (.nat 0) .v0)))))

private theorem eListLoop_usesKeyOrd : UsesKeyOrd testKeyOrd eListLoop := by
  dsimp only [eListLoop, UsesKeyOrd]
  exact ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩,
    ⟨trivial, trivial, ⟨trivial, ⟨trivial,
      ⟨⟨⟨tagKeyOrd, rfl, rfl, rfl⟩, rfl, rfl, trivial, trivial⟩, trivial, trivial⟩⟩⟩⟩⟩

/-- Unclamped `.mapB`, `.caseList`, and `.whileB` agree in `eval`, `costAt`, and `widthAt` on
reordered maps `m₁` vs `m₂`, both concretely and parametrically for any key list `ks` and width
`W`. -/
example (ks : List TagKey) (W : ℕ) :
    let ρ₁ : Env testSort [.list (.base .tag), .map 4 (.base .tag) .nat] :=
      .cons ks (.cons m₁ .nil)
    let ρ₂ : Env testSort [.list (.base .tag), .map 4 (.base .tag) .nat] :=
      .cons ks (.cons m₂ .nil)
    eListLoop.eval testInterp (.cons [⟨1⟩, ⟨3⟩, ⟨2⟩] (.cons m₁ .nil)) = 30 ∧
      eListLoop.eval testInterp (.cons [⟨1⟩, ⟨3⟩, ⟨2⟩] (.cons m₂ .nil)) = 30 ∧
      eListLoop.eval testInterp ρ₁ = eListLoop.eval testInterp ρ₂ ∧
      eListLoop.costAt testInterp ρ₁ = eListLoop.costAt testInterp ρ₂ ∧
      eListLoop.widthAt testInterp W ρ₁ = eListLoop.widthAt testInterp W ρ₂ := by
  intro ρ₁ ρ₂
  have hw₁ : EnvWellFormed testInterp testKeyOrd ρ₁ := ⟨fun _ _ => trivial, m₁_wellFormed, trivial⟩
  have hw₂ : EnvWellFormed testInterp testKeyOrd ρ₂ := ⟨fun _ _ => trivial, m₂_wellFormed, trivial⟩
  have heq : EnvEquiv testInterp testKeyOrd ρ₁ ρ₂ :=
    ⟨List.forall₂_same.2 fun _ _ => rfl, m₁_m₂_semEquiv, trivial⟩
  exact ⟨rfl, rfl,
    Expr.eval_congr_envEquiv test_ord_lawful test_compat eListLoop eListLoop_usesKeyOrd hw₁ hw₂ heq,
    Expr.costAt_congr_envEquiv test_ord_lawful test_compat eListLoop eListLoop_usesKeyOrd
      hw₁ hw₂ heq,
    Expr.widthAt_congr_envEquiv test_ord_lawful test_compat eListLoop eListLoop_usesKeyOrd
      W hw₁ hw₂ heq⟩
