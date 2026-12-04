/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.CostedIR.CompSemEquiv
import CslibFrontier.Languages.Probabilistic.Rational

/-!
# Tests of `CostedIR.CompSemEquiv` through its public interface

This file is a `module` client with ordinary imports (`-- upstream: local-only (tests)`): it has
zero public declarations and checks the machine-free `CostedIR.Comp` semantic equivalence layer
over an opaque base sort (`TestBase.tag`), a non-empty operation signature (`testOpSig`),
coin-only samplers (`testSmpSig`, including a map-valued sampler taking a `.map` input and a
key-picking sampler), and differently ordered association lists representing the same finite map:

1. `SampMapCompatible` instantiated non-vacuously for both an opaque-sort sampler and a
   map-valued sampler reading `.length` (plus `SampMapCompatible.of_mapFree` on a map-free
   sampler signature);
2. `Comp.UsesKeyOrd` admissibility boundaries and a sharpness witness (via
   `exists_mem_support_semEquiv_of_map_eq`) showing `WellFormedVal` cannot be omitted from
   `SampMapCompatible.respects_equiv`;
3. exact rational and real probability checks (`1/2` for 1-coin programs, `1/4` for 2-coin
   sequenced programs) and loop boundary runs (`K = 0`, `consumeFirstM 1`) agreeing on reordered
   maps `m₁` and `m₂`;
4. open-environment (`Γ ≠ []`) parametric congruence via `Comp.eval_wellFormed`,
   `Comp.eval_congr_envEquiv`, `Comp.costAt_congr_envEquiv`, `Comp.queriesAt_congr_envEquiv`,
   `Comp.pureEval?_congr_envEquiv`, and `bool_pmf_eq_of_toSemQuot`.
-/

open Cslib Cslib.Computability.CostedIR

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.CostedIRCompSemEquiv

/-! ## 1. Opaque Sort, Non-Empty Operations, Reordered Maps, and Samplers -/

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
    cases b; simp only [testKeyOrd, Option.some.injEq] at hko; subst ko; exact tagKeyOrd_lawfulEq
  | nat =>
    simp only [testKeyOrd, Option.some.injEq] at hko; subst ko
    exact (LawfulMapOrd.nat testInterp).toLawfulMapEq
  | unit | bool | opt _ | prod _ _ | sum _ _ | list _ | map _ _ _ =>
    simp [testKeyOrd] at hko

private theorem test_compat : OpsMapCompatible testInterp testKeyOrd where
  wellFormed_cod o _ _ := by cases o <;> trivial
  respects_equiv o x y hx hy h := by
    cases o with
    | tagEq | tagLt => obtain rfl : x = y := Prod.ext h.1 h.2; exact rfl
    | mapCount =>
      obtain ⟨ko₁, hko₁, hx'⟩ := hx; obtain ⟨ko₂, hko₂, hy'⟩ := hy
      obtain ⟨ko, hko, hme⟩ := h
      simp only [testKeyOrd, Option.some.injEq] at hko₁ hko₂ hko
      subst ko₁; subst ko₂; subst ko
      exact hme.length_eq tagKeyOrd_lawfulEq hx'.2 hy'.2

private inductive TestSamp : Type
  | pickKey
  | perturbMap
  deriving DecidableEq

private abbrev testSmpSig : SampSig TestBase where
  Samp := TestSamp
  sDom
    | .pickKey => .unit
    | .perturbMap => .map 4 (.base .tag) .nat
  sTy
    | .pickKey => .base .tag
    | .perturbMap => .map 4 (.base .tag) .nat
  sCost
    | .pickKey => 1
    | .perturbMap => 2

private abbrev testIface : IfaceSig TestBase := IfaceSig.coinOnly testSmpSig

private noncomputable def testSmpInterp : SampInterp testSort testSmpSig where
  samp
    | .pickKey, _ => (fun b : Bool => if b then ⟨1⟩ else ⟨2⟩) <$> ProbComp.uniform Bool
    | .perturbMap, m =>
      (fun b : Bool =>
        if b then [(⟨1⟩, 10 + m.length), (⟨2⟩, 20)] else [(⟨3⟩, 30), (⟨1⟩, m.length)]) <$>
        ProbComp.uniform Bool

private theorem test_smpCompat : SampMapCompatible testInterp testSmpInterp testKeyOrd where
  wellFormed_cod s x _ y hy := by
    cases s with
    | pickKey => trivial
    | perturbMap =>
      simp only [testSmpInterp, OracleComp.support, OracleComp.supportWith_map,
        Set.mem_image] at hy
      rcases hy with ⟨b, _, rfl⟩
      cases b <;> exact ⟨tagKeyOrd, rfl, (by decide : (2 : ℕ) ≤ 4), List.pairwise_pair.2 rfl⟩
  respects_equiv s x y hx hy h := by
    cases s with
    | pickKey => rfl
    | perturbMap =>
      obtain ⟨ko₁, hko₁, hx'⟩ := hx; obtain ⟨ko₂, hko₂, hy'⟩ := hy
      obtain ⟨ko, hko, hme⟩ := h
      simp only [testKeyOrd, Option.some.injEq] at hko₁ hko₂ hko
      subst ko₁; subst ko₂; subst ko
      have hlen : x.length = y.length := hme.length_eq tagKeyOrd_lawfulEq hx'.2 hy'.2
      simp only [testSmpInterp, hlen]

/-- Automatic `SampMapCompatible` for a map-free sampler signature over `TestBase.tag`. -/
example :
    let X_mf : SampSig TestBase :=
      { Samp := Unit
        sDom := fun _ => .base .tag
        sTy := fun _ => .nat
        sCost := fun _ => 1 }
    let SI_mf : SampInterp testSort X_mf :=
      { samp := fun _ k =>
          (fun b : Bool => if b then k.id else k.id + 1) <$> ProbComp.uniform Bool }
    SampMapCompatible testInterp SI_mf (fun _ => none) := by
  intro X_mf SI_mf
  exact SampMapCompatible.of_mapFree testInterp SI_mf (fun _ => none) fun _ => ⟨rfl, rfl⟩

/-! ## 2. Reordered Maps, Admissibility Boundaries, and Sampler Sharpness -/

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

/-- Admissibility boundary (`Comp.UsesKeyOrd` rejects an unregistered comparator and nested maps)
plus sharpness witness showing `WellFormedVal` cannot be dropped from
`SampMapCompatible.respects_equiv`. -/
example :
    let mBad : List (TagKey × ℕ) := [(⟨1⟩, 10), (⟨1⟩, 11)]
    let mGood : List (TagKey × ℕ) := [(⟨1⟩, 10)]
    let badComp : Comp testOpSig testIface [.base .tag, .map 4 (.base .tag) .nat] (.opt .nat) :=
      .ret (.mGet (.bool true) tagKeyOrd.ltE .v1 .v0)
    let nestedComp : Comp testOpSig testIface [] (.map 2 (.base .tag) (.map 2 (.base .tag) .nat)) :=
      .ret .mEmpty
    ¬ badComp.UsesKeyOrd testKeyOrd ∧ ¬ nestedComp.UsesKeyOrd testKeyOrd ∧
      SemEquiv testInterp testKeyOrd (.map 4 (.base .tag) .nat) mBad mGood ∧
      ¬ WellFormedVal testInterp testKeyOrd (.map 4 (.base .tag) .nat) mBad ∧
      WellFormedVal testInterp testKeyOrd (.map 4 (.base .tag) .nat) mGood ∧
      (testSmpInterp.samp .perturbMap mBad).eval.map
          (toSemQuot? testInterp testKeyOrd (.map 4 (.base .tag) .nat)) ≠
        (testSmpInterp.samp .perturbMap mGood).eval.map
          (toSemQuot? testInterp testKeyOrd (.map 4 (.base .tag) .nat)) := by
  intro mBad mGood badComp nestedComp
  have hBadCmp : ¬ badComp.UsesKeyOrd testKeyOrd := by
    rintro ⟨⟨ko, hko, hke, _⟩, _⟩
    simp only [testKeyOrd, Option.some.injEq] at hko; subst ko; cases hke
  have hNested : ¬ nestedComp.UsesKeyOrd testKeyOrd := by
    rintro ⟨_, _, h⟩; cases h
  have hEquiv : SemEquiv testInterp testKeyOrd (.map 4 (.base .tag) .nat) mBad mGood := by
    refine ⟨tagKeyOrd, rfl, fun x => ?_⟩
    dsimp only [mBad, mGood]
    rw [mapLookup_cons, mapLookup_cons, mapLookup_cons, tagKeyOrd_eval]
    change (if decide (1 = x.id) then some 10 else if decide (1 = x.id) then some 11 else none) =
      (if decide (1 = x.id) then some 10 else none)
    cases decide (1 = x.id) <;> rfl
  have hNotWF : ¬ WellFormedVal testInterp testKeyOrd (.map 4 (.base .tag) .nat) mBad := by
    rintro ⟨ko, hko, _, hpw⟩
    simp only [testKeyOrd, Option.some.injEq] at hko; subst ko; dsimp only [mBad] at hpw
    have hHead := (List.pairwise_cons.1 hpw).1 (⟨1⟩, 11) List.mem_cons_self
    rw [tagKeyOrd_eval] at hHead; cases hHead
  have hGoodWF : WellFormedVal testInterp testKeyOrd (.map 4 (.base .tag) .nat) mGood :=
    ⟨tagKeyOrd, rfl, by decide, List.pairwise_cons.2 ⟨fun _ h => (by cases h), .nil⟩⟩
  have hNeq :
      (testSmpInterp.samp .perturbMap mBad).eval.map
          (toSemQuot? testInterp testKeyOrd (.map 4 (.base .tag) .nat)) ≠
        (testSmpInterp.samp .perturbMap mGood).eval.map
          (toSemQuot? testInterp testKeyOrd (.map 4 (.base .tag) .nat)) := by
    intro hMapEq
    have hwfB : ∀ z ∈ (testSmpInterp.samp .perturbMap mBad).support,
        WellFormedVal testInterp testKeyOrd (.map 4 (.base .tag) .nat) z := by
      intro z hz
      simp only [testSmpInterp, OracleComp.support, OracleComp.supportWith_map,
        Set.mem_image] at hz
      rcases hz with ⟨b, _, rfl⟩
      cases b <;> exact ⟨tagKeyOrd, rfl, by decide, List.pairwise_pair.2 rfl⟩
    have hwfG : ∀ z ∈ (testSmpInterp.samp .perturbMap mGood).support,
        WellFormedVal testInterp testKeyOrd (.map 4 (.base .tag) .nat) z := by
      intro z hz
      simp only [testSmpInterp, OracleComp.support, OracleComp.supportWith_map,
        Set.mem_image] at hz
      rcases hz with ⟨b, _, rfl⟩
      cases b <;> exact ⟨tagKeyOrd, rfl, by decide, List.pairwise_pair.2 rfl⟩
    have hMemB : [(⟨3⟩, 30), (⟨1⟩, 2)] ∈ (testSmpInterp.samp .perturbMap mBad).support := by
      rw [testSmpInterp, OracleComp.support, OracleComp.supportWith_map]
      exact ⟨false, by
        change false ∈ (ProbComp.uniform Bool).support
        rw [← ProbComp.support_eval, ProbComp.eval_uniform]; simp, rfl⟩
    obtain ⟨y, hyG, hyEq⟩ :=
      exists_mem_support_semEquiv_of_map_eq hwfB hwfG hMapEq hMemB
    obtain ⟨ko, hko, hme⟩ := hyEq
    simp only [testKeyOrd, Option.some.injEq] at hko; subst ko
    have hLookup := hme ⟨1⟩
    simp only [testSmpInterp, OracleComp.support, OracleComp.supportWith_map,
      Set.mem_image] at hyG
    rcases hyG with ⟨b, _, rfl⟩
    cases b
    · change (some 2 : Option ℕ) = some 1 at hLookup; cases hLookup
    · change (some 2 : Option ℕ) = some 11 at hLookup; cases hLookup
  exact ⟨hBadCmp, hNested, hEquiv, hNotWF, hGoodWF, hNeq⟩

/-! ## 3. Exact `1/2` and `1/4` Probability Evaluations and Loop Boundary Runs -/

private theorem evalRat_bind_uniform_bool {α : Type} [DecidableEq α]
    (k : Bool → ProbComp α) (a : α) :
    ProbComp.evalRat (ProbComp.uniform Bool >>= k) a =
      (ProbComp.evalRat (k true) a + ProbComp.evalRat (k false) a) / 2 := by
  rw [ProbComp.evalRat_bind, Fintype.sum_bool]
  simp only [ProbComp.evalRat_uniform, Fintype.card_bool]
  ring

private theorem evalRat_bind_pickKey {α : Type} [DecidableEq α] (k : TagKey → ProbComp α) (y : α) :
    ProbComp.evalRat (testSmpInterp.samp .pickKey () >>= k) y =
      (ProbComp.evalRat (k ⟨1⟩) y + ProbComp.evalRat (k ⟨2⟩) y) / 2 := by
  have h : (testSmpInterp.samp .pickKey () >>= k) =
      ProbComp.uniform Bool >>= fun b => k (if b then ⟨1⟩ else ⟨2⟩) := by
    dsimp only [testSmpInterp]
    erw [map_eq_pure_bind, bind_assoc]
  rw [h, evalRat_bind_uniform_bool]
  simp

private def progOneCoin : Comp testOpSig testIface [.map 4 (.base .tag) .nat] .nat :=
  .bind (.sample (I := testIface) TestSamp.pickKey .unit)
    (.caseOpt (.mGet tagKeyOrd.eqE tagKeyOrd.ltE .v1 .v0)
      (.ret (.nat 0))
      (.ret (.add .v0 (.op (O := testOpSig) TestOp.mapCount (.var (.succ (.succ .zero)))))))

private def progTwoCoin : Comp testOpSig testIface [.map 4 (.base .tag) .nat] .nat :=
  .bind (.sample (I := testIface) TestSamp.pickKey .unit)
    (.bind (.sample (I := testIface) TestSamp.pickKey .unit)
      (.caseOpt (.mGet tagKeyOrd.eqE tagKeyOrd.ltE (.var (.succ (.succ .zero))) .v1)
        (.ret (.nat 0))
        (.caseOpt (.mGet tagKeyOrd.eqE tagKeyOrd.ltE
            (.var (.succ (.succ (.succ .zero)))) .v1)
          (.ret (.nat 0))
          (.ret (.add (.add .v1 (.mulK 100 .v0))
            (.op (O := testOpSig) TestOp.mapCount
              (.var (.succ (.succ (.succ (.succ .zero)))))))))))

private theorem progOneCoin_usesKeyOrd : progOneCoin.UsesKeyOrd testKeyOrd :=
  ⟨trivial, ⟨⟨tagKeyOrd, rfl, rfl, rfl⟩, rfl, rfl, trivial, trivial⟩,
    trivial, ⟨trivial, trivial⟩⟩

private theorem progTwoCoin_usesKeyOrd : progTwoCoin.UsesKeyOrd testKeyOrd :=
  ⟨trivial, trivial, ⟨⟨tagKeyOrd, rfl, rfl, rfl⟩, rfl, rfl, trivial, trivial⟩,
    trivial, ⟨⟨tagKeyOrd, rfl, rfl, rfl⟩, rfl, rfl, trivial, trivial⟩,
    trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩

private theorem evalRat_progOneCoin_m1 :
    let prog := progOneCoin.eval testInterp (.coinOnly testSmpInterp) (.cons m₁ .nil)
    ProbComp.evalRat prog 12 = 1 / 2 ∧ ProbComp.evalRat prog 22 = 1 / 2 ∧
      ProbComp.evalRat prog 99 = 0 := by
  intro prog
  have hEval : ∀ y, ProbComp.evalRat prog y =
      ((if y = 12 then (1 : ℚ) else 0) + (if y = 22 then 1 else 0)) / 2 := by
    intro y
    dsimp only [prog, progOneCoin, Comp.eval, IfaceInterp.coinOnly, testIface, IfaceSig.coinOnly]
    simp only [ProbComp.interpret_unifFin, Expr.eval, Expr.v0, Expr.v1, Env.get,
      List.take_succ_cons, List.take_nil, testInterp, testOpSig, m₁, tagKeyOrd]
    rw [evalRat_bind_pickKey]
    simp [ProbComp.evalRat_pure]
  exact ⟨by rw [hEval]; norm_num, by rw [hEval]; norm_num, by rw [hEval]; norm_num⟩

private theorem evalRat_progTwoCoin_m1 :
    let prog := progTwoCoin.eval testInterp (.coinOnly testSmpInterp) (.cons m₁ .nil)
    ProbComp.evalRat prog 1012 = 1 / 4 ∧ ProbComp.evalRat prog 2022 = 1 / 4 ∧
      ProbComp.evalRat prog 0 = 0 := by
  intro prog
  have hEval : ∀ y, ProbComp.evalRat prog y =
      (((if y = 1012 then (1 : ℚ) else 0) + (if y = 2012 then 1 else 0)) / 2 +
       ((if y = 1022 then (1 : ℚ) else 0) + (if y = 2022 then 1 else 0)) / 2) / 2 := by
    intro y
    dsimp only [prog, progTwoCoin, Comp.eval, IfaceInterp.coinOnly, testIface, IfaceSig.coinOnly]
    simp only [ProbComp.interpret_unifFin, Expr.eval, Expr.v0, Expr.v1, Env.get,
      List.take_succ_cons, List.take_nil, testInterp, testOpSig, m₁, tagKeyOrd]
    rw [evalRat_bind_pickKey]
    rw [evalRat_bind_pickKey, evalRat_bind_pickKey]
    simp [ProbComp.evalRat_pure]
  exact ⟨by rw [hEval]; norm_num, by rw [hEval]; norm_num, by rw [hEval]; norm_num⟩

private theorem eval_bind_eq_true (p : ProbComp ℕ) (k : ℕ) :
    ProbComp.eval (p >>= fun n => pure (decide (n = k))) true = ProbComp.eval p k := by
  rw [ProbComp.eval_bind]
  simp only [ProbComp.eval_pure, PMF.bind_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single k (fun b hb => by simp [hb])]
  simp only [decide_true, ↓reduceIte]

private theorem eval_transfer_eq (p : Comp testOpSig testIface [.map 4 (.base .tag) .nat] .nat)
    (hp : p.UsesKeyOrd testKeyOrd) (k : ℕ) :
    ProbComp.eval (p.eval testInterp (.coinOnly testSmpInterp) (.cons m₂ .nil)) k =
      ProbComp.eval (p.eval testInterp (.coinOnly testSmpInterp) (.cons m₁ .nil)) k := by
  let ρ₁ : Env testSort [.map 4 (.base .tag) .nat] := .cons m₁ .nil
  let ρ₂ : Env testSort [.map 4 (.base .tag) .nat] := .cons m₂ .nil
  let q : Comp testOpSig testIface [.map 4 (.base .tag) .nat] .bool :=
    .bind p (.ret (.eqN .v0 (.nat k)))
  have hq : q.UsesKeyOrd testKeyOrd := ⟨hp, ⟨trivial, trivial⟩⟩
  have hw₁ : EnvWellFormed testInterp testKeyOrd ρ₁ := ⟨m₁_wellFormed, trivial⟩
  have hw₂ : EnvWellFormed testInterp testKeyOrd ρ₂ := ⟨m₂_wellFormed, trivial⟩
  have heq : EnvEquiv testInterp testKeyOrd ρ₁ ρ₂ := ⟨m₁_m₂_semEquiv, trivial⟩
  have hpmf := bool_pmf_eq_of_toSemQuot (Comp.eval_congr_envEquiv test_ord_lawful test_compat
    test_smpCompat q hq hw₁ hw₂ heq)
  have htrue := congrArg (fun f : PMF Bool => f true) hpmf
  simpa only [q, ρ₁, ρ₂, Comp.eval, Expr.eval, Expr.v0, Env.get, eval_bind_eq_true] using
    htrue.symm

/-- Exact `1/2` (`progOneCoin`) and `1/4` (`progTwoCoin`) probabilities computed on `m₁` and
transferred to reordered `m₂` via `Comp.eval_congr_envEquiv` and `bool_pmf_eq_of_toSemQuot`,
plus `K = 0` and `consumeFirstM 1` boundary runs. -/
example :
    let find0 : Comp testOpSig testIface [.list (.map 4 (.base .tag) .nat)]
        (.opt (.map 4 (.base .tag) .nat)) :=
      .findM 0 .v0 (.ret (.bool true))
    let mark1 : Comp testOpSig testIface [.base .tag, .list (.map 4 (.base .tag) .nat)]
        (.prod .bool (.list (.map 4 (.base .tag) .nat))) :=
      .consumeFirstM 1 (.var (.succ .zero))
        (.ret (.eqN (.op (O := testOpSig) TestOp.mapCount .v0) (.nat 2)))
        (.mSet tagKeyOrd.eqE tagKeyOrd.ltE .v0 (.var (.succ .zero)) (.nat 99))
    (ProbComp.eval (progOneCoin.eval testInterp (.coinOnly testSmpInterp) (.cons m₁ .nil))
        12).toReal = 1 / 2 ∧
      (ProbComp.eval (progOneCoin.eval testInterp (.coinOnly testSmpInterp) (.cons m₂ .nil))
        22).toReal = 1 / 2 ∧
      (ProbComp.eval (progTwoCoin.eval testInterp (.coinOnly testSmpInterp) (.cons m₁ .nil))
        1012).toReal = 1 / 4 ∧
      (ProbComp.eval (progTwoCoin.eval testInterp (.coinOnly testSmpInterp) (.cons m₂ .nil))
        2022).toReal = 1 / 4 ∧
      find0.eval testInterp (.coinOnly testSmpInterp) (.cons [m₁, m₂] .nil) = pure none ∧
      mark1.eval testInterp (.coinOnly testSmpInterp) (.cons ⟨3⟩ (.cons [m₁, m₂] .nil)) =
        pure (true, [((⟨3⟩, 99) :: m₁)]) := by
  intro find0 mark1
  have h1_12 : (ProbComp.eval
      (progOneCoin.eval testInterp (.coinOnly testSmpInterp) (.cons m₁ .nil))
        12).toReal = 1 / 2 := by
    rw [← ProbComp.coe_evalRat_eq_toReal_eval, evalRat_progOneCoin_m1.1]; norm_num
  have h1_22 : (ProbComp.eval
      (progOneCoin.eval testInterp (.coinOnly testSmpInterp) (.cons m₂ .nil))
        22).toReal = 1 / 2 := by
    rw [eval_transfer_eq progOneCoin progOneCoin_usesKeyOrd 22,
      ← ProbComp.coe_evalRat_eq_toReal_eval, evalRat_progOneCoin_m1.2.1]; norm_num
  have h2_1012 : (ProbComp.eval
      (progTwoCoin.eval testInterp (.coinOnly testSmpInterp) (.cons m₁ .nil))
        1012).toReal = 1 / 4 := by
    rw [← ProbComp.coe_evalRat_eq_toReal_eval, evalRat_progTwoCoin_m1.1]; norm_num
  have h2_2022 : (ProbComp.eval
      (progTwoCoin.eval testInterp (.coinOnly testSmpInterp) (.cons m₂ .nil))
        2022).toReal = 1 / 4 := by
    rw [eval_transfer_eq progTwoCoin progTwoCoin_usesKeyOrd 2022,
      ← ProbComp.coe_evalRat_eq_toReal_eval, evalRat_progTwoCoin_m1.2.1]; norm_num
  exact ⟨h1_12, h1_22, h2_1012, h2_2022,
    by simp [find0, Comp.eval, Expr.eval, Expr.v0, Env.get, List.findM?_eq_findSomeM?], rfl⟩

/-! ## 4. Open-Environment (`Γ ≠ []`) Parametric Congruence -/

private def progOpen :
    Comp testOpSig testIface [.base .tag, .map 4 (.base .tag) .nat] (.map 4 (.base .tag) .nat) :=
  .bind (.sample (I := testIface) TestSamp.perturbMap .v1)
    (.caseOpt (.mGet tagKeyOrd.eqE tagKeyOrd.ltE .v0 (.var (.succ .zero)))
      (.ret (.mSet tagKeyOrd.eqE tagKeyOrd.ltE (.var (.succ (.succ .zero)))
        (.var (.succ .zero)) (.nat 99)))
      (.ret (.mSet tagKeyOrd.eqE tagKeyOrd.ltE .v1 (.var (.succ (.succ .zero)))
        (.add .v0 (.nat 1)))))

private def progOpenBool :
    Comp testOpSig testIface [.base .tag, .map 4 (.base .tag) .nat] .bool :=
  .anyM 2 (.cons .v1 (.nil))
    (.bind (.sample (I := testIface) TestSamp.pickKey .unit)
      (.ite (.eqN (.op (O := testOpSig) TestOp.mapCount .v1) (.nat 2))
        (.caseOpt (.mGet tagKeyOrd.eqE tagKeyOrd.ltE .v1 .v0)
          (.ret (.bool false))
          (.ret (.eqN .v0 (.nat 10))))
        (.ret (.bool false))))

private theorem progOpen_usesKeyOrd : progOpen.UsesKeyOrd testKeyOrd := by
  refine ⟨trivial, ⟨⟨tagKeyOrd, rfl, rfl, rfl⟩, rfl, rfl, trivial, trivial⟩,
    ⟨⟨tagKeyOrd, rfl, rfl, rfl⟩, rfl, rfl, trivial, trivial, trivial⟩,
    ⟨⟨tagKeyOrd, rfl, rfl, rfl⟩, rfl, rfl, trivial, trivial, ⟨trivial, trivial⟩⟩⟩

private theorem progOpenBool_usesKeyOrd : progOpenBool.UsesKeyOrd testKeyOrd := by
  refine ⟨⟨trivial, trivial⟩, trivial, ⟨trivial, trivial⟩, ?_, trivial⟩
  exact ⟨⟨⟨tagKeyOrd, rfl, rfl, rfl⟩, rfl, rfl, trivial, trivial⟩, trivial, ⟨trivial, trivial⟩⟩

/-- Parametric open-environment (`Γ ≠ []`) congruence over any key `k : TagKey` and reordered maps
`m₁` vs `m₂`: well-formedness, quotient evaluation congruence on map outputs (whose `none` branch
updates `m₁` vs `m₂` to distinct lists), Boolean `PMF` equality, and specialized `costAt` /
`queriesAt` / `pureEval?` values. -/
example (k : TagKey) :
    let ρ₁ : Env testSort [.base .tag, .map 4 (.base .tag) .nat] := .cons k (.cons m₁ .nil)
    let ρ₂ : Env testSort [.base .tag, .map 4 (.base .tag) .nat] := .cons k (.cons m₂ .nil)
    (∀ y ∈ (progOpen.eval testInterp (.coinOnly testSmpInterp) ρ₁).support,
      WellFormedVal testInterp testKeyOrd (.map 4 (.base .tag) .nat) y) ∧
    (ProbComp.eval (progOpen.eval testInterp (.coinOnly testSmpInterp) ρ₁)).map
        (toSemQuot? testInterp testKeyOrd (.map 4 (.base .tag) .nat)) =
      (ProbComp.eval (progOpen.eval testInterp (.coinOnly testSmpInterp) ρ₂)).map
        (toSemQuot? testInterp testKeyOrd (.map 4 (.base .tag) .nat)) ∧
    ProbComp.eval (progOpenBool.eval testInterp (.coinOnly testSmpInterp) ρ₁) =
      ProbComp.eval (progOpenBool.eval testInterp (.coinOnly testSmpInterp) ρ₂) ∧
    progOpen.costAt testInterp ρ₁ = progOpen.costAt testInterp ρ₂ ∧
    progOpen.queriesAt testInterp Empty.elim testSmpSig.sCost ρ₁ = 2 ∧
    progOpen.queriesAt testInterp Empty.elim testSmpSig.sCost ρ₂ = 2 ∧
    progOpen.pureEval? testInterp ρ₁ = none ∧ progOpen.pureEval? testInterp ρ₂ = none := by
  intro ρ₁ ρ₂
  have hw₁ : EnvWellFormed testInterp testKeyOrd ρ₁ := ⟨trivial, m₁_wellFormed, trivial⟩
  have hw₂ : EnvWellFormed testInterp testKeyOrd ρ₂ := ⟨trivial, m₂_wellFormed, trivial⟩
  have heq : EnvEquiv testInterp testKeyOrd ρ₁ ρ₂ := ⟨rfl, m₁_m₂_semEquiv, trivial⟩
  have hBool := bool_pmf_eq_of_toSemQuot
    (Comp.eval_congr_envEquiv test_ord_lawful test_compat test_smpCompat
      progOpenBool progOpenBool_usesKeyOrd hw₁ hw₂ heq)
  have hQ₁ : progOpen.queriesAt testInterp Empty.elim testSmpSig.sCost ρ₁ = 2 := rfl
  have hQ₂ : progOpen.queriesAt testInterp Empty.elim testSmpSig.sCost ρ₂ = 2 :=
    (Comp.queriesAt_congr_envEquiv test_ord_lawful test_compat
      Empty.elim testSmpSig.sCost progOpen progOpen_usesKeyOrd hw₁ hw₂ heq).symm.trans hQ₁
  have hPure₁ : progOpen.pureEval? testInterp ρ₁ = none := rfl
  have hPure₂ : progOpen.pureEval? testInterp ρ₂ = none := by
    rcases Comp.pureEval?_congr_envEquiv test_ord_lawful test_compat
        progOpen progOpen_usesKeyOrd hw₁ hw₂ heq with ⟨_, h2⟩ | ⟨_, _, h1, _⟩
    · exact h2
    · rw [hPure₁] at h1; cases h1
  exact ⟨Comp.eval_wellFormed test_ord_lawful test_compat test_smpCompat
      progOpen progOpen_usesKeyOrd hw₁,
    Comp.eval_congr_envEquiv test_ord_lawful test_compat test_smpCompat
      progOpen progOpen_usesKeyOrd hw₁ hw₂ heq,
    hBool,
    Comp.costAt_congr_envEquiv test_ord_lawful test_compat
      progOpen progOpen_usesKeyOrd hw₁ hw₂ heq,
    hQ₁, hQ₂, hPure₁, hPure₂⟩

end CslibFrontierTests.Computability.CostedIRCompSemEquiv
