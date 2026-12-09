/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Logic.ChurchRosserLambdaCalculusSKICombinatorsAndTaitSTLC

set_option linter.privateModule false

/-!
# Verification tests for `ChurchRosserLambdaCalculusSKICombinatorsAndTaitSTLC`

Concrete non-vacuous witnesses, `assert_not_exists Real` and `assert_not_exists Complex` checks,
computable `rfl`/`decide` evaluations in strict `module` mode, and `#print axioms` guards for all
14 public theorems of
`CslibFrontier.Foundations.Logic.ChurchRosserLambdaCalculusSKICombinatorsAndTaitSTLC`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Logic.ChurchRosserLambdaCalculusSKICombinatorsAndTaitSTLC

open Cslib.Logic.ChurchRosserAndTaitSTLC

/-! ### 1. Abstract rewriting, Newman's diamond lemma, and Hindley's counterexample -/

private inductive DiamondFive : Type where
  | top : DiamondFive
  | left : DiamondFive
  | right : DiamondFive
  | bot : DiamondFive
  | iso : DiamondFive
  deriving DecidableEq, Repr

private def DiamondStep : DiamondFive → DiamondFive → Prop
  | .top, .left => True
  | .top, .right => True
  | .left, .bot => True
  | .right, .bot => True
  | _, _ => False

private theorem diamondStep_wf : WellFounded (flip DiamondStep) := by
  have hbot : Acc (flip DiamondStep) .bot :=
    Acc.intro DiamondFive.bot (fun y hy => by cases y <;> cases hy)
  have hiso : Acc (flip DiamondStep) .iso :=
    Acc.intro DiamondFive.iso (fun y hy => by cases y <;> cases hy)
  have hleft : Acc (flip DiamondStep) .left :=
    Acc.intro DiamondFive.left (fun y hy => by cases y <;> first | exact hbot | cases hy)
  have hright : Acc (flip DiamondStep) .right :=
    Acc.intro DiamondFive.right (fun y hy => by cases y <;> first | exact hbot | cases hy)
  have htop : Acc (flip DiamondStep) .top :=
    Acc.intro DiamondFive.top (fun y hy => by
      cases y <;> first | exact hleft | exact hright | cases hy)
  refine ⟨fun x => ?_⟩
  cases x with
  | top => exact htop
  | left => exact hleft
  | right => exact hright
  | bot => exact hbot
  | iso => exact hiso

private theorem diamondStep_locallyConfluent : Relation.LocallyConfluent DiamondStep := by
  intro a b c hab hac
  cases a <;> cases b <;> cases c <;> simp only [DiamondStep] at hab hac
  · exact ⟨.left, .refl, .refl⟩
  · exact ⟨.bot, .single trivial, .single trivial⟩
  · exact ⟨.bot, .single trivial, .single trivial⟩
  · exact ⟨.right, .refl, .refl⟩
  · exact ⟨.bot, .refl, .refl⟩
  · exact ⟨.bot, .refl, .refl⟩

private theorem diamondStep_reflGen_diamond : Relation.Diamond (Relation.ReflGen DiamondStep) := by
  intro a b c hab hac
  cases hab with
  | refl => exact ⟨c, hac, .refl⟩
  | single hab' =>
    cases hac with
    | refl => exact ⟨b, .refl, .single hab'⟩
    | single hac' =>
      cases a <;> cases b <;> cases c <;> simp only [DiamondStep] at hab' hac'
      · exact ⟨.left, .refl, .refl⟩
      · exact ⟨.bot, .single trivial, .single trivial⟩
      · exact ⟨.bot, .single trivial, .single trivial⟩
      · exact ⟨.right, .refl, .refl⟩
      · exact ⟨.bot, .refl, .refl⟩
      · exact ⟨.bot, .refl, .refl⟩

example :
    Relation.Confluent DiamondStep ∧
      Relation.ChurchRosser DiamondStep ∧
      (∀ n : DiamondFive,
        Relation.ReflTransGen DiamondStep .top n → Relation.Normal DiamondStep n → n = .bot) ∧
      ¬ Relation.EqvGen DiamondStep .bot .iso := by
  have hConf : Relation.Confluent DiamondStep :=
    diamondStep_locallyConfluent.terminating_toConfluent diamondStep_wf
  have hConf' : Relation.Confluent DiamondStep :=
    confluent_of_diamond_sandwich diamondStep_reflGen_diamond
      (fun _ _ h => .single h) (fun _ _ h => Relation.ReflGen.to_reflTransGen h)
  have hCR : Relation.ChurchRosser DiamondStep := hConf'.to_churchRosser
  have hnBot : Relation.Normal DiamondStep .bot :=
    (Relation.normal_iff DiamondStep .bot).mpr fun y hy => by cases y <;> cases hy
  have hnIso : Relation.Normal DiamondStep .iso :=
    (Relation.normal_iff DiamondStep .iso).mpr fun y hy => by cases y <;> cases hy
  have hTopBot : Relation.ReflTransGen DiamondStep .top .bot :=
    Relation.ReflTransGen.head (show DiamondStep .top .left from trivial)
      (.single (show DiamondStep .left .bot from trivial))
  have hUniq : ∀ n : DiamondFive,
      Relation.ReflTransGen DiamondStep .top n → Relation.Normal DiamondStep n → n = .bot :=
    fun _ hn hnorm =>
      Relation.ChurchRosser.normal_eq hCR hnorm hnBot
        (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (Relation.reflTransGen_le_eqvGen DiamondStep _ _ hn))
          (Relation.reflTransGen_le_eqvGen DiamondStep _ _ hTopBot))
  have hNotEqv : ¬ Relation.EqvGen DiamondStep .bot .iso := fun h => by
    cases Relation.ChurchRosser.normal_eq hCR hnBot hnIso h
  exact ⟨hConf, hCR, hUniq, hNotEqv⟩

example :
    Relation.LocallyConfluent HindleyStep ∧
      ¬ Relation.Confluent HindleyStep ∧
      ¬ Relation.Terminating HindleyStep ∧
      HindleyFour.leftNF ≠ HindleyFour.rightNF := by
  have h := hindley_locallyConfluent_not_confluent
  exact ⟨h.left, h.right.left, h.right.right.left, by decide⟩

/-! ### 2. Untyped `λ`-calculus, Takahashi complete development, Church–Rosser, and `Y`/`Θ`/`Ω` -/

private def lamId : LamTerm :=
  .lam (.bvar 0)

private def nestedRedex : LamTerm :=
  .app (.lam (.app (.lam (.bvar 1)) (.app (.bvar 0) (.bvar 0)))) lamId

private def kIdOmega : LamTerm :=
  .app (.app lamTrue lamId) lamOmega

example :
    lamShift 2 1 (.lam (.app (.bvar 2) (.bvar 0))) = .lam (.app (.bvar 4) (.bvar 0)) ∧
      lamSubst 0 lamId (.app (.bvar 0) (.bvar 1)) = .app lamId (.bvar 0) ∧
      lamClosedAt 0 lamId = true ∧
      lamClosedAt 1 (.bvar 0) = true ∧
      lamClosedAt 0 (.bvar 0) = false := by
  decide

example :
    takahashiComplete nestedRedex = lamId ∧
      takahashiComplete kIdOmega = .app (.lam lamId) lamOmega ∧
      takahashiComplete (takahashiComplete kIdOmega) = lamId := by
  decide

example :
    lamShift 0 2 nestedRedex = nestedRedex ∧
      lamShift 1 0 (lamShift 2 1 (.bvar 2)) = lamShift 2 2 (lamShift 1 0 (.bvar 2)) ∧
      lamSubst 1 lamId (lamShift 1 1 (.app (.bvar 1) (.bvar 0))) = .app (.bvar 1) (.bvar 0) ∧
      lamSubst 0 (.bvar 0) (lamShift 1 1 (.app (.bvar 1) (.bvar 0))) = .app (.bvar 1) (.bvar 0) ∧
      lamShift 3 0 lamTrue = lamTrue ∧
      lamSubst 1 lamFalse (lamSubst 0 lamTrue (.app (.bvar 0) (.bvar 2))) =
        lamSubst 0 (lamSubst 1 lamFalse lamTrue)
          (lamSubst 2 (lamShift 1 0 lamFalse) (.app (.bvar 0) (.bvar 2))) := by
  exact ⟨lamShift_zero nestedRedex 2,
    lamShift_lamShift (.bvar 2) 1 2 0 1 (Nat.zero_le 1),
    lamSubst_lamShift_cancel (.app (.bvar 1) (.bvar 0)) lamId 1,
    lamSubst_bvar_lamShift_succ (.app (.bvar 1) (.bvar 0)) 0,
    lamShift_of_closedAt lamTrue 0 3 0 rfl (Nat.le_refl 0),
    lamSubst_comp (.app (.bvar 0) (.bvar 2)) lamTrue lamFalse 0 1 (Nat.zero_le 1)⟩

example :
    ParBeta nestedRedex nestedRedex ∧
      ParBeta nestedRedex (takahashiComplete nestedRedex) ∧
      BetaStar nestedRedex lamId ∧
      Relation.Confluent BetaStep ∧
      Relation.ChurchRosser BetaStep ∧
      ¬ BetaConv lamTrue lamFalse := by
  have hTak := takahashi_triangle_and_parBeta_diamond
  have hCR := church_rosser_beta_confluence
  have hCons := lam_equational_consistency
  have hrefl : ParBeta nestedRedex nestedRedex := hTak.left nestedRedex
  have htri : ParBeta nestedRedex (takahashiComplete nestedRedex) :=
    hTak.right.right.right.right.left hrefl
  have hstar : BetaStar nestedRedex lamId := by
    have hs := hTak.right.right.left htri
    simpa only [show takahashiComplete nestedRedex = lamId by rfl] using hs
  exact ⟨hrefl, htri, hstar, hCR.left, hCR.right.left, hCons.right.right.right.right⟩

example :
    IsClosedLam curryY ∧
      IsClosedLam turingTheta ∧
      IsClosedLam lamOmega ∧
      BetaConv (.app curryY lamTrue) (.app lamTrue (.app curryY lamTrue)) ∧
      BetaStar (.app turingTheta lamTrue) (.app lamTrue (.app turingTheta lamTrue)) ∧
      BetaStep lamOmega lamOmega ∧
      (¬ ∃ nf : LamTerm, BetaStar lamOmega nf ∧ IsBetaNormal nf) ∧
      (¬ ∃ nf : LamTerm, BetaStar curryY nf ∧ IsBetaNormal nf) ∧
      (¬ ∃ nf : LamTerm, BetaStar turingTheta nf ∧ IsBetaNormal nf) := by
  have h := fixedPoint_combinators_and_omega_divergent
  exact ⟨h.left,
    h.right.left,
    h.right.right.left,
    h.right.right.right.left lamTrue,
    h.right.right.right.right.left lamTrue,
    (h.right.right.right.right.right.left lamOmega).mpr rfl,
    h.right.right.right.right.right.right.left,
    h.right.right.right.right.right.right.right.left,
    h.right.right.right.right.right.right.right.right⟩

/-! ### 3. Schönfinkel–Curry `SKI` combinators and `λ ↔ SKI` round-trip -/

example :
    skiTakahashi (.app .combI (.var 3)) = .var 3 ∧
      skiTakahashi (.app (.app .combK (.var 1)) (.var 2)) = .var 1 ∧
      skiTakahashi (.app skiDerivedI (.var 0)) =
        .app (.app .combK (.var 0)) (.app .combK (.var 0)) ∧
      skiIsIFree (skiElimI (.app .combI (.var 0))) = true ∧
      lamToSKI lamId = .combI ∧
      skiClosedAt 0 (lamToSKI lamTrue) = true ∧
      skiClosedAt 0 (lamToSKI lamFalse) = true := by
  decide

example :
    Relation.Confluent SKIWeakStep ∧
      Relation.ChurchRosser SKIWeakStep ∧
      ¬ SKIWeakConv .combS .combK ∧
      SKIWeakStar (.app skiDerivedI (.var 0)) (.var 0) ∧
      skiIsIFree (skiElimI (.app .combI (.var 0))) = true ∧
      SKIWeakStar (skiElimI (.app .combI (.var 0))) (skiElimI (.var 0)) := by
  have h := skiWeak_confluence_and_derivedI
  exact ⟨h.right.right.left,
    h.right.right.right.left,
    h.right.right.right.right.left,
    h.right.right.right.right.right.left (.var 0),
    h.right.right.right.right.right.right.left (.app .combI (.var 0)),
    h.right.right.right.right.right.right.right (.single (.stepI (.var 0)))⟩

example :
    (skiClosedAt 1 (skiAbstract (.app (.var 1) (.var 0))) = true ↔
      skiClosedAt 2 (.app (.var 1) (.var 0)) = true) ∧
      IsClosedSKI (lamToSKI lamTrue) ∧
      IsClosedLam (skiToLam .combS) ∧
      SKIWeakStar (.app (skiAbstract (.app (.var 1) (.var 0))) (.var 2))
        (.app (.var 0) (.var 2)) ∧
      BetaStar (skiToLam (.app skiDerivedI (.var 0))) (.bvar 0) ∧
      BetaStar (skiToLam (lamToSKI lamTrue)) lamTrue ∧
      BetaStar (skiToLam (lamToSKI (.lam (.app (.bvar 1) (.bvar 0)))))
        (.lam (.app (.bvar 1) (.bvar 0))) ∧
      SKIWeakStar (.app (lamToSKI (skiToLam .combI)) (.var 0)) (.var 0) ∧
      SKIWeakStar (.app (.app (lamToSKI (skiToLam .combK)) (.var 0)) (.var 1)) (.var 0) ∧
      SKIWeakStar
        (.app (.app (.app (lamToSKI (skiToLam .combS)) (.var 0)) (.var 1)) (.var 2))
        (.app (.app (.var 0) (.var 2)) (.app (.var 1) (.var 2))) := by
  have hDer := skiWeak_confluence_and_derivedI.right.right.right.right.right.left (.var 0)
  have hComb := lamToSKI_skiToLam_comb_laws
  exact ⟨skiClosedAt_skiAbstract_iff 1 (.app (.var 1) (.var 0)),
    (lamClosedAt_iff_skiClosedAt_lamToSKI 0 lamTrue).mp rfl,
    (skiClosedAt_iff_lamClosedAt_skiToLam 0 .combS).mp rfl,
    skiWeakStar_skiAbstract (.app (.var 1) (.var 0)) (.var 2),
    skiToLam_simulates_skiWeakStar hDer,
    skiToLam_lamToSKI_betaStar lamTrue,
    skiToLam_lamToSKI_betaStar (.lam (.app (.bvar 1) (.bvar 0))),
    hComb.left (.var 0),
    hComb.right.left (.var 0) (.var 1),
    hComb.right.right (.var 0) (.var 1) (.var 2)⟩

/-! ### 4. Tait strong normalization, Church arithmetic normalization, and Curry–Howard -/

private def churchBody : ℕ → LamTerm
  | 0 => .bvar 0
  | n + 1 => .app (.bvar 1) (churchBody n)

private def churchNum (n : ℕ) : LamTerm :=
  .lam (.lam (churchBody n))

private def churchAdd : LamTerm :=
  .lam (.lam (.lam (.lam
    (.app (.app (.bvar 3) (.bvar 1)) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))))))

private def iterLeftmost : ℕ → LamTerm → LamTerm
  | 0, t => t
  | n + 1, t =>
      match betaStepLeftmost t with
      | some t' => iterLeftmost n t'
      | none => t

private def churchNatTy (α : SimpleTy) : SimpleTy :=
  .arr (.arr α α) (.arr α α)

private theorem hasSimpleType_churchNum (α : SimpleTy) (n : ℕ) :
    HasSimpleType [] (churchNum n) (churchNatTy α) := by
  refine .lam (.lam ?_)
  induction n with
  | zero => exact .bvar rfl
  | succ k ih => exact .app (.bvar rfl) ih

private theorem hasSimpleType_churchAdd (α : SimpleTy) :
    HasSimpleType [] churchAdd (.arr (churchNatTy α) (.arr (churchNatTy α) (churchNatTy α))) :=
  .lam (.lam (.lam (.lam (.app (.app (.bvar rfl) (.bvar rfl))
    (.app (.app (.bvar rfl) (.bvar rfl)) (.bvar rfl))))))

private theorem betaStar_iterLeftmost (n : ℕ) (t : LamTerm) :
    BetaStar t (iterLeftmost n t) := by
  induction n generalizing t with
  | zero => exact .refl
  | succ k ih =>
    simp only [iterLeftmost]
    cases h : betaStepLeftmost t with
    | none => exact .refl
    | some t' =>
      exact .head (stlc_existsUnique_normalForm_and_untypable.left t t' h) (ih t')

example :
    iterLeftmost 16 (.app (.app churchAdd (churchNum 2)) (churchNum 3)) = churchNum 5 ∧
      betaStepLeftmost (churchNum 5) = none ∧
      betaStepLeftmost (.app lamId lamTrue) = some lamTrue := by
  decide

example :
    HasSimpleType [] (churchNum 5) (churchNatTy (.atom 0)) ∧
      Acc (fun s r => BetaStep r s) (.app (.app churchAdd (churchNum 2)) (churchNum 3)) ∧
      (∃! nf : LamTerm,
        BetaStar (.app (.app churchAdd (churchNum 2)) (churchNum 3)) nf ∧
          IsBetaNormal nf ∧
          HasSimpleType [] nf (churchNatTy (.atom 0))) ∧
      ¬ HasSimpleType [] lamOmega (.atom 0) ∧
      ¬ HasSimpleType [.atom 0] curryY (.arr (.atom 0) (.atom 0)) ∧
      ¬ HasSimpleType [] turingTheta (.atom 0) := by
  let t23 := LamTerm.app (.app churchAdd (churchNum 2)) (churchNum 3)
  have ht23 : HasSimpleType [] t23 (churchNatTy (.atom 0)) :=
    .app (.app (hasSimpleType_churchAdd (.atom 0)) (hasSimpleType_churchNum (.atom 0) 2))
      (hasSimpleType_churchNum (.atom 0) 3)
  have hstar : BetaStar t23 (churchNum 5) := by
    have h := betaStar_iterLeftmost 16 t23
    simpa only [show iterLeftmost 16 t23 = churchNum 5 by rfl] using h
  have hSubj := stlc_subject_reduction
  have hTait := tait_stlc_strong_normalization
  have hUniq := stlc_existsUnique_normalForm_and_untypable
  exact ⟨hSubj.right.left ht23 hstar,
    hTait.right ht23,
    hUniq.right.right.left ht23,
    hUniq.right.right.right.left [] (.atom 0),
    hUniq.right.right.right.right.left [.atom 0] (.arr (.atom 0) (.atom 0)),
    hUniq.right.right.right.right.right [] (.atom 0)⟩

example :
    Acc (fun s r => BetaStep r s) (.app (.bvar 0) (.bvar 1)) ∧
      lamClosedAt 2 (.app (.bvar 0) (.bvar 1)) = true := by
  let Γ : List SimpleTy := [.arr (.atom 0) (.atom 1), .atom 0]
  have ht : HasSimpleType Γ (.app (.bvar 0) (.bvar 1)) (.atom 1) :=
    .app (.bvar rfl) (.bvar rfl)
  exact ⟨tait_stlc_strong_normalization.right ht, stlc_subject_reduction.right.right ht⟩

example :
    ImpIPCProvable [] (.arr (.atom 0) (.arr (.atom 1) (.atom 0))) ∧
      ImpHilbertProvable [] (.arr (.atom 0) (.atom 0)) ∧
      ImpIPCProvable [.arr (.atom 0) (.atom 1), .atom 0] (.atom 1) ∧
      ¬ ImpIPCProvable [] (peirceTy 0 1) ∧
      ¬ (∃ t : LamTerm, HasSimpleType [] t (peirceTy 0 1)) ∧
      (∃ t : LamTerm, HasSimpleType [] t (peirceTy 0 0)) := by
  have hCH := curry_howard_isomorphism_iff
  have hK : ImpIPCProvable [] (.arr (.atom 0) (.arr (.atom 1) (.atom 0))) :=
    (hCH.left [] _).mp ⟨lamTrue, .lam (.lam (.bvar rfl))⟩
  have hIdIPC : ImpIPCProvable [] (.arr (.atom 0) (.atom 0)) :=
    (hCH.left [] _).mp ⟨lamId, .lam (.bvar rfl)⟩
  have hIdHilb : ImpHilbertProvable [] (.arr (.atom 0) (.atom 0)) :=
    (hCH.right.left [] _).mp hIdIPC
  have hMP : ImpIPCProvable [.arr (.atom 0) (.atom 1), .atom 0] (.atom 1) :=
    (hCH.left _ _).mp ⟨.app (.bvar 0) (.bvar 1), .app (.bvar rfl) (.bvar rfl)⟩
  have hNe := hCH.right.right.left 0 1 (by decide)
  exact ⟨hK, hIdHilb, hMP, hNe.left, hNe.right, hCH.right.right.right 0⟩

/-! ### 5. Exhaustive `#print axioms` guards on all 24 public theorems -/

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.confluent_of_diamond_sandwich'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms confluent_of_diamond_sandwich

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.hindley_locallyConfluent_not_confluent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hindley_locallyConfluent_not_confluent

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.lamShift_zero'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms lamShift_zero

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.lamShift_lamShift'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lamShift_lamShift

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.lamSubst_lamShift_cancel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lamSubst_lamShift_cancel

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.lamSubst_bvar_lamShift_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lamSubst_bvar_lamShift_succ

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.lamShift_of_closedAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lamShift_of_closedAt

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.lamSubst_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lamSubst_comp

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.takahashi_triangle_and_parBeta_diamond'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms takahashi_triangle_and_parBeta_diamond

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.church_rosser_beta_confluence'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms church_rosser_beta_confluence

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.lam_equational_consistency'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lam_equational_consistency

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.fixedPoint_combinators_and_omega_divergent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fixedPoint_combinators_and_omega_divergent

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.skiWeak_confluence_and_derivedI'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms skiWeak_confluence_and_derivedI

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.skiClosedAt_skiAbstract_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms skiClosedAt_skiAbstract_iff

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.skiWeakStar_skiAbstract'
depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms skiWeakStar_skiAbstract

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.lamClosedAt_iff_skiClosedAt_lamToSKI'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lamClosedAt_iff_skiClosedAt_lamToSKI

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.skiClosedAt_iff_lamClosedAt_skiToLam'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms skiClosedAt_iff_lamClosedAt_skiToLam

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.skiToLam_simulates_skiWeakStar'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms skiToLam_simulates_skiWeakStar

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.skiToLam_lamToSKI_betaStar'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms skiToLam_lamToSKI_betaStar

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.lamToSKI_skiToLam_comb_laws'
depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms lamToSKI_skiToLam_comb_laws

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.stlc_subject_reduction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stlc_subject_reduction

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.tait_stlc_strong_normalization'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tait_stlc_strong_normalization

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.stlc_existsUnique_normalForm_and_untypable'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stlc_existsUnique_normalForm_and_untypable

/--
info: 'Cslib.Logic.ChurchRosserAndTaitSTLC.curry_howard_isomorphism_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms curry_howard_isomorphism_iff

end CslibFrontierTests.Foundations.Logic.ChurchRosserLambdaCalculusSKICombinatorsAndTaitSTLC
