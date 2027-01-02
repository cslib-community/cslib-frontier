/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Logics.FirstOrder.KPTWitnessing.Basic
public import CslibFrontier.Logics.FirstOrder.KPTWitnessing.Conditional
public import CslibFrontier.Logics.FirstOrder.KPTWitnessing.Hierarchy
public import CslibFrontier.Logics.FirstOrder.KPTWitnessing.Protocol
public import CslibFrontier.Logics.FirstOrder.KPTWitnessing.Theorem
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Satisfiability

/-!
# Concrete Non-Vacuous Witnesses and Axiom Audit for `KPTWitnessing`

Strict 0-export `module` companion test suite for `CslibFrontier.Logics.FirstOrder.KPTWitnessing`:

1. **Universal Herbrand & Quantitative Width-Separation Witnesses**: concrete instantiations of
   `herbrand_finConst_width_separation` at `N = 0, 1, 2`, plus concrete finite-model witnesses for
   `herbrand_closeEx_iff` and `herbrand_guarded_universal_exists`.
2. **Sharp KPT Round-Hierarchy & Interactive Play Witnesses**: concrete instantiations of
   `kpt_one_vs_two_separation` (zero-axiom `∅`), `kpt_round_hierarchy_strict` at `n = 2`,
   `kpt_strict_round_hierarchy` at `k = 0, 1, 2` over the fixed signature `orderLang`, a concrete
   computable step-by-step `playTranscript` execution of `chainWinningStrategy 1` against an
   adaptive adversary on `chainModelStructure 1` (`Fin 2`), honest-teacher equivalence
   (`winsIn_iff_forall_honest_teacherStrategy`), `StudentTeacherStrategy.pad`, and
   `winsIn_iff_of_equiv` across a non-identity isomorphism
   `(Fin 2, chainModelStructure 1) ≃[chainLang 1] (Bool, boolChainStructure)`.
3. **Concrete Conditional Arithmetic (`natCondArithStructure`), Single-Term Witnessing, and
   2-Round Strategy Witnesses**: exact ground evaluations of all 9 `CondArithFunc` operations and
   `CondArithRel.le` in `natCondArithStructure`, satisfaction of the finite 9-symbol, 16-axiom
   quantifier-free base theory `condArithTheory`
   (not Cook's `PV` or KPT's `PV₁`), an explicit 2-term Herbrand
   disjunction for the clamped-predecessor specification,
   an explicit single conditional term `condArithClampPredTerm` whose realization is verified via
   `condArithHasBooleanCondBasis`, concrete evaluations at `x = 0, 1, 5`, forward (`.mp`) and
   backward (`.mpr`) instantiations of `condArith_single_term_witnessing_iff`, and a concrete
   2-round `StudentTeacherStrategy condArithLang 2` witness exercising
   `kpt_student_teacher_witnessing_iff`.
4. **Exhaustive Scoped `#print axioms` Audit**: per-command `#guard_msgs` verification confirming
   every main public theorem depends solely on standard Lean axioms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open FirstOrder Language Cslib.Logic.FO

public section

namespace CslibFrontierTests.Logics.FirstOrder.KPTWitnessing

/-! ## Section 1: Universal Herbrand and Quantitative Width-Separation Witnesses -/

theorem witness_herbrand_width_zero :
    Theory.ModelsBoundedFormula.{0, 0, 0} (finConstDistinctTheory 0)
        (closeAll (Fin 0) (Formula.iExs Unit (distinctFromAllFormula 0))) ∧
      Theory.ModelsBoundedFormula.{0, 0, 0} (finConstDistinctTheory 0)
        (mvHerbrandDisjunction (distinctFromAllFormula 0)
          (fun c : Fin 1 => fun _ : Unit => finConstTerm (N := 0) c)) ∧
      ∀ (ts : Fin 0 → Unit → (finConstLang 0).Term (Fin 0)),
        ¬ Theory.ModelsBoundedFormula.{0, 0, 0} (finConstDistinctTheory 0)
            (mvHerbrandDisjunction (distinctFromAllFormula 0) ts) := by
  rcases herbrand_finConst_width_separation 0 with ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3 0 (le_refl 0)⟩

theorem witness_herbrand_width_one :
    Theory.ModelsBoundedFormula.{0, 0, 0} (finConstDistinctTheory 1)
        (closeAll (Fin 1) (Formula.iExs Unit (distinctFromAllFormula 1))) ∧
      Theory.ModelsBoundedFormula.{0, 0, 0} (finConstDistinctTheory 1)
        (mvHerbrandDisjunction (distinctFromAllFormula 1)
          (fun c : Fin 2 => fun _ : Unit => finConstTerm (N := 1) c)) ∧
      (∀ (ts : Fin 1 → Unit → (finConstLang 1).Term (Fin 1)),
        ¬ Theory.ModelsBoundedFormula.{0, 0, 0} (finConstDistinctTheory 1)
            (mvHerbrandDisjunction (distinctFromAllFormula 1) ts)) := by
  rcases herbrand_finConst_width_separation 1 with ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3 1 (le_refl 1)⟩

theorem witness_herbrand_width_two :
    Theory.ModelsBoundedFormula.{0, 0, 0} (finConstDistinctTheory 2)
        (mvHerbrandDisjunction (distinctFromAllFormula 2)
          (fun c : Fin 3 => fun _ : Unit => finConstTerm (N := 2) c)) ∧
      (∀ (ts : Fin 2 → Unit → (finConstLang 2).Term (Fin 2)),
        ¬ Theory.ModelsBoundedFormula.{0, 0, 0} (finConstDistinctTheory 2)
            (mvHerbrandDisjunction (distinctFromAllFormula 2) ts)) := by
  rcases herbrand_finConst_width_separation 2 with ⟨_, h2, h3⟩
  exact ⟨h2, h3 2 (le_refl 2)⟩

theorem witness_herbrand_closeEx_concrete :
    Theory.ModelsBoundedFormula.{0, 0, 0} (finConstDistinctTheory 1)
      (closeEx Unit
        ((Term.var () : (finConstLang 1).Term Unit).equal (finConstTerm (N := 1) 0))) := by
  have _ : (finConstDistinctTheory 1).IsUniversal := isUniversal_finConstDistinctTheory 1
  have _ : Nonempty ((finConstLang 1).Term Empty) := ⟨finConstTerm (N := 1) 0⟩
  have hqf : ((Term.var () : (finConstLang 1).Term Unit).equal (finConstTerm (N := 1) 0)).IsQF :=
    (BoundedFormula.IsAtomic.equal _ _).isQF
  refine (herbrand_closeEx_iff (finConstLang 1) (finConstDistinctTheory 1) Unit _ hqf).mpr ?_
  refine ⟨1, le_refl 1, fun _ _ => finConstTerm (N := 1) 0, ?_⟩
  rw [Theory.models_sentence_iff]
  intro M
  change Formula.Realize (Formula.iSup _) (default : Empty → M)
  rw [Formula.realize_iSup]
  refine ⟨0, ?_⟩
  rw [Formula.Realize, BoundedFormula.realize_subst]
  change Formula.Realize (Term.equal _ _) _
  rw [Formula.realize_equal]
  simp only [finConstTerm, Constants.term, Term.realize]
  congr 1
  exact Subsingleton.elim _ _

theorem witness_herbrand_guarded_concrete :
    Theory.ModelsBoundedFormula.{0, 0, 0} (finConstDistinctTheory 1)
      (closeAll Unit
        (((Term.var () : (finConstLang 1).Term Unit).equal (finConstTerm (N := 1) 0)).imp
          (Formula.iExs Unit
            ((Term.var (Sum.inl ()) : (finConstLang 1).Term (Unit ⊕ Unit)).equal
              (Term.var (Sum.inr ())))))) := by
  have _ : (finConstDistinctTheory 1).IsUniversal := isUniversal_finConstDistinctTheory 1
  have hχ : ((Term.var () : (finConstLang 1).Term Unit).equal (finConstTerm (N := 1) 0)).IsQF :=
    (BoundedFormula.IsAtomic.equal _ _).isQF
  have hφ : ((Term.var (Sum.inl ()) : (finConstLang 1).Term (Unit ⊕ Unit)).equal
      (Term.var (Sum.inr ()))).IsQF := (BoundedFormula.IsAtomic.equal _ _).isQF
  refine (herbrand_guarded_universal_exists (finConstLang 1) (finConstDistinctTheory 1)
    Unit Unit _ hχ _ hφ).mpr ?_
  refine ⟨1, le_refl 1, fun _ _ => finConstTerm (N := 1) 0, ?_⟩
  rw [Theory.models_sentence_iff]
  intro M
  rw [realize_closeAll]
  intro v
  refine Formula.realize_imp.mpr fun hv => ?_
  rw [Formula.realize_iSup]
  refine ⟨0, ?_⟩
  rw [Formula.Realize, BoundedFormula.realize_subst]
  change Formula.Realize (Term.equal _ _) _
  rw [Formula.realize_equal] at hv ⊢
  exact hv

/-! ## Section 2: KPT Round-Hierarchy, Adaptive Teachers, and Interactive Play Witnesses -/

theorem witness_kpt_one_vs_two :
    (chainFormula 1).IsQF ∧
    Theory.ModelsBoundedFormula.{0, 0, 0} (∅ : (chainLang 1).Theory)
      (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit (chainFormula 1)))) ∧
    (chainWinningStrategy 1).WinsOverTheory (∅ : (chainLang 1).Theory) (chainFormula 1) ∧
    (¬ ∃ S : StudentTeacherStrategy (chainLang 1) 1,
      S.WinsOverTheory (∅ : (chainLang 1).Theory) (chainFormula 1)) :=
  kpt_one_vs_two_separation

theorem witness_kpt_chain_hierarchy_two :
    (∃ S : StudentTeacherStrategy (chainLang 2) 3,
      S.WinsOverTheory (chainTheory 2) (chainFormula 2)) ∧
    (¬ ∃ S : StudentTeacherStrategy (chainLang 2) 2,
      S.WinsOverTheory (chainTheory 2) (chainFormula 2)) := by
  rcases kpt_round_hierarchy_strict 2 with ⟨_, _, _, h3, h2⟩
  exact ⟨h3, h2⟩

theorem witness_kpt_order_hierarchy_zero_one_two :
    ((∃ ts : ∀ i : Fin 1, orderLang.Term (Unit ⊕ Fin i.val),
        Theory.ModelsBoundedFormula.{0, 0, 0} (noChainTheory 1)
          (kptDisjunction minElemFormula ts)) ∧
      (∀ ts : ∀ i : Fin 0, orderLang.Term (Unit ⊕ Fin i.val),
        ¬ Theory.ModelsBoundedFormula.{0, 0, 0} (noChainTheory 1)
          (kptDisjunction minElemFormula ts))) ∧
    ((∃ ts : ∀ i : Fin 2, orderLang.Term (Unit ⊕ Fin i.val),
        Theory.ModelsBoundedFormula.{0, 0, 0} (noChainTheory 2)
          (kptDisjunction minElemFormula ts)) ∧
      (∀ ts : ∀ i : Fin 1, orderLang.Term (Unit ⊕ Fin i.val),
        ¬ Theory.ModelsBoundedFormula.{0, 0, 0} (noChainTheory 2)
          (kptDisjunction minElemFormula ts))) ∧
    ((∃ ts : ∀ i : Fin 3, orderLang.Term (Unit ⊕ Fin i.val),
        Theory.ModelsBoundedFormula.{0, 0, 0} (noChainTheory 3)
          (kptDisjunction minElemFormula ts)) ∧
      (∀ ts : ∀ i : Fin 2, orderLang.Term (Unit ⊕ Fin i.val),
        ¬ Theory.ModelsBoundedFormula.{0, 0, 0} (noChainTheory 3)
          (kptDisjunction minElemFormula ts))) := by
  rcases kpt_strict_round_hierarchy 0 with ⟨_, _, _, h0y, h0n⟩
  rcases kpt_strict_round_hierarchy 1 with ⟨_, _, _, h1y, h1n⟩
  rcases kpt_strict_round_hierarchy 2 with ⟨_, _, _, h2y, h2n⟩
  exact ⟨⟨h0y, h0n 0 (le_refl 0)⟩, ⟨h1y, h1n 1 (le_refl 1)⟩, ⟨h2y, h2n 2 (le_refl 2)⟩⟩

/-- Concrete adaptive Teacher on `Fin 2` (for `chainModelStructure 1`) responding `1` in round 0
(refuting the Student's initial proposal `x = 0`) and `0` in round 1. -/
def drinkerAdversary : TeacherStrategy (Fin 2) 2 where
  respond
    | ⟨0, _⟩, _, _, _ => 1
    | ⟨1, _⟩, _, _, _ => 0

theorem playTranscript_chainWinningStrategy_one :
    let _ : (chainLang 1).Structure (Fin 2) := chainModelStructure 1
    let tr := playTranscript (chainWinningStrategy 1) drinkerAdversary (0 : Fin 2)
    tr.student 0 = 0 ∧
    tr.teacher 0 = 1 ∧
    tr.student 1 = 1 ∧
    tr.teacher 1 = 0 ∧
    (chainFormula 1).Realize
      (Sum.elim (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => tr.student 1))
        (fun _ => tr.teacher 1)) := by
  let _ : (chainLang 1).Structure (Fin 2) := chainModelStructure 1
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [realize_chainFormula]
  intro j _
  change j.val < (1 : Fin 2).val
  have hj : j.val < 1 := j.isLt
  exact hj

theorem witness_chainWinningStrategy_honest_teacher :
    let _ : (chainLang 1).Structure (Fin 2) := chainModelStructure 1
    ∀ τ : TeacherStrategy (Fin 2) 2, τ.IsHonest (chainFormula 1) →
      ∀ x : Fin 2, ∃ i : Fin 2,
        (chainFormula 1).Realize
          (Sum.elim
            (Sum.elim (fun _ => x)
              (fun _ => (playTranscript (chainWinningStrategy 1) τ x).student i))
            (fun _ => (playTranscript (chainWinningStrategy 1) τ x).teacher i)) := by
  let _ : (chainLang 1).Structure (Fin 2) := chainModelStructure 1
  dsimp only
  intro τ hτ x
  have hmod : @Theory.Model (chainLang 1) (Fin 2) (chainModelStructure 1) (chainTheory 1) := by
    rw [chainTheory_one_eq_empty, Theory.model_iff]
    intro _ h
    exact False.elim h
  have hwin := chainWinningStrategy_winsOverTheory 1
    (@Theory.ModelType.of (chainLang 1) (chainTheory 1) (Fin 2)
      (chainModelStructure 1) hmod ⟨0⟩)
  exact (winsIn_iff_forall_honest_teacherStrategy (chainWinningStrategy 1)
    (chainFormula 1) (Fin 2)).mp hwin x τ hτ

/-- Concrete `chainLang 1`-structure on `Bool` interpreting `P_0(b) ↔ b = true`. -/
@[instance_reducible] def boolChainStructure : (chainLang 1).Structure Bool where
  funMap {_} f := PEmpty.elim f
  RelMap {l} r v :=
    match l, r, v with
    | 1, _, v => v 0 = true
    | 0, r, _ => PEmpty.elim r
    | _ + 2, r, _ => PEmpty.elim r

/-- Non-identity isomorphism between `(Fin 2, chainModelStructure 1)` and
`(Bool, boolChainStructure)` sending `0 ↦ false` and `1 ↦ true`. -/
def fin2EquivBoolChain :
    @FirstOrder.Language.Equiv (chainLang 1) (Fin 2) Bool
      (chainModelStructure 1) boolChainStructure :=
  let _ : (chainLang 1).Structure (Fin 2) := chainModelStructure 1
  let _ : (chainLang 1).Structure Bool := boolChainStructure
  { toFun := fun
      | ⟨0, _⟩ => false
      | ⟨1, _⟩ => true
    invFun := fun
      | false => 0
      | true => 1
    left_inv := fun
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    right_inv := fun
      | false => rfl
      | true => rfl
    map_fun' := fun {_} f => PEmpty.elim f
    map_rel' := fun {l} r x => by
      match l, r, x with
      | 0, r, _ => exact PEmpty.elim r
      | 1, j, x =>
          change (match x 0 with | ⟨0, _⟩ => false | ⟨1, _⟩ => true) = true ↔
            (j : Fin 1).val < (x 0).val
          have hj : (j : Fin 1).val = 0 := Nat.lt_one_iff.mp (j : Fin 1).isLt
          rw [hj]
          match x 0 with
          | ⟨0, _⟩ => exact ⟨Bool.noConfusion, fun h => False.elim (Nat.not_lt_zero 0 h)⟩
          | ⟨1, _⟩ => exact ⟨fun _ => Nat.zero_lt_one, fun _ => rfl⟩
      | _ + 2, r, _ => exact PEmpty.elim r }

theorem witness_strategy_pad_and_equiv :
    ((chainWinningStrategy 1).pad 4).WinsOverTheory
        (∅ : (chainLang 1).Theory) (chainFormula 1) ∧
    (@StudentTeacherStrategy.winsIn (chainLang 1) 2 (chainWinningStrategy 1)
        (chainFormula 1) (Fin 2) (chainModelStructure 1) ↔
      @StudentTeacherStrategy.winsIn (chainLang 1) 2 (chainWinningStrategy 1)
        (chainFormula 1) Bool boolChainStructure) := by
  refine ⟨?_, ?_⟩
  · rcases kpt_one_vs_two_separation with ⟨_, _, hwin, _⟩
    exact (chainWinningStrategy 1).winsOverTheory_pad (by decide : 2 ≤ 4)
      (∅ : (chainLang 1).Theory) (chainFormula 1) hwin
  · let _ : (chainLang 1).Structure (Fin 2) := chainModelStructure 1
    let _ : (chainLang 1).Structure Bool := boolChainStructure
    exact (chainWinningStrategy 1).winsIn_iff_of_equiv (chainFormula 1) fin2EquivBoolChain

/-! ## Section 3: Concrete Conditional Arithmetic, Single-Term, and 2-Round Strategy Witnesses -/

attribute [local instance] natCondArithStructure

theorem witness_condArithTheory_universal_and_nat_model :
    condArithTheory.IsUniversal ∧
      @Theory.Model condArithLang ℕ natCondArithStructure condArithTheory :=
  ⟨isUniversal_condArithTheory, natCondArithStructure_models_condArithTheory⟩

theorem witness_natCondArithStructure_ops :
    let v : Empty → ℕ := Empty.elim
    Term.realize v (condArithAdd (condArithSucc condArithOne) condArithOne) = 3 ∧
    Term.realize v (condArithMul (condArithSucc condArithOne)
      (condArithSucc (condArithSucc condArithOne))) = 6 ∧
    Term.realize v (condArithSub (condArithSucc (condArithSucc condArithOne)) condArithOne) = 2 ∧
    Term.realize v (condArithSub condArithOne (condArithSucc condArithOne)) = 0 ∧
    Term.realize v (condArithEqTest (condArithSucc condArithOne)
      (condArithAdd condArithOne condArithOne)) = 1 ∧
    Term.realize v (condArithEqTest condArithZero condArithOne) = 0 ∧
    Term.realize v (condArithLeTest condArithOne (condArithSucc condArithOne)) = 1 ∧
    Term.realize v (condArithLeTest (condArithSucc condArithOne) condArithOne) = 0 ∧
    Term.realize v (condArithCond condArithOne (condArithSucc condArithOne) condArithZero) = 2 ∧
    Term.realize v (condArithCond condArithZero (condArithSucc condArithOne) condArithOne) = 1 ∧
    (condArithLe condArithOne (condArithSucc condArithOne)).Realize v ∧
    ¬ (condArithLe (condArithSucc condArithOne) condArithOne).Realize v := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [realize_condArithLe]
    change (1 : ℕ) ≤ 2
    decide
  · rw [realize_condArithLe]
    change ¬ (2 : ℕ) ≤ 1
    decide

def condArithClampPredFormula : condArithLang.Formula (Unit ⊕ Unit) :=
  let vx : condArithLang.Term (Unit ⊕ Unit) := Term.var (Sum.inl ())
  let vy : condArithLang.Term (Unit ⊕ Unit) := Term.var (Sum.inr ())
  (condArithLe vx condArithOne ⊓ Term.equal vy condArithOne) ⊔
    (BoundedFormula.not (condArithLe vx condArithOne) ⊓
      Term.equal vy (condArithSub vx condArithOne))

def condArithClampPredTerm : condArithLang.Term Unit :=
  condArithCond (condArithLeTest (Term.var ()) condArithOne) condArithOne
    (condArithSub (Term.var ()) condArithOne)

theorem isQF_condArithClampPredFormula : condArithClampPredFormula.IsQF :=
  (((BoundedFormula.IsAtomic.rel _ _).isQF).inf ((BoundedFormula.IsAtomic.equal _ _).isQF)).sup
    (((BoundedFormula.IsAtomic.rel _ _).isQF).not.inf ((BoundedFormula.IsAtomic.equal _ _).isQF))

theorem realize_condArithSub_local {M : Type} [condArithLang.Structure M] {α : Type}
    (v : α → M) (t₁ t₂ : condArithLang.Term α) :
    Term.realize v (condArithSub t₁ t₂) =
      Structure.funMap (L := condArithLang) CondArithFunc.sub ![t₁.realize v, t₂.realize v] := by
  change Structure.funMap (L := condArithLang) CondArithFunc.sub
    (fun i => Term.realize v (![t₁, t₂] i)) = _
  congr 1
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

theorem witness_condArithClampPred_herbrand :
    Theory.ModelsBoundedFormula.{0, 0, 0} condArithTheory
      (herbrandDisjunction condArithClampPredFormula
        ![condArithOne, condArithSub (Term.var ()) condArithOne]) := by
  rw [Theory.models_sentence_iff]
  intro M
  rw [realize_herbrandDisjunction]
  intro x
  by_cases hle :
      Structure.RelMap (L := condArithLang) CondArithRel.le
        ![x, Term.realize (fun _ : Unit => x) condArithOne]
  · refine ⟨0, ?_⟩
    unfold condArithClampPredFormula
    rw [Formula.realize_sup, Formula.realize_inf, realize_condArithLe, Formula.realize_equal]
    left
    refine ⟨?_, ?_⟩
    · simp only [Term.realize_var, Sum.elim_inl]
      rw [realize_condArithOne]
      rw [realize_condArithOne] at hle
      exact hle
    · simp only [Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero]
      rw [realize_condArithOne, realize_condArithOne]
  · refine ⟨1, ?_⟩
    unfold condArithClampPredFormula
    rw [Formula.realize_sup]
    right
    rw [Formula.realize_inf, Formula.realize_not, realize_condArithLe, Formula.realize_equal]
    refine ⟨?_, ?_⟩
    · simp only [Term.realize_var, Sum.elim_inl]
      rw [realize_condArithOne]
      rw [realize_condArithOne] at hle
      exact hle
    · simp only [Term.realize_var, Sum.elim_inr, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [realize_condArithSub_local, realize_condArithSub_local]
      simp only [Term.realize_var, Sum.elim_inl]
      congr 1
      funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rw [realize_condArithOne, realize_condArithOne]

theorem witness_condArith_single_cond_term :
    Theory.ModelsBoundedFormula.{0, 0, 0} condArithTheory
      (closeAll Unit
        (condArithClampPredFormula.subst
          (Sum.elim (fun _ => Term.var ()) (fun _ => condArithClampPredTerm)))) := by
  let B : HasBooleanCondBasis condArithLang condArithTheory :=
    condArithHasBooleanCondBasis condArithTheory (Set.Subset.refl _)
  rw [Theory.models_sentence_iff]
  intro M
  rw [realize_closeAll]
  intro v
  rw [Formula.Realize, BoundedFormula.realize_subst]
  change condArithClampPredFormula.Realize
    (fun a =>
      Term.realize v (Sum.elim (fun _ => Term.var ()) (fun _ => condArithClampPredTerm) a))
  have hleChar := B.realize_relChar_ne_zero CondArithRel.le ![Term.var (), condArithOne] M v
  have hpair :
      (fun i : Fin 2 => (![(Term.var () : condArithLang.Term Unit), condArithOne] i).realize v) =
        ![v (), Term.realize v condArithOne] := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  rw [hpair] at hleChar
  by_cases hle :
      Structure.RelMap (L := condArithLang) CondArithRel.le ![v (), Term.realize v condArithOne]
  · have hc : (condArithLeTest (Term.var ()) condArithOne).realize v ≠
        (condArithZero : condArithLang.Term Empty).realize (Empty.elim : Empty → M) :=
      hleChar.mpr hle
    have hval : condArithClampPredTerm.realize v = Term.realize v condArithOne :=
      B.realize_condOp_ne_zero (condArithLeTest (Term.var ()) condArithOne) condArithOne
        (condArithSub (Term.var ()) condArithOne) M v hc
    unfold condArithClampPredFormula
    rw [Formula.realize_sup, Formula.realize_inf, realize_condArithLe, Formula.realize_equal]
    left
    refine ⟨?_, ?_⟩
    · simp only [Term.realize_var, Sum.elim_inl]
      rw [realize_condArithOne]
      rw [realize_condArithOne] at hle
      exact hle
    · simp only [Term.realize_var, Sum.elim_inr]
      rw [hval, realize_condArithOne, realize_condArithOne]
  · have hc : (condArithLeTest (Term.var ()) condArithOne).realize v =
        (condArithZero : condArithLang.Term Empty).realize (Empty.elim : Empty → M) := by
      by_contra hne
      exact hle (hleChar.mp hne)
    have hval :
        condArithClampPredTerm.realize v =
          Term.realize v (condArithSub (Term.var ()) condArithOne) :=
      B.realize_condOp_zero (condArithLeTest (Term.var ()) condArithOne) condArithOne
        (condArithSub (Term.var ()) condArithOne) M v hc
    unfold condArithClampPredFormula
    rw [Formula.realize_sup]
    right
    rw [Formula.realize_inf, Formula.realize_not, realize_condArithLe, Formula.realize_equal]
    refine ⟨?_, ?_⟩
    · simp only [Term.realize_var, Sum.elim_inl]
      rw [realize_condArithOne]
      rw [realize_condArithOne] at hle
      exact hle
    · simp only [Term.realize_var, Sum.elim_inr]
      rw [hval, realize_condArithSub_local, realize_condArithSub_local]
      simp only [Term.realize_var, Sum.elim_inl]
      congr 1
      funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rw [realize_condArithOne, realize_condArithOne]

theorem witness_condArithClampPred_nat_eval :
    Term.realize (fun _ : Unit => (0 : ℕ)) condArithClampPredTerm = 1 ∧
    Term.realize (fun _ : Unit => (1 : ℕ)) condArithClampPredTerm = 1 ∧
    Term.realize (fun _ : Unit => (5 : ℕ)) condArithClampPredTerm = 4 :=
  ⟨rfl, rfl, rfl⟩

theorem witness_condArith_single_term_iff_instantiation :
    Theory.ModelsBoundedFormula.{0, 0, 0} condArithTheory
      (closeAll Unit (Formula.iExs Unit condArithClampPredFormula)) := by
  have _ : condArithTheory.IsUniversal := isUniversal_condArithTheory
  exact (condArith_single_term_witnessing_iff condArithTheory (Set.Subset.refl _)
    condArithClampPredFormula isQF_condArithClampPredFormula).mpr
    ⟨condArithClampPredTerm, witness_condArith_single_cond_term⟩

theorem witness_condArith_single_term_iff_mp :
    ∃ t : condArithLang.Term Unit,
      Theory.ModelsBoundedFormula.{0, 0, 0} condArithTheory
        (closeAll Unit
          (condArithClampPredFormula.subst
            (Sum.elim (fun _ => Term.var ()) (fun _ => t)))) := by
  have _ : condArithTheory.IsUniversal := isUniversal_condArithTheory
  have hEnt : Theory.ModelsBoundedFormula.{0, 0, 0} condArithTheory
      (closeAll Unit (Formula.iExs Unit condArithClampPredFormula)) := by
    rw [Theory.models_sentence_iff]
    intro M
    rw [realize_closeAll]
    intro x
    rw [Formula.realize_iExs]
    by_cases hle :
        Structure.RelMap (L := condArithLang) CondArithRel.le
          ![x (), Term.realize x condArithOne]
    · refine ⟨fun _ => Term.realize x condArithOne, ?_⟩
      unfold condArithClampPredFormula
      rw [Formula.realize_sup, Formula.realize_inf, realize_condArithLe, Formula.realize_equal]
      left
      refine ⟨?_, ?_⟩
      · simp only [Term.realize_var, Sum.elim_inl]
        rw [realize_condArithOne]
        rw [realize_condArithOne] at hle
        exact hle
      · simp only [Term.realize_var, Sum.elim_inr]
        rw [realize_condArithOne, realize_condArithOne]
    · refine ⟨fun _ => Term.realize x (condArithSub (Term.var ()) condArithOne), ?_⟩
      unfold condArithClampPredFormula
      rw [Formula.realize_sup]
      right
      rw [Formula.realize_inf, Formula.realize_not, realize_condArithLe, Formula.realize_equal]
      refine ⟨?_, ?_⟩
      · simp only [Term.realize_var, Sum.elim_inl]
        rw [realize_condArithOne]
        rw [realize_condArithOne] at hle
        exact hle
      · simp only [Term.realize_var, Sum.elim_inr]
        rw [realize_condArithSub_local, realize_condArithSub_local]
        simp only [Term.realize_var, Sum.elim_inl]
        congr 1
        funext i
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rw [realize_condArithOne, realize_condArithOne]
  exact (condArith_single_term_witnessing_iff condArithTheory (Set.Subset.refl _)
    condArithClampPredFormula isQF_condArithClampPredFormula).mp hEnt

def condArithDrinkerLeFormula : condArithLang.Formula ((Unit ⊕ Unit) ⊕ Unit) :=
  let vx : condArithLang.Term ((Unit ⊕ Unit) ⊕ Unit) := Term.var (Sum.inl (Sum.inl ()))
  let vy : condArithLang.Term ((Unit ⊕ Unit) ⊕ Unit) := Term.var (Sum.inl (Sum.inr ()))
  let vz : condArithLang.Term ((Unit ⊕ Unit) ⊕ Unit) := Term.var (Sum.inr ())
  BoundedFormula.imp (condArithLe vx vy) (condArithLe vx vz)

theorem isQF_condArithDrinkerLeFormula : condArithDrinkerLeFormula.IsQF :=
  ((BoundedFormula.IsAtomic.rel _ _).isQF).imp ((BoundedFormula.IsAtomic.rel _ _).isQF)

def condArithTwoRoundStrategy : StudentTeacherStrategy condArithLang 2 where
  roundTerm
    | ⟨0, _⟩ => Term.var (Sum.inl ())
    | ⟨1, _⟩ => Term.var (Sum.inr ⟨0, Nat.zero_lt_one⟩)

theorem witness_condArithTwoRound_wins :
    condArithTwoRoundStrategy.WinsOverTheory condArithTheory condArithDrinkerLeFormula := by
  intro M x zs
  by_cases h0 : Structure.RelMap (L := condArithLang) CondArithRel.le ![x, zs 0]
  · refine ⟨0, ?_⟩
    unfold condArithDrinkerLeFormula
    rw [Formula.realize_imp, realize_condArithLe, realize_condArithLe]
    intro _
    exact h0
  · refine ⟨1, ?_⟩
    unfold condArithDrinkerLeFormula
    rw [Formula.realize_imp, realize_condArithLe, realize_condArithLe]
    simp only [Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      StudentTeacherStrategy.evalRound, condArithTwoRoundStrategy]
    intro hle
    exact False.elim (h0 hle)

theorem witness_condArith_kpt_iff_instantiation :
    Theory.ModelsBoundedFormula.{0, 0, 0} condArithTheory
      (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit condArithDrinkerLeFormula))) := by
  have _ : condArithTheory.IsUniversal := isUniversal_condArithTheory
  exact (kpt_student_teacher_witnessing_iff condArithLang condArithTheory
    condArithDrinkerLeFormula isQF_condArithDrinkerLeFormula).mpr
    ⟨2, by decide, condArithTwoRoundStrategy, witness_condArithTwoRound_wins⟩

end CslibFrontierTests.Logics.FirstOrder.KPTWitnessing
