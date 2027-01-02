/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.Defs
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.DerivRank
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.Generator
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.Hardness
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.OneSparse
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.WhiteBox
public import Mathlib.Algebra.Field.ZMod

/-!
# Concrete witnesses for `ReadOnceFormula`

Instantiates the main theorems of
`CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/ReadOnceFormula/` on concrete finite
witnesses over `ZMod 2`, `ZMod 3`, `ZMod 5`, and `ZMod 17`, and checks `n = 2` tightness of
`0`-justified sum representations.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula

open Cslib.Circuits Cslib.Circuits.Arithmetic Finset MvPolynomial

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private abbrev mkAdd {F : Type*} {n : ℕ} (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    Formula (arithSignature F) n :=
  Formula.gate₂ (σ := arithSignature F) .add rfl Φ₁ Φ₂

private abbrev mkMul {F : Type*} {n : ℕ} (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    Formula (arithSignature F) n :=
  Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₁ Φ₂

/-! ### 1. Balanced & caterpillar `svRank`, `deriv`, and `svGenerator` witnesses (`ZMod 17`) -/

/-- Balanced 4-variable read-once formula `(x₀ + x₁) * (x₂ + x₃)` over `ZMod 17` has
`svRank = 3`, `2 ^ (3 - 1) ≤ 4`, and `deriv 0` has rank `2 ≤ 3`. -/
theorem witness_balanced_svRank_deriv :
    let x : Fin 4 → Formula (arithSignature (ZMod 17)) 4 := fun i => .input i
    let Φ : Formula (arithSignature (ZMod 17)) 4 :=
      Formula.gate₂ .mul rfl (Formula.gate₂ .add rfl (x 0) (x 1))
        (Formula.gate₂ .add rfl (x 2) (x 3))
    Φ.IsReadOnce ∧
      Φ.svRank = 3 ∧
      2 ^ (Φ.svRank - 1) ≤ Φ.varSupport.card ∧
      (Φ.deriv 0).IsReadOnce ∧
      (Φ.deriv 0).svRank = 2 ∧
      (Φ.deriv 0).svRank ≤ Φ.svRank ∧
      (Φ.deriv 0).arithPoly = X 2 + X 3 := by
  intro x Φ
  have h01 : Disjoint (x 0).varSupport (x 1).varSupport := by
    simp [x, Formula.varSupport]
  have h23 : Disjoint (x 2).varSupport (x 3).varSupport := by
    simp [x, Formula.varSupport]
  have h01_ro : (mkAdd (x 0) (x 1)).IsReadOnce :=
    (Formula.isReadOnce_add_iff _ _).mpr ⟨h01, trivial, trivial⟩
  have h23_ro : (mkAdd (x 2) (x 3)).IsReadOnce :=
    (Formula.isReadOnce_add_iff _ _).mpr ⟨h23, trivial, trivial⟩
  have hdisj : Disjoint (mkAdd (x 0) (x 1)).varSupport (mkAdd (x 2) (x 3)).varSupport := by
    rw [mkAdd, mkAdd, Formula.varSupport_gate₂, Formula.varSupport_gate₂]
    simp [x, Formula.varSupport, Finset.disjoint_left]
  have hRO : Φ.IsReadOnce := (Formula.isReadOnce_mul_iff _ _).mpr ⟨hdisj, h01_ro, h23_ro⟩
  have hrk : Φ.svRank = 3 := by
    have h0_rk : (x 0).svRank = 1 := Formula.svRank_input 0
    have h1_rk : (x 1).svRank = 1 := Formula.svRank_input 1
    have h2_rk : (x 2).svRank = 1 := Formula.svRank_input 2
    have h3_rk : (x 3).svRank = 1 := Formula.svRank_input 3
    have h01_rk : (mkAdd (x 0) (x 1)).svRank = 2 := by
      rw [mkAdd, Formula.svRank_add]
      simp [x, Formula.varSupport, h0_rk, h1_rk]
    have h23_rk : (mkAdd (x 2) (x 3)).svRank = 2 := by
      rw [mkAdd, Formula.svRank_add]
      simp [x, Formula.varSupport, h2_rk, h3_rk]
    rw [show Φ = mkMul (mkAdd (x 0) (x 1)) (mkAdd (x 2) (x 3)) from rfl, mkMul, Formula.svRank_mul]
    have hne01 : (mkAdd (x 0) (x 1)).varSupport ≠ ∅ := by
      rw [mkAdd, Formula.varSupport_gate₂]
      simp [x, Formula.varSupport]
    have hne23 : (mkAdd (x 2) (x 3)).varSupport ≠ ∅ := by
      rw [mkAdd, Formula.varSupport_gate₂]
      simp [x, Formula.varSupport]
    rw [ite_eq_right hne01, ite_eq_right hne23, h01_rk, h23_rk, ite_eq_left rfl]
  have hderiv_rk : (Φ.deriv 0).svRank = 2 := by
    have h2_rk : (x 2).svRank = 1 := Formula.svRank_input 2
    have h3_rk : (x 3).svRank = 1 := Formula.svRank_input 3
    have h23_rk : (mkAdd (x 2) (x 3)).svRank = 2 := by
      rw [mkAdd, Formula.svRank_add]
      simp [x, Formula.varSupport, h2_rk, h3_rk]
    rw [show Φ = mkMul (mkAdd (x 0) (x 1)) (mkAdd (x 2) (x 3)) from rfl, mkMul, Formula.deriv_mul]
    have h0in01 : (0 : Fin 4) ∈ (mkAdd (x 0) (x 1)).varSupport := by
      rw [mkAdd, Formula.varSupport_gate₂]
      simp [x, Formula.varSupport]
    simp only [h0in01, ↓reduceIte]
    rw [mkAdd, Formula.deriv_add]
    have h0in0 : (0 : Fin 4) ∈ (x 0).varSupport := by simp [x, Formula.varSupport]
    simp only [h0in0, ↓reduceIte]
    rw [show x 0 = Formula.input 0 from rfl, Formula.deriv_input, Formula.svRank_mul]
    simp [Formula.varSupport, supportInterpretation, h23_rk]
  refine ⟨hRO, hrk, Formula.two_pow_sub_one_le_card_varSupport hRO (by
    dsimp only [Φ]
    rw [Formula.varSupport_gate₂, Formula.varSupport_gate₂]
    simp [x, Formula.varSupport]),
    hRO.deriv 0, hderiv_rk, Formula.svRank_deriv_le 0 hRO, ?_⟩
  rw [Formula.arithPoly_deriv 0 hRO]
  simp [Φ, x, Formula.arithPoly, Formula.gate₂, arithInterpretationWith]

/-- Shifted 3-variable caterpillar ROF `(x₀ + 1) * ((x₁ + 1) * (x₂ + 1)) - 1` over `ZMod 17`
has `svRank = 2` and is hit by both bounded-rank and uniform `svGrid` on `S_y` (`# = 4`) and
`S_z` (`# = 7`). -/
theorem witness_caterpillar_svGrid :
    let α : Fin 3 ↪ ZMod 17 :=
      ⟨fun i => (i.val : ZMod 17), fun a b hab => Fin.ext (by
        fin_cases a <;> fin_cases b <;> revert hab <;> decide)⟩
    let S_y : Finset (ZMod 17) := {0, 1, 2, 3}
    let S_z : Finset (ZMod 17) := {0, 1, 2, 3, 4, 5, 6}
    let cnst (c : ZMod 17) : Formula (arithSignature (ZMod 17)) 3 :=
      Formula.gate (ArithOp.const c) Fin.elim0
    let term (i : Fin 3) : Formula (arithSignature (ZMod 17)) 3 :=
      Formula.gate₂ .add rfl (Formula.input i) (cnst 1)
    let Φ : Formula (arithSignature (ZMod 17)) 3 :=
      Formula.gate₂ .mul rfl (term 0) (Formula.gate₂ .mul rfl (term 1) (term 2))
    Φ.IsReadOnce ∧
      Φ.svRank = 2 ∧
      MvPolynomial.aeval (svGenerator α Φ.svRank) (Φ.arithPoly + C (-1 : ZMod 17)) ≠ 0 ∧
      (svGrid α 2 S_y S_z).card ≤ (4 * 7) ^ 2 ∧
      (∃ pt ∈ svGrid α 2 S_y S_z, MvPolynomial.eval pt (Φ.arithPoly + C (-1 : ZMod 17)) ≠ 0) ∧
      ∃ pt ∈ svGrid α (Nat.log 2 3 + 1) S_y S_z,
        MvPolynomial.eval pt (Φ.arithPoly + C (-1 : ZMod 17)) ≠ 0 := by
  intro α S_y S_z cnst term Φ
  have hcnst_supp (c : ZMod 17) : (cnst c).varSupport = ∅ := by
    simp [cnst, Formula.varSupport, supportInterpretation]
  have hterm_ro (i : Fin 3) : (term i).IsReadOnce :=
    (Formula.isReadOnce_add_iff _ _).mpr ⟨by simp [hcnst_supp], trivial,
      Formula.isReadOnce_const 1 Fin.elim0⟩
  have hterm_supp (i : Fin 3) : (term i).varSupport = {i} := by
    dsimp only [term]
    rw [Formula.varSupport_gate₂, hcnst_supp]
    simp [Formula.varSupport]
  have h12_ro : (mkMul (term 1) (term 2)).IsReadOnce :=
    (Formula.isReadOnce_mul_iff _ _).mpr ⟨by simp [hterm_supp], hterm_ro 1, hterm_ro 2⟩
  have h012_disj : Disjoint (term 0).varSupport (mkMul (term 1) (term 2)).varSupport := by
    rw [hterm_supp, mkMul, Formula.varSupport_gate₂]
    simp [hterm_supp]
  have hRO : Φ.IsReadOnce := (Formula.isReadOnce_mul_iff _ _).mpr ⟨h012_disj, hterm_ro 0, h12_ro⟩
  have hterm_rk (i : Fin 3) : (term i).svRank = 1 := by
    rw [show term i = mkAdd (Formula.input i) (cnst 1) from rfl, mkAdd, Formula.svRank_add]
    have h0 : (Formula.input i : Formula (arithSignature (ZMod 17)) 3).varSupport ≠ ∅ := by
      simp [Formula.varSupport]
    rw [ite_eq_right h0, ite_eq_left (hcnst_supp 1), Formula.svRank_input]
  have h12_rk : (mkMul (term 1) (term 2)).svRank = 2 := by
    rw [mkMul, Formula.svRank_mul]
    have h1 : (term 1).varSupport ≠ ∅ := by simp [hterm_supp]
    have h2 : (term 2).varSupport ≠ ∅ := by simp [hterm_supp]
    rw [ite_eq_right h1, ite_eq_right h2, hterm_rk 1, hterm_rk 2, ite_eq_left rfl]
  have hΦ_rk : Φ.svRank = 2 := by
    rw [show Φ = mkMul (term 0) (mkMul (term 1) (term 2)) from rfl, mkMul, Formula.svRank_mul]
    have h0 : (term 0).varSupport ≠ ∅ := by simp [hterm_supp]
    have h12 : (mkMul (term 1) (term 2)).varSupport ≠ ∅ := by
      rw [mkMul, Formula.varSupport_gate₂]
      simp [hterm_supp]
    rw [ite_eq_right h0, ite_eq_right h12, hterm_rk 0, h12_rk, ite_eq_right (by decide)]
    decide
  have hSy : 3 + 1 ≤ S_y.card := by decide
  have hSz : 3 * (3 - 1) + 1 ≤ S_z.card := by decide
  have hcard_y : S_y.card = 4 := by decide
  have hcard_z : S_z.card = 7 := by decide
  have hne : Φ.arithPoly + C (-1 : ZMod 17) ≠ 0 := by
    intro hz
    have hev := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → ZMod 17)) hz
    simp only [map_add, map_mul, map_zero, eval_X, eval_C, Φ, term, cnst, Formula.arithPoly,
      Formula.gate₂, Fin.cast_refl, id_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Formula.eval_gate, Formula.eval_input,
      arithInterpretationWith_mul, arithInterpretationWith_add,
      arithInterpretationWith_const] at hev
    exact (by decide : (1 + 1 : ZMod 17) * ((0 + 1) * (0 + 1)) + -1 ≠ 0) hev
  have hgen := aeval_svGenerator_ne_zero α Φ (-1 : ZMod 17) hRO hne
  have hhit := isHittingSet_svGrid_boundedRank α 2 hSy hSz
    (Φ.arithPoly + C (-1 : ZMod 17)) ⟨Φ, -1, hRO, hΦ_rk.le, rfl⟩ hne
  have hhit_log := isHittingSet_svGrid α hSy hSz
    (Φ.arithPoly + C (-1 : ZMod 17)) ⟨Φ, -1, hRO, rfl⟩ hne
  refine ⟨hRO, hΦ_rk, hgen, ?_, hhit, hhit_log⟩
  simpa [hcard_y, hcard_z] using card_svGrid_le α 2 S_y S_z

/-! ### 2. All-field `(n + 1)`-point `1`-sparse hitting set over `ZMod 2` -/

/-- Over `ZMod 2`, `((x₀ + 1) * (x₁ + 1)) * (x₂ + 1) + 1` is `0`-justified, vanishes at `0`,
and is nonzero, so `isHittingSet_oneSparseSet_zeroJustified` hits it inside
`oneSparseSet (ZMod 2) 3` of cardinality `4`. -/
theorem witness_oneSparseSet_zmod2 :
    let cnst (c : ZMod 2) : Formula (arithSignature (ZMod 2)) 3 :=
      Formula.gate (ArithOp.const c) Fin.elim0
    let term (i : Fin 3) : Formula (arithSignature (ZMod 2)) 3 :=
      Formula.gate₂ .add rfl (Formula.input i) (cnst 1)
    let Φ : Formula (arithSignature (ZMod 2)) 3 :=
      Formula.gate₂ .mul rfl (Formula.gate₂ .mul rfl (term 0) (term 1)) (term 2)
    Φ.IsReadOnce ∧
      Φ.IsZeroJustified ∧
      (oneSparseSet (ZMod 2) 3).card = 4 ∧
      ∃ pt ∈ oneSparseSet (ZMod 2) 3, MvPolynomial.eval pt (Φ.arithPoly + C (1 : ZMod 2)) ≠ 0 := by
  intro cnst term Φ
  have hcnst_supp (c : ZMod 2) : (cnst c).varSupport = ∅ := by
    simp [cnst, Formula.varSupport, supportInterpretation]
  have hterm_ro (i : Fin 3) : (term i).IsReadOnce :=
    (Formula.isReadOnce_add_iff _ _).mpr ⟨by simp [hcnst_supp], trivial,
      Formula.isReadOnce_const 1 Fin.elim0⟩
  have hterm_supp (i : Fin 3) : (term i).varSupport = {i} := by
    dsimp only [term]
    rw [Formula.varSupport_gate₂, hcnst_supp]
    simp [Formula.varSupport]
  have hterm_zj (i : Fin 3) : (term i).IsZeroJustified :=
    (Formula.isZeroJustified_add_iff _ _).mpr ⟨Formula.isZeroJustified_input i,
      Formula.isZeroJustified_const 1 Fin.elim0⟩
  have hterm_eval0 (i : Fin 3) : (term i).arithPoly.eval 0 ≠ 0 := by
    simp only [term, cnst, Formula.arithPoly, Formula.gate₂, Fin.cast_refl, id_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Formula.eval_gate, Formula.eval_input,
      arithInterpretationWith_add, arithInterpretationWith_const, map_add, eval_X, eval_C,
      Pi.zero_apply, zero_add]
    exact one_ne_zero
  have h01_ro : (mkMul (term 0) (term 1)).IsReadOnce :=
    (Formula.isReadOnce_mul_iff _ _).mpr ⟨by simp [hterm_supp], hterm_ro 0, hterm_ro 1⟩
  have h01_zj : (mkMul (term 0) (term 1)).IsZeroJustified :=
    (Formula.isZeroJustified_mul_iff _ _).mpr ⟨hterm_eval0 0, hterm_eval0 1,
      hterm_zj 0, hterm_zj 1⟩
  have h01_eval0 : (mkMul (term 0) (term 1)).arithPoly.eval 0 ≠ 0 := by
    simp only [mkMul, Formula.arithPoly, Formula.gate₂, Fin.cast_refl, id_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Formula.eval_gate, arithInterpretationWith_mul,
      map_mul]
    exact mul_ne_zero (hterm_eval0 0) (hterm_eval0 1)
  have hRO : Φ.IsReadOnce := (Formula.isReadOnce_mul_iff _ _).mpr ⟨by
    rw [Formula.varSupport_gate₂]
    simp [hterm_supp], h01_ro, hterm_ro 2⟩
  have hzj : Φ.IsZeroJustified :=
    (Formula.isZeroJustified_mul_iff _ _).mpr ⟨h01_eval0, hterm_eval0 2, h01_zj, hterm_zj 2⟩
  have hne : Φ.arithPoly + C (1 : ZMod 2) ≠ 0 := by
    intro hz
    have hev := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → ZMod 2)) hz
    simp only [map_add, map_mul, map_zero, eval_X, eval_C, Φ, term, cnst, Formula.arithPoly,
      Formula.gate₂, Fin.cast_refl, id_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Formula.eval_gate, Formula.eval_input,
      arithInterpretationWith_mul, arithInterpretationWith_add,
      arithInterpretationWith_const] at hev
    exact (by decide : (1 + 1 : ZMod 2) * (0 + 1) * (0 + 1) + 1 ≠ 0) hev
  exact ⟨hRO, hzj, card_oneSparseSet_eq (ZMod 2) 3,
    isHittingSet_oneSparseSet_zeroJustified (Φ.arithPoly + C (1 : ZMod 2))
      ⟨Φ, 1, hRO, hzj, rfl⟩ hne⟩

/-! ### 3. White-box `simplifyConst` & `isZero` checks (`ZMod 3`) -/

/-- Over `ZMod 3`, `(x₀ * 0) + (x₁ * 0)` tests `isZero = true`, `(x₀ * 0) + 1` evaluates to
`some 1`, and `x₀ + x₁` evaluates to `none`. -/
theorem witness_simplifyConst_isZero_zmod3 :
    let cnst (c : ZMod 3) : Formula (arithSignature (ZMod 3)) 2 :=
      Formula.gate (ArithOp.const c) Fin.elim0
    let Φ₀ : Formula (arithSignature (ZMod 3)) 2 :=
      Formula.gate₂ .add rfl (Formula.gate₂ .mul rfl (Formula.input 0) (cnst 0))
        (Formula.gate₂ .mul rfl (Formula.input 1) (cnst 0))
    let Φ₁ : Formula (arithSignature (ZMod 3)) 2 :=
      Formula.gate₂ .add rfl (Formula.gate₂ .mul rfl (Formula.input 0) (cnst 0)) (cnst 1)
    let Φ₂ : Formula (arithSignature (ZMod 3)) 2 :=
      Formula.gate₂ .add rfl (Formula.input 0) (Formula.input 1)
    Φ₀.isZero = true ∧ Φ₀.arithPoly = 0 ∧
      Φ₁.simplifyConst = some 1 ∧ Φ₁.isZero = false ∧
      Φ₂.simplifyConst = none ∧ Φ₂.arithPoly ≠ 0 := by
  intro cnst Φ₀ Φ₁ Φ₂
  have hcnst_supp (c : ZMod 3) : (cnst c).varSupport = ∅ := by
    simp [cnst, Formula.varSupport, supportInterpretation]
  have hRO₀ : Φ₀.IsReadOnce := by
    refine (Formula.isReadOnce_add_iff _ _).mpr
      ⟨by rw [Formula.varSupport_gate₂, Formula.varSupport_gate₂, hcnst_supp]
          simp [Formula.varSupport],
      (Formula.isReadOnce_mul_iff _ _).mpr ⟨by simp [hcnst_supp], trivial,
        Formula.isReadOnce_const 0 Fin.elim0⟩,
      (Formula.isReadOnce_mul_iff _ _).mpr ⟨by simp [hcnst_supp], trivial,
        Formula.isReadOnce_const 0 Fin.elim0⟩⟩
  have hz₀ : Φ₀.isZero = true := by
    dsimp only [Φ₀, cnst]
    rw [Formula.isZero_eq, Formula.simplifyConst_add, Formula.simplifyConst_mul,
      Formula.simplifyConst_mul]
    simp [Formula.simplifyConst_const, Formula.simplifyConst_input]
  have hs₁ : Φ₁.simplifyConst = some 1 := by
    dsimp only [Φ₁, cnst]
    rw [Formula.simplifyConst_add, Formula.simplifyConst_mul]
    simp [Formula.simplifyConst_const, Formula.simplifyConst_input]
  have hz₁ : Φ₁.isZero = false := by
    rw [Formula.isZero_eq, hs₁]
    exact (by decide : ((some (1 : ZMod 3)) == some 0) = false)
  have hs₂ : Φ₂.simplifyConst = none := by
    rw [Formula.simplifyConst_add, Formula.simplifyConst_input, Formula.simplifyConst_input]
  have hne₂ : Φ₂.arithPoly ≠ 0 := by
    intro hz
    have hev := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ZMod 3)) hz
    simp only [map_add, map_zero, eval_X, Φ₂, Formula.arithPoly, Formula.gate₂,
      Fin.cast_refl, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Formula.eval_gate,
      Formula.eval_input, arithInterpretationWith_add] at hev
    exact (by decide : (1 + 0 : ZMod 3) ≠ 0) hev
  exact ⟨hz₀, (Formula.isZero_eq_true_iff hRO₀).mp hz₀, hs₁, hz₁, hs₂, hne₂⟩

/-! ### 4. Tightness witness at `n = 2` for `0`-justified sum representations -/

/-- At `n = 2` over `ZMod 5`, `X 0 * X 1` IS a sum of two `0`-justified read-once formulas:
`(x₀ + 1) * (x₁ + 1) + (-1) * (x₀ + x₁ + 1) = x₀ * x₁`. -/
theorem witness_monomial_two_tight_zmod5 :
    let cnst (c : ZMod 5) : Formula (arithSignature (ZMod 5)) 2 :=
      Formula.gate (ArithOp.const c) Fin.elim0
    let Φ₁ : Formula (arithSignature (ZMod 5)) 2 :=
      Formula.gate₂ .mul rfl (Formula.gate₂ .add rfl (Formula.input 0) (cnst 1))
        (Formula.gate₂ .add rfl (Formula.input 1) (cnst 1))
    let Φ₂ : Formula (arithSignature (ZMod 5)) 2 :=
      Formula.gate₂ .mul rfl (cnst (-1))
        (Formula.gate₂ .add rfl (Formula.gate₂ .add rfl (Formula.input 0) (Formula.input 1))
          (cnst 1))
    Φ₁.IsReadOnce ∧ Φ₂.IsReadOnce ∧ Φ₁.IsZeroJustified ∧ Φ₂.IsZeroJustified ∧
      Φ₁.arithPoly + Φ₂.arithPoly = X 0 * X 1 := by
  intro cnst Φ₁ Φ₂
  have hcnst_supp (c : ZMod 5) : (cnst c).varSupport = ∅ := by
    simp [cnst, Formula.varSupport, supportInterpretation]
  have hRO₁ : Φ₁.IsReadOnce :=
    (Formula.isReadOnce_mul_iff _ _).mpr
      ⟨by rw [Formula.varSupport_gate₂, Formula.varSupport_gate₂, hcnst_supp]
          simp [Formula.varSupport],
      (Formula.isReadOnce_add_iff _ _).mpr ⟨by simp [hcnst_supp], trivial,
        Formula.isReadOnce_const 1 Fin.elim0⟩,
      (Formula.isReadOnce_add_iff _ _).mpr ⟨by simp [hcnst_supp], trivial,
        Formula.isReadOnce_const 1 Fin.elim0⟩⟩
  have hRO₂ : Φ₂.IsReadOnce :=
    (Formula.isReadOnce_mul_iff _ _).mpr ⟨by simp [hcnst_supp],
      Formula.isReadOnce_const (-1) Fin.elim0,
      (Formula.isReadOnce_add_iff _ _).mpr ⟨by simp [hcnst_supp],
        (Formula.isReadOnce_add_iff _ _).mpr ⟨by simp [Formula.varSupport],
          trivial, trivial⟩,
        Formula.isReadOnce_const 1 Fin.elim0⟩⟩
  have hzj₁ : Φ₁.IsZeroJustified := by
    refine (Formula.isZeroJustified_mul_iff _ _).mpr ⟨?_, ?_,
      (Formula.isZeroJustified_add_iff _ _).mpr ⟨Formula.isZeroJustified_input 0,
        Formula.isZeroJustified_const 1 Fin.elim0⟩,
      (Formula.isZeroJustified_add_iff _ _).mpr ⟨Formula.isZeroJustified_input 1,
        Formula.isZeroJustified_const 1 Fin.elim0⟩⟩
    all_goals
      simp only [cnst, Formula.arithPoly, Formula.gate₂, Fin.cast_refl, id_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Formula.eval_gate, Formula.eval_input,
        arithInterpretationWith_add, arithInterpretationWith_const, map_add, eval_X, eval_C,
        Pi.zero_apply, zero_add]
      exact (by decide : (1 : ZMod 5) ≠ 0)
  have hzj₂ : Φ₂.IsZeroJustified := by
    refine (Formula.isZeroJustified_mul_iff _ _).mpr ⟨?_, ?_,
      Formula.isZeroJustified_const (-1) Fin.elim0,
      (Formula.isZeroJustified_add_iff _ _).mpr ⟨(Formula.isZeroJustified_add_iff _ _).mpr
        ⟨Formula.isZeroJustified_input 0, Formula.isZeroJustified_input 1⟩,
        Formula.isZeroJustified_const 1 Fin.elim0⟩⟩
    · simp only [cnst, Formula.arithPoly, Formula.eval_gate, arithInterpretationWith_const, eval_C]
      exact (by decide : (-1 : ZMod 5) ≠ 0)
    · simp only [cnst, Formula.arithPoly, Formula.gate₂, Fin.cast_refl, id_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Formula.eval_gate, Formula.eval_input,
        arithInterpretationWith_add, arithInterpretationWith_const, map_add, eval_X, eval_C,
        Pi.zero_apply, zero_add]
      exact (by decide : (1 : ZMod 5) ≠ 0)
  refine ⟨hRO₁, hRO₂, hzj₁, hzj₂, ?_⟩
  simp only [Φ₁, Φ₂, cnst, Formula.arithPoly, Formula.gate₂,
    Fin.cast_refl, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Formula.eval_gate,
    Formula.eval_input, arithInterpretationWith_mul, arithInterpretationWith_add,
    arithInterpretationWith_const, map_one, map_neg]
  ring

end CslibFrontierTests.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula
