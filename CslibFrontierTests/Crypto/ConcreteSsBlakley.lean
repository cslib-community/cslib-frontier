/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SecretSharing.BlakleyConcrete
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Concrete Sanity Tests for Blakley Secret Sharing

Validates concrete key-sampling budgets (`blakleyKeySampler`, `blakleyFinKeySampler`),
`0`-error reconstruction (`succWithin_blakleyReconstruct`,
`succWithin_blakleySolveOn_of_linearIndependent`), singular `det = 0` failure, threshold view and
guessing security (`ZMod 5`, `ZMod 7`, `ZMod 11`, `t = 0`, `t = 1`, `t = 2`), authorized `= 1`
breaks, and `= 1` / `1 - |F|⁻¹` degenerate-tail separations.
-/

namespace CslibFrontierTests.Crypto.ConcreteSsBlakley

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing Cslib.Probability
open scoped Matrix ENNReal NNReal

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem zmodNeZeroOfFinLt {p : ℕ} [Fact p.Prime] {a b : ℕ} (ha : a < p) (hb : b < p)
    (hab : a ≠ b) : (a : ZMod p) ≠ (b : ZMod p) := by
  intro h
  have hmod : a % p = b % p := (ZMod.natCast_eq_natCast_iff' a b p).mp h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact hab hmod

/-- Concrete `(t = 0, n = 2)` Blakley normals over `ZMod 5`: `![![2], ![3]]`. -/
private def normal02 : Fin 2 → Fin 1 → ZMod 5 :=
  ![![2], ![3]]

private def params02 : BlakleyParams (ZMod 5) 0 2 where
  normal := normal02
  det_isUnit S hS := by
    change IsUnit (blakleySubmatrix normal02 S hS).det
    rw [Matrix.det_fin_one]
    change IsUnit (normal02 (S.orderIsoOfFin hS 0).val 0)
    have hlt : (S.orderIsoOfFin hS 0).val.val < 2 := (S.orderIsoOfFin hS 0).val.isLt
    have hcases : (S.orderIsoOfFin hS 0).val = 0 ∨ (S.orderIsoOfFin hS 0).val = 1 := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with hk | hk
      · exact Or.inr (Fin.ext hk)
      · exact Or.inl (Fin.ext (by omega))
    rcases hcases with hk | hk <;> rw [hk] <;> decide
  tail_linearIndependent T hT := by
    have hempty : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
    let _ : IsEmpty ↥T := ⟨fun x => by simpa [hempty] using x.property⟩
    exact linearIndependent_empty_type

/-- Concrete `(t = 1, n = 3)` Blakley normals over `ZMod 5`: `![![1, 1], ![1, 2], ![1, 3]]`. -/
private def normal13 : Fin 3 → Fin 2 → ZMod 5 :=
  fun i => ![1, ((i : ℕ) + 1 : ZMod 5)]

private def params13 : BlakleyParams (ZMod 5) 1 3 where
  normal := normal13
  det_isUnit S hS := by
    let e := S.orderIsoOfFin hS
    have hlt : (e 0).val < (e 1).val := e.strictMono (by decide : (0 : Fin 2) < 1)
    change IsUnit (blakleySubmatrix normal13 S hS).det
    rw [Matrix.det_fin_two]
    dsimp [blakleySubmatrix, normal13]
    have hne : (((e 1).val : ℕ) : ZMod 5) ≠ (((e 0).val : ℕ) : ZMod 5) :=
      zmodNeZeroOfFinLt (by omega) (by omega) (Nat.ne_of_gt hlt)
    have hsub : (1 : ZMod 5) * (((e 1).val : ℕ) + 1 : ZMod 5) -
        (((e 0).val : ℕ) + 1 : ZMod 5) * 1 ≠ 0 := by
      intro hz
      apply hne
      linear_combination hz
    exact isUnit_iff_ne_zero.mpr hsub
  tail_linearIndependent T hT := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hcoord := congrFun hg 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
    rw [Finset.sum_eq_single i] at hcoord
    · have hnz : Fin.tail (normal13 i.val) 0 ≠ 0 := by
        dsimp [normal13, Fin.tail]
        have hi := zmodNeZeroOfFinLt (p := 5) (a := (i.val : ℕ) + 1) (b := 0)
          (by omega) (by decide) (by omega)
        simpa using hi
      exact (mul_eq_zero.mp hcoord).resolve_right hnz
    · intro j _ hj
      exfalso
      exact hj (Subtype.ext (Finset.card_le_one.mp hT j.val j.property i.val i.property))
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem

/-- Concrete `(t = 2, n = 4)` Vandermonde Blakley normals over `ZMod 7`. -/
private def normal24 : Fin 4 → Fin 3 → ZMod 7 :=
  fun i => let x : ZMod 7 := ((i : ℕ) + 1 : ZMod 7); ![1, x, x ^ 2]

private def params24 : BlakleyParams (ZMod 7) 2 4 where
  normal := normal24
  det_isUnit S hS := by
    let e := S.orderEmbOfFin hS
    have h01 : (e 0).val < (e 1).val := e.strictMono (by decide : (0 : Fin 3) < 1)
    have h02 : (e 0).val < (e 2).val := e.strictMono (by decide : (0 : Fin 3) < 2)
    have h12 : (e 1).val < (e 2).val := e.strictMono (by decide : (1 : Fin 3) < 2)
    let x0 : ZMod 7 := (((e 0).val : ℕ) + 1 : ZMod 7)
    let x1 : ZMod 7 := (((e 1).val : ℕ) + 1 : ZMod 7)
    let x2 : ZMod 7 := (((e 2).val : ℕ) + 1 : ZMod 7)
    have hne01 : x1 - x0 ≠ 0 := sub_ne_zero.mpr fun h =>
      zmodNeZeroOfFinLt (p := 7) (a := (e 1).val + 1) (b := (e 0).val + 1)
        (by omega) (by omega) (by omega) (by simpa [x0, x1] using h)
    have hne02 : x2 - x0 ≠ 0 := sub_ne_zero.mpr fun h =>
      zmodNeZeroOfFinLt (p := 7) (a := (e 2).val + 1) (b := (e 0).val + 1)
        (by omega) (by omega) (by omega) (by simpa [x0, x2] using h)
    have hne12 : x2 - x1 ≠ 0 := sub_ne_zero.mpr fun h =>
      zmodNeZeroOfFinLt (p := 7) (a := (e 2).val + 1) (b := (e 1).val + 1)
        (by omega) (by omega) (by omega) (by simpa [x1, x2] using h)
    change IsUnit (blakleySubmatrix normal24 S hS).det
    rw [Matrix.det_fin_three]
    dsimp [blakleySubmatrix, normal24]
    convert isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero hne01 hne02) hne12) using 1
    dsimp [x0, x1, x2]
    ring
  tail_linearIndependent := blakleyTailLinearIndependent_of_card_eq
      (normal := normal24) (by decide) fun T hT => by
    let e := T.orderEmbOfFin hT
    have h01 : (e 0).val < (e 1).val := e.strictMono (by decide : (0 : Fin 2) < 1)
    let x0 : ZMod 7 := (((e 0).val : ℕ) + 1 : ZMod 7)
    let x1 : ZMod 7 := (((e 1).val : ℕ) + 1 : ZMod 7)
    have hne0 : x0 ≠ 0 := by
      have h0 := zmodNeZeroOfFinLt (p := 7) (a := (e 0).val + 1) (b := 0)
        (by omega) (by decide) (by omega)
      simpa [x0] using h0
    have hne1 : x1 ≠ 0 := by
      have h1 := zmodNeZeroOfFinLt (p := 7) (a := (e 1).val + 1) (b := 0)
        (by omega) (by decide) (by omega)
      simpa [x1] using h1
    have hne01 : x1 - x0 ≠ 0 := sub_ne_zero.mpr fun h =>
      zmodNeZeroOfFinLt (p := 7) (a := (e 1).val + 1) (b := (e 0).val + 1)
        (by omega) (by omega) (by omega) (by simpa [x0, x1] using h)
    rw [Matrix.det_fin_two]
    dsimp [blakleyTailSubmatrix, normal24, Fin.tail]
    convert isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero hne0 hne1) hne01) using 1
    dsimp [x0, x1]
    ring

private def singularNormal : Fin 2 → Fin 2 → ZMod 5 :=
  ![![1, 1], ![2, 2]]

private def degTailNormal : Fin 2 → Fin 2 → ZMod 5 :=
  ![![2, 0], ![1, 1]]

example :
    OracleComp.IsCostBounded (fun _ => 1) (blakleyKeySampler (ZMod 5) 2) 2 ∧
      (blakleyKeySampler (ZMod 5) 2).IsQueryBounded 2 ∧
      OracleComp.IsCostBounded (fun _ => 1) (blakleyFinKeySampler 4 3) 3 ∧
      OracleComp.IsCostBounded (fun _ => 1)
        (OracleComp.replicateFin 3 (ProbComp.unifFin 6)) 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using isCostBounded_blakleyKeySampler (ZMod 5) (fun _ => 1) 2
  · exact isQueryBounded_blakleyKeySampler (ZMod 5) 2
  · simpa using isCostBounded_blakleyFinKeySampler 4 (fun _ => 1) 3
  · simpa using isCostBounded_replicateFin (fun _ => 1) (ProbComp.unifFin 6) 1 3
      (OracleComp.IsCostBounded.query 6)

example :
    ProbComp.eval (blakleyKeySampler (ZMod 7) 2) =
        PMF.uniformOfFintype (Fin 2 → ZMod 7) ∧
      ProbComp.eval (blakleyFinKeySampler 4 2) =
        PMF.uniformOfFintype (Fin 2 → Fin 5) ∧
      Fintype.card (Fin 3 → ZMod 11) = 1331 ∧
      ProbComp.eval (blakleyKeySampler (ZMod 11) 3) (fun _ => 0) = (1331 : ℝ≥0∞)⁻¹ := by
  refine ⟨eval_blakleyKeySampler (ZMod 7) 2, eval_blakleyFinKeySampler 4 2, ?_, ?_⟩
  · simp only [Fintype.card_pi_const]
    decide
  · rw [eval_blakleyKeySampler_apply]
    norm_num

example :
    Game.SuccWithin
      (blakleyReconstructErrorGame (fun _ => params13) (fun _ => ({0, 1} : Finset (Fin 3))))
      (fun _ (k : ℕ) (A : ∀ _, ProbComp (ZMod 5 × (Fin 1 → ZMod 5))) =>
        ∀ κ, OracleComp.IsCostBounded (fun _ => 1) (A κ) k)
      (fun _ _ => 0) :=
  succWithin_blakleyReconstruct (fun _ => params13) (fun _ => {0, 1}) (fun _ => by decide) _

example :
    blakleySolveOn normal24 ({0, 1, 3} : Finset (Fin 4)) (by decide)
        (fun i => dotProduct (normal24 i.val) (Fin.cons (4 : ZMod 7) ![2, 5])) = 4 ∧
      Game.SuccWithin
        (blakleySolveOnErrorGame (fun _ => normal24) (fun _ => ({0, 1, 3} : Finset (Fin 4)))
          (fun _ => by decide))
        (fun _ (k : ℕ) _ => k ≤ 2) (fun _ _ => 0) := by
  have hS : ({0, 1, 3} : Finset (Fin 4)).card = 3 := by decide
  have hunit : IsUnit (blakleySubmatrix normal24 ({0, 1, 3} : Finset (Fin 4)) hS).det := by
    simpa [params24] using params24.det_isUnit {0, 1, 3} hS
  have hrow : LinearIndependent (ZMod 7) (blakleySubmatrix normal24 {0, 1, 3} hS).row :=
    Matrix.linearIndependent_row_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hunit)
  have hlin0 := hrow.comp (Finset.orderIsoOfFin {0, 1, 3} hS).symm.toEquiv
    (Finset.orderIsoOfFin {0, 1, 3} hS).symm.toEquiv.injective
  have hlin : LinearIndependent (ZMod 7)
      (fun i : ↥({0, 1, 3} : Finset (Fin 4)) => normal24 i.val) := by
    convert hlin0 with i
    exact congrArg (fun x => normal24 x.val)
      ((({0, 1, 3} : Finset (Fin 4)).orderIsoOfFin hS).apply_symm_apply i).symm
  refine ⟨blakleySolveOn_eq_of_isUnit hunit ![2, 5] 4, ?_⟩
  have _ := blakleySolveOn_eq_of_linearIndependent (hS := hS) hlin ![2, 5] 4
  exact succWithin_blakleySolveOn_of_linearIndependent
    (fun _ => normal24) (fun _ => {0, 1, 3}) (fun _ => hS) (fun _ => hlin) _

example :
    ¬ Game.SuccWithin
      (blakleySolveOnErrorGame (fun _ => singularNormal) (fun _ => Finset.univ)
        (fun _ => by decide))
      (fun _ (k : ℕ) (A : ∀ _, ProbComp (ZMod 5 × (Fin 1 → ZMod 5))) =>
        OracleComp.IsCostBounded (fun _ => 1) (A 0) k)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have huniv : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
  have hlt : (Finset.univ.orderEmbOfFin huniv 0).val <
      (Finset.univ.orderEmbOfFin huniv 1).val :=
    (Finset.univ.orderEmbOfFin huniv).strictMono (by decide : (0 : Fin 2) < 1)
  have he0 : Finset.univ.orderEmbOfFin huniv 0 = 0 := Fin.ext (by omega)
  have he1 : Finset.univ.orderEmbOfFin huniv 1 = 1 := Fin.ext (by omega)
  have hdet : (blakleySubmatrix singularNormal Finset.univ huniv).det = 0 := by
    rw [Matrix.det_fin_two]
    dsimp [blakleySubmatrix]
    rw [he0, he1]
    decide
  exact not_succWithin_blakleySolveOn_of_det_eq_zero
    (fun _ => singularNormal) (fun _ => Finset.univ) (fun _ => huniv)
    (fun _ k A => OracleComp.IsCostBounded (fun _ => 1) (A 0) k)
    0 0 hdet
    (isCostBounded_blakleyConstOneSecretAdv (fun _ => ZMod 5) (fun _ => 1) _ 0 0)
    (by norm_num)

example :
    Game.IndistinguishableWithin
      (accessSchemeViewGame (fun _ => blakleyUniformAccessScheme params13)
        (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
        (fun _ => ({2} : Finset (Fin 3))) (fun _ => 1) (fun _ => 4) false)
      (accessSchemeViewGame (fun _ => blakleyUniformAccessScheme params13)
        (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
        (fun _ => ({2} : Finset (Fin 3))) (fun _ => 1) (fun _ => 4) true)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (accessSchemeViewGame (fun _ => blakleyAccessScheme params24)
          (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod 7))
          (fun _ => ({1, 3} : Finset (Fin 4))) (fun _ => 2) (fun _ => 6) false)
        (accessSchemeViewGame (fun _ => blakleyAccessScheme params24)
          (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod 7))
          (fun _ => ({1, 3} : Finset (Fin 4))) (fun _ => 2) (fun _ => 6) true)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  ⟨blakleyUniformView_indistinguishableWithin
      (fun _ => params13) (fun _ => {2}) (fun _ => by decide) _ _ _,
   blakleyAccessScheme_indistinguishableWithin
      (fun _ => params24) (fun _ => PMF.uniformOfFintype _)
      (fun _ => SourceClass.uniformOfFintype_mem_translationInvariant _)
      (fun _ => {1, 3}) (fun _ => by decide) _ _ _⟩

example :
    Game.IndistinguishableWithin
      (accessSchemeViewGame (fun _ => linearUniformAccessScheme (blakleyMSP params13))
        (fun _ => PMF.uniformOfFintype (LinearKey (blakleyMSP params13)))
        (fun _ => ({0} : Finset (Fin 3))) (fun _ => 0) (fun _ => 3) false)
      (accessSchemeViewGame (fun _ => linearUniformAccessScheme (blakleyMSP params13))
        (fun _ => PMF.uniformOfFintype (LinearKey (blakleyMSP params13)))
        (fun _ => ({0} : Finset (Fin 3))) (fun _ => 0) (fun _ => 3) true)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      accessSchemeViewGame (fun _ => blakleyUniformAccessScheme params02)
          (fun _ => PMF.uniformOfFintype (Fin 0 → ZMod 5))
          (fun _ => (∅ : Finset (Fin 2))) (fun _ => 1) (fun _ => 4) true
          (fun _ _ => PMF.pure true) 0 =
        (PMF.uniformOfFintype (↥(∅ : Finset (Fin 2)) → ZMod 5)).bind
          (fun _ => PMF.pure true) :=
  ⟨blakleyMSPView_indistinguishableWithin
      (fun _ => params13) (fun _ => {0}) (fun _ => by decide) _ _ _,
   blakleyUniformView_eq_uniform_bind
      (fun _ => params02) (fun _ => ∅) (fun _ => by decide) _ _ true _ 0⟩

example :
    Game.SuccWithin
      (blakleyUniformGuessGame (fun _ => params24.normal)
        (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod 7))
        (fun _ => ({0, 2} : Finset (Fin 4))))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (7 : ℝ≥0)⁻¹) :=
  succWithin_blakleyUniformGuess
    (fun _ => params24) (fun _ => {0, 2}) (fun _ => by decide) _

example :
    Game.advantage
        (accessSchemeViewGame (fun _ => blakleyUniformAccessScheme params02)
          (fun _ => PMF.uniformOfFintype (Fin 0 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 1) (fun _ => 4) false
          (fun _ v => ProbComp.eval (accessSchemeReconstructDistinguisher
            ((blakleyUniformAccessScheme params02).reconstruct {0}) (4 : ZMod 5) v)) 0)
        (accessSchemeViewGame (fun _ => blakleyUniformAccessScheme params02)
          (fun _ => PMF.uniformOfFintype (Fin 0 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 1) (fun _ => 4) true
          (fun _ v => ProbComp.eval (accessSchemeReconstructDistinguisher
            ((blakleyUniformAccessScheme params02).reconstruct {0}) (4 : ZMod 5) v)) 0) = 1 ∧
      ¬ Game.IndistinguishableWithin
        (accessSchemeViewGame (fun _ => blakleyUniformAccessScheme params02)
          (fun _ => PMF.uniformOfFintype (Fin 0 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 1) (fun _ => 4) false)
        (accessSchemeViewGame (fun _ => blakleyUniformAccessScheme params02)
          (fun _ => PMF.uniformOfFintype (Fin 0 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 1) (fun _ => 4) true)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (3 / 4 : ℝ≥0)) :=
  ⟨advantage_blakleyUniformView_authorized
      (fun _ => params02) (fun _ => {0}) (fun _ => 1) (fun _ => 4) 0 _ (fun _ => rfl)
      (by decide) (by decide),
   not_blakleyUniformView_indistinguishableWithin_of_authorized
      (fun _ => params02) (fun _ => {0}) (fun _ => 1) (fun _ => 4)
      (fun _ (_ : Unit) _ => True) 0 ()
      (fun _ v => ProbComp.eval (accessSchemeReconstructDistinguisher
        ((blakleyUniformAccessScheme params02).reconstruct {0}) (4 : ZMod 5) v))
      (fun _ => rfl) trivial (by decide) (by decide) (by norm_num)⟩

example :
    let i0 : ↥({0} : Finset (Fin 2)) := ⟨0, by decide⟩
    let w : ↥({0} : Finset (Fin 2)) → ZMod 5 :=
      blakleySingleTailZeroWeights i0 (degTailNormal 0 0)
    blakleyLinearCombine w (fun i => dotProduct (degTailNormal i.val) (Fin.cons (3 : ZMod 5) ![4]))
      = 3 ∧
      Game.advantage
        (blakleyShareViewGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 1) (fun _ => 3) false
          (blakleyLinearDistinguisher (fun _ => {0}) (fun _ => w) (fun _ => 3)) 0)
        (blakleyShareViewGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 1) (fun _ => 3) true
          (blakleyLinearDistinguisher (fun _ => {0}) (fun _ => w) (fun _ => 3)) 0) = 1 ∧
      blakleyShareViewGame (fun _ => params13.normal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({1} : Finset (Fin 3))) (fun _ => 1) (fun _ => 3) false
          (blakleyLinearDistinguisher
            (fun _ => ({1} : Finset (Fin 3))) (fun _ _ => (1 : ZMod 5)) (fun _ => (3 : ZMod 5)))
          0 =
        accessSchemeViewGame (fun _ => blakleyUniformAccessScheme params13)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({1} : Finset (Fin 3))) (fun _ => 1) (fun _ => 3) false
          (fun _ v => ProbComp.eval (blakleyLinearDistinguisher
            (fun _ => ({1} : Finset (Fin 3))) (fun _ _ => (1 : ZMod 5)) (fun _ => (3 : ZMod 5))
            0 v)) 0 := by
  let i0 : ↥({0} : Finset (Fin 2)) := ⟨0, by decide⟩
  let w : ↥({0} : Finset (Fin 2)) → ZMod 5 :=
    blakleySingleTailZeroWeights i0 (degTailNormal 0 0)
  have hspan : ∑ i : ↥({0} : Finset (Fin 2)), w i • degTailNormal i.val =
      Pi.single (0 : Fin 2) (1 : ZMod 5) :=
    sum_blakleySingleTailZeroWeights_eq i0 (by decide) (by decide)
  exact ⟨blakleyLinearCombine_share_eq hspan ![4] 3,
    advantage_blakleyShareView_of_span_e0 (fun _ => degTailNormal)
      (fun _ => PMF.uniformOfFintype _) (fun _ => {0}) (fun _ => w) _ _ 0 hspan (by decide),
    blakleyShareViewGame_eq_accessSchemeViewGame
      (fun _ => params13) (fun _ => {1}) _ _ false _ 0⟩

example :
    let i0 : ↥({0} : Finset (Fin 2)) := ⟨0, by decide⟩
    let w : ↥({0} : Finset (Fin 2)) → ZMod 5 :=
      blakleySingleTailZeroWeights i0 (degTailNormal 0 0)
    (∀ κ v,
      OracleComp.IsCostBounded (fun _ => 1)
        (blakleyLinearDistinguisher (fun _ => {0}) (fun _ => w) (fun _ => 3) κ v) 0 ∧
      OracleComp.IsCostBounded (fun _ => 1)
        (blakleyLinearPredictAdversary (fun _ => {0}) (fun _ => w) κ v) 0) ∧
      ¬ Game.IndistinguishableWithin
        (blakleyShareViewGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 1) (fun _ => 3) false)
        (blakleyShareViewGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 1) (fun _ => 3) true)
        (fun _ (k : ℕ) (D : ∀ _, (↥({0} : Finset (Fin 2)) → ZMod 5) → ProbComp Bool) =>
          ∀ v, OracleComp.IsCostBounded (fun _ => 1) (D 0 v) k)
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
        (blakleyShareViewGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 1) (fun _ => 3) false)
        (blakleyShareViewGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 1) (fun _ => 3) true)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  let i0 : ↥({0} : Finset (Fin 2)) := ⟨0, by decide⟩
  let w : ↥({0} : Finset (Fin 2)) → ZMod 5 :=
    blakleySingleTailZeroWeights i0 (degTailNormal 0 0)
  have hspan : ∑ i : ↥({0} : Finset (Fin 2)), w i • degTailNormal i.val =
      Pi.single (0 : Fin 2) (1 : ZMod 5) :=
    sum_blakleySingleTailZeroWeights_eq i0 (by decide) (by decide)
  refine ⟨fun κ v => isCostBounded_blakleyLinearAttacks
      (fun _ => {0}) (fun _ => w) (fun _ => 3) (fun _ => 1) κ 0 v, ?_, ?_⟩
  · exact not_blakleyShareView_of_tail_eq_zero (fun _ => degTailNormal)
      (fun _ => PMF.uniformOfFintype _) (fun _ => {0}) (fun _ => i0) (fun _ => 1) (fun _ => 3)
      (fun _ k D => ∀ v, OracleComp.IsCostBounded (fun _ => 1) (D 0 v) k)
      0 0 (fun v => (isCostBounded_blakleyLinearAttacks
        (fun _ => {0}) (fun _ => w) (fun _ => 3) (fun _ => 1) 0 0 v).1)
      (by decide) (by decide) (by decide) (by norm_num)
  · exact not_blakleyShareView_of_span_e0 (fun _ => degTailNormal)
      (fun _ => PMF.uniformOfFintype _) (fun _ => {0}) (fun _ => w) (fun _ => 1) (fun _ => 3)
      _ 0 () trivial hspan (by decide) (by norm_num)

example :
    let i0 : ↥({0} : Finset (Fin 2)) := ⟨0, by decide⟩
    let w : ↥({0} : Finset (Fin 2)) → ZMod 5 :=
      blakleySingleTailZeroWeights i0 (degTailNormal 0 0)
    Game.succProbability
        (blakleyUniformGuessGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2)))
          (blakleyLinearPredictAdversary (fun _ => {0}) (fun _ => w)) 0) = 1 ∧
      ¬ Game.SuccWithin
        (blakleyUniformGuessGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 5 : ℝ≥0)) := by
  let i0 : ↥({0} : Finset (Fin 2)) := ⟨0, by decide⟩
  let w : ↥({0} : Finset (Fin 2)) → ZMod 5 :=
    blakleySingleTailZeroWeights i0 (degTailNormal 0 0)
  have hspan : ∑ i : ↥({0} : Finset (Fin 2)), w i • degTailNormal i.val =
      Pi.single (0 : Fin 2) (1 : ZMod 5) :=
    sum_blakleySingleTailZeroWeights_eq i0 (by decide) (by decide)
  exact ⟨succProbability_blakleyLinearPredict (fun _ => degTailNormal)
      (fun _ => PMF.uniformOfFintype _) (fun _ => {0}) (fun _ => w) 0 hspan,
    not_succWithin_blakleyUniformGuess_of_span_e0 (fun _ => degTailNormal)
      (fun _ => PMF.uniformOfFintype _) (fun _ => {0}) (fun _ => w) _ 0 () trivial hspan
      (by norm_num)⟩

example :
    let i0 : ↥({0} : Finset (Fin 2)) := ⟨0, by decide⟩
    let w : ↥({0} : Finset (Fin 2)) → ZMod 5 :=
      blakleySingleTailZeroWeights i0 (degTailNormal 0 0)
    Game.IndistinguishableWithin
        (blakleyLeakVsUniformGame (fun _ => params13.normal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({2} : Finset (Fin 3))) (fun _ => 2) false)
        (blakleyLeakVsUniformGame (fun _ => params13.normal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({2} : Finset (Fin 3))) (fun _ => 2) true)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.advantage
        (blakleyLeakVsUniformGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 2) false
          (blakleyLinearDistinguisher (fun _ => {0}) (fun _ => w) (fun _ => 2)) 0)
        (blakleyLeakVsUniformGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 2) true
          (blakleyLinearDistinguisher (fun _ => {0}) (fun _ => w) (fun _ => 2)) 0) = 4 / 5 ∧
      ¬ Game.IndistinguishableWithin
        (blakleyLeakVsUniformGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 2) false)
        (blakleyLeakVsUniformGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 2) true)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  let i0 : ↥({0} : Finset (Fin 2)) := ⟨0, by decide⟩
  let w : ↥({0} : Finset (Fin 2)) → ZMod 5 :=
    blakleySingleTailZeroWeights i0 (degTailNormal 0 0)
  have hspan : ∑ i : ↥({0} : Finset (Fin 2)), w i • degTailNormal i.val =
      Pi.single (0 : Fin 2) (1 : ZMod 5) :=
    sum_blakleySingleTailZeroWeights_eq i0 (by decide) (by decide)
  have h45 : ((Fintype.card (ZMod 5) : ℝ≥0) - 1) / Fintype.card (ZMod 5) = 4 / 5 := by
    rw [← NNReal.coe_inj, ZMod.card]
    norm_num
  have hadv :
      Game.advantage
        (blakleyLeakVsUniformGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 2) false
          (blakleyLinearDistinguisher (fun _ => {0}) (fun _ => w) (fun _ => 2)) 0)
        (blakleyLeakVsUniformGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 2) true
          (blakleyLinearDistinguisher (fun _ => {0}) (fun _ => w) (fun _ => 2)) 0) = 4 / 5 :=
    (advantage_blakleyLeakVsUniform_of_span_e0 (fun _ => degTailNormal)
      (fun _ => PMF.uniformOfFintype _) (fun _ => {0}) (fun _ => w) (fun _ => 2) 0 hspan).trans
      h45
  exact ⟨indistinguishableWithin_blakleyLeakVsUniform_of_valid
      (fun _ => params13) (fun _ => {2}) (fun _ => by decide) (fun _ => 2) _,
    hadv,
    not_indistinguishableWithin_blakleyLeakVsUniform_of_span_e0 (fun _ => degTailNormal)
      (fun _ => PMF.uniformOfFintype _) (fun _ => {0}) (fun _ => w) (fun _ => 2)
      _ 0 () trivial hspan (by rw [h45]; norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteSsBlakley
