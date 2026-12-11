/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SecretSharing.BlakleyConcrete
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Concrete Sanity Tests for Blakley Secret Sharing

Validates boundary, tightness, and separation witnesses for concrete Blakley secret sharing:
singular `det = 0` failure via `Game.SuccWithin.not_of_lt`, `t = 0` singleton authorized view
breaks (`Game.IndistinguishableWithin.not_of_lt`), query-bounded uniform guessing tightness (`= 1/7`
over `ZMod 7`, `t = 2`), and `= 1` / `4/5` degenerate-tail separations over `ZMod 5` (`t = 1`).
-/

namespace CslibFrontierTests.Crypto.ConcreteSsBlakley

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing Cslib.Probability
open scoped Matrix ENNReal NNReal

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def WithinGameQueries {α : Type} (κ q : ℕ) (D : ∀ _ : ℕ, α → Game) : Prop :=
  ∃ P : α → ProbComp Bool, (∀ v, D κ v = ProbComp.eval (P v)) ∧ ∀ v, (P v).IsQueryBounded q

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

private def degTailI0 : ↥({0} : Finset (Fin 2)) := ⟨0, by decide⟩

private def degTailW : ↥({0} : Finset (Fin 2)) → ZMod 5 :=
  Pi.single degTailI0 (degTailNormal 0 0)⁻¹

private theorem degTailNormal_span_e0 :
    ∑ i : ↥({0} : Finset (Fin 2)), degTailW i • degTailNormal i.val =
      Pi.single (0 : Fin 2) (1 : ZMod 5) := by
  rw [Finset.sum_eq_single degTailI0]
  · ext k
    induction k using Fin.cases with
    | zero =>
      simp only [degTailW, degTailI0, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, degTailNormal,
        Matrix.cons_val_zero]
      exact inv_mul_cancel₀ (by decide)
    | succ j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      simp [degTailW, degTailI0, Pi.single_eq_same, degTailNormal]
  · intro i _ hi
    simp [degTailW, Pi.single_eq_of_ne hi]
  · intro hmem
    exact absurd (Finset.mem_univ degTailI0) hmem

-- Singular `det = 0` error probability `= 1` and `Game.SuccWithin.not_of_lt` refutation
example :
    ¬ Game.SuccWithin
      (blakleySolveOnErrorGame (fun _ => singularNormal) (fun _ => Finset.univ)
        (fun _ => by decide))
      (fun _ (q : ℕ) (A : ∀ _, ProbComp (ZMod 5 × (Fin 1 → ZMod 5))) =>
        (A 0).IsQueryBounded q)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have huniv : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
  have he0 : Finset.univ.orderEmbOfFin huniv 0 = 0 := by
    have hlt := (Finset.univ.orderEmbOfFin huniv).strictMono (by decide : (0 : Fin 2) < 1)
    exact Fin.ext (by omega)
  have he1 : Finset.univ.orderEmbOfFin huniv 1 = 1 := by
    have hlt := (Finset.univ.orderEmbOfFin huniv).strictMono (by decide : (0 : Fin 2) < 1)
    exact Fin.ext (by omega)
  have hdet : (blakleySubmatrix singularNormal Finset.univ huniv).det = 0 := by
    rw [Matrix.det_fin_two]
    dsimp [blakleySubmatrix]
    rw [he0, he1]
    decide
  refine Game.SuccWithin.not_of_lt 0 0 (blakleyConstOneSecretAdv (fun _ => ZMod 5) (fun _ => 1))
    (OracleComp.IsCostBounded.pure _ 0) ?_
  rw [succProbability_blakleySolveOnErrorGame_of_det_eq_zero
    (fun _ => singularNormal) (fun _ => Finset.univ) (fun _ => huniv) 0 hdet]
  norm_num

-- Query-bounded `t = 0` authorized view break via `Game.IndistinguishableWithin.not_of_lt`
example :
    ¬ Game.IndistinguishableWithin
      (accessSchemeViewGame (fun _ => blakleyUniformAccessScheme params02)
        (fun _ => PMF.uniformOfFintype (Fin 0 → ZMod 5))
        (fun _ => ({0} : Finset (Fin 2))) (fun _ => 1) (fun _ => 4) false)
      (accessSchemeViewGame (fun _ => blakleyUniformAccessScheme params02)
        (fun _ => PMF.uniformOfFintype (Fin 0 → ZMod 5))
        (fun _ => ({0} : Finset (Fin 2))) (fun _ => 1) (fun _ => 4) true)
      WithinGameQueries (fun _ _ => (3 / 4 : ℝ≥0)) := by
  let P : (↥({0} : Finset (Fin 2)) → ZMod 5) → ProbComp Bool :=
    accessSchemeReconstructDistinguisher
      ((blakleyUniformAccessScheme params02).reconstruct {0}) (4 : ZMod 5)
  let D : ∀ _ : ℕ, (↥({0} : Finset (Fin 2)) → ZMod 5) → Game := fun _ v => ProbComp.eval (P v)
  refine Game.IndistinguishableWithin.not_of_lt 0 0 D
    ⟨P, fun _ => rfl, fun v => OracleComp.IsCostBounded.pure _ 0⟩ ?_
  rw [advantage_blakleyUniformView_authorized
    (fun _ => params02) (fun _ => {0}) (fun _ => 1) (fun _ => 4) 0 D (fun _ => rfl)
    (by decide) (by decide)]
  norm_num

-- Query-bounded uniform guessing security and `= 1/7` constant-guesser check
example :
    Game.SuccWithin
      (blakleyUniformGuessGame (fun _ => params24.normal)
        (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod 7))
        (fun _ => ({0, 2} : Finset (Fin 4))))
      (fun κ q (A : ∀ _ : ℕ, (↥({0, 2} : Finset (Fin 4)) → ZMod 7) → ProbComp (ZMod 7)) =>
        ∀ v, (A κ v).IsQueryBounded q)
      (fun _ _ => (7 : ℝ≥0)⁻¹) ∧
      Game.succProbability
        (blakleyUniformGuessGame (fun _ => params24.normal)
          (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod 7))
          (fun _ => ({0, 2} : Finset (Fin 4))) (fun _ _ => pure (3 : ZMod 7)) 0) = 1 / 7 := by
  have hub := succWithin_blakleyUniformGuess (fun _ => params24) (fun _ => {0, 2})
    (fun _ => by decide)
    (fun κ q (A : ∀ _ : ℕ, (↥({0, 2} : Finset (Fin 4)) → ZMod 7) → ProbComp (ZMod 7)) =>
      ∀ v, (A κ v).IsQueryBounded q)
  refine ⟨by simpa [ZMod.card] using hub, ?_⟩
  have hle := hub 0 0 (fun _ _ => pure (3 : ZMod 7)) (fun _ => OracleComp.IsCostBounded.pure _ 0)
  have hge : (7 : ℝ≥0)⁻¹ ≤ Game.succProbability
      (blakleyUniformGuessGame (fun _ => params24.normal)
        (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod 7))
        (fun _ => ({0, 2} : Finset (Fin 4))) (fun _ _ => pure (3 : ZMod 7)) 0) := by
    have htrue :
        (blakleyUniformGuessGame (fun _ => params24.normal)
          (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod 7))
          (fun _ => ({0, 2} : Finset (Fin 4))) (fun _ _ => pure (3 : ZMod 7)) 0) true =
          (7 : ℝ≥0∞)⁻¹ := by
      dsimp only [blakleyUniformGuessGame]
      simp only [PMF.monad_bind_eq_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const]
      rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (3 : ZMod 7)]
      · simp [PMF.uniformOfFintype_apply, ZMod.card]
      · intro s _ hs
        simp [PMF.pure_apply, hs.symm]
      · simp
    rw [Game.succProbability, htrue, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  simpa [one_div, ZMod.card] using le_antisymm (by simpa [ZMod.card] using hle) hge

-- Degenerate-tail linear attack (`= 1` view break and `= 1` guess break)
example :
    ¬ Game.IndistinguishableWithin
        (blakleyShareViewGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 1) (fun _ => 3) false)
        (blakleyShareViewGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 1) (fun _ => 3) true)
        (fun κ q (D : ∀ _, (↥({0} : Finset (Fin 2)) → ZMod 5) → ProbComp Bool) =>
          ∀ v, (D κ v).IsQueryBounded q) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (blakleyUniformGuessGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))))
        (fun κ q (A : ∀ _, (↥({0} : Finset (Fin 2)) → ZMod 5) → ProbComp (ZMod 5)) =>
          ∀ v, (A κ v).IsQueryBounded q) (fun _ _ => (1 / 5 : ℝ≥0)) := by
  refine ⟨?_, ?_⟩
  · refine Game.IndistinguishableWithin.not_of_lt 0 0
      (blakleyLinearDistinguisher (fun _ => {0}) (fun _ => degTailW) (fun _ => 3))
      (fun _ => OracleComp.IsCostBounded.pure _ 0) ?_
    rw [advantage_blakleyShareView_of_span_e0 (fun _ => degTailNormal)
      (fun _ => PMF.uniformOfFintype _) (fun _ => {0}) (fun _ => degTailW)
      _ _ 0 degTailNormal_span_e0 (by decide)]
    norm_num
  · refine Game.SuccWithin.not_of_lt 0 0
      (blakleyLinearPredictAdversary (fun _ => {0}) (fun _ => degTailW))
      (fun _ => OracleComp.IsCostBounded.pure _ 0) ?_
    rw [succProbability_blakleyLinearPredict (fun _ => degTailNormal)
      (fun _ => PMF.uniformOfFintype _) (fun _ => {0}) (fun _ => degTailW)
      0 degTailNormal_span_e0]
    norm_num

-- Fixed-vs-uniform leakage: `0` under valid `params13` vs exact `4 / 5` on `degTailNormal`
example :
    Game.IndistinguishableWithin
        (blakleyLeakVsUniformGame (fun _ => params13.normal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({2} : Finset (Fin 3))) (fun _ => 2) false)
        (blakleyLeakVsUniformGame (fun _ => params13.normal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({2} : Finset (Fin 3))) (fun _ => 2) true)
        (fun κ q (D : ∀ _, (↥({2} : Finset (Fin 3)) → ZMod 5) → ProbComp Bool) =>
          ∀ v, (D κ v).IsQueryBounded q) (fun _ _ => 0) ∧
      Game.advantage
        (blakleyLeakVsUniformGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 2) false
          (blakleyLinearDistinguisher (fun _ => {0}) (fun _ => degTailW) (fun _ => 2)) 0)
        (blakleyLeakVsUniformGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 2) true
          (blakleyLinearDistinguisher (fun _ => {0}) (fun _ => degTailW) (fun _ => 2)) 0) =
        4 / 5 ∧
      ¬ Game.IndistinguishableWithin
        (blakleyLeakVsUniformGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 2) false)
        (blakleyLeakVsUniformGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 2) true)
        (fun κ q (D : ∀ _, (↥({0} : Finset (Fin 2)) → ZMod 5) → ProbComp Bool) =>
          ∀ v, (D κ v).IsQueryBounded q) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have h45 : ((Fintype.card (ZMod 5) : ℝ≥0) - 1) / Fintype.card (ZMod 5) = 4 / 5 := by
    rw [← NNReal.coe_inj, ZMod.card]
    norm_num
  have hadv :
      Game.advantage
        (blakleyLeakVsUniformGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 2) false
          (blakleyLinearDistinguisher (fun _ => {0}) (fun _ => degTailW) (fun _ => 2)) 0)
        (blakleyLeakVsUniformGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 2) true
          (blakleyLinearDistinguisher (fun _ => {0}) (fun _ => degTailW) (fun _ => 2)) 0) =
        4 / 5 :=
    (advantage_blakleyLeakVsUniform_of_span_e0 (fun _ => degTailNormal)
      (fun _ => PMF.uniformOfFintype _) (fun _ => {0}) (fun _ => degTailW)
      (fun _ => 2) 0 degTailNormal_span_e0).trans
      h45
  refine ⟨indistinguishableWithin_blakleyLeakVsUniform_of_valid
      (fun _ => params13) (fun _ => {2}) (fun _ => by decide) (fun _ => 2) _,
    hadv, ?_⟩
  refine Game.IndistinguishableWithin.not_of_lt 0 0
    (blakleyLinearDistinguisher (fun _ => {0}) (fun _ => degTailW) (fun _ => 2))
    (fun _ => OracleComp.IsCostBounded.pure _ 0) ?_
  rw [hadv]
  norm_num

end CslibFrontierTests.Crypto.ConcreteSsBlakley
