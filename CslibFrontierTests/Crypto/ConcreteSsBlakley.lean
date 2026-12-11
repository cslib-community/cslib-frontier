/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SecretSharing.BlakleyConcrete
import CslibFrontier.Languages.Probabilistic.QueriesWith
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Concrete Sanity Tests for Blakley Secret Sharing

Validates concrete key-sampling budgets (`blakleyKeySampler`, `blakleyFinKeySampler`, tight negative
query bounds), `0`-error reconstruction (`succWithin_blakleyReconstruct`,
`succWithin_blakleySolveOn_of_linearIndependent`), singular `det = 0` failure via
`Game.SuccWithin.not_of_lt`, query-bounded threshold view and guessing security (`ZMod 5`,
`ZMod 7`, `ZMod 11`, `t = 0`, `t = 1`, `t = 2`), authorized `= 1` breaks, and `= 1` / `1 - |F|⁻¹`
degenerate-tail separations via `Game.IndistinguishableWithin.not_of_lt` and
`Game.SuccWithin.not_of_lt`.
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

-- Key-sampling positive budgets, exact point probabilities, and tight negative query bounds
example :
    OracleComp.IsCostBounded (fun _ => 2) (blakleyKeySampler (ZMod 5) 2) 4 ∧
      (blakleyKeySampler (ZMod 5) 2).IsQueryBounded 2 ∧
      ¬ (blakleyKeySampler (ZMod 5) 2).IsQueryBounded 1 ∧
      OracleComp.IsCostBounded (fun _ => 1) (blakleyFinKeySampler 4 3) 3 ∧
      OracleComp.IsCostBounded (fun _ => 2)
        (OracleComp.replicateFin 3 (ProbComp.unifFin 6)) 6 ∧
      ¬ (OracleComp.replicateFin 3 (ProbComp.unifFin 6)).IsQueryBounded 2 ∧
      ProbComp.eval (blakleyFinKeySampler 4 2) (fun _ => 0) = (25 : ℝ≥0∞)⁻¹ ∧
      ProbComp.eval (blakleyKeySampler (ZMod 11) 3) (fun _ => 0) = (1331 : ℝ≥0∞)⁻¹ ∧
      ProbComp.eval (blakleyKeySampler (ZMod 7) 2) (![2, 5]) = (49 : ℝ≥0∞)⁻¹ := by
  refine ⟨?_, isQueryBounded_blakleyKeySampler (ZMod 5) 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using isCostBounded_blakleyKeySampler (ZMod 5) (fun _ => 2) 2
  · intro hqb
    have hlen := hqb.length_queriesWith_le (fun _ => 0)
    simp [blakleyKeySampler, OracleComp.queriesWith_bind, OracleComp.replicateFin_succ,
      ProbComp.uniform, ProbComp.unifFin] at hlen
  · simpa using isCostBounded_blakleyFinKeySampler 4 (fun _ => 1) 3
  · simpa using isCostBounded_replicateFin (fun _ => 2) (ProbComp.unifFin 6) 2 3
      (OracleComp.IsCostBounded.query 6)
  · intro hqb
    have hlen := hqb.length_queriesWith_le (fun _ => 0)
    simp [OracleComp.queriesWith_bind, OracleComp.replicateFin_succ, ProbComp.unifFin] at hlen
  · rw [eval_blakleyFinKeySampler, PMF.uniformOfFintype_apply, Fintype.card_pi_const,
      Fintype.card_fin]
    norm_num
  · rw [eval_blakleyKeySampler_apply]
    norm_num
  · rw [eval_blakleyKeySampler, PMF.uniformOfFintype_apply, Fintype.card_pi_const, ZMod.card]
    norm_num

-- 1-query reconstruction execution, direct matrix solver checks, and det=0 refutation
example :
    blakleyReconstructErrorGame (fun _ => params13) (fun _ => ({0, 1} : Finset (Fin 3)))
        (fun _ => do let r ← blakleyKeySampler (ZMod 5) 1; return (4, r)) 0 = PMF.pure false ∧
      Game.SuccWithin
        (blakleyReconstructErrorGame (fun _ => params13) (fun _ => ({0, 1} : Finset (Fin 3))))
        (fun _ q (A : ∀ _, ProbComp (ZMod 5 × (Fin 1 → ZMod 5))) =>
          ∀ κ, (A κ).IsQueryBounded q) (fun _ _ => 0) ∧
      blakleySolveOn normal24 ({0, 1, 3} : Finset (Fin 4)) (by decide)
          (fun i => dotProduct (normal24 i.val) (Fin.cons (4 : ZMod 7) ![2, 5])) = 4 ∧
      blakleySolveOn normal24 ({1, 2, 3} : Finset (Fin 4)) (by decide)
          (fun i => dotProduct (normal24 i.val) (Fin.cons (6 : ZMod 7) ![1, 3])) = 6 ∧
      Game.SuccWithin
        (blakleySolveOnErrorGame (fun _ => normal24) (fun _ => ({0, 1, 3} : Finset (Fin 4)))
          (fun _ => by decide))
        (fun _ q (A : ∀ _, ProbComp (ZMod 7 × (Fin 2 → ZMod 7))) =>
          ∀ κ, (A κ).IsQueryBounded q) (fun _ _ => 0) := by
  have hS1 : ({0, 1, 3} : Finset (Fin 4)).card = 3 := by decide
  have hunit1 : IsUnit (blakleySubmatrix normal24 ({0, 1, 3} : Finset (Fin 4)) hS1).det := by
    simpa [params24] using params24.det_isUnit {0, 1, 3} hS1
  have hS2 : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
  have hunit2 : IsUnit (blakleySubmatrix normal24 ({1, 2, 3} : Finset (Fin 4)) hS2).det := by
    simpa [params24] using params24.det_isUnit {1, 2, 3} hS2
  have linOfUnit (S : Finset (Fin 4)) (hS : S.card = 3)
      (hunit : IsUnit (blakleySubmatrix normal24 S hS).det) :
      LinearIndependent (ZMod 7) (fun i : ↥S => normal24 i.val) := by
    have hrow : LinearIndependent (ZMod 7) (blakleySubmatrix normal24 S hS).row :=
      Matrix.linearIndependent_row_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hunit)
    have hlin0 := hrow.comp (S.orderIsoOfFin hS).symm.toEquiv
      (S.orderIsoOfFin hS).symm.toEquiv.injective
    convert hlin0 with i
    exact congrArg (fun x => normal24 x.val) ((S.orderIsoOfFin hS).apply_symm_apply i).symm
  refine ⟨?_, ?_, blakleySolveOn_eq_of_isUnit hunit1 ![2, 5] 4,
      blakleySolveOn_eq_of_linearIndependent (linOfUnit {1, 2, 3} hS2 hunit2) ![1, 3] 6, ?_⟩
  · dsimp only [blakleyReconstructErrorGame]
    rw [PMF.monad_bind_eq_bind, ProbComp.eval_bind]
    simp [blakleyReconstruct_share_eq params13 (S := {0, 1}) (by decide), PMF.bind_const]
  · exact succWithin_blakleyReconstruct (fun _ => params13) (fun _ => {0, 1}) (fun _ => by decide) _
  · exact succWithin_blakleySolveOn_of_linearIndependent (fun _ => normal24)
      (fun _ => {0, 1, 3}) (fun _ => hS1) (fun _ => linOfUnit {0, 1, 3} hS1 hunit1) _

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

-- Query-bounded unauthorized view privacy (Uniform / AccessScheme / MSP) and `t = 0` break
example :
    Game.IndistinguishableWithin
      (accessSchemeViewGame (fun _ => blakleyUniformAccessScheme params13)
        (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
        (fun _ => ({2} : Finset (Fin 3))) (fun _ => 1) (fun _ => 4) false)
      (accessSchemeViewGame (fun _ => blakleyUniformAccessScheme params13)
        (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 5))
        (fun _ => ({2} : Finset (Fin 3))) (fun _ => 1) (fun _ => 4) true)
      WithinGameQueries (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (accessSchemeViewGame (fun _ => blakleyAccessScheme params24)
          (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod 7))
          (fun _ => ({1, 3} : Finset (Fin 4))) (fun _ => 2) (fun _ => 6) false)
        (accessSchemeViewGame (fun _ => blakleyAccessScheme params24)
          (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod 7))
          (fun _ => ({1, 3} : Finset (Fin 4))) (fun _ => 2) (fun _ => 6) true)
        WithinGameQueries (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (accessSchemeViewGame (fun _ => linearUniformAccessScheme (blakleyMSP params13))
          (fun _ => PMF.uniformOfFintype (LinearKey (blakleyMSP params13)))
          (fun _ => ({0} : Finset (Fin 3))) (fun _ => 0) (fun _ => 3) false)
        (accessSchemeViewGame (fun _ => linearUniformAccessScheme (blakleyMSP params13))
          (fun _ => PMF.uniformOfFintype (LinearKey (blakleyMSP params13)))
          (fun _ => ({0} : Finset (Fin 3))) (fun _ => 0) (fun _ => 3) true)
        WithinGameQueries (fun _ _ => 0) ∧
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
  refine ⟨blakleyUniformView_indistinguishableWithin
      (fun _ => params13) (fun _ => {2}) (fun _ => by decide) _ _ _,
    blakleyAccessScheme_indistinguishableWithin
      (fun _ => params24) (fun _ => PMF.uniformOfFintype _)
      (fun _ => SourceClass.uniformOfFintype_mem_translationInvariant _)
      (fun _ => {1, 3}) (fun _ => by decide) _ _ _,
    blakleyMSPView_indistinguishableWithin
      (fun _ => params13) (fun _ => {0}) (fun _ => by decide) _ _ _, ?_⟩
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

-- Degenerate-tail linear attack (`= 1` view break, `= 1` guess, and `4 / 5` leak-vs-uniform)
example :
    let i0 : ↥({0} : Finset (Fin 2)) := ⟨0, by decide⟩
    let w : ↥({0} : Finset (Fin 2)) → ZMod 5 :=
      blakleySingleTailZeroWeights i0 (degTailNormal 0 0)
    blakleyLinearCombine w (fun i => dotProduct (degTailNormal i.val) (Fin.cons (3 : ZMod 5) ![4]))
        = 3 ∧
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
  let i0 : ↥({0} : Finset (Fin 2)) := ⟨0, by decide⟩
  let w : ↥({0} : Finset (Fin 2)) → ZMod 5 :=
    blakleySingleTailZeroWeights i0 (degTailNormal 0 0)
  have hspan : ∑ i : ↥({0} : Finset (Fin 2)), w i • degTailNormal i.val =
      Pi.single (0 : Fin 2) (1 : ZMod 5) :=
    sum_blakleySingleTailZeroWeights_eq i0 (by decide) (by decide)
  refine ⟨blakleyLinearCombine_share_eq hspan ![4] 3, ?_, ?_⟩
  · refine Game.IndistinguishableWithin.not_of_lt 0 0
      (blakleyLinearDistinguisher (fun _ => {0}) (fun _ => w) (fun _ => 3))
      (fun _ => OracleComp.IsCostBounded.pure _ 0) ?_
    rw [advantage_blakleyShareView_of_span_e0 (fun _ => degTailNormal)
      (fun _ => PMF.uniformOfFintype _) (fun _ => {0}) (fun _ => w) _ _ 0 hspan (by decide)]
    norm_num
  · refine Game.SuccWithin.not_of_lt 0 0
      (blakleyLinearPredictAdversary (fun _ => {0}) (fun _ => w))
      (fun _ => OracleComp.IsCostBounded.pure _ 0) ?_
    rw [succProbability_blakleyLinearPredict (fun _ => degTailNormal)
      (fun _ => PMF.uniformOfFintype _) (fun _ => {0}) (fun _ => w) 0 hspan]
    norm_num

-- Fixed-vs-uniform leakage: `0` under valid `params13` vs exact `4 / 5` on `degTailNormal`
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
        (fun κ q (D : ∀ _, (↥({2} : Finset (Fin 3)) → ZMod 5) → ProbComp Bool) =>
          ∀ v, (D κ v).IsQueryBounded q) (fun _ _ => 0) ∧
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
        (fun κ q (D : ∀ _, (↥({0} : Finset (Fin 2)) → ZMod 5) → ProbComp Bool) =>
          ∀ v, (D κ v).IsQueryBounded q) (fun _ _ => (1 / 2 : ℝ≥0)) := by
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
  refine ⟨indistinguishableWithin_blakleyLeakVsUniform_of_valid
      (fun _ => params13) (fun _ => {2}) (fun _ => by decide) (fun _ => 2) _,
    hadv, ?_⟩
  refine Game.IndistinguishableWithin.not_of_lt 0 0
    (blakleyLinearDistinguisher (fun _ => {0}) (fun _ => w) (fun _ => 2))
    (fun _ => OracleComp.IsCostBounded.pure _ 0) ?_
  rw [hadv]
  norm_num

end CslibFrontierTests.Crypto.ConcreteSsBlakley
