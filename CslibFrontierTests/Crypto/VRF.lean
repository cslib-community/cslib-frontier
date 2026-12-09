/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Crypto.Primitives.VRF
import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.TwoStage
import CslibFrontierTests.Crypto.Pairing
import Mathlib.Tactic.NormNum.Prime

/-!
# VRF Interface and Two-Stage Dodis–Yampolskiy VRF Tests

Ordinary `module` client checks for `CslibFrontier.Crypto.Primitives.VRF` and
`CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.TwoStage` on `primePairing` over `ZMod 23`
(`d23`) and domain `D3 = {0, 1, 2}` (`Q = 2`):

1. **Completeness and malicious-key rejection (positive & negative)**:
   - Positive completeness via `dyVRF_completeOn` and `dyVRFOn_completeOn` at valid `(r, s, x)`.
   - Negative completeness at the forbidden point `s + x = 0` (`verify = false`).
   - Malicious zero-base key rejection (`pk.base = 0` rejected by `dyVRF.verify` for both `(0, 0)`
     and `(1, 1)`, matching unconditional `dyVRF_stronglyUniqueOn`).
2. **Non-vacuous two-stage adaptive & selective distinguishing witnesses**:
   - `winTwoStageAdv`: reads both `pk.base` and `pk.key`, queries the VRF oracle at `x₀ = 0` in
     `phase1` (before the challenge) and at `x₁ = 1` in `phase2` (after the challenge), verifies
     both oracle answers, and checks `yStar = (pk.key + 2)⁻¹ * pk.base` for `x* = 2`.
   - Proves exact `adaptiveGame false = 21 / 23`, `adaptiveGame true = 21 / 529`, and exact
     `adaptiveAdvantage = 462 / 529 > 0` (and identical `selectiveAdvantage = 462 / 529`).
   - Instantiates `VRF.adaptiveAdvantage_eq_card_mul_avg_selective`,
     `adaptiveAdvantage_dyVRFOn_le_qDbdhi` (in the non-trivial regime `|D3| * (2 * |D3| / 23) =
     414 / 529 < 462 / 529`, forcing a strictly positive `Q`-DBDHI advantage `≥ 16 / 529 > 0` for
     `dyAdaptiveToQDBDHI`), and `selectiveAdvantage_dyVRFOn_le_qDbdhi` (forcing a strictly positive
     `Q`-DBDHI advantage `≥ 324 / 529 > 0` for `dySelectiveToQDBDHI`).
3. **Forbidden-query enforcement (pre- and post-challenge negative witnesses)**:
   - `cheatingPhase1Adv` (queries `x*` in `phase1`) and `cheatingPhase2Adv` (queries `x*` in
     `phase2` after receiving `y*`) both satisfy `adaptiveGame false = 0` and
     `adaptiveGame true = 0`.
4. **Abstract `PairingGroupFamily` instantiation via `PairingGroupFamily.fintypeGT`**:
   - Confirms both `selectiveAdvantage_dyVRFOn_le_qDbdhi` and `adaptiveAdvantage_dyVRFOn_le_qDbdhi`
     apply to any abstract `P : PairingGroupFamily` using `P.fintypeGT d`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.VRF

open Cslib Cslib.Crypto Cslib.Crypto.DodisYampolskiyVRF Cslib.Probability
open CslibFrontierTests.Crypto.Pairing CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal

private abbrev d23 : PrimeDesc := ⟨23, by norm_num⟩

private local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

private abbrev D3 : Finset (ZMod 23) := {0, 1, 2}

private lemma hD3_ne : D3.Nonempty := ⟨0, by decide⟩

private lemma hD3_card : D3.card ≤ 2 + 1 := by decide

private abbrev x0 : D3 := ⟨0, by decide⟩
private abbrev x1 : D3 := ⟨1, by decide⟩
private abbrev x2 : D3 := ⟨2, by decide⟩

private local instance : Nonempty D3 := ⟨x0⟩

private lemma primePairing_d23_eval (base s x : ZMod 23) :
    (dyVRF primePairing d23).eval ⟨base, s⟩ x = ((s + x)⁻¹ * base, (s + x)⁻¹ * base) := by
  simp [dyVRF, Params.eval, Params.proof, Params.target, primePairing,
    PairingGroupFamily.ofSmulGenerator, primeFields, PrimeOrderGroupFamily.self]

private lemma primePairing_d23_verify (base key x y π : ZMod 23) :
    (dyVRF primePairing d23).verify ⟨base, key⟩ x y π =
      (decide (base ≠ 0) && decide (π * (key + x) = base ∧ π = y)) := by
  simp [dyVRF, Params.verify, Params.target, primePairing,
    PairingGroupFamily.ofSmulGenerator, primeFields, PrimeOrderGroupFamily.self]

private lemma primePairing_d23_keyGen :
    ProbComp.eval (dyVRFOn primePairing d23 D3).keyGen =
      (PMF.uniformOfFintype (ZMod 23)ˣ).bind fun r =>
        (PMF.uniformOfFintype (ZMod 23)).bind fun s =>
          PMF.pure (⟨(r : ZMod 23), s⟩, ⟨(r : ZMod 23), s⟩) := by
  simp only [dyVRFOn, dyVRF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    primePairing, PairingGroupFamily.ofSmulGenerator, primeFields, PrimeOrderGroupFamily.self,
    smul_eq_mul, mul_one]

/-! ### 1. Completeness and malicious-key rejection (positive & negative) -/

example :
    let sk : DYSecretKey primePairing d23 := ⟨(3 : ZMod 23), (5 : ZMod 23)⟩
    let pk : DYPublicKey primePairing d23 := ⟨(3 : ZMod 23), (5 : ZMod 23)⟩
    let ⟨y, π⟩ := (dyVRF primePairing d23).eval sk (2 : ZMod 23)
    let ⟨yD, πD⟩ := (dyVRFOn primePairing d23 D3).eval sk x2
    (dyVRF primePairing d23).verify pk (2 : ZMod 23) y π = true ∧
      (dyVRFOn primePairing d23 D3).verify pk x2 yD πD = true := by
  have hsupp :
      ((⟨(3 : ZMod 23), (5 : ZMod 23)⟩ : DYPublicKey primePairing d23),
       (⟨(3 : ZMod 23), (5 : ZMod 23)⟩ : DYSecretKey primePairing d23)) ∈
        (ProbComp.eval (dyVRF primePairing d23).keyGen).support := by
    have hkg :
        ProbComp.eval (dyVRF primePairing d23).keyGen =
          (PMF.uniformOfFintype (ZMod 23)ˣ).bind fun r =>
            (PMF.uniformOfFintype (ZMod 23)).bind fun s =>
              PMF.pure (⟨(r : ZMod 23), s⟩, ⟨(r : ZMod 23), s⟩) := primePairing_d23_keyGen
    rw [hkg, PMF.mem_support_bind_iff]
    refine ⟨Units.mk0 (3 : ZMod 23) (by decide), by simp, ?_⟩
    rw [PMF.mem_support_bind_iff]
    refine ⟨(5 : ZMod 23), by simp, ?_⟩
    simp
  exact ⟨dyVRF_completeOn primePairing d23 _ _ hsupp (2 : ZMod 23) (by decide),
    dyVRFOn_completeOn primePairing d23 D3 _ _ hsupp x2 (by decide)⟩

/-- Negative completeness check: at the forbidden point `s + x = 0` (`s = 21`, `x = 2` in
`ZMod 23`), verification rejects `eval`. -/
example :
    let sk : DYSecretKey primePairing d23 := ⟨(3 : ZMod 23), (21 : ZMod 23)⟩
    let pk : DYPublicKey primePairing d23 := ⟨(3 : ZMod 23), (21 : ZMod 23)⟩
    let p := (dyVRF primePairing d23).eval sk (2 : ZMod 23)
    (dyVRF primePairing d23).verify pk (2 : ZMod 23) p.1 p.2 = false := by
  dsimp only
  rw [primePairing_d23_eval, primePairing_d23_verify]
  decide

/-- Malicious-key rejection check: a malformed public key with `pk.base = 0` and `pk.key + x = 0`
is rejected by `dyVRF.verify` for both `(0, 0)` and `(1, 1)`, enabling unconditional strong
uniqueness (`dyVRF_stronglyUniqueOn`). -/
example :
    let pk : DYPublicKey primePairing d23 := ⟨(0 : ZMod 23), (21 : ZMod 23)⟩
    (dyVRF primePairing d23).verify pk (2 : ZMod 23) (0 : ZMod 23) (0 : ZMod 23) = false ∧
    (dyVRF primePairing d23).verify pk (2 : ZMod 23) (1 : ZMod 23) (1 : ZMod 23) = false := by
  simp only [primePairing_d23_verify]
  decide

/-! ### 2. Positive-advantage two-stage adaptive & selective distinguishing witnesses -/

/-- Concrete two-stage adaptive distinguisher on `primePairing` at `d23` (`D3 = {0, 1, 2}`):
queries `x₀ = 0` before the challenge (verifying the answer), chooses `x* = 2`, queries `x₁ = 1`
**after** receiving `y*` (verifying the answer), and tests `y* = (pk.key + 2)⁻¹ * pk.base`. -/
private noncomputable abbrev winTwoStageAdv :
    VRF.AdaptiveAdversary (DYPublicKey primePairing d23) D3 (ZMod 23) (ZMod 23) where
  State := DYPublicKey primePairing d23 × Bool
  phase1 pk := do
    let ⟨y₀, π₀⟩ ← ProbOracleComp.query x0
    let ok₀ := (dyVRFOn primePairing d23 D3).verify pk x0 y₀ π₀
    pure (x2, (pk, ok₀))
  phase2 yStar st := do
    let ⟨pk, ok₀⟩ := st
    let ⟨y₁, π₁⟩ ← ProbOracleComp.query x1
    let ok₁ := (dyVRFOn primePairing d23 D3).verify pk x1 y₁ π₁
    pure (ok₀ && ok₁ && decide (yStar = (pk.key + 2)⁻¹ * pk.base))

private lemma verify_self_eq_ne_zero (r : (ZMod 23)ˣ) (t : ZMod 23) :
    (decide ((r : ZMod 23) ≠ 0) &&
      decide (t⁻¹ * (r : ZMod 23) * t = (r : ZMod 23) ∧
        t⁻¹ * (r : ZMod 23) = t⁻¹ * (r : ZMod 23))) = decide (t ≠ 0) := by
  have hr : (r : ZMod 23) ≠ 0 := r.ne_zero
  simp only [decide_eq_true hr, Bool.true_and, and_true, decide_eq_decide]
  constructor
  · intro h ht
    rw [ht, mul_zero] at h
    exact hr h.symm
  · intro ht
    rw [mul_right_comm, inv_mul_cancel₀ ht, one_mul]

private lemma runLogged_winTwoStage_phase1 (r : (ZMod 23)ˣ) (s : ZMod 23) :
    let pk : DYPublicKey primePairing d23 := ⟨(r : ZMod 23), s⟩
    let sk : DYSecretKey primePairing d23 := ⟨(r : ZMod 23), s⟩
    VRF.runLogged ((dyVRFOn primePairing d23 D3).eval sk) (winTwoStageAdv.phase1 pk) [] =
      pure ((x2, (pk, decide (s ≠ 0))), [x0]) := by
  simp only [VRF.runLogged, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
  dsimp only [StateT.run, dyVRFOn]
  rw [pure_bind, primePairing_d23_eval, primePairing_d23_verify, add_zero,
    verify_self_eq_ne_zero r s]

private lemma runLogged_winTwoStage_phase2 (r : (ZMod 23)ˣ) (s yStar : ZMod 23) (ok₀ : Bool)
    (qs : List D3) :
    let pk : DYPublicKey primePairing d23 := ⟨(r : ZMod 23), s⟩
    let sk : DYSecretKey primePairing d23 := ⟨(r : ZMod 23), s⟩
    VRF.runLogged ((dyVRFOn primePairing d23 D3).eval sk) (winTwoStageAdv.phase2 yStar (pk, ok₀))
      qs =
      pure (ok₀ && decide (s + 1 ≠ 0) && decide (yStar = (s + 2)⁻¹ * (r : ZMod 23)), x1 :: qs) := by
  simp only [VRF.runLogged, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
  dsimp only [StateT.run, dyVRFOn]
  rw [pure_bind, primePairing_d23_eval, primePairing_d23_verify,
    verify_self_eq_ne_zero r (s + 1)]

private lemma winTwoStage_good_card :
    (Finset.univ.filter fun s : ZMod 23 => s ≠ 0 ∧ s + 1 ≠ 0).card = 21 :=
  by decide

private lemma adaptiveGame_winTwoStage_false :
    (dyVRFOn primePairing d23 D3).adaptiveGame false winTwoStageAdv true = (21 : ℝ≥0∞) / 23 := by
  have hnotmem : x2 ∉ ([x1, x0] : List D3) := by decide
  simp only [VRF.adaptiveGame, VRF.adaptiveExperiment, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, primePairing_d23_keyGen, PMF.bind_bind, PMF.pure_bind]
  trans (((PMF.uniformOfFintype (ZMod 23)ˣ).bind fun _ =>
      (PMF.uniformOfFintype (ZMod 23)).bind fun s =>
        PMF.pure (decide (s ≠ 0 ∧ s + 1 ≠ 0))) true)
  · congr 1
    congr 1
    funext r
    congr 1
    funext s
    rw [runLogged_winTwoStage_phase1 r s]
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    rw [runLogged_winTwoStage_phase2 r s _ _ [x0]]
    simp only [ProbComp.eval_pure, PMF.pure_bind, hnotmem, not_false_eq_true, decide_true,
      Bool.and_true]
    change PMF.pure (decide (s ≠ 0) && decide (s + 1 ≠ 0) &&
      decide (((dyVRF primePairing d23).eval ⟨(r : ZMod 23), s⟩ (2 : ZMod 23)).1 =
        (s + 2)⁻¹ * (r : ZMod 23))) = _
    rw [primePairing_d23_eval]
    simp [Bool.decide_and]
  · rw [PMF.bind_const, PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, ZMod.card, PMF.pure_apply, eq_comm (a := true),
      decide_eq_true_eq, mul_ite, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
      winTwoStage_good_card, div_eq_mul_inv, mul_comm]
    norm_num

private lemma adaptiveGame_winTwoStage_true :
    (dyVRFOn primePairing d23 D3).adaptiveGame true winTwoStageAdv true = (21 : ℝ≥0∞) / 529 := by
  have hnotmem : x2 ∉ ([x1, x0] : List D3) := by decide
  simp only [VRF.adaptiveGame, VRF.adaptiveExperiment, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, primePairing_d23_keyGen, PMF.bind_bind,
    PMF.pure_bind]
  rw [PMF.bind_apply, tsum_fintype]
  trans (∑ _r : (ZMod 23)ˣ, (Fintype.card (ZMod 23)ˣ : ℝ≥0∞)⁻¹ * ((21 : ℝ≥0∞) / 529))
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [PMF.uniformOfFintype_apply]
    congr 1
    rw [PMF.bind_apply, tsum_fintype]
    trans (∑ s : ZMod 23, (23 : ℝ≥0∞)⁻¹ * if s ≠ 0 ∧ s + 1 ≠ 0 then (23 : ℝ≥0∞)⁻¹ else 0)
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [PMF.uniformOfFintype_apply, ZMod.card]
      congr 1
      rw [runLogged_winTwoStage_phase1 r s]
      simp only [ProbComp.eval_pure, PMF.pure_bind]
      simp_rw [runLogged_winTwoStage_phase2 r s _ _ [x0]]
      simp only [ProbComp.eval_pure, PMF.pure_bind, hnotmem, not_false_eq_true, decide_true,
        Bool.and_true]
      split_ifs with hgood
      · have htrue : (decide (s ≠ 0) && decide (s + 1 ≠ 0)) = true := by
          simp [hgood.1, hgood.2]
        simp only [htrue, Bool.true_and, PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply,
          ZMod.card, PMF.pure_apply, eq_comm (a := true)]
        rw [Finset.sum_eq_single ((s + 2)⁻¹ * (r : ZMod 23))]
        · simp
        · intro y _ hy
          simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [PMF.bind_apply, tsum_fintype, PMF.pure_apply, eq_comm (a := true),
          Bool.and_eq_true, decide_eq_true_eq]
        refine Finset.sum_eq_zero fun y _ => ?_
        have hfalse : ¬((s ≠ 0 ∧ s + 1 ≠ 0) ∧ y = (s + 2)⁻¹ * (r : ZMod 23)) :=
          fun h => hgood h.1
        simp [hfalse]
    · simp only [mul_ite, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, winTwoStage_good_card]
      rw [div_eq_mul_inv, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (ZMod 23)ˣ : ℝ≥0∞) ≠ 0 := by simp
    rw [← mul_assoc, ENNReal.mul_inv_cancel hcard (ENNReal.natCast_ne_top _), one_mul]

private lemma adaptiveAdvantage_winTwoStage :
    (dyVRFOn primePairing d23 D3).adaptiveAdvantage winTwoStageAdv = (462 : ℝ≥0) / 529 := by
  apply NNReal.coe_injective
  rw [VRF.adaptiveAdvantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    adaptiveGame_winTwoStage_false, adaptiveGame_winTwoStage_true]
  norm_num

/-- Non-vacuity check for `VRF.adaptiveAdvantage_eq_card_mul_avg_selective` with exact positive
LHS `462 / 529`. -/
example :
    (462 : ℝ≥0) / 529 =
      (Fintype.card D3 : ℝ≥0) *
        Game.advantage
          ((PMF.uniformOfFintype D3).bind fun xStar =>
            (dyVRFOn primePairing d23 D3).selectiveGame false xStar
              (VRF.adaptiveToSelective xStar winTwoStageAdv))
          ((PMF.uniformOfFintype D3).bind fun xStar =>
            (dyVRFOn primePairing d23 D3).selectiveGame true xStar
              (VRF.adaptiveToSelective xStar winTwoStageAdv)) := by
  rw [← adaptiveAdvantage_winTwoStage]
  exact VRF.adaptiveAdvantage_eq_card_mul_avg_selective (dyVRFOn primePairing d23 D3) winTwoStageAdv

/-- Non-vacuity check for `adaptiveAdvantage_dyVRFOn_le_qDbdhi`: at `d23` with `D3 = {0, 1, 2}`,
the adaptive LHS `462 / 529` exceeds `|D3| * (2 * |D3| / 23) = 414 / 529`, forcing a strictly
positive `Q`-DBDHI distinguishing advantage `≥ 16 / 529` for `dyAdaptiveToQDBDHI`. -/
example :
    (16 : ℝ≥0) / 529 ≤
      Game.advantage
        (primePairing.qDbdhiRealGame (fun _ => 2) (fun _ => PMF.pure d23)
          (dyAdaptiveToQDBDHI primePairing d23 D3 hD3_ne winTwoStageAdv) 0)
        (primePairing.qDbdhiRandomGame (fun _ => 2) (fun _ => PMF.pure d23)
          (dyAdaptiveToQDBDHI primePairing d23 D3 hD3_ne winTwoStageAdv) 0) := by
  set adv := Game.advantage
    (primePairing.qDbdhiRealGame (fun _ => 2) (fun _ => PMF.pure d23)
      (dyAdaptiveToQDBDHI primePairing d23 D3 hD3_ne winTwoStageAdv) 0)
    (primePairing.qDbdhiRandomGame (fun _ => 2) (fun _ => PMF.pure d23)
      (dyAdaptiveToQDBDHI primePairing d23 D3 hD3_ne winTwoStageAdv) 0)
  have h := adaptiveAdvantage_dyVRFOn_le_qDbdhi primePairing d23 D3 hD3_ne hD3_card winTwoStageAdv
  rw [adaptiveAdvantage_winTwoStage] at h
  have hcard : D3.card = 3 := by decide
  have hord : primePairing.G₀.order d23 = 23 := rfl
  have h3 : (3 : ℝ≥0) * ((16 : ℝ≥0) / 529 + 2 * (3 : ℝ≥0) / 23) ≤
      (3 : ℝ≥0) * (adv + 2 * (3 : ℝ≥0) / 23) := by
    calc (3 : ℝ≥0) * ((16 : ℝ≥0) / 529 + 2 * (3 : ℝ≥0) / 23)
        = (462 : ℝ≥0) / 529 := by norm_num
      _ ≤ (3 : ℝ≥0) * (adv + 2 * (3 : ℝ≥0) / 23) := by simpa [hcard, hord] using h
  exact (add_le_add_iff_right (2 * (3 : ℝ≥0) / 23)).mp (le_of_mul_le_mul_left h3 (by norm_num))

private lemma selectiveAdvantage_winTwoStage :
    (dyVRFOn primePairing d23 D3).selectiveAdvantage x2
      (VRF.adaptiveToSelective x2 winTwoStageAdv) = (462 : ℝ≥0) / 529 := by
  have heq : ∀ b : Bool,
      (dyVRFOn primePairing d23 D3).selectiveGame b x2
        (VRF.adaptiveToSelective x2 winTwoStageAdv) true =
      (dyVRFOn primePairing d23 D3).adaptiveGame b winTwoStageAdv true := by
    intro b
    have havg := VRF.adaptiveGame_eq_card_mul_avg_selectiveGame (dyVRFOn primePairing d23 D3) b
      winTwoStageAdv
    have hother : ∀ x : D3, x ≠ x2 →
        (dyVRFOn primePairing d23 D3).selectiveGame b x
          (VRF.adaptiveToSelective x winTwoStageAdv) true = 0 := by
      intro x hx
      have hne : x2 ≠ x := hx.symm
      have h0 : ∀ pk sk y,
          ProbComp.eval (VRF.runWithout x
            (fun q => pure ((dyVRFOn primePairing d23 D3).eval sk q.val))
            (VRF.adaptiveToSelective x winTwoStageAdv pk y)) = PMF.pure false := by
        intro pk sk y
        simp only [VRF.adaptiveToSelective, winTwoStageAdv, VRF.runWithout, VRF.runGuard,
          ProbOracleComp.query, OracleComp.interpret_bind, OracleComp.interpret_query,
          OracleComp.interpret_pure, OracleComp.sumHandler, OptionT.run_bind, ProbComp.eval_map]
        split_ifs
        · simp [PMF.pure_map]
        · simp [hne, PMF.pure_map]
      cases b <;> (
        simp only [VRF.selectiveGame, VRF.selectiveExperiment, Bool.false_eq_true, ↓reduceIte,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
        simp_rw [h0]
        simp [PMF.bind_const])
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single x2] at havg
    · simp only [PMF.uniformOfFintype_apply, ← mul_assoc] at havg
      have hcard : (Fintype.card D3 : ℝ≥0∞) ≠ 0 := by simp
      rw [ENNReal.mul_inv_cancel hcard (ENNReal.natCast_ne_top _), one_mul] at havg
      exact havg.symm
    · intro x _ hx
      simp [hother x hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  apply NNReal.coe_injective
  rw [VRF.selectiveAdvantage, Game.coe_advantage, Game.coe_succProbability,
    Game.coe_succProbability, heq false, heq true,
    adaptiveGame_winTwoStage_false, adaptiveGame_winTwoStage_true]
  norm_num

/-- Non-vacuity check for `selectiveAdvantage_dyVRFOn_le_qDbdhi`: the selective LHS `462 / 529`
exceeds the additive bad-event error `2 * 3 / 23 = 138 / 529`, forcing a strictly positive
`Q`-DBDHI distinguishing advantage `≥ 324 / 529` for `dySelectiveToQDBDHI`. -/
example :
    (324 : ℝ≥0) / 529 ≤
      Game.advantage
        (primePairing.qDbdhiRealGame (fun _ => 2) (fun _ => PMF.pure d23)
          (dySelectiveToQDBDHI primePairing d23 D3 x2
            (VRF.adaptiveToSelective x2 winTwoStageAdv)) 0)
        (primePairing.qDbdhiRandomGame (fun _ => 2) (fun _ => PMF.pure d23)
          (dySelectiveToQDBDHI primePairing d23 D3 x2
            (VRF.adaptiveToSelective x2 winTwoStageAdv)) 0) := by
  set adv := Game.advantage
    (primePairing.qDbdhiRealGame (fun _ => 2) (fun _ => PMF.pure d23)
      (dySelectiveToQDBDHI primePairing d23 D3 x2
        (VRF.adaptiveToSelective x2 winTwoStageAdv)) 0)
    (primePairing.qDbdhiRandomGame (fun _ => 2) (fun _ => PMF.pure d23)
      (dySelectiveToQDBDHI primePairing d23 D3 x2
        (VRF.adaptiveToSelective x2 winTwoStageAdv)) 0)
  have h := selectiveAdvantage_dyVRFOn_le_qDbdhi primePairing d23 D3 x2 hD3_card
    (VRF.adaptiveToSelective x2 winTwoStageAdv)
  rw [selectiveAdvantage_winTwoStage] at h
  have hcard : D3.card = 3 := by decide
  have hord : primePairing.G₀.order d23 = 23 := rfl
  have h1 : (324 : ℝ≥0) / 529 + 2 * (3 : ℝ≥0) / 23 ≤ adv + 2 * (3 : ℝ≥0) / 23 := by
    calc (324 : ℝ≥0) / 529 + 2 * (3 : ℝ≥0) / 23
        = (462 : ℝ≥0) / 529 := by norm_num
      _ ≤ adv + 2 * (3 : ℝ≥0) / 23 := by simpa [hcard, hord] using h
  exact (add_le_add_iff_right (2 * (3 : ℝ≥0) / 23)).mp h1

/-! ### 3. Negative witnesses: pre- and post-challenge forbidden queries abort -/

private lemma adaptiveGame_eq_zero_of_forbidden
    (A : VRF.AdaptiveAdversary (DYPublicKey primePairing d23) D3 (ZMod 23) (ZMod 23))
    (isRandom : Bool) (xStar : D3) (st : A.State) (qs₁ qs₂ : List D3) (b : Bool)
    (h1 : ∀ pk sk, VRF.runLogged ((dyVRFOn primePairing d23 D3).eval sk) (A.phase1 pk) [] =
      pure ((xStar, st), qs₁))
    (h2 : ∀ sk yStar,
      VRF.runLogged ((dyVRFOn primePairing d23 D3).eval sk) (A.phase2 yStar st) qs₁ =
        pure (b, qs₂))
    (hmem : xStar ∈ qs₂) :
    (dyVRFOn primePairing d23 D3).adaptiveGame isRandom A true = 0 := by
  cases isRandom <;> (
    simp only [VRF.adaptiveGame, VRF.adaptiveExperiment, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_bind]
    trans (((ProbComp.eval (dyVRFOn primePairing d23 D3).keyGen).bind fun _ => PMF.pure false) true)
    · congr 1
      congr 1
      funext ⟨pk, sk⟩
      rw [h1 pk sk]
      simp only [ProbComp.eval_pure, PMF.pure_bind]
      simp_rw [h2 sk]
      simp [hmem, PMF.bind_const]
    · simp [PMF.bind_const])

/-- Negative witness: an adaptive adversary that queries its challenge `x*` during `phase1` is
rejected (`adaptiveGame = 0` in both worlds). -/
private abbrev cheatingPhase1Adv :
    VRF.AdaptiveAdversary (DYPublicKey primePairing d23) D3 (ZMod 23) (ZMod 23) where
  State := Unit
  phase1 _ := do
    let _ ← ProbOracleComp.query x2
    pure (x2, ())
  phase2 _ _ := pure true

example (isRandom : Bool) :
    (dyVRFOn primePairing d23 D3).adaptiveGame isRandom cheatingPhase1Adv true = 0 :=
  adaptiveGame_eq_zero_of_forbidden cheatingPhase1Adv isRandom x2 () [x2] [x2] true
    (fun _ _ => by
      simp only [VRF.runLogged, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
        ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
      dsimp only [StateT.run]
      rw [pure_bind])
    (fun _ _ => rfl) (List.mem_singleton_self x2)

/-- Negative witness: an adaptive adversary that obeys `phase1` but queries `x*` during
post-challenge `phase2` is still rejected (`adaptiveGame = 0` in both worlds). -/
private abbrev cheatingPhase2Adv :
    VRF.AdaptiveAdversary (DYPublicKey primePairing d23) D3 (ZMod 23) (ZMod 23) where
  State := Unit
  phase1 _ := do
    let _ ← ProbOracleComp.query x0
    pure (x2, ())
  phase2 _ _ := do
    let _ ← ProbOracleComp.query x2
    pure true

example (isRandom : Bool) :
    (dyVRFOn primePairing d23 D3).adaptiveGame isRandom cheatingPhase2Adv true = 0 :=
  adaptiveGame_eq_zero_of_forbidden cheatingPhase2Adv isRandom x2 () [x0] [x2, x0] true
    (fun _ _ => by
      simp only [VRF.runLogged, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
        ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
      dsimp only [StateT.run]
      rw [pure_bind])
    (fun _ _ => by
      simp only [VRF.runLogged, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
        ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
      dsimp only [StateT.run]
      rw [pure_bind])
    List.mem_cons_self

/-! ### 4. Abstract `PairingGroupFamily` instantiation via `PairingGroupFamily.fintypeGT` -/

example (P : PairingGroupFamily) (d : P.G₀.Desc) {Q : ℕ}
    (D : Finset (ZMod (P.G₀.order d))) (hDne : D.Nonempty) (hD : D.card ≤ Q + 1)
    (xStar : D)
    (ASel : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d))
    (AAdp : VRF.AdaptiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d)) :
    letI := P.fintypeGT d
    (dyVRFOn P d D).selectiveAdvantage xStar ASel ≤
        Game.advantage
          (P.qDbdhiRealGame (fun _ => Q) (fun _ => PMF.pure d)
            (dySelectiveToQDBDHI P d D xStar ASel) 0)
          (P.qDbdhiRandomGame (fun _ => Q) (fun _ => PMF.pure d)
            (dySelectiveToQDBDHI P d D xStar ASel) 0) +
          2 * (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0) ∧
      (dyVRFOn P d D).adaptiveAdvantage AAdp ≤
        (D.card : ℝ≥0) *
          (Game.advantage
            (P.qDbdhiRealGame (fun _ => Q) (fun _ => PMF.pure d)
              (dyAdaptiveToQDBDHI P d D hDne AAdp) 0)
            (P.qDbdhiRandomGame (fun _ => Q) (fun _ => PMF.pure d)
              (dyAdaptiveToQDBDHI P d D hDne AAdp) 0) +
            2 * (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0)) := by
  let _ := P.fintypeGT d
  exact ⟨selectiveAdvantage_dyVRFOn_le_qDbdhi P d D xStar hD ASel,
    adaptiveAdvantage_dyVRFOn_le_qDbdhi P d D hDne hD AAdp⟩

end CslibFrontierTests.Crypto.VRF
