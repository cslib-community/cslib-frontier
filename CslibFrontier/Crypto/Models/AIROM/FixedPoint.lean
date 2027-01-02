/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fixed-Point Preprocessing Bounds for Uniform Random Oracles

Generic combinatorics and `AI-ROM` lower bounds for offline preprocessing adversaries that scan an
injective embedding `emb : R -> D` for a fixed point `H (emb r) = r`.

## Main results

* `Cslib.Crypto.AIROM.card_avoid_emb_eq`: exact count of functions `H : D -> R` avoiding fixed
  points along an injection `emb : R -> D`.
* `Cslib.Crypto.AIROM.prob_uniformOracle_exists_fixedPoint_eq`: exact probability
  `1 - (1 - 1 / |R|) ^ |R|` that a uniform random oracle has a fixed point along `emb`.
* `Cslib.Crypto.AIROM.succProbability_airom_of_fixedPoint_ge`: lower bound on `airomGame` success
  probability whenever a fixed point guarantees acceptance.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-- Exact count of functions `H : D -> R` with `H (emb r) != r` for every `r : R`, given an
injection `emb : R -> D`. -/
public theorem card_avoid_emb_eq {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] (emb : R → D) (hemb : Function.Injective emb) :
    (Finset.univ.filter fun H : D → R => ∀ r : R, H (emb r) ≠ r).card =
      (Fintype.card R - 1) ^ Fintype.card R *
        (Fintype.card R) ^ (Fintype.card D - Fintype.card R) := by
  let S : Finset (D → R) := Finset.univ.filter fun H => ∀ r : R, H (emb r) ≠ r
  let eqv : {H : D → R // ∀ r : R, H (emb r) ≠ r} ≃
      (∀ d : D, {y : R // ∀ r : R, emb r = d → y ≠ r}) :=
    { toFun := fun H d => ⟨H.val d, fun r hr => hr ▸ H.property r⟩
      invFun := fun f => ⟨fun d => (f d).val, fun r => (f (emb r)).property r rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfiber (d : D) :
      Fintype.card {y : R // ∀ r : R, emb r = d → y ≠ r} =
        if d ∈ Finset.univ.image emb then Fintype.card R - 1 else Fintype.card R := by
    by_cases hd : d ∈ Finset.univ.image emb
    · simp only [hd, ↓reduceIte]
      obtain ⟨r₀, _, rfl⟩ := Finset.mem_image.mp hd
      have heq : {y : R // ∀ r : R, emb r = emb r₀ → y ≠ r} ≃ {y : R // y ≠ r₀} :=
        Equiv.subtypeEquivRight fun y => ⟨fun h => h r₀ rfl, fun h r hr => hemb hr ▸ h⟩
      rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_subtype_eq r₀]
    · simp only [hd, ↓reduceIte]
      have heq : {y : R // ∀ r : R, emb r = d → y ≠ r} ≃ R :=
        { toFun := Subtype.val
          invFun := fun y =>
            ⟨y, fun r hr => absurd (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩) hd⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Fintype.card_congr heq
  rw [show S.card = Fintype.card {H : D → R // ∀ r : R, H (emb r) ≠ r} from
      (Fintype.card_subtype _).symm,
    Fintype.card_congr eqv, Fintype.card_pi]
  simp_rw [hfiber, Finset.prod_ite, Finset.prod_const]
  have himg : (Finset.univ.filter fun d : D => d ∈ Finset.univ.image emb).card =
      Fintype.card R := by
    rw [show (Finset.univ.filter fun d : D => d ∈ Finset.univ.image emb) = Finset.univ.image emb by
      ext d
      simp, Finset.card_image_of_injective _ hemb, Finset.card_univ]
  have hcompl : (Finset.univ.filter fun d : D => d ∉ Finset.univ.image emb).card =
      Fintype.card D - Fintype.card R := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D))
      (fun d => d ∈ Finset.univ.image emb)
    rw [himg, Finset.card_univ] at hadd
    omega
  rw [himg, hcompl]

/-- Exact probability `1 - (1 - 1 / |R|) ^ |R|` that a uniform random oracle `H : D -> R` admits a
fixed point `H (emb r) = r` along an injection `emb : R -> D`. -/
public theorem prob_uniformOracle_exists_fixedPoint_eq {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    (emb : R → D) (hemb : Function.Injective emb) :
    Pr[uniformOracle D R, {H | ∃ r : R, H (emb r) = r}] =
      1 - (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card R := by
  classical
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hRD : Fintype.card R ≤ Fintype.card D := Fintype.card_le_of_injective emb hemb
  let S : Finset (D → R) := Finset.univ.filter fun H => ∀ r : R, H (emb r) ≠ r
  have hsum : Pr[uniformOracle D R, {H | ∃ r : R, H (emb r) = r}] +
      Pr[uniformOracle D R, {H | ∀ r : R, H (emb r) ≠ r}] = 1 := by
    rw [Probability.PMF.toOuterMeasure_apply_toReal, Probability.PMF.toOuterMeasure_apply_toReal,
      ← Finset.sum_add_distrib]
    trans ∑ H : D → R, (uniformOracle D R H).toReal
    · refine Finset.sum_congr rfl fun H _ => ?_
      by_cases hex : ∃ r : R, H (emb r) = r
      · have hnot : ¬ ∀ r : R, H (emb r) ≠ r := by
          push Not
          exact hex
        simp [hex, hnot]
      · have hall : ∀ r : R, H (emb r) ≠ r := by
          push Not at hex
          exact hex
        simp [hall]
    · exact Probability.PMF.sum_toReal (uniformOracle D R)
  have hcomp : Pr[uniformOracle D R, {H | ∀ r : R, H (emb r) ≠ r}] =
      (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card R := by
    rw [Probability.PMF.toOuterMeasure_apply_toReal]
    trans (S.card : ℝ) / (Fintype.card R : ℝ) ^ Fintype.card D
    · simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fun,
        Nat.cast_pow, div_eq_mul_inv, Set.mem_ofPred_eq, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul]
      congr 2
    · rw [card_avoid_emb_eq emb hemb, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_sub (Fintype.card_pos (α := R)), Nat.cast_one]
      have hpow : (Fintype.card R : ℝ) ^ Fintype.card D =
          (Fintype.card R : ℝ) ^ Fintype.card R *
            (Fintype.card R : ℝ) ^ (Fintype.card D - Fintype.card R) := by
        rw [← pow_add, Nat.add_sub_of_le hRD]
      rw [hpow, mul_div_mul_right _ _ (by positivity), ← div_pow, sub_div, div_self hR_pos.ne']
  linarith

/-- If an `AIROMAdversary` succeeds with probability `1` on every oracle admitting a fixed point
along an injection `emb : R -> D`, then its `airomGame` success probability is at least
`1 - (1 - 1 / |R|) ^ |R|`. -/
public theorem succProbability_airom_of_fixedPoint_ge {D R γ α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] {S : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (A : AIROMAdversary D R S γ α) (emb : R → D) (hemb : Function.Injective emb)
    (hwin : ∀ H : D → R, (∃ r : R, H (emb r) = r) →
      ProbComp.eval ((exp (A.online (A.preprocess H))).run fun x => pure (H x)) = PMF.pure true) :
    1 - (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card R ≤
      (Game.succProbability (airomGame exp A) : ℝ) := by
  classical
  rw [← prob_uniformOracle_exists_fixedPoint_eq emb hemb,
    Probability.PMF.toOuterMeasure_apply_toReal, Game.coe_succProbability, airomGame,
    Probability.PMF.bind_apply_toReal]
  refine Finset.sum_le_sum fun H _ => ?_
  by_cases hex : ∃ r : R, H (emb r) = r
  · rw [Set.mem_ofPred_eq, ite_eq_left hex, hwin H hex]
    simp
  · rw [Set.mem_ofPred_eq, ite_eq_right hex]
    positivity

end Cslib.Crypto.AIROM
