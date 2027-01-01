/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.BFROM
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Adaptive Pseudorandomness for Salted Public-Key VRFs

This module lifts the concrete `(P, T)`-`BF-ROM` adaptive pseudorandomness bounds of
`CslibFrontier.Crypto.Models.AIROM.SaltedVRF.BFROM` to `(S, T)`-`AI-ROM` adversaries via
`Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_of_le`, proving:

* Concrete `(P, slack)` bounds for every `1 <= P` and `0 < slack` (both for arbitrary `keyGen` and
  for uniform secret keys with injective `spec.pkOf`, in proof-hitting and publicly verifiable
  proof-extraction forms).
* Asymptotic `Negligible` lifts via `Cslib.Crypto.negligible_iff_eventually_le_inv_pow` over the
  polynomial-factor bit-fixing budget family
  `P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1))`, avoiding any
  hardwired exponential `P` in the bit-fixing proof-unpredictability assumption.

## Main results

* `Cslib.Crypto.AIROM.airom_saltedVrf_le_of_pkProb`,
  `Cslib.Crypto.AIROM.airom_saltedVrf_le`,
  `Cslib.Crypto.AIROM.airom_saltedVrf_le_of_injective`,
  `Cslib.Crypto.AIROM.airom_saltedVrf_le_forge`,
  `Cslib.Crypto.AIROM.airom_saltedVrf_le_forge_of_injective`: concrete `(S, T)`-`AI-ROM` bounds.
* `Cslib.Crypto.AIROM.negligible_airom_saltedVrf`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedVrf_of_injective`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedVrf_of_forge`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedVrf_of_forge_injective`: asymptotic `AI-ROM`
  adaptive pseudorandomness theorems.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Concrete `AI-ROM` Adaptive Pseudorandomness Bounds -/

section ConcreteAIROM

variable {Salt PK SK X Out Proof State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype PK] [DecidableEq PK] [Fintype X] [DecidableEq X]
  [Fintype Out] [Nonempty Out] [Fintype Proof] [DecidableEq Proof]

/-- **AI-ROM Salted VRF Adaptive Pseudorandomness Bound** (general `keyGen` with max public-key
probability `pMax`). -/
public theorem airom_saltedVrf_le_of_pkProb {S q T P : ℕ}
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK) {pMax : ℝ}
    (hpMax : ∀ pk : PK, (ProbComp.eval (spec.pkOf <$> keyGen) pk).toReal ≤ pMax)
    (A : SaltedVRFAdversary Salt PK X Out Proof State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedVRFDomain Salt PK X Proof) Out P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedVrfHitExperiment spec keyGen q)
        (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedVrfRealGame spec keyGen q A)
      (saltedVrfIdealGame spec keyGen q A) : ℝ) ≤
      (P : ℝ) * pMax / (Fintype.card Salt : ℝ) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * T + (q + 1) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedVrfRealExperiment spec keyGen q)
    (saltedVrfIdealExperiment spec keyGen q)
    (fun _ hB => isQueryBounded_saltedVrfRealExperiment spec keyGen hB)
    (fun _ hB => (isQueryBounded_saltedVrfIdealExperiment spec keyGen hB).mono (by omega))
    A hA hP hslack fun O σ =>
      (bfrom_saltedVrf_le_of_pkProb O spec keyGen hpMax (A.online σ)).trans
        (add_le_add le_rfl (hHit O σ))

/-- **AI-ROM Salted VRF Adaptive Pseudorandomness Bound** (arbitrary `keyGen`). -/
public theorem airom_saltedVrf_le {S q T P : ℕ}
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK)
    (A : SaltedVRFAdversary Salt PK X Out Proof State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedVRFDomain Salt PK X Proof) Out P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedVrfHitExperiment spec keyGen q)
        (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedVrfRealGame spec keyGen q A)
      (saltedVrfIdealGame spec keyGen q A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * T + (q + 1) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  simpa only [mul_one] using airom_saltedVrf_le_of_pkProb spec keyGen (pMax := 1)
    (fun pk => Probability.PMF.toReal_apply_le_one _ pk) A hA hP hslack hHit

/-- **AI-ROM Salted VRF Adaptive Pseudorandomness Bound** (uniform `sk`, injective `pkOf`). -/
public theorem airom_saltedVrf_le_of_injective [Fintype SK] [Nonempty SK] {S q T P : ℕ}
    (spec : SaltedVRFSpec PK SK X Proof) (hinj : Function.Injective spec.pkOf)
    (A : SaltedVRFAdversary Salt PK X Out Proof State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedVRFDomain Salt PK X Proof) Out P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedVrfHitExperiment spec ($ᵗ SK) q)
        (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedVrfRealGame spec ($ᵗ SK) q A)
      (saltedVrfIdealGame spec ($ᵗ SK) q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card SK : ℝ)) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * T + (q + 1) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedVrfRealExperiment spec ($ᵗ SK) q)
    (saltedVrfIdealExperiment spec ($ᵗ SK) q)
    (fun _ hB => isQueryBounded_saltedVrfRealExperiment spec ($ᵗ SK) hB)
    (fun _ hB => (isQueryBounded_saltedVrfIdealExperiment spec ($ᵗ SK) hB).mono (by omega))
    A hA hP hslack fun O σ =>
      (bfrom_saltedVrf_le_of_injective O spec hinj (A.online σ)).trans
        (add_le_add le_rfl (hHit O σ))

/-- **AI-ROM Salted VRF Adaptive Pseudorandomness Bound** (publicly verifiable proof extraction,
arbitrary `keyGen`). -/
public theorem airom_saltedVrf_le_forge {S q T P : ℕ}
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK)
    (A : SaltedVRFAdversary Salt PK X Out Proof State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hForge : ∀ (O : BitFixingOracle (SaltedVRFDomain Salt PK X Proof) Out P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedVrfForgeExperiment spec keyGen q)
        (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedVrfRealGame spec keyGen q A)
      (saltedVrfIdealGame spec keyGen q A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * T + (q + 1) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_saltedVrf_le spec keyGen A hA hP hslack fun O σ => by
    rw [bfrom_saltedVrfHit_eq_forge O spec keyGen (A.online σ)]
    exact hForge O σ

/-- **AI-ROM Salted VRF Adaptive Pseudorandomness Bound** (publicly verifiable proof extraction,
uniform `sk`, injective `pkOf`). -/
public theorem airom_saltedVrf_le_forge_of_injective [Fintype SK] [Nonempty SK] {S q T P : ℕ}
    (spec : SaltedVRFSpec PK SK X Proof) (hinj : Function.Injective spec.pkOf)
    (A : SaltedVRFAdversary Salt PK X Out Proof State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hForge : ∀ (O : BitFixingOracle (SaltedVRFDomain Salt PK X Proof) Out P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedVrfForgeExperiment spec ($ᵗ SK) q)
        (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedVrfRealGame spec ($ᵗ SK) q A)
      (saltedVrfIdealGame spec ($ᵗ SK) q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card SK : ℝ)) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * T + (q + 1) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_saltedVrf_le_of_injective spec hinj A hA hP hslack fun O σ => by
    rw [bfrom_saltedVrfHit_eq_forge O spec ($ᵗ SK) (A.online σ)]
    exact hForge O σ

end ConcreteAIROM

/-! ### Asymptotic `AI-ROM` Security -/

private theorem empty_toPMF_eq_uniform {D M : Type} [Fintype D] [DecidableEq D]
    [Fintype M] [Nonempty M] {P : ℕ} (v₀ : D → M) :
    (⟨∅, Nat.zero_le P, v₀⟩ : BitFixingOracle D M P).toPMF = uniformOracle D M := by
  ext H
  have h1 := (⟨∅, Nat.zero_le P, v₀⟩ : BitFixingOracle D M P).toPMF_cylinder_toReal
    (Finset.disjoint_empty_right Finset.univ) H
  have hsing : {H' : D → M | ∀ x ∈ (Finset.univ : Finset D), H' x = H x} = {H} := by
    ext H'
    simp [funext_iff]
  rw [hsing, PMF.toOuterMeasure_apply_singleton] at h1
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  simpa [uniformOracle, PMF.uniformOfFintype_apply, one_div] using h1

private theorem bfromGame_empty_eq_airomGame {D M γ α : Type} [Fintype D] [DecidableEq D]
    [Fintype M] [Nonempty M] {P : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => M) α) → ProbOracleComp (fun _ : D => M) Bool)
    (A : AIROMAdversary D M 0 γ α) (v₀ : D → M) :
    bfromGame (⟨∅, Nat.zero_le P, v₀⟩ : BitFixingOracle D M P) exp
      (A.online (fun _ => false)) = airomGame exp A := by
  simp only [bfromGame, evalAgainstOracle, airomGame, empty_toPMF_eq_uniform]
  refine congrArg (PMF.bind _) (funext fun H => ?_)
  rw [Subsingleton.elim (A.preprocess H) (fun _ => false)]

private theorem negligible_of_airom_vrf_poly
    {S q T denom : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0} {adv : ℕ → ℝ≥0}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSD : Negligible fun n => (S n : ℝ≥0) / (denom n : ℝ≥0))
    (hε : ∀ d, Negligible (ε d))
    (hzero : ∀ d, ∀ᶠ n in Filter.atTop, S n = 0 → (adv n : ℝ) ≤ (ε d n : ℝ))
    (hpos : ∀ d, ∀ᶠ n in Filter.atTop, 1 ≤ S n →
      let T_exp : ℕ := (q n + 2) * T n + (q n + 1)
      let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp
      (adv n : ℝ) ≤ (P : ℝ) / (denom n : ℝ) + (ε d n : ℝ) +
        2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (T_exp : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible adv := by
  refine negligible_iff_eventually_le_inv_pow.mpr fun k => ?_
  let T_exp : ℕ → ℕ := fun n => (q n + 2) * T n + (q n + 1)
  let poly : ℕ → ℕ := fun n => (n + 1) ^ (k + 1) * (n + 2) * T_exp n
  have hpoly : PolynomiallyBounded poly := by fun_prop
  let rem : ℕ → ℝ≥0 := fun n =>
    (poly n : ℝ≥0) * ((S n : ℝ≥0) / (denom n : ℝ≥0)) + ε k n + ((2 : ℝ≥0) ^ (n + 1))⁻¹
  have hrem2 : Negligible fun n => 2 * rem n := by
    have hk := hε k
    simpa only [Nat.cast_ofNat, Pi.add_apply] using
      (((hSD.polynomiallyBounded_mul hpoly).add hk).add
        (by negligible)).polynomiallyBounded_mul (PolynomiallyBounded.const 2)
  filter_upwards [hzero k, hpos k, negligible_iff_eventually_le_inv_pow.mp hrem2 k,
    Filter.eventually_ge_atTop 3] with n hz hp hrem hn3
  have hrem_r : 2 * (rem n : ℝ) ≤ 1 / (n : ℝ) ^ k := by exact_mod_cast hrem
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (by exact_mod_cast (by omega : 0 < n)) k
  apply NNReal.coe_le_coe.mp
  push_cast
  by_cases hS : S n = 0
  · have hε_le : (ε k n : ℝ) ≤ (rem n : ℝ) := by
      exact NNReal.coe_le_coe.mpr
        (le_trans (le_add_of_nonneg_left zero_le) (le_add_of_nonneg_right zero_le) :
          ε k n ≤ rem n)
    linarith [hz hS, show (0 : ℝ) ≤ 1 / (n : ℝ) ^ k by positivity]
  · have hbd := hp (Nat.one_le_iff_ne_zero.mpr hS)
    dsimp only at hbd
    set P : ℕ := (n + 1) ^ (k + 1) * (S n + n + 1) * T_exp n
    have ht1 : (P : ℝ) / (denom n : ℝ) ≤ (poly n : ℝ) * ((S n : ℝ) / (denom n : ℝ)) := by
      have hP_le : (P : ℝ) ≤ (poly n : ℝ) * (S n : ℝ) := by
        dsimp only [P, poly]
        push_cast
        have hS1 : (1 : ℝ) ≤ (S n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS
        have h1 : (S n : ℝ) + (n : ℝ) + 1 ≤ ((n : ℝ) + 2) * (S n : ℝ) := by nlinarith
        nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (k + 1) * (T_exp n : ℝ) by positivity]
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hP_le (by positivity)
    have hden_ge : 4 * (n : ℝ) ^ k ≤ (n + 1 : ℝ) ^ (k + 1) := by
      rw [pow_succ']
      exact mul_le_mul (by exact_mod_cast (by omega : 4 ≤ n + 1))
        (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) k) (by positivity) (by positivity)
    have hTpos : (0 : ℝ) < (T_exp n : ℝ) := by
      dsimp only [T_exp]
      positivity
    have hcancel : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (T_exp n : ℝ) / (P : ℝ) =
        2 * Real.log 2 / ((n + 1 : ℝ) ^ (k + 1)) := by
      dsimp only [P]
      push_cast
      field_simp [show ((S n : ℝ) + ((n : ℝ) + 1)) ≠ 0 by positivity, hTpos.ne']
      ring
    have ht3 : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (T_exp n : ℝ) / (P : ℝ) ≤
        (1 / 2) * (1 / (n : ℝ) ^ k) :=
      hcancel.le.trans <|
        (div_le_div_of_nonneg_right (show 2 * Real.log 2 ≤ 2 by
          linarith [Real.log_le_sub_one_of_pos two_pos]) (by positivity)).trans <|
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge).trans_eq (by ring)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hbd
    simp only [rem, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat] at hrem_r
    linarith

section Asymptotic

variable {Salt PK SK X Out Proof State : ℕ → Type} {S q T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (PK n)] [∀ n, DecidableEq (PK n)]
  [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
  [∀ n, Fintype (Out n)] [∀ n, Nonempty (Out n)]
  [∀ n, Fintype (Proof n)] [∀ n, DecidableEq (Proof n)]

private theorem zero_advice_adv_le {n P : ℕ}
    (spec : SaltedVRFSpec (PK n) (SK n) (X n) (Proof n)) (keyGen : ProbComp (SK n))
    (An : SaltedVRFAdversary (Salt n) (PK n) (X n) (Out n) (Proof n) (State n) 0) {εn : ℝ≥0}
    (hH : ∀ (O : BitFixingOracle (SaltedVRFDomain (Salt n) (PK n) (X n) (Proof n)) (Out n) P)
      (σ : BitString 0),
      Game.succProbability (bfromGame O (saltedVrfHitExperiment spec keyGen (q n))
        (An.online σ)) ≤ εn) :
    (Game.advantage (saltedVrfRealGame spec keyGen (q n) An)
      (saltedVrfIdealGame spec keyGen (q n) An) : ℝ) ≤ (εn : ℝ) := by
  let v₀ : SaltedVRFDomain (Salt n) (PK n) (X n) (Proof n) → Out n :=
    fun _ => Classical.arbitrary (Out n)
  let O₀ : BitFixingOracle (SaltedVRFDomain (Salt n) (PK n) (X n) (Proof n)) (Out n) 0 :=
    ⟨∅, le_rfl, v₀⟩
  have hb := bfrom_saltedVrf_le O₀ spec keyGen (q := q n) (An.online fun _ => false)
  rw [saltedVrfRealGame, saltedVrfIdealGame, ← bfromGame_empty_eq_airomGame _ An v₀ (P := 0),
    ← bfromGame_empty_eq_airomGame _ An v₀ (P := 0)]
  have hh := NNReal.coe_le_coe.mpr (hH ⟨∅, Nat.zero_le _, v₀⟩ fun _ => false)
  simp only [O₀, bfromGame, evalAgainstOracle, empty_toPMF_eq_uniform, Nat.cast_zero,
    zero_div, zero_add] at hb hh ⊢
  exact hb.trans hh

/-- **Asymptotic `AI-ROM` Salted VRF Adaptive Pseudorandomness** (arbitrary `keyGen`,
proof-hitting form). Uses the polynomial-factor bit-fixing budget family
`P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1))`. -/
public theorem negligible_airom_saltedVrf
    (spec : ∀ n, SaltedVRFSpec (PK n) (SK n) (X n) (Proof n))
    (keyGen : ∀ n, ProbComp (SK n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedVRFAdversary (Salt n) (PK n) (X n) (Out n) (Proof n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hHit : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedVRFDomain (Salt n) (PK n) (X n) (Proof n)) (Out n)
          ((n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1))))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O (saltedVrfHitExperiment (spec n) (keyGen n) (q n))
          ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedVrfRealGame (spec n) (keyGen n) (q n) (A n))
        (saltedVrfIdealGame (spec n) (keyGen n) (q n) (A n)) := by
  refine negligible_of_airom_vrf_poly (denom := fun n => Fintype.card (Salt n)) hq hT hSalt hε
    (fun d => ?_) (fun d => ?_)
  · filter_upwards [hHit d] with n hHitn hS0
    have hstep {s : ℕ} (hs : s = 0)
        (An : SaltedVRFAdversary (Salt n) (PK n) (X n) (Out n) (Proof n) (State n) s)
        (hH : ∀ (O : BitFixingOracle (SaltedVRFDomain (Salt n) (PK n) (X n) (Proof n)) (Out n)
            ((n + 1) ^ (d + 1) * (s + n + 1) * ((q n + 2) * T n + (q n + 1))))
          (σ : BitString s),
          Game.succProbability (bfromGame O (saltedVrfHitExperiment (spec n) (keyGen n) (q n))
            (An.online σ)) ≤ ε d n) :
        (Game.advantage (saltedVrfRealGame (spec n) (keyGen n) (q n) An)
          (saltedVrfIdealGame (spec n) (keyGen n) (q n) An) : ℝ) ≤ (ε d n : ℝ) := by
      subst hs
      exact zero_advice_adv_le (q := q) (spec n) (keyGen n) An hH
    exact hstep hS0 (A n) hHitn
  · filter_upwards [hA, hHit d] with n hAn hHitn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1)) :=
      Nat.succ_le_of_lt (by positivity)
    exact airom_saltedVrf_le (spec n) (keyGen n) (A n) hAn hP (slack := ((n + 1 : ℕ) : ℝ))
      (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hHitn O σ)

/-- **Asymptotic `AI-ROM` Salted VRF Adaptive Pseudorandomness** (uniform `sk`, injective `pkOf`,
proof-hitting form). Requires only `Negligible (S n / (|Salt n| * |SK n|))` with no lower bound on
`|Salt n|` beyond `[Nonempty (Salt n)]`. -/
public theorem negligible_airom_saltedVrf_of_injective
    [∀ n, Fintype (SK n)] [∀ n, Nonempty (SK n)]
    (spec : ∀ n, SaltedVRFSpec (PK n) (SK n) (X n) (Proof n))
    (hinj : ∀ n, Function.Injective (spec n).pkOf)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSSK : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (SK n) : ℝ≥0)))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedVRFAdversary (Salt n) (PK n) (X n) (Out n) (Proof n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hHit : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedVRFDomain (Salt n) (PK n) (X n) (Proof n)) (Out n)
          ((n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1))))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O (saltedVrfHitExperiment (spec n) ($ᵗ SK n) (q n))
          ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedVrfRealGame (spec n) ($ᵗ SK n) (q n) (A n))
        (saltedVrfIdealGame (spec n) ($ᵗ SK n) (q n) (A n)) := by
  have hSD : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) * Fintype.card (SK n) : ℕ) : ℝ≥0) := by
    simpa only [Nat.cast_mul] using hSSK
  refine negligible_of_airom_vrf_poly
    (denom := fun n => Fintype.card (Salt n) * Fintype.card (SK n)) hq hT hSD hε
    (fun d => ?_) (fun d => ?_)
  · filter_upwards [hHit d] with n hHitn hS0
    have hstep {s : ℕ} (hs : s = 0)
        (An : SaltedVRFAdversary (Salt n) (PK n) (X n) (Out n) (Proof n) (State n) s)
        (hH : ∀ (O : BitFixingOracle (SaltedVRFDomain (Salt n) (PK n) (X n) (Proof n)) (Out n)
            ((n + 1) ^ (d + 1) * (s + n + 1) * ((q n + 2) * T n + (q n + 1))))
          (σ : BitString s),
          Game.succProbability (bfromGame O (saltedVrfHitExperiment (spec n) ($ᵗ SK n) (q n))
            (An.online σ)) ≤ ε d n) :
        (Game.advantage (saltedVrfRealGame (spec n) ($ᵗ SK n) (q n) An)
          (saltedVrfIdealGame (spec n) ($ᵗ SK n) (q n) An) : ℝ) ≤ (ε d n : ℝ) := by
      subst hs
      exact zero_advice_adv_le (q := q) (spec n) ($ᵗ SK n) An hH
    exact hstep hS0 (A n) hHitn
  · filter_upwards [hA, hHit d] with n hAn hHitn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1)) :=
      Nat.succ_le_of_lt (by positivity)
    simpa only [Nat.cast_mul] using
      airom_saltedVrf_le_of_injective (spec n) (hinj n) (A n) hAn hP (slack := ((n + 1 : ℕ) : ℝ))
        (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hHitn O σ)

/-- **Asymptotic `AI-ROM` Salted VRF Adaptive Pseudorandomness** (publicly verifiable proof
extraction, arbitrary `keyGen`). -/
public theorem negligible_airom_saltedVrf_of_forge
    (spec : ∀ n, SaltedVRFSpec (PK n) (SK n) (X n) (Proof n))
    (keyGen : ∀ n, ProbComp (SK n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedVRFAdversary (Salt n) (PK n) (X n) (Out n) (Proof n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hForge : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedVRFDomain (Salt n) (PK n) (X n) (Proof n)) (Out n)
          ((n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1))))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O (saltedVrfForgeExperiment (spec n) (keyGen n) (q n))
          ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedVrfRealGame (spec n) (keyGen n) (q n) (A n))
        (saltedVrfIdealGame (spec n) (keyGen n) (q n) (A n)) :=
  negligible_airom_saltedVrf spec keyGen hq hT hSalt hε A hA fun d =>
    (hForge d).mono fun n hO O σ => by
      rw [bfrom_saltedVrfHit_eq_forge O (spec n) (keyGen n) ((A n).online σ)]
      exact hO O σ

/-- **Asymptotic `AI-ROM` Salted VRF Adaptive Pseudorandomness** (publicly verifiable proof
extraction, uniform `sk`, injective `pkOf`). -/
public theorem negligible_airom_saltedVrf_of_forge_injective
    [∀ n, Fintype (SK n)] [∀ n, Nonempty (SK n)]
    (spec : ∀ n, SaltedVRFSpec (PK n) (SK n) (X n) (Proof n))
    (hinj : ∀ n, Function.Injective (spec n).pkOf)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSSK : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (SK n) : ℝ≥0)))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedVRFAdversary (Salt n) (PK n) (X n) (Out n) (Proof n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hForge : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedVRFDomain (Salt n) (PK n) (X n) (Proof n)) (Out n)
          ((n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1))))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O (saltedVrfForgeExperiment (spec n) ($ᵗ SK n) (q n))
          ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedVrfRealGame (spec n) ($ᵗ SK n) (q n) (A n))
        (saltedVrfIdealGame (spec n) ($ᵗ SK n) (q n) (A n)) :=
  negligible_airom_saltedVrf_of_injective spec hinj hq hT hSSK hε A hA fun d =>
    (hForge d).mono fun n hO O σ => by
      rw [bfrom_saltedVrfHit_eq_forge O (spec n) ($ᵗ SK n) ((A n).online σ)]
      exact hO O σ

end Asymptotic

end Cslib.Crypto.AIROM
