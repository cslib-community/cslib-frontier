/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.Defs
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Exact False-Positive Probability for Salted BDOP04 PEKS

Proves the exact false-positive probability formula and upper bound for testing a salted BDOP04
PEKS ciphertext for keyword `w` against a trapdoor for a distinct keyword `w' != w` under a uniform
random oracle `H : Salt x (W + Gt) -> G1 x Tag`.

## Main results

* `Cslib.Crypto.AIROM.SaltedPEKS.peksFalsePositiveGame`: uniform-oracle false-positive game.
* `Cslib.Crypto.AIROM.SaltedPEKS.prob_peksTest_peksEnc_ne_eq`: exact false-positive probability
  `1 / |G1| + (1 - 1 / |G1|) * (1 / |Tag|)` for `w != w'`, `sk, r : F*`, and nondegenerate pairing.
* `Cslib.Crypto.AIROM.SaltedPEKS.prob_peksTest_peksEnc_ne_le`: upper bound `<= 1 / |G1| +
  1 / |Tag|`.
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS

open Cslib.Probability
open scoped ENNReal

section FalsePositive

variable {F G₁ Gₜ Salt W Tag : Type}
  [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

omit [Field F] [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem uniformOracle_salted_split [Fintype Salt] [DecidableEq Salt]
    [Fintype W] [DecidableEq W] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype G₁] [Nonempty G₁] [Fintype Tag] [Nonempty Tag]
    (k : (SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag) → PMF Bool) :
    (uniformOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag)).bind k =
      (uniformOracle (Salt × W) (SaltedPEKSOut G₁ Tag)).bind fun H1 =>
        (uniformOracle (Salt × Gₜ) (SaltedPEKSOut G₁ Tag)).bind fun H2 =>
          k fun ⟨a, q⟩ => Sum.elim (fun w => H1 (a, w)) (fun t => H2 (a, t)) q := by
  let Out := SaltedPEKSOut G₁ Tag
  let e : (((Salt × W) → Out) × ((Salt × Gₜ) → Out)) ≃ (SaltedPEKSDomain Salt W Gₜ → Out) :=
    (Equiv.sumArrowEquivProdArrow (Salt × W) (Salt × Gₜ) Out).symm.trans
      (Equiv.arrowCongr (Equiv.prodSumDistrib Salt W Gₜ).symm (Equiv.refl Out))
  have hm : ((uniformOracle (Salt × W) Out).bind fun H1 =>
      (uniformOracle (Salt × Gₜ) Out).bind fun H2 => PMF.pure (e (H1, H2))) =
      uniformOracle (SaltedPEKSDomain Salt W Gₜ) Out := by
    simpa only [uniformOracle, PMF.bind_pure] using
      Probability.PMF.uniformOfFintype_bind_bind_equiv e fun H => PMF.pure H
  rw [← hm, PMF.bind_bind]
  refine congrArg ((uniformOracle (Salt × W) Out).bind ·) (funext fun H1 => ?_)
  rw [PMF.bind_bind]
  refine congrArg ((uniformOracle (Salt × Gₜ) Out).bind ·) (funext fun H2 => ?_)
  rw [PMF.pure_bind]
  congr 1
  funext ⟨a, q⟩
  cases q <;> rfl

omit [Field F] [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem prob_uniformOracle_coord_eq {ι α β : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] [DecidableEq α] [Fintype β] [Nonempty β]
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) :
    ((uniformOracle ι (α × β)).bind fun f => PMF.pure (decide ((f i₁).1 = (f i₂).1))) true =
      (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [uniformOracle, Probability.PMF.bind_uniformOfFintype_pi_pair hne
    (fun y₁ y₂ : α × β => PMF.pure (decide (y₁.1 = y₂.1))), PMF.bind_comm, PMF.bind_apply]
  have hinner (y₂ : α × β) :
      ((PMF.uniformOfFintype (α × β)).bind fun y₁ => PMF.pure (decide (y₁.1 = y₂.1))) true =
        (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [show ((PMF.uniformOfFintype (α × β)).bind fun y₁ => PMF.pure (decide (y₁.1 = y₂.1))) =
        ((PMF.uniformOfFintype (α × β)).map Prod.fst).bind fun x => PMF.pure (decide (x = y₂.1)) by
          rw [PMF.bind_map]
          rfl,
      Probability.PMF.uniformOfFintype_prod_map_fst, PMF.bind_apply, tsum_eq_single y₂.1]
    · simp [PMF.uniformOfFintype_apply]
    · intro x hx
      simp [hx]
  simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Uniform-oracle false-positive game testing a ciphertext for `w` against a trapdoor for `w'`. -/
@[expose] public noncomputable def peksFalsePositiveGame [Fintype Salt] [DecidableEq Salt]
    [Fintype W] [DecidableEq W] [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (a : Salt) (sk r : Fˣ) (w w' : W) : Game :=
  (uniformOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag)).map fun H =>
    peksTest pair H a (peksTrapdoor H a (sk : F) w')
      (peksEnc pair g H a ((sk : F) • g) (r : F) w)

/-- **Exact Non-Matching False-Positive Probability.** Under a uniform random oracle `H`, for any
distinct keywords `w != w'`, nonzero `sk, r : F*`, and nondegenerate pairing (`x |-> pair x g`
injective), testing an encryption of `w` with the trapdoor for `w'` yields a false positive with
exact probability `1 / |G1| + (1 - 1 / |G1|) * (1 / |Tag|)`. -/
public theorem prob_peksTest_peksEnc_ne_eq [Fintype Salt] [DecidableEq Salt]
    [Fintype W] [DecidableEq W] [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    {pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ} {g : G₁}
    (hpair : Function.Injective fun x : G₁ => pair x g) (a : Salt) (sk r : Fˣ) {w w' : W}
    (hne : w ≠ w') :
    (Game.succProbability (peksFalsePositiveGame (Tag := Tag) pair g a sk r w w') : ℝ) =
      1 / (Fintype.card G₁ : ℝ) +
        (1 - 1 / (Fintype.card G₁ : ℝ)) * (1 / (Fintype.card Tag : ℝ)) := by
  classical
  have hG : (Fintype.card G₁ : ℝ) ≠ 0 := by positivity
  have hT : (Fintype.card Tag : ℝ) ≠ 0 := by positivity
  have hswap : peksFalsePositiveGame (Tag := Tag) pair g a sk r w w' =
      (uniformOracle (Salt × W) (SaltedPEKSOut G₁ Tag)).bind fun H1 =>
        (uniformOracle (Salt × Gₜ) (SaltedPEKSOut G₁ Tag)).bind fun H2 =>
          PMF.pure (decide ((H2 (a, (r : F) • pair (H1 (a, w')).1 ((sk : F) • g))).2 =
            (H2 (a, (r : F) • pair (H1 (a, w)).1 ((sk : F) • g))).2)) := by
    rw [peksFalsePositiveGame, PMF.map, uniformOracle_salted_split]
    refine congrArg _ (funext fun H1 => congrArg _ (funext fun H2 => ?_))
    dsimp only [Function.comp_def]
    congr 1
    exact Bool.eq_iff_iff.mpr <| (peksTest_peksEnc_iff pair g _ a (sk : F) (r : F) w w').trans <|
      by simp [peksH1, peksH2, eq_comm]
  have hinner (H1 : Salt × W → SaltedPEKSOut G₁ Tag) :
      (((uniformOracle (Salt × Gₜ) (SaltedPEKSOut G₁ Tag)).bind fun H2 =>
        PMF.pure (decide ((H2 (a, (r : F) • pair (H1 (a, w')).1 ((sk : F) • g))).2 =
          (H2 (a, (r : F) • pair (H1 (a, w)).1 ((sk : F) • g))).2))) true).toReal =
      (1 / (Fintype.card Tag : ℝ)) +
        (1 - 1 / (Fintype.card Tag : ℝ)) *
          (PMF.pure (decide ((H1 (a, w')).1 = (H1 (a, w)).1)) true).toReal := by
    by_cases heq : (H1 (a, w')).1 = (H1 (a, w)).1
    · simp [heq, PMF.bind_const]
    · have htne : (a, (r : F) • pair (H1 (a, w')).1 ((sk : F) • g)) ≠
          (a, (r : F) • pair (H1 (a, w)).1 ((sk : F) • g)) :=
        fun h => heq ((pairing_smul_eq_iff hpair sk r _ _).mp (Prod.mk.inj h).2)
      have hsnd := prob_uniformOracle_coord_eq (ι := Salt × Gₜ) (α := Tag) (β := G₁) htne
      let eFun := Equiv.arrowCongr (Equiv.refl (Salt × Gₜ)) (Equiv.prodComm G₁ Tag)
      have hpi : (uniformOracle (Salt × Gₜ) (SaltedPEKSOut G₁ Tag)).map eFun =
          uniformOracle (Salt × Gₜ) (Tag × G₁) :=
        Probability.PMF.uniformOfFintype_map_equiv eFun
      rw [← hpi, PMF.bind_map] at hsnd
      simp only [heq, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, mul_zero, add_zero, one_div]
      exact (congrArg ENNReal.toReal hsnd).trans (by
        rw [ENNReal.toReal_inv, ENNReal.toReal_natCast])
  have hcoll : ((uniformOracle (Salt × W) (SaltedPEKSOut G₁ Tag)).bind fun H1 =>
      PMF.pure (decide ((H1 (a, w')).1 = (H1 (a, w)).1))) true = (Fintype.card G₁ : ℝ≥0∞)⁻¹ :=
    prob_uniformOracle_coord_eq (by simp [hne.symm])
  rw [Game.coe_succProbability, hswap, Probability.PMF.bind_apply_toReal]
  simp_rw [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Probability.PMF.sum_toReal,
    one_mul, mul_left_comm _ (1 - 1 / (Fintype.card Tag : ℝ)), ← Finset.mul_sum,
    ← Probability.PMF.bind_apply_toReal, hcoll, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← one_div]
  field_simp [hG, hT]
  ring

/-- **False-Positive Upper Bound.** Testing an encryption of `w` against a trapdoor for `w' != w`
accepts with probability at most `1 / |G1| + 1 / |Tag|`. -/
public theorem prob_peksTest_peksEnc_ne_le [Fintype Salt] [DecidableEq Salt]
    [Fintype W] [DecidableEq W] [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    {pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ} {g : G₁}
    (hpair : Function.Injective fun x : G₁ => pair x g) (a : Salt) (sk r : Fˣ) {w w' : W}
    (hne : w ≠ w') :
    (Game.succProbability (peksFalsePositiveGame (Tag := Tag) pair g a sk r w w') : ℝ) ≤
      1 / (Fintype.card G₁ : ℝ) + 1 / (Fintype.card Tag : ℝ) := by
  rw [prob_peksTest_peksEnc_ne_eq hpair a sk r hne]
  have h1 : 0 ≤ (1 / (Fintype.card G₁ : ℝ)) * (1 / (Fintype.card Tag : ℝ)) := by positivity
  linarith

end FalsePositive

/-- Non-vacuity witness for `peksFalsePositiveGame` on `ZMod 2` (`= 3 / 4 > 0`). -/
private example :
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (Game.succProbability (peksFalsePositiveGame (Tag := Bool) (LinearMap.mul (ZMod 2) (ZMod 2))
      (1 : ZMod 2) () (1 : (ZMod 2)ˣ) (1 : (ZMod 2)ˣ) false true) : ℝ) = 3 / 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpair : Function.Injective (fun x : ZMod 2 => LinearMap.mul (ZMod 2) (ZMod 2) x 1) :=
    fun _ _ h => by simpa using h
  have h := prob_peksTest_peksEnc_ne_eq (Salt := Unit) (W := Bool) (Tag := Bool)
    hpair () 1 1 (w := false) (w' := true) (by decide)
  simpa [ZMod.card] using h.trans (by norm_num)

end Cslib.Crypto.AIROM.SaltedPEKS
