/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Zero-RO-Query (`T = 0`) Unconditional Bound for Salted Blind BLS

Proves the unconditional `(P, 0)`-`BF-ROM` unforgeability bound `P / |Salt| + 1 / |G0|` for
adaptive `q`-blind-signing-query salted Blind BLS forgers making zero random-oracle queries
per round, valid for every `q` (no One-More CDH or CDH term).

Because blind-signing replies `(sk : F) * y` do not depend on the fresh salt-`a` slice
`h : M -> G0`, a zero-RO-query forger's forgery list is independent of `h`, so checking the first
claimed forgery pair against `h m0` succeeds with probability at most `1 / |G0|` by
`Cslib.Crypto.AIROM.uniformOracle_cylinder_toReal`.

## Main results

* `Cslib.Crypto.AIROM.SaltedBlindBLS.bfrom_blindBls_zero_le`: concrete unconditional
  `(P, 0)`-`BF-ROM` bound `P / |Salt| + 1 / |G0|` for all `q`.
-/

namespace Cslib.Crypto.AIROM.SaltedBlindBLS

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open scoped ENNReal

section ZeroQueries

variable {F G₀ G₁ Gₜ Salt M State : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

omit [Fintype F] [DecidableEq F] [Fintype G₀] [DecidableEq Gₜ] [Fintype Salt] [Nonempty Salt]
  [DecidableEq Salt] [Fintype M] [DecidableEq M] in
private theorem pair_eq_iff_inv_smul_eq {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁) (sk : Fˣ) (σ h : G₀) :
    pair σ g₁ = pair h ((sk : F) • g₁) ↔ (sk : F)⁻¹ • σ = h := by
  rw [map_smul, ← LinearMap.map_smul₂, hpair.eq_iff]
  exact ⟨fun heq => by rw [heq, ← mul_smul, inv_mul_cancel₀ sk.ne_zero, one_smul],
    fun heq => by rw [← heq, ← mul_smul, mul_inv_cancel₀ sk.ne_zero, one_smul]⟩

omit [Fintype F] [DecidableEq F] [Fintype Salt] [Nonempty Salt] in
private theorem uniformOracle_verifyAll_le
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (sk : Fˣ) (a : Salt) (H0 : Salt × M → G₀) (used : ℕ) (out : List (M × G₀)) :
    ((uniformOracle M G₀).bind fun h =>
      ProbComp.eval ((if out.length = used + 1 ∧ (out.map Prod.fst).Nodup then
          blindBlsVerifyAll pair g₁ ((sk : F) • g₁) a out else return false).run
        fun x => pure (plantSlice a H0 h x))) true ≤ (Fintype.card G₀ : ENNReal)⁻¹ := by
  classical
  by_cases hw : out.length = used + 1 ∧ (out.map Prod.fst).Nodup
  · rw [ite_eq_left hw]
    cases out with
    | nil => simp at hw
    | cons p rest =>
      obtain ⟨m0, σ0⟩ := p
      have hsub : (fun h : M → G₀ =>
          ProbComp.eval ((blindBlsVerifyAll pair g₁ ((sk : F) • g₁) a ((m0, σ0) :: rest)).run
            fun x => pure (plantSlice a H0 h x)) true) ≤
          fun h : M → G₀ => if h m0 = (sk : F)⁻¹ • σ0 then (1 : ENNReal) else 0 := by
        intro h
        dsimp only
        by_cases hm : h m0 = (sk : F)⁻¹ • σ0
        · rw [ite_eq_left hm]
          exact PMF.coe_le_one _ _
        · have hf : ProbComp.eval ((blindBlsVerifyAll pair g₁ ((sk : F) • g₁) a
              ((m0, σ0) :: rest)).run fun x => pure (plantSlice a H0 h x)) true = 0 := by
            rw [blindBlsVerifyAll, run_bind, run_query, pure_bind, run_bind, ProbComp.eval_bind]
            have hne : pair σ0 g₁ ≠ pair (h m0) ((sk : F) • g₁) := fun heq =>
              hm ((pair_eq_iff_inv_smul_eq (F := F) hpair sk σ0 (h m0)).mp heq).symm
            rw [show plantSlice a H0 h (a, m0) = h m0 by simp [plantSlice]]
            simp only [run_pure, ProbComp.eval_pure, decide_eq_false hne, Bool.false_and,
              PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
          rw [ite_eq_right hm, hf]
      calc ((uniformOracle M G₀).bind fun h =>
              ProbComp.eval ((blindBlsVerifyAll pair g₁ ((sk : F) • g₁) a ((m0, σ0) :: rest)).run
                fun x => pure (plantSlice a H0 h x))) true
          = ∑' h : M → G₀, uniformOracle M G₀ h *
              ProbComp.eval ((blindBlsVerifyAll pair g₁ ((sk : F) • g₁) a ((m0, σ0) :: rest)).run
                fun x => pure (plantSlice a H0 h x)) true := by rw [PMF.bind_apply]
        _ ≤ ∑' h : M → G₀, uniformOracle M G₀ h *
              (if h m0 = (sk : F)⁻¹ • σ0 then (1 : ENNReal) else 0) :=
            tsum_le_tsum fun h => mul_le_mul_of_nonneg_left (hsub h) zero_le
        _ = (uniformOracle M G₀).toOuterMeasure
              {h : M → G₀ | ∀ x ∈ ({m0} : Finset M), h x = (sk : F)⁻¹ • σ0} := by
            rw [PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype]
            refine Finset.sum_congr rfl fun h _ => ?_
            simp [Set.indicator]
        _ = (Fintype.card G₀ : ENNReal)⁻¹ := by
            have hcyl := uniformOracle_cylinder_toReal (D := M) (R := G₀) {m0}
              (fun _ => (sk : F)⁻¹ • σ0)
            rw [Finset.card_singleton, pow_one, one_div] at hcyl
            rw [← ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top _ _), hcyl,
              ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  · simp [hw]

omit [Fintype F] [DecidableEq F] [Fintype Salt] [Nonempty Salt] in
private theorem prob_blindBlsLoop_zero_le
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₀ : G₀} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (sk : Fˣ) (a : Salt) (H0 : Salt × M → G₀)
    {B : BlindBlsOnline G₀ G₁ Salt M State} (hB : ∀ c, (B c).IsQueryBounded 0) :
    ∀ (rem used : ℕ) (st : Option (State × G₀)),
      ((uniformOracle M G₀).bind fun h =>
        ProbComp.eval ((blindBlsLoop pair g₀ g₁ sk a B rem used st).run
          fun x => pure (plantSlice a H0 h x))) true ≤ (Fintype.card G₀ : ENNReal)⁻¹
  | rem, used, st => by
    have hstep (h : M → G₀) :
        ProbComp.eval ((B ⟨(sk : F) • g₀, (sk : F) • g₁, a, st⟩).run
          fun x => pure (plantSlice a H0 h x)) =
        ProbComp.eval ((B ⟨(sk : F) • g₀, (sk : F) • g₁, a, st⟩).run
          fun x => pure (H0 x)) :=
      eval_run_eq_of_isQueryBounded_zero (hB _) (plantSlice a H0 h) H0
    rw [blindBlsLoop]
    simp only [run_bind, ProbComp.eval_bind, hstep]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_apply_le_on_support _ fun resp _ => ?_
    cases resp with
    | forge out => exact uniformOracle_verifyAll_le hpair sk a H0 used out
    | sign y st' =>
      cases rem with
      | zero => simp
      | succ rem' =>
        exact prob_blindBlsLoop_zero_le hpair sk a H0 hB rem' (used + 1)
          (some (st', (sk : F) • y))

/-- **Unconditional Zero-RO-Query (`T = 0`) BF-ROM Bound for Salted Blind BLS.**
For every `q`, every `P`-bit-fixing oracle `O`, and every blind-signing forger `B` making zero
random-oracle queries per round, `B` wins `blindBlsExp` with probability at most
`P / |Salt| + 1 / |G0|` (no One-More CDH term). -/
public theorem bfrom_blindBls_zero_le {P q : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × M) G₀ P)
    {B : BlindBlsOnline G₀ G₁ Salt M State} (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (blindBlsExp pair g₀ g₁ q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ) := by
  classical
  let badSalts : Finset Salt := O.fixed.image Prod.fst
  have hterm (sk : Fˣ) (a : Salt) :
      ((O.toPMF.bind fun H =>
        ProbComp.eval ((blindBlsLoop pair g₀ g₁ sk a B q 0 none).run
          fun x => pure (H x))) true).toReal ≤
        (if a ∈ badSalts then (1 : ℝ) else 0) + 1 / (Fintype.card G₀ : ℝ) := by
    by_cases ha : a ∈ badSalts
    · rw [ite_eq_left ha]
      linarith [Probability.PMF.toReal_apply_le_one
        (O.toPMF.bind fun H => ProbComp.eval ((blindBlsLoop pair g₀ g₁ sk a B q 0 none).run
          fun x => pure (H x))) true,
        show (0 : ℝ) ≤ 1 / (Fintype.card G₀ : ℝ) by positivity]
    · rw [ite_eq_right ha, zero_add]
      have hres := congrArg (fun ν : PMF Bool => ν true)
        (O.toPMF_bind_bind_extend (e := fun m : M => (a, m))
          (fun _ _ h => by simpa using h)
          (fun m hm => ha (Finset.mem_image.mpr ⟨(a, m), hm, rfl⟩))
          fun H => ProbComp.eval ((blindBlsLoop pair g₀ g₁ sk a B q 0 none).run
            fun x => pure (H x))).symm
      rw [hres]
      have hle : (O.toPMF.bind fun H0 => (uniformOracle M G₀).bind fun h =>
          ProbComp.eval ((blindBlsLoop pair g₀ g₁ sk a B q 0 none).run
            fun x => pure (Function.extend (fun m : M => (a, m)) h H0 x))) true ≤
          (Fintype.card G₀ : ENNReal)⁻¹ :=
        Probability.PMF.bind_apply_le_on_support _ fun H0 _ => by
          simp_rw [extend_eq_plantSlice]
          exact prob_blindBlsLoop_zero_le hpair sk a H0 hB q 0 none
      exact (ENNReal.toReal_mono (by simp) hle).trans_eq (by
        rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div])
  have hbad : (badSalts.card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast le_trans (Finset.card_image_le (f := Prod.fst)) O.card_le
  have hsplit : (Game.succProbability (bfromGame O (blindBlsExp pair g₀ g₁ q) B) : ℝ) =
      (Fintype.card Fˣ : ℝ)⁻¹ * ∑ sk : Fˣ, (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ((O.toPMF.bind fun H =>
          ProbComp.eval ((blindBlsLoop pair g₀ g₁ sk a B q 0 none).run
            fun x => pure (H x))) true).toReal := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [blindBlsExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, PMF.uniformOfFintype_apply_toReal,
      Probability.PMF.bind_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sk _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H _ => by ring)
  have hSne : (Fintype.card Salt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hFne : (Fintype.card Fˣ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sk _ =>
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm sk a) (by positivity)).trans_eq
      (by rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
        inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ hSne, one_mul])) (by positivity)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hFne, one_mul]
  gcongr

end ZeroQueries

end Cslib.Crypto.AIROM.SaltedBlindBLS
