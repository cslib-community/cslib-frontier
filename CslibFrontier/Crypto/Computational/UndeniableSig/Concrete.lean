/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.DiffieHellman.WordControlConcrete
public import CslibFrontier.Crypto.Computational.UndeniableSig
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import Mathlib.Algebra.Order.Chebyshev

/-!
# Concrete security and tightness witnesses for word-level undeniable signatures

Lifts the word-level Chaum–van Antwerpen undeniable signature security theorems from
`CslibFrontier/Crypto/Computational/UndeniableSig.lean` into the concrete `Game.SuccWithin` and
`Game.IndistinguishableWithin` framework over `DecodablePrimeOrderGroupFamily` and
`Probability.ControlTime.ControlProfile`, together with explicit tightness and boundary witnesses
and non-trivial `< 1` parameter regimes (original concrete formalization building on
`UndeniableSig.lean` and the `[BonehShoup2023]` Section 10.5 `CDH`/`DDH` background):

* **Interactive confirmation and disavowal soundness (`Game.SuccWithin`, unconditional):**
  - `succWithin_undeniableConfirmSoundGame` (`q⁻¹ + 2 / 2 ^ n`) and
    `succWithin_undeniableConfirmMultiRun` (`(q⁻¹ + 2 / 2 ^ n) ^ k`), plus explicit `≤ 3 / 4` and
    `(3 / 4) ^ k` regimes for `3 ≤ n`.
  - `succWithin_undeniableDisavowSoundGame` (`q⁻¹ + 4 / 2 ^ n`) and
    `succWithin_undeniableDisavowMultiRun` (`(q⁻¹ + 4 / 2 ^ n) ^ k`), plus explicit `≤ 3 / 4` and
    `(3 / 4) ^ k` regimes for `4 ≤ n`.
  - Explicit finite-control PPT cheating signers (`undeniableConfirmZeroForgerSigner`,
    `undeniableConfirmMultiZeroForgerSigner`, `undeniableDisavowCheatSigner`,
    `undeniableDisavowMultiCheatSigner`) achieving `q⁻¹` and `(q⁻¹) ^ k` success lower bounds
    with zero fair-coin loss and refuting every strictly tighter `Game.SuccWithin` bound, plus the
    honest disavowal failure lower bound `(2 * q - 1) / q ^ 2` and non-canonical failure `1`.
* **No-oracle, random-message unforgeability (`WithinWordCDHControl`):**
  - `succWithin_undeniableUUFNoOracleGame_of_cdhControlWithin` (`εCDH n B + 2 / 2 ^ n`),
    asymptotic recovery, and `(2 * q - 1) / q ^ 2` lower bound and refutation for
    `wordZeroCDHSolver`.
  - `WithinWordConfirmNoOracleForgerControl`, explicit `ControlProfile` reduction map
    `confirmForgeToCDHControlProfile` (`exists_withinWordCDHControl_toWordCDH`), concrete bound
    `succWithin_undeniableConfirmForgeNoOracleGame_of_cdhControlWithin`, deterministic-setup
    corollary, `< 1` regime, asymptotic recovery, and zero-signature forger
    `undeniableZeroConfirmForger` achieving `(2 * q - 1) / q ^ 2` success probability.
* **No-oracle, single-key, random-message batch invisibility (`WithinDDHControl`):**
  - `WithinBatchInvisNoOracleControl`, genuine two-stage `samplePrepareControlProfile` lift
    `exists_withinControlProfile_batchInvisToDDH`, concrete bound
    `indistinguishableWithin_undeniableBatchInvisSingleKeyNoOracle`, deterministic-setup
    corollary, `< 1` regime, and asymptotic recovery.
* **Sharp `count n = 0` vs `1 ≤ count n` boundary** via `undeniableBatchZeroPairDistinguisher`
  (`(q - 1) / q ^ 2 ≤ advantage + 1 / 2 ^ n`), refuting tighter concrete bounds and constant-group
  batch invisibility.

## Main definitions

All declarations below live in `Cslib.Crypto.DecodablePrimeOrderGroupFamily`.

* `WithinWordConfirmNoOracleForgerControl`: finite-control admissibility for two-stage
  `WordConfirmNoOracleForger`s.
* `confirmForgeToCDHControlProfile`: deterministic `ControlProfile` lift from stage-1
  confirmation forgers to `A.toWordCDH`.
* `WithinBatchInvisNoOracleControl`: finite-control admissibility for
  `WordBatchInvisNoOracleDistinguisher`s.
* `undeniableConfirmZeroForgerSigner`, `undeniableConfirmMultiZeroForgerSigner`,
  `undeniableDisavowCheatSigner`, `undeniableDisavowMultiCheatSigner`,
  `undeniableZeroConfirmForger`, `undeniableBatchZeroPairDistinguisher`:
  explicit uniform strict-PPT cheating, zero-forgery, and zero-pair witnesses.

## Main results

* `succWithin_undeniableConfirmSoundGame`, `succWithin_undeniableConfirmMultiRun`,
  `confirmSound_bound_lt_one`: unconditional interactive confirmation soundness bounds and `< 1`
  regime.
* `succWithin_undeniableDisavowSoundGame`, `succWithin_undeniableDisavowMultiRun`,
  `disavowSound_bound_lt_one`, `le_failProbability_undeniableDisavowHonestGame_forgery`:
  unconditional false-disavowal soundness bounds, `< 1` regime, and honest disavowal boundary.
* `not_succWithin_undeniableConfirmSound_lt`, `not_succWithin_undeniableConfirmMultiRun_lt`,
  `not_succWithin_undeniableDisavowSound_lt`, `not_succWithin_undeniableDisavowMultiRun_lt`:
  exact `1 / q` and `(1 / q) ^ k` cheating-signer refutations.
* `succWithin_undeniableUUFNoOracleGame_of_cdhControlWithin`,
  `exists_withinWordCDHControl_toWordCDH`,
  `succWithin_undeniableConfirmForgeNoOracleGame_of_cdhControlWithin`:
  concrete `WithinWordCDHControl` no-oracle unforgeability bounds and asymptotic recovery.
* `not_succWithin_undeniableUUFNoOracle_lt`,
  `not_succWithin_undeniableConfirmForgeNoOracle_lt`:
  zero-forgery `(2 * q - 1) / q ^ 2` refutations.
* `exists_withinControlProfile_batchInvisToDDH`,
  `indistinguishableWithin_undeniableBatchInvisSingleKeyNoOracle`,
  `advantage_undeniableBatchInvisSingleKeyNoOracle_count_zero`,
  `not_indistinguishableWithin_undeniableBatchInvisSingleKeyNoOracle_lt`,
  `not_undeniableBatchInvis_const`: concrete `WithinDDHControl` batch invisibility and
  `count = 0` vs `1 ≤ count` boundary.
-/

public section

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Probability.ControlTime Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UndeniableSig
open scoped ENNReal NNReal Cslib.Probability.PMF

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Shared arithmetic, sampling, and multi-round lower-bound helpers -/

private theorem inv_order_le_sampleExp_zero (n : ℕ) (d : F.Desc) :
    (F.order d : ℝ≥0∞)⁻¹ ≤
      ((ProbComp.eval (F.sampleExp n d)).map
        (Nat.cast : ℕ → ZMod (F.order d))) 0 := by
  let q := F.order d
  let w := n + (encNat q).length
  let M := 2 ^ w
  have hqpos : 0 < q := (F.prime_order d).pos
  have hMpos : 0 < M := Nat.pow_pos (by norm_num)
  have hzero :
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod q)) 0 =
        ((Fintype.card {x : ZMod M // x.val % q = 0} : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞) := by
    have hcast (a : ZMod M) : ((a.val % q : ℕ) : ZMod q) = 0 ↔ a.val % q = 0 := by
      rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
    simp only [PrimeOrderGroupFamily.sampleExp, ProbComp.sampleModNat, ProbComp.eval_map,
      ProbComp.eval_sampleBinaryNat_eq_map_val, PMF.map_comp, PMF.map_apply, Function.comp_def]
    rw [tsum_fintype]
    trans (∑ a : ZMod M, if a.val % q = 0 then (M : ℝ≥0∞)⁻¹ else 0)
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [PMF.uniformOfFintype_apply, ZMod.card]
      dsimp only [q, w, M]
      by_cases hq0' : a.val % F.order d = 0
      · have h0' : (0 : ZMod (F.order d)) = ((a.val % F.order d : ℕ) : ZMod (F.order d)) :=
          ((hcast a).mpr hq0').symm
        simp only [hq0', h0', ↓reduceIte]
      · have h0' : (0 : ZMod (F.order d)) ≠ ((a.val % F.order d : ℕ) : ZMod (F.order d)) :=
          fun h => hq0' ((hcast a).mp h.symm)
        simp only [hq0', h0', ↓reduceIte]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
        div_eq_mul_inv]
  let φ : ZMod M → {x : ZMod M // x.val % q = 0} × Fin q := fun x =>
    have hlt : q * (x.val / q) < M :=
      (Nat.mul_div_le x.val q).trans_lt (by simpa [ZMod.card] using ZMod.val_lt x)
    have hval : ((q * (x.val / q) : ℕ) : ZMod M).val = q * (x.val / q) := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    (⟨((q * (x.val / q) : ℕ) : ZMod M), by rw [hval]; exact Nat.mul_mod_right q _⟩,
      ⟨x.val % q, Nat.mod_lt _ hqpos⟩)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have hx := congrArg (fun p : {z : ZMod M // z.val % q = 0} × Fin q => p.1.val.val + p.2.val)
      hxy
    have hvx : ((q * (x.val / q) : ℕ) : ZMod M).val = q * (x.val / q) := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt
        ((Nat.mul_div_le x.val q).trans_lt (by simpa [ZMod.card] using ZMod.val_lt x))]
    have hvy : ((q * (y.val / q) : ℕ) : ZMod M).val = q * (y.val / q) := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt
        ((Nat.mul_div_le y.val q).trans_lt (by simpa [ZMod.card] using ZMod.val_lt y))]
    dsimp only [φ] at hx
    rw [hvx, hvy, Nat.div_add_mod, Nat.div_add_mod] at hx
    exact ZMod.val_injective M hx
  have hcard : M ≤ Fintype.card {x : ZMod M // x.val % q = 0} * q := by
    simpa [ZMod.card] using Fintype.card_le_of_injective φ hφ_inj
  rw [hzero, ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hMpos.ne'))
    (Or.inl (ENNReal.natCast_ne_top _))]
  calc (F.order d : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞)
      ≤ (q : ℝ≥0∞)⁻¹ * (((Fintype.card {x : ZMod M // x.val % q = 0} : ℕ) : ℝ≥0∞) *
          (q : ℝ≥0∞)) := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) zero_le
    _ = _ := by
        rw [← mul_assoc, mul_comm (q : ℝ≥0∞)⁻¹, mul_assoc,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hqpos.ne') (ENNReal.natCast_ne_top _),
          mul_one]

private theorem inv_order_le_sampleExp_zero_nnreal (n : ℕ) (d : F.Desc) :
    (F.order d : ℝ≥0)⁻¹ ≤
      Game.succProbability
        (((ProbComp.eval (F.sampleExp n d)).map
          (Nat.cast : ℕ → ZMod (F.order d))).map fun a : ZMod (F.order d) => decide (a = 0)) := by
  have h := F.inv_order_le_sampleExp_zero n d
  have h0 :
      (((ProbComp.eval (F.sampleExp n d)).map
          (Nat.cast : ℕ → ZMod (F.order d))).map fun a : ZMod (F.order d) => decide (a = 0)) true =
        ((ProbComp.eval (F.sampleExp n d)).map
          (Nat.cast : ℕ → ZMod (F.order d))) 0 := by
    rw [PMF.map_apply, tsum_fintype,
      Finset.sum_eq_single (0 : ZMod (F.order d))
        (fun a _ ha => by simp [eq_comm, ha]) (by simp)]
    simp
  rw [← h0] at h
  ennreal_to_nnreal [Game.succProbability] using h

private theorem le_succProbability_pair_zero_or_zero (n : ℕ) (d : F.Desc) :
    ((2 * F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 ≤
      Game.succProbability
        ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
          (ProbComp.eval (F.sampleExp n d)).bind fun b =>
            PMF.pure (decide ((a : ZMod (F.order d)) = 0 ∨ (b : ZMod (F.order d)) = 0))) := by
  let q := F.order d
  let μ : PMF (ZMod q) := (ProbComp.eval (F.sampleExp n d)).map Nat.cast
  let p : ℝ≥0 := (μ 0).toNNReal
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
  have hq1 : 1 ≤ q := (F.prime_order d).one_le
  have hμp : μ 0 = (p : ℝ≥0∞) := (ENNReal.coe_toNNReal (PMF.apply_ne_top μ 0)).symm
  have hp_ge : (q : ℝ≥0)⁻¹ ≤ p := by
    rw [← ENNReal.coe_le_coe, ← hμp, ENNReal.coe_inv hq0, ENNReal.coe_natCast]
    exact F.inv_order_le_sampleExp_zero n d
  have hp_le : p ≤ 1 := ENNReal.coe_le_coe.mp (hμp ▸ PMF.coe_le_one μ 0)
  have hnot : (μ.bind fun a : ZMod q => PMF.pure (decide (a ≠ 0))) true = 1 - μ 0 := by
    refine ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top μ 0) ?_
    have hts : ∑ x : ZMod q, μ x = 1 := by simpa only [tsum_fintype] using PMF.tsum_coe μ
    rw [PMF.bind_apply, tsum_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)),
      show μ 0 * (PMF.pure (decide ((0 : ZMod q) ≠ 0))) true = 0 by simp, zero_add,
      show ∑ x ∈ Finset.univ.erase (0 : ZMod q), μ x * (PMF.pure (decide (x ≠ 0))) true =
          ∑ x ∈ Finset.univ.erase (0 : ZMod q), μ x from
        Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1],
      add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)), hts]
  have hprod :
      (μ.bind fun a : ZMod q => μ.bind fun b : ZMod q => PMF.pure (decide (a = 0 ∨ b = 0))) false =
        (μ.bind fun a : ZMod q => PMF.pure (decide (a ≠ 0))) true *
          (μ.bind fun b : ZMod q => PMF.pure (decide (b ≠ 0))) true := by
    simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => tsum_congr fun b => ?_
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, mul_comm]
  have hsum :
      Game.succProbability
          (μ.bind fun a : ZMod q => μ.bind fun b : ZMod q => PMF.pure (decide (a = 0 ∨ b = 0))) =
        1 - (1 - p) ^ 2 := by
    refine eq_tsub_of_add_eq ?_
    have hfail :
        Game.failProbability
            (μ.bind fun a : ZMod q => μ.bind fun b : ZMod q => PMF.pure (decide (a = 0 ∨ b = 0))) =
          (1 - p) ^ 2 := by
      rw [Game.failProbability, hprod, hnot, hμp, ← sq, ← ENNReal.coe_one, ← ENNReal.coe_sub,
        ← ENNReal.coe_pow, ENNReal.toNNReal_coe]
    rw [← hfail]
    exact Game.succProbability_add_failProbability _
  rw [show ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
      (ProbComp.eval (F.sampleExp n d)).bind fun b =>
        PMF.pure (decide ((a : ZMod q) = 0 ∨ (b : ZMod q) = 0))) =
      μ.bind fun a : ZMod q => μ.bind fun b : ZMod q => PMF.pure (decide (a = 0 ∨ b = 0)) by
    simp only [μ, PMF.bind_map, Function.comp_def], hsum, ← NNReal.coe_le_coe]
  have hp_geR : (q : ℝ)⁻¹ ≤ (p : ℝ) := by exact_mod_cast hp_ge
  have hp_leR : (p : ℝ) ≤ 1 := by exact_mod_cast hp_le
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
  rw [NNReal.coe_sub (pow_le_one₀ zero_le tsub_le_self), NNReal.coe_one, NNReal.coe_pow,
    NNReal.coe_sub hp_le, NNReal.coe_one, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_natCast, Nat.cast_sub (by omega : 1 ≤ 2 * q)]
  push_cast
  rw [show (2 * (q : ℝ) - 1) / (q : ℝ) ^ 2 = 1 - (1 - (q : ℝ)⁻¹) ^ 2 by field_simp; ring]
  have hsq : (1 - (p : ℝ)) ^ 2 ≤ (1 - (q : ℝ)⁻¹) ^ 2 := by nlinarith
  linarith

private theorem le_succProbability_pair_eq (n : ℕ) (d : F.Desc) :
    (F.order d : ℝ≥0)⁻¹ ≤
      Game.succProbability
        ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
          (ProbComp.eval (F.sampleExp n d)).bind fun b =>
            PMF.pure (decide ((a : ZMod (F.order d)) = (b : ZMod (F.order d))))) := by
  let q := F.order d
  let μ : PMF (ZMod q) := (ProbComp.eval (F.sampleExp n d)).map Nat.cast
  have hprob :
      (μ.bind fun a : ZMod q => μ.bind fun b : ZMod q => PMF.pure (decide (a = b))) true =
        ∑ a : ZMod q, μ a * μ a := by
    simp only [PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a (fun b _ hba => by simp [Ne.symm hba]) (by simp)]
    simp
  have hcs : (q : ℝ)⁻¹ ≤ ∑ a : ZMod q, (μ a).toReal ^ 2 := by
    have hle := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod q)))
      (f := fun a => (μ a).toReal)
    rw [Finset.card_univ, ZMod.card, ← ENNReal.toReal_sum fun a _ => PMF.apply_ne_top μ a,
      (by simpa only [tsum_fintype] using μ.tsum_coe : ∑ a : ZMod q, μ a = 1),
      (by simp : (1 : ℝ≥0∞).toReal ^ 2 = 1)] at hle
    rwa [inv_le_iff_one_le_mul₀ (by exact_mod_cast (F.prime_order d).pos), mul_comm]
  rw [show ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
      (ProbComp.eval (F.sampleExp n d)).bind fun b =>
        PMF.pure (decide ((a : ZMod q) = (b : ZMod q)))) =
      μ.bind fun a : ZMod q => μ.bind fun b : ZMod q => PMF.pure (decide (a = b)) by
    simp only [μ, PMF.bind_map, Function.comp_def], ← NNReal.coe_le_coe, Game.coe_succProbability,
    hprob, ENNReal.toReal_sum fun a _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top μ a) (PMF.apply_ne_top μ a)]
  simpa only [NNReal.coe_inv, NNReal.coe_natCast, ENNReal.toReal_mul, sq] using hcs

private theorem succProbability_seqMultiRun_ge {σ : Type}
    (step : σ → ProbComp (Bool × σ)) (single : ProbComp Bool) (st₀ : σ)
    (hconst : ∀ st, ProbComp.eval (step st) = (ProbComp.eval single).map (fun ok => (ok, st₀)))
    {p : ℝ≥0} (hp : p ≤ Game.succProbability (ProbComp.eval single))
    (k : ℕ) (st : σ) :
    p ^ k ≤ Game.succProbability (ProbComp.eval (Game.seqMultiRun step k st)) := by
  have hpE : (p : ℝ≥0∞) ≤ (ProbComp.eval single) true := by
    rw [← Game.coe_succProbability_ennreal]
    exact ENNReal.coe_le_coe.mpr hp
  have hstep : ∀ m st',
      (p : ℝ≥0∞) ^ m ≤ (ProbComp.eval (Game.seqMultiRun step m st')) true := by
    intro m
    induction m with
    | zero =>
        intro st'
        simp [Game.seqMultiRun, ProbComp.eval_pure]
    | succ m ih =>
        intro st'
        simp only [Game.seqMultiRun, ProbComp.eval_bind, hconst st', PMF.bind_map,
          PMF.bind_apply, tsum_fintype, Fintype.sum_bool, Function.comp_apply]
        simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
          PMF.pure_apply, Bool.true_eq_false, mul_zero, add_zero]
        rw [pow_succ']
        exact mul_le_mul hpE (ih st₀) zero_le zero_le
  rw [← ENNReal.coe_le_coe, ENNReal.coe_pow, Game.coe_succProbability_ennreal]
  exact hstep k st

private theorem order_add_div_pow_bound_lt_one {c N n q k : ℕ} (hq : 2 ≤ q)
    (hc : 4 * c ≤ 2 ^ N) (hn : N ≤ n) (hk : 1 ≤ k) :
    (q : ℝ≥0)⁻¹ + (c : ℝ≥0) / 2 ^ n ≤ 3 / 4 ∧
      ((q : ℝ≥0)⁻¹ + (c : ℝ≥0) / 2 ^ n) ^ k ≤ (3 / 4 : ℝ≥0) ^ k ∧
      (3 / 4 : ℝ≥0) ^ k < 1 := by
  have h1 : (q : ℝ≥0)⁻¹ + (c : ℝ≥0) / 2 ^ n ≤ 3 / 4 := by
    have hinv : (q : ℝ≥0)⁻¹ ≤ 1 / 2 :=
      (inv_anti₀ (by positivity) (by exact_mod_cast hq : (2 : ℝ≥0) ≤ q)).trans_eq (one_div _).symm
    have hcn : (c : ℝ≥0) / 2 ^ n ≤ 1 / 4 := by
      have hpow : (4 * c : ℝ≥0) ≤ 2 ^ n := by
        exact_mod_cast hc.trans (Nat.pow_le_pow_right (by norm_num) hn)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      simpa [mul_comm] using hpow
    exact (add_le_add hinv hcn).trans_eq (by ext; norm_num)
  have h3 : (3 / 4 : ℝ≥0) ^ k < 1 :=
    (pow_le_pow_of_le_one zero_le (by exact_mod_cast (by norm_num : (3 / 4 : ℝ) ≤ 1)) hk).trans_lt
      (by simpa using (by exact_mod_cast (by norm_num : (3 / 4 : ℝ) < 1) : (3 / 4 : ℝ≥0) < 1))
  exact ⟨h1, pow_le_pow_left' h1 k, h3⟩

private theorem computesInControlTimeOn_pullback_eq {α β α' : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encA' : α' ↪ List Bool}
    {tapes states : ℕ} {T : ℕ → ℕ}
    {prog : α → ProbComp β} {prog' : α' → ProbComp β}
    (fA : α → α') (hA : ∀ a, encA a = encA' (fA a))
    (hdist : ∀ a, ProbComp.eval (prog a) = ProbComp.eval (prog' (fA a)))
    (h : ComputesInControlTimeOn encA' encB tapes states (fun a' => T (encA' a').length) prog') :
    ComputesInControlTimeOn encA encB tapes states (fun a => T (encA a).length) prog := by
  rcases h with ⟨k, State, hfin, m, hk, hs, hm⟩
  refine ⟨k, State, hfin, m, hk, hs, fun a => ?_⟩
  have hm' := hm (fA a)
  dsimp only at hm'
  rw [← hA a, ← hdist a] at hm'
  exact hm'

private theorem eval_undeniableSampleElem (n : ℕ) (d : F.Desc) :
    ProbComp.eval (F.undeniableSampleElem n d) =
      (ProbComp.eval (F.sampleExp n d)).map fun y =>
        F.encode d ((y : ZMod (F.order d)) • F.generator d) := by
  simp only [undeniableSampleElem, pmf_norm, F.smul_encode, ← PMF.bind_pure_comp]

private theorem eval_undeniableConfirmChallenge (n : ℕ) (d : F.Desc) (m : F.Carrier d) :
    ProbComp.eval (F.undeniableConfirmChallenge n d (F.encode d m)) =
      (ProbComp.eval (F.sampleExp n d)).bind fun a =>
        (ProbComp.eval (F.sampleExp n d)).map fun b =>
          WordChallenge.mk
            (F.encScalar d (a : ZMod (F.order d)))
            (F.encScalar d (b : ZMod (F.order d)))
            (F.encode d (Protocols.UndeniableSig.challenge (F.generator d) m
              (a : ZMod (F.order d)) (b : ZMod (F.order d)))) := by
  simp only [undeniableConfirmChallenge, pmf_norm, ← PMF.bind_pure_comp,
    PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, Turing.MultiTapeTM.encNat_apply,
    ZMod.val_natCast, F.smul_encode, F.add_encode, Protocols.UndeniableSig.challenge]

/-! ### Concrete confirmation & disavowal soundness (`Game.SuccWithin`, unconditional) -/

section ConcreteSoundness

/-- Concrete `Game.SuccWithin` bound for one-round confirmation against any (even computationally
unbounded) cheating signer `D` on a forged signature word `zW n ≠ encode (d n) (sign (x n) (m n))`,
under arbitrary `{Resource, Within}`. -/
theorem succWithin_undeniableConfirmSoundGame {Resource : Type*}
    (d : ℕ → F.Desc) (m : ∀ n, F.Carrier (d n)) (x : ∀ n, ZMod (F.order (d n)))
    (zW : ℕ → List Bool) (hz : ∀ n, zW n ≠ F.encode (d n) (sign (x n) (m n)))
    (Within : ℕ → Resource → (F.Desc × List Bool → ProbComp (List Bool)) → Prop) :
    Game.SuccWithin
      (fun D n => F.undeniableConfirmSoundGame n (d n) (m n) (x n) (zW n) D)
      Within (fun n _ => (F.order (d n) : ℝ≥0)⁻¹ + 2 / 2 ^ n) :=
  fun n _ D _ => F.succProbability_undeniableConfirmSound_le n (d n) (m n) (x n) (hz n) D

/-- Concrete `Game.SuccWithin` bound for `k n`-round sequential adaptive confirmation against any
cheating signer `D` on forged signature words `zW n`, under arbitrary `{Resource, Within}`. -/
theorem succWithin_undeniableConfirmMultiRun {Resource : Type*}
    (k : ℕ → ℕ) (d : ℕ → F.Desc) (m : ∀ n, F.Carrier (d n))
    (x : ∀ n, ZMod (F.order (d n))) (zW : ℕ → List Bool)
    (hz : ∀ n, zW n ≠ F.encode (d n) (sign (x n) (m n)))
    (st : ℕ → List Bool)
    (Within : ℕ → Resource →
      (F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool)) → Prop) :
    Game.SuccWithin
      (fun D n => ProbComp.eval
        (F.undeniableConfirmMultiRun n (d n)
          (F.encode (d n) (x n • F.generator (d n))) (F.encode (d n) (m n))
          (zW n) D (k n) (st n)))
      Within (fun n _ => ((F.order (d n) : ℝ≥0)⁻¹ + 2 / 2 ^ n) ^ (k n)) :=
  fun n _ D _ =>
    F.succProbability_undeniableConfirmMultiSound_le n (d n) (m n) (x n) (hz n) D (k n) (st n)

/-- Non-trivial `< 1` concrete regime for confirmation soundness: for all `3 ≤ n` and any
prime-order group `d`, the single-round confirmation soundness bound is at most `3 / 4 < 1` and
the `k`-round bound (`1 ≤ k`) is at most `(3 / 4) ^ k < 1`. -/
theorem confirmSound_bound_lt_one {n : ℕ} (hn : 3 ≤ n) (d : F.Desc) {k : ℕ} (hk : 1 ≤ k) :
    (F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n ≤ 3 / 4 ∧
      ((F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n) ^ k ≤ (3 / 4 : ℝ≥0) ^ k ∧
      (3 / 4 : ℝ≥0) ^ k < 1 :=
  order_add_div_pow_bound_lt_one (F.prime_order d).two_le (by norm_num : 4 * 2 ≤ 2 ^ 3) hn hk

/-- Concrete `Game.SuccWithin` bound for two-challenge false disavowal against any cheating signer
`D` on valid signatures `sign (x n) (m n)`, under arbitrary `{Resource, Within}`. -/
theorem succWithin_undeniableDisavowSoundGame {Resource : Type*}
    (d : ℕ → F.Desc) (m : ∀ n, F.Carrier (d n)) (x : ∀ n, ZMod (F.order (d n)))
    (Within : ℕ → Resource →
      (F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool)) → Prop) :
    Game.SuccWithin
      (fun D n => F.undeniableDisavowSoundGame n (d n) (m n) (x n) D)
      Within (fun n _ => (F.order (d n) : ℝ≥0)⁻¹ + 4 / 2 ^ n) :=
  fun n _ D _ => F.succProbability_undeniableDisavowSound_le n (d n) (m n) (x n) D

/-- Concrete `Game.SuccWithin` bound for `k n`-round sequential adaptive false disavowal against any
cheating signer `D` on valid signatures `sign (x n) (m n)`, under arbitrary `{Resource, Within}`. -/
theorem succWithin_undeniableDisavowMultiRun {Resource : Type*}
    (k : ℕ → ℕ) (d : ℕ → F.Desc) (m : ∀ n, F.Carrier (d n))
    (x : ∀ n, ZMod (F.order (d n))) (st : ℕ → List Bool)
    (Within : ℕ → Resource →
      (F.Desc × List Bool × List Bool × List Bool →
        ProbComp ((List Bool × List Bool) × List Bool)) → Prop) :
    Game.SuccWithin
      (fun D n => ProbComp.eval
        (F.undeniableDisavowMultiRun n (d n)
          (F.encode (d n) (x n • F.generator (d n))) (F.encode (d n) (m n))
          (F.encode (d n) (sign (x n) (m n))) D (k n) (st n)))
      Within (fun n _ => ((F.order (d n) : ℝ≥0)⁻¹ + 4 / 2 ^ n) ^ (k n)) :=
  fun n _ D _ =>
    F.succProbability_undeniableDisavowMultiSound_le n (d n) (m n) (x n) D (k n) (st n)

/-- Non-trivial `< 1` concrete regime for false disavowal soundness: for all `4 ≤ n` and any
prime-order group `d`, the single-round bound is at most `3 / 4 < 1` and the `k`-round bound
(`1 ≤ k`) is at most `(3 / 4) ^ k < 1`. -/
theorem disavowSound_bound_lt_one {n : ℕ} (hn : 4 ≤ n) (d : F.Desc) {k : ℕ} (hk : 1 ≤ k) :
    (F.order d : ℝ≥0)⁻¹ + 4 / 2 ^ n ≤ 3 / 4 ∧
      ((F.order d : ℝ≥0)⁻¹ + 4 / 2 ^ n) ^ k ≤ (3 / 4 : ℝ≥0) ^ k ∧
      (3 / 4 : ℝ≥0) ^ k < 1 :=
  order_add_div_pow_bound_lt_one (F.prime_order d).two_le (by norm_num : 4 * 4 ≤ 2 ^ 4) hn hk

end ConcreteSoundness

/-! ### Soundness & disavowal tightness witnesses and boundary refutations -/

section SoundnessRefutations

/-- Deterministic cheating signer for confirmation soundness: responds `x • chW`, which matches the
verifier check for the forged candidate `zW = encode d 0` on message `m = g` (with `x ≠ 0`) whenever
the challenge scalar `a ≡ 0 [MOD q]`. -/
@[expose] noncomputable def undeniableConfirmZeroForgerSigner (x : ℕ) :
    F.Desc × List Bool → ProbComp (List Bool) :=
  fun (d, chW) => pure (F.smul (d, x, chW))

/-- `F.undeniableConfirmZeroForgerSigner x` is computable in deterministic polynomial time. -/
theorem isPPTOn_undeniableConfirmZeroForgerSigner (x : ℕ) :
    IsPPTOn (encProd F.encDesc encBits) encBits (F.undeniableConfirmZeroForgerSigner x) := by
  unfold undeniableConfirmZeroForgerSigner
  have hcomp : ComputableInPolyTime (fun p : F.Desc × List Bool => F.smul (p.1, x, p.2))
      (encProd F.encDesc encBits) encBits := by
    have _ : ComputableInPolyTime (fun _ : F.Desc × List Bool => x)
        (encProd F.encDesc encBits) encNat := ComputableInPolyTime.const x
    fun_prop
  exact hcomp.isPPTOn

private theorem eval_confirmSound_zeroForger (n : ℕ) (d : F.Desc) {x : ZMod (F.order d)}
    (hx : x ≠ 0) :
    F.undeniableConfirmSoundGame n d (F.generator d) x (F.encode d 0)
        (F.undeniableConfirmZeroForgerSigner x.val) =
      ((ProbComp.eval (F.sampleExp n d)).map
        (Nat.cast : ℕ → ZMod (F.order d))).map fun a : ZMod (F.order d) => decide (a = 0) := by
  have heval (a b : ZMod (F.order d)) :
      F.undeniableConfirmCheck ⟨d, F.encode d (x • F.generator d), F.encode d 0,
          F.encScalar d a, F.encScalar d b,
          F.smul (d, x.val, F.encode d
            (Protocols.UndeniableSig.challenge (F.generator d) (F.generator d) a b))⟩ =
        decide (a = 0) := by
    rw [F.smul_encode, ZMod.natCast_zmod_val, undeniableConfirmCheck_encode,
      Protocols.UndeniableSig.challenge, Protocols.UndeniableSig.challenge, smul_zero, zero_add]
    have hlin : x • (a • F.generator d + b • F.generator d) =
        (a * x) • F.generator d + b • (x • F.generator d) := by module
    rw [decide_eq_decide, hlin, add_eq_right, smul_eq_zero, or_iff_left (F.generator_ne_zero d),
      mul_eq_zero, or_iff_left hx]
  simp only [undeniableConfirmSoundGame, undeniableConfirmZeroForgerSigner,
    F.eval_undeniableConfirmChallenge, pmf_norm, heval, PMF.bind_const, PMF.map_comp]
  rfl

/-- For every prime-order group `d` and nonzero secret key `x`, `undeniableConfirmZeroForgerSigner`
wins one round of `undeniableConfirmSoundGame` on forgery `encode d 0` with probability at least
`(F.order d)⁻¹`. -/
theorem le_succProbability_undeniableConfirmSoundGame_zeroForger (n : ℕ) (d : F.Desc)
    {x : ZMod (F.order d)} (hx : x ≠ 0) :
    (F.order d : ℝ≥0)⁻¹ ≤
      Game.succProbability (F.undeniableConfirmSoundGame n d (F.generator d) x (F.encode d 0)
        (F.undeniableConfirmZeroForgerSigner x.val)) := by
  rw [F.eval_confirmSound_zeroForger n d hx]
  exact F.inv_order_le_sampleExp_zero_nnreal n d

/-- Tightness refutation for `succWithin_undeniableConfirmSoundGame`: any bound strictly below
`(F.order (d n₀))⁻¹` fails whenever `x n₀ ≠ 0` and `undeniableConfirmZeroForgerSigner` is
admissible at `(n₀, r₀)`. -/
theorem not_succWithin_undeniableConfirmSound_lt {Resource : Type*}
    (d : ℕ → F.Desc) (x : ∀ n, ZMod (F.order (d n)))
    {Within : ℕ → Resource → (F.Desc × List Bool → ProbComp (List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource} (hx : x n₀ ≠ 0)
    (hw : Within n₀ r₀ (F.undeniableConfirmZeroForgerSigner (x n₀).val))
    (hlt : ε n₀ r₀ < (F.order (d n₀) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
        (fun D n => F.undeniableConfirmSoundGame n (d n) (F.generator (d n)) (x n)
          (F.encode (d n) 0) D)
        Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ (F.undeniableConfirmZeroForgerSigner (x n₀).val) hw
    (hlt.trans_le (F.le_succProbability_undeniableConfirmSoundGame_zeroForger n₀ (d n₀) hx))

/-- Stateless `k`-round confirmation cheating signer wrapping
`undeniableConfirmZeroForgerSigner`. -/
@[expose] noncomputable def undeniableConfirmMultiZeroForgerSigner (x : ℕ) :
    F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool) :=
  fun (d, _, chW) => pure (F.smul (d, x, chW), [])

/-- `F.undeniableConfirmMultiZeroForgerSigner x` is uniform strict PPT. -/
theorem isPPTOn_undeniableConfirmMultiZeroForgerSigner (x : ℕ) :
    IsPPTOn (encProd F.encDesc (encProd encBits encBits)) (encProd encBits encBits)
      (F.undeniableConfirmMultiZeroForgerSigner x) := by
  unfold undeniableConfirmMultiZeroForgerSigner
  have hcomp : ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool => (F.smul (p.1, x, p.2.2), ([] : List Bool)))
      (encProd F.encDesc (encProd encBits encBits)) (encProd encBits encBits) := by
    have _ : ComputableInPolyTime (fun _ : F.Desc × List Bool × List Bool => x)
        (encProd F.encDesc (encProd encBits encBits)) encNat := ComputableInPolyTime.const x
    fun_prop
  exact hcomp.isPPTOn

/-- Over `k` sequential confirmation rounds on forgery `encode d 0` (`x ≠ 0`),
`undeniableConfirmMultiZeroForgerSigner` succeeds with prob. at least `((F.order d)⁻¹) ^ k`. -/
theorem le_succProbability_undeniableConfirmMultiRun_zeroForger (n : ℕ) (d : F.Desc)
    {x : ZMod (F.order d)} (hx : x ≠ 0) (k : ℕ) (st : List Bool) :
    ((F.order d : ℝ≥0)⁻¹) ^ k ≤
      Game.succProbability (ProbComp.eval
        (F.undeniableConfirmMultiRun n d (F.encode d (x • F.generator d))
          (F.encode d (F.generator d)) (F.encode d 0)
          (F.undeniableConfirmMultiZeroForgerSigner x.val) k st)) := by
  let single : ProbComp Bool := do
    let ch ← F.undeniableConfirmChallenge n d (F.encode d (F.generator d))
    let respW ← F.undeniableConfirmZeroForgerSigner x.val (d, ch.challengeWord)
    return F.undeniableConfirmCheck ⟨d, F.encode d (x • F.generator d), F.encode d 0,
      ch.aBits, ch.bBits, respW⟩
  refine succProbability_seqMultiRun_ge _ single [] (fun st' => ?_) ?_ k st
  · simp only [single, undeniableConfirmMultiZeroForgerSigner, undeniableConfirmZeroForgerSigner,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_bind,
      PMF.pure_map]
  · simpa [single, undeniableConfirmSoundGame] using
      F.le_succProbability_undeniableConfirmSoundGame_zeroForger n d hx

/-- Tightness refutation for `succWithin_undeniableConfirmMultiRun`: any bound strictly below
`((F.order (d n₀))⁻¹) ^ (k n₀)` fails when `x n₀ ≠ 0` and
`undeniableConfirmMultiZeroForgerSigner` is admissible. -/
theorem not_succWithin_undeniableConfirmMultiRun_lt {Resource : Type*}
    (k : ℕ → ℕ) (d : ℕ → F.Desc) (x : ∀ n, ZMod (F.order (d n))) (st : ℕ → List Bool)
    {Within : ℕ → Resource →
      (F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource} (hx : x n₀ ≠ 0)
    (hw : Within n₀ r₀ (F.undeniableConfirmMultiZeroForgerSigner (x n₀).val))
    (hlt : ε n₀ r₀ < ((F.order (d n₀) : ℝ≥0)⁻¹) ^ (k n₀)) :
    ¬ Game.SuccWithin
        (fun D n => ProbComp.eval
          (F.undeniableConfirmMultiRun n (d n)
            (F.encode (d n) (x n • F.generator (d n))) (F.encode (d n) (F.generator (d n)))
            (F.encode (d n) 0) D (k n) (st n)))
        Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ (F.undeniableConfirmMultiZeroForgerSigner (x n₀).val) hw
    (hlt.trans_le
      (F.le_succProbability_undeniableConfirmMultiRun_zeroForger n₀ (d n₀) hx (k n₀) (st n₀)))

/-- Deterministic cheating signer for false disavowal soundness: responds
`(x • c₁ + g, x • c₂ + g)`, which differs from the valid confirmation response for `z = sign x m`
on every challenge and passes consistency iff the two challenge masks satisfy `a₁ = a₂`. -/
@[expose] noncomputable def undeniableDisavowCheatSigner (x : ℕ) :
    F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool) :=
  fun (d, c₁W, c₂W) =>
    let gW := F.encode d (F.generator d)
    pure (F.add (d, F.smul (d, x, c₁W), gW), F.add (d, F.smul (d, x, c₂W), gW))

/-- `F.undeniableDisavowCheatSigner x` is uniform strict PPT. -/
theorem isPPTOn_undeniableDisavowCheatSigner (x : ℕ) :
    IsPPTOn (encProd F.encDesc (encProd encBits encBits)) (encProd encBits encBits)
      (F.undeniableDisavowCheatSigner x) := by
  unfold undeniableDisavowCheatSigner
  have hcomp : ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool =>
        let gW := F.encode p.1 (F.generator p.1)
        (F.add (p.1, F.smul (p.1, x, p.2.1), gW), F.add (p.1, F.smul (p.1, x, p.2.2), gW)))
      (encProd F.encDesc (encProd encBits encBits)) (encProd encBits encBits) := by
    have _ : ComputableInPolyTime (fun _ : F.Desc × List Bool × List Bool => x)
        (encProd F.encDesc (encProd encBits encBits)) encNat := ComputableInPolyTime.const x
    fun_prop
  exact hcomp.isPPTOn

private theorem disavows_cheat_iff (d : F.Desc) (m : F.Carrier d)
    (x a₁ b₁ a₂ b₂ : ZMod (F.order d)) :
    Disavows (x • F.generator d) (sign x m) a₁ b₁ a₂ b₂
        (x • Protocols.UndeniableSig.challenge (F.generator d) m a₁ b₁ + F.generator d)
        (x • Protocols.UndeniableSig.challenge (F.generator d) m a₂ b₂ + F.generator d) ↔
      a₁ = a₂ := by
  have hsub (a b : ZMod (F.order d)) :
      x • Protocols.UndeniableSig.challenge (F.generator d) m a b + F.generator d -
        b • (x • F.generator d) = a • sign x m + F.generator d := by
    simp only [Protocols.UndeniableSig.challenge, sign]
    module
  have hne (a b : ZMod (F.order d)) :
      x • Protocols.UndeniableSig.challenge (F.generator d) m a b + F.generator d ≠
        Protocols.UndeniableSig.challenge (x • F.generator d) (sign x m) a b := by
    intro heq
    apply F.generator_ne_zero d
    have := congrArg (· - x • Protocols.UndeniableSig.challenge (F.generator d) m a b) heq
    have hchal : Protocols.UndeniableSig.challenge (x • F.generator d) (sign x m) a b =
        x • Protocols.UndeniableSig.challenge (F.generator d) m a b := by
      simp only [Protocols.UndeniableSig.challenge, sign]
      module
    rw [hchal] at this
    simpa using this
  have hcons : Consistent (x • F.generator d) a₁ b₁ a₂ b₂
      (x • Protocols.UndeniableSig.challenge (F.generator d) m a₁ b₁ + F.generator d)
      (x • Protocols.UndeniableSig.challenge (F.generator d) m a₂ b₂ + F.generator d) ↔
      a₁ = a₂ := by
    rw [Consistent, hsub, hsub]
    have hmod : a₂ • (a₁ • sign x m) = a₁ • (a₂ • sign x m) := by module
    simp only [smul_add, hmod, add_right_inj, (F.smul_generator_injective d).eq_iff, eq_comm]
  simp [Disavows, hne a₁ b₁, hne a₂ b₂, hcons]

/-- For every prime-order group `d`, message `m`, and secret key `x`, `undeniableDisavowCheatSigner`
falsely disavows the valid signature `sign x m` with probability at least `(F.order d)⁻¹`. -/
theorem le_succProbability_undeniableDisavowSoundGame_cheat (n : ℕ) (d : F.Desc)
    (m : F.Carrier d) (x : ZMod (F.order d)) :
    (F.order d : ℝ≥0)⁻¹ ≤
      Game.succProbability (F.undeniableDisavowSoundGame n d m x
        (F.undeniableDisavowCheatSigner x.val)) := by
  have heq :
      F.undeniableDisavowSoundGame n d m x (F.undeniableDisavowCheatSigner x.val) =
        (ProbComp.eval (F.sampleExp n d)).bind fun a₁ =>
          (ProbComp.eval (F.sampleExp n d)).bind fun a₂ =>
            PMF.pure (decide ((a₁ : ZMod (F.order d)) = (a₂ : ZMod (F.order d)))) := by
    simp only [undeniableDisavowSoundGame, undeniableDisavowCheatSigner,
      F.eval_undeniableConfirmChallenge, pmf_norm, F.smul_encode, F.add_encode,
      ZMod.natCast_zmod_val, undeniableDisavowCheck_encode, disavows_cheat_iff, PMF.bind_const]
  rw [heq]
  exact F.le_succProbability_pair_eq n d

/-- Tightness refutation for `succWithin_undeniableDisavowSoundGame`: any bound strictly below
`(F.order (d n₀))⁻¹` fails whenever `undeniableDisavowCheatSigner` is admissible. -/
theorem not_succWithin_undeniableDisavowSound_lt {Resource : Type*}
    (d : ℕ → F.Desc) (m : ∀ n, F.Carrier (d n)) (x : ∀ n, ZMod (F.order (d n)))
    {Within : ℕ → Resource →
      (F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hw : Within n₀ r₀ (F.undeniableDisavowCheatSigner (x n₀).val))
    (hlt : ε n₀ r₀ < (F.order (d n₀) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (fun D n => F.undeniableDisavowSoundGame n (d n) (m n) (x n) D) Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ (F.undeniableDisavowCheatSigner (x n₀).val) hw
    (hlt.trans_le (F.le_succProbability_undeniableDisavowSoundGame_cheat n₀ (d n₀) (m n₀) (x n₀)))

/-- Stateless `k`-round cheating signer for false disavowal wrapping
`undeniableDisavowCheatSigner`. -/
@[expose] noncomputable def undeniableDisavowMultiCheatSigner (x : ℕ) :
    F.Desc × List Bool × List Bool × List Bool →
      ProbComp ((List Bool × List Bool) × List Bool) :=
  fun (d, _, c₁W, c₂W) =>
    let gW := F.encode d (F.generator d)
    pure ((F.add (d, F.smul (d, x, c₁W), gW), F.add (d, F.smul (d, x, c₂W), gW)), [])

/-- `F.undeniableDisavowMultiCheatSigner x` is uniform strict PPT. -/
theorem isPPTOn_undeniableDisavowMultiCheatSigner (x : ℕ) :
    IsPPTOn (encProd F.encDesc (encProd encBits (encProd encBits encBits)))
      (encProd (encProd encBits encBits) encBits)
      (F.undeniableDisavowMultiCheatSigner x) := by
  unfold undeniableDisavowMultiCheatSigner
  have hcomp : ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool × List Bool =>
        let gW := F.encode p.1 (F.generator p.1)
        ((F.add (p.1, F.smul (p.1, x, p.2.2.1), gW),
          F.add (p.1, F.smul (p.1, x, p.2.2.2), gW)), ([] : List Bool)))
      (encProd F.encDesc (encProd encBits (encProd encBits encBits)))
      (encProd (encProd encBits encBits) encBits) := by
    have _ : ComputableInPolyTime (fun _ : F.Desc × List Bool × List Bool × List Bool => x)
        (encProd F.encDesc (encProd encBits (encProd encBits encBits))) encNat :=
      ComputableInPolyTime.const x
    fun_prop
  exact hcomp.isPPTOn

/-- Over `k` sequential rounds on a valid signature `sign x m`, `undeniableDisavowMultiCheatSigner`
falsely disavows with probability at least `((F.order d)⁻¹) ^ k`. -/
theorem le_succProbability_undeniableDisavowMultiRun_cheat (n : ℕ) (d : F.Desc)
    (m : F.Carrier d) (x : ZMod (F.order d)) (k : ℕ) (st : List Bool) :
    ((F.order d : ℝ≥0)⁻¹) ^ k ≤
      Game.succProbability (ProbComp.eval
        (F.undeniableDisavowMultiRun n d (F.encode d (x • F.generator d))
          (F.encode d m) (F.encode d (sign x m))
          (F.undeniableDisavowMultiCheatSigner x.val) k st)) := by
  let single : ProbComp Bool := do
    let ch₁ ← F.undeniableConfirmChallenge n d (F.encode d m)
    let ch₂ ← F.undeniableConfirmChallenge n d (F.encode d m)
    let (d₁W, d₂W) ← F.undeniableDisavowCheatSigner x.val (d, ch₁.challengeWord, ch₂.challengeWord)
    return F.undeniableDisavowCheck ⟨d, F.encode d (x • F.generator d), F.encode d (sign x m),
      ch₁.aBits, ch₁.bBits, d₁W, ch₂.aBits, ch₂.bBits, d₂W⟩
  refine succProbability_seqMultiRun_ge _ single [] (fun st' => ?_) ?_ k st
  · simp only [single, undeniableDisavowMultiCheatSigner, undeniableDisavowCheatSigner,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_bind,
      PMF.pure_map]
  · simpa [single, undeniableDisavowSoundGame] using
      F.le_succProbability_undeniableDisavowSoundGame_cheat n d m x

/-- Tightness refutation for `succWithin_undeniableDisavowMultiRun`: any bound strictly below
`((F.order (d n₀))⁻¹) ^ (k n₀)` fails whenever `undeniableDisavowMultiCheatSigner` is
admissible. -/
theorem not_succWithin_undeniableDisavowMultiRun_lt {Resource : Type*}
    (k : ℕ → ℕ) (d : ℕ → F.Desc) (m : ∀ n, F.Carrier (d n)) (x : ∀ n, ZMod (F.order (d n)))
    (st : ℕ → List Bool)
    {Within : ℕ → Resource →
      (F.Desc × List Bool × List Bool × List Bool →
        ProbComp ((List Bool × List Bool) × List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hw : Within n₀ r₀ (F.undeniableDisavowMultiCheatSigner (x n₀).val))
    (hlt : ε n₀ r₀ < ((F.order (d n₀) : ℝ≥0)⁻¹) ^ (k n₀)) :
    ¬ Game.SuccWithin
        (fun D n => ProbComp.eval
          (F.undeniableDisavowMultiRun n (d n)
            (F.encode (d n) (x n • F.generator (d n))) (F.encode (d n) (m n))
            (F.encode (d n) (sign (x n) (m n))) D (k n) (st n)))
        Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ (F.undeniableDisavowMultiCheatSigner (x n₀).val) hw
    (hlt.trans_le
      (F.le_succProbability_undeniableDisavowMultiRun_cheat n₀ (d n₀) (m n₀) (x n₀) (k n₀) (st n₀)))

/-- Completeness boundary for honest disavowal on canonical forgeries: honest two-challenge
disavowal fails with probability at least `(2 * F.order d - 1) / (F.order d) ^ 2` (exact match to
`a₁ = 0 ∨ a₂ = 0`). -/
theorem le_failProbability_undeniableDisavowHonestGame_forgery (n : ℕ) (d : F.Desc)
    (m : F.Carrier d) (x : ZMod (F.order d)) {zW : List Bool}
    (helem : F.isElem (d, zW) = true) (hz : zW ≠ F.encode d (sign x m)) :
    ((2 * F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 ≤
      Game.failProbability (F.undeniableDisavowHonestGame n d m x zW) := by
  obtain ⟨z, _, rfl⟩ := F.exists_decode_eq_some_of_isElem helem
  have hz' : z ≠ sign x m := fun h => hz (congrArg (F.encode d) h)
  have heq :
      (F.undeniableDisavowHonestGame n d m x (F.encode d z)).map Bool.not =
        (ProbComp.eval (F.sampleExp n d)).bind fun a₁ =>
          (ProbComp.eval (F.sampleExp n d)).bind fun a₂ =>
            PMF.pure (decide ((a₁ : ZMod (F.order d)) = 0 ∨ (a₂ : ZMod (F.order d)) = 0)) := by
    simp only [undeniableDisavowHonestGame, F.eval_undeniableConfirmChallenge, pmf_norm,
      undeniableSignWord_encode, undeniableDisavowCheck_encode, disavows_sign_iff,
      PMF.map_bind, PMF.bind_const]
    refine PMF.bind_congr_on_support _ _ _ fun a₁ _ =>
      PMF.bind_congr_on_support _ _ _ fun a₂ _ => ?_
    simp [decide_eq_false hz']
  rw [← Game.succProbability_not]
  change _ ≤ Game.succProbability ((F.undeniableDisavowHonestGame n d m x (F.encode d z)).map
    Bool.not)
  rw [heq]
  exact F.le_succProbability_pair_zero_or_zero n d

/-- Non-canonical signature words are never accepted by `undeniableDisavowHonestGame`, so honest
disavowal fails with exact probability `1`. -/
theorem failProbability_undeniableDisavowHonestGame_non_isElem (n : ℕ) (d : F.Desc)
    (m : F.Carrier d) (x : ZMod (F.order d)) {zW : List Bool}
    (hnon : F.isElem (d, zW) = false) :
    Game.failProbability (F.undeniableDisavowHonestGame n d m x zW) = 1 := by
  have heq : F.undeniableDisavowHonestGame n d m x zW = PMF.pure false := by
    simp [undeniableDisavowHonestGame, F.eval_undeniableConfirmChallenge, pmf_norm,
      undeniableSignWord_encode, undeniableDisavowCheck, hnon, PMF.bind_const]
  simp [heq, Game.failProbability]

end SoundnessRefutations

/-! ### Concrete no-oracle unforgeability under `WithinWordCDHControl` -/

section ConcreteUnforgeability

/-- Concrete `WithinWordCDHControl` unforgeability bound for `undeniableUUFNoOracleGame`: loses no
control budget on `A` and adds `2 / 2 ^ n` fair-coin sampling error. -/
theorem succWithin_undeniableUUFNoOracleGame_of_cdhControlWithin
    {setup : ℕ → PMF F.Desc} {εCDH : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
      (PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily) εCDH) :
    Game.SuccWithin (fun A n => F.undeniableUUFNoOracleGame setup A n)
      (PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily)
      (fun n B => εCDH n B + 2 / 2 ^ n) :=
  fun n B A hA =>
    (F.succProbability_undeniableUUFNoOracleGame_le setup A n).trans
      (add_le_add (hCDH n B A hA) le_rfl)

/-- Recover asymptotic no-oracle, random-message `UUF-NMA` unforgeability from finite-control
concrete `WithinWordCDHControl` bounds negligible along every polynomially bounded profile. -/
theorem wordCDH_undeniableUUFNoOracle_of_controlWithin {setup : ℕ → PMF F.Desc}
    {εCDH : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
      (PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily) εCDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εCDH n B)
    (A : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool))
    (hA : IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput encBits fun x => A x.1 x.2) :
    Negligible fun n => Game.succProbability (F.undeniableUUFNoOracleGame setup A n) := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  have hε := hneg B hB
  negligible using fun n =>
    F.succWithin_undeniableUUFNoOracleGame_of_cdhControlWithin hCDH n B A (hw n)

/-- Zero-signature lower bound for `undeniableUUFNoOracleGame` using `wordZeroCDHSolver` on a
prime-order group `d`: succeeds with prob. at least `(2 * F.order d - 1) / (F.order d) ^ 2`. -/
theorem le_succProbability_undeniableUUFNoOracle_wordZeroCDHSolver (n : ℕ) (d : F.Desc) :
    ((2 * F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 ≤
      Game.succProbability
        (F.undeniableUUFNoOracleGame (fun _ => PMF.pure d)
          F.toPrimeOrderGroupFamily.wordZeroCDHSolver n) := by
  have heq :
      F.undeniableUUFNoOracleGame (fun _ => PMF.pure d)
          F.toPrimeOrderGroupFamily.wordZeroCDHSolver n =
        (ProbComp.eval (F.sampleExp n d)).bind fun a =>
          (ProbComp.eval (F.sampleExp n d)).bind fun b =>
            PMF.pure (decide ((a : ZMod (F.order d)) = 0 ∨ (b : ZMod (F.order d)) = 0)) := by
    have hzero (a b : ZMod (F.order d)) :
        (F.isElem (d, F.encode d 0) &&
            (some (F.encode d 0) == F.undeniableSignWord d (F.encScalar d a)
              (F.encode d (b • F.generator d)))) =
          decide (a = 0 ∨ b = 0) := by
      have h0 : (0 : F.Carrier d) = (0 : ZMod (F.order d)) • F.generator d := (zero_smul _ _).symm
      rw [F.isElem_encode, undeniableSignWord_encode, Bool.true_and, sign, smul_smul,
        Bool.eq_iff_iff, beq_iff_eq, Option.some.injEq, decide_eq_true_eq,
        (F.encode_injective d).eq_iff, h0, (F.smul_generator_injective d).eq_iff,
        eq_comm (a := (0 : ZMod (F.order d))), mul_eq_zero]
    simp only [undeniableUUFNoOracleGame, Game.withSetup,
      PrimeOrderGroupFamily.eval_schnorrSigKeyGen, F.eval_undeniableSampleElem,
      PrimeOrderGroupFamily.wordZeroCDHSolver, pmf_norm, hzero]
  rw [heq]
  exact F.le_succProbability_pair_zero_or_zero n d

/-- Tightness refutation for `succWithin_undeniableUUFNoOracleGame_of_cdhControlWithin`: any
`WithinWordCDHControl` bound strictly below `(2 * F.order (d n₀) - 1) / (F.order (d n₀)) ^ 2`
fails against `wordZeroCDHSolver`. -/
theorem not_succWithin_undeniableUUFNoOracle_lt (d : ℕ → F.Desc) {n₀ : ℕ}
    {B₀ : ControlProfile} {ε : ℕ → ControlProfile → ℝ≥0}
    (hw : F.toPrimeOrderGroupFamily.WithinWordCDHControl n₀ B₀
      F.toPrimeOrderGroupFamily.wordZeroCDHSolver)
    (hlt : ε n₀ B₀ < ((2 * F.order (d n₀) - 1 : ℕ) : ℝ≥0) / (F.order (d n₀) : ℝ≥0) ^ 2) :
    ¬ Game.SuccWithin
        (fun A n => F.undeniableUUFNoOracleGame (fun m => PMF.pure (d m)) A n)
        (PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily) ε :=
  Game.SuccWithin.not_of_lt n₀ B₀ F.toPrimeOrderGroupFamily.wordZeroCDHSolver hw
    (hlt.trans_le (F.le_succProbability_undeniableUUFNoOracle_wordZeroCDHSolver n₀ (d n₀)))

/-- Finite-control admissibility for two-stage `WordConfirmNoOracleForger`: `A.forge` runs within
profile `B.1` on `encProd encUnary F.encWordCDHInstance` and `A.respond` runs within profile `B.2`
on `encProd encUnary encWordConfirmRespondInput`. -/
@[expose] def WithinWordConfirmNoOracleForgerControl (n : ℕ)
    (B : ControlProfile × ControlProfile) (A : WordConfirmNoOracleForger F) : Prop :=
  WithinControlProfile (encProd encUnary F.encWordCDHInstance) encWordForgeOutput n B.1
      (fun x => A.forge x.1 x.2) ∧
    WithinControlProfile (encProd encUnary encWordConfirmRespondInput) encBits n B.2
      (fun x => A.respond x.1 x.2)

/-- Every uniform strict PPT `WordConfirmNoOracleForger` admits fixed polynomially bounded
finite-control profiles `(B₁, B₂)` across all security parameters `n`. -/
theorem exists_withinWordConfirmNoOracleForgerControl_of_isPPT
    {A : WordConfirmNoOracleForger F} (hA : A.IsPPT) :
    ∃ B : ControlProfile × ControlProfile,
      PolynomiallyBounded B.1.profile ∧ PolynomiallyBounded B.2.profile ∧
        ∀ n, F.WithinWordConfirmNoOracleForgerControl n B A := by
  obtain ⟨B₁, hB₁, hw₁⟩ := exists_withinControlProfile_of_isPPTOn hA.1
  obtain ⟨B₂, hB₂, hw₂⟩ := exists_withinControlProfile_of_isPPTOn hA.2
  exact ⟨(B₁, B₂), hB₁, hB₂, fun n => ⟨hw₁ n, hw₂ n⟩⟩

/-- Finite-control profile induced on `A.toWordCDH` from stage-1 profile `B` and extraction glue
parameters `(kGlue, sGlue, c, d)`. -/
@[expose] noncomputable def confirmForgeToCDHControlProfile (kGlue sGlue c d : ℕ)
    (B : ControlProfile) : ControlProfile where
  tapes := kGlue + B.tapes + 2
  states := B.states + sGlue + compOverheadStates
  profile := seqTime B.profile (gluePoly c d)

/-- `confirmForgeToCDHControlProfile` preserves polynomial boundedness of step profiles. -/
theorem polynomiallyBounded_confirmForgeToCDHControlProfile (kGlue sGlue c d : ℕ)
    {B : ControlProfile} (hB : PolynomiallyBounded B.profile) :
    PolynomiallyBounded (confirmForgeToCDHControlProfile kGlue sGlue c d B).profile :=
  polynomiallyBounded_seqTime hB (polynomiallyBounded_gluePoly c d)

/-- **Genuine finite-control lift for `WordConfirmNoOracleForger.toWordCDH`**: fixed reduction
overheads `(kGlue, sGlue, c, d)` independent of `A` and `n` lift any
`WithinWordConfirmNoOracleForgerControl` bound to `WithinWordCDHControl`. -/
theorem exists_withinWordCDHControl_toWordCDH :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile × ControlProfile) (A : WordConfirmNoOracleForger F),
        F.WithinWordConfirmNoOracleForgerControl n B A →
        F.toPrimeOrderGroupFamily.WithinWordCDHControl n
          (confirmForgeToCDHControlProfile kGlue sGlue c d B.1) A.toWordCDH := by
  have hextract : ComputableInPolyTime WordForgeOutput.sigWord encWordForgeOutput encBits := by
    fun_prop
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hpure⟩ := exists_pure_controlTime hextract
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => ?_⟩
  have hfirst : ComputesInControlTimeOn F.toPrimeOrderGroupFamily.encWordCDHInput
      encWordForgeOutput B.1.tapes B.1.states
      (fun x => B.1.profile (F.toPrimeOrderGroupFamily.encWordCDHInput x).length)
      (fun x => A.forge x.1 ⟨x.2.1, x.2.2.1, x.2.2.2⟩) :=
    computesInControlTimeOn_pullback_eq (fun x => (x.1, ⟨x.2.1, x.2.2.1, x.2.2.2⟩))
      (fun _ => rfl) (fun _ => rfl) hA.1
  have hcomb := hfirst.bind_seqTime (gluePoly_mono_right c d) hpure
  exact hcomb.congr fun x => by
    simp only [WordConfirmNoOracleForger.toWordCDH, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure]
    exact (PMF.bind_pure_comp _ _).symm

/-- **Concrete finite-control no-oracle confirmation unforgeability bound under
`WithinWordCDHControl`**: unconditional two-stage reduction lifting `WithinWordCDHControl` bounds
`εCDH` via `confirmForgeToCDHControlProfile`. -/
theorem succWithin_undeniableConfirmForgeNoOracleGame_of_cdhControlWithin
    {setup : ℕ → PMF F.Desc} {εCDH : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
      (PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily) εCDH) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (fun A n => F.undeniableConfirmForgeNoOracleGame setup A n)
        F.WithinWordConfirmNoOracleForgerControl
        (fun n B =>
          εCDH n (confirmForgeToCDHControlProfile kGlue sGlue c d B.1) +
            (∑' d', setup n d' * (F.order d' : ℝ≥0∞)⁻¹).toNNReal + 4 / 2 ^ n) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ := F.exists_withinWordCDHControl_toWordCDH
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => ?_⟩
  exact (F.succProbability_undeniableConfirmForgeNoOracleGame_le setup A n).trans
    (add_le_add (add_le_add (hCDH n _ A.toWordCDH (hmap n B A hA)) le_rfl) le_rfl)

private theorem sum_pure_inv_order (d : F.Desc) :
    (∑' d' : F.Desc, (PMF.pure d) d' * (F.order d' : ℝ≥0∞)⁻¹).toNNReal =
      (F.order d : ℝ≥0)⁻¹ := by
  rw [tsum_eq_single d fun d' hd' => by simp [PMF.pure_apply, hd'],
    PMF.pure_apply_self, one_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- Deterministic-setup specialization along `fun n => PMF.pure (d n)`:
the expected inverse group order simplifies to `(F.order (d n) : ℝ≥0)⁻¹`. -/
theorem succWithin_undeniableConfirmForgeNoOracleGame_pure_of_cdhControlWithin
    {d : ℕ → F.Desc} {εCDH : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame fun n => PMF.pure (d n))
      (PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily) εCDH) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.SuccWithin
        (fun A n => F.undeniableConfirmForgeNoOracleGame (fun m => PMF.pure (d m)) A n)
        F.WithinWordConfirmNoOracleForgerControl
        (fun n B =>
          εCDH n (confirmForgeToCDHControlProfile kGlue sGlue c dGlue B.1) +
            (F.order (d n) : ℝ≥0)⁻¹ + 4 / 2 ^ n) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hsucc⟩ :=
    F.succWithin_undeniableConfirmForgeNoOracleGame_of_cdhControlWithin hCDH
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun n B A hA => ?_⟩
  simpa only [F.sum_pure_inv_order (d n)] using hsucc n B A hA

/-- Non-trivial `< 1` regime for deterministic-setup no-oracle confirmation unforgeability: when
`4 ≤ n`, `3 ≤ F.order d`, and `ε ≤ 1 / 4`, the concrete bound is at most `5 / 6 < 1`. -/
theorem confirmForge_bound_lt_one {n : ℕ} (hn : 4 ≤ n) {d : F.Desc} (hq : 3 ≤ F.order d)
    {ε : ℝ≥0} (hε : ε ≤ 1 / 4) :
    ε + (F.order d : ℝ≥0)⁻¹ + 4 / 2 ^ n ≤ 5 / 6 ∧ (5 / 6 : ℝ≥0) < 1 := by
  have hinv : (F.order d : ℝ≥0)⁻¹ ≤ 1 / 3 := by
    rw [one_div]
    exact inv_anti₀ (by positivity) (by exact_mod_cast hq)
  have h4 : (4 : ℝ≥0) / 2 ^ n ≤ 1 / 4 := by
    have hpow : (16 : ℝ≥0) ≤ 2 ^ n := by
      exact_mod_cast (by norm_num : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by norm_num) hn)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (4 : ℝ≥0) * 4 = 16 := by norm_num
    simpa [this] using hpow
  have h56 : (1 / 4 : ℝ≥0) + 1 / 3 + 1 / 4 = 5 / 6 := by ext; norm_num
  have h56_lt : (5 / 6 : ℝ≥0) < 1 := by exact_mod_cast (by norm_num : (5 / 6 : ℝ) < 1)
  exact ⟨(add_le_add (add_le_add hε hinv) h4).trans_eq h56, h56_lt⟩

/-- Recover asymptotic no-oracle, random-message confirmation unforgeability from finite-control
`WithinWordCDHControl` bounds negligible along every polynomially bounded step profile. -/
theorem cdh_undeniableConfirmForge_randMsg_noOracle_of_controlWithin
    {setup : ℕ → PMF F.Desc} {εCDH : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
      (PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily) εCDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εCDH n B)
    (A : WordConfirmNoOracleForger F) (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (F.undeniableConfirmForgeNoOracleGame setup A n) :=
  @CDH.undeniableConfirmForge_randMsg_noOracle F setup
    (PrimeOrderGroupFamily.cdh_of_wordControlWithin hCDH hneg) A hA

/-- Two-stage zero-signature confirmation forger: stage 1 outputs `sigWord = encode d 0` and
saves it in `stateWord`, and stage 2 replays `stateWord` as its confirmation response. -/
@[expose] noncomputable def undeniableZeroConfirmForger : WordConfirmNoOracleForger F where
  forge _ inst :=
    let zeroWord := F.encode inst.groupParameters 0
    pure ⟨zeroWord, zeroWord⟩
  respond _ inp := pure inp.stateWord

/-- `F.undeniableZeroConfirmForger` is uniform strict PPT (hence realizes
`WithinWordConfirmNoOracleForgerControl` for a fixed polynomially bounded profile pair). -/
theorem isPPT_undeniableZeroConfirmForger : F.undeniableZeroConfirmForger.IsPPT := by
  refine ⟨?_, ?_⟩
  · have hd : ComputableInPolyTime (fun x : ℕ × WordCDHInstance F => x.2.groupParameters)
        (encProd encUnary F.encWordCDHInstance) F.encDesc := by fun_prop
    have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd
    have hcomp : ComputableInPolyTime
        (fun x : ℕ × WordCDHInstance F =>
          let zeroWord := F.encode x.2.groupParameters 0
          (⟨zeroWord, zeroWord⟩ : WordForgeOutput))
        (encProd encUnary F.encWordCDHInstance) encWordForgeOutput := by fun_prop
    exact hcomp.isPPTOn
  · have hcomp : ComputableInPolyTime (fun x : ℕ × WordConfirmRespondInput => x.2.stateWord)
        (encProd encUnary encWordConfirmRespondInput) encBits := by fun_prop
    exact hcomp.isPPTOn

/-- Existential finite-control admissibility witness for `F.undeniableZeroConfirmForger`. -/
theorem exists_withinWordConfirmNoOracleForgerControl_undeniableZeroConfirmForger :
    ∃ B : ControlProfile × ControlProfile,
      PolynomiallyBounded B.1.profile ∧ PolynomiallyBounded B.2.profile ∧
        ∀ n, F.WithinWordConfirmNoOracleForgerControl n B F.undeniableZeroConfirmForger :=
  F.exists_withinWordConfirmNoOracleForgerControl_of_isPPT F.isPPT_undeniableZeroConfirmForger

/-- Zero-forgery confirmation lower bound on `d`: `undeniableZeroConfirmForger`
wins `undeniableConfirmForgeNoOracleGame` with probability at least `(2 * q - 1) / q ^ 2`. -/
theorem le_succProbability_undeniableConfirmForgeNoOracle_zero (n : ℕ) (d : F.Desc) :
    ((2 * F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 ≤
      Game.succProbability
        (F.undeniableConfirmForgeNoOracleGame (fun _ => PMF.pure d)
          F.undeniableZeroConfirmForger n) := by
  have heq :
      F.undeniableConfirmForgeNoOracleGame (fun _ => PMF.pure d)
          F.undeniableZeroConfirmForger n =
        (ProbComp.eval (F.sampleExp n d)).bind fun α =>
          (ProbComp.eval (F.sampleExp n d)).bind fun b =>
            PMF.pure (decide ((α : ZMod (F.order d)) = 0 ∨ (b : ZMod (F.order d)) = 0)) := by
    have hcheck (α a b : ZMod (F.order d)) :
        F.undeniableConfirmCheck ⟨d, F.encode d (α • F.generator d), F.encode d 0,
            F.encScalar d a, F.encScalar d b, F.encode d 0⟩ =
          decide (α = 0 ∨ b = 0) := by
      have h0 : (0 : F.Carrier d) = (0 : ZMod (F.order d)) • F.generator d := (zero_smul _ _).symm
      rw [undeniableConfirmCheck_encode, Protocols.UndeniableSig.challenge, smul_zero, zero_add,
        smul_smul, decide_eq_decide, h0, (F.smul_generator_injective d).eq_iff, eq_comm,
        mul_eq_zero, or_comm]
    simp only [undeniableConfirmForgeNoOracleGame, Game.withSetup, undeniableZeroConfirmForger,
      PrimeOrderGroupFamily.eval_schnorrSigKeyGen, F.eval_undeniableSampleElem,
      F.eval_undeniableConfirmChallenge, pmf_norm, hcheck, PMF.bind_const]
  rw [heq]
  exact F.le_succProbability_pair_zero_or_zero n d

/-- Tightness refutation for no-oracle confirmation unforgeability:
any bound strictly below `(2 * F.order (d n₀) - 1) / (F.order (d n₀)) ^ 2` fails against
`undeniableZeroConfirmForger`. -/
theorem not_succWithin_undeniableConfirmForgeNoOracle_lt (d : ℕ → F.Desc) {n₀ : ℕ}
    {B₀ : ControlProfile × ControlProfile}
    {ε : ℕ → ControlProfile × ControlProfile → ℝ≥0}
    (hw : F.WithinWordConfirmNoOracleForgerControl n₀ B₀ F.undeniableZeroConfirmForger)
    (hlt : ε n₀ B₀ < ((2 * F.order (d n₀) - 1 : ℕ) : ℝ≥0) / (F.order (d n₀) : ℝ≥0) ^ 2) :
    ¬ Game.SuccWithin
        (fun A n => F.undeniableConfirmForgeNoOracleGame (fun m => PMF.pure (d m)) A n)
        F.WithinWordConfirmNoOracleForgerControl ε :=
  Game.SuccWithin.not_of_lt n₀ B₀ F.undeniableZeroConfirmForger hw
    (hlt.trans_le (F.le_succProbability_undeniableConfirmForgeNoOracle_zero n₀ (d n₀)))

end ConcreteUnforgeability

/-! ### Concrete no-oracle, single-key batch invisibility under `WithinDDHControl` -/

section ConcreteBatchInvisibility

/-- Finite-control admissibility predicate for `WordBatchInvisNoOracleDistinguisher` on
`F.encWordBatchInvisNoOracleInput`. -/
abbrev WithinBatchInvisNoOracleControl (n : ℕ) (B : ControlProfile)
    (D : WordBatchInvisNoOracleDistinguisher F) : Prop :=
  WithinControlProfile F.encWordBatchInvisNoOracleInput encBool n B D

/-- Every uniform strict PPT `WordBatchInvisNoOracleDistinguisher` admits a fixed polynomially
bounded `ControlProfile` across all security parameters `n`. -/
theorem exists_withinBatchInvisNoOracleControl_of_isPPT
    {D : WordBatchInvisNoOracleDistinguisher F} (hD : D.IsPPT) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, F.WithinBatchInvisNoOracleControl n B D :=
  exists_withinControlProfile_of_isPPTOn hD

/-- **Genuine finite-control two-stage reduction lift for single-key batch invisibility**:
when `count` is computable in polynomial time (in unary), fixed reduction overheads
`(kGlue, sGlue, c, d)` independent of `D` and `n` lift any `WithinBatchInvisNoOracleControl`
distinguisher `D` to `WithinDDHControl F.toPrimeOrderGroupFamily` on
`singleSecretMultiDDHToDDHDistinguisher count D.toSingleSecretMultiDDH` via
`samplePrepareControlProfile`. -/
theorem exists_withinControlProfile_batchInvisToDDH {count : ℕ → ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (D : WordBatchInvisNoOracleDistinguisher F),
        F.WithinBatchInvisNoOracleControl n B D →
        F.toPrimeOrderGroupFamily.WithinDDHControl n (samplePrepareControlProfile kGlue sGlue c d B)
          (F.toPrimeOrderGroupFamily.singleSecretMultiDDHToDDHDistinguisher count
            D.toSingleSecretMultiDDH) := by
  let G := F.toPrimeOrderGroupFamily
  have hpair_ppt : IsPPTOn G.encDDHInput (encProd encBits encBits) fun x =>
      (fun p => (G.encode x.groupParameters p.1, G.encode x.groupParameters p.2)) <$>
        G.ddhFixedURerandomizeComp x.secParam x.groupParameters
          x.leftPublic x.rightPublic x.candidateShared :=
    G.isPPTOn_encode_ddhFixedURerandomizeComp
      (G.encDDHInput_secParam_polyTime .id') (G.encDDHInput_groupParameters_polyTime .id')
      (G.encDDHInput_leftPublic_polyTime .id') (G.encDDHInput_rightPublic_polyTime .id')
      (G.encDDHInput_candidateShared_polyTime .id')
  let samp : G.DDHInput → ProbComp (List (List Bool × List Bool)) := fun x =>
    OracleComp.replicate (count x.secParam)
      ((fun p => (G.encode x.groupParameters p.1, G.encode x.groupParameters p.2)) <$>
        G.ddhFixedURerandomizeComp x.secParam x.groupParameters
          x.leftPublic x.rightPublic x.candidateShared)
  have hsamp : IsPPTOn G.encDDHInput (encList (encProd encBits encBits)) samp :=
    hpair_ppt.replicate (hcount.comp (G.encDDHInput_secParam_polyTime .id'))
  let prep : G.DDHInput × List (List Bool × List Bool) → WordBatchInvisNoOracleInput F :=
    fun z => ⟨z.1.secParam, z.1.groupParameters, G.encode z.1.groupParameters z.1.leftPublic, z.2⟩
  have hprep : ComputableInPolyTime prep
      (encProd G.encDDHInput (encList (encProd encBits encBits)))
      F.encWordBatchInvisNoOracleInput := by
    have _ := G.encDDHInput_secParam_polyTime (by fun_prop :
      ComputableInPolyTime Prod.fst (encProd G.encDDHInput (encList (encProd encBits encBits)))
        G.encDDHInput)
    have _ := G.encDDHInput_groupParameters_polyTime (by fun_prop :
      ComputableInPolyTime Prod.fst (encProd G.encDDHInput (encList (encProd encBits encBits)))
        G.encDDHInput)
    have _ := G.encDDHInput_leftPublic_polyTime (by fun_prop :
      ComputableInPolyTime Prod.fst (encProd G.encDDHInput (encList (encProd encBits encBits)))
        G.encDDHInput)
    exact F.encWordBatchInvisNoOracleInput_mk_polyTime
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ :=
    exists_withinControlProfile_samplePrepare hsamp hprep
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B D hD => ?_⟩
  refine (hwrap n B D hD).congr fun x => ?_
  simp only [samp, prep, PrimeOrderGroupFamily.singleSecretMultiDDHToDDHDistinguisher,
    WordBatchInvisNoOracleDistinguisher.toSingleSecretMultiDDH, OracleComp.replicate_map,
    ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
  rfl

/-- **Concrete finite-control single-key, no-oracle, random-message batch invisibility under
`WithinDDHControl`**: whenever `count` is polynomial time in unary, fixed reduction overheads
`(kGlue, sGlue, c, dGlue)` independent of `D` and `n` lift `εDDH` via
`samplePrepareControlProfile`, with explicit inverse-order and `(2 + 7 * count n) / 2 ^ n` error. -/
theorem indistinguishableWithin_undeniableBatchInvisSingleKeyNoOracle
    {setup : ℕ → PMF F.Desc} {count : ℕ → ℕ} {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame setup)
      (F.toPrimeOrderGroupFamily.ddhRandomGame setup)
      (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) εDDH)
    (hcount : ComputableInPolyTime count encUnary encUnary) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (F.undeniableBatchInvisSingleKeyNoOracleRealGame setup count)
        (F.undeniableBatchInvisSingleKeyNoOracleRandGame setup count)
        F.WithinBatchInvisNoOracleControl
        fun n B =>
          εDDH n (samplePrepareControlProfile kGlue sGlue c dGlue B) +
            (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
            (2 + 7 * count n : ℝ≥0) / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hmap⟩ :=
    F.exists_withinControlProfile_batchInvisToDDH hcount
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun n B D hD => ?_⟩
  exact (F.advantage_undeniableBatchInvisSingleKeyNoOracle_le_ddh setup count D n).trans
    (add_le_add (add_le_add (hDDH n _ _ (hmap n B D hD)) le_rfl) le_rfl)

/-- Deterministic-setup specialization of
`indistinguishableWithin_undeniableBatchInvisSingleKeyNoOracle`: along `fun n => PMF.pure (d n)`,
the expected inverse group order simplifies to `(F.order (d n) : ℝ≥0)⁻¹`. -/
theorem indistinguishableWithin_undeniableBatchInvisSingleKeyNoOracle_pure
    {d : ℕ → F.Desc} {count : ℕ → ℕ} {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => PMF.pure (d n))
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => PMF.pure (d n))
      (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) εDDH)
    (hcount : ComputableInPolyTime count encUnary encUnary) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (F.undeniableBatchInvisSingleKeyNoOracleRealGame (fun n => PMF.pure (d n)) count)
        (F.undeniableBatchInvisSingleKeyNoOracleRandGame (fun n => PMF.pure (d n)) count)
        F.WithinBatchInvisNoOracleControl
        fun n B =>
          εDDH n (samplePrepareControlProfile kGlue sGlue c dGlue B) +
            (F.order (d n) : ℝ≥0)⁻¹ + (2 + 7 * count n : ℝ≥0) / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hind⟩ :=
    F.indistinguishableWithin_undeniableBatchInvisSingleKeyNoOracle hDDH hcount
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun n B D hD => ?_⟩
  simpa only [F.sum_pure_inv_order (d n)] using hind n B D hD

/-- Non-trivial `< 1` regime for deterministic-setup batch invisibility: when `3 ≤ F.order d`,
`ε ≤ 1 / 4`, and `4 * (2 + 7 * c) ≤ 2 ^ n`, the concrete error bound is at most `5 / 6 < 1`. -/
theorem batchInvis_bound_lt_one {n : ℕ} {d : F.Desc} (hq : 3 ≤ F.order d) {c : ℕ}
    (hpow : 4 * (2 + 7 * c) ≤ 2 ^ n) {ε : ℝ≥0} (hε : ε ≤ 1 / 4) :
    ε + (F.order d : ℝ≥0)⁻¹ + (2 + 7 * c : ℝ≥0) / 2 ^ n ≤ 5 / 6 ∧ (5 / 6 : ℝ≥0) < 1 := by
  have hinv : (F.order d : ℝ≥0)⁻¹ ≤ 1 / 3 := by
    rw [one_div]
    exact inv_anti₀ (by positivity) (by exact_mod_cast hq)
  have herr : (2 + 7 * (c : ℝ≥0)) / 2 ^ n ≤ 1 / 4 := by
    have hpow' : (4 * (2 + 7 * c) : ℝ≥0) ≤ 2 ^ n := by exact_mod_cast hpow
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simpa [mul_comm] using show (2 + 7 * (c : ℝ≥0)) * 4 ≤ 1 * 2 ^ n by
      rw [one_mul, mul_comm]
      exact hpow'
  have h56 : (1 / 4 : ℝ≥0) + 1 / 3 + 1 / 4 = 5 / 6 := by ext; norm_num
  have h56_lt : (5 / 6 : ℝ≥0) < 1 := by exact_mod_cast (by norm_num : (5 / 6 : ℝ) < 1)
  exact ⟨(add_le_add (add_le_add hε hinv) herr).trans_eq h56, h56_lt⟩

/-- Recover asymptotic single-key, no-oracle, random-message batch invisibility from finite-control
`WithinDDHControl` bounds negligible along every polynomially bounded `ControlProfile`. -/
theorem ddh_undeniableBatchInvis_singleKey_randMsg_noOracle_of_controlWithin
    {setup : ℕ → PMF F.Desc} {count : ℕ → ℕ} {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame setup)
      (F.toPrimeOrderGroupFamily.ddhRandomGame setup)
      (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) εDDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εDDH n B)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (D : WordBatchInvisNoOracleDistinguisher F) (hD : D.IsPPT) :
    Negligible fun n =>
      Game.advantage (F.undeniableBatchInvisSingleKeyNoOracleRealGame setup count D n)
        (F.undeniableBatchInvisSingleKeyNoOracleRandGame setup count D n) :=
  DDH.undeniableBatchInvis_singleKey_randMsg_noOracle F
    (PrimeOrderGroupFamily.ddh_of_controlWithin
      (F := F.toPrimeOrderGroupFamily) hDDH hneg) hcount D hD

end ConcreteBatchInvisibility

/-! ### Sharp `0` vs `1` batch-count boundary and zero-pair order barrier -/

section BatchInvisRefutations

/-- Sharp `count n = 0` boundary: when no `(m, z)` pairs are sampled, real and random batch
invisibility games coincide and every (even unbounded) distinguisher has advantage `0`. -/
theorem advantage_undeniableBatchInvisSingleKeyNoOracle_count_zero (setup : ℕ → PMF F.Desc)
    {count : ℕ → ℕ} {n : ℕ} (hc : count n = 0)
    (D : WordBatchInvisNoOracleDistinguisher F) :
    Game.advantage (F.undeniableBatchInvisSingleKeyNoOracleRealGame setup count D n)
      (F.undeniableBatchInvisSingleKeyNoOracleRandGame setup count D n) = 0 := by
  have heq :
      F.undeniableBatchInvisSingleKeyNoOracleRealGame setup count D n =
        F.undeniableBatchInvisSingleKeyNoOracleRandGame setup count D n := by
    simp [undeniableBatchInvisSingleKeyNoOracleRealGame,
      undeniableBatchInvisSingleKeyNoOracleRandGame, hc]
  simp [heq]

/-- Input-reading uniform strict-PPT batch distinguisher that inspects the first pair `(mW, zW)`
(if present) and tests `mW = encode d 0 ∧ zW = encode d 0`: occurs with probability `≈ q⁻¹` in
the real game (since `x • 0 = 0`) and `≈ q⁻²` in the random game. -/
@[expose] noncomputable def undeniableBatchZeroPairDistinguisher :
    WordBatchInvisNoOracleDistinguisher F := fun input =>
  let zW0 := F.encode input.groupParameters 0
  pure (decide (input.pairs.head? = some (zW0, zW0)))

/-- `F.undeniableBatchZeroPairDistinguisher` is uniform strict PPT. -/
theorem isPPT_undeniableBatchZeroPairDistinguisher :
    F.undeniableBatchZeroPairDistinguisher.IsPPT := by
  unfold undeniableBatchZeroPairDistinguisher
  have hlhs : ComputableInPolyTime
      (fun x : WordBatchInvisNoOracleInput F => x.pairs.head?)
      F.encWordBatchInvisNoOracleInput (encSilentOption (encProd encBits encBits)) :=
    (ComputableInPolyTime.head? (encProd encBits encBits)).comp (by realize_ppt)
  have hrhs : ComputableInPolyTime
      (fun x : WordBatchInvisNoOracleInput F =>
        some (F.encode x.groupParameters 0, F.encode x.groupParameters 0))
      F.encWordBatchInvisNoOracleInput (encSilentOption (encProd encBits encBits)) := by
    have hd : ComputableInPolyTime (fun x : WordBatchInvisNoOracleInput F => x.groupParameters)
        F.encWordBatchInvisNoOracleInput F.encDesc := by realize_ppt
    have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd
    realize_ppt
  exact (hlhs.decide_eq' hrhs).isPPTOn

/-- Existential finite-control admissibility witness for
`F.undeniableBatchZeroPairDistinguisher`. -/
theorem exists_withinBatchInvisNoOracleControl_zeroPair :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, F.WithinBatchInvisNoOracleControl n B F.undeniableBatchZeroPairDistinguisher :=
  F.exists_withinBatchInvisNoOracleControl_of_isPPT F.isPPT_undeniableBatchZeroPairDistinguisher

private theorem eval_batchZeroPair_real (n : ℕ) (d : F.Desc) {count : ℕ → ℕ} (hc : 1 ≤ count n) :
    F.undeniableBatchInvisSingleKeyNoOracleRealGame (fun _ => PMF.pure d) count
        F.undeniableBatchZeroPairDistinguisher n =
      ((ProbComp.eval (F.sampleExp n d)).map
        (Nat.cast : ℕ → ZMod (F.order d))).map fun y : ZMod (F.order d) => decide (y = 0) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : count n ≠ 0)
  have htest (α y : ZMod (F.order d)) :
      decide (((F.encode d (y • F.generator d), (F.undeniableSignWord d (F.encScalar d α)
          (F.encode d (y • F.generator d))).getD []) = (F.encode d 0, F.encode d 0))) =
        decide (y = 0) := by
    rw [undeniableSignWord_encode, Option.getD_some, sign, smul_smul, decide_eq_decide,
      Prod.mk.injEq, ← zero_smul (ZMod (F.order d)) (F.generator d)]
    simp only [(F.encode_injective d).eq_iff, (F.smul_generator_injective d).eq_iff, mul_eq_zero]
    exact ⟨And.left, fun hy => ⟨hy, Or.inr hy⟩⟩
  simp only [undeniableBatchInvisSingleKeyNoOracleRealGame, Game.withSetup,
    PrimeOrderGroupFamily.eval_schnorrSigKeyGen, F.eval_undeniableSampleElem,
    undeniableBatchZeroPairDistinguisher, hm, OracleComp.replicate_succ, List.map_cons,
    List.head?_cons, Option.some.injEq, pmf_norm, htest, PMF.bind_const, PMF.map_comp]
  rfl

private theorem eval_batchZeroPair_rand (n : ℕ) (d : F.Desc) {count : ℕ → ℕ} (hc : 1 ≤ count n) :
    F.undeniableBatchInvisSingleKeyNoOracleRandGame (fun _ => PMF.pure d) count
        F.undeniableBatchZeroPairDistinguisher n =
      (ProbComp.eval (F.sampleExp n d)).bind fun y =>
        (ProbComp.eval (F.sampleExp n d)).bind fun w =>
          PMF.pure (decide ((y : ZMod (F.order d)) = 0 ∧ (w : ZMod (F.order d)) = 0)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : count n ≠ 0)
  have htest (y w : ZMod (F.order d)) :
      decide (((F.encode d (y • F.generator d), F.encode d (w • F.generator d)) =
          (F.encode d 0, F.encode d 0))) =
        decide (y = 0 ∧ w = 0) := by
    have h0 : (0 : F.Carrier d) = (0 : ZMod (F.order d)) • F.generator d := (zero_smul _ _).symm
    rw [decide_eq_decide, Prod.mk.injEq, h0, (F.encode_injective d).eq_iff,
      (F.encode_injective d).eq_iff, (F.smul_generator_injective d).eq_iff,
      (F.smul_generator_injective d).eq_iff]
  simp only [undeniableBatchInvisSingleKeyNoOracleRandGame, Game.withSetup,
    PrimeOrderGroupFamily.eval_schnorrSigKeyGen, F.eval_undeniableSampleElem,
    undeniableBatchZeroPairDistinguisher, hm, OracleComp.replicate_succ,
    List.head?_cons, Option.some.injEq, pmf_norm, htest, PMF.bind_const]

/-- Lower bound on any prime-order group `d` for `undeniableBatchZeroPairDistinguisher` when
`1 ≤ count n`: advantage plus `1 / 2 ^ n` is at least `(F.order d - 1) / (F.order d) ^ 2` (`1 / 4`
for `order = 2`, witnessing the `1 / q` order barrier). -/
theorem advantage_undeniableBatchInvisSingleKeyNoOracle_zeroPair_ge (n : ℕ) (d : F.Desc)
    {count : ℕ → ℕ} (hc : 1 ≤ count n) :
    ((F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 ≤
      Game.advantage
          (F.undeniableBatchInvisSingleKeyNoOracleRealGame (fun _ => PMF.pure d) count
            F.undeniableBatchZeroPairDistinguisher n)
          (F.undeniableBatchInvisSingleKeyNoOracleRandGame (fun _ => PMF.pure d) count
            F.undeniableBatchZeroPairDistinguisher n) +
        1 / 2 ^ n := by
  let q := F.order d
  let μ : PMF (ZMod q) := (ProbComp.eval (F.sampleExp n d)).map Nat.cast
  let p : ℝ≥0 := (μ 0).toNNReal
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
  have hq1 : 1 ≤ q := (F.prime_order d).one_le
  have hμp : μ 0 = (p : ℝ≥0∞) := (ENNReal.coe_toNNReal (PMF.apply_ne_top μ 0)).symm
  have hp_le : p ≤ 1 := ENNReal.coe_le_coe.mp (hμp ▸ PMF.coe_le_one μ 0)
  have hp_diff : (|(p : ℝ) - (q : ℝ)⁻¹|) ≤ (1 : ℝ) / 2 ^ n := by
    have hadv := NNReal.coe_le_coe.mpr (F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d
      (fun a : ZMod q => PMF.pure (decide (a = 0))))
    have hreal : Game.succProbability ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
        PMF.pure (decide ((a : ZMod q) = 0))) = p := by
      rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal,
        show ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
            PMF.pure (decide ((a : ZMod q) = 0))) = μ.bind fun a : ZMod q =>
            PMF.pure (decide (a = 0)) by simp only [μ, PMF.bind_map, Function.comp_def],
        PMF.bind_apply, tsum_eq_single (0 : ZMod q) fun a ha => by simp [PMF.pure_apply, ha]]
      simp [PMF.pure_apply, hμp]
    have hunif : Game.succProbability ((PMF.uniformOfFintype (ZMod q)).bind fun a : ZMod q =>
        PMF.pure (decide (a = 0))) = (q : ℝ≥0)⁻¹ := by
      rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal, PMF.bind_apply,
        tsum_eq_single (0 : ZMod q) fun a ha => by simp [PMF.pure_apply, ha]]
      simp [PMF.uniformOfFintype_apply, ZMod.card, ENNReal.coe_inv hq0]
    rw [Game.coe_advantage, hreal, hunif] at hadv
    simpa using hadv
  have hreal_succ : Game.succProbability (F.undeniableBatchInvisSingleKeyNoOracleRealGame
      (fun _ => PMF.pure d) count F.undeniableBatchZeroPairDistinguisher n) = p := by
    rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal, F.eval_batchZeroPair_real n d hc,
      PMF.map_apply, tsum_eq_single (0 : ZMod q) fun a ha => by simp [eq_comm, ha]]
    simp [μ, hμp]
  have hrand_succ : Game.succProbability (F.undeniableBatchInvisSingleKeyNoOracleRandGame
      (fun _ => PMF.pure d) count F.undeniableBatchZeroPairDistinguisher n) = p * p := by
    rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal, F.eval_batchZeroPair_rand n d hc,
      show ((ProbComp.eval (F.sampleExp n d)).bind fun y => (ProbComp.eval (F.sampleExp n d)).bind
          fun w => PMF.pure (decide ((y : ZMod q) = 0 ∧ (w : ZMod q) = 0))) =
          μ.bind fun y : ZMod q => μ.bind fun w : ZMod q => PMF.pure (decide (y = 0 ∧ w = 0)) by
        simp only [μ, PMF.bind_map, Function.comp_def],
      PMF.bind_apply, tsum_eq_single (0 : ZMod q) fun y hy => by simp [PMF.pure_apply, hy],
      PMF.bind_apply, tsum_eq_single (0 : ZMod q) fun w hw => by simp [PMF.pure_apply, hw]]
    simp [PMF.pure_apply, hμp]
  rw [← NNReal.coe_le_coe, NNReal.coe_add, Game.coe_advantage, hreal_succ, hrand_succ,
    NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_natCast,
    Nat.cast_sub hq1, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat]
  push_cast
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
  have hqinv0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
  have hqinv1 : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hq1)
  have hp0 : 0 ≤ (p : ℝ) := NNReal.coe_nonneg p
  have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp_le
  have h1sum : |1 - ((p : ℝ) + (q : ℝ)⁻¹)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbound : |(p : ℝ) - (p : ℝ) * (p : ℝ) - ((q : ℝ) - 1) / (q : ℝ) ^ 2| ≤ (1 : ℝ) / 2 ^ n := by
    rw [show (p : ℝ) - (p : ℝ) * (p : ℝ) - ((q : ℝ) - 1) / (q : ℝ) ^ 2 =
        ((p : ℝ) - (q : ℝ)⁻¹) * (1 - ((p : ℝ) + (q : ℝ)⁻¹)) by field_simp; ring, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h1sum).trans hp_diff
  linarith [(abs_le.mp hbound).1, le_abs_self ((p : ℝ) - (p : ℝ) * (p : ℝ))]

/-- Refutes any concrete batch-invisibility `WithinBatchInvisNoOracleControl` bound strictly below
`(q - 1) / q ^ 2 - 1 / 2 ^ n₀` on a deterministic group `d n₀` whenever `1 ≤ count n₀`. -/
theorem not_indistinguishableWithin_undeniableBatchInvisSingleKeyNoOracle_lt
    (d : ℕ → F.Desc) (count : ℕ → ℕ) {n₀ : ℕ} {B₀ : ControlProfile}
    {ε : ℕ → ControlProfile → ℝ≥0} (hc : 1 ≤ count n₀)
    (hw : F.WithinBatchInvisNoOracleControl n₀ B₀ F.undeniableBatchZeroPairDistinguisher)
    (hlt : ε n₀ B₀ + 1 / 2 ^ n₀ <
      ((F.order (d n₀) - 1 : ℕ) : ℝ≥0) / (F.order (d n₀) : ℝ≥0) ^ 2) :
    ¬ Game.IndistinguishableWithin
        (F.undeniableBatchInvisSingleKeyNoOracleRealGame (fun m => PMF.pure (d m)) count)
        (F.undeniableBatchInvisSingleKeyNoOracleRandGame (fun m => PMF.pure (d m)) count)
        F.WithinBatchInvisNoOracleControl ε := by
  have hge := F.advantage_undeniableBatchInvisSingleKeyNoOracle_zeroPair_ge n₀ (d n₀) hc
  have hlt' : ε n₀ B₀ <
      Game.advantage
        (F.undeniableBatchInvisSingleKeyNoOracleRealGame (fun m => PMF.pure (d m)) count
          F.undeniableBatchZeroPairDistinguisher n₀)
        (F.undeniableBatchInvisSingleKeyNoOracleRandGame (fun m => PMF.pure (d m)) count
          F.undeniableBatchZeroPairDistinguisher n₀) := by
    have := hlt.trans_le hge
    exact lt_of_add_lt_add_right this
  exact Game.IndistinguishableWithin.not_of_lt n₀ B₀ F.undeniableBatchZeroPairDistinguisher hw hlt'

/-- Constant-group non-invisibility refutation: on any fixed group `d₀` with `1 ≤ count n` for all
large `n`, `undeniableBatchZeroPairDistinguisher` prevents negligible batch invisibility. -/
theorem not_undeniableBatchInvis_const (d₀ : F.Desc) {count : ℕ → ℕ}
    (hc : ∀ᶠ n in Filter.atTop, 1 ≤ count n) :
    ¬ (∀ D : WordBatchInvisNoOracleDistinguisher F, D.IsPPT →
        Negligible fun n =>
          Game.advantage
            (F.undeniableBatchInvisSingleKeyNoOracleRealGame (fun _ => PMF.pure d₀) count D n)
            (F.undeniableBatchInvisSingleKeyNoOracleRandGame (fun _ => PMF.pure d₀)
              count D n)) := by
  intro hall
  have hneg := hall F.undeniableBatchZeroPairDistinguisher
    F.isPPT_undeniableBatchZeroPairDistinguisher
  have hqsub : 0 < F.order d₀ - 1 := Nat.sub_pos_of_lt (F.prime_order d₀).one_lt
  have hpos : (0 : ℝ≥0) < ((F.order d₀ - 1 : ℕ) : ℝ≥0) / (F.order d₀ : ℝ≥0) ^ 2 := by
    have hq2 := (F.prime_order d₀).two_le
    positivity
  have hgeom : Negligible fun n : ℕ => (1 : ℝ≥0) / 2 ^ n :=
    (negligible_geometric
      (show (1 / 2 : ℝ≥0) < 1 from by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1))).congr
      fun n => by simp [one_div]
  have h2pow : Filter.Tendsto (fun n : ℕ => (1 : ℝ≥0) / 2 ^ n) Filter.atTop (nhds 0) := by
    simpa using hgeom 0
  have hlim : Filter.Tendsto (fun n =>
      ((F.order d₀ - 1 : ℕ) : ℝ≥0) / (F.order d₀ : ℝ≥0) ^ 2 - 1 / (2 : ℝ≥0) ^ n)
      Filter.atTop (nhds (((F.order d₀ - 1 : ℕ) : ℝ≥0) / (F.order d₀ : ℝ≥0) ^ 2)) := by
    simpa using tendsto_const_nhds.sub h2pow
  have hzero : Filter.Tendsto (fun n =>
      Game.advantage
        (F.undeniableBatchInvisSingleKeyNoOracleRealGame (fun _ => PMF.pure d₀) count
          F.undeniableBatchZeroPairDistinguisher n)
        (F.undeniableBatchInvisSingleKeyNoOracleRandGame
          (fun _ => PMF.pure d₀) count F.undeniableBatchZeroPairDistinguisher n))
      Filter.atTop (nhds 0) := by
    simpa using hneg 0
  have hev : ∀ᶠ n in Filter.atTop,
      ((F.order d₀ - 1 : ℕ) : ℝ≥0) / (F.order d₀ : ℝ≥0) ^ 2 - 1 / (2 : ℝ≥0) ^ n ≤
        Game.advantage
          (F.undeniableBatchInvisSingleKeyNoOracleRealGame (fun _ => PMF.pure d₀) count
            F.undeniableBatchZeroPairDistinguisher n)
          (F.undeniableBatchInvisSingleKeyNoOracleRandGame (fun _ => PMF.pure d₀) count
            F.undeniableBatchZeroPairDistinguisher n) := by
    filter_upwards [hc] with n hn
    exact tsub_le_iff_right.mpr
      (F.advantage_undeniableBatchInvisSingleKeyNoOracle_zeroPair_ge n d₀ hn)
  have hcontra := le_of_tendsto_of_tendsto hlim hzero hev
  exact hpos.not_ge hcontra

end BatchInvisRefutations

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
