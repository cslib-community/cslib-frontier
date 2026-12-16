/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation
public import CslibFrontier.Crypto.Protocols.ThresholdPRF.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete bounds and sharpness for word-level threshold DDH-PRF

This module supplies the concrete ROM `(t, q, ε)` security bound, finite-control `WithinDDHControl`
reduction transfers, nontrivial `< 1` parameter regime, and explicit counterexample / sharpness
witnesses on top of `CslibFrontier.Crypto.Protocols.ThresholdPRF.Security`:

* `thresholdPRFWordError`: explicit concrete advantage bound adding the DDH advantage `εDDH`,
  expected inverse group order `invOrder` (discharged by `2 * εDDH₀` under finite-control DDH),
  exponent-sampling slack `2 / 2 ^ n`, and ROM rerandomization slack `4 * q / 2 ^ (n + mLen)`,
  with monotonicity (`thresholdPRFWordError_mono`) and an explicit `< 1` regime
  (`thresholdPRFWordError_lt_one`).
* `advantage_thresholdPRFWord_le_of_queryBounded_ddhControlWithin` and
  `advantage_thresholdPRFWord_le_of_ddhControlWithin`: uniform finite-control `WithinDDHControl`
  transfers eliminating the setup-dependent inverse-order term via `2 * εDDH n B₀` for fixed
  polynomially bounded `ControlProfile`s `B, B₀`.
* `thresholdPRFOverThresholdDistinguisher`: `2`-query uniform strict oracle-PPT adversary breaking
  indistinguishability (`≥ 1 - expectedInvOrder ≥ 1 / 2`) whenever
  `threshold d < (corrupt d).length`.
* `thresholdPRFZeroHashDistinguisher`: `2`-query uniform strict oracle-PPT adversary against valid
  `(parties, threshold, corrupt)` attaining exact advantage `(q₀ - 1) / q₀ ^ 2` on any fixed group
  `d₀` of prime order `q₀`, refuting `Game.Indistinguishable` on unscaled fixed-group setups and
  witnessing the necessity of the `(order d)⁻¹` term.
-/

public section

namespace Cslib.Crypto.Protocols.ThresholdPRF

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Concrete error surface and nontrivial `< 1` regime -/

/-- Explicit concrete security error of the word-level ROM threshold DDH-PRF game
(`thresholdPRFWordRealGame` vs `thresholdPRFWordIdealGame`), accumulating the DDH distinguishing
error `εDDH`, the expected inverse group order `invOrder` (bounded by `2 * εDDH₀` under
finite-control DDH), the statistical exponent-sampling slack `2 / 2 ^ n`, and the ROM
query-rerandomization slack `4 * q / 2 ^ (n + mLen)` for at most `q` oracle queries over group
descriptions of length at least `mLen`. -/
@[expose] noncomputable def thresholdPRFWordError (q mLen n : ℕ) (invOrder εDDH : ℝ≥0) : ℝ≥0 :=
  εDDH + invOrder + 2 / 2 ^ n + 4 * (q : ℝ≥0) / 2 ^ (n + mLen)

/-- Monotonicity of `thresholdPRFWordError`: non-decreasing in `(q, invOrder, εDDH)` and
non-increasing in `(mLen, n)`. -/
theorem thresholdPRFWordError_mono {q₁ q₂ m₁ m₂ n₁ n₂ : ℕ} {inv₁ inv₂ ε₁ ε₂ : ℝ≥0}
    (hq : q₁ ≤ q₂) (hm : m₂ ≤ m₁) (hn : n₂ ≤ n₁) (hinv : inv₁ ≤ inv₂) (hε : ε₁ ≤ ε₂) :
    thresholdPRFWordError q₁ m₁ n₁ inv₁ ε₁ ≤ thresholdPRFWordError q₂ m₂ n₂ inv₂ ε₂ := by
  unfold thresholdPRFWordError
  have hpow1 : (2 : ℝ≥0) ^ n₂ ≤ 2 ^ n₁ := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
  have hpow2 : (2 : ℝ≥0) ^ (n₂ + m₂) ≤ 2 ^ (n₁ + m₁) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add hn hm)
  have h1 : (2 : ℝ≥0) / 2 ^ n₁ ≤ 2 / 2 ^ n₂ :=
    div_le_div_of_nonneg_left zero_le (by positivity) hpow1
  have h2 : 4 * (q₁ : ℝ≥0) / 2 ^ (n₁ + m₁) ≤ 4 * (q₂ : ℝ≥0) / 2 ^ (n₂ + m₂) :=
    div_le_div₀ (by positivity) (by gcongr) (by positivity) hpow2
  exact add_le_add (add_le_add (add_le_add hε hinv) h1) h2

/-- Explicit nontrivial (`< 1`) parameter regime for `thresholdPRFWordError`: whenever the
statistical slack parameters satisfy `4 * 2 ^ mLen + 8 * q < 2 ^ (n + mLen)` and the computational
terms satisfy `invOrder + εDDH ≤ 1 / 2`, the total concrete error stays strictly below `1`. -/
theorem thresholdPRFWordError_lt_one {q mLen n : ℕ} {invOrder εDDH : ℝ≥0}
    (hstat : 4 * 2 ^ mLen + 8 * q < 2 ^ (n + mLen)) (hcomp : invOrder + εDDH ≤ 1 / 2) :
    thresholdPRFWordError q mLen n invOrder εDDH < 1 := by
  have hhalf : (2 : ℝ≥0) / 2 ^ n + 4 * (q : ℝ≥0) / 2 ^ (n + mLen) < 1 / 2 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    have hpow : (2 : ℝ) ^ (n + mLen) = 2 ^ n * 2 ^ mLen := by rw [pow_add]
    have hmpos : (0 : ℝ) < 2 ^ mLen := by positivity
    have hnmpos : (0 : ℝ) < 2 ^ (n + mLen) := by positivity
    rw [show (2 : ℝ) / 2 ^ n = 2 * 2 ^ mLen / 2 ^ (n + mLen) by
      rw [hpow, mul_div_mul_right _ _ hmpos.ne'], ← add_div, div_lt_div_iff₀ hnmpos (by norm_num)]
    exact_mod_cast (by omega : (2 * 2 ^ mLen + 4 * q) * 2 < 1 * 2 ^ (n + mLen))
  have hsum : thresholdPRFWordError q mLen n invOrder εDDH =
      (invOrder + εDDH) + (2 / 2 ^ n + 4 * (q : ℝ≥0) / 2 ^ (n + mLen)) := by
    unfold thresholdPRFWordError
    ring
  rw [hsum]
  calc
    (invOrder + εDDH) + (2 / 2 ^ n + 4 * (q : ℝ≥0) / 2 ^ (n + mLen)) < 1 / 2 + 1 / 2 :=
      add_lt_add_of_le_of_lt hcomp hhalf
    _ = 1 := by norm_num

/-! ### Finite-control `WithinDDHControl` concrete bounds -/

private noncomputable def ddhZeroWordDistinguisher (F : PrimeOrderGroupFamily) :
    F.DDHDistinguisher := fun _ d _ _ w =>
  return decide (F.encode d w = F.smul (d, 0, F.encode d (F.generator d)))

private theorem isPPT_ddhZeroWordDistinguisher (F : PrimeOrderGroupFamily) :
    (ddhZeroWordDistinguisher F).IsPPT := by
  have hd : ComputableInPolyTime (fun x : F.DDHInput => x.groupParameters)
      F.encDDHInput F.encDesc :=
    F.encDDHInput_groupParameters_polyTime .id'
  have hw : ComputableInPolyTime
      (fun x : F.DDHInput => F.encode x.groupParameters x.candidateShared)
      F.encDDHInput encBits :=
    F.encDDHInput_candidateShared_polyTime .id'
  have hzero : ComputableInPolyTime
      (fun x : F.DDHInput =>
        F.smul (x.groupParameters, 0, F.encode x.groupParameters (F.generator x.groupParameters)))
      F.encDDHInput encBits :=
    F.computableInPolyTime_smul_comp hd (.const 0) (F.computableInPolyTime_encode_generator hd)
  exact (hw.decide_eq' hzero).isPPTOn.congr fun _ => by
    simp only [ddhZeroWordDistinguisher, ProbComp.eval_pure]

private theorem ddhZeroWord_iff (F : PrimeOrderGroupFamily) (d : F.Desc) (w : F.Carrier d) :
    (F.encode d w = F.smul (d, 0, F.encode d (F.generator d))) ↔ w = 0 := by
  rw [F.smul_encode, Nat.cast_zero, zero_smul, (F.encode_injective d).eq_iff]

private theorem ddhZeroWordDistinguisher_random_eq (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) :
    ((F.ddhRandomTupleLaw d).bind fun (_, _, w) =>
      ProbComp.eval (ddhZeroWordDistinguisher F n d 0 0 w)) true = (F.order d : ℝ≥0∞)⁻¹ := by
  let q := F.order d
  have hzero : ∀ z : ZMod q, (z • F.generator d = 0) ↔ z = 0 := fun z => by
    rw [← zero_smul (ZMod q) (F.generator d), (F.smul_generator_injective d).eq_iff]
  simp only [PrimeOrderGroupFamily.ddhRandomTupleLaw, ddhZeroWordDistinguisher, ProbComp.eval_pure,
    PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind,
    PMF.bind_const, PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply, ZMod.card,
    ddhZeroWord_iff, eq_comm (a := true), decide_eq_true_eq, hzero, mul_ite, mul_one, mul_zero,
    tsum_ite_eq]

private theorem ddhZeroWordDistinguisher_real_ge (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) :
    (F.order d : ℝ≥0∞)⁻¹ +
        (F.order d - 1 : ℕ) * ((F.order d : ℝ≥0∞)⁻¹ * (F.order d : ℝ≥0∞)⁻¹) ≤
      ((F.ddhRealTupleLaw d).bind fun (_, _, w) =>
        ProbComp.eval (ddhZeroWordDistinguisher F n d 0 0 w)) true := by
  let q := F.order d
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
  simp only [PrimeOrderGroupFamily.ddhRealTupleLaw, ddhZeroWordDistinguisher, ProbComp.eval_pure,
    PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind,
    PMF.bind_apply, PMF.uniformOfFintype_apply, ZMod.card, ddhZeroWord_iff]
  have hrow (a : ZMod q) :
      (if a = 0 then (1 : ℝ≥0∞) else (q : ℝ≥0∞)⁻¹) ≤
        ∑' b : ZMod q, (q : ℝ≥0∞)⁻¹ *
          (PMF.pure (decide ((a * b) • F.generator d = 0))) true := by
    by_cases ha : a = 0
    · subst ha
      simp only [↓reduceIte, zero_mul, zero_smul, decide_true, PMF.pure_apply,
        mul_one, tsum_fintype, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      exact (ENNReal.mul_inv_cancel hq0 (ENNReal.natCast_ne_top q)).ge
    · simp only [ha, ↓reduceIte, tsum_fintype, PMF.pure_apply]
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (0 : ZMod q)))
      simp only [mul_zero, zero_smul, decide_true, ↓reduceIte, mul_one, le_refl]
  refine le_trans ?_ (tsum_le_tsum fun a : ZMod q =>
    mul_le_mul_of_nonneg_left (hrow a) zero_le)
  rw [tsum_fintype, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod q))]
  have h0 : (q : ℝ≥0∞)⁻¹ * (if (0 : ZMod q) = 0 then (1 : ℝ≥0∞) else (q : ℝ≥0∞)⁻¹) =
      (q : ℝ≥0∞)⁻¹ := by simp
  have hrest : ∑ x ∈ (Finset.univ : Finset (ZMod q)).erase 0, (q : ℝ≥0∞)⁻¹ *
        (if x = 0 then (1 : ℝ≥0∞) else (q : ℝ≥0∞)⁻¹) =
      (q - 1 : ℕ) * ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) := by
    have hcongr : ∑ x ∈ (Finset.univ : Finset (ZMod q)).erase 0, (q : ℝ≥0∞)⁻¹ *
          (if x = 0 then (1 : ℝ≥0∞) else (q : ℝ≥0∞)⁻¹) =
        ∑ _x ∈ (Finset.univ : Finset (ZMod q)).erase 0, (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹ :=
      Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod q)),
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
  dsimp only [q] at h0 hrest ⊢
  rw [h0, hrest]

private theorem expected_inv_order_le_two_mul_ddhControlWithin
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHControl εDDH) :
    ∃ B₀ : ControlTime.ControlProfile, PolynomiallyBounded B₀.profile ∧
      ∀ n, (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤ 2 * εDDH n B₀ := by
  obtain ⟨B₀, hB₀, hw₀⟩ :=
    ControlTime.exists_withinControlProfile_of_isPPTOn (isPPT_ddhZeroWordDistinguisher F)
  refine ⟨B₀, hB₀, fun n => ?_⟩
  let D := ddhZeroWordDistinguisher F
  let f : F.Desc → Game := fun d => (F.ddhRealTupleLaw d).bind fun (_, _, w) =>
    ProbComp.eval (D n d 0 0 w)
  let g : F.Desc → Game := fun d => (F.ddhRandomTupleLaw d).bind fun (_, _, w) =>
    ProbComp.eval (D n d 0 0 w)
  have hbind : (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      2 * Game.advantage ((setup n).bind f) ((setup n).bind g) := by
    refine F.expected_inv_order_le_mul_advantage_bind (setup n) f g 2 fun d _ => ?_
    rw [ddhZeroWordDistinguisher_random_eq F n d]
    have hq1 : 1 ≤ F.order d := (F.prime_order d).one_le
    have hcoeff : (2 : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ + (F.order d : ℝ≥0∞)⁻¹ ≤
        2 * ((F.order d : ℝ≥0∞)⁻¹ +
          ((F.order d - 1 : ℕ) : ℝ≥0∞) * ((F.order d : ℝ≥0∞)⁻¹ * (F.order d : ℝ≥0∞)⁻¹)) := by
      have hqpos : (0 : ℝ≥0) < F.order d := by exact_mod_cast (F.prime_order d).pos
      have hq2r : (2 : ℝ) ≤ F.order d := by exact_mod_cast (F.prime_order d).two_le
      have hnn : (2 : ℝ≥0) * (F.order d : ℝ≥0)⁻¹ + (F.order d : ℝ≥0)⁻¹ ≤
          2 * ((F.order d : ℝ≥0)⁻¹ +
            ((F.order d - 1 : ℕ) : ℝ≥0) * ((F.order d : ℝ≥0)⁻¹ * (F.order d : ℝ≥0)⁻¹)) := by
        rw [← NNReal.coe_le_coe]
        simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_inv,
          NNReal.coe_natCast]
        rw [Nat.cast_sub hq1, Nat.cast_one, ← sub_nonneg]
        have heq : 2 * ((F.order d : ℝ)⁻¹ + ((F.order d : ℝ) - 1) *
            ((F.order d : ℝ)⁻¹ * (F.order d : ℝ)⁻¹)) -
            (2 * (F.order d : ℝ)⁻¹ + (F.order d : ℝ)⁻¹) =
            ((F.order d : ℝ) - 2) * (F.order d : ℝ)⁻¹ ^ 2 := by
          field_simp [hqpos.ne']
          ring
        rw [heq]
        positivity
      simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_natCast,
        ENNReal.coe_inv hqpos.ne'] using ENNReal.coe_le_coe.mpr hnn
    exact hcoeff.trans (mul_le_mul_of_nonneg_left (ddhZeroWordDistinguisher_real_ge F n d) zero_le)
  refine hbind.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  have hreal : F.ddhRealGame setup D n = (setup n).bind f := by
    simp only [PrimeOrderGroupFamily.ddhRealGame, Game.withSetup, ← F.ddhRealTupleLaw_bind_eq, f]
    exact PMF.bind_congr_on_support (setup n) _ _ fun d _ =>
      PMF.bind_congr_on_support (F.ddhRealTupleLaw d) _ _ fun ⟨_, _, _⟩ _ => rfl
  have hrand : F.ddhRandomGame setup D n = (setup n).bind g := by
    simp only [PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup,
      ← F.ddhRandomTupleLaw_bind_eq, g]
    exact PMF.bind_congr_on_support (setup n) _ _ fun d _ =>
      PMF.bind_congr_on_support (F.ddhRandomTupleLaw d) _ _ fun ⟨_, _, _⟩ _ => rfl
  rw [← hreal, ← hrand]
  exact hDDH n B₀ D (hw₀ n)

private theorem advantage_thresholdPRFWord_le_of_bound_ddhControlWithin
    {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHControl εDDH)
    {parties corrupt : F.Desc → List ℕ} {threshold : F.Desc → ℕ}
    (hparties : ComputableInPolyTime parties F.encDesc (encList encNat))
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat))
    (hvalid : ∀ n, ∀ d ∈ (setup n).support,
      (corrupt d).length = threshold d ∧
      (∀ x ∈ corrupt d, (x : ZMod (F.order d)) ≠ 0) ∧
      ((corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    {A : ThresholdPRFWordAdversary F} (hA : A.IsOraclePPT)
    (Q : ℕ → F.Desc → ℕ) (q mLen : ℕ → ℕ)
    (hQ : ∀ n, ∀ d ∈ (setup n).support, ∀ inp : ThresholdPRFWordInput F,
      inp.secParam = n → inp.groupParameters = d →
      inp.corruptShares.length = (corrupt d).length →
      (∀ c ∈ inp.corruptShares, c < F.order d) →
      inp.verificationKeys.length = (parties d).length →
      (∀ vk ∈ inp.verificationKeys, vk ∈ Set.range (F.encode d)) →
      ProbOracleComp.IsQueryBounded (A inp) (Q n d))
    (hε : ∀ n, ∀ d ∈ (setup n).support,
      (2 * (Q n d : ℝ≥0)) / 2 ^ (n + (F.encDesc d).length) ≤
        (2 * (q n : ℝ≥0)) / 2 ^ (n + mLen n)) :
    ∃ B B₀ : ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧ PolynomiallyBounded B₀.profile ∧
      (∀ n, F.WithinDDHControl n B (thresholdPRFToDDHWord F parties corrupt A)) ∧
      ∀ n, Game.advantage
        (thresholdPRFWordRealGame F setup parties threshold corrupt A n)
        (thresholdPRFWordIdealGame F setup parties threshold corrupt A n) ≤
        thresholdPRFWordError (q n) (mLen n) n (2 * εDDH n B₀) (εDDH n B) := by
  obtain ⟨B, hB, hwB⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn
    (isPPT_thresholdPRFToDDHWord F hparties hcorrupt hA)
  obtain ⟨B₀, hB₀, hinv⟩ := expected_inv_order_le_two_mul_ddhControlWithin F setup hDDH
  refine ⟨B, B₀, hB, hB₀, hwB, fun n => ?_⟩
  have hbase :=
    advantage_thresholdPRFWordRealGame_idealGame_le F setup parties threshold corrupt A n
    (Q n) ((2 * (q n : ℝ≥0)) / 2 ^ (n + mLen n)) (hvalid n) (hQ n) (hε n)
  have hddh : Game.advantage (F.ddhRealGame setup (thresholdPRFToDDHWord F parties corrupt A) n)
      (F.ddhRandomGame setup (thresholdPRFToDDHWord F parties corrupt A) n) ≤ εDDH n B :=
    hDDH n B _ (hwB n)
  have hslack : 2 * ((2 * (q n : ℝ≥0)) / 2 ^ (n + mLen n)) =
      4 * (q n : ℝ≥0) / 2 ^ (n + mLen n) := by
    rw [mul_div_assoc', ← mul_assoc]
    norm_num
  refine hbase.trans ?_
  unfold thresholdPRFWordError
  rw [hslack]
  gcongr
  exact hinv n

/-- **Finite-control concrete `(t, q, ε)` threshold DDH-PRF bound under `WithinDDHControl`**:
assuming `WithinDDHControl` DDH security `εDDH`, explicit per-input oracle query bound `q n`, and
minimum encoded group-parameter length `mLen n`, transfers to fixed polynomially bounded
`ControlProfile`s `B, B₀` (`B` bounding `thresholdPRFToDDHWord` and `B₀` discharging the expected
inverse group order as `2 * εDDH n B₀`) with concrete advantage bound `thresholdPRFWordError`. -/
theorem advantage_thresholdPRFWord_le_of_queryBounded_ddhControlWithin
    {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHControl εDDH)
    {parties corrupt : F.Desc → List ℕ} {threshold : F.Desc → ℕ}
    (hparties : ComputableInPolyTime parties F.encDesc (encList encNat))
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat))
    (hvalid : ∀ n, ∀ d ∈ (setup n).support,
      (corrupt d).length = threshold d ∧
      (∀ x ∈ corrupt d, (x : ZMod (F.order d)) ≠ 0) ∧
      ((corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    {A : ThresholdPRFWordAdversary F} (hA : A.IsOraclePPT)
    {q mLen : ℕ → ℕ}
    (hq : ∀ n, ∀ d ∈ (setup n).support, ∀ inp : ThresholdPRFWordInput F,
      inp.secParam = n → inp.groupParameters = d →
      inp.corruptShares.length = (corrupt d).length →
      (∀ c ∈ inp.corruptShares, c < F.order d) →
      inp.verificationKeys.length = (parties d).length →
      (∀ vk ∈ inp.verificationKeys, vk ∈ Set.range (F.encode d)) →
      ProbOracleComp.IsQueryBounded (A inp) (q n))
    (hm : ∀ n, ∀ d ∈ (setup n).support, mLen n ≤ (F.encDesc d).length) :
    ∃ B B₀ : ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧ PolynomiallyBounded B₀.profile ∧
      (∀ n, F.WithinDDHControl n B (thresholdPRFToDDHWord F parties corrupt A)) ∧
      ∀ n, Game.advantage
        (thresholdPRFWordRealGame F setup parties threshold corrupt A n)
        (thresholdPRFWordIdealGame F setup parties threshold corrupt A n) ≤
        thresholdPRFWordError (q n) (mLen n) n (2 * εDDH n B₀) (εDDH n B) := by
  refine advantage_thresholdPRFWord_le_of_bound_ddhControlWithin hDDH hparties hcorrupt hvalid hA
    (fun n _ => q n) q mLen hq fun n d hd => ?_
  have hpow : 2 ^ (n + mLen n) ≤ 2 ^ (n + (F.encDesc d).length) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_left (hm n d hd) n)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hpow)

/-- **Uniform finite-control threshold DDH-PRF bound under `WithinDDHControl`**: derives an explicit
polynomial query schedule `C * K * (n + 1) ^ deg` from `A.IsOraclePPT` and bounds the advantage
by `thresholdPRFWordError (C * K * (n + 1) ^ deg) 0 n (2 * εDDH n B₀) (εDDH n B)` for fixed
polynomially bounded `ControlProfile`s `B, B₀`. -/
theorem advantage_thresholdPRFWord_le_of_ddhControlWithin
    {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHControl εDDH)
    {parties corrupt : F.Desc → List ℕ} {threshold : F.Desc → ℕ}
    (hparties : ComputableInPolyTime parties F.encDesc (encList encNat))
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat))
    (hvalid : ∀ n, ∀ d ∈ (setup n).support,
      (corrupt d).length = threshold d ∧
      (∀ x ∈ corrupt d, (x : ZMod (F.order d)) ≠ 0) ∧
      ((corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    {A : ThresholdPRFWordAdversary F} (hA : A.IsOraclePPT) :
    ∃ C K deg : ℕ, ∃ B B₀ : ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧ PolynomiallyBounded B₀.profile ∧
      (∀ n, F.WithinDDHControl n B (thresholdPRFToDDHWord F parties corrupt A)) ∧
      ∀ n, Game.advantage
        (thresholdPRFWordRealGame F setup parties threshold corrupt A n)
        (thresholdPRFWordIdealGame F setup parties threshold corrupt A n) ≤
        thresholdPRFWordError (C * K * (n + 1) ^ deg) 0 n (2 * εDDH n B₀) (εDDH n B) := by
  obtain ⟨C, deg, hQ⟩ := exists_query_poly_bound F hparties hcorrupt hA
  obtain ⟨K, hK⟩ := Cslib.PolynomiallyBounded.exists_le_mul_two_pow
    (p := fun L : ℕ => (L + 1) ^ deg) (by fun_prop)
  obtain ⟨B, B₀, hB, hB₀, hwB, hadv⟩ :=
    advantage_thresholdPRFWord_le_of_bound_ddhControlWithin hDDH hparties hcorrupt hvalid hA
      (fun n d => C * (n + (F.encDesc d).length + 1) ^ deg)
      (fun n => C * K * (n + 1) ^ deg) (fun _ => 0)
      (fun n d _ => hQ n d) fun n d _ => by
        set L := (F.encDesc d).length
        have hnum : 2 * (C * (n + L + 1) ^ deg) * 2 ^ n ≤
            2 * (C * K * (n + 1) ^ deg) * (2 ^ n * 2 ^ L) := by
          have hprod : (n + L + 1) ^ deg ≤ (n + 1) ^ deg * (L + 1) ^ deg := by
            rw [← Nat.mul_pow]
            exact Nat.pow_le_pow_left (by nlinarith) deg
          have hL := hK L
          have hstep : (n + L + 1) ^ deg ≤ (n + 1) ^ deg * (K * 2 ^ L) :=
            hprod.trans (by gcongr)
          calc 2 * (C * (n + L + 1) ^ deg) * 2 ^ n
              ≤ 2 * (C * ((n + 1) ^ deg * (K * 2 ^ L))) * 2 ^ n := by gcongr
            _ = 2 * (C * K * (n + 1) ^ deg) * (2 ^ n * 2 ^ L) := by ring
        rw [add_zero, pow_add, div_le_iff₀ (by positivity), div_mul_eq_mul_div,
          le_div_iff₀ (by positivity)]
        exact_mod_cast hnum
  exact ⟨C, K, deg, B, B₀, hB, hB₀, hwB, hadv⟩

/-! ### Shared two-query distinguishing infrastructure -/

private noncomputable def twoQueryThresholdPRF (F : PrimeOrderGroupFamily) (iStar : F.Desc → ℕ)
    (pred : ThresholdPRFWordInput F → List Bool → List Bool → Bool) :
    ThresholdPRFWordAdversary F := fun inp => do
  let cap := F.elemLenBound inp.groupParameters
  let hWord ← List.take cap <$> ProbOracleComp.query (ThresholdPRFOp.hash, [])
  let pWord ← List.take cap <$> ProbOracleComp.query
    (ThresholdPRFOp.partialEval, encProd encNat encBits (iStar inp.groupParameters, []))
  return pred inp hWord pWord

private theorem isQueryBounded_twoQueryThresholdPRF (F : PrimeOrderGroupFamily) (iStar : F.Desc → ℕ)
    (pred : ThresholdPRFWordInput F → List Bool → List Bool → Bool)
    (inp : ThresholdPRFWordInput F) :
    ProbOracleComp.IsQueryBounded (twoQueryThresholdPRF F iStar pred inp) 2 := by
  have hq : ∀ op req, (List.take (F.elemLenBound inp.groupParameters) <$>
      ProbOracleComp.query (spec := fun _ : ThresholdPRFOp × List Bool => List Bool)
        (op, req)).IsQueryBounded 1 := fun _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  have h1 := OracleComp.IsCostBounded.bind (hq .hash []) fun hWord =>
    OracleComp.IsCostBounded.bind
      (hq .partialEval (encProd encNat encBits (iStar inp.groupParameters, [])))
      fun pWord => OracleComp.IsCostBounded.pure (pred inp hWord pWord) 0
  exact h1.mono (by norm_num)

private theorem isOraclePPT_twoQueryThresholdPRF (F : PrimeOrderGroupFamily)
    {iStar : F.Desc → ℕ}
    (hiStar : ComputableInPolyTime iStar F.encDesc encNat)
    {pred : ThresholdPRFWordInput F → List Bool → List Bool → Bool}
    (hpred : ComputableInPolyTime
      (fun z : (ThresholdPRFWordInput F × List Bool) × List Bool => pred z.1.1 z.1.2 z.2)
      (encProd (encProd (encThresholdPRFWordInput F) encBits) encBits) encBool) :
    (twoQueryThresholdPRF F iStar pred).IsOraclePPT := by
  have hd : ComputableInPolyTime (fun inp : ThresholdPRFWordInput F => inp.groupParameters)
      (encThresholdPRFWordInput F) F.encDesc :=
    encThresholdPRFWordInput_groupParameters_polyTime F .id'
  have hcap : ComputableInPolyTime
      (fun inp : ThresholdPRFWordInput F => F.elemLenBound inp.groupParameters)
      (encThresholdPRFWordInput F) encUnary :=
    F.computableInPolyTime_elemLenBound hd
  have hreq1 : ComputableInPolyTime (fun _ : ThresholdPRFWordInput F => ([] : List Bool))
      (encThresholdPRFWordInput F) encBits :=
    ComputableInPolyTime.const []
  have hq1 : IsOraclePPTOn (encThresholdPRFWordInput F) encBits
      (fun inp : ThresholdPRFWordInput F =>
        List.take (F.elemLenBound inp.groupParameters) <$>
          ProbOracleComp.query (ThresholdPRFOp.hash, [])) :=
    IsOraclePPTOn.query_take ThresholdPRFOp.hash hreq1 hcap
  let encMid := encProd (encThresholdPRFWordInput F) encBits
  have hfst : ComputableInPolyTime (fun p : ThresholdPRFWordInput F × List Bool => p.1)
      encMid (encThresholdPRFWordInput F) :=
    ComputableInPolyTime.fst _ _
  have hreq2 : ComputableInPolyTime
      (fun p : ThresholdPRFWordInput F × List Bool =>
        encProd encNat encBits (iStar p.1.groupParameters, []))
      encMid encBits :=
    ComputableInPolyTime.encoding_comp
      ((hiStar.comp (hd.comp hfst)).prod (ComputableInPolyTime.const []))
  have hq2 : IsOraclePPTOn encMid encBits
      (fun p : ThresholdPRFWordInput F × List Bool =>
        List.take (F.elemLenBound p.1.groupParameters) <$>
          ProbOracleComp.query
            (ThresholdPRFOp.partialEval, encProd encNat encBits (iStar p.1.groupParameters, []))) :=
    IsOraclePPTOn.query_take ThresholdPRFOp.partialEval hreq2 (hcap.comp hfst)
  exact hq1.bind_with (hq2.map_with hpred)

private abbrev TwoQueryZ (F : PrimeOrderGroupFamily) :=
  (ThresholdPRFWordInput F × List Bool) × List Bool

private abbrev encTwoQueryZ (F : PrimeOrderGroupFamily) :=
  encProd (encProd (encThresholdPRFWordInput F) encBits) encBits

private theorem twoQueryZ_inp_polyTime (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun z : TwoQueryZ F => z.1.1) (encTwoQueryZ F)
      (encThresholdPRFWordInput F) :=
  (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)

private theorem twoQueryZ_desc_polyTime (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun z : TwoQueryZ F => z.1.1.groupParameters) (encTwoQueryZ F)
      F.encDesc :=
  encThresholdPRFWordInput_groupParameters_polyTime F (twoQueryZ_inp_polyTime F)

private theorem twoQueryZ_hWord_polyTime (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun z : TwoQueryZ F => z.1.2) (encTwoQueryZ F) encBits :=
  (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)

private theorem twoQueryZ_pWord_polyTime (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun z : TwoQueryZ F => z.2) (encTwoQueryZ F) encBits :=
  ComputableInPolyTime.snd _ _

private theorem runWith_realOracle_twoQueryThresholdPRF (F : PrimeOrderGroupFamily)
    (parties : F.Desc → List ℕ) (iStar : F.Desc → ℕ)
    (pred : ThresholdPRFWordInput F → List Bool → List Bool → Bool)
    (d : F.Desc) {t : ℕ} (k : ZMod (F.order d)) (r : Fin t → ZMod (F.order d))
    (inp : ThresholdPRFWordInput F) (hd : inp.groupParameters = d) (hi : iStar d ∈ parties d) :
    (ProbOracleComp.runWith (thresholdPRFRealOracle F d (parties d) k r)
      (twoQueryThresholdPRF F iStar pred inp) []).map Prod.fst =
      (PMF.uniformOfFintype (ZMod (F.order d))).map fun α =>
        let h := α • F.generator d
        pred inp (F.encode d h) (F.encode d (shareAt F d k r (iStar d) • h)) := by
  subst hd
  simp only [twoQueryThresholdPRF, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, thresholdPRFRealOracle, memoize,
    List.lookup_nil, decodePartialQuery_encProd, List.contains_eq_mem, hi, decide_true, ↓reduceIte,
    PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.map, Function.comp_def, Prod.map, id_eq,
    PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun α => ?_)
  have htake₁ : List.take (F.elemLenBound inp.groupParameters)
      (F.encode inp.groupParameters (α • F.generator inp.groupParameters)) =
      F.encode inp.groupParameters (α • F.generator inp.groupParameters) :=
    List.take_of_length_le (F.length_encode_le_elemLenBound _ _)
  have htake₂ : List.take (F.elemLenBound inp.groupParameters)
      (F.encode inp.groupParameters
        (shareAt F inp.groupParameters k r (iStar inp.groupParameters) •
          (α • F.generator inp.groupParameters))) =
      F.encode inp.groupParameters
        (shareAt F inp.groupParameters k r (iStar inp.groupParameters) •
          (α • F.generator inp.groupParameters)) :=
    List.take_of_length_le (F.length_encode_le_elemLenBound _ _)
  simp only [List.lookup_cons, beq_self_eq_true, htake₁, htake₂, PMF.pure_bind]

private theorem runWith_pairSimOracle_twoQueryThresholdPRF (F : PrimeOrderGroupFamily)
    (parties corrupt : F.Desc → List ℕ) (iStar : F.Desc → ℕ)
    (pred : ThresholdPRFWordInput F → List Bool → List Bool → Bool)
    (d : F.Desc) (σ : List ℕ) (randPair : PMF (F.Carrier d × F.Carrier d))
    (inp : ThresholdPRFWordInput F) (hd : inp.groupParameters = d) (hi : iStar d ∈ parties d) :
    (ProbOracleComp.runWith
      (thresholdPRFPairSimOracle F d (parties d) (corrupt d) σ randPair)
      (twoQueryThresholdPRF F iStar pred inp) []).map Prod.fst =
      randPair.map fun hy =>
        let reply := F.lagrangeCombine d (iStar d)
          ((0, hy.2) :: ((corrupt d).zip σ).map fun lc => (lc.1, (lc.2 : ZMod (F.order d)) • hy.1))
        pred inp (F.encode d hy.1) (F.encode d reply) := by
  subst hd
  simp only [twoQueryThresholdPRF, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, thresholdPRFPairSimOracle, memoize,
    List.lookup_nil, decodePartialQuery_encProd, List.contains_eq_mem, hi, decide_true, ↓reduceIte,
    PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.map, Function.comp_def, Prod.map, id_eq,
    PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun hy => ?_)
  have htake₁ : List.take (F.elemLenBound inp.groupParameters)
      (F.encode inp.groupParameters hy.1) = F.encode inp.groupParameters hy.1 :=
    List.take_of_length_le (F.length_encode_le_elemLenBound _ _)
  have htake₂ : List.take (F.elemLenBound inp.groupParameters)
      (F.encode inp.groupParameters (F.lagrangeCombine inp.groupParameters
        (iStar inp.groupParameters) ((0, hy.2) :: ((corrupt inp.groupParameters).zip σ).map
          fun lc => (lc.1, (lc.2 : ZMod (F.order inp.groupParameters)) • hy.1)))) =
      F.encode inp.groupParameters (F.lagrangeCombine inp.groupParameters
        (iStar inp.groupParameters) ((0, hy.2) :: ((corrupt inp.groupParameters).zip σ).map
          fun lc => (lc.1, (lc.2 : ZMod (F.order inp.groupParameters)) • hy.1))) :=
    List.take_of_length_le (F.length_encode_le_elemLenBound _ _)
  simp only [List.lookup_cons, beq_self_eq_true, htake₁, htake₂, PMF.pure_bind]

/-! ### Over-threshold coalition attack witness -/

private noncomputable def wordLagrangeCombine (F : PrimeOrderGroupFamily) (d : F.Desc) (x : ℕ)
    (shares : List (ℕ × List Bool)) : List Bool :=
  let nodes := shares.map Prod.fst
  let cap := F.elemLenBound d
  shares.foldl
    (fun acc s =>
      (F.add (d, acc,
        F.smul (d, PrimeOrderGroupFamily.lagrangeWeightNat (F.order d) nodes s.1 x, s.2))).take
        cap)
    (F.smul (d, 0, F.encode d (F.generator d)))

private theorem foldl_wordLagrangeCombine_encode (F : PrimeOrderGroupFamily) (d : F.Desc)
    (w : ℕ → ℕ) (shares : List (ℕ × F.Carrier d)) (g : F.Carrier d) :
    (shares.map fun s => (s.1, F.encode d s.2)).foldl
        (fun acc s => (F.add (d, acc, F.smul (d, w s.1, s.2))).take (F.elemLenBound d))
        (F.encode d g) =
      F.encode d (g + (shares.map fun s => (w s.1 : ZMod (F.order d)) • s.2).sum) := by
  induction shares generalizing g with
  | nil => simp
  | cons s shares ih =>
    rw [List.map_cons, List.foldl_cons, F.smul_encode, F.add_encode,
      List.take_of_length_le (F.length_encode_le_elemLenBound d _), ih, List.map_cons,
      List.sum_cons, add_assoc]

private theorem wordLagrangeCombine_map_encode (F : PrimeOrderGroupFamily) (d : F.Desc) (x : ℕ)
    (shares : List (ℕ × F.Carrier d)) :
    wordLagrangeCombine F d x (shares.map fun s => (s.1, F.encode d s.2)) =
      F.encode d (F.lagrangeCombine d x shares) := by
  have hfst : (shares.map fun s => (s.1, F.encode d s.2)).map Prod.fst = shares.map Prod.fst := by
    simp [List.map_map, Function.comp_def]
  have hinit : F.smul (d, 0, F.encode d (F.generator d)) = F.encode d 0 := by
    rw [F.smul_encode, Nat.cast_zero, zero_smul]
  dsimp only [wordLagrangeCombine]
  rw [hfst, hinit]
  have hfold := foldl_wordLagrangeCombine_encode F d
    (fun j => PrimeOrderGroupFamily.lagrangeWeightNat (F.order d) (shares.map Prod.fst) j x)
    shares 0
  rw [zero_add] at hfold
  exact hfold

private theorem computableInPolyTime_wordLagrangeCombine (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {x : α → ℕ}
    {shares : α → List (ℕ × List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc) (hx : ComputableInPolyTime x enc encNat)
    (hshares : ComputableInPolyTime shares enc (encList (encProd encNat encBits))) :
    ComputableInPolyTime (fun a => wordLagrangeCombine F (d a) (x a) (shares a)) enc encBits := by
  let encP := encProd F.encDesc (encProd (encList encNat) encNat)
  let encStep := encProd (encProd encP encBits) (encProd encNat encBits)
  have hnodes : ComputableInPolyTime (fun a => (shares a).map Prod.fst) enc (encList encNat) :=
    ComputableInPolyTime.mapWith
      (encP := encUnit) (encA := encProd encNat encBits) (encB := encNat) (encIn := enc)
      (f := fun p : Unit × (ℕ × List Bool) => p.2.1) (par := fun _ => ()) (list := shares)
      ((ComputableInPolyTime.fst encNat encBits).comp
        (ComputableInPolyTime.snd encUnit (encProd encNat encBits)))
      (.const ()) hshares
  have hinit : ComputableInPolyTime
      (fun a => F.smul (d a, 0, F.encode (d a) (F.generator (d a)))) enc encBits :=
    F.computableInPolyTime_smul_comp hd (.const 0) (F.computableInPolyTime_encode_generator hd)
  have hp : ComputableInPolyTime
      (fun p : ((F.Desc × (List ℕ × ℕ)) × List Bool) × (ℕ × List Bool) => p.1.1) encStep encP :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hdP : ComputableInPolyTime
      (fun p : ((F.Desc × (List ℕ × ℕ)) × List Bool) × (ℕ × List Bool) => p.1.1.1)
      encStep F.encDesc :=
    (ComputableInPolyTime.fst _ _).comp hp
  have hnodesP : ComputableInPolyTime
      (fun p : ((F.Desc × (List ℕ × ℕ)) × List Bool) × (ℕ × List Bool) => p.1.1.2.1)
      encStep (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hp)
  have hxP : ComputableInPolyTime
      (fun p : ((F.Desc × (List ℕ × ℕ)) × List Bool) × (ℕ × List Bool) => p.1.1.2.2)
      encStep encNat :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp)
  have hacc : ComputableInPolyTime
      (fun p : ((F.Desc × (List ℕ × ℕ)) × List Bool) × (ℕ × List Bool) => p.1.2)
      encStep encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hs1 : ComputableInPolyTime
      (fun p : ((F.Desc × (List ℕ × ℕ)) × List Bool) × (ℕ × List Bool) => p.2.1)
      encStep encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hs2 : ComputableInPolyTime
      (fun p : ((F.Desc × (List ℕ × ℕ)) × List Bool) × (ℕ × List Bool) => p.2.2)
      encStep encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hw : ComputableInPolyTime
      (fun p : ((F.Desc × (List ℕ × ℕ)) × List Bool) × (ℕ × List Bool) =>
        PrimeOrderGroupFamily.lagrangeWeightNat (F.order p.1.1.1) p.1.1.2.1 p.2.1 p.1.1.2.2)
      encStep encNat :=
    PrimeOrderGroupFamily.computableInPolyTime_lagrangeWeightNat hdP hnodesP hs1 hxP
  have hadd : ComputableInPolyTime
      (fun p : ((F.Desc × (List ℕ × ℕ)) × List Bool) × (ℕ × List Bool) =>
        F.add (p.1.1.1, p.1.2, F.smul (p.1.1.1,
          PrimeOrderGroupFamily.lagrangeWeightNat (F.order p.1.1.1) p.1.1.2.1 p.2.1 p.1.1.2.2,
          p.2.2))) encStep encBits :=
    F.computableInPolyTime_add_comp hdP hacc (F.computableInPolyTime_smul_comp hdP hw hs2)
  have hstep := ComputableInPolyTime.bitsTakeWithInput hadd
    (F.computableInPolyTime_elemLenBound hdP)
  refine (ComputableInPolyTime.foldlWith_spec
    (encP := encP) (encA := encProd encNat encBits)
    (encL := encList (encProd encNat encBits)) (encB := encBits)
    (par := fun a => (d a, (shares a).map Prod.fst, x a)) (list := shares)
    (init := fun a => F.smul (d a, 0, F.encode (d a) (F.generator (d a))))
    (step := fun p acc s =>
      (F.add (p.1, acc,
        F.smul (p.1, PrimeOrderGroupFamily.lagrangeWeightNat (F.order p.1) p.2.1 s.1 p.2.2,
          s.2))).take (F.elemLenBound p.1))
    (hd.prod (hnodes.prod hx)) hshares hinit hstep
    (fun a _ acc => acc.length ≤ F.elemLenBound (d a))
    (fun a => F.length_smul_encode_le_elemLenBound (d a) 0 (F.generator (d a)))
    (fun a _ _ _ _ _ => List.length_take_le _ _)
    (F.computableInPolyTime_elemLenBound hd).polyBounded_length
    (fun a _ acc _ hacc => by
      simpa only [encBits_apply, encUnary_apply, List.length_replicate] using hacc)).1

/-- Explicit `2`-query uniform strict oracle-PPT adversary against `thresholdPRFWordRealGame` when
a coalition `corrupt d` strictly exceeds `threshold d`: queries `.hash []` for `H([])`, queries
`.partialEval` at honest party `iStar d`, Lagrange-interpolates `iStar d`'s partial evaluation from
`corrupt d` and `inp.corruptShares` in the exponent, and checks equality with the oracle reply. -/
@[expose] noncomputable def thresholdPRFOverThresholdDistinguisher (F : PrimeOrderGroupFamily)
    (iStar : F.Desc → ℕ) (corrupt : F.Desc → List ℕ) : ThresholdPRFWordAdversary F :=
  fun inp => do
    let d := inp.groupParameters
    let cap := F.elemLenBound d
    let hWord ← List.take cap <$> ProbOracleComp.query (ThresholdPRFOp.hash, [])
    let pWord ← List.take cap <$> ProbOracleComp.query
      (ThresholdPRFOp.partialEval, encProd encNat encBits (iStar d, []))
    let shares := ((corrupt d).zip inp.corruptShares).map
      fun lc => (lc.1, F.smul (d, lc.2, hWord))
    let expected := shares.foldl
      (fun acc s =>
        (F.add (d, acc,
          F.smul (d, PrimeOrderGroupFamily.lagrangeWeightNat (F.order d)
            (shares.map Prod.fst) s.1 (iStar d), s.2))).take cap)
      (F.smul (d, 0, F.encode d (F.generator d)))
    return decide (pWord == expected)

private theorem thresholdPRFOverThresholdDistinguisher_eq (F : PrimeOrderGroupFamily)
    (iStar : F.Desc → ℕ) (corrupt : F.Desc → List ℕ) :
    thresholdPRFOverThresholdDistinguisher F iStar corrupt =
      twoQueryThresholdPRF F iStar (fun inp hWord pWord =>
        let shares := ((corrupt inp.groupParameters).zip inp.corruptShares).map
          fun lc => (lc.1, F.smul (inp.groupParameters, lc.2, hWord))
        decide (pWord == wordLagrangeCombine F inp.groupParameters
          (iStar inp.groupParameters) shares)) :=
  rfl

/-- `thresholdPRFOverThresholdDistinguisher` makes at most `2` oracle queries on every input. -/
theorem isQueryBounded_thresholdPRFOverThresholdDistinguisher (F : PrimeOrderGroupFamily)
    (iStar : F.Desc → ℕ) (corrupt : F.Desc → List ℕ) (inp : ThresholdPRFWordInput F) :
    ProbOracleComp.IsQueryBounded
      (thresholdPRFOverThresholdDistinguisher F iStar corrupt inp) 2 := by
  rw [thresholdPRFOverThresholdDistinguisher_eq]
  exact isQueryBounded_twoQueryThresholdPRF F iStar _ inp

/-- Uniform strict oracle-PPT certificate for `thresholdPRFOverThresholdDistinguisher` whenever
`iStar` and `corrupt` are computable in polynomial time on group descriptions. -/
theorem isOraclePPT_thresholdPRFOverThresholdDistinguisher (F : PrimeOrderGroupFamily)
    {iStar : F.Desc → ℕ} {corrupt : F.Desc → List ℕ}
    (hiStar : ComputableInPolyTime iStar F.encDesc encNat)
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat)) :
    (thresholdPRFOverThresholdDistinguisher F iStar corrupt).IsOraclePPT := by
  rw [thresholdPRFOverThresholdDistinguisher_eq]
  refine isOraclePPT_twoQueryThresholdPRF F hiStar ?_
  have hd := twoQueryZ_desc_polyTime F
  have hcs : ComputableInPolyTime (fun z : TwoQueryZ F => z.1.1.corruptShares) (encTwoQueryZ F)
      (encList encNat) :=
    encThresholdPRFWordInput_corruptShares_polyTime F (twoQueryZ_inp_polyTime F)
  have hzip : ComputableInPolyTime (fun z : TwoQueryZ F =>
      (corrupt z.1.1.groupParameters).zip z.1.1.corruptShares)
      (encTwoQueryZ F) (encList (encProd encNat encNat)) :=
    (ComputableInPolyTime.zip encNat encNat).comp ((hcorrupt.comp hd).prod hcs)
  have hp1 := ComputableInPolyTime.fst (encProd F.encDesc encBits) (encProd encNat encNat)
  have hp2 := ComputableInPolyTime.snd (encProd F.encDesc encBits) (encProd encNat encNat)
  have hmap : ComputableInPolyTime
      (fun p : (F.Desc × List Bool) × (ℕ × ℕ) =>
        (p.2.1, F.smul (p.1.1, p.2.2, p.1.2)))
      (encProd (encProd F.encDesc encBits) (encProd encNat encNat)) (encProd encNat encBits) :=
    ((ComputableInPolyTime.fst encNat encNat).comp hp2).prod
      (F.computableInPolyTime_smul_comp ((ComputableInPolyTime.fst F.encDesc encBits).comp hp1)
        ((ComputableInPolyTime.snd encNat encNat).comp hp2)
        ((ComputableInPolyTime.snd F.encDesc encBits).comp hp1))
  have hshares : ComputableInPolyTime (fun z : TwoQueryZ F =>
      ((corrupt z.1.1.groupParameters).zip z.1.1.corruptShares).map
        fun lc => (lc.1, F.smul (z.1.1.groupParameters, lc.2, z.1.2)))
      (encTwoQueryZ F) (encList (encProd encNat encBits)) :=
    ComputableInPolyTime.mapWith hmap (hd.prod (twoQueryZ_hWord_polyTime F)) hzip
  have hcomb := computableInPolyTime_wordLagrangeCombine F hd (hiStar.comp hd) hshares
  exact ComputableInPolyTime.beq (twoQueryZ_pWord_polyTime F) hcomb

private theorem lagrangeWeightNat_cons_zero_ne_zero (q : ℕ) [Fact q.Prime] (corrupt : List ℕ)
    (iStar : ℕ) (hnot : (iStar : ZMod q) ∉ corrupt.map (Nat.cast : ℕ → ZMod q)) :
    (PrimeOrderGroupFamily.lagrangeWeightNat q (0 :: corrupt) 0 iStar : ZMod q) ≠ 0 := by
  rw [PrimeOrderGroupFamily.lagrangeWeightNat_cast, List.map_cons, List.prod_cons, Nat.cast_zero]
  simp only [↓reduceIte, one_mul, ne_eq, List.prod_eq_zero_iff, List.mem_map,
    not_exists, not_and]
  intro j hj hzero
  by_cases hj0 : (j : ZMod q) = 0
  · simp [hj0] at hzero
  · have hzero' : ((iStar : ZMod q) - j) / (0 - (j : ZMod q)) = 0 := by
      simpa [hj0] using hzero
    rcases div_eq_zero_iff.mp hzero' with h | h
    · rw [sub_eq_zero] at h
      exact hnot (List.mem_map.mpr ⟨j, hj, h.symm⟩)
    · rw [zero_sub, neg_eq_zero] at h
      exact hj0 h

private theorem prob_overThreshold_real_at (F : PrimeOrderGroupFamily)
    (parties corrupt : F.Desc → List ℕ) (iStar : F.Desc → ℕ) (n : ℕ) (d : F.Desc)
    {t : ℕ} (hlt : t < (corrupt d).length) (hi : iStar d ∈ parties d)
    (hcor_nodup : ((corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (k : ZMod (F.order d)) (r : Fin t → ZMod (F.order d)) :
    ((ProbOracleComp.runWith (thresholdPRFRealOracle F d (parties d) k r)
      (thresholdPRFOverThresholdDistinguisher F iStar corrupt
        { secParam := n
          groupParameters := d
          corruptShares := (corrupt d).map fun l => (shareAt F d k r l).val
          verificationKeys := (parties d).map fun i =>
            F.encode d (shareAt F d k r i • F.generator d) }) []).map Prod.fst) true = 1 := by
  rw [thresholdPRFOverThresholdDistinguisher_eq,
    runWith_realOracle_twoQueryThresholdPRF F parties iStar _ d k r _ rfl hi]
  have hcombine (α : ZMod (F.order d)) :
      wordLagrangeCombine F d (iStar d)
          (((corrupt d).zip ((corrupt d).map fun l => (shareAt F d k r l).val)).map
            fun lc => (lc.1, F.smul (d, lc.2, F.encode d (α • F.generator d)))) =
        F.encode d (shareAt F d k r (iStar d) • (α • F.generator d)) := by
    let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    have hshares :
        (((corrupt d).zip ((corrupt d).map fun l => (shareAt F d k r l).val)).map
          fun lc => (lc.1, F.smul (d, lc.2, F.encode d (α • F.generator d)))) =
        ((corrupt d).map fun l => (l, shareAt F d k r l • (α • F.generator d))).map
          fun s => (s.1, F.encode d s.2) := by
      refine List.ext_getElem (by simp) fun idx h₁ h₂ => ?_
      simp [F.smul_encode]
    rw [hshares, wordLagrangeCombine_map_encode]
    have hdeg : (Shamir.Polynomial.sharingPolynomial k
        (Shamir.Polynomial.tailPolynomial t r)).degree < (corrupt d).length :=
      (Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ k t r).trans_le
        (by exact_mod_cast hlt)
    have hcomb := F.lagrangeCombine_eval_smul d hcor_nodup hdeg (iStar d) (α • F.generator d)
    simpa only [shareAt] using congrArg (F.encode d) hcomb
  have heval (α : ZMod (F.order d)) :
      (true = decide ((F.encode d (shareAt F d k r (iStar d) • (α • F.generator d)) ==
        wordLagrangeCombine F d (iStar d)
          (((corrupt d).zip ((corrupt d).map fun l => (shareAt F d k r l).val)).map
            fun lc => (lc.1, F.smul (d, lc.2, F.encode d (α • F.generator d))))) = true)) ↔
        True := iff_true_intro (by simp [hcombine α])
  simp only [PMF.map_apply, tsum_fintype, heval, ↓reduceIte, PMF.uniformOfFintype_apply,
    ZMod.card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)
    (ENNReal.natCast_ne_top (F.order d))

private theorem prob_overThreshold_ideal_at (F : PrimeOrderGroupFamily)
    (parties corrupt : F.Desc → List ℕ) (iStar : F.Desc → ℕ) (n : ℕ) (d : F.Desc)
    {t : ℕ} (hi : iStar d ∈ parties d)
    (hi_not : (iStar d : ZMod (F.order d)) ∉ (corrupt d).map (Nat.cast : ℕ → ZMod (F.order d)))
    (k : ZMod (F.order d)) (r : Fin t → ZMod (F.order d)) :
    let σ := (corrupt d).map fun l => (shareAt F d k r l).val
    let inp : ThresholdPRFWordInput F :=
      { secParam := n
        groupParameters := d
        corruptShares := σ
        verificationKeys := (parties d).map fun i =>
          F.encode d (shareAt F d k r i • F.generator d) }
    let randPair : PMF (F.Carrier d × F.Carrier d) := do
      let β ← PMF.uniformOfFintype (ZMod (F.order d))
      let γ ← PMF.uniformOfFintype (ZMod (F.order d))
      return (β • F.generator d, γ • F.generator d)
    ((ProbOracleComp.runWith (thresholdPRFPairSimOracle F d (parties d) (corrupt d) σ randPair)
      (thresholdPRFOverThresholdDistinguisher F iStar corrupt inp) []).map Prod.fst) true =
      (F.order d : ℝ≥0∞)⁻¹ := by
  intro σ inp randPair
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  have hq0 : (F.order d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
  rw [thresholdPRFOverThresholdDistinguisher_eq,
    runWith_pairSimOracle_twoQueryThresholdPRF F parties corrupt iStar _ d σ randPair inp rfl hi]
  dsimp only [inp]
  have hw0 : (PrimeOrderGroupFamily.lagrangeWeightNat q (0 :: corrupt d) 0 (iStar d) : ZMod q) ≠
      0 :=
    lagrangeWeightNat_cons_zero_ne_zero q (corrupt d) (iStar d) hi_not
  simp only [randPair, PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.map,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply,
    PMF.uniformOfFintype_apply, ZMod.card]
  have hinner (β : ZMod (F.order d)) :
      (∑' γ : ZMod (F.order d), (F.order d : ℝ≥0∞)⁻¹ *
        (PMF.pure (decide (F.encode d (F.lagrangeCombine d (iStar d)
            ((0, γ • F.generator d) :: ((corrupt d).zip σ).map
              fun lc => (lc.1, (lc.2 : ZMod (F.order d)) • (β • F.generator d)))) ==
          wordLagrangeCombine F d (iStar d) (((corrupt d).zip σ).map
            fun lc => (lc.1, F.smul (d, lc.2, F.encode d (β • F.generator d))))))) true) =
        (F.order d : ℝ≥0∞)⁻¹ := by
    let rest : List (ℕ × F.Carrier d) :=
      ((corrupt d).zip σ).map fun lc => (lc.1, (lc.2 : ZMod q) • (β • F.generator d))
    have hrest_fst : rest.map Prod.fst = corrupt d := by
      have hlen : (corrupt d).length ≤ σ.length := by simp [σ]
      simp [rest, List.map_map, Function.comp_def, List.map_fst_zip hlen]
    have hcomb_eq (γ : ZMod q) :
        F.lagrangeCombine d (iStar d) ((0, γ • F.generator d) :: rest) =
          ((PrimeOrderGroupFamily.lagrangeWeightNat q (0 :: corrupt d) 0 (iStar d) : ZMod q) * γ) •
              F.generator d +
            (rest.map fun s => (PrimeOrderGroupFamily.lagrangeWeightNat q (0 :: corrupt d)
              s.1 (iStar d) : ZMod q) • s.2).sum := by
      simp only [PrimeOrderGroupFamily.lagrangeCombine, List.map_cons, List.sum_cons, hrest_fst,
        smul_smul, q]
    let expW := wordLagrangeCombine F d (iStar d) (((corrupt d).zip σ).map
      fun lc => (lc.1, F.smul (d, lc.2, F.encode d (β • F.generator d))))
    have hexpW : expW = F.encode d (F.lagrangeCombine d (iStar d) rest) := by
      have hshares : (((corrupt d).zip σ).map
          fun lc => (lc.1, F.smul (d, lc.2, F.encode d (β • F.generator d)))) =
          rest.map fun s => (s.1, F.encode d s.2) := by
        simp [rest, List.map_map, Function.comp_def, F.smul_encode]
      dsimp only [expW]
      rw [hshares, wordLagrangeCombine_map_encode]
    obtain ⟨δ, hδ⟩ := F.smul_generator_surjective d
      (F.lagrangeCombine d (iStar d) rest -
        (rest.map fun s => (PrimeOrderGroupFamily.lagrangeWeightNat q (0 :: corrupt d)
          s.1 (iStar d) : ZMod q) • s.2).sum)
    have hiff (γ : ZMod q) :
        (true = decide (F.encode d (F.lagrangeCombine d (iStar d)
            ((0, γ • F.generator d) :: rest)) == expW)) ↔
          γ = (PrimeOrderGroupFamily.lagrangeWeightNat q (0 :: corrupt d) 0 (iStar d) : ZMod q)⁻¹ *
            δ := by
      rw [eq_comm, decide_eq_true_eq, beq_iff_eq, hcomb_eq γ, hexpW,
        (F.encode_injective d).eq_iff, ← eq_sub_iff_add_eq, ← hδ,
        (F.smul_generator_injective d).eq_iff, ← eq_inv_mul_iff_mul_eq₀ hw0]
    dsimp only [rest, expW, q] at hiff
    simp only [PMF.pure_apply, hiff, mul_ite, mul_one, mul_zero, tsum_ite_eq]
  simp only [hinner, tsum_fintype, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.mul_inv_cancel hq0 (ENNReal.natCast_ne_top (F.order d)), one_mul]

/-- **Over-threshold coalition break**: whenever `corrupt d` strictly exceeds `threshold d` with
distinct nodes modulo `F.order d` and an honest party `iStar d ∈ parties d` not congruent to any
corrupt node, the `2`-query adversary `thresholdPRFOverThresholdDistinguisher` achieves
distinguishing advantage at least `1 - expectedInvOrder` (`≥ 1 / 2`). -/
theorem one_sub_expected_inv_order_le_advantage_thresholdPRFWord_overThreshold
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (parties corrupt : F.Desc → List ℕ) (threshold : F.Desc → ℕ) (iStar : F.Desc → ℕ) (n : ℕ)
    (hover : ∀ d ∈ (setup n).support,
      threshold d < (corrupt d).length ∧ iStar d ∈ parties d ∧
      ((corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup ∧
      (iStar d : ZMod (F.order d)) ∉ (corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))) :
    1 - (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      Game.advantage
        (thresholdPRFWordRealGame F setup parties threshold corrupt
          (thresholdPRFOverThresholdDistinguisher F iStar corrupt) n)
        (thresholdPRFWordIdealGame F setup parties threshold corrupt
          (thresholdPRFOverThresholdDistinguisher F iStar corrupt) n) := by
  have hreal : thresholdPRFWordRealGame F setup parties threshold corrupt
      (thresholdPRFOverThresholdDistinguisher F iStar corrupt) n true = 1 := by
    simp only [thresholdPRFWordRealGame, PMF.bind_apply]
    have hpt : ∀ d ∈ (setup n).support,
        (∑' k : ZMod (F.order d), (PMF.uniformOfFintype (ZMod (F.order d))) k *
          ∑' r : Fin (threshold d) → ZMod (F.order d),
            (PMF.uniformOfFintype (Fin (threshold d) → ZMod (F.order d))) r *
              ((ProbOracleComp.runWith (thresholdPRFRealOracle F d (parties d) k r)
                (thresholdPRFOverThresholdDistinguisher F iStar corrupt
                  { secParam := n
                    groupParameters := d
                    corruptShares := (corrupt d).map fun l => (shareAt F d k r l).val
                    verificationKeys := (parties d).map fun i =>
                      F.encode d (shareAt F d k r i • F.generator d) }) []).map
                Prod.fst) true) = 1 := fun d hd => by
      obtain ⟨hlt, hi, hnod, _⟩ := hover d hd
      have hterm (k : ZMod (F.order d)) (r : Fin (threshold d) → ZMod (F.order d)) :=
        prob_overThreshold_real_at F parties corrupt iStar n d hlt hi hnod k r
      simp_rw [hterm, mul_one, PMF.tsum_coe, mul_one, PMF.tsum_coe]
    calc ∑' d, setup n d * _
        = ∑' d, setup n d * 1 := tsum_congr fun d => by
          by_cases hd : d ∈ (setup n).support
          · rw [hpt d hd]
          · simp only [PMF.mem_support_iff, not_not] at hd
            rw [hd, zero_mul, zero_mul]
      _ = 1 := by simp [PMF.tsum_coe]
  have hideal : thresholdPRFWordIdealGame F setup parties threshold corrupt
      (thresholdPRFOverThresholdDistinguisher F iStar corrupt) n true =
      ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ := by
    simp only [thresholdPRFWordIdealGame, PMF.bind_apply]
    refine tsum_congr fun d => ?_
    by_cases hd : d ∈ (setup n).support
    · obtain ⟨_, hi, _, hinot⟩ := hover d hd
      have hterm (k : ZMod (F.order d)) (r : Fin (threshold d) → ZMod (F.order d)) :=
        prob_overThreshold_ideal_at F parties corrupt iStar n d hi hinot k r
      simp_rw [hterm, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    · simp only [PMF.mem_support_iff, not_not] at hd
      simp [hd]
  have hle1 : (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤ 1 := by
    have htsum : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≤ ∑' d, setup n d * 1 :=
      tsum_le_tsum fun d => by
        simpa only [mul_one] using mul_le_of_le_one_right (zero_le : (0 : ℝ≥0∞) ≤ setup n d)
          (ENNReal.inv_le_one.mpr
            (by exact_mod_cast (F.prime_order d).one_le : (1 : ℝ≥0∞) ≤ F.order d))
    have hle' : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≤ 1 := by
      simpa only [mul_one, PMF.tsum_coe] using htsum
    simpa using ENNReal.toNNReal_mono (by simp) hle'
  rw [← NNReal.coe_le_coe, NNReal.coe_sub hle1, NNReal.coe_one, Game.coe_advantage,
    Game.succProbability, Game.succProbability, hreal, hideal, ENNReal.toNNReal_one,
    NNReal.coe_one]
  exact le_abs_self _

/-- **Asymptotic over-threshold coalition refutation**: if `corrupt d` strictly exceeds
`threshold d` with distinct nodes modulo `F.order d` and a polynomial-time honest node
`iStar d ∈ parties d` not congruent to any corrupt node, word-level threshold DDH-PRF security fails
against uniform strict oracle-PPT adversaries (`advantage ≥ 1 / 2` everywhere). -/
theorem not_indistinguishable_thresholdPRFWord_of_overThreshold
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (parties corrupt : F.Desc → List ℕ) (threshold : F.Desc → ℕ) (iStar : F.Desc → ℕ)
    (hiStar : ComputableInPolyTime iStar F.encDesc encNat)
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat))
    (hover : ∀ n, ∀ d ∈ (setup n).support,
      threshold d < (corrupt d).length ∧ iStar d ∈ parties d ∧
      ((corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup ∧
      (iStar d : ZMod (F.order d)) ∉ (corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))) :
    ¬ Game.Indistinguishable
        (thresholdPRFWordRealGame F setup parties threshold corrupt)
        (thresholdPRFWordIdealGame F setup parties threshold corrupt)
        ThresholdPRFWordAdversary.IsOraclePPT := by
  intro hind
  have hneg := hind (thresholdPRFOverThresholdDistinguisher F iStar corrupt)
    (isOraclePPT_thresholdPRFOverThresholdDistinguisher F hiStar hcorrupt)
  have hge : ∀ n, (1 / 2 : ℝ≥0) ≤ Game.advantage
      (thresholdPRFWordRealGame F setup parties threshold corrupt
        (thresholdPRFOverThresholdDistinguisher F iStar corrupt) n)
      (thresholdPRFWordIdealGame F setup parties threshold corrupt
        (thresholdPRFOverThresholdDistinguisher F iStar corrupt) n) := fun n => by
    have hinv : (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤ 1 / 2 := by
      have htsum : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≤ ∑' d, setup n d * (2 : ℝ≥0∞)⁻¹ :=
        tsum_le_tsum fun d => mul_le_mul_of_nonneg_left
          (ENNReal.inv_le_inv.mpr (by exact_mod_cast (F.prime_order d).two_le)) zero_le
      have hle2 : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := by
        simpa only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] using htsum
      simpa only [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div] using
        ENNReal.toNNReal_mono (by simp) hle2
    have hsub := one_sub_expected_inv_order_le_advantage_thresholdPRFWord_overThreshold
      F setup parties corrupt threshold iStar n (hover n)
    have h12 : (1 / 2 : ℝ≥0) = 1 - 1 / 2 := by
      rw [← NNReal.coe_inj]
      push_cast
      norm_num
    calc (1 / 2 : ℝ≥0) = 1 - 1 / 2 := h12
      _ ≤ 1 - (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := tsub_le_tsub_left hinv 1
      _ ≤ _ := hsub
  exact not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) (negligible_of_le hneg hge)

/-! ### Group-order `(order d)⁻¹` sharpness witness under valid corruptions -/

/-- Explicit `2`-query uniform strict oracle-PPT adversary against `thresholdPRFWordRealGame` on
valid `(parties, threshold, corrupt)` setups: queries `.hash []` and `.partialEval` at `iStar d`
and tests whether both replies equal the identity encoding `F.encode d 0`, occurring with
probability `(F.order d)⁻¹` in `thresholdPRFWordRealGame` vs `(F.order d)⁻²` in
`thresholdPRFWordIdealGame`. -/
@[expose] noncomputable def thresholdPRFZeroHashDistinguisher (F : PrimeOrderGroupFamily)
    (iStar : F.Desc → ℕ) : ThresholdPRFWordAdversary F := fun inp => do
  let d := inp.groupParameters
  let cap := F.elemLenBound d
  let hWord ← List.take cap <$> ProbOracleComp.query (ThresholdPRFOp.hash, [])
  let pWord ← List.take cap <$> ProbOracleComp.query
    (ThresholdPRFOp.partialEval, encProd encNat encBits (iStar d, []))
  let zeroWord := F.smul (d, 0, F.encode d (F.generator d))
  return (hWord == zeroWord && pWord == zeroWord)

private theorem thresholdPRFZeroHashDistinguisher_eq (F : PrimeOrderGroupFamily)
    (iStar : F.Desc → ℕ) :
    thresholdPRFZeroHashDistinguisher F iStar =
      twoQueryThresholdPRF F iStar (fun inp hWord pWord =>
        let zeroWord := F.smul (inp.groupParameters, 0,
          F.encode inp.groupParameters (F.generator inp.groupParameters))
        hWord == zeroWord && pWord == zeroWord) :=
  rfl

/-- `thresholdPRFZeroHashDistinguisher` makes at most `2` oracle queries on every input. -/
theorem isQueryBounded_thresholdPRFZeroHashDistinguisher (F : PrimeOrderGroupFamily)
    (iStar : F.Desc → ℕ) (inp : ThresholdPRFWordInput F) :
    ProbOracleComp.IsQueryBounded (thresholdPRFZeroHashDistinguisher F iStar inp) 2 := by
  rw [thresholdPRFZeroHashDistinguisher_eq]
  exact isQueryBounded_twoQueryThresholdPRF F iStar _ inp

/-- Uniform strict oracle-PPT certificate for `thresholdPRFZeroHashDistinguisher` whenever `iStar`
is computable in polynomial time on group descriptions. -/
theorem isOraclePPT_thresholdPRFZeroHashDistinguisher (F : PrimeOrderGroupFamily)
    {iStar : F.Desc → ℕ} (hiStar : ComputableInPolyTime iStar F.encDesc encNat) :
    (thresholdPRFZeroHashDistinguisher F iStar).IsOraclePPT := by
  rw [thresholdPRFZeroHashDistinguisher_eq]
  refine isOraclePPT_twoQueryThresholdPRF F hiStar ?_
  have hd := twoQueryZ_desc_polyTime F
  have hzero : ComputableInPolyTime (fun z : TwoQueryZ F =>
      F.smul (z.1.1.groupParameters, 0,
        F.encode z.1.1.groupParameters (F.generator z.1.1.groupParameters)))
      (encTwoQueryZ F) encBits :=
    F.computableInPolyTime_smul_comp hd (.const 0) (F.computableInPolyTime_encode_generator hd)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.beq (twoQueryZ_hWord_polyTime F) hzero)
    (ComputableInPolyTime.beq (twoQueryZ_pWord_polyTime F) hzero)

private theorem sum_map_smul_zero (F : PrimeOrderGroupFamily) (d : F.Desc) {α : Type*}
    (w : α → ZMod (F.order d)) (l : List (α × F.Carrier d)) (hl : ∀ x ∈ l, x.2 = 0) :
    (l.map fun s => w s.1 • s.2).sum = 0 := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp_all

private theorem prob_zeroHash_real_at (F : PrimeOrderGroupFamily) (parties : F.Desc → List ℕ)
    (iStar : F.Desc → ℕ) (d : F.Desc) {t : ℕ} (hi : iStar d ∈ parties d)
    (k : ZMod (F.order d)) (r : Fin t → ZMod (F.order d)) (inp : ThresholdPRFWordInput F)
    (hd : inp.groupParameters = d) :
    ((ProbOracleComp.runWith (thresholdPRFRealOracle F d (parties d) k r)
      (thresholdPRFZeroHashDistinguisher F iStar inp) []).map Prod.fst) true =
      (F.order d : ℝ≥0∞)⁻¹ := by
  rw [thresholdPRFZeroHashDistinguisher_eq,
    runWith_realOracle_twoQueryThresholdPRF F parties iStar _ d k r inp hd hi, hd]
  let q := F.order d
  have hzero (α : ZMod q) :
      (true = ((F.encode d (α • F.generator d) ==
          F.smul (d, 0, F.encode d (F.generator d))) &&
        (F.encode d (shareAt F d k r (iStar d) • (α • F.generator d)) ==
          F.smul (d, 0, F.encode d (F.generator d))))) ↔ α = 0 := by
    rw [F.smul_encode, Nat.cast_zero, zero_smul, eq_comm, Bool.and_eq_true,
      beq_iff_eq, beq_iff_eq, (F.encode_injective d).eq_iff, (F.encode_injective d).eq_iff]
    constructor
    · rintro ⟨hα, _⟩
      rwa [← zero_smul (ZMod q) (F.generator d), (F.smul_generator_injective d).eq_iff] at hα
    · rintro rfl
      simp
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, ZMod.card, hzero, tsum_ite_eq]

private theorem prob_zeroHash_ideal_at (F : PrimeOrderGroupFamily)
    (parties corrupt : F.Desc → List ℕ) (iStar : F.Desc → ℕ) (d : F.Desc) (hi : iStar d ∈ parties d)
    (hi_not : (iStar d : ZMod (F.order d)) ∉ (corrupt d).map (Nat.cast : ℕ → ZMod (F.order d)))
    (σ : List ℕ) (hσ : σ.length = (corrupt d).length) (inp : ThresholdPRFWordInput F)
    (hd : inp.groupParameters = d) :
    let randPair : PMF (F.Carrier d × F.Carrier d) := do
      let β ← PMF.uniformOfFintype (ZMod (F.order d))
      let γ ← PMF.uniformOfFintype (ZMod (F.order d))
      return (β • F.generator d, γ • F.generator d)
    ((ProbOracleComp.runWith (thresholdPRFPairSimOracle F d (parties d) (corrupt d) σ randPair)
      (thresholdPRFZeroHashDistinguisher F iStar inp) []).map Prod.fst) true =
      (F.order d : ℝ≥0∞)⁻¹ * (F.order d : ℝ≥0∞)⁻¹ := by
  intro randPair
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  rw [thresholdPRFZeroHashDistinguisher_eq,
    runWith_pairSimOracle_twoQueryThresholdPRF F parties corrupt iStar _ d σ randPair inp hd hi,
    hd]
  have hw0 : (PrimeOrderGroupFamily.lagrangeWeightNat q (0 :: corrupt d) 0 (iStar d) : ZMod q) ≠
      0 :=
    lagrangeWeightNat_cons_zero_ne_zero q (corrupt d) (iStar d) hi_not
  have hzero (β γ : ZMod q) :
      (true = ((F.encode d (β • F.generator d) ==
          F.smul (d, 0, F.encode d (F.generator d))) &&
        (F.encode d (F.lagrangeCombine d (iStar d)
            ((0, γ • F.generator d) :: ((corrupt d).zip σ).map
              fun lc => (lc.1, (lc.2 : ZMod q) • (β • F.generator d)))) ==
          F.smul (d, 0, F.encode d (F.generator d))))) ↔ (β = 0 ∧ γ = 0) := by
    rw [F.smul_encode, Nat.cast_zero, zero_smul, eq_comm, Bool.and_eq_true,
      beq_iff_eq, beq_iff_eq, (F.encode_injective d).eq_iff, (F.encode_injective d).eq_iff]
    constructor
    · rintro ⟨hβ, hγ⟩
      have hβ0 : β = 0 := by
        rwa [← zero_smul (ZMod q) (F.generator d), (F.smul_generator_injective d).eq_iff] at hβ
      subst hβ0
      have hrest : (((corrupt d).zip σ).map
          fun lc => (lc.1, (lc.2 : ZMod q) • ((0 : ZMod q) • F.generator d))) =
          (corrupt d).map fun l => (l, (0 : F.Carrier d)) := by
        refine List.ext_getElem (by simp [hσ]) fun idx h₁ h₂ => ?_
        simp
      have hsum0 : (List.map (fun s : ℕ × F.Carrier d =>
          (PrimeOrderGroupFamily.lagrangeWeightNat (F.order d) (0 :: corrupt d) s.1 (iStar d) :
            ZMod (F.order d)) • s.2) ((corrupt d).map fun l => (l, (0 : F.Carrier d)))).sum = 0 :=
        sum_map_smul_zero F d
          (fun j => (PrimeOrderGroupFamily.lagrangeWeightNat (F.order d) (0 :: corrupt d) j
            (iStar d) : ZMod (F.order d)))
          ((corrupt d).map fun l => (l, (0 : F.Carrier d))) (by simp)
      have hfst : ((corrupt d).map fun l => (l, (0 : F.Carrier d))).map Prod.fst = corrupt d := by
        simp [List.map_map, Function.comp_def]
      rw [hrest, PrimeOrderGroupFamily.lagrangeCombine, List.map_cons, List.sum_cons] at hγ
      simp only [List.map_cons, hfst] at hγ
      rw [hsum0, add_zero, smul_smul] at hγ
      have hmul0 :
          (PrimeOrderGroupFamily.lagrangeWeightNat q (0 :: corrupt d) 0 (iStar d) : ZMod q) * γ =
            0 := by
        rwa [← zero_smul (ZMod q) (F.generator d), (F.smul_generator_injective d).eq_iff] at hγ
      exact ⟨rfl, (mul_eq_zero.mp hmul0).resolve_left hw0⟩
    · rintro ⟨rfl, rfl⟩
      have hsum0 : (List.map (fun s : ℕ × F.Carrier d =>
          (PrimeOrderGroupFamily.lagrangeWeightNat (F.order d)
            (0 :: (((corrupt d).zip σ).map fun lc => (lc.1, (0 : F.Carrier d))).map Prod.fst)
            s.1 (iStar d) : ZMod (F.order d)) • s.2)
          (((corrupt d).zip σ).map fun lc => (lc.1, (0 : F.Carrier d)))).sum = 0 :=
        sum_map_smul_zero F d
          (fun j => (PrimeOrderGroupFamily.lagrangeWeightNat (F.order d)
            (0 :: (((corrupt d).zip σ).map fun lc => (lc.1, (0 : F.Carrier d))).map Prod.fst) j
            (iStar d) : ZMod (F.order d)))
          (((corrupt d).zip σ).map fun lc => (lc.1, (0 : F.Carrier d))) (by simp)
      simp only [PrimeOrderGroupFamily.lagrangeCombine, List.map_cons, List.sum_cons, zero_smul,
        smul_zero, hsum0, add_zero, and_self]
  simp only [randPair, PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.map,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply, PMF.pure_apply,
    PMF.uniformOfFintype_apply, ZMod.card]
  have hinner (β : ZMod (F.order d)) :
      (∑' γ : ZMod (F.order d),
        if true = ((F.encode d (β • F.generator d) ==
            F.smul (d, 0, F.encode d (F.generator d))) &&
          (F.encode d (F.lagrangeCombine d (iStar d)
              ((0, γ • F.generator d) :: ((corrupt d).zip σ).map
                fun lc => (lc.1, (lc.2 : ZMod (F.order d)) • (β • F.generator d)))) ==
            F.smul (d, 0, F.encode d (F.generator d))))
        then (F.order d : ℝ≥0∞)⁻¹ * 1 else 0) = if β = 0 then (F.order d : ℝ≥0∞)⁻¹ else 0 := by
    by_cases hβ : β = 0
    · subst hβ
      simp only [hzero 0 _, true_and, mul_one, tsum_ite_eq, ↓reduceIte]
    · simp only [hzero β _, hβ, false_and, ↓reduceIte, tsum_zero]
  simp only [hinner, mul_ite, mul_zero, tsum_ite_eq]

/-- **Sharpness of the `(order d)⁻¹` loss under valid corruptions**: on any fixed group `d₀` with
`iStar d₀ ∈ parties d₀` not congruent to any corrupt node, the `2`-query strict PPT adversary
`thresholdPRFZeroHashDistinguisher` achieves exact distinguishing advantage
`(F.order d₀ - 1 : ℝ≥0) / (F.order d₀ : ℝ≥0) ^ 2` between `thresholdPRFWordRealGame` and
`thresholdPRFWordIdealGame`. -/
theorem advantage_thresholdPRFWord_zeroHash_pure (F : PrimeOrderGroupFamily) (d₀ : F.Desc)
    (parties corrupt : F.Desc → List ℕ) (threshold : F.Desc → ℕ) (iStar : F.Desc → ℕ) (n : ℕ)
    (hi : iStar d₀ ∈ parties d₀)
    (hi_not :
      (iStar d₀ : ZMod (F.order d₀)) ∉ (corrupt d₀).map (Nat.cast : ℕ → ZMod (F.order d₀))) :
    Game.advantage
        (thresholdPRFWordRealGame F (fun _ => PMF.pure d₀) parties threshold corrupt
          (thresholdPRFZeroHashDistinguisher F iStar) n)
        (thresholdPRFWordIdealGame F (fun _ => PMF.pure d₀) parties threshold corrupt
          (thresholdPRFZeroHashDistinguisher F iStar) n) =
      ((F.order d₀ - 1 : ℕ) : ℝ≥0) / (F.order d₀ : ℝ≥0) ^ 2 := by
  have hreal : thresholdPRFWordRealGame F (fun _ => PMF.pure d₀) parties threshold corrupt
      (thresholdPRFZeroHashDistinguisher F iStar) n true = (F.order d₀ : ℝ≥0∞)⁻¹ := by
    simp only [thresholdPRFWordRealGame, PMF.pure_bind, PMF.bind_apply]
    have hterm (k : ZMod (F.order d₀)) (r : Fin (threshold d₀) → ZMod (F.order d₀)) :=
      prob_zeroHash_real_at F parties iStar d₀ hi k r
        { secParam := n
          groupParameters := d₀
          corruptShares := (corrupt d₀).map fun l => (shareAt F d₀ k r l).val
          verificationKeys := (parties d₀).map fun i =>
            F.encode d₀ (shareAt F d₀ k r i • F.generator d₀) }
        rfl
    simp_rw [hterm, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hideal : thresholdPRFWordIdealGame F (fun _ => PMF.pure d₀) parties threshold corrupt
      (thresholdPRFZeroHashDistinguisher F iStar) n true =
      (F.order d₀ : ℝ≥0∞)⁻¹ * (F.order d₀ : ℝ≥0∞)⁻¹ := by
    simp only [thresholdPRFWordIdealGame, PMF.pure_bind, PMF.bind_apply]
    have hterm (k : ZMod (F.order d₀)) (r : Fin (threshold d₀) → ZMod (F.order d₀)) :=
      prob_zeroHash_ideal_at F parties corrupt iStar d₀ hi hi_not
        ((corrupt d₀).map fun l => (shareAt F d₀ k r l).val) (by simp)
        { secParam := n
          groupParameters := d₀
          corruptShares := (corrupt d₀).map fun l => (shareAt F d₀ k r l).val
          verificationKeys := (parties d₀).map fun i =>
            F.encode d₀ (shareAt F d₀ k r i • F.generator d₀) }
        rfl
    simp_rw [hterm, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hqpos : (0 : ℝ) < F.order d₀ := by exact_mod_cast (F.prime_order d₀).pos
  have hsub : ((F.order d₀ - 1 : ℕ) : ℝ) = (F.order d₀ : ℝ) - 1 := by
    rw [Nat.cast_sub (F.prime_order d₀).one_le, Nat.cast_one]
  have hle : (F.order d₀ : ℝ)⁻¹ * (F.order d₀ : ℝ)⁻¹ ≤ (F.order d₀ : ℝ)⁻¹ := by
    have hq1 : (1 : ℝ) ≤ F.order d₀ := by exact_mod_cast (F.prime_order d₀).one_le
    simpa [mul_one] using mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hq1) (by positivity)
  have h1 : (((F.order d₀ : ℝ≥0∞)⁻¹).toNNReal : ℝ) = (F.order d₀ : ℝ)⁻¹ := by simp
  have h2 : (((F.order d₀ : ℝ≥0∞)⁻¹ * (F.order d₀ : ℝ≥0∞)⁻¹).toNNReal : ℝ) =
      (F.order d₀ : ℝ)⁻¹ * (F.order d₀ : ℝ)⁻¹ := by simp
  rw [← NNReal.coe_inj, Game.coe_advantage, Game.succProbability, Game.succProbability, hreal,
    hideal, h1, h2, abs_of_nonneg (sub_nonneg.mpr hle)]
  simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast]
  rw [hsub]
  field_simp [hqpos.ne']

/-- **Asymptotic fixed-group refutation under valid corruptions**: for any fixed group `d₀` with
polynomial-time `iStar d₀ ∈ parties d₀` not congruent to any corrupt node, word-level threshold
DDH-PRF security cannot hold unconditionally without scaling `F.order d₀` (`advantage =
(F.order d₀ - 1) / (F.order d₀) ^ 2 > 0`). -/
theorem not_indistinguishable_thresholdPRFWord_of_fixedGroup
    (F : PrimeOrderGroupFamily) (d₀ : F.Desc)
    (parties corrupt : F.Desc → List ℕ) (threshold : F.Desc → ℕ) (iStar : F.Desc → ℕ)
    (hiStar : ComputableInPolyTime iStar F.encDesc encNat)
    (hi : iStar d₀ ∈ parties d₀)
    (hi_not :
      (iStar d₀ : ZMod (F.order d₀)) ∉ (corrupt d₀).map (Nat.cast : ℕ → ZMod (F.order d₀))) :
    ¬ Game.Indistinguishable
        (thresholdPRFWordRealGame F (fun _ => PMF.pure d₀) parties threshold corrupt)
        (thresholdPRFWordIdealGame F (fun _ => PMF.pure d₀) parties threshold corrupt)
        ThresholdPRFWordAdversary.IsOraclePPT := by
  intro hind
  have hneg := hind (thresholdPRFZeroHashDistinguisher F iStar)
    (isOraclePPT_thresholdPRFZeroHashDistinguisher F hiStar)
  have hsubpos : 0 < F.order d₀ - 1 := Nat.sub_pos_of_lt (F.prime_order d₀).one_lt
  have hpos : (0 : ℝ≥0) < ((F.order d₀ - 1 : ℕ) : ℝ≥0) / (F.order d₀ : ℝ≥0) ^ 2 :=
    div_pos (Nat.cast_pos.mpr hsubpos) (pow_pos (Nat.cast_pos.mpr (F.prime_order d₀).pos) 2)
  exact not_negligible_const hpos.ne' (hneg.congr fun n =>
    advantage_thresholdPRFWord_zeroHash_pure F d₀ parties corrupt threshold iStar n hi hi_not)

end Cslib.Crypto.Protocols.ThresholdPRF
