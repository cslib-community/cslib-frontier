/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.KOS15
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Concrete Security, Parameter Regimes, and Separations for `MPC.KOS15`

This module lifts the fixed-instance base-OT-hybrid consistency-check soundness bounds and exact
malicious-sender privacy simulation of `CslibFrontier/Crypto/Protocols/MPC/KOS15.lean` into
resource-indexed concrete security games (`Game.SuccWithin`, `Game.IndistinguishableWithin`),
analyzes non-trivial `< 1` field-size regimes and `Negligible` asymptotic decay, and provides
sharpness witnesses and negative breaks:

1. **Error surface, `< 1` regimes, and asymptotic decay (`kos15SoundnessError`):**
   * `kos15SoundnessError w q := (w : ℝ≥0) / q + ((2 : ℝ≥0)⁻¹) ^ w` characterizes the combined
     consistency-check and selective-failure error bound `w / |F| + 2 ^ (-w)`.
   * Exact `< 1` equivalence (`kos15SoundnessError_lt_one_iff`: `2 ^ w * w + q < 2 ^ w * q`),
     universal vacuity `≥ 1` at `1 ≤ q ≤ 2` (`kos15SoundnessError_ge_one_of_card_le_two`,
     covering `F = ZMod 2`), explicit `2 ^ s` / `BinaryField s` regime bounds
     (`kos15SoundnessError_pow_two_self`, `kos15SoundnessError_binaryField_self`,
     `kos15SoundnessError_le_inv_two_pow`), and asymptotic `Negligible` decay
     (`negligible_kos15SoundnessError_of_schedules`).
2. **Concrete selective-failure soundness (`kos15SelectiveFailureGame`):**
   * Randomized adversaries picking `(T, U, χ, xCheck, tCheck)` with at least `w n` bad columns
     pass `kos15Check` over uniform `Δ` with probability at most `((2 : ℝ≥0)⁻¹) ^ w n`
     (`kos15SelectiveFailure_succWithin`), recovering asymptotic indistinguishability from
     `PMF.pure false` when `n / c ≤ w n` (`kos15SelectiveFailure_indistinguishable`), and matched
     sharply by `kos15SelectiveFailureTightAdv` for all `w n ≤ κ n` over any nontrivial ring.
3. **Two-stage adaptive malicious-receiver soundness (`kos15MaliciousReceiverGame`,
   `kos15HonestTCheckGame`):**
   * Interactive stateful randomized adversaries committing `(T, U)` before `(Δ, χ)` and
     responding with randomized `(xCheck, tCheck)` after observing `χ` achieve concrete
     `Game.SuccWithin` error `kos15SoundnessError (w n) (Fintype.card (F n))`
     (`kos15MaliciousReceiver_succWithin`), dropping to `(Fintype.card (F n) : ℝ≥0)⁻¹` when
     `t_check` is constrained to honest `kos15CheckTags χ T` and `Δ n` touches two inconsistent
     columns (`kos15HonestTCheck_succWithin`).
   * Asymptotic recovery (`kos15MaliciousReceiver_indistinguishable`,
     `kos15HonestTCheck_indistinguishable`) alongside tight breaks: `kos15MultiColCheatAdv` attains
     `(Fintype.card (F n) : ℝ≥0)⁻¹ + ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) / ((Fintype.card (F n)
     : ℝ≥0) * 2 ^ w n)` in `kos15MaliciousReceiverGame` (strictly exceeding `|F n|⁻¹` at
     `w n = 1`) and `1` under fixed challenge `χ = 0` (`kos15ZeroChallengeGame`), while
     `kos15HonestTCheckTightAdv` attains exact `|F n|⁻¹` (`1` when `Δ = fun _ => false`).
4. **Malicious-sender privacy and no-padding separation (`kos15SenderRealGame`,
   `kos15SenderSimGame`, `kos15NoPadSenderRealGame`):**
   * Stateful malicious senders holding randomized key `Δ`, adaptive `advChi`, and randomized
     distinguisher obtain exact `0`-error simulation (`kos15Sender_indistinguishableWithin`) and
     `0`-error input privacy (`kos15SenderInputPrivacy_indistinguishableWithin`) over arbitrary
     `{Resource, Within}`.
   * Dropping the uniform padding coordinate (`kos15NoPadSenderRealGame`, `x_pad := 0`) yields
     exact advantage `1 - (Fintype.card (F n) : ℝ≥0)⁻¹` against `kos15SenderSimGame` and exact
     advantage `1` input separation (`advantage_kos15NoPadSenderRealGame_eq_one`).

## Scope and model boundaries

* **Column-wise field-VOLE base-OT hybrid:** Inherits the `F`-valued column model with binary
  `Δ : Fin κ → Bool` from `CslibFrontier/Crypto/Protocols/MPC/KOS15.lean` (as opposed to the binary
  base-OT matrix + extension-field variant in [KellerOrsiniScholl2015]) without UC composition
  or an output-phase correlation-robustness game (see `MPC/IKNP` for semi-honest binary CR).
* **Arbitrary `{Resource, Within}` bounds:** All positive `Game.SuccWithin` and
  `Game.IndistinguishableWithin` statements hold unconditionally against arbitrary (including
  unbounded) base-OT-hybrid adversaries.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.kos15SoundnessError`: combined consistency and selective-failure
  concrete error surface `w / q + 2 ^ (-w)`.
* `Cslib.Crypto.Protocols.MPC.KOS15SelectiveFailureChoice`,
  `Cslib.Crypto.Protocols.MPC.kos15SelectiveFailureGame`,
  `Cslib.Crypto.Protocols.MPC.kos15SelectiveFailureTightAdv`: selective-failure game and exact
  tightness adversary.
* `Cslib.Crypto.Protocols.MPC.KOS15ReceiverAdv`,
  `Cslib.Crypto.Protocols.MPC.KOS15EveryRefDisagrees`,
  `Cslib.Crypto.Protocols.MPC.kos15MaliciousReceiverGame`,
  `Cslib.Crypto.Protocols.MPC.kos15MultiColCheatAdv`,
  `Cslib.Crypto.Protocols.MPC.kos15ZeroChallengeGame`,
  `Cslib.Crypto.Protocols.MPC.KOS15HonestTCheckAdv`,
  `Cslib.Crypto.Protocols.MPC.kos15HonestTCheckGame`,
  `Cslib.Crypto.Protocols.MPC.kos15HonestTCheckTightAdv`: adaptive malicious-receiver games and
  breaks.
* `Cslib.Crypto.Protocols.MPC.KOS15SenderAdv`,
  `Cslib.Crypto.Protocols.MPC.kos15SenderRealGame`,
  `Cslib.Crypto.Protocols.MPC.kos15SenderSimGame`,
  `Cslib.Crypto.Protocols.MPC.kos15NoPadSenderRealView`,
  `Cslib.Crypto.Protocols.MPC.kos15NoPadSenderRealGame`,
  `Cslib.Crypto.Protocols.MPC.kos15NoPadSimDistAdv`,
  `Cslib.Crypto.Protocols.MPC.kos15NoPadInputSepAdv`: malicious-sender simulation, no-padding
  variant, and separation distinguishers.

## Main results

* `Cslib.Crypto.Protocols.MPC.kos15SoundnessError_ge_one_of_card_le_two`,
  `Cslib.Crypto.Protocols.MPC.kos15SoundnessError_lt_one_iff`,
  `Cslib.Crypto.Protocols.MPC.kos15SoundnessError_pow_two_self`,
  `Cslib.Crypto.Protocols.MPC.kos15SoundnessError_pow_two_self_lt_one`,
  `Cslib.Crypto.Protocols.MPC.kos15SoundnessError_binaryField_self`,
  `Cslib.Crypto.Protocols.MPC.kos15SoundnessError_le_inv_two_pow`,
  `Cslib.Crypto.Protocols.MPC.negligible_kos15SoundnessError_of_schedules`: regime analysis and
  negligibility criteria.
* `Cslib.Crypto.Protocols.MPC.kos15SelectiveFailure_succWithin`,
  `Cslib.Crypto.Protocols.MPC.kos15SelectiveFailure_indistinguishable`,
  `Cslib.Crypto.Protocols.MPC.succProbability_kos15SelectiveFailureGame_tight`,
  `Cslib.Crypto.Protocols.MPC.not_kos15SelectiveFailure_succWithin_lt`: selective-failure bound,
  asymptotic recovery, and tightness refutation.
* `Cslib.Crypto.Protocols.MPC.kos15MaliciousReceiver_succWithin`,
  `Cslib.Crypto.Protocols.MPC.kos15MaliciousReceiver_indistinguishable`,
  `Cslib.Crypto.Protocols.MPC.succProbability_kos15MaliciousReceiverGame_cheat`,
  `Cslib.Crypto.Protocols.MPC.not_kos15MaliciousReceiver_succWithin_lt`,
  `Cslib.Crypto.Protocols.MPC.not_kos15MaliciousReceiver_succWithin_inv_lt`,
  `Cslib.Crypto.Protocols.MPC.succProbability_kos15ZeroChallengeGame_cheat_eq_one`,
  `Cslib.Crypto.Protocols.MPC.kos15HonestTCheck_succWithin`,
  `Cslib.Crypto.Protocols.MPC.kos15HonestTCheck_indistinguishable`,
  `Cslib.Crypto.Protocols.MPC.succProbability_kos15HonestTCheckGame_tight`,
  `Cslib.Crypto.Protocols.MPC.not_kos15HonestTCheck_succWithin_lt`,
  `Cslib.Crypto.Protocols.MPC.succProbability_kos15Check_falseDelta_eq_one`: adaptive receiver
  soundness bounds, asymptotics, and breaks.
* `Cslib.Crypto.Protocols.MPC.kos15Sender_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.kos15SenderInputPrivacy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.kos15Sender_indistinguishable`,
  `Cslib.Crypto.Protocols.MPC.advantage_kos15NoPadSenderRealSim_eq`,
  `Cslib.Crypto.Protocols.MPC.not_kos15NoPadSenderSim_lt`,
  `Cslib.Crypto.Protocols.MPC.advantage_kos15NoPadSenderRealGame_eq_one`,
  `Cslib.Crypto.Protocols.MPC.not_kos15NoPadSenderInputPrivacy_lt`: malicious-sender privacy and
  no-padding breaks.

## References

* [M. Keller, E. Orsini, P. Scholl, *Actively Secure OT Extension with Optimal
  Overhead*][KellerOrsiniScholl2015], CRYPTO 2015, LNCS 9215, pp. 724–741.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Finset Cslib Cslib.Crypto Cslib.Probability Cslib.ProbComp
open scoped BigOperators ENNReal NNReal

/-! ### 1. Error surface, `< 1` parameter regimes, and asymptotic decay -/

section ErrorRegimes

/-- Concrete consistency-check and selective-failure soundness bound `w / q + 2 ^ (-w)`. -/
@[expose] noncomputable def kos15SoundnessError (w q : ℕ) : ℝ≥0 :=
  (w : ℝ≥0) / (q : ℝ≥0) + ((2 : ℝ≥0)⁻¹) ^ w

/-- For `1 ≤ q ≤ 2` (in particular `F = ZMod 2`), `kos15SoundnessError w q ≥ 1` for every `w : ℕ`:
the concrete consistency soundness bound is vacuous over `𝔽₂`. -/
theorem kos15SoundnessError_ge_one_of_card_le_two (w : ℕ) {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    1 ≤ kos15SoundnessError w q := by
  have hq : q = 1 ∨ q = 2 := by omega
  rcases hq with rfl | rfl
  · rcases w with _ | w
    · simp [kos15SoundnessError]
    · calc (1 : ℝ≥0) ≤ ((w + 1 : ℕ) : ℝ≥0) / (1 : ℝ≥0) := by simp
        _ ≤ kos15SoundnessError (w + 1) 1 := by simp [kos15SoundnessError]
  · rcases w with _ | _ | w
    · simp [kos15SoundnessError]
    · norm_num [kos15SoundnessError]
    · have h1 : (1 : ℝ≥0) ≤ ((w + 2 : ℕ) : ℝ≥0) / (2 : ℝ≥0) := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast (by omega : 1 * 2 ≤ w + 2)
      exact h1.trans le_self_add

/-- Exact integer characterization of the non-trivial `< 1` regime for `0 < q`:
`kos15SoundnessError w q < 1 ↔ 2 ^ w * w + q < 2 ^ w * q`. -/
theorem kos15SoundnessError_lt_one_iff (w : ℕ) {q : ℕ} (hq : 0 < q) :
    kos15SoundnessError w q < 1 ↔ 2 ^ w * w + q < 2 ^ w * q := by
  have hden : (0 : ℝ) < (q : ℝ) * (2 : ℝ) ^ w := by
    exact_mod_cast Nat.mul_pos hq (pow_pos (by decide : 0 < 2) w)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have h20 : (2 : ℝ) ^ w ≠ 0 := by positivity
  rw [← NNReal.coe_lt_coe, NNReal.coe_one, kos15SoundnessError]
  push_cast
  have hrew : (w : ℝ) / (q : ℝ) + (2⁻¹ : ℝ) ^ w =
      ((2 ^ w * w + q : ℕ) : ℝ) / ((q : ℝ) * (2 : ℝ) ^ w) := by
    push_cast
    rw [inv_pow]
    field_simp [hq0, h20]
  rw [hrew, div_lt_one hden, ← @Nat.cast_lt ℝ, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, mul_comm (q : ℝ) ((2 : ℝ) ^ w)]

/-- Along `w = s`, `q = 2 ^ s`, the soundness bound simplifies to `(s + 1) / 2 ^ s`. -/
theorem kos15SoundnessError_pow_two_self (s : ℕ) :
    kos15SoundnessError s (2 ^ s) = ((s : ℝ≥0) + 1) / (2 : ℝ≥0) ^ s := by
  simp only [kos15SoundnessError, div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  ring

/-- Over a field of size `2 ^ s`, setting `w = s` yields a non-trivial `< 1` bound for all `2 ≤ s`.
-/
theorem kos15SoundnessError_pow_two_self_lt_one {s : ℕ} (hs : 2 ≤ s) :
    kos15SoundnessError s (2 ^ s) < 1 := by
  rw [kos15SoundnessError_pow_two_self, div_lt_one (by positivity)]
  have hlt : s + 1 < 2 ^ s := by
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hk4 : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      rw [pow_succ]
      omega
  exact_mod_cast hlt

/-- Explicit `BinaryField s` specialization (`2 ≤ s`): `(s + 1) / 2 ^ s < 1`. -/
theorem kos15SoundnessError_binaryField_self {s : ℕ} (hs : 2 ≤ s) :
    kos15SoundnessError s (Fintype.card (BinaryField s)) = ((s : ℝ≥0) + 1) / (2 : ℝ≥0) ^ s ∧
      kos15SoundnessError s (Fintype.card (BinaryField s)) < 1 := by
  rw [BinaryField.card (by omega)]
  exact ⟨kos15SoundnessError_pow_two_self s, kos15SoundnessError_pow_two_self_lt_one hs⟩

/-- **Concrete `σ`-bit security regime:** whenever `σ + 1 ≤ w` and `w * 2 ^ (σ + 1) ≤ q`,
`kos15SoundnessError w q ≤ (2 : ℝ≥0)⁻¹ ^ σ`. -/
theorem kos15SoundnessError_le_inv_two_pow {σ w q : ℕ}
    (hw : σ + 1 ≤ w) (hq : w * 2 ^ (σ + 1) ≤ q) :
    kos15SoundnessError w q ≤ ((2 : ℝ≥0)⁻¹) ^ σ := by
  have hqpos : 0 < q := lt_of_lt_of_le (Nat.mul_pos (by omega) (by positivity)) hq
  have hterm1 : (w : ℝ≥0) / (q : ℝ≥0) ≤ ((2 : ℝ≥0)⁻¹) ^ (σ + 1) := by
    rw [inv_pow, div_le_iff₀ (Nat.cast_pos.mpr hqpos), inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    exact_mod_cast hq
  have hterm2 : ((2 : ℝ≥0)⁻¹) ^ w ≤ ((2 : ℝ≥0)⁻¹) ^ (σ + 1) :=
    pow_le_pow_of_le_one zero_le (by norm_num) hw
  have hsum : ((2 : ℝ≥0)⁻¹) ^ (σ + 1) + ((2 : ℝ≥0)⁻¹) ^ (σ + 1) = ((2 : ℝ≥0)⁻¹) ^ σ := by
    apply NNReal.eq
    push_cast
    rw [pow_succ']
    ring
  calc kos15SoundnessError w q
      ≤ ((2 : ℝ≥0)⁻¹) ^ (σ + 1) + ((2 : ℝ≥0)⁻¹) ^ (σ + 1) := add_le_add hterm1 hterm2
    _ = ((2 : ℝ≥0)⁻¹) ^ σ := hsum

/-- **Asymptotic regime criterion:** polynomial `w` with linear/fraction growth `n / c ≤ w n` and
exponential field growth `2 ^ (n / d) ≤ q n` yields
`Negligible (fun n => kos15SoundnessError (w n) (q n))`. -/
theorem negligible_kos15SoundnessError_of_schedules {w q : ℕ → ℕ} {c d : ℕ}
    (hwPoly : PolynomiallyBounded w) (hc : 0 < c) (hw : ∀ᶠ n in Filter.atTop, n / c ≤ w n)
    (hd : 0 < d) (hq : ∀ᶠ n in Filter.atTop, 2 ^ (n / d) ≤ q n) :
    Negligible (fun n => kos15SoundnessError (w n) (q n)) := by
  have hhalf : ((2 : ℝ≥0)⁻¹) < 1 := by norm_num
  have hdivC : Negligible (fun n => ((2 : ℝ≥0)⁻¹) ^ (n / c)) :=
    (negligible_geometric hhalf).div_const hc
  have hdivD : Negligible (fun n => (w n : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ (n / d)) := by
    simpa [mul_comm] using
      ((negligible_geometric hhalf).div_const hd).polynomiallyBounded_mul hwPoly
  refine negligible_of_eventually_le (hdivD.add hdivC) ?_
  filter_upwards [hw, hq] with n hwn hqn
  have hqpos : (0 : ℝ≥0) < (q n : ℝ≥0) := by
    exact_mod_cast lt_of_lt_of_le (by positivity : 0 < 2 ^ (n / d)) hqn
  have h1 : (w n : ℝ≥0) / (q n : ℝ≥0) ≤ (w n : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ (n / d) := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [inv_pow, inv_le_inv₀ hqpos (by positivity)]
    exact_mod_cast hqn
  have h2 : ((2 : ℝ≥0)⁻¹) ^ w n ≤ ((2 : ℝ≥0)⁻¹) ^ (n / c) :=
    pow_le_pow_of_le_one zero_le (by norm_num) hwn
  exact add_le_add h1 h2

end ErrorRegimes

/-! ### 2. Selective-failure game, bound, asymptotics, and tightness -/

section SelectiveFailure

/-- Malicious-receiver choice `(T, U, χ, xCheck, tCheck)` for the selective-failure game. -/
structure KOS15SelectiveFailureChoice (m κ : ℕ) (F : Type) where
  /-- Receiver's first base-OT matrix `T`. -/
  T : Fin κ → Fin (m + 1) → F
  /-- Receiver's second base-OT matrix `U`. -/
  U : Fin κ → Fin (m + 1) → F
  /-- Consistency challenge vector `χ`. -/
  chi : Fin m → F
  /-- Reported scalar check value `x_check`. -/
  xCheck : F
  /-- Reported check tag vector `t_check`. -/
  tCheck : Fin κ → F

/-- Concrete selective-failure game against uniform `Δ : Fin (κ n) → Bool`: adversary `A n`
samples `(T, U, χ, xCheck, tCheck)` before `Δ` and wins iff at least `w n` columns are bad yet
`kos15Check` passes. -/
@[expose] noncomputable def kos15SelectiveFailureGame (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)] [∀ n, DecidableEq (F n)]
    (A : ∀ n, ProbComp (KOS15SelectiveFailureChoice (m n) (κ n) (F n))) (n : ℕ) : Game :=
  ProbComp.eval do
    let c ← A n
    let Δ ← ProbComp.uniform (Fin (κ n) → Bool)
    return decide
      (w n ≤ (kos15BadCols (kos15ColDiff c.T c.U) c.chi c.xCheck).card ∧
        kos15Check Δ (kos15SenderMatrix Δ c.T c.U) c.chi c.xCheck c.tCheck)

/-- **Concrete selective-failure bound (`Game.SuccWithin`):** over arbitrary `{Resource, Within}`,
every adversary succeeds in `kos15SelectiveFailureGame` with probability at most `(2⁻¹) ^ w n`. -/
theorem kos15SelectiveFailure_succWithin {Resource : Type*} (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)] [∀ n, DecidableEq (F n)]
    (Within : ℕ → Resource →
      (∀ n, ProbComp (KOS15SelectiveFailureChoice (m n) (κ n) (F n))) → Prop) :
    Game.SuccWithin (kos15SelectiveFailureGame m κ w F) Within
      (fun n _ => ((2 : ℝ≥0)⁻¹) ^ w n) := by
  intro n _ A _
  classical
  have hle : (kos15SelectiveFailureGame m κ w F A n) true ≤
      ((((2 : ℝ≥0)⁻¹) ^ w n : ℝ≥0) : ℝ≥0∞) := by
    simp only [kos15SelectiveFailureGame, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    apply Cslib.Probability.PMF.bind_apply_le_on_support
    intro c _
    by_cases hbad : w n ≤ (kos15BadCols (kos15ColDiff c.T c.U) c.chi c.xCheck).card
    · have hreal : ((PMF.uniformOfFintype (Fin (κ n) → Bool)).toOuterMeasure
          {Δ | kos15Check Δ (kos15SenderMatrix Δ c.T c.U) c.chi c.xCheck c.tCheck}).toReal ≤
          (2 : ℝ) ^ (-(w n : ℤ)) :=
        (kos15_selectiveFailure_bound c.T c.U c.chi c.xCheck c.tCheck).trans
          (zpow_le_zpow_right₀ (by norm_num) (by omega))
      have houter :
          (PMF.uniformOfFintype (Fin (κ n) → Bool)).toOuterMeasure
              {Δ | kos15Check Δ (kos15SenderMatrix Δ c.T c.U) c.chi c.xCheck c.tCheck} ≤
            ENNReal.ofReal ((2 : ℝ) ^ (-(w n : ℤ))) :=
        (ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (by positivity)).mpr hreal
      have heq :
          ((PMF.uniformOfFintype (Fin (κ n) → Bool)).bind fun Δ =>
            PMF.pure (decide (w n ≤ (kos15BadCols (kos15ColDiff c.T c.U) c.chi c.xCheck).card ∧
              kos15Check Δ (kos15SenderMatrix Δ c.T c.U) c.chi c.xCheck c.tCheck))) true =
            (PMF.uniformOfFintype (Fin (κ n) → Bool)).toOuterMeasure
              {Δ | kos15Check Δ (kos15SenderMatrix Δ c.T c.U) c.chi c.xCheck c.tCheck} := by
        change ((PMF.uniformOfFintype (Fin (κ n) → Bool)).map fun Δ =>
            decide (w n ≤ (kos15BadCols (kos15ColDiff c.T c.U) c.chi c.xCheck).card ∧
              kos15Check Δ (kos15SenderMatrix Δ c.T c.U) c.chi c.xCheck c.tCheck)) true = _
        rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
        congr 1; ext Δ; simp [hbad]
      rw [heq]
      refine houter.trans_eq ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      rw [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat, zpow_neg, zpow_natCast, inv_pow]
    · simp only [hbad, false_and, decide_false, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false,
        ↓reduceIte, zero_le]
  ennreal_to_nnreal [Game.succProbability] using hle

/-- **Asymptotic selective-failure security:** when `n / c ≤ w n` eventually (`0 < c`),
`kos15SelectiveFailureGame` is indistinguishable from `PMF.pure false` for every `Admissible`. -/
theorem kos15SelectiveFailure_indistinguishable {m κ w : ℕ → ℕ} {F : ℕ → Type}
    [∀ n, Ring (F n)] [∀ n, DecidableEq (F n)]
    {Admissible : (∀ n, ProbComp (KOS15SelectiveFailureChoice (m n) (κ n) (F n))) → Prop}
    {c : ℕ} (hc : 0 < c) (hw : ∀ᶠ n in Filter.atTop, n / c ≤ w n) :
    Game.Indistinguishable (kos15SelectiveFailureGame m κ w F) (fun _ _ => PMF.pure false)
      Admissible := by
  refine Game.Indistinguishable.of_negligible_succProbability fun A _ => ?_
  have hneg : Negligible (fun n => ((2 : ℝ≥0)⁻¹) ^ w n) :=
    negligible_of_eventually_le
      ((negligible_geometric (by norm_num : (2 : ℝ≥0)⁻¹ < 1)).div_const hc)
      (hw.mono fun n hn => pow_le_pow_of_le_one zero_le (by norm_num) hn)
  exact negligible_of_le hneg fun n =>
    kos15SelectiveFailure_succWithin m κ w F (fun _ _ _ => True) n () A trivial

private lemma card_filter_lt_eq {κ w : ℕ} (hw : w ≤ κ) :
    (Finset.univ.filter fun i : Fin κ => i.val < w).card = w := by
  have heq : (Finset.univ.filter fun i : Fin κ => i.val < w) =
      Finset.univ.image (Fin.castLE hw) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
  rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hw), Finset.card_univ,
    Fintype.card_fin]

private lemma card_filter_forall_lt_false {κ w : ℕ} (hw : w ≤ κ) :
    (Finset.univ.filter fun Δ : Fin κ → Bool => ∀ i : Fin κ, i.val < w → Δ i = false).card =
      2 ^ (κ - w) := by
  let S := {Δ : Fin κ → Bool // ∀ i : Fin κ, i.val < w → Δ i = false}
  let R := {i : Fin κ // ¬ i.val < w} → Bool
  let e : S ≃ R :=
    { toFun := fun Δ i => Δ.val i.val
      invFun := fun f => ⟨fun i => if hi : i.val < w then false else f ⟨i, hi⟩,
        fun i hi => by simp [hi]⟩
      left_inv := fun Δ => Subtype.ext <| funext fun i => by
        by_cases hi : i.val < w
        · simp [hi, Δ.property i hi]
        · simp [hi]
      right_inv := fun f => funext fun ⟨i, hi⟩ => by simp [hi] }
  have hS :
      (Finset.univ.filter fun Δ : Fin κ → Bool => ∀ i : Fin κ, i.val < w → Δ i = false).card =
        Fintype.card S :=
    (Fintype.card_subtype _).symm
  have hc : Fintype.card {x : Fin κ // x.val < w} = w := by
    simpa [Fintype.card_subtype] using card_filter_lt_eq hw
  rw [hS, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl, Fintype.card_fin, hc]

/-- Explicit deterministic cheating strategy placing `1` in the padding slot `Fin.last (m n)` of
the first `w n` columns, leaving `xCheck = 0`, `tCheck = 0`, and `χ = 0`. -/
@[expose] def kos15SelectiveFailureTightAdv (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Zero (F n)] [∀ n, One (F n)] :
    ∀ n, ProbComp (KOS15SelectiveFailureChoice (m n) (κ n) (F n)) := fun n =>
  pure
    { T := 0
      U := fun i k => if i.val < w n ∧ k = Fin.last (m n) then 1 else 0
      chi := 0
      xCheck := 0
      tCheck := 0 }

private lemma kos15SelectiveFailureTight_check_iff {m κ w : ℕ} {F : Type}
    [Ring F] [Nontrivial F] (Δ : Fin κ → Bool) :
    let U₀ : Fin κ → Fin (m + 1) → F :=
      fun i k => if i.val < w ∧ k = Fin.last m then 1 else 0
    kos15Check Δ (kos15SenderMatrix Δ 0 U₀) 0 0 0 ↔ ∀ i : Fin κ, i.val < w → Δ i = false := by
  intro U₀
  refine ⟨fun h i hi => ?_, fun h i => ?_⟩
  · have hi0 := h i
    cases hΔ : Δ i
    · rfl
    · simp [kos15CheckTags, kos15SenderMatrix, kos15LinComb, U₀, hΔ, hi] at hi0
  · cases hΔ : Δ i
    · simp [kos15CheckTags, kos15SenderMatrix, kos15LinComb, hΔ]
    · have hnot : ¬ i.val < w := fun hlt => Bool.false_ne_true ((h i hlt).symm.trans hΔ)
      simp [kos15CheckTags, kos15SenderMatrix, kos15LinComb, U₀, hΔ, hnot]

/-- **Exact `((2 : ℝ≥0)⁻¹) ^ w n` tightness for selective failure:** when `w n ≤ κ n` and `F n`
is nontrivial, `kos15SelectiveFailureTightAdv` succeeds with exact probability
`((2 : ℝ≥0)⁻¹) ^ w n`. -/
theorem succProbability_kos15SelectiveFailureGame_tight (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)] [∀ n, Nontrivial (F n)] [∀ n, DecidableEq (F n)]
    {n : ℕ} (hw : w n ≤ κ n) :
    Game.succProbability
        (kos15SelectiveFailureGame m κ w F (kos15SelectiveFailureTightAdv m κ w F) n) =
      ((2 : ℝ≥0)⁻¹) ^ w n := by
  classical
  let U₀ : Fin (κ n) → Fin (m n + 1) → F n :=
    fun i k => if i.val < w n ∧ k = Fin.last (m n) then 1 else 0
  have hbadCard : (kos15BadCols (kos15ColDiff 0 U₀) (0 : Fin (m n) → F n) 0).card = w n := by
    have hcols : kos15BadCols (kos15ColDiff (0 : Fin (κ n) → Fin (m n + 1) → F n) U₀)
        (0 : Fin (m n) → F n) 0 = Finset.univ.filter fun i : Fin (κ n) => i.val < w n := by
      ext i; simp [kos15BadCols, kos15ColDiff, kos15LinComb, U₀]
    rw [hcols, card_filter_lt_eq hw]
  have hevent : (kos15SelectiveFailureGame m κ w F (kos15SelectiveFailureTightAdv m κ w F) n) true =
      ((((2 : ℝ≥0)⁻¹) ^ w n : ℝ≥0) : ℝ≥0∞) := by
    simp only [kos15SelectiveFailureGame, kos15SelectiveFailureTightAdv, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_uniform]
    have hfun : (fun Δ : Fin (κ n) → Bool =>
        decide (w n ≤ (kos15BadCols (kos15ColDiff 0 U₀) 0 0).card ∧
          kos15Check Δ (kos15SenderMatrix Δ 0 U₀) 0 0 0)) =
        fun Δ => decide (∀ i : Fin (κ n), i.val < w n → Δ i = false) := funext fun Δ =>
      decide_eq_decide.mpr (by
        simp only [hbadCard, le_refl, true_and]
        exact kos15SelectiveFailureTight_check_iff (m := m n) (κ := κ n) (w := w n) (F := F n) Δ)
    have hmap : ((PMF.uniformOfFintype (Fin (κ n) → Bool)).bind fun Δ =>
        PMF.pure (decide (w n ≤ (kos15BadCols (kos15ColDiff 0 U₀) 0 0).card ∧
          kos15Check Δ (kos15SenderMatrix Δ 0 U₀) 0 0 0))) =
        (PMF.uniformOfFintype (Fin (κ n) → Bool)).map
          fun Δ => decide (∀ i : Fin (κ n), i.val < w n → Δ i = false) :=
      congrArg (PMF.bind (PMF.uniformOfFintype (Fin (κ n) → Bool))) (funext fun Δ =>
        congrArg PMF.pure (congrFun hfun Δ))
    change ((PMF.uniformOfFintype (Fin (κ n) → Bool)).bind fun Δ =>
        PMF.pure (decide (w n ≤ (kos15BadCols (kos15ColDiff 0 U₀) 0 0).card ∧
          kos15Check Δ (kos15SenderMatrix Δ 0 U₀) 0 0 0))) true = _
    rw [hmap, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_uniformOfFintype]
    have hset : (Finset.univ.filter (· ∈ (fun Δ : Fin (κ n) → Bool =>
        decide (∀ i : Fin (κ n), i.val < w n → Δ i = false)) ⁻¹' {true})) =
        Finset.univ.filter
          (fun Δ : Fin (κ n) → Bool => ∀ i : Fin (κ n), i.val < w n → Δ i = false) := by
      ext Δ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
        Set.mem_singleton_iff, decide_eq_true_eq]
    rw [hset, card_filter_forall_lt_false hw, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    push_cast
    rw [← pow_sub_mul_pow (2 : ℝ≥0∞) hw,
      show (2 : ℝ≥0∞) ^ (κ n - w n) * 2 ^ w n = (2 : ℝ≥0∞) ^ w n * 2 ^ (κ n - w n) by ring,
      ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num))),
      mul_comm ((2 : ℝ≥0∞) ^ w n)⁻¹, ← mul_assoc,
      ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)), one_mul]
    simp only [ENNReal.inv_pow]
  ennreal_to_nnreal [Game.succProbability] using hevent

/-- **Selective-failure tightness refutation:** no `SuccWithin` bound strictly below
`((2 : ℝ≥0)⁻¹) ^ w n` can hold when `Within` admits `kos15SelectiveFailureTightAdv` at `n` and
`w n ≤ κ n`. -/
theorem not_kos15SelectiveFailure_succWithin_lt {Resource : Type*} (m κ w : ℕ → ℕ)
    (F : ℕ → Type) [∀ n, Ring (F n)] [∀ n, Nontrivial (F n)] [∀ n, DecidableEq (F n)]
    {Within : ℕ → Resource →
      (∀ n, ProbComp (KOS15SelectiveFailureChoice (m n) (κ n) (F n))) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hw : w n ≤ κ n) (hA : Within n res (kos15SelectiveFailureTightAdv m κ w F))
    (hε : ε n res < ((2 : ℝ≥0)⁻¹) ^ w n) :
    ¬ Game.SuccWithin (kos15SelectiveFailureGame m κ w F) Within ε :=
  Game.SuccWithin.not_of_lt n res _ hA (by
    rw [succProbability_kos15SelectiveFailureGame_tight m κ w F hw]
    exact hε)

end SelectiveFailure

/-! ### 3. Two-stage adaptive malicious-receiver soundness, asymptotics, and breaks -/

section MaliciousReceiver

/-- Shared second-stage maximization step: replacing a randomized response `resp χ : PMF R`
against a first-stage distribution `D : PMF Γ` by the pointwise best response `rMax χ` only
increases the true-acceptance probability. -/
private lemma uniform_bind_resp_le_max {χType R Γ : Type}
    [Fintype χType] [Nonempty χType] [Finite R] [Nonempty R]
    (D : PMF Γ) (resp : χType → PMF R) (P : Γ → χType → R → Bool) :
    ∃ rMax : χType → R,
      ((PMF.uniformOfFintype χType).bind fun χ =>
        (resp χ).bind fun r => D.map fun γ => P γ χ r) true ≤
      ((PMF.uniformOfFintype χType).bind fun χ => D.map fun γ => P γ χ (rMax χ)) true := by
  classical
  let : Fintype R := Fintype.ofFinite R
  let g : χType → R → ℝ≥0∞ := fun χ r => (D.map fun γ => P γ χ r) true
  let rMax : χType → R := fun χ =>
    (Finset.exists_max_image (Finset.univ : Finset R) (g χ) Finset.univ_nonempty).choose
  have hrMax : ∀ χ r, g χ r ≤ g χ (rMax χ) := fun χ r =>
    (Finset.exists_max_image (Finset.univ : Finset R) (g χ)
      Finset.univ_nonempty).choose_spec.2 r (Finset.mem_univ _)
  refine ⟨rMax, ?_⟩
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun χ => mul_le_mul_of_nonneg_left ?_ zero_le
  rw [PMF.bind_apply]
  calc ∑' r, (resp χ) r * g χ r
      ≤ ∑' r, (resp χ) r * g χ (rMax χ) :=
        tsum_le_tsum fun r => mul_le_mul_of_nonneg_left (hrMax χ r) zero_le
    _ = g χ (rMax χ) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Two-stage adaptive malicious-receiver adversary for KOS15 over `(m, κ, F)`. Stage 1 outputs
base-OT column inputs `(T, U)` and private state `st`; Stage 2 sees uniform challenge `χ` and
outputs randomized consistency-check values `(xCheck, tCheck)`. -/
structure KOS15ReceiverAdv (m κ : ℕ) (F : Type) where
  /-- Internal adversary state carried across the challenge message `χ`. -/
  State : Type
  /-- Stage 1 randomized commitment to `(T, U, st)`. -/
  commit : ProbComp ((Fin κ → Fin (m + 1) → F) × (Fin κ → Fin (m + 1) → F) × State)
  /-- Stage 2 adaptive randomized response `(xCheck, tCheck)` given `st` and `χ`. -/
  respond : State → (Fin m → F) → ProbComp (F × (Fin κ → F))

/-- Every candidate vector `x_ref : Fin m → F` disagrees on `Fin m` with at least `w` columns of
difference matrix `d`. -/
@[expose] def KOS15EveryRefDisagrees {m κ : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (d : Fin κ → Fin (m + 1) → F) : Prop :=
  ∀ x_ref : Fin m → F,
    w ≤ (Finset.univ.filter fun i : Fin κ => ∃ j : Fin m, d i j.castSucc ≠ x_ref j).card

open Classical in
/-- Two-stage adaptive malicious-receiver consistency soundness game: adversary `A n` commits
`(T, U)` before `(Δ, χ)` is drawn uniformly, sees `χ` and responds `(xCheck, tCheck)`, and wins
iff `KOS15EveryRefDisagrees (w n) (kos15ColDiff T U)` and `kos15Check` passes. -/
@[expose] noncomputable def kos15MaliciousReceiverGame (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (A : ∀ n, KOS15ReceiverAdv (m n) (κ n) (F n)) (n : ℕ) : Game :=
  ProbComp.eval do
    let ⟨T, U, st⟩ ← (A n).commit
    let p ← ProbComp.uniform ((Fin (κ n) → Bool) × (Fin (m n) → F n))
    let ⟨xCheck, tCheck⟩ ← (A n).respond st p.2
    return decide
      (KOS15EveryRefDisagrees (w n) (kos15ColDiff T U) ∧
        kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 xCheck tCheck)

open Classical in
private lemma kos15MaliciousReceiver_support_le {m κ w : ℕ} {F : Type}
    [Field F] [Fintype F] [DecidableEq F]
    {T U : Fin κ → Fin (m + 1) → F}
    (hdis : KOS15EveryRefDisagrees w (kos15ColDiff T U))
    (respond : (Fin m → F) → ProbComp (F × (Fin κ → F))) :
    ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).bind fun p =>
        (ProbComp.eval (respond p.2)).bind fun y =>
          PMF.pure (decide (KOS15EveryRefDisagrees w (kos15ColDiff T U) ∧
            kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 y.1 y.2))) true ≤
      ((kos15SoundnessError w (Fintype.card F) : ℝ≥0) : ℝ≥0∞) := by
  classical
  obtain ⟨yMax, hyMax⟩ := uniform_bind_resp_le_max (PMF.uniformOfFintype (Fin κ → Bool))
    (fun χ => ProbComp.eval (respond χ))
    (fun Δ χ y => decide (kos15Check Δ (kos15SenderMatrix Δ T U) χ y.1 y.2))
  have hcomm :
      ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).bind fun p =>
          (ProbComp.eval (respond p.2)).bind fun y =>
            PMF.pure (decide (KOS15EveryRefDisagrees w (kos15ColDiff T U) ∧
              kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 y.1 y.2))) true =
        ((PMF.uniformOfFintype (Fin m → F)).bind fun χ =>
          (ProbComp.eval (respond χ)).bind fun y =>
            (PMF.uniformOfFintype (Fin κ → Bool)).map fun Δ =>
              decide (kos15Check Δ (kos15SenderMatrix Δ T U) χ y.1 y.2)) true := by
    rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp_rw [PMF.bind_map, Function.comp_def, hdis, true_and]
    rw [PMF.bind_comm]
    congr 2; ext χ
    rw [PMF.bind_comm]
    rfl
  have hdet :
      ((PMF.uniformOfFintype (Fin m → F)).bind fun χ =>
          (PMF.uniformOfFintype (Fin κ → Bool)).map fun Δ =>
            decide (kos15Check Δ (kos15SenderMatrix Δ T U) χ (yMax χ).1 (yMax χ).2)) true =
        (PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).toOuterMeasure
          {p | kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (yMax p.2).1 (yMax p.2).2} := by
    have hmap :
        ((PMF.uniformOfFintype (Fin m → F)).bind fun χ =>
            (PMF.uniformOfFintype (Fin κ → Bool)).map fun Δ =>
              decide (kos15Check Δ (kos15SenderMatrix Δ T U) χ (yMax χ).1 (yMax χ).2)) =
          (PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).map fun p =>
            decide (kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2
              (yMax p.2).1 (yMax p.2).2) := by
      rw [← Probability.PMF.uniformOfFintype_prod, PMF.map, PMF.bind_bind]
      simp_rw [PMF.bind_map, Function.comp_def]
      rw [PMF.bind_comm]
      rfl
    rw [hmap, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1; ext p; simp
  have henn :
      (PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).toOuterMeasure
        {p | kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (yMax p.2).1 (yMax p.2).2} ≤
        ((kos15SoundnessError w (Fintype.card F) : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal,
      ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (NNReal.coe_nonneg _)]
    refine (kos15_maliciousReceiver_soundness_of_forall_disagree hdis
      (fun χ => (yMax χ).1) (fun χ => (yMax χ).2)).trans_eq ?_
    rw [kos15SoundnessError, NNReal.coe_add, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_inv,
      NNReal.coe_ofNat, NNReal.coe_natCast, NNReal.coe_natCast, zpow_neg, zpow_natCast, inv_pow]
  calc _ = _ := hcomm
    _ ≤ _ := hyMax
    _ = _ := hdet
    _ ≤ _ := henn

/-- **Concrete adaptive malicious-receiver soundness (`Game.SuccWithin`):** over arbitrary
`{Resource, Within}`, every stateful randomized two-stage adversary wins
`kos15MaliciousReceiverGame` with probability at most
`kos15SoundnessError (w n) (Fintype.card (F n))`. -/
theorem kos15MaliciousReceiver_succWithin {Resource : Type*} (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (Within : ℕ → Resource → (∀ n, KOS15ReceiverAdv (m n) (κ n) (F n)) → Prop) :
    Game.SuccWithin (kos15MaliciousReceiverGame m κ w F) Within
      (fun n _ => kos15SoundnessError (w n) (Fintype.card (F n))) := by
  intro n _ A _
  classical
  have hle : (kos15MaliciousReceiverGame m κ w F A n) true ≤
      ((kos15SoundnessError (w n) (Fintype.card (F n)) : ℝ≥0) : ℝ≥0∞) := by
    simp only [kos15MaliciousReceiverGame, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    apply Cslib.Probability.PMF.bind_apply_le_on_support
    intro ⟨T, U, st⟩ _
    by_cases hdis : KOS15EveryRefDisagrees (w n) (kos15ColDiff T U)
    · exact kos15MaliciousReceiver_support_le hdis ((A n).respond st)
    · simp only [hdis, false_and, decide_false, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false,
        ↓reduceIte, zero_le]
  ennreal_to_nnreal [Game.succProbability] using hle

/-- **Asymptotic malicious-receiver security:** under polynomial `w` with `n / c ≤ w n` and
exponential field size `2 ^ (n / d) ≤ Fintype.card (F n)`, `kos15MaliciousReceiverGame` is
asymptotically indistinguishable from `PMF.pure false` for every `Admissible`. -/
theorem kos15MaliciousReceiver_indistinguishable {m κ w : ℕ → ℕ} {F : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    {Admissible : (∀ n, KOS15ReceiverAdv (m n) (κ n) (F n)) → Prop}
    {c d : ℕ} (hwPoly : PolynomiallyBounded w) (hc : 0 < c)
    (hw : ∀ᶠ n in Filter.atTop, n / c ≤ w n)
    (hd : 0 < d) (hcard : ∀ᶠ n in Filter.atTop, 2 ^ (n / d) ≤ Fintype.card (F n)) :
    Game.Indistinguishable (kos15MaliciousReceiverGame m κ w F) (fun _ _ => PMF.pure false)
      Admissible := by
  refine Game.Indistinguishable.of_negligible_succProbability fun A _ => ?_
  have hneg := negligible_kos15SoundnessError_of_schedules hwPoly hc hw hd hcard
  exact negligible_of_le hneg fun n =>
    kos15MaliciousReceiver_succWithin m κ w F (fun _ _ _ => True) n () A trivial

/-- Multi-column cheating receiver committing `T = 0` and `U i = Pi.single 0 1` on `i < w n` and
`0` elsewhere, then replying `(xCheck, tCheck) = (0, 0)`. -/
@[expose] def kos15MultiColCheatAdv (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Zero (F n)] [∀ n, One (F n)] : ∀ n, KOS15ReceiverAdv (m n) (κ n) (F n) := fun n =>
  { State := Unit
    commit := pure (0, (fun i k => if i.val < w n ∧ k = 0 then 1 else 0), ())
    respond := fun _ _ => pure (0, 0) }

private lemma kos15MultiColCheat_disagrees {m κ w : ℕ} {F : Type}
    [Field F] [DecidableEq F] (hm : 1 ≤ m) (hw : 2 * w ≤ κ) :
    KOS15EveryRefDisagrees w
      (kos15ColDiff (0 : Fin κ → Fin (m + 1) → F)
        fun i k => if i.val < w ∧ k = 0 then 1 else 0) := by
  intro x_ref
  let j0 : Fin m := ⟨0, hm⟩
  by_cases hx0 : x_ref j0 = 0
  · refine (card_filter_lt_eq (κ := κ) (by omega : w ≤ κ)).symm.le.trans
      (Finset.card_le_card fun i hi => ?_)
    have hilt : i.val < w := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j0, ?_⟩⟩
    simp [kos15ColDiff, j0, Fin.castSucc_mk, hilt, hx0]
  · have hge : w ≤ (Finset.univ.filter fun i : Fin κ => ¬ i.val < w).card := by
      have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin κ)))
        (p := fun i => i.val < w)
      rw [Finset.card_univ, Fintype.card_fin, card_filter_lt_eq (by omega)] at hs
      omega
    refine hge.trans (Finset.card_le_card fun i hi => ?_)
    have hnlt : ¬ i.val < w := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j0, ?_⟩⟩
    simp [kos15ColDiff, j0, Fin.castSucc_mk, hnlt, Ne.symm hx0]

private lemma card_filter_chi_zero_eq {m : ℕ} {F : Type}
    [Fintype F] [Zero F] [DecidableEq F] (hm : 1 ≤ m) :
    (Finset.univ.filter fun χ : Fin m → F => χ ⟨0, hm⟩ = 0).card =
      Fintype.card F ^ (m - 1) := by
  let j0 : Fin m := ⟨0, hm⟩
  let e0 : {χ : Fin m → F // χ j0 = 0} ≃ ({j : Fin m // j ≠ j0} → F) :=
    { toFun := fun χ j => χ.val j.val
      invFun := fun f => ⟨fun j => if h : j = j0 then 0 else f ⟨j, h⟩, by simp⟩
      left_inv := fun χ => Subtype.ext <| funext fun j => by
        by_cases h : j = j0
        · subst h; simp [χ.property]
        · simp [h]
      right_inv := fun f => funext fun ⟨j, hj⟩ => by simp [hj] }
  rw [← Fintype.card_subtype, Fintype.card_congr e0, Fintype.card_fun,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]

private lemma card_filter_chi_zero_or_delta_false {m κ w : ℕ} {F : Type}
    [Fintype F] [Zero F] [DecidableEq F] (hm : 1 ≤ m) (hw : w ≤ κ) :
    (Finset.univ.filter fun p : (Fin κ → Bool) × (Fin m → F) =>
        p.2 ⟨0, hm⟩ = 0 ∨ ∀ i : Fin κ, i.val < w → p.1 i = false).card =
      2 ^ κ * Fintype.card F ^ (m - 1) +
        2 ^ (κ - w) * ((Fintype.card F - 1) * Fintype.card F ^ (m - 1)) := by
  let j0 : Fin m := ⟨0, hm⟩
  let A : Finset ((Fin κ → Bool) × (Fin m → F)) := Finset.univ.filter fun p => p.2 j0 = 0
  let B : Finset ((Fin κ → Bool) × (Fin m → F)) :=
    Finset.univ.filter fun p => p.2 j0 ≠ 0 ∧ ∀ i : Fin κ, i.val < w → p.1 i = false
  have hU : (Finset.univ.filter fun p : (Fin κ → Bool) × (Fin m → F) =>
      p.2 j0 = 0 ∨ ∀ i : Fin κ, i.val < w → p.1 i = false) = A ∪ B := by
    ext p; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hDisj : Disjoint A B := Finset.disjoint_left.mpr fun p hA hB =>
    (Finset.mem_filter.mp hB).2.1 (Finset.mem_filter.mp hA).2
  have hChi0 := card_filter_chi_zero_eq (F := F) hm
  have hChiNe : (Finset.univ.filter fun χ : Fin m → F => χ j0 ≠ 0).card =
      (Fintype.card F - 1) * Fintype.card F ^ (m - 1) := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → F)))
      (p := fun χ => χ j0 = 0)
    rw [hChi0, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hsplit
    have hpow : Fintype.card F ^ m = Fintype.card F * Fintype.card F ^ (m - 1) := by
      cases m with
      | zero => omega
      | succ k => simp [pow_succ']
    rw [hpow] at hsplit
    have hdiff : (Finset.univ.filter fun χ : Fin m → F => χ j0 ≠ 0).card =
        Fintype.card F * Fintype.card F ^ (m - 1) - Fintype.card F ^ (m - 1) :=
      Nat.eq_sub_of_add_eq' hsplit
    rw [hdiff, Nat.sub_mul, one_mul]
  have hA : A.card = 2 ^ κ * Fintype.card F ^ (m - 1) := by
    have hAp : A = Finset.univ ×ˢ (Finset.univ.filter fun χ : Fin m → F => χ j0 = 0) := by
      ext ⟨Δ, χ⟩; simp [A]
    rw [hAp, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, hChi0]
  have hB : B.card = 2 ^ (κ - w) * ((Fintype.card F - 1) * Fintype.card F ^ (m - 1)) := by
    have hBp : B =
        (Finset.univ.filter fun Δ : Fin κ → Bool => ∀ i : Fin κ, i.val < w → Δ i = false) ×ˢ
        (Finset.univ.filter fun χ : Fin m → F => χ j0 ≠ 0) := by
      ext ⟨Δ, χ⟩; simp [B, and_comm]
    rw [hBp, Finset.card_product, card_filter_forall_lt_false hw, hChiNe]
  rw [hU, Finset.card_union_of_disjoint hDisj, hA, hB]

private lemma kos15MultiColCheat_check_iff {m κ w : ℕ} {F : Type}
    [Field F] (hm : 1 ≤ m) (p : (Fin κ → Bool) × (Fin m → F)) :
    let U₀ : Fin κ → Fin (m + 1) → F := fun i k => if i.val < w ∧ k = 0 then 1 else 0
    kos15Check p.1 (kos15SenderMatrix p.1 0 U₀) p.2 0 0 ↔
      p.2 ⟨0, hm⟩ = 0 ∨ ∀ i : Fin κ, i.val < w → p.1 i = false := by
  intro U₀
  rcases p with ⟨Δ, χ⟩
  dsimp only
  have hlast : (Fin.last m : Fin (m + 1)) ≠ 0 := by
    intro heq
    have := congrArg Fin.val heq
    simp at this
    omega
  constructor
  · intro h
    by_cases hχ : χ ⟨0, hm⟩ = 0
    · exact Or.inl hχ
    · refine Or.inr fun i hi => ?_
      have hli := h i
      cases hΔ : Δ i
      · rfl
      · have h0 : kos15LinComb χ (U₀ i) = χ ⟨0, hm⟩ := by
          simp only [kos15LinComb, U₀, hi, true_and, hlast, ↓reduceIte, zero_add]
          rw [Finset.sum_eq_single ⟨0, hm⟩ (fun j _ hj => by
            have hjn : (j.castSucc : Fin (m + 1)) ≠ 0 := fun heq =>
              hj (Fin.ext (by simpa using congrArg Fin.val heq))
            simp [hjn]) (fun hmem => absurd (Finset.mem_univ _) hmem)]
          simp
        simp only [kos15CheckTags, kos15SenderMatrix, hΔ, ↓reduceIte, h0, add_zero] at hli
        exact absurd hli hχ
  · rintro (hχ | hΔf) i
    · cases hΔ : Δ i
      · simp [kos15CheckTags, kos15SenderMatrix, kos15LinComb, hΔ]
      · simp only [kos15CheckTags, kos15SenderMatrix, hΔ, ↓reduceIte, kos15LinComb, U₀, hlast,
          and_false, ↓reduceIte, zero_add, add_zero]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : (j.castSucc : Fin (m + 1)) = 0
        · have hj0 : j = ⟨0, hm⟩ := Fin.ext (by simpa using congrArg Fin.val hj)
          simp [hj0, hχ]
        · simp [hj]
    · cases hΔ : Δ i
      · simp [kos15CheckTags, kos15SenderMatrix, kos15LinComb, hΔ]
      · have hnot : ¬ i.val < w := fun hlt => Bool.false_ne_true ((hΔf i hlt).symm.trans hΔ)
        simp [kos15CheckTags, kos15SenderMatrix, kos15LinComb, U₀, hΔ, hnot]

private lemma kos15MultiColCheat_prob_arith {q m κ w : ℕ}
    (hq : 0 < q) (hm : 1 ≤ m) (hw : w ≤ κ) :
    ((2 ^ κ * q ^ (m - 1) + 2 ^ (κ - w) * ((q - 1) * q ^ (m - 1)) : ℕ) : ℝ≥0∞) *
        (((2 ^ κ * q ^ m : ℕ) : ℝ≥0∞))⁻¹ =
      (((q : ℝ≥0)⁻¹ + ((q - 1 : ℕ) : ℝ≥0) / ((q : ℝ≥0) * (2 : ℝ≥0) ^ w) : ℝ≥0) : ℝ≥0∞) := by
  have hm1 : q ^ m = q * q ^ (m - 1) := by
    cases m with
    | zero => omega
    | succ k => simp [pow_succ']
  rw [hm1, ← pow_sub_mul_pow 2 hw, ENNReal.coe_add, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hq.ne'),
    ENNReal.coe_div (mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne') (by positivity))]
  push_cast
  have hFne : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hFm1 : (q : ℝ≥0∞) ^ (m - 1) ≠ 0 := pow_ne_zero _ hFne
  have h2kw : (2 : ℝ≥0∞) ^ (κ - w) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2w : (2 : ℝ≥0∞) ^ w ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]
  congr 1
  · have hx0 : (2 : ℝ≥0∞) ^ (κ - w) * 2 ^ w * (q : ℝ≥0∞) ^ (m - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h2kw h2w) hFm1
    have hxTop : (2 : ℝ≥0∞) ^ (κ - w) * 2 ^ w * (q : ℝ≥0∞) ^ (m - 1) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
        (ENNReal.pow_ne_top (by norm_num))) (ENNReal.pow_ne_top (by simp))
    calc ((2 : ℝ≥0∞) ^ (κ - w) * 2 ^ w * (q : ℝ≥0∞) ^ (m - 1)) /
          ((2 : ℝ≥0∞) ^ (κ - w) * 2 ^ w * ((q : ℝ≥0∞) * (q : ℝ≥0∞) ^ (m - 1))) =
        (1 * ((2 : ℝ≥0∞) ^ (κ - w) * 2 ^ w * (q : ℝ≥0∞) ^ (m - 1))) /
          ((q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (κ - w) * 2 ^ w * (q : ℝ≥0∞) ^ (m - 1))) := by
          congr 1 <;> ring
      _ = 1 / (q : ℝ≥0∞) := ENNReal.mul_div_mul_right 1 _ hx0 hxTop
      _ = (q : ℝ≥0∞)⁻¹ := one_div _
  · have hy0 : (2 : ℝ≥0∞) ^ (κ - w) * (q : ℝ≥0∞) ^ (m - 1) ≠ 0 := mul_ne_zero h2kw hFm1
    have hyTop : (2 : ℝ≥0∞) ^ (κ - w) * (q : ℝ≥0∞) ^ (m - 1) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (ENNReal.pow_ne_top (by simp))
    calc ((2 : ℝ≥0∞) ^ (κ - w) * (((q : ℝ≥0∞) - 1) * (q : ℝ≥0∞) ^ (m - 1))) /
          ((2 : ℝ≥0∞) ^ (κ - w) * 2 ^ w * ((q : ℝ≥0∞) * (q : ℝ≥0∞) ^ (m - 1))) =
        (((q : ℝ≥0∞) - 1) * ((2 : ℝ≥0∞) ^ (κ - w) * (q : ℝ≥0∞) ^ (m - 1))) /
          (((q : ℝ≥0∞) * 2 ^ w) * ((2 : ℝ≥0∞) ^ (κ - w) * (q : ℝ≥0∞) ^ (m - 1))) := by
          congr 1 <;> ring
      _ = ((q : ℝ≥0∞) - 1) / ((q : ℝ≥0∞) * 2 ^ w) :=
        ENNReal.mul_div_mul_right _ _ hy0 hyTop

/-- **Explicit multi-column cheating lower bound (with dishonest `t_check = 0`):** whenever
`1 ≤ m n` and `2 * w n ≤ κ n`, `kos15MultiColCheatAdv` survives `kos15MaliciousReceiverGame` with
exact probability `|F n|⁻¹ + (|F n| - 1) / (|F n| * 2 ^ w n)`. -/
theorem succProbability_kos15MaliciousReceiverGame_cheat (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    {n : ℕ} (hm : 1 ≤ m n) (hw : 2 * w n ≤ κ n) :
    Game.succProbability
        (kos15MaliciousReceiverGame m κ w F (kos15MultiColCheatAdv m κ w F) n) =
      (Fintype.card (F n) : ℝ≥0)⁻¹ +
        ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) /
          ((Fintype.card (F n) : ℝ≥0) * (2 : ℝ≥0) ^ w n) := by
  classical
  let U₀ : Fin (κ n) → Fin (m n + 1) → F n := fun i k => if i.val < w n ∧ k = 0 then 1 else 0
  have hdis := kos15MultiColCheat_disagrees (F := F n) hm hw
  have hevent :
      (kos15MaliciousReceiverGame m κ w F (kos15MultiColCheatAdv m κ w F) n) true =
        (((Fintype.card (F n) : ℝ≥0)⁻¹ +
          ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) /
            ((Fintype.card (F n) : ℝ≥0) * (2 : ℝ≥0) ^ w n) : ℝ≥0) : ℝ≥0∞) := by
    simp only [kos15MaliciousReceiverGame, kos15MultiColCheatAdv, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_uniform]
    have hfun : (fun p : (Fin (κ n) → Bool) × (Fin (m n) → F n) =>
        decide (KOS15EveryRefDisagrees (w n) (kos15ColDiff 0 U₀) ∧
          kos15Check p.1 (kos15SenderMatrix p.1 0 U₀) p.2 0 0)) =
        fun p => decide (p.2 ⟨0, hm⟩ = 0 ∨ ∀ i : Fin (κ n), i.val < w n → p.1 i = false) :=
      funext fun p => decide_eq_decide.mpr (by
        rw [and_iff_right hdis]
        exact kos15MultiColCheat_check_iff hm p)
    have hmap :
        ((PMF.uniformOfFintype ((Fin (κ n) → Bool) × (Fin (m n) → F n))).bind fun p =>
          PMF.pure (decide (KOS15EveryRefDisagrees (w n) (kos15ColDiff 0 U₀) ∧
            kos15Check p.1 (kos15SenderMatrix p.1 0 U₀) p.2 0 0))) =
          (PMF.uniformOfFintype ((Fin (κ n) → Bool) × (Fin (m n) → F n))).map fun p =>
            decide (p.2 ⟨0, hm⟩ = 0 ∨ ∀ i : Fin (κ n), i.val < w n → p.1 i = false) :=
      congrArg (PMF.bind (PMF.uniformOfFintype _)) (funext fun p =>
        congrArg PMF.pure (congrFun hfun p))
    change ((PMF.uniformOfFintype ((Fin (κ n) → Bool) × (Fin (m n) → F n))).bind fun p =>
        PMF.pure (decide (KOS15EveryRefDisagrees (w n) (kos15ColDiff 0 U₀) ∧
          kos15Check p.1 (kos15SenderMatrix p.1 0 U₀) p.2 0 0))) true = _
    rw [hmap, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_uniformOfFintype]
    have hset :
        (Finset.univ.filter (· ∈ (fun p : (Fin (κ n) → Bool) × (Fin (m n) → F n) =>
          decide (p.2 ⟨0, hm⟩ = 0 ∨ ∀ i : Fin (κ n), i.val < w n → p.1 i = false)) ⁻¹' {true})) =
        Finset.univ.filter fun p : (Fin (κ n) → Bool) × (Fin (m n) → F n) =>
          p.2 ⟨0, hm⟩ = 0 ∨ ∀ i : Fin (κ n), i.val < w n → p.1 i = false := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
        Set.mem_singleton_iff, decide_eq_true_eq]
    rw [hset, card_filter_chi_zero_or_delta_false hm (by omega : w n ≤ κ n), Fintype.card_prod,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]
    exact kos15MultiColCheat_prob_arith Fintype.card_pos hm (by omega)
  ennreal_to_nnreal [Game.succProbability] using hevent

/-- **Concrete multi-column refutation:** no `SuccWithin` bound strictly below
`|F n|⁻¹ + (|F n| - 1) / (|F n| * 2 ^ w n)` can hold for `kos15MaliciousReceiverGame` when
`Within` admits `kos15MultiColCheatAdv`, `1 ≤ m n`, and `2 * w n ≤ κ n`. -/
theorem not_kos15MaliciousReceiver_succWithin_lt {Resource : Type*} (m κ w : ℕ → ℕ)
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    {Within : ℕ → Resource → (∀ n, KOS15ReceiverAdv (m n) (κ n) (F n)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hm : 1 ≤ m n) (hw : 2 * w n ≤ κ n)
    (hA : Within n res (kos15MultiColCheatAdv m κ w F))
    (hε : ε n res < (Fintype.card (F n) : ℝ≥0)⁻¹ +
      ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) / ((Fintype.card (F n) : ℝ≥0) * (2 : ℝ≥0) ^ w n)) :
    ¬ Game.SuccWithin (kos15MaliciousReceiverGame m κ w F) Within ε :=
  Game.SuccWithin.not_of_lt n res _ hA (by
    rw [succProbability_kos15MaliciousReceiverGame_cheat m κ w F hm hw]
    exact hε)

/-- **Dishonest-`t_check` separation against `|F n|⁻¹`:** at `w n = 1` (`2 ≤ κ n`, `1 ≤ m n`),
`kos15MultiColCheatAdv` strictly exceeds `(Fintype.card (F n) : ℝ≥0)⁻¹`, proving the `2 ^ (-w)`
selective-failure term is unavoidable without verifying `t_check`. -/
theorem not_kos15MaliciousReceiver_succWithin_inv_lt {Resource : Type*} (m κ : ℕ → ℕ)
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    {Within : ℕ → Resource → (∀ n, KOS15ReceiverAdv (m n) (κ n) (F n)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hm : 1 ≤ m n) (hκ : 2 ≤ κ n)
    (hA : Within n res (kos15MultiColCheatAdv m κ (fun _ => 1) F))
    (hε : ε n res ≤ (Fintype.card (F n) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (kos15MaliciousReceiverGame m κ (fun _ => 1) F) Within ε := by
  have h2 : 2 ≤ Fintype.card (F n) := Fintype.one_lt_card
  have hpos : (0 : ℝ≥0) < ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) /
      ((Fintype.card (F n) : ℝ≥0) * (2 : ℝ≥0) ^ 1) := by
    apply div_pos
    · exact_mod_cast (by omega : 0 < Fintype.card (F n) - 1)
    · positivity
  exact not_kos15MaliciousReceiver_succWithin_lt m κ (fun _ => 1) F hm (by simpa using hκ) hA
    (lt_of_le_of_lt hε (lt_add_of_pos_right _ hpos))

open Classical in
/-- Baseline game identical to `kos15MaliciousReceiverGame` except the challenge is fixed to `χ = 0`
instead of sampled uniformly from `Fin (m n) → F n`. -/
@[expose] noncomputable def kos15ZeroChallengeGame (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Field (F n)] [∀ n, DecidableEq (F n)]
    (A : ∀ n, KOS15ReceiverAdv (m n) (κ n) (F n)) (n : ℕ) : Game :=
  ProbComp.eval do
    let ⟨T, U, st⟩ ← (A n).commit
    let Δ ← ProbComp.uniform (Fin (κ n) → Bool)
    let ⟨xCheck, tCheck⟩ ← (A n).respond st 0
    return decide
      (KOS15EveryRefDisagrees (w n) (kos15ColDiff T U) ∧
        kos15Check Δ (kos15SenderMatrix Δ T U) 0 xCheck tCheck)

/-- **Random-challenge necessity (`χ = 0` collapse):** under fixed `χ = 0`, `kos15MultiColCheatAdv`
succeeds unconditionally with probability `1` whenever `1 ≤ m n` and `2 * w n ≤ κ n`. -/
theorem succProbability_kos15ZeroChallengeGame_cheat_eq_one (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Field (F n)] [∀ n, DecidableEq (F n)]
    {n : ℕ} (hm : 1 ≤ m n) (hw : 2 * w n ≤ κ n) :
    Game.succProbability
        (kos15ZeroChallengeGame m κ w F (kos15MultiColCheatAdv m κ w F) n) = 1 := by
  classical
  let U₀ : Fin (κ n) → Fin (m n + 1) → F n := fun i k => if i.val < w n ∧ k = 0 then 1 else 0
  have hdis := kos15MultiColCheat_disagrees (F := F n) hm hw
  have hlast : (Fin.last (m n) : Fin (m n + 1)) ≠ 0 := by
    intro heq
    have := congrArg Fin.val heq
    simp at this
    omega
  rw [Game.succProbability_eq_one_iff]
  simp only [kos15ZeroChallengeGame, kos15MultiColCheatAdv, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_uniform]
  trans (PMF.uniformOfFintype (Fin (κ n) → Bool)).bind fun _ => PMF.pure true
  · refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin (κ n) → Bool))) (funext fun Δ => ?_)
    refine congrArg PMF.pure (decide_eq_true ⟨hdis, fun i => ?_⟩)
    cases hΔ : Δ i <;> simp [kos15CheckTags, kos15SenderMatrix, kos15LinComb, hΔ, hlast]
  · exact PMF.bind_const _ _

/-- Two-stage adaptive malicious-receiver adversary restricted to honest check tags
`tCheck = kos15CheckTags χ T`. -/
structure KOS15HonestTCheckAdv (m κ : ℕ) (F : Type) where
  /-- Internal adversary state carried across the challenge message `χ`. -/
  State : Type
  /-- Stage 1 randomized commitment to `(T, U, st)`. -/
  commit : ProbComp ((Fin κ → Fin (m + 1) → F) × (Fin κ → Fin (m + 1) → F) × State)
  /-- Stage 2 adaptive randomized scalar choice `xCheck` given `st` and `χ`. -/
  respondX : State → (Fin m → F) → ProbComp F

open Classical in
/-- Concrete soundness game for `kos15_maliciousReceiver_soundness_honestTCheck`: fixed sender key
`Δ n`, randomized `(T, U)`, uniform `χ`, and honest check tags `kos15CheckTags χ T`; adversary
wins iff `Δ n` selects two inconsistent columns and `kos15Check` passes. -/
@[expose] noncomputable def kos15HonestTCheckGame (m κ : ℕ → ℕ) (F : ℕ → Type)
    (Δ : ∀ n, Fin (κ n) → Bool) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (A : ∀ n, KOS15HonestTCheckAdv (m n) (κ n) (F n)) (n : ℕ) : Game :=
  ProbComp.eval do
    let ⟨T, U, st⟩ ← (A n).commit
    let χ ← ProbComp.uniform (Fin (m n) → F n)
    let xCheck ← (A n).respondX st χ
    return decide
      ((∃ (i₁ i₂ : Fin (κ n)) (j₀ : Fin (m n)),
          Δ n i₁ = true ∧ Δ n i₂ = true ∧
          kos15ColDiff T U i₁ j₀.castSucc ≠ kos15ColDiff T U i₂ j₀.castSucc) ∧
        kos15Check (Δ n) (kos15SenderMatrix (Δ n) T U) χ xCheck (kos15CheckTags χ T))

open Classical in
private lemma kos15HonestTCheck_support_le {m κ : ℕ} {F : Type}
    [Field F] [Fintype F] [DecidableEq F]
    {Δ : Fin κ → Bool} {T U : Fin κ → Fin (m + 1) → F}
    {i₁ i₂ : Fin κ} {j₀ : Fin m}
    (hΔ₁ : Δ i₁ = true) (hΔ₂ : Δ i₂ = true)
    (hne : kos15ColDiff T U i₁ j₀.castSucc ≠ kos15ColDiff T U i₂ j₀.castSucc)
    (respondX : (Fin m → F) → ProbComp F) :
    ((PMF.uniformOfFintype (Fin m → F)).bind fun χ =>
        (ProbComp.eval (respondX χ)).bind fun x =>
          PMF.pure (decide ((∃ (i₁ i₂ : Fin κ) (j₀ : Fin m),
            Δ i₁ = true ∧ Δ i₂ = true ∧
            kos15ColDiff T U i₁ j₀.castSucc ≠ kos15ColDiff T U i₂ j₀.castSucc) ∧
            kos15Check Δ (kos15SenderMatrix Δ T U) χ x (kos15CheckTags χ T)))) true ≤
      (((Fintype.card F : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  classical
  have hcon : ∃ (a b : Fin κ) (j : Fin m),
      Δ a = true ∧ Δ b = true ∧ kos15ColDiff T U a j.castSucc ≠ kos15ColDiff T U b j.castSucc :=
    ⟨i₁, i₂, j₀, hΔ₁, hΔ₂, hne⟩
  obtain ⟨xMax, hxMax⟩ := uniform_bind_resp_le_max (PMF.pure ())
    (fun χ => ProbComp.eval (respondX χ))
    (fun _ χ x => decide (kos15Check Δ (kos15SenderMatrix Δ T U) χ x (kos15CheckTags χ T)))
  have hcomm :
      ((PMF.uniformOfFintype (Fin m → F)).bind fun χ =>
          (ProbComp.eval (respondX χ)).bind fun x =>
            PMF.pure (decide ((∃ (i₁ i₂ : Fin κ) (j₀ : Fin m),
              Δ i₁ = true ∧ Δ i₂ = true ∧
              kos15ColDiff T U i₁ j₀.castSucc ≠ kos15ColDiff T U i₂ j₀.castSucc) ∧
              kos15Check Δ (kos15SenderMatrix Δ T U) χ x (kos15CheckTags χ T)))) true =
        ((PMF.uniformOfFintype (Fin m → F)).bind fun χ =>
          (ProbComp.eval (respondX χ)).bind fun x =>
            (PMF.pure ()).map fun _ =>
              decide (kos15Check Δ (kos15SenderMatrix Δ T U) χ x (kos15CheckTags χ T))) true := by
    simp only [PMF.map, Function.comp_def, PMF.pure_bind]
    exact congrArg (fun f => ((PMF.uniformOfFintype (Fin m → F)).bind f) true)
      (funext fun χ => congrArg ((ProbComp.eval (respondX χ)).bind)
        (funext fun x => congrArg PMF.pure (decide_eq_decide.mpr (and_iff_right hcon))))
  have hdet :
      ((PMF.uniformOfFintype (Fin m → F)).bind fun χ =>
          (PMF.pure ()).map fun _ =>
            decide (kos15Check Δ (kos15SenderMatrix Δ T U) χ (xMax χ)
              (kos15CheckTags χ T))) true =
        (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
          {χ | kos15Check Δ (kos15SenderMatrix Δ T U) χ (xMax χ) (kos15CheckTags χ T)} := by
    have hmap :
        ((PMF.uniformOfFintype (Fin m → F)).bind fun χ =>
            (PMF.pure ()).map fun _ =>
              decide (kos15Check Δ (kos15SenderMatrix Δ T U) χ (xMax χ) (kos15CheckTags χ T))) =
          (PMF.uniformOfFintype (Fin m → F)).map fun χ =>
            decide (kos15Check Δ (kos15SenderMatrix Δ T U) χ (xMax χ) (kos15CheckTags χ T)) := by
      simp only [PMF.map, Function.comp_def, PMF.pure_bind]
    rw [hmap, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1; ext χ; simp
  have henn :
      (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
        {χ | kos15Check Δ (kos15SenderMatrix Δ T U) χ (xMax χ) (kos15CheckTags χ T)} ≤
        (((Fintype.card F : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal,
      ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (NNReal.coe_nonneg _)]
    exact (kos15_maliciousReceiver_soundness_honestTCheck hΔ₁ hΔ₂ hne xMax).trans_eq (by simp)
  calc _ = _ := hcomm
    _ ≤ _ := hxMax
    _ = _ := hdet
    _ ≤ _ := henn

/-- **Concrete honest-`t_check` soundness (`Game.SuccWithin`):** over arbitrary
`{Resource, Within}`, fixing honest check tags drops the bound to `(Fintype.card (F n) : ℝ≥0)⁻¹`.
-/
theorem kos15HonestTCheck_succWithin {Resource : Type*} (m κ : ℕ → ℕ) (F : ℕ → Type)
    (Δ : ∀ n, Fin (κ n) → Bool) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (Within : ℕ → Resource → (∀ n, KOS15HonestTCheckAdv (m n) (κ n) (F n)) → Prop) :
    Game.SuccWithin (kos15HonestTCheckGame m κ F Δ) Within
      (fun n _ => (Fintype.card (F n) : ℝ≥0)⁻¹) := by
  intro n _ A _
  classical
  have hle : (kos15HonestTCheckGame m κ F Δ A n) true ≤
      (((Fintype.card (F n) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    simp only [kos15HonestTCheckGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    apply Cslib.Probability.PMF.bind_apply_le_on_support
    intro ⟨T, U, st⟩ _
    by_cases hincon : ∃ (i₁ i₂ : Fin (κ n)) (j₀ : Fin (m n)),
        Δ n i₁ = true ∧ Δ n i₂ = true ∧
        kos15ColDiff T U i₁ j₀.castSucc ≠ kos15ColDiff T U i₂ j₀.castSucc
    · rcases hincon with ⟨i₁, i₂, j₀, hΔ₁, hΔ₂, hne⟩
      exact kos15HonestTCheck_support_le hΔ₁ hΔ₂ hne ((A n).respondX st)
    · simp only [hincon, false_and, decide_false, PMF.bind_const, PMF.pure_apply,
        Bool.true_eq_false, ↓reduceIte, zero_le]
  ennreal_to_nnreal [Game.succProbability] using hle

/-- **Asymptotic honest-`t_check` security:** when `2 ^ (n / d) ≤ Fintype.card (F n)` eventually
(`0 < d`), `kos15HonestTCheckGame` is indistinguishable from `PMF.pure false`. -/
theorem kos15HonestTCheck_indistinguishable {m κ : ℕ → ℕ} {F : ℕ → Type}
    (Δ : ∀ n, Fin (κ n) → Bool) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    {Admissible : (∀ n, KOS15HonestTCheckAdv (m n) (κ n) (F n)) → Prop}
    {d : ℕ} (hd : 0 < d) (hcard : ∀ᶠ n in Filter.atTop, 2 ^ (n / d) ≤ Fintype.card (F n)) :
    Game.Indistinguishable (kos15HonestTCheckGame m κ F Δ) (fun _ _ => PMF.pure false)
      Admissible := by
  refine Game.Indistinguishable.of_negligible_succProbability fun A _ => ?_
  have hneg : Negligible (fun n => (Fintype.card (F n) : ℝ≥0)⁻¹) := by
    refine negligible_of_eventually_le
      ((negligible_geometric (by norm_num : (2 : ℝ≥0)⁻¹ < 1)).div_const hd) ?_
    filter_upwards [hcard] with n hn
    have hqpos : (0 : ℝ≥0) < (Fintype.card (F n) : ℝ≥0) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [inv_pow, inv_le_inv₀ hqpos (by positivity)]
    exact_mod_cast hn
  exact negligible_of_le hneg fun n =>
    kos15HonestTCheck_succWithin m κ F Δ (fun _ _ _ => True) n () A trivial

/-- Honest-`t_check` tightness adversary placing `1` at `(i₁ n, 0)` in `U` and `0` elsewhere. -/
@[expose] def kos15HonestTCheckTightAdv (m κ : ℕ → ℕ) (F : ℕ → Type)
    (i₁ : ∀ n, Fin (κ n)) [∀ n, Zero (F n)] [∀ n, One (F n)] :
    ∀ n, KOS15HonestTCheckAdv (m n) (κ n) (F n) := fun n =>
  { State := Unit
    commit := pure (0, (fun i k => if i = i₁ n ∧ k = 0 then 1 else 0), ())
    respondX := fun _ _ => pure 0 }

private lemma kos15HonestTCheckTight_check_iff {m κ : ℕ} {F : Type}
    [Field F] (Δ : Fin κ → Bool) (i₁ : Fin κ) {n_hm : 1 ≤ m}
    (hΔ₁ : Δ i₁ = true) (χ : Fin m → F) :
    let U₀ : Fin κ → Fin (m + 1) → F := fun i k => if i = i₁ ∧ k = 0 then 1 else 0
    kos15Check Δ (kos15SenderMatrix Δ 0 U₀) χ 0 (kos15CheckTags χ 0) ↔
      χ ⟨0, n_hm⟩ = 0 := by
  intro U₀
  let j0 : Fin m := ⟨0, n_hm⟩
  have hlast : (Fin.last m : Fin (m + 1)) ≠ 0 := by
    intro heq
    have := congrArg Fin.val heq
    simp at this
    omega
  have htagsZero : ∀ i, kos15CheckTags χ (0 : Fin κ → Fin (m + 1) → F) i = 0 := fun i => by
    simp [kos15CheckTags, kos15LinComb]
  constructor
  · intro h
    have h1 := h i₁
    have hlin : kos15LinComb χ (U₀ i₁) = χ j0 := by
      simp only [kos15LinComb, U₀, hlast, and_false, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single j0 (fun j _ hj => by
        have hjn : (j.castSucc : Fin (m + 1)) ≠ 0 := fun heq =>
          hj (Fin.ext (by simpa using congrArg Fin.val heq))
        simp [hjn]) (fun hmem => absurd (Finset.mem_univ _) hmem)]
      simp [j0]
    have hlin' : kos15CheckTags χ (kos15SenderMatrix Δ 0 U₀) i₁ = χ j0 := by
      simp only [kos15CheckTags, kos15SenderMatrix, hΔ₁, ↓reduceIte]
      exact hlin
    have h1' : kos15CheckTags χ (kos15SenderMatrix Δ 0 U₀) i₁ =
        kos15CheckTags χ (0 : Fin κ → Fin (m + 1) → F) i₁ + if Δ i₁ then 0 else 0 := h1
    simpa [hlin', htagsZero] using h1'
  · intro hχ i
    rw [htagsZero, zero_add, ite_self]
    cases hΔ : Δ i
    · simp [kos15CheckTags, kos15SenderMatrix, kos15LinComb, hΔ]
    · by_cases hi : i = i₁
      · subst hi
        simp only [kos15CheckTags, kos15SenderMatrix, hΔ, ↓reduceIte, kos15LinComb, U₀, true_and,
          hlast, zero_add]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : (j.castSucc : Fin (m + 1)) = 0
        · have hj0 : j = j0 := Fin.ext (by simpa using congrArg Fin.val hj)
          rw [hj0, hχ, zero_mul]
        · simp [hj]
      · simp [kos15CheckTags, kos15SenderMatrix, kos15LinComb, U₀, hΔ, hi]

/-- **Exact `|F n|⁻¹` honest-`t_check` tightness:** whenever `1 ≤ m n`, `i₁ n ≠ i₂ n`, and
`Δ n (i₁ n) = Δ n (i₂ n) = true`, `kos15HonestTCheckTightAdv` succeeds with exact probability
`(Fintype.card (F n) : ℝ≥0)⁻¹`. -/
theorem succProbability_kos15HonestTCheckGame_tight (m κ : ℕ → ℕ) (F : ℕ → Type)
    (Δ : ∀ n, Fin (κ n) → Bool) (i₁ i₂ : ∀ n, Fin (κ n))
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    {n : ℕ} (hm : 1 ≤ m n) (hne : i₁ n ≠ i₂ n)
    (hΔ₁ : Δ n (i₁ n) = true) (hΔ₂ : Δ n (i₂ n) = true) :
    Game.succProbability
        (kos15HonestTCheckGame m κ F Δ (kos15HonestTCheckTightAdv m κ F i₁) n) =
      (Fintype.card (F n) : ℝ≥0)⁻¹ := by
  classical
  let U₀ : Fin (κ n) → Fin (m n + 1) → F n := fun i k => if i = i₁ n ∧ k = 0 then 1 else 0
  let j0 : Fin (m n) := ⟨0, hm⟩
  have hincon : ∃ (a b : Fin (κ n)) (j : Fin (m n)),
      Δ n a = true ∧ Δ n b = true ∧
      kos15ColDiff 0 U₀ a (Fin.castSucc j) ≠ kos15ColDiff 0 U₀ b (Fin.castSucc j) :=
    ⟨i₁ n, i₂ n, j0, hΔ₁, hΔ₂, by simp [kos15ColDiff, U₀, j0, Fin.castSucc_mk, hne.symm]⟩
  have hevent :
      (kos15HonestTCheckGame m κ F Δ (kos15HonestTCheckTightAdv m κ F i₁) n) true =
        (((Fintype.card (F n) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    simp only [kos15HonestTCheckGame, kos15HonestTCheckTightAdv, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_uniform]
    have hfun : (fun χ : Fin (m n) → F n =>
        decide ((∃ (a b : Fin (κ n)) (j : Fin (m n)), Δ n a = true ∧ Δ n b = true ∧
          kos15ColDiff 0 U₀ a (Fin.castSucc j) ≠ kos15ColDiff 0 U₀ b (Fin.castSucc j)) ∧
          kos15Check (Δ n) (kos15SenderMatrix (Δ n) 0 U₀) χ 0 (kos15CheckTags χ 0))) =
        fun χ => decide (χ j0 = 0) := funext fun χ => decide_eq_decide.mpr (by
      rw [and_iff_right hincon]
      exact kos15HonestTCheckTight_check_iff (Δ n) (i₁ n) (n_hm := hm) hΔ₁ χ)
    have hmap :
        ((PMF.uniformOfFintype (Fin (m n) → F n)).bind fun χ =>
          PMF.pure (decide ((∃ (a b : Fin (κ n)) (j : Fin (m n)), Δ n a = true ∧ Δ n b = true ∧
            kos15ColDiff 0 U₀ a (Fin.castSucc j) ≠ kos15ColDiff 0 U₀ b (Fin.castSucc j)) ∧
            kos15Check (Δ n) (kos15SenderMatrix (Δ n) 0 U₀) χ 0 (kos15CheckTags χ 0)))) =
          (PMF.uniformOfFintype (Fin (m n) → F n)).map fun χ => decide (χ j0 = 0) :=
      congrArg (PMF.bind (PMF.uniformOfFintype (Fin (m n) → F n))) (funext fun χ =>
        congrArg PMF.pure (congrFun hfun χ))
    change ((PMF.uniformOfFintype (Fin (m n) → F n)).bind fun χ =>
        PMF.pure (decide ((∃ (a b : Fin (κ n)) (j : Fin (m n)), Δ n a = true ∧ Δ n b = true ∧
          kos15ColDiff 0 U₀ a (Fin.castSucc j) ≠ kos15ColDiff 0 U₀ b (Fin.castSucc j)) ∧
          kos15Check (Δ n) (kos15SenderMatrix (Δ n) 0 U₀) χ 0 (kos15CheckTags χ 0)))) true = _
    rw [hmap, show (fun χ : Fin (m n) → F n => decide (χ j0 = 0)) =
        (fun x : F n => decide (x = 0)) ∘ fun χ => χ j0 from rfl,
      ← PMF.map_comp, Probability.PMF.uniformOfFintype_pi_map_eval j0,
      ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_uniformOfFintype]
    have hzero :
        (Finset.univ.filter (· ∈ (fun x : F n => decide (x = 0)) ⁻¹' {true})) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
        Set.mem_singleton_iff, decide_eq_true_eq, Finset.mem_singleton]
    rw [hzero, Finset.card_singleton]
    simp
  ennreal_to_nnreal [Game.succProbability] using hevent

/-- **Honest-`t_check` tightness refutation:** no `SuccWithin` bound strictly below
`(Fintype.card (F n) : ℝ≥0)⁻¹` can hold when `Within` admits `kos15HonestTCheckTightAdv`. -/
theorem not_kos15HonestTCheck_succWithin_lt {Resource : Type*} (m κ : ℕ → ℕ) (F : ℕ → Type)
    (Δ : ∀ n, Fin (κ n) → Bool) (i₁ i₂ : ∀ n, Fin (κ n))
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    {Within : ℕ → Resource → (∀ n, KOS15HonestTCheckAdv (m n) (κ n) (F n)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hm : 1 ≤ m n) (hne : i₁ n ≠ i₂ n)
    (hΔ₁ : Δ n (i₁ n) = true) (hΔ₂ : Δ n (i₂ n) = true)
    (hA : Within n res (kos15HonestTCheckTightAdv m κ F i₁))
    (hε : ε n res < (Fintype.card (F n) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (kos15HonestTCheckGame m κ F Δ) Within ε :=
  Game.SuccWithin.not_of_lt n res _ hA (by
    rw [succProbability_kos15HonestTCheckGame_tight m κ F Δ i₁ i₂ hm hne hΔ₁ hΔ₂]
    exact hε)

/-- **Key-coverage necessity (`Δ = false` break):** when `Δ = fun _ => false`, even with honest
check tags `kos15CheckTags χ T`, `xCheck = 0` accepts arbitrary matrices `(T, U)` with exact
probability `1`. -/
theorem succProbability_kos15Check_falseDelta_eq_one {m κ : ℕ} {F : Type}
    [Ring F] [Fintype F] [DecidableEq F] (T U : Fin κ → Fin (m + 1) → F) :
    Game.succProbability (ProbComp.eval do
      let χ ← ProbComp.uniform (Fin m → F)
      return decide (kos15Check (fun _ => false)
        (kos15SenderMatrix (fun _ => false) T U) χ 0 (kos15CheckTags χ T))) = 1 := by
  have hchk : ∀ χ : Fin m → F,
      decide (kos15Check (fun _ => false)
        (kos15SenderMatrix (fun _ => false) T U) χ 0 (kos15CheckTags χ T)) = true := fun χ =>
    decide_eq_true fun i => by simp [kos15CheckTags, kos15SenderMatrix]
  simp only [Game.succProbability_eq_one_iff, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, hchk, PMF.bind_const]

end MaliciousReceiver

/-! ### 4. Malicious-sender privacy (`Game.IndistinguishableWithin`) and no-padding breaks -/

section MaliciousSender

/-- Adaptive stateful malicious-sender adversary for KOS15 over `(m, κ, F)`. Stage 1 samples
base-OT key `Δ` and state `st`; Stage 2 deterministically maps `(st, Q)` to challenge `χ` and runs
randomized distinguisher `dist st` on `KOS15SenderView`. -/
structure KOS15SenderAdv (m κ : ℕ) (F : Type) where
  /-- Private state carried across stages. -/
  State : Type
  /-- Stage 1 randomized choice of malicious sender key `Δ` and state. -/
  chooseKey : ProbComp ((Fin κ → Bool) × State)
  /-- Stage 2 adaptive challenge strategy `χ` as a function of `(st, Q)`. -/
  advChi : State → (Fin κ → Fin (m + 1) → F) → (Fin m → F)
  /-- Stage 3 view distinguisher returning a Boolean guess. -/
  dist : State → KOS15SenderView m κ F → ProbComp Bool

/-- Concrete real malicious-sender distinguishing game on receiver input `x`. -/
@[expose] noncomputable def kos15SenderRealGame (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Semiring (F n)] [∀ n, Fintype (F n)]
    (x : ∀ n, Fin (m n) → F n) (A : ∀ n, KOS15SenderAdv (m n) (κ n) (F n)) (n : ℕ) : Game :=
  (ProbComp.eval (A n).chooseKey).bind fun ⟨Δ, st⟩ =>
    (kos15RealSenderView (x n) Δ ((A n).advChi st)).bind fun view =>
      ProbComp.eval ((A n).dist st view)

/-- Concrete simulated malicious-sender distinguishing game (`x`-independent). -/
@[expose] noncomputable def kos15SenderSimGame (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)] [∀ n, Fintype (F n)]
    (A : ∀ n, KOS15SenderAdv (m n) (κ n) (F n)) (n : ℕ) : Game :=
  (ProbComp.eval (A n).chooseKey).bind fun ⟨Δ, st⟩ =>
    (kos15MaliciousSenderSim Δ ((A n).advChi st)).bind fun view =>
      ProbComp.eval ((A n).dist st view)

/-- **Concrete `0`-error malicious-sender simulation (`Game.IndistinguishableWithin`):** over
arbitrary `{Resource, Within}`, every stateful malicious sender has `0` advantage separating real
and simulated base-OT-hybrid views. -/
theorem kos15Sender_indistinguishableWithin {Resource : Type*} (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)] [∀ n, Fintype (F n)] (x : ∀ n, Fin (m n) → F n)
    (Within : ℕ → Resource → (∀ n, KOS15SenderAdv (m n) (κ n) (F n)) → Prop) :
    Game.IndistinguishableWithin (kos15SenderRealGame m κ F x) (kos15SenderSimGame m κ F)
      Within (fun _ _ => 0) := by
  intro n _ A _
  have heq : kos15SenderRealGame m κ F x A n = kos15SenderSimGame m κ F A n := by
    simp only [kos15SenderRealGame, kos15SenderSimGame, kos15_maliciousSender_private]
  rw [heq, Game.advantage_self]

/-- **Concrete `0`-error receiver input privacy against malicious senders:** real sender views on
arbitrary receiver inputs `x₀` and `x₁` are `0`-error indistinguishable over arbitrary `{Within}`.
-/
theorem kos15SenderInputPrivacy_indistinguishableWithin {Resource : Type*} (m κ : ℕ → ℕ)
    (F : ℕ → Type) [∀ n, Ring (F n)] [∀ n, Fintype (F n)]
    (x₀ x₁ : ∀ n, Fin (m n) → F n)
    (Within : ℕ → Resource → (∀ n, KOS15SenderAdv (m n) (κ n) (F n)) → Prop) :
    Game.IndistinguishableWithin (kos15SenderRealGame m κ F x₀) (kos15SenderRealGame m κ F x₁)
      Within (fun _ _ => 0) := by
  simpa using (kos15Sender_indistinguishableWithin m κ F x₀ Within).trans
    (kos15Sender_indistinguishableWithin m κ F x₁ Within).symm

/-- **Asymptotic malicious-sender privacy:** over arbitrary `Admissible`, real and simulated
malicious-sender games are asymptotically indistinguishable. -/
theorem kos15Sender_indistinguishable {m κ : ℕ → ℕ} {F : ℕ → Type}
    [∀ n, Ring (F n)] [∀ n, Fintype (F n)] (x : ∀ n, Fin (m n) → F n)
    {Admissible : (∀ n, KOS15SenderAdv (m n) (κ n) (F n)) → Prop} :
    Game.Indistinguishable (kos15SenderRealGame m κ F x) (kos15SenderSimGame m κ F) Admissible := by
  intro A _
  refine negligible_of_le (by fun_prop : Negligible (fun _ => 0)) fun n => ?_
  exact kos15Sender_indistinguishableWithin m κ F x (fun _ _ _ => True) n () A trivial

/-- Ablated real sender view omitting uniform `x_pad` (`x_pad := 0`). -/
@[expose] noncomputable def kos15NoPadSenderRealView {m κ : ℕ} {F : Type*}
    [Semiring F] [Fintype F] (x : Fin m → F) (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) : PMF (KOS15SenderView m κ F) := do
  let T ← PMF.uniformOfFintype (Fin κ → Fin (m + 1) → F)
  let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x 0)
  let χ := advChi Q
  return ⟨Q, kos15LinComb χ (Fin.snoc x 0), kos15CheckTags χ T⟩

/-- Real malicious-sender distinguishing game without uniform `x_pad` randomization. -/
@[expose] noncomputable def kos15NoPadSenderRealGame (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Semiring (F n)] [∀ n, Fintype (F n)]
    (x : ∀ n, Fin (m n) → F n) (A : ∀ n, KOS15SenderAdv (m n) (κ n) (F n)) (n : ℕ) : Game :=
  (ProbComp.eval (A n).chooseKey).bind fun ⟨Δ, st⟩ =>
    (kos15NoPadSenderRealView (x n) Δ ((A n).advChi st)).bind fun view =>
      ProbComp.eval ((A n).dist st view)

/-- Malicious-sender distinguisher testing `v.xCheck = 0` under `χ = 0`. -/
@[expose] def kos15NoPadSimDistAdv (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Zero (F n)] [∀ n, DecidableEq (F n)] : ∀ n, KOS15SenderAdv (m n) (κ n) (F n) :=
  fun _ =>
    { State := Unit
      chooseKey := pure (fun _ => false, ())
      advChi := fun _ _ => 0
      dist := fun _ v => pure (decide (v.xCheck = 0)) }

/-- **Padding-necessity simulation break:** omitting `x_pad` yields exact distinguishing advantage
`1 - |F n|⁻¹` between `kos15NoPadSenderRealGame` and `kos15SenderSimGame`. -/
theorem advantage_kos15NoPadSenderRealSim_eq (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (x : ∀ n, Fin (m n) → F n) (n : ℕ) :
    Game.advantage
      (kos15NoPadSenderRealGame m κ F x (kos15NoPadSimDistAdv m κ F) n)
      (kos15SenderSimGame m κ F (kos15NoPadSimDistAdv m κ F) n) =
      1 - (Fintype.card (F n) : ℝ≥0)⁻¹ := by
  classical
  have hreal : kos15NoPadSenderRealGame m κ F x (kos15NoPadSimDistAdv m κ F) n = PMF.pure true := by
    simp only [kos15NoPadSenderRealGame, kos15NoPadSenderRealView, kos15NoPadSimDistAdv,
      ProbComp.eval_pure, PMF.pure_bind]
    change ((PMF.uniformOfFintype (Fin (κ n) → Fin (m n + 1) → F n)).bind fun T =>
      PMF.pure (⟨kos15SenderMatrix (fun _ => false) T (fun i => T i + Fin.snoc (x n) 0),
        kos15LinComb 0 (Fin.snoc (x n) 0), kos15CheckTags 0 T⟩ :
        KOS15SenderView (m n) (κ n) (F n))).bind
      (fun view => PMF.pure (decide (view.xCheck = 0))) = PMF.pure true
    rw [PMF.bind_bind]
    simp [kos15LinComb, PMF.pure_bind, PMF.bind_const]
  have hsim :
      kos15SenderSimGame m κ F (kos15NoPadSimDistAdv m κ F) n =
        (PMF.uniformOfFintype (F n)).map fun v => decide (v = 0) := by
    simp only [kos15SenderSimGame, kos15MaliciousSenderSim_eq, kos15NoPadSimDistAdv,
      ProbComp.eval_pure, PMF.pure_bind]
    rw [PMF.bind_bind]
    simp only [PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm]
    change (PMF.uniformOfFintype (F n)).bind (fun xCheck =>
      (PMF.uniformOfFintype (Fin (κ n) → Fin (m n + 1) → F n)).bind fun _ =>
        PMF.pure (decide (xCheck = 0))) = _
    simp only [PMF.bind_const]
    rfl
  have hsimTrue :
      (kos15SenderSimGame m κ F (kos15NoPadSimDistAdv m κ F) n) true =
        (((Fintype.card (F n) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [hsim, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_uniformOfFintype]
    have hzero :
        (Finset.univ.filter (· ∈ (fun v : F n => decide (v = 0)) ⁻¹' {true})) = {0} := by
      ext v; simp
    rw [hzero, Finset.card_singleton]
    simp
  have hsimSucc :
      Game.succProbability (kos15SenderSimGame m κ F (kos15NoPadSimDistAdv m κ F) n) =
        (Fintype.card (F n) : ℝ≥0)⁻¹ := by
    ennreal_to_nnreal [Game.succProbability] using hsimTrue
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hsimSucc]

/-- **Concrete simulation refutation without padding:** no `IndistinguishableWithin` bound strictly
below `1 - |F n|⁻¹` can hold between `kos15NoPadSenderRealGame` and `kos15SenderSimGame`. -/
theorem not_kos15NoPadSenderSim_lt {Resource : Type*} (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (x : ∀ n, Fin (m n) → F n)
    {Within : ℕ → Resource → (∀ n, KOS15SenderAdv (m n) (κ n) (F n)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hA : Within n res (kos15NoPadSimDistAdv m κ F))
    (hε : ε n res < 1 - (Fintype.card (F n) : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin (kos15NoPadSenderRealGame m κ F x)
      (kos15SenderSimGame m κ F) Within ε :=
  Game.IndistinguishableWithin.not_of_lt n res _ hA (by
    rw [advantage_kos15NoPadSenderRealSim_eq m κ F x n]
    exact hε)

/-- Malicious-sender input-recovery distinguisher querying `χ = Pi.single (j₀ n) 1` and checking
`v.xCheck = target n`. -/
@[expose] def kos15NoPadInputSepAdv (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Zero (F n)] [∀ n, One (F n)] [∀ n, DecidableEq (F n)]
    (j₀ : ∀ n, Fin (m n)) (target : ∀ n, F n) : ∀ n, KOS15SenderAdv (m n) (κ n) (F n) :=
  fun n =>
    { State := Unit
      chooseKey := pure (fun _ => false, ())
      advChi := fun _ _ => Pi.single (j₀ n) 1
      dist := fun _ v => pure (decide (v.xCheck = target n)) }

private lemma eval_kos15NoPadInputSep {m κ : ℕ → ℕ} {F : ℕ → Type}
    [∀ n, Semiring (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (j₀ : ∀ n, Fin (m n)) (target : ∀ n, F n) (x : ∀ n, Fin (m n) → F n) (n : ℕ) :
    kos15NoPadSenderRealGame m κ F x (kos15NoPadInputSepAdv m κ F j₀ target) n =
      PMF.pure (decide (x n (j₀ n) = target n)) := by
  have hlin : kos15LinComb (Pi.single (j₀ n) (1 : F n)) (Fin.snoc (x n) 0) = x n (j₀ n) := by
    simp only [kos15LinComb, Fin.snoc_last, Fin.snoc_castSucc, zero_add]
    rw [Finset.sum_eq_single (j₀ n) (fun j _ hj => by simp [hj])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  simp only [kos15NoPadSenderRealGame, kos15NoPadSenderRealView, kos15NoPadInputSepAdv,
    ProbComp.eval_pure, PMF.pure_bind]
  change ((PMF.uniformOfFintype (Fin (κ n) → Fin (m n + 1) → F n)).bind fun T =>
    PMF.pure (⟨kos15SenderMatrix (fun _ => false) T (fun i => T i + Fin.snoc (x n) 0),
      kos15LinComb (Pi.single (j₀ n) 1) (Fin.snoc (x n) 0),
      kos15CheckTags (Pi.single (j₀ n) 1) T⟩ :
      KOS15SenderView (m n) (κ n) (F n))).bind
    (fun view => PMF.pure (decide (view.xCheck = target n))) = _
  rw [PMF.bind_bind]
  simp only [PMF.pure_bind, hlin]
  exact PMF.ext fun b => Cslib.Probability.PMF.bind_apply_of_forall _ fun _ => rfl

/-- **Exact advantage-`1` input separation without padding:** whenever `x₀ n (j₀ n) ≠ x₁ n (j₀ n)`,
`kos15NoPadInputSepAdv` separates `kos15NoPadSenderRealGame x₀` and `kos15NoPadSenderRealGame x₁`
with exact advantage `1`. -/
theorem advantage_kos15NoPadSenderRealGame_eq_one (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Semiring (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (j₀ : ∀ n, Fin (m n)) (x₀ x₁ : ∀ n, Fin (m n) → F n)
    {n : ℕ} (hne : x₀ n (j₀ n) ≠ x₁ n (j₀ n)) :
    Game.advantage
      (kos15NoPadSenderRealGame m κ F x₀
        (kos15NoPadInputSepAdv m κ F j₀ fun k => x₀ k (j₀ k)) n)
      (kos15NoPadSenderRealGame m κ F x₁
        (kos15NoPadInputSepAdv m κ F j₀ fun k => x₀ k (j₀ k)) n) = 1 := by
  rw [eval_kos15NoPadInputSep, eval_kos15NoPadInputSep]
  simp only [decide_true, decide_eq_false hne.symm]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

/-- **Padding-necessity input-privacy refutation:** without `x_pad`, concrete input privacy fails
below `1` over arbitrary `{Resource, Within}`. -/
theorem not_kos15NoPadSenderInputPrivacy_lt {Resource : Type*} (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (j₀ : ∀ n, Fin (m n)) (x₀ x₁ : ∀ n, Fin (m n) → F n)
    {Within : ℕ → Resource → (∀ n, KOS15SenderAdv (m n) (κ n) (F n)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hne : x₀ n (j₀ n) ≠ x₁ n (j₀ n))
    (hA : Within n res (kos15NoPadInputSepAdv m κ F j₀ fun k => x₀ k (j₀ k)))
    (hε : ε n res < 1) :
    ¬ Game.IndistinguishableWithin (kos15NoPadSenderRealGame m κ F x₀)
      (kos15NoPadSenderRealGame m κ F x₁) Within ε :=
  Game.IndistinguishableWithin.not_of_lt n res _ hA (by
    rw [advantage_kos15NoPadSenderRealGame_eq_one m κ F j₀ x₀ x₁ hne]
    exact hε)

end MaliciousSender

end Cslib.Crypto.Protocols.MPC
