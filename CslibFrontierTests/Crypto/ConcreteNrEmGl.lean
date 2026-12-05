/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.EvenMansour.Concrete
public import CslibFrontier.Crypto.Computational.GoldreichLevin.Concrete
public import CslibFrontier.Crypto.Computational.NaorReingold.Concrete
public import CslibFrontierTests.Crypto.PrimeOrderGroupFixture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Crypto.Computational.GoldreichLevin.Parameters
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Concrete security tests for Naor–Reingold, Even–Mansour, and Goldreich–Levin

Exercises `CslibFrontier.Crypto.Computational.NaorReingold.Concrete`,
`CslibFrontier.Crypto.Computational.EvenMansour.Concrete`, and
`CslibFrontier.Crypto.Computational.GoldreichLevin.Concrete` through:

1. **Naor–Reingold (`Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold`)**:
   128-bit concrete PRF parameter instantiation (`n = 128`, 256-bit prime order `qMin ≥ 2 ^ 255`,
   `q = 2 ^ 30` queries, `ε_DDH ≤ 1 / 2 ^ 110`), 128-bit Leftover Hash Lemma extraction hop
   (`1 / 2 ^ 35`), `ddhInputLenBound` verification, `inLen n = 0` and `0`-query exact `0`
   boundaries, concrete fixed-group non-vacuity lower bound (`< (2 * F.order d)⁻¹` refuted),
   asymptotic fixed-group refutation via `PrimeOrderGroupFixture.not_ddh_const`, and asymptotic
   recovery.
2. **Even–Mansour (`Cslib.Crypto.EvenMansour`)**:
   128-bit (`(2 ^ 40, 2 ^ 60) ≤ 1 / 2 ^ 27`, balanced `(2 ^ 48, 2 ^ 48) ≤ 1 / 2 ^ 31`), AM-GM
   total-query bound (`q + p ≤ 2 ^ 48` gives `≤ 1 / 2 ^ 33`), and 256-bit
   (`(2 ^ 64, 2 ^ 128) ≤ 1 / 2 ^ 63`) instantiations; zero-cipher and zero-permutation boundaries;
   `(1, 1)`-query non-vacuity separation (`advantage = 1 / 2` at `n = 1`, refuting any bound
   `< 1 / 2`); 128-bit pre-whitening-only and post-whitening-only key-recovery breaks
   (`1 - 1 / 2 ^ 128`); and asymptotic recovery.
3. **Goldreich–Levin (`Cslib.Crypto.GoldreichLevin`)**:
   128-bit numerical instantiations of `maskCount`, `guessCount_maskCount_le`, the exact quadratic
   `ε ^ 2 / (36 * n)` fixed-`x` bound, the exact cubic `ε ^ 3 / (80 * n)` average-case inversion
   bound (`bias ^ 3 ≤ 80 * n * δ`, forcing `bias < 1 / 2 ^ 38` at `n = 128, δ ≤ 1 / 2 ^ 128`), and
   the candidate-checking `1 / p + 8 * δ` bound; explicit `IsPPT` non-vacuity witnesses for `f = id`
   (exact inversion success `1` and exact parity prediction advantage `1 / 2`); and asymptotic
   recovery of `OneWay`, `HardCore`, and `PseudorandomGenerator`.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteNrEmGl

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold
open Cslib.Crypto.EvenMansour
open Cslib.Crypto.GoldreichLevin
open CslibFrontierTests.Crypto.PrimeOrderGroupFixture
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Naor–Reingold concrete security tests -/

section NaorReingoldTests

/-- Concrete check of `ddhInputLenBound` at 128-bit security parameter with 512-bit group
descriptions and 256-bit group elements. -/
theorem nr_ddhInputLenBound_128 :
    ddhInputLenBound (fun n => 4 * n) (fun n => 2 * n) 128 = 2564 := by
  decide

/-- Concrete 128-bit Naor–Reingold group-PRF instantiation: with `inLen = id` (`128`-bit inputs),
256-bit prime-order groups (`2 ^ 255 ≤ F.order d`), `q = 2 ^ 30` oracle queries, and concrete DDH
error `ε_DDH ≤ 1 / 2 ^ 110`, the concrete PRF advantage is below `1 / 2 ^ 86`. -/
theorem nr_128bit_concrete_bound (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (auxLen maxLen : ℕ → ℕ)
    (hq : ∀ n, ∀ d ∈ (setup n).support, 2 ^ 255 ≤ F.order d)
    {ε : ℕ → ℕ → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (WithinDDHTimeUpTo F maxLen) ε)
    (redTime : ℕ → ℕ × ℕ → ℕ)
    (hDDH128 : ε 128 (redTime 128 (2 ^ 60, 2 ^ 30)) ≤ 1 / (2 : ℝ≥0) ^ 110)
    (adv : OracleDistinguisher)
    (hadv : WithinPRFTimeAndQueries F setup auxLen 128 (2 ^ 60, 2 ^ 30) adv ∧
      WithinDDHTimeUpTo F maxLen 128 (redTime 128 (2 ^ 60, 2 ^ 30))
        (F.naorReingoldToDDHDistinguisher (fun n => n + 1) adv)) :
    Game.advantage (F.naorReingoldProbRealGame setup (fun n => n + 1) adv 128)
      (F.naorReingoldWordIdealGame setup (fun n => n + 1) adv 128) ≤ 1 / (2 : ℝ≥0) ^ 86 := by
  have hmain := indistinguishableWithin_probRealGame_qMin F setup (fun n => n + 1) auxLen maxLen
    (fun _ => 2 ^ 255) (fun _ => Nat.succ_pos _) (fun _ => by positivity) hq hDDH redTime
    128 (2 ^ 60, 2 ^ 30) adv hadv
  refine hmain.trans ?_
  rw [← NNReal.coe_le_coe]
  have h128 : (ε 128 (redTime 128 (2 ^ 60, 2 ^ 30)) : ℝ) ≤ 1 / (2 : ℝ) ^ 110 := by
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat] using
      NNReal.coe_le_coe.mpr hDDH128
  push_cast
  nlinarith

/-- Concrete 128-bit Leftover Hash Lemma hop: extracting `128`-bit PRF outputs from uniform
elements of a 256-bit prime-order group (`qMin = 2 ^ 256`) over `q = 2 ^ 30` queries incurs
statistical error at most `1 / 2 ^ 35`. -/
theorem nr_lhl_128bit_bound (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ) (bound : F.Desc → ℕ)
    (hbound : ∀ n, ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d)
    (hq : ∀ n, ∀ d ∈ (setup n).support, 2 ^ 256 ≤ F.order d)
    (adv : OracleDistinguisher)
    (hQ : ∀ d ∈ (setup 128).support, ∀ seed : BitString (128 * (2 * bound d + 1)),
      (adv 128 (F.withSeed.encDesc (d, List.ofFn seed))).IsQueryBounded (2 ^ 30)) :
    Game.advantage
      (F.naorReingoldHashedGroupIdealGame setup inLen (fun _ => 128) bound adv 128)
      (F.naorReingoldHashedIdealGame setup inLen (fun _ => 128) bound adv 128) ≤
      1 / (2 : ℝ≥0) ^ 35 := by
  have h := indistinguishableWithin_hashedGroupIdeal_ideal F setup inLen (fun _ => 128)
    (fun _ => 2 ^ 256) bound (fun _ => by positivity) hbound hq 128 (2 ^ 30) adv hQ
  refine h.trans ?_
  have hsqrt : NNReal.sqrt ((2 : ℝ≥0) ^ 128 / ((2 ^ 256 : ℕ) : ℝ≥0)) = 1 / (2 : ℝ≥0) ^ 64 := by
    rw [NNReal.sqrt_eq_iff_eq_sq]
    apply NNReal.eq
    push_cast
    norm_num
  dsimp only
  rw [hsqrt, ← NNReal.coe_le_coe]
  push_cast
  norm_num

/-- Zero-width (`inLen n = 0`) boundary check: exact `0` distinguishing advantage. -/
theorem nr_zero_width_boundary (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (adversary : OracleDistinguisher) (n : ℕ) :
    Game.advantage (F.naorReingoldWordRealGame setup (fun _ => 0) adversary n)
      (F.naorReingoldWordIdealGame setup (fun _ => 0) adversary n) = 0 :=
  advantage_wordRealGame_eq_zero_of_inLen_eq_zero F setup (fun _ => 0) adversary rfl

/-- Zero-query (`q = 0`) boundary check: a constant-output distinguisher has exact `0` advantage. -/
theorem nr_zero_query_boundary (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (inLen : ℕ → ℕ) (n : ℕ) :
    Game.advantage (F.naorReingoldWordRealGame setup inLen (fun _ _ => pure true) n)
      (F.naorReingoldWordIdealGame setup inLen (fun _ _ => pure true) n) = 0 :=
  advantage_wordRealGame_eq_zero_of_zero_queries F setup inLen (fun _ _ => pure true) n
    fun _ _ => .pure true 0

/-- **Non-vacuity (concrete fixed-group DDH lower bound)**: for a fixed prime-order group `d`,
any concrete `WithinDDHTimeUpTo` bound `ε` must satisfy `(F.order d)⁻¹ ≤ 2 * ε n (T₀ (maxLen n))`,
refuting vacuous sub-`1 / (2 * q)` error claims. -/
theorem nr_nonvacuity_concrete_fixed_group (F : PrimeOrderGroupFamily) (d : F.Desc)
    (maxLen : ℕ → ℕ) {ε : ℕ → ℕ → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame (fun _ => PMF.pure d))
      (F.ddhRandomGame (fun _ => PMF.pure d))
      (WithinDDHTimeUpTo F maxLen) ε) :
    ∃ T₀ : ℕ → ℕ, Monotone T₀ ∧ PolynomiallyBounded T₀ ∧
      ∀ n, ¬ (ε n (T₀ (maxLen n)) < (2 * (F.order d : ℝ≥0))⁻¹) := by
  obtain ⟨T₀, hmono, hpoly, hle⟩ := expectedInvOrder_le_of_withinDDHTimeUpTo F hDDH
  refine ⟨T₀, hmono, hpoly, fun n hlt => ?_⟩
  have hbound := hle n
  rw [expectedInvOrder_pure] at hbound
  have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) := by norm_num
  have hlt2 : 2 * ε n (T₀ (maxLen n)) < 2 * (2 * (F.order d : ℝ≥0))⁻¹ :=
    mul_lt_mul_of_pos_left hlt hpos
  have heq : 2 * (2 * (F.order d : ℝ≥0))⁻¹ = (F.order d : ℝ≥0)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ≥0) ≠ 0), one_mul]
  rw [heq] at hlt2
  exact not_lt_of_ge hbound hlt2

/-- **Non-vacuity (asymptotic fixed-group refutation)**: no schedule-indexed concrete DDH bound
with negligible error along polynomial schedules can hold on a constant group `PMF.pure d`
(contradicting `PrimeOrderGroupFixture.not_ddh_const`). -/
theorem nr_nonvacuity_not_withinDDHTime_const (F : PrimeOrderGroupFamily) (d : F.Desc)
    {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n T)) :
    ¬ Game.IndistinguishableWithin
      (F.ddhRealGame (fun _ => PMF.pure d))
      (F.ddhRandomGame (fun _ => PMF.pure d))
      (WithinDDHTime F) ε :=
  fun hDDH => not_ddh_const F d (ddh_of_withinDDHTime hDDH hneg)

/-- Asymptotic recovery check: schedule-indexed concrete DDH recovers `Game.Indistinguishable`
for `naorReingoldProbRealGame` against all `IsOraclePPT` adversaries. -/
theorem nr_asymptotic_recovery (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (WithinDDHTime F) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n T)) :
    Game.Indistinguishable (F.naorReingoldProbRealGame setup id)
      (F.naorReingoldWordIdealGame setup id) (IsOraclePPT encBool) :=
  indistinguishable_probRealGame_of_withinDDHTime (ComputableInPolyTime.id' (encIn := encUnary))
    hDDH hneg

end NaorReingoldTests

/-! ### 2. Even–Mansour concrete security tests -/

section EvenMansourTests

/-- Concrete 128-bit single-key Even–Mansour parameter instantiation: `(2 ^ 40, 2 ^ 60)` queries
yield advantage at most `1 / 2 ^ 27`, and balanced `(2 ^ 48, 2 ^ 48)` yields `≤ 1 / 2 ^ 31`. -/
theorem em_128bit_instantiations (adv : EvenMansourDistinguisher)
    (h1 : IsWordCallBounded (adv 128 []) (2 ^ 40) (2 ^ 60))
    (h2 : IsWordCallBounded (adv 128 []) (2 ^ 48) (2 ^ 48)) :
    Game.advantage (ProbComp.eval (singleKeyEvenMansourWordRealGame adv 128))
      (ProbComp.eval (evenMansourWordIdealGame adv 128)) ≤ 1 / (2 : ℝ≥0) ^ 31 ∧
    Game.advantage (ProbComp.eval (singleKeyEvenMansourWordRealGame adv 128))
      (ProbComp.eval (evenMansourWordIdealGame adv 128)) ≤ 1 / (2 : ℝ≥0) ^ 27 :=
  ⟨singleKey_128bit_balanced_bound adv h2, singleKey_128bit_bound adv h1⟩

/-- Concrete 128-bit AM-GM total-query instantiation: any `(q, p)` with `q + p ≤ 2 ^ 48` has
`evenMansourBound 128 (q, p) ≤ 1 / 2 ^ 33`. -/
theorem em_128bit_amgm_bound {q p : ℕ} (hsum : q + p ≤ 2 ^ 48) :
    evenMansourBound 128 (q, p) ≤ 1 / (2 : ℝ≥0) ^ 33 := by
  refine (evenMansourBound_le_of_add_le (n := 128) hsum).trans ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num

/-- Concrete 256-bit single-key Even–Mansour instantiation: `(2 ^ 64, 2 ^ 128)` queries yield
advantage at most `1 / 2 ^ 63`. -/
theorem em_256bit_instantiation (adv : EvenMansourDistinguisher)
    (h : IsWordCallBounded (adv 256 []) (2 ^ 64) (2 ^ 128)) :
    Game.advantage (ProbComp.eval (singleKeyEvenMansourWordRealGame adv 256))
      (ProbComp.eval (evenMansourWordIdealGame adv 256)) ≤ 1 / (2 : ℝ≥0) ^ 63 :=
  singleKey_256bit_bound adv h

/-- Zero-query boundaries for Even–Mansour: `0` cipher queries or `0` primitive queries yield
exact `0` distinguishing advantage. -/
theorem em_zero_query_boundaries (adv₁ adv₂ : EvenMansourDistinguisher) (n p q : ℕ)
    (hc : IsWordCallBounded (adv₁ n []) 0 p) (hp : IsWordCallBounded (adv₂ n []) q 0) :
    Game.advantage (ProbComp.eval (singleKeyEvenMansourWordRealGame adv₁ n))
      (ProbComp.eval (evenMansourWordIdealGame adv₁ n)) = 0 ∧
    Game.advantage (ProbComp.eval (singleKeyEvenMansourWordRealGame adv₂ n))
      (ProbComp.eval (evenMansourWordIdealGame adv₂ n)) = 0 ∧
    evenMansourBound 128 (0, 2 ^ 60) = 0 :=
  ⟨advantage_singleKey_eq_zero_of_zero_cipher adv₁ n p hc,
    advantage_singleKey_eq_zero_of_zero_perm adv₂ n q hp,
    by rw [evenMansourBound_zero_left]⟩

/-- **Non-vacuity (explicit `IsOraclePPT` `(1, 1)`-query witness and `n = 1` exact `1 / 2`
separation)**: `singleKeyOneBitDistinguisher` inhabits `WithinCallBudgets n (1, 1)` and
`IsOraclePPT`, and `singleKeyOneBitProbDistinguisher` refutes any concrete bound `< 1 / 2` at
`(n = 1, q = 1, p = 1)`. -/
theorem em_nonvacuity_one_bit_separation :
    (IsOraclePPT encBool singleKeyOneBitDistinguisher ∧
      ∀ n, WithinCallBudgets n (1, 1) singleKeyOneBitDistinguisher) ∧
    Game.advantage
      (singleKeyEvenMansourProbRealGame (singleKeyOneBitProbDistinguisher 1))
      (evenMansourProbIdealGame (singleKeyOneBitProbDistinguisher 1)) = 1 / 2 ∧
    ¬ Game.IndistinguishableWithin
      (fun p n => singleKeyEvenMansourProbRealGame (p n))
      (fun p n => evenMansourProbIdealGame (p n))
      WithinProbCallBudgets (fun _ _ => 1 / 4) :=
  ⟨⟨isOraclePPT_singleKeyOneBitDistinguisher, isWordCallBounded_singleKeyOneBitDistinguisher⟩,
    advantage_singleKeyOneBitProbDistinguisher_one,
    not_indistinguishableWithin_singleKeyProb_of_lt_half (by norm_num)⟩

/-- **Necessity of both whitening keys at 128-bit block size**: omitting either pre-whitening or
post-whitening allows a 2-query attack achieving exact key-recovery advantage `1 - 1 / 2 ^ 128`. -/
theorem em_128bit_single_whitening_breaks :
    (Game.advantage
      (preWhitenKeyRecoveryRealGame (0 : BitString 128))
      (preWhitenKeyRecoveryIdealGame (0 : BitString 128)) : ℝ) = 1 - ((2 : ℝ) ^ 128)⁻¹ ∧
    (Game.advantage
      (postWhitenKeyRecoveryRealGame (0 : BitString 128))
      (postWhitenKeyRecoveryIdealGame (0 : BitString 128)) : ℝ) = 1 - ((2 : ℝ) ^ 128)⁻¹ := by
  constructor
  · simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
      advantage_preWhitenKeyRecoveryGame_eq (0 : BitString 128)
  · simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
      advantage_postWhitenKeyRecoveryGame_eq (0 : BitString 128)

/-- Asymptotic recovery check for both single-key and two-key Even–Mansour via
`indistinguishable_of_withinCallBudgets` and `negligible_evenMansourBound`. -/
theorem em_asymptotic_recovery :
    Game.Indistinguishable
      (fun adv n => ProbComp.eval (singleKeyEvenMansourWordRealGame adv n))
      (fun adv n => ProbComp.eval (evenMansourWordIdealGame adv n))
      (IsOraclePPT encBool) ∧
    Game.Indistinguishable
      (fun adv n => ProbComp.eval (evenMansourWordRealGame adv n))
      (fun adv n => ProbComp.eval (evenMansourWordIdealGame adv n))
      (IsOraclePPT encBool) :=
  ⟨indistinguishable_of_withinCallBudgets indistinguishableWithin_singleKey_callBudgets
      (fun _ _ => negligible_evenMansourBound),
    indistinguishable_of_withinCallBudgets indistinguishableWithin_twoKey_callBudgets
      (fun _ _ => negligible_evenMansourBound)⟩

end EvenMansourTests

/-! ### 3. Goldreich–Levin concrete security tests -/

section GoldreichLevinTests

/-- Concrete 128-bit Goldreich–Levin mask-count and guess-count bounds at `p = 1024`:
`maskCount 128 1024 = 29` and `2 ^ 29 ≤ 4 * 128 * 1024 ^ 2 + 2`. -/
theorem gl_128bit_maskCount_and_guesses :
    maskCount 128 1024 = 29 ∧ 2 ^ maskCount 128 1024 ≤ 4 * 128 * 1024 ^ 2 + 2 :=
  ⟨by decide, guessCount_maskCount_le 128 1024⟩

/-- Concrete 128-bit quadratic fixed-preimage recovery bound (`ε = 1 / 16`):
`randomCandidate_maskCount_success_ge_sq` yields recovery probability at least `1 / 1179648`. -/
theorem gl_128bit_quadratic_fixed_x_bound (predictor : BitString 128 → Bool) (x : BitString 128)
    (hagree : 1 / 2 + 1 / 16 ≤ agreement predictor x) :
    (1 : ℝ) / 1179648 ≤
      (((PMF.uniformOfFintype ((Fin (maskCount 128 (Nat.ceil (1 / (1 / 16 : ℝ)))) → BitString 128) ×
        BitString (maskCount 128 (Nat.ceil (1 / (1 / 16 : ℝ)))))).map
        (fun mg => decide (candidate predictor mg.1 mg.2 = x))) true).toReal := by
  have h := randomCandidate_maskCount_success_ge_sq (n := 128) (by omega) predictor x
    (ε := 1 / 16) (by norm_num) (by norm_num) hagree
  exact le_trans (by norm_num) h

/-- Concrete 128-bit cubic inversion bound (`bias ^ 3 ≤ 80 * 128 * δ`): under concrete
`Game.SuccWithin` one-wayness with `δ 128 t ≤ 1 / 2 ^ 128`, any predictor whose random-guess
inverter halts within `t` steps has parity prediction bias strictly below `1 / 2 ^ 38`. -/
theorem gl_128bit_cubic_parity_bound (f : List Bool → List Bool) (imgLen : ℕ → ℕ)
    {δ : ℕ → ℕ → ℝ≥0}
    (hOWF : Game.SuccWithin (fun inv n => ProbComp.eval (inversionGame f inv n))
      (Game.WithinTimeUpTo encBits imgLen) δ)
    (adversary : Distinguisher) (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d : ℕ)
    (hrealize : ∀ n input, ProbComp.eval (adversary n input) =
      (BitString.uniformList (c * ((encProd encUnary encBits (n, input)).length + 1) ^ d)).map
        (evaluate (n, input)))
    {t : ℕ} (hδ : δ 128 t ≤ 1 / (2 : ℝ≥0) ^ 128)
    (htime : 0 < Game.guessingAdvantage (ProbComp.eval (parityPredictionGame f adversary 128)) →
      Game.WithinTimeUpTo encBits imgLen 128 t
        (randomGuessInverterPrec evaluate c d
          (Nat.ceil (1 / (Game.guessingAdvantage
            (ProbComp.eval (parityPredictionGame f adversary 128)) : ℝ))))) :
    Game.guessingAdvantage (ProbComp.eval (parityPredictionGame f adversary 128)) <
      1 / (2 : ℝ≥0) ^ 38 := by
  have hcube := (parityPrediction_cube_le_of_succWithin f imgLen hOWF adversary evaluate c d
    hrealize (n := 128) (by omega) htime).trans (mul_le_mul_of_nonneg_left hδ zero_le)
  by_contra hnot
  have hge : 1 / (2 : ℝ≥0) ^ 38 ≤
      Game.guessingAdvantage (ProbComp.eval (parityPredictionGame f adversary 128)) :=
    le_of_not_gt hnot
  have hpow : (1 / (2 : ℝ≥0) ^ 38) ^ 3 ≤
      (Game.guessingAdvantage (ProbComp.eval (parityPredictionGame f adversary 128))) ^ 3 :=
    pow_le_pow_left₀ zero_le hge 3
  have hcontra := hpow.trans hcube
  rw [← NNReal.coe_le_coe] at hcontra
  push_cast at hcontra
  norm_num at hcontra

/-- Concrete 128-bit candidate-checking parity bound (`1 / p + 8 * δ`): at `p = 2 ^ 40` and OWF
inversion bound `δ ≤ 1 / 2 ^ 80`, parity prediction bias is at most `1 / 2 ^ 39`. -/
theorem gl_128bit_candidate_checking_bound (f : List Bool → List Bool) (imgLen : ℕ → ℕ)
    {δ : ℕ → ℕ → ℝ≥0}
    (hOWF : Game.SuccWithin (fun inv n => ProbComp.eval (inversionGame f inv n))
      (Game.WithinTimeUpTo encBits imgLen) δ)
    (invTime : ℕ → ℕ → ℕ) (t : ℕ)
    (hδ : δ 128 (invTime 128 t) ≤ 1 / (2 : ℝ≥0) ^ 80)
    (adv : Distinguisher)
    (hadv : Game.WithinTimeUpTo encBool (fun m => imgLen m + m) 128 t adv ∧
      ∃ c d evaluate,
        (∀ m input, ProbComp.eval (adv m input) =
          (BitString.uniformList (c * ((encProd encUnary encBits (m, input)).length + 1) ^ d)).map
            (evaluate (m, input))) ∧
        Game.WithinTimeUpTo encBits imgLen 128 (invTime 128 t)
          (wordInverterPrec f evaluate c d (2 ^ 40))) :
    Game.advantage (ProbComp.eval (parityPredictionGame f adv 128))
      (PMF.uniformOfFintype Bool) ≤ 1 / (2 : ℝ≥0) ^ 39 := by
  have h := indistinguishableWithin_parityPrediction_of_wordInverterPrec f imgLen hOWF
    (p := 2 ^ 40) (by positivity) invTime 128 t adv hadv
  refine h.trans ?_
  rw [← NNReal.coe_le_coe]
  have hδr : (δ 128 (invTime 128 t) : ℝ) ≤ 1 / (2 : ℝ) ^ 80 := by
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat] using
      NNReal.coe_le_coe.mpr hδ
  push_cast
  nlinarith

/-- Explicit trivial inverter for `f = id`: return the received image unchanged. -/
@[expose] def idInverter : Inverter :=
  fun _ y => pure y

/-- `idInverter` is uniform strict PPT. -/
theorem isPPT_idInverter : IsPPT encBits idInverter := by
  refine (ComputableInPolyTime.isPPTOn (f := fun p : ℕ × List Bool => p.2)
    (by fun_prop)).congr fun p => by rfl

/-- `idInverter` inverts `f = id` with exact probability `1` at every security parameter `n`. -/
theorem succProbability_inversionGame_id (n : ℕ) :
    Game.succProbability (ProbComp.eval (inversionGame id idInverter n)) = 1 := by
  have heval : ProbComp.eval (inversionGame id idInverter n) = PMF.pure true := by
    simp [inversionGame, inversionExperiment, idInverter, PMF.map, Function.comp_def,
      PMF.bind_const]
  simp [Game.succProbability, heval]

/-- **Non-vacuity (refutation of concrete OWF security for `f = id`)**: there is a monotone
polynomial halting schedule `T` for `idInverter` such that no `Game.SuccWithin` bound `δ` for
`inversionGame id` can have `δ n (T n n) < 1`. -/
theorem gl_nonvacuity_not_succWithin_id {δ : ℕ → ℕ → ℝ≥0}
    (hOWF : Game.SuccWithin (fun inv n => ProbComp.eval (inversionGame id inv n))
      (Game.WithinTimeUpTo encBits id) δ) :
    ∃ T : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T) ∧
      ∀ n, ¬ (δ n (T n n) < 1) := by
  obtain ⟨T₀, hT₀pb, hT₀⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp isPPT_idInverter
  obtain ⟨c, d, hle⟩ := hT₀pb.exists_le
  let T : ℕ → ℕ → ℕ := fun n m => c * (n + m + 1) ^ d
  have hcomp : ComputesInTime encBits T idInverter := hT₀.mono fun n m => hle (n, m)
  refine ⟨T, PolyBounded.of_forall_le c d (fun _ => le_rfl), fun n hlt => ?_⟩
  have hw : Game.WithinTimeUpTo encBits id n (T n n) idInverter :=
    ⟨T, fun m hm => Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by dsimp only [id] at hm; omega) d),
      hcomp⟩
  have h1 := hOWF n (T n n) idInverter hw
  rw [succProbability_inversionGame_id] at h1
  exact not_lt_of_ge h1 hlt

/-- Explicit exact parity predictor for `f = id`: given `(n, x ++ r)`, output `⟨x, r⟩`. -/
@[expose] def idParityPredictor : Distinguisher :=
  fun n input => pure (BitString.listDot (input.take n) (input.drop n))

/-- `idParityPredictor` is uniform strict PPT. -/
theorem isPPT_idParityPredictor : IsPPT encBool idParityPredictor := by
  refine (ComputableInPolyTime.isPPTOn (f := fun p : ℕ × List Bool =>
    BitString.listDot (p.2.take p.1) (p.2.drop p.1)) (by fun_prop)).congr fun p => by rfl

/-- `idParityPredictor` achieves exact parity prediction advantage `1 / 2` against `f = id` at
every security parameter `n`. -/
theorem guessingAdvantage_parityPrediction_id (n : ℕ) :
    Game.guessingAdvantage (ProbComp.eval (parityPredictionGame id idParityPredictor n)) =
      1 / 2 := by
  have heval : ProbComp.eval (parityPredictionGame id idParityPredictor n) = PMF.pure true := by
    simp only [pmf_norm, parityPredictionGame, idParityPredictor, BitString.eval_sampleList, id_eq]
    have hinner : ∀ x ∈ (BitString.uniformList n).support,
        (BitString.uniformList n).bind (fun query =>
          PMF.pure (BitString.listDot ((x ++ query).take n) ((x ++ query).drop n) ==
            BitString.listDot x query)) = PMF.pure true := by
      intro x hx
      have hxlen : x.length = n := BitString.length_of_mem_support_uniformList hx
      have htake (query : List Bool) : (x ++ query).take n = x := by
        rw [← hxlen, List.take_left]
      have hdrop (query : List Bool) : (x ++ query).drop n = query := by
        rw [← hxlen, List.drop_left]
      simp [htake, hdrop, PMF.bind_const]
    rw [PMF.bind_congr_on_support _ _ _ hinner, PMF.bind_const]
  apply NNReal.eq
  rw [Game.coe_guessingAdvantage, heval, Game.coe_succProbability]
  simp only [PMF.pure_apply_self, ENNReal.toReal_one, NNReal.coe_one, NNReal.coe_div,
    NNReal.coe_ofNat]
  norm_num

/-- Asymptotic recovery check: concrete `Game.SuccWithin` one-wayness recovers `OneWay`,
`HardCore`, and `PseudorandomGenerator` for `GoldreichLevin.generator`. -/
theorem gl_asymptotic_recovery {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ word, (f word).length = word.length)
    (hbij : Function.Bijective f) {δ : ℕ → ℕ → ℝ≥0}
    (hOWF : Game.SuccWithin (fun inv n => ProbComp.eval (inversionGame f inv n))
      (Game.WithinTimeUpTo encBits id) δ)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => δ n (T n))) :
    OneWay f ∧ HardCore (paddedFunction f) paddedPredicate ∧
      PseudorandomGenerator (generator f) (fun n => n + 1) :=
  ⟨oneWay_of_succWithin hf PolynomiallyBounded.id hOWF hneg,
    hardCore_padded_of_succWithin hf PolynomiallyBounded.id hOWF hneg,
    pseudorandomGenerator_of_concrete hf hlen hbij hOWF hneg⟩

end GoldreichLevinTests

end CslibFrontierTests.Crypto.ConcreteNrEmGl
