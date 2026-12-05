/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Bot
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NoCheck
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Salted.Correctness
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.SpreadNecessity
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.WordSecurity
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot.Challenge
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.Negligible

/-!
# Concrete `(t, q, ε)` Security for Fujisaki–Okamoto KEM Transforms

This module lifts the Fujisaki–Okamoto (FO) random-oracle KEM security proofs of
[HofheinzHoevelmannsKiltz2017] and the salted-FO correctness hop of
[GlabushHoevelmannsStebila2025] into explicit resource-indexed `Game.IndistinguishableWithin` and
`Game.SuccWithin` bounds, together with concrete non-vacuity refutations and growing-family
asymptotic recoveries:

1. **Concrete error surfaces** (`foNotBotBound`, `foBotBound`, `foNotBotOwBound`, `foBotOwBound`,
   `saltedCorrBound`), their monotonicity lemmas, and negligibility along polynomially bounded
   query schedules `(qG, qH, qD)` for growing `n`-indexed families (avoiding fixed-type vacuity).
2. **Unconditional concrete game hops (`Game.IndistinguishableWithin`)**:
   * `indistinguishableWithin_eagerIndCcaGame_coupledGame`: `FO-notbot` fallback-seed hop
     (`qH / |M n|`).
   * `indistinguishableWithin_cachedCoupledBotGame_simBotGame`: `FO^⊥` correctness hop
     (`(qG + qH + 1) * δ n`).
   * `indistinguishableWithin_eagerIndCcaBotGame_simBotGame`: `FO^⊥` combined CVO + correctness
     hop (`(qG + qH + 1) * δ n + qD * 2 ^ (-γ n)`).
   * `indistinguishableWithin_salted_realHandler_simHandler` and
     `indistinguishable_salted_realHandler_simHandler_of_negligible`: salted-FO `CORR` hop
     (`(qRO + qD) * δ n`) and growing-family asymptotic recovery.
3. **Concrete typed `FO-notbot` and `FO^⊥` conditional reduction step helpers**:
   * From concrete one-wayness (`Game.SuccWithin` on `Scheme.simFilterOwExperiment` over a
     caller-supplied class `WithinOW`, using named budgets `FOOwBudget` and `FOFullOwBudget`):
     `indistinguishableWithin_roIndCcaGame_of_ow_of_reduction_le` and
     `indistinguishableWithin_roIndCcaBotGame_of_ow_of_reduction_le`.
   * From concrete two-stage PKE IND-CPA (`Game.IndistinguishableWithin` on
     `ExplicitCoinPKE.toPKE.cpaExperiment` over a caller-supplied class `WithinCPA`, using named
     budgets `FOTypedBudget` and `FOTypedBotBudget`):
     `indistinguishableWithin_roIndCcaGame_of_reduction_le` and
     `indistinguishableWithin_roIndCcaBotGame_of_reduction_le`.
4. **Concrete non-vacuity refutations (`¬ Game.IndistinguishableWithin`)**:
   * `not_indistinguishableWithin_unspreadScheme_bot`: without `γ`-spreadness, `probeDecapsAdv`
     breaks the `FO^⊥` real-vs-simulator hop with advantage `1 - 1 / |M n|` at `(qG, qH, qD) =
     (0, 0, 1)`.
   * `not_indistinguishableWithin_leakyPKE_noCheck`: without the `T` re-encryption check, `leakAdv`
     breaks `FO-notbot` (`eagerNoCheckGame`) with advantage at least `1 - (k n + 1) / |K n|` at
     `(qG, qH) = (0, k n + 1)`.
5. **Concrete `(t, q, ε)` word-level `WordPKE` conditional reduction step helpers**:
   * Two-stage word-level IND-CPA resource budget `WordCPATime` and time predicate
     `WithinWordCPATimeUpTo` with explicit key, state, and ciphertext length bounds
     (`pkLen`, `stateLen`, `ctLen`), plus uniform strict-PPT schedule extraction
     (`exists_withinWordCPATimeUpTo_of_isPPT`,
     `IsEfficient.exists_withinWordCPATimeUpTo_romCpaReductionWord`,
     `IsEfficient.exists_withinWordCPATimeUpTo_romBotCpaReductionWord`).
   * Named budget record `WordFOBudget`, certified reduction-side schedule extractors
     (`IsEfficient.exists_withinWordFOReduction`, `IsEfficient.exists_withinWordFOBotReduction`),
     and conditional reduction step helpers
     (`WordPKE.indistinguishableWithin_romIndCcaGameWord_of_reduction_le`,
     `WordPKE.indistinguishableWithin_romIndCcaBotGameWord_of_reduction_le`). These take budgets
     directly on `romCpaReductionWord` / `romBotCpaReductionWord` rather than deriving them from
     the outer adversary's halting time; the uniform strict-PPT headlines remain
     `WordPKE.INDCPA.romINDCCA` and `WordPKE.INDCPA.romINDCCABot` in
     `CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.WordSecurity`.

## References

* [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017] (IACR ePrint 2017/604, 2 November 2021),
  Theorems 3.2, 3.3, 3.4 and §3.3.
* [L. Glabush, K. Hövelmanns, D. Stebila, *Tight Multi-challenge Security Reductions for Key
  Encapsulation Mechanisms*][GlabushHoevelmannsStebila2025], Theorem 11 and Figure 11.
-/

public section

namespace Cslib.Crypto.Protocols.FujisakiOkamoto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Section 1: Concrete Error Surfaces and Negligibility -/

/-- Concrete `FO-notbot` ROM IND-CCA advantage bound at message-space size `cardM`, correctness
error `δ`, PKE IND-CPA bound `εCpa`, and explicit `(qG, qH)` query budgets. -/
@[expose] noncomputable def foNotBotBound (cardM : ℕ) (δ εCpa : ℝ≥0) (qG qH : ℕ) : ℝ≥0 :=
  2 * εCpa + ((2 * qH + 2 * (qG + qH) : ℕ) : ℝ≥0) / (cardM : ℝ≥0) +
    2 * ((qG + qH + 1 : ℕ) : ℝ≥0) * δ

/-- Concrete `FO^⊥` ROM IND-CCA advantage bound at message-space size `cardM`, correctness error
`δ`, spread parameter `γ`, PKE IND-CPA bound `εCpa`, and explicit `(qG, qH, qD)` query budgets. -/
@[expose] noncomputable def foBotBound (cardM : ℕ) (δ : ℝ≥0) (γ : ℝ) (εCpa : ℝ≥0)
    (qG qH qD : ℕ) : ℝ≥0 :=
  2 * εCpa + ((2 * (qG + qH) : ℕ) : ℝ≥0) / (cardM : ℝ≥0) +
    2 * ((qG + qH + 1 : ℕ) : ℝ≥0) * δ +
    2 * ((qG + qH + qD : ℕ) : ℝ≥0) * (2 : ℝ≥0) ^ (-γ)

/-- Concrete `FO-notbot` ROM IND-CCA advantage bound from a one-wayness bound `εOw` on
`Scheme.simFilterOwExperiment`. -/
@[expose] noncomputable def foNotBotOwBound (cardM : ℕ) (δ εOw : ℝ≥0) (qG qH : ℕ) : ℝ≥0 :=
  2 * εOw + ((2 * qH : ℕ) : ℝ≥0) / (cardM : ℝ≥0) + 2 * ((qG + qH + 1 : ℕ) : ℝ≥0) * δ

/-- Concrete `FO^⊥` ROM IND-CCA advantage bound from a one-wayness bound `εOw` on
`Scheme.simFilterOwExperiment` with `Scheme.simBotCheck`. -/
@[expose] noncomputable def foBotOwBound (δ : ℝ≥0) (γ : ℝ) (εOw : ℝ≥0) (qG qH qD : ℕ) : ℝ≥0 :=
  2 * εOw + 2 * ((qG + qH + 1 : ℕ) : ℝ≥0) * δ +
    2 * ((qG + qH + qD : ℕ) : ℝ≥0) * (2 : ℝ≥0) ^ (-γ)

/-- Concrete salted-FO `CORR` hop bound `(qRO + qD) * δ`. -/
@[expose] def saltedCorrBound (δ : ℝ≥0) (qRO qD : ℕ) : ℝ≥0 :=
  ((qRO + qD : ℕ) : ℝ≥0) * δ

/-- Monotonicity of `foNotBotBound` in error terms and query counts. -/
theorem foNotBotBound_mono {cardM : ℕ} {δ₁ δ₂ ε₁ ε₂ : ℝ≥0} {qG₁ qG₂ qH₁ qH₂ : ℕ}
    (hδ : δ₁ ≤ δ₂) (hε : ε₁ ≤ ε₂) (hqG : qG₁ ≤ qG₂) (hqH : qH₁ ≤ qH₂) :
    foNotBotBound cardM δ₁ ε₁ qG₁ qH₁ ≤ foNotBotBound cardM δ₂ ε₂ qG₂ qH₂ := by
  unfold foNotBotBound
  gcongr

/-- Monotonicity of `foBotBound` in error terms, spread parameter, and query counts. -/
theorem foBotBound_mono {cardM : ℕ} {δ₁ δ₂ ε₁ ε₂ : ℝ≥0} {γ₁ γ₂ : ℝ}
    {qG₁ qG₂ qH₁ qH₂ qD₁ qD₂ : ℕ}
    (hδ : δ₁ ≤ δ₂) (hγ : γ₂ ≤ γ₁) (hε : ε₁ ≤ ε₂)
    (hqG : qG₁ ≤ qG₂) (hqH : qH₁ ≤ qH₂) (hqD : qD₁ ≤ qD₂) :
    foBotBound cardM δ₁ γ₁ ε₁ qG₁ qH₁ qD₁ ≤ foBotBound cardM δ₂ γ₂ ε₂ qG₂ qH₂ qD₂ := by
  unfold foBotBound
  have hpow : (2 : ℝ≥0) ^ (-γ₁) ≤ (2 : ℝ≥0) ^ (-γ₂) :=
    NNReal.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hγ)
  gcongr

/-- Monotonicity of `saltedCorrBound` in `δ`, `qRO`, and `qD`. -/
theorem saltedCorrBound_mono {δ₁ δ₂ : ℝ≥0} {qRO₁ qRO₂ qD₁ qD₂ : ℕ}
    (hδ : δ₁ ≤ δ₂) (hqRO : qRO₁ ≤ qRO₂) (hqD : qD₁ ≤ qD₂) :
    saltedCorrBound δ₁ qRO₁ qD₁ ≤ saltedCorrBound δ₂ qRO₂ qD₂ := by
  unfold saltedCorrBound
  gcongr

/-- Negligibility of `foNotBotBound` along polynomially bounded query schedules for a growing
family with negligible `εCpa`, `δ`, and `1 / cardM`. -/
theorem negligible_foNotBotBound {cardM qG qH : ℕ → ℕ} {δ εCpa : ℕ → ℝ≥0}
    (hqG : PolynomiallyBounded qG) (hqH : PolynomiallyBounded qH)
    (hδ : Negligible δ) (hε : Negligible εCpa)
    (hcard : Negligible fun n => (cardM n : ℝ≥0)⁻¹) :
    Negligible fun n => foNotBotBound (cardM n) (δ n) (εCpa n) (qG n) (qH n) := by
  have h1 : Negligible fun n => (2 : ℝ≥0) * εCpa n := by
    simpa [Nat.cast_ofNat] using hε.polynomiallyBounded_mul (PolynomiallyBounded.const 2)
  have hpolyM : PolynomiallyBounded fun n => 2 * qH n + 2 * (qG n + qH n) :=
    ((PolynomiallyBounded.const 2).mul hqH).add
      ((PolynomiallyBounded.const 2).mul (hqG.add hqH))
  have h2 : Negligible fun n =>
      ((2 * qH n + 2 * (qG n + qH n) : ℕ) : ℝ≥0) / (cardM n : ℝ≥0) := by
    simpa [div_eq_mul_inv] using hcard.polynomiallyBounded_mul hpolyM
  have hpolyD : PolynomiallyBounded fun n => 2 * (qG n + qH n + 1) :=
    (PolynomiallyBounded.const 2).mul ((hqG.add hqH).add (PolynomiallyBounded.const 1))
  have h3 : Negligible fun n => 2 * ((qG n + qH n + 1 : ℕ) : ℝ≥0) * δ n := by
    simpa [Nat.cast_mul, mul_assoc] using hδ.polynomiallyBounded_mul hpolyD
  exact (h1.add h2).add h3

/-- Negligibility of `foBotBound` along polynomially bounded query schedules for a growing family
with negligible `εCpa`, `δ`, `1 / cardM`, and `2 ^ (-γ n)`. -/
theorem negligible_foBotBound {cardM qG qH qD : ℕ → ℕ} {δ εCpa : ℕ → ℝ≥0} {γ : ℕ → ℝ}
    (hqG : PolynomiallyBounded qG) (hqH : PolynomiallyBounded qH) (hqD : PolynomiallyBounded qD)
    (hδ : Negligible δ) (hε : Negligible εCpa)
    (hcard : Negligible fun n => (cardM n : ℝ≥0)⁻¹)
    (hγ : Negligible fun n => (2 : ℝ≥0) ^ (-γ n)) :
    Negligible fun n => foBotBound (cardM n) (δ n) (γ n) (εCpa n) (qG n) (qH n) (qD n) := by
  have h1 : Negligible fun n => (2 : ℝ≥0) * εCpa n := by
    simpa [Nat.cast_ofNat] using hε.polynomiallyBounded_mul (PolynomiallyBounded.const 2)
  have hpolyM : PolynomiallyBounded fun n => 2 * (qG n + qH n) :=
    (PolynomiallyBounded.const 2).mul (hqG.add hqH)
  have h2 : Negligible fun n => ((2 * (qG n + qH n) : ℕ) : ℝ≥0) / (cardM n : ℝ≥0) := by
    simpa [div_eq_mul_inv] using hcard.polynomiallyBounded_mul hpolyM
  have hpolyD : PolynomiallyBounded fun n => 2 * (qG n + qH n + 1) :=
    (PolynomiallyBounded.const 2).mul ((hqG.add hqH).add (PolynomiallyBounded.const 1))
  have h3 : Negligible fun n => 2 * ((qG n + qH n + 1 : ℕ) : ℝ≥0) * δ n := by
    simpa [Nat.cast_mul, mul_assoc] using hδ.polynomiallyBounded_mul hpolyD
  have hpolyG : PolynomiallyBounded fun n => 2 * (qG n + qH n + qD n) :=
    (PolynomiallyBounded.const 2).mul ((hqG.add hqH).add hqD)
  have h4 : Negligible fun n => 2 * ((qG n + qH n + qD n : ℕ) : ℝ≥0) * (2 : ℝ≥0) ^ (-γ n) := by
    simpa [Nat.cast_mul, mul_assoc] using hγ.polynomiallyBounded_mul hpolyG
  exact ((h1.add h2).add h3).add h4

/-- Negligibility of `saltedCorrBound` along polynomially bounded `(qRO, qD)` schedules when `δ`
is negligible. -/
theorem negligible_saltedCorrBound {qRO qD : ℕ → ℕ} {δ : ℕ → ℝ≥0}
    (hqRO : PolynomiallyBounded qRO) (hqD : PolynomiallyBounded qD) (hδ : Negligible δ) :
    Negligible fun n => saltedCorrBound (δ n) (qRO n) (qD n) :=
  hδ.polynomiallyBounded_mul (hqRO.add hqD)

/-! ### Section 2: Concrete Query-Budget Predicates on Growing Families -/

/-- Query budget `(qG, qH)` on `G` and `H` at security parameter `n` for an `n`-indexed family of
deterministic ROM adversaries. -/
@[expose] def WithinROQueries {PK M R CT K : ℕ → Type} (n : ℕ) (r : ℕ × ℕ)
    (A : ∀ k, ROAdversary (PK k) (M k) (R k) (CT k) (K k)) : Prop :=
  ROQueryBounds (A n) r.1 r.2

/-- Full query budget `(qG, qH, qD)` on `G`, `H`, and decapsulation at security parameter `n` for
an `n`-indexed family of deterministic ROM adversaries. -/
@[expose] def WithinROFullQueries {PK M R CT K : ℕ → Type} (n : ℕ) :
    ℕ × ℕ × ℕ → (∀ k, ROAdversary (PK k) (M k) (R k) (CT k) (K k)) → Prop
  | (qG, qH, qD), A => ROFullQueryBounds (A n) qG qH qD

/-- Query budget `(qG, qH)` on `G` and `H` at security parameter `n` for an `n`-indexed family of
randomized ROM adversaries. -/
@[expose] def WithinRandROQueries {PK M R CT K : ℕ → Type} (n : ℕ) (r : ℕ × ℕ)
    (A : ∀ k, RandomizedROAdversary (PK k) (M k) (R k) (CT k) (K k)) : Prop :=
  (A n).QueryBounds r.1 r.2

/-- Full query budget `(qG, qH, qD)` on `G`, `H`, and decapsulation at security parameter `n` for
an `n`-indexed family of randomized ROM adversaries. -/
@[expose] def WithinRandROFullQueries {PK M R CT K : ℕ → Type} (n : ℕ) :
    ℕ × ℕ × ℕ → (∀ k, RandomizedROAdversary (PK k) (M k) (R k) (CT k) (K k)) → Prop
  | (qG, qH, qD), A => (A n).FullQueryBounds qG qH qD

/-- Separate joint-oracle and decapsulation query budgets `(qRO, qD)` at security parameter `n` for
an `n`-indexed family of salted-FO randomized adversaries. -/
@[expose] def WithinSaltedQueries
    {PK JointPrefix M Salt RejectPrefix Sigma CT K R : ℕ → Type}
    (n : ℕ) (r : ℕ × ℕ)
    (A : ∀ k, Salted.RandomizedAdversary (PK k) (JointPrefix k) (M k) (Salt k)
      (RejectPrefix k) (Sigma k) (CT k) (K k) (R k)) : Prop :=
  (A n).QueryBounded r.1 r.2

/-! ### Section 3: Unconditional Concrete Game Hops (`FO-notbot`, `FO^⊥`, and Salted FO) -/

section ConcreteHops

variable {PK SK M R CT K : ℕ → Type}
variable [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (CT n)]

/-- **Concrete `FO-notbot` fallback-seed hop (`Game.IndistinguishableWithin`)**: for any growing
family of FO schemes with uniform message samplers, `eagerIndCcaGame` and `coupledGame` are within
`qH / |M n|` under `WithinROQueries`. -/
theorem indistinguishableWithin_eagerIndCcaGame_coupledGame
    [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)] [∀ n, Finite (R n)]
    [∀ n, Fintype (CT n)] [∀ n, Finite (K n)]
    (S : ∀ n, Scheme (PK n) (SK n) (M n) (R n) (CT n) (K n))
    (hmsg : ∀ n, ProbComp.eval (S n).sampleMsg = PMF.uniformOfFintype (M n)) (b : Bool) :
    Game.IndistinguishableWithin
      (fun (A : ∀ k, ROAdversary (PK k) (M k) (R k) (CT k) (K k)) n =>
        (S n).eagerIndCcaGame (A n) b)
      (fun A n => ProbComp.eval ((S n).coupledGame (A n) b))
      WithinROQueries
      (fun n (_, qH) => (qH : ℝ≥0) / (Fintype.card (M n) : ℝ≥0)) := by
  intro n ⟨qG, qH⟩ A hq
  rw [← NNReal.coe_le_coe]
  simpa using (S n).advantage_eagerIndCcaGame_coupledGame_le (A n) hq (hmsg n) b

/-- **Concrete `FO^⊥` correctness hop (`Game.IndistinguishableWithin`)**: for any `δ`-correct
growing family of FO schemes, `cachedCoupledBotGame` and `simBotGame` are within
`(qG + qH + 1) * δ n` under `WithinROQueries`. -/
theorem indistinguishableWithin_cachedCoupledBotGame_simBotGame
    [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)]
    (S : ∀ n, Scheme (PK n) (SK n) (M n) (R n) (CT n) (K n))
    {δ : ℕ → ℝ≥0} (hδ : ∀ n, (S n).pke.DeltaCorrect (δ n)) (b : Bool) :
    Game.IndistinguishableWithin
      (fun (A : ∀ k, ROAdversary (PK k) (M k) (R k) (CT k) (K k)) n =>
        ProbComp.eval ((S n).cachedCoupledBotGame (A n) b))
      (fun A n => ProbComp.eval ((S n).simBotGame (A n) b))
      WithinROQueries
      (fun n (qG, qH) => ((qG + qH + 1 : ℕ) : ℝ≥0) * δ n) := by
  intro n ⟨qG, qH⟩ A hq
  rw [← NNReal.coe_le_coe]
  simpa using (S n).advantage_cachedCoupledBotGame_simBotGame_le (A n) hq (hδ n) b

/-- **Concrete `FO^⊥` CVO + correctness hop (`Game.IndistinguishableWithin`)**: for any
`δ`-correct and `γ`-spread growing family of FO schemes, `eagerIndCcaBotGame` and `simBotGame`
are within `(qG + qH + 1) * δ n + qD * 2 ^ (-γ n)` under `WithinROFullQueries`. -/
theorem indistinguishableWithin_eagerIndCcaBotGame_simBotGame
    [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)] [∀ n, Finite (R n)]
    [∀ n, Fintype (CT n)] [∀ n, Finite (K n)]
    (S : ∀ n, Scheme (PK n) (SK n) (M n) (R n) (CT n) (K n))
    {δ : ℕ → ℝ≥0} {γ : ℕ → ℝ}
    (hδ : ∀ n, (S n).pke.DeltaCorrect (δ n)) (hγ : ∀ n, (S n).pke.GammaSpread (γ n))
    (b : Bool) :
    Game.IndistinguishableWithin
      (fun (A : ∀ k, ROAdversary (PK k) (M k) (R k) (CT k) (K k)) n =>
        (S n).eagerIndCcaBotGame (A n) b)
      (fun A n => ProbComp.eval ((S n).simBotGame (A n) b))
      WithinROFullQueries
      (fun n (qG, qH, qD) =>
        ((qG + qH + 1 : ℕ) : ℝ≥0) * δ n + (qD : ℝ≥0) * (2 : ℝ≥0) ^ (-γ n)) := by
  intro n ⟨qG, qH, qD⟩ A hq
  rw [← NNReal.coe_le_coe]
  simpa [NNReal.coe_rpow] using
    (S n).advantage_eagerIndCcaBotGame_simBotGame_le (A n) hq (hδ n) (hγ n) b

end ConcreteHops

section SaltedConcrete

variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K : ℕ → Type}

/-- **Concrete salted-FO `CORR` hop (`Game.IndistinguishableWithin`)**: for any growing `δ`-correct
family of salted FO schemes ([GlabushHoevelmannsStebila2025], Theorem 11 / Fig. 11), the real and
keyless randomized handlers are within `(qRO + qD) * δ n` under `WithinSaltedQueries`. -/
theorem indistinguishableWithin_salted_realHandler_simHandler
    [∀ n, Finite (JointPrefix n)] [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)]
    [∀ n, Finite (Salt n)] [∀ n, Finite (RejectPrefix n)] [∀ n, Finite (Sigma n)]
    [∀ n, Finite (CT n)] [∀ n, Finite (K n)] [∀ n, Finite (R n)]
    [∀ n, DecidableEq (Salted.JointInput (JointPrefix n) (M n) (Salt n))]
    [∀ n, DecidableEq (Salted.RejectionInput (RejectPrefix n) (Sigma n) (CT n) (Salt n))]
    [∀ n, DecidableEq (Salted.Ciphertext (CT n) (Salt n))]
    (S : ∀ n, Salted.Scheme (PK n) (SK n) (M n) (R n) (CT n)
      (JointPrefix n) (Salt n) (RejectPrefix n) (Sigma n) (K n))
    (challengeSetup : ∀ n, PK n → ProbComp (Salted.Ciphertext (CT n) (Salt n) × K n))
    {δ : ℕ → ℝ≥0} (hδ : ∀ n, (S n).pke.DeltaCorrect (δ n)) :
    Game.IndistinguishableWithin
      (fun (A : ∀ k, Salted.RandomizedAdversary (PK k) (JointPrefix k) (M k) (Salt k)
        (RejectPrefix k) (Sigma k) (CT k) (K k) (R k)) n =>
        (S n).randomizedRealHandlerGame (challengeSetup n) (A n))
      (fun A n => (S n).randomizedSimHandlerGame (challengeSetup n) (A n))
      WithinSaltedQueries
      (fun n (qRO, qD) => saltedCorrBound (δ n) qRO qD) := by
  intro n ⟨qRO, qD⟩ A hq
  rw [← NNReal.coe_le_coe]
  simpa [saltedCorrBound] using
    (S n).advantage_randomizedRealHandler_simHandler_le (challengeSetup n) (A n) hq (hδ n)

/-- **Growing-family asymptotic recovery for the salted-FO `CORR` hop**: when `δ` is negligible,
any family of salted-FO adversaries with polynomially bounded `(qRO, qD)` query schedules has
negligible distinguishing advantage between `randomizedRealHandlerGame` and
`randomizedSimHandlerGame`. -/
theorem indistinguishable_salted_realHandler_simHandler_of_negligible
    [∀ n, Finite (JointPrefix n)] [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)]
    [∀ n, Finite (Salt n)] [∀ n, Finite (RejectPrefix n)] [∀ n, Finite (Sigma n)]
    [∀ n, Finite (CT n)] [∀ n, Finite (K n)] [∀ n, Finite (R n)]
    [∀ n, DecidableEq (Salted.JointInput (JointPrefix n) (M n) (Salt n))]
    [∀ n, DecidableEq (Salted.RejectionInput (RejectPrefix n) (Sigma n) (CT n) (Salt n))]
    [∀ n, DecidableEq (Salted.Ciphertext (CT n) (Salt n))]
    (S : ∀ n, Salted.Scheme (PK n) (SK n) (M n) (R n) (CT n)
      (JointPrefix n) (Salt n) (RejectPrefix n) (Sigma n) (K n))
    (challengeSetup : ∀ n, PK n → ProbComp (Salted.Ciphertext (CT n) (Salt n) × K n))
    {δ : ℕ → ℝ≥0} (hδ : ∀ n, (S n).pke.DeltaCorrect (δ n)) (hδneg : Negligible δ) :
    Game.Indistinguishable
      (fun (A : ∀ k, Salted.RandomizedAdversary (PK k) (JointPrefix k) (M k) (Salt k)
        (RejectPrefix k) (Sigma k) (CT k) (K k) (R k)) n =>
        (S n).randomizedRealHandlerGame (challengeSetup n) (A n))
      (fun A n => (S n).randomizedSimHandlerGame (challengeSetup n) (A n))
      (fun A => ∃ qRO qD : ℕ → ℕ, PolynomiallyBounded qRO ∧ PolynomiallyBounded qD ∧
        ∀ n, (A n).QueryBounded (qRO n) (qD n)) := by
  refine (indistinguishableWithin_salted_realHandler_simHandler
      S challengeSetup hδ).indistinguishable
    (fun r : ℕ → ℕ × ℕ =>
      PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2))
    (fun A ⟨qRO, qD, hqRO, hqD, hbounds⟩ =>
      ⟨fun n => (qRO n, qD n), ⟨hqRO, hqD⟩, hbounds⟩)
    (fun r ⟨hqRO, hqD⟩ => negligible_saltedCorrBound hqRO hqD hδneg)

end SaltedConcrete

/-! ### Section 4: Concrete Typed `FO-notbot` and `FO^⊥` Security (from OW and IND-CPA) -/

section TypedConcrete

variable {PK SK M R CT K : ℕ → Type}
variable [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (CT n)]

/-- Resource budget for conditional `FO-notbot` one-wayness reduction step helpers. -/
structure FOOwBudget (ρ : Type) where
  /-- Random-oracle `G` query budget. -/
  qG : ℕ
  /-- Random-oracle `H` query budget. -/
  qH : ℕ
  /-- Caller-supplied one-wayness resource parameter. -/
  ow : ρ

/-- Resource budget for conditional `FO^⊥` one-wayness reduction step helpers. -/
structure FOFullOwBudget (ρ : Type) where
  /-- Random-oracle `G` query budget. -/
  qG : ℕ
  /-- Random-oracle `H` query budget. -/
  qH : ℕ
  /-- Decapsulation query budget. -/
  qD : ℕ
  /-- Caller-supplied one-wayness resource parameter. -/
  ow : ρ

/-- Resource budget for conditional typed `FO-notbot` IND-CPA reduction step helpers. -/
structure FOTypedBudget (ρ : Type) where
  /-- Random-oracle `G` query budget. -/
  qG : ℕ
  /-- Random-oracle `H` query budget. -/
  qH : ℕ
  /-- Caller-supplied IND-CPA resource parameter. -/
  cpa : ρ

/-- Resource budget for conditional typed `FO^⊥` IND-CPA reduction step helpers. -/
structure FOTypedBotBudget (ρ : Type) where
  /-- Random-oracle `G` query budget. -/
  qG : ℕ
  /-- Random-oracle `H` query budget. -/
  qH : ℕ
  /-- Decapsulation query budget. -/
  qD : ℕ
  /-- Caller-supplied IND-CPA resource parameter. -/
  cpa : ρ

private theorem advantage_double_triangle_le (gReal0 gSim0 gSim1 gReal1 : Game) :
    (Game.advantage gReal0 gReal1 : ℝ) ≤
      (Game.advantage gReal0 gSim0 : ℝ) +
      (Game.advantage gSim0 gSim1 : ℝ) +
      (Game.advantage gReal1 gSim1 : ℝ) := by
  have htri1 : (Game.advantage gReal0 gReal1 : ℝ) ≤
      (Game.advantage gReal0 gSim0 : ℝ) + (Game.advantage gSim0 gReal1 : ℝ) :=
    NNReal.coe_le_coe.mpr (Game.advantage_triangle gReal0 gSim0 gReal1)
  have htri2 : (Game.advantage gSim0 gReal1 : ℝ) ≤
      (Game.advantage gSim0 gSim1 : ℝ) + (Game.advantage gReal1 gSim1 : ℝ) := by
    rw [← Game.advantage_comm gSim1 gReal1]
    exact NNReal.coe_le_coe.mpr (Game.advantage_triangle gSim0 gSim1 gReal1)
  linarith

/-- Reduction step helper for concrete `FO-notbot` IND-CCA security from concrete one-wayness
over a caller-supplied OW admissibility class `WithinOW` (`Game.SuccWithin` on
`Scheme.simFilterOwExperiment`): composing the fallback-seed hop and challenge hop yields
`foNotBotOwBound`. -/
theorem indistinguishableWithin_roIndCcaGame_of_ow_of_reduction_le
    [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)] [∀ n, Finite (R n)]
    [∀ n, Finite (CT n)] [∀ n, Finite (K n)]
    (S : ∀ n, Scheme (PK n) (SK n) (M n) (R n) (CT n) (K n))
    (hmsg : ∀ n, ProbComp.eval (S n).sampleMsg = PMF.uniformOfFintype (M n))
    {δ : ℕ → ℝ≥0} (hδ : ∀ n, (S n).pke.DeltaCorrect (δ n))
    {ρ : Type} {WithinOW : ℕ → ρ → (∀ k, ROAdversary (PK k) (M k) (R k) (CT k) (K k)) → Prop}
    {εOw : ℕ → ρ → ℝ≥0}
    (how : Game.SuccWithin
      (fun (A : ∀ k, ROAdversary (PK k) (M k) (R k) (CT k) (K k)) n =>
        ProbComp.eval ((S n).simFilterOwExperiment (fun _ _ _ => true) (A n)))
      WithinOW εOw) :
    Game.IndistinguishableWithin
      (fun (A : ∀ k, ROAdversary (PK k) (M k) (R k) (CT k) (K k)) n =>
        ProbComp.eval ((S n).roIndCcaGame (A n) false))
      (fun A n => ProbComp.eval ((S n).roIndCcaGame (A n) true))
      (fun n (b : FOOwBudget ρ) A => ROQueryBounds (A n) b.qG b.qH ∧ WithinOW n b.ow A)
      (fun n b => foNotBotOwBound (Fintype.card (M n)) (δ n) (εOw n b.ow) b.qG b.qH) := by
  intro n b A ⟨hq, howA⟩
  have : Fintype (CT n) := Fintype.ofFinite (CT n)
  have h1 := (S n).eval_roIndCcaGame_eq_eagerIndCcaGame (A n) false ▸
    (S n).advantage_eagerIndCcaGame_coupledGame_le (A n) hq (hmsg n) false
  have h2 := (S n).advantage_coupledGame_le (A n) hq (hδ n)
  have h3 := (S n).eval_roIndCcaGame_eq_eagerIndCcaGame (A n) true ▸
    (S n).advantage_eagerIndCcaGame_coupledGame_le (A n) hq (hmsg n) true
  have how' : Pr[(S n).simFilterOwExperiment (fun _ _ _ => true) (A n)] ≤ (εOw n b.ow : ℝ) := by
    simpa [Game.coe_succProbability] using NNReal.coe_le_coe.mpr (how n b.ow A howA)
  have htri := advantage_double_triangle_le
    (ProbComp.eval ((S n).roIndCcaGame (A n) false))
    (ProbComp.eval ((S n).coupledGame (A n) false))
    (ProbComp.eval ((S n).coupledGame (A n) true))
    (ProbComp.eval ((S n).roIndCcaGame (A n) true))
  rw [← NNReal.coe_le_coe]
  simp only [Nat.cast_add, Nat.cast_one] at h2
  simp only [foNotBotOwBound, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_ofNat, NNReal.coe_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hdiv : (2 : ℝ) * ↑b.qH / ↑(Fintype.card (M n)) =
      ↑b.qH / ↑(Fintype.card (M n)) + ↑b.qH / ↑(Fintype.card (M n)) := by ring
  linarith

/-- Reduction step helper for concrete `FO^⊥` IND-CCA security from concrete one-wayness over
a caller-supplied OW admissibility class `WithinOW` (`Game.SuccWithin` on
`Scheme.simFilterOwExperiment` with `Scheme.simBotCheck`): composing the CVO + correctness hop
and the `FO^⊥` challenge hop yields `foBotOwBound`. -/
theorem indistinguishableWithin_roIndCcaBotGame_of_ow_of_reduction_le
    [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)] [∀ n, Finite (R n)]
    [∀ n, Finite (CT n)] [∀ n, Finite (K n)]
    (S : ∀ n, Scheme (PK n) (SK n) (M n) (R n) (CT n) (K n))
    {δ : ℕ → ℝ≥0} {γ : ℕ → ℝ}
    (hδ : ∀ n, (S n).pke.DeltaCorrect (δ n)) (hγ : ∀ n, (S n).pke.GammaSpread (γ n))
    {ρ : Type} {WithinOW : ℕ → ρ → (∀ k, ROAdversary (PK k) (M k) (R k) (CT k) (K k)) → Prop}
    {εOw : ℕ → ρ → ℝ≥0}
    (how : Game.SuccWithin
      (fun (A : ∀ k, ROAdversary (PK k) (M k) (R k) (CT k) (K k)) n =>
        ProbComp.eval ((S n).simFilterOwExperiment (Scheme.simBotCheck (S n).pke) (A n)))
      WithinOW εOw) :
    Game.IndistinguishableWithin
      (fun (A : ∀ k, ROAdversary (PK k) (M k) (R k) (CT k) (K k)) n =>
        ProbComp.eval ((S n).roIndCcaBotGame (A n) false))
      (fun A n => ProbComp.eval ((S n).roIndCcaBotGame (A n) true))
      (fun n (b : FOFullOwBudget ρ) A =>
        ROFullQueryBounds (A n) b.qG b.qH b.qD ∧ WithinOW n b.ow A)
      (fun n b => foBotOwBound (δ n) (γ n) (εOw n b.ow) b.qG b.qH b.qD) := by
  intro n b A ⟨hq, howA⟩
  have : Fintype (CT n) := Fintype.ofFinite (CT n)
  have h1 := (S n).eval_roIndCcaBotGame_eq_eagerIndCcaBotGame (A n) false ▸
    (S n).advantage_eagerIndCcaBotGame_simBotGame_le (A n) hq (hδ n) (hγ n) false
  have h2 := (S n).advantage_simBotGame_le (A n) hq.1 (hγ n)
  have h3 := (S n).eval_roIndCcaBotGame_eq_eagerIndCcaBotGame (A n) true ▸
    (S n).advantage_eagerIndCcaBotGame_simBotGame_le (A n) hq (hδ n) (hγ n) true
  have how' : Pr[(S n).simFilterOwExperiment (Scheme.simBotCheck (S n).pke) (A n)] ≤
      (εOw n b.ow : ℝ) := by
    simpa [Game.coe_succProbability] using NNReal.coe_le_coe.mpr (how n b.ow A howA)
  have htri := advantage_double_triangle_le
    (ProbComp.eval ((S n).roIndCcaBotGame (A n) false))
    (ProbComp.eval ((S n).simBotGame (A n) false))
    (ProbComp.eval ((S n).simBotGame (A n) true))
    (ProbComp.eval ((S n).roIndCcaBotGame (A n) true))
  rw [← NNReal.coe_le_coe]
  simp only [Nat.cast_add, Nat.cast_one] at h1 h3
  simp only [foBotOwBound, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat,
    NNReal.coe_one, NNReal.coe_rpow, Nat.cast_add, Nat.cast_one]
  have hγ_split : (2 : ℝ) * (↑b.qG + ↑b.qH + ↑b.qD) * (2 : ℝ) ^ (-γ n) =
      2 * ((↑b.qG + ↑b.qH) * (2 : ℝ) ^ (-γ n)) + ↑b.qD * (2 : ℝ) ^ (-γ n) +
      ↑b.qD * (2 : ℝ) ^ (-γ n) := by ring
  linarith

/-- Reduction step helper for concrete typed `FO-notbot` IND-CCA security from concrete PKE
IND-CPA over a caller-supplied class `WithinCPA` ([HofheinzHoevelmannsKiltz2017], Theorems 3.2
and 3.4). Because the admitted class constrains the constructed reduction
`Scheme.romCpaReduction`, this serves as a finite conditional reduction step helper rather than a
standalone security theorem. -/
theorem indistinguishableWithin_roIndCcaGame_of_reduction_le
    [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)] [∀ n, Finite (R n)]
    [∀ n, Finite (CT n)] [∀ n, Finite (K n)]
    (P : ∀ n, ExplicitCoinPKE (PK n) (SK n) (M n) (R n) (CT n))
    (sampleMsg : ∀ n, ProbComp (M n)) (sampleKey : ∀ n, ProbComp (K n))
    (hmsg : ∀ n, ProbComp.eval (sampleMsg n) = PMF.uniformOfFintype (M n))
    {δ : ℕ → ℝ≥0} (hδ : ∀ n, (P n).DeltaCorrect (δ n))
    {ρ : Type}
    {WithinCPA : ℕ → ρ →
      (∀ k, TwoStage (PK k) (MessagePair (M k)) (CT k) Bool (PK k × M k)) → Prop}
    {εCpa : ℕ → ρ → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun (B : ∀ k, TwoStage (PK k) (MessagePair (M k)) (CT k) Bool (PK k × M k)) n =>
        ProbComp.eval ((P n).toPKE.cpaExperiment (fun _ _ _ => true) (B n) false))
      (fun B n => ProbComp.eval ((P n).toPKE.cpaExperiment (fun _ _ _ => true) (B n) true))
      WithinCPA εCpa) :
    Game.IndistinguishableWithin
      (fun (A : ∀ k, RandomizedROAdversary (PK k) (M k) (R k) (CT k) (K k)) n =>
        ProbComp.eval ((A n).play (⟨P n, sampleMsg n, sampleKey n⟩ :
          Scheme (PK n) (SK n) (M n) (R n) (CT n) (K n)).roIndCcaGame false))
      (fun A n =>
        ProbComp.eval ((A n).play (⟨P n, sampleMsg n, sampleKey n⟩ :
          Scheme (PK n) (SK n) (M n) (R n) (CT n) (K n)).roIndCcaGame true))
      (fun n (b : FOTypedBudget ρ) A => (A n).QueryBounds b.qG b.qH ∧
        WithinCPA n b.cpa (fun k =>
          (⟨P k, sampleMsg k, sampleKey k⟩ :
            Scheme (PK k) (SK k) (M k) (R k) (CT k) (K k)).romCpaReduction (A k)))
      (fun n b => foNotBotBound (Fintype.card (M n)) (δ n) (εCpa n b.cpa) b.qG b.qH) := by
  intro n b A ⟨hq, hcpaW⟩
  let S (k : ℕ) : Scheme (PK k) (SK k) (M k) (R k) (CT k) (K k) :=
    ⟨P k, sampleMsg k, sampleKey k⟩
  have hle := (S n).indCcaRomAdvantage_le (A n) hq (hmsg n) (hδ n)
  simp only [Scheme.indCcaRomAdvantage, Experiment.advantage] at hle
  have hred : ((P n).cpaAdvantage ((S n).romCpaReduction (A n)) : ℝ) ≤ (εCpa n b.cpa : ℝ) := by
    exact_mod_cast hcpa n b.cpa (fun k => (S k).romCpaReduction (A k)) hcpaW
  dsimp only [S] at hle
  simp only [Nat.cast_add, Nat.cast_one] at hle
  rw [← NNReal.coe_le_coe]
  simp only [foNotBotBound, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_ofNat, NNReal.coe_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  linarith

/-- Reduction step helper for concrete typed `FO^⊥` IND-CCA security from concrete PKE
IND-CPA over a caller-supplied class `WithinCPA` ([HofheinzHoevelmannsKiltz2017], Theorems 3.2
and 3.3). Because the admitted class constrains the constructed reduction
`Scheme.romBotCpaReduction`, this serves as a finite conditional reduction step helper rather than
a standalone security theorem. -/
theorem indistinguishableWithin_roIndCcaBotGame_of_reduction_le
    [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)] [∀ n, Finite (R n)]
    [∀ n, Finite (CT n)] [∀ n, Finite (K n)]
    (P : ∀ n, ExplicitCoinPKE (PK n) (SK n) (M n) (R n) (CT n))
    (sampleMsg : ∀ n, ProbComp (M n)) (sampleKey : ∀ n, ProbComp (K n))
    (hmsg : ∀ n, ProbComp.eval (sampleMsg n) = PMF.uniformOfFintype (M n))
    {δ : ℕ → ℝ≥0} {γ : ℕ → ℝ}
    (hδ : ∀ n, (P n).DeltaCorrect (δ n)) (hγ : ∀ n, (P n).GammaSpread (γ n))
    {ρ : Type}
    {WithinCPA : ℕ → ρ →
      (∀ k, TwoStage (PK k) (MessagePair (M k)) (CT k) Bool (PK k × M k)) → Prop}
    {εCpa : ℕ → ρ → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun (B : ∀ k, TwoStage (PK k) (MessagePair (M k)) (CT k) Bool (PK k × M k)) n =>
        ProbComp.eval ((P n).toPKE.cpaExperiment (fun _ _ _ => true) (B n) false))
      (fun B n => ProbComp.eval ((P n).toPKE.cpaExperiment (fun _ _ _ => true) (B n) true))
      WithinCPA εCpa) :
    Game.IndistinguishableWithin
      (fun (A : ∀ k, RandomizedROAdversary (PK k) (M k) (R k) (CT k) (K k)) n =>
        ProbComp.eval ((A n).play (⟨P n, sampleMsg n, sampleKey n⟩ :
          Scheme (PK n) (SK n) (M n) (R n) (CT n) (K n)).roIndCcaBotGame false))
      (fun A n =>
        ProbComp.eval ((A n).play (⟨P n, sampleMsg n, sampleKey n⟩ :
          Scheme (PK n) (SK n) (M n) (R n) (CT n) (K n)).roIndCcaBotGame true))
      (fun n (b : FOTypedBotBudget ρ) A => (A n).FullQueryBounds b.qG b.qH b.qD ∧
        WithinCPA n b.cpa (fun k =>
          (⟨P k, sampleMsg k, sampleKey k⟩ :
            Scheme (PK k) (SK k) (M k) (R k) (CT k) (K k)).romBotCpaReduction (A k)))
      (fun n b => foBotBound (Fintype.card (M n)) (δ n) (γ n) (εCpa n b.cpa) b.qG b.qH b.qD) := by
  intro n b A ⟨hq, hcpaW⟩
  let S (k : ℕ) : Scheme (PK k) (SK k) (M k) (R k) (CT k) (K k) :=
    ⟨P k, sampleMsg k, sampleKey k⟩
  have hle := (S n).indCcaBotAdvantage_le (A n) hq (hmsg n) (hδ n) (hγ n)
  simp only [Scheme.indCcaBotAdvantage, Experiment.advantage] at hle
  have hred : ((P n).cpaAdvantage ((S n).romBotCpaReduction (A n)) : ℝ) ≤ (εCpa n b.cpa : ℝ) := by
    exact_mod_cast hcpa n b.cpa (fun k => (S k).romBotCpaReduction (A k)) hcpaW
  dsimp only [S] at hle
  simp only [Nat.cast_add, Nat.cast_one] at hle
  rw [← NNReal.coe_le_coe]
  simp only [foBotBound, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_ofNat, NNReal.coe_one, NNReal.coe_rpow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  have hγ_eq : (2 : ℝ) * ((↑b.qG + ↑b.qH + ↑b.qD) * (2 : ℝ) ^ (-γ n)) =
      2 * (↑b.qG + ↑b.qH + ↑b.qD) * (2 : ℝ) ^ (-γ n) := by ring
  linarith

end TypedConcrete

/-! ### Section 5: Concrete Non-Vacuity Refutations (`SpreadNecessity` and `NoCheck`) -/

section Refutations

/-- **Concrete spread-necessity refutation (`¬ Game.IndistinguishableWithin`)**: for any
`unspreadScheme` family over uniform message spaces `M n`, the 1-decapsulation-query adversary
`probeDecapsAdv` (`(qG, qH, qD) = (0, 0, 1)`) refutes any concrete real-vs-simulator bound
strictly smaller than `1 - 1 / |M n|`. -/
theorem not_indistinguishableWithin_unspreadScheme_bot
    {PK SK M R CT K : ℕ → Type}
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (CT n)]
    [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)] [∀ n, Finite (R n)]
    [∀ n, Fintype (CT n)] [∀ n, Finite (K n)]
    (P : ∀ n, ExplicitCoinPKE (PK n) (SK n) (M n) (R n) (CT n))
    (m₀ : ∀ n, M n) (sampleMsg : ∀ n, ProbComp (M n)) (sampleKey : ∀ n, ProbComp (K n))
    (hmsg : ∀ n, ProbComp.eval (sampleMsg n) = PMF.uniformOfFintype (M n))
    (b : Bool) {ε : ℕ → ℕ × ℕ × ℕ → ℝ≥0} {n : ℕ}
    (hlt : (ε n (0, 0, 1) : ℝ) < 1 - 1 / Fintype.card (M n)) :
    ¬ Game.IndistinguishableWithin
      (fun (A : ∀ k, ROAdversary (PK k) (M k) (R k) (Option (CT k)) (K k)) k =>
        (unspreadScheme (P k) (m₀ k) (sampleMsg k) (sampleKey k)).eagerIndCcaBotGame (A k) b)
      (fun A k =>
        ProbComp.eval
          ((unspreadScheme (P k) (m₀ k) (sampleMsg k) (sampleKey k)).simBotGame (A k) b))
      WithinROFullQueries ε := by
  intro hind
  have hle : (Game.advantage
      ((unspreadScheme (P n) (m₀ n) (sampleMsg n) (sampleKey n)).eagerIndCcaBotGame
        probeDecapsAdv b)
      (ProbComp.eval
        ((unspreadScheme (P n) (m₀ n) (sampleMsg n) (sampleKey n)).simBotGame
          probeDecapsAdv b)) : ℝ) ≤ (ε n (0, 0, 1) : ℝ) := by
    exact_mod_cast hind n (0, 0, 1) (fun _ => probeDecapsAdv) roFullQueryBounds_probeDecapsAdv
  rw [advantage_eagerIndCcaBotGame_simBotGame_probeDecapsAdv
    (P n) (m₀ n) (sampleMsg n) (sampleKey n) (hmsg n) b] at hle
  linarith

/-- **Concrete re-encryption-check necessity refutation (`¬ Game.IndistinguishableWithin`)**:
without the `T` re-encryption check (`Scheme.eagerNoCheckGame`), `leakAdv` (`(qG, qH) =
(0, k n + 1)`) refutes any concrete IND-CCA bound strictly smaller than
`1 - (k n + 1) / |K n|` over `leakyPKE (P n)`. -/
theorem not_indistinguishableWithin_leakyPKE_noCheck
    {PK SK R CT K : ℕ → Type} (k : ℕ → ℕ)
    [∀ n, DecidableEq (CT n)]
    [∀ n, Finite (R n)] [∀ n, Fintype (CT n)] [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (P : ∀ n, ExplicitCoinPKE (PK n) (SK n) (Fin (k n) → Bool) (R n) (CT n))
    (sampleMsg : ∀ n, ProbComp (Fin (k n) → Bool)) (sampleKey : ∀ n, ProbComp (K n))
    (hkey : ∀ n, ProbComp.eval (sampleKey n) = PMF.uniformOfFintype (K n))
    (hcorr : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (P n).keyGen).support → ∀ m,
      ∀ r ∈ (ProbComp.eval (P n).sampleCoins).support, (P n).dec sk ((P n).encDet pk m r) = some m)
    {ε : ℕ → ℕ × ℕ → ℝ≥0} {n : ℕ}
    (hlt : (ε n (0, k n + 1) : ℝ) < 1 - ((k n : ℝ) + 1) / Fintype.card (K n)) :
    ¬ Game.IndistinguishableWithin
      (fun (A : ∀ j, ROAdversary (PK j) (Fin (k j) → Bool) (R j)
        (CT j × Option (Fin (k j))) (K j)) j =>
        (⟨leakyPKE (P j), sampleMsg j, sampleKey j⟩ :
          Scheme (PK j) (SK j) (Fin (k j) → Bool) (R j)
            (CT j × Option (Fin (k j))) (K j)).eagerNoCheckGame (A j) false)
      (fun A j =>
        (⟨leakyPKE (P j), sampleMsg j, sampleKey j⟩ :
          Scheme (PK j) (SK j) (Fin (k j) → Bool) (R j)
            (CT j × Option (Fin (k j))) (K j)).eagerNoCheckGame (A j) true)
      WithinROQueries ε := by
  classical
  intro hind
  have hle : (Game.advantage
      ((⟨leakyPKE (P n), sampleMsg n, sampleKey n⟩ :
        Scheme (PK n) (SK n) (Fin (k n) → Bool) (R n)
          (CT n × Option (Fin (k n))) (K n)).eagerNoCheckGame leakAdv false)
      ((⟨leakyPKE (P n), sampleMsg n, sampleKey n⟩ :
        Scheme (PK n) (SK n) (Fin (k n) → Bool) (R n)
          (CT n × Option (Fin (k n))) (K n)).eagerNoCheckGame leakAdv true) : ℝ) ≤
      (ε n (0, k n + 1) : ℝ) := by
    exact_mod_cast hind n (0, k n + 1) (fun _ => leakAdv) roQueryBounds_leakAdv
  have hlb := advantage_eagerNoCheckGame_leakAdv (P n) (sampleMsg n) (sampleKey n)
    (hkey n) (hcorr n)
  linarith

end Refutations

/-! ### Section 6: Concrete `(t, q, ε)` Word-Level `WordPKE` Security and Asymptotic Recovery -/

namespace WordPKE

/-- Concrete halting-time budget `(chooseTime, guessTime)` for two-stage word-level IND-CPA
adversaries. -/
structure WordCPATime where
  /-- Step bound for the first stage (`choose`) on bounded public keys. -/
  chooseTime : ℕ
  /-- Step bound for the second stage (`guess`) on bounded state and ciphertexts. -/
  guessTime : ℕ

/-- Concrete two-stage halting-time predicate at security parameter `n` for word-level IND-CPA
adversaries `B : Encryption.WordAdversary`:
* `B.choose` halts within `t.chooseTime` steps on all public keys of length at most `pkLen n`;
* `B.guess` halts within `t.guessTime` steps on all saved states of length at most `stateLen n`
  and ciphertexts of length at most `ctLen n`. -/
@[expose] def WithinWordCPATimeUpTo (pkLen stateLen ctLen : ℕ → ℕ) (n : ℕ) (t : WordCPATime)
    (B : Encryption.WordAdversary) : Prop :=
  (∃ T₁ : ℕ → ℕ → ℕ, (∀ m ≤ pkLen n, T₁ n m ≤ t.chooseTime) ∧
      ComputesInTime (Encryption.encChoiceOut encBits) T₁ B.choose) ∧
  (∃ T₂ : ℕ × List Bool × List Bool → ℕ,
      (∀ st ct, st.length ≤ stateLen n → ct.length ≤ ctLen n → T₂ (n, st, ct) ≤ t.guessTime) ∧
      ComputesInTimeOn Encryption.encGuessInput encBool T₂
        (fun (n', st, ct) => B.guess n' st ct))

/-- Every uniform strict-PPT `Encryption.WordAdversary` admits polynomially bounded concrete step
schedules `(T₁, T₂)` satisfying `WithinWordCPATimeUpTo pkLen stateLen ctLen`. -/
theorem exists_withinWordCPATimeUpTo_of_isPPT
    {pkLen stateLen ctLen : ℕ → ℕ}
    (hpk : PolynomiallyBounded pkLen) (hstate : PolynomiallyBounded stateLen)
    (hct : PolynomiallyBounded ctLen)
    {B : Encryption.WordAdversary} (hB : Encryption.AdversaryOf.IsPPT encBits B) :
    ∃ T₁ T₂ : ℕ → ℕ, PolynomiallyBounded T₁ ∧ PolynomiallyBounded T₂ ∧
      ∀ n, WithinWordCPATimeUpTo pkLen stateLen ctLen n ⟨T₁ n, T₂ n⟩ B := by
  obtain ⟨S₁, hS₁poly, hS₁⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hB.choose
  obtain ⟨c₁, d₁, hc₁⟩ := hS₁poly.exists_le
  obtain ⟨S₂, hS₂poly, hS₂⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hB.guess
  obtain ⟨c₂, d₂, hc₂⟩ := hS₂poly.exists_le
  let T₁ : ℕ → ℕ := fun n => c₁ * (n + pkLen n + 1) ^ d₁
  let T₂ : ℕ → ℕ := fun n => c₂ * (2 * n + 2 * stateLen n + ctLen n + 3) ^ d₂
  have hT₁ : PolynomiallyBounded T₁ :=
    (PolynomiallyBounded.const c₁).mul
      (((PolynomiallyBounded.id.add hpk).add (PolynomiallyBounded.const 1)).pow d₁)
  have hT₂ : PolynomiallyBounded T₂ :=
    (PolynomiallyBounded.const c₂).mul
      (((((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).add
        ((PolynomiallyBounded.const 2).mul hstate)).add hct |>.add
          (PolynomiallyBounded.const 3)).pow d₂)
  refine ⟨T₁, T₂, hT₁, hT₂,
    fun n => ⟨⟨S₁, fun m hm => ?_, hS₁⟩, ⟨S₂, fun st ct hst hct' => ?_, hS₂⟩⟩⟩
  · exact (hc₁ (n, m)).trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega) d₁))
  · have hlen : (Encryption.encGuessInput (n, st, ct)).length ≤
        2 * n + 2 * stateLen n + ctLen n + 2 := by
      simp only [Encryption.encGuessInput, length_encProd, encUnary_apply, List.length_replicate,
        encBits_apply]
      omega
    exact (hc₂ (n, st, ct)).trans (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by omega) d₂))

/-- Schedule extraction for the certified `FO-notbot` word IND-CPA reduction
`WordPKE.romCpaReductionWord`: every `IsOraclePPT` CCA adversary induces polynomially bounded
step schedules `(T₁, T₂)` under `WithinWordCPATimeUpTo`. -/
theorem IsEfficient.exists_withinWordCPATimeUpTo_romCpaReductionWord
    {P : WordPKE} (hP : P.IsEfficient) {keyLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {pkLen stateLen ctLen : ℕ → ℕ}
    (hpk : PolynomiallyBounded pkLen) (hstate : PolynomiallyBounded stateLen)
    (hct : PolynomiallyBounded ctLen)
    {A : ℕ → List Bool → WordOracleComp CCAOp Bool} (hA : IsOraclePPT encBool A) :
    ∃ T₁ T₂ : ℕ → ℕ, PolynomiallyBounded T₁ ∧ PolynomiallyBounded T₂ ∧
      ∀ n, WithinWordCPATimeUpTo pkLen stateLen ctLen n ⟨T₁ n, T₂ n⟩
        (P.romCpaReductionWord keyLen A) :=
  exists_withinWordCPATimeUpTo_of_isPPT hpk hstate hct (hP.isPPT_romCpaReductionWord hkeyLen hA)

/-- Schedule extraction for the certified `FO^⊥` word IND-CPA reduction
`WordPKE.romBotCpaReductionWord`: every `IsOraclePPT` CCA adversary induces polynomially bounded
step schedules `(T₁, T₂)` under `WithinWordCPATimeUpTo`. -/
theorem IsEfficient.exists_withinWordCPATimeUpTo_romBotCpaReductionWord
    {P : WordPKE} (hP : P.IsEfficient) {keyLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {pkLen stateLen ctLen : ℕ → ℕ}
    (hpk : PolynomiallyBounded pkLen) (hstate : PolynomiallyBounded stateLen)
    (hct : PolynomiallyBounded ctLen)
    {A : ℕ → List Bool → WordOracleComp CCAOp Bool} (hA : IsOraclePPT encBool A) :
    ∃ T₁ T₂ : ℕ → ℕ, PolynomiallyBounded T₁ ∧ PolynomiallyBounded T₂ ∧
      ∀ n, WithinWordCPATimeUpTo pkLen stateLen ctLen n ⟨T₁ n, T₂ n⟩
        (P.romBotCpaReductionWord keyLen A) :=
  exists_withinWordCPATimeUpTo_of_isPPT hpk hstate hct
    (hP.isPPT_romBotCpaReductionWord hkeyLen hA)

/-- Concrete resource budget `(chooseTime, guessTime, queries)` for conditional word-level FO
reduction step helpers. -/
structure WordFOBudget where
  /-- First-stage step bound for the constructed IND-CPA reduction. -/
  chooseTime : ℕ
  /-- Second-stage step bound for the constructed IND-CPA reduction. -/
  guessTime : ℕ
  /-- Uniform query bound on `G`, `H`, and decapsulation for the typed replay. -/
  queries : ℕ

/-- Extract the underlying IND-CPA time budget from a `WordFOBudget`. -/
@[expose] def WordFOBudget.toCPATime (b : WordFOBudget) : WordCPATime :=
  ⟨b.chooseTime, b.guessTime⟩

/-- Reduction-side `(t, q)` resource predicate used by the conditional word-level `FO-notbot`
reduction step helper: the constructed reduction `P.romCpaReductionWord keyLen A` halts within
`b.toCPATime` steps on inputs bounded by `(pkLen, stateLen, ctLen)`, and `A` admits a typed replay
`B` at parameter `n` making at most `b.queries` queries to `G` and `H` with identical `FO-notbot`
game and IND-CPA reduction advantages. -/
@[expose] def WithinWordFOReduction (P : WordPKE) (keyLen pkLen stateLen ctLen : ℕ → ℕ)
    (n : ℕ) (b : WordFOBudget)
    (A : ℕ → List Bool → WordOracleComp CCAOp Bool) : Prop :=
  WithinWordCPATimeUpTo pkLen stateLen ctLen n b.toCPATime (P.romCpaReductionWord keyLen A) ∧
    ∃ B : RandomizedROAdversary (List Bool) (BitString (P.msgLen n))
        (BitString (P.coinLen n)) (P.Ciphertext n) (BitString (keyLen n)),
      B.QueryBounds b.queries b.queries ∧
      (∀ c, ProbComp.eval (P.romIndCcaGameWord keyLen A c n) =
        ProbComp.eval (B.play (P.finiteScheme keyLen n).roIndCcaGame c)) ∧
      Encryption.advantage
          (Encryption.gameOn P.IsMessagePair P.keyGen P.encrypt
            (P.romCpaReductionWord keyLen A)) n =
        (P.finitePKE n).cpaAdvantage ((P.finiteScheme keyLen n).romCpaReduction B)

/-- Reduction-side `(t, q)` resource predicate used by the conditional word-level `FO^⊥`
reduction step helper: the constructed reduction `P.romBotCpaReductionWord keyLen A` halts within
`b.toCPATime` steps on inputs bounded by `(pkLen, stateLen, ctLen)`, and `A` admits a typed replay
`B` at parameter `n` making at most `b.queries` queries each to `G`, `H`, and decapsulation with
identical `FO^⊥` game and IND-CPA reduction advantages. -/
@[expose] def WithinWordFOBotReduction (P : WordPKE) (keyLen pkLen stateLen ctLen : ℕ → ℕ)
    (n : ℕ) (b : WordFOBudget)
    (A : ℕ → List Bool → WordOracleComp CCAOp Bool) : Prop :=
  WithinWordCPATimeUpTo pkLen stateLen ctLen n b.toCPATime (P.romBotCpaReductionWord keyLen A) ∧
    ∃ B : RandomizedROAdversary (List Bool) (BitString (P.msgLen n))
        (BitString (P.coinLen n)) (P.Ciphertext n) (BitString (keyLen n)),
      B.FullQueryBounds b.queries b.queries b.queries ∧
      (∀ c, ProbComp.eval (P.romIndCcaBotGameWord keyLen A c n) =
        ProbComp.eval (B.play (P.finiteScheme keyLen n).roIndCcaBotGame c)) ∧
      Encryption.advantage
          (Encryption.gameOn P.IsMessagePair P.keyGen P.encrypt
            (P.romBotCpaReductionWord keyLen A)) n =
        (P.finitePKE n).cpaAdvantage ((P.finiteScheme keyLen n).romBotCpaReduction B)

/-- Every uniform strict oracle-PPT adversary against an efficient, fitting `WordPKE` admits
polynomially bounded `(T₁, T₂, q)` schedules satisfying `WithinWordFOReduction`. -/
theorem IsEfficient.exists_withinWordFOReduction {P : WordPKE} (hP : P.IsEfficient)
    {keyLen : ℕ → ℕ} (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hfit : P.CiphertextFits) {pkLen stateLen ctLen : ℕ → ℕ}
    (hpk : PolynomiallyBounded pkLen) (hstate : PolynomiallyBounded stateLen)
    (hct : PolynomiallyBounded ctLen)
    {A : ℕ → List Bool → WordOracleComp CCAOp Bool} (hA : IsOraclePPT encBool A) :
    ∃ T₁ T₂ q : ℕ → ℕ, PolynomiallyBounded T₁ ∧ PolynomiallyBounded T₂ ∧ PolynomiallyBounded q ∧
      ∀ n, WithinWordFOReduction P keyLen pkLen stateLen ctLen n ⟨T₁ n, T₂ n, q n⟩ A := by
  obtain ⟨T₁, T₂, hT₁, hT₂, htime⟩ :=
    hP.exists_withinWordCPATimeUpTo_romCpaReductionWord hkeyLen hpk hstate hct hA
  obtain ⟨B, q, hq, hqueries, hbridge⟩ := hP.exists_typedAdversary hkeyLen hA
  refine ⟨T₁, T₂, q, hT₁, hT₂, hq, fun n => ⟨htime n, B n, fun ω => (hqueries n ω).1, ?_⟩⟩
  obtain ⟨hgame, hadv, -, -⟩ := hbridge hfit n
  exact ⟨hgame, hadv⟩

/-- Every uniform strict oracle-PPT adversary against an efficient, fitting `WordPKE` admits
polynomially bounded `(T₁, T₂, q)` schedules satisfying `WithinWordFOBotReduction`. -/
theorem IsEfficient.exists_withinWordFOBotReduction {P : WordPKE} (hP : P.IsEfficient)
    {keyLen : ℕ → ℕ} (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hfit : P.CiphertextFits) {pkLen stateLen ctLen : ℕ → ℕ}
    (hpk : PolynomiallyBounded pkLen) (hstate : PolynomiallyBounded stateLen)
    (hct : PolynomiallyBounded ctLen)
    {A : ℕ → List Bool → WordOracleComp CCAOp Bool} (hA : IsOraclePPT encBool A) :
    ∃ T₁ T₂ q : ℕ → ℕ, PolynomiallyBounded T₁ ∧ PolynomiallyBounded T₂ ∧ PolynomiallyBounded q ∧
      ∀ n, WithinWordFOBotReduction P keyLen pkLen stateLen ctLen n ⟨T₁ n, T₂ n, q n⟩ A := by
  obtain ⟨T₁, T₂, hT₁, hT₂, htime⟩ :=
    hP.exists_withinWordCPATimeUpTo_romBotCpaReductionWord hkeyLen hpk hstate hct hA
  obtain ⟨B, q, hq, hqueries, hbridge⟩ := hP.exists_typedAdversary hkeyLen hA
  refine ⟨T₁, T₂, q, hT₁, hT₂, hq, fun n => ⟨htime n, B n, hqueries n, ?_⟩⟩
  obtain ⟨-, -, hgame, hadv⟩ := hbridge hfit n
  exact ⟨hgame, hadv⟩

/-- Reduction step helper for concrete `(t, q, ε)` word-level `FO-notbot` IND-CCA transfer
(`Game.IndistinguishableWithin` on `WordPKE.romIndCcaGameWord`). Because
`WithinWordFOReduction` constrains the constructed reduction `romCpaReductionWord` directly rather
than bounding the outer adversary's halting time and finite control, this serves as a finite
conditional reduction step helper alongside the uniform strict-PPT headline
`WordPKE.INDCPA.romINDCCA`. -/
theorem indistinguishableWithin_romIndCcaGameWord_of_reduction_le (P : WordPKE) (keyLen : ℕ → ℕ)
    {pkLen stateLen ctLen : ℕ → ℕ} {δ : ℕ → ℝ≥0} (hδ : P.DeltaCorrect δ)
    {εCpa : ℕ → WordCPATime → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (Encryption.gameOn P.IsMessagePair P.keyGen P.encrypt B false n))
      (fun B n => ProbComp.eval (Encryption.gameOn P.IsMessagePair P.keyGen P.encrypt B true n))
      (WithinWordCPATimeUpTo pkLen stateLen ctLen) εCpa) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (P.romIndCcaGameWord keyLen A false n))
      (fun A n => ProbComp.eval (P.romIndCcaGameWord keyLen A true n))
      (WithinWordFOReduction P keyLen pkLen stateLen ctLen)
      (fun n b =>
        foNotBotBound (2 ^ P.msgLen n) (δ n) (εCpa n b.toCPATime) b.queries b.queries) := by
  intro n b A ⟨htime, B, hq, hgame, hadv⟩
  have hle := (P.finiteScheme keyLen n).indCcaRomAdvantage_le B hq
    (by simp [ProbComp.eval_uniform]) (hδ n)
  have hred : (Encryption.advantage
      (Encryption.gameOn P.IsMessagePair P.keyGen P.encrypt
        (P.romCpaReductionWord keyLen A)) n : ℝ) ≤ (εCpa n b.toCPATime : ℝ) := by
    exact_mod_cast hcpa n b.toCPATime (P.romCpaReductionWord keyLen A) htime
  rw [← NNReal.coe_le_coe]
  simp only [Scheme.indCcaRomAdvantage, Experiment.advantage, ← hgame, finiteScheme_pke, ← hadv,
    Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hle
  simp only [foNotBotBound, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_ofNat, NNReal.coe_one, NNReal.coe_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_pow]
  linarith

/-- Reduction step helper for concrete `(t, q, ε)` word-level `FO^⊥` IND-CCA transfer
(`Game.IndistinguishableWithin` on `WordPKE.romIndCcaBotGameWord`). Because
`WithinWordFOBotReduction` constrains the constructed reduction `romBotCpaReductionWord` directly
rather than bounding the outer adversary's halting time and finite control, this serves as a finite
conditional reduction step helper alongside the uniform strict-PPT headline
`WordPKE.INDCPA.romINDCCABot`. -/
theorem indistinguishableWithin_romIndCcaBotGameWord_of_reduction_le (P : WordPKE) (keyLen : ℕ → ℕ)
    {pkLen stateLen ctLen : ℕ → ℕ} {δ : ℕ → ℝ≥0} {γ : ℕ → ℝ}
    (hδ : P.DeltaCorrect δ) (hγ : P.GammaSpread γ)
    {εCpa : ℕ → WordCPATime → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (Encryption.gameOn P.IsMessagePair P.keyGen P.encrypt B false n))
      (fun B n => ProbComp.eval (Encryption.gameOn P.IsMessagePair P.keyGen P.encrypt B true n))
      (WithinWordCPATimeUpTo pkLen stateLen ctLen) εCpa) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (P.romIndCcaBotGameWord keyLen A false n))
      (fun A n => ProbComp.eval (P.romIndCcaBotGameWord keyLen A true n))
      (WithinWordFOBotReduction P keyLen pkLen stateLen ctLen)
      (fun n b => foBotBound (2 ^ P.msgLen n) (δ n) (γ n)
        (εCpa n b.toCPATime) b.queries b.queries b.queries) := by
  intro n b A ⟨htime, B, hq, hgame, hadv⟩
  have hle := (P.finiteScheme keyLen n).indCcaBotAdvantage_le B hq
    (by simp [ProbComp.eval_uniform]) (hδ n) (hγ n)
  have hred : (Encryption.advantage
      (Encryption.gameOn P.IsMessagePair P.keyGen P.encrypt
        (P.romBotCpaReductionWord keyLen A)) n : ℝ) ≤ (εCpa n b.toCPATime : ℝ) := by
    exact_mod_cast hcpa n b.toCPATime (P.romBotCpaReductionWord keyLen A) htime
  rw [← NNReal.coe_le_coe]
  simp only [Scheme.indCcaBotAdvantage, Experiment.advantage, ← hgame, finiteScheme_pke, ← hadv,
    Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hle
  simp only [foBotBound, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_ofNat, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_rpow, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_pow]
  have hγ_eq : (2 : ℝ) * ((↑b.queries + ↑b.queries + ↑b.queries) * (2 : ℝ) ^ (-γ n)) =
      2 * (↑b.queries + ↑b.queries + ↑b.queries) * (2 : ℝ) ^ (-γ n) := by ring
  linarith

end WordPKE

end Cslib.Crypto.Protocols.FujisakiOkamoto
