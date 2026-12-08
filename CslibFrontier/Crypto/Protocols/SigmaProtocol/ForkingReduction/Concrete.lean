/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.ForkingReduction
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.Basic

/-!
# Query-bounded concrete bounds for general forking reductions

Non-asymptotic bounds, parameter-selection inequalities, and query-bounded
`Game.IndistinguishableWithin` / `Game.Indistinguishable` packaging for
`ForkingReduction.program` ([BellareNeven2006], Lemma 1; step toward [BonehShoup2023], Sections
19.6.1 and 20.3.4).

All bounds in this module are strictly **query-bounded** over abstract `OracleComp` hash-query
budgets (`WithinForkingQueries`): no Turing-machine or Word-RAM running-time model
(`ComputesInTime`, `ComputesOracleInTime`) and no reduction efficiency claim are established
(`#4088` machine-time bounds and `#5293` reduction efficiency remain open).

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.forkBound`: the explicit non-asymptotic
  forking error `(Qro + 1) / |C| + √((Qro + 1) * ε_ow)` in `ℝ≥0`.
* `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.WithinForkingQueries`,
  `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.forkingProgramGame`: concrete
  hash-query budget predicate and execution game for `ForkingReduction.program`.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.add_forkBound_le_of_split`,
  `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.forkBound_le_of_halves`,
  `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.sq_sub_div_le_of_fork_le`: concrete
  parameter-selection sufficiency and quadratic lower-bound inversion for `forkBound`.
* `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.negligible_forkBound`: asymptotic
  recovery of `Negligible` forking error under polynomial hash-query schedules.
* `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.forkingProgramGame_false_within`,
  `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.forkingProgramGame_false_indistinguishable`
  (query-bounded `ℝ≥0`, `Game.IndistinguishableWithin`, and universal `Game.Indistinguishable`
  bounds for `ForkingReduction.program`).

## References

* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.6.1 and 20.3.4.
-/

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction

open Probability OracleComp ROMSignature
open scoped ENNReal NNReal

section ForkBound

/-- Concrete forking-lemma error `(Qro + 1) / cardC + √((Qro + 1) * ε_ow)` in `ℝ≥0` for an
adversary making at most `Qro` hash calls over a challenge space of size `cardC` when forking
yields a hard-problem solution with probability at most `ε_ow`. -/
@[expose] noncomputable def forkBound (Qro cardC : ℕ) (ε_ow : ℝ≥0) : ℝ≥0 :=
  ((Qro + 1 : ℕ) : ℝ≥0) / (cardC : ℝ≥0) + NNReal.sqrt (((Qro + 1 : ℕ) : ℝ≥0) * ε_ow)

@[simp]
theorem forkBound_zero_ow (Qro cardC : ℕ) :
    forkBound Qro cardC 0 = ((Qro + 1 : ℕ) : ℝ≥0) / (cardC : ℝ≥0) := by
  simp [forkBound]

theorem coe_forkBound (Qro cardC : ℕ) (ε_ow : ℝ≥0) :
    (forkBound Qro cardC ε_ow : ℝ) =
      ((Qro + 1 : ℕ) : ℝ) / (cardC : ℝ) + √(((Qro + 1 : ℕ) : ℝ) * (ε_ow : ℝ)) := by
  unfold forkBound
  push_cast
  rfl

theorem forkBound_mono {Qro₁ Qro₂ cardC₁ cardC₂ : ℕ} {ε₁ ε₂ : ℝ≥0}
    (hQ : Qro₁ ≤ Qro₂) (hC_pos : 0 < cardC₂) (hC : cardC₂ ≤ cardC₁) (hε : ε₁ ≤ ε₂) :
    forkBound Qro₁ cardC₁ ε₁ ≤ forkBound Qro₂ cardC₂ ε₂ := by
  rw [← NNReal.coe_le_coe, coe_forkBound, coe_forkBound]
  have hq : ((Qro₁ + 1 : ℕ) : ℝ) ≤ ((Qro₂ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hQ
  have hc_pos : (0 : ℝ) < (cardC₂ : ℝ) := by exact_mod_cast hC_pos
  have hc : (cardC₂ : ℝ) ≤ (cardC₁ : ℝ) := by exact_mod_cast hC
  have hdiv : ((Qro₁ + 1 : ℕ) : ℝ) / (cardC₁ : ℝ) ≤ ((Qro₂ + 1 : ℕ) : ℝ) / (cardC₂ : ℝ) := by
    calc ((Qro₁ + 1 : ℕ) : ℝ) / (cardC₁ : ℝ)
        ≤ ((Qro₂ + 1 : ℕ) : ℝ) / (cardC₁ : ℝ) := by gcongr
      _ ≤ ((Qro₂ + 1 : ℕ) : ℝ) / (cardC₂ : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hc_pos hc
  have hsqrt : √(((Qro₁ + 1 : ℕ) : ℝ) * (ε₁ : ℝ)) ≤ √(((Qro₂ + 1 : ℕ) : ℝ) * (ε₂ : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul hq (NNReal.coe_le_coe.mpr hε) (by positivity) (by positivity))
  linarith

/-- Sufficient additive split condition when an extra statistical or simulator error `ε_extra` is
present alongside `forkBound Qro cardC ε_ow` (for `0 < cardC`). -/
theorem add_forkBound_le_of_split {Qro cardC : ℕ} {ε_extra ε_ow δ₁ δ₂ δ₃ : ℝ≥0}
    (hC : 0 < cardC) (h₁ : ε_extra ≤ δ₁)
    (h₂ : ((Qro + 1 : ℕ) : ℝ) ≤ (δ₂ : ℝ) * (cardC : ℝ))
    (h₃ : (ε_ow : ℝ) ≤ (δ₃ : ℝ) ^ 2 / ((Qro + 1 : ℕ) : ℝ)) :
    ε_extra + forkBound Qro cardC ε_ow ≤ δ₁ + δ₂ + δ₃ := by
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_add, NNReal.coe_add, coe_forkBound]
  have hc_pos : (0 : ℝ) < (cardC : ℝ) := by exact_mod_cast hC
  have hq_pos : (0 : ℝ) < ((Qro + 1 : ℕ) : ℝ) := by positivity
  have hdiv : ((Qro + 1 : ℕ) : ℝ) / (cardC : ℝ) ≤ (δ₂ : ℝ) := (div_le_iff₀ hc_pos).mpr h₂
  have hmul : ((Qro + 1 : ℕ) : ℝ) * (ε_ow : ℝ) ≤ (δ₃ : ℝ) ^ 2 := by
    calc ((Qro + 1 : ℕ) : ℝ) * (ε_ow : ℝ)
        ≤ ((Qro + 1 : ℕ) : ℝ) * ((δ₃ : ℝ) ^ 2 / ((Qro + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h₃ hq_pos.le
      _ = (δ₃ : ℝ) ^ 2 := by field_simp
  have hsqrt : √(((Qro + 1 : ℕ) : ℝ) * (ε_ow : ℝ)) ≤ (δ₃ : ℝ) :=
    (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq (by positivity))
  have h₁' : (ε_extra : ℝ) ≤ (δ₁ : ℝ) := NNReal.coe_le_coe.mpr h₁
  linarith

/-- Sufficient two-halves condition for achieving target concrete security `δ` (for `0 < cardC`):
if `(Qro + 1) ≤ (δ / 2) * cardC` and `ε_ow ≤ δ² / (4 * (Qro + 1))`, then
`forkBound Qro cardC ε_ow ≤ δ`. -/
theorem forkBound_le_of_halves {Qro cardC : ℕ} {ε_ow δ : ℝ≥0} (hC : 0 < cardC)
    (hQ_card : ((Qro + 1 : ℕ) : ℝ) ≤ ((δ : ℝ) / 2) * (cardC : ℝ))
    (hε_ow : (ε_ow : ℝ) ≤ (δ : ℝ) ^ 2 / (4 * ((Qro + 1 : ℕ) : ℝ))) :
    forkBound Qro cardC ε_ow ≤ δ := by
  have hε_ow' : (ε_ow : ℝ) ≤ ((δ / 2 : ℝ≥0) : ℝ) ^ 2 / ((Qro + 1 : ℕ) : ℝ) := by
    refine hε_ow.trans_eq ?_
    push_cast
    field_simp
    ring
  have h := add_forkBound_le_of_split hC (ε_extra := 0) (δ₁ := 0) (δ₂ := δ / 2) (δ₃ := δ / 2)
    le_rfl (by simpa using hQ_card) hε_ow'
  simpa [add_halves] using h

/-- Quadratic lower bound on the underlying one-way advantage `ε_ow` implied by a concrete
forgery/extraction probability `ε` above the non-forking baseline `ε_extra + (Qro + 1) / cardC`. -/
theorem sq_sub_div_le_of_fork_le {Qro : ℕ} {cardC : ℕ+} {ε ε_extra ε_ow : ℝ≥0}
    (hge : (ε_extra : ℝ) + ((Qro + 1 : ℕ) : ℝ) / ((cardC : ℕ) : ℝ) ≤ (ε : ℝ))
    (hfork : (ε : ℝ) ≤ (ε_extra : ℝ) + (forkBound Qro cardC ε_ow : ℝ)) :
    ((ε : ℝ) - (ε_extra : ℝ) - ((Qro + 1 : ℕ) : ℝ) / ((cardC : ℕ) : ℝ)) ^ 2 /
        ((Qro + 1 : ℕ) : ℝ) ≤ (ε_ow : ℝ) := by
  rw [coe_forkBound] at hfork
  have hq_pos : (0 : ℝ) < ((Qro + 1 : ℕ) : ℝ) := by positivity
  have hsub_nonneg :
      0 ≤ (ε : ℝ) - (ε_extra : ℝ) - ((Qro + 1 : ℕ) : ℝ) / ((cardC : ℕ) : ℝ) := by linarith
  have hsub : (ε : ℝ) - (ε_extra : ℝ) - ((Qro + 1 : ℕ) : ℝ) / ((cardC : ℕ) : ℝ) ≤
      √(((Qro + 1 : ℕ) : ℝ) * (ε_ow : ℝ)) := by linarith
  have hsq : ((ε : ℝ) - (ε_extra : ℝ) - ((Qro + 1 : ℕ) : ℝ) / ((cardC : ℕ) : ℝ)) ^ 2 ≤
      ((Qro + 1 : ℕ) : ℝ) * (ε_ow : ℝ) := by
    calc ((ε : ℝ) - (ε_extra : ℝ) - ((Qro + 1 : ℕ) : ℝ) / ((cardC : ℕ) : ℝ)) ^ 2
        ≤ (√(((Qro + 1 : ℕ) : ℝ) * (ε_ow : ℝ))) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg (((Qro + 1 : ℕ) : ℝ) * (ε_ow : ℝ))]) hsub
      _ = ((Qro + 1 : ℕ) : ℝ) * (ε_ow : ℝ) := Real.sq_sqrt (by positivity)
  rw [div_le_iff₀ hq_pos]
  linarith

/-- Negligibility preservation through the square-root forking bound along any polynomially bounded
hash-query schedule `Qro` over positive challenge-space sizes `cardC : ℕ → ℕ+`. -/
theorem negligible_forkBound {Qro : ℕ → ℕ} {cardC : ℕ → ℕ+} {succ : ℕ → ℝ≥0}
    (hQ : PolynomiallyBounded Qro) (hC : Negligible fun n => (((cardC n : ℕ) : ℝ≥0)⁻¹))
    (hsucc : Negligible succ) :
    Negligible fun n => forkBound (Qro n) (cardC n) (succ n) := by
  have hQ1 : PolynomiallyBounded fun n => Qro n + 1 := hQ.add (.const 1)
  have hfirst : Negligible fun n => ((Qro n + 1 : ℕ) : ℝ≥0) / ((cardC n : ℕ) : ℝ≥0) := by
    simpa only [div_eq_mul_inv, mul_comm] using hC.polynomiallyBounded_mul hQ1
  have hprod : Negligible fun n => ((Qro n + 1 : ℕ) : ℝ≥0) * succ n := by
    simpa only [mul_comm] using hsucc.polynomiallyBounded_mul hQ1
  exact hfirst.add hprod.sqrt

end ForkBound

section ConcreteForkingGames

/-- Concrete `PMF Bool` game measuring whether `ForkingReduction.program` wins with uniform answers
on demand. -/
@[expose] noncomputable def forkingProgramGame {Coins Req Reply M T C Z Point Log S : Type}
    [DecidableEq Point] [Fintype C] [Nonempty C]
    (first : PMF Coins) (σ : Signer Req Reply Point C Log S)
    (κ : Coins → Check M T C Z Point Log)
    (A : Coins → OracleComp (ForgerSpec Req Point Reply C) (M × (T × Z)))
    (samples : Coins → List S) : Game :=
  first.bind fun s =>
    ((interpret countingUniform (program σ (κ s) (A s) (samples s))).run 0).map
      fun ((_, outcome), _) => outcome.won

/-- Concrete `ℝ≥0` form of `ForkingReduction.toReal_le_add_sqrt_fork_of_le`: if an event game
probability is bounded by `forkingProgramGame` plus `err` and forking succeeds with probability at
most `succ`, then `Game.succProbability` is at most `err + forkBound Qro (Fintype.card C) succ`.
-/
theorem succProbability_le_add_forkBound {Coins Req Reply M T C Z Point Log S : Type}
    [DecidableEq Point] [Fintype C] [Nonempty C] [DecidableEq C]
    (first : PMF Coins) (σ : Signer Req Reply Point C Log S)
    (κ : Coins → Check M T C Z Point Log) (hκ : ∀ s, RejectsProgrammed σ (κ s))
    (A : Coins → OracleComp (ForgerSpec Req Point Reply C) (M × (T × Z)))
    (samples : Coins → List S) {Qro : ℕ} (hA : ∀ s, IsCostBounded hashCost (A s) Qro)
    {target : Game} {err succ : ℝ≥0}
    (hp : target true ≤
      forkingProgramGame first σ κ A samples true + (err : ℝ≥0∞))
    {fallback : C}
    (hfork : (Forking.fork first (forkingAlgorithm fallback (Qro + 1)
      fun s => program σ (κ s) (A s) (samples s))).map Option.isSome true ≤ (succ : ℝ≥0∞)) :
    Game.succProbability target ≤ err + forkBound Qro (Fintype.card C) succ := by
  have hreal := toReal_le_add_sqrt_fork_of_le first σ κ hκ A samples hA ENNReal.coe_ne_top
    hp hfork ENNReal.coe_ne_top
  rw [← NNReal.coe_le_coe, NNReal.coe_add, coe_forkBound]
  simpa only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, ENNReal.coe_toReal,
    add_comm (err : ℝ)] using hreal

/-- Specialization of `succProbability_le_add_forkBound` to `forkingProgramGame` itself (`err = 0`).
-/
theorem succProbability_forkingProgramGame_le {Coins Req Reply M T C Z Point Log S : Type}
    [DecidableEq Point] [Fintype C] [Nonempty C] [DecidableEq C]
    (first : PMF Coins) (σ : Signer Req Reply Point C Log S)
    (κ : Coins → Check M T C Z Point Log) (hκ : ∀ s, RejectsProgrammed σ (κ s))
    (A : Coins → OracleComp (ForgerSpec Req Point Reply C) (M × (T × Z)))
    (samples : Coins → List S) {Qro : ℕ} (hA : ∀ s, IsCostBounded hashCost (A s) Qro)
    {succ : ℝ≥0} {fallback : C}
    (hfork : (Forking.fork first (forkingAlgorithm fallback (Qro + 1)
      fun s => program σ (κ s) (A s) (samples s))).map Option.isSome true ≤ (succ : ℝ≥0∞)) :
    Game.succProbability (forkingProgramGame first σ κ A samples) ≤
      forkBound Qro (Fintype.card C) succ := by
  have h := succProbability_le_add_forkBound first σ κ hκ A samples hA
    (target := forkingProgramGame first σ κ A samples) (err := 0) (by simp) hfork
  simpa using h

/-- Hash-query budget predicate on explicit-coin `ForkingReduction` adversary families. -/
@[expose] def WithinForkingQueries {Coins Req Reply M T C Z Point : ℕ → Type}
    (n Qro : ℕ)
    (A : ∀ m, Coins m → OracleComp (ForgerSpec (Req m) (Point m) (Reply m) (C m))
      (M m × (T m × Z m))) : Prop :=
  ∀ s, IsCostBounded hashCost (A n s) Qro

/-- Concrete `Game.IndistinguishableWithin` bound for `forkingProgramGame` whenever forking has
probability `0` (e.g., on false statements with no witness). -/
theorem forkingProgramGame_false_within {Coins Req Reply M T C Z Point Log S : ℕ → Type}
    [∀ n, DecidableEq (Point n)] [∀ n, Fintype (C n)] [∀ n, Nonempty (C n)]
    [∀ n, DecidableEq (C n)]
    (first : ∀ n, PMF (Coins n))
    (σ : ∀ n, Signer (Req n) (Reply n) (Point n) (C n) (Log n) (S n))
    (κ : ∀ n, Coins n → Check (M n) (T n) (C n) (Z n) (Point n) (Log n))
    (hκ : ∀ n s, RejectsProgrammed (σ n) (κ n s))
    (samples : ∀ n, Coins n → List (S n)) {fallback : ∀ n, C n}
    (hzero : ∀ n Qro
      (A : ∀ m, Coins m → OracleComp (ForgerSpec (Req m) (Point m) (Reply m) (C m))
        (M m × (T m × Z m))),
      WithinForkingQueries n Qro A →
      (Forking.fork (first n) (forkingAlgorithm (fallback n) (Qro + 1)
        fun s => program (σ n) (κ n s) (A n s) (samples n s))).map Option.isSome true ≤ 0) :
    Game.IndistinguishableWithin
      (fun A n => forkingProgramGame (first n) (σ n) (κ n) (A n) (samples n))
      (fun _ _ => PMF.pure false)
      WithinForkingQueries
      (fun n Qro => ((Qro + 1 : ℕ) : ℝ≥0) / (Fintype.card (C n) : ℝ≥0)) := by
  rw [Game.indistinguishableWithin_pure_false_iff]
  intro n Qro A hwithin
  simpa using succProbability_forkingProgramGame_le (first n) (σ n) (κ n) (hκ n)
    (A n) (samples n) hwithin (hzero n Qro A hwithin)

/-- Universal asymptotic `Game.Indistinguishable` recovery for `forkingProgramGame` over all
polynomially hash-query-bounded adversary families whenever forking has probability `0` and
`(|C n| : ℝ≥0)⁻¹` is negligible. -/
theorem forkingProgramGame_false_indistinguishable
    {Coins Req Reply M T C Z Point Log S : ℕ → Type}
    [∀ n, DecidableEq (Point n)] [∀ n, Fintype (C n)] [∀ n, Nonempty (C n)]
    [∀ n, DecidableEq (C n)]
    (first : ∀ n, PMF (Coins n))
    (σ : ∀ n, Signer (Req n) (Reply n) (Point n) (C n) (Log n) (S n))
    (κ : ∀ n, Coins n → Check (M n) (T n) (C n) (Z n) (Point n) (Log n))
    (hκ : ∀ n s, RejectsProgrammed (σ n) (κ n s))
    (samples : ∀ n, Coins n → List (S n)) {fallback : ∀ n, C n}
    (hzero : ∀ n Qro
      (A : ∀ m, Coins m → OracleComp (ForgerSpec (Req m) (Point m) (Reply m) (C m))
        (M m × (T m × Z m))),
      WithinForkingQueries n Qro A →
      (Forking.fork (first n) (forkingAlgorithm (fallback n) (Qro + 1)
        fun s => program (σ n) (κ n s) (A n s) (samples n s))).map Option.isSome true ≤ 0)
    (hC : Negligible fun n => ((Fintype.card (C n) : ℝ≥0)⁻¹)) :
    Game.Indistinguishable
      (fun A n => forkingProgramGame (first n) (σ n) (κ n) (A n) (samples n))
      (fun _ _ => PMF.pure false)
      (fun A => ∃ Qro : ℕ → ℕ, PolynomiallyBounded Qro ∧ ∀ n, WithinForkingQueries n (Qro n) A) :=
  (forkingProgramGame_false_within first σ κ hκ samples hzero).indistinguishable
    PolynomiallyBounded
    (fun _ ⟨Qro, hQ, hA⟩ => ⟨Qro, hQ, Filter.Eventually.of_forall hA⟩)
    (fun Q' hQ' => by
      simpa only [div_eq_mul_inv, mul_comm] using hC.polynomiallyBounded_mul (hQ'.add (.const 1)))

end ConcreteForkingGames

end Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction
