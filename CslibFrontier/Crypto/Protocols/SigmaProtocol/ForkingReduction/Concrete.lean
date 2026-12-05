/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.ForkingReduction
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.Negligible

/-!
# Concrete bounds and resource schedules for general forking reductions

Concrete security-parameterized bounds, square-root/quadratic parameter-selection inversions,
two-pass resource overheads, and `Game.IndistinguishableWithin` wrappers for
`ForkingReduction.program` ([BellareNeven2006], Lemma 1; [BonehShoup2023], Sections 19.6.1 and
20.3.4).

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.forkBound`: the explicit non-asymptotic
  forking error `(Qro + 1) / |C| + √((Qro + 1) * ε_ow)` in `ℝ≥0`.
* `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.twoPassQueryBudget`,
  `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.twoPassTimeOverhead`: concrete query and
  runtime overheads of a two-pass forking reduction.
* `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.WithinForkingQueries`,
  `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.forkingProgramGame`: concrete
  hash-query budget predicate and execution game for `ForkingReduction.program`.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.forkBound_le_of_halves`,
  `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.add_forkBound_le_of_split`,
  `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.sq_sub_div_le_of_fork_le`: concrete
  square-root/quadratic parameter-selection sufficiency and lower-bound inversions.
* `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.negligible_forkBound`,
  `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.negligible_add_forkBound`: asymptotic
  recovery of `Negligible` forking error under polynomial hash-query schedules.
* `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.polynomiallyBounded_twoPassQueryBudget`,
  `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.polynomiallyBounded_twoPassTimeOverhead`:
  monotonicity and polynomial-time preservation of two-pass forking overheads.
* `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.succProbability_forkingProgramGame_le`,
  `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.forkingProgramGame_false_within`,
  `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.forkingProgramGame_of_within`:
  concrete `Game.IndistinguishableWithin` bounds and asymptotic recovery for
  `ForkingReduction.program`.

## References

* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.6.1 and 20.3.4.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction

open Probability OracleComp ROMSignature
open scoped ENNReal NNReal

section ForkBound

/-- Concrete forking-lemma error `(Qro + 1) / cardC + √((Qro + 1) * ε_ow)` in `ℝ≥0` for an
adversary making at most `Qro` hash calls over a challenge space of size `cardC` when forking
yields a hard-problem solution with probability at most `ε_ow`. -/
noncomputable def forkBound (Qro cardC : ℕ) (ε_ow : ℝ≥0) : ℝ≥0 :=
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

/-- Sufficient two-halves condition for achieving target concrete security `δ`: if
`(Qro + 1) / cardC ≤ δ / 2` and `ε_ow ≤ δ² / (4 * (Qro + 1))`, then
`forkBound Qro cardC ε_ow ≤ δ`. -/
theorem forkBound_le_of_halves {Qro cardC : ℕ} {ε_ow δ : ℝ≥0}
    (hQ_card : ((Qro + 1 : ℕ) : ℝ) / (cardC : ℝ) ≤ (δ : ℝ) / 2)
    (hε_ow : (ε_ow : ℝ) ≤ (δ : ℝ) ^ 2 / (4 * ((Qro + 1 : ℕ) : ℝ))) :
    forkBound Qro cardC ε_ow ≤ δ := by
  rw [← NNReal.coe_le_coe, coe_forkBound]
  have hq_pos : (0 : ℝ) < ((Qro + 1 : ℕ) : ℝ) := by positivity
  have hmul : ((Qro + 1 : ℕ) : ℝ) * (ε_ow : ℝ) ≤ ((δ : ℝ) / 2) ^ 2 := by
    calc ((Qro + 1 : ℕ) : ℝ) * (ε_ow : ℝ)
        ≤ ((Qro + 1 : ℕ) : ℝ) * ((δ : ℝ) ^ 2 / (4 * ((Qro + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hε_ow hq_pos.le
      _ = ((δ : ℝ) / 2) ^ 2 := by field_simp; ring
  have hsqrt : √(((Qro + 1 : ℕ) : ℝ) * (ε_ow : ℝ)) ≤ (δ : ℝ) / 2 :=
    (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq (by positivity))
  linarith

/-- Sufficient additive split condition when an extra statistical or simulator error `ε_extra` is
present alongside `forkBound Qro cardC ε_ow`. -/
theorem add_forkBound_le_of_split {Qro cardC : ℕ} {ε_extra ε_ow δ₁ δ₂ δ₃ : ℝ≥0}
    (h₁ : ε_extra ≤ δ₁) (h₂ : ((Qro + 1 : ℕ) : ℝ) / (cardC : ℝ) ≤ (δ₂ : ℝ))
    (h₃ : (ε_ow : ℝ) ≤ (δ₃ : ℝ) ^ 2 / ((Qro + 1 : ℕ) : ℝ)) :
    ε_extra + forkBound Qro cardC ε_ow ≤ δ₁ + δ₂ + δ₃ := by
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_add, NNReal.coe_add, coe_forkBound]
  have hq_pos : (0 : ℝ) < ((Qro + 1 : ℕ) : ℝ) := by positivity
  have hmul : ((Qro + 1 : ℕ) : ℝ) * (ε_ow : ℝ) ≤ (δ₃ : ℝ) ^ 2 := by
    calc ((Qro + 1 : ℕ) : ℝ) * (ε_ow : ℝ)
        ≤ ((Qro + 1 : ℕ) : ℝ) * ((δ₃ : ℝ) ^ 2 / ((Qro + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h₃ hq_pos.le
      _ = (δ₃ : ℝ) ^ 2 := by field_simp
  have hsqrt : √(((Qro + 1 : ℕ) : ℝ) * (ε_ow : ℝ)) ≤ (δ₃ : ℝ) :=
    (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq (by positivity))
  have h₁' : (ε_extra : ℝ) ≤ (δ₁ : ℝ) := NNReal.coe_le_coe.mpr h₁
  linarith

/-- Quadratic lower bound on the underlying one-way advantage `ε_ow` implied by a concrete
forgery/extraction probability `ε` above the non-forking baseline `ε_extra + (Qro + 1) / cardC`. -/
theorem sq_sub_div_le_of_fork_le {Qro cardC : ℕ} {ε ε_extra ε_ow : ℝ≥0}
    (hge : (ε_extra : ℝ) + ((Qro + 1 : ℕ) : ℝ) / (cardC : ℝ) ≤ (ε : ℝ))
    (hfork : (ε : ℝ) ≤ (ε_extra : ℝ) + ((Qro + 1 : ℕ) : ℝ) / (cardC : ℝ) +
      √(((Qro + 1 : ℕ) : ℝ) * (ε_ow : ℝ))) :
    ((ε : ℝ) - (ε_extra : ℝ) - ((Qro + 1 : ℕ) : ℝ) / (cardC : ℝ)) ^ 2 /
        ((Qro + 1 : ℕ) : ℝ) ≤ (ε_ow : ℝ) := by
  have hq_pos : (0 : ℝ) < ((Qro + 1 : ℕ) : ℝ) := by positivity
  have hsub_nonneg : 0 ≤ (ε : ℝ) - (ε_extra : ℝ) - ((Qro + 1 : ℕ) : ℝ) / (cardC : ℝ) := by
    linarith
  have hsub : (ε : ℝ) - (ε_extra : ℝ) - ((Qro + 1 : ℕ) : ℝ) / (cardC : ℝ) ≤
      √(((Qro + 1 : ℕ) : ℝ) * (ε_ow : ℝ)) := by linarith
  have hsq : ((ε : ℝ) - (ε_extra : ℝ) - ((Qro + 1 : ℕ) : ℝ) / (cardC : ℝ)) ^ 2 ≤
      ((Qro + 1 : ℕ) : ℝ) * (ε_ow : ℝ) := by
    calc ((ε : ℝ) - (ε_extra : ℝ) - ((Qro + 1 : ℕ) : ℝ) / (cardC : ℝ)) ^ 2
        ≤ (√(((Qro + 1 : ℕ) : ℝ) * (ε_ow : ℝ))) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg (((Qro + 1 : ℕ) : ℝ) * (ε_ow : ℝ))]) hsub
      _ = ((Qro + 1 : ℕ) : ℝ) * (ε_ow : ℝ) := Real.sq_sqrt (by positivity)
  rw [div_le_iff₀ hq_pos]
  linarith

/-- Negligibility preservation through the square-root forking bound along any polynomially bounded
hash-query schedule `Qro`. -/
theorem negligible_forkBound {Qro cardC : ℕ → ℕ} {succ : ℕ → ℝ≥0}
    (hQ : PolynomiallyBounded Qro) (hC : Negligible fun n => ((cardC n : ℝ≥0)⁻¹))
    (hsucc : Negligible succ) :
    Negligible fun n => forkBound (Qro n) (cardC n) (succ n) := by
  have hQ1 : PolynomiallyBounded fun n => Qro n + 1 := hQ.add (.const 1)
  have hfirst : Negligible fun n => ((Qro n + 1 : ℕ) : ℝ≥0) / (cardC n : ℝ≥0) := by
    simpa only [div_eq_mul_inv, mul_comm] using hC.polynomiallyBounded_mul hQ1
  have hprod : Negligible fun n => ((Qro n + 1 : ℕ) : ℝ≥0) * succ n := by
    simpa only [mul_comm] using hsucc.polynomiallyBounded_mul hQ1
  exact hfirst.add hprod.sqrt

/-- Negligibility preservation for `err n + forkBound (Qro n) (cardC n) (succ n)`. -/
theorem negligible_add_forkBound {err : ℕ → ℝ≥0} {Qro cardC : ℕ → ℕ} {succ : ℕ → ℝ≥0}
    (herr : Negligible err) (hQ : PolynomiallyBounded Qro)
    (hC : Negligible fun n => ((cardC n : ℝ≥0)⁻¹)) (hsucc : Negligible succ) :
    Negligible fun n => err n + forkBound (Qro n) (cardC n) (succ n) :=
  herr.add (negligible_forkBound hQ hC hsucc)

end ForkBound

section TwoPassResources

/-- Total hash-query budget across both passes of `forkingAlgorithm` with `(Qro + 1)` answers
per pass. -/
def twoPassQueryBudget (Qro : ℕ) : ℕ :=
  2 * (Qro + 1)

theorem twoPassQueryBudget_mono {Q₁ Q₂ : ℕ} (h : Q₁ ≤ Q₂) :
    twoPassQueryBudget Q₁ ≤ twoPassQueryBudget Q₂ := by
  unfold twoPassQueryBudget
  omega

theorem polynomiallyBounded_twoPassQueryBudget {Qro : ℕ → ℕ} (hQ : PolynomiallyBounded Qro) :
    PolynomiallyBounded fun n => twoPassQueryBudget (Qro n) :=
  (PolynomiallyBounded.const 2).mul (hQ.add (.const 1))

/-- Concrete two-pass runtime overhead `2 * T + c_step * (Qp + Qro + 1)^2 + c₀` covering two
replays of an adversary running in time `T` with `Qp + Qro` table lookups/presamples. -/
def twoPassTimeOverhead (T Qp Qro c_step c₀ : ℕ) : ℕ :=
  2 * T + c_step * (Qp + Qro + 1) ^ 2 + c₀

theorem twoPassTimeOverhead_mono {T₁ T₂ Qp₁ Qp₂ Qro₁ Qro₂ c_step c₀ : ℕ}
    (hT : T₁ ≤ T₂) (hQp : Qp₁ ≤ Qp₂) (hQro : Qro₁ ≤ Qro₂) :
    twoPassTimeOverhead T₁ Qp₁ Qro₁ c_step c₀ ≤ twoPassTimeOverhead T₂ Qp₂ Qro₂ c_step c₀ := by
  unfold twoPassTimeOverhead
  have hsq : (Qp₁ + Qro₁ + 1) ^ 2 ≤ (Qp₂ + Qro₂ + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hmul : c_step * (Qp₁ + Qro₁ + 1) ^ 2 ≤ c_step * (Qp₂ + Qro₂ + 1) ^ 2 :=
    Nat.mul_le_mul_left c_step hsq
  omega

theorem polynomiallyBounded_twoPassTimeOverhead {T Qp Qro : ℕ → ℕ}
    (hT : PolynomiallyBounded T) (hQp : PolynomiallyBounded Qp) (hQro : PolynomiallyBounded Qro)
    (c_step c₀ : ℕ) :
    PolynomiallyBounded fun n => twoPassTimeOverhead (T n) (Qp n) (Qro n) c_step c₀ := by
  unfold twoPassTimeOverhead
  exact (((PolynomiallyBounded.const 2).mul hT).add
    ((PolynomiallyBounded.const c_step).mul
      (((hQp.add hQro).add (.const 1)).pow 2))).add (.const c₀)

end TwoPassResources

section ConcreteForkingGames

/-- Concrete `PMF Bool` game measuring whether `ForkingReduction.program` wins with uniform answers
on demand. -/
noncomputable def forkingProgramGame {Coins Req Reply M T C Z Point Log S : Type}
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
def WithinForkingQueries {Coins Req Reply M T C Z Point : ℕ → Type}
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

/-- Asymptotic `Negligible` recovery from `forkingProgramGame_false_within` along any
polynomially bounded hash-query schedule whenever `(|C n| : ℝ≥0)⁻¹` is negligible. -/
theorem forkingProgramGame_of_within {Coins Req Reply M T C Z Point Log S : ℕ → Type}
    [∀ n, DecidableEq (Point n)] [∀ n, Fintype (C n)] [∀ n, Nonempty (C n)]
    {first : ∀ n, PMF (Coins n)}
    {σ : ∀ n, Signer (Req n) (Reply n) (Point n) (C n) (Log n) (S n)}
    {κ : ∀ n, Coins n → Check (M n) (T n) (C n) (Z n) (Point n) (Log n)}
    {samples : ∀ n, Coins n → List (S n)}
    (hwithin : Game.IndistinguishableWithin
      (fun A n => forkingProgramGame (first n) (σ n) (κ n) (A n) (samples n))
      (fun _ _ => PMF.pure false)
      WithinForkingQueries
      (fun n Qro => ((Qro + 1 : ℕ) : ℝ≥0) / (Fintype.card (C n) : ℝ≥0)))
    (hC : Negligible fun n => ((Fintype.card (C n) : ℝ≥0)⁻¹))
    {A : ∀ n, Coins n → OracleComp (ForgerSpec (Req n) (Point n) (Reply n) (C n))
      (M n × (T n × Z n))}
    {Qro : ℕ → ℕ} (hQ : PolynomiallyBounded Qro)
    (hA : ∀ n, WithinForkingQueries n (Qro n) A) :
    Negligible fun n =>
      Game.succProbability (forkingProgramGame (first n) (σ n) (κ n) (A n) (samples n)) := by
  have hind := hwithin.indistinguishable PolynomiallyBounded (fun A' hA' => hA')
    (fun Q' hQ' => by
      simpa only [div_eq_mul_inv, mul_comm] using hC.polynomiallyBounded_mul (hQ'.add (.const 1)))
  simpa using hind A ⟨Qro, hQ, hA⟩

/-- Asymptotic `Negligible` recovery from concrete forking bounds along any polynomially bounded
hash-query schedule `Qro`. -/
theorem negligible_of_forkBound_schedule {C : ℕ → ℕ} {target : ℕ → Game}
    {err succ : ℕ → ℝ≥0} {Qro : ℕ → ℕ}
    (hQ : PolynomiallyBounded Qro)
    (hC : Negligible fun n => ((C n : ℝ≥0)⁻¹))
    (herr : Negligible err)
    (hsucc : Negligible succ)
    (hle : ∀ n, Game.succProbability (target n) ≤ err n + forkBound (Qro n) (C n) (succ n)) :
    Negligible fun n => Game.succProbability (target n) :=
  negligible_of_le (negligible_add_forkBound herr hQ hC hsucc) hle

end ConcreteForkingGames

end Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction
