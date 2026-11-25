/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.SPDZ
public import CslibFrontier.Init
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Algebra.Field.ZMod

/-!
# Beaver Multiplication Triple Sacrificing over Prime Fields

This module formalizes **Beaver multiplication triple sacrificing** — checking whether a candidate
multiplication triple `(a, b, c)` satisfies `a * b = c` by sacrificing an auxiliary triple
`(f, g, h)` against a random public challenge `t ← $ᵗ ZMod q` (motivated by
[DamgardPastroSmartZakarias2012], §4.2 / Fig. 5, and [BonehShoup2023], Ch. 23; exact page and
figure locators are not verified against a rendered PDF scan).

## Contents

1. **Algebraic Sacrificing Identities (`rho`, `sigma`, `tau`, `sacrificeTau_eq`,
   `sacrificeTau_eq_zero_of_valid`, `sacrificeTau_eq_zero_iff`):**
   - Over any commutative ring `R`, given a candidate triple `(a, b, c)`, a sacrificed triple
     `(f, g, h)`, and a challenge `t : R`, the masked differences `ρ = t * a - f` and `σ = b - g`
     determine the check value
     `τ = t * c - h - σ * f - ρ * g - ρ * σ = t * c - h - σ * f - ρ * b`.
   - **Master defect identity (`sacrificeTau_eq`):**
     `τ = t * (c - a * b) - (h - f * g)` identically over any `CommRing R`.
   - **Completeness (`sacrificeTau_eq_zero_of_valid`):** if `c = a * b` and `h = f * g`, then
     `τ = 0` for every `t : R`.
   - **Unique bad challenge (`sacrificeTau_eq_zero_iff`):** over a prime field `ZMod q`
     (`[Fact (Nat.Prime q)]`), whenever `a * b ≠ c`, `τ = 0` if and only if
     `t = (h - f * g) * (c - a * b)⁻¹` (at most one challenge passes, regardless of whether
     `f * g = h`).
2. **Probabilistic Soundness & `k`-Fold Amplification (`sacrificeCheckGame`,
   `sacrificeBatchCheckGame`):**
   - `sacrificeCheckGame q a b c f g h` samples `t ← $ᵗ ZMod q` and outputs `decide (τ = 0)`:
     it accepts with probability `1` when `c = a * b` and `h = f * g`
     (`eval_sacrificeCheckGame_true_of_valid`), and with exact probability `q⁻¹` whenever
     `a * b ≠ c` for any arbitrary adversarial triple `(f, g, h)`
     (`eval_sacrificeCheckGame_true_eq_inv_of_invalid`).
   - `sacrificeBatchCheckGame q k a b c f g h` checks `(a, b, c)` in parallel against `k`
     sacrificed triples `(f j, g j, h j)` using independent uniform challenges
     `t : Fin k → ZMod q`, accepting with probability `1` when all triples are valid and with
     exact probability `(q⁻¹) ^ k` whenever `a * b ≠ c`
     (`eval_sacrificeBatchCheckGame_true_eq_inv_pow_of_invalid`).
3. **Information-Theoretic Privacy & `m`-Party Share Lifting (`sacrificeMaskEquiv`,
   `sacrificeOpeningGame`, `sacrificeTranscriptGame`, `sacrificeTranscriptSim`,
   `localSacrificeRho`, `localSacrificeSigma`, `localSacrificeTau`, `authSacrificeRho`,
   `authSacrificeSigma`, `authSacrificeTau`):**
   - For any valid triple `(a, b, c)` (`c = a * b`) and any fixed challenge `t : ZMod q`, when
     `(f, g)` is sampled uniformly from `ZMod q × ZMod q` with `h = f * g`, the opened pair
     `(ρ, σ) = (t * a - f, b - g)` is uniformly distributed on `ZMod q × ZMod q` (completely
     independent of `(a, b, c)` and `t`) and `τ = 0` deterministically
     (`eval_sacrificeTranscriptGame_eq_sim`).
   - In the `m`-party setting, parties compute local additive shares of `ρ`, `σ`, and `τ` both on
     `Beaver.TripleShare` (`sum_localSacrificeTau_eq`) and on SPDZ authenticated shares
     `SPDZ.AuthShare q m` (`AuthShare.Valid.authSacrificeRho`, `AuthShare.Valid.authSacrificeSigma`,
     `AuthShare.Valid.authSacrificeTau`), preserving the global MAC invariant `Valid alpha` and
     reconstructing exact `ρ`, `σ`, and `τ`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Sacrifice.rho`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.sigma`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.tau`: masked opening differences `ρ = t * a - f`,
  `σ = b - g`, and check expression `τ`.
* `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeCheckGame`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeBatchCheckGame`: single-challenge and `k`-fold
  parallel sacrificing soundness games in `ProbComp Bool`.
* `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeMaskEquiv`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeOpeningGame`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeTranscriptGame`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeTranscriptSim`: transcript privacy bijection,
  real transcript experiment, and input-independent simulator.
* `Cslib.Crypto.Protocols.MPC.Sacrifice.localSacrificeRho`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.localSacrificeSigma`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.localSacrificeTau`: `m`-party local additive share
  computations on `Beaver.TripleShare`.
* `Cslib.Crypto.Protocols.MPC.Sacrifice.authSacrificeRho`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.authSacrificeSigma`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.authSacrificeTau`: `m`-party SPDZ `AuthShare` sacrificing
  operations.

## Main results

* `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeTau_eq`: master defect identity
  `τ = t * (c - a * b) - (h - f * g)`.
* `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeTau_eq_zero_of_valid`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeTau_eq_zero_iff`: honest vanishing of `τ` and
  characterization of the unique accepting challenge `t = (h - f * g) * (c - a * b)⁻¹` over
  `ZMod q` when `a * b ≠ c`.
* `Cslib.Crypto.Protocols.MPC.Sacrifice.eval_sacrificeCheckGame_true_of_valid`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.eval_sacrificeCheckGame_true_eq_inv_of_invalid`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.eval_sacrificeBatchCheckGame_true_of_valid`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.eval_sacrificeBatchCheckGame_true_eq_inv_pow_of_invalid`:
  completeness (`= 1`) and exact soundness (`= q⁻¹` and `= (q⁻¹) ^ k`) for single and `k`-fold
  sacrificing.
* `Cslib.Crypto.Protocols.MPC.Sacrifice.eval_sacrificeOpeningGame`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.eval_sacrificeTranscriptGame_eq_sim`: exact uniform
  transcript simulation proving zero information leakage about the kept triple `(a, b, c)`.
* `Cslib.Crypto.Protocols.MPC.Sacrifice.sum_localSacrificeTau_eq`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.AuthShare.Valid.authSacrificeTau`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.secret_authSacrificeTau_eq`: `m`-party reconstruction and
  SPDZ MAC-invariant preservation.

## References

* [I. Damgård, V. Pastro, N. P. Smart, S. Zakarias, *Multiparty Computation from Somewhat
  Homomorphic Encryption*][DamgardPastroSmartZakarias2012], Section 4.2 / Figure 5 (exact page and
  figure locators unverified).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Chapter 23
  (exact page locators unverified).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Sacrifice

open Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Beaver Cslib.Crypto.Protocols.MPC.SPDZ
open scoped ENNReal NNReal

/-! ### Algebraic sacrificing expressions and master defect identity -/

/-- Masked first-coordinate difference `ρ = t * a - f` combining candidate coordinate `a` with
sacrificed coordinate `f` under challenge `t`. -/
@[expose] def rho {R : Type} [Sub R] [Mul R] (t a f : R) : R :=
  t * a - f

/-- Masked second-coordinate difference `σ = b - g` between candidate coordinate `b` and
sacrificed coordinate `g`. -/
@[expose] def sigma {R : Type} [Sub R] (b g : R) : R :=
  b - g

/-- Sacrificing check expression `τ = t * c - h - σ * f - ρ * g - ρ * σ`, where
`ρ = rho t a f` and `σ = sigma b g`. -/
@[expose] def tau {R : Type} [CommRing R] (t a b c f g h : R) : R :=
  t * c - h - sigma b g * f - rho t a f * g - rho t a f * sigma b g

/-- Equivalent linear-in-`(f, g, h)` form `τ = t * c - h - σ * f - ρ * b`. -/
theorem tau_eq_sub_mul_b {R : Type} [CommRing R] (t a b c f g h : R) :
    tau t a b c f g h = t * c - h - sigma b g * f - rho t a f * b := by
  simp only [tau, rho, sigma]
  ring

/-- **Master defect identity:** over any commutative ring `R`, the sacrificing check expression
`τ` equals `t * (c - a * b) - (h - f * g)`. -/
theorem sacrificeTau_eq {R : Type} [CommRing R] (t a b c f g h : R) :
    tau t a b c f g h = t * (c - a * b) - (h - f * g) := by
  simp only [tau, rho, sigma]
  ring

/-- **Algebraic completeness:** if both `(a, b, c)` and `(f, g, h)` are valid multiplication
triples (`c = a * b` and `h = f * g`), then `τ = 0` for every challenge `t : R`. -/
theorem sacrificeTau_eq_zero_of_valid {R : Type} [CommRing R] {a b c f g h : R}
    (hc : c = a * b) (hh : h = f * g) (t : R) :
    tau t a b c f g h = 0 := by
  rw [sacrificeTau_eq, hc, hh]
  ring

/-- **Unique bad challenge over a prime field `ZMod q`:** whenever `a * b ≠ c`, the sacrificing
check `τ = 0` holds if and only if `t = (h - f * g) * (c - a * b)⁻¹` (regardless of whether
`(f, g, h)` itself is valid). -/
theorem sacrificeTau_eq_zero_iff {q : ℕ} [Fact (Nat.Prime q)] {a b c f g h : ZMod q}
    (habc : a * b ≠ c) (t : ZMod q) :
    tau t a b c f g h = 0 ↔ t = (h - f * g) * (c - a * b)⁻¹ := by
  have hd : c - a * b ≠ 0 := sub_ne_zero.mpr (Ne.symm habc)
  rw [sacrificeTau_eq, sub_eq_zero, ← eq_mul_inv_iff_mul_eq₀ hd]

/-! ### Probabilistic soundness and `k`-fold parallel amplification over `ZMod q` -/

/-- Single-challenge sacrificing soundness game: samples a uniform challenge `t ← $ᵗ ZMod q` and
returns `decide (τ = 0)`. -/
noncomputable def sacrificeCheckGame (q : ℕ) [NeZero q] (a b c f g h : ZMod q) : ProbComp Bool := do
  let t ← $ᵗ ZMod q
  return decide (tau t a b c f g h = 0)

/-- `k`-fold parallel sacrificing game: samples `k` independent uniform challenges
`t ← $ᵗ (Fin k → ZMod q)` against `k` auxiliary triples `(f j, g j, h j)` and accepts if and
only if every check passes. -/
noncomputable def sacrificeBatchCheckGame (q k : ℕ) [NeZero q]
    (a b c : ZMod q) (f g h : Fin k → ZMod q) : ProbComp Bool := do
  let t ← $ᵗ (Fin k → ZMod q)
  return decide (∀ j : Fin k, tau (t j) a b c (f j) (g j) (h j) = 0)

/-- Honest distribution of `sacrificeCheckGame`: when `c = a * b` and `h = f * g`, the game
evaluates to `PMF.pure true`. -/
theorem eval_sacrificeCheckGame_eq_pure_true_of_valid {q : ℕ} [NeZero q]
    {a b c f g h : ZMod q} (hc : c = a * b) (hh : h = f * g) :
    ProbComp.eval (sacrificeCheckGame q a b c f g h) = PMF.pure true := by
  simp only [sacrificeCheckGame, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform,
    sacrificeTau_eq_zero_of_valid hc hh, decide_true]
  exact PMF.map_const _ true

/-- **Probabilistic completeness:** when `c = a * b` and `h = f * g`, `sacrificeCheckGame`
accepts with probability `1`. -/
theorem eval_sacrificeCheckGame_true_of_valid {q : ℕ} [NeZero q]
    {a b c f g h : ZMod q} (hc : c = a * b) (hh : h = f * g) :
    (ProbComp.eval (sacrificeCheckGame q a b c f g h)) true = 1 := by
  simp only [eval_sacrificeCheckGame_eq_pure_true_of_valid hc hh, PMF.pure_apply, ↓reduceIte]

/-- Real-valued completeness `Pr[sacrificeCheckGame q a b c f g h] = 1` for valid triples. -/
theorem probability_sacrificeCheckGame_of_valid {q : ℕ} [NeZero q]
    {a b c f g h : ZMod q} (hc : c = a * b) (hh : h = f * g) :
    Pr[sacrificeCheckGame q a b c f g h] = 1 := by
  rw [eval_sacrificeCheckGame_true_of_valid hc hh, ENNReal.toReal_one]

/-- **Exact probabilistic soundness:** over a prime field `ZMod q` (`[Fact (Nat.Prime q)]`),
whenever `a * b ≠ c`, `sacrificeCheckGame` outputs `true` with exact probability `q⁻¹` for any
arbitrary adversarial second triple `(f, g, h)`. -/
theorem eval_sacrificeCheckGame_true_eq_inv_of_invalid {q : ℕ} [Fact (Nat.Prime q)]
    {a b c : ZMod q} (habc : a * b ≠ c) (f g h : ZMod q) :
    (ProbComp.eval (sacrificeCheckGame q a b c f g h)) true = (q : ℝ≥0∞)⁻¹ := by
  simp only [sacrificeCheckGame, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform,
    ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  let t₀ : ZMod q := (h - f * g) * (c - a * b)⁻¹
  have hpre : ((fun t : ZMod q => decide (tau t a b c f g h = 0)) ⁻¹' {true}) = {t₀} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq]
    exact sacrificeTau_eq_zero_iff habc t
  rw [hpre, PMF.toOuterMeasure_uniformOfFintype]
  simp only [Set.mem_singleton_iff, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
    Finset.card_singleton, Nat.cast_one, one_mul, ZMod.card]

/-- Real-valued soundness `Pr[sacrificeCheckGame q a b c f g h] = 1 / q` when `a * b ≠ c`. -/
theorem probability_sacrificeCheckGame_of_invalid {q : ℕ} [Fact (Nat.Prime q)]
    {a b c : ZMod q} (habc : a * b ≠ c) (f g h : ZMod q) :
    Pr[sacrificeCheckGame q a b c f g h] = 1 / q := by
  rw [eval_sacrificeCheckGame_true_eq_inv_of_invalid habc f g h, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, one_div]

/-- **Completeness of `k`-fold parallel sacrificing:** if `c = a * b` and `h j = f j * g j` for
all `j : Fin k`, `sacrificeBatchCheckGame` accepts with probability `1`. -/
theorem eval_sacrificeBatchCheckGame_true_of_valid {q k : ℕ} [NeZero q]
    {a b c : ZMod q} {f g h : Fin k → ZMod q}
    (hc : c = a * b) (hh : ∀ j : Fin k, h j = f j * g j) :
    (ProbComp.eval (sacrificeBatchCheckGame q k a b c f g h)) true = 1 := by
  have hall : ∀ t : Fin k → ZMod q,
      decide (∀ j : Fin k, tau (t j) a b c (f j) (g j) (h j) = 0) = true := fun t =>
    decide_eq_true (fun j => sacrificeTau_eq_zero_of_valid hc (hh j) (t j))
  simp only [sacrificeBatchCheckGame, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform,
    hall]
  have hmap : PMF.map (fun _ : Fin k → ZMod q => true)
      (PMF.uniformOfFintype (Fin k → ZMod q)) = PMF.pure true :=
    PMF.map_const _ true
  rw [hmap]
  simp only [PMF.pure_apply, ↓reduceIte]

/-- **Exact `k`-fold parallel soundness:** over a prime field `ZMod q` (`[Fact (Nat.Prime q)]`),
whenever `a * b ≠ c`, `sacrificeBatchCheckGame q k` outputs `true` with exact probability
`(q⁻¹) ^ k` against any `k` arbitrary triples `(f j, g j, h j)`. -/
theorem eval_sacrificeBatchCheckGame_true_eq_inv_pow_of_invalid {q k : ℕ} [Fact (Nat.Prime q)]
    {a b c : ZMod q} (habc : a * b ≠ c) (f g h : Fin k → ZMod q) :
    (ProbComp.eval (sacrificeBatchCheckGame q k a b c f g h)) true = ((q : ℝ≥0∞)⁻¹) ^ k := by
  simp only [sacrificeBatchCheckGame, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform,
    ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  let t₀ : Fin k → ZMod q := fun j => (h j - f j * g j) * (c - a * b)⁻¹
  have hpre : ((fun t : Fin k → ZMod q =>
      decide (∀ j : Fin k, tau (t j) a b c (f j) (g j) (h j) = 0)) ⁻¹' {true}) = {t₀} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, funext_iff]
    exact forall_congr' fun j => sacrificeTau_eq_zero_iff habc (t j)
  rw [hpre, PMF.toOuterMeasure_uniformOfFintype]
  simp only [Set.mem_singleton_iff, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
    Finset.card_singleton, Nat.cast_one, one_mul, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, Nat.cast_pow, ENNReal.inv_pow]

/-- Real-valued `k`-fold parallel soundness `Pr[sacrificeBatchCheckGame q k ...] = (1 / q) ^ k`
when `a * b ≠ c`. -/
theorem probability_sacrificeBatchCheckGame_of_invalid {q k : ℕ} [Fact (Nat.Prime q)]
    {a b c : ZMod q} (habc : a * b ≠ c) (f g h : Fin k → ZMod q) :
    Pr[sacrificeBatchCheckGame q k a b c f g h] = (1 / (q : ℝ)) ^ k := by
  rw [eval_sacrificeBatchCheckGame_true_eq_inv_pow_of_invalid habc f g h, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-! ### Exact information-theoretic privacy of the kept triple `(a, b, c)` -/

/-- Bijection `(f, g) ↦ (t * a - f, b - g)` on `R × R` over any ring `R`, showing that a uniform
sacrificed pair `(f, g)` one-time-pads `(t * a, b)`. -/
@[expose] def sacrificeMaskEquiv {R : Type} [Ring R] (a b t : R) : R × R ≃ R × R where
  toFun fg := (rho t a fg.1, sigma b fg.2)
  invFun rs := (t * a - rs.1, b - rs.2)
  left_inv fg := by
    ext <;> simp only [rho, sigma, sub_sub_cancel]
  right_inv rs := by
    ext <;> simp only [rho, sigma, sub_sub_cancel]

/-- Opened masked pair `(ρ, σ)` produced by sacrificing a uniform pair `(f, g)` against `(a, b)`
under fixed challenge `t : ZMod q`. -/
noncomputable def sacrificeOpeningGame (q : ℕ) [NeZero q] (a b t : ZMod q) :
    ProbComp (ZMod q × ZMod q) := do
  let fg ← $ᵗ (ZMod q × ZMod q)
  return (rho t a fg.1, sigma b fg.2)

/-- Full sacrificing transcript `((ρ, σ), τ)` when `(f, g)` is sampled uniformly from
`ZMod q × ZMod q` and `h = f * g`. -/
noncomputable def sacrificeTranscriptGame (q : ℕ) [NeZero q] (a b c t : ZMod q) :
    ProbComp ((ZMod q × ZMod q) × ZMod q) := do
  let fg ← $ᵗ (ZMod q × ZMod q)
  let h := fg.1 * fg.2
  return ((rho t a fg.1, sigma b fg.2), tau t a b c fg.1 fg.2 h)

/-- Input-independent simulator for the sacrificing transcript: samples `(ρ, σ)` uniformly from
`ZMod q × ZMod q` and outputs `((ρ, σ), 0)` without reading `(a, b, c)` or `t`. -/
noncomputable def sacrificeTranscriptSim (q : ℕ) [NeZero q] :
    ProbComp ((ZMod q × ZMod q) × ZMod q) := do
  let rs ← $ᵗ (ZMod q × ZMod q)
  return (rs, 0)

/-- The opened pair `(ρ, σ)` is uniformly distributed on `ZMod q × ZMod q` for every `(a, b, t)`. -/
theorem eval_sacrificeOpeningGame (q : ℕ) [NeZero q] (a b t : ZMod q) :
    ProbComp.eval (sacrificeOpeningGame q a b t) = PMF.uniformOfFintype (ZMod q × ZMod q) := by
  simp only [sacrificeOpeningGame, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform]
  exact PMF.uniformOfFintype_map_equiv (sacrificeMaskEquiv a b t)

/-- **Perfect transcript simulation:** for any valid triple `(a, b, c)` (`c = a * b`) and any
challenge `t : ZMod q`, the joint transcript `((ρ, σ), τ)` is identically distributed to the
input-independent simulator `sacrificeTranscriptSim q`. -/
theorem eval_sacrificeTranscriptGame_eq_sim {q : ℕ} [NeZero q]
    {a b c : ZMod q} (hc : c = a * b) (t : ZMod q) :
    ProbComp.eval (sacrificeTranscriptGame q a b c t) =
      ProbComp.eval (sacrificeTranscriptSim q) := by
  have htau : ∀ fg : ZMod q × ZMod q, tau t a b c fg.1 fg.2 (fg.1 * fg.2) = 0 := fun fg =>
    sacrificeTau_eq_zero_of_valid hc rfl t
  simp only [sacrificeTranscriptGame, sacrificeTranscriptSim, bind_pure_comp,
    ProbComp.eval_map, ProbComp.eval_uniform, htau]
  calc
    (PMF.uniformOfFintype (ZMod q × ZMod q)).map
        (fun fg => (sacrificeMaskEquiv a b t fg, (0 : ZMod q)))
        = ((PMF.uniformOfFintype (ZMod q × ZMod q)).map (sacrificeMaskEquiv a b t)).map
            (fun rs => (rs, (0 : ZMod q))) := by
          rw [PMF.map_comp]
          rfl
    _ = (PMF.uniformOfFintype (ZMod q × ZMod q)).map (fun rs => (rs, (0 : ZMod q))) := by
          rw [PMF.uniformOfFintype_map_equiv (sacrificeMaskEquiv a b t)]

/-! ### Lifting to `m`-party `Beaver.TripleShare` and `SPDZ.AuthShare` -/

/-- Party `i`'s local additive share `t * a_i - f_i` of `ρ = t * a - f` from candidate triple
share `cand` and sacrificed triple share `sac`. -/
@[expose] def localSacrificeRho {R : Type} [Sub R] [Mul R]
    (t : R) (cand sac : TripleShare R) : R :=
  t * cand.a - sac.a

/-- Party `i`'s local additive share `b_i - g_i` of `σ = b - g` from candidate triple share
`cand` and sacrificed triple share `sac`. -/
@[expose] def localSacrificeSigma {R : Type} [Sub R] (cand sac : TripleShare R) : R :=
  cand.b - sac.b

/-- Party `i`'s local additive share of `τ = t * c - h - σ * f - ρ * g - ρ * σ`, where party `0`
subtracts the public product term `ρ * σ`. -/
@[expose] def localSacrificeTau {R : Type} [CommRing R] {m : ℕ}
    (i : Fin m) (t ρ σ : R) (cand sac : TripleShare R) : R :=
  t * cand.c - sac.c - σ * sac.a - ρ * sac.b - (if i.val = 0 then ρ * σ else 0)

/-- Sum of `localSacrificeRho` across all `m` parties reconstructs `rho t (∑ i, a_i) (∑ i, f_i)`. -/
theorem sum_localSacrificeRho {R : Type} [CommRing R] {m : ℕ}
    (t : R) (cand sac : Fin m → TripleShare R) :
    (∑ i : Fin m, localSacrificeRho t (cand i) (sac i)) =
      rho t (∑ i : Fin m, (cand i).a) (∑ i : Fin m, (sac i).a) := by
  simp only [localSacrificeRho, rho, Finset.sum_sub_distrib, Finset.mul_sum]

/-- Sum of `localSacrificeSigma` across all `m` parties reconstructs
`sigma (∑ i, b_i) (∑ i, g_i)`. -/
theorem sum_localSacrificeSigma {R : Type} [CommRing R] {m : ℕ}
    (cand sac : Fin m → TripleShare R) :
    (∑ i : Fin m, localSacrificeSigma (cand i) (sac i)) =
      sigma (∑ i : Fin m, (cand i).b) (∑ i : Fin m, (sac i).b) := by
  simp only [localSacrificeSigma, sigma, Finset.sum_sub_distrib]

/-- Sum of `localSacrificeTau` across all `m` parties (`m > 0`) reconstructs `tau` on the
reconstructed triples. -/
theorem sum_localSacrificeTau_eq {R : Type} [CommRing R] {m : ℕ} [NeZero m]
    (t : R) (cand sac : Fin m → TripleShare R) :
    let ρ := ∑ i : Fin m, localSacrificeRho t (cand i) (sac i)
    let σ := ∑ i : Fin m, localSacrificeSigma (cand i) (sac i)
    (∑ i : Fin m, localSacrificeTau i t ρ σ (cand i) (sac i)) =
      tau t (∑ i : Fin m, (cand i).a) (∑ i : Fin m, (cand i).b) (∑ i : Fin m, (cand i).c)
        (∑ i : Fin m, (sac i).a) (∑ i : Fin m, (sac i).b) (∑ i : Fin m, (sac i).c) := by
  intro ρ σ
  have h0 : (∑ i : Fin m, (if i.val = 0 then ρ * σ else (0 : R))) = ρ * σ := by
    have hite : ∀ i : Fin m,
        (if i.val = 0 then ρ * σ else (0 : R)) = (if i = (0 : Fin m) then ρ * σ else 0) :=
      fun i => by
        by_cases hi : i = 0
        · subst hi; simp
        · have hv : i.val ≠ 0 := fun h => hi (Fin.ext h)
          simp [hi, hv]
    rw [Finset.sum_congr rfl fun i _ => hite i]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [localSacrificeTau, Finset.sum_sub_distrib, Finset.mul_sum, h0, tau]
  have hρ : ρ = rho t (∑ i : Fin m, (cand i).a) (∑ i : Fin m, (sac i).a) :=
    sum_localSacrificeRho t cand sac
  have hσ : σ = sigma (∑ i : Fin m, (cand i).b) (∑ i : Fin m, (sac i).b) :=
    sum_localSacrificeSigma cand sac
  rw [hρ, hσ]

/-- SPDZ authenticated share `⟨ρ⟩ = t • ⟨a⟩ - ⟨f⟩`. -/
@[expose] def authSacrificeRho {q m : ℕ} (t : ZMod q) (sa sf : AuthShare q m) : AuthShare q m :=
  t • sa - sf

/-- SPDZ authenticated share `⟨σ⟩ = ⟨b⟩ - ⟨g⟩`. -/
@[expose] def authSacrificeSigma {q m : ℕ} (sb sg : AuthShare q m) : AuthShare q m :=
  sb - sg

/-- SPDZ authenticated share `⟨τ⟩ = t • ⟨c⟩ - ⟨h⟩ - σ • ⟨f⟩ - ρ • ⟨g⟩ - ρ * σ` given public
opened scalars `ρ, σ : ZMod q`. -/
@[expose] def authSacrificeTau {q m : ℕ} (t ρ σ : ZMod q)
    (sc sf sg sh : AuthShare q m) : AuthShare q m :=
  AuthShare.addConst (-(ρ * σ)) (t • sc - sh - σ • sf - ρ • sg)

/-- Reconstructed secret of `authSacrificeRho` is `rho t sa.secret sf.secret`. -/
theorem secret_authSacrificeRho {q m : ℕ} (t : ZMod q) (sa sf : AuthShare q m) :
    (authSacrificeRho t sa sf).secret = rho t sa.secret sf.secret := by
  simp only [authSacrificeRho, AuthShare.secret_sub, AuthShare.secret_smul, rho]

/-- Reconstructed secret of `authSacrificeSigma` is `sigma sb.secret sg.secret`. -/
theorem secret_authSacrificeSigma {q m : ℕ} (sb sg : AuthShare q m) :
    (authSacrificeSigma sb sg).secret = sigma sb.secret sg.secret := by
  simp only [authSacrificeSigma, AuthShare.secret_sub, sigma]

/-- Reconstructed secret of `authSacrificeTau` (`m > 0`) equals `tau` on the underlying shared
secrets when `ρ = (authSacrificeRho t sa sf).secret` and `σ = (authSacrificeSigma sb sg).secret`. -/
theorem secret_authSacrificeTau_eq {q m : ℕ} [NeZero m] (t : ZMod q)
    (sa sb sc sf sg sh : AuthShare q m) :
    let ρ := (authSacrificeRho t sa sf).secret
    let σ := (authSacrificeSigma sb sg).secret
    (authSacrificeTau t ρ σ sc sf sg sh).secret =
      tau t sa.secret sb.secret sc.secret sf.secret sg.secret sh.secret := by
  intro ρ σ
  have hρ : ρ = rho t sa.secret sf.secret := secret_authSacrificeRho t sa sf
  have hσ : σ = sigma sb.secret sg.secret := secret_authSacrificeSigma sb sg
  simp only [authSacrificeTau, AuthShare.secret_addConst, AuthShare.secret_sub,
    AuthShare.secret_smul, tau]
  rw [hρ, hσ]
  ring

/-- `Valid alpha` is preserved by `authSacrificeRho`. -/
theorem AuthShare.Valid.authSacrificeRho {q m : ℕ} {alpha : ZMod q} (t : ZMod q)
    {sa sf : AuthShare q m} (ha : sa.Valid alpha) (hf : sf.Valid alpha) :
    (Sacrifice.authSacrificeRho t sa sf).Valid alpha :=
  (ha.smul t).sub hf

/-- `Valid alpha` is preserved by `authSacrificeSigma`. -/
theorem AuthShare.Valid.authSacrificeSigma {q m : ℕ} {alpha : ZMod q}
    {sb sg : AuthShare q m} (hb : sb.Valid alpha) (hg : sg.Valid alpha) :
    (Sacrifice.authSacrificeSigma sb sg).Valid alpha :=
  hb.sub hg

/-- `Valid alpha` is preserved by `authSacrificeTau` (`m > 0`) whenever all input triple shares
satisfy `Valid alpha`. -/
theorem AuthShare.Valid.authSacrificeTau {q m : ℕ} [NeZero m] {alpha : ZMod q} (t ρ σ : ZMod q)
    {sc sf sg sh : AuthShare q m}
    (hc : sc.Valid alpha) (hf : sf.Valid alpha) (hg : sg.Valid alpha) (hh : sh.Valid alpha) :
    (Sacrifice.authSacrificeTau t ρ σ sc sf sg sh).Valid alpha :=
  AuthShare.Valid.addConst (-(ρ * σ)) ((((hc.smul t).sub hh).sub (hf.smul σ)).sub (hg.smul ρ))

/-- Each party `i`'s value share in `authSacrificeTau` matches `localSacrificeTau` applied to
party `i`'s `Beaver.TripleShare` projections. -/
theorem valShares_authSacrificeTau_eq_localSacrificeTau {q m : ℕ} (t ρ σ : ZMod q)
    (sa sb sc sf sg sh : AuthShare q m) (i : Fin m) :
    (authSacrificeTau t ρ σ sc sf sg sh).valShares i =
      localSacrificeTau i t ρ σ
        ⟨sa.valShares i, sb.valShares i, sc.valShares i⟩
        ⟨sf.valShares i, sg.valShares i, sh.valShares i⟩ := by
  change (if i.val = 0 then
      ((t * sc.valShares i - sh.valShares i) - σ * sf.valShares i - ρ * sg.valShares i) +
        -(ρ * σ)
    else
      (t * sc.valShares i - sh.valShares i) - σ * sf.valShares i - ρ * sg.valShares i) =
    t * sc.valShares i - sh.valShares i - σ * sf.valShares i - ρ * sg.valShares i -
      (if i.val = 0 then ρ * σ else 0)
  split_ifs <;> ring

end Cslib.Crypto.Protocols.MPC.Sacrifice
