/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.Plonk

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Concrete and Asymptotic Security for PLONK PIOP and KZG Compilation

This module lifts the univariate PLONK PIOP bounds (`CslibFrontier.Crypto.Protocols.Plonk.PIOP`)
and KZG-compiled algebraic PLONK bounds (`CslibFrontier.Crypto.Protocols.Plonk.KZG`) into concrete
`Cslib.Crypto.Game.SuccWithin` and `Cslib.Crypto.Game.IndistinguishableWithin` statements over
arbitrary concrete resource predicates `Within`, together with non-vacuous asymptotic
`Game.Indistinguishable` recovery and per-hypothesis sharpness / non-vacuity refutations:

1. **PLONK univariate PIOP games (`PlonkPIOPStrategy`, `PlonkPIOPProver`,
   `plonkPIOPVerifyGame`, `plonkPIOPSoundnessGame`):**
   * `indistinguishableWithin_plonkPIOPVerifyGame_valid` proves completeness of the honest strategy
     `plonkPIOPHonestStrategy` against `PMF.pure true` within `(3 * n : ℝ≥0) / |F|` (bounding the
     grand-product denominator failure event without assuming nonzero denominators externally).
   * `succWithin_plonkPIOPSoundnessGame` lifts `plonkPIOP_sound_le` to `Game.SuccWithin` with
     concrete soundness bound `(7 * n + 2 : ℝ≥0) / |F|` for arbitrary degree-bounded adaptive
     prover strategies.
   * `indistinguishable_plonkPIOPSoundnessGame` recovers asymptotic `Game.Indistinguishable` against
     `PMF.pure false` when `N` is polynomially bounded and `(|F m| : ℝ≥0)⁻¹` is negligible.
2. **KZG-compiled PLONK games (`PlonkKZGStrategy`, `PlonkKZGProver`, `plonkKZGVerifyGame`,
   `plonkKZGCheatGame`, `plonkKZGExtractGame`, `plonkKZGBatchCollGame`, `plonkKZGEscapeGame`):**
   * `indistinguishableWithin_plonkKZGVerifyGame_valid` proves completeness against `PMF.pure true`
     within `(3 * n : ℝ≥0) * expectedInvOrder P setup m`.
   * `succWithin_plonkKZGBatchCollGame` bounds adaptive batch-evaluation collisions committed
     before the batching challenge `r` (`CommitBeforeBatch`) by `expectedInvOrder P setup m`.
   * `succProbability_plonkKZGCheatGame_le_add_extract_batchColl` lifts the known-polynomial
     trichotomy `plonkKZGVerify_piop_or_extractTrapdoor_or_batchColl` directly to `Game` success
     probabilities: `Pr[Cheat] ≤ (7 * n + 2) * expectedInvOrder + Pr[Extract] + Pr[BatchColl]`.
   * `succWithin_plonkKZGEscapeGame`, `succProbability_plonkKZGCheatGame_le_escape_add_extract`, and
     `indistinguishable_plonkKZGEscapeGame` lift `plonkKZG_escape_prob_le` to `(7 * n + 3) *
     expectedInvOrder P setup m` and recover asymptotic `Game.Indistinguishable` for
     `plonkKZGEscapeGame` whenever `N` is polynomially bounded and `expectedInvOrder P setup` is
     negligible.
3. **Sharpness and non-vacuity refutations (`not_succWithin_*`, `toOuterMeasure_plonkQuot_*`,
   `succProbability_plonkKZGExtractGame_ge`):** demonstrates individually that dropping tag
   injectivity (`hinj`), witness polynomial degree (`ha`), quotient polynomial degree (`ht`),
   grand-product polynomial degree (`hZ`), SRS degree (`3 * n ≤ tSrs`, via
   `plonkKZGSrsShortStrategy` / `plonkKZGSrsShortStrategy_valid`), or pre-batching commitment
   (`CommitBeforeBatch`, via `plonkKZGAdaptiveStrategy` / `plonkKZGAdaptiveStrategy_valid`) admits
   explicit strategies violating the corresponding concrete bounds, and exhibits non-vacuous
   extraction (`plonkKZGExtractWitnessStrategy`).

## Scope

* **Ideal PIOP and known-polynomial (algebraic-prover) model boundaries:** `plonkPIOPSoundnessGame`
  is stated in the ideal-PIOP model where the prover commits directly to bounded-degree polynomials
  `(a, b, c, zStrat, tStrat)`. `plonkKZGEscapeGame` and the KZG trichotomy operate in the
  known-polynomial model where `PlonkKZGStrategy` carries explicit polynomials `(a, b, c, zStrat,
  tStrat)` matching `pf.comA .. pf.comT` (`FaithfulCommitments`); algebraic group model (AGM)
  knowledge extraction, strict-PPT `q`-SDH reductions (see `Cslib.Crypto.Protocols.KZG`),
  Fiat–Shamir / random-oracle compilation, and zero-knowledge blinding remain outside this model.
* **Primitive root hypothesis (`hω`):** `subgroupInterp`, `lagrangeZero`, and `permSigPoly` are
  exposed only via their `IsPrimitiveRoot ω n` evaluation interfaces in `Plonk.PIOP`, so an
  external witness directly unfolding `subgroupInterp` at a non-primitive root is outside the
  public PIOP module interface.
* **`[NeZero n]` guard:** at `n = 0`, `Fin 0` is empty so `PlonkSat C w` holds vacuously for every
  circuit and witness; `[NeZero n]` excludes that degenerate case.

## Main definitions

* `Cslib.Crypto.Protocols.Plonk.PlonkPIOPStrategy`, `Cslib.Crypto.Protocols.Plonk.PlonkPIOPProver`,
  `Cslib.Crypto.Protocols.Plonk.plonkPIOPHonestStrategy`,
  `Cslib.Crypto.Protocols.Plonk.plonkPIOPVerifyGame`,
  `Cslib.Crypto.Protocols.Plonk.plonkPIOPSoundnessGame`: strategy interface, honest strategy,
  and verification / soundness games for the PLONK PIOP.
* `Cslib.Crypto.Protocols.Plonk.expectedInvOrder`,
  `Cslib.Crypto.Protocols.Plonk.PlonkKZGStrategy`, `Cslib.Crypto.Protocols.Plonk.PlonkKZGProver`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGEventGame`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGVerifyGame`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGCheatGame`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGExtractGame`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGBatchCollGame`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGEscapeGame`: expected inverse group-order schedule, KZG
  prover strategy interface, and compiled verification, cheating, trapdoor-extraction,
  batch-collision, and escape `Game`s.

## Main results

* `Cslib.Crypto.Protocols.Plonk.indistinguishableWithin_plonkPIOPVerifyGame_valid`,
  `Cslib.Crypto.Protocols.Plonk.succWithin_plonkPIOPSoundnessGame`,
  `Cslib.Crypto.Protocols.Plonk.indistinguishable_plonkPIOPSoundnessGame`: concrete completeness,
  concrete `(7 * n + 2) / |F|` soundness, and asymptotic soundness recovery for the PLONK PIOP.
* `Cslib.Crypto.Protocols.Plonk.indistinguishableWithin_plonkKZGVerifyGame_valid`,
  `Cslib.Crypto.Protocols.Plonk.succWithin_plonkKZGBatchCollGame`,
  `Cslib.Crypto.Protocols.Plonk.succProbability_plonkKZGCheatGame_le_add_extract_batchColl`,
  `Cslib.Crypto.Protocols.Plonk.succWithin_plonkKZGEscapeGame`,
  `Cslib.Crypto.Protocols.Plonk.succProbability_plonkKZGCheatGame_le_escape_add_extract`,
  `Cslib.Crypto.Protocols.Plonk.indistinguishable_plonkKZGEscapeGame`: concrete completeness,
  batch-collision bound, probability-level extraction trichotomy, `(7 * n + 3) * expectedInvOrder`
  escape bound, and asymptotic escape-game indistinguishability for KZG-compiled PLONK.
* `Cslib.Crypto.Protocols.Plonk.not_succWithin_plonkPIOPSoundnessGame_of_not_injective`,
  `Cslib.Crypto.Protocols.Plonk.not_succWithin_plonkPIOPSoundnessGame_of_degreeExceeded`,
  `Cslib.Crypto.Protocols.Plonk.not_succWithin_plonkPIOPSoundnessGame_of_quotDegreeExceeded`,
  `Cslib.Crypto.Protocols.Plonk.toOuterMeasure_plonkQuot_Z_degree_sharp`,
  `Cslib.Crypto.Protocols.Plonk.not_succWithin_plonkKZGEscapeGame_of_srsShort`,
  `Cslib.Crypto.Protocols.Plonk.not_succWithin_plonkKZGBatchCollGame_of_adaptive`,
  `Cslib.Crypto.Protocols.Plonk.not_succWithin_plonkKZGEscapeGame_of_adaptive`,
  `Cslib.Crypto.Protocols.Plonk.succProbability_plonkKZGExtractGame_ge`: sharpness and non-vacuity
  witnesses.
-/

public section

namespace Cslib.Crypto.Protocols.Plonk

open Polynomial Finset Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.KZG Cslib.Crypto.Protocols.PolynomialIOP
open scoped BigOperators ENNReal NNReal

section PIOPConcrete

private theorem decide_eq_true_classical (p : Prop) :
    @decide p (Classical.propDecidable p) = true ↔ p :=
  @decide_eq_true_iff p (Classical.propDecidable p)

private theorem denBad_prob_le {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (k : Fin 3 → F) (ω : F) (σ : Equiv.Perm (Fin 3 × Fin n)) (w : PlonkWitness F n) :
    (PMF.uniformOfFintype (GrandProdChallenges F)).toOuterMeasure
        {ch : GrandProdChallenges F |
          ¬ ∀ p : Fin 3 × Fin n, wireVal w p + ch.β * tag k ω (σ p) + ch.γ ≠ 0} ≤
      ((3 * n : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  let φ : (F × F × F) × (Fin 3 × Fin n) → GrandProdChallenges F :=
    fun ⟨(β, α, ζ), p⟩ => ⟨β, -(wireVal w p + β * tag k ω (σ p)), α, ζ⟩
  have hsub : (Finset.univ.filter fun ch : GrandProdChallenges F =>
      ¬ ∀ p : Fin 3 × Fin n, wireVal w p + ch.β * tag k ω (σ p) + ch.γ ≠ 0) ⊆
      Finset.univ.image φ := by
    intro ch hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hmem
    rcases hmem with ⟨p, hp⟩
    refine Finset.mem_image.mpr ⟨((ch.β, ch.α, ch.ζ), p), Finset.mem_univ _, ?_⟩
    cases ch
    simp only [φ, GrandProdChallenges.mk.injEq, true_and, and_true]
    linear_combination -hp
  have hcard : (Finset.univ.filter fun ch : GrandProdChallenges F =>
      ¬ ∀ p : Fin 3 × Fin n, wireVal w p + ch.β * tag k ω (σ p) + ch.γ ≠ 0).card ≤
      Fintype.card F ^ 3 * (3 * n) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    simp [Fintype.card_prod, Fintype.card_fin, pow_three, mul_assoc]
  have htot : Fintype.card (GrandProdChallenges F) = Fintype.card F ^ 3 * Fintype.card F := by
    rw [Fintype.card_congr (GrandProdChallenges.equivProd F)]
    simp [Fintype.card_prod]
    ring
  rw [PMF.toOuterMeasure_uniformOfFintype, htot, ← div_eq_mul_inv]
  have hne : (Fintype.card F : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    ((Finset.univ.filter (· ∈ {ch : GrandProdChallenges F |
        ¬ ∀ p : Fin 3 × Fin n, wireVal w p + ch.β * tag k ω (σ p) + ch.γ ≠ 0})).card : ℝ≥0∞) /
        ((Fintype.card F ^ 3 * Fintype.card F : ℕ) : ℝ≥0∞)
      ≤ ((Fintype.card F ^ 3 * (3 * n) : ℕ) : ℝ≥0∞) /
          ((Fintype.card F ^ 3 * Fintype.card F : ℕ) : ℝ≥0∞) := by
        gcongr
        simpa [Set.mem_ofPred_eq] using hcard
    _ = ((3 * n : ℕ) : ℝ≥0∞) / Fintype.card F := by
        push_cast
        exact ENNReal.mul_div_mul_left _ _ (pow_ne_zero 3 hne)
          (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))

/-- Ideal-PIOP PLONK prover strategy consisting of wire polynomials `(a, b, c)`, an adaptive
grand-product polynomial `zStrat β γ`, and an adaptive quotient polynomial `tStrat β γ α`. -/
structure PlonkPIOPStrategy (F : Type*) [Semiring F] (n : ℕ) where
  /-- Left-wire polynomial `a(X)`. -/
  a : F[X]
  /-- Right-wire polynomial `b(X)`. -/
  b : F[X]
  /-- Output-wire polynomial `c(X)`. -/
  c : F[X]
  /-- Adaptive grand-product polynomial strategy after `(β, γ)` are sampled. -/
  zStrat : F → F → F[X]
  /-- Adaptive quotient polynomial strategy after `(β, γ, α)` are sampled. -/
  tStrat : F → F → F → F[X]

/-- Witness extracted from `st : PlonkPIOPStrategy F n` by evaluating `(a, b, c)` over
`subgroupNodes n ω`. -/
@[expose] def PlonkPIOPStrategy.witness {F : Type*} [CommRing F] {n : ℕ}
    (ω : F) (st : PlonkPIOPStrategy F n) : PlonkWitness F n where
  a i := st.a.eval (subgroupNodes n ω i)
  b i := st.b.eval (subgroupNodes n ω i)
  c i := st.c.eval (subgroupNodes n ω i)

/-- Standard PLONK PIOP degree bounds on `PlonkPIOPStrategy`: wire and grand-product polynomials
have degree at most `n - 1` and the quotient polynomial has degree at most `3 * n`. -/
@[expose] def PlonkPIOPStrategy.WithinDegree {F : Type*} [Semiring F] {n : ℕ}
    (st : PlonkPIOPStrategy F n) : Prop :=
  st.a.natDegree ≤ n - 1 ∧ st.b.natDegree ≤ n - 1 ∧ st.c.natDegree ≤ n - 1 ∧
    (∀ β γ, (st.zStrat β γ).natDegree ≤ n - 1) ∧
    (∀ β γ α, (st.tStrat β γ α).natDegree ≤ 3 * n)

/-- Randomized PLONK PIOP prover outputting distributions over `PlonkPIOPStrategy`. -/
structure PlonkPIOPProver (F : ℕ → Type) [∀ m, Semiring (F m)] (N : ℕ → ℕ) where
  /-- Distribution over ideal-PIOP strategies at parameter `m`. -/
  prove : ∀ m, PMF (PlonkPIOPStrategy (F m) (N m))

/-- Honest ideal-PIOP strategy built from witness `w` via `subgroupInterp`, `plonkGrandProd`, and
`plonkQuotPoly`. -/
@[expose] noncomputable def plonkPIOPHonestStrategy {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (C : PlonkCircuit F n) (k : Fin 3 → F) (ω : F) (w : PlonkWitness F n) :
    PlonkPIOPStrategy F n where
  a := subgroupInterp n ω w.a
  b := subgroupInterp n ω w.b
  c := subgroupInterp n ω w.c
  zStrat := plonkGrandProd k ω C.σ w
  tStrat β γ α := plonkQuotPoly C k ω (subgroupInterp n ω w.a) (subgroupInterp n ω w.b)
    (subgroupInterp n ω w.c) (plonkGrandProd k ω C.σ w β γ) β γ α

/-- Deterministic honest `PlonkPIOPProver` for witness family `w`. -/
@[expose] noncomputable def plonkPIOPHonestProver {F : ℕ → Type} [∀ m, Field (F m)]
    {N : ℕ → ℕ} [∀ m, NeZero (N m)] (C : ∀ m, PlonkCircuit (F m) (N m))
    (k : ∀ m, Fin 3 → F m) (ω : ∀ m, F m) (w : ∀ m, PlonkWitness (F m) (N m)) :
    PlonkPIOPProver F N where
  prove m := PMF.pure (plonkPIOPHonestStrategy (C m) (k m) (ω m) (w m))

@[simp]
theorem plonkPIOPHonestStrategy_witness {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (C : PlonkCircuit F n) (k : Fin 3 → F) {ω : F} (hω : IsPrimitiveRoot ω n)
    (w : PlonkWitness F n) :
    (plonkPIOPHonestStrategy C k ω w).witness ω = w := by
  cases w
  simp [plonkPIOPHonestStrategy, PlonkPIOPStrategy.witness, eval_subgroupInterp hω]

/-- Verification `Game` for the PLONK univariate PIOP against fixed circuit `(C, k, ω)`. -/
@[expose] noncomputable def plonkPIOPVerifyGame {F : ℕ → Type} [∀ m, Field (F m)]
    [∀ m, DecidableEq (F m)] [∀ m, Fintype (F m)] {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (C : ∀ m, PlonkCircuit (F m) (N m)) (k : ∀ m, Fin 3 → F m) (ω : ∀ m, F m)
    (prover : PlonkPIOPProver F N) (m : ℕ) : Game :=
  (prover.prove m).bind fun st =>
    (PMF.uniformOfFintype (GrandProdChallenges (F m))).map fun ch =>
      plonkPIOPVerify (C m) (k m) (ω m) st.a st.b st.c (st.zStrat ch.β ch.γ)
        (st.tStrat ch.β ch.γ ch.α) ch

/-- Soundness `Game` for the PLONK univariate PIOP: the prover wins if `plonkPIOPVerify`
accepts on an extracted witness `st.witness (ω m)` that fails `PlonkSat (C m)`. -/
@[expose] noncomputable def plonkPIOPSoundnessGame {F : ℕ → Type} [∀ m, Field (F m)]
    [∀ m, DecidableEq (F m)] [∀ m, Fintype (F m)] {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (C : ∀ m, PlonkCircuit (F m) (N m)) (k : ∀ m, Fin 3 → F m) (ω : ∀ m, F m)
    (prover : PlonkPIOPProver F N) (m : ℕ) : Game :=
  (prover.prove m).bind fun st =>
    (PMF.uniformOfFintype (GrandProdChallenges (F m))).map fun ch =>
      decide (plonkPIOPVerify (C m) (k m) (ω m) st.a st.b st.c (st.zStrat ch.β ch.γ)
        (st.tStrat ch.β ch.γ ch.α) ch = true ∧ ¬ PlonkSat (C m) (st.witness (ω m)))

/-- **PLONK PIOP concrete completeness:** whenever `Within m r P` guarantees `IsPrimitiveRoot`
and that every strategy in `(P.prove m).support` equals `plonkPIOPHonestStrategy` on a satisfied
witness `w`, `plonkPIOPVerifyGame` differs from `PMF.pure true` by at most `(3 * N m) / |F m|`
(from the probability of hitting a zero grand-product denominator). -/
theorem indistinguishableWithin_plonkPIOPVerifyGame_valid {F : ℕ → Type} {Resource : Type*}
    [∀ m, Field (F m)] [∀ m, DecidableEq (F m)] [∀ m, Fintype (F m)]
    {N : ℕ → ℕ} [∀ m, NeZero (N m)] (C : ∀ m, PlonkCircuit (F m) (N m))
    (k : ∀ m, Fin 3 → F m) (ω : ∀ m, F m) {Within : ℕ → Resource → PlonkPIOPProver F N → Prop}
    (hsat : ∀ m r P, Within m r P → IsPrimitiveRoot (ω m) (N m) ∧
      ∀ st ∈ (P.prove m).support,
        ∃ w, PlonkSat (C m) w ∧ st = plonkPIOPHonestStrategy (C m) (k m) (ω m) w) :
    Game.IndistinguishableWithin (plonkPIOPVerifyGame C k ω) (fun _ _ => PMF.pure true) Within
      (fun m _ => ((3 * N m : ℕ) : ℝ≥0) / (Fintype.card (F m) : ℝ≥0)) := by
  intro m r P hw
  obtain ⟨hω, hsupp⟩ := hsat m r P hw
  have hne : (Fintype.card (F m) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Game.advantage_pure_true, Game.failProbability_le_iff_apply_false_le,
    ENNReal.coe_div hne, ENNReal.coe_natCast, ENNReal.coe_natCast]
  refine PMF.bind_apply_le_on_support (P.prove m) fun st hst => ?_
  obtain ⟨w, ⟨hgate, hcopy⟩, rfl⟩ := hsupp st hst
  rw [show (PMF.map _ _ false) =
      (PMF.uniformOfFintype (GrandProdChallenges (F m))).toOuterMeasure
        {ch | plonkPIOPVerify (C m) (k m) (ω m) (plonkPIOPHonestStrategy (C m) (k m) (ω m) w).a
          (plonkPIOPHonestStrategy (C m) (k m) (ω m) w).b
          (plonkPIOPHonestStrategy (C m) (k m) (ω m) w).c
          ((plonkPIOPHonestStrategy (C m) (k m) (ω m) w).zStrat ch.β ch.γ)
          ((plonkPIOPHonestStrategy (C m) (k m) (ω m) w).tStrat ch.β ch.γ ch.α) ch ≠ true} by
      rw [Cslib.Probability.PMF.map_apply_eq_toOuterMeasure]
      congr 1; ext ch; simp]
  refine (MeasureTheory.measure_mono (t := {ch : GrandProdChallenges (F m) |
      ¬ ∀ p : Fin 3 × Fin (N m), wireVal w p + ch.β * tag (k m) (ω m) (C m |>.σ p) + ch.γ ≠ 0})
    fun ch hbad hden => ?_).trans (denBad_prob_le (k m) (ω m) (C m).σ w)
  obtain ⟨_, hqm, _⟩ := plonkPIOP_complete (C m) (k m) hω w hgate hcopy ch.β ch.γ ch.α hden
  refine hbad ?_
  rw [plonkPIOPVerify_eq_true_iff]
  simpa [plonkPIOPHonestStrategy, eval_mul, eval_sub, eval_pow, eval_X, eval_one] using
    congrArg (eval ch.ζ) hqm.symm

/-- **PLONK PIOP concrete soundness:** for any primitive root `ω m`, injective coset tags
`tag (k m) (ω m)`, and degree-bounded prover strategy support (`WithinDegree`), cheating in
`plonkPIOPSoundnessGame` succeeds with probability at most `(7 * N m + 2) / |F m|`. -/
theorem succWithin_plonkPIOPSoundnessGame {F : ℕ → Type} {Resource : Type*}
    [∀ m, Field (F m)] [∀ m, DecidableEq (F m)] [∀ m, Fintype (F m)]
    {N : ℕ → ℕ} [∀ m, NeZero (N m)] (C : ∀ m, PlonkCircuit (F m) (N m))
    (k : ∀ m, Fin 3 → F m) (ω : ∀ m, F m) {Within : ℕ → Resource → PlonkPIOPProver F N → Prop}
    (hvalid : ∀ m r P, Within m r P →
      IsPrimitiveRoot (ω m) (N m) ∧ Function.Injective (tag (n := N m) (k m) (ω m)) ∧
        ∀ st ∈ (P.prove m).support, st.WithinDegree) :
    Game.SuccWithin (plonkPIOPSoundnessGame C k ω) Within
      (fun m _ => ((7 * N m + 2 : ℕ) : ℝ≥0) / (Fintype.card (F m) : ℝ≥0)) := by
  intro m r P hw
  obtain ⟨hω, hinj, hdeg⟩ := hvalid m r P hw
  rw [Game.succProbability, plonkPIOPSoundnessGame]
  have hle : ((P.prove m).bind fun st =>
      (PMF.uniformOfFintype (GrandProdChallenges (F m))).map fun ch =>
        decide (plonkPIOPVerify (C m) (k m) (ω m) st.a st.b st.c (st.zStrat ch.β ch.γ)
          (st.tStrat ch.β ch.γ ch.α) ch = true ∧ ¬ PlonkSat (C m) (st.witness (ω m)))) true ≤
      ((7 * N m + 2 : ℕ) : ℝ≥0∞) / Fintype.card (F m) := by
    refine PMF.bind_apply_le_on_support (P.prove m) fun st hst => ?_
    obtain ⟨ha, hb, hc, hZ, ht⟩ := hdeg st hst
    rw [PMF.map_decide_apply_true]
    by_cases hsat : PlonkSat (C m) (st.witness (ω m))
    · have hemp : {ch : GrandProdChallenges (F m) |
          plonkPIOPVerify (C m) (k m) (ω m) st.a st.b st.c (st.zStrat ch.β ch.γ)
            (st.tStrat ch.β ch.γ ch.α) ch = true ∧ ¬ PlonkSat (C m) (st.witness (ω m))} = ∅ := by
        ext ch; simp [hsat]
      simp [hemp]
    · refine (MeasureTheory.measure_mono (t := {ch : GrandProdChallenges (F m) |
          plonkPIOPVerify (C m) (k m) (ω m) st.a st.b st.c (st.zStrat ch.β ch.γ)
            (st.tStrat ch.β ch.γ ch.α) ch = true}) fun _ h => by
          simp only [Set.mem_ofPred_eq] at h ⊢; exact h.1).trans ?_
      exact plonkPIOP_sound_le (C m) (k m) hω hinj st.a st.b st.c ha hb hc st.zStrat hZ
        st.tStrat ht hsat
  ennreal_to_nnreal using hle

/-- **Asymptotic recovery for PLONK PIOP soundness:** when `N` is polynomially bounded and
`(|F m| : ℝ≥0)⁻¹` is negligible along any admissible polynomial schedule `Within`,
`plonkPIOPSoundnessGame` is `Game.Indistinguishable` from `PMF.pure false`. -/
theorem indistinguishable_plonkPIOPSoundnessGame {F : ℕ → Type} {Resource : Type*}
    [∀ m, Field (F m)] [∀ m, DecidableEq (F m)] [∀ m, Fintype (F m)]
    {N : ℕ → ℕ} [∀ m, NeZero (N m)] (C : ∀ m, PlonkCircuit (F m) (N m))
    (k : ∀ m, Fin 3 → F m) (ω : ∀ m, F m) {Within : ℕ → Resource → PlonkPIOPProver F N → Prop}
    {Admissible : PlonkPIOPProver F N → Prop} (PolyResource : (ℕ → Resource) → Prop)
    (hvalid : ∀ m r P, Within m r P →
      IsPrimitiveRoot (ω m) (N m) ∧ Function.Injective (tag (n := N m) (k m) (ω m)) ∧
        ∀ st ∈ (P.prove m).support, st.WithinDegree)
    (hsched : ∀ P, Admissible P → ∃ r : ℕ → Resource, PolyResource r ∧ ∀ m, Within m (r m) P)
    (hN : PolynomiallyBounded N)
    (hF : Negligible (fun m => (Fintype.card (F m) : ℝ≥0)⁻¹)) :
    Game.Indistinguishable (plonkPIOPSoundnessGame C k ω) (fun _ _ => PMF.pure false)
      Admissible := by
  refine (succWithin_plonkPIOPSoundnessGame C k ω hvalid).indistinguishable_pure_false
    PolyResource hsched fun _ _ => ?_
  have hpoly : PolynomiallyBounded (fun m => 7 * N m + 2) :=
    ((PolynomiallyBounded.const 7).mul hN).add (.const 2)
  simpa only [div_eq_mul_inv, mul_comm] using hF.mul_polynomiallyBounded hpoly

end PIOPConcrete

section KZGConcrete

/-- Expected inverse group order `E_{desc ← setup m}[1 / P.G₀.order desc]` under group-description
distribution `setup`. -/
@[expose] noncomputable def expectedInvOrder (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (m : ℕ) : ℝ≥0 :=
  (∑' desc : P.G₀.Desc, setup m desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal

private theorem coe_mul_expectedInvOrder (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (c m : ℕ) :
    ((c * expectedInvOrder P setup m : ℝ≥0) : ℝ≥0∞) =
      ∑' desc : P.G₀.Desc, setup m desc * ((c : ℝ≥0∞) / P.G₀.order desc) := by
  have hfin : ∑' desc : P.G₀.Desc, setup m desc * (P.G₀.order desc : ℝ≥0∞)⁻¹ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc
      ∑' desc : P.G₀.Desc, setup m desc * (P.G₀.order desc : ℝ≥0∞)⁻¹
        ≤ ∑' desc : P.G₀.Desc, setup m desc * 1 := by
          refine tsum_le_tsum fun desc => ?_
          gcongr
          exact ENNReal.inv_le_one.mpr (by
            simpa only [Nat.one_le_cast] using (P.G₀.prime_order desc).one_lt.le)
      _ = 1 := by simp [PMF.tsum_coe]
  rw [ENNReal.coe_mul, ENNReal.coe_natCast, expectedInvOrder, ENNReal.coe_toNNReal hfin,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun desc => ?_
  rw [← mul_assoc, mul_comm (c : ℝ≥0∞) (setup m desc), mul_assoc, div_eq_mul_inv]

/-- Algebraic known-polynomial strategy for KZG-compiled PLONK: specifies explicit polynomials
`(a, b, c, zStrat, tStrat)` together with an adaptive proof selector `pf ch r`. -/
structure PlonkKZGStrategy (P : PairingGroupFamily) (desc : P.G₀.Desc) (n : ℕ) where
  /-- Left-wire polynomial `a(X)`. -/
  a : Polynomial (ZMod (P.G₀.order desc))
  /-- Right-wire polynomial `b(X)`. -/
  b : Polynomial (ZMod (P.G₀.order desc))
  /-- Output-wire polynomial `c(X)`. -/
  c : Polynomial (ZMod (P.G₀.order desc))
  /-- Adaptive grand-product polynomial strategy after `(β, γ)` are sampled. -/
  zStrat : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) → Polynomial (ZMod (P.G₀.order desc))
  /-- Adaptive quotient polynomial strategy after `(β, γ, α)` are sampled. -/
  tStrat : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) →
    Polynomial (ZMod (P.G₀.order desc))
  /-- Proof emitted given challenges `ch` and batching weights `r`. -/
  pf : GrandProdChallenges (ZMod (P.G₀.order desc)) → (Fin 13 → ZMod (P.G₀.order desc)) →
    PlonkKZGProof (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)

/-- Underlying ideal-PIOP strategy projected from `st : PlonkKZGStrategy P desc n`. -/
@[expose] noncomputable def PlonkKZGStrategy.toPIOPStrategy {P : PairingGroupFamily}
    {desc : P.G₀.Desc} {n : ℕ} (st : PlonkKZGStrategy P desc n) :
    PlonkPIOPStrategy (ZMod (P.G₀.order desc)) n where
  a := st.a
  b := st.b
  c := st.c
  zStrat := st.zStrat
  tStrat := st.tStrat

/-- Standard PLONK degree bounds on the polynomials carried by `st : PlonkKZGStrategy`. -/
@[expose] def PlonkKZGStrategy.WithinDegree {P : PairingGroupFamily} {desc : P.G₀.Desc} {n : ℕ}
    (st : PlonkKZGStrategy P desc n) : Prop :=
  st.toPIOPStrategy.WithinDegree

/-- SRS degree-bound predicate: all polynomials carried by `st` have degree at most `tSrs`. -/
@[expose] def PlonkKZGStrategy.SRSDegreeBounded {P : PairingGroupFamily} {desc : P.G₀.Desc} {n : ℕ}
    (tSrs : ℕ) (st : PlonkKZGStrategy P desc n) : Prop :=
  st.a.natDegree ≤ tSrs ∧ st.b.natDegree ≤ tSrs ∧ st.c.natDegree ≤ tSrs ∧
    (∀ β γ, (st.zStrat β γ).natDegree ≤ tSrs) ∧
    (∀ β γ α, (st.tStrat β γ α).natDegree ≤ tSrs)

/-- Known-polynomial commitment faithfulness: `pf.comA .. pf.comT` match `kzgCommit srs` of
`(a, b, c, zStrat ch.β ch.γ, tStrat ch.β ch.γ ch.α)` for every `(ch, r)`. -/
@[expose] def PlonkKZGStrategy.FaithfulCommitments {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {n tSrs : ℕ} (srs : KZGSRS P desc tSrs) (st : PlonkKZGStrategy P desc n) : Prop :=
  ∀ ch r, (st.pf ch r).comA = kzgCommit srs st.a ∧ (st.pf ch r).comB = kzgCommit srs st.b ∧
    (st.pf ch r).comC = kzgCommit srs st.c ∧
    (st.pf ch r).comZ = kzgCommit srs (st.zStrat ch.β ch.γ) ∧
    (st.pf ch r).comT = kzgCommit srs (st.tStrat ch.β ch.γ ch.α)

/-- Pre-batching commitment discipline: every field of `st.pf ch r` except the batched opening
proof `πζ` is fixed independently of the batching vector `r`. -/
@[expose] def PlonkKZGStrategy.CommitBeforeBatch {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {n : ℕ} (st : PlonkKZGStrategy P desc n) : Prop :=
  ∀ ch r, { st.pf ch r with πζ := 0 } = { st.pf ch 0 with πζ := 0 }

private theorem commitBeforeBatch_eq {P : PairingGroupFamily} {desc : P.G₀.Desc} {n : ℕ}
    {st : PlonkKZGStrategy P desc n} (hcb : st.CommitBeforeBatch)
    (ch : GrandProdChallenges (ZMod (P.G₀.order desc))) (r : Fin 13 → ZMod (P.G₀.order desc)) :
    { st.pf ch 0 with πζ := (st.pf ch r).πζ } = st.pf ch r := by
  have h := hcb ch r
  have h0 : (st.pf ch r) = { st.pf ch r with πζ := (st.pf ch r).πζ } := by cases st.pf ch r; rfl
  have h1 : { st.pf ch 0 with πζ := (st.pf ch r).πζ } =
      { { st.pf ch 0 with πζ := 0 } with πζ := (st.pf ch r).πζ } := by cases st.pf ch 0; rfl
  rw [h1, ← h]

/-- Randomized KZG-compiled PLONK prover taking `(m, desc, srs)`. -/
structure PlonkKZGProver (P : PairingGroupFamily) (tSrs N : ℕ → ℕ) where
  /-- Distribution over KZG-compiled PLONK prover strategies at `(m, desc, srs)`. -/
  prove : ∀ (m : ℕ) (desc : P.G₀.Desc), KZGSRS P desc (tSrs m) → PMF (PlonkKZGStrategy P desc (N m))

/-- Honest KZG-compiled PLONK strategy constructed from `plonkKZGProve`. -/
@[expose] noncomputable def plonkKZGHonestStrategy {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {n tSrs : ℕ} [NeZero n] (srs : KZGSRS P desc tSrs)
    (C : PlonkCircuit (ZMod (P.G₀.order desc)) n) (k : Fin 3 → ZMod (P.G₀.order desc))
    (ω : ZMod (P.G₀.order desc)) (w : PlonkWitness (ZMod (P.G₀.order desc)) n) :
    PlonkKZGStrategy P desc n where
  a := subgroupInterp n ω w.a
  b := subgroupInterp n ω w.b
  c := subgroupInterp n ω w.c
  zStrat := plonkGrandProd k ω C.σ w
  tStrat β γ α := plonkQuotPoly C k ω (subgroupInterp n ω w.a) (subgroupInterp n ω w.b)
    (subgroupInterp n ω w.c) (plonkGrandProd k ω C.σ w β γ) β γ α
  pf ch r := plonkKZGProve srs C k ω w ch r

/-- Deterministic honest KZG-compiled PLONK prover for `(C, k, ω, w)`. -/
@[expose] noncomputable def plonkKZGHonestProver (P : PairingGroupFamily) (tSrs N : ℕ → ℕ)
    [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    (w : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkWitness (ZMod (P.G₀.order desc)) (N m)) :
    PlonkKZGProver P tSrs N where
  prove m desc srs :=
    PMF.pure (plonkKZGHonestStrategy srs (C m desc) (k m desc) (ω m desc) (w m desc))

/-- Parameterized experiment template for KZG-compiled PLONK security games: samples `desc ← setup`,
samples ideal trapdoor `τ`, sets up `srs := KZGSRS.setup P desc (tSrs m) τ`, runs `prover.prove`,
and samples uniform challenges `(ch, r)` before evaluating `pred`. -/
@[expose] noncomputable def plonkKZGEventGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ)
    (pred : ∀ (m : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc) → KZGSRS P desc (tSrs m) →
      PlonkKZGStrategy P desc (N m) → GrandProdChallenges (ZMod (P.G₀.order desc)) →
      (Fin 13 → ZMod (P.G₀.order desc)) → Bool)
    (prover : PlonkKZGProver P tSrs N) (m : ℕ) : Game :=
  (setup m).bind fun desc =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun τ =>
      let srs := KZGSRS.setup P desc (tSrs m) τ
      (prover.prove m desc srs).bind fun st =>
        (PMF.uniformOfFintype (GrandProdChallenges (ZMod (P.G₀.order desc)))).bind fun ch =>
          (PMF.uniformOfFintype (Fin 13 → ZMod (P.G₀.order desc))).map fun r =>
            pred m desc τ srs st ch r

/-- KZG-compiled PLONK verification `Game`. -/
@[expose] noncomputable def plonkKZGVerifyGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc)) :
    PlonkKZGProver P tSrs N → ℕ → Game :=
  plonkKZGEventGame P setup tSrs N fun m desc _ srs st ch r =>
    plonkKZGVerify (N m) srs (k m desc) (ω m desc)
      (plonkKZGPreprocess srs (C m desc) (k m desc) (ω m desc)) (st.pf ch r) ch r

/-- KZG-compiled PLONK cheating `Game`: `plonkKZGVerify` accepts on an extracted witness that
fails `PlonkSat`. -/
@[expose] noncomputable def plonkKZGCheatGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc)) :
    PlonkKZGProver P tSrs N → ℕ → Game :=
  plonkKZGEventGame P setup tSrs N fun m desc _ srs st ch r =>
    plonkKZGVerify (N m) srs (k m desc) (ω m desc)
      (plonkKZGPreprocess srs (C m desc) (k m desc) (ω m desc)) (st.pf ch r) ch r &&
      decide (¬ PlonkSat (C m desc) (st.toPIOPStrategy.witness (ω m desc)))

/-- Trapdoor-extraction predicate on `st` at `(τ, srs, ch, r)`. -/
@[expose] def plonkKZGExtractOk {P : PairingGroupFamily} {desc : P.G₀.Desc} {n tSrs : ℕ}
    (τ : ZMod (P.G₀.order desc)) (srs : KZGSRS P desc tSrs)
    (C : PlonkCircuit (ZMod (P.G₀.order desc)) n) (k : Fin 3 → ZMod (P.G₀.order desc))
    (ω : ZMod (P.G₀.order desc)) (st : PlonkKZGStrategy P desc n)
    (ch : GrandProdChallenges (ZMod (P.G₀.order desc)))
    (r : Fin 13 → ZMod (P.G₀.order desc)) : Prop :=
  ∃ z w, plonkKZGExtract srs C k ω st.a st.b st.c (st.zStrat ch.β ch.γ)
      (st.tStrat ch.β ch.γ ch.α) (st.pf ch r) ch.ζ r = some (z, w) ∧
    τ ≠ z ∧ w = (τ - z)⁻¹ • P.G₀.generator desc ∧
    P.pair desc w (srs.g1Tau - z • P.G₁.generator desc) = P.GT.generator desc

/-- Shifted-trapdoor extraction `Game` via `plonkKZGExtract`. -/
@[expose] noncomputable def plonkKZGExtractGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ)
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc)) :
    PlonkKZGProver P tSrs N → ℕ → Game :=
  plonkKZGEventGame P setup tSrs N fun m desc τ srs st ch r =>
    let := Classical.propDecidable
    decide (plonkKZGExtractOk τ srs (C m desc) (k m desc) (ω m desc) st ch r)

/-- Linear-combination batch-evaluation collision `Game` at `ch.ζ`. -/
@[expose] noncomputable def plonkKZGBatchCollGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ)
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc)) :
    PlonkKZGProver P tSrs N → ℕ → Game :=
  plonkKZGEventGame P setup tSrs N fun m desc _ _ st ch r =>
    let := Classical.propDecidable
    let polys := plonkKZGPolys (C m desc) (k m desc) (ω m desc) st.a st.b st.c
      (st.zStrat ch.β ch.γ) (st.tStrat ch.β ch.γ ch.α)
    decide ((∃ i : Fin 13, (polys i).eval ch.ζ ≠ plonkKZGEvals (st.pf ch r) i) ∧
      (∑ i : Fin 13, r i * (polys i).eval ch.ζ =
        ∑ i : Fin 13, r i * plonkKZGEvals (st.pf ch r) i))

/-- Escape `Game` for KZG-compiled PLONK: `plonkKZGVerify` accepts an unsatisfied witness without
`plonkKZGExtract` returning a valid shifted-trapdoor witness. -/
@[expose] noncomputable def plonkKZGEscapeGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc)) :
    PlonkKZGProver P tSrs N → ℕ → Game :=
  plonkKZGEventGame P setup tSrs N fun m desc τ srs st ch r =>
    let := Classical.propDecidable
    decide (plonkKZGVerify (N m) srs (k m desc) (ω m desc)
        (plonkKZGPreprocess srs (C m desc) (k m desc) (ω m desc)) (st.pf ch r) ch r = true ∧
      ¬ PlonkSat (C m desc) (st.toPIOPStrategy.witness (ω m desc)) ∧
      ¬ plonkKZGExtractOk τ srs (C m desc) (k m desc) (ω m desc) st ch r)

private theorem plonkKZGEventGame_apply_le (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ)
    (pred : ∀ (m : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc) → KZGSRS P desc (tSrs m) →
      PlonkKZGStrategy P desc (N m) → GrandProdChallenges (ZMod (P.G₀.order desc)) →
      (Fin 13 → ZMod (P.G₀.order desc)) → Bool)
    (prover : PlonkKZGProver P tSrs N) (m c : ℕ) (b : Bool)
    (hpt : ∀ desc ∈ (setup m).support, ∀ τ : ZMod (P.G₀.order desc),
      let srs := KZGSRS.setup P desc (tSrs m) τ
      ∀ st ∈ (prover.prove m desc srs).support,
        (PMF.uniformOfFintype (GrandProdChallenges (ZMod (P.G₀.order desc)) ×
            (Fin 13 → ZMod (P.G₀.order desc)))).toOuterMeasure
          {x | pred m desc τ srs st x.1 x.2 = b} ≤
          (c : ℝ≥0∞) / P.G₀.order desc) :
    (plonkKZGEventGame P setup tSrs N pred prover m) b ≤
      ((c * expectedInvOrder P setup m : ℝ≥0) : ℝ≥0∞) := by
  rw [coe_mul_expectedInvOrder, plonkKZGEventGame, PMF.bind_apply]
  refine tsum_le_tsum fun desc => ?_
  by_cases hdesc : desc ∈ (setup m).support
  · refine mul_le_mul_of_nonneg_left (PMF.bind_apply_le_on_support _ fun τ _ =>
      PMF.bind_apply_le_on_support _ fun st hst => ?_) zero_le
    have hpair : ((PMF.uniformOfFintype (GrandProdChallenges (ZMod (P.G₀.order desc)))).bind
        fun ch => (PMF.uniformOfFintype (Fin 13 → ZMod (P.G₀.order desc))).map fun r =>
          pred m desc τ (KZGSRS.setup P desc (tSrs m) τ) st ch r) b =
        (PMF.uniformOfFintype (GrandProdChallenges (ZMod (P.G₀.order desc)) ×
            (Fin 13 → ZMod (P.G₀.order desc)))).toOuterMeasure
          {x | pred m desc τ (KZGSRS.setup P desc (tSrs m) τ) st x.1 x.2 = b} := by
      rw [← Cslib.Probability.PMF.map_apply_eq_toOuterMeasure]
      symm
      rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
      simp [PMF.map_comp, Function.comp_def]
    exact hpair.symm ▸ hpt desc hdesc τ st hst
  · rw [PMF.mem_support_iff, not_not] at hdesc; simp [hdesc]

private theorem plonkKZGEventGame_le_add (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (tSrs N : ℕ → ℕ)
    (pred pred₁ pred₂ : ∀ (m : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc) →
      KZGSRS P desc (tSrs m) → PlonkKZGStrategy P desc (N m) →
      GrandProdChallenges (ZMod (P.G₀.order desc)) → (Fin 13 → ZMod (P.G₀.order desc)) → Bool)
    (prover : PlonkKZGProver P tSrs N) (m : ℕ)
    (himp : ∀ desc ∈ (setup m).support, ∀ τ, let srs := KZGSRS.setup P desc (tSrs m) τ
      ∀ st ∈ (prover.prove m desc srs).support, ∀ ch r,
        pred m desc τ srs st ch r = true →
          pred₁ m desc τ srs st ch r = true ∨ pred₂ m desc τ srs st ch r = true) :
    Game.succProbability (plonkKZGEventGame P setup tSrs N pred prover m) ≤
      Game.succProbability (plonkKZGEventGame P setup tSrs N pred₁ prover m) +
        Game.succProbability (plonkKZGEventGame P setup tSrs N pred₂ prover m) := by
  have hle : (plonkKZGEventGame P setup tSrs N pred prover m) true ≤
      (plonkKZGEventGame P setup tSrs N pred₁ prover m) true +
        (plonkKZGEventGame P setup tSrs N pred₂ prover m) true := by
    rw [plonkKZGEventGame, plonkKZGEventGame, plonkKZGEventGame, PMF.bind_apply,
      PMF.bind_apply, PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun desc => ?_
    by_cases hdesc : desc ∈ (setup m).support
    · rw [← mul_add]; gcongr
      rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
      refine tsum_le_tsum fun τ => ?_
      rw [← mul_add]; gcongr
      rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
      refine tsum_le_tsum fun st => ?_
      by_cases hst : st ∈ (prover.prove m desc (KZGSRS.setup P desc (tSrs m) τ)).support
      · rw [← mul_add]; gcongr
        rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
        refine tsum_le_tsum fun ch => ?_
        rw [← mul_add]; gcongr
        rw [PMF.map_apply, PMF.map_apply, PMF.map_apply, ← tsum_add]
        refine tsum_le_tsum fun r => ?_
        cases h : pred m desc τ (KZGSRS.setup P desc (tSrs m) τ) st ch r
        · simp
        · rcases himp desc hdesc τ st hst ch r h with h' | h' <;> simp [h']
      · rw [PMF.mem_support_iff, not_not] at hst; simp [hst]
    · rw [PMF.mem_support_iff, not_not] at hdesc; simp [hdesc]
  rw [Game.succProbability_le_iff_apply_true_le]
  exact hle.trans (by simp [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)])

/-- **KZG-compiled PLONK concrete completeness:** when `Within m r prover` ensures `3 * N m - 1 ≤
tSrs m`, `IsPrimitiveRoot`, and honest strategies on satisfied witnesses, `plonkKZGVerifyGame`
differs from `PMF.pure true` by at most `(3 * N m : ℝ≥0) * expectedInvOrder P setup m`. -/
theorem indistinguishableWithin_plonkKZGVerifyGame_valid (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    {Resource : Type*} {Within : ℕ → Resource → PlonkKZGProver P tSrs N → Prop}
    (hsat : ∀ m r prover, Within m r prover → 3 * N m - 1 ≤ tSrs m ∧
      ∀ desc ∈ (setup m).support, IsPrimitiveRoot (ω m desc) (N m) ∧
        ∀ τ, ∀ st ∈ (prover.prove m desc (KZGSRS.setup P desc (tSrs m) τ)).support,
          ∃ w, PlonkSat (C m desc) w ∧
            st = plonkKZGHonestStrategy (KZGSRS.setup P desc (tSrs m) τ)
              (C m desc) (k m desc) (ω m desc) w) :
    Game.IndistinguishableWithin (plonkKZGVerifyGame P setup tSrs N C k ω)
      (fun _ _ => PMF.pure true) Within
      (fun m _ => ((3 * N m : ℕ) : ℝ≥0) * expectedInvOrder P setup m) := by
  intro m r prover hw
  obtain ⟨htSrs, hdesc⟩ := hsat m r prover hw
  rw [Game.advantage_pure_true, Game.failProbability_le_iff_apply_false_le]
  refine plonkKZGEventGame_apply_le P setup tSrs N _ prover m (3 * N m) false
    fun desc hmem τ st hst => ?_
  obtain ⟨hω, hsupp⟩ := hdesc desc hmem
  obtain ⟨w, ⟨hgate, hcopy⟩, rfl⟩ := hsupp τ st hst
  have _ : Fact (Nat.Prime (P.G₀.order desc)) := ⟨P.G₀.prime_order desc⟩
  refine (MeasureTheory.measure_mono (t := {x : GrandProdChallenges (ZMod (P.G₀.order desc)) ×
      (Fin 13 → ZMod (P.G₀.order desc)) | ¬ ∀ p : Fin 3 × Fin (N m),
        wireVal w p + ((Equiv.refl _) x).1.β * tag (k m desc) (ω m desc) ((C m desc).σ p) +
          ((Equiv.refl _) x).1.γ ≠ 0})
    fun x hx hden => ?_).trans ?_
  · simp only [Set.mem_ofPred_eq] at hx ⊢
    have hcomp := plonkKZG_complete (P := P) (desc := desc) htSrs τ (C m desc) (k m desc) hω w
      hgate hcopy x.1 x.2 hden
    exact Bool.false_ne_true (hx ▸ hcomp)
  · rw [PMF.toOuterMeasure_uniformOfFintype_fst (Equiv.refl _)
      (fun ch : GrandProdChallenges (ZMod (P.G₀.order desc)) => ¬ ∀ p : Fin 3 × Fin (N m),
        wireVal w p + ch.β * tag (k m desc) (ω m desc) ((C m desc).σ p) + ch.γ ≠ 0)]
    simpa only [ZMod.card] using denBad_prob_le (k m desc) (ω m desc) (C m desc).σ w

/-- **Concrete batch-evaluation collision bound:** under `CommitBeforeBatch`, any cheating proof's
batched scalar combination matches the true linear combination at `ch.ζ` while disagreeing on some
coordinate with probability at most `expectedInvOrder P setup m`. -/
theorem succWithin_plonkKZGBatchCollGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ)
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    {Resource : Type*} {Within : ℕ → Resource → PlonkKZGProver P tSrs N → Prop}
    (hvalid : ∀ m r prover, Within m r prover →
      ∀ desc ∈ (setup m).support, ∀ τ,
        ∀ st ∈ (prover.prove m desc (KZGSRS.setup P desc (tSrs m) τ)).support,
          st.CommitBeforeBatch) :
    Game.SuccWithin (plonkKZGBatchCollGame P setup tSrs N C k ω) Within
      (fun m _ => expectedInvOrder P setup m) := by
  intro m r prover hw
  have hcb := hvalid m r prover hw
  rw [Game.succProbability_le_iff_apply_true_le]
  refine (plonkKZGEventGame_apply_le P setup tSrs N _ prover m 1 true fun desc hmem τ st hst =>
    ?_).trans_eq (by simp)
  have hcb_st := hcb desc hmem τ st hst
  have _ : Fact (Nat.Prime (P.G₀.order desc)) := ⟨P.G₀.prime_order desc⟩
  refine (PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _) (fun _ => True) _
    (p_top := 0) (p_bot := (1 : ℝ≥0∞) / P.G₀.order desc) (by simp) fun ch _ => ?_).trans
    (by simp)
  dsimp only
  let polys := plonkKZGPolys (C m desc) (k m desc) (ω m desc) st.a st.b st.c
    (st.zStrat ch.β ch.γ) (st.tStrat ch.β ch.γ ch.α)
  have hev : ∀ r' : Fin 13 → ZMod (P.G₀.order desc),
      plonkKZGEvals (st.pf ch r') = plonkKZGEvals (st.pf ch 0) := fun r' => by
    have h0 := commitBeforeBatch_eq hcb_st ch r'
    ext i
    rw [← h0]
    fin_cases i <;> rfl
  have hsub_set : {r' : Fin 13 → ZMod (P.G₀.order desc) |
      @decide ((∃ i : Fin 13, (polys i).eval ch.ζ ≠ plonkKZGEvals (st.pf ch r') i) ∧
        ∑ i : Fin 13, r' i * (polys i).eval ch.ζ =
          ∑ i : Fin 13, r' i * plonkKZGEvals (st.pf ch r') i)
        (Classical.propDecidable _) = true} ⊆
      {r' : Fin 13 → ZMod (P.G₀.order desc) |
        (∃ i : Fin 13, (polys i).eval ch.ζ ≠ plonkKZGEvals (st.pf ch 0) i) ∧
        ∑ i : Fin 13, r' i * (polys i).eval ch.ζ =
          ∑ i : Fin 13, r' i * plonkKZGEvals (st.pf ch 0) i} := by
    intro r' hr'
    simp only [Set.mem_ofPred_eq, decide_eq_true_classical] at hr' ⊢
    rw [hev r'] at hr'
    exact hr'
  refine (MeasureTheory.measure_mono hsub_set).trans ?_
  by_cases hall : ∀ i : Fin 13, (polys i).eval ch.ζ = plonkKZGEvals (st.pf ch 0) i
  · have hemp : {r' : Fin 13 → ZMod (P.G₀.order desc) |
        (∃ i : Fin 13, (polys i).eval ch.ζ ≠ plonkKZGEvals (st.pf ch 0) i) ∧
          ∑ i : Fin 13, r' i * (polys i).eval ch.ζ =
            ∑ i : Fin 13, r' i * plonkKZGEvals (st.pf ch 0) i} = ∅ := by
      ext r'; simp [hall]
    simp [hemp]
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hsub2 : {r' : Fin 13 → ZMod (P.G₀.order desc) |
        (∃ i : Fin 13, (polys i).eval ch.ζ ≠ plonkKZGEvals (st.pf ch 0) i) ∧
          ∑ i : Fin 13, r' i * (polys i).eval ch.ζ =
            ∑ i : Fin 13, r' i * plonkKZGEvals (st.pf ch 0) i} ⊆
        {r' : Fin 13 → ZMod (P.G₀.order desc) |
          ∑ i : Fin 13, r' i * (polys i).eval ch.ζ =
            ∑ i : Fin 13, r' i * plonkKZGEvals (st.pf ch 0) i} := fun _ h => h.2
    refine (MeasureTheory.measure_mono hsub2).trans ?_
    rw [toOuterMeasure_batchEval_eq (fun p z => Polynomial.eval z p) polys ch.ζ
      (plonkKZGEvals (st.pf ch 0)) hi₀, ZMod.card, one_div]

/-- **Probability-level KZG PLONK extraction trichotomy:** whenever `N m - 1 ≤ tSrs m` and
every strategy in `prover`'s support has primitive `ω`, injective tags, `WithinDegree`,
`SRSDegreeBounded (tSrs m)`, and `FaithfulCommitments`, cheating probability is bounded by the
ideal PIOP soundness bound `(7 * N m + 2) * expectedInvOrder` plus the concrete extraction and
batch-collision probabilities on the *same* `prover`. -/
theorem succProbability_plonkKZGCheatGame_le_add_extract_batchColl (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    (prover : PlonkKZGProver P tSrs N) (m : ℕ) (htSrs : N m - 1 ≤ tSrs m)
    (hvalid : ∀ desc ∈ (setup m).support, IsPrimitiveRoot (ω m desc) (N m) ∧
      Function.Injective (tag (n := N m) (k m desc) (ω m desc)) ∧
      ∀ τ, let srs := KZGSRS.setup P desc (tSrs m) τ
        ∀ st ∈ (prover.prove m desc srs).support,
          st.WithinDegree ∧ st.SRSDegreeBounded (tSrs m) ∧ st.FaithfulCommitments srs) :
    Game.succProbability (plonkKZGCheatGame P setup tSrs N C k ω prover m) ≤
      ((7 * N m + 2 : ℕ) : ℝ≥0) * expectedInvOrder P setup m +
        Game.succProbability (plonkKZGExtractGame P setup tSrs N C k ω prover m) +
        Game.succProbability (plonkKZGBatchCollGame P setup tSrs N C k ω prover m) := by
  let piopPred (m : ℕ) (desc : P.G₀.Desc) (_ : ZMod (P.G₀.order desc))
      (_ : KZGSRS P desc (tSrs m)) (st : PlonkKZGStrategy P desc (N m))
      (ch : GrandProdChallenges (ZMod (P.G₀.order desc)))
      (_ : Fin 13 → ZMod (P.G₀.order desc)) : Bool :=
    decide (plonkPIOPVerify (C m desc) (k m desc) (ω m desc) st.a st.b st.c
        (st.zStrat ch.β ch.γ) (st.tStrat ch.β ch.γ ch.α) ch = true ∧
      ¬ PlonkSat (C m desc) (st.toPIOPStrategy.witness (ω m desc)))
  let restPred (m : ℕ) (desc : P.G₀.Desc) (τ : ZMod (P.G₀.order desc))
      (srs : KZGSRS P desc (tSrs m)) (st : PlonkKZGStrategy P desc (N m))
      (ch : GrandProdChallenges (ZMod (P.G₀.order desc)))
      (r : Fin 13 → ZMod (P.G₀.order desc)) : Bool :=
    let := Classical.propDecidable
    let polys := plonkKZGPolys (C m desc) (k m desc) (ω m desc) st.a st.b st.c
      (st.zStrat ch.β ch.γ) (st.tStrat ch.β ch.γ ch.α)
    decide (plonkKZGExtractOk τ srs (C m desc) (k m desc) (ω m desc) st ch r) ||
      decide ((∃ i : Fin 13, (polys i).eval ch.ζ ≠ plonkKZGEvals (st.pf ch r) i) ∧
        ∑ i : Fin 13, r i * (polys i).eval ch.ζ = ∑ i : Fin 13, r i * plonkKZGEvals (st.pf ch r) i)
  have hsplit1 : Game.succProbability (plonkKZGCheatGame P setup tSrs N C k ω prover m) ≤
      Game.succProbability (plonkKZGEventGame P setup tSrs N piopPred prover m) +
        Game.succProbability (plonkKZGEventGame P setup tSrs N restPred prover m) := by
    refine plonkKZGEventGame_le_add P setup tSrs N _ piopPred restPred prover m
      fun desc hdesc τ st hst ch r hcheat => ?_
    obtain ⟨_, ⟨haS, hbS, hcS, hZS, htS⟩, hfc⟩ := (hvalid desc hdesc).2.2 τ st hst
    obtain ⟨hcomA, hcomB, hcomC, hcomZ, hcomT⟩ := hfc ch r
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheat
    rcases plonkKZGVerify_piop_or_extractTrapdoor_or_batchColl htSrs τ (C m desc) (k m desc)
      (ω m desc) st.a st.b st.c (st.zStrat ch.β ch.γ) (st.tStrat ch.β ch.γ ch.α)
      haS hbS hcS (hZS _ _) (htS _ _ _) (st.pf ch r) hcomA hcomB hcomC hcomZ hcomT ch r
      hcheat.1 with hpiop | hext | hbc
    · left
      dsimp only [piopPred]
      exact decide_eq_true ⟨hpiop, hcheat.2⟩
    · right
      dsimp only [restPred]
      let := Classical.propDecidable
      exact Bool.or_eq_true _ _ |>.mpr (Or.inl (decide_eq_true hext))
    · right
      dsimp only [restPred]
      let := Classical.propDecidable
      exact Bool.or_eq_true _ _ |>.mpr (Or.inr (decide_eq_true hbc))
  have hsplit2 : Game.succProbability (plonkKZGEventGame P setup tSrs N restPred prover m) ≤
      Game.succProbability (plonkKZGExtractGame P setup tSrs N C k ω prover m) +
        Game.succProbability (plonkKZGBatchCollGame P setup tSrs N C k ω prover m) :=
    plonkKZGEventGame_le_add P setup tSrs N restPred _ _ prover m fun _ _ _ _ _ _ _ h => by
      simpa only [restPred, Bool.or_eq_true] using h
  have hpiop : Game.succProbability (plonkKZGEventGame P setup tSrs N piopPred prover m) ≤
      ((7 * N m + 2 : ℕ) : ℝ≥0) * expectedInvOrder P setup m := by
    rw [Game.succProbability_le_iff_apply_true_le]
    refine plonkKZGEventGame_apply_le P setup tSrs N piopPred prover m (7 * N m + 2) true
      fun desc hdesc τ st hst => ?_
    obtain ⟨hω, hinj, hsupp⟩ := hvalid desc hdesc
    obtain ⟨⟨ha, hb, hc, hZ, ht⟩, _, _⟩ := hsupp τ st hst
    have _ : Fact (Nat.Prime (P.G₀.order desc)) := ⟨P.G₀.prime_order desc⟩
    rw [show {x : GrandProdChallenges (ZMod (P.G₀.order desc)) ×
          (Fin 13 → ZMod (P.G₀.order desc)) |
          piopPred m desc τ (KZGSRS.setup P desc (tSrs m) τ) st x.1 x.2 = true} =
        {x | piopPred m desc τ (KZGSRS.setup P desc (tSrs m) τ) st ((Equiv.refl _) x).1 0 = true}
      from Set.ext fun ⟨_, _⟩ => Iff.rfl, PMF.toOuterMeasure_uniformOfFintype_fst (Equiv.refl _)
      (fun ch => piopPred m desc τ (KZGSRS.setup P desc (tSrs m) τ) st ch 0 = true)]
    by_cases hsat : PlonkSat (C m desc) (st.toPIOPStrategy.witness (ω m desc))
    · refine (MeasureTheory.measure_mono (t := ∅) fun ch hch => ?_).trans (by simp)
      simp only [Set.mem_ofPred_eq, piopPred, decide_eq_true_eq] at hch
      exact hch.2 hsat
    · refine (MeasureTheory.measure_mono (t := {ch : GrandProdChallenges (ZMod (P.G₀.order desc)) |
          plonkPIOPVerify (C m desc) (k m desc) (ω m desc) st.a st.b st.c
            (st.zStrat ch.β ch.γ) (st.tStrat ch.β ch.γ ch.α) ch = true})
        fun ch hch => ?_).trans ?_
      · simp only [Set.mem_ofPred_eq, piopPred, decide_eq_true_eq] at hch ⊢
        exact hch.1
      · simpa only [ZMod.card] using plonkPIOP_sound_le (C m desc) (k m desc) hω hinj st.a st.b
          st.c ha hb hc st.zStrat hZ st.tStrat ht hsat
  calc Game.succProbability (plonkKZGCheatGame P setup tSrs N C k ω prover m)
      ≤ Game.succProbability (plonkKZGEventGame P setup tSrs N piopPred prover m) +
          Game.succProbability (plonkKZGEventGame P setup tSrs N restPred prover m) := hsplit1
    _ ≤ ((7 * N m + 2 : ℕ) : ℝ≥0) * expectedInvOrder P setup m +
          (Game.succProbability (plonkKZGExtractGame P setup tSrs N C k ω prover m) +
            Game.succProbability (plonkKZGBatchCollGame P setup tSrs N C k ω prover m)) :=
        add_le_add hpiop hsplit2
    _ = _ := by ring

/-- **Concrete KZG-compiled PLONK escape-probability bound:** under `3 * N m ≤ tSrs m`,
`IsPrimitiveRoot`, injective coset tags, `WithinDegree`, `FaithfulCommitments`, and
`CommitBeforeBatch`, winning `plonkKZGEscapeGame` has probability at most
`(7 * N m + 3 : ℝ≥0) * expectedInvOrder P setup m`. -/
theorem succWithin_plonkKZGEscapeGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    {Resource : Type*} {Within : ℕ → Resource → PlonkKZGProver P tSrs N → Prop}
    (hvalid : ∀ m r prover, Within m r prover → 3 * N m ≤ tSrs m ∧
      ∀ desc ∈ (setup m).support, IsPrimitiveRoot (ω m desc) (N m) ∧
        Function.Injective (tag (n := N m) (k m desc) (ω m desc)) ∧
        ∀ τ, let srs := KZGSRS.setup P desc (tSrs m) τ
          ∀ st ∈ (prover.prove m desc srs).support,
            st.WithinDegree ∧ st.FaithfulCommitments srs ∧ st.CommitBeforeBatch) :
    Game.SuccWithin (plonkKZGEscapeGame P setup tSrs N C k ω) Within
      (fun m _ => ((7 * N m + 3 : ℕ) : ℝ≥0) * expectedInvOrder P setup m) := by
  intro m r prover hw
  obtain ⟨htSrs, hdesc⟩ := hvalid m r prover hw
  rw [Game.succProbability_le_iff_apply_true_le]
  refine plonkKZGEventGame_apply_le P setup tSrs N _ prover m (7 * N m + 3) true
    fun desc hmem τ st hst => ?_
  obtain ⟨hω, hinj, hsupp⟩ := hdesc desc hmem
  obtain ⟨⟨ha, hb, hc, hZ, ht⟩, hfc, hcb⟩ := hsupp τ st hst
  have _ : Fact (Nat.Prime (P.G₀.order desc)) := ⟨P.G₀.prime_order desc⟩
  by_cases hsat : PlonkSat (C m desc) (st.toPIOPStrategy.witness (ω m desc))
  · have hsub0 : {x : GrandProdChallenges (ZMod (P.G₀.order desc)) ×
        (Fin 13 → ZMod (P.G₀.order desc)) |
        @decide (plonkKZGVerify (N m) (KZGSRS.setup P desc (tSrs m) τ) (k m desc) (ω m desc)
              (plonkKZGPreprocess (KZGSRS.setup P desc (tSrs m) τ) (C m desc) (k m desc) (ω m desc))
              (st.pf x.1 x.2) x.1 x.2 = true ∧
            ¬ PlonkSat (C m desc) (st.toPIOPStrategy.witness (ω m desc)) ∧
            ¬ plonkKZGExtractOk τ (KZGSRS.setup P desc (tSrs m) τ) (C m desc) (k m desc) (ω m desc)
              st x.1 x.2) (Classical.propDecidable _) = true} ⊆ ∅ := fun x hx => by
      simp only [Set.mem_ofPred_eq, decide_eq_true_classical] at hx
      exact hx.2.1 hsat
    exact le_trans (MeasureTheory.measure_mono hsub0) (by simp)
  · refine (MeasureTheory.measure_mono (t := {x |
        plonkKZGEscape (tSrs := tSrs m) τ (C m desc) (k m desc) (ω m desc) st.a st.b st.c
          st.zStrat st.tStrat (fun ch => st.pf ch 0) (fun ch r' => (st.pf ch r').πζ)
          x}) fun x hx => ?_).trans ?_
    · rw [Set.mem_ofPred_eq, decide_eq_true_classical] at hx
      obtain ⟨hver, _, hne⟩ := hx
      have hpf : { st.pf x.1 0 with πζ := (st.pf x.1 x.2).πζ } = st.pf x.1 x.2 :=
        commitBeforeBatch_eq hcb x.1 x.2
      exact ⟨by simpa only [hpf] using hver,
        fun z w hext hrest => hne ⟨z, w, by simpa only [hpf] using hext, hrest⟩⟩
    · exact plonkKZG_escape_prob_le htSrs τ (C m desc) (k m desc) hω hinj st.a st.b st.c ha hb hc
        st.zStrat hZ st.tStrat ht (fun ch => st.pf ch 0) (fun ch r' => (st.pf ch r').πζ)
        (fun ch => (hfc ch 0).1) (fun ch => (hfc ch 0).2.1) (fun ch => (hfc ch 0).2.2.1)
        (fun ch => (hfc ch 0).2.2.2.1) (fun ch => (hfc ch 0).2.2.2.2) hsat

/-- Every cheat event either escapes `plonkKZGExtract` or triggers valid shifted-trapdoor
extraction. -/
theorem succProbability_plonkKZGCheatGame_le_escape_add_extract (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    (prover : PlonkKZGProver P tSrs N) (m : ℕ) :
    Game.succProbability (plonkKZGCheatGame P setup tSrs N C k ω prover m) ≤
      Game.succProbability (plonkKZGEscapeGame P setup tSrs N C k ω prover m) +
        Game.succProbability (plonkKZGExtractGame P setup tSrs N C k ω prover m) := by
  unfold plonkKZGCheatGame plonkKZGEscapeGame plonkKZGExtractGame
  refine plonkKZGEventGame_le_add P setup tSrs N _ _ _ prover m
    fun desc _ τ st _ ch r hcheat => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheat
  let := Classical.propDecidable
  by_cases hext : plonkKZGExtractOk τ (KZGSRS.setup P desc (tSrs m) τ)
      (C m desc) (k m desc) (ω m desc) st ch r
  · right; exact decide_eq_true hext
  · left; exact decide_eq_true ⟨hcheat.1, hcheat.2, hext⟩

/-- **Asymptotic recovery for `plonkKZGEscapeGame`:** when `N` is polynomially bounded and
`expectedInvOrder P setup` is negligible along an admissible schedule `Within`,
`plonkKZGEscapeGame` is `Game.Indistinguishable` from `PMF.pure false`. -/
theorem indistinguishable_plonkKZGEscapeGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    {Resource : Type*} {Within : ℕ → Resource → PlonkKZGProver P tSrs N → Prop}
    {Admissible : PlonkKZGProver P tSrs N → Prop} (PolyResource : (ℕ → Resource) → Prop)
    (hvalid : ∀ m r prover, Within m r prover → 3 * N m ≤ tSrs m ∧
      ∀ desc ∈ (setup m).support, IsPrimitiveRoot (ω m desc) (N m) ∧
        Function.Injective (tag (n := N m) (k m desc) (ω m desc)) ∧
        ∀ τ, let srs := KZGSRS.setup P desc (tSrs m) τ
          ∀ st ∈ (prover.prove m desc srs).support,
            st.WithinDegree ∧ st.FaithfulCommitments srs ∧ st.CommitBeforeBatch)
    (hsched : ∀ P', Admissible P' → ∃ r : ℕ → Resource, PolyResource r ∧ ∀ m, Within m (r m) P')
    (hN : PolynomiallyBounded N) (hinv : Negligible (expectedInvOrder P setup)) :
    Game.Indistinguishable (plonkKZGEscapeGame P setup tSrs N C k ω) (fun _ _ => PMF.pure false)
      Admissible := by
  refine (succWithin_plonkKZGEscapeGame P setup tSrs N C k ω hvalid).indistinguishable_pure_false
    PolyResource hsched fun _ _ => ?_
  have hpoly : PolynomiallyBounded (fun m => 7 * N m + 3) :=
    ((PolynomiallyBounded.const 7).mul hN).add (.const 3)
  simpa only [mul_comm] using hinv.mul_polynomiallyBounded hpoly

end KZGConcrete

section SharpnessAndNonVacuity

private theorem subgroupInterp_one {F : Type*} [Field F] {n : ℕ} (hn : n = 1) {ω : F}
    (hω : IsPrimitiveRoot ω n) (f : Fin n → F) :
    subgroupInterp n ω f = C (f ⟨0, hn.symm ▸ Nat.zero_lt_one⟩) := by
  have hdeg : (subgroupInterp n ω f).natDegree ≤ 0 := by
    have := natDegree_subgroupInterp_le ω f; omega
  have hev := eval_subgroupInterp hω f ⟨0, hn.symm ▸ Nat.zero_lt_one⟩
  rw [Polynomial.eq_C_of_natDegree_le_zero hdeg] at hev ⊢
  simpa using hev

private theorem permSigPoly_one {F : Type*} [Field F] {n : ℕ} (hn : n = 1) {ω : F}
    (hω : IsPrimitiveRoot ω n) (k : Fin 3 → F) (σ : Equiv.Perm (Fin 3 × Fin n)) (r : Fin 3) :
    permSigPoly k ω σ r = C (tag k ω (σ (r, ⟨0, hn.symm ▸ Nat.zero_lt_one⟩))) := by
  have hdeg : (permSigPoly k ω σ r).natDegree ≤ 0 := by
    have := natDegree_permSigPoly_le k ω σ r; omega
  have hev := eval_permSigPoly_subgroupNodes k hω σ r ⟨0, hn.symm ▸ Nat.zero_lt_one⟩
  rw [Polynomial.eq_C_of_natDegree_le_zero hdeg] at hev ⊢
  simpa using hev

private theorem eval_permSigPoly_one_id {F : Type*} [Field F] {n : ℕ} (hn : n = 1) {ω : F}
    (hω₁ : ω = 1) (k : Fin 3 → F) (r : Fin 3) :
    permSigPoly k ω (1 : Equiv.Perm (Fin 3 × Fin n)) r = C (k r) := by
  have hω : IsPrimitiveRoot ω n := by rw [hω₁, hn]; exact IsPrimitiveRoot.one
  rw [permSigPoly_one hn hω]
  simp [tag]

private theorem toOuterMeasure_uniformOfFintype_ne {α : Type*} [Fintype α] [Nonempty α]
    (a : α) :
    ((Fintype.card α - 1 : ℕ) : ℝ≥0∞) / Fintype.card α ≤
      (PMF.uniformOfFintype α).toOuterMeasure {x | x ≠ a} := by
  classical
  have hcomp := (PMF.uniformOfFintype α).toOuterMeasure_compl {x : α | x = a}
  have h1 : (PMF.uniformOfFintype α).toOuterMeasure {x : α | x = a} =
      (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [show {x : α | x = a} = {a} by ext x; simp, PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply]
  rw [show ({x : α | x = a})ᶜ = {x : α | x ≠ a} from rfl, h1] at hcomp
  have hne : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hcomp]
  have h1 : ((Fintype.card α - 1 : ℕ) : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ +
      (Fintype.card α : ℝ≥0∞)⁻¹ = 1 := by
    have hc : ((Fintype.card α - 1 : ℕ) : ℝ≥0∞) + 1 = Fintype.card α := by
      norm_cast
      exact Nat.sub_add_cancel Fintype.card_pos
    rw [← add_one_mul, hc, ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _)]
  rw [div_eq_mul_inv, ← h1, ENNReal.add_sub_cancel_right (ENNReal.inv_ne_top.mpr hne)]

private theorem toOuterMeasure_grandProd_ζ_ne_one_le {F : Type*} [Field F] [Fintype F]
    {S : Set (GrandProdChallenges F)} (hS : ∀ ch, ch.ζ ≠ 1 → ch ∈ S) :
    ((Fintype.card F - 1 : ℕ) : ℝ≥0∞) / Fintype.card F ≤
      (PMF.uniformOfFintype (GrandProdChallenges F)).toOuterMeasure S := by
  let e : GrandProdChallenges F ≃ F × (F × F × F) :=
    ⟨fun ch => (ch.ζ, (ch.β, ch.γ, ch.α)), fun ⟨ζ, (β, γ, α)⟩ => ⟨β, γ, α, ζ⟩,
      fun ⟨_, _, _, _⟩ => rfl, fun ⟨_, (_, _, _)⟩ => rfl⟩
  refine (toOuterMeasure_uniformOfFintype_ne (1 : F)).trans ?_
  rw [← Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_fst e (· ≠ 1)]
  exact MeasureTheory.measure_mono fun ch h => hS ch h

private def grandProdBatchSplitEquiv (F : Type*) :
    GrandProdChallenges F × (Fin 13 → F) ≃ F × ((F × F × F) × (Fin 13 → F)) :=
  ⟨fun (ch, r) => (ch.ζ, ((ch.β, ch.γ, ch.α), r)),
    fun (ζ, ((β, γ, α), r)) => (⟨β, γ, α, ζ⟩, r),
    fun (⟨_, _, _, _⟩, _) => rfl, fun (_, ((_, _, _), _)) => rfl⟩

private theorem toOuterMeasure_grandProdBatch_ζ_ne_two_le {q : ℕ} [Fact (Nat.Prime q)]
    (τ : ZMod q) :
    ((q - 2 : ℕ) : ℝ≥0∞) / q ≤
      (PMF.uniformOfFintype (GrandProdChallenges (ZMod q) × (Fin 13 → ZMod q))).toOuterMeasure
        {x | (grandProdBatchSplitEquiv (ZMod q) x).1 ≠ 1 ∧
          (grandProdBatchSplitEquiv (ZMod q) x).1 ≠ τ} := by
  rw [PMF.toOuterMeasure_uniformOfFintype_fst (grandProdBatchSplitEquiv _)
      (fun ζ => ζ ≠ 1 ∧ ζ ≠ τ), PMF.toOuterMeasure_uniformOfFintype, ← div_eq_mul_inv, ZMod.card]
  have hu : (Finset.univ : Finset (ZMod q)) ⊆
      (Finset.univ.filter fun ζ : ZMod q => ζ ∈ {ζ | ζ ≠ 1 ∧ ζ ≠ τ}) ∪ ({1, τ} : Finset _) :=
    fun ζ _ => by
      by_cases h1 : ζ = 1
      · exact Finset.mem_union_right _ (by simp [h1])
      · by_cases h2 : ζ = τ
        · exact Finset.mem_union_right _ (by simp [h2])
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
  have hle_u := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
  have hle2 : ({1, τ} : Finset (ZMod q)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hcardZ : q ≤ (Finset.univ : Finset (ZMod q)).card := by rw [Finset.card_univ, ZMod.card]
  have hcard : q - 2 ≤ (Finset.univ.filter fun ζ : ZMod q => ζ ∈ {ζ | ζ ≠ 1 ∧ ζ ≠ τ}).card :=
    Nat.sub_le_of_le_add ((hcardZ.trans hle_u).trans (Nat.add_le_add_left hle2 _))
  gcongr

private abbrev permPDiff {F : Type*} [Ring F] (k : Fin 3 → F) (ch : GrandProdChallenges F) : F :=
  (ch.β * (k 0 * ch.ζ) + ch.γ) * (ch.β * (k 1 * ch.ζ) + ch.γ) * (ch.β * (k 2 * ch.ζ) + ch.γ) -
    (ch.β * k 0 + ch.γ) * (ch.β * k 1 + ch.γ) * (ch.β * k 2 + ch.γ)

private theorem not_succWithin_of_apply_ge {Adversary Resource : Type*}
    {game : Adversary → ℕ → Game} {Within : ℕ → Resource → Adversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} {m₀ : ℕ} {r₀ : Resource} {P : Adversary} {a b : ℕ}
    (hb : b ≠ 0) (hw : Within m₀ r₀ P) (hε : ε m₀ r₀ < (a : ℝ≥0) / (b : ℝ≥0))
    (hge : ((a : ℝ≥0∞) / b) ≤ (game P m₀) true) :
    ¬ Game.SuccWithin game Within ε := by
  intro hsucc
  have hs := hsucc m₀ r₀ P hw
  rw [Game.succProbability_le_iff_apply_true_le] at hs
  have hle := hge.trans hs
  have hb' : (b : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hb
  ennreal_to_nnreal at hle
  exact not_lt_of_ge hle hε

private theorem not_succWithin_plonkPIOP_of_pure_zeta_ne_one {Resource : Type*} (q : ℕ → ℕ)
    [∀ m, Fact (Nat.Prime (q m))] {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (C : ∀ m, PlonkCircuit (ZMod (q m)) (N m)) (k : ∀ m, Fin 3 → ZMod (q m))
    (ω : ∀ m, ZMod (q m)) (Within : ℕ → Resource → PlonkPIOPProver (fun m => ZMod (q m)) N → Prop)
    (ε : ℕ → Resource → ℝ≥0) {m₀ : ℕ} {r₀ : Resource}
    {P : PlonkPIOPProver (fun m => ZMod (q m)) N} {st : PlonkPIOPStrategy (ZMod (q m₀)) (N m₀)}
    (hw : Within m₀ r₀ P) (hε : ε m₀ r₀ < ((q m₀ - 1 : ℕ) : ℝ≥0) / (q m₀ : ℝ≥0))
    (hP : P.prove m₀ = PMF.pure st)
    (hwin : ∀ ch : GrandProdChallenges (ZMod (q m₀)), ch.ζ ≠ 1 →
      plonkPIOPVerify (C m₀) (k m₀) (ω m₀) st.a st.b st.c (st.zStrat ch.β ch.γ)
        (st.tStrat ch.β ch.γ ch.α) ch = true ∧ ¬ PlonkSat (C m₀) (st.witness (ω m₀))) :
    ¬ Game.SuccWithin (plonkPIOPSoundnessGame C k ω) Within ε := by
  refine not_succWithin_of_apply_ge (Fact.out : Nat.Prime (q m₀)).ne_zero hw hε ?_
  rw [plonkPIOPSoundnessGame, hP, PMF.pure_bind, PMF.map_decide_apply_true]
  exact le_trans (by simp [ZMod.card]) (toOuterMeasure_grandProd_ζ_ne_one_le hwin)

private theorem plonkKZGEventGame_pure_desc_ge (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ)
    (pred : ∀ (m : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc) → KZGSRS P desc (tSrs m) →
      PlonkKZGStrategy P desc (N m) → GrandProdChallenges (ZMod (P.G₀.order desc)) →
      (Fin 13 → ZMod (P.G₀.order desc)) → Bool)
    (prover : PlonkKZGProver P tSrs N) (m₀ : ℕ) (desc₀ : P.G₀.Desc)
    (hsetup : setup m₀ = PMF.pure desc₀)
    (strat : KZGSRS P desc₀ (tSrs m₀) → PlonkKZGStrategy P desc₀ (N m₀))
    (hP : ∀ τ : ZMod (P.G₀.order desc₀),
      let srs := KZGSRS.setup P desc₀ (tSrs m₀) τ
      prover.prove m₀ desc₀ srs = PMF.pure (strat srs))
    {T_good : Set (ZMod (P.G₀.order desc₀))} {p_ch : ℝ≥0∞}
    (hch : ∀ τ ∈ T_good,
      let srs := KZGSRS.setup P desc₀ (tSrs m₀) τ
      p_ch ≤ (PMF.uniformOfFintype (GrandProdChallenges (ZMod (P.G₀.order desc₀)) ×
          (Fin 13 → ZMod (P.G₀.order desc₀)))).toOuterMeasure
        {x | pred m₀ desc₀ τ srs (strat srs) x.1 x.2 = true}) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc₀))).toOuterMeasure T_good * p_ch ≤
      (plonkKZGEventGame P setup tSrs N pred prover m₀) true := by
  have _ : Fact (Nat.Prime (P.G₀.order desc₀)) := ⟨P.G₀.prime_order desc₀⟩
  rw [plonkKZGEventGame, hsetup, PMF.pure_bind, PMF.toOuterMeasure_apply,
    ← ENNReal.tsum_mul_right, PMF.bind_apply]
  refine tsum_le_tsum fun τ => ?_
  dsimp only at hP ⊢
  rw [hP τ, PMF.pure_bind]
  by_cases hτ : τ ∈ T_good
  · simp only [Set.indicator_of_mem hτ]
    gcongr
    have hpair : ((PMF.uniformOfFintype (GrandProdChallenges (ZMod (P.G₀.order desc₀)))).bind
        fun ch => (PMF.uniformOfFintype (Fin 13 → ZMod (P.G₀.order desc₀))).map fun r =>
          pred m₀ desc₀ τ (KZGSRS.setup P desc₀ (tSrs m₀) τ)
            (strat (KZGSRS.setup P desc₀ (tSrs m₀) τ)) ch r) true =
        (PMF.uniformOfFintype (GrandProdChallenges (ZMod (P.G₀.order desc₀)) ×
            (Fin 13 → ZMod (P.G₀.order desc₀)))).toOuterMeasure
          {x | pred m₀ desc₀ τ (KZGSRS.setup P desc₀ (tSrs m₀) τ)
            (strat (KZGSRS.setup P desc₀ (tSrs m₀) τ)) x.1 x.2 = true} := by
      rw [← Cslib.Probability.PMF.map_apply_eq_toOuterMeasure]
      symm
      rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
      simp [PMF.map_comp, Function.comp_def]
    exact hpair.symm ▸ hch τ hτ
  · simp [hτ]

/-- **Tag-injectivity sharpness (`hinj`):** when `k m₀ = 0` and `ω m₀ = 1` on `N m₀ = 1`, tag
injectivity fails and the degree-`0` cheating strategy `(C 1, 0, 0, C 1, 0)` violates `PlonkCopySat`
for `σ = Equiv.swap (0, 0) (1, 0)` while achieving soundness probability `1`. -/
theorem not_succWithin_plonkPIOPSoundnessGame_of_not_injective {F : ℕ → Type} {Resource : Type*}
    [∀ m, Field (F m)] [∀ m, DecidableEq (F m)] [∀ m, Fintype (F m)]
    {N : ℕ → ℕ} [∀ m, NeZero (N m)] (C : ∀ m, PlonkCircuit (F m) (N m))
    (k : ∀ m, Fin 3 → F m) (ω : ∀ m, F m) (Within : ℕ → Resource → PlonkPIOPProver F N → Prop)
    (ε : ℕ → Resource → ℝ≥0) {m₀ : ℕ} {r₀ : Resource} (P : PlonkPIOPProver F N)
    (hN₀ : N m₀ = 1) (hk₀ : k m₀ = 0) (hω₀ : ω m₀ = 1)
    (hC₀ : C m₀ = ⟨0, 0, 0, 0, 0, Equiv.swap (0, (0 : Fin (N m₀))) (1, 0)⟩)
    (hP : P.prove m₀ =
      PMF.pure ⟨Polynomial.C 1, 0, 0, fun _ _ => Polynomial.C 1, fun _ _ _ => 0⟩)
    (hw : Within m₀ r₀ P) (hε : ε m₀ r₀ < 1) :
    ¬ Game.SuccWithin (plonkPIOPSoundnessGame C k ω) Within ε := by
  intro hsucc
  have h1 : Game.succProbability (plonkPIOPSoundnessGame C k ω P m₀) = 1 := by
    rw [Game.succProbability_eq_one_iff, plonkPIOPSoundnessGame, hP, PMF.pure_bind]
    have hω1 : IsPrimitiveRoot (ω m₀) (N m₀) := by rw [hω₀, hN₀]; exact IsPrimitiveRoot.one
    have hpred : ∀ ch : GrandProdChallenges (F m₀),
        decide (plonkPIOPVerify (C m₀) (k m₀) (ω m₀) (Polynomial.C 1) 0 0 (Polynomial.C 1) 0 ch =
          true ∧ ¬ PlonkSat (C m₀) (PlonkPIOPStrategy.witness (ω m₀)
            ⟨Polynomial.C 1, 0, 0, fun _ _ => Polynomial.C 1, fun _ _ _ => 0⟩)) = true := by
      intro ch
      refine decide_eq_true ⟨?_, fun ⟨_, hcopy⟩ => ?_⟩
      · have hperm : ∀ r' : Fin 3, permSigPoly (k m₀) (ω m₀) (C m₀).σ r' = 0 := fun r' => by
          rw [permSigPoly_one hN₀ hω1]
          simp [hk₀, tag]
        rw [plonkPIOPVerify_eq_true_iff, eval_plonkAggPoly]
        simp only [hperm, eval_zero, mul_zero, zero_add, add_zero]
        simp [hC₀, hk₀, subgroupInterp_one hN₀ hω1, hN₀]
      · have h01 := hcopy (1, 0)
        simp [hC₀, PlonkPIOPStrategy.witness, wireVal] at h01
    rw [show (fun ch : GrandProdChallenges (F m₀) =>
        decide (plonkPIOPVerify (C m₀) (k m₀) (ω m₀)
          (⟨Polynomial.C 1, 0, 0, fun _ _ => Polynomial.C 1, fun _ _ _ => 0⟩ :
            PlonkPIOPStrategy (F m₀) (N m₀)).a _ _ _ _ ch = true ∧ _)) =
        Function.const _ true from funext hpred, PMF.map_const]
  exact not_le_of_gt hε (h1 ▸ hsucc m₀ r₀ P hw)

/-- **Witness-degree sharpness (`ha`):** dropping `a.natDegree ≤ n - 1` over `ZMod (q m₀)` allows
`a = 1 - (X - 1)^(q m₀ - 1)` on `N m₀ = 1` with `qL = 1`, vanishing at every `ζ ≠ 1` yet failing
`PlonkGateSat` at `ζ = 1`, winning `plonkPIOPSoundnessGame` with probability `(q m₀ - 1) / q m₀`. -/
theorem not_succWithin_plonkPIOPSoundnessGame_of_degreeExceeded {Resource : Type*} (q : ℕ → ℕ)
    [∀ m, Fact (Nat.Prime (q m))] {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (C : ∀ m, PlonkCircuit (ZMod (q m)) (N m)) (k : ∀ m, Fin 3 → ZMod (q m))
    (ω : ∀ m, ZMod (q m)) (Within : ℕ → Resource → PlonkPIOPProver (fun m => ZMod (q m)) N → Prop)
    (ε : ℕ → Resource → ℝ≥0) {m₀ : ℕ} {r₀ : Resource}
    (P : PlonkPIOPProver (fun m => ZMod (q m)) N) (hN₀ : N m₀ = 1) (hk₀ : k m₀ = 0)
    (hω₀ : ω m₀ = 1) (hC₀ : C m₀ = ⟨fun _ => 1, 0, 0, 0, 0, 1⟩)
    (hP : P.prove m₀ = PMF.pure
      ⟨1 - (X - 1) ^ (q m₀ - 1), 0, 0, fun _ _ => Polynomial.C 1, fun _ _ _ => 0⟩)
    (hw : Within m₀ r₀ P) (hε : ε m₀ r₀ < ((q m₀ - 1 : ℕ) : ℝ≥0) / (q m₀ : ℝ≥0)) :
    ¬ Game.SuccWithin (plonkPIOPSoundnessGame C k ω) Within ε := by
  refine not_succWithin_plonkPIOP_of_pure_zeta_ne_one q C k ω Within ε hw hε hP fun ch hζ => ?_
  have hω1 : IsPrimitiveRoot (ω m₀) (N m₀) := by rw [hω₀, hN₀]; exact IsPrimitiveRoot.one
  have hsub1 : ch.ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ
  have haζ : (1 - (X - 1 : (ZMod (q m₀))[X]) ^ (q m₀ - 1)).eval ch.ζ = 0 := by
    simp [ZMod.pow_card_sub_one_eq_one hsub1]
  refine ⟨?_, fun ⟨hgate, _⟩ => ?_⟩
  · rw [plonkPIOPVerify_eq_true_iff, eval_plonkAggPoly, hC₀]
    simp [subgroupInterp_one hN₀ hω1, eval_permSigPoly_one_id hN₀ hω₀, hk₀, haζ]
  · have h0 := hgate ⟨0, hN₀.symm ▸ Nat.zero_lt_one⟩
    have hne : q m₀ - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : Nat.Prime (q m₀)).one_lt
    simp [hC₀, PlonkPIOPStrategy.witness, subgroupNodes, hω₀, hne] at h0

/-- **Quotient-degree sharpness (`ht`):** dropping `tStrat.natDegree ≤ 3 * n` over `ZMod (q m₀)`
with `qC = 1` on `N m₀ = 1` allows `tStrat = (X - 1)^(q m₀ - 2)`, winning `plonkPIOPSoundnessGame`
with probability `(q m₀ - 1) / q m₀`. -/
theorem not_succWithin_plonkPIOPSoundnessGame_of_quotDegreeExceeded {Resource : Type*} (q : ℕ → ℕ)
    [∀ m, Fact (Nat.Prime (q m))] {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (C : ∀ m, PlonkCircuit (ZMod (q m)) (N m)) (k : ∀ m, Fin 3 → ZMod (q m))
    (ω : ∀ m, ZMod (q m)) (Within : ℕ → Resource → PlonkPIOPProver (fun m => ZMod (q m)) N → Prop)
    (ε : ℕ → Resource → ℝ≥0) {m₀ : ℕ} {r₀ : Resource}
    (P : PlonkPIOPProver (fun m => ZMod (q m)) N) (hN₀ : N m₀ = 1) (hk₀ : k m₀ = 0)
    (hω₀ : ω m₀ = 1) (hC₀ : C m₀ = ⟨0, 0, 0, 0, fun _ => 1, 1⟩)
    (hP : P.prove m₀ = PMF.pure
      ⟨0, 0, 0, fun _ _ => Polynomial.C 1, fun _ _ _ => (X - 1) ^ (q m₀ - 2)⟩)
    (hw : Within m₀ r₀ P) (hε : ε m₀ r₀ < ((q m₀ - 1 : ℕ) : ℝ≥0) / (q m₀ : ℝ≥0)) :
    ¬ Game.SuccWithin (plonkPIOPSoundnessGame C k ω) Within ε := by
  refine not_succWithin_plonkPIOP_of_pure_zeta_ne_one q C k ω Within ε hw hε hP fun ch hζ => ?_
  have hω1 : IsPrimitiveRoot (ω m₀) (N m₀) := by rw [hω₀, hN₀]; exact IsPrimitiveRoot.one
  have hsub1 : ch.ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ
  have h2 : 2 ≤ q m₀ := (Fact.out : Nat.Prime (q m₀)).two_le
  refine ⟨?_, fun ⟨hgate, _⟩ => ?_⟩
  · rw [plonkPIOPVerify_eq_true_iff, eval_plonkAggPoly, hC₀]
    simp only [eval_zero, mul_zero, zero_add, add_zero, eval_C, eval_sub, sub_self, eval_one,
      Pi.zero_apply, one_mul, subgroupInterp_one hN₀ hω1, eval_permSigPoly_one_id hN₀ hω₀, hk₀, hN₀,
      pow_one, eval_pow, eval_X]
    rw [← pow_succ, show q m₀ - 2 + 1 = q m₀ - 1 by omega, ZMod.pow_card_sub_one_eq_one hsub1]
    ring
  · have h0 := hgate ⟨0, hN₀.symm ▸ Nat.zero_lt_one⟩
    simp [hC₀, PlonkPIOPStrategy.witness] at h0

/-- **Grand-product degree sharpness (`hZ` on `toOuterMeasure_plonkQuot_eval_eq_le`):** dropping
`Z.natDegree ≤ n - 1` allows `Z = 2 - (X - 1)^(q - 1)` on `n = 1` with `C = 0, a = b = c = 0,
t = 0, α = 1`, violating `(X - 1) ∣ plonkAggPoly` while passing `plonkPIOPVerify` at every `ζ ≠ 1`
(probability `(q - 1) / q > 4 / q` whenever `q > 5`). -/
theorem toOuterMeasure_plonkQuot_Z_degree_sharp (q : ℕ) [Fact (Nat.Prime q)] :
    let circ : PlonkCircuit (ZMod q) 1 := ⟨0, 0, 0, 0, 0, 1⟩
    let Z : (ZMod q)[X] := 2 - (X - 1) ^ (q - 1)
    ¬ ((X ^ 1 - 1) ∣ plonkAggPoly circ 0 1 0 0 0 Z 0 0 1) ∧
      ((q - 1 : ℕ) : ℝ≥0∞) / q ≤ (PMF.uniformOfFintype (ZMod q)).toOuterMeasure
        {ζ : ZMod q | plonkPIOPVerify circ 0 1 0 0 0 Z 0 ⟨0, 0, 1, ζ⟩ = true} := by
  intro circ Z
  have hω1 : IsPrimitiveRoot (1 : ZMod q) 1 := IsPrimitiveRoot.one
  have hne : q - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : Nat.Prime q).one_lt
  have hperm : ∀ r' : Fin 3,
      permSigPoly (0 : Fin 3 → ZMod q) 1 (1 : Equiv.Perm (Fin 3 × Fin 1)) r' = 0 := fun r' => by
    rw [eval_permSigPoly_one_id rfl rfl]; simp
  refine ⟨fun ⟨Q, hQ⟩ => ?_, ?_⟩
  · have h0 : (plonkAggPoly circ 0 1 0 0 0 Z 0 0 1).eval 1 = 0 := by
      simpa using congrArg (eval (1 : ZMod q)) hQ
    rw [eval_plonkAggPoly] at h0
    have hL0 : (lagrangeZero (n := 1) (1 : ZMod q)).eval 1 = 1 := by
      simpa [subgroupNodes] using eval_lagrangeZero_zero (n := 1) hω1
    have hZ1 : Z.eval 1 = 2 := by simp [Z, hne]
    simp only [circ, hZ1, subgroupInterp_one rfl hω1, hperm, hL0, eval_zero, eval_C,
      Pi.zero_apply, add_zero, zero_add, mul_zero, mul_one, one_mul, sub_self] at h0
    have h10 : (1 : ZMod q) = 0 := by linear_combination h0
    exact one_ne_zero h10
  · refine le_trans (by simp [ZMod.card])
      ((toOuterMeasure_uniformOfFintype_ne (1 : ZMod q)).trans
        (MeasureTheory.measure_mono fun ζ hζ => ?_))
    have hZζ : Z.eval ζ = 1 := by
      simp only [Z, eval_sub, eval_ofNat, eval_pow, eval_X, eval_one,
        ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hζ)]
      ring
    rw [Set.mem_ofPred_eq, plonkPIOPVerify_eq_true_iff, eval_plonkAggPoly]
    simp [circ, subgroupInterp_one rfl hω1, hperm, hZζ]

/-- **Short-SRS (`htSrs` dropped) KZG cheating strategy (`tSrs = 2 < 3 * 1`):** extracts `τ` from
`srs.g0Pow 1`, commits honestly to `tStrat = X^3` (which truncates to `0` under a degree-`2` SRS),
and sets `evalT = (1 + α * ((β * k 0 * ζ + γ) * (β * k 1 * ζ + γ) * (β * k 2 * ζ + γ) -
(β * k 0 + γ) * (β * k 1 + γ) * (β * k 2 + γ))) * (ζ - 1)⁻¹` while forging `πζ` against the
truncated commitment. -/
@[expose] noncomputable def plonkKZGSrsShortStrategy {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {n tSrs : ℕ} (ht : 1 ≤ tSrs) (srs : KZGSRS P desc tSrs)
    (k : Fin 3 → ZMod (P.G₀.order desc)) : PlonkKZGStrategy P desc n where
  a := 0
  b := 0
  c := 0
  zStrat _ _ := C 1
  tStrat _ _ _ := X ^ 3
  pf ch r :=
    let τ := Classical.choose (P.G₀.smul_generator_surjective desc (srs.g0Pow ⟨1, by omega⟩))
    let pDiff :=
      (ch.β * (k 0 * ch.ζ) + ch.γ) * (ch.β * (k 1 * ch.ζ) + ch.γ) *
          (ch.β * (k 2 * ch.ζ) + ch.γ) -
        (ch.β * k 0 + ch.γ) * (ch.β * k 1 + ch.γ) * (ch.β * k 2 + ch.γ)
    let evalT := if ch.ζ = 1 then 0 else (1 + ch.α * pDiff) * (ch.ζ - 1)⁻¹
    { comA := 0
      comB := 0
      comC := 0
      comZ := P.G₀.generator desc
      comT := 0
      evalA := 0
      evalB := 0
      evalC := 0
      evalZ := 1
      evalT := evalT
      evalQL := 0
      evalQR := 0
      evalQM := 0
      evalQO := 0
      evalQC := 1
      evalSσ := k
      evalZω := 1
      πζ := if ch.ζ = 1 ∨ τ = ch.ζ then 0 else
        (-(r 4 * evalT * (τ - ch.ζ)⁻¹)) • P.G₀.generator desc
      πZω := 0 }

private theorem choose_srs_tau_eq {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}
    (hd : 1 ≤ d) (τ : ZMod (P.G₀.order desc)) :
    Classical.choose (P.G₀.smul_generator_surjective desc
      ((KZGSRS.setup P desc d τ).g0Pow ⟨1, by omega⟩)) = τ :=
  P.G₀.smul_generator_injective desc <|
    (Classical.choose_spec (P.G₀.smul_generator_surjective desc
      ((KZGSRS.setup P desc d τ).g0Pow ⟨1, by omega⟩))).trans (by simp [KZGSRS.setup])

/-- `plonkKZGSrsShortStrategy` satisfies `WithinDegree`, `FaithfulCommitments`, and
`CommitBeforeBatch` whenever `1 ≤ n`, `1 ≤ tSrs`, and `tSrs ≤ 2`. -/
theorem plonkKZGSrsShortStrategy_valid {P : PairingGroupFamily} {desc : P.G₀.Desc} {n tSrs : ℕ}
    (hn : 1 ≤ n) (ht1 : 1 ≤ tSrs) (ht2 : tSrs ≤ 2) (τ : ZMod (P.G₀.order desc))
    (k : Fin 3 → ZMod (P.G₀.order desc)) :
    let srs := KZGSRS.setup P desc tSrs τ
    let st : PlonkKZGStrategy P desc n := plonkKZGSrsShortStrategy ht1 srs k
    st.WithinDegree ∧ st.FaithfulCommitments srs ∧ st.CommitBeforeBatch := by
  intro srs st
  have hX3 : kzgCommit srs ((X : (ZMod (P.G₀.order desc))[X]) ^ 3) = 0 := by
    simp only [kzgCommit]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : i.val ≠ 3 := by omega
    simp [coeff_X_pow, hi]
  rw [PlonkKZGStrategy.WithinDegree, PlonkPIOPStrategy.WithinDegree,
    PlonkKZGStrategy.FaithfulCommitments, PlonkKZGStrategy.CommitBeforeBatch]
  refine ⟨⟨by simp [st, plonkKZGSrsShortStrategy, PlonkKZGStrategy.toPIOPStrategy],
      by simp [st, plonkKZGSrsShortStrategy, PlonkKZGStrategy.toPIOPStrategy],
      by simp [st, plonkKZGSrsShortStrategy, PlonkKZGStrategy.toPIOPStrategy],
      fun _ _ => by simp [st, plonkKZGSrsShortStrategy, PlonkKZGStrategy.toPIOPStrategy],
      fun _ _ _ => by
        dsimp [st, plonkKZGSrsShortStrategy, PlonkKZGStrategy.toPIOPStrategy]
        exact (natDegree_X_pow_le 3).trans (by omega)⟩,
    fun _ _ => ⟨by simp [st, plonkKZGSrsShortStrategy, kzgCommit_zero],
      by simp [st, plonkKZGSrsShortStrategy, kzgCommit_zero],
      by simp [st, plonkKZGSrsShortStrategy, kzgCommit_zero],
      by simpa [st, plonkKZGSrsShortStrategy, srs, KZGSRS.setup] using
        (kzgCommit_C srs (1 : ZMod (P.G₀.order desc))).symm,
      by simp [st, plonkKZGSrsShortStrategy, hX3]⟩,
    fun _ _ => rfl⟩

private theorem plonkKZGSrsShort_verify {P : PairingGroupFamily} {desc : P.G₀.Desc} {n tSrs : ℕ}
    (hn : n = 1) (ht1 : 1 ≤ tSrs) (τ : ZMod (P.G₀.order desc))
    (k : Fin 3 → ZMod (P.G₀.order desc))
    {ch : GrandProdChallenges (ZMod (P.G₀.order desc))} (hζ1 : ch.ζ ≠ 1) (hζτ : ch.ζ ≠ τ)
    (r : Fin 13 → ZMod (P.G₀.order desc)) :
    let _ : NeZero n := ⟨by omega⟩
    let srs := KZGSRS.setup P desc tSrs τ
    let circ : PlonkCircuit (ZMod (P.G₀.order desc)) n := ⟨0, 0, 0, 0, fun _ => 1, 1⟩
    plonkKZGVerify n srs k 1 (plonkKZGPreprocess srs circ k 1)
      ((plonkKZGSrsShortStrategy (n := n) ht1 srs k).pf ch r) ch r = true := by
  intro _ srs circ
  have _ : Fact (Nat.Prime (P.G₀.order desc)) := ⟨P.G₀.prime_order desc⟩
  have hτeq := choose_srs_tau_eq (P := P) (desc := desc) ht1 τ
  have hω1 : IsPrimitiveRoot (1 : ZMod (P.G₀.order desc)) n := by rw [hn]; exact IsPrimitiveRoot.one
  let eT := (1 + ch.α * permPDiff k ch) * (ch.ζ - 1)⁻¹
  rw [plonkKZGVerify_eq_true_iff]
  refine ⟨?_, ?_, by simp [kzgVerifySingle_eq_true_iff, plonkKZGSrsShortStrategy]⟩
  · simp only [plonkKZGEvalCheck, plonkKZGSrsShortStrategy, hn, pow_one, hζ1, ↓reduceIte,
      mul_zero, zero_add, add_zero, sub_self, sq, one_mul, decide_eq_true_eq]
    rw [mul_assoc _ (ch.ζ - 1)⁻¹ (ch.ζ - 1), inv_mul_cancel₀ (sub_ne_zero.mpr hζ1), mul_one]
  · have hc1 : kzgCommit srs (1 : Polynomial (ZMod (P.G₀.order desc))) = P.G₀.generator desc := by
      simpa [srs, KZGSRS.setup] using kzgCommit_C srs (1 : ZMod (P.G₀.order desc))
    have hk1 : ∀ j : Fin 3, kzgCommit srs (C (k j)) = k j • P.G₀.generator desc := fun j => by
      simpa [srs, KZGSRS.setup] using kzgCommit_C srs (k j)
    have hdiff : (∑ i : Fin 13, r i • plonkKZGComms (plonkKZGPreprocess srs circ k 1)
          ((plonkKZGSrsShortStrategy (n := n) ht1 srs k).pf ch r) i) -
        (∑ i : Fin 13, r i *
          plonkKZGEvals ((plonkKZGSrsShortStrategy (n := n) ht1 srs k).pf ch r) i) •
          P.G₀.generator desc =
        (-(r 4 * eT)) • P.G₀.generator desc := by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      simp_rw [← smul_smul, ← smul_sub]
      rw [Finset.sum_eq_single 4]
      · simp [plonkKZGComms, plonkKZGSrsShortStrategy, plonkKZGEvals, hζ1, eT, permPDiff,
          smul_neg, smul_smul, neg_smul]
      · intro i _ hi
        fin_cases i <;> first
          | exact absurd rfl hi
          | simp [plonkKZGComms, plonkKZGPreprocess, plonkKZGSrsShortStrategy, plonkKZGEvals,
              circ, subgroupInterp_one hn hω1, eval_permSigPoly_one_id hn rfl, kzgCommit_zero,
              hc1, hk1]
      · simp
    have hs1 : srs.g1Tau - ch.ζ • P.G₁.generator desc = (τ - ch.ζ) • P.G₁.generator desc := by
      simp [srs, KZGSRS.setup, sub_smul]
    rw [kzgVerifySingle_eq_true_iff, hdiff]
    simp only [plonkKZGSrsShortStrategy, hτeq, hζ1, hζτ.symm, or_self, ↓reduceIte]
    conv_lhs =>
      rw [← one_smul (ZMod (P.G₀.order desc)) (P.G₁.generator desc),
        P.pair_smul_generator_smul_generator, mul_one]
    conv_rhs => rw [hs1, P.pair_smul_generator_smul_generator]
    rw [neg_mul, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hζτ.symm), mul_one]

private theorem plonkKZGSrsShort_no_extract {P : PairingGroupFamily} {desc : P.G₀.Desc} {n tSrs : ℕ}
    (hn : n = 1) (ht1 : 1 ≤ tSrs) (ht2 : tSrs = 2) (τ : ZMod (P.G₀.order desc)) (hτ0 : τ ≠ 0)
    (k : Fin 3 → ZMod (P.G₀.order desc))
    {ch : GrandProdChallenges (ZMod (P.G₀.order desc))} (hζ1 : ch.ζ ≠ 1) (hζτ : ch.ζ ≠ τ)
    (r : Fin 13 → ZMod (P.G₀.order desc)) :
    let srs := KZGSRS.setup P desc tSrs τ
    let circ : PlonkCircuit (ZMod (P.G₀.order desc)) n := ⟨0, 0, 0, 0, fun _ => 1, 1⟩
    let st : PlonkKZGStrategy P desc n := plonkKZGSrsShortStrategy ht1 srs k
    ¬ plonkKZGExtractOk τ srs circ k 1 st ch r := by
  intro srs circ st ⟨z, w, hext, _, hw, _⟩
  have _ : Fact (Nat.Prime (P.G₀.order desc)) := ⟨P.G₀.prime_order desc⟩
  have hτeq := choose_srs_tau_eq (P := P) (desc := desc) ht1 τ
  have hZ : (st.pf ch r).evalZω = (st.zStrat ch.β ch.γ).eval (1 * ch.ζ) := by
    simp [st, plonkKZGSrsShortStrategy]
  simp only [plonkKZGExtract, hZ, ne_eq, not_true_eq_false, ↓reduceIte] at hext
  split_ifs at hext with hne
  simp only [Option.some.injEq, Prod.mk.injEq] at hext; rcases hext with ⟨rfl, rfl⟩
  let polys := plonkKZGPolys circ k 1 st.a st.b st.c
    (st.zStrat ch.β ch.γ) (st.tStrat ch.β ch.γ ch.α)
  let comb := ∑ i : Fin 13, r i • polys i
  let claimed := ∑ i : Fin 13, r i * plonkKZGEvals (st.pf ch r) i
  let eT := (1 + ch.α * permPDiff k ch) * (ch.ζ - 1)⁻¹
  have hω1 : IsPrimitiveRoot (1 : ZMod (P.G₀.order desc)) n := by rw [hn]; exact IsPrimitiveRoot.one
  have hpoly : ∀ i : Fin 13, i ≠ 4 → polys i = Polynomial.C (plonkKZGEvals (st.pf ch r) i) := by
    intro i hi
    fin_cases i <;> first
      | exact absurd rfl hi
      | simp [polys, plonkKZGPolys, plonkKZGEvals, st, plonkKZGSrsShortStrategy, circ,
          subgroupInterp_one hn hω1, eval_permSigPoly_one_id hn rfl]
  have hqdeg : (kzgQuotient ((X : (ZMod (P.G₀.order desc))[X]) ^ 3) ch.ζ).natDegree ≤ tSrs := by
    by_cases h0 : kzgQuotient ((X : (ZMod (P.G₀.order desc))[X]) ^ 3) ch.ζ = 0
    · simp [h0]
    · have hm := natDegree_mul h0 (Polynomial.X_sub_C_ne_zero ch.ζ)
      rw [kzgQuotient_mul_X_sub_C, natDegree_X_sub_C] at hm
      have hs : ((X : (ZMod (P.G₀.order desc))[X]) ^ 3 -
          Polynomial.C (((X : (ZMod (P.G₀.order desc))[X]) ^ 3).eval ch.ζ)).natDegree ≤ 3 :=
        (natDegree_sub_le _ _).trans (by simp)
      omega
  have hopen : (kzgOpenSingle srs comb ch.ζ).proof =
      ((r 4 * (kzgQuotient ((X : (ZMod (P.G₀.order desc))[X]) ^ 3) ch.ζ).eval τ)) •
        P.G₀.generator desc := by
    rw [kzgOpenSingle_sum_smul_proof, Finset.sum_eq_single 4]
    · simpa [kzgOpenSingle, polys, plonkKZGPolys, st, plonkKZGSrsShortStrategy, smul_smul] using
        congrArg (r 4 • ·) (kzgCommit_setup (P := P) (desc := desc) (d := tSrs) (τ := τ) hqdeg)
    · intro i _ hi
      rw [hpoly i hi]
      simp [kzgOpenSingle, kzgQuotient, kzgCommit_zero]
    · simp
  have hev_comb : comb.eval ch.ζ = ∑ i : Fin 13, r i * (polys i).eval ch.ζ := by
    change evalRingHom ch.ζ (∑ i : Fin 13, r i • polys i) = _
    simp [map_sum, smul_eq_C_mul]
  have hdiff : claimed - comb.eval ch.ζ = r 4 * (eT - ch.ζ ^ 3) := by
    rw [hev_comb, ← Finset.sum_sub_distrib, Finset.sum_eq_single 4]
    · simp [polys, plonkKZGPolys, plonkKZGEvals, st, plonkKZGSrsShortStrategy, hζ1, mul_sub,
        eT, permPDiff]
    · intro i _ hi
      simp [hpoly i hi]
    · simp
  have hne_d : claimed - comb.eval ch.ζ ≠ 0 := sub_ne_zero.mpr (by simpa [claimed, comb] using hne)
  have hτζ : τ - ch.ζ ≠ 0 := sub_ne_zero.mpr hζτ.symm
  have hs_lhs : ((claimed - comb.eval ch.ζ) * (τ - ch.ζ)) • kzgExtractTrapdoor claimed
      (st.pf ch r).πζ (comb.eval ch.ζ) (kzgOpenSingle srs comb ch.ζ).proof =
      (r 4 * (τ ^ 3 - ch.ζ ^ 3 + eT)) • P.G₀.generator desc := by
    have hinv : (claimed - comb.eval ch.ζ) * (comb.eval ch.ζ - claimed)⁻¹ = -1 := by
      rw [← neg_sub claimed (comb.eval ch.ζ), inv_neg, mul_neg, mul_inv_cancel₀ hne_d]
    have hpi : (st.pf ch r).πζ = (-(r 4 * eT * (τ - ch.ζ)⁻¹)) • P.G₀.generator desc := by
      simp only [st, plonkKZGSrsShortStrategy, hτeq, hζ1, hζτ.symm, or_self, ↓reduceIte]
      rfl
    rw [kzgExtractTrapdoor, mul_comm _ (τ - ch.ζ), mul_smul]
    conv_lhs =>
      arg 2
      rw [smul_smul, hinv, neg_one_smul, neg_sub]
    rw [hopen, hpi, neg_smul, sub_neg_eq_add, smul_add, smul_smul, smul_smul, ← add_smul]
    have hm1 : (τ - ch.ζ) * (r 4 * (kzgQuotient (X ^ 3) ch.ζ).eval τ) =
        r 4 * (τ ^ 3 - ch.ζ ^ 3) := by
      have hm := congrArg (eval τ)
        (kzgQuotient_mul_X_sub_C ((X : (ZMod (P.G₀.order desc))[X]) ^ 3) ch.ζ)
      simpa only [mul_left_comm] using congrArg (r 4 * ·) (by simpa [mul_comm] using hm)
    have hm2 : (τ - ch.ζ) * (r 4 * eT * (τ - ch.ζ)⁻¹) = r 4 * eT := by
      rw [mul_left_comm, mul_assoc, mul_inv_cancel₀ hτζ, mul_one]
    rw [hm1, hm2, ← mul_add]
  have hs_rhs : ((claimed - comb.eval ch.ζ) * (τ - ch.ζ)) •
      ((τ - ch.ζ)⁻¹ • P.G₀.generator desc) = (r 4 * (eT - ch.ζ ^ 3)) • P.G₀.generator desc := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hτζ, mul_one, hdiff]
  have heq_sc := P.G₀.smul_generator_injective desc (hs_lhs.symm.trans
    ((congrArg (((claimed - comb.eval ch.ζ) * (τ - ch.ζ)) • ·) hw).trans hs_rhs))
  have hτeq0 := mul_left_cancel₀ (fun hr0 => hne_d (by rw [hdiff, hr0, zero_mul])) heq_sc
  have hτ3 : τ * (τ * τ) = 0 := by linear_combination hτeq0
  rcases mul_eq_zero.mp hτ3 with h | h
  · exact hτ0 h
  · exact (mul_eq_zero.mp h).elim hτ0 hτ0

/-- **SRS-degree sharpness (`3 * n ≤ tSrs`):** when `tSrs m₀ = 2 < 3 * 1` on `N m₀ = 1` with
`setup m₀ = PMF.pure desc₀`, `plonkKZGSrsShortStrategy` satisfies `WithinDegree`,
`FaithfulCommitments`, and `CommitBeforeBatch`, yet wins `plonkKZGEscapeGame` with probability at
least `((q - 1) * (q - 2) : ℕ) / q ^ 2` (exceeding `(7 * 1 + 3) / q` for every prime `q ≥ 13`),
refuting `succWithin_plonkKZGEscapeGame` when `htSrs` is dropped. -/
theorem not_succWithin_plonkKZGEscapeGame_of_srsShort {P : PairingGroupFamily}
    {Resource : Type*} (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    (Within : ℕ → Resource → PlonkKZGProver P tSrs N → Prop)
    (ε : ℕ → Resource → ℝ≥0) {m₀ : ℕ} {r₀ : Resource} (desc₀ : P.G₀.Desc)
    (prover : PlonkKZGProver P tSrs N) (hsetup : setup m₀ = PMF.pure desc₀)
    (ht₀ : tSrs m₀ = 2) (hN₀ : N m₀ = 1) (hω₀ : ω m₀ desc₀ = 1)
    (hC₀ : C m₀ desc₀ = ⟨0, 0, 0, 0, fun _ => 1, 1⟩)
    (hP : ∀ τ : ZMod (P.G₀.order desc₀),
      let srs := KZGSRS.setup P desc₀ (tSrs m₀) τ
      prover.prove m₀ desc₀ srs =
        PMF.pure (plonkKZGSrsShortStrategy (by omega : 1 ≤ tSrs m₀) srs (k m₀ desc₀)))
    (hw : Within m₀ r₀ prover)
    (hε : ε m₀ r₀ <
      (((P.G₀.order desc₀ - 1) * (P.G₀.order desc₀ - 2) : ℕ) : ℝ≥0) /
        ((P.G₀.order desc₀ ^ 2 : ℕ) : ℝ≥0)) :
    ¬ Game.SuccWithin (plonkKZGEscapeGame P setup tSrs N C k ω) Within ε := by
  have _ : Fact (Nat.Prime (P.G₀.order desc₀)) := ⟨P.G₀.prime_order desc₀⟩
  let q := P.G₀.order desc₀
  refine not_succWithin_of_apply_ge (pow_ne_zero 2 (P.G₀.prime_order desc₀).ne_zero) hw hε ?_
  let escPred (m : ℕ) (desc : P.G₀.Desc) (τ : ZMod (P.G₀.order desc))
      (srs : KZGSRS P desc (tSrs m)) (st : PlonkKZGStrategy P desc (N m))
      (ch : GrandProdChallenges (ZMod (P.G₀.order desc)))
      (r : Fin 13 → ZMod (P.G₀.order desc)) : Bool :=
    @decide (plonkKZGVerify (N m) srs (k m desc) (ω m desc)
        (plonkKZGPreprocess srs (C m desc) (k m desc) (ω m desc)) (st.pf ch r) ch r = true ∧
      ¬ PlonkSat (C m desc) (st.toPIOPStrategy.witness (ω m desc)) ∧
      ¬ plonkKZGExtractOk τ srs (C m desc) (k m desc) (ω m desc) st ch r)
      (Classical.propDecidable _)
  have hge := plonkKZGEventGame_pure_desc_ge P setup tSrs N escPred prover m₀ desc₀ hsetup
    (fun srs => plonkKZGSrsShortStrategy (by omega : 1 ≤ tSrs m₀) srs (k m₀ desc₀)) hP
    (T_good := {τ : ZMod q | τ ≠ 0}) (p_ch := ((q - 2 : ℕ) : ℝ≥0∞) / q) fun τ hτ => ?_
  · have hτ : ((q - 1 : ℕ) : ℝ≥0∞) / q ≤
        (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {τ : ZMod q | τ ≠ 0} :=
      le_trans (by simp [ZMod.card, q]) (toOuterMeasure_uniformOfFintype_ne (0 : ZMod q))
    have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order desc₀).ne_zero
    calc (((q - 1) * (q - 2) : ℕ) : ℝ≥0∞) / (q ^ 2 : ℕ)
      _ = (((q - 1 : ℕ) : ℝ≥0∞) / q) * (((q - 2 : ℕ) : ℝ≥0∞) / q) := by
          push_cast
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sq,
            ENNReal.mul_inv (Or.inl hq0) (Or.inl (ENNReal.natCast_ne_top _))]
          ring
      _ ≤ (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {τ : ZMod q | τ ≠ 0} *
            (((q - 2 : ℕ) : ℝ≥0∞) / q) := by gcongr
      _ ≤ _ := hge
  · refine (toOuterMeasure_grandProdBatch_ζ_ne_two_le τ).trans (MeasureTheory.measure_mono ?_)
    rintro ⟨ch, r⟩ ⟨hζ1, hζτ⟩
    simp only [Set.mem_ofPred_eq, escPred, decide_eq_true_classical, hω₀, hC₀]
    refine ⟨plonkKZGSrsShort_verify hN₀ (by omega : 1 ≤ tSrs m₀) τ (k m₀ desc₀) hζ1 hζτ r,
      fun ⟨hg, _⟩ => ?_,
      plonkKZGSrsShort_no_extract hN₀ (by omega : 1 ≤ tSrs m₀) ht₀ τ hτ (k m₀ desc₀) hζ1 hζτ r⟩
    have h0 := hg ⟨0, hN₀.symm ▸ Nat.zero_lt_one⟩
    simp [PlonkPIOPStrategy.witness, plonkKZGSrsShortStrategy] at h0

/-- **Adaptive pre-batching cheating strategy (`CommitBeforeBatch` dropped):** chooses circuit
`qC = 1` on `n = 1` with `a = b = c = 0, Z = C 1, t = 0`, forges `evalQC = 0` and
`evalT = α * pDiff * (ζ - 1)⁻¹`, and compensates in
`evalQL := (r 5)⁻¹ * (r 9 - r 4 * evalT)` after seeing `r` (killed by `evalA = 0`). -/
@[expose] noncomputable def plonkKZGAdaptiveStrategy {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {n : ℕ} (k : Fin 3 → ZMod (P.G₀.order desc)) : PlonkKZGStrategy P desc n where
  a := 0
  b := 0
  c := 0
  zStrat _ _ := C 1
  tStrat _ _ _ := 0
  pf ch r :=
    let pDiff :=
      (ch.β * (k 0 * ch.ζ) + ch.γ) * (ch.β * (k 1 * ch.ζ) + ch.γ) *
          (ch.β * (k 2 * ch.ζ) + ch.γ) -
        (ch.β * k 0 + ch.γ) * (ch.β * k 1 + ch.γ) * (ch.β * k 2 + ch.γ)
    let evalT := if ch.ζ = 1 then 0 else (ch.α * pDiff) * (ch.ζ - 1)⁻¹
    { comA := 0
      comB := 0
      comC := 0
      comZ := P.G₀.generator desc
      comT := 0
      evalA := 0
      evalB := 0
      evalC := 0
      evalZ := 1
      evalT := evalT
      evalQL := if r 5 = 0 then 0 else (r 5)⁻¹ * (r 9 - r 4 * evalT)
      evalQR := 0
      evalQM := 0
      evalQO := 0
      evalQC := 0
      evalSσ := k
      evalZω := 1
      πζ := 0
      πZω := 0 }

/-- `plonkKZGAdaptiveStrategy` satisfies `WithinDegree` and `FaithfulCommitments` for every
`1 ≤ n` and every `tSrs : ℕ`. -/
theorem plonkKZGAdaptiveStrategy_valid {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {n tSrs : ℕ} (τ : ZMod (P.G₀.order desc)) (k : Fin 3 → ZMod (P.G₀.order desc)) :
    let srs := KZGSRS.setup P desc tSrs τ
    let st : PlonkKZGStrategy P desc n := plonkKZGAdaptiveStrategy k
    st.WithinDegree ∧ st.FaithfulCommitments srs := by
  intro srs st
  rw [PlonkKZGStrategy.WithinDegree, PlonkPIOPStrategy.WithinDegree,
    PlonkKZGStrategy.FaithfulCommitments]
  exact ⟨⟨by simp [st, plonkKZGAdaptiveStrategy, PlonkKZGStrategy.toPIOPStrategy],
      by simp [st, plonkKZGAdaptiveStrategy, PlonkKZGStrategy.toPIOPStrategy],
      by simp [st, plonkKZGAdaptiveStrategy, PlonkKZGStrategy.toPIOPStrategy],
      fun _ _ => by simp [st, plonkKZGAdaptiveStrategy, PlonkKZGStrategy.toPIOPStrategy],
      fun _ _ _ => by simp [st, plonkKZGAdaptiveStrategy, PlonkKZGStrategy.toPIOPStrategy]⟩,
    fun _ _ => ⟨by simp [st, plonkKZGAdaptiveStrategy, kzgCommit_zero],
      by simp [st, plonkKZGAdaptiveStrategy, kzgCommit_zero],
      by simp [st, plonkKZGAdaptiveStrategy, kzgCommit_zero],
      by simpa [st, plonkKZGAdaptiveStrategy, srs, KZGSRS.setup] using
        (kzgCommit_C srs (1 : ZMod (P.G₀.order desc))).symm,
      by simp [st, plonkKZGAdaptiveStrategy, kzgCommit_zero]⟩⟩

private theorem plonkKZGAdaptive_batch_verify {P : PairingGroupFamily} {desc : P.G₀.Desc} {n : ℕ}
    (hn : n = 1) (tSrs : ℕ) (τ : ZMod (P.G₀.order desc))
    (k : Fin 3 → ZMod (P.G₀.order desc)) {ch : GrandProdChallenges (ZMod (P.G₀.order desc))}
    (hζ1 : ch.ζ ≠ 1) {r : Fin 13 → ZMod (P.G₀.order desc)} (hr5 : r 5 ≠ 0) :
    let _ : NeZero n := ⟨by omega⟩
    let srs := KZGSRS.setup P desc tSrs τ
    let circ : PlonkCircuit (ZMod (P.G₀.order desc)) n := ⟨0, 0, 0, 0, fun _ => 1, 1⟩
    let st : PlonkKZGStrategy P desc n := plonkKZGAdaptiveStrategy k
    let polys := plonkKZGPolys circ k 1 st.a st.b st.c
      (st.zStrat ch.β ch.γ) (st.tStrat ch.β ch.γ ch.α)
    plonkKZGVerify n srs k 1 (plonkKZGPreprocess srs circ k 1) (st.pf ch r) ch r = true ∧
      ((∃ i : Fin 13, (polys i).eval ch.ζ ≠ plonkKZGEvals (st.pf ch r) i) ∧
        ∑ i : Fin 13, r i * (polys i).eval ch.ζ =
          ∑ i : Fin 13, r i * plonkKZGEvals (st.pf ch r) i) := by
  intro _ srs circ st polys
  have _ : Fact (Nat.Prime (P.G₀.order desc)) := ⟨P.G₀.prime_order desc⟩
  have hω1 : IsPrimitiveRoot (1 : ZMod (P.G₀.order desc)) n := by rw [hn]; exact IsPrimitiveRoot.one
  let eT := (ch.α * permPDiff k ch) * (ch.ζ - 1)⁻¹
  have hev : ∑ i : Fin 13, r i * (polys i).eval ch.ζ =
      ∑ i : Fin 13, r i * plonkKZGEvals (st.pf ch r) i := by
    have hsum : ∀ f : Fin 13 → ZMod (P.G₀.order desc), (∑ i : Fin 13, f i) =
        f 4 + f 5 + f 9 + ∑ i ∈ ((Finset.univ.erase 4).erase 5).erase 9, f i := fun f => by
      rw [← Finset.add_sum_erase _ f (Finset.mem_univ (4 : Fin 13)),
        ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (5 : Fin 13)⟩),
        ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (9 : Fin 13)⟩⟩)]
      ring
    rw [hsum, hsum]
    have h459 : r 4 * (polys 4).eval ch.ζ + r 5 * (polys 5).eval ch.ζ + r 9 * (polys 9).eval ch.ζ =
        r 4 * plonkKZGEvals (st.pf ch r) 4 + r 5 * plonkKZGEvals (st.pf ch r) 5 +
          r 9 * plonkKZGEvals (st.pf ch r) 9 := by
      simp only [polys, plonkKZGPolys, st, plonkKZGAdaptiveStrategy, plonkKZGEvals, circ,
        subgroupInterp_one hn hω1, eval_zero, Pi.zero_apply, mul_zero, eval_C, mul_one, hζ1,
        ↓reduceIte, hr5]
      have hc : r 5 * ((r 5)⁻¹ * (r 9 - r 4 * eT)) = r 9 - r 4 * eT := by
        rw [← mul_assoc, mul_inv_cancel₀ hr5, one_mul]
      dsimp only [eT, permPDiff] at hc ⊢
      rw [hc]
      ring
    rw [h459]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi9 : i ≠ 9 := (Finset.mem_erase.mp hi).1
    have hi5 : i ≠ 5 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hi4 : i ≠ 4 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
    fin_cases i <;> first
      | exact absurd rfl hi4 | exact absurd rfl hi5 | exact absurd rfl hi9
      | simp [polys, plonkKZGPolys, st, plonkKZGAdaptiveStrategy, plonkKZGEvals, circ,
          subgroupInterp_one hn hω1, eval_permSigPoly_one_id hn rfl]
  refine ⟨?_, ⟨9, by simp [polys, plonkKZGPolys, st, plonkKZGAdaptiveStrategy, plonkKZGEvals, circ,
      subgroupInterp_one hn hω1]⟩, hev⟩
  rw [plonkKZGVerify_eq_true_iff]
  refine ⟨?_, ?_, by simp [kzgVerifySingle_eq_true_iff, st, plonkKZGAdaptiveStrategy]⟩
  · simp only [plonkKZGEvalCheck, st, plonkKZGAdaptiveStrategy, hn, pow_one, hζ1, ↓reduceIte,
      mul_zero, zero_add, add_zero, sub_self, decide_eq_true_eq]
    rw [mul_assoc _ (ch.ζ - 1)⁻¹ (ch.ζ - 1), inv_mul_cancel₀ (sub_ne_zero.mpr hζ1), mul_one]
    ring
  · have hc1 : kzgCommit srs (1 : Polynomial (ZMod (P.G₀.order desc))) = P.G₀.generator desc := by
      simpa [srs, KZGSRS.setup] using kzgCommit_C srs (1 : ZMod (P.G₀.order desc))
    have hk1 : ∀ j : Fin 3, kzgCommit srs (C (k j)) = k j • P.G₀.generator desc := fun j => by
      simpa [srs, KZGSRS.setup] using kzgCommit_C srs (k j)
    have hcomms : ∀ i : Fin 13, plonkKZGComms (plonkKZGPreprocess srs circ k 1) (st.pf ch r) i =
        (polys i).eval ch.ζ • P.G₀.generator desc := fun i => by
      fin_cases i <;> simp [polys, plonkKZGPolys, plonkKZGComms, plonkKZGPreprocess, st,
        plonkKZGAdaptiveStrategy, circ, subgroupInterp_one hn hω1, eval_permSigPoly_one_id hn rfl,
        kzgCommit_zero, hc1, hk1]
    rw [kzgVerifySingle_eq_true_iff]
    simp_rw [hcomms, smul_smul, ← Finset.sum_smul, hev, sub_self, map_zero, LinearMap.zero_apply]
    simp [st, plonkKZGAdaptiveStrategy]

private theorem plonkKZGAdaptive_r5_ge {P : PairingGroupFamily}
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ)
    (pred : ∀ (m : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc) → KZGSRS P desc (tSrs m) →
      PlonkKZGStrategy P desc (N m) → GrandProdChallenges (ZMod (P.G₀.order desc)) →
      (Fin 13 → ZMod (P.G₀.order desc)) → Bool)
    (prover : PlonkKZGProver P tSrs N) (m₀ : ℕ) (desc₀ : P.G₀.Desc)
    (hsetup : setup m₀ = PMF.pure desc₀)
    (strat : KZGSRS P desc₀ (tSrs m₀) → PlonkKZGStrategy P desc₀ (N m₀))
    (hP : ∀ τ : ZMod (P.G₀.order desc₀),
      let srs := KZGSRS.setup P desc₀ (tSrs m₀) τ
      prover.prove m₀ desc₀ srs = PMF.pure (strat srs))
    (hgood : ∀ τ ch (r : Fin 13 → ZMod (P.G₀.order desc₀)), ch.ζ ≠ 1 → r 5 ≠ 0 →
      pred m₀ desc₀ τ (KZGSRS.setup P desc₀ (tSrs m₀) τ)
        (strat (KZGSRS.setup P desc₀ (tSrs m₀) τ)) ch r = true) :
    (((P.G₀.order desc₀ - 1) ^ 2 : ℕ) : ℝ≥0∞) / ((P.G₀.order desc₀ ^ 2 : ℕ) : ℝ≥0∞) ≤
      (plonkKZGEventGame P setup tSrs N pred prover m₀) true := by
  classical
  have _ : Fact (Nat.Prime (P.G₀.order desc₀)) := ⟨P.G₀.prime_order desc₀⟩
  let q := P.G₀.order desc₀
  have hge := plonkKZGEventGame_pure_desc_ge P setup tSrs N pred prover m₀ desc₀ hsetup strat hP
    (T_good := Set.univ) (p_ch := ((q - 1 : ℕ) : ℝ≥0∞) ^ 2 / (q : ℝ≥0∞) ^ 2) fun τ _ => ?_
  · simp only [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe, one_mul] at hge
    simpa [q] using hge
  · let e : GrandProdChallenges (ZMod q) × (Fin 13 → ZMod q) ≃
        (ZMod q × ZMod q) × ((ZMod q × ZMod q × ZMod q) × ({i : Fin 13 // i ≠ 5} → ZMod q)) :=
      ⟨fun (ch, r) => ((ch.ζ, r 5), ((ch.β, ch.γ, ch.α), fun i => r i.val)),
        fun ((ζ, v), ((β, γ, α), r')) =>
          (⟨β, γ, α, ζ⟩, fun i => if h : i = 5 then v else r' ⟨i, h⟩),
        fun (⟨_, _, _, _⟩, r) => Prod.ext rfl (funext fun i => by by_cases h : i = 5 <;> simp [h]),
        fun ((_, _), ((_, _, _), r')) =>
          Prod.ext (by simp) (Prod.ext rfl (funext fun i => by simp [i.property]))⟩
    have hsub : {x : GrandProdChallenges (ZMod q) × (Fin 13 → ZMod q) |
          (e x).1.1 ≠ 1 ∧ (e x).1.2 ≠ 0} ⊆
        {x | pred m₀ desc₀ τ (KZGSRS.setup P desc₀ (tSrs m₀) τ)
          (strat (KZGSRS.setup P desc₀ (tSrs m₀) τ)) x.1 x.2 = true} :=
      fun (ch, r) ⟨hζ1, hr5⟩ => hgood τ ch r hζ1 hr5
    refine le_trans ?_ (MeasureTheory.measure_mono hsub)
    rw [PMF.toOuterMeasure_uniformOfFintype_fst e (fun p => p.1 ≠ 1 ∧ p.2 ≠ 0),
      PMF.toOuterMeasure_uniformOfFintype, Fintype.card_prod, ZMod.card, ← div_eq_mul_inv]
    have hfilt : (Finset.univ.filter fun p : ZMod q × ZMod q =>
        p ∈ {p : ZMod q × ZMod q | p.1 ≠ 1 ∧ p.2 ≠ 0}) =
        ((Finset.univ.erase (1 : ZMod q)) ×ˢ (Finset.univ.erase (0 : ZMod q))) := by
      ext ⟨a, b⟩; simp [and_comm]
    rw [hfilt, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, ← sq, ← sq]
    simpa only [Nat.cast_pow] using (le_rfl : ((q - 1 : ℕ) : ℝ≥0∞) ^ 2 / (q : ℝ≥0∞) ^ 2 ≤
      ((q - 1 : ℕ) : ℝ≥0∞) ^ 2 / (q : ℝ≥0∞) ^ 2)

/-- **Pre-batching commitment sharpness (`CommitBeforeBatch` on `plonkKZGBatchCollGame`):**
adaptive strategies `plonkKZGAdaptiveStrategy` violate `CommitBeforeBatch` and force a batch
collision whenever `ch.ζ ≠ 1` and `r 5 ≠ 0` (probability `((q - 1) ^ 2 : ℕ) / q ^ 2 > 1 / q`
for every prime `q ≥ 3`). -/
theorem not_succWithin_plonkKZGBatchCollGame_of_adaptive {P : PairingGroupFamily}
    {Resource : Type*} (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ)
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    (Within : ℕ → Resource → PlonkKZGProver P tSrs N → Prop)
    (ε : ℕ → Resource → ℝ≥0) {m₀ : ℕ} {r₀ : Resource} (desc₀ : P.G₀.Desc)
    (prover : PlonkKZGProver P tSrs N) (hsetup : setup m₀ = PMF.pure desc₀)
    (hN₀ : N m₀ = 1) (hω₀ : ω m₀ desc₀ = 1)
    (hC₀ : C m₀ desc₀ = ⟨0, 0, 0, 0, fun _ => 1, 1⟩)
    (hP : ∀ τ : ZMod (P.G₀.order desc₀),
      let srs := KZGSRS.setup P desc₀ (tSrs m₀) τ
      prover.prove m₀ desc₀ srs = PMF.pure (plonkKZGAdaptiveStrategy (k m₀ desc₀)))
    (hw : Within m₀ r₀ prover)
    (hε : ε m₀ r₀ <
      (((P.G₀.order desc₀ - 1) ^ 2 : ℕ) : ℝ≥0) / ((P.G₀.order desc₀ ^ 2 : ℕ) : ℝ≥0)) :
    ¬ Game.SuccWithin (plonkKZGBatchCollGame P setup tSrs N C k ω) Within ε := by
  refine not_succWithin_of_apply_ge (pow_ne_zero 2 (P.G₀.prime_order desc₀).ne_zero) hw hε ?_
  unfold plonkKZGBatchCollGame
  refine plonkKZGAdaptive_r5_ge setup tSrs N _ prover m₀ desc₀ hsetup
    (fun _ => plonkKZGAdaptiveStrategy (k m₀ desc₀)) hP fun τ ch r hζ1 hr5 => ?_
  let := Classical.propDecidable
  simp only [hω₀, hC₀, decide_eq_true_eq]
  exact (plonkKZGAdaptive_batch_verify hN₀ (tSrs m₀) τ (k m₀ desc₀) hζ1 hr5).2

/-- **Pre-batching commitment sharpness (`CommitBeforeBatch` on `plonkKZGEscapeGame`):**
`plonkKZGAdaptiveStrategy` satisfies `WithinDegree` and `FaithfulCommitments` even at `tSrs = 3`,
yet passes `plonkKZGVerify` with `plonkKZGExtract = none` whenever `ch.ζ ≠ 1` and `r 5 ≠ 0`
(probability `((q - 1) ^ 2 : ℕ) / q ^ 2 > (7 * 1 + 3) / q` for every prime `q ≥ 13`). -/
theorem not_succWithin_plonkKZGEscapeGame_of_adaptive {P : PairingGroupFamily}
    {Resource : Type*} (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    (Within : ℕ → Resource → PlonkKZGProver P tSrs N → Prop)
    (ε : ℕ → Resource → ℝ≥0) {m₀ : ℕ} {r₀ : Resource} (desc₀ : P.G₀.Desc)
    (prover : PlonkKZGProver P tSrs N) (hsetup : setup m₀ = PMF.pure desc₀)
    (hN₀ : N m₀ = 1) (hω₀ : ω m₀ desc₀ = 1)
    (hC₀ : C m₀ desc₀ = ⟨0, 0, 0, 0, fun _ => 1, 1⟩)
    (hP : ∀ τ : ZMod (P.G₀.order desc₀),
      let srs := KZGSRS.setup P desc₀ (tSrs m₀) τ
      prover.prove m₀ desc₀ srs = PMF.pure (plonkKZGAdaptiveStrategy (k m₀ desc₀)))
    (hw : Within m₀ r₀ prover)
    (hε : ε m₀ r₀ <
      (((P.G₀.order desc₀ - 1) ^ 2 : ℕ) : ℝ≥0) / ((P.G₀.order desc₀ ^ 2 : ℕ) : ℝ≥0)) :
    ¬ Game.SuccWithin (plonkKZGEscapeGame P setup tSrs N C k ω) Within ε := by
  refine not_succWithin_of_apply_ge (pow_ne_zero 2 (P.G₀.prime_order desc₀).ne_zero) hw hε ?_
  unfold plonkKZGEscapeGame
  refine plonkKZGAdaptive_r5_ge setup tSrs N _ prover m₀ desc₀ hsetup
    (fun _ => plonkKZGAdaptiveStrategy (k m₀ desc₀)) hP fun τ ch r hζ1 hr5 => ?_
  have hbv := plonkKZGAdaptive_batch_verify hN₀ (tSrs m₀) τ (k m₀ desc₀) hζ1 hr5
  rw [hω₀, hC₀, decide_eq_true_classical]
  refine ⟨hbv.1, fun ⟨hgate, _⟩ => ?_, fun ⟨z, w, hext, _⟩ => ?_⟩
  · have h0 := hgate ⟨0, hN₀.symm ▸ Nat.zero_lt_one⟩
    simp [PlonkPIOPStrategy.witness, plonkKZGAdaptiveStrategy] at h0
  · rw [plonkKZGExtract] at hext
    let st : PlonkKZGStrategy P desc₀ (N m₀) := plonkKZGAdaptiveStrategy (k m₀ desc₀)
    have hZeq : ¬ (st.pf ch r).evalZω ≠ (st.zStrat ch.β ch.γ).eval (1 * ch.ζ) := by
      simp [st, plonkKZGAdaptiveStrategy]
    have hev_sum : ∀ p : Fin 13 → Polynomial (ZMod (P.G₀.order desc₀)),
        (∑ i : Fin 13, r i • p i).eval ch.ζ = ∑ i : Fin 13, r i * (p i).eval ch.ζ := fun p => by
      change evalRingHom ch.ζ (∑ i : Fin 13, r i • p i) = _
      simp [map_sum, smul_eq_C_mul]
    have hceq : ¬ (∑ i : Fin 13, r i * plonkKZGEvals (st.pf ch r) i) ≠
        (∑ i : Fin 13, r i • plonkKZGPolys
          (⟨0, 0, 0, 0, fun _ => 1, 1⟩ : PlonkCircuit _ (N m₀)) (k m₀ desc₀) 1
          st.a st.b st.c (st.zStrat ch.β ch.γ) (st.tStrat ch.β ch.γ ch.α) i).eval ch.ζ := by
      rw [hev_sum]
      exact not_not.mpr hbv.2.2.symm
    dsimp only [st] at hZeq hceq
    dsimp only at hext
    simp only [eq_false hZeq, eq_false hceq, ↓reduceIte] at hext
    cases hext

/-- **Trapdoor-extraction non-vacuity strategy:** commits honestly to `(0, 0, 0, C 1, 0)` and
submits a forged shifted evaluation `evalZω = 0` with `πZω = (τ - ζ)⁻¹ • g₀`, causing
`plonkKZGExtractGame` to succeed for every `ζ ≠ τ`. -/
@[expose] noncomputable def plonkKZGExtractWitnessStrategy {P : PairingGroupFamily}
    {desc : P.G₀.Desc} {n tSrs : ℕ} (ht : 1 ≤ tSrs) (srs : KZGSRS P desc tSrs)
    (k : Fin 3 → ZMod (P.G₀.order desc)) : PlonkKZGStrategy P desc n where
  a := 0
  b := 0
  c := 0
  zStrat _ _ := C 1
  tStrat _ _ _ := 0
  pf ch _ :=
    let τ := Classical.choose (P.G₀.smul_generator_surjective desc (srs.g0Pow ⟨1, by omega⟩))
    { comA := 0
      comB := 0
      comC := 0
      comZ := P.G₀.generator desc
      comT := 0
      evalA := 0
      evalB := 0
      evalC := 0
      evalZ := 1
      evalT := 0
      evalQL := 0
      evalQR := 0
      evalQM := 0
      evalQO := 0
      evalQC := 0
      evalSσ := k
      evalZω := 0
      πζ := 0
      πZω := if τ = ch.ζ then 0 else (τ - ch.ζ)⁻¹ • P.G₀.generator desc }

/-- **Non-vacuity of `plonkKZGExtractGame`:** `plonkKZGExtractWitnessStrategy` triggers valid
shifted-trapdoor extraction whenever `ch.ζ ≠ τ`, yielding `Pr[Extract] ≥ (q - 1) / q`. -/
theorem succProbability_plonkKZGExtractGame_ge {P : PairingGroupFamily}
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ)
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    {m₀ : ℕ} (desc₀ : P.G₀.Desc) (prover : PlonkKZGProver P tSrs N)
    (hsetup : setup m₀ = PMF.pure desc₀) (ht₀ : 1 ≤ tSrs m₀) (hω₀ : ω m₀ desc₀ = 1)
    (hP : ∀ τ : ZMod (P.G₀.order desc₀),
      let srs := KZGSRS.setup P desc₀ (tSrs m₀) τ
      prover.prove m₀ desc₀ srs = PMF.pure (plonkKZGExtractWitnessStrategy ht₀ srs (k m₀ desc₀))) :
    ((P.G₀.order desc₀ - 1 : ℕ) : ℝ≥0) / (P.G₀.order desc₀ : ℝ≥0) ≤
      Game.succProbability (plonkKZGExtractGame P setup tSrs N C k ω prover m₀) := by
  have _ : Fact (Nat.Prime (P.G₀.order desc₀)) := ⟨P.G₀.prime_order desc₀⟩
  let q := P.G₀.order desc₀
  have hge : ((q - 1 : ℕ) : ℝ≥0∞) / q ≤
      (plonkKZGExtractGame P setup tSrs N C k ω prover m₀) true := by
    let extPred : ∀ (m : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc) → KZGSRS P desc (tSrs m) →
        PlonkKZGStrategy P desc (N m) → GrandProdChallenges (ZMod (P.G₀.order desc)) →
        (Fin 13 → ZMod (P.G₀.order desc)) → Bool := fun m desc τ srs st ch r =>
      @decide (plonkKZGExtractOk τ srs (C m desc) (k m desc) (ω m desc) st ch r)
        (Classical.propDecidable _)
    refine le_trans ?_ (plonkKZGEventGame_pure_desc_ge P setup tSrs N extPred prover m₀ desc₀
      hsetup (fun srs => plonkKZGExtractWitnessStrategy ht₀ srs (k m₀ desc₀)) hP
      (T_good := Set.univ) (p_ch := ((q - 1 : ℕ) : ℝ≥0∞) / q) fun τ _ => ?_)
    · rw [(PMF.uniformOfFintype (ZMod q)).toOuterMeasure_apply]
      have hq : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order desc₀).ne_zero
      simp [q, ENNReal.mul_inv_cancel hq (ENNReal.natCast_ne_top _)]
    · have hsub : {x : GrandProdChallenges (ZMod (P.G₀.order desc₀)) ×
            (Fin 13 → ZMod (P.G₀.order desc₀)) | (grandProdBatchSplitEquiv _ x).1 ≠ τ} ⊆
          {x | extPred m₀ desc₀ τ (KZGSRS.setup P desc₀ (tSrs m₀) τ)
            (plonkKZGExtractWitnessStrategy ht₀ (KZGSRS.setup P desc₀ (tSrs m₀) τ)
              (k m₀ desc₀)) x.1 x.2 = true} := fun (ch, r) hζτ => by
        have hζτ' : ch.ζ ≠ τ := hζτ
        let srs := KZGSRS.setup P desc₀ (tSrs m₀) τ
        have hτeq := choose_srs_tau_eq (P := P) (desc := desc₀) ht₀ τ
        have hopen : (kzgOpenSingle (KZGSRS.setup P desc₀ (tSrs m₀) τ)
            (1 : (ZMod q)[X]) ch.ζ).proof = 0 := by
          simp [kzgOpenSingle, kzgQuotient, kzgCommit_zero]
        rw [Set.mem_ofPred_eq]
        dsimp only [extPred]
        rw [decide_eq_true_classical, plonkKZGExtractOk, hω₀]
        refine ⟨1 * ch.ζ, (τ - ch.ζ)⁻¹ • P.G₀.generator desc₀, ?_, ?_, ?_, ?_⟩
        · simp [plonkKZGExtract, plonkKZGExtractWitnessStrategy, kzgExtractTrapdoor, hτeq,
            hζτ'.symm, hopen]
        · simpa using hζτ'.symm
        · simp
        · have hs1 : srs.g1Tau - (1 * ch.ζ) • P.G₁.generator desc₀ =
              (τ - ch.ζ) • P.G₁.generator desc₀ := by
            simp [srs, KZGSRS.setup, sub_smul]
          rw [hs1, P.pair_smul_generator_smul_generator,
            inv_mul_cancel₀ (sub_ne_zero.mpr hζτ'.symm), one_smul]
      refine le_trans ?_ (MeasureTheory.measure_mono hsub)
      rw [PMF.toOuterMeasure_uniformOfFintype_fst (grandProdBatchSplitEquiv _) (· ≠ τ)]
      exact (toOuterMeasure_uniformOfFintype_ne τ).trans_eq' (by simp [ZMod.card, q])
  rw [Game.succProbability]
  have hq : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order desc₀).ne_zero
  ennreal_to_nnreal at hge
  exact hge

end SharpnessAndNonVacuity

end Cslib.Crypto.Protocols.Plonk
