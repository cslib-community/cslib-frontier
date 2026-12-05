/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.InaccessibleEntropy.Repetition
public import CslibFrontier.Crypto.Computational.InaccessibleEntropy.TargetCollision
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete Step-Budget Security Transfers and Escape Attacks for Inaccessible Entropy

Packages the target-collision compression reduction of
`CslibFrontier/Crypto/Computational/InaccessibleEntropy/TargetCollision.lean` (`[Rompel1990]`;
`[Shoup2000]`; `[HHRVW2020]`, §5.1.4–5.1.5) and the parallel-repetition escape reduction of
`Repetition.lean` (`[HHRVW2020]`, §5.1.1, Lemma 5.3(ii)) into explicit halting fair-coin machine
step budgets (`WithinTwoStageTime`, `WithinCollisionTime`, `Game.SuccWithin`), paired with a
deterministic fiber-collision escape refutation (`not_succWithin_accessibleEscape_of_collision`).

## Model and scope (`#5285`, `#11120`)

* `WithinTwoStageTime` and `WithinCollisionTime` track explicit halting step schedules
  (`ComputesInTimeOn`) indexed by encoded input length without bounding machine description sizes
  across adversaries.
* `succWithin_rompelCompression_of_reduction_le`, `succWithin_rompelCompression_le_four_mul`, and
  `succWithin_repEscape_of_reduction_le` are concrete step-transfer helpers wrapping
  `succProbability_targetCollisionGame_rompelCompression_le` and
  `repEscape_le_dyadicSize_mul_escape`;
  `rompelCompression_targetCollisionResistant_of_succWithin` recovers asymptotic
  `TargetCollisionResistant` from any polynomial-time-negligible `randomCollisionGame` `SuccWithin`
  bound on `ShrinkingCollisionGrid`.
* `succProbability_accessibleEscape_collision_eq_one` and
  `not_succWithin_accessibleEscape_of_collision` are unconditional refutations proving `1`-success
  whenever an efficiently computable fiber-collision map escapes `accSet`.

## Main definitions

* `Cslib.Crypto.WithinTwoStageTime`, `Cslib.Crypto.WithinCollisionTime`: explicit halting
  step-budget predicates for `TargetCollisionFinder` and collision/escape adversaries.
* `Cslib.Crypto.rompelTargetCollisionGame`, `Cslib.Crypto.rompelRandomCollisionGame`,
  `Cslib.Crypto.repEscapeConcreteGame`: packaged `Game` experiments.

## Main results

* `Cslib.Crypto.withinCollisionTime_rompelCompressionInverter_of_isPPT`,
  `Cslib.Crypto.succWithin_rompelCompression_of_reduction_le`,
  `Cslib.Crypto.succWithin_rompelCompression_le_four_mul`,
  `Cslib.Crypto.rompelCompression_targetCollisionResistant_of_succWithin`: concrete and asymptotic
  Rompel target-collision transfers.
* `Cslib.Crypto.withinCollisionTime_repEscapeInverter_of_isPPT`,
  `Cslib.Crypto.succWithin_repEscape_of_reduction_le`: concrete parallel-repetition escape
  transfers.
* `Cslib.Crypto.succProbability_accessibleEscape_collision_eq_one`,
  `Cslib.Crypto.not_succWithin_accessibleEscape_of_collision`: deterministic fiber-collision escape
  attack refuting `< 1` `Game.SuccWithin` bounds.

## References

* [I. Haitner, T. Holenstein, O. Reingold, S. Vadhan, H. Wee, *Inaccessible Entropy II: IE
  Functions and Universal One-Way Hashing*, §§5.1.1, 5.1.4–5.1.5][HHRVW2020]
* [V. Shoup, *A Composition Theorem for Universal One-Way Hash Functions*][Shoup2000]
* [J. Rompel, *One-Way Functions are Necessary and Sufficient for Secure Signatures*][Rompel1990]
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Explicit halting step budgets and Rompel compression transfers -/

section TargetCollisionConcrete

/-- Packaged target-collision `Game` for `rompelCompression G`. -/
@[expose] noncomputable def rompelTargetCollisionGame (G : ShrinkingCollisionGrid)
    (A : TargetCollisionFinder) (n : ℕ) : Game :=
  ProbComp.eval
    (targetCollisionGame (rompelCompression G).keyLen (rompelCompression G).eval
      (rompelCompression G).validInput A n)

/-- Packaged random-input collision `Game` for candidate `qStar` of `G`. -/
@[expose] noncomputable def rompelRandomCollisionGame (G : ShrinkingCollisionGrid)
    (qStar : ℕ → ℕ) (B : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ) : Game :=
  ProbComp.eval (randomCollisionGame (fun k => G.evalGrid k (qStar k)) G.inLen B n)

/-- Halting fair-coin step-budget predicate for two-stage `TargetCollisionFinder`s, indexed by
step schedules `(r.1, r.2)` on encoded unary/pair inputs. -/
@[expose] def WithinTwoStageTime (_ : ℕ) (r : (ℕ → ℕ) × (ℕ → ℕ))
    (A : TargetCollisionFinder) : Prop :=
  ComputesInTimeOn encUnary (encProd encBits encBits)
    (fun n => r.1 (encUnary n).length) A.choose ∧
  ComputesInTimeOn (encProd encUnary (encProd encBits encBits)) encBits
    (fun inp => r.2 (encProd encUnary (encProd encBits encBits) inp).length)
    (fun (n, st, x) => A.find n st x)

/-- Halting fair-coin step-budget predicate for single-stage word collision/escape adversaries,
indexed by step schedule `t` on encoded `(n, w)` inputs. -/
@[expose] def WithinCollisionTime (_ : ℕ) (t : ℕ → ℕ)
    (B : ℕ → List Bool → ProbComp (List Bool)) : Prop :=
  ComputesInTimeOn (encProd encUnary encBits) encBits
    (fun inp => t (encProd encUnary encBits inp).length) (fun inp => B inp.1 inp.2)

private theorem withinCollisionTime_of_isPPTOn {B : ℕ → List Bool → ProbComp (List Bool)}
    (hB : IsPPTOn (encProd encUnary encBits) encBits (fun inp => B inp.1 inp.2)) :
    ∃ t : ℕ → ℕ, PolynomiallyBounded t ∧ ∀ n, WithinCollisionTime n t B := by
  obtain ⟨t₀, ht₀, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hB
  obtain ⟨c, d, hle⟩ := ht₀.exists_le
  exact ⟨fun m => c * (m + 1) ^ d,
    (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 1)).pow d),
    fun _ => hcomp.mono hle⟩

/-- Every uniform strict-PPT `TargetCollisionFinder` induces a polynomially bounded halting
`WithinCollisionTime` schedule for `rompelCompressionInverter G A`. -/
theorem withinCollisionTime_rompelCompressionInverter_of_isPPT (G : ShrinkingCollisionGrid)
    {A : TargetCollisionFinder} (hA : A.IsPPT) :
    ∃ t' : ℕ → ℕ, PolynomiallyBounded t' ∧
      ∀ n, WithinCollisionTime n t' (rompelCompressionInverter G A) :=
  withinCollisionTime_of_isPPTOn (isPPT_rompelCompressionInverter G hA).on

/-- Any `WithinTwoStageTime` finder with polynomially bounded stage schedules induces a polynomially
bounded halting `WithinCollisionTime` schedule for `rompelCompressionInverter G A`. -/
theorem withinCollisionTime_rompelCompressionInverter (G : ShrinkingCollisionGrid)
    {r : (ℕ → ℕ) × (ℕ → ℕ)} (hr1 : PolynomiallyBounded r.1) (hr2 : PolynomiallyBounded r.2)
    {A : TargetCollisionFinder} (n₀ : ℕ) (hA : WithinTwoStageTime n₀ r A) :
    ∃ t' : ℕ → ℕ, PolynomiallyBounded t' ∧
      ∀ n, WithinCollisionTime n t' (rompelCompressionInverter G A) :=
  withinCollisionTime_rompelCompressionInverter_of_isPPT G
    ⟨hA.1.isPPTOn (.of_polynomiallyBounded _ hr1),
      hA.2.isPPTOn (.of_polynomiallyBounded _ hr2)⟩

/-- Conditional concrete Rompel target-collision step helper (`#5285`, `#11120`): transfers an
explicit `εRand` bound on `rompelCompressionInverter G A` at candidate `qStar n < G.gridCount n` to
`Game.SuccWithin (rompelTargetCollisionGame G) WithinTwoStageTime` with exact dyadic reduction loss
`dyadicSize (G.gridCount n) * dyadicSize (rompelCascadeSteps G n)`. -/
theorem succWithin_rompelCompression_of_reduction_le (G : ShrinkingCollisionGrid)
    (qStar : ℕ → ℕ) (hqStar : ∀ n, qStar n < G.gridCount n)
    (εRand : ℕ → (ℕ → ℕ) × (ℕ → ℕ) → ℝ≥0)
    (hrand : ∀ n r (A : TargetCollisionFinder), WithinTwoStageTime n r A →
      Game.succProbability
        (rompelRandomCollisionGame G qStar (rompelCompressionInverter G A) n) ≤ εRand n r) :
    Game.SuccWithin (rompelTargetCollisionGame G) WithinTwoStageTime
      (fun n r =>
        (dyadicSize (G.gridCount n) * dyadicSize (rompelCascadeSteps G n) : ℝ≥0) * εRand n r) := by
  intro n r A hA
  refine (succProbability_targetCollisionGame_rompelCompression_le G A (hqStar n)).trans ?_
  exact mul_le_mul_of_nonneg_left (hrand n r A hA) zero_le

/-- Explicit polynomial-factor corollary of `succWithin_rompelCompression_of_reduction_le` replacing
`dyadicSize` factors by `4 * (G.gridCount n + 1) * (rompelCascadeSteps G n + 1)`. -/
theorem succWithin_rompelCompression_le_four_mul (G : ShrinkingCollisionGrid)
    (qStar : ℕ → ℕ) (hqStar : ∀ n, qStar n < G.gridCount n)
    (εRand : ℕ → (ℕ → ℕ) × (ℕ → ℕ) → ℝ≥0)
    (hrand : ∀ n r (A : TargetCollisionFinder), WithinTwoStageTime n r A →
      Game.succProbability
        (rompelRandomCollisionGame G qStar (rompelCompressionInverter G A) n) ≤ εRand n r) :
    Game.SuccWithin (rompelTargetCollisionGame G) WithinTwoStageTime
      (fun n r =>
        ((4 * (G.gridCount n + 1) * (rompelCascadeSteps G n + 1) : ℕ) : ℝ≥0) * εRand n r) := by
  refine (succWithin_rompelCompression_of_reduction_le
    G qStar hqStar εRand hrand).mono fun n r => mul_le_mul_of_nonneg_right ?_ zero_le
  have h1 := dyadicSize_le (G.gridCount n)
  have h2 := dyadicSize_le (rompelCascadeSteps G n)
  have hmul : dyadicSize (G.gridCount n) * dyadicSize (rompelCascadeSteps G n) ≤
      4 * (G.gridCount n + 1) * (rompelCascadeSteps G n + 1) := by
    calc dyadicSize (G.gridCount n) * dyadicSize (rompelCascadeSteps G n)
        ≤ (2 * (G.gridCount n + 1)) * (2 * (rompelCascadeSteps G n + 1)) :=
          Nat.mul_le_mul h1 h2
      _ = 4 * (G.gridCount n + 1) * (rompelCascadeSteps G n + 1) := by ring
  exact_mod_cast hmul

/-- Concrete-to-asymptotic bridge: any `WithinCollisionTime` `Game.SuccWithin` random-collision
bound along `G.exists_good_candidate` (or uniform across `qStar < G.gridCount n`) whose error
absorbs the polynomial grid/cascade factors yields `(rompelCompression G).TargetCollisionResistant`.
-/
theorem rompelCompression_targetCollisionResistant_of_succWithin (G : ShrinkingCollisionGrid)
    (ε : ℕ → ℕ → (ℕ → ℕ) → ℝ≥0)
    (hrand : ∀ qStar : ℕ → ℕ, (∀ n, qStar n < G.gridCount n) →
      Game.SuccWithin (rompelRandomCollisionGame G qStar) WithinCollisionTime
        (fun n t => ε (qStar n) n t))
    (hneg : ∀ (qStar : ℕ → ℕ) (t : ℕ → ℕ), PolynomiallyBounded t →
      Negligible (fun n => ε (qStar n) n t)) :
    (rompelCompression G).TargetCollisionResistant := by
  refine TargetCollisionResistantOn.of_negligible fun adversary ha => ?_
  obtain ⟨t', ht', hwithin⟩ := withinCollisionTime_rompelCompressionInverter_of_isPPT G ha
  have hloss_pb : PolynomiallyBounded (fun n =>
      4 * (G.gridCount n + 1) * (rompelCascadeSteps G n + 1)) :=
    ((PolynomiallyBounded.const 4).mul
      (G.polyTime_gridCount.polynomiallyBounded.add (.const 1))).mul
      ((computableInPolyTime_rompelCascadeSteps G).polynomiallyBounded.add (.const 1))
  have hzero : 0 < G.gridCount 0 := G.gridCount_pos 0
  let qZero : ℕ → ℕ := fun _ => 0
  have hqZero : ∀ n, qZero n < G.gridCount n := fun n => G.gridCount_pos n
  refine negligible_of_le ((hneg qZero t' ht').polynomiallyBounded_mul hloss_pb) fun n => ?_
  have hstep := succProbability_targetCollisionGame_rompelCompression_le G adversary (hqZero n)
  have hrb := hrand qZero hqZero n t' (rompelCompressionInverter G adversary) (hwithin n)
  have hmul : (dyadicSize (G.gridCount n) * dyadicSize (rompelCascadeSteps G n) : ℝ≥0) ≤
      ((4 * (G.gridCount n + 1) * (rompelCascadeSteps G n + 1) : ℕ) : ℝ≥0) := by
    exact_mod_cast calc
      dyadicSize (G.gridCount n) * dyadicSize (rompelCascadeSteps G n)
          ≤ (2 * (G.gridCount n + 1)) * (2 * (rompelCascadeSteps G n + 1)) :=
            Nat.mul_le_mul (dyadicSize_le _) (dyadicSize_le _)
      _ = 4 * (G.gridCount n + 1) * (rompelCascadeSteps G n + 1) := by ring
  simpa only [rompelRandomCollisionGame, qZero, mul_comm] using
    hstep.trans (mul_le_mul hmul hrb zero_le zero_le)

end TargetCollisionConcrete

/-! ### Parallel-repetition escape transfers and fiber-collision refutations -/

section RepetitionConcrete

/-- Packaged accessible-escape `Game`. -/
@[expose] noncomputable def repEscapeConcreteGame (evalWord : ℕ → List Bool → List Bool)
    (inLen : ℕ → ℕ) (accSet : (n : ℕ) → BitString (inLen n) → Finset (BitString (inLen n)))
    (A : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ) : Game :=
  ProbComp.eval (accessibleEscapeGame evalWord inLen accSet A n)

/-- Every uniform strict-PPT adversary induces a polynomially bounded halting
`WithinCollisionTime` schedule for `repEscapeInverter t inLen₀ A`. -/
theorem withinCollisionTime_repEscapeInverter_of_isPPT {t inLen₀ : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hin₀ : ComputableInPolyTime inLen₀ encUnary encUnary)
    {A : ℕ → List Bool → ProbComp (List Bool)} (hA : IsPPT encBits A) :
    ∃ t' : ℕ → ℕ, PolynomiallyBounded t' ∧
      ∀ n, WithinCollisionTime n t' (repEscapeInverter t inLen₀ A) :=
  withinCollisionTime_of_isPPTOn (isPPT_repEscapeInverter ht hin₀ hA).on

/-- Conditional parallel-repetition concrete escape step helper (`#5285`, `#11120`): packages
`repEscape_le_dyadicSize_mul_escape` into `Game.SuccWithin` with explicit bound
`2 * (t n + 1) * εSingle n r`. -/
theorem succWithin_repEscape_of_reduction_le (t inLen₀ outLen₀ : ℕ → ℕ)
    (evalWord₀ : ℕ → List Bool → List Bool)
    (L₀ : (n : ℕ) → BitString (inLen₀ n) → Finset (BitString (inLen₀ n)))
    (hlen : ∀ n u, u.length = inLen₀ n → (evalWord₀ n u).length = outLen₀ n)
    (εSingle : ℕ → (ℕ → ℕ) → ℝ≥0)
    (hsingle : ∀ n r (A : ℕ → List Bool → ProbComp (List Bool)), WithinCollisionTime n r A →
      Game.succProbability
        (repEscapeConcreteGame evalWord₀ inLen₀ L₀ (repEscapeInverter t inLen₀ A) n) ≤
        εSingle n r) :
    Game.SuccWithin
      (repEscapeConcreteGame
        (fun k => repEvalWord (t k) (inLen₀ k) (evalWord₀ k))
        (fun k => t k * inLen₀ k)
        (fun k => repBitAccessibleSet (t k) (inLen₀ k) (L₀ k)))
      WithinCollisionTime (fun n r => ((2 * (t n + 1) : ℕ) : ℝ≥0) * εSingle n r) := by
  intro n r A hA
  have hrep := repEscape_le_dyadicSize_mul_escape t inLen₀ outLen₀ evalWord₀ L₀ A n (hlen n)
  have hdy : ((dyadicSize (t n) : ℝ)) ≤ ((2 * (t n + 1) : ℕ) : ℝ) := by
    exact_mod_cast dyadicSize_le (t n)
  have hsr : ((Game.succProbability
      (repEscapeConcreteGame evalWord₀ inLen₀ L₀ (repEscapeInverter t inLen₀ A) n) : ℝ)) ≤
      (εSingle n r : ℝ) := NNReal.coe_le_coe.mpr (hsingle n r A hA)
  have hreal : (Game.succProbability (repEscapeConcreteGame
      (fun k => repEvalWord (t k) (inLen₀ k) (evalWord₀ k))
      (fun k => t k * inLen₀ k)
      (fun k => repBitAccessibleSet (t k) (inLen₀ k) (L₀ k)) A n) : ℝ) ≤
      (((2 * (t n + 1) : ℕ) : ℝ≥0) * εSingle n r : ℝ≥0) := by
    refine hrep.trans
      ((mul_le_mul hdy hsr (NNReal.coe_nonneg _) (Nat.cast_nonneg _)).trans_eq ?_)
    rw [NNReal.coe_mul, NNReal.coe_natCast]
  exact NNReal.coe_le_coe.mp hreal

/-- **Deterministic fiber-collision escape (`1`-probability win)**: any deterministic word map
`findCol` returning an `(inLen n)`-bit element in the same `evalWord n` fiber strictly outside
`accSet n` wins `repEscapeConcreteGame` with probability `1`. -/
theorem succProbability_accessibleEscape_collision_eq_one (evalWord : ℕ → List Bool → List Bool)
    (inLen : ℕ → ℕ) (accSet : (n : ℕ) → BitString (inLen n) → Finset (BitString (inLen n)))
    (findCol : ℕ → List Bool → List Bool) (n : ℕ)
    (hlen : ∀ w : List Bool, w.length = inLen n → (findCol n w).length = inLen n)
    (hcol : ∀ w : List Bool, w.length = inLen n → evalWord n (findCol n w) = evalWord n w)
    (hesc : ∀ w : List Bool, w.length = inLen n →
      BitString.ofList (inLen n) (findCol n w) ∉ accSet n (BitString.ofList (inLen n) w)) :
    Game.succProbability
      (repEscapeConcreteGame evalWord inLen accSet (fun k w => pure (findCol k w)) n) = 1 := by
  have heq : repEscapeConcreteGame evalWord inLen accSet (fun k w => pure (findCol k w)) n =
      PMF.pure true := by
    simp only [repEscapeConcreteGame, accessibleEscapeGame, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList, PMF.pure_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun w hw => ?_).trans
      (PMF.bind_const _ _)
    have hwlen := BitString.length_of_mem_support_uniformList hw
    simp [hlen w hwlen, hcol w hwlen, hesc w hwlen]
  simp [Game.succProbability, heq]

/-- **Concrete `Game.SuccWithin` refutation via efficient fiber collisions**: whenever `findCol`
is computable in polynomial time and escapes `accSet n₀` on every `(inLen n₀)`-bit input, there is
a polynomially bounded halting schedule `t₀` refuting any `< 1` `Game.SuccWithin` escape bound. -/
theorem not_succWithin_accessibleEscape_of_collision (evalWord : ℕ → List Bool → List Bool)
    (inLen : ℕ → ℕ) (accSet : (n : ℕ) → BitString (inLen n) → Finset (BitString (inLen n)))
    (findCol : ℕ → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : ℕ × List Bool => findCol p.1 p.2)
      (encProd encUnary encBits) encBits)
    {n₀ : ℕ}
    (hlen : ∀ w : List Bool, w.length = inLen n₀ → (findCol n₀ w).length = inLen n₀)
    (hcol : ∀ w : List Bool, w.length = inLen n₀ → evalWord n₀ (findCol n₀ w) = evalWord n₀ w)
    (hesc : ∀ w : List Bool, w.length = inLen n₀ →
      BitString.ofList (inLen n₀) (findCol n₀ w) ∉ accSet n₀ (BitString.ofList (inLen n₀) w)) :
    ∃ t₀ : ℕ → ℕ, PolynomiallyBounded t₀ ∧ ∀ {ε : ℕ → (ℕ → ℕ) → ℝ≥0},
      ε n₀ t₀ < 1 →
      ¬ Game.SuccWithin (repEscapeConcreteGame evalWord inLen accSet) WithinCollisionTime ε := by
  obtain ⟨t₀, ht₀, hwithin⟩ :=
    withinCollisionTime_of_isPPTOn (B := fun k w => pure (findCol k w)) hpoly.isPPTOn
  refine ⟨t₀, ht₀, fun {ε} hε hsucc => ?_⟩
  have h1 := succProbability_accessibleEscape_collision_eq_one evalWord inLen accSet findCol n₀
    hlen hcol hesc
  exact not_lt_of_ge (h1 ▸ hsucc n₀ t₀ _ (hwithin n₀)) hε

end RepetitionConcrete

end Cslib.Crypto
