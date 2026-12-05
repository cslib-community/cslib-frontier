/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Security
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Size
public import CslibFrontier.Crypto.Game.Statistical
public import CslibFrontier.Languages.Probabilistic.UniformNat.ModIndex
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Probabilistic.CoinTape.Bounds
import CslibFrontier.Computability.Probabilistic.UniformNat.ModIndex
import CslibFrontier.Crypto.Computational.Encryption.PolyTime
import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Size
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.EncLen

/-!
# Exact hybrid loss for Gentry Theorem 4, modular index sampling, and overhead bounds

`CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Security` proves IND-CPA security of the
depth-budgeted leveled scheme `scheme D budget` via `leveledAdversary`, which samples link and
secret-bit coordinates from power-of-two ranges `dyadicSize (2 * budget n)` and
`dyadicSize (capacity n)` and therefore incurs a constant-factor dyadic rounding loss
`4 * dyadicSize (2 * budget n) * dyadicSize (capacity n)`, which is at most
`16 * (2 * budget n + 1) * (capacity n + 1)`.

This module formalizes the two remaining quantitative refinements noted in Issue #1104 (Item 3)
for [Gentry2009, Section 2, Theorem 4, p. 171], up to a constant factor in the loss and without
the theorem's running-time clause:

1. **Exact `(2 * budget n) * (capacity n)` hybrid loss and `sampleModNat` bridge**:
   * `Scheme.exactKeyChainHybridGame` and `Scheme.exactLinkAdversary` sample the reverse link index
     uniformly from `Fin (depth n)` and the secret-bit index uniformly from `Fin (capacity n)` when
     both bounds are positive, achieving the exact key-chain advantage identity with loss
     `(depth n : ℝ≥0) * capacity n` (`Scheme.publicKeyChainHybrid_advantage_exactLinkAdversary`)
     and no `dyadicSize` factor.
   * `Leveled.exactLeveledAdversary` combines the two key-chain hybrid hops and the zero-link hop
     using a uniform `Fin 3` hop selector and uniform `Fin (2 * budget n) × Fin (capacity n)`
     coordinates, achieving the exact concrete-security identity with loss
     `3 * (2 * budget n : ℝ≥0) * capacity n` (`Leveled.advantage_scheme_eq_exactLeveledAdversary`),
     together with the unattenuated three-hop decomposition bound
     `Leveled.advantage_scheme_le_exactLinkAdversary_add_zeroLinkAdversary`.
   * `Scheme.modLinkAdversary` and `Leveled.modLeveledAdversary` replace exact finite-range index
     sampling by strict-PPT modular sampling via `ProbComp.sampleModNat`, certified uniform strict
     PPT (`Scheme.isPPT_modLinkAdversary`, `Leveled.isPPT_modLeveledAdversary`); no such
     certificate is proved for the two exact adversaries. When `0 < budget n`, `0 < capacity n`
     and all supported base secret keys share one length at most `capacity n`, the resulting bound
     multiplies the exact loss factor by the sum of the base advantage and a statistical tail
     (`Leveled.advantage_scheme_le_modLeveledAdversary`). With `2 * n` coins per sample that tail
     is at most `2 / 2 ^ n` when also `3 + 2 * budget n + capacity n ≤ 2 ^ n`
     (`Leveled.advantage_scheme_le_modLeveledAdversary_two_mul`).

2. **Explicit polynomial artifact-length and saved-state bounds, and coin-count formulas**:
   * `Leveled.publicKeyLengthBound` and
     `Leveled.length_encPublicKey_support_publicKeyChainHybrid_le` bound the bit length of every
     serialized public key passed to `adversary.choose` in terms of the chain depth `2 * budget n`,
     secret width `width`, and base key/ciphertext lengths.
   * `Scheme.linkStateLengthBound` and `Scheme.length_activeLinkState_le` bound the bit length of
     every active reduction state saved by `Scheme.chooseLinkAt`.
   * `Leveled.exists_leveledAdversary_overhead` packages polynomial length bounds and seeded
     replay laws for the base scheme's `keyGen`/`encrypt` and for `adversary`'s two stages at the
     leveled public-key and ciphertext sizes, polynomial boundedness of the coin-count formulas
     `Leveled.leveledChooseCoinBudget` and `Leveled.leveledGuessCoinBudget`, and strict-PPT
     certificates for `leveledAdversary` and `modLeveledAdversary`. It contains no replay law for
     `leveledAdversary` itself and no running-time comparison with `adversary`.

## Main definitions

* `Cslib.Crypto.Homomorphic.Scheme.exactKeyChainHybridGame`: exact uniform
  `Fin depth × Fin capacity` key-chain hybrid game.
* `Cslib.Crypto.Homomorphic.Scheme.exactLinkAdversary`: uniform-index two-stage key-chain reduction.
* `Cslib.Crypto.Homomorphic.Scheme.modLinkAdversary`: strict-PPT `sampleModNat` key-chain reduction.
* `Cslib.Crypto.Homomorphic.Scheme.linkStateLengthBound`: explicit upper bound on active link-state
  length.
* `Cslib.Crypto.Homomorphic.Leveled.exactLeveledAdversary`: uniform-index unified leveled reduction.
* `Cslib.Crypto.Homomorphic.Leveled.modLeveledAdversary`: strict-PPT `sampleModNat` unified leveled
  reduction.
* `Cslib.Crypto.Homomorphic.Leveled.publicKeyLengthBound`: explicit upper bound on serialized
  leveled public-key length.
* `Cslib.Crypto.Homomorphic.Leveled.leveledChooseCoinBudget`,
  `Cslib.Crypto.Homomorphic.Leveled.leveledGuessCoinBudget`: coin-count formulas for the two
  stages of `leveledAdversary`, proved polynomially bounded here.

## Main results

* `Cslib.Crypto.Homomorphic.Scheme.publicKeyChainHybrid_advantage_exactLinkAdversary`: exact
  key-chain reduction loss `(depth n : ℝ≥0) * capacity n`.
* `Cslib.Crypto.Homomorphic.Scheme.succProbability_linkAdversary_eq_exactLinkAdversary`,
  `Cslib.Crypto.Homomorphic.Scheme.eval_linkAdversary_eq_exactLinkAdversary`,
  `Cslib.Crypto.Homomorphic.Scheme.advantage_linkAdversary_eq_exactLinkAdversary`: exact
  dyadic-scaling and coin-gated `PMF Bool` bridge between `linkAdversary` and `exactLinkAdversary`
  whenever all supported base secrets fit `capacity n`.
* `Cslib.Crypto.Homomorphic.Scheme.isPPT_modLinkAdversary`,
  `Cslib.Crypto.Homomorphic.Scheme.closeTo_exactLinkAdversary_modLinkAdversary`,
  `Cslib.Crypto.Homomorphic.Scheme.publicKeyChainHybrid_advantage_le_modLinkAdversary`,
  `Cslib.Crypto.Homomorphic.Scheme.negligible_publicKeyChainHybrid_mod`: strict-PPT modular
  key-chain reduction, `CloseTo` bound, concrete advantage bound, and asymptotic headline.
* `Cslib.Crypto.Homomorphic.Leveled.advantage_scheme_eq_exactLeveledAdversary`: exact
  concrete-security identity with loss `3 * (2 * budget n : ℝ≥0) * capacity n` and no dyadic
  rounding (Gentry's Theorem 4 up to a constant factor).
* `Cslib.Crypto.Homomorphic.Leveled.succProbability_leveledAdversary_eq_exactLeveledAdversary`,
  `Cslib.Crypto.Homomorphic.Leveled.eval_leveledAdversary_eq_exactLeveledAdversary`,
  `Cslib.Crypto.Homomorphic.Leveled.advantage_leveledAdversary_eq_exactLeveledAdversary`,
  `Cslib.Crypto.Homomorphic.Leveled.indCPA_scheme_leveled`: exact dyadic-scaling and coin-gated
  `PMF Bool` bridge between `leveledAdversary` and `exactLeveledAdversary`, plus asymptotic
  IND-CPA security directly via `leveledAdversary`.
* `Cslib.Crypto.Homomorphic.Leveled.isPPT_modLeveledAdversary`,
  `Cslib.Crypto.Homomorphic.Leveled.closeTo_exactLeveledAdversary_modLeveledAdversary`,
  `Cslib.Crypto.Homomorphic.Leveled.advantage_scheme_le_modLeveledAdversary`,
  `Cslib.Crypto.Homomorphic.Leveled.advantage_scheme_le_modLeveledAdversary_two_mul`,
  `Cslib.Crypto.Homomorphic.Leveled.indCPA_scheme_mod`: strict-PPT modular leveled reduction,
  `CloseTo` bound, concrete advantage bounds (`2 / 2 ^ n` tail with `2 * n` coins), and asymptotic
  IND-CPA headline.
* `Cslib.Crypto.Homomorphic.Leveled.length_encPublicKey_support_publicKeyChainHybrid_le`,
  `Cslib.Crypto.Homomorphic.Leveled.exists_leveledAdversary_overhead`: explicit polynomial
  artifact-length bounds, component replay laws, polynomially bounded coin-count formulas and
  strict-PPT certificates for `leveledAdversary` and `modLeveledAdversary`.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*, Section 2, Theorem 4][Gentry2009]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Section 11.2][BonehShoup2023]
-/

@[expose] public section

namespace Cslib.Crypto.Homomorphic.Scheme

open ProbComp Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

variable (E : Scheme)

/-! ### Exact uniform-index key-chain hybrids and reduction -/

/-- Telescope the bit hybrids of one link over `Fin capacity` without dyadic rounding. -/
theorem publicKeyLinkHybrid_exact_gap (n beforeCount afterCount width capacity : ℕ)
    [NeZero capacity]
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity)
    (test : (List (List Bool) × List (List (List Bool))) → ProbComp Bool) :
    (Game.succProbability (ProbComp.eval
      (E.publicKeyChainHybrid n (beforeCount + afterCount + 1) (beforeCount + 1) >>= test)) : ℝ) -
      Game.succProbability (ProbComp.eval
        (E.publicKeyChainHybrid n (beforeCount + afterCount + 1) beforeCount >>= test)) =
      (capacity : ℝ) *
        (Game.succProbability ((PMF.uniformOfFintype (Fin capacity)).bind
          (fun j => if j.val < width then ProbComp.eval
            (E.publicKeyLinkHybrid n beforeCount afterCount j.val >>= test) else PMF.pure false)) -
        Game.succProbability ((PMF.uniformOfFintype (Fin capacity)).bind
          (fun j => if j.val < width then ProbComp.eval
            (E.publicKeyLinkHybrid n beforeCount afterCount (j.val + 1) >>= test)
            else PMF.pure false))) := by
  simpa only [ProbComp.eval_bind, E.eval_publicKeyLinkHybrid_zero,
    E.eval_publicKeyLinkHybrid_length n beforeCount afterCount width hwidth] using
    Game.succProbability_hybrid_average
      (fun j => ProbComp.eval (E.publicKeyLinkHybrid n beforeCount afterCount j >>= test))
      width capacity hcapacity

/-- Average reverse link indices in `Fin depth` and forward bit indices in `Fin capacity` when
both ranges are positive; otherwise reject in both worlds. -/
noncomputable def exactKeyChainHybridGame (n depth width capacity : ℕ)
    (test : (List (List Bool) × List (List (List Bool))) → ProbComp Bool) (bit : Bool) : Game :=
  if h : 0 < depth ∧ 0 < capacity then
    have : NeZero depth := ⟨h.1.ne'⟩
    have : NeZero capacity := ⟨h.2.ne'⟩
    do
      let i ← PMF.uniformOfFintype (Fin depth)
      let j ← PMF.uniformOfFintype (Fin capacity)
      if j.val < width then
        ProbComp.eval (E.publicKeyLinkHybrid n (depth - i.val - 1) i.val
          (j.val + if bit then 1 else 0) >>= test)
      else pure false
  else pure false

/-- When all supported secrets have length zero, the real-link and zero-link hybrids coincide. -/
private theorem eval_publicKeyChainHybrid_of_width_zero (n depth : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = 0)
    (test : (List (List Bool) × List (List (List Bool))) → ProbComp Bool) :
    ProbComp.eval (E.publicKeyChainHybrid n depth depth >>= test) =
      ProbComp.eval (E.publicKeyChainHybrid n depth 0 >>= test) := by
  suffices ∀ k ≤ depth, ProbComp.eval (E.publicKeyChainHybrid n depth k >>= test) =
      ProbComp.eval (E.publicKeyChainHybrid n depth 0 >>= test) from this depth le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hdepth_eq : k + (depth - k - 1) + 1 = depth := by omega
    rw [ProbComp.eval_bind, ← hdepth_eq, ← E.eval_publicKeyLinkHybrid_zero,
      E.eval_publicKeyLinkHybrid_length _ _ _ 0 hwidth, hdepth_eq, ← ProbComp.eval_bind]
    exact ih (Nat.le_of_succ_le hk)

/-- The real-to-zero public-key gap equals `(depth : ℝ) * capacity` times the signed gap of
`exactKeyChainHybridGame`, with no dyadic rounding factor. -/
theorem publicKeyChainHybrid_exact_gap (n depth width capacity : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity)
    (test : (List (List Bool) × List (List (List Bool))) → ProbComp Bool) :
    (Game.succProbability (ProbComp.eval (E.publicKeyChainHybrid n depth depth >>= test)) : ℝ) -
      Game.succProbability (ProbComp.eval (E.publicKeyChainHybrid n depth 0 >>= test)) =
      (depth : ℝ) * capacity *
        (Game.succProbability (E.exactKeyChainHybridGame n depth width capacity test false) -
          Game.succProbability (E.exactKeyChainHybridGame n depth width capacity test true)) := by
  by_cases hpos : 0 < depth ∧ 0 < capacity
  · have : NeZero depth := ⟨hpos.1.ne'⟩
    have : NeZero capacity := ⟨hpos.2.ne'⟩
    let games := fun i => ProbComp.eval (E.publicKeyChainHybrid n depth (depth - i) >>= test)
    let original := fun i => (PMF.uniformOfFintype (Fin capacity)).bind
      (fun j => if j.val < width then ProbComp.eval
        (E.publicKeyLinkHybrid n (depth - i - 1) i j.val >>= test) else PMF.pure false)
    let replacement := fun i => (PMF.uniformOfFintype (Fin capacity)).bind
      (fun j => if j.val < width then ProbComp.eval
        (E.publicKeyLinkHybrid n (depth - i - 1) i (j.val + 1) >>= test) else PMF.pure false)
    have hstep (i : ℕ) (hi : i < depth) :
        (Game.succProbability (games i) : ℝ) - Game.succProbability (games (i + 1)) =
          (capacity : ℝ) *
            (Game.succProbability (original i) - Game.succProbability (replacement i)) := by
      have h := E.publicKeyLinkHybrid_exact_gap n (depth - i - 1) i width capacity
        hwidth hcapacity test
      have h1 : depth - i - 1 + i + 1 = depth := by omega
      have h2 : depth - i - 1 + 1 = depth - i := by omega
      rw [h1, h2] at h
      simpa only [games, original, replacement, Nat.sub_sub] using h
    have h := Game.succProbability_hybrid_reduction games original replacement
      depth depth le_rfl capacity hstep
    simp only [Fin.is_lt, ↓reduceIte, games, Nat.sub_zero, Nat.sub_self] at h
    have hworld (b : Bool) : E.exactKeyChainHybridGame n depth width capacity test b =
        (PMF.uniformOfFintype (Fin depth)).bind (if b then fun i : Fin depth => replacement i.val
          else fun i : Fin depth => original i.val) := by
      cases b <;> simp [exactKeyChainHybridGame,
        dite_eq_left_of_eq_true (eq_true hpos), original, replacement]
    simpa only [hworld, Bool.false_eq_true, ↓reduceIte] using h
  · simp only [exactKeyChainHybridGame, dite_eq_right_of_eq_false (eq_false hpos),
      PMF.monad_pure_eq_pure, sub_self, mul_zero]
    rcases Nat.eq_zero_or_pos depth with rfl | _
    · simp
    · obtain rfl : width = 0 := by omega
      rw [E.eval_publicKeyChainHybrid_of_width_zero n depth hwidth test, sub_self]

/-- Two-stage base IND-CPA reduction that samples the reverse link coordinate uniformly from
`Fin (depth n)` and the bit coordinate uniformly from `Fin (capacity n)` when both bounds are
positive, avoiding the factor-of-four dyadic rounding loss of `Scheme.linkAdversary`. No
strict-PPT certificate is proved for it; `modLinkAdversary` is the certified counterpart, and
`advantage_exactLinkAdversary_modLinkAdversary_le` compares the two. -/
noncomputable def exactLinkAdversary (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool) :
    Encryption.Adversary where
  choose n pk :=
    if h : 0 < depth n ∧ 0 < capacity n then
      have : NeZero (depth n) := ⟨h.1.ne'⟩
      have : NeZero (capacity n) := ⟨h.2.ne'⟩
      do
        let reverseIndex ← ProbComp.uniform (Fin (depth n))
        let bitIndex ← ProbComp.uniform (Fin (capacity n))
        E.chooseLinkAt n (depth n - reverseIndex.val - 1) reverseIndex.val bitIndex.val pk
    else pure rejectLinkChoice
  guess := E.guessLink test

/-- `exactLinkAdversary` realizes `exactKeyChainHybridGame` at each challenge bit. -/
theorem eval_exactLinkAdversary (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n width : ℕ) (bit : Bool)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width) :
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.exactLinkAdversary depth capacity test) bit n) =
        E.exactKeyChainHybridGame n (depth n) width (capacity n) (test n) bit := by
  by_cases hpos : 0 < depth n ∧ 0 < capacity n
  · have : NeZero (depth n) := ⟨hpos.1.ne'⟩
    have : NeZero (capacity n) := ⟨hpos.2.ne'⟩
    simp only [Encryption.game, Encryption.gameOn, exactLinkAdversary, exactKeyChainHybridGame,
      dite_eq_left_of_eq_true (eq_true hpos), ↓reduceIte, bind_assoc, ProbComp.eval_uniform,
      pmf_norm]
    peel_binds i j
    simpa only [Encryption.game, Encryption.gameOn, ↓reduceIte,
      linkAdversaryAt, ProbComp.eval_bind, PMF.monad_pure_eq_pure] using
      E.eval_linkAdversaryAt (fun _ => depth n - i.val - 1) (fun _ => i.val)
        (fun _ => j.val) test n width bit hwidth
  · simp only [Encryption.game, Encryption.gameOn, exactLinkAdversary, exactKeyChainHybridGame,
      dite_eq_right_of_eq_false (eq_false hpos), ↓reduceIte, rejectLinkChoice, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, guessLink_reject, PMF.bind_const, PMF.monad_pure_eq_pure]

/-- Signed key-chain hybrid gap in terms of `exactLinkAdversary`, with exact factor
`(depth n : ℝ) * capacity n`. -/
theorem publicKeyChainHybrid_gap_exactLinkAdversary (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    (Game.succProbability (ProbComp.eval
      (E.publicKeyChainHybrid n (depth n) (depth n) >>= test n)) : ℝ) -
      Game.succProbability (ProbComp.eval
        (E.publicKeyChainHybrid n (depth n) 0 >>= test n)) =
      (depth n : ℝ) * capacity n *
        (Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (E.exactLinkAdversary depth capacity test) false n)) -
          Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
            (E.exactLinkAdversary depth capacity test) true n))) := by
  rw [E.eval_exactLinkAdversary depth capacity test n width false hwidth,
    E.eval_exactLinkAdversary depth capacity test n width true hwidth]
  exact E.publicKeyChainHybrid_exact_gap n (depth n) width (capacity n) hwidth hcapacity (test n)

/-- Unsigned key-chain hybrid advantage in terms of `exactLinkAdversary`, with exact factor
`(depth n : ℝ≥0) * capacity n` and no `dyadicSize` rounding. -/
theorem publicKeyChainHybrid_advantage_exactLinkAdversary (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    Game.advantage
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) (depth n) >>= test n))
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) 0 >>= test n)) =
      (depth n : ℝ≥0) * capacity n *
        Encryption.advantage (Encryption.game E.keyGen E.encrypt
          (E.exactLinkAdversary depth capacity test)) n := by
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_natCast,
    Game.coe_advantage, Game.coe_advantage,
    E.publicKeyChainHybrid_gap_exactLinkAdversary depth capacity test n width hwidth hcapacity,
    abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]

/-! ### Exact dyadic-scaling bridge to `Scheme.linkAdversary` -/

private theorem eval_linkAdversaryAt_of_le (n before after j : ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool) (bit : Bool)
    (hcap : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length ≤ j) :
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.linkAdversaryAt (fun _ => before) (fun _ => after) (fun _ => j) test) bit n) =
      PMF.pure false := by
  simp only [Encryption.game, Encryption.gameOn, ↓reduceIte, linkAdversaryAt, chooseLinkAt,
    bind_assoc, ProbComp.eval_bind]
  rw [← PMF.bind_const (ProbComp.eval (E.keyGen n)) (PMF.pure false)]
  congr 1 with next : 1
  rw [← PMF.bind_const
    (ProbComp.eval (OracleComp.replicate before (E.keyGen n))) (PMF.pure false)]
  congr 1 with bkeys : 1
  rw [← PMF.bind_const (ProbComp.eval (E.keyGen n)) (PMF.pure false)]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun pred hpred => by
    simp [Nat.not_lt.mpr (hcap pred hpred), rejectLinkChoice]

private theorem sum_succProbability_dyadic (bound : ℕ) (f : ℕ → ℝ≥0) :
    ∑ i : Fin (dyadicSize bound), (if i.val < bound then f i.val else 0) =
      ∑ i ∈ Finset.range bound, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < bound then f i else 0),
    ← Finset.sum_range_add_sum_Ico _ (lt_dyadicSize bound).le]
  have hzero : ∑ i ∈ Finset.Ico bound (dyadicSize bound),
      (if i < bound then f i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [Nat.not_lt.mpr (Finset.mem_Ico.mp hi).1]
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]

private theorem eval_linkAdversary_sum_game (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (bit : Bool) (n : ℕ)
    (hcap : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length ≤ capacity n) :
    (dyadicSize (depth n) : ℝ≥0) * dyadicSize (capacity n) *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.linkAdversary depth capacity test) bit n)) =
    ∑ i ∈ Finset.range (depth n), ∑ j ∈ Finset.range (capacity n),
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.linkAdversaryAt (fun _ => depth n - i - 1) (fun _ => i) (fun _ => j) test) bit n)) := by
  let g (i j : ℕ) : Game := ProbComp.eval (Encryption.game E.keyGen E.encrypt
    (E.linkAdversaryAt (fun _ => depth n - i - 1) (fun _ => i) (fun _ => j) test) bit n)
  have hlaw : ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.linkAdversary depth capacity test) bit n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (depth n)))).bind fun i =>
        (PMF.uniformOfFintype (Fin (dyadicSize (capacity n)))).bind fun j =>
          if i.val < depth n then if j.val < capacity n then g i.val j.val else PMF.pure false
          else PMF.pure false := by
    simp only [Encryption.game, Encryption.gameOn, linkAdversary, bind_assoc, ProbComp.eval_bind,
      eval_sampleDyadicIndex, PMF.bind_map, Function.comp_def]
    peel_binds i j
    by_cases hi : i.val < depth n
    · by_cases hj : j.val < capacity n
      · simp only [hi, hj, ↓reduceIte, g, Encryption.game, Encryption.gameOn, linkAdversaryAt,
          ProbComp.eval_bind]
      · simpa only [hi, hj, ↓reduceIte, Encryption.game, Encryption.gameOn, linkAdversaryAt,
          ProbComp.eval_bind] using E.eval_linkAdversaryAt_of_le n (depth n - i.val - 1) i.val
          j.val test bit fun keys hkeys => (hcap keys hkeys).trans (Nat.le_of_not_lt hj)
    · simp [hi, rejectLinkChoice, PMF.bind_const]
  have hd_ne : (dyadicSize (depth n) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (dyadicSize_pos _).ne'
  have hc_ne : (dyadicSize (capacity n) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (dyadicSize_pos _).ne'
  rw [hlaw, Game.succProbability_uniform]
  simp_rw [Game.succProbability_uniform, Fintype.card_fin]
  rw [← Finset.sum_div, div_div, mul_comm (dyadicSize (capacity n) : ℝ≥0),
    mul_div_cancel₀ _ (mul_ne_zero hd_ne hc_ne)]
  have hinner (i : Fin (dyadicSize (depth n))) :
      (∑ j : Fin (dyadicSize (capacity n)),
        Game.succProbability (if i.val < depth n then
          if j.val < capacity n then g i.val j.val else PMF.pure false else PMF.pure false)) =
      if i.val < depth n then
        ∑ j ∈ Finset.range (capacity n), Game.succProbability (g i.val j) else 0 := by
    by_cases hi : i.val < depth n
    · simp only [hi, ↓reduceIte]
      simpa only [apply_ite Game.succProbability, show Game.succProbability (PMF.pure false) = 0
        by simp [Game.succProbability]] using
        sum_succProbability_dyadic (capacity n) (fun j => Game.succProbability (g i.val j))
    · simp [hi, Game.succProbability]
  simp_rw [hinner]
  exact sum_succProbability_dyadic (depth n)
    (fun i => ∑ j ∈ Finset.range (capacity n), Game.succProbability (g i j))

/-- Per-world acceptance-probability scaling between the uncertified `exactLinkAdversary` and the
certified strict-PPT `linkAdversary`, requiring only that every supported base secret fits
`capacity n` (no fixed-width premise). -/
theorem succProbability_linkAdversary_eq_exactLinkAdversary (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (bit : Bool) (n : ℕ)
    (hcap : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length ≤ capacity n) :
    (depth n : ℝ≥0) * capacity n *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary depth capacity test) bit n)) =
    (dyadicSize (depth n) : ℝ≥0) * dyadicSize (capacity n) *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.linkAdversary depth capacity test) bit n)) := by
  rw [E.eval_linkAdversary_sum_game depth capacity test bit n hcap]
  by_cases hpos : 0 < depth n ∧ 0 < capacity n
  · have : NeZero (depth n) := ⟨hpos.1.ne'⟩
    have : NeZero (capacity n) := ⟨hpos.2.ne'⟩
    have hlaw : ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary depth capacity test) bit n) =
        (PMF.uniformOfFintype (Fin (depth n))).bind fun i =>
          (PMF.uniformOfFintype (Fin (capacity n))).bind fun j =>
            ProbComp.eval (Encryption.game E.keyGen E.encrypt
              (E.linkAdversaryAt (fun _ => depth n - i.val - 1) (fun _ => i.val)
                (fun _ => j.val) test) bit n) := by
      simp only [Encryption.game, Encryption.gameOn, exactLinkAdversary,
        dite_eq_left_of_eq_true (eq_true hpos), bind_assoc, ProbComp.eval_bind,
        ProbComp.eval_uniform]
      peel_binds i j
      simp only [linkAdversaryAt]
    have hd_ne : (depth n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hpos.1.ne'
    have hc_ne : (capacity n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hpos.2.ne'
    rw [hlaw, Game.succProbability_uniform]
    simp_rw [Game.succProbability_uniform, Fintype.card_fin]
    rw [← Finset.sum_div, div_div, mul_comm (capacity n : ℝ≥0),
      mul_div_cancel₀ _ (mul_ne_zero hd_ne hc_ne)]
    refine (Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (capacity n),
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.linkAdversaryAt (fun _ => depth n - i - 1) (fun _ => i)
          (fun _ => j.val) test) bit n))) (depth n)).trans ?_
    exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun j =>
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.linkAdversaryAt (fun _ => depth n - i - 1) (fun _ => i)
          (fun _ => j) test) bit n))) (capacity n)
  · rcases not_and_or.mp hpos with hz | hz <;> simp [Nat.eq_zero_of_not_pos hz]

private theorem succProbability_dyadic_gate (d numD c numC : ℕ)
    (hd : numD ≤ dyadicSize d) (hc : numC ≤ dyadicSize c) (g : Game) :
    Game.succProbability ((ProbComp.eval (sampleDyadicCoin d numD)).bind fun a =>
      (ProbComp.eval (sampleDyadicCoin c numC)).bind fun b =>
        if a && b then g else PMF.pure false) =
      ((numD : ℝ≥0) / dyadicSize d) * ((numC : ℝ≥0) / dyadicSize c) *
        Game.succProbability g := by
  apply NNReal.eq
  have h1 := ProbComp.eval_sampleDyadicCoin_true_toReal d numD
  have h2 := ProbComp.eval_sampleDyadicCoin_true_toReal c numC
  rw [Nat.min_eq_right hd] at h1
  rw [Nat.min_eq_right hc] at h2
  rw [Game.coe_succProbability, Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
  simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
    PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ENNReal.toReal_zero, mul_zero, add_zero]
  rw [Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_apply, Bool.true_eq_false,
    ENNReal.toReal_zero, mul_zero, add_zero, h1, h2]
  push_cast; ring

/-- Exact coin-gated `PMF Bool` identity relating the certified strict-PPT `linkAdversary` to
`exactLinkAdversary` in both challenge worlds, whenever every supported base secret fits
`capacity n`. -/
theorem eval_linkAdversary_eq_exactLinkAdversary (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (bit : Bool) (n : ℕ)
    (hcap : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length ≤ capacity n) :
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.linkAdversary depth capacity test) bit n) =
    (ProbComp.eval (sampleDyadicCoin (depth n) (depth n))).bind fun keepLink =>
      (ProbComp.eval (sampleDyadicCoin (capacity n) (capacity n))).bind fun keepBit =>
        if keepLink && keepBit then
          ProbComp.eval (Encryption.game E.keyGen E.encrypt
            (E.exactLinkAdversary depth capacity test) bit n)
        else PMF.pure false := by
  apply Probability.PMF.ext_bool
  rw [← Game.coe_succProbability_ennreal, ← Game.coe_succProbability_ennreal]
  congr 1
  rw [succProbability_dyadic_gate _ _ _ _ (lt_dyadicSize _).le (lt_dyadicSize _).le]
  have hne : (dyadicSize (depth n) : ℝ≥0) * dyadicSize (capacity n) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (dyadicSize_pos _).ne')
      (Nat.cast_ne_zero.mpr (dyadicSize_pos _).ne')
  apply mul_left_cancel₀ hne
  rw [← mul_assoc _ (_ * _), mul_comm (_ * _) (_ / _ * _),
    ← E.succProbability_linkAdversary_eq_exactLinkAdversary depth capacity test bit n hcap,
    div_mul_div_comm, mul_comm (_ / _), mul_div_cancel₀ _ hne]

/-- Exact unsigned advantage scaling identity between `exactLinkAdversary` and the certified
strict-PPT `linkAdversary`, whenever every supported base secret fits `capacity n`. -/
theorem advantage_linkAdversary_eq_exactLinkAdversary (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n : ℕ)
    (hcap : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length ≤ capacity n) :
    (depth n : ℝ≥0) * capacity n *
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary depth capacity test)) n =
    (dyadicSize (depth n) : ℝ≥0) * dyadicSize (capacity n) *
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (E.linkAdversary depth capacity test)) n := by
  apply NNReal.eq
  have hf := congrArg ((↑) : ℝ≥0 → ℝ)
    (E.succProbability_linkAdversary_eq_exactLinkAdversary depth capacity test false n hcap)
  have ht := congrArg ((↑) : ℝ≥0 → ℝ)
    (E.succProbability_linkAdversary_eq_exactLinkAdversary depth capacity test true n hcap)
  simp only [NNReal.coe_mul, NNReal.coe_natCast] at hf ht ⊢
  rw [Game.coe_advantage, Game.coe_advantage,
    ← abs_of_nonneg (show 0 ≤ (depth n : ℝ) * capacity n by positivity),
    ← abs_of_nonneg (show 0 ≤ (dyadicSize (depth n) : ℝ) * dyadicSize (capacity n) by positivity),
    ← abs_mul, ← abs_mul]
  exact congrArg abs (by linarith)

/-- `exactLinkAdversary` has advantage at most four times that of the certified strict-PPT
`linkAdversary`, whenever every supported base secret fits `capacity n`. -/
theorem advantage_exactLinkAdversary_le_four_mul_linkAdversary (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n : ℕ)
    (hcap : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length ≤ capacity n) :
    Encryption.advantage (Encryption.game E.keyGen E.encrypt
      (E.exactLinkAdversary depth capacity test)) n ≤
    4 * Encryption.advantage (Encryption.game E.keyGen E.encrypt
      (E.linkAdversary depth capacity test)) n := by
  by_cases hpos : 0 < depth n ∧ 0 < capacity n
  · have hpos_dc : (0 : ℝ≥0) < (depth n : ℝ≥0) * capacity n :=
      mul_pos (Nat.cast_pos.mpr hpos.1) (Nat.cast_pos.mpr hpos.2)
    have hd : dyadicSize (depth n) ≤ 2 * depth n := by
      have := Nat.pow_log_le_self 2 hpos.1.ne'
      simp only [dyadicSize, pow_succ]; omega
    have hc : dyadicSize (capacity n) ≤ 2 * capacity n := by
      have := Nat.pow_log_le_self 2 hpos.2.ne'
      simp only [dyadicSize, pow_succ]; omega
    have hmul : (dyadicSize (depth n) : ℝ≥0) * dyadicSize (capacity n) ≤
        4 * ((depth n : ℝ≥0) * capacity n) := by
      calc (dyadicSize (depth n) : ℝ≥0) * dyadicSize (capacity n)
          ≤ (2 * depth n : ℝ≥0) * (2 * capacity n) :=
            mul_le_mul' (by exact_mod_cast hd) (by exact_mod_cast hc)
        _ = 4 * ((depth n : ℝ≥0) * capacity n) := by ring
    refine le_of_mul_le_mul_left ?_ hpos_dc
    rw [E.advantage_linkAdversary_eq_exactLinkAdversary depth capacity test n hcap]
    exact (mul_le_mul_of_nonneg_right hmul zero_le).trans_eq (by ring)
  · have heval (b : Bool) : ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary depth capacity test) b n) = PMF.pure false := by
      simp only [Encryption.game, Encryption.gameOn, exactLinkAdversary,
        dite_eq_right_of_eq_false (eq_false hpos), ↓reduceIte, rejectLinkChoice,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, guessLink_reject, PMF.bind_const]
    simp [Encryption.advantage, heval]

/-! ### Strict-PPT `sampleModNat` key-chain reduction and statistical-tail bound -/

/-- Strict-PPT two-stage key-chain reduction that samples the reverse link index via
`sampleModIndex (coins n) (depth n)` and the bit index via
`sampleModIndex (coins n) (capacity n)` (which equal `ProbComp.sampleModNat` whenever
`0 < depth n` and `0 < capacity n`). -/
noncomputable def modLinkAdversary (coins depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool) :
    Encryption.Adversary where
  choose n pk := do
    let reverseIndex ← sampleModIndex (coins n) (depth n)
    let bitIndex ← sampleModIndex (coins n) (capacity n)
    if reverseIndex < depth n then
      if bitIndex < capacity n then
        E.chooseLinkAt n (depth n - reverseIndex - 1) reverseIndex bitIndex pk
      else pure rejectLinkChoice
    else pure rejectLinkChoice
  guess := E.guessLink test

/-- `modLinkAdversary` is uniform strict PPT whenever the coin count, depth, and capacity are
computable in polynomial time in unary. -/
theorem isPPT_modLinkAdversary {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    {test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool}
    (htest : IsPPTOn
      (encProd encUnary (encProd (encList encBits) (encList (encList encBits)))) encBool
      (fun (n, artifact) => test n artifact))
    {coins depth capacity : ℕ → ℕ}
    (hcoins : ComputableInPolyTime coins encUnary encUnary)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    (E.modLinkAdversary coins depth capacity test).IsPPT := by
  constructor
  · change IsPPTOn (encProd encUnary encBits) (encProd (encProd encBool encBool) encBits)
      (fun p => (E.modLinkAdversary coins depth capacity test).choose p.1 p.2)
    have hchoose : IsPPTOn
        (encProd (encProd (encProd encUnary encBits) encUnary) encUnary)
        (encProd (encProd encBool encBool) encBits)
        (fun p : ((ℕ × List Bool) × ℕ) × ℕ => E.chooseLinkAt p.1.1.1
          (depth p.1.1.1 - p.1.2 - 1) p.1.2 p.2 p.1.1.2) := by
      apply isPPTOn_chooseLinkAt hkeyGen <;> fun_prop
    dsimp only [modLinkAdversary]
    ppt
  · exact isPPTOn_guessLink hencrypt htest (by fun_prop) (by fun_prop) (by fun_prop)

private noncomputable def linkRunAt
    (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (bit : Bool) (n i j : ℕ) : Game :=
  if i < depth n then
    if j < capacity n then
      ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.linkAdversaryAt (fun _ => depth n - i - 1) (fun _ => i) (fun _ => j) test) bit n)
    else PMF.pure false
  else PMF.pure false

/-- In each challenge world `bit`, the encryption game of `modLinkAdversary` is within
`((depth n + capacity n : ℕ) : ℝ≥0) / 2 ^ (coins n)` of `exactLinkAdversary`. -/
theorem advantage_exactLinkAdversary_modLinkAdversary_le
    (coins depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary depth capacity test) bit n))
      (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.modLinkAdversary coins depth capacity test) bit n)) ≤
      ((depth n + capacity n : ℕ) : ℝ≥0) / 2 ^ (coins n) := by
  have hmod :
      ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.modLinkAdversary coins depth capacity test) bit n) =
      (ProbComp.eval (sampleModIndex (coins n) (depth n))).bind fun i =>
        (ProbComp.eval (sampleModIndex (coins n) (capacity n))).bind fun j =>
          E.linkRunAt depth capacity test bit n i j := by
    simp only [Encryption.game, Encryption.gameOn, modLinkAdversary, linkRunAt, linkAdversaryAt,
      ↓reduceIte, bind_assoc, ProbComp.eval_bind]
    peel_binds i j
    by_cases hi : i < depth n <;> by_cases hj : j < capacity n <;>
      simp only [hi, hj, ↓reduceIte, rejectLinkChoice, ProbComp.eval_pure, PMF.pure_bind,
        guessLink_reject, PMF.bind_const]
  by_cases hpos : 0 < depth n ∧ 0 < capacity n
  · have : NeZero (depth n) := ⟨hpos.1.ne'⟩
    have : NeZero (capacity n) := ⟨hpos.2.ne'⟩
    rw [sampleModIndex_eq_sampleModNat (coins n) hpos.1,
      sampleModIndex_eq_sampleModNat (coins n) hpos.2] at hmod
    have hexact :
        ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (E.exactLinkAdversary depth capacity test) bit n) =
        (PMF.uniformOfFintype (Fin (depth n))).bind fun i =>
          (PMF.uniformOfFintype (Fin (capacity n))).bind fun j =>
            E.linkRunAt depth capacity test bit n i.val j.val := by
      simp only [Encryption.game, Encryption.gameOn, exactLinkAdversary, linkRunAt,
        linkAdversaryAt, dite_eq_left_of_eq_true (eq_true hpos), ↓reduceIte, bind_assoc,
        ProbComp.eval_bind, ProbComp.eval_uniform]
      peel_binds i j
      simp only [i.isLt, j.isLt, ↓reduceIte]
    rw [hexact, hmod, Game.advantage_comm]
    exact Game.advantage_bind_sampleModNat_fin_fin_le (coins n) (depth n) (capacity n)
      (E.linkRunAt depth capacity test bit n)
  · have hrun (i j : ℕ) : E.linkRunAt depth capacity test bit n i j = PMF.pure false := by
      dsimp only [linkRunAt]
      split_ifs <;> first | rfl | omega
    rw [hmod]
    simp only [Encryption.game, Encryption.gameOn, exactLinkAdversary,
      dite_eq_right_of_eq_false (eq_false hpos), ↓reduceIte, rejectLinkChoice, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, guessLink_reject, hrun, PMF.bind_const,
      Game.advantage_self, zero_le]

/-- Concrete key-chain hybrid advantage bound via the strict-PPT `modLinkAdversary` reduction:
when every base secret key in the support of `E.keyGen n` has the same length
`width ≤ capacity n`, the key-chain advantage is at most `(depth n : ℝ≥0) * capacity n` times the
sum of `modLinkAdversary`'s base advantage and the modular-sampling statistical tail
`2 * (depth n + capacity n) / 2 ^ (coins n)`. -/
theorem publicKeyChainHybrid_advantage_le_modLinkAdversary
    (coins depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    Game.advantage
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) (depth n) >>= test n))
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) 0 >>= test n)) ≤
    (depth n : ℝ≥0) * capacity n *
      (Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (E.modLinkAdversary coins depth capacity test)) n +
        2 * ((depth n + capacity n : ℕ) : ℝ≥0) / 2 ^ (coins n)) := by
  rw [E.publicKeyChainHybrid_advantage_exactLinkAdversary depth capacity test n width
    hwidth hcapacity]
  exact mul_le_mul_of_nonneg_left
    ((Game.advantage_four_hop_le
        (E.advantage_exactLinkAdversary_modLinkAdversary_le coins depth capacity test false n)
        (E.advantage_exactLinkAdversary_modLinkAdversary_le coins depth capacity test true n)
      ).trans_eq (by ring))
    zero_le

/-- All-event statistical closeness (`CloseTo`) between `exactLinkAdversary` and the certified
strict-PPT `modLinkAdversary` in each challenge world `bit`. -/
theorem closeTo_exactLinkAdversary_modLinkAdversary
    (coins depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (bit : Bool) (n : ℕ) :
    CloseTo
      (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary depth capacity test) bit n))
      (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.modLinkAdversary coins depth capacity test) bit n))
      ((((depth n + capacity n : ℕ) : ℝ≥0) / 2 ^ (coins n) : ℝ≥0) : ℝ≥0∞) :=
  Game.closeTo_iff_advantage_le.mpr
    (E.advantage_exactLinkAdversary_modLinkAdversary_le coins depth capacity test bit n)

/-- Asymptotic key-chain hybrid security via the strict-PPT `sampleModNat` reduction
`modLinkAdversary` with `2 * n` coins per index draw. -/
theorem negligible_publicKeyChainHybrid_mod {E : Scheme}
    (hsecure : Encryption.INDCPA E.keyGen E.encrypt)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    {width depth : ℕ → ℕ}
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support →
      keys.2.length = width n)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    {test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool}
    (htest : IsPPTOn
      (encProd encUnary (encProd (encList encBits) (encList (encList encBits)))) encBool
      (fun p => test p.1 p.2)) :
    Negligible (fun n => Game.advantage
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) (depth n) >>= test n))
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) 0 >>= test n))) := by
  obtain ⟨c, d, hcap_cpt, hbound⟩ := Encryption.exists_keyLength_bound hkeyGen
  let cap := fun n => c * (n + 1) ^ d
  have hwidth_le (n : ℕ) : width n ≤ cap n := by
    obtain ⟨keys, hkeys⟩ := (ProbComp.eval (E.keyGen n)).support_nonempty
    exact (Nat.le_add_left _ _).trans (hwidth n keys hkeys ▸ hbound n keys hkeys)
  have hmod := hsecure _ (isPPT_modLinkAdversary hkeyGen hencrypt htest
    (coins := fun n => 2 * n) (by fun_prop) hdepth hcap_cpt)
  have hpd : PolynomiallyBounded depth := hdepth.polynomiallyBounded
  have hpc : PolynomiallyBounded cap := hcap_cpt.polynomiallyBounded
  have htail_poly : PolynomiallyBounded (fun n => 2 * (depth n + cap n)) := by fun_prop
  have htail : Negligible (fun n =>
      2 * ((depth n + cap n : ℕ) : ℝ≥0) / 2 ^ (2 * n)) := by
    refine negligible_of_le (PolynomiallyBounded.negligible_div_two_pow htail_poly) fun n => ?_
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_left zero_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega : n ≤ 2 * n))
  refine negligible_of_le ((hmod.add htail).polynomiallyBounded_mul (hpd.mul hpc)) fun n => ?_
  change Game.advantage _ _ ≤
    ((depth n * cap n : ℕ) : ℝ≥0) * (Encryption.advantage _ n +
      2 * ((depth n + cap n : ℕ) : ℝ≥0) / 2 ^ (2 * n))
  rw [Nat.cast_mul]
  exact E.publicKeyChainHybrid_advantage_le_modLinkAdversary (fun n => 2 * n) depth cap test n
    (width n) (hwidth n) (hwidth_le n)

/-! ### Explicit bit-length bound for active saved link states -/

/-- Upper bound on the bit length of `activeLinkState before predecessor challengePk after bitIndex`
when `before.length + after.length + 1 = depth`, every key pair `(pk, sk)` has
`pk.length ≤ pkBound` and `sk.length ≤ width`, `challengePk.length ≤ pkBound`, and
`bitIndex ≤ width`. -/
def linkStateLengthBound (depth width pkBound : ℕ) : ℕ :=
  let keyPairLen := 2 * pkBound + 1 + width
  3 + 4 * ((depth - 1) * (2 * keyPairLen + 1) + 1) + 4 * keyPairLen + 2 * pkBound + width

/-- Every active reduction state `activeLinkState before predecessor challengePk after bitIndex`
with `before.length + after.length + 1 ≤ depth`, base keys bounded by `(pkBound, width)`, and
`bitIndex ≤ width` has encoded bit length at most `linkStateLengthBound depth width pkBound`. -/
theorem length_activeLinkState_le (depth width pkBound : ℕ)
    (before : List (List Bool × List Bool)) (predecessor : List Bool × List Bool)
    (challengePk : List Bool) (after : List (List Bool × List Bool)) (bitIndex : ℕ)
    (hcount : before.length + after.length + 1 ≤ depth)
    (hbefore : ∀ k ∈ before, k.1.length ≤ pkBound ∧ k.2.length ≤ width)
    (hpred : predecessor.1.length ≤ pkBound ∧ predecessor.2.length ≤ width)
    (hpk : challengePk.length ≤ pkBound)
    (hafter : ∀ k ∈ after, k.1.length ≤ pkBound ∧ k.2.length ≤ width)
    (hbit : bitIndex ≤ width) :
    (activeLinkState before predecessor challengePk after bitIndex).length ≤
      linkStateLengthBound depth width pkBound := by
  let keyPairLen := 2 * pkBound + 1 + width
  have hlist (xs : List (List Bool × List Bool))
      (hxs : ∀ k ∈ xs, k.1.length ≤ pkBound ∧ k.2.length ≤ width) :
      (encList (encProd encBits encBits) xs).length ≤ xs.length * (2 * keyPairLen + 1) :=
    Turing.MultiTapeTM.length_encList_le _ xs fun k hk => by
      have := hxs k hk
      enc_len [keyPairLen]
  have hbefore_len := hlist before hbefore
  have hafter_len := hlist after hafter
  have hsum_lists :
      before.length * (2 * keyPairLen + 1) + after.length * (2 * keyPairLen + 1) ≤
        (depth - 1) * (2 * keyPairLen + 1) :=
    Nat.add_mul .. ▸ Nat.mul_le_mul_right _ (by omega)
  dsimp only [keyPairLen] at hbefore_len hafter_len hsum_lists
  obtain ⟨hpred1, hpred2⟩ := hpred
  simp only [activeLinkState, encLinkState, length_encProd, encBool_apply, List.length_singleton,
    encBits_apply, encUnary_apply, List.length_replicate, linkStateLengthBound]
  linarith

end Cslib.Crypto.Homomorphic.Scheme

namespace Cslib.Crypto.Homomorphic.Leveled

open ProbComp Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Exact uniform-index leveled reduction and three-hop decomposition -/

/-- Unattenuated three-hop concrete-security bound for the leveled scheme `scheme D budget`:
its IND-CPA advantage is bounded by the sum of the two `exactLinkAdversary` advantages (each
scaled by the exact hybrid count `(2 * budget n) * capacity n`) and the `zeroLinkAdversary`
advantage, with no dyadic rounding factor. -/
theorem advantage_scheme_le_exactLinkAdversary_add_zeroLinkAdversary {E : Scheme}
    {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (budget capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    Encryption.advantage (Encryption.game (scheme D budget).keyGen (scheme D budget).encrypt
      adversary) n ≤
    (2 * budget n : ℝ≥0) * capacity n *
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary (fun n => 2 * budget n) capacity
          (publicKeyGame E adversary false))) n +
    Encryption.advantage (Encryption.game E.keyGen E.encrypt
      (zeroLinkAdversary E (fun n => 2 * budget n) adversary)) n +
    (2 * budget n : ℝ≥0) * capacity n *
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary (fun n => 2 * budget n) capacity
          (publicKeyGame E adversary true))) n := by
  dsimp only [scheme]
  rw [Encryption.advantage, eval_game_keyGen E budget adversary false n,
    eval_game_keyGen E budget adversary true n]
  have h1 := E.publicKeyChainHybrid_advantage_exactLinkAdversary (fun n => 2 * budget n) capacity
    (publicKeyGame E adversary false) n width hwidth hcapacity
  have h2 := E.publicKeyChainHybrid_advantage_exactLinkAdversary (fun n => 2 * budget n) capacity
    (publicKeyGame E adversary true) n width hwidth hcapacity
  have hzFalse := eval_zeroLinkAdversary E (fun n => 2 * budget n) adversary false n width hwidth
  have hzTrue := eval_zeroLinkAdversary E (fun n => 2 * budget n) adversary true n width hwidth
  push_cast at h1 h2
  game_trans
    [ProbComp.eval
       (E.publicKeyChainHybrid n (2 * budget n) 0 >>= publicKeyGame E adversary false n),
     ProbComp.eval
       (E.publicKeyChainHybrid n (2 * budget n) 0 >>= publicKeyGame E adversary true n)]
    using [h1.le, by rw [← hzFalse, ← hzTrue], h2.le]

/-- Unified two-stage base IND-CPA reduction for the leveled construction that samples the hop
selector uniformly from `Fin 3`, the reverse link coordinate uniformly from `Fin (depth n)`, and
the secret-bit coordinate uniformly from `Fin (capacity n)` when `0 < depth n ∧ 0 < capacity n`,
eliminating the `dyadicSize` rounding factor of `leveledAdversary`. No strict-PPT certificate is
proved for it; `modLeveledAdversary` is the certified counterpart, and
`advantage_exactLeveledAdversary_modLeveledAdversary_le` compares the two. -/
noncomputable def exactLeveledAdversary (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) : Encryption.Adversary where
  choose n challengePk :=
    if h : 0 < depth n ∧ 0 < capacity n then
      have : NeZero (depth n) := ⟨h.1.ne'⟩
      have : NeZero (capacity n) := ⟨h.2.ne'⟩
      do
        let hop ← ProbComp.uniform (Fin 3)
        if hop.val = 0 then
          tagLeveledChoice false false <$>
            (E.exactLinkAdversary depth capacity (publicKeyGame E adversary false)).choose n
              challengePk
        else if hop.val = 1 then
          (tagLeveledChoice false true ∘ swapLeveledChoice) <$>
            (E.exactLinkAdversary depth capacity (publicKeyGame E adversary true)).choose n
              challengePk
        else
          let reverseIndex ← ProbComp.uniform (Fin (depth n))
          let bitIndex ← ProbComp.uniform (Fin (capacity n))
          if reverseIndex.val = 0 then
            if bitIndex.val = 0 then
              tagLeveledChoice true false <$>
                (zeroLinkAdversary E depth adversary).choose n challengePk
            else pure rejectLeveledChoice
          else pure rejectLeveledChoice
    else
      tagLeveledChoice true false <$>
        (zeroLinkAdversary E depth adversary).choose n challengePk
  guess := (leveledAdversary E depth capacity adversary).guess

private theorem eval_exactLeveled_hop_zero (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    ProbComp.eval (do
      let keys ← E.keyGen n
      let choice ← tagLeveledChoice false false <$>
        (E.exactLinkAdversary depth capacity (publicKeyGame E adversary false)).choose n keys.1
      let ciphertext ← E.encrypt n keys.1 (if bit then choice.1.2 else choice.1.1)
      (leveledAdversary E depth capacity adversary).guess n choice.2 ciphertext) =
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.exactLinkAdversary depth capacity (publicKeyGame E adversary false)) bit n) := by
  simp [Encryption.game, Encryption.gameOn, leveledAdversary, Scheme.exactLinkAdversary,
    Scheme.linkAdversary, tagLeveledChoice, ProbComp.eval_bind, Function.comp_def]

private theorem eval_exactLeveled_hop_one (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    ProbComp.eval (do
      let keys ← E.keyGen n
      let choice ← (tagLeveledChoice false true ∘ swapLeveledChoice) <$>
        (E.exactLinkAdversary depth capacity (publicKeyGame E adversary true)).choose n keys.1
      let ciphertext ← E.encrypt n keys.1 (if bit then choice.1.2 else choice.1.1)
      (leveledAdversary E depth capacity adversary).guess n choice.2 ciphertext) =
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.exactLinkAdversary depth capacity (publicKeyGame E adversary true)) (!bit) n) := by
  cases bit <;> simp [Encryption.game, Encryption.gameOn, leveledAdversary,
    Scheme.exactLinkAdversary, Scheme.linkAdversary, tagLeveledChoice, swapLeveledChoice,
    ProbComp.eval_bind, Function.comp_def]

private theorem eval_modLeveled_hop_zero (E : Scheme) (coins depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    ProbComp.eval (do
      let keys ← E.keyGen n
      let choice ← tagLeveledChoice false false <$>
        (E.modLinkAdversary coins depth capacity (publicKeyGame E adversary false)).choose n keys.1
      let ciphertext ← E.encrypt n keys.1 (if bit then choice.1.2 else choice.1.1)
      (leveledAdversary E depth capacity adversary).guess n choice.2 ciphertext) =
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.modLinkAdversary coins depth capacity (publicKeyGame E adversary false)) bit n) := by
  simp [Encryption.game, Encryption.gameOn, leveledAdversary, Scheme.modLinkAdversary,
    Scheme.linkAdversary, tagLeveledChoice, ProbComp.eval_bind, Function.comp_def]

private theorem eval_modLeveled_hop_one (E : Scheme) (coins depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    ProbComp.eval (do
      let keys ← E.keyGen n
      let choice ← (tagLeveledChoice false true ∘ swapLeveledChoice) <$>
        (E.modLinkAdversary coins depth capacity (publicKeyGame E adversary true)).choose n keys.1
      let ciphertext ← E.encrypt n keys.1 (if bit then choice.1.2 else choice.1.1)
      (leveledAdversary E depth capacity adversary).guess n choice.2 ciphertext) =
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.modLinkAdversary coins depth capacity (publicKeyGame E adversary true)) (!bit) n) := by
  cases bit <;> simp [Encryption.game, Encryption.gameOn, leveledAdversary,
    Scheme.modLinkAdversary, Scheme.linkAdversary, tagLeveledChoice, swapLeveledChoice,
    ProbComp.eval_bind, Function.comp_def]

private theorem eval_leveled_hop_two (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n i j : ℕ) :
    ProbComp.eval (do
      let keys ← E.keyGen n
      let choice ←
        (if i = 0 then
          if j = 0 then
            tagLeveledChoice true false <$>
              (zeroLinkAdversary E depth adversary).choose n keys.1
          else pure rejectLeveledChoice
        else pure rejectLeveledChoice : ProbComp ((Bool × Bool) × List Bool))
      let ciphertext ← E.encrypt n keys.1 (if bit then choice.1.2 else choice.1.1)
      (leveledAdversary E depth capacity adversary).guess n choice.2 ciphertext) =
    if i = 0 then
      if j = 0 then
        ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (zeroLinkAdversary E depth adversary) bit n)
      else PMF.pure false
    else PMF.pure false := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [Encryption.game, Encryption.gameOn, hi, hj, leveledAdversary, tagLeveledChoice,
      rejectLeveledChoice, ProbComp.eval_bind, ← PMF.bind_pure_comp, PMF.bind_const,
      Function.comp_def]

/-- Exact distributional decomposition of `exactLeveledAdversary` when `0 < depth n` and
`0 < capacity n`. -/
theorem eval_exactLeveledAdversary (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ)
    [NeZero (depth n)] [NeZero (capacity n)] :
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (exactLeveledAdversary E depth capacity adversary) bit n) =
    (PMF.uniformOfFintype (Fin 3)).bind fun hop =>
      if hop.val = 0 then
        ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (E.exactLinkAdversary depth capacity (publicKeyGame E adversary false)) bit n)
      else if hop.val = 1 then
        ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (E.exactLinkAdversary depth capacity (publicKeyGame E adversary true)) (!bit) n)
      else
        (PMF.uniformOfFintype (Fin (depth n))).bind fun i =>
          (PMF.uniformOfFintype (Fin (capacity n))).bind fun j =>
            if i.val = 0 then
              if j.val = 0 then
                ProbComp.eval (Encryption.game E.keyGen E.encrypt
                  (zeroLinkAdversary E depth adversary) bit n)
              else PMF.pure false
            else PMF.pure false := by
  have hpos : 0 < depth n ∧ 0 < capacity n := ⟨NeZero.pos (depth n), NeZero.pos (capacity n)⟩
  simp only [Encryption.game, Encryption.gameOn, exactLeveledAdversary,
    dite_eq_left_of_eq_true (eq_true hpos), ↓reduceIte, bind_assoc, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  peel_binds hop
  by_cases h0 : hop.val = 0
  · simpa only [h0, ↓reduceIte, Encryption.game, Encryption.gameOn, ProbComp.eval_bind] using
      eval_exactLeveled_hop_zero E depth capacity adversary bit n
  · by_cases h1 : hop.val = 1
    · simpa only [h1, one_ne_zero, ↓reduceIte, Encryption.game, Encryption.gameOn,
        ProbComp.eval_bind] using eval_exactLeveled_hop_one E depth capacity adversary bit n
    · simp only [h0, h1, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind]
      peel_binds i j
      simpa only [Encryption.game, Encryption.gameOn, ↓reduceIte, ProbComp.eval_bind] using
        eval_leveled_hop_two E depth capacity adversary bit n i.val j.val

private theorem succProbability_uniform_fin_zero (M : ℕ) [NeZero M] (game : Game) :
    (M : ℝ) *
      Game.succProbability ((PMF.uniformOfFintype (Fin M)).bind fun i : Fin M =>
        if i.val = 0 then game else PMF.pure false) =
      Game.succProbability game := by
  let z : Fin M := ⟨0, NeZero.pos M⟩
  have hiff (i : Fin M) : i.val = 0 ↔ i = z := ⟨fun hi => Fin.ext hi, fun hi => hi ▸ rfl⟩
  rw [Game.succProbability_uniform]
  simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, Fintype.card_fin, hiff]
  rw [Finset.sum_eq_single z (fun b _ hb => by simp [hb, Game.succProbability])
    (fun hz => absurd (Finset.mem_univ z) hz)]
  simp [mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne M : (M : ℝ) ≠ 0)]

/-- Scaled acceptance probability of `exactLeveledAdversary` when `0 < depth n` and
`0 < capacity n`. -/
theorem succProbability_exactLeveledAdversary (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ)
    (hdepth : 0 < depth n) (hcapacity_pos : 0 < capacity n) :
    3 * (depth n : ℝ) * capacity n *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (exactLeveledAdversary E depth capacity adversary) bit n)) =
    (depth n : ℝ) * capacity n *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary depth capacity (publicKeyGame E adversary false)) bit n)) +
    (depth n : ℝ) * capacity n *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.exactLinkAdversary depth capacity (publicKeyGame E adversary true)) (!bit) n)) +
    Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (zeroLinkAdversary E depth adversary) bit n)) := by
  have : NeZero (depth n) := ⟨hdepth.ne'⟩
  have : NeZero (capacity n) := ⟨hcapacity_pos.ne'⟩
  rw [eval_exactLeveledAdversary E depth capacity adversary bit n, Game.succProbability_uniform]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat,
    Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_three, Fin.isValue, Fin.val_zero, ↓reduceIte,
    Fin.val_one, one_ne_zero, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  have hite (i : Fin (depth n)) :
      ((PMF.uniformOfFintype (Fin (capacity n))).bind fun j : Fin (capacity n) =>
        if i.val = 0 then
          if j.val = 0 then ProbComp.eval (Encryption.game E.keyGen E.encrypt
            (zeroLinkAdversary E depth adversary) bit n) else PMF.pure false
        else PMF.pure false) =
      if i.val = 0 then (PMF.uniformOfFintype (Fin (capacity n))).bind fun j : Fin (capacity n) =>
        if j.val = 0 then ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (zeroLinkAdversary E depth adversary) bit n) else PMF.pure false
      else PMF.pure false := by
    by_cases hi : i.val = 0 <;> simp [hi, PMF.bind_const]
  simp_rw [hite]
  have hlink := succProbability_uniform_fin_zero (depth n)
    ((PMF.uniformOfFintype (Fin (capacity n))).bind fun j : Fin (capacity n) =>
      if j.val = 0 then
        ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (zeroLinkAdversary E depth adversary) bit n)
      else PMF.pure false)
  have hbit := succProbability_uniform_fin_zero (capacity n)
    (ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (zeroLinkAdversary E depth adversary) bit n))
  linear_combination (capacity n : ℝ) * hlink + hbit

/-- Signed chosen-message gap of the leveled scheme in terms of `exactLeveledAdversary` when
`0 < budget n`, `0 < capacity n`, and every base secret key in the support of `E.keyGen n` has
the same length `width ≤ capacity n`, with exact factor `3 * (2 * budget n : ℝ) * capacity n`
([Gentry2009], Section 2, Theorem 4, p. 171, up to a constant factor in the loss;
the running-time clause is not formalized). -/
theorem gap_exactLeveledAdversary (E : Scheme) (budget capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (n width : ℕ)
    (hbudget_pos : 0 < budget n) (hcapacity_pos : 0 < capacity n)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    (Game.succProbability (ProbComp.eval
      (Encryption.game (fun n => keyGen E n (budget n)) (encrypt E) adversary false n)) : ℝ) -
      Game.succProbability (ProbComp.eval
        (Encryption.game (fun n => keyGen E n (budget n)) (encrypt E) adversary true n)) =
    3 * (2 * budget n : ℝ) * capacity n *
      (Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (exactLeveledAdversary E (fun n => 2 * budget n) capacity adversary) false n)) -
        Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (exactLeveledAdversary E (fun n => 2 * budget n) capacity adversary) true n))) := by
  rw [eval_game_keyGen E budget adversary false n, eval_game_keyGen E budget adversary true n]
  have hlink (b : Bool) := E.publicKeyChainHybrid_gap_exactLinkAdversary (fun n => 2 * budget n)
    capacity (publicKeyGame E adversary b) n width hwidth hcapacity
  have hlev (b : Bool) := succProbability_exactLeveledAdversary E (fun n => 2 * budget n) capacity
    adversary b n (Nat.mul_pos zero_lt_two hbudget_pos) hcapacity_pos
  simp only [Bool.forall_bool, Bool.not_false, Bool.not_true, Nat.cast_mul, Nat.cast_ofNat,
    eval_zeroLinkAdversary E (fun n => 2 * budget n) adversary _ n width hwidth] at hlink hlev
  linarith

/-- Exact unsigned concrete-security identity for the depth-budgeted scheme `scheme D budget` via
`exactLeveledAdversary` ([Gentry2009], Section 2, Theorem 4, p. 171, up to a constant factor in
the loss; the running-time clause is not formalized): when `0 < budget n`, `0 < capacity n`, and
every base secret key in the support of `E.keyGen n` has the same length `width ≤ capacity n`,
the advantage equals `3 * (2 * budget n : ℝ≥0) * capacity n` times the base advantage of
`exactLeveledAdversary`, eliminating the `dyadicSize` rounding factor of
`advantage_scheme_eq_leveledAdversary`. -/
theorem advantage_scheme_eq_exactLeveledAdversary {E : Scheme}
    {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (budget capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (n width : ℕ)
    (hbudget_pos : 0 < budget n) (hcapacity_pos : 0 < capacity n)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    Encryption.advantage (Encryption.game (scheme D budget).keyGen (scheme D budget).encrypt
      adversary) n =
    3 * (2 * budget n : ℝ≥0) * capacity n *
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (exactLeveledAdversary E (fun n => 2 * budget n) capacity adversary)) n := by
  dsimp only [scheme]
  apply NNReal.eq
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, Game.coe_advantage,
    gap_exactLeveledAdversary E budget capacity adversary n width hbudget_pos hcapacity_pos
      hwidth hcapacity,
    abs_mul, abs_of_pos (zero_lt_three (α := ℝ)), abs_of_pos (zero_lt_two (α := ℝ)),
    Nat.abs_cast]

/-- On the fallback branch (`depth n = 0` or `capacity n = 0`), `exactLeveledAdversary` realizes
`zeroLinkAdversary` directly in both challenge worlds. -/
theorem eval_exactLeveledAdversary_fallback (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ)
    (hnot : ¬(0 < depth n ∧ 0 < capacity n)) :
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (exactLeveledAdversary E depth capacity adversary) bit n) =
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (zeroLinkAdversary E depth adversary) bit n) := by
  simp [Encryption.game, Encryption.gameOn, exactLeveledAdversary,
    dite_eq_right_of_eq_false (eq_false hnot), leveledAdversary, tagLeveledChoice,
    ProbComp.eval_bind, Function.comp_def]

/-- Exact per-world acceptance-probability scaling between `exactLeveledAdversary` and the
certified strict-PPT `leveledAdversary`, covering both branches (`0 < depth n ∧ 0 < capacity n`
and the `zeroLinkAdversary` fallback) whenever all supported base secrets fit `capacity n`. -/
theorem succProbability_leveledAdversary_eq_exactLeveledAdversary (E : Scheme)
    (depth capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ)
    (hcap : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length ≤ capacity n) :
    (if 0 < depth n ∧ 0 < capacity n then 3 * (depth n : ℝ≥0) * capacity n else 1) *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (exactLeveledAdversary E depth capacity adversary) bit n)) =
    4 * (dyadicSize (depth n) : ℝ≥0) * dyadicSize (capacity n) *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (leveledAdversary E depth capacity adversary) bit n)) := by
  apply NNReal.eq
  have hlf := congrArg ((↑) : ℝ≥0 → ℝ)
    (E.succProbability_linkAdversary_eq_exactLinkAdversary depth capacity
      (publicKeyGame E adversary false) bit n hcap)
  have hlt := congrArg ((↑) : ℝ≥0 → ℝ)
    (E.succProbability_linkAdversary_eq_exactLinkAdversary depth capacity
      (publicKeyGame E adversary true) (!bit) n hcap)
  have hlev := succProbability_leveledAdversary E depth capacity adversary bit n
  simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] at hlf hlt ⊢
  by_cases hpos : 0 < depth n ∧ 0 < capacity n
  · have hex := succProbability_exactLeveledAdversary E depth capacity adversary bit n hpos.1 hpos.2
    simp only [hpos, and_self, ↓reduceIte, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast]
    linarith
  · have hzero : (depth n : ℝ) * capacity n = 0 := by
      rcases not_and_or.mp hpos with hz | hz <;> simp [Nat.eq_zero_of_not_pos hz]
    simp only [hpos, ↓reduceIte, NNReal.coe_one, one_mul,
      eval_exactLeveledAdversary_fallback E depth capacity adversary bit n hpos]
    rw [hzero, zero_mul] at hlf hlt
    linarith

private theorem succProbability_two_coin_gate (select : Bool → Bool → Bool) (g : Game) :
    Game.succProbability ((PMF.uniformOfFintype Bool).bind fun a =>
      (PMF.uniformOfFintype Bool).bind fun b =>
        if select a b then g else PMF.pure false) =
      (((if select false false then 1 else 0) + (if select false true then 1 else 0) +
        (if select true false then 1 else 0) + (if select true true then 1 else 0) : ℕ) : ℝ≥0) /
        4 * Game.succProbability g := by
  rw [Game.succProbability_uniform]
  simp_rw [Game.succProbability_uniform, Fintype.card_bool, Fintype.sum_bool]
  cases select false false <;> cases select false true <;>
    cases select true false <;> cases select true true <;>
    simp [Game.succProbability] <;> ring

/-- Exact coin-gated `PMF Bool` identity relating the certified strict-PPT `leveledAdversary` to
`exactLeveledAdversary` in both challenge worlds and both branches (`0 < depth n ∧ 0 < capacity n`
and the zero-link fallback), whenever every supported base secret fits `capacity n`. -/
theorem eval_leveledAdversary_eq_exactLeveledAdversary (E : Scheme)
    (depth capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ)
    (hcap : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length ≤ capacity n) :
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (leveledAdversary E depth capacity adversary) bit n) =
    if 0 < depth n ∧ 0 < capacity n then
      (ProbComp.eval (ProbComp.uniform Bool)).bind fun first =>
        (ProbComp.eval (ProbComp.uniform Bool)).bind fun second =>
          if !(first && second) then
            (ProbComp.eval (sampleDyadicCoin (depth n) (depth n))).bind fun keepLink =>
              (ProbComp.eval (sampleDyadicCoin (capacity n) (capacity n))).bind fun keepBit =>
                if keepLink && keepBit then
                  ProbComp.eval (Encryption.game E.keyGen E.encrypt
                    (exactLeveledAdversary E depth capacity adversary) bit n)
                else PMF.pure false
          else PMF.pure false
    else
      (ProbComp.eval (ProbComp.uniform Bool)).bind fun first =>
        (ProbComp.eval (ProbComp.uniform Bool)).bind fun second =>
          if first && !second then
            (ProbComp.eval (sampleDyadicCoin (depth n) 1)).bind fun keepLink =>
              (ProbComp.eval (sampleDyadicCoin (capacity n) 1)).bind fun keepBit =>
                if keepLink && keepBit then
                  ProbComp.eval (Encryption.game E.keyGen E.encrypt
                    (exactLeveledAdversary E depth capacity adversary) bit n)
                else PMF.pure false
          else PMF.pure false := by
  apply Probability.PMF.ext_bool
  rw [← Game.coe_succProbability_ennreal, ← Game.coe_succProbability_ennreal]
  congr 1
  have hsc := succProbability_leveledAdversary_eq_exactLeveledAdversary
    E depth capacity adversary bit n hcap
  have hd_ne : (dyadicSize (depth n) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (dyadicSize_pos _).ne'
  have hc_ne : (dyadicSize (capacity n) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (dyadicSize_pos _).ne'
  have hden : (4 : ℝ≥0) * dyadicSize (depth n) * dyadicSize (capacity n) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hd_ne) hc_ne
  apply mul_left_cancel₀ hden
  by_cases hpos : 0 < depth n ∧ 0 < capacity n
  · simp only [hpos, and_self, ↓reduceIte, ProbComp.eval_uniform] at hsc ⊢
    rw [succProbability_two_coin_gate (fun a b => !(a && b)),
      Scheme.succProbability_dyadic_gate _ _ _ _ (lt_dyadicSize _).le (lt_dyadicSize _).le, ← hsc]
    apply NNReal.eq
    push_cast
    have hd_r : (dyadicSize (depth n) : ℝ) ≠ 0 := by exact_mod_cast (dyadicSize_pos _).ne'
    have hc_r : (dyadicSize (capacity n) : ℝ) ≠ 0 := by exact_mod_cast (dyadicSize_pos _).ne'
    field_simp [hd_r, hc_r]
    norm_num [mul_comm, mul_assoc, mul_left_comm]
  · have h1 : 1 ≤ dyadicSize (depth n) := (by decide : 1 ≤ 2).trans (two_le_dyadicSize _)
    have h2 : 1 ≤ dyadicSize (capacity n) := (by decide : 1 ≤ 2).trans (two_le_dyadicSize _)
    simp only [hpos, ↓reduceIte, one_mul, ProbComp.eval_uniform] at hsc ⊢
    rw [succProbability_two_coin_gate (fun a b => a && !b),
      Scheme.succProbability_dyadic_gate _ _ _ _ h1 h2, ← hsc]
    apply NNReal.eq; push_cast
    field_simp [NNReal.coe_ne_zero.mpr hd_ne, NNReal.coe_ne_zero.mpr hc_ne]
    norm_num

/-- Exact unsigned advantage scaling identity between `exactLeveledAdversary` and the certified
strict-PPT `leveledAdversary`, covering both branches whenever all supported base secrets fit
`capacity n`. -/
theorem advantage_leveledAdversary_eq_exactLeveledAdversary (E : Scheme)
    (depth capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (n : ℕ)
    (hcap : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length ≤ capacity n) :
    (if 0 < depth n ∧ 0 < capacity n then 3 * (depth n : ℝ≥0) * capacity n else 1) *
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (exactLeveledAdversary E depth capacity adversary)) n =
    4 * (dyadicSize (depth n) : ℝ≥0) * dyadicSize (capacity n) *
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (leveledAdversary E depth capacity adversary)) n := by
  apply NNReal.eq
  have hf := congrArg ((↑) : ℝ≥0 → ℝ)
    (succProbability_leveledAdversary_eq_exactLeveledAdversary
      E depth capacity adversary false n hcap)
  have ht := congrArg ((↑) : ℝ≥0 → ℝ)
    (succProbability_leveledAdversary_eq_exactLeveledAdversary
      E depth capacity adversary true n hcap)
  set w : ℝ≥0 := if 0 < depth n ∧ 0 < capacity n then 3 * (depth n : ℝ≥0) * capacity n else 1
  set d : ℝ≥0 := 4 * (dyadicSize (depth n) : ℝ≥0) * dyadicSize (capacity n)
  simp only [NNReal.coe_mul] at hf ht ⊢
  rw [Game.coe_advantage, Game.coe_advantage,
    ← abs_of_nonneg (NNReal.coe_nonneg w), ← abs_of_nonneg (NNReal.coe_nonneg d),
    ← abs_mul, ← abs_mul]
  exact congrArg abs (by linarith)

/-- Asymptotic IND-CPA security of the depth-budgeted scheme `scheme D budget` proved directly via
the unified strict-PPT dyadic reduction `leveledAdversary` (`isPPT_leveledAdversary`). -/
theorem indCPA_scheme_leveled {E : Scheme}
    (hsecure : Encryption.INDCPA E.keyGen E.encrypt)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    {width budget secretWidth ciphertextWidth : ℕ → ℕ}
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (hbudget : ComputableInPolyTime budget encUnary encUnary)
    (D : DecryptionCircuits E secretWidth ciphertextWidth) :
    Encryption.INDCPA (scheme D budget).keyGen (scheme D budget).encrypt := by
  intro adversary hadversary
  obtain ⟨c, d, hcap_cpt, hbound⟩ := Encryption.exists_keyLength_bound hkeyGen
  let cap := fun n => c * (n + 1) ^ d
  have hwidth_le (n : ℕ) : width n ≤ cap n := by
    obtain ⟨keys, hkeys⟩ := (ProbComp.eval (E.keyGen n)).support_nonempty
    exact (Nat.le_add_left _ _).trans (hwidth n keys hkeys ▸ hbound n keys hkeys)
  have hdepth : ComputableInPolyTime (fun n => 2 * budget n) encUnary encUnary := by fun_prop
  have hneg := hsecure _ (isPPT_leveledAdversary hencrypt hadversary hkeyGen hdepth hcap_cpt)
  have hb_pb : PolynomiallyBounded (fun n => 16 * (2 * budget n + 1) * (cap n + 1)) := by
    have := hbudget.polynomiallyBounded
    have := hcap_cpt.polynomiallyBounded
    fun_prop
  refine negligible_of_le (hneg.polynomiallyBounded_mul hb_pb) fun n => ?_
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
    advantage_scheme_le_mul_leveledAdversary D budget cap adversary n (width n) (hwidth n)
      (hwidth_le n)

/-! ### Strict-PPT `sampleModNat` leveled reduction and statistical-tail bound -/

/-- Strict-PPT unified two-stage base IND-CPA reduction for the leveled construction that samples
the three-way hop selector via `ProbComp.sampleModIndex (coins n) 3`, delegating hops `0` and `1` to
`E.modLinkAdversary` and hop `2` to `zeroLinkAdversary` weighted by
`ProbComp.sampleModIndex (coins n) (depth n)` and
`ProbComp.sampleModIndex (coins n) (capacity n)` when `0 < depth n ∧ 0 < capacity n` (falling back
to `zeroLinkAdversary` when `depth n = 0` or `capacity n = 0`). -/
noncomputable def modLeveledAdversary (E : Scheme) (coins depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) : Encryption.Adversary where
  choose n challengePk :=
    if 0 < depth n ∧ 0 < capacity n then
      do
        let hop ← ProbComp.sampleModIndex (coins n) 3
        if hop = 0 then
          tagLeveledChoice false false <$>
            (E.modLinkAdversary coins depth capacity (publicKeyGame E adversary false)).choose n
              challengePk
        else if hop = 1 then
          (tagLeveledChoice false true ∘ swapLeveledChoice) <$>
            (E.modLinkAdversary coins depth capacity (publicKeyGame E adversary true)).choose n
              challengePk
        else
          let reverseIndex ← ProbComp.sampleModIndex (coins n) (depth n)
          let bitIndex ← ProbComp.sampleModIndex (coins n) (capacity n)
          if reverseIndex = 0 then
            if bitIndex = 0 then
              tagLeveledChoice true false <$>
                (zeroLinkAdversary E depth adversary).choose n challengePk
            else pure rejectLeveledChoice
          else pure rejectLeveledChoice
    else
      tagLeveledChoice true false <$>
        (zeroLinkAdversary E depth adversary).choose n challengePk
  guess := (leveledAdversary E depth capacity adversary).guess

/-- `modLeveledAdversary` is uniform strict PPT whenever the base scheme, adversary, coin count,
depth, and capacity are. -/
theorem isPPT_modLeveledAdversary {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    {adversary : Encryption.Adversary} (hadversary : adversary.IsPPT)
    {coins depth capacity : ℕ → ℕ}
    (hcoins : ComputableInPolyTime coins encUnary encUnary)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    (modLeveledAdversary E coins depth capacity adversary).IsPPT := by
  have htag := computableInPolyTime_tagLeveledChoice
  have hzero := isPPT_zeroLinkAdversary hencrypt hadversary hkeyGen hdepth
  have hlinkFalse := Scheme.isPPT_modLinkAdversary hkeyGen hencrypt
    (isPPTOn_publicKeyGame hencrypt hadversary false) hcoins hdepth hcapacity
  have hlinkTrue := Scheme.isPPT_modLinkAdversary hkeyGen hencrypt
    (isPPTOn_publicKeyGame hencrypt hadversary true) hcoins hdepth hcapacity
  constructor
  · change IsPPTOn (encProd encUnary encBits) (encProd (encProd encBool encBool) encBits)
      (fun p => (modLeveledAdversary E coins depth capacity adversary).choose p.1 p.2)
    dsimp only [modLeveledAdversary]
    apply IsPPTOn.ite (by polytime)
    · apply (Probability.isPPTOn_sampleModIndex
        (hcoins.comp (by fun_prop)) (ComputableInPolyTime.const 3)).bind_with
      apply IsPPTOn.ite (by polytime)
      · exact (hlinkFalse.choose.on.preprocess (by fun_prop)).map (htag false false)
      · apply IsPPTOn.ite (by polytime)
        · exact (hlinkTrue.choose.on.preprocess (by fun_prop)).map
            ((htag false true).comp computableInPolyTime_swapLeveledChoice)
        · apply (Probability.isPPTOn_sampleModIndex
            (hcoins.comp (by fun_prop)) (hdepth.comp (by fun_prop))).bind_with
          apply (Probability.isPPTOn_sampleModIndex
            (hcoins.comp (by fun_prop)) (hcapacity.comp (by fun_prop))).bind_with
          apply IsPPTOn.ite (by polytime)
          · apply IsPPTOn.ite (by polytime)
            · exact (hzero.choose.on.preprocess (by fun_prop)).map (htag true false)
            · exact (ComputableInPolyTime.const rejectLeveledChoice).isPPTOn
          · exact (ComputableInPolyTime.const rejectLeveledChoice).isPPTOn
    · exact hzero.choose.on.map (htag true false)
  · exact (isPPT_leveledAdversary hencrypt hadversary hkeyGen hdepth hcapacity).guess

/-- Specialization of `isPPT_modLeveledAdversary` to `2 * n` coins per modular index sample. -/
theorem isPPT_modLeveledAdversary_two_mul {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    {adversary : Encryption.Adversary} (hadversary : adversary.IsPPT)
    {depth capacity : ℕ → ℕ}
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    (modLeveledAdversary E (fun n => 2 * n) depth capacity adversary).IsPPT :=
  isPPT_modLeveledAdversary hkeyGen hencrypt hadversary (by fun_prop) hdepth hcapacity

private noncomputable def leveledZeroAt (E : Scheme) (depth : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n i j : ℕ) : Game :=
  if i = 0 then
    if j = 0 then
      ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (zeroLinkAdversary E depth adversary) bit n)
    else PMF.pure false
  else PMF.pure false

private noncomputable def exactLeveledBranch (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ)
    [NeZero (depth n)] [NeZero (capacity n)] (hop : ℕ) : Game :=
  if hop = 0 then
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.exactLinkAdversary depth capacity (publicKeyGame E adversary false)) bit n)
  else if hop = 1 then
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.exactLinkAdversary depth capacity (publicKeyGame E adversary true)) (!bit) n)
  else
    (PMF.uniformOfFintype (Fin (depth n))).bind fun i =>
      (PMF.uniformOfFintype (Fin (capacity n))).bind fun j =>
        leveledZeroAt E depth adversary bit n i.val j.val

private noncomputable def modLeveledBranch (E : Scheme) (coins depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n hop : ℕ) : Game :=
  if hop = 0 then
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.modLinkAdversary coins depth capacity (publicKeyGame E adversary false)) bit n)
  else if hop = 1 then
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.modLinkAdversary coins depth capacity (publicKeyGame E adversary true)) (!bit) n)
  else
    (ProbComp.eval (sampleModNat (coins n) (depth n))).bind fun i =>
      (ProbComp.eval (sampleModNat (coins n) (capacity n))).bind fun j =>
        leveledZeroAt E depth adversary bit n i j

/-- In each challenge world `bit`, the base IND-CPA game of `modLeveledAdversary` is within
`((3 + depth n + capacity n : ℕ) : ℝ≥0) / 2 ^ (coins n)` of `exactLeveledAdversary`. -/
theorem advantage_exactLeveledAdversary_modLeveledAdversary_le (E : Scheme)
    (coins depth capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (exactLeveledAdversary E depth capacity adversary) bit n))
      (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (modLeveledAdversary E coins depth capacity adversary) bit n)) ≤
      ((3 + depth n + capacity n : ℕ) : ℝ≥0) / 2 ^ (coins n) := by
  by_cases hpos : 0 < depth n ∧ 0 < capacity n
  · have : NeZero (depth n) := ⟨hpos.1.ne'⟩
    have : NeZero (capacity n) := ⟨hpos.2.ne'⟩
    have hexact : _ = (PMF.uniformOfFintype (Fin 3)).bind fun hop =>
        exactLeveledBranch E depth capacity adversary bit n hop.val :=
      eval_exactLeveledAdversary E depth capacity adversary bit n
    have hmod :
        ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (modLeveledAdversary E coins depth capacity adversary) bit n) =
        (ProbComp.eval (sampleModNat (coins n) 3)).bind
          (modLeveledBranch E coins depth capacity adversary bit n) := by
      dsimp only [Encryption.game, Encryption.gameOn, modLeveledAdversary]
      simp only [hpos, and_self, ↓reduceIte, ProbComp.sampleModIndex_eq_sampleModNat (coins n)
        (by decide : 0 < 3), ProbComp.sampleModIndex_eq_sampleModNat (coins n) hpos.1,
        ProbComp.sampleModIndex_eq_sampleModNat (coins n) hpos.2, bind_assoc, ProbComp.eval_bind]
      peel_binds hop
      dsimp only [modLeveledBranch, leveledZeroAt]
      by_cases h0 : hop = 0
      · simpa only [h0, ↓reduceIte, Encryption.game, Encryption.gameOn, ProbComp.eval_bind] using
          eval_modLeveled_hop_zero E coins depth capacity adversary bit n
      · by_cases h1 : hop = 1
        · simpa only [h1, one_ne_zero, ↓reduceIte, Encryption.game, Encryption.gameOn,
            ProbComp.eval_bind] using eval_modLeveled_hop_one E coins depth capacity adversary bit n
        · simp only [h0, h1, ↓reduceIte, ProbComp.eval_bind, PMF.bind_bind]
          peel_binds i j
          simpa only [Encryption.game, Encryption.gameOn, ↓reduceIte, ProbComp.eval_bind] using
            eval_leveled_hop_two E depth capacity adversary bit n i j
    rw [hexact, hmod]
    game_trans [(PMF.uniformOfFintype (Fin 3)).bind
      (fun hop => modLeveledBranch E coins depth capacity adversary bit n hop.val)]
    · peel_binds hop
      dsimp only [exactLeveledBranch, modLeveledBranch]
      by_cases h0 : hop.val = 0
      · simp only [h0, ↓reduceIte]
        exact E.advantage_exactLinkAdversary_modLinkAdversary_le coins depth capacity
          (publicKeyGame E adversary false) bit n
      · by_cases h1 : hop.val = 1
        · simp only [h1, one_ne_zero, ↓reduceIte]
          exact E.advantage_exactLinkAdversary_modLinkAdversary_le coins depth capacity
            (publicKeyGame E adversary true) (!bit) n
        · simp only [h0, h1, ↓reduceIte, Game.advantage_comm]
          exact Game.advantage_bind_sampleModNat_fin_fin_le (coins n) (depth n) (capacity n)
            (leveledZeroAt E depth adversary bit n)
    · exact (Game.advantage_comm _ _).trans_le
        (Game.advantage_bind_sampleModNat_fin_le (coins n) 3
          (modLeveledBranch E coins depth capacity adversary bit n))
    · push_cast; ring_nf; exact le_rfl
  · simp only [Encryption.game, Encryption.gameOn, exactLeveledAdversary, modLeveledAdversary,
      hpos, ↓reduceDIte, ↓reduceIte, Game.advantage_self, zero_le]

/-- Concrete Gentry Theorem 4 advantage bound for `scheme D budget` via the strict-PPT modular
reduction `modLeveledAdversary`: when `0 < budget n`, `0 < capacity n`, and every base secret key
in the support of `E.keyGen n` has the same length `width ≤ capacity n`, the scheme advantage is
bounded by the exact factor `3 * (2 * budget n : ℝ≥0) * capacity n` times the sum of
`modLeveledAdversary`'s base advantage and the `sampleModNat` statistical tail
`2 * (3 + 2 * budget n + capacity n) / 2 ^ (coins n)`. -/
theorem advantage_scheme_le_modLeveledAdversary {E : Scheme}
    {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (coins budget capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (n width : ℕ)
    (hbudget_pos : 0 < budget n) (hcapacity_pos : 0 < capacity n)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    Encryption.advantage (Encryption.game (scheme D budget).keyGen (scheme D budget).encrypt
      adversary) n ≤
    3 * (2 * budget n : ℝ≥0) * capacity n *
      (Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (modLeveledAdversary E coins (fun n => 2 * budget n) capacity adversary)) n +
        2 * ((3 + 2 * budget n + capacity n : ℕ) : ℝ≥0) / 2 ^ (coins n)) := by
  rw [advantage_scheme_eq_exactLeveledAdversary D budget capacity adversary n width
    hbudget_pos hcapacity_pos hwidth hcapacity]
  exact mul_le_mul_of_nonneg_left
    ((Game.advantage_four_hop_le
      (advantage_exactLeveledAdversary_modLeveledAdversary_le E coins
        (fun n => 2 * budget n) capacity adversary false n)
      (advantage_exactLeveledAdversary_modLeveledAdversary_le E coins
        (fun n => 2 * budget n) capacity adversary true n)).trans_eq (by ring))
    zero_le

/-- `2 * n`-coin specialization of `advantage_scheme_le_modLeveledAdversary`: under that
theorem's hypotheses and `3 + 2 * budget n + capacity n ≤ 2 ^ n`, sampling each coordinate with
`2 * n` coins via `sampleModNat` bounds the statistical tail by `2 / 2 ^ n`, so the scheme
advantage is at most `3 * (2 * budget n : ℝ≥0) * capacity n` times the sum of the base advantage
and `2 / 2 ^ n`. -/
theorem advantage_scheme_le_modLeveledAdversary_two_mul {E : Scheme}
    {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (budget capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (n width : ℕ)
    (hbudget_pos : 0 < budget n) (hcapacity_pos : 0 < capacity n)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n)
    (htail : 3 + 2 * budget n + capacity n ≤ 2 ^ n) :
    Encryption.advantage (Encryption.game (scheme D budget).keyGen (scheme D budget).encrypt
      adversary) n ≤
    3 * (2 * budget n : ℝ≥0) * capacity n *
      (Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (modLeveledAdversary E (fun n => 2 * n) (fun n => 2 * budget n) capacity adversary)) n +
        2 / 2 ^ n) := by
  refine (advantage_scheme_le_modLeveledAdversary D (fun n => 2 * n) budget capacity adversary
    n width hbudget_pos hcapacity_pos hwidth hcapacity).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) zero_le)
  rw [Nat.two_mul n, pow_add,
    ← mul_div_mul_right (2 : ℝ≥0) ((2 : ℝ≥0) ^ n) (pow_ne_zero n two_ne_zero)]
  gcongr
  exact_mod_cast htail

/-- All-event statistical closeness (`CloseTo`) between `exactLeveledAdversary` and the certified
strict-PPT `modLeveledAdversary` in each challenge world `bit`. -/
theorem closeTo_exactLeveledAdversary_modLeveledAdversary (E : Scheme)
    (coins depth capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    CloseTo
      (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (exactLeveledAdversary E depth capacity adversary) bit n))
      (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (modLeveledAdversary E coins depth capacity adversary) bit n))
      ((((3 + depth n + capacity n : ℕ) : ℝ≥0) / 2 ^ (coins n) : ℝ≥0) : ℝ≥0∞) :=
  Game.closeTo_iff_advantage_le.mpr
    (advantage_exactLeveledAdversary_modLeveledAdversary_le E coins depth capacity adversary bit n)

/-- Asymptotic IND-CPA security of the depth-budgeted scheme `scheme D budget` proved directly via
the strict-PPT modular reduction `modLeveledAdversary` with `2 * n` coins per sample
(`isPPT_modLeveledAdversary_two_mul`). -/
theorem indCPA_scheme_mod {E : Scheme}
    (hsecure : Encryption.INDCPA E.keyGen E.encrypt)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    {width budget secretWidth ciphertextWidth : ℕ → ℕ}
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (hbudget : ComputableInPolyTime budget encUnary encUnary)
    (D : DecryptionCircuits E secretWidth ciphertextWidth) :
    Encryption.INDCPA (scheme D budget).keyGen (scheme D budget).encrypt := by
  intro adversary hadversary
  obtain ⟨c, d, hcap_cpt, hbound⟩ := Encryption.exists_keyLength_bound hkeyGen
  let cap := fun n => c * (n + 1) ^ d + 1
  have hcap_poly : ComputableInPolyTime cap encUnary encUnary := by dsimp only [cap]; fun_prop
  have hwidth_le (n : ℕ) : width n ≤ cap n := by
    obtain ⟨keys, hkeys⟩ := (ProbComp.eval (E.keyGen n)).support_nonempty
    exact ((Nat.le_add_left _ _).trans (hwidth n keys hkeys ▸ hbound n keys hkeys)).trans
      (Nat.le_succ _)
  have hdepth : ComputableInPolyTime (fun n => 2 * budget n) encUnary encUnary := by fun_prop
  have hmod := hsecure _ (isPPT_modLeveledAdversary_two_mul hkeyGen hencrypt hadversary
    hdepth hcap_poly)
  have hpb_b : PolynomiallyBounded budget := hbudget.polynomiallyBounded
  have hpb_c : PolynomiallyBounded cap := hcap_poly.polynomiallyBounded
  have htail_poly : PolynomiallyBounded (fun n => 2 * (3 + 2 * budget n + cap n)) := by fun_prop
  have htail : Negligible (fun n =>
      2 * ((3 + 2 * budget n + cap n : ℕ) : ℝ≥0) / 2 ^ (2 * n)) := by
    refine negligible_of_le (PolynomiallyBounded.negligible_div_two_pow htail_poly) fun n => ?_
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_left zero_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega : n ≤ 2 * n))
  have hscale_poly : PolynomiallyBounded (fun n => 3 * (2 * budget n) * cap n + 1) := by fun_prop
  refine negligible_of_le ((hmod.add htail).polynomiallyBounded_mul hscale_poly) fun n => ?_
  change Encryption.advantage (Encryption.game (scheme D budget).keyGen
      (scheme D budget).encrypt adversary) n ≤
    ((3 * (2 * budget n) * cap n + 1 : ℕ) : ℝ≥0) *
      (Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (modLeveledAdversary E (fun n => 2 * n) (fun n => 2 * budget n) cap adversary)) n +
        2 * ((3 + 2 * budget n + cap n : ℕ) : ℝ≥0) / 2 ^ (2 * n))
  by_cases hb : 0 < budget n
  · refine (advantage_scheme_le_modLeveledAdversary D (fun n => 2 * n) budget cap adversary n
      (width n) hb (Nat.succ_pos _) (hwidth n) (hwidth_le n)).trans
      (mul_le_mul_of_nonneg_right ?_ zero_le)
    push_cast; exact le_self_add
  · have hbz : budget n = 0 := Nat.eq_zero_of_not_pos hb
    have heq (b : Bool) : ProbComp.eval (Encryption.game (scheme D budget).keyGen
        (scheme D budget).encrypt adversary b n) =
        ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (modLeveledAdversary E (fun n => 2 * n) (fun n => 2 * budget n) cap adversary) b n) := by
      have hz := eval_zeroLinkAdversary E (fun n => 2 * budget n) adversary b n (width n) (hwidth n)
      simp only [scheme, eval_game_keyGen, hbz, mul_zero] at hz ⊢
      rw [← hz]
      simp [Encryption.game, Encryption.gameOn, modLeveledAdversary, leveledAdversary,
        tagLeveledChoice, hbz, ProbComp.eval_bind, Function.comp_def]
    simp only [Encryption.advantage, heq]
    refine (le_add_right le_rfl).trans (le_mul_of_one_le_left zero_le ?_)
    push_cast; exact le_add_self

/-! ### Explicit polynomial artifact-length bounds, coin-count formulas, and efficiency witnesses -/

/-- Every public artifact in the support of `E.publicKeyChainHybrid n depth cut` has serialized
bit length at most `publicKeyLengthBound depth width pkBound ctBound` whenever supported base keys
and ciphertexts obey `(pkBound, width, ctBound)`. -/
theorem length_encPublicKey_support_publicKeyChainHybrid_le {E : Scheme}
    (n depth cut width pkBound ctBound : ℕ)
    (hkey : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support,
      keys.1.length ≤ pkBound ∧ keys.2.length ≤ width)
    (henc : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, ∀ b ct,
      ct ∈ (ProbComp.eval (E.encrypt n keys.1 b)).support → ct.length ≤ ctBound)
    {artifact : List (List Bool) × List (List (List Bool))}
    (hart : artifact ∈ (ProbComp.eval (E.publicKeyChainHybrid n depth cut)).support) :
    (encPublicKey artifact).length ≤ publicKeyLengthBound depth width pkBound ctBound := by
  simp only [Scheme.publicKeyChainHybrid, Scheme.encryptKeyLinksHybrid, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hart
  rcases hart with ⟨keys, hkeys, _, ⟨front, hfront, back, hback, rfl⟩, rfl⟩
  obtain ⟨hkeys_len, hkeys_mem⟩ := (E.mem_support_generateKeys_iff n depth keys).mp hkeys
  have hkeys_bound (k : List Bool × List Bool) (hk : k ∈ keys) :
      k.2.length ≤ width ∧
        ∀ b ct, ct ∈ (ProbComp.eval (E.encrypt n k.1 b)).support → ct.length ≤ ctBound :=
    ⟨(hkey k (hkeys_mem k hk)).2, henc k (hkeys_mem k hk)⟩
  have hfront_info := Scheme.length_and_mem_of_mem_support_encryptKeyLinks
    (fun k hk => hkeys_bound k (List.mem_of_mem_take hk)) hfront
  have hback_info := Scheme.length_and_mem_of_mem_support_encryptZeroKeyLinks
    (fun k hk => hkeys_bound k (List.mem_of_mem_drop hk)) hback
  apply length_encPublicKey_le depth width pkBound ctBound
  · simp [hkeys_len]
  · intro pk hpk
    rcases List.mem_map.mp hpk with ⟨k, hk, rfl⟩
    exact (hkey k (hkeys_mem k hk)).1
  · rw [List.length_append, hfront_info.1, hback_info.1, List.length_take, List.length_drop,
      hkeys_len]
    omega
  · exact fun link hlink =>
      (List.mem_append.mp hlink).elim (hfront_info.2 link) (hback_info.2 link)

/-- Every public key generated by `keyGen E n budget` (or `(scheme D budget).keyGen n`) has bit
length at most `publicKeyLengthBound (2 * budget) width pkBound ctBound`. -/
theorem length_publicKey_support_keyGen_le {E : Scheme}
    (n budget width pkBound ctBound : ℕ)
    (hkey : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support,
      keys.1.length ≤ pkBound ∧ keys.2.length ≤ width)
    (henc : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, ∀ b ct,
      ct ∈ (ProbComp.eval (E.encrypt n keys.1 b)).support → ct.length ≤ ctBound)
    {kp : List Bool × List Bool}
    (hkp : kp ∈ (ProbComp.eval (keyGen E n budget)).support) :
    kp.1.length ≤ publicKeyLengthBound (2 * budget) width pkBound ctBound := by
  rcases (PMF.mem_support_map_iff _ _ _).mp (eval_keyGen_public E n budget ▸
      (PMF.mem_support_map_iff Prod.fst _ kp.1).mpr ⟨kp, hkp, rfl⟩) with ⟨artifact, hart, hfst⟩
  exact hfst ▸ length_encPublicKey_support_publicKeyChainHybrid_le n (2 * budget) (2 * budget)
    width pkBound ctBound hkey henc hart

/-- Coin-count formula for the message-selection stage of `leveledAdversary` in terms of
`depth`, `capacity`, and the per-call coin budgets of `E.keyGen`, `E.encrypt`, and
`adversary.choose`. It is proved polynomially bounded
(`polynomiallyBounded_leveledChooseCoinBudget`); no replay law for that stage on this many coins
is proved. It counts:
* `2` selector bits plus `(Nat.log 2 depth + 1) + (Nat.log 2 capacity + 1)` dyadic index/coin bits,
* `depth` calls to `E.keyGen`,
* at most `depth * capacity` calls to `E.encrypt` (in the `zeroLinkAdversary` branch), and
* at most `1` call to `adversary.choose`. -/
def leveledChooseCoinBudget
    (depth capacity keyGenCoins encCoins advChooseCoins : ℕ) : ℕ :=
  2 + (Nat.log 2 depth + 1) + (Nat.log 2 capacity + 1) +
    depth * keyGenCoins + depth * capacity * encCoins + advChooseCoins

/-- Coin-count formula for the guessing stage of `leveledAdversary` in terms of `depth`,
`capacity`, and the per-call coin budgets of `E.encrypt`, `adversary.choose`, and
`adversary.guess`. No replay law for `leveledAdversary`'s guess on this many coins is proved here;
`Scheme.eval_modLinkAdversary_guess_eq_map_coins` (in `Leveled.GuessCoinTape`) proves one for the
guess of `modLinkAdversary`. It counts:
* at most `depth * capacity` calls to `E.encrypt` (splicing the `depth - 1` surrounding links,
  the `width - 1` non-challenge bits of the active link, and the `1` tagged challenge ciphertext
  in `publicKeyGame`),
* at most `1` call to `adversary.choose` (inside `publicKeyGame`), and
* at most `1` call to `adversary.guess`. -/
def leveledGuessCoinBudget
    (depth capacity encCoins advChooseCoins advGuessCoins : ℕ) : ℕ :=
  depth * capacity * encCoins + advChooseCoins + advGuessCoins

/-- When `depth`, `capacity` and the component coin budgets are polynomially bounded,
`leveledChooseCoinBudget` is polynomially bounded. -/
theorem polynomiallyBounded_leveledChooseCoinBudget
    {depth capacity keyGenCoins encCoins advChooseCoins : ℕ → ℕ}
    (hdepth : PolynomiallyBounded depth) (hcap : PolynomiallyBounded capacity)
    (hkg : PolynomiallyBounded keyGenCoins) (henc : PolynomiallyBounded encCoins)
    (hch : PolynomiallyBounded advChooseCoins) :
    PolynomiallyBounded (fun n =>
      leveledChooseCoinBudget (depth n) (capacity n) (keyGenCoins n) (encCoins n)
        (advChooseCoins n)) := by
  have hlog_d : PolynomiallyBounded (fun n => Nat.log 2 (depth n)) :=
    hdepth.mono (Filter.Eventually.of_forall fun n => Nat.log_le_self 2 (depth n))
  have hlog_c : PolynomiallyBounded (fun n => Nat.log 2 (capacity n)) :=
    hcap.mono (Filter.Eventually.of_forall fun n => Nat.log_le_self 2 (capacity n))
  unfold leveledChooseCoinBudget
  fun_prop

/-- Polynomial boundedness of `leveledGuessCoinBudget`. -/
theorem polynomiallyBounded_leveledGuessCoinBudget
    {depth capacity encCoins advChooseCoins advGuessCoins : ℕ → ℕ}
    (hdepth : PolynomiallyBounded depth) (hcap : PolynomiallyBounded capacity)
    (henc : PolynomiallyBounded encCoins) (hch : PolynomiallyBounded advChooseCoins)
    (hgu : PolynomiallyBounded advGuessCoins) :
    PolynomiallyBounded (fun n =>
      leveledGuessCoinBudget (depth n) (capacity n) (encCoins n) (advChooseCoins n)
        (advGuessCoins n)) := by
  unfold leveledGuessCoinBudget
  fun_prop

/-- Polynomial artifact-length, component replay and native-efficiency witnesses for the
leveled reduction motivated by [Gentry2009], Section 2, Theorem 4, p. 171. These witnesses do not
assert the source's multiplicative runtime comparison.
Given uniform strict-PPT certificates for `E.keyGen`, `E.encrypt`, and `adversary`,
polynomial-time unary certificates for `budget` and `capacity`, and supported base secret keys
all of length `width n ≤ capacity n`, there exist explicit polynomial bounds:
* `pkBound n = c_kg * (n + 1) ^ d_kg` on base key lengths and key-generation coin count,
* `ctBound n = c_enc * (2 * n + 2 * pkBound n + 5) ^ d_enc` on base ciphertext lengths and coin
  count,
* `pubLen n = publicKeyLengthBound (2 * budget n) (capacity n) (pkBound n) (ctBound n)` on every
  serialized leveled public key passed to `adversary.choose n`,
* `advChooseBudget n = c_ch * (2 * n + pubLen n + 2) ^ d_ch` and
  `advGuessBudget n = c_gu * (2 * n + 2 * advChooseBudget n + ctBound n + 4) ^ d_gu` on
  `adversary`'s own coin and output-state lengths at the leveled public-key and ciphertext sizes,
such that:
1. Key generation has native replay using `pkBound n` coins, and supported base keys obey the
   stated public-key and secret-capacity bounds. Every bounded base public key has native
   encryption replay using `ctBound n` coins, and every supported ciphertext fits that bound.
2. Every supported public artifact
   `artifact ∈ (ProbComp.eval (E.publicKeyChainHybrid n (2 * budget n) cut)).support`
   has `(encPublicKey artifact).length ≤ pubLen n`.
3. On every public key `pk'` of length at most `pubLen n`, `adversary.choose n pk'` is realized by a
   total polynomial-time seeded evaluator using `advChooseBudget n` fair coins and produces saved
   states of length at most `advChooseBudget n`.
4. On every saved state of length at most `advChooseBudget n` and tagged ciphertext of length at
   most `ctBound n + 1`, `adversary.guess n state ct'` is realized by a total polynomial-time seeded
   evaluator using `advGuessBudget n` fair coins.
5. Both `leveledAdversary` and `modLeveledAdversary` are uniform strict PPT, and the coin-count
   formulas `leveledChooseCoinBudget` and `leveledGuessCoinBudget` are polynomially bounded in
   `n`. -/
theorem exists_leveledAdversary_overhead {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    {adversary : Encryption.Adversary} (hadversary : adversary.IsPPT)
    {width budget capacity : ℕ → ℕ}
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (hcapacity_le : ∀ n, width n ≤ capacity n)
    (hbudget : ComputableInPolyTime budget encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    ∃ (c_kg d_kg c_enc d_enc c_ch d_ch c_gu d_gu : ℕ)
      (evalKey : ℕ → List Bool → List Bool × List Bool)
      (evalEncrypt : ℕ × List Bool × Bool → List Bool → List Bool)
      (evalChoose : ℕ × List Bool → List Bool → (Bool × Bool) × List Bool)
      (evalGuess : ℕ × List Bool × List Bool → List Bool → Bool),
      let pkBound (n : ℕ) := c_kg * (n + 1) ^ d_kg
      let ctBound (n : ℕ) := c_enc * (2 * n + 2 * pkBound n + 5) ^ d_enc
      let pubLen (n : ℕ) :=
        publicKeyLengthBound (2 * budget n) (capacity n) (pkBound n) (ctBound n)
      let advChooseBudget (n : ℕ) := c_ch * (2 * n + pubLen n + 2) ^ d_ch
      let advGuessBudget (n : ℕ) :=
        c_gu * (2 * n + 2 * advChooseBudget n + ctBound n + 4) ^ d_gu
      ComputableInPolyTime (fun (n, coins) => evalKey n coins)
        (encProd encUnary encBits) (encProd encBits encBits) ∧
      ComputableInPolyTime (fun (x, coins) => evalEncrypt x coins)
        (encProd (encKeyedInput encBool) encBits) encBits ∧
      ComputableInPolyTime (fun (x, coins) => evalChoose x coins)
        encChooseCoinsInput (Encryption.encChoiceOut encBool) ∧
      ComputableInPolyTime (fun (x, coins) => evalGuess x coins)
        (encProd Encryption.encGuessInput encBits) encBool ∧
      (∀ n, ProbComp.eval (E.keyGen n) =
        (BitString.uniformList (pkBound n)).map (evalKey n)) ∧
      (∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support →
        keys.1.length ≤ pkBound n ∧ keys.2.length ≤ capacity n) ∧
      (∀ n pk bit, pk.length ≤ pkBound n →
        ProbComp.eval (E.encrypt n pk bit) =
          (BitString.uniformList (ctBound n)).map (evalEncrypt (n, pk, bit)) ∧
        ∀ ct ∈ (ProbComp.eval (E.encrypt n pk bit)).support, ct.length ≤ ctBound n) ∧
      (∀ n cut artifact,
        artifact ∈ (ProbComp.eval (E.publicKeyChainHybrid n (2 * budget n) cut)).support →
          (encPublicKey artifact).length ≤ pubLen n) ∧
      (∀ n pk', pk'.length ≤ pubLen n →
        ProbComp.eval (adversary.choose n pk') =
          (BitString.uniformList (advChooseBudget n)).map (evalChoose (n, pk')) ∧
        ∀ choice ∈ (ProbComp.eval (adversary.choose n pk')).support,
          choice.2.length ≤ advChooseBudget n) ∧
      (∀ n state ct', state.length ≤ advChooseBudget n → ct'.length ≤ ctBound n + 1 →
        ProbComp.eval (adversary.guess n state ct') =
          (BitString.uniformList (advGuessBudget n)).map (evalGuess (n, state, ct'))) ∧
      PolynomiallyBounded (fun n =>
        leveledChooseCoinBudget (2 * budget n) (capacity n) (pkBound n) (ctBound n)
          (advChooseBudget n)) ∧
      PolynomiallyBounded (fun n =>
        leveledGuessCoinBudget (2 * budget n) (capacity n) (ctBound n)
          (advChooseBudget n) (advGuessBudget n)) ∧
      (leveledAdversary E (fun n => 2 * budget n) capacity adversary).IsPPT ∧
      (modLeveledAdversary E (fun n => 2 * n) (fun n => 2 * budget n) capacity
        adversary).IsPPT := by
  obtain ⟨c_kg, d_kg, evalKey, hevalKey, _, hkey_law, hkey_len⟩ :=
    hkeyGen.exists_total_seeded_evaluator_with_length
  have hkg_len (n keys) (hkeys : keys ∈ (ProbComp.eval (E.keyGen n)).support) :
      keys.1.length + keys.2.length ≤ c_kg * (n + 1) ^ d_kg := by
    have hlen := hkey_len n keys hkeys
    enc_len at hlen
  obtain ⟨c_enc, d_enc, evalEncrypt, hevalEncrypt, _, henc_law, henc_len⟩ :=
    hencrypt.exists_total_seeded_evaluator_with_length
  obtain ⟨c_ch, d_ch, evalChoose, hevalChoose, _, hchoose_law, hchoose_len⟩ :=
    hadversary.choose.on.exists_total_seeded_evaluator_with_length
  obtain ⟨c_gu, d_gu, evalGuess, hevalGuess, _, hguess_law⟩ :=
    hadversary.guess.exists_total_seeded_evaluator
  let pkBound (n : ℕ) := c_kg * (n + 1) ^ d_kg
  let ctBound (n : ℕ) := c_enc * (2 * n + 2 * pkBound n + 5) ^ d_enc
  let pubLen (n : ℕ) :=
    publicKeyLengthBound (2 * budget n) (capacity n) (pkBound n) (ctBound n)
  let advChooseBudget (n : ℕ) := c_ch * (2 * n + pubLen n + 2) ^ d_ch
  let advGuessBudget (n : ℕ) :=
    c_gu * (2 * n + 2 * advChooseBudget n + ctBound n + 4) ^ d_gu
  have hdepth : ComputableInPolyTime (fun n => 2 * budget n) encUnary encUnary := by fun_prop
  have hd : PolynomiallyBounded (fun n => 2 * budget n) := hdepth.polynomiallyBounded
  have hc : PolynomiallyBounded capacity := hcapacity.polynomiallyBounded
  have hpk : PolynomiallyBounded pkBound := by dsimp only [pkBound]; fun_prop
  have hct : PolynomiallyBounded ctBound := by dsimp only [ctBound]; fun_prop
  have hpub : PolynomiallyBounded pubLen := by dsimp only [pubLen, publicKeyLengthBound]; fun_prop
  have hch : PolynomiallyBounded advChooseBudget := by dsimp only [advChooseBudget]; fun_prop
  have hkey_bound (n : ℕ) (keys : List Bool × List Bool)
      (hkeys : keys ∈ (ProbComp.eval (E.keyGen n)).support) :
      keys.1.length ≤ pkBound n ∧ keys.2.length ≤ capacity n :=
    ⟨(Nat.le_add_right _ _).trans (hkg_len n keys hkeys),
      (hwidth n keys hkeys).trans_le (hcapacity_le n)⟩
  have henc_bound (n : ℕ) (pk : List Bool) (bit : Bool) (hpk : pk.length ≤ pkBound n) :
      c_enc * ((encProd encUnary (encProd encBits encBool) (n, pk, bit)).length + 1) ^ d_enc ≤
        ctBound n := by
    have hin : (encProd encUnary (encProd encBits encBool) (n, pk, bit)).length + 1 ≤
        2 * n + 2 * pkBound n + 5 := by enc_len [List.length_singleton]
    exact Nat.mul_le_mul_left c_enc (Nat.pow_le_pow_left hin d_enc)
  refine ⟨c_kg, d_kg, c_enc, d_enc, c_ch, d_ch, c_gu, d_gu, evalKey, evalEncrypt, evalChoose,
    evalGuess, hevalKey, hevalEncrypt, hevalChoose, hevalGuess,
    fun n => hkey_law n (pkBound n) (by simp [pkBound, encUnary_apply]), hkey_bound, ?_, ?_, ?_,
    ?_, polynomiallyBounded_leveledChooseCoinBudget hd hc hpk hct hch,
    polynomiallyBounded_leveledGuessCoinBudget hd hc hct hch
      (by dsimp only [advGuessBudget, advChooseBudget, pubLen, publicKeyLengthBound]; fun_prop),
    isPPT_leveledAdversary hencrypt hadversary hkeyGen hdepth hcapacity,
    isPPT_modLeveledAdversary_two_mul hkeyGen hencrypt hadversary hdepth hcapacity⟩
  · exact fun n pk bit hpk => ⟨henc_law (n, pk, bit) (ctBound n) (henc_bound n pk bit hpk),
      fun ct hct => (henc_len (n, pk, bit) ct hct).trans (henc_bound n pk bit hpk)⟩
  · exact fun n cut artifact hart => length_encPublicKey_support_publicKeyChainHybrid_le n
      (2 * budget n) cut (capacity n) (pkBound n) (ctBound n) (hkey_bound n)
      (fun keys hkeys b ct hct => (henc_len (n, keys.1, b) ct hct).trans
        (henc_bound n keys.1 b (hkey_bound n keys hkeys).1)) hart
  · intro n pk' hpk'
    change pk'.length ≤ pubLen n at hpk'
    have hin : (encProd encUnary encBits (n, pk')).length + 1 ≤ 2 * n + pubLen n + 2 := by enc_len
    have hch_le :
        c_ch * ((encProd encUnary encBits (n, pk')).length + 1) ^ d_ch ≤ advChooseBudget n :=
      Nat.mul_le_mul_left c_ch (Nat.pow_le_pow_left hin d_ch)
    refine ⟨hchoose_law (n, pk') (advChooseBudget n) hch_le, fun choice hchoice => ?_⟩
    exact (le_trans (by enc_len [List.length_singleton])
      (hchoose_len (n, pk') choice hchoice)).trans hch_le
  · intro n state ct' hstate hct'
    change state.length ≤ advChooseBudget n at hstate
    change ct'.length ≤ ctBound n + 1 at hct'
    exact hguess_law (n, state, ct') (advGuessBudget n)
      (Nat.mul_le_mul_left c_gu (Nat.pow_le_pow_left (by enc_len) d_gu))

end Cslib.Crypto.Homomorphic.Leveled
