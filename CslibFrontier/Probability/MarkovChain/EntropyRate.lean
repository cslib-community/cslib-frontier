/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy.Rate
public import CslibFrontier.Probability.MarkovChain.Basic
public import CslibFrontier.Probability.MarkovChain.PathLaw
import CslibFrontier.Probability.MarkovChain.PairLaw
import CslibFrontier.Probability.PMF.Subsingleton

/-!
# The entropy rate of a stationary Markov chain

A Markov chain started from a stationary law `π` is a stationary source: its blocks are
the path laws `Cslib.Probability.MarkovChain.pathLaw`. Each step after the first adds
`∑ᵢ π(i) H(P(i))` to the block entropy (`Cslib.Probability.MarkovChain.entropy_pathLaw`), so by
the chain rule `H(Xₙ₊₁ | X₁ … Xₙ) = H(X₂ | X₁) = ∑ᵢ π(i) H(P(i))` for every `n ≥ 1`, and this
is the entropy rate
[Cover and Thomas, Theorem 4.2.4, p. 77][CoverThomas2006]. Entropies are in bits.

## Main definitions

* `Cslib.Probability.MarkovChain.toStationarySource`: the chain started from a stationary law;
  its blocks are the path laws (`Cslib.Probability.MarkovChain.toStationarySource_block_succ`).

## Main results

* `Cslib.Probability.MarkovChain.nextLetterEntropy_toStationarySource`: after the first state,
  the conditional entropy of the next state is `∑ᵢ π(i) H(P(i))`.
* `Cslib.Probability.MarkovChain.entropyRate_toStationarySource`: the entropy rate is
  `∑ᵢ π(i) H(P(i))`.
* `Cslib.Probability.MarkovChain.entropyRate_toStationarySource_eq_neg_sum_mul_logb`: the same
  rate as `-∑ᵢ ∑ⱼ π(i) P(i, j) log₂ P(i, j)`, equation (4.27).

## References

* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], 2nd ed.,
  §4.2, pp. 75–77.
-/

public section

open Filter Cslib.Probability.PMF

namespace Cslib.Probability.MarkovChain

variable {V : Type*}

/-- The chain `P` started from a stationary law `π`, as a stationary source: block `n + 1` is the
law of the first `n + 1` states. -/
noncomputable def toStationarySource (P : MarkovChain V) (π : PMF V) (hπ : P.IsStationary π) :
    StationarySource V where
  block
    | 0 => PMF.pure fun i => i.elim0
    | n + 1 => pathLaw π P n
  map_init
    | 0 => PMF.eq_of_subsingleton _ _
    | n + 1 => pathLaw_map_init π P n
  map_tail
    | 0 => PMF.eq_of_subsingleton _ _
    | n + 1 => pathLaw_map_tail π P hπ n

/-- Block `n + 1` of the source is the law of the first `n + 1` states of the chain. -/
@[simp] theorem toStationarySource_block_succ (P : MarkovChain V) (π : PMF V)
    (hπ : P.IsStationary π) (n : ℕ) : (P.toStationarySource π hπ).block (n + 1) = pathLaw π P n :=
  (rfl)

variable [Fintype V] (P : MarkovChain V) {π : PMF V} (hπ : P.IsStationary π)

/-- After the first state, the entropy of the next state given the past is
`H(X₂ | X₁) = ∑ᵢ π(i) H(P(i))`. -/
theorem nextLetterEntropy_toStationarySource (n : ℕ) :
    (P.toStationarySource π hπ).nextLetterEntropy (n + 1) = ∑ v, (π v).toReal * entropy (P v) := by
  simp only [StationarySource.nextLetterEntropy_eq, toStationarySource_block_succ,
    entropy_pathLaw π P hπ]
  push_cast
  ring

/-- **The entropy rate of a stationary Markov chain** is `∑ᵢ π(i) H(P(i))`
([CoverThomas2006], Theorem 4.2.4, p. 77). -/
theorem entropyRate_toStationarySource :
    (P.toStationarySource π hπ).entropyRate = ∑ v, (π v).toReal * entropy (P v) := by
  refine tendsto_nhds_unique (P.toStationarySource π hπ).tendsto_nextLetterEntropy ?_
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [nextLetterEntropy_toStationarySource]
  exact tendsto_const_nhds

/-- **Theorem 4.2.4 in the form (4.27)** ([CoverThomas2006], p. 77): the entropy rate of a
stationary Markov chain is `-∑ᵢ ∑ⱼ π(i) P(i, j) log₂ P(i, j)`. -/
theorem entropyRate_toStationarySource_eq_neg_sum_mul_logb :
    (P.toStationarySource π hπ).entropyRate =
      -∑ i, ∑ j, (π i).toReal * (P i j).toReal * Real.logb 2 (P i j).toReal := by
  rw [entropyRate_toStationarySource]
  simp only [entropy_eq_sum_surprisal, surprisal, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Cslib.Probability.MarkovChain
