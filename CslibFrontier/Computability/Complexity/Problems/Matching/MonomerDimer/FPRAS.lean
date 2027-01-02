/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.FPRAS.Reduction
public import CslibFrontier.Computability.Complexity.Problems.Matching.MonomerDimer.Algorithm
import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatchingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.MarkovChain.Matching.CanonicalPaths
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.Product.Estimator
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jerrum-Sinclair 1989 FPRAS for matchings and the monomer-dimer partition function

End-to-end strict PPT total-variation almost-Gibbs matching sampler and fully polynomial
randomized approximation schemes for the monomer-dimer partition function and unweighted matching
count ([JerrumSinclair1989], Section 4, pp. 1162--1166, Eq. (9), Theorem 4.2, and Corollaries
4.4--4.5):

1. **Counting targets (`GraphMatchingCount`, `PositiveUnaryWeightedGraph`,
   `UnaryMonomerDimerPartitionFn`):** `GraphMatchingCount G` counts all matchings of `G.induced`.
   `PositiveUnaryWeightedGraph` restricts `UnaryWeightedGraph` to strictly positive unary weights
   under `encPositiveUnaryWeightedGraph`, and `UnaryMonomerDimerPartitionFn x` is the exact
   rational monomer-dimer partition function `Z(G, c) = ∑ M, ∏ e ∈ M, c(e)` (Eq. (9), p. 1162).
2. **Total-variation almost-Gibbs matching sampler (`monomerDimerSamplerPPT`):** simulates
   `monomerDimerStepPPT` on `prefixGraph x.graph m` for polynomially many steps with logarithmic
   dyadic coin precision, producing a valid matching bit-vector within total-variation distance
   `(1 / 2) ^ q` of `monomerDimerGibbs` (`dist_eval_monomerDimerSamplerPPT_le`). This provides a
   total-variation guarantee rather than [JerrumSinclair1989] Corollary 4.3's pointwise
   multiplicative ratio `(1 + ε)` almost `W`-generator.
3. **Telescoping base estimator (`monomerDimerBasePPT`):** replaces [JerrumSinclair1989]
   Theorem 4.1's adaptive `G⁺`/`G⁻` reduction (`z⁺ ≥ z⁻`, p. 1163) with non-adaptive
   edge-addition telescoping `∏_{k < m} Z(G_k, c) / Z(G_{k+1}, c) = Z(G, c)⁻¹` (paying a
   polynomial factor `x.maxNum + 1`), estimates the product via
   `Cslib.Probability.PMF.productEstimate`, and inverts it to achieve relative error `1 / p`
   with probability at least `3 / 4` (`approx_monomerDimerBasePPT`) in strict PPT
   (`isPPTOn_monomerDimerBasePPT`).
4. **Matching-count FPRAS (`matchingCountPPT`, Corollary 4.5, p. 1166):** median-of-runs boosting
   (`medianBoost`) yields `GraphMatchingCount ∈ FPRAS encGraph` (`graphMatchingCount_isFPRAS`,
   `graphMatchingCount_mem_FPRAS`, `approx_matchingCountPPT`).
5. **Unary-weighted monomer-dimer FPRAS (`monomerDimerPartitionFnPPT`, Corollary 4.4, p. 1166):**
   median-of-runs boosting followed by rational conversion (`Rat.divInt`) yields
   `IsRatFPRAS encPositiveUnaryWeightedGraph (fun x => UnaryMonomerDimerPartitionFn x.val)
   monomerDimerPartitionFnPPT` (`unaryMonomerDimerPartitionFn_isRatFPRAS`,
   `approx_monomerDimerPartitionFnPPT`).

## Main definitions

* `Cslib.Complexity.GraphMatchingCount`, `Cslib.Complexity.PositiveUnaryWeightedGraph`,
  `Cslib.Complexity.encPositiveUnaryWeightedGraph`, `Cslib.Complexity.UnaryWeightedGraph.unit`,
  `Cslib.Complexity.UnaryMonomerDimerPartitionFn`
* `Cslib.Complexity.monomerDimerSamplerPPT`: strict PPT total-variation almost-Gibbs matching
  sampler (not JS89 Corollary 4.3's pointwise-ratio almost `W`-generator).
* `Cslib.Complexity.monomerDimerBasePPT`: `3 / 4`-accurate telescoping estimator.
* `Cslib.Complexity.matchingCountPPT`: unweighted matching-count FPRAS (JS89 Corollary 4.5).
* `Cslib.Complexity.monomerDimerPartitionFnPPT`: unary-weighted monomer-dimer partition-function
  FPRAS (JS89 Corollary 4.4).

## Main results

* `Cslib.Complexity.isPPTOn_monomerDimerSamplerPPT`,
  `Cslib.Complexity.dist_eval_monomerDimerSamplerPPT_le`: strict PPT total-variation almost-Gibbs
  matching sampler (total-variation distance `(1 / 2) ^ q` from `monomerDimerGibbs`, rather than
  JS89 Corollary 4.3's pointwise-ratio `(1 + ε)` almost `W`-generator).
* `Cslib.Complexity.prod_prefixGraph_monomerDimerPartitionFn_ratio`,
  `Cslib.Complexity.inv_add_one_maxNum_le_prefixGraph_partitionFn_ratio`: edge-addition telescoping
  identity and single-edge ratio lower bound.
* `Cslib.Complexity.isPPTOn_monomerDimerBasePPT`, `Cslib.Complexity.approx_monomerDimerBasePPT`:
  strict PPT `3 / 4`-accurate telescoping estimator.
* `Cslib.Complexity.graphMatchingCount_isFPRAS`, `Cslib.Complexity.graphMatchingCount_mem_FPRAS`,
  `Cslib.Complexity.approx_matchingCountPPT`: JS89 Corollary 4.5.
* `Cslib.Complexity.unaryMonomerDimerPartitionFn_isRatFPRAS`,
  `Cslib.Complexity.approx_monomerDimerPartitionFnPPT`: JS89 Corollary 4.4.

## References

* [M. Jerrum and A. Sinclair, *Approximating the Permanent*][JerrumSinclair1989], Section 4
  (pp. 1162--1166, Eq. (9) p. 1162, Theorem 4.2 pp. 1164--1166, and Corollaries 4.4--4.5 p. 1166;
  the Lean proof uses Theorem 4.2 via canonical-paths mixing time and replaces Theorem 4.1's
  adaptive `G⁺`/`G⁻` reduction on p. 1163 with non-adaptive edge-addition telescoping
  `∏ Z(G_k) / Z(G_{k+1})`, paying a polynomial factor `x.maxNum + 1`).
* [D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*][LevinPeres2017], Section 14.4.2
  (product-estimator concentration).
* Builds directly on `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime`
  modules authored by Anton Kovsharov, Christian Reitwiessner, Karn Seth, and OpenAI,
  `CslibFrontier.Probability.PMF.Event` authored by Devon Tuma, Josha Dekker, Kexing Ying, and
  Renfei Zhou, and `CslibFrontier.Probability.PMF.EventCalculus` authored by Renfei Zhou.
-/

public section

open scoped BigOperators ENNReal Cslib.Probability.PMF

namespace Cslib.Complexity

open Cslib.Probability Cslib.Probability.MarkovChain Cslib.Combinatorics.HamiltonianAndGallai
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Counting targets: unweighted matching count and unary monomer-dimer partition function -/

section Targets

/-- **Matching count**: total number of matchings (of all sizes, including the empty matching) of
`G.induced` ([JerrumSinclair1989], Section 4, Corollary 4.5, p. 1166). -/
def GraphMatchingCount (G : Graph) : ℕ :=
  Fintype.card (GraphMatching G.induced)

/-- Unfolding equation for `GraphMatchingCount`. -/
theorem graphMatchingCount_eq (G : Graph) :
    GraphMatchingCount G = Fintype.card (GraphMatching G.induced) := by rfl

/-- Every graph has at least one matching (the empty matching). -/
theorem graphMatchingCount_pos (G : Graph) : 0 < GraphMatchingCount G :=
  Fintype.card_pos

/-- Real cast of `GraphMatchingCount G` equals `monomerDimerPartitionFn G.induced (fun _ => 1)`. -/
theorem cast_graphMatchingCount (G : Graph) :
    (GraphMatchingCount G : ℝ) = monomerDimerPartitionFn G.induced (fun _ => (1 : ℝ)) := by
  rw [graphMatchingCount_eq, monomerDimerPartitionFn_one]

/-- A graph with empty `edgeList` has exactly one matching. -/
@[simp, scoped grind =]
theorem graphMatchingCount_of_edgeList_nil {G : Graph} (h : G.edgeList = []) :
    GraphMatchingCount G = 1 := by
  have hreal : (GraphMatchingCount G : ℝ) = 1 := by
    rw [cast_graphMatchingCount, ← monomerDimerPartitionFn_congr (prefixGraph_length G), h,
      List.length_nil, monomerDimerPartitionFn_prefixGraph_zero]
  exact_mod_cast hreal

/-- Restricted domain of strictly positive unary-weighted graphs for JS89 Corollary 4.4. -/
abbrev PositiveUnaryWeightedGraph : Type := {x : UnaryWeightedGraph // x.IsPositive}

/-- General instance encoding restricted to `PositiveUnaryWeightedGraph`: encodes the underlying
`UnaryWeightedGraph` via `encUnaryWeightedGraph` (framed binary graph followed by unary
numerator and denominator lists). -/
abbrev encPositiveUnaryWeightedGraph : PositiveUnaryWeightedGraph ↪ List Bool :=
  (Function.Embedding.subtype _).trans encUnaryWeightedGraph

/-- Unit-weight embedding of an unweighted `Graph` into `UnaryWeightedGraph`. -/
def UnaryWeightedGraph.unit (G : Graph) : UnaryWeightedGraph :=
  ⟨G, [], []⟩

/-- Unfolding of `UnaryWeightedGraph.unit`. -/
theorem UnaryWeightedGraph.unit_eq (G : Graph) : UnaryWeightedGraph.unit G = ⟨G, [], []⟩ := by rfl

/-- Graph field of `UnaryWeightedGraph.unit`. -/
@[simp, scoped grind =]
theorem UnaryWeightedGraph.unit_graph (G : Graph) : (UnaryWeightedGraph.unit G).graph = G := by rfl

/-- `UnaryWeightedGraph.unit G` is always positive. -/
theorem UnaryWeightedGraph.isPositive_unit (G : Graph) : (UnaryWeightedGraph.unit G).IsPositive :=
  (UnaryWeightedGraph.isPositive_iff _).mpr
    ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

/-- Unit-weighted graphs assign weight `1` to every edge. -/
@[simp]
theorem UnaryWeightedGraph.edgeWeightRat_unit (G : Graph)
    (e : Sym2 {v // v ∈ (UnaryWeightedGraph.unit G).graph.vertices}) :
    (UnaryWeightedGraph.unit G).edgeWeightRat e = 1 := by
  by_cases he : e ∈ (UnaryWeightedGraph.unit G).graph.induced.edgeFinset
  · obtain ⟨i, rfl⟩ := edgeAt_surj _ he
    rw [UnaryWeightedGraph.edgeWeightRat_edgeAt]
    simp [UnaryWeightedGraph.unit]
  · exact UnaryWeightedGraph.edgeWeightRat_of_notMem he

/-- Rational monomer-dimer partition function `Z(G, c) = ∑ M, ∏ e ∈ M, c(e)`
([JerrumSinclair1989], Section 4, Eq. (9), p. 1162). -/
noncomputable def UnaryMonomerDimerPartitionFn (x : UnaryWeightedGraph) : ℚ :=
  ∑ M : GraphMatching x.graph.induced, ∏ e ∈ M.val, x.edgeWeightRat e

/-- Unfolding equation for `UnaryMonomerDimerPartitionFn`. -/
theorem unaryMonomerDimerPartitionFn_eq (x : UnaryWeightedGraph) :
    UnaryMonomerDimerPartitionFn x =
      ∑ M : GraphMatching x.graph.induced, ∏ e ∈ M.val, x.edgeWeightRat e := by rfl

/-- Real cast of `UnaryMonomerDimerPartitionFn x` matches `monomerDimerPartitionFn`. -/
theorem cast_unaryMonomerDimerPartitionFn (x : UnaryWeightedGraph) :
    (UnaryMonomerDimerPartitionFn x : ℝ) =
      monomerDimerPartitionFn x.graph.induced x.edgeWeightReal := by
  rw [unaryMonomerDimerPartitionFn_eq, monomerDimerPartitionFn_eq_sum]
  push_cast
  refine Finset.sum_congr rfl fun M _ => ?_
  simp only [matchingWeight_eq_prod, UnaryWeightedGraph.edgeWeightReal_eq]

/-- At unit weights, `UnaryMonomerDimerPartitionFn` coincides with `GraphMatchingCount`. -/
@[simp, scoped grind =]
theorem unaryMonomerDimerPartitionFn_unit (G : Graph) :
    UnaryMonomerDimerPartitionFn (UnaryWeightedGraph.unit G) = (GraphMatchingCount G : ℚ) := by
  have hreal : (UnaryMonomerDimerPartitionFn (UnaryWeightedGraph.unit G) : ℝ) =
      (GraphMatchingCount G : ℝ) := by
    rw [cast_unaryMonomerDimerPartitionFn, cast_graphMatchingCount, monomerDimerPartitionFn_eq_sum,
      monomerDimerPartitionFn_eq_sum]
    exact Finset.sum_congr rfl fun M _ => by
      simp [matchingWeight_eq_prod, UnaryWeightedGraph.edgeWeightReal_eq]
  exact_mod_cast hreal

private theorem edgeWeightReal_nonneg (x : UnaryWeightedGraph)
    (e : Sym2 {v // v ∈ x.graph.vertices}) : 0 ≤ x.edgeWeightReal e := by
  rw [UnaryWeightedGraph.edgeWeightReal_eq]
  by_cases he : e ∈ x.graph.induced.edgeFinset
  · obtain ⟨i, rfl⟩ := edgeAt_surj x.graph he
    rw [UnaryWeightedGraph.edgeWeightRat_edgeAt]
    positivity
  · rw [UnaryWeightedGraph.edgeWeightRat_of_notMem he]
    positivity

/-- Every unary-weighted graph has `1 ≤ UnaryMonomerDimerPartitionFn x`. -/
theorem one_le_unaryMonomerDimerPartitionFn (x : UnaryWeightedGraph) :
    1 ≤ UnaryMonomerDimerPartitionFn x := by
  have hreal : (1 : ℝ) ≤ (UnaryMonomerDimerPartitionFn x : ℝ) := by
    rw [cast_unaryMonomerDimerPartitionFn]
    exact one_le_monomerDimerPartitionFn x.graph.induced fun e _ => edgeWeightReal_nonneg x e
  exact_mod_cast hreal

/-- On any graph with empty `edgeList`, `UnaryMonomerDimerPartitionFn x = 1`. -/
@[simp, scoped grind =]
theorem unaryMonomerDimerPartitionFn_of_edgeList_nil {x : UnaryWeightedGraph}
    (h : x.graph.edgeList = []) : UnaryMonomerDimerPartitionFn x = 1 := by
  have hreal : (UnaryMonomerDimerPartitionFn x : ℝ) = 1 := by
    rw [cast_unaryMonomerDimerPartitionFn,
      ← monomerDimerPartitionFn_congr (prefixGraph_length x.graph), h, List.length_nil,
      monomerDimerPartitionFn_prefixGraph_zero]
  exact_mod_cast hreal

end Targets

/-! ### Shared mixing-time schedule and polynomial-time helpers -/

section MixingSchedule

private def mixStepsFor (m W D logInvTwoEps : ℕ) : ℕ :=
  4 * m ^ 2 * W ^ 2 * (m * Nat.clog 2 ((W + 1) * D) + logInvTwoEps) + 1

private theorem real_log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem real_log_le_clog_two {y : ℝ} {n : ℕ} (hy : 0 < y) (hyn : y ≤ (n : ℝ)) :
    Real.log y ≤ (Nat.clog 2 n : ℝ) := by
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have hlog : Real.log y ≤ Real.log ((2 : ℝ) ^ Nat.clog 2 n) :=
    Real.log_le_log hy (hyn.trans hpow)
  rw [Real.log_pow] at hlog
  exact hlog.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n), real_log_two_le_one])

private theorem prefixGraph_weight_ratio_log_le {x : UnaryWeightedGraph} (hx : x.IsPositive)
    (k : ℕ) :
    maxEdgeWeight (prefixGraph x.graph k) x.edgeWeightReal ≤ (x.maxNum : ℝ) ∧
      Real.log ((1 + maxEdgeWeight (prefixGraph x.graph k) x.edgeWeightReal) /
          minEdgeWeight (prefixGraph x.graph k) x.edgeWeightReal) ≤
        (Nat.clog 2 ((x.maxNum + 1) * x.maxDen) : ℝ) := by
  set Gk := prefixGraph x.graph k
  have hc := x.edgeWeightReal_pos_prefix hx k
  have hW : (1 : ℝ) ≤ (x.maxNum : ℝ) := by exact_mod_cast x.one_le_maxNum
  have hD : (1 : ℝ) ≤ (x.maxDen : ℝ) := by exact_mod_cast x.one_le_maxDen
  have hCmax : maxEdgeWeight Gk x.edgeWeightReal ≤ (x.maxNum : ℝ) :=
    (maxEdgeWeight_le_iff Gk x.edgeWeightReal x.maxNum).mpr
      ⟨hW, fun e _ => (x.edgeWeightReal_bounds hx e).2.2⟩
  have hCmin : (1 : ℝ) / (x.maxDen : ℝ) ≤ minEdgeWeight Gk x.edgeWeightReal :=
    (le_minEdgeWeight_iff Gk x.edgeWeightReal (1 / x.maxDen)).mpr
      ⟨div_le_one_of_le₀ hD (by positivity),
       fun e _ => (x.edgeWeightReal_bounds hx e).2.1⟩
  have hCmin_pos : 0 < minEdgeWeight Gk x.edgeWeightReal := minEdgeWeight_pos Gk hc
  refine ⟨hCmax, real_log_le_clog_two
    (div_pos (by linarith [one_le_maxEdgeWeight Gk x.edgeWeightReal]) hCmin_pos) ?_⟩
  rw [div_le_iff₀ hCmin_pos]
  have h2 : (1 : ℝ) ≤ (x.maxDen : ℝ) * minEdgeWeight Gk x.edgeWeightReal := by
    rwa [one_div, inv_le_iff_one_le_mul₀' (by positivity)] at hCmin
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (x.maxNum : ℝ) + 1 by positivity)]

private theorem distToStationary_monomerDimerChain_le {x : UnaryWeightedGraph} (hx : x.IsPositive)
    {k : ℕ} (hk : k ≤ x.graph.edgeList.length) {ε : ℝ} (hε : 0 < ε) {L : ℕ}
    (hL : Real.log (1 / (2 * ε)) ≤ (L : ℝ)) :
    (monomerDimerChain (prefixGraph x.graph k) x.edgeWeightReal).distToStationary
      (monomerDimerGibbs (prefixGraph x.graph k) x.edgeWeightReal
        (x.edgeWeightReal_pos_prefix hx k))
      (mixStepsFor x.graph.edgeList.length x.maxNum x.maxDen L) ≤ ε := by
  set m := x.graph.edgeList.length
  set Gk := prefixGraph x.graph k
  have hc := x.edgeWeightReal_pos_prefix hx k
  have hcard : Gk.edgeFinset.card = k := card_edgeFinset_prefixGraph x.graph hk
  have hk_le_m : (Gk.edgeFinset.card : ℝ) ≤ m := by exact_mod_cast hcard.le.trans hk
  have hmin_le : (min (Fintype.card {v // v ∈ x.graph.vertices}) Gk.edgeFinset.card : ℝ) ≤ m := by
    exact_mod_cast (Nat.min_le_right _ _).trans (hcard ▸ hk)
  obtain ⟨hCmax, hlog1⟩ := prefixGraph_weight_ratio_log_le hx k
  rw [← (isStationary_monomerDimerChain Gk hc).mixingTime_le_iff]
  refine (mixingTime_monomerDimerChain_le Gk hc hε).trans (ENat.natCast_le_natCast.mpr
    (Nat.ceil_le.mpr ?_))
  have hlog1_nn : 0 ≤ Real.log ((1 + maxEdgeWeight Gk x.edgeWeightReal) /
      minEdgeWeight Gk x.edgeWeightReal) :=
    Real.log_nonneg ((one_le_div (minEdgeWeight_pos Gk hc)).mpr (by
      linarith [one_le_maxEdgeWeight Gk x.edgeWeightReal,
        minEdgeWeight_le_one Gk x.edgeWeightReal]))
  have hcoef : 4 * (Gk.edgeFinset.card : ℝ) *
      (min (Fintype.card {v // v ∈ x.graph.vertices}) Gk.edgeFinset.card : ℝ) *
      maxEdgeWeight Gk x.edgeWeightReal ^ 2 ≤ 4 * (m : ℝ) ^ 2 * (x.maxNum : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (maxEdgeWeight_pos Gk x.edgeWeightReal).le hCmax 2
    have hprod : (Gk.edgeFinset.card : ℝ) *
        (min (Fintype.card {v // v ∈ x.graph.vertices}) Gk.edgeFinset.card : ℝ) ≤ (m : ℝ) ^ 2 :=
      sq (m : ℝ) ▸ mul_le_mul hk_le_m hmin_le (by positivity) (Nat.cast_nonneg _)
    nlinarith [sq_nonneg (maxEdgeWeight Gk x.edgeWeightReal), sq_nonneg (x.maxNum : ℝ)]
  have hterm : (1 / 2 : ℝ) * (Gk.edgeFinset.card : ℝ) *
      Real.log ((1 + maxEdgeWeight Gk x.edgeWeightReal) / minEdgeWeight Gk x.edgeWeightReal) +
      Real.log (1 / (2 * ε)) ≤
      (m : ℝ) * (Nat.clog 2 ((x.maxNum + 1) * x.maxDen) : ℝ) + (L : ℝ) := by
    linarith [mul_le_mul (show (1 / 2 : ℝ) * (Gk.edgeFinset.card : ℝ) ≤ m by linarith)
      hlog1 hlog1_nn (Nat.cast_nonneg m)]
  have hcomb : (4 * (Gk.edgeFinset.card : ℝ) *
      (min (Fintype.card {v // v ∈ x.graph.vertices}) Gk.edgeFinset.card : ℝ) *
      maxEdgeWeight Gk x.edgeWeightReal ^ 2) *
      ((1 / 2 : ℝ) * (Gk.edgeFinset.card : ℝ) *
        Real.log ((1 + maxEdgeWeight Gk x.edgeWeightReal) / minEdgeWeight Gk x.edgeWeightReal) +
        Real.log (1 / (2 * ε))) ≤
      (4 * (m : ℝ) ^ 2 * (x.maxNum : ℝ) ^ 2) *
        ((m : ℝ) * (Nat.clog 2 ((x.maxNum + 1) * x.maxDen) : ℝ) + (L : ℝ)) := by
    by_cases hneg : 0 ≤ (1 / 2 : ℝ) * (Gk.edgeFinset.card : ℝ) *
        Real.log ((1 + maxEdgeWeight Gk x.edgeWeightReal) / minEdgeWeight Gk x.edgeWeightReal) +
        Real.log (1 / (2 * ε))
    · exact mul_le_mul hcoef hterm hneg (by positivity)
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hneg)).trans
        (by positivity)
  have hcast : ((mixStepsFor m x.maxNum x.maxDen L : ℕ) : ℝ) =
      (4 * (m : ℝ) ^ 2 * (x.maxNum : ℝ) ^ 2) *
        ((m : ℝ) * (Nat.clog 2 ((x.maxNum + 1) * x.maxDen) : ℝ) + (L : ℝ)) + 1 := by
    unfold mixStepsFor
    push_cast
    ring
  linarith

private theorem validMatchingBits_of_mem_support_iterate {x : UnaryWeightedGraph} {k B steps : ℕ}
    (hk : k ≤ x.graph.edgeList.length) {bs : List Bool}
    (h : bs ∈ (ProbComp.eval (OracleComp.iterate steps (monomerDimerStepPPT x k B)
      (emptyMatchingBits k))).support) : ValidMatchingBits x.graph k bs :=
  ProbComp.iterate_invariant steps _ _ (fun _ s => ValidMatchingBits x.graph k s)
    (validMatchingBits_emptyMatchingBits x.graph k)
    (fun _ _ _ hs _ hnext => validMatchingBits_of_mem_support_monomerDimerStepPPT hk hs hnext) bs h

private theorem dist_eval_iterate_mixStepsFor_le {x : UnaryWeightedGraph} (hx : x.IsPositive)
    {k : ℕ} (hk : k ≤ x.graph.edgeList.length) {ε : ℝ} (hε : 0 < ε) {L B : ℕ}
    (hL : Real.log (1 / (2 * ε)) ≤ (L : ℝ))
    (hB : (mixStepsFor x.graph.edgeList.length x.maxNum x.maxDen L : ℝ) ≤ ε * (2 : ℝ) ^ B) :
    dist (ProbComp.eval (OracleComp.iterate
        (mixStepsFor x.graph.edgeList.length x.maxNum x.maxDen L)
        (monomerDimerStepFn x k B) (emptyMatching (prefixGraph x.graph k))))
      (monomerDimerGibbs (prefixGraph x.graph k) x.edgeWeightReal
        (x.edgeWeightReal_pos_prefix hx k)) ≤ 2 * ε := by
  have hsim := dist_eval_simulate_monomerDimerStepFn_le hx hk B
    (mixStepsFor x.graph.edgeList.length x.maxNum x.maxDen L)
    (emptyMatching (prefixGraph x.graph k))
  have hmix := distToStationary_monomerDimerChain_le hx hk hε hL
  have hdrift : (mixStepsFor x.graph.edgeList.length x.maxNum x.maxDen L : ℝ) *
      (1 / 2 : ℝ) ^ B ≤ ε := by
    rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]
    exact hB
  linarith

private theorem computableInPolyTime_edgeList_length :
    ComputableInPolyTime (fun x : UnaryWeightedGraph => x.graph.edgeList.length)
      encUnaryWeightedGraph encUnary :=
  (length_list (encProd encNat encNat)).comp
    (Graph.computableInPolyTime_edgeList.comp (encUnaryWeightedGraph_graph_polyTime id'))

private theorem computableInPolyTime_mixStepsFor {α : Type} {enc : α ↪ List Bool}
    {m W D L : α → ℕ}
    (hm : ComputableInPolyTime m enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary)
    (hD : ComputableInPolyTime D enc encUnary)
    (hL : ComputableInPolyTime L enc encUnary) :
    ComputableInPolyTime (fun a => mixStepsFor (m a) (W a) (D a) (L a)) enc encUnary := by
  unfold mixStepsFor
  have hclog : ComputableInPolyTime (fun a => Nat.clog 2 ((W a + 1) * D a)) enc encUnary :=
    binary_clog_two.comp (unary_to_binary.comp (unary_mul' (unary_add' hW (const 1)) hD))
  have h4m2W2 := unary_mul' (unary_mul' (const 4) (unary_mul' hm hm)) (unary_mul' hW hW)
  convert unary_add' (unary_mul' h4m2W2 (unary_add' (unary_mul' hm hclog) hL)) (const 1) using 1
  funext a
  ring

end MixingSchedule

/-! ### Strict PPT total-variation almost-Gibbs matching sampler -/

section Sampler

/-- **Strict PPT total-variation almost-Gibbs matching sampler** for the monomer-dimer
distribution: returns a `x.graph.edgeList.length`-bit valid matching vector within
total-variation distance `(1 / 2) ^ q` of `monomerDimerGibbs` (providing a total-variation
guarantee rather than [JerrumSinclair1989] Section 4 Corollary 4.3's pointwise-ratio `(1 + ε)`
almost `W`-generator). -/
noncomputable def monomerDimerSamplerPPT (x : UnaryWeightedGraph) (q : ℕ) : ProbComp (List Bool) :=
  let m := x.graph.edgeList.length
  let steps := 4 * m ^ 2 * x.maxNum ^ 2 * (m * Nat.clog 2 ((x.maxNum + 1) * x.maxDen) + q) + 1
  let B := Nat.clog 2 steps + (q + 1)
  OracleComp.iterate steps (monomerDimerStepPPT x m B) (emptyMatchingBits m)

/-- Unfolding of `monomerDimerSamplerPPT`. -/
theorem monomerDimerSamplerPPT_eq (x : UnaryWeightedGraph) (q : ℕ) :
    monomerDimerSamplerPPT x q =
      let m := x.graph.edgeList.length
      let steps :=
        4 * m ^ 2 * x.maxNum ^ 2 * (m * Nat.clog 2 ((x.maxNum + 1) * x.maxDen) + q) + 1
      let B := Nat.clog 2 steps + (q + 1)
      OracleComp.iterate steps (monomerDimerStepPPT x m B) (emptyMatchingBits m) := by rfl

/-- `monomerDimerSamplerPPT` is strict PPT in `(x, q)` with unary `q`. -/
@[program_certificate]
theorem isPPTOn_monomerDimerSamplerPPT :
    IsPPTOn (encProd encUnaryWeightedGraph encUnary) encBits
      (Function.uncurry monomerDimerSamplerPPT) := by
  let encIn := encProd encUnaryWeightedGraph encUnary
  have hx := fst encUnaryWeightedGraph encUnary
  have hq := snd encUnaryWeightedGraph encUnary
  have hm := computableInPolyTime_edgeList_length.comp hx
  have hsteps := computableInPolyTime_mixStepsFor hm
    (computableInPolyTime_maxNum.comp hx) (computableInPolyTime_maxDen.comp hx) hq
  have hB := unary_add' (binary_clog_two.comp (unary_to_binary.comp hsteps))
    (unary_add' hq (const 1))
  exact isPPTOn_simulate_monomerDimerStepPPT.preprocess
    (prepare := fun a : UnaryWeightedGraph × ℕ =>
      (a.1, (a.1.graph.edgeList.length,
        (mixStepsFor a.1.graph.edgeList.length a.1.maxNum a.1.maxDen a.2,
          Nat.clog 2 (mixStepsFor a.1.graph.edgeList.length a.1.maxNum a.1.maxDen a.2) +
            (a.2 + 1)))))
    (hx.prod (hm.prod (hsteps.prod hB)))

/-- Every bit-vector in the support of `monomerDimerSamplerPPT x q` is a valid matching vector of
`prefixGraph x.graph x.graph.edgeList.length`. -/
theorem validMatchingBits_of_mem_support_monomerDimerSamplerPPT {x : UnaryWeightedGraph} {q : ℕ}
    {bs : List Bool} (h : bs ∈ (ProbComp.eval (monomerDimerSamplerPPT x q)).support) :
    ValidMatchingBits x.graph x.graph.edgeList.length bs :=
  validMatchingBits_of_mem_support_iterate le_rfl (monomerDimerSamplerPPT_eq x q ▸ h)

/-- **Total-variation almost-Gibbs accuracy:** decoding `monomerDimerSamplerPPT x q` lies within
total-variation distance `(1 / 2) ^ q` of `monomerDimerGibbs`. This establishes a total-variation
bound rather than [JerrumSinclair1989] Section 4 Corollary 4.3's pointwise multiplicative ratio
`(1 + ε)` almost `W`-generator guarantee. -/
theorem dist_eval_monomerDimerSamplerPPT_le {x : UnaryWeightedGraph} (hx : x.IsPositive) (q : ℕ) :
    dist ((ProbComp.eval (monomerDimerSamplerPPT x q)).map
        (decodeMatching x.graph x.graph.edgeList.length))
      (monomerDimerGibbs (prefixGraph x.graph x.graph.edgeList.length) x.edgeWeightReal
        (x.edgeWeightReal_pos_prefix hx x.graph.edgeList.length)) ≤ (1 / 2 : ℝ) ^ q := by
  set m := x.graph.edgeList.length
  set steps := mixStepsFor m x.maxNum x.maxDen q
  rw [show monomerDimerSamplerPPT x q =
      OracleComp.iterate steps (monomerDimerStepPPT x m (Nat.clog 2 steps + (q + 1)))
        (emptyMatchingBits m) from rfl,
    eval_map_decodeMatching_iterate_monomerDimerStepPPT le_rfl _ steps
      (validMatchingBits_emptyMatchingBits x.graph m),
    decodeMatching_emptyMatchingBits]
  have hlog : Real.log (1 / (2 * ((1 / 2 : ℝ) ^ (q + 1)))) ≤ (q : ℝ) := by
    rw [show (1 : ℝ) / (2 * ((1 / 2 : ℝ) ^ (q + 1))) = (2 : ℝ) ^ q by
      rw [pow_succ, one_div_pow]
      field_simp, Real.log_pow]
    nlinarith [Nat.cast_nonneg (α := ℝ) q, real_log_two_le_one]
  have hB : (steps : ℝ) ≤ (1 / 2 : ℝ) ^ (q + 1) * (2 : ℝ) ^ (Nat.clog 2 steps + (q + 1)) := by
    rw [pow_add (2 : ℝ), ← mul_assoc, mul_comm ((1 / 2 : ℝ) ^ (q + 1)), mul_assoc, ← mul_pow]
    have hpow : (steps : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 steps := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) steps
    simpa using hpow
  exact (dist_eval_iterate_mixStepsFor_le hx le_rfl (by positivity) hlog hB).trans_eq (by
    rw [pow_succ]
    ring)

end Sampler

/-! ### Telescoping base estimator (`3 / 4`-accurate strict PPT) -/

section Telescoping

private def stageSamples (m W p : ℕ) : ℕ :=
  154 * m * (W + 1) * p ^ 2 + 1

private def stageMixSteps (m W D p : ℕ) : ℕ :=
  mixStepsFor m W D (Nat.clog 2 (12 * m * p * (W + 1)))

private def stagePrecisionBits (m W D p : ℕ) : ℕ :=
  Nat.clog 2 (24 * m * p * (W + 1) * stageMixSteps m W D p)

private noncomputable def stageHitPPT (x : UnaryWeightedGraph) (k steps B : ℕ) : ProbComp Bool :=
  (fun bs => !(bs.getD k false)) <$>
    OracleComp.iterate steps (monomerDimerStepPPT x (k + 1) B) (emptyMatchingBits (k + 1))

private theorem computableInPolyTime_stageSamples :
    ComputableInPolyTime
      (fun q : UnaryWeightedGraph × ℕ => stageSamples q.1.graph.edgeList.length q.1.maxNum q.2)
      (encProd encUnaryWeightedGraph encUnary) encUnary := by
  unfold stageSamples
  have hx := fst encUnaryWeightedGraph encUnary
  have hp := snd encUnaryWeightedGraph encUnary
  have hm := computableInPolyTime_edgeList_length.comp hx
  have hW := computableInPolyTime_maxNum.comp hx
  have hmul := unary_mul' (unary_mul' (unary_mul' (const 154) hm) (unary_add' hW (const 1)))
    (unary_mul' hp hp)
  convert unary_add' hmul (const 1) using 1
  funext q
  simp only [Function.comp_def]
  ring

/-- Base `3 / 4`-accurate telescoping estimator for `UnaryMonomerDimerPartitionFn x`:
estimates `∏_{k < m} Z(G_k, c) / Z(G_{k+1}, c) = Z(G, c)⁻¹` via independent stage trials and
returns `(a ^ m, hitProd)` (defaulting to `(1, 1)` when `m = 0` or `hitProd = 0`). -/
noncomputable def monomerDimerBasePPT (x : UnaryWeightedGraph) (p : ℕ) : ProbComp (ℕ × ℕ) :=
  let m := x.graph.edgeList.length
  if m = 0 then
    pure (1, 1)
  else
    let W := x.maxNum
    let D := x.maxDen
    let a := stageSamples m W p
    let steps := stageMixSteps m W D p
    let B := stagePrecisionBits m W D p
    (fun s : ℕ × ℕ => if s.2 = 0 then (1, 1) else (a ^ m, s.2)) <$>
      OracleComp.iterate m
        (fun s : ℕ × ℕ =>
          (fun c => (s.1 + 1, s.2 * c)) <$>
            OracleComp.countTrue a (stageHitPPT x s.1 steps B))
        (0, 1)

/-- On any graph with empty `edgeList`, `monomerDimerBasePPT x p = pure (1, 1)`. -/
@[simp, scoped grind =]
theorem monomerDimerBasePPT_of_edgeList_nil {x : UnaryWeightedGraph} (h : x.graph.edgeList = [])
    (p : ℕ) : monomerDimerBasePPT x p = pure (1, 1) := by
  simp [monomerDimerBasePPT, h]

private theorem pi_fin_snoc {α : Type*} [Finite α] {n : ℕ} (μ : Fin (n + 1) → PMF α) :
    (PMF.pi fun i : Fin n => μ i.castSucc).bind (fun v =>
      (μ (Fin.last n)).map (fun y => Fin.snoc v y)) = PMF.pi μ := by
  ext w
  rw [PMF.bind_map_apply_eq_of_unique _ (a₀ := Fin.init w) (b₀ := w (Fin.last n))
      (Fin.snoc_init_self w) fun v _ y _ h =>
      ⟨funext fun i => by simpa [Fin.init] using congrFun h i.castSucc,
       by simpa using congrFun h (Fin.last n)⟩,
    PMF.pi_apply, PMF.pi_apply, Fin.prod_univ_castSucc]
  rfl

private theorem eval_iterate_telescoping (x : UnaryWeightedGraph) (a steps B : ℕ) (j : ℕ) :
    ProbComp.eval (OracleComp.iterate j
        (fun s : ℕ × ℕ =>
          (fun c => (s.1 + 1, s.2 * c)) <$>
            OracleComp.countTrue a (stageHitPPT x s.1 steps B))
        (0, 1)) =
      (PMF.pi fun k : Fin j => PMF.pi fun _ : Fin a =>
          ProbComp.eval (stageHitPPT x k.val steps B)).map
        (fun samples => (j, ∏ k : Fin j, ∑ r : Fin a, (samples k r).toNat)) := by
  induction j with
  | zero => simp [PMF.map, Finset.univ_eq_empty, Function.comp_def]
  | succ j ih =>
    rw [OracleComp.iterate_succ, ProbComp.eval_bind, ih, PMF.bind_map]
    simp_rw [ProbComp.eval_map, ProbComp.eval_countTrue, PMF.map_comp, Function.comp_def]
    rw [← pi_fin_snoc (fun k : Fin (j + 1) => PMF.pi fun _ : Fin a =>
      ProbComp.eval (stageHitPPT x k.val steps B)), PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun v => (PMF.map_comp _ _ _).symm ▸
      congrArg (fun f => PMF.map f _) (funext fun y => by
        simp [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]))

private theorem eval_stageHit_toOuterMeasure_true {x : UnaryWeightedGraph} {k : ℕ}
    (hk : k < x.graph.edgeList.length) (steps B : ℕ) :
    ((ProbComp.eval (stageHitPPT x k steps B)).toOuterMeasure {true}).toReal =
      ((ProbComp.eval (OracleComp.iterate steps (monomerDimerStepFn x (k + 1) B)
          (emptyMatching (prefixGraph x.graph (k + 1))))).toOuterMeasure
        {M | edgeAt x.graph ⟨k, hk⟩ ∉ M.val}).toReal := by
  rw [stageHitPPT, ProbComp.eval_map, ← decodeMatching_emptyMatchingBits x.graph (k + 1),
    ← eval_map_decodeMatching_iterate_monomerDimerStepPPT (Nat.succ_le_of_lt hk) B steps
      (validMatchingBits_emptyMatchingBits x.graph (k + 1)),
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  refine congrArg ENNReal.toReal (PMF.toOuterMeasure_congr_on_support _ fun bs hsupp => ?_)
  simp [edgeAt_mem_decodeMatching_val_iff
    (validMatchingBits_of_mem_support_iterate (Nat.succ_le_of_lt hk) hsupp) ⟨k, hk⟩]

private theorem inv_relative_approx {Z w : ℝ} {p : ℕ} (hZ : 0 < Z) (hp : 0 < p)
    (hlo : (1 - 1 / (2 * (p : ℝ))) * Z⁻¹ ≤ w)
    (hhi : w ≤ (1 + 1 / (2 * (p : ℝ))) * Z⁻¹) :
    0 < w ∧ |w⁻¹ - Z| ≤ Z / (p : ℝ) := by
  have h1 := (div_le_iff₀ hZ).mp (by simpa only [← div_eq_mul_inv] using hlo)
  have h2 := (le_div_iff₀ hZ).mp (by simpa only [← div_eq_mul_inv] using hhi)
  have hhalf : (1 / 2 : ℝ) ≤ w * Z := by
    nlinarith [show (1 : ℝ) ≤ p by exact_mod_cast hp,
      show (1 / (2 * (p : ℝ))) * (2 * p) = 1 by field_simp]
  have hw : 0 < w := pos_of_mul_pos_left (by linarith) hZ.le
  refine ⟨hw, ?_⟩
  rw [show w⁻¹ - Z = (1 - w * Z) / w by field_simp, abs_div, abs_of_pos hw, div_le_iff₀ hw, abs_le]
  have hstep := div_le_div_of_nonneg_right hhalf (Nat.cast_nonneg (α := ℝ) p)
  have hrew : 1 / (2 * (p : ℝ)) = (1 / 2) / p ∧ Z / p * w = w * Z / p := ⟨by ring, by ring⟩
  exact ⟨by linarith, by linarith⟩

/-- **Edge-addition telescoping identity:** the product of consecutive prefix-graph
partition-function ratios equals `(UnaryMonomerDimerPartitionFn x : ℝ)⁻¹` (used here in place of
[JerrumSinclair1989] Section 4 Theorem 4.1's adaptive `G⁺`/`G⁻` reduction on p. 1163). -/
theorem prod_prefixGraph_monomerDimerPartitionFn_ratio (x : UnaryWeightedGraph) :
    ∏ k : Fin x.graph.edgeList.length,
      monomerDimerPartitionFn (prefixGraph x.graph k.val) x.edgeWeightReal /
        monomerDimerPartitionFn (prefixGraph x.graph (k.val + 1)) x.edgeWeightReal =
      (UnaryMonomerDimerPartitionFn x : ℝ)⁻¹ := by
  suffices ∀ j ≤ x.graph.edgeList.length,
      ∏ k : Fin j, monomerDimerPartitionFn (prefixGraph x.graph k.val) x.edgeWeightReal /
        monomerDimerPartitionFn (prefixGraph x.graph (k.val + 1)) x.edgeWeightReal =
        (monomerDimerPartitionFn (prefixGraph x.graph j) x.edgeWeightReal)⁻¹ by
    rw [this _ le_rfl, monomerDimerPartitionFn_congr (prefixGraph_length x.graph),
      ← cast_unaryMonomerDimerPartitionFn]
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le hj)]
    have hpos := (monomerDimerPartitionFn_pos (prefixGraph x.graph j)
      fun e _ => edgeWeightReal_nonneg x e).ne'
    field_simp [hpos]

/-- **Single-edge ratio lower bound:** on a positive unary-weighted graph, adding edge `k`
increases the monomer-dimer partition function by at most a factor `x.maxNum + 1`, giving the
polynomial stage-ratio floor for non-adaptive edge-addition telescoping. -/
theorem inv_add_one_maxNum_le_prefixGraph_partitionFn_ratio {x : UnaryWeightedGraph}
    (hx : x.IsPositive) (k : Fin x.graph.edgeList.length) :
    (1 : ℝ) / ((x.maxNum : ℝ) + 1) ≤
      monomerDimerPartitionFn (prefixGraph x.graph k.val) x.edgeWeightReal /
        monomerDimerPartitionFn (prefixGraph x.graph (k.val + 1)) x.edgeWeightReal := by
  have hce : x.edgeWeightReal (edgeAt x.graph k) ≤ (x.maxNum : ℝ) :=
    (x.edgeWeightReal_bounds hx (edgeAt x.graph k)).2.2
  have heG : edgeAt x.graph k ∈ (prefixGraph x.graph (k.val + 1)).edgeFinset :=
    (mem_edgeFinset_prefixGraph x.graph (k.val + 1)).mpr ⟨k, Nat.lt_succ_self _, rfl⟩
  have hbd := (monomerDimerPartitionFn_le_one_add_mul_deleteEdges
    (prefixGraph x.graph (k.val + 1)) (fun e _ => edgeWeightReal_nonneg x e) heG).2
  rw [monomerDimerPartitionFn_congr (prefixGraph_deleteEdges x.graph k.isLt)] at hbd
  rw [div_le_div_iff₀ (by positivity)
    (monomerDimerPartitionFn_pos _ fun e _ => edgeWeightReal_nonneg x e)]
  nlinarith [monomerDimerPartitionFn_pos (prefixGraph x.graph k.val)
    fun e _ => edgeWeightReal_nonneg x e]

private theorem stage_prob_error_le {x : UnaryWeightedGraph} (hx : x.IsPositive)
    {p : ℕ} (hp : 0 < p) (k : Fin x.graph.edgeList.length) :
    let m := x.graph.edgeList.length
    let r := monomerDimerPartitionFn (prefixGraph x.graph k.val) x.edgeWeightReal /
      monomerDimerPartitionFn (prefixGraph x.graph (k.val + 1)) x.edgeWeightReal
    |((ProbComp.eval (stageHitPPT x k.val (stageMixSteps m x.maxNum x.maxDen p)
        (stagePrecisionBits m x.maxNum x.maxDen p))).toOuterMeasure {true}).toReal - r| ≤
      (1 / (2 * (p : ℝ))) / (6 * (m : ℝ)) * r := by
  intro m r
  have hm_pos : 0 < m := Nat.zero_lt_of_lt k.isLt
  have hhc := x.edgeWeightReal_pos_prefix hx (k.val + 1)
  set s := stageMixSteps m x.maxNum x.maxDen p
  let N := 12 * m * p * (x.maxNum + 1)
  have hgibbs : ((monomerDimerGibbs (prefixGraph x.graph (k.val + 1)) x.edgeWeightReal
      hhc).toOuterMeasure {M | edgeAt x.graph k ∉ M.val}).toReal = r := by
    rw [PMF.toOuterMeasure_toReal_eq_sum_ite]
    simpa only [Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero,
      monomerDimerPartitionFn_congr (prefixGraph_deleteEdges x.graph k.isLt)] using
      sum_monomerDimerGibbs_notMem_edge _ hhc (edgeAt x.graph k)
  have hB : (s : ℝ) ≤ 1 / (2 * (N : ℝ)) * (2 : ℝ) ^ stagePrecisionBits m x.maxNum x.maxDen p := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact_mod_cast (show s * (2 * N) = 24 * m * p * (x.maxNum + 1) * s by ring).trans_le
      (Nat.le_pow_clog (by decide : 1 < 2) _)
  rw [eval_stageHit_toOuterMeasure_true k.isLt]
  conv_lhs => rw [← hgibbs]
  refine (PMF.abs_toOuterMeasure_toReal_sub_le_dist _ _ _).trans
    ((dist_eval_iterate_mixStepsFor_le hx (Nat.succ_le_of_lt k.isLt) (by positivity)
      (real_log_le_clog_two (by positivity)
        (by rw [show 1 / (2 * (1 / (2 * (N : ℝ)))) = N by field_simp])) hB).trans ?_)
  have hr : 1 / ((x.maxNum : ℝ) + 1) ≤ r :=
    inv_add_one_maxNum_le_prefixGraph_partitionFn_ratio hx k
  push_cast [N]
  field_simp at hr ⊢
  nlinarith

private theorem isPPTOn_monomerDimerBasePPT_loop :
    let encIn := encProd encUnaryWeightedGraph encUnary
    IsPPTOn encIn (encProd encUnary encNat) (fun q : UnaryWeightedGraph × ℕ =>
      let m := q.1.graph.edgeList.length
      let a := stageSamples m q.1.maxNum q.2
      let steps := stageMixSteps m q.1.maxNum q.1.maxDen q.2
      let B := stagePrecisionBits m q.1.maxNum q.1.maxDen q.2
      OracleComp.iterate m
        (fun s : ℕ × ℕ =>
          (fun c => (s.1 + 1, s.2 * c)) <$>
            OracleComp.countTrue a (stageHitPPT q.1 s.1 steps B))
        (0, 1)) := by
  intro encIn
  let encSt := encProd encUnary encNat
  let encPair := encProd encIn encSt
  have hx := fst encUnaryWeightedGraph encUnary
  have hp := snd encUnaryWeightedGraph encUnary
  have hm := computableInPolyTime_edgeList_length.comp hx
  have hW := computableInPolyTime_maxNum.comp hx
  have ha := computableInPolyTime_stageSamples
  have hsteps := computableInPolyTime_mixStepsFor hm hW (computableInPolyTime_maxDen.comp hx)
    (binary_clog_two.comp (unary_to_binary.comp
      (unary_mul' (unary_mul' (unary_mul' (const 12) hm) hp) (unary_add' hW (const 1)))))
  have hB : ComputableInPolyTime
      (fun q : UnaryWeightedGraph × ℕ =>
        stagePrecisionBits q.1.graph.edgeList.length q.1.maxNum q.1.maxDen q.2) encIn encUnary :=
    binary_clog_two.comp (unary_to_binary.comp
      (unary_mul' (unary_mul' (unary_mul' (unary_mul' (const 24) hm) hp)
        (unary_add' hW (const 1))) hsteps))
  have hitPPT : IsPPTOn encPair encBool (fun p : (UnaryWeightedGraph × ℕ) × (ℕ × ℕ) =>
      stageHitPPT p.1.1 p.2.1
        (stageMixSteps p.1.1.graph.edgeList.length p.1.1.maxNum p.1.1.maxDen p.1.2)
        (stagePrecisionBits p.1.1.graph.edgeList.length p.1.1.maxNum p.1.1.maxDen p.1.2)) := by
    refine (isPPTOn_simulate_monomerDimerStepPPT.preprocess
      ((hx.comp (fst encIn encSt)).prod
        ((unary_add' (snd encIn encSt).fst' (const 1)).prod
          ((hsteps.comp (fst encIn encSt)).prod (hB.comp (fst encIn encSt)))))).map_with
      (f := fun p bs => !(bs.getD p.2.1 false)) ?_
    simpa only [Function.comp_def] using bool_not.comp
      (bitsGetDWithInput (snd encPair encBits)
        (((snd encIn encSt).fst').comp (fst encPair encBits)) false)
  have hstep : IsPPTOn encPair encSt (fun p : (UnaryWeightedGraph × ℕ) × (ℕ × ℕ) =>
      (fun c => (p.2.1 + 1, p.2.2 * c)) <$>
        OracleComp.countTrue (stageSamples p.1.1.graph.edgeList.length p.1.1.maxNum p.1.2)
          (stageHitPPT p.1.1 p.2.1
            (stageMixSteps p.1.1.graph.edgeList.length p.1.1.maxNum p.1.1.maxDen p.1.2)
            (stagePrecisionBits p.1.1.graph.edgeList.length p.1.1.maxNum p.1.1.maxDen p.1.2))) := by
    refine (hitPPT.countTrue (ha.comp (fst encIn encSt))).map_with
      (f := fun p c => (p.2.1 + 1, p.2.2 * c)) ?_
    simpa only [Function.comp_def] using
      (unary_add' (((snd encIn encSt).fst').comp (fst encPair encUnary)) (const 1)).prod
        (binary_mul' (((snd encIn encSt).snd').comp (fst encPair encUnary))
          (unary_to_binary.comp (snd encPair encUnary)))
  refine (IsPPTOn.iterateWith_spec hm (const (0, 1)) hstep
    (fun q i s => s.1 = i ∧ s.2 ≤ (stageSamples q.1.graph.edgeList.length q.1.maxNum q.2) ^ i)
    (fun _ => ⟨rfl, by simp⟩)
    (fun q i s _ ⟨hs1, hs2⟩ next hnext => by
      rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hnext
      obtain ⟨c, hc_supp, rfl⟩ := hnext
      exact ⟨by omega, Nat.pow_succ _ _ ▸ Nat.mul_le_mul hs2 (ProbComp.countTrue_le _ _ hc_supp)⟩)
    (hm.prod (binary_pow' (unary_to_binary.comp ha) hm)).polyBounded_length
    (fun q i s hi ⟨hs1, hs2⟩ => ?_)).1
  have h1 : (encUnary s.1).length ≤ (encUnary q.1.graph.edgeList.length).length := by
    simpa [encUnary_apply, hs1] using hi
  have h2 : (encNat s.2).length ≤
      (encNat ((stageSamples q.1.graph.edgeList.length q.1.maxNum q.2) ^
        q.1.graph.edgeList.length)).length := by
    rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
    exact Nat.size_le_size (hs2.trans (Nat.pow_le_pow_right (by simp [stageSamples]) hi))
  simp only [Function.comp_def, length_encProd]
  omega

/-- `monomerDimerBasePPT` is strict PPT in `(x, p)` with unary `p` and binary `(num, den)`
output. -/
@[program_certificate]
theorem isPPTOn_monomerDimerBasePPT :
    IsPPTOn (encProd encUnaryWeightedGraph encUnary) (encProd encNat encNat)
      (Function.uncurry monomerDimerBasePPT) := by
  let encIn := encProd encUnaryWeightedGraph encUnary
  let encSt := encProd encUnary encNat
  have hm := computableInPolyTime_edgeList_length.comp (fst encUnaryWeightedGraph encUnary)
  have ham := binary_pow' (unary_to_binary.comp computableInPolyTime_stageSamples) hm
  have hpost : ComputableInPolyTime
      (fun p : (UnaryWeightedGraph × ℕ) × (ℕ × ℕ) =>
        if p.2.2 = 0 then (1, 1)
        else ((stageSamples p.1.1.graph.edgeList.length p.1.1.maxNum p.1.2) ^
          p.1.1.graph.edgeList.length, p.2.2))
      (encProd encIn encSt) (encProd encNat encNat) := by
    have hite := (binary_le' (snd encIn encSt).snd' (const 0)).ite_decide (const (1, 1))
      ((ham.comp (fst encIn encSt)).prod (snd encIn encSt).snd')
    convert hite using 1
    funext p
    simp
  unfold Function.uncurry monomerDimerBasePPT
  exact IsPPTOn.ite (hm.decide_eq' (const 0)) (const (1, 1)).isPPTOn
    (isPPTOn_monomerDimerBasePPT_loop.map_with hpost)

private theorem productEstimate_bool_eq {m a : ℕ} (samples : Fin m → Fin a → Bool) :
    PMF.productEstimate (fun _ : Fin m => ({true} : Set Bool)) samples =
      ((∏ k : Fin m, ∑ j : Fin a, (samples k j).toNat : ℕ) : ℝ) / ((a ^ m : ℕ) : ℝ) := by
  simp only [PMF.productEstimate_eq, PMF.empiricalFrequency_eq, Set.mem_singleton_iff,
    Nat.cast_prod, Nat.cast_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  refine congrArg (· / ((a : ℝ) ^ m)) (Finset.prod_congr rfl fun k _ => ?_)
  push_cast
  exact Finset.sum_congr rfl fun j _ => by cases samples k j <;> simp

/-- **`3 / 4`-accuracy of `monomerDimerBasePPT`**: on any positive `UnaryWeightedGraph x` and
`0 < p`, `monomerDimerBasePPT x p` outputs a pair `(num, den)` with `0 < den` and relative error
at most `1 / p` around `UnaryMonomerDimerPartitionFn x` with probability at least `3 / 4`. -/
theorem approx_monomerDimerBasePPT {x : UnaryWeightedGraph} (hx : x.IsPositive)
    {p : ℕ} (hp : 0 < p) :
    (3 / 4 : ℝ) ≤ Pr[ProbComp.eval (monomerDimerBasePPT x p),
      {out | 0 < out.2 ∧
        |(out.1 : ℝ) / (out.2 : ℝ) - (UnaryMonomerDimerPartitionFn x : ℝ)| ≤
          (UnaryMonomerDimerPartitionFn x : ℝ) / (p : ℝ)}] := by
  let m := x.graph.edgeList.length
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · simpa [monomerDimerBasePPT_of_edgeList_nil (List.eq_nil_of_length_eq_zero hm0),
      unaryMonomerDimerPartitionFn_of_edgeList_nil (List.eq_nil_of_length_eq_zero hm0),
      PMF.toOuterMeasure_pure_apply] using (by norm_num : (3 / 4 : ℝ) ≤ 1)
  · set a := stageSamples m x.maxNum p
    have hconc := PMF.le_toOuterMeasure_productEstimate
      (fun k : Fin m => ProbComp.eval (stageHitPPT x k.val (stageMixSteps m x.maxNum x.maxDen p)
        (stagePrecisionBits m x.maxNum x.maxDen p)))
      (fun _ => {true})
      (fun k : Fin m => monomerDimerPartitionFn (prefixGraph x.graph k.val) x.edgeWeightReal /
        monomerDimerPartitionFn (prefixGraph x.graph (k.val + 1)) x.edgeWeightReal)
      (b := 1 / ((x.maxNum : ℝ) + 1)) (ε := 1 / (2 * (p : ℝ))) (η := 1 / 4) (a := a)
      (by positivity) (inv_add_one_maxNum_le_prefixGraph_partitionFn_ratio hx) (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith [show (1 : ℝ) ≤ p by exact_mod_cast hp]))
      (by norm_num) (fun k => by simpa [Fintype.card_fin] using stage_prob_error_le hx hp k) (by
        have ha : (154 * m * (x.maxNum + 1) * p ^ 2 : ℝ) ≤ a := by exact_mod_cast Nat.le_succ _
        rw [Fintype.card_fin]
        field_simp
        nlinarith)
    rw [monomerDimerBasePPT, ite_eq_right hm_pos.ne', ProbComp.eval_map, eval_iterate_telescoping,
      PMF.map_comp, PMF.toOuterMeasure_map_apply]
    refine (by norm_num : (3 / 4 : ℝ) = 1 - 1 / 4).trans_le (hconc.trans
      (PMF.toOuterMeasure_toReal_mono _ fun samples hsamples => ?_))
    rw [Set.mem_ofPred_eq, prod_prefixGraph_monomerDimerPartitionFn_ratio x,
      productEstimate_bool_eq] at hsamples
    obtain ⟨hwpos, habs⟩ := inv_relative_approx (Rat.cast_pos.mpr
      (zero_lt_one.trans_le (one_le_unaryMonomerDimerPartitionFn x))) hp hsamples.1 hsamples.2
    have hhp : (∏ k : Fin m, ∑ j : Fin a, (samples k j).toNat) ≠ 0 := fun h0 => by
      simp [h0] at hwpos
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, ite_eq_right hhp]
    exact ⟨Nat.pos_of_ne_zero hhp, by simpa [a, inv_div] using habs⟩

end Telescoping

/-! ### JS89 Corollary 4.5: unweighted matching-count FPRAS -/

section MatchingCountFPRAS

/-- **Matching-count FPRAS** ([JerrumSinclair1989], Section 4, Corollary 4.5, p. 1166):
median-of-runs boosting of `monomerDimerBasePPT (UnaryWeightedGraph.unit G)`. -/
noncomputable def matchingCountPPT (G : Graph) (p t : ℕ) : ProbComp (ℕ × ℕ) :=
  medianBoost (fun H => monomerDimerBasePPT (UnaryWeightedGraph.unit H)) G p t

/-- Unfolding of `matchingCountPPT`. -/
theorem matchingCountPPT_eq (G : Graph) (p t : ℕ) :
    matchingCountPPT G p t =
      medianBoost (fun H => monomerDimerBasePPT (UnaryWeightedGraph.unit H)) G p t := by rfl

/-- **JS89 Corollary 4.5 (unweighted matching count):** `matchingCountPPT` is an `IsFPRAS` for
`GraphMatchingCount` under `encGraph`. -/
theorem graphMatchingCount_isFPRAS : IsFPRAS encGraph GraphMatchingCount matchingCountPPT := by
  have hunit : ComputableInPolyTime UnaryWeightedGraph.unit encGraph encUnaryWeightedGraph := by
    unfold UnaryWeightedGraph.unit
    exact encUnaryWeightedGraph_mk_polyTime id' (const []) (const [])
  have hbase : IsPPTOn (encProd encGraph encUnary) (encProd encNat encNat)
      (Function.uncurry fun H => monomerDimerBasePPT (UnaryWeightedGraph.unit H)) :=
    isPPTOn_monomerDimerBasePPT.preprocess
      (prepare := fun q : Graph × ℕ => (UnaryWeightedGraph.unit q.1, q.2))
      ((hunit.comp (fst encGraph encUnary)).prod (snd encGraph encUnary))
  refine IsFPRAS.of_threeQuarters hbase fun G p hp => ?_
  have hacc := approx_monomerDimerBasePPT (UnaryWeightedGraph.isPositive_unit G) hp
  rw [unaryMonomerDimerPartitionFn_unit G] at hacc
  exact hacc.trans (PMF.toOuterMeasure_toReal_mono _ fun out hout => by
    simpa [ApproxWithin] using hout)

/-- **JS89 Corollary 4.5:** `GraphMatchingCount ∈ FPRAS encGraph`. -/
theorem graphMatchingCount_mem_FPRAS : GraphMatchingCount ∈ FPRAS encGraph :=
  ⟨matchingCountPPT, graphMatchingCount_isFPRAS⟩

/-- Real-parameter `(ε, δ)` guarantee for `matchingCountPPT`. -/
theorem approx_matchingCountPPT (G : Graph) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    1 - δ ≤ Pr[ProbComp.eval (matchingCountPPT G ⌈ε⁻¹⌉₊ (Nat.clog 2 ⌈δ⁻¹⌉₊)),
      {out | 0 < out.2 ∧
        |(out.1 : ℝ) / (out.2 : ℝ) - (GraphMatchingCount G : ℝ)| ≤
          ε * (GraphMatchingCount G : ℝ)}] :=
  graphMatchingCount_isFPRAS.approx G hε hδ

end MatchingCountFPRAS

/-! ### JS89 Corollary 4.4: unary-weighted monomer-dimer partition-function FPRAS -/

section MonomerDimerRatFPRAS

private theorem isRatFPRAS_of_threeQuarters {α : Type} {enc : α ↪ List Bool} {f : α → ℚ}
    (hf : ∀ x, 0 ≤ f x) {A : α → ℕ → ProbComp (ℕ × ℕ)}
    (hPPT : IsPPTOn (encProd enc encUnary) (encProd encNat encNat) (Function.uncurry A))
    (hacc : ∀ x p, 0 < p → (3 / 4 : ℝ) ≤ Pr[ProbComp.eval (A x p),
      {out | 0 < out.2 ∧ |(out.1 : ℝ) / (out.2 : ℝ) - (f x : ℝ)| ≤ (f x : ℝ) / (p : ℝ)}]) :
    IsRatFPRAS enc f
      (fun x p t => (fun q => Rat.divInt (q.1 : ℤ) (q.2 : ℤ)) <$> medianBoost A x p t) := by
  rw [isRatFPRAS_iff]
  refine ⟨?_, ?_⟩
  · have hcnt : ComputableInPolyTime (fun a : α × ℕ × ℕ => 2 * (3 * a.2.2 + 1))
        (encProd enc (encProd encUnary encUnary)) encUnary := by polytime
    have hres := (((hPPT.preprocess (prepare := fun a : α × ℕ × ℕ => (a.1, a.2.1))
      (by polytime)).replicate hcnt).map computableInPolyTime_medianRatPair).map
      (rat_divInt' (intBin_natCast.comp (fst encNat encNat))
        (intBin_natCast.comp (snd encNat encNat)))
    convert hres using 1
    funext ⟨x, p, t⟩
    simp [Function.uncurry, medianBoost_eq]
  · intro x p t hp
    classical
    set r := 3 * t + 1
    let L : ℝ := (f x : ℝ) - (f x : ℝ) / (p : ℝ)
    let U : ℝ := (f x : ℝ) + (f x : ℝ) / (p : ℝ)
    let inIcc : ℕ × ℕ → Prop := fun q => L ≤ ratPairVal q ∧ ratPairVal q ≤ U
    let miss : ℕ × ℕ → Bool := fun q => decide (¬ inIcc q)
    have hmiss : (((ProbComp.eval (A x p)).map miss) true).toReal ≤ 1 / 4 := by
      have hgood : (3 / 4 : ℝ) ≤ ((ProbComp.eval (A x p)).toOuterMeasure {q | inIcc q}).toReal :=
        (hacc x p hp).trans (PMF.toOuterMeasure_toReal_mono _ fun q hq => by
          have habs := abs_sub_le_iff.mp hq.2
          simp only [Set.mem_ofPred_eq, inIcc, L, U, ratPairVal_eq]
          exact ⟨sub_le_comm.mp habs.2, sub_le_iff_le_add'.mp habs.1⟩)
      have hcompl := PMF.toOuterMeasure_toReal_compl (ProbComp.eval (A x p)) {q | inIcc q}
      simp only [Set.compl_ofPred] at hcompl
      rw [PMF.map_decide_apply_true, hcompl]
      exact (sub_le_sub_left hgood 1).trans_eq (by norm_num)
    have htail : ((ProbComp.eval (medianBoost A x p t)).toOuterMeasure
        {q | ¬ inIcc q}).toReal ≤ (1 / 2 : ℝ) ^ t := by
      have hinc : {v : Fin (2 * r) → ℕ × ℕ | ¬ inIcc (medianRatPair (List.ofFn v))} ⊆
          (fun v i => miss (v i)) ⁻¹'
            {w | r ≤ (Finset.univ.filter fun i => w i = true).card} := fun v hv => by
        by_contra hlt
        rw [Set.mem_preimage, Set.mem_ofPred_eq, not_le] at hlt
        exact hv (medianRatPair_mem_Icc_of_countP_lt (r := r) (L := L) (U := U) List.length_ofFn
          ((List.countP_ofFn v miss).trans_lt hlt))
      have hpow : (4 * (1 / 4 : ℝ) * (1 - 1 / 4)) ^ r ≤ (1 / 2 : ℝ) ^ t := by
        rw [show (4 * (1 / 4 : ℝ) * (1 - 1 / 4)) ^ r = ((3 / 4 : ℝ) ^ 3) ^ t * (3 / 4 : ℝ) by
          simp only [r, pow_succ, pow_mul]
          norm_num]
        exact (mul_le_of_le_one_right (by positivity) (by norm_num)).trans
          (pow_le_pow_left₀ (by positivity) (by norm_num) t)
      rw [medianBoost_eq, ProbComp.eval_map, ProbComp.eval_replicate_iid, PMF.map_comp,
        PMF.toOuterMeasure_map_apply]
      refine (PMF.toOuterMeasure_toReal_mono _ hinc).trans ?_
      rw [← PMF.toOuterMeasure_map_apply, ← PMF.iid_map]
      exact (PMF.iid_card_ge_le hmiss (by norm_num) r).trans hpow
    rw [ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
    have hcompl := PMF.toOuterMeasure_toReal_compl (ProbComp.eval (medianBoost A x p t))
      {q | inIcc q}
    simp only [Set.compl_ofPred] at hcompl
    rw [hcompl] at htail
    refine (sub_le_comm.mp htail).trans (PMF.toOuterMeasure_toReal_mono _ fun q hq => by
      rw [Set.mem_preimage, Set.mem_ofPred_eq, approxWithinRat_iff_of_nonneg (hf x),
        Rat.divInt_eq_div]
      push_cast
      simp only [Set.mem_ofPred_eq, inIcc, L, U, ratPairVal_eq] at hq
      exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr hq.2, sub_le_comm.mp hq.1⟩)

/-- **Unary-weighted monomer-dimer partition-function FPRAS** ([JerrumSinclair1989], Section 4,
Corollary 4.4, p. 1166): median-of-runs boosting of `monomerDimerBasePPT` followed by `Rat.divInt`
conversion into `encRat`. -/
noncomputable def monomerDimerPartitionFnPPT (x : PositiveUnaryWeightedGraph) (p t : ℕ) :
    ProbComp ℚ :=
  (fun q => Rat.divInt (q.1 : ℤ) (q.2 : ℤ)) <$>
    medianBoost (fun y : PositiveUnaryWeightedGraph => monomerDimerBasePPT y.val) x p t

/-- Unfolding of `monomerDimerPartitionFnPPT`. -/
theorem monomerDimerPartitionFnPPT_eq (x : PositiveUnaryWeightedGraph) (p t : ℕ) :
    monomerDimerPartitionFnPPT x p t =
      (fun q => Rat.divInt (q.1 : ℤ) (q.2 : ℤ)) <$>
        medianBoost (fun y : PositiveUnaryWeightedGraph => monomerDimerBasePPT y.val) x p t := by
  rfl

/-- **JS89 Corollary 4.4 (unary-weighted monomer-dimer partition function):**
`monomerDimerPartitionFnPPT` is an `IsRatFPRAS` for `UnaryMonomerDimerPartitionFn` on
`PositiveUnaryWeightedGraph` under `encPositiveUnaryWeightedGraph`. -/
theorem unaryMonomerDimerPartitionFn_isRatFPRAS :
    IsRatFPRAS encPositiveUnaryWeightedGraph
      (fun x => UnaryMonomerDimerPartitionFn x.val) monomerDimerPartitionFnPPT := by
  have hval : ComputableInPolyTime (Subtype.val : PositiveUnaryWeightedGraph → UnaryWeightedGraph)
      encPositiveUnaryWeightedGraph encUnaryWeightedGraph :=
    ComputableInPolyTime.of_enc_eq id' fun _ => rfl
  have hbase : IsPPTOn (encProd encPositiveUnaryWeightedGraph encUnary) (encProd encNat encNat)
      (Function.uncurry fun y : PositiveUnaryWeightedGraph => monomerDimerBasePPT y.val) :=
    isPPTOn_monomerDimerBasePPT.preprocess
      (prepare := fun q : PositiveUnaryWeightedGraph × ℕ => (q.1.val, q.2))
      ((hval.comp (fst encPositiveUnaryWeightedGraph encUnary)).prod
        (snd encPositiveUnaryWeightedGraph encUnary))
  unfold monomerDimerPartitionFnPPT
  exact isRatFPRAS_of_threeQuarters (enc := encPositiveUnaryWeightedGraph)
    (fun x => zero_le_one.trans (one_le_unaryMonomerDimerPartitionFn x.val))
    hbase (fun x p hp => approx_monomerDimerBasePPT x.property hp)

/-- Real-parameter `(ε, δ)` guarantee for `monomerDimerPartitionFnPPT`. -/
theorem approx_monomerDimerPartitionFnPPT (x : PositiveUnaryWeightedGraph)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    1 - δ ≤ Pr[ProbComp.eval (monomerDimerPartitionFnPPT x ⌈ε⁻¹⌉₊ (Nat.clog 2 ⌈δ⁻¹⌉₊)),
      {out | |(out : ℝ) - (UnaryMonomerDimerPartitionFn x.val : ℝ)| ≤
        ε * (UnaryMonomerDimerPartitionFn x.val : ℝ)}] :=
  unaryMonomerDimerPartitionFn_isRatFPRAS.approx_of_nonneg x
    (zero_le_one.trans (one_le_unaryMonomerDimerPartitionFn x.val)) hε hδ

end MonomerDimerRatFPRAS

/-! ### Concrete non-vacuity and boundary witnesses -/

/-- Empty-graph witness: `GraphMatchingCount ⟨[], []⟩ = 1` and
`UnaryMonomerDimerPartitionFn (UnaryWeightedGraph.unit ⟨[], []⟩) = 1`. -/
private example :
    let G : Graph := ⟨[], []⟩
    GraphMatchingCount G = 1 ∧
    UnaryMonomerDimerPartitionFn (UnaryWeightedGraph.unit G) = 1 := by
  intro G
  have hnil : G.edgeList = [] := by decide
  exact ⟨graphMatchingCount_of_edgeList_nil hnil,
    unaryMonomerDimerPartitionFn_of_edgeList_nil hnil⟩

/-- Non-vacuity witness on `K₂` (`vertices = [0, 1]`, `edges = [(0, 1)]`): unweighted
`GraphMatchingCount = 2`, weighted `3 / 2` has `UnaryMonomerDimerPartitionFn = 5 / 2`, and
`approx_matchingCountPPT` / `approx_monomerDimerPartitionFnPPT` hold at `ε = 1 / 2, δ = 1 / 4`. -/
private example :
    let G : Graph := ⟨[0, 1], [(0, 1)]⟩
    let x : UnaryWeightedGraph := ⟨G, [3], [2]⟩
    ∃ hx : x.IsPositive,
      GraphMatchingCount G = 2 ∧
      UnaryMonomerDimerPartitionFn x = 5 / 2 ∧
      (3 / 4 : ℝ) ≤ Pr[ProbComp.eval (matchingCountPPT G ⌈(1 / 2 : ℝ)⁻¹⌉₊
          (Nat.clog 2 ⌈(1 / 4 : ℝ)⁻¹⌉₊)),
        {out | 0 < out.2 ∧
          |(out.1 : ℝ) / (out.2 : ℝ) - (2 : ℝ)| ≤ (1 / 2 : ℝ) * (2 : ℝ)}] ∧
      (3 / 4 : ℝ) ≤ Pr[ProbComp.eval (monomerDimerPartitionFnPPT ⟨x, hx⟩
          ⌈(1 / 2 : ℝ)⁻¹⌉₊ (Nat.clog 2 ⌈(1 / 4 : ℝ)⁻¹⌉₊)),
        {out | |(out : ℝ) - (5 / 2 : ℝ)| ≤ (1 / 2 : ℝ) * (5 / 2 : ℝ)}] := by
  intro G x
  have hx : x.IsPositive :=
    (UnaryWeightedGraph.isPositive_iff x).mpr
      ⟨fun a ha => by
          simp only [x, List.mem_cons, List.not_mem_nil, or_false] at ha
          omega,
       fun b hb => by
          simp only [x, List.mem_cons, List.not_mem_nil, or_false] at hb
          omega⟩
  have hlen : G.edgeList.length = 1 := by decide
  set e₀ := edgeAt G ⟨0, by omega⟩
  have he₀ : e₀ ∈ G.induced.edgeFinset := edgeAt_mem_edgeFinset G ⟨0, by omega⟩
  have hE : G.induced.edgeFinset = {e₀} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨he₀, fun e he => by
      obtain ⟨i, rfl⟩ := edgeAt_surj G he
      exact congrArg (edgeAt G) (Fin.ext (by omega))⟩
  have hM1 : IsEdgeMatching G.induced {e₀} :=
    ⟨by rw [hE], fun a ha b hb hab => absurd ((Finset.mem_singleton.mp ha).trans
      (Finset.mem_singleton.mp hb).symm) hab⟩
  have huniv : (Finset.univ : Finset (GraphMatching G.induced)) =
      {emptyMatching G.induced, ⟨{e₀}, hM1⟩} := by
    ext M
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Finset.subset_singleton_iff.mp (hE ▸ M.property.1) with h0 | h1
    · exact Or.inl (Subtype.ext (h0.trans (emptyMatching_val G.induced).symm))
    · exact Or.inr (Subtype.ext h1)
  have hne : emptyMatching G.induced ≠ ⟨{e₀}, hM1⟩ := fun h => by
    have hval := congrArg Subtype.val h
    rw [emptyMatching_val] at hval
    exact (Finset.singleton_nonempty e₀).ne_empty hval.symm
  have hcnt : GraphMatchingCount G = 2 := by
    rw [graphMatchingCount_eq, Fintype.card, huniv, Finset.card_pair hne]
  have hZ : UnaryMonomerDimerPartitionFn x = 5 / 2 := by
    rw [unaryMonomerDimerPartitionFn_eq, huniv, Finset.sum_pair hne, emptyMatching_val,
      Finset.prod_empty, Finset.prod_singleton]
    have hw : x.edgeWeightRat e₀ = 3 / 2 := by
      simpa [e₀, x] using x.edgeWeightRat_edgeAt ⟨0, by simp [x, hlen]⟩
    rw [hw]
    norm_num
  refine ⟨hx, hcnt, hZ, ?_, ?_⟩
  · have h1 := approx_matchingCountPPT G (ε := 1 / 2) (δ := 1 / 4) (by norm_num) (by norm_num)
    rw [hcnt] at h1
    have h1' : (3 / 4 : ℝ) ≤ 1 - 1 / 4 := by norm_num
    exact h1'.trans (by simpa using h1)
  · have h2 := approx_monomerDimerPartitionFnPPT ⟨x, hx⟩ (ε := 1 / 2) (δ := 1 / 4)
      (by norm_num) (by norm_num)
    rw [hZ] at h2
    have h2' : (3 / 4 : ℝ) = 1 - 1 / 4 := by norm_num
    exact h2'.trans_le (by simpa using h2)

/-- Negative boundary witness: a zero edge-weight numerator is rejected by
`UnaryWeightedGraph.IsPositive` and excluded from `PositiveUnaryWeightedGraph`. -/
private example : ¬ (⟨⟨[0, 1], [(0, 1)]⟩, [0], [1]⟩ : UnaryWeightedGraph).IsPositive := by
  intro h
  exact (Nat.lt_irrefl 0) (((UnaryWeightedGraph.isPositive_iff _).mp h).1 0 List.mem_cons_self)

end Cslib.Complexity
