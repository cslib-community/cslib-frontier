/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Optimization.SDP.Cardinality.MaxBisection
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Foundations.Probability.BoundedExpectation
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Raghavendra--Tan Min-Bisection, `α`-Balanced Separator, and Cardinality `k`-CSP Rounding

Formalizes two Layer-3 convergence results of Raghavendra and Tan [RaghavendraTan2012]:
1. **Theorem 1.2 (pp. 4, 14) for Min-Bisection and `α`-Balanced Separator:** given a feasible
   `r`-round Lasserre solution (`r ≥ exactCardCutRounds β δ`) of objective at most `ε`, Theorem 4.6
   conditioning + Algorithm 5.3 (Lemma 5.4 + Jensen for `√·` + HGR variance) + Section 5.4
   rebalancing yields an exact bisection (or `α`-balanced separator) cutting at most
   `(√2 + 1) * √ε + δ`.
2. **General Global-Cardinality `k`-CSP Conditioning and Rounding (Sections 3--4, pp. 7--11):**
   any `(l + m)`-round Lasserre solution (`m ≥ ⌈2 log₂ |D| / α²⌉ + 1`) conditions to an
   `α`-independent `l`-round solution preserving all `|D|` cardinalities; any marginal-preserving
   pairwise-covariance-controlled rounding scheme concentrates all `|D|` cardinalities
   simultaneously and extracts an `η`-balanced assignment preserving expected objective.

## Main definitions

* `AlphaBalancedSeparatorInstance`: weighted-edge (uniform-vertex) loopless undirected graph with
  `0 < targetCard ≤ |V| / 2`, together with `BisectionInstance.toAlphaBalancedSeparatorInstance`
  projecting the shared `BisectionInstance` (`|V| = 2 * targetCard`) into it.
* `AlphaBalancedSeparatorInstance.IsBalancedSeparator`, `alphaBalancedSeparatorOpt`,
  `BisectionInstance.minBisectionOpt`: exact separator predicate and minimization optima.
* `roundedLabelWeight`, `pairIndicatorCov`: per-label rounded weight and indicator covariance.

## Main results

* `BisectionInstance.minBisection_round_of_sol`,
  `BisectionInstance.minBisection_round_of_lasserreMinOpt`,
  `BisectionInstance.minBisectionOpt_le_sqrt_lasserreMinOpt` (**RT12 Theorem 1.2**).
* `AlphaBalancedSeparatorInstance.alphaBalancedSeparator_round_of_sol`,
  `AlphaBalancedSeparatorInstance.alphaBalancedSeparator_round_of_lasserreMinOpt`,
  `AlphaBalancedSeparatorInstance.alphaBalancedSeparatorOpt_le_sqrt_lasserreMinOpt`
  (**RT12 Theorem 1.2** for `α`-Balanced Separator).
* `weightedBalance_minCut_round_of_sol`: weighted-vertex `η`-approximate-balance Min-Cut.
* `variance_roundedLabelWeight_le_of_pairCov`, `prob_not_isEpsBalanced_le_of_pairCov`,
  `cardinalityGCSP_conditioning_and_rounding_max`, `cardinalityGCSP_conditioning_and_rounding_min`:
  general global-cardinality `k`-CSP conditioning, concentration, and extraction.

## Scope and limitations

Matching `MaxBisection`, `InformationConditioning`, and `GoemansWilliamsonCurve`, all theorems take
a supplied feasible `r`-round local-moment `LasserreSolution` (or bound `lasserreMinOpt r`) and
prove noncomputable distributional/existential or integrality-gap rounding guarantees with explicit
`O(poly(1 / δ))` round bounds. Polynomial-time SDP solving and algorithmic Gaussian sampling are
left open. `BisectionInstance` and `AlphaBalancedSeparatorInstance` theorems guarantee exact
uniform-vertex cardinality (`S.card = m`), whereas `weightedBalance_minCut_round_of_sol` and
`cardinalityGCSP_conditioning_and_rounding_{max,min}` target `η`-approximate weighted-vertex
balance (`CardinalitySpec.IsEpsBalanced η`).

## Attribution

Clean-room formalization building on Apache-2.0 `CslibFrontier` modules by Christian Reitwiessner
(`Sqrt`), Samuel Schlesinger (`Sqrt`, `BoundedExpectation`, `Lasserre`, `InformationConditioning`,
`ThresholdRounding`, `MaxBisection`, `BasicCSP`, `GoemansWilliamsonBridge`, `WeightedCut`), and
Renfei Zhou (`WeightedCut`).

## References

* [P. Raghavendra, N. Tan, *Approximating CSPs with Global Cardinality Constraints Using SDP
  Hierarchies*][RaghavendraTan2012], Theorem 1.2 and Sections 3--5 (pp. 4, 7--14).
-/

public section

open Finset MeasureTheory ProbabilityTheory Real Set
open Cslib.ForMathlib.ProbabilityTheory
open scoped RealInnerProductSpace BigOperators

namespace Cslib.Algorithms.Optimization.SDP.Cardinality

/-! ### `α`-Balanced Separator and Min-Bisection instances and optima -/

/-- `α`-Balanced Separator instance: `AlphaMaxCutInstance` with `2 * targetCard ≤ |V|`
[RaghavendraTan2012, Theorem 1.2, p. 4]. -/
structure AlphaBalancedSeparatorInstance (V : Type*) [Fintype V] extends AlphaMaxCutInstance V where
  /-- Balance threshold satisfies `2 * targetCard ≤ |V|` (`α ≤ 1 / 2`). -/
  two_mul_targetCard_le : 2 * targetCard ≤ Fintype.card V

namespace AlphaBalancedSeparatorInstance
variable {V : Type*} [Fintype V]

/-- For an `α`-Balanced Separator instance, `balanceParam = targetCard / |V|`. -/
@[simp, scoped grind =] theorem balanceParam_eq (G : AlphaBalancedSeparatorInstance V) :
    G.toAlphaMaxCutInstance.balanceParam = (G.targetCard : ℝ) / Fintype.card V := by
  have hle : (G.targetCard : ℝ) / Fintype.card V ≤ 1 - (G.targetCard : ℝ) / Fintype.card V := by
    have hcast : 2 * (G.targetCard : ℝ) ≤ Fintype.card V := by
      exact_mod_cast G.two_mul_targetCard_le
    rw [le_sub_iff_add_le, ← two_mul, mul_div_assoc', div_le_one G.card_pos_real]
    exact hcast
  rw [AlphaMaxCutInstance.balanceParam_def, min_eq_left hle]

/-- Predicate that `S` is an `α`-balanced separator: `targetCard ≤ |S| ≤ |V| - targetCard`. -/
def IsBalancedSeparator (G : AlphaBalancedSeparatorInstance V) (S : Finset V) : Prop :=
  G.targetCard ≤ S.card ∧ S.card ≤ Fintype.card V - G.targetCard
theorem isBalancedSeparator_iff (G : AlphaBalancedSeparatorInstance V) (S : Finset V) :
    G.IsBalancedSeparator S ↔ G.targetCard ≤ S.card ∧ S.card ≤ Fintype.card V - G.targetCard :=
  Iff.rfl
theorem isBalancedSeparator_of_card_eq (G : AlphaBalancedSeparatorInstance V) {S : Finset V}
    (hS : S.card = G.targetCard) : G.IsBalancedSeparator S := by
  have := G.two_mul_targetCard_le
  exact ⟨hS.ge, by omega⟩

/-- Re-target `G` to any exact separator size `m ∈ [targetCard, |V| - targetCard]`. -/
def withTargetCard (G : AlphaBalancedSeparatorInstance V) (m : ℕ)
    (hlo : G.targetCard ≤ m) (hhi : m ≤ Fintype.card V - G.targetCard) :
    AlphaMaxCutInstance V where
  weight := G.weight
  targetCard := m
  weight_nonneg := G.weight_nonneg
  weight_symm := G.weight_symm
  weight_diag := G.weight_diag
  totalDoubledWeight_pos := G.totalDoubledWeight_pos
  targetCard_pos := Nat.lt_of_lt_of_le G.targetCard_pos hlo
  targetCard_lt_card := by
    have := G.targetCard_pos
    have := G.two_mul_targetCard_le
    omega
@[simp, scoped grind =] theorem withTargetCard_weight (G : AlphaBalancedSeparatorInstance V)
    (m : ℕ) (hlo : G.targetCard ≤ m) (hhi : m ≤ Fintype.card V - G.targetCard) :
    (G.withTargetCard m hlo hhi).weight = G.weight := by rw [withTargetCard]
@[simp, scoped grind =] theorem withTargetCard_targetCard (G : AlphaBalancedSeparatorInstance V)
    (m : ℕ) (hlo : G.targetCard ≤ m) (hhi : m ≤ Fintype.card V - G.targetCard) :
    (G.withTargetCard m hlo hhi).targetCard = m := by rw [withTargetCard]

/-- Every balanced target size `m ∈ [targetCard, |V| - targetCard]` has balance parameter at least
`G.balanceParam`. -/
theorem balanceParam_le_withTargetCard (G : AlphaBalancedSeparatorInstance V) (m : ℕ)
    (hlo : G.targetCard ≤ m) (hhi : m ≤ Fintype.card V - G.targetCard) :
    G.toAlphaMaxCutInstance.balanceParam ≤ (G.withTargetCard m hlo hhi).balanceParam := by
  rw [G.balanceParam_eq, AlphaMaxCutInstance.balanceParam_def, withTargetCard_targetCard,
    le_min_iff]
  have h1 : (G.targetCard : ℝ) ≤ m := Nat.cast_le.mpr hlo
  have h2 : (m : ℝ) + G.targetCard ≤ Fintype.card V := by
    have := G.two_mul_targetCard_le
    exact_mod_cast (show m + G.targetCard ≤ Fintype.card V by omega)
  refine ⟨div_le_div_of_nonneg_right h1 G.card_pos_real.le, ?_⟩
  rw [le_sub_iff_add_le, ← add_div, div_le_one G.card_pos_real]
  linarith

/-- Optimal `α`-balanced separator cut fraction. -/
noncomputable def alphaBalancedSeparatorOpt [DecidableEq V]
    (G : AlphaBalancedSeparatorInstance V) : ℝ :=
  sInf (cutFrac G.weight '' {S : Finset V | G.IsBalancedSeparator S})
theorem alphaBalancedSeparatorOpt_def [DecidableEq V] (G : AlphaBalancedSeparatorInstance V) :
    G.alphaBalancedSeparatorOpt =
      sInf (cutFrac G.weight '' {S : Finset V | G.IsBalancedSeparator S}) := by rfl
theorem alphaBalancedSeparatorOpt_le_cutFrac [DecidableEq V]
    (G : AlphaBalancedSeparatorInstance V) {S : Finset V} (hS : G.IsBalancedSeparator S) :
    G.alphaBalancedSeparatorOpt ≤ cutFrac G.weight S :=
  csInf_le ((Set.toFinite _).image (cutFrac G.weight)).bddBelow ⟨S, hS, rfl⟩
/-- Some `α`-balanced separator attains `alphaBalancedSeparatorOpt`. -/
theorem exists_cutFrac_eq_alphaBalancedSeparatorOpt [DecidableEq V]
    (G : AlphaBalancedSeparatorInstance V) :
    ∃ S : Finset V, G.IsBalancedSeparator S ∧ cutFrac G.weight S = G.alphaBalancedSeparatorOpt := by
  obtain ⟨S₀, hS₀⟩ := G.exists_exactCard
  have hne : (cutFrac G.weight '' {S : Finset V | G.IsBalancedSeparator S}).Nonempty :=
    ⟨cutFrac G.weight S₀, S₀, G.isBalancedSeparator_of_card_eq hS₀, rfl⟩
  exact ((Set.toFinite _).image (cutFrac G.weight)).isCompact.sInf_mem hne
end AlphaBalancedSeparatorInstance

namespace BisectionInstance
variable {V : Type*} [Fintype V]

/-- View a `BisectionInstance` as an `AlphaBalancedSeparatorInstance` (`α = 1 / 2`). -/
def toAlphaBalancedSeparatorInstance (G : BisectionInstance V) :
    AlphaBalancedSeparatorInstance V :=
  ⟨G.toAlphaMaxCutInstance, G.card_eq_two_mul.ge⟩
@[simp, scoped grind =] theorem toAlphaBalancedSeparatorInstance_toAlphaMaxCutInstance
    (G : BisectionInstance V) :
    G.toAlphaBalancedSeparatorInstance.toAlphaMaxCutInstance = G.toAlphaMaxCutInstance := by
  rw [toAlphaBalancedSeparatorInstance]
theorem isBalancedSeparator_iff_card_eq (G : BisectionInstance V) (S : Finset V) :
    G.toAlphaBalancedSeparatorInstance.IsBalancedSeparator S ↔ S.card = G.targetCard := by
  have := G.card_eq_two_mul
  rw [AlphaBalancedSeparatorInstance.isBalancedSeparator_iff]
  simp only [toAlphaBalancedSeparatorInstance_toAlphaMaxCutInstance]
  omega
/-- Optimal Min-Bisection cut fraction over all exact bisections `|S| = |V| / 2`. -/
noncomputable def minBisectionOpt [DecidableEq V] (G : BisectionInstance V) : ℝ :=
  sInf (cutFrac G.weight '' {S : Finset V | S.card = G.targetCard})
theorem minBisectionOpt_def [DecidableEq V] (G : BisectionInstance V) :
    G.minBisectionOpt = sInf (cutFrac G.weight '' {S : Finset V | S.card = G.targetCard}) := by rfl
@[simp, scoped grind =] theorem minBisectionOpt_eq_alphaBalancedSeparatorOpt [DecidableEq V]
    (G : BisectionInstance V) :
    G.minBisectionOpt = G.toAlphaBalancedSeparatorInstance.alphaBalancedSeparatorOpt := by
  rw [minBisectionOpt_def, AlphaBalancedSeparatorInstance.alphaBalancedSeparatorOpt_def]
  congr 1
  ext r
  simp [G.isBalancedSeparator_iff_card_eq]
theorem minBisectionOpt_le_cutFrac [DecidableEq V] (G : BisectionInstance V) {S : Finset V}
    (hS : S.card = G.targetCard) : G.minBisectionOpt ≤ cutFrac G.weight S :=
  csInf_le ((Set.toFinite _).image (cutFrac G.weight)).bddBelow ⟨S, hS, rfl⟩
@[scoped grind =] theorem minBisectionOpt_eq_minBalancedOpt [DecidableEq V]
    (G : BisectionInstance V) : G.minBisectionOpt = G.toCardinalityGCSP.minBalancedOpt := by
  rw [minBisectionOpt_def, CardinalityGCSP.minBalancedOpt_def,
    AlphaMaxCutInstance.toCardinalityGCSP_cardSpec]
  congr 1
  ext r
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨fun i => decide (i ∈ S), (G.isBalanced_cardSpec_iff _).mpr (by simpa using hS), ?_⟩
    rw [AlphaMaxCutInstance.eval_toCardinalityGCSP]
    congr 1
    ext i
    simp
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨Finset.univ.filter fun i => σ i = true, (G.isBalanced_cardSpec_iff σ).mp hσ,
      (G.eval_toCardinalityGCSP σ).symm⟩
theorem lasserreMinOpt_le_minBisectionOpt [DecidableEq V] (G : BisectionInstance V) (r : ℕ)
    (h2 : 2 ≤ r) : G.toCardinalityGCSP.lasserreMinOpt r h2 ≤ G.minBisectionOpt := by
  obtain ⟨S, hS⟩ := G.exists_exactCard
  rw [minBisectionOpt_eq_minBalancedOpt]
  refine G.toCardinalityGCSP.lasserreMinOpt_le_minBalancedOpt r h2 ⟨fun i => decide (i ∈ S), ?_⟩
  rw [AlphaMaxCutInstance.toCardinalityGCSP_cardSpec]
  exact (G.isBalanced_cardSpec_iff _).mpr (by simpa using hS)
end BisectionInstance

/-! ### Minimization Algorithm 5.3, conditioning, and rebalancing bridges -/

section MinimizationBridges

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single-edge Algorithm 5.3 cut probability upper bound (`(√2 + 1) * √(pairCutProb)`). -/
theorem LasserreSolution.prob_thresholdRound_le_sqrt [DecidableEq V] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {r : ℕ} (sol : LasserreSolution V Bool r E) (h2 : 2 ≤ r)
    (u v : V) :
    (stdGaussian E).real
        {g | thresholdRound sol.unitVec (sol.boolVec (by omega)) g u ≠
          thresholdRound sol.unitVec (sol.boolVec (by omega)) g v} ≤
      (√2 + 1) * √(sol.pairCutProb h2 u v) := by
  simp_rw [thresholdRound_def]
  exact prob_thresholdRoundVec_ne_le_of_dist_le sol.norm_unitVec (sol.norm_boolVec (by omega) u)
    (sol.norm_boolVec (by omega) v) (sol.pairCutProb_eq_norm_sub_sq_div_four h2 u v).symm.le

/-- Distributional Algorithm 5.3 upper bound via Lemma 5.4 and Jensen's inequality for `√·`:
`E_g[cutFrac(S_g)] ≤ (√2 + 1) * √(sol.obj)`. -/
theorem LasserreSolution.integral_cutFrac_le_sqrt [Fintype V] [DecidableEq V]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {r : ℕ}
    (sol : LasserreSolution V Bool r E) (h2 : 2 ≤ r) {w : V → V → ℝ}
    (hnn : ∀ u v, 0 ≤ w u v) (hsym : ∀ u v, w u v = w v u)
    (htot : 0 < Cslib.WeightedCut.totalDoubledWeight w) :
    let nw : V × V → ℝ := fun e => w e.1 e.2 / Cslib.WeightedCut.totalDoubledWeight w
    ∫ g, cutFrac w (Finset.univ.filter fun i =>
        thresholdRound sol.unitVec (sol.boolVec (by omega)) g i = true) ∂stdGaussian E ≤
      (√2 + 1) * √(sol.obj (maxCutGCSP id nw) h2) := by
  intro nw
  have hnw0 : ∀ e, 0 ≤ nw e := fun e => div_nonneg (hnn e.1 e.2) htot.le
  have hnw1 : ∑ e : V × V, nw e = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [nw, ← Finset.sum_div]
    exact div_self htot.ne'
  rw [integral_cutFrac_thresholdRound w hsym, sol.obj_maxCutGCSP h2]
  have hstep : ∑ e : V × V, nw e * (stdGaussian E).real
      {g | thresholdRound sol.unitVec (sol.boolVec (by omega)) g e.1 ≠
        thresholdRound sol.unitVec (sol.boolVec (by omega)) g e.2} ≤
      (√2 + 1) * ∑ e : V × V, nw e * √(sol.pairCutProb h2 e.1 e.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [show (√2 + 1) * (nw e * √(sol.pairCutProb h2 e.1 e.2)) =
        nw e * ((√2 + 1) * √(sol.pairCutProb h2 e.1 e.2)) by ring]
    exact mul_le_mul_of_nonneg_left (sol.prob_thresholdRound_le_sqrt h2 e.1 e.2) (hnw0 e)
  have hjensen := Cslib.ForMathlib.Finset.sum_mul_sqrt_le_sqrt_sum Finset.univ
    (fun e _ => hnw0 e) hnw1.le
    (f := fun e : V × V => sol.pairCutProb h2 e.1 e.2) (fun e _ => by
      rw [LasserreSolution.pairCutProb_def, LasserreSolution.pairProb_def,
        LasserreSolution.pairProb_def]
      exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  simp only [id_eq]
  exact hstep.trans (mul_le_mul_of_nonneg_left hjensen (by positivity))

/-- Rebalancing extraction (minimization): exact `targetCard`-subset cutting at most
`E_g[cutFrac(S_g)] + 3 * α^(1/4) / G.balanceParam`. -/
theorem AlphaMaxCutInstance.exists_rebalanced_min_of_alphaIndependent [Fintype V] [DecidableEq V]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (G : AlphaMaxCutInstance V)
    {r : ℕ} (sol : LasserreSolution V Bool r E) (h2 : 2 ≤ r)
    (hcard : sol.SatisfiesCardinality G.cardSpec) {α : ℝ}
    (hind : sol.IsAlphaIndependent h2 G.cardSpec.vertexWeight α) :
    ∃ S : Finset V, S.card = G.targetCard ∧
      cutFrac G.weight S ≤
        (∫ g, cutFrac G.weight
          (Finset.univ.filter fun i =>
            thresholdRound sol.unitVec (sol.boolVec (by omega)) g i = true) ∂stdGaussian E) +
        3 * α ^ ((1 : ℝ) / 4) / G.balanceParam := by
  obtain ⟨hint_cut, hint_bal⟩ := G.integrable_cutFrac_and_bal sol (by omega)
  obtain ⟨g₀, hg₀⟩ := MeasureTheory.exists_le_integral (hint_cut.add hint_bal)
  simp only [Pi.add_apply] at hg₀
  rw [integral_add hint_cut hint_bal, integral_div] at hg₀
  obtain ⟨S', hS'card, hS'diff⟩ := exists_exact_cardinality_rebalance G.weight_nonneg G.weight_symm
    G.totalDoubledWeight_pos G.targetCard_pos G.targetCard_lt_card
    (Finset.univ.filter fun i => thresholdRound sol.unitVec (sol.boolVec (by omega)) g₀ i = true)
  rw [G.rebalance_bound_eq_weightedBalance sol (by omega) hcard g₀] at hS'diff
  have hdev := div_le_div_of_nonneg_right
    (sol.integral_abs_weightedBalance_sub_le h2 G.cardSpec.vertexWeight_nonneg
      G.cardSpec.sum_vertexWeight hind) G.balanceParam_pos.le
  exact ⟨S', hS'card, by linarith [(abs_sub_le_iff.mp hS'diff).1]⟩

/-- Finite-dimensional Euclidean transfer + RT12 Theorem 4.6 conditioning (minimization) for any
Boolean `r`-round Lasserre solution (`r ≥ 2 + ⌈2 / α²⌉ + 1`). -/
theorem LasserreSolution.exists_euclidean_conditioned_min [Fintype V] [DecidableEq V] {r : ℕ}
    (sol : LasserreSolution V Bool r E) (spec : CardinalitySpec V Bool)
    (hcard : sol.SatisfiesCardinality spec) (I : WeightedGCSP V Bool 2) (hw : I.NonnegWeights)
    (hb : I.PayoffBounded 0 1) (htw : I.totalWeight ≤ 1) {α : ℝ} (hα0 : 0 < α)
    (hr : 2 + Nat.ceil (2 / α ^ 2) + 1 ≤ r) :
    ∃ (n : ℕ) (s' : LasserreSolution V Bool 2 (EuclideanSpace ℝ (Fin n))),
      s'.SatisfiesCardinality spec ∧
      s'.IsAlphaIndependent le_rfl spec.vertexWeight α ∧
      s'.obj I le_rfl ≤ sol.obj I (by omega) + α := by
  obtain ⟨n, solE, hcardE, hobjE⟩ := sol.exists_euclidean_preserving (by omega) spec hcard I
  rcases le_or_gt α 1 with hα1 | hα1
  · have hm : Nat.ceil (2 * Real.logb 2 (Fintype.card Bool) / α ^ 2) + 1 ≤ r - 2 := by
      rw [show Real.logb 2 (Fintype.card Bool) = 1 by simp, mul_one]
      omega
    let solR : LasserreSolution V Bool (2 + (r - 2)) (EuclideanSpace ℝ (Fin n)) :=
      solE.restrict (by omega)
    obtain ⟨S₀, _, xS, hpos, hcard', hind', hobj'⟩ :=
      solR.exists_conditionSet_alphaIndependent_min_of_ceil spec le_rfl le_rfl I hw hb htw
        hα0 hα1 hm (solE.restrict_satisfiesCardinality hcardE _)
    exact ⟨n, solR.conditionSet S₀ (r' := 2) (by omega) xS hpos, hcard', hind', by
      simpa only [solR, LasserreSolution.restrict_obj, hobjE] using hobj'⟩
  · refine ⟨n, solE.restrict (by omega), solE.restrict_satisfiesCardinality hcardE _, ?_, ?_⟩
    · rw [LasserreSolution.isAlphaIndependent_iff, LasserreSolution.globalCorrelation_def]
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left
          ((solE.restrict (by omega)).pairMutualInfo_le_log_card le_rfl i j)
          (mul_nonneg (spec.vertexWeight_nonneg i) (spec.vertexWeight_nonneg j))).trans ?_
      simp_rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, mul_one,
        ← Finset.mul_sum, spec.sum_vertexWeight, mul_one, spec.sum_vertexWeight]
      exact hα1.le
    · rw [LasserreSolution.restrict_obj, hobjE]
      linarith

end MinimizationBridges

/-! ### Raghavendra--Tan Theorem 1.2: Min-Bisection and `α`-Balanced Separator -/

section Theorem12

variable {V E : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact-cardinality Min-Cut rounding guarantee
[RaghavendraTan2012, Theorem 1.2 & Section 5.4, pp. 4, 14]: yields an exact `targetCard`-cut of
cut fraction at most `(√2 + 1) * √ε + δ`. Noncomputable existential rounding guarantee;
polynomial-time SDP solving and algorithmic Gaussian sampling are left open. -/
theorem AlphaMaxCutInstance.alphaMinCut_round_of_sol (G : AlphaMaxCutInstance V) {ε δ : ℝ}
    (hδ : 0 < δ) {r : ℕ} (hr : exactCardCutRounds G.balanceParam δ ≤ r)
    (sol : LasserreSolution V Bool r E) (hcard : sol.SatisfiesCardinality G.cardSpec)
    (hval : sol.obj G.toCardinalityGCSP.gcsp ((two_le_exactCardCutRounds _ _).trans hr) ≤ ε) :
    ∃ S : Finset V, S.card = G.targetCard ∧ cutFrac G.weight S ≤ (√2 + 1) * √ε + δ := by
  obtain ⟨hα0, _, _, hsqrt, hrebal⟩ := alpha_exactCard_bounds G.balanceParam_pos hδ
  obtain ⟨n, s', hcard', hind', hobj'⟩ := sol.exists_euclidean_conditioned_min G.cardSpec hcard
    G.toCardinalityGCSP.gcsp G.nonnegWeights_toCardinalityGCSP G.payoffBounded_toCardinalityGCSP
    G.totalWeight_toCardinalityGCSP.le hα0 (by rwa [exactCardCutRounds_def] at hr)
  obtain ⟨S, hScard, hSrebal⟩ :=
    G.exists_rebalanced_min_of_alphaIndependent s' le_rfl hcard' hind'
  have hcut := s'.integral_cutFrac_le_sqrt le_rfl G.weight_nonneg G.weight_symm
    G.totalDoubledWeight_pos
  simp_rw [← G.normEdgeWeight_def] at hcut
  rw [← AlphaMaxCutInstance.toCardinalityGCSP_gcsp] at hcut
  have hsq : √(s'.obj G.toCardinalityGCSP.gcsp le_rfl) ≤
      √ε + √(min 1 ((G.balanceParam * δ / 6) ^ 4)) :=
    (Real.sqrt_le_sqrt (by linarith [hval, hobj'])).trans
      (Cslib.ForMathlib.Real.sqrt_add_le ε _)
  have hC : √2 + 1 ≤ 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  exact ⟨S, hScard, by
    nlinarith [hSrebal, hcut, hsq, hrebal, hsqrt, hC, G.balanceParam_le_half,
      Real.sqrt_nonneg 2, Real.sqrt_nonneg (min 1 ((G.balanceParam * δ / 6) ^ 4))]⟩

/-- **Raghavendra--Tan Theorem 1.2** (Min-Bisection, supplied `r`-round Lasserre solution,
[RaghavendraTan2012, pp. 4, 14]): yields an exact bisection of cut fraction at most
`(√2 + 1) * √ε + δ`. Noncomputable existential rounding guarantee; polynomial-time SDP solving and
algorithmic Gaussian sampling are left open. -/
theorem BisectionInstance.minBisection_round_of_sol (G : BisectionInstance V) {ε δ : ℝ}
    (hδ : 0 < δ) {r : ℕ} (hr : exactCardCutRounds (1 / 2) δ ≤ r)
    (sol : LasserreSolution V Bool r E)
    (hcard : letI : Nonempty V := G.toAlphaMaxCutInstance.nonempty;
      sol.SatisfiesCardinality CardinalitySpec.bisection)
    (hval : sol.obj G.toCardinalityGCSP.gcsp ((two_le_exactCardCutRounds _ _).trans hr) ≤ ε) :
    ∃ S : Finset V, S.card = G.targetCard ∧ cutFrac G.weight S ≤ (√2 + 1) * √ε + δ :=
  G.toAlphaMaxCutInstance.alphaMinCut_round_of_sol hδ
    (by simpa only [G.balanceParam_eq_half] using hr) sol
    (by simpa only [G.cardSpec_eq_bisection] using hcard) hval

/-- Any `α`-Max-Cut instance has a feasible `r`-round Lasserre solution within `η > 0` of
`lasserreMinOpt r`. -/
theorem AlphaMaxCutInstance.exists_lasserreSolution_near_minOpt (G : AlphaMaxCutInstance V) {r : ℕ}
    (h2 : 2 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (sol : LasserreSolution V Bool r (EuclideanSpace ℝ (Fin n))),
      sol.SatisfiesCardinality G.cardSpec ∧
      sol.obj G.toCardinalityGCSP.gcsp h2 < G.toCardinalityGCSP.lasserreMinOpt r h2 + η := by
  have hlt := lt_add_of_pos_right (G.toCardinalityGCSP.lasserreMinOpt r h2) hη
  rw [CardinalityGCSP.lasserreMinOpt_def] at hlt
  obtain ⟨_, ⟨n, sol, hcard, rfl⟩, hv⟩ := exists_lt_of_csInf_lt (G.lasserreObjSet_nonempty h2) hlt
  rw [AlphaMaxCutInstance.toCardinalityGCSP_cardSpec] at hcard
  exact ⟨n, sol, hcard, by rwa [← CardinalityGCSP.lasserreMinOpt_def] at hv⟩

/-- **Raghavendra--Tan Theorem 1.2** (Min-Bisection, `lasserreMinOpt` form,
[RaghavendraTan2012, pp. 4, 14]): if `lasserreMinOpt r ≤ ε`, yields an exact bisection cutting at
most `(√2 + 1) * √ε + δ`. Noncomputable existential/integrality-gap rounding guarantee;
polynomial-time SDP solving and algorithmic Gaussian sampling are left open. -/
theorem BisectionInstance.minBisection_round_of_lasserreMinOpt (G : BisectionInstance V)
    {ε δ : ℝ} (hδ : 0 < δ) {r : ℕ} (hr : exactCardCutRounds (1 / 2) (δ / 2) ≤ r)
    (hval : G.toCardinalityGCSP.lasserreMinOpt r ((two_le_exactCardCutRounds _ _).trans hr) ≤ ε) :
    ∃ S : Finset V, S.card = G.targetCard ∧ cutFrac G.weight S ≤ (√2 + 1) * √ε + δ := by
  have h2 : 2 ≤ r := (two_le_exactCardCutRounds _ _).trans hr
  set η := (δ / 6) ^ 2
  obtain ⟨_, sol, hcard, hv⟩ :=
    G.toAlphaMaxCutInstance.exists_lasserreSolution_near_minOpt h2 (by positivity : 0 < η)
  have hcard' : letI : Nonempty V := G.toAlphaMaxCutInstance.nonempty;
      sol.SatisfiesCardinality CardinalitySpec.bisection := by
    simpa only [G.cardSpec_eq_bisection] using hcard
  obtain ⟨S, hScard, hS⟩ := G.minBisection_round_of_sol (ε := ε + η) (δ := δ / 2)
    (by positivity) hr sol hcard' (by linarith)
  have hsq : √(ε + η) ≤ √ε + δ / 6 :=
    (Cslib.ForMathlib.Real.sqrt_add_le ε η).trans
      (by rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ δ / 6)])
  have hC : √2 + 1 ≤ 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  exact ⟨S, hScard, by nlinarith [hS, hsq, hC, Real.sqrt_nonneg 2]⟩

/-- **Raghavendra--Tan Theorem 1.2** integrality-gap bound for Min-Bisection:
`minBisectionOpt ≤ (√2 + 1) * √(lasserreMinOpt r) + δ`. Noncomputable integrality-gap guarantee;
polynomial-time SDP solving and algorithmic Gaussian sampling are left open. -/
theorem BisectionInstance.minBisectionOpt_le_sqrt_lasserreMinOpt (G : BisectionInstance V)
    {δ : ℝ} (hδ : 0 < δ) {r : ℕ} (hr : exactCardCutRounds (1 / 2) (δ / 2) ≤ r) :
    G.minBisectionOpt ≤
      (√2 + 1) * √(G.toCardinalityGCSP.lasserreMinOpt r
        ((two_le_exactCardCutRounds _ _).trans hr)) + δ := by
  obtain ⟨S, hScard, hS⟩ := G.minBisection_round_of_lasserreMinOpt hδ hr le_rfl
  exact (G.minBisectionOpt_le_cutFrac hScard).trans hS

/-- **Raghavendra--Tan Theorem 1.2** (`α`-Balanced Separator, supplied `r`-round Lasserre solution,
[RaghavendraTan2012, pp. 4, 14]): yields an exact `m`-cardinality balanced separator cutting at
most `(√2 + 1) * √ε + δ`. Noncomputable existential rounding guarantee; polynomial-time SDP solving
and algorithmic Gaussian sampling are left open. -/
theorem AlphaBalancedSeparatorInstance.alphaBalancedSeparator_round_of_sol
    (G : AlphaBalancedSeparatorInstance V) {m : ℕ} (hlo : G.targetCard ≤ m)
    (hhi : m ≤ Fintype.card V - G.targetCard) {ε δ : ℝ} (hδ : 0 < δ) {r : ℕ}
    (hr : exactCardCutRounds G.toAlphaMaxCutInstance.balanceParam δ ≤ r)
    (sol : LasserreSolution V Bool r E)
    (hcard : sol.SatisfiesCardinality (G.withTargetCard m hlo hhi).cardSpec)
    (hval : sol.obj (G.withTargetCard m hlo hhi).toCardinalityGCSP.gcsp
        ((two_le_exactCardCutRounds _ _).trans hr) ≤ ε) :
    ∃ S : Finset V, S.card = m ∧ G.IsBalancedSeparator S ∧
      cutFrac G.weight S ≤ (√2 + 1) * √ε + δ := by
  have hr_mono : exactCardCutRounds (G.withTargetCard m hlo hhi).balanceParam δ ≤ r := by
    refine le_trans ?_ hr
    rw [exactCardCutRounds_def, exactCardCutRounds_def]
    have hbal := G.balanceParam_le_withTargetCard m hlo hhi
    have hb0 : 0 < G.toAlphaMaxCutInstance.balanceParam := G.balanceParam_pos
    have hq : 0 < G.toAlphaMaxCutInstance.balanceParam * δ / 6 := by positivity
    have hmin_pos : 0 < min 1 ((G.toAlphaMaxCutInstance.balanceParam * δ / 6) ^ 4) :=
      lt_min zero_lt_one (pow_pos hq 4)
    have hmin_le : min 1 ((G.toAlphaMaxCutInstance.balanceParam * δ / 6) ^ 4) ≤
        min 1 (((G.withTargetCard m hlo hhi).balanceParam * δ / 6) ^ 4) :=
      min_le_min_left 1 (pow_le_pow_left₀ hq.le
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbal hδ.le) (by norm_num)) 4)
    have hdiv : 2 / min 1 (((G.withTargetCard m hlo hhi).balanceParam * δ / 6) ^ 4) ^ 2 ≤
        2 / min 1 ((G.toAlphaMaxCutInstance.balanceParam * δ / 6) ^ 4) ^ 2 :=
      div_le_div_of_nonneg_left zero_le_two (sq_pos_of_pos hmin_pos)
        (pow_le_pow_left₀ hmin_pos.le hmin_le 2)
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.ceil_mono hdiv) 2) 1
  obtain ⟨S, hScard, hS⟩ := (G.withTargetCard m hlo hhi).alphaMinCut_round_of_sol hδ hr_mono
    sol hcard hval
  exact ⟨S, hScard, ⟨hScard ▸ hlo, hScard ▸ hhi⟩, hS⟩

/-- **Raghavendra--Tan Theorem 1.2** (`α`-Balanced Separator, `lasserreMinOpt` form,
[RaghavendraTan2012, pp. 4, 14]): for any balanced target size
`m ∈ [G.targetCard, |V| - G.targetCard]`, if the `r`-round Lasserre relaxation optimum of
`G.withTargetCard m` is at most `ε`, yields an exact `m`-cardinality balanced separator cutting at
most `(√2 + 1) * √ε + δ`. Noncomputable existential/integrality-gap rounding guarantee;
polynomial-time SDP solving and algorithmic Gaussian sampling are left open. -/
theorem AlphaBalancedSeparatorInstance.alphaBalancedSeparator_round_of_lasserreMinOpt
    (G : AlphaBalancedSeparatorInstance V) {m : ℕ} (hlo : G.targetCard ≤ m)
    (hhi : m ≤ Fintype.card V - G.targetCard) {ε δ : ℝ} (hδ : 0 < δ) {r : ℕ}
    (hr : exactCardCutRounds G.toAlphaMaxCutInstance.balanceParam (δ / 2) ≤ r)
    (hval : (G.withTargetCard m hlo hhi).toCardinalityGCSP.lasserreMinOpt r
        ((two_le_exactCardCutRounds _ _).trans hr) ≤ ε) :
    ∃ S : Finset V, S.card = m ∧ G.IsBalancedSeparator S ∧
      cutFrac G.weight S ≤ (√2 + 1) * √ε + δ := by
  have h2 : 2 ≤ r := (two_le_exactCardCutRounds _ _).trans hr
  set η := (δ / 6) ^ 2
  obtain ⟨_, sol, hcard, hv⟩ :=
    (G.withTargetCard m hlo hhi).exists_lasserreSolution_near_minOpt h2 (by positivity : 0 < η)
  obtain ⟨S, hScard, hSbal, hS⟩ := G.alphaBalancedSeparator_round_of_sol hlo hhi (ε := ε + η)
    (δ := δ / 2) (by positivity) hr sol hcard (by linarith)
  have hsq : √(ε + η) ≤ √ε + δ / 6 :=
    (Cslib.ForMathlib.Real.sqrt_add_le ε η).trans
      (by rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ δ / 6)])
  have hC : √2 + 1 ≤ 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  exact ⟨S, hScard, hSbal, by nlinarith [hS, hsq, hC, Real.sqrt_nonneg 2]⟩

/-- **Raghavendra--Tan Theorem 1.2** integrality-gap bound for `α`-Balanced Separator: for every
balanced target size `m ∈ [G.targetCard, |V| - G.targetCard]`,
`alphaBalancedSeparatorOpt ≤ (√2 + 1) * √((G.withTargetCard m).lasserreMinOpt r) + δ`.
Noncomputable integrality-gap guarantee; polynomial-time SDP solving and algorithmic Gaussian
sampling are left open. -/
theorem AlphaBalancedSeparatorInstance.alphaBalancedSeparatorOpt_le_sqrt_lasserreMinOpt
    (G : AlphaBalancedSeparatorInstance V) {m : ℕ} (hlo : G.targetCard ≤ m)
    (hhi : m ≤ Fintype.card V - G.targetCard) {δ : ℝ} (hδ : 0 < δ) {r : ℕ}
    (hr : exactCardCutRounds G.toAlphaMaxCutInstance.balanceParam (δ / 2) ≤ r) :
    G.alphaBalancedSeparatorOpt ≤
      (√2 + 1) * √((G.withTargetCard m hlo hhi).toCardinalityGCSP.lasserreMinOpt r
        ((two_le_exactCardCutRounds _ _).trans hr)) + δ := by
  obtain ⟨S, _, hSbal, hS⟩ :=
    G.alphaBalancedSeparator_round_of_lasserreMinOpt hlo hhi hδ hr le_rfl
  exact (G.alphaBalancedSeparatorOpt_le_cutFrac hSbal).trans hS

/-- Weighted-vertex approximate-balance Min-Cut rounding guarantee
[RaghavendraTan2012, Section 1.1 & Theorem 1.2, p. 4]: yields `η`-balanced `σ` cutting at most
`(√2 + 1) * √ε + δ`. Noncomputable existential rounding guarantee for `η`-approximate
weighted-vertex balance; polynomial-time SDP solving and algorithmic Gaussian sampling are left
open. -/
theorem weightedBalance_minCut_round_of_sol {w : V → V → ℝ}
    (hnn : ∀ u v, 0 ≤ w u v) (hsym : ∀ u v, w u v = w v u)
    (htot : 0 < Cslib.WeightedCut.totalDoubledWeight w)
    (spec : CardinalitySpec V Bool) {ε η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) {r : ℕ}
    (hr : approxBalanceCutRounds η (min δ ((δ / 6) ^ 2)) ≤ r)
    (sol : LasserreSolution V Bool r E) (hcard : sol.SatisfiesCardinality spec)
    (hval : sol.obj (maxCutGCSP id fun e => w e.1 e.2 / Cslib.WeightedCut.totalDoubledWeight w)
        ((two_le_approxBalanceCutRounds _ _).trans hr) ≤ ε) :
    ∃ σ : V → Bool, spec.IsEpsBalanced η σ ∧
      cutFrac w (Finset.univ.filter fun i => σ i = true) ≤ (√2 + 1) * √ε + δ := by
  let nw : V × V → ℝ := fun e => w e.1 e.2 / Cslib.WeightedCut.totalDoubledWeight w
  have hnw0 : ∀ e, 0 ≤ nw e := fun e => div_nonneg (hnn e.1 e.2) htot.le
  have hnw1 : ∑ e : V × V, nw e = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [nw, ← Finset.sum_div]
    exact div_self htot.ne'
  set δ' := min δ ((δ / 6) ^ 2)
  have hδ' : 0 < δ' := lt_min hδ (sq_pos_of_pos (by positivity))
  set t := min (δ' / 2) (1 / 2)
  set α := min t ((t * η ^ 2) ^ 2 / 2)
  have hα0 : 0 < α := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  obtain ⟨n, s', hcard', hind', hobj'⟩ := sol.exists_euclidean_conditioned_min spec hcard
    (maxCutGCSP id nw) ((nonnegWeights_maxCutGCSP id nw).mpr hnw0)
    (payoffBounded_maxCutGCSP id nw) (by rw [totalWeight_maxCutGCSP, hnw1]) hα0
    (by rwa [approxBalanceCutRounds_def] at hr)
  have hsq_t : √(2 * α) ≤ t * η ^ 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [min_le_right t ((t * η ^ 2) ^ 2 / 2)]⟩
  obtain ⟨_, ⟨σ, hσA, hσ⟩⟩ := s'.exists_epsBalanced_thresholdRound_cutFrac le_rfl hnn hsym hcard'
    hη (by linarith [min_le_right (δ' / 2) (1 / 2)]) hsq_t hind'
  have hcut := s'.integral_cutFrac_le_sqrt le_rfl hnn hsym htot
  have hα_le_sq : α ≤ (δ / 6) ^ 2 := by
    linarith [min_le_left t ((t * η ^ 2) ^ 2 / 2), min_le_left (δ' / 2) (1 / 2),
      min_le_right δ ((δ / 6) ^ 2), hδ']
  have hsq : √(s'.obj (maxCutGCSP id nw) le_rfl) ≤ √ε + δ / 6 :=
    ((Real.sqrt_le_sqrt (by linarith [hval, hobj'])).trans
      (Cslib.ForMathlib.Real.sqrt_add_le ε α)).trans
      (add_le_add le_rfl ((Real.sqrt_le_sqrt hα_le_sq).trans_eq
        (Real.sqrt_sq (by positivity : (0 : ℝ) ≤ δ / 6))))
  have hC : √2 + 1 ≤ 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have htδ : t ≤ δ / 2 := (min_le_left _ _).trans (by linarith [min_le_left δ ((δ / 6) ^ 2)])
  exact ⟨σ, hσA, by nlinarith [hσ, hcut, hsq, hC, htδ, Real.sqrt_nonneg 2]⟩

end Theorem12

/-! ### General global-cardinality `k`-CSP conditioning and rounding (RT12 Sections 3--4) -/

section GeneralCardinalityCSP

/-- Weighted fraction of vertices assigned label `a : D` by a randomized rounding map `R ω`. -/
noncomputable def roundedLabelWeight {Ω V D : Type*} [Fintype V] [Fintype D]
    (spec : CardinalitySpec V D) (R : Ω → V → D) (a : D) (ω : Ω) : ℝ :=
  spec.labelWeight (R ω) a
@[scoped grind =] theorem roundedLabelWeight_def {Ω V D : Type*} [Fintype V] [Fintype D]
    (spec : CardinalitySpec V D) (R : Ω → V → D) (a : D) (ω : Ω) :
    roundedLabelWeight spec R a ω = spec.labelWeight (R ω) a := by rw [roundedLabelWeight]

/-- Pairwise indicator covariance `P[R_i = a ∧ R_j = a] - P[R_i = a] P[R_j = a]` for label `a`. -/
noncomputable def pairIndicatorCov {Ω V D : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω → V → D) (i j : V) (a : D) : ℝ :=
  μ.real {ω | R ω i = a ∧ R ω j = a} - μ.real {ω | R ω i = a} * μ.real {ω | R ω j = a}
@[scoped grind =] theorem pairIndicatorCov_def {Ω V D : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω → V → D) (i j : V) (a : D) :
    pairIndicatorCov μ R i j a =
      μ.real {ω | R ω i = a ∧ R ω j = a} - μ.real {ω | R ω i = a} * μ.real {ω | R ω j = a} := by
  rw [pairIndicatorCov]

/-- Measurability of `roundedLabelWeight spec R a`. -/
@[fun_prop] theorem measurable_roundedLabelWeight {Ω V D : Type*} [Fintype V] [Fintype D]
    [MeasurableSpace Ω] (spec : CardinalitySpec V D) {R : Ω → V → D} {a : D}
    (hR : ∀ i, MeasurableSet {ω | R ω i = a}) :
    Measurable (roundedLabelWeight spec R a) := by
  classical
  have heq : roundedLabelWeight spec R a =
      fun ω => ∑ i : V, {ω' | R ω' i = a}.indicator (fun _ => spec.vertexWeight i) ω := by
    funext ω
    rw [roundedLabelWeight_def, CardinalitySpec.labelWeight_def]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases h : R ω i = a <;> simp [Set.indicator, h]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ => measurable_const.indicator (hR i)

/-- Exact pairwise covariance expansion of `Var[roundedLabelWeight spec R a; μ]`. -/
theorem variance_roundedLabelWeight_eq_sum_cov {Ω V D : Type*} [Fintype V] [Fintype D]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (spec : CardinalitySpec V D) {R : Ω → V → D} {a : D}
    (hR : ∀ i, MeasurableSet {ω | R ω i = a}) :
    Var[roundedLabelWeight spec R a; μ] =
      ∑ i : V, ∑ j : V, spec.vertexWeight i * spec.vertexWeight j * pairIndicatorCov μ R i j a := by
  classical
  let Y (i : V) (ω : Ω) : ℝ := {ω' | R ω' i = a}.indicator (1 : Ω → ℝ) ω
  let p (i : V) : ℝ := μ.real {ω | R ω i = a}
  have hintY (i : V) : Integrable (Y i) μ := (integrable_const (1 : ℝ)).indicator (hR i)
  have hYmul (i j : V) (ω : Ω) : Y i ω * Y j ω =
      {ω' | R ω' i = a ∧ R ω' j = a}.indicator (1 : Ω → ℝ) ω := by
    by_cases hi : R ω i = a <;> by_cases hj : R ω j = a <;> simp [Y, Set.indicator, hi, hj]
  have hms_inter (i j : V) : MeasurableSet {ω' : Ω | R ω' i = a ∧ R ω' j = a} :=
    (hR i).inter (hR j)
  have hintP (i j : V) : Integrable (fun ω => Y i ω * Y j ω) μ := by
    simp_rw [hYmul]
    exact (integrable_const (1 : ℝ)).indicator (hms_inter i j)
  have hval (ω : Ω) : roundedLabelWeight spec R a ω = ∑ i : V, spec.vertexWeight i * Y i ω := by
    rw [roundedLabelWeight_def, CardinalitySpec.labelWeight_def]
    exact Finset.sum_congr rfl fun i _ => by by_cases h : R ω i = a <;> simp [Y, Set.indicator, h]
  have hmean : ∫ ω, roundedLabelWeight spec R a ω ∂μ = ∑ i : V, spec.vertexWeight i * p i := by
    simp_rw [hval]
    rw [integral_finsetSum Finset.univ fun i _ => (hintY i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => by
      rw [integral_const_mul, integral_indicator_one (hR i)]
  have hsq_pt (ω : Ω) : (roundedLabelWeight spec R a ω - ∑ i : V, spec.vertexWeight i * p i) ^ 2 =
      ∑ i : V, ∑ j : V, spec.vertexWeight i * spec.vertexWeight j *
        (Y i ω * Y j ω - p j * Y i ω - p i * Y j ω + p i * p j) := by
    rw [hval, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun i _ => (mul_sub _ _ _).symm, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsub1 (i j : V) : Integrable (fun ω => Y i ω * Y j ω - p j * Y i ω) μ :=
    (hintP i j).sub ((hintY i).const_mul (p j))
  have hsub2 (i j : V) : Integrable (fun ω => Y i ω * Y j ω - p j * Y i ω - p i * Y j ω) μ :=
    (hsub1 i j).sub ((hintY j).const_mul (p i))
  have hpair_int (i j : V) : Integrable (fun ω => spec.vertexWeight i * spec.vertexWeight j *
      (Y i ω * Y j ω - p j * Y i ω - p i * Y j ω + p i * p j)) μ :=
    ((hsub2 i j).add (integrable_const (p i * p j))).const_mul _
  rw [variance_eq_integral (measurable_roundedLabelWeight spec hR).aemeasurable, hmean]
  simp_rw [hsq_pt]
  rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
    hpair_int i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum Finset.univ fun j _ => hpair_int i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_add (hsub2 i j) (integrable_const _),
    integral_sub (hsub1 i j) ((hintY j).const_mul _),
    integral_sub (hintP i j) ((hintY i).const_mul _), integral_const_mul, integral_const_mul]
  simp_rw [hYmul i j]
  rw [integral_indicator_one (hms_inter i j), integral_indicator_one (hR i),
    integral_indicator_one (hR j), integral_const, probReal_univ, smul_eq_mul, one_mul,
    pairIndicatorCov_def]
  ring

private theorem measurable_isEpsBalanced {Ω V D : Type*} [Fintype V] [Fintype D]
    [MeasurableSpace Ω] (spec : CardinalitySpec V D) (η : ℝ) {R : Ω → V → D}
    (hR : ∀ i a, MeasurableSet {ω | R ω i = a}) :
    MeasurableSet {ω | spec.IsEpsBalanced η (R ω)} := by
  have hEq : {ω | spec.IsEpsBalanced η (R ω)} =
      ⋂ a : D, {ω | |roundedLabelWeight spec R a ω - spec.target a| ≤ η} := by
    ext ω
    simp [CardinalitySpec.isEpsBalanced_iff, roundedLabelWeight_def]
  rw [hEq]
  exact MeasurableSet.iInter fun a => measurableSet_le
    (continuous_abs.measurable.comp ((measurable_roundedLabelWeight spec fun i => hR i a).sub
      measurable_const)) measurable_const

private theorem measurable_gcsp_eval {Ω V D : Type*} [Finite D] [MeasurableSpace Ω] {k : ℕ}
    (I : WeightedGCSP V D k) {R : Ω → V → D} (hR : ∀ i a, MeasurableSet {ω | R ω i = a}) :
    Measurable fun ω => I.eval (R ω) := by
  classical
  have : Fintype D := Fintype.ofFinite D
  have heq : (fun ω => I.eval (R ω)) = fun ω => ∑ c : Fin I.constraints.length,
      ∑ x : Fin k → D, {ω' | ∀ t, R ω' ((I.constraints.get c).scope t) = x t}.indicator
        (fun _ => (I.constraints.get c).weight * (I.constraints.get c).payoff x) ω := by
    funext ω
    rw [I.eval_eq_sum_fin]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (fun t => R ω ((I.constraints.get c).scope t))
      (fun x _ hx => Set.indicator_of_notMem (fun h => hx (funext fun t => (h t).symm)) _)
      (fun h => absurd (Finset.mem_univ _) h), Set.indicator_of_mem (fun _ => rfl)]
    rfl
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun c _ => Finset.measurable_sum Finset.univ fun x _ =>
    measurable_const.indicator ?_
  have hset : {ω' : Ω | ∀ t : Fin k, R ω' ((I.constraints.get c).scope t) = x t} =
      ⋂ t : Fin k, {ω' : Ω | R ω' ((I.constraints.get c).scope t) = x t} := by
    ext ω'
    simp
  rw [hset]
  exact MeasurableSet.iInter fun t => hR _ _

variable {Ω V D E : Type*} [Fintype V] [DecidableEq V] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Exact expected rounded label weight under a locally marginal-preserving rounding scheme. -/
theorem integral_roundedLabelWeight {r : ℕ} (sol : LasserreSolution V D r E) (h1 : 1 ≤ r)
    {spec : CardinalitySpec V D} (hcard : sol.SatisfiesCardinality spec) {R : Ω → V → D} {a : D}
    (hR : ∀ i, MeasurableSet {ω | R ω i = a})
    (hmarg : ∀ i, μ.real {ω | R ω i = a} = sol.varProb h1 i a) :
    ∫ ω, roundedLabelWeight spec R a ω ∂μ = spec.target a := by
  classical
  have hpt (ω : Ω) : roundedLabelWeight spec R a ω =
      ∑ i : V, spec.vertexWeight i * {ω' | R ω' i = a}.indicator (1 : Ω → ℝ) ω := by
    rw [roundedLabelWeight_def, CardinalitySpec.labelWeight_def]
    exact Finset.sum_congr rfl fun i _ => by by_cases h : R ω i = a <;> simp [Set.indicator, h]
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ
    (f := fun i ω => spec.vertexWeight i * {ω' | R ω' i = a}.indicator (1 : Ω → ℝ) ω)
    fun i _ => ((integrable_const (1 : ℝ)).indicator (hR i)).const_mul _]
  calc
    ∑ i : V, ∫ ω, spec.vertexWeight i * {ω' | R ω' i = a}.indicator (1 : Ω → ℝ) ω ∂μ
        = ∑ i : V, spec.vertexWeight i * sol.varProb h1 i a :=
          Finset.sum_congr rfl fun i _ => by
            rw [integral_const_mul, integral_indicator_one (hR i), hmarg i]
    _ = spec.target a := hcard.sum_vertexWeight_mul_varProb h1 a

/-- Per-label variance bound `Var[roundedLabelWeight spec R a; μ] ≤ C * α ^ p`. -/
theorem variance_roundedLabelWeight_le_of_pairCov {r : ℕ} (sol : LasserreSolution V D r E)
    (h2 : 2 ≤ r) {spec : CardinalitySpec V D}
    {α C p : ℝ} (hC : 0 ≤ C) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hind : sol.IsAlphaIndependent h2 spec.vertexWeight α)
    {R : Ω → V → D} {a : D} (hR : ∀ i, MeasurableSet {ω | R ω i = a})
    (hcov : ∀ i j, pairIndicatorCov μ R i j a ≤ C * (sol.pairMutualInfo h2 i j) ^ p) :
    Var[roundedLabelWeight spec R a; μ] ≤ C * α ^ p := by
  rw [variance_roundedLabelWeight_eq_sum_cov spec hR]
  have h1 : ∑ i : V, ∑ j : V, spec.vertexWeight i * spec.vertexWeight j *
      pairIndicatorCov μ R i j a ≤
      C * ∑ q : V × V, (spec.vertexWeight q.1 * spec.vertexWeight q.2) *
        (sol.pairMutualInfo h2 q.1 q.2) ^ p := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hwij : 0 ≤ spec.vertexWeight i * spec.vertexWeight j :=
      mul_nonneg (spec.vertexWeight_nonneg i) (spec.vertexWeight_nonneg j)
    nlinarith [hcov i j, hwij]
  have hWprod : ∑ q : V × V, spec.vertexWeight q.1 * spec.vertexWeight q.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, spec.sum_vertexWeight, mul_one, spec.sum_vertexWeight]
  have hj := (Real.concaveOn_rpow hp0.le hp1).le_map_sum (t := Finset.univ)
    (w := fun q : V × V => spec.vertexWeight q.1 * spec.vertexWeight q.2)
    (p := fun q : V × V => sol.pairMutualInfo h2 q.1 q.2)
    (fun q _ => mul_nonneg (spec.vertexWeight_nonneg q.1) (spec.vertexWeight_nonneg q.2))
    hWprod (fun q _ => sol.pairMutualInfo_nonneg h2 q.1 q.2)
  simp only [smul_eq_mul] at hj
  have hcorr_le : ∑ q : V × V, spec.vertexWeight q.1 * spec.vertexWeight q.2 *
      sol.pairMutualInfo h2 q.1 q.2 ≤ α := by
    rw [Fintype.sum_prod_type, ← LasserreSolution.globalCorrelation_def]
    exact (sol.isAlphaIndependent_iff h2 spec.vertexWeight α).mp hind
  have hcorr_nn : 0 ≤ ∑ q : V × V, spec.vertexWeight q.1 * spec.vertexWeight q.2 *
      sol.pairMutualInfo h2 q.1 q.2 :=
    Finset.sum_nonneg fun q _ => mul_nonneg
      (mul_nonneg (spec.vertexWeight_nonneg q.1) (spec.vertexWeight_nonneg q.2))
      (sol.pairMutualInfo_nonneg h2 q.1 q.2)
  exact h1.trans (mul_le_mul_of_nonneg_left
    (hj.trans (Real.rpow_le_rpow hcorr_nn hcorr_le hp0.le)) hC)

/-- Simultaneous `|D|`-label cardinality concentration (RT12 Sections 3--4): failure probability at
most `|D| * C * α^p / η²`. -/
theorem prob_not_isEpsBalanced_le_of_pairCov {r : ℕ} (sol : LasserreSolution V D r E)
    (h2 : 2 ≤ r) {spec : CardinalitySpec V D} (hcard : sol.SatisfiesCardinality spec)
    {α C p η : ℝ} (hC : 0 ≤ C) (hp0 : 0 < p) (hp1 : p ≤ 1) (hη : 0 < η)
    (hind : sol.IsAlphaIndependent h2 spec.vertexWeight α)
    {R : Ω → V → D} (hR : ∀ i a, MeasurableSet {ω | R ω i = a})
    (hmarg : ∀ i a, μ.real {ω | R ω i = a} = sol.varProb (by omega) i a)
    (hcov : ∀ i j a, pairIndicatorCov μ R i j a ≤ C * (sol.pairMutualInfo h2 i j) ^ p) :
    μ.real {ω | ¬ spec.IsEpsBalanced η (R ω)} ≤ (Fintype.card D : ℝ) * C * α ^ p / η ^ 2 := by
  classical
  have hsub : {ω | ¬ spec.IsEpsBalanced η (R ω)} ⊆
      ⋃ a ∈ (Finset.univ : Finset D),
        {ω | η ≤ |roundedLabelWeight spec R a ω - spec.target a|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, CardinalitySpec.isEpsBalanced_iff, not_forall, not_le] at hω
    obtain ⟨a, ha⟩ := hω
    exact Set.mem_biUnion (Finset.mem_univ a) (le_of_lt ha)
  have hunion : μ.real {ω | ¬ spec.IsEpsBalanced η (R ω)} ≤
      ∑ a : D, μ.real {ω | η ≤ |roundedLabelWeight spec R a ω - spec.target a|} :=
    (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le _ _)
  have hcheb (a : D) : μ.real {ω | η ≤ |roundedLabelWeight spec R a ω - spec.target a|} ≤
      C * α ^ p / η ^ 2 := by
    have hmem : MemLp (fun ω => roundedLabelWeight spec R a ω - spec.target a) 2 μ :=
      MemLp.of_bound ((measurable_roundedLabelWeight spec fun i => hR i a).sub
        measurable_const).aestronglyMeasurable (1 + |spec.target a|) (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs]
          refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
          rw [roundedLabelWeight_def, CardinalitySpec.labelWeight_def, abs_of_nonneg
            (Finset.sum_nonneg fun i _ => by
              split_ifs <;> [exact spec.vertexWeight_nonneg i; exact le_rfl])]
          exact (Finset.sum_le_sum fun i _ => by
            split_ifs <;> [exact le_rfl; exact spec.vertexWeight_nonneg i]).trans_eq
            spec.sum_vertexWeight)
    have hsq_set : {ω | η ≤ |roundedLabelWeight spec R a ω - spec.target a|} =
        {ω | η ^ 2 ≤ (roundedLabelWeight spec R a ω - spec.target a) ^ 2} := by
      ext ω
      exact ⟨fun h => (pow_le_pow_left₀ hη.le h 2).trans_eq (sq_abs _),
        fun h => le_of_sq_le_sq (h.trans_eq (sq_abs _).symm) (abs_nonneg _)⟩
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      hmem.integrable_sq (η ^ 2)
    have hvar_eq : ∫ ω, (roundedLabelWeight spec R a ω - spec.target a) ^ 2 ∂μ =
        Var[roundedLabelWeight spec R a; μ] := by
      rw [variance_eq_integral (measurable_roundedLabelWeight spec fun i => hR i a).aemeasurable,
        integral_roundedLabelWeight sol (by omega) hcard (fun i => hR i a) (fun i => hmarg i a)]
    rw [← hsq_set, hvar_eq] at hmarkov
    exact ((le_div_iff₀' (sq_pos_of_pos hη)).mpr hmarkov).trans
      (div_le_div_of_nonneg_right
        (variance_roundedLabelWeight_le_of_pairCov sol h2 hC hp0 hp1 hind
          (fun i => hR i a) (fun i j => hcov i j a))
        (sq_nonneg η))
  refine hunion.trans ((Finset.sum_le_sum fun a _ => hcheb a).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc', mul_assoc]

private theorem extract_balanced_gcsp_of_alphaIndependent {k l : ℕ} (I : CardinalityGCSP V D k)
    (hl2 : 2 ≤ l) (hw : I.gcsp.NonnegWeights) (hb : I.gcsp.PayoffBounded 0 1)
    (htw : I.gcsp.totalWeight ≤ 1) {α C p η : ℝ} (hC : 0 ≤ C) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hη : 0 < η) (hfail_lt : (Fintype.card D : ℝ) * C * α ^ p / η ^ 2 < 1)
    (s' : LasserreSolution V D l E) (hs' : s'.SatisfiesCardinality I.cardSpec)
    (hi' : s'.IsAlphaIndependent hl2 I.cardSpec.vertexWeight α) {R : Ω → V → D}
    (hmeas : ∀ i a, MeasurableSet {ω | R ω i = a})
    (hmarg : ∀ i a, μ.real {ω | R ω i = a} = s'.varProb (by omega) i a)
    (hcov : ∀ i j a, pairIndicatorCov μ R i j a ≤ C * (s'.pairMutualInfo hl2 i j) ^ p) :
    μ.real {ω | ¬ I.cardSpec.IsEpsBalanced η (R ω)} ≤ (Fintype.card D : ℝ) * C * α ^ p / η ^ 2 ∧
      (∃ ω : Ω, I.cardSpec.IsEpsBalanced η (R ω) ∧
        (∫ ω', I.gcsp.eval (R ω') ∂μ) - (Fintype.card D : ℝ) * C * α ^ p / η ^ 2 ≤
          I.gcsp.eval (R ω)) ∧
      (∃ ω : Ω, I.cardSpec.IsEpsBalanced η (R ω) ∧
        I.gcsp.eval (R ω) ≤
          (∫ ω', I.gcsp.eval (R ω') ∂μ) + (Fintype.card D : ℝ) * C * α ^ p / η ^ 2) := by
  classical
  have hconc := prob_not_isEpsBalanced_le_of_pairCov (μ := μ) s' hl2 hs' hC hp0 hp1 hη hi'
    hmeas hmarg hcov
  have hcompl : {ω | I.cardSpec.IsEpsBalanced η (R ω)}ᶜ =
      {ω | ¬ I.cardSpec.IsEpsBalanced η (R ω)} := rfl
  have h0 : ∀ ω, 0 ≤ I.gcsp.eval (R ω) := fun ω => by
    simpa only [mul_zero] using I.gcsp.totalWeight_mul_le_eval hw hb (R ω)
  have h1 : ∀ ω, I.gcsp.eval (R ω) ≤ 1 := fun ω =>
    (I.gcsp.eval_le_totalWeight_mul hw hb (R ω)).trans (by linarith)
  obtain ⟨ω₁, hω₁A, hω₁⟩ := exists_mem_ge_integral_sub_mul_measureReal_compl (μ := μ)
    (measurable_gcsp_eval I.gcsp hmeas).aestronglyMeasurable h0 h1
    (measurable_isEpsBalanced I.cardSpec η hmeas) (hcompl.symm ▸ hconc.trans_lt hfail_lt)
  obtain ⟨ω₂, hω₂A, hω₂⟩ := exists_mem_le_integral_add_mul_measureReal_compl (μ := μ)
    (measurable_gcsp_eval I.gcsp hmeas).aestronglyMeasurable h0 h1
    (measurable_isEpsBalanced I.cardSpec η hmeas) (hcompl.symm ▸ hconc.trans_lt hfail_lt)
  rw [hcompl] at hω₁ hω₂
  exact ⟨hconc, ⟨ω₁, hω₁A, by linarith⟩, ⟨ω₂, hω₂A, by linarith⟩⟩

/-- General global-cardinality `k`-CSP conditioning and rounding (maximization)
[RaghavendraTan2012, Sections 3--4, pp. 7--11]. Noncomputable existential rounding guarantee for
`η`-approximate weighted-vertex balance; polynomial-time SDP solving and algorithmic sampling are
left open. -/
theorem cardinalityGCSP_conditioning_and_rounding_max {k l m : ℕ} (I : CardinalityGCSP V D k)
    (hl2 : 2 ≤ l) (hk : k ≤ l) (hw : I.gcsp.NonnegWeights) (hb : I.gcsp.PayoffBounded 0 1)
    (htw : I.gcsp.totalWeight ≤ 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hm : Nat.ceil (2 * Real.logb 2 (Fintype.card D) / α ^ 2) + 1 ≤ m)
    (sol : LasserreSolution V D (l + m) E) (hcard : sol.SatisfiesCardinality I.cardSpec)
    (roundOf : (s : LasserreSolution V D l E) → s.SatisfiesCardinality I.cardSpec →
      s.IsAlphaIndependent hl2 I.cardSpec.vertexWeight α → (Ω → V → D))
    {C p η : ℝ} (hC : 0 ≤ C) (hp0 : 0 < p) (hp1 : p ≤ 1) (hη : 0 < η)
    (hfail_lt : (Fintype.card D : ℝ) * C * α ^ p / η ^ 2 < 1)
    (hmeas : ∀ s hs hi i a, MeasurableSet {ω | roundOf s hs hi ω i = a})
    (hmarg : ∀ s hs hi i a, μ.real {ω | roundOf s hs hi ω i = a} = s.varProb (by omega) i a)
    (hcov : ∀ s hs hi i j a,
      pairIndicatorCov μ (roundOf s hs hi) i j a ≤ C * (s.pairMutualInfo hl2 i j) ^ p) :
    ∃ (s' : LasserreSolution V D l E) (hs' : s'.SatisfiesCardinality I.cardSpec)
      (hi' : s'.IsAlphaIndependent hl2 I.cardSpec.vertexWeight α),
      sol.obj I.gcsp (by omega) - α ≤ s'.obj I.gcsp hk ∧
      μ.real {ω | ¬ I.cardSpec.IsEpsBalanced η (roundOf s' hs' hi' ω)} ≤
        (Fintype.card D : ℝ) * C * α ^ p / η ^ 2 ∧
      ∃ ω : Ω, I.cardSpec.IsEpsBalanced η (roundOf s' hs' hi' ω) ∧
        (∫ ω', I.gcsp.eval (roundOf s' hs' hi' ω') ∂μ) -
            (Fintype.card D : ℝ) * C * α ^ p / η ^ 2 ≤
          I.gcsp.eval (roundOf s' hs' hi' ω) := by
  classical
  obtain ⟨S, _, xS, hpos, hs', hi', hobj'⟩ := sol.exists_conditionSet_alphaIndependent_max_of_ceil
    I.cardSpec hl2 hk I.gcsp hw hb htw hα0 hα1 hm hcard
  set s' := sol.conditionSet S (r' := l) (by omega) xS hpos
  obtain ⟨hconc, hmax, _⟩ := extract_balanced_gcsp_of_alphaIndependent (μ := μ) I hl2 hw hb htw
    hC hp0 hp1 hη hfail_lt s' hs' hi' (hmeas s' hs' hi') (hmarg s' hs' hi') (hcov s' hs' hi')
  exact ⟨s', hs', hi', hobj', hconc, hmax⟩

/-- General global-cardinality `k`-CSP conditioning and rounding (minimization)
[RaghavendraTan2012, Sections 3--4, pp. 7--11]. Noncomputable existential rounding guarantee for
`η`-approximate weighted-vertex balance; polynomial-time SDP solving and algorithmic sampling are
left open. -/
theorem cardinalityGCSP_conditioning_and_rounding_min {k l m : ℕ} (I : CardinalityGCSP V D k)
    (hl2 : 2 ≤ l) (hk : k ≤ l) (hw : I.gcsp.NonnegWeights) (hb : I.gcsp.PayoffBounded 0 1)
    (htw : I.gcsp.totalWeight ≤ 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hm : Nat.ceil (2 * Real.logb 2 (Fintype.card D) / α ^ 2) + 1 ≤ m)
    (sol : LasserreSolution V D (l + m) E) (hcard : sol.SatisfiesCardinality I.cardSpec)
    (roundOf : (s : LasserreSolution V D l E) → s.SatisfiesCardinality I.cardSpec →
      s.IsAlphaIndependent hl2 I.cardSpec.vertexWeight α → (Ω → V → D))
    {C p η : ℝ} (hC : 0 ≤ C) (hp0 : 0 < p) (hp1 : p ≤ 1) (hη : 0 < η)
    (hfail_lt : (Fintype.card D : ℝ) * C * α ^ p / η ^ 2 < 1)
    (hmeas : ∀ s hs hi i a, MeasurableSet {ω | roundOf s hs hi ω i = a})
    (hmarg : ∀ s hs hi i a, μ.real {ω | roundOf s hs hi ω i = a} = s.varProb (by omega) i a)
    (hcov : ∀ s hs hi i j a,
      pairIndicatorCov μ (roundOf s hs hi) i j a ≤ C * (s.pairMutualInfo hl2 i j) ^ p) :
    ∃ (s' : LasserreSolution V D l E) (hs' : s'.SatisfiesCardinality I.cardSpec)
      (hi' : s'.IsAlphaIndependent hl2 I.cardSpec.vertexWeight α),
      s'.obj I.gcsp hk ≤ sol.obj I.gcsp (by omega) + α ∧
      μ.real {ω | ¬ I.cardSpec.IsEpsBalanced η (roundOf s' hs' hi' ω)} ≤
        (Fintype.card D : ℝ) * C * α ^ p / η ^ 2 ∧
      ∃ ω : Ω, I.cardSpec.IsEpsBalanced η (roundOf s' hs' hi' ω) ∧
        I.gcsp.eval (roundOf s' hs' hi' ω) ≤
          (∫ ω', I.gcsp.eval (roundOf s' hs' hi' ω') ∂μ) +
            (Fintype.card D : ℝ) * C * α ^ p / η ^ 2 := by
  classical
  obtain ⟨S, _, xS, hpos, hs', hi', hobj'⟩ := sol.exists_conditionSet_alphaIndependent_min_of_ceil
    I.cardSpec hl2 hk I.gcsp hw hb htw hα0 hα1 hm hcard
  set s' := sol.conditionSet S (r' := l) (by omega) xS hpos
  obtain ⟨hconc, _, hmin⟩ := extract_balanced_gcsp_of_alphaIndependent (μ := μ) I hl2 hw hb htw
    hC hp0 hp1 hη hfail_lt s' hs' hi' (hmeas s' hs' hi') (hmarg s' hs' hi') (hcov s' hs' hi')
  exact ⟨s', hs', hi', hobj', hconc, hmin⟩

end GeneralCardinalityCSP

/-! ### Non-vacuous concrete witness (`2 K₂` disconnected bisection instance) -/

private example : ∃ G : BisectionInstance (Fin 4),
    G.minBisectionOpt ≤ 0 ∧
    ∃ S : Finset (Fin 4), S.card = 2 ∧ cutFrac G.weight S ≤ 1 / 10 := by
  let twoEdgesBisection : BisectionInstance (Fin 4) :=
    { weight u v := if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
        then 1 else 0
      targetCard := 2
      weight_nonneg u v := by split_ifs <;> norm_num
      weight_symm u v := by fin_cases u <;> fin_cases v <;> simp
      weight_diag u := by fin_cases u <;> simp
      totalDoubledWeight_pos := by
        simp only [Cslib.WeightedCut.totalDoubledWeight, Cslib.WeightedCut.rowDeg,
          Fin.sum_univ_four]
        norm_num
      targetCard_pos := by norm_num
      targetCard_lt_card := by decide
      card_eq_two_mul := by decide }
  have h0 : twoEdgesBisection.minBisectionOpt ≤ 0 := by
    refine (twoEdgesBisection.minBisectionOpt_le_cutFrac
      (S := ({0, 1} : Finset (Fin 4))) (by decide)).trans_eq ?_
    have hcut0 : Cslib.WeightedCut.cutWeight twoEdgesBisection.weight ({0, 1} : Finset (Fin 4)) =
        0 := by
      simp only [Cslib.WeightedCut.cutWeight, twoEdgesBisection,
        show (Finset.univ : Finset (Fin 4)) \ {0, 1} = {2, 3} by decide]
      refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
      fin_cases u <;> fin_cases v <;> simp_all
    rw [cutFrac_def, hcut0, mul_zero, zero_div]
  refine ⟨twoEdgesBisection, h0, ?_⟩
  obtain ⟨S, hcard, hcut⟩ := twoEdgesBisection.minBisection_round_of_lasserreMinOpt
    (ε := 0) (δ := 1 / 10) (by norm_num) le_rfl
    ((twoEdgesBisection.lasserreMinOpt_le_minBisectionOpt _ _).trans h0)
  exact ⟨S, hcard, by simpa using hcut⟩

end Cslib.Algorithms.Optimization.SDP.Cardinality
