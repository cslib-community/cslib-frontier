/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamsonCurve
public import CslibFrontier.Algorithms.Optimization.SDP.Cardinality.InformationConditioning
public import CslibFrontier.Algorithms.Optimization.SDP.Cardinality.ThresholdRounding
public import CslibFrontier.Algorithms.Optimization.SDP.GoemansWilliamsonBridge
import CslibFrontier.Foundations.Probability.Gaussian.ThresholdCutRatio
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Raghavendra--Tan Lasserre SDP Rounding for Max-Bisection and `α`-Max-Cut

Formalizes the Max-Bisection and `α`-Max-Cut rounding guarantees of Raghavendra and Tan
[RaghavendraTan2012, Theorem 1.1 and Sections 3--5, pp. 3--4, 7--14], combining `Lasserre` and
`InformationConditioning` (Theorem 4.6 conditioning), `ThresholdRounding` (Algorithm 5.3, Lemma
5.4, Theorem 5.6 HGR variance control, Section 5.4 rebalancing), and `ThresholdCutRatio` (the
unconditional `17 / 20 = 0.85` single-edge threshold-rounding ratio).

## Main definitions

* `AlphaMaxCutInstance`, `MaxBisectionInstance`: weighted-edge (uniform-vertex) loopless undirected
  graphs with positive total edge weight and target side cardinality `m ∈ {1, …, |V| - 1}` (resp.
  `|V| = 2 m ≥ 2`).
* `AlphaMaxCutInstance.alphaMaxCutOpt`, `MaxBisectionInstance.maxBisectionOpt`: optimal cut
  fractions, bridged to `CardinalityGCSP.balancedOpt`, `maxCutGCSP`, and `MaxCut.cutFraction`.
* `exactCardCutRounds`, `approxBalanceCutRounds`: explicit `O(poly(1 / δ))` Lasserre round bounds.

## Main results

* `AlphaMaxCutInstance.exists_cutFrac_ge_avg`, `MaxBisectionInstance.half_lt_maxBisectionOpt`:
  exact loopless averaging lower bounds (`2 m (N - m) / (N (N - 1))` and `n / (2 n - 1) > 1 / 2`).
* `MaxBisectionInstance.maxBisection_round_seventeen_twentieths`,
  `MaxBisectionInstance.maxBisection_lasserreOpt_ratio` (**RT12 Theorem 1.1, Part 1**): exact
  bisection achieving `(17 / 20 - δ) * lasserreOpt r` and `(17 / 20 - δ) * maxBisectionOpt`.
* `MaxBisectionInstance.maxBisection_near_bipartite_of_sol`,
  `MaxBisectionInstance.maxBisection_near_bipartite_of_lasserreOpt` (**RT12 Theorem 1.1, Part 2**):
  given value `≥ 1 - ε`, yields an exact bisection achieving `1 - (√2 + 1) * √ε - δ`.
* `AlphaMaxCutInstance.alphaMaxCut_round_seventeen_twentieths`,
  `AlphaMaxCutInstance.alphaMaxCut_lasserreOpt_ratio`,
  `AlphaMaxCutInstance.alphaMaxCut_near_bipartite_of_sol`,
  `weightedBalance_maxCut_round_seventeen_twentieths`: `α`-Max-Cut and weighted-vertex versions.

## Scope and limitations

Matching `GoemansWilliamsonCurve` and `InformationConditioning`, every theorem takes a supplied
feasible `r`-round local-moment `LasserreSolution` (or bounds `lasserreOpt r`) and proves
noncomputable distributional/existential or integrality-gap rounding guarantees with explicit
`O(poly(1 / δ))` round bounds. Polynomial-time SDP solving and algorithmic Gaussian sampling are
left open. The `17 / 20 = 0.85` Max-Bisection approximation ratio matches Raghavendra--Tan (SODA
2012, Theorem 1.1; later improved to `0.8776` by Austrin, Benabbas, and Georgiou, SODA 2013).
`MaxBisectionInstance` and `AlphaMaxCutInstance` theorems guarantee exact uniform-vertex
cardinality (`S.card = targetCard`), whereas `weightedBalance_maxCut_round_seventeen_twentieths`
targets `η`-approximate weighted-vertex balance (`CardinalitySpec.IsEpsBalanced η`).

## Attribution

Clean-room formalization building read-only on merged Apache-2.0 `CslibFrontier` modules by Samuel
Schlesinger (`Lasserre`, `InformationConditioning`, `ThresholdRounding`, `ThresholdCutRatio`,
`BasicCSP`, `GoemansWilliamsonBridge`, `WeightedCut`), Renfei Zhou (`WeightedCut`), and Edward
Lockhart (`GoemansWilliamsonCurve`).

## References

* [P. Raghavendra, N. Tan, *Approximating CSPs with Global Cardinality Constraints Using SDP
  Hierarchies*][RaghavendraTan2012], Theorem 1.1, Definition 3.4, Sections 3--5 (pp. 3--4, 7--14).
* [M. X. Goemans, D. P. Williamson, *Improved Approximation Algorithms for Maximum Cut and
  Satisfiability Problems Using Semidefinite Programming*][GoemansWilliamson1995].
-/

public section

open Finset MeasureTheory ProbabilityTheory Real Set
open Cslib.ForMathlib.ProbabilityTheory
open scoped RealInnerProductSpace BigOperators

namespace Cslib.Algorithms.Optimization.SDP.Cardinality

/-! ### `α`-Max-Cut and Max-Bisection instances, optima, and GCSP bridges -/

/-- Weighted-edge (uniform-vertex) loopless undirected graph with target side cardinality
`targetCard ∈ (0, |V|)` (`α`-Max-Cut,
[RaghavendraTan2012, Section 1.1, p. 3; Definition 3.4, p. 7]). -/
structure AlphaMaxCutInstance (V : Type*) [Fintype V] where
  /-- Symmetric nonnegative loopless edge weight matrix. -/
  weight : V → V → ℝ
  /-- Target number of vertices assigned to side `true`. -/
  targetCard : ℕ
  /-- Edge weights are nonnegative. -/
  weight_nonneg : ∀ u v, 0 ≤ weight u v
  /-- Edge weights are symmetric. -/
  weight_symm : ∀ u v, weight u v = weight v u
  /-- The graph has no self-loops. -/
  weight_diag : ∀ u, weight u u = 0
  /-- Twice the total edge weight is strictly positive. -/
  totalDoubledWeight_pos : 0 < Cslib.WeightedCut.totalDoubledWeight weight
  /-- Target cardinality is positive (`0 < targetCard`). -/
  targetCard_pos : 0 < targetCard
  /-- Target cardinality is strictly less than `|V|`. -/
  targetCard_lt_card : targetCard < Fintype.card V

namespace AlphaMaxCutInstance
variable {V : Type*} [Fintype V]

/-- Every `AlphaMaxCutInstance` has at least two vertices. -/
theorem two_le_card (G : AlphaMaxCutInstance V) : 2 ≤ Fintype.card V := by
  have := G.targetCard_pos
  have := G.targetCard_lt_card
  omega
/-- Positivity of `(Fintype.card V : ℝ)`. -/
theorem card_pos_real (G : AlphaMaxCutInstance V) : (0 : ℝ) < Fintype.card V :=
  Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by decide : 0 < 2) G.two_le_card)
/-- Every `AlphaMaxCutInstance` has a nonempty vertex type. -/
theorem nonempty (G : AlphaMaxCutInstance V) : Nonempty V :=
  Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) G.two_le_card)
/-- Smaller side fraction `min (m / |V|) (1 - m / |V|) ∈ (0, 1 / 2]`. -/
noncomputable def balanceParam (G : AlphaMaxCutInstance V) : ℝ :=
  min ((G.targetCard : ℝ) / Fintype.card V) (1 - (G.targetCard : ℝ) / Fintype.card V)
@[scoped grind =] theorem balanceParam_def (G : AlphaMaxCutInstance V) : G.balanceParam =
    min ((G.targetCard : ℝ) / Fintype.card V) (1 - (G.targetCard : ℝ) / Fintype.card V) := by
  rw [balanceParam]
theorem balanceParam_pos (G : AlphaMaxCutInstance V) : 0 < G.balanceParam :=
  lt_min (div_pos (Nat.cast_pos.mpr G.targetCard_pos) G.card_pos_real)
    (sub_pos.mpr ((div_lt_one G.card_pos_real).mpr (Nat.cast_lt.mpr G.targetCard_lt_card)))
scoped grind_pattern balanceParam_pos => G.balanceParam
theorem balanceParam_le_half (G : AlphaMaxCutInstance V) : G.balanceParam ≤ 1 / 2 := by
  rw [balanceParam_def]
  rcases le_total ((G.targetCard : ℝ) / Fintype.card V) (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)
scoped grind_pattern balanceParam_le_half => G.balanceParam
/-- Minimum side size expressed via `balanceParam`: `min m (|V| - m) = balanceParam * |V|`. -/
theorem min_side_eq_balanceParam_mul_card (G : AlphaMaxCutInstance V) :
    min (G.targetCard : ℝ) ((Fintype.card V : ℝ) - G.targetCard) =
      G.balanceParam * Fintype.card V := by
  rw [balanceParam_def, min_mul_of_nonneg _ _ G.card_pos_real.le,
    div_mul_cancel₀ _ G.card_pos_real.ne', sub_mul, one_mul, div_mul_cancel₀ _ G.card_pos_real.ne']
/-- Normalized ordered-pair edge distribution `w u v / totalDoubledWeight w` summing to `1`. -/
noncomputable def normEdgeWeight (G : AlphaMaxCutInstance V) (e : V × V) : ℝ :=
  G.weight e.1 e.2 / Cslib.WeightedCut.totalDoubledWeight G.weight
@[scoped grind =] theorem normEdgeWeight_def (G : AlphaMaxCutInstance V) (e : V × V) :
    G.normEdgeWeight e = G.weight e.1 e.2 / Cslib.WeightedCut.totalDoubledWeight G.weight := by
  rw [normEdgeWeight]
theorem normEdgeWeight_nonneg (G : AlphaMaxCutInstance V) (e : V × V) :
    0 ≤ G.normEdgeWeight e :=
  div_nonneg (G.weight_nonneg e.1 e.2) G.totalDoubledWeight_pos.le
scoped grind_pattern normEdgeWeight_nonneg => G.normEdgeWeight e
@[simp, scoped grind =] theorem sum_normEdgeWeight (G : AlphaMaxCutInstance V) :
    ∑ e : V × V, G.normEdgeWeight e = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [normEdgeWeight_def, ← Finset.sum_div]
  exact div_self G.totalDoubledWeight_pos.ne'
/-- Uniform-vertex global cardinality specification targeting `targetCard / |V|` on `true`. -/
noncomputable def cardSpec (G : AlphaMaxCutInstance V) : CardinalitySpec V Bool :=
  letI : Nonempty V := G.nonempty
  CardinalitySpec.uniform
    (fun b => if b then (G.targetCard : ℝ) / Fintype.card V
      else 1 - (G.targetCard : ℝ) / Fintype.card V)
    (fun b => by
      cases b
      · exact sub_nonneg.mpr
          ((div_le_one G.card_pos_real).mpr (Nat.cast_le.mpr G.targetCard_lt_card.le))
      · exact div_nonneg (Nat.cast_nonneg _) G.card_pos_real.le)
    (by simp)
@[simp, scoped grind =] theorem cardSpec_vertexWeight (G : AlphaMaxCutInstance V) (i : V) :
    G.cardSpec.vertexWeight i = (Fintype.card V : ℝ)⁻¹ := by
  have : Nonempty V := G.nonempty
  rw [cardSpec, CardinalitySpec.uniform_vertexWeight]
@[simp, scoped grind =] theorem cardSpec_target_true (G : AlphaMaxCutInstance V) :
    G.cardSpec.target true = (G.targetCard : ℝ) / Fintype.card V := by
  have : Nonempty V := G.nonempty
  simp [cardSpec]
@[simp, scoped grind =] theorem cardSpec_target_false (G : AlphaMaxCutInstance V) :
    G.cardSpec.target false = 1 - (G.targetCard : ℝ) / Fintype.card V := by
  have : Nonempty V := G.nonempty
  simp [cardSpec]
/-- `cardSpec.IsBalanced σ` holds iff exactly `targetCard` vertices receive `true`. -/
theorem isBalanced_cardSpec_iff (G : AlphaMaxCutInstance V) (σ : V → Bool) :
    G.cardSpec.IsBalanced σ ↔ (Finset.univ.filter fun i => σ i = true).card = G.targetCard := by
  have hlabel (b : Bool) : G.cardSpec.labelWeight σ b =
      ((Finset.univ.filter fun i => σ i = b).card : ℝ) / Fintype.card V := by
    rw [CardinalitySpec.labelWeight_def]
    simp_rw [cardSpec_vertexWeight]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [CardinalitySpec.isBalanced_iff]
  refine ⟨fun hbal => ?_, fun hcard b => ?_⟩
  · have ht := hbal true
    rw [hlabel true, cardSpec_target_true, div_left_inj₀ G.card_pos_real.ne'] at ht
    exact_mod_cast ht
  · cases b
    · rw [hlabel false, cardSpec_target_false]
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (p := fun i => σ i = true)
      have hf : Finset.univ.filter (fun i => ¬σ i = true) =
          Finset.univ.filter (fun i => σ i = false) := by
        ext i
        cases σ i <;> simp
      rw [Finset.card_univ, hf, hcard] at hpart
      have hcast : ((Finset.univ.filter fun i => σ i = false).card : ℝ) =
          (Fintype.card V : ℝ) - G.targetCard := by
        rw [show (Finset.univ.filter fun i => σ i = false).card = Fintype.card V - G.targetCard
          by omega, Nat.cast_sub G.targetCard_lt_card.le]
      rw [hcast, sub_div, div_self G.card_pos_real.ne']
    · rw [hlabel true, cardSpec_target_true, hcard]
/-- Every `AlphaMaxCutInstance` admits at least one subset of cardinality `targetCard`. -/
theorem exists_exactCard (G : AlphaMaxCutInstance V) : ∃ S : Finset V, S.card = G.targetCard := by
  have hle : G.targetCard ≤ (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    exact G.targetCard_lt_card.le
  obtain ⟨S, _, hcard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨S, hcard⟩
/-- Canonical `CardinalityGCSP` encoding of `G` via `maxCutGCSP id G.normEdgeWeight`. -/
noncomputable def toCardinalityGCSP (G : AlphaMaxCutInstance V) : CardinalityGCSP V Bool 2 :=
  ⟨maxCutGCSP id G.normEdgeWeight, G.cardSpec⟩
@[simp, scoped grind =] theorem toCardinalityGCSP_gcsp (G : AlphaMaxCutInstance V) :
    G.toCardinalityGCSP.gcsp = maxCutGCSP id G.normEdgeWeight := by rw [toCardinalityGCSP]
@[simp, scoped grind =] theorem toCardinalityGCSP_cardSpec (G : AlphaMaxCutInstance V) :
    G.toCardinalityGCSP.cardSpec = G.cardSpec := by rw [toCardinalityGCSP]
theorem nonnegWeights_toCardinalityGCSP (G : AlphaMaxCutInstance V) :
    G.toCardinalityGCSP.gcsp.NonnegWeights :=
  (nonnegWeights_maxCutGCSP id G.normEdgeWeight).mpr G.normEdgeWeight_nonneg
theorem payoffBounded_toCardinalityGCSP (G : AlphaMaxCutInstance V) :
    G.toCardinalityGCSP.gcsp.PayoffBounded 0 1 :=
  payoffBounded_maxCutGCSP id G.normEdgeWeight
@[scoped grind =] theorem totalWeight_toCardinalityGCSP (G : AlphaMaxCutInstance V) :
    G.toCardinalityGCSP.gcsp.totalWeight = 1 := by
  rw [toCardinalityGCSP_gcsp, totalWeight_maxCutGCSP, sum_normEdgeWeight]
/-- Normalized cut weight of `maxCutGCSP` matches `ThresholdRounding.cutFrac` identically. -/
@[scoped grind =] theorem eval_toCardinalityGCSP [DecidableEq V]
    (G : AlphaMaxCutInstance V) (σ : V → Bool) :
    G.toCardinalityGCSP.gcsp.eval σ =
      cutFrac G.weight (Finset.univ.filter fun i => σ i = true) := by
  rw [toCardinalityGCSP_gcsp, eval_maxCutGCSP, Cslib.Algorithms.Lean.MaxCut.cutValue,
    Fintype.sum_prod_type]
  simp only [id_eq]
  set S := Finset.univ.filter fun i => σ i = true
  have hsplit : ∑ u : V, ∑ v : V, (if σ u ≠ σ v then G.normEdgeWeight (u, v) else 0) =
      (∑ u : V, ∑ v : V, if u ∈ S ∧ v ∉ S then G.weight u v else 0) /
          Cslib.WeightedCut.totalDoubledWeight G.weight +
        (∑ u : V, ∑ v : V, if u ∈ Sᶜ ∧ v ∉ Sᶜ then G.weight u v else 0) /
          Cslib.WeightedCut.totalDoubledWeight G.weight := by
    rw [← add_div, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [S, normEdgeWeight_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl]
    cases σ u <;> cases σ v <;> simp
  rw [hsplit, ← Cslib.WeightedCut.cutWeight_eq_sum_ite, ← Cslib.WeightedCut.cutWeight_eq_sum_ite,
    Finset.compl_eq_univ_sdiff, Cslib.WeightedCut.cutWeight_univ_sdiff_of_symm G.weight_symm,
    ← add_div, ← two_mul, cutFrac_def]
/-- Bridge to `Cslib.Algorithms.Lean.MaxCut.cutFraction`. -/
@[simp, scoped grind =] theorem cutFraction_eq_cutFrac [DecidableEq V]
    (G : AlphaMaxCutInstance V) (σ : V → Bool) :
    Cslib.Algorithms.Lean.MaxCut.cutFraction id G.normEdgeWeight σ =
      cutFrac G.weight (Finset.univ.filter fun i => σ i = true) := by
  rw [Cslib.Algorithms.Lean.MaxCut.cutFraction, sum_normEdgeWeight, div_one,
    ← eval_maxCutGCSP, ← toCardinalityGCSP_gcsp, eval_toCardinalityGCSP]
/-- Optimal `α`-Max-Cut fraction over all subsets of exact cardinality `targetCard`. -/
noncomputable def alphaMaxCutOpt [DecidableEq V] (G : AlphaMaxCutInstance V) : ℝ :=
  sSup (cutFrac G.weight '' {S : Finset V | S.card = G.targetCard})
theorem alphaMaxCutOpt_def [DecidableEq V] (G : AlphaMaxCutInstance V) :
    G.alphaMaxCutOpt = sSup (cutFrac G.weight '' {S : Finset V | S.card = G.targetCard}) := by rfl
theorem cutFrac_le_alphaMaxCutOpt [DecidableEq V] (G : AlphaMaxCutInstance V) {S : Finset V}
    (hS : S.card = G.targetCard) : cutFrac G.weight S ≤ G.alphaMaxCutOpt :=
  le_csSup ((Set.toFinite _).image (cutFrac G.weight)).bddAbove ⟨S, hS, rfl⟩
@[simp, scoped grind =] theorem alphaMaxCutOpt_eq_balancedOpt [DecidableEq V]
    (G : AlphaMaxCutInstance V) : G.alphaMaxCutOpt = G.toCardinalityGCSP.balancedOpt := by
  rw [alphaMaxCutOpt_def, CardinalityGCSP.balancedOpt_def]
  congr 1
  ext r
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨fun i => decide (i ∈ S), (G.isBalanced_cardSpec_iff _).mpr (by simpa using hS), ?_⟩
    rw [eval_toCardinalityGCSP]
    congr 1
    ext i
    simp
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨Finset.univ.filter fun i => σ i = true, (G.isBalanced_cardSpec_iff σ).mp hσ,
      (G.eval_toCardinalityGCSP σ).symm⟩
theorem alphaMaxCutOpt_le_lasserreOpt [DecidableEq V] (G : AlphaMaxCutInstance V) (r : ℕ)
    (h2 : 2 ≤ r) : G.alphaMaxCutOpt ≤ G.toCardinalityGCSP.lasserreOpt r h2 := by
  obtain ⟨S, hS⟩ := G.exists_exactCard
  rw [alphaMaxCutOpt_eq_balancedOpt]
  exact G.toCardinalityGCSP.balancedOpt_le_lasserreOpt r h2
    ⟨fun i => decide (i ∈ S), (G.isBalanced_cardSpec_iff _).mpr (by simpa using hS)⟩
/-- The set of feasible `r`-round Lasserre objective values of `G` is nonempty. -/
theorem lasserreObjSet_nonempty [DecidableEq V] (G : AlphaMaxCutInstance V) {r : ℕ} (h2 : 2 ≤ r) :
    {v : ℝ | ∃ (n : ℕ) (sol : LasserreSolution V Bool r (EuclideanSpace ℝ (Fin n))),
      sol.SatisfiesCardinality G.toCardinalityGCSP.cardSpec ∧
        sol.obj G.toCardinalityGCSP.gcsp h2 = v}.Nonempty := by
  obtain ⟨S₀, hS₀⟩ := G.exists_exactCard
  let σ : V → Bool := fun i => decide (i ∈ S₀)
  have hbal : G.cardSpec.IsBalanced σ := (G.isBalanced_cardSpec_iff σ).mpr (by simpa [σ] using hS₀)
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have hu : ‖u‖ = 1 := by simp [u, EuclideanSpace.norm_eq]
  exact ⟨_, 1, LasserreSolution.ofIntegral r hu σ,
    LasserreSolution.ofIntegral_satisfiesCardinality r hu hbal, rfl⟩
/-- Any `α`-Max-Cut instance has a feasible `r`-round Lasserre solution within `η > 0` of
`lasserreOpt r`. -/
theorem exists_lasserreSolution_near_opt [DecidableEq V] (G : AlphaMaxCutInstance V) {r : ℕ}
    (h2 : 2 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (sol : LasserreSolution V Bool r (EuclideanSpace ℝ (Fin n))),
      sol.SatisfiesCardinality G.cardSpec ∧
      G.toCardinalityGCSP.lasserreOpt r h2 - η < sol.obj G.toCardinalityGCSP.gcsp h2 := by
  have hlt := sub_lt_self (G.toCardinalityGCSP.lasserreOpt r h2) hη
  rw [CardinalityGCSP.lasserreOpt_def] at hlt
  obtain ⟨_, ⟨n, sol, hcard, rfl⟩, hv⟩ := exists_lt_of_lt_csSup (G.lasserreObjSet_nonempty h2) hlt
  exact ⟨n, sol, hcard, by rwa [← CardinalityGCSP.lasserreOpt_def] at hv⟩
end AlphaMaxCutInstance

/-- Max-Bisection instance: `AlphaMaxCutInstance` with even vertex count `|V| = 2 * targetCard`
[RaghavendraTan2012, Theorem 1.1, p. 3; Definition 3.4, p. 7]. -/
structure MaxBisectionInstance (V : Type*) [Fintype V] extends AlphaMaxCutInstance V where
  /-- Even vertex count `|V| = 2 * targetCard`. -/
  card_eq_two_mul : Fintype.card V = 2 * targetCard

namespace MaxBisectionInstance
variable {V : Type*} [Fintype V]
private theorem targetCard_div_card (G : MaxBisectionInstance V) :
    (G.targetCard : ℝ) / Fintype.card V = 1 / 2 := by
  rw [G.card_eq_two_mul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [Nat.cast_ne_zero.mpr G.targetCard_pos.ne']
@[simp, scoped grind =] theorem balanceParam_eq_half (G : MaxBisectionInstance V) :
    G.toAlphaMaxCutInstance.balanceParam = 1 / 2 := by
  rw [AlphaMaxCutInstance.balanceParam_def, G.targetCard_div_card]
  norm_num
@[simp, scoped grind =] theorem cardSpec_eq_bisection (G : MaxBisectionInstance V) :
    letI : Nonempty V := G.toAlphaMaxCutInstance.nonempty
    G.toAlphaMaxCutInstance.cardSpec = CardinalitySpec.bisection := by
  have : Nonempty V := G.toAlphaMaxCutInstance.nonempty
  ext x
  · simp
  · cases x
    · simp [G.targetCard_div_card]
      norm_num
    · simp [G.targetCard_div_card]
/-- Optimal Max-Bisection cut fraction over all exact bisections `|S| = |V| / 2`. -/
noncomputable def maxBisectionOpt [DecidableEq V] (G : MaxBisectionInstance V) : ℝ :=
  sSup (cutFrac G.weight '' {S : Finset V | S.card = G.targetCard})
@[simp, scoped grind =] theorem maxBisectionOpt_eq_alphaMaxCutOpt [DecidableEq V]
    (G : MaxBisectionInstance V) : G.maxBisectionOpt = G.toAlphaMaxCutInstance.alphaMaxCutOpt := by
  rw [maxBisectionOpt, AlphaMaxCutInstance.alphaMaxCutOpt]
end MaxBisectionInstance

/-! ### Exact loopless averaging lower bounds (`alphaMaxCutOpt` and `maxBisectionOpt > 1 / 2`) -/

section AveragingLowerBound

/-- Exact loopless averaging lower bound for `α`-Max-Cut: some exact `targetCard`-cut has cut
fraction at least `2 m (|V| - m) / (|V| (|V| - 1))`. -/
theorem AlphaMaxCutInstance.exists_cutFrac_ge_avg {V : Type*} [Fintype V] [DecidableEq V]
    (G : AlphaMaxCutInstance V) :
    ∃ S : Finset V, S.card = G.targetCard ∧
      2 * (G.targetCard : ℝ) * ((Fintype.card V : ℝ) - G.targetCard) /
          ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ≤
        cutFrac G.weight S := by
  let B : Finset (Finset V) := (Finset.univ : Finset V).powersetCard G.targetCard
  obtain ⟨S₀, hS₀⟩ := G.exists_exactCard
  have hBne : B.Nonempty := ⟨S₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S₀, hS₀⟩⟩
  have hcard_uv (u v : V) (huv : u ≠ v) :
      (B.filter fun S => u ∈ S ∧ v ∉ S).card =
        Nat.choose (Fintype.card V - 2) (G.targetCard - 1) := by
    let U : Finset V := (Finset.univ.erase u).erase v
    have hU : U.card = Fintype.card V - 2 := by
      simp [U, Finset.card_erase_of_mem, huv.symm, Nat.sub_sub]
    rw [← hU, ← Finset.card_powersetCard (G.targetCard - 1) U]
    refine Finset.card_bij (fun S _ => S.erase u) (fun S hS => ?_) (fun _ h₁ _ h₂ h => ?_)
      (fun T hT => ?_)
    · simp only [B, U, Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      exact ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => hS.2.2 (h ▸ (Finset.mem_erase.mp hx).2),
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩⟩,
        by rw [Finset.card_erase_of_mem hS.2.1, hS.1.2]⟩
    · simp only [Finset.mem_filter] at h₁ h₂
      rw [← Finset.insert_erase h₁.2.1, ← Finset.insert_erase h₂.2.1, h]
    · simp only [U, Finset.mem_powersetCard] at hT
      have huT : u ∉ T := fun hu => by simpa using hT.1 hu
      have hvT : v ∉ T := fun hv => by simpa using hT.1 hv
      exact ⟨insert u T, by
        simp [B, Finset.mem_powersetCard, Finset.card_insert_of_notMem huT, hT.2,
          Nat.sub_add_cancel G.targetCard_pos, huv.symm, hvT], Finset.erase_insert huT⟩
  have hsum_cut : ∑ S ∈ B, Cslib.WeightedCut.cutWeight G.weight S =
      (Nat.choose (Fintype.card V - 2) (G.targetCard - 1) : ℝ) *
        Cslib.WeightedCut.totalDoubledWeight G.weight := by
    simp_rw [Cslib.WeightedCut.cutWeight_eq_sum_ite]
    rw [Finset.sum_comm, Cslib.WeightedCut.totalDoubledWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by
      rw [Finset.sum_comm, Cslib.WeightedCut.rowDeg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : u = v
      · simp [huv, G.weight_diag v]
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_uv u v huv]
  obtain ⟨S, hSB, hmax⟩ := Finset.exists_max_image B (cutFrac G.weight) hBne
  refine ⟨S, (Finset.mem_powersetCard.mp hSB).2, le_of_mul_le_mul_left
    (le_of_eq_of_le ?_ ((Finset.sum_le_sum hmax).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))) (Nat.cast_pos.mpr hBne.card_pos)⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero G.targetCard_pos.ne'
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' G.two_le_card
  have hchoose : (n + 2) * (n + 1) * Nat.choose n k =
      (k + 1) * (n + 1 - k) * Nat.choose (n + 2) (k + 1) := by
    rw [mul_assoc, (Nat.add_one_mul_choose_eq n k).trans (Nat.choose_succ_right_eq (n + 1) k),
      ← mul_assoc, Nat.add_one_mul_choose_eq (n + 1) k]
    ring
  have hnat : ((Fintype.card V * (Fintype.card V - 1) *
      Nat.choose (Fintype.card V - 2) (G.targetCard - 1) : ℕ) : ℝ) =
      ((G.targetCard * (Fintype.card V - G.targetCard) * B.card : ℕ) : ℝ) := by
    exact_mod_cast (by simpa [B, hk, hn] using hchoose)
  push_cast [Nat.one_le_of_lt G.targetCard_lt_card, G.targetCard_lt_card.le] at hnat
  have hden : (0 : ℝ) < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    nlinarith [show (2 : ℝ) ≤ Fintype.card V by exact_mod_cast G.two_le_card]
  simp_rw [cutFrac_def]
  rw [← Finset.sum_div, ← Finset.mul_sum, hsum_cut]
  field_simp [G.totalDoubledWeight_pos.ne']
  rw [div_eq_iff hden.ne']
  linarith

/-- For every `AlphaMaxCutInstance`, `balanceParam ≤ alphaMaxCutOpt`. -/
theorem AlphaMaxCutInstance.balanceParam_le_alphaMaxCutOpt {V : Type*} [Fintype V] [DecidableEq V]
    (G : AlphaMaxCutInstance V) : G.balanceParam ≤ G.alphaMaxCutOpt := by
  obtain ⟨S, hS, havg⟩ := G.exists_cutFrac_ge_avg
  refine le_trans ?_ (havg.trans (G.cutFrac_le_alphaMaxCutOpt hS))
  have hV : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast G.two_le_card
  have hV0 : (0 : ℝ) < Fintype.card V := G.card_pos_real
  have hprod : G.balanceParam * (1 - G.balanceParam) =
      ((G.targetCard : ℝ) / Fintype.card V) * (1 - (G.targetCard : ℝ) / Fintype.card V) := by
    rw [AlphaMaxCutInstance.balanceParam_def]
    rcases le_total ((G.targetCard : ℝ) / Fintype.card V)
        (1 - (G.targetCard : ℝ) / Fintype.card V) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      ring
  have h2 : 2 * (((G.targetCard : ℝ) / Fintype.card V) *
      (1 - (G.targetCard : ℝ) / Fintype.card V)) ≤
      2 * (G.targetCard : ℝ) * ((Fintype.card V : ℝ) - G.targetCard) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
    rw [show 2 * (((G.targetCard : ℝ) / Fintype.card V) *
        (1 - (G.targetCard : ℝ) / Fintype.card V)) =
        2 * (G.targetCard : ℝ) * ((Fintype.card V : ℝ) - G.targetCard) /
          ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) by field_simp [hV0.ne']]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr G.targetCard_lt_card.le)))
      (mul_pos hV0 (by linarith)) (mul_le_mul_of_nonneg_left (by linarith) hV0.le)
  nlinarith [G.balanceParam_pos, G.balanceParam_le_half, hprod, h2]

/-- Exact loopless bisection lower bound: `maxBisectionOpt ≥ n / (2 n - 1)`. -/
theorem MaxBisectionInstance.avg_le_maxBisectionOpt {V : Type*} [Fintype V] [DecidableEq V]
    (G : MaxBisectionInstance V) :
    (G.targetCard : ℝ) / (2 * G.targetCard - 1) ≤ G.maxBisectionOpt := by
  obtain ⟨S, hS, havg⟩ := G.toAlphaMaxCutInstance.exists_cutFrac_ge_avg
  have hm : (G.targetCard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr G.targetCard_pos.ne'
  have hden : (2 * (G.targetCard : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ G.targetCard := Nat.one_le_cast.mpr G.targetCard_pos
    linarith
  have heq : 2 * (G.targetCard : ℝ) * ((Fintype.card V : ℝ) - G.targetCard) /
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) =
      (G.targetCard : ℝ) / (2 * G.targetCard - 1) := by
    rw [G.card_eq_two_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hm, hden]
    ring
  exact heq ▸ havg.trans (G.toAlphaMaxCutInstance.cutFrac_le_alphaMaxCutOpt hS)

/-- Every loopless Max-Bisection instance satisfies `1 / 2 < maxBisectionOpt`. -/
theorem MaxBisectionInstance.half_lt_maxBisectionOpt {V : Type*} [Fintype V] [DecidableEq V]
    (G : MaxBisectionInstance V) : (1 / 2 : ℝ) < G.maxBisectionOpt := by
  have hm : (1 : ℝ) ≤ G.targetCard := Nat.one_le_cast.mpr G.targetCard_pos
  have hstrict : (1 / 2 : ℝ) < (G.targetCard : ℝ) / (2 * G.targetCard - 1) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  exact hstrict.trans_le G.avg_le_maxBisectionOpt

end AveragingLowerBound

/-! ### Reusable Lasserre-to-Algorithm-5.3 rounding and concentration bridges -/

section LasserreAlgorithm53Bridge

/-- Jensen's inequality for `Real.sqrt` over any finite probability weighting. -/
theorem sum_mul_sqrt_le_sqrt_sum {ι : Type*} [Fintype ι] {w f : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hf0 : ∀ i, 0 ≤ f i) :
    ∑ i, w i * √(f i) ≤ √(∑ i, w i * f i) := by
  have hj := (Real.concaveOn_rpow (p := (1 : ℝ) / 2) (by norm_num) (by norm_num)).le_map_sum
    (t := Finset.univ) (w := w) (p := f) (fun i _ => hw0 i) hw1 (fun i _ => hf0 i)
  simpa only [smul_eq_mul, ← Real.sqrt_eq_rpow] using hj

/-- Subadditivity `√(a + b) ≤ √a + √b` for all reals `a, b`. -/
theorem sqrt_add_le_add_sqrt (a b : ℝ) : √(a + b) ≤ √a + √b := by
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · exact Real.sqrt_le_iff.mpr ⟨by positivity, by
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩
  · exact (Real.sqrt_le_sqrt (by linarith : a + b ≤ a)).trans (by linarith [Real.sqrt_nonneg b])
  · exact (Real.sqrt_le_sqrt (by linarith : a + b ≤ b)).trans (by linarith [Real.sqrt_nonneg a])
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]
    positivity

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Evaluation of a `2`-round Lasserre solution on `maxCutGCSP` equals the weighted sum of
pairwise cut probabilities `pairCutProb`. -/
theorem LasserreSolution.obj_maxCutGCSP {ι : Type*} [Fintype ι] [DecidableEq V] {r : ℕ}
    (sol : LasserreSolution V Bool r E) (h2 : 2 ≤ r) (ends : ι → V × V) (w : ι → ℝ) :
    sol.obj (maxCutGCSP ends w) h2 = ∑ e : ι, w e * sol.pairCutProb h2 (ends e).1 (ends e).2 := by
  rw [← sol.toBasicSdp_obj (maxCutGCSP ends w) h2 h2,
    _root_.Cslib.Algorithms.Optimization.SDP.obj_maxCutGCSP,
    Cslib.Algorithms.Lean.MaxCut.sdpValue]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hvec (i : V) : (sol.toBasicSdp (maxCutGCSP ends w) h2 h2).toBooleanSdp.vec i =
      sol.boolVec (by omega) i := by
    rw [BasicSdpSolution.toBooleanSdp_vec, LasserreSolution.toBasicSdp_vec,
      LasserreSolution.toBasicSdp_vec, ← LasserreSolution.boolVec_def]
  rw [hvec, hvec, sol.pairCutProb_eq_norm_sub_sq_div_four h2, norm_sub_sq_real,
    sol.norm_boolVec, sol.norm_boolVec]
  ring

/-- Every `2`-round Boolean Lasserre solution satisfies the Max-Bisection SDP triangle inequality
`pairCutProb u v ≤ min (p_u + p_v) (2 - p_u - p_v)`. -/
theorem LasserreSolution.pairCutProb_le_min [DecidableEq V] {r : ℕ}
    (sol : LasserreSolution V Bool r E) (h2 : 2 ≤ r) (u v : V) :
    sol.pairCutProb h2 u v ≤
      min (sol.varProb (by omega) u true + sol.varProb (by omega) v true)
        (2 - sol.varProb (by omega) u true - sol.varProb (by omega) v true) := by
  have huT := sol.sum_pairProb_right h2 u v true
  have huF := sol.sum_pairProb_right h2 u v false
  have hvT := sol.sum_pairProb_right h2 v u true
  have hvF := sol.sum_pairProb_right h2 v u false
  have hu1 := sol.sum_varProb_eq_one (by omega) u
  have hv1 := sol.sum_varProb_eq_one (by omega) v
  simp only [Fintype.sum_bool] at huT huF hvT hvF hu1 hv1
  have hsym1 := sol.pairProb_symm h2 u v false true
  have hsym2 := sol.pairProb_symm h2 u v true false
  have hnn (x y : V) (a b : Bool) : 0 ≤ sol.pairProb h2 x y a b := by
    rw [LasserreSolution.pairProb_def]
    exact ENNReal.toReal_nonneg
  rw [sol.pairCutProb_def, le_min_iff]
  exact ⟨by linarith [hnn u v true true, hnn v u true true],
    by linarith [hnn u v false false, hnn v u false false]⟩

/-- `orthComponent sol.unitVec (sol.boolVec _ i)` equals `sol.boolOrthVec _ i`. -/
@[simp, scoped grind =] theorem LasserreSolution.orthComponent_boolVec [DecidableEq V] {r : ℕ}
    (sol : LasserreSolution V Bool r E) (h1 : 1 ≤ r) (i : V) :
    orthComponent sol.unitVec (sol.boolVec h1 i) = sol.boolOrthVec h1 i := by
  rw [orthComponent_def, sol.inner_boolVec_unitVec, sol.boolOrthVec_def]

/-- Expected weighted balance under Algorithm 5.3 for a `SatisfiesCardinality` Lasserre solution
equals `2 * spec.target true - 1`. -/
theorem LasserreSolution.sum_vertexWeight_mul_inner_boolVec [Fintype V] [DecidableEq V] {r : ℕ}
    (sol : LasserreSolution V Bool r E) {spec : CardinalitySpec V Bool}
    (hcard : sol.SatisfiesCardinality spec) (h1 : 1 ≤ r) :
    ∑ i : V, spec.vertexWeight i * ⟪sol.boolVec h1 i, sol.unitVec⟫ =
      2 * spec.target true - 1 := by
  simp_rw [sol.inner_boolVec_unitVec, sol.boolBias_def, mul_sub, mul_one,
    Finset.sum_sub_distrib, show ∀ i, spec.vertexWeight i * (2 * sol.varProb h1 i true) =
      2 * (spec.vertexWeight i * sol.varProb h1 i true) from fun i => by ring, ← Finset.mul_sum,
    hcard.sum_vertexWeight_mul_varProb h1 true, spec.sum_vertexWeight]

/-- Express the Section 5.4 rebalancing distortion bound in terms of `weightedBalance`. -/
theorem AlphaMaxCutInstance.rebalance_bound_eq_weightedBalance [Fintype V] [DecidableEq V]
    (G : AlphaMaxCutInstance V) {r : ℕ} (sol : LasserreSolution V Bool r E) (h1 : 1 ≤ r)
    (hcard : sol.SatisfiesCardinality G.cardSpec) (g : E) :
    let I := sol.unitVec
    let v := sol.boolVec h1
    let S := Finset.univ.filter fun i => thresholdRound I v g i = true
    2 * |(S.card : ℝ) - G.targetCard| /
        min (G.targetCard : ℝ) ((Fintype.card V : ℝ) - G.targetCard) =
      |weightedBalance G.cardSpec.vertexWeight I v g -
        ∑ i : V, G.cardSpec.vertexWeight i * ⟪v i, I⟫| / G.balanceParam := by
  intro I v S
  have hbal : weightedBalance G.cardSpec.vertexWeight I v g =
      (2 * (S.card : ℝ) - Fintype.card V) / Fintype.card V := by
    rw [weightedBalance_def]
    simp_rw [G.cardSpec_vertexWeight, inv_mul_eq_div, ← Finset.sum_div]
    congr 1
    have hpt (i : V) : boolSign (thresholdRound I v g i) =
        (if thresholdRound I v g i = true then (2 : ℝ) else 0) - 1 := by
      cases thresholdRound I v g i <;> norm_num
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    ring
  have hμ : ∑ i : V, G.cardSpec.vertexWeight i * ⟪v i, I⟫ =
      2 * ((G.targetCard : ℝ) / Fintype.card V) - 1 := by
    simpa [I, v, G.cardSpec_target_true] using sol.sum_vertexWeight_mul_inner_boolVec hcard h1
  have hdiff : (2 * (S.card : ℝ) - Fintype.card V) / Fintype.card V -
      (2 * ((G.targetCard : ℝ) / Fintype.card V) - 1) =
      2 * ((S.card : ℝ) - G.targetCard) / Fintype.card V := by
    field_simp [G.card_pos_real.ne']
    ring
  rw [G.min_side_eq_balanceParam_mul_card, hbal, hμ, hdiff, abs_div, abs_mul, abs_two,
    abs_of_pos G.card_pos_real]
  field_simp [G.card_pos_real.ne', G.balanceParam_pos.ne']

/-- Equivalence between `spec.IsEpsBalanced η (thresholdRound I v g)` and the `weightedBalance`
deviation bound `|weightedBalance - (2 * spec.target true - 1)| ≤ 2 * η`. -/
theorem CardinalitySpec.isEpsBalanced_thresholdRound_iff [Fintype V]
    (spec : CardinalitySpec V Bool) (I : E) (v : V → E) (η : ℝ) (g : E) :
    spec.IsEpsBalanced η (thresholdRound I v g) ↔
      |weightedBalance spec.vertexWeight I v g - (2 * spec.target true - 1)| ≤ 2 * η := by
  have hwb : weightedBalance spec.vertexWeight I v g =
      2 * spec.labelWeight (thresholdRound I v g) true - 1 := by
    rw [weightedBalance_def, CardinalitySpec.labelWeight_def]
    have hpt (i : V) : spec.vertexWeight i * boolSign (thresholdRound I v g i) =
        2 * (if thresholdRound I v g i = true then spec.vertexWeight i else 0) -
          spec.vertexWeight i := by
      cases thresholdRound I v g i
      · simp
      · simp
        ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, spec.sum_vertexWeight]
  have hsum : spec.labelWeight (thresholdRound I v g) true +
      spec.labelWeight (thresholdRound I v g) false = 1 := by
    rw [CardinalitySpec.labelWeight_def, CardinalitySpec.labelWeight_def,
      ← Finset.sum_add_distrib, ← spec.sum_vertexWeight]
    exact Finset.sum_congr rfl fun i _ => by cases thresholdRound I v g i <;> simp
  have htsum : spec.target true + spec.target false = 1 := by
    simpa [Fintype.sum_bool] using spec.sum_target
  rw [CardinalitySpec.isEpsBalanced_iff, hwb,
    show 2 * spec.labelWeight (thresholdRound I v g) true - 1 - (2 * spec.target true - 1) =
      2 * (spec.labelWeight (thresholdRound I v g) true - spec.target true) by ring,
    abs_mul, abs_two]
  refine ⟨fun h => by linarith [h true], fun h b => ?_⟩
  cases b
  · rw [show spec.labelWeight (thresholdRound I v g) false - spec.target false =
        -(spec.labelWeight (thresholdRound I v g) true - spec.target true) by linarith, abs_neg]
    linarith
  · linarith

section MeasurableGaussian
variable [MeasurableSpace E] [BorelSpace E]

/-- Measurability of `g ↦ cutFrac w (Finset.univ.filter (thresholdRound I v g · = true))`. -/
theorem measurable_cutFrac_thresholdRound [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (I : E) (v : V → E) :
    Measurable fun g : E =>
      cutFrac w (Finset.univ.filter fun i => thresholdRound I v g i = true) :=
  (Measurable.of_discrete (f := fun σ : V → Bool =>
    cutFrac w (Finset.univ.filter fun i => σ i = true))).comp (measurable_thresholdRound I v)

/-- Measurability of `weightedBalance W I v`. -/
theorem measurable_weightedBalance [Fintype V] (W : V → ℝ) (I : E) (v : V → E) :
    Measurable (weightedBalance W I v) := by
  have heq : weightedBalance W I v =
      fun g => ∑ i : V, W i * boolSign (thresholdRoundVec I (v i) g) := by
    funext g
    simp [weightedBalance_def, thresholdRound_def]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ => measurable_const.mul
    ((Measurable.of_discrete (f := boolSign)).comp (measurable_thresholdRoundVec _ _))

variable [FiniteDimensional ℝ E]

/-- Single-edge `17 / 20 = 0.85` Algorithm 5.3 cut probability lower bound for any `2`-round
Boolean Lasserre solution. -/
theorem LasserreSolution.seventeen_twentieths_mul_pairCutProb_le_prob_thresholdRound
    [DecidableEq V] {r : ℕ} (sol : LasserreSolution V Bool r E) (h2 : 2 ≤ r) (u v : V) :
    (17 / 20 : ℝ) * sol.pairCutProb h2 u v ≤
      (stdGaussian E).real
        {g | thresholdRound sol.unitVec (sol.boolVec (by omega)) g u ≠
          thresholdRound sol.unitVec (sol.boolVec (by omega)) g v} := by
  set ρ := ⟪normalizedOrth sol.unitVec (sol.boolVec (by omega) u),
    normalizedOrth sol.unitVec (sol.boolVec (by omega) v)⟫
  have hsdp : sol.pairCutProb h2 u v =
      sdpCutValue (sol.varProb (by omega) u true) (sol.varProb (by omega) v true) ρ := by
    rw [sol.pairCutProb_eq_norm_sub_sq_div_four h2, norm_sub_sq_real, sol.norm_boolVec,
      sol.norm_boolVec,
      inner_eq_bias_mul_add_sqrt sol.norm_unitVec (sol.norm_boolVec _ u) (sol.norm_boolVec _ v),
      sol.inner_boolVec_unitVec, sol.inner_boolVec_unitVec, sol.boolBias_def, sol.boolBias_def,
      sdpCutValue_def]
    ring
  have hρ : |ρ| ≤ 1 := abs_inner_normalizedOrth_le_one _ _ _
  have htri : sdpCutValue (sol.varProb (by omega) u true) (sol.varProb (by omega) v true) ρ ≤
      min (sol.varProb (by omega) u true + sol.varProb (by omega) v true)
        (2 - sol.varProb (by omega) u true - sol.varProb (by omega) v true) :=
    hsdp ▸ sol.pairCutProb_le_min h2 u v
  have hratio := quadrantCutProb_ge_seventeen_twentieths_mul_sdpCutValue
    (sol.varProb_nonneg _ u true) (sol.varProb_le_one _ u true)
    (sol.varProb_nonneg _ v true) (sol.varProb_le_one _ v true) hρ htri
  rw [← hsdp] at hratio
  refine hratio.trans_eq ?_
  have hprob := prob_thresholdRoundVec_ne_eq_quadrantCutProb sol.norm_unitVec
    (sol.norm_boolVec (by omega) u) (sol.norm_boolVec (by omega) v) hρ
    (inner_orthComponent_eq_mul_inner_normalizedOrth _ _ _)
  simp only [sol.inner_boolVec_unitVec, sol.boolBias_def,
    show ∀ p : ℝ, (2 * p - 1 + 1) / 2 = p from fun p => by ring] at hprob
  simpa only [thresholdRound_def] using hprob.symm

/-- Single-edge uncut probability upper bound (`1 - P[cut] ≤ (√2 + 1) * √(1 - pairCutProb)`) via
antipodal symmetry (`thresholdRoundVec_neg_ae`) and M1B Lemma 5.4. -/
theorem LasserreSolution.one_sub_prob_thresholdRound_le_sqrt [DecidableEq V] {r : ℕ}
    (sol : LasserreSolution V Bool r E) (h2 : 2 ≤ r) (u v : V) :
    1 - (stdGaussian E).real
        {g | thresholdRound sol.unitVec (sol.boolVec (by omega)) g u ≠
          thresholdRound sol.unitVec (sol.boolVec (by omega)) g v} ≤
      (√2 + 1) * √(1 - sol.pairCutProb h2 u v) := by
  simp_rw [thresholdRound_def]
  have hms : MeasurableSet {g : E |
      thresholdRoundVec sol.unitVec (sol.boolVec (by omega) u) g ≠
        thresholdRoundVec sol.unitVec (sol.boolVec (by omega) v) g} :=
    (measurableSet_diagonal (α := Bool)).compl.preimage
      ((measurable_thresholdRoundVec _ _).prodMk (measurable_thresholdRoundVec _ _))
  have hae : {g : E | thresholdRoundVec sol.unitVec (sol.boolVec (by omega) u) g ≠
      thresholdRoundVec sol.unitVec (sol.boolVec (by omega) v) g}ᶜ =ᵐ[stdGaussian E]
      {g : E | thresholdRoundVec sol.unitVec (sol.boolVec (by omega) u) g ≠
        thresholdRoundVec sol.unitVec (-(sol.boolVec (by omega) v)) g} := by
    filter_upwards [thresholdRoundVec_neg_ae sol.norm_unitVec (sol.norm_boolVec (by omega) v)]
      with g hg
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_ne_iff, hg]
    cases thresholdRoundVec sol.unitVec (sol.boolVec (by omega) u) g <;>
      cases thresholdRoundVec sol.unitVec (sol.boolVec (by omega) v) g <;> simp
  have hneg : ‖-(sol.boolVec (by omega) v)‖ = 1 := by
    rw [norm_neg]
    exact sol.norm_boolVec (by omega) v
  rw [← probReal_compl_eq_one_sub hms, measureReal_congr hae]
  refine prob_thresholdRoundVec_ne_le_of_dist_le sol.norm_unitVec (sol.norm_boolVec (by omega) u)
    hneg ?_
  rw [sub_neg_eq_add, norm_add_sq_real, sol.norm_boolVec, sol.norm_boolVec,
    sol.pairCutProb_eq_norm_sub_sq_div_four h2, norm_sub_sq_real, sol.norm_boolVec,
    sol.norm_boolVec]
  linarith

/-- Expected cut fraction under Algorithm 5.3 equals the edge-weighted average of pairwise
Gaussian threshold-cut probabilities. -/
theorem integral_cutFrac_thresholdRound [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (hsym : ∀ u v, w u v = w v u) (I : E) (v : V → E) :
    ∫ g, cutFrac w (Finset.univ.filter fun i => thresholdRound I v g i = true) ∂stdGaussian E =
      ∑ e : V × V, (w e.1 e.2 / Cslib.WeightedCut.totalDoubledWeight w) *
        (stdGaussian E).real {g | thresholdRound I v g e.1 ≠ thresholdRound I v g e.2} := by
  have hpt (g : E) :
      cutFrac w (Finset.univ.filter fun i => thresholdRound I v g i = true) =
        ∑ e : V × V, (w e.1 e.2 / Cslib.WeightedCut.totalDoubledWeight w) *
          {g' : E | thresholdRound I v g' e.1 ≠ thresholdRound I v g' e.2}.indicator
            (1 : E → ℝ) g := by
    set S := Finset.univ.filter fun i => thresholdRound I v g i = true
    rw [Fintype.sum_prod_type]
    have hsplit : ∑ x : V, ∑ y : V, (w x y / Cslib.WeightedCut.totalDoubledWeight w) *
        {g' : E | thresholdRound I v g' x ≠ thresholdRound I v g' y}.indicator (1 : E → ℝ) g =
        ((∑ x : V, ∑ y : V, if x ∈ S ∧ y ∉ S then w x y else 0) +
          (∑ x : V, ∑ y : V, if x ∈ Sᶜ ∧ y ∉ Sᶜ then w x y else 0)) /
          Cslib.WeightedCut.totalDoubledWeight w := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [S, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_compl]
      cases thresholdRound I v g x <;> cases thresholdRound I v g y <;> simp
    rw [hsplit, ← Cslib.WeightedCut.cutWeight_eq_sum_ite, ← Cslib.WeightedCut.cutWeight_eq_sum_ite,
      Finset.compl_eq_univ_sdiff, Cslib.WeightedCut.cutWeight_univ_sdiff_of_symm hsym,
      ← two_mul, cutFrac_def]
  have hms (e : V × V) :
      MeasurableSet {g : E | thresholdRound I v g e.1 ≠ thresholdRound I v g e.2} := by
    simp_rw [thresholdRound_def]
    exact (measurableSet_diagonal (α := Bool)).compl.preimage
      ((measurable_thresholdRoundVec I (v e.1)).prodMk (measurable_thresholdRoundVec I (v e.2)))
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ
    (f := fun e g => (w e.1 e.2 / Cslib.WeightedCut.totalDoubledWeight w) *
      {g' : E | thresholdRound I v g' e.1 ≠ thresholdRound I v g' e.2}.indicator (1 : E → ℝ) g)
    fun e _ => ((integrable_const (1 : ℝ)).indicator (hms e)).const_mul _]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_const_mul, integral_indicator_one (hms e)]

/-- Distributional `17 / 20` Algorithm 5.3 cut expectation bound for any `2`-round Boolean
Lasserre solution on a symmetric nonnegative graph with positive total weight. -/
theorem LasserreSolution.seventeen_twentieths_mul_obj_le_integral_cutFrac [Fintype V]
    [DecidableEq V] {r : ℕ} (sol : LasserreSolution V Bool r E) (h2 : 2 ≤ r) {w : V → V → ℝ}
    (hnn : ∀ u v, 0 ≤ w u v) (hsym : ∀ u v, w u v = w v u)
    (htot : 0 < Cslib.WeightedCut.totalDoubledWeight w) :
    (17 / 20 : ℝ) * sol.obj (maxCutGCSP id fun e =>
        w e.1 e.2 / Cslib.WeightedCut.totalDoubledWeight w) h2 ≤
      ∫ g, cutFrac w (Finset.univ.filter fun i =>
        thresholdRound sol.unitVec (sol.boolVec (by omega)) g i = true) ∂stdGaussian E := by
  rw [integral_cutFrac_thresholdRound w hsym, sol.obj_maxCutGCSP h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  simp only [id_eq]
  rw [show (17 / 20 : ℝ) * (w e.1 e.2 / Cslib.WeightedCut.totalDoubledWeight w *
      sol.pairCutProb h2 e.1 e.2) =
      (w e.1 e.2 / Cslib.WeightedCut.totalDoubledWeight w) *
        ((17 / 20 : ℝ) * sol.pairCutProb h2 e.1 e.2) by ring]
  exact mul_le_mul_of_nonneg_left
    (sol.seventeen_twentieths_mul_pairCutProb_le_prob_thresholdRound h2 e.1 e.2)
    (div_nonneg (hnn e.1 e.2) htot.le)

/-- HGR variance bound for `weightedBalance` on an `α`-independent `2`-round Lasserre solution:
`Var[weightedBalance] ≤ 4 * √(2 * α)`. -/
theorem LasserreSolution.variance_weightedBalance_le_of_isAlphaIndependent [Fintype V]
    [DecidableEq V] {r : ℕ} (sol : LasserreSolution V Bool r E) (h2 : 2 ≤ r) {W : V → ℝ}
    (hW0 : ∀ i, 0 ≤ W i) (hW1 : ∑ i, W i = 1) {α : ℝ}
    (hind : sol.IsAlphaIndependent h2 W α) :
    Var[weightedBalance W sol.unitVec (sol.boolVec (by omega)); stdGaussian E] ≤
      4 * √(2 * α) := by
  rw [sol.isAlphaIndependent_iff] at hind
  refine (variance_weightedBalance_le_hgr hW0 sol.norm_unitVec
    (sol.norm_boolVec (by omega))).trans ?_
  have h1 : ∑ i : V, ∑ j : V, W i * W j *
      |⟪orthComponent sol.unitVec (sol.boolVec (by omega) i),
        orthComponent sol.unitVec (sol.boolVec (by omega) j)⟫| ≤
      4 * ∑ p : V × V, (W p.1 * W p.2) * √(2 * sol.pairMutualInfo h2 p.1 p.2) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [sol.orthComponent_boolVec, sol.orthComponent_boolVec]
    nlinarith [sol.abs_inner_boolOrthVec_le h2 i j, mul_nonneg (hW0 i) (hW0 j)]
  have hWprod : ∑ p : V × V, W p.1 * W p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hW1, mul_one, hW1]
  have hjensen := sum_mul_sqrt_le_sqrt_sum (w := fun p : V × V => W p.1 * W p.2)
    (f := fun p : V × V => 2 * sol.pairMutualInfo h2 p.1 p.2)
    (fun p => mul_nonneg (hW0 p.1) (hW0 p.2)) hWprod
    (fun p => mul_nonneg zero_le_two (sol.pairMutualInfo_nonneg h2 p.1 p.2))
  have hsum : ∑ p : V × V, W p.1 * W p.2 * (2 * sol.pairMutualInfo h2 p.1 p.2) ≤ 2 * α := by
    rw [Fintype.sum_prod_type]
    have heq : ∑ i : V, ∑ j : V, W i * W j * (2 * sol.pairMutualInfo h2 i j) =
        2 * sol.globalCorrelation h2 W := by
      rw [LasserreSolution.globalCorrelation_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left (hjensen.trans (Real.sqrt_le_sqrt hsum)) (by norm_num))

/-- `L¹` balance deviation bound: `E[|weightedBalance - μ|] ≤ 3 * α ^ (1 / 4)`. -/
theorem LasserreSolution.integral_abs_weightedBalance_sub_le [Fintype V] [DecidableEq V] {r : ℕ}
    (sol : LasserreSolution V Bool r E) (h2 : 2 ≤ r) {W : V → ℝ}
    (hW0 : ∀ i, 0 ≤ W i) (hW1 : ∑ i, W i = 1) {α : ℝ}
    (hind : sol.IsAlphaIndependent h2 W α) :
    ∫ g, |weightedBalance W sol.unitVec (sol.boolVec (by omega)) g -
        ∑ i, W i * ⟪sol.boolVec (by omega) i, sol.unitVec⟫| ∂stdGaussian E ≤
      3 * α ^ ((1 : ℝ) / 4) := by
  have hα : 0 ≤ α :=
    (sol.globalCorrelation_nonneg h2 hW0).trans ((sol.isAlphaIndependent_iff h2 W α).mp hind)
  set μ := ∑ i, W i * ⟪sol.boolVec (by omega) i, sol.unitVec⟫
  set Z : E → ℝ := fun g => weightedBalance W sol.unitVec (sol.boolVec (by omega)) g - μ
  have hmW := measurable_weightedBalance W sol.unitVec (sol.boolVec (by omega))
  have hmem : MemLp Z 2 (stdGaussian E) :=
    MemLp.of_bound (hmW.sub measurable_const).aestronglyMeasurable
      ((∑ i, |W i|) + |μ|) (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      rw [weightedBalance_def]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_boolSign, mul_one]))
  have hvar_le : ∫ g, Z g ^ 2 ∂stdGaussian E ≤ 9 * α ^ ((1 : ℝ) / 2) := by
    rw [show ∫ g, Z g ^ 2 ∂stdGaussian E =
        Var[weightedBalance W sol.unitVec (sol.boolVec (by omega)); stdGaussian E] by
      rw [variance_eq_integral hmW.aemeasurable, integral_weightedBalance W sol.norm_unitVec
        (sol.norm_boolVec (by omega))]]
    refine (sol.variance_weightedBalance_le_of_isAlphaIndependent h2 hW0 hW1 hind).trans ?_
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow α]
    have h4 : 4 * √2 ≤ 9 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    nlinarith [Real.rpow_nonneg hα ((1 : ℝ) / 2)]
  rcases hα.eq_or_lt with rfl | hαpos
  · rw [Real.zero_rpow (by norm_num), mul_zero] at hvar_le ⊢
    have hae : ∀ᵐ g ∂stdGaussian E, Z g = 0 :=
      ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
        hmem.integrable_sq).mp
        (le_antisymm hvar_le (integral_nonneg fun _ => sq_nonneg _))).mono fun g hg =>
          sq_eq_zero_iff.mp hg
    exact le_of_eq (integral_eq_zero_of_ae (hae.mono fun g hg => by
      simpa only [Z, abs_zero, Pi.zero_apply] using congrArg abs hg))
  · set t := 3 * α ^ ((1 : ℝ) / 4)
    have htpos : 0 < t := by positivity
    have ht2 : t ^ 2 = 9 * α ^ ((1 : ℝ) / 2) := by
      dsimp only [t]
      rw [mul_pow, ← Real.rpow_natCast (α ^ _), ← Real.rpow_mul hα]
      norm_num
    have hamgm (g : E) : |Z g| ≤ Z g ^ 2 / (2 * t) + t / 2 := by
      rw [show Z g ^ 2 / (2 * t) + t / 2 = (Z g ^ 2 + t ^ 2) / (2 * t) by field_simp [htpos.ne'],
        le_div_iff₀' (by positivity)]
      nlinarith [sq_nonneg (|Z g| - t), sq_abs (Z g)]
    have hint := integral_mono (hmem.integrable one_le_two).abs
      ((hmem.integrable_sq.div_const (2 * t)).add (integrable_const (t / 2))) hamgm
    simp only [Pi.add_apply] at hint
    rw [integral_add (hmem.integrable_sq.div_const _) (integrable_const _), integral_div,
      integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
    have hdiv : (∫ g, Z g ^ 2 ∂stdGaussian E) / (2 * t) ≤ t / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [hvar_le, ht2]
    linarith

/-- Chebyshev failure-probability bound for `η`-approximate balance under Algorithm 5.3 on an
`α`-independent `2`-round Lasserre solution: `P_g[¬ spec.IsEpsBalanced η (R g)] ≤ √(2 α) / η²`. -/
theorem LasserreSolution.prob_not_isEpsBalanced_thresholdRound_le [Fintype V] [DecidableEq V]
    {r : ℕ} (sol : LasserreSolution V Bool r E) (h2 : 2 ≤ r) {spec : CardinalitySpec V Bool}
    (hcard : sol.SatisfiesCardinality spec) {α η : ℝ} (hη : 0 < η)
    (hind : sol.IsAlphaIndependent h2 spec.vertexWeight α) :
    (stdGaussian E).real
        {g | spec.IsEpsBalanced η (thresholdRound sol.unitVec (sol.boolVec (by omega)) g)}ᶜ ≤
      √(2 * α) / η ^ 2 := by
  have hsub : {g | spec.IsEpsBalanced η (thresholdRound sol.unitVec (sol.boolVec (by omega)) g)}ᶜ ⊆
      {g | 2 * η ≤ |weightedBalance spec.vertexWeight sol.unitVec (sol.boolVec (by omega)) g -
        ∑ i, spec.vertexWeight i * ⟪sol.boolVec (by omega) i, sol.unitVec⟫|} := by
    intro g hg
    rw [Set.mem_compl_iff] at hg
    rw [sol.sum_vertexWeight_mul_inner_boolVec hcard (by omega)]
    exact le_of_lt (lt_of_not_ge fun h =>
      hg ((spec.isEpsBalanced_thresholdRound_iff _ _ _ _).mpr h))
  refine (measureReal_mono hsub).trans ((prob_abs_weightedBalance_sub_ge_le spec.vertexWeight
    sol.norm_unitVec (sol.norm_boolVec (by omega)) (by positivity : 0 < 2 * η)).trans ?_)
  have hvar := sol.variance_weightedBalance_le_of_isAlphaIndependent h2
    spec.vertexWeight_nonneg spec.sum_vertexWeight hind
  exact (div_le_div_of_nonneg_right hvar (by positivity)).trans_eq (by ring)

/-- Integrability of `cutFrac` and scaled `|weightedBalance - μ|` under `stdGaussian E`. -/
theorem AlphaMaxCutInstance.integrable_cutFrac_and_bal [Fintype V] [DecidableEq V]
    (G : AlphaMaxCutInstance V) {r : ℕ} (sol : LasserreSolution V Bool r E) (h1 : 1 ≤ r) :
    let I := sol.unitVec
    let v := sol.boolVec h1
    let μ := ∑ i : V, G.cardSpec.vertexWeight i * ⟪v i, I⟫
    Integrable (fun g => cutFrac G.weight (Finset.univ.filter fun i =>
        thresholdRound I v g i = true)) (stdGaussian E) ∧
      Integrable (fun g => |weightedBalance G.cardSpec.vertexWeight I v g - μ| /
        G.balanceParam) (stdGaussian E) := by
  intro I v μ
  refine ⟨Integrable.of_bound (measurable_cutFrac_thresholdRound G.weight I v).aestronglyMeasurable
      1 (ae_of_all _ fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (cutFrac_nonneg G.weight_nonneg _)]
        exact cutFrac_le_one G.weight_nonneg G.weight_symm _),
    (Integrable.of_bound (continuous_abs.measurable.comp
      ((measurable_weightedBalance G.cardSpec.vertexWeight I v).sub
        measurable_const)).aestronglyMeasurable (1 + |μ|) (ae_of_all _ fun g => ?_)).div_const
      G.balanceParam⟩
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_abs]
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  rw [weightedBalance_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => by
    rw [abs_mul, abs_boolSign, mul_one, abs_of_nonneg (G.cardSpec.vertexWeight_nonneg i)]).trans_eq
    G.cardSpec.sum_vertexWeight)

/-- Rebalancing extraction (maximization): exact `targetCard`-subset achieving
`E_g[cutFrac(S_g)] - 3 * α^(1/4) / G.balanceParam`. -/
theorem AlphaMaxCutInstance.exists_rebalanced_max_of_alphaIndependent [Fintype V] [DecidableEq V]
    (G : AlphaMaxCutInstance V) {r : ℕ} (sol : LasserreSolution V Bool r E) (h2 : 2 ≤ r)
    (hcard : sol.SatisfiesCardinality G.cardSpec) {α : ℝ}
    (hind : sol.IsAlphaIndependent h2 G.cardSpec.vertexWeight α) :
    ∃ S : Finset V, S.card = G.targetCard ∧
      (∫ g, cutFrac G.weight
          (Finset.univ.filter fun i =>
            thresholdRound sol.unitVec (sol.boolVec (by omega)) g i = true) ∂stdGaussian E) -
        3 * α ^ ((1 : ℝ) / 4) / G.balanceParam ≤ cutFrac G.weight S := by
  obtain ⟨hint_cut, hint_bal⟩ := G.integrable_cutFrac_and_bal sol (by omega)
  obtain ⟨g₀, hg₀⟩ := MeasureTheory.exists_integral_le (hint_cut.sub hint_bal)
  simp only [Pi.sub_apply] at hg₀
  rw [integral_sub hint_cut hint_bal, integral_div] at hg₀
  obtain ⟨S', hS'card, hS'diff⟩ := exists_exact_cardinality_rebalance G.weight_nonneg G.weight_symm
    G.totalDoubledWeight_pos G.targetCard_pos G.targetCard_lt_card
    (Finset.univ.filter fun i => thresholdRound sol.unitVec (sol.boolVec (by omega)) g₀ i = true)
  rw [G.rebalance_bound_eq_weightedBalance sol (by omega) hcard g₀] at hS'diff
  have hdev := div_le_div_of_nonneg_right
    (sol.integral_abs_weightedBalance_sub_le h2 G.cardSpec.vertexWeight_nonneg
      G.cardSpec.sum_vertexWeight hind) G.balanceParam_pos.le
  exact ⟨S', hS'card, by linarith [(abs_sub_le_iff.mp hS'diff).2]⟩

end MeasurableGaussian

/-- Transfer an `r`-round `LasserreSolution` into finite-dimensional Euclidean space preserving
`SatisfiesCardinality` and `obj`. -/
theorem LasserreSolution.exists_euclidean_preserving [Fintype V] [DecidableEq V] {D : Type*}
    [Fintype D] {r k : ℕ} (sol : LasserreSolution V D r E) (hk : k ≤ r)
    (spec : CardinalitySpec V D) (hcard : sol.SatisfiesCardinality spec)
    (I : WeightedGCSP V D k) :
    ∃ (n : ℕ) (solE : LasserreSolution V D r (EuclideanSpace ℝ (Fin n))),
      solE.SatisfiesCardinality spec ∧ solE.obj I hk = sol.obj I hk := by
  classical
  obtain ⟨n, solE, hdist⟩ := sol.exists_euclidean_same_localDist
  refine ⟨n, solE, (solE.satisfiesCardinality_iff spec).mpr fun S hS β a => ?_, ?_⟩
  · simpa only [jointAssignProb_def, LasserreSolution.assignProb_def, hdist] using
      (sol.satisfiesCardinality_iff spec).mp hcard S hS β a
  · simp only [LasserreSolution.obj_def, LasserreSolution.constraintDist_def, hdist]

/-- Finite-dimensional Euclidean transfer + RT12 Theorem 4.6 conditioning (maximization) for any
Boolean `r`-round Lasserre solution (`r ≥ 2 + ⌈2 / α²⌉ + 1`). -/
theorem LasserreSolution.exists_euclidean_conditioned_max [Fintype V] [DecidableEq V] {r : ℕ}
    (sol : LasserreSolution V Bool r E) (spec : CardinalitySpec V Bool)
    (hcard : sol.SatisfiesCardinality spec) (I : WeightedGCSP V Bool 2) (hw : I.NonnegWeights)
    (hb : I.PayoffBounded 0 1) (htw : I.totalWeight ≤ 1) {α : ℝ} (hα0 : 0 < α)
    (hr : 2 + Nat.ceil (2 / α ^ 2) + 1 ≤ r) :
    ∃ (n : ℕ) (s' : LasserreSolution V Bool 2 (EuclideanSpace ℝ (Fin n))),
      s'.SatisfiesCardinality spec ∧
      s'.IsAlphaIndependent le_rfl spec.vertexWeight α ∧
      sol.obj I (by omega) - α ≤ s'.obj I le_rfl := by
  obtain ⟨n, solE, hcardE, hobjE⟩ := sol.exists_euclidean_preserving (by omega) spec hcard I
  rcases le_or_gt α 1 with hα1 | hα1
  · have hm : Nat.ceil (2 * Real.logb 2 (Fintype.card Bool) / α ^ 2) + 1 ≤ r - 2 := by
      rw [show Real.logb 2 (Fintype.card Bool) = 1 by simp, mul_one]
      omega
    let solR : LasserreSolution V Bool (2 + (r - 2)) (EuclideanSpace ℝ (Fin n)) :=
      solE.restrict (by omega)
    obtain ⟨S₀, _, xS, hpos, hcard', hind', hobj'⟩ :=
      solR.exists_conditionSet_alphaIndependent_max_of_ceil spec le_rfl le_rfl I hw hb htw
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

/-- Bounded probabilistic-method extraction (maximization): for measurable `f : Ω → [0, 1]` and
measurable `A` with `μ.real Aᶜ < 1`, some `ω ∈ A` achieves `E[f] - μ.real Aᶜ ≤ f ω`. -/
theorem exists_mem_good_score_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∀ ω, f ω ≤ 1) {A : Set Ω} (hA : MeasurableSet A)
    (hfail : μ.real Aᶜ < 1) :
    ∃ ω ∈ A, (∫ ω', f ω' ∂μ) - μ.real Aᶜ ≤ f ω := by
  set c := (∫ ω', f ω' ∂μ) - μ.real Aᶜ
  by_contra h
  push Not at h
  have hμA_eq : μ.real Aᶜ = 1 - μ.real A := probReal_compl_eq_one_sub hA
  have hμA : 0 < μ.real A := by linarith
  have hμA_pos : 0 < μ A := pos_iff_ne_zero.mpr fun h0' => by
    simp [Measure.real, h0'] at hμA
  have hAne : A.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne] at hμA
  obtain ⟨ω₁, hω₁⟩ := hAne
  have hc0 : 0 < c := (h0 ω₁).trans_lt (h ω₁ hω₁)
  have hint : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]
      exact h1 ω)
  have hpos : 0 < ∫ ω in A, (c - f ω) ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hA fun ω hω => (sub_pos.mpr (h ω hω)).le)
      ((integrable_const c).sub hint).integrableOn]
    rwa [Set.inter_eq_right.mpr fun ω hω => (sub_pos.mpr (h ω hω)).ne']
  rw [integral_sub (integrable_const c).integrableOn hint.integrableOn,
    setIntegral_const, smul_eq_mul] at hpos
  have hcompl : ∫ ω in Aᶜ, f ω ∂μ ≤ μ.real Aᶜ := by
    have hle := setIntegral_mono (s := Aᶜ) hint.integrableOn
      (integrable_const (1 : ℝ)).integrableOn h1
    rwa [setIntegral_const, smul_eq_mul, mul_one] at hle
  have hsplit := integral_add_compl hA hint
  nlinarith [measureReal_nonneg (μ := μ) (s := Aᶜ)]

/-- Bounded probabilistic-method extraction (minimization): for measurable `f : Ω → [0, 1]` and
measurable `A` with `μ.real Aᶜ < 1`, some `ω ∈ A` achieves `f ω ≤ E[f] + μ.real Aᶜ`. -/
theorem exists_mem_good_score_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∀ ω, f ω ≤ 1) {A : Set Ω} (hA : MeasurableSet A)
    (hfail : μ.real Aᶜ < 1) :
    ∃ ω ∈ A, f ω ≤ (∫ ω', f ω' ∂μ) + μ.real Aᶜ := by
  have hint : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]
      exact h1 ω)
  obtain ⟨ω, hω, hge⟩ := exists_mem_good_score_ge (f := fun ω => 1 - f ω)
    (measurable_const.sub hf) (fun ω => sub_nonneg.mpr (h1 ω)) (fun ω => by linarith [h0 ω])
    hA hfail
  rw [integral_sub (integrable_const (1 : ℝ)) hint, integral_const, probReal_univ, smul_eq_mul,
    one_mul] at hge
  exact ⟨ω, hω, by linarith⟩

/-- Simultaneous `η`-balanced max and min cut extraction under Algorithm 5.3 on an
`α`-independent `2`-round Lasserre solution whenever `√(2 α) ≤ t * η²` and `t < 1`. -/
theorem LasserreSolution.exists_epsBalanced_thresholdRound_cutFrac [Fintype V] [DecidableEq V]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {r : ℕ}
    (s' : LasserreSolution V Bool r E) (h2 : 2 ≤ r) {w : V → V → ℝ}
    (hnn : ∀ u v, 0 ≤ w u v) (hsym : ∀ u v, w u v = w v u)
    {spec : CardinalitySpec V Bool} (hcard' : s'.SatisfiesCardinality spec)
    {α η t : ℝ} (hη : 0 < η) (ht1 : t < 1) (hsq : √(2 * α) ≤ t * η ^ 2)
    (hind' : s'.IsAlphaIndependent h2 spec.vertexWeight α) :
    let Ecut := ∫ g, cutFrac w (Finset.univ.filter fun i =>
      thresholdRound s'.unitVec (s'.boolVec (by omega)) g i = true) ∂stdGaussian E
    (∃ σ : V → Bool, spec.IsEpsBalanced η σ ∧
        Ecut - t ≤ cutFrac w (Finset.univ.filter fun i => σ i = true)) ∧
      (∃ σ : V → Bool, spec.IsEpsBalanced η σ ∧
        cutFrac w (Finset.univ.filter fun i => σ i = true) ≤ Ecut + t) := by
  let R : E → V → Bool := thresholdRound s'.unitVec (s'.boolVec (by omega))
  let A : Set E := {g | spec.IsEpsBalanced η (R g)}
  have hAms : MeasurableSet A := by
    change MeasurableSet (R ⁻¹' {σ : V → Bool | spec.IsEpsBalanced η σ})
    exact MeasurableSet.of_discrete.preimage (measurable_thresholdRound _ _)
  have hfail : (stdGaussian E).real Aᶜ ≤ t :=
    (s'.prob_not_isEpsBalanced_thresholdRound_le h2 hcard' hη hind').trans
      ((div_le_iff₀ (sq_pos_of_pos hη)).mpr hsq)
  let f : E → ℝ := fun g => cutFrac w (Finset.univ.filter fun i => R g i = true)
  have hf : Measurable f := measurable_cutFrac_thresholdRound w _ _
  have h0 : ∀ g, 0 ≤ f g := fun g => cutFrac_nonneg hnn _
  have h1 : ∀ g, f g ≤ 1 := fun g => cutFrac_le_one hnn hsym _
  obtain ⟨g₁, hg₁A, hg₁⟩ := exists_mem_good_score_ge hf h0 h1 hAms (hfail.trans_lt ht1)
  obtain ⟨g₂, hg₂A, hg₂⟩ := exists_mem_good_score_le hf h0 h1 hAms (hfail.trans_lt ht1)
  exact ⟨⟨R g₁, hg₁A, by linarith⟩, ⟨R g₂, hg₂A, by linarith⟩⟩

end LasserreAlgorithm53Bridge

/-! ### Explicit round bounds and Raghavendra--Tan Theorem 1.1 -/

section Theorem11

/-- Explicit `O(1 / (β δ)⁸)` Lasserre round threshold for exact-cardinality cut rounding. -/
noncomputable def exactCardCutRounds (β δ : ℝ) : ℕ :=
  2 + Nat.ceil (2 / (min 1 ((β * δ / 6) ^ 4)) ^ 2) + 1
@[scoped grind =] theorem exactCardCutRounds_def (β δ : ℝ) :
    exactCardCutRounds β δ = 2 + Nat.ceil (2 / (min 1 ((β * δ / 6) ^ 4)) ^ 2) + 1 := by
  rw [exactCardCutRounds]
theorem two_le_exactCardCutRounds (β δ : ℝ) : 2 ≤ exactCardCutRounds β δ := by
  rw [exactCardCutRounds_def]
  omega
scoped grind_pattern two_le_exactCardCutRounds => exactCardCutRounds β δ

/-- Explicit `O(1 / (min δ 1)⁴ η⁸)` Lasserre round threshold for approximate-balance cuts. -/
noncomputable def approxBalanceCutRounds (η δ : ℝ) : ℕ :=
  let t := min (δ / 2) (1 / 2)
  let α := min t ((t * η ^ 2) ^ 2 / 2)
  2 + Nat.ceil (2 / α ^ 2) + 1
@[scoped grind =] theorem approxBalanceCutRounds_def (η δ : ℝ) :
    approxBalanceCutRounds η δ =
      2 + Nat.ceil (2 / (min (min (δ / 2) (1 / 2))
        ((min (δ / 2) (1 / 2) * η ^ 2) ^ 2 / 2)) ^ 2) + 1 := by
  rw [approxBalanceCutRounds]
theorem two_le_approxBalanceCutRounds (η δ : ℝ) : 2 ≤ approxBalanceCutRounds η δ := by
  rw [approxBalanceCutRounds_def]
  omega
scoped grind_pattern two_le_approxBalanceCutRounds => approxBalanceCutRounds η δ

/-- Parameter bounds for `α = min 1 ((β * δ / 6) ^ 4)` used in exact-cardinality rounding. -/
theorem alpha_exactCard_bounds {β δ : ℝ} (hβ0 : 0 < β) (hδ : 0 < δ) :
    let α := min 1 ((β * δ / 6) ^ 4)
    0 < α ∧ α ≤ α ^ ((1 : ℝ) / 4) ∧ α ^ ((1 : ℝ) / 4) ≤ β * δ / 6 ∧
      √α ≤ β * δ / 6 ∧ 3 * α ^ ((1 : ℝ) / 4) / β ≤ δ / 2 := by
  intro α
  have hq : 0 < β * δ / 6 := by positivity
  have hα0 : 0 < α := lt_min zero_lt_one (pow_pos hq 4)
  have hα1 : α ≤ 1 := min_le_left _ _
  have hαle : α ≤ α ^ ((1 : ℝ) / 4) := by
    have h := Real.rpow_le_rpow_of_exponent_ge hα0 hα1 (show (1 : ℝ) / 4 ≤ 1 by norm_num)
    simpa only [Real.rpow_one] using h
  have hroot4 : α ^ ((1 : ℝ) / 4) ≤ β * δ / 6 := by
    refine (Real.rpow_le_rpow hα0.le (min_le_right _ _) (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    norm_num
  have hsqrt : √α ≤ α ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hα0 hα1 (by norm_num)
  exact ⟨hα0, hαle, hroot4, hsqrt.trans hroot4,
    (div_le_iff₀ hβ0).mpr (by nlinarith [hroot4])⟩

variable {V E : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact `α`-Max-Cut `17 / 20` additive rounding [RaghavendraTan2012, Sections 1.1 & 5.4].
Noncomputable existential rounding guarantee; polynomial-time SDP solving and algorithmic Gaussian
sampling are left open. -/
theorem AlphaMaxCutInstance.alphaMaxCut_round_seventeen_twentieths (G : AlphaMaxCutInstance V)
    {δ : ℝ} (hδ : 0 < δ) {r : ℕ} (hr : exactCardCutRounds G.balanceParam δ ≤ r)
    (sol : LasserreSolution V Bool r E) (hcard : sol.SatisfiesCardinality G.cardSpec) :
    ∃ S : Finset V, S.card = G.targetCard ∧
      (17 / 20 : ℝ) * sol.obj G.toCardinalityGCSP.gcsp
          ((two_le_exactCardCutRounds _ _).trans hr) - δ ≤
        cutFrac G.weight S := by
  obtain ⟨hα0, hαle, hroot4, _, hrebal⟩ := alpha_exactCard_bounds G.balanceParam_pos hδ
  obtain ⟨n, s', hcard', hind', hobj'⟩ := sol.exists_euclidean_conditioned_max G.cardSpec hcard
    G.toCardinalityGCSP.gcsp G.nonnegWeights_toCardinalityGCSP G.payoffBounded_toCardinalityGCSP
    G.totalWeight_toCardinalityGCSP.le hα0 (by rwa [exactCardCutRounds_def] at hr)
  obtain ⟨S, hScard, hSrebal⟩ :=
    G.exists_rebalanced_max_of_alphaIndependent s' le_rfl hcard' hind'
  have hcut := s'.seventeen_twentieths_mul_obj_le_integral_cutFrac le_rfl G.weight_nonneg
    G.weight_symm G.totalDoubledWeight_pos
  simp_rw [← G.normEdgeWeight_def] at hcut
  rw [← toCardinalityGCSP_gcsp] at hcut
  exact ⟨S, hScard, by
    nlinarith [hSrebal, hcut, hobj', hrebal, hαle, hroot4, G.balanceParam_le_half, hδ]⟩

/-- Exact `α`-Max-Cut `17 / 20 - δ` ratio [RaghavendraTan2012, Sections 1.1 & 5.4].
Noncomputable existential/integrality-gap rounding guarantee; polynomial-time SDP solving and
algorithmic Gaussian sampling are left open. -/
theorem AlphaMaxCutInstance.alphaMaxCut_lasserreOpt_ratio (G : AlphaMaxCutInstance V) {δ : ℝ}
    (hδ : 0 < δ) {r : ℕ} (hr : exactCardCutRounds G.balanceParam (G.balanceParam * δ / 2) ≤ r) :
    ∃ S : Finset V, S.card = G.targetCard ∧
      (17 / 20 - δ) * G.toCardinalityGCSP.lasserreOpt r
          ((two_le_exactCardCutRounds _ _).trans hr) ≤ cutFrac G.weight S ∧
      (17 / 20 - δ) * G.alphaMaxCutOpt ≤ cutFrac G.weight S := by
  have h2 : 2 ≤ r := (two_le_exactCardCutRounds _ _).trans hr
  have hopt_ge : G.balanceParam ≤ G.toCardinalityGCSP.lasserreOpt r h2 :=
    G.balanceParam_le_alphaMaxCutOpt.trans (G.alphaMaxCutOpt_le_lasserreOpt r h2)
  have hη : 0 < G.balanceParam * δ / 2 := div_pos (mul_pos G.balanceParam_pos hδ) zero_lt_two
  obtain ⟨_, sol, hcard, hv⟩ := G.exists_lasserreSolution_near_opt h2 hη
  obtain ⟨S, hScard, hS⟩ := G.alphaMaxCut_round_seventeen_twentieths hη hr sol hcard
  have h1 : (17 / 20 - δ) * G.toCardinalityGCSP.lasserreOpt r h2 ≤ cutFrac G.weight S := by
    have hδb : G.balanceParam * δ ≤ δ * G.toCardinalityGCSP.lasserreOpt r h2 := by
      nlinarith [hopt_ge, hδ]
    linarith [hS, hv]
  have h2' : (17 / 20 - δ) * G.alphaMaxCutOpt ≤ cutFrac G.weight S := by
    rcases le_or_gt 0 (17 / 20 - δ) with hnn | hneg
    · exact (mul_le_mul_of_nonneg_left (G.alphaMaxCutOpt_le_lasserreOpt r h2) hnn).trans h1
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg.le
        (G.balanceParam_pos.le.trans G.balanceParam_le_alphaMaxCutOpt)).trans
        (cutFrac_nonneg G.weight_nonneg S)
  exact ⟨S, hScard, h1, h2'⟩

/-- Distributional Algorithm 5.3 uncut-fraction bound via antipodal symmetry and Jensen for `√·`:
`1 - E_g[cutFrac(S_g)] ≤ (√2 + 1) * √(1 - s'.obj)`. -/
theorem AlphaMaxCutInstance.one_sub_integral_cutFrac_le_sqrt [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (G : AlphaMaxCutInstance V) {r : ℕ}
    (s' : LasserreSolution V Bool r E) (h2 : 2 ≤ r) :
    1 - ∫ g, cutFrac G.weight (Finset.univ.filter fun i =>
        thresholdRound s'.unitVec (s'.boolVec (by omega)) g i = true) ∂stdGaussian E ≤
      (√2 + 1) * √(1 - s'.obj G.toCardinalityGCSP.gcsp h2) := by
  rw [integral_cutFrac_thresholdRound G.weight G.weight_symm]
  conv_lhs => rw [← G.sum_normEdgeWeight]
  rw [← Finset.sum_sub_distrib]
  have hstep : ∑ e : V × V, (G.normEdgeWeight e - G.normEdgeWeight e *
      (stdGaussian E).real {g | thresholdRound s'.unitVec (s'.boolVec (by omega)) g e.1 ≠
        thresholdRound s'.unitVec (s'.boolVec (by omega)) g e.2}) ≤
      (√2 + 1) * ∑ e : V × V, G.normEdgeWeight e * √(1 - s'.pairCutProb h2 e.1 e.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← mul_one_sub, show (√2 + 1) * (G.normEdgeWeight e * √(1 - s'.pairCutProb h2 e.1 e.2))
        = G.normEdgeWeight e * ((√2 + 1) * √(1 - s'.pairCutProb h2 e.1 e.2)) by ring]
    exact mul_le_mul_of_nonneg_left
      (s'.one_sub_prob_thresholdRound_le_sqrt h2 e.1 e.2) (G.normEdgeWeight_nonneg e)
  have hjensen := sum_mul_sqrt_le_sqrt_sum G.normEdgeWeight_nonneg G.sum_normEdgeWeight
    (f := fun e : V × V => 1 - s'.pairCutProb h2 e.1 e.2) (fun e => by
      have hsum := s'.sum_pairProb_right h2 e.1 e.2 true
      have hsum' := s'.sum_pairProb_right h2 e.1 e.2 false
      have h1 := s'.sum_varProb_eq_one (by omega) e.1
      simp only [Fintype.sum_bool] at hsum hsum' h1
      have hnn (a b : Bool) : 0 ≤ s'.pairProb h2 e.1 e.2 a b := by
        rw [LasserreSolution.pairProb_def]
        exact ENNReal.toReal_nonneg
      rw [LasserreSolution.pairCutProb_def]
      linarith [hnn true true, hnn false false])
  have hsum_eq : ∑ e : V × V, G.normEdgeWeight e * (1 - s'.pairCutProb h2 e.1 e.2) =
      1 - s'.obj G.toCardinalityGCSP.gcsp h2 := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, G.sum_normEdgeWeight,
      AlphaMaxCutInstance.toCardinalityGCSP_gcsp, s'.obj_maxCutGCSP h2, id_eq]
  rw [hsum_eq] at hjensen
  simp_rw [← G.normEdgeWeight_def]
  exact hstep.trans (mul_le_mul_of_nonneg_left hjensen (by positivity))

/-- Near-bipartite `α`-Max-Cut (`1 - (√2 + 1) √ε - δ`, [RaghavendraTan2012, Thm. 1.1 Pt. 2]).
Noncomputable existential rounding guarantee; polynomial-time SDP solving and algorithmic Gaussian
sampling are left open. -/
theorem AlphaMaxCutInstance.alphaMaxCut_near_bipartite_of_sol (G : AlphaMaxCutInstance V)
    {ε δ : ℝ} (hδ : 0 < δ) {r : ℕ} (hr : exactCardCutRounds G.balanceParam δ ≤ r)
    (sol : LasserreSolution V Bool r E) (hcard : sol.SatisfiesCardinality G.cardSpec)
    (hval : 1 - ε ≤ sol.obj G.toCardinalityGCSP.gcsp ((two_le_exactCardCutRounds _ _).trans hr)) :
    ∃ S : Finset V, S.card = G.targetCard ∧ 1 - (√2 + 1) * √ε - δ ≤ cutFrac G.weight S := by
  obtain ⟨hα0, _, _, hsqrt, hrebal⟩ := alpha_exactCard_bounds G.balanceParam_pos hδ
  obtain ⟨n, s', hcard', hind', hobj'⟩ := sol.exists_euclidean_conditioned_max G.cardSpec hcard
    G.toCardinalityGCSP.gcsp G.nonnegWeights_toCardinalityGCSP G.payoffBounded_toCardinalityGCSP
    G.totalWeight_toCardinalityGCSP.le hα0 (by rwa [exactCardCutRounds_def] at hr)
  obtain ⟨S, hScard, hSrebal⟩ :=
    G.exists_rebalanced_max_of_alphaIndependent s' le_rfl hcard' hind'
  have huncut := G.one_sub_integral_cutFrac_le_sqrt s' le_rfl
  have hsq_sub : √(1 - s'.obj G.toCardinalityGCSP.gcsp le_rfl) ≤
      √ε + √(min 1 ((G.balanceParam * δ / 6) ^ 4)) :=
    (Real.sqrt_le_sqrt (by linarith [hval, hobj'])).trans (sqrt_add_le_add_sqrt ε _)
  have hC : √2 + 1 ≤ 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  exact ⟨S, hScard, by
    nlinarith [hSrebal, huncut, hsq_sub, hrebal, hsqrt, hC, G.balanceParam_le_half,
      Real.sqrt_nonneg 2, Real.sqrt_nonneg (min 1 ((G.balanceParam * δ / 6) ^ 4))]⟩

/-- **RT12 Theorem 1.1, Part 1** (supplied `r`-round `sol`, [RaghavendraTan2012, pp. 3, 14]).
Noncomputable existential rounding guarantee; polynomial-time SDP solving and algorithmic Gaussian
sampling are left open. -/
theorem MaxBisectionInstance.maxBisection_round_seventeen_twentieths (G : MaxBisectionInstance V)
    {δ : ℝ} (hδ : 0 < δ) {r : ℕ} (hr : exactCardCutRounds (1 / 2) δ ≤ r)
    (sol : LasserreSolution V Bool r E)
    (hcard : letI : Nonempty V := G.toAlphaMaxCutInstance.nonempty;
      sol.SatisfiesCardinality CardinalitySpec.bisection) :
    ∃ S : Finset V, S.card = G.targetCard ∧
      (17 / 20 : ℝ) * sol.obj G.toCardinalityGCSP.gcsp
          ((two_le_exactCardCutRounds _ _).trans hr) - δ ≤
        cutFrac G.weight S :=
  G.toAlphaMaxCutInstance.alphaMaxCut_round_seventeen_twentieths hδ
    (by simpa only [G.balanceParam_eq_half] using hr) sol
    (by simpa only [G.cardSpec_eq_bisection] using hcard)

/-- **RT12 Theorem 1.1, Part 1** (`0.85 - δ` ratio, [RaghavendraTan2012, pp. 3, 14]).
Noncomputable existential/integrality-gap rounding guarantee; polynomial-time SDP solving and
algorithmic Gaussian sampling are left open. -/
theorem MaxBisectionInstance.maxBisection_lasserreOpt_ratio (G : MaxBisectionInstance V) {δ : ℝ}
    (hδ : 0 < δ) {r : ℕ} (hr : exactCardCutRounds (1 / 2) (δ / 4) ≤ r) :
    ∃ S : Finset V, S.card = G.targetCard ∧
      (17 / 20 - δ) * G.toCardinalityGCSP.lasserreOpt r
          ((two_le_exactCardCutRounds _ _).trans hr) ≤ cutFrac G.weight S ∧
      (17 / 20 - δ) * G.maxBisectionOpt ≤ cutFrac G.weight S := by
  have hr' : exactCardCutRounds G.toAlphaMaxCutInstance.balanceParam
      (G.toAlphaMaxCutInstance.balanceParam * δ / 2) ≤ r := by
    rw [G.balanceParam_eq_half]
    simpa only [show (1 / 2 : ℝ) * δ / 2 = δ / 4 by ring] using hr
  exact G.toAlphaMaxCutInstance.alphaMaxCut_lasserreOpt_ratio hδ hr'

/-- **RT12 Theorem 1.1, Part 2** (supplied `r`-round `sol`, [RaghavendraTan2012, pp. 3, 14]).
Noncomputable existential rounding guarantee; polynomial-time SDP solving and algorithmic Gaussian
sampling are left open. -/
theorem MaxBisectionInstance.maxBisection_near_bipartite_of_sol (G : MaxBisectionInstance V)
    {ε δ : ℝ} (hδ : 0 < δ) {r : ℕ} (hr : exactCardCutRounds (1 / 2) δ ≤ r)
    (sol : LasserreSolution V Bool r E)
    (hcard : letI : Nonempty V := G.toAlphaMaxCutInstance.nonempty;
      sol.SatisfiesCardinality CardinalitySpec.bisection)
    (hval : 1 - ε ≤ sol.obj G.toCardinalityGCSP.gcsp ((two_le_exactCardCutRounds _ _).trans hr)) :
    ∃ S : Finset V, S.card = G.targetCard ∧ 1 - (√2 + 1) * √ε - δ ≤ cutFrac G.weight S :=
  G.toAlphaMaxCutInstance.alphaMaxCut_near_bipartite_of_sol hδ
    (by simpa only [G.balanceParam_eq_half] using hr) sol
    (by simpa only [G.cardSpec_eq_bisection] using hcard) hval

/-- **RT12 Theorem 1.1, Part 2** (`lasserreOpt` form, [RaghavendraTan2012, pp. 3, 14]).
Noncomputable existential/integrality-gap rounding guarantee; polynomial-time SDP solving and
algorithmic Gaussian sampling are left open. -/
theorem MaxBisectionInstance.maxBisection_near_bipartite_of_lasserreOpt (G : MaxBisectionInstance V)
    {ε δ : ℝ} (hδ : 0 < δ) {r : ℕ} (hr : exactCardCutRounds (1 / 2) (δ / 2) ≤ r)
    (hval : 1 - ε ≤ G.toCardinalityGCSP.lasserreOpt r
      ((two_le_exactCardCutRounds _ _).trans hr)) :
    ∃ S : Finset V, S.card = G.targetCard ∧ 1 - (√2 + 1) * √ε - δ ≤ cutFrac G.weight S := by
  have h2 : 2 ≤ r := (two_le_exactCardCutRounds _ _).trans hr
  set η := (δ / 6) ^ 2
  obtain ⟨_, sol, hcard, hv⟩ := G.exists_lasserreSolution_near_opt h2 (by positivity : 0 < η)
  have hcard' : letI : Nonempty V := G.toAlphaMaxCutInstance.nonempty;
      sol.SatisfiesCardinality CardinalitySpec.bisection := by
    simpa only [G.cardSpec_eq_bisection] using hcard
  obtain ⟨S, hScard, hS⟩ := G.maxBisection_near_bipartite_of_sol (ε := ε + η) (δ := δ / 2)
    (by positivity) hr sol hcard' (by linarith)
  have hsq : √(ε + η) ≤ √ε + δ / 6 :=
    (sqrt_add_le_add_sqrt ε η).trans (by rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ δ / 6)])
  have hC : √2 + 1 ≤ 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  exact ⟨S, hScard, by nlinarith [hS, hsq, hC, Real.sqrt_nonneg 2]⟩

/-- Weighted-vertex approximate-balance Max-Cut [RaghavendraTan2012, Section 1.1, pp. 3--4].
Noncomputable existential rounding guarantee for `η`-approximate weighted-vertex balance;
polynomial-time SDP solving and algorithmic Gaussian sampling are left open. -/
theorem weightedBalance_maxCut_round_seventeen_twentieths {w : V → V → ℝ}
    (hnn : ∀ u v, 0 ≤ w u v) (hsym : ∀ u v, w u v = w v u)
    (htot : 0 < Cslib.WeightedCut.totalDoubledWeight w)
    (spec : CardinalitySpec V Bool) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) {r : ℕ}
    (hr : approxBalanceCutRounds η δ ≤ r) (sol : LasserreSolution V Bool r E)
    (hcard : sol.SatisfiesCardinality spec) :
    let nw : V × V → ℝ := fun e => w e.1 e.2 / Cslib.WeightedCut.totalDoubledWeight w
    ∃ σ : V → Bool, spec.IsEpsBalanced η σ ∧
      (17 / 20 : ℝ) * sol.obj (maxCutGCSP id nw) ((two_le_approxBalanceCutRounds _ _).trans hr) -
        δ ≤ cutFrac w (Finset.univ.filter fun i => σ i = true) := by
  intro nw
  have hnw0 : ∀ e, 0 ≤ nw e := fun e => div_nonneg (hnn e.1 e.2) htot.le
  have hnw1 : ∑ e : V × V, nw e = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [nw, ← Finset.sum_div]
    exact div_self htot.ne'
  set t := min (δ / 2) (1 / 2)
  set α := min t ((t * η ^ 2) ^ 2 / 2)
  have ht0 : 0 < t := lt_min (by positivity) (by norm_num)
  have hα0 : 0 < α := lt_min ht0 (by positivity)
  have hr' : 2 + Nat.ceil (2 / α ^ 2) + 1 ≤ r := by rwa [approxBalanceCutRounds_def] at hr
  obtain ⟨n, s', hcard', hind', hobj'⟩ := sol.exists_euclidean_conditioned_max spec hcard
    (maxCutGCSP id nw) ((nonnegWeights_maxCutGCSP id nw).mpr hnw0)
    (payoffBounded_maxCutGCSP id nw) (by rw [totalWeight_maxCutGCSP, hnw1]) hα0 hr'
  have hsq : √(2 * α) ≤ t * η ^ 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [min_le_right t ((t * η ^ 2) ^ 2 / 2)]⟩
  obtain ⟨⟨σ, hσA, hσ⟩, _⟩ := s'.exists_epsBalanced_thresholdRound_cutFrac le_rfl hnn hsym hcard'
    hη (by linarith [min_le_right (δ / 2) (1 / 2)]) hsq hind'
  have hcut := s'.seventeen_twentieths_mul_obj_le_integral_cutFrac le_rfl hnn hsym htot
  exact ⟨σ, hσA, by
    linarith [hσ, hcut, hobj', min_le_left t ((t * η ^ 2) ^ 2 / 2), min_le_left (δ / 2) (1 / 2)]⟩

end Theorem11

/-! ### Non-vacuous concrete witness (`K₂` Max-Bisection instance) -/

private example : ∃ G : MaxBisectionInstance (Fin 2),
    (1 / 2 : ℝ) < G.maxBisectionOpt ∧
    ∃ S : Finset (Fin 2), S.card = 1 ∧
      (17 / 20 - 1 / 10 : ℝ) * G.maxBisectionOpt ≤ cutFrac G.weight S := by
  let k2MaxBisection : MaxBisectionInstance (Fin 2) :=
    { weight u v := if u ≠ v then 1 else 0
      targetCard := 1
      weight_nonneg u v := by split_ifs <;> norm_num
      weight_symm u v := by simp [ne_comm]
      weight_diag u := by simp
      totalDoubledWeight_pos := by
        simp only [Cslib.WeightedCut.totalDoubledWeight, Cslib.WeightedCut.rowDeg, Fin.sum_univ_two]
        norm_num
      targetCard_pos := by norm_num
      targetCard_lt_card := by decide
      card_eq_two_mul := by decide }
  refine ⟨k2MaxBisection, k2MaxBisection.half_lt_maxBisectionOpt, ?_⟩
  obtain ⟨S, hcard, _, hopt⟩ :=
    k2MaxBisection.maxBisection_lasserreOpt_ratio (δ := 1 / 10) (by norm_num) le_rfl
  exact ⟨S, hcard, hopt⟩

end Cslib.Algorithms.Optimization.SDP.Cardinality
