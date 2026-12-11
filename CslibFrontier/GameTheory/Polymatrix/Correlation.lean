/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Polymatrix.Basic
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Geometry.Convex.ConvexSpace.Module
import Mathlib.Tactic.Linarith

/-!
# Correlation transfers and local equilibrium certificates

Replacing a joint distribution by the independent product of its player marginals preserves
every fixed-deviation expectation in a polymatrix game. The change in a player's current cost
is a sum of signed edge transfers. Approximate coarse obedience therefore gives a budget for
each player's incentive to deviate after removing correlation.

This module develops a local refinement of the classical zero-sum polymatrix equilibrium
collapse argument. Internal transfers cancel on a player set when opposite edge costs sum to
zero. Only transfers across its boundary remain. All statements use cost minimization;
positive `correlationTransfer` means that removing correlation raises the first player's cost.
The marginal distributions use `Convexity.StdSimplex.map` directly.

The fixed-deviation argument is the one used in [CaiCandoganDaskalakisPapadimitriou2016],
Theorem 2. [MacQueenWright2023], Proposition 4.3, gives the global `n * ε` approximate-collapse
bound. The cut-localized certificates and their explicit sharpness family are developed here
as a refinement of that argument. They make no claim about equilibria of arbitrary multiplayer
zero-sum games or about a machine running time.

## Main definitions

* `PolymatrixGame.correlationTransfer`: signed change in one directed edge's expected cost,
  with diagonal entries set to zero because self-interactions are ignored by `toCostGame`.

## Main results

* `PolymatrixGame.deviationCost_marginals`: fixed deviations have identical expected costs.
* `PolymatrixGame.sum_correlationTransfer`: the exact per-player cost-change identity.
* `PolymatrixGame.weighted_deviationGain_le`: nonnegative weighted regret budgets.
* `PolymatrixGame.sum_deviationGain_le_cut`: the whole sum of positive unilateral gains
  inside a player set obeys one cut budget.
* `PolymatrixGame.deviationGain_le_cut`: errors inside a player set plus transfer capacities
  on its outgoing boundary bound every gain of a player in the set.

## References

* [Y. Cai, O. Candogan, C. Daskalakis, C. Papadimitriou,
  *Zero-Sum Polymatrix Games: A Generalization of Minmax*][CaiCandoganDaskalakisPapadimitriou2016]
* [R. MacQueen, J. R. Wright, *Guarantees for Self-Play in Multiplayer Games via Polymatrix
  Decomposability*][MacQueenWright2023]
-/

public section

namespace Cslib.GameTheory.PolymatrixGame

open Finset Function

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (S i)]

/-- Fixing one player's action in a polymatrix game removes every dependence on correlations:
the expected deviation cost equals that against the independent product of the marginals. -/
theorem deviationCost_marginals (P : PolymatrixGame ι S)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) (i : ι) (a : S i) :
    P.toCostGame.deviationCost (fun j => (σ.map (fun s => s j)).weights) i a =
      σ.weights.sum (fun s w => w * P.toCostGame.cost i (update s i a)) := by
  have hp : ∀ j, ∑ b, (σ.map (fun s => s j)).weights b = 1 := by
    intro j
    exact Convexity.StdSimplex.total_of_fintype _
  rw [P.deviationCost_toCostGame hp i a]
  simp only [toCostGame_cost, update_self, mul_sum, Finsupp.sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  simp only [update_of_ne (ne_of_mem_erase hj)]
  calc
    _ = (σ.map (fun s => s j)).weights.sum (fun b w => w * P.edgeCost i j a b) :=
      (Finsupp.sum_fintype _ _ (fun _ => zero_mul _)).symm
    _ = _ := by
      simpa only [Convexity.iConvexComb_eq_sum, smul_eq_mul, Finsupp.sum] using
        Convexity.iConvexComb_map σ (fun s => s j) (P.edgeCost i j a)

/-- Signed increase of the expected directed edge cost when the joint distribution is replaced
by independent marginals. The diagonal is zero, independently of the ignored diagonal matrix. -/
noncomputable def correlationTransfer (P : PolymatrixGame ι S)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) (i j : ι) : ℝ :=
  if i = j then 0 else
    (∑ a, ∑ b, (σ.map (fun s => s i)).weights a *
      ((σ.map (fun s => s j)).weights b * P.edgeCost i j a b)) -
      σ.weights.sum (fun s w => w * P.edgeCost i j (s i) (s j))

omit [Fintype ι] in
/-- Unfolding equation for the directed transfer, whose body is not exposed. -/
theorem correlationTransfer_def (P : PolymatrixGame ι S)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) (i j : ι) :
    P.correlationTransfer σ i j = if i = j then 0 else
      (∑ a, ∑ b, (σ.map (fun s => s i)).weights a *
        ((σ.map (fun s => s j)).weights b * P.edgeCost i j a b)) -
        σ.weights.sum (fun s w => w * P.edgeCost i j (s i) (s j)) := by
  rw [correlationTransfer]

omit [Fintype ι] in
@[simp]
theorem correlationTransfer_self (P : PolymatrixGame ι S)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) (i : ι) :
    P.correlationTransfer σ i i = 0 := by
  simp [correlationTransfer]

/-- The increase in a player's expected cost after decorrelation is the sum of its directed
edge transfers. This identity does not require any equilibrium or zero-sum hypothesis. -/
theorem sum_correlationTransfer (P : PolymatrixGame ι S)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) (i : ι) :
    ∑ j, P.correlationTransfer σ i j =
      P.toCostGame.expectedCost (fun j => (σ.map (fun s => s j)).weights) i -
        σ.weights.sum (fun s w => w * P.toCostGame.cost i s) := by
  have hp : ∀ j, ∑ b, (σ.map (fun s => s j)).weights b = 1 := by
    intro j
    exact Convexity.StdSimplex.total_of_fintype _
  rw [← sum_erase_add _ _ (mem_univ i), correlationTransfer_self, add_zero,
    P.expectedCost_toCostGame hp i]
  have hedge : ∑ j ∈ univ.erase i, P.correlationTransfer σ i j =
      ∑ j ∈ univ.erase i,
        ((∑ a, ∑ b, (σ.map (fun s => s i)).weights a *
          ((σ.map (fun s => s j)).weights b * P.edgeCost i j a b)) -
          σ.weights.sum (fun s w => w * P.edgeCost i j (s i) (s j))) := by
    refine sum_congr rfl fun j hj => ?_
    rw [correlationTransfer_def, ite_eq_right (ne_comm.mp (ne_of_mem_erase hj))]
  rw [hedge, sum_sub_distrib]
  congr 1
  simp only [toCostGame_cost, mul_sum, Finsupp.sum]
  exact sum_comm

private theorem deviation_budget (P : PolymatrixGame ι S)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) (ε : ι → ℝ)
    (hregret : ∀ i a, σ.weights.sum (fun s w => w * P.toCostGame.cost i s) ≤
      σ.weights.sum (fun s w => w * P.toCostGame.cost i (update s i a)) + ε i) :
    ∀ i, (0 ≤ ε i + ∑ j, P.correlationTransfer σ i j) ∧
      ∀ a, P.toCostGame.expectedCost (fun j => (σ.map (fun s => s j)).weights) i -
        P.toCostGame.deviationCost (fun j => (σ.map (fun s => s j)).weights) i a ≤
          ε i + ∑ j, P.correlationTransfer σ i j := by
  intro i
  let p : ∀ j, S j → ℝ := fun j => (σ.map (fun s => s j)).weights
  have hdev (a : S i) : σ.weights.sum (fun s w => w * P.toCostGame.cost i s) ≤
      P.toCostGame.deviationCost p i a + ε i := by
    simpa only [p, P.deviationCost_marginals] using hregret i a
  have havg := sum_le_sum (s := (univ : Finset (S i))) fun a _ =>
    mul_le_mul_of_nonneg_left (hdev a) ((isMixedStrategy_weights (σ.map (fun s => s i))).nonneg a)
  simp only [mul_add, sum_add_distrib, ← sum_mul,
    (isMixedStrategy_weights (σ.map (fun s => s i))).sum_eq_one, one_mul] at havg
  have hpi : ∑ a, p i a = 1 := by
    exact Convexity.StdSimplex.total_of_fintype _
  have hmean := P.toCostGame.sum_mul_deviationCost_eq_expectedCost p (i := i) hpi
  have htransfer := P.sum_correlationTransfer σ i
  change (0 ≤ ε i + ∑ j, P.correlationTransfer σ i j) ∧
    ∀ a, P.toCostGame.expectedCost p i - P.toCostGame.deviationCost p i a ≤
      ε i + ∑ j, P.correlationTransfer σ i j
  change ∑ j, P.correlationTransfer σ i j = P.toCostGame.expectedCost p i - _ at htransfer
  constructor
  · linarith
  · intro a
    linarith [hdev a]

/-- A weighted certificate for one player's deviation gain after removing correlation. Zero
weights are permitted; the conclusion is division-free. Approximate coarse obedience is the
explicit family of inequalities `hregret`, with a separate additive error for each player. -/
theorem weighted_deviationGain_le (P : PolymatrixGame ι S)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) (ε w : ι → ℝ)
    (hregret : ∀ i a, σ.weights.sum (fun s q => q * P.toCostGame.cost i s) ≤
      σ.weights.sum (fun s q => q * P.toCostGame.cost i (update s i a)) + ε i)
    (hw : ∀ i, 0 ≤ w i) (i : ι) (a : S i) :
    w i * (P.toCostGame.expectedCost (fun j => (σ.map (fun s => s j)).weights) i -
      P.toCostGame.deviationCost (fun j => (σ.map (fun s => s j)).weights) i a) ≤
        ∑ j, w j * (ε j + ∑ k, P.correlationTransfer σ j k) := by
  have hbudget := P.deviation_budget σ ε hregret
  exact (mul_le_mul_of_nonneg_left ((hbudget i).2 a) (hw i)).trans
    (single_le_sum (fun j _ => mul_nonneg (hw j) (hbudget j).1) (mem_univ i))

omit [Fintype ι] in
/-- In an edgewise zero-sum game, correlation transfers are antisymmetric. The zero-sum
hypothesis concerns distinct players only; diagonal cost matrices remain arbitrary. -/
theorem correlationTransfer_antisymm (P : PolymatrixGame ι S)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i))
    (hzero : ∀ i j, i ≠ j → ∀ a b, P.edgeCost i j a b = -P.edgeCost j i b a)
    (i j : ι) : P.correlationTransfer σ i j = -P.correlationTransfer σ j i := by
  by_cases hij : i = j
  · subst j
    simp
  sum_ring [correlationTransfer_def, ite_eq_right hij, ite_eq_right (ne_comm.mp hij),
    hzero j i (ne_comm.mp hij), Finsupp.sum, neg_sub]

private theorem sum_correlationTransfer_cut (P : PolymatrixGame ι S)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i))
    (hzero : ∀ i j, i ≠ j → ∀ a b, P.edgeCost i j a b = -P.edgeCost j i b a)
    (T : Finset ι) :
    (∑ i ∈ T, ∑ j, P.correlationTransfer σ i j) =
      ∑ i ∈ T, ∑ j ∈ univ \ T, P.correlationTransfer σ i j := by
  have hinternal : (∑ i ∈ T, ∑ j ∈ T, P.correlationTransfer σ i j) = 0 := by
    have hneg : (∑ i ∈ T, ∑ j ∈ T, P.correlationTransfer σ i j) =
        -(∑ i ∈ T, ∑ j ∈ T, P.correlationTransfer σ i j) := by
      calc _ = ∑ i ∈ T, ∑ j ∈ T, -P.correlationTransfer σ j i :=
            sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
              P.correlationTransfer_antisymm σ hzero i j
        _ = _ := by sum_ring
    linarith
  calc
    _ = ∑ i ∈ T, ((∑ j ∈ univ \ T, P.correlationTransfer σ i j) +
        ∑ j ∈ T, P.correlationTransfer σ i j) :=
      sum_congr rfl fun i _ =>
        (sum_sdiff (subset_univ T) (f := P.correlationTransfer σ i)).symm
    _ = (∑ i ∈ T, ∑ j ∈ univ \ T, P.correlationTransfer σ i j) +
        ∑ i ∈ T, ∑ j ∈ T, P.correlationTransfer σ i j := sum_add_distrib
    _ = _ := by rw [hinternal, add_zero]

/-- The cut budget controls the sum of positive unilateral gains throughout `T`. The actions
in `a` may simultaneously select best responses against the independent marginals. Each gain
is evaluated as a separate deviation, with all other players using the marginal profile. -/
theorem sum_deviationGain_le_cut (P : PolymatrixGame ι S)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) (ε : ι → ℝ) (c : ι → ι → ℝ)
    (hregret : ∀ i a, σ.weights.sum (fun s q => q * P.toCostGame.cost i s) ≤
      σ.weights.sum (fun s q => q * P.toCostGame.cost i (update s i a)) + ε i)
    (hzero : ∀ i j, i ≠ j → ∀ a b, P.edgeCost i j a b = -P.edgeCost j i b a)
    (hcap : ∀ i j, i ≠ j → P.correlationTransfer σ i j ≤ c i j)
    (T : Finset ι) (a : ∀ i, S i) :
    let p : ∀ j, S j → ℝ := fun j => (σ.map (fun s => s j)).weights
    (∑ i ∈ T, max 0 (P.toCostGame.expectedCost p i - P.toCostGame.deviationCost p i (a i))) ≤
      (∑ j ∈ T, ε j) + ∑ j ∈ T, ∑ k ∈ univ \ T, c j k := by
  intro p
  have hbudget := P.deviation_budget σ ε hregret
  calc
    _ ≤ ∑ j ∈ T, (ε j + ∑ k, P.correlationTransfer σ j k) :=
      sum_le_sum fun j _ => max_le (hbudget j).1 ((hbudget j).2 (a j))
    _ = (∑ j ∈ T, ε j) + ∑ j ∈ T, ∑ k ∈ univ \ T,
        P.correlationTransfer σ j k := by
      rw [sum_add_distrib, P.sum_correlationTransfer_cut σ hzero T]
    _ ≤ _ := add_le_add_right (sum_le_sum fun j hj => sum_le_sum fun k hk =>
      hcap j k (fun h => (mem_sdiff.mp hk).2 (h ▸ hj))) _

/-- A cut containing player `i` bounds every unilateral gain of the independent marginal
profile. The bound pays the coarse-regret errors inside the cut and only outgoing correlation
transfer capacities across its boundary. With nonnegative errors and capacities, minimizing
this expression over sets containing `i` is a directed minimum-cut objective (add a sink and
arcs of capacity `ε j` from each player to the sink). The inequality itself also permits signed
errors and capacities. No algorithmic running-time claim is made. -/
theorem deviationGain_le_cut (P : PolymatrixGame ι S)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) (ε : ι → ℝ) (c : ι → ι → ℝ)
    (hregret : ∀ i a, σ.weights.sum (fun s q => q * P.toCostGame.cost i s) ≤
      σ.weights.sum (fun s q => q * P.toCostGame.cost i (update s i a)) + ε i)
    (hzero : ∀ i j, i ≠ j → ∀ a b, P.edgeCost i j a b = -P.edgeCost j i b a)
    (hcap : ∀ i j, i ≠ j → P.correlationTransfer σ i j ≤ c i j)
    (T : Finset ι) {i : ι} (hi : i ∈ T) (a : S i) :
    P.toCostGame.expectedCost (fun j => (σ.map (fun s => s j)).weights) i -
      P.toCostGame.deviationCost (fun j => (σ.map (fun s => s j)).weights) i a ≤
        (∑ j ∈ T, ε j) + ∑ j ∈ T, ∑ k ∈ univ \ T, c j k := by
  obtain ⟨s⟩ := σ.nonempty
  have h := P.sum_deviationGain_le_cut σ ε c hregret hzero hcap T (update s i a)
  let p : ∀ j, S j → ℝ := fun j => (σ.map (fun y => y j)).weights
  let gain := fun j => P.toCostGame.expectedCost p j -
    P.toCostGame.deviationCost p j (update s i a j)
  have hi' : gain i ≤ ∑ j ∈ T, max 0 (gain j) :=
    (le_max_right _ _).trans (single_le_sum (fun j _ => le_max_left 0 (gain j)) hi)
  simpa only [gain, update_self] using hi'.trans h

end Cslib.GameTheory.PolymatrixGame
