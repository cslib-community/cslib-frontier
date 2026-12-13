/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Polymatrix.Correlation
import CslibFrontier.Algorithms.Lean.MaxFlow.RealFlow
import CslibFrontier.Foundations.Data.BitString.Sign
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The joint region of deviation gains after removing correlation

Fix player budgets `ε` for coarse obedience and directed upper bounds `c` on correlation
transfers. For any finite set of at least two players, the attainable nonnegative vectors `x`
of maximal unilateral gains against the product of the marginals are characterized by pairwise
cap consistency (`∀ i j, 0 ≤ c i j + c j i`) together with the cut inequalities of
`sum_deviationGain_le_cut`. Both `ε` and off-diagonal entries of `c` may be signed.

The game and the joint law vary. Edge costs must be zero-sum but can have arbitrary real
entries; in particular, a zero cap bounds a transfer and need not force the edge cost to vanish.
Necessity holds for arbitrary finite action sets (`sum_deviationGain_le_cut`). For sufficiency,
two actions and a single shared fair bit suffice. After shifting by the antisymmetric part
`(c i j - c j i) / 2` to make capacities nonnegative, real max-flow min-cut produces skew-symmetric
transfers meeting every per-player budget. In the game, a bilinear sign term realizes each net
transfer, while a linear term per player—balanced by its negative on the reverse edge—realizes
the prescribed unilateral gains independently of those transfers.

## Main results

* `PolymatrixGame.exists_marginalGains_iff`: original exact characterization of attainable
  nonnegative marginal deviation-gain vectors by cap consistency and cut inequalities, with a
  Boolean fair-marginal witness attaining each maximum at `false`.
* `PolymatrixGame.exists_twoPlayer_cut_sharp`: the gain `ε₀ + min ε₁ c` is attainable under
  a common absolute transfer bound, with zero gain for the other player.
-/

public section

namespace Cslib.GameTheory.PolymatrixGame

open Finset Function Cslib.BitString Cslib.Algorithms.Lean.MaxFlow Cslib.WeightedCut

variable {ι : Type*}

-- The two extra vertices are the source (`false`) and sink (`true`).
private def demandCapacity (b : ι → ℝ) (c : ι → ι → ℝ) : ι ⊕ Bool → ι ⊕ Bool → ℝ
  | .inr false, .inl i => (b i)⁺
  | .inl i, .inr true => (b i)⁻
  | .inl i, .inl j => c i j
  | _, _ => 0

private noncomputable def sharedSigns (ι : Type*) : Convexity.StdSimplex ℝ (ι → Bool) :=
  .duple (fun _ => false) (fun _ => true)
    (s := (1 / 2 : ℝ)) (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)

private theorem sharedSigns_sum (f : (ι → Bool) → ℝ) :
    (sharedSigns ι).weights.sum (fun s w => w * f s) =
      (f (fun _ => false) + f (fun _ => true)) / 2 := by
  rw [sharedSigns, Convexity.StdSimplex.weights_duple,
    Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  simp only [Finsupp.sum_single_index, zero_mul]
  ring

private theorem sharedSigns_marginal (i : ι) (a : Bool) :
    ((sharedSigns ι).map (fun s => s i)).weights a = 1 / 2 := by
  cases a <;> simp [sharedSigns, Convexity.StdSimplex.weights_duple]

-- The linear coefficient `u i j` can be placed on any edge incident to `i`.
private def sharpnessGame (τ u : ι → ι → ℝ) : PolymatrixGame ι (fun _ => Bool) where
  edgeCost i j a b :=
    -τ i j * signVal a * signVal b - u i j * signVal a + u j i * signVal b

variable [Fintype ι] [DecidableEq ι]

private theorem demandCapacity_cut (b : ι → ℝ) (c : ι → ι → ℝ)
    (hcut : ∀ T : Finset ι, ∑ i ∈ T, b i ≤ ∑ i ∈ T, ∑ j ∈ univ \ T, c i j)
    (X : Finset (ι ⊕ Bool)) (hs : .inr false ∈ X) (ht : .inr true ∉ X) :
    ∑ i, (b i)⁺ ≤ cutWeight (demandCapacity b c) X := by
  let T := univ.filter fun i : ι => Sum.inl i ∈ X
  have hin (g : ι ⊕ Bool → ℝ) : ∑ v ∈ X, g v = (∑ i ∈ T, g (.inl i)) + g (.inr false) := by
    rw [← Fintype.sum_ite_mem X, Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [T, sum_filter, hs, ht, ↓reduceIte, zero_add]
  have hout (g : ι ⊕ Bool → ℝ) :
      ∑ v ∈ univ \ X, g v = (∑ i ∈ univ \ T, g (.inl i)) + g (.inr true) := by
    rw [sdiff_eq_filter, sum_filter, Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [T, sdiff_eq_filter, sum_filter, mem_filter, mem_univ, true_and, hs, ht,
      not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]
  have hdiff : (∑ i ∈ T, (b i)⁺) - ∑ i ∈ T, (b i)⁻ = ∑ i ∈ T, b i := by
    simp only [← sum_sub_distrib, posPart_sub_negPart]
  rw [cutWeight, hin]
  simp only [hout, demandCapacity, sum_add_distrib, add_zero]
  linarith only [hcut T, hdiff, sum_sdiff (subset_univ T) (f := fun i => (b i)⁺)]

private theorem exists_transfer_of_cut_nonneg (b : ι → ℝ) (c : ι → ι → ℝ)
    (hc : ∀ i j, 0 ≤ c i j)
    (hcut : ∀ T : Finset ι, ∑ i ∈ T, b i ≤ ∑ i ∈ T, ∑ j ∈ univ \ T, c i j) :
    ∃ τ : ι → ι → ℝ, (∀ i j, τ i j = -τ j i) ∧
      (∀ i j, τ i j ≤ c i j) ∧ ∀ i, b i ≤ ∑ j, τ i j := by
  let W := demandCapacity b c
  have hW : ∀ v w, 0 ≤ W v w := by
    rintro (i | (_ | _)) (j | (_ | _)) <;>
      simp [W, demandCapacity, hc, posPart_nonneg, negPart_nonneg]
  obtain ⟨f, hf, hmax⟩ := exists_isMaxRealFlow hW (.inr false) (.inr true)
  have hmass : ∑ i, (b i)⁺ ≤ realNetOut f (.inr false) := by
    apply WithTop.coe_le_coe.mp
    rw [(isMaxRealFlow_minRealCutBetween hW (by simp)).mp hmax]
    exact (le_minRealCutBetween_iff W _).mpr fun X hs ht =>
      WithTop.coe_le_coe.mpr (demandCapacity_cut b c hcut X hs ht)
  have hz (v w) (h : W v w = 0) : f (v, w) = 0 :=
    le_antisymm ((hf.2.1 v w).trans_eq h) (hf.1 v w)
  have hle (i : ι) (_ : i ∈ univ) : f (.inr false, .inl i) ≤ (b i)⁺ :=
    hf.2.1 (.inr false) (.inl i)
  have hsum : (∑ i, f (.inr false, .inl i)) = ∑ i, (b i)⁺ := by
    refine le_antisymm (sum_le_sum hle) (hmass.trans ?_)
    rw [realNetOut, Fintype.sum_sum_type, Fintype.sum_bool,
      hz (.inr false) (.inr false) rfl, hz (.inr false) (.inr true) rfl, add_zero, add_zero]
    exact sub_le_self _ (sum_nonneg fun v _ => hf.1 v _)
  refine ⟨fun i j => f (.inl i, .inl j) - f (.inl j, .inl i), fun _ _ => (neg_sub _ _).symm,
    fun i j => (sub_le_self _ (hf.1 (.inl j) (.inl i))).trans (hf.2.1 (.inl i) (.inl j)),
    fun i => ?_⟩
  have hcons := hf.2.2 (.inl i) (by simp) (by simp)
  simp only [Fintype.sum_sum_type, Fintype.sum_bool,
    (sum_eq_sum_iff_of_le hle).mp hsum i (mem_univ i),
    hz (.inr true) (.inl i) rfl, hz (.inl i) (.inr false) rfl] at hcons
  rw [sum_sub_distrib]
  have habs : f (.inl i, .inr true) ≤ (b i)⁻ := hf.2.1 (.inl i) (.inr true)
  linarith only [hcons, habs, posPart_sub_negPart (b i)]

private theorem exists_transfer_of_cut (b : ι → ℝ) (c : ι → ι → ℝ)
    (hc : ∀ i j, 0 ≤ c i j + c j i)
    (hcut : ∀ T : Finset ι, ∑ i ∈ T, b i ≤ ∑ i ∈ T, ∑ j ∈ univ \ T, c i j) :
    ∃ τ : ι → ι → ℝ, (∀ i j, τ i j = -τ j i) ∧
      (∀ i j, τ i j ≤ c i j) ∧ ∀ i, b i ≤ ∑ j, τ i j := by
  let τ₀ (i j : ι) : ℝ := (c i j - c j i) / 2
  let c' (i j : ι) : ℝ := (c i j + c j i) / 2
  have hcut' (T : Finset ι) :
      ∑ i ∈ T, (b i - ∑ j, τ₀ i j) ≤ ∑ i ∈ T, ∑ j ∈ univ \ T, c' i j := by
    have hint : (∑ i ∈ T, ∑ j ∈ T, τ₀ i j) = 0 := by
      simp only [τ₀, sub_div, sum_sub_distrib]
      rw [sum_comm (s := T) (t := T) (f := fun i j => c j i / 2), sub_self]
    have hskew : (∑ i ∈ T, ∑ j, τ₀ i j) = ∑ i ∈ T, ∑ j ∈ univ \ T, τ₀ i j := by
      simp_rw [← sum_sdiff (subset_univ T) (f := τ₀ _)]
      rw [sum_add_distrib, hint, add_zero]
    rw [sum_sub_distrib, hskew, sub_le_iff_le_add]
    refine (hcut T).trans_eq ?_
    simp only [← sum_add_distrib, τ₀, c']
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  obtain ⟨σ, hσ, hcap, hbud⟩ := exists_transfer_of_cut_nonneg (fun i => b i - ∑ j, τ₀ i j) c'
    (fun i j => div_nonneg (hc i j) zero_le_two) hcut'
  refine ⟨fun i j => τ₀ i j + σ i j, fun i j => ?_, fun i j => ?_, fun i => ?_⟩
  · linarith only [hσ i j, show τ₀ i j = -τ₀ j i by simp only [τ₀]; ring]
  · linarith only [hcap i j, show τ₀ i j + c' i j = c i j by simp only [τ₀, c']; ring]
  · rw [sum_add_distrib]
    linarith only [hbud i]

omit [Fintype ι] in
private theorem sharpnessGame_transfer (τ u : ι → ι → ℝ) (i j : ι) (hij : i ≠ j) :
    (sharpnessGame τ u).correlationTransfer (sharedSigns ι) i j = τ i j := by
  rw [correlationTransfer_def, ite_eq_right hij, sharedSigns_sum]
  simp only [sharedSigns_marginal]
  simp [sharpnessGame, Fintype.univ_bool]
  ring

private theorem sharpnessGame_deviationCost (τ u : ι → ι → ℝ) (i : ι) (a : Bool) :
    (sharpnessGame τ u).toCostGame.deviationCost
      (fun j => ((sharedSigns ι).map (fun s => s j)).weights) i a =
        -(∑ j ∈ univ.erase i, u i j) * signVal a := by
  have hp : ∀ j : ι, ∑ b : Bool, ((sharedSigns ι).map (fun s => s j)).weights b = 1 :=
    fun _ => Convexity.StdSimplex.total_of_fintype _
  rw [(sharpnessGame τ u).deviationCost_toCostGame hp i a, ← sum_neg_distrib, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [sharedSigns_marginal]
  simp [sharpnessGame, Fintype.univ_bool]
  ring

private theorem exists_marginalGains_of_transfer [Nontrivial ι] (x ε : ι → ℝ) (τ : ι → ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hτ : ∀ i j, τ i j = -τ j i)
    (hbudget : ∀ i, x i ≤ ε i + ∑ j, τ i j) :
    ∃ (P : PolymatrixGame ι (fun _ => Bool)) (σ : Convexity.StdSimplex ℝ (ι → Bool)),
      let p : ι → Bool → ℝ := fun i => (σ.map (fun s => s i)).weights
      (∀ i a, p i a = 1 / 2) ∧
      (∀ i j a b, P.edgeCost i j a b + P.edgeCost j i b a = 0) ∧
      (∀ i a, σ.weights.sum (fun s w => w * P.toCostGame.cost i s) ≤
        σ.weights.sum (fun s w => w * P.toCostGame.cost i (update s i a)) + ε i) ∧
      (∀ i j, P.correlationTransfer σ i j = τ i j) ∧
      (∀ i a, P.toCostGame.expectedCost p i - P.toCostGame.deviationCost p i a =
        if a then -x i else x i) := by
  obtain ⟨d, hd⟩ := Classical.axiomOfChoice (fun i : ι => exists_ne i)
  let u := fun i j => if j = d i then x i else 0
  let P := sharpnessGame τ u
  let p : ι → Bool → ℝ := fun i => ((sharedSigns ι).map (fun s => s i)).weights
  have hdev (i : ι) (a : Bool) : P.toCostGame.deviationCost p i a = -x i * signVal a := by
    have hu : (∑ j ∈ univ.erase i, u i j) = x i := by simp [u, hd i]
    exact (sharpnessGame_deviationCost τ u i a).trans (by rw [hu])
  have hexp (i : ι) : P.toCostGame.expectedCost p i = 0 := by
    rw [← P.toCostGame.sum_mul_deviationCost_eq_expectedCost p
      (Convexity.StdSimplex.total_of_fintype _)]
    simp only [hdev, p, sharedSigns_marginal]
    simp [Fintype.univ_bool]
  have htransfer (i j : ι) : P.correlationTransfer (sharedSigns ι) i j = τ i j :=
    if hij : i = j then hij ▸ (correlationTransfer_self _ _ _).trans (by linarith only [hτ i i])
    else sharpnessGame_transfer τ u i j hij
  refine ⟨P, sharedSigns ι, sharedSigns_marginal, ?_, ?_, htransfer,
    fun i a => (congrArg₂ (· - ·) (hexp i) (hdev i a)).trans (by cases a <;> simp)⟩
  · intro i j a b
    simp only [P, sharpnessGame, hτ i j]
    ring
  · intro i a
    have hsum := P.sum_correlationTransfer (sharedSigns ι) i
    dsimp only [p] at hexp
    simp only [htransfer, hexp] at hsum
    rw [← deviationCost_marginals, hdev]
    cases a <;> simp only [signVal_false, signVal_true] <;>
      linarith only [hsum, hbudget i, hx i]

/-- **Joint sharpness of all the cuts.** When at least two players are available, a
nonnegative vector `x` of maximal product-marginal deviation gains is attained by some edgewise
zero-sum Boolean polymatrix game and joint distribution with fair marginals, coarse-obedience
errors `ε`, and directed transfer caps `c` (with `false` attaining `x i` and `true` attaining
`-x i`) if and only if opposite caps have nonnegative sum (`∀ i j, 0 ≤ c i j + c j i`, including
`0 ≤ c i i` on the diagonal) and `x` satisfies every cut inequality of `sum_deviationGain_le_cut`.
Both `ε` and off-diagonal entries of `c` may be signed; the game and joint distribution vary with
arbitrary real edge costs. This is an original converse to `sum_deviationGain_le_cut`. -/
theorem exists_marginalGains_iff [Nontrivial ι] (x ε : ι → ℝ) (c : ι → ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    (∃ (P : PolymatrixGame ι (fun _ => Bool)) (σ : Convexity.StdSimplex ℝ (ι → Bool)),
      let p : ι → Bool → ℝ := fun i => (σ.map (fun s => s i)).weights
      (∀ i a, p i a = 1 / 2) ∧
      (∀ i j a b, P.edgeCost i j a b + P.edgeCost j i b a = 0) ∧
      (∀ i a, σ.weights.sum (fun s w => w * P.toCostGame.cost i s) ≤
        σ.weights.sum (fun s w => w * P.toCostGame.cost i (update s i a)) + ε i) ∧
      (∀ i j, P.correlationTransfer σ i j ≤ c i j) ∧
      (∀ i a, P.toCostGame.expectedCost p i - P.toCostGame.deviationCost p i a =
        if a then -x i else x i)) ↔
      (∀ i j, 0 ≤ c i j + c j i) ∧
        ∀ T : Finset ι, ∑ i ∈ T, x i ≤
          (∑ i ∈ T, ε i) + ∑ i ∈ T, ∑ j ∈ univ \ T, c i j := by
  constructor
  · rintro ⟨P, σ, -, hz, hreg, hcap, hgain⟩
    have hzero : ∀ i j, i ≠ j → ∀ a b, P.edgeCost i j a b = -P.edgeCost j i b a :=
      fun i j _ a b => eq_neg_of_add_eq_zero_left (hz i j a b)
    refine ⟨fun i j => ?_, fun T => ?_⟩
    · linarith only [P.correlationTransfer_antisymm σ hzero i j, hcap i j, hcap j i]
    · have h := P.sum_deviationGain_le_cut σ ε c hreg hzero (fun i j _ => hcap i j) T
        (fun _ => false)
      simpa only [hgain, Bool.false_eq_true, ↓reduceIte, max_eq_right (hx _)] using h
  rintro ⟨hc, hcut⟩
  obtain ⟨τ, hτ, hcap, hbudget⟩ := exists_transfer_of_cut (fun i => x i - ε i) c hc fun T => by
    rw [sum_sub_distrib]
    linarith only [hcut T]
  obtain ⟨P, σ, hfair, hz, hreg, htrans, hgain⟩ :=
    exists_marginalGains_of_transfer x ε τ hx hτ (fun i => by linarith only [hbudget i])
  exact ⟨P, σ, hfair, hz, hreg, fun i j => (htrans i j).trans_le (hcap i j), hgain⟩

/-- The local cut certificate is sharp for every pair of nonnegative coarse-obedience budgets
and every nonnegative edge-transfer cap. Both players have two actions and fair marginals.
The target player's maximal deviation gain is `ε₀ + min ε₁ c`, and the other player's gain
vanishes. This is an explicit original witness family. -/
theorem exists_twoPlayer_cut_sharp (ε₀ ε₁ c : ℝ)
    (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁) (hc : 0 ≤ c) :
    ∃ (P : PolymatrixGame Bool (fun _ => Bool))
      (σ : Convexity.StdSimplex ℝ (Bool → Bool)),
      let p : ∀ _ : Bool, Bool → ℝ := fun i => (σ.map (fun s => s i)).weights
      (∀ i a, p i a = 1 / 2) ∧
      (∀ i j a b, P.edgeCost i j a b + P.edgeCost j i b a = 0) ∧
      (∀ i a, σ.weights.sum (fun s w => w * P.toCostGame.cost i s) ≤
        σ.weights.sum (fun s w => w * P.toCostGame.cost i (update s i a)) +
          (if i then ε₁ else ε₀)) ∧
      (∀ i j, |P.correlationTransfer σ i j| ≤ c) ∧
      (∀ a, P.toCostGame.expectedCost p false - P.toCostGame.deviationCost p false a ≤
        ε₀ + min ε₁ c) ∧
      P.toCostGame.expectedCost p false - P.toCostGame.deviationCost p false false =
        ε₀ + min ε₁ c ∧
      (∀ a, P.toCostGame.expectedCost p true - P.toCostGame.deviationCost p true a = 0) := by
  let x : Bool → ℝ := fun i => if i then 0 else ε₀ + min ε₁ c
  let ε : Bool → ℝ := fun i => if i then ε₁ else ε₀
  have hr : 0 ≤ ε₀ + min ε₁ c := add_nonneg hε₀ (le_min hε₁ hc)
  have hcut (T : Finset Bool) : ∑ i ∈ T, x i ≤
      (∑ i ∈ T, ε i) + ∑ i ∈ T, ∑ j ∈ univ \ T, c := by
    have hsum (S : Finset Bool) (g : Bool → ℝ) : ∑ i ∈ S, g i =
        (if true ∈ S then g true else 0) + (if false ∈ S then g false else 0) := by
      rw [← Fintype.sum_ite_mem S, Fintype.sum_bool]
    simp only [hsum, mem_sdiff, mem_univ, true_and]
    by_cases h₀ : false ∈ T <;> by_cases h₁ : true ∈ T <;>
      simp [x, ε, h₀, h₁] <;> linarith [min_le_left ε₁ c, min_le_right ε₁ c]
  obtain ⟨P, σ, hfair, hz, hreg, hcap, hgain⟩ :=
    (exists_marginalGains_iff x ε (fun _ _ => c) (by rintro (_ | _) <;> simp [x, hr])).mpr
      ⟨fun _ _ => add_nonneg hc hc, hcut⟩
  refine ⟨P, σ, hfair, hz, hreg, fun i j => abs_le.mpr ⟨?_, hcap i j⟩, ?_, hgain false false,
    fun a => (hgain true a).trans (by simp [x])⟩
  · rw [P.correlationTransfer_antisymm σ
      (fun k l _ a b => eq_neg_of_add_eq_zero_left (hz k l a b)) i j]
    exact neg_le_neg (hcap j i)
  · intro a
    rw [hgain]
    cases a <;> simp [x]
    linarith

end Cslib.GameTheory.PolymatrixGame
