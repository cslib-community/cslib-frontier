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

Fix nonnegative player budgets `ε` for coarse obedience and nonnegative directed upper
bounds `c` on correlation transfers. For any finite set of at least two players, the possible
vectors `x` of maximal unilateral gains against the product of the marginals are exactly the
nonnegative vectors satisfying the cut inequalities of `sum_deviationGain_le_cut`.

The game and the joint law vary. Edge costs must be zero-sum but can have arbitrary real
entries. In particular, a zero cap bounds a transfer and need not force the edge cost to vanish.
Necessity holds for arbitrary finite action sets. For sufficiency, two actions and a single
shared fair bit suffice. Route the prescribed gains to the coarse budgets by max-flow min-cut.
In the game, a bilinear sign term realizes the net flow on each edge. A linear term per player,
balanced by its negative on the reverse edge, realizes the gain independently of those flows.

## Main results

* `PolymatrixGame.exists_marginalGains_of_transfer`: a single shared bit realizes any
  prescribed antisymmetric transfers and gains compatible with the per-player budgets.
* `PolymatrixGame.exists_marginalGains_iff`: original simultaneous sharpness of the cut
  inequalities for all players, with a Boolean witness attaining each maximum at `false`.
* `PolymatrixGame.exists_twoPlayer_cut_sharp`: the gain `ε₀ + min ε₁ c` is attainable under
  a common absolute transfer bound, with zero gain for the other player.
-/

public section

namespace Cslib.GameTheory.PolymatrixGame

open Finset Function Cslib.BitString Cslib.Algorithms.Lean.MaxFlow Cslib.WeightedCut

variable {ι : Type*}

-- The two extra vertices are the source (false) and sink (true).
private def gainCapacity (x ε : ι → ℝ) (c : ι → ι → ℝ) : ι ⊕ Bool → ι ⊕ Bool → ℝ
  | .inr false, .inl i => x i
  | .inl i, .inr true => ε i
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

-- The linear coefficient u i j can be placed on any edge incident to i.
private def sharpnessGame (τ u : ι → ι → ℝ) : PolymatrixGame ι (fun _ => Bool) where
  edgeCost i j a b :=
    -τ i j * signVal a * signVal b - u i j * signVal a + u j i * signVal b

variable [Fintype ι] [DecidableEq ι]

private theorem gainCapacity_cut (x ε : ι → ℝ) (c : ι → ι → ℝ)
    (hcut : ∀ T : Finset ι, ∑ i ∈ T, x i ≤
      (∑ i ∈ T, ε i) + ∑ i ∈ T, ∑ j ∈ univ \ T, c i j)
    (X : Finset (ι ⊕ Bool)) (hs : .inr false ∈ X) (ht : .inr true ∉ X) :
    ∑ i, x i ≤ cutWeight (gainCapacity x ε c) X := by
  let T := univ.filter fun i : ι => Sum.inl i ∈ X
  have hin (g : ι ⊕ Bool → ℝ) :
      ∑ v ∈ X, g v = (∑ i ∈ T, g (.inl i)) + g (.inr false) := by
    rw [← Fintype.sum_ite_mem X]
    simp [Fintype.sum_sum_type, Fintype.sum_bool, T, sum_filter, hs, ht]
  have hout (g : ι ⊕ Bool → ℝ) :
      ∑ v ∈ univ \ X, g v = (∑ i ∈ univ \ T, g (.inl i)) + g (.inr true) := by
    simp [sdiff_eq_filter, sum_filter, Fintype.sum_sum_type, Fintype.sum_bool, T, hs, ht]
  rw [cutWeight, hin]
  simp only [hout, gainCapacity, sum_add_distrib, add_zero]
  linarith only [hcut T, sum_sdiff (subset_univ T) (f := x)]

private theorem exists_transfer_of_cut (x ε : ι → ℝ) (c : ι → ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hε : ∀ i, 0 ≤ ε i) (hc : ∀ i j, 0 ≤ c i j)
    (hcut : ∀ T : Finset ι, ∑ i ∈ T, x i ≤
      (∑ i ∈ T, ε i) + ∑ i ∈ T, ∑ j ∈ univ \ T, c i j) :
    ∃ τ : ι → ι → ℝ, (∀ i j, τ i j = -τ j i) ∧
      (∀ i j, τ i j ≤ c i j) ∧ ∀ i, x i ≤ ε i + ∑ j, τ i j := by
  let W := gainCapacity x ε c
  have hW : ∀ v w, 0 ≤ W v w := by
    rintro (i | (_ | _)) (j | (_ | _)) <;> simp [W, gainCapacity, hx, hε, hc]
  obtain ⟨f, hf, hmax⟩ := exists_isMaxRealFlow hW (.inr false) (.inr true)
  have hmass : ∑ i, x i ≤ realNetOut f (.inr false) := by
    have hst : (Sum.inr false : ι ⊕ Bool) ≠ .inr true := by simp
    apply WithTop.coe_le_coe.mp
    rw [(isMaxRealFlow_minRealCutBetween hW hst).mp hmax]
    exact (le_minRealCutBetween_iff W _).mpr fun X hs ht =>
      WithTop.coe_le_coe.mpr (gainCapacity_cut x ε c hcut X hs ht)
  have hz (v w) (h : W v w = 0) : f (v, w) = 0 :=
    le_antisymm ((hf.2.1 v w).trans_eq h) (hf.1 v w)
  have hle (i : ι) (_ : i ∈ univ) : f (.inr false, .inl i) ≤ x i :=
    hf.2.1 (.inr false) (.inl i)
  have hsum : (∑ i, f (.inr false, .inl i)) = ∑ i, x i := by
    refine le_antisymm (sum_le_sum hle) (hmass.trans ?_)
    rw [realNetOut, Fintype.sum_sum_type, Fintype.sum_bool,
      hz (.inr false) (.inr false) rfl, hz (.inr false) (.inr true) rfl, add_zero, add_zero]
    exact sub_le_self _ (sum_nonneg fun v _ => hf.1 v _)
  refine ⟨fun i j => f (.inl i, .inl j) - f (.inl j, .inl i),
    fun i j => (neg_sub _ _).symm, fun i j => ?_, fun i => ?_⟩
  · exact (sub_le_self _ (hf.1 (.inl j) (.inl i))).trans (hf.2.1 (.inl i) (.inl j))
  · have hcons := hf.2.2 (.inl i) (by simp) (by simp)
    simp only [Fintype.sum_sum_type, Fintype.sum_bool,
      (sum_eq_sum_iff_of_le hle).mp hsum i (mem_univ i),
      hz (.inr true) (.inl i) rfl, hz (.inl i) (.inr false) rfl] at hcons
    have habs : f (.inl i, .inr true) ≤ ε i := hf.2.1 (.inl i) (.inr true)
    rw [sum_sub_distrib]
    linarith only [hcons, habs]

omit [Fintype ι] in
private theorem sharpnessGame_transfer (τ u : ι → ι → ℝ) (i j : ι) (hij : i ≠ j) :
    (sharpnessGame τ u).correlationTransfer (sharedSigns ι) i j = τ i j := by
  rw [correlationTransfer_def, if_neg hij, sharedSigns_sum]
  simp [sharedSigns_marginal, sharpnessGame, Fintype.univ_bool]
  ring

private theorem sharpnessGame_deviationCost (τ u : ι → ι → ℝ) (i : ι) (a : Bool) :
    (sharpnessGame τ u).toCostGame.deviationCost
      (fun j => ((sharedSigns ι).map (fun s => s j)).weights) i a =
        -(∑ j ∈ univ.erase i, u i j) * signVal a := by
  have hp : ∀ j : ι, ∑ b : Bool, ((sharedSigns ι).map (fun s => s j)).weights b = 1 :=
    fun _ => Convexity.StdSimplex.total_of_fintype _
  rw [(sharpnessGame τ u).deviationCost_toCostGame hp i a, ← sum_neg_distrib, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp [sharedSigns_marginal, sharpnessGame, Fintype.univ_bool]
  ring

/-- With two or more players, any prescribed antisymmetric transfers `τ` and nonnegative gains
`x` satisfying the per-player budgets are simultaneously realizable. The witness uses a shared
fair bit and zero-sum edge costs. It even allows signed coarse-obedience errors `ε`. -/
theorem exists_marginalGains_of_transfer [Nontrivial ι] (x ε : ι → ℝ) (τ : ι → ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hτ : ∀ i j, τ i j = -τ j i)
    (hbudget : ∀ i, x i ≤ ε i + ∑ j, τ i j) :
    ∃ (P : PolymatrixGame ι (fun _ => Bool)) (σ : Convexity.StdSimplex ℝ (ι → Bool)),
      let p : ι → Bool → ℝ := fun i => (σ.map (fun s => s i)).weights
      (∀ f : (ι → Bool) → ℝ, σ.weights.sum (fun s w => w * f s) =
        (f (fun _ => false) + f (fun _ => true)) / 2) ∧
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
    have hp : ∑ a, p i a = 1 := Convexity.StdSimplex.total_of_fintype _
    rw [← P.toCostGame.sum_mul_deviationCost_eq_expectedCost p hp]
    simp only [hdev]
    simp [p, sharedSigns_marginal, Fintype.univ_bool] <;> ring
  have htransfer (i j : ι) : P.correlationTransfer (sharedSigns ι) i j = τ i j := by
    by_cases hij : i = j
    · subst j
      rw [correlationTransfer_self]
      linarith only [hτ i i]
    exact sharpnessGame_transfer τ u i j hij
  refine ⟨P, sharedSigns ι, sharedSigns_sum, sharedSigns_marginal, ?_, ?_, htransfer, ?_⟩
  · intro i j a b
    simp only [P, sharpnessGame]
    rw [hτ i j]
    ring
  · intro i a
    rw [← deviationCost_marginals]
    have hsum := P.sum_correlationTransfer (sharedSigns ι) i
    change ∑ j, P.correlationTransfer (sharedSigns ι) i j =
      P.toCostGame.expectedCost p i - _ at hsum
    simp only [htransfer, hexp] at hsum
    rw [hdev]
    cases a <;> simp only [signVal_false, signVal_true] <;>
      linarith only [hsum, hbudget i, hx i]
  · intro i a
    rw [hexp, hdev]
    cases a <;> simp

/-- **Joint sharpness of all the cuts.** When at least two players are available, a
nonnegative vector `x` satisfies the cut inequalities exactly when one edgewise zero-sum game
with two actions per player attains all the maximal product-marginal deviation gains `x i`
simultaneously. In this normalization `false` attains each maximum, and `true` has gain
`-x i`. The witness must obey the coarse inequalities with errors `ε` and the directed
transfer caps `c`. The set of players, budgets and caps are prescribed, while the joint law
and real edge costs can vary. This is an original converse to `sum_deviationGain_le_cut`. -/
theorem exists_marginalGains_iff [Nontrivial ι] (x ε : ι → ℝ) (c : ι → ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hε : ∀ i, 0 ≤ ε i) (hc : ∀ i j, 0 ≤ c i j) :
    (∃ (P : PolymatrixGame ι (fun _ => Bool)) (σ : Convexity.StdSimplex ℝ (ι → Bool)),
      let p : ι → Bool → ℝ := fun i => (σ.map (fun s => s i)).weights
      (∀ i a, p i a = 1 / 2) ∧
      (∀ i j a b, P.edgeCost i j a b + P.edgeCost j i b a = 0) ∧
      (∀ i a, σ.weights.sum (fun s w => w * P.toCostGame.cost i s) ≤
        σ.weights.sum (fun s w => w * P.toCostGame.cost i (update s i a)) + ε i) ∧
      (∀ i j, P.correlationTransfer σ i j ≤ c i j) ∧
      (∀ i a, P.toCostGame.expectedCost p i - P.toCostGame.deviationCost p i a =
        if a then -x i else x i)) ↔
      ∀ T : Finset ι, ∑ i ∈ T, x i ≤
        (∑ i ∈ T, ε i) + ∑ i ∈ T, ∑ j ∈ univ \ T, c i j := by
  constructor
  · rintro ⟨P, σ, -, hz, hreg, hcap, hgain⟩ T
    have h := P.sum_deviationGain_le_cut σ ε c hreg
      (fun i j _ a b => eq_neg_of_add_eq_zero_left (hz i j a b))
      (fun i j _ => hcap i j) T (fun _ => false)
    have hmax (i : ι) : max 0 (x i) = x i := max_eq_right (hx i)
    simpa only [hgain, Bool.false_eq_true, ↓reduceIte, hmax] using h
  intro hcut
  obtain ⟨τ, hτ, hcap, hbudget⟩ := exists_transfer_of_cut x ε c hx hε hc hcut
  obtain ⟨P, σ, -, hfair, hz, hreg, htrans, hgain⟩ :=
    exists_marginalGains_of_transfer x ε τ hx hτ hbudget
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
  let m := min ε₁ c
  let r := ε₀ + m
  have hm₁ : m ≤ ε₁ := min_le_left _ _
  have hmc : m ≤ c := min_le_right _ _
  have hr : 0 ≤ r := add_nonneg hε₀ (le_min hε₁ hc)
  let x : Bool → ℝ := fun i => if i then 0 else r
  let ε : Bool → ℝ := fun i => if i then ε₁ else ε₀
  -- Only the direction false → true needs positive capacity.
  let cap : Bool → Bool → ℝ := fun i _ => if i then 0 else c
  have hex := (exists_marginalGains_iff x ε cap
    (by rintro (_ | _) <;> simp [x, hr])
    (by rintro (_ | _) <;> simp [ε, hε₀, hε₁])
    (by rintro (_ | _) _ <;> simp [cap, hc])).mpr
  have hcut (T : Finset Bool) : ∑ i ∈ T, x i ≤
      (∑ i ∈ T, ε i) + ∑ i ∈ T, ∑ j ∈ univ \ T, cap i j := by
    have hsum (S : Finset Bool) (g : Bool → ℝ) : ∑ i ∈ S, g i =
        (if true ∈ S then g true else 0) + (if false ∈ S then g false else 0) := by
      rw [← Fintype.sum_ite_mem S, Fintype.sum_bool]
    simp only [hsum, mem_sdiff, mem_univ, true_and]
    by_cases h₀ : false ∈ T <;> by_cases h₁ : true ∈ T <;>
      simp [x, ε, cap, h₀, h₁, r] <;> linarith
  obtain ⟨P, σ, hfair, hz, hreg, hdir, hgain⟩ := hex hcut
  have hcap (i j : Bool) : P.correlationTransfer σ i j ≤ c :=
    (hdir i j).trans (by cases i <;> simp [cap, hc])
  refine ⟨P, σ, hfair, hz, hreg, ?_, ?_, ?_, ?_⟩
  · intro i j
    refine abs_le.mpr ⟨?_, hcap i j⟩
    rw [P.correlationTransfer_antisymm σ
      (fun k l _ a b => eq_neg_of_add_eq_zero_left (hz k l a b)) i j]
    exact neg_le_neg (hcap j i)
  · intro a
    rw [hgain]
    cases a
    · exact le_rfl
    · exact neg_le_self hr
  · exact hgain false false
  · intro a
    rw [hgain]
    simp [x]

end Cslib.GameTheory.PolymatrixGame
