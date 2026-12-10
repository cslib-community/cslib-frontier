/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Andreev
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Foundations.Combinatorics.TailSum
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Windowed, average-case, and symmetrically truncated depth-two circuits for Andreev's function

This module constructs average-case depth-two weighted threshold circuits for Andreev's function
`Boolean.andreev b m` [Andreev1987] on `n = 2 ^ b + b * m` bits:

1. **Windowed circuits (`andreevWindowedCircuit`)**: telescopes the two staircases of
   `andreevCircuit` over `[⌊(#S * m) / 2⌋ - B, ⌊(#S * m) / 2⌋ + B]` for prefix subsets
   `S ⊆ {0, …, r - 1}` (`4 * 2 ^ r * B + 1` gates), agreeing with `andreevSubcubeEval` on
   in-window inputs (`andreevInWindow`).
2. **Subcube Fourier projection and Hoeffding union-bound analysis**: proves the exact subcube
   majority correlation `1 / 2 + 1 / (2 √(2 * 2 ^ (b - r)))` and `(1 - δ)`- and
   `(1 / 2 + ε)`-agreement bounds for `andreevWindowedCircuit`.
3. **Orthogonality of odd truncation errors**: proves Lemma 6
   (`sum_mul_andreevTableScore_eq_zero_of_odd`), the symmetric reflection identity
   (`two_mul_andreevSubcubeScore_eq`), cross-term cancellation
   (`sum_sq_andreevTruncatedScore_sub_eq`), and the mean-square disagreement bound
   `card_andreevTruncatedVote_ne_subcubeEval_le_exp`.
4. **Truncated depth-two circuits (`andreevTruncatedCircuit`)**: realizes `andreevTruncatedVote` as
   a `depthTwoInputs` circuit with `4 (2 ^ r - 1) (R + 1)` sign-coherent bottom gates, giving at
   balance `b m = 2 ^ b` `(1 - δ)`-agreement with at most `64 n √(n log (1 / δ))` gates
   (`size_andreevTruncatedCircuit_le_of_balanced`) and `(1 / 2 + ε)`-agreement with at most
   `2600 ε² n √(n log (1 / ε))` gates and `5300 ε² n² √(n log (1 / ε))` wires
   (`andreevTruncatedCircuit_part_two_of_balanced`).

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.andreevPrefixCoords`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevPrefixSubsets`,
  `Cslib.Circuits.Boolean.WeightedThreshold.AndreevWindowedBottomIndex`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevWindowCenter`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevWindowLower`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevWindowedCircuit`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevSubcubeScore`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevSubcubeEval`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevInWindow`: windowed circuits and subcube vote.
* `Cslib.Circuits.Boolean.WeightedThreshold.andreevTranslateTable`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevCentredBlockSum`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevReflectedForm`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevReflectionSign`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevTruncatedScore`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevVoteThreshold`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevTruncatedVote`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevTruncationError`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevVarianceProxy`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevTruncationRadius`: odd-error truncation.
* `Cslib.Circuits.Boolean.WeightedThreshold.AndreevTruncatedBottomIndex`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevTruncatedCircuit`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevVoteLevel`: truncated depth-two circuit.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.size_andreevWindowedCircuit`,
  `WeightedThreshold.andreevWindowedCircuitEvalInt_eq_subcubeEval_of_inWindow`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_mul_le_card_andreevSubcubeEval_eq_andreev`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_eval_andreevWindowedCircuit_eq_andreev_ge`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_eval_andreevWindowedCircuit_eq_andreev_ge_sqrt`:
  windowed circuit and subcube correlation bounds.
* `Cslib.Circuits.Boolean.WeightedThreshold.sum_mul_andreevTableScore_eq_zero_of_odd`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_mul_andreevSubcubeScore_eq`,
  `Cslib.Circuits.Boolean.WeightedThreshold.sum_sq_andreevTruncatedScore_sub_eq`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_andreevTruncatedVote_ne_subcubeEval_le_exp`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_andreevTruncatedVote_ne_andreev_le_of_radius`,
  `Cslib.Circuits.Boolean.WeightedThreshold.half_add_mul_le_card_andreevTruncatedVote_eq_andreev`:
  orthogonality of odd truncation errors and truncated-vote agreement bounds.
* `Cslib.Circuits.Boolean.WeightedThreshold.eval_andreevTruncatedCircuit`,
  `Cslib.Circuits.Boolean.WeightedThreshold.size_andreevTruncatedCircuit`,
  `Cslib.Circuits.Boolean.WeightedThreshold.isSignCoherent_andreevTruncatedBottomOp`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_eval_andreevTruncatedCircuit_ne_subcubeEval_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.size_andreevTruncatedCircuit_le_of_balanced`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevTruncatedCircuit_part_two_of_balanced`:
  truncated depth-two circuits realizing Theorem 7.

## References

* [A. E. Andreev, *On a method for obtaining more than quadratic effective lower bounds for the
  complexity of π-schemes*][Andreev1987]
* C. Reitwiessner, *Depth-Two Threshold Circuits for Andreev's Function*, preprint (November 2026),
  Lemma 6 and Theorem 7.
-/

/-! ## Windowed depth-two weighted threshold circuits -/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open BitString Finset Real

/-! ### Prefix subsets and windowed bottom-gate index -/

/-- The first `r` block coordinates in `Fin b`. -/
def andreevPrefixCoords (b r : ℕ) : Finset (Fin b) :=
  univ.filter fun j : Fin b => j.val < r

@[simp]
theorem mem_andreevPrefixCoords {b r : ℕ} (j : Fin b) :
    j ∈ andreevPrefixCoords b r ↔ j.val < r := by simp [andreevPrefixCoords]

/-- When `r ≤ b`, `andreevPrefixCoords b r` has cardinality `r`. -/
theorem card_andreevPrefixCoords {b r : ℕ} (hr : r ≤ b) : #(andreevPrefixCoords b r) = r := by
  have hmap : andreevPrefixCoords b r =
      (univ : Finset (Fin r)).map ⟨Fin.castLE hr, Fin.castLE_injective hr⟩ := by
    ext j
    simp only [mem_andreevPrefixCoords, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, by rintro ⟨k, rfl⟩; exact k.isLt⟩
  rw [hmap, card_map, card_univ, Fintype.card_fin]

/-- At `r = b`, `andreevPrefixCoords b b` is `univ`. -/
@[simp]
theorem andreevPrefixCoords_self (b : ℕ) : andreevPrefixCoords b b = univ := by ext j; simp [j.isLt]

/-- The family of subsets of the first `r` block coordinates in `Fin b`. -/
def andreevPrefixSubsets (b r : ℕ) : Finset (Finset (Fin b)) :=
  (andreevPrefixCoords b r).powerset

@[simp]
theorem mem_andreevPrefixSubsets {b r : ℕ} (S : Finset (Fin b)) :
    S ∈ andreevPrefixSubsets b r ↔ S ⊆ andreevPrefixCoords b r := by simp [andreevPrefixSubsets]

/-- When `r ≤ b`, `andreevPrefixSubsets b r` has `2 ^ r` subsets. -/
theorem card_andreevPrefixSubsets {b r : ℕ} (hr : r ≤ b) :
    #(andreevPrefixSubsets b r) = 2 ^ r := by
  rw [andreevPrefixSubsets, card_powerset, card_andreevPrefixCoords hr]

/-- At `r = b`, `andreevPrefixSubsets b b` is `univ`. -/
@[simp]
theorem andreevPrefixSubsets_self (b : ℕ) : andreevPrefixSubsets b b = univ := by
  ext S; simp [subset_univ]

/-- Index of a bottom gate of `andreevWindowedCircuit b m r B`: a prefix subset
`subset ∈ andreevPrefixSubsets b r`, a staircase selector `staircase : Bool` (`true` for
`X_S + t_S`, `false` for `t_S`, as in `AndreevBottomIndex`), and a window step
`step : Fin (2 * B)`. -/
@[ext]
structure AndreevWindowedBottomIndex (b r B : ℕ) where
  /-- The subset `S` of the first `r` block coordinates. -/
  subset : Finset (Fin b)
  /-- `subset` belongs to `andreevPrefixSubsets b r`. -/
  mem : subset ∈ andreevPrefixSubsets b r
  /-- Staircase selector: `true` for `X_S + t_S`, `false` for `t_S`. -/
  staircase : Bool
  /-- Step `k < 2 * B` along the integer window `[μ_S - B, μ_S + B]`. -/
  step : Fin (2 * B)
  deriving DecidableEq

/-- Equivalence between `AndreevWindowedBottomIndex b r B` and the product of a prefix subset,
a staircase selector and a window step. -/
def AndreevWindowedBottomIndex.equivProd (b r B : ℕ) :
    AndreevWindowedBottomIndex b r B ≃
      {S : Finset (Fin b) // S ∈ andreevPrefixSubsets b r} × Bool × Fin (2 * B) where
  toFun idx := (⟨idx.subset, idx.mem⟩, idx.staircase, idx.step)
  invFun := fun ⟨⟨S, hS⟩, τ, k⟩ => ⟨S, hS, τ, k⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (b r B : ℕ) : Fintype (AndreevWindowedBottomIndex b r B) :=
  Fintype.ofEquiv _ (AndreevWindowedBottomIndex.equivProd b r B).symm

/-- The number of bottom gates in `andreevWindowedCircuit b m r B` is
`4 * #(andreevPrefixSubsets b r) * B`. -/
theorem card_andreevWindowedBottomIndex (b r B : ℕ) :
    Fintype.card (AndreevWindowedBottomIndex b r B) = 4 * #(andreevPrefixSubsets b r) * B := by
  rw [Fintype.card_congr (AndreevWindowedBottomIndex.equivProd b r B)]
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Fintype.card_fin]
  ring

/-- When `r ≤ b`, `AndreevWindowedBottomIndex b r B` has cardinality `4 * 2 ^ r * B`. -/
theorem card_andreevWindowedBottomIndex_of_le {b r : ℕ} (hr : r ≤ b) (B : ℕ) :
    Fintype.card (AndreevWindowedBottomIndex b r B) = 4 * 2 ^ r * B := by
  rw [card_andreevWindowedBottomIndex, card_andreevPrefixSubsets hr]

/-- Equivalence between `AndreevWindowedBottomIndex b r B` and
`Fin (4 * #(andreevPrefixSubsets b r) * B)`. -/
noncomputable def andreevWindowedBottomEquiv (b r B : ℕ) :
    AndreevWindowedBottomIndex b r B ≃ Fin (4 * #(andreevPrefixSubsets b r) * B) :=
  Fintype.equivFinOfCardEq (card_andreevWindowedBottomIndex b r B)

/-! ### Window parameters and untruncated subcube predictor -/

/-- Integer center `μ_S = ⌊(#S * m) / 2⌋` of the window for subset `S`, shared by both
staircases. -/
def andreevWindowCenter {b : ℕ} (m : ℕ) (S : Finset (Fin b)) : ℤ :=
  ((#S * m) / 2 : ℕ)

/-- Lower endpoint `ℓ_{S,B} = μ_S - B` of the window of length `2 * B` for subset `S`. -/
def andreevWindowLower {b : ℕ} (m B : ℕ) (S : Finset (Fin b)) : ℤ :=
  andreevWindowCenter m S - B

/-- Integer threshold `ℓ_{S,B} + k + 1 - [τ] C_S` of windowed bottom gate `(S, τ, k)`. -/
def andreevWindowedBottomThresholdInt (b m B : ℕ) (S : Finset (Fin b)) (τ : Bool)
    (k : Fin (2 * B)) : ℤ :=
  andreevWindowLower m B S + k + 1 - (if τ then andreevTableOffset b S else 0)

/-- Integer top-gate weight on windowed bottom gate `(S, τ, k)`: the signed step
`andreevStairSign b τ * (φ(ℓ_{S,B} + k + 1) - φ(ℓ_{S,B} + k))` of `altLinear`. -/
def andreevWindowedTopWeightInt (b m B : ℕ) (S : Finset (Fin b)) (τ : Bool)
    (k : Fin (2 * B)) : ℤ :=
  andreevStairSign b τ *
    (altLinear (andreevWindowLower m B S + k + 1) - altLinear (andreevWindowLower m B S + k))

/-- Integer threshold of the top gate of `andreevWindowedCircuit b m r B`. -/
def andreevWindowedTopThresholdInt (b m r B : ℕ) : ℤ :=
  -∑ S ∈ andreevPrefixSubsets b r, ∑ τ : Bool,
    andreevStairSign b τ * altLinear (andreevWindowLower m B S)

/-- Choice-free computable evaluation of windowed bottom gate `(S, τ, k)` on input `w`. -/
def andreevWindowedBottomEvalInt (b m B : ℕ) (S : Finset (Fin b)) (τ : Bool) (k : Fin (2 * B))
    (w : BitString (2 ^ b + b * m)) : Bool :=
  decide (andreevWindowedBottomThresholdInt b m B S τ k ≤
    ∑ i : Fin (2 ^ b + b * m), andreevStairWeightInt b m S τ i * (w i).toNat)

/-- Windowed bottom gate `(S, τ, k)` evaluates to
`decide (ℓ_{S,B} + k + 1 ≤ andreevStairForm b m S τ w)`. -/
theorem andreevWindowedBottomEvalInt_eq_decide (b m B : ℕ) (S : Finset (Fin b)) (τ : Bool)
    (k : Fin (2 * B)) (w : BitString (2 ^ b + b * m)) :
    andreevWindowedBottomEvalInt b m B S τ k w =
      decide (andreevWindowLower m B S + k + 1 ≤ andreevStairForm b m S τ w) := by
  rw [andreevWindowedBottomEvalInt, sum_andreevStairWeightInt_mul,
    andreevWindowedBottomThresholdInt]
  exact decide_eq_decide.mpr ⟨by omega, by omega⟩

/-- Choice-free computable evaluation of the full windowed depth-two threshold network. -/
def andreevWindowedCircuitEvalInt (b m r B : ℕ) (w : BitString (2 ^ b + b * m)) : Bool :=
  decide (andreevWindowedTopThresholdInt b m r B ≤
    ∑ S ∈ andreevPrefixSubsets b r, ∑ τ : Bool, ∑ k : Fin (2 * B),
      andreevWindowedTopWeightInt b m B S τ k *
        (andreevWindowedBottomEvalInt b m B S τ k w).toNat)

/-- The untruncated subcube Fourier sum
`G_{b,m,r}(w) = ∑_{S ∈ andreevPrefixSubsets b r} X_S(w) * χ_S(andreevParities b m w)`. -/
def andreevSubcubeScore (b m r : ℕ) (w : BitString (2 ^ b + b * m)) : ℤ :=
  ∑ S ∈ andreevPrefixSubsets b r, andreevTableScore b m S w * chi ℤ S (andreevParities b m w)

/-- The untruncated subcube Boolean predictor `decide (andreevSubcubeScore b m r w ≤ 0)`. -/
def andreevSubcubeEval (b m r : ℕ) (w : BitString (2 ^ b + b * m)) : Bool :=
  decide (andreevSubcubeScore b m r w ≤ 0)

/-- At `r = b`, the untruncated subcube predictor equals `andreev b m` on every input. -/
theorem andreevSubcubeEval_self (b m : ℕ) (w : BitString (2 ^ b + b * m)) :
    andreevSubcubeEval b m b w = andreev b m w := by
  rw [andreevSubcubeEval, andreevSubcubeScore, andreevPrefixSubsets_self]
  have hreal : ((∑ S : Finset (Fin b),
      andreevTableScore b m S w * chi ℤ S (andreevParities b m w) : ℤ) : ℝ) =
      (2 ^ b : ℝ) * signVal (andreev b m w) := by
    simpa [chi] using sum_andreevTableScore_mul_chi b m w
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← @Int.cast_nonpos ℝ, hreal]
  cases andreev b m w <;> simp

/-! ### In-window event and pointwise agreement -/

/-- The event that for every `S ∈ andreevPrefixSubsets b r` and `τ : Bool`, the staircase form
`andreevStairForm b m S τ w` lies in the window
`[andreevWindowLower m B S, andreevWindowLower m B S + 2 * B]`. -/
def andreevInWindow (b m r B : ℕ) (w : BitString (2 ^ b + b * m)) : Prop :=
  ∀ S ∈ andreevPrefixSubsets b r, ∀ τ : Bool,
    andreevWindowLower m B S ≤ andreevStairForm b m S τ w ∧
      andreevStairForm b m S τ w ≤ andreevWindowLower m B S + (2 * B : ℕ)

instance (b m r B : ℕ) (w : BitString (2 ^ b + b * m)) :
    Decidable (andreevInWindow b m r B w) := by
  unfold andreevInWindow; infer_instance

/-- On any input `w` satisfying `andreevInWindow b m r B w`, the top-gate weighted sum minus the
top-gate threshold equals `-andreevSubcubeScore b m r w`. -/
theorem sum_andreevWindowedTopWeightInt_sub_threshold_of_inWindow {b m r B : ℕ}
    {w : BitString (2 ^ b + b * m)} (hw : andreevInWindow b m r B w) :
    (∑ S ∈ andreevPrefixSubsets b r, ∑ τ : Bool, ∑ k : Fin (2 * B),
      andreevWindowedTopWeightInt b m B S τ k *
        (andreevWindowedBottomEvalInt b m B S τ k w).toNat) -
      andreevWindowedTopThresholdInt b m r B = -andreevSubcubeScore b m r w := by
  rw [andreevWindowedTopThresholdInt, andreevSubcubeScore, sub_neg_eq_add, ← sum_add_distrib,
    ← sum_neg_distrib]
  refine sum_congr rfl fun S hS => ?_
  rw [← sum_add_distrib, ← sum_andreevStairSign_mul_altLinear]
  refine sum_congr rfl fun τ _ => ?_
  simp only [andreevWindowedTopWeightInt, andreevWindowedBottomEvalInt_eq_decide, mul_assoc,
    ← mul_sum, ← sum_sub_mul_decide_le altLinear (hw S hS τ).1 (hw S hS τ).2]
  ring

/-- On any input `w` satisfying `andreevInWindow b m r B w`, `andreevWindowedCircuitEvalInt`
agrees with `andreevSubcubeEval b m r w`. -/
theorem andreevWindowedCircuitEvalInt_eq_subcubeEval_of_inWindow {b m r B : ℕ}
    {w : BitString (2 ^ b + b * m)} (hw : andreevInWindow b m r B w) :
    andreevWindowedCircuitEvalInt b m r B w = andreevSubcubeEval b m r w := by
  have := sum_andreevWindowedTopWeightInt_sub_threshold_of_inWindow hw
  rw [andreevWindowedCircuitEvalInt, andreevSubcubeEval, decide_eq_decide]; omega

/-- At `r = b`, on any input `w` satisfying `andreevInWindow b m b B w`,
`andreevWindowedCircuitEvalInt b m b B w` equals `andreev b m w`. -/
theorem andreevWindowedCircuitEvalInt_self_eq_andreev_of_inWindow {b m B : ℕ}
    {w : BitString (2 ^ b + b * m)} (hw : andreevInWindow b m b B w) :
    andreevWindowedCircuitEvalInt b m b B w = andreev b m w := by
  rw [andreevWindowedCircuitEvalInt_eq_subcubeEval_of_inWindow hw, andreevSubcubeEval_self]

/-! ### Explicit `WeightedThreshold` depth-two circuit `andreevWindowedCircuit` -/

/-- The `j`-th bottom gate of `andreevWindowedCircuit b m r B`. -/
noncomputable abbrev andreevWindowedBottomOp (b m r B : ℕ)
    (j : Fin (4 * #(andreevPrefixSubsets b r) * B)) : Op :=
  let idx := (andreevWindowedBottomEquiv b r B).symm j
  { arity := 2 ^ b + b * m
    weight := fun i => (andreevStairWeightInt b m idx.subset idx.staircase i : ℝ)
    threshold :=
      (andreevWindowedBottomThresholdInt b m B idx.subset idx.staircase idx.step : ℝ) }

/-- The top output gate of `andreevWindowedCircuit b m r B`. -/
noncomputable abbrev andreevWindowedTopOp (b m r B : ℕ) : Op where
  arity := 4 * #(andreevPrefixSubsets b r) * B
  weight := fun j =>
    let idx := (andreevWindowedBottomEquiv b r B).symm j
    (andreevWindowedTopWeightInt b m B idx.subset idx.staircase idx.step : ℝ)
  threshold := (andreevWindowedTopThresholdInt b m r B : ℝ)

/-- **Windowed depth-two weighted threshold circuit for Andreev's function**
`Boolean.andreev b m`, with `4 * #(andreevPrefixSubsets b r) * B` (`= 4 * 2 ^ r * B` for `r ≤ b`)
bottom gates and one top gate. -/
noncomputable def andreevWindowedCircuit (b m r B : ℕ) : Circuit signature (2 ^ b + b * m) 1 :=
  depthTwo (andreevWindowedTopOp b m r B) (andreevWindowedBottomOp b m r B) (fun _ => id)

/-- Evaluating `andreevWindowedBottomOp b m r B j` agrees with `andreevWindowedBottomEvalInt`. -/
theorem interpretation_andreevWindowedBottomOp (b m r B : ℕ)
    (j : Fin (4 * #(andreevPrefixSubsets b r) * B)) (w : BitString (2 ^ b + b * m)) :
    interpretation (andreevWindowedBottomOp b m r B j) w =
      let idx := (andreevWindowedBottomEquiv b r B).symm j
      andreevWindowedBottomEvalInt b m B idx.subset idx.staircase idx.step w := by
  simp only [interpretation, andreevWindowedBottomOp, andreevWindowedBottomEvalInt]
  exact decide_eq_decide.mpr (mod_cast Iff.rfl)

/-- Evaluating `andreevWindowedCircuit b m r B` agrees with `andreevWindowedCircuitEvalInt`. -/
theorem eval_andreevWindowedCircuit_eq_evalInt (b m r B : ℕ)
    (w : BitString (2 ^ b + b * m)) (o : Fin 1) :
    (andreevWindowedCircuit b m r B).eval interpretation w o =
      andreevWindowedCircuitEvalInt b m r B w := by
  simp only [andreevWindowedCircuit, eval_depthTwo, id, interpretation_andreevWindowedBottomOp]
  simp only [interpretation, andreevWindowedTopOp, andreevWindowedCircuitEvalInt]
  refine decide_eq_decide.mpr ?_
  rw [← (andreevWindowedBottomEquiv b r B).sum_comp]
  simp only [Equiv.symm_apply_apply,
    ← (AndreevWindowedBottomIndex.equivProd b r B).symm.sum_comp, Fintype.sum_prod_type]
  dsimp only [AndreevWindowedBottomIndex.equivProd, Equiv.coe_fn_symm_mk]
  conv_rhs => rw [← sum_coe_sort]
  exact_mod_cast Iff.rfl

/-- On any in-window input `w`, `andreevWindowedCircuit b m r B` evaluates to
`andreevSubcubeEval b m r w`. -/
theorem eval_andreevWindowedCircuit_eq_subcubeEval_of_inWindow {b m r B : ℕ}
    {w : BitString (2 ^ b + b * m)} (hw : andreevInWindow b m r B w) (o : Fin 1) :
    (andreevWindowedCircuit b m r B).eval interpretation w o = andreevSubcubeEval b m r w := by
  rw [eval_andreevWindowedCircuit_eq_evalInt,
    andreevWindowedCircuitEvalInt_eq_subcubeEval_of_inWindow hw]

/-- At `r = b`, on any in-window input `w`, `andreevWindowedCircuit b m b B` evaluates to
`andreev b m w`. -/
theorem eval_andreevWindowedCircuit_self_eq_andreev_of_inWindow {b m B : ℕ}
    {w : BitString (2 ^ b + b * m)} (hw : andreevInWindow b m b B w) (o : Fin 1) :
    (andreevWindowedCircuit b m b B).eval interpretation w o = andreev b m w := by
  rw [eval_andreevWindowedCircuit_eq_evalInt,
    andreevWindowedCircuitEvalInt_self_eq_andreev_of_inWindow hw]

/-- When `r ≤ b`, `andreevWindowedCircuit b m r B` has `4 * 2 ^ r * B + 1` gates. -/
theorem size_andreevWindowedCircuit {b r : ℕ} (hr : r ≤ b) (m B : ℕ) :
    (andreevWindowedCircuit b m r B).size = 4 * 2 ^ r * B + 1 := by
  simp [andreevWindowedCircuit, card_andreevPrefixSubsets hr]

/-- `andreevWindowedCircuit b m r B` has depth at most `2`. -/
theorem depth_andreevWindowedCircuit_le (b m r B : ℕ) :
    (andreevWindowedCircuit b m r B).depth ≤ 2 :=
  depth_depthTwo_le _ _ _

/-- When `r ≤ b`, the active wire count of `andreevWindowedCircuit b m r B` is at most
`(4 * 2 ^ r * B) * (2 ^ b + b * m + 1)`. -/
theorem wireCount_andreevWindowedCircuit_le {b r : ℕ} (hr : r ≤ b) (m B : ℕ) :
    (andreevWindowedCircuit b m r B).wireCount ≤ (4 * 2 ^ r * B) * (2 ^ b + b * m + 1) := by
  refine (wireCount_depthTwo_le _ _ _).trans ?_
  simp only [andreevWindowedTopOp, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    card_andreevPrefixSubsets hr]
  linarith

/-- Every bottom gate of `andreevWindowedCircuit b m r B` has real weights of absolute value at
most `2`. -/
theorem abs_weight_andreevWindowedBottomOp_le (b m r B : ℕ)
    (j : Fin (4 * #(andreevPrefixSubsets b r) * B)) (i : Fin (2 ^ b + b * m)) :
    |(andreevWindowedBottomOp b m r B j).weight i| ≤ 2 := by
  dsimp only [andreevWindowedBottomOp]
  exact_mod_cast abs_andreevStairWeightInt_le b m _ _ i

/-- Every integer top-gate weight in `andreevWindowedCircuit b m r B` has absolute value at most
`b * m + 2 * B + 1`. -/
theorem abs_andreevWindowedTopWeightInt_le (b m B : ℕ) (S : Finset (Fin b)) (τ : Bool)
    (k : Fin (2 * B)) :
    |andreevWindowedTopWeightInt b m B S τ k| ≤ b * m + 2 * B + 1 := by
  have hS : #S * m ≤ b * m :=
    Nat.mul_le_mul_right m ((card_le_univ S).trans_eq (Fintype.card_fin b))
  have hdiv : 2 * ((#S * m) / 2) ≤ #S * m := Nat.mul_div_le (#S * m) 2
  have hk : (k : ℕ) < 2 * B := k.isLt
  have hsign : |andreevStairSign b τ| = 1 := by cases τ <;> simp [andreevStairSign]
  rw [andreevWindowedTopWeightInt, abs_mul, hsign, one_mul, altLinear_add_one_sub, abs_mul,
    Int.abs_negOnePow, one_mul, andreevWindowLower, andreevWindowCenter]
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- The top gate of `andreevWindowedCircuit b m r B` has real weights of absolute value at most
`b * m + 2 * B + 1`. -/
theorem abs_weight_andreevWindowedTopOp_le (b m r B : ℕ)
    (j : Fin (4 * #(andreevPrefixSubsets b r) * B)) :
    |(andreevWindowedTopOp b m r B).weight j| ≤ b * m + 2 * B + 1 := by
  dsimp only [andreevWindowedTopOp]
  exact_mod_cast abs_andreevWindowedTopWeightInt_le b m B _ _ _

/-! ### Hoeffding concentration bounds -/

/-- The `2 ^ b` truth-table coordinates of `BitString (2 ^ b + b * m)`. -/
private def andreevTableSupport (b m : ℕ) : Finset (Fin (2 ^ b + b * m)) :=
  univ.map ⟨andreevTableIndex b m, andreevTableIndex_injective b m⟩

private theorem card_andreevTableSupport (b m : ℕ) : #(andreevTableSupport b m) = 2 ^ b := by
  simp [andreevTableSupport]

/-- The `#S * m` block coordinates in `BitString (2 ^ b + b * m)` belonging to blocks `j ∈ S`. -/
private def andreevBlockSupport {b : ℕ} (m : ℕ) (S : Finset (Fin b)) :
    Finset (Fin (2 ^ b + b * m)) :=
  (S ×ˢ (univ : Finset (Fin m))).map
    ⟨fun p => andreevBlockVar b m p.1 p.2, fun p q hpq => by
      simpa [andreevBlockVar, Fin.natAdd_inj] using hpq⟩

private theorem card_andreevBlockSupport {b : ℕ} (m : ℕ) (S : Finset (Fin b)) :
    #(andreevBlockSupport m S) = #S * m := by
  simp [andreevBlockSupport]

/-- As a real number, `andreevBlockSum b m S w` is the number of true coordinates of `w` in
`andreevBlockSupport m S`. -/
private theorem cast_andreevBlockSum_eq_card_filter (b m : ℕ) (S : Finset (Fin b))
    (w : BitString (2 ^ b + b * m)) :
    (andreevBlockSum b m S w : ℝ) =
      (#{i ∈ andreevBlockSupport m S | w i = true} : ℝ) := by
  rw [andreevBlockSupport, card_filter, sum_map, sum_product]
  simp only [andreevBlockSum, Int.cast_sum, Int.cast_natCast, Nat.cast_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
  cases w (andreevBlockVar b m j t) <;> simp

/-- **Hoeffding tail bound for `andreevBlockSum`**: at most a
`2 * exp (-(2 * t ^ 2 / (#S * m)))` fraction of inputs `w` have `|t_S(w) - #S * m / 2| ≥ t`. -/
theorem card_filter_le_abs_andreevBlockSum_sub_half (b m : ℕ) (S : Finset (Fin b))
    {t : ℝ} (ht : 0 ≤ t) :
    (#{w : BitString (2 ^ b + b * m) |
      t ≤ |(andreevBlockSum b m S w : ℝ) - (#S * m : ℝ) / 2|} : ℝ) ≤
      2 * 2 ^ (2 ^ b + b * m) * exp (-(2 * t ^ 2 / (#S * m))) := by
  simpa [cast_andreevBlockSum_eq_card_filter, card_andreevBlockSupport, Fintype.card_fin,
    Nat.cast_mul] using
    Cslib.BitString.card_filter_le_abs_card_filter_sub_half_le (andreevBlockSupport m S) ht

/-- Uniform Hoeffding tail bound for `andreevBlockSum` with denominator `b * m` in the exponent,
valid for all `S : Finset (Fin b)` (including `S = ∅` or `m = 0`). -/
theorem card_filter_le_abs_andreevBlockSum_sub_half_bm (b m : ℕ) (S : Finset (Fin b))
    {t : ℝ} (ht : 0 ≤ t) :
    (#{w : BitString (2 ^ b + b * m) |
      t ≤ |(andreevBlockSum b m S w : ℝ) - (#S * m : ℝ) / 2|} : ℝ) ≤
      2 * 2 ^ (2 ^ b + b * m) * exp (-(2 * t ^ 2 / (b * m : ℝ))) := by
  rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ (#S * m : ℝ)) with hSm | hSm_pos
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [sq, mul_zero, zero_div, neg_zero, exp_zero, mul_one]
      exact_mod_cast ((card_le_univ _).trans_eq BitString.card).trans
        (Nat.le_mul_of_pos_left _ two_pos)
    · have hempty : andreevBlockSupport m S = ∅ :=
        card_eq_zero.mp ((card_andreevBlockSupport m S).trans (mod_cast hSm.symm))
      have hempty_filter : #{w : BitString (2 ^ b + b * m) |
          t ≤ |(andreevBlockSum b m S w : ℝ) - (#S * m : ℝ) / 2|} = 0 :=
        card_eq_zero.mpr <| filter_eq_empty_iff.mpr fun _ _ => by
          simp [cast_andreevBlockSum_eq_card_filter, hempty, ← hSm, not_le.mpr ht_pos]
      rw [hempty_filter, Nat.cast_zero]; positivity
  · refine (card_filter_le_abs_andreevBlockSum_sub_half b m S ht).trans <|
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg_iff.mpr <|
        div_le_div_of_nonneg_left (by positivity) hSm_pos ?_)) (by positivity)
    exact_mod_cast Nat.mul_le_mul_right m ((card_le_univ S).trans_eq (Fintype.card_fin b))

private def andreevFlipTableFun (b m : ℕ) (S : Finset (Fin b))
    (w : BitString (2 ^ b + b * m)) : BitString (2 ^ b + b * m) :=
  Fin.addCases
    (fun idx => xor (w (andreevTableIndex b m idx))
      (parityOn S ((BitString.equivFin b).symm idx)))
    (fun u => w (Fin.natAdd (2 ^ b) u))

private theorem andreevFlipTableFun_involutive (b m : ℕ) (S : Finset (Fin b)) :
    Function.Involutive (andreevFlipTableFun b m S) := fun w => by
  funext i
  refine Fin.addCases (fun idx => ?_) (fun u => ?_) i <;>
    simp [andreevFlipTableFun, andreevTableIndex]

/-- Measure-preserving involution on `BitString (2 ^ b + b * m)` that XORs each truth-table bit
`c` with `parityOn S c` and leaves all block variables unchanged. -/
private def andreevFlipTable (b m : ℕ) (S : Finset (Fin b)) :
    Equiv.Perm (BitString (2 ^ b + b * m)) :=
  (andreevFlipTableFun_involutive b m S).toPerm

/-- Applying `andreevFlipTable b m S` turns `andreevTableScore b m S` into the unweighted
truth-table discrepancy `2 ^ b - 2 * #{i ∈ andreevTableSupport b m | w i = true}`. -/
private theorem cast_andreevTableScore_flipTable (b m : ℕ) (S : Finset (Fin b))
    (w : BitString (2 ^ b + b * m)) :
    (andreevTableScore b m S (andreevFlipTable b m S w) : ℝ) =
      -2 * ((#{i ∈ andreevTableSupport b m | w i = true} : ℝ) - (2 ^ b : ℝ) / 2) := by
  have hxor (p v : Bool) :
      ((-1 : ℝ) ^ p.toNat) * (1 - 2 * ((xor v p).toNat : ℝ)) = 1 - 2 * (v.toNat : ℝ) := by
    cases p <;> cases v <;> norm_num
  have hscore : (andreevTableScore b m S (andreevFlipTable b m S w) : ℝ) =
      ∑ c : BitString b,
        (1 - 2 * ((andreevTable b m w c).toNat : ℝ)) := by
    simp only [andreevTableScore, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_one,
      Int.cast_ofNat, Int.cast_natCast]
    refine sum_congr rfl fun c _ => ?_
    simpa [chi_eq_neg_one_pow_parityOn, andreevFlipTable, andreevFlipTableFun, andreevTable,
      andreevTableIndex] using hxor (parityOn S c) (andreevTable b m w c)
  have hcard : (#{i ∈ andreevTableSupport b m | w i = true} : ℝ) =
      ∑ c : BitString b, ((andreevTable b m w c).toNat : ℝ) := by
    rw [andreevTableSupport, card_filter, sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.cast_sum, ← (BitString.equivFin b).sum_comp]
    exact sum_congr rfl fun c _ => by
      cases h : w (andreevTableIndex b m (BitString.equivFin b c)) <;> simp [andreevTable, h]
  rw [hscore, hcard, sum_sub_distrib, ← mul_sum]
  simp only [sum_const, card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- **Hoeffding tail bound for `andreevTableScore`**: at most a
`2 * exp (-(2 * t ^ 2 / 2 ^ b))` fraction of inputs `w` have `|X_S(w)| ≥ 2 * t`. -/
theorem card_filter_le_abs_andreevTableScore (b m : ℕ) (S : Finset (Fin b))
    {t : ℝ} (ht : 0 ≤ t) :
    (#{w : BitString (2 ^ b + b * m) | 2 * t ≤ |(andreevTableScore b m S w : ℝ)|} : ℝ) ≤
      2 * 2 ^ (2 ^ b + b * m) * exp (-(2 * t ^ 2 / (2 ^ b : ℝ))) := by
  have hbij : #{w : BitString (2 ^ b + b * m) | 2 * t ≤ |(andreevTableScore b m S w : ℝ)|} =
      #{w : BitString (2 ^ b + b * m) |
        t ≤ |(#{i ∈ andreevTableSupport b m | w i = true} : ℝ) -
          #(andreevTableSupport b m) / 2|} := by
    rw [card_filter, card_filter, ← Equiv.sum_comp (andreevFlipTable b m S)]
    refine sum_congr rfl fun w _ => if_congr ?_ rfl rfl
    rw [cast_andreevTableScore_flipTable, abs_mul, abs_neg, abs_of_nonneg zero_le_two,
      card_andreevTableSupport, Nat.cast_pow, Nat.cast_ofNat]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  rw [hbij]
  simpa [card_andreevTableSupport, Fintype.card_fin] using
    Cslib.BitString.card_filter_le_abs_card_filter_sub_half_le (andreevTableSupport b m) ht

end Cslib.Circuits.Boolean.WeightedThreshold

end

/-! ## Subcube correlation and average-case windowed circuit bounds -/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open BitString Finset Real

/-! ### Subcube Fourier projection -/

/-- The subcube of truth-table indices `c : BitString b` agreeing with `p : BitString b` on the
first `r` coordinates (`andreevPrefixCoords b r`). -/
def andreevSubcube (b r : ℕ) (p : BitString b) : Finset (BitString b) :=
  univ.filter fun c : BitString b => ∀ j ∈ andreevPrefixCoords b r, c j = p j

@[simp]
theorem mem_andreevSubcube {b r : ℕ} {p c : BitString b} :
    c ∈ andreevSubcube b r p ↔ ∀ j ∈ andreevPrefixCoords b r, c j = p j := by simp [andreevSubcube]

theorem self_mem_andreevSubcube (b r : ℕ) (p : BitString b) :
    p ∈ andreevSubcube b r p := by simp

/-- Embedding `BitString (b - r)` into `BitString b` by fixing the first `r` coordinates to `p`. -/
private def andreevSubcubeEmbedding {b r : ℕ} (hr : r ≤ b) (p : BitString b) :
    BitString (b - r) ↪ BitString b where
  toFun z j := if h : j.val < r then p j else z ⟨j.val - r, by omega⟩
  inj' z₁ z₂ h := by
    funext k; have hk := congrFun h ⟨r + k.val, by omega⟩
    simpa [show ¬ (r + k.val < r) by omega] using hk

/-- When `r ≤ b`, `andreevSubcube b r p` has cardinality `2 ^ (b - r)`. -/
theorem card_andreevSubcube {b r : ℕ} (hr : r ≤ b) (p : BitString b) :
    #(andreevSubcube b r p) = 2 ^ (b - r) := by
  have hmap : andreevSubcube b r p =
      (univ : Finset (BitString (b - r))).map (andreevSubcubeEmbedding hr p) := by
    ext c; simp only [mem_andreevSubcube, mem_andreevPrefixCoords, mem_map, mem_univ, true_and]
    refine ⟨fun hc => ⟨fun k => c ⟨r + k.val, by omega⟩, ?_⟩, ?_⟩
    · funext j
      change dite (j.val < r) (fun _ => p j) _ = c j
      split_ifs with hj
      · exact (hc j hj).symm
      · exact congrArg c (Fin.ext (by dsimp; omega))
    · rintro ⟨z, rfl⟩ j hj
      exact dite_eq_left hj
  rw [hmap, card_map, card_univ, BitString.card]

/-- Summing `chi ℤ S c * chi ℤ S p` over `S ∈ andreevPrefixSubsets b r` detects membership in
`andreevSubcube b r p`. -/
theorem sum_chi_mul_chi_prefixSubsets (b r : ℕ) (c p : BitString b) :
    ∑ S ∈ andreevPrefixSubsets b r, chi ℤ S c * chi ℤ S p =
      if c ∈ andreevSubcube b r p then (2 : ℤ) ^ #(andreevPrefixCoords b r) else 0 := by
  simpa [andreevPrefixSubsets, mem_andreevSubcube] using
    sum_powerset_chi_mul_chi (R := ℤ) (andreevPrefixCoords b r) c p

/-- **Subcube Fourier projection**: `andreevSubcubeScore b m r w` equals
`2 ^ #(andreevPrefixCoords b r)` times the sum of `1 - 2 * x_c(w)` over
`c ∈ andreevSubcube b r (andreevParities b m w)`. -/
theorem andreevSubcubeScore_eq_two_pow_mul_sum (b m r : ℕ) (w : BitString (2 ^ b + b * m)) :
    andreevSubcubeScore b m r w =
      (2 : ℤ) ^ #(andreevPrefixCoords b r) *
        ∑ c ∈ andreevSubcube b r (andreevParities b m w),
          (1 - 2 * ((andreevTable b m w c).toNat : ℤ)) := by
  calc andreevSubcubeScore b m r w
      = ∑ c : BitString b,
          (∑ S ∈ andreevPrefixSubsets b r, chi ℤ S c * chi ℤ S (andreevParities b m w)) *
            (1 - 2 * ((andreevTable b m w c).toNat : ℤ)) := by
        sum_ring [andreevSubcubeScore, andreevTableScore]
    _ = (2 : ℤ) ^ #(andreevPrefixCoords b r) *
          ∑ c ∈ andreevSubcube b r (andreevParities b m w),
            (1 - 2 * ((andreevTable b m w c).toNat : ℤ)) := by
        simp_rw [sum_chi_mul_chi_prefixSubsets, ite_mul, zero_mul, ← sum_filter,
          filter_mem_eq_inter, univ_inter, mul_sum]

/-- `andreevSubcubeEval b m r w` is the majority predicate on
`andreevSubcube b r (andreevParities b m w)`. -/
theorem andreevSubcubeEval_eq_decide (b m r : ℕ) (w : BitString (2 ^ b + b * m)) :
    andreevSubcubeEval b m r w =
      decide ((∑ c ∈ andreevSubcube b r (andreevParities b m w),
        (1 - 2 * ((andreevTable b m w c).toNat : ℤ))) ≤ 0) := by
  rw [andreevSubcubeEval, andreevSubcubeScore_eq_two_pow_mul_sum]
  have hpos : (0 : ℤ) < (2 : ℤ) ^ #(andreevPrefixCoords b r) := by positivity
  exact decide_eq_decide.mpr
    ⟨fun h => nonpos_of_mul_nonpos_right h hpos, fun h => mul_nonpos_of_nonneg_of_nonpos hpos.le h⟩

/-! ### Combinatorial subcube majority correlation and central binomial lower bound -/

/-- For any subset `R : Finset ι` on a finite type `ι` and any `k : ℕ`, the number of Boolean
vectors `w : ι → Bool` with `#{i ∈ R | w i = true} = k` is
`2 ^ (Fintype.card ι - #R) * (#R).choose k`. -/
theorem card_filter_card_filter_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Finset ι) (k : ℕ) :
    #{w : ι → Bool | #{i ∈ R | w i = true} = k} =
      2 ^ (Fintype.card ι - #R) * (#R).choose k := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ R) (fun _ => Bool)
  have hwt (w : ι → Bool) : #{i ∈ R | w i = true} = weight (e w).1 := by
    rw [weight, card_filter, card_filter,
      ← Finset.sum_coe_sort R (fun i => if w i = true then 1 else 0)]; rfl
  have hbij : #{w : ι → Bool | #{i ∈ R | w i = true} = k} =
      #(({u : {i // i ∈ R} → Bool | weight u = k} : Finset _) ×ˢ
        (univ : Finset ({i // i ∉ R} → Bool))) :=
    card_equiv e fun w => by simp [hwt]
  rw [hbij, card_product, card_filter_weight_eq, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_coe, mul_comm]

/-- For any subset `R : Finset ι`, coordinate `i₀ ∉ R`, and threshold `K ≥ 1`, pairing each
`w : ι → Bool` with `Function.update w i₀ (!w i₀)` proves
`2 * #{w | decide (K ≤ (w i₀).toNat + #{i ∈ R | w i = true}) = w i₀} =
  2 ^ |ι| + 2 ^ (|ι| - #R) * (#R).choose (K - 1)`. -/
theorem two_mul_card_filter_decide_le_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Finset ι) {i₀ : ι} (hi₀ : i₀ ∉ R) {K : ℕ} (hK : 1 ≤ K) :
    2 * #{w : ι → Bool | decide (K ≤ (w i₀).toNat + #{i ∈ R | w i = true}) = w i₀} =
      2 ^ Fintype.card ι + 2 ^ (Fintype.card ι - #R) * (#R).choose (K - 1) := by
  let flip : Equiv.Perm (ι → Bool) :=
    { toFun := fun w => Function.update w i₀ (!w i₀)
      invFun := fun w => Function.update w i₀ (!w i₀)
      left_inv := fun w => by funext i; by_cases h : i = i₀ <;> simp [h]
      right_inv := fun w => by funext i; by_cases h : i = i₀ <;> simp [h] }
  have hR_flip (w : ι → Bool) : #{i ∈ R | flip w i = true} = #{i ∈ R | w i = true} := by
    congr 1; ext i; simp only [mem_filter, and_congr_right_iff]; intro hi
    simp [flip, show i ≠ i₀ from fun h => hi₀ (h ▸ hi)]
  let P : (ι → Bool) → Prop := fun w =>
    decide (K ≤ (w i₀).toNat + #{i ∈ R | w i = true}) = w i₀
  have hpair (w : ι → Bool) :
      (if P w then 1 else 0) + (if P (flip w) then 1 else 0) =
        1 + (if #{i ∈ R | w i = true} = K - 1 then 1 else 0) := by
    dsimp only [P]; rw [hR_flip, show flip w i₀ = !w i₀ by simp [flip]]
    set s := #{i ∈ R | w i = true}
    cases hw : w i₀ <;>
      simp only [Bool.toNat_false, Bool.toNat_true, zero_add, Bool.not_false, Bool.not_true,
        decide_eq_true_eq, decide_eq_false_iff_not, not_le] <;>
      split_ifs <;> omega
  have hsum := sum_congr (s₁ := (univ : Finset (ι → Bool))) rfl fun w _ => hpair w
  rwa [sum_add_distrib, Equiv.sum_comp flip (fun w => if P w then 1 else 0), ← two_mul,
    ← card_filter, sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    smul_eq_mul, mul_one, ← card_filter, card_filter_card_filter_eq] at hsum

/-- Recurrence `(K + 1) * (2 * K + 1).choose K = 2 * (2 * K + 1) * (2 * K - 1).choose (K - 1)`
for `1 ≤ K`. -/
private theorem succ_mul_choose_two_mul_add_one {K : ℕ} (hK : 1 ≤ K) :
    (K + 1) * (2 * K + 1).choose K = 2 * (2 * K + 1) * (2 * K - 1).choose (K - 1) := by
  have h1 := Nat.add_one_mul_choose_eq (2 * K - 1) (K - 1)
  rw [Nat.sub_add_cancel hK, Nat.sub_add_cancel (by omega : 1 ≤ 2 * K)] at h1
  have h2 : (2 * K).choose K = 2 * (2 * K - 1).choose (K - 1) := by nlinarith
  rw [mul_comm, ← Nat.choose_symm_of_eq_add (by omega : 2 * K + 1 = K + 1 + K),
    ← Nat.add_one_mul_choose_eq (2 * K) K, h2]
  ring

/-- **Central binomial lower bound**: for all `K ≥ 1`,
`(2 ^ (2 * K - 1)) ^ 2 ≤ 4 * K * ((2 * K - 1).choose (K - 1)) ^ 2`. -/
theorem pow_two_mul_sub_one_sq_le {K : ℕ} (hK : 1 ≤ K) :
    (2 ^ (2 * K - 1)) ^ 2 ≤ 4 * K * ((2 * K - 1).choose (K - 1)) ^ 2 := by
  induction K, hK using Nat.le_induction with
  | base => decide
  | succ K hK ih =>
    have hrec := succ_mul_choose_two_mul_add_one hK
    rw [show 2 * (K + 1) - 1 = (2 * K - 1) + 2 by omega, pow_add]
    set C' := ((2 * K - 1) + 2).choose (K + 1 - 1)
    have hrec' : (K + 1) * C' = 2 * (2 * K + 1) * (2 * K - 1).choose (K - 1) := by
      simpa [C', show (2 * K - 1) + 2 = 2 * K + 1 by omega] using hrec
    refine Nat.le_of_mul_le_mul_left (c := (K + 1) ^ 2) ?_ (by positivity)
    calc (K + 1) ^ 2 * (2 ^ (2 * K - 1) * 2 ^ 2) ^ 2
        = 16 * (K + 1) ^ 2 * (2 ^ (2 * K - 1)) ^ 2 := by ring
      _ ≤ 16 * (K + 1) ^ 2 * (4 * K * ((2 * K - 1).choose (K - 1)) ^ 2) :=
          Nat.mul_le_mul_left _ ih
      _ ≤ 4 * (K + 1) * (2 * (2 * K + 1) * (2 * K - 1).choose (K - 1)) ^ 2 := by nlinarith
      _ = (K + 1) ^ 2 * (4 * (K + 1) * C' ^ 2) := by rw [← hrec']; ring

/-! ### Exact correlation of `andreevSubcubeEval` with `andreev` -/

/-- Underlying map of `andreevShiftTable b m`: shifts each truth-table index `c : BitString b` by
`andreevParities b m w` (coordinatewise XOR) and leaves all block bits unchanged. -/
def andreevShiftTableFun (b m : ℕ) (w : BitString (2 ^ b + b * m)) : BitString (2 ^ b + b * m) :=
  andreevTranslateTableFun b m (andreevParities b m w) false w

@[simp]
theorem andreevShiftTableFun_tableIndex (b m : ℕ) (w : BitString (2 ^ b + b * m))
    (idx : Fin (2 ^ b)) :
    andreevShiftTableFun b m w (andreevTableIndex b m idx) = w (andreevTableIndex b m
      (BitString.equivFin b ((BitString.equivFin b).symm idx + andreevParities b m w))) := by
  simp [andreevShiftTableFun, andreevTableIndex]

/-- At addresses, `andreevShiftTableFun b m w` reads the table of `w` shifted by its block
parities. -/
theorem andreevTable_shiftTableFun (b m : ℕ) (w : BitString (2 ^ b + b * m)) (c : BitString b) :
    andreevTable b m (andreevShiftTableFun b m w) c =
      andreevTable b m w (c + andreevParities b m w) := by
  rw [andreevTable, andreevShiftTableFun_tableIndex, Equiv.symm_apply_apply]; rfl

@[simp]
theorem andreevParities_shiftTableFun (b m : ℕ) (w : BitString (2 ^ b + b * m)) :
    andreevParities b m (andreevShiftTableFun b m w) = andreevParities b m w := by
  funext j; simp [andreevShiftTableFun, andreevParities, andreevBlockVar]

theorem andreevShiftTableFun_involutive (b m : ℕ) :
    Function.Involutive (andreevShiftTableFun b m) := fun w => by
  funext i; refine Fin.addCases (fun idx => ?_) (fun u => by simp [andreevShiftTableFun]) i
  change andreevShiftTableFun b m (andreevShiftTableFun b m w) (andreevTableIndex b m idx) =
    w (andreevTableIndex b m idx)
  rw [andreevShiftTableFun_tableIndex, andreevParities_shiftTableFun,
    andreevShiftTableFun_tableIndex, Equiv.symm_apply_apply,
    show (BitString.equivFin b).symm idx + andreevParities b m w + andreevParities b m w =
      (BitString.equivFin b).symm idx by funext j; simp [Bool.add_eq_xor],
    Equiv.apply_symm_apply]

/-- Measure-preserving involution on `BitString (2 ^ b + b * m)` shifting each truth-table index
`c : BitString b` by `andreevParities b m w` (coordinatewise XOR) and leaving all block bits
unchanged. -/
def andreevShiftTable (b m : ℕ) : Equiv.Perm (BitString (2 ^ b + b * m)) :=
  (andreevShiftTableFun_involutive b m).toPerm

@[simp]
theorem andreevShiftTable_apply (b m : ℕ) (w : BitString (2 ^ b + b * m)) :
    andreevShiftTable b m w = andreevShiftTableFun b m w := rfl

/-- The truth-table coordinate `i₀` corresponding to `0 : BitString b`. -/
private def andreevZeroTableCoord (b m : ℕ) : Fin (2 ^ b + b * m) :=
  andreevTableIndex b m (BitString.equivFin b 0)

/-- The punctured subcube support `(andreevSubcube b r 0).erase 0` mapped into truth-table
coordinates in `Fin (2 ^ b + b * m)`. -/
private def andreevZeroPuncturedSupport (b m r : ℕ) : Finset (Fin (2 ^ b + b * m)) :=
  ((andreevSubcube b r 0).erase 0).map ⟨fun c => andreevTableIndex b m (BitString.equivFin b c),
    (andreevTableIndex_injective b m).comp (BitString.equivFin b).injective⟩

private theorem andreevZeroTableCoord_notMem_puncturedSupport (b m r : ℕ) :
    andreevZeroTableCoord b m ∉ andreevZeroPuncturedSupport b m r := by
  simp [andreevZeroTableCoord, andreevZeroPuncturedSupport]

private theorem card_andreevZeroPuncturedSupport {b r : ℕ} (hr : r ≤ b) (m : ℕ) :
    #(andreevZeroPuncturedSupport b m r) = 2 ^ (b - r) - 1 := by
  rw [andreevZeroPuncturedSupport, card_map, card_erase_of_mem (self_mem_andreevSubcube b r 0),
    card_andreevSubcube hr]

/-- Under `andreevShiftTable b m`, `andreev b m` evaluates to `w (andreevZeroTableCoord b m)`. -/
private theorem andreev_shiftTable (b m : ℕ) (w : BitString (2 ^ b + b * m)) :
    andreev b m (andreevShiftTable b m w) = w (andreevZeroTableCoord b m) := by
  rw [andreev_eq_table_parities, andreevShiftTable_apply, andreevParities_shiftTableFun,
    andreevTable_shiftTableFun,
    show andreevParities b m w + andreevParities b m w = (0 : BitString b) by
      funext j; simp [Bool.add_eq_xor, Bool.zero_eq_false]]
  rfl

/-- Under `andreevShiftTable b m`, `andreevSubcubeEval b m r` for `r < b` reduces to the majority
vote over `insert (andreevZeroTableCoord b m) (andreevZeroPuncturedSupport b m r)`. -/
private theorem andreevSubcubeEval_shiftTable {b r : ℕ} (hr : r < b) (m : ℕ)
    (w : BitString (2 ^ b + b * m)) :
    andreevSubcubeEval b m r (andreevShiftTable b m w) =
      decide (2 ^ (b - r - 1) ≤ (w (andreevZeroTableCoord b m)).toNat +
        #{i ∈ andreevZeroPuncturedSupport b m r | w i = true}) := by
  rw [andreevSubcubeEval_eq_decide, andreevShiftTable_apply, andreevParities_shiftTableFun]
  let p := andreevParities b m w
  have hcancel (c : BitString b) : c + p + p = c := funext fun j => by simp [Bool.add_eq_xor]
  have hmap : andreevSubcube b r p =
      (andreevSubcube b r 0).map ⟨fun c => c + p, add_left_injective p⟩ := by
    ext c
    simp only [mem_andreevSubcube, mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun hc => ⟨c + p, fun j hj => by simp [Bool.add_eq_xor, Bool.zero_eq_false, hc j hj],
        hcancel c⟩,
      fun ⟨d, hd, hdp⟩ j hj => hdp ▸ by simp [Bool.add_eq_xor, Bool.zero_eq_false, hd j hj]⟩
  have hones : (∑ c ∈ (andreevSubcube b r 0).erase 0, ((andreevTable b m w c).toNat : ℤ)) =
      (#{i ∈ andreevZeroPuncturedSupport b m r | w i = true} : ℤ) := by
    rw [andreevZeroPuncturedSupport, card_filter, sum_map, Nat.cast_sum]
    refine sum_congr rfl fun c _ => ?_
    simp only [Function.Embedding.coeFn_mk, andreevTable]
    cases w (andreevTableIndex b m (BitString.equivFin b c)) <;> simp
  rw [hmap, sum_map, sum_congr rfl fun c _ => by
      simp only [Function.Embedding.coeFn_mk, andreevTable_shiftTableFun]
      rw [hcancel],
    ← add_sum_erase _ _ (self_mem_andreevSubcube b r 0), sum_sub_distrib, ← mul_sum, sum_const,
    card_erase_of_mem (self_mem_andreevSubcube b r 0), card_andreevSubcube hr.le, nsmul_one,
    Nat.cast_sub Nat.one_le_two_pow, Nat.cast_one, hones,
    show andreevTable b m w 0 = w (andreevZeroTableCoord b m) from rfl]
  have h2pow : 2 ^ (b - r) = 2 * 2 ^ (b - r - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ b - r)]
  have hpos : 1 ≤ 2 ^ (b - r) := Nat.one_le_two_pow
  exact decide_eq_decide.mpr ⟨by omega, by omega⟩

/-- **Exact correlation of the subcube majority predictor `andreevSubcubeEval` with `andreev`**:
for all `r < b` and `m : ℕ`,
`2 * #{w | andreevSubcubeEval b m r w = andreev b m w} =
  2 ^ (2 ^ b + b * m) +
    2 ^ (2 ^ b + b * m - (2 ^ (b - r) - 1)) * (2 ^ (b - r) - 1).choose (2 ^ (b - r - 1) - 1)`. -/
theorem two_mul_card_andreevSubcubeEval_eq_andreev {b r : ℕ} (hr : r < b) (m : ℕ) :
    2 * #{w : BitString (2 ^ b + b * m) | andreevSubcubeEval b m r w = andreev b m w} =
      2 ^ (2 ^ b + b * m) + 2 ^ (2 ^ b + b * m - (2 ^ (b - r) - 1)) *
        (2 ^ (b - r) - 1).choose (2 ^ (b - r - 1) - 1) := by
  rw [card_filter, ← Equiv.sum_comp (andreevShiftTable b m)]
  simp only [andreevSubcubeEval_shiftTable hr, andreev_shiftTable, ← card_filter]
  simpa [Fintype.card_fin, card_andreevZeroPuncturedSupport hr.le] using
    two_mul_card_filter_decide_le_eq (andreevZeroPuncturedSupport b m r)
      (andreevZeroTableCoord_notMem_puncturedSupport b m r)
      (Nat.one_le_two_pow : 1 ≤ 2 ^ (b - r - 1))

/-- `two_mul_card_andreevSubcubeEval_eq_andreev` over `ℝ`. -/
private theorem cast_two_mul_card_andreevSubcubeEval_eq_andreev {b r : ℕ} (hr : r < b) (m : ℕ) :
    (2 * (#{w : BitString (2 ^ b + b * m) |
      andreevSubcubeEval b m r w = andreev b m w} : ℝ)) =
      (2 ^ (2 ^ b + b * m) : ℝ) + (2 ^ (2 ^ b + b * m - (2 ^ (b - r) - 1)) : ℝ) *
        ((2 ^ (b - r) - 1).choose (2 ^ (b - r - 1) - 1) : ℝ) := by
  exact_mod_cast two_mul_card_andreevSubcubeEval_eq_andreev hr m

/-! ### Hoeffding window union bound and average-case circuit upper bounds -/

/-- The window center `⌊|S| m / 2⌋` lies within `1 / 2` below `|S| m / 2`. -/
theorem sub_andreevWindowCenter_mem_Icc {b : ℕ} (m : ℕ) (S : Finset (Fin b)) :
    0 ≤ (#S * m : ℝ) / 2 - andreevWindowCenter m S ∧
      (#S * m : ℝ) / 2 - andreevWindowCenter m S ≤ 1 / 2 := by
  have h1 : 2 * (((#S * m) / 2 : ℕ) : ℝ) ≤ #S * m := by exact_mod_cast Nat.mul_div_le (#S * m) 2
  have h2 : (#S * m : ℝ) ≤ 2 * (((#S * m) / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show #S * m ≤ 2 * ((#S * m) / 2) + 1 by omega)
  simp only [andreevWindowCenter, Int.cast_natCast]
  constructor <;> linarith

/-- If `|X_S(w)| < 2 * t` and `|t_S(w) - #S * m / 2| < t` with `3 * t + 1 / 2 ≤ B`, then both
staircase forms `andreevStairForm b m S τ w` (`X_S(w) + t_S(w)` and `t_S(w)`) lie in
`[andreevWindowLower m B S, andreevWindowLower m B S + 2 * B]`. -/
theorem mem_window_of_tableScore_and_blockSum_lt {b m B : ℕ} {S : Finset (Fin b)}
    {w : BitString (2 ^ b + b * m)} {t : ℝ} (hB : 3 * t + 1 / 2 ≤ (B : ℝ))
    (hX : |(andreevTableScore b m S w : ℝ)| < 2 * t)
    (ht : |(andreevBlockSum b m S w : ℝ) - (#S * m : ℝ) / 2| < t) (τ : Bool) :
    andreevWindowLower m B S ≤ andreevStairForm b m S τ w ∧
      andreevStairForm b m S τ w ≤ andreevWindowLower m B S + (2 * B : ℕ) := by
  have hfloor := sub_andreevWindowCenter_mem_Icc m S
  simp only [andreevWindowCenter, Int.cast_natCast] at hfloor
  rw [abs_lt] at hX ht
  rw [← Int.cast_le (R := ℝ), ← Int.cast_le (R := ℝ)]
  cases τ <;>
    simp only [andreevWindowLower, andreevWindowCenter, andreevStairForm, ↓reduceIte,
      Bool.false_eq_true, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat] <;>
    constructor <;> linarith

/-- **Hoeffding union bound on out-of-window inputs**: for any `t ≥ 0` with `3 * t + 1 / 2 ≤ B`,
at most `#(andreevPrefixSubsets b r) * 2 * 2 ^ (2 ^ b + b * m) *
(exp (-(2 * t ^ 2 / 2 ^ b)) + exp (-(2 * t ^ 2 / (b * m))))` inputs `w` violate
`andreevInWindow b m r B w`. -/
theorem card_not_andreevInWindow_le (b m r B : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hB : 3 * t + 1 / 2 ≤ (B : ℝ)) :
    (#{w : BitString (2 ^ b + b * m) | ¬ andreevInWindow b m r B w} : ℝ) ≤
      #(andreevPrefixSubsets b r) * (2 * 2 ^ (2 ^ b + b * m)) *
        (exp (-(2 * t ^ 2 / (2 ^ b : ℝ))) + exp (-(2 * t ^ 2 / (b * m : ℝ)))) := by
  have hsub : ({w : BitString (2 ^ b + b * m) | ¬ andreevInWindow b m r B w} : Finset _) ⊆
      (andreevPrefixSubsets b r).biUnion fun S =>
        ({w : BitString (2 ^ b + b * m) | 2 * t ≤ |(andreevTableScore b m S w : ℝ)|} : Finset _) ∪
          ({w : BitString (2 ^ b + b * m) |
            t ≤ |(andreevBlockSum b m S w : ℝ) - (#S * m : ℝ) / 2|} : Finset _) := by
    intro w hw; simp only [mem_filter, mem_univ, true_and, andreevInWindow, not_forall] at hw
    rcases hw with ⟨S, hS, τ, hnot⟩
    rw [mem_biUnion]; refine ⟨S, hS, ?_⟩; simp only [mem_union, mem_filter, mem_univ, true_and]
    by_contra! hboth; exact hnot (mem_window_of_tableScore_and_blockSum_lt hB hboth.1 hboth.2 τ)
  have hcard := (card_le_card hsub).trans (card_biUnion_le.trans
    (sum_le_sum fun S _ => card_union_le _ _))
  refine ((Nat.cast_le (α := ℝ).mpr hcard).trans ((Nat.cast_sum _ _).trans_le (sum_le_sum
    fun S _ => (Nat.cast_add _ _).trans_le (add_le_add
      (card_filter_le_abs_andreevTableScore b m S ht)
      (card_filter_le_abs_andreevBlockSum_sub_half_bm b m S ht))))).trans_eq ?_
  simp only [sum_const, nsmul_eq_mul]; ring

/-- **High-probability `(1 - δ)`-agreement depth-two threshold circuit upper bound (`r = b`)**:
`andreevWindowedCircuit b m b B` has `4 * 2 ^ b * B + 1` gates and depth at most `2`, and disagrees
with `Boolean.andreev b m` on at most
`2 ^ b * (2 * 2 ^ (2 ^ b + b * m)) * (exp (-(2 * t ^ 2 / 2 ^ b)) + exp (-(2 * t ^ 2 / (b * m))))`
inputs whenever `0 ≤ t` and `3 * t + 1 / 2 ≤ B`. -/
theorem card_eval_andreevWindowedCircuit_self_ne_le (b m B : ℕ) (o : Fin 1)
    {t : ℝ} (ht : 0 ≤ t) (hB : 3 * t + 1 / 2 ≤ (B : ℝ)) :
    (#{w : BitString (2 ^ b + b * m) |
      (andreevWindowedCircuit b m b B).eval interpretation w o ≠ andreev b m w} : ℝ) ≤
      2 ^ b * (2 * 2 ^ (2 ^ b + b * m)) *
        (exp (-(2 * t ^ 2 / (2 ^ b : ℝ))) + exp (-(2 * t ^ 2 / (b * m : ℝ)))) := by
  refine ((Nat.cast_le.mpr (card_le_card fun w hw => ?_)).trans
    (card_not_andreevInWindow_le b m b B ht hB)).trans_eq
    (by rw [card_andreevPrefixSubsets le_rfl, Nat.cast_pow, Nat.cast_ofNat])
  simp only [mem_filter, mem_univ, true_and] at hw ⊢
  exact fun hin => hw (eval_andreevWindowedCircuit_self_eq_andreev_of_inWindow hin o)

/-- Every input `w` on which `andreevSubcubeEval b m r` agrees with `andreev b m` either agrees
with `andreevWindowedCircuit b m r B` or lies outside the window `andreevInWindow b m r B`. -/
theorem card_andreevSubcubeEval_eq_le_card_eval_andreevWindowedCircuit_add (b m r B : ℕ)
    (o : Fin 1) :
    #{w : BitString (2 ^ b + b * m) | andreevSubcubeEval b m r w = andreev b m w} ≤
      #{w : BitString (2 ^ b + b * m) |
        (andreevWindowedCircuit b m r B).eval interpretation w o = andreev b m w} +
      #{w : BitString (2 ^ b + b * m) | ¬ andreevInWindow b m r B w} :=
  card_filter_le_add univ fun w _ hw => (em (andreevInWindow b m r B w)).imp
    (fun hin => (eval_andreevWindowedCircuit_eq_subcubeEval_of_inWindow hin o).trans hw) id

/-- **Average-case `(1 / 2 + ε)`-correlation depth-two threshold circuit upper bound (`r < b`)**:
for `r < b`, `0 ≤ t`, and `3 * t + 1 / 2 ≤ B`, `andreevWindowedCircuit b m r B` has
`4 * 2 ^ r * B + 1` gates and depth at most `2`, and agrees with `Boolean.andreev b m` on at least
`2 ^ (2 ^ b + b * m) / 2 + 2 ^ (2 ^ b + b * m - (2 ^ (b - r) - 1)) *
  (2 ^ (b - r) - 1).choose (2 ^ (b - r - 1) - 1) / 2 -
  2 ^ r * (2 * 2 ^ (2 ^ b + b * m)) * (exp (-(2 * t ^ 2 / 2 ^ b)) + exp (-(2 * t ^ 2 / (b * m))))`
inputs. -/
theorem card_eval_andreevWindowedCircuit_eq_andreev_ge {b r : ℕ} (hr : r < b) (m B : ℕ)
    (o : Fin 1) {t : ℝ} (ht : 0 ≤ t) (hB : 3 * t + 1 / 2 ≤ (B : ℝ)) :
    (2 ^ (2 ^ b + b * m) : ℝ) / 2 +
      (2 ^ (2 ^ b + b * m - (2 ^ (b - r) - 1)) : ℝ) *
        ((2 ^ (b - r) - 1).choose (2 ^ (b - r - 1) - 1) : ℝ) / 2 -
      2 ^ r * (2 * 2 ^ (2 ^ b + b * m)) *
        (exp (-(2 * t ^ 2 / (2 ^ b : ℝ))) + exp (-(2 * t ^ 2 / (b * m : ℝ)))) ≤
      (#{w : BitString (2 ^ b + b * m) |
        (andreevWindowedCircuit b m r B).eval interpretation w o = andreev b m w} : ℝ) := by
  have hsplit := Nat.cast_le (α := ℝ).mpr
    (card_andreevSubcubeEval_eq_le_card_eval_andreevWindowedCircuit_add b m r B o)
  rw [Nat.cast_add] at hsplit
  have htail := card_not_andreevInWindow_le b m r B ht hB
  rw [card_andreevPrefixSubsets hr.le, Nat.cast_pow, Nat.cast_ofNat] at htail
  linarith [cast_two_mul_card_andreevSubcubeEval_eq_andreev hr m]

/-- The central binomial lower bound in the form used by the vote: the exact agreement count of
`two_mul_card_andreevSubcubeEval_eq_andreev` is at least `2 ^ n (1 / 2 + 1 / (2 √(2 L)))` for
`L = 2 ^ (b - r)`. -/
private theorem two_pow_mul_half_add_le_two_pow_add_choose {b r : ℕ} (hr : r < b) (m : ℕ) :
    (2 ^ (2 ^ b + b * m) : ℝ) * (1 / 2 + 1 / (2 * Real.sqrt (2 * 2 ^ (b - r)))) ≤
      (2 ^ (2 ^ b + b * m) : ℝ) / 2 +
        (2 ^ (2 ^ b + b * m - (2 ^ (b - r) - 1)) : ℝ) *
          ((2 ^ (b - r) - 1).choose (2 ^ (b - r - 1) - 1) : ℝ) / 2 := by
  have hbinom_nat := pow_two_mul_sub_one_sq_le (Nat.one_le_two_pow : 1 ≤ 2 ^ (b - r - 1))
  rw [show 4 * 2 ^ (b - r - 1) = 2 * (2 * 2 ^ (b - r - 1)) by ring, ← pow_succ',
    Nat.sub_add_cancel (by omega : 1 ≤ b - r)] at hbinom_nat
  have hbinom : (2 : ℝ) ^ (2 ^ (b - r) - 1) ≤
      Real.sqrt (2 * 2 ^ (b - r)) * ((2 ^ (b - r) - 1).choose (2 ^ (b - r - 1) - 1) : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact_mod_cast hbinom_nat
  have hpow_split : (2 : ℝ) ^ (2 ^ b + b * m) =
      (2 : ℝ) ^ (2 ^ b + b * m - (2 ^ (b - r) - 1)) * (2 : ℝ) ^ (2 ^ (b - r) - 1) := by
    rw [← pow_add, Nat.sub_add_cancel ((Nat.sub_le _ _).trans
      (Nat.le_add_right_of_le (Nat.pow_le_pow_right (by decide) (by omega))))]
  rw [mul_add, mul_one_div]
  refine add_le_add_right ?_ ((2 ^ (2 ^ b + b * m) : ℝ) / 2)
  rw [hpow_split, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [(by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 ^ b + b * m - (2 ^ (b - r) - 1)))]

/-- **Agreement of the subcube vote**: for `r < b`, the majority vote
`andreevSubcubeEval b m r` over the `L = 2 ^ (b - r)` table bits of the subcube agrees with
`andreev b m` on at least a `1 / 2 + 1 / (2 √(2 L))` fraction of the inputs. -/
theorem two_pow_mul_le_card_andreevSubcubeEval_eq_andreev {b r : ℕ} (hr : r < b) (m : ℕ) :
    (2 ^ (2 ^ b + b * m) : ℝ) * (1 / 2 + 1 / (2 * Real.sqrt (2 * 2 ^ (b - r)))) ≤
      (#{w : BitString (2 ^ b + b * m) | andreevSubcubeEval b m r w = andreev b m w} : ℝ) := by
  linarith [cast_two_mul_card_andreevSubcubeEval_eq_andreev hr m,
    two_pow_mul_half_add_le_two_pow_add_choose hr m]

/-- Closed-form square-root correlation lower bound for `andreevWindowedCircuit b m r B` when
`r < b`, combining `card_eval_andreevWindowedCircuit_eq_andreev_ge` with the central binomial
lower bound `pow_two_mul_sub_one_sq_le`. -/
theorem card_eval_andreevWindowedCircuit_eq_andreev_ge_sqrt {b r : ℕ} (hr : r < b) (m B : ℕ)
    (o : Fin 1) {t : ℝ} (ht : 0 ≤ t) (hB : 3 * t + 1 / 2 ≤ (B : ℝ)) :
    (2 ^ (2 ^ b + b * m) : ℝ) * (1 / 2 + 1 / (2 * Real.sqrt (2 * 2 ^ (b - r)))) -
      2 ^ r * (2 * 2 ^ (2 ^ b + b * m)) *
        (exp (-(2 * t ^ 2 / (2 ^ b : ℝ))) + exp (-(2 * t ^ 2 / (b * m : ℝ)))) ≤
      (#{w : BitString (2 ^ b + b * m) |
        (andreevWindowedCircuit b m r B).eval interpretation w o = andreev b m w} : ℝ) :=
  (sub_le_sub_right (two_pow_mul_half_add_le_two_pow_add_choose hr m) _).trans
    (card_eval_andreevWindowedCircuit_eq_andreev_ge hr m B o ht hB)

end Cslib.Circuits.Boolean.WeightedThreshold

end

/-! ## Orthogonality of odd truncation errors -/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open BitString Finset Real

/-! ### Table symmetries -/

private theorem add_add_cancel_right_bitString {b : ℕ} (c u : BitString b) : c + u + u = c := by
  funext j
  simp [Bool.add_eq_xor]

theorem andreevTranslateTableFun_involutive (b m : ℕ) (u : BitString b) (β : Bool) :
    Function.Involutive (andreevTranslateTableFun b m u β) := fun w => by
  funext i
  refine Fin.addCases (fun idx => ?_) (fun i => by simp [andreevTranslateTableFun]) i
  change andreevTranslateTableFun b m u β (andreevTranslateTableFun b m u β w)
    (andreevTableIndex b m idx) = w (andreevTableIndex b m idx)
  rw [andreevTranslateTableFun_tableIndex, andreevTranslateTableFun_tableIndex,
    Equiv.symm_apply_apply, add_add_cancel_right_bitString, Equiv.apply_symm_apply,
    Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- The measure-preserving involution of the inputs that translates the truth table by `u`
(the bit at index `c` becomes the bit at `c + u`) and flips it when `β = true`, leaving the
address bits unchanged. -/
def andreevTranslateTable (b m : ℕ) (u : BitString b) (β : Bool) :
    Equiv.Perm (BitString (2 ^ b + b * m)) :=
  (andreevTranslateTableFun_involutive b m u β).toPerm

@[simp]
theorem andreevTranslateTable_apply (b m : ℕ) (u : BitString b) (β : Bool)
    (w : BitString (2 ^ b + b * m)) :
    andreevTranslateTable b m u β w = andreevTranslateTableFun b m u β w := rfl

/-- Translating the table by `u` and flipping it by `β` multiplies `X_S` by `(-1) ^ β χ_S(u)`. -/
theorem andreevTableScore_translateTable (b m : ℕ) (S : Finset (Fin b)) (u : BitString b)
    (β : Bool) (w : BitString (2 ^ b + b * m)) :
    andreevTableScore b m S (andreevTranslateTable b m u β w) =
      (-1) ^ β.toNat * chi ℤ S u * andreevTableScore b m S w := by
  have hxor (v : Bool) :
      (1 - 2 * ((xor v β).toNat : ℤ)) = (-1) ^ β.toNat * (1 - 2 * (v.toNat : ℤ)) := by
    cases v <;> cases β <;> rfl
  rw [andreevTableScore, andreevTableScore, ← Equiv.sum_comp (Equiv.addRight u)]
  sum_ring [andreevTranslateTable_apply, andreevTable_translateTableFun, hxor,
    Equiv.coe_addRight, add_add_cancel_right_bitString, chi_add]

/-- The address bits of an Andreev input, as a `b × m` array. -/
def andreevAddress (b m : ℕ) (w : BitString (2 ^ b + b * m)) : Fin b → Fin m → Bool :=
  fun j t => w (andreevBlockVar b m j t)

theorem andreevAddress_translateTable (b m : ℕ) (u : BitString b) (β : Bool)
    (w : BitString (2 ^ b + b * m)) :
    andreevAddress b m (andreevTranslateTable b m u β w) = andreevAddress b m w := by
  funext j t
  simp [andreevAddress]

/-! ### Lemma 6: odd errors are orthogonal -/

/-- **Odd errors are orthogonal** (preprint Lemma 6, general form). For distinct sets `S ≠ T`,
and functions `g h` of a table score and the address bits with `g` odd in the score,
`∑_w g(X_S(w), a(w)) h(X_T(w), a(w)) = 0`: some translation and flip of the table negates `X_S`
and fixes `X_T` and the address. -/
theorem sum_mul_andreevTableScore_eq_zero {b m : ℕ} {S T : Finset (Fin b)} (hST : S ≠ T)
    (g h : ℤ → (Fin b → Fin m → Bool) → ℝ) (hg : ∀ x a, g (-x) a = -g x a) :
    ∑ w : BitString (2 ^ b + b * m),
      g (andreevTableScore b m S w) (andreevAddress b m w) *
        h (andreevTableScore b m T w) (andreevAddress b m w) = 0 := by
  -- A coordinate `i` in exactly one of `S` and `T`, and the translation `u = e_i`.
  obtain ⟨i, hi⟩ : (symmDiff S T).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← bot_eq_empty, symmDiff_eq_bot]
    exact hST
  set u : BitString b := Function.update 0 i true
  have hu : chi ℤ S u * chi ℤ T u = -1 := by
    rw [chi_mul_chi, chi_update_of_mem hi, chi_zero]
    rfl
  -- Flip by the parity of `T` at `u`, so that `(-1) ^ β = χ_T(u)`.
  set β := parityOn T u
  have hβ : ((-1 : ℤ) ^ β.toNat) = chi ℤ T u := (chi_eq_neg_one_pow_parityOn T u).symm
  have hT1 : chi ℤ T u * chi ℤ T u = 1 := chi_mul_self T u
  set σ := andreevTranslateTable b m u β
  have hS (w) : andreevTableScore b m S (σ w) = -andreevTableScore b m S w := by
    rw [andreevTableScore_translateTable, hβ]
    linear_combination (andreevTableScore b m S w) * hu
  have hT (w) : andreevTableScore b m T (σ w) = andreevTableScore b m T w := by
    rw [andreevTableScore_translateTable, hβ, hT1, one_mul]
  set F : BitString (2 ^ b + b * m) → ℝ := fun w =>
    g (andreevTableScore b m S w) (andreevAddress b m w) *
      h (andreevTableScore b m T w) (andreevAddress b m w)
  have hF : ∑ w, F w = -∑ w, F w := by
    conv_lhs => rw [← Equiv.sum_comp σ]
    sum_ring [F, hS, hT, σ, andreevAddress_translateTable, hg]
  change ∑ w, F w = 0
  linarith

/-- **Odd errors are orthogonal** (preprint Lemma 6). For a uniformly random input, distinct sets
`S ≠ T`, and functions `g h` on the integers with `g` odd, `𝔼[g(X_S) h(X_T)] = 0`. -/
theorem sum_mul_andreevTableScore_eq_zero_of_odd {b m : ℕ} {S T : Finset (Fin b)} (hST : S ≠ T)
    (g h : ℤ → ℝ) (hg : ∀ x, g (-x) = -g x) :
    ∑ w : BitString (2 ^ b + b * m),
      g (andreevTableScore b m S w) * h (andreevTableScore b m T w) = 0 :=
  sum_mul_andreevTableScore_eq_zero hST (fun x _ => g x) (fun x _ => h x) fun x _ => hg x

/-! ### Reflected forms and the truncated score -/

/-- The centred address count `D_S = t_S - ⌊|S| m / 2⌋` of the blocks in `S`. -/
def andreevCentredBlockSum (b m : ℕ) (S : Finset (Fin b)) (w : BitString (2 ^ b + b * m)) : ℤ :=
  andreevBlockSum b m S w - andreevWindowCenter m S

/-- The reflected forms `X_S + D_S` (`τ = true`) and `X_S - D_S` (`τ = false`). -/
def andreevReflectedForm (b m : ℕ) (S : Finset (Fin b)) (τ : Bool)
    (w : BitString (2 ^ b + b * m)) : ℤ :=
  if τ then andreevTableScore b m S w + andreevCentredBlockSum b m S w
  else andreevTableScore b m S w - andreevCentredBlockSum b m S w

/-- The sign `η_S = (-1) ^ ⌊|S| m / 2⌋` relating the reflected forms to `X_S (-1) ^ t_S`. -/
def andreevReflectionSign {b : ℕ} (m : ℕ) (S : Finset (Fin b)) : ℤ :=
  (andreevWindowCenter m S).negOnePow

private theorem altLinear_reflect {X D η c : ℤ} (hX : (X.negOnePow : ℤ) = 1)
    (hD : (D.negOnePow : ℤ) = η * c) (hη : η * η = 1) :
    η * (altLinear (X + D) + altLinear (X - D)) = 2 * X * c := by
  simp only [altLinear, Int.negOnePow_add,
    Int.negOnePow_sub, Units.val_mul, hX, hD]
  linear_combination (2 * X * c) * hη

/-- **Reflection identity** (preprint, proof of Thm. 7). For a nonempty set `S`,
`η_S (φ(X_S + D_S) + φ(X_S - D_S)) = 2 X_S (-1) ^ t_S`. -/
theorem andreevReflectionSign_mul_altLinear_add {b m : ℕ} {S : Finset (Fin b)} (hS : S.Nonempty)
    (w : BitString (2 ^ b + b * m)) :
    andreevReflectionSign m S *
        (altLinear (andreevReflectedForm b m S true w) +
          altLinear (andreevReflectedForm b m S false w)) =
      2 * andreevTableScore b m S w * chi ℤ S (andreevParities b m w) := by
  -- `X_S` is even, because `N = 2 ^ b` is even.
  have hb : b ≠ 0 := by
    rintro rfl
    exact hS.ne_empty (Subsingleton.elim _ _)
  have hX : ((andreevTableScore b m S w).negOnePow : ℤ) = 1 := by
    rw [negOnePow_andreevTableScore, (Nat.even_pow.mpr ⟨even_two, hb⟩).neg_one_pow]
  have hD : ((andreevCentredBlockSum b m S w).negOnePow : ℤ) =
      andreevReflectionSign m S * chi ℤ S (andreevParities b m w) := by
    rw [andreevReflectionSign, ← negOnePow_andreevBlockSum, andreevCentredBlockSum,
      Int.negOnePow_sub, Units.val_mul, mul_comm]
  have hη : andreevReflectionSign m S * andreevReflectionSign m S = 1 := by
    rw [andreevReflectionSign, ← Units.val_mul, Int.units_mul_self, Units.val_one]
  simp only [andreevReflectedForm, ↓reduceIte, Bool.false_eq_true]
  exact altLinear_reflect hX hD hη

/-- The prefix subsets other than `∅`. -/
def andreevPrefixSubsetsNonempty (b r : ℕ) : Finset (Finset (Fin b)) :=
  (andreevPrefixSubsets b r).erase ∅

theorem nonempty_of_mem_andreevPrefixSubsetsNonempty {b r : ℕ} {S : Finset (Fin b)}
    (hS : S ∈ andreevPrefixSubsetsNonempty b r) : S.Nonempty :=
  ne_empty_iff_nonempty.mp (mem_erase.mp hS).1

theorem card_andreevPrefixSubsetsNonempty {b r : ℕ} (hr : r ≤ b) :
    #(andreevPrefixSubsetsNonempty b r) = 2 ^ r - 1 := by
  rw [andreevPrefixSubsetsNonempty, card_erase_of_mem (by simp), card_andreevPrefixSubsets hr]

/-- The doubled subcube vote score `P_* = 2 ∑_{S ⊆ [r]} X_S (-1) ^ t_S` in reflected form:
`P_* = 2 X_∅ + ∑_{∅ ≠ S ⊆ [r]} η_S (φ(X_S + D_S) + φ(X_S - D_S))`. -/
theorem two_mul_andreevSubcubeScore_eq (b m r : ℕ) (w : BitString (2 ^ b + b * m)) :
    2 * andreevSubcubeScore b m r w =
      2 * andreevTableScore b m ∅ w +
        ∑ S ∈ andreevPrefixSubsetsNonempty b r, andreevReflectionSign m S *
          (altLinear (andreevReflectedForm b m S true w) +
            altLinear (andreevReflectedForm b m S false w)) := by
  rw [andreevSubcubeScore, mul_sum, andreevPrefixSubsetsNonempty,
    ← add_sum_erase _ _ (show ∅ ∈ andreevPrefixSubsets b r by simp), chi_empty, mul_one]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  rw [andreevReflectionSign_mul_altLinear_add (ne_empty_iff_nonempty.mp (mem_erase.mp hS).1)]
  ring

/-- The truncated score `P_R`: `P_*` in reflected form with every `φ` replaced by `f_R`; the
affine term `2 X_∅` stays. -/
def andreevTruncatedScore (b m r R : ℕ) (w : BitString (2 ^ b + b * m)) : ℤ :=
  2 * andreevTableScore b m ∅ w +
    ∑ S ∈ andreevPrefixSubsetsNonempty b r, andreevReflectionSign m S *
      (altLinearTrunc R (andreevReflectedForm b m S true w) +
        altLinearTrunc R (andreevReflectedForm b m S false w))

/-- The threshold of the truncated vote: `2 q` for `q = 2 ^ r < N`, where `P_*` takes values in
`4 q ℤ`, and `0` for `q = N`, where `P_* = ±2 N`. -/
def andreevVoteThreshold (b r : ℕ) : ℤ :=
  if r < b then 2 * 2 ^ r else 0

/-- The truncated vote: `P_R` below the threshold `andreevVoteThreshold b r`. -/
def andreevTruncatedVote (b m r R : ℕ) (w : BitString (2 ^ b + b * m)) : Bool :=
  decide (andreevTruncatedScore b m r R w < andreevVoteThreshold b r)

/-- The truncated vote agrees with the subcube vote `andreevSubcubeEval` whenever `P_R` is within
`2 q` of `P_*`, since the values of `P_*` lie at distance at least `2 q` from the threshold. -/
theorem andreevTruncatedVote_eq_subcubeEval {b m r R : ℕ} (hr : r ≤ b)
    {w : BitString (2 ^ b + b * m)}
    (hw : |andreevTruncatedScore b m r R w - 2 * andreevSubcubeScore b m r w| < 2 * 2 ^ r) :
    andreevTruncatedVote b m r R w = andreevSubcubeEval b m r w := by
  -- `P_* = 2 q s` with `s = L - 2 k`, where `L = 2 ^ (b - r)` and `0 ≤ k ≤ L`.
  set p := andreevParities b m w
  set k : ℤ := ∑ c ∈ andreevSubcube b r p, ((andreevTable b m w c).toNat : ℤ)
  have hk : 0 ≤ k ∧ k ≤ 2 ^ (b - r) := by
    refine ⟨sum_nonneg fun c _ => by positivity, ?_⟩
    calc k ≤ ∑ _c ∈ andreevSubcube b r p, (1 : ℤ) :=
          sum_le_sum fun c _ => by
            cases andreevTable b m w c <;> simp
      _ = 2 ^ (b - r) := by simp [card_andreevSubcube hr]
  have hscore : andreevSubcubeScore b m r w = 2 ^ r * (2 ^ (b - r) - 2 * k) := by
    rw [andreevSubcubeScore_eq_two_pow_mul_sum, card_andreevPrefixCoords hr, sum_sub_distrib,
      ← mul_sum, sum_const, card_andreevSubcube hr]
    simp [k, p]
  have hq : (0 : ℤ) < 2 ^ r := by positivity
  rw [andreevTruncatedVote, andreevSubcubeEval, hscore, andreevVoteThreshold]
  rw [hscore, abs_lt] at hw
  set s : ℤ := 2 ^ (b - r) - 2 * k with hsdef
  rcases hr.lt_or_eq with hrb | rfl
  · -- `L` is even, so `s` is even.
    have hL : (2 : ℤ) ^ (b - r) = 2 * 2 ^ (b - r - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ b - r)]
    simp only [hrb, ↓reduceIte]
    by_cases hs : s ≤ 0
    · have h1 := mul_nonpos_of_nonneg_of_nonpos hq.le hs
      simp only [h1, decide_true, decide_eq_true_eq]
      linarith
    · have : 2 * 2 ^ r ≤ 2 ^ r * s := by nlinarith [show 2 ≤ s by omega]
      simp only [show ¬ 2 ^ r * s ≤ 0 by linarith, decide_false, decide_eq_false_iff_not, not_lt]
      linarith
  · -- `L = 1`, so `s = ±1`.
    have hs : s = 1 ∨ s = -1 := by
      simp only [Nat.sub_self, pow_zero] at hsdef hk
      omega
    simp only [lt_irrefl, ↓reduceIte]
    rcases hs with h | h <;> rw [h] at hw ⊢
    · simp only [show ¬ (2 : ℤ) ^ r * 1 ≤ 0 by linarith, decide_false, decide_eq_false_iff_not,
        not_lt]
      linarith
    · simp only [show (2 : ℤ) ^ r * -1 ≤ 0 by linarith, decide_true, decide_eq_true_eq]
      linarith

/-! ### The truncation errors are orthogonal -/

/-- The truncation error `e_S = η_S ((f_R - φ)(X_S + D_S) + (f_R - φ)(X_S - D_S))` of a set `S`:
its term in `P_R` minus its term in `P_*`. -/
def andreevTruncationError (b m R : ℕ) (S : Finset (Fin b)) (w : BitString (2 ^ b + b * m)) : ℤ :=
  andreevReflectionSign m S *
    altLinearTruncErrorPair R (andreevTableScore b m S w) (andreevCentredBlockSum b m S w)

/-- `P_R - P_* = ∑_{∅ ≠ S ⊆ [r]} e_S`. -/
theorem andreevTruncatedScore_sub_eq_sum (b m r R : ℕ) (w : BitString (2 ^ b + b * m)) :
    andreevTruncatedScore b m r R w - 2 * andreevSubcubeScore b m r w =
      ∑ S ∈ andreevPrefixSubsetsNonempty b r, andreevTruncationError b m R S w := by
  sum_ring [two_mul_andreevSubcubeScore_eq, andreevTruncatedScore, andreevTruncationError,
    altLinearTruncErrorPair, andreevReflectedForm, ↓reduceIte, Bool.false_eq_true]

/-- **The truncation errors are orthogonal**: for distinct sets `S ≠ T`,
`∑_w e_S(w) e_T(w) = 0`. For a fixed address, `e_S` is an odd function of `X_S`, so this is
Lemma 6 (`sum_mul_andreevTableScore_eq_zero`). -/
theorem sum_andreevTruncationError_mul_eq_zero {b m R : ℕ} {S T : Finset (Fin b)}
    (hST : S ≠ T) :
    ∑ w : BitString (2 ^ b + b * m),
      (andreevTruncationError b m R S w : ℝ) * andreevTruncationError b m R T w = 0 := by
  -- `D_U` is a function of the address bits.
  let D (U : Finset (Fin b)) (a : Fin b → Fin m → Bool) : ℤ :=
    (∑ j ∈ U, ∑ t : Fin m, ((a j t).toNat : ℤ)) - andreevWindowCenter m U
  let g (U : Finset (Fin b)) (x : ℤ) (a : Fin b → Fin m → Bool) : ℝ :=
    ((andreevReflectionSign m U * altLinearTruncErrorPair R x (D U a) : ℤ) : ℝ)
  have hg (x : ℤ) (a : Fin b → Fin m → Bool) : g S (-x) a = -g S x a := by
    simp only [g, altLinearTruncErrorPair_neg]
    push_cast
    ring
  exact sum_mul_andreevTableScore_eq_zero hST (g S) (g T) hg

/-- **Cancellation of cross terms**: `∑_w (P_R - P_*)² = ∑_{∅ ≠ S ⊆ [r]} ∑_w e_S²`. -/
theorem sum_sq_andreevTruncatedScore_sub_eq (b m r R : ℕ) :
    ∑ w : BitString (2 ^ b + b * m),
      ((andreevTruncatedScore b m r R w - 2 * andreevSubcubeScore b m r w : ℤ) : ℝ) ^ 2 =
      ∑ S ∈ andreevPrefixSubsetsNonempty b r, ∑ w : BitString (2 ^ b + b * m),
        (andreevTruncationError b m R S w : ℝ) ^ 2 := by
  simp_rw [andreevTruncatedScore_sub_eq_sum, Int.cast_sum, sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S hS => ?_
  rw [sum_comm, sum_eq_single_of_mem S hS fun T _ hTS =>
    sum_andreevTruncationError_mul_eq_zero (Ne.symm hTS)]

/-! ### Diagonal terms: Hoeffding for the reflected forms -/

/-- The variance proxy `v = N + k m / 4` of the reflected forms. -/
noncomputable def andreevVarianceProxy (b m : ℕ) : ℝ :=
  2 ^ b + b * m / 4

theorem one_le_andreevVarianceProxy (b m : ℕ) : 1 ≤ andreevVarianceProxy b m := by
  unfold andreevVarianceProxy
  have : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  have : (0 : ℝ) ≤ b * m / 4 := by positivity
  linarith

/-- The real weights of the reflected form `X_S ± D_S` as a centred sum of the input bits:
`-2 χ_S(c)` on table bit `c`, and `±1` on the address bits of the blocks in `S`. -/
def andreevReflectedWeight (b m : ℕ) (S : Finset (Fin b)) (τ : Bool) :
    Fin (2 ^ b + b * m) → ℝ :=
  Fin.addCases (fun idx => -2 * chi ℝ S ((BitString.equivFin b).symm idx))
    (fun i => if (finProdFinEquiv.symm i).1 ∈ S then (if τ then 1 else -1) else 0)

/-- The reflected form `X_S ± D_S` is the centred weighted bit sum with weights
`andreevReflectedWeight`, shifted by `±(|S| m / 2 - ⌊|S| m / 2⌋)`. -/
theorem cast_andreevReflectedForm_eq (b m : ℕ) (S : Finset (Fin b)) (τ : Bool)
    (w : BitString (2 ^ b + b * m)) :
    (andreevReflectedForm b m S τ w : ℝ) =
      ∑ i, andreevReflectedWeight b m S τ i * (((w i).toNat : ℝ) - 1 / 2) +
        (if τ then 1 else -1) * ((#S * m : ℝ) / 2 - andreevWindowCenter m S) := by
  have hX : (andreevTableScore b m S w : ℝ) = ∑ idx : Fin (2 ^ b),
      -2 * chi ℝ S ((BitString.equivFin b).symm idx) *
        (((w (Fin.castAdd (b * m) idx)).toNat : ℝ) - 1 / 2) := by
    rw [andreevTableScore, Int.cast_sum, ← (BitString.equivFin b).sum_comp]
    refine sum_congr rfl fun c _ => ?_
    simp only [Equiv.symm_apply_apply, andreevTable, andreevTableIndex, Int.cast_mul,
      Int.cast_sub, Int.cast_one, Int.cast_ofNat, Int.cast_natCast]
    rw [show ((chi ℤ S c : ℤ) : ℝ) = chi ℝ S c by simp [chi]]
    ring
  have ht : (andreevBlockSum b m S w : ℝ) - #S * m / 2 = ∑ i : Fin (b * m),
      (if (finProdFinEquiv.symm i).1 ∈ S then 1 else 0) *
        (((w (Fin.natAdd (2 ^ b) i)).toNat : ℝ) - 1 / 2) := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul]
    simp only [sum_ite_irrel, sum_const_zero]
    rw [sum_ite_mem, univ_inter]
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      andreevBlockSum, Int.cast_sum, Int.cast_natCast, andreevBlockVar]
    ring
  rw [andreevReflectedForm, Fin.sum_univ_add]
  simp only [andreevReflectedWeight, Fin.addCases_left, Fin.addCases_right, ← hX]
  have hblock : ∑ i : Fin (b * m), (if (finProdFinEquiv.symm i).1 ∈ S then
      (if τ then 1 else -1 : ℝ) else 0) * (((w (Fin.natAdd (2 ^ b) i)).toNat : ℝ) - 1 / 2) =
      (if τ then 1 else -1) * ((andreevBlockSum b m S w : ℝ) - #S * m / 2) := by
    rw [ht, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [hblock, andreevCentredBlockSum]
  cases τ <;> simp <;> ring

/-- The squared weights of a reflected form sum to between `4 N` and `4 v = 4 N + k m`. -/
theorem sum_andreevReflectedWeight_sq_mem (b m : ℕ) (S : Finset (Fin b)) (τ : Bool) :
    4 * 2 ^ b ≤ ∑ i, andreevReflectedWeight b m S τ i ^ 2 ∧
      ∑ i, andreevReflectedWeight b m S τ i ^ 2 ≤ 4 * andreevVarianceProxy b m := by
  have htable : ∑ idx : Fin (2 ^ b), (-2 * chi ℝ S ((BitString.equivFin b).symm idx)) ^ 2 =
      4 * 2 ^ b := by
    have h4 (x : BitString b) : (-2 * chi ℝ S x) ^ 2 = 4 := by
      rw [mul_pow, sq (chi ℝ S x), chi_mul_self]
      norm_num
    simp only [h4, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hblock (i : Fin (b * m)) :
      0 ≤ (if (finProdFinEquiv.symm i).1 ∈ S then (if τ then 1 else -1 : ℝ) else 0) ^ 2 ∧
        (if (finProdFinEquiv.symm i).1 ∈ S then (if τ then 1 else -1 : ℝ) else 0) ^ 2 ≤ 1 := by
    constructor
    · positivity
    · split_ifs <;> norm_num
  rw [Fin.sum_univ_add]
  simp only [andreevReflectedWeight, Fin.addCases_left, Fin.addCases_right, htable]
  constructor
  · linarith [sum_nonneg fun i (_ : i ∈ univ) => (hblock i).1]
  · have := sum_le_sum fun i (_ : i ∈ univ) => (hblock i).2
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    unfold andreevVarianceProxy
    cast_linarith

/-- **Gaussian tails of a reflected form**: for every `j ≥ 1`, at most a
`2 exp (-j² / (8 v))` fraction of the inputs have `|X_S ± D_S| ≥ j`. -/
theorem card_le_natAbs_andreevReflectedForm_le (b m : ℕ) (S : Finset (Fin b)) (τ : Bool)
    {j : ℕ} (hj : 1 ≤ j) :
    (#{w : BitString (2 ^ b + b * m) | j ≤ (andreevReflectedForm b m S τ w).natAbs} : ℝ) ≤
      2 * 2 ^ (2 ^ b + b * m) * exp (-((j : ℝ) ^ 2 / (8 * andreevVarianceProxy b m))) := by
  set a := andreevReflectedWeight b m S τ
  set μ : ℝ := (if τ then 1 else -1) * ((#S * m : ℝ) / 2 - andreevWindowCenter m S)
  have hμ : |μ| ≤ 1 / 2 := by
    have h := sub_andreevWindowCenter_mem_Icc m S
    rw [abs_le]
    cases τ <;> simp only [μ, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith
  have hσ := sum_andreevReflectedWeight_sq_mem b m S τ
  have hpos : (0 : ℝ) < ∑ i, a i ^ 2 := lt_of_lt_of_le (by positivity) hσ.1
  have hsub : ({w : BitString (2 ^ b + b * m) | j ≤ (andreevReflectedForm b m S τ w).natAbs} :
      Finset _) ⊆
      ({w : BitString (2 ^ b + b * m) | (j : ℝ) / 2 ≤ |∑ i, a i * (((w i).toNat : ℝ) - 1 / 2)|} :
        Finset _) := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    have hU : (j : ℝ) ≤ |(andreevReflectedForm b m S τ w : ℝ)| := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast hw
    rw [cast_andreevReflectedForm_eq] at hU
    change (j : ℝ) ≤ |∑ i, a i * (((w i).toNat : ℝ) - 1 / 2) + μ| at hU
    have := abs_add_le (∑ i, a i * (((w i).toNat : ℝ) - 1 / 2)) μ
    cast_linarith [hj]
  calc (#{w : BitString (2 ^ b + b * m) | j ≤ (andreevReflectedForm b m S τ w).natAbs} : ℝ)
      ≤ #{w : BitString (2 ^ b + b * m) |
          (j : ℝ) / 2 ≤ |∑ i, a i * (((w i).toNat : ℝ) - 1 / 2)|} := by
        exact_mod_cast card_le_card hsub
    _ ≤ 2 * 2 ^ Fintype.card (Fin (2 ^ b + b * m)) *
          exp (-(2 * ((j : ℝ) / 2) ^ 2 / ∑ i, a i ^ 2)) :=
        BitString.card_filter_le_abs_sum_mul_sub_half_le a (by positivity)
    _ ≤ 2 * 2 ^ (2 ^ b + b * m) * exp (-((j : ℝ) ^ 2 / (8 * andreevVarianceProxy b m))) := by
        rw [Fintype.card_fin]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [exp_le_exp, neg_le_neg_iff,
          show 2 * ((j : ℝ) / 2) ^ 2 / ∑ i, a i ^ 2 = (j : ℝ) ^ 2 / (2 * ∑ i, a i ^ 2) by
            field_simp]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hσ.2])

/-- **Truncated second moment of a reflected form** (preprint, proof of Thm. 7, "diagonal
terms"): `∑_w U² [|U| > R] ≤ 2 · 2 ^ n ((R + 1)² + 8 v) exp (-(R + 1)² / (8 v))` for
`U = X_S ± D_S`. -/
theorem sum_sq_andreevReflectedForm_le (b m R : ℕ) (S : Finset (Fin b)) (τ : Bool) :
    ∑ w : BitString (2 ^ b + b * m),
      (if R < (andreevReflectedForm b m S τ w).natAbs then
        (andreevReflectedForm b m S τ w : ℝ) ^ 2 else 0) ≤
      2 * 2 ^ (2 ^ b + b * m) * (((R : ℝ) + 1) ^ 2 + 8 * andreevVarianceProxy b m) *
        exp (-(((R : ℝ) + 1) ^ 2 / (8 * andreevVarianceProxy b m))) := by
  have hv := one_le_andreevVarianceProxy b m
  have h := sum_sq_ite_lt_le_of_tail (fun w => (andreevReflectedForm b m S τ w).natAbs) R
    (M := 2 * 2 ^ (2 ^ b + b * m)) (by positivity) fun j hj =>
      card_le_natAbs_andreevReflectedForm_le b m S τ (by omega)
  refine le_of_eq_of_le (sum_congr rfl fun w _ => ?_) h
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-! ### The disagreement bound -/

/-- `∑_w e_S² ≤ 8 · 2 ^ n ((R + 1)² + 8 v) exp (-(R + 1)² / (8 v))`. -/
theorem sum_sq_andreevTruncationError_le (b m R : ℕ) (S : Finset (Fin b)) :
    ∑ w : BitString (2 ^ b + b * m), (andreevTruncationError b m R S w : ℝ) ^ 2 ≤
      8 * 2 ^ (2 ^ b + b * m) * (((R : ℝ) + 1) ^ 2 + 8 * andreevVarianceProxy b m) *
        exp (-(((R : ℝ) + 1) ^ 2 / (8 * andreevVarianceProxy b m))) := by
  have hη : ((andreevReflectionSign m S : ℤ) : ℝ) ^ 2 = 1 := by
    rw [← Int.cast_pow, andreevReflectionSign, ← Units.val_pow_eq_pow_val, Int.units_sq,
      Units.val_one, Int.cast_one]
  have hterm (w : BitString (2 ^ b + b * m)) : (andreevTruncationError b m R S w : ℝ) ^ 2 ≤
      2 * (if R < (andreevReflectedForm b m S true w).natAbs then
        (andreevReflectedForm b m S true w : ℝ) ^ 2 else 0) +
      2 * (if R < (andreevReflectedForm b m S false w).natAbs then
        (andreevReflectedForm b m S false w : ℝ) ^ 2 else 0) := by
    rw [← sq_altLinearTrunc_sub_altLinear, ← sq_altLinearTrunc_sub_altLinear]
    simp only [andreevTruncationError, altLinearTruncErrorPair, andreevReflectedForm, ↓reduceIte,
      Bool.false_eq_true, Int.cast_mul, mul_pow, hη, one_mul, Int.cast_add]
    nlinarith [sq_nonneg (((altLinearTrunc R (andreevTableScore b m S w +
        andreevCentredBlockSum b m S w) - altLinear (andreevTableScore b m S w +
        andreevCentredBlockSum b m S w) : ℤ) : ℝ) - ((altLinearTrunc R
        (andreevTableScore b m S w - andreevCentredBlockSum b m S w) -
        altLinear (andreevTableScore b m S w - andreevCentredBlockSum b m S w) : ℤ) : ℝ))]
  refine (sum_le_sum fun w _ => hterm w).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith [sum_sq_andreevReflectedForm_le b m R S true,
    sum_sq_andreevReflectedForm_le b m R S false]

/-- **Mean squared truncation error**: `∑_w (P_R - P_*)² ≤
8 (q - 1) 2 ^ n ((R + 1)² + 8 v) exp (-(R + 1)² / (8 v))` for `q = 2 ^ r`. -/
theorem sum_sq_andreevTruncatedScore_sub_le {b r : ℕ} (hr : r ≤ b) (m R : ℕ) :
    ∑ w : BitString (2 ^ b + b * m),
      ((andreevTruncatedScore b m r R w - 2 * andreevSubcubeScore b m r w : ℤ) : ℝ) ^ 2 ≤
      8 * ((2 : ℝ) ^ r - 1) * 2 ^ (2 ^ b + b * m) *
        (((R : ℝ) + 1) ^ 2 + 8 * andreevVarianceProxy b m) *
          exp (-(((R : ℝ) + 1) ^ 2 / (8 * andreevVarianceProxy b m))) := by
  rw [sum_sq_andreevTruncatedScore_sub_eq]
  refine (sum_le_sum fun S _ => sum_sq_andreevTruncationError_le b m R S).trans_eq ?_
  rw [sum_const, card_andreevPrefixSubsetsNonempty hr, nsmul_eq_mul,
    Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- **The truncated vote differs from the subcube vote on few inputs** (sharp form): on at most
`2 ^ n · 2 (q - 1) / q² · ((R + 1)² + 8 v) exp (-(R + 1)² / (8 v))` inputs, for `q = 2 ^ r`.
This is Markov's inequality for `(P_R - P_*)²`, since a disagreement needs `|P_R - P_*| ≥ 2 q`. -/
theorem card_andreevTruncatedVote_ne_subcubeEval_le {b r : ℕ} (hr : r ≤ b) (m R : ℕ) :
    (#{w : BitString (2 ^ b + b * m) |
        andreevTruncatedVote b m r R w ≠ andreevSubcubeEval b m r w} : ℝ) ≤
      2 ^ (2 ^ b + b * m) * (2 * ((2 : ℝ) ^ r - 1) / ((2 : ℝ) ^ r) ^ 2 *
        (((R : ℝ) + 1) ^ 2 + 8 * andreevVarianceProxy b m) *
          exp (-(((R : ℝ) + 1) ^ 2 / (8 * andreevVarianceProxy b m)))) := by
  set d : BitString (2 ^ b + b * m) → ℝ := fun w =>
    ((andreevTruncatedScore b m r R w - 2 * andreevSubcubeScore b m r w : ℤ) : ℝ)
  set bad := ({w : BitString (2 ^ b + b * m) |
    andreevTruncatedVote b m r R w ≠ andreevSubcubeEval b m r w} : Finset _)
  have hbad (w) (hw : w ∈ bad) : (2 * (2 : ℝ) ^ r) ^ 2 ≤ d w ^ 2 := by
    simp only [bad, mem_filter, mem_univ, true_and] at hw
    have h : 2 * (2 : ℤ) ^ r ≤ |andreevTruncatedScore b m r R w - 2 * andreevSubcubeScore b m r w|
      := not_lt.mp fun h => hw (andreevTruncatedVote_eq_subcubeEval hr h)
    have h' : 2 * (2 : ℝ) ^ r ≤ |d w| := by
      simp only [d]
      rw [← Int.cast_abs]
      exact_mod_cast h
    rw [← sq_abs (d w)]
    exact pow_le_pow_left₀ (by positivity) h' 2
  have hmarkov : (#bad : ℝ) * (2 * (2 : ℝ) ^ r) ^ 2 ≤ ∑ w, d w ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum hbad).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => sq_nonneg _)
  have htotal := sum_sq_andreevTruncatedScore_sub_le hr m R
  have hq : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  rw [← le_div_iff₀ (by positivity)] at hmarkov
  refine hmarkov.trans ?_
  rw [div_le_iff₀ (by positivity)]
  refine htotal.trans_eq ?_
  field_simp
  ring

/-- `(2 z + 1) exp (-2 z) ≤ exp (-z)` for `z ≥ 2`. -/
private theorem two_mul_add_one_mul_exp_neg_le {z : ℝ} (hz : 2 ≤ z) :
    (2 * z + 1) * exp (-(2 * z)) ≤ exp (-z) := by
  have h := quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ z)
  have h2 : 2 * z + 1 ≤ exp z := by nlinarith
  calc (2 * z + 1) * exp (-(2 * z)) ≤ exp z * exp (-(2 * z)) :=
        mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = exp (-z) := by rw [← exp_add]; ring_nf

/-- **The truncated vote differs from the subcube vote on few inputs** (preprint, proof of
Thm. 7): on at most a `(16 v / q) exp (-R² / (16 v))` fraction of the inputs, for `q = 2 ^ r` and
`v = N + k m / 4`. -/
theorem card_andreevTruncatedVote_ne_subcubeEval_le_exp {b r : ℕ} (hr : r ≤ b) (m R : ℕ) :
    (#{w : BitString (2 ^ b + b * m) |
        andreevTruncatedVote b m r R w ≠ andreevSubcubeEval b m r w} : ℝ) ≤
      2 ^ (2 ^ b + b * m) * (16 * andreevVarianceProxy b m / 2 ^ r *
        exp (-((R : ℝ) ^ 2 / (16 * andreevVarianceProxy b m)))) := by
  set v := andreevVarianceProxy b m
  have hv : 1 ≤ v := one_le_andreevVarianceProxy b m
  have hq : (0 : ℝ) < 2 ^ r := by positivity
  have hqv : (2 : ℝ) ^ r ≤ v :=
    (pow_le_pow_right₀ (by norm_num) hr).trans (le_add_of_nonneg_right (by positivity))
  have hn : (0 : ℝ) < 2 ^ (2 ^ b + b * m) := by positivity
  by_cases hR : 32 * v ≤ ((R : ℝ) + 1) ^ 2
  · -- Large radius: the sharp form, with `z = (R + 1)² / (16 v) ≥ 2`.
    set z := ((R : ℝ) + 1) ^ 2 / (16 * v)
    have hz : 2 ≤ z := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hzR : (R : ℝ) ^ 2 / (16 * v) ≤ z :=
      div_le_div_of_nonneg_right (by nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)])
        (by positivity)
    refine (card_andreevTruncatedVote_ne_subcubeEval_le hr m R).trans
      (mul_le_mul_of_nonneg_left ?_ hn.le)
    rw [show ((R : ℝ) + 1) ^ 2 + 8 * v = 8 * v * (2 * z + 1) by simp only [z]; field_simp; ring,
      show ((R : ℝ) + 1) ^ 2 / (8 * v) = 2 * z by simp only [z]; field_simp; ring]
    have h1 := two_mul_add_one_mul_exp_neg_le hz
    have h2 : exp (-z) ≤ exp (-((R : ℝ) ^ 2 / (16 * v))) := exp_le_exp.mpr (by linarith)
    have h3 : 2 * ((2 : ℝ) ^ r - 1) / ((2 : ℝ) ^ r) ^ 2 ≤ 2 / 2 ^ r := by
      rw [div_le_div_iff₀ (by positivity) hq]
      nlinarith
    calc 2 * ((2 : ℝ) ^ r - 1) / ((2 : ℝ) ^ r) ^ 2 * (8 * v * (2 * z + 1)) * exp (-(2 * z))
        = 2 * ((2 : ℝ) ^ r - 1) / ((2 : ℝ) ^ r) ^ 2 * (8 * v) *
            ((2 * z + 1) * exp (-(2 * z))) := by ring
      _ ≤ 2 / 2 ^ r * (8 * v) * exp (-((R : ℝ) ^ 2 / (16 * v))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h3 (by positivity)) (h1.trans h2)
            (mul_nonneg (by linarith) (exp_pos _).le) (by positivity)
      _ = 16 * v / 2 ^ r * exp (-((R : ℝ) ^ 2 / (16 * v))) := by ring
  · -- Small radius: the bound is at least `16 e⁻² 2 ^ n ≥ 2 ^ n`.
    have hall : (#{w : BitString (2 ^ b + b * m) |
        andreevTruncatedVote b m r R w ≠ andreevSubcubeEval b m r w} : ℝ) ≤
        2 ^ (2 ^ b + b * m) := by
      exact_mod_cast (card_filter_le _ _).trans_eq (by simp)
    refine hall.trans (le_mul_of_one_le_right hn.le ?_)
    have hR2 : (R : ℝ) ^ 2 / (16 * v) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
    -- `exp (-2) = exp (-1 / 2) ^ 4 ≥ (1 / 2) ^ 4`.
    have he2 : 1 ≤ 16 * exp (-2) := by
      have h := add_one_le_exp (-1 / 2 : ℝ)
      have h4 : exp (-2) = exp (-1 / 2) ^ 4 := by
        rw [← exp_natCast_mul]
        norm_num
      rw [h4]
      have : (1 / 2 : ℝ) ^ 4 ≤ exp (-1 / 2) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      linarith
    have h16 : 16 ≤ 16 * v / 2 ^ r := by
      rw [le_div_iff₀ hq]
      linarith
    have hexp : exp (-2) ≤ exp (-((R : ℝ) ^ 2 / (16 * v))) := exp_le_exp.mpr (by linarith)
    calc (1 : ℝ) ≤ 16 * exp (-2) := he2
      _ ≤ 16 * v / 2 ^ r * exp (-((R : ℝ) ^ 2 / (16 * v))) := by
          gcongr

/-! ### Agreement with Andreev's function -/

/-- **Part 1 of Thm. 7 at the level of the vote** (`q = N`): the truncated vote at `r = k`
differs from `andreev b m` on at most a `(16 v / N) exp (-R² / (16 v))` fraction of the inputs. -/
theorem card_andreevTruncatedVote_ne_andreev_le (b m R : ℕ) :
    (#{w : BitString (2 ^ b + b * m) | andreevTruncatedVote b m b R w ≠ andreev b m w} : ℝ) ≤
      2 ^ (2 ^ b + b * m) * (16 * andreevVarianceProxy b m / 2 ^ b *
        exp (-((R : ℝ) ^ 2 / (16 * andreevVarianceProxy b m)))) := by
  simpa only [andreevSubcubeEval_self] using
    card_andreevTruncatedVote_ne_subcubeEval_le_exp le_rfl m R

/-- **Part 2 of Thm. 7 at the level of the vote** (`q < N`): the truncated vote agrees with
`andreev b m` on at least a `1 / 2 + 1 / (2 √(2 L)) - (16 v / q) exp (-R² / (16 v))` fraction of
the inputs, for `q = 2 ^ r` and `L = N / q`. -/
theorem two_pow_mul_sub_le_card_andreevTruncatedVote_eq_andreev {b r : ℕ} (hr : r < b)
    (m R : ℕ) :
    (2 ^ (2 ^ b + b * m) : ℝ) * (1 / 2 + 1 / (2 * Real.sqrt (2 * 2 ^ (b - r))) -
        16 * andreevVarianceProxy b m / 2 ^ r *
          exp (-((R : ℝ) ^ 2 / (16 * andreevVarianceProxy b m)))) ≤
      (#{w : BitString (2 ^ b + b * m) | andreevTruncatedVote b m r R w = andreev b m w} : ℝ) := by
  have hvote := two_pow_mul_le_card_andreevSubcubeEval_eq_andreev hr m
  have hne := card_andreevTruncatedVote_ne_subcubeEval_le_exp hr.le m R
  have hsplit : (#{w : BitString (2 ^ b + b * m) |
      andreevSubcubeEval b m r w = andreev b m w} : ℝ) ≤
      #{w : BitString (2 ^ b + b * m) | andreevTruncatedVote b m r R w = andreev b m w} +
        #{w : BitString (2 ^ b + b * m) |
          andreevTruncatedVote b m r R w ≠ andreevSubcubeEval b m r w} := by
    refine mod_cast (card_le_card fun w hw => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_univ, true_and, mem_union] at hw ⊢
    exact (em _).imp (·.trans hw) id
  nlinarith

/-! ### Choosing the radius -/

/-- The radius `R = ⌈4 √(v log (16 v / (q δ)))⌉` for `q = 2 ^ r`, which makes the truncation lose
at most a `δ` fraction (`andreevTruncationRadius_spec`). -/
noncomputable def andreevTruncationRadius (b m r : ℕ) (δ : ℝ) : ℕ :=
  ⌈4 * Real.sqrt (andreevVarianceProxy b m *
    Real.log (16 * andreevVarianceProxy b m / (2 ^ r * δ)))⌉₊

/-- With the radius `andreevTruncationRadius b m r δ`, the truncation loss
`(16 v / q) exp (-R² / (16 v))` is at most `δ`. -/
theorem andreevTruncationRadius_spec (b m r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    16 * andreevVarianceProxy b m / 2 ^ r *
        exp (-((andreevTruncationRadius b m r δ : ℝ) ^ 2 / (16 * andreevVarianceProxy b m))) ≤
      δ := by
  set v := andreevVarianceProxy b m
  set R := andreevTruncationRadius b m r δ
  have hv : 0 < v := lt_of_lt_of_le one_pos (one_le_andreevVarianceProxy b m)
  have hq : (0 : ℝ) < 2 ^ r := by positivity
  set L := Real.log (16 * v / (2 ^ r * δ))
  have hratio : 0 < 16 * v / (2 ^ r * δ) := by positivity
  rcases le_or_gt L 0 with hL | hL
  · -- `16 v / (q δ) ≤ 1`.
    have h1 : 16 * v / (2 ^ r * δ) ≤ 1 := by
      have := Real.exp_le_exp.mpr hL
      rwa [Real.exp_log hratio, exp_zero] at this
    have h2 : 16 * v / 2 ^ r ≤ δ := by
      rw [div_le_one (by positivity)] at h1
      rw [div_le_iff₀ hq]
      linarith
    have h3 : exp (-((R : ℝ) ^ 2 / (16 * v))) ≤ 1 := by
      rw [exp_le_one_iff, neg_nonpos]
      positivity
    calc 16 * v / 2 ^ r * exp (-((R : ℝ) ^ 2 / (16 * v))) ≤ 16 * v / 2 ^ r * 1 := by gcongr
      _ ≤ δ := by linarith
  · -- `R² ≥ 16 v L`.
    have hR : 4 * Real.sqrt (v * L) ≤ R := Nat.le_ceil _
    have hR2 : 16 * (v * L) ≤ (R : ℝ) ^ 2 := by
      have h0 : 0 ≤ 4 * Real.sqrt (v * L) := by positivity
      have := pow_le_pow_left₀ h0 hR 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at this
      linarith
    rw [show (R : ℝ) ^ 2 / (16 * v) = (1 / (16 * v)) * (R : ℝ) ^ 2 by ring]
    exact Real.mul_exp_neg_le_of_log le_rfl (by positivity) (by positivity) hδ
      (by rw [div_div, div_div_eq_mul_div, div_one]; linarith)

/-- **Part 1 of Thm. 7 at the level of the vote**: with the radius
`R = andreevTruncationRadius b m b δ`, the truncated vote at `r = k` differs from `andreev b m` on
at most a `δ` fraction of the inputs. -/
theorem card_andreevTruncatedVote_ne_andreev_le_of_radius (b m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (#{w : BitString (2 ^ b + b * m) |
        andreevTruncatedVote b m b (andreevTruncationRadius b m b δ) w ≠ andreev b m w} : ℝ) ≤
      δ * 2 ^ (2 ^ b + b * m) := by
  refine (card_andreevTruncatedVote_ne_andreev_le b m _).trans ?_
  rw [mul_comm δ]
  exact mul_le_mul_of_nonneg_left (andreevTruncationRadius_spec b m b hδ) (by positivity)

/-- **Part 2 of Thm. 7 at the level of the vote**: if `32 ε² N ≤ q = 2 ^ r < N` and `ε > 0`, then
with the radius `R = andreevTruncationRadius b m r ε` the truncated vote agrees with `andreev b m`
on at least a `1 / 2 + ε` fraction of the inputs: the vote's advantage is at least `2 ε`, and
truncation loses at most `ε`. -/
theorem half_add_mul_le_card_andreevTruncatedVote_eq_andreev {b r : ℕ} (hr : r < b) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hq : 32 * ε ^ 2 * 2 ^ b ≤ 2 ^ r) :
    (1 / 2 + ε) * 2 ^ (2 ^ b + b * m) ≤
      (#{w : BitString (2 ^ b + b * m) |
        andreevTruncatedVote b m r (andreevTruncationRadius b m r ε) w = andreev b m w} : ℝ) := by
  refine le_trans ?_ (two_pow_mul_sub_le_card_andreevTruncatedVote_eq_andreev hr m _)
  have hloss := andreevTruncationRadius_spec b m r hε
  -- The vote's advantage `1 / (2 √(2 L))` is at least `2 ε`.
  set t := Real.sqrt (2 * 2 ^ (b - r))
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hpow : (2 : ℝ) ^ (b - r) * 2 ^ r = 2 ^ b := by
    rw [← pow_add, Nat.sub_add_cancel hr.le]
  have ht2 : t ^ 2 = 2 * 2 ^ (b - r) := Real.sq_sqrt (by positivity)
  have h4 : 4 * ε * t ≤ 1 := by
    have h16 : (4 * ε * t) ^ 2 ≤ 1 := by
      have hr0 : (0 : ℝ) < 2 ^ r := by positivity
      rw [mul_pow, ht2]
      have : 16 * ε ^ 2 * (2 * 2 ^ (b - r)) * 2 ^ r ≤ 1 * 2 ^ r := by nlinarith
      nlinarith
    nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hε) ht]
  have hadv : 2 * ε ≤ 1 / (2 * t) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hn : (0 : ℝ) < 2 ^ (2 ^ b + b * m) := by positivity
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) hn.le

end Cslib.Circuits.Boolean.WeightedThreshold

end

/-! ## Truncated depth-two circuits -/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open BitString Finset Real

/-! ### The circuit -/

/-- A bottom gate of `andreevTruncatedCircuit b m r R`, the indicator `[θ_k ≤ X_S ± D_S]`. -/
structure AndreevTruncatedBottomIndex (b r R : ℕ) where
  /-- The nonempty prefix subset `S`. -/
  subset : Finset (Fin b)
  /-- `S` is a nonempty subset of the first `r` blocks. -/
  mem : subset ∈ andreevPrefixSubsetsNonempty b r
  /-- The reflected form: `X_S + D_S` for `true` and `X_S - D_S` for `false`. -/
  form : Bool
  /-- The step `k < 2 R + 2` of the staircase of `f_R`. -/
  step : Fin (2 * R + 2)

/-- The bottom-gate index as a triple of a subset, a form and a step. -/
def AndreevTruncatedBottomIndex.equivProd (b r R : ℕ) :
    AndreevTruncatedBottomIndex b r R ≃
      {S : Finset (Fin b) // S ∈ andreevPrefixSubsetsNonempty b r} × Bool × Fin (2 * R + 2) where
  toFun i := (⟨i.subset, i.mem⟩, i.form, i.step)
  invFun := fun ⟨⟨S, hS⟩, τ, k⟩ => ⟨S, hS, τ, k⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance (b r R : ℕ) : Fintype (AndreevTruncatedBottomIndex b r R) :=
  Fintype.ofEquiv _ (AndreevTruncatedBottomIndex.equivProd b r R).symm

theorem card_andreevTruncatedBottomIndex (b r R : ℕ) :
    Fintype.card (AndreevTruncatedBottomIndex b r R) =
      4 * #(andreevPrefixSubsetsNonempty b r) * (R + 1) := by
  rw [Fintype.card_congr (AndreevTruncatedBottomIndex.equivProd b r R)]
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Fintype.card_fin]; ring

/-- Numbering of the bottom gates of `andreevTruncatedCircuit b m r R`. -/
noncomputable def andreevTruncatedBottomEquiv (b r R : ℕ) :
    AndreevTruncatedBottomIndex b r R ≃ Fin (4 * #(andreevPrefixSubsetsNonempty b r) * (R + 1)) :=
  Fintype.equivFinOfCardEq (card_andreevTruncatedBottomIndex b r R)

/-- The shift `±(|S| m / 2 - ⌊|S| m / 2⌋)` of the reflected form `X_S ± D_S` from its centred
weighted bit sum (`cast_andreevReflectedForm_eq`). -/
noncomputable def andreevReflectedOffset {b : ℕ} (m : ℕ) (S : Finset (Fin b)) (τ : Bool) : ℝ :=
  (if τ then 1 else -1) * ((#S * m : ℝ) / 2 - andreevWindowCenter m S)

/-- The bottom gate `[θ_k ≤ X_S ± D_S]` of `andreevTruncatedCircuit b m r R`, as a gate on all
inputs with weights `andreevReflectedWeight`. -/
noncomputable abbrev andreevTruncatedBottomOp (b m r R : ℕ)
    (j : Fin (4 * #(andreevPrefixSubsetsNonempty b r) * (R + 1))) : Op :=
  let idx := (andreevTruncatedBottomEquiv b r R).symm j
  { arity := 2 ^ b + b * m
    weight := andreevReflectedWeight b m idx.subset idx.form
    threshold := (altLinearTruncThreshold R idx.step : ℝ) -
      andreevReflectedOffset m idx.subset idx.form +
        (∑ i, andreevReflectedWeight b m idx.subset idx.form i) / 2 }

/-- The weight of the output gate on bottom gate `(S, τ, k)`: `-η_S (f_R(θ_k) - f_R(θ_k - 1))`. -/
noncomputable def andreevTruncatedTopWeight (b m r R : ℕ)
    (j : Fin (4 * #(andreevPrefixSubsetsNonempty b r) * (R + 1))) : ℝ :=
  -((andreevReflectionSign m ((andreevTruncatedBottomEquiv b r R).symm j).subset *
    altLinearTruncStep R ((andreevTruncatedBottomEquiv b r R).symm j).step : ℤ) : ℝ)

/-- The input weights of the output gate: `4` on the table bits (the affine term `-2 X_∅`) and `0`
on the address bits. -/
noncomputable def andreevTruncatedInputWeight (b m : ℕ) : Fin (2 ^ b + b * m) → ℝ :=
  Fin.addCases (fun _ => 4) (fun _ => 0)

/-- **The truncated circuit** (preprint, proof of Thm. 7): a depth-two threshold circuit with
`4 (2 ^ r - 1) (R + 1)` sign-coherent bottom gates `[θ_k ≤ X_S ± D_S]` and an output gate that
also reads the table bits. It computes the truncated vote `andreevTruncatedVote b m r R`
(`eval_andreevTruncatedCircuit`). -/
noncomputable def andreevTruncatedCircuit (b m r R : ℕ) : Circuit signature (2 ^ b + b * m) 1 :=
  depthTwoInputs (andreevTruncatedBottomOp b m r R) (fun _ => id)
    (andreevTruncatedTopWeight b m r R) (andreevTruncatedInputWeight b m)
    ((1 - andreevVoteThreshold b r + 2 * 2 ^ b : ℤ) : ℝ)

/-- Bottom gate `(S, τ, k)` outputs `[θ_k ≤ X_S ± D_S]`. -/
theorem interpretation_andreevTruncatedBottomOp (b m r R : ℕ)
    (j : Fin (4 * #(andreevPrefixSubsetsNonempty b r) * (R + 1)))
    (w : BitString (2 ^ b + b * m)) :
    interpretation (andreevTruncatedBottomOp b m r R j) w =
      let idx := (andreevTruncatedBottomEquiv b r R).symm j
      decide (altLinearTruncThreshold R idx.step ≤
        andreevReflectedForm b m idx.subset idx.form w) := by
  set idx := (andreevTruncatedBottomEquiv b r R).symm j
  have hU := cast_andreevReflectedForm_eq b m idx.subset idx.form w
  have hsum : ∑ i, andreevReflectedWeight b m idx.subset idx.form i * (((w i).toNat : ℝ) - 1 / 2) =
      ∑ i, andreevReflectedWeight b m idx.subset idx.form i * ((w i).toNat : ℝ) -
        (∑ i, andreevReflectedWeight b m idx.subset idx.form i) / 2 := by sum_ring
  simp only [interpretation, andreevTruncatedBottomOp, decide_eq_decide, ← @Int.cast_le ℝ, hU, hsum]
  refine sub_nonneg.symm.trans ((iff_of_eq (congrArg (0 ≤ ·) ?_)).trans sub_nonneg)
  dsimp only [andreevReflectedOffset]; ring

/-- The truncated score in staircase form:
`P_R = 2 X_∅ + ∑_{S, τ, k} η_S (f_R(θ_k) - f_R(θ_k - 1)) [θ_k ≤ X_S ± D_S]`. -/
theorem andreevTruncatedScore_eq_sum (b m r R : ℕ) (w : BitString (2 ^ b + b * m)) :
    andreevTruncatedScore b m r R w = 2 * andreevTableScore b m ∅ w +
      ∑ idx : AndreevTruncatedBottomIndex b r R,
        andreevReflectionSign m idx.subset * altLinearTruncStep R idx.step *
          (decide (altLinearTruncThreshold R idx.step ≤
            andreevReflectedForm b m idx.subset idx.form w)).toNat := by
  rw [andreevTruncatedScore, ← (AndreevTruncatedBottomIndex.equivProd b r R).symm.sum_comp,
    Fintype.sum_prod_type, ← sum_coe_sort]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, altLinearTrunc_eq_sum,
    altLinearTrunc_eq_sum, mul_add, mul_sum, mul_sum]
  simp only [altLinearTruncStep, altLinearTruncThreshold, mul_assoc]; rfl

/-- The table score of `∅` is `N - 2 ∑_c x_c`. -/
private theorem cast_andreevTableScore_empty (b m : ℕ) (w : BitString (2 ^ b + b * m)) :
    (andreevTableScore b m ∅ w : ℝ) =
      2 ^ b - 2 * ∑ idx : Fin (2 ^ b), ((w (Fin.castAdd (b * m) idx)).toNat : ℝ) := by
  rw [andreevTableScore, Int.cast_sum, ← (BitString.equivFin b).sum_comp]
  simp only [chi_empty, one_mul, andreevTable, andreevTableIndex, Int.cast_sub, Int.cast_one,
    Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, sum_sub_distrib, sum_const, card_univ,
    BitString.card, nsmul_eq_mul, mul_one, ← mul_sum]
  push_cast; ring

/-- **The truncated circuit computes the truncated vote.** -/
theorem eval_andreevTruncatedCircuit (b m r R : ℕ) (w : BitString (2 ^ b + b * m)) (o : Fin 1) :
    (andreevTruncatedCircuit b m r R).eval interpretation w o = andreevTruncatedVote b m r R w := by
  rw [andreevTruncatedCircuit, eval_depthTwoInputs, andreevTruncatedVote]
  simp only [id, interpretation_andreevTruncatedBottomOp]
  have htop : ∑ j, andreevTruncatedTopWeight b m r R j *
      ((let idx := (andreevTruncatedBottomEquiv b r R).symm j
        decide (altLinearTruncThreshold R idx.step ≤
          andreevReflectedForm b m idx.subset idx.form w)).toNat : ℝ) =
      -((andreevTruncatedScore b m r R w - 2 * andreevTableScore b m ∅ w : ℤ) : ℝ) := by
    rw [andreevTruncatedScore_eq_sum, add_sub_cancel_left,
      ← (andreevTruncatedBottomEquiv b r R).symm.sum_comp]
    sum_ring [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_neg, andreevTruncatedTopWeight]
  have hinput : ∑ i, andreevTruncatedInputWeight b m i * ((w i).toNat : ℝ) =
      2 * 2 ^ b - 2 * (andreevTableScore b m ∅ w : ℝ) := by
    rw [cast_andreevTableScore_empty, Fin.sum_univ_add]
    sum_ring [andreevTruncatedInputWeight, Fin.addCases_left, Fin.addCases_right, zero_mul,
      sum_const_zero]
  rw [htop, hinput, decide_eq_decide]
  refine Iff.trans ?_ (by omega : 1 - andreevVoteThreshold b r ≤
    -andreevTruncatedScore b m r R w ↔ _)
  rw [← @Int.cast_le ℝ]
  constructor <;> intro h <;> cast_linarith only [h]

/-- `andreevTruncatedCircuit b m r R` has `4 (2 ^ r - 1) (R + 1)` bottom gates and one output
gate. -/
theorem size_andreevTruncatedCircuit {b r : ℕ} (hr : r ≤ b) (m R : ℕ) :
    (andreevTruncatedCircuit b m r R).size = 4 * (2 ^ r - 1) * (R + 1) + 1 := by
  rw [andreevTruncatedCircuit, size_depthTwoInputs, card_andreevPrefixSubsetsNonempty hr]

theorem depth_andreevTruncatedCircuit_le (b m r R : ℕ) :
    (andreevTruncatedCircuit b m r R).depth ≤ 2 :=
  depth_depthTwoInputs_le _ _ _ _ _

/-- `andreevTruncatedCircuit b m r R` has at most `(G + 1) n + G + 1 + n` active wires for
`G = 4 (2 ^ r - 1) (R + 1)` bottom gates and `n = N + k m` inputs. -/
theorem wireCount_andreevTruncatedCircuit_le {b r : ℕ} (hr : r ≤ b) (m R : ℕ) :
    (andreevTruncatedCircuit b m r R).wireCount ≤
      (4 * (2 ^ r - 1) * (R + 1) + 1) * (2 ^ b + b * m) +
        (4 * (2 ^ r - 1) * (R + 1) + 1 + (2 ^ b + b * m)) := by
  rw [andreevTruncatedCircuit, ← card_andreevPrefixSubsetsNonempty hr]
  exact wireCount_depthTwoInputs_le (andreevTruncatedBottomOp b m r R) (fun _ => id)
    (andreevTruncatedTopWeight b m r R) (andreevTruncatedInputWeight b m)
    ((1 - andreevVoteThreshold b r + 2 * 2 ^ b : ℤ) : ℝ) (A := 2 ^ b + b * m) fun _ => le_rfl

/-- **The bottom gates are sign-coherent**: inside every address block, the weights of a bottom
gate are all `1`, all `-1` or all `0`. -/
theorem isSignCoherent_andreevTruncatedBottomOp (b m r R : ℕ)
    (j : Fin (4 * #(andreevPrefixSubsetsNonempty b r) * (R + 1))) :
    IsSignCoherent (andreevBlockVar b m) (argWeight (andreevTruncatedBottomOp b m r R j) id) := by
  rw [argWeight_id]
  intro i
  simp only [andreevReflectedWeight, andreevBlockVar, Fin.addCases_right, Equiv.symm_apply_apply]
  by_cases hi : i ∈ ((andreevTruncatedBottomEquiv b r R).symm j).subset <;>
    cases ((andreevTruncatedBottomEquiv b r R).symm j).form
  · exact .inr fun _ => by simp [hi]
  all_goals exact .inl fun _ => by simp [hi]

/-! ### Theorem 7 -/

/-- **Disagreement of the truncated circuit with the subcube vote**: on at most a
`(16 v / q) exp (-R² / (16 v))` fraction of the inputs. -/
theorem card_eval_andreevTruncatedCircuit_ne_subcubeEval_le {b r : ℕ} (hr : r ≤ b) (m R : ℕ) :
    (#{w : BitString (2 ^ b + b * m) |
        (andreevTruncatedCircuit b m r R).eval interpretation w 0 ≠ andreevSubcubeEval b m r w} :
        ℝ) ≤
      2 ^ (2 ^ b + b * m) * (16 * andreevVarianceProxy b m / 2 ^ r *
        exp (-((R : ℝ) ^ 2 / (16 * andreevVarianceProxy b m)))) := by
  simpa only [eval_andreevTruncatedCircuit] using
    card_andreevTruncatedVote_ne_subcubeEval_le_exp hr m R

/-- **Thm. 7, Part 1, explicit form**: for `δ > 0`, the truncated circuit at `q = N` with radius
`R = andreevTruncationRadius b m b δ` differs from `andreev b m` on at most a `δ` fraction of the
inputs. It has `4 (N - 1) (R + 1) + 1` gates (`size_andreevTruncatedCircuit`) and
sign-coherent bottom gates (`isSignCoherent_andreevTruncatedBottomOp`). -/
theorem card_eval_andreevTruncatedCircuit_ne_andreev_le (b m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (#{w : BitString (2 ^ b + b * m) |
        (andreevTruncatedCircuit b m b (andreevTruncationRadius b m b δ)).eval interpretation w 0 ≠
          andreev b m w} : ℝ) ≤
      δ * 2 ^ (2 ^ b + b * m) := by
  simpa only [eval_andreevTruncatedCircuit] using
    card_andreevTruncatedVote_ne_andreev_le_of_radius b m hδ

/-- **Thm. 7, Part 2, explicit form**: if `32 ε² N ≤ q = 2 ^ r < N` and `ε > 0`, the truncated
circuit with radius `R = andreevTruncationRadius b m r ε` agrees with `andreev b m` on at least a
`1 / 2 + ε` fraction of the inputs. -/
theorem half_add_mul_le_card_eval_andreevTruncatedCircuit_eq_andreev {b r : ℕ} (hr : r < b)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) (hq : 32 * ε ^ 2 * 2 ^ b ≤ 2 ^ r) :
    (1 / 2 + ε) * 2 ^ (2 ^ b + b * m) ≤
      (#{w : BitString (2 ^ b + b * m) |
        (andreevTruncatedCircuit b m r (andreevTruncationRadius b m r ε)).eval interpretation w 0 =
          andreev b m w} : ℝ) := by
  simpa only [eval_andreevTruncatedCircuit] using
    half_add_mul_le_card_andreevTruncatedVote_eq_andreev hr m hε hq

/-- The radius is at most `4 √(v log (16 v / (q δ))) + 1`. -/
theorem andreevTruncationRadius_le (b m r : ℕ) (δ : ℝ) :
    (andreevTruncationRadius b m r δ : ℝ) ≤
      4 * Real.sqrt (andreevVarianceProxy b m *
        Real.log (16 * andreevVarianceProxy b m / (2 ^ r * δ))) + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

/-- At balance (`k m = N`), `v = 5 N / 4`. -/
private theorem andreevVarianceProxy_of_balanced {b m : ℕ} (hbal : b * m = 2 ^ b) :
    andreevVarianceProxy b m = 5 / 4 * 2 ^ b := by
  rw [andreevVarianceProxy, ← Nat.cast_mul, hbal, Nat.cast_pow, Nat.cast_ofNat]; ring

private theorem balanced_radius_le {b m r : ℕ} (hbal : b * m = 2 ^ b)
    {δ L A C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hA : 20 * A ≤ C ^ 2)
    (hlog : Real.log (16 * andreevVarianceProxy b m / (2 ^ r * δ)) ≤ A * L) :
    (andreevTruncationRadius b m r δ : ℝ) ≤ C * Real.sqrt (2 ^ b * L) + 1 := by
  refine (andreevTruncationRadius_le b m r δ).trans (add_le_add_left ?_ 1)
  rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 4 by norm_num), ← Real.sqrt_mul (sq_nonneg _),
    ← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [andreevVarianceProxy_of_balanced hbal] at hlog ⊢
  linarith only [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 20 * (2 : ℝ) ^ b),
    mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ (2 : ℝ) ^ b * L)]

private theorem size_andreevTruncatedCircuit_real_le {b r : ℕ} (hr : r ≤ b) (m R : ℕ) :
    ((andreevTruncatedCircuit b m r R).size : ℝ) ≤ 4 * (2 : ℝ) ^ r * (R + 1) + 1 := by
  rw [size_andreevTruncatedCircuit hr]
  cast_nlinarith [Nat.sub_le (2 ^ r) 1]

/-- **Thm. 7, Part 1, at balance**: if `k m = N` and `0 < δ ≤ 1 / 2`, the truncated circuit with
radius `andreevTruncationRadius b m b δ` has at most `64 n √(n log (1 / δ))` gates, so
`O(n ^ (3 / 2) √(log (1 / δ)))`. -/
theorem size_andreevTruncatedCircuit_le_of_balanced {b m : ℕ} (hbal : b * m = 2 ^ b) {δ : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ((andreevTruncatedCircuit b m b (andreevTruncationRadius b m b δ)).size : ℝ) ≤
      64 * (2 ^ b + b * m : ℕ) * Real.sqrt ((2 ^ b + b * m : ℕ) * Real.log (1 / δ)) := by
  set N : ℝ := 2 ^ b
  set L := Real.log (1 / δ)
  have hv : andreevVarianceProxy b m = 5 / 4 * N := andreevVarianceProxy_of_balanced hbal
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hL : Real.log 2 ≤ L :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ]; linarith only [hδ2])
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hL2 : (1 : ℝ) / 2 ≤ L := hl2.trans hL
  -- `log (20 / δ) ≤ 6 L`, as `log 20 ≤ log 32 = 5 log 2`.
  have h20 : Real.log (16 * andreevVarianceProxy b m / (2 ^ b * δ)) ≤ 6 * L := by
    rw [hv, show 16 * (5 / 4 * N) / (2 ^ b * δ) = 20 * (1 / δ) by simp only [N]; field_simp; ring,
      Real.log_mul (by norm_num) (by positivity)]
    have hlog20 : Real.log 20 ≤ 5 * Real.log 2 := by
      simpa using Real.log_le_log (by norm_num) (show (20 : ℝ) ≤ 2 ^ 5 by norm_num)
    linarith only [hL, hl2, hlog20]
  set R := andreevTruncationRadius b m b δ
  have hNL : 1 / 2 ≤ N * L := by
    simpa only [one_mul] using mul_le_mul hN hL2 (by norm_num) (by linarith only [hN])
  have hR : (R : ℝ) ≤ 11 * Real.sqrt (N * L) + 1 :=
    balanced_radius_le hbal (by linarith only [hL2]) (by norm_num) (by norm_num) h20
  have hX : 1 / 2 ≤ Real.sqrt (N * L) := by
    rw [Real.le_sqrt (by norm_num) (by linarith only [hNL])]
    linarith only [hNL]
  calc ((andreevTruncatedCircuit b m b R).size : ℝ) ≤ 4 * N * (R + 1) + 1 :=
        size_andreevTruncatedCircuit_real_le le_rfl m R
    _ ≤ 64 * N * Real.sqrt (N * L) := by
        have hR' : (R : ℝ) + 1 ≤ 15 * Real.sqrt (N * L) := by linarith only [hR, hX]
        have h1 : 1 / 2 ≤ N * Real.sqrt (N * L) := by
          simpa only [one_mul] using mul_le_mul hN hX (by norm_num) (by linarith only [hN])
        linarith only [mul_le_mul_of_nonneg_left hR' (by linarith only [hN] : (0 : ℝ) ≤ 4 * N), h1]
    _ ≤ 64 * (2 ^ b + b * m : ℕ) * Real.sqrt ((2 ^ b + b * m : ℕ) * L) := by
        have hn : N ≤ ((2 ^ b + b * m : ℕ) : ℝ) := by
          simp only [N]; exact_mod_cast Nat.le_add_right _ _
        have hL0 : 0 ≤ L := by linarith only [hL2]
        gcongr

/-- Every real number is at most some power of two. -/
theorem exists_le_two_pow (x : ℝ) : ∃ r : ℕ, x ≤ 2 ^ r :=
  (pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)).imp fun _ h => h.le

/-- The least `r` with `32 ε² N ≤ 2 ^ r`: the number of characters kept in Part 2. -/
noncomputable def andreevVoteLevel (b : ℕ) (ε : ℝ) : ℕ :=
  Nat.find (exists_le_two_pow (32 * ε ^ 2 * 2 ^ b))

theorem le_two_pow_andreevVoteLevel (b : ℕ) (ε : ℝ) :
    32 * ε ^ 2 * 2 ^ b ≤ 2 ^ andreevVoteLevel b ε :=
  Nat.find_spec (exists_le_two_pow _)

theorem andreevVoteLevel_le {b k : ℕ} {ε : ℝ} (h : 32 * ε ^ 2 * 2 ^ b ≤ 2 ^ k) :
    andreevVoteLevel b ε ≤ k :=
  Nat.find_min' (exists_le_two_pow _) h

/-- For `1 / √N ≤ ε ≤ 1 / 8`, the vote level satisfies `r < k` and `2 ^ r ≤ 64 ε² N`. -/
theorem andreevVoteLevel_spec {b : ℕ} {ε : ℝ} (hε : 1 / Real.sqrt (2 ^ b) ≤ ε)
    (hε8 : ε ≤ 1 / 8) :
    andreevVoteLevel b ε < b ∧ (2 : ℝ) ^ andreevVoteLevel b ε ≤ 64 * ε ^ 2 * 2 ^ b := by
  have hN : (0 : ℝ) < 2 ^ b := by positivity
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hεN : 1 ≤ ε ^ 2 * 2 ^ b := by
    have h := pow_le_pow_left₀ (by positivity) hε 2
    rwa [div_pow, Real.sq_sqrt hN.le, one_pow, div_le_iff₀ hN] at h
  have hε2 : ε ^ 2 ≤ 1 / 64 := (pow_le_pow_left₀ hε0.le hε8 2).trans_eq (by norm_num)
  set r := andreevVoteLevel b ε
  -- `b ≥ 1`, as `N ≥ 64`.
  have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr fun hb0 => by
    rw [hb0, pow_zero, mul_one] at hεN
    linarith only [hεN, hε2]
  constructor
  · -- `32 ε² N ≤ N / 2 = 2 ^ (b - 1)`.
    have hle : r ≤ b - 1 := andreevVoteLevel_le (by
      rw [show (2 : ℝ) ^ b = 2 * 2 ^ (b - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hb]]
      linarith only [mul_le_mul_of_nonneg_right hε2 (by positivity : (0 : ℝ) ≤ 2 ^ (b - 1))])
    omega
  · rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · simp only [hr0, pow_zero]; linarith only [hεN]
    · have hlt : ¬ 32 * ε ^ 2 * 2 ^ b ≤ (2 : ℝ) ^ (r - 1) := fun h =>
        absurd (andreevVoteLevel_le h) (by omega)
      rw [show (2 : ℝ) ^ r = 2 * 2 ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel hr0]]
      linarith only [lt_of_not_ge hlt]

/-- **Thm. 7, Part 2, at balance**: if `k m = N` and `1 / √N ≤ ε ≤ 1 / 8`, the truncated circuit
with `r = andreevVoteLevel b ε` and radius `andreevTruncationRadius b m r ε` agrees with
`andreev b m` on at least a `1 / 2 + ε` fraction of the inputs, has at most
`2600 ε² n √(n log (1 / ε))` gates and at most `5300 ε² n² √(n log (1 / ε))` active wires, so
`O(ε² n ^ (3 / 2) √(log (1 / ε)))` gates and `O(ε² n ^ (5 / 2) √(log (1 / ε)))` wires. -/
theorem andreevTruncatedCircuit_part_two_of_balanced {b m : ℕ} (hbal : b * m = 2 ^ b) {ε : ℝ}
    (hε : 1 / Real.sqrt (2 ^ b) ≤ ε) (hε8 : ε ≤ 1 / 8) :
    let r := andreevVoteLevel b ε
    let C := andreevTruncatedCircuit b m r (andreevTruncationRadius b m r ε)
    let n : ℝ := (2 ^ b + b * m : ℕ)
    (1 / 2 + ε) * 2 ^ (2 ^ b + b * m) ≤
        (#{w : BitString (2 ^ b + b * m) | C.eval interpretation w 0 = andreev b m w} : ℝ) ∧
      (C.size : ℝ) ≤ 2600 * ε ^ 2 * n * Real.sqrt (n * Real.log (1 / ε)) ∧
      (C.wireCount : ℝ) ≤ 5300 * ε ^ 2 * n ^ 2 * Real.sqrt (n * Real.log (1 / ε)) := by
  intro r C n
  obtain ⟨hrb, hq⟩ := andreevVoteLevel_spec hε hε8
  set N : ℝ := 2 ^ b
  have hv : andreevVarianceProxy b m = 5 / 4 * N := andreevVarianceProxy_of_balanced hbal
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hεN : 1 ≤ ε ^ 2 * N := by
    have h := pow_le_pow_left₀ (by positivity) hε 2
    rwa [div_pow, Real.sq_sqrt (by positivity), one_pow, div_le_iff₀ (by positivity)] at h
  have hq32 : 32 * ε ^ 2 * N ≤ 2 ^ r := le_two_pow_andreevVoteLevel b ε
  set L := Real.log (1 / ε)
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hL : 3 * Real.log 2 ≤ L := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by norm_num)
      (show (2 : ℝ) ^ 3 ≤ 1 / ε by rw [le_div_iff₀ hε0]; linarith only [hε8])
  have hL1 : 1 ≤ L := by linarith only [hL, hl2]
  refine ⟨half_add_mul_le_card_eval_andreevTruncatedCircuit_eq_andreev hrb m hε0 hq32, ?_⟩
  -- The radius: `16 v / (q ε) ≤ 5 / (8 ε³) ≤ ε⁻³`, so `R ≤ 8 √(N L) + 1`.
  set R := andreevTruncationRadius b m r ε
  have hlog : Real.log (16 * andreevVarianceProxy b m / (2 ^ r * ε)) ≤ 3 * L := by
    rw [hv]
    have hle : 16 * (5 / 4 * N) / (2 ^ r * ε) ≤ (1 / ε) ^ 3 := by
      rw [div_le_iff₀ (by positivity),
        show (1 / ε) ^ 3 * (2 ^ r * ε) = 2 ^ r / ε ^ 2 by field_simp,
        le_div_iff₀ (by positivity)]
      linarith only [hq32, hεN]
    calc Real.log (16 * (5 / 4 * N) / (2 ^ r * ε)) ≤ Real.log ((1 / ε) ^ 3) := by gcongr
      _ = 3 * L := by rw [Real.log_pow]; push_cast; ring
  have hNL1 : 1 ≤ N * L := one_le_mul_of_one_le_of_one_le hN hL1
  have hR : (R : ℝ) ≤ 8 * Real.sqrt (N * L) + 1 :=
    balanced_radius_le hbal (by linarith only [hL1]) (by norm_num) (by norm_num) hlog
  have hX : 1 ≤ Real.sqrt (N * L) := Real.one_le_sqrt.2 hNL1
  have hn : N ≤ n := by simp only [N, n]; exact_mod_cast Nat.le_add_right _ _
  have hL0 : 0 ≤ L := by linarith only [hL1]
  -- Gates: `G + 1 ≤ 4 q (R + 1) + 1 ≤ 2600 ε² N √(N L)`.
  have hsize : (C.size : ℝ) ≤ 2600 * ε ^ 2 * N * Real.sqrt (N * L) := by
    refine (size_andreevTruncatedCircuit_real_le hrb.le m R).trans ?_
    have hG : 4 * (2 : ℝ) ^ r * (R + 1) ≤ 4 * (64 * ε ^ 2 * N) * (R + 1) := by gcongr
    have hR' : (R : ℝ) + 1 ≤ 10 * Real.sqrt (N * L) := by linarith only [hR, hX]
    have h1 : 1 ≤ ε ^ 2 * N * Real.sqrt (N * L) := one_le_mul_of_one_le_of_one_le hεN hX
    linarith only [hG, h1,
      mul_le_mul_of_nonneg_left hR' (by positivity : (0 : ℝ) ≤ 256 * ε ^ 2 * N)]
  have hsize' : (C.size : ℝ) ≤ 2600 * ε ^ 2 * n * Real.sqrt (n * L) := hsize.trans (by gcongr)
  refine ⟨hsize', ?_⟩
  -- Wires: `(G + 1) n + G + 1 + n ≤ (G + 1) (n + 1) + n`.
  have hw' : (C.wireCount : ℝ) ≤ (C.size : ℝ) * n + C.size + n := by
    dsimp only [n]
    exact_mod_cast (wireCount_andreevTruncatedCircuit_le hrb.le m R).trans_eq
      (by rw [size_andreevTruncatedCircuit hrb.le m R]; omega)
  have hn1 : 1 ≤ n := hN.trans hn
  have hεn : 1 ≤ ε ^ 2 * n := hεN.trans (by gcongr)
  have hX' : 1 ≤ Real.sqrt (n * L) := hX.trans (by gcongr)
  have hterm1 : (C.size : ℝ) * n + C.size ≤ 5200 * (ε ^ 2 * n ^ 2 * Real.sqrt (n * L)) := by
    calc (C.size : ℝ) * n + C.size = (C.size : ℝ) * (n + 1) := by ring
      _ ≤ (C.size : ℝ) * (2 * n) :=
          mul_le_mul_of_nonneg_left (by linarith only [hn1]) (Nat.cast_nonneg _)
      _ ≤ 2600 * ε ^ 2 * n * Real.sqrt (n * L) * (2 * n) := by gcongr
      _ = 5200 * (ε ^ 2 * n ^ 2 * Real.sqrt (n * L)) := by ring
  have hterm2 : n ≤ ε ^ 2 * n ^ 2 * Real.sqrt (n * L) := by
    calc n = 1 * n * 1 := by ring
      _ ≤ (ε ^ 2 * n) * n * Real.sqrt (n * L) := by gcongr
      _ = ε ^ 2 * n ^ 2 * Real.sqrt (n * L) := by ring
  linarith only [hw', hterm1, hterm2]

end Cslib.Circuits.Boolean.WeightedThreshold

end
