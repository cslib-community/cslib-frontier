/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Andreev
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.ThresholdCounting
public import CslibFrontier.Foundations.Combinatorics.CornerCutting
public import CslibFrontier.Foundations.Combinatorics.CubeSplitting
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.FiberCount
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Foundations.Combinatorics.ApproximateMajority
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Foundations.Data.Finset.CardCover
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Depth-two threshold circuit lower bounds for Andreev's function

This module proves gate and active-wire lower bounds for arbitrary-real-weight depth-two threshold
circuits computing or correlating with Andreev's function `andreev b m` on `n = 2 ^ b + b * m` bits:

1. **General depth-two gate and wire lower bounds**: combining fixed-weight threshold-shift
   counting with Cauchy–Schwarz averaging yields explicit quadratic-in-`ε` bounds
   `m · 2^b · ε² ≤ 144 (b + 2) · c.size · √n` and `m · √m · 2^b · ε² ≤ 144 (b + 2) · c.wireCount`
   (`Ω(ε² n^(3/2) / log² n)` gates and `Ω(ε² n^(5/2) / log^(5/2) n)` active wires at balance).
2. **Approximate majorities and majority votes**: averaging over a family of depth-two circuits
   gives `size_ge_of_approxMajority_andreev`, `wireCount_ge_of_approxMajority_andreev`, and the
   top fan-in bounds `size_ge_of_majorityVote_andreev_of_le_two_pow` and
   `wireCount_ge_of_majorityVote_andreev_of_le_two_pow` (`t = Ω(n^(3/4) / (log n · √s))`).
3. **Sign-coherent near-quadratic lower bound**: via cube restrictions (`andreevCubePoint`),
   fixed-top-weight split counting, and unate cube-splitting
   (`Cslib.Combinatorics.card_cubeSplits_le`),
   every depth-two circuit computing `andreev b m` with sign-coherent bottom gates satisfies
   `m ^ b D₀ ≤ (m ^ b - (m - 1) ^ b) G`, yielding `G ≥ N (N - 3 b - 1) / (3 b ^ 3)` at balance
   (`le_card_outputBottomGates_of_balanced`, `le_of_balanced_of_depthTwoInputs`).
4. **Two address blocks (`b = 2`)**: via the XOR table (`andreevXorTable`) and border
   corner-cutting (`Cslib.Combinatorics.card_filter_cutsCorner_gridBorder_le`), every sign-coherent
   depth-two circuit computing `andreev 2 m` has at least `m - 1` bottom gates
   (`sub_one_le_card_outputBottomGates_andreev_two`, `sub_one_le_of_depthTwoInputs_andreev_two`).

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.andreevLiveVar`: live-variable embedding for Andreev's
  function.
* `Cslib.Circuits.Boolean.WeightedThreshold.andreevCubePoint`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevCubeSplitCount`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevCubeSplitBound`: cube restrictions and split
  counts.
* `Cslib.Circuits.Boolean.WeightedThreshold.andreevXorTable`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevGateGrid`: two-blocks XOR table and gate grid.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.size_ge_of_card_eval_eq_andreev_ge`,
  `Cslib.Circuits.Boolean.WeightedThreshold.size_ge_of_card_eval_eq_andreev_ge_of_le_two_pow`,
  `Cslib.Circuits.Boolean.WeightedThreshold.size_ge_of_computes_andreev`,
  `Cslib.Circuits.Boolean.WeightedThreshold.wireCount_ge_of_card_eval_eq_andreev_ge`,
  `Cslib.Circuits.Boolean.WeightedThreshold.wireCount_ge_of_card_eval_eq_andreev_ge_of_le_two_pow`,
  `Cslib.Circuits.Boolean.WeightedThreshold.wireCount_ge_of_computes_andreev`:
  general depth-two gate and wire lower bounds.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_card_eval_eq_andreev_ge_of_approxMajority`,
  `Cslib.Circuits.Boolean.WeightedThreshold.size_ge_of_approxMajority_andreev_of_le_two_pow`,
  `Cslib.Circuits.Boolean.WeightedThreshold.wireCount_ge_of_approxMajority_andreev_of_le_two_pow`,
  `Cslib.Circuits.Boolean.WeightedThreshold.size_ge_of_majorityVote_andreev_of_le_two_pow`,
  `Cslib.Circuits.Boolean.WeightedThreshold.wireCount_ge_of_majorityVote_andreev_of_le_two_pow`:
  approximate-majority and majority-vote bounds.
* `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_mul_andreevCubeSplitBound_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_cubes_mem_circuitSplitGates_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.pow_mul_andreevCubeSplitBound_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.mul_andreevCubeSplitBound_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.min_le_card_outputBottomGates`,
  `Cslib.Circuits.Boolean.WeightedThreshold.le_card_outputBottomGates_of_balanced`,
  `Cslib.Circuits.Boolean.WeightedThreshold.le_of_balanced_of_depthTwoInputs`:
  sign-coherent near-quadratic lower bounds.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_cutsCorner_andreevGateGrid`,
  `Cslib.Circuits.Boolean.WeightedThreshold.sub_one_le_card_outputBottomGates_andreev_two`,
  `Cslib.Circuits.Boolean.WeightedThreshold.sub_one_le_of_depthTwoInputs_andreev_two`:
  two-blocks sign-coherent lower bounds.

## References

* [D. M. Kane and R. Williams, *Super-Linear Gate and Super-Quadratic Wire Lower Bounds for
  Depth-Two and Depth-Three Threshold Circuits*][KaneWilliams2016], `arXiv:1511.07860v1`,
  Lemmas 1.1 and 3.1, Theorem 1.1, Corollary 1.1, and Section 5
* [Impagliazzo, Paturi and Saks, Lemma 2.1][ImpagliazzoPaturiSaks1997]
* C. Reitwiessner, *Depth-Two Threshold Circuits for Andreev's Function* (preprint, November 2026),
  Theorem 13, Lemmas 14 and 15, and Remark "Two address blocks"
-/

/-! ## General depth-two gate and wire lower bounds -/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold
open BitString Finset Cslib.Combinatorics.LittlewoodOfford

/-! ### Live block variables and subcube evaluation of Andreev's function -/

/-- `andreevBlockVar b m` is jointly injective across blocks `j : Fin b` and slots `t : Fin m`. -/
theorem andreevBlockVar_joint_injective (b m : ℕ) (j₁ : Fin b) (t₁ : Fin m)
    (j₂ : Fin b) (t₂ : Fin m) (h : andreevBlockVar b m j₁ t₁ = andreevBlockVar b m j₂ t₂) :
    j₁ = j₂ ∧ t₁ = t₂ :=
  Prod.ext_iff.mp (finProdFinEquiv.injective (Fin.natAdd_injective (b * m) (2 ^ b) h))

/-- The live coordinate `andreevBlockVar b m j (σ j)` in block `j` chosen by `σ : Fin b → Fin m`. -/
def andreevLiveVar (b m : ℕ) (σ : Fin b → Fin m) (j : Fin b) : Fin (2 ^ b + b * m) :=
  andreevBlockVar b m j (σ j)

/-- For any block selection `σ : Fin b → Fin m`, `andreevLiveVar b m σ` is injective. -/
theorem andreevLiveVar_injective (b m : ℕ) (σ : Fin b → Fin m) :
    Function.Injective (andreevLiveVar b m σ) :=
  fun j₁ j₂ h => (andreevBlockVar_joint_injective b m j₁ (σ j₁) j₂ (σ j₂) h).1

/-- The image of `andreevLiveVar b m σ` is `blockLiveSet (andreevBlockVar b m) σ`. -/
theorem univ_image_andreevLiveVar_eq_blockLiveSet (b m : ℕ) (σ : Fin b → Fin m) :
    univ.image (andreevLiveVar b m σ) = blockLiveSet (andreevBlockVar b m) σ := rfl

/-- Every truth-table coordinate is distinct from every block coordinate. -/
theorem andreevTableIndex_ne_andreevBlockVar (b m : ℕ) (idx : Fin (2 ^ b))
    (j : Fin b) (t : Fin m) : andreevTableIndex b m idx ≠ andreevBlockVar b m j t := by
  fin_index [andreevTableIndex, andreevBlockVar]

/-- No truth-table coordinate belongs to `univ.image (andreevLiveVar b m σ)`. -/
theorem andreevTableIndex_notMem_image_andreevLiveVar (b m : ℕ) (σ : Fin b → Fin m)
    (idx : Fin (2 ^ b)) : andreevTableIndex b m idx ∉ univ.image (andreevLiveVar b m σ) := by
  simp only [mem_image, mem_univ, true_and, not_exists]
  exact fun j hj => andreevTableIndex_ne_andreevBlockVar b m idx j (σ j) hj.symm

/-- The `b`-bit vector of residual block parities of `w` outside the live slots `σ j`. -/
def andreevResidualParities (b m : ℕ) (σ : Fin b → Fin m)
    (w : BitString (2 ^ b + b * m)) : BitString b :=
  fun j => parityOn (univ.erase (σ j)) fun t => w (andreevBlockVar b m j t)

/-- Updating `andreevLiveVar b m σ` of `w` with `u` shifts the block parities by `u`. -/
theorem andreevParities_embedUpdate_andreevLiveVar (b m : ℕ) (σ : Fin b → Fin m)
    (w : BitString (2 ^ b + b * m)) (u : BitString b) :
    andreevParities b m (embedUpdate (andreevLiveVar b m σ) w u) =
      u + andreevResidualParities b m σ w := by
  funext j
  change parityOn univ (fun t => embedUpdate (andreevLiveVar b m σ) w u (andreevBlockVar b m j t)) =
    (u j ^^ andreevResidualParities b m σ w j)
  rw [parityOn_eq_xor_erase (mem_univ (σ j))]
  congr 1
  · exact embedUpdate_emb (andreevLiveVar_injective b m σ) w u j
  · refine parityOn_congr fun t ht => embedUpdate_of_notMem w u ?_
    simp only [mem_image, mem_univ, true_and, not_exists]; intro j' hj'
    obtain ⟨rfl, h2⟩ := andreevBlockVar_joint_injective b m j' (σ j') j t hj'
    exact (mem_erase.mp ht).1 h2.symm

/-- Along `u ↦ embedUpdate (andreevLiveVar b m σ) w u`, `andreev b m` reads the shifted table. -/
theorem andreev_embedUpdate_andreevLiveVar (b m : ℕ) (σ : Fin b → Fin m)
    (w : BitString (2 ^ b + b * m)) (u : BitString b) :
    andreev b m (embedUpdate (andreevLiveVar b m σ) w u) =
      andreevTable b m w (u + andreevResidualParities b m σ w) := by
  rw [andreev_eq_table_parities, andreevParities_embedUpdate_andreevLiveVar]
  exact embedUpdate_of_notMem w u (andreevTableIndex_notMem_image_andreevLiveVar b m σ _)

/-! ### Measure-preserving truth-table involutions and Hoeffding tail bound -/

/-- The `2 ^ b` truth-table coordinates in `Fin (2 ^ b + b * m)`. -/
def andreevTableCoords (b m : ℕ) : Finset (Fin (2 ^ b + b * m)) :=
  univ.image (andreevTableIndex b m)

/-- `andreevTableCoords b m` has cardinality `2 ^ b`. -/
@[simp] theorem card_andreevTableCoords (b m : ℕ) : #(andreevTableCoords b m) = 2 ^ b := by
  rw [andreevTableCoords, card_image_of_injective _ (andreevTableIndex_injective b m), card_univ,
    Fintype.card_fin]

/-- Involution translating the truth-table coordinates by `andreevResidualParities b m σ w`. -/
def andreevShiftResidual (b m : ℕ) (σ : Fin b → Fin m)
    (w : BitString (2 ^ b + b * m)) : BitString (2 ^ b + b * m) :=
  andreevTranslateTableFun b m (andreevResidualParities b m σ w) false w

@[simp] theorem andreevResidualParities_andreevShiftResidual (b m : ℕ) (σ : Fin b → Fin m)
    (w : BitString (2 ^ b + b * m)) :
    andreevResidualParities b m σ (andreevShiftResidual b m σ w) =
      andreevResidualParities b m σ w := by
  funext j
  simp only [andreevResidualParities, andreevShiftResidual, andreevTranslateTableFun_blockVar]

/-- `andreevShiftResidual b m σ` is an involution. -/
theorem andreevShiftResidual_involutive (b m : ℕ) (σ : Fin b → Fin m) :
    Function.Involutive (andreevShiftResidual b m σ) := fun w => by
  funext i
  refine Fin.addCases (fun idx => ?_)
    (fun v => by simp only [andreevShiftResidual, andreevTranslateTableFun_natAdd]) i
  exact show andreevShiftResidual b m σ (andreevShiftResidual b m σ w) (andreevTableIndex b m idx) =
    w (andreevTableIndex b m idx) by
      have h := andreevResidualParities_andreevShiftResidual b m σ w
      rw [andreevShiftResidual] at h
      simp only [andreevShiftResidual, andreevTranslateTableFun_tableIndex, Bool.xor_false, h,
        Equiv.symm_apply_apply, Cslib.BitString.add_cancel_right, Equiv.apply_symm_apply]

/-- Involution XNORing each table coordinate `idx` with `h ((BitString.equivFin b).symm idx)`. -/
def andreevAlignTable (b m : ℕ) (h : BitString b → Bool)
    (w : BitString (2 ^ b + b * m)) : BitString (2 ^ b + b * m) :=
  Fin.addCases (fun idx => !(w (andreevTableIndex b m idx) ^^ h ((BitString.equivFin b).symm idx)))
    (fun v => w (Fin.natAdd (2 ^ b) v))

/-- `andreevAlignTable b m h` is an involution. -/
theorem andreevAlignTable_involutive (b m : ℕ) (h : BitString b → Bool) :
    Function.Involutive (andreevAlignTable b m h) := fun w => by
  funext i; refine Fin.addCases (fun idx => ?_)
    (fun v => by simp only [andreevAlignTable, Fin.addCases_right]) i
  change andreevAlignTable b m h (andreevAlignTable b m h w) (andreevTableIndex b m idx) = _
  simp only [andreevAlignTable, andreevTableIndex, Fin.addCases_left]
  cases w (Fin.castAdd (b * m) idx) <;> cases h ((BitString.equivFin b).symm idx) <;> rfl

/-- Composite permutation on `BitString (2 ^ b + b * m)`. -/
def andreevSubcubePerm (b m : ℕ) (σ : Fin b → Fin m) (h : BitString b → Bool) :
    Equiv.Perm (BitString (2 ^ b + b * m)) :=
  (andreevShiftResidual_involutive b m σ).toPerm.trans (andreevAlignTable_involutive b m h).toPerm

/-- Subcube agreement with `h` equals the number of `true` table coordinates under
`andreevSubcubePerm b m σ h`. -/
theorem card_subcube_agree_andreev_eq_card_tableCoords_true (b m : ℕ) (σ : Fin b → Fin m)
    (h : BitString b → Bool) (w : BitString (2 ^ b + b * m)) :
    #{u : BitString b | h u = andreev b m (embedUpdate (andreevLiveVar b m σ) w u)} =
      #{i ∈ andreevTableCoords b m | andreevSubcubePerm b m σ h w i = true} := by
  rw [andreevTableCoords, filter_image, card_image_of_injective _ (andreevTableIndex_injective b m),
    ← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr ((BitString.equivFin b).subtypeEquiv fun u => ?_)
  simp only [andreevSubcubePerm, Equiv.trans_apply, Function.Involutive.coe_toPerm,
    andreevAlignTable, andreevShiftResidual, andreevTranslateTableFun_castAdd, Bool.xor_false,
    andreevTableIndex, Fin.addCases_left, Equiv.symm_apply_apply,
    andreev_embedUpdate_andreevLiveVar, andreevTable]
  cases h u <;>
    cases w (Fin.castAdd (b * m) (BitString.equivFin b (u + andreevResidualParities b m σ w))) <;>
      decide

/-- **Subcube Hoeffding Tail Bound** for a fixed function `h : BitString b → Bool`. -/
theorem card_subcube_agree_andreev_le (b m : ℕ) (σ : Fin b → Fin m) (h : BitString b → Bool)
    {t : ℝ} (ht : 0 ≤ t) :
    (#{w : BitString (2 ^ b + b * m) |
      t ≤ (#{u : BitString b | h u = andreev b m (embedUpdate (andreevLiveVar b m σ) w u)} : ℝ) -
        (2 : ℝ) ^ b / 2} : ℝ) ≤
      (2 : ℝ) ^ (2 ^ b + b * m) * Real.exp (-(2 * t ^ 2 / (2 : ℝ) ^ b)) := by
  refine (le_of_eq ?_).trans (by
    simpa only [card_andreevTableCoords, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
      Cslib.BitString.card_filter_le_card_filter_sub_half_le (andreevTableCoords b m) true ht)
  simp_rw [card_subcube_agree_andreev_eq_card_tableCoords_true, ← Fintype.card_subtype]
  exact congrArg Nat.cast (Fintype.card_congr
    ((andreevSubcubePerm b m σ h).subtypeEquiv fun _ => Iff.rfl))

/-- **Union Bound over a Finite Family of Subcube Functions**. -/
theorem card_exists_mem_agree_andreev_le (b m : ℕ) (σ : Fin b → Fin m)
    (H : Finset (BitString b → Bool)) {t : ℝ} (ht : 0 ≤ t) :
    (#{w : BitString (2 ^ b + b * m) | ∃ h ∈ H,
      t ≤ (#{u : BitString b | h u = andreev b m (embedUpdate (andreevLiveVar b m σ) w u)} : ℝ) -
        (2 : ℝ) ^ b / 2} : ℝ) ≤
      (2 : ℝ) ^ (2 ^ b + b * m) * (#H : ℝ) * Real.exp (-(2 * t ^ 2 / (2 : ℝ) ^ b)) := by
  classical
  refine ((Nat.cast_le (α := ℝ)).mpr ((card_le_card (t := H.biUnion fun h => univ.filter fun w =>
      t ≤ (#{u : BitString b | h u = andreev b m (embedUpdate (andreevLiveVar b m σ) w u)} : ℝ) -
        (2 : ℝ) ^ b / 2) fun w hw => by
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hw ⊢; exact hw).trans
    card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun h _ => card_subcube_agree_andreev_le b m σ h ht).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]; ring

/-! ### Simultaneous union bound over all surviving gate counts `q < 2 ^ b` -/

/-- Bound `((2 ^ b + 1) * M) ^ q * (2 ^ b + 1) ^ (q + b + 1)` on the number of subcube functions in
`IsDepthTwoOverWeights W q` whenever `min (#W + 1) ((2 ^ b + 1) ^ b) ≤ M`
(`card_isDepthTwoOverWeights_le`). -/
def andreevWeightCount (b M q : ℕ) : ℕ := ((2 ^ b + 1) * M) ^ q * (2 ^ b + 1) ^ (q + b + 1)

/-- Simultaneous union-bound tail over all surviving gate counts `q < 2 ^ b` at deviation
`t_q = α * √q + β`, for subcube functions with `q` bottom gates over at most `M - 1` fixed
weight vectors. -/
noncomputable def andreevWeightTail (b M : ℕ) (α β : ℝ) : ℝ :=
  ∑ q ∈ range (2 ^ b), (andreevWeightCount b M q : ℝ) *
    Real.exp (-(2 * (α * Real.sqrt q + β) ^ 2 / (2 : ℝ) ^ b))

theorem andreevWeightTail_nonneg (b M : ℕ) (α β : ℝ) : 0 ≤ andreevWeightTail b M α β :=
  sum_nonneg fun _ _ => by positivity

/-- **Simultaneous Union Bound over all `q < 2 ^ b`** for subcube functions with bottom weight
vectors drawn from `W`. -/
theorem card_exists_lt_two_pow_isDepthTwoOverWeights_agree_andreev_le (b m : ℕ)
    (σ : Fin b → Fin m) (W : Finset (Fin b → ℝ)) {M : ℕ}
    (hM : min (#W + 1) ((2 ^ b + 1) ^ b) ≤ M) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (#{w : BitString (2 ^ b + b * m) | ∃ q < 2 ^ b, ∃ h : BitString b → Bool,
      IsDepthTwoOverWeights W q h ∧ α * Real.sqrt q + β ≤
        (#{u : BitString b | h u = andreev b m (embedUpdate (andreevLiveVar b m σ) w u)} : ℝ) -
          (2 : ℝ) ^ b / 2} : ℝ) ≤
      (2 : ℝ) ^ (2 ^ b + b * m) * andreevWeightTail b M α β := by
  classical
  refine ((Nat.cast_le (α := ℝ)).mpr ((card_le_card (t := (range (2 ^ b)).biUnion fun q =>
      univ.filter fun w => ∃ h : BitString b → Bool, IsDepthTwoOverWeights W q h ∧
        α * Real.sqrt q + β ≤
          (#{u : BitString b | h u = andreev b m (embedUpdate (andreevLiveVar b m σ) w u)} : ℝ) -
            (2 : ℝ) ^ b / 2) fun w hw => by
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range] at hw ⊢; exact hw).trans
    card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]; unfold andreevWeightTail; rw [mul_sum]
  refine sum_le_sum fun q _ => ?_
  have hfamily := card_exists_mem_agree_andreev_le b m σ
    (univ.filter (IsDepthTwoOverWeights W q))
    (add_nonneg (mul_nonneg hα (Real.sqrt_nonneg (q : ℝ))) hβ)
  have hfamily' : (#{w : BitString (2 ^ b + b * m) | ∃ h : BitString b → Bool,
      IsDepthTwoOverWeights W q h ∧ α * Real.sqrt q + β ≤
        (#{u : BitString b | h u = andreev b m (embedUpdate (andreevLiveVar b m σ) w u)} : ℝ) -
          (2 : ℝ) ^ b / 2} : ℝ) ≤ (2 : ℝ) ^ (2 ^ b + b * m) *
      (#(univ.filter (IsDepthTwoOverWeights W q)) : ℝ) *
        Real.exp (-(2 * (α * Real.sqrt q + β) ^ 2 / (2 : ℝ) ^ b)) := by
    simpa only [mem_filter, mem_univ, true_and] using hfamily
  refine hfamily'.trans ?_
  have hH : (#(univ.filter (IsDepthTwoOverWeights W q)) : ℝ) ≤
      (andreevWeightCount b M q : ℝ) := by
    have hcount := card_isDepthTwoOverWeights_le (κ := Fin b) W q
    rw [Fintype.card_fin] at hcount
    have hle : ((2 ^ b + 1) * min (#W + 1) ((2 ^ b + 1) ^ b)) ^ q *
        (2 ^ b + 1) ^ (q + b + 1) ≤ andreevWeightCount b M q := by
      unfold andreevWeightCount
      gcongr
    exact (Nat.cast_le (α := ℝ)).mpr (hcount.trans hle)
  rw [mul_assoc]
  gcongr

/-! ### Simultaneous subcube averaging via Cauchy–Schwarz -/

/-- Simultaneous-in-`q` correlation bound for `f` against `andreev b m`, given for every block
selection `σ` a finite set `W σ` of bottom weight vectors and an unforced-gate count `U σ w` with
average at most `B ≥ 0`. -/
theorem card_eval_eq_andreev_le_of_unforced_mean_le {b m : ℕ} (hm : 0 < m)
    {α β B : ℝ} (hα : Real.sqrt ((2 : ℝ) ^ b) / 2 ≤ α) (hβ : 0 ≤ β) (hB0 : 0 ≤ B)
    (f : BitString (2 ^ b + b * m) → Bool) (W : (Fin b → Fin m) → Finset (Fin b → ℝ)) {M : ℕ}
    (hM : ∀ σ, min (#(W σ) + 1) ((2 ^ b + 1) ^ b) ≤ M)
    (U : (Fin b → Fin m) → BitString (2 ^ b + b * m) → ℕ)
    (hU : ∀ (σ : Fin b → Fin m) (w : BitString (2 ^ b + b * m)),
      IsDepthTwoOverWeights (W σ) (U σ w) (fun u => f (embedUpdate (andreevLiveVar b m σ) w u)))
    (hmean : (∑ σ : Fin b → Fin m, ∑ w : BitString (2 ^ b + b * m), (U σ w : ℝ)) ≤
      (Fintype.card (Fin b → Fin m) : ℝ) * (2 : ℝ) ^ (2 ^ b + b * m) * B) :
    (#{w : BitString (2 ^ b + b * m) | f w = andreev b m w} : ℝ) ≤ (2 : ℝ) ^ (2 ^ b + b * m) *
      (1 / 2 + (α * Real.sqrt B + β) / (2 : ℝ) ^ b + andreevWeightTail b M α β) := by
  classical
  have hα0 : 0 ≤ α := (by positivity : (0 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ b) / 2).trans hα
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  set T := andreevWeightTail b M α β with hT
  set N : ℝ := (2 : ℝ) ^ (2 ^ b + b * m) with hN
  set A : ℝ := (#{w : BitString (2 ^ b + b * m) | f w = andreev b m w} : ℝ) with hA
  have hcardW : (Fintype.card (BitString (2 ^ b + b * m)) : ℝ) = N := by
    rw [hN, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; push_cast; rfl
  let agree (σ : Fin b → Fin m) (w : BitString (2 ^ b + b * m)) : ℝ :=
    (#{u : BitString b | f (embedUpdate (andreevLiveVar b m σ) w u) =
      andreev b m (embedUpdate (andreevLiveVar b m σ) w u)} : ℝ)
  have hσ_step (σ : Fin b → Fin m) : (2 : ℝ) ^ b * A ≤ N * ((2 : ℝ) ^ b / 2 + β) +
      α * (∑ w : BitString (2 ^ b + b * m), Real.sqrt (U σ w : ℝ)) + N * T * (2 : ℝ) ^ b := by
    let Bad : Finset (BitString (2 ^ b + b * m)) :=
      univ.filter fun w => ∃ q < 2 ^ b, ∃ h : BitString b → Bool,
        IsDepthTwoOverWeights (W σ) q h ∧ α * Real.sqrt q + β ≤
          (#{u : BitString b | h u = andreev b m (embedUpdate (andreevLiveVar b m σ) w u)} : ℝ) -
            (2 : ℝ) ^ b / 2
    have hpt (w : BitString (2 ^ b + b * m)) : agree σ w ≤ ((2 : ℝ) ^ b / 2 + β) +
        α * Real.sqrt (U σ w : ℝ) + if w ∈ Bad then (2 : ℝ) ^ b else 0 := by
      have hle_2b : agree σ w ≤ (2 : ℝ) ^ b := by
        dsimp [agree]
        exact_mod_cast (card_le_univ _).trans_eq
          (by simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool])
      have hrest : 0 ≤ α * Real.sqrt (U σ w : ℝ) := mul_nonneg hα0 (Real.sqrt_nonneg _)
      by_cases hbad : w ∈ Bad
      · simp only [hbad, ↓reduceIte]; linarith only [hle_2b, hrest, hβ, h2b_pos]
      · simp only [hbad, ↓reduceIte, add_zero]
        by_cases hlt : U σ w < 2 ^ b
        · have hng : ¬ (α * Real.sqrt (U σ w : ℝ) + β ≤ agree σ w - (2 : ℝ) ^ b / 2) := fun hge =>
            hbad (mem_filter.mpr ⟨mem_univ w, U σ w, hlt, _, hU σ w, hge⟩)
          linarith only [lt_of_not_ge hng]
        · have h2b_le : (2 : ℝ) ^ b ≤ (U σ w : ℝ) := by exact_mod_cast not_lt.mp hlt
          have hhalf : (2 : ℝ) ^ b / 2 ≤ α * Real.sqrt (U σ w : ℝ) := by
            rw [show (2 : ℝ) ^ b / 2 = (Real.sqrt ((2 : ℝ) ^ b) / 2) * Real.sqrt ((2 : ℝ) ^ b) by
              rw [div_mul_eq_mul_div, Real.mul_self_sqrt h2b_pos.le]]
            gcongr
          linarith only [hle_2b, hhalf, hβ]
    have hsum_eq : (∑ w, agree σ w) = (2 : ℝ) ^ b * A := by
      have hnat := sum_card_filter_embedUpdate (andreevLiveVar_injective b m σ)
        (fun w' => f w' = andreev b m w')
      rw [Fintype.card_fin] at hnat; dsimp [agree]; rw [hA]; exact_mod_cast hnat
    have hBad_le : (#Bad : ℝ) ≤ N * T :=
      card_exists_lt_two_pow_isDepthTwoOverWeights_agree_andreev_le b m σ (W σ) (hM σ) hα0 hβ
    have hsum_le := sum_le_sum fun w (_ : w ∈ univ) => hpt w
    rw [hsum_eq, sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hcardW,
      ← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at hsum_le
    linarith only [hsum_le, mul_le_mul_of_nonneg_right hBad_le h2b_pos.le]
  set C : ℝ := (Fintype.card (Fin b → Fin m) : ℝ) with hC
  have hC_pos : 0 < C := by
    rw [hC, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; positivity
  have hsum_σ := sum_le_sum fun σ (_ : σ ∈ univ) => hσ_step σ
  rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, sum_add_distrib, sum_const, sum_const,
    card_univ, nsmul_eq_mul, nsmul_eq_mul, ← mul_sum, ← hC] at hsum_σ
  have hcs : (∑ σ : Fin b → Fin m, ∑ w : BitString (2 ^ b + b * m), Real.sqrt (U σ w : ℝ)) ≤
      C * N * Real.sqrt B := by
    have hcard : (#(univ : Finset ((Fin b → Fin m) × BitString (2 ^ b + b * m))) : ℝ) = C * N := by
      rw [card_univ, Fintype.card_prod, Nat.cast_mul, hcardW]
    have h := sum_sqrt_le_card_mul_sqrt
      (univ : Finset ((Fin b → Fin m) × BitString (2 ^ b + b * m)))
      (F := fun p => (U p.1 p.2 : ℝ)) (fun _ _ => by positivity) hB0
      (by rw [hcard, Fintype.sum_prod_type]; exact hmean)
    rwa [hcard, Fintype.sum_prod_type] at h
  have hfinal : C * ((2 : ℝ) ^ b * A) ≤
      C * ((2 : ℝ) ^ b * (N * (1 / 2 + (α * Real.sqrt B + β) / (2 : ℝ) ^ b + T))) := by
    have hexp : C * ((2 : ℝ) ^ b * (N * (1 / 2 + (α * Real.sqrt B + β) / (2 : ℝ) ^ b + T))) =
        C * (N * ((2 : ℝ) ^ b / 2 + β)) + α * (C * N * Real.sqrt B) + C * (N * T * (2 : ℝ) ^ b)
          := by
      have hdiv : (2 : ℝ) ^ b * ((α * Real.sqrt B + β) / (2 : ℝ) ^ b) = α * Real.sqrt B + β :=
        mul_div_cancel₀ _ h2b_pos.ne'
      linear_combination C * N * hdiv
    rw [hexp]; linarith only [hsum_σ, mul_le_mul_of_nonneg_left hcs hα0]
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hfinal hC_pos) h2b_pos

/-- Squaring step: a correlation bound with excess `2 ^ b * (ε - T) - β ≥ 0` over the deviation
offset gives `(2 ^ b * (ε - T) - β) ^ 2 ≤ α ^ 2 * B`. -/
theorem sq_le_of_corr_le {b n : ℕ} {α β ε T B : ℝ} (hB0 : 0 ≤ B)
    (hpos : 0 ≤ (2 : ℝ) ^ b * (ε - T) - β)
    (hbound : (2 : ℝ) ^ n * (1 / 2 + ε) ≤
      (2 : ℝ) ^ n * (1 / 2 + (α * Real.sqrt B + β) / (2 : ℝ) ^ b + T)) :
    ((2 : ℝ) ^ b * (ε - T) - β) ^ 2 ≤ α ^ 2 * B := by
  have h1 := le_of_mul_le_mul_left hbound (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have h2 : (2 : ℝ) ^ b * (ε - T) - β ≤ α * Real.sqrt B := by
    have h1' : ε - T ≤ (α * Real.sqrt B + β) / (2 : ℝ) ^ b := by linarith only [h1]
    rw [le_div_iff₀' h2b_pos] at h1'
    linarith only [h1']
  calc ((2 : ℝ) ^ b * (ε - T) - β) ^ 2 ≤ (α * Real.sqrt B) ^ 2 := pow_le_pow_left₀ hpos h2 2
    _ = α ^ 2 * B := by rw [mul_pow, Real.sq_sqrt hB0]

/-! ### Explicit deviation scales -/

/-- Canonical slope `α = √(2 ^ b * (b + 2 + log M))` of the deviation `t_q = α * √q + β`. -/
noncomputable def andreevWeightScale (b M : ℕ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ b * ((b : ℝ) + 2 + Real.log M))

theorem andreevWeightScale_sq (b : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    andreevWeightScale b M ^ 2 = (2 : ℝ) ^ b * ((b : ℝ) + 2 + Real.log M) :=
  Real.sq_sqrt (by have := Real.log_nonneg (by exact_mod_cast hM : (1 : ℝ) ≤ M); positivity)

theorem sqrt_two_pow_div_two_le_andreevWeightScale (b : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    Real.sqrt ((2 : ℝ) ^ b) / 2 ≤ andreevWeightScale b M := by
  have hlog := Real.log_nonneg (by exact_mod_cast hM : (1 : ℝ) ≤ M)
  real_log [andreevWeightScale, hlog, show (0 : ℝ) ≤ (b : ℝ) from Nat.cast_nonneg b]

/-- At slope `α = andreevWeightScale b M` and offset `β = (b + 2) * √(2 ^ b)`, the simultaneous
tail is at most `(1 / 2) ^ (b + 6)`. -/
theorem andreevWeightTail_scale_le (b : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    andreevWeightTail b M (andreevWeightScale b M) (((b : ℝ) + 2) * Real.sqrt ((2 : ℝ) ^ b)) ≤
      (1 / 2 : ℝ) ^ (b + 6) := by
  set x : ℝ := (2 : ℝ) ^ b with hx
  have hx_pos : 0 < x := by positivity
  have hx1 : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  set A : ℝ := (b : ℝ) + 2 + Real.log M with hA
  set α := andreevWeightScale b M
  have hα_sq : α ^ 2 = x * A := andreevWeightScale_sq b hM
  have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  set β := ((b : ℝ) + 2) * Real.sqrt x with hβ
  have hβ_sq : β ^ 2 = ((b : ℝ) + 2) ^ 2 * x := by rw [hβ, mul_pow, Real.sq_sqrt hx_pos.le]
  have hβ0 : 0 ≤ β := by positivity
  set K : ℝ := Real.exp (-(2 * ((b : ℝ) + 2) ^ 2)) with hK
  set r : ℝ := (x + 1) ^ 2 * M * Real.exp (-(2 * A)) with hr
  have hterm (q : ℕ) : (andreevWeightCount b M q : ℝ) *
      Real.exp (-(2 * (α * Real.sqrt q + β) ^ 2 / x)) ≤ (x + 1) ^ (b + 1) * K * r ^ q := by
    have hsq : α ^ 2 * q + β ^ 2 ≤ (α * Real.sqrt q + β) ^ 2 := by
      rw [add_sq, mul_pow α, Real.sq_sqrt (Nat.cast_nonneg q)]
      linarith only [mul_nonneg (mul_nonneg hα0 (Real.sqrt_nonneg q)) hβ0]
    have hexp : Real.exp (-(2 * (α * Real.sqrt q + β) ^ 2 / x)) ≤
        Real.exp (-(2 * A)) ^ q * K := by
      rw [hK, ← Real.exp_natCast_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hval : 2 * (α ^ 2 * q + β ^ 2) / x = 2 * A * q + 2 * ((b : ℝ) + 2) ^ 2 := by
        rw [hα_sq, hβ_sq]; field_simp
      have hdiv : 2 * (α ^ 2 * q + β ^ 2) / x ≤ 2 * (α * Real.sqrt q + β) ^ 2 / x :=
        div_le_div_of_nonneg_right (by linarith only [hsq]) hx_pos.le
      rw [show (q : ℝ) * -(2 * A) = -(2 * A * q) by ring]
      linarith only [hval, hdiv]
    have hcount : (andreevWeightCount b M q : ℝ) = ((x + 1) ^ 2 * M) ^ q * (x + 1) ^ (b + 1) := by
      unfold andreevWeightCount
      push_cast
      rw [← hx]
      simp only [pow_add, mul_pow]
      rw [pow_two, mul_pow]
      ring
    rw [hcount]
    calc ((x + 1) ^ 2 * M) ^ q * (x + 1) ^ (b + 1) *
          Real.exp (-(2 * (α * Real.sqrt q + β) ^ 2 / x))
        ≤ ((x + 1) ^ 2 * M) ^ q * (x + 1) ^ (b + 1) * (Real.exp (-(2 * A)) ^ q * K) := by gcongr
      _ = (x + 1) ^ (b + 1) * K * r ^ q := by simp only [hr, mul_pow]; ring
  have hr0 : 0 ≤ r := by positivity
  have hr_le : r ≤ 1 / 4 := by
    have hx1' : x + 1 ≤ 2 * x := by linarith only [hx1]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    real_log [r, A, x, hx1', h2e, hlogM, show (0 : ℝ) ≤ (b : ℝ) from Nat.cast_nonneg b]
  have hgeom : (∑ q ∈ range (2 ^ b), r ^ q) ≤ 4 / 3 := by
    rw [range_eq_Ico]
    refine (geom_sum_Ico_le_of_lt_one hr0 (by linarith only [hr_le])).trans ?_
    rw [pow_zero, div_le_iff₀ (by linarith only [hr_le])]; linarith only [hr_le]
  have hT : andreevWeightTail b M α β ≤ (x + 1) ^ (b + 1) * K * (4 / 3) := by
    unfold andreevWeightTail
    refine (sum_le_sum fun q _ => hterm q).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hgeom (by positivity)
  refine hT.trans ?_
  have hx1' : x + 1 ≤ 2 * x := by linarith only [hx1]
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  real_log [K, x, hx1', h2e, show (4 / 3 : ℝ) ≤ 2 by norm_num,
    show (0 : ℝ) ≤ (b : ℝ) from Nat.cast_nonneg b]

/-- With `ε ≥ 3 (b + 2) / √(2 ^ b)`, the canonical offset and tail consume at most
`2 ε / 3`, leaving a nonnegative excess of at least `2 ^ b * ε / 3`. -/
theorem excess_ge_of_three_mul_div_sqrt_le {b M : ℕ} (hM : 1 ≤ M) {ε : ℝ}
    (hε : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ ε) :
    (2 : ℝ) ^ b * ε / 3 ≤ (2 : ℝ) ^ b * (ε -
      andreevWeightTail b M (andreevWeightScale b M)
        (((b : ℝ) + 2) * Real.sqrt ((2 : ℝ) ^ b))) -
      ((b : ℝ) + 2) * Real.sqrt ((2 : ℝ) ^ b) := by
  have hx : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hs : 0 < Real.sqrt ((2 : ℝ) ^ b) := by positivity
  have hsq := Real.sq_sqrt hx.le
  have hs_le : Real.sqrt ((2 : ℝ) ^ b) ≤ (2 : ℝ) ^ b := by
    real_log [show (0 : ℝ) ≤ (b : ℝ) from Nat.cast_nonneg b]
  have ht : andreevWeightTail b M (andreevWeightScale b M)
      (((b : ℝ) + 2) * Real.sqrt ((2 : ℝ) ^ b)) ≤
      ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) := by
    refine (andreevWeightTail_scale_le b hM).trans ?_
    have hp : (1 / 2 : ℝ) ^ (b + 6) ≤ (1 / 2 : ℝ) ^ b :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    simp only [one_div, inv_pow] at hp ⊢
    refine hp.trans ((inv_anti₀ hs hs_le).trans ?_)
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by cast_linarith only) hs.le
  have hε' := (div_le_iff₀ hs).mp hε
  have hβ : 3 * (((b : ℝ) + 2) * Real.sqrt ((2 : ℝ) ^ b)) ≤ (2 : ℝ) ^ b * ε := by
    calc 3 * (((b : ℝ) + 2) * Real.sqrt ((2 : ℝ) ^ b))
        = 3 * ((b : ℝ) + 2) * Real.sqrt ((2 : ℝ) ^ b) := by ring
      _ ≤ ε * Real.sqrt ((2 : ℝ) ^ b) * Real.sqrt ((2 : ℝ) ^ b) := by gcongr
      _ = (2 : ℝ) ^ b * ε := by rw [mul_assoc, ← sq, hsq, mul_comm]
  have ht' : 3 * andreevWeightTail b M (andreevWeightScale b M)
      (((b : ℝ) + 2) * Real.sqrt ((2 : ℝ) ^ b)) ≤ ε := by
    linarith only [ht, show 3 * (((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b)) ≤ ε by
      rwa [← mul_div_assoc]]
  have htail := mul_le_mul_of_nonneg_left ht' hx.le
  rw [← mul_left_comm] at htail
  rw [mul_sub]
  linarith only [hβ, htail]

/-! ### Depth-two gate and wire correlation and lower bounds -/

/-- Gate correlation bound counting only threshold shifts of the circuit's fixed bottom weights. -/
theorem card_eval_eq_andreev_le_of_depth_le_two_size {b m : ℕ} (hm : 0 < m)
    {α β : ℝ} (hα : Real.sqrt ((2 : ℝ) ^ b) / 2 ≤ α) (hβ : 0 ≤ β)
    (c : Circuit signature (2 ^ b + b * m) 1) (hd : c.depth ≤ 2) (o : Fin 1) :
    (#{w : BitString (2 ^ b + b * m) | c.eval interpretation w o = andreev b m w} : ℝ) ≤
      (2 : ℝ) ^ (2 ^ b + b * m) * (1 / 2 +
        (α * Real.sqrt (4 * (1 / (m : ℝ)) * (c.size : ℝ) * Real.sqrt ((2 ^ b + b * m : ℕ) : ℝ))
          + β) / (2 : ℝ) ^ b + andreevWeightTail b (c.size + 1) α β) := by
  classical
  exact card_eval_eq_andreev_le_of_unforced_mean_le hm hα hβ (by positivity) _ _
    (fun _ => (min_le_left _ _).trans
      (Nat.add_le_add_right (card_circuitLiveWeights_le_size c o _) 1)) _
    (fun σ => isDepthTwoOverWeights_eval_embedUpdate_const c hd o
      (andreevLiveVar_injective b m σ))
    (by
      simpa only [Fintype.card_fin, univ_image_andreevLiveVar_eq_blockLiveSet] using
        sum_circuitUnforcedConstCount_blockLiveSet_le c o _
          (andreevBlockVar_joint_injective b m))

/-- Explicit gate lower bound with separate slope and offset. -/
theorem size_ge_of_card_eval_eq_andreev_ge {b m : ℕ} (hm : 0 < m)
    {α β ε : ℝ} (hα : Real.sqrt ((2 : ℝ) ^ b) / 2 ≤ α) (hβ : 0 ≤ β)
    (c : Circuit signature (2 ^ b + b * m) 1) (hd : c.depth ≤ 2) (o : Fin 1)
    (hpos : 0 ≤ (2 : ℝ) ^ b * (ε - andreevWeightTail b (c.size + 1) α β) - β)
    (hcorr : (2 : ℝ) ^ (2 ^ b + b * m) * (1 / 2 + ε) ≤
      (#{w : BitString (2 ^ b + b * m) | c.eval interpretation w o = andreev b m w} : ℝ)) :
    ((2 : ℝ) ^ b * (ε - andreevWeightTail b (c.size + 1) α β) - β) ^ 2 ≤
      α ^ 2 * (4 * (1 / (m : ℝ)) * (c.size : ℝ) * Real.sqrt ((2 ^ b + b * m : ℕ) : ℝ)) :=
  sq_le_of_corr_le (by positivity) hpos (hcorr.trans
    (card_eval_eq_andreev_le_of_depth_le_two_size hm hα hβ c hd o))

private theorem scale_bound_of_sq_le {b r : ℕ} {ε A B D : ℝ} (hA : 0 ≤ A)
    (hε : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ ε)
    (hAB : A * B = 4 * (r : ℝ) * D)
    (hsq : ∀ {α β : ℝ}, Real.sqrt ((2 : ℝ) ^ b) / 2 ≤ α → 0 ≤ β →
      0 ≤ (2 : ℝ) ^ b * (ε - andreevWeightTail b (r + 1) α β) - β →
      ((2 : ℝ) ^ b * (ε - andreevWeightTail b (r + 1) α β) - β) ^ 2 ≤ α ^ 2 * B) :
    A * (2 : ℝ) ^ b * ε ^ 2 ≤ 36 * ((b : ℝ) + 2 + Real.log (r + 1)) * (r : ℝ) * D := by
  have hε0 : 0 ≤ ε := (by positivity : 0 ≤ 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b)).trans hε
  have hex := excess_ge_of_three_mul_div_sqrt_le (b := b) (M := r + 1) (by omega) hε
  have h := (pow_le_pow_left₀ (by positivity) hex 2).trans
    (hsq (sqrt_two_pow_div_two_le_andreevWeightScale b (by omega)) (by positivity)
      ((by positivity : 0 ≤ (2 : ℝ) ^ b * ε / 3).trans hex))
  rw [andreevWeightScale_sq b (by omega)] at h
  simp only [Nat.cast_add, Nat.cast_one] at h
  have hmul := mul_le_mul_of_nonneg_left h hA
  have h1 : A * ((2 : ℝ) ^ b * ((b : ℝ) + 2 + Real.log (r + 1)) * B) =
      (2 : ℝ) ^ b * (4 * ((b : ℝ) + 2 + Real.log (r + 1)) * (r : ℝ) * D) := by
    calc A * ((2 : ℝ) ^ b * ((b : ℝ) + 2 + Real.log (r + 1)) * B)
        = (2 : ℝ) ^ b * ((b : ℝ) + 2 + Real.log (r + 1)) * (A * B) := by ring
      _ = (2 : ℝ) ^ b * (4 * ((b : ℝ) + 2 + Real.log (r + 1)) * (r : ℝ) * D) := by
        rw [hAB]; ring
  have hLHS : A * ((2 : ℝ) ^ b * ε / 3) ^ 2 = (2 : ℝ) ^ b * (A * (2 : ℝ) ^ b * ε ^ 2 / 9) := by
    ring
  rw [h1, hLHS] at hmul
  linarith only [le_of_mul_le_mul_left hmul (by positivity : (0 : ℝ) < (2 : ℝ) ^ b)]

/-- Canonical gate bound: the counting loss is `b + 2 + log (c.size + 1)`.
For polynomial resources this is linear in `b`, saving one logarithm over unrestricted LTF
  counting. -/
theorem size_ge_of_card_eval_eq_andreev_ge_of_le_eps {b m : ℕ} (hm : 0 < m)
    {ε : ℝ} (hε : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ ε)
    (c : Circuit signature (2 ^ b + b * m) 1) (hd : c.depth ≤ 2) (o : Fin 1)
    (hcorr : (2 : ℝ) ^ (2 ^ b + b * m) * (1 / 2 + ε) ≤
      (#{w : BitString (2 ^ b + b * m) | c.eval interpretation w o = andreev b m w} : ℝ)) :
    (m : ℝ) * (2 : ℝ) ^ b * ε ^ 2 ≤
      36 * ((b : ℝ) + 2 + Real.log (c.size + 1)) * (c.size : ℝ) * Real.sqrt ((2 ^ b + b * m :
        ℕ) : ℝ) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact scale_bound_of_sq_le hm0.le hε (by field_simp)
    fun hα hβ hp => size_ge_of_card_eval_eq_andreev_ge hm hα hβ c hd o hp hcorr

/-- Wire correlation bound counting only threshold shifts of the circuit's fixed bottom weights. -/
theorem card_eval_eq_andreev_le_of_depth_le_two_wireCount {b m : ℕ} (hm : 0 < m)
    {α β : ℝ} (hα : Real.sqrt ((2 : ℝ) ^ b) / 2 ≤ α) (hβ : 0 ≤ β)
    (c : Circuit signature (2 ^ b + b * m) 1) (hd : c.depth ≤ 2) (o : Fin 1) :
    (#{w : BitString (2 ^ b + b * m) | c.eval interpretation w o = andreev b m w} : ℝ) ≤
      (2 : ℝ) ^ (2 ^ b + b * m) * (1 / 2 +
        (α * Real.sqrt (4 * (c.wireCount : ℝ) * (1 / (m : ℝ)) * Real.sqrt (1 / (m : ℝ))) + β) /
          (2 : ℝ) ^ b + andreevWeightTail b (c.wireCount + 1) α β) := by
  classical
  exact card_eval_eq_andreev_le_of_unforced_mean_le hm hα hβ (by positivity) _ _
    (fun _ => (min_le_left _ _).trans
      (Nat.add_le_add_right (card_circuitLiveWeights_le_wireCount c o _) 1)) _
    (fun σ => isDepthTwoOverWeights_eval_embedUpdate c hd o
      (andreevLiveVar_injective b m σ))
    (by
      simpa only [Fintype.card_fin, univ_image_andreevLiveVar_eq_blockLiveSet] using
        sum_circuitUnforcedAtMostOneCount_blockLiveSet_le c o _
          (andreevBlockVar_joint_injective b m))

/-- Explicit wire lower bound with separate slope and offset. -/
theorem wireCount_ge_of_card_eval_eq_andreev_ge {b m : ℕ} (hm : 0 < m)
    {α β ε : ℝ} (hα : Real.sqrt ((2 : ℝ) ^ b) / 2 ≤ α) (hβ : 0 ≤ β)
    (c : Circuit signature (2 ^ b + b * m) 1) (hd : c.depth ≤ 2) (o : Fin 1)
    (hpos : 0 ≤ (2 : ℝ) ^ b * (ε - andreevWeightTail b (c.wireCount + 1) α β) - β)
    (hcorr : (2 : ℝ) ^ (2 ^ b + b * m) * (1 / 2 + ε) ≤
      (#{w : BitString (2 ^ b + b * m) | c.eval interpretation w o = andreev b m w} : ℝ)) :
    ((2 : ℝ) ^ b * (ε - andreevWeightTail b (c.wireCount + 1) α β) - β) ^ 2 ≤
      α ^ 2 * (4 * (c.wireCount : ℝ) * (1 / (m : ℝ)) * Real.sqrt (1 / (m : ℝ))) :=
  sq_le_of_corr_le (by positivity) hpos (hcorr.trans
    (card_eval_eq_andreev_le_of_depth_le_two_wireCount hm hα hβ c hd o))

/-- Canonical wire bound: the counting loss is `b + 2 + log (c.wireCount + 1)`.
For polynomial resources this is linear in `b`, saving one logarithm over unrestricted LTF
  counting. -/
theorem wireCount_ge_of_card_eval_eq_andreev_ge_of_le_eps {b m : ℕ} (hm : 0 < m)
    {ε : ℝ} (hε : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ ε)
    (c : Circuit signature (2 ^ b + b * m) 1) (hd : c.depth ≤ 2) (o : Fin 1)
    (hcorr : (2 : ℝ) ^ (2 ^ b + b * m) * (1 / 2 + ε) ≤
      (#{w : BitString (2 ^ b + b * m) | c.eval interpretation w o = andreev b m w} : ℝ)) :
    (m : ℝ) * Real.sqrt (m : ℝ) * (2 : ℝ) ^ b * ε ^ 2 ≤
      36 * ((b : ℝ) + 2 + Real.log (c.wireCount + 1)) * (c.wireCount : ℝ) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hAB : (m : ℝ) * Real.sqrt m *
      (4 * (c.wireCount : ℝ) * (1 / (m : ℝ)) * Real.sqrt (1 / (m : ℝ))) =
      4 * (c.wireCount : ℝ) * 1 := by
    rw [Real.sqrt_div' _ hm0.le, Real.sqrt_one]
    field_simp
  simpa only [mul_one] using scale_bound_of_sq_le (by positivity) hε hAB
    fun hα hβ hp => wireCount_ge_of_card_eval_eq_andreev_ge hm hα hβ c hd o hp hcorr

private theorem card_eval_eq_andreev_of_computes {b m : ℕ}
    (c : Circuit signature (2 ^ b + b * m) 1)
    (hcomp : c.Computes interpretation (single (andreev b m))) :
    (2 : ℝ) ^ (2 ^ b + b * m) * (1 / 2 + 1 / 2) ≤
      (#{w : BitString (2 ^ b + b * m) | c.eval interpretation w 0 = andreev b m w} : ℝ) := by
  have hall : (univ.filter fun w => c.eval interpretation w 0 = andreev b m w) = univ :=
    filter_true_of_mem fun w _ => congrFun (hcomp w) 0
  rw [hall, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  cast_linarith

/-- Exact computation specializes the improved average-case bound at `ε = 1 / 2`. -/
theorem size_ge_of_computes_andreev {b m : ℕ} (hm : 0 < m)
    (hb : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ 1 / 2)
    (c : Circuit signature (2 ^ b + b * m) 1) (hd : c.depth ≤ 2)
    (hcomp : c.Computes interpretation (single (andreev b m))) :
    (m : ℝ) * (2 : ℝ) ^ b * (1 / 2) ^ 2 ≤
      36 * ((b : ℝ) + 2 + Real.log (c.size + 1)) * (c.size : ℝ) * Real.sqrt ((2 ^ b + b * m :
        ℕ) : ℝ) :=
  size_ge_of_card_eval_eq_andreev_ge_of_le_eps hm hb c hd 0
    (card_eval_eq_andreev_of_computes c hcomp)

/-- Exact computation specializes the improved average-case bound at `ε = 1 / 2`. -/
theorem wireCount_ge_of_computes_andreev {b m : ℕ} (hm : 0 < m)
    (hb : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ 1 / 2)
    (c : Circuit signature (2 ^ b + b * m) 1) (hd : c.depth ≤ 2)
    (hcomp : c.Computes interpretation (single (andreev b m))) :
    (m : ℝ) * Real.sqrt (m : ℝ) * (2 : ℝ) ^ b * (1 / 2) ^ 2 ≤
      36 * ((b : ℝ) + 2 + Real.log (c.wireCount + 1)) * (c.wireCount : ℝ) :=
  wireCount_ge_of_card_eval_eq_andreev_ge_of_le_eps hm hb c hd 0
    (card_eval_eq_andreev_of_computes c hcomp)

/-- Remove the logarithm of the resource by splitting at `2 ^ (3 * b)`. -/
private theorem resource_bound_of_log_bound (b r : ℕ) {A ε D : ℝ} (_ : 0 ≤ A) (hD : 0 ≤ D)
    (hA : A ≤ (2 : ℝ) ^ b * (2 : ℝ) ^ b * D)
    (hε : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ ε) (hε1 : ε ≤ 1)
    (hsmall : A * (2 : ℝ) ^ b * ε ^ 2 ≤ 36 * ((b : ℝ) + 2 + Real.log (r + 1)) * r * D) :
    A * (2 : ℝ) ^ b * ε ^ 2 ≤ 144 * ((b : ℝ) + 2) * r * D := by
  by_cases hr : r < 2 ^ (3 * b)
  · have hlog : Real.log ((r : ℝ) + 1) ≤ 3 * (b : ℝ) := by
      have hr' : (r : ℝ) + 1 ≤ (2 : ℝ) ^ (3 * b) := by cast_linarith
      real_log [hr', Real.two_pow_le_exp (3 * b)]
    exact hsmall.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hlog] : 36 * ((b : ℝ) + 2 + Real.log (r + 1)) ≤ 144 * ((b : ℝ) + 2))
      (Nat.cast_nonneg r)) hD)
  · have hε0 : 0 ≤ ε :=
      (by positivity : 0 ≤ 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b)).trans hε
    have hεsq : ε ^ 2 ≤ 1 := pow_le_one₀ hε0 hε1
    have hr' : (2 : ℝ) ^ (3 * b) ≤ r := by exact_mod_cast not_lt.mp hr
    calc A * (2 : ℝ) ^ b * ε ^ 2
        ≤ ((2 : ℝ) ^ b * (2 : ℝ) ^ b * D) * (2 : ℝ) ^ b * 1 := by gcongr
      _ = (2 : ℝ) ^ (3 * b) * D := by rw [Nat.mul_comm 3 b, pow_mul]; ring
      _ ≤ (r : ℝ) * D := mul_le_mul_of_nonneg_right hr' hD
      _ ≤ 144 * ((b : ℝ) + 2) * r * D := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (Nat.cast_nonneg r) (by cast_linarith only)) hD

/-- Explicit gate bound with a linear counting loss in `b`, valid when `m ≤ 2 ^ b`.
At `b * m = 2 ^ b` this gives `Ω(ε² n^(3/2) / log² n)`. -/
theorem size_ge_of_card_eval_eq_andreev_ge_of_le_two_pow {b m : ℕ} (hm : 0 < m)
    (hmN : m ≤ 2 ^ b) {ε : ℝ}
    (hε : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ ε) (hε1 : ε ≤ 1)
    (c : Circuit signature (2 ^ b + b * m) 1) (hd : c.depth ≤ 2) (o : Fin 1)
    (hcorr : (2 : ℝ) ^ (2 ^ b + b * m) * (1 / 2 + ε) ≤
      (#{w : BitString (2 ^ b + b * m) | c.eval interpretation w o = andreev b m w} : ℝ)) :
    (m : ℝ) * (2 : ℝ) ^ b * ε ^ 2 ≤
      144 * ((b : ℝ) + 2) * (c.size : ℝ) * Real.sqrt ((2 ^ b + b * m : ℕ) : ℝ) := by
  have hmN' : (m : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast hmN
  have hN1 : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
  have hs1 : (1 : ℝ) ≤ Real.sqrt ((2 ^ b + b * m : ℕ) : ℝ) := Real.one_le_sqrt.mpr
    (by exact_mod_cast (show 1 ≤ 2 ^ b + b * m by have := Nat.one_le_two_pow (n := b); omega))
  have hA : (m : ℝ) ≤ (2 : ℝ) ^ b * (2 : ℝ) ^ b * Real.sqrt ((2 ^ b + b * m : ℕ) : ℝ) := by
    have h1 : 1 ≤ (2 : ℝ) ^ b * Real.sqrt ((2 ^ b + b * m : ℕ) : ℝ) :=
      one_le_mul_of_one_le_of_one_le hN1 hs1
    calc (m : ℝ) ≤ (2 : ℝ) ^ b * 1 := by rw [mul_one]; exact hmN'
      _ ≤ (2 : ℝ) ^ b * ((2 : ℝ) ^ b * Real.sqrt ((2 ^ b + b * m : ℕ) : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ b * (2 : ℝ) ^ b * Real.sqrt ((2 ^ b + b * m : ℕ) : ℝ) := by ring
  exact resource_bound_of_log_bound b c.size (Nat.cast_nonneg m) (by positivity) hA hε hε1
    (size_ge_of_card_eval_eq_andreev_ge_of_le_eps hm hε c hd o hcorr)

/-- Explicit active-wire bound with linear counting loss in `b`.
At `b * m = 2 ^ b` this gives `Ω(ε² n^(5/2) / log^(5/2) n)`. -/
theorem wireCount_ge_of_card_eval_eq_andreev_ge_of_le_two_pow {b m : ℕ} (hm : 0 < m)
    (hmN : m ≤ 2 ^ b) {ε : ℝ}
    (hε : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ ε) (hε1 : ε ≤ 1)
    (c : Circuit signature (2 ^ b + b * m) 1) (hd : c.depth ≤ 2) (o : Fin 1)
    (hcorr : (2 : ℝ) ^ (2 ^ b + b * m) * (1 / 2 + ε) ≤
      (#{w : BitString (2 ^ b + b * m) | c.eval interpretation w o = andreev b m w} : ℝ)) :
    (m : ℝ) * Real.sqrt (m : ℝ) * (2 : ℝ) ^ b * ε ^ 2 ≤
      144 * ((b : ℝ) + 2) * (c.wireCount : ℝ) := by
  have hmN' : (m : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast hmN
  have hsN : Real.sqrt (m : ℝ) ≤ (2 : ℝ) ^ b :=
    Real.sqrt_le_iff.2 ⟨by positivity,
      hmN'.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) two_ne_zero)⟩
  have hA : (m : ℝ) * Real.sqrt (m : ℝ) ≤ (2 : ℝ) ^ b * (2 : ℝ) ^ b * 1 := by
    rw [mul_one]
    exact mul_le_mul hmN' hsN (Real.sqrt_nonneg _) (by positivity)
  simpa only [mul_one] using resource_bound_of_log_bound b c.wireCount (D := 1)
    (by positivity) zero_le_one hA hε hε1
    (by simpa only [mul_one] using
      wireCount_ge_of_card_eval_eq_andreev_ge_of_le_eps hm hε c hd o hcorr)

end Cslib.Circuits.Boolean.WeightedThreshold

end

/-! ## Approximate majorities and majority votes -/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open BitString Finset

/-! ### Averaging an approximate majority -/

/-- **Averaging.** If on every input at least `t (1 / 2 + ε)` of the circuits `C i` output Andreev's
function, then one of them agrees with it on at least a `1 / 2 + ε` fraction of all inputs. -/
theorem exists_card_eval_eq_andreev_ge_of_approxMajority {b m t : ℕ} (ht : 0 < t) {ε : ℝ}
    (C : Fin t → Circuit signature (2 ^ b + b * m) 1)
    (hmaj : ∀ w : BitString (2 ^ b + b * m),
      (t : ℝ) * (1 / 2 + ε) ≤ (#{i | (C i).eval interpretation w 0 = andreev b m w} : ℝ)) :
    ∃ i, (2 : ℝ) ^ (2 ^ b + b * m) * (1 / 2 + ε) ≤
      (#{w : BitString (2 ^ b + b * m) | (C i).eval interpretation w 0 = andreev b m w} : ℝ) := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  obtain ⟨i, hi⟩ := exists_mul_card_le_card_filter_of_forall
    (fun i w => (C i).eval interpretation w 0 = andreev b m w) (r := 1 / 2 + ε)
    fun w => by simpa only [Fintype.card_fin, mul_comm] using hmaj w
  refine ⟨i, ?_⟩
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat, mul_comm] using hi

/-- An agreement fraction `1 / 2 + ε` forces `ε ≤ 1 / 2`. -/
private theorem le_half_of_card_eval_eq_andreev_ge {b m : ℕ} {ε : ℝ}
    (c : Circuit signature (2 ^ b + b * m) 1)
    (hcorr : (2 : ℝ) ^ (2 ^ b + b * m) * (1 / 2 + ε) ≤
      (#{w : BitString (2 ^ b + b * m) | c.eval interpretation w 0 = andreev b m w} : ℝ)) :
    ε ≤ 1 / 2 := by
  have hle : (#{w : BitString (2 ^ b + b * m) | c.eval interpretation w 0 = andreev b m w} : ℝ) ≤
      (2 : ℝ) ^ (2 ^ b + b * m) := by
    simpa [Fintype.card_bool] using (Nat.cast_le (α := ℝ)).mpr
      (card_filter_le (univ : Finset (BitString (2 ^ b + b * m))) _)
  nlinarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ b + b * m))]

/-! ### Gate and wire bounds for approximate majorities -/

private theorem log_cast_add_one_nonneg (s : ℕ) : 0 ≤ Real.log ((s : ℝ) + 1) :=
  Real.log_nonneg (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])

/-- Gate bound for an `ε`-approximate majority of depth-two circuits with at most `s` gates each. -/
theorem size_ge_of_approxMajority_andreev {b m t : ℕ} (hm : 0 < m) (ht : 0 < t) {ε : ℝ}
    (hε : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ ε)
    (C : Fin t → Circuit signature (2 ^ b + b * m) 1) (hd : ∀ i, (C i).depth ≤ 2)
    {s : ℕ} (hs : ∀ i, (C i).size ≤ s)
    (hmaj : ∀ w : BitString (2 ^ b + b * m),
      (t : ℝ) * (1 / 2 + ε) ≤ (#{i | (C i).eval interpretation w 0 = andreev b m w} : ℝ)) :
    (m : ℝ) * (2 : ℝ) ^ b * ε ^ 2 ≤
      36 * ((b : ℝ) + 2 + Real.log (s + 1)) * (s : ℝ) * Real.sqrt ((2 ^ b + b * m : ℕ) : ℝ) := by
  obtain ⟨i, hi⟩ := exists_card_eval_eq_andreev_ge_of_approxMajority ht C hmaj
  have hsi : ((C i).size : ℝ) ≤ s := by exact_mod_cast hs i
  have hlog := log_cast_add_one_nonneg s
  refine (size_ge_of_card_eval_eq_andreev_ge_of_le_eps hm hε (C i) (hd i) 0 hi).trans ?_
  gcongr

/-- Gate bound for an `ε`-approximate majority of depth-two circuits with at most `s` gates each,
with a linear counting loss in `b`, valid when `m ≤ 2 ^ b`. -/
theorem size_ge_of_approxMajority_andreev_of_le_two_pow {b m t : ℕ} (hm : 0 < m)
    (hmN : m ≤ 2 ^ b) (ht : 0 < t) {ε : ℝ}
    (hε : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ ε)
    (C : Fin t → Circuit signature (2 ^ b + b * m) 1) (hd : ∀ i, (C i).depth ≤ 2)
    {s : ℕ} (hs : ∀ i, (C i).size ≤ s)
    (hmaj : ∀ w : BitString (2 ^ b + b * m),
      (t : ℝ) * (1 / 2 + ε) ≤ (#{i | (C i).eval interpretation w 0 = andreev b m w} : ℝ)) :
    (m : ℝ) * (2 : ℝ) ^ b * ε ^ 2 ≤
      144 * ((b : ℝ) + 2) * (s : ℝ) * Real.sqrt ((2 ^ b + b * m : ℕ) : ℝ) := by
  obtain ⟨i, hi⟩ := exists_card_eval_eq_andreev_ge_of_approxMajority ht C hmaj
  have hε1 : ε ≤ 1 := (le_half_of_card_eval_eq_andreev_ge (C i) hi).trans (by norm_num)
  have hsi : ((C i).size : ℝ) ≤ s := by exact_mod_cast hs i
  refine (size_ge_of_card_eval_eq_andreev_ge_of_le_two_pow hm hmN hε hε1 (C i) (hd i) 0
    hi).trans ?_
  gcongr

/-- Wire bound for an `ε`-approximate majority of depth-two circuits with at most `s` active wires
each. -/
theorem wireCount_ge_of_approxMajority_andreev {b m t : ℕ} (hm : 0 < m) (ht : 0 < t) {ε : ℝ}
    (hε : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ ε)
    (C : Fin t → Circuit signature (2 ^ b + b * m) 1) (hd : ∀ i, (C i).depth ≤ 2)
    {s : ℕ} (hs : ∀ i, (C i).wireCount ≤ s)
    (hmaj : ∀ w : BitString (2 ^ b + b * m),
      (t : ℝ) * (1 / 2 + ε) ≤ (#{i | (C i).eval interpretation w 0 = andreev b m w} : ℝ)) :
    (m : ℝ) * Real.sqrt (m : ℝ) * (2 : ℝ) ^ b * ε ^ 2 ≤
      36 * ((b : ℝ) + 2 + Real.log (s + 1)) * (s : ℝ) := by
  obtain ⟨i, hi⟩ := exists_card_eval_eq_andreev_ge_of_approxMajority ht C hmaj
  have hsi : ((C i).wireCount : ℝ) ≤ s := by exact_mod_cast hs i
  have hlog := log_cast_add_one_nonneg s
  refine (wireCount_ge_of_card_eval_eq_andreev_ge_of_le_eps hm hε (C i) (hd i) 0 hi).trans ?_
  gcongr

/-- Wire bound for an `ε`-approximate majority of depth-two circuits with at most `s` active wires
each, with a linear counting loss in `b`, valid when `m ≤ 2 ^ b`. -/
theorem wireCount_ge_of_approxMajority_andreev_of_le_two_pow {b m t : ℕ} (hm : 0 < m)
    (hmN : m ≤ 2 ^ b) (ht : 0 < t) {ε : ℝ}
    (hε : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ ε)
    (C : Fin t → Circuit signature (2 ^ b + b * m) 1) (hd : ∀ i, (C i).depth ≤ 2)
    {s : ℕ} (hs : ∀ i, (C i).wireCount ≤ s)
    (hmaj : ∀ w : BitString (2 ^ b + b * m),
      (t : ℝ) * (1 / 2 + ε) ≤ (#{i | (C i).eval interpretation w 0 = andreev b m w} : ℝ)) :
    (m : ℝ) * Real.sqrt (m : ℝ) * (2 : ℝ) ^ b * ε ^ 2 ≤ 144 * ((b : ℝ) + 2) * (s : ℝ) := by
  obtain ⟨i, hi⟩ := exists_card_eval_eq_andreev_ge_of_approxMajority ht C hmaj
  have hε1 : ε ≤ 1 := (le_half_of_card_eval_eq_andreev_ge (C i) hi).trans (by norm_num)
  have hsi : ((C i).wireCount : ℝ) ≤ s := by exact_mod_cast hs i
  refine (wireCount_ge_of_card_eval_eq_andreev_ge_of_le_two_pow hm hmN hε hε1 (C i) (hd i) 0
    hi).trans ?_
  gcongr

/-! ### Top fan-in of majority votes -/

/-- A strict majority of `t` votes is a `1 / (2 t)`-approximate majority. -/
private theorem mul_half_add_inv_le_of_lt_two_mul {t k : ℕ} (h : t < 2 * k) :
    (t : ℝ) * (1 / 2 + 1 / (2 * t)) ≤ k := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have htinv : (t : ℝ) * (1 / (2 * t)) = 1 / 2 := by field_simp
    rw [mul_add, htinv]
    cast_linarith [h]

/-- On every input strictly more than half of the votes are correct, so the family is nonempty. -/
private theorem pos_of_majorityVote {b m t : ℕ} (C : Fin t → Circuit signature (2 ^ b + b * m) 1)
    (hvote : ∀ w : BitString (2 ^ b + b * m),
      t < 2 * #{i | (C i).eval interpretation w 0 = andreev b m w}) : 0 < t := by
  have h := hvote fun _ => false
  have hle := card_filter_le (univ : Finset (Fin t))
    fun i => (C i).eval interpretation (fun _ => false) 0 = andreev b m fun _ => false
  rw [card_univ, Fintype.card_fin] at hle
  omega

/-- Multiplying the `ε = 1 / (2 t)` bound by `4 t²`. -/
private theorem le_four_mul_sq_mul_of_mul_inv_sq_le {t : ℕ} (ht : 0 < t) {L R : ℝ}
    (h : L * (1 / (2 * (t : ℝ))) ^ 2 ≤ R) : L ≤ 4 * (t : ℝ) ^ 2 * R := by
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hL : L = 4 * (t : ℝ) ^ 2 * (L * (1 / (2 * (t : ℝ))) ^ 2) := by field_simp; ring
  exact hL.trans_le (mul_le_mul_of_nonneg_left h (by positivity))

/-- **Top fan-in, gates.** If on every input strictly more than half of the depth-two circuits
`C i` (each with at most `s` gates) output Andreev's function, and
`3 (b + 2) / √(2 ^ b) ≤ 1 / (2 t)`, then `m · 2^b ≤ 144 t² (b + 2 + log (s + 1)) s √n`. -/
theorem size_ge_of_majorityVote_andreev {b m t : ℕ} (hm : 0 < m)
    (hb : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ 1 / (2 * t))
    (C : Fin t → Circuit signature (2 ^ b + b * m) 1) (hd : ∀ i, (C i).depth ≤ 2)
    {s : ℕ} (hs : ∀ i, (C i).size ≤ s)
    (hvote : ∀ w : BitString (2 ^ b + b * m),
      t < 2 * #{i | (C i).eval interpretation w 0 = andreev b m w}) :
    (m : ℝ) * (2 : ℝ) ^ b ≤
      144 * (t : ℝ) ^ 2 * ((b : ℝ) + 2 + Real.log (s + 1)) * (s : ℝ) *
        Real.sqrt ((2 ^ b + b * m : ℕ) : ℝ) := by
  have ht := pos_of_majorityVote C hvote
  linarith [le_four_mul_sq_mul_of_mul_inv_sq_le ht (size_ge_of_approxMajority_andreev hm ht hb C hd
    hs fun w => mul_half_add_inv_le_of_lt_two_mul (hvote w))]

/-- **Top fan-in, gates**, with a linear counting loss in `b`, valid when `m ≤ 2 ^ b`: a majority
vote as in `size_ge_of_majorityVote_andreev` has `m · 2^b ≤ 576 (b + 2) t² s √n`. -/
theorem size_ge_of_majorityVote_andreev_of_le_two_pow {b m t : ℕ} (hm : 0 < m)
    (hmN : m ≤ 2 ^ b) (hb : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ 1 / (2 * t))
    (C : Fin t → Circuit signature (2 ^ b + b * m) 1) (hd : ∀ i, (C i).depth ≤ 2)
    {s : ℕ} (hs : ∀ i, (C i).size ≤ s)
    (hvote : ∀ w : BitString (2 ^ b + b * m),
      t < 2 * #{i | (C i).eval interpretation w 0 = andreev b m w}) :
    (m : ℝ) * (2 : ℝ) ^ b ≤
      576 * ((b : ℝ) + 2) * (t : ℝ) ^ 2 * (s : ℝ) * Real.sqrt ((2 ^ b + b * m : ℕ) : ℝ) := by
  have ht := pos_of_majorityVote C hvote
  linarith [le_four_mul_sq_mul_of_mul_inv_sq_le ht (size_ge_of_approxMajority_andreev_of_le_two_pow
    hm hmN ht hb C hd hs fun w => mul_half_add_inv_le_of_lt_two_mul (hvote w))]

/-- **Top fan-in, wires.** If on every input strictly more than half of the depth-two circuits
`C i` (each with at most `s` active wires) output Andreev's function, and
`3 (b + 2) / √(2 ^ b) ≤ 1 / (2 t)`, then `m · √m · 2^b ≤ 144 t² (b + 2 + log (s + 1)) s`. -/
theorem wireCount_ge_of_majorityVote_andreev {b m t : ℕ} (hm : 0 < m)
    (hb : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ 1 / (2 * t))
    (C : Fin t → Circuit signature (2 ^ b + b * m) 1) (hd : ∀ i, (C i).depth ≤ 2)
    {s : ℕ} (hs : ∀ i, (C i).wireCount ≤ s)
    (hvote : ∀ w : BitString (2 ^ b + b * m),
      t < 2 * #{i | (C i).eval interpretation w 0 = andreev b m w}) :
    (m : ℝ) * Real.sqrt (m : ℝ) * (2 : ℝ) ^ b ≤
      144 * (t : ℝ) ^ 2 * ((b : ℝ) + 2 + Real.log (s + 1)) * (s : ℝ) := by
  have ht := pos_of_majorityVote C hvote
  linarith [le_four_mul_sq_mul_of_mul_inv_sq_le ht (wireCount_ge_of_approxMajority_andreev hm ht hb
    C hd hs fun w => mul_half_add_inv_le_of_lt_two_mul (hvote w))]

/-- **Top fan-in, wires**, with a linear counting loss in `b`, valid when `m ≤ 2 ^ b`: a majority
vote as in `wireCount_ge_of_majorityVote_andreev` has `m · √m · 2^b ≤ 576 (b + 2) t² s`. -/
theorem wireCount_ge_of_majorityVote_andreev_of_le_two_pow {b m t : ℕ} (hm : 0 < m)
    (hmN : m ≤ 2 ^ b) (hb : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ 1 / (2 * t))
    (C : Fin t → Circuit signature (2 ^ b + b * m) 1) (hd : ∀ i, (C i).depth ≤ 2)
    {s : ℕ} (hs : ∀ i, (C i).wireCount ≤ s)
    (hvote : ∀ w : BitString (2 ^ b + b * m),
      t < 2 * #{i | (C i).eval interpretation w 0 = andreev b m w}) :
    (m : ℝ) * Real.sqrt (m : ℝ) * (2 : ℝ) ^ b ≤
      576 * ((b : ℝ) + 2) * (t : ℝ) ^ 2 * (s : ℝ) := by
  have ht := pos_of_majorityVote C hvote
  linarith [le_four_mul_sq_mul_of_mul_inv_sq_le ht
    (wireCount_ge_of_approxMajority_andreev_of_le_two_pow hm hmN ht hb C hd hs
      fun w => mul_half_add_inv_le_of_lt_two_mul (hvote w))]

end Cslib.Circuits.Boolean.WeightedThreshold

end

/-! ## Sign-coherent near-quadratic lower bound -/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open BitString Finset

variable {b m : ℕ}

/-! ### The cube restriction -/

/-- The input with truth table `x` and, in every address block `j`, ones exactly at the first
`s j` positions. -/
def andreevCubePoint (b m : ℕ) (x : BitString (2 ^ b)) (s : Fin b → ℕ) :
    BitString (2 ^ b + b * m) :=
  Fin.append x fun v => decide (((finProdFinEquiv.symm v).2 : ℕ) < s (finProdFinEquiv.symm v).1)

@[simp] theorem andreevCubePoint_andreevTableIndex (x : BitString (2 ^ b)) (s : Fin b → ℕ)
    (idx : Fin (2 ^ b)) : andreevCubePoint b m x s (andreevTableIndex b m idx) = x idx :=
  Fin.append_left _ _ _

@[simp] theorem andreevCubePoint_andreevBlockVar (x : BitString (2 ^ b)) (s : Fin b → ℕ)
    (j : Fin b) (t : Fin m) :
    andreevCubePoint b m x s (andreevBlockVar b m j t) = decide ((t : ℕ) < s j) := by
  rw [andreevCubePoint, andreevBlockVar, Fin.append_right, Equiv.symm_apply_apply]

/-- **The cube restriction**: the points `q + z` of the cube `q` are the embedded updates of the
live positions `q j` of the corner `q`. -/
theorem andreevCubePoint_add (x : BitString (2 ^ b)) (q : Fin b → Fin m) (z : BitString b) :
    andreevCubePoint b m x (fun j => q j + (z j).toNat) =
      embedUpdate (andreevLiveVar b m q) (andreevCubePoint b m x fun j => q j) z := by
  funext i
  refine Fin.addCases (fun idx => ?_) (fun v => ?_) i
  · change andreevCubePoint b m x _ (andreevTableIndex b m idx) = embedUpdate _ _ _
      (andreevTableIndex b m idx)
    rw [embedUpdate_of_notMem _ _ (andreevTableIndex_notMem_image_andreevLiveVar b m q idx)]
    simp
  · obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective v
    change andreevCubePoint b m x _ (andreevBlockVar b m j t) = embedUpdate _ _ _
      (andreevBlockVar b m j t)
    by_cases ht : t = q j
    · subst ht
      change _ = embedUpdate _ _ _ (andreevLiveVar b m q j)
      rw [embedUpdate_emb (andreevLiveVar_injective b m q), andreevCubePoint_andreevBlockVar]
      cases z j <;> simp
    · have hnot : andreevBlockVar b m j t ∉ univ.image (andreevLiveVar b m q) := fun h => by
        obtain ⟨j', -, hj'⟩ := mem_image.mp h
        obtain ⟨rfl, h'⟩ := andreevBlockVar_joint_injective b m j' (q j') j t hj'
        exact ht h'.symm
      rw [embedUpdate_of_notMem _ _ hnot, andreevCubePoint_andreevBlockVar,
        andreevCubePoint_andreevBlockVar]
      have : (t : ℕ) ≠ q j := fun h => ht (Fin.ext h)
      cases z j <;> simp; omega

/-- At a cube point, Andreev's function reads the table at the block counts modulo two. -/
theorem andreev_andreevCubePoint (x : BitString (2 ^ b)) {s : Fin b → ℕ} (hs : ∀ j, s j ≤ m) :
    andreev b m (andreevCubePoint b m x s) =
      x (BitString.equivFin b fun j => decide (s j % 2 = 1)) := by
  rw [andreev_eq_table_parities, andreevTable, andreevCubePoint_andreevTableIndex]
  congr 2 with j
  simp only [andreevParities, parity, parityOn, andreevCubePoint_andreevBlockVar,
    decide_eq_true_eq, Fin.card_filter_val_lt, min_eq_right (hs j)]

/-- On a cube, the values of Andreev's function determine the table. -/
theorem eq_of_andreev_andreevCubePoint_add {x x' : BitString (2 ^ b)} (q : Fin b → Fin m)
    (h : ∀ z : BitString b, andreev b m (andreevCubePoint b m x fun j => q j + (z j).toNat) =
      andreev b m (andreevCubePoint b m x' fun j => q j + (z j).toNat)) : x = x' := by
  have hs (z : BitString b) (j : Fin b) : q j + (z j).toNat ≤ m := by
    cases z j <;> simp [Nat.succ_le_of_lt (q j).isLt, (q j).isLt.le]
  funext idx
  set p := (BitString.equivFin b).symm idx
  let z : BitString b := fun j => p j ^^ decide ((q j : ℕ) % 2 = 1)
  have hpar (a : ℕ) (c : Bool) : decide ((a + (c ^^ decide (a % 2 = 1)).toNat) % 2 = 1) = c := by
    cases c <;> rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> simp [ha] <;> omega
  have hz : (fun j => decide ((q j + (z j).toNat) % 2 = 1)) = p := funext fun j => hpar _ _
  simpa only [andreev_andreevCubePoint x (hs z), andreev_andreevCubePoint x' (hs z), hz, p,
    Equiv.apply_symm_apply] using h z

/-! ### Lemma 14: many gates split each cube -/

/-- The number of bottom gates of `c` that split the cube `q` for the table `x`, i.e. are not
constant on the points `q + z`. -/
noncomputable def andreevCubeSplitCount (c : Circuit signature (2 ^ b + b * m) 1)
    (q : Fin b → Fin m) (x : BitString (2 ^ b)) : ℕ :=
  circuitUnforcedConstCount c 0 (univ.image (andreevLiveVar b m q))
    (andreevCubePoint b m x fun j => q j)

/-- The splitting bound `D₀ = max 0 (2 ^ b - b - 1 - log₂ (G + 1)) / (b + log₂ (G + 1))` of
Lemma 14, for `G` bottom gates. -/
noncomputable def andreevCubeSplitBound (b G : ℕ) : ℝ :=
  max 0 ((2 : ℝ) ^ b - b - 1 - Real.logb 2 (G + 1)) / (b + Real.logb 2 (G + 1))

theorem andreevCubeSplitBound_nonneg (b G : ℕ) : 0 ≤ andreevCubeSplitBound b G :=
  div_nonneg (le_max_left _ _) (add_nonneg (Nat.cast_nonneg _)
    (Real.logb_nonneg one_lt_two (by have : (0 : ℝ) ≤ G := Nat.cast_nonneg G; linarith)))

/-- `D₀` is antitone in the number of gates. -/
theorem andreevCubeSplitBound_anti (b : ℕ) {G G' : ℕ} (h : G ≤ G') :
    andreevCubeSplitBound b G' ≤ andreevCubeSplitBound b G := by
  have hG : (G : ℝ) ≤ G' := Nat.cast_le.mpr h
  have hlog : Real.logb 2 (G + 1) ≤ Real.logb 2 (G' + 1) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
  have hlog0 : 0 ≤ Real.logb 2 (G + 1) :=
    Real.logb_nonneg one_lt_two (by have : (0 : ℝ) ≤ G := Nat.cast_nonneg G; linarith)
  have hlog0' : 0 ≤ Real.logb 2 (G' + 1) := hlog0.trans hlog
  unfold andreevCubeSplitBound
  rcases le_or_gt ((2 : ℝ) ^ b - b - 1 - Real.logb 2 (G' + 1)) 0 with hn | hn
  · rw [max_eq_left hn, zero_div]
    exact div_nonneg (le_max_left _ _) (by positivity)
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp at hn; linarith
    have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
    exact div_le_div₀ (le_max_left _ _) (max_le_max le_rfl (by linarith)) (by linarith)
      (by linarith)

/-- At most all bottom gates split a cube. -/
theorem andreevCubeSplitCount_le (c : Circuit signature (2 ^ b + b * m) 1) (q : Fin b → Fin m)
    (x : BitString (2 ^ b)) : andreevCubeSplitCount c q x ≤ #(outputBottomGates c 0) := by
  rw [andreevCubeSplitCount, ← card_circuitSplitGates]
  exact card_le_card (circuitSplitGates_subset c 0 _ _)

/-- **Counting tables by splitting gates**: for a circuit of depth at most two computing
`andreev b m` with `G` bottom gates, at most `C(G, D) (2 ^ b - 1) ^ D (2 ^ b + 1)` tables have
exactly `D` bottom gates splitting the cube `q`. -/
theorem card_andreevCubeSplitCount_eq_le (c : Circuit signature (2 ^ b + b * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b m)))
    (q : Fin b → Fin m) (D : ℕ) :
    #{x : BitString (2 ^ b) | andreevCubeSplitCount c q x = D} ≤
      (#(outputBottomGates c 0)).choose D * (2 ^ b - 1) ^ D * (2 ^ b + 1) := by
  classical
  set F := univ.filter fun x : BitString (2 ^ b) => andreevCubeSplitCount c q x = D
  let P : BitString (2 ^ b) → BitString (2 ^ b + b * m) := fun x =>
    andreevCubePoint b m x fun j => q j
  let f : BitString (2 ^ b + b * m) → BitString b → Bool := fun w u =>
    c.eval interpretation (embedUpdate (andreevLiveVar b m q) w u) 0
  have hcomp' (w : BitString (2 ^ b + b * m)) : c.eval interpretation w 0 = andreev b m w :=
    congrFun (hcomp w) 0
  have hinj : Set.InjOn (f ∘ P) ↑F := fun x _ x' _ h =>
    eq_of_andreev_andreevCubePoint_add q fun z => by
      simpa only [Function.comp_apply, f, P, ← andreevCubePoint_add, hcomp'] using congrFun h z
  calc #F = #(F.image (f ∘ P)) := (card_image_of_injOn hinj).symm
    _ = #((F.image P).image f) := by rw [image_image]
    _ ≤ (#(outputBottomGates c 0)).choose D * (2 ^ Fintype.card (Fin b) - 1) ^ D *
          (2 ^ Fintype.card (Fin b) + 1) :=
        card_image_eval_embedUpdate_le c hd 0 (andreevLiveVar_injective b m q) _ D fun w hw => by
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
          exact (mem_filter.mp hx).2
    _ = _ := by rw [Fintype.card_fin]

/-- **Lemma 14, multiplicative form**: for a circuit of depth at most two computing `andreev b m`
with `G` bottom gates and every cube `q`,
`2 ^ N (N - b - 1 - log₂ (G + 1)) ≤ (b + log₂ (G + 1)) ∑ₓ d_q(x)`, `N = 2 ^ b`. -/
theorem two_pow_mul_sub_le_mul_sum_andreevCubeSplitCount (c : Circuit signature (2 ^ b + b * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b m)))
    (q : Fin b → Fin m) :
    (2 : ℝ) ^ 2 ^ b * ((2 : ℝ) ^ b - b - 1 - Real.logb 2 (#(outputBottomGates c 0) + 1)) ≤
      (b + Real.logb 2 (#(outputBottomGates c 0) + 1)) *
        ∑ x : BitString (2 ^ b), (andreevCubeSplitCount c q x : ℝ) := by
  set G := #(outputBottomGates c 0)
  have hfiber (D : ℕ) (_ : D ≤ G) :
      (#{x : BitString (2 ^ b) | andreevCubeSplitCount c q x = D} : ℝ) ≤
        (2 : ℝ) ^ (b + 1) * (((G : ℝ) + 1) * 2 ^ b) ^ D := by
    have hnat : #{x : BitString (2 ^ b) | andreevCubeSplitCount c q x = D} ≤
        2 ^ (b + 1) * ((G + 1) * 2 ^ b) ^ D := by
      refine (card_andreevCubeSplitCount_eq_le c hd hcomp q D).trans ?_
      calc G.choose D * (2 ^ b - 1) ^ D * (2 ^ b + 1)
          ≤ (G + 1) ^ D * (2 ^ b) ^ D * 2 ^ (b + 1) := by
            gcongr
            · exact (Nat.choose_le_pow G D).trans (Nat.pow_le_pow_left (Nat.le_succ G) D)
            · exact Nat.sub_le _ _
            · rw [pow_succ]; have := Nat.one_le_two_pow (n := b); omega
        _ = 2 ^ (b + 1) * ((G + 1) * 2 ^ b) ^ D := by rw [mul_pow]; ring
    exact_mod_cast hnat
  have key := Real.card_mul_log_sub_le_of_card_fiber_le (andreevCubeSplitCount c q)
    (andreevCubeSplitCount_le c q) (by positivity)
    (by have : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ one_le_two
        nlinarith [Nat.cast_nonneg (α := ℝ) G]) hfiber
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcard : (Fintype.card (BitString (2 ^ b)) : ℝ) = (2 : ℝ) ^ 2 ^ b := by simp [BitString]
  have hlogb : Real.log ((G : ℝ) + 1) = Real.logb 2 (G + 1) * Real.log 2 := by
    rw [Real.logb, div_mul_cancel₀ _ hl2.ne']
  rw [hcard, Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, hlogb] at key
  push_cast at key
  exact le_of_mul_le_mul_right (by nlinarith [key]) hl2

/-- **Lemma 14** (Reitwiessner, Lemma 14): for a circuit of depth at most two computing
`andreev b m` with `G` bottom gates and every cube `q`, the number of splitting bottom gates
averages at least `D₀ = andreevCubeSplitBound b G` over the `2 ^ N` tables. -/
theorem two_pow_mul_andreevCubeSplitBound_le (c : Circuit signature (2 ^ b + b * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b m)))
    (q : Fin b → Fin m) :
    (2 : ℝ) ^ 2 ^ b * andreevCubeSplitBound b #(outputBottomGates c 0) ≤
      ∑ x : BitString (2 ^ b), (andreevCubeSplitCount c q x : ℝ) := by
  set G := #(outputBottomGates c 0)
  have hsum : 0 ≤ ∑ x : BitString (2 ^ b), (andreevCubeSplitCount c q x : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hL : 0 ≤ Real.logb 2 ((G : ℝ) + 1) :=
    Real.logb_nonneg one_lt_two (by have : (0 : ℝ) ≤ G := Nat.cast_nonneg G; linarith)
  have hmain := two_pow_mul_sub_le_mul_sum_andreevCubeSplitCount c hd hcomp q
  unfold andreevCubeSplitBound
  rcases le_or_gt ((2 : ℝ) ^ b - b - 1 - Real.logb 2 (G + 1)) 0 with hn | hn
  · rwa [max_eq_left hn, zero_div, mul_zero]
  · rcases Nat.eq_zero_or_pos b with rfl | h0
    · simp at hn; linarith
    have hb : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr h0
    rwa [max_eq_right hn.le, ← mul_div_assoc, div_le_iff₀ (by linarith), mul_comm _ (_ + _)]

/-! ### Lemma 15: a sign-coherent gate splits few cubes -/

/-- A gate's weighted sum at a cube point splits into its table part and the block forms
`s ↦ ∑ t < s, a (andreevBlockVar b m j t)`. -/
theorem sum_mul_andreevCubePoint (a : Fin (2 ^ b + b * m) → ℝ) (x : BitString (2 ^ b))
    (s : Fin b → ℕ) :
    ∑ i, a i * (andreevCubePoint b m x s i).toNat =
      (∑ idx, a (andreevTableIndex b m idx) * (x idx).toNat) +
        ∑ j, ∑ t : Fin m, if (t : ℕ) < s j then a (andreevBlockVar b m j t) else 0 := by
  rw [Fin.sum_univ_add]
  congr 1
  · exact sum_congr rfl fun idx _ =>
      congrArg (a _ * Bool.toNat ·) (andreevCubePoint_andreevTableIndex x s idx)
  · rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
    change a (andreevBlockVar b m j t) *
      ((andreevCubePoint b m x s (andreevBlockVar b m j t)).toNat : ℝ) = _
    by_cases h : (t : ℕ) < s j <;> simp [h]

/-- The block form of a block with nonnegative weights is monotone, and with nonpositive weights
antitone. -/
theorem monotone_or_antitone_blockForm {a : Fin (2 ^ b + b * m) → ℝ}
    (ha : IsSignCoherent (andreevBlockVar b m) a) (j : Fin b) :
    Monotone (fun s : ℕ => ∑ t : Fin m, if (t : ℕ) < s then a (andreevBlockVar b m j t) else 0) ∨
      Antitone fun s : ℕ =>
        ∑ t : Fin m, if (t : ℕ) < s then a (andreevBlockVar b m j t) else 0 := by
  rcases ha j with h | h
  · refine Or.inl fun s s' hs => sum_le_sum fun t _ => ?_
    split_ifs <;> first | exact le_rfl | exact h t | omega
  · refine Or.inr fun s s' hs => sum_le_sum fun t _ => ?_
    split_ifs <;> first | exact le_rfl | exact h t | omega

/-- A gate that splits the cube `q` for the table `x` makes the threshold of its block forms split
`q`. -/
theorem cubeSplits_of_mem_circuitSplitGates {c : Circuit signature (2 ^ b + b * m) 1}
    {q : Fin b → Fin m} {x : BitString (2 ^ b)} {k : Fin c.size}
    (hk : k ∈ circuitSplitGates c 0 (univ.image (andreevLiveVar b m q))
      (andreevCubePoint b m x fun j => q j)) :
    Cslib.Combinatorics.CubeSplits
      (fun j s => ∑ t : Fin m,
        if (t : ℕ) < s then inputWeight c.program k (andreevBlockVar b m j t) else 0)
      ((c.program.lines k).op.threshold -
        ∑ idx, inputWeight c.program k (andreevTableIndex b m idx) * (x idx).toNat) q := by
  have hnf := not_forcedToConst_of_mem_circuitSplitGates hk
  rw [forcedToConst_image_iff (andreevLiveVar_injective b m q)] at hnf
  push Not at hnf
  obtain ⟨u, v, huv⟩ := hnf
  let θ := (c.program.lines k).op.threshold -
    ∑ idx, inputWeight c.program k (andreevTableIndex b m idx) * (x idx).toNat
  let S (z : BitString b) := ∑ j, ∑ t : Fin m,
    if (t : ℕ) < q j + (z j).toNat then inputWeight c.program k (andreevBlockVar b m j t) else 0
  have hval (z : BitString b) :
      ltfEval (inputWeight c.program k) (c.program.lines k).op.threshold
        (embedUpdate (andreevLiveVar b m q) (andreevCubePoint b m x fun j => q j) z) =
      decide (θ ≤ S z) := by
    rw [← andreevCubePoint_add, ltfEval, sum_mul_andreevCubePoint]
    simp only [← sub_le_iff_le_add', θ, S]
  rw [hval, hval, ne_eq, decide_eq_decide] at huv
  rw [Cslib.Combinatorics.cubeSplits_iff]
  by_cases hu : θ ≤ S u
  · exact ⟨v, u, not_le.mp fun hv => huv (iff_of_true hu hv), hu⟩
  · exact ⟨u, v, not_le.mp hu, of_not_not fun hv => huv (iff_of_false hu hv)⟩

/-- **Lemma 15** (Reitwiessner, Lemma 15): for every table `x`, a sign-coherent gate splits at most
`m ^ b - (m - 1) ^ b` of the `m ^ b` cubes. -/
theorem card_cubes_mem_circuitSplitGates_le (c : Circuit signature (2 ^ b + b * m) 1)
    {k : Fin c.size} (hk : IsSignCoherent (andreevBlockVar b m) (inputWeight c.program k))
    (x : BitString (2 ^ b)) :
    #{q : Fin b → Fin m | k ∈ circuitSplitGates c 0 (univ.image (andreevLiveVar b m q))
      (andreevCubePoint b m x fun j => q j)} ≤ m ^ b - (m - 1) ^ b := by
  classical
  refine (card_le_card fun q hq => mem_filter.mpr ⟨mem_univ q,
    cubeSplits_of_mem_circuitSplitGates (mem_filter.mp hq).2⟩).trans ?_
  simpa only [Fintype.card_fin] using
    Cslib.Combinatorics.card_cubeSplits_le _ (monotone_or_antitone_blockForm hk) _

/-- Summed over all cubes, the splitting gates of a circuit with sign-coherent bottom gates number
at most `G (m ^ b - (m - 1) ^ b)` for every table. -/
theorem sum_andreevCubeSplitCount_le (c : Circuit signature (2 ^ b + b * m) 1)
    (hcoh : ∀ k ∈ outputBottomGates c 0,
      IsSignCoherent (andreevBlockVar b m) (inputWeight c.program k))
    (x : BitString (2 ^ b)) :
    ∑ q : Fin b → Fin m, andreevCubeSplitCount c q x ≤
      #(outputBottomGates c 0) * (m ^ b - (m - 1) ^ b) := by
  classical
  set S : (Fin b → Fin m) → Finset (Fin c.size) := fun q =>
    circuitSplitGates c 0 (univ.image (andreevLiveVar b m q)) (andreevCubePoint b m x fun j => q j)
  have hcount (q : Fin b → Fin m) : andreevCubeSplitCount c q x =
      ∑ k ∈ outputBottomGates c 0, if k ∈ S q then 1 else 0 := by
    rw [andreevCubeSplitCount, ← card_circuitSplitGates, sum_boole, Nat.cast_id]
    congr 1
    exact (filter_mem_eq_inter.trans (inter_eq_right.mpr (circuitSplitGates_subset c 0 _ _))).symm
  simp_rw [hcount]
  rw [sum_comm]
  calc ∑ k ∈ outputBottomGates c 0, ∑ q : Fin b → Fin m, (if k ∈ S q then 1 else 0)
      ≤ ∑ _k ∈ outputBottomGates c 0, (m ^ b - (m - 1) ^ b) := sum_le_sum fun k hk => by
        rw [sum_boole, Nat.cast_id]
        exact card_cubes_mem_circuitSplitGates_le c (hcoh k hk) x
    _ = #(outputBottomGates c 0) * (m ^ b - (m - 1) ^ b) := by rw [sum_const, smul_eq_mul]

/-! ### Theorem 13 -/

/-- **Theorem 13** (Reitwiessner, Theorem 13): a depth-two weighted threshold circuit computing
`andreev b m` whose `G` bottom gates are sign-coherent satisfies
`m ^ b D₀ ≤ (m ^ b - (m - 1) ^ b) G`, i.e. `G ≥ m ^ b / (m ^ b - (m - 1) ^ b) · D₀`. -/
theorem pow_mul_andreevCubeSplitBound_le (c : Circuit signature (2 ^ b + b * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b m)))
    (hcoh : ∀ k ∈ outputBottomGates c 0,
      IsSignCoherent (andreevBlockVar b m) (inputWeight c.program k)) :
    (m : ℝ) ^ b * andreevCubeSplitBound b #(outputBottomGates c 0) ≤
      ((m ^ b - (m - 1) ^ b : ℕ) : ℝ) * #(outputBottomGates c 0) := by
  set G := #(outputBottomGates c 0)
  have hlow : (m : ℝ) ^ b * ((2 : ℝ) ^ 2 ^ b * andreevCubeSplitBound b G) ≤
      ∑ q : Fin b → Fin m, ∑ x : BitString (2 ^ b), (andreevCubeSplitCount c q x : ℝ) := by
    have := sum_le_sum fun q (_ : q ∈ (univ : Finset (Fin b → Fin m))) =>
      two_pow_mul_andreevCubeSplitBound_le c hd hcomp q
    rwa [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow] at this
  have hup : ∑ q : Fin b → Fin m, ∑ x : BitString (2 ^ b), (andreevCubeSplitCount c q x : ℝ) ≤
      (2 : ℝ) ^ 2 ^ b * (((m ^ b - (m - 1) ^ b : ℕ) : ℝ) * G) := by
    rw [sum_comm]
    have := sum_le_sum fun x (_ : x ∈ (univ : Finset (BitString (2 ^ b)))) =>
      (Nat.cast_le (α := ℝ)).mpr (sum_andreevCubeSplitCount_le c hcoh x)
    simp only [Nat.cast_sum, Nat.cast_mul] at this
    refine this.trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast; ring
  have h2 : (0 : ℝ) < 2 ^ 2 ^ b := by positivity
  nlinarith [hlow.trans hup]

/-- `m ^ b - (m - 1) ^ b ≤ b m ^ (b - 1)`. -/
private theorem pow_sub_pred_pow_le (m b : ℕ) :
    ((m ^ b - (m - 1) ^ b : ℕ) : ℝ) ≤ b * (m : ℝ) ^ (b - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · simp only [zero_pow hb.ne', Nat.zero_sub, Nat.sub_self, Nat.cast_zero]; positivity
  have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le m 1) b), Nat.cast_pow, Nat.cast_pow, hm1,
    ← geom_sum₂_mul, sub_sub_cancel, mul_one]
  calc ∑ i ∈ range b, (m : ℝ) ^ i * ((m : ℝ) - 1) ^ (b - 1 - i)
      ≤ ∑ _i ∈ range b, (m : ℝ) ^ (b - 1) := sum_le_sum fun i hi => by
        have hib := mem_range.mp hi
        have hm0 : (0 : ℝ) ≤ m - 1 := by cast_linarith [hm]
        calc (m : ℝ) ^ i * ((m : ℝ) - 1) ^ (b - 1 - i) ≤ (m : ℝ) ^ i * (m : ℝ) ^ (b - 1 - i) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 (by linarith) _) (by positivity)
          _ = (m : ℝ) ^ (b - 1) := by rw [← pow_add]; congr 1; omega
    _ = b * (m : ℝ) ^ (b - 1) := by rw [sum_const, card_range, nsmul_eq_mul]

/-- **Theorem 13, `m / b` form**: `m D₀ ≤ b G`, i.e. `G ≥ (m / b) D₀`. -/
theorem mul_andreevCubeSplitBound_le (c : Circuit signature (2 ^ b + b * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b m)))
    (hcoh : ∀ k ∈ outputBottomGates c 0,
      IsSignCoherent (andreevBlockVar b m) (inputWeight c.program k)) :
    (m : ℝ) * andreevCubeSplitBound b #(outputBottomGates c 0) ≤
      b * #(outputBottomGates c 0) := by
  set G := #(outputBottomGates c 0)
  have hmain := pow_mul_andreevCubeSplitBound_le c hd hcomp hcoh
  have hD := andreevCubeSplitBound_nonneg b G
  have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_mul]; positivity
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [pow_zero, Nat.sub_self, Nat.cast_zero, zero_mul, one_mul] at hmain
    nlinarith
  have hle := (mul_le_mul_of_nonneg_right (pow_sub_pred_pow_le m b) hG).trans' hmain
  have hpow : (m : ℝ) ^ b = m * (m : ℝ) ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb]
  rw [hpow] at hle
  nlinarith [pow_pos (Nat.cast_pos.mpr hm : (0 : ℝ) < m) (b - 1)]

/-- **Theorem 13, explicit form**: `G ≥ min (N ^ 2) (m (N - 3 b - 1) / (3 b ^ 2))`, `N = 2 ^ b`. -/
theorem min_le_card_outputBottomGates (c : Circuit signature (2 ^ b + b * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b m)))
    (hcoh : ∀ k ∈ outputBottomGates c 0,
      IsSignCoherent (andreevBlockVar b m) (inputWeight c.program k)) :
    min (((2 : ℝ) ^ b) ^ 2) ((m : ℝ) * ((2 : ℝ) ^ b - 3 * b - 1) / (3 * (b : ℝ) ^ 2)) ≤
      #(outputBottomGates c 0) := by
  set G := #(outputBottomGates c 0)
  have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  by_cases hbig : ((2 : ℝ) ^ b) ^ 2 ≤ G
  · exact (min_le_left _ _).trans hbig
  refine (min_le_right _ _).trans ?_
  push Not at hbig
  have hmain := mul_andreevCubeSplitBound_le c hd hcomp hcoh
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
  rcases le_or_gt ((2 : ℝ) ^ b - 3 * b - 1) 0 with hn | hn
  · exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hn)
      (by positivity)).trans hG
  -- `G < N ^ 2` gives `log₂ (G + 1) ≤ 2 b`.
  have hL0 : 0 ≤ Real.logb 2 ((G : ℝ) + 1) := Real.logb_nonneg one_lt_two (by linarith)
  have hL : Real.logb 2 ((G : ℝ) + 1) ≤ 2 * b := by
    have hlt : G < 2 ^ (2 * b) := by
      rw [Nat.mul_comm, pow_mul]
      exact_mod_cast hbig
    have hGN : (G : ℝ) + 1 ≤ 2 ^ (2 * b) := by exact_mod_cast hlt
    calc Real.logb 2 ((G : ℝ) + 1) ≤ Real.logb 2 ((2 : ℝ) ^ (2 * b)) :=
          Real.logb_le_logb_of_le one_lt_two (by linarith) hGN
      _ = 2 * b := by exact_mod_cast Real.logb_two_pow (2 * b)
  have hD : ((2 : ℝ) ^ b - 3 * b - 1) / (3 * b) ≤ andreevCubeSplitBound b G :=
    div_le_div₀ (le_max_left _ _)
      ((show (2 : ℝ) ^ b - 3 * b - 1 ≤ (2 : ℝ) ^ b - b - 1 - Real.logb 2 (G + 1) by
        linarith).trans (le_max_right _ _)) (by linarith) (by linarith)
  have hstep := (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg m)).trans hmain
  rw [div_le_iff₀ (by positivity)]
  rw [mul_div_assoc', div_le_iff₀ (by positivity)] at hstep; nlinarith

/-- **Theorem 13, balanced form**: if `b m = N = 2 ^ b`, then `G ≥ N (N - 3 b - 1) / (3 b ^ 3)`,
which is `Ω(n ^ 2 / log ^ 3 n)` for `n = 2 N`. -/
theorem le_card_outputBottomGates_of_balanced (c : Circuit signature (2 ^ b + b * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b m)))
    (hcoh : ∀ k ∈ outputBottomGates c 0,
      IsSignCoherent (andreevBlockVar b m) (inputWeight c.program k))
    (hbal : b * m = 2 ^ b) :
    (2 : ℝ) ^ b * ((2 : ℝ) ^ b - 3 * b - 1) / (3 * (b : ℝ) ^ 3) ≤ #(outputBottomGates c 0) := by
  have hmin := min_le_card_outputBottomGates c hd hcomp hcoh
  have hb : 0 < b := Nat.pos_of_ne_zero fun h => by simp [h] at hbal
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
  have hbalR : (m : ℝ) * b = (2 : ℝ) ^ b := by exact_mod_cast Nat.mul_comm m b ▸ hbal
  have heq : (m : ℝ) * ((2 : ℝ) ^ b - 3 * b - 1) / (3 * (b : ℝ) ^ 2) =
      (2 : ℝ) ^ b * ((2 : ℝ) ^ b - 3 * b - 1) / (3 * (b : ℝ) ^ 3) := by
    field_simp
    rw [hbalR]
  rw [heq] at hmin
  rcases le_or_gt ((2 : ℝ) ^ b - 3 * b - 1) 0 with hn | hn
  · exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)
      (by positivity)).trans (Nat.cast_nonneg _)
  refine le_trans (le_min ?_ le_rfl) hmin
  rw [div_le_iff₀ (by positivity)]
  have hb3 : (1 : ℝ) ≤ 3 * (b : ℝ) ^ 3 := by nlinarith [pow_le_pow_left₀ zero_le_one hb1 3]
  nlinarith [one_le_pow₀ (a := (2 : ℝ)) (n := b) one_le_two]

/-! ### Theorem 13 for `depthTwoInputs` circuits -/

/-- **Theorem 13 for `depthTwoInputs`**: if a depth-two circuit `depthTwoInputs bottom args u v θ`
with `G` bottom gates computes `andreev b m` and every bottom gate is sign-coherent on the address
blocks, then `m ^ b D₀ ≤ (m ^ b - (m - 1) ^ b) G` with `D₀ = andreevCubeSplitBound b G`. -/
theorem pow_mul_andreevCubeSplitBound_le_of_depthTwoInputs {G : ℕ} (bottom : Fin G → Op)
    (args : ∀ j, Fin (bottom j).arity → Fin (2 ^ b + b * m)) (u : Fin G → ℝ)
    (v : Fin (2 ^ b + b * m) → ℝ) (θ : ℝ)
    (hcomp : (depthTwoInputs bottom args u v θ).Computes interpretation (single (andreev b m)))
    (hcoh : ∀ j, IsSignCoherent (andreevBlockVar b m) (argWeight (bottom j) (args j))) :
    (m : ℝ) ^ b * andreevCubeSplitBound b G ≤ ((m ^ b - (m - 1) ^ b : ℕ) : ℝ) * G := by
  set c := depthTwoInputs bottom args u v θ
  obtain ⟨top, htop⟩ : ∃ top, c.outputs 0 = .gate top := ⟨_, rfl⟩
  have hB : #(outputBottomGates c 0) ≤ G :=
    Nat.lt_succ_iff.mp ((card_outputBottomGates_lt_size htop).trans_eq (size_depthTwoInputs ..))
  have hmain := pow_mul_andreevCubeSplitBound_le c (depth_depthTwoInputs_le ..) hcomp
    fun k hk => isSignCoherent_inputWeight_depthTwoInputs bottom args u v θ hcoh htop
      (by rwa [outputBottomGates_of_gate htop] at hk)
  calc (m : ℝ) ^ b * andreevCubeSplitBound b G
      ≤ (m : ℝ) ^ b * andreevCubeSplitBound b #(outputBottomGates c 0) :=
        mul_le_mul_of_nonneg_left (andreevCubeSplitBound_anti b hB) (by positivity)
    _ ≤ ((m ^ b - (m - 1) ^ b : ℕ) : ℝ) * #(outputBottomGates c 0) := hmain
    _ ≤ ((m ^ b - (m - 1) ^ b : ℕ) : ℝ) * G :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hB) (Nat.cast_nonneg _)

/-- **Theorem 13 for `depthTwoInputs`, balanced form**: if `b m = N = 2 ^ b`, a sign-coherent
`depthTwoInputs` circuit computing `andreev b m` has `G ≥ N (N - 3 b - 1) / (3 b ^ 3)` bottom
gates. -/
theorem le_of_balanced_of_depthTwoInputs {G : ℕ} (bottom : Fin G → Op)
    (args : ∀ j, Fin (bottom j).arity → Fin (2 ^ b + b * m)) (u : Fin G → ℝ)
    (v : Fin (2 ^ b + b * m) → ℝ) (θ : ℝ)
    (hcomp : (depthTwoInputs bottom args u v θ).Computes interpretation (single (andreev b m)))
    (hcoh : ∀ j, IsSignCoherent (andreevBlockVar b m) (argWeight (bottom j) (args j)))
    (hbal : b * m = 2 ^ b) :
    (2 : ℝ) ^ b * ((2 : ℝ) ^ b - 3 * b - 1) / (3 * (b : ℝ) ^ 3) ≤ G := by
  set c := depthTwoInputs bottom args u v θ
  obtain ⟨top, htop⟩ : ∃ top, c.outputs 0 = .gate top := ⟨_, rfl⟩
  have hB : #(outputBottomGates c 0) ≤ G :=
    Nat.lt_succ_iff.mp ((card_outputBottomGates_lt_size htop).trans_eq (size_depthTwoInputs ..))
  exact (le_card_outputBottomGates_of_balanced c (depth_depthTwoInputs_le ..) hcomp
    (fun k hk => isSignCoherent_inputWeight_depthTwoInputs bottom args u v θ hcoh htop
      (by rwa [outputBottomGates_of_gate htop] at hk)) hbal).trans (Nat.cast_le.mpr hB)

end Cslib.Circuits.Boolean.WeightedThreshold

end

/-! ## Two address blocks sign-coherent lower bound -/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open BitString Finset Cslib.Combinatorics

variable {m : ℕ}

/-! ### The XOR table -/

/-- The table `x_c = c₀ ⊕ c₁` on two address blocks. -/
def andreevXorTable : BitString (2 ^ 2) :=
  fun idx => (BitString.equivFin 2).symm idx 0 ^^ (BitString.equivFin 2).symm idx 1

/-- With the XOR table, Andreev's function at a cube point is the XOR of the block-count
parities. -/
theorem andreev_andreevCubePoint_xorTable {s : Fin 2 → ℕ} (hs : ∀ j, s j ≤ m) :
    andreev 2 m (andreevCubePoint 2 m andreevXorTable s) =
      (decide (s 0 % 2 = 1) ^^ decide (s 1 % 2 = 1)) := by
  rw [andreev_andreevCubePoint _ hs, andreevXorTable, Equiv.symm_apply_apply]

/-! ### Gates on the grid of block counts -/

/-- The value of the gate `k` of `c` at the cube point with table `x` and block counts `(i, j)`. -/
noncomputable def andreevGateGrid (c : Circuit signature (2 ^ 2 + 2 * m) 1) (k : Fin c.size)
    (x : BitString (2 ^ 2)) (i j : ℕ) : Bool :=
  ltfEval (inputWeight c.program k) (c.program.lines k).op.threshold
    (andreevCubePoint 2 m x ![i, j])

private theorem monotone_decide_le {f : ℕ → ℝ} (θ : ℝ) (hf : Monotone f) :
    Monotone fun i => decide (θ ≤ f i) := fun _ _ h => by
  simp only [Bool.le_iff_imp, decide_eq_true_eq]
  exact fun hi => hi.trans (hf h)

private theorem antitone_decide_le {f : ℕ → ℝ} (θ : ℝ) (hf : Antitone f) :
    Antitone fun i => decide (θ ≤ f i) := fun _ _ h => by
  simp only [Bool.le_iff_imp, decide_eq_true_eq]
  exact fun hi => hi.trans (hf h)

/-- **Orientation**: with the table fixed, a sign-coherent gate is monotone or antitone in each
block count, uniformly in the other one. -/
theorem andreevGateGrid_orientation {c : Circuit signature (2 ^ 2 + 2 * m) 1} {k : Fin c.size}
    (hk : IsSignCoherent (andreevBlockVar 2 m) (inputWeight c.program k)) (x : BitString (2 ^ 2)) :
    ((∀ j, Monotone fun i => andreevGateGrid c k x i j) ∨
        ∀ j, Antitone fun i => andreevGateGrid c k x i j) ∧
      ((∀ i, Monotone (andreevGateGrid c k x i)) ∨ ∀ i, Antitone (andreevGateGrid c k x i)) := by
  have hval (i j : ℕ) : andreevGateGrid c k x i j = decide ((c.program.lines k).op.threshold ≤
      (∑ idx, inputWeight c.program k (andreevTableIndex 2 m idx) * (x idx).toNat) +
        ((∑ t : Fin m, if (t : ℕ) < i then inputWeight c.program k (andreevBlockVar 2 m 0 t)
          else 0) +
          ∑ t : Fin m, if (t : ℕ) < j then inputWeight c.program k (andreevBlockVar 2 m 1 t)
            else 0)) := by
    rw [andreevGateGrid, ltfEval, sum_mul_andreevCubePoint, Fin.sum_univ_two]; rfl
  exact ⟨(monotone_or_antitone_blockForm hk 0).imp
      (fun h j => (funext fun i => hval i j) ▸ monotone_decide_le _ ((h.add_const _).const_add _))
      (fun h j => (funext fun i => hval i j) ▸ antitone_decide_le _ ((h.add_const _).const_add _)),
    (monotone_or_antitone_blockForm hk 1).imp
      (fun h i => (funext (hval i)) ▸ monotone_decide_le _ ((h.const_add _).const_add _))
      (fun h i => (funext (hval i)) ▸ antitone_decide_le _ ((h.const_add _).const_add _))⟩

/-! ### Every square needs a corner-cutting gate -/

/-- **Every square needs a corner-cutting gate**: for every circuit of depth at most two computing
`andreev 2 m` and every unit square `(i, j)` of block counts, some bottom gate read by the output
cuts a corner of the square when the table is `andreevXorTable`. No sign condition is needed. -/
theorem exists_cutsCorner_andreevGateGrid (c : Circuit signature (2 ^ 2 + 2 * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev 2 m))) {i j : ℕ}
    (hi : i < m) (hj : j < m) :
    ∃ k ∈ outputBottomGates c 0, CutsCorner (andreevGateGrid c k andreevXorTable) i j := by
  classical
  by_contra! hno
  let q : Fin 2 → Fin m := ![⟨i, hi⟩, ⟨j, hj⟩]
  obtain ⟨τ, hτ⟩ := isUpperLevelSet_eval_embedUpdate c hd 0 (andreevLiveVar_injective 2 m q)
    (andreevCubePoint 2 m andreevXorTable fun l => q l)
  set F := circuitLiveForm c 0 (andreevLiveVar 2 m q)
    (circuitSplitGates c 0 (univ.image (andreevLiveVar 2 m q))
      (andreevCubePoint 2 m andreevXorTable fun l => q l)) fun k u =>
      ltfEval (inputWeight c.program k) (c.program.lines k).op.threshold
        (embedUpdate (andreevLiveVar 2 m q) (andreevCubePoint 2 m andreevXorTable fun l => q l) u)
  have hpt (u : Fin 2 → Bool) :
      (fun l => (q l : ℕ) + (u l).toNat) = ![i + (u 0).toNat, j + (u 1).toNat] := by
    funext l; fin_cases l <;> rfl
  have hgate (k : Fin c.size) (u : Fin 2 → Bool) :
      ltfEval (inputWeight c.program k) (c.program.lines k).op.threshold
          (embedUpdate (andreevLiveVar 2 m q)
            (andreevCubePoint 2 m andreevXorTable fun l => q l) u) =
        andreevGateGrid c k andreevXorTable (i + (u 0).toNat) (j + (u 1).toNat) := by
    rw [← andreevCubePoint_add, hpt, andreevGateGrid]
  have heval (u : Fin 2 → Bool) : decide (τ ≤ F u) =
      (decide ((i + (u 0).toNat) % 2 = 1) ^^ decide ((j + (u 1).toNat) % 2 = 1)) := by
    rw [← hτ u]
    dsimp only
    rw [← andreevCubePoint_add, congrFun (hcomp _) 0]
    exact andreev_andreevCubePoint_xorTable fun l => by
      have := (q l).isLt
      have := Bool.toNat_le (u l)
      omega
  have hmix : F ![false, false] + F ![true, true] = F ![true, false] + F ![false, true] :=
    circuitLiveForm_mixed_eq c 0 _ _ _ fun k hk => by
      simpa only [CutsCorner, not_not, hgate, Matrix.cons_val_zero, Matrix.cons_val_one,
        Bool.toNat_false, Bool.toNat_true, add_zero] using
        hno k (circuitSplitGates_subset c 0 _ _ hk)
  have h00 := heval ![false, false]
  have h11 := heval ![true, true]
  have h10 := heval ![true, false]
  have h01 := heval ![false, true]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Bool.toNat_false, Bool.toNat_true,
    add_zero] at h00 h11 h10 h01
  rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2 <;>
    rcases Nat.mod_two_eq_zero_or_one j with hj2 | hj2 <;>
    simp [hi2, hj2, Nat.add_mod] at h00 h11 h10 h01 <;> linarith

/-! ### The lower bound -/

/-- **Two address blocks, lower bound** (draft remark "Two address blocks", part (a)): a circuit of
depth at most two computing `andreev 2 m` whose bottom gates read by the output are sign-coherent
has at least `m - 1` of them. -/
theorem sub_one_le_card_outputBottomGates_andreev_two (c : Circuit signature (2 ^ 2 + 2 * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev 2 m)))
    (hcoh : ∀ k ∈ outputBottomGates c 0,
      IsSignCoherent (andreevBlockVar 2 m) (inputWeight c.program k)) :
    m - 1 ≤ #(outputBottomGates c 0) := by
  have hcard : #(gridBorder m) ≤ #(outputBottomGates c 0) * 4 :=
    card_le_card_mul_of_forall_exists
      (fun k => (gridBorder m).filter fun p =>
        CutsCorner (andreevGateGrid c k andreevXorTable) p.1 p.2)
      (fun p hp => by
        obtain ⟨hp1, hp2, -⟩ := mem_gridBorder.mp hp
        obtain ⟨k, hk, hcut⟩ := exists_cutsCorner_andreevGateGrid c hd hcomp hp1 hp2
        exact ⟨k, hk, mem_filter.mpr ⟨hp, hcut⟩⟩)
      fun k hk => by
        have ⟨h₁, h₂⟩ := andreevGateGrid_orientation (hcoh k hk) andreevXorTable
        convert card_filter_cutsCorner_gridBorder_le h₁ h₂ m
  have := le_card_gridBorder m
  omega

/-- **Two address blocks, lower bound for `depthTwoInputs`**: if a sign-coherent circuit
`depthTwoInputs bottom args u v θ` with `G` bottom gates computes `andreev 2 m`, then
`m - 1 ≤ G`. -/
theorem sub_one_le_of_depthTwoInputs_andreev_two {G : ℕ} (bottom : Fin G → Op)
    (args : ∀ j, Fin (bottom j).arity → Fin (2 ^ 2 + 2 * m)) (u : Fin G → ℝ)
    (v : Fin (2 ^ 2 + 2 * m) → ℝ) (θ : ℝ)
    (hcomp : (depthTwoInputs bottom args u v θ).Computes interpretation (single (andreev 2 m)))
    (hcoh : ∀ j, IsSignCoherent (andreevBlockVar 2 m) (argWeight (bottom j) (args j))) :
    m - 1 ≤ G := by
  set c := depthTwoInputs bottom args u v θ
  obtain ⟨top, htop⟩ : ∃ top, c.outputs 0 = .gate top := ⟨_, rfl⟩
  have hB : #(outputBottomGates c 0) ≤ G := by
    have := card_outputBottomGates_lt_size htop
    have : c.size = G + 1 := size_depthTwoInputs ..
    omega
  exact (sub_one_le_card_outputBottomGates_andreev_two c (depth_depthTwoInputs_le ..) hcomp
    fun k hk => isSignCoherent_inputWeight_depthTwoInputs bottom args u v θ hcoh htop
      (by rwa [outputBottomGates_of_gate htop] at hk)).trans hB

end Cslib.Circuits.Boolean.WeightedThreshold

end
