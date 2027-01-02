/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeEnsemble
public import CslibFrontier.Init
public import CslibFrontier.Probability.BinaryKL
public import CslibFrontier.Probability.Coding.ErasureChannel
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Foundations.Data.Code.RandomLinear
import CslibFrontier.Probability.Coding.ErasureConverseExponent
public import CslibFrontier.Probability.Coding.ErasureMask
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Field.ZMod  -- shake: keep (Field instance for the binary example)
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The random linear-code bound for a fixed erasure mask

A linear code fails to determine a word from its surviving coordinates exactly
when it has a nonzero word supported on the erased coordinates. The average
number of codes with this defect is bounded by counting the corresponding
generator matrices, with each dimension-`k` code weighted equally. Below capacity, splitting at the
threshold where the fixed-mask bound meets the binomial upper-tail bound
gives a strict exponential bound on the mean decoding error.

## Main results

* `Cslib.Code.card_filter_linearCodes_erasureAmbiguity_mul_lt`: the strict bound
  on the fraction of dimension-`k` linear codes ambiguous on a fixed mask.
* `Cslib.Code.average_uniqueErasureDecode_failure_given_mask_lt`: the
  mean conditional decoding error for a fixed mask.
* `Cslib.Code.existsUnique_average_uniqueErasureDecode_failure_lt_of_multiplicity_le`: the strict
  error exponent for an ensemble in which no nonzero word lies in too many codes.
* `Cslib.Code.existsUnique_average_uniqueErasureDecode_failure_lt_two_mul_exp`:
  the strict error exponent for the linear-code ensemble below capacity.

## References

* [Ron M. Roth, *Introduction to Coding Theory*, Problem 4.33(2–3), pp. 135–136;
  Problem 12.13, p. 391][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Matrix

variable {F : Type*} [Field F] [Fintype F] {n k : ℕ}

section FixedMaskCount

variable [DecidableEq F]

/-- If the message is nonzero, its generated word on any fixed set of columns
is uniform when the generator is uniform. -/
private theorem card_filter_vecMul_restrict_eq_mul_card_pow (S : Finset (Fin n))
    {x : Fin k → F} (hx : x ≠ 0) :
    #{G : Matrix (Fin k) (Fin n) F | ∀ j ∈ S, (x ᵥ* G) j = 0} *
      Fintype.card F ^ S.card = Fintype.card F ^ (k * n) := by
  let f := LinearMap.funLeft F F (Subtype.val : S → Fin n)
  have hs : Function.Surjective f :=
    LinearMap.funLeft_surjective_of_injective F F Subtype.val Subtype.val_injective
  have h := card_filter_vecMul_comp_eq_mul_card hx f.toAddMonoidHom hs 0
  have he (G : Matrix (Fin k) (Fin n) F) :
      (∀ j ∈ S, (x ᵥ* G) j = 0) ↔ f (x ᵥ* G) = 0 := by
    exact ⟨fun hj => funext fun j => hj j j.property,
      fun hg j hj => congrFun hg ⟨j, hj⟩⟩
  rw [Fintype.card_fun, Fintype.card_coe] at h
  convert h using 3
  ext G
  simp only [mem_filter, mem_univ, true_and, LinearMap.toAddMonoidHom_coe]
  exact (he G).trans ⟨fun hG => mem_filter.mpr ⟨mem_univ _, hG⟩, fun hG => (mem_filter.mp hG).2⟩

open Classical in
/-- With the letters in `S` retained, strictly less than a fraction
`q^k / q^|S|` of the dimension-`k` linear codes admit a nonzero codeword
vanishing on every retained coordinate. This is the combinatorial form of
[Roth2006], Problem 4.33(2), p. 135, with denominators cleared. -/
theorem card_filter_linearCodes_erasureAmbiguity_mul_lt (hk : k ≤ n) (S : Finset (Fin n)) :
    #((linearCodes F n k).filter fun C =>
        ∃ x ∈ C, x ≠ 0 ∧ ∀ j ∈ S, x j = 0) * Fintype.card F ^ S.card <
      #(linearCodes F n k) * Fintype.card F ^ k := by
  classical
  let amb (C : Submodule F (Fin n → F)) : Prop := ∃ x ∈ C, x ≠ 0 ∧ ∀ j ∈ S, x j = 0
  let mat (G : Matrix (Fin k) (Fin n) F) : Prop := ∃ u ≠ 0, ∀ j ∈ S, (u ᵥ* G) j = 0
  let q := Fintype.card F
  let A := #((linearCodes F n k).filter amb)
  let B := #({G : Matrix (Fin k) (Fin n) F | mat G})
  let N := #(linearCodes F n k)
  have hA : A * q ^ (k * n) ≤ B * N := by
    have h := sum_linearCodes_mul_le_sum_mul (F := F) (n := n) (k := k)
      (g := fun C => if amb C then 1 else 0)
      (f := fun G => if mat G then 1 else 0) (s := 1)
      (fun G _ => by
        split_ifs with h₁ h₂ h₂
        · exact le_rfl
        · obtain ⟨x, ⟨u, rfl⟩, hx, hS⟩ := h₁
          exact False.elim (h₂ ⟨u, fun hu => hx (by simp [hu]), hS⟩)
        · exact zero_le_one
        · exact le_rfl)
      (fun _ _ => by split_ifs <;> norm_num)
      (fun G hG => by
        obtain ⟨u, hu, hzero⟩ := exists_ne_zero_vecMul_eq_zero hG
        rw [ite_eq_left ⟨u, hu, fun j _ => congrFun hzero j⟩])
    simp only [sum_boole] at h
    exact_mod_cast h
  have hB : B * q ^ S.card ≤ (q ^ k - 1) * q ^ (k * n) := by
    let U : Finset (Fin k → F) := univ.erase 0
    have hset : ({G | mat G} : Finset (Matrix (Fin k) (Fin n) F)) =
        U.biUnion (fun u => {G : Matrix (Fin k) (Fin n) F | ∀ j ∈ S, (u ᵥ* G) j = 0}) := by
      ext G
      simp only [mat, U, mem_filter, mem_univ, true_and, mem_biUnion, mem_erase, and_true]
    calc
      B * q ^ S.card ≤
          (∑ u ∈ U, #{G : Matrix (Fin k) (Fin n) F | ∀ j ∈ S, (u ᵥ* G) j = 0}) * q ^ S.card := by
        dsimp only [B]
        rw [hset]
        exact Nat.mul_le_mul_right _ card_biUnion_le
      _ = (q ^ k - 1) * q ^ (k * n) := by
        rw [sum_mul, sum_congr rfl fun u hu => card_filter_vecMul_restrict_eq_mul_card_pow S
          (ne_of_mem_erase hu), sum_const, smul_eq_mul]
        simp only [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun,
          Fintype.card_fin, q]
  have hN : 0 < N := card_pos.mpr (linearCodes_nonempty (F := F) hk)
  have hq : 0 < q := Fintype.card_pos
  change A * q ^ S.card < N * q ^ k
  refine Nat.lt_of_mul_lt_mul_right (a := q ^ (k * n)) ?_
  calc
    (A * q ^ S.card) * q ^ (k * n) = (A * q ^ (k * n)) * q ^ S.card := by ac_rfl
    _ ≤ (B * N) * q ^ S.card := Nat.mul_le_mul_right _ hA
    _ = N * (B * q ^ S.card) := by ac_rfl
    _ ≤ N * ((q ^ k - 1) * q ^ (k * n)) := Nat.mul_le_mul_left _ hB
    _ < (N * q ^ k) * q ^ (k * n) := by
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_right (by have := pow_pos hq k; omega) (pow_pos hq _)) hN

end FixedMaskCount

open Cslib.Probability
open scoped unitInterval

omit [Fintype F] in
/-- If precisely the positions in `J` are erased, the unique erasure decoder
fails exactly when some nonzero codeword vanishes on all surviving positions,
[Roth2006], Problem 12.13(1), p. 391. -/
theorem uniqueErasureDecode_erasureObservation_ne_some_iff
    (C : Submodule F (Fin n → F)) (c : C) (J : Finset (Fin n)) :
    uniqueErasureDecode (C : Set _) (erasureObservation J c.val) ≠ some c ↔
      ∃ x ∈ C, x ≠ 0 ∧ ∀ i ∈ univ \ J, x i = 0 := by
  have hc := erasureAgrees_erasureObservation J c.val
  refine (uniqueErasureDecode_ne_some_iff_eq_none_of_agrees
    (C : Set (Fin n → F)) ⟨c.val, c.property⟩ (erasureObservation J c.val) hc).trans ?_
  refine (uniqueErasureDecode_eq_none_iff_exists_supported C c _ hc).trans ?_
  constructor
  · rintro ⟨v, hv, hs⟩
    refine ⟨v.val, v.property, fun h => hv (Subtype.ext h), fun i hi => ?_⟩
    by_contra hn
    have hnone := hs i hn
    simp [erasureObservation_apply, (mem_sdiff.mp hi).2] at hnone
  · rintro ⟨v, hv, hn, hs⟩
    refine ⟨⟨v, hv⟩, fun h => hn (congrArg Subtype.val h), fun i hi => ?_⟩
    have hJ : i ∈ J := by
      by_contra hnot
      exact hi (hs i (mem_sdiff.mpr ⟨mem_univ i, hnot⟩))
    simp [erasureObservation_apply, hJ]

open Classical in
/-- For a fixed mask, every ambiguous code contributes the mass of that mask
to the sum of its joint decoding error probabilities over a family of codes. -/
private theorem sum_uniqueErasureDecode_error_on_mask {κ : Type*}
    (η : I) (J : Finset (Fin n)) (S : Finset κ) (C : κ → Submodule F (Fin n → F))
    (c : ∀ s, C s) :
    (∑ s ∈ S,
      ((PMF.pi (erasureChannel η ∘ (c s).val)).toOuterMeasure
        {y | (∀ i, y i = none ↔ i ∈ J) ∧
          uniqueErasureDecode (C s : Set _) y ≠ some (c s)}).toReal) =
      (#(S.filter fun s => ∃ x ∈ C s, x ≠ 0 ∧ ∀ i ∈ univ \ J, x i = 0) : ℝ) *
        ((1 - η.val) ^ J.card * η.val ^ (n - J.card)) := by
  calc
    _ = ∑ s ∈ S, if ∃ x ∈ C s, x ≠ 0 ∧ ∀ i ∈ univ \ J, x i = 0 then
        (1 - η.val) ^ J.card * η.val ^ (n - J.card) else 0 := by
      refine sum_congr rfl fun s _ => ?_
      rw [erasureChannel_toOuterMeasure_exact_mask_and η (c s).val J
        (fun y => uniqueErasureDecode (C s : Set _) y ≠ some (c s)),
        uniqueErasureDecode_erasureObservation_ne_some_iff (C s) (c s) J, Fintype.card_fin]
      split_ifs <;> rfl
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]

open Classical in
private theorem linearCodes_erasureAmbiguity_fraction_lt (hk : k ≤ n) (J : Finset (Fin n)) :
    (#((linearCodes F n k).filter fun C =>
          ∃ x ∈ C, x ≠ 0 ∧ ∀ i ∈ univ \ J, x i = 0) : ℝ) /
      (#(linearCodes F n k) : ℝ) <
        (Fintype.card F : ℝ) ^ k / (Fintype.card F : ℝ) ^ (n - J.card) := by
  have hN : (0 : ℝ) < #(linearCodes F n k) := by
    exact_mod_cast card_pos.mpr (linearCodes_nonempty (F := F) hk)
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast (Fintype.card_pos (α := F))
  apply (div_lt_div_iff₀ hN (pow_pos hq _)).mpr
  have hcount := card_filter_linearCodes_erasureAmbiguity_mul_lt (F := F) hk (univ \ J)
  rw [card_univ_sdiff, Fintype.card_fin] at hcount
  rw [mul_comm ((Fintype.card F : ℝ) ^ k)]
  exact_mod_cast hcount

open Classical in
/-- At a mask of positive probability, the conditional decoding error
probability averaged over the dimension-`k` codes is below
`q^k / q^(n−|J|)`. The chosen transmitted word may vary with the code.
There are no codes when `k > n`, and the average is then `0 / 0 = 0`.
This is [Roth2006], Problem 4.33(2), p. 135. -/
theorem average_uniqueErasureDecode_failure_given_mask_lt
    (k : ℕ) (η : I) (J : Finset (Fin n))
    (c : (C : Submodule F (Fin n → F)) → C)
    (hJ : 0 < (1 - η.val) ^ J.card * η.val ^ (n - J.card)) :
    (∑ C ∈ linearCodes F n k,
        ((PMF.pi (erasureChannel η ∘ (c C).val)).toOuterMeasure
          {y | (∀ i, y i = none ↔ i ∈ J) ∧ uniqueErasureDecode (C : Set _) y ≠ some (c C)}).toReal /
          ((1 - η.val) ^ J.card * η.val ^ (n - J.card))) /
      (#(linearCodes F n k) : ℝ) <
      (Fintype.card F : ℝ) ^ k / (Fintype.card F : ℝ) ^ (n - J.card) := by
  by_cases hk : k ≤ n
  swap
  · rw [linearCodes_eq_empty (F := F) (not_le.mp hk), sum_empty, zero_div]
    have : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  rw [← sum_div, sum_uniqueErasureDecode_error_on_mask η J _ (fun C => C) c,
    mul_div_cancel_right₀ _ hJ.ne']
  exact linearCodes_erasureAmbiguity_fraction_lt (F := F) hk J

open Classical in
/-- The mean decoding error is the sum of the mask masses weighted by
the fraction of codes that are ambiguous under each mask. -/
private theorem average_uniqueErasureDecode_error_eq_sum_masks {κ : Type*}
    (η : I) (S : Finset κ) (C : κ → Submodule F (Fin n → F)) (c : ∀ s, C s) :
    (∑ s ∈ S, ((PMF.pi (erasureChannel η ∘ (c s).val)).toOuterMeasure
      {y | uniqueErasureDecode (C s : Set _) y ≠ some (c s)}).toReal) / (#S : ℝ) =
      ∑ J : Finset (Fin n), ((1 - η.val) ^ J.card * η.val ^ (n - J.card)) *
        ((#(S.filter fun s => ∃ x ∈ C s, x ≠ 0 ∧ ∀ i ∈ univ \ J, x i = 0) : ℝ) / (#S : ℝ)) := by
  have hsplit (s : κ) :
      ((PMF.pi (erasureChannel η ∘ (c s).val)).toOuterMeasure
        {y | uniqueErasureDecode (C s : Set _) y ≠ some (c s)}).toReal =
        ∑ J : Finset (Fin n),
          ((PMF.pi (erasureChannel η ∘ (c s).val)).toOuterMeasure
            {y | (∀ i, y i = none ↔ i ∈ J) ∧ uniqueErasureDecode (C s : Set _) y ≠
              some (c s)}).toReal := by
    rw [erasureChannel_toOuterMeasure_sum_masks]
    refine sum_congr rfl fun J _ => ?_
    exact (@erasureChannel_toOuterMeasure_exact_mask_and (Fin n) F _
      (Classical.decEq _) _ η (c s).val J
      (fun y => uniqueErasureDecode (C s : Set _) y ≠ some (c s))).symm
  rw [sum_congr rfl fun s _ => hsplit s, sum_comm, sum_div]
  refine sum_congr rfl fun J _ => ?_
  rw [sum_uniqueErasureDecode_error_on_mask η J S C c]
  rw [mul_comm, mul_div_assoc]

open Classical in
/-- **Erasure coding with an ensemble of linear codes.** Suppose that for every set `J` of erased
positions the fraction of codes with a nonzero word supported on `J` is less than
`A * q ^ k / q ^ (n - |J|)`. Then the mean block error of the unique erasure decoder over the
ensemble is strictly below `1 + A` times the binomial relative-entropy tail at the threshold that
solves the rate equation for `k / n`. The word sent may be chosen independently in each code. -/
private theorem average_uniqueErasureDecode_failure_lt_of_fraction_lt {κ : Type*} {S : Finset κ}
    (hS : S.Nonempty) (C : κ → Submodule F (Fin n → F)) {A : ℝ}
    (hA : ∀ J : Finset (Fin n),
      (#(S.filter fun s => ∃ x ∈ C s, x ≠ 0 ∧ ∀ i ∈ univ \ J, x i = 0) : ℝ) / #S <
        A * ((Fintype.card F : ℝ) ^ k / (Fintype.card F : ℝ) ^ (n - J.card)))
    (hn : 0 < n) (η : I) (hη : η.val ∈ Set.Ioo (0 : ℝ) 1) (c : ∀ s, C s) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (1 - η.val) (1 - (k : ℝ) / n))
    (heq : θ + binaryKL θ (1 - η.val) / Real.log (Fintype.card F : ℝ) =
      1 - (k : ℝ) / n) :
    (∑ s ∈ S, ((PMF.pi (erasureChannel η ∘ (c s).val)).toOuterMeasure
          {y | uniqueErasureDecode (C s : Set _) y ≠ some (c s)}).toReal) / (#S : ℝ) <
      (1 + A) * Real.exp (-(n * binaryKL θ (1 - η.val))) := by
  let q : ℝ := Fintype.card F
  let p : ℝ := 1 - η.val
  let E := Real.exp (-(n * binaryKL θ p))
  let w (J : Finset (Fin n)) : ℝ := p ^ J.card * η.val ^ (n - J.card)
  let bad (J : Finset (Fin n)) (s : κ) : Prop :=
    ∃ x ∈ C s, x ≠ 0 ∧ ∀ i ∈ univ \ J, x i = 0
  let a (J : Finset (Fin n)) : ℝ := (#(S.filter (bad J)) : ℝ) / (#S : ℝ)
  have hN : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp : 0 < p := sub_pos.mpr hη.2
  have hθ0 : 0 < θ := hp.trans hθ.1
  have hθ1 : θ ≤ 1 := hθ.2.le.trans (sub_le_self _ (by positivity))
  have hA0 : 0 < A := by
    have h := (show (0 : ℝ) ≤ _ by positivity).trans_lt (hA ∅)
    exact pos_of_mul_pos_left h (by positivity)
  have hw (J) : 0 < w J := mul_pos (pow_pos hp _) (pow_pos hη.1 _)
  have hmass (P : ℕ → Prop) :
      (∑ J : Finset (Fin n), if P J.card then w J else 0) =
      ∑ j ∈ range (n + 1) with P j, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
    simpa only [erasureChannel_toOuterMeasure_sum_masks, erasedCoordinates_erasureObservation,
      Fintype.card_fin, w, p, sub_sub_cancel] using
      erasureChannel_toOuterMeasure_erasureCount η (0 : Fin n → F) P
  have hone : ∑ J : Finset (Fin n), w J = 1 := by
    have h := hmass (fun _ => True)
    simp only [sum_filter, ite_true] at h
    exact h.trans (Cslib.sum_choose_mul_pow_eq_one n p)
  have htail : (∑ J : Finset (Fin n), if θ * n ≤ J.card then w J else 0) ≤ E :=
    (hmass (fun j => θ * n ≤ (j : ℝ))).trans_le
      (sum_filter_le_choose_mul_pow_le_exp_binaryKL' hp hθ.1.le hθ1)
  have hlow (J : Finset (Fin n)) (hJ : (J.card : ℝ) ≤ θ * n) : a J < A * E := by
    have hcard : J.card ≤ n := by simpa using card_le_univ J
    refine (hA J).trans_le (mul_le_mul_of_nonneg_left ?_ hA0.le)
    change q ^ k / q ^ (n - J.card) ≤ Real.exp (-(n * binaryKL θ p))
    have hlog := Real.log_pos hq
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have hbal : Real.log q * ((k : ℝ) - (n - θ * n)) = -(n * binaryKL θ p) := by
      have h := congrArg (fun t : ℝ => t * Real.log q) heq
      change (θ + binaryKL θ p / Real.log q) * Real.log q =
        (1 - (k : ℝ) / n) * Real.log q at h
      rw [add_mul, div_mul_cancel₀ _ hlog.ne'] at h
      linear_combination (n : ℝ) * h - Real.log q * div_mul_cancel₀ (k : ℝ) hn0
    rw [← Real.rpow_natCast q k, ← Real.rpow_natCast q (n - J.card),
      ← Real.rpow_sub hq0, Real.rpow_def_of_pos hq0, Nat.cast_sub hcard, ← hbal]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hlog.le)
  have hterm (J : Finset (Fin n)) :
      w J * a J ≤ (if θ * n ≤ J.card then w J else 0) + w J * (A * E) := by
    by_cases hj : θ * n ≤ J.card
    · have ha : a J ≤ 1 := (div_le_one hN).mpr
        (by exact_mod_cast card_le_card (filter_subset (bad J) S))
      rw [ite_eq_left hj]
      exact (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha (hw J).le :
        w J * a J ≤ w J).trans (le_add_of_nonneg_right
        (mul_nonneg (hw J).le (mul_pos hA0 (Real.exp_pos _)).le))
    · rw [ite_eq_right hj, zero_add]
      exact mul_le_mul_of_nonneg_left (hlow J (le_of_lt (not_le.mp hj))).le (hw J).le
  have hempty : w ∅ * a ∅ < (if θ * n ≤ (∅ : Finset (Fin n)).card then w ∅ else 0) +
      w ∅ * (A * E) := by
    have hj : (↑(∅ : Finset (Fin n)).card : ℝ) < θ * n := by
      simpa only [card_empty, Nat.cast_zero] using mul_pos hθ0 (Nat.cast_pos.mpr hn)
    rw [ite_eq_right (not_le_of_gt hj), zero_add]
    exact mul_lt_mul_of_pos_left (hlow ∅ hj.le) (hw ∅)
  rw [average_uniqueErasureDecode_error_eq_sum_masks η S C c]
  change (∑ J : Finset (Fin n), w J * a J) < (1 + A) * E
  calc
    (∑ J : Finset (Fin n), w J * a J) <
        ∑ J : Finset (Fin n), ((if θ * n ≤ J.card then w J else 0) + w J * (A * E)) :=
      sum_lt_sum (fun J _ => hterm J) ⟨∅, mem_univ _, hempty⟩
    _ = (∑ J : Finset (Fin n), if θ * n ≤ J.card then w J else 0) + A * E := by
      rw [sum_add_distrib, ← sum_mul, hone, one_mul]
    _ ≤ (1 + A) * E := by linarith

section Multiplicity

variable {κ : Type*} {S : Finset κ} {C : κ → Submodule F (Fin n → F)} {L : ℕ}

open Classical in
/-- If a nonzero word lies in at most `L` codes of an ensemble, then at most
`L * (q ^ |J| - 1) / (q - 1)` of the codes have a nonzero word supported on `J`: each of them has at
least `q - 1` such words. This is the count behind [Roth2006], Problem 12.13(2), p. 391. -/
private theorem card_filter_erasureAmbiguity_mul_le
    (hL : ∀ w : Fin n → F, w ≠ 0 → #{s ∈ S | w ∈ C s} ≤ L) (J : Finset (Fin n)) :
    #(S.filter fun s => ∃ x ∈ C s, x ≠ 0 ∧ ∀ i ∈ univ \ J, x i = 0) * (Fintype.card F - 1) ≤
      L * (Fintype.card F ^ J.card - 1) := by
  let W : Finset (Fin n → F) := {w | ∀ i ∈ univ \ J, w i = 0}
  have h0 : 0 ∈ W := by simp [W]
  have hW : #(W.erase 0) = Fintype.card F ^ J.card - 1 := by
    rw [card_erase_of_mem h0]
    congr 1
    have h : W = Fintype.piFinset fun i => if i ∈ J then univ else {0} := by
      ext w
      simp only [W, mem_filter, mem_univ, true_and, mem_sdiff, Fintype.mem_piFinset]
      refine forall_congr' fun i => ?_
      by_cases hi : i ∈ J <;> simp [hi]
    rw [h, Fintype.card_piFinset]
    simp [apply_ite card]
  rw [mul_comm L, ← hW]
  refine card_mul_le_card_mul (fun s w => w ∈ C s) (fun s hs => ?_) fun w hw => ?_
  · obtain ⟨-, x, hx, hx0, hxJ⟩ := mem_filter.mp hs
    rw [← Fintype.card_units, ← card_univ]
    refine card_le_card_of_injOn (fun a : Fˣ => (a : F) • x) (fun a _ => ?_) fun a _ b _ hab => ?_
    · refine mem_coe.mpr ((mem_bipartiteAbove _).mpr ⟨mem_erase.mpr
        ⟨smul_ne_zero a.ne_zero hx0, mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩⟩,
          (C s).smul_mem _ hx⟩)
      change (a : F) * x i = 0
      rw [hxJ i hi, mul_zero]
    · exact Units.ext (smul_left_injective F hx0 hab)
  · refine (card_le_card fun s hs => ?_).trans (hL w (ne_of_mem_erase hw))
    obtain ⟨hs, hws⟩ := (mem_bipartiteBelow _).mp hs
    exact mem_filter.mpr ⟨(mem_filter.mp hs).1, hws⟩

open Classical in
/-- [Roth2006], Problem 12.13(2), p. 391, for any ensemble in which a nonzero word lies in at most
`L` codes: given that exactly the positions in `J` are erased, the decoding error probabilities of
the codes add up to at most `L * (q ^ |J| - 1) / (q - 1)`. -/
theorem sum_uniqueErasureDecode_failure_given_mask_le
    (hL : ∀ w : Fin n → F, w ≠ 0 → #{s ∈ S | w ∈ C s} ≤ L)
    (η : I) (J : Finset (Fin n)) (c : ∀ s, C s)
    (hJ : 0 < (1 - η.val) ^ J.card * η.val ^ (n - J.card)) :
    ∑ s ∈ S, ((PMF.pi (erasureChannel η ∘ (c s).val)).toOuterMeasure
        {y | (∀ i, y i = none ↔ i ∈ J) ∧
          uniqueErasureDecode (C s : Set _) y ≠ some (c s)}).toReal /
        ((1 - η.val) ^ J.card * η.val ^ (n - J.card)) ≤
      L * (((Fintype.card F : ℝ) ^ J.card - 1) / (Fintype.card F - 1)) := by
  have hq : (0 : ℝ) < Fintype.card F - 1 :=
    sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card (α := F))
  rw [← sum_div, sum_uniqueErasureDecode_error_on_mask η J S C c, mul_div_cancel_right₀ _ hJ.ne',
    mul_div_assoc', le_div_iff₀ hq]
  have h := card_filter_erasureAmbiguity_mul_le hL J
  have h' := Nat.cast_le (α := ℝ).mpr h
  rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub Fintype.card_pos,
    Nat.cast_sub (Nat.one_le_pow _ _ Fintype.card_pos), Nat.cast_one, Nat.cast_pow] at h'

/-- **The coding theorem for the q-ary erasure channel, averaged over an ensemble of linear
codes.** Suppose that a nonzero word lies in at most `L` codes of the ensemble and that
`L * q ^ n ≤ A * q ^ k * |S|`. If `k / n` is below the retention probability, the block error of the
unique erasure decoder, averaged over the ensemble, is below `1 + A` times the exponential bound at
the threshold `θ` that solves the rate equation. This is the general form of [Roth2006],
Problem 12.13(3), p. 391: for the ensembles there `A` grows at most linearly with the length. -/
theorem existsUnique_average_uniqueErasureDecode_failure_lt_of_multiplicity_le
    (hS : S.Nonempty) (hL : ∀ w : Fin n → F, w ≠ 0 →
      #(open Classical in {s ∈ S | w ∈ C s}) ≤ L) {A : ℝ} (hA : 0 < A)
    (hLA : (L : ℝ) * (Fintype.card F : ℝ) ^ n ≤ A * (Fintype.card F : ℝ) ^ k * #S)
    (hn : 0 < n) (η : I) (hη : η.val ∈ Set.Ioo (0 : ℝ) 1) (hR : (k : ℝ) / n < η.val)
    (c : ∀ s, C s) :
    ∃! θ, (θ ∈ Set.Ioo (1 - η.val) (1 - (k : ℝ) / n) ∧
      θ + binaryKL θ (1 - η.val) / Real.log (Fintype.card F : ℝ) = 1 - (k : ℝ) / n) ∧
      (∑ s ∈ S, ((PMF.pi (erasureChannel η ∘ (c s).val)).toOuterMeasure
          {y | uniqueErasureDecode (C s : Set _) y ≠ some (c s)}).toReal) / (#S : ℝ) <
        (1 + A) * Real.exp (-(n * binaryKL θ (1 - η.val))) := by
  classical
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast (Fintype.one_lt_card (α := F))
  have hq0 := zero_lt_one.trans hq
  have hp : 1 - η.val ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hη.2, sub_lt_self _ hη.1⟩
  have hrate : (k : ℝ) / n ∈ Set.Ico (0 : ℝ) (1 - (1 - η.val)) :=
    ⟨by positivity, by simpa only [sub_sub_cancel] using hR⟩
  have hN : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  obtain ⟨θ, hθ, hu⟩ := existsUnique_erasureAchievability_threshold hq hp hrate
  refine ⟨θ, ⟨hθ, ?_⟩, fun t ht => hu t ht.1⟩
  refine average_uniqueErasureDecode_failure_lt_of_fraction_lt hS C (fun J => ?_) hn η hη c
    hθ.1 hθ.2
  have hJ : J.card ≤ n := by simpa using card_le_univ J
  have hcount := (Nat.le_mul_of_pos_right _
    (Nat.sub_pos_of_lt (Fintype.one_lt_card (α := F)))).trans
    (card_filter_erasureAmbiguity_mul_le hL J)
  have hcount' := Nat.cast_le (α := ℝ).mpr hcount
  rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ Fintype.card_pos), Nat.cast_one,
    Nat.cast_pow] at hcount'
  have hpow : (Fintype.card F : ℝ) ^ n =
      (Fintype.card F : ℝ) ^ (n - J.card) * (Fintype.card F : ℝ) ^ J.card := by
    rw [← pow_add, Nat.sub_add_cancel hJ]
  have hQJ : (0 : ℝ) < (Fintype.card F : ℝ) ^ J.card := pow_pos hq0 _
  rw [mul_div_assoc', div_lt_div_iff₀ hN (pow_pos hq0 _)]
  refine lt_of_mul_lt_mul_right ?_ hQJ.le
  rw [mul_assoc, ← hpow]
  have h1 := mul_le_mul_of_nonneg_right hcount' (pow_pos hq0 n).le
  have h2 := mul_le_mul_of_nonneg_right hLA (sub_nonneg.mpr (one_le_pow₀ hq.le (n := J.card)))
  have h3 : 0 < A * (Fintype.card F : ℝ) ^ k * #S := by positivity
  linarith

end Multiplicity

/-- For a rate below the retention probability, there is a unique threshold
between the erasure probability and one minus the rate that solves the
exponent equation. The average block error over all dimension-`k` codes is
strictly below twice the binomial relative-entropy tail at this threshold.
At length zero the rate `k / n` is read as `0`.
This is [Roth2006], Problem 4.33(3), p. 136. -/
theorem existsUnique_average_uniqueErasureDecode_failure_lt_two_mul_exp
    (η : I) (hη : η.val ∈ Set.Ioo (0 : ℝ) 1) (hR : (k : ℝ) / n < η.val)
    (c : (C : Submodule F (Fin n → F)) → C) :
    ∃! θ, (θ ∈ Set.Ioo (1 - η.val) (1 - (k : ℝ) / n) ∧
      θ + binaryKL θ (1 - η.val) / Real.log (Fintype.card F : ℝ) = 1 - (k : ℝ) / n) ∧
      (∑ C ∈ linearCodes F n k,
        ((PMF.pi (erasureChannel η ∘ (c C).val)).toOuterMeasure
          {y | uniqueErasureDecode (C : Set _) y ≠ some (c C)}).toReal) /
        (#(linearCodes F n k) : ℝ) < 2 * Real.exp (-(n * binaryKL θ (1 - η.val))) := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast (Fintype.one_lt_card (α := F))
  have hp : 1 - η.val ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hη.2, sub_lt_self _ hη.1⟩
  have hrate : (k : ℝ) / n ∈ Set.Ico (0 : ℝ) (1 - (1 - η.val)) :=
    ⟨by positivity, by simpa only [sub_sub_cancel] using hR⟩
  obtain ⟨θ, hθ, hu⟩ := existsUnique_erasureAchievability_threshold hq hp hrate
  refine ⟨θ, ⟨hθ, ?_⟩, fun t ht => hu t ht.1⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · refine (div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)).trans_lt (by simp)
    exact (sum_le_card_nsmul _ _ (1 : ℝ) fun C _ =>
      Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _).trans_eq
        (by rw [nsmul_eq_mul, mul_one])
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : k ≤ n := by exact_mod_cast (div_le_one hn0).mp (hR.trans hη.2).le
  have h := average_uniqueErasureDecode_failure_lt_of_fraction_lt (A := 1)
    (linearCodes_nonempty (F := F) hk) (fun C => C)
    (fun J => by simpa only [one_mul] using linearCodes_erasureAmbiguity_fraction_lt hk J)
    hn η hη c hθ.1 hθ.2
  rwa [one_add_one_eq_two] at h

-- Over the binary field, a three-symbol code of dimension one gives
-- a nontrivial fraction bound when exactly the first symbol is erased.
example :
    let η : I := ⟨1 / 2, by constructor <;> norm_num⟩
    let J : Finset (Fin 3) := {0}
    (∑ C ∈ linearCodes (ZMod 2) 3 1,
      ((PMF.pi (erasureChannel η ∘ (0 : Fin 3 → ZMod 2))).toOuterMeasure
        {y | (∀ i, y i = none ↔ i ∈ J) ∧ uniqueErasureDecode (C : Set _) y ≠ some 0}).toReal /
        ((1 - η.val) ^ J.card * η.val ^ (3 - J.card))) /
      (#(linearCodes (ZMod 2) 3 1) : ℝ) < 1 / 2 := by
  dsimp only
  let η : I := ⟨1 / 2, by constructor <;> norm_num⟩
  let J : Finset (Fin 3) := {0}
  have hη : 0 < (1 - η.val) ^ J.card * η.val ^ (3 - J.card) := by
    norm_num [J, η]
  have h := average_uniqueErasureDecode_failure_given_mask_lt
    (F := ZMod 2) 1 η J (fun _ => 0) hη
  convert h using 1
  norm_num [J, ZMod.card]

end Cslib.Code
