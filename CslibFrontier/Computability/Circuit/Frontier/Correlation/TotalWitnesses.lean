/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.BoundedWitnesses
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quadratic correlation from total witness counts

A nondeterministic circuit can have high ambiguity on a few inputs. Charge each accepting
witness beyond the first on the same visible input once. The charge bounds the error from
adding signed rectangle counts over feasible cut states, even though these rectangles overlap.

## Main results

* `eventually_abs_correlation_hardForm_le_of_totalWitnesses` bounds absolute correlation
  with the nonconstructively chosen family `hardForm` by `2 δ + 2^(-n/1000000)` for large
  visible length `n`, fan-in at most two, at most `2.8 n` inner gates and at most `δ` excess
  witnesses on average.

* `abs_correlation_quadForm_le_of_cover_mass` bounds correlation from the total size of
  an arbitrary rectangle cover, counting overlaps.
* `Network.abs_correlation_le_of_totalMultiplicity` uses the sum of feasible state counts.
* `abs_correlation_quadForm_le_of_totalWitnesses` replaces that sum by a bound independent of
  the cut. With mean witness count `μ`, acceptance probability `p`, cut width `w` and polar
  cut rank `ρ`, the bound after division by the visible cube size is
  `2 (μ - p) + 2 √(μ 2^(w-ρ)) + 2^(-ρ/2)`. Both averages are uniform on visible inputs.

For an unambiguous circuit the first term vanishes. No bound on the maximum witness count
is required. The estimate can exceed one for large average excess.
-/

public section

namespace Cslib.Circuits.Frontier
open Set

variable {ι κ : Type*} [Finite ι]

private theorem abs_signedCount_biUnion_add_ncard_le (S : Set (ι → Bool)) (J : Finset κ)
    (R : κ → Set (ι → Bool)) :
    |signedCount S (⋃ i ∈ J, R i)| + (⋃ i ∈ J, R i).ncard ≤
      ∑ i ∈ J, (|signedCount S (R i)| + (R i).ncard) := by
  let f := fun A : Set (ι → Bool) => |signedCount S A| + A.ncard
  have he (A : Set (ι → Bool)) :
      f A = 2 * max ((A ∩ S).ncard : ℝ) (A \ S).ncard := by
    have ht : ((A ∩ S).ncard : ℝ) + (A \ S).ncard = A.ncard := by
      exact_mod_cast ncard_inter_add_ncard_sdiff_eq_ncard A S
    dsimp only [f, signedCount]
    rw [← ht]
    rcases le_total ((A ∩ S).ncard : ℝ) (A \ S).ncard with ha | ha
    · rw [max_eq_right ha, abs_of_nonpos (sub_nonpos.mpr ha)]
      ring
    · rw [max_eq_left ha, abs_of_nonneg (sub_nonneg.mpr ha)]
      ring
  refine Finset.apply_union_le_sum (f := f) (by simp [f, signedCount]) ?_ J
  intro A B
  rw [he, he, he, ← mul_add, union_inter_distrib_right, union_sdiff_distrib]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by norm_num)
  · refine le_trans ?_ (add_le_add (le_max_left _ _) (le_max_left _ _))
    exact_mod_cast ncard_union_le (A ∩ S) (B ∩ S)
  · refine le_trans ?_ (add_le_add (le_max_right _ _) (le_max_right _ _))
    exact_mod_cast ncard_union_le (A \ S) (B \ S)

end Cslib.Circuits.Frontier

namespace Cslib.Circuits.Frontier
open Set Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The excess of total cover size over union size pays for all overcounting.
The cover can have empty or repeated rectangles. -/
theorem abs_correlation_quadForm_le_of_cover_mass (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    (T : Set (ι → Bool)) (R : κ → Set (ι → Bool))
    (hT : T = ⋃ s, R s)
    (hr : ∀ s, ∃ (A : Set (X → Bool)) (B : Set (↥Xᶜ → Bool)), R s = rectangle X A B)
    (M : ℝ) (hM : ∑ s, ((R s).ncard : ℝ) ≤ M) :
    let N : ℝ := 2 ^ Fintype.card ι
    let K : ℝ := 2 ^ (Q + Qᵀ).cutRank X
    |correlation {x | BitString.quadForm Q x} T| * N ≤
      2 * (M - T.ncard + √(Fintype.card κ * M * N / K)) + √(N * N / K) := by
  classical
  intro N K
  let S := {x | BitString.quadForm Q x}
  have hn : (Fintype.card (ι → Bool) : ℝ) = N := by simp [N, Fintype.card_bool]
  have hK : 0 < K := by unfold K; positivity
  have ha : ∑ s, |signedCount S (R s)| ≤ √(Fintype.card κ * M * N / K) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hK]
    refine (mul_le_mul_of_nonneg_right
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s => |signedCount S (R s)|))
      hK.le).trans ?_
    rw [Finset.card_univ, mul_assoc, mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hM (by unfold N; positivity))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    obtain ⟨A, B, h⟩ := hr s
    rw [sq_abs, h]
    exact sq_signedCount_quadForm_rectangle_mul_le Q X A B
  have hb : |signedCount S univ| ≤ √(N * N / K) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, le_div_iff₀ hK]
    have he : rectangle X (univ : Set (X → Bool)) univ = univ := by
      ext; simp [rectangle]
    have H := sq_signedCount_quadForm_rectangle_mul_le Q X univ univ
    rw [he, ncard_univ, Nat.card_eq_fintype_card, hn] at H
    exact H
  have hu := abs_signedCount_biUnion_add_ncard_le S Finset.univ R
  simp only [Finset.mem_univ, iUnion_true, ← hT, Finset.sum_add_distrib] at hu
  have hc : correlation S T * N = 2 * signedCount S T - signedCount S univ := by
    have hd := signedCount_eq_add_sdiff S (subset_univ T)
    rw [← compl_eq_univ_sdiff] at hd
    rw [hd, two_mul, add_sub_add_left_eq_sub, ← hn, correlation_mul_card_eq_sum,
      signedCount_eq_sum, signedCount_eq_sum, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x ∈ T <;> by_cases k : x ∈ S <;> simp [h, k]
  have hnpos : 0 < N := by unfold N; positivity
  have htri := abs_sub (2 * signedCount S T) (signedCount S univ)
  rw [← hc, abs_mul, abs_of_pos hnpos, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at htri
  change |correlation S T| * N ≤ _
  linarith only [htri, hu, hM, ha, hb]

end Cslib.Circuits.Frontier

namespace Cslib.Circuits.Frontier

open Set Matrix
variable {ι V E : Type*} [Fintype ι] [DecidableEq ι] [Finite E]

private theorem cast_ncard_as_sum {α : Type*} [Fintype α] (s : Set α)
    [DecidablePred (· ∈ s)] :
    (s.ncard : ℝ) = ∑ i, if i ∈ s then 1 else 0 := by
  rw [Finset.sum_boole, ncard_eq_toFinset_card]
  congr 2
  ext
  simp

/-- Charge the number of feasible crossing assignments summed over the entire input cube. -/
theorem Network.abs_correlation_le_of_totalMultiplicity (N : Network Bool ι V E) (L : Set V)
    (Q : Matrix ι ι (ZMod 2)) (M : ℝ)
    (hM : ∑ x, ((N.feasibleCutStates L x).ncard : ℝ) ≤ M) :
    let D : ℝ := 2 ^ Fintype.card ι
    let K : ℝ := 2 ^ (Q + Qᵀ).cutRank (N.readIn L)
    let W : ℝ := 2 ^ (N.edgeCut L).ncard
    |correlation {x | BitString.quadForm Q x} N.accepted| * D ≤
      2 * (M - N.accepted.ncard + √(W * M * D / K)) + √(D * D / K) := by
  classical
  let := Fintype.ofFinite ↥(N.edgeCut L)
  let R := fun s => {x | s ∈ N.feasibleCutStates L x}
  have hT : N.accepted = ⋃ s, R s := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨α, hα⟩
      exact ⟨_, α, hα, rfl⟩
    · rintro ⟨_, α, hα, _⟩
      exact ⟨α, hα⟩
  have hr (s) : ∃ (A : Set (N.readIn L → Bool)) (B : Set (↥(N.readIn L)ᶜ → Bool)),
      R s = rectangle (N.readIn L) A B := by
    refine ⟨(N.readIn L).domRestrict '' R s, (N.readIn L)ᶜ.domRestrict '' R s, ?_⟩
    ext z
    simp only [R, rectangle, mem_ofPred_eq, mem_image, and_comm (a := s ∈ N.feasibleCutStates L _)]
    exact N.mem_feasibleCutStates_iff L s z
  have htot : ∑ s, ((R s).ncard : ℝ) ≤ M := by
    simp_rw [cast_ncard_as_sum] at hM ⊢
    rw [Finset.sum_comm]
    exact hM
  have H := abs_correlation_quadForm_le_of_cover_mass Q (N.readIn L) N.accepted R hT hr M htot
  have hw : Fintype.card (N.edgeCut L → Bool) = 2 ^ (N.edgeCut L).ncard := by
    rw [Fintype.card_fun, Fintype.card_bool, Set.fintypeCard_eq_ncard]
  simpa only [hw, Nat.cast_pow, Nat.cast_ofNat] using H

/-- The total number of accepting input-witness pairs bounds the multiplicity mass at
every cut. Subtracting the number of accepted inputs counts precisely the excess witnesses. -/
theorem abs_correlation_quadForm_le_of_totalWitnesses {σ : Signature} {n k : ℕ}
    (c : Circuit σ (n + k) 1) (I : Interpretation σ Bool) (Acc : Set Bool)
    (L : Set (Compiler.Vertex c)) (Q : Matrix (Fin n) (Fin n) (ZMod 2)) :
    let N := Compiler.hiddenNetwork c I fun _ => Acc
    let M := ∑ x, ({y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard : ℝ)
    let D : ℝ := 2 ^ n
    let K : ℝ := 2 ^ (Q + Qᵀ).cutRank (N.readIn L)
    let W : ℝ := 2 ^ (N.edgeCut L).ncard
    |correlation {x | BitString.quadForm Q x} N.accepted| * D ≤
      2 * (M - N.accepted.ncard + √(W * M * D / K)) + √(D * D / K) := by
  intro N M
  have hM : ∑ x, ((N.feasibleCutStates L x).ncard : ℝ) ≤ M := by
    exact Finset.sum_le_sum fun x _ => Nat.cast_le.mpr
      (ncard_feasibleCutStates_le_witnesses c I Acc L x)
  have H := N.abs_correlation_le_of_totalMultiplicity L Q M hM
  simp only [Fintype.card_fin] at H
  exact H


open Filter

universe v

private theorem correlation_le_of_rank_gap {z A M D W K r δ : ℝ}
    (hz : z ≤ 1) (hA : A ≤ D) (hD : 0 < D) (hW : 1 ≤ W) (hK : 0 < K)
    (hr : 0 ≤ r) (hgap : 16 * W ≤ r ^ 2 * K) (hM : M ≤ A + δ * D)
    (h : z * D ≤ 2 * (M - A + √(W * M * D / K)) + √(D * D / K)) :
    z ≤ 2 * δ + r := by
  by_cases hδ : 1 ≤ 2 * δ
  · linarith only [hz, hδ, hr]
  have hmass : M ≤ 2 * D := by
    linarith only [hA, hM, hD, mul_le_mul_of_nonneg_right (le_of_not_ge hδ) hD.le]
  have h₁ : √(W * M * D / K) ≤ 3 * r * D / 8 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (div_le_iff₀ hK).mpr ?_⟩
    have hw := mul_le_mul_of_nonneg_right hmass (show 0 ≤ W * D by positivity)
    linarith only [hw, mul_le_mul_of_nonneg_right hgap (sq_nonneg D),
      show 0 ≤ W * D ^ 2 by positivity]
  have h₂ : √(D * D / K) ≤ r * D / 4 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (div_le_iff₀ hK).mpr ?_⟩
    linarith only [mul_le_mul_of_nonneg_right hgap (sq_nonneg D),
      mul_le_mul_of_nonneg_right hW (sq_nonneg D)]
  apply le_of_mul_le_mul_right _ hD
  linarith only [h, h₁, h₂, hM]

/-- **Average excess witnesses at 2.8 n gates.** Count accepting input-witness pairs
beyond one per accepted input, and divide by the number of visible inputs. If this
average is at most `δ`, the correlation penalty is at most `2 δ`. The bound is uniform
in the witness length and in `δ`, which may depend on the circuit and on `n`. -/
theorem eventually_abs_correlation_hardForm_le_of_totalWitnesses :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool)
      (Acc : Set Bool) (c : Circuit σ (n + k) 1), c.FanInAtMost 2 →
      (c.innerSize : ℝ) ≤ 14 / 5 * n →
      let T := {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}
      ∀ δ : ℝ, 0 ≤ δ →
        (∑ x, ({y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard : ℝ)) ≤
          T.ncard + δ * 2 ^ n →
        |correlation {x | hardForm n x} T| ≤ 2 * δ + (2 : ℝ) ^ (-(1 / 1000000 : ℝ) * n) := by
  filter_upwards [eventually_small_or_exists_rank_gap (d := 1) le_rfl] with n hcut
  intro k σ I Acc c hfan hsize T δ hδ hM
  let N := Compiler.hiddenNetwork c I fun _ => Acc
  have hT : N.accepted = T := by
    simp only [T, N, Compiler.accepted_hiddenNetwork, Fin.forall_fin_one]
  have H := hcut k σ I Acc c hfan (by push_cast; linarith)
  simp only [Nat.cast_one, div_one, Nat.mul_one] at H
  rw [← hT] at hM ⊢
  rcases H with hs | ⟨L, hL⟩
  · exact hs.trans (le_add_of_nonneg_left (by positivity))
  have hA : (N.accepted.ncard : ℝ) ≤ 2 ^ n := by
    have ha := ncard_le_card N.accepted
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at ha
    exact_mod_cast ha
  refine correlation_le_of_rank_gap (W := 2 ^ (N.edgeCut L).ncard)
    (K := 2 ^ (hardMatrix n + (hardMatrix n)ᵀ).cutRank (N.readIn L))
    (abs_correlation_le_one _ _) hA (by positivity)
    (one_le_pow₀ (by norm_num)) (by positivity) (by positivity) ?_ hM
    (abs_correlation_quadForm_le_of_totalWitnesses c I Acc L (hardMatrix n))
  refine le_trans ?_ hL
  rw [pow_add, pow_succ]
  exact le_of_eq (by ring)

end Cslib.Circuits.Frontier
