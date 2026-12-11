/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The discriminator lemma for unweighted and integer-weighted threshold votes

Suppose that on a finite set `U`, the threshold vote `threshold t θ (v u)` of `t` voters `v u i`
agrees with a target bit `F u` outside a disagreement set `E`. In `±1` signs, the votes correlate
with the target in total by at least `|U| - 2 (t + 1) #E - (t + 1) |∑ u, signVal (F u)|`
(`Cslib.sub_le_sum_sum_signVal_mul_of_threshold_disagree`), specializing at `E = ∅` to the exact
correlation form `Cslib.sub_le_sum_sum_signVal_mul_of_threshold_eq` of [Hajnal et al.][HMPST1993].
Flipping negative integer weights to negated inputs (`Cslib.sum_int_mul_toNat_add_negWeightShift`)
and replicating each voter `|c j|` times (`Cslib.sum_replicated`) yields the signed integer-weight
form `Cslib.sub_le_sum_sum_natAbs_mul_of_intThreshold_disagree` with no threshold or bias guard.

## Main results

* `Cslib.BitString.sum_signVal_eq_sub_two_mul_weight`: the sign sum of a bit string is its length
  minus twice its weight.
* `Cslib.sum_int_mul_toNat_add_negWeightShift`: shift-and-negate identity reducing signed integer
  Boolean linear combinations to nonnegative weights.
* `Cslib.sum_replicated`: collapsing a sum over replicated indices.
* `Cslib.sub_le_sum_sum_signVal_mul_of_threshold_disagree`: high-agreement discriminator lemma for
  unweighted threshold votes.
* `Cslib.sub_le_sum_sum_signVal_mul_of_threshold_eq`: exact discriminator lemma.
* `Cslib.sub_le_sum_sum_natAbs_mul_of_intThreshold_disagree`: high-agreement discriminator lemma
  for signed integer-weight threshold votes.

## References

* [A. Hajnal, W. Maass, P. Pudlák, M. Szegedy, G. Turán, *Threshold circuits of bounded
  depth*][HMPST1993]
-/

public section

namespace Cslib

open Finset BitString

/-- The sign sum of a bit string is its length minus twice its weight. -/
theorem BitString.sum_signVal_eq_sub_two_mul_weight {t : ℕ} (x : BitString t) :
    ∑ i, signVal (x i) = t - 2 * (weight x : ℝ) := by
  have h (i : Fin t) : signVal (x i) = 1 - 2 * ((x i).toNat : ℝ) := by
    cases x i <;> norm_num
  rw [sum_congr rfl fun i _ => h i, sum_sub_distrib, ← mul_sum, weight_eq_sum_toNat]
  simp

/-- Shifting negative integer weights `c j < 0` to negated Boolean inputs `!g j` converts a signed
integer linear combination into a nonnegative weighted sum. -/
theorem sum_int_mul_toNat_add_negWeightShift {ι : Type*} [Fintype ι]
    (c : ι → ℤ) (g : ι → Bool) :
    (∑ j : ι, c j * ((g j).toNat : ℤ)) +
        (∑ j : ι, if c j < 0 then ((c j).natAbs : ℤ) else 0) =
      ((∑ j : ι, (c j).natAbs * (if c j < 0 then !g j else g j).toNat : ℕ) : ℤ) := by
  rw [Nat.cast_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_mul]
  split_ifs with hneg
  · have habs : ((c j).natAbs : ℤ) = -c j := Int.ofNat_natAbs_of_nonpos hneg.le
    cases g j <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false,
      Nat.cast_one, Nat.cast_zero, habs] <;> ring
  · have habs : ((c j).natAbs : ℤ) = c j := Int.natAbs_of_nonneg (not_lt.mp hneg)
    rw [habs, add_zero]

/-- Summing a function replicated `m j` times via `e : ((j : ι) × Fin (m j)) ≃ Fin W` equals
`∑ j, m j • f j`. -/
theorem sum_replicated {ι M : Type*} [Fintype ι] [AddCommMonoid M] {W : ℕ}
    (m : ι → ℕ) (e : ((j : ι) × Fin (m j)) ≃ Fin W) (f : ι → M) :
    ∑ i : Fin W, f (e.symm i).1 = ∑ j : ι, m j • f j := by
  rw [← e.sum_comp (fun i => f (e.symm i).1)]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin]

/-- **High-agreement discriminator lemma for unweighted threshold votes** [HMPST1993]:
for any threshold `θ : ℕ`, letting `E` be the set of inputs `u` where `threshold t θ (v u) ≠ F u`,
`|U| - 2 (t + 1) #E - (t + 1) |∑ u, signVal (F u)| ≤ ∑ i, ∑ u, signVal (v u i) * signVal (F u)`. -/
theorem sub_le_sum_sum_signVal_mul_of_threshold_disagree {U : Type*} [Fintype U] {t : ℕ}
    (θ : ℕ) (v : U → BitString t) (F : U → Bool) :
    (Fintype.card U : ℝ) -
        2 * ((t : ℝ) + 1) * (#(univ.filter fun u => threshold t θ (v u) ≠ F u) : ℝ) -
        ((t : ℝ) + 1) * |∑ u : U, signVal (F u)| ≤
      ∑ i : Fin t, ∑ u : U, signVal (v u i) * signVal (F u) := by
  rw [sum_comm]
  have hlow (u : U) : -(t : ℝ) ≤ ∑ i : Fin t, signVal (v u i) * signVal (F u) :=
    calc -(t : ℝ) = ∑ _i : Fin t, (-1 : ℝ) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i : Fin t, signVal (v u i) * signVal (F u) := sum_le_sum fun i _ => by
          cases v u i <;> cases F u <;> norm_num
  by_cases hθ : t + 1 < θ
  · have hfalse (u : U) : threshold t θ (v u) = false := threshold_eq_false_of_lt (by omega) (v u)
    have hFsum : ∑ u : U, signVal (F u) =
        (Fintype.card U : ℝ) - 2 * (#(univ.filter fun u => threshold t θ (v u) ≠ F u) : ℝ) := by
      have hterm (u : U) :
          signVal (F u) = 1 - 2 * (if threshold t θ (v u) ≠ F u then (1 : ℝ) else 0) := by
        rw [hfalse u]; cases F u <;> norm_num
      simp only [hterm, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul,
        mul_one]
    have hle_abs : ∑ u : U, signVal (F u) ≤ |∑ u : U, signVal (F u)| := le_abs_self _
    have hsum_low : -(t : ℝ) * (Fintype.card U : ℝ) ≤
        ∑ u : U, ∑ i : Fin t, signVal (v u i) * signVal (F u) :=
      (by simp only [sum_const, card_univ, nsmul_eq_mul]; ring :
        -(t : ℝ) * (Fintype.card U : ℝ) = ∑ _u : U, -(t : ℝ)).trans_le
        (sum_le_sum fun u _ => hlow u)
    have ht1 : (0 : ℝ) ≤ (t : ℝ) + 1 := by positivity
    nlinarith
  · set c : ℝ := 2 * θ - 1 - t with hc
    have hc_abs : |c| ≤ (t : ℝ) + 1 := by
      rw [abs_le]
      constructor <;> cast_linarith [not_lt.mp hθ, (Nat.cast_nonneg θ : (0 : ℝ) ≤ θ)]
    have hpt (u : U) :
        (1 : ℝ) - 2 * ((t : ℝ) + 1) * (if threshold t θ (v u) ≠ F u then (1 : ℝ) else 0) ≤
          signVal (F u) * c + ∑ i : Fin t, signVal (v u i) * signVal (F u) := by
      split_ifs with hne
      · have h1 : -((t : ℝ) + 1) ≤ signVal (F u) * c :=
          (abs_le.mp (by rw [abs_mul, abs_signVal, one_mul]; exact hc_abs)).1
        linarith [hlow u]
      · push Not at hne
        rw [mul_zero, sub_zero, ← sum_mul, sum_signVal_eq_sub_two_mul_weight, ← hne,
          threshold_apply]
        by_cases hle : θ ≤ weight (v u)
        · simp only [hle, decide_true, signVal_true, hc]; cast_linarith [hle]
        · simp only [hle, decide_false, signVal_false, hc]; cast_linarith [not_le.mp hle]
    have hsum := sum_le_sum fun u (_ : u ∈ univ) => hpt u
    rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one,
      sum_add_distrib, ← sum_mul] at hsum
    have hcS : (∑ u : U, signVal (F u)) * c ≤ ((t : ℝ) + 1) * |∑ u : U, signVal (F u)| :=
      (le_abs_self _).trans (by
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hc_abs (abs_nonneg _))
    linarith

/-- **The discriminator lemma for unweighted threshold votes**: if the threshold vote
`threshold t θ (v u)` equals `F u` at every point `u` of a finite type `U`, then the votes
correlate with `F` in total by at least `|U| - (t + 1) |∑ u, signVal (F u)|`. This is a
correlation form of the discriminator lemma of [Hajnal et al.][HMPST1993]. -/
theorem sub_le_sum_sum_signVal_mul_of_threshold_eq {U : Type*} [Fintype U] {t θ : ℕ}
    (v : U → BitString t) (F : U → Bool) (h : ∀ u, threshold t θ (v u) = F u) :
    (Fintype.card U : ℝ) - (t + 1) * |∑ u, signVal (F u)| ≤
      ∑ i, ∑ u, signVal (v u i) * signVal (F u) := by
  have hE : #(univ.filter fun u => threshold t θ (v u) ≠ F u) = 0 := by
    simp only [h, ne_eq, not_true_eq_false, filter_false, card_empty]
  simpa only [hE, Nat.cast_zero, mul_zero, sub_zero] using
    sub_le_sum_sum_signVal_mul_of_threshold_disagree θ v F

/-- **High-agreement discriminator lemma for signed integer-weight threshold votes**:
replaces negative weights `c j < 0` by negated inputs `!g j u` and replicates each voter
`(c j).natAbs` times, yielding an unconditional correlation bound in terms of the top `ℓ₁`-weight
`W = ∑ j, (c j).natAbs`. -/
theorem sub_le_sum_sum_natAbs_mul_of_intThreshold_disagree {U : Type*} [Fintype U] {S : ℕ}
    (c : Fin S → ℤ) (θ : ℤ) (g : Fin S → U → Bool) (F : U → Bool) :
    let W : ℕ := ∑ j : Fin S, (c j).natAbs
    (Fintype.card U : ℝ) -
        2 * ((W : ℝ) + 1) *
          (#(univ.filter fun u =>
            decide (θ ≤ ∑ j : Fin S, c j * ((g j u).toNat : ℤ)) ≠ F u) : ℝ) -
        ((W : ℝ) + 1) * |∑ u : U, signVal (F u)| ≤
      ∑ j : Fin S, ((c j).natAbs : ℝ) * |∑ u : U, signVal (g j u) * signVal (F u)| := by
  intro W
  let e : ((j : Fin S) × Fin (c j).natAbs) ≃ Fin W :=
    (Fintype.equivFin _).trans (finCongr (by simp only [W, Fintype.card_sigma, Fintype.card_fin]))
  let g' (j : Fin S) (u : U) : Bool := if c j < 0 then !(g j u) else g j u
  let v (u : U) (i : Fin W) : Bool := g' (e.symm i).1 u
  let shift : ℤ := ∑ j : Fin S, if c j < 0 then ((c j).natAbs : ℤ) else 0
  let θN : ℕ := (θ + shift).toNat
  have hwt (u : U) : weight (v u) = ∑ j : Fin S, (c j).natAbs * (g' j u).toNat := by
    rw [weight_eq_sum_toNat]
    simpa only [smul_eq_mul] using
      sum_replicated (fun j => (c j).natAbs) e (fun j => (g' j u).toNat)
  have heval (u : U) :
      decide (θ ≤ ∑ j : Fin S, c j * ((g j u).toNat : ℤ)) = threshold W θN (v u) := by
    rw [threshold_apply, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    have hsumZ := sum_int_mul_toNat_add_negWeightShift c (fun j => g j u)
    rw [← hwt u] at hsumZ
    have hto : θN ≤ weight (v u) ↔ θ + shift ≤ (weight (v u) : ℤ) := Int.toNat_le
    rw [hto, ← hsumZ]
    omega
  have hfilt :
      (univ.filter fun u => threshold W θN (v u) ≠ F u) =
        univ.filter fun u => decide (θ ≤ ∑ j : Fin S, c j * ((g j u).toNat : ℤ)) ≠ F u := by
    ext u; simp only [mem_filter, mem_univ, true_and, heval u]
  have hdisc := sub_le_sum_sum_signVal_mul_of_threshold_disagree θN v F
  rw [hfilt] at hdisc
  refine hdisc.trans ?_
  have hrep := sum_replicated (fun j => (c j).natAbs) e
    (fun j => ∑ u : U, signVal (g' j u) * signVal (F u))
  simp only [nsmul_eq_mul] at hrep
  rw [show (∑ i : Fin W, ∑ u : U, signVal (v u i) * signVal (F u)) =
      ∑ j : Fin S, ((c j).natAbs : ℝ) * ∑ u : U, signVal (g' j u) * signVal (F u) from hrep]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have habs :
      |∑ u : U, signVal (g' j u) * signVal (F u)| = |∑ u : U, signVal (g j u) * signVal (F u)| := by
    dsimp only [g']
    split_ifs
    · have hneg :
          (∑ u : U, signVal (!g j u) * signVal (F u)) =
            -(∑ u : U, signVal (g j u) * signVal (F u)) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun u _ => by rw [signVal_not, neg_mul]
      rw [hneg, abs_neg]
    · rfl
  exact (le_abs_self _).trans_eq habs

end Cslib
