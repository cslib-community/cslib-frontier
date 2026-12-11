/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Weight
public import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact finite Beta-binomial column distribution and single-column fingerprinting lemma

This module develops the self-contained single-column probabilistic machinery underlying finite
Beta-binomial fingerprinting codes [BunUllmanVadhan2018] [SteinkeUllman2017] [Tardos2008], with no
differential-privacy or `Real.sqrt` dependencies:

1. **Exact finite Beta-binomial column law (`fingerprintingColPMF`):**
   Integrating `m` i.i.d. `Bernoulli(p)` draws against the uniform prior `p ~ Uniform([0, 1])`
   yields the exact finite exchangeable distribution
   `Pr[v] = 1 / ((m + 1) · C(m, weight v))` on `BitString m`. Marginalizing the last coordinate
   preserves the family (`fingerprintingColPMF_map_init`), and the conditional bias satisfies
   Laplace's rule of succession.
2. **Exact single-column fingerprinting lemma (`fingerprintingColPMF_sum_correlation_eq`,
   `fingerprintingColPMF_sum_true_marginal`, `fingerprinting_col_lower_bound`,
   `fingerprinting_col_lower_bound_two_extra`):**
   For every estimator `g : BitString n → ℝ` (`1 ≤ n`),
   `𝔼[(∑ i, (X_i - Z)) · g(X)] = 𝔼[((2 · weight X - n) / (n + 2)) · g(X)]`, which equals `1 / 6`
   identically for the true marginal `g(X) = weight X / n`, giving correlation at least
   `1 / 6 - γ / 2` whenever `g` tracks the true marginal within `γ`.

## Main definitions

* `Cslib.Privacy.fingerprintingColPMF`: exact Beta-binomial (`p ~ Uniform([0, 1])`) column law.

## Main results

* `Cslib.Privacy.fingerprintingColPMF_comp_equiv`, `Cslib.Privacy.fingerprintingColPMF_map_init`:
  exchangeability and marginalization of the finite column law.
* `Cslib.Privacy.fingerprintingColPMF_sum_correlation_eq`,
  `Cslib.Privacy.fingerprintingColPMF_sum_true_marginal`,
  `Cslib.Privacy.fingerprinting_col_lower_bound`,
  `Cslib.Privacy.fingerprinting_col_lower_bound_two_extra`: exact single-column fingerprinting
  lemma (with one or two extra coordinates).

## References

* [M. Bun, J. Ullman, S. Vadhan, *Fingerprinting Codes and the Price of Approximate Differential
  Privacy*][BunUllmanVadhan2018]
* [T. Steinke, J. Ullman, *Between Pure and Approximate Differential Privacy*][SteinkeUllman2017]
* [G. Tardos, *Optimal Probabilistic Fingerprint Codes*][Tardos2008]
-/

open scoped ENNReal BigOperators

public section

namespace Cslib.Privacy

section SingleColumn

private theorem fingerprintingColPMF_sum_eq_one (m : ℕ) :
    ∑ v : BitString m,
        (((m + 1 : ℕ) * m.choose (BitString.weight v) : ℕ) : ℝ≥0∞)⁻¹ = 1 := by
  have hpart : ∑ v : BitString m,
      (((m + 1 : ℕ) * m.choose (BitString.weight v) : ℕ) : ℝ≥0∞)⁻¹ =
      ∑ s ∈ Finset.range (m + 1),
        ∑ v ∈ BitString.weightLayer m s,
          (((m + 1 : ℕ) * m.choose (BitString.weight v) : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := BitString.weight)
      (t := Finset.range (m + 1))
      (fun v _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (BitString.weight_le_length v)))]
    rfl
  rw [hpart]
  have hlayer : ∀ s ∈ Finset.range (m + 1),
      ∑ v ∈ BitString.weightLayer m s,
        (((m + 1 : ℕ) * m.choose (BitString.weight v) : ℕ) : ℝ≥0∞)⁻¹ =
        ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro s hs
    have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hch_ne : (m.choose s : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hsm).ne'
    calc ∑ v ∈ BitString.weightLayer m s,
            (((m + 1 : ℕ) * m.choose (BitString.weight v) : ℕ) : ℝ≥0∞)⁻¹
        = ∑ _v ∈ BitString.weightLayer m s,
            (((m + 1 : ℕ) * m.choose s : ℕ) : ℝ≥0∞)⁻¹ := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [BitString.mem_weightLayer.mp hv]
      _ = (m.choose s : ℝ≥0∞) * (((m + 1 : ℕ) : ℝ≥0∞) * (m.choose s : ℝ≥0∞))⁻¹ := by
          rw [Finset.sum_const, BitString.card_weightLayer, nsmul_eq_mul, Nat.cast_mul]
      _ = ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)))
            (Or.inl (ENNReal.natCast_ne_top _)),
            mul_comm ((m + 1 : ℕ) : ℝ≥0∞)⁻¹, ← mul_assoc,
            ENNReal.mul_inv_cancel hch_ne (ENNReal.natCast_ne_top _), one_mul]
  rw [Finset.sum_congr rfl hlayer, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) (ENNReal.natCast_ne_top _)]

/-- Exact finite Beta-binomial column distribution on `BitString m`: the exact marginal of `m`
i.i.d. `Bernoulli(p)` bits with uniform prior `p ~ Uniform([0, 1])`, assigning mass
`((m + 1) · C(m, weight v))⁻¹` to each `v : BitString m` [SteinkeUllman2017]. -/
noncomputable def fingerprintingColPMF (m : ℕ) : PMF (BitString m) :=
  PMF.ofFintype
    (fun v => (((m + 1 : ℕ) * m.choose (BitString.weight v) : ℕ) : ℝ≥0∞)⁻¹)
    (fingerprintingColPMF_sum_eq_one m)

/-- Mass formula for `fingerprintingColPMF`. -/
@[simp] theorem fingerprintingColPMF_apply (m : ℕ) (v : BitString m) :
    fingerprintingColPMF m v =
      (((m + 1 : ℕ) * m.choose (BitString.weight v) : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [fingerprintingColPMF]
  rfl

/-- Real-valued mass formula for `fingerprintingColPMF`. -/
theorem fingerprintingColPMF_apply_toReal (m : ℕ) (v : BitString m) :
    (fingerprintingColPMF m v).toReal =
      (((m : ℝ) + 1) * (m.choose (BitString.weight v) : ℝ))⁻¹ := by
  rw [fingerprintingColPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]

/-- `fingerprintingColPMF` is exchangeable: permuting coordinates preserves every mass. -/
theorem fingerprintingColPMF_comp_equiv {m : ℕ} (e : Fin m ≃ Fin m) (v : BitString m) :
    fingerprintingColPMF m (v ∘ e) = fingerprintingColPMF m v := by
  simp only [fingerprintingColPMF_apply, BitString.weight_comp_equiv]

private theorem fingerprintingColPMF_sum_weight_fn (m : ℕ) (F : ℕ → ℝ) :
    ∑ x : BitString m, (fingerprintingColPMF m x).toReal * F (BitString.weight x) =
      (∑ s ∈ Finset.range (m + 1), F s) / ((m : ℝ) + 1) := by
  have hpart : ∑ x : BitString m, (fingerprintingColPMF m x).toReal * F (BitString.weight x) =
      ∑ s ∈ Finset.range (m + 1),
        ∑ x ∈ BitString.weightLayer m s,
          (fingerprintingColPMF m x).toReal * F (BitString.weight x) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := BitString.weight) (t := Finset.range (m + 1))
      (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (BitString.weight_le_length x)))]
    rfl
  rw [hpart, Finset.sum_div]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hch_ne : (m.choose s : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hsm)).ne'
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  calc ∑ x ∈ BitString.weightLayer m s, (fingerprintingColPMF m x).toReal * F (BitString.weight x)
      = ∑ _x ∈ BitString.weightLayer m s,
          ((((m : ℝ) + 1) * (m.choose s : ℝ))⁻¹ * F s) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [fingerprintingColPMF_apply_toReal, BitString.mem_weightLayer.mp hx]
    _ = (m.choose s : ℝ) * ((((m : ℝ) + 1) * (m.choose s : ℝ))⁻¹ * F s) := by
        rw [Finset.sum_const, BitString.card_weightLayer, nsmul_eq_mul]
    _ = F s / ((m : ℝ) + 1) := by field_simp [hch_ne, hm1]

private theorem weight_snoc {m : ℕ} (u : BitString m) (b : Bool) :
    BitString.weight (Fin.snoc (α := fun _ => Bool) u b) = BitString.weight u + b.toNat := by
  rw [BitString.weight_eq_sum_toNat, BitString.weight_eq_sum_toNat, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private theorem fingerprintingColPMF_snoc_toReal_true (m : ℕ) (u : BitString m) :
    (fingerprintingColPMF (m + 1) (Fin.snoc (α := fun _ => Bool) u true)).toReal =
      (fingerprintingColPMF m u).toReal * (((BitString.weight u : ℝ) + 1) / ((m : ℝ) + 2)) := by
  have hw : BitString.weight u ≤ m := BitString.weight_le_length u
  have hch_pos : (0 : ℝ) < (m.choose (BitString.weight u) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hw)
  have hch1_pos : (0 : ℝ) < ((m + 1).choose (BitString.weight u + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsucc : ((m + 1).choose (BitString.weight u + 1) : ℝ) * ((BitString.weight u : ℝ) + 1) =
      ((m : ℝ) + 1) * (m.choose (BitString.weight u) : ℝ) := by
    have hcast := congrArg ((↑) : ℕ → ℝ) (Nat.add_one_mul_choose_eq m (BitString.weight u)).symm
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hcast
  rw [fingerprintingColPMF_apply_toReal, fingerprintingColPMF_apply_toReal, weight_snoc,
    Bool.toNat_true]
  push_cast
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (BitString.weight u : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h1, h2, h3, hch_pos.ne', hch1_pos.ne']
  nlinarith

private theorem fingerprintingColPMF_snoc_toReal_false (m : ℕ) (u : BitString m) :
    (fingerprintingColPMF (m + 1) (Fin.snoc (α := fun _ => Bool) u false)).toReal =
      (fingerprintingColPMF m u).toReal *
        (((m : ℝ) - (BitString.weight u : ℝ) + 1) / ((m : ℝ) + 2)) := by
  have hw : BitString.weight u ≤ m := BitString.weight_le_length u
  have hch_pos : (0 : ℝ) < (m.choose (BitString.weight u) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hw)
  have hch0_pos : (0 : ℝ) < ((m + 1).choose (BitString.weight u) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsucc : ((m + 1).choose (BitString.weight u) : ℝ) *
      ((m : ℝ) - (BitString.weight u : ℝ) + 1) =
      ((m : ℝ) + 1) * (m.choose (BitString.weight u) : ℝ) := by
    have hnat : (m + 1).choose (BitString.weight u) * (m + 1 - BitString.weight u) =
        (m + 1) * m.choose (BitString.weight u) := by
      have hsym1 : (m + 1).choose (m + 1 - BitString.weight u) =
          (m + 1).choose (BitString.weight u) := Nat.choose_symm (by omega)
      have hsym2 : m.choose (m - BitString.weight u) = m.choose (BitString.weight u) :=
        Nat.choose_symm hw
      have hsub : m + 1 - BitString.weight u = (m - BitString.weight u) + 1 := by omega
      have h2 := Nat.add_one_mul_choose_eq m (m - BitString.weight u)
      rw [← hsub, hsym1, hsym2] at h2
      linarith
    have hcast := congrArg ((↑) : ℕ → ℝ) hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : BitString.weight u ≤ m + 1),
      Nat.cast_add, Nat.cast_one] at hcast
    linarith
  rw [fingerprintingColPMF_apply_toReal, fingerprintingColPMF_apply_toReal, weight_snoc,
    Bool.toNat_false, add_zero]
  push_cast
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (m : ℝ) - (BitString.weight u : ℝ) + 1 ≠ 0 :=
    (by cast_linarith [hw] : (0 : ℝ) < (m : ℝ) - (BitString.weight u : ℝ) + 1).ne'
  field_simp [h1, h2, h3, hch_pos.ne', hch0_pos.ne']
  nlinarith

private theorem fingerprintingColPMF_snoc_sum (m : ℕ) (u : BitString m) :
    fingerprintingColPMF (m + 1) (Fin.snoc (α := fun _ => Bool) u false) +
        fingerprintingColPMF (m + 1) (Fin.snoc (α := fun _ => Bool) u true) =
      fingerprintingColPMF m u := by
  ennreal_to_real
  rw [fingerprintingColPMF_snoc_toReal_false, fingerprintingColPMF_snoc_toReal_true]
  have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h2]
  ring

private def snocEquiv (m : ℕ) : BitString m × Bool ≃ BitString (m + 1) :=
  (Equiv.prodComm (BitString m) Bool).trans (Fin.snocEquiv fun _ => Bool)

/-- Marginalizing the last coordinate of `fingerprintingColPMF (m + 1)` gives
`fingerprintingColPMF m`. -/
theorem fingerprintingColPMF_map_init (m : ℕ) :
    (fingerprintingColPMF (m + 1)).map Fin.init = fingerprintingColPMF m := by
  ext u
  rw [PMF.map_apply, tsum_fintype]
  have heq : ∑ v : BitString (m + 1),
      (if u = Fin.init v then fingerprintingColPMF (m + 1) v else 0) =
      fingerprintingColPMF (m + 1) (Fin.snoc (α := fun _ => Bool) u false) +
        fingerprintingColPMF (m + 1) (Fin.snoc (α := fun _ => Bool) u true) := by
    rw [← Fintype.sum_equiv (snocEquiv m)
      (fun p => if u = p.1 then fingerprintingColPMF (m + 1) (snocEquiv m p) else 0) _
      (fun ⟨x, b⟩ => by
        simp only [snocEquiv, Equiv.trans_apply, Equiv.prodComm_apply, Fin.snocEquiv_apply,
          Prod.fst_swap, Prod.snd_swap, Fin.init_snoc])]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, snocEquiv, Equiv.trans_apply, Equiv.prodComm_apply, Fin.snocEquiv_apply,
      Prod.fst_swap, Prod.snd_swap]
    rw [add_comm]
  convert heq.trans (fingerprintingColPMF_snoc_sum m u)

/-- **Exact single-column fingerprinting correlation identity** [SteinkeUllman2017]:
for every `g : BitString n → ℝ`,
`𝔼[(∑ i, (X_i - Z)) · g(X)] = 𝔼[((2 · weight X - n) / (n + 2)) · g(X)]`. -/
theorem fingerprintingColPMF_sum_correlation_eq (n : ℕ) (g : BitString n → ℝ) :
    ∑ v : BitString (n + 1), (fingerprintingColPMF (n + 1) v).toReal *
        ((∑ i : Fin n, (((v i.castSucc).toNat : ℝ) - ((v (Fin.last n)).toNat : ℝ))) *
          g (Fin.init v)) =
      ∑ x : BitString n, (fingerprintingColPMF n x).toReal *
        (((2 * (BitString.weight x : ℝ) - (n : ℝ)) / ((n : ℝ) + 2)) * g x) := by
  rw [← Fintype.sum_equiv (snocEquiv n)
    (fun p => (fingerprintingColPMF (n + 1) (snocEquiv n p)).toReal *
      ((∑ i : Fin n, (((p.1 i).toNat : ℝ) - ((p.2).toNat : ℝ))) * g p.1)) _
    (fun p => by
      simp only [snocEquiv, Equiv.trans_apply, Equiv.prodComm_apply, Fin.snocEquiv_apply,
        Prod.fst_swap, Prod.snd_swap, Fin.snoc_castSucc, Fin.snoc_last, Fin.init_snoc])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool]
  simp only [snocEquiv, Equiv.trans_apply, Equiv.prodComm_apply, Fin.snocEquiv_apply,
    Prod.fst_swap, Prod.snd_swap, Bool.toNat_true, Bool.toNat_false, Nat.cast_one,
    Nat.cast_zero, sub_zero, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hwt : ∑ i : Fin n, ((x i).toNat : ℝ) = (BitString.weight x : ℝ) := by
    rw [BitString.weight_eq_sum_toNat, Nat.cast_sum]
  rw [hwt, fingerprintingColPMF_snoc_toReal_true, fingerprintingColPMF_snoc_toReal_false]
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h2]
  ring

private theorem sum_range_mul_two_mul_sub (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), (s : ℝ) * (2 * (s : ℝ) - (n : ℝ)) =
      (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hlin : ∑ s ∈ Finset.range (k + 1), (s : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
      have hnat : (∑ s ∈ Finset.range (k + 1), s) * 2 = (k + 1) * k := by
        simpa [Nat.add_sub_cancel] using Finset.sum_range_id_mul_two (k + 1)
      cast_nlinarith [hnat]
    rw [Finset.sum_range_succ]
    have hsplit : ∑ s ∈ Finset.range (k + 1), (s : ℝ) * (2 * (s : ℝ) - ((k + 1 : ℕ) : ℝ)) =
        (∑ s ∈ Finset.range (k + 1), (s : ℝ) * (2 * (s : ℝ) - (k : ℝ))) -
          ∑ s ∈ Finset.range (k + 1), (s : ℝ) := by
      sum_ring [Nat.cast_add, Nat.cast_one]
    rw [hsplit, ih, hlin]
    push_cast
    ring

/-- **Exact `1 / 6` fingerprinting benchmark**: for every `1 ≤ n`, the true normalized marginal
`weight x / n` satisfies `𝔼[((2 · weight X - n) / (n + 2)) · (weight X / n)] = 1 / 6`. -/
theorem fingerprintingColPMF_sum_true_marginal {n : ℕ} (hn : 1 ≤ n) :
    ∑ x : BitString n, (fingerprintingColPMF n x).toReal *
        (((2 * (BitString.weight x : ℝ) - (n : ℝ)) / ((n : ℝ) + 2)) *
          ((BitString.weight x : ℝ) / (n : ℝ))) = 1 / 6 := by
  rw [fingerprintingColPMF_sum_weight_fn n
    (fun s => ((2 * (s : ℝ) - (n : ℝ)) / ((n : ℝ) + 2)) * ((s : ℝ) / (n : ℝ)))]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ s ∈ Finset.range (n + 1),
        ((2 * (s : ℝ) - (n : ℝ)) / ((n : ℝ) + 2)) * ((s : ℝ) / (n : ℝ)) =
      (∑ s ∈ Finset.range (n + 1), (s : ℝ) * (2 * (s : ℝ) - (n : ℝ))) /
        (((n : ℝ) + 2) * (n : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => by rw [div_mul_div_comm, mul_comm (s : ℝ)]
  rw [hsum, sum_range_mul_two_mul_sub]
  field_simp [hn1, hn2, hn0]

private theorem two_mul_sum_range_abs_two_mul_sub_le :
    ∀ n : ℕ, 2 * ∑ s ∈ Finset.range (n + 1), |2 * (s : ℝ) - (n : ℝ)| ≤
      ((n : ℝ) + 1) * ((n : ℝ) + 2)
  | 0 => by norm_num
  | 1 => by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
  | n + 2 => by
      have ih := two_mul_sum_range_abs_two_mul_sub_le n
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have h0 : |2 * (0 : ℝ) - ((n + 2 : ℕ) : ℝ)| = (n : ℝ) + 2 := by
        rw [mul_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
        push_cast; ring
      have hlast : |2 * ((n + 2 : ℕ) : ℝ) - ((n + 2 : ℕ) : ℝ)| = (n : ℝ) + 2 := by
        have : 2 * ((n + 2 : ℕ) : ℝ) - ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
        rw [this, abs_of_nonneg (by positivity)]
      have hmid : ∑ s ∈ Finset.range (n + 1),
          |2 * ((s + 1 : ℕ) : ℝ) - ((n + 2 : ℕ) : ℝ)| =
          ∑ s ∈ Finset.range (n + 1), |2 * (s : ℝ) - (n : ℝ)| := by
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        push_cast
        ring
      rw [Nat.cast_zero, h0, hlast, hmid]
      cast_nlinarith [ih]

private theorem fingerprintingColPMF_sum_abs_weight_le (n : ℕ) :
    ∑ x : BitString n, (fingerprintingColPMF n x).toReal *
        (|2 * (BitString.weight x : ℝ) - (n : ℝ)| / ((n : ℝ) + 2)) ≤ 1 / 2 := by
  rw [fingerprintingColPMF_sum_weight_fn n
    (fun s => |2 * (s : ℝ) - (n : ℝ)| / ((n : ℝ) + 2)), ← Finset.sum_div, div_div]
  have hden : (0 : ℝ) < ((n : ℝ) + 2) * ((n : ℝ) + 1) := by positivity
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  linarith [two_mul_sum_range_abs_two_mul_sub_le n]

/-- **Single-column fingerprinting lemma** [SteinkeUllman2017] [BunUllmanVadhan2018]:
if `g : BitString n → ℝ` (`1 ≤ n`) approximates the true normalized marginal `weight x / n`
within `γ` on every column `x`, then
`1 / 6 - γ / 2 ≤ 𝔼[(∑ i, (X_i - Z)) · g(X)]`. -/
theorem fingerprinting_col_lower_bound {n : ℕ} (hn : 1 ≤ n) (g : BitString n → ℝ)
    {γ : ℝ} (hγ : ∀ x, |g x - (BitString.weight x : ℝ) / (n : ℝ)| ≤ γ) :
    1 / 6 - γ / 2 ≤
      ∑ v : BitString (n + 1), (fingerprintingColPMF (n + 1) v).toReal *
        ((∑ i : Fin n, (((v i.castSucc).toNat : ℝ) - ((v (Fin.last n)).toNat : ℝ))) *
          g (Fin.init v)) := by
  rw [fingerprintingColPMF_sum_correlation_eq]
  have hdiff : ∑ x : BitString n, (fingerprintingColPMF n x).toReal *
      (((2 * (BitString.weight x : ℝ) - (n : ℝ)) / ((n : ℝ) + 2)) *
        ((BitString.weight x : ℝ) / (n : ℝ) - g x)) ≤ γ / 2 := by
    calc ∑ x : BitString n, (fingerprintingColPMF n x).toReal *
          (((2 * (BitString.weight x : ℝ) - (n : ℝ)) / ((n : ℝ) + 2)) *
            ((BitString.weight x : ℝ) / (n : ℝ) - g x))
        ≤ ∑ x : BitString n, (fingerprintingColPMF n x).toReal *
            ((|2 * (BitString.weight x : ℝ) - (n : ℝ)| / ((n : ℝ) + 2)) * γ) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          calc ((2 * (BitString.weight x : ℝ) - (n : ℝ)) / ((n : ℝ) + 2)) *
                ((BitString.weight x : ℝ) / (n : ℝ) - g x)
              ≤ |((2 * (BitString.weight x : ℝ) - (n : ℝ)) / ((n : ℝ) + 2)) *
                  ((BitString.weight x : ℝ) / (n : ℝ) - g x)| := le_abs_self _
            _ = (|2 * (BitString.weight x : ℝ) - (n : ℝ)| / ((n : ℝ) + 2)) *
                  |g x - (BitString.weight x : ℝ) / (n : ℝ)| := by
                rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2),
                  abs_sub_comm ((BitString.weight x : ℝ) / (n : ℝ)) (g x)]
            _ ≤ (|2 * (BitString.weight x : ℝ) - (n : ℝ)| / ((n : ℝ) + 2)) * γ :=
                mul_le_mul_of_nonneg_left (hγ x) (by positivity)
      _ = (∑ x : BitString n, (fingerprintingColPMF n x).toReal *
            (|2 * (BitString.weight x : ℝ) - (n : ℝ)| / ((n : ℝ) + 2))) * γ := by
          sum_ring
      _ ≤ (1 / 2) * γ := by
          have hγ_nn : 0 ≤ γ := (abs_nonneg _).trans (hγ fun _ => false)
          exact mul_le_mul_of_nonneg_right (fingerprintingColPMF_sum_abs_weight_le n) hγ_nn
      _ = γ / 2 := by ring
  have hsub : (1 / 6 : ℝ) -
      ∑ x : BitString n, (fingerprintingColPMF n x).toReal *
        (((2 * (BitString.weight x : ℝ) - (n : ℝ)) / ((n : ℝ) + 2)) * g x) =
      ∑ x : BitString n, (fingerprintingColPMF n x).toReal *
        (((2 * (BitString.weight x : ℝ) - (n : ℝ)) / ((n : ℝ) + 2)) *
          ((BitString.weight x : ℝ) / (n : ℝ) - g x)) := by
    rw [← fingerprintingColPMF_sum_true_marginal hn, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  linarith

private def swapLastTwo (n : ℕ) : Fin (n + 2) ≃ Fin (n + 2) :=
  Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))

private theorem swapLastTwo_castSucc_castSucc {n : ℕ} (i : Fin n) :
    swapLastTwo n i.castSucc.castSucc = i.castSucc.castSucc :=
  Equiv.swap_apply_of_ne_of_ne (by fin_index) (by fin_index)

/-- **Two-extra-coordinate single-column fingerprinting lemma**: lifts
`fingerprinting_col_lower_bound` from `BitString (n + 1)` to `BitString (n + 2)` by marginalizing
the replacement row and swapping the last two coordinates via exchangeability. -/
theorem fingerprinting_col_lower_bound_two_extra {n : ℕ} (hn : 1 ≤ n) (g : BitString n → ℝ)
    {γ : ℝ} (hγ : ∀ x, |g x - (BitString.weight x : ℝ) / (n : ℝ)| ≤ γ) :
    1 / 6 - γ / 2 ≤
      ∑ v : BitString (n + 2), (fingerprintingColPMF (n + 2) v).toReal *
        ((∑ i : Fin n, (((v i.castSucc.castSucc).toNat : ℝ) -
            ((v (Fin.last (n + 1))).toNat : ℝ))) *
          g (fun i => v i.castSucc.castSucc)) := by
  have hbase := fingerprinting_col_lower_bound hn g hγ
  have hstep1 : ∑ v : BitString (n + 1), (fingerprintingColPMF (n + 1) v).toReal *
        ((∑ i : Fin n, (((v i.castSucc).toNat : ℝ) - ((v (Fin.last n)).toNat : ℝ))) *
          g (Fin.init v)) =
      ∑ w : BitString (n + 2), (fingerprintingColPMF (n + 2) w).toReal *
        ((∑ i : Fin n, (((w i.castSucc.castSucc).toNat : ℝ) -
            ((w (Fin.last n).castSucc).toNat : ℝ))) *
          g (fun i => w i.castSucc.castSucc)) := by
    rw [← fingerprintingColPMF_map_init (n + 1), Probability.PMF.sum_map_mul]
    rfl
  let e : BitString (n + 2) ≃ BitString (n + 2) :=
    Equiv.arrowCongr (swapLastTwo n) (Equiv.refl Bool)
  have hstep2 : ∑ w : BitString (n + 2), (fingerprintingColPMF (n + 2) w).toReal *
        ((∑ i : Fin n, (((w i.castSucc.castSucc).toNat : ℝ) -
            ((w (Fin.last n).castSucc).toNat : ℝ))) *
          g (fun i => w i.castSucc.castSucc)) =
      ∑ v : BitString (n + 2), (fingerprintingColPMF (n + 2) v).toReal *
        ((∑ i : Fin n, (((v i.castSucc.castSucc).toNat : ℝ) -
            ((v (Fin.last (n + 1))).toNat : ℝ))) *
          g (fun i => v i.castSucc.castSucc)) := by
    refine Fintype.sum_equiv e _ _ fun w => ?_
    have he_apply : ∀ t, e w t = w (swapLastTwo n t) := fun t => by
      simp only [e, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, swapLastTwo,
        Equiv.symm_swap]
    have hpmf : fingerprintingColPMF (n + 2) (e w) = fingerprintingColPMF (n + 2) w := by
      have : e w = w ∘ swapLastTwo n := funext he_apply
      rw [this, fingerprintingColPMF_comp_equiv]
    rw [hpmf]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [he_apply, he_apply, swapLastTwo_castSucc_castSucc]
      simp [swapLastTwo]
    · congr 1
      funext i
      rw [he_apply, swapLastTwo_castSucc_castSucc]
  linarith

end SingleColumn

end Cslib.Privacy
