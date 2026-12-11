/-
Copyright (c) 2026 Johannes Bausch, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Computability.Circuit.Boolean.Hastad
import CslibFrontier.Computability.Circuit.Quantum.ParityHalvingAC0.Internal.ReadOnceRestriction
import CslibFrontier.Foundations.Data.BitString.Parity.Weight
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core `m`-Bit `AC⁰` Average-Case Ceiling for Parity Halving

This module defines the Parity Halving relation (`parityHalvingAccepts`) and combines Håstad's
switching lemma [Hastad1986] (Stage 1) with the Stage 2 read-once restriction and Stage 3
complex-product Fourier bound from
`CslibFrontier.Computability.Circuit.Quantum.ParityHalvingAC0.Internal.ReadOnceRestriction` to prove
the Stage 3 affine ceiling (`card_agree_affine_parityHalving_le`) and the core `m`-bit finite
`AC⁰` average-case ceiling (`parityHalving_mbit_ac0_avg_win_le`) for Parity Halving
[WattsKothariSchaefferTal2019], [GrierSchaeffer2020], completely decoupled from `PoorMansCat`.

## Main definitions

* `Cslib.Quantum.parityHalvingAccepts`: the `n`-bit Parity Halving relation.

## Main results

* `Cslib.Quantum.card_agree_affine_parityHalving_le`: Stage 3 affine parity-halving ceiling
  `1 / 2 + (√2)⁻¹ ^ k`.
* `Cslib.Quantum.parityHalving_mbit_ac0_avg_win_le`: core `m`-bit finite `AC⁰` average-case
  ceiling.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [A. B. Watts, R. Kothari, L. Schaeffer, A. Tal, *Exponential separation between shallow quantum
  circuits and unbounded fan-in shallow classical circuits*][WattsKothariSchaefferTal2019]
* [D. Grier, L. Schaeffer, *Interactive shallow Clifford circuits: quantum advantage against NC¹
  and beyond*][GrierSchaeffer2020]
-/

public section

namespace Cslib.Quantum

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.DecisionTree Finset
open Cslib.Quantum.ParityHalvingAC0.Internal

/-! ### 1. Parity Halving relation and Stage 3 affine ceiling -/

/-- Acceptance predicate for the `n`-bit Parity Halving relation: the parity of `y` equals the
second least-significant bit `(weight x / 2) % 2` of the Hamming weight of `x`. -/
@[expose] def parityHalvingAccepts (n : ℕ) (x y : BitString n) : Prop :=
  parity n y = decide ((BitString.weight x / 2) % 2 = 1)

instance (n : ℕ) (x y : BitString n) : Decidable (parityHalvingAccepts n x y) :=
  inferInstanceAs (Decidable (_ = _))

/-- Any affine Boolean function `parityOn S w ^^ c` on `k ≥ 1` free bits with fixed-bit weight
`W₀` agrees with the parity-halving target `((weight w + W₀) / 2) % 2` on at most a
`1 / 2 + (√2)⁻¹ ^ k` fraction of the `2 ^ (k - 1)` even-weight completions. -/
theorem card_agree_affine_parityHalving_le {k : ℕ} (hk : 1 ≤ k) (W₀ : ℕ)
    (S : Finset (Fin k)) (c : Bool) :
    ((Finset.univ.filter fun w : BitString k =>
        (BitString.weight w + W₀) % 2 = 0 ∧
        (parityOn S w ^^ c) = decide (((BitString.weight w + W₀) / 2) % 2 = 1)).card : ℝ) ≤
      (1 / 2 + (Real.sqrt 2)⁻¹ ^ k) * (2 ^ (k - 1) : ℝ) := by
  set E := Finset.univ.filter fun w : BitString k => (BitString.weight w + W₀) % 2 = 0
  set G := E.filter fun w => (parityOn S w ^^ c) = decide (((BitString.weight w + W₀) / 2) % 2 = 1)
  have hG_eq : G = Finset.univ.filter fun w : BitString k =>
      (BitString.weight w + W₀) % 2 = 0 ∧
      (parityOn S w ^^ c) = decide (((BitString.weight w + W₀) / 2) % 2 = 1) := by
    ext w
    simp only [G, E, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hG_eq]
  have hEcard : E.card = 2 ^ (k - 1) := card_evenOffset hk W₀
  have hIpow (w : BitString k) (hw : w ∈ E) :
      Complex.I ^ (BitString.weight w + W₀) =
        signC (decide (((BitString.weight w + W₀) / 2) % 2 = 1)) := by
    have hev : (BitString.weight w + W₀) % 2 = 0 := (Finset.mem_filter.1 hw).2
    have h2 : BitString.weight w + W₀ = 2 * ((BitString.weight w + W₀) / 2) := by omega
    conv_lhs => rw [h2, pow_mul, Complex.I_sq]
    rcases Nat.mod_two_eq_zero_or_one ((BitString.weight w + W₀) / 2) with h0 | h1
    · simp only [h0, zero_ne_one, decide_false, signC, Bool.false_eq_true, ↓reduceIte]
      exact (Nat.even_iff.2 h0).neg_one_pow
    · simp only [h1, decide_true, signC, ↓reduceIte]
      exact (Nat.odd_iff.2 h1).neg_one_pow
  have hsum_val :
      signC c * ∑ w ∈ E, signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀) =
        ((2 * (G.card : ℝ) - (E.card : ℝ) : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    have hterm (w : BitString k) (hw : w ∈ E) :
        signC c * (signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀)) =
          if (parityOn S w ^^ c) = decide (((BitString.weight w + W₀) / 2) % 2 = 1)
          then (1 : ℂ) else (-1 : ℂ) := by
      rw [hIpow w hw, ← mul_assoc, mul_comm (signC c), ← signC_xor]
      cases parityOn S w ^^ c <;>
        cases decide (((BitString.weight w + W₀) / 2) % 2 = 1) <;>
        simp [signC]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg_one]
    have hcomp : (E.filter fun w =>
        ¬ (parityOn S w ^^ c) = decide (((BitString.weight w + W₀) / 2) % 2 = 1)).card =
        E.card - G.card := by
      have h := Finset.card_filter_add_card_filter_not (s := E)
        (fun w => (parityOn S w ^^ c) = decide (((BitString.weight w + W₀) / 2) % 2 = 1))
      exact Nat.eq_sub_of_add_eq' h
    have hGle : G.card ≤ E.card := Finset.card_filter_le _ _
    rw [hcomp]
    have hsub : ((E.card - G.card : ℕ) : ℂ) = (E.card : ℂ) - (G.card : ℂ) :=
      Nat.cast_sub hGle
    rw [hsub]
    push_cast
    ring
  have hnorm_bound : |2 * (G.card : ℝ) - (E.card : ℝ)| ≤ (Real.sqrt 2) ^ k := by
    have hsc : ‖signC c‖ = 1 := by cases c <;> simp [signC]
    calc |2 * (G.card : ℝ) - (E.card : ℝ)|
        = ‖((2 * (G.card : ℝ) - (E.card : ℝ) : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
      _ = ‖signC c * ∑ w ∈ E, signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀)‖ := by
          rw [hsum_val]
      _ = ‖∑ w ∈ E, signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀)‖ := by
          rw [norm_mul, hsc, one_mul]
      _ ≤ (Real.sqrt 2) ^ k := norm_sum_evenWeight_sign_I_pow_le W₀ S
  have hle : 2 * (G.card : ℝ) - (E.card : ℝ) ≤ (Real.sqrt 2) ^ k :=
    (le_abs_self _).trans hnorm_bound
  have hsqrt : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    calc (Real.sqrt 2)⁻¹ * 2 = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) := by rw [hsq]
      _ = Real.sqrt 2 := inv_mul_cancel_left₀ hne _
  have hpow_eq : (Real.sqrt 2)⁻¹ ^ k * (2 * (2 ^ (k - 1) : ℝ)) = (Real.sqrt 2) ^ k := by
    have h2k : (2 : ℝ) * (2 ^ (k - 1) : ℝ) = (2 : ℝ) ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [h2k, ← mul_pow, hsqrt]
  rw [hEcard, Nat.cast_pow, Nat.cast_ofNat] at hle
  linarith

/-! ### 2. Double-counting identities and Stage 1–3 combination -/

/-- Product of a two-valued function on `Fin m` equal to `a` on a `k`-element subset `S` and `b`
outside `S`. -/
private theorem prod_stageTwo_box {m : ℕ} (S : Finset (Fin m)) (k a b : ℕ) (hSc : S.card = k)
    (f : Fin m → ℕ) (hf : ∀ i, f i = if i ∈ S then a else b) :
    ∏ i : Fin m, f i = a ^ k * b ^ (m - k) := by
  simp only [hf, Finset.prod_ite, Finset.prod_const]
  have h1 : (Finset.univ.filter fun i : Fin m => i ∈ S).card = k := by
    have hfilt : (Finset.univ.filter fun i : Fin m => i ∈ S) = S := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfilt, hSc]
  have h2 : (Finset.univ.filter fun i : Fin m => i ∉ S).card = m - k := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun i => i ∈ S)
    rw [Finset.card_univ, Fintype.card_fin, h1] at h
    omega
  rw [h1, h2]

/-- Double-counting pairs `(u, w) ∈ U × W` satisfying `R u w` when every `w ∈ W` has exactly `c`
matching `u ∈ U`. -/
private theorem sum_card_filter_agrees_eq {α β : Type*}
    (U : Finset α) (W : Finset β) (R : α → β → Prop) [DecidableRel R] (c : ℕ)
    (hc : ∀ w ∈ W, (U.filter fun u => R u w).card = c) :
    ∑ u ∈ U, (W.filter (R u)).card = W.card * c := by
  calc ∑ u ∈ U, (W.filter (R u)).card
      = ∑ u ∈ U, ∑ w ∈ W, if R u w then 1 else 0 :=
        Finset.sum_congr rfl fun u _ => Finset.card_filter _ _
    _ = ∑ w ∈ W, ∑ u ∈ U, if R u w then 1 else 0 := Finset.sum_comm
    _ = ∑ w ∈ W, (U.filter fun u => R u w).card :=
        Finset.sum_congr rfl fun w _ => (Finset.card_filter _ _).symm
    _ = ∑ _w ∈ W, c := Finset.sum_congr rfl hc
    _ = W.card * c := by rw [Finset.sum_const, smul_eq_mul]

/-- Fiberwise count of `u : Fin m → Fin (2 * B)` with `stageTwoFreeCount B u = k` satisfying a
coordinatewise predicate `Q` that admits all free values and exactly `c` non-free values per
coordinate. -/
private theorem card_filter_stageTwoFreeCount_and_forall {m B k c : ℕ} (hB : 2 ≤ B)
    (Q : Fin m → Fin (2 * B) → Prop) [∀ i, DecidablePred (Q i)]
    (hfree : ∀ i (v : Fin (2 * B)), v.val < 2 → Q i v)
    (hfixed : ∀ i, (Finset.univ.filter fun v : Fin (2 * B) => ¬ v.val < 2 ∧ Q i v).card = c) :
    (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        stageTwoFreeCount B u = k ∧ ∀ i, Q i (u i)).card =
      m.choose k * 2 ^ k * c ^ (m - k) := by
  have hAfree : (Finset.univ.filter fun v : Fin (2 * B) => v.val < 2).card = 2 :=
    (card_stageTwo_buckets hB).1
  let freeSet (u : Fin m → Fin (2 * B)) : Finset (Fin m) :=
    Finset.univ.filter fun i => (u i).val < 2
  rw [Finset.card_eq_sum_card_fiberwise (f := freeSet)
    (t := (Finset.univ : Finset (Fin m)).powersetCard k) fun u hu =>
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_filter.1 hu).2.1⟩]
  have hfiber (S : Finset (Fin m)) (hS : S ∈ (Finset.univ : Finset (Fin m)).powersetCard k) :
      ((Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
          stageTwoFreeCount B u = k ∧ ∀ i, Q i (u i)).filter fun u => freeSet u = S).card =
        2 ^ k * c ^ (m - k) := by
    have hScard : S.card = k := (Finset.mem_powersetCard.1 hS).2
    let box : Fin m → Finset (Fin (2 * B)) := fun i =>
      if i ∈ S then Finset.univ.filter fun v => v.val < 2
      else Finset.univ.filter fun v => ¬ v.val < 2 ∧ Q i v
    have hset :
        ((Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            stageTwoFreeCount B u = k ∧ ∀ i, Q i (u i)).filter fun u => freeSet u = S) =
          Fintype.piFinset box := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨⟨-, hQ⟩, hfs⟩ i
        by_cases hi : i ∈ S
        · simp only [box, ite_eq_left hi, Finset.mem_filter, Finset.mem_univ, true_and]
          have hi' : i ∈ freeSet u := hfs.symm ▸ hi
          exact (Finset.mem_filter.1 hi').2
        · simp only [box, ite_eq_right hi, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hlt => hi (hfs ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩), hQ i⟩
      · intro hpi
        have hfs : freeSet u = S := by
          ext i
          simp only [freeSet, Finset.mem_filter, Finset.mem_univ, true_and]
          have hi := hpi i
          by_cases hiS : i ∈ S
          · simp only [box, ite_eq_left hiS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact iff_of_true hi hiS
          · simp only [box, ite_eq_right hiS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact iff_of_false hi.1 hiS
        have hfc : stageTwoFreeCount B u = k := by
          change (freeSet u).card = k
          rw [hfs, hScard]
        refine ⟨⟨hfc, fun i => ?_⟩, hfs⟩
        have hi := hpi i
        by_cases hiS : i ∈ S
        · simp only [box, ite_eq_left hiS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hfree i (u i) hi
        · simp only [box, ite_eq_right hiS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hi.2
    rw [hset, Fintype.card_piFinset]
    refine prod_stageTwo_box S k 2 c hScard (fun i => (box i).card) fun i => ?_
    simp only [box]
    split_ifs
    · exact hAfree
    · exact hfixed i
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- Exact Stage 2 average preservation: averaging the subcube win rate over all Stage-2
restrictions `u : Fin m → Fin (2 * B)` reproduces the exact global even-weight win rate. -/
private theorem stageTwo_sum_subWin_eq {m B : ℕ} (hB : 2 ≤ B) (W₁ : ℕ)
    (P : BitString m → Prop) [DecidablePred P] :
    let avg : ℝ := ((Finset.univ.filter fun w : BitString m =>
      (BitString.weight w + W₁) % 2 = 0 ∧ P w).card : ℝ) / (2 ^ (m - 1) : ℝ)
    ∑ u : Fin m → Fin (2 * B),
        (if stageTwoFreeCount B u = 0 then avg
         else ((Finset.univ.filter fun w : BitString m =>
           (BitString.weight w + W₁) % 2 = 0 ∧ (stageTwoAssign B u).Agrees w ∧ P w).card : ℝ) /
           (2 ^ (stageTwoFreeCount B u - 1) : ℝ)) =
      ((Finset.univ : Finset (Fin m → Fin (2 * B))).card : ℝ) * avg := by
  intro avg
  set W := Finset.univ.filter fun w : BitString m => (BitString.weight w + W₁) % 2 = 0 ∧ P w
  obtain ⟨hAfree, hAfalse, hAtrue⟩ := card_stageTwo_buckets hB
  have hfc_mem (u : Fin m → Fin (2 * B)) : stageTwoFreeCount B u ∈ Finset.range (m + 1) := by
    refine Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
    simpa only [stageTwoFreeCount, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i => (u i).val < 2)
  rw [← Finset.sum_fiberwise_of_maps_to (g := stageTwoFreeCount B)
    (t := Finset.range (m + 1)) (fun u _ => hfc_mem u)]
  have hslice (k : ℕ) (hk : k ∈ Finset.range (m + 1)) :
      ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin (2 * B) => stageTwoFreeCount B u = k),
        (if stageTwoFreeCount B u = 0 then avg
         else ((Finset.univ.filter fun w : BitString m =>
           (BitString.weight w + W₁) % 2 = 0 ∧ (stageTwoAssign B u).Agrees w ∧ P w).card : ℝ) /
           (2 ^ (stageTwoFreeCount B u - 1) : ℝ)) =
        ((Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
          stageTwoFreeCount B u = k).card : ℝ) * avg := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · refine (Finset.sum_congr rfl fun u hu => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul])
      simp only [ite_eq_left (Finset.mem_filter.1 hu).2]
    · have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      set U := Finset.univ.filter fun u : Fin m → Fin (2 * B) => stageTwoFreeCount B u = k
      have hcount_agree (w : BitString m) :
          (U.filter fun u => (stageTwoAssign B u).Agrees w).card =
            m.choose k * 2 ^ k * (B - 1) ^ (m - k) := by
        let Q (i : Fin m) (v : Fin (2 * B)) : Prop :=
          ∀ b, (if v.val < 2 then none else if v.val ≤ B then some false else some true) =
            some b → w i = b
        have heq : (U.filter fun u => (stageTwoAssign B u).Agrees w) =
            Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
              stageTwoFreeCount B u = k ∧ ∀ i, Q i (u i) := by
          ext u
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, PartialAssignment.Agrees, stageTwoAssign, Q]
        rw [heq]
        refine card_filter_stageTwoFreeCount_and_forall hB Q
          (fun _ v hv b hb => by simp only [ite_eq_left hv, reduceCtorEq] at hb) (fun i => ?_)
        by_cases hwi : w i = true
        · convert hAtrue using 2
          ext v
          simp only [Q, hwi, Finset.mem_filter, Finset.mem_univ, true_and, Bool.forall_bool]
          by_cases h1 : v.val < 2 <;> by_cases h2 : v.val ≤ B <;> simp [h1, h2]
        · have hwi' : w i = false := Bool.eq_false_iff.2 hwi
          convert hAfalse using 2
          ext v
          simp only [Q, hwi', Finset.mem_filter, Finset.mem_univ, true_and, Bool.forall_bool]
          by_cases h1 : v.val < 2 <;> by_cases h2 : v.val ≤ B <;> simp [h1, h2]
      have hcount_U : U.card = m.choose k * 2 ^ k * (2 * (B - 1)) ^ (m - k) := by
        have hUeq : U = Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            stageTwoFreeCount B u = k ∧ ∀ _i : Fin m, True := by
          ext u
          simp [U]
        rw [hUeq]
        refine card_filter_stageTwoFreeCount_and_forall hB (fun _ _ => True)
          (fun _ _ _ => trivial) (fun _ => ?_)
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (2 * B)))) (fun v => v.val < 2)
        rw [Finset.card_univ, Fintype.card_fin, hAfree] at h
        simp only [and_true]
        omega
      have hdc := sum_card_filter_agrees_eq U W (fun u w => (stageTwoAssign B u).Agrees w)
        (m.choose k * 2 ^ k * (B - 1) ^ (m - k)) (fun w _ => hcount_agree w)
      have hnat : 2 ^ (m - 1) * (∑ u ∈ U, (W.filter fun w => (stageTwoAssign B u).Agrees w).card) =
          2 ^ (k - 1) * U.card * W.card := by
        rw [hdc, hcount_U, mul_pow,
          show 2 ^ (m - 1) = 2 ^ (k - 1) * 2 ^ (m - k) by
            rw [← pow_add]
            congr 1
            omega]
        ring
      have hcongr : ∑ u ∈ U,
          (if stageTwoFreeCount B u = 0 then avg
           else ((Finset.univ.filter fun w : BitString m =>
             (BitString.weight w + W₁) % 2 = 0 ∧ (stageTwoAssign B u).Agrees w ∧ P w).card : ℝ) /
             (2 ^ (stageTwoFreeCount B u - 1) : ℝ)) =
          (∑ u ∈ U, ((W.filter fun w => (stageTwoAssign B u).Agrees w).card : ℝ)) /
            (2 ^ (k - 1) : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hku : stageTwoFreeCount B u = k := (Finset.mem_filter.1 hu).2
        have hfilt : (Finset.univ.filter fun w : BitString m =>
            (BitString.weight w + W₁) % 2 = 0 ∧ (stageTwoAssign B u).Agrees w ∧ P w) =
            W.filter fun w => (stageTwoAssign B u).Agrees w := by
          ext w
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        rw [ite_eq_right (by omega), hku, hfilt]
      rw [hcongr]
      have hreal : (2 ^ (m - 1) : ℝ) *
          (∑ u ∈ U, ((W.filter fun w => (stageTwoAssign B u).Agrees w).card : ℝ)) =
          (2 ^ (k - 1) : ℝ) * (U.card : ℝ) * (W.card : ℝ) := by exact_mod_cast hnat
      dsimp only [avg]
      field_simp [show (2 ^ (m - 1) : ℝ) ≠ 0 by positivity,
        show (2 ^ (k - 1) : ℝ) ≠ 0 by positivity]
      linarith
  rw [Finset.sum_congr rfl hslice, ← Finset.sum_mul, ← Nat.cast_sum,
    Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem fun u _ => hfc_mem u]

/-- Exact double-counting for Stage 1: averaging the subcube win rate over
`ρ₁ ∈ PartialAssignment.withFree (Fin m) m₁` reproduces the exact global win rate. -/
private theorem stageOne_sum_eq {m m₁ : ℕ} (hm₁ : 1 ≤ m₁) (hml : m₁ ≤ m)
    (P : BitString m → Prop) [DecidablePred P] :
    2 ^ (m - 1) *
      (∑ ρ₁ ∈ PartialAssignment.withFree (Fin m) m₁,
        (Finset.univ.filter fun x : BitString m =>
          parity m x = false ∧ ρ₁.Agrees x ∧ P x).card) =
      2 ^ (m₁ - 1) * (PartialAssignment.withFree (Fin m) m₁).card *
        (Finset.univ.filter fun x : BitString m => parity m x = false ∧ P x).card := by
  set R := PartialAssignment.withFree (Fin m) m₁
  set W := Finset.univ.filter fun x : BitString m => parity m x = false ∧ P x
  have hcount_agree (x : BitString m) : (R.filter fun ρ => ρ.Agrees x).card = m.choose m₁ := by
    rw [← show ((Finset.univ : Finset (Fin m)).powersetCard m₁).card = m.choose m₁ by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
    refine Finset.card_nbij' PartialAssignment.free (fun S => PartialAssignment.outside S x)
      (fun ρ hρ => Finset.mem_powersetCard.2
        ⟨Finset.subset_univ _, PartialAssignment.mem_withFree.1 (Finset.mem_filter.1 hρ).1⟩)
      (fun S hS => Finset.mem_filter.2 ⟨PartialAssignment.mem_withFree.2
        (by
          rw [PartialAssignment.free_outside]
          exact (Finset.mem_powersetCard.1 hS).2),
        fun i b hb => by
          simp only [PartialAssignment.outside] at hb
          split_ifs at hb
          exact Option.some.inj hb⟩)
      (fun ρ hρ => by
        have hagr := (Finset.mem_filter.1 hρ).2
        funext i
        simp only [PartialAssignment.outside]
        cases hρi : ρ i with
        | none => simp only [ite_eq_left (PartialAssignment.mem_free.2 hρi)]
        | some b =>
          have hi : i ∉ ρ.free := by
            simp only [PartialAssignment.mem_free, hρi, reduceCtorEq, not_false_eq_true]
          simp only [ite_eq_right hi, hagr i b hρi])
      (fun S _ => PartialAssignment.free_outside S x)
  have hdc : ∑ ρ ∈ R, (Finset.univ.filter fun x : BitString m =>
        parity m x = false ∧ ρ.Agrees x ∧ P x).card = W.card * m.choose m₁ := by
    have hcongr : ∑ ρ ∈ R, (Finset.univ.filter fun x : BitString m =>
          parity m x = false ∧ ρ.Agrees x ∧ P x).card =
        ∑ ρ ∈ R, (W.filter fun x => ρ.Agrees x).card := by
      refine Finset.sum_congr rfl fun ρ _ => ?_
      congr 1
      ext x
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [hcongr]
    exact sum_card_filter_agrees_eq R W (fun ρ x => ρ.Agrees x) (m.choose m₁)
      (fun x _ => hcount_agree x)
  rw [hdc, PartialAssignment.card_withFree, Fintype.card_fin,
    show 2 ^ (m - 1) = 2 ^ (m₁ - 1) * 2 ^ (m - m₁) by
      rw [← pow_add]
      congr 1
      omega]
  ring

/-- Lifting a decision tree `t` on `Fin m` restricted by `ρ` (with `#ρ.free = m₁` and
`e : Fin m₁ ≃ ρ.free`) to a decision tree on `Fin m₁` of no greater depth. -/
private def pullBackTree {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    (t : DecisionTree (Fin m) Bool) : DecisionTree (Fin m₁) Bool :=
  match t with
  | .leaf b => .leaf b
  | .node i t₀ t₁ =>
    if h : i ∈ ρ.free then
      .node (e.symm ⟨i, h⟩) (pullBackTree ρ e t₀) (pullBackTree ρ e t₁)
    else
      cond ((ρ i).getD false) (pullBackTree ρ e t₁) (pullBackTree ρ e t₀)

private def fillFree {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    (w : BitString m₁) : BitString m :=
  fun i => if h : i ∈ ρ.free then w (e.symm ⟨i, h⟩) else (ρ i).getD false

private theorem agrees_fillFree {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    (w : BitString m₁) : ρ.Agrees (fillFree ρ e w) := by
  intro i b hb
  have hni : i ∉ ρ.free := by
    simp only [PartialAssignment.mem_free, hb, reduceCtorEq, not_false_eq_true]
  simp only [fillFree, dite_eq_right hni, hb, Option.getD_some]

private theorem fill_fillFree {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    (w : BitString m₁) : ρ.fill (fillFree ρ e w) = fillFree ρ e w :=
  PartialAssignment.agrees_iff_fill_eq.1 (agrees_fillFree ρ e w)

private theorem fillFree_restrict {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    {x : BitString m} (hx : ρ.Agrees x) :
    fillFree ρ e (fun j => x (e j).val) = x := by
  funext i
  by_cases hi : i ∈ ρ.free
  · simp only [fillFree, dite_eq_left hi, Equiv.apply_symm_apply]
  · simp only [fillFree, dite_eq_right hi]
    cases hρi : ρ i with
    | none => exact absurd (PartialAssignment.mem_free.2 hρi) hi
    | some b => simp only [Option.getD_some, (hx i b hρi).symm]

private theorem restrict_fillFree {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    (w : BitString m₁) :
    (fun j : Fin m₁ => fillFree ρ e w (e j).val) = w := by
  funext j
  simp only [fillFree, dite_eq_left (e j).property, Subtype.eta, Equiv.symm_apply_apply]

private theorem weight_fillFree {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    (w : BitString m₁) :
    BitString.weight (fillFree ρ e w) =
      BitString.weight w + (Finset.univ.filter fun i : Fin m => ρ i = some true).card := by
  simp only [BitString.weight_eq_sum_toNat]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin m => i ∈ ρ.free)]
  congr 1
  · have hfree : (Finset.univ.filter fun i : Fin m => i ∈ ρ.free) = ρ.free := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfree, ← Finset.sum_attach ρ.free]
    refine Finset.sum_bij (fun a _ => e.symm a) (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ h => e.symm.injective h)
      (fun j _ => ⟨e j, Finset.mem_attach ρ.free (e j), e.symm_apply_apply j⟩) ?_
    intro a _
    simp only [fillFree, dite_eq_left a.property]
  · rw [Finset.card_filter,
      ← Finset.sum_subset (Finset.filter_subset (fun i : Fin m => i ∉ ρ.free) Finset.univ)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hni : i ∉ ρ.free := (Finset.mem_filter.1 hi).2
      simp only [fillFree, dite_eq_right hni]
      cases hρ : ρ i with
      | none => exact absurd (PartialAssignment.mem_free.2 hρ) hni
      | some b => cases b <;> simp
    · intro i _ hi
      have hmem : i ∈ ρ.free := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        exact hi
      have hnone : ρ i = none := PartialAssignment.mem_free.1 hmem
      simp only [hnone, reduceCtorEq, ↓reduceIte]

private theorem eval_pullBackTree {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    (t : DecisionTree (Fin m) Bool) (w : BitString m₁) :
    (pullBackTree ρ e t).eval w = t.eval (fillFree ρ e w) := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pullBackTree, DecisionTree.eval_node]
    by_cases hi : i ∈ ρ.free
    · simp only [dite_eq_left hi, DecisionTree.eval_node, fillFree, ih₀, ih₁]
    · simp only [dite_eq_right hi, fillFree]
      cases (ρ i).getD false <;> simp only [Bool.cond_false, Bool.cond_true, ih₀, ih₁]

private theorem depth_pullBackTree_le {m m₁ : ℕ} (ρ : PartialAssignment (Fin m))
    (e : Fin m₁ ≃ ρ.free) (t : DecisionTree (Fin m) Bool) :
    (pullBackTree ρ e t).depth ≤ t.depth := by
  induction t with
  | leaf b => exact le_rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pullBackTree, DecisionTree.depth_node]
    by_cases hi : i ∈ ρ.free
    · simp only [dite_eq_left hi, DecisionTree.depth_node]
      omega
    · simp only [dite_eq_right hi]
      cases (ρ i).getD false <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

/-- Reindexing an even-weight subcube agreeing with `σ` along `e : Fin k ≃ σ.free` shifts the
weight offset by the number of coordinates fixed to `true` by `σ`. -/
private theorem card_filter_evenWeight_agrees_eq {m k : ℕ}
    (σ : PartialAssignment (Fin m)) (e : Fin k ≃ σ.free) (W₁ : ℕ)
    (P : BitString m → Prop) [DecidablePred P] :
    (Finset.univ.filter fun w : BitString m =>
        (BitString.weight w + W₁) % 2 = 0 ∧ σ.Agrees w ∧ P w).card =
      (Finset.univ.filter fun z : BitString k =>
        (BitString.weight z +
          ((Finset.univ.filter fun i : Fin m => σ i = some true).card + W₁)) % 2 = 0 ∧
        P (fillFree σ e z)).card := by
  refine Finset.card_nbij' (fun w => fun j : Fin k => w (e j).val) (fillFree σ e)
    (fun w hw => ?_) (fun z hz => ?_) (fun w hw => ?_) (fun z _ => ?_)
  · obtain ⟨hev, hagr, hPw⟩ := (Finset.mem_filter.1 hw).2
    have hback : fillFree σ e (fun j => w (e j).val) = w := fillFree_restrict σ e hagr
    have hw' := weight_fillFree σ e (fun j => w (e j).val)
    rw [hback] at hw'
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [← Nat.add_assoc, ← hw']
      exact hev
    · rwa [hback]
  · obtain ⟨hev, hPz⟩ := (Finset.mem_filter.1 hz).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, agrees_fillFree σ e z, hPz⟩
    rw [weight_fillFree σ e z, Nat.add_assoc]
    exact hev
  · exact fillFree_restrict σ e (Finset.mem_filter.1 hw).2.2.1
  · exact restrict_fillFree σ e z

/-- Any restricted subcube with `k ≥ 1` free coordinates contains at most `2 ^ (k - 1)` even-weight
strings satisfying `P`. -/
private theorem card_filter_evenWeight_agrees_le {m k : ℕ} (hk : 1 ≤ k)
    (σ : PartialAssignment (Fin m)) (hfree : σ.free.card = k) (W₁ : ℕ)
    (P : BitString m → Prop) [DecidablePred P] :
    (Finset.univ.filter fun w : BitString m =>
        (BitString.weight w + W₁) % 2 = 0 ∧ σ.Agrees w ∧ P w).card ≤ 2 ^ (k - 1) := by
  let e : Fin k ≃ σ.free := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hfree])).symm
  rw [card_filter_evenWeight_agrees_eq σ e W₁ P, ← card_evenOffset hk]
  exact Finset.card_le_card fun z hz => Finset.mem_filter.2 ⟨Finset.mem_univ _,
    (Finset.mem_filter.1 hz).2.1⟩

/-- Good/bad averaging over a nonempty finite set `S`: if `f ≤ 1` on `S`, `f ≤ bound` outside
`Bad ⊆ S`, and `∑ a ∈ S, f a = #S * avg`, then `avg ≤ #Bad / #S + bound`. -/
private theorem avg_le_bad_ratio_add_of_sum_eq {α : Type*}
    {S Bad : Finset α} (hS : 0 < S.card) (hBad : Bad ⊆ S)
    {f : α → ℝ} {avg bound : ℝ} (hbound : 0 ≤ bound)
    (havg : ∑ a ∈ S, f a = (S.card : ℝ) * avg)
    (hle1 : ∀ a ∈ S, f a ≤ 1) (hgood : ∀ a ∈ S, a ∉ Bad → f a ≤ bound) :
    avg ≤ (Bad.card : ℝ) / (S.card : ℝ) + bound := by
  classical
  have hsum_le : (S.card : ℝ) * avg ≤ (Bad.card : ℝ) + (S.card : ℝ) * bound := by
    rw [← havg]
    calc ∑ a ∈ S, f a
        ≤ ∑ a ∈ S, ((if a ∈ Bad then (1 : ℝ) else 0) + bound) := by
          refine Finset.sum_le_sum fun a ha => ?_
          by_cases hba : a ∈ Bad
          · simp only [ite_eq_left hba]
            linarith [hle1 a ha]
          · simp only [ite_eq_right hba, zero_add]
            exact hgood a ha hba
      _ = (Bad.card : ℝ) + (S.card : ℝ) * bound := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.2 hBad, Finset.sum_const, nsmul_eq_mul]
  have hSp : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hS
  rw [← mul_le_mul_iff_right₀ hSp, mul_add, mul_div_cancel₀ _ hSp.ne']
  linarith

/-- Stage 2 + Stage 3 bound on a single shallow subcube: if every output `f j : BitString m₁ → Bool`
(`j : Fin n`) has a decision tree of depth `< s`, then for `B ≥ 2`, `K ≥ 1`, `2 * B * K ≤ m₁`, the
average parity-halving win rate on `{w | (weight w + W₁) % 2 = 0}` is at most
`1 / 2 + (√2)⁻¹ ^ K + (n * s ^ 2) / B ^ 2 + 4 * B / m₁`. -/
private theorem stageTwo_shallow_subcube_bound {m₁ n s B K : ℕ}
    (hB : 2 ≤ B) (hK : 1 ≤ K) (hBK : 2 * B * K ≤ m₁) (W₁ : ℕ)
    (f : BitString m₁ → BitString n)
    (htrees : ∀ j : Fin n, ∃ t : DecisionTree (Fin m₁) Bool,
      t.Computes (fun w => f w j) ∧ t.depth < s) :
    ((Finset.univ.filter fun w : BitString m₁ =>
        (BitString.weight w + W₁) % 2 = 0 ∧
        parity n (f w) = decide (((BitString.weight w + W₁) / 2) % 2 = 1)).card : ℝ) /
      (2 ^ (m₁ - 1) : ℝ) ≤
      1 / 2 + (Real.sqrt 2)⁻¹ ^ K + (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 + 4 * (B : ℝ) / (m₁ : ℝ) := by
  have hm₁ : 1 ≤ m₁ := by nlinarith
  choose t ht hd using htrees
  let tp : Fin n → DecisionTree (Fin m₁) Bool := fun j => (t j).prune PartialAssignment.empty
  set P : BitString m₁ → Prop :=
    fun w => parity n (f w) = decide (((BitString.weight w + W₁) / 2) % 2 = 1)
  set avg : ℝ := ((Finset.univ.filter fun w : BitString m₁ =>
    (BitString.weight w + W₁) % 2 = 0 ∧ P w).card : ℝ) / (2 ^ (m₁ - 1) : ℝ)
  let subWin : (Fin m₁ → Fin (2 * B)) → ℝ := fun u =>
    if stageTwoFreeCount B u = 0 then avg
    else ((Finset.univ.filter fun w : BitString m₁ =>
      (BitString.weight w + W₁) % 2 = 0 ∧ (stageTwoAssign B u).Agrees w ∧ P w).card : ℝ) /
      (2 ^ (stageTwoFreeCount B u - 1) : ℝ)
  have hsubWin_le_one (u : Fin m₁ → Fin (2 * B)) : subWin u ≤ 1 := by
    simp only [subWin]
    split_ifs with h0
    · rw [div_le_one (by positivity)]
      norm_cast
      rw [← card_evenOffset hm₁ W₁]
      exact Finset.card_le_card fun w hw =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2.1⟩
    · rw [div_le_one (by positivity)]
      exact_mod_cast card_filter_evenWeight_agrees_le (by omega) (stageTwoAssign B u)
        (card_free_stageTwoAssign B u) W₁ P
  let BadFree : Finset (Fin m₁ → Fin (2 * B)) :=
    Finset.univ.filter fun u => 2 * B * stageTwoFreeCount B u ≤ m₁
  let BadDepth (j : Fin n) : Finset (Fin m₁ → Fin (2 * B)) :=
    Finset.univ.filter fun u => 2 ≤ ((tp j).restrict (stageTwoAssign B u)).depth
  let Bad : Finset (Fin m₁ → Fin (2 * B)) := BadFree ∪ Finset.univ.biUnion BadDepth
  have hgood (u : Fin m₁ → Fin (2 * B)) (hu : u ∉ Bad) :
      subWin u ≤ 1 / 2 + (Real.sqrt 2)⁻¹ ^ K := by
    have hnotFree : ¬ 2 * B * stageTwoFreeCount B u ≤ m₁ := fun hle =>
      hu (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩))
    have hK_le : K ≤ stageTwoFreeCount B u := by nlinarith
    have hkpos : 1 ≤ stageTwoFreeCount B u := by omega
    let σ := stageTwoAssign B u
    let k := stageTwoFreeCount B u
    let e : Fin k ≃ σ.free :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_free_stageTwoAssign B u])).symm
    let Wσ := (Finset.univ.filter fun i : Fin m₁ => σ i = some true).card
    have haff_trees : ∀ j : Fin n, ∃ T : DecisionTree (Fin k) Bool,
        T.Computes (fun z => f (fillFree σ e z) j) ∧ T.depth ≤ 1 := fun j => by
      have hdep : ((tp j).restrict σ).depth ≤ 1 := by
        by_contra hgt
        exact hu (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_of_not_ge hgt⟩⟩))
      refine ⟨pullBackTree σ e ((tp j).restrict σ), fun z => ?_,
        (depth_pullBackTree_le σ e _).trans hdep⟩
      rw [eval_pullBackTree, DecisionTree.eval_restrict, fill_fillFree,
        DecisionTree.eval_prune_empty, ht j]
    obtain ⟨S, c, hSc⟩ := exists_parityOn_xor_const_of_forall_depth_le_one
      (fun j z => f (fillFree σ e z) j) haff_trees
    simp only [subWin, ite_eq_right (by omega : stageTwoFreeCount B u ≠ 0)]
    rw [card_filter_evenWeight_agrees_eq σ e W₁ P]
    have hP_eq : (Finset.univ.filter fun z : BitString k =>
        (BitString.weight z + (Wσ + W₁)) % 2 = 0 ∧ P (fillFree σ e z)) =
      Finset.univ.filter fun z : BitString k =>
        (BitString.weight z + (Wσ + W₁)) % 2 = 0 ∧
        (parityOn S z ^^ c) = decide (((BitString.weight z + (Wσ + W₁)) / 2) % 2 = 1) := by
      ext z
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, weight_fillFree σ e z,
        Nat.add_assoc, hSc z, Wσ]
    rw [hP_eq, div_le_iff₀ (by positivity)]
    have hpow : (Real.sqrt 2)⁻¹ ^ k ≤ (Real.sqrt 2)⁻¹ ^ K :=
      pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))) hK_le
    nlinarith [card_agree_affine_parityHalving_le hkpos (Wσ + W₁) S c,
      show (0 : ℝ) ≤ (2 ^ (k - 1) : ℝ) by positivity]
  have huniv_card : (Finset.univ : Finset (Fin m₁ → Fin (2 * B))).card = (2 * B) ^ m₁ := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have havg_bound := avg_le_bad_ratio_add_of_sum_eq (S := Finset.univ) (Bad := Bad)
    (huniv_card ▸ by positivity) (Finset.subset_univ _) (by positivity)
    (stageTwo_sum_subWin_eq hB W₁ P) (fun u _ => hsubWin_le_one u) (fun u _ hu => hgood u hu)
  rw [huniv_card, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at havg_bound
  have hBad_card : (Bad.card : ℝ) / ((2 * B) ^ m₁ : ℝ) ≤
      (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 + 4 * (B : ℝ) / (m₁ : ℝ) := by
    have hcard_le : (Bad.card : ℝ) ≤ (BadFree.card : ℝ) + ∑ j : Fin n, ((BadDepth j).card : ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    have h1 : (BadFree.card : ℝ) / ((2 * B) ^ m₁ : ℝ) ≤ 4 * (B : ℝ) / (m₁ : ℝ) := by
      have hR : (m₁ : ℝ) * (BadFree.card : ℝ) ≤ 4 * (B : ℝ) * ((2 * B) ^ m₁ : ℝ) := by
        exact_mod_cast card_filter_stageTwoFreeCount_le (m := m₁) hB
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hsum2 : (∑ j : Fin n, ((BadDepth j).card : ℝ)) / ((2 * B) ^ m₁ : ℝ) ≤
        (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 := by
      rw [Finset.sum_div]
      refine (Finset.sum_le_sum (g := fun _ : Fin n => (s : ℝ) ^ 2 / (B : ℝ) ^ 2)
        fun j _ => ?_).trans_eq (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring)
      have hdj := hd j
      have hR : (B : ℝ) ^ 2 * ((BadDepth j).card : ℝ) ≤ (s : ℝ) ^ 2 * ((2 * B) ^ m₁ : ℝ) := by
        exact_mod_cast (card_filter_depth_restrict_ge_two_le hB (t j)).trans
          (Nat.mul_le_mul_right _
            ((Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq s).symm))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith [div_le_div_of_nonneg_right hcard_le (show (0 : ℝ) ≤ ((2 * B) ^ m₁ : ℝ) by positivity),
      add_div (BadFree.card : ℝ) (∑ j : Fin n, ((BadDepth j).card : ℝ)) ((2 * B) ^ m₁ : ℝ)]
  linarith

private theorem shallow_output_coord {m n s : ℕ} {ρ : PartialAssignment (Fin m)}
    (C : Cslib.Circuits.Circuit Unbounded.signature m n) (hs : 2 ≤ s)
    (hρ : ∀ k, C.program.depths k ≤ C.depth →
      Shallow s ρ fun x => C.program.eval Unbounded.interpretation x k) (j : Fin n) :
    Shallow s ρ fun x => C.eval Unbounded.interpretation x j := by
  change Shallow s ρ fun x => C.program.trace Unbounded.interpretation x (C.outputs j)
  cases hw : C.outputs j with
  | input i => exact shallow_proj hs ρ i
  | gate k =>
    exact hρ k (by simpa only [Cslib.Circuits.Circuit.outputDepths, Function.comp_apply, hw,
      Program.wireDepths_gateWire] using C.outputDepths_le_depth j)

/-- **Core `m`-bit finite average-case ceiling for `AC⁰` on Parity Halving** (exact `C.size` and
`C.depth`, no subset-wiring overhead): any unbounded fan-in circuit `C` on `m` inputs outputting `n`
bits satisfies the explicit average-case ceiling whenever `s * (16 * s + 1) ^ C.depth ≤ m` and
`2 * B * K ≤ m / (16 * s + 1) ^ C.depth`. -/
theorem parityHalving_mbit_ac0_avg_win_le {m n s B K : ℕ}
    (C : Cslib.Circuits.Circuit Unbounded.signature m n)
    (hs : 2 ≤ s) (hB : 2 ≤ B) (hK : 1 ≤ K)
    (hm : s * (16 * s + 1) ^ C.depth ≤ m)
    (hBK : 2 * B * K ≤ m / (16 * s + 1) ^ C.depth) :
    ((Finset.univ.filter fun w : BitString m =>
        parity m w = false ∧
        parity n (C.eval Unbounded.interpretation w) =
          decide ((BitString.weight w / 2) % 2 = 1)).card : ℝ) / (2 ^ (m - 1) : ℝ) ≤
      1 / 2 + (Real.sqrt 2)⁻¹ ^ K + (C.size : ℝ) / (2 : ℝ) ^ s +
        (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 +
        4 * (B : ℝ) / ((m / (16 * s + 1) ^ C.depth : ℕ) : ℝ) := by
  classical
  set m₁ := m / (16 * s + 1) ^ C.depth
  have hm₁_ge_s : s ≤ m₁ := Nat.le_div_pow_of_mul_pow_le (by omega) le_rfl hm
  have hm₁_pos : 1 ≤ m₁ := by omega
  have hm₁_le : m₁ ≤ m := Nat.div_le_self _ _
  set R := PartialAssignment.withFree (Fin m) m₁
  have hR_pos : 0 < R.card := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact Nat.mul_pos (Nat.choose_pos hm₁_le) (by positivity)
  set P : BitString m → Prop := fun w =>
    parity n (C.eval Unbounded.interpretation w) = decide ((BitString.weight w / 2) % 2 = 1)
  set avg : ℝ := ((Finset.univ.filter fun w : BitString m =>
    parity m w = false ∧ P w).card : ℝ) / (2 ^ (m - 1) : ℝ)
  set Bad₁ := R.filter fun ρ => ∃ k, C.program.depths k ≤ C.depth ∧
    ¬ Shallow s ρ fun x => C.program.eval Unbounded.interpretation x k
  have hBad₁_real : (Bad₁.card : ℝ) / (R.card : ℝ) ≤ (C.size : ℝ) / (2 : ℝ) ^ s := by
    have hBad₁_nat : 2 ^ s * Bad₁.card ≤ C.size * R.card := by
      refine (Unbounded.two_pow_mul_card_filter_exists_not_shallow_le (p := C.program) hs hm
        C.depth le_rfl).trans ?_
      refine Nat.mul_le_mul_right _ ?_
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_le (Finset.univ : Finset (Fin C.size))
          (fun k => C.program.depths k ≤ C.depth)
    have h1 : (2 : ℝ) ^ s * (Bad₁.card : ℝ) ≤ (C.size : ℝ) * (R.card : ℝ) := by
      exact_mod_cast hBad₁_nat
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hpar_iff (x : BitString m) : parity m x = false ↔ (BitString.weight x + 0) % 2 = 0 := by
    rw [parity_eq_decide_weight, decide_eq_false_iff_not]
    omega
  let subWin₁ : PartialAssignment (Fin m) → ℝ := fun ρ =>
    ((Finset.univ.filter fun x : BitString m => parity m x = false ∧ ρ.Agrees x ∧ P x).card : ℝ) /
      (2 ^ (m₁ - 1) : ℝ)
  have hsubWin₁_le_one (ρ : PartialAssignment (Fin m)) (hρ : ρ ∈ R) : subWin₁ ρ ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hfilt : (Finset.univ.filter fun x : BitString m =>
        parity m x = false ∧ ρ.Agrees x ∧ P x) =
      Finset.univ.filter fun x : BitString m =>
        (BitString.weight x + 0) % 2 = 0 ∧ ρ.Agrees x ∧ P x := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpar_iff]
    rw [hfilt]
    exact_mod_cast card_filter_evenWeight_agrees_le hm₁_pos ρ (PartialAssignment.mem_withFree.1 hρ)
      0 P
  set bound := 1 / 2 + (Real.sqrt 2)⁻¹ ^ K + (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 +
    4 * (B : ℝ) / (m₁ : ℝ)
  have hgood₁ (ρ : PartialAssignment (Fin m)) (hρ : ρ ∈ R) (hnotBad : ρ ∉ Bad₁) :
      subWin₁ ρ ≤ bound := by
    let e : Fin m₁ ≃ ρ.free := (Fintype.equivFinOfCardEq
      (by rw [Fintype.card_coe, PartialAssignment.mem_withFree.1 hρ])).symm
    let Wρ := (Finset.univ.filter fun i : Fin m => ρ i = some true).card
    have hgates : ∀ k, C.program.depths k ≤ C.depth →
        Shallow s ρ fun x => C.program.eval Unbounded.interpretation x k := fun k hk => by
      by_contra hdeep
      exact hnotBad (Finset.mem_filter.2 ⟨hρ, k, hk, hdeep⟩)
    have htrees : ∀ j : Fin n, ∃ t : DecisionTree (Fin m₁) Bool,
        t.Computes (fun z => C.eval Unbounded.interpretation (fillFree ρ e z) j) ∧ t.depth < s := by
      intro j
      obtain ⟨t, ht, hdt⟩ := (shallow_output_coord C hs hgates j).exists_tree
      refine ⟨pullBackTree ρ e t, fun z => ?_, (depth_pullBackTree_le ρ e t).trans_lt hdt⟩
      rw [eval_pullBackTree, ht, fill_fillFree]
    have hfilt : (Finset.univ.filter fun x : BitString m =>
        parity m x = false ∧ ρ.Agrees x ∧ P x) =
      Finset.univ.filter fun x : BitString m =>
        (BitString.weight x + 0) % 2 = 0 ∧ ρ.Agrees x ∧ P x := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpar_iff]
    dsimp only [subWin₁]
    rw [hfilt, card_filter_evenWeight_agrees_eq ρ e 0 P]
    have hP_eq : (Finset.univ.filter fun z : BitString m₁ =>
        (BitString.weight z + (Wρ + 0)) % 2 = 0 ∧ P (fillFree ρ e z)) =
      Finset.univ.filter fun z : BitString m₁ =>
        (BitString.weight z + Wρ) % 2 = 0 ∧
        parity n (C.eval Unbounded.interpretation (fillFree ρ e z)) =
          decide (((BitString.weight z + Wρ) / 2) % 2 = 1) := by
      ext z
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, add_zero, weight_fillFree ρ e z,
        Wρ]
    rw [hP_eq]
    exact stageTwo_shallow_subcube_bound hB hK hBK Wρ
      (fun z => C.eval Unbounded.interpretation (fillFree ρ e z)) htrees
  have havg_eq : ∑ ρ ∈ R, subWin₁ ρ = (R.card : ℝ) * avg := by
    dsimp only [subWin₁, avg]
    rw [← Finset.sum_div]
    have hR : (2 ^ (m - 1) : ℝ) * (∑ ρ ∈ R, ((Finset.univ.filter fun x : BitString m =>
        parity m x = false ∧ ρ.Agrees x ∧ P x).card : ℝ)) =
      (2 ^ (m₁ - 1) : ℝ) * (R.card : ℝ) *
        ((Finset.univ.filter fun x : BitString m => parity m x = false ∧ P x).card : ℝ) := by
      exact_mod_cast stageOne_sum_eq hm₁_pos hm₁_le P
    have h1 : (2 ^ (m - 1) : ℝ) ≠ 0 := by positivity
    have h2 : (2 ^ (m₁ - 1) : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
    linarith
  have hdiv := avg_le_bad_ratio_add_of_sum_eq hR_pos (Finset.filter_subset _ _) (by positivity)
    havg_eq hsubWin₁_le_one hgood₁
  dsimp only [avg, bound] at hdiv
  linarith

end Cslib.Quantum
