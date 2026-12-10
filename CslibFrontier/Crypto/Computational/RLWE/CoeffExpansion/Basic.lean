/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Eval

/-!
# Oblivious RLWE Coefficient Expansion over `Negacyclic (ZMod Q) (2 ^ m')`

Formalizes the Angel–Chen–Laine–Setty (SealPIR) oblivious coefficient expansion algorithm over the
negacyclic ring `R_Q = ℤ_Q[X] / (X^{2^{m'}} + 1)`, stacked on
`CslibFrontier.Crypto.Computational.RLWE.Automorphism`, `KeySwitch`, and `BFV`:

1. **Expansion keys and shifted half-trace identities** (`stepAutomorph`, `ExpandKey`,
   `IsExpandKey`, `queryScale`, `halfTrace_sub_cancel_of_support`,
   `coeffs_negacyclicMonomial_two_mul_sub_mul`, `coeffs_negacyclicMonomial_mul_halfTrace_sub`):
   bundles the `m` unscaled BFV Galois key-switching keys for `τ_{2^{m'} / 2^r + 1}` (`r : Fin m`)
   and proves that subtracting `τ_{2^{m'} / 2^r + 1}(p)` and multiplying by `X^{2 * 2^{m'} - 2^r}`
   shifts surviving odd-parity multiples of `2^r` down by `2^r` without sign flip.
2. **Single-level butterfly step (`StepOut`, `expandStep`, `expandStep_phase_and_noise_le`)**:
   computes `ct_even := ct + τ_{k_r}(ct)` and `ct_odd := X^{2 * 2^{m'} - 2^r} * (ct - τ_{k_r}(ct))`
   via `Cslib.Crypto.RLWE.automorphKeySwitch` and `Ciphertext.mulConst`, preserving support on
   multiples of `2^{r + 1}`, doubling surviving coefficients, and bounding output noise by
   `2 * B_in + ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk`.
3. **Full `m`-level binary expansion tree (`ExpandTree`, `expandBuild`, `expandWithCount`,
   `expand`)**: unpacks a compressed query ciphertext with phase
   `((2^m : ZMod Q)⁻¹ * Δ_q) • s + castPoly e_0` (`s` supported on indices `< 2^m`) into `2^m`
   constant-slot BFV ciphertexts with exact phase `Δ_q • algebraMap (s.coeffs j) + castPoly ϵ_j`,
   `ℓ_∞` noise bound `2^m * B_0 + (2^m - 1) * (ℓ * 2^{m'} * (2^b - 1) * B_ksk)`
   (`expandBuild_phase_and_noise_le`, `expand_phase_and_noise_le`), exact BFV decryption
   (`expand_bfv_decrypt_eq`), and exact `2^m - 1` `automorphKeySwitch` calls
   (`expandWithCount_fst_eq`, `expandBuild_internalNodes`, `expand_keySwitch_count_eq`).

## Scope

All results in this module are deterministic algebraic phase identities, exact key-switch counts,
and worst-case `ℓ_∞` noise bounds over `Negacyclic (ZMod Q) (2 ^ m')`; probability laws and
indistinguishability reductions live in
`CslibFrontier.Crypto.Computational.RLWE.CoeffExpansion.Security`. Primary paper PDFs were not
locally inspected for internal theorem or section locators.

## Main definitions

* `Cslib.Crypto.RLWE.CoeffExpansion.ExpandKey`, `Cslib.Crypto.RLWE.CoeffExpansion.IsExpandKey`:
  bundle of `m` Galois key-switching keys for `τ_{2^{m'} / 2^r + 1}` and its unscaled BFV validity
  predicate.
* `Cslib.Crypto.RLWE.CoeffExpansion.queryScale`: pre-scaling factor `(2^m : ZMod Q)⁻¹ * Δ_q`.
* `Cslib.Crypto.RLWE.CoeffExpansion.StepOut`, `Cslib.Crypto.RLWE.CoeffExpansion.expandStep`:
  single-level butterfly step output and operation.
* `Cslib.Crypto.RLWE.CoeffExpansion.ExpandTree`, `Cslib.Crypto.RLWE.CoeffExpansion.ExpandTree.eval`,
  `Cslib.Crypto.RLWE.CoeffExpansion.ExpandTree.internalNodes`,
  `Cslib.Crypto.RLWE.CoeffExpansion.expandBuild`,
  `Cslib.Crypto.RLWE.CoeffExpansion.expandWithCount`, `Cslib.Crypto.RLWE.CoeffExpansion.expand`:
  `m`-level binary expansion tree, instrumented key-switch counter, and full expansion algorithm.

## Main results

* `Cslib.Crypto.RLWE.CoeffExpansion.halfTrace_sub_cancel_of_support`,
  `Cslib.Crypto.RLWE.CoeffExpansion.coeffs_negacyclicMonomial_two_mul_sub_mul`,
  `Cslib.Crypto.RLWE.CoeffExpansion.coeffs_negacyclicMonomial_mul_halfTrace_sub`: shifted
  half-trace difference identities.
* `Cslib.Crypto.RLWE.CoeffExpansion.expandStep_phase_and_noise_le`: single-level phase, support,
  and sharp `ℓ_∞` noise bound.
* `Cslib.Crypto.RLWE.CoeffExpansion.expandWithCount_fst_eq`,
  `Cslib.Crypto.RLWE.CoeffExpansion.expandBuild_internalNodes`,
  `Cslib.Crypto.RLWE.CoeffExpansion.expand_keySwitch_count_eq`: exact `2^m - 1`
  `automorphKeySwitch` call count.
* `Cslib.Crypto.RLWE.CoeffExpansion.expandBuild_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.CoeffExpansion.expand_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.CoeffExpansion.expand_bfv_decrypt_eq`: full `m`-level expansion phase, sharp
  `ℓ_∞` noise bound, and BFV constant-slot decryption correctness.

## References

Background references for oblivious RLWE coefficient expansion and BFV encryption (primary PDFs
were not locally inspected for internal theorem/section locators):

* [S. Angel, H. Chen, K. Laine, and S. Setty, *PIR with Compressed Queries and Amortized Query
  Processing*][AngelChenLaineSetty2018], IEEE S&P 2018, pp. 962–979.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
-/

public section

namespace Cslib.Crypto.RLWE.CoeffExpansion

open Cslib Cslib.Crypto.RLWE

/-! ### Expansion Keys, Pre-Scaling, and Shifted Half-Trace Identities -/

/-- `m` RLWE Galois automorphism key-switching keys for coefficient expansion from `2^m` packed
coefficients inside ring degree `2^{m'}`. -/
@[ext]
structure ExpandKey (m m' Q ℓ : ℕ) where
  /-- Automorphism key-switching key for `τ_{2^{m'} / 2^r + 1}` at level `r : Fin m`. -/
  keys : Fin m → KeySwitchKey (2 ^ m') Q ℓ

/-- The level-`r` Galois automorphism `τ_{2^{m'} / 2^r + 1}` on `Negacyclic R (2 ^ m')`. -/
@[expose] def stepAutomorph {R : Type*} [CommRing R] {m m' : ℕ} (hm : m ≤ m') (r : Fin m) :
    Negacyclic R (2 ^ m') →+* Negacyclic R (2 ^ m') :=
  galoisAutomorph (2 ^ m' / 2 ^ r.val + 1) (odd_two_pow_div_add_one (Nat.lt_of_lt_of_le r.isLt hm))

/-- Validity predicate for an expansion key `ksks` under secret `z`: for each level `r : Fin m`,
`ksks.keys r` is an unscaled BFV key-switching key for `τ_{2^{m'} / 2^r + 1}(z) → z` with integer
noise bounded by `B_ksk` in `ℓ_∞` norm. -/
@[expose] def IsExpandKey {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (z : Negacyclic (ZMod Q) (2 ^ m')) (ksks : ExpandKey m m' Q ℓ) (B_ksk : ℕ) : Prop :=
  ∀ r : Fin m, ∃ e_int : Fin ℓ → Negacyclic ℤ (2 ^ m'),
    BFV.IsKSK b z (stepAutomorph hm r z) (ksks.keys r) e_int ∧
    ∀ (j : Fin ℓ) (i : Fin (2 ^ m')), |(e_int j).coeffs i| ≤ B_ksk

/-- Pre-scaling factor `(2^m : ZMod Q)⁻¹ * Δ_q` compensating the `2^m` blowup of `m`-level
coefficient expansion. -/
@[expose] def queryScale (q Q m : ℕ) : ZMod Q :=
  (2 ^ m : ZMod Q)⁻¹ * (BFV.delta Q q : ZMod Q)

/-- In `ZMod Q` with `Odd Q`, `(2 ^ m : ZMod Q) * (2 ^ m : ZMod Q)⁻¹ = 1`. -/
private theorem two_pow_mul_inv_eq_one_of_odd {Q : ℕ} (hQ : Odd Q) (m : ℕ) :
    (2 ^ m : ZMod Q) * (2 ^ m : ZMod Q)⁻¹ = 1 := by
  have hcop : Nat.Coprime (2 ^ m) Q := ((Nat.coprime_two_right.mpr hQ).pow_right m).symm
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one (2 ^ m) hcop

/-- Half-trace difference cancellation when `p` is supported on multiples of `2^r`:
`p - τ_{2^m / 2^r + 1}(p)` doubles coefficients with `2^r ∣ i` and `2^{r+1} ∤ i`, and annihilates
all others. -/
theorem halfTrace_sub_cancel_of_support {R : Type*} [CommRing R] {m r : ℕ} (hr : r < m)
    (p : Negacyclic R (2 ^ m))
    (hsupp : ∀ j : Fin (2 ^ m), ¬ 2 ^ r ∣ j.val → p.coeffs j = 0) (i : Fin (2 ^ m)) :
    (p - galoisAutomorph (2 ^ m / 2 ^ r + 1) (odd_two_pow_div_add_one hr) p).coeffs i =
      if 2 ^ r ∣ i.val ∧ ¬ 2 ^ (r + 1) ∣ i.val then 2 * p.coeffs i else 0 := by
  have hadd := halfTrace_cancel_of_support hr p hsupp i
  have hsub : (p - galoisAutomorph (2 ^ m / 2 ^ r + 1) (odd_two_pow_div_add_one hr) p).coeffs i =
      2 * p.coeffs i -
        (p + galoisAutomorph (2 ^ m / 2 ^ r + 1) (odd_two_pow_div_add_one hr) p).coeffs i := by
    simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Pi.sub_apply, Pi.add_apply]
    ring
  rw [hsub, hadd]
  by_cases hr1 : 2 ^ r ∣ i.val
  · by_cases hr2 : 2 ^ (r + 1) ∣ i.val <;> simp [hr1, hr2]
  · have hnot : ¬ 2 ^ (r + 1) ∣ i.val := fun h =>
      hr1 (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ r)) h)
    simp [hr1, hnot, hsupp i hr1]

/-- Coefficient formula for shifting a negacyclic polynomial down by `X^{2d - s}` (`s ≤ d`):
moves coefficient `i + s` to index `i` without sign change when `i + s < d`, and negates the
wrapped tail coefficient `i + s - d` otherwise. -/
theorem coeffs_negacyclicMonomial_two_mul_sub_mul {R : Type*} [CommRing R] {d s : ℕ}
    (hsd : s ≤ d) (q : Negacyclic R d) (i : Fin d) :
    (negacyclicMonomial (2 * d - s) * q).coeffs i =
      if h : i.val + s < d then
        q.coeffs ⟨i.val + s, h⟩
      else
        -q.coeffs ⟨i.val + s - d, by omega⟩ := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  by_cases hs0 : s = 0
  · subst hs0
    have h2d : negacyclicMonomial (R := R) (d := d) (2 * d - 0) = 1 := by
      ext j
      simp only [Nat.sub_zero, coeffs_negacyclicMonomial, Nat.mul_mod_left,
        Nat.mul_div_left 2 hd, neg_sq, one_pow, Negacyclic.coeffs_one]
      by_cases hj : j.val = 0 <;> simp [hj, eq_comm]
    rw [h2d, one_mul, dite_eq_left (by omega : i.val + 0 < d)]
    rfl
  · by_cases hsd' : s = d
    · have h2dd : 2 * d - s = d := by omega
      have hds : negacyclicMonomial (R := R) (d := d) (2 * d - s) = -1 := by
        ext j
        simp only [h2dd, coeffs_negacyclicMonomial, Nat.mod_self,
          Nat.div_self hd, pow_one, Negacyclic.coeffs_neg]
        by_cases hj : j.val = 0 <;> simp [hj, eq_comm]
      rw [hds, neg_one_mul, dite_eq_right (by omega : ¬ (i.val + s < d)), Negacyclic.coeffs_neg,
        Pi.neg_apply]
      exact congrArg (fun x => -q.coeffs x) (Fin.ext (by dsimp only; omega))
    · have hs0_pos : 0 < s := Nat.pos_of_ne_zero hs0
      have hsd_lt : s < d := lt_of_le_of_ne hsd hsd'
      have hmod : (2 * d - s) % d = d - s := by
        rw [show 2 * d - s = d + (d - s) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (2 * d - s) / d = 1 := by
        rw [show 2 * d - s = d + (d - s) by omega, Nat.add_div_left _ (by omega),
          Nat.div_eq_of_lt (by omega)]
      let j₀ : Fin d := ⟨d - s, by omega⟩
      rw [mul_comm, Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single j₀]
      · simp only [coeffs_negacyclicMonomial, hmod, hdiv, j₀, ↓reduceIte, pow_one, rotMatrix,
          Matrix.of_apply]
        by_cases hlt : i.val + s < d
        · have hnot : ¬ (d - s ≤ i.val) := by omega
          rw [dite_eq_right hnot, dite_eq_left hlt, neg_mul_neg, mul_one]
          exact congrArg q.coeffs (Fin.ext (by dsimp only; omega))
        · have hle : d - s ≤ i.val := by omega
          rw [dite_eq_left hle, dite_eq_right hlt, mul_neg_one]
          exact congrArg (fun x => -q.coeffs x) (Fin.ext (by dsimp only; omega))
      · intro j _ hj
        have hne : d - s ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp [coeffs_negacyclicMonomial, hmod, hne]
      · intro hj
        exact absurd (Finset.mem_univ j₀) hj

/-- Shifted half-trace difference: multiplying `p - τ_{2^{m'} / 2^r + 1}(p)` by
`X^{2 * 2^{m'} - 2^r}` moves surviving coefficients from `i + 2^r` down to `i` (with
`2^{r + 1} ∣ i`) without sign flip. -/
theorem coeffs_negacyclicMonomial_mul_halfTrace_sub {R : Type*} [CommRing R] {m' r : ℕ}
    (hr : r < m') (p : Negacyclic R (2 ^ m'))
    (hsupp : ∀ j : Fin (2 ^ m'), ¬ 2 ^ r ∣ j.val → p.coeffs j = 0) (i : Fin (2 ^ m')) :
    (negacyclicMonomial (2 * 2 ^ m' - 2 ^ r) *
        (p - galoisAutomorph (2 ^ m' / 2 ^ r + 1) (odd_two_pow_div_add_one hr) p)).coeffs i =
      if h : 2 ^ (r + 1) ∣ i.val ∧ i.val + 2 ^ r < 2 ^ m' then
        2 * p.coeffs ⟨i.val + 2 ^ r, h.2⟩
      else 0 := by
  have h2r_lt : 2 ^ r < 2 ^ m' := Nat.pow_lt_pow_right (by decide) hr
  rw [coeffs_negacyclicMonomial_two_mul_sub_mul h2r_lt.le]
  by_cases hlt : i.val + 2 ^ r < 2 ^ m'
  · rw [dite_eq_left hlt, halfTrace_sub_cancel_of_support hr p hsupp]
    have hiff : (2 ^ r ∣ i.val + 2 ^ r ∧ ¬ 2 ^ (r + 1) ∣ i.val + 2 ^ r) ↔ 2 ^ (r + 1) ∣ i.val := by
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨t, ht⟩ := (Nat.dvd_add_self_right.mp h1)
        have ht_even : 2 ∣ t := by
          by_contra hodd
          apply h2
          have ht1 : t + 1 = 2 * ((t + 1) / 2) := by omega
          refine ⟨(t + 1) / 2, ?_⟩
          rw [ht, pow_succ, mul_assoc, ← ht1]
          ring
        obtain ⟨u, rfl⟩ := ht_even
        exact ⟨u, by rw [ht, pow_succ]; ring⟩
      · intro h2
        refine ⟨dvd_add (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ r)) h2) dvd_rfl, fun h3 => ?_⟩
        have hdvd : 2 ^ (r + 1) ∣ 2 ^ r := by
          have := Nat.dvd_sub h3 h2
          rwa [Nat.add_sub_cancel_left] at this
        have hle := Nat.le_of_dvd (Nat.two_pow_pos r) hdvd
        rw [pow_succ] at hle
        omega
    by_cases h2 : 2 ^ (r + 1) ∣ i.val
    · rw [ite_eq_left (hiff.mpr h2), dite_eq_left ⟨h2, hlt⟩]
    · rw [ite_eq_right (mt hiff.mp h2), dite_eq_right (fun h => h2 h.1)]
  · rw [dite_eq_right hlt, dite_eq_right (fun h => hlt h.2),
      halfTrace_sub_cancel_of_support hr p hsupp]
    have hnot : ¬ (2 ^ r ∣ i.val + 2 ^ r - 2 ^ m' ∧ ¬ 2 ^ (r + 1) ∣ i.val + 2 ^ r - 2 ^ m') := by
      rintro ⟨h1, h2⟩
      have hsmall : i.val + 2 ^ r - 2 ^ m' < 2 ^ r := by omega
      have hzero : i.val + 2 ^ r - 2 ^ m' = 0 := Nat.eq_zero_of_dvd_of_lt h1 hsmall
      exact h2 (hzero ▸ dvd_zero _)
    rw [ite_eq_right hnot, neg_zero]

/-! ### Single-Level Butterfly Step `expandStep` -/

/-- Output pair `(even, odd)` of a single coefficient-expansion butterfly step. -/
@[ext]
structure StepOut (d Q : ℕ) where
  /-- Even-branch ciphertext `ct + τ_{k_r}(ct)`. -/
  even : Ciphertext d Q
  /-- Odd-branch ciphertext `X^{2d - 2^r} * (ct - τ_{k_r}(ct))`. -/
  odd : Ciphertext d Q

/-- Single oblivious coefficient-expansion step at level `r : Fin m`: performs one automorphism
key switch `ct_rot := τ_{2^{m'} / 2^r + 1}(ct)` and returns `even := ct + ct_rot` and
`odd := X^{2 * 2^{m'} - 2^r} * (ct - ct_rot)`. -/
@[expose] def expandStep {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ) (r : Fin m)
    (ksk_r : KeySwitchKey (2 ^ m') Q ℓ) (ct : Ciphertext (2 ^ m') Q) :
    StepOut (2 ^ m') Q :=
  let hk := odd_two_pow_div_add_one (Nat.lt_of_lt_of_le r.isLt hm)
  let ct_rot := automorphKeySwitch b ℓ (2 ^ m' / 2 ^ r.val + 1) hk ksk_r ct
  { even := ct + ct_rot
    odd := (ct - ct_rot).mulConst (negacyclicMonomial (2 * 2 ^ m' - 2 ^ r.val)) }

/-- Phase, support, and sharp `ℓ_∞` noise bound for `expandStep`: if `ct` has phase
`p + castPoly e_in` with `‖e_in‖_∞ ≤ B_in` and `p` supported on multiples of `2^r`, then both
output branches have phases supported on multiples of `2^{r + 1}` with surviving coefficients
doubled and output noise bounded by `2 * B_in + ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk`. -/
theorem expandStep_phase_and_noise_le {m m' Q ℓ B_ksk B_in : ℕ}
    (hm : m ≤ m') [NeZero Q] (b : ℕ) (hQ : Q ≤ 2 ^ (ℓ * b)) (r : Fin m)
    (z : Negacyclic (ZMod Q) (2 ^ m')) (ksk_r : KeySwitchKey (2 ^ m') Q ℓ)
    (e_ksk : Fin ℓ → Negacyclic ℤ (2 ^ m'))
    (hksk : BFV.IsKSK b z (stepAutomorph hm r z) ksk_r e_ksk)
    (he_ksk : ∀ j i, |(e_ksk j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m') Q) (p : Negacyclic (ZMod Q) (2 ^ m')) (e_in : Negacyclic ℤ (2 ^ m'))
    (hph : ct.phase z = p + castPoly e_in)
    (hsupp : ∀ j : Fin (2 ^ m'), ¬ 2 ^ r.val ∣ j.val → p.coeffs j = 0)
    (he_in : ∀ i : Fin (2 ^ m'), |e_in.coeffs i| ≤ B_in) :
    let hk := odd_two_pow_div_add_one (Nat.lt_of_lt_of_le r.isLt hm)
    let k_r := 2 ^ m' / 2 ^ r.val + 1
    let step := expandStep hm b r ksk_r ct
    let p_even := p + galoisAutomorph k_r hk p
    let p_odd := negacyclicMonomial (2 * 2 ^ m' - 2 ^ r.val) * (p - galoisAutomorph k_r hk p)
    ∃ e_even e_odd : Negacyclic ℤ (2 ^ m'),
      step.even.phase z = p_even + castPoly e_even ∧
      step.odd.phase z = p_odd + castPoly e_odd ∧
      (∀ i : Fin (2 ^ m'), ¬ 2 ^ (r.val + 1) ∣ i.val →
        p_even.coeffs i = 0 ∧ p_odd.coeffs i = 0) ∧
      (∀ i : Fin (2 ^ m'),
        p_even.coeffs i = if 2 ^ (r.val + 1) ∣ i.val then 2 * p.coeffs i else 0) ∧
      (∀ i : Fin (2 ^ m'),
        p_odd.coeffs i =
          if h : 2 ^ (r.val + 1) ∣ i.val ∧ i.val + 2 ^ r.val < 2 ^ m' then
            2 * p.coeffs ⟨i.val + 2 ^ r.val, h.2⟩
          else 0) ∧
      (∀ i : Fin (2 ^ m'),
        |e_even.coeffs i| ≤ (2 * B_in + ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk : ℕ)) ∧
      (∀ i : Fin (2 ^ m'),
        |e_odd.coeffs i| ≤ (2 * B_in + ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk : ℕ)) := by
  dsimp only
  have hrm' : r.val < m' := Nat.lt_of_lt_of_le r.isLt hm
  let k_r := 2 ^ m' / 2 ^ r.val + 1
  have hk : Odd k_r := odd_two_pow_div_add_one hrm'
  have hcop : Nat.Coprime k_r (2 ^ m') := (Nat.coprime_two_right.mpr hk).pow_right m'
  obtain ⟨hks_ph, hks_bd⟩ := phase_automorphKeySwitch_noise_le b ℓ B_ksk hQ k_r hk z ksk_r e_ksk
    hksk he_ksk ct
  let e_ks := polyDecomp b ℓ (galoisAutomorph k_r hk ct.mask) ⬝ᵥ e_ksk
  let e_even := e_in + galoisAutomorph k_r hk e_in - e_ks
  let e_odd := negacyclicMonomial (2 * 2 ^ m' - 2 ^ r.val) *
    (e_in - galoisAutomorph k_r hk e_in + e_ks)
  refine ⟨e_even, e_odd, ?_, ?_, ?_, fun i => halfTrace_cancel_of_support hrm' p hsupp i,
    fun i => coeffs_negacyclicMonomial_mul_halfTrace_sub hrm' p hsupp i, ?_, ?_⟩
  · rw [expandStep, Ciphertext.phase_add, hks_ph, hph, map_add,
      ← mapPoly_galoisAutomorph (Int.castRingHom (ZMod Q))]
    simp only [e_even, map_sub, map_add]
    ring
  · rw [expandStep, Ciphertext.phase_mulConst, Ciphertext.phase_sub, hks_ph, hph, map_add,
      ← mapPoly_galoisAutomorph (Int.castRingHom (ZMod Q))]
    have hmon : negacyclicMonomial (R := ZMod Q) (d := 2 ^ m') (2 * 2 ^ m' - 2 ^ r.val) =
        castPoly (negacyclicMonomial (R := ℤ) (d := 2 ^ m') (2 * 2 ^ m' - 2 ^ r.val)) :=
      (mapPoly_negacyclicMonomial (Int.castRingHom (ZMod Q)) _).symm
    simp only [e_odd, map_mul, map_add, map_sub]
    rw [← hmon]
    ring
  · intro i hi
    exact ⟨by rw [halfTrace_cancel_of_support hrm' p hsupp i, ite_eq_right hi],
      by rw [coeffs_negacyclicMonomial_mul_halfTrace_sub hrm' p hsupp i,
        dite_eq_right (fun h => hi h.1)]⟩
  · intro i
    have htri1 := abs_sub (e_in.coeffs i + (galoisAutomorph k_r hk e_in).coeffs i) (e_ks.coeffs i)
    have htri2 := abs_add_le (e_in.coeffs i) ((galoisAutomorph k_r hk e_in).coeffs i)
    have htau := abs_galoisAutomorph_le hk hcop he_in i
    have h1 := he_in i
    have h2 := hks_bd i
    simp only [e_even, Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Pi.sub_apply, Pi.add_apply]
    push_cast at h1 htau h2 ⊢
    linarith
  · intro i
    refine abs_negacyclicMonomial_mul_le (2 * 2 ^ m' - 2 ^ r.val) (fun j => ?_) i
    have htri1 := abs_add_le
      (e_in.coeffs j - (galoisAutomorph k_r hk e_in).coeffs j) (e_ks.coeffs j)
    have htri2 := abs_sub (e_in.coeffs j) ((galoisAutomorph k_r hk e_in).coeffs j)
    have htau := abs_galoisAutomorph_le hk hcop he_in j
    have h1 := he_in j
    have h2 := hks_bd j
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Pi.add_apply, Pi.sub_apply]
    push_cast at h1 htau h2 ⊢
    linarith

/-! ### Full `m`-Level Binary Expansion Tree and Exact Noise & Count Theorems -/

/-- Binary tree of depth `k` storing the `2^k` ciphertexts produced by `k` levels of `expandStep`,
sharing each internal `automorphKeySwitch` call across both child subtrees. -/
inductive ExpandTree (d' Q : ℕ) : ℕ → Type where
  /-- Leaf storing a single output ciphertext at depth `0`. -/
  | leaf (ct : Ciphertext d' Q) : ExpandTree d' Q 0
  /-- Internal node splitting into even (`left`) and odd (`right`) child subtrees. -/
  | node {k : ℕ} (left right : ExpandTree d' Q k) : ExpandTree d' Q (k + 1)

/-- Evaluate a leaf ciphertext at index `j : Fin (2 ^ k)` by traversing `k` LSB-first bits. -/
@[expose] def ExpandTree.eval {d' Q : ℕ} :
    {k : ℕ} → ExpandTree d' Q k → Fin (2 ^ k) → Ciphertext d' Q
  | 0, .leaf ct, _ => ct
  | k + 1, .node left right, j =>
    let j' : Fin (2 ^ k) := ⟨j.val / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact j.isLt)⟩
    if j.val % 2 = 0 then left.eval j' else right.eval j'

/-- Number of internal nodes (hence `automorphKeySwitch` calls) in an `ExpandTree`. -/
@[expose] def ExpandTree.internalNodes {d' Q : ℕ} :
    {k : ℕ} → ExpandTree d' Q k → ℕ
  | 0, .leaf _ => 0
  | _ + 1, .node left right => 1 + left.internalNodes + right.internalNodes

/-- Build the `k`-level coefficient expansion tree from ciphertext `ct`, performing levels
`r = m - k` down to `m - 1`. -/
@[expose] def expandBuild {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (ksks : ExpandKey m m' Q ℓ) :
    (k : ℕ) → (hk : k ≤ m) → Ciphertext (2 ^ m') Q → ExpandTree (2 ^ m') Q k
  | 0, _, ct => .leaf ct
  | k + 1, hk, ct =>
    let r : Fin m := ⟨m - (k + 1), by omega⟩
    let step := expandStep hm b r (ksks.keys r) ct
    .node
      (expandBuild hm b ksks k (by omega) step.even)
      (expandBuild hm b ksks k (by omega) step.odd)

/-- Instrumented coefficient expansion returning both the `k`-level expansion tree and the exact
number of `automorphKeySwitch` calls executed during construction. -/
@[expose] def expandWithCount {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (ksks : ExpandKey m m' Q ℓ) :
    (k : ℕ) → (hk : k ≤ m) → Ciphertext (2 ^ m') Q → ExpandTree (2 ^ m') Q k × ℕ
  | 0, _, ct => (.leaf ct, 0)
  | k + 1, hk, ct =>
    let r : Fin m := ⟨m - (k + 1), by omega⟩
    let step := expandStep hm b r (ksks.keys r) ct
    let resL := expandWithCount hm b ksks k (by omega) step.even
    let resR := expandWithCount hm b ksks k (by omega) step.odd
    (.node resL.1 resR.1, 1 + resL.2 + resR.2)

/-- Full `m`-level oblivious coefficient expansion: unpacks a single packed ciphertext
`ct : Ciphertext (2 ^ m') Q` into `2 ^ m` constant-slot ciphertexts
`Fin (2 ^ m) → Ciphertext (2 ^ m') Q` using `2 ^ m - 1` automorphism key switches. -/
@[expose] def expand {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (ksks : ExpandKey m m' Q ℓ) (ct : Ciphertext (2 ^ m') Q) :
    Fin (2 ^ m) → Ciphertext (2 ^ m') Q :=
  (expandBuild hm b ksks m le_rfl ct).eval

/-- The tree returned by `expandWithCount` coincides identically with `expandBuild`. -/
theorem expandWithCount_fst_eq {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (ksks : ExpandKey m m' Q ℓ) (k : ℕ) (hk : k ≤ m) (ct : Ciphertext (2 ^ m') Q) :
    (expandWithCount hm b ksks k hk ct).1 = expandBuild hm b ksks k hk ct := by
  induction k generalizing ct with
  | zero => rfl
  | succ k ih =>
    simp only [expandWithCount, expandBuild]
    congr 1 <;> exact ih _ _

/-- Every `k`-level `expandBuild` tree has exactly `2 ^ k - 1` internal nodes. -/
theorem expandBuild_internalNodes {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (ksks : ExpandKey m m' Q ℓ) (k : ℕ) (hk : k ≤ m) (ct : Ciphertext (2 ^ m') Q) :
    (expandBuild hm b ksks k hk ct).internalNodes = 2 ^ k - 1 := by
  induction k generalizing ct with
  | zero => rfl
  | succ k ih =>
    simp only [expandBuild, ExpandTree.internalNodes]
    rw [ih (by omega), ih (by omega)]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ']
    omega

/-- Exact key-switch count: `expand` performs `2 ^ m - 1` `automorphKeySwitch` calls across the
full `m`-level binary expansion tree. -/
theorem expand_keySwitch_count_eq {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (ksks : ExpandKey m m' Q ℓ) (ct : Ciphertext (2 ^ m') Q) :
    (expandWithCount hm b ksks m le_rfl ct).2 = 2 ^ m - 1 ∧
      (expandBuild hm b ksks m le_rfl ct).internalNodes = 2 ^ m - 1 := by
  have heq : ∀ (k : ℕ) (hk : k ≤ m) (ct' : Ciphertext (2 ^ m') Q),
      (expandWithCount hm b ksks k hk ct').2 = (expandBuild hm b ksks k hk ct').internalNodes := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro hk ct'
      simp only [expandWithCount, expandBuild, ExpandTree.internalNodes]
      rw [ih (by omega), ih (by omega)]
  exact ⟨(heq m le_rfl ct).trans (expandBuild_internalNodes hm b ksks m le_rfl ct),
    expandBuild_internalNodes hm b ksks m le_rfl ct⟩

private theorem expandStep_branch_phase_and_noise_le {m m' Q ℓ B_ksk B_in : ℕ}
    (hm : m ≤ m') [NeZero Q] (b : ℕ) (hQ : Q ≤ 2 ^ (ℓ * b)) (r : Fin m)
    (z : Negacyclic (ZMod Q) (2 ^ m')) (ksk_r : KeySwitchKey (2 ^ m') Q ℓ)
    (e_ksk : Fin ℓ → Negacyclic ℤ (2 ^ m'))
    (hksk : BFV.IsKSK b z (stepAutomorph hm r z) ksk_r e_ksk)
    (he_ksk : ∀ j i, |(e_ksk j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m') Q) (p : Negacyclic (ZMod Q) (2 ^ m')) (e_in : Negacyclic ℤ (2 ^ m'))
    (hph : ct.phase z = p + castPoly e_in)
    (hsupp : ∀ j : Fin (2 ^ m'), ¬ 2 ^ r.val ∣ j.val → p.coeffs j = 0)
    (hhi : ∀ j : Fin (2 ^ m'), 2 ^ m ≤ j.val → p.coeffs j = 0)
    (he_in : ∀ i : Fin (2 ^ m'), |e_in.coeffs i| ≤ B_in) (odd : Bool) :
    let step := expandStep hm b r ksk_r ct
    ∃ (p' : Negacyclic (ZMod Q) (2 ^ m')) (e' : Negacyclic ℤ (2 ^ m')),
      (if odd then step.odd else step.even).phase z = p' + castPoly e' ∧
      (∀ i : Fin (2 ^ m'), ¬ 2 ^ (r.val + 1) ∣ i.val → p'.coeffs i = 0) ∧
      (∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → p'.coeffs i = 0) ∧
      (∀ (i : Fin (2 ^ m')) (h : 2 ^ (r.val + 1) ∣ i.val ∧ i.val + odd.toNat * 2 ^ r.val < 2 ^ m'),
        p'.coeffs i = 2 * p.coeffs ⟨i.val + odd.toNat * 2 ^ r.val, h.2⟩) ∧
      (∀ i : Fin (2 ^ m'),
        |e'.coeffs i| ≤ (2 * B_in + ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk : ℕ)) := by
  dsimp only
  obtain ⟨e_e, e_o, hph_e, hph_o, hsupp_out, hce, hco, hbd_e, hbd_o⟩ :=
    expandStep_phase_and_noise_le hm b hQ r z ksk_r e_ksk hksk he_ksk ct p e_in hph hsupp he_in
  cases odd
  · refine ⟨_, e_e, hph_e, fun i hi => (hsupp_out i hi).1, fun i him => ?_, fun i h => ?_, hbd_e⟩
    · rw [hce i]
      split_ifs <;> simp [hhi i him]
    · rw [hce i, ite_eq_left h.1]
      exact congrArg (fun x => 2 * p.coeffs x) (Fin.ext (by simp))
  · refine ⟨_, e_o, hph_o, fun i hi => (hsupp_out i hi).2, fun i him => ?_, fun i h => ?_, hbd_o⟩
    · rw [hco i]
      split_ifs with hc
      · rw [hhi ⟨i.val + 2 ^ r.val, hc.2⟩ (by dsimp only; omega), mul_zero]
      · rfl
    · have h' : 2 ^ (r.val + 1) ∣ i.val ∧ i.val + 2 ^ r.val < 2 ^ m' := by
        simpa using h
      rw [hco i, dite_eq_left h']
      exact congrArg (fun x => 2 * p.coeffs x) (Fin.ext (by simp))

/-- Level-`k` inductive phase and sharp `ℓ_∞` noise bound for `expandBuild`: if `ct` has phase
`p + castPoly e_in` with `p` supported on multiples of `2 ^ (m - k)` below `2 ^ m` and
`‖e_in‖_∞ ≤ B_in`, then leaf `j : Fin (2 ^ k)` has constant-slot phase
`(2 ^ k) • algebraMap (p.coeffs (j * 2 ^ (m - k))) + castPoly ϵ` with
`‖ϵ‖_∞ ≤ 2 ^ k * B_in + (2 ^ k - 1) * (ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk)`. -/
theorem expandBuild_phase_and_noise_le {m m' Q ℓ B_ksk : ℕ}
    (hm : m ≤ m') [NeZero Q] (b : ℕ) (hQ : Q ≤ 2 ^ (ℓ * b))
    (z : Negacyclic (ZMod Q) (2 ^ m')) (ksks : ExpandKey m m' Q ℓ)
    (hksk : IsExpandKey hm b z ksks B_ksk) :
    ∀ (k : ℕ) (hk : k ≤ m) (B_in : ℕ) (ct : Ciphertext (2 ^ m') Q)
      (p : Negacyclic (ZMod Q) (2 ^ m')) (e_in : Negacyclic ℤ (2 ^ m')),
      ct.phase z = p + castPoly e_in →
      (∀ i : Fin (2 ^ m'), ¬ 2 ^ (m - k) ∣ i.val → p.coeffs i = 0) →
      (∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → p.coeffs i = 0) →
      (∀ i : Fin (2 ^ m'), |e_in.coeffs i| ≤ B_in) →
      ∀ j : Fin (2 ^ k),
        ∃ ϵ : Negacyclic ℤ (2 ^ m'),
          ((expandBuild hm b ksks k hk ct).eval j).phase z =
            (2 ^ k : ZMod Q) • algebraMap (ZMod Q) (Negacyclic (ZMod Q) (2 ^ m'))
              (p.coeffs ⟨j.val * 2 ^ (m - k), by
                have hmul : j.val * 2 ^ (m - k) < 2 ^ k * 2 ^ (m - k) :=
                  Nat.mul_lt_mul_of_pos_right j.isLt (Nat.two_pow_pos _)
                rw [← pow_add, show k + (m - k) = m by omega] at hmul
                exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide) hm)⟩) +
              castPoly ϵ ∧
          ∀ i : Fin (2 ^ m'),
            |ϵ.coeffs i| ≤
              (2 ^ k * B_in + (2 ^ k - 1) * (ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk) : ℕ) := by
  intro k
  induction k with
  | zero =>
    intro hk B_in ct p e_in hph hsupp hhi he_in j
    have hj0 : j.val = 0 := by omega
    have hp_const : p = algebraMap (ZMod Q) (Negacyclic (ZMod Q) (2 ^ m'))
        (p.coeffs ⟨0, Nat.two_pow_pos m'⟩) := by
      ext i
      simp only [Algebra.algebraMap_eq_smul_one, Negacyclic.coeffs_smul, Pi.smul_apply,
        smul_eq_mul, Negacyclic.coeffs_one]
      by_cases hi0 : i.val = 0
      · simp [(Fin.ext hi0 : i = ⟨0, Nat.two_pow_pos m'⟩)]
      · rw [ite_eq_right hi0, mul_zero]
        exact if him : 2 ^ m ≤ i.val then hhi i him else hsupp i fun hdvd =>
          absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) (by simpa using hdvd)) (by omega)
    refine ⟨e_in, ?_, fun i => by simpa using he_in i⟩
    simp only [expandBuild, ExpandTree.eval, pow_zero, one_smul, hj0, zero_mul, hph]
    exact congrArg (· + castPoly e_in) hp_const
  | succ k ih =>
    intro hk B_in ct p e_in hph hsupp hhi he_in j
    let r : Fin m := ⟨m - (k + 1), by omega⟩
    obtain ⟨e_ksk, he_ksk_valid, he_ksk_bd⟩ := hksk r
    have hrmk : r.val + 1 = m - k := by dsimp only [r]; omega
    let odd : Bool := decide (j.val % 2 ≠ 0)
    obtain ⟨p', e', hph', hsupp', hhi', hcoeff', hbd'⟩ := expandStep_branch_phase_and_noise_le
      hm b hQ r z (ksks.keys r) e_ksk he_ksk_valid he_ksk_bd ct p e_in hph hsupp hhi he_in odd
    let j' : Fin (2 ^ k) :=
      ⟨j.val / 2, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (pow_succ' 2 k))⟩
    let ct' := if odd then (expandStep hm b r (ksks.keys r) ct).odd
      else (expandStep hm b r (ksks.keys r) ct).even
    obtain ⟨ϵ, hϵ_ph, hϵ_bd⟩ := ih (by omega)
      (2 * B_in + ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk) ct' p' e' hph'
      (fun i hi => hsupp' i (hrmk.symm ▸ hi)) hhi' hbd' j'
    have hrec : 2 ^ k * (2 * B_in + ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk) +
        (2 ^ k - 1) * (ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk) =
        2 ^ (k + 1) * B_in + (2 ^ (k + 1) - 1) * (ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk) := by
      zify [Nat.one_le_two_pow (n := k), Nat.one_le_two_pow (n := k + 1)]
      rw [pow_succ' (2 : ℤ) k]
      ring
    have hj_eq : j'.val * 2 ^ (m - k) + odd.toNat * 2 ^ r.val = j.val * 2 ^ (m - (k + 1)) := by
      rw [← hrmk, pow_succ', show j.val = 2 * (j.val / 2) + odd.toNat by
        by_cases h : j.val % 2 = 0 <;> simp [odd, h] <;> omega]
      dsimp only [j', r]
      ring
    have hlt_j : j.val * 2 ^ (m - (k + 1)) < 2 ^ m' :=
      lt_of_lt_of_le (by
        simpa [← pow_add, show k + 1 + (m - (k + 1)) = m by omega] using
          Nat.mul_lt_mul_of_pos_right j.isLt (Nat.two_pow_pos (m - (k + 1))))
        (Nat.pow_le_pow_right (by decide) hm)
    have hcoeff_j : p'.coeffs ⟨j'.val * 2 ^ (m - k), by omega⟩ =
        2 * p.coeffs ⟨j.val * 2 ^ (m - (k + 1)), hlt_j⟩ := by
      rw [hcoeff' _ ⟨(Nat.pow_dvd_pow 2 hrmk.le).trans (dvd_mul_left _ _), hj_eq.symm ▸ hlt_j⟩]
      exact congrArg (fun x => 2 * p.coeffs x) (Fin.ext hj_eq)
    have heval : (expandBuild hm b ksks (k + 1) hk ct).eval j =
        (expandBuild hm b ksks k (by omega) ct').eval j' := by
      simp only [expandBuild, ExpandTree.eval, ct', odd, r, j']
      split_ifs <;> simp_all
    refine ⟨ϵ, ?_, fun i => (hϵ_bd i).trans_eq (congrArg Nat.cast hrec)⟩
    rw [heval, hϵ_ph, hcoeff_j, map_mul, Algebra.smul_def, Algebra.smul_def, ← mul_assoc,
      ← map_mul, ← pow_succ]

/-- Full `m`-level coefficient expansion phase and sharp `ℓ_∞` noise theorem: for `m ≤ m'`, odd
modulus `Q ≤ 2 ^ (ℓ * b)`, and packed plaintext `s` supported on indices `< 2 ^ m`, if `ct_s` has
phase `queryScale q Q m • s + castPoly e_0` with `‖e_0‖_∞ ≤ B_0`, then every output ciphertext
`expand hm b ksks ct_s j` (`j : Fin (2 ^ m)`) has exact BFV constant-slot phase
`Δ_q • algebraMap (s.coeffs j) + castPoly ϵ_j` with
`‖ϵ_j‖_∞ ≤ 2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk)`. -/
theorem expand_phase_and_noise_le {m m' q Q ℓ B_ksk B_0 : ℕ}
    (hm : m ≤ m') [NeZero Q] (hQodd : Odd Q) (b : ℕ) (hQ : Q ≤ 2 ^ (ℓ * b))
    (z : Negacyclic (ZMod Q) (2 ^ m')) (ksks : ExpandKey m m' Q ℓ)
    (hksk : IsExpandKey hm b z ksks B_ksk)
    (ct_s : Ciphertext (2 ^ m') Q) (s : Negacyclic (ZMod Q) (2 ^ m')) (e_0 : Negacyclic ℤ (2 ^ m'))
    (hs_supp : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → s.coeffs i = 0)
    (hph : ct_s.phase z = queryScale q Q m • s + castPoly e_0)
    (he_0 : ∀ i : Fin (2 ^ m'), |e_0.coeffs i| ≤ B_0) (j : Fin (2 ^ m)) :
    ∃ ϵ : Negacyclic ℤ (2 ^ m'),
      (expand hm b ksks ct_s j).phase z =
        (BFV.delta Q q : ZMod Q) • algebraMap (ZMod Q) (Negacyclic (ZMod Q) (2 ^ m'))
          (s.coeffs (Fin.castLE (Nat.pow_le_pow_right (by decide) hm) j)) +
          castPoly ϵ ∧
      ∀ i : Fin (2 ^ m'),
        |ϵ.coeffs i| ≤ (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk) : ℕ) := by
  let p := queryScale q Q m • s
  have hp_supp : ∀ i : Fin (2 ^ m'), ¬ 2 ^ (m - m) ∣ i.val → p.coeffs i = 0 := by
    intro i hi; simp only [Nat.sub_self, pow_zero, one_dvd, not_true_eq_false] at hi
  have hp_hi : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → p.coeffs i = 0 := fun i hi => by
    simp only [p, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, hs_supp i hi, mul_zero]
  obtain ⟨ϵ, hϵ_ph, hϵ_bd⟩ := expandBuild_phase_and_noise_le hm b hQ z ksks hksk m le_rfl B_0
    ct_s p e_0 hph hp_supp hp_hi he_0 j
  refine ⟨ϵ, ?_, hϵ_bd⟩
  rw [expand, hϵ_ph]
  congr 1
  simp only [p, Nat.sub_self, pow_zero, mul_one, Negacyclic.coeffs_smul, Pi.smul_apply,
    smul_eq_mul, Algebra.algebraMap_eq_smul_one, smul_smul]
  congr 1
  rw [← mul_assoc, queryScale, ← mul_assoc, two_pow_mul_inv_eq_one_of_odd hQodd m, one_mul]
  rfl

/-- BFV decryption correctness for `expand`: when `s_plain : Negacyclic (ZMod q) (2 ^ m')` is
supported on indices `< 2^m`, `ct_s` has phase
`queryScale q Q m • castPoly (BFV.plainLift s_plain) + castPoly e_0`, and the expanded noise
satisfies the BFV decryption threshold, every output ciphertext `expand hm b ksks ct_s j` decrypts
under `BFV.decrypt q z` to the constant plaintext `algebraMap (s_plain.coeffs j)`. -/
theorem expand_bfv_decrypt_eq {m m' q Q ℓ B_ksk B_0 : ℕ}
    (hm : m ≤ m') [NeZero q] [NeZero Q] (hQodd : Odd Q) (b : ℕ) (hQ : Q ≤ 2 ^ (ℓ * b))
    (z : Negacyclic (ZMod Q) (2 ^ m')) (ksks : ExpandKey m m' Q ℓ)
    (hksk : IsExpandKey hm b z ksks B_ksk)
    (ct_s : Ciphertext (2 ^ m') Q) (s_plain : Negacyclic (ZMod q) (2 ^ m'))
    (e_0 : Negacyclic ℤ (2 ^ m'))
    (hs_supp : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → s_plain.coeffs i = 0)
    (hph : ct_s.phase z =
      queryScale q Q m • castPoly (BFV.plainLift s_plain) + castPoly e_0)
    (he_0 : ∀ i : Fin (2 ^ m'), |e_0.coeffs i| ≤ B_0)
    (hdec : 2 * (q * (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk)) +
      (Q % q) * (q - 1)) < Q)
    (j : Fin (2 ^ m)) :
    ∃ ϵ : Negacyclic ℤ (2 ^ m'),
      (expand hm b ksks ct_s j).phase z =
        castPoly ((BFV.delta Q q : ℤ) • BFV.plainLift
          (algebraMap (ZMod q) (Negacyclic (ZMod q) (2 ^ m'))
            (s_plain.coeffs (Fin.castLE (Nat.pow_le_pow_right (by decide) hm) j))) + ϵ) ∧
      (∀ i : Fin (2 ^ m'),
        |ϵ.coeffs i| ≤ (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk) : ℕ)) ∧
      BFV.decrypt q z (expand hm b ksks ct_s j) =
        algebraMap (ZMod q) (Negacyclic (ZMod q) (2 ^ m'))
          (s_plain.coeffs (Fin.castLE (Nat.pow_le_pow_right (by decide) hm) j)) := by
  have hs_cast_supp : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val →
      (castPoly (q := Q) (BFV.plainLift s_plain)).coeffs i = 0 := fun i hi => by
    simp only [coeffs_mapPoly, Int.coe_castRingHom, BFV.coeffs_plainLift, hs_supp i hi,
      ZMod.val_zero, Nat.cast_zero, Int.cast_zero]
  obtain ⟨ϵ, hϵ_ph, hϵ_bd⟩ := expand_phase_and_noise_le hm hQodd b hQ z ksks hksk
    ct_s (castPoly (BFV.plainLift s_plain)) e_0 hs_cast_supp hph he_0 j
  let mj : Negacyclic (ZMod q) (2 ^ m') :=
    algebraMap (ZMod q) (Negacyclic (ZMod q) (2 ^ m'))
      (s_plain.coeffs (Fin.castLE (Nat.pow_le_pow_right (by decide) hm) j))
  have hcast_mj :
      (BFV.delta Q q : ZMod Q) • algebraMap (ZMod Q) (Negacyclic (ZMod Q) (2 ^ m'))
        ((castPoly (q := Q) (BFV.plainLift s_plain)).coeffs
          (Fin.castLE (Nat.pow_le_pow_right (by decide) hm) j)) =
        castPoly (q := Q) ((BFV.delta Q q : ℤ) • BFV.plainLift mj) := by
    ext i
    simp only [mj, Algebra.algebraMap_eq_smul_one, Negacyclic.coeffs_smul, Pi.smul_apply,
      smul_eq_mul, Negacyclic.coeffs_one, coeffs_mapPoly, Int.coe_castRingHom,
      BFV.coeffs_plainLift]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte, mul_one, Int.cast_mul, Int.cast_natCast]
    · simp only [hi0, ↓reduceIte, mul_zero, ZMod.val_zero, Nat.cast_zero, Int.cast_zero]
  have hph_mj : (expand hm b ksks ct_s j).phase z =
      castPoly ((BFV.delta Q q : ℤ) • BFV.plainLift mj + ϵ) := by
    rw [hϵ_ph, map_add, hcast_mj]
  exact ⟨ϵ, hph_mj, hϵ_bd, BFV.decrypt_correct_of_nat_bound z _ mj ϵ hph_mj hϵ_bd hdec⟩

end Cslib.Crypto.RLWE.CoeffExpansion
