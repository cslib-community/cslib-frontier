/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch

/-!
# InspiRING Negacyclic Reversal and 2-KSK Galois Trace Chain

Core algebraic primitives and deterministic `ℓ_∞` noise bounds for the two-key-switching-key
InspiRING LWE-to-RLWE ring packing construction over `R_q = ℤ_q[X] / (X^d + 1)` (`d = 2^m`,
`1 ≤ m`):

1. **Negacyclic reversal & LWE inner-product embedding** (`negacyclicRev`, `negacyclicRevInv`,
   `negacyclicRevEquiv`, `rotMatrix_zero_eq_negacyclicRevInv`, `coeffs_zero_negacyclicRev_mul`):
   maps a coefficient vector `a : Fin d → R` to `coeffs 0 = a 0`, `coeffs j = -a (d - j)` for
   `1 ≤ j < d`, matching row `0` of `rotMatrix` and realizing
   `(negacyclicRev a * s).coeffs 0 = a ⬝ᵥ s.coeffs`.
2. **2-KSK key bundle & Horner Galois trace chain** (`KeyBundle`, `IsKeyBundle`, `fiveChainSteps`,
   `fiveChainNoise`, `fiveChainSteps_phase`, `abs_fiveChainNoise_le`, `traceChain2KSK`,
   `traceChain2KSKNoise`, `traceChain2KSK_phase`, `abs_traceChain2KSKNoise_le`): uses only TWO
   automorphism key-switching keys `(ksk5, kskNeg)` for `τ_5` and `τ_{2d - 1}` generating
   `(ZMod (2 * d))ˣ` for `d = 2^m` (`1 ≤ m`), evaluating the full Galois trace
   `(2^m : ZMod q) • p_0` with sharp linear-in-`d` key-switching noise
   `(2^m - 1) * ℓ * 2^m * (2^b - 1) * B_ksk`.

## Scope

This module provides deterministic algebraic phase identities and worst-case `ℓ_∞` noise bounds for
the InspiRING 2-KSK trace chain; offline CRS preprocessing and online packing live in `Pack`, and
fixed-query pseudorandomness lives in `Security`. No primary-source internal theorem/section
locators or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.InspiRING.negacyclicRev`, `Cslib.Crypto.RLWE.InspiRING.negacyclicRevInv`,
  `Cslib.Crypto.RLWE.InspiRING.negacyclicRevEquiv`: negacyclic reversal and its inverse bijection.
* `Cslib.Crypto.RLWE.InspiRING.KeyBundle`, `Cslib.Crypto.RLWE.InspiRING.IsKeyBundle`: two-key
  InspiRING automorphism key bundle `(ksk5, kskNeg)` and its integer-error invariant.
* `Cslib.Crypto.RLWE.InspiRING.fiveChainSteps`, `Cslib.Crypto.RLWE.InspiRING.fiveChainNoise`,
  `Cslib.Crypto.RLWE.InspiRING.traceChain2KSK`, `Cslib.Crypto.RLWE.InspiRING.traceChain2KSKNoise`:
  Horner `⟨5⟩`-accumulation chain and full two-KSK Galois trace chain with exact integer noise.

## Main results

* `Cslib.Crypto.RLWE.InspiRING.rotMatrix_zero_eq_negacyclicRevInv`,
  `Cslib.Crypto.RLWE.InspiRING.coeffs_zero_negacyclicRev_mul`: row-`0` `rotMatrix` identification
  and LWE inner-product embedding.
* `Cslib.Crypto.RLWE.InspiRING.fiveChainSteps_phase`,
  `Cslib.Crypto.RLWE.InspiRING.abs_fiveChainNoise_le`: exact phase and linear-in-`steps` `ℓ_∞`
  noise bound for the Horner `⟨5⟩`-chain.
* `Cslib.Crypto.RLWE.InspiRING.traceChain2KSK_phase`,
  `Cslib.Crypto.RLWE.InspiRING.abs_traceChain2KSKNoise_le`: exact full Galois trace phase and
  sharp linear-in-`d` `ℓ_∞` noise bound for `1 ≤ m`.

## References

Background references for InspiRING 2-KSK ring packing and RLWE trace conversion (primary PDFs were
not locally inspected for internal theorem/section locators):

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], ACNS 2021.
-/

public section

namespace Cslib.Crypto.RLWE.InspiRING

open Cslib Cslib.Crypto Cslib.Crypto.RLWE
open scoped Matrix

/-! ### Negacyclic Reversal and LWE Inner-Product Embedding -/

/-- Inverse reversal on coefficient vectors `Fin d → R`: sends `p` to `0 ↦ p 0` and
`j ↦ -p (d - j)` for `1 ≤ j < d`. Matches row `0` of `rotMatrix p`. -/
@[expose] def negacyclicRevInv {R : Type*} [Ring R] {d : ℕ} (p : Fin d → R) : Fin d → R :=
  fun j => if h : j.val = 0 then p j else -p ⟨d - j.val, by omega⟩

/-- Negacyclic reversal of a coefficient vector `a : Fin d → R` into `Negacyclic R d`:
`coeffs 0 = a 0` and `coeffs j = -a (d - j)` for `1 ≤ j < d`. -/
@[expose] def negacyclicRev {R : Type*} [Ring R] {d : ℕ} (a : Fin d → R) : Negacyclic R d :=
  Negacyclic.ofCoeffs (negacyclicRevInv a)

@[simp] theorem coeffs_negacyclicRev {R : Type*} [Ring R] {d : ℕ} (a : Fin d → R) (j : Fin d) :
    (negacyclicRev a).coeffs j =
      if h : j.val = 0 then a j else -a ⟨d - j.val, by omega⟩ := rfl

/-- `negacyclicRevInv` is an involution on coefficient vectors `Fin d → R`. -/
theorem negacyclicRevInv_involutive {R : Type*} [Ring R] {d : ℕ} :
    Function.Involutive (negacyclicRevInv (R := R) (d := d)) := by
  intro a
  funext j
  simp only [negacyclicRevInv]
  by_cases h0 : j.val = 0
  · simp [h0]
  · have hsub : d - j.val ≠ 0 := by omega
    simp only [dite_eq_right h0, dite_eq_right hsub, neg_neg]
    exact congrArg a (Fin.ext (by dsimp; omega))

@[simp] theorem negacyclicRevInv_coeffs_negacyclicRev {R : Type*} [Ring R] {d : ℕ}
    (a : Fin d → R) :
    negacyclicRevInv (negacyclicRev a).coeffs = a :=
  negacyclicRevInv_involutive a

@[simp] theorem negacyclicRev_negacyclicRevInv {R : Type*} [Ring R] {d : ℕ}
    (p : Negacyclic R d) :
    negacyclicRev (negacyclicRevInv p.coeffs) = p :=
  Negacyclic.ext_iff.mpr (negacyclicRevInv_involutive p.coeffs)

/-- Bijection `(Fin d → R) ≃ Negacyclic R d` given by negacyclic reversal. -/
@[expose] def negacyclicRevEquiv (R : Type*) [Ring R] (d : ℕ) :
    (Fin d → R) ≃ Negacyclic R d where
  toFun := negacyclicRev
  invFun p := negacyclicRevInv p.coeffs
  left_inv := negacyclicRevInv_coeffs_negacyclicRev
  right_inv := negacyclicRev_negacyclicRevInv

@[simp] theorem negacyclicRev_zero {R : Type*} [Ring R] {d : ℕ} :
    negacyclicRev (0 : Fin d → R) = 0 := by
  ext j
  simp [negacyclicRev, negacyclicRevInv]

theorem negacyclicRev_add {R : Type*} [Ring R] {d : ℕ} (a b : Fin d → R) :
    negacyclicRev (a + b) = negacyclicRev a + negacyclicRev b := by
  ext j
  simp only [coeffs_negacyclicRev, Negacyclic.coeffs_add, Pi.add_apply]
  split_ifs <;> abel

theorem negacyclicRev_neg {R : Type*} [Ring R] {d : ℕ} (a : Fin d → R) :
    negacyclicRev (-a) = -negacyclicRev a := by
  ext j
  simp only [coeffs_negacyclicRev, Negacyclic.coeffs_neg, Pi.neg_apply]
  split_ifs <;> abel

theorem negacyclicRev_smul {R : Type*} [Ring R] {d : ℕ} (c : R) (a : Fin d → R) :
    negacyclicRev (c • a) = c • negacyclicRev a := by
  ext j
  simp only [coeffs_negacyclicRev, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp [mul_neg]

/-- Row `0` of `rotMatrix p` equals `negacyclicRevInv p`. -/
theorem rotMatrix_zero_eq_negacyclicRevInv {R : Type*} [Ring R] {d : ℕ} (hd : d ≠ 0)
    (p : Fin d → R) (j : Fin d) :
    rotMatrix p ⟨0, Nat.pos_of_ne_zero hd⟩ j = negacyclicRevInv p j := by
  simp only [rotMatrix, Matrix.of_apply, negacyclicRevInv]
  by_cases h0 : j.val = 0
  · rw [dite_eq_left (by omega : j.val ≤ 0), dite_eq_left h0]
    exact congrArg p (Fin.ext (by simp [h0]))
  · rw [dite_eq_right (by omega : ¬ j.val ≤ 0), dite_eq_right h0]
    exact congrArg (fun x => -p x) (Fin.ext (by simp))

/-- Negacyclic inner-product embedding: the constant coefficient of `negacyclicRev a * s` equals
the LWE dot product `a ⬝ᵥ s.coeffs`. -/
theorem coeffs_zero_negacyclicRev_mul {R : Type*} [Ring R] {d : ℕ} (hd : d ≠ 0)
    (a : Fin d → R) (s : Negacyclic R d) :
    (negacyclicRev a * s).coeffs ⟨0, Nat.pos_of_ne_zero hd⟩ = a ⬝ᵥ s.coeffs := by
  rw [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rotMatrix_zero_eq_negacyclicRevInv hd (negacyclicRev a).coeffs j,
    negacyclicRevInv_coeffs_negacyclicRev]

/-! ### 2-KSK Key Bundle and Galois Trace Chain -/

/-- `5` is odd. -/
theorem odd_five : Odd (5 : ℕ) := ⟨2, rfl⟩

/-- `2 * 2^m - 1` is odd for every `m : ℕ`. -/
theorem odd_two_mul_two_pow_sub_one (m : ℕ) : Odd (2 * 2 ^ m - 1) :=
  ⟨2 ^ m - 1, by have h : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega⟩

/-- Two-key-switching-key InspiRING key bundle: stores only `ksk5` (for `τ_5`) and `kskNeg`
(for `τ_{2d - 1}`), which generate `(ZMod (2 * d))ˣ` for `d = 2^m` (`1 ≤ m`). -/
@[ext]
structure KeyBundle (d q ℓ : ℕ) where
  /-- Key-switching key from `τ_5(s)` back to `s`. -/
  ksk5 : KeySwitchKey d q ℓ
  /-- Key-switching key from `τ_{2d - 1}(s)` back to `s`. -/
  kskNeg : KeySwitchKey d q ℓ

/-- Valid base-`2^b` InspiRING 2-KSK key bundle invariant for secret `s` with integer KSK error
polynomials `(e5, eNeg)`. -/
@[expose] def IsKeyBundle {m q ℓ : ℕ} (b : ℕ) (s : Negacyclic (ZMod q) (2 ^ m))
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m)) : Prop :=
  (∀ j : Fin ℓ,
    (kb.ksk5.entries j).phase s =
      (2 ^ (j.val * b) : ZMod q) • galoisAutomorph 5 odd_five s + castPoly (e5 j)) ∧
  (∀ j : Fin ℓ,
    (kb.kskNeg.entries j).phase s =
      (2 ^ (j.val * b) : ZMod q) •
        galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s + castPoly (eNeg j))

/-- Horner `⟨5⟩`-automorphism accumulation chain of depth `steps`: applies `automorphKeySwitch`
for `τ_5` sequentially `steps` times, accumulating `∑_{e=0}^{steps} τ_{5^e}(ct)` with only `steps`
key-switching noise terms. -/
@[expose] def fiveChainSteps {d q : ℕ} (b ℓ : ℕ) (ksk5 : KeySwitchKey d q ℓ)
    (ct : Ciphertext d q) : ℕ → Ciphertext d q
  | 0 => ct
  | n + 1 =>
      ct + automorphKeySwitch b ℓ 5 odd_five ksk5 (fiveChainSteps b ℓ ksk5 ct n)

/-- Exact integer key-switching noise accumulated by `fiveChainSteps` over `ℤ`. -/
@[expose] def fiveChainNoise {d q : ℕ} (b ℓ : ℕ) (ksk5 : KeySwitchKey d q ℓ)
    (e5 : Fin ℓ → Negacyclic ℤ d) (ct : Ciphertext d q) : ℕ → Negacyclic ℤ d
  | 0 => 0
  | n + 1 =>
      let prevCt := fiveChainSteps b ℓ ksk5 ct n
      let prevErr := fiveChainNoise b ℓ ksk5 e5 ct n
      galoisAutomorph 5 odd_five prevErr +
        polyDecomp b ℓ (galoisAutomorph 5 odd_five prevCt.mask) ⬝ᵥ e5

/-- Exact decryption phase of `fiveChainSteps` after `steps` iterations. -/
theorem fiveChainSteps_phase {d q ℓ : ℕ} [NeZero q] (b : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (ksk5 : KeySwitchKey d q ℓ)
    (e5 : Fin ℓ → Negacyclic ℤ d)
    (hksk5 : ∀ j : Fin ℓ,
      (ksk5.entries j).phase s =
        (2 ^ (j.val * b) : ZMod q) • galoisAutomorph 5 odd_five s + castPoly (e5 j))
    (ct : Ciphertext d q) (steps : ℕ) :
    (fiveChainSteps b ℓ ksk5 ct steps).phase s =
      (∑ e : Fin (steps + 1),
        galoisAutomorph (5 ^ e.val) odd_five.pow (ct.phase s)) -
        castPoly (fiveChainNoise b ℓ ksk5 e5 ct steps) := by
  induction steps with
  | zero =>
    simp [fiveChainSteps, fiveChainNoise]
  | succ n ih =>
    simp only [fiveChainSteps, fiveChainNoise, Ciphertext.phase_add]
    have hks :
        (automorphKeySwitch b ℓ 5 odd_five ksk5 (fiveChainSteps b ℓ ksk5 ct n)).phase s =
          galoisAutomorph 5 odd_five ((fiveChainSteps b ℓ ksk5 ct n).phase s) -
            castPoly (polyDecomp b ℓ
              (galoisAutomorph 5 odd_five (fiveChainSteps b ℓ ksk5 ct n).mask) ⬝ᵥ e5) := by
      rw [phase_automorphKeySwitch b ℓ hq 5 odd_five s ksk5 (fun j => castPoly (e5 j)) hksk5]
      simp only [dotProduct, map_sum, map_mul]
    rw [hks, ih, map_sub, map_sum, ← mapPoly_galoisAutomorph (Int.castRingHom (ZMod q)), map_add]
    have hsum :
        (∑ e : Fin (n + 2), galoisAutomorph (5 ^ e.val) odd_five.pow (ct.phase s)) =
        ct.phase s +
          ∑ e : Fin (n + 1),
            galoisAutomorph 5 odd_five
              (galoisAutomorph (5 ^ e.val) odd_five.pow (ct.phase s)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, galoisAutomorph_one, Fin.val_succ]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [galoisAutomorph_comp]
      exact galoisAutomorph_congr _ _ (by rw [pow_succ']) _
    rw [hsum]
    ring

/-- Sharp linear-in-`steps` `ℓ_∞` noise bound for `fiveChainNoise` using base-`2^b` digit bound
`2^b - 1` and the `ℓ_∞` isometry of `τ_5`. -/
theorem abs_fiveChainNoise_le {m q ℓ B_ksk : ℕ} (b : ℕ) (ksk5 : KeySwitchKey (2 ^ m) q ℓ)
    (e5 : Fin ℓ → Negacyclic ℤ (2 ^ m)) (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (steps : ℕ) (i : Fin (2 ^ m)) :
    |(fiveChainNoise b ℓ ksk5 e5 ct steps).coeffs i| ≤
      steps * (ℓ * 2 ^ m * (2 ^ b - 1 : ℕ) * B_ksk) := by
  have hcop5 : Nat.Coprime 5 (2 ^ m) := (Nat.coprime_two_right.mpr odd_five).pow_right m
  induction steps generalizing i with
  | zero =>
    simp [fiveChainNoise]
  | succ n ih =>
    simp only [fiveChainNoise, Negacyclic.coeffs_add, Pi.add_apply]
    have hrot :
        |(galoisAutomorph 5 odd_five (fiveChainNoise b ℓ ksk5 e5 ct n)).coeffs i| ≤
        (n : ℤ) * (ℓ * 2 ^ m * (2 ^ b - 1 : ℕ) * B_ksk) :=
      abs_galoisAutomorph_le odd_five hcop5 ih i
    have hks :
        |(polyDecomp b ℓ (galoisAutomorph 5 odd_five (fiveChainSteps b ℓ ksk5 ct n).mask) ⬝ᵥ
            e5).coeffs i| ≤ ℓ * 2 ^ m * (2 ^ b - 1 : ℕ) * B_ksk :=
      abs_dotProduct_le (abs_polyDecomp_le b ℓ _) he5 i
    have htri := abs_add_le
      ((galoisAutomorph 5 odd_five (fiveChainNoise b ℓ ksk5 e5 ct n)).coeffs i)
      ((polyDecomp b ℓ (galoisAutomorph 5 odd_five (fiveChainSteps b ℓ ksk5 ct n).mask) ⬝ᵥ
        e5).coeffs i)
    have hcast : (((n + 1 : ℕ) : ℤ) * (ℓ * 2 ^ m * ((2 ^ b - 1 : ℕ) : ℤ) * B_ksk)) =
        (n : ℤ) * (ℓ * 2 ^ m * ((2 ^ b - 1 : ℕ) : ℤ) * B_ksk) +
          ℓ * 2 ^ m * ((2 ^ b - 1 : ℕ) : ℤ) * B_ksk := by
      push_cast
      ring
    linarith

/-- Two-KSK Galois trace chain: applies `automorphKeySwitch` for `τ_5` `(2^m / 2 - 1)` times
sequentially to form the `⟨5⟩`-sum, then adds `automorphKeySwitch` for `τ_{2d - 1}` using only
`kb.ksk5` and `kb.kskNeg`. -/
@[expose] def traceChain2KSK {m q ℓ : ℕ} (b : ℕ) (kb : KeyBundle (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let sum5 := fiveChainSteps b ℓ kb.ksk5 ct (2 ^ m / 2 - 1)
  sum5 + automorphKeySwitch b ℓ (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) kb.kskNeg sum5

/-- Exact integer key-switching noise polynomial accumulated by `traceChain2KSK`. -/
@[expose] def traceChain2KSKNoise {m q ℓ : ℕ} (b : ℕ) (kb : KeyBundle (2 ^ m) q ℓ)
    (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    Negacyclic ℤ (2 ^ m) :=
  let sum5 := fiveChainSteps b ℓ kb.ksk5 ct (2 ^ m / 2 - 1)
  let err5 := fiveChainNoise b ℓ kb.ksk5 e5 ct (2 ^ m / 2 - 1)
  let hneg := odd_two_mul_two_pow_sub_one m
  err5 + galoisAutomorph (2 * 2 ^ m - 1) hneg err5 +
    polyDecomp b ℓ (galoisAutomorph (2 * 2 ^ m - 1) hneg sum5.mask) ⬝ᵥ eNeg

private theorem two_pow_div_two_sub_one_add_one {m : ℕ} (hm : 1 ≤ m) :
    2 ^ m / 2 - 1 + 1 = 2 ^ m / 2 := by
  have hge : 2 ≤ 2 ^ m := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hm)
  omega

private theorem two_mul_two_pow_div_two_sub_one_add_one {m : ℕ} (hm : 1 ≤ m) :
    (2 ^ m / 2 - 1) + (2 ^ m / 2 - 1) + 1 = 2 ^ m - 1 := by
  have hge : 2 ≤ 2 ^ m := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hm)
  have heven : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  omega

/-- Exact phase identity for `traceChain2KSK`: for `d = 2^m` (`1 ≤ m`) and `q ≤ 2 ^ (ℓ * b)`,
`traceChain2KSK` evaluates the full Galois trace `(2^m : ZMod q) • (ct.phase s)_0` minus
`castPoly (traceChain2KSKNoise ...)`. -/
theorem traceChain2KSK_phase {m q ℓ : ℕ} [NeZero q] (hm : 1 ≤ m) (b : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) (2 ^ m))
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hkb : IsKeyBundle b s kb e5 eNeg) (ct : Ciphertext (2 ^ m) q) :
    (traceChain2KSK b kb ct).phase s =
      (2 ^ m : ZMod q) • algebraMap (ZMod q) (Negacyclic (ZMod q) (2 ^ m))
          ((ct.phase s).coeffs ⟨0, Nat.two_pow_pos m⟩) -
        castPoly (traceChain2KSKNoise b kb e5 eNeg ct) := by
  have hneg := odd_two_mul_two_pow_sub_one m
  let sum5 := fiveChainSteps b ℓ kb.ksk5 ct (2 ^ m / 2 - 1)
  let err5 := fiveChainNoise b ℓ kb.ksk5 e5 ct (2 ^ m / 2 - 1)
  have hsum5_phase :
      sum5.phase s =
        (∑ e : Fin (2 ^ m / 2),
          galoisAutomorph (5 ^ e.val) odd_five.pow (ct.phase s)) - castPoly err5 := by
    rw [fiveChainSteps_phase b hq s kb.ksk5 e5 hkb.1 ct (2 ^ m / 2 - 1)]
    congr 1
    exact Fin.sum_congr'
      (fun e : Fin (2 ^ m / 2) => galoisAutomorph (5 ^ e.val) odd_five.pow (ct.phase s))
      (two_pow_div_two_sub_one_add_one hm)
  have hks_neg :
      (automorphKeySwitch b ℓ (2 * 2 ^ m - 1) hneg kb.kskNeg sum5).phase s =
        galoisAutomorph (2 * 2 ^ m - 1) hneg (sum5.phase s) -
          castPoly (polyDecomp b ℓ (galoisAutomorph (2 * 2 ^ m - 1) hneg sum5.mask) ⬝ᵥ eNeg) := by
    rw [phase_automorphKeySwitch b ℓ hq (2 * 2 ^ m - 1) hneg s kb.kskNeg
      (fun j => castPoly (eNeg j)) hkb.2]
    simp only [dotProduct, map_sum, map_mul]
  have htrace_eq :
      (∑ e : Fin (2 ^ m / 2), galoisAutomorph (5 ^ e.val) odd_five.pow (ct.phase s)) +
        galoisAutomorph (2 * 2 ^ m - 1) hneg
          (∑ e : Fin (2 ^ m / 2), galoisAutomorph (5 ^ e.val) odd_five.pow (ct.phase s)) =
      (2 ^ m : ZMod q) • algebraMap (ZMod q) (Negacyclic (ZMod q) (2 ^ m))
          ((ct.phase s).coeffs ⟨0, Nat.two_pow_pos m⟩) := by
    rw [← sum_galoisAutomorph_five_neg_eq_const hm (ct.phase s), Fin.sum_univ_two, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun e _ => galoisAutomorph_congr _ _ (by simp) _
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [galoisAutomorph_comp]
      exact galoisAutomorph_congr _ _ (by simp [mul_comm]) _
  simp only [traceChain2KSK, traceChain2KSKNoise, Ciphertext.phase_add]
  change sum5.phase s +
      (automorphKeySwitch b ℓ (2 * 2 ^ m - 1) hneg kb.kskNeg sum5).phase s = _
  rw [hks_neg, hsum5_phase, map_sub, ← mapPoly_galoisAutomorph (Int.castRingHom (ZMod q)),
    map_add, map_add, ← htrace_eq]
  ring

/-- Sharp linear-in-`d` `ℓ_∞` noise bound for `traceChain2KSK`:
`‖traceChain2KSKNoise‖_∞ ≤ (2^m - 1) * ℓ * 2^m * (2^b - 1) * B_ksk` for `1 ≤ m`. -/
theorem abs_traceChain2KSKNoise_le {m q ℓ B_ksk : ℕ} (hm : 1 ≤ m) (b : ℕ)
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (i : Fin (2 ^ m)) :
    |(traceChain2KSKNoise b kb e5 eNeg ct).coeffs i| ≤
      (2 ^ m - 1 : ℕ) * (ℓ * 2 ^ m * (2 ^ b - 1 : ℕ) * B_ksk) := by
  have hneg := odd_two_mul_two_pow_sub_one m
  have hcopNeg : Nat.Coprime (2 * 2 ^ m - 1) (2 ^ m) :=
    (Nat.coprime_two_right.mpr hneg).pow_right m
  let Bks : ℤ := ℓ * 2 ^ m * (2 ^ b - 1 : ℕ) * B_ksk
  let err5 := fiveChainNoise b ℓ kb.ksk5 e5 ct (2 ^ m / 2 - 1)
  let sum5 := fiveChainSteps b ℓ kb.ksk5 ct (2 ^ m / 2 - 1)
  let errNeg := polyDecomp b ℓ (galoisAutomorph (2 * 2 ^ m - 1) hneg sum5.mask) ⬝ᵥ eNeg
  have herr5 (r : Fin (2 ^ m)) : |err5.coeffs r| ≤ ((2 ^ m / 2 - 1 : ℕ) : ℤ) * Bks :=
    abs_fiveChainNoise_le b kb.ksk5 e5 he5 ct (2 ^ m / 2 - 1) r
  have hrot : |(galoisAutomorph (2 * 2 ^ m - 1) hneg err5).coeffs i| ≤
      ((2 ^ m / 2 - 1 : ℕ) : ℤ) * Bks :=
    abs_galoisAutomorph_le hneg hcopNeg herr5 i
  have hks : |errNeg.coeffs i| ≤ Bks :=
    abs_dotProduct_le (abs_polyDecomp_le b ℓ _) heNeg i
  have hcount :
      (((2 ^ m / 2 - 1 : ℕ) + (2 ^ m / 2 - 1 : ℕ) + 1 : ℕ) : ℤ) = ((2 ^ m - 1 : ℕ) : ℤ) :=
    congrArg Nat.cast (two_mul_two_pow_div_two_sub_one_add_one hm)
  have hsum_eq :
      ((2 ^ m / 2 - 1 : ℕ) : ℤ) * Bks + ((2 ^ m / 2 - 1 : ℕ) : ℤ) * Bks + Bks =
        ((2 ^ m - 1 : ℕ) : ℤ) * Bks := by
    rw [← hcount]
    push_cast
    ring
  change |(err5 + galoisAutomorph (2 * 2 ^ m - 1) hneg err5 + errNeg).coeffs i| ≤ _
  simp only [Negacyclic.coeffs_add, Pi.add_apply]
  linarith [abs_add_le (err5.coeffs i + (galoisAutomorph (2 * 2 ^ m - 1) hneg err5).coeffs i)
      (errNeg.coeffs i),
    abs_add_le (err5.coeffs i) ((galoisAutomorph (2 * 2 ^ m - 1) hneg err5).coeffs i), herr5 i]

end Cslib.Crypto.RLWE.InspiRING
