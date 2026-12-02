/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.UniqueResponses
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Probability.PMF

/-!
# The Guillou–Quisquater and Feige–Fiat–Shamir Sigma protocols

The Guillou–Quisquater protocol (Guillou and Quisquater, CRYPTO 1988) proves knowledge of an
`e`-th root `x` of a public `y = x ^ e` in a finite commutative group `G`, such as the unit group
`(ZMod N)ˣ` of an RSA modulus, whose order the verifier need not know. The prover commits to
`t = r ^ e` for a uniform `r`, answers the challenge `c` with `z = r * x ^ ι c`, and the verifier
checks `z ^ e = t * y ^ ι c`. Here `ι : C → ℕ` maps challenges to exponents.

* `gq_complete`: honest conversations accept.
* `gq_specialSoundness`: if `e` is coprime to `ι c - ι c'` for all distinct challenges, then
  Shamir's trick extracts an `e`-th root from two accepting conversations with a common commitment:
  with `a * e + b * (ι c - ι c') = 1`, the root is `y ^ a * (z / z') ^ b` (`gqExtract`). This
  holds for `C = Fin e` with `e` prime (`gq_specialSoundness_fin_prime`) and, for composite
  exponents, for `C = Fin m` with `m` at most the least prime factor of `e`
  (`gq_specialSoundness_fin_minFac`).
* `gq_specialHVZK`: the simulator draws a uniform response `z` and sets `t = z ^ e / y ^ ι c`.
* `gq_uniqueResponses_iff`: responses are unique exactly when `x ↦ x ^ e` is injective, for
  instance when `e` is coprime to the order of `G` (`gq_uniqueResponses_of_coprime`); then special
  soundness is strong (`gq_strongSpecialSoundness`).

The Fiat–Shamir identification protocol (Fiat and Shamir, CRYPTO 1986) is the case `e = 2` with
one-bit challenges (`fiatShamirId`, `fiatShamirId_specialSoundness`). Its parallel version, the
Feige–Fiat–Shamir protocol (Feige, Fiat and Shamir, J. Cryptology 1988), proves knowledge of square
roots `x i` of `k` public squares `y i` with a challenge vector `c : Fin k → Bool`
(`feigeFiatShamir`). It is complete and special honest-verifier zero knowledge, and two accepting
conversations with a common commitment and distinct challenge vectors yield a square root of the
product of the `y i` over the nonempty set of positions where the challenges differ
(`feigeFiatShamir_specialSoundness`).

## Scope

The protocols are stated over an arbitrary finite commutative group, not over `ZMod N` for an RSA
modulus `N = p * q`: the group is the unit group, and non-units of `ZMod N` are outside the model.
The results are exact statements about single protocols, in the style of
`CslibFrontier.Crypto.Protocols.SigmaProtocol.Basic`, with no efficiency or hardness claim (in
particular no RSA assumption). The original papers were not consulted for this file; their
theorem and page numbers are not cited.

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.guillouQuisquater`, `gqExtract`, `gqSimulate`.
* `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirId`.
* `Cslib.Crypto.Protocols.SigmaProtocol.feigeFiatShamir`, `ffsExtract`, `ffsSimulate`.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.gq_complete`, `gq_specialSoundness`,
  `gq_specialSoundness_fin_prime`, `gq_specialSoundness_fin_minFac`, `gq_specialHVZK`,
  `gq_uniqueResponses_iff`, `gq_uniqueResponses_of_coprime`, `gq_strongSpecialSoundness`.
* `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirId_specialSoundness`.
* `Cslib.Crypto.Protocols.SigmaProtocol.feigeFiatShamir_complete`,
  `feigeFiatShamir_specialHVZK`, `feigeFiatShamir_specialSoundness`.

## References

* L. C. Guillou and J.-J. Quisquater, *A "Paradoxical" Identity-Based Signature Scheme Resulting
  from Zero-Knowledge*, CRYPTO 1988.
* A. Fiat and A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and
  Signature Problems*, CRYPTO 1986.
* U. Feige, A. Fiat and A. Shamir, *Zero-Knowledge Proofs of Identity*, J. Cryptology 1(2), 1988.
-/

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Probability

/-! ### The Guillou–Quisquater protocol -/

section GuillouQuisquater

/-- The Guillou–Quisquater protocol for the relation `x ^ e = y`: commit to `r ^ e` for a uniform
`r`, respond `r * x ^ ι c`, and check `z ^ e = t * y ^ ι c`. -/
@[expose] noncomputable def guillouQuisquater (G : Type) {C : Type} [CommGroup G] [Fintype G]
    [DecidableEq G] (e : ℕ) (ι : C → ℕ) : SigmaProtocol G G G C G where
  State := G
  commit _ _ := (PMF.uniformOfFintype G).map fun r => (r ^ e, r)
  respond x _ r c := r * x ^ ι c
  verify y t c z := decide (z ^ e = t * y ^ ι c)

variable {G C : Type} [CommGroup G]

/-- Shamir's trick: with `d = ι c - ι c'`, the root `y ^ gcdA e d * (z / z') ^ gcdB e d`. -/
@[expose] def gqExtract (e : ℕ) (ι : C → ℕ) (y _ : G) (c : C) (z : G) (c' : C) (z' : G) : G :=
  y ^ Int.gcdA e ((ι c : ℤ) - ι c') * (z / z') ^ Int.gcdB e ((ι c : ℤ) - ι c')

/-- The simulator draws a uniform response `z` and solves for the commitment `z ^ e / y ^ ι c`. -/
@[expose] noncomputable def gqSimulate [Fintype G] (e : ℕ) (ι : C → ℕ) (y : G) (c : C) :
    PMF (G × G) :=
  (PMF.uniformOfFintype G).map fun z => (z ^ e / y ^ ι c, z)

variable [Fintype G] [DecidableEq G] (e : ℕ) (ι : C → ℕ)

/-- A Guillou–Quisquater conversation accepts exactly when `z ^ e = t * y ^ ι c`. -/
@[simp] theorem gq_accepts_iff {y t : G} {c : C} {z : G} :
    (guillouQuisquater G e ι).Accepts y t c z ↔ z ^ e = t * y ^ ι c := by
  simp only [Accepts, guillouQuisquater, decide_eq_true_eq]

/-- An honest transcript is `(r ^ e, r * x ^ ι c)` for a uniform `r`. -/
theorem gq_transcript (x y : G) (c : C) :
    (guillouQuisquater G e ι).transcript x y c =
      (PMF.uniformOfFintype G).map fun r => (r ^ e, r * x ^ ι c) := by
  simp only [transcript, guillouQuisquater, PMF.map_comp]
  rfl

/-- **Completeness**: honest Guillou–Quisquater conversations accept. -/
theorem gq_complete : (guillouQuisquater G e ι).Complete fun (x : G) y => x ^ e = y := by
  intro x y hxy c tz htz
  rw [gq_transcript] at htz
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htz
  rw [gq_accepts_iff, ← hxy, mul_pow, ← pow_mul, ← pow_mul, mul_comm e]

/-- **Special soundness** (Shamir's trick): if `e` is coprime to `ι c - ι c'` for all distinct
challenges `c` and `c'`, then `gqExtract` computes an `e`-th root of `y` from two accepting
conversations with a common commitment and distinct challenges. -/
theorem gq_specialSoundness (hcop : ∀ c c' : C, c ≠ c' → Int.gcd e ((ι c : ℤ) - ι c') = 1) :
    (guillouQuisquater G e ι).SpecialSoundness (fun (x : G) y => x ^ e = y) (gqExtract e ι) := by
  intro y t c z c' z' hc hz hz'
  rw [gq_accepts_iff] at hz hz'
  have hq : (z / z') ^ (e : ℤ) = y ^ ((ι c : ℤ) - ι c') := by
    rw [div_zpow, zpow_natCast, zpow_natCast, hz, hz', mul_div_mul_left_eq_div, zpow_sub,
      zpow_natCast, zpow_natCast, div_eq_mul_inv]
  have hbez := Int.gcd_eq_gcd_ab (e : ℤ) ((ι c : ℤ) - ι c')
  rw [hcop c c' hc, Nat.cast_one] at hbez
  simp only [gqExtract]
  generalize (ι c : ℤ) - ι c' = d at hq hbez ⊢
  have key : ((z / z') ^ Int.gcdB e d) ^ (e : ℤ) = y ^ (d * Int.gcdB e d) := by
    rw [← zpow_mul, mul_comm, zpow_mul, hq, ← zpow_mul]
  rw [← zpow_natCast, mul_zpow, key, ← zpow_mul, mul_comm (Int.gcdA _ _), ← zpow_add, ← hbez,
    zpow_one]

/-- Special soundness for the challenges `Fin m`, `m` at most the least prime factor of `e`
(which covers composite exponents): distinct challenges differ by `0 < |c - c'| < m`, which is
coprime to `e`. -/
theorem gq_specialSoundness_fin_minFac {m : ℕ} (hm : m ≤ e.minFac) :
    (guillouQuisquater G e (fun c : Fin m => (c : ℕ))).SpecialSoundness
      (fun (x : G) y => x ^ e = y) (gqExtract e fun c : Fin m => (c : ℕ)) := by
  refine gq_specialSoundness e _ fun c c' hc => ?_
  have hne : ((c : ℕ) : ℤ) - (c' : ℕ) ≠ 0 :=
    sub_ne_zero.mpr fun h => hc (Fin.ext (Int.ofNat_inj.mp h))
  have hlt : (((c : ℕ) : ℤ) - (c' : ℕ)).natAbs < e.minFac := by
    omega
  exact Nat.gcd_eq_one_of_lt_minFac (Int.natAbs_ne_zero.mpr hne) hlt

/-- Special soundness for a prime exponent `e` and the challenges `Fin e`. -/
theorem gq_specialSoundness_fin_prime [Fact e.Prime] :
    (guillouQuisquater G e (fun c : Fin e => (c : ℕ))).SpecialSoundness
      (fun (x : G) y => x ^ e = y) (gqExtract e fun c : Fin e => (c : ℕ)) :=
  gq_specialSoundness_fin_minFac e (Nat.Prime.minFac_eq Fact.out).ge

/-- **Special honest-verifier zero knowledge**: `gqSimulate` outputs accepting conversations and,
for `y = x ^ e`, has the law of the honest transcript at every challenge. -/
theorem gq_specialHVZK :
    (guillouQuisquater G e ι).SpecialHVZK (fun (x : G) y => x ^ e = y) (gqSimulate e ι) where
  accepts y c tz htz := by
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htz
    rw [gq_accepts_iff, div_mul_cancel]
  transcript_eq x y hxy c := by
    rw [gq_transcript, gqSimulate]
    conv_lhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.mulRight (x ^ ι c)), PMF.map_comp]
    congr 1 with r : 1
    simp only [Function.comp_apply, Equiv.coe_mulRight, ← hxy, mul_pow, ← pow_mul,
      mul_comm e (ι c), mul_div_cancel_right]

/-- **Unique responses**: with at least one challenge, Guillou–Quisquater responses are unique
exactly when `x ↦ x ^ e` is injective. -/
theorem gq_uniqueResponses_iff [Nonempty C] :
    (guillouQuisquater G e ι).UniqueResponses ↔ Function.Injective fun x : G => x ^ e := by
  refine ⟨fun h z z' hzz' => ?_, fun h y t c z z' hz hz' => ?_⟩
  · obtain ⟨c⟩ := ‹Nonempty C›
    refine h 1 (z ^ e) c z z' ?_ ?_
    · rw [gq_accepts_iff, one_pow, mul_one]
    · rw [gq_accepts_iff, one_pow, mul_one]
      exact hzz'.symm
  · rw [gq_accepts_iff] at hz hz'
    exact h (hz.trans hz'.symm)

/-- If `e` is coprime to the order of `G`, Guillou–Quisquater responses are unique. -/
theorem gq_uniqueResponses_of_coprime (he : e.Coprime (Fintype.card G)) :
    (guillouQuisquater G e ι).UniqueResponses := by
  intro y t c z z' hz hz'
  rw [gq_accepts_iff] at hz hz'
  have hcard : (Nat.card G).Coprime e := by rw [Nat.card_eq_fintype_card]; exact he.symm
  exact (powCoprime hcard).injective (hz.trans hz'.symm)

/-- **Strong special soundness**: if `e` is coprime to the order of `G` and to every difference of
distinct challenge exponents, `gqExtract` extracts an `e`-th root from two accepting conversations
with a common commitment and distinct `(c, z)`. -/
theorem gq_strongSpecialSoundness (he : e.Coprime (Fintype.card G))
    (hcop : ∀ c c' : C, c ≠ c' → Int.gcd e ((ι c : ℤ) - ι c') = 1) :
    (guillouQuisquater G e ι).StrongSpecialSoundness (fun (x : G) y => x ^ e = y) (gqExtract e ι) :=
  (gq_specialSoundness e ι hcop).strong (gq_uniqueResponses_of_coprime e ι he)

end GuillouQuisquater

/-! ### Fiat–Shamir and Feige–Fiat–Shamir -/

section FiatShamir

/-- The Fiat–Shamir identification protocol: the Guillou–Quisquater protocol for square roots
with one-bit challenges. -/
noncomputable abbrev fiatShamirId (G : Type) [CommGroup G] [Fintype G] [DecidableEq G] :
    SigmaProtocol G G G Bool G :=
  guillouQuisquater G 2 Bool.toNat

variable {G : Type} [CommGroup G]

/-- The product of the entries `y i` at the positions where `c i` is set. -/
@[expose] def maskedProd {k : ℕ} (c : Fin k → Bool) (y : Fin k → G) : G :=
  ∏ i, if c i then y i else 1

/-- Squaring the masked product of square roots gives the masked product of the squares. -/
theorem maskedProd_pow_two {k : ℕ} (c : Fin k → Bool) (x : Fin k → G) :
    maskedProd c x ^ 2 = maskedProd c fun i => x i ^ 2 := by
  simp only [maskedProd, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases c i <;> simp

/-- The Feige–Fiat–Shamir extractor: the set `S` of positions where the challenges differ, and
`(z / z') * ∏_{¬ c i ∧ c' i} y i`, a square root of `∏_{i ∈ S} y i`. -/
@[expose] def ffsExtract {k : ℕ} (y : Fin k → G) (_ : G) (c : Fin k → Bool) (z : G)
    (c' : Fin k → Bool) (z' : G) : Finset (Fin k) × G :=
  (Finset.univ.filter fun i => c i ≠ c' i,
    z / z' * maskedProd (fun i => !c i && c' i) y)

end FiatShamir

section FeigeFiatShamir

/-- The Feige–Fiat–Shamir protocol for `k` square roots: commit to `r ^ 2` for a uniform `r`,
answer the challenge vector `c` with `r * ∏_{c i} x i`, and check
`z ^ 2 = t * ∏_{c i} y i`. -/
@[expose] noncomputable def feigeFiatShamir (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) : SigmaProtocol (Fin k → G) (Fin k → G) G (Fin k → Bool) G where
  State := G
  commit _ _ := (PMF.uniformOfFintype G).map fun r => (r ^ 2, r)
  respond x _ r c := r * maskedProd c x
  verify y t c z := decide (z ^ 2 = t * maskedProd c y)

variable {G : Type} [CommGroup G] [Fintype G]

/-- The Feige–Fiat–Shamir simulator: a uniform response `z` and the commitment
`z ^ 2 / ∏_{c i} y i`. -/
@[expose] noncomputable def ffsSimulate {k : ℕ} (y : Fin k → G) (c : Fin k → Bool) :
    PMF (G × G) :=
  (PMF.uniformOfFintype G).map fun z => (z ^ 2 / maskedProd c y, z)

variable [DecidableEq G]

/-- Special soundness of the Fiat–Shamir protocol: the two challenges differ by `± 1`. -/
theorem fiatShamirId_specialSoundness :
    (fiatShamirId G).SpecialSoundness (fun (x : G) y => x ^ 2 = y) (gqExtract 2 Bool.toNat) :=
  gq_specialSoundness 2 Bool.toNat fun c c' hc => by
    cases c <;> cases c' <;> first | exact absurd rfl hc | rfl

variable {k : ℕ}

/-- A Feige–Fiat–Shamir conversation accepts exactly when `z ^ 2 = t * ∏_{c i} y i`. -/
@[simp] theorem feigeFiatShamir_accepts_iff {y : Fin k → G} {t : G} {c : Fin k → Bool} {z : G} :
    (feigeFiatShamir G k).Accepts y t c z ↔ z ^ 2 = t * maskedProd c y := by
  simp only [Accepts, feigeFiatShamir, decide_eq_true_eq]

/-- An honest Feige–Fiat–Shamir transcript is `(r ^ 2, r * ∏_{c i} x i)` for a uniform `r`. -/
theorem feigeFiatShamir_transcript (x y : Fin k → G) (c : Fin k → Bool) :
    (feigeFiatShamir G k).transcript x y c =
      (PMF.uniformOfFintype G).map fun r => (r ^ 2, r * maskedProd c x) := by
  simp only [transcript, feigeFiatShamir, PMF.map_comp]
  rfl

/-- **Completeness** of the Feige–Fiat–Shamir protocol for the relation `∀ i, x i ^ 2 = y i`. -/
theorem feigeFiatShamir_complete :
    (feigeFiatShamir G k).Complete fun (x : Fin k → G) y => ∀ i, x i ^ 2 = y i := by
  intro x y hxy c tz htz
  rw [feigeFiatShamir_transcript] at htz
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htz
  rw [feigeFiatShamir_accepts_iff, mul_pow, maskedProd_pow_two]
  simp only [hxy]

/-- **Special honest-verifier zero knowledge** of the Feige–Fiat–Shamir protocol. -/
theorem feigeFiatShamir_specialHVZK :
    (feigeFiatShamir G k).SpecialHVZK (fun (x : Fin k → G) y => ∀ i, x i ^ 2 = y i)
      ffsSimulate where
  accepts y c tz htz := by
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htz
    rw [feigeFiatShamir_accepts_iff, div_mul_cancel]
  transcript_eq x y hxy c := by
    rw [feigeFiatShamir_transcript, ffsSimulate]
    conv_lhs =>
      rw [← PMF.uniformOfFintype_map_equiv (Equiv.mulRight (maskedProd c x)), PMF.map_comp]
    congr 1 with r : 1
    have hy : y = fun i => x i ^ 2 := funext fun i => (hxy i).symm
    simp only [Function.comp_apply, Equiv.coe_mulRight, hy, mul_pow, maskedProd_pow_two,
      mul_div_cancel_right]

/-- **Special soundness** of the Feige–Fiat–Shamir protocol: from two accepting conversations
with a common commitment and distinct challenge vectors, `ffsExtract` returns the nonempty set `S`
of positions where the challenges differ and a square root of `∏_{i ∈ S} y i`. -/
theorem feigeFiatShamir_specialSoundness :
    (feigeFiatShamir G k).SpecialSoundness
      (fun (w : Finset (Fin k) × G) y => w.fst.Nonempty ∧ w.snd ^ 2 = ∏ i ∈ w.fst, y i)
      ffsExtract := by
  intro y t c z c' z' hc hz hz'
  rw [feigeFiatShamir_accepts_iff] at hz hz'
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  · simp only [ffsExtract]
    rw [mul_pow, div_pow, hz, hz', mul_div_mul_left_eq_div, Finset.prod_filter, maskedProd,
      maskedProd, maskedProd, ← Finset.prod_div_distrib, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases c i <;> cases c' i <;> simp [sq]

end FeigeFiatShamir

end Cslib.Crypto.Protocols.SigmaProtocol
