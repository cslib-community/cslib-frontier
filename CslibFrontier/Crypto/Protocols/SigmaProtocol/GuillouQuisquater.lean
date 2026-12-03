/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.UniqueResponses
import CslibFrontier.Foundations.Algebra.Group.ZPowCoprime
import CslibFrontier.Probability.PMF
import Mathlib.GroupTheory.OrderOfElement

/-!
# The Guillou–Quisquater and Feige–Fiat–Shamir Sigma protocols: exact algebraic steps

This module states three root-knowledge protocols as `SigmaProtocol`s over an arbitrary finite
commutative group and proves exact algebraic properties of each single protocol: completeness,
special soundness with an explicit extractor, and special honest-verifier zero knowledge with an
explicit simulator. These are intermediate steps. The module has no efficiency statement, no
family of RSA moduli and no hardness assumption, so it does not reach the corresponding results
of [BonehShoup2023] (Theorem 19.13 and Exercise 19.14(d)). The efficiency and RSA-family
endpoints are open and tracked in #5770.

The Guillou–Quisquater protocol (Guillou and Quisquater, CRYPTO 1988) proves knowledge of an
`e`-th root `x` of a public `y = x ^ e` in a finite commutative group `G`, such as the unit group
`(ZMod N)ˣ` of an RSA modulus, whose order the verifier need not know. The prover commits to
`t = r ^ e` for a uniform `r`, answers the challenge `c` with `z = r * x ^ ι c`, and the verifier
checks `z ^ e = t * y ^ ι c`. Here `ι : C → ℕ` maps challenges to exponents. In a fixed group:

* `gq_complete`: honest conversations accept.
* `gq_specialSoundness`: if `e` is coprime to `ι c - ι c'` for all distinct challenges, then
  Shamir's trick extracts an `e`-th root from two accepting conversations with a common commitment:
  with `a * e + b * (ι c - ι c') = 1`, the root is `y ^ a * (z / z') ^ b` (`gqExtract`). This
  holds for `C = Fin e` with `e` prime (`gq_specialSoundness_fin_prime`) and, for composite
  exponents, for `C = Fin m` with `m` at most the least prime factor of `e`
  (`gq_specialSoundness_fin_minFac`).
* `gq_specialHVZK`: the simulator draws a uniform response `z` and sets `t = z ^ e / y ^ ι c`.
* `gq_uniqueResponses_iff`: responses are unique exactly when `x ↦ x ^ e` is injective, for
  instance when `e` is coprime to the order of `G` (`gq_uniqueResponses_of_coprime`).

The Fiat–Shamir identification protocol ([FiatShamir1986]) is the case `e = 2` with one-bit
challenges (`fiatShamirId`, `fiatShamirId_specialSoundness`).

The Feige–Fiat–Shamir protocol (Feige, Fiat and Shamir, J. Cryptology 1988) concerns `k` public
squares `y i` with a challenge vector `c : Fin k → Bool` (`feigeFiatShamir`). It uses a single
commitment `r ^ 2` and the single response `r * ∏_{c i} x i`. It is not the `k`-fold
`parallelRepetition` of `fiatShamirId`, which has `k` commitments and `k` responses. Accordingly
its special soundness is weaker than knowledge of every root: two accepting conversations with a
common commitment and distinct challenge vectors yield a square root of the product of the `y i`
over the nonempty set of positions where the challenges differ
(`feigeFiatShamir_specialSoundness`). The protocol is complete and special honest-verifier zero
knowledge for the relation `∀ i, x i ^ 2 = y i`.

## Scope

The protocols are stated over an arbitrary finite commutative group, not over `ZMod N` for an RSA
modulus `N = p * q`: the group is the unit group, and non-units of `ZMod N` are outside the model.
The results are exact statements about single protocols in one fixed group, in the style of
`CslibFrontier.Crypto.Protocols.SigmaProtocol.Basic`. Extractors and simulators are functions and
distributions with no running-time bound, there is no security parameter, and nothing is assumed
or proved about the hardness of taking roots (in particular there is no RSA assumption). No
theorem or page numbers of the original papers are cited.

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.guillouQuisquater`, `gqExtract`, `gqSimulate`.
* `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirId`.
* `Cslib.Crypto.Protocols.SigmaProtocol.feigeFiatShamir`, `ffsExtract`, `ffsSimulate`.

## Main results

All are exact statements about one protocol in a fixed finite commutative group, without
efficiency or hardness content (see #5770).

* `Cslib.Crypto.Protocols.SigmaProtocol.gq_complete`, `gq_specialSoundness`,
  `gq_specialSoundness_fin_prime`, `gq_specialSoundness_fin_minFac`, `gq_specialHVZK`,
  `gq_uniqueResponses_iff`, `gq_uniqueResponses_of_coprime`.
* `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirId_specialSoundness`.
* `Cslib.Crypto.Protocols.SigmaProtocol.feigeFiatShamir_complete`,
  `feigeFiatShamir_specialHVZK`, `feigeFiatShamir_specialSoundness`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]
* [A. Fiat, A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and
  Signature Problems*][FiatShamir1986]
* L. C. Guillou and J.-J. Quisquater, *A "Paradoxical" Identity-Based Signature Scheme Resulting
  from Zero-Knowledge*, CRYPTO 1988.
* U. Feige, A. Fiat and A. Shamir, *Zero-Knowledge Proofs of Identity*, J. Cryptology, 1988.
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

/-- **Completeness** in a fixed finite commutative group: honest Guillou–Quisquater conversations
accept. -/
theorem gq_complete : (guillouQuisquater G e ι).Complete fun (x : G) y => x ^ e = y := by
  intro x y hxy c tz htz
  rw [gq_transcript] at htz
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htz
  rw [gq_accepts_iff, ← hxy, mul_pow, ← pow_mul, ← pow_mul, mul_comm e]

/-- **Special soundness** (Shamir's trick), as an exact statement in a fixed group: if `e` is
coprime to `ι c - ι c'` for all distinct challenges `c` and `c'`, then `gqExtract` computes an
`e`-th root of `y` from two accepting conversations with a common commitment and distinct
challenges. The root identity is `Commute.zpow_mul_zpow_zpow_eq_right`. No running time is claimed
for the extractor. -/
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
  rw [← zpow_natCast]
  exact (Commute.all _ _).zpow_mul_zpow_zpow_eq_right hbez.symm hq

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

/-- **Special honest-verifier zero knowledge**, as an exact equality of distributions in a fixed
group: `gqSimulate` outputs accepting conversations and, for `y = x ^ e`, has the law of the
honest transcript at every challenge. No running time is claimed for the simulator. -/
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

end GuillouQuisquater

/-! ### The Fiat–Shamir identification protocol -/

section FiatShamir

/-- The Fiat–Shamir identification protocol: the Guillou–Quisquater protocol for square roots
with one-bit challenges. -/
noncomputable abbrev fiatShamirId (G : Type) [CommGroup G] [Fintype G] [DecidableEq G] :
    SigmaProtocol G G G Bool G :=
  guillouQuisquater G 2 Bool.toNat

/-- Special soundness of the Fiat–Shamir protocol in a fixed group: the two challenges differ by
`± 1`. -/
theorem fiatShamirId_specialSoundness {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] :
    (fiatShamirId G).SpecialSoundness (fun (x : G) y => x ^ 2 = y) (gqExtract 2 Bool.toNat) :=
  gq_specialSoundness 2 Bool.toNat fun c c' hc => by
    cases c <;> cases c' <;> first | exact absurd rfl hc | rfl

end FiatShamir

/-! ### The Feige–Fiat–Shamir protocol -/

section FeigeFiatShamir

/-- The Feige–Fiat–Shamir protocol for `k` public squares: commit to `r ^ 2` for a uniform `r`,
answer the challenge vector `c` with `r * ∏_{c i} x i`, and check
`z ^ 2 = t * ∏_{c i} y i`. There is one commitment and one response for all `k` positions. -/
@[expose] noncomputable def feigeFiatShamir (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) : SigmaProtocol (Fin k → G) (Fin k → G) G (Fin k → Bool) G where
  State := G
  commit _ _ := (PMF.uniformOfFintype G).map fun r => (r ^ 2, r)
  respond x _ r c := r * ∏ i with c i, x i
  verify y t c z := decide (z ^ 2 = t * ∏ i with c i, y i)

variable {G : Type} [CommGroup G] {k : ℕ}

/-- The Feige–Fiat–Shamir extractor: the set `S` of positions where the challenges differ, and
`(z / z') * ∏_{¬ c i ∧ c' i} y i`, a square root of `∏_{i ∈ S} y i`. -/
@[expose] def ffsExtract (y : Fin k → G) (_ : G) (c : Fin k → Bool) (z : G)
    (c' : Fin k → Bool) (z' : G) : Finset (Fin k) × G :=
  (Finset.univ.filter fun i => c i ≠ c' i, z / z' * ∏ i with ¬ c i ∧ c' i, y i)

variable [Fintype G]

/-- The Feige–Fiat–Shamir simulator: a uniform response `z` and the commitment
`z ^ 2 / ∏_{c i} y i`. -/
@[expose] noncomputable def ffsSimulate (y : Fin k → G) (c : Fin k → Bool) : PMF (G × G) :=
  (PMF.uniformOfFintype G).map fun z => (z ^ 2 / ∏ i with c i, y i, z)

variable [DecidableEq G]

/-- A Feige–Fiat–Shamir conversation accepts exactly when `z ^ 2 = t * ∏_{c i} y i`. -/
@[simp] theorem feigeFiatShamir_accepts_iff {y : Fin k → G} {t : G} {c : Fin k → Bool} {z : G} :
    (feigeFiatShamir G k).Accepts y t c z ↔ z ^ 2 = t * ∏ i with c i, y i := by
  simp only [Accepts, feigeFiatShamir, decide_eq_true_eq]

/-- An honest Feige–Fiat–Shamir transcript is `(r ^ 2, r * ∏_{c i} x i)` for a uniform `r`. -/
theorem feigeFiatShamir_transcript (x y : Fin k → G) (c : Fin k → Bool) :
    (feigeFiatShamir G k).transcript x y c =
      (PMF.uniformOfFintype G).map fun r => (r ^ 2, r * ∏ i with c i, x i) := by
  simp only [transcript, feigeFiatShamir, PMF.map_comp]
  rfl

/-- **Completeness** of the Feige–Fiat–Shamir protocol in a fixed group, for the relation
`∀ i, x i ^ 2 = y i`. -/
theorem feigeFiatShamir_complete :
    (feigeFiatShamir G k).Complete fun (x : Fin k → G) y => ∀ i, x i ^ 2 = y i := by
  intro x y hxy c tz htz
  rw [feigeFiatShamir_transcript] at htz
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htz
  rw [feigeFiatShamir_accepts_iff, mul_pow, ← Finset.prod_pow]
  simp only [hxy]

/-- **Special honest-verifier zero knowledge** of the Feige–Fiat–Shamir protocol, as an exact
equality of distributions in a fixed group. No running time is claimed for the simulator. -/
theorem feigeFiatShamir_specialHVZK :
    (feigeFiatShamir G k).SpecialHVZK (fun (x : Fin k → G) y => ∀ i, x i ^ 2 = y i)
      ffsSimulate where
  accepts y c tz htz := by
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htz
    rw [feigeFiatShamir_accepts_iff, div_mul_cancel]
  transcript_eq x y hxy c := by
    rw [feigeFiatShamir_transcript, ffsSimulate]
    conv_lhs =>
      rw [← PMF.uniformOfFintype_map_equiv (Equiv.mulRight (∏ i with c i, x i)), PMF.map_comp]
    congr 1 with r : 1
    have hy : y = fun i => x i ^ 2 := funext fun i => (hxy i).symm
    simp only [Function.comp_apply, Equiv.coe_mulRight, hy, mul_pow, Finset.prod_pow,
      mul_div_cancel_right]

/-- **Special soundness** of the Feige–Fiat–Shamir protocol, as an exact statement in a fixed
group: from two accepting conversations with a common commitment and distinct challenge vectors,
`ffsExtract` returns the nonempty set `S` of positions where the challenges differ and a square
root of `∏_{i ∈ S} y i`. This is knowledge of a root of one subset product, not of every `y i`,
and no running time is claimed for the extractor. -/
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
    rw [mul_pow, div_pow, hz, hz', mul_div_mul_left_eq_div, ← Finset.prod_pow]
    simp only [Finset.prod_filter]
    rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases c i <;> cases c' i <;> simp [sq]

end FeigeFiatShamir

end Cslib.Crypto.Protocols.SigmaProtocol
