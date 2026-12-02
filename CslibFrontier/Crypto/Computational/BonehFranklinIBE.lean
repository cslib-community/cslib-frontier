/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
import Mathlib.Algebra.Field.ZMod

/-!
# Boneh–Franklin `BasicIdent` Pairing-Based IBE: Algebraic and Exact-PMF Core

This module formalizes the fixed-group algebraic core and exact finite-`PMF` ephemeral-component
uniformity of Boneh and Franklin's `BasicIdent` identity-based encryption scheme in the
asymmetric `ZMod q`-bilinear pairing setting `(G₁, G₂, GT)` (which specializes to the symmetric
setting `G₁ = G₂`). Groups `G₁`, `G₂`, and `GT` are written additively as `ZMod q`-modules.

Master secret key `s : ZMod q` induces master public key `mpk s = s • g₁ : G₁` and identity
secret key `extractKey s qid = s • qid : G₂` for mapped identity point `qid : G₂`. Encryption
of message `m : M` with randomness `r : ZMod q` under mask function `H : GT → M` outputs
`⟨r • g₁, m + H (r • pair pk qid)⟩`, and decryption recovers `ct.v - H (pair ct.u sk)`.

## Main definitions

* `Cslib.Crypto.BonehFranklinIBE.Params`: public pairing parameters `(g₁, pair)` over additive
  `ZMod q`-modules `(G₁, G₂, GT)`.
* `Cslib.Crypto.BonehFranklinIBE.Ciphertext`: ciphertext pair `(u, v)` with decidable equality.
* `Cslib.Crypto.BonehFranklinIBE.Params.mpk`: master public key `s • P.g₁`.
* `Cslib.Crypto.BonehFranklinIBE.extractKey`: user secret key `s • qid`.
* `Cslib.Crypto.BonehFranklinIBE.Params.encrypt`: `BasicIdent` encryption
  `⟨r • P.g₁, m + H (r • P.pair pk qid)⟩`.
* `Cslib.Crypto.BonehFranklinIBE.Params.decrypt`: `BasicIdent` decryption
  `ct.v - H (P.pair ct.u sk)`.

## Main results

* `Cslib.Crypto.BonehFranklinIBE.Params.decrypt_encrypt`: decryption completeness over any
  modulus `q : ℕ`.
* `Cslib.Crypto.BonehFranklinIBE.Params.pair_extractKey`: pairing verification equation
  `P.pair P.g₁ (extractKey s qid) = P.pair (P.mpk s) qid`.
* `Cslib.Crypto.BonehFranklinIBE.Params.eq_extractKey_of_pair_eq`: uniqueness of `extractKey`
  under right-nondegeneracy at `P.g₁` for any `q : ℕ`.
* `Cslib.Crypto.BonehFranklinIBE.Params.decrypt_encrypt_ne_of_pair_ne`: wrong-key /
  wrong-identity decryption failure over prime order `q` when `H` is injective, `r ≠ 0`, and
  `P.pair P.g₁ sk ≠ P.pair pk qid`.
* `Cslib.Crypto.BonehFranklinIBE.Params.map_encrypt_u_uniform`: exact `PMF` uniformity of the
  ephemeral component `(P.encrypt H pk qid r m).u` for prime `q`, `|G₁| = q`, and `P.g₁ ≠ 0`.

## Scope

* Only the fixed-group algebraic core and exact finite-`PMF` uniformity of `ct.u = r • P.g₁`
  are formalized here (without joint `(ct.u, ct.v)` uniformity or idealized mask stand-ins).
* Compared to Boneh and Franklin's `BasicIdent` (CRYPTO 2001 / SIAM J. Comput., 2003):
  (a) bitwise XOR on `{0,1}^n` is generalized to an additive group `(M, +, -)`,
  (b) identity hashing `H₁ : {0,1}* → G₂*` is factored out via direct `qid : G₂` inputs
  (`qid ≠ 0` is not enforced by type), and
  (c) randomness `r : ZMod q` includes `r = 0` (whereas Boneh–Franklin draws `r ∈ ℤ_q*`).
* No primary-source section, theorem, or page locators are claimed in this standalone algebraic
  module (no `register_result` entry is included). Asymptotic IBE / IND-ID-CPA security
  definitions, bilinear Diffie–Hellman reductions, random-oracle programming, Fujisaki–Okamoto
  `FullIdent` CCA strengthening, and explicit elliptic-curve pairings are out of scope (cf.
  `Cslib.Crypto.IBE`, `Cslib.Crypto.Encryption.WordIBE`, and `Cslib.Crypto.PairingGroupFamily`).

## References

* Dan Boneh and Matthew Franklin, *Identity-Based Encryption from the Weil Pairing*, CRYPTO
  2001 / SIAM J. Comput., 2003.
-/

public section

namespace Cslib.Crypto.BonehFranklinIBE

open Cslib.Probability

section PairingCore

/-- Public pairing parameters for Boneh–Franklin `BasicIdent` over additive `ZMod q`-modules. -/
structure Params (q : ℕ) (G₁ G₂ GT : Type*) [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
    [Module (ZMod q) G₁] [Module (ZMod q) G₂] [Module (ZMod q) GT] where
  /-- Fixed generator in the first source group `G₁`. -/
  g₁ : G₁
  /-- Bilinear pairing `G₁ × G₂ → GT`. -/
  pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT

/-- Boneh–Franklin `BasicIdent` ciphertext `(u, v) = (r • g₁, m + H(r • e(pk, qid)))`. -/
@[ext] structure Ciphertext (G₁ M : Type*) where
  /-- Ephemeral group element `r • g₁`. -/
  u : G₁
  /-- Masked message `m + H(r • pair pk qid)`. -/
  v : M

instance instDecidableEqCiphertext {G₁ M : Type*} [DecidableEq G₁] [DecidableEq M] :
    DecidableEq (Ciphertext G₁ M) := fun a b =>
  decidable_of_iff (a.u = b.u ∧ a.v = b.v) Ciphertext.ext_iff.symm

/-- Identity secret key `s • qid` extracted from master secret `s : ZMod q` and `qid : G₂`. -/
@[expose] def extractKey {q : ℕ} {G₂ : Type*} [AddCommGroup G₂] [Module (ZMod q) G₂]
    (s : ZMod q) (qid : G₂) : G₂ :=
  s • qid

namespace Params

variable {q : ℕ} {G₁ G₂ GT : Type*}
variable [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
variable [Module (ZMod q) G₁] [Module (ZMod q) G₂] [Module (ZMod q) GT]
variable (P : Params q G₁ G₂ GT)

/-- Master public key `s • P.g₁` for master secret key `s : ZMod q`. -/
@[expose] def mpk (s : ZMod q) : G₁ :=
  s • P.g₁

/-- `BasicIdent` encryption of `m` to `(pk, qid)` using randomness `r : ZMod q`. -/
@[expose] def encrypt {M : Type*} [Add M] (H : GT → M) (pk : G₁) (qid : G₂) (r : ZMod q)
    (m : M) : Ciphertext G₁ M :=
  ⟨r • P.g₁, m + H (r • P.pair pk qid)⟩

/-- `BasicIdent` decryption of ciphertext `ct` using identity secret key `sk`. -/
@[expose] def decrypt {M : Type*} [Sub M] (H : GT → M) (sk : G₂) (ct : Ciphertext G₁ M) : M :=
  ct.v - H (P.pair ct.u sk)

/-- Correctness of `BasicIdent` decryption for arbitrary modulus `q : ℕ`. -/
theorem decrypt_encrypt {M : Type*} [AddGroup M] (H : GT → M) (s : ZMod q) (qid : G₂)
    (r : ZMod q) (m : M) :
    P.decrypt H (extractKey s qid) (P.encrypt H (P.mpk s) qid r m) = m := by
  rw [decrypt, encrypt, extractKey, mpk, map_smul, LinearMap.smul_apply, map_smul, map_smul,
    LinearMap.smul_apply, smul_comm, add_sub_cancel_right]

/-- Pairing identity relating `extractKey s qid` and `mpk s`. -/
theorem pair_extractKey (s : ZMod q) (qid : G₂) :
    P.pair P.g₁ (extractKey s qid) = P.pair (P.mpk s) qid := by
  rw [extractKey, mpk, map_smul, map_smul, LinearMap.smul_apply]

/-- Uniqueness of `extractKey` under right-nondegeneracy at `P.g₁` for arbitrary `q : ℕ`. -/
theorem eq_extractKey_of_pair_eq (hnd : ∀ y : G₂, P.pair P.g₁ y = 0 → y = 0)
    {s : ZMod q} {qid sk : G₂} (h : P.pair P.g₁ sk = P.pair (P.mpk s) qid) :
    sk = extractKey s qid := by
  rw [← P.pair_extractKey s qid, ← sub_eq_zero, ← map_sub] at h
  exact sub_eq_zero.mp (hnd _ h)

/-- Wrong-key / wrong-identity decryption failure over prime order `q` when `H` is injective,
`r ≠ 0`, and `P.pair P.g₁ sk ≠ P.pair pk qid`. -/
theorem decrypt_encrypt_ne_of_pair_ne [Fact q.Prime] {M : Type*} [AddGroup M] {H : GT → M}
    (hH : Function.Injective H) {pk : G₁} {qid sk : G₂}
    (hpair : P.pair P.g₁ sk ≠ P.pair pk qid) {r : ZMod q} (hr : r ≠ 0) (m : M) :
    P.decrypt H sk (P.encrypt H pk qid r m) ≠ m := by
  intro hdec
  rw [decrypt, encrypt, sub_eq_iff_eq_add] at hdec
  have hzero : r • (P.pair P.g₁ sk - P.pair pk qid) = 0 := by
    rw [smul_sub, sub_eq_zero, ← LinearMap.smul_apply, ← map_smul]
    exact hH (add_left_cancel hdec.symm)
  rcases smul_eq_zero.mp hzero with hr0 | hp0
  · exact hr hr0
  · exact hpair (sub_eq_zero.mp hp0)

/-- Exact `PMF` uniformity of the ephemeral component `ct.u = r • P.g₁` for prime `q`,
`|G₁| = q`, and `P.g₁ ≠ 0`. -/
theorem map_encrypt_u_uniform [Fact q.Prime] [Fintype G₁] (hcard : Fintype.card G₁ = q)
    (hg₁ : P.g₁ ≠ 0) {M : Type*} [Add M] (H : GT → M) (pk : G₁) (qid : G₂) (m : M) :
    (PMF.uniformOfFintype (ZMod q)).map (fun r => (P.encrypt H pk qid r m).u) =
      PMF.uniformOfFintype G₁ :=
  PMF.uniformOfFintype_map_equiv <| Equiv.ofBijective _ <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨smul_left_injective (ZMod q) hg₁, by rw [ZMod.card, hcard]⟩

end Params

end PairingCore

end Cslib.Crypto.BonehFranklinIBE
