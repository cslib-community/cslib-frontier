/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.ElGamal.Algebra
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Module.Defs
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic

/-!
# ElGamal Re-Encryption Mix-Nets and Additive Homomorphic Tallying

This module formalizes the algebraic and exact-`PMF` core of re-encryption mix-nets built on
ElGamal encryption (Chaum, *Untraceable Electronic Mail, Return Addresses, and Digital
Pseudonyms*, CACM 1981; Park, Itoh, and Kurosawa, *Efficient Anonymous Channel and All/Nothing
Election Scheme*, EUROCRYPT 1993) and of additively homomorphic ballot tallying (Cramer, Gennaro,
and Schoenmakers, *A Secure and Optimally Efficient Multi-Authority Election Scheme*, EUROCRYPT
1997), over an additive `ZMod q`-module `G` with generator `g` and public key `pk = sk • g`.

A ciphertext is a pair `⟨c₁, c₂⟩ = ⟨r • g, r • pk + m⟩`, decrypted as `c₂ - sk • c₁`; both
operations are `Cslib.Crypto.ElGamal.encrypt` and `Cslib.Crypto.ElGamal.decrypt`, read through a
named ciphertext structure. Re-encryption adds a fresh encryption of `0`, and a mix server applies
a secret permutation `π` together with fresh randomness `r i` to a whole vector of ciphertexts.

## Main definitions

* `Cslib.Crypto.Protocols.ElGamalMixnet.Ciphertext`: ElGamal ciphertexts `⟨c₁, c₂⟩`, with
  componentwise addition (`AddCommMonoid`).
* `Cslib.Crypto.Protocols.ElGamalMixnet.enc`, `Cslib.Crypto.Protocols.ElGamalMixnet.dec`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.decHom`: encryption, decryption, and decryption as an
  additive monoid homomorphism.
* `Cslib.Crypto.Protocols.ElGamalMixnet.reEnc`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.shuffle`: re-encryption and one mix step
  `shuffle g pk π r cts i = reEnc g pk (r i) (cts (π i))`.
* `Cslib.Crypto.Protocols.ElGamalMixnet.reEncDist`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.shuffleDist`: re-encryption under uniform randomness, and
  a mix step under a uniform permutation and uniform randomness.
* `Cslib.Crypto.Protocols.ElGamalMixnet.decFiber`: all ciphertexts decrypting to a given plaintext.

## Main results

* `Cslib.Crypto.Protocols.ElGamalMixnet.dec_enc`, `Cslib.Crypto.Protocols.ElGamalMixnet.dec_reEnc`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.reEnc_reEnc`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.reEnc_enc`: correctness and composition of re-encryption.
* `Cslib.Crypto.Protocols.ElGamalMixnet.map_dec_shuffle`: the multiset of decryptions is invariant
  under every mix step, and `Cslib.Crypto.Protocols.ElGamalMixnet.shuffle_shuffle` composes two
  mix steps into one.
* `Cslib.Crypto.Protocols.ElGamalMixnet.enc_add`, `Cslib.Crypto.Protocols.ElGamalMixnet.sum_enc`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.dec_sum`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.dec_sum_enc_smul`: additive homomorphism and ballot tallying
  `dec sk (∑ i ∈ s, enc g (sk • g) (v i • g) (r i)) = (∑ i ∈ s, v i) • g`.
* `Cslib.Crypto.Protocols.ElGamalMixnet.exists_reEnc_eq`: when `c ↦ c • g` is surjective, any two
  ciphertexts with the same decryption are related by a re-encryption.
* `Cslib.Crypto.Protocols.ElGamalMixnet.reEncDist_eq_of_dec_eq`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.reEncDist_eq_uniformOfFinset`: the re-encryption law
  depends only on the plaintext; in a group of prime order `q` with `g ≠ 0` it is uniform on
  `decFiber sk (dec sk ct)`.
* `Cslib.Crypto.Protocols.ElGamalMixnet.shuffleDist_eq_of_perm`: two input vectors whose
  decryptions agree up to a permutation produce the same output law of a mix step.

## Scope

All statements are exact and unconditional: they hold for every secret key, so the anonymity
statements hold even against an observer who knows `sk`. The hiding statements require `c ↦ c • g`
to be surjective (or, for the uniform law, `g ≠ 0` in a group of prime order `q`); a degenerate
generator `g = 0` leaves `c₁` unchanged by re-encryption.

Semantic security of ElGamal under DDH, zero-knowledge proofs of correct shuffling (Neff;
Furukawa–Sako; Bayer–Groth), robustness against malicious mix servers, threshold decryption, and the
small-message discrete-logarithm extraction needed to read off a tally `(∑ i, v i) • g` are out of
scope. Encryption and decryption are the single-module operations of
`CslibFrontier.Crypto.Computational.ElGamal.Algebra`, which the `PrimeOrderGroupFamily` scheme in
`CslibFrontier.Crypto.Computational.ElGamal` also uses; this module adds a named ciphertext
structure with componentwise addition, re-encryption, and mixing.
-/

public section

namespace Cslib.Crypto.Protocols.ElGamalMixnet

open Cslib.Probability

/-! ### Ciphertexts -/

/-- An ElGamal ciphertext `⟨c₁, c₂⟩`. -/
@[ext]
structure Ciphertext (G : Type*) where
  /-- Ephemeral component `c₁ = r • g`. -/
  c₁ : G
  /-- Masked component `c₂ = r • pk + m`. -/
  c₂ : G

namespace Ciphertext

variable {G : Type*}

/-- Handwritten decidable equality so client modules can evaluate ciphertexts with `decide`. -/
instance instDecidableEq [DecidableEq G] : DecidableEq (Ciphertext G)
  | ⟨a₁, a₂⟩, ⟨b₁, b₂⟩ =>
    if h₁ : a₁ = b₁ then
      if h₂ : a₂ = b₂ then isTrue (by subst h₁ h₂; rfl)
      else isFalse fun h => h₂ (by cases h; rfl)
    else isFalse fun h => h₁ (by cases h; rfl)

/-- Ciphertexts are pairs of group elements. -/
@[expose] def equivProd : Ciphertext G ≃ G × G where
  toFun c := (c.c₁, c.c₂)
  invFun
    | (a, b) => ⟨a, b⟩
  left_inv _ := rfl
  right_inv
    | (_, _) => rfl

/-- Finitely many ciphertexts over a finite group. -/
instance instFintype [Fintype G] : Fintype (Ciphertext G) :=
  Fintype.ofEquiv (G × G) equivProd.symm

section Add

variable [AddCommMonoid G]

/-- Componentwise addition of ciphertexts (the ElGamal homomorphism). -/
instance instAdd : Add (Ciphertext G) := ⟨fun a b => ⟨a.c₁ + b.c₁, a.c₂ + b.c₂⟩⟩

/-- The zero ciphertext `⟨0, 0⟩`. -/
instance instZero : Zero (Ciphertext G) := ⟨⟨0, 0⟩⟩

/-- Ciphertexts form an additive commutative monoid under componentwise addition. -/
instance instAddCommMonoid : AddCommMonoid (Ciphertext G) where
  add_assoc a b c := Ciphertext.ext (add_assoc a.c₁ b.c₁ c.c₁) (add_assoc a.c₂ b.c₂ c.c₂)
  zero_add a := Ciphertext.ext (zero_add a.c₁) (zero_add a.c₂)
  add_zero a := Ciphertext.ext (add_zero a.c₁) (add_zero a.c₂)
  add_comm a b := Ciphertext.ext (add_comm a.c₁ b.c₁) (add_comm a.c₂ b.c₂)
  nsmul := nsmulRec

/-- `equivProd` turns ciphertext addition into addition of pairs. -/
theorem equivProd_add (a b : Ciphertext G) : equivProd (a + b) = equivProd a + equivProd b :=
  rfl

end Add

end Ciphertext

/-! ### Encryption, decryption, and re-encryption -/

section Algebra

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- ElGamal encryption `⟨r • g, r • pk + m⟩` of `m` under `pk` with randomness `r`
(`Cslib.Crypto.ElGamal.encrypt` as a ciphertext). -/
@[expose] def enc (g pk m : G) (r : ZMod q) : Ciphertext G :=
  Ciphertext.equivProd.symm (ElGamal.encrypt g pk m r)

/-- ElGamal decryption `c₂ - sk • c₁` (`Cslib.Crypto.ElGamal.decrypt` of the ciphertext). -/
@[expose] def dec (sk : ZMod q) (ct : Ciphertext G) : G :=
  ElGamal.decrypt sk (Ciphertext.equivProd ct)

/-- Decryption as an additive monoid homomorphism from ciphertexts to plaintexts. -/
@[expose] def decHom (sk : ZMod q) : Ciphertext G →+ G where
  toFun := dec sk
  map_zero' := ElGamal.decrypt_zero sk
  map_add' a b := ElGamal.decrypt_add sk (Ciphertext.equivProd a) (Ciphertext.equivProd b)

/-- Re-encryption `ct + enc g pk 0 r`: add a fresh encryption of `0` with randomness `r`. -/
@[expose] def reEnc (g pk : G) (r : ZMod q) (ct : Ciphertext G) : Ciphertext G :=
  ct + enc g pk 0 r

/-- One mix step: permute the input vector by `π` and re-encrypt position `i` with `r i`. -/
@[expose] def shuffle {n : ℕ} (g pk : G) (π : Equiv.Perm (Fin n)) (r : Fin n → ZMod q)
    (cts : Fin n → Ciphertext G) : Fin n → Ciphertext G :=
  fun i => reEnc g pk (r i) (cts (π i))

/-- **Correctness**: `dec sk (enc g (sk • g) m r) = m`. -/
theorem dec_enc (g m : G) (sk r : ZMod q) : dec sk (enc g (sk • g) m r) = m := by
  rw [dec, enc, Equiv.apply_symm_apply]
  exact ElGamal.decrypt_encrypt g m sk r

/-- **Additive homomorphism**: adding encryptions adds plaintexts and randomness. -/
theorem enc_add (g pk m₁ m₂ : G) (r₁ r₂ : ZMod q) :
    enc g pk m₁ r₁ + enc g pk m₂ r₂ = enc g pk (m₁ + m₂) (r₁ + r₂) := by
  apply Ciphertext.equivProd.injective
  rw [Ciphertext.equivProd_add]
  simp only [enc, Equiv.apply_symm_apply]
  exact ElGamal.encrypt_add g pk m₁ m₂ r₁ r₂

/-- **Re-encryption preserves the plaintext** under `pk = sk • g`. -/
theorem dec_reEnc (g : G) (sk r : ZMod q) (ct : Ciphertext G) :
    dec sk (reEnc g (sk • g) r ct) = dec sk ct := by
  change decHom sk (ct + enc g (sk • g) 0 r) = dec sk ct
  rw [map_add]
  change dec sk ct + dec sk (enc g (sk • g) 0 r) = dec sk ct
  rw [dec_enc, add_zero]

/-- Sequential re-encryptions add their randomness. -/
theorem reEnc_reEnc (g pk : G) (r₁ r₂ : ZMod q) (ct : Ciphertext G) :
    reEnc g pk r₂ (reEnc g pk r₁ ct) = reEnc g pk (r₁ + r₂) ct := by
  simp only [reEnc, add_assoc, enc_add, add_zero]

/-- Re-encrypting a fresh encryption yields a fresh encryption with summed randomness. -/
theorem reEnc_enc (g pk m : G) (r r' : ZMod q) :
    reEnc g pk r' (enc g pk m r) = enc g pk m (r + r') := by
  rw [reEnc, enc_add, add_zero]

/-- **Mix-net correctness**: for every permutation `π` and every randomness vector `r`, the
multiset of decryptions of `shuffle g (sk • g) π r cts` equals that of `cts`. -/
theorem map_dec_shuffle {n : ℕ} (g : G) (sk : ZMod q) (π : Equiv.Perm (Fin n))
    (r : Fin n → ZMod q) (cts : Fin n → Ciphertext G) :
    (Finset.univ.val.map fun i => dec sk (shuffle g (sk • g) π r cts i)) =
      Finset.univ.val.map fun i => dec sk (cts i) := by
  simp only [shuffle, dec_reEnc]
  rw [show (fun i => dec sk (cts (π i))) = (fun i => dec sk (cts i)) ∘ π from rfl,
    ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- **Multi-mix composition**: two mix steps are one mix step with the composed permutation
`π₂.trans π₁` and the permuted sum of randomness. -/
theorem shuffle_shuffle {n : ℕ} (g pk : G) (π₁ π₂ : Equiv.Perm (Fin n))
    (r₁ r₂ : Fin n → ZMod q) (cts : Fin n → Ciphertext G) :
    shuffle g pk π₂ r₂ (shuffle g pk π₁ r₁ cts) =
      shuffle g pk (π₂.trans π₁) (fun i => r₁ (π₂ i) + r₂ i) cts :=
  funext fun i => reEnc_reEnc g pk (r₁ (π₂ i)) (r₂ i) (cts (π₁ (π₂ i)))

/-- The sum of encryptions over `s` is an encryption of the summed plaintexts with the summed
randomness. -/
theorem sum_enc {ι : Type*} (s : Finset ι) (g pk : G) (m : ι → G) (r : ι → ZMod q) :
    ∑ i ∈ s, enc g pk (m i) (r i) = enc g pk (∑ i ∈ s, m i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Finset.sum_empty]
    refine Ciphertext.ext ?_ ?_
    · change (0 : G) = (0 : ZMod q) • g
      rw [zero_smul]
    · change (0 : G) = (0 : ZMod q) • pk + 0
      rw [zero_smul, add_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, enc_add, Finset.sum_insert ha, Finset.sum_insert ha]

/-- **Homomorphic tallying**: decryption of a sum of ciphertexts is the sum of decryptions. -/
theorem dec_sum {ι : Type*} (s : Finset ι) (sk : ZMod q) (cts : ι → Ciphertext G) :
    dec sk (∑ i ∈ s, cts i) = ∑ i ∈ s, dec sk (cts i) :=
  map_sum (decHom sk) cts s

/-- **Ballot tallying** (Cramer–Gennaro–Schoenmakers): decrypting the sum of encrypted votes
`v i • g` gives `(∑ i ∈ s, v i) • g`. -/
theorem dec_sum_enc_smul {ι : Type*} (s : Finset ι) (g : G) (sk : ZMod q) (v r : ι → ZMod q) :
    dec sk (∑ i ∈ s, enc g (sk • g) (v i • g) (r i)) = (∑ i ∈ s, v i) • g := by
  rw [sum_enc, dec_enc, Finset.sum_smul]

/-- If `c ↦ c • g` is surjective, any ciphertext `c` with the same decryption as `ct` under
`pk = sk • g` is a re-encryption of `ct`. -/
theorem exists_reEnc_eq {g : G} (hg : Function.Surjective fun c : ZMod q => c • g) (sk : ZMod q)
    {ct c : Ciphertext G} (h : dec sk c = dec sk ct) : ∃ r : ZMod q, reEnc g (sk • g) r ct = c := by
  obtain ⟨r, hr⟩ := hg (c.c₁ - ct.c₁)
  have hr' : r • g = c.c₁ - ct.c₁ := hr
  have hc₂ : c.c₂ = ct.c₂ - sk • ct.c₁ + sk • c.c₁ := sub_eq_iff_eq_add.mp h
  refine ⟨r, Ciphertext.ext ?_ ?_⟩
  · change ct.c₁ + r • g = c.c₁
    rw [hr', add_sub_cancel]
  · change ct.c₂ + (r • sk • g + 0) = c.c₂
    rw [add_zero, smul_comm r sk g, hr', smul_sub, hc₂]
    abel

end Algebra

/-! ### Exact re-encryption and shuffle laws -/

section Distributions

variable {q : ℕ} [NeZero q] {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

variable (q) in
/-- Re-encryption of `ct` under uniform randomness `r : ZMod q`. -/
@[expose] noncomputable def reEncDist (g pk : G) (ct : Ciphertext G) : PMF (Ciphertext G) :=
  (PMF.uniformOfFintype (ZMod q)).map fun r => reEnc g pk r ct

variable (q) in
/-- One mix step under a uniform permutation `π` and uniform randomness `r : Fin n → ZMod q`. -/
@[expose] noncomputable def shuffleDist {n : ℕ} (g pk : G) (cts : Fin n → Ciphertext G) :
    PMF (Fin n → Ciphertext G) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
    (PMF.uniformOfFintype (Fin n → ZMod q)).map fun r => shuffle g pk π r cts

/-- **Re-encryption hides the ciphertext**: if `c ↦ c • g` is surjective, ciphertexts with equal
decryptions under `sk` have equal re-encryption laws under `pk = sk • g`. -/
theorem reEncDist_eq_of_dec_eq {g : G} (hg : Function.Surjective fun c : ZMod q => c • g)
    (sk : ZMod q) {ct₁ ct₂ : Ciphertext G} (h : dec sk ct₁ = dec sk ct₂) :
    reEncDist q g (sk • g) ct₁ = reEncDist q g (sk • g) ct₂ := by
  obtain ⟨r₀, rfl⟩ := exists_reEnc_eq hg sk h
  simp only [reEncDist, reEnc_reEnc]
  conv_rhs => rw [← PMF.uniformOfFintype_map_add_left r₀, PMF.map_comp]
  rfl

/-- **Shuffle anonymity**: if `c ↦ c • g` is surjective and the decryptions of `cts₁` and `cts₂`
agree up to a permutation `σ`, a mix step under a uniform permutation and uniform randomness has
the same output law on both inputs. -/
theorem shuffleDist_eq_of_perm {n : ℕ} {g : G} (hg : Function.Surjective fun c : ZMod q => c • g)
    (sk : ZMod q) {cts₁ cts₂ : Fin n → Ciphertext G} (σ : Equiv.Perm (Fin n))
    (h : ∀ i, dec sk (cts₁ i) = dec sk (cts₂ (σ i))) :
    shuffleDist q g (sk • g) cts₁ = shuffleDist q g (sk • g) cts₂ := by
  choose t ht using fun i => exists_reEnc_eq hg sk (h i).symm
  have hstep : ∀ (π : Equiv.Perm (Fin n)) (r : Fin n → ZMod q),
      shuffle g (sk • g) π r cts₂ =
        shuffle g (sk • g) (σ⁻¹ * π) ((fun i => t (σ.symm (π i))) + r) cts₁ := by
    intro π r
    funext i
    have hc : cts₂ (π i) = reEnc g (sk • g) (t (σ.symm (π i))) (cts₁ (σ.symm (π i))) := by
      rw [ht, Equiv.apply_symm_apply]
    change reEnc g (sk • g) (r i) (cts₂ (π i)) = _
    rw [hc, reEnc_reEnc]
    rfl
  symm
  calc shuffleDist q g (sk • g) cts₂
      = (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
          ((PMF.uniformOfFintype (Fin n → ZMod q)).map ((fun i => t (σ.symm (π i))) + ·)).map
            fun r => shuffle g (sk • g) (σ⁻¹ * π) r cts₁ := by
        simp only [shuffleDist, hstep, PMF.map_comp]
        rfl
    _ = (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
          (PMF.uniformOfFintype (Fin n → ZMod q)).map fun r =>
            shuffle g (sk • g) (Equiv.mulLeft σ⁻¹ π) r cts₁ := by
        simp only [PMF.uniformOfFintype_map_add_left]
        rfl
    _ = shuffleDist q g (sk • g) cts₁ :=
        PMF.uniformOfFintype_bind_equiv (Equiv.mulLeft σ⁻¹) fun π =>
          (PMF.uniformOfFintype (Fin n → ZMod q)).map fun r => shuffle g (sk • g) π r cts₁

/-- Ciphertexts decrypting to `m` under `sk`. -/
@[expose] def decFiber [Fintype G] [DecidableEq G] (sk : ZMod q) (m : G) :
    Finset (Ciphertext G) :=
  Finset.univ.filter fun c => dec sk c = m

end Distributions

section PrimeOrder

variable {q : ℕ} [Fact q.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- **Exact re-encryption law**: in a group of prime order `q` with `g ≠ 0`, re-encrypting `ct`
under `pk = sk • g` is uniform on the ciphertexts decrypting to `dec sk ct`, independently of the
components of `ct`. -/
theorem reEncDist_eq_uniformOfFinset [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) (sk : ZMod q) (ct : Ciphertext G) :
    reEncDist q g (sk • g) ct =
      PMF.uniformOfFinset (decFiber sk (dec sk ct))
        ⟨ct, Finset.mem_filter.mpr ⟨Finset.mem_univ ct, rfl⟩⟩ := by
  have hbij : Function.Bijective fun c : ZMod q => c • g :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨smul_left_injective (ZMod q) hg, by rw [ZMod.card, hcard]⟩
  let e : ZMod q → decFiber sk (dec sk ct) := fun r =>
    ⟨reEnc g (sk • g) r ct, Finset.mem_filter.mpr ⟨Finset.mem_univ _, dec_reEnc g sk r ct⟩⟩
  have he : Function.Bijective e := by
    refine ⟨fun r₁ r₂ hr => hbij.injective ?_, fun c => ?_⟩
    · exact add_left_cancel (congrArg Ciphertext.c₁ (congrArg Subtype.val hr))
    · obtain ⟨r, hr⟩ := exists_reEnc_eq hbij.surjective sk (Finset.mem_filter.mp c.property).right
      exact ⟨r, Subtype.ext hr⟩
  have : Nonempty (decFiber sk (dec sk ct)) := ⟨e 0⟩
  calc reEncDist q g (sk • g) ct
      = ((PMF.uniformOfFintype (ZMod q)).map (Equiv.ofBijective e he)).map Subtype.val := by
        rw [PMF.map_comp]
        rfl
    _ = PMF.uniformOfFinset (decFiber sk (dec sk ct)) _ := by
        rw [PMF.uniformOfFintype_map_equiv, PMF.uniformOfFintype_finset_map_val]

end PrimeOrder

end Cslib.Crypto.Protocols.ElGamalMixnet
