/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Init
public import CslibFrontier.Crypto.Game.Experiment
public import Mathlib.Data.Nat.ChineseRemainder
import CslibFrontier.Foundations.Data.ZMod.CRTUnits
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import Mathlib.FieldTheory.Finite.Basic

/-!
# Naccache–Stern Higher-Residuosity Additively Homomorphic Encryption

This module formalizes the algebraic and distributional core of the Naccache–Stern probabilistic
higher-residuosity additively homomorphic public-key encryption scheme (Naccache and Stern, CCS
1998) over an RSA modulus `n = p * q` with message modulus `σ = ∏ i, s i` dividing
`φ = (p - 1) * (q - 1)`.

## Scope

This module formalizes key validity (`ValidKey`), encryption `enc g σ m r = g ^ m * r ^ σ`,
computable Pohlig–Hellman per-prime discrete-logarithm extraction (`decResidue`) combined via
computable Chinese Remainder recombination (`dec`), exact decryption correctness, general additive
and scalar ciphertext homomorphisms (`dec_mul`, `dec_pow`), `σ`-th power subgroup characterization
(`isSigmaResidue_iff_pow_cofactor_eq_one`, `enc_isSigmaResidue_iff`), the non-existence
obstruction when a prime factor `s i` divides both `p - 1` and `q - 1` (`not_validKey_of_dvd_both`),
and exact `PMF` shift, mod-`σ`, and rerandomization invariances (`eval_encProb_eq_mod`,
`eval_rerand_encProb`, `eval_encProb_mul_eq`), following the standard textbook presentation of
Naccache and Stern (CCS 1998) without a local PDF check (so no page or numbered theorem locators
are claimed). The computational higher-residuosity assumption and word-level polynomial-time key
generation are left out of scope.

## Main definitions

* `Cslib.Crypto.NaccacheStern.modulus`, `Cslib.Crypto.NaccacheStern.totientVal`,
  `Cslib.Crypto.NaccacheStern.msgModulus`: RSA modulus `p * q`, totient product `(p - 1) * (q - 1)`,
  and squarefree message space modulus `σ = ((List.finRange k).map s).prod`.
* `Cslib.Crypto.NaccacheStern.ValidKey`: valid Naccache–Stern key parameters `(p, q, s, g)` where
  `p ≠ q` are prime, `s` consists of pairwise distinct primes with `σ ∣ φ`, `Nat.Coprime σ (φ / σ)`,
  and `g ^ (φ / s i) ≠ 1` for every `i`.
* `Cslib.Crypto.NaccacheStern.enc`, `Cslib.Crypto.NaccacheStern.decResidue`,
  `Cslib.Crypto.NaccacheStern.dec`: Naccache–Stern encryption, computable bounded per-prime residue
  extraction, and CRT decryption.
* `Cslib.Crypto.NaccacheStern.IsSigmaResidue`: `σ`-th power residuosity predicate in
  `(ZMod (p * q))ˣ`.
* `Cslib.Crypto.NaccacheStern.rerand`, `Cslib.Crypto.NaccacheStern.encProb`: probabilistic
  ciphertext rerandomization and probabilistic encryption over `(ZMod (p * q))ˣ`.

## Main results

* `Cslib.Crypto.NaccacheStern.decResidue_enc`, `Cslib.Crypto.NaccacheStern.dec_enc_mod`,
  `Cslib.Crypto.NaccacheStern.dec_enc`: exact per-prime residue extraction and CRT decryption
  correctness for all `m < msgModulus s`.
* `Cslib.Crypto.NaccacheStern.dec_mul`, `Cslib.Crypto.NaccacheStern.dec_mul_enc`,
  `Cslib.Crypto.NaccacheStern.dec_pow`, `Cslib.Crypto.NaccacheStern.dec_pow_enc`: additive and
  scalar homomorphisms modulo `msgModulus s`.
* `Cslib.Crypto.NaccacheStern.isSigmaResidue_iff_pow_cofactor_eq_one`,
  `Cslib.Crypto.NaccacheStern.enc_isSigmaResidue_iff`,
  `Cslib.Crypto.NaccacheStern.enc_same_coset_iff`: subgroup characterization of `σ`-th residues and
  pairwise coset disjointness.
* `Cslib.Crypto.NaccacheStern.not_validKey_of_dvd_both`: impossibility of `ValidKey` whenever a
  factor `s i` divides both `p - 1` and `q - 1`.
* `Cslib.Crypto.NaccacheStern.eval_encProb_eq_mod`,
  `Cslib.Crypto.NaccacheStern.eval_rerand_encProb`,
  `Cslib.Crypto.NaccacheStern.eval_encProb_mul_eq`: exact `PMF` plaintext reduction mod `σ`,
  rerandomization invariance, and homomorphic distribution equality.
-/

public section

namespace Cslib.Crypto.NaccacheStern

open Cslib.Probability

/-! ### Modulus, message modulus, and key validity -/

/-- RSA modulus `n = p * q`. -/
abbrev modulus (p q : ℕ) : ℕ := p * q

/-- Euler totient formula `(p - 1) * (q - 1)` for distinct primes `p` and `q`. -/
abbrev totientVal (p q : ℕ) : ℕ := (p - 1) * (q - 1)

/-- Message-space modulus `σ = ∏ i : Fin k, s i`, computed as a list product for kernel
computability and direct use with `Nat.chineseRemainderOfList`. -/
abbrev msgModulus {k : ℕ} (s : Fin k → ℕ) : ℕ := ((List.finRange k).map s).prod

/-- `msgModulus s` equals the `Finset.univ` product `∏ i : Fin k, s i`. -/
theorem msgModulus_eq_prod {k : ℕ} (s : Fin k → ℕ) : msgModulus s = ∏ i : Fin k, s i := by
  dsimp only [msgModulus]
  rw [← List.prod_toFinset s (List.nodup_finRange k), List.toFinset_finRange]

/-- Each factor `s i` divides `msgModulus s`. -/
theorem dvd_msgModulus {k : ℕ} (s : Fin k → ℕ) (i : Fin k) : s i ∣ msgModulus s :=
  List.dvd_prod (List.mem_map_of_mem (List.mem_finRange i))

/-- `msgModulus s` is positive whenever every factor `s i` is positive. -/
theorem msgModulus_pos {k : ℕ} {s : Fin k → ℕ} (hs : ∀ i, 0 < s i) : 0 < msgModulus s := by
  refine List.prod_pos ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
  exact hs i

/-- Valid Naccache–Stern key parameters `(p, q, s, g)`. -/
structure ValidKey (p q k : ℕ) (s : Fin k → ℕ) (g : (ZMod (modulus p q))ˣ) : Prop where
  /-- First prime factor `p`. -/
  p_prime : p.Prime
  /-- Second prime factor `q`. -/
  q_prime : q.Prime
  /-- The two primes are distinct. -/
  p_ne_q : p ≠ q
  /-- Every message-space factor `s i` is prime. -/
  s_prime : ∀ i, (s i).Prime
  /-- The message-space prime factors are pairwise distinct. -/
  s_pairwise_ne : ∀ i j, i ≠ j → s i ≠ s j
  /-- The message modulus `σ = ∏ i, s i` divides `φ(n) = (p - 1) * (q - 1)`. -/
  sigma_dvd_totient : msgModulus s ∣ totientVal p q
  /-- `σ` is coprime to its cofactor `φ(n) / σ`. -/
  coprime_sigma_cofactor : Nat.Coprime (msgModulus s) (totientVal p q / msgModulus s)
  /-- Each projection base `g ^ (φ(n) / s i)` is non-identity. -/
  gen_nontrivial : ∀ i, g ^ (totientVal p q / s i) ≠ 1

/-- Decidability of `ValidKey p q k s g` for concrete key verification. -/
instance instDecidableValidKey (p q k : ℕ) (s : Fin k → ℕ) (g : (ZMod (modulus p q))ˣ) :
    Decidable (ValidKey p q k s g) :=
  decidable_of_iff
    (p.Prime ∧ q.Prime ∧ p ≠ q ∧ (∀ i, (s i).Prime) ∧ (∀ i j, i ≠ j → s i ≠ s j) ∧
      msgModulus s ∣ totientVal p q ∧
      Nat.Coprime (msgModulus s) (totientVal p q / msgModulus s) ∧
      ∀ i, g ^ (totientVal p q / s i) ≠ 1)
    ⟨fun ⟨hp, hq, hpq, hsp, hsn, hdvd, hcop, hgen⟩ =>
      ⟨hp, hq, hpq, hsp, hsn, hdvd, hcop, hgen⟩,
     fun h =>
      ⟨h.p_prime, h.q_prime, h.p_ne_q, h.s_prime, h.s_pairwise_ne, h.sigma_dvd_totient,
       h.coprime_sigma_cofactor, h.gen_nontrivial⟩⟩

/-- For a valid key, `(ZMod (p * q))ˣ` has cardinality `(p - 1) * (q - 1)`. -/
theorem ValidKey.card_units_eq {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (modulus p q))ˣ}
    [NeZero (modulus p q)] (hkey : ValidKey p q k s g) :
    Fintype.card (ZMod (modulus p q))ˣ = totientVal p q := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hkey.p_prime hkey.q_prime).mpr hkey.p_ne_q
  rw [ZMod.card_units_eq_totient, modulus, Nat.totient_mul hcop,
    Nat.totient_prime hkey.p_prime, Nat.totient_prime hkey.q_prime]

/-- Every unit modulo `p * q` raised to `totientVal p q` equals `1`. -/
theorem ValidKey.pow_totientVal_eq_one {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (modulus p q))ˣ}
    (hkey : ValidKey p q k s g) (u : (ZMod (modulus p q))ˣ) :
    u ^ totientVal p q = 1 := by
  have : NeZero (modulus p q) := ⟨Nat.mul_ne_zero hkey.p_prime.ne_zero hkey.q_prime.ne_zero⟩
  rw [← hkey.card_units_eq]
  exact pow_card_eq_one

/-- For a valid key, the prime factors `s i` are pairwise coprime along `List.finRange k`. -/
theorem ValidKey.s_pairwise_coprime {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (modulus p q))ˣ}
    (hkey : ValidKey p q k s g) :
    (List.finRange k).Pairwise (fun i j => Nat.Coprime (s i) (s j)) :=
  (List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij =>
    (Nat.coprime_primes (hkey.s_prime i) (hkey.s_prime j)).mpr (hkey.s_pairwise_ne i j hij)

/-- The `i`-th base element `g ^ (φ / s i)` has exact multiplicative order `s i`. -/
theorem ValidKey.orderOf_genSlice_eq {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (modulus p q))ˣ}
    (hkey : ValidKey p q k s g) (i : Fin k) :
    orderOf (g ^ (totientVal p q / s i)) = s i := by
  have hdvd_phi : s i ∣ totientVal p q :=
    dvd_trans (dvd_msgModulus s i) hkey.sigma_dvd_totient
  have hpow : (g ^ (totientVal p q / s i)) ^ s i = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hdvd_phi]
    exact hkey.pow_totientVal_eq_one g
  have hord_dvd : orderOf (g ^ (totientVal p q / s i)) ∣ s i := orderOf_dvd_of_pow_eq_one hpow
  rcases (hkey.s_prime i).eq_one_or_self_of_dvd _ hord_dvd with h1 | hself
  · exfalso
    exact hkey.gen_nontrivial i (orderOf_eq_one_iff.mp h1)
  · exact hself

/-- Every factor `s i` satisfies `0 < s i` for a valid key. -/
theorem ValidKey.s_pos {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (modulus p q))ˣ}
    (hkey : ValidKey p q k s g) (i : Fin k) : 0 < s i :=
  (hkey.s_prime i).pos

/-- For a valid key, `0 < msgModulus s`. -/
theorem ValidKey.msgModulus_pos {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (modulus p q))ˣ}
    (hkey : ValidKey p q k s g) : 0 < msgModulus s :=
  Cslib.Crypto.NaccacheStern.msgModulus_pos hkey.s_pos

/-! ### Encryption, Pohlig–Hellman residue extraction, and CRT decryption -/

/-- Naccache–Stern encryption of `m : ℕ` with unit randomness `r : (ZMod (p * q))ˣ`:
`g ^ m * r ^ σ`. -/
@[expose] def enc (p q : ℕ) {k : ℕ} (s : Fin k → ℕ) (g : (ZMod (modulus p q))ˣ) (m : ℕ)
    (r : (ZMod (modulus p q))ˣ) : (ZMod (modulus p q))ˣ :=
  g ^ m * r ^ msgModulus s

/-- Computable per-prime residue extraction over `List.range s_i`: returns the smallest `m < s_i`
satisfying `(g ^ (φ / s_i)) ^ m = c ^ (φ / s_i)`. -/
@[expose] def decResidue (p q s_i : ℕ) (g c : (ZMod (modulus p q))ˣ) : Option ℕ :=
  (List.range s_i).find? fun m =>
    (g ^ (totientVal p q / s_i)) ^ m == c ^ (totientVal p q / s_i)

/-- Computable Naccache–Stern CRT decryption: extracts `m mod (s i)` via `decResidue` for every
`i : Fin k` and recombines them modulo `msgModulus s` using `Nat.chineseRemainderOfList`. -/
@[expose] def dec (p q : ℕ) {k : ℕ} (s : Fin k → ℕ) (g c : (ZMod (modulus p q))ˣ) : Option ℕ :=
  if hco : ∀ i j : Fin k, i ≠ j → Nat.Coprime (s i) (s j) then
    if _hsome : ∀ i : Fin k, (decResidue p q (s i) g c).isSome then
      some (Nat.chineseRemainderOfList (fun i => (decResidue p q (s i) g c).getD 0) s
        (List.finRange k)
        ((List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij => hco i j hij)).val
    else none
  else none

private theorem dec_of_pairwise {p q k : ℕ} (s : Fin k → ℕ) (g c : (ZMod (modulus p q))ˣ)
    (hco : ∀ i j : Fin k, i ≠ j → Nat.Coprime (s i) (s j))
    (hsome : ∀ i : Fin k, (decResidue p q (s i) g c).isSome) :
    dec p q s g c =
      some (Nat.chineseRemainderOfList (fun i => (decResidue p q (s i) g c).getD 0) s
        (List.finRange k)
        ((List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij => hco i j hij)).val := by
  rw [dec, dite_eq_left_of_eq_true (eq_true hco), dite_eq_left_of_eq_true (eq_true hsome)]

/-- Encrypting the sum of two plaintexts with multiplied randomness equals the product of their
ciphertexts. -/
theorem enc_mul_enc (p q : ℕ) {k : ℕ} (s : Fin k → ℕ) (g : (ZMod (modulus p q))ˣ)
    (m₁ m₂ : ℕ) (r₁ r₂ : (ZMod (modulus p q))ˣ) :
    enc p q s g m₁ r₁ * enc p q s g m₂ r₂ = enc p q s g (m₁ + m₂) (r₁ * r₂) := by
  simp only [enc, pow_add, mul_pow]
  exact mul_mul_mul_comm _ _ _ _

/-- Raising a ciphertext to scalar `a : ℕ` scales the plaintext by `a` and raises randomness to
`a`. -/
theorem enc_pow (p q : ℕ) {k : ℕ} (s : Fin k → ℕ) (g : (ZMod (modulus p q))ˣ)
    (m a : ℕ) (r : (ZMod (modulus p q))ˣ) :
    enc p q s g m r ^ a = enc p q s g (a * m) (r ^ a) := by
  simp only [enc, mul_pow, ← pow_mul, Nat.mul_comm m a, Nat.mul_comm (msgModulus s) a]

/-- Raising `enc p q s g m r` to `φ / s i` annihilates `r ^ σ` and isolates
`(g ^ (φ / s i)) ^ (m % s i)`. -/
theorem pow_cofactor_enc {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (modulus p q))ˣ}
    (hkey : ValidKey p q k s g) (i : Fin k) (m : ℕ) (r : (ZMod (modulus p q))ˣ) :
    enc p q s g m r ^ (totientVal p q / s i) =
      (g ^ (totientVal p q / s i)) ^ (m % s i) := by
  have hdvd_s : s i ∣ msgModulus s := dvd_msgModulus s i
  have hdvd_phi : s i ∣ totientVal p q := dvd_trans hdvd_s hkey.sigma_dvd_totient
  have hmul_div : msgModulus s * (totientVal p q / s i) =
      (msgModulus s / s i) * totientVal p q := by
    rcases hdvd_s with ⟨u, hu⟩
    rw [hu, Nat.mul_div_cancel_left u (hkey.s_pos i)]
    calc
      s i * u * (totientVal p q / s i) = u * (s i * (totientVal p q / s i)) := by ring
      _ = u * totientVal p q := by rw [Nat.mul_div_cancel' hdvd_phi]
  rw [enc, mul_pow, ← pow_mul, ← pow_mul, hmul_div,
    Nat.mul_comm (msgModulus s / s i) (totientVal p q), pow_mul r (totientVal p q),
    hkey.pow_totientVal_eq_one r, one_pow, mul_one, mul_comm m _, pow_mul]
  have hcyc : (g ^ (totientVal p q / s i)) ^ s i = 1 := by
    have hpow := pow_orderOf_eq_one (g ^ (totientVal p q / s i))
    rwa [hkey.orderOf_genSlice_eq i] at hpow
  exact pow_eq_pow_mod m hcyc

/-- `decResidue p q (s i) g c = some d` iff `d < s i` and `(g ^ (φ / s i)) ^ d = c ^ (φ / s i)`
when `hkey : ValidKey p q k s g`. -/
theorem decResidue_eq_some_iff {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (modulus p q))ˣ}
    (hkey : ValidKey p q k s g) (i : Fin k) (c : (ZMod (modulus p q))ˣ) (d : ℕ) :
    decResidue p q (s i) g c = some d ↔
      d < s i ∧ (g ^ (totientVal p q / s i)) ^ d = c ^ (totientVal p q / s i) := by
  have hinj : ∀ a b : ℕ, a < s i → b < s i →
      (g ^ (totientVal p q / s i)) ^ a = (g ^ (totientVal p q / s i)) ^ b → a = b := by
    intro a b ha hb heq
    have hlt_ord_a : a < orderOf (g ^ (totientVal p q / s i)) := by
      rw [hkey.orderOf_genSlice_eq i]; exact ha
    have hlt_ord_b : b < orderOf (g ^ (totientVal p q / s i)) := by
      rw [hkey.orderOf_genSlice_eq i]; exact hb
    exact pow_injOn_Iio_orderOf hlt_ord_a hlt_ord_b heq
  constructor
  · intro hdec
    have hmem := List.mem_of_find?_eq_some hdec
    have hsat := List.find?_some hdec
    rw [List.mem_range] at hmem
    rw [beq_iff_eq] at hsat
    exact ⟨hmem, hsat⟩
  · rintro ⟨hd, heq⟩
    have hne : decResidue p q (s i) g c ≠ none := by
      intro hnone
      rw [decResidue, List.find?_eq_none] at hnone
      have hbad := hnone d (List.mem_range.mpr hd)
      simp only [beq_iff_eq] at hbad
      exact hbad heq
    rcases Option.ne_none_iff_exists'.mp hne with ⟨d', hd'⟩
    have hmem := List.mem_of_find?_eq_some hd'
    have hsat := List.find?_some hd'
    rw [List.mem_range] at hmem
    rw [beq_iff_eq] at hsat
    have heq_d : d' = d := hinj d' d hmem hd (hsat.trans heq.symm)
    rw [heq_d] at hd'
    exact hd'

/-- `decResidue` recovers `m % s i` from any encryption `enc p q s g m r`. -/
theorem decResidue_enc {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (modulus p q))ˣ}
    (hkey : ValidKey p q k s g) (i : Fin k) (m : ℕ) (r : (ZMod (modulus p q))ˣ) :
    decResidue p q (s i) g (enc p q s g m r) = some (m % s i) := by
  rw [decResidue_eq_some_iff hkey i]
  exact ⟨Nat.mod_lt m (hkey.s_pos i), (pow_cofactor_enc hkey i m r).symm⟩

/-- Decryption recovers `m % msgModulus s` from any encryption `enc p q s g m r`. -/
theorem dec_enc_mod {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (modulus p q))ˣ}
    (hkey : ValidKey p q k s g) (m : ℕ) (r : (ZMod (modulus p q))ˣ) :
    dec p q s g (enc p q s g m r) = some (m % msgModulus s) := by
  have hco : ∀ i j : Fin k, i ≠ j → Nat.Coprime (s i) (s j) := fun i j hij =>
    (Nat.coprime_primes (hkey.s_prime i) (hkey.s_prime j)).mpr (hkey.s_pairwise_ne i j hij)
  have hsome : ∀ i : Fin k, (decResidue p q (s i) g (enc p q s g m r)).isSome := fun i => by
    rw [decResidue_enc hkey i m r]
    rfl
  rw [dec_of_pairwise s g _ hco hsome]
  congr 1
  set cr := Nat.chineseRemainderOfList
    (fun i => (decResidue p q (s i) g (enc p q s g m r)).getD 0) s
    (List.finRange k) ((List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij => hco i j hij)
  have hlt_cr : cr.val < msgModulus s :=
    Nat.chineseRemainderOfList_lt_prod _ s (List.finRange k)
      ((List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij => hco i j hij)
      fun i _ => (hkey.s_pos i).ne'
  have hmod_uniq : m ≡ cr.val [MOD msgModulus s] := by
    refine Nat.chineseRemainderOfList_modEq_unique _ s (List.finRange k)
      ((List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij => hco i j hij) fun i _ => ?_
    rw [decResidue_enc hkey i m r]
    exact (Nat.mod_modEq m (s i)).symm
  exact (Nat.mod_eq_of_lt hlt_cr) ▸ hmod_uniq.symm

/-- **Exact decryption correctness**: `dec p q s g (enc p q s g m r) = some m` for every
valid plaintext `m < msgModulus s` and every randomness `r : (ZMod (modulus p q))ˣ`. -/
theorem dec_enc {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (modulus p q))ˣ}
    (hkey : ValidKey p q k s g) {m : ℕ} (hm : m < msgModulus s) (r : (ZMod (modulus p q))ˣ) :
    dec p q s g (enc p q s g m r) = some m := by
  rw [dec_enc_mod hkey m r, Nat.mod_eq_of_lt hm]

/-! ### Additive and scalar ciphertext homomorphisms -/

/-- For any ciphertext `c` with `dec p q s g c = some m`, each component `(g ^ (φ / s i)) ^ m`
equals `c ^ (φ / s i)` and `m < msgModulus s`. -/
theorem pow_cofactor_eq_of_dec_eq_some {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (modulus p q))ˣ}
    (hkey : ValidKey p q k s g) {c : (ZMod (modulus p q))ˣ} {m : ℕ}
    (hdec : dec p q s g c = some m) :
    m < msgModulus s ∧
      ∀ i : Fin k, (g ^ (totientVal p q / s i)) ^ m = c ^ (totientVal p q / s i) := by
  have hco : ∀ i j : Fin k, i ≠ j → Nat.Coprime (s i) (s j) := fun i j hij =>
    (Nat.coprime_primes (hkey.s_prime i) (hkey.s_prime j)).mpr (hkey.s_pairwise_ne i j hij)
  rw [dec] at hdec
  split at hdec
  · split at hdec
    · rename_i hco' hsome
      injection hdec with hm_eq
      subst hm_eq
      set cr := Nat.chineseRemainderOfList
        (fun i => (decResidue p q (s i) g c).getD 0) s (List.finRange k)
        ((List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij => hco' i j hij)
      have hlt_cr : cr.val < msgModulus s :=
        Nat.chineseRemainderOfList_lt_prod _ s (List.finRange k)
          ((List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij => hco' i j hij)
          fun i _ => (hkey.s_pos i).ne'
      refine ⟨hlt_cr, fun i => ?_⟩
      rcases Option.isSome_iff_exists.mp (hsome i) with ⟨d, hd⟩
      have hsat := (decResidue_eq_some_iff hkey i c d).mp hd
      have hcongr : cr.val ≡ d [MOD s i] := by
        have hp := cr.property i (List.mem_finRange i)
        rw [hd, Option.getD_some] at hp
        exact hp
      have hord : (g ^ (totientVal p q / s i)) ^ s i = 1 := by
        have hpow := pow_orderOf_eq_one (g ^ (totientVal p q / s i))
        rwa [hkey.orderOf_genSlice_eq i] at hpow
      calc
        (g ^ (totientVal p q / s i)) ^ cr.val =
            (g ^ (totientVal p q / s i)) ^ (cr.val % s i) := pow_eq_pow_mod cr.val hord
        _ = (g ^ (totientVal p q / s i)) ^ d := by
          rw [Nat.ModEq] at hcongr
          rw [hcongr, Nat.mod_eq_of_lt hsat.left]
        _ = c ^ (totientVal p q / s i) := hsat.right
    · simp at hdec
  · exact absurd hco ‹_›

/-- **General additive homomorphism**: multiplying any two decryptable ciphertexts `c₁`, `c₂` adds
their plaintexts modulo `msgModulus s`. -/
theorem dec_mul {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (modulus p q))ˣ}
    (hkey : ValidKey p q k s g) {c₁ c₂ : (ZMod (modulus p q))ˣ} {m₁ m₂ : ℕ}
    (h₁ : dec p q s g c₁ = some m₁) (h₂ : dec p q s g c₂ = some m₂) :
    dec p q s g (c₁ * c₂) = some ((m₁ + m₂) % msgModulus s) := by
  have hm₁ := (pow_cofactor_eq_of_dec_eq_some hkey h₁).right
  have hm₂ := (pow_cofactor_eq_of_dec_eq_some hkey h₂).right
  have hco : ∀ i j : Fin k, i ≠ j → Nat.Coprime (s i) (s j) := fun i j hij =>
    (Nat.coprime_primes (hkey.s_prime i) (hkey.s_prime j)).mpr (hkey.s_pairwise_ne i j hij)
  have hres : ∀ i : Fin k,
      decResidue p q (s i) g (c₁ * c₂) = some ((m₁ + m₂) % s i) := fun i => by
    rw [decResidue_eq_some_iff hkey i]
    refine ⟨Nat.mod_lt (m₁ + m₂) (hkey.s_pos i), ?_⟩
    have hord : (g ^ (totientVal p q / s i)) ^ s i = 1 := by
      have hpow := pow_orderOf_eq_one (g ^ (totientVal p q / s i))
      rwa [hkey.orderOf_genSlice_eq i] at hpow
    calc
      (g ^ (totientVal p q / s i)) ^ ((m₁ + m₂) % s i) =
          (g ^ (totientVal p q / s i)) ^ (m₁ + m₂) := (pow_eq_pow_mod (m₁ + m₂) hord).symm
      _ = (g ^ (totientVal p q / s i)) ^ m₁ * (g ^ (totientVal p q / s i)) ^ m₂ := pow_add _ _ _
      _ = c₁ ^ (totientVal p q / s i) * c₂ ^ (totientVal p q / s i) := by rw [hm₁ i, hm₂ i]
      _ = (c₁ * c₂) ^ (totientVal p q / s i) := (mul_pow _ _ _).symm
  have hsome : ∀ i : Fin k, (decResidue p q (s i) g (c₁ * c₂)).isSome := fun i => by
    rw [hres i]
    rfl
  rw [dec_of_pairwise s g _ hco hsome]
  congr 1
  set cr := Nat.chineseRemainderOfList
    (fun i => (decResidue p q (s i) g (c₁ * c₂)).getD 0) s (List.finRange k)
    ((List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij => hco i j hij)
  have hlt_cr : cr.val < msgModulus s :=
    Nat.chineseRemainderOfList_lt_prod _ s (List.finRange k)
      ((List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij => hco i j hij)
      fun i _ => (hkey.s_pos i).ne'
  have hmod_uniq : m₁ + m₂ ≡ cr.val [MOD msgModulus s] := by
    refine Nat.chineseRemainderOfList_modEq_unique _ s (List.finRange k)
      ((List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij => hco i j hij) fun i _ => ?_
    rw [hres i]
    exact (Nat.mod_modEq (m₁ + m₂) (s i)).symm
  exact (Nat.mod_eq_of_lt hlt_cr) ▸ hmod_uniq.symm

/-- Homomorphic decryption of the product of two Naccache–Stern encryptions. -/
theorem dec_mul_enc {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (modulus p q))ˣ}
    (hkey : ValidKey p q k s g) (m₁ m₂ : ℕ) (r₁ r₂ : (ZMod (modulus p q))ˣ) :
    dec p q s g (enc p q s g m₁ r₁ * enc p q s g m₂ r₂) = some ((m₁ + m₂) % msgModulus s) := by
  rw [enc_mul_enc, dec_enc_mod hkey]

/-- **General scalar homomorphism**: raising any decryptable ciphertext `c` with
`dec p q s g c = some m` to scalar `a : ℕ` yields `some ((a * m) % msgModulus s)`. -/
theorem dec_pow {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (modulus p q))ˣ}
    (hkey : ValidKey p q k s g) {c : (ZMod (modulus p q))ˣ} {m : ℕ}
    (hdec : dec p q s g c = some m) (a : ℕ) :
    dec p q s g (c ^ a) = some ((a * m) % msgModulus s) := by
  have hm := (pow_cofactor_eq_of_dec_eq_some hkey hdec).right
  have hco : ∀ i j : Fin k, i ≠ j → Nat.Coprime (s i) (s j) := fun i j hij =>
    (Nat.coprime_primes (hkey.s_prime i) (hkey.s_prime j)).mpr (hkey.s_pairwise_ne i j hij)
  have hres : ∀ i : Fin k,
      decResidue p q (s i) g (c ^ a) = some ((a * m) % s i) := fun i => by
    rw [decResidue_eq_some_iff hkey i]
    refine ⟨Nat.mod_lt (a * m) (hkey.s_pos i), ?_⟩
    have hord : (g ^ (totientVal p q / s i)) ^ s i = 1 := by
      have hpow := pow_orderOf_eq_one (g ^ (totientVal p q / s i))
      rwa [hkey.orderOf_genSlice_eq i] at hpow
    calc
      (g ^ (totientVal p q / s i)) ^ ((a * m) % s i) =
          (g ^ (totientVal p q / s i)) ^ (a * m) := (pow_eq_pow_mod (a * m) hord).symm
      _ = ((g ^ (totientVal p q / s i)) ^ m) ^ a := by rw [mul_comm a m, pow_mul]
      _ = (c ^ (totientVal p q / s i)) ^ a := by rw [hm i]
      _ = (c ^ a) ^ (totientVal p q / s i) := pow_right_comm c (totientVal p q / s i) a
  have hsome : ∀ i : Fin k, (decResidue p q (s i) g (c ^ a)).isSome := fun i => by
    rw [hres i]
    rfl
  rw [dec_of_pairwise s g _ hco hsome]
  congr 1
  set cr := Nat.chineseRemainderOfList
    (fun i => (decResidue p q (s i) g (c ^ a)).getD 0) s (List.finRange k)
    ((List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij => hco i j hij)
  have hlt_cr : cr.val < msgModulus s :=
    Nat.chineseRemainderOfList_lt_prod _ s (List.finRange k)
      ((List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij => hco i j hij)
      fun i _ => (hkey.s_pos i).ne'
  have hmod_uniq : a * m ≡ cr.val [MOD msgModulus s] := by
    refine Nat.chineseRemainderOfList_modEq_unique _ s (List.finRange k)
      ((List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij => hco i j hij) fun i _ => ?_
    rw [hres i]
    exact (Nat.mod_modEq (a * m) (s i)).symm
  exact (Nat.mod_eq_of_lt hlt_cr) ▸ hmod_uniq.symm

/-- Homomorphic scalar decryption of `enc p q s g m r ^ a`. -/
theorem dec_pow_enc {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (modulus p q))ˣ}
    (hkey : ValidKey p q k s g) (m a : ℕ) (r : (ZMod (modulus p q))ˣ) :
    dec p q s g (enc p q s g m r ^ a) = some ((a * m) % msgModulus s) := by
  rw [enc_pow, dec_enc_mod hkey]

/-! ### Higher-residuosity subgroup characterization and cofactor obstruction -/

/-- A unit `x : (ZMod (p * q))ˣ` is an `σ`-th power residue if `x = r ^ σ` for some unit `r`. -/
@[expose] def IsSigmaResidue (p q σ : ℕ) (x : (ZMod (modulus p q))ˣ) : Prop :=
  ∃ r : (ZMod (modulus p q))ˣ, r ^ σ = x

/-- Euler-criterion characterization of `σ`-th residues: whenever `Nat.Coprime σ (φ / σ)`,
`x` is an `σ`-th residue iff `x ^ (φ / σ) = 1`. -/
theorem isSigmaResidue_iff_pow_cofactor_eq_one {p q k : ℕ} {s : Fin k → ℕ}
    {g : (ZMod (modulus p q))ˣ} (hkey : ValidKey p q k s g) (x : (ZMod (modulus p q))ˣ) :
    IsSigmaResidue p q (msgModulus s) x ↔ x ^ (totientVal p q / msgModulus s) = 1 := by
  constructor
  · rintro ⟨r, rfl⟩
    rw [← pow_mul, Nat.mul_div_cancel' hkey.sigma_dvd_totient]
    exact hkey.pow_totientVal_eq_one r
  · intro hpow
    have hcop := hkey.coprime_sigma_cofactor
    have hbez :
        (msgModulus s : ℤ) * Nat.gcdA (msgModulus s) (totientVal p q / msgModulus s) +
          ((totientVal p q / msgModulus s : ℕ) : ℤ) *
            Nat.gcdB (msgModulus s) (totientVal p q / msgModulus s) = 1 := by
      have heq := Nat.gcd_eq_gcd_ab (msgModulus s) (totientVal p q / msgModulus s)
      rw [hcop] at heq
      exact heq.symm
    refine ⟨x ^ Nat.gcdA (msgModulus s) (totientVal p q / msgModulus s), ?_⟩
    have hpowZ : x ^ ((totientVal p q / msgModulus s : ℕ) : ℤ) = 1 := by
      rw [zpow_natCast, hpow]
    have hpart2 :
        x ^ (((totientVal p q / msgModulus s : ℕ) : ℤ) *
          Nat.gcdB (msgModulus s) (totientVal p q / msgModulus s)) = 1 := by
      rw [zpow_mul, hpowZ, one_zpow]
    calc
      (x ^ Nat.gcdA (msgModulus s) (totientVal p q / msgModulus s)) ^ msgModulus s =
          x ^ ((msgModulus s : ℤ) *
            Nat.gcdA (msgModulus s) (totientVal p q / msgModulus s)) := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm (Nat.gcdA _ _)]
      _ = x ^ ((msgModulus s : ℤ) *
            Nat.gcdA (msgModulus s) (totientVal p q / msgModulus s)) *
          x ^ (((totientVal p q / msgModulus s : ℕ) : ℤ) *
            Nat.gcdB (msgModulus s) (totientVal p q / msgModulus s)) := by
        rw [hpart2, mul_one]
      _ = x := by
        rw [← zpow_add, hbez, zpow_one]

/-- Raising `g ^ (φ / σ)` has exact multiplicative order `σ = msgModulus s`. -/
theorem ValidKey.orderOf_gen_pow_cofactor {p q k : ℕ} {s : Fin k → ℕ}
    {g : (ZMod (modulus p q))ˣ} (hkey : ValidKey p q k s g) :
    orderOf (g ^ (totientVal p q / msgModulus s)) = msgModulus s := by
  have hpow : (g ^ (totientVal p q / msgModulus s)) ^ msgModulus s = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hkey.sigma_dvd_totient]
    exact hkey.pow_totientVal_eq_one g
  have hord_dvd : orderOf (g ^ (totientVal p q / msgModulus s)) ∣ msgModulus s :=
    orderOf_dvd_of_pow_eq_one hpow
  rcases Nat.eq_or_lt_of_le (Nat.le_of_dvd hkey.msgModulus_pos hord_dvd) with heq | hlt
  · exact heq
  · exfalso
    set d := orderOf (g ^ (totientVal p q / msgModulus s))
    have hq_gt1 : 1 < msgModulus s / d := by
      have hmul := Nat.div_mul_cancel hord_dvd
      nlinarith [orderOf_pos (g ^ (totientVal p q / msgModulus s))]
    set p0 := (msgModulus s / d).minFac
    have hp0_prime : p0.Prime := Nat.minFac_prime hq_gt1.ne'
    have hp0_dvd_sigma : p0 ∣ msgModulus s :=
      dvd_trans (Nat.minFac_dvd _) (Nat.div_dvd_of_dvd hord_dvd)
    have hmem_s : ∃ i : Fin k, s i = p0 := by
      have hlist : ∀ l : List (Fin k), p0 ∣ (l.map s).prod → ∃ i ∈ l, p0 ∣ s i := by
        intro l hl
        induction l with
        | nil =>
          simp only [List.map_nil, List.prod_nil] at hl
          exact absurd hl hp0_prime.not_dvd_one
        | cons i l ih =>
          simp only [List.map_cons, List.prod_cons] at hl
          rcases hp0_prime.dvd_mul.mp hl with hi_dvd | hl_dvd
          · exact ⟨i, List.mem_cons_self, hi_dvd⟩
          · obtain ⟨j, hj_mem, hj_dvd⟩ := ih hl_dvd
            exact ⟨j, List.mem_cons_of_mem _ hj_mem, hj_dvd⟩
      obtain ⟨i, _, hi_dvd⟩ := hlist (List.finRange k) hp0_dvd_sigma
      exact ⟨i,
        (((hkey.s_prime i).eq_one_or_self_of_dvd p0 hi_dvd).resolve_left hp0_prime.ne_one).symm⟩
    obtain ⟨i, hi⟩ := hmem_s
    have hd_dvd_div : d ∣ msgModulus s / s i := by
      have hdiv : msgModulus s / d = p0 * ((msgModulus s / d) / p0) :=
        (Nat.mul_div_cancel' (Nat.minFac_dvd _)).symm
      have hmul_eq : msgModulus s = p0 * (d * ((msgModulus s / d) / p0)) := by
        calc
          msgModulus s = d * (msgModulus s / d) := (Nat.mul_div_cancel' hord_dvd).symm
          _ = d * (p0 * ((msgModulus s / d) / p0)) := by nth_rw 1 [hdiv]
          _ = p0 * (d * ((msgModulus s / d) / p0)) := by ring
      have hdiv_si : msgModulus s / s i = d * ((msgModulus s / d) / p0) := by
        conv_lhs => rw [hi, hmul_eq, Nat.mul_div_right _ hp0_prime.pos]
      exact ⟨(msgModulus s / d) / p0, hdiv_si⟩
    have hpow_div : g ^ (totientVal p q / s i) = 1 := by
      have hdiv_eq : totientVal p q / s i =
          (totientVal p q / msgModulus s) * (msgModulus s / s i) := by
        rcases hkey.sigma_dvd_totient with ⟨c, hc⟩
        rcases dvd_msgModulus s i with ⟨u, hu⟩
        have h1 : totientVal p q / s i = u * c := by
          rw [hc, hu, mul_assoc, Nat.mul_div_right _ (hkey.s_pos i)]
        have h2 : totientVal p q / msgModulus s = c := by
          rw [hc, Nat.mul_div_right _ hkey.msgModulus_pos]
        have h3 : msgModulus s / s i = u := by
          rw [hu, Nat.mul_div_right _ (hkey.s_pos i)]
        rw [h1, h2, h3, mul_comm]
      rw [hdiv_eq, pow_mul]
      exact orderOf_dvd_iff_pow_eq_one.mp hd_dvd_div
    exact hkey.gen_nontrivial i hpow_div

/-- **Subgroup witness characterization**: `enc p q s g m r` is an `σ`-th power residue if and
only if `msgModulus s ∣ m`. -/
theorem enc_isSigmaResidue_iff {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (modulus p q))ˣ}
    (hkey : ValidKey p q k s g) (m : ℕ) (r : (ZMod (modulus p q))ˣ) :
    IsSigmaResidue p q (msgModulus s) (enc p q s g m r) ↔ msgModulus s ∣ m := by
  rw [isSigmaResidue_iff_pow_cofactor_eq_one hkey]
  have hr : (r ^ msgModulus s) ^ (totientVal p q / msgModulus s) = 1 := by
    rw [← pow_mul, Nat.mul_div_cancel' hkey.sigma_dvd_totient]
    exact hkey.pow_totientVal_eq_one r
  rw [enc, mul_pow, hr, mul_one, ← pow_mul, mul_comm m _, pow_mul]
  rw [← orderOf_dvd_iff_pow_eq_one, hkey.orderOf_gen_pow_cofactor]

/-- **Pairwise coset disjointness**: two ciphertexts lie in the same `σ`-th power coset iff their
plaintexts agree modulo `msgModulus s`. -/
theorem enc_same_coset_iff {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (modulus p q))ˣ}
    (hkey : ValidKey p q k s g) (m₁ m₂ : ℕ) (r₁ r₂ : (ZMod (modulus p q))ˣ) :
    (∃ r : (ZMod (modulus p q))ˣ, enc p q s g m₁ r₁ = enc p q s g m₂ r₂ * r ^ msgModulus s) ↔
      m₁ % msgModulus s = m₂ % msgModulus s := by
  constructor
  · rintro ⟨r, heq⟩
    have hdec := congrArg (dec p q s g) heq
    rw [dec_enc_mod hkey m₁ r₁] at hdec
    have hmul : enc p q s g m₂ r₂ * r ^ msgModulus s = enc p q s g m₂ (r₂ * r) := by
      simp only [enc, mul_pow, mul_assoc]
    rw [hmul, dec_enc_mod hkey m₂ (r₂ * r)] at hdec
    exact Option.some.inj hdec
  · intro hmod
    have hdec₁ := dec_enc_mod hkey m₁ r₁
    have hdec₂ := dec_enc_mod hkey m₂ r₂
    wlog hle : m₂ ≤ m₁ generalizing m₁ m₂ r₁ r₂
    · have hlt : m₁ ≤ m₂ := le_of_not_ge hle
      obtain ⟨r, hr⟩ := this m₂ m₁ r₂ r₁ hmod.symm hdec₂ hdec₁ hlt
      refine ⟨r⁻¹, ?_⟩
      rw [hr, mul_assoc, inv_pow, mul_inv_cancel, mul_one]
    have hdvd : msgModulus s ∣ m₁ - m₂ := by
      have h1 := Nat.div_add_mod m₁ (msgModulus s)
      have h2 := Nat.div_add_mod m₂ (msgModulus s)
      have hdiv_le : m₂ / msgModulus s ≤ m₁ / msgModulus s := Nat.div_le_div_right hle
      refine ⟨m₁ / msgModulus s - m₂ / msgModulus s, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    rcases hdvd with ⟨t, ht⟩
    have hm₁ : m₁ = m₂ + msgModulus s * t := by omega
    refine ⟨(g ^ t * r₁ * r₂⁻¹), ?_⟩
    rw [enc, enc, hm₁, pow_add, Nat.mul_comm (msgModulus s) t, mul_pow, mul_pow, inv_pow]
    calc
      g ^ m₂ * g ^ (t * msgModulus s) * r₁ ^ msgModulus s =
          g ^ m₂ * (g ^ t) ^ msgModulus s * r₁ ^ msgModulus s *
            (r₂ ^ msgModulus s * (r₂ ^ msgModulus s)⁻¹) := by
        rw [pow_mul, mul_inv_cancel, mul_one]
      _ = g ^ m₂ * r₂ ^ msgModulus s *
            ((g ^ t) ^ msgModulus s * r₁ ^ msgModulus s * (r₂ ^ msgModulus s)⁻¹) := by
        ac_rfl

/-- **Cofactor obstruction**: if `d > 0` divides both `p - 1` and `q - 1` for distinct primes
`p ≠ q`, then every unit `g : (ZMod (p * q))ˣ` satisfies `g ^ (φ / d) = 1`. -/
theorem pow_totientVal_div_eq_one_of_dvd_both {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hd0 : 0 < d) (hdp : d ∣ p - 1) (hdq : d ∣ q - 1)
    (g : (ZMod (modulus p q))ˣ) :
    g ^ (totientVal p q / d) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  apply (ZMod.unitsChineseRemainder hcop).injective
  rw [map_pow, map_one]
  refine Prod.ext ?_ ?_
  · have hdvd_p : p - 1 ∣ totientVal p q / d := by
      rcases hdq with ⟨v, hv⟩
      refine ⟨v, ?_⟩
      rw [totientVal, hv, mul_left_comm, Nat.mul_div_right _ hd0]
    rcases hdvd_p with ⟨v, hv⟩
    rw [hv]
    change (MonoidHom.fst (ZMod p)ˣ (ZMod q)ˣ)
      (ZMod.unitsChineseRemainder hcop g ^ ((p - 1) * v)) = 1
    rw [map_pow, pow_mul, ZMod.units_pow_card_sub_one_eq_one, one_pow]
  · have hdvd_q : q - 1 ∣ totientVal p q / d := by
      rcases hdp with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      rw [totientVal, hu, mul_assoc, Nat.mul_div_right _ hd0, mul_comm]
    rcases hdvd_q with ⟨u, hu⟩
    rw [hu]
    change (MonoidHom.snd (ZMod p)ˣ (ZMod q)ˣ)
      (ZMod.unitsChineseRemainder hcop g ^ ((q - 1) * u)) = 1
    rw [map_pow, pow_mul, ZMod.units_pow_card_sub_one_eq_one, one_pow]

/-- No `ValidKey` can exist when any factor `s i` divides both `p - 1` and `q - 1`. -/
theorem not_validKey_of_dvd_both {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (modulus p q))ˣ}
    (i : Fin k) (hdp : s i ∣ p - 1) (hdq : s i ∣ q - 1) :
    ¬ ValidKey p q k s g := by
  intro hkey
  exact hkey.gen_nontrivial i
    (pow_totientVal_div_eq_one_of_dvd_both hkey.p_prime hkey.q_prime hkey.p_ne_q
      (hkey.s_pos i) hdp hdq g)

/-! ### Exact `PMF` rerandomization and coset uniformity -/

/-- Rerandomize a ciphertext `c : (ZMod (p * q))ˣ` by multiplying by `r ^ msgModulus s` for
uniform `r : (ZMod (p * q))ˣ`. -/
@[expose] noncomputable def rerand (p q : ℕ) [NeZero (modulus p q)] {k : ℕ} (s : Fin k → ℕ)
    (c : (ZMod (modulus p q))ˣ) : ProbComp (ZMod (modulus p q))ˣ := do
  let r ← ProbComp.uniform (ZMod (modulus p q))ˣ
  return c * r ^ msgModulus s

/-- Probabilistic Naccache–Stern encryption drawing uniform `r : (ZMod (p * q))ˣ`. -/
@[expose] noncomputable def encProb (p q : ℕ) [NeZero (modulus p q)] {k : ℕ} (s : Fin k → ℕ)
    (g : (ZMod (modulus p q))ˣ) (m : ℕ) : ProbComp (ZMod (modulus p q))ˣ :=
  rerand p q s (g ^ m)

/-- Multiplying any element drawn from `rerand` by `r₀ ^ msgModulus s` leaves the distribution
invariant. -/
theorem eval_rerand_mul_sigma_pow {p q : ℕ} [NeZero (modulus p q)] {k : ℕ} (s : Fin k → ℕ)
    (c r₀ : (ZMod (modulus p q))ˣ) :
    (ProbComp.eval (rerand p q s c)).map (· * r₀ ^ msgModulus s) =
      ProbComp.eval (rerand p q s c) := by
  simp only [rerand, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.mulRight r₀), PMF.bind_map]
  rw [PMF.map_bind]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (modulus p q))ˣ)) (funext fun r => ?_)
  simp only [Function.comp_apply, PMF.pure_map, Equiv.coe_mulRight, mul_pow, mul_assoc]

/-- Exact plaintext shift by multiples of `msgModulus s` preserves the exact ciphertext
distribution. -/
theorem eval_encProb_add_mul_msgModulus {p q : ℕ} [NeZero (modulus p q)] {k : ℕ}
    (s : Fin k → ℕ) (g : (ZMod (modulus p q))ˣ) (m t : ℕ) :
    ProbComp.eval (encProb p q s g (m + t * msgModulus s)) =
      ProbComp.eval (encProb p q s g m) := by
  simp only [encProb, rerand, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.mulLeft (g ^ t)), PMF.bind_map]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (modulus p q))ˣ)) (funext fun r => ?_)
  simp only [Function.comp_apply, Equiv.coe_mulLeft, pow_add, mul_pow, ← pow_mul,
    Nat.mul_comm t (msgModulus s), mul_assoc]

/-- The probabilistic encryption distribution `encProb p q s g m` depends only on
`m % msgModulus s`. -/
theorem eval_encProb_eq_mod {p q : ℕ} [NeZero (modulus p q)] {k : ℕ} (s : Fin k → ℕ)
    (g : (ZMod (modulus p q))ˣ) (m : ℕ) :
    ProbComp.eval (encProb p q s g m) = ProbComp.eval (encProb p q s g (m % msgModulus s)) := by
  have hm : m = m % msgModulus s + m / msgModulus s * msgModulus s := by
    have h := Nat.div_add_mod m (msgModulus s)
    rw [Nat.mul_comm] at h
    omega
  conv_lhs => rw [hm]
  exact eval_encProb_add_mul_msgModulus s g (m % msgModulus s) (m / msgModulus s)

/-- Any two plaintexts congruent modulo `msgModulus s` induce identical ciphertext
distributions. -/
theorem eval_encProb_eq_of_modEq {p q : ℕ} [NeZero (modulus p q)] {k : ℕ} (s : Fin k → ℕ)
    (g : (ZMod (modulus p q))ˣ) {m₁ m₂ : ℕ} (hmod : m₁ ≡ m₂ [MOD msgModulus s]) :
    ProbComp.eval (encProb p q s g m₁) = ProbComp.eval (encProb p q s g m₂) := by
  rw [eval_encProb_eq_mod s g m₁, eval_encProb_eq_mod s g m₂]
  rw [Nat.ModEq] at hmod
  rw [hmod]

/-- **Exact rerandomization distribution invariance**: rerandomizing a fresh ciphertext from
`encProb` leaves the distribution invariant. -/
theorem eval_rerand_encProb {p q : ℕ} [NeZero (modulus p q)] {k : ℕ} (s : Fin k → ℕ)
    (g : (ZMod (modulus p q))ˣ) (m : ℕ) :
    ProbComp.eval (do
        let c ← encProb p q s g m
        rerand p q s c) =
      ProbComp.eval (encProb p q s g m) := by
  simp only [rerand, ProbComp.eval_bind]
  rw [PMF.bind_comm]
  have hcongr : ∀ r₀ : (ZMod (modulus p q))ˣ,
      ((ProbComp.eval (encProb p q s g m)).bind fun c =>
        ProbComp.eval (pure (c * r₀ ^ msgModulus s))) =
      ProbComp.eval (encProb p q s g m) := fun r₀ => by
    have hmap := eval_rerand_mul_sigma_pow s (g ^ m) r₀
    rw [← PMF.bind_pure_comp] at hmap
    simpa only [encProb, ProbComp.eval_pure, Function.comp_def] using hmap
  have hstep : ∀ r₀ ∈ (ProbComp.eval (ProbComp.uniform (ZMod (modulus p q))ˣ)).support,
      ((ProbComp.eval (encProb p q s g m)).bind fun c =>
        ProbComp.eval (pure (c * r₀ ^ msgModulus s))) =
      ProbComp.eval (encProb p q s g m) := fun r₀ _ => hcongr r₀
  exact (Cslib.Probability.PMF.bind_congr_on_support _ _ _ hstep).trans (PMF.bind_const _ _)

/-- **Exact homomorphic distribution equality**: multiplying two independent ciphertexts from
`encProb` has the exact same distribution as encrypting `(m₁ + m₂) % msgModulus s`. -/
theorem eval_encProb_mul_eq {p q : ℕ} [NeZero (modulus p q)] {k : ℕ} (s : Fin k → ℕ)
    (g : (ZMod (modulus p q))ˣ) (m₁ m₂ : ℕ) :
    ProbComp.eval (do
        let c₁ ← encProb p q s g m₁
        let c₂ ← encProb p q s g m₂
        return c₁ * c₂) =
      ProbComp.eval (encProb p q s g ((m₁ + m₂) % msgModulus s)) := by
  rw [← eval_encProb_eq_mod s g (m₁ + m₂), ProbComp.eval_bind]
  have hstep : ∀ c₁ ∈ (ProbComp.eval (encProb p q s g m₁)).support,
      ((ProbComp.eval (encProb p q s g m₂)).bind fun c₂ => ProbComp.eval (pure (c₁ * c₂))) =
      ProbComp.eval (rerand p q s (c₁ * g ^ m₂)) := fun c₁ _ => by
    simp only [encProb, rerand, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (modulus p q))ˣ)) (funext fun r₂ => ?_)
    rw [mul_assoc]
  simp only [ProbComp.eval_bind]
  rw [Cslib.Probability.PMF.bind_congr_on_support _ _ _ hstep]
  simp only [encProb, rerand, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [PMF.bind_bind]
  simp only [PMF.pure_bind]
  have hshift : ∀ r₁ : (ZMod (modulus p q))ˣ,
      ((PMF.uniformOfFintype (ZMod (modulus p q))ˣ).bind fun r₂ =>
        PMF.pure (g ^ m₁ * r₁ ^ msgModulus s * g ^ m₂ * r₂ ^ msgModulus s)) =
      (PMF.uniformOfFintype (ZMod (modulus p q))ˣ).bind fun r₂ =>
        PMF.pure (g ^ (m₁ + m₂) * r₂ ^ msgModulus s) := fun r₁ => by
    conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.mulLeft r₁), PMF.bind_map]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (modulus p q))ˣ)) (funext fun r₂ => ?_)
    simp only [Function.comp_apply, Equiv.coe_mulLeft, pow_add, mul_pow]
    refine congrArg PMF.pure ?_
    simp only [mul_assoc, mul_left_comm, mul_comm]
  have hcongr2 : ∀ r₁ ∈ (PMF.uniformOfFintype (ZMod (modulus p q))ˣ).support,
      ((PMF.uniformOfFintype (ZMod (modulus p q))ˣ).bind fun r₂ =>
        PMF.pure (g ^ m₁ * r₁ ^ msgModulus s * g ^ m₂ * r₂ ^ msgModulus s)) =
      (PMF.uniformOfFintype (ZMod (modulus p q))ˣ).bind fun r₂ =>
        PMF.pure (g ^ (m₁ + m₂) * r₂ ^ msgModulus s) := fun r₁ _ => hshift r₁
  exact (Cslib.Probability.PMF.bind_congr_on_support _ _ _ hcongr2).trans (PMF.bind_const _ _)

end Cslib.Crypto.NaccacheStern
