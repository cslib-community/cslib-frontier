/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity
public import CslibFrontier.Foundations.Data.ZMod.CRTUnits
public import CslibFrontier.Probability.Uniform
public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.Data.ZMod.Units
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Benaloh Higher-Residuosity Additively Homomorphic Encryption

This module formalizes the algebraic core and finite-modulus distribution properties of Benaloh's
higher-residuosity public-key encryption scheme (J. Benaloh, *Dense Probabilistic Encryption*,
SAC 1994), including the composite-`r` prime-factor non-degeneracy condition (L. Fousse,
P. Lafourcade, and M. Alnuaimi, LATINCRYPT 2011).

For distinct odd primes `p ≠ q` with modulus `n = p * q`, totient `φ = (p - 1) * (q - 1)`, block
size `r ≥ 2` satisfying `r ∣ p - 1`, `Nat.Coprime r ((p - 1) / r)`, and `Nat.Coprime r (q - 1)`,
and a public base `y ∈ (ZMod n)ˣ` with `y ^ (φ / f) ≠ 1` for every prime `f ∣ r` (which reduces to
`y ^ (φ / r) ≠ 1` when `r` is prime, via `BenalohParams.ofPrime`):

1. **Encryption and computable decryption (`encrypt`, `decryptWithBase`, `decryptRaw`,
   `BenalohParams.decrypt`):** a message `m : ℕ` is encrypted with blinding unit `u : (ZMod n)ˣ` as
   `y ^ m * u ^ r`. Decryption raises the ciphertext to `decExp = φ / r` and searches
   `List.finRange r` for `m` with `decBase ^ m = c ^ decExp` where `decBase = y ^ decExp`, so
   concrete decryption evaluates via `decide`.
2. **Exact `r`-th residuosity characterization & direct-product splitting
   (`isRthResidue_iff_pow_decExp_eq_one`, `orderOf_decBase`, `decBase_pow_isRthResidue_iff`,
   `disjoint_zpowers_decBase_rthResidue`, `card_rthResidueFinset`):** the subgroup `R_r` of `r`-th
   residues in `(ZMod n)ˣ` is exactly `{z | z ^ (φ / r) = 1}`, has cardinality `φ / r` (index `r`),
   and is disjoint from `Subgroup.zpowers decBase` because `Nat.Coprime r ((p - 1) / r)`.
3. **Correctness & additive homomorphism mod `r` (`decrypt_encrypt`, `decrypt_encrypt_mod`,
   `encrypt_mul_encrypt_mod`, `decrypt_mul`, `decrypt_pow`, `decrypt_rerandomize`):**
   `decrypt (encrypt y r m u) = some (m % r)` (hence `some m` for `m < r`), ciphertext
   multiplication adds plaintexts modulo `r`, exponentiation scales plaintexts modulo `r`, and
   multiplying by `v ^ r` leaves decryption unchanged.
4. **Re-randomization, exact `PMF` coset uniformity & `r`-th residuosity bridge
   (`rthResidueDist_eq_uniformOfFinset`, `encryptDist_eq_uniformOfFinset`, `encryptDist_apply`,
   `encryptDist_mod`, `rerandomize_eq_encryptDist`, `encryptDist_mul_left`,
   `encryptDist_mul_encryptDist`, `abs_encryptDist_sub_le_rthResiduosity`):** for uniform
   `u : (ZMod n)ˣ`, `u ^ r` is uniform over `R_r`, `encrypt y r m u` is uniform over the coset
   `y ^ m * R_r` of size `φ / r`, depends only on `m % r`, is invariant under re-randomization and
   homomorphic combination, and any two messages' ciphertext distributions are bounded in
   distinguishing gap by two evaluations against the `r`-th residue vs. uniform-unit gap.
5. **Special case `r = 2` (`isRthResidue_two_iff`, `rthResidueSubgroup_two_eq_square`,
   `isRthResidue_two_iff_mem_quadResidueSet`, `BenalohParams.odd_r`,
   `pow_totient_div_two_eq_one`):**
   `IsRthResidue n 2` coincides with `IsSquare` and `Cslib.Crypto.quadResidueSet`, while
   `BenalohParams` forces `Odd r` because `2 ∣ q - 1` for every odd prime `q` (and `z ^ (φ / 2) = 1`
   for every unit modulo a product of distinct odd primes).
6. **Generic failure lemmas (`pow_totient_div_eq_one_of_dvd_q_sub_one`,
   `decryptRaw_eq_some_zero_of_isRthResidue`, `isRthResidue_pow_totient_div_of_dvd_quot`):**
   if `r ∣ q - 1`, every unit satisfies `z ^ (φ / r) = 1`; if `y` is an `r`-th residue, `decryptRaw`
   collapses every plaintext to `some 0`; and if `r ∣ (p - 1) / r`, then `y ^ (φ / r)` itself falls
   into `R_r`, breaking the `⟨decBase⟩ ∩ R_r = {1}` splitting.

## Main definitions

* `Cslib.Crypto.Computational.Benaloh.rthPowHom`: the `r`-th power endomorphism on `(ZMod n)ˣ`.
* `Cslib.Crypto.Computational.Benaloh.rthResidueSubgroup`: the subgroup of `r`-th residues in
  `(ZMod n)ˣ`.
* `Cslib.Crypto.Computational.Benaloh.IsRthResidue`: predicate asserting `x = u ^ r` for some unit
  `u : (ZMod n)ˣ`.
* `Cslib.Crypto.Computational.Benaloh.rthResidueFinset`: the finite set of `r`-th residues in
  `(ZMod n)ˣ`.
* `Cslib.Crypto.Computational.Benaloh.encrypt`: Benaloh encryption `y ^ m * u ^ r`.
* `Cslib.Crypto.Computational.Benaloh.decryptWithBase`,
  `Cslib.Crypto.Computational.Benaloh.decryptRaw`: computable bounded discrete-log decryption on
  `List.finRange r`.
* `Cslib.Crypto.Computational.Benaloh.BenalohParams`: valid Benaloh key parameters `(p, q, r, y)`
  with `BenalohParams.ofPrime`, `BenalohParams.modulus`, `BenalohParams.totient`,
  `BenalohParams.decExp`, `BenalohParams.decBase`, `BenalohParams.decrypt`, `BenalohParams.coset`,
  `BenalohParams.cosetFinset`.
* `Cslib.Crypto.Computational.Benaloh.rthResidueDist`: law of `u ^ r` for uniform `u : (ZMod n)ˣ`.
* `Cslib.Crypto.Computational.Benaloh.BenalohParams.encryptDist`: law of `encrypt P.y P.r m u` for
  uniform `u : (ZMod P.modulus)ˣ`.

## Main results

* `Cslib.Crypto.Computational.Benaloh.isRthResidue_two_iff`,
  `Cslib.Crypto.Computational.Benaloh.rthResidueSubgroup_two_eq_square`,
  `Cslib.Crypto.Computational.Benaloh.isRthResidue_two_iff_mem_quadResidueSet`: equivalence of
  `2`-nd residues with squares and `Cslib.Crypto.quadResidueSet`.
* `Cslib.Crypto.Computational.Benaloh.BenalohParams.odd_r`,
  `Cslib.Crypto.Computational.Benaloh.pow_totient_div_two_eq_one`: oddness of `r` in
  `BenalohParams` and collapse of `z ^ (φ / 2)` for distinct odd primes.
* `Cslib.Crypto.Computational.Benaloh.BenalohParams.orderOf_decBase`,
  `Cslib.Crypto.Computational.Benaloh.BenalohParams.isRthResidue_iff_pow_decExp_eq_one`,
  `Cslib.Crypto.Computational.Benaloh.BenalohParams.decBase_pow_isRthResidue_iff`,
  `Cslib.Crypto.Computational.Benaloh.BenalohParams.disjoint_zpowers_decBase_rthResidue`,
  `Cslib.Crypto.Computational.Benaloh.BenalohParams.card_rthResidueFinset`: exact order, Euler
  criterion for `r`-th residuosity, direct-product disjointness, and subgroup cardinality `φ / r`.
* `Cslib.Crypto.Computational.Benaloh.BenalohParams.decrypt_encrypt_mod`,
  `Cslib.Crypto.Computational.Benaloh.BenalohParams.decrypt_encrypt`,
  `Cslib.Crypto.Computational.Benaloh.encrypt_mul_encrypt_mod`,
  `Cslib.Crypto.Computational.Benaloh.BenalohParams.decrypt_mul`,
  `Cslib.Crypto.Computational.Benaloh.BenalohParams.decrypt_pow`,
  `Cslib.Crypto.Computational.Benaloh.BenalohParams.decrypt_rerandomize`: exact decryption
  correctness, additive and scalar homomorphisms modulo `r`, and re-randomization invariance.
* `Cslib.Crypto.Computational.Benaloh.rthResidueDist_eq_uniformOfFinset`,
  `Cslib.Crypto.Computational.Benaloh.BenalohParams.encryptDist_eq_uniformOfFinset`,
  `Cslib.Crypto.Computational.Benaloh.BenalohParams.encryptDist_apply`,
  `Cslib.Crypto.Computational.Benaloh.BenalohParams.encryptDist_mod`,
  `Cslib.Crypto.Computational.Benaloh.BenalohParams.encryptDist_eq_of_modEq`,
  `Cslib.Crypto.Computational.Benaloh.BenalohParams.rerandomize_eq_encryptDist`,
  `Cslib.Crypto.Computational.Benaloh.BenalohParams.encryptDist_mul_left`,
  `Cslib.Crypto.Computational.Benaloh.BenalohParams.encryptDist_mul_encryptDist`,
  `Cslib.Crypto.Computational.Benaloh.BenalohParams.abs_encryptDist_sub_le_rthResiduosity`:
  exact `PMF` uniformity on `R_r` and its cosets, distribution-level homomorphism and
  re-randomization, and fixed-modulus triangle-inequality bridge to `r`-th residuosity.
* `Cslib.Crypto.Computational.Benaloh.pow_totient_div_eq_one_of_dvd_q_sub_one`,
  `Cslib.Crypto.Computational.Benaloh.decryptRaw_eq_some_zero_of_isRthResidue`,
  `Cslib.Crypto.Computational.Benaloh.isRthResidue_pow_totient_div_of_dvd_quot`: generic parameter
  violation consequences.

## Scope

* Benaloh (1994) and Fousse–Lafourcade–Alnuaimi (2011) are cited in plain prose without verifying
  local PDF copies, so no page, section, or theorem numbers are claimed.
* This module covers the fixed-modulus algebraic scheme, exact `PMF` uniformity/re-randomization,
  and direct `PMF` distinguishing-gap bridge to `r`-th residuosity. Key-generation algorithms,
  baby-step giant-step decryption, binary word encodings, and asymptotic uniform strict-PPT
  IND-CPA security (`IsPPTOn` / `Encryption.INDCPA`) are out of scope.
* As recorded in `isRthResidue_pow_totient_div_of_dvd_quot`, violating `Nat.Coprime r ((p - 1) / r)`
  breaks the `⟨decBase⟩ ∩ R_r = {1}` splitting (making `decBase ∈ R_r` when `r ∣ (p - 1) / r`),
  even though raw `c ^ (φ / r)` decryption can still succeed for a suitable non-`r`-th-residue `y`
  (illustrated in the companion test file at `p = 19, q = 5, r = 3`).

## References

* J. Benaloh, *Dense Probabilistic Encryption*, Proceedings of the Workshop on Selected Areas of
  Cryptography (SAC), 1994 (recalled without local PDF inspection; no page locators asserted).
* L. Fousse, P. Lafourcade, and M. Alnuaimi, *Benaloh's Dense Probabilistic Encryption Revisited*,
  LATINCRYPT 2011 (composite-`r` prime-factor check recalled without local PDF inspection).
-/

public section

namespace Cslib.Crypto.Computational.Benaloh

open Cslib.Probability
open scoped ENNReal

/-! ### `r`-th residues and the `r = 2` quadratic-residuosity connection -/

/-- The `r`-th power group endomorphism `u ↦ u ^ r` on `(ZMod n)ˣ`. -/
@[expose] def rthPowHom (n r : ℕ) : (ZMod n)ˣ →* (ZMod n)ˣ :=
  powMonoidHom r

/-- The subgroup of `r`-th residues in `(ZMod n)ˣ`. -/
@[expose] def rthResidueSubgroup (n r : ℕ) : Subgroup (ZMod n)ˣ :=
  (rthPowHom n r).range

/-- An element `x : (ZMod n)ˣ` is an `r`-th residue if `x = u ^ r` for some unit `u : (ZMod n)ˣ`. -/
@[expose] def IsRthResidue (n r : ℕ) (x : (ZMod n)ˣ) : Prop :=
  ∃ u : (ZMod n)ˣ, u ^ r = x

/-- Membership in `rthResidueSubgroup n r` coincides with `IsRthResidue n r`. -/
theorem mem_rthResidueSubgroup_iff (n r : ℕ) (x : (ZMod n)ˣ) :
    x ∈ rthResidueSubgroup n r ↔ IsRthResidue n r x :=
  Iff.rfl

/-- `1` is an `r`-th residue for every `n` and `r`. -/
theorem isRthResidue_one (n r : ℕ) : IsRthResidue n r 1 :=
  ⟨1, one_pow r⟩

/-- Every `r`-th power `u ^ r` is an `r`-th residue. -/
theorem isRthResidue_pow {n : ℕ} (r : ℕ) (u : (ZMod n)ˣ) : IsRthResidue n r (u ^ r) :=
  ⟨u, rfl⟩

/-- `r`-th residues are closed under multiplication. -/
theorem isRthResidue_mul {n r : ℕ} {x z : (ZMod n)ˣ}
    (hx : IsRthResidue n r x) (hz : IsRthResidue n r z) : IsRthResidue n r (x * z) := by
  rcases hx with ⟨u, rfl⟩
  rcases hz with ⟨v, rfl⟩
  exact ⟨u * v, mul_pow u v r⟩

/-- `r`-th residues are closed under inversion. -/
theorem isRthResidue_inv {n r : ℕ} {x : (ZMod n)ˣ} (hx : IsRthResidue n r x) :
    IsRthResidue n r x⁻¹ := by
  rcases hx with ⟨u, rfl⟩
  exact ⟨u⁻¹, inv_pow u r⟩

/-- `r`-th residues are closed under natural-number powers. -/
theorem isRthResidue_pow_of_isRthResidue {n r : ℕ} {x : (ZMod n)ˣ}
    (hx : IsRthResidue n r x) (k : ℕ) : IsRthResidue n r (x ^ k) := by
  rcases hx with ⟨u, rfl⟩
  exact ⟨u ^ k, by rw [← pow_mul, mul_comm, pow_mul]⟩

/-- A unit modulo `p * q` (for coprime `p, q`) is an `r`-th residue iff both Chinese remainder
components are `r`-th powers in `(ZMod p)ˣ` and `(ZMod q)ˣ`. -/
theorem isRthResidue_iff_unitsChineseRemainder {p q r : ℕ} (h : p.Coprime q)
    (x : (ZMod (p * q))ˣ) :
    IsRthResidue (p * q) r x ↔
      (∃ a : (ZMod p)ˣ, a ^ r = (ZMod.unitsChineseRemainder h x).fst) ∧
      (∃ b : (ZMod q)ˣ, b ^ r = (ZMod.unitsChineseRemainder h x).snd) := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨⟨(ZMod.unitsChineseRemainder h u).fst, ?_⟩,
      ⟨(ZMod.unitsChineseRemainder h u).snd, ?_⟩⟩
    · rw [map_pow]
      exact ((MonoidHom.fst (ZMod p)ˣ (ZMod q)ˣ).map_pow
        (ZMod.unitsChineseRemainder h u) r).symm
    · rw [map_pow]
      exact ((MonoidHom.snd (ZMod p)ˣ (ZMod q)ˣ).map_pow
        (ZMod.unitsChineseRemainder h u) r).symm
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨(ZMod.unitsChineseRemainder h).symm (a, b), (ZMod.unitsChineseRemainder h).injective ?_⟩
    rw [map_pow, MulEquiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · exact ((MonoidHom.fst (ZMod p)ˣ (ZMod q)ˣ).map_pow (a, b) r).trans ha
    · exact ((MonoidHom.snd (ZMod p)ˣ (ZMod q)ˣ).map_pow (a, b) r).trans hb

/-- For `r = 2`, `IsRthResidue n 2 x` is equivalent to `IsSquare x`. -/
theorem isRthResidue_two_iff (n : ℕ) (x : (ZMod n)ˣ) :
    IsRthResidue n 2 x ↔ IsSquare x := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, sq u⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, sq u⟩

/-- For `r = 2`, `rthResidueSubgroup n 2` equals `Subgroup.square (ZMod n)ˣ`. -/
theorem rthResidueSubgroup_two_eq_square (n : ℕ) :
    rthResidueSubgroup n 2 = Subgroup.square (ZMod n)ˣ := by
  ext x
  rw [mem_rthResidueSubgroup_iff, Subgroup.mem_square, isRthResidue_two_iff]

/-- For `r = 2` and a composite modulus `p * q`, `IsRthResidue (p * q) 2 x` matches membership in
`Cslib.Crypto.quadResidueSet p q`. -/
theorem isRthResidue_two_iff_mem_quadResidueSet (p q : ℕ) [NeZero (p * q)]
    (x : (ZMod (p * q))ˣ) :
    IsRthResidue (p * q) 2 x ↔ x ∈ Cslib.Crypto.quadResidueSet p q := by
  rw [Cslib.Crypto.mem_quadResidueSet_iff, Subgroup.mem_square, isRthResidue_two_iff]

/-- The finite set of `r`-th residues in `(ZMod n)ˣ`. -/
@[expose] noncomputable def rthResidueFinset (n r : ℕ) [NeZero n] : Finset (ZMod n)ˣ :=
  open scoped Classical in
  Finset.univ.filter fun x => IsRthResidue n r x

/-- Membership in `rthResidueFinset n r` coincides with `IsRthResidue n r`. -/
theorem mem_rthResidueFinset_iff (n r : ℕ) [NeZero n] (x : (ZMod n)ˣ) :
    x ∈ rthResidueFinset n r ↔ IsRthResidue n r x := by
  classical
  simp only [rthResidueFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `rthResidueFinset n r` is always nonempty since it contains `1`. -/
theorem rthResidueFinset_nonempty (n r : ℕ) [NeZero n] :
    (rthResidueFinset n r).Nonempty :=
  ⟨1, (mem_rthResidueFinset_iff n r 1).mpr (isRthResidue_one n r)⟩

/-! ### Private finite-group helpers -/

/-- In a finite cyclic group `G` with `r ∣ Fintype.card G`, an element `g` is an `r`-th power iff
`g ^ (Fintype.card G / r) = 1`. -/
private theorem exists_pow_eq_iff_of_isCyclic {G : Type*} [CommGroup G] [Fintype G] [IsCyclic G]
    {r : ℕ} (hr : r ∣ Fintype.card G) (g : G) :
    (∃ a : G, a ^ r = g) ↔ g ^ (Fintype.card G / r) = 1 := by
  have hcardPos : 0 < Fintype.card G := Fintype.card_pos
  have hrPos : 0 < r := Nat.pos_of_dvd_of_pos hr hcardPos
  have hmul : r * (Fintype.card G / r) = Fintype.card G := Nat.mul_div_cancel' hr
  have hqPos : 0 < Fintype.card G / r := Nat.div_pos (Nat.le_of_dvd hcardPos hr) hrPos
  constructor
  · rintro ⟨a, rfl⟩
    rw [← pow_mul, hmul, pow_card_eq_one]
  · intro hg
    obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := G)
    have hord : orderOf gen = Fintype.card G := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card]
    have hmem : g ∈ Submonoid.powers gen := by
      rw [mem_powers_iff_mem_zpowers]
      exact hgen g
    rcases hmem with ⟨k, rfl⟩
    rw [← pow_mul] at hg
    have hdvd0 : orderOf gen ∣ k * (Fintype.card G / r) := orderOf_dvd_of_pow_eq_one hg
    have hdvd1 : Fintype.card G ∣ k * (Fintype.card G / r) := hord ▸ hdvd0
    have hdvd : r * (Fintype.card G / r) ∣ k * (Fintype.card G / r) := hmul.symm ▸ hdvd1
    have hrk : r ∣ k := Nat.dvd_of_mul_dvd_mul_right hqPos hdvd
    rcases hrk with ⟨m, rfl⟩
    exact ⟨gen ^ m, by rw [← pow_mul, mul_comm]⟩

/-- In a finite commutative group `G`, if `r` is coprime to `Fintype.card G`, every element is an
`r`-th power. -/
private theorem exists_pow_eq_of_coprime_card {G : Type*} [CommGroup G] [Fintype G]
    {r : ℕ} (hcop : r.Coprime (Fintype.card G)) (g : G) :
    ∃ a : G, a ^ r = g := by
  refine ⟨g ^ r.gcdA (Fintype.card G), ?_⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm]
  have hbez : (r : ℤ) * r.gcdA (Fintype.card G) =
      1 - (Fintype.card G : ℤ) * r.gcdB (Fintype.card G) := by
    have h := Nat.gcd_eq_gcd_ab r (Fintype.card G)
    rw [hcop.gcd_eq_one] at h
    omega
  rw [hbez, zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow, inv_one,
    mul_one]

/-- In a finite commutative group `G` with `r ∣ Fintype.card G` and `k = Fintype.card G / r`, if
`Fintype.card G = (p - 1) * (q - 1)` for distinct primes `p, q` with `r ∣ p - 1` and `r ∣ q - 1`,
every unit modulo `p * q` satisfies `z ^ ((p - 1) * (q - 1) / r) = 1`. -/
theorem pow_totient_div_eq_one_of_dvd_q_sub_one {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hrp : r ∣ p - 1) (hrq : r ∣ q - 1) (z : (ZMod (p * q))ˣ) :
    z ^ ((p - 1) * (q - 1) / r) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  apply (ZMod.unitsChineseRemainder hcop).injective
  rw [map_pow, map_one]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_one]
    refine ((MonoidHom.fst (ZMod p)ˣ (ZMod q)ˣ).map_pow _ _).trans ?_
    rw [Nat.mul_div_assoc (p - 1) hrq, pow_mul]
    have hpcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    rw [← hpcard, pow_card_eq_one, one_pow]
  · rw [Prod.snd_one]
    refine ((MonoidHom.snd (ZMod p)ˣ (ZMod q)ˣ).map_pow _ _).trans ?_
    rw [← Nat.div_mul_right_comm hrp (q - 1), mul_comm ((p - 1) / r) (q - 1), pow_mul]
    have hqcard : Fintype.card (ZMod q)ˣ = q - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
    rw [← hqcard, pow_card_eq_one, one_pow]

/-- For distinct odd primes `p ≠ q`, every unit in `(ZMod (p * q))ˣ` satisfies
`z ^ ((p - 1) * (q - 1) / 2) = 1` (explaining why `r = 2` cannot distinguish quadratic residues via
a single exponentiation to `φ / 2`, unlike Benaloh with odd `r`). -/
theorem pow_totient_div_two_eq_one {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : 2 < p) (hq2 : 2 < q)
    (z : (ZMod (p * q))ˣ) :
    z ^ ((p - 1) * (q - 1) / 2) = 1 :=
  pow_totient_div_eq_one_of_dvd_q_sub_one hp hq hpq
    (Even.two_dvd (Nat.Prime.even_sub_one hp (Nat.ne_of_gt hp2)))
    (Even.two_dvd (Nat.Prime.even_sub_one hq (Nat.ne_of_gt hq2))) z

/-- If `r ∣ p - 1` and `r ∣ (p - 1) / r` (violating `Nat.Coprime r ((p - 1) / r)`), then
`y ^ ((p - 1) * (q - 1) / r)` is itself an `r`-th residue modulo `p * q` for every unit `y`. -/
theorem isRthResidue_pow_totient_div_of_dvd_quot {p q r : ℕ}
    (hrp : r ∣ p - 1) (hr2 : r ∣ (p - 1) / r) (y : (ZMod (p * q))ˣ) :
    IsRthResidue (p * q) r (y ^ ((p - 1) * (q - 1) / r)) := by
  rcases hr2 with ⟨k, hk⟩
  refine ⟨y ^ (k * (q - 1)), ?_⟩
  rw [← pow_mul, ← Nat.div_mul_right_comm hrp (q - 1), hk]
  congr 1
  ring

/-! ### Raw encryption, computable decryption, and `BenalohParams` -/

/-- Benaloh encryption of plaintext `m : ℕ` with public base `y`, block size `r`, and blinding unit
`u : (ZMod n)ˣ`: outputs `y ^ m * u ^ r`. -/
@[expose] def encrypt {n : ℕ} (y : (ZMod n)ˣ) (r m : ℕ) (u : (ZMod n)ˣ) : (ZMod n)ˣ :=
  y ^ m * u ^ r

/-- Computable bounded discrete-log search in `List.finRange r`: returns the least `m < r` with
`x ^ m = a`, or `none` if none exists. -/
@[expose] def decryptWithBase {n : ℕ} (x : (ZMod n)ˣ) (r : ℕ) (a : (ZMod n)ˣ) : Option ℕ :=
  ((List.finRange r).find? fun m => decide (x ^ m.val = a)).map Fin.val

/-- Raw Benaloh decryption using exponent `exp` (typically `(p - 1) * (q - 1) / r`): raises `y` and
`c` to `exp` and searches `List.finRange r` via `decryptWithBase`. -/
@[expose] def decryptRaw {n : ℕ} (y : (ZMod n)ˣ) (r exp : ℕ) (c : (ZMod n)ˣ) : Option ℕ :=
  decryptWithBase (y ^ exp) r (c ^ exp)

/-- Multiplying two ciphertexts adds their plaintexts and multiplies their blinding units. -/
theorem encrypt_mul_encrypt {n : ℕ} (y : (ZMod n)ˣ) (r m₁ m₂ : ℕ) (u₁ u₂ : (ZMod n)ˣ) :
    encrypt y r m₁ u₁ * encrypt y r m₂ u₂ = encrypt y r (m₁ + m₂) (u₁ * u₂) := by
  rw [encrypt, encrypt, encrypt, pow_add, mul_pow, mul_mul_mul_comm]

/-- Multiplying two ciphertexts equals an encryption of `(m₁ + m₂) % r` with explicit re-folded
blinding unit `y ^ ((m₁ + m₂) / r) * (u₁ * u₂)`. -/
theorem encrypt_mul_encrypt_mod {n : ℕ} (y : (ZMod n)ˣ) (r m₁ m₂ : ℕ) (u₁ u₂ : (ZMod n)ˣ) :
    encrypt y r m₁ u₁ * encrypt y r m₂ u₂ =
      encrypt y r ((m₁ + m₂) % r) (y ^ ((m₁ + m₂) / r) * (u₁ * u₂)) := by
  rw [encrypt_mul_encrypt]
  simp only [encrypt, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
  congr 2
  rw [mul_comm ((m₁ + m₂) / r) r, Nat.mod_add_div]

/-- If `y` is an `r`-th residue modulo `p * q`, raw decryption at exponent `(p - 1) * (q - 1) / r`
collapses every plaintext `m` to `some 0`. -/
theorem decryptRaw_eq_some_zero_of_isRthResidue {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hr0 : 0 < r) (hrp : r ∣ p - 1)
    {y : (ZMod (p * q))ˣ} (hy : IsRthResidue (p * q) r y) (m : ℕ) (u : (ZMod (p * q))ˣ) :
    decryptRaw y r ((p - 1) * (q - 1) / r) (encrypt y r m u) = some 0 := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hcard : Fintype.card (ZMod (p * q))ˣ = (p - 1) * (q - 1) := by
    rw [ZMod.card_units_eq_totient, Nat.totient_mul hcop, Nat.totient_prime hp,
      Nat.totient_prime hq]
  have hdvd : r ∣ (p - 1) * (q - 1) := dvd_mul_of_dvd_left hrp (q - 1)
  have hmul : r * ((p - 1) * (q - 1) / r) = (p - 1) * (q - 1) := Nat.mul_div_cancel' hdvd
  rcases hy with ⟨w, rfl⟩
  have hw : (w ^ r) ^ ((p - 1) * (q - 1) / r) = 1 := by
    rw [← pow_mul, hmul, ← hcard, pow_card_eq_one]
  have hu : (u ^ r) ^ ((p - 1) * (q - 1) / r) = 1 := by
    rw [← pow_mul, hmul, ← hcard, pow_card_eq_one]
  have hc : (encrypt (w ^ r) r m u) ^ ((p - 1) * (q - 1) / r) = 1 := by
    rw [encrypt, mul_pow, ← pow_mul, mul_comm m, pow_mul, hw, one_pow, hu, mul_one]
  rw [decryptRaw, hw, hc, decryptWithBase]
  cases r with
  | zero => exact absurd hr0 (Nat.lt_irrefl 0)
  | succ k =>
    simp only [List.finRange_succ, List.find?_cons, Fin.val_zero, pow_zero, decide_true,
      Option.map_some]

/-- Valid Benaloh public-key encryption parameters `(p, q, r, y)`: distinct odd primes `p ≠ q`,
block size `r ≥ 2` with `r ∣ p - 1`, `Nat.Coprime r ((p - 1) / r)`, `Nat.Coprime r (q - 1)`, and
public base `y ∈ (ZMod (p * q))ˣ` satisfying `y ^ ((p - 1) * (q - 1) / f) ≠ 1` for every prime
factor `f ∣ r`. For prime `r`, use `BenalohParams.ofPrime` with the single check
`y ^ ((p - 1) * (q - 1) / r) ≠ 1`. -/
structure BenalohParams where
  /-- First odd prime factor `p`. -/
  p : ℕ
  /-- Second odd prime factor `q`. -/
  q : ℕ
  /-- Plaintext block size `r ≥ 2`. -/
  r : ℕ
  /-- `p` is prime. -/
  prime_p : p.Prime
  /-- `q` is prime. -/
  prime_q : q.Prime
  /-- `p` and `q` are distinct. -/
  p_ne_q : p ≠ q
  /-- `p` is odd (`2 < p`). -/
  two_lt_p : 2 < p
  /-- `q` is odd (`2 < q`). -/
  two_lt_q : 2 < q
  /-- `r ≥ 2`. -/
  two_le_r : 2 ≤ r
  /-- `r` divides `p - 1`. -/
  r_dvd_p_sub_one : r ∣ p - 1
  /-- `r` is coprime to `(p - 1) / r`. -/
  coprime_r_p_div : r.Coprime ((p - 1) / r)
  /-- `r` is coprime to `q - 1`. -/
  coprime_r_q_sub_one : r.Coprime (q - 1)
  /-- Public base `y : (ZMod (p * q))ˣ`. -/
  y : (ZMod (p * q))ˣ
  /-- Prime-factor non-degeneracy: `y ^ ((p - 1) * (q - 1) / f) ≠ 1` for every prime `f ∣ r`. -/
  y_pow_ne_one : ∀ f : ℕ, f.Prime → f ∣ r → y ^ ((p - 1) * (q - 1) / f) ≠ 1

namespace BenalohParams

/-- Convenience constructor when the block size `r` is prime: the single condition
`y ^ ((p - 1) * (q - 1) / r) ≠ 1` implies `y_pow_ne_one` for every prime factor `f ∣ r`. -/
@[expose] def ofPrime (p q r : ℕ) (prime_p : p.Prime) (prime_q : q.Prime) (p_ne_q : p ≠ q)
    (two_lt_p : 2 < p) (two_lt_q : 2 < q) (prime_r : r.Prime) (r_dvd_p_sub_one : r ∣ p - 1)
    (coprime_r_p_div : r.Coprime ((p - 1) / r)) (coprime_r_q_sub_one : r.Coprime (q - 1))
    (y : (ZMod (p * q))ˣ) (hy : y ^ ((p - 1) * (q - 1) / r) ≠ 1) : BenalohParams where
  p := p
  q := q
  r := r
  prime_p := prime_p
  prime_q := prime_q
  p_ne_q := p_ne_q
  two_lt_p := two_lt_p
  two_lt_q := two_lt_q
  two_le_r := prime_r.two_le
  r_dvd_p_sub_one := r_dvd_p_sub_one
  coprime_r_p_div := coprime_r_p_div
  coprime_r_q_sub_one := coprime_r_q_sub_one
  y := y
  y_pow_ne_one f hf hfr := by
    have hfeq : f = r := (prime_r.eq_one_or_self_of_dvd f hfr).resolve_left hf.ne_one
    rw [hfeq]
    exact hy

/-- The composite modulus `n = p * q`. -/
abbrev modulus (P : BenalohParams) : ℕ := P.p * P.q

/-- Euler's totient `φ(n) = (p - 1) * (q - 1)`. -/
abbrev totient (P : BenalohParams) : ℕ := (P.p - 1) * (P.q - 1)

/-- The decryption exponent `φ(n) / r`. -/
abbrev decExp (P : BenalohParams) : ℕ := P.totient / P.r

/-- The decryption discrete-log base `x = y ^ (φ(n) / r)`. -/
@[expose] def decBase (P : BenalohParams) : (ZMod P.modulus)ˣ :=
  P.y ^ P.decExp

/-- Computable Benaloh decryption for parameters `P`. -/
@[expose] def decrypt (P : BenalohParams) (c : (ZMod P.modulus)ˣ) : Option ℕ :=
  decryptRaw P.y P.r P.decExp c

/-- The ciphertext coset predicate `y ^ m * R_r`: `z` lies in the `m`-th coset iff
`y⁻¹ ^ m * z` is an `r`-th residue. -/
@[expose] def coset (P : BenalohParams) (m : ℕ) (z : (ZMod P.modulus)ˣ) : Prop :=
  IsRthResidue P.modulus P.r (P.y⁻¹ ^ m * z)

instance (P : BenalohParams) : NeZero P.modulus :=
  ⟨Nat.mul_ne_zero P.prime_p.ne_zero P.prime_q.ne_zero⟩

/-- The finite set of units in the `m`-th ciphertext coset `y ^ m * R_r`. -/
@[expose] noncomputable def cosetFinset (P : BenalohParams) (m : ℕ) : Finset (ZMod P.modulus)ˣ :=
  open scoped Classical in
  Finset.univ.filter fun z => P.coset m z

/-- `P.p` and `P.q` are coprime. -/
theorem coprime_pq (P : BenalohParams) : P.p.Coprime P.q :=
  (Nat.coprime_primes P.prime_p P.prime_q).mpr P.p_ne_q

/-- `0 < P.r`. -/
theorem r_pos (P : BenalohParams) : 0 < P.r :=
  lt_of_lt_of_le (by decide) P.two_le_r

/-- `P.totient` equals `Nat.totient P.modulus`. -/
theorem totient_eq (P : BenalohParams) : P.totient = P.modulus.totient := by
  rw [totient, modulus, Nat.totient_mul P.coprime_pq, Nat.totient_prime P.prime_p,
    Nat.totient_prime P.prime_q]

/-- `Fintype.card (ZMod P.modulus)ˣ = P.totient`. -/
theorem card_units (P : BenalohParams) : Fintype.card (ZMod P.modulus)ˣ = P.totient := by
  rw [ZMod.card_units_eq_totient, ← P.totient_eq]

/-- `0 < P.totient`. -/
theorem totient_pos (P : BenalohParams) : 0 < P.totient := by
  rw [← P.card_units]
  exact Fintype.card_pos

/-- `P.r` divides `P.totient`. -/
theorem r_dvd_totient (P : BenalohParams) : P.r ∣ P.totient :=
  dvd_mul_of_dvd_left P.r_dvd_p_sub_one (P.q - 1)

/-- `P.r * P.decExp = P.totient`. -/
theorem r_mul_decExp (P : BenalohParams) : P.r * P.decExp = P.totient :=
  Nat.mul_div_cancel' P.r_dvd_totient

/-- `P.decExp = ((P.p - 1) / P.r) * (P.q - 1)`. -/
theorem decExp_eq (P : BenalohParams) : P.decExp = (P.p - 1) / P.r * (P.q - 1) :=
  (Nat.div_mul_right_comm P.r_dvd_p_sub_one (P.q - 1)).symm

/-- `0 < P.decExp`. -/
theorem decExp_pos (P : BenalohParams) : 0 < P.decExp :=
  Nat.div_pos (Nat.le_of_dvd P.totient_pos P.r_dvd_totient) P.r_pos

/-- `P.r` is coprime to `P.decExp`. -/
theorem coprime_r_decExp (P : BenalohParams) : P.r.Coprime P.decExp := by
  rw [P.decExp_eq]
  exact P.coprime_r_p_div.mul_right P.coprime_r_q_sub_one

/-- Every valid `BenalohParams` has odd block size `P.r` (since `2 ∣ P.q - 1` and
`Nat.Coprime P.r (P.q - 1)`). In particular, `r = 2` cannot satisfy `BenalohParams`. -/
theorem odd_r (P : BenalohParams) : Odd P.r := by
  rw [Nat.odd_iff]
  by_contra hne
  have h2r : 2 ∣ P.r := Nat.dvd_of_mod_eq_zero (by omega)
  have h2q : 2 ∣ P.q - 1 :=
    Even.two_dvd (Nat.Prime.even_sub_one P.prime_q (Nat.ne_of_gt P.two_lt_q))
  have h2dvd1 : 2 ∣ 1 := by
    rw [← P.coprime_r_q_sub_one.gcd_eq_one]
    exact Nat.dvd_gcd h2r h2q
  exact absurd h2dvd1 (by decide)

/-- Every unit in `(ZMod P.modulus)ˣ` satisfies `z ^ P.totient = 1`. -/
theorem pow_totient_eq_one (P : BenalohParams) (z : (ZMod P.modulus)ˣ) : z ^ P.totient = 1 := by
  rw [← P.card_units]
  exact pow_card_eq_one

/-- `P.decBase ^ P.r = 1`. -/
theorem decBase_pow_r (P : BenalohParams) : P.decBase ^ P.r = 1 := by
  rw [decBase, ← pow_mul, mul_comm, P.r_mul_decExp]
  exact P.pow_totient_eq_one P.y

/-- `P.decBase` has exact multiplicative order `P.r` in `(ZMod P.modulus)ˣ`. -/
theorem orderOf_decBase (P : BenalohParams) : orderOf P.decBase = P.r := by
  have hdvd : orderOf P.decBase ∣ P.r := orderOf_dvd_of_pow_eq_one P.decBase_pow_r
  by_contra hne
  have hordPos : 0 < orderOf P.decBase := Nat.pos_of_dvd_of_pos hdvd P.r_pos
  have hquotGt : 1 < P.r / orderOf P.decBase := by
    have hmul : orderOf P.decBase * (P.r / orderOf P.decBase) = P.r := Nat.mul_div_cancel' hdvd
    have hle : orderOf P.decBase ≤ P.r := Nat.le_of_dvd P.r_pos hdvd
    have hlt : orderOf P.decBase < P.r := lt_of_le_of_ne hle hne
    by_contra hle1
    have hqle : P.r / orderOf P.decBase ≤ 1 := Nat.not_lt.mp hle1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hqle with h0 | h1
    · rw [h0, mul_zero] at hmul; omega
    · rw [h1, mul_one] at hmul; exact hne hmul
  let f : ℕ := (P.r / orderOf P.decBase).minFac
  have hfPrime : f.Prime := Nat.minFac_prime (Nat.ne_of_gt hquotGt)
  have hfQuot : f ∣ P.r / orderOf P.decBase := Nat.minFac_dvd _
  have hfr : f ∣ P.r := hfQuot.trans (Nat.div_dvd_of_dvd hdvd)
  have hordDiv : orderOf P.decBase ∣ P.r / f := by
    rcases hfQuot with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmul : orderOf P.decBase * (f * k) = P.r := by
      rw [← hk]
      exact Nat.mul_div_cancel' hdvd
    have hmul' : f * (orderOf P.decBase * k) = P.r := by
      rw [← hmul]; ring
    exact Nat.div_eq_of_eq_mul_right hfPrime.pos hmul'.symm
  have hexp : P.totient / f = P.decExp * (P.r / f) := by
    have h1 : f * (P.decExp * (P.r / f)) = P.totient := by
      calc f * (P.decExp * (P.r / f))
          = (f * (P.r / f)) * P.decExp := by ring
        _ = P.r * P.decExp := by rw [Nat.mul_div_cancel' hfr]
        _ = P.totient := P.r_mul_decExp
    exact Nat.div_eq_of_eq_mul_right hfPrime.pos h1.symm
  have hpow1 : P.y ^ (P.totient / f) = 1 := by
    rw [hexp, pow_mul]
    change P.decBase ^ (P.r / f) = 1
    exact orderOf_dvd_iff_pow_eq_one.mp hordDiv
  exact P.y_pow_ne_one f hfPrime hfr hpow1

/-- Distinct exponents `< P.r` yield distinct powers of `P.decBase`. -/
theorem decBase_pow_inj (P : BenalohParams) {a b : ℕ} (ha : a < P.r) (hb : b < P.r)
    (h : P.decBase ^ a = P.decBase ^ b) : a = b := by
  have hmod : a ≡ b [MOD orderOf P.decBase] := pow_eq_pow_iff_modEq.mp h
  rw [P.orderOf_decBase] at hmod
  change a % P.r = b % P.r at hmod
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod

/-- **Euler criterion for higher residuosity**: a unit `z : (ZMod P.modulus)ˣ` is an `r`-th residue
iff `z ^ P.decExp = 1`. -/
theorem isRthResidue_iff_pow_decExp_eq_one (P : BenalohParams) (z : (ZMod P.modulus)ˣ) :
    IsRthResidue P.modulus P.r z ↔ z ^ P.decExp = 1 := by
  have : Fact P.p.Prime := ⟨P.prime_p⟩
  have : Fact P.q.Prime := ⟨P.prime_q⟩
  constructor
  · rintro ⟨u, rfl⟩
    rw [← pow_mul, P.r_mul_decExp]
    exact P.pow_totient_eq_one u
  · intro hz
    rw [isRthResidue_iff_unitsChineseRemainder P.coprime_pq]
    have hpcard : Fintype.card (ZMod P.p)ˣ = P.p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime P.prime_p]
    have hqcard : Fintype.card (ZMod P.q)ˣ = P.q - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime P.prime_q]
    refine ⟨?_, ?_⟩
    · rw [exists_pow_eq_iff_of_isCyclic (hpcard.symm ▸ P.r_dvd_p_sub_one), hpcard]
      set a := (ZMod.unitsChineseRemainder P.coprime_pq z).fst
      have ha1 : a ^ ((P.p - 1) / P.r * (P.q - 1)) = 1 := by
        have h := congrArg (fun t => (ZMod.unitsChineseRemainder P.coprime_pq t).fst) hz
        rw [map_pow, map_one, Prod.fst_one, P.decExp_eq] at h
        exact ((MonoidHom.fst (ZMod P.p)ˣ (ZMod P.q)ˣ).map_pow _ _).symm.trans h
      have ha2 : a ^ ((P.p - 1) / P.r * P.r) = 1 := by
        rw [Nat.div_mul_cancel P.r_dvd_p_sub_one, ← hpcard]
        exact pow_card_eq_one
      have hdvd1 : orderOf a ∣ (P.p - 1) / P.r * (P.q - 1) := orderOf_dvd_of_pow_eq_one ha1
      have hdvd2 : orderOf a ∣ (P.p - 1) / P.r * P.r := orderOf_dvd_of_pow_eq_one ha2
      have hgcd : orderOf a ∣ (P.p - 1) / P.r := by
        have h := Nat.dvd_gcd hdvd2 hdvd1
        rwa [Nat.gcd_mul_left, P.coprime_r_q_sub_one.gcd_eq_one, mul_one] at h
      exact orderOf_dvd_iff_pow_eq_one.mp hgcd
    · exact exists_pow_eq_of_coprime_card (hqcard.symm ▸ P.coprime_r_q_sub_one) _

/-- The public base `P.y` is never an `r`-th residue. -/
theorem not_isRthResidue_y (P : BenalohParams) : ¬ IsRthResidue P.modulus P.r P.y := by
  intro hy
  have h1 : P.decBase = 1 := (P.isRthResidue_iff_pow_decExp_eq_one P.y).mp hy
  have hord := P.orderOf_decBase
  rw [h1, orderOf_one] at hord
  have := P.two_le_r
  omega

/-- Because `Nat.Coprime P.r ((P.p - 1) / P.r)` and `Nat.Coprime P.r (P.q - 1)`, a power
`P.decBase ^ k` is an `r`-th residue iff `P.r ∣ k`. -/
theorem decBase_pow_isRthResidue_iff (P : BenalohParams) (k : ℕ) :
    IsRthResidue P.modulus P.r (P.decBase ^ k) ↔ P.r ∣ k := by
  rw [P.isRthResidue_iff_pow_decExp_eq_one, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one,
    P.orderOf_decBase]
  exact ⟨fun h => P.coprime_r_decExp.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h _⟩

/-- The decryption base `P.decBase` is not an `r`-th residue (contrast with
`isRthResidue_pow_totient_div_of_dvd_quot` when `r ∣ (p - 1) / r`). -/
theorem not_isRthResidue_decBase (P : BenalohParams) :
    ¬ IsRthResidue P.modulus P.r P.decBase := by
  have h := P.decBase_pow_isRthResidue_iff 1
  rw [pow_one] at h
  rw [h]
  exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one (lt_of_lt_of_le (by decide) P.two_le_r)

/-- Direct-product disjointness: `Subgroup.zpowers P.decBase` intersects
`rthResidueSubgroup P.modulus P.r` trivially. -/
theorem disjoint_zpowers_decBase_rthResidue (P : BenalohParams) :
    Disjoint (Subgroup.zpowers P.decBase) (rthResidueSubgroup P.modulus P.r) := by
  rw [Subgroup.disjoint_def]
  rintro x ⟨k, rfl⟩ hxR
  have hpow : (P.decBase ^ k) ^ P.decExp = 1 :=
    (P.isRthResidue_iff_pow_decExp_eq_one _).mp hxR
  rw [← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, P.orderOf_decBase] at hpow
  have hcop : IsCoprime (P.r : ℤ) (P.decExp : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr P.coprime_r_decExp
  have hrk : (P.r : ℤ) ∣ k := hcop.dvd_of_dvd_mul_right hpow
  rw [← P.orderOf_decBase] at hrk
  exact orderOf_dvd_iff_zpow_eq_one.mp hrk

/-- Every unit `z : (ZMod P.modulus)ˣ` satisfies `z ^ P.decExp = P.decBase ^ m` for a unique
`m : Fin P.r`. -/
theorem existsUnique_decBase_pow (P : BenalohParams) (z : (ZMod P.modulus)ˣ) :
    ∃! m : Fin P.r, z ^ P.decExp = P.decBase ^ m.val := by
  have : Fact P.p.Prime := ⟨P.prime_p⟩
  have : Fact P.q.Prime := ⟨P.prime_q⟩
  have hfst : ∀ (w : (ZMod P.modulus)ˣ) (k : ℕ),
      (ZMod.unitsChineseRemainder P.coprime_pq (w ^ k)).fst =
        (ZMod.unitsChineseRemainder P.coprime_pq w).fst ^ k := fun w k => by
    rw [map_pow]
    exact (MonoidHom.fst (ZMod P.p)ˣ (ZMod P.q)ˣ).map_pow _ k
  have hsnd : ∀ (w : (ZMod P.modulus)ˣ) (k : ℕ),
      (ZMod.unitsChineseRemainder P.coprime_pq (w ^ k)).snd =
        (ZMod.unitsChineseRemainder P.coprime_pq w).snd ^ k := fun w k => by
    rw [map_pow]
    exact (MonoidHom.snd (ZMod P.p)ˣ (ZMod P.q)ˣ).map_pow _ k
  have hqcard : Fintype.card (ZMod P.q)ˣ = P.q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime P.prime_q]
  have hsnd_one : ∀ w : (ZMod P.modulus)ˣ,
      (ZMod.unitsChineseRemainder P.coprime_pq (w ^ P.decExp)).snd = 1 := fun w => by
    rw [hsnd, P.decExp_eq, mul_comm ((P.p - 1) / P.r) (P.q - 1), pow_mul, ← hqcard,
      pow_card_eq_one, one_pow]
  set x₁ : (ZMod P.p)ˣ := (ZMod.unitsChineseRemainder P.coprime_pq P.decBase).fst
  have hx₁_inj : Function.Injective (fun m : Fin P.r => x₁ ^ m.val) := by
    intro a b hab
    apply Fin.ext
    apply P.decBase_pow_inj a.isLt b.isLt
    apply (ZMod.unitsChineseRemainder P.coprime_pq).injective
    refine Prod.ext ?_ ?_
    · rw [hfst, hfst]
      exact hab
    · rw [hsnd, hsnd, show (ZMod.unitsChineseRemainder P.coprime_pq P.decBase).snd = 1 from
        hsnd_one P.y, one_pow, one_pow]
  let img : Finset (ZMod P.p)ˣ := Finset.univ.image fun m : Fin P.r => x₁ ^ m.val
  let tors : Finset (ZMod P.p)ˣ := Finset.univ.filter fun t : (ZMod P.p)ˣ => t ^ P.r = 1
  have hsub : img ⊆ tors := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨m, _, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← pow_mul, mul_comm, pow_mul]
    have h1 : x₁ ^ P.r = 1 := by
      rw [← hfst P.decBase P.r, P.decBase_pow_r, map_one, Prod.fst_one]
    rw [h1, one_pow]
  have himgCard : img.card = P.r := by
    rw [Finset.card_image_of_injective _ hx₁_inj, Finset.card_fin]
  have htorsCard : tors.card ≤ P.r :=
    IsCyclic.card_pow_eq_one_le P.r_pos
  have heqSet : img = tors :=
    Finset.eq_of_subset_of_card_le hsub (by rw [himgCard]; exact htorsCard)
  have hzMem : (ZMod.unitsChineseRemainder P.coprime_pq (z ^ P.decExp)).fst ∈ tors := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hfst (z ^ P.decExp) P.r, ← pow_mul, mul_comm P.decExp P.r, P.r_mul_decExp,
      P.pow_totient_eq_one, map_one, Prod.fst_one]
  rw [← heqSet] at hzMem
  rcases Finset.mem_image.mp hzMem with ⟨m, _, hm⟩
  have hzEq : z ^ P.decExp = P.decBase ^ m.val := by
    apply (ZMod.unitsChineseRemainder P.coprime_pq).injective
    refine Prod.ext ?_ ?_
    · rw [hfst P.decBase m.val]
      exact hm.symm
    · rw [hsnd_one z, hsnd P.decBase m.val,
        show (ZMod.unitsChineseRemainder P.coprime_pq P.decBase).snd = 1 from hsnd_one P.y,
        one_pow]
  exact ⟨m, hzEq, fun m' hm' => Fin.ext (P.decBase_pow_inj m'.isLt m.isLt (hm'.symm.trans hzEq))⟩

/-- Exact characterization of `P.decrypt c = some m`. -/
theorem decrypt_eq_some_iff (P : BenalohParams) (c : (ZMod P.modulus)ˣ) (m : ℕ) :
    P.decrypt c = some m ↔ m < P.r ∧ c ^ P.decExp = P.decBase ^ m := by
  rw [decrypt, decryptRaw, decryptWithBase]
  change ((List.finRange P.r).find?
      fun k => decide (P.decBase ^ k.val = c ^ P.decExp)).map Fin.val = some m ↔
    m < P.r ∧ c ^ P.decExp = P.decBase ^ m
  constructor
  · intro h
    rcases Option.map_eq_some_iff.mp h with ⟨k, hfind, rfl⟩
    have hpred := List.find?_some hfind
    rw [decide_eq_true_eq] at hpred
    exact ⟨k.isLt, hpred.symm⟩
  · rintro ⟨hm, heq⟩
    have hfind : ((List.finRange P.r).find?
        fun k => decide (P.decBase ^ k.val = c ^ P.decExp)) = some ⟨m, hm⟩ := by
      rw [List.find?_eq_some_iff_append]
      refine ⟨by rw [decide_eq_true_eq]; exact heq.symm,
        (List.finRange P.r).take m, (List.finRange P.r).drop (m + 1), ?_, ?_⟩
      · have hlen : m < (List.finRange P.r).length := by rw [List.length_finRange]; exact hm
        have hget : (List.finRange P.r)[m] = ⟨m, hm⟩ :=
          Fin.ext (by simp only [List.getElem_finRange, Fin.val_cast])
        rw [← hget, List.cons_getElem_drop_succ, List.take_append_drop]
      · intro k hk
        rw [Bool.not_eq_true', decide_eq_false_iff_not]
        intro hkeq
        have hmem := List.mem_iff_getElem.mp hk
        rcases hmem with ⟨j, hj, rfl⟩
        have hjm : j < m := by
          rw [List.length_take, List.length_finRange] at hj
          exact lt_of_lt_of_le hj (Nat.min_le_left _ _)
        rw [List.getElem_take] at hkeq
        simp only [List.getElem_finRange] at hkeq
        exact Nat.ne_of_lt hjm (P.decBase_pow_inj (lt_trans hjm hm) hm (hkeq.trans heq))
    rw [hfind, Option.map_some]

/-- `c` lies in `P.coset m` iff `c ^ P.decExp = P.decBase ^ m`. -/
theorem coset_iff_pow_decExp (P : BenalohParams) (m : ℕ) (c : (ZMod P.modulus)ˣ) :
    P.coset m c ↔ c ^ P.decExp = P.decBase ^ m := by
  rw [coset, P.isRthResidue_iff_pow_decExp_eq_one, mul_pow, inv_pow, inv_pow,
    inv_mul_eq_one, decBase, ← pow_mul, ← pow_mul, mul_comm]
  exact eq_comm

/-- `P.coset m` depends only on `m % P.r`. -/
theorem coset_mod (P : BenalohParams) (m : ℕ) (c : (ZMod P.modulus)ˣ) :
    P.coset m c ↔ P.coset (m % P.r) c := by
  rw [P.coset_iff_pow_decExp, P.coset_iff_pow_decExp, ← pow_mod_orderOf P.decBase m,
    P.orderOf_decBase]

/-- `P.decrypt c = some m` iff `m < P.r` and `c` lies in `P.coset m`. -/
theorem decrypt_eq_some_iff_coset (P : BenalohParams) (c : (ZMod P.modulus)ˣ) (m : ℕ) :
    P.decrypt c = some m ↔ m < P.r ∧ P.coset m c := by
  rw [P.decrypt_eq_some_iff, P.coset_iff_pow_decExp]

/-- Every unit `c : (ZMod P.modulus)ˣ` decrypts to some `m < P.r`. -/
theorem exists_decrypt_eq_some (P : BenalohParams) (c : (ZMod P.modulus)ˣ) :
    ∃ m < P.r, P.decrypt c = some m := by
  obtain ⟨m, hm, _⟩ := P.existsUnique_decBase_pow c
  exact ⟨m.val, m.isLt, (P.decrypt_eq_some_iff c m.val).mpr ⟨m.isLt, hm⟩⟩

/-- Membership in `P.cosetFinset m` coincides with `P.coset m`. -/
theorem mem_cosetFinset_iff (P : BenalohParams) (m : ℕ) (z : (ZMod P.modulus)ˣ) :
    z ∈ P.cosetFinset m ↔ P.coset m z := by
  classical
  simp only [cosetFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `P.cosetFinset m` is the left-translate of `rthResidueFinset P.modulus P.r` by `P.y ^ m`. -/
theorem cosetFinset_eq_image (P : BenalohParams) (m : ℕ) :
    P.cosetFinset m = (rthResidueFinset P.modulus P.r).image (fun w => P.y ^ m * w) := by
  classical
  ext z
  rw [P.mem_cosetFinset_iff, Finset.mem_image]
  constructor
  · intro hz
    refine ⟨P.y⁻¹ ^ m * z, (mem_rthResidueFinset_iff _ _ _).mpr hz, ?_⟩
    rw [← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
  · rintro ⟨w, hw, rfl⟩
    rw [coset, ← mul_assoc, inv_pow, inv_mul_cancel, one_mul]
    exact (mem_rthResidueFinset_iff _ _ _).mp hw

/-- `P.cosetFinset m` is nonempty (it contains `P.y ^ m`). -/
theorem cosetFinset_nonempty (P : BenalohParams) (m : ℕ) : (P.cosetFinset m).Nonempty := by
  rw [P.cosetFinset_eq_image]
  exact (rthResidueFinset_nonempty P.modulus P.r).image _

/-- Every coset `P.cosetFinset m` has the same cardinality as `rthResidueFinset P.modulus P.r`. -/
theorem card_cosetFinset_eq_card_rthResidueFinset (P : BenalohParams) (m : ℕ) :
    (P.cosetFinset m).card = (rthResidueFinset P.modulus P.r).card := by
  rw [P.cosetFinset_eq_image]
  exact Finset.card_image_of_injective _ (mul_right_injective (P.y ^ m))

/-- The subgroup of `r`-th residues in `(ZMod P.modulus)ˣ` has cardinality `P.decExp = φ(n) / r`
(index `P.r`). -/
theorem card_rthResidueFinset (P : BenalohParams) :
    (rthResidueFinset P.modulus P.r).card = P.decExp := by
  classical
  have hpart : (Finset.univ : Finset (ZMod P.modulus)ˣ) =
      Finset.univ.biUnion (fun m : Fin P.r => P.cosetFinset m.val) := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff, P.mem_cosetFinset_iff,
      P.coset_iff_pow_decExp]
    obtain ⟨m, hm, _⟩ := P.existsUnique_decBase_pow z
    exact ⟨m, hm⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin P.r))
      (fun m : Fin P.r => P.cosetFinset m.val) := by
    intro a _ b _ hab
    change Disjoint (P.cosetFinset a.val) (P.cosetFinset b.val)
    rw [Finset.disjoint_left]
    intro z hza hzb
    rw [P.mem_cosetFinset_iff, P.coset_iff_pow_decExp] at hza hzb
    exact hab (Fin.ext (P.decBase_pow_inj a.isLt b.isLt (hza.symm.trans hzb)))
  have hcard : P.totient = P.r * (rthResidueFinset P.modulus P.r).card := by
    rw [← P.card_units, ← Finset.card_univ, hpart, Finset.card_biUnion hdisj]
    simp only [P.card_cosetFinset_eq_card_rthResidueFinset, Finset.sum_const, Finset.card_fin,
      smul_eq_mul]
  rw [← P.r_mul_decExp] at hcard
  exact (Nat.eq_of_mul_eq_mul_left P.r_pos hcard).symm

/-- Every ciphertext coset `P.cosetFinset m` has cardinality `P.decExp = φ(n) / r`. -/
theorem card_cosetFinset (P : BenalohParams) (m : ℕ) : (P.cosetFinset m).card = P.decExp := by
  rw [P.card_cosetFinset_eq_card_rthResidueFinset, P.card_rthResidueFinset]

/-! ### Correctness and additive homomorphism modulo `r` -/

/-- Decryption of any encryption `encrypt P.y P.r m u` recovers `some (m % P.r)`. -/
theorem decrypt_encrypt_mod (P : BenalohParams) (m : ℕ) (u : (ZMod P.modulus)ˣ) :
    P.decrypt (encrypt P.y P.r m u) = some (m % P.r) := by
  rw [P.decrypt_eq_some_iff]
  refine ⟨Nat.mod_lt m P.r_pos, ?_⟩
  have hu : (u ^ P.r) ^ P.decExp = 1 := by
    rw [← pow_mul, P.r_mul_decExp, P.pow_totient_eq_one]
  rw [encrypt, mul_pow, hu, mul_one, ← pow_mul, mul_comm m, pow_mul]
  change P.decBase ^ m = P.decBase ^ (m % P.r)
  rw [← pow_mod_orderOf P.decBase m, P.orderOf_decBase]

/-- **Exact decryption correctness**: for every `m < P.r` and every blinding unit `u`,
`P.decrypt (encrypt P.y P.r m u) = some m`. -/
theorem decrypt_encrypt (P : BenalohParams) {m : ℕ} (hm : m < P.r) (u : (ZMod P.modulus)ˣ) :
    P.decrypt (encrypt P.y P.r m u) = some m := by
  rw [P.decrypt_encrypt_mod, Nat.mod_eq_of_lt hm]

/-- **Additive homomorphism modulo `r`**: multiplying any two ciphertexts decrypting to `m₁` and
`m₂` produces a ciphertext decrypting to `(m₁ + m₂) % P.r`. -/
theorem decrypt_mul (P : BenalohParams) {c₁ c₂ : (ZMod P.modulus)ˣ} {m₁ m₂ : ℕ}
    (h₁ : P.decrypt c₁ = some m₁) (h₂ : P.decrypt c₂ = some m₂) :
    P.decrypt (c₁ * c₂) = some ((m₁ + m₂) % P.r) := by
  rcases (P.decrypt_eq_some_iff c₁ m₁).mp h₁ with ⟨_, heq₁⟩
  rcases (P.decrypt_eq_some_iff c₂ m₂).mp h₂ with ⟨_, heq₂⟩
  rw [P.decrypt_eq_some_iff]
  refine ⟨Nat.mod_lt _ P.r_pos, ?_⟩
  rw [mul_pow, heq₁, heq₂, ← pow_add, ← pow_mod_orderOf P.decBase (m₁ + m₂), P.orderOf_decBase]

/-- **Scalar multiplication homomorphism modulo `r`**: raising a ciphertext of `m` to the power `k`
produces a ciphertext decrypting to `(k * m) % P.r`. -/
theorem decrypt_pow (P : BenalohParams) {c : (ZMod P.modulus)ˣ} {m : ℕ}
    (hc : P.decrypt c = some m) (k : ℕ) :
    P.decrypt (c ^ k) = some ((k * m) % P.r) := by
  rcases (P.decrypt_eq_some_iff c m).mp hc with ⟨_, heq⟩
  rw [P.decrypt_eq_some_iff]
  refine ⟨Nat.mod_lt _ P.r_pos, ?_⟩
  rw [← pow_mul, mul_comm k, pow_mul, heq, ← pow_mul, mul_comm m,
    ← pow_mod_orderOf P.decBase (k * m), P.orderOf_decBase]

/-- Multiplying any ciphertext `c` by an `r`-th residue `v ^ P.r` leaves its decryption
unchanged. -/
theorem decrypt_rerandomize (P : BenalohParams) (c v : (ZMod P.modulus)ˣ) :
    P.decrypt (c * v ^ P.r) = P.decrypt c := by
  obtain ⟨m, hm, hdec⟩ := P.exists_decrypt_eq_some c
  rw [hdec]
  have hv : P.decrypt (v ^ P.r) = some 0 := by
    have h := P.decrypt_encrypt P.r_pos v
    rwa [encrypt, pow_zero, one_mul] at h
  have hmul := P.decrypt_mul hdec hv
  rwa [add_zero, Nat.mod_eq_of_lt hm] at hmul

end BenalohParams

/-! ### Exact `PMF` coset uniformity, re-randomization, and `r`-th residuosity bridge -/

/-- The distribution of `u ^ r` for a uniformly random unit `u : (ZMod n)ˣ`. -/
@[expose] noncomputable def rthResidueDist (n r : ℕ) [NeZero n] : PMF (ZMod n)ˣ :=
  (PMF.uniformOfFintype (ZMod n)ˣ).map fun u => u ^ r

/-- For every positive modulus `n` and exponent `r`, `rthResidueDist n r` is exactly the uniform
distribution on `rthResidueFinset n r`. -/
theorem rthResidueDist_eq_uniformOfFinset (n r : ℕ) [NeZero n] :
    rthResidueDist n r =
      PMF.uniformOfFinset (rthResidueFinset n r) (rthResidueFinset_nonempty n r) := by
  classical
  let toSub : (ZMod n)ˣ →* rthResidueSubgroup n r := (rthPowHom n r).rangeRestrict
  have hsurj : Function.Surjective toSub := (rthPowHom n r).rangeRestrict_surjective
  have hmap : (PMF.uniformOfFintype (ZMod n)ˣ).map (fun u => u ^ r) =
      ((PMF.uniformOfFintype (ZMod n)ˣ).map toSub).map Subtype.val := by
    rw [PMF.map_comp]
    rfl
  rw [rthResidueDist, hmap, PMF.uniformOfFintype_map_monoidHom toSub hsurj]
  let e : rthResidueSubgroup n r ≃ rthResidueFinset n r :=
    { toFun := fun x => ⟨x.val, (mem_rthResidueFinset_iff n r x.val).mpr x.property⟩
      invFun := fun x => ⟨x.val, (mem_rthResidueFinset_iff n r x.val).mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Nonempty (rthResidueFinset n r) :=
    Finset.nonempty_coe_sort.mpr (rthResidueFinset_nonempty n r)
  have hval : (Subtype.val : rthResidueSubgroup n r → (ZMod n)ˣ) = Subtype.val ∘ e := rfl
  rw [hval, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv e]
  exact PMF.uniformOfFintype_finset_map_val (rthResidueFinset n r)

namespace BenalohParams

/-- Randomized Benaloh encryption distribution for plaintext `m : ℕ`: draw a uniform unit
`u : (ZMod P.modulus)ˣ` and output `encrypt P.y P.r m u`. -/
@[expose] noncomputable def encryptDist (P : BenalohParams) (m : ℕ) : PMF (ZMod P.modulus)ˣ :=
  (PMF.uniformOfFintype (ZMod P.modulus)ˣ).map fun u => encrypt P.y P.r m u

/-- `P.encryptDist m` is the pushforward of `rthResidueDist P.modulus P.r` by left-multiplication
with `P.y ^ m`. -/
theorem encryptDist_eq_map_rthResidueDist (P : BenalohParams) (m : ℕ) :
    P.encryptDist m = (rthResidueDist P.modulus P.r).map fun w => P.y ^ m * w := by
  rw [encryptDist, rthResidueDist, PMF.map_comp]
  rfl

/-- **Exact coset uniformity**: `P.encryptDist m` is the uniform distribution on
`P.cosetFinset m`. -/
theorem encryptDist_eq_uniformOfFinset (P : BenalohParams) (m : ℕ) :
    P.encryptDist m = PMF.uniformOfFinset (P.cosetFinset m) (P.cosetFinset_nonempty m) := by
  classical
  rw [P.encryptDist_eq_map_rthResidueDist, rthResidueDist_eq_uniformOfFinset]
  ext z
  rw [PMF.map_apply, PMF.uniformOfFinset_apply, P.card_cosetFinset,
    tsum_eq_single (P.y⁻¹ ^ m * z)]
  · have heq : z = P.y ^ m * (P.y⁻¹ ^ m * z) := by
      rw [← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
    split_ifs with hzMem
    · have h1 : P.y⁻¹ ^ m * z ∈ rthResidueFinset P.modulus P.r :=
        (mem_rthResidueFinset_iff _ _ _).mpr ((P.mem_cosetFinset_iff m z).mp hzMem)
      rw [PMF.uniformOfFinset_apply, P.card_rthResidueFinset]
      simp only [h1, ↓reduceIte]
    · have h1 : P.y⁻¹ ^ m * z ∉ rthResidueFinset P.modulus P.r :=
        fun h => hzMem ((P.mem_cosetFinset_iff m z).mpr ((mem_rthResidueFinset_iff _ _ _).mp h))
      rw [PMF.uniformOfFinset_apply]
      simp only [h1, ↓reduceIte]
  · intro w hw
    have hne : z ≠ P.y ^ m * w := by
      intro h
      apply hw
      rw [h, ← mul_assoc, inv_pow, inv_mul_cancel, one_mul]
    split_ifs with h
    · exact absurd h hne
    · rfl

/-- Exact pointwise mass of `P.encryptDist m`: `(P.decExp : ℝ≥0∞)⁻¹` on units decrypting to
`some (m % P.r)`, and `0` elsewhere. -/
theorem encryptDist_apply (P : BenalohParams) (m : ℕ) (z : (ZMod P.modulus)ˣ) :
    P.encryptDist m z =
      open scoped Classical in
      if P.decrypt z = some (m % P.r) then (P.decExp : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [P.encryptDist_eq_uniformOfFinset, PMF.uniformOfFinset_apply, P.card_cosetFinset]
  have hiff : z ∈ P.cosetFinset m ↔ P.decrypt z = some (m % P.r) := by
    rw [P.mem_cosetFinset_iff, P.coset_mod, P.decrypt_eq_some_iff_coset]
    exact ⟨fun h => ⟨Nat.mod_lt m P.r_pos, h⟩, fun h => h.right⟩
  by_cases h : P.decrypt z = some (m % P.r)
  · have hmem : z ∈ P.cosetFinset m := hiff.mpr h
    simp only [h, hmem, ↓reduceIte]
  · have hmem : z ∉ P.cosetFinset m := fun hm => h (hiff.mp hm)
    simp only [h, hmem, ↓reduceIte]

/-- `P.encryptDist m` depends only on `m % P.r`. -/
theorem encryptDist_mod (P : BenalohParams) (m : ℕ) :
    P.encryptDist m = P.encryptDist (m % P.r) := by
  ext z
  rw [P.encryptDist_apply, P.encryptDist_apply, Nat.mod_mod]

/-- Plaintexts congruent modulo `P.r` have identical ciphertext distributions. -/
theorem encryptDist_eq_of_modEq (P : BenalohParams) {m₁ m₂ : ℕ} (h : m₁ ≡ m₂ [MOD P.r]) :
    P.encryptDist m₁ = P.encryptDist m₂ := by
  rw [P.encryptDist_mod m₁, P.encryptDist_mod m₂, h]

/-- **Exact ciphertext re-randomization**: multiplying any ciphertext `c` with
`P.decrypt c = some m` by `v ^ P.r` for uniform `v : (ZMod P.modulus)ˣ` yields the fresh encryption
distribution `P.encryptDist m`. -/
theorem rerandomize_eq_encryptDist (P : BenalohParams) {c : (ZMod P.modulus)ˣ} {m : ℕ}
    (hc : P.decrypt c = some m) :
    (PMF.uniformOfFintype (ZMod P.modulus)ˣ).map (fun v => c * v ^ P.r) = P.encryptDist m := by
  rcases (P.decrypt_eq_some_iff_coset c m).mp hc with ⟨_, ⟨u₀, hu₀⟩⟩
  have hcEq : c = P.y ^ m * u₀ ^ P.r := by
    rw [hu₀, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
  have hfun : (fun v : (ZMod P.modulus)ˣ => c * v ^ P.r) =
      (fun u => encrypt P.y P.r m u) ∘ Equiv.mulLeft u₀ := by
    funext v
    change c * v ^ P.r = P.y ^ m * (u₀ * v) ^ P.r
    rw [hcEq, mul_pow, mul_assoc]
  rw [hfun, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv (Equiv.mulLeft u₀)]
  rfl

/-- Multiplying any fixed ciphertext `c₁` of `m₁` by a fresh encryption of `m₂` yields the fresh
encryption distribution `P.encryptDist ((m₁ + m₂) % P.r)`. -/
theorem encryptDist_mul_left (P : BenalohParams) {c₁ : (ZMod P.modulus)ˣ} {m₁ : ℕ}
    (h₁ : P.decrypt c₁ = some m₁) (m₂ : ℕ) :
    (P.encryptDist m₂).map (fun c₂ => c₁ * c₂) = P.encryptDist ((m₁ + m₂) % P.r) := by
  have hfun : ((fun c₂ : (ZMod P.modulus)ˣ => c₁ * c₂) ∘ fun u => encrypt P.y P.r m₂ u) =
      fun u => (c₁ * P.y ^ m₂) * u ^ P.r := by
    funext u
    change c₁ * (P.y ^ m₂ * u ^ P.r) = c₁ * P.y ^ m₂ * u ^ P.r
    rw [mul_assoc]
  rw [encryptDist, PMF.map_comp, hfun]
  have hdec : P.decrypt (c₁ * P.y ^ m₂) = some ((m₁ + m₂) % P.r) := by
    have h2 : P.decrypt (P.y ^ m₂) = some (m₂ % P.r) := by
      have h := P.decrypt_encrypt_mod m₂ 1
      rwa [encrypt, one_pow, mul_one] at h
    have hmul := P.decrypt_mul h₁ h2
    rwa [Nat.add_mod_mod] at hmul
  exact P.rerandomize_eq_encryptDist hdec

/-- Multiplying two independent fresh encryptions of `m₁` and `m₂` yields the fresh encryption
distribution `P.encryptDist ((m₁ + m₂) % P.r)`. -/
theorem encryptDist_mul_encryptDist (P : BenalohParams) (m₁ m₂ : ℕ) :
    (P.encryptDist m₁).bind (fun c₁ => (P.encryptDist m₂).map (fun c₂ => c₁ * c₂)) =
      P.encryptDist ((m₁ + m₂) % P.r) := by
  have hfun : (fun c₁ : (ZMod P.modulus)ˣ => (P.encryptDist m₂).map (fun c₂ => c₁ * c₂)) ∘
      (fun u₁ => encrypt P.y P.r m₁ u₁) =
      fun _ => P.encryptDist ((m₁ + m₂) % P.r) := by
    funext u₁
    change (P.encryptDist m₂).map (fun c₂ => encrypt P.y P.r m₁ u₁ * c₂) =
      P.encryptDist ((m₁ + m₂) % P.r)
    rw [P.encryptDist_mul_left (P.decrypt_encrypt_mod m₁ u₁) m₂, Nat.mod_add_mod]
  rw [encryptDist, PMF.bind_map, hfun, PMF.bind_const]

/-- Multiplying a uniformly random unit by `P.y ^ m` leaves it uniformly distributed (independent
of `m`). -/
theorem uniformUnit_map_mul_pow (P : BenalohParams) (m : ℕ) :
    (PMF.uniformOfFintype (ZMod P.modulus)ˣ).map (fun z => P.y ^ m * z) =
      PMF.uniformOfFintype (ZMod P.modulus)ˣ :=
  PMF.uniformOfFintype_map_equiv (Equiv.mulLeft (P.y ^ m))

/-- **Fixed-modulus indistinguishability bridge to `r`-th residuosity**: for any messages `m₀, m₁`
and any probabilistic test `D : (ZMod P.modulus)ˣ → PMF Bool`, the difference in acceptance
probabilities between `P.encryptDist m₀` and `P.encryptDist m₁` is at most the sum of the two
`r`-th residue vs. uniform-unit distinguishing gaps of `z ↦ D (P.y ^ m_b * z)`. -/
theorem abs_encryptDist_sub_le_rthResiduosity (P : BenalohParams) (m₀ m₁ : ℕ)
    (D : (ZMod P.modulus)ˣ → PMF Bool) :
    |((P.encryptDist m₀).bind D true).toReal - ((P.encryptDist m₁).bind D true).toReal| ≤
      |((rthResidueDist P.modulus P.r).bind (fun z => D (P.y ^ m₀ * z)) true).toReal -
          ((PMF.uniformOfFintype (ZMod P.modulus)ˣ).bind
            (fun z => D (P.y ^ m₀ * z)) true).toReal| +
        |((rthResidueDist P.modulus P.r).bind (fun z => D (P.y ^ m₁ * z)) true).toReal -
          ((PMF.uniformOfFintype (ZMod P.modulus)ˣ).bind
            (fun z => D (P.y ^ m₁ * z)) true).toReal| := by
  have henc : ∀ m : ℕ, (P.encryptDist m).bind D =
      (rthResidueDist P.modulus P.r).bind (fun z => D (P.y ^ m * z)) := fun m => by
    rw [P.encryptDist_eq_map_rthResidueDist m, PMF.bind_map]
    rfl
  have hmid : ∀ m : ℕ, (PMF.uniformOfFintype (ZMod P.modulus)ˣ).bind (fun z => D (P.y ^ m * z)) =
      (PMF.uniformOfFintype (ZMod P.modulus)ˣ).bind D := fun m => by
    calc (PMF.uniformOfFintype (ZMod P.modulus)ˣ).bind (fun z => D (P.y ^ m * z))
        = ((PMF.uniformOfFintype (ZMod P.modulus)ˣ).map (fun z => P.y ^ m * z)).bind D := by
            rw [PMF.bind_map]; rfl
      _ = (PMF.uniformOfFintype (ZMod P.modulus)ˣ).bind D := by
            rw [P.uniformUnit_map_mul_pow m]
  rw [henc m₀, henc m₁, hmid m₀, hmid m₁]
  have htri := abs_sub_le
    ((rthResidueDist P.modulus P.r).bind (fun z => D (P.y ^ m₀ * z)) true).toReal
    ((PMF.uniformOfFintype (ZMod P.modulus)ˣ).bind D true).toReal
    ((rthResidueDist P.modulus P.r).bind (fun z => D (P.y ^ m₁ * z)) true).toReal
  rwa [abs_sub_comm ((PMF.uniformOfFintype (ZMod P.modulus)ˣ).bind D true).toReal] at htri

end BenalohParams

end Cslib.Crypto.Computational.Benaloh
