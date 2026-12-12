/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Labrador.RingChallenge
public import CslibFrontier.Crypto.Protocols.Labrador.RingParams
public import CslibFrontier.Foundations.Algebra.Negacyclic.Map
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Crypto.Protocols.Labrador.RingLs18
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized CRT–LS18 Splitting Ring Foundation

Generalizes the fixed-dimension (`d = 64`, 4-slot) `Lab-62` and `Lab-93` cyclotomic ring layer to
an arbitrary finite product `Q = ∏ i : Fin m, qᵢ` (`m ≥ 1`) of pairwise-coprime splitting primes
`qᵢ ≡ 9 (mod 16)`. Over every such prime `q`, the multiplicative order of `q` modulo `128` is `16`
and `ZMod q` contains an 8th root `g₈` with `g₈⁴ = -1`, so `X⁶⁴ + 1` splits into four irreducible
degree-16 factors and the Lyubashevsky–Seiler short-element invertibility bound `(4 · B²)² < q`
applies without hand-supplied root witnesses.

## Main definitions

* `Cslib.Crypto.Protocols.Labrador.zmodFinProdCrtEquiv`: `m`-way scalar CRT ring isomorphism
  `ZMod (∏ i : Fin m, ps i) ≃+* ∀ i : Fin m, ZMod (ps i)`.
* `Cslib.Crypto.Protocols.Labrador.SplittingRingSpec`: specification of `m ≥ 1` pairwise-coprime
  primes `qᵢ ≡ 9 (mod 16)` with `4096 < qᵢ`, together with `SplittingRingSpec.modulus`,
  `SplittingRingSpec.Ring`, `SplittingRingSpec.ofIntPoly`, and `SplittingRingSpec.constCoeff`.
* `Cslib.Crypto.Protocols.Labrador.splittingRingCrtEquiv`: general CRT ring equivalence
  `Negacyclic (ZMod spec.modulus) 64 ≃+* ∀ i, Negacyclic (ZMod (spec.primes i)) 64`.
* `Cslib.Crypto.Protocols.Labrador.lab62SplittingSpec`,
  `Cslib.Crypto.Protocols.Labrador.lab93SplittingSpec`: concrete `m = 2` and `m = 3`
  instantiations for `Lab-62` and `Lab-93`.

## Main results

* `Cslib.Crypto.Protocols.Labrador.ord128_eq_16_of_mod16_eq_9`: every `q ≡ 9 (mod 16)` has
  multiplicative order `16` in `(ZMod 128)ˣ`.
* `Cslib.Crypto.Protocols.Labrador.exists_pow_four_eq_neg_one_of_prime_mod8_eq_1`: every prime
  `q ≡ 1 (mod 8)` admits `g : ZMod q` with `g ^ 4 = -1`.
* `Cslib.Crypto.Protocols.Labrador.ls18_isUnit_of_prime_mod16_eq_9`: prime-level `d = 64`
  short-element invertibility from `q % 16 = 9` alone.
* `Cslib.Crypto.Protocols.Labrador.crt_isUnit_of_small`,
  `Cslib.Crypto.Protocols.Labrador.splittingRing_isUnit_of_small`,
  `Cslib.Crypto.Protocols.Labrador.splittingRing_isUnit_linf_le_four`: composite CRT short-element
  invertibility for nonzero `f : Fin 64 → ℤ` with `‖f‖_∞ ≤ B` and `(4 * B ^ 2) ^ 2 < qᵢ`.
* `Cslib.Crypto.Protocols.Labrador.splittingRing_challengeC193114_diff_isUnit`,
  `Cslib.Crypto.Protocols.Labrador.splittingRing_challenge_sub_isUnit`: invertibility of every
  distinct difference `c₁ - c₂` from `challengeC193114` in any `SplittingRingSpec.Ring`.

## References

* [V. Lyubashevsky and G. Seiler, *Short, Invertible Elements in Partially Splitting Cyclotomic
  Rings*][LyubashevskySeiler2018], EUROCRYPT 2018 (locator not verified).
* [W. Beullens and G. Seiler, *LaBRADOR: Compact Proofs for R1CS from
  Module-SIS*][BeullensSeiler2023], CRYPTO 2023 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.Labrador

open Cslib
open scoped BigOperators

/-! ## 1. General `m`-Way CRT for `ZMod` and `Negacyclic` -/

private def piFinSuccRingEquiv {m : ℕ} (R : Fin (m + 1) → Type*) [∀ i, Ring (R i)] :
    R 0 × (∀ i : Fin m, R i.succ) ≃+* ∀ i : Fin (m + 1), R i where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
  right_inv _ := funext fun i => Fin.cases rfl (fun _ => rfl) i
  map_mul' _ _ := funext fun i => Fin.cases rfl (fun _ => rfl) i
  map_add' _ _ := funext fun i => Fin.cases rfl (fun _ => rfl) i

private def zmodOneEquivEmptyPi (ps : Fin 0 → ℕ) :
    ZMod (∏ i : Fin 0, ps i) ≃+* ∀ i : Fin 0, ZMod (ps i) :=
  (ZMod.ringEquivCongr (by simp only [Finset.univ_eq_empty, Finset.prod_empty] :
      (∏ i : Fin 0, ps i) = 1)).trans
    { toFun := fun _ i => i.elim0
      invFun := fun _ => 0
      left_inv := fun x => Subsingleton.elim _ x
      right_inv := fun _ => funext fun i => i.elim0
      map_mul' := fun _ _ => funext fun i => i.elim0
      map_add' := fun _ _ => funext fun i => i.elim0 }

/-- **General `m`-way scalar CRT ring isomorphism**: for any pairwise-coprime family of moduli
`ps : Fin m → ℕ`, `ZMod (∏ i, ps i) ≃+* ∀ i, ZMod (ps i)`. -/
noncomputable def zmodFinProdCrtEquiv :
    {m : ℕ} → (ps : Fin m → ℕ) →
      Pairwise (fun i j => Nat.Coprime (ps i) (ps j)) →
      (ZMod (∏ i : Fin m, ps i) ≃+* ∀ i : Fin m, ZMod (ps i))
  | 0, ps, _ => zmodOneEquivEmptyPi ps
  | m + 1, ps, hCop =>
    let hHead : Nat.Coprime (ps 0) (∏ i : Fin m, ps i.succ) :=
      Nat.coprime_fintype_prod_right_iff.mpr fun i => hCop (Fin.succ_ne_zero i).symm
    let hTail : Pairwise (fun i j : Fin m => Nat.Coprime (ps i.succ) (ps j.succ)) :=
      fun _ _ hne => hCop (fun h => hne (Fin.succ_injective m h))
    (ZMod.ringEquivCongr (Fin.prod_univ_succ ps)).trans <|
      (ZMod.chineseRemainder hHead).trans <|
        (RingEquiv.prodCongr (RingEquiv.refl _)
          (zmodFinProdCrtEquiv (fun i => ps i.succ) hTail)).trans
          (piFinSuccRingEquiv fun i => ZMod (ps i))

/-- `zmodFinProdCrtEquiv` reduces integer casts componentwise. -/
@[simp] theorem zmodFinProdCrtEquiv_intCast {m : ℕ} (ps : Fin m → ℕ)
    (hCop : Pairwise fun i j => Nat.Coprime (ps i) (ps j)) (z : ℤ) (i : Fin m) :
    zmodFinProdCrtEquiv ps hCop (z : ZMod (∏ j, ps j)) i = (z : ZMod (ps i)) := by
  rw [map_intCast, Pi.intCast_apply]

private def negacyclicPiRingEquiv {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)] (d : ℕ) :
    Negacyclic (∀ i, R i) d ≃+* ∀ i, Negacyclic (R i) d where
  toFun a i := Negacyclic.ofCoeffs fun k => a.coeffs k i
  invFun f := Negacyclic.ofCoeffs fun k i => (f i).coeffs k
  left_inv _ := by ext k i; rfl
  right_inv _ := funext fun _ => by ext k; rfl
  map_mul' a b := funext fun i => by
    ext k
    simp only [Pi.mul_apply, Negacyclic.coeffs_mul]
    exact congrFun (Cslib.map_negacyclicMul (Pi.evalRingHom R i) a.coeffs b.coeffs) k
  map_add' _ _ := funext fun _ => by ext k; rfl

private noncomputable def negacyclicFinProdCrtEquiv {m : ℕ} (ps : Fin m → ℕ)
    (hCop : Pairwise fun i j => Nat.Coprime (ps i) (ps j)) (d : ℕ) :
    Negacyclic (ZMod (∏ i : Fin m, ps i)) d ≃+* ∀ i : Fin m, Negacyclic (ZMod (ps i)) d :=
  (Negacyclic.mapPolyEquiv (zmodFinProdCrtEquiv ps hCop) (d := d)).trans
    (negacyclicPiRingEquiv (fun i => ZMod (ps i)) d)

private theorem negacyclicFinProdCrtEquiv_ofCoeffs_int {m d : ℕ} (ps : Fin m → ℕ)
    (hCop : Pairwise fun i j => Nat.Coprime (ps i) (ps j)) (f : Fin d → ℤ) (i : Fin m) :
    negacyclicFinProdCrtEquiv ps hCop d (Negacyclic.ofCoeffs (Int.cast ∘ f)) i =
      Negacyclic.ofCoeffs (Int.cast ∘ f) := by
  ext k
  exact zmodFinProdCrtEquiv_intCast ps hCop (f k) i

/-! ## 2. Automatic Splitting Properties for Primes `q ≡ 9 (mod 16)` -/

private theorem coprime_128_of_mod16_eq_9 {q : ℕ} (hmod : q % 16 = 9) : Nat.Coprime q 128 := by
  rw [show (128 : ℕ) = 2 ^ 7 by decide]
  exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right 7

private theorem zmod128_pow_eight_of_mod16_eq_9 {q : ℕ} (hmod : q % 16 = 9) :
    (q : ZMod 128) ^ 8 = 65 := by
  have hq : q = 16 * (q / 16) + 9 := by omega
  set k : ZMod 128 := ((q / 16 : ℕ) : ZMod 128)
  have h128 : (128 : ZMod 128) = 0 := by decide
  have h2 : (16 * k + 9) ^ 2 = 32 * k + 81 := by
    calc (16 * k + 9) ^ 2 = (128 : ZMod 128) * (2 * k ^ 2 + 2 * k) + (32 * k + 81) := by ring
      _ = 32 * k + 81 := by rw [h128, zero_mul, zero_add]
  have h4 : (32 * k + 81) ^ 2 = 64 * k + 33 := by
    calc (32 * k + 81) ^ 2 = (128 : ZMod 128) * (8 * k ^ 2 + 40 * k + 51) + (64 * k + 33) := by ring
      _ = 64 * k + 33 := by rw [h128, zero_mul, zero_add]
  have h8 : (64 * k + 33) ^ 2 = 65 := by
    calc (64 * k + 33) ^ 2 = (128 : ZMod 128) * (32 * k ^ 2 + 33 * k + 8) + 65 := by ring
      _ = 65 := by rw [h128, zero_mul, zero_add]
  rw [hq]
  push_cast
  calc (16 * k + 9) ^ 8 = (((16 * k + 9) ^ 2) ^ 2) ^ 2 := by ring
    _ = 65 := by rw [h2, h4, h8]

/-- Every `q ≡ 9 (mod 16)` has multiplicative order exactly `16` in `(ZMod 128)ˣ`. -/
theorem ord128_eq_16_of_mod16_eq_9 {q : ℕ} (hmod : q % 16 = 9) (hcop : Nat.Coprime q 128) :
    orderOf (ZMod.unitOfCoprime q hcop : (ZMod 128)ˣ) = 16 := by
  set u : (ZMod 128)ˣ := ZMod.unitOfCoprime q hcop
  have hu8_val : (u : ZMod 128) ^ 8 = 65 := by
    rw [ZMod.coe_unitOfCoprime]
    exact zmod128_pow_eight_of_mod16_eq_9 hmod
  have hu16 : u ^ 16 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, show (16 : ℕ) = 8 * 2 from rfl, pow_mul, hu8_val]
    decide
  have hu8_ne : u ^ 8 ≠ 1 := fun h => by
    have hv := congrArg Units.val h
    rw [Units.val_pow_eq_pow_val, Units.val_one, hu8_val] at hv
    exact absurd hv (by decide)
  have hdvd : orderOf u ∣ 2 ^ 4 := by
    simpa only [show (2 : ℕ) ^ 4 = 16 from rfl] using orderOf_dvd_of_pow_eq_one hu16
  obtain ⟨e, he, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  rcases eq_or_lt_of_le he with rfl | hlt
  · exact hord
  · exact absurd (orderOf_dvd_iff_pow_eq_one.mp <| by
      rw [hord, show (8 : ℕ) = 2 ^ 3 from rfl]
      exact Nat.pow_dvd_pow 2 (by omega)) hu8_ne

/-- Every prime `q ≡ 1 (mod 8)` admits a primitive 8th root `g : ZMod q` satisfying `g ^ 4 = -1`. -/
theorem exists_pow_four_eq_neg_one_of_prime_mod8_eq_1 {q : ℕ} (hq : Nat.Prime q)
    (hmod : q % 8 = 1) : ∃ g : ZMod q, g ^ 4 = -1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf gen = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card, ZMod.card_units]
  let k : ℕ := (q - 1) / 8
  have hk_mul : k * 8 = q - 1 := Nat.div_mul_cancel (by omega)
  have hq_ge : 9 ≤ q := by have := hq.two_le; omega
  let u : (ZMod q)ˣ := gen ^ k
  have hu8 : (u : ZMod q) ^ 8 = 1 := by
    have h : u ^ 8 = 1 := by
      change (gen ^ k) ^ 8 = 1
      rw [← pow_mul, hk_mul, ← hord, pow_orderOf_eq_one]
    have hv := congrArg Units.val h
    rwa [Units.val_pow_eq_pow_val, Units.val_one] at hv
  have hu4_ne : (u : ZMod q) ^ 4 ≠ 1 := fun h => by
    have hu4 : gen ^ (k * 4) = 1 := Units.ext <| by
      rw [pow_mul, Units.val_pow_eq_pow_val, Units.val_one]
      exact h
    have hdvd := orderOf_dvd_of_pow_eq_one hu4
    rw [hord] at hdvd
    have hle := Nat.le_of_dvd (by omega : 0 < k * 4) hdvd
    omega
  refine ⟨(u : ZMod q), ?_⟩
  have hfac : ((u : ZMod q) ^ 4 - 1) * ((u : ZMod q) ^ 4 + 1) = 0 := by
    calc ((u : ZMod q) ^ 4 - 1) * ((u : ZMod q) ^ 4 + 1) = (u : ZMod q) ^ 8 - 1 := by ring
      _ = 0 := by rw [hu8, sub_self]
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact absurd (sub_eq_zero.mp h1) hu4_ne
  · exact eq_neg_of_add_eq_zero_left h2

/-- **Prime-level LS18 invertibility for arbitrary `q ≡ 9 (mod 16)`**: for any prime `q` with
`q % 16 = 9` and any nonzero `f : Fin 64 → ℤ` with `‖f‖_∞ ≤ B` and `(4 * B²)² < q`, the reduction
of `f` is a unit in `Negacyclic (ZMod q) 64`. -/
theorem ls18_isUnit_of_prime_mod16_eq_9 {q B : ℕ} (hq : Nat.Prime q) (hmod : q % 16 = 9)
    (hBq : (4 * B ^ 2) ^ 2 < q) {f : Fin 64 → ℤ} (hf_ne : f ≠ 0) (hf_bd : ∀ k, |f k| ≤ B) :
    IsUnit (Negacyclic.ofCoeffs (Int.cast ∘ f) : Negacyclic (ZMod q) 64) := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨g8, hg8⟩ := exists_pow_four_eq_neg_one_of_prime_mod8_eq_1 hq (by omega)
  have hqn : ¬ q ∣ 128 := fun hdvd => by
    have hg : Nat.gcd q 128 = q := Nat.gcd_eq_left hdvd
    have hc : Nat.gcd q 128 = 1 := coprime_128_of_mod16_eq_9 hmod
    omega
  have hord : orderOf (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqn) : (ZMod 128)ˣ) = 16 :=
    ord128_eq_16_of_mod16_eq_9 hmod _
  exact ls18_isUnit_prime hg8 (slotPoly_irreducible hqn hord hg8) hBq hf_ne hf_bd

/-- **Parametric CRT–LS18 invertibility** (without requiring `4096 < qᵢ`): for any family of
pairwise-coprime primes `ps : Fin m → ℕ` with `ps i % 16 = 9` and `(4 * B²)² < ps i`, every
nonzero `f : Fin 64 → ℤ` with `‖f‖_∞ ≤ B` is a unit in `Negacyclic (ZMod (∏ i, ps i)) 64`. -/
theorem crt_isUnit_of_small {m B : ℕ} (ps : Fin m → ℕ)
    (hPrime : ∀ i, Nat.Prime (ps i))
    (hCop : Pairwise fun i j => Nat.Coprime (ps i) (ps j))
    (hSplit : ∀ i, ps i % 16 = 9)
    (hBq : ∀ i, (4 * B ^ 2) ^ 2 < ps i)
    {f : Fin 64 → ℤ} (hf_ne : f ≠ 0) (hf_bd : ∀ k, |f k| ≤ B) :
    IsUnit (Negacyclic.ofCoeffs (Int.cast ∘ f) : Negacyclic (ZMod (∏ i, ps i)) 64) := by
  rw [← MulEquiv.isUnit_map (negacyclicFinProdCrtEquiv ps hCop 64).toMulEquiv, Pi.isUnit_iff]
  intro i
  change IsUnit (negacyclicFinProdCrtEquiv ps hCop 64 (Negacyclic.ofCoeffs (Int.cast ∘ f)) i)
  rw [negacyclicFinProdCrtEquiv_ofCoeffs_int]
  exact ls18_isUnit_of_prime_mod16_eq_9 (hPrime i) (hSplit i) (hBq i) hf_ne hf_bd

/-! ## 3. `SplittingRingSpec` and Composite Ring API -/

/-- Specification of a composite LaBRADOR cyclotomic ring `R_Q = ℤ_Q[X] / (X⁶⁴ + 1)` where
`Q = ∏ i : Fin m, qᵢ` is a product of `m ≥ 1` pairwise-coprime primes `qᵢ ≡ 9 (mod 16)` with
`4096 = (4 · 4²)² < qᵢ`. -/
structure SplittingRingSpec where
  /-- Number of prime CRT factors `m`. -/
  numPrimes : ℕ
  /-- At least one prime factor (`m ≥ 1`). -/
  hPos : 1 ≤ numPrimes
  /-- Indexed family of prime factors `q₀, …, q_{m-1}`. -/
  primes : Fin numPrimes → ℕ
  /-- Each factor `qᵢ` is prime. -/
  hPrime : ∀ i, Nat.Prime (primes i)
  /-- Distinct factors are pairwise coprime. -/
  hCoprime : Pairwise fun i j => Nat.Coprime (primes i) (primes j)
  /-- Each factor satisfies `qᵢ ≡ 9 (mod 16)` (giving 4 irreducible degree-16 factors of
  `X⁶⁴ + 1` over `ZMod qᵢ`). -/
  hSplit : ∀ i, primes i % 16 = 9
  /-- Base LS18 threshold `4096 = (4 · 4²)² < qᵢ` for `‖f‖_∞ ≤ 4` invertibility. -/
  hLs18 : ∀ i, 4096 < primes i

namespace SplittingRingSpec

/-- Construct a `SplittingRingSpec` from an injective family of primes (pairwise coprimality is
derived automatically from distinctness of primes). -/
@[expose] def ofDistinct (numPrimes : ℕ) (hPos : 1 ≤ numPrimes) (primes : Fin numPrimes → ℕ)
    (hPrime : ∀ i, Nat.Prime (primes i)) (hInj : Function.Injective primes)
    (hSplit : ∀ i, primes i % 16 = 9) (hLs18 : ∀ i, 4096 < primes i) : SplittingRingSpec where
  numPrimes := numPrimes
  hPos := hPos
  primes := primes
  hPrime := hPrime
  hCoprime := fun i j hne =>
    (Nat.coprime_primes (hPrime i) (hPrime j)).mpr fun heq => hne (hInj heq)
  hSplit := hSplit
  hLs18 := hLs18

/-- Composite modulus `Q = ∏ i : Fin spec.numPrimes, spec.primes i`. -/
@[expose] def modulus (spec : SplittingRingSpec) : ℕ :=
  ∏ i : Fin spec.numPrimes, spec.primes i

/-- The composite degree-64 negacyclic ring `R_Q = ℤ_Q[X] / (X⁶⁴ + 1)`. -/
abbrev Ring (spec : SplittingRingSpec) : Type :=
  Negacyclic (ZMod spec.modulus) 64

/-- Every factor `spec.primes i` is a `Fact`-registered prime. -/
instance instFactPrime (spec : SplittingRingSpec) (i : Fin spec.numPrimes) :
    Fact (spec.primes i).Prime :=
  ⟨spec.hPrime i⟩

/-- Every factor `spec.primes i` divides `spec.modulus`. -/
theorem prime_dvd_modulus (spec : SplittingRingSpec) (i : Fin spec.numPrimes) :
    spec.primes i ∣ spec.modulus :=
  Finset.dvd_prod_of_mem spec.primes (Finset.mem_univ i)

/-- The composite modulus is strictly positive. -/
theorem modulus_pos (spec : SplittingRingSpec) : 0 < spec.modulus :=
  Finset.prod_pos fun i _ => (spec.hPrime i).pos

/-- Every factor `spec.primes i` is at most `spec.modulus`. -/
theorem prime_le_modulus (spec : SplittingRingSpec) (i : Fin spec.numPrimes) :
    spec.primes i ≤ spec.modulus :=
  Nat.le_of_dvd spec.modulus_pos (spec.prime_dvd_modulus i)

/-- Since `m ≥ 1` and each `qᵢ > 4096`, the composite modulus satisfies `4096 < Q`. -/
theorem modulus_gt_4096 (spec : SplittingRingSpec) : 4096 < spec.modulus :=
  let i₀ : Fin spec.numPrimes := ⟨0, spec.hPos⟩
  lt_of_lt_of_le (spec.hLs18 i₀) (spec.prime_le_modulus i₀)

/-- `spec.modulus` is strictly greater than `1`. -/
theorem one_lt_modulus (spec : SplittingRingSpec) : 1 < spec.modulus :=
  lt_trans (by decide : 1 < 4096) spec.modulus_gt_4096

/-- `NeZero` instance for `spec.modulus` (enables `Fintype (ZMod spec.modulus)`). -/
instance instNeZeroModulus (spec : SplittingRingSpec) : NeZero spec.modulus :=
  ⟨spec.modulus_pos.ne'⟩

/-- `Fact (1 < spec.modulus)` instance (enables `Nontrivial (ZMod spec.modulus)`). -/
instance instFactOneLtModulus (spec : SplittingRingSpec) : Fact (1 < spec.modulus) :=
  ⟨spec.one_lt_modulus⟩

/-- `spec.Ring` is nontrivial (`0 ≠ 1`). -/
instance instNontrivialRing (spec : SplittingRingSpec) : Nontrivial spec.Ring := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h0 := congrArg (fun a : spec.Ring => a.coeffs 0) h
  simp only [Negacyclic.coeffs_zero, Negacyclic.coeffs_one, Pi.zero_apply, Fin.val_zero,
    ↓reduceIte] at h0
  exact zero_ne_one h0

/-- Distinct prime indices carry distinct prime values. -/
theorem primes_injective (spec : SplittingRingSpec) : Function.Injective spec.primes := by
  intro i j heq
  by_contra hne
  have hc : Nat.Coprime (spec.primes i) (spec.primes j) := spec.hCoprime hne
  rw [heq, Nat.coprime_self] at hc
  exact (spec.hPrime j).ne_one hc

/-- Reduce an integer polynomial `f : Fin 64 → ℤ` into `spec.Ring`. -/
@[expose] def ofIntPoly (spec : SplittingRingSpec) (f : Fin 64 → ℤ) : spec.Ring :=
  Negacyclic.ofCoeffs (Int.cast ∘ f)

/-- Constant-coefficient projection `ct : R_Q → ℤ_Q` (used in LaBRADOR's constant-term quadratic
constraints). -/
@[expose] def constCoeff (spec : SplittingRingSpec) (a : spec.Ring) : ZMod spec.modulus :=
  a.coeffs 0

/-- `ofIntPoly` sends `0` to `0`. -/
@[simp] theorem ofIntPoly_zero (spec : SplittingRingSpec) : spec.ofIntPoly 0 = 0 := by
  ext k
  simp only [ofIntPoly, Negacyclic.coeffs_ofCoeffs, Function.comp_apply, Pi.zero_apply,
    Int.cast_zero, Negacyclic.coeffs_zero]

/-- `ofIntPoly` preserves addition. -/
theorem ofIntPoly_add (spec : SplittingRingSpec) (a b : Fin 64 → ℤ) :
    spec.ofIntPoly (a + b) = spec.ofIntPoly a + spec.ofIntPoly b := by
  ext k
  simp only [ofIntPoly, Negacyclic.coeffs_add, Negacyclic.coeffs_ofCoeffs, Function.comp_apply,
    Pi.add_apply, Int.cast_add]

/-- `ofIntPoly` preserves subtraction. -/
theorem ofIntPoly_sub (spec : SplittingRingSpec) (a b : Fin 64 → ℤ) :
    spec.ofIntPoly (a - b) = spec.ofIntPoly a - spec.ofIntPoly b := by
  ext k
  simp only [ofIntPoly, Negacyclic.coeffs_sub, Negacyclic.coeffs_ofCoeffs, Function.comp_apply,
    Pi.sub_apply, Int.cast_sub]

/-- `ofIntPoly` preserves negation. -/
theorem ofIntPoly_neg (spec : SplittingRingSpec) (a : Fin 64 → ℤ) :
    spec.ofIntPoly (-a) = -spec.ofIntPoly a := by
  ext k
  simp only [ofIntPoly, Negacyclic.coeffs_neg, Negacyclic.coeffs_ofCoeffs, Function.comp_apply,
    Pi.neg_apply, Int.cast_neg]

/-- `ofIntPoly` maps integer negacyclic multiplication to multiplication in `spec.Ring`. -/
theorem ofIntPoly_mul (spec : SplittingRingSpec) (a b : Fin 64 → ℤ) :
    spec.ofIntPoly (negacyclicMul a b) = spec.ofIntPoly a * spec.ofIntPoly b := by
  ext k
  simp only [ofIntPoly, Negacyclic.coeffs_mul, Negacyclic.coeffs_ofCoeffs]
  exact congrFun (Cslib.map_negacyclicMul (Int.castRingHom (ZMod spec.modulus)) a b) k

/-- No-wraparound injectivity: if `|f k| < spec.modulus` for all `k`, then `ofIntPoly f = 0` iff
`f = 0` over `ℤ`. -/
theorem ofIntPoly_eq_zero_iff_of_abs_lt (spec : SplittingRingSpec) {f : Fin 64 → ℤ}
    (hbd : ∀ k, |f k| < (spec.modulus : ℤ)) :
    spec.ofIntPoly f = 0 ↔ f = 0 := by
  constructor
  · intro hz
    funext k
    have hk := congrArg (fun a : spec.Ring => a.coeffs k) hz
    simp only [ofIntPoly, Negacyclic.coeffs_ofCoeffs, Function.comp_apply,
      Negacyclic.coeffs_zero, Pi.zero_apply] at hk
    exact Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hk) (hbd k)
  · intro h
    subst h
    exact spec.ofIntPoly_zero

/-- `constCoeff` is additive. -/
@[simp] theorem constCoeff_add (spec : SplittingRingSpec) (a b : spec.Ring) :
    spec.constCoeff (a + b) = spec.constCoeff a + spec.constCoeff b := rfl

/-- `constCoeff` preserves zero. -/
@[simp] theorem constCoeff_zero (spec : SplittingRingSpec) :
    spec.constCoeff 0 = 0 := rfl

/-- `constCoeff` of a reduced integer polynomial is `(f 0 : ZMod spec.modulus)`. -/
@[simp] theorem constCoeff_ofIntPoly (spec : SplittingRingSpec) (f : Fin 64 → ℤ) :
    spec.constCoeff (spec.ofIntPoly f) = (f 0 : ZMod spec.modulus) := rfl

end SplittingRingSpec

/-! ## 4. General CRT Equivalence, LS18 Invertibility, and Challenge Differences -/

/-- **General CRT Ring Equivalence**: decomposes `spec.Ring = Negacyclic (ZMod (∏ i, qᵢ)) 64` into
the product of prime-modulus rings `∀ i : Fin m, Negacyclic (ZMod qᵢ) 64`. -/
noncomputable def splittingRingCrtEquiv (spec : SplittingRingSpec) :
    spec.Ring ≃+* ∀ i : Fin spec.numPrimes, Negacyclic (ZMod (spec.primes i)) 64 :=
  negacyclicFinProdCrtEquiv spec.primes spec.hCoprime 64

/-- Componentwise action of `splittingRingCrtEquiv` on reduced integer polynomials. -/
@[simp] theorem splittingRingCrtEquiv_ofCoeffs_int (spec : SplittingRingSpec)
    (f : Fin 64 → ℤ) (i : Fin spec.numPrimes) :
    splittingRingCrtEquiv spec (Negacyclic.ofCoeffs (Int.cast ∘ f)) i =
      Negacyclic.ofCoeffs (Int.cast ∘ f) :=
  negacyclicFinProdCrtEquiv_ofCoeffs_int spec.primes spec.hCoprime f i

/-- An element of `spec.Ring` is a unit iff every CRT component modulo `spec.primes i` is a unit. -/
theorem splittingRing_isUnit_iff_forall (spec : SplittingRingSpec) (a : spec.Ring) :
    IsUnit a ↔ ∀ i : Fin spec.numPrimes, IsUnit (splittingRingCrtEquiv spec a i) := by
  rw [← MulEquiv.isUnit_map (splittingRingCrtEquiv spec).toMulEquiv, Pi.isUnit_iff]
  rfl

/-- **General LS18 Invertibility Theorem**: for any `SplittingRingSpec` and any bound `B : ℕ` with
`(4 * B²)² < spec.primes i` for every `i`, every nonzero integer polynomial `f : Fin 64 → ℤ` with
`‖f‖_∞ ≤ B` reduces to a unit in `spec.Ring`. -/
theorem splittingRing_isUnit_of_small (spec : SplittingRingSpec) {B : ℕ}
    (hBq : ∀ i : Fin spec.numPrimes, (4 * B ^ 2) ^ 2 < spec.primes i)
    {f : Fin 64 → ℤ} (hf_ne : f ≠ 0) (hf_bd : ∀ k, |f k| ≤ B) :
    IsUnit (Negacyclic.ofCoeffs (Int.cast ∘ f) : spec.Ring) :=
  crt_isUnit_of_small spec.primes spec.hPrime spec.hCoprime spec.hSplit hBq hf_ne hf_bd

/-- Every nonzero `f : Fin 64 → ℤ` with `‖f‖_∞ ≤ 4` is a unit in `spec.Ring` (via `spec.hLs18`). -/
theorem splittingRing_isUnit_linf_le_four (spec : SplittingRingSpec)
    {f : Fin 64 → ℤ} (hf_ne : f ≠ 0) (hf_bd : ∀ k, |f k| ≤ 4) :
    IsUnit (Negacyclic.ofCoeffs (Int.cast ∘ f) : spec.Ring) :=
  splittingRing_isUnit_of_small spec (B := 4)
    (fun i => by
      rw [show (4 * 4 ^ 2) ^ 2 = 4096 by decide]
      exact spec.hLs18 i)
    hf_ne hf_bd

/-- **General Challenge Difference Invertibility**: in any `SplittingRingSpec`, for any two
distinct challenges `c₁ ≠ c₂` in `challengeC193114`, the difference `c₁ - c₂` reduces to a unit in
`spec.Ring`. -/
theorem splittingRing_challengeC193114_diff_isUnit (spec : SplittingRingSpec)
    {c₁ c₂ : Fin 64 → ℤ} (hc₁ : c₁ ∈ challengeC193114) (hc₂ : c₂ ∈ challengeC193114)
    (hne : c₁ ≠ c₂) :
    IsUnit (Negacyclic.ofCoeffs (Int.cast ∘ (c₁ - c₂)) : spec.Ring) := by
  refine splittingRing_isUnit_linf_le_four spec (sub_ne_zero.mpr hne) fun k => ?_
  obtain ⟨_, _, h1bd⟩ := challengeC193114_norms hc₁
  obtain ⟨_, _, h2bd⟩ := challengeC193114_norms hc₂
  rw [Pi.sub_apply]
  exact (abs_sub (c₁ k) (c₂ k)).trans (by linarith [h1bd k, h2bd k])

/-- `ofIntPoly` subtraction form of `splittingRing_challengeC193114_diff_isUnit`. -/
theorem splittingRing_challenge_sub_isUnit (spec : SplittingRingSpec)
    {c₁ c₂ : Fin 64 → ℤ} (hc₁ : c₁ ∈ challengeC193114) (hc₂ : c₂ ∈ challengeC193114)
    (hne : c₁ ≠ c₂) :
    IsUnit (spec.ofIntPoly c₁ - spec.ofIntPoly c₂) := by
  rw [← spec.ofIntPoly_sub]
  exact splittingRing_challengeC193114_diff_isUnit spec hc₁ hc₂ hne

/-! ## 5. Concrete Instantiations: `Lab-62` (`m = 2`) and `Lab-93` (`m = 3`) -/

/-- Concrete `SplittingRingSpec` for `Lab-62` (`m = 2`, primes `[labQ1, labQ2]`). -/
@[expose] def lab62SplittingSpec : SplittingRingSpec :=
  SplittingRingSpec.ofDistinct 2 (by decide) ![labQ1, labQ2]
    (fun i => by fin_cases i <;> first | exact labQ1_prime | exact labQ2_prime)
    (fun i j h => by
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; exact absurd h (by decide)))
    (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide)

/-- The composite modulus of `lab62SplittingSpec` equals `lab62Q = labQ1 * labQ2`. -/
theorem lab62SplittingSpec_modulus : lab62SplittingSpec.modulus = lab62Q := by
  change (∏ i : Fin 2, ![labQ1, labQ2] i) = labQ1 * labQ2
  rw [Fin.prod_univ_two]
  rfl

/-- Concrete `SplittingRingSpec` for `Lab-93` (`m = 3`, primes `[labQ1, labQ2, labQ3]`). -/
@[expose] def lab93SplittingSpec : SplittingRingSpec :=
  SplittingRingSpec.ofDistinct 3 (by decide) ![labQ1, labQ2, labQ3]
    (fun i => by
      fin_cases i
      · exact labQ1_prime
      · exact labQ2_prime
      · exact labQ3_prime)
    (fun i j h => by
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; exact absurd h (by decide)))
    (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide)

/-- The composite modulus of `lab93SplittingSpec` equals `lab93Q = labQ1 * labQ2 * labQ3`. -/
theorem lab93SplittingSpec_modulus : lab93SplittingSpec.modulus = lab93Q := by
  change (∏ i : Fin 3, ![labQ1, labQ2, labQ3] i) = labQ1 * labQ2 * labQ3
  rw [Fin.prod_univ_three]
  rfl

-- Non-vacuous `Lab-62` and `Lab-93` instantiations exercising `splittingRing_isUnit_linf_le_four`
-- and `ofIntPoly_eq_zero_iff_of_abs_lt` on the nonzero polynomial `X + 2`.
private example :
    let f : Fin 64 → ℤ := fun k => if k.val = 0 then 2 else if k.val = 1 then 1 else 0
    IsUnit (lab62SplittingSpec.ofIntPoly f) ∧ IsUnit (lab93SplittingSpec.ofIntPoly f) ∧
      lab62SplittingSpec.ofIntPoly f ≠ 0 ∧ lab93SplittingSpec.ofIntPoly f ≠ 0 := by
  intro f
  have hne : f ≠ 0 := fun h => by
    have h0 := congrFun h 0
    simp only [f, Fin.val_zero, ↓reduceIte, Pi.zero_apply] at h0
    norm_num at h0
  have hbd : ∀ k : Fin 64, |f k| ≤ (4 : ℕ) := fun k => by
    simp only [f, Nat.cast_ofNat]
    split_ifs <;> norm_num
  have hlt62 : ∀ k : Fin 64, |f k| < (lab62SplittingSpec.modulus : ℤ) := fun k =>
    (hbd k).trans_lt (by have := lab62SplittingSpec.modulus_gt_4096; omega)
  have hlt93 : ∀ k : Fin 64, |f k| < (lab93SplittingSpec.modulus : ℤ) := fun k =>
    (hbd k).trans_lt (by have := lab93SplittingSpec.modulus_gt_4096; omega)
  exact ⟨splittingRing_isUnit_linf_le_four lab62SplittingSpec hne hbd,
    splittingRing_isUnit_linf_le_four lab93SplittingSpec hne hbd,
    mt (lab62SplittingSpec.ofIntPoly_eq_zero_iff_of_abs_lt hlt62).mp hne,
    mt (lab93SplittingSpec.ofIntPoly_eq_zero_iff_of_abs_lt hlt93).mp hne⟩

end Cslib.Crypto.Protocols.Labrador
