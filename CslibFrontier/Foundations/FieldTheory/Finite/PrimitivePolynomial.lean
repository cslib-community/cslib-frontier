/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.CodeArithmetic
public import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
public import Mathlib.NumberTheory.LucasLehmer
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# The order of `X` modulo a binary polynomial, and primitivity

For a polynomial `P` of degree `n ≥ 1` over a finite field `K` with `q` elements, the quotient
`K[X] / (P)` has `q ^ n` elements. If `X` has multiplicative order `q ^ n - 1` there, its powers
are `q ^ n - 1` distinct units, so every nonzero element is a unit, the quotient is a field and
`P` is irreducible (`Cslib.irreducible_of_orderOf_root`). Such a `P` is *primitive*: its root
generates the multiplicative group of the field. Over `𝔽₂` the order `2 ^ n - 1` is the longest
period of a linear feedback shift register with `n` flip-flops.

Two kernel-checked routes certify the order of `X` modulo a binary polynomial code `p`
(`Cslib.polyOfCode`), with the arithmetic of `Cslib.powModCode`:

* **Factorization (`Cslib.OrderCert`, `Cslib.OrderCert.check`).** For a claimed order `N`, a
  factorization of `N` into primes, each certified by a Pratt certificate
  (`Cslib.Pratt.check`), and the checks `X ^ N = 1` and `X ^ (N / q) ≠ 1` modulo `p` for every
  factor `q`. Then `X` has order exactly `N` (`Cslib.OrderCert.orderOf_root`), and for
  `N = 2 ^ n - 1` the polynomial is irreducible and primitive
  (`Cslib.OrderCert.irreducible_and_orderOf_root`).
* **Mersenne exponent (`Cslib.rabinCheck`).** When `2 ^ n - 1` is prime (certified by Mathlib's
  Lucas-Lehmer test, `LucasLehmerTest`), the checks of Rabin's irreducibility test for prime
  degree, `X ^ (2 ^ n) = X` modulo `p` and `gcd (X ^ 2 - X, p) = 1`, suffice: `X` is then a unit
  whose order divides the prime `2 ^ n - 1` and is not `1`, so the order is `2 ^ n - 1`
  (`Cslib.irreducible_and_orderOf_root_of_rabinCheck`). No factorization is needed.

## Main definitions

* `Cslib.OrderCert`, `Cslib.OrderCert.check`: certificates of the order of `X` modulo a code.
* `Cslib.rabinCheck`: Rabin's checks for a code of prime degree.

## Main results

* `Cslib.irreducible_of_orderOf_root`: order `q ^ n - 1` implies irreducibility.
* `Cslib.OrderCert.orderOf_root`, `Cslib.OrderCert.irreducible_and_orderOf_root`.
* `Cslib.irreducible_and_orderOf_root_of_rabinCheck`: the Mersenne route.

## References

* [R. Lidl, H. Niederreiter, *Finite Fields*, 2nd ed., Theorem 3.16, p. 89 (with 3.8 and
  3.9, p. 86)][LidlNiederreiter1997]
* [M. O. Rabin, *Probabilistic algorithms in finite fields*, Lemma 1, p. 275][Rabin1980b]
-/

@[expose] public section

namespace Cslib

open Polynomial

/-- **A polynomial whose root has the largest possible order is irreducible**: over a finite
field `K`, if `X` has order `card K ^ n - 1` modulo `P` of degree `n ≥ 1`, then `P` is
irreducible. The powers of `X` are then all the nonzero elements of `K[X] / (P)`, so every nonzero
element is a unit and the quotient is a domain. Lidl and Niederreiter's Theorem 3.16 (p. 89)
characterizes primitive polynomials by this order; the proof here is direct. -/
theorem irreducible_of_orderOf_root {K : Type*} [Field K] [Fintype K] {P : K[X]}
    (hP : 0 < P.natDegree)
    (h : orderOf (AdjoinRoot.root P) = Fintype.card K ^ P.natDegree - 1) : Irreducible P := by
  classical
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt hP
  let pb := AdjoinRoot.powerBasis hP0
  have : Module.Finite K (AdjoinRoot P) := pb.finite
  have : Finite (AdjoinRoot P) := Module.finite_of_finite K
  let : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot P) = Fintype.card K ^ P.natDegree := by
    rw [Module.card_eq_pow_finrank (K := K), pb.finrank]
    rfl
  have hK : 1 < Fintype.card K := Fintype.one_lt_card
  have hpow : 1 < Fintype.card K ^ P.natDegree := Nat.one_lt_pow hP.ne' hK
  set α := AdjoinRoot.root P
  have hN : 0 < orderOf α := by omega
  have hunit : IsUnit α := IsUnit.of_pow_eq_one (pow_orderOf_eq_one α) hN.ne'
  have : Nontrivial (AdjoinRoot P) := AdjoinRoot.nontrivial P (by
    rw [degree_eq_natDegree hP0]; exact_mod_cast hP.ne')
  have hall : ∀ a : AdjoinRoot P, a ≠ 0 → IsUnit a := by
    let S := (Finset.range (orderOf α)).image (α ^ ·)
    have hS : S.card = orderOf α :=
      (Finset.card_image_of_injOn (by rw [Finset.coe_range]; exact pow_injOn_Iio_orderOf)).trans
        (Finset.card_range _)
    have h0 : (0 : AdjoinRoot P) ∉ S := by
      simp only [S, Finset.mem_image, not_exists, not_and]
      exact fun i _ hi => (hunit.pow i).ne_zero hi
    have huniv : insert 0 S = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_insert_of_notMem h0, hS, h, hcard]; omega)
    intro a ha
    rcases Finset.mem_insert.1 (huniv ▸ Finset.mem_univ a) with rfl | ha'
    · exact absurd rfl ha
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha'
      exact hunit.pow i
  have : NoZeroDivisors (AdjoinRoot P) := ⟨fun {a b} hab => by
    by_cases ha : a = 0
    · exact Or.inl ha
    · exact Or.inr ((hall a ha).mul_right_eq_zero.1 hab)⟩
  have : IsDomain (AdjoinRoot P) := NoZeroDivisors.to_isDomain _
  exact ((Ideal.span_singleton_prime hP0).1
    ((Ideal.Quotient.isDomain_iff_prime _).1 ‹IsDomain (AdjoinRoot P)›)).irreducible

/-! ### The route through a factorization of the order -/

/-- **A certificate of the order of `X`** modulo a binary polynomial: the prime factors of the
order, with multiplicity, and a Pratt certificate for them. -/
structure OrderCert where
  /-- The prime factors of the order, with multiplicity. -/
  factors : List ℕ
  /-- A Pratt certificate with a step for every factor. -/
  primes : List Pratt.Step
  deriving DecidableEq, Repr

namespace OrderCert

/-- **The check that `X` has order `N` modulo the code `p`**, of degree at least `1`: the
factors are certified prime and multiply to `N`, `X ^ N = 1` and `X ^ (N / q) ≠ 1` modulo `p`
for every factor `q`. -/
def check (c : OrderCert) (p N : ℕ) : Bool :=
  decide (1 ≤ p.log2) && Pratt.check c.primes &&
    c.factors.all (fun q => c.primes.any (·.prime == q)) && c.factors.prod == N &&
    powModCode 2 N p == 1 && c.factors.all fun q => powModCode 2 (N / q) p != 1

/-- **Soundness of the order check**: `X` has order `N` modulo `polyOfCode p`. -/
theorem orderOf_root {c : OrderCert} {p N : ℕ} (h : c.check p N = true) :
    orderOf (AdjoinRoot.root (polyOfCode p)) = N := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨hp, hcert⟩, hmem⟩, hprod⟩, hN⟩, hne⟩ := h
  have hroot : AdjoinRoot.root (polyOfCode p) = AdjoinRoot.mk (polyOfCode p) (polyOfCode 2) := by
    rw [polyOfCode_two, AdjoinRoot.mk_X]
  have hfp : ∀ r ∈ c.factors, r.Prime := fun r hr => by
    obtain ⟨s, hs, rfl⟩ := hmem r hr
    exact Pratt.prime_of_check hcert hs
  rw [hroot]
  refine orderOf_eq_of_pow_and_pow_div_prime ((powModCode_eq_one_iff hp _ _).1 hN)
    fun q hq hqd => ?_
  rw [← hprod, (Nat.prime_iff.1 hq).dvd_prod_iff] at hqd
  obtain ⟨r, hr, hqr⟩ := hqd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hfp r hr)).1 hqr
  intro h
  apply hne q hr
  rw [powModCode_eq_one_iff hp]
  exact h

/-- **The factorization route to primitivity**: a check of the order `2 ^ n - 1` modulo a code
`p` of degree `n` certifies that `polyOfCode p` is irreducible and that `X` has order
`2 ^ n - 1` modulo it. -/
theorem irreducible_and_orderOf_root {c : OrderCert} {p : ℕ}
    (h : c.check p (2 ^ p.log2 - 1) = true) :
    Irreducible (polyOfCode p) ∧ orderOf (AdjoinRoot.root (polyOfCode p)) = 2 ^ p.log2 - 1 := by
  have hord := orderOf_root h
  have hp : 1 ≤ p.log2 := by simp_all [check]
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hdeg : (polyOfCode p).natDegree = p.log2 := by
    rw [natDegree_polyOfCode hp0, Nat.log2_eq_log_two]
  refine ⟨irreducible_of_orderOf_root (by omega) ?_, hord⟩
  rw [hord, ZMod.card, hdeg]

end OrderCert

/-! ### The Mersenne route -/

/-- **Rabin's checks for a code `p` of prime degree `n`**: `X ^ (2 ^ n) = X` modulo `p`, and
`p` is coprime to `X ^ 2 + X` (code `6`), so it has no root in `𝔽₂`. These are the conditions
of Rabin's irreducibility test (Rabin 1980, Lemma 1, p. 275) for prime `n` and `q = 2`. -/
def rabinCheck (p : ℕ) : Bool :=
  powModCode 2 (2 ^ p.log2) p == modCode 2 p && gcdCode p 6 == 1

/-- **The Mersenne route to primitivity**: if `2 ^ n - 1` is prime (for instance by the
Lucas-Lehmer test, `lucas_lehmer_sufficiency`) and a code `p` of degree `n` passes Rabin's
checks, then `polyOfCode p` is irreducible and `X` has order `2 ^ n - 1` modulo it. -/
theorem irreducible_and_orderOf_root_of_rabinCheck {p : ℕ} (hM : (mersenne p.log2).Prime)
    (h : rabinCheck p = true) :
    Irreducible (polyOfCode p) ∧ orderOf (AdjoinRoot.root (polyOfCode p)) = 2 ^ p.log2 - 1 := by
  simp only [rabinCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hfrob, hgcd⟩ := h
  have hn : 1 < p.log2 := one_lt_mersenne.1 hM.one_lt
  have hp0 : p ≠ 0 := by rintro rfl; simp at hn
  have hdeg : (polyOfCode p).natDegree = p.log2 := by
    rw [natDegree_polyOfCode hp0, Nat.log2_eq_log_two]
  have hcop := isCoprime_of_gcdCode_eq_one hgcd
  rw [show (6 : ℕ) = 2 * 3 from rfl, polyOfCode_two_mul, polyOfCode_three] at hcop
  -- `X ^ (2 ^ n) = X` modulo `p`
  have hfrob' := congrArg (fun r => AdjoinRoot.mk (polyOfCode p) (polyOfCode r)) hfrob
  simp only [mk_polyOfCode_powModCode, mk_polyOfCode_modCode, polyOfCode_two,
    AdjoinRoot.mk_X] at hfrob'
  -- `X` is a unit modulo `p`
  have hunit : IsUnit (AdjoinRoot.root (polyOfCode p)) := by
    obtain ⟨u, v, huv⟩ := hcop.of_mul_right_left
    refine IsUnit.of_mul_eq_one_right (AdjoinRoot.mk (polyOfCode p) v) ?_
    rw [← AdjoinRoot.mk_X, ← map_mul, ← map_one (AdjoinRoot.mk (polyOfCode p)), ← huv, map_add,
      map_mul (AdjoinRoot.mk _) u, AdjoinRoot.mk_self, mul_zero, zero_add]
  -- so `X ^ (2 ^ n - 1) = 1`
  have hM1 : AdjoinRoot.root (polyOfCode p) ^ mersenne p.log2 = 1 := by
    rw [← succ_mersenne, pow_succ] at hfrob'
    exact (hunit.mul_eq_right).1 hfrob'
  -- the order is not `1`: `X ≠ 1` modulo `p` since `p` is coprime to `X + 1`
  have hne : orderOf (AdjoinRoot.root (polyOfCode p)) ≠ 1 := by
    intro h1
    rw [orderOf_eq_one_iff] at h1
    have hdvd : polyOfCode p ∣ 1 + X := by
      have := AdjoinRoot.mk_eq_mk.1 (show AdjoinRoot.mk (polyOfCode p) X =
          AdjoinRoot.mk (polyOfCode p) 1 by rw [AdjoinRoot.mk_X, h1, map_one])
      rwa [CharTwo.sub_eq_add, add_comm] at this
    have := natDegree_eq_zero_of_isUnit (hcop.of_mul_right_right.isUnit_of_dvd' dvd_rfl hdvd)
    omega
  have hord : orderOf (AdjoinRoot.root (polyOfCode p)) = mersenne p.log2 :=
    ((Nat.dvd_prime hM).1 (orderOf_dvd_of_pow_eq_one hM1)).resolve_left hne
  refine ⟨irreducible_of_orderOf_root (by omega) ?_, hord⟩
  rw [hord, ZMod.card, hdeg]
  rfl

end Cslib
