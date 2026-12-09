/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Defs

import CslibFrontier.Foundations.Data.Nat.Choose.PrimePowerDvd
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prime-Power Boolean Ax–Katz, Fleck–Weisman, McEliece Walsh Divisibility, and `MOD_{p^e}` Pincer

This module proves sharp `p`-adic divisibility theorems on the Boolean cube `{0, 1}ⁿ` for systems
of multivariate polynomials over mixed prime-power rings `ZMod (p ^ e i)`, paired with unit-exact
extremal constructions and Boolean polynomial degree lower and upper bounds, strictly without
`Real` or analytic imports:

1. **Signed Boolean Ax–Katz over mixed prime powers `ZMod (p ^ e i)`:** For any prime `p` and
   polynomials `P i : MvPolynomial (Fin n) (ZMod (p ^ e i))` (`1 ≤ e i`,
   `(P i).totalDegree ≤ d i`, `p ^ (e i - 1) * d i ≤ M`, `1 ≤ M`), the alternating Boolean common
   zero sum `signedBoolZeroSum P` is divisible by
   `(p : ℤ) ^ ((n - ∑ i, (p ^ e i - 1) * d i + (p - 1) * M - 1) / ((p - 1) * M))`
   (`prime_pow_dvd_signedBoolZeroSum`), proved over the free `ℤ`-module `ℤ[ζ_p]` via Lucas carry
   indicators and Chu–Vandermonde expansion. Notice the Euler-totient denominator
   `φ(p ^ e i) * d i = (p - 1) * p ^ (e i - 1) * d i` rather than `(p ^ e i - 1) * d i`.
2. **Fleck–Weisman unit-exact congruence and block-`OR` optimality:** Specializing to linear sums
   recovers Weisman's congruence on `fleckSum (p ^ e) m c` (`prime_pow_dvd_fleckSum`), proved
   unit-exact for every `(p, e ≥ 1, m)` via a trace identity in `ℤ[T] / (Φ_{p^e}(T))`
   (`exists_fleckSum_not_prime_pow_succ_dvd`), and lifted via disjoint block-`OR` polynomials to
   certify exact valuation attainment in `prime_pow_dvd_signedBoolZeroSum` for every
   `(p, e ≥ 1, d ≥ 1, n)` (`exists_signedBoolZeroSum_exact_valuation`).
3. **Marshall–Ramage and McEliece all-character Walsh `2`-adic divisibility:** Over mixed
   `ZMod (2 ^ e i)`, every Walsh–Fourier character sum `charBoolZeroSum P S` (including the
   unsigned common-zero count at `S = ∅`) is divisible by
   `2 ^ ((n - ∑ i, (2 ^ e i - 1) * d i + M - 1) / M)` (`two_pow_dvd_charBoolZeroSum`,
   `two_pow_dvd_card_bool_common_zeros`), matched unit-exact across all `(e ≥ 1, d ≥ 1, n)` by
   disjoint block-`AND` polynomials (`exists_bool_zeros_two_pow_exact_valuation`). For binary
   Reed–Muller polynomials (`e = 1, r = 1`), this yields McEliece's weight and all-character Walsh
   divisibility (`two_pow_dvd_polyWalshSum`) with exact `± 2 ^ ((n + d - 1) / d)` attainment
   (`exists_polyWalshSum_abs_eq_two_pow`).
4. **Sharp `MOD_{p^e}` Boolean polynomial degree pincer:** Deduces the graded valuation degree law
   (`le_mul_totalDegree_of_bool_zero_iff` and its unsigned `ZMod (2 ^ e)` companion
   `le_mul_totalDegree_of_bool_zero_iff_two_pow`), unit-exact weak `OR_n` degree characterization
   over `ZMod (p ^ e)` (`exists_weak_bool_or_prime_pow_iff`; cf. strong `OR_n` degree `n` over
   arbitrary nontrivial rings in `Cslib.BitString.card_le_totalDegree_of_eval_eq_or`), and explicit
   degree lower bounds over `ZMod (p ^ e)` for threshold `THR_k`
   (`le_mul_totalDegree_of_threshold`), majority `MAJ_{2m+1}` (`le_mul_totalDegree_of_majority`,
   plus zero-log-loss linear bounds `prime_pow_le_mul_totalDegree_of_majority_odd_prime` at
   `n = p ^ a` for odd primes `p` and `two_pow_add_one_le_mul_totalDegree_of_majority` at
   `n = 2 ^ a + 1` for `p = 2`), parity `PARITY_n` over odd prime powers
   (`le_mul_totalDegree_of_parity_odd_prime`), and `MOD_3` over `ZMod (2 ^ e)`
   (`le_mul_totalDegree_of_mod_three_two_pow`).

## Main definitions

* `Cslib.NumberTheory.BooleanAxKatz.boolPoint`: embeds `Fin n → Bool` into `{0, 1}ⁿ ⊆ Rⁿ`.
* `Cslib.NumberTheory.BooleanAxKatz.evalOnBool`: evaluates a multivariate polynomial at
  `boolPoint x`.
* `Cslib.NumberTheory.BooleanAxKatz.boolCubeWeight`: Hamming weight of a Boolean vector.
* `Cslib.NumberTheory.BooleanAxKatz.signedBoolZeroSum`: alternating Boolean common-zero sum.
* `Cslib.NumberTheory.BooleanAxKatz.charBoolZeroSum`: Walsh-character Boolean common-zero sum.
* `Cslib.NumberTheory.BooleanAxKatz.polyWalshSum`: Walsh–Fourier sum of a `ZMod 2` polynomial.
* `Cslib.NumberTheory.BooleanAxKatz.fleckSum`: Fleck–Weisman alternating binomial residue sum.

## Main results

* `Cslib.NumberTheory.BooleanAxKatz.prime_pow_dvd_signedBoolZeroSum`
* `Cslib.NumberTheory.BooleanAxKatz.prime_pow_dvd_fleckSum`
* `Cslib.NumberTheory.BooleanAxKatz.exists_fleckSum_not_prime_pow_succ_dvd`
* `Cslib.NumberTheory.BooleanAxKatz.exists_signedBoolZeroSum_exact_valuation`
* `Cslib.NumberTheory.BooleanAxKatz.two_pow_dvd_charBoolZeroSum`
* `Cslib.NumberTheory.BooleanAxKatz.two_pow_dvd_card_bool_common_zeros`
* `Cslib.NumberTheory.BooleanAxKatz.exists_bool_zeros_two_pow_exact_valuation`
* `Cslib.NumberTheory.BooleanAxKatz.two_pow_dvd_polyWalshSum`
* `Cslib.NumberTheory.BooleanAxKatz.exists_polyWalshSum_abs_eq_two_pow`
* `Cslib.NumberTheory.BooleanAxKatz.le_mul_totalDegree_of_bool_zero_iff`
* `Cslib.NumberTheory.BooleanAxKatz.le_mul_totalDegree_of_bool_zero_iff_two_pow`
* `Cslib.NumberTheory.BooleanAxKatz.exists_weak_bool_or_prime_pow_iff`
* `Cslib.NumberTheory.BooleanAxKatz.le_mul_totalDegree_of_threshold`
* `Cslib.NumberTheory.BooleanAxKatz.le_mul_totalDegree_of_majority`
* `Cslib.NumberTheory.BooleanAxKatz.prime_pow_le_mul_totalDegree_of_majority_odd_prime`
* `Cslib.NumberTheory.BooleanAxKatz.two_pow_add_one_le_mul_totalDegree_of_majority`
* `Cslib.NumberTheory.BooleanAxKatz.le_mul_totalDegree_of_parity_odd_prime`
* `Cslib.NumberTheory.BooleanAxKatz.le_mul_totalDegree_of_mod_three_two_pow`

## References

* A. Fleck, *Sitzungsber. Berliner Math. Ges.* **13** (1913), 2–6 (see L. E. Dickson, *History of
  the Theory of Numbers*, Vol. I, p. 274; Z.-W. Sun and D. Wan, 2007).
* C. S. Weisman, *Some congruences for binomial coefficients*, *Michigan Math. J.* **24**(2) (1977),
  141–151.
* Z.-W. Sun and D. Wan, *On Fleck quotients*, *Acta Arith.* **127**(4) (2007), 337–363
  (DOI `10.4064/aa127-4-3`).
* M. Marshall and G. Ramage, *Zeros of polynomials over finite principal ideal rings*, *Proc. Amer.
  Math. Soc.* **49** (1975), 35–38.
* R. J. McEliece, *Weight congruences for `p`-ary cyclic codes*, *Discrete Math.* **3** (1972),
  177–192.
* S.-C. Tsai, *Lower bounds on representing Boolean functions as polynomials in `ℤ_m`*, *SIAM J.
  Discrete Math.* **9**(1) (1996), 55–62 (DOI `10.1137/S0895480193251763`).
* F. Green, *A complex-number Fourier technique for lower bounds on the `MOD_m`-degree*, *Comput.
  Complexity* **9** (2000), 16–38.
-/

assert_not_exists Real

public section

namespace Cslib.NumberTheory.BooleanAxKatz

open Finset MvPolynomial

/-! ### Boolean evaluation, Hamming weight, and signed / character zero sums -/

/-- Embeds a Boolean vector `x : Fin n → Bool` into `{0, 1}ⁿ ⊆ Rⁿ`. -/
@[expose] def boolPoint {R : Type*} [Zero R] [One R] {n : ℕ} (x : Fin n → Bool) : Fin n → R :=
  fun v => if x v then 1 else 0

/-- Evaluates `P : MvPolynomial (Fin n) R` at the `{0, 1}`-point corresponding to `x`. -/
@[expose] noncomputable def evalOnBool {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (x : Fin n → Bool) : R :=
  eval (boolPoint x) P

/-- Hamming weight `#{v : Fin n | x v = true}` of a Boolean vector `x`. -/
@[expose] def boolCubeWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (univ.filter fun v : Fin n => x v = true).card

/-- Alternating Boolean common-zero sum `∑ x, (-1) ^ wt(x) * 1[∀ i, P i x = 0]` in `ℤ`. -/
@[expose] noncomputable def signedBoolZeroSum {n r : ℕ} {m : Fin r → ℕ}
    (P : ∀ i : Fin r, MvPolynomial (Fin n) (ZMod (m i))) : ℤ :=
  ∑ x : Fin n → Bool,
    (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) *
      (if ∀ i : Fin r, evalOnBool (P i) x = 0 then 1 else 0)

/-- Walsh-character Boolean common-zero sum `∑ x, (-1) ^ #(S ∩ x) * 1[∀ i, P i x = 0]` in `ℤ`. -/
@[expose] noncomputable def charBoolZeroSum {n r : ℕ} {m : Fin r → ℕ}
    (P : ∀ i : Fin r, MvPolynomial (Fin n) (ZMod (m i))) (S : Finset (Fin n)) : ℤ :=
  ∑ x : Fin n → Bool,
    (if (S.filter fun v => x v = true).card % 2 = 0 then (1 : ℤ) else -1) *
      (if ∀ i : Fin r, evalOnBool (P i) x = 0 then 1 else 0)

/-- Walsh–Fourier sum `∑ x : Fin n → Bool, (-1) ^ (P(x) + #(S ∩ x))` of a `ZMod 2` polynomial. -/
@[expose] noncomputable def polyWalshSum {n : ℕ}
    (P : MvPolynomial (Fin n) (ZMod 2)) (S : Finset (Fin n)) : ℤ :=
  ∑ x : Fin n → Bool,
    if decide (evalOnBool P x ≠ 0) != decide ((S.filter fun v => x v = true).card % 2 = 1) then
      (-1 : ℤ)
    else 1

/-- The Fleck–Weisman alternating binomial sum `∑_{w ≤ m, w ≡ c (mod q)} (-1) ^ w * C(m, w)`. -/
@[expose] def fleckSum (q m c : ℕ) : ℤ :=
  ∑ w ∈ (range (m + 1)).filter (fun w => w % q = c % q),
    (if w % 2 = 0 then (1 : ℤ) else -1) * (m.choose w : ℤ)

/-! ### Private Section 1: Boolean monomials and Lucas prime-power carry reduction -/

private def boolMonom {n : ℕ} (A : Finset (Fin n)) (x : Fin n → Bool) : ℕ :=
  if ∀ v ∈ A, x v = true then 1 else 0

private theorem boolMonom_empty {n : ℕ} (x : Fin n → Bool) : boolMonom ∅ x = 1 := by
  simp [boolMonom]

private theorem boolMonom_mul {n : ℕ} (A B : Finset (Fin n)) (x : Fin n → Bool) :
    boolMonom A x * boolMonom B x = boolMonom (A ∪ B) x := by
  unfold boolMonom
  by_cases hA : ∀ v ∈ A, x v = true
  · by_cases hB : ∀ v ∈ B, x v = true
    · have hAB : ∀ v ∈ A ∪ B, x v = true := fun v hv =>
        (mem_union.mp hv).elim (hA v) (hB v)
      rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left hAB, mul_one]
    · have hAB : ¬ ∀ v ∈ A ∪ B, x v = true := fun h =>
        hB fun v hv => h v (mem_union_right A hv)
      rw [ite_eq_left hA, ite_eq_right hB, ite_eq_right hAB, mul_zero]
  · have hAB : ¬ ∀ v ∈ A ∪ B, x v = true := fun h =>
      hA fun v hv => h v (mem_union_left B hv)
    rw [ite_eq_right hA, ite_eq_right hAB, zero_mul]

private theorem prod_boolMonom {α : Type*} {n : ℕ} (s : Finset α) (f : α → Finset (Fin n))
    (x : Fin n → Bool) :
    ∏ a ∈ s, boolMonom (f a) x = boolMonom (s.biUnion f) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boolMonom_empty]
  | insert a s ha ih =>
    rw [prod_insert ha, biUnion_insert, ih, boolMonom_mul]

private theorem prod_boolMonom_cast {α R : Type*} [CommSemiring R] {n : ℕ}
    (s : Finset α) (f : α → Finset (Fin n)) (x : Fin n → Bool) :
    ∏ a ∈ s, (boolMonom (f a) x : R) = (boolMonom (s.biUnion f) x : R) := by
  rw [← Nat.cast_prod, prod_boolMonom]

private theorem boolMonom_eq_zero_or_one {n : ℕ} (A : Finset (Fin n)) (x : Fin n → Bool) :
    boolMonom A x = 0 ∨ boolMonom A x = 1 := by
  unfold boolMonom
  split_ifs <;> simp

private theorem evalOnBool_monomial {R : Type*} [CommSemiring R] {n : ℕ}
    (m : Fin n →₀ ℕ) (a : R) (x : Fin n → Bool) :
    evalOnBool (monomial m a) x = a * (boolMonom m.support x : R) := by
  simp only [evalOnBool, eval_monomial, Finsupp.prod]
  congr 1
  have hpow : ∀ v ∈ m.support, (boolPoint (R := R) x v) ^ m v = if x v = true then 1 else 0 := by
    intro v hv
    have hm : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
    simp only [boolPoint]
    cases hx : x v <;> simp [zero_pow hm]
  rw [prod_congr rfl hpow]
  by_cases h : ∀ v ∈ m.support, x v = true
  · rw [boolMonom, ite_eq_left h, Nat.cast_one]
    exact prod_eq_one fun v hv => ite_eq_left (h v hv)
  · simp only [boolMonom, h, ↓reduceIte, Nat.cast_zero]
    push Not at h
    obtain ⟨v, hv, hxv⟩ := h
    exact prod_eq_zero hv (by simp [hxv])

private theorem evalOnBool_eq_natCast_boolMonom_sum {q n d : ℕ} [NeZero q]
    (P : MvPolynomial (Fin n) (ZMod q)) (hdeg : P.totalDegree ≤ d) :
    ∃ (c₀ : ℕ) (supp : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℕ),
      (∀ A ∈ supp, A.card ≤ d) ∧
      ∀ x : Fin n → Bool,
        evalOnBool P x = ((c₀ + ∑ A ∈ supp, c A * boolMonom A x : ℕ) : ZMod q) := by
  classical
  let img := P.support.image Finsupp.support
  let supp := img.erase ∅
  let c : Finset (Fin n) → ℕ := fun A =>
    ∑ m ∈ P.support.filter (fun m => m.support = A), (P.coeff m).val
  refine ⟨c ∅, supp, c, ?_, ?_⟩
  · intro A hA
    have hA' : A ∈ img := mem_of_mem_erase hA
    rw [mem_image] at hA'
    obtain ⟨m, hm, rfl⟩ := hA'
    have h1 : m.support.card ≤ m.sum (fun _ k => k) := by
      rw [Finsupp.sum]
      calc m.support.card = ∑ _ ∈ m.support, 1 := by simp
        _ ≤ ∑ v ∈ m.support, m v := sum_le_sum fun v hv =>
            Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    exact h1.trans ((MvPolynomial.le_totalDegree hm).trans hdeg)
  · intro x
    have hev : evalOnBool P x =
        ∑ m ∈ P.support, P.coeff m * (boolMonom m.support x : ZMod q) := by
      conv_lhs => rw [P.as_sum]
      simp only [evalOnBool, map_sum]
      refine sum_congr rfl fun m _ => ?_
      exact evalOnBool_monomial m (P.coeff m) x
    rw [hev]
    have hfib : ∑ m ∈ P.support, P.coeff m * (boolMonom m.support x : ZMod q) =
        ∑ A ∈ img, ∑ m ∈ P.support.filter (fun m => m.support = A),
          P.coeff m * (boolMonom m.support x : ZMod q) := by
      symm
      exact sum_fiberwise_of_maps_to (fun m hm => mem_image_of_mem Finsupp.support hm) _
    rw [hfib]
    have hinner : ∀ A ∈ img,
        ∑ m ∈ P.support.filter (fun m => m.support = A),
          P.coeff m * (boolMonom m.support x : ZMod q) =
        ((c A * boolMonom A x : ℕ) : ZMod q) := by
      intro A _
      have hsub : ∀ m ∈ P.support.filter (fun m => m.support = A),
          P.coeff m * (boolMonom m.support x : ZMod q) =
          ((P.coeff m).val : ZMod q) * (boolMonom A x : ZMod q) := by
        intro m hm
        rw [(mem_filter.mp hm).right, ZMod.natCast_zmod_val]
      rw [sum_congr rfl hsub, ← sum_mul, Nat.cast_mul, ← Nat.cast_sum]
    rw [sum_congr rfl hinner]
    by_cases h0 : ∅ ∈ img
    · rw [← insert_erase h0, sum_insert (notMem_erase ∅ img)]
      simp only [boolMonom_empty, mul_one, Nat.cast_add, Nat.cast_sum, supp]
    · have hc0 : c ∅ = 0 := by
        have hemp : P.support.filter (fun m => m.support = ∅) = ∅ := by
          rw [filter_eq_empty_iff]
          intro m hm hsupp
          exact h0 (mem_image.mpr ⟨m, hm, hsupp⟩)
        simp only [c, hemp, sum_empty]
      have hsupp_eq : supp = img := erase_eq_of_notMem h0
      simp only [hc0, zero_add, Nat.cast_sum, hsupp_eq]

private theorem choose_mul_boolMonom {n : ℕ} (a s : ℕ) (hs : 1 ≤ s)
    (A : Finset (Fin n)) (x : Fin n → Bool) :
    (a * boolMonom A x).choose s = a.choose s * boolMonom A x := by
  rcases boolMonom_eq_zero_or_one A x with h | h
  · rw [h, mul_zero, mul_zero]
    cases s with
    | zero => omega
    | succ s' => exact Nat.choose_zero_succ s'
  · rw [h, mul_one, mul_one]

private theorem exists_choose_boolMonom_sum {n d : ℕ} (c₀ : ℕ)
    (supp : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℕ)
    (hcard : ∀ A ∈ supp, A.card ≤ d) :
    ∀ K : ℕ, ∃ b : Finset (Fin n) → ℕ,
      (∀ B : Finset (Fin n), b B ≠ 0 → B.card ≤ K * d) ∧
      ∀ x : Fin n → Bool,
        (c₀ + ∑ A ∈ supp, c A * boolMonom A x).choose K =
          ∑ B : Finset (Fin n), b B * boolMonom B x := by
  classical
  induction supp using Finset.induction_on with
  | empty =>
    intro K
    refine ⟨fun B => if B = ∅ then c₀.choose K else 0, ?_, ?_⟩
    · intro B hB
      have hBeq : B = ∅ := by
        by_contra hne
        simp [hne] at hB
      subst hBeq
      simp
    · intro x
      simp [boolMonom_empty]
  | insert A supp hA ih =>
    have hcard_supp : ∀ A' ∈ supp, A'.card ≤ d := fun A' hA' =>
      hcard A' (mem_insert_of_mem hA')
    have hA_card : A.card ≤ d := hcard A (mem_insert_self A supp)
    have hIH := ih hcard_supp
    choose b hb_deg hb_eq using hIH
    intro K
    let posAnti := (Finset.antidiagonal K).filter (fun p => 1 ≤ p.snd)
    let b' : Finset (Fin n) → ℕ := fun B' =>
      b K B' + ∑ p ∈ posAnti,
        ∑ B ∈ univ.filter (fun B : Finset (Fin n) => B ∪ A = B'),
          b p.fst B * (c A).choose p.snd
    refine ⟨b', ?_, ?_⟩
    · intro B' hB'
      by_cases h1 : b K B' ≠ 0
      · exact hb_deg K B' h1
      · push Not at h1
        simp only [b', h1, zero_add] at hB'
        obtain ⟨p, hp, hsum⟩ := exists_ne_zero_of_sum_ne_zero hB'
        obtain ⟨B, hB, hterm⟩ := exists_ne_zero_of_sum_ne_zero hsum
        have hp_anti : p.fst + p.snd = K :=
          Finset.mem_antidiagonal.mp (mem_filter.mp hp).left
        have hp_pos : 1 ≤ p.snd := (mem_filter.mp hp).right
        have hBuA : B ∪ A = B' := (mem_filter.mp hB).right
        have hbne : b p.fst B ≠ 0 := left_ne_zero_of_mul hterm
        have hBdeg : B.card ≤ p.fst * d := hb_deg p.fst B hbne
        calc B'.card = (B ∪ A).card := by rw [hBuA]
          _ ≤ B.card + A.card := card_union_le B A
          _ ≤ p.fst * d + d := Nat.add_le_add hBdeg hA_card
          _ = (p.fst + 1) * d := by ring
          _ ≤ (p.fst + p.snd) * d := Nat.mul_le_mul_right d (by omega)
          _ = K * d := by rw [hp_anti]
    · intro x
      rw [sum_insert hA, show c₀ + (c A * boolMonom A x + ∑ A' ∈ supp, c A' * boolMonom A' x) =
        (c₀ + ∑ A' ∈ supp, c A' * boolMonom A' x) + c A * boolMonom A x by ring]
      rw [Nat.add_choose_eq]
      have hsplit : Finset.antidiagonal K = insert (K, 0) posAnti := by
        ext ⟨u, v⟩
        simp only [posAnti, mem_insert, mem_filter, Finset.mem_antidiagonal, Prod.mk.injEq]
        omega
      have hnotmem : (K, 0) ∉ posAnti := by
        simp [posAnti]
      rw [hsplit, sum_insert hnotmem, Nat.choose_zero_right, mul_one, hb_eq K x]
      have hpos_eq :
          ∑ p ∈ posAnti, (c₀ + ∑ A' ∈ supp, c A' * boolMonom A' x).choose p.fst *
            (c A * boolMonom A x).choose p.snd =
          ∑ B' : Finset (Fin n),
            (∑ p ∈ posAnti,
              ∑ B ∈ univ.filter (fun B : Finset (Fin n) => B ∪ A = B'),
                b p.fst B * (c A).choose p.snd) * boolMonom B' x := by
        have hterm : ∀ p ∈ posAnti,
            (c₀ + ∑ A' ∈ supp, c A' * boolMonom A' x).choose p.fst *
              (c A * boolMonom A x).choose p.snd =
            ∑ B' : Finset (Fin n),
              (∑ B ∈ univ.filter (fun B : Finset (Fin n) => B ∪ A = B'),
                b p.fst B * (c A).choose p.snd) * boolMonom B' x := by
          intro p hp
          have hp_pos : 1 ≤ p.snd := (mem_filter.mp hp).right
          rw [hb_eq p.fst x, choose_mul_boolMonom (c A) p.snd hp_pos A x, sum_mul]
          have hmul : ∀ B : Finset (Fin n),
              b p.fst B * boolMonom B x * ((c A).choose p.snd * boolMonom A x) =
              (b p.fst B * (c A).choose p.snd) * boolMonom (B ∪ A) x := by
            intro B
            rw [← boolMonom_mul B A x]
            ring
          simp_rw [hmul]
          rw [← sum_fiberwise (g := fun B : Finset (Fin n) => B ∪ A) univ]
          refine sum_congr rfl fun B' _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun B hB => ?_
          rw [(mem_filter.mp hB).right]
        rw [sum_congr rfl hterm, sum_comm]
        refine sum_congr rfl fun B' _ => ?_
        rw [sum_mul]
      rw [hpos_eq, ← sum_add_distrib]
      refine sum_congr rfl fun B' _ => ?_
      simp only [b', add_mul]

private theorem lucas_prime_pow_zero_iff {p n e d : ℕ} [hp : Fact p.Prime]
    (P : MvPolynomial (Fin n) (ZMod (p ^ e))) (hdeg : P.totalDegree ≤ d) :
    ∃ (b₀ : Fin e → ℕ) (supp : Fin e → Finset (Finset (Fin n)))
      (b : Fin e → Finset (Fin n) → ℕ),
      (∀ k : Fin e, ∀ B ∈ supp k, B.Nonempty ∧ B.card ≤ p ^ k.val * d) ∧
      ∀ x : Fin n → Bool,
        evalOnBool P x = 0 ↔
          ∀ k : Fin e, p ∣ b₀ k + ∑ B ∈ supp k, b k B * boolMonom B x := by
  classical
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.out.ne_zero⟩
  obtain ⟨c₀, supp₀, c, hcard₀, hev⟩ := evalOnBool_eq_natCast_boolMonom_sum P hdeg
  have hchoose := exists_choose_boolMonom_sum c₀ supp₀ c hcard₀
  choose b_all hb_deg hb_eq using hchoose
  refine ⟨fun k => b_all (p ^ k.val) ∅,
    fun k => (univ.erase ∅).filter (fun B => b_all (p ^ k.val) B ≠ 0),
    fun k => b_all (p ^ k.val), ?_, ?_⟩
  · intro k B hB
    have hmem := mem_filter.mp hB
    refine ⟨ne_empty_iff_nonempty.mp (ne_of_mem_erase hmem.left), hb_deg (p ^ k.val) B hmem.right⟩
  · intro x
    have hsplit : ∀ k : ℕ, ∑ B : Finset (Fin n), b_all k B * boolMonom B x =
        b_all k ∅ +
          ∑ B ∈ (univ.erase ∅).filter (fun B => b_all k B ≠ 0),
            b_all k B * boolMonom B x := by
      intro k
      conv_lhs => rw [← insert_erase (mem_univ (∅ : Finset (Fin n)))]
      rw [sum_insert (notMem_erase _ _), boolMonom_empty, mul_one]
      congr 1
      symm
      exact sum_filter_of_ne (s := univ.erase ∅) (f := fun B => b_all k B * boolMonom B x)
        (fun B _ hne => left_ne_zero_of_mul hne)
    rw [hev x, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_iff_forall_dvd_choose hp.out e]
    constructor
    · intro h k
      have hk := h k.val k.isLt
      rw [hb_eq (p ^ k.val) x, hsplit (p ^ k.val)] at hk
      exact hk
    · intro h k hk
      rw [hb_eq (p ^ k) x, hsplit (p ^ k)]
      exact h ⟨k, hk⟩

/-! ### Private Section 2: Cyclotomic quotient ring `ℤ[T] / (Φ_{p^e}(T))` -/

private noncomputable def cycPowPoly (p q : ℕ) : Polynomial ℤ :=
  ∑ j ∈ range p, Polynomial.X ^ (j * q)

private abbrev CycPow (p q : ℕ) :=
  Polynomial ℤ ⧸ Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ))

private noncomputable def cycZeta (p q : ℕ) : CycPow p q :=
  Ideal.Quotient.mk _ Polynomial.X

private theorem coeff_cycPowPoly (p q m : ℕ) (hq : 1 ≤ q) :
    (cycPowPoly p q).coeff m = if m % q = 0 ∧ m / q < p then 1 else 0 := by
  simp only [cycPowPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  have hiff : ∀ j : ℕ, m = j * q ↔ m % q = 0 ∧ j = m / q := by
    intro j
    constructor
    · rintro rfl
      refine ⟨Nat.mul_mod_left j q, (Nat.mul_div_left j (by omega)).symm⟩
    · rintro ⟨hmod, rfl⟩
      exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
  by_cases hcond : m % q = 0 ∧ m / q < p
  · rw [ite_eq_left hcond]
    rw [sum_eq_single (m / q)]
    · rw [ite_eq_left ((hiff (m / q)).mpr ⟨hcond.left, rfl⟩)]
    · intro j _ hne
      rw [ite_eq_right]
      intro hm
      exact hne ((hiff j).mp hm).right
    · intro hnot
      exact absurd (mem_range.mpr hcond.right) hnot
  · rw [ite_eq_right hcond]
    refine sum_eq_zero fun j hj => ?_
    rw [ite_eq_right]
    intro hm
    have ⟨hmod, hjeq⟩ := (hiff j).mp hm
    exact hcond ⟨hmod, hjeq ▸ mem_range.mp hj⟩

private theorem natDegree_cycPowPoly (p q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q) :
    (cycPowPoly p q).natDegree = (p - 1) * q := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [coeff_cycPowPoly p q m hq, ite_eq_right]
    rintro ⟨hmod, hlt⟩
    have hle : (p - 1) * q < m := hm
    have hmul : m / q * q = m := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
    have hqle : m / q ≤ p - 1 := by omega
    nlinarith
  · rw [coeff_cycPowPoly p q ((p - 1) * q) hq, ite_eq_left]
    · norm_num
    · refine ⟨Nat.mul_mod_left (p - 1) q, ?_⟩
      rw [Nat.mul_div_left (p - 1) (by omega)]
      omega

private theorem monic_cycPowPoly (p q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q) :
    (cycPowPoly p q).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_cycPowPoly p q hp hq,
    coeff_cycPowPoly p q ((p - 1) * q) hq, ite_eq_left]
  refine ⟨Nat.mul_mod_left (p - 1) q, ?_⟩
  rw [Nat.mul_div_left (p - 1) (by omega)]
  omega

private theorem eval_one_cycPowPoly (p q : ℕ) :
    (cycPowPoly p q).eval 1 = (p : ℤ) := by
  simp [cycPowPoly, Polynomial.eval_finsetSum]

private theorem cycZeta_sum_eq_zero (p q : ℕ) :
    ∑ j ∈ range p, cycZeta p q ^ (j * q) = 0 := by
  have hmk : Ideal.Quotient.mk (Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ)))
      (∑ j ∈ range p, Polynomial.X ^ (j * q)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_sum] at hmk
  simpa only [map_pow, cycZeta] using hmk

private theorem cycZeta_pow_mul_eq_one (p q : ℕ) :
    cycZeta p q ^ (p * q) = 1 := by
  have h1 : (cycZeta p q ^ q - 1) * ∑ j ∈ range p, (cycZeta p q ^ q) ^ j =
      (cycZeta p q ^ q) ^ p - 1 := by
    rw [mul_comm]
    exact geom_sum_mul (cycZeta p q ^ q) p
  have hsum : ∑ j ∈ range p, (cycZeta p q ^ q) ^ j = 0 := by
    simpa only [← pow_mul, mul_comm q] using cycZeta_sum_eq_zero p q
  rw [hsum, mul_zero, ← pow_mul, mul_comm q p] at h1
  exact sub_eq_zero.mp h1.symm

private noncomputable def cycToPoly (p q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q) :
    CycPow p q →+ Polynomial ℤ :=
  QuotientAddGroup.lift (Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ))).toAddSubgroup
    { toFun := fun f => f %ₘ cycPowPoly p q
      map_zero' := Polynomial.zero_modByMonic _
      map_add' := fun f g => Polynomial.add_modByMonic f g }
    (fun _ hf =>
      (Polynomial.modByMonic_eq_zero_iff_dvd (monic_cycPowPoly p q hp hq)).mpr
        (Ideal.mem_span_singleton.mp hf))

private theorem cycToPoly_mk (p q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q) (f : Polynomial ℤ) :
    cycToPoly p q hp hq (Ideal.Quotient.mk _ f) = f %ₘ cycPowPoly p q :=
  rfl

private theorem cycToPoly_eq_zero_iff (p q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q) (x : CycPow p q) :
    cycToPoly p q hp hq x = 0 ↔ x = 0 := by
  refine Quotient.inductionOn x fun f => ?_
  change f %ₘ cycPowPoly p q = 0 ↔
    Ideal.Quotient.mk (Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ))) f = 0
  rw [Polynomial.modByMonic_eq_zero_iff_dvd (monic_cycPowPoly p q hp hq),
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private theorem cycToPoly_mk_self (p q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q) (x : CycPow p q) :
    Ideal.Quotient.mk _ (cycToPoly p q hp hq x) = x := by
  refine Quotient.inductionOn x fun f => ?_
  change Ideal.Quotient.mk (Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ)))
      (f %ₘ cycPowPoly p q) = Ideal.Quotient.mk _ f
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact Polynomial.dvd_modByMonic_sub f (cycPowPoly p q)

private theorem cycToPoly_natDegree_lt (p q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q) (x : CycPow p q) :
    cycToPoly p q hp hq x = 0 ∨ (cycToPoly p q hp hq x).natDegree < (p - 1) * q := by
  refine Quotient.inductionOn x fun g => ?_
  change g %ₘ cycPowPoly p q = 0 ∨ (g %ₘ cycPowPoly p q).natDegree < (p - 1) * q
  by_cases hg0 : g %ₘ cycPowPoly p q = 0
  · exact Or.inl hg0
  · refine Or.inr ?_
    have hmon := monic_cycPowPoly p q hp hq
    have hphi := natDegree_cycPowPoly p q hp hq
    have hne1 : cycPowPoly p q ≠ 1 := by
      intro h1
      have hdeg := congr_arg Polynomial.natDegree h1
      rw [hphi, Polynomial.natDegree_one] at hdeg
      have hpos : 0 < (p - 1) * q := Nat.mul_pos (by omega) hq
      omega
    rw [← hphi]
    exact Polynomial.natDegree_modByMonic_lt g hmon hne1

private theorem cycPow_intCast_mul_eq_zero (p q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q)
    {m : ℤ} (hm : m ≠ 0) {x : CycPow p q} (hx : (m : CycPow p q) * x = 0) :
    x = 0 := by
  have hsmul : m • x = 0 := by simpa only [zsmul_eq_mul] using hx
  have hpoly : m • cycToPoly p q hp hq x = 0 := by
    rw [← map_zsmul, hsmul, map_zero]
  have hz : cycToPoly p q hp hq x = 0 := by
    ext k
    have hk := congr_arg (fun g : Polynomial ℤ => g.coeff k) hpoly
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_zero] at hk
    exact (mul_eq_zero.mp hk).resolve_left hm
  exact (cycToPoly_eq_zero_iff p q hp hq x).mp hz

private theorem cycPow_intCast_inj (p q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q) {a b : ℤ}
    (h : (a : CycPow p q) = (b : CycPow p q)) : a = b := by
  have h0 : ((a - b : ℤ) : CycPow p q) = 0 := by rw [Int.cast_sub, h, sub_self]
  have hpoly : cycToPoly p q hp hq (Ideal.Quotient.mk _ (Polynomial.C (a - b))) = 0 := by
    change cycToPoly p q hp hq ((a - b : ℤ) : CycPow p q) = 0
    rw [h0, map_zero]
  rw [cycToPoly_mk] at hpoly
  have hlt : (Polynomial.C (a - b)).degree < (cycPowPoly p q).degree := by
    have hdeg : (cycPowPoly p q).natDegree = (p - 1) * q := natDegree_cycPowPoly p q hp hq
    have hpos : 0 < (cycPowPoly p q).natDegree := by rw [hdeg]; exact Nat.mul_pos (by omega) hq
    have hne : cycPowPoly p q ≠ 0 := (monic_cycPowPoly p q hp hq).ne_zero
    rw [Polynomial.degree_eq_natDegree hne]
    exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hpos)
  rw [(Polynomial.modByMonic_eq_self_iff (monic_cycPowPoly p q hp hq)).mpr hlt] at hpoly
  exact sub_eq_zero.mp (Polynomial.C_eq_zero.mp hpoly)

private theorem mul_one_sub_X_eq_zero_of_natDegree_lt {p r : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r)
    {g k : Polynomial ℤ} (hg : g = 0 ∨ g.natDegree < (p - 1) * r)
    (heq : (1 - Polynomial.X) * g = cycPowPoly p r * k) : g = 0 := by
  rcases hg with rfl | hdeg
  · rfl
  · by_cases hk : k = 0
    · rw [hk, mul_zero] at heq
      have hne : (1 - Polynomial.X : Polynomial ℤ) ≠ 0 := by
        intro h0
        have := congr_arg (fun f : Polynomial ℤ => f.coeff 0) h0
        simp at this
      exact (mul_eq_zero.mp heq).resolve_left hne
    · by_cases hg0 : g = 0
      · exact hg0
      · have hmon : (cycPowPoly p r).Monic := monic_cycPowPoly p r hp hr
        have hdeg_phi : (cycPowPoly p r).natDegree = (p - 1) * r :=
          natDegree_cycPowPoly p r hp hr
        have hdeg_lhs : ((1 - Polynomial.X) * g).natDegree ≤ 1 + g.natDegree := by
          have h1x : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by
            refine (Polynomial.natDegree_sub_le_iff_left (by simp)).mpr ?_
            simp
          exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right h1x g.natDegree)
        have hdeg_rhs : (cycPowPoly p r * k).natDegree = (p - 1) * r + k.natDegree := by
          rw [hmon.natDegree_mul' hk, hdeg_phi]
        have heq_deg : ((1 - Polynomial.X) * g).natDegree = (p - 1) * r + k.natDegree := by
          rw [heq, hdeg_rhs]
        have hk0 : k.natDegree = 0 := by omega
        have hkC : k = Polynomial.C (k.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hk0
        have hev := congr_arg (Polynomial.eval 1) heq
        rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
          sub_self, zero_mul, Polynomial.eval_mul, eval_one_cycPowPoly, hkC, Polynomial.eval_C]
          at hev
        have hc0 : k.coeff 0 = 0 := by
          have hpne : (p : ℤ) ≠ 0 := by omega
          exact (mul_eq_zero.mp hev.symm).resolve_left hpne
        rw [hkC, hc0, map_zero] at hk
        exact absurd rfl hk

private theorem mul_one_sub_X_pow_eq_zero_of_natDegree_lt {p d r : ℕ}
    (hp : 2 ≤ p) (hd : 1 ≤ d) (hr : 1 ≤ r)
    {f h : Polynomial ℤ} (hf : f = 0 ∨ f.natDegree < (p - 1) * (d * r))
    (heq : (1 - Polynomial.X ^ d) * f = cycPowPoly p (d * r) * h) : f = 0 := by
  rcases hf with rfl | hdeg
  · rfl
  · suffices hcoeff : ∀ N : ℕ, f.coeff N = 0 by
      ext N; exact hcoeff N
    have hslice : ∀ t < d, ∀ m : ℕ, f.coeff (m * d + t) = 0 := by
      intro t ht
      let sl : Polynomial ℤ → Polynomial ℤ := fun F =>
        ∑ k ∈ range (F.natDegree / d + 1), Polynomial.C (F.coeff (k * d + t)) * Polynomial.X ^ k
      have hsl_coeff : ∀ (F : Polynomial ℤ) (m : ℕ), (sl F).coeff m = F.coeff (m * d + t) := by
        intro F m
        simp only [sl, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero]
        by_cases hm : m < F.natDegree / d + 1
        · rw [sum_eq_single m]
          · simp
          · intro k _ hne; rw [ite_eq_right (Ne.symm hne)]
          · intro hnot; exact absurd (mem_range.mpr hm) hnot
        · rw [sum_eq_zero fun k hk => ite_eq_right (by
            have := mem_range.mp hk; omega)]
          symm
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hdiv := Nat.div_add_mod F.natDegree d
          have hmod : F.natDegree % d < d := Nat.mod_lt F.natDegree (by omega)
          have hle : F.natDegree / d + 1 ≤ m := Nat.le_of_not_lt hm
          have hmul : (F.natDegree / d + 1) * d ≤ m * d := Nat.mul_le_mul_right d hle
          have hcomm : d * (F.natDegree / d) = F.natDegree / d * d := mul_comm _ _
          have hlt_md : F.natDegree < m * d := by nlinarith
          omega
      have hrel : (1 - Polynomial.X) * sl f = cycPowPoly p r * sl h := by
        ext m
        have hlhs : ((1 - Polynomial.X) * sl f).coeff m =
            ((1 - Polynomial.X ^ d) * f).coeff (m * d + t) := by
          rw [sub_mul, one_mul, sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_sub,
            hsl_coeff f m]
          cases m with
          | zero =>
            simp only [zero_mul, zero_add, Polynomial.coeff_X_mul_zero]
            rw [Polynomial.coeff_X_pow_mul', ite_eq_right (not_le.mpr ht)]
          | succ m =>
            rw [Polynomial.coeff_X_mul, hsl_coeff f m, Polynomial.coeff_X_pow_mul']
            have hge : d ≤ (m + 1) * d + t := by nlinarith
            rw [ite_eq_left hge]
            congr 2
            have : (m + 1) * d = m * d + d := by ring
            omega
        have hrhs : (cycPowPoly p r * sl h).coeff m =
            (cycPowPoly p (d * r) * h).coeff (m * d + t) := by
          simp only [cycPowPoly, sum_mul, Polynomial.finsetSum_coeff]
          refine sum_congr rfl fun j _ => ?_
          rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
          have hiff : j * r ≤ m ↔ j * (d * r) ≤ m * d + t := by
            constructor
            · intro hle
              have : j * (d * r) = (j * r) * d := by ring
              nlinarith
            · intro hle
              by_contra hlt
              push Not at hlt
              have : (m + 1) * d ≤ (j * r) * d := Nat.mul_le_mul_right d hlt
              have : j * (d * r) = (j * r) * d := by ring
              nlinarith
          by_cases hj : j * r ≤ m
          · rw [ite_eq_left hj, ite_eq_left (hiff.mp hj), hsl_coeff h (m - j * r)]
            congr 1
            have hmul1 : j * (d * r) = j * r * d := by ring
            have hmul2 : j * r * d ≤ m * d := Nat.mul_le_mul_right d hj
            have hsub : (m - j * r) * d = m * d - j * r * d := Nat.sub_mul m (j * r) d
            omega
          · rw [ite_eq_right hj, ite_eq_right (mt hiff.mpr hj)]
        rw [hlhs, hrhs, heq]
      have hsl_deg : sl f = 0 ∨ (sl f).natDegree < (p - 1) * r := by
        by_cases h0 : sl f = 0
        · exact Or.inl h0
        · refine Or.inr ?_
          by_contra hge
          push Not at hge
          have hnz : (sl f).coeff (sl f).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h0
          rw [hsl_coeff f (sl f).natDegree] at hnz
          have hgt : f.natDegree < (sl f).natDegree * d + t := by
            have : (p - 1) * (d * r) = ((p - 1) * r) * d := by ring
            nlinarith
          exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt hgt)
      have hzero := mul_one_sub_X_eq_zero_of_natDegree_lt hp hr hsl_deg hrel
      intro m
      rw [← hsl_coeff f m, hzero, Polynomial.coeff_zero]
    intro N
    have hN : N / d * d + N % d = N := Nat.div_add_mod' N d
    rw [← hN]
    exact hslice (N % d) (Nat.mod_lt N (by omega)) (N / d)

private theorem one_sub_cycZeta_pow_mul_eq_zero {p d q : ℕ}
    (hp : 2 ≤ p) (hd : 1 ≤ d) (hq : 1 ≤ q) (hdq : d ∣ q) {x : CycPow p q}
    (hx : (1 - cycZeta p q ^ d) * x = 0) : x = 0 := by
  let r := q / d
  have hr : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hq hdq) hd
  have hqeq : q = d * r := (Nat.mul_div_cancel' hdq).symm
  let f := cycToPoly p q hp hq x
  have hmk : Ideal.Quotient.mk (Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ))) f = x :=
    cycToPoly_mk_self p q hp hq x
  have hzero : Ideal.Quotient.mk (Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ)))
      ((1 - Polynomial.X ^ d) * f) = 0 := by
    simpa only [map_mul, map_sub, map_one, map_pow, cycZeta, hmk] using hx
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
  have hf_deg : f = 0 ∨ f.natDegree < (p - 1) * (d * r) := by
    rw [← hqeq]
    exact cycToPoly_natDegree_lt p q hp hq x
  have hh' : (1 - Polynomial.X ^ d) * f = cycPowPoly p (d * r) * h := by
    rwa [← hqeq]
  have hf0 := mul_one_sub_X_pow_eq_zero_of_natDegree_lt hp hd hr hf_deg hh'
  exact (cycToPoly_eq_zero_iff p q hp hq x).mp hf0

private theorem cycZeta_pow_sum_eq_zero {p e s : ℕ} [hp : Fact p.Prime] (hs : s < e) :
    ∑ r ∈ range (p ^ (e - s)), cycZeta p (p ^ (e - 1)) ^ (p ^ s * r) = 0 := by
  have hsplit : p ^ (e - s) = p ^ (e - 1 - s) * p := by
    rw [← pow_succ, show e - 1 - s + 1 = e - s by omega]
  rw [hsplit]
  have hbij : ∑ r ∈ range (p ^ (e - 1 - s) * p), cycZeta p (p ^ (e - 1)) ^ (p ^ s * r) =
      (∑ r' ∈ range (p ^ (e - 1 - s)), cycZeta p (p ^ (e - 1)) ^ (p ^ s * r')) *
        ∑ j ∈ range p, cycZeta p (p ^ (e - 1)) ^ (j * p ^ (e - 1)) := by
    rw [sum_mul_sum, ← sum_product']
    have hpair : ∑ x ∈ range (p ^ (e - 1 - s)) ×ˢ range p,
        cycZeta p (p ^ (e - 1)) ^ (p ^ s * x.fst) *
          cycZeta p (p ^ (e - 1)) ^ (x.snd * p ^ (e - 1)) =
        ∑ r ∈ range (p ^ (e - 1 - s) * p), cycZeta p (p ^ (e - 1)) ^ (p ^ s * r) := by
      refine sum_nbij' (fun x => x.fst + x.snd * p ^ (e - 1 - s))
        (fun r => (r % p ^ (e - 1 - s), r / p ^ (e - 1 - s))) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        have hx1 := mem_range.mp (mem_product.mp hx).left
        have hx2 := mem_range.mp (mem_product.mp hx).right
        rw [mem_range]
        have : (x.snd + 1) * p ^ (e - 1 - s) ≤ p * p ^ (e - 1 - s) :=
          Nat.mul_le_mul_right _ hx2
        nlinarith
      · intro r hr
        have hpos : 0 < p ^ (e - 1 - s) := pow_pos hp.out.pos _
        rw [mem_product, mem_range, mem_range]
        refine ⟨Nat.mod_lt r hpos, ?_⟩
        rw [Nat.div_lt_iff_lt_mul hpos, mul_comm]
        exact mem_range.mp hr
      · intro x hx
        have hx1 := mem_range.mp (mem_product.mp hx).left
        have hpos : 0 < p ^ (e - 1 - s) := pow_pos hp.out.pos _
        ext
        · simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx1]
        · simp [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hx1]
      · intro r _
        have := Nat.div_add_mod r (p ^ (e - 1 - s))
        linarith
      · intro x _
        rw [← pow_add]
        congr 1
        have hpow : p ^ s * p ^ (e - 1 - s) = p ^ (e - 1) := by
          rw [← pow_add, show s + (e - 1 - s) = e - 1 by omega]
        calc p ^ s * x.fst + x.snd * p ^ (e - 1)
            = p ^ s * x.fst + x.snd * (p ^ s * p ^ (e - 1 - s)) := by rw [hpow]
          _ = p ^ s * (x.fst + x.snd * p ^ (e - 1 - s)) := by ring
    exact hpair.symm
  rw [hbij, cycZeta_sum_eq_zero, mul_zero]

private theorem isUnit_geomSum_cycZeta {p e s c : ℕ} [hp : Fact p.Prime]
    (hs : s < e) (hc : ¬ p ∣ c) :
    IsUnit (∑ t ∈ range c, cycZeta p (p ^ (e - 1)) ^ (p ^ s * t)) := by
  have hcpos : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · exact absurd (dvd_zero p) hc
    · exact h
  have hcop : Nat.Coprime c (p ^ (e - s)) :=
    (hp.out.coprime_iff_not_dvd.mpr hc).symm.pow_right (e - s)
  have hpe_gt : 1 < p ^ (e - s) := one_lt_pow₀ hp.out.one_lt (by omega)
  have : NeZero (p ^ (e - s)) := ⟨by omega⟩
  obtain ⟨u_mod, hu_mod⟩ := (ZMod.isUnit_iff_coprime c (p ^ (e - s))).mpr hcop
  let b := (u_mod⁻¹ : (ZMod (p ^ (e - s)))ˣ).val.val
  have hcb_mod : c * b % p ^ (e - s) = 1 := by
    have h1 : ((c * b : ℕ) : ZMod (p ^ (e - s))) = 1 := by
      rw [Nat.cast_mul, ← hu_mod, ZMod.natCast_zmod_val]
      exact Units.mul_inv u_mod
    have h2 : ((c * b : ℕ) : ZMod (p ^ (e - s))) = ((1 : ℕ) : ZMod (p ^ (e - s))) := by
      simpa only [Nat.cast_one] using h1
    have h3 := (ZMod.natCast_eq_natCast_iff' (c * b) 1 (p ^ (e - s))).mp h2
    rwa [Nat.mod_eq_of_lt hpe_gt] at h3
  let k := (c * b) / p ^ (e - s)
  have hcb_eq : c * b = 1 + k * p ^ (e - s) := by
    have hdiv := Nat.div_add_mod (c * b) (p ^ (e - s))
    dsimp only [k]
    rw [hcb_mod] at hdiv
    linarith [mul_comm ((c * b) / p ^ (e - s)) (p ^ (e - s))]
  refine isUnit_iff_exists_inv.mpr
    ⟨∑ u ∈ range b, cycZeta p (p ^ (e - 1)) ^ (p ^ s * (c * u)), ?_⟩
  rw [sum_mul_sum, ← sum_product']
  have hprod : ∑ x ∈ range c ×ˢ range b,
      cycZeta p (p ^ (e - 1)) ^ (p ^ s * x.fst) *
        cycZeta p (p ^ (e - 1)) ^ (p ^ s * (c * x.snd)) =
      ∑ m ∈ range (c * b), cycZeta p (p ^ (e - 1)) ^ (p ^ s * m) := by
    refine sum_nbij' (fun x => x.fst + c * x.snd) (fun m => (m % c, m / c)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hx1 := mem_range.mp (mem_product.mp hx).left
      have hx2 := mem_range.mp (mem_product.mp hx).right
      rw [mem_range]
      nlinarith
    · intro m hm
      rw [mem_product, mem_range, mem_range]
      refine ⟨Nat.mod_lt m (by omega), ?_⟩
      rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm]
      exact mem_range.mp hm
    · intro x hx
      have hx1 := mem_range.mp (mem_product.mp hx).left
      ext
      · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx1]
      · simp [Nat.add_mul_div_left _ _ (by omega : 0 < c), Nat.div_eq_of_lt hx1]
    · intro m _
      have := Nat.div_add_mod m c
      linarith
    · intro x _
      rw [← pow_add]
      congr 1
      ring
  rw [hprod, hcb_eq, show 1 + k * p ^ (e - s) = k * p ^ (e - s) + 1 by ring]
  have hsplit : ∑ m ∈ range (k * p ^ (e - s) + 1), cycZeta p (p ^ (e - 1)) ^ (p ^ s * m) =
      1 + ∑ m ∈ range (k * p ^ (e - s)), cycZeta p (p ^ (e - 1)) ^ (p ^ s * (m + 1)) := by
    rw [sum_range_succ']
    simp [add_comm]
  rw [hsplit]
  have hzero : ∑ m ∈ range (k * p ^ (e - s)),
      cycZeta p (p ^ (e - 1)) ^ (p ^ s * (m + 1)) = 0 := by
    have hfact : ∑ m ∈ range (k * p ^ (e - s)),
        cycZeta p (p ^ (e - 1)) ^ (p ^ s * (m + 1)) =
        (∑ q' ∈ range k, cycZeta p (p ^ (e - 1)) ^ (p ^ s * (1 + q' * p ^ (e - s)))) *
          ∑ r ∈ range (p ^ (e - s)), cycZeta p (p ^ (e - 1)) ^ (p ^ s * r) := by
      rw [sum_mul_sum, ← sum_product']
      symm
      refine sum_nbij' (fun x => x.fst * p ^ (e - s) + x.snd)
        (fun m => (m / p ^ (e - s), m % p ^ (e - s))) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        have hx1 := mem_range.mp (mem_product.mp hx).left
        have hx2 := mem_range.mp (mem_product.mp hx).right
        rw [mem_range]
        nlinarith
      · intro m hm
        have hpos : 0 < p ^ (e - s) := pow_pos hp.out.pos _
        rw [mem_product, mem_range, mem_range]
        refine ⟨?_, Nat.mod_lt m hpos⟩
        rw [Nat.div_lt_iff_lt_mul hpos]
        exact mem_range.mp hm
      · intro x hx
        have hx2 := mem_range.mp (mem_product.mp hx).right
        have hpos : 0 < p ^ (e - s) := pow_pos hp.out.pos _
        ext
        · rw [mul_comm x.fst (p ^ (e - s)), Nat.mul_add_div hpos, Nat.div_eq_of_lt hx2, add_zero]
        · rw [mul_comm x.fst (p ^ (e - s)), Nat.mul_add_mod, Nat.mod_eq_of_lt hx2]
      · intro m _
        have := Nat.div_add_mod m (p ^ (e - s))
        linarith
      · intro x _
        rw [← pow_add]
        congr 1
        ring
    rw [hfact, cycZeta_pow_sum_eq_zero hs, mul_zero]
  rw [hzero, add_zero]

private theorem cycZeta_pow_sub_mul_eq_zero {p e a b : ℕ} [hp : Fact p.Prime]
    (he : 1 ≤ e) (hab : b < a) (ha : a < p ^ e) {x : CycPow p (p ^ (e - 1))}
    (hx : (cycZeta p (p ^ (e - 1)) ^ a - cycZeta p (p ^ (e - 1)) ^ b) * x = 0) :
    x = 0 := by
  let q := p ^ (e - 1)
  let ζ := cycZeta p q
  have hpe : p * q = p ^ e := by
    rw [← pow_succ', show e - 1 + 1 = e by omega]
  have hζ_unit : IsUnit (ζ ^ b) := by
    have h1 : ζ ^ (p ^ e) = 1 := by rw [← hpe]; exact cycZeta_pow_mul_eq_one p q
    exact (isUnit_iff_exists_inv.mpr ⟨ζ ^ (p ^ e - 1), by
      rw [← pow_succ', show p ^ e - 1 + 1 = p ^ e by
        have := pow_pos hp.out.pos e; omega, h1]⟩).pow b
  have hdiff_pos : 0 < a - b := Nat.sub_pos_of_lt hab
  have hdiff_lt : a - b < p ^ e := by omega
  let s := multiplicity p (a - b)
  have hs_lt : s < e := by
    by_contra hge
    push Not at hge
    have hdvd : p ^ e ∣ a - b :=
      (pow_dvd_pow p hge).trans (pow_multiplicity_dvd p (a - b))
    exact absurd (Nat.le_of_dvd hdiff_pos hdvd) (not_le.mpr hdiff_lt)
  let c := (a - b) / p ^ s
  have hc_mul : p ^ s * c = a - b := Nat.mul_div_cancel' (pow_multiplicity_dvd p (a - b))
  have hc_ndvd : ¬ p ∣ c := by
    intro hdvd
    have hsucc : p ^ (s + 1) ∣ a - b := by
      rcases hdvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      calc a - b = p ^ s * c := hc_mul.symm
        _ = p ^ s * (p * t) := by rw [ht]
        _ = p ^ (s + 1) * t := by rw [pow_succ, mul_assoc]
    have hle := (Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one (by omega)).mp hsucc
    omega
  have hfact : ζ ^ a - ζ ^ b =
      -(ζ ^ b * ((1 - ζ ^ (p ^ s)) * ∑ t ∈ range c, ζ ^ (p ^ s * t))) := by
    have hgeom : (1 - ζ ^ (p ^ s)) * ∑ t ∈ range c, (ζ ^ (p ^ s)) ^ t =
        1 - (ζ ^ (p ^ s)) ^ c := by
      have h1 := mul_geom_sum (ζ ^ (p ^ s)) c
      calc (1 - ζ ^ (p ^ s)) * ∑ t ∈ range c, (ζ ^ (p ^ s)) ^ t
          = -((ζ ^ (p ^ s) - 1) * ∑ t ∈ range c, (ζ ^ (p ^ s)) ^ t) := by ring
        _ = -((ζ ^ (p ^ s)) ^ c - 1) := by rw [h1]
        _ = 1 - (ζ ^ (p ^ s)) ^ c := by ring
    have hgeom' : (1 - ζ ^ (p ^ s)) * ∑ t ∈ range c, ζ ^ (p ^ s * t) =
        1 - ζ ^ (a - b) := by
      simpa only [← pow_mul, hc_mul] using hgeom
    rw [hgeom', mul_sub, mul_one, ← pow_add, show b + (a - b) = a by omega]
    ring
  have hx' : -(ζ ^ b * ((1 - ζ ^ (p ^ s)) * ∑ t ∈ range c, ζ ^ (p ^ s * t)) * x) = 0 := by
    rw [hfact] at hx
    calc -(ζ ^ b * ((1 - ζ ^ (p ^ s)) * ∑ t ∈ range c, ζ ^ (p ^ s * t)) * x)
        = (-(ζ ^ b * ((1 - ζ ^ (p ^ s)) * ∑ t ∈ range c, ζ ^ (p ^ s * t)))) * x := by ring
      _ = 0 := hx
  rw [neg_eq_zero, mul_assoc] at hx'
  have hx1 : ((1 - ζ ^ (p ^ s)) * ∑ t ∈ range c, ζ ^ (p ^ s * t)) * x = 0 :=
    hζ_unit.mul_right_eq_zero.mp hx'
  have hsum_unit : IsUnit (∑ t ∈ range c, ζ ^ (p ^ s * t)) :=
    isUnit_geomSum_cycZeta hs_lt hc_ndvd
  have hx2 : (1 - ζ ^ (p ^ s)) * ((∑ t ∈ range c, ζ ^ (p ^ s * t)) * x) = 0 := by
    rwa [← mul_assoc]
  have hq_dvd : p ^ s ∣ q := pow_dvd_pow p (by omega)
  have hx3 : (∑ t ∈ range c, ζ ^ (p ^ s * t)) * x = 0 :=
    one_sub_cycZeta_pow_mul_eq_zero hp.out.two_le (pow_pos hp.out.pos s)
      (pow_pos hp.out.pos (e - 1)) hq_dvd hx2
  exact hsum_unit.mul_right_eq_zero.mp hx3

private theorem prime_eq_one_sub_cycZeta_pow_mul_unit {p e : ℕ} [hp : Fact p.Prime] (he : 1 ≤ e) :
    let q := p ^ (e - 1)
    let φ := (p - 1) * q
    ∃ u : CycPow p q, IsUnit u ∧
      (p : CycPow p q) = (1 - cycZeta p q) ^ φ * u := by
  intro q φ
  let ζ := cycZeta p q
  let S := (range (p ^ e)).filter (fun a => ¬ p ∣ a)
  have hpe : p * q = p ^ e := by rw [← pow_succ', show e - 1 + 1 = e by omega]
  have hqpos : 1 ≤ q := pow_pos hp.out.pos _
  have : Nontrivial (CycPow p q) := ⟨⟨0, 1, fun h => by
    have h0 : ((0 : ℤ) : CycPow p q) = ((1 : ℤ) : CycPow p q) := by simpa using h
    have := cycPow_intCast_inj p q hp.out.two_le hqpos h0
    norm_num at this⟩⟩
  have hroot : ∀ a ∈ S,
      Polynomial.IsRoot ((cycPowPoly p q).map (Int.castRingHom (CycPow p q))) (ζ ^ a) := by
    intro a ha
    have handvd : ¬ p ∣ a := (mem_filter.mp ha).right
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    change Polynomial.eval₂RingHom (Int.castRingHom (CycPow p q)) (ζ ^ a)
      (∑ j ∈ range p, Polynomial.X ^ (j * q)) = 0
    rw [map_sum]
    have hpow : ∀ j ∈ range p,
        Polynomial.eval₂RingHom (Int.castRingHom (CycPow p q)) (ζ ^ a)
          (Polynomial.X ^ (j * q)) = ζ ^ ((a * j % p) * q) := by
      intro j _
      rw [map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, ← pow_mul]
      have hdiv := Nat.div_add_mod (a * j) p
      have hmul : a * (j * q) = (p * q) * (a * j / p) + (a * j % p) * q := by
        calc a * (j * q) = (a * j) * q := by ring
          _ = (p * (a * j / p) + a * j % p) * q := by rw [hdiv]
          _ = (p * q) * (a * j / p) + (a * j % p) * q := by ring
      rw [hmul, pow_add, pow_mul, cycZeta_pow_mul_eq_one, one_pow, one_mul]
    rw [sum_congr rfl hpow]
    have hbij : ∑ j ∈ range p, ζ ^ ((a * j % p) * q) = ∑ j ∈ range p, ζ ^ (j * q) := by
      have hcop : Nat.Coprime a p := (hp.out.coprime_iff_not_dvd.mpr handvd).symm
      have : NeZero p := ⟨hp.out.ne_zero⟩
      obtain ⟨ua, hua⟩ := (ZMod.isUnit_iff_coprime a p).mpr hcop
      let b := (ua⁻¹ : (ZMod p)ˣ).val.val
      have hab : a * b % p = 1 := by
        have h1 : ((a * b : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          rw [Nat.cast_mul, ← hua, ZMod.natCast_zmod_val, Units.mul_inv, Nat.cast_one]
        have h2 := (ZMod.natCast_eq_natCast_iff' (a * b) 1 p).mp h1
        rwa [Nat.mod_eq_of_lt hp.out.one_lt] at h2
      refine sum_nbij' (fun j => a * j % p) (fun k => b * k % p) ?_ ?_ ?_ ?_ ?_
      · intro j _; exact mem_range.mpr (Nat.mod_lt _ hp.out.pos)
      · intro k _; exact mem_range.mpr (Nat.mod_lt _ hp.out.pos)
      · intro j hj
        have h1 : b * (a * j % p) % p = (a * b % p) * j % p := by
          rw [Nat.mul_mod_mod, show b * (a * j) = a * b * j by ring, Nat.mod_mul_mod]
        rw [h1, hab, one_mul, Nat.mod_eq_of_lt (mem_range.mp hj)]
      · intro k hk
        have h1 : a * (b * k % p) % p = (a * b % p) * k % p := by
          rw [Nat.mul_mod_mod, show a * (b * k) = a * b * k by ring, Nat.mod_mul_mod]
        rw [h1, hab, one_mul, Nat.mod_eq_of_lt (mem_range.mp hk)]
      · intro j _; rfl
    rw [hbij]
    exact cycZeta_sum_eq_zero p q
  have hdvd : ∀ T ⊆ S,
      (∏ a ∈ T, (Polynomial.X - Polynomial.C (ζ ^ a))) ∣
        (cycPowPoly p q).map (Int.castRingHom (CycPow p q)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T ha ih =>
      intro hsub
      have hTsub : T ⊆ S := (subset_insert a T).trans hsub
      obtain ⟨Q, hQ⟩ := ih hTsub
      have haS : a ∈ S := hsub (mem_insert_self a T)
      have h0 : Polynomial.eval (ζ ^ a)
          ((∏ b ∈ T, (Polynomial.X - Polynomial.C (ζ ^ b))) * Q) = 0 := by
        rw [← hQ]
        exact hroot a haS
      have hev_prod : Polynomial.eval (ζ ^ a) (∏ b ∈ T, (Polynomial.X - Polynomial.C (ζ ^ b))) =
          ∏ b ∈ T, Polynomial.eval (ζ ^ a) (Polynomial.X - Polynomial.C (ζ ^ b)) :=
        map_prod (Polynomial.evalRingHom (ζ ^ a)) _ T
      rw [Polynomial.eval_mul, hev_prod] at h0
      have hQ0 : Polynomial.eval (ζ ^ a) Q = 0 := by
        have hkill : ∀ U ⊆ T,
            (∏ b ∈ U, Polynomial.eval (ζ ^ a) (Polynomial.X - Polynomial.C (ζ ^ b))) *
              Polynomial.eval (ζ ^ a) Q = 0 → Polynomial.eval (ζ ^ a) Q = 0 := by
          intro U
          induction U using Finset.induction_on with
          | empty => intro _ h; simpa using h
          | insert b U hb ihU =>
            intro hUsub hmul
            rw [prod_insert hb, mul_assoc] at hmul
            have hba : b ≠ a := fun h => ha (h ▸ hUsub (mem_insert_self b U))
            have hbS : b ∈ S := hTsub (hUsub (mem_insert_self b U))
            have hlt_a : a < p ^ e := mem_range.mp (mem_filter.mp haS).left
            have hlt_b : b < p ^ e := mem_range.mp (mem_filter.mp hbS).left
            have hev_sub : Polynomial.eval (ζ ^ a) (Polynomial.X - Polynomial.C (ζ ^ b)) =
                ζ ^ a - ζ ^ b := by simp
            rw [hev_sub] at hmul
            have hrest : (∏ c ∈ U, Polynomial.eval (ζ ^ a) (Polynomial.X - Polynomial.C (ζ ^ c))) *
                Polynomial.eval (ζ ^ a) Q = 0 := by
              rcases lt_or_gt_of_ne hba with hlt | hgt
              · exact cycZeta_pow_sub_mul_eq_zero he hlt hlt_a hmul
              · let rest :=
                    (∏ c ∈ U, Polynomial.eval (ζ ^ a) (Polynomial.X - Polynomial.C (ζ ^ c))) *
                      Polynomial.eval (ζ ^ a) Q
                have hmul' : (ζ ^ b - ζ ^ a) * rest = 0 := by
                  calc (ζ ^ b - ζ ^ a) * rest = -((ζ ^ a - ζ ^ b) * rest) := by ring
                    _ = -0 := by rw [hmul]
                    _ = 0 := neg_zero
                exact cycZeta_pow_sub_mul_eq_zero he hgt hlt_b hmul'
            exact ihU ((subset_insert b U).trans hUsub) hrest
        exact hkill T Subset.rfl h0
      obtain ⟨Q', hQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hQ0
      refine ⟨Q', ?_⟩
      rw [hQ, hQ', prod_insert ha]
      ring
  have hS_card : S.card = φ := by
    have hpart : (range (p ^ e)).filter (fun a => p ∣ a) = (range q).image (fun k => p * k) := by
      ext a
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hlt, ⟨k, rfl⟩⟩
        refine ⟨k, ?_, rfl⟩
        rw [← hpe] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      · rintro ⟨k, hk, rfl⟩
        refine ⟨?_, ⟨k, rfl⟩⟩
        rw [← hpe]
        exact Nat.mul_lt_mul_of_pos_left hk hp.out.pos
    have hcompl : ((range (p ^ e)).filter (fun a => p ∣ a)).card + S.card = p ^ e := by
      have := card_filter_add_card_filter_not (s := range (p ^ e)) (p := fun a => p ∣ a)
      rw [card_range] at this
      exact this
    have hdiv_card : ((range (p ^ e)).filter (fun a => p ∣ a)).card = q := by
      rw [hpart, card_image_of_injective _ (mul_right_injective₀ hp.out.ne_zero), card_range]
    have hmul : φ + q = p ^ e := by
      have h1 : 1 ≤ p := hp.out.one_le
      calc (p - 1) * q + q = (p - 1 + 1) * q := by ring
        _ = p * q := by rw [Nat.sub_add_cancel h1]
        _ = p ^ e := hpe
    omega
  have hmon_lhs : (∏ a ∈ S, (Polynomial.X - Polynomial.C (ζ ^ a))).Monic :=
    Polynomial.monic_prod_of_monic S _ fun a _ => Polynomial.monic_X_sub_C (ζ ^ a)
  have hmon_rhs : ((cycPowPoly p q).map (Int.castRingHom (CycPow p q))).Monic :=
    (monic_cycPowPoly p q hp.out.two_le hqpos).map _
  have hdeg_prod : ∀ T : Finset ℕ,
      (∏ a ∈ T, (Polynomial.X - Polynomial.C (ζ ^ a))).natDegree = T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      have hmonT : (∏ b ∈ T, (Polynomial.X - Polynomial.C (ζ ^ b))).Monic :=
        Polynomial.monic_prod_of_monic T _ fun b _ => Polynomial.monic_X_sub_C (ζ ^ b)
      rw [prod_insert ha, (Polynomial.monic_X_sub_C (ζ ^ a)).natDegree_mul' hmonT.ne_zero,
        Polynomial.natDegree_X_sub_C, ih, card_insert_of_notMem ha]
      omega
  have hdeg_lhs : (∏ a ∈ S, (Polynomial.X - Polynomial.C (ζ ^ a))).natDegree = φ := by
    rw [hdeg_prod S, hS_card]
  have hdeg_rhs : ((cycPowPoly p q).map (Int.castRingHom (CycPow p q))).natDegree = φ := by
    rw [(monic_cycPowPoly p q hp.out.two_le hqpos).natDegree_map,
      natDegree_cycPowPoly p q hp.out.two_le hqpos]
  have hpoly_eq : (cycPowPoly p q).map (Int.castRingHom (CycPow p q)) =
      ∏ a ∈ S, (Polynomial.X - Polynomial.C (ζ ^ a)) :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon_lhs hmon_rhs (hdvd S Subset.rfl)
      (by rw [hdeg_lhs, hdeg_rhs])
  have hev := congr_arg (Polynomial.eval 1) hpoly_eq
  have hev_lhs : Polynomial.eval 1 ((cycPowPoly p q).map (Int.castRingHom (CycPow p q))) =
      (p : CycPow p q) := by
    change Polynomial.evalRingHom (1 : CycPow p q)
      ((∑ j ∈ range p, Polynomial.X ^ (j * q)).map (Int.castRingHom (CycPow p q))) = _
    rw [Polynomial.map_sum, map_sum]
    simp [Polynomial.map_pow]
  have hev_rhs : Polynomial.eval 1 (∏ a ∈ S, (Polynomial.X - Polynomial.C (ζ ^ a))) =
      ∏ a ∈ S, Polynomial.eval 1 (Polynomial.X - Polynomial.C (ζ ^ a)) :=
    map_prod (Polynomial.evalRingHom (1 : CycPow p q)) _ S
  rw [hev_lhs, hev_rhs] at hev
  have hprod_fact : ∏ a ∈ S, Polynomial.eval 1 (Polynomial.X - Polynomial.C (ζ ^ a)) =
      (1 - ζ) ^ φ * ∏ a ∈ S, ∑ t ∈ range a, ζ ^ t := by
    have hterm : ∀ a ∈ S,
        Polynomial.eval 1 (Polynomial.X - Polynomial.C (ζ ^ a)) =
          (1 - ζ) * ∑ t ∈ range a, ζ ^ t := by
      intro a _
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have h1 := mul_geom_sum ζ a
      calc 1 - ζ ^ a = -(ζ ^ a - 1) := by ring
        _ = -((ζ - 1) * ∑ t ∈ range a, ζ ^ t) := by rw [← h1]
        _ = (1 - ζ) * ∑ t ∈ range a, ζ ^ t := by ring
    rw [prod_congr rfl hterm, prod_mul_distrib, prod_const, hS_card]
  rw [hprod_fact] at hev
  refine ⟨∏ a ∈ S, ∑ t ∈ range a, ζ ^ t, ?_, hev⟩
  refine IsUnit.prod_iff.mpr fun a ha => ?_
  have handvd : ¬ p ∣ a := (mem_filter.mp ha).right
  simpa only [pow_zero, one_mul] using isUnit_geomSum_cycZeta (e := e) (s := 0) (by omega) handvd

private theorem prime_eq_one_sub_cycZeta_one_mul_unit {p : ℕ} [Fact p.Prime] :
    ∃ u : CycPow p 1, IsUnit u ∧
      (p : CycPow p 1) = (1 - cycZeta p 1) ^ (p - 1) * u := by
  have h := prime_eq_one_sub_cycZeta_pow_mul_unit (p := p) (e := 1) le_rfl
  dsimp only at h
  have hq1 : p ^ (1 - 1) = 1 := by simp
  rw [hq1, mul_one] at h
  exact h

private theorem prime_dvd_of_one_sub_cycZeta_dvd_intCast {p : ℕ} {m : ℤ}
    (hdvd : (1 - cycZeta p 1) ∣ (m : CycPow p 1)) : (p : ℤ) ∣ m := by
  rcases hdvd with ⟨y, hy⟩
  refine Quotient.inductionOn y (fun g hg => ?_) hy
  change Ideal.Quotient.mk (Ideal.span ({cycPowPoly p 1} : Set (Polynomial ℤ))) (Polynomial.C m) =
    Ideal.Quotient.mk _ ((1 - Polynomial.X) * g) at hg
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hg
  rcases hg with ⟨h, hh⟩
  have hev := congr_arg (Polynomial.eval 1) hh
  rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, sub_self, zero_mul, sub_zero, Polynomial.eval_mul,
    eval_one_cycPowPoly] at hev
  exact ⟨h.eval 1, hev⟩

private theorem one_sub_cycZeta_pow_cancel {p : ℕ} [hp : Fact p.Prime] (t : ℕ)
    {x y : CycPow p 1}
    (h : (1 - cycZeta p 1) ^ t * x = (1 - cycZeta p 1) ^ t * y) : x = y := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [pow_succ', mul_assoc, mul_assoc] at h
    have hsub : (1 - cycZeta p 1) *
        ((1 - cycZeta p 1) ^ t * x - (1 - cycZeta p 1) ^ t * y) = 0 := by
      rw [mul_sub, h, sub_self]
    have hstep := one_sub_cycZeta_pow_mul_eq_zero (p := p) (d := 1) (q := 1)
      hp.out.two_le le_rfl le_rfl dvd_rfl (by simpa only [pow_one] using hsub)
    exact ih (sub_eq_zero.mp hstep)

private theorem prime_pow_dvd_of_one_sub_cycZeta_pow_dvd_intCast {p : ℕ} [hp : Fact p.Prime]
    (k : ℕ) (m : ℤ) (hdvd : (1 - cycZeta p 1) ^ k ∣ (m : CycPow p 1)) :
    (p : ℤ) ^ ((k + p - 2) / (p - 1)) ∣ m := by
  induction k using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    have hp2 : 2 ≤ p := hp.out.two_le
    by_cases hk0 : k = 0
    · subst hk0
      have hexp : (0 + p - 2) / (p - 1) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hexp, pow_zero]
      exact one_dvd m
    · have hk1 : 1 ≤ k := by omega
      have h1 : (1 - cycZeta p 1) ∣ (m : CycPow p 1) := by
        simpa only [pow_one] using (pow_dvd_pow (1 - cycZeta p 1) hk1).trans hdvd
      obtain ⟨m', rfl⟩ := prime_dvd_of_one_sub_cycZeta_dvd_intCast h1
      by_cases hkp : k < p
      · have hexp : (k + p - 2) / (p - 1) = 1 := by
          have : k + p - 2 = (p - 1) * 1 + (k - 1) := by omega
          rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
        rw [hexp, pow_one]
        exact dvd_mul_right _ _
      · obtain ⟨u, hu, hpu⟩ := prime_eq_one_sub_cycZeta_one_mul_unit (p := p)
        rcases hdvd with ⟨z, hz⟩
        have hcast : (((p : ℤ) * m' : ℤ) : CycPow p 1) =
            (1 - cycZeta p 1) ^ (p - 1) * (u * (m' : CycPow p 1)) := by
          rw [Int.cast_mul, Int.cast_natCast, hpu, mul_assoc]
        have hkpow : (1 - cycZeta p 1) ^ k =
            (1 - cycZeta p 1) ^ (p - 1) * (1 - cycZeta p 1) ^ (k - (p - 1)) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hcast, hkpow, mul_assoc] at hz
        have hcancel := one_sub_cycZeta_pow_cancel (p - 1) hz
        obtain ⟨uinv, huinv⟩ := hu.exists_left_inv
        have hdvd' : (1 - cycZeta p 1) ^ (k - (p - 1)) ∣ (m' : CycPow p 1) := by
          refine ⟨uinv * z, ?_⟩
          calc (m' : CycPow p 1) = uinv * (u * (m' : CycPow p 1)) := by
                rw [← mul_assoc, huinv, one_mul]
            _ = uinv * ((1 - cycZeta p 1) ^ (k - (p - 1)) * z) := by rw [hcancel]
            _ = (1 - cycZeta p 1) ^ (k - (p - 1)) * (uinv * z) := by ring
        have hih := ih (k - (p - 1)) (by omega) m' hdvd'
        have hexp : (k + p - 2) / (p - 1) = (k - (p - 1) + p - 2) / (p - 1) + 1 := by
          have : k + p - 2 = (k - (p - 1) + p - 2) + (p - 1) := by omega
          rw [this, Nat.add_div_right _ (by omega)]
        rw [hexp, pow_succ']
        exact mul_dvd_mul_left (p : ℤ) hih

/-! ### Private Section 3: Signed Boolean Ax–Katz and Fleck–Weisman proofs -/

private theorem sum_cycZeta_pow_mul {p : ℕ} [hp : Fact p.Prime] (s : ℕ) :
    ∑ a ∈ range p, cycZeta p 1 ^ (a * s) = if p ∣ s then (p : CycPow p 1) else 0 := by
  by_cases hs : p ∣ s
  · rw [ite_eq_left hs]
    rcases hs with ⟨k, rfl⟩
    have h1 : ∀ a ∈ range p, cycZeta p 1 ^ (a * (p * k)) = 1 := by
      intro a _
      rw [show a * (p * k) = (p * 1) * (a * k) by ring, pow_mul, cycZeta_pow_mul_eq_one, one_pow]
    rw [sum_congr rfl h1]
    simp
  · rw [ite_eq_right hs]
    have hcop : Nat.Coprime s p := (hp.out.coprime_iff_not_dvd.mpr hs).symm
    have : NeZero p := ⟨hp.out.ne_zero⟩
    obtain ⟨us, hus⟩ := (ZMod.isUnit_iff_coprime s p).mpr hcop
    let b := (us⁻¹ : (ZMod p)ˣ).val.val
    have hsb : s * b % p = 1 := by
      have h1 : ((s * b : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        rw [Nat.cast_mul, ← hus, ZMod.natCast_zmod_val, Units.mul_inv, Nat.cast_one]
      have h2 := (ZMod.natCast_eq_natCast_iff' (s * b) 1 p).mp h1
      rwa [Nat.mod_eq_of_lt hp.out.one_lt] at h2
    have hmod : ∀ a ∈ range p, cycZeta p 1 ^ (a * s) = cycZeta p 1 ^ (a * s % p) := by
      intro a _
      have hdiv := Nat.div_add_mod (a * s) p
      conv_lhs => rw [← hdiv, pow_add, show p * (a * s / p) = (p * 1) * (a * s / p) by ring,
        pow_mul, cycZeta_pow_mul_eq_one, one_pow, one_mul]
    rw [sum_congr rfl hmod]
    have hbij : ∑ a ∈ range p, cycZeta p 1 ^ (a * s % p) = ∑ j ∈ range p, cycZeta p 1 ^ j := by
      refine sum_nbij' (fun a => a * s % p) (fun j => j * b % p) ?_ ?_ ?_ ?_ ?_
      · intro a _; exact mem_range.mpr (Nat.mod_lt _ hp.out.pos)
      · intro j _; exact mem_range.mpr (Nat.mod_lt _ hp.out.pos)
      · intro a ha
        have h1 : a * s % p * b % p = a * (s * b % p) % p := by
          rw [Nat.mod_mul_mod, mul_assoc, Nat.mul_mod_mod]
        rw [h1, hsb, mul_one, Nat.mod_eq_of_lt (mem_range.mp ha)]
      · intro j hj
        have h1 : j * b % p * s % p = j * (s * b % p) % p := by
          rw [Nat.mod_mul_mod, show j * b * s = j * (s * b) by ring, Nat.mul_mod_mod]
        rw [h1, hsb, mul_one, Nat.mod_eq_of_lt (mem_range.mp hj)]
      · intro a _; rfl
    rw [hbij]
    simpa only [mul_one] using cycZeta_sum_eq_zero p 1

private theorem cycP_indicator_expansion {p n : ℕ} [hp : Fact p.Prime]
    (c₀ : ℕ) (supp : Finset (Finset (Fin n))) (b : Finset (Fin n) → ℕ) :
    ∃ Z : Finset (Finset (Fin n)) → ℤ,
      (∀ 𝒯 ∈ supp.powerset,
        (1 - cycZeta p 1) ^ (𝒯.card - (p - 1)) ∣ (Z 𝒯 : CycPow p 1)) ∧
      ∀ x : Fin n → Bool,
        (if p ∣ c₀ + ∑ B ∈ supp, b B * boolMonom B x then (1 : CycPow p 1) else 0) =
          ∑ 𝒯 ∈ supp.powerset, (Z 𝒯 : CycPow p 1) * (boolMonom (𝒯.biUnion id) x : CycPow p 1) := by
  classical
  let ζ := cycZeta p 1
  let Z : Finset (Finset (Fin n)) → ℤ := fun 𝒯 =>
    ∑ J ∈ 𝒯.powerset, (-1 : ℤ) ^ (𝒯.card - J.card) *
      (if p ∣ c₀ + ∑ B ∈ J, b B then 1 else 0)
  have hPhi : ∀ 𝒯 : Finset (Finset (Fin n)),
      ∑ a ∈ range p, ζ ^ (a * c₀) * ∏ B ∈ 𝒯, (ζ ^ (a * b B) - 1) =
        (p : CycPow p 1) * (Z 𝒯 : CycPow p 1) := by
    intro 𝒯
    have hprod : ∀ a ∈ range p,
        ζ ^ (a * c₀) * ∏ B ∈ 𝒯, (ζ ^ (a * b B) - 1) =
          ∑ J ∈ 𝒯.powerset, (-1 : CycPow p 1) ^ (𝒯.card - J.card) *
            ζ ^ (a * (c₀ + ∑ B ∈ J, b B)) := by
      intro a _
      have hexp : ∏ B ∈ 𝒯, (ζ ^ (a * b B) - 1) =
          ∑ J ∈ 𝒯.powerset, (∏ B ∈ J, ζ ^ (a * b B)) * (-1 : CycPow p 1) ^ (𝒯.card - J.card) := by
        have hpa := Finset.prod_add (fun B => ζ ^ (a * b B)) (fun _ => (-1 : CycPow p 1)) 𝒯
        simp only [← sub_eq_add_neg] at hpa
        rw [hpa]
        refine sum_congr rfl fun J hJ => ?_
        rw [prod_const, card_sdiff_of_subset (mem_powerset.mp hJ)]
      rw [hexp, mul_sum]
      refine sum_congr rfl fun J _ => ?_
      rw [prod_pow_eq_pow_sum, ← mul_sum]
      calc ζ ^ (a * c₀) * (ζ ^ (a * ∑ B ∈ J, b B) * (-1 : CycPow p 1) ^ (𝒯.card - J.card))
          = (-1 : CycPow p 1) ^ (𝒯.card - J.card) * (ζ ^ (a * c₀) * ζ ^ (a * ∑ B ∈ J, b B)) := by
            ring
        _ = (-1 : CycPow p 1) ^ (𝒯.card - J.card) * ζ ^ (a * (c₀ + ∑ B ∈ J, b B)) := by
            rw [← pow_add, ← mul_add]
    rw [sum_congr rfl hprod, sum_comm]
    have hZcast : (p : CycPow p 1) * (Z 𝒯 : CycPow p 1) =
        ∑ J ∈ 𝒯.powerset, (-1 : CycPow p 1) ^ (𝒯.card - J.card) *
          (if p ∣ c₀ + ∑ B ∈ J, b B then (p : CycPow p 1) else 0) := by
      simp only [Z, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        mul_sum]
      refine sum_congr rfl fun J _ => ?_
      split_ifs <;> simp [mul_comm]
    rw [hZcast]
    refine sum_congr rfl fun J _ => ?_
    rw [← mul_sum, sum_cycZeta_pow_mul]
  refine ⟨Z, ?_, ?_⟩
  · intro 𝒯 _
    by_cases hlt : 𝒯.card < p - 1
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt), pow_zero]
      exact one_dvd _
    · push Not at hlt
      have hdvd_Phi : (1 - ζ) ^ 𝒯.card ∣ (p : CycPow p 1) * (Z 𝒯 : CycPow p 1) := by
        rw [← hPhi 𝒯]
        refine Finset.dvd_sum fun a _ => ?_
        refine dvd_mul_of_dvd_right ?_ _
        have hfac : ∀ B ∈ 𝒯, (1 - ζ) ∣ (ζ ^ (a * b B) - 1) := by
          intro B _
          refine ⟨-(∑ t ∈ range (a * b B), ζ ^ t), ?_⟩
          have h1 := mul_geom_sum ζ (a * b B)
          calc ζ ^ (a * b B) - 1 = (ζ - 1) * ∑ t ∈ range (a * b B), ζ ^ t := h1.symm
            _ = (1 - ζ) * -(∑ t ∈ range (a * b B), ζ ^ t) := by ring
        have hprod := Finset.prod_dvd_prod_of_dvd _ _ hfac
        simpa only [prod_const] using hprod
      obtain ⟨u, hu, hpu⟩ := prime_eq_one_sub_cycZeta_one_mul_unit (p := p)
      have hpu' : (p : CycPow p 1) = (1 - ζ) ^ (p - 1) * u := hpu
      rcases hdvd_Phi with ⟨w, hw⟩
      rw [hpu', mul_assoc, show (1 - ζ) ^ 𝒯.card = (1 - ζ) ^ (p - 1) * (1 - ζ) ^ (𝒯.card - (p - 1))
        by rw [← pow_add, Nat.add_sub_of_le hlt], mul_assoc] at hw
      have hcancel := one_sub_cycZeta_pow_cancel (p - 1) hw
      obtain ⟨uinv, huinv⟩ := hu.exists_left_inv
      refine ⟨uinv * w, ?_⟩
      calc (Z 𝒯 : CycPow p 1) = uinv * (u * (Z 𝒯 : CycPow p 1)) := by
            rw [← mul_assoc, huinv, one_mul]
        _ = uinv * ((1 - ζ) ^ (𝒯.card - (p - 1)) * w) := by rw [hcancel]
        _ = (1 - ζ) ^ (𝒯.card - (p - 1)) * (uinv * w) := by ring
  · intro x
    have hmul : (p : CycPow p 1) *
        (if p ∣ c₀ + ∑ B ∈ supp, b B * boolMonom B x then (1 : CycPow p 1) else 0) =
        (p : CycPow p 1) *
          ∑ 𝒯 ∈ supp.powerset, (Z 𝒯 : CycPow p 1) * (boolMonom (𝒯.biUnion id) x : CycPow p 1) := by
      have hlhs : (p : CycPow p 1) *
          (if p ∣ c₀ + ∑ B ∈ supp, b B * boolMonom B x then (1 : CycPow p 1) else 0) =
          ∑ a ∈ range p, ζ ^ (a * (c₀ + ∑ B ∈ supp, b B * boolMonom B x)) := by
        rw [sum_cycZeta_pow_mul]
        split_ifs <;> simp
      rw [hlhs]
      have hterm : ∀ a ∈ range p,
          ζ ^ (a * (c₀ + ∑ B ∈ supp, b B * boolMonom B x)) =
            ζ ^ (a * c₀) * ∏ B ∈ supp,
              (1 + (ζ ^ (a * b B) - 1) * (boolMonom B x : CycPow p 1)) := by
        intro a _
        rw [mul_add, pow_add, mul_sum, ← prod_pow_eq_pow_sum]
        congr 1
        refine prod_congr rfl fun B _ => ?_
        rcases boolMonom_eq_zero_or_one B x with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [sum_congr rfl hterm]
      have hexp : ∀ a ∈ range p,
          ζ ^ (a * c₀) * ∏ B ∈ supp,
              (1 + (ζ ^ (a * b B) - 1) * (boolMonom B x : CycPow p 1)) =
            ∑ 𝒯 ∈ supp.powerset,
              (ζ ^ (a * c₀) * ∏ B ∈ 𝒯, (ζ ^ (a * b B) - 1)) *
                (boolMonom (𝒯.biUnion id) x : CycPow p 1) := by
        intro a _
        have hpa := Finset.prod_add (fun _ : Finset (Fin n) => (1 : CycPow p 1))
          (fun B => (ζ ^ (a * b B) - 1) * (boolMonom B x : CycPow p 1)) supp
        rw [hpa, mul_sum]
        refine sum_nbij' (fun 𝒯 => supp \ 𝒯) (fun 𝒯 => supp \ 𝒯) ?_ ?_ ?_ ?_ ?_
        · intro 𝒯 h𝒯; exact mem_powerset.mpr sdiff_subset
        · intro 𝒯 h𝒯; exact mem_powerset.mpr sdiff_subset
        · intro 𝒯 h𝒯; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp h𝒯)
        · intro 𝒯 h𝒯; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp h𝒯)
        · intro 𝒯 _
          have hbm : ∏ B ∈ supp \ 𝒯, (boolMonom B x : CycPow p 1) =
              (boolMonom ((supp \ 𝒯).biUnion id) x : CycPow p 1) :=
            prod_boolMonom_cast (supp \ 𝒯) id x
          rw [prod_const_one, one_mul, prod_mul_distrib, hbm, mul_assoc]
      rw [sum_congr rfl hexp, sum_comm, mul_sum]
      refine sum_congr rfl fun 𝒯 _ => ?_
      rw [← sum_mul, hPhi 𝒯, mul_assoc]
    have hdiff : ((p : ℤ) : CycPow p 1) *
        ((if p ∣ c₀ + ∑ B ∈ supp, b B * boolMonom B x then (1 : CycPow p 1) else 0) -
          ∑ 𝒯 ∈ supp.powerset,
            (Z 𝒯 : CycPow p 1) * (boolMonom (𝒯.biUnion id) x : CycPow p 1)) = 0 := by
      rw [Int.cast_natCast, mul_sub, hmul, sub_self]
    exact sub_eq_zero.mp (cycPow_intCast_mul_eq_zero p 1 hp.out.two_le le_rfl
      (Nat.cast_ne_zero.mpr hp.out.ne_zero) hdiff)

private theorem sum_sign_boolMonom_eq_zero_of_ne_univ {R : Type*} [CommRing R] {n : ℕ}
    {T : Finset (Fin n)} (hT : T ≠ univ) :
    ∑ x : Fin n → Bool,
      (if boolCubeWeight x % 2 = 0 then (1 : R) else -1) * (boolMonom T x : R) = 0 := by
  have hex : ∃ v₀ : Fin n, v₀ ∉ T := by
    by_contra h
    push Not at h
    exact hT (eq_univ_iff_forall.mpr h)
  obtain ⟨v₀, hv₀⟩ := hex
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x v₀ (!x v₀)
  have hflip_inv : ∀ x, flip (flip x) = x := by
    intro x
    ext v
    by_cases hv : v = v₀
    · subst hv; simp [flip]
    · simp [flip, hv]
  have hflip_monom : ∀ x, boolMonom T (flip x) = boolMonom T x := by
    intro x
    simp only [boolMonom]
    congr 1
    exact propext ⟨fun h v hv => by
        have hne : v ≠ v₀ := fun heq => hv₀ (heq ▸ hv)
        simpa [flip, hne] using h v hv,
      fun h v hv => by
        have hne : v ≠ v₀ := fun heq => hv₀ (heq ▸ hv)
        simpa [flip, hne] using h v hv⟩
  have hflip_wt : ∀ x, (boolCubeWeight (flip x) % 2 = 0) ↔ ¬ (boolCubeWeight x % 2 = 0) := by
    intro x
    have hcard : boolCubeWeight (flip x) + (if x v₀ = true then 1 else 0) =
        boolCubeWeight x + (if x v₀ = true then 0 else 1) := by
      let rest := (univ.erase v₀).filter (fun v : Fin n => x v = true)
      have h1 : boolCubeWeight x = rest.card + (if x v₀ = true then 1 else 0) := by
        simp only [boolCubeWeight, rest]
        rw [← insert_erase (mem_univ v₀), filter_insert]
        have hnot : v₀ ∉ (univ.erase v₀).filter (fun v : Fin n => x v = true) := by simp
        cases hx : x v₀
        · simp
        · simp [card_insert_of_notMem hnot]
      have h2 : boolCubeWeight (flip x) = rest.card + (if x v₀ = true then 0 else 1) := by
        simp only [boolCubeWeight, rest]
        rw [← insert_erase (mem_univ v₀), filter_insert]
        have hfilt : (univ.erase v₀).filter (fun v : Fin n => flip x v = true) =
            (univ.erase v₀).filter (fun v : Fin n => x v = true) := by
          refine filter_congr fun v hv => ?_
          simp [flip, ne_of_mem_erase hv]
        rw [hfilt]
        cases hx : x v₀
        · have hnot : v₀ ∉ (univ.erase v₀).filter (fun v : Fin n => x v = true) := by simp
          simp [flip, hx, card_insert_of_notMem hnot]
        · simp [flip, hx]
      omega
    cases hx : x v₀ <;> simp only [hx, reduceCtorEq, ↓reduceIte] at hcard <;> omega
  have hterm : ∀ x : Fin n → Bool,
      (if boolCubeWeight (flip x) % 2 = 0 then (1 : R) else -1) * (boolMonom T (flip x) : R) =
        -((if boolCubeWeight x % 2 = 0 then (1 : R) else -1) * (boolMonom T x : R)) := by
    intro x
    rw [hflip_monom x]
    by_cases h : boolCubeWeight x % 2 = 0
    · rw [ite_eq_left h, ite_eq_right ((hflip_wt x).not.mpr (not_not.mpr h))]
      ring
    · rw [ite_eq_right h, ite_eq_left ((hflip_wt x).mpr h)]
      ring
  let S0 := univ.filter (fun x : Fin n → Bool => x v₀ = false)
  let S1 := univ.filter (fun x : Fin n → Bool => x v₀ = true)
  have hdisj : Disjoint S0 S1 := by
    rw [disjoint_left]
    intro x hx0 hx1
    have h0 := (mem_filter.mp hx0).right
    have h1 := (mem_filter.mp hx1).right
    simp [h0] at h1
  have hunion : S0 ∪ S1 = univ := by
    ext x
    simp only [S0, S1, mem_union, mem_filter, mem_univ, true_and]
    cases x v₀ <;> simp
  rw [← hunion, sum_union hdisj]
  have hS1 : ∑ x ∈ S1,
      (if boolCubeWeight x % 2 = 0 then (1 : R) else -1) * (boolMonom T x : R) =
      ∑ x ∈ S0,
        -((if boolCubeWeight x % 2 = 0 then (1 : R) else -1) * (boolMonom T x : R)) := by
    refine sum_nbij' flip flip ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S0, S1, mem_filter, mem_univ, true_and] at hx ⊢
      simp [flip, hx]
    · intro x hx
      simp only [S0, S1, mem_filter, mem_univ, true_and] at hx ⊢
      simp [flip, hx]
    · intro x _; exact hflip_inv x
    · intro x _; exact hflip_inv x
    · intro x _
      have := hterm (flip x)
      rw [hflip_inv] at this
      exact this
  rw [hS1, sum_neg_distrib, add_neg_cancel]

private theorem ceil_div_ceil_div_eq (A M B : ℕ) (hM : 1 ≤ M) (hB : 1 ≤ B) :
    ((A + M - 1) / M + B - 1) / B = (A + B * M - 1) / (B * M) := by
  have hBM : 1 ≤ B * M := Nat.mul_pos hB hM
  by_cases hA : A = 0
  · subst hA
    have h1 : (0 + M - 1) / M = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : (0 + B - 1) / B = 0 := Nat.div_eq_of_lt (by omega)
    have h3 : (0 + B * M - 1) / (B * M) = 0 := Nat.div_eq_of_lt (by omega)
    rw [h1, h2, h3]
  · have hA1 : 1 ≤ A := by omega
    have h1 : (A + M - 1) / M = (A - 1) / M + 1 := by
      rw [show A + M - 1 = (A - 1) + M by omega, Nat.add_div_right _ (by omega)]
    have h2 : (A + B * M - 1) / (B * M) = (A - 1) / (B * M) + 1 := by
      rw [show A + B * M - 1 = (A - 1) + B * M by omega, Nat.add_div_right _ (by omega)]
    have h3 : (A - 1) / M + 1 + B - 1 = (A - 1) / M + B := by
      have : (A - 1) / M + 1 + B = (A - 1) / M + B + 1 := by ring
      rw [this, Nat.add_sub_cancel]
    rw [h1, h2, h3, Nat.add_div_right _ (by omega), Nat.div_div_eq_div_mul, mul_comm M B]

/-- **Signed Boolean Ax–Katz theorem over mixed prime powers `ZMod (p ^ e i)`** (after Fleck 1913,
Weisman 1977, Sun–Wan 2007): for every prime `p`, `1 ≤ M`, `1 ≤ e i`, `(P i).totalDegree ≤ d i`,
and `p ^ (e i - 1) * d i ≤ M`,
`(p : ℤ) ^ ((n - ∑ i, (p ^ e i - 1) * d i + (p - 1) * M - 1) / ((p - 1) * M))` divides
`signedBoolZeroSum P`. -/
theorem prime_pow_dvd_signedBoolZeroSum {p n r M : ℕ} [hp : Fact p.Prime] (hM : 1 ≤ M)
    (e d : Fin r → ℕ) (he : ∀ i : Fin r, 1 ≤ e i)
    (P : ∀ i : Fin r, MvPolynomial (Fin n) (ZMod (p ^ e i)))
    (hdeg : ∀ i : Fin r, (P i).totalDegree ≤ d i)
    (hmax : ∀ i : Fin r, p ^ (e i - 1) * d i ≤ M) :
    (p : ℤ) ^ ((n - (∑ i : Fin r, (p ^ e i - 1) * d i) + (p - 1) * M - 1) / ((p - 1) * M)) ∣
      signedBoolZeroSum P := by
  classical
  have hluc : ∀ i : Fin r,
      ∃ (b₀ : Fin (e i) → ℕ) (supp : Fin (e i) → Finset (Finset (Fin n)))
        (b : Fin (e i) → Finset (Fin n) → ℕ),
        (∀ k : Fin (e i), ∀ B ∈ supp k, B.Nonempty ∧ B.card ≤ p ^ k.val * d i) ∧
        ∀ x : Fin n → Bool,
          evalOnBool (P i) x = 0 ↔
            ∀ k : Fin (e i), p ∣ b₀ k + ∑ B ∈ supp k, b k B * boolMonom B x :=
    fun i => lucas_prime_pow_zero_iff (P i) (hdeg i)
  choose b₀ supp b hsupp hzero using hluc
  let J := Σ i : Fin r, Fin (e i)
  let δ : J → ℕ := fun j => p ^ j.snd.val * d j.fst
  have hδ_le : ∀ j : J, δ j ≤ M := fun j => by
    have hlt : j.snd.val ≤ e j.fst - 1 := by
      have := j.snd.isLt
      have := he j.fst
      omega
    exact (Nat.mul_le_mul_right (d j.fst) (Nat.pow_le_pow_right hp.out.pos hlt)).trans (hmax j.fst)
  have hsum_δ : ∑ j : J, (p - 1) * δ j = ∑ i : Fin r, (p ^ e i - 1) * d i := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    simp only [δ]
    have hgeom : (p - 1) * ∑ k : Fin (e i), p ^ k.val = p ^ e i - 1 := by
      rw [Fin.sum_univ_eq_sum_range]
      have h1 : (p - 1) * ∑ k ∈ range (e i), p ^ k =
          (p : ℤ).toNat * 0 + (p ^ e i - 1) := by
        zify [hp.out.one_le, Nat.one_le_pow (e i) p hp.out.pos]
        have := mul_geom_sum (p : ℤ) (e i)
        linarith
      simpa using h1
    calc ∑ k : Fin (e i), (p - 1) * (p ^ k.val * d i)
        = ((p - 1) * ∑ k : Fin (e i), p ^ k.val) * d i := by
          rw [mul_sum, sum_mul]
          refine sum_congr rfl fun k _ => by ring
      _ = (p ^ e i - 1) * d i := by rw [hgeom]
  have hexp : ∀ j : J, ∃ Z : Finset (Finset (Fin n)) → ℤ,
      (∀ 𝒯 ∈ (supp j.fst j.snd).powerset,
        (1 - cycZeta p 1) ^ (𝒯.card - (p - 1)) ∣ (Z 𝒯 : CycPow p 1)) ∧
      ∀ x : Fin n → Bool,
        (if p ∣ b₀ j.fst j.snd + ∑ B ∈ supp j.fst j.snd, b j.fst j.snd B * boolMonom B x
          then (1 : CycPow p 1) else 0) =
          ∑ 𝒯 ∈ (supp j.fst j.snd).powerset,
            (Z 𝒯 : CycPow p 1) * (boolMonom (𝒯.biUnion id) x : CycPow p 1) :=
    fun j => cycP_indicator_expansion (b₀ j.fst j.snd) (supp j.fst j.snd) (b j.fst j.snd)
  choose Z hZdvd hZeq using hexp
  let kExp := (n - ∑ i : Fin r, (p ^ e i - 1) * d i + M - 1) / M
  have hdvd_cyc : (1 - cycZeta p 1) ^ kExp ∣ (signedBoolZeroSum P : CycPow p 1) := by
    have hcast : (signedBoolZeroSum P : CycPow p 1) =
        ∑ x : Fin n → Bool,
          (if boolCubeWeight x % 2 = 0 then (1 : CycPow p 1) else -1) *
            ∏ j : J, (if p ∣ b₀ j.fst j.snd +
              ∑ B ∈ supp j.fst j.snd, b j.fst j.snd B * boolMonom B x
              then (1 : CycPow p 1) else 0) := by
      simp only [signedBoolZeroSum, Int.cast_sum, Int.cast_mul]
      refine sum_congr rfl fun x _ => ?_
      have hsgn : ((if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1 : ℤ) : CycPow p 1) =
          if boolCubeWeight x % 2 = 0 then (1 : CycPow p 1) else -1 := by
        split_ifs <;> simp
      rw [hsgn]
      congr 1
      have hind : (∀ i : Fin r, evalOnBool (P i) x = 0) ↔
          ∀ j : J, p ∣ b₀ j.fst j.snd +
            ∑ B ∈ supp j.fst j.snd, b j.fst j.snd B * boolMonom B x := by
        constructor
        · intro h j; exact (hzero j.fst x).mp (h j.fst) j.snd
        · intro h i; exact (hzero i x).mpr fun k => h ⟨i, k⟩
      by_cases hall : ∀ i : Fin r, evalOnBool (P i) x = 0
      · rw [ite_eq_left hall, Int.cast_one]
        symm
        exact prod_eq_one fun j _ => ite_eq_left (hind.mp hall j)
      · rw [ite_eq_right hall, Int.cast_zero]
        have hnot : ¬ ∀ j : J, p ∣ b₀ j.fst j.snd +
            ∑ B ∈ supp j.fst j.snd, b j.fst j.snd B * boolMonom B x :=
          mt hind.mpr hall
        push Not at hnot
        obtain ⟨j₀, hj₀⟩ := hnot
        symm
        exact prod_eq_zero (mem_univ j₀) (ite_eq_right hj₀)
    rw [hcast]
    have hexpand : ∀ x : Fin n → Bool,
        (if boolCubeWeight x % 2 = 0 then (1 : CycPow p 1) else -1) *
          ∏ j : J, (if p ∣ b₀ j.fst j.snd +
            ∑ B ∈ supp j.fst j.snd, b j.fst j.snd B * boolMonom B x
            then (1 : CycPow p 1) else 0) =
        ∑ f ∈ Fintype.piFinset (fun j : J => (supp j.fst j.snd).powerset),
          (∏ j : J, (Z j (f j) : CycPow p 1)) *
            ((if boolCubeWeight x % 2 = 0 then (1 : CycPow p 1) else -1) *
              (boolMonom (univ.biUnion fun j : J => (f j).biUnion id) x : CycPow p 1)) := by
      intro x
      simp_rw [hZeq _ x]
      rw [Finset.prod_univ_sum, mul_sum]
      refine sum_congr rfl fun f _ => ?_
      rw [prod_mul_distrib, prod_boolMonom_cast univ (fun j => (f j).biUnion id) x]
      ring
    rw [sum_congr rfl fun x _ => hexpand x, sum_comm]
    refine Finset.dvd_sum fun f hf => ?_
    rw [← mul_sum]
    let T := univ.biUnion fun j : J => (f j).biUnion id
    by_cases hT : T = univ
    · refine dvd_mul_of_dvd_left ?_ _
      have hTcard : n ≤ ∑ j : J, (f j).card * δ j := by
        calc n = (univ : Finset (Fin n)).card := by simp
          _ = T.card := by rw [hT]
          _ ≤ ∑ j : J, ((f j).biUnion id).card := card_biUnion_le
          _ ≤ ∑ j : J, (f j).card * δ j := by
            refine sum_le_sum fun j _ => ?_
            have hfj : f j ⊆ supp j.fst j.snd :=
              mem_powerset.mp (Fintype.mem_piFinset.mp hf j)
            calc ((f j).biUnion id).card ≤ ∑ B ∈ f j, B.card := card_biUnion_le
              _ ≤ ∑ _ ∈ f j, δ j := sum_le_sum fun B hB => (hsupp j.fst j.snd B (hfj hB)).right
              _ = (f j).card * δ j := by simp
      have hval : kExp ≤ ∑ j : J, ((f j).card - (p - 1)) := by
        have hstep : ∀ j : J, (f j).card * δ j ≤
            (p - 1) * δ j + ((f j).card - (p - 1)) * M := by
          intro j
          have hc : (f j).card ≤ (p - 1) + ((f j).card - (p - 1)) := by omega
          calc (f j).card * δ j
              ≤ ((p - 1) + ((f j).card - (p - 1))) * δ j := Nat.mul_le_mul_right _ hc
            _ = (p - 1) * δ j + ((f j).card - (p - 1)) * δ j := by ring
            _ ≤ (p - 1) * δ j + ((f j).card - (p - 1)) * M :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ (hδ_le j)) _
        have hsum := hTcard.trans (sum_le_sum fun j _ => hstep j)
        rw [sum_add_distrib, hsum_δ, ← sum_mul] at hsum
        have hsub : n - ∑ i : Fin r, (p ^ e i - 1) * d i ≤
            (∑ j : J, ((f j).card - (p - 1))) * M := by omega
        exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by
          have hcomm : M * (∑ j : J, ((f j).card - (p - 1))) =
              (∑ j : J, ((f j).card - (p - 1))) * M := mul_comm _ _
          omega)
      have hprod_dvd : (1 - cycZeta p 1) ^ (∑ j : J, ((f j).card - (p - 1))) ∣
          ∏ j : J, (Z j (f j) : CycPow p 1) := by
        rw [← prod_pow_eq_pow_sum]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ =>
          hZdvd j (f j) (Fintype.mem_piFinset.mp hf j)
      exact (pow_dvd_pow (1 - cycZeta p 1) hval).trans hprod_dvd
    · rw [sum_sign_boolMonom_eq_zero_of_ne_univ hT, mul_zero]
      exact dvd_zero _
  have href := prime_pow_dvd_of_one_sub_cycZeta_pow_dvd_intCast kExp (signedBoolZeroSum P) hdvd_cyc
  have hexp_eq : (kExp + p - 2) / (p - 1) =
      (n - (∑ i : Fin r, (p ^ e i - 1) * d i) + (p - 1) * M - 1) / ((p - 1) * M) := by
    have h1 : kExp + p - 2 = kExp + (p - 1) - 1 := by
      have := hp.out.two_le; omega
    rw [h1]
    exact ceil_div_ceil_div_eq (n - ∑ i : Fin r, (p ^ e i - 1) * d i) M (p - 1) hM
      (by have := hp.out.two_le; omega)
  rwa [hexp_eq] at href

private theorem card_filter_boolCubeWeight_eq (m w : ℕ) :
    (univ.filter fun x : Fin m → Bool => boolCubeWeight x = w).card = m.choose w := by
  let emb : (Fin m → Bool) ≃ Finset (Fin m) :=
    { toFun := fun x => univ.filter fun v : Fin m => x v = true
      invFun := fun S v => decide (v ∈ S)
      left_inv := fun x => by ext v; simp
      right_inv := fun S => by ext v; simp }
  have hcard : (univ.filter fun x : Fin m → Bool => boolCubeWeight x = w).card =
      (univ.filter fun S : Finset (Fin m) => S.card = w).card := by
    refine card_nbij' emb emb.symm ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_coe, mem_filter] at hx ⊢
      exact ⟨mem_univ _, hx.right⟩
    · intro S hS
      rw [mem_coe, mem_filter] at hS ⊢
      refine ⟨mem_univ _, ?_⟩
      simpa only [boolCubeWeight, emb, Equiv.coe_fn_symm_mk, decide_eq_true_eq,
        filter_mem_eq_inter, univ_inter] using hS.right
    · intro x _; exact emb.left_inv x
    · intro S _; exact emb.right_inv S
  rw [hcard]
  have hpow : (univ.filter fun S : Finset (Fin m) => S.card = w) =
      Finset.powersetCard w (univ : Finset (Fin m)) := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, card_univ, Fintype.card_fin]

private theorem signedBoolZeroSum_single_eq {n q : ℕ} (P : MvPolynomial (Fin n) (ZMod q))
    {p : (Fin n → Bool) → Prop} [DecidablePred p]
    (hiff : ∀ x, evalOnBool P x = 0 ↔ p x) :
    signedBoolZeroSum (m := fun _ : Fin 1 => q) (fun _ => P) =
      ∑ x : Fin n → Bool,
        if p x then (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) else 0 := by
  simp only [signedBoolZeroSum]
  refine sum_congr rfl fun x _ => ?_
  have h : (∀ _ : Fin 1, evalOnBool P x = 0) ↔ p x := by simp [hiff x]
  rw [if_congr h rfl rfl]
  split_ifs <;> ring

private theorem sum_ite_boolCubeWeight_mod_eq_fleckSum (q m c : ℕ) :
    ∑ y : Fin m → Bool,
      (if boolCubeWeight y % q = c % q then
        (if boolCubeWeight y % 2 = 0 then (1 : ℤ) else -1) else 0) =
      fleckSum q m c := by
  simp only [fleckSum]
  have hfib := sum_fiberwise_of_maps_to
    (s := univ) (t := range (m + 1)) (g := fun y : Fin m → Bool => boolCubeWeight y)
    (fun y _ => mem_range.mpr (Nat.lt_succ_of_le (by
      simpa [boolCubeWeight] using card_filter_le (univ : Finset (Fin m)) (fun v => y v = true))))
    (fun y => if boolCubeWeight y % q = c % q then
      (if boolCubeWeight y % 2 = 0 then (1 : ℤ) else -1) else 0)
  rw [← hfib]
  have hbyw : ∀ w ∈ range (m + 1),
      ∑ y ∈ univ.filter (fun y : Fin m → Bool => boolCubeWeight y = w),
        (if boolCubeWeight y % q = c % q then
          (if boolCubeWeight y % 2 = 0 then (1 : ℤ) else -1) else 0) =
      if w % q = c % q then
        (if w % 2 = 0 then (1 : ℤ) else -1) * (m.choose w : ℤ)
      else 0 := by
    intro w _
    by_cases hwm : w % q = c % q
    · rw [ite_eq_left hwm]
      have hinner : ∑ y ∈ univ.filter (fun y : Fin m → Bool => boolCubeWeight y = w),
          (if boolCubeWeight y % q = c % q then
            (if boolCubeWeight y % 2 = 0 then (1 : ℤ) else -1) else 0) =
          ∑ _ ∈ univ.filter (fun y : Fin m → Bool => boolCubeWeight y = w),
            (if w % 2 = 0 then (1 : ℤ) else -1) := by
        refine sum_congr rfl fun y hy => ?_
        rw [(mem_filter.mp hy).right, ite_eq_left hwm]
      rw [hinner, sum_const, nsmul_eq_mul, card_filter_boolCubeWeight_eq, mul_comm]
    · rw [ite_eq_right hwm]
      refine sum_eq_zero fun y hy => ?_
      rw [(mem_filter.mp hy).right, ite_eq_right hwm]
  rw [sum_congr rfl hbyw, ← sum_filter]

/-- **Fleck (1913) and Weisman (1977) congruence:** for every prime `p`, every `e ≥ 1`, and all
`m c : ℕ`, `(p : ℤ) ^ ((m - (p ^ e - 1) + φ - 1) / φ)` divides `fleckSum (p ^ e) m c`, where
`φ = (p - 1) * p ^ (e - 1)`. -/
theorem prime_pow_dvd_fleckSum {p e : ℕ} [hp : Fact p.Prime] (he : 1 ≤ e) (m c : ℕ) :
    let φ := (p - 1) * p ^ (e - 1)
    (p : ℤ) ^ ((m - (p ^ e - 1) + φ - 1) / φ) ∣ fleckSum (p ^ e) m c := by
  intro φ
  have : Fact (1 < p ^ e) := ⟨one_lt_pow₀ hp.out.one_lt (by omega)⟩
  let P : MvPolynomial (Fin m) (ZMod (p ^ e)) := -C (c : ZMod (p ^ e)) + ∑ v : Fin m, X v
  have hdeg : P.totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_neg, totalDegree_C]; exact Nat.zero_le 1
    · refine totalDegree_finsetSum_le fun v _ => ?_
      rw [totalDegree_X]
  have hev : ∀ x : Fin m → Bool,
      evalOnBool P x = 0 ↔ boolCubeWeight x % p ^ e = c % p ^ e := by
    intro x
    have hsum : evalOnBool P x = ((boolCubeWeight x : ℕ) : ZMod (p ^ e)) - (c : ZMod (p ^ e)) := by
      simp only [P, evalOnBool, map_add, map_neg, eval_C, map_sum, eval_X, boolPoint,
        boolCubeWeight, sub_eq_neg_add]
      congr 1
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun v _ => by cases x v <;> simp
    rw [hsum, sub_eq_zero, ZMod.natCast_eq_natCast_iff']
  have hfleck : signedBoolZeroSum (m := fun _ : Fin 1 => p ^ e) (fun _ => P) =
      fleckSum (p ^ e) m c := by
    rw [signedBoolZeroSum_single_eq P hev]
    exact sum_ite_boolCubeWeight_mod_eq_fleckSum (p ^ e) m c
  rw [← hfleck]
  have hmain := prime_pow_dvd_signedBoolZeroSum (p := p) (n := m) (r := 1)
    (M := p ^ (e - 1)) (pow_pos hp.out.pos (e - 1)) (fun _ => e) (fun _ => 1)
    (fun _ => he) (fun _ => P) (fun _ => hdeg) (fun _ => by simp)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul, mul_one,
    φ] using hmain

private noncomputable def cycTrace (p e : ℕ) [hp : Fact p.Prime] :
    CycPow p (p ^ (e - 1)) →+ ℤ :=
  let q := p ^ (e - 1)
  let φ := (p - 1) * q
  have hqpos : 1 ≤ q := pow_pos hp.out.pos _
  { toFun := fun x =>
      let f := cycToPoly p q hp.out.two_le hqpos x
      (φ : ℤ) * f.coeff 0 - (q : ℤ) * ∑ j ∈ Ico 1 (p - 1), f.coeff (j * q)
    map_zero' := by simp
    map_add' := fun x y => by
      simp only [map_add, Polynomial.coeff_add, sum_add_distrib]
      ring }

private theorem cycTrace_zsmul {p e : ℕ} [hp : Fact p.Prime]
    (c : ℤ) (x : CycPow p (p ^ (e - 1))) :
    cycTrace p e ((c : CycPow p (p ^ (e - 1))) * x) = c * cycTrace p e x := by
  have h := map_zsmul (cycTrace p e) c x
  simpa only [zsmul_eq_mul, Int.cast_id] using h

private theorem cycTrace_cycZeta_pow {p e : ℕ} [hp : Fact p.Prime] (he : 1 ≤ e) (s : ℕ) :
    cycTrace p e (cycZeta p (p ^ (e - 1)) ^ s) =
      (if p ^ e ∣ s then (p ^ e : ℤ) else 0) -
        (if p ^ (e - 1) ∣ s then (p ^ (e - 1) : ℤ) else 0) := by
  let q := p ^ (e - 1)
  let φ := (p - 1) * q
  have hqpos : 1 ≤ q := pow_pos hp.out.pos _
  have hpe : p * q = p ^ e := by rw [← pow_succ', show e - 1 + 1 = e by omega]
  have hpe_pos : 0 < p ^ e := pow_pos hp.out.pos e
  let r := s % p ^ e
  have hr_lt : r < p ^ e := Nat.mod_lt s hpe_pos
  have hpow_eq : cycZeta p (p ^ (e - 1)) ^ s = cycZeta p (p ^ (e - 1)) ^ r := by
    have hdiv : p * q * (s / (p * q)) + r = s := by
      dsimp only [r]
      rw [hpe]
      exact Nat.div_add_mod s (p ^ e)
    calc cycZeta p (p ^ (e - 1)) ^ s
        = cycZeta p q ^ (p * q * (s / (p * q)) + r) := by rw [hdiv]
      _ = (cycZeta p q ^ (p * q)) ^ (s / (p * q)) * cycZeta p q ^ r := by rw [pow_add, pow_mul]
      _ = cycZeta p (p ^ (e - 1)) ^ r := by rw [cycZeta_pow_mul_eq_one, one_pow, one_mul]
  have hdvd_pe : p ^ e ∣ s ↔ r = 0 := Nat.dvd_iff_mod_eq_zero
  have hdvd_q : p ^ (e - 1) ∣ s ↔ q ∣ r := by
    have hqd : q ∣ p ^ e := ⟨p, by rw [mul_comm, hpe]⟩
    change q ∣ s ↔ q ∣ s % p ^ e
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd s hqd]
  rw [hpow_eq, if_congr hdvd_pe rfl rfl, if_congr hdvd_q rfl rfl]
  have hmon := monic_cycPowPoly p q hp.out.two_le hqpos
  have hdeg_phi := natDegree_cycPowPoly p q hp.out.two_le hqpos
  have hdeg_lt : ∀ m < φ,
      cycToPoly p (p ^ (e - 1)) hp.out.two_le hqpos (cycZeta p (p ^ (e - 1)) ^ m) =
        Polynomial.X ^ m := by
    intro m hm
    change cycToPoly p q hp.out.two_le hqpos (Ideal.Quotient.mk _ (Polynomial.X ^ m)) = _
    rw [cycToPoly_mk]
    refine (Polynomial.modByMonic_eq_self_iff hmon).mpr ?_
    rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg_phi]
    exact WithBot.coe_lt_coe.mpr hm
  by_cases hr0 : r = 0
  · rw [hr0]
    have h0 : cycToPoly p (p ^ (e - 1)) hp.out.two_le hqpos (cycZeta p (p ^ (e - 1)) ^ 0) =
        Polynomial.X ^ 0 :=
      hdeg_lt 0 (Nat.mul_pos (by have := hp.out.two_le; omega) hqpos)
    dsimp only [cycTrace, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [h0]
    simp only [pow_zero, Polynomial.coeff_one, ↓reduceIte, dvd_zero]
    have hsum0 : ∑ j ∈ Ico 1 (p - 1), (if j * p ^ (e - 1) = 0 then (1 : ℤ) else 0) = 0 := by
      refine sum_eq_zero fun j hj => ite_eq_right ?_
      have hj1 : 1 ≤ j := (mem_Ico.mp hj).left
      have hpos : 0 < j * p ^ (e - 1) := Nat.mul_pos hj1 hqpos
      omega
    rw [hsum0, mul_zero, sub_zero, mul_one]
    have hpeZ : (p ^ e : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hpe.symm
    have hφZ : (φ : ℤ) = ((p : ℤ) - 1) * (q : ℤ) := by
      have := hp.out.one_le
      simp only [φ, Nat.cast_mul, Nat.cast_sub this, Nat.cast_one]
    change (φ : ℤ) = (p ^ e : ℤ) - (q : ℤ)
    linarith
  · rw [ite_eq_right hr0, zero_sub]
    by_cases hr_small : r < φ
    · have htp := hdeg_lt r hr_small
      dsimp only [cycTrace, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [htp]
      simp only [Polynomial.coeff_X_pow]
      rw [ite_eq_right (Ne.symm hr0), mul_zero, zero_sub]
      by_cases hqr : q ∣ r
      · rw [ite_eq_left hqr]
        rcases hqr with ⟨j₀, hj₀⟩
        have hj₀_mem : j₀ ∈ Ico 1 (p - 1) := by
          rw [mem_Ico]
          refine ⟨?_, ?_⟩
          · by_contra h0
            have : j₀ = 0 := by omega
            rw [this, mul_zero] at hj₀
            exact hr0 hj₀
          · have : j₀ * q < (p - 1) * q := by rw [mul_comm, ← hj₀]; exact hr_small
            exact Nat.lt_of_mul_lt_mul_right this
        rw [sum_eq_single j₀]
        · have hj0_eq : j₀ * p ^ (e - 1) = r := by change j₀ * q = r; rw [hj₀, mul_comm]
          rw [ite_eq_left hj0_eq, mul_one, Nat.cast_pow]
        · intro j _ hne
          rw [ite_eq_right]
          intro h
          have h' : j * q = j₀ * q := by
            have h1 : j * q = r := h
            rw [h1, hj₀, mul_comm]
          exact hne (Nat.eq_of_mul_eq_mul_right hqpos h')
        · intro hnot; exact absurd hj₀_mem hnot
      · rw [ite_eq_right hqr, neg_zero]
        have hsum0 : ∑ j ∈ Ico 1 (p - 1), (if j * p ^ (e - 1) = r then (1 : ℤ) else 0) = 0 := by
          refine sum_eq_zero fun j _ => ite_eq_right ?_
          intro h
          exact hqr ⟨j, by rw [← h, mul_comm]⟩
        rw [hsum0, mul_zero, neg_zero]
    · push Not at hr_small
      let t := r - φ
      have ht_lt : t < q := by
        have : φ + q = p ^ e := by
          calc (p - 1) * q + q = (p - 1 + 1) * q := by ring
            _ = p * q := by rw [Nat.sub_add_cancel hp.out.one_le]
            _ = p ^ e := hpe
        omega
      have hred : cycZeta p (p ^ (e - 1)) ^ r =
          -∑ j ∈ range (p - 1), cycZeta p (p ^ (e - 1)) ^ (j * q + t) := by
        have hphi_eq : cycZeta p (p ^ (e - 1)) ^ φ =
            -∑ j ∈ range (p - 1), cycZeta p (p ^ (e - 1)) ^ (j * q) := by
          have h0 : ∑ j ∈ range (p - 1 + 1), cycZeta p q ^ (j * q) = 0 := by
            rw [Nat.sub_add_cancel hp.out.one_le]
            exact cycZeta_sum_eq_zero p q
          rw [sum_range_succ] at h0
          exact eq_neg_of_add_eq_zero_right h0
        calc cycZeta p q ^ r = cycZeta p q ^ φ * cycZeta p q ^ t := by
              rw [← pow_add, show φ + t = r by omega]
          _ = (-(∑ j ∈ range (p - 1), cycZeta p q ^ (j * q))) * cycZeta p q ^ t := by
              rw [hphi_eq]
          _ = -((∑ j ∈ range (p - 1), cycZeta p q ^ (j * q)) * cycZeta p q ^ t) := by ring
          _ = -(∑ j ∈ range (p - 1), cycZeta p q ^ (j * q) * cycZeta p q ^ t) := by
              rw [sum_mul]
          _ = -∑ j ∈ range (p - 1), cycZeta p q ^ (j * q + t) := by
              congr 1
              refine sum_congr rfl fun j _ => (pow_add _ _ _).symm
      have hpoly_eq : cycToPoly p (p ^ (e - 1)) hp.out.two_le hqpos (cycZeta p (p ^ (e - 1)) ^ r) =
          -∑ j ∈ range (p - 1), Polynomial.X ^ (j * q + t) := by
        rw [hred, map_neg, map_sum]
        congr 1
        refine sum_congr rfl fun j hj => hdeg_lt (j * q + t) ?_
        have hj' : j + 1 ≤ p - 1 := mem_range.mp hj
        have hmul : (j + 1) * q ≤ (p - 1) * q := Nat.mul_le_mul_right q hj'
        have hadd : j * q + q = (j + 1) * q := by ring
        change j * q + t < (p - 1) * q
        omega
      dsimp only [cycTrace, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [hpoly_eq]
      simp only [Polynomial.coeff_neg, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
      by_cases ht0 : t = 0
      · have hr_eq : r = φ := by omega
        have hqr : q ∣ r := ⟨p - 1, by rw [hr_eq, mul_comm]⟩
        rw [ite_eq_left hqr]
        have hc0 : ∑ j ∈ range (p - 1), (if 0 = j * q + t then (1 : ℤ) else 0) = 1 := by
          rw [ht0, sum_eq_single 0]
          · simp
          · intro j _ hne
            rw [ite_eq_right]
            have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hne
            have hmul : 1 * q ≤ j * q := Nat.mul_le_mul_right q hj1
            omega
          · intro hnot; exact absurd (mem_range.mpr (by have := hp.out.two_le; omega)) hnot
        have hcj : ∀ j ∈ Ico 1 (p - 1),
            -(∑ k ∈ range (p - 1), (if j * p ^ (e - 1) = k * q + t then (1 : ℤ) else 0)) = -1 := by
          intro j hj
          rw [ht0]
          have hjlt : j < p - 1 := (mem_Ico.mp hj).right
          rw [sum_eq_single j]
          · simp [q]
          · intro k _ hne; rw [ite_eq_right]; intro h
            have h' : j * q = k * q := by omega
            exact hne (Nat.eq_of_mul_eq_mul_right hqpos h').symm
          · intro hnot; exact absurd (mem_range.mpr hjlt) hnot
        rw [hc0, sum_congr rfl hcj, sum_const, Nat.card_Ico, nsmul_eq_mul]
        have hp2 := hp.out.two_le
        have hφZ : (φ : ℤ) = ((p : ℤ) - 1) * (q : ℤ) := by
          simp only [φ, Nat.cast_mul, Nat.cast_sub hp.out.one_le, Nat.cast_one]
        have hicoZ : ((p - 1 - 1 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
        change (φ : ℤ) * -1 - (q : ℤ) * (((p - 1 - 1 : ℕ) : ℤ) * -1) = -(q : ℤ)
        rw [hφZ, hicoZ]
        ring
      · have hqr : ¬ q ∣ r := by
          intro h
          have h1 : q ∣ φ := ⟨p - 1, by rw [mul_comm]⟩
          have h2 : q ∣ t := Nat.dvd_sub h h1
          exact absurd (Nat.le_of_dvd (by omega) h2) (not_le.mpr ht_lt)
        rw [ite_eq_right hqr, neg_zero]
        have hc0 : ∑ j ∈ range (p - 1), (if 0 = j * q + t then (1 : ℤ) else 0) = 0 :=
          sum_eq_zero fun j _ => ite_eq_right (by omega)
        have hcj : ∀ j ∈ Ico 1 (p - 1),
            -(∑ k ∈ range (p - 1), (if j * p ^ (e - 1) = k * q + t then (1 : ℤ) else 0)) = 0 := by
          intro j _
          rw [neg_eq_zero]
          refine sum_eq_zero fun k _ => ite_eq_right ?_
          intro h
          have hmod := congr_arg (· % q) h
          change j * q % q = (k * q + t) % q at hmod
          rw [Nat.mul_mod_left, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht_lt] at hmod
          exact ht0 hmod.symm
        rw [hc0, sum_congr rfl hcj]
        simp

private theorem one_sub_cycZeta_pow_eq_sum_fleckSum {p e : ℕ} [hp : Fact p.Prime] (he : 1 ≤ e)
    (m : ℕ) :
    (1 - cycZeta p (p ^ (e - 1))) ^ m =
      ∑ c ∈ range (p ^ e), (fleckSum (p ^ e) m c : CycPow p (p ^ (e - 1))) *
        cycZeta p (p ^ (e - 1)) ^ c := by
  let q := p ^ (e - 1)
  let ζ := cycZeta p q
  have hpe : p * q = p ^ e := by rw [← pow_succ', show e - 1 + 1 = e by omega]
  have hpe_pos : 0 < p ^ e := pow_pos hp.out.pos e
  have hbin : (1 - ζ) ^ m =
      ∑ w ∈ range (m + 1),
        (((if w % 2 = 0 then (1 : ℤ) else -1) * (m.choose w : ℤ) : ℤ) : CycPow p q) * ζ ^ w := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine sum_congr rfl fun w _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul ζ, mul_pow]
    have hsq : (-1 : CycPow p q) ^ 2 = 1 := by ring
    have hpow : (-1 : CycPow p q) ^ w = if w % 2 = 0 then 1 else -1 := by
      rcases Nat.even_or_odd' w with ⟨k, rfl | rfl⟩
      · rw [pow_mul, hsq, one_pow, ite_eq_left (by omega)]
      · rw [pow_add, pow_mul, hsq, one_pow, one_mul, pow_one, ite_eq_right (by omega)]
    rw [hpow, Int.cast_mul, Int.cast_natCast]
    by_cases hw : w % 2 = 0
    · rw [ite_eq_left hw, ite_eq_left hw, Int.cast_one]; ring
    · rw [ite_eq_right hw, ite_eq_right hw, Int.cast_neg, Int.cast_one]; ring
  rw [hbin]
  have hfib := sum_fiberwise_of_maps_to (s := range (m + 1)) (t := range (p ^ e))
    (g := fun w => w % p ^ e) (fun w _ => mem_range.mpr (Nat.mod_lt w hpe_pos))
    (fun w =>
      (((if w % 2 = 0 then (1 : ℤ) else -1) * (m.choose w : ℤ) : ℤ) : CycPow p q) * ζ ^ w)
  rw [← hfib]
  refine sum_congr rfl fun c hc => ?_
  have hc_lt : c < p ^ e := mem_range.mp hc
  simp only [fleckSum, Nat.mod_eq_of_lt hc_lt, Int.cast_sum, sum_mul]
  refine sum_congr rfl fun w hw => ?_
  have hwm : w % p ^ e = c := (mem_filter.mp hw).right
  have hζw : ζ ^ w = ζ ^ c := by
    have hdiv : p * q * (w / (p * q)) + c = w := by
      rw [hpe, ← hwm]
      exact Nat.div_add_mod w (p ^ e)
    calc ζ ^ w = ζ ^ (p * q * (w / (p * q)) + c) := by rw [hdiv]
      _ = (ζ ^ (p * q)) ^ (w / (p * q)) * ζ ^ c := by rw [pow_add, pow_mul]
      _ = ζ ^ c := by rw [cycZeta_pow_mul_eq_one, one_pow, one_mul]
  rw [hζw]

/-- **Unit-exactness of Fleck–Weisman's congruence:** for every prime `p`, every `e ≥ 1`, and every
`m : ℕ`, there exists a residue `c < p ^ e` for which `fleckSum (p ^ e) m c` is not divisible by
`(p : ℤ) ^ (μ + 1)`. -/
theorem exists_fleckSum_not_prime_pow_succ_dvd {p e : ℕ} [hp : Fact p.Prime] (he : 1 ≤ e) (m : ℕ) :
    let φ := (p - 1) * p ^ (e - 1)
    let μ := (m - (p ^ e - 1) + φ - 1) / φ
    ∃ c < p ^ e, ¬ (p : ℤ) ^ (μ + 1) ∣ fleckSum (p ^ e) m c := by
  intro φ μ
  have hpe_pos : 0 < p ^ e := pow_pos hp.out.pos e
  have hqpos : 1 ≤ p ^ (e - 1) := pow_pos hp.out.pos (e - 1)
  have hφ_pos : 1 ≤ φ := Nat.mul_pos (by have := hp.out.two_le; omega) hqpos
  by_cases hsmall : m < p ^ e
  · refine ⟨0, hpe_pos, ?_⟩
    have hμ0 : μ = 0 := by
      have h1 : m - (p ^ e - 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
      simp only [μ, h1, zero_add]
      exact Nat.div_eq_of_lt (by omega)
    have hfl : fleckSum (p ^ e) m 0 = 1 := by
      simp only [fleckSum, Nat.zero_mod]
      rw [sum_eq_single 0]
      · simp
      · intro w hw hne
        have hw1 := mem_range.mp (mem_filter.mp hw).left
        have hw2 := (mem_filter.mp hw).right
        have : w % p ^ e = w := Nat.mod_eq_of_lt (by omega)
        exact absurd (this.symm.trans hw2) hne
      · intro hnot
        have hmem : 0 ∈ (range (m + 1)).filter (fun w => w % p ^ e = 0) :=
          mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ m), Nat.zero_mod (p ^ e)⟩
        exact absurd hmem hnot
    rw [hμ0, zero_add, pow_one, hfl]
    intro hdvd
    have := Int.le_of_dvd zero_lt_one hdvd
    have := hp.out.two_le
    omega
  · push Not at hsmall
    by_contra hall
    push Not at hall
    let q := p ^ (e - 1)
    let ζ := cycZeta p q
    have hpe : p * q = p ^ e := by rw [← pow_succ', show e - 1 + 1 = e by omega]
    have hφ_add : φ + q = p ^ e := by
      calc (p - 1) * q + q = (p - 1 + 1) * q := by ring
        _ = p * q := by rw [Nat.sub_add_cancel hp.out.one_le]
        _ = p ^ e := hpe
    have hμ_eq : μ = (m - q) / φ := by
      simp only [μ]
      congr 1
      omega
    have hμ_pos : 1 ≤ μ := by
      rw [hμ_eq]
      exact (Nat.le_div_iff_mul_le hφ_pos).mpr (by omega)
    have hm_le : m ≤ (μ + 1) * φ + (q - 1) := by
      have hdiv := Nat.div_add_mod (m - q) φ
      have hlt := Nat.mod_lt (m - q) hφ_pos
      rw [← hμ_eq] at hdiv
      have : m - q < (μ + 1) * φ := by nlinarith
      omega
    let k := (μ + 1) * φ + (q - 1) - m
    obtain ⟨u, _, hpu⟩ := prime_eq_one_sub_cycZeta_pow_mul_unit (p := p) (e := e) he
    let α : CycPow p q := u ^ (μ + 1) * ζ ^ (p ^ e - q) * (1 - ζ) ^ k
    have hprod : α * (1 - ζ) ^ m =
        ((p : CycPow p q) ^ (μ + 1)) * (ζ ^ (p ^ e - q) * (1 - ζ) ^ (q - 1)) := by
      calc α * (1 - ζ) ^ m
          = u ^ (μ + 1) * ζ ^ (p ^ e - q) * (1 - ζ) ^ (k + m) := by rw [pow_add]; ring
        _ = u ^ (μ + 1) * ζ ^ (p ^ e - q) * (1 - ζ) ^ ((μ + 1) * φ + (q - 1)) := by
            rw [Nat.sub_add_cancel hm_le]
        _ = ((1 - ζ) ^ φ * u) ^ (μ + 1) * (ζ ^ (p ^ e - q) * (1 - ζ) ^ (q - 1)) := by
            rw [pow_add, mul_pow, pow_mul]; ring
        _ = (p : CycPow p q) ^ (μ + 1) * (ζ ^ (p ^ e - q) * (1 - ζ) ^ (q - 1)) := by rw [← hpu]
    have hlhs : cycTrace p e (α * (1 - ζ) ^ m) = -(p : ℤ) ^ (μ + e) := by
      rw [hprod]
      have hcast : (p : CycPow p q) ^ (μ + 1) = (((p : ℤ) ^ (μ + 1) : ℤ) : CycPow p q) := by
        simp
      rw [hcast, cycTrace_zsmul]
      have hbin : ζ ^ (p ^ e - q) * (1 - ζ) ^ (q - 1) =
          ∑ j ∈ range q,
            (((-1 : ℤ) ^ j * ((q - 1).choose j : ℤ) : ℤ) : CycPow p q) * ζ ^ (p ^ e - q + j) := by
        rw [sub_eq_add_neg, add_comm, add_pow, mul_sum]
        rw [show q - 1 + 1 = q by omega]
        refine sum_congr rfl fun j _ => ?_
        rw [one_pow, mul_one, neg_eq_neg_one_mul ζ, mul_pow, Int.cast_mul, Int.cast_pow,
          Int.cast_neg, Int.cast_one, Int.cast_natCast, pow_add]
        ring
      rw [hbin, map_sum]
      have hterm : ∀ j ∈ range q,
          cycTrace p e
            (((((-1 : ℤ) ^ j * ((q - 1).choose j : ℤ) : ℤ) : CycPow p q)) *
              ζ ^ (p ^ e - q + j)) = if j = 0 then -(q : ℤ) else 0 := by
        intro j hj
        have hjlt : j < q := mem_range.mp hj
        rw [cycTrace_zsmul, cycTrace_cycZeta_pow he]
        have hnot_pe : ¬ p ^ e ∣ p ^ e - q + j := by
          intro h
          have hpos : 0 < p ^ e - q + j := by omega
          have := Nat.le_of_dvd hpos h
          omega
        rw [ite_eq_right hnot_pe, zero_sub]
        have hpe_sub_q : p ^ e - q = (p - 1) * q := by
          change p ^ e - q = φ
          omega
        by_cases hj0 : j = 0
        · subst hj0
          have hqd : p ^ (e - 1) ∣ p ^ e - q + 0 := by
            change q ∣ p ^ e - q + 0
            rw [add_zero, hpe_sub_q]
            exact dvd_mul_left q (p - 1)
          rw [ite_eq_left hqd]
          simp [q]
        · have hnot_q : ¬ p ^ (e - 1) ∣ p ^ e - q + j := by
            intro h
            have h1 : q ∣ p ^ e - q := by
              rw [hpe_sub_q]
              exact dvd_mul_left q (p - 1)
            have h2 : q ∣ j := (Nat.dvd_add_right h1).mp h
            exact absurd (Nat.le_of_dvd (by omega) h2) (not_le.mpr hjlt)
          rw [ite_eq_right hnot_q, ite_eq_right hj0]
          simp
      rw [sum_congr rfl hterm, sum_ite_eq' (range q) 0, ite_eq_left (mem_range.mpr hqpos)]
      have hpow_e : (p : ℤ) ^ (μ + 1) * (q : ℤ) = (p : ℤ) ^ (μ + e) := by
        simp only [q, Nat.cast_pow, ← pow_add]
        congr 1
        omega
      linarith
    have hrhs_dvd : (p : ℤ) ^ (μ + e + 1) ∣ cycTrace p e (α * (1 - ζ) ^ m) := by
      let f := cycToPoly p q hp.out.two_le hqpos α
      have hα : α = ∑ a ∈ range (f.natDegree + 1), (f.coeff a : CycPow p q) * ζ ^ a := by
        have hmk : Ideal.Quotient.mk (Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ))) f = α :=
          cycToPoly_mk_self p q hp.out.two_le hqpos α
        rw [← hmk]
        conv_lhs => rw [f.as_sum_range]
        rw [map_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
      rw [hα, one_sub_cycZeta_pow_eq_sum_fleckSum he m, sum_mul, map_sum]
      refine Finset.dvd_sum fun a _ => ?_
      rw [mul_sum, map_sum]
      have hsplit : ∑ c ∈ range (p ^ e),
          cycTrace p e ((f.coeff a : CycPow p q) * ζ ^ a *
            ((fleckSum (p ^ e) m c : CycPow p q) * ζ ^ c)) =
          f.coeff a * ((p ^ e : ℤ) *
              ∑ c ∈ (range (p ^ e)).filter (fun c => p ^ e ∣ a + c), fleckSum (p ^ e) m c -
            (q : ℤ) *
              ∑ c ∈ (range (p ^ e)).filter (fun c => q ∣ a + c), fleckSum (p ^ e) m c) := by
        have h1 : ∀ c ∈ range (p ^ e),
            cycTrace p e ((f.coeff a : CycPow p q) * ζ ^ a *
              ((fleckSum (p ^ e) m c : CycPow p q) * ζ ^ c)) =
            f.coeff a * ((if p ^ e ∣ a + c then (p ^ e : ℤ) * fleckSum (p ^ e) m c else 0) -
              (if q ∣ a + c then (q : ℤ) * fleckSum (p ^ e) m c else 0)) := by
          intro c _
          have hrearr : (f.coeff a : CycPow p q) * ζ ^ a *
              ((fleckSum (p ^ e) m c : CycPow p q) * ζ ^ c) =
              ((f.coeff a * fleckSum (p ^ e) m c : ℤ) : CycPow p q) * ζ ^ (a + c) := by
            rw [Int.cast_mul, pow_add]; ring
          rw [hrearr, cycTrace_zsmul, cycTrace_cycZeta_pow he]
          change (f.coeff a * fleckSum (p ^ e) m c) *
            ((if p ^ e ∣ a + c then (p ^ e : ℤ) else 0) -
              (if q ∣ a + c then (q : ℤ) else 0)) = _
          split_ifs <;> ring
        rw [sum_congr rfl h1, ← mul_sum, sum_sub_distrib, ← sum_filter, ← sum_filter,
          ← mul_sum, ← mul_sum]
      rw [hsplit]
      refine dvd_mul_of_dvd_right (dvd_sub ?_ ?_) _
      · have h1 : (p : ℤ) ^ (μ + 1) ∣
            ∑ c ∈ (range (p ^ e)).filter (fun c => p ^ e ∣ a + c), fleckSum (p ^ e) m c :=
          Finset.dvd_sum fun c hc => hall c (mem_range.mp (mem_filter.mp hc).left)
        have h2 : (p : ℤ) ^ (μ + e + 1) = (p ^ e : ℤ) * (p : ℤ) ^ (μ + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [h2]
        exact mul_dvd_mul_left _ h1
      · let ra := (q - a % q) % q
        have hagg : ∑ c ∈ (range (p ^ e)).filter (fun c => q ∣ a + c), fleckSum (p ^ e) m c =
            fleckSum q m ra := by
          have hcond : ∀ c ∈ range (p ^ e), q ∣ a + c ↔ c % q = ra % q := by
            intro c _
            have hlt : a % q < q := Nat.mod_lt a hqpos
            have hram : ra % q = ra := Nat.mod_mod _ _
            rw [hram]
            constructor
            · intro hdvd
              have h0 : (a % q + c % q) % q = 0 := by
                rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd hdvd
              by_cases ha0 : a % q = 0
              · simp only [ra, ha0, Nat.sub_zero, Nat.mod_self]
                simp only [ha0, zero_add, Nat.mod_mod] at h0
                exact h0
              · have h1 : ra = q - a % q := Nat.mod_eq_of_lt (by omega)
                rw [h1]
                have hclt : c % q < q := Nat.mod_lt c hqpos
                have hdiv := Nat.div_add_mod (a % q + c % q) q
                rw [h0, add_zero] at hdiv
                have hge1 : 1 ≤ (a % q + c % q) / q := by
                  by_contra hlt1
                  have h0' : (a % q + c % q) / q = 0 := Nat.eq_zero_of_le_zero (by
                    have := Nat.zero_le ((a % q + c % q) / q); omega)
                  rw [h0', mul_zero] at hdiv
                  omega
                have hlt2 : (a % q + c % q) / q < 2 := by
                  rw [Nat.div_lt_iff_lt_mul hqpos]
                  omega
                have hq1 : (a % q + c % q) / q = 1 := by omega
                rw [hq1, mul_one] at hdiv
                omega
            · intro hmod
              rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
              by_cases ha0 : a % q = 0
              · simp [ra, ha0]
              · have h1 : ra = q - a % q := Nat.mod_eq_of_lt (by omega)
                rw [h1, Nat.add_sub_of_le (Nat.le_of_lt hlt), Nat.mod_self]
          simp only [fleckSum]
          have hfib := sum_fiberwise_of_maps_to
            (s := (range (m + 1)).filter (fun w => w % q = ra % q))
            (t := (range (p ^ e)).filter (fun c => q ∣ a + c))
            (g := fun w => w % p ^ e)
            (fun w hw => by
              rw [mem_filter]
              refine ⟨mem_range.mpr (Nat.mod_lt w hpe_pos), ?_⟩
              rw [hcond (w % p ^ e) (mem_range.mpr (Nat.mod_lt w hpe_pos))]
              have hqd : q ∣ p ^ e := ⟨p, by rw [mul_comm, hpe]⟩
              rw [Nat.mod_mod_of_dvd w hqd]
              exact (mem_filter.mp hw).right)
            (fun w => (if w % 2 = 0 then (1 : ℤ) else -1) * (m.choose w : ℤ))
          rw [← hfib]
          refine sum_congr rfl fun c hc => ?_
          have hclt : c < p ^ e := mem_range.mp (mem_filter.mp hc).left
          have hcq : c % q = ra % q := (hcond c (mem_filter.mp hc).left).mp
            (mem_filter.mp hc).right
          congr 1
          ext w
          simp only [mem_filter, Nat.mod_eq_of_lt hclt]
          constructor
          · rintro ⟨hw, hwm⟩
            have hqd : q ∣ p ^ e := ⟨p, by rw [mul_comm, hpe]⟩
            exact ⟨⟨hw, by rw [← Nat.mod_mod_of_dvd w hqd, hwm, hcq]⟩, hwm⟩
          · rintro ⟨⟨hw, _⟩, hwm⟩
            exact ⟨hw, hwm⟩
        rw [hagg]
        by_cases he1 : e = 1
        · subst he1
          have hq1 : q = 1 := by simp [q]
          rw [hq1]
          have hfl0 : fleckSum 1 m ra = 0 := by
            simp only [fleckSum, Nat.mod_one, filter_true]
            have hmpos : 1 ≤ m := by have := hp.out.two_le; omega
            have hbin : ((1 : ℤ) + (-1)) ^ m =
                ∑ w ∈ range (m + 1), (if w % 2 = 0 then (1 : ℤ) else -1) * (m.choose w : ℤ) := by
              rw [add_comm, add_pow]
              refine sum_congr rfl fun w _ => ?_
              rw [one_pow, mul_one]
              congr 1
              rcases Nat.even_or_odd' w with ⟨k, rfl | rfl⟩
              · simp [pow_mul]
              · simp [pow_add, pow_mul]
            rw [← hbin, add_neg_cancel, zero_pow (by omega)]
          rw [hfl0, mul_zero]
          exact dvd_zero _
        · have he2 : 1 ≤ e - 1 := by omega
          have hprev := prime_pow_dvd_fleckSum (p := p) (e := e - 1) he2 m ra
          let φ' := (p - 1) * p ^ (e - 1 - 1)
          let μ' := (m - (p ^ (e - 1) - 1) + φ' - 1) / φ'
          have hφ_rel : φ = p * φ' := by
            simp only [φ, φ']
            have : p ^ (e - 1) = p * p ^ (e - 1 - 1) := by
              rw [← pow_succ', show e - 1 - 1 + 1 = e - 1 by omega]
            rw [this]; ring
          have hφ'_pos : 1 ≤ φ' :=
            Nat.mul_pos (by have := hp.out.two_le; omega) (pow_pos hp.out.pos (e - 1 - 1))
          have hμ'_ge : μ + 2 ≤ μ' := by
            have hmq : μ * φ ≤ m - q := by
              rw [hμ_eq]
              exact Nat.div_mul_le_self (m - q) φ
            have hnum : (μ * p + 1) * φ' ≤ m - (q - 1) + φ' - 1 := by
              have hq1 : 1 ≤ q := hqpos
              have : m - (q - 1) + φ' - 1 = (m - q) + φ' := by omega
              rw [this, hφ_rel] at *
              nlinarith
            have hle1 : μ * p + 1 ≤ μ' :=
              (Nat.le_div_iff_mul_le hφ'_pos).mpr hnum
            have : 2 ≤ p := hp.out.two_le
            nlinarith
          have hdiv_fl : (p : ℤ) ^ (μ + 2) ∣ fleckSum q m ra :=
            (pow_dvd_pow (p : ℤ) hμ'_ge).trans hprev
          have hpow_eq : (p : ℤ) ^ (μ + e + 1) = (q : ℤ) * (p : ℤ) ^ (μ + 2) := by
            simp only [q, Nat.cast_pow, ← pow_add]
            congr 1
            omega
          rw [hpow_eq]
          exact mul_dvd_mul_left _ hdiv_fl
    rw [hlhs] at hrhs_dvd
    have habs : p ^ (μ + e + 1) ∣ p ^ (μ + e) := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hrhs_dvd
      simpa only [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast] using h1
    have hle := Nat.le_of_dvd (pow_pos hp.out.pos (μ + e)) habs
    have hlt : p ^ (μ + e) < p ^ (μ + e + 1) :=
      Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self _)
    omega

private theorem ceil_div_block_eq (n d A B : ℕ) (hd : 1 ≤ d) (hB : 1 ≤ B) :
    ((n + d - 1) / d - A + B - 1) / B = (n - A * d + B * d - 1) / (B * d) := by
  have hBd : 1 ≤ B * d := Nat.mul_pos hB hd
  by_cases hle : n ≤ A * d
  · have h1 : n - A * d = 0 := Nat.sub_eq_zero_of_le hle
    have h2 : (n + d - 1) / d ≤ A := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      have hcomm : A * d = d * A := mul_comm A d
      omega
    have h3 : (n + d - 1) / d - A = 0 := Nat.sub_eq_zero_of_le h2
    rw [h1, h3, zero_add, zero_add, Nat.div_eq_of_lt (by omega),
      Nat.div_eq_of_lt (by omega)]
  · push Not at hle
    let k := n - A * d
    have hk : 1 ≤ k := by omega
    have hn : n = A * d + k := by omega
    have hm : (n + d - 1) / d = A + (k - 1) / d + 1 := by
      have hrew : A * d + k + d - 1 = (k - 1) + (A + 1) * d := by
        have hmul : (A + 1) * d = A * d + d := by ring
        omega
      rw [hn, hrew, Nat.add_mul_div_right _ _ (by omega)]
      ring
    have hlhs : ((n + d - 1) / d - A + B - 1) / B = (k - 1) / (d * B) + 1 := by
      have h0 : 0 ≤ (k - 1) / d := Nat.zero_le _
      have hrew : A + (k - 1) / d + 1 - A + B - 1 = (k - 1) / d + B := by omega
      rw [hm, hrew, Nat.add_div_right _ (by omega), Nat.div_div_eq_div_mul]
    have hrhs : (n - A * d + B * d - 1) / (B * d) = (k - 1) / (B * d) + 1 := by
      have hrew : n - A * d + B * d - 1 = (k - 1) + B * d := by
        change k + B * d - 1 = k - 1 + B * d
        omega
      rw [hrew, Nat.add_div_right _ (by omega)]
    rw [hlhs, hrhs, mul_comm d B]

private theorem sum_sign_block_or_fiber {n m : ℕ}
    (B : Fin m → Finset (Fin n))
    (hdisj : ∀ t₁ t₂ : Fin m, t₁ ≠ t₂ → Disjoint (B t₁) (B t₂))
    (hcov : ∀ v : Fin n, ∃ t : Fin m, v ∈ B t)
    (hne : ∀ t : Fin m, (B t).Nonempty)
    (y : Fin m → Bool) :
    ∑ x ∈ univ.filter (fun x : Fin n → Bool =>
      ∀ t : Fin m, decide (∃ v ∈ B t, x v = true) = y t),
      (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) =
    if boolCubeWeight y % 2 = 0 then (1 : ℤ) else -1 := by
  classical
  have hpart : ∀ x : Fin n → Bool,
      (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) =
        ∏ t : Fin m, (-1 : ℤ) ^ ((B t).filter fun v => x v = true).card := by
    intro x
    have hpow : (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) =
        (-1 : ℤ) ^ boolCubeWeight x := by
      rcases Nat.even_or_odd' (boolCubeWeight x) with ⟨k, hk | hk⟩
      · rw [hk, pow_mul, neg_one_sq, one_pow, ite_eq_left (by omega)]
      · rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, ite_eq_right (by omega)]
    have hwt_eq : boolCubeWeight x = ∑ t : Fin m, ((B t).filter fun v => x v = true).card := by
      simp only [boolCubeWeight]
      have huniv : (univ : Finset (Fin n)) = univ.biUnion B := by
        ext v
        simp only [mem_univ, mem_biUnion, true_and, true_iff]
        exact hcov v
      conv_lhs => rw [huniv, filter_biUnion]
      exact card_biUnion fun t₁ _ t₂ _ hne' =>
        Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hdisj t₁ t₂ hne')
    rw [hpow, hwt_eq, prod_pow_eq_pow_sum]
  rw [sum_congr rfl fun x _ => hpart x]
  have huniq : ∀ (v : Fin n) (t : Fin m), v ∈ B t → (hcov v).choose = t := by
    intro v t hv
    by_contra hne'
    exact Finset.disjoint_left.mp (hdisj _ _ hne') (hcov v).choose_spec hv
  let equiv : (Fin n → Bool) ≃ ∀ t : Fin m, {v : Fin n // v ∈ B t} → Bool :=
    { toFun := fun x t v => x v.val
      invFun := fun f v => f (hcov v).choose ⟨v, (hcov v).choose_spec⟩
      left_inv := fun x => by ext v; rfl
      right_inv := fun f => by
        funext t ⟨v, hv⟩
        dsimp only
        have ht : (hcov v).choose = t := huniq v t hv
        have hstep : ∀ (t' : Fin m) (ht' : t' = t) (hmem : v ∈ B t'),
            f t' ⟨v, hmem⟩ = f t ⟨v, hv⟩ := by
          rintro _ rfl _
          rfl
        exact hstep (hcov v).choose ht (hcov v).choose_spec }
  let fiber := fun t : Fin m =>
    (univ : Finset ({v : Fin n // v ∈ B t} → Bool)).filter
      (fun g => decide (∃ v : {v : Fin n // v ∈ B t}, g v = true) = y t)
  have hsum_eq :
      ∑ x ∈ univ.filter (fun x : Fin n → Bool =>
        ∀ t : Fin m, decide (∃ v ∈ B t, x v = true) = y t),
        ∏ t : Fin m, (-1 : ℤ) ^ ((B t).filter fun v => x v = true).card =
      ∑ f ∈ Fintype.piFinset fiber,
        ∏ t : Fin m,
          (-1 : ℤ) ^ (univ.filter fun v : {v : Fin n // v ∈ B t} => f t v = true).card := by
    refine sum_nbij' equiv equiv.symm ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Fintype.mem_piFinset]
      intro t
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have h := (mem_filter.mp hx).right t
      simpa [equiv] using h
    · intro f hf
      rw [mem_filter]
      refine ⟨mem_univ _, fun t => ?_⟩
      have h := (mem_filter.mp (Fintype.mem_piFinset.mp hf t)).right
      have hval : ∀ (v : Fin n) (hv : v ∈ B t), equiv.symm f v = f t ⟨v, hv⟩ := by
        intro v hv
        exact congr_fun (congr_fun (equiv.right_inv f) t) ⟨v, hv⟩
      have heq : (∃ v ∈ B t, equiv.symm f v = true) ↔
          ∃ v : {v : Fin n // v ∈ B t}, f t v = true := by
        constructor
        · rintro ⟨v, hv, hxv⟩; exact ⟨⟨v, hv⟩, (hval v hv).symm.trans hxv⟩
        · rintro ⟨⟨v, hv⟩, hfv⟩; exact ⟨v, hv, (hval v hv).trans hfv⟩
      simpa only [heq] using h
    · intro x _; exact equiv.left_inv x
    · intro f _; exact equiv.right_inv f
    · intro x _
      refine prod_congr rfl fun t _ => ?_
      congr 1
      refine card_nbij'
        (fun v => if h : v ∈ B t then ⟨v, h⟩ else ⟨(hne t).choose, (hne t).choose_spec⟩)
        (fun v => v.val) ?_ ?_ ?_ ?_
      · intro v hv
        rw [mem_coe, mem_filter] at hv ⊢
        simp [equiv, hv.left, hv.right]
      · intro v hv
        rw [mem_coe, mem_filter] at hv ⊢
        exact ⟨v.property, hv.right⟩
      · intro v hv
        rw [mem_coe, mem_filter] at hv
        simp [hv.left]
      · intro v _
        simp [v.property]
  have hprod_sum :
      ∏ t : Fin m,
        ∑ g ∈ fiber t,
          (-1 : ℤ) ^ (univ.filter fun v : {v : Fin n // v ∈ B t} => g v = true).card =
      ∑ f ∈ Fintype.piFinset fiber,
        ∏ t : Fin m,
          (-1 : ℤ) ^ (univ.filter fun v : {v : Fin n // v ∈ B t} => f t v = true).card :=
    Finset.prod_univ_sum fiber _
  rw [hsum_eq, ← hprod_sum]
  have hfac : ∀ t : Fin m,
      ∑ g ∈ fiber t,
        (-1 : ℤ) ^ (univ.filter fun v : {v : Fin n // v ∈ B t} => g v = true).card =
      (-1 : ℤ) ^ (if y t = true then 1 else 0) := by
    intro t
    cases hyt : y t
    · have hsingle : fiber t = {fun _ => false} := by
        ext g
        simp only [fiber, hyt, mem_filter, mem_univ, true_and, mem_singleton,
          decide_eq_false_iff_not, not_exists]
        constructor
        · intro h; ext v; cases hg : g v <;> simp_all
        · rintro rfl v; simp
      rw [hsingle, sum_singleton]
      simp
    · have htotal : ∑ g : {v : Fin n // v ∈ B t} → Bool,
          (-1 : ℤ) ^ (univ.filter fun v : {v : Fin n // v ∈ B t} => g v = true).card = 0 := by
        have h1 : ∀ g : {v : Fin n // v ∈ B t} → Bool,
            (-1 : ℤ) ^ (univ.filter fun v : {v : Fin n // v ∈ B t} => g v = true).card =
              ∏ v : {v : Fin n // v ∈ B t}, if g v = true then (-1 : ℤ) else 1 := by
          intro g
          rw [prod_ite, prod_const, prod_const_one, mul_one]
        simp_rw [h1]
        have hps :
            ∏ v : {v : Fin n // v ∈ B t}, ∑ b : Bool, (if b = true then (-1 : ℤ) else 1) =
              ∑ g : {v : Fin n // v ∈ B t} → Bool,
                ∏ v : {v : Fin n // v ∈ B t}, if g v = true then (-1 : ℤ) else 1 :=
          Fintype.prod_sum (fun (_ : {v : Fin n // v ∈ B t}) (b : Bool) =>
            if b = true then (-1 : ℤ) else 1)
        rw [← hps]
        obtain ⟨v₀, hv₀⟩ := hne t
        refine prod_eq_zero (mem_univ ⟨v₀, hv₀⟩) ?_
        simp
      have hcompl : fiber t = univ.erase (fun _ => false) := by
        ext g
        simp only [fiber, hyt, mem_filter, mem_univ, true_and, mem_erase, ne_eq,
          decide_eq_true_eq, and_true]
        constructor
        · rintro ⟨v, hv⟩ hfalse
          have hfv := congr_fun hfalse v
          simp [hv] at hfv
        · intro hne_f
          by_contra hnone
          push Not at hnone
          apply hne_f
          funext v
          cases hgv : g v
          · rfl
          · exact absurd hgv (hnone v)
      rw [hcompl]
      have hadd := add_sum_erase (univ : Finset ({v : Fin n // v ∈ B t} → Bool))
        (fun g => (-1 : ℤ) ^ (univ.filter fun v => g v = true).card) (mem_univ (fun _ => false))
      rw [htotal] at hadd
      have hzero : (-1 : ℤ) ^ (univ.filter fun v : {v : Fin n // v ∈ B t} => false = true).card =
          1 := by simp
      rw [hzero] at hadd
      simp only [↓reduceIte, pow_one]
      linarith
  rw [prod_congr rfl fun t _ => hfac t, prod_pow_eq_pow_sum]
  have hwt : ∑ t : Fin m, (if y t = true then 1 else 0) = boolCubeWeight y := by
    rw [boolCubeWeight, card_filter]
  rw [hwt]
  rcases Nat.even_or_odd' (boolCubeWeight y) with ⟨k, hk | hk⟩
  · rw [hk, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, ite_eq_left (by omega)]
  · rw [hk, pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul, pow_one,
      ite_eq_right (by omega)]

private theorem disjoint_filter_div_eq {n d m : ℕ} {t₁ t₂ : Fin m} (hne : t₁ ≠ t₂) :
    Disjoint (univ.filter fun v : Fin n => v.val / d = t₁.val)
      (univ.filter fun v : Fin n => v.val / d = t₂.val) := by
  rw [disjoint_left]
  intro v hv₁ hv₂
  exact hne (Fin.ext ((mem_filter.mp hv₁).right.symm.trans (mem_filter.mp hv₂).right))

private theorem nonempty_filter_div_eq {n d : ℕ} (hd : 1 ≤ d) (t : Fin ((n + d - 1) / d)) :
    (univ.filter fun v : Fin n => v.val / d = t.val).Nonempty := by
  have hlt : t.val * d < n := by
    have h2 : (t.val + 1) * d ≤ n + d - 1 := (Nat.le_div_iff_mul_le (by omega)).mp t.isLt
    have h3 : (t.val + 1) * d = t.val * d + d := by ring
    omega
  exact ⟨⟨t.val * d, hlt⟩, mem_filter.mpr ⟨mem_univ _, Nat.mul_div_left t.val (by omega)⟩⟩

private theorem div_lt_ceil_div {v n d : ℕ} (hv : v < n) (hd : 1 ≤ d) :
    v / d < (n + d - 1) / d := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have hdiv : d * ((n + d - 1) / d) + (n + d - 1) % d = n + d - 1 := Nat.div_add_mod (n + d - 1) d
  have hlt : (n + d - 1) % d < d := Nat.mod_lt (n + d - 1) (by omega)
  have hcomm : d * ((n + d - 1) / d) = (n + d - 1) / d * d := mul_comm d _
  have hm0 : 0 ≤ (n + d - 1) / d * d := Nat.zero_le _
  omega

private theorem totalDegree_block_or_le {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (S : Finset (Fin n)) :
    (1 - ∏ v ∈ S, (1 - X v) : MvPolynomial (Fin n) R).totalDegree ≤ S.card := by
  refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ v ∈ S, (1 - X v : MvPolynomial (Fin n) R).totalDegree
      ≤ ∑ _ ∈ S, 1 := sum_le_sum fun v _ =>
        (totalDegree_sub _ _).trans (max_le (by simp) (by rw [totalDegree_X]))
    _ = S.card := by simp

private theorem card_filter_div_eq_of_mul_le (n d t : ℕ) (hd : 1 ≤ d) (h : (t + 1) * d ≤ n) :
    (univ.filter fun v : Fin n => v.val / d = t).card = d := by
  have hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos t) hd) h
  have hbij : (univ.filter fun v : Fin n => v.val / d = t).card = (range d).card := by
    refine card_nbij' (fun v : Fin n => v.val % d)
      (fun s => if hs : s < d then ⟨t * d + s, by
        have : (t + 1) * d = t * d + d := by ring
        omega⟩ else ⟨0, hn⟩) ?_ ?_ ?_ ?_
    · intro v _
      rw [mem_coe, mem_range]
      exact Nat.mod_lt v.val (by omega)
    · intro s hs
      rw [mem_coe, mem_range] at hs
      rw [mem_coe, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      simp only [hs, ↓reduceDIte]
      rw [mul_comm t d, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, add_zero]
    · intro v hv
      rw [mem_coe, mem_filter] at hv
      have hlt : v.val % d < d := Nat.mod_lt v.val (by omega)
      simp only [hlt, ↓reduceDIte]
      ext
      dsimp only
      rw [mul_comm t d, ← hv.right, Nat.div_add_mod]
    · intro s hs
      rw [mem_coe, mem_range] at hs
      simp only [hs, ↓reduceDIte]
      rw [mul_comm t d, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  rw [hbij, card_range]

private theorem card_filter_div_eq_le (n d : ℕ) (hd : 1 ≤ d) (t : ℕ) :
    (univ.filter fun v : Fin n => v.val / d = t).card ≤ d := by
  let S : Finset (Fin n) := univ.filter fun v => v.val / d = t
  have hsub : S.image (fun v : Fin n => v.val % d) ⊆ range d := by
    intro r hr
    obtain ⟨v, _, rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.mod_lt v.val (by omega))
  have hinj : Set.InjOn (fun v : Fin n => v.val % d) (S : Set (Fin n)) := by
    intro v₁ hv₁ v₂ hv₂ hmod
    have h1 : v₁.val / d = t := (mem_filter.mp hv₁).right
    have h2 : v₂.val / d = t := (mem_filter.mp hv₂).right
    dsimp only at hmod
    ext
    rw [← Nat.div_add_mod v₁.val d, ← Nat.div_add_mod v₂.val d, h1, h2, hmod]
  calc S.card = (S.image (fun v : Fin n => v.val % d)).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ (range d).card := card_le_card hsub
    _ = d := card_range d

/-- **Unit-exact block-`OR` optimality of signed Boolean Ax–Katz:** for every prime `p`, every
`e ≥ 1`, every `d ≥ 1`, and every `n : ℕ`, there exists `P : MvPolynomial (Fin n) (ZMod (p ^ e))`
with `P.totalDegree ≤ d` attaining exact `p`-adic valuation
`μ = (n - (p ^ e - 1) * d + φ * d - 1) / (φ * d)` of `signedBoolZeroSum`. -/
theorem exists_signedBoolZeroSum_exact_valuation {p e d : ℕ} [hp : Fact p.Prime]
    (he : 1 ≤ e) (hd : 1 ≤ d) (n : ℕ) :
    let φ := (p - 1) * p ^ (e - 1)
    let μ := (n - (p ^ e - 1) * d + φ * d - 1) / (φ * d)
    ∃ P : MvPolynomial (Fin n) (ZMod (p ^ e)),
      P.totalDegree ≤ d ∧
      (p : ℤ) ^ μ ∣ signedBoolZeroSum (m := fun _ : Fin 1 => p ^ e) (fun _ => P) ∧
      ¬ (p : ℤ) ^ (μ + 1) ∣ signedBoolZeroSum (m := fun _ : Fin 1 => p ^ e) (fun _ => P) := by
  intro φ μ
  have : Fact (1 < p ^ e) := ⟨one_lt_pow₀ hp.out.one_lt (by omega)⟩
  let m := (n + d - 1) / d
  have hφ_pos : 1 ≤ φ :=
    Nat.mul_pos (by have := hp.out.two_le; omega) (pow_pos hp.out.pos (e - 1))
  have hμ_eq : (m - (p ^ e - 1) + φ - 1) / φ = μ :=
    ceil_div_block_eq n d (p ^ e - 1) φ hd hφ_pos
  obtain ⟨c, _, hc_ndvd⟩ := exists_fleckSum_not_prime_pow_succ_dvd (p := p) (e := e) he m
  rw [hμ_eq] at hc_ndvd
  have hc_dvd : (p : ℤ) ^ μ ∣ fleckSum (p ^ e) m c := by
    rw [← hμ_eq]
    exact prime_pow_dvd_fleckSum he m c
  let B : Fin m → Finset (Fin n) := fun t => univ.filter (fun v : Fin n => v.val / d = t.val)
  let P : MvPolynomial (Fin n) (ZMod (p ^ e)) :=
    -C (c : ZMod (p ^ e)) + ∑ t : Fin m, (1 - ∏ v ∈ B t, (1 - X v))
  have hPdeg : P.totalDegree ≤ d := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_neg, totalDegree_C]; exact Nat.zero_le d
    · refine totalDegree_finsetSum_le fun t _ =>
        (totalDegree_block_or_le (R := ZMod (p ^ e)) (B t)).trans
          (card_filter_div_eq_le n d hd t.val)
  have hPsum : signedBoolZeroSum (m := fun _ : Fin 1 => p ^ e) (fun _ => P) =
      fleckSum (p ^ e) m c := by
    let proj : (Fin n → Bool) → (Fin m → Bool) := fun x t => decide (∃ v ∈ B t, x v = true)
    have hev : ∀ x : Fin n → Bool,
        evalOnBool P x = 0 ↔ boolCubeWeight (proj x) % p ^ e = c % p ^ e := by
      intro x
      have hblock : ∀ t : Fin m,
          eval (boolPoint x) (1 - ∏ v ∈ B t, (1 - X v) : MvPolynomial (Fin n) (ZMod (p ^ e))) =
            if proj x t = true then 1 else 0 := by
        intro t
        simp only [map_sub, map_one, map_prod, eval_X, boolPoint, proj]
        by_cases h : ∃ v ∈ B t, x v = true
        · obtain ⟨v, hv, hxv⟩ := h
          rw [prod_eq_zero hv (by simp [hxv]), sub_zero, ite_eq_left (decide_eq_true ⟨v, hv, hxv⟩)]
        · rw [ite_eq_right (by simp [h])]
          push Not at h
          have h1 : ∀ v ∈ B t, (1 : ZMod (p ^ e)) - (if x v = true then 1 else 0) = 1 := by
            intro v hv
            have hxv : x v = false := by cases h' : x v <;> simp_all
            simp [hxv]
          rw [prod_congr rfl h1, prod_const_one, sub_self]
      have hPev : evalOnBool P x =
          ((boolCubeWeight (proj x) : ℕ) : ZMod (p ^ e)) - (c : ZMod (p ^ e)) := by
        simp only [P, evalOnBool, map_add, map_neg, eval_C, map_sum]
        rw [sub_eq_neg_add]
        congr 1
        rw [sum_congr rfl fun t _ => hblock t, boolCubeWeight, card_filter, Nat.cast_sum]
        refine sum_congr rfl fun t _ => by cases proj x t <;> simp
      rw [hPev, sub_eq_zero, ZMod.natCast_eq_natCast_iff']
    rw [signedBoolZeroSum_single_eq P hev]
    rw [← sum_fiberwise (g := proj) univ]
    have hbyy : ∀ y : Fin m → Bool,
        ∑ x ∈ univ.filter (fun x : Fin n → Bool => proj x = y),
          (if boolCubeWeight (proj x) % p ^ e = c % p ^ e then
            (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) else 0) =
        if boolCubeWeight y % p ^ e = c % p ^ e then
          (if boolCubeWeight y % 2 = 0 then (1 : ℤ) else -1) else 0 := by
      intro y
      by_cases hy : boolCubeWeight y % p ^ e = c % p ^ e
      · rw [ite_eq_left hy]
        have h1 : ∀ x ∈ univ.filter (fun x : Fin n → Bool => proj x = y),
            (if boolCubeWeight (proj x) % p ^ e = c % p ^ e then
              (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) else 0) =
            (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) := by
          intro x hx
          rw [(mem_filter.mp hx).right, ite_eq_left hy]
        rw [sum_congr rfl h1]
        have hfilt : univ.filter (fun x : Fin n → Bool => proj x = y) =
            univ.filter (fun x : Fin n → Bool =>
              ∀ t : Fin m, decide (∃ v ∈ B t, x v = true) = y t) := by
          ext x; simp [proj, funext_iff]
        rw [hfilt]
        exact sum_sign_block_or_fiber B (fun _ _ hne => disjoint_filter_div_eq hne)
          (fun v => ⟨⟨v.val / d, div_lt_ceil_div v.isLt hd⟩, mem_filter.mpr ⟨mem_univ v, rfl⟩⟩)
          (fun t => nonempty_filter_div_eq hd t) y
      · rw [ite_eq_right hy]
        refine sum_eq_zero fun x hx => ?_
        rw [(mem_filter.mp hx).right, ite_eq_right hy]
    rw [sum_congr rfl fun y _ => hbyy y]
    exact sum_ite_boolCubeWeight_mod_eq_fleckSum (p ^ e) m c
  exact ⟨P, hPdeg, hPsum.symm ▸ hc_dvd, hPsum.symm ▸ hc_ndvd⟩

/-! ### `ZMod (2 ^ e i)` Marshall–Ramage & McEliece all-character Walsh `2`-adic divisibility -/

private theorem two_indicator_expansion {n : ℕ}
    (c₀ : ℕ) (supp : Finset (Finset (Fin n))) (b : Finset (Fin n) → ℕ) :
    ∃ coeff : Finset (Finset (Fin n)) → ℤ,
      (∀ 𝒯 ∈ supp.powerset, (2 : ℤ) ^ (𝒯.card - 1) ∣ coeff 𝒯) ∧
      ∀ x : Fin n → Bool,
        (if 2 ∣ c₀ + ∑ B ∈ supp, b B * boolMonom B x then (1 : ℤ) else 0) =
          ∑ 𝒯 ∈ supp.powerset, coeff 𝒯 * (boolMonom (𝒯.biUnion id) x : ℤ) := by
  classical
  let oddSupp := supp.filter (fun B => b B % 2 = 1)
  let sgn0 : ℤ := if c₀ % 2 = 0 then 1 else -1
  let coeff : Finset (Finset (Fin n)) → ℤ := fun 𝒯 =>
    if 𝒯 = ∅ then (if c₀ % 2 = 0 then 1 else 0)
    else if 𝒯 ⊆ oddSupp then sgn0 * -((-2 : ℤ) ^ (𝒯.card - 1))
    else 0
  refine ⟨coeff, ?_, ?_⟩
  · intro 𝒯 _
    by_cases h0 : 𝒯 = ∅
    · subst h0
      simp only [card_empty, Nat.zero_sub, pow_zero, one_dvd]
    · dsimp only [coeff]
      rw [ite_eq_right h0]
      split_ifs
      · refine dvd_mul_of_dvd_right (dvd_neg.mpr ?_) _
        have hpow : (-2 : ℤ) ^ (𝒯.card - 1) = (-1 : ℤ) ^ (𝒯.card - 1) * (2 : ℤ) ^ (𝒯.card - 1) := by
          rw [← mul_pow]; norm_num
        rw [hpow]
        exact dvd_mul_left _ _
      · exact dvd_zero _
  · intro x
    let cnt := (oddSupp.filter (fun B => boolMonom B x = 1)).card
    have hpar : (2 ∣ c₀ + ∑ B ∈ supp, b B * boolMonom B x) ↔ (c₀ + cnt) % 2 = 0 := by
      have hsum_mod : (∑ B ∈ supp, b B * boolMonom B x) % 2 = cnt % 2 := by
        have h2 : ∑ B ∈ supp, b B * boolMonom B x ≡
            ∑ B ∈ supp, (if b B % 2 = 1 ∧ boolMonom B x = 1 then 1 else 0) [MOD 2] := by
          clear cnt oddSupp coeff
          induction supp using Finset.induction_on with
          | empty => rfl
          | insert B s hB ih =>
            rw [sum_insert hB, sum_insert hB]
            refine Nat.ModEq.add ?_ ih
            rcases boolMonom_eq_zero_or_one B x with h0 | h1
            · simp [h0, Nat.ModEq]
            · rw [h1, mul_one]
              by_cases hb : b B % 2 = 1
              · simp [hb, Nat.ModEq]
              · have hb0 : b B % 2 = 0 := by omega
                simp [hb0, Nat.ModEq]
        have h3 : ∑ B ∈ supp, (if b B % 2 = 1 ∧ boolMonom B x = 1 then 1 else 0) = cnt := by
          have hflt : (supp.filter (fun B => b B % 2 = 1 ∧ boolMonom B x = 1)).card = cnt := by
            simp only [cnt, oddSupp, filter_filter]
          rw [← hflt, card_filter]
        rw [← h3]
        exact h2
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hsum_mod, ← Nat.add_mod]
    have hprod_cnt : ∏ B ∈ oddSupp, (1 - 2 * (boolMonom B x : ℤ)) = (-1 : ℤ) ^ cnt := by
      have hterm : ∀ B ∈ oddSupp,
          (1 - 2 * (boolMonom B x : ℤ)) = if boolMonom B x = 1 then (-1 : ℤ) else 1 := by
        intro B _
        rcases boolMonom_eq_zero_or_one B x with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [prod_congr rfl hterm, prod_ite, prod_const, prod_const_one, mul_one]
    have hprod_exp : ∏ B ∈ oddSupp, (1 - 2 * (boolMonom B x : ℤ)) =
        1 + ∑ 𝒯 ∈ oddSupp.powerset.erase ∅,
          (-2 : ℤ) ^ 𝒯.card * (boolMonom (𝒯.biUnion id) x : ℤ) := by
      have hpa := Finset.prod_add (fun _ : Finset (Fin n) => (1 : ℤ))
        (fun B => (-2 : ℤ) * (boolMonom B x : ℤ)) oddSupp
      have hlhs : ∏ B ∈ oddSupp, (1 - 2 * (boolMonom B x : ℤ)) =
          ∏ B ∈ oddSupp, (1 + (-2 : ℤ) * (boolMonom B x : ℤ)) :=
        prod_congr rfl fun B _ => by ring
      rw [hlhs, hpa]
      have hbij : ∑ 𝒯 ∈ oddSupp.powerset,
          (∏ _ ∈ 𝒯, (1 : ℤ)) * ∏ B ∈ oddSupp \ 𝒯, (-2 : ℤ) * (boolMonom B x : ℤ) =
          ∑ 𝒯 ∈ oddSupp.powerset, (-2 : ℤ) ^ 𝒯.card * (boolMonom (𝒯.biUnion id) x : ℤ) := by
        refine sum_nbij' (fun 𝒯 => oddSupp \ 𝒯) (fun 𝒯 => oddSupp \ 𝒯) ?_ ?_ ?_ ?_ ?_
        · intro 𝒯 _; exact mem_powerset.mpr sdiff_subset
        · intro 𝒯 _; exact mem_powerset.mpr sdiff_subset
        · intro 𝒯 h𝒯; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp h𝒯)
        · intro 𝒯 h𝒯; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp h𝒯)
        · intro 𝒯 _
          have hbm : ∏ B ∈ oddSupp \ 𝒯, (boolMonom B x : ℤ) =
              (boolMonom ((oddSupp \ 𝒯).biUnion id) x : ℤ) :=
            prod_boolMonom_cast (oddSupp \ 𝒯) id x
          rw [prod_const_one, one_mul, prod_mul_distrib, prod_const, hbm]
      rw [hbij, ← insert_erase (empty_mem_powerset oddSupp), sum_insert (notMem_erase _ _)]
      simp [boolMonom_empty]
    have h2ind : 2 * (if (c₀ + cnt) % 2 = 0 then (1 : ℤ) else 0) =
        1 + sgn0 * (-1 : ℤ) ^ cnt := by
      have hpow_cnt : (-1 : ℤ) ^ cnt = if cnt % 2 = 0 then 1 else -1 := by
        rcases Nat.even_or_odd' cnt with ⟨k, hk | hk⟩
        · rw [hk, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, ite_eq_left (by omega)]
        · rw [hk, pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul, pow_one,
            ite_eq_right (by omega)]
      rw [hpow_cnt]
      dsimp only [sgn0]
      by_cases hc0 : c₀ % 2 = 0 <;> by_cases hcnt : cnt % 2 = 0
      · rw [ite_eq_left (by omega), ite_eq_left hc0, ite_eq_left hcnt]; norm_num
      · rw [ite_eq_right (by omega), ite_eq_left hc0, ite_eq_right hcnt]; norm_num
      · rw [ite_eq_right (by omega), ite_eq_right hc0, ite_eq_left hcnt]; norm_num
      · rw [ite_eq_left (by omega), ite_eq_right hc0, ite_eq_right hcnt]; norm_num
    have hrhs_split :
        ∑ 𝒯 ∈ supp.powerset, coeff 𝒯 * (boolMonom (𝒯.biUnion id) x : ℤ) =
          (if c₀ % 2 = 0 then (1 : ℤ) else 0) +
            sgn0 * ∑ 𝒯 ∈ oddSupp.powerset.erase ∅,
              -((-2 : ℤ) ^ (𝒯.card - 1)) * (boolMonom (𝒯.biUnion id) x : ℤ) := by
      rw [← insert_erase (empty_mem_powerset supp), sum_insert (notMem_erase _ _)]
      have h0 : coeff ∅ * (boolMonom ((∅ : Finset (Finset (Fin n))).biUnion id) x : ℤ) =
          if c₀ % 2 = 0 then 1 else 0 := by
        simp [coeff, boolMonom_empty]
      rw [h0]
      congr 1
      have hsub : oddSupp.powerset.erase ∅ ⊆ supp.powerset.erase ∅ :=
        erase_subset_erase ∅ (powerset_mono.mpr (filter_subset _ _))
      rw [← sum_subset hsub]
      · rw [mul_sum]
        refine sum_congr rfl fun 𝒯 h𝒯 => ?_
        have hne : 𝒯 ≠ ∅ := ne_of_mem_erase h𝒯
        have hsub' : 𝒯 ⊆ oddSupp := mem_powerset.mp (mem_of_mem_erase h𝒯)
        dsimp only [coeff]
        rw [ite_eq_right hne, ite_eq_left hsub', mul_assoc]
      · intro 𝒯 h𝒯 hnot
        have hne : 𝒯 ≠ ∅ := ne_of_mem_erase h𝒯
        have hnsub : ¬ 𝒯 ⊆ oddSupp := fun hs =>
          hnot (mem_erase.mpr ⟨hne, mem_powerset.mpr hs⟩)
        dsimp only [coeff]
        rw [ite_eq_right hne, ite_eq_right hnsub, zero_mul]
    rw [if_congr hpar rfl rfl, hrhs_split]
    have hmul2 : 2 * ((if c₀ % 2 = 0 then (1 : ℤ) else 0) +
        sgn0 * ∑ 𝒯 ∈ oddSupp.powerset.erase ∅,
          -((-2 : ℤ) ^ (𝒯.card - 1)) * (boolMonom (𝒯.biUnion id) x : ℤ)) =
        1 + sgn0 * (-1 : ℤ) ^ cnt := by
      rw [← hprod_cnt, hprod_exp]
      have h2sum : 2 * (sgn0 * ∑ 𝒯 ∈ oddSupp.powerset.erase ∅,
            -((-2 : ℤ) ^ (𝒯.card - 1)) * (boolMonom (𝒯.biUnion id) x : ℤ)) =
          sgn0 * ∑ 𝒯 ∈ oddSupp.powerset.erase ∅,
            (-2 : ℤ) ^ 𝒯.card * (boolMonom (𝒯.biUnion id) x : ℤ) := by
        rw [mul_left_comm, mul_sum]
        congr 1
        refine sum_congr rfl fun 𝒯 h𝒯 => ?_
        have hpos : 1 ≤ 𝒯.card := card_pos.mpr (ne_empty_iff_nonempty.mp (ne_of_mem_erase h𝒯))
        have hpow : (-2 : ℤ) ^ 𝒯.card = (-2 : ℤ) * (-2 : ℤ) ^ (𝒯.card - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
        rw [hpow]
        ring
      have h2c0 : 2 * (if c₀ % 2 = 0 then (1 : ℤ) else 0) = 1 + sgn0 := by
        dsimp only [sgn0]; split_ifs <;> norm_num
      rw [mul_add, h2c0, h2sum]
      ring
    linarith

private theorem sum_char_boolMonom {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Fin n → Bool,
      (if (S.filter fun v => x v = true).card % 2 = 0 then (1 : ℤ) else -1) *
        (boolMonom T x : ℤ) =
    if S ⊆ T then (-1 : ℤ) ^ S.card * (2 : ℤ) ^ (n - T.card) else 0 := by
  have hterm : ∀ x : Fin n → Bool,
      (if (S.filter fun v => x v = true).card % 2 = 0 then (1 : ℤ) else -1) *
        (boolMonom T x : ℤ) =
      ∏ v : Fin n,
        (if v ∈ S then (if x v = true then (-1 : ℤ) else 1) else 1) *
          (if v ∈ T then (if x v = true then 1 else 0) else 1) := by
    intro x
    rw [prod_mul_distrib]
    congr 1
    · have hpow : (if (S.filter fun v => x v = true).card % 2 = 0 then (1 : ℤ) else -1) =
          (-1 : ℤ) ^ (S.filter fun v => x v = true).card := by
        rcases Nat.even_or_odd' (S.filter fun v => x v = true).card with ⟨k, hk | hk⟩
        · rw [hk, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, ite_eq_left (by omega)]
        · rw [hk, pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul, pow_one,
            ite_eq_right (by omega)]
      rw [hpow, ← prod_filter_mul_prod_filter_not univ (fun v => v ∈ S)]
      have hS_eq : univ.filter (fun v : Fin n => v ∈ S) = S := by ext v; simp
      rw [hS_eq, prod_eq_one (fun v hv => ite_eq_right (mem_filter.mp hv).right), mul_one]
      have h1 : ∀ v ∈ S, (if v ∈ S then (if x v = true then (-1 : ℤ) else 1) else 1) =
          if x v = true then (-1 : ℤ) else 1 := fun v hv => ite_eq_left hv
      rw [prod_congr rfl h1, prod_ite, prod_const, prod_const_one, mul_one]
    · rw [← prod_filter_mul_prod_filter_not univ (fun v => v ∈ T)]
      have hT_eq : univ.filter (fun v : Fin n => v ∈ T) = T := by ext v; simp
      rw [hT_eq, prod_eq_one (fun v hv => ite_eq_right (mem_filter.mp hv).right), mul_one]
      have h1 : ∀ v ∈ T, (if v ∈ T then (if x v = true then (1 : ℤ) else 0) else 1) =
          if x v = true then (1 : ℤ) else 0 := fun v hv => ite_eq_left hv
      rw [prod_congr rfl h1]
      by_cases h : ∀ v ∈ T, x v = true
      · rw [boolMonom, ite_eq_left h, Nat.cast_one]
        exact (prod_eq_one fun v hv => ite_eq_left (h v hv)).symm
      · rw [boolMonom, ite_eq_right h, Nat.cast_zero]
        push Not at h
        obtain ⟨v, hv, hxv⟩ := h
        exact (prod_eq_zero hv (ite_eq_right hxv)).symm
  simp_rw [hterm]
  have hps :
      ∏ v : Fin n, ∑ b : Bool,
        (if v ∈ S then (if b = true then (-1 : ℤ) else 1) else 1) *
          (if v ∈ T then (if b = true then 1 else 0) else 1) =
      ∑ x : Fin n → Bool, ∏ v : Fin n,
        (if v ∈ S then (if x v = true then (-1 : ℤ) else 1) else 1) *
          (if v ∈ T then (if x v = true then 1 else 0) else 1) :=
    Fintype.prod_sum (fun (v : Fin n) (b : Bool) =>
      (if v ∈ S then (if b = true then (-1 : ℤ) else 1) else 1) *
        (if v ∈ T then (if b = true then 1 else 0) else 1))
  rw [← hps]
  by_cases hST : S ⊆ T
  · rw [ite_eq_left hST]
    have hfac : ∀ v : Fin n,
        (∑ b : Bool,
          (if v ∈ S then (if b = true then (-1 : ℤ) else 1) else 1) *
            (if v ∈ T then (if b = true then 1 else 0) else 1)) =
        (if v ∈ S then (-1 : ℤ) else 1) * (if v ∉ T then (2 : ℤ) else 1) := by
      intro v
      simp only [Fintype.sum_bool]
      by_cases hvS : v ∈ S <;> by_cases hvT : v ∈ T
      · simp [hvS, hvT]
      · exact absurd (hST hvS) hvT
      · simp [hvS, hvT]
      · simp [hvS, hvT]
    rw [prod_congr rfl fun v _ => hfac v, prod_mul_distrib]
    congr 1
    · rw [prod_ite, prod_const, prod_const_one, mul_one]
      have : univ.filter (fun v : Fin n => v ∈ S) = S := by ext v; simp
      rw [this]
    · rw [prod_ite, prod_const, prod_const_one, mul_one]
      have hcard : (univ.filter (fun v : Fin n => v ∉ T)).card = n - T.card := by
        have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (p := (· ∈ T))
        have h2 : univ.filter (fun v : Fin n => v ∈ T) = T := by ext v; simp
        rw [h2, card_univ, Fintype.card_fin] at h1
        omega
      rw [hcard]
  · rw [ite_eq_right hST]
    rw [Finset.not_subset] at hST
    obtain ⟨v₀, hv₀S, hv₀T⟩ := hST
    refine prod_eq_zero (mem_univ v₀) ?_
    simp [hv₀S, hv₀T]

/-- **All-character Walsh `2`-adic divisibility over mixed `ZMod (2 ^ e i)`:** for every `1 ≤ M`,
`1 ≤ e i`, `(P i).totalDegree ≤ d i`, `2 ^ (e i - 1) * d i ≤ M`, and every character
`S : Finset (Fin n)`, `(2 : ℤ) ^ ((n - ∑ i, (2 ^ e i - 1) * d i + M - 1) / M)` divides
`charBoolZeroSum P S`. -/
theorem two_pow_dvd_charBoolZeroSum {n r M : ℕ} (hM : 1 ≤ M)
    (e d : Fin r → ℕ) (he : ∀ i : Fin r, 1 ≤ e i)
    (P : ∀ i : Fin r, MvPolynomial (Fin n) (ZMod (2 ^ e i)))
    (hdeg : ∀ i : Fin r, (P i).totalDegree ≤ d i)
    (hmax : ∀ i : Fin r, 2 ^ (e i - 1) * d i ≤ M) (S : Finset (Fin n)) :
    (2 : ℤ) ^ ((n - (∑ i : Fin r, (2 ^ e i - 1) * d i) + M - 1) / M) ∣
      charBoolZeroSum P S := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hluc : ∀ i : Fin r,
      ∃ (b₀ : Fin (e i) → ℕ) (supp : Fin (e i) → Finset (Finset (Fin n)))
        (b : Fin (e i) → Finset (Fin n) → ℕ),
        (∀ k : Fin (e i), ∀ B ∈ supp k, B.Nonempty ∧ B.card ≤ 2 ^ k.val * d i) ∧
        ∀ x : Fin n → Bool,
          evalOnBool (P i) x = 0 ↔
            ∀ k : Fin (e i), 2 ∣ b₀ k + ∑ B ∈ supp k, b k B * boolMonom B x :=
    fun i => lucas_prime_pow_zero_iff (P i) (hdeg i)
  choose b₀ supp b hsupp hzero using hluc
  let J := Σ i : Fin r, Fin (e i)
  let δ : J → ℕ := fun j => 2 ^ j.snd.val * d j.fst
  have hδ_le : ∀ j : J, δ j ≤ M := fun j => by
    have hlt : j.snd.val ≤ e j.fst - 1 := by
      have := j.snd.isLt
      have := he j.fst
      omega
    exact (Nat.mul_le_mul_right (d j.fst) (Nat.pow_le_pow_right (by norm_num) hlt)).trans
      (hmax j.fst)
  have hsum_δ : ∑ j : J, δ j = ∑ i : Fin r, (2 ^ e i - 1) * d i := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    simp only [δ, ← sum_mul]
    congr 1
    rw [Fin.sum_univ_eq_sum_range]
    zify [Nat.one_le_pow (e i) 2 (by norm_num)]
    have := mul_geom_sum (2 : ℤ) (e i)
    linarith
  have hexp : ∀ j : J, ∃ coeff : Finset (Finset (Fin n)) → ℤ,
      (∀ 𝒯 ∈ (supp j.fst j.snd).powerset, (2 : ℤ) ^ (𝒯.card - 1) ∣ coeff 𝒯) ∧
      ∀ x : Fin n → Bool,
        (if 2 ∣ b₀ j.fst j.snd + ∑ B ∈ supp j.fst j.snd, b j.fst j.snd B * boolMonom B x
          then (1 : ℤ) else 0) =
          ∑ 𝒯 ∈ (supp j.fst j.snd).powerset, coeff 𝒯 * (boolMonom (𝒯.biUnion id) x : ℤ) :=
    fun j => two_indicator_expansion (b₀ j.fst j.snd) (supp j.fst j.snd) (b j.fst j.snd)
  choose coeff hcdvd hceq using hexp
  have hchar_eq : charBoolZeroSum P S =
      ∑ x : Fin n → Bool,
        (if (S.filter fun v => x v = true).card % 2 = 0 then (1 : ℤ) else -1) *
          ∏ j : J, (if 2 ∣ b₀ j.fst j.snd +
            ∑ B ∈ supp j.fst j.snd, b j.fst j.snd B * boolMonom B x then (1 : ℤ) else 0) := by
    simp only [charBoolZeroSum]
    refine sum_congr rfl fun x _ => ?_
    congr 1
    have hind : (∀ i : Fin r, evalOnBool (P i) x = 0) ↔
        ∀ j : J, 2 ∣ b₀ j.fst j.snd +
          ∑ B ∈ supp j.fst j.snd, b j.fst j.snd B * boolMonom B x := by
      constructor
      · intro h j; exact (hzero j.fst x).mp (h j.fst) j.snd
      · intro h i; exact (hzero i x).mpr fun k => h ⟨i, k⟩
    by_cases hall : ∀ i : Fin r, evalOnBool (P i) x = 0
    · rw [ite_eq_left hall]
      symm
      exact prod_eq_one fun j _ => ite_eq_left (hind.mp hall j)
    · rw [ite_eq_right hall]
      have hnot : ¬ ∀ j : J, 2 ∣ b₀ j.fst j.snd +
          ∑ B ∈ supp j.fst j.snd, b j.fst j.snd B * boolMonom B x := mt hind.mpr hall
      push Not at hnot
      obtain ⟨j₀, hj₀⟩ := hnot
      symm
      exact prod_eq_zero (mem_univ j₀) (ite_eq_right hj₀)
  rw [hchar_eq]
  have hexpand : ∀ x : Fin n → Bool,
      (if (S.filter fun v => x v = true).card % 2 = 0 then (1 : ℤ) else -1) *
        ∏ j : J, (if 2 ∣ b₀ j.fst j.snd +
          ∑ B ∈ supp j.fst j.snd, b j.fst j.snd B * boolMonom B x then (1 : ℤ) else 0) =
      ∑ f ∈ Fintype.piFinset (fun j : J => (supp j.fst j.snd).powerset),
        (∏ j : J, coeff j (f j)) *
          ((if (S.filter fun v => x v = true).card % 2 = 0 then (1 : ℤ) else -1) *
            (boolMonom (univ.biUnion fun j : J => (f j).biUnion id) x : ℤ)) := by
    intro x
    simp_rw [hceq _ x]
    rw [Finset.prod_univ_sum, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [prod_mul_distrib, prod_boolMonom_cast univ (fun j => (f j).biUnion id) x]
    ring
  rw [sum_congr rfl fun x _ => hexpand x, sum_comm]
  refine Finset.dvd_sum fun f hf => ?_
  rw [← mul_sum, sum_char_boolMonom]
  let T := univ.biUnion fun j : J => (f j).biUnion id
  have hTcard : T.card ≤ ∑ j : J, (f j).card * δ j := by
    calc T.card ≤ ∑ j : J, ((f j).biUnion id).card := card_biUnion_le
      _ ≤ ∑ j : J, (f j).card * δ j := by
        refine sum_le_sum fun j _ => ?_
        have hfj : f j ⊆ supp j.fst j.snd := mem_powerset.mp (Fintype.mem_piFinset.mp hf j)
        calc ((f j).biUnion id).card ≤ ∑ B ∈ f j, B.card := card_biUnion_le
          _ ≤ ∑ _ ∈ f j, δ j := sum_le_sum fun B hB => (hsupp j.fst j.snd B (hfj hB)).right
          _ = (f j).card * δ j := by simp
  have hval : (n - (∑ i : Fin r, (2 ^ e i - 1) * d i) + M - 1) / M ≤
      (n - T.card) + ∑ j : J, ((f j).card - 1) := by
    have hstep : ∀ j : J, (f j).card * δ j ≤ δ j + ((f j).card - 1) * M := by
      intro j
      have hc : (f j).card ≤ 1 + ((f j).card - 1) := by omega
      calc (f j).card * δ j
          ≤ (1 + ((f j).card - 1)) * δ j := Nat.mul_le_mul_right _ hc
        _ = δ j + ((f j).card - 1) * δ j := by ring
        _ ≤ δ j + ((f j).card - 1) * M :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (hδ_le j)) _
    have hsum := hTcard.trans (sum_le_sum fun j _ => hstep j)
    rw [sum_add_distrib, hsum_δ, ← sum_mul] at hsum
    have h1 : n - T.card ≤ (n - T.card) * M := Nat.le_mul_of_pos_right _ (by omega)
    have hsub : n - ∑ i : Fin r, (2 ^ e i - 1) * d i ≤
        ((n - T.card) + ∑ j : J, ((f j).card - 1)) * M := by
      rw [add_mul]
      omega
    exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by
      have hcomm : M * ((n - T.card) + ∑ j : J, ((f j).card - 1)) =
          ((n - T.card) + ∑ j : J, ((f j).card - 1)) * M := mul_comm _ _
      omega)
  have hprod_dvd : (2 : ℤ) ^ (∑ j : J, ((f j).card - 1)) ∣ ∏ j : J, coeff j (f j) := by
    rw [← prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ =>
      hcdvd j (f j) (Fintype.mem_piFinset.mp hf j)
  have hchar_dvd : (2 : ℤ) ^ (n - T.card) ∣
      if S ⊆ T then (-1 : ℤ) ^ S.card * (2 : ℤ) ^ (n - T.card) else 0 := by
    split_ifs
    · exact dvd_mul_left _ _
    · exact dvd_zero _
  have hmul_dvd : (2 : ℤ) ^ ((n - T.card) + ∑ j : J, ((f j).card - 1)) ∣
      (∏ j : J, coeff j (f j)) *
        (if S ⊆ T then (-1 : ℤ) ^ S.card * (2 : ℤ) ^ (n - T.card) else 0) := by
    rw [pow_add, mul_comm ((2 : ℤ) ^ (n - T.card))]
    exact mul_dvd_mul hprod_dvd hchar_dvd
  exact (pow_dvd_pow (2 : ℤ) hval).trans hmul_dvd

/-- **Unsigned Boolean zero-count `2`-adic divisibility over mixed `ZMod (2 ^ e i)`** (after
Marshall–Ramage 1975): `2 ^ ((n - ∑ i, (2 ^ e i - 1) * d i + M - 1) / M)` divides the number of
Boolean common zeros of `P`. -/
theorem two_pow_dvd_card_bool_common_zeros {n r M : ℕ} (hM : 1 ≤ M)
    (e d : Fin r → ℕ) (he : ∀ i : Fin r, 1 ≤ e i)
    (P : ∀ i : Fin r, MvPolynomial (Fin n) (ZMod (2 ^ e i)))
    (hdeg : ∀ i : Fin r, (P i).totalDegree ≤ d i)
    (hmax : ∀ i : Fin r, 2 ^ (e i - 1) * d i ≤ M) :
    2 ^ ((n - (∑ i : Fin r, (2 ^ e i - 1) * d i) + M - 1) / M) ∣
      (univ.filter fun x : Fin n → Bool => ∀ i : Fin r, evalOnBool (P i) x = 0).card := by
  have h := two_pow_dvd_charBoolZeroSum hM e d he P hdeg hmax ∅
  have hchar : charBoolZeroSum P ∅ =
      ((univ.filter fun x : Fin n → Bool => ∀ i : Fin r, evalOnBool (P i) x = 0).card : ℤ) := by
    simp only [charBoolZeroSum, filter_empty, card_empty, Nat.zero_mod, ↓reduceIte, one_mul,
      card_filter, Nat.cast_sum]
    refine sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [hchar] at h
  exact Int.ofNat_dvd.mp (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h)

private noncomputable def polyResSum (M q c : ℕ) : Polynomial ℤ →+ ℤ where
  toFun f := ∑ w ∈ (range (M + 1)).filter (fun w => w % q = c % q), f.coeff w
  map_zero' := by simp
  map_add' f g := by simp only [Polynomial.coeff_add, sum_add_distrib]

private theorem polyResSum_C_mul (M q c : ℕ) (a : ℤ) (f : Polynomial ℤ) :
    polyResSum M q c (Polynomial.C a * f) = a * polyResSum M q c f := by
  simp only [polyResSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.coeff_C_mul, mul_sum]

private theorem polyResSum_X_sub_one_pow (M q L c : ℕ) (hLM : L ≤ M) :
    polyResSum M q c ((Polynomial.X - 1 : Polynomial ℤ) ^ L) = (-1 : ℤ) ^ L * fleckSum q L c := by
  have hbin : (Polynomial.X - 1 : Polynomial ℤ) ^ L =
      ∑ j ∈ range (L + 1),
        Polynomial.C ((-1 : ℤ) ^ (L - j) * (L.choose j : ℤ)) * Polynomial.X ^ j := by
    rw [sub_eq_add_neg, add_pow]
    refine sum_congr rfl fun j _ => ?_
    rw [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, map_one,
      Polynomial.C_eq_natCast]
    ring
  simp only [polyResSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fleckSum, mul_sum]
  have hsub : (range (L + 1)).filter (fun w => w % q = c % q) ⊆
      (range (M + 1)).filter (fun w => w % q = c % q) :=
    filter_subset_filter _ (range_mono (by omega))
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun w hw => ?_
    have hwL : w ≤ L := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hw).left)
    rw [hbin, Polynomial.finsetSum_coeff]
    have hcoeff : ∑ j ∈ range (L + 1),
        (Polynomial.C ((-1 : ℤ) ^ (L - j) * (L.choose j : ℤ)) * Polynomial.X ^ j).coeff w =
        (-1 : ℤ) ^ (L - w) * (L.choose w : ℤ) := by
      rw [sum_eq_single w]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
      · intro j _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hne), mul_zero]
      · intro hnot; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hwL)) hnot
    rw [hcoeff]
    have hsgn : (-1 : ℤ) ^ (L - w) = (-1 : ℤ) ^ L * (if w % 2 = 0 then (1 : ℤ) else -1) := by
      have hpow_w : (-1 : ℤ) ^ w = if w % 2 = 0 then 1 else -1 := by
        rcases Nat.even_or_odd' w with ⟨k, rfl | rfl⟩
        · rw [pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, ite_eq_left (by omega)]
        · rw [pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul, pow_one,
            ite_eq_right (by omega)]
      rw [← hpow_w, show (-1 : ℤ) ^ L = (-1 : ℤ) ^ (L - w) * (-1 : ℤ) ^ w by
        rw [← pow_add, Nat.sub_add_cancel hwL], mul_assoc, ← pow_add,
        show w + w = 2 * w by ring, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, mul_one]
    rw [hsgn]
    ring
  · intro w hw hnot
    have hgt : L < w := by
      by_contra hle
      push Not at hle
      exact hnot (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), (mem_filter.mp hw).right⟩)
    rw [hbin, Polynomial.finsetSum_coeff]
    refine sum_eq_zero fun j hj => ?_
    have hjL : j ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega : w ≠ j), mul_zero]

private theorem polyResSum_prod_C_add_X {k : ℕ} (M q c : ℕ) (hkM : k ≤ M) (a : Fin k → ℤ) :
    polyResSum M q c (∏ t : Fin k, (Polynomial.C (a t) + Polynomial.X)) =
      ∑ y ∈ (univ : Finset (Fin k → Bool)).filter (fun y => boolCubeWeight y % q = c % q),
        ∏ t : Fin k, if y t = true then (1 : ℤ) else a t := by
  have hexp : ∏ t : Fin k, (Polynomial.C (a t) + Polynomial.X) =
      ∑ y : Fin k → Bool,
        Polynomial.C (∏ t : Fin k, if y t = true then (1 : ℤ) else a t) *
          Polynomial.X ^ boolCubeWeight y := by
    have hfac : ∀ t : Fin k, Polynomial.C (a t) + Polynomial.X =
        ∑ b : Bool, if b = true then Polynomial.X else Polynomial.C (a t) := fun t => by
      simp [add_comm]
    simp_rw [hfac]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun y _ => ?_
    have hterm : ∀ t : Fin k,
        (if y t = true then Polynomial.X else Polynomial.C (a t)) =
          Polynomial.C (if y t = true then (1 : ℤ) else a t) *
            Polynomial.X ^ (if y t = true then 1 else 0) := fun t => by
      cases y t <;> simp
    rw [prod_congr rfl fun t _ => hterm t, prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum]
    congr 2
    rw [boolCubeWeight, card_filter]
  rw [hexp, map_sum]
  have hterm : ∀ y : Fin k → Bool,
      polyResSum M q c (Polynomial.C (∏ t : Fin k, if y t = true then (1 : ℤ) else a t) *
          Polynomial.X ^ boolCubeWeight y) =
        if boolCubeWeight y % q = c % q then
          ∏ t : Fin k, if y t = true then (1 : ℤ) else a t
        else 0 := by
    intro y
    rw [polyResSum_C_mul]
    have hwt : boolCubeWeight y ≤ M := by
      have h1 : boolCubeWeight y ≤ k := by
        simpa only [boolCubeWeight, card_univ, Fintype.card_fin] using
          card_filter_le (univ : Finset (Fin k)) (fun t => y t = true)
      omega
    have hX : polyResSum M q c (Polynomial.X ^ boolCubeWeight y) =
        if boolCubeWeight y % q = c % q then 1 else 0 := by
      simp only [polyResSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.coeff_X_pow]
      by_cases hy : boolCubeWeight y % q = c % q
      · rw [ite_eq_left hy, sum_eq_single (boolCubeWeight y)]
        · simp
        · intro w _ hne; exact ite_eq_right hne
        · intro hnot
          exact absurd (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hwt), hy⟩) hnot
      · rw [ite_eq_right hy]
        refine sum_eq_zero fun w hw => ite_eq_right ?_
        rintro rfl
        exact hy (mem_filter.mp hw).right
    rw [hX]
    split_ifs <;> ring
  rw [sum_congr rfl fun y _ => hterm y, ← sum_filter]

private theorem card_block_and_zeros {n k q : ℕ} (c : ℕ) (B : Fin k → Finset (Fin n))
    (hdisj : ∀ t₁ t₂ : Fin k, t₁ ≠ t₂ → Disjoint (B t₁) (B t₂)) :
    let covered := univ.biUnion B
    let P : MvPolynomial (Fin n) (ZMod q) := -C (c : ZMod q) + ∑ t : Fin k, ∏ v ∈ B t, X v
    ((univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card : ℤ) =
      (2 : ℤ) ^ (n - covered.card) *
        polyResSum k q c
          (∏ t : Fin k, (Polynomial.C ((2 : ℤ) ^ (B t).card - 1) + Polynomial.X)) := by
  classical
  intro covered P
  rw [polyResSum_prod_C_add_X k q c le_rfl]
  let proj : (Fin n → Bool) → (Fin k → Bool) := fun x t => decide (∀ v ∈ B t, x v = true)
  have hev : ∀ x : Fin n → Bool,
      evalOnBool P x = 0 ↔ boolCubeWeight (proj x) % q = c % q := by
    intro x
    have hblock : ∀ t : Fin k,
        eval (boolPoint x) (∏ v ∈ B t, X v : MvPolynomial (Fin n) (ZMod q)) =
          if proj x t = true then 1 else 0 := by
      intro t
      simp only [map_prod, eval_X, boolPoint, proj]
      by_cases h : ∀ v ∈ B t, x v = true
      · rw [ite_eq_left (decide_eq_true h)]
        exact prod_eq_one fun v hv => ite_eq_left (h v hv)
      · rw [ite_eq_right (by simp [h])]
        push Not at h
        obtain ⟨v, hv, hxv⟩ := h
        exact prod_eq_zero hv (ite_eq_right hxv)
    have hPev : evalOnBool P x =
        ((boolCubeWeight (proj x) : ℕ) : ZMod q) - (c : ZMod q) := by
      simp only [P, evalOnBool, map_add, map_neg, eval_C, map_sum]
      rw [sub_eq_neg_add]
      congr 1
      rw [sum_congr rfl fun t _ => hblock t, boolCubeWeight, card_filter, Nat.cast_sum]
      refine sum_congr rfl fun t _ => by cases proj x t <;> simp
    rw [hPev, sub_eq_zero, ZMod.natCast_eq_natCast_iff']
  have hfib_card : ∀ y : Fin k → Bool,
      ((univ.filter fun x : Fin n → Bool => proj x = y).card : ℤ) =
        (2 : ℤ) ^ (n - covered.card) *
          ∏ t : Fin k, if y t = true then (1 : ℤ) else (2 : ℤ) ^ (B t).card - 1 := by
    intro y
    let rest := (univ : Finset (Fin n)) \ covered
    let equiv : (Fin n → Bool) ≃
        ({v : Fin n // v ∈ rest} → Bool) × (∀ t : Fin k, {v : Fin n // v ∈ B t} → Bool) :=
      { toFun := fun x => (fun v => x v.val, fun t v => x v.val)
        invFun := fun p v =>
          if hv : v ∈ rest then p.fst ⟨v, hv⟩
          else
            have hvc : v ∈ covered := by
              by_contra hnc; exact hv (mem_sdiff.mpr ⟨mem_univ v, hnc⟩)
            let t := (mem_biUnion.mp hvc).choose
            p.snd t ⟨v, (mem_biUnion.mp hvc).choose_spec.right⟩
        left_inv := fun x => by
          ext v
          by_cases hv : v ∈ rest <;> simp [hv]
        right_inv := fun p => by
          apply Prod.ext
          · funext v
            simp [v.property]
          · funext t ⟨v, hv⟩
            have hnrest : v ∉ rest := by
              simp only [rest, mem_sdiff, not_and, not_not]
              intro _; exact mem_biUnion.mpr ⟨t, mem_univ t, hv⟩
            simp only [hnrest, ↓reduceDIte]
            have hvc : v ∈ covered := mem_biUnion.mpr ⟨t, mem_univ t, hv⟩
            have ht : (mem_biUnion.mp hvc).choose = t := by
              by_contra hne'
              exact Finset.disjoint_left.mp (hdisj _ _ hne')
                (mem_biUnion.mp hvc).choose_spec.right hv
            have hstep : ∀ (t' : Fin k) (ht' : t' = t) (hmem : v ∈ B t'),
                p.snd t' ⟨v, hmem⟩ = p.snd t ⟨v, hv⟩ := by
              rintro _ rfl _; rfl
            exact hstep _ ht _ }
    let fiberT := fun t : Fin k =>
      (univ : Finset ({v : Fin n // v ∈ B t} → Bool)).filter
        (fun g => decide (∀ v : {v : Fin n // v ∈ B t}, g v = true) = y t)
    have hcard_eq : (univ.filter fun x : Fin n → Bool => proj x = y).card =
        ((univ : Finset ({v : Fin n // v ∈ rest} → Bool)) ×ˢ Fintype.piFinset fiberT).card := by
      refine card_nbij' equiv equiv.symm ?_ ?_ ?_ ?_
      · intro x hx
        rw [mem_coe, mem_filter] at hx
        rw [mem_coe, mem_product, Fintype.mem_piFinset]
        refine ⟨mem_univ _, fun t => mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        have h := congr_fun hx.right t
        simpa [proj, equiv] using h
      · intro p hp
        rw [mem_coe, mem_product, Fintype.mem_piFinset] at hp
        rw [mem_coe, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        funext t
        have h := (mem_filter.mp (hp.right t)).right
        have hval : ∀ (v : Fin n) (hv : v ∈ B t), equiv.symm p v = p.snd t ⟨v, hv⟩ := by
          intro v hv
          have hr := congr_arg Prod.snd (equiv.right_inv p)
          exact congr_fun (congr_fun hr t) ⟨v, hv⟩
        have heq : (∀ v ∈ B t, equiv.symm p v = true) ↔
            ∀ v : {v : Fin n // v ∈ B t}, p.snd t v = true := by
          constructor
          · intro h1 ⟨v, hv⟩; exact (hval v hv).symm.trans (h1 v hv)
          · intro h1 v hv; exact (hval v hv).trans (h1 ⟨v, hv⟩)
        simpa only [proj, heq] using h
      · intro x _; exact equiv.left_inv x
      · intro p _; exact equiv.right_inv p
    rw [hcard_eq, card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      Fintype.card_piFinset, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod]
    have hrest_card : rest.card = n - covered.card := by
      rw [card_sdiff_of_subset (subset_univ covered), card_univ, Fintype.card_fin]
    rw [hrest_card]
    congr 1
    refine prod_congr rfl fun t _ => ?_
    cases hyt : y t
    · have hcompl : fiberT t = univ.erase (fun _ => true) := by
        ext g
        simp only [fiberT, hyt, mem_filter, mem_univ, true_and, mem_erase, ne_eq,
          decide_eq_false_iff_not, and_true]
        constructor
        · intro h htrue; exact h fun v => congr_fun htrue v
        · intro hne hall; exact hne (funext hall)
      rw [hcompl, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, Nat.cast_sub (Nat.one_le_pow _ 2 (by norm_num)), Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one]
      simp
    · have hsingle : fiberT t = {fun _ => true} := by
        ext g
        simp only [fiberT, hyt, mem_filter, mem_univ, true_and, mem_singleton, decide_eq_true_eq]
        constructor
        · intro h; exact funext h
        · rintro rfl v; rfl
      rw [hsingle, card_singleton]
      simp
  have hcard_sum : ((univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card : ℤ) =
      ∑ y ∈ (univ : Finset (Fin k → Bool)).filter (fun y => boolCubeWeight y % q = c % q),
        ((univ.filter fun x : Fin n → Bool => proj x = y).card : ℤ) := by
    have hfilt : (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0) =
        univ.filter (fun x : Fin n → Bool => boolCubeWeight (proj x) % q = c % q) := by
      ext x; simp [hev x]
    rw [hfilt, card_filter, Nat.cast_sum, ← sum_fiberwise (g := proj) univ]
    have hbyy : ∀ y : Fin k → Bool,
        ∑ x ∈ univ.filter (fun x : Fin n → Bool => proj x = y),
          ((if boolCubeWeight (proj x) % q = c % q then 1 else 0 : ℕ) : ℤ) =
        if boolCubeWeight y % q = c % q then
          ((univ.filter fun x : Fin n → Bool => proj x = y).card : ℤ)
        else 0 := by
      intro y
      by_cases hy : boolCubeWeight y % q = c % q
      · rw [ite_eq_left hy]
        have h1 : ∀ x ∈ univ.filter (fun x : Fin n → Bool => proj x = y),
            ((if boolCubeWeight (proj x) % q = c % q then 1 else 0 : ℕ) : ℤ) = 1 := by
          intro x hx; rw [(mem_filter.mp hx).right, ite_eq_left hy]; simp
        rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
      · rw [ite_eq_right hy]
        refine sum_eq_zero fun x hx => ?_
        rw [(mem_filter.mp hx).right, ite_eq_right hy]; simp
    rw [sum_congr rfl fun y _ => hbyy y, ← sum_filter]
  rw [hcard_sum, mul_sum]
  refine sum_congr rfl fun y _ => hfib_card y

private theorem ceil_div_le_sub_add (m j A B : ℕ) (hB : 1 ≤ B) :
    (m - A + B - 1) / B ≤ (m - j - A + B - 1) / B + j := by
  by_cases hle : m - j ≤ A
  · have h1 : m - A ≤ j := by omega
    have h2 : j ≤ j * B := Nat.le_mul_of_pos_right j hB
    have h3 : (m - A + B - 1) / B ≤ j :=
      (Nat.div_le_iff_le_mul_add_pred hB).mpr (by
        have hcomm : B * j = j * B := mul_comm B j
        omega)
    have h0 : 0 ≤ (m - j - A + B - 1) / B := Nat.zero_le _
    omega
  · have h1 : m - A = (m - j - A) + j := by omega
    have h2 : j ≤ j * B := Nat.le_mul_of_pos_right j hB
    have h3 : m - A + B - 1 ≤ (m - j - A + B - 1) + j * B := by omega
    calc (m - A + B - 1) / B
        ≤ ((m - j - A + B - 1) + j * B) / B := Nat.div_le_div_right h3
      _ = (m - j - A + B - 1) / B + j := Nat.add_mul_div_right _ _ hB

private theorem dvd_polyResSum_C_mul_X_sub_one_pow_of_fleck {e m L c k b : ℕ}
    (he : 1 ≤ e) (hLm : L ≤ m) (a : ℤ)
    (hexp : k ≤ b + (L - (2 ^ e - 1) + 2 ^ (e - 1) - 1) / 2 ^ (e - 1)) :
    (2 : ℤ) ^ k ∣ polyResSum m (2 ^ e) c
      (Polynomial.C (a * (2 : ℤ) ^ b) * (Polynomial.X - 1 : Polynomial ℤ) ^ L) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [polyResSum_C_mul, polyResSum_X_sub_one_pow m (2 ^ e) L c hLm]
  have hfl := prime_pow_dvd_fleckSum (p := 2) (e := e) he L c
  have hfl' : (2 : ℤ) ^ ((L - (2 ^ e - 1) + 2 ^ (e - 1) - 1) / 2 ^ (e - 1)) ∣
      fleckSum (2 ^ e) L c := by
    simpa using hfl
  have hmul : (2 : ℤ) ^ (b + (L - (2 ^ e - 1) + 2 ^ (e - 1) - 1) / 2 ^ (e - 1)) ∣
      a * (2 : ℤ) ^ b * ((-1 : ℤ) ^ L * fleckSum (2 ^ e) L c) := by
    rw [pow_add]
    exact mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_of_dvd_right hfl' _)
  exact (pow_dvd_pow (2 : ℤ) hexp).trans hmul

private theorem dvd_fleckSum_of_dvd_polyResSum_zero_term {q m a c d k : ℕ}
    (h : (2 : ℤ) ^ k ∣ polyResSum m q c
      (Polynomial.C ((a.choose 0 : ℤ) * (2 : ℤ) ^ (d * 0)) *
        (Polynomial.X - 1 : Polynomial ℤ) ^ (m - 0))) :
    (2 : ℤ) ^ k ∣ fleckSum q m c := by
  rw [Nat.choose_zero_right, mul_zero, pow_zero, Nat.sub_zero, Nat.cast_one, mul_one,
    polyResSum_C_mul, one_mul, polyResSum_X_sub_one_pow m q m c le_rfl] at h
  have hmul := dvd_mul_of_dvd_right h ((-1 : ℤ) ^ m)
  have hsq : (-1 : ℤ) ^ m * ((-1 : ℤ) ^ m * fleckSum q m c) = fleckSum q m c := by
    rw [← mul_assoc, ← pow_add, show m + m = 2 * m by ring, pow_mul,
      show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul]
  rwa [hsq] at hmul

/-- **Unit-exact block-`AND` optimality of unsigned `ZMod (2 ^ e)` Boolean zero-count
divisibility:** attained with nonempty zero set and exact `2`-adic valuation `μ` for all `e ≥ 1`,
`d ≥ 1`, and `n : ℕ`. -/
theorem exists_bool_zeros_two_pow_exact_valuation {e d : ℕ} (he : 1 ≤ e) (hd : 1 ≤ d) (n : ℕ) :
    let μ := (n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d)
    ∃ P : MvPolynomial (Fin n) (ZMod (2 ^ e)),
      P.totalDegree ≤ d ∧
      1 ≤ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      2 ^ μ ∣ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      ¬ 2 ^ (μ + 1) ∣ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := by
  intro μ
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (1 < 2 ^ e) := ⟨one_lt_pow₀ (by norm_num) (by omega)⟩
  let q := 2 ^ (e - 1)
  have hq_pos : 1 ≤ q := pow_pos (by norm_num : 0 < 2) (e - 1)
  have h2e : 2 * q = 2 ^ e := by rw [← pow_succ', show e - 1 + 1 = e by omega]
  let m := (n + d - 1) / d
  have hμ_eq : (m - (2 ^ e - 1) + q - 1) / q = μ :=
    ceil_div_block_eq n d (2 ^ e - 1) q hd hq_pos
  have hdeg_and : ∀ {k : ℕ} (c : ℕ) (B : Fin k → Finset (Fin n)),
      (∀ t : Fin k, (B t).card ≤ d) →
      (-C (c : ZMod (2 ^ e)) + ∑ t : Fin k, ∏ v ∈ B t, X v :
        MvPolynomial (Fin n) (ZMod (2 ^ e))).totalDegree ≤ d := by
    intro k c B hBcard
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_neg, totalDegree_C]; exact Nat.zero_le d
    · refine totalDegree_finsetSum_le fun t _ => (totalDegree_finsetProd _ _).trans ?_
      calc ∑ v ∈ B t, (X v : MvPolynomial (Fin n) (ZMod (2 ^ e))).totalDegree
          = (B t).card := by simp [totalDegree_X]
        _ ≤ d := hBcard t
  have hμ_dvd : ∀ P : MvPolynomial (Fin n) (ZMod (2 ^ e)), P.totalDegree ≤ d →
      2 ^ μ ∣ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := by
    intro P hPdeg
    have h := two_pow_dvd_card_bool_common_zeros (n := n) (r := 1) (M := 2 ^ (e - 1) * d)
      (Nat.mul_pos hq_pos hd) (fun _ => e) (fun _ => d) (fun _ => he) (fun _ => P)
      (fun _ => hPdeg) (fun _ => le_rfl)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul,
      forall_const] using h
  by_cases hm_small : m ≤ 2 ^ e - 1
  · have hμ0 : μ = 0 := by
      rw [← hμ_eq, Nat.sub_eq_zero_of_le hm_small, zero_add, Nat.div_eq_of_lt (by omega)]
    let B : Fin m → Finset (Fin n) := fun t => univ.filter (fun v : Fin n => v.val / d = t.val)
    have hBcard : ∀ t : Fin m, (B t).card ≤ d := fun t => card_filter_div_eq_le n d hd t.val
    let P : MvPolynomial (Fin n) (ZMod (2 ^ e)) :=
      -C (m : ZMod (2 ^ e)) + ∑ t : Fin m, ∏ v ∈ B t, X v
    have hPdeg : P.totalDegree ≤ d := hdeg_and m B hBcard
    have hsingle : (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0) = {fun _ => true} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      have hblock : ∀ t : Fin m,
          eval (boolPoint x) (∏ v ∈ B t, X v : MvPolynomial (Fin n) (ZMod (2 ^ e))) =
            if ∀ v ∈ B t, x v = true then 1 else 0 := by
        intro t
        simp only [map_prod, eval_X, boolPoint]
        by_cases h : ∀ v ∈ B t, x v = true
        · rw [ite_eq_left h]; exact prod_eq_one fun v hv => ite_eq_left (h v hv)
        · rw [ite_eq_right h]; push Not at h; obtain ⟨v, hv, hxv⟩ := h
          exact prod_eq_zero hv (ite_eq_right hxv)
      let cnt := (univ.filter fun t : Fin m => ∀ v ∈ B t, x v = true).card
      have hcnt_le : cnt ≤ m := by
        simpa only [cnt, card_univ, Fintype.card_fin] using
          card_filter_le (univ : Finset (Fin m)) (fun t => ∀ v ∈ B t, x v = true)
      have hPev : evalOnBool P x = ((cnt : ℕ) : ZMod (2 ^ e)) - (m : ZMod (2 ^ e)) := by
        simp only [P, evalOnBool, map_add, map_neg, eval_C, map_sum]
        rw [sub_eq_neg_add]
        congr 1
        dsimp only [cnt]
        rw [sum_congr rfl fun t _ => hblock t, card_filter, Nat.cast_sum]
        refine sum_congr rfl fun t _ => by split_ifs <;> simp
      rw [hPev, sub_eq_zero, ZMod.natCast_eq_natCast_iff']
      have h2epos : 0 < 2 ^ e := pow_pos (by norm_num) e
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      constructor
      · intro hcnt
        have hall_t : ∀ t : Fin m, ∀ v ∈ B t, x v = true := by
          have hfilt : (univ.filter fun t : Fin m => ∀ v ∈ B t, x v = true) = univ :=
            Finset.eq_univ_of_card _ (by simpa [cnt] using hcnt)
          intro t
          have ht : t ∈ univ.filter fun t : Fin m => ∀ v ∈ B t, x v = true := by
            rw [hfilt]; exact mem_univ t
          exact (mem_filter.mp ht).right
        funext v
        exact hall_t ⟨v.val / d, div_lt_ceil_div v.isLt hd⟩ v (mem_filter.mpr ⟨mem_univ v, rfl⟩)
      · rintro rfl
        simp [cnt]
    refine ⟨P, hPdeg, ?_, hμ_dvd P hPdeg, ?_⟩
    · rw [hsingle, card_singleton]
    · rw [hsingle, card_singleton, hμ0]
      decide
  · push Not at hm_small
    by_cases hd1 : d = 1
    · subst hd1
      have hm_eq : m = n := by simp [m]
      obtain ⟨c, _, hc_ndvd⟩ := exists_fleckSum_not_prime_pow_succ_dvd (p := 2) (e := e) he n
      have hμ_n : (n - (2 ^ e - 1) + (2 - 1) * 2 ^ (e - 1) - 1) / ((2 - 1) * 2 ^ (e - 1)) = μ := by
        simpa [hm_eq, q] using hμ_eq
      rw [hμ_n] at hc_ndvd
      let P : MvPolynomial (Fin n) (ZMod (2 ^ e)) := -C (c : ZMod (2 ^ e)) + ∑ v : Fin n, X v
      have hPdeg : P.totalDegree ≤ 1 := by
        refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · rw [totalDegree_neg, totalDegree_C]; exact Nat.zero_le 1
        · refine totalDegree_finsetSum_le fun v _ => by rw [totalDegree_X]
      have hcard_abs :
          ((univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card : ℤ) =
            (if c % 2 = 0 then (1 : ℤ) else -1) * fleckSum (2 ^ e) n c := by
        have hev : ∀ x : Fin n → Bool,
            evalOnBool P x = 0 ↔ boolCubeWeight x % 2 ^ e = c % 2 ^ e := by
          intro x
          have hPev : evalOnBool P x =
              ((boolCubeWeight x : ℕ) : ZMod (2 ^ e)) - (c : ZMod (2 ^ e)) := by
            simp only [P, evalOnBool, map_add, map_neg, eval_C, map_sum, eval_X, boolPoint]
            rw [sub_eq_neg_add]
            congr 1
            rw [boolCubeWeight, card_filter, Nat.cast_sum]
            refine sum_congr rfl fun v _ => by cases x v <;> simp
          rw [hPev, sub_eq_zero, ZMod.natCast_eq_natCast_iff']
        have hfl_eq : (if c % 2 = 0 then (1 : ℤ) else -1) * fleckSum (2 ^ e) n c =
            ∑ w ∈ (range (n + 1)).filter (fun w => w % 2 ^ e = c % 2 ^ e), (n.choose w : ℤ) := by
          simp only [fleckSum, mul_sum]
          refine sum_congr rfl fun w hw => ?_
          have hwm : w % 2 ^ e = c % 2 ^ e := (mem_filter.mp hw).right
          have h2dvd : 2 ∣ 2 ^ e := ⟨q, h2e.symm⟩
          have hw2 : w % 2 = c % 2 := by
            rw [← Nat.mod_mod_of_dvd w h2dvd, ← Nat.mod_mod_of_dvd c h2dvd, hwm]
          rw [hw2]
          by_cases hc2 : c % 2 = 0 <;> simp [hc2]
        rw [hfl_eq, card_filter, Nat.cast_sum]
        have hfib := sum_fiberwise_of_maps_to
          (s := univ) (t := range (n + 1)) (g := fun x : Fin n → Bool => boolCubeWeight x)
          (fun x _ => mem_range.mpr (Nat.lt_succ_of_le (by
            simpa [boolCubeWeight] using
              card_filter_le (univ : Finset (Fin n)) (fun v => x v = true))))
          (fun x => ((if evalOnBool P x = 0 then 1 else 0 : ℕ) : ℤ))
        rw [← hfib]
        have hbyw : ∀ w ∈ range (n + 1),
            ∑ x ∈ univ.filter (fun x : Fin n → Bool => boolCubeWeight x = w),
              ((if evalOnBool P x = 0 then 1 else 0 : ℕ) : ℤ) =
            if w % 2 ^ e = c % 2 ^ e then (n.choose w : ℤ) else 0 := by
          intro w _
          by_cases hwm : w % 2 ^ e = c % 2 ^ e
          · rw [ite_eq_left hwm]
            have h1 : ∀ x ∈ univ.filter (fun x : Fin n → Bool => boolCubeWeight x = w),
                ((if evalOnBool P x = 0 then 1 else 0 : ℕ) : ℤ) = 1 := by
              intro x hx
              rw [ite_eq_left ((hev x).mpr (by rw [(mem_filter.mp hx).right, hwm]))]; simp
            rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, card_filter_boolCubeWeight_eq]
          · rw [ite_eq_right hwm]
            refine sum_eq_zero fun x hx => ?_
            rw [ite_eq_right (mt (hev x).mp (by rw [(mem_filter.mp hx).right]; exact hwm))]; simp
        rw [sum_congr rfl hbyw, ← sum_filter]
      have hndvd : ¬ 2 ^ (μ + 1) ∣
          (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := by
        intro hdvd
        have hZ : (2 : ℤ) ^ (μ + 1) ∣
            ((univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card : ℤ) := by
          exact_mod_cast hdvd
        rw [hcard_abs] at hZ
        have hfl_dvd : (2 : ℤ) ^ (μ + 1) ∣ fleckSum (2 ^ e) n c := by
          have hmul := dvd_mul_of_dvd_right hZ (if c % 2 = 0 then (1 : ℤ) else -1)
          have hsq : (if c % 2 = 0 then (1 : ℤ) else -1) *
              ((if c % 2 = 0 then (1 : ℤ) else -1) * fleckSum (2 ^ e) n c) =
              fleckSum (2 ^ e) n c := by split_ifs <;> ring
          rwa [hsq] at hmul
        exact hc_ndvd hfl_dvd
      have hpos : 1 ≤ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := by
        by_contra h0
        have hcard0 : (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card = 0 := by omega
        exact hndvd (hcard0 ▸ dvd_zero _)
      exact ⟨P, hPdeg, hpos, hμ_dvd P hPdeg, hndvd⟩
    · have hd2 : 2 ≤ d := by omega
      have hm_ge : 2 ^ e ≤ m := by omega
      have hm_pos : 1 ≤ m := by have := pow_pos (by norm_num : 0 < 2) e; omega
      have hn_gt : (m - 1) * d < n := by
        have h1 : m - 1 < (n + d - 1) / d := by omega
        have h2 : (m - 1 + 1) * d ≤ n + d - 1 :=
          (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
        have h3 : (m - 1 + 1) * d = (m - 1) * d + d := by ring
        omega
      have hn_le : n ≤ m * d := by
        have hdiv : d * m + (n + d - 1) % d = n + d - 1 := Nat.div_add_mod (n + d - 1) d
        have hlt' : (n + d - 1) % d < d := Nat.mod_lt (n + d - 1) (by omega)
        have hcomm : d * m = m * d := mul_comm d m
        have hm0 : 0 ≤ m * d := Nat.zero_le _
        omega
      let r := n - (m - 1) * d
      have hr1 : 1 ≤ r := by omega
      have hrd : r ≤ d := by
        have hmul : m * d = (m - 1) * d + d := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega]
          ring
        omega
      by_cases hdrop : r = 1 ∧ q ∣ m
      · -- Subcase 3a: drop singleton last block, keep `m - 1` blocks of size `d` and 1 free var
        let m' := m - 1
        let μ' := (m' - (2 ^ e - 1) + q - 1) / q
        have hμ_rel : μ = μ' + 1 := by
          rcases hdrop.right with ⟨q₀, hq₀⟩
          have hq₀_ge : 2 ≤ q₀ := by
            by_contra hlt
            have : q₀ ≤ 1 := by omega
            have : q * q₀ ≤ q := by nlinarith
            omega
          have hμ_val : μ = q₀ - 1 := by
            rw [← hμ_eq]
            have hnum : m - (2 ^ e - 1) + q - 1 = (q₀ - 1) * q := by
              have : (q₀ - 1) * q = q * q₀ - q := by
                rw [Nat.sub_mul, one_mul, mul_comm]
              omega
            rw [hnum, Nat.mul_div_left _ hq_pos]
          have hμ'_val : μ' = q₀ - 2 := by
            simp only [μ', m']
            have hnum : m - 1 - (2 ^ e - 1) + q - 1 = (q₀ - 2) * q + (q - 1) := by
              have : (q₀ - 2) * q + q = (q₀ - 1) * q := by
                rw [← add_one_mul, show q₀ - 2 + 1 = q₀ - 1 by omega]
              have : (q₀ - 1) * q = q * q₀ - q := by
                rw [Nat.sub_mul, one_mul, mul_comm]
              omega
            rw [hnum, mul_comm (q₀ - 2) q, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (by omega),
              add_zero]
          omega
        obtain ⟨c, _, hc_ndvd⟩ := exists_fleckSum_not_prime_pow_succ_dvd (p := 2) (e := e) he m'
        have hμ'_eq : (m' - (2 ^ e - 1) + (2 - 1) * 2 ^ (e - 1) - 1) / ((2 - 1) * 2 ^ (e - 1)) =
            μ' := by simp [μ', q]
        rw [hμ'_eq] at hc_ndvd
        let B : Fin m' → Finset (Fin n) := fun t =>
          univ.filter (fun v : Fin n => v.val / d = t.val)
        have hBcard : ∀ t : Fin m', (B t).card = d := fun t =>
          card_filter_div_eq_of_mul_le n d t.val hd
            ((Nat.mul_le_mul_right d t.isLt).trans (le_of_lt hn_gt))
        have hBdisj : ∀ t₁ t₂ : Fin m', t₁ ≠ t₂ → Disjoint (B t₁) (B t₂) := fun _ _ hne =>
          disjoint_filter_div_eq hne
        let P : MvPolynomial (Fin n) (ZMod (2 ^ e)) :=
          -C (c : ZMod (2 ^ e)) + ∑ t : Fin m', ∏ v ∈ B t, X v
        have hPdeg : P.totalDegree ≤ d := hdeg_and c B fun t => le_of_eq (hBcard t)
        have hcov_card : (univ.biUnion B).card = m' * d := by
          rw [card_biUnion fun t₁ _ t₂ _ hne => hBdisj t₁ t₂ hne]
          simp [hBcard]
        have hfree : n - (univ.biUnion B).card = 1 := by
          rw [hcov_card]; have := hdrop.left; omega
        have hcount := card_block_and_zeros (q := 2 ^ e) c B hBdisj
        simp only [hfree, pow_one, hBcard] at hcount
        have hpoly : ∏ _ : Fin m', (Polynomial.C ((2 : ℤ) ^ d - 1) + Polynomial.X) =
            ∑ j ∈ range (m' + 1),
              Polynomial.C ((m'.choose j : ℤ) * (2 : ℤ) ^ (d * j)) *
                (Polynomial.X - 1 : Polynomial ℤ) ^ (m' - j) := by
          have h1 : ∏ _ : Fin m', (Polynomial.C ((2 : ℤ) ^ d - 1) + Polynomial.X) =
              (Polynomial.C ((2 : ℤ) ^ d) + (Polynomial.X - 1)) ^ m' := by
            rw [prod_const, card_univ, Fintype.card_fin]
            congr 1
            rw [map_sub, map_one]
            ring
          rw [h1, add_pow]
          refine sum_congr rfl fun j _ => ?_
          rw [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_eq_natCast, Polynomial.C_pow,
            ← pow_mul]
          ring
        have hndvd_res : ¬ (2 : ℤ) ^ (μ' + 1) ∣
            polyResSum m' (2 ^ e) c
              (∏ _ : Fin m', (Polynomial.C ((2 : ℤ) ^ d - 1) + Polynomial.X)) := by
          rw [hpoly, map_sum, sum_range_succ']
          have hrest_dvd : (2 : ℤ) ^ (μ' + 1) ∣
              ∑ j ∈ range m',
                polyResSum m' (2 ^ e) c
                  (Polynomial.C ((m'.choose (j + 1) : ℤ) * (2 : ℤ) ^ (d * (j + 1))) *
                    (Polynomial.X - 1) ^ (m' - (j + 1))) := by
            refine Finset.dvd_sum fun j _ =>
              dvd_polyResSum_C_mul_X_sub_one_pow_of_fleck he (by omega) _ (by
                have h1 := ceil_div_le_sub_add m' (j + 1) (2 ^ e - 1) q hq_pos
                have h2 : 2 * (j + 1) ≤ d * (j + 1) := Nat.mul_le_mul_right (j + 1) hd2
                dsimp only [μ', q] at h1 ⊢
                omega)
          intro hall
          have h0_dvd : (2 : ℤ) ^ (μ' + 1) ∣
              polyResSum m' (2 ^ e) c
                (Polynomial.C ((m'.choose 0 : ℤ) * (2 : ℤ) ^ (d * 0)) *
                  (Polynomial.X - 1) ^ (m' - 0)) :=
            (dvd_add_right hrest_dvd).mp hall
          exact hc_ndvd (dvd_fleckSum_of_dvd_polyResSum_zero_term h0_dvd)
        have hndvd : ¬ 2 ^ (μ + 1) ∣
            (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := fun hdvd => by
          have hZ : (2 : ℤ) ^ (μ + 1) ∣
              ((univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card : ℤ) := by
            exact_mod_cast hdvd
          rw [hcount, hμ_rel, show μ' + 1 + 1 = (μ' + 1) + 1 by ring, pow_succ'] at hZ
          exact hndvd_res ((mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hZ)
        have hpos : 1 ≤ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card :=
          Nat.pos_of_ne_zero fun h0 => hndvd (h0 ▸ dvd_zero _)
        exact ⟨P, hPdeg, hpos, hμ_dvd P hPdeg, hndvd⟩
      · -- Subcase 3b: `r ≥ 2` or `¬ q ∣ m`; use all `m` blocks (`m - 1` of size `d`, 1 of size `r`)
        obtain ⟨c, _, hc_ndvd⟩ := exists_fleckSum_not_prime_pow_succ_dvd (p := 2) (e := e) he m
        have hμ_m :
            (m - (2 ^ e - 1) + (2 - 1) * 2 ^ (e - 1) - 1) / ((2 - 1) * 2 ^ (e - 1)) = μ := by
          simpa [q] using hμ_eq
        rw [hμ_m] at hc_ndvd
        let B : Fin m → Finset (Fin n) := fun t =>
          univ.filter (fun v : Fin n => v.val / d = t.val)
        have hBdisj : ∀ t₁ t₂ : Fin m, t₁ ≠ t₂ → Disjoint (B t₁) (B t₂) := fun _ _ hne =>
          disjoint_filter_div_eq hne
        have hBcard_lt : ∀ t : Fin m, t.val < m - 1 → (B t).card = d := fun t ht =>
          card_filter_div_eq_of_mul_le n d t.val hd
            ((Nat.mul_le_mul_right d ht).trans (by omega))
        let tLast : Fin m := ⟨m - 1, by omega⟩
        have hBcard_last : (B tLast).card = r := by
          have hbij : (B tLast).card = (range r).card := by
            refine card_nbij' (fun v : Fin n => v.val % d)
              (fun s => if hs : s < r then ⟨(m - 1) * d + s, by omega⟩ else ⟨0, by omega⟩)
              ?_ ?_ ?_ ?_
            · intro v hv
              rw [mem_coe, mem_filter] at hv
              rw [mem_coe, mem_range]
              have hdiv := Nat.div_add_mod v.val d
              have hv1 : v.val / d = m - 1 := hv.right
              have hvlt : v.val < n := v.isLt
              rw [hv1, mul_comm d (m - 1)] at hdiv
              dsimp only [r]
              omega
            · intro s hs
              rw [mem_coe, mem_range] at hs
              rw [mem_coe, mem_filter]
              refine ⟨mem_univ _, ?_⟩
              simp only [hs, ↓reduceDIte]
              rw [mul_comm (m - 1) d, Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt (by omega : s < d), add_zero]
            · intro v hv
              rw [mem_coe, mem_filter] at hv
              have hdiv := Nat.div_add_mod v.val d
              have hv1 : v.val / d = m - 1 := hv.right
              have hvlt : v.val < n := v.isLt
              rw [hv1, mul_comm d (m - 1)] at hdiv
              have hlt : v.val % d < r := by dsimp only [r]; omega
              simp only [hlt, ↓reduceDIte]
              ext
              dsimp only
              omega
            · intro s hs
              rw [mem_coe, mem_range] at hs
              simp only [hs, ↓reduceDIte]
              rw [mul_comm (m - 1) d, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : s < d)]
          rw [hbij, card_range]
        have hBcard_le : ∀ t : Fin m, (B t).card ≤ d := by
          intro t
          by_cases ht : t.val < m - 1
          · exact le_of_eq (hBcard_lt t ht)
          · have hteq : t = tLast := Fin.ext (show t.val = m - 1 by have := t.isLt; omega)
            rw [hteq, hBcard_last]
            exact hrd
        have hcov : univ.biUnion B = univ := by
          ext v
          simp only [mem_biUnion, mem_univ, true_and, iff_true]
          have hlt : v.val / d < m := by
            rw [Nat.div_lt_iff_lt_mul (by omega)]
            have hvlt : v.val < n := v.isLt
            have hcomm : m * d = d * m := mul_comm m d
            omega
          exact ⟨⟨v.val / d, hlt⟩, mem_filter.mpr ⟨mem_univ v, rfl⟩⟩
        let P : MvPolynomial (Fin n) (ZMod (2 ^ e)) :=
          -C (c : ZMod (2 ^ e)) + ∑ t : Fin m, ∏ v ∈ B t, X v
        have hPdeg : P.totalDegree ≤ d := hdeg_and c B hBcard_le
        have hcount := card_block_and_zeros (q := 2 ^ e) c B hBdisj
        dsimp only at hcount
        rw [hcov, card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, one_mul] at hcount
        have hpoly : ∏ t : Fin m, (Polynomial.C ((2 : ℤ) ^ (B t).card - 1) + Polynomial.X) =
            (∑ j ∈ range m,
              Polynomial.C (((m - 1).choose j : ℤ) * (2 : ℤ) ^ (d * j)) *
                (Polynomial.X - 1 : Polynomial ℤ) ^ (m - j)) +
            ∑ j ∈ range m,
              Polynomial.C (((m - 1).choose j : ℤ) * (2 : ℤ) ^ (d * j + r)) *
                (Polynomial.X - 1 : Polynomial ℤ) ^ (m - 1 - j) := by
          have hsplit : ∏ t : Fin m, (Polynomial.C ((2 : ℤ) ^ (B t).card - 1) + Polynomial.X) =
              (Polynomial.C ((2 : ℤ) ^ d) + (Polynomial.X - 1)) ^ (m - 1) *
                (Polynomial.C ((2 : ℤ) ^ r) + (Polynomial.X - 1)) := by
            rw [← mul_prod_erase univ _ (mem_univ tLast), hBcard_last, mul_comm]
            congr 1
            · have hall : ∀ t ∈ univ.erase tLast,
                  Polynomial.C ((2 : ℤ) ^ (B t).card - 1) + Polynomial.X =
                    Polynomial.C ((2 : ℤ) ^ d) + (Polynomial.X - 1) := by
                intro t ht
                have hne : t ≠ tLast := ne_of_mem_erase ht
                have hlt : t.val < m - 1 := by
                  have := t.isLt
                  have hne' : t.val ≠ m - 1 := fun h => hne (Fin.ext h)
                  omega
                rw [hBcard_lt t hlt, map_sub, map_one]
                ring
              rw [prod_congr rfl hall, prod_const, card_erase_of_mem (mem_univ tLast), card_univ,
                Fintype.card_fin]
            · rw [map_sub, map_one]; ring
          rw [hsplit, mul_add, add_pow, sum_mul, sum_mul]
          rw [show m - 1 + 1 = m by omega, add_comm]
          congr 1
          · refine sum_congr rfl fun j hj => ?_
            have hjm : j ≤ m - 1 := by have := mem_range.mp hj; omega
            rw [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_eq_natCast, Polynomial.C_pow,
              ← pow_mul]
            have hpow : (Polynomial.X - 1 : Polynomial ℤ) ^ (m - 1 - j) * (Polynomial.X - 1) =
                (Polynomial.X - 1) ^ (m - j) := by
              rw [← pow_succ, show m - 1 - j + 1 = m - j by omega]
            calc Polynomial.C (2 : ℤ) ^ (d * j) * (Polynomial.X - 1) ^ (m - 1 - j) *
                  ((m - 1).choose j : Polynomial ℤ) * (Polynomial.X - 1)
                = ((m - 1).choose j : Polynomial ℤ) * Polynomial.C (2 : ℤ) ^ (d * j) *
                    ((Polynomial.X - 1) ^ (m - 1 - j) * (Polynomial.X - 1)) := by ring
              _ = _ := by rw [hpow]
          · refine sum_congr rfl fun j _ => ?_
            rw [Polynomial.C_mul, pow_add, Polynomial.C_mul, Polynomial.C_pow,
              Polynomial.C_eq_natCast, Polynomial.C_pow, ← pow_mul, Polynomial.C_pow]
            ring
        have hndvd_res : ¬ (2 : ℤ) ^ (μ + 1) ∣
            polyResSum m (2 ^ e) c
              (∏ t : Fin m, (Polynomial.C ((2 : ℤ) ^ (B t).card - 1) + Polynomial.X)) := by
          rw [hpoly, map_add, map_sum, map_sum]
          have hsum1 :
              ∑ j ∈ range m,
                polyResSum m (2 ^ e) c
                  (Polynomial.C (((m - 1).choose j : ℤ) * (2 : ℤ) ^ (d * j)) *
                    (Polynomial.X - 1) ^ (m - j)) =
              (∑ j ∈ range (m - 1),
                polyResSum m (2 ^ e) c
                  (Polynomial.C (((m - 1).choose (j + 1) : ℤ) * (2 : ℤ) ^ (d * (j + 1))) *
                    (Polynomial.X - 1) ^ (m - (j + 1)))) +
                polyResSum m (2 ^ e) c
                  (Polynomial.C (((m - 1).choose 0 : ℤ) * (2 : ℤ) ^ (d * 0)) *
                    (Polynomial.X - 1) ^ (m - 0)) := by
            have hrg : range m = range ((m - 1) + 1) := by congr 1; omega
            rw [hrg]
            exact sum_range_succ' _ (m - 1)
          rw [hsum1]
          have hdvd1 : (2 : ℤ) ^ (μ + 1) ∣
              ∑ j ∈ range (m - 1),
                polyResSum m (2 ^ e) c
                  (Polynomial.C (((m - 1).choose (j + 1) : ℤ) * (2 : ℤ) ^ (d * (j + 1))) *
                    (Polynomial.X - 1) ^ (m - (j + 1))) := by
            refine Finset.dvd_sum fun j _ =>
              dvd_polyResSum_C_mul_X_sub_one_pow_of_fleck he (by omega) _ (by
                have h1 := ceil_div_le_sub_add m (j + 1) (2 ^ e - 1) q hq_pos
                have h2 : 2 * (j + 1) ≤ d * (j + 1) := Nat.mul_le_mul_right (j + 1) hd2
                rw [← hμ_eq]
                dsimp only [q] at h1 ⊢
                omega)
          have hdvd2 : (2 : ℤ) ^ (μ + 1) ∣
              ∑ j ∈ range m,
                polyResSum m (2 ^ e) c
                  (Polynomial.C (((m - 1).choose j : ℤ) * (2 : ℤ) ^ (d * j + r)) *
                    (Polynomial.X - 1) ^ (m - 1 - j)) := by
            refine Finset.dvd_sum fun j _ =>
              dvd_polyResSum_C_mul_X_sub_one_pow_of_fleck he (by omega) _ ?_
            let μj := (m - 1 - j - (2 ^ e - 1) + q - 1) / q
            change μ + 1 ≤ d * j + r + μj
            by_cases hj0 : j = 0
            · subst hj0
              rw [mul_zero, zero_add]
              by_cases hr2 : 2 ≤ r
              · have h1 := ceil_div_le_sub_add m 1 (2 ^ e - 1) q hq_pos
                simp only [μj, Nat.sub_zero]
                omega
              · have hr_eq1 : r = 1 := by omega
                have hndvd_q : ¬ q ∣ m := fun hqm => hdrop ⟨hr_eq1, hqm⟩
                have hμ_same : μ = μj := by
                  rw [← hμ_eq]
                  simp only [μj, Nat.sub_zero]
                  have hnum1 : m - (2 ^ e - 1) + q - 1 = m - q := by omega
                  have hnum2 : m - 1 - (2 ^ e - 1) + q - 1 = m - q - 1 := by omega
                  rw [hnum1, hnum2]
                  have hmod_pos : 0 < (m - q) % q := by
                    by_contra h0
                    have h0' : (m - q) % q = 0 := by omega
                    have hqd : q ∣ m - q := Nat.dvd_of_mod_eq_zero h0'
                    exact hndvd_q (by
                      have : m = m - q + q := by omega
                      rw [this]; exact dvd_add hqd dvd_rfl)
                  have hdiv := Nat.div_add_mod (m - q) q
                  have hlt : (m - q) % q < q := Nat.mod_lt (m - q) hq_pos
                  have hsub1 : m - q - 1 = q * ((m - q) / q) + ((m - q) % q - 1) := by omega
                  have hdiv0 : ((m - q) % q - 1) / q = 0 := Nat.div_eq_of_lt (by omega)
                  rw [hsub1, Nat.mul_add_div hq_pos, hdiv0, add_zero]
                omega
            · have hj1 : 1 ≤ j := by omega
              have h1 := ceil_div_le_sub_add m (j + 1) (2 ^ e - 1) q hq_pos
              have h2 : 2 * j ≤ d * j := Nat.mul_le_mul_right j hd2
              have hsub : m - (j + 1) = m - 1 - j := by omega
              rw [hsub] at h1
              omega
          intro hall
          have h0_dvd : (2 : ℤ) ^ (μ + 1) ∣
              polyResSum m (2 ^ e) c
                (Polynomial.C (((m - 1).choose 0 : ℤ) * (2 : ℤ) ^ (d * 0)) *
                  (Polynomial.X - 1) ^ (m - 0)) := by
            have h1 := (dvd_add_left hdvd2).mp hall
            exact (dvd_add_right hdvd1).mp h1
          exact hc_ndvd (dvd_fleckSum_of_dvd_polyResSum_zero_term h0_dvd)
        have hndvd : ¬ 2 ^ (μ + 1) ∣
            (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := fun hdvd =>
          hndvd_res (hcount ▸ (by exact_mod_cast hdvd))
        have hpos : 1 ≤ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card :=
          Nat.pos_of_ne_zero fun h0 => hndvd (h0 ▸ dvd_zero _)
        exact ⟨P, hPdeg, hpos, hμ_dvd P hPdeg, hndvd⟩

/-- **McEliece's binary Reed–Muller weight and all-character Walsh divisibility (1972):** for every
`P : MvPolynomial (Fin n) (ZMod 2)` with `P.totalDegree ≤ d` (`1 ≤ d`), `2 ^ ((n + d - 1) / d - 1)`
divides the Hamming weight of `P` and `(2 : ℤ) ^ ((n + d - 1) / d)` divides `polyWalshSum P S` for
every `S`. -/
theorem two_pow_dvd_polyWalshSum {n d : ℕ} (hd : 1 ≤ d)
    (P : MvPolynomial (Fin n) (ZMod 2)) (hdeg : P.totalDegree ≤ d) (S : Finset (Fin n)) :
    2 ^ ((n + d - 1) / d - 1) ∣ (univ.filter fun x : Fin n → Bool => evalOnBool P x ≠ 0).card ∧
      (2 : ℤ) ^ ((n + d - 1) / d) ∣ polyWalshSum P S := by
  have hexp_sub : (n - d + d - 1) / d = (n + d - 1) / d - 1 := by
    by_cases hnd : n ≤ d
    · rw [Nat.sub_eq_zero_of_le hnd, zero_add, Nat.div_eq_of_lt (by omega)]
      have hle : (n + d - 1) / d ≤ 1 := (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
      omega
    · rw [show n + d - 1 = (n - d + d - 1) + d by omega, Nat.add_div_right _ (by omega),
        Nat.add_sub_cancel]
  have hzero := two_pow_dvd_card_bool_common_zeros (n := n) (r := 1) (M := d) hd
    (fun _ => 1) (fun _ => d) (fun _ => le_rfl) (fun _ => P) (fun _ => hdeg) (fun _ => by simp)
  have h2sub : 2 ^ 1 - 1 = 1 := by norm_num
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul, h2sub,
    forall_const, hexp_sub] at hzero
  constructor
  · have hsum_card : (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card +
        (univ.filter fun x : Fin n → Bool => evalOnBool P x ≠ 0).card = 2 ^ n := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Bool)))
        (p := fun x => evalOnBool P x = 0)
      simpa only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
    have hle_n : (n + d - 1) / d - 1 ≤ n := by
      have h1 : (n + d - 1) / d ≤ n := by
        by_cases hn0 : n = 0
        · subst hn0
          rw [Nat.div_eq_of_lt (show 0 + d - 1 < d by omega)]
        · exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by
            have : 1 * n ≤ d * n := Nat.mul_le_mul_right n hd
            omega)
      omega
    have h2n : 2 ^ ((n + d - 1) / d - 1) ∣ 2 ^ n := pow_dvd_pow 2 hle_n
    rw [← hsum_card] at h2n
    exact (Nat.dvd_add_right hzero).mp h2n
  · by_cases hn0 : n = 0
    · subst hn0
      rw [Nat.div_eq_of_lt (show 0 + d - 1 < d by omega), pow_zero]
      exact one_dvd _
    · have hpos : 1 ≤ (n + d - 1) / d :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hchar := two_pow_dvd_charBoolZeroSum (n := n) (r := 1) (M := d) hd
        (fun _ => 1) (fun _ => d) (fun _ => le_rfl) (fun _ => P) (fun _ => hdeg)
        (fun _ => by simp) S
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul,
        h2sub, hexp_sub] at hchar
      have hwalsh : polyWalshSum P S =
          2 * charBoolZeroSum (m := fun _ : Fin 1 => 2) (fun _ => P) S -
            ∑ x : Fin n → Bool,
              if (S.filter fun v => x v = true).card % 2 = 0 then (1 : ℤ) else -1 := by
        simp only [polyWalshSum, charBoolZeroSum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun x _ => ?_
        have hpar : (S.filter fun v => x v = true).card % 2 = 0 ∨
            (S.filter fun v => x v = true).card % 2 = 1 := by omega
        by_cases hP : evalOnBool P x = 0 <;> rcases hpar with hev | hodd
        · simp [hP, hev]
        · simp [hP, hodd]
        · simp [hP, hev]
        · simp [hP, hodd]
      rw [hwalsh]
      have hterm1 : (2 : ℤ) ^ ((n + d - 1) / d) ∣
          2 * charBoolZeroSum (m := fun _ : Fin 1 => 2) (fun _ => P) S := by
        have hpow : (2 : ℤ) ^ ((n + d - 1) / d) = 2 * (2 : ℤ) ^ ((n + d - 1) / d - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
        rw [hpow]
        exact mul_dvd_mul_left 2 hchar
      have hterm2 : (2 : ℤ) ^ ((n + d - 1) / d) ∣
          ∑ x : Fin n → Bool,
            if (S.filter fun v => x v = true).card % 2 = 0 then (1 : ℤ) else -1 := by
        have hchar_sum := sum_char_boolMonom S ∅
        simp only [boolMonom_empty, Nat.cast_one, mul_one, card_empty, Nat.sub_zero,
          subset_empty] at hchar_sum
        rw [hchar_sum]
        by_cases hS : S = ∅
        · rw [ite_eq_left hS, hS, card_empty, pow_zero, one_mul]
          have hle_n : (n + d - 1) / d ≤ n :=
            (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by
              have : 1 * n ≤ d * n := Nat.mul_le_mul_right n hd
              omega)
          exact pow_dvd_pow (2 : ℤ) hle_n
        · rw [ite_eq_right hS]
          exact dvd_zero _
      exact dvd_sub hterm1 hterm2

/-- **Unit-exact attainment of McEliece Walsh divisibility:** for all `n : ℕ` and `d ≥ 1`, a sum of
disjoint conjunctions of size at most `d` attains `(polyWalshSum P univ).natAbs = 2 ^ ⌈n / d⌉`. -/
theorem exists_polyWalshSum_abs_eq_two_pow (n d : ℕ) (hd : 1 ≤ d) :
    ∃ P : MvPolynomial (Fin n) (ZMod 2),
      P.totalDegree ≤ d ∧ (polyWalshSum P univ).natAbs = 2 ^ ((n + d - 1) / d) := by
  classical
  let m := (n + d - 1) / d
  let B : Fin m → Finset (Fin n) := fun t => univ.filter (fun v : Fin n => v.val / d = t.val)
  have hBcard : ∀ t : Fin m, (B t).card ≤ d := fun t => card_filter_div_eq_le n d hd t.val
  have hBdisj : ∀ t₁ t₂ : Fin m, t₁ ≠ t₂ → Disjoint (B t₁) (B t₂) := fun _ _ hne =>
    disjoint_filter_div_eq hne
  have hBcov : ∀ v : Fin n, ∃ t : Fin m, v ∈ B t := fun v =>
    ⟨⟨v.val / d, div_lt_ceil_div v.isLt hd⟩, mem_filter.mpr ⟨mem_univ v, rfl⟩⟩
  have hBne : ∀ t : Fin m, (B t).Nonempty := fun t => nonempty_filter_div_eq hd t
  let P : MvPolynomial (Fin n) (ZMod 2) := ∑ t : Fin m, ∏ v ∈ B t, X v
  have hPdeg : P.totalDegree ≤ d := by
    refine totalDegree_finsetSum_le fun t _ => (totalDegree_finsetProd _ _).trans ?_
    calc ∑ v ∈ B t, (X v : MvPolynomial (Fin n) (ZMod 2)).totalDegree
        = (B t).card := by simp [totalDegree_X]
      _ ≤ d := hBcard t
  have huniq : ∀ (v : Fin n) (t : Fin m), v ∈ B t → (hBcov v).choose = t := by
    intro v t hv
    by_contra hne'
    exact Finset.disjoint_left.mp (hBdisj _ _ hne') (hBcov v).choose_spec hv
  let equiv : (Fin n → Bool) ≃ ∀ t : Fin m, {v : Fin n // v ∈ B t} → Bool :=
    { toFun := fun x t v => x v.val
      invFun := fun f v => f (hBcov v).choose ⟨v, (hBcov v).choose_spec⟩
      left_inv := fun x => by ext v; rfl
      right_inv := fun f => by
        funext t ⟨v, hv⟩
        dsimp only
        have ht : (hBcov v).choose = t := huniq v t hv
        have hstep : ∀ (t' : Fin m) (ht' : t' = t) (hmem : v ∈ B t'),
            f t' ⟨v, hmem⟩ = f t ⟨v, hv⟩ := by rintro _ rfl _; rfl
        exact hstep (hBcov v).choose ht (hBcov v).choose_spec }
  have hfactor : polyWalshSum P univ =
      ∏ t : Fin m, ∑ g : {v : Fin n // v ∈ B t} → Bool,
        (-1 : ℤ) ^ ((if ∀ v : {v : Fin n // v ∈ B t}, g v = true then 1 else 0) +
          (univ.filter fun v : {v : Fin n // v ∈ B t} => g v = true).card) := by
    rw [Fintype.prod_sum]
    simp only [polyWalshSum]
    refine sum_nbij' equiv equiv.symm (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (fun x _ => equiv.left_inv x) (fun f _ => equiv.right_inv f) ?_
    intro x _
    rw [prod_pow_eq_pow_sum]
    have hblock : ∀ t : Fin m,
        eval (boolPoint x) (∏ v ∈ B t, X v : MvPolynomial (Fin n) (ZMod 2)) =
          if ∀ v : {v : Fin n // v ∈ B t}, equiv x t v = true then 1 else 0 := by
      intro t
      simp only [map_prod, eval_X, boolPoint, equiv, Equiv.coe_fn_mk]
      by_cases h : ∀ v : {v : Fin n // v ∈ B t}, x v.val = true
      · rw [ite_eq_left h]
        exact prod_eq_one fun v hv => ite_eq_left (h ⟨v, hv⟩)
      · rw [ite_eq_right h]
        push Not at h
        obtain ⟨⟨v, hv⟩, hxv⟩ := h
        exact prod_eq_zero hv (ite_eq_right hxv)
    have hPne : evalOnBool P x ≠ 0 ↔
        (∑ t : Fin m, if ∀ v : {v : Fin n // v ∈ B t}, equiv x t v = true then 1 else 0) % 2 =
          1 := by
      have hPev : evalOnBool P x =
          ((∑ t : Fin m, if ∀ v : {v : Fin n // v ∈ B t}, equiv x t v = true then 1 else 0 : ℕ) :
            ZMod 2) := by
        simp only [P, evalOnBool, map_sum, Nat.cast_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [hblock t]
        split_ifs <;> simp
      rw [hPev, ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
      omega
    have hwt_eq : (univ.filter fun v : Fin n => x v = true).card =
        ∑ t : Fin m, (univ.filter fun v : {v : Fin n // v ∈ B t} => equiv x t v = true).card := by
      have huniv : (univ : Finset (Fin n)) = univ.biUnion B := by
        ext v; simp only [mem_univ, mem_biUnion, true_and, true_iff]; exact hBcov v
      conv_lhs => rw [huniv, filter_biUnion]
      rw [card_biUnion fun t₁ _ t₂ _ hne =>
        Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hBdisj t₁ t₂ hne)]
      refine sum_congr rfl fun t _ => ?_
      refine card_nbij'
        (fun v => if h : v ∈ B t then ⟨v, h⟩ else ⟨(hBne t).choose, (hBne t).choose_spec⟩)
        (fun v => v.val) ?_ ?_ ?_ ?_
      · intro v hv; rw [mem_coe, mem_filter] at hv ⊢; simp [equiv, hv.left, hv.right]
      · intro v hv; rw [mem_coe, mem_filter] at hv ⊢; exact ⟨v.property, hv.right⟩
      · intro v hv; rw [mem_coe, mem_filter] at hv; simp [hv.left]
      · intro v _; simp [v.property]
    rw [sum_add_distrib, ← hwt_eq]
    have hpow : ∀ k : ℕ, (-1 : ℤ) ^ k = if k % 2 = 1 then -1 else 1 := fun k => by
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · rw [pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, ite_eq_right (by omega)]
      · rw [pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul, pow_one,
          ite_eq_left (by omega)]
    have hdec : decide (evalOnBool P x ≠ 0) =
        decide ((∑ t : Fin m,
          if ∀ v : {v : Fin n // v ∈ B t}, equiv x t v = true then 1 else 0) % 2 = 1) := by
      simp [hPne]
    rw [hpow, hdec]
    have hwalsh_bit : ∀ a b : ℕ,
        (if decide (a % 2 = 1) != decide (b % 2 = 1) then (-1 : ℤ) else 1) =
          if (a + b) % 2 = 1 then -1 else 1 := fun a b => by
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        rw [Nat.add_mod, ha, hb] <;> decide
    exact hwalsh_bit _ _
  have hfac_abs : ∀ t : Fin m,
      (∑ g : {v : Fin n // v ∈ B t} → Bool,
        (-1 : ℤ) ^ ((if ∀ v : {v : Fin n // v ∈ B t}, g v = true then 1 else 0) +
          (univ.filter fun v : {v : Fin n // v ∈ B t} => g v = true).card)).natAbs = 2 := by
    intro t
    have htotal : ∑ g : {v : Fin n // v ∈ B t} → Bool,
        (-1 : ℤ) ^ (univ.filter fun v : {v : Fin n // v ∈ B t} => g v = true).card = 0 := by
      have h1 : ∀ g : {v : Fin n // v ∈ B t} → Bool,
          (-1 : ℤ) ^ (univ.filter fun v : {v : Fin n // v ∈ B t} => g v = true).card =
            ∏ v : {v : Fin n // v ∈ B t}, if g v = true then (-1 : ℤ) else 1 := fun g => by
        rw [prod_ite, prod_const, prod_const_one, mul_one]
      simp_rw [h1]
      have hps :
          ∏ v : {v : Fin n // v ∈ B t}, ∑ b : Bool, (if b = true then (-1 : ℤ) else 1) =
            ∑ g : {v : Fin n // v ∈ B t} → Bool,
              ∏ v : {v : Fin n // v ∈ B t}, if g v = true then (-1 : ℤ) else 1 :=
        Fintype.prod_sum (fun (_ : {v : Fin n // v ∈ B t}) (b : Bool) =>
          if b = true then (-1 : ℤ) else 1)
      rw [← hps]
      obtain ⟨v₀, hv₀⟩ := hBne t
      exact prod_eq_zero (mem_univ ⟨v₀, hv₀⟩) (by simp)
    have hdiff :
        (∑ g : {v : Fin n // v ∈ B t} → Bool,
          (-1 : ℤ) ^ ((if ∀ v : {v : Fin n // v ∈ B t}, g v = true then 1 else 0) +
            (univ.filter fun v : {v : Fin n // v ∈ B t} => g v = true).card)) -
        (∑ g : {v : Fin n // v ∈ B t} → Bool,
          (-1 : ℤ) ^ (univ.filter fun v : {v : Fin n // v ∈ B t} => g v = true).card) =
        -2 * (-1 : ℤ) ^ (B t).card := by
      rw [← sum_sub_distrib, sum_eq_single (fun _ => true)]
      · have hfilt : (univ.filter fun _ : {v : Fin n // v ∈ B t} => (true : Bool) = true).card =
            (B t).card := by simp
        rw [ite_eq_left (fun _ => rfl), hfilt, pow_add, pow_one]
        ring
      · intro g _ hne
        have hnot : ¬ ∀ v : {v : Fin n // v ∈ B t}, g v = true := fun h => hne (funext h)
        rw [ite_eq_right hnot, zero_add, sub_self]
      · intro hnot; exact absurd (mem_univ _) hnot
    rw [htotal, sub_zero] at hdiff
    rw [hdiff, Int.natAbs_mul, Int.natAbs_pow]
    norm_num
  refine ⟨P, hPdeg, ?_⟩
  rw [hfactor, Int.natAbs_prod, prod_congr rfl fun t _ => hfac_abs t, prod_const, card_univ,
    Fintype.card_fin]

/-! ### Sharp `MOD_{p^e}` Boolean polynomial degree pincer -/

private theorem evalOnBool_eq_const_of_totalDegree_eq_zero {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (h0 : P.totalDegree = 0) (x y : Fin n → Bool) :
    evalOnBool P x = evalOnBool P y := by
  have hP : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp h0
  rw [hP]
  simp [evalOnBool]

private theorem sum_sign_boolCubeWeight_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ x : Fin n → Bool, (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) = 0 := by
  have h := sum_sign_boolMonom_eq_zero_of_ne_univ (R := ℤ) (n := n) (T := ∅) (by
    intro h0
    have hmem : (⟨0, hn⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := h0 ▸ mem_univ _
    exact notMem_empty _ hmem)
  simpa only [boolMonom_empty, Nat.cast_one, mul_one] using h

private theorem le_mul_of_ceil_div_le {A B v : ℕ} (hB : 1 ≤ B) (h : (A + B - 1) / B ≤ v) :
    A ≤ v * B := by
  by_contra hgt
  push Not at hgt
  have hge : (v + 1) * B ≤ A + B - 1 := by
    have : (v + 1) * B = v * B + B := by ring
    omega
  have hdiv : v + 1 ≤ (A + B - 1) / B := (Nat.le_div_iff_mul_le hB).mpr hge
  omega

/-- **Graded `p`-adic valuation degree lower bound over `ZMod (p ^ e)`:** for any Boolean function
`f : (Fin n → Bool) → Bool` whose alternating false-set sum `Δ` is nonzero, every polynomial `P`
over `ZMod (p ^ e)` (`1 ≤ e`) satisfying `evalOnBool P x = 0 ↔ f x = false` obeys
`n ≤ (p ^ e - 1 + (p - 1) * p ^ (e - 1) * padicValNat p Δ.natAbs) * P.totalDegree`. -/
theorem le_mul_totalDegree_of_bool_zero_iff {p e n : ℕ} [hp : Fact p.Prime] (he : 1 ≤ e)
    (f : (Fin n → Bool) → Bool) (P : MvPolynomial (Fin n) (ZMod (p ^ e)))
    (hrep : ∀ x : Fin n → Bool, evalOnBool P x = 0 ↔ f x = false)
    (hΔ : (∑ x : Fin n → Bool,
      (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) * (if f x = false then 1 else 0)) ≠ 0) :
    let Δ := ∑ x : Fin n → Bool,
      (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) * (if f x = false then 1 else 0)
    n ≤ (p ^ e - 1 + (p - 1) * p ^ (e - 1) * padicValNat p Δ.natAbs) * P.totalDegree := by
  intro Δ
  by_cases hn0 : n = 0
  · subst hn0; exact Nat.zero_le _
  · have hn1 : 1 ≤ n := by omega
    have hd1 : 1 ≤ P.totalDegree := by
      by_contra h0
      have hd0 : P.totalDegree = 0 := by omega
      have hconst : ∀ x : Fin n → Bool, f x = false ↔ f (fun _ => false) = false := fun x => by
        rw [← hrep x, ← hrep (fun _ => false),
          evalOnBool_eq_const_of_totalDegree_eq_zero P hd0 x (fun _ => false)]
      by_cases hf0 : f (fun _ => false) = false
      · have hΔ0 : Δ = 0 := by
          have hall : ∀ x : Fin n → Bool, f x = false := fun x => (hconst x).mpr hf0
          simp only [Δ]
          have h1 : ∀ x : Fin n → Bool,
              (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) *
                (if f x = false then 1 else 0) =
              if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1 := fun x => by
            rw [ite_eq_left (hall x), mul_one]
          rw [sum_congr rfl fun x _ => h1 x]
          exact sum_sign_boolCubeWeight_eq_zero hn1
        exact hΔ hΔ0
      · have hΔ0 : Δ = 0 := by
          simp only [Δ]
          refine sum_eq_zero fun x _ => ?_
          rw [ite_eq_right (mt (hconst x).mp hf0), mul_zero]
        exact hΔ hΔ0
    let d := P.totalDegree
    let φ := (p - 1) * p ^ (e - 1)
    have hφ_pos : 1 ≤ φ :=
      Nat.mul_pos (by have := hp.out.two_le; omega) (pow_pos hp.out.pos (e - 1))
    have hM_pos : 1 ≤ p ^ (e - 1) * d := Nat.mul_pos (pow_pos hp.out.pos (e - 1)) hd1
    have hmain := prime_pow_dvd_signedBoolZeroSum (p := p) (n := n) (r := 1)
      (M := p ^ (e - 1) * d) hM_pos (fun _ => e) (fun _ => d) (fun _ => he) (fun _ => P)
      (fun _ => le_rfl) (fun _ => le_rfl)
    have hsum_eq : signedBoolZeroSum (m := fun _ : Fin 1 => p ^ e) (fun _ => P) = Δ := by
      simp only [signedBoolZeroSum, Δ]
      refine sum_congr rfl fun x _ => ?_
      congr 1
      have hiff : (∀ _ : Fin 1, evalOnBool P x = 0) ↔ f x = false := by simp [hrep x]
      exact if_congr hiff rfl rfl
    rw [hsum_eq] at hmain
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul] at hmain
    have hdvd_nat :
        p ^ ((n - (p ^ e - 1) * d + (p - 1) * (p ^ (e - 1) * d) - 1) /
          ((p - 1) * (p ^ (e - 1) * d))) ∣ Δ.natAbs := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hmain
      simpa only [Int.natAbs_pow, Int.natAbs_natCast] using h1
    have hle_val :
        (n - (p ^ e - 1) * d + φ * d - 1) / (φ * d) ≤ padicValNat p Δ.natAbs := by
      rw [Nat.padicValNat_def]
      have hmul_assoc : (p - 1) * (p ^ (e - 1) * d) = φ * d := by simp only [φ]; ring
      rw [hmul_assoc] at hdvd_nat
      exact (Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one (Int.natAbs_ne_zero.mpr hΔ)).mp hdvd_nat
    have hsub_le := le_mul_of_ceil_div_le (Nat.mul_pos hφ_pos hd1) hle_val
    have hfinal : n ≤ (p ^ e - 1) * d + padicValNat p Δ.natAbs * (φ * d) := by
      have h1 := Nat.sub_le_iff_le_add'.mp hsub_le
      exact h1
    calc n ≤ (p ^ e - 1) * d + padicValNat p Δ.natAbs * (φ * d) := hfinal
      _ = (p ^ e - 1 + φ * padicValNat p Δ.natAbs) * d := by ring

/-- **Unsigned `2`-adic valuation degree lower bound over `ZMod (2 ^ e)`:** for any nonconstant
Boolean function `f`, every `P : MvPolynomial (Fin n) (ZMod (2 ^ e))` (`1 ≤ e`) satisfying
`evalOnBool P x = 0 ↔ f x = false` obeys
`n ≤ (2 ^ e - 1 + 2 ^ (e - 1) * padicValNat 2 #{x | f x = false}) * P.totalDegree`. -/
theorem le_mul_totalDegree_of_bool_zero_iff_two_pow {e n : ℕ} (he : 1 ≤ e)
    (f : (Fin n → Bool) → Bool) (P : MvPolynomial (Fin n) (ZMod (2 ^ e)))
    (hrep : ∀ x : Fin n → Bool, evalOnBool P x = 0 ↔ f x = false)
    (hfalse : ∃ x : Fin n → Bool, f x = false) (htrue : ∃ x : Fin n → Bool, f x = true) :
    n ≤ (2 ^ e - 1 + 2 ^ (e - 1) *
      padicValNat 2 (univ.filter fun x : Fin n → Bool => f x = false).card) * P.totalDegree := by
  obtain ⟨x0, hx0⟩ := hfalse
  obtain ⟨x1, hx1⟩ := htrue
  have hd1 : 1 ≤ P.totalDegree := by
    by_contra h0
    have hd0 : P.totalDegree = 0 := by omega
    have heq := evalOnBool_eq_const_of_totalDegree_eq_zero P hd0 x0 x1
    have h1 : f x1 = false := (hrep x1).mp (heq.symm.trans ((hrep x0).mpr hx0))
    simp [hx1] at h1
  let d := P.totalDegree
  have hM_pos : 1 ≤ 2 ^ (e - 1) * d := Nat.mul_pos (pow_pos (by norm_num) (e - 1)) hd1
  have hmain := two_pow_dvd_card_bool_common_zeros (n := n) (r := 1) (M := 2 ^ (e - 1) * d)
    hM_pos (fun _ => e) (fun _ => d) (fun _ => he) (fun _ => P) (fun _ => le_rfl) (fun _ => le_rfl)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul,
    forall_const] at hmain
  have hfilt_eq : (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0) =
      univ.filter (fun x : Fin n → Bool => f x = false) := by
    ext x; simp [hrep x]
  rw [hfilt_eq] at hmain
  have hcard_ne : (univ.filter fun x : Fin n → Bool => f x = false).card ≠ 0 :=
    card_ne_zero.mpr ⟨x0, mem_filter.mpr ⟨mem_univ x0, hx0⟩⟩
  have hle_val : (n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d) ≤
      padicValNat 2 (univ.filter fun x : Fin n → Bool => f x = false).card := by
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by norm_num) hcard_ne).mp hmain
  have hsub_le := le_mul_of_ceil_div_le hM_pos hle_val
  have hfinal : n ≤ (2 ^ e - 1) * d +
      padicValNat 2 (univ.filter fun x : Fin n → Bool => f x = false).card * (2 ^ (e - 1) * d) := by
    omega
  calc n ≤ (2 ^ e - 1) * d +
        padicValNat 2 (univ.filter fun x : Fin n → Bool => f x = false).card * (2 ^ (e - 1) * d) :=
      hfinal
    _ = (2 ^ e - 1 + 2 ^ (e - 1) *
        padicValNat 2 (univ.filter fun x : Fin n → Bool => f x = false).card) * d := by ring

/-- **Unit-exact weak `OR_n` degree characterization over `ZMod (p ^ e)`:** a polynomial of total
degree at most `d` over `ZMod (p ^ e)` (`1 ≤ e`) vanishes exclusively at `falseⁿ` iff
`n ≤ (p ^ e - 1) * d`. -/
theorem exists_weak_bool_or_prime_pow_iff {p e n d : ℕ} [hp : Fact p.Prime] (he : 1 ≤ e) :
    (∃ P : MvPolynomial (Fin n) (ZMod (p ^ e)),
      P.totalDegree ≤ d ∧ ∀ x : Fin n → Bool, evalOnBool P x = 0 ↔ ∀ v : Fin n, x v = false) ↔
      n ≤ (p ^ e - 1) * d := by
  have : Fact (1 < p ^ e) := ⟨one_lt_pow₀ hp.out.one_lt (by omega)⟩
  constructor
  · rintro ⟨P, hPdeg, hrep⟩
    let f : (Fin n → Bool) → Bool := fun x => decide (∃ v : Fin n, x v = true)
    have hf_rep : ∀ x : Fin n → Bool, evalOnBool P x = 0 ↔ f x = false := by
      intro x
      rw [hrep x]
      simp only [f, decide_eq_false_iff_not, not_exists]
      exact ⟨fun h v => by simp [h v], fun h v => by cases hxv : x v <;> simp_all⟩
    have hΔ : (∑ x : Fin n → Bool,
        (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) *
          (if f x = false then 1 else 0)) = 1 := by
      rw [sum_eq_single (fun _ => false)]
      · have hw0 : boolCubeWeight (fun _ : Fin n => false) = 0 := by simp [boolCubeWeight]
        have hf0 : f (fun _ => false) = false := by simp [f]
        simp [hw0, hf0]
      · intro x _ hne
        have hfx : f x ≠ false := by
          intro hf0
          apply hne
          funext v
          have := (hf_rep x).mpr hf0
          exact (hrep x).mp this v
        rw [ite_eq_right hfx, mul_zero]
      · intro hnot; exact absurd (mem_univ _) hnot
    have hlb := le_mul_totalDegree_of_bool_zero_iff he f P hf_rep (by rw [hΔ]; norm_num)
    simp only [hΔ, Int.natAbs_one, Nat.padicValNat_def, multiplicity_one_right, mul_zero,
      add_zero] at hlb
    exact hlb.trans (Nat.mul_le_mul_left _ hPdeg)
  · intro hle
    by_cases hd0 : d = 0
    · subst hd0
      have hn0 : n = 0 := by omega
      subst hn0
      refine ⟨0, by simp, fun x => ?_⟩
      simp [evalOnBool]
    · have hd1 : 1 ≤ d := by omega
      let m := p ^ e - 1
      let B : Fin m → Finset (Fin n) := fun t => univ.filter (fun v : Fin n => v.val / d = t.val)
      have hBcard : ∀ t : Fin m, (B t).card ≤ d := fun t => card_filter_div_eq_le n d hd1 t.val
      let P : MvPolynomial (Fin n) (ZMod (p ^ e)) := ∑ t : Fin m, (1 - ∏ v ∈ B t, (1 - X v))
      have hPdeg : P.totalDegree ≤ d :=
        totalDegree_finsetSum_le fun t _ =>
          (totalDegree_block_or_le (R := ZMod (p ^ e)) (B t)).trans (hBcard t)
      refine ⟨P, hPdeg, fun x => ?_⟩
      have hblock : ∀ t : Fin m,
          eval (boolPoint x) (1 - ∏ v ∈ B t, (1 - X v) : MvPolynomial (Fin n) (ZMod (p ^ e))) =
            if ∃ v ∈ B t, x v = true then 1 else 0 := by
        intro t
        simp only [map_sub, map_one, map_prod, eval_X, boolPoint]
        by_cases h : ∃ v ∈ B t, x v = true
        · obtain ⟨v, hv, hxv⟩ := h
          rw [ite_eq_left ⟨v, hv, hxv⟩, prod_eq_zero hv (by simp [hxv]), sub_zero]
        · rw [ite_eq_right h]
          push Not at h
          have h1 : ∀ v ∈ B t, (1 : ZMod (p ^ e)) - (if x v = true then 1 else 0) = 1 := by
            intro v hv; simp [h v hv]
          rw [prod_congr rfl h1, prod_const_one, sub_self]
      let K := (univ.filter fun t : Fin m => ∃ v ∈ B t, x v = true).card
      have hK_lt : K < p ^ e := by
        have hKm : K ≤ m := by
          simpa only [K, card_univ, Fintype.card_fin] using
            card_filter_le (univ : Finset (Fin m)) (fun t => ∃ v ∈ B t, x v = true)
        have hpe_pos : 1 ≤ p ^ e := pow_pos hp.out.pos e
        omega
      have hPev : evalOnBool P x = (K : ZMod (p ^ e)) := by
        simp only [P, evalOnBool, map_sum, K, card_filter, Nat.cast_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [hblock t]
        split_ifs <;> simp
      rw [hPev, ZMod.natCast_eq_zero_iff]
      constructor
      · intro hdvd v
        have hK0 : K = 0 := by
          by_contra hne
          exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd) (not_le.mpr hK_lt)
        have hemp : univ.filter (fun t : Fin m => ∃ v ∈ B t, x v = true) = ∅ :=
          card_eq_zero.mp hK0
        have hv_lt : v.val / d < m := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          have hle' : n ≤ m * d := hle
          have hcomm : m * d = d * m := mul_comm m d
          omega
        have hnot : ¬ ∃ w ∈ B ⟨v.val / d, hv_lt⟩, x w = true := by
          intro hex
          have hmem : (⟨v.val / d, hv_lt⟩ : Fin m) ∈
              univ.filter (fun t : Fin m => ∃ w ∈ B t, x w = true) :=
            mem_filter.mpr ⟨mem_univ _, hex⟩
          rw [hemp] at hmem
          exact notMem_empty _ hmem
        push Not at hnot
        have hxv := hnot v (mem_filter.mpr ⟨mem_univ v, rfl⟩)
        cases h' : x v <;> simp_all
      · intro hall
        have hK0 : K = 0 := by
          simp only [K, card_eq_zero, filter_eq_empty_iff]
          intro t _
          push Not
          intro v _
          simp [hall v]
        rw [hK0]
        exact dvd_zero _

/-- **Threshold `THR_k` weak degree bound over `ZMod (p ^ e)`** (`1 ≤ k ≤ n`): every `P` vanishing
precisely on inputs of Hamming weight `< k` satisfies
`n ≤ (p ^ e - 1 + (p - 1) * p ^ (e - 1) * padicValNat p ((n - 1).choose (k - 1))) * P.totalDegree`.
-/
theorem le_mul_totalDegree_of_threshold {p e n k : ℕ} [Fact p.Prime] (he : 1 ≤ e)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (P : MvPolynomial (Fin n) (ZMod (p ^ e)))
    (hrep : ∀ x : Fin n → Bool, evalOnBool P x = 0 ↔ boolCubeWeight x < k) :
    n ≤ (p ^ e - 1 + (p - 1) * p ^ (e - 1) * padicValNat p ((n - 1).choose (k - 1))) *
      P.totalDegree := by
  let f : (Fin n → Bool) → Bool := fun x => decide (k ≤ boolCubeWeight x)
  have hf_rep : ∀ x : Fin n → Bool, evalOnBool P x = 0 ↔ f x = false := by
    intro x; rw [hrep x]; simp [f]
  have hΔ : (∑ x : Fin n → Bool,
      (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) *
        (if f x = false then 1 else 0)) =
      (if (k - 1) % 2 = 0 then (1 : ℤ) else -1) * ((n - 1).choose (k - 1) : ℤ) := by
    have hfib := sum_fiberwise_of_maps_to
      (s := univ) (t := range (n + 1)) (g := fun x : Fin n → Bool => boolCubeWeight x)
      (fun x _ => mem_range.mpr (Nat.lt_succ_of_le (by
        simpa [boolCubeWeight] using
          card_filter_le (univ : Finset (Fin n)) (fun v => x v = true))))
      (fun x => (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) *
        (if f x = false then 1 else 0))
    rw [← hfib]
    have hbyw : ∀ w ∈ range (n + 1),
        ∑ x ∈ univ.filter (fun x : Fin n → Bool => boolCubeWeight x = w),
          (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) *
            (if f x = false then 1 else 0) =
        if w < k then (if w % 2 = 0 then (1 : ℤ) else -1) * (n.choose w : ℤ) else 0 := by
      intro w _
      by_cases hwk : w < k
      · rw [ite_eq_left hwk]
        have h1 : ∀ x ∈ univ.filter (fun x : Fin n → Bool => boolCubeWeight x = w),
            (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) *
              (if f x = false then 1 else 0) =
            if w % 2 = 0 then (1 : ℤ) else -1 := by
          intro x hx
          have hwx := (mem_filter.mp hx).right
          have hfx : f x = false := by simp [f, hwx, hwk]
          rw [hwx, ite_eq_left hfx, mul_one]
        rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, card_filter_boolCubeWeight_eq, mul_comm]
      · rw [ite_eq_right hwk]
        refine sum_eq_zero fun x hx => ?_
        have hwx := (mem_filter.mp hx).right
        have hfx : f x ≠ false := by simp [f, hwx]; omega
        rw [ite_eq_right hfx, mul_zero]
    rw [sum_congr rfl hbyw, ← sum_filter]
    have hfilt : (range (n + 1)).filter (fun w => w < k) = range k := by
      ext w; simp only [mem_filter, mem_range]; omega
    rw [hfilt]
    have hsign : ∀ w : ℕ, (if w % 2 = 0 then (1 : ℤ) else -1) = (-1 : ℤ) ^ w := fun w => by
      by_cases hw : w % 2 = 0
      · rw [ite_eq_left hw, (Nat.even_iff.mpr hw).neg_one_pow]
      · rw [ite_eq_right hw, (Nat.odd_iff.mpr (by omega)).neg_one_pow]
    rw [sum_congr rfl (fun w _ => by rw [hsign w]), hsign (k - 1)]
    simpa only [Nat.sub_add_cancel hk1, Nat.sub_add_cancel (hk1.trans hkn)] using
      (Int.alternating_sum_range_choose_eq_choose (n := n - 1) (m := k - 1))
  have hpos : 0 < (n - 1).choose (k - 1) := Nat.choose_pos (by omega)
  have hΔ_ne : (∑ x : Fin n → Bool,
      (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) *
        (if f x = false then 1 else 0)) ≠ 0 := by
    rw [hΔ]
    apply mul_ne_zero
    · split_ifs <;> norm_num
    · exact Nat.cast_ne_zero.mpr (by omega)
  have hlb := le_mul_totalDegree_of_bool_zero_iff he f P hf_rep hΔ_ne
  have habs : ((if (k - 1) % 2 = 0 then (1 : ℤ) else -1) *
      ((n - 1).choose (k - 1) : ℤ)).natAbs = (n - 1).choose (k - 1) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    split_ifs <;> simp
  simpa only [hΔ, habs] using hlb

/-- **Majority `MAJ_{2m+1}` weak degree bound over `ZMod (p ^ e)`** (after Tsai 1996, Green 2000):
for every prime `p`, `1 ≤ e`, and `1 ≤ m`,
`2 * m + 1 ≤ (p ^ e - 1 + (p - 1) * p ^ (e - 1) * Nat.log p (2 * m)) * P.totalDegree`.
Restricting to `n = p ^ a` (odd prime `p`, `prime_pow_le_mul_totalDegree_of_majority_odd_prime`)
or `n = 2 ^ a + 1` (`p = 2`, `two_pow_add_one_le_mul_totalDegree_of_majority`) removes the
`Nat.log` factor as in Tsai (1996). -/
theorem le_mul_totalDegree_of_majority {p e m : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hm : 1 ≤ m)
    (P : MvPolynomial (Fin (2 * m + 1)) (ZMod (p ^ e)))
    (hrep : ∀ x : Fin (2 * m + 1) → Bool, evalOnBool P x = 0 ↔ boolCubeWeight x ≤ m) :
    2 * m + 1 ≤ (p ^ e - 1 + (p - 1) * p ^ (e - 1) * Nat.log p (2 * m)) * P.totalDegree := by
  have hthr := le_mul_totalDegree_of_threshold (p := p) (e := e) (n := 2 * m + 1) (k := m + 1)
    he (by omega) (by omega) P (fun x => by rw [hrep x]; omega)
  simp only [Nat.add_sub_cancel] at hthr
  have hval_le : padicValNat p ((2 * m).choose m) ≤ Nat.log p (2 * m) := by
    rw [Nat.padicValNat_def,
      multiplicity_choose (p := p) (b := Nat.log p (2 * m) + 1) (by omega) (Nat.lt_succ_self _)]
    calc #{i ∈ Ico 1 (Nat.log p (2 * m) + 1) | p ^ i ≤ m % p ^ i + (2 * m - m) % p ^ i}
        ≤ (Ico 1 (Nat.log p (2 * m) + 1)).card := card_filter_le _ _
      _ = Nat.log p (2 * m) := by rw [Nat.card_Ico, Nat.add_sub_cancel]
  exact hthr.trans (Nat.mul_le_mul_right _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hval_le) _))

/-- **Zero-log-loss linear majority bound at odd prime-power lengths `n = p ^ a`:** for every odd
prime `p` and `1 ≤ e`, every `P` weakly computing majority on `p ^ a` bits over `ZMod (p ^ e)`
satisfies `p ^ a ≤ (p ^ e - 1) * P.totalDegree`. -/
theorem prime_pow_le_mul_totalDegree_of_majority_odd_prime {p e a : ℕ} [hpP : Fact p.Prime]
    (hp : p ≠ 2) (he : 1 ≤ e) (P : MvPolynomial (Fin (p ^ a)) (ZMod (p ^ e)))
    (hrep : ∀ x : Fin (p ^ a) → Bool, evalOnBool P x = 0 ↔ 2 * boolCubeWeight x < p ^ a) :
    p ^ a ≤ (p ^ e - 1) * P.totalDegree := by
  have hpodd : p % 2 = 1 := by
    have := hpP.out.eq_two_or_odd
    rcases this with rfl | hodd
    · exact absurd rfl hp
    · exact hodd
  have hpa_odd : p ^ a % 2 = 1 := by
    clear P hrep
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ, Nat.mul_mod, ih, hpodd]
  have hpa_pos : 1 ≤ p ^ a := pow_pos hpP.out.pos a
  let m := (p ^ a - 1) / 2
  have hm2 : 2 * m = p ^ a - 1 := by omega
  have hthr := le_mul_totalDegree_of_threshold (p := p) (e := e) (n := p ^ a) (k := m + 1)
    he (by omega) (by omega) P (fun x => by rw [hrep x]; omega)
  simp only [Nat.add_sub_cancel] at hthr
  have hval0 : padicValNat p ((p ^ a - 1).choose m) = 0 := by
    rw [Nat.padicValNat_def]
    by_cases ha0 : a = 0
    · subst ha0
      simp [m]
    · have hlog' : Nat.log p (p ^ a - 1) < a + 1 := by
        have hne0 : p ^ a - 1 ≠ 0 := by
          have := one_lt_pow₀ hpP.out.one_lt ha0
          omega
        rw [Nat.log_lt_iff_lt_pow hpP.out.one_lt hne0]
        have h1 : p ^ a < p ^ (a + 1) := Nat.pow_lt_pow_right hpP.out.one_lt (Nat.lt_succ_self a)
        omega
      rw [multiplicity_choose (p := p) (b := a + 1) (by omega) hlog', card_eq_zero,
        filter_eq_empty_iff]
      intro i hi
      have hi1 : 1 ≤ i := (mem_Ico.mp hi).left
      have hia : i ≤ a := Nat.lt_succ_iff.mp (mem_Ico.mp hi).right
      have hpi_odd : p ^ i % 2 = 1 := by
        clear hi hi1 hia hlog'
        induction i with
        | zero => simp
        | succ i ih => rw [pow_succ, Nat.mul_mod, ih, hpodd]
      have hpai_odd : p ^ (a - i) % 2 = 1 := by
        clear hi hi1 hia hlog' hpi_odd
        induction (a - i) with
        | zero => simp
        | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hpodd]
      have hsplit : p ^ a - 1 = (p ^ (a - i) - 1) * p ^ i + (p ^ i - 1) := by
        have hmul : p ^ (a - i) * p ^ i = p ^ a := by rw [← pow_add, Nat.sub_add_cancel hia]
        have h1 : 1 ≤ p ^ (a - i) := pow_pos hpP.out.pos _
        have h2 : 1 ≤ p ^ i := pow_pos hpP.out.pos _
        have hsub : (p ^ (a - i) - 1) * p ^ i + p ^ i = p ^ (a - i) * p ^ i := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h1)]
        omega
      have hm_eq : m = ((p ^ (a - i) - 1) / 2) * p ^ i + (p ^ i - 1) / 2 := by
        have h2a : 2 * ((p ^ (a - i) - 1) / 2) = p ^ (a - i) - 1 := by omega
        have h2b : 2 * ((p ^ i - 1) / 2) = p ^ i - 1 := by omega
        have hmul2 : 2 * (((p ^ (a - i) - 1) / 2) * p ^ i + (p ^ i - 1) / 2) = p ^ a - 1 := by
          calc 2 * (((p ^ (a - i) - 1) / 2) * p ^ i + (p ^ i - 1) / 2)
              = (2 * ((p ^ (a - i) - 1) / 2)) * p ^ i + 2 * ((p ^ i - 1) / 2) := by ring
            _ = (p ^ (a - i) - 1) * p ^ i + (p ^ i - 1) := by rw [h2a, h2b]
            _ = p ^ a - 1 := hsplit.symm
        omega
      have hmod : m % p ^ i = (p ^ i - 1) / 2 := by
        rw [hm_eq, mul_comm _ (p ^ i), Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by have := pow_pos hpP.out.pos i; omega)]
      have hsub_m : p ^ a - 1 - m = m := by omega
      rw [hsub_m, hmod]
      have := pow_pos hpP.out.pos i
      omega
  simpa only [hval0, mul_zero, add_zero] using hthr

/-- **Zero-log-loss linear majority bound at `n = 2 ^ a + 1` over `ZMod (2 ^ e)`:** for every
`1 ≤ e` and `1 ≤ a`, every `P` weakly computing majority on `2 ^ a + 1` bits over `ZMod (2 ^ e)`
satisfies `2 ^ a + 1 ≤ (3 * 2 ^ (e - 1) - 1) * P.totalDegree`. -/
theorem two_pow_add_one_le_mul_totalDegree_of_majority {e a : ℕ} (he : 1 ≤ e) (ha : 1 ≤ a)
    (P : MvPolynomial (Fin (2 ^ a + 1)) (ZMod (2 ^ e)))
    (hrep : ∀ x : Fin (2 ^ a + 1) → Bool, evalOnBool P x = 0 ↔ boolCubeWeight x ≤ 2 ^ (a - 1)) :
    2 ^ a + 1 ≤ (3 * 2 ^ (e - 1) - 1) * P.totalDegree := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2a : 2 * 2 ^ (a - 1) = 2 ^ a := by rw [← pow_succ', Nat.sub_add_cancel ha]
  have hthr := le_mul_totalDegree_of_threshold (p := 2) (e := e) (n := 2 ^ a + 1)
    (k := 2 ^ (a - 1) + 1) he (by omega) (by omega) P (fun x => by rw [hrep x]; omega)
  simp only [Nat.add_sub_cancel] at hthr
  have hval1 : padicValNat 2 ((2 ^ a).choose (2 ^ (a - 1))) = 1 := by
    rw [Nat.padicValNat_def]
    have hlog : Nat.log 2 (2 ^ a) < a + 1 := by
      rw [Nat.log_pow (by norm_num)]; exact Nat.lt_succ_self a
    rw [multiplicity_choose (p := 2) (b := a + 1) (by omega) hlog]
    have hfilt : (Ico 1 (a + 1)).filter
        (fun i => 2 ^ i ≤ 2 ^ (a - 1) % 2 ^ i + (2 ^ a - 2 ^ (a - 1)) % 2 ^ i) = {a} := by
      ext i
      simp only [mem_filter, mem_Ico, mem_singleton]
      have hsub : 2 ^ a - 2 ^ (a - 1) = 2 ^ (a - 1) := by omega
      rw [hsub]
      constructor
      · rintro ⟨⟨hi1, hia⟩, hcarry⟩
        by_contra hne
        have hlt : i ≤ a - 1 := by omega
        have hdvd : 2 ^ i ∣ 2 ^ (a - 1) := pow_dvd_pow 2 hlt
        rw [Nat.mod_eq_zero_of_dvd hdvd, add_zero] at hcarry
        have := pow_pos (by norm_num : 0 < 2) i
        omega
      · intro hi
        rw [hi]
        refine ⟨⟨ha, Nat.lt_succ_self a⟩, ?_⟩
        have hlt : 2 ^ (a - 1) < 2 ^ a := Nat.pow_lt_pow_right (by norm_num) (by omega)
        rw [Nat.mod_eq_of_lt hlt]
        omega
    rw [hfilt, card_singleton]
  have hcoef : 2 ^ e - 1 + (2 - 1) * 2 ^ (e - 1) * 1 = 3 * 2 ^ (e - 1) - 1 := by
    have h2e : 2 * 2 ^ (e - 1) = 2 ^ e := by rw [← pow_succ', Nat.sub_add_cancel he]
    have := pow_pos (by norm_num : 0 < 2) (e - 1)
    omega
  simpa only [hval1, hcoef] using hthr

/-- **Parity weak degree bound over odd prime powers `ZMod (p ^ e)`** (`p ≠ 2`):
`n ≤ (p ^ e - 1) * P.totalDegree` for every `n : ℕ`. -/
theorem le_mul_totalDegree_of_parity_odd_prime {p e n : ℕ} [hpP : Fact p.Prime]
    (hp : p ≠ 2) (he : 1 ≤ e) (P : MvPolynomial (Fin n) (ZMod (p ^ e)))
    (hrep : ∀ x : Fin n → Bool, evalOnBool P x = 0 ↔ Even (boolCubeWeight x)) :
    n ≤ (p ^ e - 1) * P.totalDegree := by
  by_cases hn0 : n = 0
  · subst hn0; exact Nat.zero_le _
  · have hn1 : 1 ≤ n := by omega
    let f : (Fin n → Bool) → Bool := fun x => decide (boolCubeWeight x % 2 = 1)
    have hf_rep : ∀ x : Fin n → Bool, evalOnBool P x = 0 ↔ f x = false := by
      intro x
      rw [hrep x]
      simp only [f, decide_eq_false_iff_not, Nat.even_iff]
      omega
    have hcard_even : (univ.filter fun x : Fin n → Bool => boolCubeWeight x % 2 = 0).card =
        2 ^ (n - 1) := by
      let v₀ : Fin n := ⟨0, hn1⟩
      let flip : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x v₀ (!x v₀)
      have hflip_inv : ∀ x, flip (flip x) = x := fun x => by
        ext v; by_cases hv : v = v₀ <;> simp [flip, hv]
      have hflip_wt : ∀ x, (boolCubeWeight (flip x) % 2 = 0) ↔ ¬ (boolCubeWeight x % 2 = 0) := by
        intro x
        let rest := (univ.erase v₀).filter (fun v : Fin n => x v = true)
        have hnot : v₀ ∉ rest := by simp [rest]
        have h1 : boolCubeWeight x = rest.card + (if x v₀ = true then 1 else 0) := by
          dsimp only [boolCubeWeight]
          rw [← insert_erase (mem_univ v₀), filter_insert]
          cases hx : x v₀
          · simp [rest]
          · simp [rest, card_insert_of_notMem hnot]
        have h2 : boolCubeWeight (flip x) = rest.card + (if x v₀ = true then 0 else 1) := by
          dsimp only [boolCubeWeight]
          rw [← insert_erase (mem_univ v₀), filter_insert]
          have hfilt : (univ.erase v₀).filter (fun v : Fin n => flip x v = true) = rest := by
            refine filter_congr fun v hv => by simp [flip, ne_of_mem_erase hv]
          rw [hfilt]
          cases hx : x v₀
          · simp [flip, hx, card_insert_of_notMem hnot]
          · simp [flip, hx]
        cases hx : x v₀ <;> simp only [hx, reduceCtorEq, ↓reduceIte] at h1 h2 <;> omega
      have hbij : (univ.filter fun x : Fin n → Bool => boolCubeWeight x % 2 = 0).card =
          (univ.filter fun x : Fin n → Bool => ¬ boolCubeWeight x % 2 = 0).card := by
        refine card_nbij' flip flip ?_ ?_ (fun x _ => hflip_inv x) (fun x _ => hflip_inv x)
        · intro x hx
          rw [mem_coe, mem_filter] at hx ⊢
          exact ⟨mem_univ _, fun h => ((hflip_wt x).mp h) hx.right⟩
        · intro x hx
          rw [mem_coe, mem_filter] at hx ⊢
          exact ⟨mem_univ _, (hflip_wt x).mpr hx.right⟩
      have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Bool)))
        (p := fun x => boolCubeWeight x % 2 = 0)
      rw [← hbij, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum
      have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn1]
      omega
    have hΔ : (∑ x : Fin n → Bool,
        (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) *
          (if f x = false then 1 else 0)) = (2 ^ (n - 1) : ℤ) := by
      have h1 : ∀ x : Fin n → Bool,
          (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) * (if f x = false then 1 else 0) =
            if boolCubeWeight x % 2 = 0 then 1 else 0 := fun x => by
        have hiff : f x = false ↔ boolCubeWeight x % 2 = 0 := by
          simp only [f, decide_eq_false_iff_not]; omega
        rw [if_congr hiff rfl rfl]
        split_ifs <;> ring
      rw [sum_congr rfl fun x _ => h1 x, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
        hcard_even, Nat.cast_pow, Nat.cast_ofNat]
    have hΔ_ne : (∑ x : Fin n → Bool,
        (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) *
          (if f x = false then 1 else 0)) ≠ 0 := by
      rw [hΔ]; positivity
    have hlb := le_mul_totalDegree_of_bool_zero_iff he f P hf_rep hΔ_ne
    have hndvd : ¬ p ∣ 2 ^ (n - 1) := by
      intro hdvd
      have hd2 := hpP.out.dvd_of_dvd_pow hdvd
      exact hp ((Nat.prime_dvd_prime_iff_eq hpP.out Nat.prime_two).mp hd2)
    have hval0 : padicValNat p ((2 ^ (n - 1) : ℤ)).natAbs = 0 := by
      rw [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl, Nat.padicValNat_def,
        Nat.multiplicity_eq_zero_iff]
      exact Or.inr (Or.inr hndvd)
    simpa only [hΔ, hval0, mul_zero, add_zero] using hlb

private def mod3Choose (n r : ℕ) : ℕ :=
  ∑ w ∈ (range (n + 1)).filter (fun w => w % 3 = r), n.choose w

private theorem mod3Choose_succ (n : ℕ) :
    mod3Choose (n + 1) 0 = mod3Choose n 0 + mod3Choose n 2 ∧
    mod3Choose (n + 1) 1 = mod3Choose n 1 + mod3Choose n 0 ∧
    mod3Choose (n + 1) 2 = mod3Choose n 2 + mod3Choose n 1 := by
  have hstep : ∀ r < 3, mod3Choose (n + 1) r = mod3Choose n r + mod3Choose n ((r + 2) % 3) := by
    intro r hr
    have hsum : mod3Choose (n + 1) r =
        ∑ w ∈ range (n + 2), if w % 3 = r then (n + 1).choose w else 0 := by
      simp [mod3Choose, sum_filter]
    rw [hsum, sum_range_succ']
    have h0 : (if 0 % 3 = r then (n + 1).choose 0 else 0) = if 0 = r then 1 else 0 := by simp
    have hrest : ∑ k ∈ range (n + 1), (if (k + 1) % 3 = r then (n + 1).choose (k + 1) else 0) =
        (∑ k ∈ range (n + 1), if (k + 1) % 3 = r then n.choose k else 0) +
        ∑ k ∈ range (n + 1), if (k + 1) % 3 = r then n.choose (k + 1) else 0 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ]
      split_ifs <;> ring
    rw [h0, hrest]
    have hprev : ∑ k ∈ range (n + 1), (if (k + 1) % 3 = r then n.choose k else 0) =
        mod3Choose n ((r + 2) % 3) := by
      simp only [mod3Choose, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      have hiff : (k + 1) % 3 = r ↔ k % 3 = (r + 2) % 3 := by omega
      exact if_congr hiff rfl rfl
    have hsame : (if 0 = r then 1 else 0) +
        ∑ k ∈ range (n + 1), (if (k + 1) % 3 = r then n.choose (k + 1) else 0) =
        mod3Choose n r := by
      have h1 : mod3Choose n r = ∑ w ∈ range (n + 1), if w % 3 = r then n.choose w else 0 := by
        simp [mod3Choose, sum_filter]
      have hlast : ∑ k ∈ range (n + 1), (if (k + 1) % 3 = r then n.choose (k + 1) else 0) =
          ∑ k ∈ range n, if (k + 1) % 3 = r then n.choose (k + 1) else 0 := by
        rw [sum_range_succ, Nat.choose_succ_self, ite_self, add_zero]
      rw [h1, hlast, sum_range_succ']
      simp [add_comm]
    omega
  exact ⟨hstep 0 (by omega), hstep 1 (by omega), hstep 2 (by omega)⟩

private theorem mod3Choose_mod_four (n : ℕ) (hn : 2 ≤ n) :
    (n % 6 = 0 → mod3Choose n 0 % 4 = 2 ∧ mod3Choose n 1 % 4 = 1 ∧ mod3Choose n 2 % 4 = 1) ∧
    (n % 6 = 1 → mod3Choose n 0 % 4 = 3 ∧ mod3Choose n 1 % 4 = 3 ∧ mod3Choose n 2 % 4 = 2) ∧
    (n % 6 = 2 → mod3Choose n 0 % 4 = 1 ∧ mod3Choose n 1 % 4 = 2 ∧ mod3Choose n 2 % 4 = 1) ∧
    (n % 6 = 3 → mod3Choose n 0 % 4 = 2 ∧ mod3Choose n 1 % 4 = 3 ∧ mod3Choose n 2 % 4 = 3) ∧
    (n % 6 = 4 → mod3Choose n 0 % 4 = 1 ∧ mod3Choose n 1 % 4 = 1 ∧ mod3Choose n 2 % 4 = 2) ∧
    (n % 6 = 5 → mod3Choose n 0 % 4 = 3 ∧ mod3Choose n 1 % 4 = 2 ∧ mod3Choose n 2 % 4 = 3) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨by omega, by omega, fun _ => ?_, by omega, by omega, by omega⟩
    decide
  | succ k hk ih =>
    obtain ⟨h0, h1, h2⟩ := mod3Choose_succ k
    obtain ⟨ih0, ih1, ih2, ih3, ih4, ih5⟩ := ih
    refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
    · have ⟨a, b, c⟩ := ih5 (by omega); omega
    · have ⟨a, b, c⟩ := ih0 (by omega); omega
    · have ⟨a, b, c⟩ := ih1 (by omega); omega
    · have ⟨a, b, c⟩ := ih2 (by omega); omega
    · have ⟨a, b, c⟩ := ih3 (by omega); omega
    · have ⟨a, b, c⟩ := ih4 (by omega); omega

/-- **`MOD_3` weak degree bound over `ZMod (2 ^ e)`:** `n ≤ (2 ^ e - 1) * P.totalDegree` when
`¬ 3 ∣ n` and `n ≤ (3 * 2 ^ (e - 1) - 1) * P.totalDegree` when `3 ∣ n`. -/
theorem le_mul_totalDegree_of_mod_three_two_pow {e n : ℕ} (he : 1 ≤ e)
    (P : MvPolynomial (Fin n) (ZMod (2 ^ e)))
    (hrep : ∀ x : Fin n → Bool, evalOnBool P x = 0 ↔ 3 ∣ boolCubeWeight x) :
    n ≤ (if 3 ∣ n then 3 * 2 ^ (e - 1) - 1 else 2 ^ e - 1) * P.totalDegree := by
  by_cases hn0 : n = 0
  · subst hn0; exact Nat.zero_le _
  · have hn1 : 1 ≤ n := by omega
    let f : (Fin n → Bool) → Bool := fun x => decide (¬ 3 ∣ boolCubeWeight x)
    have hf_rep : ∀ x : Fin n → Bool, evalOnBool P x = 0 ↔ f x = false := by
      intro x; rw [hrep x]; simp [f]
    have hfalse : ∃ x : Fin n → Bool, f x = false :=
      ⟨fun _ => false, by simp [f, boolCubeWeight]⟩
    have htrue : ∃ x : Fin n → Bool, f x = true := by
      refine ⟨fun v => decide (v = ⟨0, hn1⟩), ?_⟩
      have hw : boolCubeWeight (fun v : Fin n => decide (v = ⟨0, hn1⟩)) = 1 := by
        simp only [boolCubeWeight, decide_eq_true_eq, filter_eq', mem_univ, ↓reduceIte,
          card_singleton]
      simp [f, hw]
    have hlb := le_mul_totalDegree_of_bool_zero_iff_two_pow he f P hf_rep hfalse htrue
    have hcard : (univ.filter fun x : Fin n → Bool => f x = false).card = mod3Choose n 0 := by
      have hfib := sum_fiberwise_of_maps_to
        (s := univ) (t := range (n + 1)) (g := fun x : Fin n → Bool => boolCubeWeight x)
        (fun x _ => mem_range.mpr (Nat.lt_succ_of_le (by
          simpa [boolCubeWeight] using
            card_filter_le (univ : Finset (Fin n)) (fun v => x v = true))))
        (fun x => if f x = false then 1 else 0)
      rw [card_filter, ← hfib]
      have hbyw : ∀ w ∈ range (n + 1),
          ∑ x ∈ univ.filter (fun x : Fin n → Bool => boolCubeWeight x = w),
            (if f x = false then 1 else 0) =
          if w % 3 = 0 then n.choose w else 0 := by
        intro w _
        by_cases hw3 : w % 3 = 0
        · rw [ite_eq_left hw3]
          have h1 : ∀ x ∈ univ.filter (fun x : Fin n → Bool => boolCubeWeight x = w),
              (if f x = false then 1 else 0) = 1 := by
            intro x hx
            have hwx := (mem_filter.mp hx).right
            rw [ite_eq_left (by simp [f, hwx, Nat.dvd_iff_mod_eq_zero, hw3])]
          rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one, card_filter_boolCubeWeight_eq]
        · rw [ite_eq_right hw3]
          refine sum_eq_zero fun x hx => ?_
          have hwx := (mem_filter.mp hx).right
          rw [ite_eq_right (by simp [f, hwx, Nat.dvd_iff_mod_eq_zero, hw3])]
      rw [sum_congr rfl hbyw, ← sum_filter]
      rfl
    rw [hcard] at hlb
    by_cases h3n : 3 ∣ n
    · rw [ite_eq_left h3n]
      have hn2 : 2 ≤ n := by
        rcases h3n with ⟨k, rfl⟩
        have : 1 ≤ k := by omega
        omega
      have hmod4 : mod3Choose n 0 % 4 = 2 := by
        have hinv := mod3Choose_mod_four n hn2
        have hrem : n % 6 = 0 ∨ n % 6 = 3 := by omega
        rcases hrem with h0 | h3
        · exact (hinv.left h0).left
        · exact (hinv.right.right.right.left h3).left
      have hval1 : padicValNat 2 (mod3Choose n 0) = 1 := by
        rw [Nat.padicValNat_def]
        exact multiplicity_eq_of_dvd_of_not_dvd (Nat.dvd_of_mod_eq_zero (by omega))
          (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
      have hcoef : 2 ^ e - 1 + 2 ^ (e - 1) * 1 = 3 * 2 ^ (e - 1) - 1 := by
        have h2e : 2 * 2 ^ (e - 1) = 2 ^ e := by rw [← pow_succ', Nat.sub_add_cancel he]
        have := pow_pos (by norm_num : 0 < 2) (e - 1)
        omega
      simpa only [hval1, hcoef] using hlb
    · rw [ite_eq_right h3n]
      have hmod2 : mod3Choose n 0 % 2 = 1 := by
        by_cases hn1' : n = 1
        · subst hn1'; decide
        · have hn2 : 2 ≤ n := by omega
          have hinv := mod3Choose_mod_four n hn2
          have hrem : n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
          rcases hrem with h1 | h2 | h4 | h5
          · have := (hinv.right.left h1).left; omega
          · have := (hinv.right.right.left h2).left; omega
          · have := (hinv.right.right.right.right.left h4).left; omega
          · have := (hinv.right.right.right.right.right h5).left; omega
      have hval0 : padicValNat 2 (mod3Choose n 0) = 0 := by
        rw [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
        exact Or.inr (Or.inr (by rw [Nat.dvd_iff_mod_eq_zero]; omega))
      simpa only [hval0, mul_zero, add_zero] using hlb

end Cslib.NumberTheory.BooleanAxKatz
