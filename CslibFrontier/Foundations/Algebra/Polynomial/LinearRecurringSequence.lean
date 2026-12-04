/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, next to `Mathlib/Algebra/LinearRecurrence.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Periodic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Minimal polynomials and linear complexity of sequences

A polynomial `p = ∑ cᵢ X ^ i` over a field `K` *annihilates* a sequence `u : ℕ → K` when
`∑ cᵢ u (n + i) = 0` for every `n`, that is, when `aeval shift p u = 0` for the shift operator
`Cslib.LinearRecurringSeq.shift`. For a monic `p` of degree `d` this is the linear recurrence
`u (n + d) = -∑_{i < d} cᵢ u (n + i)` of Mathlib's `LinearRecurrence` with characteristic
polynomial `p` (`LinearRecurrence.isSolution_iff_aeval_shift`); a polynomial `X ^ k * q`
annihilates the sequences that satisfy the recurrence of `q` from index `k` on. The annihilating
polynomials of `u` form an ideal of `K[X]` (the torsion ideal of `u` in the `K[X]`-module
`Module.AEval' shift`),
and its monic generator is the *minimal polynomial* `Cslib.LinearRecurringSeq.minpoly u`. Its
degree is the *linear complexity* `Cslib.LinearRecurringSeq.linearComplexity u`. A sequence with
no nonzero annihilating polynomial has minimal polynomial `0` and linear complexity `0`, a junk
value; over a finite field these are exactly the sequences that are not eventually periodic.

Lidl and Niederreiter [Lidl and Niederreiter, Ch. 8][LidlNiederreiter1997] define the minimal
polynomial of a linear recurring sequence as the monic characteristic polynomial of least degree
and show that it divides every characteristic polynomial (Theorem 8.42, p. 418); the divisibility
`Cslib.LinearRecurringSeq.minpoly_dvd_iff` is stated after that theorem, for every sequence and
every polynomial. They speak of the degree of the minimal
polynomial; the name *linear complexity* is the usual one for it in the theory of shift-register
sequences.

The linear complexity `L` measures how much of a sequence determines the rest: the sequence is
the output of a linear feedback shift register of length `L` started from its first `L` terms, so
the first `L` terms and the minimal polynomial determine every later term. If the minimal
polynomial is nonzero and of degree at most `k`, then the first `2k` terms determine the minimal
polynomial itself, which the Berlekamp–Massey algorithm computes from them [Lidl and
Niederreiter, Ch. 8, §6, pp. 439–444][LidlNiederreiter1997]. Both statements are about the
first terms of the sequence, not any window of consecutive terms: the sequence `(1, 0, 0, ...)`
over `𝔽₂` has minimal polynomial `X` and the zero sequence has minimal polynomial `1`, both of
degree at most `1`, yet their terms at indices `1` and `2` agree. This file does not formalize
that algorithm; `Cslib.LinearRecurringSeq.minpoly_eq_of_hankel` checks a
claimed minimal polynomial against the Hankel matrix of the sequence instead.

## Main definitions

* `Cslib.LinearRecurringSeq.shift`: the shift operator `u ↦ (n ↦ u (n + 1))`.
* `Cslib.LinearRecurringSeq.annIdeal`: the ideal of polynomials that annihilate a sequence.
* `Cslib.LinearRecurringSeq.minpoly`: its monic generator, the minimal polynomial.
* `Cslib.LinearRecurringSeq.linearComplexity`: the degree of the minimal polynomial.
* `Cslib.LinearRecurringSeq.hankel`: the `d × d` Hankel matrix `(u (j + k))` of a sequence.

## Main results

* `Cslib.LinearRecurringSeq.minpoly_dvd_iff`: the minimal polynomial divides exactly the
  annihilating polynomials, after [Lidl and Niederreiter, Theorem 8.42][LidlNiederreiter1997].
* `Cslib.LinearRecurringSeq.minpoly_eq_of_irreducible`,
  `Cslib.LinearRecurringSeq.linearComplexity_mkSol_of_irreducible`: a nonzero sequence with an
  irreducible monic characteristic polynomial `p` has minimal polynomial `p`; a shift register
  with an irreducible characteristic polynomial of degree `n`, started from a nonzero state, has
  linear complexity `n`.
* `Cslib.LinearRecurringSeq.minpoly_add_dvd`, `Cslib.LinearRecurringSeq.linearComplexity_add_le`:
  the minimal polynomial of `u + v` divides every common multiple of those of `u` and `v`, so the
  linear complexity is subadditive, a consequence of
  [Lidl and Niederreiter, Theorem 8.55][LidlNiederreiter1997].
* `Cslib.LinearRecurringSeq.minpoly_add_of_isCoprime`,
  `Cslib.LinearRecurringSeq.minpoly_sum_of_pairwise_isCoprime`: for pairwise coprime minimal
  polynomials the minimal polynomial of the sum is their product, after
  [Lidl and Niederreiter, Theorem 8.57][LidlNiederreiter1997].
* `Cslib.LinearRecurringSeq.minpoly_sum_of_irreducible`: a sum of nonzero sequences with
  pairwise distinct irreducible monic characteristic polynomials has their product as minimal
  polynomial, and its linear complexity is the sum of their degrees.
* `Cslib.LinearRecurringSeq.minpoly_eq_of_hankel`: a monic annihilating polynomial `m` of degree
  `d` is the minimal polynomial when the `d × d` Hankel matrix has a left inverse.
* `Cslib.LinearRecurringSeq.aeval_shift_eq_zero_of_periodic`: on an `N`-periodic sequence, a
  polynomial that annihilates the first `N` windows annihilates the sequence.

## References

* [R. Lidl, H. Niederreiter, *Finite Fields*][LidlNiederreiter1997], 2nd ed., Ch. 8.
-/

@[expose] public section

namespace Cslib.LinearRecurringSeq

open Polynomial

variable {K : Type*} [Field K]

/-! ### The shift operator -/

/-- The shift operator `u ↦ (n ↦ u (n + 1))` on sequences. -/
noncomputable def shift : Module.End K (ℕ → K) := LinearMap.funLeft K K Nat.succ

/-- The `i`-th power of the shift drops the first `i` terms. -/
theorem shift_pow_apply (i : ℕ) (u : ℕ → K) (n : ℕ) : (shift ^ i) u n = u (n + i) := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih => rw [pow_succ, mul_apply_eq_comp, ih]; rfl

/-- **A polynomial in the shift**: term `n` of `aeval shift p u` is `∑ cᵢ u (n + i)`. -/
theorem aeval_shift_apply (p : K[X]) (u : ℕ → K) (n : ℕ) :
    aeval shift p u n = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * u (n + i) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, shift_pow_apply]

/-- **Mathlib's linear recurrences are annihilation by the characteristic polynomial**: `u`
solves the recurrence `E` exactly when `E.charPoly` annihilates it. -/
theorem _root_.LinearRecurrence.isSolution_iff_aeval_shift (E : LinearRecurrence K)
    (u : ℕ → K) : E.IsSolution u ↔ aeval shift E.charPoly u = 0 := by
  rw [funext_iff, LinearRecurrence.IsSolution]
  refine forall_congr' fun n => ?_
  simp only [LinearRecurrence.charPoly, map_sub, map_sum, aeval_monomial, LinearMap.sub_apply,
    LinearMap.sum_apply, Finset.sum_apply, mul_apply_eq_comp, Module.algebraMap_end_apply, map_one,
    one_apply_eq_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, shift_pow_apply, Pi.zero_apply,
    sub_eq_zero]

/-! ### Annihilating ideal and minimal polynomial -/

/-- The ideal of polynomials that annihilate `u`: the torsion ideal of `u` in the
`K[X]`-module `Module.AEval' shift`, where `X` acts as the shift. -/
noncomputable def annIdeal (u : ℕ → K) : Ideal K[X] :=
  Ideal.torsionOf K[X] (Module.AEval' (shift (K := K))) (Module.AEval'.of shift u)

theorem mem_annIdeal {u : ℕ → K} {p : K[X]} : p ∈ annIdeal u ↔ aeval shift p u = 0 := by
  rw [annIdeal, Ideal.mem_torsionOf_iff, ← Module.AEval.of_aeval_smul,
    LinearEquiv.map_eq_zero_iff]
  rfl

/-- **The minimal polynomial** of a sequence: the monic generator of its annihilating ideal, or
`0` when only `0` annihilates it. -/
noncomputable def minpoly (u : ℕ → K) : K[X] :=
  let g := Submodule.IsPrincipal.generator (annIdeal u)
  g * C g.leadingCoeff⁻¹

theorem span_minpoly (u : ℕ → K) : Ideal.span {minpoly u} = annIdeal u := by
  rw [minpoly]
  by_cases h : Submodule.IsPrincipal.generator (annIdeal u) = 0
  · rw [h, zero_mul, Set.singleton_zero, Ideal.span_zero, eq_comm]
    exact (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _).2 h
  · rw [Ideal.span_singleton_mul_right_unit
      (isUnit_C.2 (IsUnit.mk0 _ (inv_ne_zero (leadingCoeff_ne_zero.2 h)))),
      Ideal.span_singleton_generator]

/-- **The minimal polynomial divides exactly the annihilating polynomials**, after
[Lidl and Niederreiter, Theorem 8.42, p. 418][LidlNiederreiter1997]. The source states this for a
homogeneous linear recurring sequence and its monic characteristic polynomials of positive
degree. Here it holds for every sequence and every polynomial: when no nonzero polynomial
annihilates `u`, `minpoly u = 0`, which divides only `0`. -/
theorem minpoly_dvd_iff {u : ℕ → K} {p : K[X]} : minpoly u ∣ p ↔ aeval shift p u = 0 := by
  rw [← Ideal.mem_span_singleton, span_minpoly, mem_annIdeal]

/-- The minimal polynomial annihilates the sequence. -/
theorem aeval_minpoly (u : ℕ → K) : aeval shift (minpoly u) u = 0 :=
  minpoly_dvd_iff.1 dvd_rfl

/-- A nonzero minimal polynomial is monic. -/
theorem monic_minpoly {u : ℕ → K} (h : minpoly u ≠ 0) : (minpoly u).Monic :=
  monic_mul_leadingCoeff_inv (mul_ne_zero_iff.1 h).1

/-- A sequence with a nonzero annihilating polynomial has a nonzero minimal polynomial. -/
theorem minpoly_ne_zero {u : ℕ → K} {p : K[X]} (hp : p ≠ 0) (h : aeval shift p u = 0) :
    minpoly u ≠ 0 := fun h0 => hp (zero_dvd_iff.1 (h0 ▸ minpoly_dvd_iff.2 h))

/-- The minimal polynomial is `1` exactly for the zero sequence. -/
theorem minpoly_eq_one_iff {u : ℕ → K} : minpoly u = 1 ↔ u = 0 := by
  constructor
  · intro h
    simpa [h] using aeval_minpoly u
  · rintro rfl
    exact eq_one_of_monic_natDegree_zero (monic_minpoly (minpoly_ne_zero one_ne_zero
      (map_zero _))) (natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one (minpoly_dvd_iff.2
        (map_zero _))))

/-- A monic annihilating polynomial that divides the minimal polynomial is the minimal
polynomial. -/
theorem minpoly_eq_of_dvd {u : ℕ → K} {m : K[X]} (hm : m.Monic) (hmu : aeval shift m u = 0)
    (hdvd : m ∣ minpoly u) : minpoly u = m :=
  eq_of_monic_of_associated (monic_minpoly (minpoly_ne_zero hm.ne_zero hmu)) hm
    (associated_of_dvd_dvd (minpoly_dvd_iff.2 hmu) hdvd)

/-- **The linear complexity** of a sequence: the degree of its minimal polynomial. It is `0`
for a sequence with no nonzero annihilating polynomial. -/
noncomputable def linearComplexity (u : ℕ → K) : ℕ := (minpoly u).natDegree

/-! ### Irreducible characteristic polynomials -/

/-- **A nonzero sequence annihilated by an irreducible monic `p` has minimal polynomial `p`**,
since the minimal polynomial divides `p` (`Cslib.LinearRecurringSeq.minpoly_dvd_iff`) and is
not `1`. -/
theorem minpoly_eq_of_irreducible {u : ℕ → K} {p : K[X]} (hp : Irreducible p) (hpm : p.Monic)
    (hpu : aeval shift p u = 0) (hu : u ≠ 0) : minpoly u = p := by
  obtain ⟨r, hr⟩ := minpoly_dvd_iff.2 hpu
  have hm := monic_minpoly (minpoly_ne_zero hpm.ne_zero hpu)
  rcases hp.isUnit_or_isUnit hr with h | h
  · exact absurd (minpoly_eq_one_iff.1 ((hm.isUnit_iff).1 h)) hu
  · exact eq_of_monic_of_associated hm hpm ⟨h.unit, hr.symm⟩

/-- The shift register `E` started from the state `init` has minimal polynomial
`E.charPoly` when that polynomial is irreducible and the state is nonzero. -/
theorem minpoly_mkSol_of_irreducible (E : LinearRecurrence K) (hE : Irreducible E.charPoly)
    {init : Fin E.order → K} (hinit : init ≠ 0) : minpoly (E.mkSol init) = E.charPoly :=
  minpoly_eq_of_irreducible hE E.charPoly_monic
    ((E.isSolution_iff_aeval_shift _).1 (E.is_sol_mkSol init))
    fun h => hinit (funext fun i => by
      rw [← E.mkSol_eq_init init i, h, Pi.zero_apply, Pi.zero_apply])

/-- **A shift register with an irreducible characteristic polynomial, started from a nonzero
state, has linear complexity equal to its length** (the degree of the polynomial). -/
theorem linearComplexity_mkSol_of_irreducible (E : LinearRecurrence K)
    (hE : Irreducible E.charPoly) {init : Fin E.order → K} (hinit : init ≠ 0) :
    linearComplexity (E.mkSol init) = E.order := by
  rw [linearComplexity, minpoly_mkSol_of_irreducible E hE hinit,
    natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order]

/-! ### Sums of sequences -/

/-- **The minimal polynomial of a sum divides every common multiple** of the minimal polynomials
of the summands, in particular their least common multiple; a consequence of
[Lidl and Niederreiter, Theorem 8.55, p. 425][LidlNiederreiter1997]. -/
theorem minpoly_add_dvd {u v : ℕ → K} {p : K[X]} (hu : minpoly u ∣ p) (hv : minpoly v ∣ p) :
    minpoly (u + v) ∣ p := by
  rw [minpoly_dvd_iff] at hu hv ⊢
  rw [map_add, hu, hv, add_zero]

/-- `minpoly (u + v) * minpoly v` annihilates `u = (u + v) - v`. -/
private theorem aeval_minpoly_add_mul_minpoly (u v : ℕ → K) :
    aeval shift (minpoly (u + v) * minpoly v) u = 0 := by
  have key (p q : K[X]) (w : ℕ → K) :
      aeval shift (p * q) w = aeval shift p (aeval shift q w) := by
    rw [map_mul, mul_apply_eq_comp]
  have e : aeval shift (minpoly (u + v) * minpoly v) u =
      aeval shift (minpoly v) (aeval shift (minpoly (u + v)) (u + v)) -
        aeval shift (minpoly (u + v)) (aeval shift (minpoly v) v) := by
    rw [← key, ← key, mul_comm (minpoly v), ← map_sub, add_sub_cancel_right]
  rw [e, aeval_minpoly, aeval_minpoly, map_zero, map_zero, sub_zero]

/-- **Linear complexity is subadditive** when one of the two minimal polynomials is nonzero. If
only `minpoly u` is nonzero, then `u + v` has no nonzero annihilating polynomial either and its
linear complexity is `0`. Without any hypothesis it fails: the junk value `0` of a sequence with
no annihilating polynomial bounds nothing, and `u` and `-u + w` can both have no annihilating
polynomial while `w` has one. -/
theorem linearComplexity_add_le {u v : ℕ → K} (h : minpoly u ≠ 0 ∨ minpoly v ≠ 0) :
    linearComplexity (u + v) ≤ linearComplexity u + linearComplexity v := by
  by_cases hu : minpoly u = 0
  · have hv := h.resolve_left (not_not.2 hu)
    have h0 := minpoly_dvd_iff.2 (aeval_minpoly_add_mul_minpoly u v)
    rw [hu, zero_dvd_iff] at h0
    rw [linearComplexity, (mul_eq_zero.1 h0).resolve_right hv, natDegree_zero]
    exact Nat.zero_le _
  by_cases hv : minpoly v = 0
  · have h0 := minpoly_dvd_iff.2 (aeval_minpoly_add_mul_minpoly v u)
    rw [hv, zero_dvd_iff, add_comm] at h0
    rw [linearComplexity, (mul_eq_zero.1 h0).resolve_right hu, natDegree_zero]
    exact Nat.zero_le _
  rw [linearComplexity, linearComplexity, linearComplexity, ← natDegree_mul hu hv]
  exact natDegree_le_of_dvd (minpoly_add_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    (mul_ne_zero hu hv)

/-- **For coprime minimal polynomials, the minimal polynomial of the sum is their product**,
after [Lidl and Niederreiter, Theorem 8.57, p. 426][LidlNiederreiter1997]. -/
theorem minpoly_add_of_isCoprime {u v : ℕ → K} (h : IsCoprime (minpoly u) (minpoly v)) :
    minpoly (u + v) = minpoly u * minpoly v := by
  have hu : minpoly u ∣ minpoly (u + v) :=
    h.dvd_of_dvd_mul_right (minpoly_dvd_iff.2 (aeval_minpoly_add_mul_minpoly u v))
  have hv : minpoly v ∣ minpoly (u + v) :=
    h.symm.dvd_of_dvd_mul_right
      (minpoly_dvd_iff.2 (add_comm v u ▸ aeval_minpoly_add_mul_minpoly v u))
  set m := minpoly (u + v)
  have hm : m ∣ minpoly u * minpoly v :=
    minpoly_add_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hab : minpoly u * minpoly v ∣ m := h.mul_dvd hu hv
  by_cases h0 : minpoly u * minpoly v = 0
  · rw [h0, zero_dvd_iff] at hab
    rw [hab, h0]
  · obtain ⟨hu0, hv0⟩ := mul_ne_zero_iff.1 h0
    exact minpoly_eq_of_dvd ((monic_minpoly hu0).mul (monic_minpoly hv0))
      (minpoly_dvd_iff.1 hm) hab

/-- **For coprime minimal polynomials, linear complexity is additive.** -/
theorem linearComplexity_add_of_isCoprime {u v : ℕ → K} (h : IsCoprime (minpoly u) (minpoly v)) :
    linearComplexity (u + v) = linearComplexity u + linearComplexity v := by
  rw [linearComplexity, minpoly_add_of_isCoprime h, linearComplexity, linearComplexity]
  by_cases hu : minpoly u = 0
  · rw [hu, isCoprime_zero_left] at h
    rw [hu, zero_mul, natDegree_zero, natDegree_eq_zero_of_isUnit h]
  by_cases hv : minpoly v = 0
  · rw [hv, isCoprime_zero_right] at h
    rw [hv, mul_zero, natDegree_zero, natDegree_eq_zero_of_isUnit h]
  exact natDegree_mul hu hv

/-- **The minimal polynomial of a finite sum** of sequences with pairwise coprime minimal
polynomials is their product, after [Lidl and Niederreiter, Theorem 8.57][LidlNiederreiter1997],
and its linear complexity is the sum of theirs. -/
theorem minpoly_sum_of_pairwise_isCoprime {ι : Type*} (s : Finset ι)
    (u : ι → ℕ → K)
    (h : (s : Set ι).Pairwise fun i j => IsCoprime (minpoly (u i)) (minpoly (u j))) :
    minpoly (∑ i ∈ s, u i) = ∏ i ∈ s, minpoly (u i) ∧
      linearComplexity (∑ i ∈ s, u i) = ∑ i ∈ s, linearComplexity (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, Finset.sum_empty, linearComplexity,
      minpoly_eq_one_iff.2 rfl, natDegree_one]
    exact ⟨rfl, rfl⟩
  | insert i s hi ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (h.mono (by simp))
    have hc : IsCoprime (minpoly (u i)) (minpoly (∑ j ∈ s, u j)) := by
      rw [ih₁]
      exact IsCoprime.prod_right fun j hj =>
        h (by simp) (by simp [hj]) fun hij => hi (hij ▸ hj)
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
      minpoly_add_of_isCoprime hc, ih₁, linearComplexity_add_of_isCoprime hc, ih₂]
    exact ⟨rfl, rfl⟩

/-- **A sum of shift-register sequences with pairwise distinct irreducible characteristic
polynomials and nonzero states has their product as minimal polynomial.** Both hypotheses
matter: two summands with the same polynomial merge into one sequence with that polynomial, and a
zero summand contributes nothing. -/
theorem minpoly_sum_of_irreducible {ι : Type*} (s : Finset ι) (p : ι → K[X])
    (u : ι → ℕ → K) (hirr : ∀ i ∈ s, Irreducible (p i)) (hmonic : ∀ i ∈ s, (p i).Monic)
    (hinj : Set.InjOn p s) (hpu : ∀ i ∈ s, aeval shift (p i) (u i) = 0)
    (hu : ∀ i ∈ s, u i ≠ 0) :
    minpoly (∑ i ∈ s, u i) = ∏ i ∈ s, p i ∧
      linearComplexity (∑ i ∈ s, u i) = ∑ i ∈ s, (p i).natDegree := by
  have hmin : ∀ i ∈ s, minpoly (u i) = p i := fun i hi =>
    minpoly_eq_of_irreducible (hirr i hi) (hmonic i hi) (hpu i hi) (hu i hi)
  obtain ⟨h₁, h₂⟩ := minpoly_sum_of_pairwise_isCoprime s u fun i hi j hj hij => by
    change IsCoprime (minpoly (u i)) (minpoly (u j))
    rw [hmin i hi, hmin j hj, (hirr i hi).coprime_iff_not_dvd,
      (hirr i hi).dvd_irreducible_iff_associated (hirr j hj)]
    exact fun hass => hij (hinj hi hj (eq_of_monic_of_associated (hmonic i hi) (hmonic j hj) hass))
  refine ⟨h₁.trans (Finset.prod_congr rfl hmin), h₂.trans (Finset.sum_congr rfl fun i hi => ?_)⟩
  rw [linearComplexity, hmin i hi]

/-! ### Certificates -/

/-- The `d × d` Hankel matrix `(u (j + k))_{j, k < d}` of a sequence. -/
def hankel (u : ℕ → K) (d : ℕ) : Matrix (Fin d) (Fin d) K := Matrix.of fun j k => u (j + k)

/-- **A Hankel certificate for the minimal polynomial**: a monic annihilating polynomial `m` of
degree `d` is the minimal polynomial when the `d × d` Hankel matrix of the sequence has a left
inverse `G`. A polynomial of lower degree that annihilated the sequence would give a nonzero
vector in the kernel of the Hankel matrix. The converse, that the Hankel matrix of the degree of
the minimal polynomial is invertible, holds as well
[Lidl and Niederreiter, Theorems 8.74–8.75, pp. 438–439][LidlNiederreiter1997], so a certificate
exists for every sequence with a nonzero minimal polynomial; it is not proved here. -/
theorem minpoly_eq_of_hankel {u : ℕ → K} {m : K[X]} (hm : m.Monic) (hmu : aeval shift m u = 0)
    {G : Matrix (Fin m.natDegree) (Fin m.natDegree) K} (hG : G * hankel u m.natDegree = 1) :
    minpoly u = m := by
  have hdvd : minpoly u ∣ m := minpoly_dvd_iff.2 hmu
  have hq := monic_minpoly (minpoly_ne_zero hm.ne_zero hmu)
  refine (eq_of_monic_of_dvd_of_natDegree_le hq hm hdvd ?_).symm
  by_contra hlt
  rw [not_le] at hlt
  set d := m.natDegree
  set c : Fin d → K := fun j => (minpoly u).coeff j
  have hc : (hankel u d).mulVec c = 0 := by
    funext j
    have h := congrFun (aeval_minpoly u) j
    rw [aeval_shift_apply, Pi.zero_apply] at h
    rw [Pi.zero_apply, ← h, Matrix.mulVec, dotProduct]
    simp only [hankel, Matrix.of_apply, c]
    rw [Fin.sum_univ_eq_sum_range (fun k => u (j + k) * (minpoly u).coeff k) d]
    refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi => ?_).symm.trans
      (Finset.sum_congr rfl fun i _ => mul_comm _ _)
    rw [Finset.mem_range, not_lt] at hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  have h0 : c = 0 := by
    rw [← Matrix.one_mulVec c, ← hG, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_zero]
  have := congrFun h0 ⟨(minpoly u).natDegree, hlt⟩
  simp only [c, Pi.zero_apply] at this
  rw [← leadingCoeff, hq.leadingCoeff] at this
  exact one_ne_zero this

/-- **Periodic sequences**: on an `N`-periodic sequence, `aeval shift p u` is `N`-periodic, so it
vanishes once its first `N` terms do. -/
theorem aeval_shift_eq_zero_of_periodic {u : ℕ → K} {N : ℕ} (hN : 0 < N)
    (hu : Function.Periodic u N) {p : K[X]} (h : ∀ n < N, aeval shift p u n = 0) :
    aeval shift p u = 0 := by
  have hper : Function.Periodic (aeval shift p u) N := fun n => by
    simp only [aeval_shift_apply, Nat.add_right_comm n N, hu _]
  funext n
  rw [← hper.map_mod_nat n]
  exact h _ (Nat.mod_lt _ hN)

end Cslib.LinearRecurringSeq
