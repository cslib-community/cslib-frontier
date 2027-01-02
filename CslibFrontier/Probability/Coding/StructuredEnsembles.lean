/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicCodes
public import CslibFrontier.Foundations.Data.Code.GoppaEnsemble
public import CslibFrontier.Foundations.Data.Code.Wozencraft
public import CslibFrontier.Probability.Coding.ErasureAchievability
public import CslibFrontier.Probability.Coding.SymmetricChannel
import CslibFrontier.Foundations.Data.Code.ShortenedCyclicEnsemble

/-!
# Small ensembles of linear codes that attain capacity

The coding theorems for the q-ary symmetric and erasure channels hold on average over every
ensemble of linear codes in which no nonzero word lies in too many codes. This module applies them
to three ensembles that are much smaller than the set of all linear codes: shortened cyclic codes,
Wozencraft codes and Goppa codes.

Roth states the bounds as `q ^ (-n * (E - o(1)))`, where `E` is the exponent for the channel. Here
the lower-order term is explicit. It is a factor of at most `2 * n + 1` for shortened cyclic and
Goppa codes, which contributes `log_q (2 * n + 1) / n` to the exponent, and a constant for
Wozencraft codes. Logarithms in `Cslib.Probability.binaryKL` are natural, so
`exp (-(n * binaryKL θ p))` is `q ^ (-n * D_q(θ ‖ p))`.

The Goppa ensemble of degree one leaves out the polynomials that vanish at a locator. Its bounds
assume `2 * n ≤ q ^ m`. At a fixed channel and a rate below capacity this holds for all large `n`,
by `Cslib.Code.eventually_two_mul_le_pow`.

## Main results

* `Cslib.Code.average_memorylessError_le_of_multiplicity_le`: the symmetric-channel bound for an
  ensemble, stated for nearest-codeword decoders.
* `Cslib.Code.average_cyclicCodeOfGen_qarySymmetric_le`,
  `Cslib.Code.existsUnique_average_cyclicCodeOfGen_erasure_lt`: shortened cyclic codes.
* `Cslib.Code.average_wozencraft_qarySymmetric_le`,
  `Cslib.Code.existsUnique_average_wozencraft_erasure_lt`: Wozencraft codes.
* `Cslib.Code.average_goppaCode_qarySymmetric_le`,
  `Cslib.Code.existsUnique_average_goppaCode_erasure_lt`: Goppa codes.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problems 12.12–12.15, pp. 390–391][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Real Cslib.Probability BerlekampMasseyBCHForney
open Cslib.FieldTheory.OreStickelberger (monicIrredOfDeg mul_card_monicIrredOfDeg_bounds)
open scoped unitInterval

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℝ} {n m k l r : ℕ}

/-- The coding theorem for the q-ary symmetric channel, averaged over an ensemble of linear codes,
for the decoding error probability of arbitrary nearest-codeword decoders and an arbitrary choice
of the transmitted word in each code. The hypotheses on the ensemble are those of
`sum_misled_div_le_of_multiplicity_le`. -/
theorem average_memorylessError_le_of_multiplicity_le {κ : Type*} {S : Finset κ}
    {C : κ → Submodule F (Fin n → F)} {L : ℕ}
    (hL : ∀ w : Fin n → F, w ≠ 0 → Set.ncard {s | s ∈ S ∧ w ∈ C s} ≤ L) {A : ℝ} (hA : 1 ≤ A)
    (hLA : (L : ℝ) * (Fintype.card F : ℝ) ^ n ≤ A * (Fintype.card F : ℝ) ^ k * #S)
    (hp : p ∈ Set.Icc 0 1) (hp0 : 0 < p) (hp' : p < 1 - 1 / (Fintype.card F : ℝ)) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : R < 1 - qaryEntropy (Fintype.card F) p / log (Fintype.card F))
    (hk : (k : ℝ) ≤ R * n) {D : ∀ s, (Fin n → F) → C s}
    (hD : ∀ s, BitString.IsNearestDecoder (Subtype.val : C s → Fin n → F) (D s)) (c : ∀ s, C s) :
    (∑ s ∈ S, memorylessError (qarySymmetric hp) (c s).val (D s) (c s)) / #S ≤
      A * (Fintype.card F : ℝ) ^ (-(n : ℝ) * qaryInnerExponent (Fintype.card F) p R) := by
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun s _ => ?_) (Nat.cast_nonneg _))
    (sum_misled_div_le_of_multiplicity_le hL hA hLA hp hp0 hp' hR0 hR hk)
  exact memorylessError_qarySymmetric_le hp (C s) Subtype.val_injective (fun m => m.property)
    (hD s) (c s)

omit [Field F] [DecidableEq F] in
/-- The counting hypothesis of the ensemble theorems for a family indexed by at least
`Q ^ r / (2 * r)` polynomials of degree `r` over a field with `Q = q ^ m` elements. -/
private theorem div_mul_pow_le {Q N : ℕ} (hQ : Q = Fintype.card F ^ m)
    (hmn : m * r ≤ n) (hN : Q ^ r ≤ 2 * (r * N)) :
    (((n - 1) / r : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ n ≤
      2 * n * (Fintype.card F : ℝ) ^ (n - m * r) * N := by
  have h : (n - 1) / r * Q ^ r ≤ 2 * n * N := by
    calc (n - 1) / r * Q ^ r ≤ (n - 1) / r * (2 * (r * N)) := Nat.mul_le_mul_left _ hN
      _ = 2 * ((n - 1) / r * r) * N := by ring
      _ ≤ 2 * n * N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          ((Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)))
  have h' : (n - 1) / r * Fintype.card F ^ n ≤ 2 * n * Fintype.card F ^ (n - m * r) * N := by
    calc (n - 1) / r * Fintype.card F ^ n
        = (n - 1) / r * Q ^ r * Fintype.card F ^ (n - m * r) := by
          rw [hQ, ← pow_mul, mul_assoc, ← pow_add, Nat.add_sub_of_le hmn]
      _ ≤ 2 * n * N * Fintype.card F ^ (n - m * r) := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  exact_mod_cast h'

private theorem rate_eq {a : ℕ} (hn : 0 < n) (ha : a ≤ n) :
    ((n - a : ℕ) : ℝ) / n = 1 - (a : ℝ) / n := by
  rw [Nat.cast_sub ha, sub_div, div_self (by exact_mod_cast hn.ne')]

private theorem rate_nonneg {a : ℕ} (hn : 0 < n) (ha : a ≤ n) : (0 : ℝ) ≤ 1 - (a : ℝ) / n := by
  rw [← rate_eq hn ha]
  positivity

private theorem natCast_sub_le_rate_mul {a : ℕ} (hn : 0 < n) (ha : a ≤ n) :
    ((n - a : ℕ) : ℝ) ≤ (1 - (a : ℝ) / n) * n := by
  rw [← rate_eq hn ha, div_mul_cancel₀ _ (by exact_mod_cast hn.ne')]

private theorem one_le_two_mul (hn : 0 < n) : (1 : ℝ) ≤ 2 * n := by
  exact_mod_cast (show 1 ≤ 2 * n by omega)

/-! ### Shortened cyclic codes -/

private theorem cyclic_count (hm : 0 < m) (hmn : m < n) :
    (((n - 1) / m : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ n ≤
      2 * n * (Fintype.card F : ℝ) ^ (n - m) * #(monicIrredOfDeg F m) := by
  simpa only [one_mul] using div_mul_pow_le (F := F) (m := 1) (pow_one _).symm
    (by omega) (mul_card_monicIrredOfDeg_bounds F hm).2

/-- [Roth2006], Problem 12.12(3), pp. 390–391: the codes of multiples of monic irreducible
polynomials of degree `m` attain the coding theorem for the q-ary symmetric channel on average. The
rate `1 - m / n` is below `1 - H_q(p)`, and the exponent is Roth's `E_q(p, R)`. -/
theorem average_cyclicCodeOfGen_qarySymmetric_le (hm : 0 < m) (hmn : m < n)
    (hp : p ∈ Set.Icc 0 1) (hp0 : 0 < p) (hp' : p < 1 - 1 / (Fintype.card F : ℝ))
    (hR : 1 - (m : ℝ) / n < 1 - qaryEntropy (Fintype.card F) p / log (Fintype.card F))
    {D : ∀ f : Polynomial F, (Fin n → F) → cyclicCodeOfGen n f}
    (hD : ∀ f, BitString.IsNearestDecoder
      (Subtype.val : cyclicCodeOfGen n f → Fin n → F) (D f))
    (c : ∀ f : Polynomial F, cyclicCodeOfGen n f) :
    (∑ f ∈ monicIrredOfDeg F m, memorylessError (qarySymmetric hp) (c f).val (D f) (c f)) /
        #(monicIrredOfDeg F m) ≤
      2 * n * (Fintype.card F : ℝ) ^
        (-(n : ℝ) * qaryInnerExponent (Fintype.card F) p (1 - (m : ℝ) / n)) := by
  have hn := hm.trans hmn
  exact average_memorylessError_le_of_multiplicity_le
    (fun w hw => by
      classical
      rw [← Finset.coe_filter, Set.ncard_coe_finset]
      exact card_filter_mem_cyclicCodeOfGen_le hm hw) (one_le_two_mul hn)
    (cyclic_count hm hmn) hp hp0 hp' (rate_nonneg hn hmn.le) hR
    (natCast_sub_le_rate_mul hn hmn.le) hD c

/-- [Roth2006], Problem 12.13(3), p. 391: the codes of multiples of monic irreducible polynomials
of degree `m` attain the coding theorem for the q-ary erasure channel on average. The erasure
probability is `1 - η`, and the rate `1 - m / n` is below `η`. -/
theorem existsUnique_average_cyclicCodeOfGen_erasure_lt (hm : 0 < m) (hmn : m < n)
    (η : I) (hη : η.val ∈ Set.Ioo (0 : ℝ) 1) (hR : 1 - (m : ℝ) / n < η.val)
    (c : ∀ f : Polynomial F, cyclicCodeOfGen n f) :
    ∃! θ, (θ ∈ Set.Ioo (1 - η.val) (1 - (1 - (m : ℝ) / n)) ∧
      θ + binaryKL θ (1 - η.val) / log (Fintype.card F : ℝ) = 1 - (1 - (m : ℝ) / n)) ∧
      (∑ f ∈ monicIrredOfDeg F m, ((PMF.pi (erasureChannel η ∘ (c f).val)).toOuterMeasure
          {y | uniqueErasureDecode (cyclicCodeOfGen n f : Set _) y ≠ some (c f)}).toReal) /
          (#(monicIrredOfDeg F m) : ℝ) <
        (1 + 2 * n) * exp (-(n * binaryKL θ (1 - η.val))) := by
  have hn := hm.trans hmn
  have hS : (monicIrredOfDeg F m).Nonempty := card_pos.mp
    (FieldTheory.OreStickelberger.mul_card_monicIrredOfDeg_eq_sum_moebius F hm).2
  rw [← rate_eq hn hmn.le] at hR ⊢
  exact existsUnique_average_uniqueErasureDecode_failure_lt_of_multiplicity_le hS
    (fun w hw => card_filter_mem_cyclicCodeOfGen_le hm hw)
    (zero_lt_one.trans_le (one_le_two_mul hn)) (cyclic_count hm hmn) hn η hη hR c

/-! ### Wozencraft codes -/

section Wozencraft

variable {K : Type*} [Field K] [Fintype K] [Algebra F K] (e : K ≃ₗ[F] (Fin k → F)) (hl : l ≤ k)

/-- The Wozencraft code with multiplier `a`, with its `k + l` coordinates numbered in order: the
systematic block comes first. -/
@[expose] def wozencraftCode (a : K) : Submodule F (Fin (k + l) → F) :=
  (LinearMap.range (Wozencraft.encode e hl a)).map
    (LinearEquiv.funCongrLeft F F finSumFinEquiv.symm).toLinearMap

omit [Fintype F] [DecidableEq F] [Fintype K] in
theorem mem_wozencraftCode {a : K} {w : Fin (k + l) → F} :
    w ∈ wozencraftCode e hl a ↔
      w ∘ finSumFinEquiv ∈ LinearMap.range (Wozencraft.encode e hl a) := by
  rw [wozencraftCode, Submodule.mem_map_equiv]
  rfl

open Classical in
omit [DecidableEq F] in
private theorem card_mem_wozencraftCode_le {w : Fin (k + l) → F} (hw : w ≠ 0) :
    #{a : K | w ∈ wozencraftCode e hl a} ≤ Fintype.card F ^ (k - l) := by
  simp only [mem_wozencraftCode]
  refine Wozencraft.card_mem_range_le e hl fun h => hw (funext fun i => ?_)
  simpa using congrFun h (finSumFinEquiv.symm i)

omit [DecidableEq F] in
include e hl in
private theorem wozencraft_count :
    ((Fintype.card F ^ (k - l) : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ (k + l) ≤
      1 * (Fintype.card F : ℝ) ^ k * #(univ : Finset K) := by
  have hK : Fintype.card K = Fintype.card F ^ k := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, Fintype.card_fin]
  rw [card_univ, hK, one_mul, Nat.cast_pow, Nat.cast_pow, ← pow_add, ← pow_add,
    show k - l + (k + l) = k + k by omega]

/-- [Roth2006], Problem 12.14, p. 391, for the q-ary symmetric channel: the Wozencraft ensemble of
rate `k / (k + l)` attains the coding theorem on average, with no polynomial factor. -/
theorem average_wozencraft_qarySymmetric_le (hp : p ∈ Set.Icc 0 1) (hp0 : 0 < p)
    (hp' : p < 1 - 1 / (Fintype.card F : ℝ))
    (hR : (k : ℝ) / (k + l : ℕ) < 1 - qaryEntropy (Fintype.card F) p / log (Fintype.card F))
    {D : ∀ a : K, (Fin (k + l) → F) → wozencraftCode e hl a}
    (hD : ∀ a, BitString.IsNearestDecoder
      (Subtype.val : wozencraftCode e hl a → Fin (k + l) → F) (D a))
    (c : ∀ a : K, wozencraftCode e hl a) :
    (∑ a, memorylessError (qarySymmetric hp) (c a).val (D a) (c a)) / Fintype.card K ≤
      (Fintype.card F : ℝ) ^
        (-((k + l : ℕ) : ℝ) * qaryInnerExponent (Fintype.card F) p ((k : ℝ) / (k + l : ℕ))) := by
  have h := average_memorylessError_le_of_multiplicity_le (S := univ)
    (fun w hw => by
      classical
      rw [← Finset.coe_filter, Set.ncard_coe_finset]
      exact card_mem_wozencraftCode_le e hl hw) le_rfl (wozencraft_count e hl) hp hp0 hp'
    (by positivity) hR (k := k) ?_ hD c
  · rwa [one_mul, card_univ] at h
  · rcases Nat.eq_zero_or_pos (k + l) with h0 | h0
    · simp [show k = 0 by omega]
    · rw [div_mul_cancel₀ _ (by exact_mod_cast h0.ne')]

omit [DecidableEq F] in
/-- [Roth2006], Problem 12.14, p. 391, for the q-ary erasure channel: the Wozencraft ensemble of
rate `k / (k + l)` attains the coding theorem on average. -/
theorem existsUnique_average_wozencraft_erasure_lt (η : I) (hη : η.val ∈ Set.Ioo (0 : ℝ) 1)
    (hR : (k : ℝ) / (k + l : ℕ) < η.val)
    (c : ∀ a : K, wozencraftCode e hl a) :
    ∃! θ, (θ ∈ Set.Ioo (1 - η.val) (1 - (k : ℝ) / (k + l : ℕ)) ∧
      θ + binaryKL θ (1 - η.val) / log (Fintype.card F : ℝ) = 1 - (k : ℝ) / (k + l : ℕ)) ∧
      (∑ a, ((PMF.pi (erasureChannel η ∘ (c a).val)).toOuterMeasure
          {y | uniqueErasureDecode (wozencraftCode e hl a : Set _) y ≠ some (c a)}).toReal) /
          (Fintype.card K : ℝ) <
        2 * exp (-((k + l : ℕ) * binaryKL θ (1 - η.val))) := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by
    have h1 := Fintype.one_lt_card (α := K)
    rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, Fintype.card_fin, h, pow_zero] at h1
    exact h1.false
  have h := existsUnique_average_uniqueErasureDecode_failure_lt_of_multiplicity_le
    (S := (univ : Finset K)) univ_nonempty (fun w hw => card_mem_wozencraftCode_le e hl hw)
    one_pos (wozencraft_count e hl) (by omega) η hη hR c
  rwa [one_add_one_eq_two, card_univ] at h

end Wozencraft

/-! ### Goppa codes -/

section Goppa

/-- At a rate bounded away from one the field of definition of a Goppa code is much larger than
its length: if `h > 0`, then for all large `n` every `m ≥ h * n` satisfies `2 * n ≤ q ^ m`. Below
the capacity of the symmetric channel the redundancy `m` exceeds `H_q(p) * n`, and below the
capacity of the erasure channel it exceeds `(1 - η) * n`. -/
theorem eventually_two_mul_le_pow {q : ℕ} (hq : 2 ≤ q) {h : ℝ} (hh : 0 < h) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℕ, h * n ≤ m → 2 * n ≤ q ^ m := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hc : 1 < (q : ℝ) ^ h := Real.one_lt_rpow hq1 hh
  have ht := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 1 hc).def
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [ht] with n hn m hm
  rw [pow_one, Real.norm_of_nonneg (Nat.cast_nonneg n), Real.norm_of_nonneg (by positivity)] at hn
  have h1 : ((q : ℝ) ^ h) ^ n ≤ (q : ℝ) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq1.le hm
  have h2 : (2 * n : ℝ) ≤ (q : ℝ) ^ m := by linarith
  exact_mod_cast h2

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {α : Fin n → E}

omit [DecidableEq F] in
private theorem card_pow_le_goppaPolynomials (hα : Function.Injective α) (hr : 0 < r)
    (hone : r = 1 → 2 * n ≤ Fintype.card E) :
    Fintype.card E ^ r ≤ 2 * (r * #(goppaPolynomials α r)) := by
  rcases Nat.lt_or_ge 1 r with h2 | h1
  · rw [goppaPolynomials_eq α h2]
    exact (mul_card_monicIrredOfDeg_bounds E hr).2
  · obtain rfl : r = 1 := by omega
    have := hone rfl
    rw [card_goppaPolynomials_one hα, pow_one]
    omega

omit [DecidableEq F] in
private theorem goppa_count (hα : Function.Injective α) (hr : 0 < r)
    (hmn : Module.finrank F E * r < n) (hone : r = 1 → 2 * n ≤ Fintype.card E) :
    (((n - 1) / r : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ n ≤
      2 * n * (Fintype.card F : ℝ) ^ (n - Module.finrank F E * r) * #(goppaPolynomials α r) :=
  div_mul_pow_le (Module.card_eq_pow_finrank (K := F)) hmn.le
    (card_pow_le_goppaPolynomials hα hr hone)

/-- [Roth2006], Problem 12.15, p. 391, for the q-ary symmetric channel: the Goppa codes of monic
irreducible polynomials of degree `r` over an extension of degree `m` attain the coding theorem on
average, with the exponent at the designed rate `1 - m * r / n`. -/
theorem average_goppaCode_qarySymmetric_le (hα : Function.Injective α) (hr : 0 < r)
    (hmn : Module.finrank F E * r < n) (hone : r = 1 → 2 * n ≤ Fintype.card E)
    (hp : p ∈ Set.Icc 0 1) (hp0 : 0 < p) (hp' : p < 1 - 1 / (Fintype.card F : ℝ))
    (hR : 1 - ((Module.finrank F E * r : ℕ) : ℝ) / n <
      1 - qaryEntropy (Fintype.card F) p / log (Fintype.card F))
    {D : ∀ f : Polynomial E, (Fin n → F) → goppaCode F α f}
    (hD : ∀ f, BitString.IsNearestDecoder (Subtype.val : goppaCode F α f → Fin n → F) (D f))
    (c : ∀ f : Polynomial E, goppaCode F α f) :
    (∑ f ∈ goppaPolynomials α r, memorylessError (qarySymmetric hp) (c f).val (D f) (c f)) /
        #(goppaPolynomials α r) ≤
      2 * n * (Fintype.card F : ℝ) ^ (-(n : ℝ) *
        qaryInnerExponent (Fintype.card F) p (1 - ((Module.finrank F E * r : ℕ) : ℝ) / n)) := by
  have hn : 0 < n := by omega
  exact average_memorylessError_le_of_multiplicity_le
    (fun w hw => by
      classical
      rw [← Finset.coe_filter, Set.ncard_coe_finset]
      exact card_filter_mem_goppaCode_le hα hr hw) (one_le_two_mul hn)
    (goppa_count hα hr hmn hone) hp hp0 hp' (rate_nonneg hn hmn.le) hR
    (natCast_sub_le_rate_mul hn hmn.le) hD c

omit [DecidableEq F] in
/-- [Roth2006], Problem 12.15, p. 391, for the q-ary erasure channel: the Goppa codes of monic
irreducible polynomials of degree `r` over an extension of degree `m` attain the coding theorem on
average, with the threshold at the designed rate `1 - m * r / n`. -/
theorem existsUnique_average_goppaCode_erasure_lt (hα : Function.Injective α) (hr : 0 < r)
    (hmn : Module.finrank F E * r < n) (hone : r = 1 → 2 * n ≤ Fintype.card E)
    (η : I) (hη : η.val ∈ Set.Ioo (0 : ℝ) 1)
    (hR : 1 - ((Module.finrank F E * r : ℕ) : ℝ) / n < η.val)
    (c : ∀ f : Polynomial E, goppaCode F α f) :
    ∃! θ, (θ ∈ Set.Ioo (1 - η.val) (1 - (1 - ((Module.finrank F E * r : ℕ) : ℝ) / n)) ∧
      θ + binaryKL θ (1 - η.val) / log (Fintype.card F : ℝ) =
        1 - (1 - ((Module.finrank F E * r : ℕ) : ℝ) / n)) ∧
      (∑ f ∈ goppaPolynomials α r, ((PMF.pi (erasureChannel η ∘ (c f).val)).toOuterMeasure
          {y | uniqueErasureDecode (goppaCode F α f : Set _) y ≠ some (c f)}).toReal) /
          (#(goppaPolynomials α r) : ℝ) <
        (1 + 2 * n) * exp (-(n * binaryKL θ (1 - η.val))) := by
  have hn : 0 < n := by omega
  have hS : (goppaPolynomials α r).Nonempty := by
    refine card_pos.mp (Nat.pos_of_ne_zero fun h => ?_)
    have h1 := card_pow_le_goppaPolynomials hα hr hone
    rw [h, mul_zero, mul_zero] at h1
    exact absurd h1 (Nat.not_le_of_lt (pow_pos Fintype.card_pos r))
  rw [← rate_eq hn hmn.le] at hR ⊢
  exact existsUnique_average_uniqueErasureDecode_failure_lt_of_multiplicity_le hS
    (fun w hw => card_filter_mem_goppaCode_le hα hr hw)
    (zero_lt_one.trans_le (one_le_two_mul hn)) (goppa_count hα hr hmn hone) hn η hη hR c

end Goppa

end Cslib.Code
