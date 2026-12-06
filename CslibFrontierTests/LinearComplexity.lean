/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module

public import CslibFrontier.Foundations.FieldTheory.Finite.LinearComplexity
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial

/-!
# Tests for linear complexity

Two shift-register sequences over `𝔽₂` of period `127`, with the irreducible characteristic
polynomials `p₁ = X ^ 7 + X ^ 6 + 1` and `p₂ = X ^ 7 + X + 1` and the state `1`, have certified
linear complexity `7`. Their sum has minimal polynomial `p₁ p₂`, both from the theorem on
distinct irreducible polynomials and from a certificate of its own, so its linear complexity is
`14`. The distinctness hypothesis of the theorem matters: a sum of two nonzero sequences with
the same polynomial `p₁` has linear complexity `7`. A wrong claim for the sum is rejected, and
a sequence of period `4` that no irreducible polynomial generates has a certificate too.

The completeness theorem promises the period-`4` certificate. The first `28 = 2 * 14` bits of
the sum have linear complexity `14` (certified, and from the theorem on long prefixes), and they
determine the sum among the sequences of linear complexity at most `14`; the first `20` bits have
linear complexity `10`, and a sequence of linear complexity at most `10` agrees with the sum on
them. Adding the period-`4` sequence, whose minimal polynomial `(X + 1)⁴` is coprime to `p₁`,
to the first register gives least period `lcm(127, 4) = 508`. The one-bit prefix `1` has a
certificate at the bound `2d = n + 1` of the check, and the impulse `1, 0, 0, …` shows that a
window of `2L` terms away from the start needs a minimal polynomial with nonzero constant term.

The period words and the certificates were computed by an untrusted script (Berlekamp–Massey
for the polynomial, Gaussian elimination for the Hankel inverse), which is not part of the
library. Each kernel check takes under 0.3 s.
-/

public section

namespace CslibFrontierTests.LinearComplexity

open Cslib Cslib.LinearRecurringSeq Polynomial

/-- `X ^ 7 + X ^ 6 + 1`. -/
abbrev p₁ : ℕ := 0b11000001

/-- `X ^ 7 + X + 1`. -/
abbrev p₂ : ℕ := 0b10000011

/-- One period of the sequence with characteristic polynomial `p₁` and first terms
`1, 0, 0, 0, 0, 0, 0`. -/
def w₁ : ℕ := 4040834931373573182622934195791118209

/-- One period of the sequence with characteristic polynomial `p₂` and first terms
`1, 0, 0, 0, 0, 0, 0`. -/
def w₂ : ℕ := 168363426675789975674233829124643250305

/-- One period of the sequence with characteristic polynomial `p₁` and first terms
`1, 0, 1, 0, 1, 0, 1`. -/
def x₁ : ℕ := 167503989922316372984526455981787244117

/-- The first sequence. -/
abbrev u₁ : ℕ → ZMod 2 := periodicSeq 127 w₁

/-- The second sequence. -/
abbrev u₂ : ℕ → ZMod 2 := periodicSeq 127 w₂

/-- The third sequence, with the polynomial of the first. -/
abbrev v₁ : ℕ → ZMod 2 := periodicSeq 127 x₁

/-! ### Single shift registers -/

/-- The certificate for `u₁`. -/
def cert₁ : PeriodicMinpolyCert := ⟨127, w₁, p₁, [1, 96, 48, 24, 12, 6, 2]⟩

/-- The certificate for `u₂`. -/
def cert₂ : PeriodicMinpolyCert := ⟨127, w₂, p₂, [1, 64, 32, 16, 8, 4, 2]⟩

/-- The certificate for `v₁`. -/
def certV₁ : PeriodicMinpolyCert := ⟨127, x₁, p₁, [98, 49, 120, 60, 30, 15, 5]⟩

theorem cert₁_check : cert₁.check = true := by decide +kernel

theorem cert₂_check : cert₂.check = true := by decide +kernel

theorem certV₁_check : certV₁.check = true := by decide +kernel

theorem minpoly_u₁ : minpoly u₁ = polyOfCode p₁ := cert₁.minpoly_eq cert₁_check

theorem minpoly_u₂ : minpoly u₂ = polyOfCode p₂ := cert₂.minpoly_eq cert₂_check

theorem minpoly_v₁ : minpoly v₁ = polyOfCode p₁ := certV₁.minpoly_eq certV₁_check

theorem linearComplexity_u₁ : linearComplexity u₁ = 7 :=
  (cert₁.linearComplexity_eq cert₁_check).trans (by decide +kernel)

theorem linearComplexity_u₂ : linearComplexity u₂ = 7 :=
  (cert₂.linearComplexity_eq cert₂_check).trans (by decide +kernel)

theorem irreducible_p₁ : Irreducible (polyOfCode p₁) :=
  (isIrreducibleCode_iff _).1 (by decide +kernel)

theorem irreducible_p₂ : Irreducible (polyOfCode p₂) :=
  (isIrreducibleCode_iff _).1 (by decide +kernel)

/-! ### The sum of two shift registers -/

/-- **The sum of the two registers has minimal polynomial `p₁ p₂` and linear complexity
`7 + 7`**, from `minpoly_sum_of_irreducible`. -/
theorem minpoly_u₁_add_u₂ :
    minpoly (u₁ + u₂) = polyOfCode p₁ * polyOfCode p₂ ∧ linearComplexity (u₁ + u₂) = 7 + 7 := by
  have h := minpoly_sum_of_irreducible Finset.univ ![polyOfCode p₁, polyOfCode p₂] ![u₁, u₂]
    (fun i _ => by fin_cases i <;> simp [irreducible_p₁, irreducible_p₂])
    (fun i _ => by
      fin_cases i <;> exact monic_of_ne_zero (polyOfCode_ne_zero_and_natDegree (by decide)).1)
    (fun i _ j _ hij => by
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd (polyOfCode_injective hij) (by decide))
    (fun i _ => by
      fin_cases i
      · exact minpoly_dvd_iff.1 minpoly_u₁.dvd
      · exact minpoly_dvd_iff.1 minpoly_u₂.dvd)
    (fun i _ h => by
      have := congrFun h 0
      fin_cases i <;> revert this <;> decide +kernel)
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  rw [h.1, h.2, natDegree_polyOfCode (by decide), natDegree_polyOfCode (by decide),
    ← Nat.log2_eq_log_two, ← Nat.log2_eq_log_two]
  exact ⟨rfl, by decide +kernel⟩

/-- The certificate for `u₁ + u₂`: the polynomial `25027` is `p₁ p₂`. -/
def certSum : PeriodicMinpolyCert := ⟨127, w₁ ^^^ w₂, 25027,
  [8739, 979, 12552, 6276, 3138, 1569, 4562, 10954, 14150, 7075, 15664, 7832, 3916, 9605]⟩

theorem certSum_check : certSum.check = true := by decide +kernel

/-- **The certified linear complexity of the sum is `7 + 7`**, checked directly. -/
theorem linearComplexity_u₁_add_u₂ : linearComplexity (u₁ + u₂) = 14 := by
  rw [periodicSeq_add]
  exact (certSum.linearComplexity_eq certSum_check).trans (by decide +kernel)

/-- **A rejected claim**: the sum does not have linear complexity `7` with polynomial `p₁`; the
check fails with the certificate of `u₁`, and the claim is false, since the minimal polynomial is
`p₁ p₂` (`minpoly_u₁_add_u₂`). -/
theorem certSum_wrong : ({ certSum with poly := p₁, rows := cert₁.rows } :
    PeriodicMinpolyCert).check = false := by decide +kernel

/-- A wrong Hankel inverse is rejected even with the right polynomial. -/
theorem certSum_wrong_rows : ({ certSum with rows := certSum.rows.reverse } :
    PeriodicMinpolyCert).check = false := by decide +kernel

/-! ### Distinct polynomials matter -/

/-- The certificate for `u₁ + v₁`, two sequences with the same polynomial `p₁`. -/
def certMerge : PeriodicMinpolyCert := ⟨127, w₁ ^^^ x₁, p₁, [44, 22, 11, 101, 82, 41, 88]⟩

theorem certMerge_check : certMerge.check = true := by decide +kernel

/-- **Equal polynomials merge**: `u₁` and `v₁` are nonzero with minimal polynomial `p₁`, but
their sum has linear complexity `7`, not `14`. -/
theorem linearComplexity_u₁_add_v₁ : linearComplexity (u₁ + v₁) = 7 := by
  rw [periodicSeq_add]
  exact (certMerge.linearComplexity_eq certMerge_check).trans (by decide +kernel)

/-! ### A sequence that is not a single register with irreducible polynomial -/

/-- The sequence `1, 0, 0, 0, 1, 0, 0, 0, …` of period `4` has minimal polynomial
`X⁴ + 1 = (X + 1)⁴`. -/
def certPeriod4 : PeriodicMinpolyCert := ⟨4, 1, 0b10001, [1, 8, 4, 2]⟩

theorem certPeriod4_check : certPeriod4.check = true := by decide +kernel

theorem linearComplexity_period4 : linearComplexity (periodicSeq 4 1) = 4 :=
  (certPeriod4.linearComplexity_eq certPeriod4_check).trans (by decide +kernel)

theorem minpoly_period4 : minpoly (periodicSeq 4 1) = polyOfCode 0b10001 :=
  certPeriod4.minpoly_eq certPeriod4_check

/-! ### Completeness of the periodic check -/

/-- **The completeness theorem promises a certificate** for the period-`4` sequence, with its
minimal polynomial `X⁴ + 1` as the claimed polynomial. -/
theorem period4_complete :
    ∃ rows, (⟨4, 1, 0b10001, rows⟩ : PeriodicMinpolyCert).check = true := by
  obtain ⟨poly, rows, hpoly, h⟩ := PeriodicMinpolyCert.check_complete (N := 4) (w := 1)
    (by decide) (by decide)
  rw [minpoly_period4, polyOfCode_injective.eq_iff] at hpoly
  exact ⟨rows, hpoly ▸ h⟩

/-! ### Finite prefixes of the sum -/

theorem minpoly_u₁_add_u₂_ne_zero : minpoly (u₁ + u₂) ≠ 0 := fun h => by
  have := linearComplexity_u₁_add_u₂
  rw [linearComplexity, h, natDegree_zero] at this
  exact absurd this (by decide)

/-- The first `127` terms of `u₁ + u₂` are the bits of `w₁ ^^^ w₂`. -/
theorem bitSeq_eq_u₁_add_u₂ : ∀ j < 127, bitSeq (w₁ ^^^ w₂) j = (u₁ + u₂) j := fun j hj => by
  rw [periodicSeq_add, periodicSeq, bitSeq, Nat.mod_eq_of_lt hj]

/-- The certificate for the first `28` terms: the generator `p₁ p₂` and the Hankel inverse of
the periodic certificate, whose `14 × 14` Hankel matrix uses only the first `27` terms. -/
def certPrefix28 : PrefixLinearComplexityCert := ⟨28, w₁ ^^^ w₂, 25027, certSum.rows⟩

theorem certPrefix28_check : certPrefix28.check = true := by decide +kernel

/-- **The first `28` terms have linear complexity `14`**, from the prefix certificate. -/
theorem prefixLinearComplexity_28 : prefixLinearComplexity 28 (u₁ + u₂) = 14 := by
  rw [← prefixLinearComplexity_congr fun j hj => bitSeq_eq_u₁_add_u₂ j (by omega)]
  exact (certPrefix28.prefixLinearComplexity_eq certPrefix28_check).trans (by decide +kernel)

/-- The same value from `prefixLinearComplexity_eq`, since `28 ≥ 2 * 14`. -/
example : prefixLinearComplexity 28 (u₁ + u₂) = 14 := by
  rw [prefixLinearComplexity_eq minpoly_u₁_add_u₂_ne_zero (by rw [linearComplexity_u₁_add_u₂]),
    linearComplexity_u₁_add_u₂]

/-- The completeness theorem for prefixes also promises a certificate for the first `28` terms. -/
example : ∃ poly rows,
    (⟨28, w₁ ^^^ w₂, poly, rows⟩ : PrefixLinearComplexityCert).check = true :=
  PrefixLinearComplexityCert.check_complete
    (by rw [prefixLinearComplexity_congr fun j hj => bitSeq_eq_u₁_add_u₂ j (by omega),
      prefixLinearComplexity_28])

/-- The certificate for the first `20` terms, with a generator of degree `10`. -/
def certPrefix20 : PrefixLinearComplexityCert :=
  ⟨20, w₁ ^^^ w₂, 1581, [395, 979, 884, 49, 782, 12, 6, 3, 791, 790]⟩

theorem certPrefix20_check : certPrefix20.check = true := by decide +kernel

/-- **A short prefix has a smaller linear complexity**: the first `20` terms of `u₁ + u₂` have
linear complexity `10`, not `14`. -/
theorem prefixLinearComplexity_20 : prefixLinearComplexity 20 (u₁ + u₂) = 10 := by
  rw [← prefixLinearComplexity_congr fun j hj => bitSeq_eq_u₁_add_u₂ j (by omega)]
  exact (certPrefix20.prefixLinearComplexity_eq certPrefix20_check).trans (by decide +kernel)

/-- **The check accepts `2d = n + 1`**: the one-bit prefix `1` has linear complexity `1`, with the
generator `X + 1` (code `3`) and the `1 × 1` Hankel matrix `(1)`. A prefix of length `n` whose
linear complexity exceeds `(n + 1) / 2` has no certificate. -/
theorem prefixLinearComplexity_one_bit : prefixLinearComplexity 1 (bitSeq 1) = 1 :=
  (PrefixLinearComplexityCert.prefixLinearComplexity_eq (c := ⟨1, 1, 3, [1]⟩)
    (by decide +kernel)).trans (by decide +kernel)

/-! ### Determination by the first `2L` terms -/

/-- **`u₁ + u₂` is determined by its first `28` bits** among the sequences of linear complexity
at most `14`. -/
theorem eq_u₁_add_u₂_of_forall_lt_28 {v : ℕ → ZMod 2} (hv : minpoly v ≠ 0)
    (hvk : linearComplexity v ≤ 14) (h : ∀ j < 28, v j = (u₁ + u₂) j) : v = u₁ + u₂ :=
  eq_of_forall_lt_two_mul hv minpoly_u₁_add_u₂_ne_zero hvk linearComplexity_u₁_add_u₂.le h

/-- **Twenty bits do not determine it**: the generator of degree `10` of the first `20` terms,
extended to a whole sequence, gives a sequence of linear complexity at most `10` that agrees with
`u₁ + u₂` on them. -/
theorem exists_ne_u₁_add_u₂_of_forall_lt_20 : ∃ v : ℕ → ZMod 2, minpoly v ≠ 0 ∧
    linearComplexity v ≤ 10 ∧ (∀ j < 20, v j = (u₁ + u₂) j) ∧ v ≠ u₁ + u₂ := by
  have hd : (polyOfCode 1581).natDegree = 10 :=
    (natDegree_polyOfCode_eq_log2 (by decide)).trans (by decide +kernel)
  have hw : windowsCheck 1581 (w₁ ^^^ w₂) 10 = true := by decide +kernel
  have hm : (polyOfCode 1581).Monic :=
    monic_of_ne_zero (polyOfCode_ne_zero_and_natDegree (by decide)).1
  have hgen : GeneratesPrefix 20 (u₁ + u₂) (polyOfCode 1581) :=
    GeneratesPrefix.congr ⟨hm, fun j hj => (windowsCheck_iff (by decide)).1 hw j (by omega)⟩
      fun j hj => bitSeq_eq_u₁_add_u₂ j (by omega)
  obtain ⟨v, hv, hvu⟩ := hgen.exists_extension
  have hv0 : minpoly v ≠ 0 := minpoly_ne_zero hm.ne_zero hv
  have hle : linearComplexity v ≤ 10 :=
    hd ▸ natDegree_le_of_dvd (minpoly_dvd_iff.2 hv) hm.ne_zero
  refine ⟨v, hv0, hle, hvu, fun h => ?_⟩
  have := linearComplexity_u₁_add_u₂
  rw [← h] at this
  omega

/-- The impulse `1, 0, 0, …`. -/
def impulse : ℕ → ZMod 2 := fun n => if n = 0 then 1 else 0

/-- **A window away from the start needs the constant-term hypothesis** of
`eq_of_forall_lt_two_mul_add`: the impulse has minimal polynomial `X`, with constant term `0`,
and linear complexity `1`; the zero sequence has linear complexity `0`. They agree at indices `1`
and `2`, a window of `2 * 1` terms, and differ at index `0`. -/
theorem impulse_window : minpoly impulse = X ∧ linearComplexity impulse = 1 ∧
    linearComplexity (0 : ℕ → ZMod 2) = 0 ∧
    (∀ i < 2 * 1, impulse (1 + i) = (0 : ℕ → ZMod 2) (1 + i)) ∧ impulse ≠ 0 := by
  have hne : impulse ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hX : minpoly impulse = X := by
    refine minpoly_eq_of_irreducible irreducible_X monic_X (funext fun n => ?_) hne
    rw [aeval_X, ← pow_one shift, shift_pow_apply]
    simp [impulse]
  refine ⟨hX, ?_, ?_, fun i _ => by simp [impulse], hne⟩
  · rw [linearComplexity, hX, natDegree_X]
  · rw [linearComplexity, minpoly_eq_one_iff.2 rfl, natDegree_one]

/-! ### Periods -/

theorem minimalPeriod_u₁ : Function.minimalPeriod shift u₁ = 127 := by
  have h := (isPeriodicPt_shift_iff.2 (periodicSeq_periodic 127 w₁)).minimalPeriod_dvd
  rcases (Nat.dvd_prime (by decide +kernel)).1 h with h1 | h1
  · have := isPeriodicPt_shift_iff.1 (h1 ▸ Function.isPeriodicPt_minimalPeriod shift u₁) 0
    revert this
    decide +kernel
  · exact h1

theorem minimalPeriod_period4 : Function.minimalPeriod shift (periodicSeq 4 1) = 4 := by
  have h := (isPeriodicPt_shift_iff.2 (periodicSeq_periodic 4 1)).minimalPeriod_dvd
  have h2 : ¬ Function.minimalPeriod shift (periodicSeq 4 1) ∣ 2 := fun h2 => by
    have := isPeriodicPt_shift_iff.1 ((Function.isPeriodicPt_iff_minimalPeriod_dvd).2 h2) 0
    revert this
    decide +kernel
  have := Nat.le_of_dvd (by decide) h
  interval_cases hm : Function.minimalPeriod shift (periodicSeq 4 1) <;> simp_all

/-- The order of `X` modulo `p₁` is `127`, from the least period of `u₁`. -/
example : orderOf (AdjoinRoot.root (polyOfCode p₁)) = 127 := by
  rw [← minpoly_u₁, ← minimalPeriod_shift_eq_orderOf, minimalPeriod_u₁]

/-- **The least period of a sum with coprime minimal polynomials is the lcm**: `u₁` (period
`127`, minimal polynomial `p₁`) plus the period-`4` sequence (minimal polynomial `(X + 1)⁴`) has
least period `lcm(127, 4) = 508`. -/
theorem minimalPeriod_u₁_add_period4 :
    Function.minimalPeriod shift (u₁ + periodicSeq 4 1) = 508 := by
  have hcop : IsCoprime (minpoly u₁) (minpoly (periodicSeq 4 1)) := by
    rw [minpoly_u₁, minpoly_period4, irreducible_p₁.coprime_iff_not_dvd]
    intro h
    have := natDegree_le_of_dvd h (polyOfCode_ne_zero_and_natDegree (by decide)).1
    rw [natDegree_polyOfCode_eq_log2 (by decide), natDegree_polyOfCode_eq_log2 (by decide)] at this
    revert this
    decide +kernel
  rw [minimalPeriod_shift_add_of_isCoprime hcop, minimalPeriod_u₁, minimalPeriod_period4]
  rfl

end CslibFrontierTests.LinearComplexity
