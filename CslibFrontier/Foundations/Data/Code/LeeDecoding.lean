/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.AlternantCode
public import CslibFrontier.Foundations.Data.Code.LeeAlternantCode
public import CslibFrontier.Foundations.Data.Code.MultiplicityLocator
import CslibFrontier.Foundations.Algebra.Polynomial.Euclid
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Decoding alternant, GRS and Berlekamp codes in the Lee metric

Let `e` be an error word over `ZMod p` and let `m_j` be the representative of `e_j` of least
absolute value. The *error-locator ratio* `Λ : V` consists of the locators of the positive and of
the negative entries of `m`. Newton's identities compute from the syndrome a polynomial `Ψ` with
`V Ψ ≡ Λ` modulo `X ^ ϱ`. Together with the degrees and the coprimality of `Λ` and `V` this is the
key equation (10.7)–(10.10) of [Roth2006], p. 307–308. The extended Euclidean algorithm applied to
`X ^ ϱ` and `Ψ` finds the ratio among its rows, and the syndrome entry `S_0` tells which row to
take.

The decoder examines the rows in order and keeps those that satisfy the stopping rule (10.13) and
whose polynomials split over the code locators with the right total multiplicity.
For `ϱ ≤ p` the words it lists are exactly the error words of Lee weight less than `ϱ` with the
given syndrome (`mem_leeDecodeList_iff`). All statements about decoding, detection and list size
follow. The definitions describe the mathematical result of the algorithm and make no claim on its
running time.

## Main definitions

* `Cslib.Code.leeKeyPolynomial`: the polynomial `Ψ`.
* `Cslib.Code.leeDecodeList`, `Cslib.Code.leeDecode`: the decoder for alternant codes.
* `Cslib.Code.berlekampDecode`: the decoder for Berlekamp codes, which uses only remainders.

## Main results

* `Cslib.Code.key_equation`: the locators of an error word solve the key equation.
* `Cslib.Code.mem_leeDecodeList_iff`: the listed words.
* `Cslib.Code.length_leeDecodeList_le_two`, `Cslib.Code.leeDecode_eq_some`,
  `Cslib.Code.leeDecode_eq_none`: list size two, decoding and detection for alternant codes.
* `Cslib.Code.eq_rootMultiplicity_of_key_equation`, `Cslib.Code.leeDecode_grs_eq_some`: for a GRS
  code over the prime field every split solution of the key equation gives the error word.
* `Cslib.Code.berlekampDecode_eq_some`: decoding of Berlekamp codes.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §§10.4–10.6, pp. 306–317][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Polynomial Cslib.ForMathlib.PowerSeries

variable {p : ℕ} [Fact p.Prime] {ι E : Type*} [Fintype ι] [Field E]

/-! ### The key equation -/

/-- The polynomial `Ψ` of degree less than `ϱ` computed from the syndrome entries `S 1, S 2, …` by
Newton's recursion, [Roth2006], (10.12), p. 308. -/
noncomputable def leeKeyPolynomial (S : ℕ → E) (ϱ : ℕ) : E[X] :=
  ∑ i ∈ range ϱ, monomial i (newtonCoeff S i)

theorem coeff_leeKeyPolynomial (S : ℕ → E) (ϱ i : ℕ) :
    (leeKeyPolynomial S ϱ).coeff i = if i < ϱ then newtonCoeff S i else 0 := by
  rw [leeKeyPolynomial, finsetSum_coeff]
  simp [coeff_monomial, Finsupp.single_apply]

private theorem degree_leeKeyPolynomial_lt (S : ℕ → E) (ϱ : ℕ) :
    (leeKeyPolynomial S ϱ).degree < (X ^ ϱ : E[X]).degree := by
  rw [degree_X_pow, degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_leeKeyPolynomial, ite_eq_right (not_lt.2 hi)]

/-- Two power series agree below `ϱ` after multiplication by a locator iff they agree below
`ϱ`. -/
private theorem X_pow_dvd_posLocator_iff {α : ι → E} {m : ι → ℤ} {Ψ : E[X]} {ϱ : ℕ} :
    X ^ ϱ ∣ posLocator α (-m) * Ψ - posLocator α m ↔
      ∀ i < ϱ, Ψ.coeff i = PowerSeries.coeff i (locatorRatio α m) := by
  have hu : IsUnit (posLocator α (-m) : PowerSeries E) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_coe, coeff_zero_posLocator]
    exact isUnit_one
  have h : ((posLocator α (-m) * Ψ - posLocator α m : E[X]) : PowerSeries E) =
      posLocator α (-m) * ((Ψ : PowerSeries E) - locatorRatio α m) := by
    rw [Polynomial.coe_sub, Polynomial.coe_mul, mul_sub, mul_comm _
      (locatorRatio α m), locatorRatio_mul]
  rw [X_pow_dvd_iff]
  simp only [← coeff_coe]
  rw [← PowerSeries.X_pow_dvd_iff, h, hu.dvd_mul_left, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero, coeff_coe]

variable [Algebra (ZMod p) E]

private theorem powerSyndrome_intCast (α : ι → E) (m : ι → ℤ) (ℓ : ℕ) :
    powerSyndrome (F := ZMod p) α (fun j => (m j : ZMod p)) ℓ = ∑ j, (m j : E) * α j ^ ℓ := by
  simp [powerSyndrome]

/-- Two words have the same first `ϱ` syndrome entries iff they differ by a codeword. -/
private theorem powerSyndrome_eq_iff_sub_mem {α : ι → E} {y z : ι → ZMod p} {ϱ : ℕ} :
    (∀ ℓ < ϱ, powerSyndrome α y ℓ = powerSyndrome α z ℓ) ↔
      y - z ∈ alternantCode (ZMod p) α 1 (ϱ + 1) := by
  rw [mem_alternantCode_one_iff]
  refine forall₂_congr fun ℓ _ => ?_
  rw [← sub_eq_zero, powerSyndrome, powerSyndrome, ← sum_sub_distrib]
  refine Eq.congr_left (sum_congr rfl fun j _ => ?_)
  rw [Pi.sub_apply, map_sub, sub_mul]

private theorem coeff_locatorRatio_eq_iff {α : ι → E} {m : ι → ℤ} {S : ℕ → E} {ϱ : ℕ}
    (hϱ : ϱ ≤ p) :
    (∀ i < ϱ, newtonCoeff S i = PowerSeries.coeff i (locatorRatio α m)) ↔
      ∀ ℓ, 0 < ℓ → ℓ < ϱ → S ℓ = ∑ j, (m j : E) * α j ^ ℓ := by
  have h1 := isNewtonPair_newtonCoeff S (fun i hi0 hi =>
    natCast_ne_zero_of_lt (E := E) (p := p) hi0 (hi.trans_le hϱ))
  have h2 := isNewtonPair_locatorRatio α m ϱ
  constructor
  · intro h ℓ hℓ0 hℓ
    exact h1.powerSum_eq_of_eq h2 (newtonCoeff_zero S) h ℓ hℓ0 hℓ
  · intro h
    exact h1.eq_of_eq h2 (by rw [newtonCoeff_zero, coeff_zero_locatorRatio]) h
      fun i hi0 hi => mul_right_injective₀ (natCast_ne_zero_of_lt (p := p) hi0 (hi.trans_le hϱ))

private theorem X_pow_dvd_iff_syndrome {α : ι → E} {m : ι → ℤ} {S : ℕ → E} {ϱ : ℕ}
    (hϱ : ϱ ≤ p) :
    X ^ ϱ ∣ posLocator α (-m) * leeKeyPolynomial S ϱ - posLocator α m ↔
      ∀ ℓ, 0 < ℓ → ℓ < ϱ → S ℓ = ∑ j, (m j : E) * α j ^ ℓ := by
  rw [X_pow_dvd_posLocator_iff, ← coeff_locatorRatio_eq_iff hϱ]
  refine forall₂_congr fun i hi => ?_
  rw [coeff_leeKeyPolynomial, ite_eq_left hi]

private theorem natDegree_sub_natDegree {α : ι → E} (h0 : ∀ j, α j ≠ 0) (m : ι → ℤ) :
    ((posLocator α m).natDegree : ℤ) - (posLocator α (-m)).natDegree = ∑ j, m j := by
  rw [natDegree_posLocator h0, natDegree_posLocator h0]
  push_cast
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [Pi.neg_apply]; omega

/-- **The key equation of Lee-metric decoding** [Roth2006], (10.7)–(10.10), pp. 307–308. Let `e`
be a word over `ZMod p` with least absolute representatives `m`. The locators `Λ` and `V` of the
positive and the negative entries of `m` are coprime, their degrees add up to the Lee weight of
`e`, they satisfy `V Ψ ≡ Λ` modulo `X ^ ϱ`, and `deg Λ - deg V` is the syndrome entry `S_0` modulo
`p`. The polynomial `Ψ` is computed from the syndrome of any word `y` that differs from `e` by a
codeword. -/
theorem key_equation {α : ι → E} (hα : Function.Injective α) (h0 : ∀ j, α j ≠ 0) {ϱ : ℕ}
    (hϱ : ϱ ≤ p) {y e : ι → ZMod p} (hy : y - e ∈ alternantCode (ZMod p) α 1 (ϱ + 1))
    {Λ V : E[X]} (hΛ : Λ = posLocator α fun j => (e j).valMinAbs)
    (hV : V = posLocator α (-fun j => (e j).valMinAbs)) :
    IsCoprime Λ V ∧ Λ.natDegree + V.natDegree = leeNorm e ∧
      X ^ ϱ ∣ V * leeKeyPolynomial (powerSyndrome α y) ϱ - Λ ∧
      (((Λ.natDegree : ℤ) - V.natDegree : ℤ) : ZMod p) = ∑ j, e j := by
  subst hΛ hV
  refine ⟨isCoprime_posLocator_neg hα _, ?_, ?_, ?_⟩
  · rw [natDegree_posLocator h0, natDegree_posLocator h0, leeNorm_eq_sum_toNat_add]
    rfl
  · rw [X_pow_dvd_iff_syndrome hϱ]
    intro ℓ _ hℓ
    rw [powerSyndrome_eq_iff_sub_mem.2 hy ℓ hℓ, ← powerSyndrome_intCast (p := p)]
    simp
  · rw [natDegree_sub_natDegree h0]
    simp

/-- The multiplicity of `1 - a X` in the ratio `Λ : V`. -/
private noncomputable abbrev ratioMult (Λ V : E[X]) (a : E) : ℤ :=
  (Λ.rootMultiplicity a⁻¹ : ℤ) - V.rootMultiplicity a⁻¹

/-- A solution of the last two parts of the key equation whose multiplicities at the locators add
up to the degrees gives a word with the prescribed syndrome. -/
private theorem syndrome_eq_of_key_equation {α : ι → E} (hα : Function.Injective α)
    (h0 : ∀ j, α j ≠ 0) {ϱ : ℕ} (hϱ0 : 0 < ϱ) (hϱ : ϱ ≤ p) {y : ι → ZMod p} {Λ V : E[X]}
    (hΛ : Λ ≠ 0) (hV : V ≠ 0)
    (hsum : ∑ j, (ratioMult Λ V (α j)).natAbs = Λ.natDegree + V.natDegree)
    (hdvd : X ^ ϱ ∣ V * leeKeyPolynomial (powerSyndrome α y) ϱ - Λ)
    (hdeg : (((Λ.natDegree : ℤ) - V.natDegree : ℤ) : ZMod p) = ∑ j, y j) :
    ∀ ℓ < ϱ, powerSyndrome α y ℓ =
      powerSyndrome α (fun j => (ratioMult Λ V (α j) : ZMod p)) ℓ := by
  set m : ι → ℤ := fun j => ratioMult Λ V (α j) with hm
  have hd1 : posLocator α m ∣ Λ := posLocator_dvd hα h0 fun j => by
    simp only [hm, ratioMult]; omega
  have hd2 : posLocator α (-m) ∣ V := posLocator_dvd hα h0 fun j => by
    simp only [hm, ratioMult, Pi.neg_apply]; omega
  have hsplit : ∑ j, (m j).natAbs =
      (posLocator α m).natDegree + (posLocator α (-m)).natDegree := by
    rw [natDegree_posLocator h0, natDegree_posLocator h0, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [Pi.neg_apply]; omega
  have hle1 := natDegree_le_of_dvd hd1 hΛ
  have hle2 := natDegree_le_of_dvd hd2 hV
  rw [hsplit] at hsum
  have scalar {P Q : E[X]} (hQ : Q ≠ 0) (hPQ : P ∣ Q) (hd : Q.natDegree ≤ P.natDegree) :
      ∃ u : E, Q = C u * P := by
    obtain ⟨R, rfl⟩ := hPQ
    have hP : P ≠ 0 := left_ne_zero_of_mul hQ
    have hR : R ≠ 0 := right_ne_zero_of_mul hQ
    rw [natDegree_mul hP hR] at hd
    refine ⟨R.coeff 0, ?_⟩
    rw [mul_comm, ← eq_C_of_natDegree_eq_zero (by omega)]
  obtain ⟨u, hu⟩ := scalar hΛ hd1 (by omega)
  obtain ⟨v, hv⟩ := scalar hV hd2 (by omega)
  have hu0 : u ≠ 0 := by rintro rfl; exact hΛ (by rw [hu, C_0, zero_mul])
  have huv : v = u := by
    have h := X_pow_dvd_iff.1 hdvd 0 hϱ0
    rw [hu, hv, coeff_sub, mul_coeff_zero, mul_coeff_zero, mul_coeff_zero, coeff_C_zero,
      coeff_C_zero, coeff_zero_posLocator, coeff_zero_posLocator, coeff_leeKeyPolynomial,
      ite_eq_left hϱ0, newtonCoeff_zero, mul_one, mul_one, mul_one] at h
    exact sub_eq_zero.1 h
  rw [hu, hv, huv, mul_assoc, ← mul_sub, (isUnit_C.2 hu0.isUnit).dvd_mul_left,
    X_pow_dvd_iff_syndrome hϱ] at hdvd
  intro ℓ hℓ
  rw [powerSyndrome_intCast]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ0
  · have h : ((∑ j, m j : ℤ) : ZMod p) = ∑ j, y j := by
      rw [← hdeg, ← natDegree_sub_natDegree h0]
      congr 2 <;> norm_cast <;> omega
    have h' := congrArg (algebraMap (ZMod p) E) h
    have h0y : powerSyndrome α y 0 = algebraMap (ZMod p) E (∑ j, y j) := by simp [powerSyndrome]
    rw [h0y, ← h']
    simp only [pow_zero, mul_one, Int.cast_sum, map_sum, map_intCast, hm]
  · exact hdvd ℓ hℓ0 hℓ

/-! ### The decoder for alternant codes -/

open PolynomialEuclid

/-- The rows of Euclid's algorithm for `X ^ ϱ` and `Ψ`, where `Ψ` is computed from the syndrome
of the received word. Index `h` is the source index. -/
private noncomputable abbrev leeRow (α : ι → E) (ϱ : ℕ) (y : ι → ZMod p) (h : ℕ) : Row E :=
  row (X ^ ϱ) (leeKeyPolynomial (powerSyndrome α y) ϱ) (h + 1)

/-- The stopping rule (10.13) of [Roth2006], p. 311, for a row with remainder `r` and coefficient
`t`: the sum of the degrees is less than `ϱ`, and their difference is the representative of the
syndrome entry `S_0` in `[0, p)` or that minus `p`. A zero remainder never satisfies it. -/
private def LeeStop (S₀ : ZMod p) (ϱ : ℕ) (r t : E[X]) : Prop :=
  r ≠ 0 ∧ r.natDegree + t.natDegree < ϱ ∧
    ((r.natDegree : ℤ) - t.natDegree = S₀.val ∨ (r.natDegree : ℤ) - t.natDegree = S₀.val - p)

open Classical in
/-- Steps 4(a)–(c) of [Roth2006], Figure 10.2, p. 311: read off the multiplicity `m_j` of
`1 - α_j X` in the ratio `Λ : V`, and return the word `m_j · 1` if the absolute values of the
multiplicities add up to `deg Λ + deg V`. -/
private noncomputable def leeCandidate (p : ℕ) (α : ι → E) (Λ V : E[X]) : Option (ι → ZMod p) :=
  if ∑ j, ((Λ.rootMultiplicity (α j)⁻¹ : ℤ) - V.rootMultiplicity (α j)⁻¹).natAbs =
      Λ.natDegree + V.natDegree then
    some fun j => ((Λ.rootMultiplicity (α j)⁻¹ : ℤ) - V.rootMultiplicity (α j)⁻¹ : ℤ)
  else none

open Classical in
/-- All error words found by the algorithm of [Roth2006], Figure 10.2, p. 311, if step 4 is
applied to every row that satisfies the stopping rule. The remainders vanish after at most `ϱ`
steps. -/
noncomputable def leeDecodeList (α : ι → E) (ϱ : ℕ) (y : ι → ZMod p) : List (ι → ZMod p) :=
  (List.range ϱ).filterMap fun h =>
    let R := row (X ^ ϱ) (leeKeyPolynomial (powerSyndrome α y) ϱ) (h + 1)
    if LeeStop (∑ j, y j) ϱ R.r R.t then leeCandidate p α R.r R.t else none

/-- **The Lee-metric decoder** of [Roth2006], Figure 10.2, p. 311, with the change on p. 314: the
error word from the first row that satisfies the stopping rule and passes step 4(c), or `none` if
there is no such row. -/
noncomputable def leeDecode (α : ι → E) (ϱ : ℕ) (y : ι → ZMod p) : Option (ι → ZMod p) :=
  (leeDecodeList α ϱ y).head?

private theorem row_t_ne_zero {a b : E[X]} (hab : b.degree < a.degree) {h : ℕ}
    (hr : (row a b (h + 1)).r ≠ 0) : (row a b (h + 1)).t ≠ 0 := by
  have hprev : (row a b h).r ≠ 0 := fun h0 => hr <| by
    have := antitone_degree hab (Nat.le_succ h)
    simpa [h0] using this
  exact ne_zero_of_degree_gt (degree_identity hab hprev).2

private theorem val_cases {ϱ : ℕ} (hϱ : ϱ ≤ p) {d : ℤ} {s : ZMod p} (hd : |d| < ϱ)
    (h : (d : ZMod p) = s) : d = s.val ∨ d = s.val - p := by
  have hs := ZMod.val_lt s
  rw [abs_lt] at hd
  have h' : (p : ℤ) ∣ d - s.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [h]
  obtain ⟨k, hk⟩ := h'
  have hk1 : k < 1 := by
    by_contra! hk1
    have := mul_le_mul_of_nonneg_left hk1 (Int.natCast_nonneg p)
    omega
  have hk2 : -2 < k := by
    by_contra! hk2
    have := mul_le_mul_of_nonneg_left hk2 (Int.natCast_nonneg p)
    omega
  obtain rfl | rfl : k = 0 ∨ k = -1 := by omega
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- **The output of the Lee-metric decoder.** For an alternant code with distinct nonzero locators
and redundancy `ϱ ≤ p`, the listed words are exactly the error words of Lee weight less than `ϱ`
that have the syndrome of the received word. -/
theorem mem_leeDecodeList_iff {α : ι → E} (hα : Function.Injective α) (h0 : ∀ j, α j ≠ 0) {ϱ : ℕ}
    (hϱ : ϱ ≤ p) {y e : ι → ZMod p} :
    e ∈ leeDecodeList α ϱ y ↔
      leeNorm e < ϱ ∧ y - e ∈ alternantCode (ZMod p) α 1 (ϱ + 1) := by
  classical
  set Ψ := leeKeyPolynomial (powerSyndrome α y) ϱ with hΨ
  have hab := degree_leeKeyPolynomial_lt (powerSyndrome α y) ϱ
  rw [leeDecodeList, List.mem_filterMap]
  constructor
  · rintro ⟨h, hh, hR⟩
    have hϱ0 : 0 < ϱ := (Nat.zero_le h).trans_lt (List.mem_range.1 hh)
    dsimp only at hR
    rw [Option.ite_none_right_eq_some, leeCandidate, Option.ite_none_right_eq_some,
      Option.some_inj] at hR
    obtain ⟨⟨hr, hsum, hS⟩, hmult, rfl⟩ := hR
    refine ⟨(leeNorm_intCast_le _).trans_lt (hmult.trans_lt hsum), ?_⟩
    rw [← powerSyndrome_eq_iff_sub_mem]
    refine syndrome_eq_of_key_equation hα h0 hϱ0 hϱ hr (row_t_ne_zero hab hr) hmult ?_ ?_
    · refine ⟨-(row (X ^ ϱ) Ψ (h + 1)).s, ?_⟩
      linear_combination bezout (X ^ ϱ) Ψ (h + 1)
    · rcases hS with hS | hS <;> rw [hS] <;> simp
  · rintro ⟨hw, hy⟩
    obtain ⟨hcop, hdeg, hdvd, hS⟩ := key_equation hα h0 hϱ hy rfl rfl
    set m : ι → ℤ := fun j => (e j).valMinAbs with hm
    have hΛ := posLocator_ne_zero α m
    have hV := posLocator_ne_zero α (-m)
    obtain ⟨h, -, hlt, c, hc, hVc, hΛc⟩ := exists_approximation hab hV hcop.symm (by
      rw [degree_eq_natDegree hΛ, degree_eq_natDegree hV, degree_X_pow]
      exact_mod_cast (by omega : _ < ϱ)) hdvd
    have hsum : ∑ j, y j = ∑ j, e j := by
      have h := powerSyndrome_eq_iff_sub_mem.2 hy 0 (by omega)
      simp only [powerSyndrome, pow_zero, mul_one, ← map_sum] at h
      exact (algebraMap (ZMod p) E).injective h
    have hr0 : (row (X ^ ϱ) Ψ (h + 1)).r ≠ 0 := by
      rintro h; rw [h, mul_zero] at hΛc; exact hΛ hΛc
    have hdr : (row (X ^ ϱ) Ψ (h + 1)).r.natDegree = (posLocator α m).natDegree := by
      rw [hΛc, natDegree_C_mul hc]
    have hdt : (row (X ^ ϱ) Ψ (h + 1)).t.natDegree = (posLocator α (-m)).natDegree := by
      rw [hVc, natDegree_C_mul hc]
    have hmr (a : E) : (row (X ^ ϱ) Ψ (h + 1)).r.rootMultiplicity a =
        (posLocator α m).rootMultiplicity a := by
      rw [hΛc, ← count_roots, ← count_roots, roots_C_mul _ hc]
    have hmt (a : E) : (row (X ^ ϱ) Ψ (h + 1)).t.rootMultiplicity a =
        (posLocator α (-m)).rootMultiplicity a := by
      rw [hVc, ← count_roots, ← count_roots, roots_C_mul _ hc]
    have hmm (j : ι) : ((m j).toNat : ℤ) - ((-m) j).toNat = m j := by
      rw [Pi.neg_apply]; omega
    refine ⟨h, List.mem_range.2 ?_, ?_⟩
    · have := degree_drop hab hr0
      rw [natDegree_X_pow] at this
      omega
    · simp only [← hΨ]
      rw [ite_eq_left, leeCandidate, ite_eq_left]
      · simp only [hmr, hmt, rootMultiplicity_posLocator hα h0, hmm]
        simp [hm]
      · simp only [hmr, hmt, rootMultiplicity_posLocator hα h0, hmm, hdr, hdt]
        exact hdeg.symm
      · refine ⟨hr0, by omega, ?_⟩
        rw [hdr, hdt, hsum]
        refine val_cases hϱ ?_ hS
        rw [abs_lt]
        omega

/-- The differences of the degrees that satisfy the stopping rule, over the rows in order. -/
private theorem length_leeDecodeList_le {α : ι → E} {ϱ : ℕ} {y : ι → ZMod p} (T : Finset ℤ)
    (hT : ∀ r t : E[X], LeeStop (∑ j, y j) ϱ r t → (r.natDegree : ℤ) - t.natDegree ∈ T) :
    (leeDecodeList α ϱ y).length ≤ #T := by
  classical
  have hab := degree_leeKeyPolynomial_lt (powerSyndrome α y) ϱ
  set D : ℕ → ℤ := fun h =>
    ((leeRow α ϱ y h).r.natDegree : ℤ) - (leeRow α ϱ y h).t.natDegree with hD
  set P : ℕ → Prop := fun h => LeeStop (∑ j, y j) ϱ (leeRow α ϱ y h).r (leeRow α ϱ y h).t with hP
  -- the difference of the degrees strictly decreases while the remainder is nonzero
  have hstep (h : ℕ) (h1 : (leeRow α ϱ y (h + 1)).r ≠ 0) :
      (leeRow α ϱ y h).r ≠ 0 ∧ D (h + 1) < D h := by
    have h2 : (leeRow α ϱ y h).r ≠ 0 := fun h0 => h1 <| by
      have := antitone_degree hab (Nat.le_succ (h + 1))
      simpa [h0] using this
    have := degree_add_degree_lt hab h2
    rw [degree_eq_natDegree h1, degree_eq_natDegree h2, degree_eq_natDegree (row_t_ne_zero hab h1),
      degree_eq_natDegree (row_t_ne_zero hab h2)] at this
    norm_cast at this
    refine ⟨h2, ?_⟩
    simp only [hD, leeRow] at this ⊢
    omega
  have hanti (h k : ℕ) (h1 : (leeRow α ϱ y (h + k + 1)).r ≠ 0) : D (h + k + 1) < D h := by
    induction k with
    | zero => exact (hstep h h1).2
    | succ k ih => exact (hstep _ h1).2.trans (ih (hstep _ h1).1)
  have hlen : (leeDecodeList α ϱ y).length ≤ #{h ∈ Finset.range ϱ | P h} := by
    rw [leeDecodeList, List.length_filterMap_eq_countP]
    refine (List.countP_mono_left (q := fun h => decide (P h)) fun h _ hh => ?_).trans_eq ?_
    · by_contra hcon
      simp only [hP, decide_eq_true_eq] at hcon
      simp [hcon] at hh
    · rw [List.countP_eq_length_filter]
      rfl
  refine hlen.trans (card_le_card_of_injOn D (fun h hh => hT _ _ (mem_filter.1 hh).2) ?_)
  intro h hh k hk hhk
  have hh' := (mem_filter.1 hh).2.1
  have hk' := (mem_filter.1 hk).2.1
  rcases lt_trichotomy h k with hlt | heq | hlt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    exact absurd hhk (hanti h d hk').ne'
  · exact heq
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    exact absurd hhk (hanti k d hh').ne

/-- **List size two** [Roth2006], p. 311: at most two rows satisfy the stopping rule, so the list
has at most two words. With `mem_leeDecodeList_iff` this says that for `ϱ ≤ p` the algorithm is a
list-2 decoder for errors of Lee weight less than `ϱ`. -/
theorem length_leeDecodeList_le_two (α : ι → E) (ϱ : ℕ) (y : ι → ZMod p) :
    (leeDecodeList α ϱ y).length ≤ 2 :=
  (length_leeDecodeList_le {((∑ j, y j).val : ℤ), ((∑ j, y j).val : ℤ) - p} fun r t h => by
    simpa using h.2.2).trans card_le_two

/-- For `ϱ ≤ (p + 1) / 2` at most one row satisfies the stopping rule, [Roth2006], p. 311. -/
theorem length_leeDecodeList_le_one (α : ι → E) {ϱ : ℕ} (hϱ : 2 * ϱ ≤ p + 1)
    (y : ι → ZMod p) : (leeDecodeList α ϱ y).length ≤ 1 := by
  have hp := ZMod.val_lt (∑ j, y j)
  by_cases hs : (∑ j, y j).val < ϱ
  · refine (length_leeDecodeList_le {((∑ j, y j).val : ℤ)} fun r t h => ?_).trans_eq
      (card_singleton _)
    obtain ⟨-, h1, h2 | h2⟩ := h
    · simpa using h2
    · omega
  · refine (length_leeDecodeList_le {((∑ j, y j).val : ℤ) - p} fun r t h => ?_).trans_eq
      (card_singleton _)
    obtain ⟨-, h1, h2 | h2⟩ := h
    · omega
    · simpa using h2

/-- **Decoding alternant codes in the Lee metric** [Roth2006], §10.4, p. 311: if the redundancy
satisfies `ϱ ≤ (p + 1) / 2`, the decoder recovers every error word of Lee weight less than `ϱ`. -/
theorem leeDecode_eq_some {α : ι → E} (hα : Function.Injective α) (h0 : ∀ j, α j ≠ 0) {ϱ : ℕ}
    (hϱ : 2 * ϱ ≤ p + 1) {y e : ι → ZMod p} (he : leeNorm e < ϱ)
    (hy : y - e ∈ alternantCode (ZMod p) α 1 (ϱ + 1)) : leeDecode α ϱ y = some e := by
  have hp := (Fact.out : p.Prime).two_le
  have hmem := (mem_leeDecodeList_iff hα h0 (by omega)).2 ⟨he, hy⟩
  have hlen := length_leeDecodeList_le_one α hϱ y
  rw [leeDecode]
  generalize leeDecodeList α ϱ y = l at hmem hlen
  match l with
  | [] => simp at hmem
  | [a] => rw [List.mem_singleton.1 hmem]; rfl
  | _ :: _ :: _ => simp at hlen

/-- **Detection in the Lee metric** [Roth2006], §10.4, p. 311: if `ϱ ≤ p / 2`, the decoder reports
every error word of Lee weight exactly `ϱ`. -/
theorem leeDecode_eq_none {α : ι → E} (hα : Function.Injective α) (h0 : ∀ j, α j ≠ 0) {ϱ : ℕ}
    (hϱ : 2 * ϱ ≤ p) {y e : ι → ZMod p} (he : leeNorm e = ϱ)
    (hy : y - e ∈ alternantCode (ZMod p) α 1 (ϱ + 1)) : leeDecode α ϱ y = none := by
  rw [leeDecode, List.head?_eq_none_iff, List.eq_nil_iff_forall_not_mem]
  intro e' he'
  obtain ⟨hw, hy'⟩ := (mem_leeDecodeList_iff hα h0 (by omega)).1 he'
  have hmem := sub_mem hy' hy
  rw [sub_sub_sub_cancel_left] at hmem
  have hne : e - e' ≠ 0 := sub_ne_zero.2 fun h => by rw [← h] at hw; omega
  have h := (le_minLeeDist_iff_leeNorm _).1 (two_mul_le_minLeeDist_alternantCode hα hϱ) _
    hmem hne
  rw [Nat.cast_le] at h
  have := leeNorm_add_le e (-e')
  rw [leeNorm_neg, ← sub_eq_add_neg] at this
  omega

/-! ### Normalized GRS codes over the prime field -/

section PrimeField

variable {α : ι → ZMod p}

private theorem sum_rootMultiplicity_inv {P : (ZMod p)[X]} (hP : P.Splits) (h0 : P.eval 0 ≠ 0) :
    ∑ u : (ZMod p)ˣ, P.rootMultiplicity (u : ZMod p)⁻¹ = P.natDegree := by
  classical
  have hP0 : P ≠ 0 := by rintro rfl; simp at h0
  rw [hP.natDegree_eq_card_roots, ← Multiset.sum_count_eq_card (s := univ) fun a _ => mem_univ a]
  refine Fintype.sum_of_injective (fun u : (ZMod p)ˣ => (u : ZMod p)⁻¹)
    (fun u v h => Units.ext (inv_injective h)) _ _ (fun a ha => ?_) fun u => (count_roots P).symm
  rw [count_roots]
  refine rootMultiplicity_eq_zero fun hr => ha ?_
  have ha0 : a ≠ 0 := by rintro rfl; exact h0 hr
  exact ⟨(Units.mk0 a ha0)⁻¹, by simp⟩

private theorem natAbs_ratioMult {Λ V : (ZMod p)[X]} (h : IsCoprime Λ V) (a : ZMod p) :
    (ratioMult Λ V a).natAbs = Λ.rootMultiplicity a⁻¹ + V.rootMultiplicity a⁻¹ := by
  have hz : Λ.rootMultiplicity a⁻¹ = 0 ∨ V.rootMultiplicity a⁻¹ = 0 := by
    by_contra! hcon
    have h1 : Λ.eval a⁻¹ = 0 := by
      by_contra h1; exact hcon.1 (rootMultiplicity_eq_zero h1)
    have h2 : V.eval a⁻¹ = 0 := by
      by_contra h2; exact hcon.2 (rootMultiplicity_eq_zero h2)
    obtain ⟨A, B, hAB⟩ := h
    have := congrArg (eval a⁻¹) hAB
    simp [h1, h2] at this
  unfold ratioMult
  omega

/-- **The key equation determines the error word of a GRS code** [Roth2006], Proposition 10.8,
p. 312. Let `e` have Lee weight less than `ϱ ≤ p` and let `y` differ from `e` by a codeword of the
normalized GRS code over `ZMod p`. If coprime polynomials `Λ` and `V` have all their roots in
`ZMod p` and satisfy the key equation for `y`, then `e_j` is the residue of the multiplicity of
`1 - α_j X` in the ratio `Λ : V`. That multiplicity need not be the least representative. -/
theorem eq_rootMultiplicity_of_key_equation (hα : Function.Injective α) (h0 : ∀ j, α j ≠ 0) {ϱ : ℕ}
    (hϱ : ϱ ≤ p) {y e : ι → ZMod p} (he : leeNorm e < ϱ)
    (hy : y - e ∈ alternantCode (ZMod p) α 1 (ϱ + 1)) {Λ V : (ZMod p)[X]} (hΛ : Λ.Splits)
    (hV : V.Splits) (hcop : IsCoprime Λ V) (hlt : Λ.natDegree + V.natDegree < ϱ)
    (hdvd : X ^ ϱ ∣ V * leeKeyPolynomial (powerSyndrome α y) ϱ - Λ)
    (hdeg : (((Λ.natDegree : ℤ) - V.natDegree : ℤ) : ZMod p) = ∑ j, y j) (j : ι) :
    e j = (((Λ.rootMultiplicity (α j)⁻¹ : ℤ) - V.rootMultiplicity (α j)⁻¹ : ℤ) : ZMod p) := by
  classical
  have hϱ0 : 0 < ϱ := by omega
  -- neither polynomial vanishes at zero
  have hev : V.eval 0 = Λ.eval 0 := by
    have h := X_pow_dvd_iff.1 hdvd 0 hϱ0
    rw [coeff_sub, mul_coeff_zero, coeff_leeKeyPolynomial, ite_eq_left hϱ0, newtonCoeff_zero,
      mul_one, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero] at h
    exact sub_eq_zero.1 h
  have hΛ0 : Λ.eval 0 ≠ 0 := fun h => by
    obtain ⟨A, B, hAB⟩ := hcop
    have := congrArg (eval 0) hAB
    simp [hev, h] at this
  have hV0 : V.eval 0 ≠ 0 := hev ▸ hΛ0
  -- extend all words by zero to the locators `(ZMod p)ˣ`
  let φ : ι → (ZMod p)ˣ := fun j => Units.mk0 (α j) (h0 j)
  have hφ : Function.Injective φ := fun i j h => hα (congrArg Units.val h)
  let ext : (ι → ZMod p) → (ZMod p)ˣ → ZMod p := fun z => Function.extend φ z 0
  have hext (z : ι → ZMod p) (i : ι) : ext z (φ i) = z i := hφ.extend_apply _ _ _
  have hext0 (z : ι → ZMod p) (u : (ZMod p)ˣ) (hu : u ∉ Set.range φ) : ext z u = 0 :=
    Function.extend_apply' _ _ _ hu
  have hsyn (z : ι → ZMod p) : powerSyndrome (Units.val : (ZMod p)ˣ → ZMod p) (ext z) =
      powerSyndrome α z := funext fun ℓ =>
    (Fintype.sum_of_injective φ hφ _ _ (fun u hu => by rw [hext0 z u hu, map_zero, zero_mul])
      fun i => by rw [hext]; rfl).symm
  have hsum : ∑ u, ext y u = ∑ i, y i :=
    (Fintype.sum_of_injective φ hφ _ _ (hext0 y) fun i => (hext y i).symm).symm
  have hnorm : leeNorm (ext e) = leeNorm e :=
    (Fintype.sum_of_injective φ hφ _ _ (fun u hu => by simp [hext0 e u hu])
      fun i => by rw [hext]).symm
  have hmult : ∑ u : (ZMod p)ˣ, (ratioMult Λ V (u : ZMod p)).natAbs =
      Λ.natDegree + V.natDegree := by
    rw [← sum_rootMultiplicity_inv hΛ hΛ0, ← sum_rootMultiplicity_inv hV hV0, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => natAbs_ratioMult hcop _
  have hinj : Function.Injective (Units.val : (ZMod p)ˣ → ZMod p) := fun _ _ => Units.ext
  have hsame := syndrome_eq_of_key_equation hinj (fun u => u.ne_zero) hϱ0 hϱ (y := ext y)
    (by rintro rfl; simp at hΛ0) (by rintro rfl; simp at hV0) hmult (by rwa [hsyn])
    (by rwa [hsum])
  set w : (ZMod p)ˣ → ZMod p := fun u => (ratioMult Λ V (u : ZMod p) : ZMod p) with hw
  have hcode : ext e - w ∈
      parityCheckCode (grsParityCheck (Units.val : (ZMod p)ˣ → ZMod p) 1 ϱ) := by
    rw [mem_parityCheckCode_grsParityCheck]
    intro ℓ hℓ
    have h := powerSyndrome_eq_iff_sub_mem.2 hy ℓ hℓ
    rw [← hsyn, ← hsyn, hsame ℓ hℓ] at h
    have h' := sub_eq_zero.2 h.symm
    rw [powerSyndrome, powerSyndrome, ← sum_sub_distrib] at h'
    rw [← h']
    refine sum_congr rfl fun u _ => ?_
    simp [sub_mul]
  have hzero : ext e - w = 0 := by
    by_contra hne
    have h1 := (le_minLeeDist_iff_leeNorm _).1
      (two_mul_le_minLeeDist_grs hinj (fun u => u.ne_zero) ϱ) _ hcode hne
    rw [Nat.cast_le, sub_eq_add_neg] at h1
    have h2 := leeNorm_add_le (ext e) (-w)
    rw [leeNorm_neg, hnorm] at h2
    have h3 : leeNorm w ≤ _ := leeNorm_intCast_le fun u : (ZMod p)ˣ => ratioMult Λ V (u : ZMod p)
    omega
  have := congrFun (sub_eq_zero.1 hzero) (φ j)
  rwa [hext] at this

/-- **Decoding GRS codes over a prime field in the Lee metric** [Roth2006], §10.5, p. 314: for a
normalized GRS code over `ZMod p` of redundancy `ϱ ≤ p`, the decoder recovers every error word of
Lee weight less than `ϱ`. Every row that passes the stopping rule and the test
of the multiplicities gives the same word. -/
theorem leeDecode_grs_eq_some (hα : Function.Injective α) (h0 : ∀ j, α j ≠ 0) {ϱ : ℕ} (hϱ : ϱ ≤ p)
    {y e : ι → ZMod p} (he : leeNorm e < ϱ) (hy : y - e ∈ alternantCode (ZMod p) α 1 (ϱ + 1)) :
    leeDecode α ϱ y = some e := by
  have hmem := (mem_leeDecodeList_iff hα h0 hϱ).2 ⟨he, hy⟩
  have huniq : ∀ e' ∈ leeDecodeList α ϱ y, e' = e := fun e' he' => by
    obtain ⟨hw, hy'⟩ := (mem_leeDecodeList_iff hα h0 hϱ).1 he'
    have hsub := sub_mem hy hy'
    rw [sub_sub_sub_cancel_left] at hsub
    by_contra hne
    have hcode : e' - e ∈ parityCheckCode (grsParityCheck α 1 ϱ) := by
      rw [mem_parityCheckCode_grsParityCheck]
      intro ℓ hℓ
      simpa using mem_alternantCode_one_iff.1 hsub ℓ hℓ
    have h1 := (le_minLeeDist_iff_leeNorm _).1 (two_mul_le_minLeeDist_grs hα h0 ϱ) _ hcode
      (sub_ne_zero.2 hne)
    rw [Nat.cast_le, sub_eq_add_neg] at h1
    have h2 := leeNorm_add_le e' (-e)
    rw [leeNorm_neg] at h2
    omega
  rw [leeDecode]
  generalize leeDecodeList α ϱ y = l at hmem huniq
  cases l with
  | nil => simp at hmem
  | cons a l => rw [List.head?_cons, huniq a List.mem_cons_self]

end PrimeField

/-! ### Berlekamp codes -/

section Berlekamp

open Classical in
/-- **The decoder for Berlekamp codes** [Roth2006], Figure 10.3, p. 317. Euclid's algorithm runs on
`X ^ (2 τ + 1)` and the key polynomial of the doubled word `(y, -y)` up to the first remainder `Λ`
of degree at most `τ`. If the degrees of `Λ` and of the previous remainder add up to `2 τ + 1` and
the multiplicities of the roots `± β_j⁻¹` of `Λ` add up to its degree, these multiplicities with
the sign of the root form the error word. The coefficients of the algorithm are not used. -/
noncomputable def berlekampDecode (β : ι → E) (τ : ℕ) (y : ι → ZMod p) :
    Option (ι → ZMod p) :=
  let r := fun h => (row (X ^ (2 * τ + 1)) (leeKeyPolynomial
    (powerSyndrome (Sum.elim β (-β)) (Sum.elim y (-y))) (2 * τ + 1)) h).r
  if H : ∃ h, (r (h + 1)).natDegree ≤ τ then
    let h := Nat.find H
    let μ : ι → ℤ := fun j =>
      ((r (h + 1)).rootMultiplicity (β j)⁻¹ : ℤ) - (r (h + 1)).rootMultiplicity (-β j)⁻¹
    if (r (h + 1)).natDegree + (r h).natDegree = 2 * τ + 1 ∧
        ∑ j, (μ j).natAbs = (r (h + 1)).natDegree then
      some fun j => (μ j : ZMod p)
    else none
  else none

/-- **Decoding Berlekamp codes** [Roth2006], §10.6, pp. 314–317: if the locators are distinct,
nonzero and have nonzero pairwise sums, and if `2 τ < p`, the decoder recovers every error word of
Lee weight at most `τ`. For `p = 2` the hypothesis leaves only `τ = 0`. -/
theorem berlekampDecode_eq_some {β : ι → E} (hβ : Function.Injective β) (h0 : ∀ j, β j ≠ 0)
    (hneg : ∀ i j, i ≠ j → β i + β j ≠ 0) {τ : ℕ} (hτ : 2 * τ < p) {y e : ι → ZMod p}
    (he : leeNorm e ≤ τ) (hy : y - e ∈ berlekampCode p β τ) :
    berlekampDecode β τ y = some e := by
  classical
  rcases Nat.eq_zero_or_pos τ with rfl | hτ0
  · obtain rfl : e = 0 := leeNorm_eq_zero.1 (by omega)
    have hΨ (S : ℕ → E) : leeKeyPolynomial S 1 = 1 := by simp [leeKeyPolynomial]
    have H : ∃ h, (row (X : E[X]) 1 (h + 1)).r.natDegree ≤ 0 := ⟨0, by simp [row]⟩
    have hfind : Nat.find H = 0 := (Nat.find_eq_zero H).2 (by simp [row])
    have hroot (a : E) : (1 : E[X]).rootMultiplicity a = 0 := by rw [← C_1, rootMultiplicity_C]
    rw [berlekampDecode]
    simp only [mul_zero, zero_add, pow_one, hΨ]
    rw [dite_eq_left H]
    simp only [hfind]
    simp [row, hroot, funext_iff]
  have hp : p ≠ 2 := by omega
  set ϱ := 2 * τ + 1 with hϱ
  set γ : ι ⊕ ι → E := Sum.elim β (-β) with hγ
  have hγi : Function.Injective γ := injective_sumElim_neg hp hβ h0 hneg
  have hγ0 (i : ι ⊕ ι) : γ i ≠ 0 := by
    rcases i with j | j
    · exact h0 j
    · exact neg_ne_zero.2 (h0 j)
  set y₂ : ι ⊕ ι → ZMod p := Sum.elim y (-y) with hy₂d
  set e₂ : ι ⊕ ι → ZMod p := Sum.elim e (-e)
  have hy₂ : y₂ - e₂ ∈ alternantCode (ZMod p) γ 1 (ϱ + 1) := by
    rw [mem_alternantCode_one_iff]
    intro ℓ hℓ
    rw [Fintype.sum_sum_type]
    simp only [hγ, y₂, e₂, Pi.sub_apply, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
    rcases Nat.even_or_odd' ℓ with ⟨u, rfl | rfl⟩
    · rw [← sum_add_distrib]
      refine sum_eq_zero fun j _ => ?_
      rw [(even_two_mul u).neg_pow, neg_sub_neg, ← add_mul, ← map_add]
      simp
    · have h := mem_berlekampCode_iff.1 hy u (by omega)
      simp only [Pi.sub_apply] at h
      rw [h, zero_add, ← h]
      refine sum_congr rfl fun j _ => ?_
      rw [(odd_two_mul_add_one u).neg_pow, neg_sub_neg, ← neg_sub (y j), map_neg, neg_mul_neg]
  have hw : leeNorm e₂ = 2 * leeNorm e := by
    rw [leeNorm, Fintype.sum_sum_type, two_mul]
    simp only [e₂, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
    exact congrArg (leeNorm e + ·) (leeNorm_neg e)
  set Ψ := leeKeyPolynomial (powerSyndrome γ y₂) ϱ with hΨ
  have hab : Ψ.degree < (X ^ ϱ : E[X]).degree := degree_leeKeyPolynomial_lt (powerSyndrome γ y₂) ϱ
  obtain ⟨hcop, hdeg, hdvd, -⟩ := key_equation hγi hγ0 (by omega) hy₂ rfl rfl
  set m : ι ⊕ ι → ℤ := fun i => (e₂ i).valMinAbs with hm
  have hΛ := posLocator_ne_zero γ m
  have hV := posLocator_ne_zero γ (-m)
  -- both locators have degree equal to the weight of the error word
  have hminus (j : ι) : ((-e j).valMinAbs).toNat = (-(e j).valMinAbs).toNat := by
    have hodd : ¬ 2 ∣ p := fun h =>
      hp ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).1 h).symm
    rw [ZMod.valMinAbs_neg_of_ne_half]
    intro h
    exact hodd ⟨_, h.symm⟩
  have hdΛ : (posLocator γ m).natDegree = leeNorm e := by
    rw [natDegree_posLocator hγ0, Fintype.sum_sum_type, leeNorm_eq_sum_toNat_add]
    simp only [hm, e₂, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, hminus]
  have hdV : (posLocator γ (-m)).natDegree = leeNorm e := by omega
  obtain ⟨h, -, hlt, c, hc, hVc, hΛc⟩ := exists_approximation hab hV hcop.symm (by
    rw [degree_eq_natDegree hΛ, degree_eq_natDegree hV, degree_X_pow]
    exact_mod_cast (by omega : _ < ϱ)) hdvd
  have hr0 : (row (X ^ ϱ) Ψ (h + 1)).r ≠ 0 := by
    rintro h; rw [h, mul_zero] at hΛc; exact hΛ hΛc
  have hdr : (row (X ^ ϱ) Ψ (h + 1)).r.natDegree = leeNorm e := by
    rw [← hdΛ, hΛc, natDegree_C_mul hc]
  have hdt : (row (X ^ ϱ) Ψ (h + 1)).t.natDegree = leeNorm e := by
    rw [← hdV, hVc, natDegree_C_mul hc]
  have hprev : (row (X ^ ϱ) Ψ h).r ≠ 0 := fun h0 => hr0 <| by
    have := antitone_degree hab (Nat.le_succ h)
    simpa [h0] using this
  have hdp : (row (X ^ ϱ) Ψ h).r.natDegree = ϱ - leeNorm e := by
    have hid := (degree_identity hab hprev).1
    rw [degree_eq_natDegree hprev, degree_eq_natDegree (row_t_ne_zero hab hr0), degree_X_pow,
      hdt] at hid
    have : leeNorm e + (row (X ^ ϱ) Ψ h).r.natDegree = ϱ := by exact_mod_cast hid
    omega
  have H : ∃ h, (row (X ^ ϱ) Ψ (h + 1)).r.natDegree ≤ τ := ⟨h, by omega⟩
  have hfind : Nat.find H = h := by
    refine (Nat.find_eq_iff H).2 ⟨by omega, fun k hk hle => ?_⟩
    have := natDegree_le_natDegree (antitone_degree hab (show k + 1 ≤ h by omega))
    omega
  have hmr (i : ι ⊕ ι) : (row (X ^ ϱ) Ψ (h + 1)).r.rootMultiplicity (γ i)⁻¹ = (m i).toNat := by
    rw [← rootMultiplicity_posLocator hγi hγ0, hΛc, ← count_roots, ← count_roots, roots_C_mul _ hc]
  have hμ (j : ι) : ((row (X ^ ϱ) Ψ (h + 1)).r.rootMultiplicity (β j)⁻¹ : ℤ) -
      (row (X ^ ϱ) Ψ (h + 1)).r.rootMultiplicity (-β j)⁻¹ = (e j).valMinAbs := by
    have h1 := hmr (Sum.inl j)
    have h2 := hmr (Sum.inr j)
    simp only [hγ, hm, e₂, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, hminus] at h1 h2
    rw [h1, h2]
    omega
  rw [berlekampDecode]
  simp only [← hϱ, ← hγ, ← hy₂d, ← hΨ]
  rw [dite_eq_left H]
  simp only [hfind, hμ]
  rw [ite_eq_left ⟨by omega, hdr.symm⟩]
  simp

end Berlekamp

end Cslib.Code
