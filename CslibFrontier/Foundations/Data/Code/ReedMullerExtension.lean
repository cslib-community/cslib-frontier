/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.QDegree
public import CslibFrontier.Foundations.Data.Code.BerlekampWelch
public import CslibFrontier.Foundations.Data.Code.ReedMuller
import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.Code.ReedMullerDual
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.FieldTheory.Finite.TraceCoordinates
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Order.Interval.Finset.Fin

/-!
# Reed–Muller codes inside Reed–Solomon codes over an extension field

Let `K` be an extension of degree `m` of the field `F` with `q` elements, and let `Φ : K ≃ F ^ m`
be an `F`-linear bijection. Composition with `Φ` turns a word on `F ^ m` into a word on `K`. The
*extension degree* `R r` is the largest degree, as a reduced polynomial over `K`, of the image of a
polynomial of total degree at most `r`. So the Reed–Muller code of degree `r` becomes a subcode of
the full-length Reed–Solomon code of dimension `R r + 1`, and a Reed–Solomon decoder decodes it.

Nothing is lost: for `r = s * (q - 1) + t` with `s < m` and `t < q`, the extension degree is
`q ^ m - (q - t) * q ^ (m - s - 1)`, so the Reed–Solomon code has the same distance as the
Reed–Muller code. The upper bound comes from the `q`-degree. Each coordinate of `Φ` has `q`-degree
one, so the image of a polynomial of degree `r` has `q`-degree at most `r`. The lower bound counts
the zeros of one product of linear factors. The exact distance of the
Reed–Muller code of degree at most `m * (q - 1)` follows.

## Main definitions

* `Cslib.Code.pullbackPolynomial`: the reduced polynomial over `K` of `p ∘ Φ`.
* `Cslib.Code.extensionDegree`: the extension degree.
* `Cslib.Code.boxPolynomial`: a polynomial with few nonzeros.
* `Cslib.Code.reedSolomonBasedDecode`: decoding by the Berlekamp–Welch decoder over `K`.

## Main results

* `Cslib.Code.qDegree_pullbackPolynomial_le`: the `q`-degree is at most the total degree.
* `Cslib.Code.extensionDegree_eq`, `Cslib.Code.extensionDegree_eq_mul`: the extension degree.
* `Cslib.Code.minDist_reedMuller_eq`: the exact distance of a Reed–Muller code.
* `Cslib.Code.reedSolomonBasedDecode_eq_some`,
  `Cslib.Code.reedSolomonBasedDecode_eq_some_of_lt_minDist`: correctness of the decoder up to half
  the distance.

## References

* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2025],
  Section 13.3
-/

@[expose] public section

namespace Cslib.Code

open Finset Module Polynomial Cslib.ForMathlib.Polynomial

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {m : ℕ}

/-! ### Pulling a polynomial back to the extension field -/

open Classical in
/-- The polynomial over `K` of degree below `q ^ m` whose value at `u` is `p (Φ u)`. It represents
`p ∘ Φ` modulo `X ^ q ^ m - X`. -/
noncomputable def pullbackPolynomial (Φ : K ≃ₗ[F] (Fin m → F)) (p : MvPolynomial (Fin m) F) :
    K[X] :=
  Lagrange.interpolate univ id fun u => algebraMap F K (MvPolynomial.eval (Φ u) p)

omit [Fintype F] in
@[simp] theorem eval_pullbackPolynomial (Φ : K ≃ₗ[F] (Fin m → F)) (p : MvPolynomial (Fin m) F)
    (u : K) : (pullbackPolynomial Φ p).eval u = algebraMap F K (MvPolynomial.eval (Φ u) p) := by
  classical
  exact Lagrange.eval_interpolate_at_node (v := id) _ (Set.injOn_id _) (mem_univ u)

omit [Fintype F] in
theorem degree_pullbackPolynomial_lt (Φ : K ≃ₗ[F] (Fin m → F)) (p : MvPolynomial (Fin m) F) :
    (pullbackPolynomial Φ p).degree < Fintype.card K := by
  classical
  exact Lagrange.degree_interpolate_lt _ (Set.injOn_id _)

omit [Fintype F] in
theorem natDegree_pullbackPolynomial_lt (Φ : K ≃ₗ[F] (Fin m → F)) (p : MvPolynomial (Fin m) F) :
    (pullbackPolynomial Φ p).natDegree < Fintype.card K := by
  rcases eq_or_ne (pullbackPolynomial Φ p) 0 with h | h
  · rw [h, natDegree_zero]
    exact Fintype.card_pos
  · exact (natDegree_lt_iff_degree_lt h).mpr (degree_pullbackPolynomial_lt Φ p)

/-- A linear bijection `K ≃ F ^ m` fixes the size of `K`. -/
theorem card_eq_pow_of_linearEquiv (Φ : K ≃ₗ[F] (Fin m → F)) :
    Fintype.card K = Fintype.card F ^ m := by
  rw [Fintype.card_congr Φ.toEquiv, Fintype.card_fun, Fintype.card_fin]

omit [Fintype F] in
/-- A polynomial over `K` with the values of `p ∘ Φ` reduces to the pullback. -/
theorem modByMonic_eq_pullbackPolynomial (Φ : K ≃ₗ[F] (Fin m → F)) (p : MvPolynomial (Fin m) F)
    {P : K[X]} (hP : ∀ u, P.eval u = algebraMap F K (MvPolynomial.eval (Φ u) p)) :
    P %ₘ (X ^ Fintype.card K - X) = pullbackPolynomial Φ p := by
  classical
  have hmonic : (X ^ Fintype.card K - X : K[X]).Monic :=
    monic_X_pow_sub (degree_X_le.trans_lt (by exact_mod_cast Fintype.one_lt_card))
  refine Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _) ?_ fun u _ => ?_
  · refine (degree_modByMonic_lt _ hmonic).trans_eq ?_
    rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
    · rfl
    · rw [degree_X]; exact_mod_cast Fintype.one_lt_card
  · have h := congrArg (Polynomial.eval u) (modByMonic_add_div P (X ^ Fintype.card K - X))
    rw [eval_add, eval_mul, eval_sub, eval_pow, eval_X, FiniteField.pow_card, sub_self, zero_mul,
      add_zero, hP] at h
    exact h

/-- The `q`-degree of `p ∘ Φ` is at most the total degree of `p`
[GuruswamiRudraSudan2025, Lemma 13.3.11, p. 286]. -/
theorem qDegree_pullbackPolynomial_le (Φ : K ≃ₗ[F] (Fin m → F)) (p : MvPolynomial (Fin m) F) :
    qDegree (Fintype.card F) (pullbackPolynomial Φ p) ≤ p.totalDegree := by
  obtain ⟨c, -, hc⟩ := exists_linearIndependent_eq_trace F Φ
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · have := card_eq_pow_of_linearEquiv Φ
      have := Fintype.one_lt_card (α := K)
      simp_all
    · exact h
  let P : K[X] := MvPolynomial.aeval (fun i => tracePolynomial F (c i)) p
  have hP : P = ∑ d ∈ p.support, C (algebraMap F K (p.coeff d)) *
      ∏ i, tracePolynomial F (c i) ^ d i := by
    simp only [P, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rfl
  have heval (u : K) : P.eval u = algebraMap F K (MvPolynomial.eval (Φ u) p) := by
    rw [hP, MvPolynomial.eval_eq', map_sum]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_pow, eval_tracePolynomial, ← hc,
      map_mul, map_prod, map_pow]
  rw [← modByMonic_eq_pullbackPolynomial Φ p heval, card_eq_pow_of_linearEquiv Φ]
  refine (qDegree_modByMonic_le Fintype.one_lt_card hm P).trans ?_
  rw [hP]
  refine qDegree_sum_le _ _ fun d hd => (qDegree_C_mul_le _ _ _).trans ?_
  refine (qDegree_prod_le _ _ _).trans (le_trans (sum_le_sum (g := fun i => d i) fun i _ => ?_)
    ((Finsupp.sum_fintype d (fun _ e => e) fun _ => rfl).symm.trans_le
      (MvPolynomial.le_totalDegree hd)))
  refine (qDegree_pow_le _ _ _).trans ((Nat.mul_le_mul_left _ ?_).trans_eq (mul_one _))
  rw [← Nat.card_eq_fintype_card]
  exact qDegree_tracePolynomial_le F (c i)

/-! ### The extension degree -/

variable (F K) in
/-- The *extension degree* of `r` over `K` [GuruswamiRudraSudan2025, Definition 13.3.3, p. 282]: the
largest degree over `K` of `p ∘ Φ`, for polynomials `p` of total degree at most `r` in `m` variables
over `F` and `F`-linear bijections `Φ : K ≃ F ^ m`. -/
noncomputable def extensionDegree (m r : ℕ) : ℕ :=
  sSup {d | ∃ (p : MvPolynomial (Fin m) F) (Φ : K ≃ₗ[F] (Fin m → F)),
    p.totalDegree ≤ r ∧ (pullbackPolynomial Φ p).natDegree = d}

omit [Fintype F] in
/-- The degree of `p ∘ Φ` is at most the extension degree. -/
theorem natDegree_pullbackPolynomial_le_extensionDegree {r : ℕ} (Φ : K ≃ₗ[F] (Fin m → F))
    {p : MvPolynomial (Fin m) F} (hp : p.totalDegree ≤ r) :
    (pullbackPolynomial Φ p).natDegree ≤ extensionDegree F K m r :=
  le_csSup ⟨Fintype.card K, by
    rintro _ ⟨p, Φ, -, rfl⟩
    exact (natDegree_pullbackPolynomial_lt Φ p).le⟩ ⟨p, Φ, hp, rfl⟩

omit [Fintype F] in
/-- A common bound on the degrees of `p ∘ Φ` bounds the extension degree. -/
theorem extensionDegree_le {r n : ℕ} (h : ∀ (Φ : K ≃ₗ[F] (Fin m → F)) (p : MvPolynomial (Fin m) F),
    p.totalDegree ≤ r → (pullbackPolynomial Φ p).natDegree ≤ n) : extensionDegree F K m r ≤ n :=
  csSup_le' fun _ ⟨p, Φ, hp, hd⟩ => hd ▸ h Φ p hp

omit [Fintype F] in
/-- Once a linear bijection exists, some polynomial and bijection attain the extension degree. -/
theorem exists_natDegree_pullbackPolynomial_eq_extensionDegree (r : ℕ)
    (Φ : K ≃ₗ[F] (Fin m → F)) :
    ∃ (p : MvPolynomial (Fin m) F) (Ψ : K ≃ₗ[F] (Fin m → F)),
      p.totalDegree ≤ r ∧ (pullbackPolynomial Ψ p).natDegree = extensionDegree F K m r :=
  Nat.sSup_mem (s := {d | ∃ (p : MvPolynomial (Fin m) F) (Φ : K ≃ₗ[F] (Fin m → F)),
    p.totalDegree ≤ r ∧ (pullbackPolynomial Φ p).natDegree = d}) ⟨_, 0, Φ, by simp, rfl⟩
    ⟨Fintype.card K, by
      rintro _ ⟨p, Φ, -, rfl⟩
      exact (natDegree_pullbackPolynomial_lt Φ p).le⟩

/-- The upper bound of [GuruswamiRudraSudan2025, Lemma 13.3.7, p. 284]. -/
theorem extensionDegree_le_sub {s t : ℕ} (hs : s < m) (ht : t < Fintype.card F) :
    extensionDegree F K m (s * (Fintype.card F - 1) + t) ≤
      Fintype.card F ^ m - (Fintype.card F - t) * Fintype.card F ^ (m - s - 1) :=
  extensionDegree_le fun Φ p hp => natDegree_le_of_qDegree_le Fintype.one_lt_card hs ht
    (card_eq_pow_of_linearEquiv Φ ▸ natDegree_pullbackPolynomial_lt Φ p)
    ((qDegree_pullbackPolynomial_le Φ p).trans hp)

/-! ### Counting zeros -/

section Zeros

variable [DecidableEq F]

/-- A polynomial that is not zero everywhere has at most as many zeros as the degree of its
pullback. -/
theorem pow_le_card_filter_add_natDegree (Φ : K ≃ₗ[F] (Fin m → F)) {p : MvPolynomial (Fin m) F}
    (h : ∃ x, MvPolynomial.eval x p ≠ 0) :
    Fintype.card F ^ m ≤
      #{x | MvPolynomial.eval x p ≠ 0} + (pullbackPolynomial Φ p).natDegree := by
  classical
  have h0 : pullbackPolynomial Φ p ≠ 0 := by
    obtain ⟨x, hx⟩ := h
    intro h0
    have := eval_pullbackPolynomial Φ p (Φ.symm x)
    rw [h0, eval_zero, LinearEquiv.apply_symm_apply] at this
    exact hx ((map_eq_zero _).mp this.symm)
  have hz : #{x | ¬ MvPolynomial.eval x p ≠ 0} ≤ (pullbackPolynomial Φ p).natDegree := by
    rw [← card_map Φ.symm.toEquiv.toEmbedding]
    refine (card_le_card (t := (pullbackPolynomial Φ p).roots.toFinset) fun u hu => ?_).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' _))
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hu
    have hx' := not_not.mp (mem_filter.mp hx).2
    rw [Multiset.mem_toFinset, mem_roots h0, IsRoot]
    simp [hx']
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin m → F)))
    fun x => MvPolynomial.eval x p ≠ 0
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at hsum
  omega

/-- The polynomial `∏ i < j, (X i ^ (q - 1) - 1) * ∏ a ∈ T, (X j - a)` of [GuruswamiRudraSudan2025,
Exercise 13.19, p. 288]. It is nonzero exactly where the coordinates before `j` are zero and
coordinate `j` is outside `T`. -/
noncomputable def boxPolynomial (j : Fin m) (T : Finset F) : MvPolynomial (Fin m) F :=
  (∏ i ∈ Iio j, (MvPolynomial.X i ^ (Fintype.card F - 1) - 1)) *
    ∏ a ∈ T, (MvPolynomial.X j - MvPolynomial.C a)

omit [DecidableEq F] in
theorem totalDegree_boxPolynomial_le (j : Fin m) (T : Finset F) :
    (boxPolynomial j T).totalDegree ≤ j.val * (Fintype.card F - 1) + #T := by
  refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (MvPolynomial.totalDegree_finsetProd _ _).trans
      ((sum_le_card_nsmul _ _ (Fintype.card F - 1) fun i _ => ?_).trans_eq (by simp))
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    simp
  · refine (MvPolynomial.totalDegree_finsetProd _ _).trans
      ((sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_eq (by simp))
    exact (MvPolynomial.totalDegree_sub_C_le _ _).trans (MvPolynomial.totalDegree_X_le j)

omit [DecidableEq F] in
theorem eval_boxPolynomial_ne_zero_iff (j : Fin m) (T : Finset F) (x : Fin m → F) :
    MvPolynomial.eval x (boxPolynomial j T) ≠ 0 ↔ (∀ i < j, x i = 0) ∧ x j ∉ T := by
  have hpow (a : F) : a ^ (Fintype.card F - 1) - 1 ≠ 0 ↔ a = 0 := by
    have hq : Fintype.card F - 1 ≠ 0 := by have := Fintype.one_lt_card (α := F); omega
    rcases eq_or_ne a 0 with rfl | ha
    · simp [hq]
    · simp [FiniteField.pow_card_sub_one_eq_one a ha, ha]
  simp only [boxPolynomial, map_mul, MvPolynomial.eval_prod, map_sub, map_pow,
    MvPolynomial.eval_X, map_one, MvPolynomial.eval_C, mul_ne_zero_iff, prod_ne_zero_iff, mem_Iio,
    hpow, sub_ne_zero]
  exact and_congr_right fun _ => ⟨fun h hx => h _ hx rfl, fun h a ha hxa => h (hxa ▸ ha)⟩

theorem card_filter_eval_boxPolynomial_ne_zero (j : Fin m) (T : Finset F) :
    #{x | MvPolynomial.eval x (boxPolynomial j T) ≠ 0} =
      (Fintype.card F - #T) * Fintype.card F ^ (m - j.val - 1) := by
  have h : ({x | MvPolynomial.eval x (boxPolynomial j T) ≠ 0} : Finset (Fin m → F)) =
      Fintype.piFinset fun i => if i < j then {0} else if i = j then univ \ T else univ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, eval_boxPolynomial_ne_zero_iff,
      Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ i
      split_ifs with hi hi'
      · simpa using h1 i hi
      · simpa [hi'] using h2
      · exact mem_univ _
    · intro h
      refine ⟨fun i hi => by simpa [hi] using h i, by simpa using h j⟩
  rw [h, Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ j)]
  congr 1
  · simp [card_univ_sdiff]
  · rw [show m - j.val - 1 = #(Ioi j) by rw [Fin.card_Ioi]; omega, ← prod_const,
      ← prod_subset (s₁ := Ioi j) (fun i hi => mem_erase.mpr ⟨(mem_Ioi.mp hi).ne', mem_univ i⟩)
        fun i hi hij => by
          have : i < j :=
            lt_of_le_of_ne (not_lt.mp fun h => hij (mem_Ioi.mpr h)) (mem_erase.mp hi).1
          simp [this]]
    refine prod_congr rfl fun i hi => ?_
    have := mem_Ioi.mp hi
    simp [this.not_gt, this.ne', card_univ]

omit [DecidableEq F] in
/-- **The pullback of the box polynomial has large degree, for every linear bijection**
[GuruswamiRudraSudan2025, Exercise 13.19(1), p. 288]. -/
theorem sub_le_natDegree_pullbackPolynomial_boxPolynomial (Φ : K ≃ₗ[F] (Fin m → F)) (j : Fin m)
    {T : Finset F} (hT : #T < Fintype.card F) :
    Fintype.card F ^ m - (Fintype.card F - #T) * Fintype.card F ^ (m - j.val - 1) ≤
      (pullbackPolynomial Φ (boxPolynomial j T)).natDegree := by
  classical
  have hpos : 0 < #{x | MvPolynomial.eval x (boxPolynomial j T) ≠ 0} := by
    rw [card_filter_eval_boxPolynomial_ne_zero]
    exact Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
  obtain ⟨x, hx⟩ := card_pos.mp hpos
  have := pow_le_card_filter_add_natDegree Φ ⟨x, (mem_filter.mp hx).2⟩
  rw [card_filter_eval_boxPolynomial_ne_zero] at this
  omega

end Zeros

/-- **The extension degree** [GuruswamiRudraSudan2025, Lemma 13.3.7, p. 284]: if `K` has degree `m`
over the field `F` with `q` elements, then `R (s * (q - 1) + t) = q ^ m - (q - t) * q ^ (m - s - 1)`
for `s < m` and `t < q`. The source omits the hypothesis `s < m`. Its range `t < q - 1` makes `s`
and `t` unique. -/
theorem extensionDegree_eq (hm : finrank F K = m) {s t : ℕ} (hs : s < m)
    (ht : t < Fintype.card F) :
    extensionDegree F K m (s * (Fintype.card F - 1) + t) =
      Fintype.card F ^ m - (Fintype.card F - t) * Fintype.card F ^ (m - s - 1) := by
  classical
  obtain ⟨Φ⟩ := nonempty_linearEquiv_pi F hm
  obtain ⟨T, -, rfl⟩ := exists_subset_card_eq (s := (univ : Finset F)) (n := t)
    (by rw [card_univ]; exact ht.le)
  exact le_antisymm (extensionDegree_le_sub hs ht)
    ((sub_le_natDegree_pullbackPolynomial_boxPolynomial Φ ⟨s, hs⟩ ht).trans
      (natDegree_pullbackPolynomial_le_extensionDegree Φ (totalDegree_boxPolynomial_le ⟨s, hs⟩ T)))

/-- **The extension degree below the field size** [GuruswamiRudraSudan2025, Proposition 13.3.5,
p. 283]: `R r = r * q ^ (m - 1)` for `r < q`. The source states the range `r < q` only in the
surrounding text. -/
theorem extensionDegree_eq_mul (hm : finrank F K = m) {r : ℕ} (hr : r < Fintype.card F) :
    extensionDegree F K m r = r * Fintype.card F ^ (m - 1) := by
  have hpos : 0 < m := by
    have := Module.Finite.of_finite (R := F) (M := K)
    exact hm ▸ finrank_pos
  have h := extensionDegree_eq (F := F) (K := K) hm hpos hr
  rw [zero_mul, zero_add, Nat.sub_zero] at h
  rw [h, Nat.sub_mul, mul_pow_sub_one hpos.ne']
  have := Nat.mul_le_mul_right (Fintype.card F ^ (m - 1)) hr.le
  rw [mul_pow_sub_one hpos.ne'] at this
  omega

/-! ### The distance of Reed–Muller codes -/

section Distance

variable [DecidableEq F]

/-- A nonzero word of the Reed–Muller code of degree `r` has weight at least `q ^ m - R r`. -/
theorem pow_le_hammingNorm_add_extensionDegree (Φ : K ≃ₗ[F] (Fin m → F)) {r : ℕ}
    {f : (Fin m → F) → F} (hf : f ∈ reedMuller F m r) (hf0 : f ≠ 0) :
    Fintype.card F ^ m ≤ hammingNorm f + extensionDegree F K m r := by
  obtain ⟨p, hp, rfl⟩ := mem_reedMuller.mp hf
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf0
  exact (pow_le_card_filter_add_natDegree Φ ⟨x, hx⟩).trans
    (Nat.add_le_add_left (natDegree_pullbackPolynomial_le_extensionDegree Φ hp) _)

/-- **The distance of a Reed–Muller code.** For `s < m` and `t < q`, the code of
degree `s * (q - 1) + t` in `m` variables has distance exactly `(q - t) * q ^ (m - s - 1)`. This is
the distance of the Reed–Solomon code of dimension `R r + 1` that contains its image. -/
theorem minDist_reedMuller_eq {s t : ℕ} (hs : s < m) (ht : t < Fintype.card F) :
    minDist (reedMuller F m (s * (Fintype.card F - 1) + t) : Set ((Fin m → F) → F)) =
      ((Fintype.card F - t) * Fintype.card F ^ (m - s - 1) : ℕ) := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let K := FiniteField.Extension F (ringChar F) m
  have : Finite K := Module.finite_of_finite F
  have := Fintype.ofFinite K
  have hm : finrank F K = m := FiniteField.finrank_extension F (ringChar F) m
  obtain ⟨Φ⟩ := nonempty_linearEquiv_pi F hm
  refine le_antisymm ?_ ((le_minDist_iff_hammingNorm _).mpr fun f hf hf0 => Nat.cast_le.mpr ?_)
  · obtain ⟨T, -, rfl⟩ := exists_subset_card_eq (s := (univ : Finset F)) (n := t)
      (by rw [card_univ]; exact ht.le)
    have hw : hammingNorm (fun x => MvPolynomial.eval x (boxPolynomial ⟨s, hs⟩ T)) =
        (Fintype.card F - #T) * Fintype.card F ^ (m - s - 1) :=
      card_filter_eval_boxPolynomial_ne_zero ⟨s, hs⟩ T
    have h0 : (fun x => MvPolynomial.eval x (boxPolynomial ⟨s, hs⟩ T)) ≠ 0 :=
      hammingNorm_pos_iff.mp (hw ▸ Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _))
    refine (minDist_le_hammingDist (eval_mem_reedMuller (totalDegree_boxPolynomial_le ⟨s, hs⟩ T))
      (Submodule.zero_mem _) h0).trans_eq ?_
    rw [hammingDist_zero_right, hw]
  · have h1 := pow_le_hammingNorm_add_extensionDegree Φ hf hf0
    have h2 := extensionDegree_le_sub (F := F) (K := K) hs ht
    have h3 : (Fintype.card F - t) * Fintype.card F ^ (m - s - 1) ≤ Fintype.card F ^ m := by
      refine (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans ?_
      rw [← pow_succ']
      exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
    omega

/-- The binary Reed–Muller code of degree `r` in `m` variables has distance `2 ^ (m - r)`. For
`r ≥ m` the code is the whole space, of distance `1`. -/
theorem minDist_reedMuller_zmod_two (m r : ℕ) :
    minDist (reedMuller (ZMod 2) m r : Set ((Fin m → ZMod 2) → ZMod 2)) = (2 ^ (m - r) : ℕ) := by
  rcases lt_or_ge r m with h | h
  · have := minDist_reedMuller_eq (F := ZMod 2) (t := 0) h (by simp [ZMod.card])
    rw [ZMod.card, show r * (2 - 1) + 0 = r by omega] at this
    rw [this, Nat.sub_zero, ← pow_succ', Nat.sub_add_cancel (by omega)]
  · have hw : hammingNorm (Pi.single 0 1 : (Fin m → ZMod 2) → ZMod 2) = 1 := by
      rw [hammingNorm, card_eq_one]
      exact ⟨0, by ext x; simp [Pi.single_apply]⟩
    rw [reedMuller_eq_top (by simpa [ZMod.card] using h), Nat.sub_eq_zero_of_le h, pow_zero]
    refine le_antisymm ?_ ((le_minDist_iff_hammingNorm _).mpr fun f _ hf0 =>
      Nat.cast_le.mpr (hammingNorm_pos_iff.mpr hf0))
    refine (minDist_le_hammingDist (Submodule.mem_top (x := Pi.single 0 1))
      (Submodule.zero_mem _) (hammingNorm_pos_iff.mp (by omega))).trans_eq ?_
    rw [hammingDist_zero_right, hw]

/-- The distance is `q ^ m - R r`: embedding the Reed–Muller code in the Reed–Solomon code of
dimension `R r + 1` keeps the distance. -/
theorem minDist_reedMuller_eq_sub_extensionDegree (hm : finrank F K = m) {r : ℕ}
    (hr : r < m * (Fintype.card F - 1)) :
    minDist (reedMuller F m r : Set ((Fin m → F) → F)) =
      (Fintype.card F ^ m - extensionDegree F K m r : ℕ) := by
  have hq := Fintype.one_lt_card (α := F)
  have hs : r / (Fintype.card F - 1) < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have ht : r % (Fintype.card F - 1) < Fintype.card F :=
    (Nat.mod_lt r (by omega)).trans (by omega)
  have hdiv : r / (Fintype.card F - 1) * (Fintype.card F - 1) + r % (Fintype.card F - 1) = r :=
    Nat.div_add_mod' r _
  have h1 := minDist_reedMuller_eq (F := F) hs ht
  have h2 := extensionDegree_eq (F := F) (K := K) hm hs ht
  rw [hdiv] at h1 h2
  clear hdiv
  generalize r / (Fintype.card F - 1) = s at *
  rw [h1, h2, Nat.sub_sub_self]
  refine (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

/-- **A distance bound in the other parametrization** [GuruswamiRudraSudan2025, Exercise 13.8,
p. 287]: the Reed–Muller code of degree `s * (q - 1) - t` in `m ≥ s` variables has distance at least
`(t + 1) * q ^ (m - s)`. The source prints `RM(q, s, r)`, which we read as `RM(q, m, r)`. -/
theorem succ_mul_pow_le_minDist_reedMuller {s t : ℕ} (hs : s ≤ m)
    (ht : t ≤ s * (Fintype.card F - 1)) :
    (((t + 1) * Fintype.card F ^ (m - s) : ℕ) : ℕ∞) ≤
      minDist (reedMuller F m (s * (Fintype.card F - 1) - t) : Set ((Fin m → F) → F)) := by
  obtain ⟨p, hp⟩ : ∃ p, Fintype.card F = p + 2 :=
    ⟨Fintype.card F - 2, by have := Fintype.one_lt_card (α := F); omega⟩
  have hdiv := Nat.div_add_mod' t (p + 1)
  have hb := Nat.mod_lt t (by omega : 0 < p + 1)
  set a := t / (p + 1) with ha
  set b := t % (p + 1) with hb'
  have hbern : a * (p + 1) + 1 ≤ (p + 2) ^ a := by
    clear_value a
    clear ha hdiv
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ]
      nlinarith [Nat.zero_le (a * (p + 1) * (p + 1))]
  have hq : Fintype.card F - 1 = p + 1 := by omega
  rw [hq] at ht ⊢
  have has : a ≤ s := by
    by_contra h
    have := Nat.mul_le_mul_right (p + 1) (by omega : s + 1 ≤ a)
    rw [Nat.add_mul] at this
    omega
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le has
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hs
  clear ha hb'
  clear_value a b
  rw [Nat.add_mul a] at ht ⊢
  rw [hp, show a + c + n - (a + c) = n by omega]
  rcases Nat.eq_zero_or_pos b with hb0 | hb0
  · rw [show a * (p + 1) + c * (p + 1) - t = c * (p + 1) + 0 by omega]
    rcases Nat.eq_zero_or_pos (a + n) with h0 | h0
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ n = 0 := by omega
      refine (le_minDist_iff_hammingNorm _).mpr fun f _ hf0 => Nat.cast_le.mpr ?_
      have := hammingNorm_pos_iff.mpr hf0
      simp only [pow_zero, mul_one]
      omega
    · have h := minDist_reedMuller_eq (F := F) (m := a + c + n) (s := c) (t := 0) (by omega)
        (by omega)
      rw [hq] at h
      rw [h, hp, Nat.cast_le, Nat.sub_zero, ← pow_succ',
        show a + c + n - c - 1 + 1 = a + n by omega, pow_add]
      exact Nat.mul_le_mul_right _ (by omega)
  · have hc : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | h
      · omega
      · exact h
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have h := minDist_reedMuller_eq (F := F) (m := a + (c + 1) + n) (s := c) (t := p + 1 - b)
      (by omega) (by omega)
    rw [hq] at h
    rw [show a * (p + 1) + (c + 1) * (p + 1) - t = c * (p + 1) + (p + 1 - b) by
      rw [Nat.add_mul c]; omega, h, hp, Nat.cast_le, show a + (c + 1) + n - c - 1 = a + n by omega,
      pow_add, ← mul_assoc, show p + 2 - (p + 1 - b) = b + 1 by omega]
    refine Nat.mul_le_mul_right _ ?_
    nlinarith [Nat.zero_le (b * (a * (p + 1)))]

end Distance

/-! ### The decoder -/

variable [DecidableEq K]

/-- **The Reed–Solomon-based decoder** [GuruswamiRudraSudan2025, Algorithm 13.3.1, p. 283]. It reads
the received word `f` along the linear bijection `Φ`, decodes the result from `e` errors by the
Berlekamp–Welch decoder for the Reed–Solomon code of dimension `R r + 1` on all of `K`, and carries
the decoded values back to `F ^ m`. The output is the table of values of the decoded polynomial.
A value outside `F` is replaced by an arbitrary one. If `2 * e < q ^ m - R r`, this happens only
when the word is farther than `e` from the code, where nothing is claimed. -/
noncomputable def reedSolomonBasedDecode (Φ : K ≃ₗ[F] (Fin m → F)) (r e : ℕ)
    (f : (Fin m → F) → F) : Option ((Fin m → F) → F) :=
  (berlekampWelch (id : K → K) e (extensionDegree F K m r + 1)
    fun u => algebraMap F K (f (Φ u))).map fun P x =>
      Function.invFun (algebraMap F K) (P.eval (Φ.symm x))

/-- **Correctness below half the designed distance** [GuruswamiRudraSudan2025,
Proposition 13.3.4, p. 283]: if `2 * e < q ^ m - R r` and `f` is within distance `e` of a polynomial
of degree at most `r`, then the decoder returns the values of that polynomial. -/
theorem reedSolomonBasedDecode_eq_some [DecidableEq F] (Φ : K ≃ₗ[F] (Fin m → F)) {r e : ℕ}
    (he : 2 * e < Fintype.card F ^ m - extensionDegree F K m r) {f g : (Fin m → F) → F}
    (hg : g ∈ reedMuller F m r) (hfg : hammingDist f g ≤ e) :
    reedSolomonBasedDecode Φ r e f = some g := by
  obtain ⟨p, hp, rfl⟩ := mem_reedMuller.mp hg
  have hdist : hammingDist (β := fun _ : K => K) (fun u : K => (pullbackPolynomial Φ p).eval (id u))
      (fun u => algebraMap F K (f (Φ u))) = hammingDist f fun x => MvPolynomial.eval x p := by
    rw [hammingDist_comm f]
    simp only [hammingDist, id, eval_pullbackPolynomial, ne_eq, (algebraMap F K).injective.eq_iff]
    rw [← card_map Φ.toEquiv.toEmbedding]
    congr 1
    ext x
    simp only [mem_map_equiv, mem_filter, mem_univ, true_and]
    simp
  have hP : berlekampWelch (id : K → K) e (extensionDegree F K m r + 1)
      (fun u => algebraMap F K (f (Φ u))) = some (pullbackPolynomial Φ p) := by
    refine berlekampWelch_eq_some Function.injective_id ?_ ?_ (hdist.trans_le hfg)
    · rw [card_eq_pow_of_linearEquiv Φ]
      omega
    · exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le
        (natDegree_pullbackPolynomial_le_extensionDegree Φ hp)))
  rw [reedSolomonBasedDecode, hP, Option.map_some]
  congr 1
  funext x
  rw [eval_pullbackPolynomial, LinearEquiv.apply_symm_apply]
  exact Function.leftInverse_invFun (algebraMap F K).injective _

/-- **The Reed–Solomon-based decoder corrects up to half the distance** [GuruswamiRudraSudan2025,
Theorem 13.3.8, p. 284]: for `r < m * (q - 1)`, if `2 * e` is below the distance of the Reed–Muller
code of degree `r` and `f` is within distance `e` of a codeword, then the decoder returns that
codeword. -/
theorem reedSolomonBasedDecode_eq_some_of_lt_minDist [DecidableEq F] (Φ : K ≃ₗ[F] (Fin m → F))
    {r e : ℕ} (hr : r < m * (Fintype.card F - 1))
    (he : ((2 * e : ℕ) : ℕ∞) < minDist (reedMuller F m r : Set ((Fin m → F) → F)))
    {f g : (Fin m → F) → F} (hg : g ∈ reedMuller F m r) (hfg : hammingDist f g ≤ e) :
    reedSolomonBasedDecode Φ r e f = some g := by
  have hm : finrank F K = m := by rw [Φ.finrank_eq, finrank_fin_fun]
  rw [minDist_reedMuller_eq_sub_extensionDegree hm hr, Nat.cast_lt] at he
  exact reedSolomonBasedDecode_eq_some Φ he hg hfg

/-- **The case of degree below the field size** [GuruswamiRudraSudan2025, Corollary 13.3.6,
p. 284]: for `r < q` the decoder corrects `e` errors whenever `2 * e < (q - r) * q ^ (m - 1)`, which
is the distance of the code. -/
theorem reedSolomonBasedDecode_eq_some_of_lt_card [DecidableEq F] (Φ : K ≃ₗ[F] (Fin m → F))
    {r e : ℕ} (hr : r < Fintype.card F)
    (he : 2 * e < (Fintype.card F - r) * Fintype.card F ^ (m - 1))
    {f g : (Fin m → F) → F} (hg : g ∈ reedMuller F m r) (hfg : hammingDist f g ≤ e) :
    reedSolomonBasedDecode Φ r e f = some g := by
  have hm : finrank F K = m := by rw [Φ.finrank_eq, finrank_fin_fun]
  have := Module.Finite.of_finite (R := F) (M := K)
  have hpos : 0 < m := hm ▸ finrank_pos
  refine reedSolomonBasedDecode_eq_some Φ ?_ hg hfg
  rwa [extensionDegree_eq_mul hm hr, ← mul_pow_sub_one hpos.ne', ← Nat.sub_mul]

end Cslib.Code
