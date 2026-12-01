/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.BitBounds

import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Cramer
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Polynomial Coefficient Bit Bounds and Frontier Size Bounds for Rational Sturm Sequences

Over `ℚ`, reducing every rational entry to lowest terms keeps the canonical Euclidean Sturm
sequence `Cslib.RealRoot.sturmSeqList cs` polynomially bounded in bit-length: clearing input
denominators to `(F₀, F₁) ∈ ℤ[X]²` and normalizing the `i`-th extended Euclidean relation
`U_i F₀ + V_i F₁ = E_i` by the leading coefficient `c_i = E_i.leadingCoeff` characterizes the
normalized Bézout pair `(Ũ_i, Ṽ_i)` as the unique solution of an integer Sylvester linear system of
width `N ≤ 2 * cs.length`. Extracting a nonsingular `N × N` minor
(`Matrix.exists_submatrix_det_ne_zero`), solving by Cramer's rule
(`Matrix.map_cramer_eq_det_smul`), and bounding integer determinants by the Leibniz-expansion
bound (`Matrix.det_le`) bounds every coefficient of `Ũ_i`, `Ṽ_i`, and `Ẽ_i`, while the recurrence
`c_i = c_{i-2} * (Ṽ_{i-1}.leadingCoeff / Ṽ_i.leadingCoeff)` telescopes the leading coefficients
across at most `cs.length` steps.

This module also bounds the number of pairwise-disjoint intervals `(u, v]` on which
`sturmVariationsList (sturmSeqList cs)` drops by at least `2` by `2 * cs.length` unconditionally
(including on non-squarefree inputs), via `Polynomial.sturmReducedVariations`.

## Main definitions

* `Cslib.RealRoot.sturmBitBound`: explicit polynomial bit-length upper bound
  `8 * (n + 1) ^ 3 * (B + 1)` on entries of `sturmSeqList cs`.

## Main results

* `Cslib.RealRoot.hasCoeffBitBound_of_mem_sturmSeqList`: every polynomial `f ∈ sturmSeqList cs`
  satisfies `HasCoeffBitBound (sturmBitBound cs.length B) f` whenever `HasCoeffBitBound B cs`.
* `Cslib.RealRoot.card_active_sturm_intervals_le`: any list of pairwise-disjoint rational intervals
  `(u, v]` each having Sturm variation drop at least `2` has length at most `2 * cs.length`.

## References

`sturmBitBound`, the integer Sylvester-matrix Cramer/Hadamard bit-bound proof across
`sturmSeqList cs`, and `card_active_sturm_intervals_le` are this library's own construction,
using the reduced Sturm root-counting ingredient from [BasuPollackRoy2006], Theorem 2.50, p. 52
(adapted in `Sturm.lean` to finite real endpoints on `(a, b]` over `ℝ`).
-/

public section

namespace Cslib.RealRoot

open Polynomial Matrix
open scoped BigOperators

/-! ### Part 1: Rational numerator/denominator, integer determinant, and Cramer bounds -/

private theorem rat_num_den_le_of_eq_div {q : ℚ} {a b : ℤ} (hb : b ≠ 0)
    (heq : q = (a : ℚ) / (b : ℚ)) :
    Int.natAbs q.num ≤ Int.natAbs a ∧ q.den ≤ Int.natAbs b := by
  rw [heq, ← Rat.divInt_eq_div]
  exact ⟨Rat.natAbs_num_divInt_le a b hb, Rat.den_divInt_le a b hb⟩

private theorem rat_mul_div_num_den_le {q u v : ℚ} {K M : ℕ} (hv : v ≠ 0)
    (hq : Int.natAbs q.num ≤ K ∧ q.den ≤ K)
    (hu : Int.natAbs u.num ≤ M ∧ u.den ≤ M)
    (hvB : Int.natAbs v.num ≤ M ∧ v.den ≤ M) :
    Int.natAbs (q * (u / v)).num ≤ K * M ^ 2 ∧ (q * (u / v)).den ≤ K * M ^ 2 := by
  have hv_num : v.num ≠ 0 := Rat.num_ne_zero.mpr hv
  have hd : (q.den * u.den * v.num : ℤ) ≠ 0 := by positivity
  have heq : q * (u / v) =
      ((q.num * u.num * v.den : ℤ) : ℚ) / ((q.den * u.den * v.num : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q, ← Rat.num_div_den u, ← Rat.num_div_den v]
    have := q.den_nz; have := u.den_nz; have := v.den_nz
    push_cast
    field_simp
  obtain ⟨hn, hd'⟩ := rat_num_den_le_of_eq_div hd heq
  simp only [Int.natAbs_mul, Int.natAbs_natCast, sq, ← mul_assoc] at hn hd' ⊢
  exact ⟨hn.trans (Nat.mul_le_mul (Nat.mul_le_mul hq.1 hu.1) hvB.2),
    hd'.trans (Nat.mul_le_mul (Nat.mul_le_mul hq.2 hu.2) hvB.1)⟩

private theorem int_det_natAbs_le {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ℕ}
    (K : Matrix ι ι ℤ) (hK : ∀ i j, Int.natAbs (K i j) ≤ H) :
    Int.natAbs K.det ≤ (Fintype.card ι * H) ^ Fintype.card ι := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (x := (H : ℤ)) fun i j => by
    simpa only [AbsoluteValue.abs_apply, Int.abs_eq_natAbs, Nat.cast_le] using hK i j
  simp only [AbsoluteValue.abs_apply, Int.abs_eq_natAbs, nsmul_eq_mul] at h
  calc K.det.natAbs ≤ (Fintype.card ι).factorial * H ^ Fintype.card ι := by exact_mod_cast h
    _ ≤ _ := by rw [mul_pow]; gcongr; exact Nat.factorial_le_pow _

/-- An injective integer system `S *ᵥ x = rhs` (over `ℚ`) with entries bounded by `H` has its
solution written as `nums / d` with `d ≠ 0` and `|d|, |nums j| ≤ (N * H) ^ N`, `N` the number of
unknowns: Cramer's rule on a nonsingular square minor. -/
private theorem exists_cramer_rep_of_inj_mulVec {R H : ℕ} {ι : Type*} [Fintype ι]
    (S : Matrix (Fin R) ι ℤ) (rhs : Fin R → ℤ)
    (hS : ∀ r j, Int.natAbs (S r j) ≤ H) (hrhs : ∀ r, Int.natAbs (rhs r) ≤ H)
    (x : ι → ℚ) (hx : (S.map (algebraMap ℤ ℚ)) *ᵥ x = (algebraMap ℤ ℚ) ∘ rhs)
    (hinj : ∀ z : ι → ℚ, (S.map (algebraMap ℤ ℚ)) *ᵥ z = 0 → z = 0) :
    ∃ (d : ℤ) (nums : ι → ℤ),
      d ≠ 0 ∧ Int.natAbs d ≤ (Fintype.card ι * H) ^ Fintype.card ι ∧
      (∀ j, Int.natAbs (nums j) ≤ (Fintype.card ι * H) ^ Fintype.card ι) ∧
      (∀ j, x j = (nums j : ℚ) / (d : ℚ)) := by
  classical
  let SQ : Matrix (Fin R) ι ℚ := S.map (algebraMap ℤ ℚ)
  have hrank : SQ.rank = Fintype.card ι := by
    have hf := SQ.mulVecLin.finrank_range_add_finrank_ker
    rwa [LinearMap.ker_eq_bot'.2 hinj, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card,
      Matrix.finrank_range_mulVecLin] at hf
  obtain ⟨r0, c0, -, hc0, hdet0⟩ := Matrix.exists_submatrix_det_ne_zero SQ
  let e : Fin SQ.rank ≃ ι := Equiv.ofBijective c0
    ((Fintype.bijective_iff_injective_and_card c0).2 ⟨hc0, by rw [Fintype.card_fin, hrank]⟩)
  let M : Matrix ι ι ℤ := S.submatrix (r0 ∘ e.symm) id
  have hM : ∀ i j, Int.natAbs (M i j) ≤ H := fun i j => hS _ j
  have hd0 : M.det ≠ 0 := fun h0 => hdet0 <| by
    have hsub : SQ.submatrix r0 c0 = (M.map (algebraMap ℤ ℚ)).submatrix e e := by
      ext i j; simp [SQ, M, e]
    rw [hsub, det_submatrix_equiv_self, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0,
      map_zero]
  have hcr := map_cramer_eq_det_smul (algebraMap ℤ ℚ) (A := M) (b := rhs ∘ r0 ∘ e.symm)
    (y := x) (funext fun i => congrFun hx (r0 (e.symm i)))
  refine ⟨M.det, M.cramer (rhs ∘ r0 ∘ e.symm), hd0, int_det_natAbs_le M hM, fun j => ?_,
    fun j => ?_⟩
  · rw [cramer_apply]
    exact int_det_natAbs_le _ fun i k => by
      rw [updateCol_apply]; split_ifs; exacts [hrhs _, hM i k]
  · have hj := congrFun hcr j
    simp only [Pi.smul_apply, smul_eq_mul, eq_intCast] at hj
    rw [hj, mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hd0)]

/-! ### Part 2: Extended signed Sturm sequence and degree/Bézout invariants -/

private noncomputable def bezoutSturm (FQ₀ FQ₁ : ℚ[X]) : ℕ → ℚ[X] × ℚ[X] × ℚ[X]
  | 0 => (FQ₀, 1, 0)
  | 1 => (FQ₁, 0, 1)
  | k + 2 =>
    let t0 := bezoutSturm FQ₀ FQ₁ k
    let t1 := bezoutSturm FQ₀ FQ₁ (k + 1)
    let q := -((-t0.1) / t1.1)
    (-t0.1 % t1.1, q * t1.2.1 - t0.2.1, q * t1.2.2 - t0.2.2)

private theorem bezoutSturm_rel (FQ₀ FQ₁ : ℚ[X]) :
    ∀ k : ℕ,
      let t := bezoutSturm FQ₀ FQ₁ k
      let t1 := bezoutSturm FQ₀ FQ₁ (k + 1)
      t.2.1 * FQ₀ + t.2.2 * FQ₁ = t.1 ∧
      t1.2.1 * FQ₀ + t1.2.2 * FQ₁ = t1.1 ∧
      t.2.1 * t1.2.2 - t1.2.1 * t.2.2 = 1 := by
  intro k
  induction k with
  | zero =>
    dsimp only [bezoutSturm]
    exact ⟨by ring, by ring, by ring⟩
  | succ k ih =>
    obtain ⟨hbez0, hbez1, hdet0⟩ := ih
    dsimp only [bezoutSturm] at hbez0 hbez1 hdet0 ⊢
    set t0 := bezoutSturm FQ₀ FQ₁ k
    set t1 := bezoutSturm FQ₀ FQ₁ (k + 1)
    have hdiv := EuclideanDomain.div_add_mod (-t0.1) t1.1
    refine ⟨hbez1, ?_, ?_⟩
    · linear_combination -((-t0.1) / t1.1) * hbez1 - hbez0 - hdiv
    · linear_combination hdet0

private theorem mem_sturmSeq_bezoutSturm_aux (FQ₀ FQ₁ : ℚ[X]) :
    ∀ (m k : ℕ),
      (bezoutSturm FQ₀ FQ₁ k).1 ≠ 0 →
      (if (bezoutSturm FQ₀ FQ₁ (k + 1)).1 = 0 then 0
        else (bezoutSturm FQ₀ FQ₁ (k + 1)).1.natDegree + 1) ≤ m →
      (∀ r ≤ k, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0) →
      ∀ s ∈ (open Classical in
          Polynomial.sturmSeq (bezoutSturm FQ₀ FQ₁ k).1 (bezoutSturm FQ₀ FQ₁ (k + 1)).1),
        ∃ i, k ≤ i ∧ s = (bezoutSturm FQ₀ FQ₁ i).1 ∧ ∀ r ≤ i, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0 := by
  classical
  intro m
  induction m with
  | zero =>
    intro k hk0 hm hall s hs
    have hk1 : (bezoutSturm FQ₀ FQ₁ (k + 1)).1 = 0 := by
      by_contra hne; rw [ite_eq_right hne] at hm; omega
    rw [hk1, Polynomial.sturmSeq_zero_right, ite_eq_right hk0, List.mem_singleton] at hs
    exact ⟨k, le_rfl, hs, hall⟩
  | succ m ih =>
    intro k hk0 hm hall s hs
    by_cases hk1 : (bezoutSturm FQ₀ FQ₁ (k + 1)).1 = 0
    · rw [hk1, Polynomial.sturmSeq_zero_right, ite_eq_right hk0, List.mem_singleton] at hs
      exact ⟨k, le_rfl, hs, hall⟩
    · rw [Polynomial.sturmSeq_cons hk0, List.mem_cons] at hs
      rcases hs with rfl | hs_tail
      · exact ⟨k, le_rfl, rfl, hall⟩
      · have he2 : -(bezoutSturm FQ₀ FQ₁ k).1 % (bezoutSturm FQ₀ FQ₁ (k + 1)).1 =
            (bezoutSturm FQ₀ FQ₁ (k + 2)).1 := rfl
        rw [he2] at hs_tail
        have hall' : ∀ r ≤ k + 1, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0 := fun r hr => by
          rcases Nat.of_le_succ hr with hle | rfl; exacts [hall r hle, hk1]
        have hm' : (if (bezoutSturm FQ₀ FQ₁ (k + 2)).1 = 0 then 0
            else (bezoutSturm FQ₀ FQ₁ (k + 2)).1.natDegree + 1) ≤ m := by
          rw [ite_eq_right hk1] at hm
          by_cases hk2 : (bezoutSturm FQ₀ FQ₁ (k + 2)).1 = 0
          · simp only [hk2, ↓reduceIte, Nat.zero_le]
          · rw [ite_eq_right hk2]
            have hdeg : (bezoutSturm FQ₀ FQ₁ (k + 2)).1.natDegree <
                (bezoutSturm FQ₀ FQ₁ (k + 1)).1.natDegree :=
              natDegree_lt_natDegree hk2 (degree_mod_lt (-(bezoutSturm FQ₀ FQ₁ k).1) hk1)
            omega
        obtain ⟨i, hki, hsi, hall_i⟩ := ih (k + 1) hk1 hm' hall' s hs_tail
        exact ⟨i, Nat.le_of_succ_le hki, hsi, hall_i⟩

private theorem mem_sturmSeq_exists_bezoutSturm {FQ₀ FQ₁ s : ℚ[X]} (h0 : FQ₀ ≠ 0)
    (hs : s ∈ (open Classical in Polynomial.sturmSeq FQ₀ FQ₁)) :
    ∃ i, s = (bezoutSturm FQ₀ FQ₁ i).1 ∧ ∀ r ≤ i, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0 := by
  obtain ⟨i, _, hsi, hall⟩ :=
    mem_sturmSeq_bezoutSturm_aux FQ₀ FQ₁
      (if FQ₁ = 0 then 0 else FQ₁.natDegree + 1) 0 h0 le_rfl
      (fun r hr => by obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr; exact h0) s hs
  exact ⟨i, hsi, hall⟩

private theorem bezoutSturm_natDegree_lt {FQ₀ FQ₁ : ℚ[X]} (hd10 : FQ₁.natDegree < FQ₀.natDegree)
    {k : ℕ} (hpos : ∀ r ≤ k, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0) :
    ∀ i, 1 ≤ i → i ≤ k →
      (bezoutSturm FQ₀ FQ₁ i).1.natDegree < (bezoutSturm FQ₀ FQ₁ (i - 1)).1.natDegree := by
  intro i hi1 hik
  rcases i with _ | _ | j
  · omega
  · simpa only [Nat.add_sub_cancel, bezoutSturm] using hd10
  · change (-(bezoutSturm FQ₀ FQ₁ j).1 % (bezoutSturm FQ₀ FQ₁ (j + 1)).1).natDegree <
      (bezoutSturm FQ₀ FQ₁ (j + 1)).1.natDegree
    exact natDegree_lt_natDegree (hpos (j + 2) hik)
      (degree_mod_lt _ (hpos (j + 1) (by omega)))

private theorem bezoutSturm_natDegree_le_d1 {FQ₀ FQ₁ : ℚ[X]}
    (hd10 : FQ₁.natDegree < FQ₀.natDegree)
    {k : ℕ} (hpos : ∀ r ≤ k, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0) :
    ∀ i, 1 ≤ i → i ≤ k → (bezoutSturm FQ₀ FQ₁ i).1.natDegree ≤ FQ₁.natDegree := by
  intro i hi1
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  induction m with
  | zero => intro _; exact le_rfl
  | succ m ih =>
    intro hmk
    exact (bezoutSturm_natDegree_lt hd10 hpos (m + 2) (by omega) hmk).le.trans
      (ih (by omega) (by omega))

private theorem bezoutSturm_index_le_natDegree {FQ₀ FQ₁ : ℚ[X]}
    (hd10 : FQ₁.natDegree < FQ₀.natDegree)
    {k : ℕ} (hpos : ∀ r ≤ k, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0) :
    ∀ i ≤ k, (bezoutSturm FQ₀ FQ₁ i).1.natDegree + i ≤ FQ₀.natDegree := by
  intro i
  induction i with
  | zero => intro _; simp only [bezoutSturm, add_zero, le_refl]
  | succ i ih =>
    intro hik
    have hlt := bezoutSturm_natDegree_lt hd10 hpos (i + 1) (Nat.succ_pos i) hik
    have hprev := ih (Nat.le_of_succ_le hik)
    simp only [Nat.add_sub_cancel] at hlt
    omega

private theorem bezoutSturm_quot_props {FQ₀ FQ₁ : ℚ[X]} (hd10 : FQ₁.natDegree < FQ₀.natDegree)
    {k j : ℕ} (hpos : ∀ r ≤ k, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0) (hjk : j + 2 ≤ k) :
    let e0 := (bezoutSturm FQ₀ FQ₁ j).1
    let e1 := (bezoutSturm FQ₀ FQ₁ (j + 1)).1
    let q := -((-e0) / e1)
    q ≠ 0 ∧ q.natDegree = e0.natDegree - e1.natDegree ∧
      q.leadingCoeff * e1.leadingCoeff = e0.leadingCoeff := by
  dsimp only
  set e0 := (bezoutSturm FQ₀ FQ₁ j).1
  set e1 := (bezoutSturm FQ₀ FQ₁ (j + 1)).1
  set e2 := (bezoutSturm FQ₀ FQ₁ (j + 2)).1
  set q := -((-e0) / e1)
  have he0 : e0 ≠ 0 := hpos j (by omega)
  have he1 : e1 ≠ 0 := hpos (j + 1) (by omega)
  have hdeg10 : e1.natDegree < e0.natDegree :=
    bezoutSturm_natDegree_lt hd10 hpos (j + 1) (Nat.succ_pos j) (by omega)
  have hdeg21 : e2.degree < e1.degree := degree_mod_lt (-e0) he1
  have hdeg10' : e1.degree < e0.degree := degree_lt_degree hdeg10
  have hdeg20 : e2.degree < e0.degree := lt_trans hdeg21 hdeg10'
  have heq : e0 + e2 = q * e1 := by
    have hdiv := EuclideanDomain.div_add_mod (-e0) e1
    change e1 * ((-e0) / e1) + e2 = -e0 at hdiv
    dsimp only [q]
    linear_combination hdiv
  have hsum_ne : e0 + e2 ≠ 0 := fun h0 => he0 <| degree_eq_bot.1 <| by
    rw [← degree_add_eq_left_of_degree_lt hdeg20, h0, degree_zero]
  have hq0 : q ≠ 0 := fun h0 => hsum_ne (by rw [heq, h0, zero_mul])
  have hnat_eq : (e0 + e2).natDegree = e0.natDegree := natDegree_add_eq_left_of_degree_lt hdeg20
  have hlc_eq : (e0 + e2).leadingCoeff = e0.leadingCoeff := by
    rw [add_comm]; exact leadingCoeff_add_of_degree_lt hdeg20
  rw [heq, natDegree_mul hq0 he1] at hnat_eq
  rw [heq, leadingCoeff_mul] at hlc_eq
  exact ⟨hq0, by omega, hlc_eq⟩

private theorem sub_ne_zero_and_natDegree_and_leadingCoeff {p r : ℚ[X]} (hp : p ≠ 0)
    (hlt : r.degree < p.degree) :
    p - r ≠ 0 ∧ (p - r).natDegree = p.natDegree ∧ (p - r).leadingCoeff = p.leadingCoeff := by
  have hdeg := degree_sub_eq_left_of_degree_lt hlt
  exact ⟨fun h0 => hp (degree_eq_bot.1 (by rw [← hdeg, h0, degree_zero])),
    natDegree_eq_of_degree_eq hdeg, leadingCoeff_sub_of_degree_lt hlt⟩

private theorem bezoutSturm_uv_props {FQ₀ FQ₁ : ℚ[X]} (hd10 : FQ₁.natDegree < FQ₀.natDegree)
    {k : ℕ} (hpos : ∀ r ≤ k, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0) :
    ∀ i, 2 ≤ i → i ≤ k →
      let ti := bezoutSturm FQ₀ FQ₁ i
      let ti1 := bezoutSturm FQ₀ FQ₁ (i - 1)
      let ti2 := bezoutSturm FQ₀ FQ₁ (i - 2)
      ti.2.1 ≠ 0 ∧ ti.2.1.natDegree = FQ₁.natDegree - ti1.1.natDegree ∧
      ti.2.2 ≠ 0 ∧ ti.2.2.natDegree = FQ₀.natDegree - ti1.1.natDegree ∧
      ti.2.2.leadingCoeff * ti1.1.leadingCoeff = ti2.1.leadingCoeff * ti1.2.2.leadingCoeff := by
  intro i hi2
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m
    · intro hik
      obtain ⟨hq0, hq_deg, hq_lc⟩ := bezoutSturm_quot_props (j := 0) hd10 hpos hik
      dsimp only [Nat.zero_add, bezoutSturm] at hq0 hq_deg hq_lc ⊢
      change (bezoutSturm FQ₀ FQ₁ 2).2.1 ≠ 0 ∧
        (bezoutSturm FQ₀ FQ₁ 2).2.1.natDegree = FQ₁.natDegree - FQ₁.natDegree ∧
        (bezoutSturm FQ₀ FQ₁ 2).2.2 ≠ 0 ∧
        (bezoutSturm FQ₀ FQ₁ 2).2.2.natDegree = FQ₀.natDegree - FQ₁.natDegree ∧
        (bezoutSturm FQ₀ FQ₁ 2).2.2.leadingCoeff * FQ₁.leadingCoeff =
          FQ₀.leadingCoeff * (1 : ℚ[X]).leadingCoeff
      dsimp only [bezoutSturm]
      refine ⟨by simp, by simp, ?_, ?_, ?_⟩
      · simpa only [mul_one, sub_zero] using hq0
      · simpa only [mul_one, sub_zero] using hq_deg
      · simpa only [mul_one, sub_zero, leadingCoeff_one] using hq_lc
    · intro hik
      have hm2k : m + 2 ≤ k := by omega
      have hih1 := ih m (Nat.lt_succ_self m) (by omega) hm2k
      dsimp only [Nat.add_sub_cancel] at hih1
      obtain ⟨hu1_0, hu1_deg, hv1_0, hv1_deg, _⟩ := hih1
      obtain ⟨hq0, hq_deg, hq_lc⟩ := bezoutSturm_quot_props (j := m + 1) hd10 hpos hik
      let t0 := bezoutSturm FQ₀ FQ₁ (m + 1)
      let t1 := bezoutSturm FQ₀ FQ₁ (m + 2)
      let q := -((-t0.1) / t1.1)
      change q ≠ 0 at hq0
      change q.natDegree = t0.1.natDegree - t1.1.natDegree at hq_deg
      change q.leadingCoeff * t1.1.leadingCoeff = t0.1.leadingCoeff at hq_lc
      change t1.2.1 ≠ 0 at hu1_0
      change t1.2.1.natDegree = FQ₁.natDegree - t0.1.natDegree at hu1_deg
      change t1.2.2 ≠ 0 at hv1_0
      change t1.2.2.natDegree = FQ₀.natDegree - t0.1.natDegree at hv1_deg
      have hdeg_t1_t0 : t1.1.natDegree < t0.1.natDegree :=
        bezoutSturm_natDegree_lt hd10 hpos (m + 2) (by omega) hm2k
      have hdeg_t0_le_d1 : t0.1.natDegree ≤ FQ₁.natDegree :=
        bezoutSturm_natDegree_le_d1 hd10 hpos (m + 1) (by omega) (by omega)
      have hqu_ne : q * t1.2.1 ≠ 0 := mul_ne_zero hq0 hu1_0
      have hqu_nat : (q * t1.2.1).natDegree = FQ₁.natDegree - t1.1.natDegree := by
        rw [natDegree_mul hq0 hu1_0, hq_deg, hu1_deg]; omega
      have hqv_ne : q * t1.2.2 ≠ 0 := mul_ne_zero hq0 hv1_0
      have hqv_nat : (q * t1.2.2).natDegree = FQ₀.natDegree - t1.1.natDegree := by
        rw [natDegree_mul hq0 hv1_0, hq_deg, hv1_deg]; omega
      have hdeg_lt_prev (m' D : ℕ) (hm'_eq : m = m' + 1)
          (hD_bound : (bezoutSturm FQ₀ FQ₁ (m' + 1)).1.natDegree ≤ D)
          (a b : ℚ[X]) (ha : a ≠ 0) (hb : b ≠ 0)
          (ha_deg : a.natDegree = D - (bezoutSturm FQ₀ FQ₁ (m' + 1)).1.natDegree)
          (hb_deg : b.natDegree = D - t1.1.natDegree) : a.degree < b.degree := by
        have hprev : t0.1.natDegree < (bezoutSturm FQ₀ FQ₁ (m' + 1)).1.natDegree := by
          dsimp only [t0]; rw [hm'_eq]
          exact bezoutSturm_natDegree_lt hd10 hpos (m' + 2) (by omega) (by omega)
        rw [degree_eq_natDegree ha, degree_eq_natDegree hb]
        exact Nat.cast_lt.mpr (by omega)
      have hu0_deg_lt : t0.2.1.degree < (q * t1.2.1).degree := by
        rcases m with _ | m'
        · rw [show t0.2.1 = 0 from rfl, degree_zero, degree_eq_natDegree hqu_ne]
          exact WithBot.bot_lt_coe _
        · obtain ⟨hu0_ne, hu0_deg, _, _, _⟩ := ih m' (by omega) (by omega) (by omega)
          exact hdeg_lt_prev m' FQ₁.natDegree rfl
            (bezoutSturm_natDegree_le_d1 hd10 hpos (m' + 1) (by omega) (by omega))
            t0.2.1 (q * t1.2.1) hu0_ne hqu_ne hu0_deg hqu_nat
      obtain ⟨hu2_ne, hu2_deg, _⟩ := sub_ne_zero_and_natDegree_and_leadingCoeff hqu_ne hu0_deg_lt
      have hv0_deg_lt : t0.2.2.degree < (q * t1.2.2).degree := by
        rcases m with _ | m'
        · rw [show t0.2.2 = 1 from rfl, degree_one, degree_eq_natDegree hqv_ne,
            show (0 : WithBot ℕ) = ((0 : ℕ) : WithBot ℕ) from rfl]
          exact Nat.cast_lt.mpr (by rw [hqv_nat]; omega)
        · obtain ⟨_, _, hv0_ne, hv0_deg, _⟩ := ih m' (by omega) (by omega) (by omega)
          exact hdeg_lt_prev m' FQ₀.natDegree rfl
            ((bezoutSturm_natDegree_le_d1 hd10 hpos (m' + 1) (by omega) (by omega)).trans hd10.le)
            t0.2.2 (q * t1.2.2) hv0_ne hqv_ne hv0_deg hqv_nat
      obtain ⟨hv2_ne, hv2_deg, hv2_lc⟩ :=
        sub_ne_zero_and_natDegree_and_leadingCoeff hqv_ne hv0_deg_lt
      have hlc_rel : (q * t1.2.2 - t0.2.2).leadingCoeff * t1.1.leadingCoeff =
          t0.1.leadingCoeff * t1.2.2.leadingCoeff := by
        rw [hv2_lc, leadingCoeff_mul]
        linear_combination t1.2.2.leadingCoeff * hq_lc
      dsimp only [Nat.add_sub_cancel]
      exact ⟨hu2_ne, hu2_deg.trans hqu_nat, hv2_ne, hv2_deg.trans hqv_nat, hlc_rel⟩

/-! ### Part 3: Sylvester linear system and normalized Bézout/remainder bounds -/

private noncomputable def polyFromFin {R : Type*} [CommSemiring R] {k : ℕ} (w : Fin k → R) :
    R[X] :=
  ∑ a : Fin k, C (w a) * X ^ a.val

private theorem coeff_polyFromFin {R : Type*} [CommSemiring R] {k : ℕ} (w : Fin k → R) (m : ℕ) :
    (polyFromFin w).coeff m = if hm : m < k then w ⟨m, hm⟩ else 0 := by
  rw [polyFromFin, Polynomial.finsetSum_coeff]
  split_ifs with hm
  · refine (Finset.sum_eq_single ⟨m, hm⟩ (fun a _ hne => ?_) (by simp)).trans ?_
    · rw [coeff_C_mul, coeff_X_pow, ite_eq_right fun h => hne (Fin.ext h.symm), mul_zero]
    · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
  · refine Finset.sum_eq_zero fun a _ => ?_
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right fun (h : m = a.val) => hm (h ▸ a.isLt), mul_zero]

private theorem natDegree_polyFromFin_le {R : Type*} [CommSemiring R] {k : ℕ} (w : Fin k → R) :
    (polyFromFin w).natDegree ≤ k - 1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun m hm => by rw [coeff_polyFromFin, dite_eq_right (by omega)]

private theorem eq_zero_of_polyFromFin_eq_zero {R : Type*} [CommSemiring R] {k : ℕ}
    {w : Fin k → R} (h : polyFromFin w = 0) : w = 0 :=
  funext fun a => by simpa [coeff_polyFromFin] using congrArg (fun p => p.coeff a) h

private theorem polyFromFin_eq_of_natDegree_lt {R : Type*} [CommSemiring R] {k : ℕ} (p : R[X])
    (hp : p.natDegree < k) :
    polyFromFin (fun a : Fin k => p.coeff a.val) = p := by
  ext m
  rw [coeff_polyFromFin]
  split_ifs with hm
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

private theorem normalized_bezoutSturm_cramer {F₀ F₁ : ℤ[X]} {H : ℕ} (hH : 1 ≤ H)
    (hF₀ : ∀ m, Int.natAbs (F₀.coeff m) ≤ H) (hF₁ : ∀ m, Int.natAbs (F₁.coeff m) ≤ H)
    (h0 : F₀.map (algebraMap ℤ ℚ) ≠ 0)
    (hd10 : (F₁.map (algebraMap ℤ ℚ)).natDegree < (F₀.map (algebraMap ℤ ℚ)).natDegree)
    {k i : ℕ} (hpos : ∀ r ≤ k, (bezoutSturm (F₀.map (algebraMap ℤ ℚ))
      (F₁.map (algebraMap ℤ ℚ)) r).1 ≠ 0)
    (hi2 : 2 ≤ i) (hik : i ≤ k) :
    let FQ₀ := F₀.map (algebraMap ℤ ℚ)
    let FQ₁ := F₁.map (algebraMap ℤ ℚ)
    let ti := bezoutSturm FQ₀ FQ₁ i
    let ci := ti.1.leadingCoeff
    let n := FQ₀.natDegree + 1
    let M := (2 * n * H) ^ (2 * n)
    let vTildeLc := ti.2.2.leadingCoeff / ci
    Int.natAbs vTildeLc.num ≤ M ∧ vTildeLc.den ≤ M ∧
    ∃ (dDet : ℤ) (EInt : ℤ[X]),
      dDet ≠ 0 ∧ Int.natAbs dDet ≤ M ∧
      (∀ r, Int.natAbs (EInt.coeff r) ≤ 2 * n * M * H) ∧
      (∀ r, (C ci⁻¹ * ti.1).coeff r = (EInt.coeff r : ℚ) / (dDet : ℚ)) := by
  dsimp only
  obtain ⟨hu0, hu_deg, hv0, hv_deg, -⟩ := bezoutSturm_uv_props hd10 hpos i hi2 hik
  obtain ⟨-, hbez, hdet_prev⟩ :=
    bezoutSturm_rel (F₀.map (algebraMap ℤ ℚ)) (F₁.map (algebraMap ℤ ℚ)) (i - 1)
  rw [show i - 1 + 1 = i by omega] at hbez hdet_prev
  have hd_lt_δ := bezoutSturm_natDegree_lt hd10 hpos i (by omega) hik
  have hδ_le_d1 := bezoutSturm_natDegree_le_d1 hd10 hpos (i - 1) (by omega) (by omega)
  have hci0 := leadingCoeff_ne_zero.mpr (hpos i hik)
  set FQ₀ := F₀.map (algebraMap ℤ ℚ) with hFQ₀
  set FQ₁ := F₁.map (algebraMap ℤ ℚ) with hFQ₁
  set ti := bezoutSturm FQ₀ FQ₁ i
  set ti1 := bezoutSturm FQ₀ FQ₁ (i - 1)
  set d₀ := FQ₀.natDegree
  set d₁ := FQ₁.natDegree
  set d := ti.1.natDegree
  set δ := ti1.1.natDegree
  set M := (2 * (d₀ + 1) * H) ^ (2 * (d₀ + 1))
  -- Unknowns: the coefficients of `Ũ` (`deg < nu`) and `Ṽ` (`deg < nv`); column `inl a` holds
  -- the coefficients of `X ^ a * F₀`, column `inr b` those of `X ^ b * F₁`.
  obtain ⟨nu, hnu⟩ : ∃ nu, nu = d₁ - δ + 1 := ⟨_, rfl⟩
  obtain ⟨nv, hnv⟩ : ∃ nv, nv = d₀ - δ + 1 := ⟨_, rfl⟩
  let B : Fin nu ⊕ Fin nv → ℤ[X] :=
    Sum.elim (fun a => X ^ (a : ℕ) * F₀) (fun b => X ^ (b : ℕ) * F₁)
  have hB : ∀ j m, Int.natAbs ((B j).coeff m) ≤ H := by
    rintro (a | b) m <;> simp only [B, Sum.elim_inl, Sum.elim_inr, coeff_X_pow_mul'] <;>
      split_ifs <;> simp [hF₀, hF₁]
  have hcomb : ∀ (z : Fin nu ⊕ Fin nv → ℚ) m, ∑ j, algebraMap ℤ ℚ ((B j).coeff m) * z j =
      (polyFromFin (z ∘ Sum.inl) * FQ₀ + polyFromFin (z ∘ Sum.inr) * FQ₁).coeff m := by
    intro z m
    simp only [Fintype.sum_sum_type, polyFromFin, Finset.sum_mul, coeff_add, finsetSum_coeff,
      mul_assoc, coeff_C_mul, ← coeff_map, B, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      Polynomial.map_mul, Polynomial.map_pow, map_X, ← hFQ₀, ← hFQ₁, mul_comm (z _)]
  -- Rows: coefficients `d, …, d₀ + d₁ - δ` of `u F₀ + v F₁`, which must be `1, 0, …, 0`.
  let S : Matrix (Fin (d₀ + d₁ - δ - d + 1)) (Fin nu ⊕ Fin nv) ℤ := fun r j => (B j).coeff (d + r)
  let rhs : Fin (d₀ + d₁ - δ - d + 1) → ℤ := fun r => if r.val = 0 then 1 else 0
  have hrhs : ∀ r, Int.natAbs (rhs r) ≤ H := fun r => by dsimp only [rhs]; split_ifs <;> omega
  -- The normalized Bézout pair solves the system.
  let uTilde : ℚ[X] := C ti.1.leadingCoeff⁻¹ * ti.2.1
  let vTilde : ℚ[X] := C ti.1.leadingCoeff⁻¹ * ti.2.2
  let eTilde : ℚ[X] := C ti.1.leadingCoeff⁻¹ * ti.1
  let xSol : Fin nu ⊕ Fin nv → ℚ :=
    Sum.elim (fun a => uTilde.coeff a) (fun b => vTilde.coeff b)
  have hxSol : polyFromFin (xSol ∘ Sum.inl) * FQ₀ + polyFromFin (xSol ∘ Sum.inr) * FQ₁ =
      eTilde := by
    rw [show polyFromFin (xSol ∘ Sum.inl) = uTilde from polyFromFin_eq_of_natDegree_lt _ <| by
        rw [natDegree_C_mul (inv_ne_zero hci0), hu_deg]; omega,
      show polyFromFin (xSol ∘ Sum.inr) = vTilde from polyFromFin_eq_of_natDegree_lt _ <| by
        rw [natDegree_C_mul (inv_ne_zero hci0), hv_deg]; omega]
    linear_combination C ti.1.leadingCoeff⁻¹ * hbez
  have hxSol_sys : (S.map (algebraMap ℤ ℚ)) *ᵥ xSol = (algebraMap ℤ ℚ) ∘ rhs := by
    ext r
    refine (hcomb xSol (d + r)).trans ?_
    rw [hxSol, coeff_C_mul, Function.comp_apply]
    by_cases hr0 : r.val = 0
    · simp only [rhs, hr0, ↓reduceIte, map_one, add_zero, d, coeff_natDegree,
        inv_mul_cancel₀ hci0]
    · simp only [rhs, hr0, ↓reduceIte, map_zero, coeff_eq_zero_of_natDegree_lt
        (show d < d + r by omega), mul_zero]
  -- Uniqueness: `u F₀ + v F₁` of degree `< d` with `deg u < nu`, `deg v < nv` forces `u = v = 0`.
  have hinj : ∀ z, (S.map (algebraMap ℤ ℚ)) *ᵥ z = 0 → z = 0 := by
    intro z hz
    set u := polyFromFin (z ∘ Sum.inl)
    set v := polyFromFin (z ∘ Sum.inr)
    have hu_le : u.natDegree ≤ nu - 1 := natDegree_polyFromFin_le _
    have hv_le : v.natDegree ≤ nv - 1 := natDegree_polyFromFin_le _
    have hW_top : (u * FQ₀ + v * FQ₁).natDegree ≤ d₀ + d₁ - δ := natDegree_add_le_of_degree_le
      (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
    have hW : ∀ m, d ≤ m → (u * FQ₀ + v * FQ₁).coeff m = 0 := fun m hm => by
      rcases le_or_gt m (d₀ + d₁ - δ) with hmD | hmD
      · obtain ⟨r, rfl⟩ : ∃ r, m = d + r := ⟨m - d, by omega⟩
        exact (hcomb z _).symm.trans (congrFun hz ⟨r, by omega⟩)
      · exact coeff_eq_zero_of_natDegree_lt (hW_top.trans_lt hmD)
    have hWd : (u * FQ₀ + v * FQ₁).natDegree ≤ d :=
      natDegree_le_iff_coeff_eq_zero.2 fun m hm => hW m hm.le
    -- `(u Ṽ - v Ũ) F₀ = Ṽ W - v E` has degree `< d₀`, so `u Ṽ = v Ũ`.
    have huv : u * ti.2.2 = v * ti.2.1 := by
      by_contra hne
      have hdeg := natDegree_mul (sub_ne_zero.2 hne) h0
      rw [show (u * ti.2.2 - v * ti.2.1) * FQ₀ = ti.2.2 * (u * FQ₀ + v * FQ₁) - v * ti.1 by
        linear_combination -v * hbez] at hdeg
      have := (natDegree_sub_le _ _).trans_lt (max_lt (natDegree_mul_le.trans_lt
          (show ti.2.2.natDegree + (u * FQ₀ + v * FQ₁).natDegree < d₀ by omega))
        (natDegree_mul_le.trans_lt (show v.natDegree + ti.1.natDegree < d₀ by omega)))
      omega
    -- Since `Ũ' Ṽ - Ũ Ṽ' = 1`, `v = Ṽ q` with `deg q ≤ 0`, so `(u, v) = c (Ũ, Ṽ)` and `W = c E`.
    have hv_fac : v = ti.2.2 * (ti1.2.1 * v - ti1.2.2 * u) := by
      linear_combination -v * hdet_prev + ti1.2.2 * huv
    obtain ⟨c, hc⟩ : ∃ c, ti1.2.1 * v - ti1.2.2 * u = C c := ⟨_, eq_C_of_natDegree_eq_zero <| by
      rcases eq_or_ne (ti1.2.1 * v - ti1.2.2 * u) 0 with h | h
      · rw [h, natDegree_zero]
      · have := natDegree_mul hv0 h
        rw [← hv_fac] at this
        omega⟩
    rw [hc] at hv_fac
    have hu_fac : u = ti.2.1 * C c :=
      mul_right_cancel₀ hv0 (by linear_combination huv + ti.2.1 * hv_fac)
    have hc0 : c = 0 := by
      simpa only [show u * FQ₀ + v * FQ₁ = C c * ti.1 by
          linear_combination FQ₀ * hu_fac + FQ₁ * hv_fac + C c * hbez,
        coeff_C_mul, d, coeff_natDegree, mul_eq_zero, hci0, or_false] using hW d le_rfl
    simp only [hc0, C_0, mul_zero] at hu_fac hv_fac
    ext (a | b)
    exacts [congrFun (eq_zero_of_polyFromFin_eq_zero hu_fac) a,
      congrFun (eq_zero_of_polyFromFin_eq_zero hv_fac) b]
  obtain ⟨dDet, nums, hdDet0, hdDet_le, hnums_le, hxSol_rep⟩ :=
    exists_cramer_rep_of_inj_mulVec S rhs (fun r j => hB j _) hrhs xSol hxSol_sys hinj
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hdDet_le hnums_le
  have hN : nu + nv ≤ 2 * (d₀ + 1) := by omega
  have hNM : ((nu + nv) * H) ^ (nu + nv) ≤ M :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right H hN) _).trans
      (Nat.pow_le_pow_right (Nat.mul_pos (by omega) hH) hN)
  have hvT : ti.2.2.leadingCoeff / ti.1.leadingCoeff =
      nums (Sum.inr ⟨d₀ - δ, by omega⟩) / dDet := by
    rw [div_eq_inv_mul, ← coeff_natDegree (p := ti.2.2), hv_deg, ← coeff_C_mul]
    exact hxSol_rep (Sum.inr ⟨d₀ - δ, by omega⟩)
  obtain ⟨hv_num, hv_den⟩ := rat_num_den_le_of_eq_div hdDet0 hvT
  refine ⟨hv_num.trans ((hnums_le _).trans hNM), hv_den.trans (hdDet_le.trans hNM),
    dDet, ∑ j, C (nums j) * B j, hdDet0, hdDet_le.trans hNM, fun r => ?_, fun r => ?_⟩
  · simp only [finsetSum_coeff, coeff_C_mul]
    refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (M * H) fun j _ => ?_).trans
      ?_)
    · rw [Int.natAbs_mul]
      exact Nat.mul_le_mul ((hnums_le j).trans hNM) (hB j r)
    · simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, smul_eq_mul, ← mul_assoc]
      exact Nat.mul_le_mul_right H (Nat.mul_le_mul_right M hN)
  · rw [← show _ = C ti.1.leadingCoeff⁻¹ * ti.1 from hxSol, ← hcomb]
    simp only [hxSol_rep, finsetSum_coeff, coeff_C_mul, Int.cast_sum, Int.cast_mul,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [eq_intCast]; ring

/-! ### Part 4: Leading-coefficient telescoping and `hasCoeffBitBound_of_mem_sturmSeqList` -/

/-- Explicit polynomial bit-length upper bound `8 * (n + 1) ^ 3 * (B + 1)` on every entry of
`sturmSeqList cs` when `cs.length = n` and `HasCoeffBitBound B cs`. -/
@[expose] def sturmBitBound (n B : ℕ) : ℕ :=
  8 * (n + 1) ^ 3 * (B + 1)

private theorem bezoutSturm_leadingCoeff_bound {F₀ F₁ : ℤ[X]} {H : ℕ} (hH : 1 ≤ H)
    (hF₀ : ∀ m, Int.natAbs (F₀.coeff m) ≤ H) (hF₁ : ∀ m, Int.natAbs (F₁.coeff m) ≤ H)
    (h0 : F₀.map (algebraMap ℤ ℚ) ≠ 0)
    (hd10 : (F₁.map (algebraMap ℤ ℚ)).natDegree < (F₀.map (algebraMap ℤ ℚ)).natDegree)
    {k : ℕ} (hpos : ∀ r ≤ k, (bezoutSturm (F₀.map (algebraMap ℤ ℚ))
      (F₁.map (algebraMap ℤ ℚ)) r).1 ≠ 0) :
    let FQ₀ := F₀.map (algebraMap ℤ ℚ)
    let FQ₁ := F₁.map (algebraMap ℤ ℚ)
    let n := FQ₀.natDegree + 1
    let M := (2 * n * H) ^ (2 * n)
    ∀ i ≤ k,
      Int.natAbs (bezoutSturm FQ₀ FQ₁ i).1.leadingCoeff.num ≤ H * M ^ i ∧
      (bezoutSturm FQ₀ FQ₁ i).1.leadingCoeff.den ≤ H * M ^ i := by
  dsimp only
  set FQ₀ := F₀.map (algebraMap ℤ ℚ)
  set FQ₁ := F₁.map (algebraMap ℤ ℚ)
  set n := FQ₀.natDegree + 1
  set M := (2 * n * H) ^ (2 * n)
  have hHM_ge : H ≤ M :=
    (Nat.le_mul_of_pos_left H (by omega)).trans (Nat.le_self_pow (by omega) (2 * n * H))
  have hM_ge1 : 1 ≤ M := hH.trans hHM_ge
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hik
    rcases i with _ | _ | j
    · simp only [bezoutSturm, pow_zero, mul_one, FQ₀, leadingCoeff, coeff_map, eq_intCast,
        Rat.num_intCast, Rat.den_intCast]
      exact ⟨hF₀ _, hH⟩
    · simp only [bezoutSturm, Nat.zero_add, pow_one, FQ₁, leadingCoeff, coeff_map, eq_intCast,
        Rat.num_intCast, Rat.den_intCast]
      exact ⟨(hF₁ _).trans (Nat.le_mul_of_pos_right H hM_ge1),
        hH.trans (Nat.le_mul_of_pos_right H hM_ge1)⟩
    · have hj_prev := ih j (by omega) (by omega)
      obtain ⟨_, _, hv_ne, _, hlc_rel⟩ := bezoutSturm_uv_props hd10 hpos (j + 2) (by omega) hik
      set tj := bezoutSturm FQ₀ FQ₁ j
      set tj1 := bezoutSturm FQ₀ FQ₁ (j + 1)
      set tj2 := bezoutSturm FQ₀ FQ₁ (j + 2)
      have hlc_rel' :
          tj2.2.2.leadingCoeff * tj1.1.leadingCoeff = tj.1.leadingCoeff * tj1.2.2.leadingCoeff :=
        hlc_rel
      have hcj1_ne : tj1.1.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (hpos (j + 1) (by omega))
      have hcj2_ne : tj2.1.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (hpos (j + 2) hik)
      let vT1 : ℚ := tj1.2.2.leadingCoeff / tj1.1.leadingCoeff
      let vT2 : ℚ := tj2.2.2.leadingCoeff / tj2.1.leadingCoeff
      have hvT2_ne : vT2 ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hv_ne) hcj2_ne
      have hratio : tj2.1.leadingCoeff = tj.1.leadingCoeff * (vT1 / vT2) := by
        dsimp only [vT1, vT2]
        field_simp [hcj1_ne, hcj2_ne, leadingCoeff_ne_zero.mpr hv_ne]
        linear_combination hlc_rel'
      obtain ⟨hvT2_num, hvT2_den, _⟩ :=
        normalized_bezoutSturm_cramer hH hF₀ hF₁ h0 hd10 hpos (by omega : 2 ≤ j + 2) hik
      have hvT1_bound : Int.natAbs vT1.num ≤ M ∧ vT1.den ≤ M := by
        rcases j with _ | j'
        · have hv1_eq : vT1 = ((1 : ℤ) : ℚ) / ((F₁.coeff FQ₁.natDegree : ℤ) : ℚ) := by
            dsimp only [vT1, tj1, bezoutSturm, FQ₁]
            rw [leadingCoeff_one, leadingCoeff, coeff_map, eq_intCast, Int.cast_one]
          have hc1_ne : F₁.coeff FQ₁.natDegree ≠ 0 := fun h0' => hcj1_ne <| by
            dsimp only [tj1, bezoutSturm, FQ₁]; rw [leadingCoeff, coeff_map, h0', map_zero]
          obtain ⟨hn1, hd1⟩ := rat_num_den_le_of_eq_div hc1_ne hv1_eq
          exact ⟨hn1.trans hM_ge1, (hd1.trans (hF₁ _)).trans hHM_ge⟩
        · exact (normalized_bezoutSturm_cramer hH hF₀ hF₁ h0 hd10 hpos (by omega : 2 ≤ j' + 2)
            (by omega)).imp_right And.left
      rw [hratio]
      obtain ⟨hn, hd⟩ :=
        rat_mul_div_num_den_le hvT2_ne hj_prev hvT1_bound ⟨hvT2_num, hvT2_den⟩
      have hpow_eq : H * M ^ j * M ^ 2 = H * M ^ (j + 2) := by rw [pow_add]; ring
      exact ⟨hn.trans_eq hpow_eq, hd.trans_eq hpow_eq⟩

/-- **Polynomial coefficient bit-length bound for rational Sturm sequences**: if `cs : List ℚ`
satisfies `HasCoeffBitBound B cs`, then every polynomial `f ∈ sturmSeqList cs` satisfies
`HasCoeffBitBound (sturmBitBound cs.length B) f`. -/
theorem hasCoeffBitBound_of_mem_sturmSeqList {B : ℕ} {cs : List ℚ} (hB : HasCoeffBitBound B cs)
    {f : List ℚ} (hf : f ∈ sturmSeqList cs) :
    HasCoeffBitBound (sturmBitBound cs.length B) f := by
  classical
  let pList := CoeffList.trim cs
  have hp_ne_nil : pList ≠ [] := fun hnil => by
    simp only [sturmSeqList, show CoeffList.trim cs = [] from hnil, List.isEmpty_nil, ↓reduceIte,
      List.not_mem_nil] at hf
  have hP₀_ne : ofCoeffList pList ≠ 0 :=
    (CoeffList.isTrimmed_trim cs).ofCoeffList_ne_zero hp_ne_nil
  let n := cs.length
  have hp_len : pList.length ≤ n := CoeffList.length_trim_le cs
  have hn_pos : 1 ≤ n := (List.length_pos_of_ne_nil hp_ne_nil).trans_le hp_len
  have hpB : HasCoeffBitBound B pList := hB.trim
  let D := (clearDenomsList pList).1
  let ns := (clearDenomsList pList).2
  have hD_pos : 1 ≤ D := one_le_clearDenomsList_fst pList
  have hD_le : D ≤ 2 ^ (n * B) :=
    (lcmDens_le_of_bitBound hpB).trans
      (Nat.pow_le_pow_right zero_lt_two (Nat.mul_le_mul_right B hp_len))
  let F₀ : ℤ[X] := ofCoeffList ns
  let F₁ : ℤ[X] := derivative F₀
  let FQ₀ : ℚ[X] := F₀.map (algebraMap ℤ ℚ)
  let FQ₁ : ℚ[X] := F₁.map (algebraMap ℤ ℚ)
  have hFQ₀_eq : FQ₀ = C (D : ℚ) * ofCoeffList pList := by
    simpa only [FQ₀, F₀, D, ns] using ofCoeffList_clearDenomsList pList
  have hFQ₁_eq : FQ₁ = C (D : ℚ) * derivative (ofCoeffList pList) := by
    dsimp only [FQ₁, F₁]
    rw [← Polynomial.derivative_map, show F₀.map (algebraMap ℤ ℚ) = FQ₀ from rfl, hFQ₀_eq,
      derivative_C_mul]
  have hDQ_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hFQ₀_ne : FQ₀ ≠ 0 := by rw [hFQ₀_eq]; exact mul_ne_zero (C_ne_zero.mpr hDQ_ne) hP₀_ne
  have hdeg_FQ₀ : FQ₀.natDegree < n := by
    rw [hFQ₀_eq, natDegree_C_mul hDQ_ne]
    have hdeg := CoeffList.length_trim_eq_natDegree_add_one
      (mt (CoeffList.trim_eq_nil_iff cs).mpr hp_ne_nil)
    change pList.length = (ofCoeffList cs).natDegree + 1 at hdeg
    rw [show ofCoeffList pList = ofCoeffList cs from CoeffList.ofCoeffList_trim cs]
    omega
  let eH := n + (n + 1) * B
  have hDH_exp : n * B ≤ eH := by dsimp only [eH]; rw [Nat.add_one_mul]; omega
  generalize hH_def : 2 ^ eH = H
  have hH_pos : 1 ≤ H := hH_def ▸ Nat.one_le_pow eH 2 zero_lt_two
  have hn_two_pow : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have hF₀_coeff : ∀ m, Int.natAbs (F₀.coeff m) ≤ 2 ^ ((n + 1) * B) := fun m => by
    dsimp only [F₀]
    rw [coeff_ofCoeffList]
    by_cases hm : m < ns.length
    · rw [List.getD_eq_getElem _ _ hm]
      have hm' : m < pList.length := by
        simpa only [ns, clearDenomsList, List.length_map] using hm
      have hget : ns[m] = (pList[m]).num * ((D / (pList[m]).den : ℕ) : ℤ) := by
        simp only [ns, clearDenomsList, List.getElem_map, D]
      rw [hget, Int.natAbs_mul, Int.natAbs_natCast, show (n + 1) * B = B + n * B by ring, pow_add]
      exact Nat.mul_le_mul (hpB pList[m] (List.getElem_mem hm')).1
        ((Nat.div_le_self D (pList[m]).den).trans hD_le)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  have hF₀_H : ∀ m, Int.natAbs (F₀.coeff m) ≤ H := fun m =>
    hH_def ▸ (hF₀_coeff m).trans (Nat.pow_le_pow_right zero_lt_two (by dsimp only [eH]; omega))
  have hF₁_H : ∀ m, Int.natAbs (F₁.coeff m) ≤ H := fun m => by
    dsimp only [F₁]
    rw [coeff_derivative]
    by_cases hm1 : m + 1 < ns.length
    · have hns_len : ns.length = pList.length := by simp only [ns, clearDenomsList, List.length_map]
      have hm1_le : m + 1 ≤ n := by omega
      have hcast : F₀.coeff (m + 1) * ((m : ℤ) + 1) = F₀.coeff (m + 1) * ((m + 1 : ℕ) : ℤ) := by
        push_cast; rfl
      rw [hcast, Int.natAbs_mul, Int.natAbs_natCast]
      calc Int.natAbs (F₀.coeff (m + 1)) * (m + 1)
          ≤ 2 ^ ((n + 1) * B) * n := Nat.mul_le_mul (hF₀_coeff (m + 1)) hm1_le
        _ ≤ 2 ^ ((n + 1) * B) * 2 ^ n := Nat.mul_le_mul_left _ hn_two_pow
        _ = H := by rw [← hH_def]; dsimp only [eH]; rw [← pow_add, add_comm]
    · have hzero : F₀.coeff (m + 1) = 0 := by
        dsimp only [F₀]; rw [coeff_ofCoeffList, List.getD_eq_default _ _ (by omega)]
      rw [hzero, zero_mul]; exact Nat.zero_le H
  have hf_poly_mem : ofCoeffList f ∈
      Polynomial.sturmSeq (ofCoeffList cs) (derivative (ofCoeffList cs)) := by
    rw [← sturmSeqList_map_ofCoeffList cs]; exact List.mem_map_of_mem hf
  rw [← CoeffList.ofCoeffList_trim cs] at hf_poly_mem
  have hscaled_mem : C (D : ℚ) * ofCoeffList f ∈ Polynomial.sturmSeq FQ₀ FQ₁ := by
    rw [hFQ₀_eq, hFQ₁_eq, Polynomial.sturmSeq_mul_left (C_ne_zero.mpr hDQ_ne)]
    exact List.mem_map_of_mem hf_poly_mem
  obtain ⟨i, hsi, hpos⟩ := mem_sturmSeq_exists_bezoutSturm hFQ₀_ne hscaled_mem
  let n0 := FQ₀.natDegree + 1
  let M0 := (2 * n0 * H) ^ (2 * n0)
  have hn0_le : n0 ≤ n := by omega
  let eM := 2 * n * (n + 1 + eH)
  generalize hP_def : 2 ^ eM = P2
  have hP2_pos : 1 ≤ P2 := hP_def ▸ Nat.one_le_pow eM 2 zero_lt_two
  have hM0_le : M0 ≤ P2 := by
    rw [← hP_def]
    have hbase : 2 * n0 * H ≤ 2 ^ (n + 1 + eH) := by
      calc 2 * n0 * H
          ≤ 2 * n * H := Nat.mul_le_mul_right H (Nat.mul_le_mul_left 2 hn0_le)
        _ ≤ 2 * 2 ^ n * 2 ^ eH := by
            rw [← hH_def]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hn_two_pow)
        _ = 2 ^ (n + 1 + eH) := by rw [show 2 * 2 ^ n = 2 ^ (n + 1) by ring, ← pow_add]
    calc M0 ≤ (2 ^ (n + 1 + eH)) ^ (2 * n0) := Nat.pow_le_pow_left hbase _
      _ ≤ (2 ^ (n + 1 + eH)) ^ (2 * n) :=
          Nat.pow_le_pow_right (Nat.one_le_pow _ 2 zero_lt_two) (Nat.mul_le_mul_left 2 hn0_le)
      _ = 2 ^ eM := by dsimp only [eM]; rw [← pow_mul, mul_comm]
  have hEi_coeff : ∀ r,
      let qr := ((bezoutSturm FQ₀ FQ₁ i).1).coeff r
      Int.natAbs qr.num ≤ 2 * n * H ^ 2 * P2 ^ (n + 1) ∧
      qr.den ≤ 2 * n * H ^ 2 * P2 ^ (n + 1) := by
    intro r
    dsimp only
    have hK_ge_H : H ≤ 2 * n * H ^ 2 * P2 ^ (n + 1) :=
      calc H ≤ H * (2 * n * H * P2 ^ (n + 1)) := Nat.le_mul_of_pos_right H
            (Nat.mul_pos (Nat.mul_pos (by omega) hH_pos) (Nat.pow_pos hP2_pos))
        _ = _ := by ring
    rcases i with _ | _ | j
    · simp only [bezoutSturm, FQ₀, coeff_map, eq_intCast, Rat.num_intCast, Rat.den_intCast]
      exact ⟨(hF₀_H r).trans hK_ge_H, hH_pos.trans hK_ge_H⟩
    · simp only [bezoutSturm, FQ₁, coeff_map, eq_intCast, Rat.num_intCast, Rat.den_intCast]
      exact ⟨(hF₁_H r).trans hK_ge_H, hH_pos.trans hK_ge_H⟩
    · have hFQ₁_ne : FQ₁ ≠ 0 := hpos 1 (by omega)
      have hd10 : FQ₁.natDegree < FQ₀.natDegree := by
        have hF1_ne : F₁ ≠ 0 := fun h0 => hFQ₁_ne (by simp only [FQ₁, h0, Polynomial.map_zero])
        have hdeg0 : FQ₀.natDegree = F₀.natDegree :=
          natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) F₀
        have hdeg1 : FQ₁.natDegree = F₁.natDegree :=
          natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) F₁
        rw [hdeg0, hdeg1]
        exact natDegree_derivative_lt fun hd0 =>
          hF1_ne (by dsimp only [F₁]; rw [eq_C_of_natDegree_eq_zero hd0, derivative_C])
      have hi_le_d0 : j + 2 ≤ FQ₀.natDegree := by
        have := bezoutSturm_index_le_natDegree hd10 hpos (j + 2) le_rfl; omega
      have hi_le_n : j + 2 ≤ n := by omega
      obtain ⟨hci_num, hci_den⟩ :=
        bezoutSturm_leadingCoeff_bound hH_pos hF₀_H hF₁_H hFQ₀_ne hd10 hpos (j + 2) le_rfl
      obtain ⟨_, _, dDet, EInt, hdDet0, hdDet_le, hEInt_le, heT_rep⟩ :=
        normalized_bezoutSturm_cramer hH_pos hF₀_H hF₁_H hFQ₀_ne hd10 hpos (by omega : 2 ≤ j + 2)
          le_rfl
      set ti := bezoutSturm FQ₀ FQ₁ (j + 2)
      set ci := ti.1.leadingCoeff
      have hci_ne : ci ≠ 0 := leadingCoeff_ne_zero.mpr (hpos (j + 2) le_rfl)
      have hqr_eq : ti.1.coeff r =
          ((ci.num * EInt.coeff r : ℤ) : ℚ) / (((ci.den : ℤ) * dDet : ℤ) : ℚ) := by
        have hmul_c : ti.1.coeff r = ci * (C ci⁻¹ * ti.1).coeff r := by
          rw [coeff_C_mul, ← mul_assoc, mul_inv_cancel₀ hci_ne, one_mul]
        rw [hmul_c, heT_rep r]
        conv_lhs => rw [← Rat.num_div_den ci]
        push_cast
        field_simp [Nat.cast_ne_zero.mpr ci.den_nz, Int.cast_ne_zero.mpr hdDet0]
      have hdenZ_ne : (ci.den : ℤ) * dDet ≠ 0 :=
        mul_ne_zero (Int.natCast_ne_zero.mpr ci.den_nz) hdDet0
      obtain ⟨hn_r, hd_r⟩ := rat_num_den_le_of_eq_div hdenZ_ne hqr_eq
      have hci_pow_le : H * M0 ^ (j + 2) ≤ H * P2 ^ n := Nat.mul_le_mul_left H
        ((Nat.pow_le_pow_left hM0_le _).trans (Nat.pow_le_pow_right hP2_pos hi_le_n))
      have hn_bound : Int.natAbs (ci.num * EInt.coeff r) ≤ 2 * n * H ^ 2 * P2 ^ (n + 1) := by
        rw [Int.natAbs_mul]
        calc Int.natAbs ci.num * Int.natAbs (EInt.coeff r)
            ≤ (H * P2 ^ n) * (2 * n0 * M0 * H) :=
              Nat.mul_le_mul (hci_num.trans hci_pow_le) (hEInt_le r)
          _ ≤ (H * P2 ^ n) * (2 * n * P2 * H) :=
              Nat.mul_le_mul_left _
                (Nat.mul_le_mul_right H
                  (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn0_le) hM0_le))
          _ = 2 * n * H ^ 2 * P2 ^ (n + 1) := by rw [pow_succ]; ring
      have hd_bound : Int.natAbs ((ci.den : ℤ) * dDet) ≤ 2 * n * H ^ 2 * P2 ^ (n + 1) := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        have h1H : 1 ≤ 2 * n * H := Nat.mul_pos (by omega) hH_pos
        calc ci.den * Int.natAbs dDet
            ≤ (H * P2 ^ n) * P2 :=
              Nat.mul_le_mul (hci_den.trans hci_pow_le) (hdDet_le.trans hM0_le)
          _ = 1 * H * P2 ^ (n + 1) := by rw [pow_succ]; ring
          _ ≤ (2 * n * H) * H * P2 ^ (n + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right H h1H)
          _ = 2 * n * H ^ 2 * P2 ^ (n + 1) := by ring
      exact ⟨hn_r.trans hn_bound, hd_r.trans hd_bound⟩
  intro q hq
  obtain ⟨r, hr_lt, rfl⟩ := List.mem_iff_getElem.mp hq
  have hcoeff_f : f[r] = (ofCoeffList f).coeff r := by
    rw [coeff_ofCoeffList, List.getD_eq_getElem _ _ hr_lt]
  have hcoeff_rel : (ofCoeffList f).coeff r = ((bezoutSturm FQ₀ FQ₁ i).1).coeff r / (D : ℚ) := by
    have hc := congrArg (fun p => p.coeff r) hsi
    rw [coeff_C_mul] at hc
    exact (eq_div_iff hDQ_ne).mpr (by rw [mul_comm]; exact hc)
  obtain ⟨hnum_Ei, hden_Ei⟩ := hEi_coeff r
  set qr := ((bezoutSturm FQ₀ FQ₁ i).1).coeff r
  have hdivD_eq : qr / (D : ℚ) = (qr.num : ℚ) / (((qr.den : ℤ) * (D : ℤ) : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den qr]
    push_cast
    rw [div_div]
  have hdenD_ne : (qr.den : ℤ) * (D : ℤ) ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.mpr qr.den_nz) (Int.natCast_ne_zero.mpr (by omega))
  obtain ⟨hnum_f, hden_f⟩ := rat_num_den_le_of_eq_div hdenD_ne hdivD_eq
  rw [hcoeff_f, hcoeff_rel]
  let Kbig := 2 * n * H ^ 3 * P2 ^ (n + 1)
  have hKbig_le : Kbig ≤ 2 ^ sturmBitBound n B := by
    have hpow_form : Kbig ≤ 2 ^ (n + 1 + 3 * eH + (n + 1) * eM) := by
      dsimp only [Kbig]
      rw [← hH_def, ← hP_def]
      calc 2 * n * (2 ^ eH) ^ 3 * (2 ^ eM) ^ (n + 1)
          ≤ 2 * 2 ^ n * (2 ^ eH) ^ 3 * (2 ^ eM) ^ (n + 1) :=
            Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hn_two_pow))
        _ = 2 ^ (n + 1 + 3 * eH + (n + 1) * eM) := by
            rw [(pow_succ' 2 n).symm, ← pow_mul, ← pow_mul, mul_comm eH 3, mul_comm eM (n + 1),
              ← pow_add, ← pow_add]
    refine hpow_form.trans (Nat.pow_le_pow_right zero_lt_two ?_)
    have heH_le : n + 1 + eH ≤ 2 * (n + 1) * (B + 1) := by dsimp only [eH]; nlinarith
    have heM_le : eM ≤ 4 * (n + 1) ^ 2 * (B + 1) := by
      calc eM = 2 * n * (n + 1 + eH) := rfl
        _ ≤ 2 * (n + 1) * (2 * (n + 1) * (B + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_succ n)) heH_le
        _ = 4 * (n + 1) ^ 2 * (B + 1) := by ring
    dsimp only [sturmBitBound]
    nlinarith [Nat.pow_le_pow_left hn_pos 2]
  have hnum_K : Int.natAbs qr.num ≤ Kbig :=
    hnum_Ei.trans ((Nat.le_mul_of_pos_left _ hH_pos).trans_eq (by dsimp only [Kbig]; ring))
  have hden_K : Int.natAbs ((qr.den : ℤ) * (D : ℤ)) ≤ Kbig := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    have hDH : D ≤ H :=
      hH_def ▸ hD_le.trans (Nat.pow_le_pow_right zero_lt_two hDH_exp)
    exact (Nat.mul_le_mul hden_Ei hDH).trans_eq (by dsimp only [Kbig]; ring)
  exact ⟨(hnum_f.trans hnum_K).trans hKbig_le, (hden_f.trans hden_K).trans hKbig_le⟩

/-! ### Part 5: Unconditional active Sturm-interval count bound -/

private noncomputable def rootsInIntervals (P : ℝ[X]) : List (ℚ × ℚ) → Finset ℝ
  | [] => ∅
  | p :: ps =>
    P.roots.toFinset.filter (fun r => (p.1 : ℝ) < r ∧ r ≤ (p.2 : ℝ)) ∪ rootsInIntervals P ps

private theorem mem_rootsInIntervals {P : ℝ[X]} {r : ℝ} :
    ∀ {L : List (ℚ × ℚ)}, r ∈ rootsInIntervals P L →
      r ∈ P.roots.toFinset ∧ ∃ p ∈ L, (p.1 : ℝ) < r ∧ r ≤ (p.2 : ℝ)
  | [], h => by simp only [rootsInIntervals, Finset.notMem_empty] at h
  | p :: ps, h => by
    simp only [rootsInIntervals, Finset.mem_union, Finset.mem_filter] at h
    rcases h with ⟨hr, hp⟩ | htail
    · exact ⟨hr, p, List.mem_cons_self, hp⟩
    · obtain ⟨hr, q, hq, hqr⟩ := mem_rootsInIntervals htail
      exact ⟨hr, q, List.mem_cons_of_mem p hq, hqr⟩

private theorem card_rootsInIntervals_ge (P : ℝ[X]) :
    ∀ (L : List (ℚ × ℚ)),
      (∀ p ∈ L, 2 ≤ (P.roots.toFinset.filter (fun r => (p.1 : ℝ) < r ∧ r ≤ (p.2 : ℝ))).card) →
      L.Pairwise (fun p q => p.2 ≤ q.1) →
      2 * L.length ≤ (rootsInIntervals P L).card
  | [], _, _ => Nat.zero_le _
  | p :: ps, hcard, hpair => by
    rw [List.pairwise_cons] at hpair
    obtain ⟨hhead, htail_pair⟩ := hpair
    have ih := card_rootsInIntervals_ge P ps
      (fun q hq => hcard q (List.mem_cons_of_mem p hq)) htail_pair
    let Sp := P.roots.toFinset.filter (fun r => (p.1 : ℝ) < r ∧ r ≤ (p.2 : ℝ))
    have hdisj : Disjoint Sp (rootsInIntervals P ps) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Sp, Finset.mem_filter] at hr1
      obtain ⟨_, q, hq, hqr⟩ := mem_rootsInIntervals hr2
      have hpq : (p.2 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hhead q hq
      linarith [hr1.2.2, hqr.1]
    simp only [rootsInIntervals, List.length_cons]
    change 2 * (ps.length + 1) ≤ (Sp ∪ rootsInIntervals P ps).card
    rw [Finset.card_union_of_disjoint hdisj]
    have hp2 : 2 ≤ Sp.card := hcard p List.mem_cons_self
    omega

/-- **Active Sturm-interval count bound**: for any coefficient list `cs : List ℚ` (including
non-squarefree polynomials) and any pairwise-disjoint ordered list `L : List (ℚ × ℚ)` of intervals
`(u, v]` on each of which `sturmVariationsList (sturmSeqList cs)` drops by at least `2`,
`L.length ≤ 2 * cs.length`. -/
theorem card_active_sturm_intervals_le (cs : List ℚ) (L : List (ℚ × ℚ))
    (hmem : ∀ p ∈ L, p.1 < p.2 ∧
      2 ≤ sturmVariationsList (sturmSeqList cs) p.1 - sturmVariationsList (sturmSeqList cs) p.2)
    (hpair : L.Pairwise (fun p q => p.2 ≤ q.1)) :
    L.length ≤ 2 * cs.length := by
  classical
  by_cases hcs0 : ofCoeffList cs = 0
  · cases L with
    | nil => simp only [List.length_nil, Nat.zero_le]
    | cons p ps =>
      have hseq : sturmSeqList cs = [] := by
        have ht : CoeffList.trim cs = [] := (CoeffList.trim_eq_nil_iff cs).mpr hcs0
        simp only [sturmSeqList, ht, List.isEmpty_nil, ↓reduceIte]
      have hp := (hmem p List.mem_cons_self).2
      simp only [hseq, sturmVariationsList, List.map_nil, List.signVariations_nil,
        Nat.sub_self] at hp
      omega
  · let P : ℝ[X] := (ofCoeffList cs).map (algebraMap ℚ ℝ)
    have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hcs0
    have hP_deg_lt : P.natDegree < cs.length := by
      rw [natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
      have h1 := CoeffList.length_trim_eq_natDegree_add_one hcs0
      have h2 := CoeffList.length_trim_le cs
      omega
    set g := EuclideanDomain.gcd P (derivative P)
    have hg0 : g ≠ 0 := fun h0 => hP0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have hg_deg : g.natDegree ≤ P.natDegree :=
      Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left P (derivative P)) hP0
    let isGcdRoot : ℚ × ℚ → Bool := fun p => decide (g.eval (p.2 : ℝ) = 0)
    let L₁ := L.filter isGcdRoot
    let L₂ := L.filter (fun p => !isGcdRoot p)
    have hlen_sum : L₁.length + L₂.length = L.length := by
      have h := (List.length_eq_countP_add_countP isGcdRoot (l := L)).symm
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at h
      have hnot : (fun a => decide ¬isGcdRoot a = true) = fun p => !isGcdRoot p :=
        funext fun a => by cases isGcdRoot a <;> rfl
      rwa [hnot] at h
    have hL_snd_lt : L.Pairwise (fun p q => (p.2 : ℝ) < (q.2 : ℝ)) := by
      refine List.Pairwise.imp_of_mem ?_ hpair
      intro p q hp hq hpq
      have hq_lt : (q.1 : ℝ) < (q.2 : ℝ) := Rat.cast_lt.mpr (hmem q hq).1
      have hpq_r : (p.2 : ℝ) ≤ (q.1 : ℝ) := Rat.cast_le.mpr hpq
      linarith
    have hL1_nodup : (L₁.map (fun p : ℚ × ℚ => (p.2 : ℝ))).Nodup :=
      ((List.Pairwise.sublist List.filter_sublist hL_snd_lt).map
        (fun p : ℚ × ℚ => (p.2 : ℝ)) (fun _ _ h => h)).imp ne_of_lt
    have hL1_le : L₁.length ≤ cs.length := by
      have hsub : (L₁.map (fun p : ℚ × ℚ => (p.2 : ℝ))).toFinset ⊆ g.roots.toFinset := by
        intro r hr
        rw [List.mem_toFinset, List.mem_map] at hr
        obtain ⟨p, hp, rfl⟩ := hr
        simp only [L₁, List.mem_filter, isGcdRoot, decide_eq_true_eq] at hp
        exact Multiset.mem_toFinset.mpr ((mem_roots hg0).mpr hp.2)
      have hcard1 : L₁.length = (L₁.map (fun p : ℚ × ℚ => (p.2 : ℝ))).toFinset.card := by
        rw [List.toFinset_card_of_nodup hL1_nodup, List.length_map]
      have hcard_g : g.roots.toFinset.card ≤ cs.length :=
        (Multiset.toFinset_card_le g.roots).trans
          ((card_roots' g).trans (hg_deg.trans hP_deg_lt.le))
      exact (hcard1 ▸ Finset.card_le_card hsub).trans hcard_g
    have hL2_le : L₂.length ≤ cs.length := by
      have hL2_pair : L₂.Pairwise (fun p q => p.2 ≤ q.1) :=
        List.Pairwise.sublist (List.filter_sublist) hpair
      have hL2_card : ∀ p ∈ L₂,
          2 ≤ (P.roots.toFinset.filter (fun r => (p.1 : ℝ) < r ∧ r ≤ (p.2 : ℝ))).card := by
        intro p hp
        simp only [L₂, List.mem_filter, isGcdRoot, Bool.not_eq_true', decide_eq_false_iff_not] at hp
        obtain ⟨hpL, hgv⟩ := hp
        obtain ⟨huv, hdrop⟩ := hmem p hpL
        rw [sturmVariationsList_eq_sturmVariations, sturmVariationsList_eq_sturmVariations] at hdrop
        change 2 ≤ sturmVariations P (p.1 : ℝ) - sturmVariations P (p.2 : ℝ) at hdrop
        have hgu : g.eval (p.1 : ℝ) ≠ 0 := by
          intro hgu0
          rw [sturmVariations_eq_zero_of_gcd_eval_eq_zero hgu0, Nat.zero_sub] at hdrop
          omega
        rw [sturmVariations_sub_eq_card_roots_Ioc_of_gcd_eval_ne_zero hP0
          (Rat.cast_le.mpr huv.le) hgu hgv] at hdrop
        exact hdrop
      have hge := card_rootsInIntervals_ge P L₂ hL2_card hL2_pair
      have hsub : rootsInIntervals P L₂ ⊆ P.roots.toFinset := fun r hr =>
        (mem_rootsInIntervals hr).1
      have hU_le : (rootsInIntervals P L₂).card ≤ cs.length :=
        (Finset.card_le_card hsub).trans
          ((Multiset.toFinset_card_le P.roots).trans ((card_roots' P).trans hP_deg_lt.le))
      omega
    omega

end Cslib.RealRoot
