/-
Copyright (c) 2026 lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Erik Demaine
-/
module
-- upstream: candidate (Mathlib, polynomial approximation)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.SignLabelPolynomial
public import CslibFrontier.Foundations.Data.Polynomial.CoeffNorm1
public import Mathlib.Data.Nat.Size
import CslibFrontier.Foundations.Algebra.Polynomial.DyadicSignProductBounds
import Mathlib.Tactic.ComputeDegree

/-!
# Uniform size bounds for integer sign labels

The degree and coefficient norm of the label depend only on the width and
the degree and coefficient norm budgets of the individual tests. Each
denominator and each cleared error term inherits the bounds on the two
compositions of the sign product.

Adapted from `ClearedSignTestBounds`, `RootLabelPolynomialBounds`, and
`FingerprintLabelBounds` in lean-canny at commit `970f28a5ecefc1327402ade16c068aa4b1b2c183`.
-/

public section

namespace Polynomial

open Finset

private theorem coeffNorm1_sq_le_two_pow {q : ℤ[X]} {k : ℕ} (hq : q.coeffNorm1 ≤ 2 ^ k) :
    (q ^ 2).coeffNorm1 ≤ 2 ^ (2 * k) :=
  (coeffNorm1_pow_le q 2).trans
    ((Nat.pow_le_pow_left hq 2).trans_eq (by rw [← pow_mul, Nat.mul_comm]))

private theorem coeffNorm1_add_le_two_pow {p q : ℤ[X]} {a b k : ℕ}
    (hp : p.coeffNorm1 ≤ 2 ^ a) (hq : q.coeffNorm1 ≤ 2 ^ b) (ha : a ≤ k) (hb : b ≤ k) :
    (p + q).coeffNorm1 ≤ 2 ^ (k + 1) :=
  (coeffNorm1_add_le p q).trans
    ((Nat.add_le_add (hp.trans (Nat.pow_le_pow_right (by decide) ha))
      (hq.trans (Nat.pow_le_pow_right (by decide) hb))).trans_eq (by rw [pow_succ, Nat.mul_two]))

private theorem coeffNorm1_sub_le_two_pow {p q : ℤ[X]} {a b k : ℕ}
    (hp : p.coeffNorm1 ≤ 2 ^ a) (hq : q.coeffNorm1 ≤ 2 ^ b) (ha : a ≤ k) (hb : b ≤ k) :
    (p - q).coeffNorm1 ≤ 2 ^ (k + 1) := by
  rw [sub_eq_add_neg]
  exact coeffNorm1_add_le_two_pow hp (by rwa [coeffNorm1_neg]) ha hb

private theorem prod_bounds {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) {K H : ℕ}
    (hf : ∀ i ∈ s, (f i).natDegree ≤ K ∧ (f i).coeffNorm1 ≤ 2 ^ H) :
    (∏ i ∈ s, f i).natDegree ≤ s.card * K ∧ (∏ i ∈ s, f i).coeffNorm1 ≤ 2 ^ (s.card * H) :=
  ⟨(natDegree_prod_le s f).trans
      ((sum_le_sum fun i hi => (hf i hi).1).trans_eq
        (by simp only [sum_const, nsmul_eq_mul, Nat.cast_id])),
    (coeffNorm1_prod_le s f).trans ((prod_le_prod fun i hi => (hf i hi).2).trans_eq
      (by rw [prod_const, ← pow_mul, Nat.mul_comm]))⟩

private theorem mul_prod_erase_bounds {k : ℕ} (i : Fin k) (q : ℤ[X]) (d : Fin k → ℤ[X])
    {K H₁ H₂ : ℕ} (hqD : q.natDegree ≤ K) (hqN : q.coeffNorm1 ≤ 2 ^ H₁)
    (hd : ∀ j, (d j).natDegree ≤ K ∧ (d j).coeffNorm1 ≤ 2 ^ H₂) (hH : H₂ ≤ H₁) :
    (q * ∏ j ∈ univ.erase i, d j).natDegree ≤ k * K ∧
      (q * ∏ j ∈ univ.erase i, d j).coeffNorm1 ≤ 2 ^ (k * H₁) := by
  have ⟨hpD, hpN⟩ := prod_bounds (univ.erase i) d fun j _ => hd j
  have hcard : (univ.erase i).card + 1 = k := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    exact Nat.sub_add_cancel (Fin.pos i)
  refine ⟨natDegree_mul_le.trans ((Nat.add_le_add hqD hpD).trans_eq ?_),
    (coeffNorm1_mul_le _ _).trans ((Nat.mul_le_mul hqN hpN).trans ?_)⟩
  · rw [Nat.add_comm, ← Nat.add_one_mul, hcard]
  · rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hH) _).trans_eq
        (by rw [Nat.add_comm, ← Nat.add_one_mul, hcard]))

private theorem sq_sub_four_mul_bounds {P Q : ℤ[X]} {D a c : ℕ}
    (hPD : P.natDegree ≤ D) (hQD : Q.natDegree ≤ 2 * D)
    (hPN : P.coeffNorm1 ≤ 2 ^ a) (hQN : Q.coeffNorm1 ≤ 2 ^ c) (hac : 2 * a ≤ c + 2) :
    (P ^ 2 - C (4 : ℤ) * Q).natDegree ≤ 2 * D ∧
      (P ^ 2 - C (4 : ℤ) * Q).coeffNorm1 ≤ 2 ^ (c + 3) := by
  refine ⟨by compute_degree!,
    coeffNorm1_sub_le_two_pow (coeffNorm1_sq_le_two_pow hPN) ?_ hac le_rfl⟩
  exact (coeffNorm1_C_mul_le 4 Q).trans ((Nat.mul_le_mul_left 4 hQN).trans_eq
    (by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add, Nat.add_comm 2]))

private theorem dyadicSignProduct_sum_sub_comp_bounds (B s : ℕ) (g : ℤ[X]) {D b : ℕ}
    (hD : g.natDegree ≤ D) (hb : g.coeffNorm1 ≤ 2 ^ b) :
    let p := dyadicSignProduct B s
    let a := p.comp g
    let a' := p.comp (-g)
    let n := 2 * s * (2 * B + 1)
    let K := n * D
    let H := n * (2 * B + 1 + b)
    ((a + a').natDegree ≤ K ∧ (a + a').coeffNorm1 ≤ 2 ^ (H + 1)) ∧
      ((a - a').natDegree ≤ K ∧ (a - a').coeffNorm1 ≤ 2 ^ (H + 1)) := by
  intro p a a' n K H
  have ⟨hpD, hpN⟩ : a.natDegree ≤ K ∧ a.coeffNorm1 ≤ 2 ^ H :=
    dyadicSignProduct_comp_bounds B s g hD hb
  have ⟨hnD, hnN⟩ : a'.natDegree ≤ K ∧ a'.coeffNorm1 ≤ 2 ^ H :=
    dyadicSignProduct_comp_bounds B s (-g)
      (by simpa only [natDegree_neg] using hD) (by simpa only [coeffNorm1_neg] using hb)
  exact ⟨⟨by compute_degree!, coeffNorm1_add_le_two_pow hpN hnN le_rfl le_rfl⟩,
    ⟨by compute_degree!, coeffNorm1_sub_le_two_pow hpN hnN le_rfl le_rfl⟩⟩

/-- A degree bound for the integer label of `m` tests of degree at most `D`. -/
@[expose] def signLabelDegreeBound (m B D : ℕ) : ℕ :=
  2 * ((m + 1) * ((2 * (m + 1) * (2 * B + 1)) * D))

/-- A base-two coefficient norm exponent for the integer label of `m` tests
whose individual norms are at most `2 ^ b`. -/
@[expose] def signLabelNormExponent (m B b : ℕ) : ℕ :=
  m.size + 2 * ((m + 1) * ((2 * (m + 1) * (2 * B + 1)) * (2 * B + 1 + b) + 2)) + 3

/-- The degree and coefficient budgets hold uniformly for every target sign assignment. -/
theorem signLabelPolynomial_bounds {m : ℕ} (B : ℕ) (g : Fin m → ℤ[X])
    (target : Fin m → SignType) {D b : ℕ}
    (hD : ∀ i, (g i).natDegree ≤ D) (hb : ∀ i, (g i).coeffNorm1 ≤ 2 ^ b) :
    (signLabelPolynomial B g target).natDegree ≤ signLabelDegreeBound m B D ∧
      (signLabelPolynomial B g target).coeffNorm1 ≤ 2 ^ signLabelNormExponent m B b := by
  let n := 2 * (m + 1) * (2 * B + 1)
  let K := n * D
  let H := n * (2 * B + 1 + b)
  let L := (m + 1) * (H + 2)
  let p := dyadicSignProduct B (m + 1)
  let a (i : Fin m) := p.comp (g i)
  let a' (i : Fin m) := p.comp (-g i)
  let d (i : Fin m) := a i + a' i
  let dev (i : Fin m) := a i - a' i - C (target i : ℤ) * d i
  let e (i : Fin m) := dev i * ∏ j ∈ univ.erase i, d j
  let P := ∏ i, d i
  let S := ∑ i, (e i) ^ 2
  have hFactors (i : Fin m) :
      ((d i).natDegree ≤ K ∧ (d i).coeffNorm1 ≤ 2 ^ (H + 1)) ∧
      ((a i - a' i).natDegree ≤ K ∧ (a i - a' i).coeffNorm1 ≤ 2 ^ (H + 1)) :=
    dyadicSignProduct_sum_sub_comp_bounds B (m + 1) (g i) (hD i) (hb i)
  have hDev (i : Fin m) : (dev i).natDegree ≤ K ∧ (dev i).coeffNorm1 ≤ 2 ^ (H + 2) := by
    have ⟨⟨hdD, hdN⟩, ⟨hsD, hsN⟩⟩ := hFactors i
    have ht : (target i : ℤ).natAbs ≤ 1 := by cases target i <;> decide
    have hct := (coeffNorm1_C_mul_le (target i : ℤ) (d i)).trans
      ((Nat.mul_le_mul ht hdN).trans_eq (Nat.one_mul _))
    refine ⟨?_, coeffNorm1_sub_le_two_pow hsN hct le_rfl le_rfl⟩
    dsimp only [dev]
    generalize a i - a' i = s at hsD
    compute_degree!
  have hP := prod_bounds univ d fun i _ => (hFactors i).1
  simp only [card_univ, Fintype.card_fin] at hP
  have hE (i : Fin m) :=
    mul_prod_erase_bounds i (dev i) d (hDev i).1 (hDev i).2 (fun j => (hFactors j).1) (by omega)
  have hSdeg : S.natDegree ≤ 2 * ((m + 1) * K) :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      have := (hE i).1.trans (Nat.mul_le_mul_right K (Nat.le_succ m))
      by compute_degree!
  have hSnorm : S.coeffNorm1 ≤ 2 ^ (m.size + 2 * L) := by
    refine (coeffNorm1_sum_le _ _).trans ((sum_le_sum fun i _ =>
      (coeffNorm1_sq_le_two_pow (hE i).2).trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.le_succ m))))).trans ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (Nat.mul_le_mul_right _ m.lt_size_self.le).trans_eq (pow_add _ _ _).symm
  have hmL : m * (H + 1) ≤ L := Nat.mul_le_mul (Nat.le_succ m) (Nat.le_succ _)
  change (P ^ 2 - C 4 * S).natDegree ≤ 2 * ((m + 1) * K) ∧
    (P ^ 2 - C 4 * S).coeffNorm1 ≤ 2 ^ (m.size + 2 * L + 3)
  exact sq_sub_four_mul_bounds (hP.1.trans (Nat.mul_le_mul_right K (Nat.le_succ m)))
    hSdeg hP.2 hSnorm (by omega)

/-- A degree bound for a weighted fingerprint label with `m` weighted tests and one
qualifying test of degree at most `D`, using a total weight budget `M`. -/
@[expose] def fingerprintLabelDegreeBound (m B M D : ℕ) : ℕ :=
  2 * ((m + 1) * ((2 * (M + 1) * (2 * B + 1)) * D))

/-- A base-two coefficient norm exponent for a weighted fingerprint label with
`m` weighted tests and one qualifying test of norm at most `2 ^ b`, when the
total weight and the absolute value of the target are at most `M`. -/
@[expose] def fingerprintLabelNormExponent (m B M b : ℕ) : ℕ :=
  2 * (M.size + (m + 1) * ((2 * (M + 1) * (2 * B + 1)) * (2 * B + 1 + b) + 1) + 1) + 4

/-- Uniform degree and coefficient-norm bounds for the denominator-cleared fingerprint label. -/
theorem fingerprintLabelPolynomial_bounds {m : ℕ} (B M : ℕ) (g : Fin (m + 1) → ℤ[X])
    (w : Fin m → ℕ) (target : ℤ) {D b : ℕ}
    (hD : ∀ i, (g i).natDegree ≤ D) (hb : ∀ i, (g i).coeffNorm1 ≤ 2 ^ b)
    (hw : ∑ i, w i ≤ M) (ht : target.natAbs ≤ M) :
    (fingerprintLabelPolynomial B M g w target).natDegree ≤ fingerprintLabelDegreeBound m B M D ∧
      (fingerprintLabelPolynomial B M g w target).coeffNorm1 ≤
        2 ^ fingerprintLabelNormExponent m B M b := by
  let n := 2 * (M + 1) * (2 * B + 1)
  let K := n * D
  let H := n * (2 * B + 1 + b)
  let L := (m + 1) * (H + 1)
  let U := M.size + L + 1
  let p := dyadicSignProduct B (M + 1)
  let a (i : Fin (m + 1)) := p.comp (g i)
  let a' (i : Fin (m + 1)) := p.comp (-g i)
  let d (i : Fin (m + 1)) := a i + a' i
  let P := ∏ i, d i
  let T (i : Fin (m + 1)) := (a i - a' i) * ∏ j ∈ univ.erase i, d j
  let S := ∑ i, C (w i : ℤ) * T i.succ
  let Q := (S - C target * P) ^ 2 + (T 0 - P) ^ 2
  have hFactors (i : Fin (m + 1)) :
      ((d i).natDegree ≤ K ∧ (d i).coeffNorm1 ≤ 2 ^ (H + 1)) ∧
      ((a i - a' i).natDegree ≤ K ∧ (a i - a' i).coeffNorm1 ≤ 2 ^ (H + 1)) :=
    dyadicSignProduct_sum_sub_comp_bounds B (M + 1) (g i) (hD i) (hb i)
  have hP := prod_bounds univ d fun i _ => (hFactors i).1
  simp only [card_univ, Fintype.card_fin] at hP
  have hT (i : Fin (m + 1)) :=
    mul_prod_erase_bounds i (a i - a' i) d (hFactors i).2.1 (hFactors i).2.2
      (fun j => (hFactors j).1) le_rfl
  have hSdeg : S.natDegree ≤ (m + 1) * K :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (hT i.succ).1
  have hS : S.coeffNorm1 ≤ 2 ^ (M.size + L) := by
    refine (coeffNorm1_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i : Fin m, w i * 2 ^ L := sum_le_sum fun i _ => (coeffNorm1_C_mul_le _ _).trans
        (by simpa only [Int.natAbs_natCast] using Nat.mul_le_mul_left (w i) (hT i.succ).2)
      _ = (∑ i, w i) * 2 ^ L := (sum_mul _ _ _).symm
      _ ≤ 2 ^ M.size * 2 ^ L := Nat.mul_le_mul_right _ (hw.trans M.lt_size_self.le)
      _ = _ := (pow_add 2 _ _).symm
  have htarget : (C target * P).coeffNorm1 ≤ 2 ^ (M.size + L) :=
    (coeffNorm1_C_mul_le _ _).trans
      ((Nat.mul_le_mul (ht.trans M.lt_size_self.le) hP.2).trans_eq (pow_add 2 _ _).symm)
  have hweighted : (S - C target * P).coeffNorm1 ≤ 2 ^ U :=
    coeffNorm1_sub_le_two_pow hS htarget le_rfl le_rfl
  have hqualifier : (T 0 - P).coeffNorm1 ≤ 2 ^ U :=
    coeffNorm1_sub_le_two_pow (hT 0).2 hP.2 (by omega) (by omega)
  have hQ : Q.coeffNorm1 ≤ 2 ^ (2 * U + 1) :=
    coeffNorm1_add_le_two_pow (coeffNorm1_sq_le_two_pow hweighted)
      (coeffNorm1_sq_le_two_pow hqualifier) le_rfl le_rfl
  have hQdeg : Q.natDegree ≤ 2 * ((m + 1) * K) := by
    have := hP.1
    have := (hT 0).1
    dsimp only [Q]
    compute_degree!
  change (P ^ 2 - C 4 * Q).natDegree ≤ 2 * ((m + 1) * K) ∧
    (P ^ 2 - C 4 * Q).coeffNorm1 ≤ 2 ^ (2 * U + 1 + 3)
  exact sq_sub_four_mul_bounds hP.1 hQdeg hP.2 hQ (by omega)

end Polynomial
