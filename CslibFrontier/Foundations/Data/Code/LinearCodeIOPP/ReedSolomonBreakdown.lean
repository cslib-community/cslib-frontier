/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CoreEngine
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.EisensteinCollision
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Set.Subsingleton
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Super-Linear Exception Sets for Reed–Solomon Codes at Half the Minimum Distance

Establishes Theorem 9 (`rs_quadratic_badSet_at_halfDist`): at the exact unique-decoding boundary
`e = d / 2` for canonical Reed–Solomon codes `Cslib.Code.reedSolomon α (N - 5)` of minimum
distance `d = 6` over prime fields `ZMod p` [ReedSolomon1960],
[BenSassonCarmonIshaiKoppartySaraf2020], there exist words `u₀, u₁` whose joint correlated distance
to the code is at least `4` while the affine line `u₀ + β · u₁` falls within Hamming distance
`3 = d / 2` of the code on a set `S` of cardinality `Ω(N² / log² N)`.

The proof pairs explicit Lagrange syndrome basis vectors (`u₀` at degree `2`, `u₁` at degree `4`)
with weight-3 Euler–Lagrange error vectors supported on zero-sum triples `(a, b, -(a + b))`
indexed by `1 ≤ a < b ≤ K`, and applies Cauchy–Schwarz together with the Eisenstein-norm
collision bound `eisenstein_collision_bound` to lower-bound `|S|`.

## Main results

* `Cslib.Code.LinearCodeIOPP.rs_quadratic_badSet_at_halfDist`: explicit family of Reed–Solomon
  codes of exact minimum distance `6` admitting affine lines with correlated distance `≥ 4` and
  `Ω(K² / log² K)` exceptions at Hamming distance `≤ 3`.

## References

* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
* [I. S. Reed, G. Solomon, *Polynomial codes over certain finite fields*][ReedSolomon1960]
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- **Theorem 9 (Super-Linear Exception Set for Reed–Solomon Codes at Half the Minimum Distance).**
For every integer `K ≥ 2` and prime `p > 12 K²`, the canonical Reed–Solomon code
`RS = reedSolomon α (N - 5)` of length `N = 4 K + 1` on `α i = i - 2 K ∈ ZMod p` has exact
minimum distance `6` (attained by a nonzero codeword of weight `6`), and admits words
`u₀, u₁ : Fin N → ZMod p` with correlated distance `≥ 4` from `RS` such that the affine line
`u₀ + β · u₁` has Hamming distance `≤ 3` from `RS` for at least
`C(K, 2)² / (C(K, 2) + 36 K² (1 + log K)²)` values of `β ∈ ZMod p`. -/
theorem rs_quadratic_badSet_at_halfDist
    {K p : ℕ} [Fact (Nat.Prime p)] (hK : 2 ≤ K) (hp : 12 * K ^ 2 < p) :
    let N := 4 * K + 1
    let α : Fin N → ZMod p := fun i => ((i : ℤ) - (2 * K : ℤ) : ℤ)
    let RS := reedSolomon α (N - 5)
    minDist (RS : Set (Fin N → ZMod p)) = 6 ∧
    (∃ c ∈ RS, c ≠ 0 ∧ hammingDist c 0 = 6) ∧
    ∃ (u₀ u₁ : Fin N → ZMod p) (S : Finset (ZMod p)),
      (∀ v₀ ∈ RS, ∀ v₁ ∈ RS,
        4 ≤ (Finset.univ.filter (fun i => u₀ i ≠ v₀ i ∨ u₁ i ≠ v₁ i)).card) ∧
      (∀ β ∈ S, ∃ c ∈ RS, hammingDist (fun i => u₀ i + β * u₁ i) c ≤ 3) ∧
      (((Nat.choose K 2 : ℝ) ^ 2) /
        ((Nat.choose K 2 : ℝ) + 36 * (K : ℝ) ^ 2 * (1 + Real.log (K : ℝ)) ^ 2)) ≤
        (S.card : ℝ) := by
  classical
  intro N α RS
  have hN_ge : 9 ≤ N := by omega
  have hNp : N < p := by dsimp only [N]; nlinarith
  have hα_inj : Function.Injective α := by
    intro i j hij
    have hsub : ((((i.val : ℤ) - (j.val : ℤ)) : ℤ) : ZMod p) = 0 := by
      have h1 : (((i.val : ℤ) : ZMod p) - ((2 * K : ℤ) : ZMod p)) =
          (((j.val : ℤ) : ZMod p) - ((2 * K : ℤ) : ZMod p)) := by
        simpa only [α, Int.cast_sub] using hij
      rw [Int.cast_sub]
      linear_combination h1
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
    have habs : |(i.val : ℤ) - (j.val : ℤ)| < (p : ℤ) := by
      rw [abs_lt]; omega
    have h0 : (i.val : ℤ) - (j.val : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd hsub habs
    exact Fin.ext (by omega)
  let w : Fin N → ZMod p := fun i => (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹
  have hw_ne : ∀ i : Fin N, w i ≠ 0 := by
    intro i
    apply inv_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (fun h => Finset.ne_of_mem_erase hj (hα_inj h.symm))
  have hmem_RS : ∀ c : Fin N → ZMod p,
      c ∈ RS ↔ ∀ m : Fin 5, ∑ i : Fin N, c i * w i * (α i) ^ (m : ℕ) = 0 := by
    intro c
    have h := mem_reedSolomon_iff_orthog (k := N - 5) (by omega) hα_inj c
    dsimp only at h
    rw [h]
    exact ⟨fun hall m => hall ⟨m.val, by omega⟩, fun hall m => hall ⟨m.val, by omega⟩⟩
  -- (1) Exact minimum distance 6 via canonical `minDist_reedSolomon`
  have hmin6 : minDist (RS : Set (Fin N → ZMod p)) = 6 := by
    have hmd := minDist_reedSolomon (k := N - 5) hα_inj (by omega)
      (by rw [Fintype.card_fin]; omega)
    have hcard : Fintype.card (Fin N) - (N - 5) + 1 = 6 := by
      rw [Fintype.card_fin]; omega
    rw [hcard] at hmd
    exact hmd.trans Nat.cast_ofNat
  -- (2) Attainment of exact Hamming weight 6 via `exists_hammingDist_eq_minDist`
  have hex_wt6 : ∃ c ∈ RS, c ≠ 0 ∧ hammingDist c 0 = 6 := by
    have h6c : ((6 : ℕ) : ℕ∞) = 6 := Nat.cast_ofNat
    have hnt : (RS : Set (Fin N → ZMod p)).Nontrivial := by
      rw [← Set.not_subsingleton_iff, ← minDist_eq_top_iff, hmin6, ← h6c]
      exact ENat.natCast_ne_top 6
    obtain ⟨x, hx, y, hy, hxy, hdist⟩ := exists_hammingDist_eq_minDist hnt
    refine ⟨x - y, RS.sub_mem hx hy, sub_ne_zero.mpr hxy, ?_⟩
    have hhd : hammingDist (x - y) 0 = hammingDist x y := by
      simp only [hammingDist, Pi.sub_apply, Pi.zero_apply, ne_eq, sub_eq_zero]
    rw [hhd]
    have h6 : (hammingDist x y : ℕ∞) = ((6 : ℕ) : ℕ∞) := by
      rw [hdist, hmin6, ← h6c]
    exact ENat.natCast_inj.mp h6
  -- (3) Construct u₀, u₁ with weighted syndromes e₂ and e₄ via Lagrange basis on first 5 indices
  let R5 : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.val < 5)
  have hR5_card : R5.card = 5 := by
    have hbij : R5.card = (Finset.univ : Finset (Fin 5)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).right⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j _
        exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hsyn_basis : ∀ s : Fin 5, ∃ u_s : Fin N → ZMod p,
      ∀ m : Fin 5, ∑ i : Fin N, u_s i * w i * (α i) ^ (m : ℕ) = if s = m then 1 else 0 := by
    intro s
    refine ⟨fun i => if i ∈ R5 then (w i)⁻¹ * (Lagrange.basis R5 α i).coeff (s : ℕ) else 0,
      fun m => ?_⟩
    have hXm_deg : (Polynomial.X ^ (m : ℕ) : Polynomial (ZMod p)).degree < R5.card := by
      rw [hR5_card]
      exact lt_of_le_of_lt (Polynomial.degree_X_pow_le _) (WithBot.coe_lt_coe.mpr m.isLt)
    have hinterp := Lagrange.eq_interpolate (s := R5) (v := α) hα_inj.injOn hXm_deg
    have hcoeff := congr_arg (fun Q : Polynomial (ZMod p) => Q.coeff (s : ℕ)) hinterp
    rw [Polynomial.coeff_X_pow, Lagrange.interpolate_apply, poly_finset_sum_coeff] at hcoeff
    have hsum_eq :
        ∑ i : Fin N, (if i ∈ R5 then (w i)⁻¹ * (Lagrange.basis R5 α i).coeff (s : ℕ) else 0) *
          w i * (α i) ^ (m : ℕ) =
        ∑ i ∈ R5, (Polynomial.C ((Polynomial.X ^ (m : ℕ) : Polynomial (ZMod p)).eval (α i)) *
          Lagrange.basis R5 α i).coeff (s : ℕ) := by
      rw [← Finset.sum_subset (Finset.subset_univ R5)]
      · refine Finset.sum_congr rfl (fun i hi => ?_)
        simp only [hi, ↓reduceIte, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_C_mul]
        have hw0 := hw_ne i
        field_simp [hw0]
      · intro i _ hi
        simp only [hi, ↓reduceIte, zero_mul]
    rw [hsum_eq, ← hcoeff]
    by_cases hsm : s = m
    · subst hsm; rw [ite_eq_left rfl, ite_eq_left rfl]
    · have hne : (s : ℕ) ≠ (m : ℕ) := Fin.val_ne_of_ne hsm
      rw [ite_eq_right hne, ite_eq_right hsm]
  obtain ⟨u₀, hu₀⟩ := hsyn_basis ⟨2, by omega⟩
  obtain ⟨u₁, hu₁⟩ := hsyn_basis ⟨4, by omega⟩
  -- Correlated disagreement ≥ 4: u₁ alone has distance ≥ 4 from RS
  have hcorr_ge4 : ∀ v₀ ∈ RS, ∀ v₁ ∈ RS,
      4 ≤ (Finset.univ.filter (fun i => u₀ i ≠ v₀ i ∨ u₁ i ≠ v₁ i)).card := by
    intro v₀ _ v₁ hv₁
    by_contra hlt
    push Not at hlt
    let z := u₁ - v₁
    let E := Finset.univ.filter (fun i : Fin N => z i ≠ 0)
    have hE_le : E.card ≤ 3 := by
      have hsub : E ⊆ Finset.univ.filter (fun i => u₀ i ≠ v₀ i ∨ u₁ i ≠ v₁ i) := by
        intro i hi
        simp only [E, z, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply,
          sub_ne_zero] at hi ⊢
        exact Or.inr hi
      have hle := Finset.card_le_card hsub
      omega
    have hz_syn : ∀ m : Fin 5,
        ∑ i : Fin N, z i * w i * (α i) ^ (m : ℕ) = if (4 : ℕ) = m.val then 1 else 0 := by
      intro m
      simp only [z, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [hu₁ m, (hmem_RS v₁).mp hv₁ m, sub_zero]
      simp only [Fin.ext_iff]
    let Q : Polynomial (ZMod p) := ∏ j ∈ E, (Polynomial.X - Polynomial.C (α j))
    let P : Polynomial (ZMod p) := Polynomial.X ^ (4 - E.card) * Q
    have hQ_monic : Q.Monic :=
      Polynomial.monic_prod_of_monic E _ (fun j _ => Polynomial.monic_X_sub_C (α j))
    have hQ_deg : Q.natDegree = E.card := by
      rw [Polynomial.natDegree_prod_of_monic E _ (fun j _ => Polynomial.monic_X_sub_C (α j))]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    have hP_monic : P.Monic := (Polynomial.monic_X_pow (4 - E.card)).mul hQ_monic
    have hP_deg : P.natDegree = 4 := by
      rw [(Polynomial.monic_X_pow (4 - E.card)).natDegree_mul hQ_monic, Polynomial.natDegree_X_pow,
        hQ_deg]
      omega
    have hsum0 : ∑ i : Fin N, z i * w i * P.eval (α i) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      by_cases hiE : i ∈ E
      · have hQi : Q.eval (α i) = 0 := by
          simp only [Q, Polynomial.eval_prod]
          exact Finset.prod_eq_zero hiE
            (by simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self])
        simp only [P, Polynomial.eval_mul, hQi, mul_zero]
      · have hzi : z i = 0 := by
          by_contra hnz
          exact hiE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
        rw [hzi, zero_mul, zero_mul]
    have hsum1 : ∑ i : Fin N, z i * w i * P.eval (α i) = 1 := by
      have hP_exp : ∀ x : ZMod p, P.eval x = ∑ m : Fin 5, P.coeff (m : ℕ) * x ^ (m : ℕ) := by
        intro x
        rw [Polynomial.eval_eq_sum_range' (by omega : P.natDegree < 5),
          ← Fin.sum_univ_eq_sum_range]
      calc ∑ i : Fin N, z i * w i * P.eval (α i)
          = ∑ i : Fin N, ∑ m : Fin 5, P.coeff (m : ℕ) * (z i * w i * (α i) ^ (m : ℕ)) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [hP_exp (α i), Finset.mul_sum]
            refine Finset.sum_congr rfl (fun m _ => by ring)
        _ = ∑ m : Fin 5, P.coeff (m : ℕ) * ∑ i : Fin N, z i * w i * (α i) ^ (m : ℕ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun m _ => by rw [Finset.mul_sum])
        _ = ∑ m : Fin 5, P.coeff (m : ℕ) * (if (⟨4, by omega⟩ : Fin 5) = m then 1 else 0) := by
            refine Finset.sum_congr rfl (fun m _ => ?_)
            rw [hz_syn m]
            simp only [Fin.ext_iff]
        _ = P.coeff 4 := by
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        _ = 1 := by
            rw [← hP_deg]
            exact hP_monic.coeff_natDegree
    exact one_ne_zero (hsum1.symm.trans hsum0)
  -- (4) Build bad set S = {(a² + a b + b² : ZMod p) | 1 ≤ a < b ≤ K}
  let P_pairs := (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun q : ℕ × ℕ => q.fst < q.snd)
  let qform : ℕ × ℕ → ℕ := fun q => q.fst ^ 2 + q.fst * q.snd + q.snd ^ 2
  let S : Finset (ZMod p) := P_pairs.image (fun q => (qform q : ZMod p))
  have hS_close : ∀ β ∈ S, ∃ c ∈ RS, hammingDist (fun i => u₀ i + β * u₁ i) c ≤ 3 := by
    intro β hβ
    rcases Finset.mem_image.mp hβ with ⟨⟨a, b⟩, hab, rfl⟩
    have ha_b : 1 ≤ a ∧ a ≤ K :=
      Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hab).left).left
    have hb_b : 1 ≤ b ∧ b ≤ K :=
      Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hab).left).right
    have hab_lt : a < b := (Finset.mem_filter.mp hab).right
    let i₁ : Fin N := ⟨2 * K + a, by omega⟩
    let i₂ : Fin N := ⟨2 * K + b, by omega⟩
    let i₃ : Fin N := ⟨2 * K - (a + b), by omega⟩
    have hα1 : α i₁ = (a : ZMod p) := by
      simp only [α, i₁]; push_cast; ring
    have hα2 : α i₂ = (b : ZMod p) := by
      simp only [α, i₂]; push_cast; ring
    have hα3 : α i₃ = -((a : ZMod p) + (b : ZMod p)) := by
      simp only [α, i₃]
      have hsub : ((2 * K - (a + b) : ℕ) : ℤ) = (2 * K : ℤ) - ((a : ℤ) + (b : ℤ)) := by omega
      rw [hsub]; push_cast; ring
    have hi12 : i₁ ≠ i₂ := fun h => by have := Fin.mk.inj h; omega
    have hi13 : i₁ ≠ i₃ := fun h => by have := Fin.mk.inj h; omega
    have hi23 : i₂ ≠ i₃ := fun h => by have := Fin.mk.inj h; omega
    have h12 : α i₁ - α i₂ ≠ 0 := sub_ne_zero.mpr (fun h => hi12 (hα_inj h))
    have h13 : α i₁ - α i₃ ≠ 0 := sub_ne_zero.mpr (fun h => hi13 (hα_inj h))
    have h23 : α i₂ - α i₃ ≠ 0 := sub_ne_zero.mpr (fun h => hi23 (hα_inj h))
    have h21 : α i₂ - α i₁ ≠ 0 := sub_ne_zero.mpr (fun h => hi12 (hα_inj h.symm))
    have h31 : α i₃ - α i₁ ≠ 0 := sub_ne_zero.mpr (fun h => hi13 (hα_inj h.symm))
    have h32 : α i₃ - α i₂ ≠ 0 := sub_ne_zero.mpr (fun h => hi23 (hα_inj h.symm))
    let z1 : ZMod p := ((α i₁ - α i₂) * (α i₁ - α i₃))⁻¹
    let z2 : ZMod p := ((α i₂ - α i₁) * (α i₂ - α i₃))⁻¹
    let z3 : ZMod p := ((α i₃ - α i₁) * (α i₃ - α i₂))⁻¹
    let z : Fin N → ZMod p := fun i =>
      if i = i₁ then (w i₁)⁻¹ * z1
      else if i = i₂ then (w i₂)⁻¹ * z2
      else if i = i₃ then (w i₃)⁻¹ * z3
      else 0
    have hz_moment : ∀ m : Fin 5,
        ∑ i : Fin N, z i * w i * (α i) ^ (m : ℕ) =
          z1 * (α i₁) ^ (m : ℕ) + z2 * (α i₂) ^ (m : ℕ) + z3 * (α i₃) ^ (m : ℕ) := by
      intro m
      let T3 : Finset (Fin N) := {i₁, i₂, i₃}
      rw [← Finset.sum_subset (Finset.subset_univ T3)]
      · have hn1 : i₁ ∉ ({i₂, i₃} : Finset (Fin N)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, hi12, hi13, or_self,
            not_false_eq_true]
        have hn2 : i₂ ∉ ({i₃} : Finset (Fin N)) := by
          simp only [Finset.mem_singleton, hi23, not_false_eq_true]
        rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton]
        simp only [z, eq_self, ite_true, ite_eq_right hi12.symm, ite_eq_right hi13.symm,
          ite_eq_right hi23.symm]
        have h1 := hw_ne i₁; have h2 := hw_ne i₂; have h3 := hw_ne i₃
        field_simp [h1, h2, h3]
        ring
      · intro i _ hiT
        have hn1 : i ≠ i₁ := fun h => hiT (h ▸ Finset.mem_insert_self _ _)
        have hn2 : i ≠ i₂ := fun h =>
          hiT (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hn3 : i ≠ i₃ := fun h =>
          hiT (h ▸ Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        simp only [z, ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, zero_mul]
    have hsum0 : z1 + z2 + z3 = 0 := by
      simp only [z1, z2, z3]
      field_simp [h12, h13, h23, h21, h31, h32]
      ring
    have hsum1 : z1 * α i₁ + z2 * α i₂ + z3 * α i₃ = 0 := by
      simp only [z1, z2, z3]
      field_simp [h12, h13, h23, h21, h31, h32]
      ring
    have hsum2 : z1 * α i₁ ^ 2 + z2 * α i₂ ^ 2 + z3 * α i₃ ^ 2 = 1 := by
      simp only [z1, z2, z3]
      field_simp [h12, h13, h23, h21, h31, h32]
      ring
    have hsum3 : z1 * α i₁ ^ 3 + z2 * α i₂ ^ 3 + z3 * α i₃ ^ 3 = 0 := by
      have h0 : α i₁ + α i₂ + α i₃ = 0 := by rw [hα1, hα2, hα3]; ring
      have hfact : z1 * α i₁ ^ 3 + z2 * α i₂ ^ 3 + z3 * α i₃ ^ 3 = α i₁ + α i₂ + α i₃ := by
        simp only [z1, z2, z3]
        field_simp [h12, h13, h23, h21, h31, h32]
        ring
      rw [hfact, h0]
    have hsum4 : z1 * α i₁ ^ 4 + z2 * α i₂ ^ 4 + z3 * α i₃ ^ 4 = (qform (a, b) : ZMod p) := by
      have hfact : z1 * α i₁ ^ 4 + z2 * α i₂ ^ 4 + z3 * α i₃ ^ 4 =
          (α i₁ + α i₂ + α i₃) ^ 2 - (α i₁ * α i₂ + α i₂ * α i₃ + α i₃ * α i₁) := by
        simp only [z1, z2, z3]
        field_simp [h12, h13, h23, h21, h31, h32]
        ring
      rw [hfact, hα1, hα2, hα3]
      simp only [qform, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      ring
    let c : Fin N → ZMod p := fun i => (u₀ i + (qform (a, b) : ZMod p) * u₁ i) - z i
    have hc_mem : c ∈ RS := by
      rw [hmem_RS]
      intro m
      have hlin : ∑ i : Fin N, c i * w i * (α i) ^ (m : ℕ) =
          (∑ i : Fin N, u₀ i * w i * (α i) ^ (m : ℕ)) +
          (qform (a, b) : ZMod p) * (∑ i : Fin N, u₁ i * w i * (α i) ^ (m : ℕ)) -
          (∑ i : Fin N, z i * w i * (α i) ^ (m : ℕ)) := by
        simp only [c, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.mul_sum]
        congr 1; congr 1
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [hlin, hu₀ m, hu₁ m, hz_moment m]
      fin_cases m
      · simp [hsum0]
      · simp [hsum1]
      · simp [hsum2]
      · simp [hsum3]
      · simp [hsum4]
    refine ⟨c, hc_mem, ?_⟩
    have hsub_supp :
        Finset.univ.filter (fun i : Fin N => u₀ i + (qform (a, b) : ZMod p) * u₁ i ≠ c i) ⊆
          {i₁, i₂, i₃} := by
      intro i hi
      by_contra hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c] at hi
      have hn1 : i ≠ i₁ := fun h => hnot (h ▸ Finset.mem_insert_self _ _)
      have hn2 : i ≠ i₂ := fun h =>
        hnot (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hn3 : i ≠ i₃ := fun h =>
        hnot (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hz0 : z i = 0 := by simp only [z, ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3]
      apply hi; rw [hz0, sub_zero]
    calc hammingDist (fun i => u₀ i + (qform (a, b) : ZMod p) * u₁ i) c
        ≤ ({i₁, i₂, i₃} : Finset (Fin N)).card := Finset.card_le_card hsub_supp
      _ ≤ 3 := by
          calc ({i₁, i₂, i₃} : Finset (Fin N)).card
              ≤ ({i₂, i₃} : Finset (Fin N)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({i₃} : Finset (Fin N)).card + 1 + 1 :=
                Nat.add_le_add_right (Finset.card_insert_le _ _) _
            _ = 3 := by simp only [Finset.card_singleton]
  -- (5) Lower bound S.card by Cauchy-Schwarz + `eisenstein_collision_bound`
  have hS_lb : (((Nat.choose K 2 : ℝ) ^ 2) /
      ((Nat.choose K 2 : ℝ) + 36 * (K : ℝ) ^ 2 * (1 + Real.log (K : ℝ)) ^ 2)) ≤ (S.card : ℝ) := by
    let SNat : Finset ℕ := P_pairs.image qform
    have hS_card_eq : S.card = SNat.card := by
      have hEq : S = SNat.image (fun m : ℕ => (m : ZMod p)) := by
        simp only [S, SNat, Finset.image_image]
        rfl
      rw [hEq]
      refine Finset.card_image_of_injOn (fun x hx y hy hxy => ?_)
      rcases Finset.mem_image.mp hx with ⟨⟨a₁, b₁⟩, h1, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨⟨a₂, b₂⟩, h2, rfl⟩
      have ha1 : a₁ ≤ K :=
        (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).left).left).right
      have hb1 : b₁ ≤ K :=
        (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).left).right).right
      have ha2 : a₂ ≤ K :=
        (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).left).left).right
      have hb2 : b₂ ≤ K :=
        (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).left).right).right
      have hlt1 : qform (a₁, b₁) < p := by dsimp only [qform]; nlinarith
      have hlt2 : qform (a₂, b₂) < p := by dsimp only [qform]; nlinarith
      have hmod := congr_arg ZMod.val hxy
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hmod
      exact hmod
    have hP_card : P_pairs.card = Nat.choose K 2 := by
      have hbij : P_pairs.card = ((Finset.Icc 1 K).powersetCard 2).card := by
        refine Finset.card_bij (fun q _ => {q.fst, q.snd}) ?_ ?_ ?_
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hpr, hlt⟩
          rcases Finset.mem_product.mp hpr with ⟨h1, h2⟩
          refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (ne_of_lt hlt)⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact h1
          · rw [Finset.mem_singleton.mp hx2]; exact h2
        · intro q₁ hq₁ q₂ hq₂ heq
          have hlt1 : q₁.fst < q₁.snd := (Finset.mem_filter.mp hq₁).right
          have hlt2 : q₂.fst < q₂.snd := (Finset.mem_filter.mp hq₂).right
          have hmem1 : q₁.fst ∈ ({q₂.fst, q₂.snd} : Finset ℕ) :=
            heq ▸ Finset.mem_insert_self _ _
          have hmem2 : q₁.snd ∈ ({q₂.fst, q₂.snd} : Finset ℕ) :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hmem3 : q₂.fst ∈ ({q₁.fst, q₁.snd} : Finset ℕ) :=
            heq.symm ▸ Finset.mem_insert_self _ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2 hmem3
          ext <;> omega
        · intro s hs
          rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hcard⟩
          rcases Finset.card_eq_two.mp hcard with ⟨x, y, hxy, rfl⟩
          rcases lt_or_gt_of_ne hxy with hlt | hgt
          · refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨hsub (Finset.mem_insert_self _ _),
               hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩, hlt⟩, rfl⟩
          · refine ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
               hsub (Finset.mem_insert_self _ _)⟩, hgt⟩, Finset.pair_comm y x⟩
      rw [hbij, Finset.card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]
    let Coll := (P_pairs ×ˢ P_pairs).filter (fun q => qform q.fst = qform q.snd)
    have hColl_eq :
        Coll.card = ∑ v ∈ SNat, (P_pairs.filter (fun p => qform p = v)).card ^ 2 := by
      have hbij : Coll.card =
          (SNat.sigma (fun v => (P_pairs.filter (fun p => qform p = v)) ×ˢ
            (P_pairs.filter (fun p => qform p = v)))).card := by
        refine Finset.card_bij (fun q _ => ⟨qform q.fst, q⟩) ?_ ?_ ?_
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hpr, hfeq⟩
          rcases Finset.mem_product.mp hpr with ⟨h1, h2⟩
          exact Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨q.fst, h1, rfl⟩,
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1, rfl⟩,
              Finset.mem_filter.mpr ⟨h2, hfeq.symm⟩⟩⟩
        · intro q₁ _ q₂ _ h
          exact eq_of_heq (Sigma.mk.inj_iff.mp h).right
        · rintro ⟨v, ⟨p₁, p₂⟩⟩ h
          rcases Finset.mem_sigma.mp h with ⟨_, hpr⟩
          rcases Finset.mem_product.mp hpr with ⟨h1, h2⟩
          rcases Finset.mem_filter.mp h1 with ⟨hp1, hf1⟩
          rcases Finset.mem_filter.mp h2 with ⟨hp2, hf2⟩
          exact ⟨(p₁, p₂),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, hf1.trans hf2.symm⟩,
            by rw [hf1]⟩
      rw [hbij, Finset.card_sigma]
      refine Finset.sum_congr rfl (fun v _ => by rw [Finset.card_product, sq])
    have hP_eq_sum :
        P_pairs.card = ∑ v ∈ SNat, (P_pairs.filter (fun p => qform p = v)).card := by
      have hbij : P_pairs.card =
          (SNat.sigma (fun v => P_pairs.filter (fun p => qform p = v))).card := by
        refine Finset.card_bij (fun p _ => ⟨qform p, p⟩) ?_ ?_ ?_
        · intro p hp
          exact Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩,
            Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
        · intro _ _ _ _ h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).right
        · rintro ⟨v, p⟩ h
          rcases Finset.mem_sigma.mp h with ⟨_, hfp⟩
          rcases Finset.mem_filter.mp hfp with ⟨hp, hfv⟩
          exact ⟨p, hp, by rw [hfv]⟩
      rw [hbij, Finset.card_sigma]
    have hCS : (P_pairs.card : ℝ) ^ 2 ≤ (SNat.card : ℝ) * (Coll.card : ℝ) := by
      have h := sq_sum_le_card_mul_sum_sq (s := SNat)
        (f := fun v => ((P_pairs.filter (fun p => qform p = v)).card : ℝ))
      have h1 :
          (∑ v ∈ SNat, ((P_pairs.filter (fun p => qform p = v)).card : ℝ)) =
            (P_pairs.card : ℝ) := by
        exact_mod_cast hP_eq_sum.symm
      have h2 :
          (∑ v ∈ SNat, ((P_pairs.filter (fun p => qform p = v)).card : ℝ) ^ 2) =
            (Coll.card : ℝ) := by
        exact_mod_cast hColl_eq.symm
      rw [h1, h2] at h
      exact h
    have hColl_ub : (Coll.card : ℝ) ≤ (Nat.choose K 2 : ℝ) +
        36 * (K : ℝ) ^ 2 * (1 + Real.log (K : ℝ)) ^ 2 := by
      have h := eisenstein_collision_bound K hK
      dsimp only at h
      have h1 : (Coll.card : ℝ) ≤ (P_pairs.card : ℝ) +
          36 * (K : ℝ) ^ 2 * (1 + Real.log (K : ℝ)) ^ 2 := by
        convert h using 2
      rwa [hP_card] at h1
    have hden_pos :
        0 < (Nat.choose K 2 : ℝ) + 36 * (K : ℝ) ^ 2 * (1 + Real.log (K : ℝ)) ^ 2 := by
      have hch_pos : 0 < (Nat.choose K 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hK)
      have hlog_nn : 0 ≤ Real.log (K : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
      positivity
    rw [hS_card_eq, div_le_iff₀ hden_pos]
    rw [hP_card] at hCS
    calc (Nat.choose K 2 : ℝ) ^ 2
        ≤ (SNat.card : ℝ) * (Coll.card : ℝ) := hCS
      _ ≤ (SNat.card : ℝ) *
            ((Nat.choose K 2 : ℝ) + 36 * (K : ℝ) ^ 2 * (1 + Real.log (K : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hColl_ub (Nat.cast_nonneg _)
  exact ⟨hmin6, hex_wt6, u₀, u₁, S, hcorr_ge4, hS_close, hS_lb⟩

end Cslib.Code.LinearCodeIOPP
