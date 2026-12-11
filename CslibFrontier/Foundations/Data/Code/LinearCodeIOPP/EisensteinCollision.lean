/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CoreEngine
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eisenstein-Norm Collision Bound and Reed–Solomon Orthogonality Criterion

Provides the number-theoretic and algebraic primitives underlying the super-linear exception-set
construction for Reed–Solomon codes at half the minimum distance [ReedSolomon1960],
[BenSassonCarmonIshaiKoppartySaraf2020]:

1. Elementary harmonic-sum upper bound `harmonic_le_one_add_log` (`∑_{j=1}^K 1/j ≤ 1 + log K`).
2. Parameterization of off-diagonal collisions of the Eisenstein norm `a² + a b + b²` over
   `1 ≤ a < b ≤ K` via the finite tuple set `eisensteinTriples`, together with its cardinality
   bound `triples_card_bound`, divisibility recovery `eisenstein_recover`, and the resulting
   collision upper bound `eisenstein_collision_bound`.
3. Lagrange-weight dual characterization `mem_reedSolomon_iff_orthog` of canonical
   `Cslib.Code.reedSolomon α k` codewords by vanishing weighted power-sum syndromes.

## Main definitions

* `Cslib.Code.LinearCodeIOPP.eisensteinTriples`: finite parameter space indexing off-diagonal
  collisions of the Eisenstein norm `a² + a b + b²`.

## Main results

* `Cslib.Code.LinearCodeIOPP.harmonic_le_one_add_log`: elementary harmonic-sum bound
  `∑_{j=1}^K 1/j ≤ 1 + log K`.
* `Cslib.Code.LinearCodeIOPP.triples_card_bound`: cardinality bound
  `|eisensteinTriples K| ≤ 18 K² (1 + log K)²`.
* `Cslib.Code.LinearCodeIOPP.eisenstein_recover`: exact gcd-divisibility recovery from an
  off-diagonal Eisenstein-norm collision.
* `Cslib.Code.LinearCodeIOPP.eisenstein_collision_bound`: collision count upper bound
  `|Coll| ≤ |P| + 36 K² (1 + log K)²` for `a² + a b + b²` on `1 ≤ a < b ≤ K`.
* `Cslib.Code.LinearCodeIOPP.mem_reedSolomon_iff_orthog`: Lagrange-weight orthogonality
  characterization of `Cslib.Code.reedSolomon α k`.

## References

* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
* [I. S. Reed, G. Solomon, *Polynomial codes over certain finite fields*][ReedSolomon1960]
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- Harmonic sum bound: `∑_{j=1}^K (1 / j) ≤ 1 + log K` for every `K ≥ 1`. -/
theorem harmonic_le_one_add_log (K : ℕ) (hK : 1 ≤ K) :
    ∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (K : ℝ) := by
  induction K with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one,
        Real.log_one, add_zero, le_refl]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have him := ih hm1
      have hsplit : ∑ j ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / (j : ℝ) =
          (∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ)) + (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
          simp only [Finset.mem_Icc, not_and, not_le]; omega
        rw [hIcc, Finset.sum_insert hnotmem]
        ring
      rw [hsplit]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hlog :
          (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hstep := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
        rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hstep
        have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hm1_pos.ne']; ring
        linarith
      linarith

/-- Finite 4-tuple parameter space `(g, x, z, m)` indexing off-diagonal collisions of the
Eisenstein norm `a² + a b + b²` over `1 ≤ a < b ≤ K`. -/
@[expose] def eisensteinTriples (K : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 K).sigma (fun g =>
    ((Finset.Icc 1 (3 * K / g)).sigma (fun _ =>
      ((Finset.Icc 1 (K / g)).sigma (fun z => Finset.Icc 1 (6 * K / z))))))).image
    (fun ⟨g, ⟨x, ⟨z, m⟩⟩⟩ => (g, x, z, m))

/-- Cardinality upper bound `|(eisensteinTriples K)| ≤ 18 K² (1 + log K)²` for `K ≥ 2`. -/
theorem triples_card_bound (K : ℕ) (hK : 2 ≤ K) :
    ((eisensteinTriples K).card : ℝ) ≤ 18 * (K : ℝ) ^ 2 * (1 + Real.log (K : ℝ)) ^ 2 := by
  have hcard_nat : (eisensteinTriples K).card ≤
      ∑ g ∈ Finset.Icc 1 K, (3 * K / g) * ∑ z ∈ Finset.Icc 1 K, (6 * K / z) := by
    unfold eisensteinTriples
    calc (((Finset.Icc 1 K).sigma (fun g =>
            ((Finset.Icc 1 (3 * K / g)).sigma (fun _ =>
              ((Finset.Icc 1 (K / g)).sigma (fun z => Finset.Icc 1 (6 * K / z))))))).image
            (fun ⟨g, ⟨x, ⟨z, m⟩⟩⟩ => (g, x, z, m))).card
        ≤ ((Finset.Icc 1 K).sigma (fun g =>
            ((Finset.Icc 1 (3 * K / g)).sigma (fun _ =>
              ((Finset.Icc 1 (K / g)).sigma (fun z => Finset.Icc 1 (6 * K / z))))))).card :=
          Finset.card_image_le
      _ = ∑ g ∈ Finset.Icc 1 K, ∑ _x ∈ Finset.Icc 1 (3 * K / g),
            ∑ z ∈ Finset.Icc 1 (K / g), (Finset.Icc 1 (6 * K / z)).card := by
          rw [Finset.card_sigma]
          refine Finset.sum_congr rfl (fun g _ => ?_)
          rw [Finset.card_sigma]
          refine Finset.sum_congr rfl (fun _ _ => ?_)
          rw [Finset.card_sigma]
      _ ≤ ∑ g ∈ Finset.Icc 1 K, ∑ _x ∈ Finset.Icc 1 (3 * K / g),
            ∑ z ∈ Finset.Icc 1 K, (6 * K / z) := by
          refine Finset.sum_le_sum (fun g _ => Finset.sum_le_sum (fun _ _ => ?_))
          calc ∑ z ∈ Finset.Icc 1 (K / g), (Finset.Icc 1 (6 * K / z)).card
              = ∑ z ∈ Finset.Icc 1 (K / g), (6 * K / z) := by
                refine Finset.sum_congr rfl (fun z _ => ?_)
                rw [Nat.card_Icc, Nat.add_sub_cancel]
            _ ≤ ∑ z ∈ Finset.Icc 1 K, (6 * K / z) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.Icc_subset_Icc_right (Nat.div_le_self K g)) (fun _ _ _ => Nat.zero_le _)
      _ = ∑ g ∈ Finset.Icc 1 K, (3 * K / g) * ∑ z ∈ Finset.Icc 1 K, (6 * K / z) := by
          refine Finset.sum_congr rfl (fun g _ => ?_)
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
  have hH := harmonic_le_one_add_log K (by omega)
  have hsum_c : ∀ c : ℕ, ∑ j ∈ Finset.Icc 1 K, ((c * K / j : ℕ) : ℝ) ≤
      (c : ℝ) * (K : ℝ) * (1 + Real.log (K : ℝ)) := by
    intro c
    calc ∑ j ∈ Finset.Icc 1 K, ((c * K / j : ℕ) : ℝ)
        ≤ ∑ j ∈ Finset.Icc 1 K, ((c : ℝ) * (K : ℝ)) / (j : ℝ) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          simpa only [Nat.cast_mul] using Nat.cast_div_le (m := c * K) (n := j) (α := ℝ)
      _ = (c : ℝ) * (K : ℝ) * ∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / (j : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      _ ≤ (c : ℝ) * (K : ℝ) * (1 + Real.log (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hH (by positivity)
  have hsum1 : ∑ g ∈ Finset.Icc 1 K, ((3 * K / g : ℕ) : ℝ) ≤
      3 * (K : ℝ) * (1 + Real.log (K : ℝ)) := by
    simpa only [Nat.cast_ofNat] using hsum_c 3
  have hsum2 : ∑ z ∈ Finset.Icc 1 K, ((6 * K / z : ℕ) : ℝ) ≤
      6 * (K : ℝ) * (1 + Real.log (K : ℝ)) := by
    simpa only [Nat.cast_ofNat] using hsum_c 6
  have hreal : ((eisensteinTriples K).card : ℝ) ≤
      (∑ g ∈ Finset.Icc 1 K, ((3 * K / g : ℕ) : ℝ)) *
      (∑ z ∈ Finset.Icc 1 K, ((6 * K / z : ℕ) : ℝ)) := by
    have hcast : ((eisensteinTriples K).card : ℝ) ≤
        ∑ g ∈ Finset.Icc 1 K, ((3 * K / g : ℕ) : ℝ) *
          ∑ z ∈ Finset.Icc 1 K, ((6 * K / z : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    rwa [← Finset.sum_mul] at hcast
  have hlog_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
  have hprod := mul_le_mul hsum1 hsum2
    (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (by positivity)
  nlinarith

/-- Divisibility recovery from an off-diagonal Eisenstein-norm collision
`a₁² + a₁ b₁ + b₁² = a₂² + a₂ b₂ + b₂²` with `b₁ < b₂`. -/
theorem eisenstein_recover {a₁ b₁ a₂ b₂ : ℕ}
    (hfeq : a₁ ^ 2 + a₁ * b₁ + b₁ ^ 2 = a₂ ^ 2 + a₂ * b₂ + b₂ ^ 2)
    (hb_lt : b₁ < b₂) :
    let u₁ := 2 * a₁ + b₁
    let u₂ := 2 * a₂ + b₂
    let X := u₁ - u₂
    let Y := u₁ + u₂
    let Z := b₂ - b₁
    let W := b₂ + b₁
    let g := Nat.gcd X Z
    u₂ < u₁ ∧
    X = g * (X / g) ∧ Z = g * (Z / g) ∧
    Y = (Z / g) * (Y / (Z / g)) ∧
    3 * W = (X / g) * (Y / (Z / g)) := by
  intro u₁ u₂ X Y Z W g
  have hsq_eq : u₁ ^ 2 + 3 * b₁ ^ 2 = u₂ ^ 2 + 3 * b₂ ^ 2 := by
    calc u₁ ^ 2 + 3 * b₁ ^ 2 = 4 * (a₁ ^ 2 + a₁ * b₁ + b₁ ^ 2) := by dsimp only [u₁]; ring
      _ = 4 * (a₂ ^ 2 + a₂ * b₂ + b₂ ^ 2) := by rw [hfeq]
      _ = u₂ ^ 2 + 3 * b₂ ^ 2 := by dsimp only [u₂]; ring
  have hu_lt : u₂ < u₁ := by nlinarith
  have hg_pos : 0 < g :=
    Nat.pos_of_ne_zero (by intro h0; have := Nat.gcd_eq_zero_iff.mp h0; omega)
  have hXg : g * (X / g) = X := Nat.mul_div_cancel' (Nat.gcd_dvd_left X Z)
  have hZg : g * (Z / g) = Z := Nat.mul_div_cancel' (Nat.gcd_dvd_right X Z)
  have hXY_eq : X * Y = 3 * Z * W := by
    have h1 : (X : ℤ) * (Y : ℤ) = (u₁ : ℤ) ^ 2 - (u₂ : ℤ) ^ 2 := by
      simp only [X, Y, Nat.cast_sub (le_of_lt hu_lt), Nat.cast_add]; ring
    have h2 : (Z : ℤ) * (W : ℤ) = (b₂ : ℤ) ^ 2 - (b₁ : ℤ) ^ 2 := by
      simp only [Z, W, Nat.cast_sub (le_of_lt hb_lt), Nat.cast_add]; ring
    have hsq_int : (u₁ : ℤ) ^ 2 + 3 * (b₁ : ℤ) ^ 2 = (u₂ : ℤ) ^ 2 + 3 * (b₂ : ℤ) ^ 2 := by
      exact_mod_cast hsq_eq
    have h3 : (X : ℤ) * (Y : ℤ) = 3 * (Z : ℤ) * (W : ℤ) := by linarith
    exact_mod_cast h3
  have hcop : Nat.Coprime (X / g) (Z / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hxy_red : (X / g) * Y = (Z / g) * (3 * W) := by
    have h1 : g * ((X / g) * Y) = g * ((Z / g) * (3 * W)) := by
      calc g * ((X / g) * Y) = (g * (X / g)) * Y := by ring
        _ = X * Y := by rw [hXg]
        _ = 3 * Z * W := hXY_eq
        _ = 3 * (g * (Z / g)) * W := by rw [hZg]
        _ = g * ((Z / g) * (3 * W)) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1
  have hzdvdY : (Z / g) ∣ Y := hcop.symm.dvd_of_dvd_mul_left ⟨3 * W, hxy_red⟩
  have hYz : (Z / g) * (Y / (Z / g)) = Y := Nat.mul_div_cancel' hzdvdY
  have h3W : 3 * W = (X / g) * (Y / (Z / g)) := by
    have hz_pos : 0 < Z / g := Nat.div_pos (Nat.gcd_le_right X (by omega)) hg_pos
    have h1 : (Z / g) * (3 * W) = (Z / g) * ((X / g) * (Y / (Z / g))) := by
      calc (Z / g) * (3 * W) = (X / g) * Y := hxy_red.symm
        _ = (X / g) * ((Z / g) * (Y / (Z / g))) := by rw [hYz]
        _ = (Z / g) * ((X / g) * (Y / (Z / g))) := by ring
    exact Nat.eq_of_mul_eq_mul_left hz_pos h1
  exact ⟨hu_lt, hXg.symm, hZg.symm, hYz.symm, h3W⟩

/-- Collision upper bound on `qform (a, b) = a² + a b + b²` over `P = {(a, b) | 1 ≤ a < b ≤ K}`:
the number of colliding pairs in `P × P` is at most `|P| + 36 K² (1 + log K)²`. -/
theorem eisenstein_collision_bound (K : ℕ) (hK : 2 ≤ K) :
    let qform : ℕ × ℕ → ℕ := fun p => p.fst ^ 2 + p.fst * p.snd + p.snd ^ 2
    let P := (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun p : ℕ × ℕ => p.fst < p.snd)
    let Coll := (P ×ˢ P).filter (fun q => qform q.fst = qform q.snd)
    (Coll.card : ℝ) ≤ (P.card : ℝ) + 36 * (K : ℝ) ^ 2 * (1 + Real.log (K : ℝ)) ^ 2 := by
  classical
  intro qform P Coll
  let Diag := Coll.filter (fun q => q.fst.snd = q.snd.snd)
  let OffLt := Coll.filter (fun q => q.fst.snd < q.snd.snd)
  let OffGt := Coll.filter (fun q => q.snd.snd < q.fst.snd)
  have hsplit : Coll.card ≤ Diag.card + OffLt.card + OffGt.card := by
    have hsub : Coll ⊆ Diag ∪ OffLt ∪ OffGt := by
      intro q hq
      rcases lt_trichotomy q.fst.snd q.snd.snd with hlt | heq | hgt
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hlt⟩))
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, heq⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hgt⟩)
    calc Coll.card ≤ (Diag ∪ OffLt ∪ OffGt).card := Finset.card_le_card hsub
      _ ≤ (Diag ∪ OffLt).card + OffGt.card := Finset.card_union_le _ _
      _ ≤ Diag.card + OffLt.card + OffGt.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hDiag_le : Diag.card ≤ P.card := by
    refine Finset.card_le_card_of_injOn (fun q => q.fst) ?_ ?_
    · intro q hq
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).left).left).left
    · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hq₁ ⟨⟨a₃, b₃⟩, ⟨a₄, b₄⟩⟩ hq₂ heq
      dsimp only at heq
      have h1_coll := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).left).right
      have h2_coll := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).left).right
      have hb1 : b₁ = b₂ := (Finset.mem_filter.mp hq₁).right
      have hb2 : b₃ = b₄ := (Finset.mem_filter.mp hq₂).right
      dsimp only [qform] at h1_coll h2_coll
      have ha1 : a₁ = a₂ := by rw [hb1] at h1_coll; nlinarith
      have ha2 : a₃ = a₄ := by rw [hb2] at h2_coll; nlinarith
      have hq1_eq : (a₂, b₂) = (a₁, b₁) := Prod.ext ha1.symm hb1.symm
      have hq2_eq : (a₄, b₄) = (a₃, b₃) := Prod.ext ha2.symm hb2.symm
      exact Prod.ext heq (by rw [hq1_eq, hq2_eq, heq])
  have hSym : OffGt.card = OffLt.card := by
    refine Finset.card_bij (fun q _ => (q.snd, q.fst)) ?_ ?_ ?_
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hcoll, hgt⟩
      rcases Finset.mem_filter.mp hcoll with ⟨hprod, hfeq⟩
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hfeq.symm⟩, hgt⟩
    · intro q₁ _ q₂ _ h
      exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hcoll, hlt⟩
      rcases Finset.mem_filter.mp hcoll with ⟨hprod, hfeq⟩
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      exact ⟨(q.snd, q.fst),
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hfeq.symm⟩, hlt⟩,
        rfl⟩
  have hOffLt_le : OffLt.card ≤ (eisensteinTriples K).card := by
    let φ : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ := fun ⟨(a₁, b₁), (a₂, b₂)⟩ =>
      let u₁ := 2 * a₁ + b₁
      let u₂ := 2 * a₂ + b₂
      let X := u₁ - u₂
      let Y := u₁ + u₂
      let Z := b₂ - b₁
      let g := Nat.gcd X Z
      (g, X / g, Z / g, Y / (Z / g))
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hq
      rcases Finset.mem_filter.mp hq with ⟨hcoll, hb_lt⟩
      rcases Finset.mem_filter.mp hcoll with ⟨hprod, hfeq⟩
      rcases Finset.mem_product.mp hprod with ⟨hq1, hq2⟩
      dsimp only [qform] at hfeq hb_lt
      have ha1_b : 1 ≤ a₁ ∧ a₁ ≤ K :=
        Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq1).left).left
      have hb1_b : 1 ≤ b₁ ∧ b₁ ≤ K :=
        Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq1).left).right
      have ha2_b : 1 ≤ a₂ ∧ a₂ ≤ K :=
        Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq2).left).left
      have hb2_b : 1 ≤ b₂ ∧ b₂ ≤ K :=
        Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq2).left).right
      set u₁ := 2 * a₁ + b₁
      set u₂ := 2 * a₂ + b₂
      have hu_lt : u₂ < u₁ := (eisenstein_recover hfeq hb_lt).left
      set X := u₁ - u₂
      set Y := u₁ + u₂
      set Z := b₂ - b₁
      set g := Nat.gcd X Z
      have hX_pos : 1 ≤ X := by omega
      have hX_le : X ≤ 3 * K := by omega
      have hY_le : Y ≤ 6 * K := by omega
      have hZ_pos : 1 ≤ Z := by omega
      have hZ_le : Z ≤ K := by omega
      have hg_pos : 1 ≤ g :=
        Nat.pos_of_ne_zero (by intro h0; have := Nat.gcd_eq_zero_iff.mp h0; omega)
      have hg_le : g ≤ K := le_trans (Nat.gcd_le_right X (by omega)) hZ_le
      have hx_pos : 1 ≤ X / g := Nat.div_pos (Nat.gcd_le_left Z (by omega)) hg_pos
      have hx_le : X / g ≤ 3 * K / g := Nat.div_le_div_right hX_le
      have hz_pos : 1 ≤ Z / g := Nat.div_pos (Nat.gcd_le_right X (by omega)) hg_pos
      have hz_le : Z / g ≤ K / g := Nat.div_le_div_right hZ_le
      have hm_pos : 1 ≤ Y / (Z / g) := by
        have hY_ge_Z : Z / g ≤ Y := by
          have : Z / g ≤ Z := Nat.div_le_self Z g
          omega
        exact Nat.div_pos hY_ge_Z hz_pos
      have hm_le : Y / (Z / g) ≤ 6 * K / (Z / g) := Nat.div_le_div_right hY_le
      refine Finset.mem_image.mpr ⟨⟨g, ⟨X / g, ⟨Z / g, Y / (Z / g)⟩⟩⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨hg_pos, hg_le⟩, ⟨hx_pos, hx_le⟩, ⟨hz_pos, hz_le⟩, ⟨hm_pos, hm_le⟩⟩
    · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hq₁ ⟨⟨a₃, b₃⟩, ⟨a₄, b₄⟩⟩ hq₂ hφ
      have hb1 : b₁ < b₂ := (Finset.mem_filter.mp hq₁).right
      have hfeq1 : a₁ ^ 2 + a₁ * b₁ + b₁ ^ 2 = a₂ ^ 2 + a₂ * b₂ + b₂ ^ 2 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).left).right
      have hb2 : b₃ < b₄ := (Finset.mem_filter.mp hq₂).right
      have hfeq2 : a₃ ^ 2 + a₃ * b₃ + b₃ ^ 2 = a₄ ^ 2 + a₄ * b₄ + b₄ ^ 2 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).left).right
      rcases eisenstein_recover hfeq1 hb1 with ⟨hu1, hX1, hZ1, hY1, hW1⟩
      rcases eisenstein_recover hfeq2 hb2 with ⟨hu2, hX2, hZ2, hY2, hW2⟩
      simp only [φ, Prod.mk.injEq] at hφ
      rcases hφ with ⟨hg_eq, hx_eq, hz_eq, hm_eq⟩
      have hX_eq : (2 * a₁ + b₁) - (2 * a₂ + b₂) = (2 * a₃ + b₃) - (2 * a₄ + b₄) := by
        rw [hX1, hX2, hx_eq, hg_eq]
      have hZ_eq : b₂ - b₁ = b₄ - b₃ := by
        rw [hZ1, hZ2, hz_eq, hg_eq]
      have hY_eq : (2 * a₁ + b₁) + (2 * a₂ + b₂) = (2 * a₃ + b₃) + (2 * a₄ + b₄) := by
        rw [hY1, hY2, hm_eq, hz_eq]
      have hW_eq : 3 * (b₂ + b₁) = 3 * (b₄ + b₃) := by
        rw [hW1, hW2, hx_eq, hm_eq]
      have hb1_eq : b₁ = b₃ := by omega
      have hb2_eq : b₂ = b₄ := by omega
      have ha1_eq : a₁ = a₃ := by omega
      have ha2_eq : a₂ = a₄ := by omega
      exact Prod.ext (Prod.ext ha1_eq hb1_eq) (Prod.ext ha2_eq hb2_eq)
  have hTriples_le :
      ((eisensteinTriples K).card : ℝ) ≤ 18 * (K : ℝ) ^ 2 * (1 + Real.log (K : ℝ)) ^ 2 :=
    triples_card_bound K hK
  have hColl_real : (Coll.card : ℝ) ≤ (P.card : ℝ) + 2 * ((eisensteinTriples K).card : ℝ) := by
    have : Coll.card ≤ P.card + 2 * (eisensteinTriples K).card := by omega
    exact_mod_cast this
  linarith

/-- Leading-coefficient orthogonality characterization of canonical `Cslib.Code.reedSolomon α k`:
for injective `α : Fin N → F` and `k ≤ N`, a word `c : Fin N → F` lies in `reedSolomon α k` iff
`∑ i, c i * w i * (α i)^m = 0` for all `m < N - k`, where `w i = (∏_{j ≠ i} (α i - α j))⁻¹` are
the Lagrange barycentric weights. -/
theorem mem_reedSolomon_iff_orthog {F : Type*} [Field F]
    {N k : ℕ} (hk : k ≤ N) {α : Fin N → F} (hα : Function.Injective α) (c : Fin N → F) :
    let w : Fin N → F := fun i => (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹
    c ∈ reedSolomon α k ↔
      ∀ m : Fin (N - k), ∑ i : Fin N, c i * w i * (α i) ^ (m : ℕ) = 0 := by
  intro w
  have hbasis_coeff : ∀ i : Fin N,
      (Lagrange.basis (Finset.univ : Finset (Fin N)) α i).coeff (N - 1) = w i := by
    intro i
    have hprod_monic :
        (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (α j))
    have hprod_deg :
        (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j))).natDegree = N - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (α j))]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hbasis_eq : Lagrange.basis (Finset.univ : Finset (Fin N)) α i =
        Polynomial.C (w i) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j)) := by
      simp only [Lagrange.basis, Lagrange.basisDivisor, w]
      have hC_inv : Polynomial.C (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹ =
          ∏ j ∈ Finset.univ.erase i, Polynomial.C (α i - α j)⁻¹ := by
        rw [← Finset.prod_inv_distrib, map_prod]
      rw [hC_inv, ← Finset.prod_mul_distrib]
    rw [hbasis_eq, Polynomial.coeff_C_mul, ← hprod_deg, hprod_monic.coeff_natDegree, mul_one]
  have hcoeff_top : ∀ Q : Polynomial F, Q.degree < N →
      Q.coeff (N - 1) = ∑ i : Fin N, Q.eval (α i) * w i := by
    intro Q hQ
    have hQ' : Q.degree < (Finset.univ : Finset (Fin N)).card := by
      simpa only [Finset.card_univ, Fintype.card_fin] using hQ
    have hinterp :=
      Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin N))) (v := α) hα.injOn hQ'
    conv_lhs => rw [hinterp, Lagrange.interpolate_apply]
    rw [poly_finset_sum_coeff]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Polynomial.coeff_C_mul, hbasis_coeff i]
  constructor
  · intro hc m
    rcases mem_reedSolomon.mp hc with ⟨p, hpdeg, hpc⟩
    set Q : Polynomial F := p * Polynomial.X ^ (m : ℕ)
    have hQdeg : Q.degree < (N - 1 : ℕ) := by
      have h2 : (Polynomial.X ^ (m : ℕ) : Polynomial F).degree ≤ (m : ℕ) :=
        Polynomial.degree_X_pow_le _
      refine lt_of_le_of_lt (Polynomial.degree_mul_le p _) ?_
      have hsum : p.degree + (Polynomial.X ^ (m : ℕ) : Polynomial F).degree <
          (k : WithBot ℕ) + ((m : ℕ) : WithBot ℕ) := by
        cases hpd : p.degree with
        | bot =>
          rw [WithBot.bot_add, ← Nat.cast_add]
          exact WithBot.bot_lt_coe _
        | coe d =>
          rw [hpd] at hpdeg
          have hd : d < k := WithBot.coe_lt_coe.mp hpdeg
          calc (d : WithBot ℕ) + (Polynomial.X ^ (m : ℕ) : Polynomial F).degree
              ≤ (d : WithBot ℕ) + (m : ℕ) := add_le_add_right h2 _
            _ < (k : WithBot ℕ) + ((m : ℕ) : WithBot ℕ) := by
                have hlt : d + (m : ℕ) < k + (m : ℕ) := by omega
                exact_mod_cast hlt
      refine lt_of_lt_of_le hsum ?_
      have hle : k + (m : ℕ) ≤ N - 1 := by omega
      exact_mod_cast hle
    have hQdegN : Q.degree < N :=
      lt_of_lt_of_le hQdeg (by exact_mod_cast (by omega : N - 1 ≤ N))
    have htop0 : Q.coeff (N - 1) = 0 := Polynomial.coeff_eq_zero_of_degree_lt hQdeg
    have htop_eq := hcoeff_top Q hQdegN
    rw [htop0] at htop_eq
    symm
    convert htop_eq using 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hpci : p.eval (α i) = c i := congr_fun hpc i
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hpci]
    ring
  · intro horth
    set P : Polynomial F := Lagrange.interpolate Finset.univ α c
    have hP_eval : (fun i : Fin N => P.eval (α i)) = c := by
      ext i
      exact Lagrange.eval_interpolate_at_node c hα.injOn (Finset.mem_univ i)
    have hP_degN : P.degree < N := by
      have h :=
        Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin N))) (v := α) c hα.injOn
      simpa only [Finset.card_univ, Fintype.card_fin] using h
    have hstep : ∀ s : ℕ, s ≤ N - k → P.degree < (N - s : ℕ) := by
      intro s
      induction s with
      | zero =>
        intro _
        simpa only [Nat.sub_zero] using hP_degN
      | succ s ih =>
        intro hs
        have hprev : P.degree < (N - s : ℕ) := ih (by omega)
        set Q : Polynomial F := P * Polynomial.X ^ s
        have hQdegN : Q.degree < N := by
          refine lt_of_le_of_lt (Polynomial.degree_mul_le P _) ?_
          cases hpd : P.degree with
          | bot =>
            rw [WithBot.bot_add]
            exact WithBot.bot_lt_coe _
          | coe d =>
            rw [hpd] at hprev
            have hd : d < N - s := WithBot.coe_lt_coe.mp hprev
            have h2 : (Polynomial.X ^ s : Polynomial F).degree ≤ (s : ℕ) :=
              Polynomial.degree_X_pow_le s
            calc (d : WithBot ℕ) + (Polynomial.X ^ s : Polynomial F).degree
                ≤ (d : WithBot ℕ) + (s : ℕ) := add_le_add_right h2 _
              _ < (N : WithBot ℕ) := by
                  have hlt : d + s < N := by omega
                  exact_mod_cast hlt
        have htop_zero : Q.coeff (N - 1) = 0 := by
          rw [hcoeff_top Q hQdegN]
          have hm := horth ⟨s, by omega⟩
          convert hm using 1
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hPi : P.eval (α i) = c i := congr_fun hP_eval i
          simp only [Q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hPi]
          ring
        have hPcoeff : P.coeff (N - (s + 1)) = 0 := by
          have h1 : Q.coeff (N - 1) = P.coeff (N - 1 - s) := by
            simp only [Q, Polynomial.coeff_mul_X_pow']
            have hle : s ≤ N - 1 := by omega
            rw [ite_eq_left hle]
          have h2 : N - 1 - s = N - (s + 1) := by omega
          rw [← h2, ← h1, htop_zero]
        by_cases hP0 : P = 0
        · simp only [hP0, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hP0] at hprev ⊢
          have hnat : P.natDegree < N - s := WithBot.coe_lt_coe.mp hprev
          have hne_top : P.natDegree ≠ N - (s + 1) := by
            intro heq
            exact Polynomial.leadingCoeff_ne_zero.mpr hP0
              (by rw [Polynomial.leadingCoeff, heq]; exact hPcoeff)
          have hlt : P.natDegree < N - (s + 1) := by omega
          exact_mod_cast hlt
    exact mem_reedSolomon.mpr
      ⟨P, by simpa only [Nat.sub_sub_self hk] using hstep (N - k) le_rfl, hP_eval⟩

end Cslib.Code.LinearCodeIOPP
