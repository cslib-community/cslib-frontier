/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Basic
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Duality
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Prices.Law
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Prices.Norm
import Mathlib.Algebra.BigOperators.Field

/-!
# Bounded-width covers for finite wire motifs

For each spectral point, suppose some integer supply widths dominate the demand price
and have energy at most `B`. The positive weights in the energy need no normalization.
Then `exists_width_cover` gives exact covers of large demand powers using a subexponential
number of products. Packing each product adds widths along each wire (`pack_width_cover`).
For a power of order `n`, the resulting widths have energy at most `n ^ 2 * B`.
-/

public section

namespace Cslib.PartyTensor

open Finset Cslib.Circuits.Arithmetic.Separation.Prices

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The product of the wires of dimensions `2 ^ width e` over the parties. -/
abbrev binaryWireProduct (K : Type) [CommSemiring K] {E : Type} [Fintype E] [DecidableEq E]
    (src dst : E → I) (width : E → ℕ) : PartyTensor K I :=
  wires K src dst fun e => 2 ^ width e

omit [Fintype I] in
private theorem has_nonzero_entry (K : Type) [Field K] {E : Type} [Fintype E] [DecidableEq E]
    (src dst : E → I) (w : E → ℕ) :
    ∃ x, (binaryWireProduct K src dst w).entry x ≠ 0 := by
  refine ⟨fun _ e _ => ⟨0, by positivity⟩, ?_⟩
  simp [binaryWireProduct, wires, PartyTensor.prod, wire, push, unit]

/-- Grouping a product of supplies by its total bit widths costs at most the square of its
number of factors times the single-factor energy budget. -/
theorem sum_width_energy {S ι : Type*} [Fintype S] {q : S → ℝ}
    (hq : ∀ e, 0 < q e) [Fintype ι] (w : ι → S → ℕ) (v : ι → ℕ)
    {B : ℝ} (hw : ∀ i, ∑ e, (w i e : ℝ) ^ 2 / q e ≤ B) :
    ∑ e, (∑ i, (v i : ℝ) * w i e) ^ 2 / q e ≤ (∑ i, (v i : ℝ)) ^ 2 * B := by
  classical
  let n := ∑ i, (v i : ℝ)
  have hn : 0 ≤ n := sum_nonneg fun _ _ => Nat.cast_nonneg _
  calc
    _ ≤ ∑ e, (n * ∑ i, (v i : ℝ) * (w i e : ℝ) ^ 2) / q e := by
      refine sum_le_sum fun e _ => div_le_div_of_nonneg_right ?_ (hq e).le
      exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => Nat.cast_nonneg (v i))
        (fun i _ => mul_nonneg (Nat.cast_nonneg (v i)) (sq_nonneg (w i e : ℝ)))
        fun _ _ => le_of_eq (by ring)
    _ = n * ∑ i, (v i : ℝ) * ∑ e, (w i e : ℝ) ^ 2 / q e := by
      simp only [mul_div_assoc, sum_div, mul_sum]
      rw [sum_comm]
    _ ≤ n * ∑ i, (v i : ℝ) * B := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hw i) (Nat.cast_nonneg _)) hn
    _ = _ := by rw [← sum_mul, sq, mul_assoc]

/-- Any finite motif whose supply widths can meet every spectral price within a fixed
energy budget gives exact covers of large demand powers by products of bounded supplies. -/
theorem exists_width_cover {K : Type} [Field K] [Nonempty I]
    {D S : Type} [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S]
    (demandSrc demandTgt : D → I) (supplySrc supplyTgt : S → I) (b : D → ℕ)
    (q : S → ℝ) (hq : ∀ e, 0 < q e) {B : ℝ}
    (hc : ∀ F : SpectralPoint K I, ∃ w : S → ℕ,
      (∑ e, (b e : ℝ) * F.wireExponent (demandSrc e) (demandTgt e)) ≤
        ∑ e, (w e : ℝ) * F.wireExponent (supplySrc e) (supplyTgt e) ∧
      ∑ e, (w e : ℝ) ^ 2 / q e ≤ B) :
    ∃ W : Finset (S → ℕ), (∀ w ∈ W, ∑ e, (w e : ℝ) ^ 2 / q e ≤ B) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∃ (m : ℕ) (v : Fin m → W → ℕ),
        (m : ℝ) ≤ 2 ^ (ε * n) ∧ (∀ i, ∑ w, v i w = n) ∧
        (∀ i, ∑ e, (∑ w : W, (v i w : ℝ) * w.val e) ^ 2 / q e ≤ (n : ℝ) ^ 2 * B) ∧
        ((binaryWireProduct K demandSrc demandTgt b) ^ n).CoveredBy
          (fun i => PartyTensor.prod fun w : W => binaryWireProduct K supplySrc supplyTgt w.val ^
            v i w) := by
  classical
  obtain ⟨w₀, -, hw₀⟩ := hc (SpectralPoint.support K I)
  have hB : 0 ≤ B := le_trans (sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (hq e).le) hw₀
  have hfin : {w : S → ℕ | ∑ e, (w e : ℝ) ^ 2 / q e ≤ B}.Finite := by
    rw [← Set.finite_coe_iff]
    simpa only [Loads, loadNorm, Real.sqrt_le_sqrt_iff hB] using! finite_loads q hq (Real.sqrt B)
  let W := hfin.toFinset
  have hmem (w) : w ∈ W ↔ ∑ e, (w e : ℝ) ^ 2 / q e ≤ B := hfin.mem_toFinset
  refine ⟨W, fun w hw => (hmem w).mp hw, fun ε hε => ?_⟩
  suffices cover : ∃ N : ℕ, ∀ n ≥ N, ∃ (m : ℕ) (v : Fin m → W → ℕ),
      (m : ℝ) ≤ 2 ^ (ε * n) ∧ (∀ i, ∑ w, v i w = n) ∧
      ((binaryWireProduct K demandSrc demandTgt b) ^ n).CoveredBy
        (fun i => PartyTensor.prod fun w : W => (binaryWireProduct K supplySrc supplyTgt w.val) ^
          v i w) by
    obtain ⟨N, hN⟩ := cover
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨m, v, hm, hv, hcov⟩ := hN n hn
    refine ⟨m, v, hm, hv, fun i => ?_, hcov⟩
    have he := sum_width_energy hq (fun w : W => w.val) (v i)
      (B := B) (fun w => (hmem _).mp w.property)
    simpa only [← Nat.cast_sum, hv i] using he
  apply exists_coveredBy_pow_of_forall_le (has_nonzero_entry K _ _ b)
    (show ∃ w : W, ∃ x, (binaryWireProduct K supplySrc supplyTgt w.val).entry x ≠ 0 from
      ⟨⟨w₀, (hmem _).mpr hw₀⟩, has_nonzero_entry K _ _ _⟩) _ hε
  intro F
  obtain ⟨w, hprice, henergy⟩ := hc F
  refine ⟨⟨w, (hmem w).mpr henergy⟩, ?_⟩
  simp only [binaryWireProduct, apply_wires_two_pow]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact hprice

variable {K : Type} [Field K]

/-- Pack repeated factors of each wire into a single wire of the total bit width on each
edge. The cover after packing has the original number of local-map summands. -/
theorem pack_width_cover {D S : Type} [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S]
    (demandSrc demandTgt : D → I) (supplySrc supplyTgt : S → I) {n m : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : D → ℕ) (w : ι → S → ℕ) (v : Fin m → ι → ℕ)
    (h : ((binaryWireProduct K demandSrc demandTgt b) ^ n).CoveredBy
      (fun k => PartyTensor.prod fun i => binaryWireProduct K supplySrc supplyTgt (w i) ^ v k i)) :
    (binaryWireProduct K demandSrc demandTgt (fun e => n * b e)).CoveredBy
      (fun k => binaryWireProduct K supplySrc supplyTgt (fun e => ∑ i, v k i * w i e)) := by
  exact (h.of_le (antisymmRel_wires_pow demandSrc demandTgt b n).2).mono fun k =>
    (antisymmRel_prod_wires_pow supplySrc supplyTgt w (v k)).1

end Cslib.PartyTensor
