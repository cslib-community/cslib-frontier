/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Code.HypergraphProduct
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# Tests for Tillich–Zémor Hypergraph Product Codes

Concrete non-vacuity witnesses and boundary tests for
`CslibFrontier.Foundations.Data.Code.HypergraphProduct`:
* `[[18, 2, 3]]` `3 × 3` toric code `HGP(H_rep3, H_rep3)`: CSS orthogonality, exact row/column
  weights `≤ 4` / `≤ 2`, Künneth logical dimension `2`, minimum logical distances `d_Z ≥ 3` and
  `d_X ≥ 3`, and an explicit weight-`3` nontrivial logical codeword showing sharpness;
* `[[13, 1, 3]]` planar surface code `HGP(H_full3, H_full3)` exercising `hgpFin_self_distZ` and
  `hgpFin_self_distX` with trivial cokernel (`ker Hᵀ = ⊥`);
* `r = 0` boundary check confirming `hgpFin_kunneth_finrank` on empty parity-check matrices;
* concrete `m = 1` parameter witness for the Tillich–Zémor family (`2048 ^ 2 < tzNumQubits 1`,
  strictly positive logical dimension, check count, and distance lower bound).
-/

namespace CslibFrontierTests.Foundations.Data.Code.HypergraphProduct

open Cslib.Code Matrix Finset

/-! ### 1. Concrete `[[18, 2, 3]]` `3 × 3` Toric Code Witness (`HGP(H_rep3, H_rep3)`) -/

/-- `HGP(repCyclic3, repCyclic3)` yields an `[[18, 2, 3]]` CSS code with row weight `≤ 4`, column
weight `≤ 2`, Künneth logical dimension `2`, and exact minimum logical distances `d_Z ≥ 3`,
`d_X ≥ 3`, witnessed by an explicit weight-`3` logical vector. -/
example :
    let repCyclic3 : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 1, 0; 0, 1, 1; 1, 0, 1]
    let HX := hgpHXFin repCyclic3 repCyclic3
    let HZ := hgpHZFin repCyclic3 repCyclic3
    HX * HZᵀ = 0 ∧
    (∀ i, hammingNorm (HX i) ≤ 4) ∧
    (∀ j, hammingNorm (HZ j) ≤ 4) ∧
    (∀ q, hammingNorm (fun i => HX i q) ≤ 2) ∧
    (∀ q, hammingNorm (fun j => HZ j q) ≤ 2) ∧
    Module.finrank (ZMod 2) (parityCheckCode HZ) - HX.rank = 2 ∧
    (∀ v ∈ parityCheckCode HZ, v ∉ LinearMap.range HXᵀ.mulVecLin → 3 ≤ hammingNorm v) ∧
    (∀ v ∈ parityCheckCode HX, v ∉ LinearMap.range HZᵀ.mulVecLin → 3 ≤ hammingNorm v) ∧
    (∃ v ∈ parityCheckCode HZ, v ∉ LinearMap.range HXᵀ.mulVecLin ∧ hammingNorm v = 3) := by
  intro repCyclic3 HX HZ
  have hker : ∀ x : Fin 3 → ZMod 2,
      x ∈ parityCheckCode repCyclic3 ↔ x = 0 ∨ x = fun _ => 1 := by
    decide
  have hkerT : ∀ x : Fin 3 → ZMod 2,
      x ∈ parityCheckCode repCyclic3ᵀ ↔ x = 0 ∨ x = fun _ => 1 := by
    decide
  have hfin : ∀ M : Matrix (Fin 3) (Fin 3) (ZMod 2),
      (∀ x : Fin 3 → ZMod 2, x ∈ parityCheckCode M ↔ x = 0 ∨ x = fun _ => 1) →
      Module.finrank (ZMod 2) (parityCheckCode M) = 1 := by
    intro M hM
    have hcard : Nat.card (parityCheckCode M) = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun x : Fin 3 → ZMod 2 => x ∈ parityCheckCode M) =
          {0, fun _ => 1} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hM]
      rw [hfilt, Finset.card_pair (by decide)]
    have hpow := card_linearCode_eq_pow_finrank (parityCheckCode M)
    rw [ZMod.card, hcard] at hpow
    have hpow' : 2 ^ 1 = 2 ^ Module.finrank (ZMod 2) (parityCheckCode M) := by simpa using hpow
    exact (Nat.pow_right_injective (by norm_num) hpow').symm
  have hdist : ∀ x : Fin 3 → ZMod 2, x ∈ parityCheckCode repCyclic3 → x ≠ 0 → 3 ≤ hammingNorm x :=
    fun x hx hx0 => (hker x).mp hx |>.elim (fun h => absurd h hx0) (fun h => h ▸ by decide)
  have hdistT : ∀ x : Fin 3 → ZMod 2, x ∈ parityCheckCode repCyclic3ᵀ → x ≠ 0 →
      3 ≤ hammingNorm x :=
    fun x hx hx0 => (hkerT x).mp hx |>.elim (fun h => absurd h hx0) (fun h => h ▸ by decide)
  have hrow : ∀ i : Fin 3, hammingNorm (repCyclic3 i) ≤ 2 := by decide
  have hcol : ∀ j : Fin 3, hammingNorm (fun i => repCyclic3 i j) ≤ 2 := by decide
  refine ⟨hgpHXFin_mul_hgpHZFin_transpose repCyclic3 repCyclic3,
    fun i => (hammingNorm_hgpHXFin_row_le repCyclic3 repCyclic3 hrow hcol i).trans (by norm_num),
    fun j => (hammingNorm_hgpHZFin_row_le repCyclic3 repCyclic3 hrow hcol j).trans (by norm_num),
    fun q => by simpa only [max_self] using
      hammingNorm_hgpHXFin_col_le repCyclic3 repCyclic3 hcol hrow q,
    fun q => by simpa only [max_self] using
      hammingNorm_hgpHZFin_col_le repCyclic3 repCyclic3 hcol hrow q,
    by rw [hgpFin_kunneth_finrank, hfin repCyclic3 hker, hfin repCyclic3ᵀ hkerT],
    fun _ hv hnt => (hgpFin_distZ repCyclic3 repCyclic3 hv hnt).elim
      (fun ⟨u, hu, hu0, hle⟩ => (hdist u hu hu0).trans hle)
      (fun ⟨w, hw, hw0, hle⟩ => (hdistT w hw hw0).trans hle),
    fun _ hv hnt => (hgpFin_distX repCyclic3 repCyclic3 hv hnt).elim
      (fun ⟨u, hu, hu0, hle⟩ => (hdist u hu hu0).trans hle)
      (fun ⟨w, hw, hw0, hle⟩ => (hdistT w hw hw0).trans hle), ?_⟩
  let v : Fin 18 → ZMod 2 := fun q => if q.val < 3 then 1 else 0
  let z : Fin 18 → ZMod 2 := fun q => if q.val = 0 ∨ q.val = 3 ∨ q.val = 6 then 1 else 0
  have hv_mem : v ∈ parityCheckCode HZ := by decide
  have hv_wt : hammingNorm v = 3 := by decide
  have hz_ker : HX *ᵥ z = 0 := by decide
  have hvz : v ⬝ᵥ z = 1 := by decide
  have hv_nontriv : v ∉ LinearMap.range HXᵀ.mulVecLin := by
    rintro ⟨c, hc⟩
    have h0 : (HXᵀ *ᵥ c) ⬝ᵥ z = 0 := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hz_ker, dotProduct_zero]
    change HXᵀ *ᵥ c = v at hc
    rw [hc, hvz] at h0
    exact one_ne_zero h0
  exact ⟨v, hv_mem, hv_nontriv, hv_wt⟩

/-! ### 2. Concrete `[[13, 1, 3]]` Full-Row-Rank Surface Code (`HGP(H_full3, H_full3)`) -/

/-- Full-row-rank 3-bit repetition check matrix `!![1, 1, 0; 0, 1, 1]` gives a `[[13, 1, 3]]`
planar surface code exercising `hgpFin_self_distZ` and `hgpFin_self_distX`. -/
example :
    let repFull3 : Matrix (Fin 2) (Fin 3) (ZMod 2) := !![1, 1, 0; 0, 1, 1]
    let HX := hgpHXFin repFull3 repFull3
    let HZ := hgpHZFin repFull3 repFull3
    HX * HZᵀ = 0 ∧
    Module.finrank (ZMod 2) (parityCheckCode HZ) - HX.rank = 1 ∧
    (∀ v ∈ parityCheckCode HZ, v ∉ LinearMap.range HXᵀ.mulVecLin → 3 ≤ hammingNorm v) ∧
    (∀ v ∈ parityCheckCode HX, v ∉ LinearMap.range HZᵀ.mulVecLin → 3 ≤ hammingNorm v) := by
  intro repFull3 HX HZ
  have hker : ∀ x : Fin 3 → ZMod 2,
      x ∈ parityCheckCode repFull3 ↔ x = 0 ∨ x = fun _ => 1 := by
    decide
  have hcoker : parityCheckCode repFull3ᵀ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    decide
  have hdist : ∀ u ∈ parityCheckCode repFull3, u ≠ 0 → 3 ≤ hammingNorm u :=
    fun u hu hu0 => (hker u).mp hu |>.elim (fun h => absurd h hu0) (fun h => h ▸ by decide)
  have hk1 : Module.finrank (ZMod 2) (parityCheckCode repFull3) = 1 := by
    have hcard : Nat.card (parityCheckCode repFull3) = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun x : Fin 3 → ZMod 2 => x ∈ parityCheckCode repFull3) =
          {0, fun _ => 1} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hker]
      rw [hfilt, Finset.card_pair (by decide)]
    have hpow := card_linearCode_eq_pow_finrank (parityCheckCode repFull3)
    rw [ZMod.card, hcard] at hpow
    have hpow' : 2 ^ 1 = 2 ^ Module.finrank (ZMod 2) (parityCheckCode repFull3) := by
      simpa using hpow
    exact (Nat.pow_right_injective (by norm_num) hpow').symm
  refine ⟨hgpHXFin_mul_hgpHZFin_transpose repFull3 repFull3, ?_,
    fun _ hv hnt => hgpFin_self_distZ repFull3 hcoker hdist hv hnt,
    fun _ hv hnt => hgpFin_self_distX repFull3 hcoker hdist hv hnt⟩
  rw [hgpFin_kunneth_finrank, hk1, hcoker, finrank_bot]

/-! ### 3. Boundary (`r = 0`) and Tillich–Zémor `m = 1` Parameter Witness -/

/-- Degenerate `r = 0` boundary check: `hgpFin_kunneth_finrank` on empty parity-check matrices of
length `2` gives `2 * 2 + 0 * 0 = 4` logical qubits. -/
example :
    let H0 : Matrix (Fin 0) (Fin 2) (ZMod 2) := Matrix.of fun i _ => Fin.elim0 i
    Module.finrank (ZMod 2) (parityCheckCode (hgpHZFin H0 H0)) - (hgpHXFin H0 H0).rank = 4 := by
  intro H0
  rw [hgpFin_kunneth_finrank]
  have h1 : Module.finrank (ZMod 2) (parityCheckCode H0) = 2 := by
    have h := finrank_parityCheckCode_add_rank H0
    have hr : H0.rank = 0 := Nat.eq_zero_of_le_zero (Matrix.rank_le_card_height H0)
    rw [hr, zero_add, Fintype.card_fin] at h
    exact h
  have h2 : Module.finrank (ZMod 2) (parityCheckCode H0ᵀ) = 0 := by
    have h := finrank_parityCheckCode_add_rank H0ᵀ
    simp only [Fintype.card_fin] at h
    omega
  rw [h1, h2]

/-- Concrete `m = 1` non-vacuity witness for the Tillich–Zémor `[[N, Θ(N), Θ(√N)]]` family:
`2048 ^ 2 < tzNumQubits 1`, strictly positive logical qubits, checks, and distance lower bound. -/
example :
    2048 ^ 2 < tzNumQubits 1 ∧
    1 ≤ Module.finrank (ZMod 2) (parityCheckCode (tzHZ 1)) - (tzHX 1).rank ∧
    0 < tzNumChecksX 1 + tzNumChecksZ 1 ∧
    1 ≤ tzDistLB 1 := by
  have hdeg := tzDegree_ge
  have hN := (tzNumQubits_bounds 1).1
  have hsq : 2048 ^ 2 < (1 * tzDegree) ^ 2 := by
    simp only [one_mul]
    exact Nat.pow_lt_pow_left hdeg (by decide)
  have hlt := tz_rank_lt_finrank 1 le_rfl
  exact ⟨lt_of_lt_of_le hsq hN, by omega, tzNumChecks_pos 1 le_rfl, tzDistLB_pos 1 le_rfl⟩

end CslibFrontierTests.Foundations.Data.Code.HypergraphProduct
