/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.AllRankAndSubfieldCauchyRigidity
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Concrete non-vacuity, tightness, and axiom checks for `AllRankAndSubfieldCauchyRigidity`

Exercises:
1. Tightness of `Matrix.IsTotallyRegular.mul_ceil_div_le_rigidity` on `cauchyNat (ZMod 7) 3` at
   boundary ranks `r = 0` (`rigidity 0 = 9`), `r = 2` (`rigidity 2 = 1`), and `r = 3` (`0 ≤`).
2. Strict quantitative progression `45 < 62 < 65 ≤ (cauchyNat (ZMod 23) 10).rigidity 1` (all well
   above `N - r = 9`) comparing `mul_ceil_div_le_rigidity` (`45`),
   `sub_rigidity_pow_le_kovariSosTuran` (`62`), and `two_mul_sub_rigidity_one_le` (`65`).
3. Concrete `ZMod 2` `galoisCauchySquare` / `mul_rigidity_cauchy_le_galoisCauchySquare` (`32 × 32`
   over `ZMod 2` with `156 ≤ rigidity 1`, `> 5 × (N - r)`) and `galoisCauchySquare_rigidity_lb` at
   `p = 2, e = 8, r = 7` (`1024 × 1024` over `ZMod 2` where Branch 1 gives `15488` and Branch 2
   gives `17173 ≤ C.rigidity 7`, beating both `N - r = 1017` by `16.8×` and Branch 1).
4. Superlinear `paley_frobSq_and_bounded_rigidity` checks beating `q - r`:
   - `GaloisField 7 2` (`q = 49 ≡ 1 mod 4`, `K = ℂ`, `r = 1`) against the **nonzero** rank-`≤ 1`
     all-ones matrix `L = vecMulVec 1 1` (`θ = 1`): `423 ≤ ‖P - L‖_F ^ 2` and
     `106 ≤ diffCount P L` (`> 2.2 × (q - r) = 48`);
   - `ZMod 47` (`q = 47 ≡ 3 mod 4`, `K = ℝ`, `r = 1`) against the **nonzero** rank-`≤ 1` matrix
     `L = vecMulVec 1 (1 / 2)` at fractional `θ = 1 / 2 < 1`: `385 < ‖P - L‖_F ^ 2` and
     `172 ≤ diffCount P L` (`> 3.7 × (q - r) = 46`);
   - `GaloisField 3 3` (`q = 27 ≡ 3 mod 4`, `K = ℂ`, `r = 1`) at sharp `θ = 0` (`L = 0`):
     `109 < ‖P‖_F ^ 2` and `110 ≤ diffCount P 0` (`> 4.2 × (q - r) = 26`).
5. `#guard_msgs` `#print axioms` verification confirming strictly standard Lean axioms
   `{propext, Classical.choice, Quot.sound}` on all seven public theorems.
-/

namespace CslibFrontierTests.AllRankAndSubfieldCauchyRigidity

open scoped BigOperators
open Matrix

-- 1. Tightness of `mul_ceil_div_le_rigidity` on `cauchyNat (ZMod 7) 3` at `r = 0, 1, 2, 3`.
example :
    haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (cauchyNat (ZMod 7) 3).rigidity 0 = 9 ∧
    2 ≤ (cauchyNat (ZMod 7) 3).rigidity 1 ∧
    (cauchyNat (ZMod 7) 3).rigidity 2 = 1 ∧
    0 ≤ (cauchyNat (ZMod 7) 3).rigidity 3 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hA : (cauchyNat (ZMod 7) 3).IsTotallyRegular :=
    isTotallyRegular_cauchyNat_zmod (q := 7) (N := 3) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · simpa using (cauchyNat (ZMod 7) 3).rigidity_le_card 0
    · simpa using hA.mul_ceil_div_le_rigidity 0
  · simpa using hA.mul_ceil_div_le_rigidity 1
  · apply le_antisymm
    · simpa using (cauchyNat (ZMod 7) 3).rigidity_le_sq_sub 2
    · simpa using hA.mul_ceil_div_le_rigidity 2
  · exact hA.mul_ceil_div_le_rigidity 3

-- 2. Strict progression on `cauchyNat (ZMod 23) 10` at target rank `r = 1` (`N - r = 9`):
--    all-rank block bound gives `45`, KST gives `62`, and `K_{2, 2}`-free bound gives `65`.
example :
    haveI : Fact (Nat.Prime 23) := ⟨by decide⟩
    let A := cauchyNat (ZMod 23) 10
    45 ≤ A.rigidity 1 ∧ 62 ≤ A.rigidity 1 ∧ 65 ≤ A.rigidity 1 := by
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  dsimp only
  let A := cauchyNat (ZMod 23) 10
  have hA : A.IsTotallyRegular :=
    isTotallyRegular_cauchyNat_zmod (q := 23) (N := 10) (by decide)
  have hvpv : 45 ≤ A.rigidity 1 := by
    simpa using hA.mul_ceil_div_le_rigidity 1
  have hkst : 62 ≤ A.rigidity 1 := by
    have hk := hA.sub_rigidity_pow_le_kovariSosTuran (r := 1)
    by_contra hlt
    have hge : 29 ≤ 10 * 10 - A.rigidity 1 - 1 * 10 := by omega
    have hge_r : (29 : ℝ) ≤ ((10 * 10 - A.rigidity 1 - 1 * 10 : ℕ) : ℝ) := by exact_mod_cast hge
    have hsq : (29 : ℝ) ^ 2 ≤ ((10 * 10 - A.rigidity 1 - 1 * 10 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hge_r 2
    norm_num at hsq hk
    linarith
  have hreiman : 65 ≤ A.rigidity 1 := by
    have hr := hA.two_mul_sub_rigidity_one_le
    norm_num at hr
    have hsqrt_lt : Real.sqrt 3700 < 61 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    by_contra hlt
    have hge : 36 ≤ 100 - A.rigidity 1 := by omega
    have hge_r : (36 : ℝ) ≤ ((100 - A.rigidity 1 : ℕ) : ℝ) := by exact_mod_cast hge
    linarith
  exact ⟨hvpv, hkst, hreiman⟩

-- 3a. Concrete `galoisCauchySquare` and `mul_rigidity_cauchy_le_galoisCauchySquare` over
--     `GaloisField 2 4` -> `ZMod 2` (`32 × 32` matrix: `156 ≤ rigidity 1`, beating `N - r = 31`).
example :
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ (b : Module.Basis (Fin 4) (ZMod 2) (GaloisField 2 4))
      (x y : Fin 8 → GaloisField 2 4),
      156 ≤ (galoisCauchySquare b x y).rigidity 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let E := GaloisField 2 4
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = 16 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)]
    norm_num
  have hfin : Module.finrank (ZMod 2) E = 4 := GaloisField.finrank 2 (by decide)
  let b : Module.Basis (Fin 4) (ZMod 2) E :=
    (Module.finBasis (ZMod 2) E).reindex (finCongr hfin)
  let eqv : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let x : Fin 8 → E := fun i => eqv ⟨i.val, by omega⟩
  let y : Fin 8 → E := fun j => eqv ⟨8 + j.val, by omega⟩
  have hx : Function.Injective x := fun i₁ i₂ h => by
    have hv : i₁.val = i₂.val := congrArg (@Fin.val (Fintype.card E)) (eqv.injective h)
    exact Fin.ext hv
  have hy : Function.Injective y := fun j₁ j₂ h => by
    have hv : 8 + j₁.val = 8 + j₂.val := congrArg Fin.val (eqv.injective h)
    exact Fin.ext (by omega)
  have hxy : ∀ i j, x i ≠ y j := fun i j h => by
    have hv : i.val = 8 + j.val := congrArg Fin.val (eqv.injective h)
    omega
  have hA : (cauchy x y).IsTotallyRegular := isTotallyRegular_cauchy hx hy hxy
  have h39 : 39 ≤ (cauchy x y).rigidity 1 := by
    have hr := hA.two_mul_sub_rigidity_one_le
    norm_num at hr
    have hsqrt_lt : Real.sqrt 1856 < 44 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    by_contra hlt
    have hge : 26 ≤ 64 - (cauchy x y).rigidity 1 := by omega
    have hge_r : (26 : ℝ) ≤ ((64 - (cauchy x y).rigidity 1 : ℕ) : ℝ) := by exact_mod_cast hge
    linarith
  have htile := mul_rigidity_cauchy_le_galoisCauchySquare b x y 1
  exact ⟨b, x, y, (Nat.mul_le_mul_left 4 h39).trans htile⟩

-- 3b. Both branches of `galoisCauchySquare_rigidity_lb` at `p = 2, e = 8, r = 7`
--     (`1024 × 1024` over `ZMod 2`, where `N - r = 1017 < 15488 < 17173 ≤ C.rigidity 7`).
example :
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ C : Matrix (Fin 1024) (Fin 1024) (ZMod 2),
      15488 ≤ C.rigidity 7 ∧ 17173 ≤ C.rigidity 7 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨C, hall, hlog⟩ := galoisCauchySquare_rigidity_lb 2 8 (by decide)
  have hb1 : 15488 ≤ C.rigidity 7 := by
    simpa using hall 7
  have h7_real := hlog 7 (by decide) (by decide) (by decide)
  norm_num at h7_real
  -- `7 ^ 135 < 2 ^ 379` gives `2 ^ 566 < (128 / 7) ^ 135`, hence `566 / 135 < log₂ (128 / 7)`.
  have hpow_lt : (2 : ℝ) ^ 566 < ((128 : ℝ) / 7) ^ 135 := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    have h7_chunk : (7 : ℝ) ^ 45 * (7 : ℝ) ^ 45 * (7 : ℝ) ^ 45 <
        (2 : ℝ) ^ 127 * (2 : ℝ) ^ 126 * (2 : ℝ) ^ 126 := by norm_num
    have h7_lt : (7 : ℝ) ^ 135 < (2 : ℝ) ^ 379 := by
      simpa only [← pow_add] using h7_chunk
    have hmul : (2 : ℝ) ^ 566 * (7 : ℝ) ^ 135 < (2 : ℝ) ^ 566 * (2 : ℝ) ^ 379 :=
      mul_lt_mul_of_pos_left h7_lt (by positivity)
    have h128 : (2 : ℝ) ^ 566 * (2 : ℝ) ^ 379 = (128 : ℝ) ^ 135 := by
      rw [← pow_add, show 566 + 379 = 7 * 135 by rfl, pow_mul]
      norm_num
    exact hmul.trans_eq h128
  have hlog_pow := Real.log_lt_log (by positivity) hpow_lt
  rw [Real.log_pow, Real.log_pow] at hlog_pow
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrat_lt : (566 : ℝ) / 135 < Real.log ((128 : ℝ) / 7) / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]
    nlinarith
  have h17172_lt : (17172 : ℝ) < (C.rigidity 7 : ℝ) := by linarith
  have h17172_nat : 17172 < C.rigidity 7 := by exact_mod_cast h17172_lt
  exact ⟨C, hb1, by omega⟩

-- 4a. Superlinear Paley rigidity on `GaloisField 7 2` (`q = 49 ≡ 1 mod 4`, `K = ℂ`, `r = 1`)
--     against the NONZERO rank-`1` all-ones matrix `L = vecMulVec 1 1` (`106 > 48 = q - r`).
open Classical in
example :
    haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ (_ : Fintype (GaloisField 7 2)),
      let P : Matrix (GaloisField 7 2) (GaloisField 7 2) ℂ :=
        Matrix.of fun x y => if y ≠ x ∧ IsSquare (y - x) then 1 else 0
      let L : Matrix (GaloisField 7 2) (GaloisField 7 2) ℂ :=
        vecMulVec (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ))
      L ≠ 0 ∧
      (423 : ℝ) ≤ ∑ x : GaloisField 7 2, ∑ y : GaloisField 7 2, ‖P x y - L x y‖ ^ 2 ∧
      106 ≤ diffCount P L := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : Fintype (GaloisField 7 2) := Fintype.ofFinite (GaloisField 7 2)
  refine ⟨inferInstance, ?_⟩
  let P : Matrix (GaloisField 7 2) (GaloisField 7 2) ℂ :=
    Matrix.of fun x y => if y ≠ x ∧ IsSquare (y - x) then 1 else 0
  let L : Matrix (GaloisField 7 2) (GaloisField 7 2) ℂ :=
    vecMulVec (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ))
  change L ≠ 0 ∧
    (423 : ℝ) ≤ ∑ x : GaloisField 7 2, ∑ y : GaloisField 7 2, ‖P x y - L x y‖ ^ 2 ∧
    106 ≤ diffCount P L
  have hL_ne : L ≠ 0 := fun h0 => by
    have h00 : L 0 0 = 0 := by rw [h0]; rfl
    simp [L, vecMulVec_apply] at h00
  have hcard49 : Fintype.card (GaloisField 7 2) = 49 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 7 2 (by decide)]
    norm_num
  have hodd49 : Fintype.card (GaloisField 7 2) % 2 = 1 := by rw [hcard49]
  have hL_rank : L.rank ≤ 1 := rank_vecMulVec_le _ _
  obtain ⟨hfrob, hbd⟩ := paley_frobSq_and_bounded_rigidity hodd49 L hL_rank
  have hsqrt49 : Real.sqrt (49 : ℝ) = 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hcard49, show ((49 : ℕ) : ℝ) = 49 by norm_num,
    show ((49 - 1 - 1 : ℕ) : ℝ) = 47 by norm_num, hsqrt49] at hfrob hbd
  have hfrob' : (423 : ℝ) ≤
      ∑ x : GaloisField 7 2, ∑ y : GaloisField 7 2, ‖P x y - L x y‖ ^ 2 := by
    linarith
  have hL_norm : ∀ x y : GaloisField 7 2, ‖L x y‖ ≤ 1 := fun _ _ => by
    simp [L, vecMulVec_apply]
  have hbd1 := hbd 1 hL_norm
  have hgt105 : (105 : ℝ) < (diffCount P L : ℝ) := by linarith
  have hgt105_nat : 105 < diffCount P L := by exact_mod_cast hgt105
  exact ⟨hL_ne, hfrob', by omega⟩

-- 4b. Superlinear Paley rigidity on `ZMod 47` (`q = 47 ≡ 3 mod 4`, `K = ℝ`, `r = 1`) against the
--     NONZERO rank-`1` matrix `L = vecMulVec 1 (1 / 2)` at fractional `θ = 1 / 2 < 1`
--     (`172 ≤ diffCount P L`, beating `q - r = 46` by `> 3.7×`).
open Classical in
example :
    haveI : Fact (Nat.Prime 47) := ⟨by decide⟩
    let P : Matrix (ZMod 47) (ZMod 47) ℝ :=
      Matrix.of fun x y => if y ≠ x ∧ IsSquare (y - x) then 1 else 0
    let L : Matrix (ZMod 47) (ZMod 47) ℝ :=
      vecMulVec (fun _ => (1 : ℝ)) (fun _ => (1 / 2 : ℝ))
    L ≠ 0 ∧
    (385 : ℝ) < ∑ x : ZMod 47, ∑ y : ZMod 47, ‖P x y - L x y‖ ^ 2 ∧
    172 ≤ diffCount P L := by
  let _ : Fact (Nat.Prime 47) := ⟨by decide⟩
  let P : Matrix (ZMod 47) (ZMod 47) ℝ :=
    Matrix.of fun x y => if y ≠ x ∧ IsSquare (y - x) then 1 else 0
  let L : Matrix (ZMod 47) (ZMod 47) ℝ :=
    vecMulVec (fun _ => (1 : ℝ)) (fun _ => (1 / 2 : ℝ))
  change L ≠ 0 ∧
    (385 : ℝ) < ∑ x : ZMod 47, ∑ y : ZMod 47, ‖P x y - L x y‖ ^ 2 ∧
    172 ≤ diffCount P L
  have hL_ne : L ≠ 0 := fun h0 => by
    have h00 : L 0 0 = 0 := by rw [h0]; rfl
    norm_num [L, vecMulVec_apply] at h00
  have hodd47 : Fintype.card (ZMod 47) % 2 = 1 := by rw [ZMod.card]
  have hL_rank : L.rank ≤ 1 := rank_vecMulVec_le _ _
  obtain ⟨hfrob, hbd⟩ := paley_frobSq_and_bounded_rigidity hodd47 L hL_rank
  have hfrob_P : ((Real.sqrt (Fintype.card (ZMod 47)) - 1) ^ 2 / 4) *
      ((Fintype.card (ZMod 47) - 1 - 1 : ℕ) : ℝ) ≤
      ∑ x : ZMod 47, ∑ y : ZMod 47, ‖P x y - L x y‖ ^ 2 := by
    refine hfrob.trans_eq (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
    congr 3
    simp only [P, of_apply]
    split_ifs <;> rfl
  have hL_norm : ∀ x y : ZMod 47, ‖L x y‖ ≤ 1 / 2 := fun _ _ => by
    dsimp only [L]
    simp only [vecMulVec_apply, Real.norm_eq_abs]
    norm_num
  have hbd_P : (Real.sqrt (Fintype.card (ZMod 47)) - 1) ^ 2 *
      ((Fintype.card (ZMod 47) - 1 - 1 : ℕ) : ℝ) ≤
      4 * (1 / 2 + 1) ^ 2 * (diffCount P L : ℝ) := by
    refine (hbd (1 / 2) hL_norm).trans_eq ?_
    congr 2
    congr 1
    exact Matrix.ext fun x y => by simp only [P, of_apply]; split_ifs <;> rfl
  rw [ZMod.card 47, show ((47 : ℕ) : ℝ) = 47 by norm_num,
    show ((47 - 1 - 1 : ℕ) : ℝ) = 45 by norm_num] at hfrob_P hbd_P
  have hsqrt47 : (137 : ℝ) / 20 < Real.sqrt 47 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsq47 : ((117 : ℝ) / 20) ^ 2 < (Real.sqrt 47 - 1) ^ 2 := by nlinarith
  have hfrob_gt : (385 : ℝ) < ∑ x : ZMod 47, ∑ y : ZMod 47, ‖P x y - L x y‖ ^ 2 := by linarith
  have hgt171 : (171 : ℝ) < (diffCount P L : ℝ) := by linarith
  have hgt171_nat : 171 < diffCount P L := by exact_mod_cast hgt171
  exact ⟨hL_ne, hfrob_gt, by omega⟩

-- 4c. Sharp `θ = 0` specialization (`L = 0`) on `GaloisField 3 3` (`q = 27 ≡ 3 mod 4`, `K = ℂ`,
--     `r = 1`), yielding `110 ≤ diffCount P 0` (`> 4.2 × (q - r) = 26`).
open Classical in
example :
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ (_ : Fintype (GaloisField 3 3)),
      let P₂₇ : Matrix (GaloisField 3 3) (GaloisField 3 3) ℂ :=
        Matrix.of fun x y => if y ≠ x ∧ IsSquare (y - x) then 1 else 0
      (109 : ℝ) < ∑ x : GaloisField 3 3, ∑ y : GaloisField 3 3, ‖P₂₇ x y‖ ^ 2 ∧
      110 ≤ diffCount P₂₇ 0 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
  refine ⟨inferInstance, ?_⟩
  let P₂₇ : Matrix (GaloisField 3 3) (GaloisField 3 3) ℂ :=
    Matrix.of fun x y => if y ≠ x ∧ IsSquare (y - x) then 1 else 0
  change (109 : ℝ) < ∑ x : GaloisField 3 3, ∑ y : GaloisField 3 3, ‖P₂₇ x y‖ ^ 2 ∧
    110 ≤ diffCount P₂₇ 0
  have hcard27 : Fintype.card (GaloisField 3 3) = 27 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 3 (by decide)]
    norm_num
  have hodd27 : Fintype.card (GaloisField 3 3) % 2 = 1 := by rw [hcard27]
  have h0_rank : (0 : Matrix (GaloisField 3 3) (GaloisField 3 3) ℂ).rank ≤ 1 := by simp
  obtain ⟨hfrob, hbd⟩ := paley_frobSq_and_bounded_rigidity hodd27 0 h0_rank
  have hfrob_P : ((Real.sqrt (Fintype.card (GaloisField 3 3)) - 1) ^ 2 / 4) *
      ((Fintype.card (GaloisField 3 3) - 1 - 1 : ℕ) : ℝ) ≤
      ∑ x : GaloisField 3 3, ∑ y : GaloisField 3 3, ‖P₂₇ x y‖ ^ 2 := by
    refine hfrob.trans_eq (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
    have h0 : (0 : Matrix (GaloisField 3 3) (GaloisField 3 3) ℂ) x y = 0 := rfl
    rw [h0, sub_zero]
  have hbd0 : (Real.sqrt (Fintype.card (GaloisField 3 3)) - 1) ^ 2 *
      ((Fintype.card (GaloisField 3 3) - 1 - 1 : ℕ) : ℝ) ≤
      4 * (0 + 1) ^ 2 * (diffCount P₂₇ 0 : ℝ) :=
    hbd 0 (fun _ _ => by simp)
  rw [hcard27, show ((27 : ℕ) : ℝ) = 27 by norm_num,
    show ((27 - 1 - 1 : ℕ) : ℝ) = 25 by norm_num] at hfrob_P hbd0
  have hsqrt27 : (519 : ℝ) / 100 < Real.sqrt 27 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsq27 : ((419 : ℝ) / 100) ^ 2 < (Real.sqrt 27 - 1) ^ 2 := by nlinarith
  have hfrob_gt : (109 : ℝ) < ∑ x : GaloisField 3 3, ∑ y : GaloisField 3 3, ‖P₂₇ x y‖ ^ 2 := by
    linarith
  have hgt109 : (109 : ℝ) < (diffCount P₂₇ 0 : ℝ) := by linarith
  have hgt109_nat : 109 < diffCount P₂₇ 0 := by exact_mod_cast hgt109
  exact ⟨hfrob_gt, by omega⟩

-- 5. Strict standard-3 axiom verification on all seven public theorems.
/--
info: 'Matrix.IsTotallyRegular.mul_ceil_div_le_rigidity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.IsTotallyRegular.mul_ceil_div_le_rigidity

/--
info: 'Matrix.IsTotallyRegular.sub_rigidity_pow_le_kovariSosTuran' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.IsTotallyRegular.sub_rigidity_pow_le_kovariSosTuran

/--
info: 'Matrix.IsTotallyRegular.two_mul_sub_rigidity_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.IsTotallyRegular.two_mul_sub_rigidity_one_le

/--
info: 'Matrix.rigidity_le_galoisRowExpand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.rigidity_le_galoisRowExpand

/--
info: 'Matrix.mul_rigidity_cauchy_le_galoisCauchySquare' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_rigidity_cauchy_le_galoisCauchySquare

/--
info: 'Matrix.galoisCauchySquare_rigidity_lb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.galoisCauchySquare_rigidity_lb

/--
info: 'Matrix.paley_frobSq_and_bounded_rigidity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.paley_frobSq_and_bounded_rigidity

end CslibFrontierTests.AllRankAndSubfieldCauchyRigidity
