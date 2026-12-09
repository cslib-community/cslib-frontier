/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.FriedmanCodeRigidity

/-!
# Tests for Friedman Hamming-ball linear-code rigidity and Justesen bounds

Client-test module for
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.FriedmanCodeRigidity` exercising:
1. Concrete `K × (K * c)` repetition-code generator matrices `repGen` over both `ZMod 2` and
   `ZMod 3` (odd characteristic) discharging all hypotheses of
   `Matrix.friedman_hammingBall_le_pow_rank`, `Matrix.friedman_rigidity_log_lower_bound`, and
   `Matrix.friedman_exists_row_hammingDist_ge` (including a nonzero rank-`1` approximation `L`).
2. Concrete Justesen instantiations at `(s = 1, r = 64)` (`h = 11`, `143 / 30 > 4.766×` over
   `Matrix.justesenSquareMatrix_rigidity_allRank`), `(s = 2, r = 64)` (`h = 28`,
   `455 / 46 > 9.891×`), and the infinite family `∀ s ≥ 1` at `r = 2 ^ (8 * s)` (strictly above
   `logRank`'s cap and strictly beating `allRank` by `> 4 * s ×`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.FriedmanCodeRigidity

open Finset Matrix

/-- Explicit `K × (K * c)` block-repetition generator matrix over `F`: row `i` is `1` on the `c`
columns with `j / c = i` and `0` elsewhere, giving minimum distance `c`. -/
private def repGen (F : Type*) [Semiring F] (K c : ℕ) : Matrix (Fin K) (Fin (K * c)) F :=
  Matrix.of fun i j => if j.val / c = i.val then 1 else 0

private theorem repGen_dist {F : Type*} [Field F] [DecidableEq F] {K c : ℕ} (u : Fin K → F)
    (hu : u ≠ 0) :
    c ≤ hammingNorm (u ᵥ* repGen F K c) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hu
  let emb : Fin c → Fin (K * c) := fun t =>
    ⟨i₀.val * c + t.val, by nlinarith [i₀.isLt, t.isLt]⟩
  have hinj : Function.Injective emb := fun t₁ t₂ h => by
    have hv := congrArg Fin.val h
    dsimp only [emb] at hv
    exact Fin.ext (by omega)
  have hsub : univ.image emb ⊆ univ.filter fun j : Fin (K * c) => (u ᵥ* repGen F K c) j ≠ 0 := by
    intro j hj
    obtain ⟨t, -, rfl⟩ := mem_image.1 hj
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have hdiv : (i₀.val * c + t.val) / c = i₀.val := by
      have hc : 0 < c := Nat.pos_of_ne_zero fun h0 => by have := t.isLt; omega
      rw [mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt t.isLt, add_zero]
    have hval : (u ᵥ* repGen F K c) (emb t) = u i₀ := by
      simp only [vecMul, dotProduct, repGen, of_apply, emb, hdiv]
      rw [sum_eq_single i₀
        (fun i _ hi => by
          have hne : i₀.val ≠ i.val := fun h => hi (Fin.ext h.symm)
          simp only [hne, ↓reduceIte, mul_zero])
        (fun h => absurd (mem_univ i₀) h)]
      simp only [↓reduceIte, mul_one]
    rw [hval]
    exact hi₀
  calc c = #(univ : Finset (Fin c)) := (Fintype.card_fin c).symm
    _ = #(univ.image emb) := (card_image_of_injective _ hinj).symm
    _ ≤ hammingNorm (u ᵥ* repGen F K c) := card_le_card hsub

-- 1. Concrete non-vacuity witness for `friedman_hammingBall_le_pow_rank` (`K = 4, N = 12, d = 3,
--    r = 3, t = 1` over `ZMod 2`): zeroing the last row shows `rigidity 3 ≤ 3`, so
--    `2 * 1 * (rigidity 3 / 3) ≤ 2 < 3 = d` holds unconditionally.
example :
    ∑ j ∈ range 2, ((4 + 1) / 2).choose j * (Fintype.card (ZMod 2) - 1) ^ j ≤
      Fintype.card (ZMod 2) ^ 3 := by
  let G := repGen (ZMod 2) 4 3
  let B : Matrix (Fin 4) (Fin 12) (ZMod 2) :=
    Matrix.of fun i j => if i.val < 3 then G i j else 0
  have hBrk : B.rank ≤ 3 := by
    let proj : Fin 4 → Fin 3 → ZMod 2 := fun i k => if i.val = k.val then 1 else 0
    let rows3 : Matrix (Fin 3) (Fin 12) (ZMod 2) := Matrix.of fun k j => G ⟨k.val, by omega⟩ j
    have hfact : B = Matrix.of proj * rows3 := by
      ext i j
      simp only [B, Matrix.mul_apply, Matrix.of_apply, proj, rows3]
      by_cases hi : i.val < 3
      · simp only [hi, ↓reduceIte]
        rw [sum_eq_single (⟨i.val, hi⟩ : Fin 3)
          (fun k _ hk => by
            have hne : i.val ≠ k.val := fun h => hk (Fin.ext h.symm)
            simp only [hne, ↓reduceIte, zero_mul])
          (fun h => absurd (mem_univ _) h)]
        simp only [↓reduceIte, one_mul]
      · simp only [hi, ↓reduceIte]
        refine (sum_eq_zero fun k _ => ?_).symm
        have hne : i.val ≠ k.val := by omega
        simp only [hne, ↓reduceIte, zero_mul]
    rw [hfact]
    exact (rank_mul_le_right _ _).trans ((rank_le_card_height _).trans_eq (Fintype.card_fin 3))
  have hdiff : diffCount G B ≤ 3 := by
    rw [diffCount_eq_card_filter]
    decide
  have hrig : G.rigidity 3 ≤ 3 := (rigidity_le hBrk).trans hdiff
  have hlt : 2 * 1 * (G.rigidity 3 / (4 / 2 + 1)) < 3 := by omega
  exact friedman_hammingBall_le_pow_rank G repGen_dist hlt

-- 2. Concrete non-vacuity witnesses for `friedman_rigidity_log_lower_bound` and
--    `friedman_exists_row_hammingDist_ge` over `ZMod 2` (`K = 8, d = 5, r = 1, h = 1`) and over
--    `ZMod 3` (`K = 12, d = 5, r = 1, h = 1`, with a nonzero rank-`1` all-ones matrix `L`),
--    requiring zero decidability casts.
example :
    10 ≤ (repGen (ZMod 2) 8 5).rigidity 1 ∧
      40 ≤ 8 * (repGen (ZMod 2) 8 5).rigidity 1 := by
  have hscale : 2 * 1 * Fintype.card (ZMod 2) ^ 1 ≤ (8 + 1) / 2 := by
    rw [ZMod.card 2]
    decide
  have h := friedman_rigidity_log_lower_bound (K := 8) (N := 8 * 5) (d := 5) (r := 1) (h := 1)
    (by decide) (by decide) hscale (repGen (ZMod 2) 8 5) repGen_dist
  exact ⟨by simpa using h.1, by simpa using h.2⟩

example :
    14 ≤ (repGen (ZMod 3) 12 5).rigidity 1 ∧
      60 ≤ 8 * (repGen (ZMod 3) 12 5).rigidity 1 ∧
      ∃ i : Fin 12,
        5 ≤ 4 * hammingDist (repGen (ZMod 3) 12 5 i) (fun _ => (1 : ZMod 3)) := by
  have hscale : 2 * 1 * Fintype.card (ZMod 3) ^ 1 ≤ (12 + 1) / 2 := by
    rw [ZMod.card 3]
    decide
  have hrig := friedman_rigidity_log_lower_bound (K := 12) (N := 12 * 5) (d := 5) (r := 1)
    (h := 1) (by decide) (by decide) hscale (repGen (ZMod 3) 12 5) repGen_dist
  let L : Matrix (Fin 12) (Fin (12 * 5)) (ZMod 3) :=
    Matrix.of (fun _ (_ : Fin 1) => (1 : ZMod 3)) *
      Matrix.of (fun (_ : Fin 1) _ => (1 : ZMod 3))
  have hL_apply (i : Fin 12) : L i = fun _ => (1 : ZMod 3) := by
    ext j
    simp [L, Matrix.mul_apply]
  have hL_rk : L.rank ≤ 1 :=
    (rank_mul_le_right _ _).trans ((rank_le_card_height _).trans_eq (Fintype.card_fin 1))
  have hscale_row : 2 * 1 * Fintype.card (ZMod 3) ^ 1 ≤ 12 := by
    rw [ZMod.card 3]
    decide
  obtain ⟨i, hi⟩ := friedman_exists_row_hammingDist_ge (K := 12) (N := 12 * 5) (d := 5)
    (r := 1) (h := 1) (by decide) (by decide) hscale_row
    (repGen (ZMod 3) 12 5) L repGen_dist hL_rk
  rw [hL_apply i] at hi
  exact ⟨by simpa using hrig.1, by simpa using hrig.2, i, by simpa using hi⟩

-- 3. Concrete Justesen witnesses at `(s = 1, r = 64)` (`h = 11`, `143 / 30 > 4.766×` over
--    `LinearCode.justesenSquareMatrix_rigidity_allRank`), `(s = 2, r = 64)` (`h = 28`,
--    `455 / 46 > 9.891×`), and the infinite family `∀ s ≥ 1` at `r = 2 ^ (8 * s)` (strictly above
--    `logRank` and strictly beating `allRank` by more than `4 * s ×`).
private theorem log_justesen_s1_r64 :
    Nat.log 2 ((justesenInDim 1 + 1) / (4 * 64)) = 11 := by
  have hdiv : (justesenInDim 1 + 1) / (4 * 64) = 2 ^ 11 := by
    norm_num [justesenInDim]
  rw [hdiv, Nat.log_pow (by decide : 1 < 2)]

private theorem log_justesen_s2_r64 :
    Nat.log 2 ((justesenInDim 2 + 1) / (4 * 64)) = 28 := by
  have hdiv : (justesenInDim 2 + 1) / (4 * 64) = 2 ^ 28 := by
    norm_num [justesenInDim]
  rw [hdiv, Nat.log_pow (by decide : 1 < 2)]

example :
    33 * justesenDim 1 ^ 2 ≤ 153600 * (justesenSquareMatrix 1).rigidity 64 ∧
      33 * (1024 * (64 + 1)) * 30 = 3 * (2048 * (64 + 11)) * 143 ∧
      4766 * 30 < 143 * 1000 := by
  have hh : 1 ≤ Nat.log 2 ((justesenInDim 1 + 1) / (4 * 64)) := by
    rw [log_justesen_s1_r64]
    decide
  have hfr := justesenSquareMatrix_rigidity_friedman (s := 1) (r := 64) (by decide) hh
  dsimp only at hfr
  rw [log_justesen_s1_r64] at hfr
  exact ⟨by simpa using hfr, by decide, by decide⟩

example :
    84 * justesenDim 2 ^ 2 ≤ 188416 * (justesenSquareMatrix 2).rigidity 64 ∧
      84 * (1024 * (64 + 1)) * 46 = 3 * (2048 * (64 + 28)) * 455 ∧
      9891 * 46 < 455 * 1000 := by
  have hh : 1 ≤ Nat.log 2 ((justesenInDim 2 + 1) / (4 * 64)) := by
    rw [log_justesen_s2_r64]
    decide
  have hfr := justesenSquareMatrix_rigidity_friedman (s := 2) (r := 64) (by decide) hh
  dsimp only at hfr
  rw [log_justesen_s2_r64] at hfr
  exact ⟨by simpa using hfr, by decide, by decide⟩

private theorem sixtyFour_mul_sq_le_two_pow_eight_mul (s : ℕ) (hs : 1 ≤ s) :
    64 * s ^ 2 ≤ 2 ^ (8 * s) := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hpow : 2 ^ (8 * (m + 1)) = 256 * 2 ^ (8 * m) := by ring
    rw [hpow]
    nlinarith

private theorem justesen_friedman_explicit_witness (s : ℕ) (hs : 1 ≤ s) :
    let r := 2 ^ (8 * s)
    let h := Nat.log 2 ((justesenInDim s + 1) / (4 * r))
    8 * s + 1 ≤ h ∧
      Nat.log 2 (justesenInDim s) / 2 < r ∧
      r + 1 ≤ justesenInDim s / 2 ∧
      4 * s * (2 * (r + h)) < h * (r + 1) ∧
      3 * h * justesenDim s ^ 2 ≤ 2048 * (r + h) * (justesenSquareMatrix s).rigidity r := by
  intro r h
  have hr_ge : 64 * s ^ 2 ≤ r := sixtyFour_mul_sq_le_two_pow_eight_mul s hs
  have hr1 : 1 ≤ r := by nlinarith
  have hr_sq : r * r = 2 ^ (16 * s) := by
    dsimp only [r]
    rw [← pow_add]
    congr 1
    omega
  have hin_eq : justesenInDim s = 8 * s * (r * r) := by
    have h2 : 2 ^ (16 * s) = 2 * 2 ^ (16 * s - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    dsimp only [justesenInDim]
    rw [hr_sq, h2]
    ring
  have hh_ge : 8 * s + 1 ≤ h := by
    have hp1 : 2 ^ (8 * s + 1) = 2 * r := by
      dsimp only [r]
      rw [pow_succ']
    have hpow_le : 2 ^ (8 * s + 1) ≤ (justesenInDim s + 1) / (4 * r) :=
      (Nat.le_div_iff_mul_le (by omega)).2 (by
        rw [hp1, hin_eq]
        nlinarith)
    dsimp only [h]
    rw [← Nat.log_pow (by decide : 1 < 2) (8 * s + 1)]
    exact Nat.log_mono_right hpow_le
  have hlog_lt : Nat.log 2 (justesenInDim s) / 2 < r := by
    have hrcube : r * (r * r) = 2 ^ (24 * s) := by
      dsimp only [r]
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hin_lt : justesenInDim s < 2 ^ (24 * s) := by
      rw [hin_eq, ← hrcube]
      nlinarith
    have hlt24 : Nat.log 2 (justesenInDim s) < 24 * s :=
      Nat.log_lt_of_lt_pow (by rw [hin_eq]; positivity) hin_lt
    have : 24 * s ≤ r := by nlinarith
    omega
  have hall_range : r + 1 ≤ justesenInDim s / 2 :=
    (Nat.le_div_iff_mul_le Nat.zero_lt_two).2 (by
      rw [hin_eq]
      nlinarith)
  have hgain : 4 * s * (2 * (r + h)) < h * (r + 1) := by
    obtain ⟨dh, hdh⟩ := Nat.exists_eq_add_of_le hh_ge
    obtain ⟨dr, hdr⟩ := Nat.exists_eq_add_of_le hr_ge
    obtain ⟨sm, rfl⟩ := Nat.exists_eq_add_of_le hs
    rw [hdh, hdr]
    have hid :
        (8 * (1 + sm) + 1 + dh) * (64 * (1 + sm) ^ 2 + dr + 1) =
          4 * (1 + sm) * (2 * (64 * (1 + sm) ^ 2 + dr + (8 * (1 + sm) + 1 + dh))) +
            (1 + dr + dh * (64 * sm ^ 2 + 120 * sm + 57 + dr)) := by ring
    omega
  exact ⟨hh_ge, hlog_lt, hall_range, hgain,
    justesenSquareMatrix_rigidity_friedman hr1 (by omega)⟩

end CslibFrontierTests.FriedmanCodeRigidity
