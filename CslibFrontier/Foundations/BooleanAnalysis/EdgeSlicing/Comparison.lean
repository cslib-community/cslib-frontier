/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.EdgeSlicing.Energy
public import CslibFrontier.Foundations.BooleanAnalysis.EdgeSlicing.Averaging

/-!
# Comparison after raising one exponent (Wang–Zhang, Lemma 2.2)

Prototype. `m` affine forms `L_j = b_j + ∑ a_{ji} x_i` on `{±1}^n`, nonzero on every vertex, slice
every edge. For a state `s`, `F_s = ∏ |L_j|^{s_j}`. Each edge `{x, x^i}` is assigned to the row
`bsel i x` minimising `r_{ji}(x) = |L_j(x) L_j(x^i)| / a_{ji}²`. The quantity `U_i(s)` satisfies
`∑_i U_i(s) ≤ 6 |s| + 2 m`.
-/

@[expose] public section

namespace Cslib.EdgeSlicing

open Finset Cslib.BitString

variable {n m : ℕ} (b : Fin m → ℝ) (a : Fin m → Fin n → ℝ)

/-- The `j`-th affine form. -/
noncomputable def L (j : Fin m) (x : Fin n → Bool) : ℝ := aff (b j) (a j) x

/-- Every edge is strictly sliced. -/
def Slices : Prop := ∀ (x : Fin n → Bool) (i : Fin n), ∃ j, L b a j x * L b a j (flip i x) < 0

/-- No form vanishes on a vertex. -/
def NonVanishing : Prop := ∀ j x, L b a j x ≠ 0

theorem cut_facts {j : Fin m} {x : Fin n → Bool} {i : Fin n}
    (h : L b a j x * L b a j (flip i x) < 0) :
    a j i ≠ 0 ∧ |L b a j x * L b a j (flip i x)| ≤ a j i ^ 2 := by
  have hf : L b a j (flip i x) = L b a j x - 2 * a j i * signVal (x i) := aff_flip _ _ _ _
  have hs := signVal_mul_self (x i)
  set c := L b a j x - a j i * signVal (x i)
  have hprod : L b a j x * L b a j (flip i x) = c ^ 2 - a j i ^ 2 := by
    rw [hf]; simp only [c]; linear_combination (-(a j i) ^ 2) * hs
  rw [hprod] at h ⊢
  refine ⟨fun h0 => by rw [h0] at h; nlinarith [sq_nonneg c], ?_⟩
  rw [abs_of_neg h]; nlinarith [sq_nonneg c]

/-- Columns read by some row. -/
noncomputable def I (i : Fin n) : Finset (Fin m) := univ.filter fun j => a j i ≠ 0

/-- Normalised product `|L_j(x) L_j(x^i)| / a_{ji}²`. -/
noncomputable def r (j : Fin m) (i : Fin n) (x : Fin n → Bool) : ℝ :=
  |L b a j x * L b a j (flip i x)| / a j i ^ 2

variable {b a}

theorem I_nonempty (hS : Slices b a) (i : Fin n) : (I a i).Nonempty := by
  obtain ⟨j, hj⟩ := hS (fun _ => false) i
  exact ⟨j, by simp [I, (cut_facts b a hj).1]⟩

/-- The row an edge is assigned to. -/
noncomputable def bsel (hS : Slices b a) (i : Fin n) (x : Fin n → Bool) : Fin m :=
  Classical.choose (exists_min_image (I a i) (fun j => r b a j i x) (I_nonempty hS i))

theorem bsel_mem (hS : Slices b a) (i : Fin n) (x : Fin n → Bool) : bsel hS i x ∈ I a i :=
  (Classical.choose_spec (exists_min_image (I a i) (fun j => r b a j i x) (I_nonempty hS i))).1

theorem bsel_min (hS : Slices b a) (i : Fin n) (x : Fin n → Bool) {j : Fin m} (hj : j ∈ I a i) :
    r b a (bsel hS i x) i x ≤ r b a j i x :=
  (Classical.choose_spec (exists_min_image (I a i) (fun j => r b a j i x) (I_nonempty hS i))).2 j hj

theorem a_ne_of_mem {i : Fin n} {j : Fin m} (hj : j ∈ I a i) : a j i ≠ 0 := by
  simpa [I] using hj

theorem r_bsel_le_one (hS : Slices b a) (i : Fin n) (x : Fin n → Bool) :
    r b a (bsel hS i x) i x ≤ 1 := by
  obtain ⟨j, hj⟩ := hS x i
  obtain ⟨ha, hle⟩ := cut_facts b a hj
  have hjI : j ∈ I a i := by simp [I, ha]
  refine (bsel_min hS i x hjI).trans ?_
  unfold r
  rw [div_le_one (by positivity)]
  exact hle

theorem mul_eq_r {i : Fin n} {j : Fin m} (hj : j ∈ I a i) (x : Fin n → Bool) :
    |L b a j x * L b a j (flip i x)| = a j i ^ 2 * r b a j i x := by
  unfold r
  have : a j i ^ 2 ≠ 0 := pow_ne_zero 2 (a_ne_of_mem hj)
  rw [mul_div_cancel₀ _ this]

/-! ### States -/

variable (b a) in
/-- `F_s = ∏ |L_j|^{s_j}`. -/
noncomputable def Fs (s : Fin m → ℕ) (x : Fin n → Bool) : ℝ := ∏ j, |L b a j x| ^ s j

variable (b a) in
/-- `Z_s = ∑ F_s²`. -/
noncomputable def Z (s : Fin m → ℕ) : ℝ := mass (Fs b a s)

theorem Fs_nonneg (s : Fin m → ℕ) (x : Fin n → Bool) : 0 ≤ Fs b a s x :=
  prod_nonneg fun _ _ => by positivity

theorem Fs_pos (hN : NonVanishing b a) (s : Fin m → ℕ) (x : Fin n → Bool) : 0 < Fs b a s x :=
  prod_pos fun j _ => pow_pos (abs_pos.mpr (hN j x)) _

theorem Z_pos (hN : NonVanishing b a) (s : Fin m → ℕ) : 0 < Z b a s := by
  unfold Z mass
  exact sum_pos (fun x _ => pow_pos (Fs_pos hN s x) 2) univ_nonempty

theorem Fs_up (s : Fin m → ℕ) (j : Fin m) (x : Fin n → Bool) :
    Fs b a (up s j) x = Fs b a s x * |L b a j x| := by
  unfold Fs up
  rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j),
    Function.update_self, pow_succ]
  have : ∏ l ∈ univ.erase j, |L b a l x| ^ Function.update s j (s j + 1) l
      = ∏ l ∈ univ.erase j, |L b a l x| ^ s l :=
    prod_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]
  rw [this]; ring

theorem Z_up (s : Fin m → ℕ) (j : Fin m) :
    Z b a (up s j) = ∑ x, aff (b j) (a j) x ^ 2 * Fs b a s x ^ 2 := by
  unfold Z mass
  exact sum_congr rfl fun x _ => by rw [Fs_up]; unfold L; rw [mul_pow, sq_abs]; ring

theorem sum_energy_Fs_le (s : Fin m → ℕ) :
    ∑ i, energy i (Fs b a s) ≤ (∑ j, s j : ℕ) * Z b a s := by
  set P : (Fin n → Bool) → ℝ := ∏ j, (aff (b j) (a j)) ^ s j
  have hP : P ∈ lowDegree ℝ (Fin n) (∑ j, s j) :=
    prod_pow_mem_lowDegree univ _ s fun j _ => aff_mem_lowDegree (b j) (a j)
  have hF : Fs b a s = fun x => |P x| := by
    funext x
    simp only [Fs, P, Finset.prod_apply, Pi.pow_apply, abs_prod, abs_pow, L]
  have h := sum_energy_le_of_mem_lowDegree P hP
  rw [hF, Z, hF, mass_abs]
  exact (sum_le_sum fun i _ => energy_abs_le i P).trans h

/-! ### Assignment of edges and the quantity `U` -/

/-- `f_{ji}(s)`: normalised overlap carried by the edges in direction `i` assigned to row `j`. -/
noncomputable def fji (hS : Slices b a) (j : Fin m) (i : Fin n) (s : Fin m → ℕ) : ℝ :=
  (∑ x, if bsel hS i x = j then Fs b a s x * Fs b a s (flip i x) else 0) / Z b a s

/-- `U_i(s)`, written edge by edge. -/
noncomputable def U (hS : Slices b a) (i : Fin n) (s : Fin m → ℕ) : ℝ :=
  ∑ x, Fs b a s x * Fs b a s (flip i x) *
    |L b a (bsel hS i x) x * L b a (bsel hS i x) (flip i x)| / Z b a (up s (bsel hS i x))

theorem sum_fji (hS : Slices b a) (i : Fin n) (s : Fin m → ℕ) :
    ∑ j, fji hS j i s = overlap i (Fs b a s) / Z b a s := by
  unfold fji overlap
  rw [← Finset.sum_div, sum_comm]
  congr 1
  exact sum_congr rfl fun x _ => by rw [sum_ite_eq]; simp

theorem sum_fji_up (hS : Slices b a) (i : Fin n) (s : Fin m → ℕ) :
    ∑ j, fji hS j i (up s j) = U hS i s := by
  unfold fji U
  simp_rw [Finset.sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (bsel hS i x)]
  · simp only [ite_true, Fs_up, abs_mul]; ring
  · intro j _ hj; simp [Ne.symm hj]
  · simp

theorem overlap_nonneg (s : Fin m → ℕ) (i : Fin n) : 0 ≤ overlap i (Fs b a s) :=
  sum_nonneg fun x _ => mul_nonneg (Fs_nonneg s x) (Fs_nonneg s _)

theorem fji_nonneg (hS : Slices b a) (hN : NonVanishing b a) (j : Fin m) (i : Fin n)
    (s : Fin m → ℕ) : 0 ≤ fji hS j i s :=
  div_nonneg (sum_nonneg fun x _ => by
    split_ifs
    · exact mul_nonneg (Fs_nonneg s x) (Fs_nonneg s _)
    · exact le_rfl) (Z_pos hN s).le

theorem fji_le_one (hS : Slices b a) (hN : NonVanishing b a) (j : Fin m) (i : Fin n)
    (s : Fin m → ℕ) : fji hS j i s ≤ 1 := by
  unfold fji
  rw [div_le_one (Z_pos hN s)]
  refine le_trans ?_ (overlap_le_mass i (Fs b a s))
  unfold overlap
  exact sum_le_sum fun x _ => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Fs_nonneg s x) (Fs_nonneg s _)

/-! ### Lemma 2.2 -/

/-- The row `j₀` maximising `a_{ji}² / Z_{s+δ_j}` (minimising `μ_j`). -/
noncomputable def jstar (hS : Slices b a) (i : Fin n) (s : Fin m → ℕ) : Fin m :=
  Classical.choose (exists_max_image (I a i) (fun j => a j i ^ 2 / Z b a (up s j))
    (I_nonempty hS i))

theorem jstar_mem (hS : Slices b a) (i : Fin n) (s : Fin m → ℕ) : jstar hS i s ∈ I a i :=
  (Classical.choose_spec (exists_max_image (I a i) (fun j => a j i ^ 2 / Z b a (up s j))
    (I_nonempty hS i))).1

theorem jstar_max (hS : Slices b a) (i : Fin n) (s : Fin m → ℕ) {j : Fin m} (hj : j ∈ I a i) :
    a j i ^ 2 / Z b a (up s j) ≤ a (jstar hS i s) i ^ 2 / Z b a (up s (jstar hS i s)) :=
  (Classical.choose_spec (exists_max_image (I a i) (fun j => a j i ^ 2 / Z b a (up s j))
    (I_nonempty hS i))).2 j hj

theorem U_term_eq (hS : Slices b a) (i : Fin n) (s : Fin m → ℕ) (x : Fin n → Bool) :
    Fs b a s x * Fs b a s (flip i x) *
      |L b a (bsel hS i x) x * L b a (bsel hS i x) (flip i x)| / Z b a (up s (bsel hS i x))
    = Fs b a s x * Fs b a s (flip i x) * r b a (bsel hS i x) i x *
      (a (bsel hS i x) i ^ 2 / Z b a (up s (bsel hS i x))) := by
  rw [mul_eq_r (bsel_mem hS i x)]; ring

theorem U_le_one (hS : Slices b a) (hN : NonVanishing b a) (i : Fin n) (s : Fin m → ℕ) :
    U hS i s ≤ 1 := by
  set j0 := jstar hS i s
  have hj0 := jstar_mem hS i s
  have hZ0 := Z_pos hN (up s j0)
  calc U hS i s
      ≤ ∑ x, Fs b a s x * Fs b a s (flip i x) * r b a j0 i x *
          (a j0 i ^ 2 / Z b a (up s j0)) := by
        unfold U
        refine sum_le_sum fun x _ => ?_
        rw [U_term_eq]
        have hF := mul_nonneg (Fs_nonneg (b := b) (a := a) s x)
          (Fs_nonneg (b := b) (a := a) s (flip i x))
        have hr0 : 0 ≤ r b a (bsel hS i x) i x := by unfold r; positivity
        have hq0 : 0 ≤ a (bsel hS i x) i ^ 2 / Z b a (up s (bsel hS i x)) :=
          div_nonneg (sq_nonneg _) (Z_pos hN _).le
        have h1 := bsel_min hS i x hj0
        have h2 := jstar_max hS i s (bsel_mem hS i x)
        calc Fs b a s x * Fs b a s (flip i x) * r b a (bsel hS i x) i x *
              (a (bsel hS i x) i ^ 2 / Z b a (up s (bsel hS i x)))
            ≤ Fs b a s x * Fs b a s (flip i x) * r b a j0 i x *
              (a (bsel hS i x) i ^ 2 / Z b a (up s (bsel hS i x))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hF) hq0
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (mul_nonneg hF (hr0.trans h1))
    _ = overlap i (Fs b a (up s j0)) / Z b a (up s j0) := by
        unfold overlap
        rw [Finset.sum_div]
        refine sum_congr rfl fun x _ => ?_
        have hm := mul_eq_r (b := b) hj0 x
        rw [abs_mul] at hm
        rw [Fs_up, Fs_up, show Fs b a s x * |L b a j0 x| *
            (Fs b a s (flip i x) * |L b a j0 (flip i x)|) = Fs b a s x * Fs b a s (flip i x) *
            (|L b a j0 x| * |L b a j0 (flip i x)|) by ring, hm]
        ring
    _ ≤ 1 := by
        rw [div_le_one hZ0]; exact overlap_le_mass _ _

theorem U_le_overlap (hS : Slices b a) (hN : NonVanishing b a) (i : Fin n) (s : Fin m → ℕ) :
    U hS i s ≤ overlap i (Fs b a s) *
      (a (jstar hS i s) i ^ 2 / Z b a (up s (jstar hS i s))) := by
  unfold U overlap
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [U_term_eq]
  have hF := mul_nonneg (Fs_nonneg (b := b) (a := a) s x)
          (Fs_nonneg (b := b) (a := a) s (flip i x))
  have hr1 := r_bsel_le_one hS i x
  have hr0 : 0 ≤ r b a (bsel hS i x) i x := by unfold r; positivity
  have hq0 : 0 ≤ a (bsel hS i x) i ^ 2 / Z b a (up s (bsel hS i x)) :=
    div_nonneg (sq_nonneg _) (Z_pos hN _).le
  have h2 := jstar_max hS i s (bsel_mem hS i x)
  calc Fs b a s x * Fs b a s (flip i x) * r b a (bsel hS i x) i x *
        (a (bsel hS i x) i ^ 2 / Z b a (up s (bsel hS i x)))
      ≤ Fs b a s x * Fs b a s (flip i x) * 1 *
        (a (bsel hS i x) i ^ 2 / Z b a (up s (bsel hS i x))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr1 hF) hq0
    _ ≤ Fs b a s x * Fs b a s (flip i x) * 1 *
        (a (jstar hS i s) i ^ 2 / Z b a (up s (jstar hS i s))) :=
        mul_le_mul_of_nonneg_left h2 (by simpa using hF)
    _ = _ := by ring

/-- **Lemma 2.2 of Wang–Zhang**: `∑_i U_i(s) ≤ 6 |s| + 2 m`. -/
theorem sum_U_le (hS : Slices b a) (hN : NonVanishing b a) (s : Fin m → ℕ) :
    ∑ i, U hS i s ≤ 6 * ((∑ j, s j : ℕ) : ℝ) + 2 * m := by
  set Z0 := Z b a s
  have hZ0 : 0 < Z0 := Z_pos hN s
  set C : Fin n → ℝ := fun i => overlap i (Fs b a s)
  set E : Fin n → ℝ := fun i => energy i (Fs b a s)
  set J : Fin n → Fin m := fun i => jstar hS i s
  set q : Fin n → ℝ := fun i => a (J i) i ^ 2 / Z b a (up s (J i))
  -- step 1: pointwise
  have h1 : ∀ i, U hS i s ≤ (1 - C i / Z0) + (C i / Z0) * (C i * q i) := by
    intro i
    have hu1 := U_le_one hS hN i s
    have hu2 := U_le_overlap hS hN i s
    have hc0 : 0 ≤ C i / Z0 := div_nonneg (overlap_nonneg s i) hZ0.le
    have hc1 : C i / Z0 ≤ 1 := (div_le_one hZ0).mpr (overlap_le_mass i _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hu1),
      mul_nonneg hc0 (sub_nonneg.mpr hu2)]
  -- step 2
  have h2 : ∑ i, (1 - C i / Z0) = 2 * (∑ i, E i) / Z0 := by
    have : ∀ i, 1 - C i / Z0 = 2 * E i / Z0 := by
      intro i
      simp only [C, E]
      rw [overlap_eq]
      field_simp
      simp only [Z0, Z]
      ring
    simp_rw [this]
    rw [← Finset.sum_div, ← mul_sum]
  -- step 3: commutator inequality, row by row
  have hrow : ∀ j : Fin m, ∑ i ∈ univ.filter (fun i => J i = j), (C i / Z0) * (C i * q i)
      ≤ (4 * ∑ i ∈ univ.filter (fun i => J i = j), E i + 2 * Z0) / Z0 := by
    intro j
    set T := univ.filter (fun i => J i = j)
    have hZj : 0 < Z b a (up s j) := Z_pos hN _
    have hcomm := commutator_ineq (b j) (a j) (Fs b a s) T
    rw [← Z_up] at hcomm
    have : ∑ i ∈ T, (C i / Z0) * (C i * q i)
        = (∑ i ∈ T, a j i ^ 2 * overlap i (Fs b a s) ^ 2) / (Z0 * Z b a (up s j)) := by
      rw [Finset.sum_div]
      refine sum_congr rfl fun i hi => ?_
      have hJ : J i = j := (mem_filter.mp hi).2
      simp only [q, C, hJ]
      field_simp
    rw [this, div_le_div_iff₀ (mul_pos hZ0 hZj) hZ0]
    calc (∑ i ∈ T, a j i ^ 2 * overlap i (Fs b a s) ^ 2) * Z0
        ≤ (Z b a (up s j) * (4 * ∑ i ∈ T, energy i (Fs b a s) + 2 * mass (Fs b a s))) * Z0 :=
          mul_le_mul_of_nonneg_right hcomm hZ0.le
      _ = (4 * ∑ i ∈ T, E i + 2 * Z0) * (Z0 * Z b a (up s j)) := by
          simp only [E, Z0, Z]; ring
  have h3 : ∑ i, (C i / Z0) * (C i * q i) ≤ (4 * ∑ i, E i + 2 * m * Z0) / Z0 := by
    rw [← sum_fiberwise univ J (fun i => (C i / Z0) * (C i * q i))]
    refine (sum_le_sum fun j _ => hrow j).trans (le_of_eq ?_)
    rw [← Finset.sum_div, sum_add_distrib, ← mul_sum, sum_fiberwise univ J E]
    simp; ring
  -- step 4
  have h4 : ∑ i, E i ≤ ((∑ j, s j : ℕ) : ℝ) * Z0 := sum_energy_Fs_le s
  have hsum : ∑ i, U hS i s ≤ 2 * (∑ i, E i) / Z0 + (4 * ∑ i, E i + 2 * m * Z0) / Z0 := by
    calc ∑ i, U hS i s ≤ ∑ i, ((1 - C i / Z0) + (C i / Z0) * (C i * q i)) :=
          sum_le_sum fun i _ => h1 i
      _ = _ := by rw [sum_add_distrib, h2]
      _ ≤ _ := by linarith [h3]
  have : 2 * (∑ i, E i) / Z0 + (4 * ∑ i, E i + 2 * m * Z0) / Z0
      = 6 * ((∑ i, E i) / Z0) + 2 * m := by field_simp; ring
  rw [this] at hsum
  have h5 : (∑ i, E i) / Z0 ≤ ((∑ j, s j : ℕ) : ℝ) := by rw [div_le_iff₀ hZ0]; exact h4
  linarith

end Cslib.EdgeSlicing
