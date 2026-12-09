/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.NumberTheory.FareySequencesSternBrocotCalkinWilfAndLambekMoser

/-!
# Tests for Farey Sequences, Ford Circles, Stern–Brocot, Calkin–Wilf, and Lambek–Moser / Wythoff

Concrete binder-free, non-conjunct-discarding witnesses for Farey sequences, Cauchy unimodular
neighbors, the Farey mediant law, Ford circle disjointness and tangency, Dirichlet–Farey
approximation, the Stern–Brocot tree bijection and in-order isomorphism, Stern's diatomic `fusc`
and hyperbinary representations, the Calkin–Wilf–Newman bijection, Lambek–Moser bounded and
sublinear unbounded duality, non-square quadratic Beatty–Rayleigh partitions, and Wythoff's golden
pair, together with `assert_not_exists Real`, `assert_not_exists Complex`, zero `native_decide`,
and `#print axioms` guards on all 40 public declarations.
-/

set_option linter.privateModule false

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.NumberTheory.FareySternBrocotTests

open Cslib.NumberTheory.FareySternBrocotAndCalkinWilf

private theorem rat_num_den_of_div {a : ℤ} {b : ℕ} (hb : b ≠ 0) (hc : a.natAbs.Coprime b) :
    ((a : ℚ) / (b : ℚ)).num = a ∧ ((a : ℚ) / (b : ℚ)).den = b := by
  let r : ℚ := { num := a, den := b, den_nz := hb, reduced := hc }
  have hEq : (a : ℚ) / (b : ℚ) = r := Rat.num_div_den r
  rw [hEq]
  exact ⟨rfl, rfl⟩

private theorem nat_sqrt_eq_of_bounds {n s : ℕ} (h1 : s * s ≤ n) (h2 : n < (s + 1) * (s + 1)) :
    Nat.sqrt n = s := by
  have hge : s ≤ Nat.sqrt n := Nat.le_sqrt.mpr h1
  have hlt : Nat.sqrt n < s + 1 := Nat.sqrt_lt.mpr h2
  omega

/-! ### 1. Farey sequences, Cauchy neighbors, mediants, Ford circles, & Dirichlet–Farey -/

/-- Concrete Farey sequence evaluations `F_1 = [0, 1]` and `|F_5| = 11`, plus full
non-conjunct-discarding instantiation of `fareyList_sorted_mem_and_card` at `n = 5, q = 2 / 5`
and negative membership witness `1 / 6 ∉ F_5`. -/
private theorem fareyList_concrete_witness :
    fareyList 1 = [0, 1] ∧
      (fareyList 5).Pairwise (· < ·) ∧
      ((2 / 5 : ℚ) ∈ fareyList 5) ∧
      ((1 / 6 : ℚ) ∉ fareyList 5) ∧
      0 ∈ fareyList 5 ∧
      1 ∈ fareyList 5 ∧
      (fareyList 5).length = 11 := by
  rcases fareyList_sorted_mem_and_card (n := 1) (by decide) with
    ⟨hpw1, _, h0_1, h1_1, hlen1⟩
  have hlen1_eq : (fareyList 1).length = 2 := by rw [hlen1]; decide
  have hF1 : fareyList 1 = [0, 1] := by
    match h : fareyList 1 with
    | [a, b] =>
      rw [h] at hpw1 h0_1 h1_1
      have hab : a < b := List.pairwise_pair.mp hpw1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h0_1 h1_1
      rcases h0_1 with h0a | h0b <;> rcases h1_1 with h1a | h1b
      · rw [← h0a] at h1a; norm_num at h1a
      · rw [h0a, h1b]
      · rw [← h0b, ← h1a] at hab; norm_num at hab
      · rw [← h0b] at h1b; norm_num at h1b
    | [] => rw [h] at hlen1_eq; simp only [List.length_nil] at hlen1_eq; omega
    | [_] => rw [h] at hlen1_eq; simp only [List.length_cons, List.length_nil] at hlen1_eq; omega
    | _ :: _ :: _ :: _ =>
      rw [h] at hlen1_eq; simp only [List.length_cons] at hlen1_eq; omega
  rcases fareyList_sorted_mem_and_card (n := 5) (by decide) with
    ⟨hpw5, hmem5, h0_5, h1_5, hlen5⟩
  have h25_den : ((2 / 5 : ℚ)).den = 5 := by
    have h := (rat_num_den_of_div (a := 2) (b := 5) (by decide) (by decide)).right
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using h
  have h16_den : ((1 / 6 : ℚ)).den = 6 := by
    have h := (rat_num_den_of_div (a := 1) (b := 6) (by decide) (by decide)).right
    simpa only [Int.cast_one, Nat.cast_ofNat] using h
  have h25_mem : (2 / 5 : ℚ) ∈ fareyList 5 :=
    (hmem5 (2 / 5)).mpr ⟨by norm_num, by norm_num, by rw [h25_den]⟩
  have h16_not_mem : (1 / 6 : ℚ) ∉ fareyList 5 := fun hmem => by
    have hden := ((hmem5 (1 / 6)).mp hmem).right.right
    rw [h16_den] at hden
    omega
  refine ⟨hF1, hpw5, h25_mem, h16_not_mem, h0_5, h1_5, ?_⟩
  rw [hlen5]
  decide

/-- Positive Cauchy neighbor witness `(1/3, 2/5)` in `F_5` plus two boundary negative witnesses:
`¬ IsFareyAdjacent 2 0 1` (denominator-sum failure) and `¬ IsFareyAdjacent 5 (1/5) (2/5)`
(unimodularity failure). -/
private theorem cauchy_farey_neighbor_concrete_witness :
    IsFareyAdjacent 5 (1 / 3) (2 / 5) ∧
      ((2 / 5 : ℚ).num * ((1 / 3 : ℚ).den : ℤ) - (1 / 3 : ℚ).num * ((2 / 5 : ℚ).den : ℤ) = 1 ∧
        5 < (1 / 3 : ℚ).den + (2 / 5 : ℚ).den) ∧
      ¬ IsFareyAdjacent 2 0 1 ∧
      ¬ IsFareyAdjacent 5 (1 / 5) (2 / 5) := by
  have h13_nd : (1 / 3 : ℚ).num = 1 ∧ (1 / 3 : ℚ).den = 3 := by
    simpa only [Int.cast_one, Nat.cast_ofNat] using
      rat_num_den_of_div (a := 1) (b := 3) (by decide) (by decide)
  have h15_nd : (1 / 5 : ℚ).num = 1 ∧ (1 / 5 : ℚ).den = 5 := by
    simpa only [Int.cast_one, Nat.cast_ofNat] using
      rat_num_den_of_div (a := 1) (b := 5) (by decide) (by decide)
  have h25_nd : (2 / 5 : ℚ).num = 2 ∧ (2 / 5 : ℚ).den = 5 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      rat_num_den_of_div (a := 2) (b := 5) (by decide) (by decide)
  rcases fareyList_sorted_mem_and_card (n := 5) (by decide) with ⟨_, hmem5, _, _, _⟩
  have h13 : (1 / 3 : ℚ) ∈ fareyList 5 :=
    (hmem5 (1 / 3)).mpr ⟨by norm_num, by norm_num, by rw [h13_nd.right]; omega⟩
  have h15 : (1 / 5 : ℚ) ∈ fareyList 5 :=
    (hmem5 (1 / 5)).mpr ⟨by norm_num, by norm_num, by rw [h15_nd.right]⟩
  have h25 : (2 / 5 : ℚ) ∈ fareyList 5 :=
    (hmem5 (2 / 5)).mpr ⟨by norm_num, by norm_num, by rw [h25_nd.right]⟩
  have hiff5 := cauchy_farey_neighbor_iff (n := 5) (by decide) h13 h25 (by norm_num)
  have hiff5_neg := cauchy_farey_neighbor_iff (n := 5) (by decide) h15 h25 (by norm_num)
  have hcond5 :
      (2 / 5 : ℚ).num * ((1 / 3 : ℚ).den : ℤ) - (1 / 3 : ℚ).num * ((2 / 5 : ℚ).den : ℤ) = 1 ∧
        5 < (1 / 3 : ℚ).den + (2 / 5 : ℚ).den := by
    rw [h13_nd.left, h13_nd.right, h25_nd.left, h25_nd.right]
    decide
  rcases fareyList_sorted_mem_and_card (n := 2) (by decide) with ⟨_, _, h0, h1, _⟩
  have hiff2 := cauchy_farey_neighbor_iff (n := 2) (by decide) h0 h1 (by norm_num)
  refine ⟨hiff5.mpr hcond5, hcond5, fun hadj => ?_, fun hadj => ?_⟩
  · have hbad := (hiff2.mp hadj).right
    revert hbad
    decide
  · have hbad := (hiff5_neg.mp hadj).left
    rw [h15_nd.left, h15_nd.right, h25_nd.left, h25_nd.right] at hbad
    revert hbad
    decide

/-- Concrete Farey mediant triple at index `2` in `F_5` (retaining all three conjuncts of
`farey_mediant_law`) plus explicit evaluation `fareyList 2 = [0, 1/2, 1]` verifying the
mediant `1/2 = (0 + 1) / (1 + 1)`. -/
private theorem farey_mediant_concrete_witness :
    let hlen : 2 + 2 < (fareyList 5).length := by
      rcases fareyList_concrete_witness with ⟨_, _, _, _, _, _, hL⟩
      rw [hL]; decide
    (fareyList 5)[2] < (fareyList 5)[3] ∧
      (fareyList 5)[3] < (fareyList 5)[4] ∧
      (fareyList 5)[3] =
        ((((fareyList 5)[2]).num + ((fareyList 5)[4]).num : ℤ) : ℚ) /
          ((((fareyList 5)[2]).den + ((fareyList 5)[4]).den : ℕ) : ℚ) ∧
      fareyList 2 = [0, 1 / 2, 1] := by
  have hlen : 2 + 2 < (fareyList 5).length := by
    rcases fareyList_concrete_witness with ⟨_, _, _, _, _, _, hL⟩
    rw [hL]; decide
  rcases farey_mediant_law (n := 5) (i := 2) (by decide) hlen with ⟨h1, h2, h3⟩
  rcases fareyList_sorted_mem_and_card (n := 2) (by decide) with
    ⟨hpw2, hmem2, h0_2, h1_2, hlen2⟩
  have h12_den : ((1 / 2 : ℚ)).den = 2 := by
    have h := (rat_num_den_of_div (a := 1) (b := 2) (by decide) (by decide)).right
    simpa only [Int.cast_one, Nat.cast_ofNat] using h
  have h12_mem : (1 / 2 : ℚ) ∈ fareyList 2 :=
    (hmem2 (1 / 2)).mpr ⟨by norm_num, by norm_num, by rw [h12_den]⟩
  have hlen2_eq : (fareyList 2).length = 3 := by rw [hlen2]; decide
  have hF2 : fareyList 2 = [0, 1 / 2, 1] := by
    match h : fareyList 2 with
    | [a, b, c] =>
      rw [h] at hpw2 h0_2 h12_mem h1_2
      have hlt : a < b ∧ b < c := by
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.Pairwise.nil, and_true, forall_eq_or_imp, forall_eq] at hpw2
        exact ⟨hpw2.left.left, hpw2.right.left⟩
      have h0_mem : 0 = a ∨ 0 = b ∨ 0 = c := by simpa only [List.mem_cons, List.not_mem_nil,
        or_false] using h0_2
      have h12_m : (1 / 2 : ℚ) = a ∨ (1 / 2 : ℚ) = b ∨ (1 / 2 : ℚ) = c := by
        simpa only [List.mem_cons, List.not_mem_nil, or_false] using h12_mem
      have h1_m : (1 : ℚ) = a ∨ (1 : ℚ) = b ∨ (1 : ℚ) = c := by
        simpa only [List.mem_cons, List.not_mem_nil, or_false] using h1_2
      have ha0 : a = 0 := by
        rcases h0_mem with h0 | h0 | h0
        · exact h0.symm
        · rcases h12_m with hm | hm | hm <;> rcases h1_m with hk | hk | hk <;> linarith
        · rcases h12_m with hm | hm | hm <;> rcases h1_m with hk | hk | hk <;> linarith
      have hc1 : c = 1 := by
        rcases h1_m with hk | hk | hk
        · linarith
        · rcases h12_m with hm | hm | hm <;> linarith
        · exact hk.symm
      have hb12 : b = 1 / 2 := by
        rcases h12_m with hm | hm | hm
        · linarith
        · exact hm.symm
        · linarith
      rw [ha0, hb12, hc1]
    | [] => rw [h] at hlen2_eq; simp only [List.length_nil] at hlen2_eq; omega
    | [_] => rw [h] at hlen2_eq; simp only [List.length_cons, List.length_nil] at hlen2_eq; omega
    | [_, _] =>
      rw [h] at hlen2_eq; simp only [List.length_cons, List.length_nil] at hlen2_eq; omega
    | _ :: _ :: _ :: _ :: _ =>
      rw [h] at hlen2_eq; simp only [List.length_cons] at hlen2_eq; omega
  exact ⟨h1, h2, h3, hF2⟩

/-- Concrete Ford circle external tangency at `(1/3, 1/2)` and strict disjointness at
`(1/3, 2/3)`, exercising both conjuncts of `ford_circle_disjoint_and_tangent_iff`. -/
private theorem ford_circle_concrete_witness :
    (fordCircleRadius (1 / 3) + fordCircleRadius (1 / 2)) ^ 2 ≤
        ((1 / 3 : ℚ) - (1 / 2 : ℚ)) ^ 2 +
          (fordCircleRadius (1 / 3) - fordCircleRadius (1 / 2)) ^ 2 ∧
      ((1 / 3 : ℚ) - (1 / 2 : ℚ)) ^ 2 +
          (fordCircleRadius (1 / 3) - fordCircleRadius (1 / 2)) ^ 2 =
        (fordCircleRadius (1 / 3) + fordCircleRadius (1 / 2)) ^ 2 ∧
      (fordCircleRadius (1 / 3) + fordCircleRadius (2 / 3)) ^ 2 ≤
        ((1 / 3 : ℚ) - (2 / 3 : ℚ)) ^ 2 +
          (fordCircleRadius (1 / 3) - fordCircleRadius (2 / 3)) ^ 2 ∧
      ((1 / 3 : ℚ) - (2 / 3 : ℚ)) ^ 2 +
          (fordCircleRadius (1 / 3) - fordCircleRadius (2 / 3)) ^ 2 ≠
        (fordCircleRadius (1 / 3) + fordCircleRadius (2 / 3)) ^ 2 := by
  have h13 : (1 / 3 : ℚ).num = 1 ∧ (1 / 3 : ℚ).den = 3 := by
    simpa only [Int.cast_one, Nat.cast_ofNat] using
      rat_num_den_of_div (a := 1) (b := 3) (by decide) (by decide)
  have h12 : (1 / 2 : ℚ).num = 1 ∧ (1 / 2 : ℚ).den = 2 := by
    simpa only [Int.cast_one, Nat.cast_ofNat] using
      rat_num_den_of_div (a := 1) (b := 2) (by decide) (by decide)
  have h23 : (2 / 3 : ℚ).num = 2 ∧ (2 / 3 : ℚ).den = 3 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      rat_num_den_of_div (a := 2) (b := 3) (by decide) (by decide)
  rcases ford_circle_disjoint_and_tangent_iff (p := 1 / 3) (q := 1 / 2) (by norm_num) with
    ⟨hle1, hiff1⟩
  rcases ford_circle_disjoint_and_tangent_iff (p := 1 / 3) (q := 2 / 3) (by norm_num) with
    ⟨hle2, hiff2⟩
  refine ⟨hle1, hiff1.mpr (by rw [h13.left, h13.right, h12.left, h12.right]; decide), hle2, ?_⟩
  intro heq
  have hbad := hiff2.mp heq
  rw [h13.left, h13.right, h23.left, h23.right] at hbad
  revert hbad
  decide

/-- Concrete Dirichlet–Farey coprime approximation at positive `x = 7 / 11, N = 4`, negative
`x = -7 / 11, N = 4`, and tight boundary `x = 1 / 2, N = 1`. -/
private theorem dirichlet_farey_concrete_witness :
    (∃ (a : ℤ) (b : ℕ),
      1 ≤ b ∧ b ≤ 4 ∧ Nat.Coprime a.natAbs b ∧
        |(b : ℚ) * (7 / 11 : ℚ) - (a : ℚ)| * ((4 + 1 : ℕ) : ℚ) ≤ 1) ∧
      (∃ (a : ℤ) (b : ℕ),
        1 ≤ b ∧ b ≤ 4 ∧ Nat.Coprime a.natAbs b ∧
          |(b : ℚ) * (-7 / 11 : ℚ) - (a : ℚ)| * ((4 + 1 : ℕ) : ℚ) ≤ 1) ∧
      (∃ (a : ℤ) (b : ℕ),
        1 ≤ b ∧ b ≤ 1 ∧ Nat.Coprime a.natAbs b ∧
          |(b : ℚ) * (1 / 2 : ℚ) - (a : ℚ)| * ((1 + 1 : ℕ) : ℚ) ≤ 1) :=
  ⟨dirichlet_farey_rational_approx (7 / 11) (by decide),
    dirichlet_farey_rational_approx (-7 / 11) (by decide),
    dirichlet_farey_rational_approx (1 / 2) (by decide)⟩

/-! ### 2. Stern–Brocot tree, Stern `fusc`, hyperbinary reps, & Calkin–Wilf–Newman -/

/-- Full non-conjunct-discarding instantiation of `sternBrocotMat_unimodular_and_coprime` on
`u = [false, true]` and `v = [true, false]`, plus concrete path values, inverse round-trip, and
both directions of `sternBrocotInOrderLt`. -/
private theorem sternBrocot_concrete_witness :
    let u : List Bool := [false, true]
    let v : List Bool := [true, false]
    let M := sternBrocotMat u
    sternBrocotMat [] = 1 ∧
      sternBrocotMat (u ++ v) = sternBrocotMat u * sternBrocotMat v ∧
      (M.map (Nat.cast : ℕ → ℤ)).det = 1 ∧
      1 ≤ M 0 0 + M 0 1 ∧
      1 ≤ M 1 0 + M 1 1 ∧
      Nat.Coprime (M 1 0 + M 1 1) (M 0 0 + M 0 1) ∧
      (sternBrocotEquiv u).val = 2 / 3 ∧
      (sternBrocotEquiv v).val = 3 / 2 ∧
      (sternBrocotEquiv []).val = 1 ∧
      sternBrocotEquiv.symm ⟨2 / 3, by norm_num⟩ = u ∧
      sternBrocotInOrderLt u v = true ∧
      sternBrocotInOrderLt v u = false ∧
      sternBrocotInOrderLt [false] [] = true ∧
      (sternBrocotEquiv u).val < (sternBrocotEquiv v).val ∧
      ¬ (sternBrocotEquiv v).val < (sternBrocotEquiv u).val := by
  let u : List Bool := [false, true]
  let v : List Bool := [true, false]
  rcases sternBrocotMat_unimodular_and_coprime u v with ⟨h1, h2, h3, h4, h5, h6⟩
  rcases sternBrocotEquiv_reduced_and_inorder_iff u with ⟨hu_num, hu_den, hnil, hord_all⟩
  rcases sternBrocotEquiv_reduced_and_inorder_iff v with ⟨hv_num, hv_den, _, hord_rev_all⟩
  have hord := hord_all v
  have hord_rev := hord_rev_all u
  have hu_val : (sternBrocotEquiv u).val = 2 / 3 := by
    rw [← Rat.num_div_den (sternBrocotEquiv u).val, hu_num, hu_den]
    have hm1 : sternBrocotMat u 1 0 + sternBrocotMat u 1 1 = 2 := by
      simp only [u, sternBrocotMat, sternBrocotStepMat, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, Matrix.mul_apply, Fin.sum_univ_two,
        Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rfl
    have hm0 : sternBrocotMat u 0 0 + sternBrocotMat u 0 1 = 3 := by
      simp only [u, sternBrocotMat, sternBrocotStepMat, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, Matrix.mul_apply, Fin.sum_univ_two,
        Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rfl
    rw [hm1, hm0]
    norm_num
  have hv_val : (sternBrocotEquiv v).val = 3 / 2 := by
    rw [← Rat.num_div_den (sternBrocotEquiv v).val, hv_num, hv_den]
    have hm1 : sternBrocotMat v 1 0 + sternBrocotMat v 1 1 = 3 := by
      simp only [v, sternBrocotMat, sternBrocotStepMat, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, Matrix.mul_apply, Fin.sum_univ_two,
        Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rfl
    have hm0 : sternBrocotMat v 0 0 + sternBrocotMat v 0 1 = 2 := by
      simp only [v, sternBrocotMat, sternBrocotStepMat, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, Matrix.mul_apply, Fin.sum_univ_two,
        Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rfl
    rw [hm1, hm0]
    norm_num
  have hsymm_u : sternBrocotEquiv.symm ⟨2 / 3, by norm_num⟩ = u := by
    have heq : (⟨2 / 3, by norm_num⟩ : PosRat) = sternBrocotEquiv u := Subtype.ext hu_val.symm
    rw [heq, sternBrocotEquiv.symm_apply_apply]
  have hlt_bool : sternBrocotInOrderLt u v = true := rfl
  have hrev_false : sternBrocotInOrderLt v u = false := rfl
  have hleaf_lt : sternBrocotInOrderLt [false] [] = true := rfl
  have hnot_rev : ¬ (sternBrocotEquiv v).val < (sternBrocotEquiv u).val := fun hlt => by
    have htrue := hord_rev.mpr hlt
    rw [hrev_false] at htrue
    exact Bool.false_ne_true htrue
  exact ⟨h1, h2, h3, h4, h5, h6, hu_val, hv_val, hnil, hsymm_u, hlt_bool, hrev_false, hleaf_lt,
    hord.mp hlt_bool, hnot_rev⟩

/-- Concrete values of Stern's diatomic sequence, full instantiation of
`sternFusc_recurrence_and_coprime` at `n = 6`, direct `hyperbinaryEval` checks, and
`sternFusc_eq_card_hyperbinaryRep` showing `Fintype.card (HyperbinaryRep 6) = 3`. -/
private theorem sternFusc_and_hyperbinary_concrete_witness :
    sternFusc 0 = 0 ∧
      sternFusc 1 = 1 ∧
      sternFusc 12 = sternFusc 6 ∧
      sternFusc 13 = sternFusc 6 + sternFusc 7 ∧
      1 ≤ sternFusc 7 ∧
      Nat.Coprime (sternFusc 6) (sternFusc 7) ∧
      sternFusc 7 = 3 ∧
      hyperbinaryEval [] = 0 ∧
      hyperbinaryEval [2, 2] = 6 ∧
      Fintype.card (HyperbinaryRep 6) = 3 := by
  rcases sternFusc_recurrence_and_coprime 6 with ⟨h0, h1, h2, h3, h4, h5⟩
  have hcard : Fintype.card (HyperbinaryRep 6) = sternFusc 7 :=
    sternFusc_eq_card_hyperbinaryRep 6
  rcases sternFusc_recurrence_and_coprime 1 with ⟨_, _, hf2', hf3', _, _⟩
  rcases sternFusc_recurrence_and_coprime 2 with ⟨_, _, hf4', _, _, _⟩
  rcases sternFusc_recurrence_and_coprime 3 with ⟨_, _, _, hf7', _, _⟩
  have hf2 : sternFusc 2 = 1 := by rw [h1] at hf2'; exact hf2'
  have hf3 : sternFusc 3 = 2 := by rw [h1, hf2] at hf3'; exact hf3'
  have hf4 : sternFusc 4 = 1 := by rw [hf2] at hf4'; exact hf4'
  have hf7 : sternFusc 7 = 3 := by rw [hf3, hf4] at hf7'; exact hf7'
  rw [hf7] at hcard
  exact ⟨h0, h1, h2, h3, h4, h5, hf7, rfl, rfl, hcard⟩

/-- Full non-conjunct-discarding instantiation of `calkinWilf_and_newman_next_spec` at
`n = 5` and `q = 2 / 3`, confirming `calkinWilfStep^[5] 1 = 2 / 3 = sternFusc 6 / sternFusc 7`
and direct definitional equality `(calkinWilfNext q).val = calkinWilfStep q.val`. -/
private theorem calkinWilf_newman_concrete_witness :
    let q : PosRat := ⟨2 / 3, by norm_num⟩
    (calkinWilfEquiv 5).val = (sternFusc 6 : ℚ) / (sternFusc 7 : ℚ) ∧
      (calkinWilfEquiv 5).val = 2 / 3 ∧
      (calkinWilfEquiv 5).val.num = (sternFusc 6 : ℤ) ∧
      (calkinWilfEquiv 5).val.den = sternFusc 7 ∧
      (calkinWilfNext q).val = calkinWilfStep q.val ∧
      calkinWilfEquiv 6 = calkinWilfNext (calkinWilfEquiv 5) ∧
      calkinWilfEquiv 5 = calkinWilfNext^[5] ⟨1, zero_lt_one⟩ ∧
      calkinWilfStep^[5] 1 = 2 / 3 ∧
      Function.Bijective (fun k : ℕ => calkinWilfNext^[k] ⟨1, zero_lt_one⟩) ∧
      ∃! k : ℕ, calkinWilfStep^[k] 1 = q.val := by
  let q : PosRat := ⟨2 / 3, by norm_num⟩
  rcases calkinWilf_and_newman_next_spec with ⟨hn_all, hbij, huniq_all⟩
  rcases hn_all 5 with ⟨hdiv, hnum, hden, hstep, hiter, hiter_val⟩
  have huniq := huniq_all q
  have hstep5 : calkinWilfStep^[5] 1 = 2 / 3 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, calkinWilfStep]
    norm_num
  have hcw5 : (calkinWilfEquiv 5).val = 2 / 3 := by rw [hiter_val, hstep5]
  exact ⟨hdiv, hcw5, hnum, hden, rfl, hstep, hiter, hstep5, hbij, huniq⟩

/-! ### 3. Lambek–Moser, Beatty–Rayleigh, & Wythoff golden pair -/

/-- Full non-conjunct-discarding instantiation of `lambek_moser_partition` on `f k = k ^ 2`,
all 7 conjuncts of `lambek_moser_unbounded_involution_and_partition` on both `f k = k ^ 2`
and sublinear `f k = Nat.sqrt k` (`fStar 3 = 8`), zero-argument boundary `fStar 0 = 0` on
`f k = k / 2` (where `f 1 = 0`), and negative partition counterexample `(2 * n - 2, 2 * m - 1)`
showing `IsComplementaryPosNatPartition` excludes `0`. -/
private theorem lambek_moser_concrete_witness :
    (∀ n m : ℕ, 1 ≤ n → (n ^ 2 < m ↔ n ≤ lambekDual (fun k => k ^ 2) m)) ∧
      IsComplementaryPosNatPartition
        (fun n => n ^ 2 + n) (fun m => lambekDual (fun k => k ^ 2) m + m) ∧
      (∃ (hunbSq : ∀ m : ℕ, ∃ B : ℕ, m ≤ (B + 1) ^ 2),
        ∀ m : ℕ, lambekUnboundedDual (fun k => k ^ 2) hunbSq m =
          lambekDual (fun k => k ^ 2) m) ∧
      (∃ (hunb : ∀ m : ℕ, ∃ B : ℕ, m ≤ Nat.sqrt (B + 1)),
        let fStar := lambekUnboundedDual Nat.sqrt hunb
        Monotone fStar ∧
          (∀ n : ℕ, ∃ B : ℕ, n ≤ fStar (B + 1)) ∧
          (∀ n m : ℕ, 1 ≤ n → (Nat.sqrt n < m ↔ n ≤ fStar m)) ∧
          (∀ (hunb' : ∀ n : ℕ, ∃ B : ℕ, n ≤ fStar (B + 1)) (n : ℕ),
            1 ≤ n → lambekUnboundedDual fStar hunb' n = Nat.sqrt n) ∧
          ((∀ k : ℕ, k ≤ Nat.sqrt (k + 1)) → ∀ m : ℕ, fStar m = lambekDual Nat.sqrt m) ∧
          (∀ N : ℕ,
            ((Finset.Icc 1 N).filter fun n => Nat.sqrt n + n ≤ N).card +
              ((Finset.Icc 1 N).filter fun m => fStar m + m ≤ N).card = N) ∧
          IsComplementaryPosNatPartition (fun n => Nat.sqrt n + n) (fun m => fStar m + m) ∧
          fStar 3 = 8) ∧
      (∃ (hunbHalf : ∀ m : ℕ, ∃ B : ℕ, m ≤ (B + 1) / 2),
        lambekUnboundedDual (fun k => k / 2) hunbHalf 0 = 0) ∧
      ¬ IsComplementaryPosNatPartition (fun n => 2 * n - 2) (fun m => 2 * m - 1) := by
  have hsq_mono : Monotone (fun k : ℕ => k ^ 2) := fun _ _ hab => Nat.pow_le_pow_left hab 2
  have hsq_grow : ∀ k : ℕ, k ≤ (k + 1) ^ 2 := fun k => by nlinarith
  have hsq_unb : ∀ m : ℕ, ∃ B : ℕ, m ≤ (B + 1) ^ 2 := fun m => ⟨m, hsq_grow m⟩
  rcases lambek_moser_partition hsq_mono hsq_grow with ⟨hgal_sq, hpart_sq⟩
  rcases lambek_moser_unbounded_involution_and_partition hsq_mono hsq_unb with
    ⟨_, _, _, _, hagree_sq, _, _⟩
  have hrt_mono : Monotone Nat.sqrt := fun _ _ hab => Nat.sqrt_le_sqrt hab
  have hrt_unb : ∀ m : ℕ, ∃ B : ℕ, m ≤ Nat.sqrt (B + 1) := fun m =>
    ⟨m ^ 2, Nat.le_sqrt.mpr (by nlinarith)⟩
  rcases lambek_moser_unbounded_involution_and_partition hrt_mono hrt_unb with
    ⟨hmono', hunb', hgal', hinv', hagree', hcount', hpart'⟩
  have hsq8 : Nat.sqrt 8 = 2 := nat_sqrt_eq_of_bounds (by decide) (by decide)
  have hsq9 : Nat.sqrt 9 = 3 := nat_sqrt_eq_of_bounds (by decide) (by decide)
  have hf3 : lambekUnboundedDual Nat.sqrt hrt_unb 3 = 8 := by
    have hle : 8 ≤ lambekUnboundedDual Nat.sqrt hrt_unb 3 :=
      (hgal' 8 3 (by decide)).mp (by rw [hsq8]; decide)
    have hlt : ¬ 9 ≤ lambekUnboundedDual Nat.sqrt hrt_unb 3 := fun h => by
      have hbad := (hgal' 9 3 (by decide)).mpr h
      rw [hsq9] at hbad
      omega
    omega
  have hhalf_mono : Monotone (fun k : ℕ => k / 2) := fun _ _ hab => Nat.div_le_div_right hab
  have hhalf_unb : ∀ m : ℕ, ∃ B : ℕ, m ≤ (B + 1) / 2 := fun m => ⟨2 * m, by omega⟩
  rcases lambek_moser_unbounded_involution_and_partition hhalf_mono hhalf_unb with
    ⟨_, _, hgal_half, _, _, _, _⟩
  have hhalf0 : lambekUnboundedDual (fun k => k / 2) hhalf_unb 0 = 0 := by
    have h0 := hgal_half 1 0 le_rfl
    omega
  have hneg_zero : ¬ IsComplementaryPosNatPartition (fun n => 2 * n - 2) (fun m => 2 * m - 1) :=
    fun h => by
      have h1 := h.left 1 le_rfl
      dsimp only at h1
      omega
  exact ⟨hgal_sq, hpart_sq, ⟨hsq_unb, hagree_sq hsq_grow⟩,
    ⟨hrt_unb, hmono', hunb', hgal', hinv', hagree', hcount', hpart', hf3⟩,
    ⟨hhalf_unb, hhalf0⟩, hneg_zero⟩

/-- Concrete non-square Beatty–Rayleigh partition at `D = 5` plus full 4-conjunct instantiation of
`beatty_rayleigh_sqrt2_and_sqrt3` at `n = 4`. -/
private theorem beatty_rayleigh_concrete_witness :
    IsComplementaryPosNatPartition (beattySqrtA 5) (beattySqrtB 5) ∧
      lambekDual (fun m => m + Nat.sqrt (2 * m ^ 2)) 4 + 4 = Nat.sqrt (2 * 4 ^ 2) ∧
      lambekDual (fun m => (m + Nat.sqrt (3 * m ^ 2)) / 2) 4 + 4 = Nat.sqrt (3 * 4 ^ 2) ∧
      IsComplementaryPosNatPartition
        (fun k => Nat.sqrt (2 * k ^ 2)) (fun m => 2 * m + Nat.sqrt (2 * m ^ 2)) ∧
      IsComplementaryPosNatPartition
        (fun k => Nat.sqrt (3 * k ^ 2)) (fun m => (3 * m + Nat.sqrt (3 * m ^ 2)) / 2) := by
  have hnsq5 : ¬ IsSquare (5 : ℕ) := by
    rintro ⟨k, hk⟩
    have : k ≤ 2 ∨ 3 ≤ k := by omega
    rcases this with h | h <;> nlinarith
  rcases beatty_rayleigh_sqrt2_and_sqrt3 4 (by decide) with ⟨h2, h3, hp2, hp3⟩
  exact ⟨beatty_rayleigh_nonsquare_partition (by decide) hnsq5, h2, h3, hp2, hp3⟩

/-- Concrete Wythoff golden-pair values `(1, 2), (3, 5), (4, 7), (6, 10)` and full 8-conjunct
instantiation of `wythoff_golden_pair_partition_and_mex` at `n = 4`. -/
private theorem wythoff_concrete_witness :
    [wythoffGoldA 1, wythoffGoldA 2, wythoffGoldA 3, wythoffGoldA 4] = [1, 3, 4, 6] ∧
      [wythoffGoldB 1, wythoffGoldB 2, wythoffGoldB 3, wythoffGoldB 4] = [2, 5, 7, 10] ∧
      4 ≤ 2 * wythoffGoldA 4 ∧
      (2 * wythoffGoldA 4 - 4) ^ 2 < 5 * 4 ^ 2 ∧
      5 * 4 ^ 2 < (2 * wythoffGoldA 4 + 2 - 4) ^ 2 ∧
      wythoffGoldB 4 = (3 * 4 + Nat.sqrt (5 * 4 ^ 2)) / 2 ∧
      lambekDual wythoffGoldA 4 + 4 = wythoffGoldA 4 ∧
      IsComplementaryPosNatPartition wythoffGoldA wythoffGoldB ∧
      (∀ i : ℕ, 1 ≤ i → i < 4 →
        wythoffGoldA i ≠ wythoffGoldA 4 ∧ wythoffGoldB i ≠ wythoffGoldA 4) ∧
      ∀ k : ℕ, 1 ≤ k → k < wythoffGoldA 4 →
        ∃ i : ℕ, 1 ≤ i ∧ i < 4 ∧ (wythoffGoldA i = k ∨ wythoffGoldB i = k) := by
  rcases wythoff_golden_pair_partition_and_mex (n := 4) (by decide) with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have ha1 : wythoffGoldA 1 = 1 := by
    have hs : Nat.sqrt (5 * 1 ^ 2) = 2 := nat_sqrt_eq_of_bounds (by decide) (by decide)
    rw [wythoffGoldA, hs]
  have ha2 : wythoffGoldA 2 = 3 := by
    have hs : Nat.sqrt (5 * 2 ^ 2) = 4 := nat_sqrt_eq_of_bounds (by decide) (by decide)
    rw [wythoffGoldA, hs]
  have ha3 : wythoffGoldA 3 = 4 := by
    have hs : Nat.sqrt (5 * 3 ^ 2) = 6 := nat_sqrt_eq_of_bounds (by decide) (by decide)
    rw [wythoffGoldA, hs]
  have ha4 : wythoffGoldA 4 = 6 := by
    have hs : Nat.sqrt (5 * 4 ^ 2) = 8 := nat_sqrt_eq_of_bounds (by decide) (by decide)
    rw [wythoffGoldA, hs]
  have hA_list :
      [wythoffGoldA 1, wythoffGoldA 2, wythoffGoldA 3, wythoffGoldA 4] = [1, 3, 4, 6] := by
    rw [ha1, ha2, ha3, ha4]
  have hB_list :
      [wythoffGoldB 1, wythoffGoldB 2, wythoffGoldB 3, wythoffGoldB 4] = [2, 5, 7, 10] := by
    simp only [wythoffGoldB, ha1, ha2, ha3, ha4]
  exact ⟨hA_list, hB_list, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ### 4. Exhaustive `#print axioms` guards on all 40 public declarations -/

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.fareyFinset'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fareyFinset

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.fareyList'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fareyList

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.fareyList_sorted_mem_and_card'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fareyList_sorted_mem_and_card

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.IsFareyAdjacent'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsFareyAdjacent

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.cauchy_farey_neighbor_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_farey_neighbor_iff

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.farey_mediant_law'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farey_mediant_law

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.fordCircleRadius'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fordCircleRadius

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.ford_circle_disjoint_and_tangent_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ford_circle_disjoint_and_tangent_iff

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.dirichlet_farey_rational_approx'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dirichlet_farey_rational_approx

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.PosRat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PosRat

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.instDecidableEqPosRat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms instDecidableEqPosRat

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternBrocotStepMat'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sternBrocotStepMat

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternBrocotMat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sternBrocotMat

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternBrocotMat_unimodular_and_coprime'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sternBrocotMat_unimodular_and_coprime

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternBrocotEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sternBrocotEquiv

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternBrocotInOrderLt'
does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms sternBrocotInOrderLt

/--
info:
'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternBrocotEquiv_reduced_and_inorder_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sternBrocotEquiv_reduced_and_inorder_iff

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternFusc'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sternFusc

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternFusc_recurrence_and_coprime'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sternFusc_recurrence_and_coprime

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.hyperbinaryEval'
does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms hyperbinaryEval

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.HyperbinaryRep'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HyperbinaryRep

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.instDecidableEqHyperbinaryRep'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms instDecidableEqHyperbinaryRep

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.instFintypeHyperbinaryRep'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms instFintypeHyperbinaryRep

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternFusc_eq_card_hyperbinaryRep'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sternFusc_eq_card_hyperbinaryRep

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.calkinWilfEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms calkinWilfEquiv

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.calkinWilfStep'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms calkinWilfStep

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.calkinWilfNext'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms calkinWilfNext

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.calkinWilf_and_newman_next_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms calkinWilf_and_newman_next_spec

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.IsComplementaryPosNatPartition'
does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms IsComplementaryPosNatPartition

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.lambekDual'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lambekDual

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.lambekUnboundedDual'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lambekUnboundedDual

/--
info:
'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.lambek_moser_unbounded_involution_and_partition'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lambek_moser_unbounded_involution_and_partition

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.lambek_moser_partition'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lambek_moser_partition

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.beattySqrtA'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms beattySqrtA

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.beattySqrtB'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms beattySqrtB

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.beatty_rayleigh_nonsquare_partition'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms beatty_rayleigh_nonsquare_partition

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.beatty_rayleigh_sqrt2_and_sqrt3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms beatty_rayleigh_sqrt2_and_sqrt3

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.wythoffGoldA'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms wythoffGoldA

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.wythoffGoldB'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms wythoffGoldB

/-- info: 'Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.wythoff_golden_pair_partition_and_mex'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wythoff_golden_pair_partition_and_mex

end CslibFrontierTests.Foundations.NumberTheory.FareySternBrocotTests
