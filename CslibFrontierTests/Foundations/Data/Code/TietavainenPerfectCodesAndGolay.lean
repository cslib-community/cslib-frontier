/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `TietavainenPerfectCodesAndGolay`

Strict `module` client checks (AI-agent assisted formalization; NOT human peer review) verifying:
* zero `Real` dependency (`assert_not_exists Real`);
* concrete non-vacuous finite witnesses for `codeWordWeight`, `codeWordDist`, `IsPerfectCode`,
  `card_mul_sphereVol_eq_of_isPerfectCode`, `IsSteinerSystem`, `lloydPoly` (together with the
  shared `Polynomial.binomPoly` and `Polynomial.krawtchoukPoly`), `extCyclicHamming8`,
  `extBinaryGolay24`, `extBinaryGolay24_properties`,
  `exists_binaryGolay23_perfect`, `exists_steinerSystem_5_8_24`, `paley5Entry`,
  `extTernaryGolay12`, `extTernaryGolay12_properties`, `exists_ternaryGolay11_perfect`,
  `exists_steinerSystem_5_6_12`, `lloyd_theorem` (over both prime-power `ZMod 2` and composite
  `Fin 6`), `exists_nontrivial_perfectCode_primePow_iff` (both positive families and classic
  negative refutations such as the Ramanujan–Nagell `(90, 2, 2)` sphere-packing parameter set),
  and `isPerfectCode_primePow_classification`;
* `#guard_msgs` standard-axiom checks on all 10 public theorems.
-/

assert_not_exists Real

namespace CslibFrontierTests.Foundations.Data.Code.TietavainenPerfectCodesAndGolay

/-- Test module loaded check. -/
public def testLoaded : Unit := ()

open Finset Cslib.Code.TietavainenGolay

/-! ### 1. Sphere-packing equality and concrete perfect codes (prime-power & composite) -/

private def repCode3 : Finset (Fin 3 → ZMod 2) :=
  {0, fun _ => 1}

private theorem repCode3_perfect : IsPerfectCode 1 repCode3 := by
  intro z
  have hz : ∀ i : Fin 3, z i = 0 ∨ z i = 1 := fun i => by
    have hlt := (z i).val_lt
    by_cases h0 : (z i).val = 0
    · left; exact Fin.ext h0
    · right; exact Fin.ext (show (z i).val = 1 by omega)
  have hwt : codeWordDist z 0 + codeWordDist z (fun _ => 1) = 3 := by
    have hdisj : Disjoint (univ.filter fun i : Fin 3 => z i ≠ 0)
        (univ.filter fun i : Fin 3 => z i ≠ 1) := by
      rw [Finset.disjoint_left]
      intro i hi0 hi1
      have h0 := (Finset.mem_filter.mp hi0).right
      have h1 := (Finset.mem_filter.mp hi1).right
      rcases hz i with h | h <;> exact absurd h (by assumption)
    have hunion : (univ.filter fun i : Fin 3 => z i ≠ 0) ∪
        (univ.filter fun i : Fin 3 => z i ≠ 1) = univ := by
      ext i
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      rcases hz i with h | h
      · exact Or.inr (by rw [h]; decide)
      · exact Or.inl (by rw [h]; decide)
    unfold codeWordDist
    change (univ.filter fun i : Fin 3 => z i ≠ 0).card +
      (univ.filter fun i : Fin 3 => z i ≠ 1).card = 3
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have h01 : (0 : Fin 3 → ZMod 2) ≠ (fun _ => 1) := fun h => by
    have h0 := congr_fun h 0
    exact absurd h0 (by decide)
  by_cases hle : codeWordDist z 0 ≤ 1
  · refine ⟨0, ⟨by simp [repCode3], hle⟩, ?_⟩
    rintro c ⟨hc, hdc⟩
    simp only [repCode3, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl
    · rfl
    · omega
  · refine ⟨fun _ => 1, ⟨by simp [repCode3], by omega⟩, ?_⟩
    rintro c ⟨hc, hdc⟩
    simp only [repCode3, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl
    · omega
    · rfl

private theorem repCode3_sphere_packing_check :
    repCode3.card * (∑ j ∈ range 2, (3 : ℕ).choose j * (Fintype.card (ZMod 2) - 1) ^ j) =
      Fintype.card (ZMod 2) ^ 3 ∧
    codeWordWeight (fun _ : Fin 3 => (1 : ZMod 2)) = 3 ∧
    codeWordDist (0 : Fin 3 → ZMod 2) (fun _ => 1) = 3 := by
  refine ⟨card_mul_sphereVol_eq_of_isPerfectCode repCode3_perfect, ?_, ?_⟩
  · unfold codeWordWeight
    have h : (univ.filter fun _ : Fin 3 => (1 : ZMod 2) ≠ 0) = univ := by
      ext i; simp only [mem_filter, mem_univ, true_and, iff_true]; decide
    rw [h, Finset.card_univ, Fintype.card_fin]
  · unfold codeWordDist
    change (univ.filter fun _ : Fin 3 => (0 : ZMod 2) ≠ 1).card = 3
    have h : (univ.filter fun _ : Fin 3 => (0 : ZMod 2) ≠ 1) = univ := by
      ext i; simp only [mem_filter, mem_univ, true_and, iff_true]; decide
    rw [h, Finset.card_univ, Fintype.card_fin]

private def trivCode6 : Finset (Fin 2 → Fin 6) :=
  {fun _ => 0}

private theorem trivCode6_perfect : IsPerfectCode 2 trivCode6 := by
  intro z
  refine ⟨fun _ => 0, ⟨Finset.mem_singleton_self _, ?_⟩, ?_⟩
  · unfold codeWordDist
    calc (univ.filter fun i : Fin 2 => z i ≠ 0).card ≤ (univ : Finset (Fin 2)).card :=
          Finset.card_filter_le _ _
      _ = 2 := by simp
  · rintro c ⟨hc, _⟩
    exact Finset.mem_singleton.mp hc

private theorem trivCode6_sphere_packing_check :
    trivCode6.card * (∑ j ∈ range 3, (2 : ℕ).choose j * (Fintype.card (Fin 6) - 1) ^ j) =
      Fintype.card (Fin 6) ^ 2 :=
  card_mul_sphereVol_eq_of_isPerfectCode trivCode6_perfect

/-! ### 2. Binary Golay `[24, 12, 8]_2`, `[23, 12, 7]_2`, & Witt `S(5, 8, 24)` witnesses -/

private theorem binary_golay_and_steiner_witnesses :
    Module.finrank (ZMod 2) extBinaryGolay24 = 12 ∧
    (∀ c ∈ extBinaryGolay24, 4 ∣ codeWordWeight c) ∧
    (∀ c ∈ extBinaryGolay24, c ≠ 0 → 8 ≤ codeWordWeight c) ∧
    (∃ (C : Submodule (ZMod 2) (Fin 23 → ZMod 2)) (Cfin : Finset (Fin 23 → ZMod 2)),
      Cfin.card = 2 ^ 12 ∧ IsPerfectCode 3 Cfin ∧
      Module.finrank (ZMod 2) C = 12 ∧
      (∀ c ∈ C, c ≠ 0 → 7 ≤ codeWordWeight c)) ∧
    (∃ ℬ : Finset (Finset (Fin 24)), ℬ.card = 759 ∧
      ∃! B : Finset (Fin 24), B ∈ ℬ ∧ ({0, 1, 2, 3, 4} : Finset (Fin 24)) ⊆ B ∧ B.card = 8) := by
  classical
  obtain ⟨hdim, _, hdiv4, hmin8, _, _, _, _⟩ := extBinaryGolay24_properties
  obtain ⟨C, Cfin, _, hCdim, hCmin, hCcard, hCperf⟩ := exists_binaryGolay23_perfect
  obtain ⟨ℬ, hℬcard, hℬlen, hℬuniq⟩ := exists_steinerSystem_5_8_24
  have hT5 : ({0, 1, 2, 3, 4} : Finset (Fin 24)).card = 5 := by decide
  obtain ⟨B, ⟨hBmem, hBT⟩, hBonly⟩ := hℬuniq {0, 1, 2, 3, 4} hT5
  refine ⟨hdim, hdiv4, hmin8, ⟨C, Cfin, hCcard, hCperf, hCdim, hCmin⟩,
    ℬ, hℬcard, B, ⟨hBmem, hBT, hℬlen B hBmem⟩, ?_⟩
  rintro B' ⟨hB'mem, hB'T, _⟩
  exact hBonly B' ⟨hB'mem, hB'T⟩

private theorem extCyclicHamming8_nonzero_mem :
    ∃ w : Fin 8 → ZMod 2,
      w ∈ extCyclicHamming8 (fun j => if j.val = 2 then 0 else 1) ∧ w ≠ 0 := by
  refine ⟨fun i : Fin 8 =>
    if i.val < 7 then
      ∑ j : Fin 4, if (0 + j.val) % 7 = i.val then (if j.val = 2 then (0 : ZMod 2) else 1) else 0
    else
      ∑ k : Fin 7, ∑ j : Fin 4,
        if (0 + j.val) % 7 = k.val then (if j.val = 2 then (0 : ZMod 2) else 1) else 0,
    Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩, ?_⟩
  intro h0
  have hval := congr_fun h0 0
  exact absurd hval (by decide)

/-! ### 3. Ternary Golay `[12, 6, 6]_3`, `[11, 6, 5]_3`, & Witt `S(5, 6, 12)` witnesses -/

private theorem ternary_golay_and_steiner_witnesses :
    paley5Entry 0 0 = 0 ∧ paley5Entry 0 1 = 1 ∧ paley5Entry 1 2 = 1 ∧ paley5Entry 1 3 = 2 ∧
    Module.finrank (ZMod 3) extTernaryGolay12 = 6 ∧
    (∀ c ∈ extTernaryGolay12, 3 ∣ codeWordWeight c) ∧
    (∀ c ∈ extTernaryGolay12, c ≠ 0 → 6 ≤ codeWordWeight c) ∧
    (∃ (C : Submodule (ZMod 3) (Fin 11 → ZMod 3)) (Cfin : Finset (Fin 11 → ZMod 3)),
      Cfin.card = 3 ^ 6 ∧ IsPerfectCode 2 Cfin ∧
      Module.finrank (ZMod 3) C = 6 ∧
      (∀ c ∈ C, c ≠ 0 → 5 ≤ codeWordWeight c)) ∧
    (∃ ℬ : Finset (Finset (Fin 12)), ℬ.card = 132 ∧
      ∃! B : Finset (Fin 12), B ∈ ℬ ∧ ({0, 1, 2, 3, 4} : Finset (Fin 12)) ⊆ B ∧ B.card = 6) := by
  classical
  obtain ⟨hdim, _, hdiv3, hmin6, _, _, _⟩ := extTernaryGolay12_properties
  obtain ⟨C, Cfin, _, hCdim, hCmin, hCcard, hCperf⟩ := exists_ternaryGolay11_perfect
  obtain ⟨ℬ, hℬcard, hℬlen, hℬuniq⟩ := exists_steinerSystem_5_6_12
  have hT5 : ({0, 1, 2, 3, 4} : Finset (Fin 12)).card = 5 := by decide
  obtain ⟨B, ⟨hBmem, hBT⟩, hBonly⟩ := hℬuniq {0, 1, 2, 3, 4} hT5
  refine ⟨by decide, by decide, by decide, by decide,
    hdim, hdiv3, hmin6, ⟨C, Cfin, hCcard, hCperf, hCdim, hCmin⟩,
    ℬ, hℬcard, B, ⟨hBmem, hBT, hℬlen B hBmem⟩, ?_⟩
  rintro B' ⟨hB'mem, hB'T, _⟩
  exact hBonly B' ⟨hB'mem, hB'T⟩

/-! ### 4. Lloyd's theorem (prime-power & composite `q = 6`) and concrete polynomial checks -/

private theorem lloyd_composite_q6_witness :
    ∃ x : Fin 2 → ℕ,
      x 0 = 1 ∧ x 1 = 2 ∧
      (lloydPoly 6 2 2).eval (1 : ℚ) = 0 ∧
      (lloydPoly 6 2 2).eval (2 : ℚ) = 0 := by
  obtain ⟨x, hx_mono, hx_rng, hx_root, _⟩ :=
    lloyd_theorem (α := Fin 6) (n := 2) (e := 2) (by decide) (by decide) (by decide)
      trivCode6_perfect
  have h01 : x 0 < x 1 := hx_mono (by decide : (0 : Fin 2) < 1)
  have h0_rng := hx_rng 0
  have h1_rng := hx_rng 1
  have hx0 : x 0 = 1 := by omega
  have hx1 : x 1 = 2 := by omega
  have hr0 := hx_root 0
  have hr1 := hx_root 1
  simp only [Fintype.card_fin, hx0, hx1, Nat.cast_one, Nat.cast_ofNat] at hr0 hr1
  exact ⟨x, hx0, hx1, hr0, hr1⟩

private theorem lloyd_repCode3_witness :
    (∃ x : Fin 1 → ℕ, x 0 = 2 ∧ (lloydPoly 2 3 1).eval (2 : ℚ) = 0) ∧
    (Polynomial.binomPoly ℚ 3).eval (5 : ℚ) = 10 ∧
    (Polynomial.krawtchoukPoly ℚ 2 3 1).eval (1 : ℚ) = 1 ∧
    (lloydPoly 2 23 3).eval (8 : ℚ) = 0 ∧
    (lloydPoly 2 23 3).eval (12 : ℚ) = 0 ∧
    (lloydPoly 2 23 3).eval (16 : ℚ) = 0 ∧
    (lloydPoly 3 11 2).eval (6 : ℚ) = 0 ∧
    (lloydPoly 3 11 2).eval (9 : ℚ) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, _, _, hx_root, _⟩ :=
      lloyd_theorem (α := ZMod 2) (n := 3) (e := 1) (by decide) (by decide) (by decide)
        repCode3_perfect
    have hr := hx_root 0
    simp only [ZMod.card, lloydPoly, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Polynomial.krawtchoukPoly_zero, Polynomial.krawtchoukPoly_one, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one] at hr
    norm_num at hr
    have hx0q : (x 0 : ℚ) = 2 := by linarith
    have hx0 : x 0 = 2 := by exact_mod_cast hx0q
    refine ⟨x, hx0, ?_⟩
    have hr0 := hx_root 0
    simp only [ZMod.card, hx0, Nat.cast_ofNat] at hr0
    exact hr0
  all_goals
    simp only [lloydPoly, Polynomial.krawtchoukPoly, Polynomial.binomPoly,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self, Nat.sub_zero,
      descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_natCast, Nat.factorial]
    norm_num

/-! ### 5. Prime-power perfect-code `iff` classification (positive & negative witnesses) -/

private theorem classification_positive_witnesses :
    (∃ C : Finset (Fin 7 → ZMod 2), 2 ≤ C.card ∧ IsPerfectCode 1 C) ∧
    (∃ C : Finset (Fin 5 → Fin 4), 2 ≤ C.card ∧ IsPerfectCode 1 C) ∧
    (∃ C : Finset (Fin 5 → ZMod 2), 2 ≤ C.card ∧ IsPerfectCode 2 C) ∧
    (∃ C : Finset (Fin 23 → ZMod 2), 2 ≤ C.card ∧ IsPerfectCode 3 C) ∧
    (∃ C : Finset (Fin 11 → ZMod 3), 2 ≤ C.card ∧ IsPerfectCode 2 C) := by
  have h7 := (exists_nontrivial_perfectCode_primePow_iff (α := ZMod 2) (p := 2) (f := 1)
    (n := 7) (e := 1) (by decide) (by decide) (by decide) (by decide) (by decide)).mpr
    (Or.inl ⟨rfl, 3, by decide, by decide⟩)
  have h5_4 := (exists_nontrivial_perfectCode_primePow_iff (α := Fin 4) (p := 2) (f := 2)
    (n := 5) (e := 1) (by decide) (by decide) (by decide) (by decide) (by decide)).mpr
    (Or.inl ⟨rfl, 2, by decide, by decide⟩)
  have h5_2 := (exists_nontrivial_perfectCode_primePow_iff (α := ZMod 2) (p := 2) (f := 1)
    (n := 5) (e := 2) (by decide) (by decide) (by decide) (by decide) (by decide)).mpr
    (Or.inr (Or.inl ⟨rfl, by decide⟩))
  have h23 := (exists_nontrivial_perfectCode_primePow_iff (α := ZMod 2) (p := 2) (f := 1)
    (n := 23) (e := 3) (by decide) (by decide) (by decide) (by decide) (by decide)).mpr
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  have h11 := (exists_nontrivial_perfectCode_primePow_iff (α := ZMod 3) (p := 3) (f := 1)
    (n := 11) (e := 2) (by decide) (by decide) (by decide) (by decide) (by decide)).mpr
    (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
  exact ⟨h7, h5_4, h5_2, h23, h11⟩

private theorem classification_negative_and_cardinality_witnesses :
    (¬ ∃ C : Finset (Fin 90 → ZMod 2), 2 ≤ C.card ∧ IsPerfectCode 2 C) ∧
    (¬ ∃ C : Finset (Fin 6 → ZMod 2), 2 ≤ C.card ∧ IsPerfectCode 2 C) ∧
    (¬ ∃ C : Finset (Fin 20 → ZMod 3), 2 ≤ C.card ∧ IsPerfectCode 3 C) ∧
    repCode3.card = 2 ∧
    ({fun _ : Fin 2 => (0 : ZMod 5)} : Finset (Fin 2 → ZMod 5)).card = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hcl := (exists_nontrivial_perfectCode_primePow_iff (α := ZMod 2) (p := 2) (f := 1)
      (n := 90) (e := 2) (by decide) (by decide) (by decide) (by decide) (by decide)).mp h
    rcases hcl with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h3, _, _⟩ | ⟨h4, _, _⟩ <;> omega
  · intro h
    have hcl := (exists_nontrivial_perfectCode_primePow_iff (α := ZMod 2) (p := 2) (f := 1)
      (n := 6) (e := 2) (by decide) (by decide) (by decide) (by decide) (by decide)).mp h
    rcases hcl with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h3, _, _⟩ | ⟨h4, _, _⟩ <;> omega
  · intro h
    have hcl := (exists_nontrivial_perfectCode_primePow_iff (α := ZMod 3) (p := 3) (f := 1)
      (n := 20) (e := 3) (by decide) (by decide) (by decide) (by decide) (by decide)).mp h
    rcases hcl with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _, _⟩ | ⟨h4, _, _⟩ <;> omega
  · have hcl := isPerfectCode_primePow_classification (α := ZMod 2) (p := 2) (f := 1)
      (n := 3) (e := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
      repCode3_perfect
    rcases hcl with ⟨hle, _⟩ | ⟨_, r, hr, hnr, hcard⟩ | ⟨_, _, hcard⟩ | ⟨h23, _⟩ | ⟨h11, _⟩
    · omega
    · have hr2 : r = 2 := by
        have : 3 = 2 ^ r - 1 := by simpa using hnr
        have hpow : 2 ^ r = 4 := by omega
        have hlt : r < 3 := by
          by_contra hge
          have h8 : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        omega
      subst hr2
      simpa using hcard
    · exact hcard
    · omega
    · omega
  · have htriv5 : IsPerfectCode 2 ({fun _ : Fin 2 => (0 : ZMod 5)} : Finset (Fin 2 → ZMod 5)) := by
      intro z
      refine ⟨fun _ => 0, ⟨Finset.mem_singleton_self _, ?_⟩, fun c hc =>
        Finset.mem_singleton.mp hc.left⟩
      unfold codeWordDist
      calc (univ.filter fun i : Fin 2 => z i ≠ 0).card ≤ (univ : Finset (Fin 2)).card :=
            Finset.card_filter_le _ _
        _ = 2 := by simp
    have hcl := isPerfectCode_primePow_classification (α := ZMod 5) (p := 5) (f := 1)
      (n := 2) (e := 2) (by decide) (by decide) (by decide) (by decide) (by decide) htriv5
    rcases hcl with ⟨_, hcard⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩
    · exact hcard
    · omega
    · norm_num at h2
    · omega
    · omega

end CslibFrontierTests.Foundations.Data.Code.TietavainenPerfectCodesAndGolay
