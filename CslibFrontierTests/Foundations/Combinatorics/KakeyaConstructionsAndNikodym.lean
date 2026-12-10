/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Foundations.Combinatorics.KakeyaConstructionsAndNikodym
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `KakeyaConstructionsAndNikodym`

Concrete, binder-free verification checks covering all 13 public declarations:

1. Curve multiplicity Bézout (`aeval_curve_eq_zero_of_vanishesToOrder`) and monic degree-`s`
   curve Kakeya (`IsMonicCurveKakeya`, `monicCurveKakeya_card_bound`) over `ZMod 3`.
2. Saraf–Sudan odd-characteristic Kakeya construction (`oddKakeyaSet`,
   `isKakeyaSet_and_card_oddKakeyaSet`) over `ZMod 3`, `ZMod 5`, and `ZMod 7`.
3. Blokhuis–Mazzocca / Kopparty–Lev–Saraf–Sudan characteristic-`2` Kakeya constructions
   (`charTwoKakeyaSet`, `isKakeyaSet_and_card_charTwoKakeyaSet`,
   `exists_isKakeyaSet_dim_two_charTwo`) over `ZMod 2` (including `n = 3 > 2`),
   `GaloisField 2 2` (`𝔽_4`, exact `10`), and `GaloisField 2 3` (`𝔽_8`, exact `36`).
4. Unified all-finite-field two-sided Kakeya pincer (`exists_isKakeyaSet_all_fields_card_le`).
5. Unrestricted-`|A|` Lagrange curve merger (`dkss_lagrangeCurveMerger_all_card_bound`),
   multiplicity-method Nikodym (`IsNikodym`, `nikodym_card_bound`), and `d`-erasure line condenser
   (`corrupted_line_condenser_card_bound`).
-/

namespace CslibFrontierTests.Foundations.Combinatorics.KakeyaConstructionsAndNikodym

open Cslib.Combinatorics.Kakeya Cslib.FiniteFieldKakeya Finset MvPolynomial

/-! ### 1. Curve Bézout and Monic Degree-`s` Curve Kakeya -/

/-- Concrete `aeval_curve_eq_zero_of_vanishesToOrder` check on `P = (X_0 - X_1) ^ 2` with
multiplicity `m = 2` along the diagonal curve `γ(t) = (t, t)` over `ZMod 3`. -/
example :
    MvPolynomial.aeval (fun _ : Fin 2 => (Polynomial.X : Polynomial (ZMod 3)))
      ((MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1 :
        MvPolynomial (Fin 2) (ZMod 3)) ^ 2) = 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let L : MvPolynomial (Fin 2) (ZMod 3) := MvPolynomial.X 0 - MvPolynomial.X 1
  let P : MvPolynomial (Fin 2) (ZMod 3) := L ^ 2
  let γ : Fin 2 → Polynomial (ZMod 3) := fun _ => Polynomial.X
  have hγ : ∀ i : Fin 2, (γ i).natDegree ≤ 1 := fun _ => by simp [γ]
  have hzero : ∀ δ : Fin 2 →₀ ℕ, δ.sum (fun _ k => k) = 0 → δ = 0 := by
    intro δ hδ
    ext i
    by_cases hi : i ∈ δ.support
    · have hle : δ i ≤ δ.sum (fun _ k => k) :=
        Finset.single_le_sum (f := fun j => δ j) (fun _ _ => Nat.zero_le _) hi
      simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
    · simp [Finsupp.notMem_support_iff.mp hi]
  have hvan : ∀ t ∈ (univ : Finset (ZMod 3)),
      VanishesToOrder P (fun i => (γ i).eval t) 2 := by
    intro t _ α hα
    have hL0 : MvPolynomial.eval (fun i => (γ i).eval t) L = 0 := by simp [L, γ]
    have hle1 : α.sum (fun _ k => k) = 0 ∨ α.sum (fun _ k => k) = 1 := by omega
    rcases hle1 with h0 | h1
    · rw [hzero α h0, mvHasseDeriv_zero_order]; simp [P, hL0]
    · have hprod : mvHasseDeriv α (L * L) =
          ∑ β ∈ Finset.antidiagonal α, mvHasseDeriv β.fst L * mvHasseDeriv β.snd L :=
        mvHasseDeriv_mul α L L
      rw [show P = L * L by simp [P, sq], hprod, map_sum]
      refine Finset.sum_eq_zero fun β hβ => ?_
      rw [Finset.mem_antidiagonal] at hβ
      rw [map_mul]
      have hsum : β.fst.sum (fun _ k => k) + β.snd.sum (fun _ k => k) = 1 := by
        have h := congrArg (fun f : Fin 2 →₀ ℕ => f.sum fun _ k => k) hβ
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h
        omega
      rcases (show β.fst.sum (fun _ k => k) = 0 ∨ β.snd.sum (fun _ k => k) = 0 by omega) with
        hz | hz
      · rw [hzero β.fst hz, mvHasseDeriv_zero_order, hL0, zero_mul]
      · rw [hzero β.snd hz, mvHasseDeriv_zero_order, hL0, mul_zero]
  have hdegL : L.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_X _).le
    · exact (MvPolynomial.totalDegree_X _).le
  have hdeg : P.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_pow L 2).trans ?_
    omega
  have hlt : 1 * P.totalDegree < (univ : Finset (ZMod 3)).card * 2 := by
    rw [card_univ, ZMod.card]; omega
  exact aeval_curve_eq_zero_of_vanishesToOrder P γ hγ univ hvan hlt

/-- Concrete monic degree-`2` curve Kakeya bound on the proper subset
`K = {![0, 1], ![1, 1], ![2, 1], ![0, 2]} ⊂ (Fin 2 → ZMod 3)` (`K.card = 4 < 9`, `81 ≤ 196`). -/
example :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    let K : Finset (Fin 2 → ZMod 3) := {![0, 1], ![1, 1], ![2, 1], ![0, 2]}
    IsMonicCurveKakeya (2 : ℕ) K ∧ K.card = 4 ∧
    3 ^ (2 * 2) ≤ K.card * ((2 + 1) * 3 - 2) ^ 2 := by
  intro _ K
  have hK : IsMonicCurveKakeya (2 : ℕ) K := by
    intro v _
    let c0 : Fin 2 → ZMod 3 :=
      if v 1 = 0 then ![0, 1] else if v 1 = 1 then ![-v 0, 1] else ![0, 2]
    refine ⟨![c0, 0], fun t => ?_⟩
    have hsum : t ^ 2 • v + (∑ j : Fin 2, t ^ j.val • (![c0, 0] : Fin 2 → Fin 2 → ZMod 3) j) =
        t ^ 2 • v + c0 := by
      simp [Fin.sum_univ_two]
    rw [hsum]
    have ht2 : t ^ 2 = 0 ∨ t ^ 2 = 1 := by fin_cases t <;> decide
    have hz3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hv_eq : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv_eq]
    dsimp only [c0, K]
    rcases ht2 with ht2 | ht2 <;> rcases hz3 (v 0) with h0 | h0 | h0 <;>
      rcases hz3 (v 1) with h1 | h1 | h1 <;> rw [ht2, h0, h1] <;> decide
  have hKcard : K.card = 4 := by decide
  have h := monicCurveKakeya_card_bound (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
    (by rw [ZMod.card]; decide) hK
  rw [ZMod.card] at h
  exact ⟨hK, hKcard, h⟩

/-! ### 2. Odd-Characteristic Saraf–Sudan Kakeya Constructions (`𝔽_3`, `𝔽_5`, `𝔽_7`) -/

/-- Concrete Saraf–Sudan `oddKakeyaSet` over `ZMod 3`, `ZMod 5`, and `ZMod 7` in dimension `2`:
size bounds `≤ 8`, `≤ 19`, and `≤ 34`. -/
example :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    IsKakeyaSet (oddKakeyaSet (ZMod 3) 2) ∧ (oddKakeyaSet (ZMod 3) 2).card ≤ 8 ∧
    IsKakeyaSet (oddKakeyaSet (ZMod 5) 2) ∧ (oddKakeyaSet (ZMod 5) 2).card ≤ 19 ∧
    IsKakeyaSet (oddKakeyaSet (ZMod 7) 2) ∧ (oddKakeyaSet (ZMod 7) 2).card ≤ 34 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hc3 : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hc5 : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hc7 : ringChar (ZMod 7) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  obtain ⟨hK3, hC3⟩ := isKakeyaSet_and_card_oddKakeyaSet (ZMod 3) hc3 (by decide : 1 ≤ 2)
  obtain ⟨hK5, hC5⟩ := isKakeyaSet_and_card_oddKakeyaSet (ZMod 5) hc5 (by decide : 1 ≤ 2)
  obtain ⟨hK7, hC7⟩ := isKakeyaSet_and_card_oddKakeyaSet (ZMod 7) hc7 (by decide : 1 ≤ 2)
  rw [ZMod.card] at hC3 hC5 hC7
  exact ⟨hK3, hC3, hK5, hC5, hK7, hC7⟩

/-! ### 3. Characteristic-`2` Kakeya Constructions (`𝔽_2`, `𝔽_4`, `𝔽_8`) & Two-Sided Pincer -/

/-- Concrete `charTwoKakeyaSet` check over `ZMod 2` in dimension `2` (`IsKakeyaSet`, `card = 3`)
and dimension `3` (`n = 3 > q = 2`, `IsKakeyaSet`, upper bound `≤ 9`). -/
example :
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    let γ : Fin (Fintype.card (ZMod 2)) ≃ ZMod 2 :=
      (finCongr (ZMod.card 2)).trans
        { toFun := fun i => (i.val : ZMod 2)
          invFun := fun x => ⟨x.val, x.val_lt⟩
          left_inv := fun i => by fin_cases i <;> rfl
          right_inv := fun x => by fin_cases x <;> rfl }
    IsKakeyaSet (charTwoKakeyaSet γ 2) ∧ (charTwoKakeyaSet γ 2).card = 3 ∧
    IsKakeyaSet (charTwoKakeyaSet γ 3) ∧ (charTwoKakeyaSet γ 3).card ≤ 9 := by
  intro _ γ
  have hc2 : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2
  have hK2 := (isKakeyaSet_and_card_charTwoKakeyaSet hc2 γ 2).left
  have hcard3 : (charTwoKakeyaSet γ 2).card = 3 := by
    clear hc2 hK2; decide +revert
  obtain ⟨hK3, hC3⟩ := isKakeyaSet_and_card_charTwoKakeyaSet hc2 γ 3
  rw [ZMod.card] at hC3
  exact ⟨hK2, hcard3, hK3, hC3⟩

/-- Exact planar Blokhuis–Mazzocca characteristic-`2` Kakeya sets over `GaloisField 2 2` (`𝔽_4`,
exact cardinality `10`) and `GaloisField 2 3` (`𝔽_8`, exact cardinality `36`). -/
example :
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    (∃ K : Finset (Fin 2 → GaloisField 2 2), IsKakeyaSet K ∧ K.card = 10) ∧
    (∃ K : Finset (Fin 2 → GaloisField 2 3), IsKakeyaSet K ∧ K.card = 36) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hc4 : ringChar (GaloisField 2 2) = 2 := ringChar.eq (GaloisField 2 2) 2
  have hc8 : ringChar (GaloisField 2 3) = 2 := ringChar.eq (GaloisField 2 3) 2
  obtain ⟨K4, hK4, hC4⟩ := exists_isKakeyaSet_dim_two_charTwo (GaloisField 2 2) hc4
  obtain ⟨K8, hK8, hC8⟩ := exists_isKakeyaSet_dim_two_charTwo (GaloisField 2 3) hc8
  have h4 : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
  have h8 : Fintype.card (GaloisField 2 3) = 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]; norm_num
  rw [h4] at hC4
  rw [h8] at hC8
  exact ⟨⟨K4, hK4, hC4⟩, ⟨K8, hK8, hC8⟩⟩

/-- Concrete unified all-field two-sided Kakeya pincer over `ZMod 2`, `ZMod 5`, and `ZMod 7`
(at `ZMod 7`, `n = 2`, `24 * K.card ≤ 1024` forces `K.card ≤ 42 < 49 = 7 ^ 2`). -/
example :
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∃ K : Finset (Fin 3 → ZMod 2), IsKakeyaSet K ∧
      2 ^ 6 ≤ K.card * 3 ^ 3 ∧ 8 * K.card ≤ 2 * 3 ^ 4) ∧
    (∃ K : Finset (Fin 2 → ZMod 5), IsKakeyaSet K ∧
      5 ^ 4 ≤ K.card * 9 ^ 2 ∧ 16 * K.card ≤ 2 * 6 ^ 3) ∧
    (∃ K : Finset (Fin 2 → ZMod 7), IsKakeyaSet K ∧
      7 ^ 4 ≤ K.card * 13 ^ 2 ∧ 24 * K.card ≤ 2 * 8 ^ 3) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨K2, hK2, hL2, hU2⟩ := exists_isKakeyaSet_all_fields_card_le (ZMod 2) (by decide : 1 ≤ 3)
  obtain ⟨K5, hK5, hL5, hU5⟩ := exists_isKakeyaSet_all_fields_card_le (ZMod 5) (by decide : 1 ≤ 2)
  obtain ⟨K7, hK7, hL7, hU7⟩ := exists_isKakeyaSet_all_fields_card_le (ZMod 7) (by decide : 1 ≤ 2)
  rw [ZMod.card] at hL2 hU2 hL5 hU5 hL7 hU7
  exact ⟨⟨K2, hK2, hL2, hU2⟩, ⟨K5, hK5, hL5, hU5⟩, ⟨K7, hK7, hL7, hU7⟩⟩

/-! ### 4. Unrestricted Curve Merger, Nikodym, and `d`-Erasure Condenser -/

/-- Concrete unrestricted-`|A|` Lagrange curve merger check in the small-`|A|` regime
(`|A| = 1 ≤ 3^(2 - 1) = 3`) on the proper subset `B = {![0, 0], ![1, 0]} ⊂ (Fin 2 → ZMod 3)`
(`B.card = 2 < 9`). -/
example :
    let E : Finset (Fin 2 → Fin 2 → ZMod 3) := {![![0, 0], ![1, 0]]}
    let B : Finset (Fin 2 → ZMod 3) := {![0, 0], ![1, 0]}
    B.card = 2 ∧
    (2 * (E.image fun x => x 0).card) ^ 2 ≤
      B.card * ((2 - 1) * (E.image fun x => x 0).card + (2 - (2 - 1)) * 3 ^ (2 - 1)) ^ 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro E B
  let α : Fin 2 ↪ ZMod 3 :=
    ⟨![(0 : ZMod 3), 1], fun i j hij => by fin_cases i <;> fin_cases j <;> first | rfl | cases hij⟩
  have hBcard : B.card = 2 := by decide
  have h := dkss_lagrangeCurveMerger_all_card_bound (by decide : 1 ≤ 2) (by decide : 2 ≤ 2)
    (by decide : 2 - 1 ≤ 2) α E 0 B (fun x hx => by
      have hx_eq : x = ![![0, 0], ![1, 0]] := mem_singleton.mp hx
      subst hx_eq
      have hsub : ({(0 : ZMod 3), 1} : Finset (ZMod 3)) ⊆
          univ.filter fun t : ZMod 3 => lagrangeCurveMerger α ![![0, 0], ![1, 0]] t ∈ B := by
        intro t ht
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have h01 : t = 0 ∨ t = 1 := by simpa using ht
        rcases h01 with rfl | rfl
        · have heval : lagrangeCurveMerger α ![![0, 0], ![1, 0]] (0 : ZMod 3) = ![0, 0] :=
            eval_lagrangeCurveMerger_node α ![![0, 0], ![1, 0]] 0
          rw [heval]; exact mem_insert_self _ _
        · have heval : lagrangeCurveMerger α ![![0, 0], ![1, 0]] (1 : ZMod 3) = ![1, 0] :=
            eval_lagrangeCurveMerger_node α ![![0, 0], ![1, 0]] 1
          rw [heval]; exact mem_insert_of_mem (mem_singleton_self _)
      have hcard2 : ({(0 : ZMod 3), 1} : Finset (ZMod 3)).card = 2 :=
        card_pair zero_ne_one
      exact hcard2.ge.trans (card_le_card hsub))
  rw [ZMod.card] at h
  exact ⟨hBcard, h⟩

/-- Concrete multiplicity-method Nikodym bound on the proper Nikodym set `univ.erase 0`
(`card = 24 < 25`) and `d = 2` erasure line condenser over `ZMod 5` with nontrivial directions. -/
example :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let N : Finset (Fin 2 → ZMod 5) := univ.erase 0
    IsNikodym N ∧ N.card = 24 ∧ 5 ^ 2 ≤ N.card * 2 ^ 2 ∧
    ((5 - 2) * 5) ^ 2 ≤ N.card * (2 * 5 - 2 - 1) ^ 2 ∧
    (5 - 2) ^ 2 ≤ N.card * 2 ^ 2 := by
  intro _ N
  have hN : IsNikodym N := by
    intro x
    by_cases hx0 : x 0 = 0
    · refine ⟨![1, 0], ?_, fun t ht => mem_erase.mpr ⟨?_, mem_univ _⟩⟩
      · intro h; have h0 := congrFun h 0; cases h0
      · intro h0; have := congrFun h0 0; simp [hx0, ht] at this
    · refine ⟨![0, 1], ?_, fun t _ => mem_erase.mpr ⟨?_, mem_univ _⟩⟩
      · intro h; have h1 := congrFun h 1; cases h1
      · intro h0; have := congrFun h0 0; simp [hx0] at this
  have hNcard : N.card = 24 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    decide
  have hnik := nikodym_card_bound hN
  have hlines : ∀ x : Fin 2 → ZMod 5, ∃ v : Fin 2 → ZMod 5,
      Fintype.card (ZMod 5) - 2 ≤ (univ.filter fun t : ZMod 5 => x + t • v ∈ N).card := by
    intro x
    obtain ⟨v, _, hv⟩ := hN x
    refine ⟨v, ?_⟩
    have hsub : univ.erase (0 : ZMod 5) ⊆ univ.filter fun t : ZMod 5 => x + t • v ∈ N :=
      fun t ht => mem_filter.mpr ⟨mem_univ _, hv t (mem_erase.mp ht).left⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem (mem_univ _), card_univ] at hle
    omega
  obtain ⟨hc1, hc2⟩ := corrupted_line_condenser_card_bound (by decide : 1 ≤ 2)
    (by rw [ZMod.card]; decide) N hlines
  rw [ZMod.card] at hnik hc1 hc2
  exact ⟨hN, hNcard, hnik, hc1, hc2⟩

end CslibFrontierTests.Foundations.Combinatorics.KakeyaConstructionsAndNikodym
