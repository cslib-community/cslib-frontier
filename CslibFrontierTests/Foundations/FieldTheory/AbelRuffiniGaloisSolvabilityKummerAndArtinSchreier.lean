/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.FieldTheory.AbelRuffiniGaloisSolvabilityKummerAndArtinSchreier
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Client tests and axiom guards for Hilbert 90, Kummer, Artin–Schreier, Dedekind, and Abel–Ruffini

Strict `module` client checks verifying:
* strictly zero `Real` and zero `Complex` dependency (`assert_not_exists Real`,
  `assert_not_exists Complex`);
* concrete binder-free non-conjunct-discarding witnesses across `ℚ`, `ZMod 2`, `ZMod 3`, `ZMod 7`,
  and `GaloisField 2 2` (including `char = p ∣ n` additive/multiplicative Hilbert 90, Kummer
  `q = 2` and `q = 3` + `a = 0` edge case, Artin–Schreier split and irreducible dichotomies,
  explicit radical towers, Cardano–Ferrari–Lagrange `natDegree ≤ 4`, Dedekind `mod 5` lift on
  `X ^ 3 - 2`, all 14 conjuncts of `abel_ruffini_quinticPoly_unsolvable`, and all 8 conjuncts of
  `solvableQuinticPoly_solvable_and_f20`);
* `#guard_msgs` standard-axiom audits on all 21 public declarations.
-/

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.FieldTheory.AbelRuffiniAndGalois.Tests

open Cslib.FieldTheory.AbelRuffiniAndGalois

/-! ### 1. Concrete binder-free non-conjunct-discarding witnesses -/

-- Multiplicative & additive Hilbert 90 in characteristic `p = 2 ∣ 2 = n` on `𝔽_4 / 𝔽_2`
-- (`GaloisField 2 2` with order-2 Frobenius automorphism `x ↦ x ^ 2`).
example :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let L := GaloisField 2 2
    ∃ (σ : L ≃ₐ[ZMod 2] L),
      σ ^ 2 = 1 ∧ σ ≠ 1 ∧
      (∀ b : L, (∏ j ∈ Finset.range 2, (σ ^ j) b) = 1 ↔ ∃ c : L, c ≠ 0 ∧ b = σ c / c) ∧
      (∀ b : L, (∑ j ∈ Finset.range 2, (σ ^ j) b) = 0 ↔ ∃ c : L, b = σ c - c) ∧
      (∃ c : L, (1 : L) = σ c - c) := by
  intro _ L
  have : CharP L 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) L).injective 2
  let : Fintype L := Fintype.ofFinite L
  let : DecidableEq L := Classical.decEq L
  have hcard : Fintype.card L = 4 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 2 (by decide)
  have hfrob_inj : Function.Injective (frobenius L 2) := (frobenius L 2).injective
  have hfrob_bij : Function.Bijective (frobenius L 2) :=
    Finite.injective_iff_bijective.mp hfrob_inj
  let σ : L ≃ₐ[ZMod 2] L :=
    AlgEquiv.ofBijective
      { toFun := frobenius L 2
        map_one' := map_one _
        map_mul' := map_mul _
        map_zero' := map_zero _
        map_add' := map_add _
        commutes' := fun r => by
          change (algebraMap (ZMod 2) L r) ^ 2 = algebraMap (ZMod 2) L r
          rw [← map_pow, ZMod.pow_card] }
      hfrob_bij
  have hσ2 : σ ^ 2 = 1 := by
    apply AlgEquiv.ext; intro x
    change ((x ^ 2) ^ 2 : L) = x
    have h4 : x ^ 4 = x := by
      by_cases hx : x = 0
      · subst hx; simp
      · have h3 := FiniteField.pow_card_sub_one_eq_one x hx
        rw [hcard] at h3
        calc x ^ 4 = x ^ 3 * x := by ring
          _ = 1 * x := by rw [h3]
          _ = x := one_mul x
    calc (x ^ 2) ^ 2 = x ^ 4 := by ring
      _ = x := h4
  have hσ_ne1 : σ ≠ 1 := by
    intro h1
    have hfix : ∀ x : L, x ^ 2 = x := fun x => by
      have := congrArg (fun f : L ≃ₐ[ZMod 2] L => f x) h1
      exact this
    have hsub : (Finset.univ : Finset L) ⊆ {0, 1} := by
      intro x _
      have hx : x * (x - 1) = 0 := by linear_combination hfix x
      rcases mul_eq_zero.mp hx with rfl | h0
      · simp
      · simp [sub_eq_zero.mp h0]
    have hle := Finset.card_le_card hsub
    have hle2 : Fintype.card L ≤ 2 := hle.trans (Finset.card_le_two)
    omega
  have hord : ∀ k : ℕ, 1 ≤ k → k < 2 → σ ^ k ≠ 1 := fun k hk1 hk2 => by
    have : k = 1 := by omega
    subst this; simpa using hσ_ne1
  have hmul := hilbert_theorem_90_mul_iff σ (by omega : 1 ≤ 2) hσ2 hord
  have hadd := hilbert_theorem_90_add_iff σ (by omega : 1 ≤ 2) hσ2 hord
  have htr1 : ∑ j ∈ Finset.range 2, (σ ^ j) (1 : L) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, AlgEquiv.one_apply,
      map_one]
    have h2 : (2 : L) = 0 := CharP.cast_eq_zero L 2
    linear_combination h2
  exact ⟨σ, hσ2, hσ_ne1, hmul, hadd, (hadd 1).mp htr1⟩

-- Kummer cyclic & prime-degree theorems (`q = 2` over `ℚ`, `a = 2` and `a = 0` edge case,
-- AND `q = 3` over `ZMod 7` with `ζ = 2`): ALL conjuncts of `kummer_cyclic_dvd_iff` and
-- `kummer_prime_irred_and_cyclic_iff`.
example :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) ∧
    (let S := (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).SplittingField
     IsGalois ℚ S ∧ Module.finrank ℚ S = 2 ∧
       Nonempty ((S ≃ₐ[ℚ] S) ≃* Multiplicative (ZMod 2)) ∧
       (∃ (a : ℚ) (α : S), Irreducible (Polynomial.X ^ 2 - Polynomial.C a) ∧
         α ^ 2 = algebraMap ℚ S a ∧ IntermediateField.adjoin ℚ ({α} : Set S) = ⊤)) ∧
    (IsGalois ℚ ℚ ∧ IsCyclic (ℚ ≃ₐ[ℚ] ℚ) ∧ Module.finrank ℚ ℚ ∣ 2) ∧
    (have : Fact (Nat.Prime 7) := ⟨by decide⟩
     Irreducible (Polynomial.X ^ 3 - Polynomial.C (2 : ZMod 7)) ∧
     let S7 := (Polynomial.X ^ 3 - Polynomial.C (2 : ZMod 7)).SplittingField
     IsGalois (ZMod 7) S7 ∧ Module.finrank (ZMod 7) S7 = 3 ∧
       Nonempty ((S7 ≃ₐ[ZMod 7] S7) ≃* Multiplicative (ZMod 3)) ∧
       (∃ (a : ZMod 7) (α : S7), Irreducible (Polynomial.X ^ 3 - Polynomial.C a) ∧
         α ^ 3 = algebraMap (ZMod 7) S7 a ∧
         IntermediateField.adjoin (ZMod 7) ({α} : Set S7) = ⊤)) := by
  have hζ2 : IsPrimitiveRoot (-1 : ℚ) 2 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by norm_num, fun l hl => ?_⟩
    by_cases he : Even l
    · exact even_iff_two_dvd.mp he
    · exfalso
      have hodd : Odd l := Nat.not_even_iff_odd.mp he
      rw [hodd.neg_one_pow] at hl
      norm_num at hl
  obtain ⟨hk_irr2, hk_gal2, hk_cls2⟩ :=
    kummer_prime_irred_and_cyclic_iff.{0, 0} (K := ℚ) Nat.prime_two (by norm_num) hζ2
  have hirr2 : Irreducible (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) := by
    rw [hk_irr2 2]
    intro r hr
    have hnum : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
      have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
      rw [hq, div_pow, div_eq_iff (pow_ne_zero 2 hden)] at hr
      exact hr
    have hint : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by
      exact_mod_cast hnum
    have h2num : (2 : ℤ) ∣ r.num := by
      have h2sq : (2 : ℤ) ∣ r.num ^ 2 := ⟨(r.den : ℤ) ^ 2, hint⟩
      exact Int.prime_two.dvd_of_dvd_pow h2sq
    obtain ⟨k, hk⟩ := h2num
    have hden_sq : (r.den : ℤ) ^ 2 = 2 * k ^ 2 := by
      rw [hk] at hint; linarith
    have h2den : (2 : ℤ) ∣ (r.den : ℤ) :=
      Int.prime_two.dvd_of_dvd_pow ⟨k ^ 2, hden_sq⟩
    have h2nat_num : 2 ∣ r.num.natAbs := by
      rw [← Int.natCast_dvd_natCast]; exact Int.dvd_natAbs.mpr ⟨k, hk⟩
    have h2nat_den : 2 ∣ r.den := Int.natCast_dvd_natCast.mp h2den
    have hdvd1 : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h2nat_num h2nat_den
    rw [r.reduced] at hdvd1
    omega
  obtain ⟨hGal2, hfin2, hmul2⟩ := hk_gal2 2 hirr2
  have hcls2_ex := (hk_cls2 (L := (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).SplittingField)).mp
    ⟨hGal2, hfin2⟩
  -- `a = 0` trivial-extension edge case of `kummer_cyclic_dvd_iff`:
  have htriv_kum : IsGalois ℚ ℚ ∧ IsCyclic (ℚ ≃ₐ[ℚ] ℚ) ∧ Module.finrank ℚ ℚ ∣ 2 := by
    rw [kummer_cyclic_dvd_iff (by omega : 1 ≤ 2) (by norm_num) hζ2]
    refine ⟨0, 0, by simp, ?_⟩
    rw [eq_top_iff]
    intro x _
    exact IntermediateField.algebraMap_mem _ x
  -- Positive characteristic `q = 3` over `ZMod 7` with `ζ = 2`:
  have h7_2pow3 : (2 : ZMod 7) ^ 3 = 1 := by decide
  have h7_2pow1 : (2 : ZMod 7) ^ 1 ≠ 1 := by decide
  have h7_2pow2 : (2 : ZMod 7) ^ 2 ≠ 1 := by decide
  have h7_3ne0 : ((3 : ℕ) : ZMod 7) ≠ 0 := by decide
  have h7_nocube : ∀ r : ZMod 7, r ^ 3 ≠ 2 := by decide
  have h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hζ3 : IsPrimitiveRoot (2 : ZMod 7) 3 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨h7_2pow3, fun l hl => ?_⟩
    have hmod : (2 : ZMod 7) ^ (l % 3) = 1 := by
      calc (2 : ZMod 7) ^ (l % 3) = ((2 : ZMod 7) ^ 3) ^ (l / 3) * (2 : ZMod 7) ^ (l % 3) := by
            rw [h7_2pow3, one_pow, one_mul]
        _ = (2 : ZMod 7) ^ (3 * (l / 3) + l % 3) := by rw [pow_add, pow_mul]
        _ = (2 : ZMod 7) ^ l := by rw [Nat.div_add_mod]
        _ = 1 := hl
    have hlt : l % 3 < 3 := Nat.mod_lt l (by decide)
    interval_cases h : l % 3
    · exact Nat.dvd_of_mod_eq_zero h
    · exact absurd hmod h7_2pow1
    · exact absurd hmod h7_2pow2
  obtain ⟨hk_irr3, hk_gal3, hk_cls3⟩ :=
    kummer_prime_irred_and_cyclic_iff.{0, 0} (K := ZMod 7) (by decide : Nat.Prime 3)
      h7_3ne0 hζ3
  have hirr3 : Irreducible (Polynomial.X ^ 3 - Polynomial.C (2 : ZMod 7)) :=
    (hk_irr3 2).mpr h7_nocube
  obtain ⟨hGal3, hfin3, hmul3⟩ := hk_gal3 2 hirr3
  have hcls3_ex :=
    (hk_cls3 (L := (Polynomial.X ^ 3 - Polynomial.C (2 : ZMod 7)).SplittingField)).mp ⟨hGal3, hfin3⟩
  exact ⟨hirr2, ⟨hGal2, hfin2, hmul2, hcls2_ex⟩, htriv_kum,
    ⟨hirr3, hGal3, hfin3, hmul3, hcls3_ex⟩⟩

-- Artin–Schreier dichotomy (split `a = 0` & irreducible `a = 1` over `ZMod 2`, plus `a = 1` over
-- `ZMod 3`) and `artin_schreier_cyclic_iff` (BOTH directions): ALL conjuncts exercised!
example :
    (have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
     (artinSchreierPoly 2 (0 : ZMod 2)).Separable ∧
     (artinSchreierPoly 2 (0 : ZMod 2) =
       ∏ j ∈ Finset.range 2, (Polynomial.X - Polynomial.C ((0 : ZMod 2) + (j : ZMod 2))) ∧
      ∀ i j : Fin 2, (0 : ZMod 2) + (i.val : ZMod 2) = (0 : ZMod 2) + (j.val : ZMod 2) → i = j) ∧
     Irreducible (artinSchreierPoly 2 (1 : ZMod 2)) ∧
     (let S2 := (artinSchreierPoly 2 (1 : ZMod 2)).SplittingField
      IsGalois (ZMod 2) S2 ∧ Module.finrank (ZMod 2) S2 = 2 ∧
        Nonempty ((S2 ≃ₐ[ZMod 2] S2) ≃* Multiplicative (ZMod 2)) ∧
        (∃ (a : ZMod 2) (α : S2), Irreducible (artinSchreierPoly 2 a) ∧
          α ^ 2 - α = algebraMap (ZMod 2) S2 a ∧
          IntermediateField.adjoin (ZMod 2) ({α} : Set S2) = ⊤) ∧
        (IsGalois (ZMod 2) S2 ∧ Module.finrank (ZMod 2) S2 = 2))) ∧
    (have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
     Irreducible (artinSchreierPoly 3 (1 : ZMod 3)) ∧
     let S3 := (artinSchreierPoly 3 (1 : ZMod 3)).SplittingField
     IsGalois (ZMod 3) S3 ∧ Module.finrank (ZMod 3) S3 = 3 ∧
       Nonempty ((S3 ≃ₐ[ZMod 3] S3) ≃* Multiplicative (ZMod 3))) := by
  have hno2 : ∀ r : ZMod 2, r ^ 2 - r ≠ 1 := by decide
  have hno3 : ∀ r : ZMod 3, r ^ 3 - r ≠ 1 := by decide
  have h02 : (0 : ZMod 2) ^ 2 - 0 = 0 := by decide
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hsep0, hsplit0, _, _⟩ := artinSchreierPoly_dichotomy (K := ZMod 2) (p := 2) 0
  obtain ⟨_, _, hirr1_iff, hgal1⟩ := artinSchreierPoly_dichotomy (K := ZMod 2) (p := 2) 1
  have hirr2_1 : Irreducible (artinSchreierPoly 2 (1 : ZMod 2)) :=
    hirr1_iff.mpr hno2
  obtain ⟨hGal2, hfin2, hmul2⟩ := hgal1 hirr2_1
  have has_cls2 :=
    (artin_schreier_cyclic_iff (K := ZMod 2)
      (L := (artinSchreierPoly 2 (1 : ZMod 2)).SplittingField) (p := 2)).mp ⟨hGal2, hfin2⟩
  have has_back2 :=
    (artin_schreier_cyclic_iff (K := ZMod 2)
      (L := (artinSchreierPoly 2 (1 : ZMod 2)).SplittingField) (p := 2)).mpr has_cls2
  obtain ⟨_, _, hirr3_iff, hgal3⟩ := artinSchreierPoly_dichotomy (K := ZMod 3) (p := 3) 1
  have hirr3_1 : Irreducible (artinSchreierPoly 3 (1 : ZMod 3)) :=
    hirr3_iff.mpr hno3
  obtain ⟨hGal3, hfin3, hmul3⟩ := hgal3 hirr3_1
  exact ⟨⟨hsep0, hsplit0 0 h02, hirr2_1, hGal2, hfin2, hmul2, has_cls2, has_back2⟩,
    ⟨hirr3_1, hGal3, hfin3, hmul3⟩⟩

-- Explicit radical towers (`IsRadicalIntermediate`, `isSolvable_gal_of_radical`),
-- `galois_solvableByRadicals_iff` (both solvable & `f = 0` edge case), and
-- `isSolvableByRadicals_of_natDegree_le_four`.
example :
    Group.IsSolvable ((Polynomial.X ^ 2 - 2 : Polynomial ℚ).SplittingField ≃ₐ[ℚ]
      (Polynomial.X ^ 2 - 2 : Polynomial ℚ).SplittingField) ∧
    IsSolvableByRadicals ℚ (0 : Polynomial ℚ) ∧
    IsSolvableByRadicals ℚ (Polynomial.X ^ 4 - Polynomial.X - 1 : Polynomial ℚ) ∧
    Group.IsSolvable ((Polynomial.X ^ 4 - Polynomial.X - 1 : Polynomial ℚ).SplittingField ≃ₐ[ℚ]
      (Polynomial.X ^ 4 - Polynomial.X - 1 : Polynomial ℚ).SplittingField) := by
  let f2 : Polynomial ℚ := Polynomial.X ^ 2 - 2
  let E := f2.SplittingField
  have hsplit : (f2.map (algebraMap ℚ E)).Splits := Polynomial.SplittingField.splits f2
  have hdeg2 : f2.natDegree = 2 := by dsimp only [f2]; compute_degree!
  have hf2_mon : f2.Monic := by dsimp only [f2]; monicity!
  have hdeg_ne : (f2.map (algebraMap ℚ E)).degree ≠ 0 := by
    rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree hf2_mon.ne_zero, hdeg2]; decide
  let α : E := Polynomial.rootOfSplits hsplit hdeg_ne
  have hα2 : α ^ 2 = 2 := by
    have hr := Polynomial.eval_rootOfSplits hsplit hdeg_ne
    simpa [f2, α, sub_eq_zero] using hr
  let F : IntermediateField ℚ E :=
    IntermediateField.adjoin ℚ (((⊥ : IntermediateField ℚ E) : Set E) ∪ {α})
  have hradF : IsRadicalIntermediate F :=
    IsRadicalIntermediate.step ⊥ α 2 IsRadicalIntermediate.base (by omega) (by
      rw [hα2]
      exact show algebraMap ℚ E 2 ∈ (⊥ : IntermediateField ℚ E) from
        IntermediateField.algebraMap_mem ⊥ 2)
  have hαF : α ∈ F := IntermediateField.subset_adjoin ℚ _ (Or.inr rfl)
  have hsplitF : (f2.map (algebraMap ℚ F)).Splits := by
    have hfac : f2.map (algebraMap ℚ F) =
        (Polynomial.X - Polynomial.C (⟨α, hαF⟩ : F)) *
        (Polynomial.X - Polynomial.C (-⟨α, hαF⟩ : F)) := by
      have hsq : (⟨α, hαF⟩ : F) ^ 2 = 2 := Subtype.ext hα2
      simp only [f2, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_ofNat]
      have hC2 : (2 : Polynomial F) = Polynomial.C ((⟨α, hαF⟩ : F) ^ 2) := by
        rw [hsq, Polynomial.C_ofNat]
      rw [hC2, map_pow, map_neg]
      ring
    rw [hfac]
    exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
  have hsolv2 : Group.IsSolvable (f2.SplittingField ≃ₐ[ℚ] f2.SplittingField) :=
    isSolvable_gal_of_radical hradF hsplitF
  have hsolv0 : IsSolvableByRadicals ℚ (0 : Polynomial ℚ) :=
    isSolvableByRadicals_of_natDegree_le_four 0 (by simp)
  have hsolv4 : IsSolvableByRadicals ℚ (Polynomial.X ^ 4 - Polynomial.X - 1 : Polynomial ℚ) :=
    isSolvableByRadicals_of_natDegree_le_four _ (by compute_degree!)
  have hgal4 := (galois_solvableByRadicals_iff _).mp hsolv4
  exact ⟨hsolv2, hsolv0, hsolv4, hgal4⟩

-- Dedekind `mod p` Frobenius lift on `X ^ 3 - 2` at `p = 5` (`discr = -108`, `5 ∤ -108`,
-- `X ^ 3 - 2 = (X + 2) * (X ^ 2 + 3 * X + 4)` in `𝔽_5[X]` giving cycle type `{2}`).
example :
    let f : Polynomial ℤ := Polynomial.X ^ 3 - 2
    let fQ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
    let L := fQ.SplittingField
    ∃ (α : Fin f.natDegree → L) (σ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin f.natDegree)),
      Function.Injective α ∧
      (∀ k : Fin f.natDegree, Polynomial.aeval (α k) f = 0) ∧
      (∀ k : Fin f.natDegree, σ (α k) = α (π k)) ∧
      π.cycleType = {2} := by
  intro f fQ L
  have hf_mon : f.Monic := by dsimp only [f]; monicity!
  have hf_deg : f.natDegree = 3 := by dsimp only [f]; compute_degree!
  have hdiscr : f.discr = -108 := by
    have hf_pos : 0 < f.degree := by
      rw [Polynomial.degree_eq_natDegree hf_mon.ne_zero, hf_deg]; decide
    have hderiv : f.derivative = 3 * Polynomial.X ^ 2 := by
      dsimp only [f]
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_ofNat,
        sub_zero, Nat.cast_ofNat, Polynomial.C_ofNat]
    have hres0 : Polynomial.resultant f (3 * Polynomial.X ^ 2) 3 2 = -f.discr := by
      have h := Polynomial.resultant_deriv hf_pos
      rw [hf_deg, hderiv, hf_mon.leadingCoeff] at h
      simpa only [show 3 - 1 = 2 by rfl, show 3 * 2 / 2 = 3 by rfl,
        show (-1 : ℤ) ^ 3 = -1 by decide, one_mul, neg_mul, one_mul] using h
    have hstep1 : 9 * Polynomial.resultant f (3 * Polynomial.X ^ 2) 3 2 =
        27 * Polynomial.resultant (Polynomial.C (-6 : ℤ)) (3 * Polynomial.X ^ 2) 0 2 := by
      have hC3 : Polynomial.C (3 : ℤ) * f =
          Polynomial.C (-6 : ℤ) + (3 * Polynomial.X ^ 2) * Polynomial.X := by
        dsimp only [f]; simp only [Polynomial.C_neg, Polynomial.C_ofNat]; ring
      have h1 := Polynomial.resultant_C_mul_left (f := f) (g := 3 * Polynomial.X ^ 2)
        (m := 3) (n := 2) (3 : ℤ)
      rw [hC3] at h1
      have h2 := Polynomial.resultant_add_mul_left (Polynomial.C (-6 : ℤ))
        (3 * Polynomial.X ^ 2) Polynomial.X 3 2
        (by rw [Polynomial.natDegree_X]) (by compute_degree!)
      have h3 := Polynomial.resultant_add_left_deg (Polynomial.C (-6 : ℤ))
        (3 * Polynomial.X ^ 2) 0 2 3 (by rw [Polynomial.natDegree_C])
      have hc2 : (3 * Polynomial.X ^ 2 : Polynomial ℤ).coeff 2 = 3 := by
        rw [Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow_self, mul_one]
      rw [h2, show (3 : ℕ) = 0 + 3 by rfl, h3, hc2] at h1
      simpa only [show (-1 : ℤ) ^ (2 * 3) = 1 by decide, one_mul,
        show (3 : ℤ) ^ 2 = 9 by decide, show (3 : ℤ) ^ 3 = 27 by decide] using h1.symm
    have hres_c : Polynomial.resultant (Polynomial.C (-6 : ℤ)) (3 * Polynomial.X ^ 2) 0 2 =
        36 := by
      rw [Polynomial.resultant_C_zero_left]
      decide
    rw [hres_c] at hstep1
    omega
  have hnd5 : ¬ ((5 : ℤ) ∣ f.discr) := by rw [hdiscr]; decide
  have hno_root : ∀ x : ZMod 5, x ^ 2 + 3 * x + 4 ≠ 0 := by decide
  have h5z : (5 : ZMod 5) = 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let g1 : Polynomial (ZMod 5) := Polynomial.X + 2
  let g2 : Polynomial (ZMod 5) := Polynomial.X ^ 2 + 3 * Polynomial.X + 4
  have hg1_mon : g1.Monic := by dsimp only [g1]; monicity!
  have hg2_mon : g2.Monic := by dsimp only [g2]; monicity!
  have hg1_irr : Irreducible g1 := by
    have hlin : g1 = Polynomial.X - Polynomial.C (-2 : ZMod 5) := by
      dsimp only [g1]; rw [map_neg, Polynomial.C_ofNat, sub_neg_eq_add]
    rw [hlin]; exact Polynomial.irreducible_X_sub_C _
  have hg2_irr : Irreducible g2 := by
    have hdeg2 : g2.natDegree = 2 := by dsimp only [g2]; compute_degree!
    refine ⟨fun hu => by
        have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
      fun a b hab => ?_⟩
    have ha0 : a ≠ 0 := fun h0 => by rw [h0, zero_mul] at hab; exact hg2_mon.ne_zero hab
    have hb0 : b ≠ 0 := fun h0 => by rw [h0, mul_zero] at hab; exact hg2_mon.ne_zero hab
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← hdeg2, hab, Polynomial.natDegree_mul ha0 hb0]
    by_cases ha : a.natDegree = 0
    · left; rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ fun h0 => ha0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h0, map_zero]))
    · by_cases hb : b.natDegree = 0
      · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ fun h0 => hb0 (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h0, map_zero]))
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have ha_lc : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
        have ha_eq := Polynomial.eq_X_add_C_of_degree_le_one
          (by rw [Polynomial.degree_eq_natDegree ha0, ha1]; exact le_rfl)
        let r : ZMod 5 := -(a.coeff 1)⁻¹ * a.coeff 0
        have hlc1 : a.coeff 1 ≠ 0 := by
          rwa [show a.coeff 1 = a.leadingCoeff by rw [Polynomial.leadingCoeff, ha1]]
        have har : a.eval r = 0 := by
          conv_lhs => rw [ha_eq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, r]
          rw [neg_mul, mul_neg, mul_inv_cancel_left₀ hlc1, neg_add_cancel]
        have hgr : g2.eval r = 0 := by rw [hab, Polynomial.eval_mul, har, zero_mul]
        exact hno_root r (by simpa [g2] using hgr)
  have hfac5 : f.map (Int.castRingHom (ZMod 5)) = g1 * g2 := by
    dsimp only [f, g1, g2]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
    have h5 : (5 : Polynomial (ZMod 5)) = 0 := by
      have h := congrArg Polynomial.C h5z
      simpa only [Polynomial.C_ofNat, map_zero] using h
    linear_combination -(Polynomial.X ^ 2 + 2 * Polynomial.X + 2) * h5
  have hded := dedekind_mod_prime_cycleType f hf_mon (by decide : Nat.Prime 5) hnd5 (r := 2)
    (fun i => if i.val = 0 then g1 else g2)
    (fun i => by fin_cases i <;> simp [hg1_mon, hg2_mon])
    (fun i => by fin_cases i <;> simp [hg1_irr, hg2_irr])
    (by rw [hfac5, Fin.prod_univ_two]; simp)
  dsimp only at hded
  obtain ⟨α, hα_inj, hα_root⟩ := hded.left
  obtain ⟨σ, π, hσ_act, hct⟩ := hded.right α hα_inj hα_root
  have hct2 : π.cycleType = {2} := by
    rw [hct]
    have hd1 : g1.natDegree = 1 := by dsimp only [g1]; compute_degree!
    have hd2 : g2.natDegree = 2 := by dsimp only [g2]; compute_degree!
    have hfr : List.finRange 2 = [0, 1] := by decide
    rw [hfr]; simp [hd1, hd2]
  exact ⟨α, σ, π, hα_inj, hα_root, hσ_act, hct2⟩

-- Full zero-`Real` Abel–Ruffini on `X ^ 5 - X - 1` (ALL 14 conjuncts) AND solvable non-abelian
-- contrast `X ^ 5 - 2` (`FrobeniusGroup20`, ALL 8 conjuncts).
example :
    (quinticIntPoly.map (Int.castRingHom ℚ) = quinticPoly ∧
      quinticIntPoly.discr = 2869 ∧
      2869 = 19 * 151 ∧
      ¬ ((2 : ℤ) ∣ quinticIntPoly.discr) ∧
      ¬ ((3 : ℤ) ∣ quinticIntPoly.discr) ∧
      quinticIntPoly.map (Int.castRingHom (ZMod 2)) =
        (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) ∧
      Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) ∧
      Irreducible (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)) ∧
      Irreducible (quinticIntPoly.map (Int.castRingHom (ZMod 3))) ∧
      Irreducible quinticPoly ∧
      Nonempty ((quinticPoly.SplittingField ≃ₐ[ℚ] quinticPoly.SplittingField) ≃*
        Equiv.Perm (Fin 5)) ∧
      Module.finrank ℚ quinticPoly.SplittingField = 120 ∧
      ¬ Group.IsSolvable (quinticPoly.SplittingField ≃ₐ[ℚ] quinticPoly.SplittingField) ∧
      ¬ IsSolvableByRadicals ℚ quinticPoly) ∧
    (solvableQuinticPoly.natDegree = 5 ∧
      Irreducible solvableQuinticPoly ∧
      Fintype.card FrobeniusGroup20 = 20 ∧
      Nonempty ((solvableQuinticPoly.SplittingField ≃ₐ[ℚ] solvableQuinticPoly.SplittingField) ≃*
        FrobeniusGroup20) ∧
      Module.finrank ℚ solvableQuinticPoly.SplittingField = 20 ∧
      (∃ σ τ : solvableQuinticPoly.SplittingField ≃ₐ[ℚ] solvableQuinticPoly.SplittingField,
        σ * τ ≠ τ * σ) ∧
      Group.IsSolvable
        (solvableQuinticPoly.SplittingField ≃ₐ[ℚ] solvableQuinticPoly.SplittingField) ∧
      IsSolvableByRadicals ℚ solvableQuinticPoly) :=
  ⟨abel_ruffini_quinticPoly_unsolvable, solvableQuinticPoly_solvable_and_f20⟩

/-! ### 2. Standard-axiom audits on all 21 public declarations -/

/--
info: 'Cslib.FieldTheory.AbelRuffiniAndGalois.hilbert_theorem_90_mul_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hilbert_theorem_90_mul_iff

/--
info: 'Cslib.FieldTheory.AbelRuffiniAndGalois.hilbert_theorem_90_add_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hilbert_theorem_90_add_iff

/--
info: 'Cslib.FieldTheory.AbelRuffiniAndGalois.kummer_cyclic_dvd_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kummer_cyclic_dvd_iff

/--
info: 'Cslib.FieldTheory.AbelRuffiniAndGalois.kummer_prime_irred_and_cyclic_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kummer_prime_irred_and_cyclic_iff

/--
info: 'Cslib.FieldTheory.AbelRuffiniAndGalois.artinSchreierPoly'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms artinSchreierPoly

/--
info: 'Cslib.FieldTheory.AbelRuffiniAndGalois.artinSchreierPoly_dichotomy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms artinSchreierPoly_dichotomy

/--
info: 'Cslib.FieldTheory.AbelRuffiniAndGalois.artin_schreier_cyclic_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms artin_schreier_cyclic_iff

/--
info: 'Cslib.FieldTheory.AbelRuffiniAndGalois.IsRadicalIntermediate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsRadicalIntermediate

/--
info: 'Cslib.FieldTheory.AbelRuffiniAndGalois.IsSolvableByRadicals'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsSolvableByRadicals

/--
info: 'Cslib.FieldTheory.AbelRuffiniAndGalois.isSolvable_gal_of_radical'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isSolvable_gal_of_radical

/--
info: 'Cslib.FieldTheory.AbelRuffiniAndGalois.galois_solvableByRadicals_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms galois_solvableByRadicals_iff

/--
info: 'Cslib.FieldTheory.AbelRuffiniAndGalois.isSolvableByRadicals_of_natDegree_le_four'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isSolvableByRadicals_of_natDegree_le_four

/--
info: 'Cslib.FieldTheory.AbelRuffiniAndGalois.dedekind_mod_prime_cycleType'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dedekind_mod_prime_cycleType

/--
info: 'Cslib.FieldTheory.AbelRuffiniAndGalois.quinticIntPoly'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quinticIntPoly

/--
info: 'Cslib.FieldTheory.AbelRuffiniAndGalois.quinticPoly'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quinticPoly

/--
info: 'Cslib.FieldTheory.AbelRuffiniAndGalois.abel_ruffini_quinticPoly_unsolvable'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abel_ruffini_quinticPoly_unsolvable

/--
info: 'Cslib.FieldTheory.AbelRuffiniAndGalois.FrobeniusGroup20'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FrobeniusGroup20

/--
info: 'Cslib.FieldTheory.AbelRuffiniAndGalois.instFintypeFrobeniusGroup20'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms instFintypeFrobeniusGroup20

/--
info: 'Cslib.FieldTheory.AbelRuffiniAndGalois.instGroupFrobeniusGroup20'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms instGroupFrobeniusGroup20

/--
info: 'Cslib.FieldTheory.AbelRuffiniAndGalois.solvableQuinticPoly'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms solvableQuinticPoly

/--
info: 'Cslib.FieldTheory.AbelRuffiniAndGalois.solvableQuinticPoly_solvable_and_f20'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms solvableQuinticPoly_solvable_and_f20

end Cslib.FieldTheory.AbelRuffiniAndGalois.Tests
