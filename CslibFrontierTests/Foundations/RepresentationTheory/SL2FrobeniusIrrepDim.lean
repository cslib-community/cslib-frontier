/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.RepresentationTheory.SL2FrobeniusIrrepDim
import Mathlib.Data.Rat.Defs
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.NormNum

/-!
# Concrete Finite Witnesses, Cross-Characteristic Tests, and Axiom Guards for `SL₂(F)` Frobenius
Irrep Dimensions

Strict `module` plain-`import` client checks (`0` exported user declarations) verifying:
* strictly zero `Real` and zero `Complex` dependency (`assert_not_exists Real`,
  `assert_not_exists Complex`);
* concrete finite non-vacuity witnesses confirming all hypotheses are simultaneously satisfiable
  over `AlgebraicClosure ℚ` for `p ∈ {3, 5, 7, 11, 13}` (both `p ≡ 3 (mod 4)` and `p ≡ 1 (mod 4)`
  regimes), non-prime prime-power `SL₂(𝔽₉)` (`GaloisField 3 2`), and cross-characteristic
  `AlgebraicClosure (ZMod 3)` for `SL₂(𝔽₇)` (`3 ∣ 7 - 1`);
* explicit boundary checks separating `p = 5` (`D_faith = 2 ≠ (5 + 1) / 2`) and `p = 7`
  (`D_nt = 3 < 4 = D_faith`), direct central-sign rigidity witnesses at `p = 5` and `p = 7`,
  negative `#guard_msgs` checks rejecting `p = 2` and `5 % 4 = 3`, and `#print axioms` guards
  confirming strictly `[propext, Classical.choice, Quot.sound]`.
-/

assert_not_exists Real
assert_not_exists Complex

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.RepresentationTheory.SL2FrobeniusIrrepDim

open Cslib.RepresentationTheory

abbrev Qbar := AlgebraicClosure ℚ
abbrev F3bar := AlgebraicClosure (ZMod 3)

instance : Fact (Nat.Prime 3) := ⟨by decide⟩
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩
instance : Fact (Nat.Prime 11) := ⟨by decide⟩
instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-! ### 1. Concrete Finite Prime-Field Witnesses over `AlgebraicClosure ℚ` -/

/-- `SL₂(𝔽₃)` (`3 ≡ 3 (mod 4)`): `D_nt = 1`, `D_faith = 2`, `D_even = 1`. -/
theorem sl2_f3_min_irrep_dims :
    sl2MinNontrivialIrrepDim Qbar (ZMod 3) = 1 ∧
    sl2MinFaithfulIrrepDim Qbar (ZMod 3) = 2 ∧
    sl2MinEvenNontrivialIrrepDim Qbar (ZMod 3) = 1 := by
  have h := frobenius_sl2_zmod_min_irrep_dims Qbar 3 (by decide)
  simpa only [show (3 - 1) / 2 = 1 by decide, show (3 + 1) / 2 = 2 by decide,
    show 3 % 4 = 3 by decide, show (3 % 4 = 1) = False by decide, ↓reduceIte,
    Nat.cast_one, Nat.cast_ofNat] using h

/-- `SL₂(𝔽₅)` (`5 ≡ 1 (mod 4)`): `D_nt = 2`, `D_faith = 2 ≠ 3`, `D_even = 3` (`PSL₂(𝔽₅) ≅ A₅`). -/
theorem sl2_f5_min_irrep_dims :
    sl2MinNontrivialIrrepDim Qbar (ZMod 5) = 2 ∧
    sl2MinFaithfulIrrepDim Qbar (ZMod 5) = 2 ∧
    sl2MinEvenNontrivialIrrepDim Qbar (ZMod 5) = 3 := by
  have h := frobenius_sl2_zmod_min_irrep_dims Qbar 5 (by decide)
  simpa only [show (5 - 1) / 2 = 2 by decide, show (5 + 1) / 2 = 3 by decide,
    show (5 % 4 = 3) = False by decide, show 5 % 4 = 1 by decide, ↓reduceIte,
    Nat.cast_ofNat] using h

/-- Sharp boundary separation at `p = 5`: `D_faith(SL₂(𝔽₅)) = 2 ≠ (5 + 1) / 2 = 3`. -/
theorem sl2_f5_faithful_ne_half_add_one :
    sl2MinFaithfulIrrepDim Qbar (ZMod 5) ≠ (((5 + 1) / 2 : ℕ) : ℕ∞) := by
  rw [sl2_f5_min_irrep_dims.2.1]
  norm_num

/-- `SL₂(𝔽₇)` (`7 ≡ 3 (mod 4)`): `D_nt = 3`, `D_faith = 4`, `D_even = 3`. -/
theorem sl2_f7_min_irrep_dims :
    sl2MinNontrivialIrrepDim Qbar (ZMod 7) = 3 ∧
    sl2MinFaithfulIrrepDim Qbar (ZMod 7) = 4 ∧
    sl2MinEvenNontrivialIrrepDim Qbar (ZMod 7) = 3 := by
  have h := frobenius_sl2_zmod_min_irrep_dims Qbar 7 (by decide)
  simpa only [show (7 - 1) / 2 = 3 by decide, show (7 + 1) / 2 = 4 by decide,
    show 7 % 4 = 3 by decide, show (7 % 4 = 1) = False by decide, ↓reduceIte,
    Nat.cast_ofNat] using h

/-- `SL₂(𝔽₁₁)` (`11 ≡ 3 (mod 4)`): `D_nt = 5`, `D_faith = 6`, `D_even = 5`. -/
theorem sl2_f11_min_irrep_dims :
    sl2MinNontrivialIrrepDim Qbar (ZMod 11) = 5 ∧
    sl2MinFaithfulIrrepDim Qbar (ZMod 11) = 6 ∧
    sl2MinEvenNontrivialIrrepDim Qbar (ZMod 11) = 5 := by
  have h := frobenius_sl2_zmod_min_irrep_dims Qbar 11 (by decide)
  simpa only [show (11 - 1) / 2 = 5 by decide, show (11 + 1) / 2 = 6 by decide,
    show 11 % 4 = 3 by decide, show (11 % 4 = 1) = False by decide, ↓reduceIte,
    Nat.cast_ofNat] using h

/-- `SL₂(𝔽₁₃)` (`13 ≡ 1 (mod 4)`): `D_nt = 6`, `D_faith = 6`, `D_even = 7`. -/
theorem sl2_f13_min_irrep_dims :
    sl2MinNontrivialIrrepDim Qbar (ZMod 13) = 6 ∧
    sl2MinFaithfulIrrepDim Qbar (ZMod 13) = 6 ∧
    sl2MinEvenNontrivialIrrepDim Qbar (ZMod 13) = 7 := by
  have h := frobenius_sl2_zmod_min_irrep_dims Qbar 13 (by decide)
  simpa only [show (13 - 1) / 2 = 6 by decide, show (13 + 1) / 2 = 7 by decide,
    show (13 % 4 = 3) = False by decide, show 13 % 4 = 1 by decide, ↓reduceIte,
    Nat.cast_ofNat] using h

/-- Non-prime prime-power witness `SL₂(𝔽₉)` (`9 = 3² ≡ 1 (mod 4)`): `D_nt = 4`, `D_faith = 4`,
and `D_even = 5` (matching `PSL₂(𝔽₉) ≅ A₆`). -/
theorem sl2_f9_min_irrep_dims :
    sl2MinNontrivialIrrepDim Qbar (GaloisField 3 2) = 4 ∧
    sl2MinFaithfulIrrepDim Qbar (GaloisField 3 2) = 4 ∧
    sl2MinEvenNontrivialIrrepDim Qbar (GaloisField 3 2) = 5 := by
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  have hchar3 : CharP (GaloisField 3 2) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (GaloisField 3 2)).injective 3
  have hrc : ringChar (GaloisField 3 2) = 3 := ringChar.eq (GaloisField 3 2) 3
  have hF : ringChar (GaloisField 3 2) ≠ 2 := by rw [hrc]; decide
  have h3K : (ringChar (GaloisField 3 2) : Qbar) ≠ 0 := by rw [hrc]; norm_num
  have hcard : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · have h := sl2MinNontrivialIrrepDim_eq Qbar (GaloisField 3 2) hF two_ne_zero h3K
    simpa only [hcard, show (9 - 1) / 2 = 4 by decide, Nat.cast_ofNat] using h
  · have h := sl2MinFaithfulIrrepDim_eq Qbar (GaloisField 3 2) hF two_ne_zero h3K
    simpa only [hcard, show (9 % 4 = 3) = False by decide, ↓reduceIte,
      show (9 - 1) / 2 = 4 by decide, Nat.cast_ofNat] using h
  · have h := sl2MinEvenNontrivialIrrepDim_eq Qbar (GaloisField 3 2) hF two_ne_zero h3K
    simpa only [hcard, show 9 % 4 = 1 by decide, ↓reduceIte,
      show (9 + 1) / 2 = 5 by decide, Nat.cast_ofNat] using h

/-! ### 2. Cross-Characteristic Witness (`char K = 3 ∣ 7 - 1`, `char K ∉ {2, 7}`) -/

/-- Non-vacuous cross-characteristic witness: over `AlgebraicClosure (ZMod 3)` (where
`char K = 3 ∣ (7 - 1)` divides `|𝔽₇ˣ|`), `SL₂(𝔽₇)` still has `D_nt = 3`, `D_faith = 4`,
and `D_even = 3`. -/
theorem sl2_f7_cross_char3_min_irrep_dims :
    sl2MinNontrivialIrrepDim F3bar (ZMod 7) = 3 ∧
    sl2MinFaithfulIrrepDim F3bar (ZMod 7) = 4 ∧
    sl2MinEvenNontrivialIrrepDim F3bar (ZMod 7) = 3 := by
  have hF : ringChar (ZMod 7) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hchar3 : CharP F3bar 3 := AlgebraicClosure.instCharP (ZMod 3)
  have h2K : (2 : F3bar) ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ 2 :=
      (CharP.cast_eq_zero_iff F3bar 3 2).mp (by simpa only [Nat.cast_ofNat] using h0)
    omega
  have h7K : (ringChar (ZMod 7) : F3bar) ≠ 0 := by
    rw [ZMod.ringChar_zmod_n]
    intro h0
    have hdvd : 3 ∣ 7 := (CharP.cast_eq_zero_iff F3bar 3 7).mp h0
    omega
  have hcard : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  refine ⟨?_, ?_, ?_⟩
  · have h := sl2MinNontrivialIrrepDim_eq F3bar (ZMod 7) hF h2K h7K
    simpa only [hcard, show (7 - 1) / 2 = 3 by decide, Nat.cast_ofNat] using h
  · have h := sl2MinFaithfulIrrepDim_eq F3bar (ZMod 7) hF h2K h7K
    simpa only [hcard, show 7 % 4 = 3 by decide, ↓reduceIte, show (7 + 1) / 2 = 4 by decide,
      Nat.cast_ofNat] using h
  · have h := sl2MinEvenNontrivialIrrepDim_eq F3bar (ZMod 7) hF h2K h7K
    simpa only [hcard, show (7 % 4 = 1) = False by decide, ↓reduceIte,
      show (7 - 1) / 2 = 3 by decide, Nat.cast_ofNat] using h

/-! ### 3. Universal Faithfulness Criterion & Non-Vacuity of Explicit Weil Witnesses -/

/-- Explicit non-vacuity of `sl2_injective_iff_neg_one_ne_one` on `id` vs the `PSL₂(𝔽₇)`
quotient map. -/
theorem sl2_f7_faithfulness_criterion_witness :
    (∃ ρ : Representation Qbar (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) (Fin 4 → Qbar),
      ρ.IsIrreducible ∧ Function.Injective ρ) ∧
    ¬ Function.Injective
      (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)))) := by
  have hF : ringChar (ZMod 7) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have h7K : (ringChar (ZMod 7) : Qbar) ≠ 0 := by
    rw [ZMod.ringChar_zmod_n]; norm_num
  obtain ⟨ρ, hirred, _, hneg⟩ := exists_sl2_irred_half_add_one (ZMod 7) hF Qbar two_ne_zero h7K
  have hcard : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  have hdim : (Fintype.card (ZMod 7) + 1) / 2 = 4 := by rw [hcard]
  have hneg_ne : ρ (-1) ≠ 1 := by
    simp only [hcard, show 7 % 4 = 3 by decide, ↓reduceIte] at hneg
    intro h1
    have hEq := hneg.symm.trans h1
    let v : Fin ((Fintype.card (ZMod 7) + 1) / 2) → Qbar := fun _ => 1
    have hv := congrFun (LinearMap.congr_fun hEq v) ⟨0, by omega⟩
    simp only [LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply, smul_eq_mul,
      mul_one, v] at hv
    norm_num at hv
  have hinj : Function.Injective ρ := (sl2_injective_iff_neg_one_ne_one hF ρ).mpr hneg_ne
  refine ⟨?_, ?_⟩
  · cases hdim
    exact ⟨ρ, hirred, hinj⟩
  · rw [sl2_injective_iff_neg_one_ne_one hF]
    push Not
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk', Subgroup.mem_center_iff]
    intro g
    rw [mul_neg, mul_one, neg_mul, one_mul]

/-- Direct central-sign rigidity witnesses: every nontrivial `2`-dim `Qbar`-rep of `SL₂(𝔽₅)` has
`ρ (-1) = -1` (hence is faithful), whereas every nontrivial `3`-dim `Qbar`-rep of `SL₂(𝔽₇)` has
`ρ (-1) = 1` (hence factors through `PSL₂(𝔽₇)`). -/
theorem sl2_f5_and_f7_central_sign_rigidity_witness :
    (∀ ρ : Representation Qbar (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) (Fin 2 → Qbar),
      (∃ g, ρ g ≠ 1) → ρ (-1) = -1) ∧
    (∀ ρ : Representation Qbar (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) (Fin 3 → Qbar),
      (∃ g, ρ g ≠ 1) → ρ (-1) = 1) := by
  constructor
  · intro ρ hnt
    have hF : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
    have h5K : (ringChar (ZMod 5) : Qbar) ≠ 0 := by rw [ZMod.ringChar_zmod_n]; norm_num
    have h := sl2_neg_one_of_finrank_eq_half_sub_one hF h5K ρ hnt
      (by rw [Module.finrank_pi, Fintype.card_fin, ZMod.card])
    rw [ZMod.card, show (5 - 1) / 2 - 1 = 1 by decide, pow_one] at h
    refine LinearMap.ext fun v => funext fun i => ?_
    simpa only [LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply, smul_eq_mul,
      neg_mul, one_mul, LinearMap.neg_apply, Pi.neg_apply] using
      congrFun (LinearMap.congr_fun h v) i
  · intro ρ hnt
    have hF : ringChar (ZMod 7) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
    have h7K : (ringChar (ZMod 7) : Qbar) ≠ 0 := by rw [ZMod.ringChar_zmod_n]; norm_num
    have h := sl2_neg_one_of_finrank_eq_half_sub_one hF h7K ρ hnt
      (by rw [Module.finrank_pi, Fintype.card_fin, ZMod.card])
    simpa only [ZMod.card, show (7 - 1) / 2 - 1 = 2 by decide, neg_one_sq, one_smul] using h

/-! ### 4. Negative Boundary Guards & Standard-Axiom Audits -/

-- `p = 2` is rejected by `frobenius_sl2_zmod_min_irrep_dims`.
/--
error: Tactic `decide` proved that the proposition
  2 ≠ 2
is false
-/
#guard_msgs in
example : sl2MinNontrivialIrrepDim Qbar (ZMod 2) = 0 :=
  (frobenius_sl2_zmod_min_irrep_dims Qbar 2 (by decide)).1

-- `p = 5` is rejected by the `q % 4 = 3` faithful lower bound.
/--
error: Tactic `decide` proved that the proposition
  Fintype.card (ZMod 5) % 4 = 3
is false
-/
#guard_msgs in
example (ρ : Representation Qbar (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) (Fin 2 → Qbar))
    (h : ρ (-1) ≠ 1) : 3 ≤ Module.finrank Qbar (Fin 2 → Qbar) :=
  sl2_odd_central_finrank_ge_half_add_one (by decide) (by rw [ZMod.ringChar_zmod_n]; norm_num) ρ h

/--
info: 'Cslib.RepresentationTheory.sl2_injective_iff_neg_one_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.RepresentationTheory.sl2_injective_iff_neg_one_ne_one

/--
info: 'Cslib.RepresentationTheory.sl2_nontrivial_finrank_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.RepresentationTheory.sl2_nontrivial_finrank_ge

/--
info: 'Cslib.RepresentationTheory.sl2_neg_one_of_finrank_eq_half_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.RepresentationTheory.sl2_neg_one_of_finrank_eq_half_sub_one

/--
info: 'Cslib.RepresentationTheory.sl2_odd_central_finrank_ge_half_add_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.RepresentationTheory.sl2_odd_central_finrank_ge_half_add_one

/--
info: 'Cslib.RepresentationTheory.sl2_even_central_nontrivial_finrank_ge_half_add_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.RepresentationTheory.sl2_even_central_nontrivial_finrank_ge_half_add_one

/--
info: 'Cslib.RepresentationTheory.exists_sl2_irred_half_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.RepresentationTheory.exists_sl2_irred_half_sub_one

/--
info: 'Cslib.RepresentationTheory.exists_sl2_irred_half_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.RepresentationTheory.exists_sl2_irred_half_add_one

/--
info: 'Cslib.RepresentationTheory.sl2MinNontrivialIrrepDim_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.RepresentationTheory.sl2MinNontrivialIrrepDim_eq

/--
info: 'Cslib.RepresentationTheory.sl2MinFaithfulIrrepDim_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.RepresentationTheory.sl2MinFaithfulIrrepDim_eq

/--
info: 'Cslib.RepresentationTheory.sl2MinEvenNontrivialIrrepDim_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.RepresentationTheory.sl2MinEvenNontrivialIrrepDim_eq

/--
info: 'Cslib.RepresentationTheory.frobenius_sl2_zmod_min_irrep_dims' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.RepresentationTheory.frobenius_sl2_zmod_min_irrep_dims

end CslibFrontierTests.Foundations.RepresentationTheory.SL2FrobeniusIrrepDim
