/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CompositeResiduosity
public import CslibFrontier.Crypto.Computational.CompositeResiduosity.Finite
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.Uniform

/-!
# Concrete security of decisional composite residuosity

This module develops finite-resource concrete security (`Cslib.Crypto.Game.IndistinguishableWithin`
and `Cslib.Crypto.Game.SuccWithin`) on top of the decisional composite residuosity (DCR) games in
`CslibFrontier/Crypto/Computational/CompositeResiduosity.lean` and the fixed-modulus experiments in
`CslibFrontier/Crypto/Computational/CompositeResiduosity/Finite.lean`.

It proves:
* general and halting-time concrete-to-asymptotic bridges (`DCR.of_indistinguishableWithin`,
  `DCR.of_computesInTimeWithin`) to `DCR setup`;
* a concrete DCR-to-factoring reduction (`modulusFactoring_succWithin_of_dcr`) via
  `factorToDCR`;
* exact acceptance probabilities (`1` in `dcrRealExperiment`, `(d.modulus : ℝ≥0∞)⁻¹` in
  `dcrRandomExperiment`, exact advantage `1 - (d.modulus : ℝ≥0)⁻¹`) for the totient-exponentiation
  distinguisher `dcrTotientTest` at every balanced modulus description `d`, plus concrete
  `IndistinguishableWithin` and certified `IsPPTOn` refutations when prime factors are known.

## Main definitions

* `Cslib.Crypto.dcrFiniteDistinguisher`: fixed-modulus totient test `dcrTotientTest` packaged as a
  DCR experiment distinguisher.
* `Cslib.Crypto.dcrTotientDistinguisher`: setup-indexed DCR distinguisher `factorToDCR` driven by
  a candidate factoring map.

## Main results

* `Cslib.Crypto.DCR.of_indistinguishableWithin`: generic concrete-to-asymptotic DCR bridge.
* `Cslib.Crypto.DCR.of_computesInTimeWithin`: length-indexed halting-time bridge to `DCR setup`.
* `Cslib.Crypto.modulusFactoring_succWithin_of_dcr`: concrete DCR-to-factoring reduction step.
* `Cslib.Crypto.eval_dcrRealExperiment_dcrFiniteDistinguisher`,
  `Cslib.Crypto.eval_dcrRandomExperiment_dcrFiniteDistinguisher_true`,
  `Cslib.Crypto.dcrAdvantage_dcrFiniteDistinguisher`: exact fixed-modulus probabilities and
  `1 - (d.modulus : ℝ≥0)⁻¹` advantage for `dcrFiniteDistinguisher`.
* `Cslib.Crypto.isPPTOn_dcrTotientDistinguisher`: `IsPPTOn` certificate for
  `dcrTotientDistinguisher` when `factors` is polynomial-time computable.
* `Cslib.Crypto.not_dcr_indistinguishableWithin_of_factors`: refutes concrete DCR security below
  `1 - (Nmin : ℝ≥0)⁻¹` for any resource predicate admitting `dcrTotientDistinguisher`.
* `Cslib.Crypto.not_dcr_of_polytime_factors`: refutes asymptotic `DCR setup` when prime factors are
  polynomial-time computable.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Paillier Turing.MultiTapeTM BalancedModulus
open scoped NNReal ENNReal

section Bridges

/-- **Concrete-to-asymptotic DCR bridge.** If concrete DCR indistinguishability holds for
`(Within, ε)`, every `IsPPTOn` distinguisher admits a schedule in `PolyResource`, and `ε` is
negligible on every schedule in `PolyResource`, then `DCR setup` holds. -/
theorem DCR.of_indistinguishableWithin {setup : ℕ → PMF BalancedModulus.Desc}
    {Resource : Type*} (PolyResource : (ℕ → Resource) → Prop)
    {Within : ℕ → Resource → (ℕ → ℕ × ℕ → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (h : Game.IndistinguishableWithin (dcrRealGame setup) (dcrRandomGame setup) Within ε)
    (hsched : ∀ distinguisher,
      IsPPTOn encModulusChallengeInput encBool (fun input => distinguisher input.1 input.2) →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) distinguisher)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    DCR setup :=
  Game.IndistinguishableWithin.indistinguishable PolyResource h hsched hneg

/-- **Length-indexed halting-time concrete security implies asymptotic `DCR setup`.** Here the
resource `t : ℕ → ℕ` bounds the halting step count as a function of the encoded challenge length
`|(n, (N, y))|`. -/
theorem DCR.of_computesInTimeWithin {setup : ℕ → PMF BalancedModulus.Desc}
    {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (h : Game.IndistinguishableWithin (dcrRealGame setup) (dcrRandomGame setup)
      (fun _ t D => ComputesInTimeOn encModulusChallengeInput encBool
        (fun input => t (encModulusChallengeInput input).length)
        (fun input => D input.1 input.2)) ε)
    (hneg : ∀ t : ℕ → ℕ, PolynomiallyBounded t → Negligible (fun n => ε n t)) :
    DCR setup := by
  intro D hD
  obtain ⟨s, hs, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hD
  obtain ⟨c, d, hle⟩ := hs.exists_le
  let t : ℕ → ℕ := fun len => c * (len + 1) ^ d
  have ht : PolynomiallyBounded t :=
    (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 1)).pow d)
  refine negligible_of_le (hneg t ht) fun n => ?_
  exact h n t D (hcomp.mono fun input => hle input)

/-- **Concrete DCR-to-factoring reduction.** Under any resource mapping `mapRes` showing that
running `factorToDCR F` fits inside `DCRWithin n (mapRes n r)` whenever `F` fits inside
`FactorWithin n r`, concrete DCR indistinguishability with bound `ε` implies concrete factoring
`SuccWithin` security with bound `2 * ε`. -/
theorem modulusFactoring_succWithin_of_dcr {setup : ℕ → PMF BalancedModulus.Desc}
    {DCRResource FactorResource : Type*}
    {DCRWithin : ℕ → DCRResource → (ℕ → ℕ × ℕ → ProbComp Bool) → Prop}
    {FactorWithin : ℕ → FactorResource → (ℕ → ℕ → ProbComp (ℕ × ℕ)) → Prop}
    {ε : ℕ → DCRResource → ℝ≥0}
    (hdcr : Game.IndistinguishableWithin (dcrRealGame setup) (dcrRandomGame setup) DCRWithin ε)
    (mapRes : ℕ → FactorResource → DCRResource)
    (hwithin : ∀ n r F, FactorWithin n r F → DCRWithin n (mapRes n r) (factorToDCR F)) :
    Game.SuccWithin (modulusFactoringGame (fun k => (setup k).map BalancedModulus.Desc.modulus))
      FactorWithin (fun n r => 2 * ε n (mapRes n r)) := by
  intro n r F hw
  exact (succProbability_modulusFactoringGame_le_two_mul_advantage_dcrGame setup F n).trans
    (mul_le_mul_of_nonneg_left (hdcr n (mapRes n r) (factorToDCR F) (hwithin n r F hw)) zero_le)

end Bridges

section TotientAttack

/-- Fixed-modulus totient distinguisher for `dcrRealExperiment` and `dcrRandomExperiment`: tests
`dcrTotientTest d.modulus y.val d.p d.q`. -/
def dcrFiniteDistinguisher (d : BalancedModulus.Desc) : (ZMod (d.modulus ^ 2))ˣ → Experiment :=
  fun y => pure (dcrTotientTest d.modulus (y : ZMod (d.modulus ^ 2)).val d.p d.q)

/-- Setup-indexed DCR distinguisher driving `factorToDCR` with a deterministic candidate factoring
map `factors : ℕ → ℕ → ℕ × ℕ`. -/
def dcrTotientDistinguisher (factors : ℕ → ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ → ProbComp Bool :=
  factorToDCR (fun n N => pure (factors n N))

private theorem powSelfHom_pow_totient_eq_one (N : ℕ) (r : (ZMod N)ˣ) :
    powSelfHom N r ^ N.totient = 1 := by
  ext
  have hr : ((r : ZMod N).val).Coprime N := ZMod.val_coe_unit_coprime r
  have h := Paillier.one_add_pow_mul_pow_pow_totient (N := N) (r := (r : ZMod N).val) 0 hr
  simp only [pow_zero, one_mul, zero_mul, Nat.cast_zero, add_zero] at h
  simpa only [Units.val_pow_eq_pow_val, powSelfHom_apply, coe_liftUnit, Units.val_one] using h

private theorem dcrTotientTest_desc_eq_decide (d : BalancedModulus.Desc)
    (y : (ZMod (d.modulus ^ 2))ˣ) {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hab : a * b = d.modulus) :
    dcrTotientTest d.modulus (y : ZMod (d.modulus ^ 2)).val a b =
      decide (y ^ d.modulus.totient = 1) := by
  have hN0 : d.modulus ≠ 0 := NeZero.ne d.modulus
  have h1 : 1 < d.modulus ^ 2 := one_lt_pow₀ d.one_lt_modulus two_ne_zero
  have htot : (a - 1) * (b - 1) = d.modulus.totient := by
    rw [← d.totient_eq]
    rcases mul_eq_mul_primes_cases d.property.prime_fst d.property.prime_snd ha hb hab with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact mul_comm _ _
  have hpow : (y : ZMod (d.modulus ^ 2)).val ^ d.modulus.totient % d.modulus ^ 2 = 1 ↔
      y ^ d.modulus.totient = 1 := by
    rw [← Nat.mod_eq_of_lt h1]
    change ((y : ZMod (d.modulus ^ 2)).val ^ d.modulus.totient ≡ 1 [MOD d.modulus ^ 2]) ↔ _
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, ZMod.natCast_zmod_val,
      ← Units.val_pow_eq_pow_val, Units.ext_iff, Units.val_one]
  unfold dcrTotientTest
  simp only [hN0, ↓reduceIte, ha, hb, hab, true_and, htot, hpow]

private theorem pow_totient_unitsEquiv_eq_one_iff (d : BalancedModulus.Desc)
    (p : Multiplicative (ZMod d.modulus) × (ZMod d.modulus)ˣ) :
    Paillier.unitsEquiv d.modulus d.coprime_totient p ^ d.modulus.totient = 1 ↔ p.1 = 1 := by
  let e := Paillier.unitsEquiv d.modulus d.coprime_totient
  change (Paillier.oneAddPowHom d.modulus p.1 * Paillier.powSelfHom d.modulus p.2) ^
    d.modulus.totient = 1 ↔ p.1 = 1
  simp only [mul_pow, powSelfHom_pow_totient_eq_one, mul_one]
  refine ⟨fun hpow => ?_, fun h1 => by rw [h1, map_one, one_pow]⟩
  have hdvdN : orderOf (Paillier.oneAddPowHom d.modulus p.1) ∣ d.modulus := by
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [Paillier.oneAddPowHom_apply, ← pow_mul, mul_comm, pow_mul, Paillier.oneAddUnit,
      Units.pow_ofPowEqOne, one_pow]
  have h1 : Paillier.oneAddPowHom d.modulus p.1 = 1 := orderOf_eq_one_iff.mp <|
    Nat.eq_one_of_dvd_coprimes d.coprime_totient hdvdN (orderOf_dvd_of_pow_eq_one hpow)
  have hinj : e (p.1, 1) = e (1, 1) := by
    change Paillier.oneAddPowHom d.modulus p.1 * Paillier.powSelfHom d.modulus 1 =
      Paillier.oneAddPowHom d.modulus 1 * Paillier.powSelfHom d.modulus 1
    rw [h1, map_one, map_one]
  exact congrArg Prod.fst (e.injective hinj)

private theorem card_filter_pow_totient_eq_one (d : BalancedModulus.Desc) :
    (Finset.univ.filter fun y : (ZMod (d.modulus ^ 2))ˣ =>
      y ^ d.modulus.totient = 1).card = Fintype.card (ZMod d.modulus)ˣ := by
  let e := Paillier.unitsEquiv d.modulus d.coprime_totient
  rw [← Finset.card_univ]
  refine (Finset.card_bij (fun b _ => e (1, b))
    (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (pow_totient_unitsEquiv_eq_one_iff d (1, b)).mpr rfl⟩)
    (fun _ _ _ _ h => congrArg Prod.snd (e.injective h)) fun y hy => ?_).symm
  have hp1 : (e.symm y).1 = 1 := by
    refine (pow_totient_unitsEquiv_eq_one_iff d (e.symm y)).mp ?_
    rw [e.apply_symm_apply]
    exact (Finset.mem_filter.mp hy).2
  refine ⟨(e.symm y).2, Finset.mem_univ _, ?_⟩
  rw [← hp1, Prod.mk.eta, e.apply_symm_apply]

/-- In `dcrRealExperiment`, `dcrFiniteDistinguisher d` always outputs `true` (reusing
`eval_dcrRealExperiment`). -/
theorem eval_dcrRealExperiment_dcrFiniteDistinguisher (d : BalancedModulus.Desc) :
    ProbComp.eval (dcrRealExperiment d.modulus (dcrFiniteDistinguisher d)) = PMF.pure true := by
  rw [eval_dcrRealExperiment]
  refine PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
  rw [dcrFiniteDistinguisher, ProbComp.eval_pure,
    dcrTotientTest_desc_eq_decide d _
      (Nat.lt_trans Nat.one_lt_two d.property.two_lt_fst)
      (Nat.lt_trans Nat.one_lt_two d.property.two_lt_snd) rfl,
    powSelfHom_pow_totient_eq_one]
  simp

/-- In `dcrRandomExperiment`, `dcrFiniteDistinguisher d` outputs `true` with exact probability
`(d.modulus : ℝ≥0∞)⁻¹`. -/
theorem eval_dcrRandomExperiment_dcrFiniteDistinguisher_true (d : BalancedModulus.Desc) :
    ProbComp.eval (dcrRandomExperiment d.modulus (dcrFiniteDistinguisher d)) true =
      (d.modulus : ℝ≥0∞)⁻¹ := by
  have he := Fintype.card_congr (Paillier.unitsEquiv d.modulus d.coprime_totient).toEquiv
  rw [Fintype.card_prod, Fintype.card_congr Multiplicative.toAdd, ZMod.card] at he
  have hphi_ne : (Fintype.card (ZMod d.modulus)ˣ : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hN_ne : (d.modulus : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d.modulus)
  have hcard := card_filter_pow_totient_eq_one d
  simp only [dcrRandomExperiment, dcrFiniteDistinguisher, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, dcrTotientTest_desc_eq_decide d _
      (Nat.lt_trans Nat.one_lt_two d.property.two_lt_fst)
      (Nat.lt_trans Nat.one_lt_two d.property.two_lt_snd) rfl,
    PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, eq_comm (a := true),
    decide_eq_true_eq, tsum_fintype, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, ← he, Nat.cast_mul]
  rw [hcard, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inr hphi_ne),
    ← mul_assoc, mul_comm (Fintype.card _ : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel hphi_ne (ENNReal.natCast_ne_top _), mul_one]

/-- At any balanced modulus description `d`, `dcrFiniteDistinguisher d` has exact DCR advantage
`1 - (d.modulus : ℝ≥0)⁻¹`. -/
theorem dcrAdvantage_dcrFiniteDistinguisher (d : BalancedModulus.Desc) :
    dcrAdvantage d.modulus (dcrFiniteDistinguisher d) = 1 - (d.modulus : ℝ≥0)⁻¹ := by
  have hle : (d.modulus : ℝ≥0)⁻¹ ≤ 1 := by
    have h1 : (1 : ℝ≥0) ≤ d.modulus := by exact_mod_cast d.one_lt_modulus.le
    exact inv_le_one_of_one_le₀ h1
  have hrand : Game.succProbability
      (ProbComp.eval (dcrRandomExperiment d.modulus (dcrFiniteDistinguisher d))) =
      (d.modulus : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, eval_dcrRandomExperiment_dcrFiniteDistinguisher_true,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  rw [dcrAdvantage, Experiment.advantage, eval_dcrRealExperiment_dcrFiniteDistinguisher,
    Game.advantage, Game.succProbability]
  simp only [PMF.pure_apply, ite_true, ENNReal.toNNReal_one, hrand, NNReal.nndist_eq,
    tsub_eq_zero_iff_le.mpr hle, max_eq_left zero_le]

/-- `dcrTotientDistinguisher factors` is `IsPPTOn` whenever `factors` is computable in polynomial
time from the unary security parameter and binary modulus. -/
theorem isPPTOn_dcrTotientDistinguisher {factors : ℕ → ℕ → ℕ × ℕ}
    (hf : ComputableInPolyTime (fun p : ℕ × ℕ => factors p.1 p.2)
      (encProd encUnary encNat) (encProd encNat encNat)) :
    IsPPTOn encModulusChallengeInput encBool
      (fun input => dcrTotientDistinguisher factors input.1 input.2) :=
  isPPTOn_factorToDCR hf.isPPTOn

/-- On `dcrRealGame`, `dcrTotientDistinguisher factors` returns `true` with probability `1`
whenever `factors n d.modulus` returns nontrivial factors of `d.modulus` on every `d` in the
support of `setup n`. -/
theorem dcrRealGame_dcrTotientDistinguisher (setup : ℕ → PMF BalancedModulus.Desc)
    (factors : ℕ → ℕ → ℕ × ℕ) (n : ℕ)
    (hfac : ∀ d ∈ (setup n).support, 1 < (factors n d.modulus).1 ∧
      1 < (factors n d.modulus).2 ∧ (factors n d.modulus).1 * (factors n d.modulus).2 = d.modulus) :
    dcrRealGame setup (dcrTotientDistinguisher factors) n = PMF.pure true := by
  rw [dcrTotientDistinguisher, dcrRealGame_factorToDCR]
  refine PMF.bind_eq_pure_of_forall_mem_support fun N hN => ?_
  rw [PMF.mem_support_map_iff] at hN
  obtain ⟨d, hd, rfl⟩ := hN
  obtain ⟨ha, hb, hab⟩ := hfac d hd
  simp [ProbComp.eval_pure, ha, hb, hab]

/-- In `dcrRandomGame`, `dcrTotientDistinguisher factors` outputs `true` with exact probability
`∑' d, setup n d * (d.modulus : ℝ≥0∞)⁻¹` when `factors` returns nontrivial factors of every
supported modulus. -/
theorem dcrRandomGame_dcrTotientDistinguisher_apply_true
    (setup : ℕ → PMF BalancedModulus.Desc) (factors : ℕ → ℕ → ℕ × ℕ) (n : ℕ)
    (hfac : ∀ d ∈ (setup n).support, 1 < (factors n d.modulus).1 ∧
      1 < (factors n d.modulus).2 ∧ (factors n d.modulus).1 * (factors n d.modulus).2 = d.modulus) :
    dcrRandomGame setup (dcrTotientDistinguisher factors) n true =
      ∑' d : BalancedModulus.Desc, setup n d * (d.modulus : ℝ≥0∞)⁻¹ := by
  simp only [dcrRandomGame, Game.withSetup, dcrTotientDistinguisher, factorToDCR,
    dcrRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.pure_bind, PMF.bind_apply]
  refine tsum_congr fun d => ?_
  by_cases hd : d ∈ (setup n).support
  · obtain ⟨ha, hb, hab⟩ := hfac d hd
    have heq : (fun y : (ZMod (d.modulus ^ 2))ˣ =>
        PMF.pure (dcrTotientTest d.modulus (y : ZMod (d.modulus ^ 2)).val
          (factors n d.modulus).1 (factors n d.modulus).2) true) =
        fun y : (ZMod (d.modulus ^ 2))ˣ =>
          PMF.pure (dcrTotientTest d.modulus (y : ZMod (d.modulus ^ 2)).val d.p d.q) true := by
      funext y
      rw [dcrTotientTest_desc_eq_decide d y ha hb hab,
        dcrTotientTest_desc_eq_decide d y
          (Nat.lt_trans Nat.one_lt_two d.property.two_lt_fst)
          (Nat.lt_trans Nat.one_lt_two d.property.two_lt_snd) rfl]
    have hrand := eval_dcrRandomExperiment_dcrFiniteDistinguisher_true d
    simp only [dcrRandomExperiment, dcrFiniteDistinguisher, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_apply] at hrand
    congr 1
    exact (tsum_congr fun y => congrArg (fun p => (PMF.uniformOfFintype _ y) * p)
      (congrFun heq y)).trans hrand
  · have h0 : setup n d = 0 := by_contra fun hne => hd ((PMF.mem_support_iff _ _).mpr hne)
    simp [h0]

/-- When every supported modulus at security parameter `n` is at least `Nmin > 0`,
`dcrTotientDistinguisher factors` outputs `true` in `dcrRandomGame` with probability at most
`(Nmin : ℝ≥0)⁻¹`. -/
theorem succProbability_dcrRandomGame_dcrTotientDistinguisher_le
    (setup : ℕ → PMF BalancedModulus.Desc) (factors : ℕ → ℕ → ℕ × ℕ) (n Nmin : ℕ)
    (hNmin : 0 < Nmin) (hle : ∀ d ∈ (setup n).support, Nmin ≤ d.modulus)
    (hfac : ∀ d ∈ (setup n).support, 1 < (factors n d.modulus).1 ∧
      1 < (factors n d.modulus).2 ∧ (factors n d.modulus).1 * (factors n d.modulus).2 = d.modulus) :
    Game.succProbability (dcrRandomGame setup (dcrTotientDistinguisher factors) n) ≤
      (Nmin : ℝ≥0)⁻¹ := by
  have hsum : dcrRandomGame setup (dcrTotientDistinguisher factors) n true ≤
      (Nmin : ℝ≥0∞)⁻¹ := by
    rw [dcrRandomGame_dcrTotientDistinguisher_apply_true setup factors n hfac]
    calc ∑' d : BalancedModulus.Desc, setup n d * (d.modulus : ℝ≥0∞)⁻¹
      _ ≤ ∑' d : BalancedModulus.Desc, setup n d * (Nmin : ℝ≥0∞)⁻¹ := by
          refine tsum_le_tsum fun d => ?_
          by_cases hd : d ∈ (setup n).support
          · refine mul_le_mul_of_nonneg_left ?_ zero_le
            exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hle d hd))
          · have h0 : setup n d = 0 := by_contra fun hne => hd ((PMF.mem_support_iff _ _).mpr hne)
            simp [h0]
      _ = (∑' d : BalancedModulus.Desc, setup n d) * (Nmin : ℝ≥0∞)⁻¹ := ENNReal.tsum_mul_right
      _ = (Nmin : ℝ≥0∞)⁻¹ := by rw [(setup n).tsum_coe, one_mul]
  simpa [Game.succProbability, ENNReal.toNNReal_inv] using
    ENNReal.toNNReal_mono (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hNmin.ne')) hsum

/-- **Lower bound on DCR advantage of `dcrTotientDistinguisher`.** When `factors n d.modulus`
factors every supported modulus and every supported modulus is at least `Nmin > 0`, the DCR
distinguishing advantage of `dcrTotientDistinguisher factors` at parameter `n` is at least
`1 - (Nmin : ℝ≥0)⁻¹`. -/
theorem advantage_dcrTotientDistinguisher_ge
    (setup : ℕ → PMF BalancedModulus.Desc) (factors : ℕ → ℕ → ℕ × ℕ) (n Nmin : ℕ)
    (hNmin : 0 < Nmin) (hle : ∀ d ∈ (setup n).support, Nmin ≤ d.modulus)
    (hfac : ∀ d ∈ (setup n).support, 1 < (factors n d.modulus).1 ∧
      1 < (factors n d.modulus).2 ∧ (factors n d.modulus).1 * (factors n d.modulus).2 = d.modulus) :
    1 - (Nmin : ℝ≥0)⁻¹ ≤
      Game.advantage (dcrRealGame setup (dcrTotientDistinguisher factors) n)
        (dcrRandomGame setup (dcrTotientDistinguisher factors) n) := by
  have hreal : Game.succProbability
      (dcrRealGame setup (dcrTotientDistinguisher factors) n) = 1 := by
    rw [dcrRealGame_dcrTotientDistinguisher setup factors n hfac, Game.succProbability]
    simp [PMF.pure_apply]
  have hrand := succProbability_dcrRandomGame_dcrTotientDistinguisher_le
    setup factors n Nmin hNmin hle hfac
  rw [Game.advantage, hreal, NNReal.nndist_eq]
  exact le_trans (tsub_le_tsub_left hrand 1) (le_max_left _ _)

/-- **Concrete DCR refutation from prime-factor recovery.** Over any resource predicate `Within`
admitting `dcrTotientDistinguisher factors` at `(n, r)`, concrete DCR indistinguishability fails for
any error budget `ε n r < 1 - (Nmin : ℝ≥0)⁻¹`. -/
theorem not_dcr_indistinguishableWithin_of_factors {setup : ℕ → PMF BalancedModulus.Desc}
    {Resource : Type*} {Within : ℕ → Resource → (ℕ → ℕ × ℕ → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (factors : ℕ → ℕ → ℕ × ℕ) (n Nmin : ℕ) (r : Resource)
    (hNmin : 0 < Nmin) (hle : ∀ d ∈ (setup n).support, Nmin ≤ d.modulus)
    (hfac : ∀ d ∈ (setup n).support, 1 < (factors n d.modulus).1 ∧
      1 < (factors n d.modulus).2 ∧ (factors n d.modulus).1 * (factors n d.modulus).2 = d.modulus)
    (hw : Within n r (dcrTotientDistinguisher factors))
    (hε : ε n r < 1 - (Nmin : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin (dcrRealGame setup) (dcrRandomGame setup) Within ε := by
  intro hind
  have hbad := (advantage_dcrTotientDistinguisher_ge setup factors n Nmin hNmin hle hfac).trans
    (hind n r (dcrTotientDistinguisher factors) hw)
  exact not_lt_of_ge hbad hε

/-- **Asymptotic DCR refutation from polynomial-time prime factorization.** If a polynomial-time
algorithm `factors` factors every supported modulus `d` of `setup n`, then
`dcrTotientDistinguisher factors` is `IsPPTOn` (`isPPTOn_dcrTotientDistinguisher`) and achieves
advantage at least `8 / 9` at every parameter `n` (since every valid odd balanced modulus exceeds
`9`), refuting `DCR setup`. -/
theorem not_dcr_of_polytime_factors {setup : ℕ → PMF BalancedModulus.Desc}
    {factors : ℕ → ℕ → ℕ × ℕ}
    (hf : ComputableInPolyTime (fun p : ℕ × ℕ => factors p.1 p.2)
      (encProd encUnary encNat) (encProd encNat encNat))
    (hfac : ∀ n, ∀ d ∈ (setup n).support, 1 < (factors n d.modulus).1 ∧
      1 < (factors n d.modulus).2 ∧ (factors n d.modulus).1 * (factors n d.modulus).2 = d.modulus) :
    ¬ DCR setup := by
  intro hdcr
  have hneg := hdcr (dcrTotientDistinguisher factors) (isPPTOn_dcrTotientDistinguisher hf)
  have hge : ∀ n, (8 / 9 : ℝ≥0) ≤
      Game.advantage (dcrRealGame setup (dcrTotientDistinguisher factors) n)
        (dcrRandomGame setup (dcrTotientDistinguisher factors) n) := fun n => by
    have hnine : ∀ d ∈ (setup n).support, 9 ≤ d.modulus := fun d _ => by
      have hp : 3 ≤ d.p := d.property.two_lt_fst
      have hq : 3 ≤ d.q := d.property.two_lt_snd
      change 9 ≤ d.p * d.q
      nlinarith
    have hadv := advantage_dcrTotientDistinguisher_ge setup factors n 9 (by norm_num) hnine (hfac n)
    have hconst : (1 : ℝ≥0) - (9 : ℝ≥0)⁻¹ = 8 / 9 :=
      NNReal.eq (by rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]; norm_num)
    exact hconst ▸ hadv
  exact not_negligible_of_eventually_ge (c := (8 / 9 : ℝ≥0)) (by norm_num)
    (Filter.Eventually.of_forall hge) hneg

end TotientAttack

end Cslib.Crypto
