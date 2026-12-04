/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Crypto.Computational.Factoring
public import CslibFrontier.Crypto.Computational.NaccacheStern
public import CslibFrontier.Crypto.Game.Experiment
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PPT
import Mathlib.Data.ZMod.Units

/-!
# Decisional higher residuosity assumption

The asymptotic decisional higher-residuosity assumption (`HigherResiduosityHard`) over valid
Naccache–Stern key descriptors (`NaccacheStern.KeyDesc`), together with the reduction showing that
decisional higher residuosity hardness on keys with nontrivial message modulus (`1 < d.sigma`)
implies integer factoring hardness (`ModulusFactoringHard`).

## Main definitions

* `Cslib.Crypto.NaccacheStern.KeyDesc`: bundled valid Naccache–Stern key parameters
  `(p, q, s, gVal)` with `gVal < p * q` coprime to `p * q`.
* `Cslib.Crypto.encHigherResiduosityInput`: canonical binary input `(1^n, ((N, σ, gVal), y))`.
* `Cslib.Crypto.higherResiduosityRealGame`, `Cslib.Crypto.higherResiduosityRandomGame`,
  `Cslib.Crypto.HigherResiduosityHard`: the decisional higher-residuosity games and assumption.
* `Cslib.Crypto.factorToHigherResiduosity`: explicit PPT reduction from higher-residuosity
  distinguishing to integer factoring.

## Main results

* `Cslib.Crypto.HigherResiduosityHard.modulusFactoringHard`: `HigherResiduosityHard` over setups
  with `1 < d.sigma` implies `ModulusFactoringHard`.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

namespace NaccacheStern

/-- Indexing function into a list `s : List ℕ` over `Fin s.length`. -/
abbrev listFactors (s : List ℕ) (i : Fin s.length) : ℕ := s[i]

/-- Validity of Naccache–Stern key parameters `(p, q, s, gVal)`: `gVal < p * q` is coprime to
`p * q` and `(p, q, s, gVal)` satisfies `ValidKey`. -/
structure KeyDesc.Valid (p q : ℕ) (s : List ℕ) (gVal : ℕ) : Prop where
  /-- The canonical generator representative lies below `p * q`. -/
  g_lt : gVal < p * q
  /-- The generator representative is coprime to `p * q`. -/
  g_coprime : gVal.Coprime (p * q)
  /-- The parameters satisfy `NaccacheStern.ValidKey`. -/
  validKey : ValidKey p q s.length (listFactors s) (ZMod.unitOfCoprime gVal g_coprime)

/-- Bundled valid Naccache–Stern key parameters `((p, q), (s, gVal))`. -/
abbrev KeyDesc : Type :=
  { x : (ℕ × ℕ) × (List ℕ × ℕ) // let ((p, q), (s, gVal)) := x; KeyDesc.Valid p q s gVal }

namespace KeyDesc

/-- First prime factor `p`. -/
abbrev p (d : KeyDesc) : ℕ := d.val.1.1

/-- Second prime factor `q`. -/
abbrev q (d : KeyDesc) : ℕ := d.val.1.2

/-- List of message-space prime factors `s`. -/
abbrev s (d : KeyDesc) : List ℕ := d.val.2.1

/-- Canonical natural representative of the public generator `g` in `0 .. p * q - 1`. -/
abbrev gVal (d : KeyDesc) : ℕ := d.val.2.2

/-- Public RSA modulus `N = p * q`. -/
abbrev modulus (d : KeyDesc) : ℕ := d.p * d.q

/-- Message modulus `σ = msgModulus (listFactors d.s)`. -/
abbrev sigma (d : KeyDesc) : ℕ := msgModulus (listFactors d.s)

/-- Computed totient `φ(N) = (p - 1) * (q - 1)`. -/
abbrev totient (d : KeyDesc) : ℕ := totientVal d.p d.q

/-- Public generator as a unit in `(ZMod d.modulus)ˣ`. -/
@[expose] def gen (d : KeyDesc) : (ZMod d.modulus)ˣ :=
  ZMod.unitOfCoprime d.gVal d.property.g_coprime

/-- The modulus is strictly greater than `1`. -/
theorem one_lt_modulus (d : KeyDesc) : 1 < d.modulus := by
  have hp := d.property.validKey.p_prime.one_lt
  have hq := d.property.validKey.q_prime.one_lt
  nlinarith

instance instNeZeroModulus (d : KeyDesc) : NeZero d.modulus :=
  ⟨by have := d.one_lt_modulus; omega⟩

instance instFactOneLtModulus (d : KeyDesc) : Fact (1 < d.modulus) :=
  ⟨d.one_lt_modulus⟩

/-- `d.totient` equals Euler's totient `d.modulus.totient`. -/
theorem totient_eq (d : KeyDesc) : d.totient = d.modulus.totient := by
  have hk := d.property.validKey
  rw [totient, totientVal, modulus,
    Nat.totient_mul ((Nat.coprime_primes hk.p_prime hk.q_prime).mpr hk.p_ne_q),
    Nat.totient_prime hk.p_prime, Nat.totient_prime hk.q_prime]

/-- `d.gen` has canonical natural value `d.gVal`. -/
theorem gen_val (d : KeyDesc) : (d.gen : ZMod d.modulus).val = d.gVal := by
  rw [gen, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt d.property.g_lt]

/-- `d.sigma` equals the list product `d.s.prod`. -/
theorem sigma_eq_prod (d : KeyDesc) : d.sigma = d.s.prod := by
  rw [sigma, msgModulus, ← List.ofFn_eq_map]
  congr 1
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp [listFactors]

/-- `d.sigma` is strictly positive. -/
theorem sigma_pos (d : KeyDesc) : 0 < d.sigma := by
  rw [sigma_eq_prod]
  exact List.prod_pos fun x hx => by
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    exact (d.property.validKey.s_prime ⟨i, hi⟩).pos

end KeyDesc

/-- Encoding of a `KeyDesc` as `((p, q), (s, gVal))`. -/
@[expose] def encKeyDesc : KeyDesc ↪ List Bool :=
  (Function.Embedding.subtype _).trans
    (encProd (encProd encNat encNat) (encProd (encList encNat) encNat))

end NaccacheStern

open NaccacheStern

/-- Encoding of the public key triple `(N, σ, gVal)`. -/
abbrev encPK : (ℕ × ℕ × ℕ) ↪ List Bool :=
  encProd encNat (encProd encNat encNat)

/-- Canonical input encoding `(1^n, ((N, σ, gVal), y))` for the higher-residuosity game. -/
abbrev encHigherResiduosityInput : (ℕ × (ℕ × ℕ × ℕ) × ℕ) ↪ List Bool :=
  encProd encUnary (encProd encPK encNat)

/-- Real higher-residuosity experiment at descriptor `d`: sample a uniform unit `r` modulo
`d.modulus` and pass `r ^ d.sigma` to `D`. -/
@[expose] noncomputable def hrRealExperiment (d : KeyDesc) (D : (ZMod d.modulus)ˣ → Experiment) :
    Experiment := do
  let r ← ProbComp.uniform (ZMod d.modulus)ˣ
  D (r ^ d.sigma)

/-- Random higher-residuosity experiment at descriptor `d`: sample a uniform unit `y` modulo
`d.modulus` and pass `y` to `D`. -/
@[expose] noncomputable def hrRandomExperiment (d : KeyDesc) (D : (ZMod d.modulus)ˣ → Experiment) :
    Experiment := do
  let y ← ProbComp.uniform (ZMod d.modulus)ˣ
  D y

/-- The real decisional higher-residuosity game over setup `setup`. -/
@[expose] noncomputable def higherResiduosityRealGame (setup : ℕ → PMF KeyDesc)
    (distinguisher : ℕ → (ℕ × ℕ × ℕ) × ℕ → ProbComp Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => hrRealExperiment d fun y =>
    distinguisher n ((d.modulus, d.sigma, d.gVal), (y : ZMod d.modulus).val)

/-- The random decisional higher-residuosity game over setup `setup`. -/
@[expose] noncomputable def higherResiduosityRandomGame (setup : ℕ → PMF KeyDesc)
    (distinguisher : ℕ → (ℕ × ℕ × ℕ) × ℕ → ProbComp Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => hrRandomExperiment d fun y =>
    distinguisher n ((d.modulus, d.sigma, d.gVal), (y : ZMod d.modulus).val)

/-- The decisional higher-residuosity assumption relative to a key-descriptor law
`setup : ℕ → PMF KeyDesc`.

This assumption is novel to this library: no local cited source states this exact `(N, σ, gVal)`
higher-residuosity distinguishing game for Naccache–Stern keys drawn from an arbitrary setup law
`setup`. Every uniform strict PPT distinguisher given `(1^n, (N, σ, gVal), y)` has negligible
advantage in distinguishing a uniform `σ`-th residue `r ^ σ` modulo `N` from a uniform unit modulo
`N`. Over setups whose keys satisfy `1 < d.sigma`, `HigherResiduosityHard` implies
`ModulusFactoringHard` (`HigherResiduosityHard.modulusFactoringHard`). -/
@[expose] def HigherResiduosityHard (setup : ℕ → PMF KeyDesc) : Prop :=
  Game.Indistinguishable (higherResiduosityRealGame setup) (higherResiduosityRandomGame setup)
    fun distinguisher => IsPPTOn encHigherResiduosityInput encBool
      (fun input => distinguisher input.1 input.2)

/-! ### Higher-residuosity hardness implies integer factoring hardness -/

/-- Cofactor-exponentiation test for `σ`-th residuosity modulo `N` from candidate factors
`(a, b)` of `N`. -/
@[expose] def hrResidueTest (N σ y a b : ℕ) : Bool :=
  decide (1 < a ∧ 1 < b ∧ a * b = N ∧ 1 < σ ∧ (a - 1) * (b - 1) % σ = 0 ∧
    y ^ ((a - 1) * (b - 1) / σ) % (if N = 0 then 1 else N) = 1)

/-- Explicit PPT reduction from decisional higher-residuosity distinguishing to integer factoring:
run `F n N` to obtain candidate factors `(a, b)` and test `y ^ (φ(N) / σ) ≡ 1 [MOD N]`. -/
@[expose] def factorToHigherResiduosity (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ)
    (input : (ℕ × ℕ × ℕ) × ℕ) : ProbComp Bool := do
  let ((modulus, sigma, _), challenge) := input
  let ab ← F n modulus
  return hrResidueTest modulus sigma challenge ab.1 ab.2

private theorem computableInPolyTime_hrResidueTest {α : Type} {enc : α ↪ List Bool}
    {N σ y a b : α → ℕ}
    (hN : ComputableInPolyTime N enc encNat) (hσ : ComputableInPolyTime σ enc encNat)
    (hy : ComputableInPolyTime y enc encNat) (ha : ComputableInPolyTime a enc encNat)
    (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x => hrResidueTest (N x) (σ x) (y x) (a x) (b x)) enc encBool := by
  unfold hrResidueTest
  have hN_pos : ∀ x, 0 < (if N x = 0 then 1 else N x) := fun x => by
    split_ifs with h0 <;> omega
  have hpow : ComputableInPolyTime
      (fun x => y x ^ ((a x - 1) * (b x - 1) / σ x) % (if N x = 0 then 1 else N x))
      enc encNat :=
    ComputableInPolyTime.binary_powMod hy (by fun_prop) (by fun_prop) hN_pos
  have hcheck : ∀ {r₁ r₂ : α → ℕ}, ComputableInPolyTime r₁ enc encNat →
      ComputableInPolyTime r₂ enc encNat →
      ComputableInPolyTime
        (fun x => decide (1 < a x ∧ 1 < b x ∧ a x * b x = N x ∧ 1 < σ x ∧
          r₁ x = 0 ∧ r₂ x = 1)) enc encBool := fun hr₁ hr₂ => by fun_prop
  exact hcheck (.binary_mod' (.binary_mul' (.binary_sub' ha (.const 1))
    (.binary_sub' hb (.const 1))) hσ) hpow

/-- `factorToHigherResiduosity F` is uniform PPT whenever `F` is uniform PPT. -/
theorem isPPTOn_factorToHigherResiduosity {F : ℕ → ℕ → ProbComp (ℕ × ℕ)}
    (hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun input => F input.1 input.2)) :
    IsPPTOn encHigherResiduosityInput encBool
      (fun input => factorToHigherResiduosity F input.1 input.2) := by
  unfold factorToHigherResiduosity
  have htest := @computableInPolyTime_hrResidueTest
  refine IsPPTOn.bind_with
    (IsPPTOn.preprocess hF
      (prepare := fun input : ℕ × (ℕ × ℕ × ℕ) × ℕ => (input.1, input.2.1.1)) (by fun_prop)) ?_
  ppt

private theorem val_pow_mod_eq_one_iff (d : KeyDesc) (u : (ZMod d.modulus)ˣ) (t : ℕ) :
    (u : ZMod d.modulus).val ^ t % d.modulus = 1 ↔ u ^ t = 1 := by
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
  conv_rhs => rw [← ZMod.natCast_zmod_val (u : ZMod d.modulus), ← Nat.cast_pow,
    ← ZMod.natCast_mod]
  refine ⟨fun h => by rw [h, Nat.cast_one], fun h => ?_⟩
  simpa only [ZMod.val_natCast, Nat.mod_mod, ZMod.val_one] using congrArg ZMod.val h

private theorem pow_sigma_pow_cofactor (d : KeyDesc) (r : (ZMod d.modulus)ˣ) :
    (r ^ d.sigma) ^ (d.totient / d.sigma) = 1 := by
  have htot : (r : (ZMod d.modulus)ˣ) ^ d.totient = 1 := by
    rw [d.totient_eq, ← ZMod.card_units_eq_totient, pow_card_eq_one]
  rw [← pow_mul, Nat.mul_div_cancel' d.property.validKey.sigma_dvd_totient, htot]

private theorem hrResidueTest_eq_decide (d : KeyDesc) (hσ : 1 < d.sigma)
    (u : (ZMod d.modulus)ˣ) (a b : ℕ) :
    hrResidueTest d.modulus d.sigma (u : ZMod d.modulus).val a b =
      decide (1 < a ∧ 1 < b ∧ a * b = d.modulus ∧ u ^ (d.totient / d.sigma) = 1) := by
  have hk := d.property.validKey
  unfold hrResidueTest
  simp only [NeZero.ne d.modulus, ↓reduceIte, decide_eq_decide]
  refine and_congr_right fun ha => and_congr_right fun hb => and_congr_right fun hab => ?_
  have htot : (a - 1) * (b - 1) = d.totient := by
    rcases mul_eq_mul_primes_cases hk.p_prime hk.q_prime ha hb hab with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact mul_comm _ _
  have hmod : d.totient % d.sigma = 0 := Nat.mod_eq_zero_of_dvd hk.sigma_dvd_totient
  rw [htot, hmod, val_pow_mod_eq_one_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨hσ, rfl, h⟩⟩

private theorem two_mul_card_filter_pow_cofactor_eq_one_le (d : KeyDesc) (hσ : 1 < d.sigma) :
    2 * (Finset.univ.filter (fun y : (ZMod d.modulus)ˣ =>
      y ^ (d.totient / d.sigma) = 1)).card ≤ Fintype.card (ZMod d.modulus)ˣ := by
  have hk := d.property.validKey
  set R : Subgroup (ZMod d.modulus)ˣ := (powMonoidHom d.sigma).range
  have hcard : (Finset.univ.filter (fun y : (ZMod d.modulus)ˣ =>
      y ^ (d.totient / d.sigma) = 1)).card = Fintype.card R := by
    rw [← Finset.card_univ]
    refine (Finset.card_bij (fun (y : R) _ => y.val)
      (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      (fun _ _ _ _ h => Subtype.ext h) fun y hy => ?_).symm
    · exact (isSigmaResidue_iff_pow_cofactor_eq_one hk.p_prime hk.q_prime hk.p_ne_q
        hk.sigma_dvd_totient hk.coprime_sigma_cofactor y.val).mp y.property
    · have hres : IsSigmaResidue d.p d.q d.sigma y :=
        (isSigmaResidue_iff_pow_cofactor_eq_one hk.p_prime hk.q_prime hk.p_ne_q
          hk.sigma_dvd_totient hk.coprime_sigma_cofactor y).mpr (Finset.mem_filter.mp hy).2
      exact ⟨⟨y, hres⟩, Finset.mem_univ _, rfl⟩
  have hgen_nmem : d.gen ∉ R := by
    intro hmem
    obtain ⟨r, hr⟩ := hmem
    have hres : IsSigmaResidue d.p d.q d.sigma (enc d.p d.q (listFactors d.s) d.gen 1 1) :=
      ⟨r, by simpa [enc] using hr⟩
    have hdvd : d.sigma ∣ 1 := (enc_isSigmaResidue_iff hk 1 1).mp hres
    have := Nat.le_of_dvd Nat.one_pos hdvd
    omega
  have hne_one : R.index ≠ 1 := fun h1 => hgen_nmem ((Subgroup.index_eq_one.mp h1).symm ▸ trivial)
  have htwo_le : 2 ≤ R.index := by
    have hpos : 0 < R.index := Subgroup.index_pos
    omega
  rw [hcard, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← R.card_mul_index]
  calc 2 * Nat.card R = Nat.card R * 2 := mul_comm _ _
    _ ≤ Nat.card R * R.index := Nat.mul_le_mul_left _ htwo_le

/-- In `higherResiduosityRealGame`, `factorToHigherResiduosity F` succeeds with the exact
distribution of `modulusFactoringGame` on `(setup k).map KeyDesc.modulus`. -/
theorem higherResiduosityRealGame_factorToHigherResiduosity (setup : ℕ → PMF KeyDesc)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ)
    (hσ : ∀ d ∈ (setup n).support, 1 < d.sigma) :
    higherResiduosityRealGame setup (factorToHigherResiduosity F) n =
      modulusFactoringGame (fun k => (setup k).map KeyDesc.modulus) F n := by
  unfold higherResiduosityRealGame Game.withSetup hrRealExperiment
    modulusFactoringGame factorToHigherResiduosity
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def]
  refine PMF.ext fun b => ?_
  simp only [PMF.bind_apply]
  refine tsum_congr fun d => ?_
  by_cases h0 : setup n d = 0
  · simp [h0]
  · simp only [hrResidueTest_eq_decide d (hσ d h0), pow_sigma_pow_cofactor, and_true]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem two_mul_hrRandom_factor_le (d : KeyDesc) (hσ : 1 < d.sigma)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) :
    (2 : ℝ≥0∞) * (∑' a : (ZMod d.modulus)ˣ,
        (PMF.uniformOfFintype (ZMod d.modulus)ˣ) a *
          ∑' ab : ℕ × ℕ, (ProbComp.eval (F n d.modulus)) ab *
            if hrResidueTest d.modulus d.sigma (a : ZMod d.modulus).val ab.1 ab.2 = true
              then 1 else 0) ≤
      ∑' ab : ℕ × ℕ, (ProbComp.eval (F n d.modulus)) ab *
        if decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = d.modulus) = true then 1 else 0 := by
  have hswap : (2 : ℝ≥0∞) * (∑' a : (ZMod d.modulus)ˣ,
      (PMF.uniformOfFintype (ZMod d.modulus)ˣ) a *
        ∑' ab : ℕ × ℕ, (ProbComp.eval (F n d.modulus)) ab *
          if hrResidueTest d.modulus d.sigma (a : ZMod d.modulus).val ab.1 ab.2 = true
            then 1 else 0) =
      ∑' ab : ℕ × ℕ, (ProbComp.eval (F n d.modulus)) ab *
        ((2 : ℝ≥0∞) * ∑' a : (ZMod d.modulus)ˣ,
          (PMF.uniformOfFintype (ZMod d.modulus)ˣ) a *
            if hrResidueTest d.modulus d.sigma (a : ZMod d.modulus).val ab.1 ab.2 = true
              then 1 else 0) := by
    simp_rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun ab => tsum_congr fun a => by ring
  rw [hswap]
  refine tsum_le_tsum fun ab => mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hfac : 1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = d.modulus
  · simp only [hrResidueTest_eq_decide d hσ, hfac.1, hfac.2.1, hfac.2.2, true_and,
      decide_eq_true_eq, ↓reduceIte]
    rw [tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    have hcard_le : ((2 : ℝ≥0∞) * ((Finset.univ.filter (fun y : (ZMod d.modulus)ˣ =>
        y ^ (d.totient / d.sigma) = 1)).card : ℝ≥0∞)) ≤
        (Fintype.card (ZMod d.modulus)ˣ : ℝ≥0∞) := by
      exact_mod_cast two_mul_card_filter_pow_cofactor_eq_one_le d hσ
    calc (2 : ℝ≥0∞) * ((Finset.univ.filter (fun y : (ZMod d.modulus)ˣ =>
          y ^ (d.totient / d.sigma) = 1)).card : ℝ≥0∞) *
          ((Fintype.card (ZMod d.modulus)ˣ : ℝ≥0∞))⁻¹
        ≤ (Fintype.card (ZMod d.modulus)ˣ : ℝ≥0∞) *
          ((Fintype.card (ZMod d.modulus)ˣ : ℝ≥0∞))⁻¹ := by gcongr
      _ ≤ 1 := ENNReal.mul_inv_le_one _
  · have hf : ∀ a : (ZMod d.modulus)ˣ,
        hrResidueTest d.modulus d.sigma (a : ZMod d.modulus).val ab.1 ab.2 = false := fun a => by
      rw [hrResidueTest_eq_decide d hσ]
      exact decide_eq_false fun h => hfac ⟨h.1, h.2.1, h.2.2.1⟩
    simp [hf, hfac]

/-- Twice the success probability of `factorToHigherResiduosity F` in `higherResiduosityRandomGame`
is at most the factoring success probability of `F`. -/
theorem two_mul_succProbability_hrRandomGame_factorToHigherResiduosity_le
    (setup : ℕ → PMF KeyDesc) (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ)
    (hσ : ∀ d ∈ (setup n).support, 1 < d.sigma) :
    2 * Game.succProbability (higherResiduosityRandomGame setup (factorToHigherResiduosity F) n) ≤
      Game.succProbability
        (modulusFactoringGame (fun k => (setup k).map KeyDesc.modulus) F n) := by
  rw [Game.succProbability, Game.succProbability, ← ENNReal.toNNReal_ofNat 2,
    ← ENNReal.toNNReal_mul]
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  unfold higherResiduosityRandomGame Game.withSetup hrRandomExperiment
    modulusFactoringGame factorToHigherResiduosity
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def,
    PMF.bind_apply, PMF.pure_apply, eq_comm (a := true)]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun d => ?_
  by_cases h0 : setup n d = 0
  · simp [h0]
  · rw [mul_left_comm (2 : ℝ≥0∞)]
    exact mul_le_mul_of_nonneg_left (two_mul_hrRandom_factor_le d (hσ d h0) F n) zero_le

/-- The factoring success probability of `F` is at most twice the higher-residuosity
distinguishing advantage of `factorToHigherResiduosity F`. -/
theorem succProbability_modulusFactoringGame_le_two_mul_advantage_hrGame
    (setup : ℕ → PMF KeyDesc) (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ)
    (hσ : ∀ d ∈ (setup n).support, 1 < d.sigma) :
    Game.succProbability
        (modulusFactoringGame (fun k => (setup k).map KeyDesc.modulus) F n) ≤
      2 * Game.advantage (higherResiduosityRealGame setup (factorToHigherResiduosity F) n)
        (higherResiduosityRandomGame setup (factorToHigherResiduosity F) n) := by
  have hrand := two_mul_succProbability_hrRandomGame_factorToHigherResiduosity_le setup F n hσ
  unfold Game.advantage
  rw [higherResiduosityRealGame_factorToHigherResiduosity setup F n hσ, NNReal.nndist_eq]
  set p := Game.succProbability (modulusFactoringGame (fun k => (setup k).map KeyDesc.modulus) F n)
  set q := Game.succProbability
    (higherResiduosityRandomGame setup (factorToHigherResiduosity F) n)
  have hle : q ≤ p := le_trans
    (by simpa using mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ≥0) ≤ 2) zero_le) hrand
  refine (NNReal.coe_le_coe.mp ?_).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le)
  rw [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_sub hle]
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_ofNat] at hrand
  linarith

/-- Integer factoring hardness under `HigherResiduosityHard` when every generated key has
nontrivial message modulus (`1 < d.sigma`). -/
theorem HigherResiduosityHard.modulusFactoringHard {setup : ℕ → PMF KeyDesc}
    (h : HigherResiduosityHard setup)
    (hσ : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, 1 < d.sigma) :
    ModulusFactoringHard (fun n => (setup n).map KeyDesc.modulus) := by
  intro F hF
  refine negligible_of_eventually_le
    ((h (factorToHigherResiduosity F) (isPPTOn_factorToHigherResiduosity hF)).const_mul 2) ?_
  filter_upwards [hσ] with n hn
  exact succProbability_modulusFactoringGame_le_two_mul_advantage_hrGame setup F n hn

end Cslib.Crypto
