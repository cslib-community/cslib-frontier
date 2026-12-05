/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Benaloh.KeyGen
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.Encryption.PublicKeyReplacement
public import CslibFrontier.Crypto.Computational.Factoring
public import CslibFrontier.Crypto.Game
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.ZMod.Basic

/-!
# Computational Security of Benaloh Encryption under Higher Residuosity

This file formalizes the decisional **Higher Residuosity** assumption (`HigherResiduosityHard`)
relative to a generator/law `setup : ℕ → PMF PrimeResiduosityDesc`, proves that it implies
modulus factoring hardness (`HigherResiduosityHard.modulusFactoringHard`), and reduces IND-CPA
security of the word-level Benaloh encryption scheme (`indcpaOn_benaloh_of_higherResiduosityHard`)
to `HigherResiduosityHard`.

## Main definitions

* `Cslib.Crypto.Benaloh.HRChallenge`, `Cslib.Crypto.Benaloh.encHRChallenge`,
  `Cslib.Crypto.Benaloh.encHRInput`: challenge triples `(N, r, z)` and binary encoding.
* `Cslib.Crypto.Benaloh.hrRealGame`, `Cslib.Crypto.Benaloh.hrIdealGame`,
  `Cslib.Crypto.Benaloh.HigherResiduosityHard`: decisional Higher Residuosity assumption
  (novel to this library).
* `Cslib.Crypto.Benaloh.hrEulerTest`, `Cslib.Crypto.Benaloh.factorToHR`: strict-PPT factoring
  reduction to Higher Residuosity.
* `Cslib.Crypto.Benaloh.hrDistinguisher`: strict-PPT IND-CPA-to-Higher-Residuosity reduction with
  `3 * Adv_HR` advantage scaling independent of `r`.

## Main results

* `Cslib.Crypto.Benaloh.HigherResiduosityHard.modulusFactoringHard`: Higher Residuosity hardness
  implies integer modulus factoring hardness.
* `Cslib.Crypto.Benaloh.advantage_benalohGameOn_le_higherResiduosity`: concrete
  `3 * Adv_HR + 17 / 2 ^ n` security bound.
* `Cslib.Crypto.Benaloh.indcpaOn_benaloh_of_higherResiduosityHard`: word-level IND-CPA security of
  `keyGen gen`, `encryptMsg`, `validMessages` under `HigherResiduosityHard`.
-/

namespace Cslib.Crypto.Benaloh

open Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

public section

/-! ### Higher Residuosity Assumption -/

/-- A challenge `(N, r, z)` for the Higher Residuosity problem. -/
structure HRChallenge where
  /-- The composite modulus `N = p * q`. -/
  modulus : ℕ
  /-- The prime block size `r` dividing `p - 1`. -/
  blockSize : ℕ
  /-- The challenge element `z ∈ (ZMod N)ˣ` represented in `{0, …, N - 1}`. -/
  challenge : ℕ
  deriving DecidableEq, Repr

/-- Embedding of `HRChallenge` into nested natural triples `(N, (r, z))`. -/
@[expose] def HRChallenge.toTriple : HRChallenge ↪ ℕ × ℕ × ℕ where
  toFun ch := (ch.modulus, ch.blockSize, ch.challenge)
  inj' a b h := by
    cases a; cases b
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl

/-- Binary encoding of an `HRChallenge` as `(N, (r, z))`. -/
@[expose] def encHRChallenge : HRChallenge ↪ List Bool :=
  HRChallenge.toTriple.trans (encProd encNat (encProd encNat encNat))

/-- Binary encoding of `(1ⁿ, ch)` inputs to Higher Residuosity distinguishers. -/
abbrev encHRInput : (ℕ × HRChallenge) ↪ List Bool :=
  encProd encUnary encHRChallenge

/-- The real Higher Residuosity game, where `z` is sampled uniformly from the `r`-th residues
modulo `N`. -/
@[expose] noncomputable def hrRealGame (setup : ℕ → PMF PrimeResiduosityDesc)
    (adversary : ℕ → HRChallenge → ProbComp Bool) (n : ℕ) : Game := do
  let d ← setup n
  let z ← rthResidueDist d.modulus d.r
  ProbComp.eval (adversary n ⟨d.modulus, d.r, z.val.val⟩)

/-- The ideal Higher Residuosity game, where `z` is sampled uniformly from `(ZMod N)ˣ`. -/
@[expose] noncomputable def hrIdealGame (setup : ℕ → PMF PrimeResiduosityDesc)
    (adversary : ℕ → HRChallenge → ProbComp Bool) (n : ℕ) : Game := do
  let d ← setup n
  let z ← PMF.uniformOfFintype (ZMod d.modulus)ˣ
  ProbComp.eval (adversary n ⟨d.modulus, d.r, z.val.val⟩)

/-- The Higher Residuosity assumption relative to `setup` (this formalization is novel to this
library): no uniform strict-PPT adversary distinguishes uniform `r`-th residues modulo `N` from
uniform units in `(ZMod N)ˣ`. -/
@[expose] def HigherResiduosityHard (setup : ℕ → PMF PrimeResiduosityDesc) : Prop :=
  Game.Indistinguishable (hrRealGame setup) (hrIdealGame setup)
    (fun adversary => IsPPTOn encHRInput encBool (fun ⟨n, ch⟩ => adversary n ch))

/-! ### Factoring Reduction -/

/-- Euler-type `r`-th residuosity test given candidate factors `(a, b)` of `N`. -/
@[expose] def hrEulerTest (N r z a b : ℕ) : Bool :=
  decide (1 < a ∧ 1 < b ∧ a * b = N ∧ 0 < r ∧ powMod N z ((a - 1) * (b - 1) / r) = 1)

/-- Reduction from modulus factoring to Higher Residuosity using `hrEulerTest`. -/
@[expose] def factorToHR (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) (ch : HRChallenge) :
    ProbComp Bool := do
  let ab ← F n ch.modulus
  return hrEulerTest ch.modulus ch.blockSize ch.challenge ab.1 ab.2

private lemma computableInPolyTime_hrEulerTest :
    ComputableInPolyTime
      (fun ((nMod, r, z), (a, b)) => hrEulerTest nMod r z a b)
      (encProd (encProd encNat (encProd encNat encNat)) (encProd encNat encNat)) encBool := by
  let E := encProd (encProd encNat (encProd encNat encNat)) (encProd encNat encNat)
  let E_rz := encProd encNat encNat
  let E_ch := encProd encNat E_rz
  have hf := ComputableInPolyTime.fst E_ch E_rz
  have hs := ComputableInPolyTime.snd E_ch E_rz
  have hN : ComputableInPolyTime (fun ((nMod, _, _), _) => nMod) E encNat := hf.fst'
  have hrz : ComputableInPolyTime (fun ((_, r, z), _) => (r, z)) E E_rz := hf.snd'
  have hr := hrz.fst'
  have hz := hrz.snd'
  have ha := hs.fst'
  have hb := hs.snd'
  have hexp := ComputableInPolyTime.binary_div'
    (ComputableInPolyTime.binary_mul'
      (.binary_sub' ha (.const 1)) (.binary_sub' hb (.const 1))) hr
  have hc1 := ComputableInPolyTime.binary_lt' (.const 1) ha
  have hc2 := ComputableInPolyTime.binary_lt' (.const 1) hb
  have hc3 := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.binary_mul' ha hb) hN
  have hc4 := ComputableInPolyTime.binary_lt' (.const 0) hr
  have hc5 := ComputableInPolyTime.decide_eq' (computableInPolyTime_powMod hN hz hexp) (.const 1)
  unfold hrEulerTest
  exact hc1.decide_and (hc2.decide_and (hc3.decide_and (hc4.decide_and hc5)))

/-- Any strict-PPT factoring algorithm yields a strict-PPT Higher Residuosity distinguisher. -/
theorem isPPTOn_factorToHR {F : ℕ → ℕ → ProbComp (ℕ × ℕ)}
    (hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun ⟨n, nMod⟩ => F n nMod)) :
    IsPPTOn encHRInput encBool (fun ⟨n, ch⟩ => factorToHR F n ch) := by
  have hn := ComputableInPolyTime.fst encUnary encHRChallenge
  have hch := (ComputableInPolyTime.of_eq (f := HRChallenge.toTriple)
    (encIn := encHRChallenge) (encOut := encProd encNat (encProd encNat encNat))
    fun _ => rfl).comp (ComputableInPolyTime.snd encUnary encHRChallenge)
  have hcall : IsPPTOn encHRInput (encProd encNat encNat) (fun ⟨n, ch⟩ => F n ch.modulus) :=
    hF.preprocess (hn.prod hch.fst')
  have hch' := hch.comp (ComputableInPolyTime.fst encHRInput (encProd encNat encNat))
  have hab' := ComputableInPolyTime.snd encHRInput (encProd encNat encNat)
  have hpost := computableInPolyTime_hrEulerTest.comp (hch'.prod hab')
  unfold factorToHR
  exact IsPPTOn.bind_with hcall hpost.isPPTOn

private lemma hrEulerTest_eq_true_iff (d : PrimeResiduosityDesc) (z : (ZMod d.modulus)ˣ)
    (a b : ℕ) :
    hrEulerTest d.modulus d.r z.val.val a b = true ↔
      1 < a ∧ 1 < b ∧ a * b = d.modulus ∧ z ∉ nonRthResidueFinset d.modulus d.r := by
  have : Fact (1 < d.modulus) := ⟨d.one_lt_modulus⟩
  obtain ⟨y0, hy0⟩ := d.exists_nonRthResidue
  let params := d.toBenalohParams y0 hy0
  simp only [hrEulerTest, decide_eq_true_eq, mem_nonRthResidueFinset_iff, not_not]
  constructor
  · rintro ⟨ha, hb, hab, -, hpow⟩
    have htot : (a - 1) * (b - 1) = d.totient := by
      rcases mul_eq_mul_primes_cases d.prime_p d.prime_q ha hb hab with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact mul_comm _ _
    rw [htot] at hpow
    have hz1 : z ^ d.decExp = 1 := by
      apply Units.ext; apply ZMod.val_injective d.modulus
      rw [Units.val_one, ZMod.val_one, Units.val_pow_eq_pow_val,
        ← ZMod.natCast_zmod_val z.val, ← Nat.cast_pow, ZMod.val_natCast,
        ← powMod_of_ne_zero d.modulus_pos.ne']
      exact hpow
    exact ⟨ha, hb, hab, (params.isRthResidue_iff_pow_decExp_eq_one z).mpr hz1⟩
  · rintro ⟨ha, hb, hab, hzres⟩
    have htot : (a - 1) * (b - 1) = d.totient := by
      rcases mul_eq_mul_primes_cases d.prime_p d.prime_q ha hb hab with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact mul_comm _ _
    have hz1 : z ^ d.decExp = 1 :=
      (params.isRthResidue_iff_pow_decExp_eq_one z).mp hzres
    refine ⟨ha, hb, hab, d.prime_r.pos, ?_⟩
    rw [htot, powMod_of_ne_zero d.modulus_pos.ne']
    have hval := congrArg ZMod.val (congrArg Units.val hz1)
    rwa [Units.val_one, ZMod.val_one, Units.val_pow_eq_pow_val,
      ← ZMod.natCast_zmod_val z.val, ← Nat.cast_pow, ZMod.val_natCast] at hval

private lemma factorToHR_true_of_mem (d : PrimeResiduosityDesc)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) {z : (ZMod d.modulus)ˣ}
    (hz : z ∈ rthResidueFinset d.modulus d.r) :
    (ProbComp.eval (factorToHR F n ⟨d.modulus, d.r, z.val.val⟩)) true =
      ((ProbComp.eval (F n d.modulus)) >>= fun ab =>
        PMF.pure (decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = d.modulus))) true := by
  have : Fact (1 < d.modulus) := ⟨d.one_lt_modulus⟩
  have hnot : z ∉ nonRthResidueFinset d.modulus d.r := by
    rw [mem_nonRthResidueFinset_iff, not_not]
    exact (mem_rthResidueFinset_iff d.modulus d.r z).mp hz
  unfold factorToHR
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.bind_apply,
    PMF.pure_apply]
  refine tsum_congr fun ab => ?_
  have hb : hrEulerTest d.modulus d.r z.val.val ab.1 ab.2 =
      decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = d.modulus) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hrEulerTest_eq_true_iff d z ab.1 ab.2]
    exact ⟨fun ⟨ha, hb, hab, _⟩ => ⟨ha, hb, hab⟩, fun ⟨ha, hb, hab⟩ => ⟨ha, hb, hab, hnot⟩⟩
  rw [hb]

private lemma factorToHR_true_of_notMem (d : PrimeResiduosityDesc)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) {z : (ZMod d.modulus)ˣ}
    (hz : z ∉ rthResidueFinset d.modulus d.r) :
    (ProbComp.eval (factorToHR F n ⟨d.modulus, d.r, z.val.val⟩)) true = 0 := by
  have : Fact (1 < d.modulus) := ⟨d.one_lt_modulus⟩
  have hmem : z ∈ nonRthResidueFinset d.modulus d.r := by
    rw [mem_nonRthResidueFinset_iff]
    intro hres
    exact hz ((mem_rthResidueFinset_iff d.modulus d.r z).mpr hres)
  unfold factorToHR
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply, PMF.pure_apply]
  refine tsum_eq_zero_iff.mpr fun ab => ?_
  have hfalse : hrEulerTest d.modulus d.r z.val.val ab.1 ab.2 = false := by
    rw [Bool.eq_false_iff, ne_eq, hrEulerTest_eq_true_iff]
    rintro ⟨_, _, _, hnot⟩
    exact hnot hmem
  simp only [hfalse, Bool.true_eq_false, ↓reduceIte, mul_zero]

private lemma hrReal_factorToHR_at (d : PrimeResiduosityDesc)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) :
    ((rthResidueDist d.modulus d.r) >>= fun z =>
      ProbComp.eval (factorToHR F n ⟨d.modulus, d.r, z.val.val⟩)) true =
      ((ProbComp.eval (F n d.modulus)) >>= fun ab =>
        PMF.pure (decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = d.modulus))) true := by
  rw [PMF.monad_bind_eq_bind, PMF.bind_apply]
  trans ∑' z : (ZMod d.modulus)ˣ, (rthResidueDist d.modulus d.r z) *
      ((ProbComp.eval (F n d.modulus)) >>= fun ab =>
        PMF.pure (decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = d.modulus))) true
  · refine tsum_congr fun z => ?_
    by_cases hz : z ∈ rthResidueFinset d.modulus d.r
    · rw [factorToHR_true_of_mem d F n hz]
    · have h0 : rthResidueDist d.modulus d.r z = 0 := by
        rw [rthResidueDist_eq_uniformOfFinset, PMF.uniformOfFinset_apply]
        simp only [hz, ↓reduceIte]
      simp only [h0, zero_mul]
  · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private lemma three_mul_hrIdeal_factorToHR_at (d : PrimeResiduosityDesc)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) :
    3 * ((PMF.uniformOfFintype (ZMod d.modulus)ˣ) >>= fun z =>
      ProbComp.eval (factorToHR F n ⟨d.modulus, d.r, z.val.val⟩)) true ≤
      ((ProbComp.eval (F n d.modulus)) >>= fun ab =>
        PMF.pure (decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = d.modulus))) true := by
  let pFac := ((ProbComp.eval (F n d.modulus)) >>= fun ab =>
    PMF.pure (decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = d.modulus))) true
  let R := rthResidueFinset d.modulus d.r
  have heq : ∀ z : (ZMod d.modulus)ˣ,
      (ProbComp.eval (factorToHR F n ⟨d.modulus, d.r, z.val.val⟩)) true =
        if z ∈ R then pFac else 0 := by
    intro z
    by_cases hz : z ∈ R
    · simp only [hz, ↓reduceIte]
      exact factorToHR_true_of_mem d F n hz
    · simp only [hz, ↓reduceIte]
      exact factorToHR_true_of_notMem d F n hz
  have hsum : ((PMF.uniformOfFintype (ZMod d.modulus)ˣ) >>= fun z =>
      ProbComp.eval (factorToHR F n ⟨d.modulus, d.r, z.val.val⟩)) true =
      (R.card : ℝ≥0∞) * (Fintype.card (ZMod d.modulus)ˣ : ℝ≥0∞)⁻¹ * pFac := by
    rw [PMF.monad_bind_eq_bind, PMF.bind_apply, tsum_fintype]
    trans ∑ z ∈ Finset.univ, if z ∈ R then (Fintype.card (ZMod d.modulus)ˣ : ℝ≥0∞)⁻¹ * pFac else 0
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [PMF.uniformOfFintype_apply, heq z]
      split_ifs <;> simp only [mul_zero]
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, mul_assoc]
  rw [hsum]
  obtain ⟨y0, hy0⟩ := d.exists_nonRthResidue
  let params := d.toBenalohParams y0 hy0
  have hcardR : R.card = d.decExp := params.card_rthResidueFinset
  have hcardU : Fintype.card (ZMod d.modulus)ˣ = d.totient := by
    rw [ZMod.card_units_eq_totient, d.totient_eq]
  have hU_ne0 : (Fintype.card (ZMod d.modulus)ˣ : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hU_top : (Fintype.card (ZMod d.modulus)ˣ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hr3 : (3 : ℝ≥0∞) * R.card ≤ Fintype.card (ZMod d.modulus)ˣ := by
    have hr3_nat : 3 * R.card ≤ Fintype.card (ZMod d.modulus)ˣ := by
      rw [hcardR, hcardU, ← d.r_mul_decExp]
      exact Nat.mul_le_mul_right d.decExp d.three_le_r
    exact_mod_cast hr3_nat
  calc 3 * ((R.card : ℝ≥0∞) * (Fintype.card (ZMod d.modulus)ˣ : ℝ≥0∞)⁻¹ * pFac)
      = (3 * (R.card : ℝ≥0∞)) * (Fintype.card (ZMod d.modulus)ˣ : ℝ≥0∞)⁻¹ * pFac := by ring
    _ ≤ (Fintype.card (ZMod d.modulus)ˣ : ℝ≥0∞) *
          (Fintype.card (ZMod d.modulus)ˣ : ℝ≥0∞)⁻¹ * pFac := by gcongr
    _ = pFac := by rw [ENNReal.mul_inv_cancel hU_ne0 hU_top, one_mul]

/-- The factoring success probability of `F` is at most `(3 / 2)` times the Higher Residuosity
distinguishing advantage of `factorToHR F`. -/
theorem succProbability_modulusFactoringGame_le_hr
    (setup : ℕ → PMF PrimeResiduosityDesc)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) :
    Game.succProbability
        (modulusFactoringGame (fun k => (setup k).map PrimeResiduosityDesc.modulus) F n) ≤
      (3 / 2 : ℝ≥0) * Game.advantage
        (hrRealGame setup (factorToHR F) n)
        (hrIdealGame setup (factorToHR F) n) := by
  let gReal := hrRealGame setup (factorToHR F) n
  let gIdeal := hrIdealGame setup (factorToHR F) n
  let gFac := modulusFactoringGame (fun k => (setup k).map PrimeResiduosityDesc.modulus) F n
  have hreal_eq : gReal true = gFac true := by
    simp only [gReal, gFac, hrRealGame, modulusFactoringGame, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_map]
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun d => congrArg ((setup n) d * ·) ?_
    dsimp only [Function.comp_apply]
    simpa only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] using
      hrReal_factorToHR_at d F n
  have h3ideal : 3 * gIdeal true ≤ gReal true := by
    simp only [gIdeal, gReal, hrIdealGame, hrRealGame, PMF.monad_bind_eq_bind]
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun d => ?_
    rw [mul_left_comm]
    have h3d := three_mul_hrIdeal_factorToHR_at d F n
    have hreal_d := hrReal_factorToHR_at d F n
    simp only [PMF.monad_bind_eq_bind] at h3d hreal_d
    rw [← hreal_d] at h3d
    exact mul_le_mul_of_nonneg_left h3d zero_le
  have h3_nn : 3 * gIdeal.succProbability ≤ gReal.succProbability := by
    have hle := ENNReal.toNNReal_mono (PMF.apply_ne_top gReal true) h3ideal
    simpa only [Game.succProbability, ENNReal.toNNReal_mul, ENNReal.toNNReal_ofNat] using hle
  have hfac_eq : gFac.succProbability = gReal.succProbability := by
    simp only [Game.succProbability, hreal_eq]
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, Game.coe_advantage]
  have h1 : 3 * (gIdeal.succProbability : ℝ) ≤ gReal.succProbability := by exact_mod_cast h3_nn
  have h2 : (gFac.succProbability : ℝ) = gReal.succProbability := by exact_mod_cast hfac_eq
  dsimp only [gReal, gIdeal, gFac] at h1 h2
  rw [Game.coe_succProbability, Game.coe_succProbability] at h1 h2
  push_cast
  linarith [le_abs_self (Pr[hrRealGame setup (factorToHR F) n] -
    Pr[hrIdealGame setup (factorToHR F) n])]

/-- Step toward integer factoring security: `HigherResiduosityHard setup` implies hardness of
factoring moduli drawn from `(setup k).map PrimeResiduosityDesc.modulus`. -/
theorem HigherResiduosityHard.modulusFactoringHard
    {setup : ℕ → PMF PrimeResiduosityDesc}
    (hHR : HigherResiduosityHard setup) :
    ModulusFactoringHard (fun k => (setup k).map PrimeResiduosityDesc.modulus) := by
  intro F hF
  refine negligible_of_le ?_ (succProbability_modulusFactoringGame_le_hr setup F)
  exact (hHR (factorToHR F) (isPPTOn_factorToHR hF)).const_mul _

/-! ### IND-CPA Reduction -/

private noncomputable def hrDistinguisherBody (adversary : AdversaryOf ℕ)
    (x : ℕ × HRChallenge) (coin : ℕ) : ProbComp Bool :=
  if coin < 2 * x.2.blockSize then
    keyDistinguisherOn validMessages encryptMsg adversary x.1
      (publicKey x.2.modulus x.2.blockSize x.2.challenge)
  else
    ProbComp.uniform Bool

private lemma isPPTOn_hrDistinguisherBody {adversary : AdversaryOf ℕ}
    (hadv : adversary.IsPPT encNat) :
    IsPPTOn (encProd encHRInput encNat) encBool
      (fun p => hrDistinguisherBody adversary p.1 p.2) := by
  have hn := ComputableInPolyTime.fst encUnary encHRChallenge
  have hch := (ComputableInPolyTime.of_eq (f := HRChallenge.toTriple)
    (encIn := encHRChallenge) (encOut := encProd encNat (encProd encNat encNat))
    fun _ => rfl).comp (ComputableInPolyTime.snd encUnary encHRChallenge)
  have hN := hch.fst'
  have hrz := hch.snd'
  have hr := hrz.fst'
  have hz := hrz.snd'
  have hfk := ComputableInPolyTime.fst encHRInput encNat
  have hpk : ComputableInPolyTime
      (fun p : (ℕ × HRChallenge) × ℕ =>
        publicKey (Prod.snd p.1).modulus (Prod.snd p.1).blockSize (Prod.snd p.1).challenge)
      (encProd encHRInput encNat) encBits :=
    computableInPolyTime_publicKey (hN.comp hfk) (hr.comp hfk) (hz.comp hfk)
  have hkd_raw := Encryption.isPPT_keyDistinguisherOn computableInPolyTime_validMessages
    isPPTOn_encryptMsg hadv
  have hkd : IsPPTOn (encProd encHRInput encNat) encBool
      (fun p => keyDistinguisherOn validMessages encryptMsg adversary (Prod.fst p.1)
        (publicKey (Prod.snd p.1).modulus (Prod.snd p.1).blockSize (Prod.snd p.1).challenge)) :=
    hkd_raw.preprocess (hn.comp hfk) hpk
  have hcoin_cond : ComputableInPolyTime
      (fun p : (ℕ × HRChallenge) × ℕ => decide (p.2 < 2 * (Prod.snd p.1).blockSize))
      (encProd encHRInput encNat) encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd encHRInput encNat)
      (ComputableInPolyTime.binary_mul' (.const 2) (hr.comp hfk))
  have hinner : IsPPTOn (encProd encHRInput encNat) encBool
      (fun p => if p.2 < 2 * (Prod.snd p.1).blockSize then
        keyDistinguisherOn validMessages encryptMsg adversary (Prod.fst p.1)
          (publicKey (Prod.snd p.1).modulus (Prod.snd p.1).blockSize (Prod.snd p.1).challenge)
      else ProbComp.uniform Bool) :=
    IsPPTOn.ite hcoin_cond hkd (isPPTOn_uniform_bool _)
  exact hinner

/-- Uniformly strict-PPT Higher Residuosity distinguisher built from a Benaloh IND-CPA adversary.
When `3 ≤ ch.blockSize`, it samples a coin `coin < 3 * (ch.blockSize - 1)` and invokes
`Encryption.keyDistinguisherOn validMessages encryptMsg adversary` with probability
`(2 * r) / (3 * (r - 1))`, canceling `(r - 1) / r` against `2 / 3` across all `r`. -/
noncomputable def hrDistinguisher (adversary : AdversaryOf ℕ) (n : ℕ) (ch : HRChallenge) :
    ProbComp Bool :=
  if 3 ≤ ch.blockSize then
    (ProbComp.sampleModNat (n + (encNat (3 * (ch.blockSize - 1))).length)
        (3 * (ch.blockSize - 1))).bind
      (hrDistinguisherBody adversary (n, ch))
  else
    ProbComp.uniform Bool

/-- If `adversary` is uniformly strict-PPT, then `hrDistinguisher adversary` is uniformly
strict-PPT. -/
theorem isPPTOn_hrDistinguisher {adversary : AdversaryOf ℕ}
    (hadv : adversary.IsPPT encNat) :
    IsPPTOn encHRInput encBool (fun ⟨n, ch⟩ => hrDistinguisher adversary n ch) := by
  have hn := ComputableInPolyTime.fst encUnary encHRChallenge
  have hch := (ComputableInPolyTime.of_eq (f := HRChallenge.toTriple)
    (encIn := encHRChallenge) (encOut := encProd encNat (encProd encNat encNat))
    fun _ => rfl).comp (ComputableInPolyTime.snd encUnary encHRChallenge)
  have hr := hch.snd'.fst'
  have hcond : ComputableInPolyTime (fun x : ℕ × HRChallenge => decide (3 ≤ x.2.blockSize))
      encHRInput encBool :=
    ComputableInPolyTime.binary_le' (.const 3) hr
  have hb : ComputableInPolyTime (fun x : ℕ × HRChallenge => 3 * (x.2.blockSize - 1))
      encHRInput encNat :=
    ComputableInPolyTime.binary_mul' (.const 3) (.binary_sub' hr (.const 1))
  have hwidth : ComputableInPolyTime
      (fun x : ℕ × HRChallenge => x.1 + (encNat (3 * (x.2.blockSize - 1))).length)
      encHRInput encUnary :=
    hn.unary_add' ((ComputableInPolyTime.encoding_length encNat).comp hb)
  have hsample := isPPTOn_sampleModNat hwidth hb
  have hbody := IsPPTOn.bind_with hsample (isPPTOn_hrDistinguisherBody hadv)
  rw [show (fun ⟨n, ch⟩ => hrDistinguisher adversary n ch) =
      (fun x => if 3 ≤ x.2.blockSize then
        (ProbComp.sampleModNat (x.1 + (encNat (3 * (x.2.blockSize - 1))).length)
            (3 * (x.2.blockSize - 1))).bind
          (hrDistinguisherBody adversary x)
      else ProbComp.uniform Bool) from funext fun ⟨n, ch⟩ => rfl]
  exact IsPPTOn.ite hcond hbody (isPPTOn_uniform_bool _)

private noncomputable def rthResiduePublicKeyLaw
    (setup : ℕ → PMF PrimeResiduosityDesc) (n : ℕ) : PMF (List Bool) := do
  let d ← setup n
  let y ← rthResidueDist d.modulus d.r
  return publicKey d.modulus d.r y.val.val

private noncomputable def hrCoinFinGame (adversary : AdversaryOf ℕ) (n : ℕ)
    (d : PrimeResiduosityDesc) (z : (ZMod d.modulus)ˣ) : Game :=
  letI : NeZero (3 * (d.r - 1)) := ⟨by have := d.three_le_r; omega⟩
  do
    let coin ← PMF.uniformOfFintype (Fin (3 * (d.r - 1)))
    if coin.val < 2 * d.r then
      ProbComp.eval (keyDistinguisherOn validMessages encryptMsg adversary n
        (publicKey d.modulus d.r z.val.val))
    else
      PMF.uniformOfFintype Bool

private lemma advantage_bind_right_le {α : Type*} (p : PMF α) (f g : α → Game) (c : ℝ≥0)
    (h : ∀ a ∈ p.support, Game.advantage (f a) (g a) ≤ c) :
    Game.advantage (p.bind f) (p.bind g) ≤ c := by
  have step (u v : α → Game) (huv : ∀ a ∈ p.support, Game.advantage (u a) (v a) ≤ c) :
      Game.succProbability (p.bind u) ≤ Game.succProbability (p.bind v) + c := by
    have htsum : (p.bind u) true ≤ (p.bind v) true + (c : ℝ≥0∞) := by
      simp only [PMF.bind_apply]
      calc ∑' a, p a * (u a) true
          ≤ ∑' a, p a * ((v a) true + (c : ℝ≥0∞)) := by
            refine tsum_le_tsum fun a => ?_
            by_cases ha : a ∈ p.support
            · have ha' := huv a ha
              rw [Game.advantage, NNReal.nndist_eq, max_le_iff, tsub_le_iff_right] at ha'
              have hnn : Game.succProbability (u a) ≤ Game.succProbability (v a) + c := by
                rw [add_comm]; exact ha'.1
              have he : (u a) true ≤ (v a) true + (c : ℝ≥0∞) := by
                simpa only [Game.succProbability, ENNReal.coe_add,
                  ENNReal.coe_toNNReal ((u a).apply_ne_top true),
                  ENNReal.coe_toNNReal ((v a).apply_ne_top true)] using ENNReal.coe_le_coe.mpr hnn
              exact mul_le_mul_of_nonneg_left he zero_le
            · have hz : p a = 0 := (PMF.apply_eq_zero_iff p a).mpr ha
              simp only [hz, zero_mul, le_rfl]
        _ = (∑' a, p a * (v a) true) + (c : ℝ≥0∞) := by
            simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have hnn := ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨(p.bind v).apply_ne_top true,
      ENNReal.coe_ne_top⟩) htsum
    simpa only [Game.succProbability, ENNReal.toNNReal_add ((p.bind v).apply_ne_top true)
      ENNReal.coe_ne_top, ENNReal.toNNReal_coe] using hnn
  have h1 := step f g h
  have h2 := step g f fun a ha => (Game.advantage_comm _ _).trans_le (h a ha)
  rw [Game.advantage, NNReal.nndist_eq, max_le_iff, tsub_le_iff_right, tsub_le_iff_right]
  exact ⟨by rwa [add_comm], by rwa [add_comm]⟩

private lemma advantage_hrDistinguisher_fin_at (adversary : AdversaryOf ℕ) (n : ℕ)
    (d : PrimeResiduosityDesc) (z : (ZMod d.modulus)ˣ) :
    Game.advantage
      (ProbComp.eval (hrDistinguisher adversary n ⟨d.modulus, d.r, z.val.val⟩))
      (hrCoinFinGame adversary n d z) ≤ 1 / 2 ^ n := by
  let b := 3 * (d.r - 1)
  have hr3 : 3 ≤ d.r := d.three_le_r
  have hb_pos : 0 < b := by dsimp [b]; omega
  have : NeZero b := ⟨hb_pos.ne'⟩
  let K : ℕ → Game := fun coin =>
    if coin < 2 * d.r then
      ProbComp.eval (keyDistinguisherOn validMessages encryptMsg adversary n
        (publicKey d.modulus d.r z.val.val))
    else
      PMF.uniformOfFintype Bool
  have hreal_eq : ProbComp.eval (hrDistinguisher adversary n ⟨d.modulus, d.r, z.val.val⟩) =
      (ProbComp.eval (ProbComp.sampleModNat (n + (encNat b).length) b)).bind K := by
    unfold hrDistinguisher hrDistinguisherBody
    simp only [hr3, ↓reduceIte]
    rw [show ∀ {α β} (x : ProbComp α) (f : α → ProbComp β),
      PFunctor.FreeM.bind x f = (x >>= f) from fun _ _ => rfl, ProbComp.eval_bind]
    ext out
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun coin => congrArg _ ?_
    change (ProbComp.eval (if coin < 2 * d.r then _ else ProbComp.uniform Bool)) out = K coin out
    dsimp only [K]
    split_ifs
    · rfl
    · rw [ProbComp.eval_uniform]
  have hfin_eq : hrCoinFinGame adversary n d z =
      (PMF.uniformOfFintype (Fin b)).bind (fun coin : Fin b => K coin.val) := by
    unfold hrCoinFinGame
    ext out
    simp only [PMF.monad_bind_eq_bind, PMF.bind_apply, K]
    rfl
  rw [hreal_eq, hfin_eq]
  have hsample := Game.advantage_bind_sampleModNat_fin_le (n + (encNat b).length) b K
  refine hsample.trans ?_
  rw [encNat_apply, Nat.size_eq_bits_len, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, pow_add, mul_comm ((2 : ℝ≥0) ^ n)]
  gcongr
  exact_mod_cast (Nat.lt_size_self b).le

private lemma card_fin_filter_lt (b k : ℕ) (hk : k ≤ b) :
    (Finset.univ.filter (fun c : Fin b => c.val < k)).card = k := by
  let emb : Fin k ↪ Fin b :=
    ⟨fun m => ⟨m.val, lt_of_lt_of_le m.isLt hk⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  have heq : Finset.univ.filter (fun c : Fin b => c.val < k) = Finset.univ.map emb := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun hc => ⟨⟨c.val, hc⟩, Fin.ext rfl⟩, by rintro ⟨m, rfl⟩; exact m.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma hrCoinFinGame_sum_toReal (adversary : AdversaryOf ℕ) (n : ℕ)
    (d : PrimeResiduosityDesc) (z : (ZMod d.modulus)ˣ) :
    (hrCoinFinGame adversary n d z true).toReal =
      ((2 * d.r : ℝ) / (3 * (d.r - 1) : ℕ)) *
          (ProbComp.eval (keyDistinguisherOn validMessages encryptMsg adversary n
            (publicKey d.modulus d.r z.val.val)) true).toReal +
        ((((3 * (d.r - 1) - 2 * d.r : ℕ) : ℝ) / (3 * (d.r - 1) : ℕ)) * (1 / 2)) := by
  let b := 3 * (d.r - 1)
  have hr3 : 3 ≤ d.r := d.three_le_r
  have h2r_le : 2 * d.r ≤ b := by dsimp [b]; omega
  have : NeZero b := ⟨by dsimp [b]; omega⟩
  let D := keyDistinguisherOn validMessages encryptMsg adversary
  let pk := publicKey d.modulus d.r z.val.val
  have hcount : (Finset.univ.filter (fun c : Fin b => c.val < 2 * d.r)).card = 2 * d.r :=
    card_fin_filter_lt b (2 * d.r) h2r_le
  have hcompl_card : (Finset.univ.filter (fun c : Fin b => ¬ c.val < 2 * d.r)).card =
      b - 2 * d.r := by
    have htot := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin b)))
      (p := fun c : Fin b => c.val < 2 * d.r) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin,
      hcount] at htot
    omega
  unfold hrCoinFinGame
  rw [PMF.monad_bind_eq_bind, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
    (fun c _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  have h_all : ∀ c ∈ (Finset.univ : Finset (Fin b)),
      ((PMF.uniformOfFintype (Fin b)) c * (if c.val < 2 * d.r then ProbComp.eval (D n pk)
        else PMF.uniformOfFintype Bool) true).toReal =
        if c.val < 2 * d.r then (b : ℝ)⁻¹ * (ProbComp.eval (D n pk) true).toReal
        else (b : ℝ)⁻¹ * (1 / 2) := by
    intro c _
    rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    split_ifs
    · rfl
    · simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  rw [Finset.sum_congr rfl h_all, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun c : Fin b => c.val < 2 * d.r)]
  have hs1 : ∑ c ∈ Finset.univ.filter (fun c : Fin b => c.val < 2 * d.r),
      (if c.val < 2 * d.r then (b : ℝ)⁻¹ * (ProbComp.eval (D n pk) true).toReal
       else (b : ℝ)⁻¹ * (1 / 2)) =
      ((2 * d.r : ℝ) / b) * (ProbComp.eval (D n pk) true).toReal := by
    have hc : ∑ c ∈ Finset.univ.filter (fun c : Fin b => c.val < 2 * d.r),
        (if c.val < 2 * d.r then (b : ℝ)⁻¹ * (ProbComp.eval (D n pk) true).toReal
         else (b : ℝ)⁻¹ * (1 / 2)) =
        ∑ _c ∈ Finset.univ.filter (fun c : Fin b => c.val < 2 * d.r),
          (b : ℝ)⁻¹ * (ProbComp.eval (D n pk) true).toReal :=
      Finset.sum_congr rfl fun c hc => by simp only [(Finset.mem_filter.mp hc).2, ↓reduceIte]
    rw [hc, Finset.sum_const, hcount, nsmul_eq_mul, div_eq_mul_inv]
    push_cast; ring
  have hs2 : ∑ c ∈ Finset.univ.filter (fun c : Fin b => ¬ c.val < 2 * d.r),
      (if c.val < 2 * d.r then (b : ℝ)⁻¹ * (ProbComp.eval (D n pk) true).toReal
       else (b : ℝ)⁻¹ * (1 / 2)) =
      (((b - 2 * d.r : ℕ) : ℝ) / b) * (1 / 2) := by
    have hc : ∑ c ∈ Finset.univ.filter (fun c : Fin b => ¬ c.val < 2 * d.r),
        (if c.val < 2 * d.r then (b : ℝ)⁻¹ * (ProbComp.eval (D n pk) true).toReal
         else (b : ℝ)⁻¹ * (1 / 2)) =
        ∑ _c ∈ Finset.univ.filter (fun c : Fin b => ¬ c.val < 2 * d.r),
          (b : ℝ)⁻¹ * (1 / 2) :=
      Finset.sum_congr rfl fun c hc => by simp only [(Finset.mem_filter.mp hc).2, ↓reduceIte]
    rw [hc, Finset.sum_const, hcompl_card, nsmul_eq_mul, div_eq_mul_inv]
    ring
  rw [hs1, hs2]

private lemma hrCoinFinGame_true_toReal (adversary : AdversaryOf ℕ) (n : ℕ)
    (d : PrimeResiduosityDesc) (z : (ZMod d.modulus)ˣ) :
    ((hrCoinFinGame adversary n d z) true).toReal =
      1 / 2 + ((2 * (d.r : ℝ)) / (3 * ((d.r : ℝ) - 1))) *
        (((Encryption.publicKeyGameOn validMessages
            (PMF.pure (publicKey d.modulus d.r z.val.val))
            encryptMsg adversary false n true).toReal -
          (Encryption.publicKeyGameOn validMessages
            (PMF.pure (publicKey d.modulus d.r z.val.val))
            encryptMsg adversary true n true).toReal) /
          2) := by
  let b := 3 * (d.r - 1)
  have hr3 : 3 ≤ d.r := d.three_le_r
  have h2r_le : 2 * d.r ≤ b := by dsimp [b]; omega
  have hb_pos : (0 : ℝ) < b := by dsimp [b]; exact_mod_cast (by omega : 0 < 3 * (d.r - 1))
  let D := keyDistinguisherOn validMessages encryptMsg adversary
  let pk := publicKey d.modulus d.r z.val.val
  have hkd_prob : (ProbComp.eval (D n pk) true).toReal =
      (1 + (Encryption.publicKeyGameOn validMessages (PMF.pure pk)
          encryptMsg adversary false n true).toReal -
        (Encryption.publicKeyGameOn validMessages (PMF.pure pk)
          encryptMsg adversary true n true).toReal) / 2 := by
    have hp := Encryption.probability_keyDistinguisherOn validMessages (PMF.pure pk)
      encryptMsg adversary n
    simpa only [distinguishingGame, Game.withSetup, PMF.monad_bind_eq_bind, PMF.pure_bind,
      Game.coe_succProbability] using hp
  have hb_real : (b : ℝ) = 3 * ((d.r : ℝ) - 1) := by
    have : 1 ≤ d.r := by omega
    dsimp [b]; push_cast [this]; ring
  have hsub_real : ((b - 2 * d.r : ℕ) : ℝ) = (b : ℝ) - 2 * d.r := by
    push_cast [h2r_le]; rfl
  rw [hrCoinFinGame_sum_toReal, hkd_prob]
  change ((2 * d.r : ℝ) / b) * _ + (((b - 2 * d.r : ℕ) : ℝ) / b) * (1 / 2) = _
  rw [hsub_real, ← hb_real]
  field_simp [hb_pos.ne']
  ring

private lemma rthResidueDist_bind_toReal (d : PrimeResiduosityDesc)
    (g : (ZMod d.modulus)ˣ → Game) :
    ((rthResidueDist d.modulus d.r >>= g) true).toReal =
      ((rthResidueFinset d.modulus d.r).card : ℝ)⁻¹ *
        ∑ z ∈ rthResidueFinset d.modulus d.r, ((g z) true).toReal := by
  have : Fact (1 < d.modulus) := ⟨d.one_lt_modulus⟩
  let R := rthResidueFinset d.modulus d.r
  rw [rthResidueDist_eq_uniformOfFinset, PMF.monad_bind_eq_bind, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun z _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _))]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun z => z ∈ R)]
  have hz0 : ∑ z ∈ Finset.univ.filter (fun z => z ∉ R),
      ((PMF.uniformOfFinset R (rthResidueFinset_nonempty d.modulus d.r) z) * (g z true)).toReal =
      0 := Finset.sum_eq_zero fun z hz => by
    have hnot : z ∉ rthResidueFinset d.modulus d.r := (Finset.mem_filter.mp hz).2
    rw [PMF.uniformOfFinset_apply]
    dsimp only [R]
    simp only [hnot, ↓reduceIte, zero_mul, ENNReal.toReal_zero]
  rw [hz0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hmem : z ∈ rthResidueFinset d.modulus d.r := hz
  rw [PMF.uniformOfFinset_apply]
  simp only [hmem, ↓reduceIte]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma nonRthResidueFinset_bind_toReal (d : PrimeResiduosityDesc)
    (g : (ZMod d.modulus)ˣ → Game) :
    ((PMF.uniformOfFintype (nonRthResidueFinset d.modulus d.r) >>= fun z => g z.val) true).toReal =
      ((nonRthResidueFinset d.modulus d.r).card : ℝ)⁻¹ *
        ∑ z ∈ nonRthResidueFinset d.modulus d.r, ((g z) true).toReal := by
  rw [PMF.monad_bind_eq_bind, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun z _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _))]
  have : ∀ z : nonRthResidueFinset d.modulus d.r,
      ((PMF.uniformOfFintype (nonRthResidueFinset d.modulus d.r) z) * (g z.val true)).toReal =
        ((nonRthResidueFinset d.modulus d.r).card : ℝ)⁻¹ * ((g z.val true).toReal) := fun z => by
    rw [PMF.uniformOfFintype_apply, Fintype.card_coe, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  simp only [this, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_coe_sort (nonRthResidueFinset d.modulus d.r) fun z => ((g z) true).toReal

private lemma uniformUnits_bind_toReal (d : PrimeResiduosityDesc)
    (g : (ZMod d.modulus)ˣ → Game) :
    ((PMF.uniformOfFintype (ZMod d.modulus)ˣ >>= g) true).toReal =
      (Fintype.card (ZMod d.modulus)ˣ : ℝ)⁻¹ *
        ((∑ z ∈ rthResidueFinset d.modulus d.r, ((g z) true).toReal) +
          ∑ z ∈ nonRthResidueFinset d.modulus d.r, ((g z) true).toReal) := by
  have : Fact (1 < d.modulus) := ⟨d.one_lt_modulus⟩
  let R := rthResidueFinset d.modulus d.r
  let S := nonRthResidueFinset d.modulus d.r
  rw [PMF.monad_bind_eq_bind, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun z _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _))]
  have heq : ∀ z : (ZMod d.modulus)ˣ,
      ((PMF.uniformOfFintype (ZMod d.modulus)ˣ z) * (g z true)).toReal =
        (Fintype.card (ZMod d.modulus)ˣ : ℝ)⁻¹ * ((g z true).toReal) := fun z => by
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  simp only [heq, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun z => z ∈ R)]
  have hS_eq : Finset.univ.filter (fun z => z ∉ R) = S := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, S, mem_rthResidueFinset_iff,
      mem_nonRthResidueFinset_iff]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hS_eq]

private lemma sum_hrCoinFin_over (d : PrimeResiduosityDesc)
    (q : (ZMod d.modulus)ˣ → ℝ) (f : Bool → (ZMod d.modulus)ˣ → ℝ)
    (hq : ∀ z, q z = 1 / 2 + ((2 * (d.r : ℝ)) / (3 * ((d.r : ℝ) - 1))) *
      ((f false z - f true z) / 2))
    (T : Finset (ZMod d.modulus)ˣ) :
    ∑ z ∈ T, q z =
      (T.card : ℝ) * (1 / 2) + ((d.r : ℝ) / (3 * ((d.r : ℝ) - 1))) *
        ((∑ z ∈ T, f false z) - ∑ z ∈ T, f true z) := by
  have h1 : ∑ z ∈ T, q z = ∑ z ∈ T, (1 / 2 + ((2 * (d.r : ℝ)) / (3 * ((d.r : ℝ) - 1))) *
      ((f false z - f true z) / 2)) := Finset.sum_congr rfl fun z _ => hq z
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.sum_div, Finset.sum_sub_distrib]
  ring

private lemma benaloh_hr_real_algebra (d : PrimeResiduosityDesc)
    (q : (ZMod d.modulus)ˣ → ℝ) (f : Bool → (ZMod d.modulus)ˣ → ℝ)
    (hq : ∀ z, q z = 1 / 2 + ((2 * (d.r : ℝ)) / (3 * ((d.r : ℝ) - 1))) *
      ((f false z - f true z) / 2)) :
    let R := rthResidueFinset d.modulus d.r
    let S := nonRthResidueFinset d.modulus d.r
    3 * ((Fintype.card (ZMod d.modulus)ˣ : ℝ)⁻¹ * (∑ z ∈ R, q z + ∑ z ∈ S, q z)) +
        ((R.card : ℝ)⁻¹ * ∑ z ∈ R, f false z) + ((S.card : ℝ)⁻¹ * ∑ z ∈ S, f true z) =
      3 * ((R.card : ℝ)⁻¹ * ∑ z ∈ R, q z) + ((R.card : ℝ)⁻¹ * ∑ z ∈ R, f true z) +
        ((S.card : ℝ)⁻¹ * ∑ z ∈ S, f false z) := by
  have : Fact (1 < d.modulus) := ⟨d.one_lt_modulus⟩
  obtain ⟨y0, hy0⟩ := d.exists_nonRthResidue
  let params := d.toBenalohParams y0 hy0
  let R := rthResidueFinset d.modulus d.r
  let S := nonRthResidueFinset d.modulus d.r
  have hcardR : R.card = d.decExp := params.card_rthResidueFinset
  have hcardS : S.card = (d.r - 1) * d.decExp := card_nonRthResidueFinset d
  have hcardU : Fintype.card (ZMod d.modulus)ˣ = d.r * d.decExp := by
    rw [ZMod.card_units_eq_totient, ← d.totient_eq, d.r_mul_decExp]
  have hr_gt : (1 : ℝ) < d.r := by
    have := d.three_le_r
    exact_mod_cast (by omega : 1 < d.r)
  have hr_sub : (d.r : ℝ) - 1 ≠ 0 := by linarith
  have hcR : (R.card : ℝ) = d.decExp := by exact_mod_cast hcardR
  have hcS : (S.card : ℝ) = ((d.r : ℝ) - 1) * d.decExp := by
    have : 1 ≤ d.r := d.prime_r.one_le
    rw [hcardS]; push_cast [this]; rfl
  have hcU : (Fintype.card (ZMod d.modulus)ˣ : ℝ) = d.r * d.decExp := by
    rw [hcardU]; push_cast; rfl
  have hd_pos : (d.decExp : ℝ) ≠ 0 := by exact_mod_cast d.decExp_pos.ne'
  have hr_pos : (d.r : ℝ) ≠ 0 := by exact_mod_cast d.prime_r.pos.ne'
  dsimp only
  rw [sum_hrCoinFin_over d q f hq R, sum_hrCoinFin_over d q f hq S, hcR, hcS, hcU]
  field_simp [hr_sub, hd_pos, hr_pos]
  ring

private lemma benaloh_hr_identity_at (adversary : AdversaryOf ℕ) (n : ℕ)
    (d : PrimeResiduosityDesc) :
    3 * ((PMF.uniformOfFintype (ZMod d.modulus)ˣ >>= fun z =>
        hrCoinFinGame adversary n d z) true) +
      ((rthResidueDist d.modulus d.r >>= fun z =>
        Encryption.publicKeyGameOn validMessages
          (PMF.pure (publicKey d.modulus d.r z.val.val)) encryptMsg adversary false n) true) +
      ((PMF.uniformOfFintype (nonRthResidueFinset d.modulus d.r) >>= fun z =>
        Encryption.publicKeyGameOn validMessages
          (PMF.pure (publicKey d.modulus d.r z.val.val.val)) encryptMsg adversary true n) true) =
    3 * ((rthResidueDist d.modulus d.r >>= fun z =>
        hrCoinFinGame adversary n d z) true) +
      ((rthResidueDist d.modulus d.r >>= fun z =>
        Encryption.publicKeyGameOn validMessages
          (PMF.pure (publicKey d.modulus d.r z.val.val)) encryptMsg adversary true n) true) +
      ((PMF.uniformOfFintype (nonRthResidueFinset d.modulus d.r) >>= fun z =>
        Encryption.publicKeyGameOn validMessages
          (PMF.pure (publicKey d.modulus d.r z.val.val.val))
          encryptMsg adversary false n) true) := by
  let gPubAt (bit : Bool) (u : (ZMod d.modulus)ˣ) : Game :=
    Encryption.publicKeyGameOn validMessages
      (PMF.pure (publicKey d.modulus d.r u.val.val)) encryptMsg adversary bit n
  let f (bit : Bool) (z : (ZMod d.modulus)ˣ) : ℝ := (gPubAt bit z true).toReal
  let q (z : (ZMod d.modulus)ˣ) : ℝ := ((hrCoinFinGame adversary n d z) true).toReal
  have hq : ∀ z, q z = 1 / 2 + ((2 * (d.r : ℝ)) / (3 * ((d.r : ℝ) - 1))) *
      ((f false z - f true z) / 2) := fun z => hrCoinFinGame_true_toReal adversary n d z
  apply (ENNReal.toReal_eq_toReal_iff' ?_ ?_).mp
  · rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num)
        (PMF.apply_ne_top _ _), PMF.apply_ne_top _ _⟩) (PMF.apply_ne_top _ _),
      ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) (PMF.apply_ne_top _ _))
        (PMF.apply_ne_top _ _),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num)
        (PMF.apply_ne_top _ _), PMF.apply_ne_top _ _⟩) (PMF.apply_ne_top _ _),
      ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) (PMF.apply_ne_top _ _))
        (PMF.apply_ne_top _ _),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    simp only [ENNReal.toReal_ofNat]
    change 3 * Pr[PMF.uniformOfFintype (ZMod d.modulus)ˣ >>= hrCoinFinGame adversary n d] +
        Pr[rthResidueDist d.modulus d.r >>= gPubAt false] +
        Pr[do let z ← PMF.uniformOfFintype ↥(nonRthResidueFinset d.modulus d.r); gPubAt true ↑z] =
      3 * Pr[rthResidueDist d.modulus d.r >>= hrCoinFinGame adversary n d] +
        Pr[rthResidueDist d.modulus d.r >>= gPubAt true] +
        Pr[do let z ← PMF.uniformOfFintype ↥(nonRthResidueFinset d.modulus d.r); gPubAt false ↑z]
    rw [uniformUnits_bind_toReal d (hrCoinFinGame adversary n d),
      rthResidueDist_bind_toReal d (hrCoinFinGame adversary n d),
      rthResidueDist_bind_toReal d (gPubAt false),
      rthResidueDist_bind_toReal d (gPubAt true),
      nonRthResidueFinset_bind_toReal d (gPubAt true),
      nonRthResidueFinset_bind_toReal d (gPubAt false)]
    exact benaloh_hr_real_algebra d q f hq
  all_goals exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
    (by norm_num) (PMF.apply_ne_top _ _), PMF.apply_ne_top _ _⟩, PMF.apply_ne_top _ _⟩

private lemma publicKey_hr_real_identity
    (setup : ℕ → PMF PrimeResiduosityDesc) (adversary : AdversaryOf ℕ) (n : ℕ) :
    let gFinReal : Game := (setup n) >>= fun d => (rthResidueDist d.modulus d.r) >>=
      fun z => hrCoinFinGame adversary n d z
    let gFinIdeal : Game := (setup n) >>= fun d => (PMF.uniformOfFintype (ZMod d.modulus)ˣ) >>=
      fun z => hrCoinFinGame adversary n d z
    let gRth (bit : Bool) := Encryption.publicKeyGameOn validMessages
      (rthResiduePublicKeyLaw setup n) encryptMsg adversary bit n
    let gPub (bit : Bool) := Encryption.publicKeyGameOn validMessages (publicKeyLaw setup n)
      encryptMsg adversary bit n
    3 * (Game.succProbability gFinIdeal : ℝ) +
        (Game.succProbability (gRth false) : ℝ) + (Game.succProbability (gPub true) : ℝ) =
      3 * (Game.succProbability gFinReal : ℝ) +
        (Game.succProbability (gRth true) : ℝ) + (Game.succProbability (gPub false) : ℝ) := by
  intro gFinReal gFinIdeal gRth gPub
  have hid : 3 * gFinIdeal true + gRth false true + gPub true true =
      3 * gFinReal true + gRth true true + gPub false true := by
    have hsplit (bit : Bool) : gPub bit true = ((setup n) >>= fun d =>
        (PMF.uniformOfFintype (nonRthResidueFinset d.modulus d.r)) >>= fun z =>
          Encryption.publicKeyGameOn validMessages
            (PMF.pure (publicKey d.modulus d.r z.val.val.val))
            encryptMsg adversary bit n) true := by
      simp only [gPub, publicKeyLaw, Encryption.publicKeyGameOn, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    have hsplitR (bit : Bool) : gRth bit true = ((setup n) >>= fun d =>
        (rthResidueDist d.modulus d.r) >>= fun z =>
          Encryption.publicKeyGameOn validMessages
            (PMF.pure (publicKey d.modulus d.r z.val.val)) encryptMsg adversary bit n) true := by
      simp only [gRth, rthResiduePublicKeyLaw, Encryption.publicKeyGameOn, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    rw [hsplit false, hsplit true, hsplitR false, hsplitR true]
    simp only [gFinIdeal, gFinReal, PMF.monad_bind_eq_bind]
    rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply,
      PMF.bind_apply]
    simp only [← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun d => ?_
    have hstep := congrArg (fun x => setup n d * x) (benaloh_hr_identity_at adversary n d)
    simpa only [mul_add, mul_left_comm, PMF.monad_bind_eq_bind] using hstep
  have htoReal := congrArg ENNReal.toReal hid
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num)
      (PMF.apply_ne_top _ _), PMF.apply_ne_top _ _⟩) (PMF.apply_ne_top _ _),
    ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) (PMF.apply_ne_top _ _))
      (PMF.apply_ne_top _ _),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num)
      (PMF.apply_ne_top _ _), PMF.apply_ne_top _ _⟩) (PMF.apply_ne_top _ _),
    ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) (PMF.apply_ne_top _ _))
      (PMF.apply_ne_top _ _),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at htoReal
  simpa only [ENNReal.toReal_ofNat, ← Game.coe_succProbability] using htoReal

private lemma advantage_hrFin_diff_le
    (setup : ℕ → PMF PrimeResiduosityDesc) (adversary : AdversaryOf ℕ) (n : ℕ) :
    let gFinReal : Game := (setup n) >>= fun d => (rthResidueDist d.modulus d.r) >>=
      fun z => hrCoinFinGame adversary n d z
    let gFinIdeal : Game := (setup n) >>= fun d => (PMF.uniformOfFintype (ZMod d.modulus)ˣ) >>=
      fun z => hrCoinFinGame adversary n d z
    |(Game.succProbability gFinIdeal : ℝ) - Game.succProbability gFinReal| ≤
      (Game.advantage (hrRealGame setup (hrDistinguisher adversary) n)
        (hrIdealGame setup (hrDistinguisher adversary) n) : ℝ) + 2 / (2 : ℝ) ^ n := by
  intro gFinReal gFinIdeal
  have hfinR : Game.advantage (hrRealGame setup (hrDistinguisher adversary) n) gFinReal ≤
      1 / 2 ^ n := by
    simp only [hrRealGame, gFinReal, PMF.monad_bind_eq_bind]
    refine advantage_bind_right_le (setup n) _ _ _ fun d _ => ?_
    exact advantage_bind_right_le _ _ _ _ fun z _ =>
      advantage_hrDistinguisher_fin_at adversary n d z
  have hfinI : Game.advantage (hrIdealGame setup (hrDistinguisher adversary) n) gFinIdeal ≤
      1 / 2 ^ n := by
    simp only [hrIdealGame, gFinIdeal, PMF.monad_bind_eq_bind]
    refine advantage_bind_right_le (setup n) _ _ _ fun d _ => ?_
    exact advantage_bind_right_le _ _ _ _ fun z _ =>
      advantage_hrDistinguisher_fin_at adversary n d z
  have htri := Game.advantage_triangle gFinIdeal
    (hrIdealGame setup (hrDistinguisher adversary) n)
    (hrRealGame setup (hrDistinguisher adversary) n)
  have htri2 := Game.advantage_triangle gFinIdeal
    (hrRealGame setup (hrDistinguisher adversary) n) gFinReal
  have hcombined : Game.advantage gFinIdeal gFinReal ≤
      Game.advantage (hrRealGame setup (hrDistinguisher adversary) n)
        (hrIdealGame setup (hrDistinguisher adversary) n) + 2 / 2 ^ n := by
    calc Game.advantage gFinIdeal gFinReal
        ≤ Game.advantage gFinIdeal (hrRealGame setup (hrDistinguisher adversary) n) +
          Game.advantage (hrRealGame setup (hrDistinguisher adversary) n) gFinReal := htri2
      _ ≤ (Game.advantage (hrIdealGame setup (hrDistinguisher adversary) n)
            (hrRealGame setup (hrDistinguisher adversary) n) +
          Game.advantage gFinIdeal (hrIdealGame setup (hrDistinguisher adversary) n)) +
          Game.advantage (hrRealGame setup (hrDistinguisher adversary) n) gFinReal := by
        gcongr
        calc Game.advantage gFinIdeal (hrRealGame setup (hrDistinguisher adversary) n)
            ≤ Game.advantage gFinIdeal (hrIdealGame setup (hrDistinguisher adversary) n) +
              Game.advantage (hrIdealGame setup (hrDistinguisher adversary) n)
                (hrRealGame setup (hrDistinguisher adversary) n) := htri
          _ = _ := add_comm _ _
      _ ≤ Game.advantage (hrRealGame setup (hrDistinguisher adversary) n)
            (hrIdealGame setup (hrDistinguisher adversary) n) + 2 / 2 ^ n := by
        rw [Game.advantage_comm (hrIdealGame _ _ _) (hrRealGame _ _ _),
          Game.advantage_comm gFinIdeal (hrIdealGame _ _ _)]
        have htwo : (1 : ℝ≥0) / 2 ^ n + 1 / 2 ^ n = 2 / 2 ^ n := by ring
        calc Game.advantage (hrRealGame setup (hrDistinguisher adversary) n)
              (hrIdealGame setup (hrDistinguisher adversary) n) +
              Game.advantage (hrIdealGame setup (hrDistinguisher adversary) n) gFinIdeal +
              Game.advantage (hrRealGame setup (hrDistinguisher adversary) n) gFinReal
            ≤ Game.advantage (hrRealGame setup (hrDistinguisher adversary) n)
                (hrIdealGame setup (hrDistinguisher adversary) n) +
              1 / 2 ^ n + 1 / 2 ^ n := add_le_add (add_le_add le_rfl hfinI) hfinR
          _ = Game.advantage (hrRealGame setup (hrDistinguisher adversary) n)
                (hrIdealGame setup (hrDistinguisher adversary) n) + 2 / 2 ^ n := by
              rw [add_assoc, htwo]
  rw [← Game.coe_advantage]
  exact_mod_cast hcombined

private lemma advantage_publicKeyLaw_vs_rth_le
    (setup : ℕ → PMF PrimeResiduosityDesc) (adversary : AdversaryOf ℕ) (n : ℕ) :
    Game.advantage
      (Encryption.publicKeyGameOn validMessages (publicKeyLaw setup n)
        encryptMsg adversary false n)
      (Encryption.publicKeyGameOn validMessages (publicKeyLaw setup n)
        encryptMsg adversary true n) ≤
      3 * Game.advantage
        (hrRealGame setup (hrDistinguisher adversary) n)
        (hrIdealGame setup (hrDistinguisher adversary) n) +
      Game.advantage
        (Encryption.publicKeyGameOn validMessages (rthResiduePublicKeyLaw setup n)
          encryptMsg adversary false n)
        (Encryption.publicKeyGameOn validMessages (rthResiduePublicKeyLaw setup n)
          encryptMsg adversary true n) +
      6 / 2 ^ n := by
  let gFinReal : Game := (setup n) >>= fun d => (rthResidueDist d.modulus d.r) >>=
    fun z => hrCoinFinGame adversary n d z
  let gFinIdeal : Game := (setup n) >>= fun d => (PMF.uniformOfFintype (ZMod d.modulus)ˣ) >>=
    fun z => hrCoinFinGame adversary n d z
  let gRth (bit : Bool) := Encryption.publicKeyGameOn validMessages (rthResiduePublicKeyLaw setup n)
    encryptMsg adversary bit n
  let gPub (bit : Bool) := Encryption.publicKeyGameOn validMessages (publicKeyLaw setup n)
    encryptMsg adversary bit n
  have hreal_id := publicKey_hr_real_identity setup adversary n
  have hfin_diff := advantage_hrFin_diff_le setup adversary n
  dsimp only at hreal_id hfin_diff
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul, Game.coe_advantage,
    Game.coe_advantage, Game.coe_advantage]
  have hdiff_eq : (Game.succProbability (gPub false) : ℝ) - Game.succProbability (gPub true) =
      3 * ((Game.succProbability gFinIdeal : ℝ) - Game.succProbability gFinReal) +
        ((Game.succProbability (gRth false) : ℝ) - Game.succProbability (gRth true)) := by
    linarith
  have habs : |(Game.succProbability (gPub false) : ℝ) - Game.succProbability (gPub true)| ≤
      3 * |(Game.succProbability gFinIdeal : ℝ) - Game.succProbability gFinReal| +
        |(Game.succProbability (gRth false) : ℝ) - Game.succProbability (gRth true)| := by
    rw [hdiff_eq]
    calc |3 * ((Game.succProbability gFinIdeal : ℝ) - Game.succProbability gFinReal) +
          ((Game.succProbability (gRth false) : ℝ) - Game.succProbability (gRth true))|
        ≤ |3 * ((Game.succProbability gFinIdeal : ℝ) - Game.succProbability gFinReal)| +
          |(Game.succProbability (gRth false) : ℝ) - Game.succProbability (gRth true)| :=
            abs_add_le _ _
      _ = 3 * |(Game.succProbability gFinIdeal : ℝ) - Game.succProbability gFinReal| +
          |(Game.succProbability (gRth false) : ℝ) - Game.succProbability (gRth true)| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
  dsimp only [gPub, gRth] at habs
  simp only [Game.coe_succProbability, Game.coe_advantage] at habs hfin_diff
  push_cast at hfin_diff ⊢
  have h6 : (6 : ℝ) / (2 : ℝ) ^ n = 3 * ((2 : ℝ) / (2 : ℝ) ^ n) := by ring
  linarith

private noncomputable def idealRthEncrypt (d : PrimeResiduosityDesc) : PMF (List Bool) :=
  (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map fun u => encNat (u ^ d.r).val.val

private lemma idealRthEncrypt_eq_shifted (d : PrimeResiduosityDesc) {y : (ZMod d.modulus)ˣ}
    (hy : IsRthResidue d.modulus d.r y) (m : ℕ) :
    (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map
        (fun u : (ZMod d.modulus)ˣ => encNat (y ^ m * u ^ d.r).val.val) =
      idealRthEncrypt d := by
  obtain ⟨w, hw⟩ := hy
  let e : (ZMod d.modulus)ˣ ≃ (ZMod d.modulus)ˣ := Equiv.mulLeft (w ^ m)
  have hfun : (fun u : (ZMod d.modulus)ˣ => encNat (y ^ m * u ^ d.r).val.val) =
      (fun v : (ZMod d.modulus)ˣ => encNat (v ^ d.r).val.val) ∘ e := by
    ext u
    simp only [Function.comp_apply, e, Equiv.coe_mulLeft, mul_pow]
    rw [← pow_mul, mul_comm m d.r, pow_mul, hw]
  rw [hfun, ← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv e]
  rfl

private lemma idealRthEncrypt_eq_unitOrOne (d : PrimeResiduosityDesc) {y : (ZMod d.modulus)ˣ}
    (hy : IsRthResidue d.modulus d.r y) (m : ℕ) :
    idealRthEncrypt d = (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map
        fun u : (ZMod d.modulus)ˣ => encNat (powMod d.modulus y.val.val m *
          powMod d.modulus (unitOrOne d.modulus u.val.val) d.r % d.modulus) := by
  have : Fact (1 < d.modulus) := ⟨d.one_lt_modulus⟩
  rw [← idealRthEncrypt_eq_shifted d hy m]
  congr 1; funext u
  rw [unitOrOne_val_coe_unit u]
  have hz : ((y ^ m * u ^ d.r : (ZMod d.modulus)ˣ).val : ZMod d.modulus) =
      ((powMod d.modulus y.val.val m * powMod d.modulus u.val.val d.r %
        d.modulus : ℕ) : ZMod d.modulus) := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      powMod_of_ne_zero d.modulus_pos.ne', powMod_of_ne_zero d.modulus_pos.ne']
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
  have hv := congrArg ZMod.val hz
  simpa only [ZMod.val_natCast, Nat.mod_mod] using congrArg encNat hv

private noncomputable def idealRthPublicKeyGame
    (setup : ℕ → PMF PrimeResiduosityDesc) (adversary : AdversaryOf ℕ) (n : ℕ) : Game :=
  (setup n) >>= fun d => (rthResidueDist d.modulus d.r) >>= fun y =>
    (ProbComp.eval (adversary.choose n (publicKey d.modulus d.r y.val.val))) >>= fun choice =>
      if validMessages n (publicKey d.modulus d.r y.val.val)
          (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
        (idealRthEncrypt d) >>= fun c =>
          ProbComp.eval (adversary.guess n (ChoiceOut.state choice) c)
      else
        PMF.pure false

private lemma advantage_rthPublicKeyGameOn_bit_le
    (setup : ℕ → PMF PrimeResiduosityDesc) (adversary : AdversaryOf ℕ) (n : ℕ)
    (hsize : ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size) (bit : Bool) :
    Game.advantage
      (Encryption.publicKeyGameOn validMessages (rthResiduePublicKeyLaw setup n)
        encryptMsg adversary bit n)
      (idealRthPublicKeyGame setup adversary n) ≤ 5 / 2 ^ n := by
  simp only [Encryption.publicKeyGameOn, rthResiduePublicKeyLaw, idealRthPublicKeyGame,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  refine advantage_bind_right_le (setup n) _ _ _ fun d hd => ?_
  refine advantage_bind_right_le (rthResidueDist d.modulus d.r) _ _ _ fun y hy => ?_
  refine advantage_bind_right_le _ _ _ _ fun choice _ => ?_
  by_cases hvalid : validMessages n (publicKey d.modulus d.r y.val.val)
      (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) = true
  · simp only [hvalid, ↓reduceIte]
    have hy_mem : y ∈ rthResidueFinset d.modulus d.r := by
      by_contra hnot
      have hy' := (rthResidueDist_eq_uniformOfFinset d.modulus d.r) ▸ hy
      rw [PMF.mem_support_iff, PMF.uniformOfFinset_apply] at hy'
      simp only [hnot, ↓reduceIte, ne_eq, not_true_eq_false] at hy'
    have hy_res : IsRthResidue d.modulus d.r y :=
      (mem_rthResidueFinset_iff d.modulus d.r y).mp hy_mem
    let m := if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice
    let pk := publicKey d.modulus d.r y.val.val
    let K (u : ℕ) : Game := ProbComp.eval (adversary.guess n (ChoiceOut.state choice)
      (encNat (powMod d.modulus y.val.val m *
        powMod d.modulus (unitOrOne d.modulus u) d.r % d.modulus)))
    have h1 : (ProbComp.eval (encryptMsg n pk m)).bind
        (fun c => ProbComp.eval (adversary.guess n (ChoiceOut.state choice) c)) =
        (ProbComp.eval (ProbComp.sampleModNat (n + (encNat d.modulus).length) d.modulus)).bind
          K := by
      rw [eval_encryptMsg]
      simp only [pk, pkModulus_publicKey, pkBlockSize_publicKey, pkBase_publicKey, PMF.bind_map, K]
      rfl
    have h2 : (idealRthEncrypt d).bind
        (fun c => ProbComp.eval (adversary.guess n (ChoiceOut.state choice) c)) =
        (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun u => K u.val.val := by
      rw [idealRthEncrypt_eq_unitOrOne d hy_res m, PMF.bind_map]; rfl
    rw [h1, h2]
    exact Game.advantage_sampleModNat_units_le d.prime_p d.prime_q d.p_ne_q
      (hsize d hd).1 (hsize d hd).2 K
  · simp only [hvalid]
    exact (Game.advantage_self _).trans_le zero_le

private lemma advantage_rthPublicKeyGameOn_le
    (setup : ℕ → PMF PrimeResiduosityDesc) (adversary : AdversaryOf ℕ) (n : ℕ)
    (hsize : ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size) :
    Game.advantage
      (Encryption.publicKeyGameOn validMessages (rthResiduePublicKeyLaw setup n)
        encryptMsg adversary false n)
      (Encryption.publicKeyGameOn validMessages (rthResiduePublicKeyLaw setup n)
        encryptMsg adversary true n) ≤ 10 / 2 ^ n := by
  calc Game.advantage _ _
      ≤ Game.advantage _ (idealRthPublicKeyGame setup adversary n) +
          Game.advantage (idealRthPublicKeyGame setup adversary n) _ :=
        Game.advantage_triangle _ _ _
    _ ≤ 5 / 2 ^ n + 5 / 2 ^ n :=
        add_le_add (advantage_rthPublicKeyGameOn_bit_le setup adversary n hsize false)
          ((Game.advantage_comm _ _).trans_le
            (advantage_rthPublicKeyGameOn_bit_le setup adversary n hsize true))
    _ = 10 / 2 ^ n := by ring

/-- Concrete IND-CPA bound for Benaloh encryption: for any key generator `gen` whose support has
`n`-bit prime factors, the word-level IND-CPA advantage is at most
`3 * Adv_HR + 17 / 2 ^ n`. -/
theorem advantage_benalohGameOn_le_higherResiduosity
    {gen : ℕ → ProbComp PrimeResiduosityDesc} {n : ℕ}
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : AdversaryOf ℕ) :
    Encryption.advantage (Encryption.gameOn validMessages (keyGen gen) encryptMsg adversary) n ≤
      3 * Game.advantage
        (hrRealGame (fun k => ProbComp.eval (gen k)) (hrDistinguisher adversary) n)
        (hrIdealGame (fun k => ProbComp.eval (gen k)) (hrDistinguisher adversary) n) +
      17 / 2 ^ n := by
  let setup := fun k => ProbComp.eval (gen k)
  have hhop (bit : Bool) :
      Game.advantage
        (ProbComp.eval (Encryption.gameOn validMessages (keyGen gen) encryptMsg adversary bit n))
        (Encryption.publicKeyGameOn validMessages (publicKeyLaw setup n)
          encryptMsg adversary bit n) ≤
        1 / 2 ^ (n + 1) := by
    rw [Encryption.eval_gameOn_eq_publicKeyGameOn]
    exact Game.advantage_bind_le_of_closeTo (closeTo_keyGen_publicKeyLaw gen n) _
  have h4 := Game.advantage_four_hop_le (hhop false) (hhop true)
  have hpub := advantage_publicKeyLaw_vs_rth_le setup adversary n
  have hrth := advantage_rthPublicKeyGameOn_le setup adversary n hsize
  have htwo : (1 : ℝ≥0) / 2 ^ (n + 1) + 1 / 2 ^ (n + 1) = 1 / 2 ^ n := by
    rw [pow_succ]; ring
  calc Encryption.advantage
        (Encryption.gameOn validMessages (keyGen gen) encryptMsg adversary) n
      ≤ (1 / 2 ^ (n + 1) : ℝ≥0) +
          Game.advantage
            (Encryption.publicKeyGameOn validMessages (publicKeyLaw setup n)
              encryptMsg adversary false n)
            (Encryption.publicKeyGameOn validMessages (publicKeyLaw setup n)
              encryptMsg adversary true n) +
          (1 / 2 ^ (n + 1) : ℝ≥0) := h4
    _ ≤ (1 / 2 ^ (n + 1) : ℝ≥0) +
          (3 * Game.advantage (hrRealGame setup (hrDistinguisher adversary) n)
              (hrIdealGame setup (hrDistinguisher adversary) n) +
            10 / 2 ^ n + 6 / 2 ^ n) +
          (1 / 2 ^ (n + 1) : ℝ≥0) := by
        gcongr
        exact hpub.trans (by gcongr)
    _ = 3 * Game.advantage (hrRealGame setup (hrDistinguisher adversary) n)
            (hrIdealGame setup (hrDistinguisher adversary) n) +
          (16 / 2 ^ n + (1 / 2 ^ (n + 1) + 1 / 2 ^ (n + 1))) := by ring
    _ = 3 * Game.advantage (hrRealGame setup (hrDistinguisher adversary) n)
            (hrIdealGame setup (hrDistinguisher adversary) n) +
          17 / 2 ^ n := by rw [htwo]; ring

/-- Step toward #5293: if Higher Residuosity is hard relative to `fun k => ProbComp.eval (gen k)`
and `gen n` generates primes of bit-length at least `n`, then `(keyGen gen, encryptMsg)` is
`INDCPAOn validMessages encNat`-secure against all uniform strict-PPT adversaries. -/
theorem indcpaOn_benaloh_of_higherResiduosityHard
    {gen : ℕ → ProbComp PrimeResiduosityDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hHR : HigherResiduosityHard fun k => ProbComp.eval (gen k)) :
    Encryption.INDCPAOn validMessages encNat (keyGen gen) encryptMsg := by
  intro adversary hadv
  have hD := hHR (hrDistinguisher adversary) (isPPTOn_hrDistinguisher hadv)
  refine negligible_of_le ((hD.const_mul 3).add (negligible_const_div_two_pow 17)) fun n => ?_
  dsimp only
  exact advantage_benalohGameOn_le_higherResiduosity (hsize n) adversary

end

end Cslib.Crypto.Benaloh
