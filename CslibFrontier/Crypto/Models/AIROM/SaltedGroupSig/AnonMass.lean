/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AnonHelpers
public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Games
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Presampled-Mass Bounds for Salted Group Signature Signer-Anonymity

This internal helper module isolates the finite counting and averaging bounds over the fixed
set `O.fixed` of a `P`-bit-fixing oracle used by
`CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AnonBFROM`:

* `Cslib.Crypto.AIROM.SaltedGroupSig.card_fixed_enc_slice_le`: at most `P` pairs `(a, r)` have
  `(a, .enc opk r) in O.fixed` for any fixed opener public key `opk`.
* `Cslib.Crypto.AIROM.SaltedGroupSig.bad_fixed_enc_mass_le`: the probability that a fresh tuple
  `(a, msk, osk, r)` hits `(a, .enc (spec.opkOf osk) r) in O.fixed` is at most
  `P / (|Salt| * |Rnd|)`.
* `Cslib.Crypto.AIROM.SaltedGroupSig.sum_fixedSaltSigCount_avg_le`: averaging the per-salt
  signature-slice collision term `(fixedSaltSigCount a O.fixed + T) / 2 ^ kLen` over a uniform
  salt yields `P / (|Salt| * 2 ^ kLen) + T / 2 ^ kLen`.
-/

namespace Cslib.Crypto.AIROM.SaltedGroupSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

variable {Salt MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype OPK] [DecidableEq OPK] [Fintype Rnd] [Nonempty Rnd] [DecidableEq Rnd]
  [Fintype MPK] [DecidableEq MPK] [Fintype CTHead] [DecidableEq CTHead]
  [Fintype M] [DecidableEq M] [Fintype Com] [DecidableEq Com]
  [Fintype ComRnd] [Nonempty ComRnd] {kLen : ℕ}

/-- Singleton extractor projecting `(a, .enc opk r)` coordinates matching `opk` to `{(a, r)}`. -/
@[expose] public def encSingleton (opk : OPK)
    (d : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen) : Finset (Salt × Rnd) :=
  match d with
  | (a', .enc opk' r') => if opk' = opk then {(a', r')} else ∅
  | (_, .sig _ _ _ _) => ∅

omit [Nonempty Salt] [Fintype OPK] [Nonempty Rnd] [Fintype MPK] [Fintype CTHead] [Fintype M]
  [Fintype Com] in
/-- For any opener public key `opk`, at most `P` salt-randomness pairs `(a, r)` have
`(a, .enc opk r)` fixed in a `P`-bit-fixing oracle `O`. -/
public theorem card_fixed_enc_slice_le {P : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P) (opk : OPK) :
    ∑ a : Salt, ∑ r : Rnd, (if (a, .enc opk r) ∈ O.fixed then 1 else 0) ≤ P := by
  let s : Finset (Salt × Rnd) := O.fixed.biUnion (encSingleton opk)
  have heq : ∑ a : Salt, ∑ r : Rnd, (if (a, .enc opk r) ∈ O.fixed then 1 else 0) = s.card := by
    rw [← Fintype.sum_prod_type',
      show s.card = ∑ p : Salt × Rnd, if p ∈ s then 1 else 0 by simp]
    refine Finset.sum_congr rfl fun ⟨a, r⟩ _ => ?_
    have hm : (a, .enc opk r) ∈ O.fixed ↔ (a, r) ∈ s := by
      constructor
      · intro h
        exact Finset.mem_biUnion.mpr ⟨(a, .enc opk r), h, by simp [encSingleton]⟩
      · intro h
        obtain ⟨d, hd, hds⟩ := Finset.mem_biUnion.mp h
        rcases d with ⟨a', ⟨opk', r'⟩ | ⟨_, _, _, _⟩⟩
        · by_cases ho : opk' = opk
          · simp only [encSingleton, ho, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq] at hds
            rcases hds with ⟨rfl, rfl⟩
            rwa [ho] at hd
          · simp [encSingleton, ho] at hds
        · simp [encSingleton] at hds
    simp [hm]
  rw [heq]
  have hcard : s.card ≤ O.fixed.card := Finset.card_biUnion_le.trans <|
    (Finset.sum_le_sum (g := fun _ => 1) fun d _ => by
      rcases d with ⟨a', ⟨opk', r'⟩ | ⟨_, _, _, _⟩⟩
      · by_cases ho : opk' = opk
        · simp [encSingleton, ho]
        · simp [encSingleton, ho]
      · simp [encSingleton]).trans_eq (by simp)
  exact hcard.trans O.card_le

omit [Fintype OPK] [Fintype MPK] [Fintype CTHead] [Fintype M] [Fintype Com] in
/-- The probability that a fresh `(a, msk, osk, r)` tuple lands on a presampled opener
coordinate `(a, .enc (spec.opkOf osk) r) in O.fixed` is at most `P / (|Salt| * |Rnd|)`. -/
public theorem bad_fixed_enc_mass_le {P : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK) :
    let μ := (PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval mskGen).bind fun msk =>
      (ProbComp.eval oskGen).bind fun osk => (PMF.uniformOfFintype Rnd).bind fun r =>
        PMF.pure (a, msk, osk, r)
    (Game.succProbability (μ.bind fun q => let (a, _, osk, r) := q
      PMF.pure (decide ((a, .enc (spec.opkOf osk) r) ∈ O.fixed))) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Rnd : ℝ)) := by
  intro μ
  have hS0 : (Fintype.card Salt : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hR0 : (Fintype.card Rnd : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have henn : (μ.bind fun q => let (a, _, osk, r) := q
      PMF.pure (decide ((a, .enc (spec.opkOf osk) r) ∈ O.fixed))) true ≤
      (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * (Fintype.card Rnd : ℝ≥0∞)) := by
    simp only [μ, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm (PMF.uniformOfFintype Salt)]
    have hosk (osk : OSK) : ((PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype Rnd).bind fun r =>
          PMF.pure (decide ((a, .enc (spec.opkOf osk) r) ∈ O.fixed))) true ≤
        (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * (Fintype.card Rnd : ℝ≥0∞)) := by
      simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, ← Finset.mul_sum]
      have hc' : ∑ a : Salt, ∑ r : Rnd,
          PMF.pure (decide ((a, .enc (spec.opkOf osk) r) ∈ O.fixed)) true ≤ (P : ℝ≥0∞) := by
        have hnat : (∑ a : Salt, ∑ r : Rnd,
            (if (a, .enc (spec.opkOf osk) r) ∈ O.fixed then (1 : ℝ≥0∞) else 0)) ≤ (P : ℝ≥0∞) := by
          exact_mod_cast card_fixed_enc_slice_le O (spec.opkOf osk)
        simpa only [PMF.pure_apply, Bool.true_eq, decide_eq_true_eq] using hnat
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc' zero_le) zero_le).trans_eq ?_
      rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hS0) (Or.inl (ENNReal.natCast_ne_top _))]
      ring
    rw [PMF.bind_apply]
    refine (tsum_le_tsum fun msk => mul_le_mul_of_nonneg_left ?_ zero_le).trans_eq
      (by rw [ENNReal.tsum_mul_right, (ProbComp.eval mskGen).tsum_coe, one_mul])
    rw [PMF.bind_comm (PMF.uniformOfFintype Salt), PMF.bind_apply]
    exact (tsum_le_tsum fun osk => mul_le_mul_of_nonneg_left (hosk osk) zero_le).trans_eq
      (by rw [ENNReal.tsum_mul_right, (ProbComp.eval oskGen).tsum_coe, one_mul])
  have hne : (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * (Fintype.card Rnd : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (mul_ne_zero hS0 hR0)
  rw [Game.coe_succProbability]
  simpa only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast] using
    ENNReal.toReal_mono hne henn

omit [Fintype OPK] [DecidableEq OPK] [Fintype Rnd] [Nonempty Rnd] [DecidableEq Rnd]
  [Fintype MPK] [DecidableEq MPK] [Fintype CTHead] [DecidableEq CTHead]
  [Fintype M] [DecidableEq M] [Fintype Com] [DecidableEq Com]
  [Fintype ComRnd] [Nonempty ComRnd] in
/-- Averaging the per-salt signature-slice collision bound over a uniform salt yields
`c * (P / (|Salt| * 2 ^ kLen)) + c * (T / 2 ^ kLen)`. -/
public theorem sum_fixedSaltSigCount_avg_le {P T : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    {c : ℝ} (hc : 0 ≤ c) :
    (Fintype.card Salt : ℝ)⁻¹ *
      ∑ a : Salt, c * (((fixedSaltSigCount a O.fixed + T : ℕ) : ℝ) / (2 : ℝ) ^ kLen) ≤
      c * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ kLen)) +
        c * ((T : ℝ) / (2 : ℝ) ^ kLen) := by
  have hS_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hcnt : (∑ a : Salt, (fixedSaltSigCount a O.fixed : ℝ)) ≤ (P : ℝ) := by
    exact_mod_cast (sum_fixedSaltSigCount_le O.fixed).trans O.card_le
  have hsum_split :
      ∑ a : Salt, c * (((fixedSaltSigCount a O.fixed + T : ℕ) : ℝ) / (2 : ℝ) ^ kLen) =
        c * ((∑ a : Salt, (fixedSaltSigCount a O.fixed : ℝ)) / (2 : ℝ) ^ kLen) +
          (Fintype.card Salt : ℝ) * (c * ((T : ℝ) / (2 : ℝ) ^ kLen)) := by
    push_cast
    simp_rw [add_div, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum_split, mul_add, ← mul_assoc (Fintype.card Salt : ℝ)⁻¹ (Fintype.card Salt : ℝ),
    inv_mul_cancel₀ hS_pos.ne', one_mul]
  have hle1 : (Fintype.card Salt : ℝ)⁻¹ *
      (c * ((∑ a : Salt, (fixedSaltSigCount a O.fixed : ℝ)) / (2 : ℝ) ^ kLen)) ≤
      c * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ kLen)) := by
    have h1 : (Fintype.card Salt : ℝ)⁻¹ *
        (c * ((∑ a : Salt, (fixedSaltSigCount a O.fixed : ℝ)) / (2 : ℝ) ^ kLen)) ≤
        (Fintype.card Salt : ℝ)⁻¹ * (c * ((P : ℝ) / (2 : ℝ) ^ kLen)) := by gcongr
    refine h1.trans_eq ?_
    field_simp [hS_pos.ne']
  linarith

end Cslib.Crypto.AIROM.SaltedGroupSig
