/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AnonHelpers
public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Defs
import CslibFrontier.Crypto.Models.AIROM.PointReprogram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Presampled-Mass Bounds for Salted Group Signature Signer-Anonymity

This internal helper module isolates the finite counting and averaging bounds over the fixed
set `O.fixed` of a `P`-bit-fixing oracle used by
`CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AnonBFROM`:

* `Cslib.Crypto.AIROM.SaltedGroupSig.bad_fixed_enc_mass_le`: the probability that a fresh tuple
  `(a, msk, osk, r)` hits `(a, .enc (spec.opkOf osk) r) in O.fixed` is at most
  `P / (|Salt| * |Rnd|)` (derived directly from `Cslib.Crypto.AIROM.badFixedMassEmb_le`).
* `Cslib.Crypto.AIROM.SaltedGroupSig.sum_fixedSaltSigCount_avg_le`: averaging the per-salt
  signature-slice collision term `(fixedSaltSigCount a O.fixed + T) / 2 ^ kLen` over a uniform
  salt yields `P / (|Salt| * 2 ^ kLen) + T / 2 ^ kLen`.
-/

namespace Cslib.Crypto.AIROM.SaltedGroupSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

variable {Salt MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype OPK] [DecidableEq OPK] [Fintype Rnd] [Nonempty Rnd] [DecidableEq Rnd]
  [Fintype MPK] [DecidableEq MPK] [Fintype CTHead] [DecidableEq CTHead]
  [Fintype M] [DecidableEq M] [Fintype Com] [DecidableEq Com] {kLen : ℕ}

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
  let pkGen : ProbComp (MSK × OSK) := mskGen >>= fun msk => oskGen >>= fun osk => pure (msk, osk)
  have h := badFixedMassEmb_le O pkGen
    (fun a pk r => (a, .enc (spec.opkOf pk.2) r))
    (fun _ ⟨a₁, r₁⟩ ⟨a₂, r₂⟩ heq => by
      obtain ⟨ha, hinp⟩ := Prod.mk.inj heq
      injection hinp with _ hr
      exact Prod.ext ha hr)
  have heq : (μ.bind fun q => let (a, _, osk, r) := q
      PMF.pure (decide ((a, .enc (spec.opkOf osk) r) ∈ O.fixed))) =
      (PMF.uniformOfFintype Salt).bind fun a =>
        (ProbComp.eval pkGen).bind fun pk =>
          (PMF.uniformOfFintype Rnd).bind fun r =>
            PMF.pure (decide ((a, .enc (spec.opkOf pk.2) r) ∈ O.fixed)) := by
    simp only [μ, pkGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rw [heq]
  exact_mod_cast h

omit [Fintype OPK] [DecidableEq OPK] [Fintype Rnd] [Nonempty Rnd] [DecidableEq Rnd]
  [Fintype MPK] [DecidableEq MPK] [Fintype CTHead] [DecidableEq CTHead]
  [Fintype M] [DecidableEq M] [Fintype Com] [DecidableEq Com] in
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
