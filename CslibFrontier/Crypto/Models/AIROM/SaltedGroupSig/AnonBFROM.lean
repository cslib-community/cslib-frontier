/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Games
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AnonCoupling
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AnonMass
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete `BF-ROM` Full-Key-Exposure Signer-Anonymity Reduction Steps for Salted Group Signatures

This module proves concrete `(P, T)`-`BF-ROM` full-key-exposure signer-anonymity intermediate
reduction steps (not standalone computational anonymity theorems; for `T >= 1` the bounds are
query-bounded reductions over computationally unbounded online adversaries without a certified
reduction efficiency witness, tracked in #25914) for the salted random-oracle Group Signature
scheme defined in `CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Defs` and
`CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Games`.

For every `P, T : Nat` (including `P = 0`, `T = 0`, and `|Salt| = 1`):

* Real-vs-Ideal anonymity reduces to the blind opener-seed-hitting experiment
  `saltedGroupSigAnonHitExperiment` with concrete error
  `P / (|Salt| * |Rnd|) + P / (|Salt| * 2 ^ kLen) + T / 2 ^ kLen`.
* Left-vs-Right full-key-exposure signer-anonymity charges presampled opener coordinates
  `(a, .enc opk r) in O.fixed` only once before applying the triangle inequality through the
  identity-blind ideal experiment, yielding
  `P / (|Salt| * |Rnd|) + 2 * P / (|Salt| * 2 ^ kLen) + 2 * T / 2 ^ kLen + 2 * Pr[AnonHit]`.
* By opener trapdoor invertibility (`spec.decHead_encHead`), `saltedGroupSigAnonHitExperiment` and
  the opener header one-wayness experiment `saltedGroupSigAnonInvertExperiment` induce identical
  `BF-ROM` games unconditionally.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedGroupSigAnonRealIdeal_le`: `(P, T)`-`BF-ROM` real-vs-ideal
  signer-anonymity bound.
* `Cslib.Crypto.AIROM.bfrom_saltedGroupSigAnonLR_le`: `(P, T)`-`BF-ROM` left-vs-right
  full-key-exposure signer-anonymity bound.
* `Cslib.Crypto.AIROM.bfrom_saltedGroupSigAnonHit_eq_invert`: exact equivalence between
  opener-seed hitting and opener header preimage extraction.
* `Cslib.Crypto.AIROM.bfrom_saltedGroupSigAnonRealIdeal_le_invert`,
  `Cslib.Crypto.AIROM.bfrom_saltedGroupSigAnonLR_le_invert`: one-wayness corollaries.
* `Cslib.Crypto.AIROM.succProbability_saltedGroupSigAnonHit_eq_zero_of_zero_queries`: any
  `0`-RO-query online adversary has zero hitting probability.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp SaltedGroupSig
open scoped NNReal ENNReal Probability

variable {Salt MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype OPK] [DecidableEq OPK] [Fintype Rnd] [Nonempty Rnd] [DecidableEq Rnd]
  [Fintype MPK] [DecidableEq MPK] [Fintype CTHead] [DecidableEq CTHead]
  [Fintype M] [DecidableEq M] [Fintype Com] [DecidableEq Com]
  [Fintype ComRnd] [Nonempty ComRnd] {kLen : ℕ}

private theorem bind_comm_quad {α β γ δ ε ζ : Type}
    (μ : PMF α) (ν₁ : PMF β) (ν₂ : PMF γ) (ν₃ : PMF δ) (ν₄ : PMF ε)
    (k : α → β → γ → δ → ε → PMF ζ) :
    (μ.bind fun h => ν₁.bind fun a => ν₂.bind fun b => ν₃.bind fun c => ν₄.bind fun d =>
        k h a b c d) =
      (ν₁.bind fun a => ν₂.bind fun b => ν₃.bind fun c => ν₄.bind fun d =>
        PMF.pure (a, b, c, d)).bind fun q =>
        let (a, b, c, d) := q
        μ.bind fun h => k h a b c d := by
  simp only [PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind ν₁) (funext fun _ => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind ν₂) (funext fun _ => ?_)
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind ν₃) (funext fun _ => PMF.bind_comm ..)

omit [Fintype OPK] [DecidableEq OPK] [Fintype Rnd] [Nonempty Rnd] [DecidableEq Rnd]
  [Fintype MPK] [DecidableEq MPK] [Fintype CTHead] [DecidableEq CTHead]
  [Fintype M] [DecidableEq M] [Fintype Com] [DecidableEq Com]
  [Fintype ComRnd] [Nonempty ComRnd] in
private theorem avg_fixed_sig_err_le {P T : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    (ν : Salt → PMF (MSK × OSK × Rnd)) {c : ℝ} (hc : 0 ≤ c) :
    let μ := (PMF.uniformOfFintype Salt).bind fun a => (ν a).map fun p => (a, p)
    let errAt (a : Salt) : ℝ≥0∞ :=
      ENNReal.ofReal (c * (((fixedSaltSigCount a O.fixed + T : ℕ) : ℝ) / (2 : ℝ) ^ kLen))
    ∑' q, μ q * errAt q.1 ≤
      ENNReal.ofReal (c * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ kLen)) +
        c * ((T : ℝ) / (2 : ℝ) ^ kLen)) := by
  classical
  intro μ errAt
  have hS_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hq_eq : ∑' q, μ q * errAt q.1 = (Fintype.card Salt : ℝ≥0∞)⁻¹ * ∑ a : Salt, errAt a := by
    have hproj : (∑' q, μ q * errAt q.1) = ∑' a : Salt, PMF.uniformOfFintype Salt a * errAt a := by
      simp only [μ, PMF.bind_apply, PMF.map_apply]
      simp_rw [← ENNReal.tsum_mul_right]
      rw [tsum_comm]
      refine tsum_congr fun a => ?_
      simp_rw [mul_assoc, ENNReal.tsum_mul_left]
      refine congrArg (PMF.uniformOfFintype Salt a * ·) ?_
      simp_rw [← ENNReal.tsum_mul_right]
      rw [tsum_comm]
      refine (tsum_congr fun p => ?_).trans
        (by rw [ENNReal.tsum_mul_right, (ν a).tsum_coe, one_mul])
      rw [tsum_eq_single (a, p)]
      · simp
      · intro x hx
        rw [ite_eq_right hx, zero_mul]
    rw [hproj, tsum_fintype]
    simp [PMF.uniformOfFintype_apply, ← Finset.mul_sum]
  rw [hq_eq, show (Fintype.card Salt : ℝ≥0∞)⁻¹ = ENNReal.ofReal (Fintype.card Salt : ℝ)⁻¹ by
      rw [ENNReal.ofReal_inv_of_pos hS_pos, ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_sum_of_nonneg fun a _ => by positivity,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (sum_fixedSaltSigCount_avg_le (T := T) O hc)

omit [Fintype OPK] [DecidableEq OPK] [DecidableEq Rnd] [Fintype MPK] [DecidableEq MPK]
  [Fintype CTHead] [DecidableEq CTHead] [Fintype M] [DecidableEq M] [Fintype Com] [DecidableEq Com]
  [Fintype ComRnd] [Nonempty ComRnd] in
private theorem avg_anon_split_fixed {P T : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    (g₁ g₂ hit : Salt → MSK → OSK → Rnd → Game) {c : ℝ} (hc : 0 ≤ c)
    (hfree : ∀ a msk osk r, (a, .enc (spec.opkOf osk) r) ∉ O.fixed →
      (Game.advantage (g₁ a msk osk r) (g₂ a msk osk r) : ℝ) ≤
        c * (((fixedSaltSigCount a O.fixed + T : ℕ) : ℝ) / (2 : ℝ) ^ kLen +
          (Game.succProbability (hit a msk osk r) : ℝ))) :
    let μ := (PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval mskGen).bind fun msk =>
      (ProbComp.eval oskGen).bind fun osk => (PMF.uniformOfFintype Rnd).bind fun r =>
        PMF.pure (a, msk, osk, r)
    let eval (h : Salt → MSK → OSK → Rnd → Game) : Game :=
      μ.bind fun q =>
        let (a, msk, osk, r) := q
        h a msk osk r
    (Game.advantage (eval g₁) (eval g₂) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Rnd : ℝ)) +
        c * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ kLen)) +
        c * ((T : ℝ) / (2 : ℝ) ^ kLen) +
        c * (Game.succProbability (eval hit) : ℝ) := by
  classical
  intro μ eval
  let ν : Salt → PMF (MSK × OSK × Rnd) := fun _ =>
    (ProbComp.eval mskGen).bind fun msk => (ProbComp.eval oskGen).bind fun osk =>
      (PMF.uniformOfFintype Rnd).bind fun r => PMF.pure (msk, osk, r)
  have hμ_eq : μ = (PMF.uniformOfFintype Salt).bind fun a => (ν a).map fun p => (a, p) := by
    simp [μ, ν, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  let cNN : ℝ≥0∞ := ENNReal.ofReal c
  let errAt (a : Salt) : ℝ≥0∞ :=
    ENNReal.ofReal (c * (((fixedSaltSigCount a O.fixed + T : ℕ) : ℝ) / (2 : ℝ) ^ kLen))
  let badAt : Salt × MSK × OSK × Rnd → Game :=
    fun ⟨a, _, osk, r⟩ => PMF.pure (decide ((a, .enc (spec.opkOf osk) r) ∈ O.fixed))
  let hitAt : Salt × MSK × OSK × Rnd → Game := fun ⟨a, msk, osk, r⟩ => hit a msk osk r
  have hpt (q : Salt × MSK × OSK × Rnd) :
      (Game.advantage ((fun ⟨a, msk, osk, r⟩ => g₁ a msk osk r) q)
        ((fun ⟨a, msk, osk, r⟩ => g₂ a msk osk r) q) : ℝ≥0∞) ≤
        badAt q true + (errAt q.1 + cNN * hitAt q true) := by
    rcases q with ⟨a, msk, osk, r⟩
    by_cases hp : (a, .enc (spec.opkOf osk) r) ∈ O.fixed
    · simp only [badAt, hp, decide_true, PMF.pure_apply_self]
      exact (ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)).trans le_self_add
    · simp only [badAt, hitAt, hp, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        zero_add]
      have hne : errAt a + cNN * hit a msk osk r true ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)⟩
      refine (ENNReal.toReal_le_toReal ENNReal.coe_ne_top hne).mp ?_
      rw [ENNReal.coe_toReal, ENNReal.toReal_add ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)),
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
      have hreal := hfree a msk osk r hp
      rw [Game.coe_succProbability] at hreal
      linarith
  have hbd_enn : (Game.advantage (eval g₁) (eval g₂) : ℝ≥0∞) ≤
      (μ.bind badAt) true +
        (ENNReal.ofReal (c * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ kLen)) +
          c * ((T : ℝ) / (2 : ℝ) ^ kLen)) + cNN * eval hit true) := by
    refine (Game.coe_advantage_bind_le_tsum μ _ _).trans <|
      (tsum_le_tsum fun q => (mul_le_mul_of_nonneg_left (hpt q) zero_le).trans_eq
        (by rw [mul_add, mul_add])).trans ?_
    rw [tsum_add, tsum_add, ← PMF.bind_apply]
    refine add_le_add le_rfl (add_le_add (hμ_eq ▸ avg_fixed_sig_err_le (T := T) O ν hc) ?_)
    rw [show eval hit true = ∑' q, μ q * hitAt q true from PMF.bind_apply ..,
      ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun _ => (mul_left_comm ..).le
  have hne3 : cNN * eval hit true ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hne3⟩⟩) hbd_enn
  simp only [cNN, ENNReal.coe_toReal,
    ENNReal.toReal_add (PMF.apply_ne_top _ _)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hne3⟩),
    ENNReal.toReal_add ENNReal.ofReal_ne_top hne3, ENNReal.toReal_mul] at hr
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hc, ← Game.coe_succProbability,
    ← Game.coe_succProbability] at hr
  linarith [bad_fixed_enc_mass_le O spec mskGen oskGen]

/-- **BF-ROM Salted Group Signature Real-vs-Ideal Signer-Anonymity Reduction Step** (not a
standalone computational anonymity theorem; query-bounded intermediate reduction without a
certified reduction efficiency witness, tracked in #25914). Holds unconditionally for every
`P, T : Nat` (including `P = 0`, `T = 0`, and `|Salt| = 1`). -/
public theorem bfrom_saltedGroupSigAnonRealIdeal_le {P T : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK) (side : Bool)
    {B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (saltedGroupSigAnonRealExperiment spec mskGen oskGen side) B)
      (bfromGame O (saltedGroupSigAnonIdealExperiment spec mskGen oskGen) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Rnd : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ kLen) +
        (T : ℝ) / (2 : ℝ) ^ kLen +
        (Game.succProbability
          (bfromGame O (saltedGroupSigAnonHitExperiment spec mskGen oskGen) B) : ℝ) := by
  simp only [bfromGame, evalAgainstOracle, saltedGroupSigAnonRealExperiment,
    saltedGroupSigAnonIdealExperiment, saltedGroupSigAnonHitExperiment,
    run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  simp_rw [bind_comm_quad O.toPMF]
  simpa only [one_mul] using avg_anon_split_fixed (T := T) O spec mskGen oskGen
    (fun a msk osk r => O.toPMF.bind fun H =>
      ProbComp.eval ((saltedGroupSigAnonRealBody spec side B a msk (spec.opkOf osk) r).run
        fun x => pure (H x)))
    (fun a msk osk r => O.toPMF.bind fun H =>
      ProbComp.eval ((saltedGroupSigAnonIdealBody spec B a msk (spec.opkOf osk)
        (spec.encHead (spec.opkOf osk) r)).run fun x => pure (H x)))
    (fun a msk osk r => O.toPMF.bind fun H =>
      (ProbComp.eval (((simulateState logHandler (saltedGroupSigAnonIdealBody spec B a msk
        (spec.opkOf osk) (spec.encHead (spec.opkOf osk) r))).run []).run
          fun x => pure (H x))).bind fun z =>
        PMF.pure (List.any z.2 fun entry => decide (entry.1 = (a, .enc (spec.opkOf osk) r))))
    zero_le_one fun a msk osk r hf => by
      simpa only [one_mul] using adv_unfixed_anon_le O spec side hB a msk (spec.opkOf osk) r hf

/-- **BF-ROM Salted Group Signature Left-vs-Right Full-Key-Exposure Signer-Anonymity Reduction
Step** (not a standalone computational anonymity theorem; query-bounded intermediate reduction
without a certified reduction efficiency witness, tracked in #25914). Presampled opener coordinates
`(a, .enc opk r) in O.fixed` are charged only once. -/
public theorem bfrom_saltedGroupSigAnonLR_le {P T : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    {B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (saltedGroupSigAnonRealExperiment spec mskGen oskGen false) B)
      (bfromGame O (saltedGroupSigAnonRealExperiment spec mskGen oskGen true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Rnd : ℝ)) +
        2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ kLen)) +
        2 * ((T : ℝ) / (2 : ℝ) ^ kLen) +
        2 * (Game.succProbability
          (bfromGame O (saltedGroupSigAnonHitExperiment spec mskGen oskGen) B) : ℝ) := by
  simp only [bfromGame, evalAgainstOracle, saltedGroupSigAnonRealExperiment,
    saltedGroupSigAnonHitExperiment,
    run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  simp_rw [bind_comm_quad O.toPMF]
  refine avg_anon_split_fixed (T := T) O spec mskGen oskGen
    (fun a msk osk r => O.toPMF.bind fun H =>
      ProbComp.eval ((saltedGroupSigAnonRealBody spec false B a msk (spec.opkOf osk) r).run
        fun x => pure (H x)))
    (fun a msk osk r => O.toPMF.bind fun H =>
      ProbComp.eval ((saltedGroupSigAnonRealBody spec true B a msk (spec.opkOf osk) r).run
        fun x => pure (H x)))
    (fun a msk osk r => O.toPMF.bind fun H =>
      (ProbComp.eval (((simulateState logHandler (saltedGroupSigAnonIdealBody spec B a msk
        (spec.opkOf osk) (spec.encHead (spec.opkOf osk) r))).run []).run
          fun x => pure (H x))).bind fun z =>
        PMF.pure (List.any z.2 fun entry => decide (entry.1 = (a, .enc (spec.opkOf osk) r))))
    zero_le_two fun a msk osk r hf => ?_
  let gL : Game := O.toPMF.bind fun H =>
    ProbComp.eval ((saltedGroupSigAnonRealBody spec false B a msk (spec.opkOf osk) r).run
      fun x => pure (H x))
  let gR : Game := O.toPMF.bind fun H =>
    ProbComp.eval ((saltedGroupSigAnonRealBody spec true B a msk (spec.opkOf osk) r).run
      fun x => pure (H x))
  let mid : Game := O.toPMF.bind fun H =>
    ProbComp.eval ((saltedGroupSigAnonIdealBody spec B a msk (spec.opkOf osk)
      (spec.encHead (spec.opkOf osk) r)).run fun x => pure (H x))
  have hL := adv_unfixed_anon_le O spec false hB a msk (spec.opkOf osk) r hf
  have hR := adv_unfixed_anon_le O spec true hB a msk (spec.opkOf osk) r hf
  rw [Game.advantage_comm] at hR
  have htri : (Game.advantage gL gR : ℝ) ≤ (Game.advantage gL mid : ℝ) + (Game.advantage mid gR : ℝ)
    := by exact_mod_cast Game.advantage_triangle gL mid gR
  linarith

omit [Fintype ComRnd] [Nonempty ComRnd] in
/-- By opener trapdoor invertibility (`spec.decHead_encHead`), blind opener-seed hitting and
opener header preimage extraction induce identical `BF-ROM` games unconditionally. -/
public theorem bfrom_saltedGroupSigAnonHit_eq_invert {P : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    (B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen) :
    bfromGame O (saltedGroupSigAnonHitExperiment spec mskGen oskGen) B =
      bfromGame O (saltedGroupSigAnonInvertExperiment spec mskGen oskGen) B := by
  simp only [bfromGame, evalAgainstOracle, saltedGroupSigAnonHitExperiment,
    saltedGroupSigAnonInvertExperiment, run_bind, run_sample, run_pure, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure]
  refine congrArg (PMF.bind O.toPMF) (funext fun H => congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun msk => congrArg (PMF.bind _) (funext fun osk =>
      congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun z => ?_))))))
  refine congrArg PMF.pure (Bool.eq_iff_iff.mpr ?_)
  simp only [List.any_eq_true, decide_eq_true_eq]
  refine exists_congr fun entry => and_congr_right fun _ => ?_
  rcases entry with ⟨⟨a', ⟨opk', r'⟩ | ⟨_, _, _, _⟩⟩, _⟩
  · constructor
    · intro h
      obtain ⟨rfl, hinp⟩ := Prod.mk.inj h
      injection hinp with hopk hr
      subst hopk
      subst hr
      simp
    · intro h
      obtain ⟨rfl, rfl, henc⟩ := of_decide_eq_true h
      have hr : r' = r := by
        have h1 := congrArg (spec.decHead osk) henc
        simpa only [spec.decHead_encHead] using h1
      simp [hr]
  · simp

/-- **BF-ROM Salted Group Signature Real-vs-Ideal One-Wayness Reduction Step** (query-bounded
intermediate reduction, not a standalone computational anonymity theorem; tracked in #25914). -/
public theorem bfrom_saltedGroupSigAnonRealIdeal_le_invert {P T : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK) (side : Bool)
    {B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (saltedGroupSigAnonRealExperiment spec mskGen oskGen side) B)
      (bfromGame O (saltedGroupSigAnonIdealExperiment spec mskGen oskGen) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Rnd : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ kLen) +
        (T : ℝ) / (2 : ℝ) ^ kLen +
        (Game.succProbability
          (bfromGame O (saltedGroupSigAnonInvertExperiment spec mskGen oskGen) B) : ℝ) := by
  rw [← bfrom_saltedGroupSigAnonHit_eq_invert O spec mskGen oskGen B]
  exact bfrom_saltedGroupSigAnonRealIdeal_le O spec mskGen oskGen side hB

/-- **BF-ROM Salted Group Signature Left-vs-Right One-Wayness Reduction Step** (query-bounded
intermediate reduction, not a standalone computational anonymity theorem; tracked in #25914). -/
public theorem bfrom_saltedGroupSigAnonLR_le_invert {P T : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    {B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (saltedGroupSigAnonRealExperiment spec mskGen oskGen false) B)
      (bfromGame O (saltedGroupSigAnonRealExperiment spec mskGen oskGen true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Rnd : ℝ)) +
        2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ kLen)) +
        2 * ((T : ℝ) / (2 : ℝ) ^ kLen) +
        2 * (Game.succProbability
          (bfromGame O (saltedGroupSigAnonInvertExperiment spec mskGen oskGen) B) : ℝ) := by
  rw [← bfrom_saltedGroupSigAnonHit_eq_invert O spec mskGen oskGen B]
  exact bfrom_saltedGroupSigAnonLR_le O spec mskGen oskGen hB

omit [Fintype ComRnd] [Nonempty ComRnd] in
/-- Any `0`-RO-query online adversary has zero hitting probability in
`saltedGroupSigAnonHitExperiment`. -/
public theorem succProbability_saltedGroupSigAnonHit_eq_zero_of_zero_queries {P : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    {B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    Game.succProbability (bfromGame O (saltedGroupSigAnonHitExperiment spec mskGen oskGen) B) =
      0 := by
  have hst2 (a : Salt) (msk : MSK) (opk : OPK) (st : State)
      (sig : SaltedGroupSig CTHead Com Resp kLen) :
      (saltedGroupSigAnonStage2 B a msk opk st sig).IsQueryBounded 0 :=
    ((hB _).bind (m := 0) fun r => by
      cases r with
      | inl _ => exact OracleComp.IsCostBounded.pure false 0
      | inr b => exact OracleComp.IsCostBounded.pure b 0).mono (by omega)
  have hbody (a : Salt) (msk : MSK) (opk : OPK) (y : CTHead) :
      (saltedGroupSigAnonIdealBody spec B a msk opk y).IsQueryBounded 0 := by
    refine (hB (a, msk, opk, none)).bind (m := 0) fun resp => ?_
    cases resp with
    | inr b => exact OracleComp.IsCostBounded.pure b 0
    | inl p =>
      rcases p with ⟨ch, st⟩
      exact ((IsQueryBounded.sample ($ᵗ BitString kLen)).bind fun u =>
        (IsQueryBounded.sample ($ᵗ BitString kLen)).bind fun c =>
          (IsQueryBounded.sample (spec.simProof (spec.mpkOf msk) opk ⟨y, u⟩ ch.msg c)).bind
            fun proof => (hst2 a msk opk st ⟨⟨y, u⟩, proof.1, proof.2⟩).simulate
              (isQueryBounded_overrideHandler _ c)).mono (by omega)
  have hgame : bfromGame O (saltedGroupSigAnonHitExperiment spec mskGen oskGen) B =
      PMF.pure false := by
    simp only [bfromGame, evalAgainstOracle, saltedGroupSigAnonHitExperiment, run_bind, run_sample,
      run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    have hz (H : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
        (a : Salt) (msk : MSK) (osk : OSK) (r : Rnd) :
        ((ProbComp.eval (((simulateState logHandler (saltedGroupSigAnonIdealBody spec B a msk
            (spec.opkOf osk) (spec.encHead (spec.opkOf osk) r))).run []).run
              fun x => pure (H x))).bind fun z =>
          PMF.pure (List.any z.2 fun entry => decide (entry.1 = (a, .enc (spec.opkOf osk) r)))) =
          PMF.pure false := by
      have hlog : ((simulateState logHandler (saltedGroupSigAnonIdealBody spec B a msk
          (spec.opkOf osk) (spec.encHead (spec.opkOf osk) r))).run []).run (fun x => pure (H x)) =
          (saltedGroupSigAnonIdealBody spec B a msk (spec.opkOf osk)
            (spec.encHead (spec.opkOf osk) r)).runLog fun x => pure (H x) := by
        rw [run_simulateState, runLog]
        rfl
      rw [hlog]
      refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun z hz => ?_)
        |>.trans (PMF.bind_const _ _)
      have hnil := List.eq_nil_of_length_eq_zero
        (Nat.eq_zero_of_le_zero ((hbody a msk (spec.opkOf osk)
          (spec.encHead (spec.opkOf osk) r)).length_runLog_le _ z hz))
      simp [hnil]
    simp_rw [hz, PMF.bind_const]
  simp [hgame, Game.succProbability]

end Cslib.Crypto.AIROM
