/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Games
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.TraceCoupling
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete `BF-ROM` Adaptive Traceability Reduction Steps for Salted Group Signatures

This module proves concrete `(P, T)`-`BF-ROM` adaptive `q`-query outsider
traceability/unforgeability intermediate reduction steps (not standalone computational
traceability theorems; for `T >= 1` the bounds are query-bounded reductions over computationally
unbounded online adversaries without a certified reduction efficiency witness, tracked in #25914)
for the salted random-oracle Group Signature scheme defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Defs` and
`CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Games`.

An adversary is given the opener secret key `osk` and up to `q` adaptive `.sign` queries (but no
member-corruption oracle, since insider framing is out of scope for this random-oracle-masked
opener; see `CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Defs`), and wins iff it outputs a
publicly valid forgery `(mStar, sigStar)` that either fails to open or opens to a member `idStar`
for which `(idStar, mStar)` was never signed. On any unfixed `(a, mpk)`-signature slice, planting
the `.sig` slice independently of the `.enc` coordinates bounds the probability of winning without
directly querying the verification coordinate of the forgery by `1 / 2 ^ kLen` via unique-challenge
soundness (`spec.uniqueChal`) and exact opener correctness (`spec.decHead_encHead`). The remaining
extraction term `Pr[TraceExtract]` is the proof-of-knowledge / certificate-unforgeability premise:
without a corruption oracle the forger holds no certificate, so no generic attack wins it.

All bounds hold unconditionally at every boundary `P = 0`, `q = 0`, `T = 0`, and `|Salt| = 1`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedGroupSigTrace_le_of_mpkProb`: general `(P, T)`-`BF-ROM`
  traceability bound `P * pMax / |Salt| + 1 / 2 ^ kLen + Pr[TraceExtract]` for any `mskGen` with
  max public-key probability `pMax`.
* `Cslib.Crypto.AIROM.bfrom_saltedGroupSigTrace_le`: arbitrary-`mskGen` traceability bound
  `P / |Salt| + 1 / 2 ^ kLen + Pr[TraceExtract]`.
* `Cslib.Crypto.AIROM.bfrom_saltedGroupSigTrace_le_of_injective`: uniform-`msk` bound
  `P / (|Salt| * |MSK|) + 1 / 2 ^ kLen + Pr[TraceExtract]` when `spec.mpkOf` is injective.
* `Cslib.Crypto.AIROM.succProbability_saltedGroupSigTraceExtract_eq_zero_of_zero_queries`: any
  `0`-RO-query online adversary has zero extraction probability for every `q : Nat`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp SaltedGroupSig
open scoped NNReal ENNReal Probability

/-! ### Main `BF-ROM` Traceability Bounds and Zero-Query Extraction Lemma -/

section MainTraceBFROM

variable {Salt MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype OPK] [DecidableEq OPK] [Fintype Rnd] [Nonempty Rnd] [DecidableEq Rnd]
  [Fintype MPK] [DecidableEq MPK] [Fintype CTHead] [DecidableEq CTHead]
  [Fintype M] [DecidableEq M] [Fintype Com] [DecidableEq Com]
  [Fintype ComRnd] [Nonempty ComRnd] {kLen : ℕ}

omit [Nonempty Salt] in
/-- Per-tuple unfixed-slice traceability bound: whenever the `(a, spec.mpkOf msk)` signature slice
is disjoint from `O.fixed`, adaptive traceability reduces to extraction with additive error at most
`1 / 2 ^ kLen`. -/
private theorem prob_unfixed_trace_le {P q : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (a : Salt) (msk : MSK) (osk : OSK)
    (B : SaltedGroupSigTraceOnline Salt MPK OPK OSK Rnd CTHead M Com Resp State kLen)
    (hfree : ∀ x : SigCoord CTHead M Com kLen, sigEmbed a (spec.mpkOf msk) x ∉ O.fixed) :
    (Game.succProbability (O.toPMF.bind fun H => ProbComp.eval
        ((saltedGroupSigTraceLoop spec a msk osk B q [] none).run fun d => pure (H d))) : ℝ) ≤
      1 / (2 : ℝ) ^ kLen +
        (Game.succProbability (O.toPMF.bind fun H => ProbComp.eval
          ((saltedGroupSigTraceExtractLoop spec a msk osk B q [] [] none).run
            fun d => pure (H d))) : ℝ) := by
  let jointAt (H : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen) :
      PMF (Bool × Bool) :=
    ProbComp.eval ((traceJointLoop spec a msk osk B q [] [] none).run fun d => pure (H d))
  have hsplit : ((O.toPMF.bind fun H => (jointAt H).map Prod.fst) true).toReal ≤
      ((O.toPMF.bind fun H => (jointAt H).map fun wb => wb.1 && !wb.2) true).toReal +
        ((O.toPMF.bind fun H => (jointAt H).map fun wb => wb.1 && wb.2) true).toReal := by
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    refine ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
    simpa only [← PMF.map_bind] using
      Probability.PMF.map_true_le_add (O.toPMF.bind jointAt) fun wb _ h => by
        cases wb.2 <;> simp [h]
  have hgap_le :
      ((O.toPMF.bind fun H => (jointAt H).map fun wb => wb.1 && !wb.2) true).toReal ≤
        1 / (2 : ℝ) ^ kLen := by
    have hpmf : (O.toPMF.bind fun H =>
        (uniformOracle (SigCoord CTHead M Com kLen) (BitString kLen)).map
          fun f => plantSigOracle a (spec.mpkOf msk) H f) = O.toPMF := by
      simpa only [PMF.map, Function.comp_def, extend_eq_plantSigOracle, PMF.bind_pure] using
        O.toPMF_bind_bind_extend (sigEmbed_injective a (spec.mpkOf msk)) hfree PMF.pure
    conv_lhs => rw [← hpmf]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, Probability.PMF.bind_apply_toReal]
    refine (Finset.sum_le_sum (g := fun H₀ => (O.toPMF H₀).toReal * (1 / (2 : ℝ) ^ kLen))
      fun H₀ _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul])
    have hEq (f) : (((jointAt (plantSigOracle a (spec.mpkOf msk) H₀ f)).map
        fun wb => wb.1 && !wb.2) true).toReal =
        Pr[(traceGapSliceLoop spec a msk osk H₀ B q [] [] none).run fun x => pure (f x)] := by
      rw [run_traceGapSliceLoop_eq spec a msk osk H₀ f B q [] [] [] none (by simp),
        ProbComp.eval_map]
    simp_rw [hEq]
    simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
      Finset.card_empty, pow_zero, div_one, mul_one] using
      cylinderAcc_traceGapSliceLoop_le spec a msk osk H₀ B q [] [] none ∅
        (fun _ _ => false) (fun _ hx => absurd hx (Finset.notMem_empty _))
  simp_rw [jointAt, run_traceJointLoop_map_fst, run_traceJointLoop_map_and] at hsplit
  rw [Game.coe_succProbability, Game.coe_succProbability]
  linarith

/-- **BF-ROM Salted Group Signature Adaptive Traceability Reduction Step** (not a standalone
computational traceability theorem; query-bounded intermediate reduction without a certified
reduction efficiency witness, tracked in #25914; general `mskGen` with max public-key probability
`pMax`). Holds unconditionally at `P = 0`, `q = 0`, `T = 0`, `|Salt| = 1`. -/
public theorem bfrom_saltedGroupSigTrace_le_of_mpkProb {P q : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK) {pMax : ℝ}
    (hpMax : ∀ mpk : MPK, (ProbComp.eval (spec.mpkOf <$> mskGen) mpk).toReal ≤ pMax)
    (B : SaltedGroupSigTraceOnline Salt MPK OPK OSK Rnd CTHead M Com Resp State kLen) :
    (Game.succProbability (bfromGame O (saltedGroupSigTraceExperiment spec mskGen oskGen q) B) :
        ℝ) ≤
      (P : ℝ) * pMax / (Fintype.card Salt : ℝ) + 1 / (2 : ℝ) ^ kLen +
        (Game.succProbability
          (bfromGame O (saltedGroupSigTraceExtractExperiment spec mskGen oskGen q) B) : ℝ) := by
  let bad : Finset (Salt × MPK) := Finset.biUnion O.fixed sigPairSingleton
  let μ := (PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval mskGen).bind fun msk =>
    (ProbComp.eval oskGen).bind fun osk => PMF.pure (a, msk, osk)
  let traceAt (p : Salt × MSK × OSK) : Game :=
    let (a, msk, osk) := p
    O.toPMF.bind fun H => ProbComp.eval
      ((saltedGroupSigTraceLoop spec a msk osk B q [] none).run fun d => pure (H d))
  let extAt (p : Salt × MSK × OSK) : Game :=
    let (a, msk, osk) := p
    O.toPMF.bind fun H => ProbComp.eval
      ((saltedGroupSigTraceExtractLoop spec a msk osk B q [] [] none).run fun d => pure (H d))
  let badAt (p : Salt × MSK × OSK) : Game :=
    let (a, msk, _) := p
    PMF.pure (decide ((a, spec.mpkOf msk) ∈ bad))
  let gapNN : ℝ≥0∞ := ENNReal.ofReal (1 / (2 : ℝ) ^ kLen)
  have hpt (p : Salt × MSK × OSK) : traceAt p true ≤ badAt p true + (gapNN + extAt p true) := by
    rcases p with ⟨a, msk, osk⟩
    by_cases hp : (a, spec.mpkOf msk) ∈ bad
    · simp only [badAt, hp, decide_true, PMF.pure_apply_self]
      exact (PMF.coe_le_one _ _).trans le_self_add
    · simp only [badAt, hp, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_add]
      have hfree (x : SigCoord CTHead M Com kLen) (hx : sigEmbed a (spec.mpkOf msk) x ∈ O.fixed) :=
        hp (Finset.mem_biUnion.mpr ⟨_, hx, by simp [sigEmbed, sigPairSingleton]⟩)
      refine (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _)
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, PMF.apply_ne_top _ _⟩)).mp ?_
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _),
        ENNReal.toReal_ofReal (by positivity)]
      simpa only [Game.coe_succProbability] using prob_unfixed_trace_le O spec a msk osk B hfree
  have hbd_enn : (μ.bind traceAt) true ≤ (μ.bind badAt) true + (gapNN + (μ.bind extAt) true) := by
    rw [PMF.bind_apply]
    refine (tsum_le_tsum fun p => (mul_le_mul_of_nonneg_left (hpt p) zero_le).trans_eq
      (by rw [mul_add, mul_add])).trans ?_
    rw [tsum_add, tsum_add, ← PMF.bind_apply, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul,
      ← PMF.bind_apply]
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, PMF.apply_ne_top _ _⟩⟩) hbd_enn
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, PMF.apply_ne_top _ _⟩),
    ENNReal.toReal_add ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _),
    ENNReal.toReal_ofReal (by positivity)] at hr
  have hT_eq : bfromGame O (saltedGroupSigTraceExperiment spec mskGen oskGen q) B =
      μ.bind traceAt := by
    simp only [bfromGame, evalAgainstOracle, saltedGroupSigTraceExperiment, μ, traceAt,
      run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind,
      PMF.pure_bind]
    exact bind_comm_triple O.toPMF _ _ _ _
  have hE_eq : bfromGame O (saltedGroupSigTraceExtractExperiment spec mskGen oskGen q) B =
      μ.bind extAt := by
    simp only [bfromGame, evalAgainstOracle, saltedGroupSigTraceExtractExperiment, μ, extAt,
      run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind,
      PMF.pure_bind]
    exact bind_comm_triple O.toPMF _ _ _ _
  have hbad := bad_sig_pairs_mass_le O spec mskGen oskGen hpMax
  dsimp only at hbad
  rw [Game.coe_succProbability, Game.coe_succProbability, hT_eq, hE_eq]
  rw [Game.coe_succProbability] at hbad
  linarith

/-- **BF-ROM Salted Group Signature Adaptive Traceability Reduction Step** (query-bounded
intermediate reduction, not a standalone computational traceability theorem; tracked in #25914;
arbitrary `mskGen`). -/
public theorem bfrom_saltedGroupSigTrace_le {P q : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    (B : SaltedGroupSigTraceOnline Salt MPK OPK OSK Rnd CTHead M Com Resp State kLen) :
    (Game.succProbability (bfromGame O (saltedGroupSigTraceExperiment spec mskGen oskGen q) B) :
        ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (2 : ℝ) ^ kLen +
        (Game.succProbability
          (bfromGame O (saltedGroupSigTraceExtractExperiment spec mskGen oskGen q) B) : ℝ) := by
  simpa only [mul_one] using bfrom_saltedGroupSigTrace_le_of_mpkProb O spec mskGen oskGen
    (pMax := 1) (fun mpk => Probability.PMF.toReal_apply_le_one _ mpk) B

/-- **BF-ROM Salted Group Signature Adaptive Traceability Reduction Step** (query-bounded
intermediate reduction, not a standalone computational traceability theorem; tracked in #25914;
uniform `msk`, injective `spec.mpkOf`). -/
public theorem bfrom_saltedGroupSigTrace_le_of_injective [Fintype MSK] [Nonempty MSK] {P q : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (hinj : Function.Injective spec.mpkOf) (oskGen : ProbComp OSK)
    (B : SaltedGroupSigTraceOnline Salt MPK OPK OSK Rnd CTHead M Com Resp State kLen) :
    (Game.succProbability (bfromGame O (saltedGroupSigTraceExperiment spec ($ᵗ MSK) oskGen q) B) :
        ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card MSK : ℝ)) + 1 / (2 : ℝ) ^ kLen +
        (Game.succProbability
          (bfromGame O (saltedGroupSigTraceExtractExperiment spec ($ᵗ MSK) oskGen q) B) : ℝ) := by
  have hpMax (mpk : MPK) : (ProbComp.eval (spec.mpkOf <$> ($ᵗ MSK)) mpk).toReal ≤
      (Fintype.card MSK : ℝ)⁻¹ := by
    rw [ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_apply, tsum_fintype]
    by_cases h : ∃ msk : MSK, spec.mpkOf msk = mpk
    · obtain ⟨msk₀, rfl⟩ := h
      rw [Finset.sum_eq_single msk₀]
      · simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
      · intro msk _ hne
        simp [Ne.symm (hinj.ne hne)]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    · push Not at h
      rw [Finset.sum_eq_zero fun msk _ => by simp [Ne.symm (h msk)], ENNReal.toReal_zero]
      positivity
  have hb := bfrom_saltedGroupSigTrace_le_of_mpkProb (q := q) O spec ($ᵗ MSK) oskGen hpMax B
  have heq : (P : ℝ) * (Fintype.card MSK : ℝ)⁻¹ / (Fintype.card Salt : ℝ) =
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card MSK : ℝ)) := by
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, mul_comm (Fintype.card MSK : ℝ), ← div_eq_mul_inv]
  rwa [heq] at hb

private theorem runState_log_eq_nil_of_zero {Q R α : Type} (H : Q → R)
    {p : ProbOracleComp (fun _ : Q => R) α} (hp : p.IsQueryBounded 0)
    {z : α × List (Q × R)}
    (hz : z ∈ (ProbComp.eval ((p.runState fun q l => pure (H q, l ++ [(q, H q)])).run [])).support)
    : z.2 = [] := by
  have hlog : (p.runState fun q l => pure (H q, l ++ [(q, H q)])).run [] =
      p.runLog fun q => pure (H q) := rfl
  rw [hlog] at hz
  exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hp.length_runLog_le _ z hz))

omit [Fintype Salt] [Nonempty Salt] [Fintype OPK] [Fintype MPK] [Fintype CTHead] [Fintype M]
  [Fintype Com] in
private theorem eval_traceExtractLoop_eq_false_of_zero
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (a : Salt) (msk : MSK) (osk : OSK)
    {B : SaltedGroupSigTraceOnline Salt MPK OPK OSK Rnd CTHead M Com Resp State kLen}
    (hB : ∀ c, (B c).IsQueryBounded 0)
    (H : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen) :
    ∀ (r : ℕ) (signedLog : List (BitString kLen × M))
      (st : Option (State × SaltedGroupSig CTHead Com Resp kLen)),
      ProbComp.eval ((saltedGroupSigTraceExtractLoop spec a msk osk B r signedLog [] st).run
        fun d => pure (H d)) = PMF.pure false
  | r, signedLog, st => by
    unfold saltedGroupSigTraceExtractLoop
    simp only [run_bind, ProbComp.eval_bind, run_simulateState]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun z hz => ?_)
      |>.trans (PMF.bind_const _ _)
    have hnil : z.2 = [] := runState_log_eq_nil_of_zero H (hB _) hz
    rw [hnil]
    cases z.1 with
    | forge mStar sigStar =>
      simp only [run_bind, run_pure, ProbComp.eval_bind, ProbComp.eval_pure, List.any_nil,
        Bool.and_false, PMF.bind_const]
    | sign id m st' =>
      cases r with
      | zero => simp [run_pure, ProbComp.eval_pure]
      | succ r' =>
        simp only [run_bind, run_sample, ProbComp.eval_bind]
        refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun _ _ =>
          (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun _ _ =>
            (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun _ _ =>
              eval_traceExtractLoop_eq_false_of_zero spec a msk osk hB H r' _ _).trans
              (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)

/-- Any `0`-RO-query online adversary has zero extraction probability in
`saltedGroupSigTraceExtractExperiment`, even with arbitrarily many adaptive `.sign` queries `q`.
-/
public theorem succProbability_saltedGroupSigTraceExtract_eq_zero_of_zero_queries {P q : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    {B : SaltedGroupSigTraceOnline Salt MPK OPK OSK Rnd CTHead M Com Resp State kLen}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    Game.succProbability
      (bfromGame O (saltedGroupSigTraceExtractExperiment spec mskGen oskGen q) B) = 0 := by
  have hgame : bfromGame O (saltedGroupSigTraceExtractExperiment spec mskGen oskGen q) B =
      PMF.pure false := by
    simp only [bfromGame, evalAgainstOracle, saltedGroupSigTraceExtractExperiment, run_bind,
      run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      eval_traceExtractLoop_eq_false_of_zero spec _ _ _ hB, PMF.bind_const]
  simp [hgame, Game.succProbability]

end MainTraceBFROM

end Cslib.Crypto.AIROM
