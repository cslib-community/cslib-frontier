/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Games
public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.TraceHelpers
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Per-Slice Traceability Coupling and Bad-Slice Mass Bounds

This internal helper module provides the building blocks used by
`CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.TraceBFROM`:

* `Cslib.Crypto.AIROM.SaltedGroupSig.cylinderAcc_forge_gap_le` and
  `Cslib.Crypto.AIROM.SaltedGroupSig.cylinderAcc_traceGapSliceLoop_le`: cylinder bounds proving
  that on any unfixed `(a, mpk)` signature slice, the probability of producing a valid unqueried
  forgery is at most `1 / 2 ^ kLen` by unique-challenge soundness (`spec.uniqueChal`) and opener
  correctness (`spec.decHead_encHead`).
* `Cslib.Crypto.AIROM.SaltedGroupSig.bad_sig_pairs_mass_le`: bound `P * pMax / |Salt|` on the
  probability that a fresh `(a, msk, osk)` tuple lands on a presampled `(a, mpk)` signature slice.
-/

namespace Cslib.Crypto.AIROM.SaltedGroupSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

/-! ### Cylinder Bound for Unqueried Forgeries on an Unfixed `.sig` Slice -/

section TraceGapBound

variable {Salt MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp State : Type} {kLen : ℕ}

/-- Opener-freshness failures persist when the signed log grows. -/
private theorem traceOpenOk_cons_eq_false [DecidableEq CTHead] [DecidableEq M]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (a : Salt) (osk : OSK)
    (H₀ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (signedLog : List (BitString kLen × M)) (p : BitString kLen × M) (m : M)
    (ct : OpenerCiphertext CTHead kLen)
    (h : traceOpenOk spec a osk H₀ signedLog m ct = false) :
    traceOpenOk spec a osk H₀ (p :: signedLog) m ct = false := by
  unfold traceOpenOk at h ⊢
  by_cases hh : spec.encHead (spec.opkOf osk) (spec.decHead osk ct.head) = ct.head
  · simp only [hh, ↓reduceIte, decide_eq_false_iff_not, not_not] at h ⊢
    exact List.mem_cons_of_mem p h
  · simp [hh] at h

/-- An honestly signed pair `(id, m)` is never a fresh opener attribution for its own ciphertext. -/
private theorem traceOpenOk_sign_eq_false [DecidableEq CTHead] [DecidableEq M]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (a : Salt) (osk : OSK)
    (H₀ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (signedLog : List (BitString kLen × M)) (id : BitString kLen) (m : M) (rSig : Rnd) :
    traceOpenOk spec a osk H₀ ((id, m) :: signedLog) m
      ⟨spec.encHead (spec.opkOf osk) rSig, id + H₀ (a, .enc (spec.opkOf osk) rSig)⟩ = false := by
  simp [traceOpenOk, spec.decHead_encHead, BitString.add_cancel_right]

/-- Final forgery cylinder bound: an unqueried signature coordinate can satisfy `spec.verifyProof`
for at most one challenge `c0 : BitString kLen`, yielding cylinder probability at most
`(1 / 2 ^ kLen) * (1 / (2 ^ kLen) ^ J.card)`. -/
private theorem cylinderAcc_forge_gap_le
    [Fintype CTHead] [DecidableEq CTHead] [Fintype M] [DecidableEq M]
    [Fintype Com] [DecidableEq Com]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (a : Salt) (mpk : MPK) (osk : OSK)
    (H₀ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (signedLog : List (BitString kLen × M)) (advSeen : List (SigCoord CTHead M Com kLen))
    (J : Finset (SigCoord CTHead M Com kLen)) (z : SigCoord CTHead M Com kLen → BitString kLen)
    (hinv : ∀ x ∈ J, x ∈ advSeen ∨ traceOpenOk spec a osk H₀ signedLog x.msg x.ct = false)
    (mStar : M) (sigStar : SaltedGroupSig CTHead Com Resp kLen) :
    let xStar : SigCoord CTHead M Com kLen := ⟨sigStar.ct, mStar, sigStar.com⟩
    cylinderAcc (uniformOracle (SigCoord CTHead M Com kLen) (BitString kLen)) J z
      (ProbOracleComp.query xStar >>= fun c =>
        pure (spec.verifyProof mpk (spec.opkOf osk) sigStar.ct mStar sigStar.com c sigStar.resp &&
          traceOpenOk spec a osk H₀ signedLog mStar sigStar.ct &&
          !decide (xStar ∈ advSeen))) ≤
      (1 / (2 : ℝ) ^ kLen) * (1 / ((2 : ℝ) ^ kLen) ^ J.card) := by
  intro xStar
  have hcard_bs : (Fintype.card (BitString kLen) : ℝ) = (2 : ℝ) ^ kLen := by simp [BitString]
  change cylinderAcc _ J z (OracleComp.query (Sum.inr xStar) >>= _) ≤ _
  by_cases hxJ : xStar ∈ J
  · rw [cylinderAcc_query_inr_mem _ z hxJ]
    rcases hinv xStar hxJ with hseen | hopen
    · simp only [hseen, decide_true, Bool.not_true, Bool.and_false, cylinderAcc_pure_false]
      positivity
    · simp only [xStar] at hopen
      simp only [hopen, Bool.and_false, Bool.false_and, cylinderAcc_pure_false]
      positivity
  · rw [cylinderAcc_split_coord _ z hxJ]
    by_cases hex : ∃ c₀ : BitString kLen,
        spec.verifyProof mpk (spec.opkOf osk) sigStar.ct mStar sigStar.com c₀ sigStar.resp = true
    · obtain ⟨c₀, hc₀⟩ := hex
      rw [Finset.sum_eq_single c₀]
      · refine (cylinderAcc_le_cylinder _ _ _ _).trans_eq ?_
        rw [uniformOracle_cylinder_toReal, Finset.card_insert_of_notMem hxJ, hcard_bs, pow_succ]
        field_simp [show ((2 : ℝ) ^ kLen) ≠ 0 by positivity]
      · intro c _ hne
        have hv : spec.verifyProof mpk (spec.opkOf osk) sigStar.ct mStar sigStar.com c
            sigStar.resp = false :=
          Bool.eq_false_iff.mpr fun h => hne (spec.uniqueChal mpk (spec.opkOf osk) sigStar.ct mStar
            sigStar.com c c₀ sigStar.resp h hc₀)
        simp [hv, cylinderAcc_pure_false]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hzero : ∀ c : BitString kLen,
          spec.verifyProof mpk (spec.opkOf osk) sigStar.ct mStar sigStar.com c sigStar.resp =
            false := fun c => Bool.eq_false_iff.mpr fun h => hex ⟨c, h⟩
      simp only [hzero, Bool.false_and, cylinderAcc_pure_false, Finset.sum_const_zero]
      positivity

/-- Inductive cylinder bound over `r` remaining adaptive `.sign` queries in `traceGapSliceLoop`. -/
public theorem cylinderAcc_traceGapSliceLoop_le [Fintype Rnd] [Nonempty Rnd]
    [Fintype ComRnd] [Nonempty ComRnd] [DecidableEq Salt] [DecidableEq MPK]
    [Fintype CTHead] [DecidableEq CTHead] [Fintype M] [DecidableEq M]
    [Fintype Com] [DecidableEq Com]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (a : Salt) (msk : MSK) (osk : OSK)
    (H₀ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (B : SaltedGroupSigTraceOnline Salt MPK OPK OSK Rnd CTHead M Com Resp State kLen) :
    ∀ (r : ℕ) (signedLog : List (BitString kLen × M))
      (advSeen : List (SigCoord CTHead M Com kLen))
      (st : Option (State × SaltedGroupSig CTHead Com Resp kLen))
      (J : Finset (SigCoord CTHead M Com kLen)) (z : SigCoord CTHead M Com kLen → BitString kLen),
      (∀ x ∈ J, x ∈ advSeen ∨ traceOpenOk spec a osk H₀ signedLog x.msg x.ct = false) →
      cylinderAcc (uniformOracle (SigCoord CTHead M Com kLen) (BitString kLen)) J z
        (traceGapSliceLoop spec a msk osk H₀ B r signedLog advSeen st) ≤
        (1 / (2 : ℝ) ^ kLen) * (1 / ((2 : ℝ) ^ kLen) ^ J.card)
  | r, signedLog, advSeen, st, J, z, hinv => by
    have hcard_bs : (Fintype.card (BitString kLen) : ℝ) = (2 : ℝ) ^ kLen := by simp [BitString]
    unfold traceGapSliceLoop
    rw [← hcard_bs]
    refine cylinderAcc_trackSlice_le _ _ J z advSeen fun resp J' z' seen' hsub hJ' => ?_
    rw [hcard_bs]
    have hinv' : ∀ x ∈ J', x ∈ seen' ∨ traceOpenOk spec a osk H₀ signedLog x.msg x.ct = false :=
      fun x hx =>
      (hJ' x hx).elim (fun hxJ => (hinv x hxJ).imp_left (hsub x)) Or.inl
    cases resp with
    | forge mStar sigStar =>
      exact cylinderAcc_forge_gap_le spec a (spec.mpkOf msk) osk H₀ signedLog seen' J' z' hinv'
        mStar sigStar
    | sign id m st' =>
      cases r with
      | zero =>
        rw [cylinderAcc_pure_false]
        positivity
      | succ r' =>
        refine cylinderAcc_sample_le _ _ _ _ _ fun rSig =>
          cylinderAcc_sample_le _ _ _ _ _ fun rho => ?_
        let ct : OpenerCiphertext CTHead kLen :=
          ⟨spec.encHead (spec.opkOf osk) rSig, id + H₀ (a, .enc (spec.opkOf osk) rSig)⟩
        let xSig : SigCoord CTHead M Com kLen :=
          ⟨ct, m, spec.commit (spec.mpkOf msk) (spec.opkOf osk) id (spec.issue msk id) rSig rho⟩
        change cylinderAcc _ J' z' (OracleComp.query (Sum.inr xSig) >>= _) ≤ _
        have hinv_cons (x : SigCoord CTHead M Com kLen) (hx : x ∈ J') :
            x ∈ seen' ∨ traceOpenOk spec a osk H₀ ((id, m) :: signedLog) x.msg x.ct = false :=
          (hinv' x hx).imp_right (traceOpenOk_cons_eq_false spec a osk H₀ signedLog (id, m) _ _)
        by_cases hxJ : xSig ∈ J'
        · rw [cylinderAcc_query_inr_mem _ z' hxJ]
          exact cylinderAcc_traceGapSliceLoop_le spec a msk osk H₀ B r' ((id, m) :: signedLog)
            seen' _ J' z' hinv_cons
        · rw [cylinderAcc_split_coord _ z' hxJ]
          refine (Finset.sum_le_sum
            (g := fun _ => (1 / (2 : ℝ) ^ kLen) * (1 / ((2 : ℝ) ^ kLen) ^ (J'.card + 1)))
            fun c _ => ?_).trans_eq (by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_bs, pow_succ]
              field_simp [show ((2 : ℝ) ^ kLen) ≠ 0 by positivity])
          rw [← Finset.card_insert_of_notMem hxJ]
          exact cylinderAcc_traceGapSliceLoop_le spec a msk osk H₀ B r' ((id, m) :: signedLog)
            seen' _ (insert xSig J') (Function.update z' xSig c)
            fun x hx => (Finset.mem_insert.mp hx).elim (fun hxeq => Or.inr (by
              subst hxeq
              exact traceOpenOk_sign_eq_false spec a osk H₀ signedLog id m rSig)) (hinv_cons x)

end TraceGapBound

/-! ### Presampled Signature-Slice Mass Bound -/

section BadSliceMass

variable {Salt MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [DecidableEq MPK] {kLen : ℕ}

/-- Singleton extractor projecting `(a, .sig mpk _ _ _)` coordinates to `{(a, mpk)}`. -/
@[expose] public def sigPairSingleton
    (d : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen) : Finset (Salt × MPK) :=
  match d with
  | (a', .sig mpk' _ _ _) => {(a', mpk')}
  | (_, .enc _ _) => ∅

/-- Probability that a fresh `(a, msk, osk)` tuple lands on a `(a, mpk)` signature slice touched
by `O.fixed` is at most `P * pMax / |Salt|`. -/
public theorem bad_sig_pairs_mass_le [Finite MPK] {P : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
      (BitString kLen) P)
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK) {pMax : ℝ}
    (hpMax : ∀ mpk : MPK, (ProbComp.eval (spec.mpkOf <$> mskGen) mpk).toReal ≤ pMax) :
    let bad : Finset (Salt × MPK) := Finset.biUnion O.fixed sigPairSingleton
    let μ := (PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval mskGen).bind fun msk =>
      (ProbComp.eval oskGen).bind fun osk => PMF.pure (a, msk, osk)
    (Game.succProbability (μ.bind fun q =>
        let (a, msk, _) := q
        PMF.pure (decide ((a, spec.mpkOf msk) ∈ bad))) : ℝ) ≤
      (P : ℝ) * pMax / (Fintype.card Salt : ℝ) := by
  let _ : Fintype MPK := Fintype.ofFinite MPK
  intro bad μ
  obtain ⟨msk₀, -⟩ := (ProbComp.eval mskGen).support_nonempty
  have hbad_card : bad.card ≤ P := by
    refine (Finset.card_biUnion_le.trans ?_).trans O.card_le
    calc ∑ d ∈ O.fixed, (sigPairSingleton d).card
        ≤ ∑ _d ∈ O.fixed, 1 := Finset.sum_le_sum fun d _ => by
          rcases d with ⟨a', ⟨_, _⟩ | ⟨mpk', _, _, _⟩⟩
          · simp [sigPairSingleton]
          · simp [sigPairSingleton]
      _ = Finset.card O.fixed := by simp
  have henn : (μ.bind fun q => let (a, msk, _) := q
      PMF.pure (decide ((a, spec.mpkOf msk) ∈ bad))) true =
      (Fintype.card Salt : ℝ≥0∞)⁻¹ * ∑ a : Salt, ∑ mpk : MPK,
        if (a, mpk) ∈ bad then ProbComp.eval (spec.mpkOf <$> mskGen) mpk else 0 := by
    simp only [μ, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply,
      PMF.uniformOfFintype_apply, tsum_fintype, ← Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    have hosk_drop (msk : MSK) : (∑' osk : OSK, ProbComp.eval oskGen osk *
        PMF.pure (decide ((a, spec.mpkOf msk) ∈ bad)) true) =
        PMF.pure (decide ((a, spec.mpkOf msk) ∈ bad)) true := by
      rw [ENNReal.tsum_mul_right, (ProbComp.eval oskGen).tsum_coe, one_mul]
    simp_rw [hosk_drop]
    have hm := congrArg (fun ν : Game => ν true) (PMF.bind_map (ProbComp.eval mskGen) spec.mpkOf
      fun mpk => PMF.pure (decide ((a, mpk) ∈ bad)))
    rw [← ProbComp.eval_map, PMF.bind_apply, PMF.bind_apply, tsum_fintype] at hm
    exact hm.symm.trans (Finset.sum_congr rfl fun mpk _ => by
      by_cases h : (a, mpk) ∈ bad
      · simp only [h, decide_true, PMF.pure_apply_self, mul_one, ↓reduceIte]
      · simp only [h, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, mul_zero])
  have hne (a : Salt) (mpk : MPK) :
      (if (a, mpk) ∈ bad then ProbComp.eval (spec.mpkOf <$> mskGen) mpk else 0) ≠ ⊤ := by
    by_cases h : (a, mpk) ∈ bad
    · simp only [h, ↓reduceIte]
      exact PMF.apply_ne_top _ _
    · simp [h]
  rw [Game.coe_succProbability, henn, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_inv_mul,
    ENNReal.toReal_sum fun a _ => ENNReal.sum_ne_top.mpr fun mpk _ => hne a mpk]
  simp_rw [ENNReal.toReal_sum fun mpk _ => hne _ mpk, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
  refine mul_le_mul_of_nonneg_left (by
    rw [← Fintype.sum_prod_type']
    exact ((Finset.sum_le_sum (g := fun p : Salt × MPK => if p ∈ bad then pMax else 0)
      fun p _ => by
        by_cases hp : p ∈ bad
        · simp only [hp, ↓reduceIte]
          exact hpMax p.2
        · simp only [hp, ↓reduceIte, le_rfl]).trans_eq <|
      by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_card)
          (ENNReal.toReal_nonneg.trans (hpMax (spec.mpkOf msk₀))))) (by positivity)

end BadSliceMass

end Cslib.Crypto.AIROM.SaltedGroupSig
