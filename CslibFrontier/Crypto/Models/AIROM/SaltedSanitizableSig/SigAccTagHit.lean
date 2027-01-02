/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.SigAccProg
import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.SigAccTagCyl
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Positivity

/-!
# Step-2a Tag-Slice Bilinear-Potential Bound for Signer-Accountability

Internal proof scaffolding for `SignerAccountability.lean` (not re-exported by the umbrella
module). Bounds the Case-2a event `sigAccProgModeLoop .progHit` (framing a proof whose original
chameleon input `u0` was previously programmed by the sanitizing oracle):

* `prob_sigAccProgHit_zero`: exact `0` at `q = 0` for every salt `a` and oracle `H`.
* `bfrom_sigAcc_goodSalt_progHit_le`: on any unfixed salt `a` outside `O.fixed.image Prod.fst`,
  bounds the Case-2a winning probability by `q * ((q + 1) * T + 1) / |R|` by resampling the
  `(a, .tag ...)` slice and tracking the bilinear potential `tagPot`.
-/

namespace Cslib.Crypto.AIROM.SaltedSanitizableSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section TagHit

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type}
  [AddCommGroup R] [Fintype R] [DecidableEq Salt] [DecidableEq FixMsg] [DecidableEq MutMsg]
  [DecidableEq Nonce] [DecidableEq R]

/-! ### Exact `q = 0` Zero Lemma -/

omit [DecidableEq Nonce] in
/-- At `q = 0`, `sigAccProgModeLoop .progHit` never accepts (the programmed list stays empty). -/
public theorem prob_sigAccProgHit_zero
    (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    Pr[(sigAccProgModeLoop .progHit fwdSig fwdSan pkSan a B 0 [] none ⟨[], []⟩).run
        fun q => pure (H q)] = 0 := by
  rw [sigAccProgModeLoop, run_bind, ProbComp.eval_bind, Probability.PMF.bind_apply_toReal_tsum]
  refine (tsum_congr fun ⟨resp, pst'⟩ => ?_).trans tsum_zero
  by_cases hsupp : (resp, pst') ∈ (ProbComp.eval (((ProbOracleComp.simulateState
      (sigAccProgHandler a) (B ⟨pkSan, a, none⟩)).run ⟨[], []⟩).run fun q => pure (H q))).support
  · have hp : pst'.prog = [] := run_simulateState_prog_const a H _ ⟨[], []⟩ _ hsupp
    cases resp with
    | sanit _ _ _ _ _ => simp [run_pure, ProbComp.eval_pure]
    | frame pkSig m sig proof =>
      cases proof with
      | none =>
        simp [run_bind, ProbComp.eval_bind]
      | some p =>
        simp [hp, lookupProg, run_bind, ProbComp.eval_bind]
  · rw [PMF.mem_support_iff, not_not] at hsupp
    simp [hsupp]

/-! ### Round Induction and Good-Salt `BF-ROM` Theorem -/

private noncomputable def progHitStepCont (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R)
    (pkSan : SanPK) (a : Salt) (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (rem : ℕ) (sanLog : List (SanitMsg FixMsg MutMsg))
    (x : MalSigQuery SigPK FixMsg MutMsg Nonce Salt R State × SigAccProgState FixMsg MutMsg R)
    (hTag : TagDom FixMsg MutMsg Nonce → R) : ProbComp Bool :=
  (match x.1 with
  | .frame pkSig m sig proof => do
    let ((h1, ver), pst1) ← (ProbOracleComp.simulateState (sigAccProgHandler a)
      (saltedSanitVerifyOracle fwdSig fwdSan pkSig pkSan a m sig)).run x.2
    let (verdict, _) ← (ProbOracleComp.simulateState (sigAccProgHandler a)
      (saltedSanitJudgeGivenVerOracle fwdSan pkSan a m sig h1 ver proof)).run pst1
    match proof with
    | none => return false
    | some p =>
      return decide (m ∉ sanLog ∧ verdict = AccountabilityVerdict.sanitizer ∧
        (lookupProg ⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩ x.2.prog).isSome)
  | .sanit pkSig m sig mMut' st' => match rem with
    | 0 => return false
    | rem' + 1 => do
      let ((h, ver), pst'') ← (ProbOracleComp.simulateState (sigAccProgHandler a)
        (saltedSanitVerifyOracle fwdSig fwdSan pkSig pkSan a m sig)).run x.2
      if ver then do
        let t' ← ProbOracleComp.sample ($ᵗ R)
        let r' ← ProbOracleComp.sample ($ᵗ R)
        let uOut : ChamInput FixMsg MutMsg R := ⟨m.fixed, sig.tagCom, mMut', t'⟩
        if uOut ∈ pst''.seen then return false
        else
          sigAccProgModeLoop .progHit fwdSig fwdSan pkSan a B rem'
            (⟨m.fixed, mMut'⟩ :: sanLog)
            (some (st', some ⟨a, sig.tagCom, t', r', sig.fdhPreimage⟩))
            ⟨uOut :: pst''.seen, (uOut, h - fwdSan pkSan r') :: pst''.prog⟩
      else
        sigAccProgModeLoop .progHit fwdSig fwdSan pkSan a B rem'
          sanLog (some (st', none)) pst'').run fun q => pure (plantTag a H hTag q)

private theorem tagCyl_sanit_valid_step [Fintype FixMsg] [Fintype MutMsg] [Fintype Nonce] {T : ℕ}
    (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (rem' : ℕ) (sanLog : List (SanitMsg FixMsg MutMsg))
    (m : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R) (mMut' : MutMsg) (st' : State)
    (h : R) (pst'' : SigAccProgState FixMsg MutMsg R) (sanTags : List R)
    (seen' : List (TagDom FixMsg MutMsg Nonce)) (h0' : TagDom FixMsg MutMsg Nonce → R)
    (hpinv'' : ProgTagInv pst'' sanTags) (hnh' : TagNoHit seen' h0' sanTags)
    (ih : ∀ (sanLog' : List (SanitMsg FixMsg MutMsg))
        (st1 : Option (State × Option (SanitSig Salt R)))
        (pst1 : SigAccProgState FixMsg MutMsg R) (sanTags1 : List R),
        ProgTagInv pst1 sanTags1 → TagNoHit seen' h0' sanTags1 →
        sliceCyl seen' h0' (fun hTag => Pr[(sigAccProgModeLoop .progHit fwdSig fwdSan pkSan a B
          rem' sanLog' st1 pst1).run fun q => pure (plantTag a H hTag q)]) ≤
        ((tagPot ((rem' + 1) * T) rem' seen'.length sanTags1.length : ℕ) : ℝ) /
          (Fintype.card R : ℝ) * sliceCyl seen' h0' (fun _ => 1))
    (t' : R) :
    let pot1 : ℝ := ((tagPot ((rem' + 1) * T) rem' seen'.length (sanTags.length + 1) : ℕ) : ℝ)
    sliceCyl seen' h0' (fun hTag => ∑ r' : R, (Fintype.card R : ℝ)⁻¹ *
        Pr[(if (⟨m.fixed, sig.tagCom, mMut', t'⟩ : ChamInput FixMsg MutMsg R) ∈ pst''.seen
            then pure false
            else sigAccProgModeLoop .progHit fwdSig fwdSan pkSan a B rem'
              (⟨m.fixed, mMut'⟩ :: sanLog)
              (some (st', some ⟨a, sig.tagCom, t', r', sig.fdhPreimage⟩))
              ⟨⟨m.fixed, sig.tagCom, mMut', t'⟩ :: pst''.seen,
                (⟨m.fixed, sig.tagCom, mMut', t'⟩, h - fwdSan pkSan r') :: pst''.prog⟩).run
          fun q => pure (plantTag a H hTag q)]) ≤
      (if ∃ u ∈ seen', h0' u = t' then (1 : ℝ) else pot1 / (Fintype.card R : ℝ)) *
        sliceCyl seen' h0' (fun _ => 1) := by
  intro pot1
  rw [sliceCyl_sum_mul]
  by_cases hhit : ∃ u ∈ seen', h0' u = t'
  · simp only [hhit, ↓reduceIte, one_mul]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
      sliceCyl_le_one _ _ fun _ => Probability.PMF.toReal_apply_le_one _ _)
      (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  · simp only [hhit, ↓reduceIte]
    have hnh'' : TagNoHit seen' h0' (t' :: sanTags) := fun u hu hmem => by
      rcases List.mem_cons.mp hmem with rfl | hms
      · exact hhit ⟨u, hu, rfl⟩
      · exact hnh' u hu hms
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      (g := fun _ : R => pot1 / (Fintype.card R : ℝ) * sliceCyl seen' h0' (fun _ => 1))
      fun r' _ => ?_) (by positivity)).trans_eq ?_
    · by_cases hseen : (⟨m.fixed, sig.tagCom, mMut', t'⟩ : ChamInput FixMsg MutMsg R) ∈ pst''.seen
      · simp only [hseen, ↓reduceIte, run_pure, ProbComp.eval_pure, PMF.pure_apply,
          Bool.true_eq_false, ENNReal.toReal_zero, sliceCyl_zero]
        exact mul_nonneg (by positivity) (sliceCyl_nonneg _ _ fun _ => zero_le_one)
      · simp only [hseen, ↓reduceIte]
        refine ih _ _ _ (t' :: sanTags) (fun u v hlu => ?_) hnh''
        unfold lookupProg at hlu
        by_cases hu : u = ⟨m.fixed, sig.tagCom, mMut', t'⟩
        · subst u
          exact List.mem_cons_self
        · simp only [hu, ↓reduceIte] at hlu
          exact List.mem_cons_of_mem t' (hpinv'' u v hlu)
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

private theorem tagCyl_sigAccProgHit_le [Fintype FixMsg] [Fintype MutMsg] [Fintype Nonce] {T : ℕ}
    (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    {B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (sanLog : List (SanitMsg FixMsg MutMsg))
      (st : Option (State × Option (SanitSig Salt R)))
      (pst : SigAccProgState FixMsg MutMsg R) (sanTags : List R)
      (seenTags : List (TagDom FixMsg MutMsg Nonce)) (h0 : TagDom FixMsg MutMsg Nonce → R),
      ProgTagInv pst sanTags → TagNoHit seenTags h0 sanTags →
      sliceCyl seenTags h0 (fun hTag => Pr[(sigAccProgModeLoop .progHit fwdSig fwdSan pkSan a B rem
          sanLog st pst).run fun q => pure (plantTag a H hTag q)]) ≤
        ((tagPot ((rem + 1) * T) rem seenTags.length sanTags.length : ℕ) : ℝ) /
          (Fintype.card R : ℝ) * sliceCyl seenTags h0 (fun _ => 1)
  | rem, sanLog, st, pst, sanTags, seenTags, h0, hpinv, hnh => by
    rw [show (rem + 1) * T = T + rem * T by ring]
    conv_lhs =>
      enter [3, hTag]
      rw [sigAccProgModeLoop, run_bind]
    refine tagCyl_simulateState_le a H (hB ⟨pkSan, a, st⟩) (rem * T) rem sanTags
      (progHitStepCont fwdSig fwdSan pkSan a H B rem sanLog) pst seenTags h0 hnh
      fun resp pst' seen' h0' hpeq hnh' => ?_
    have hpinv' : ProgTagInv pst' sanTags := fun u v hlu => hpinv u v (hpeq ▸ hlu)
    cases resp with
    | frame pkSig m sig proof =>
      exact tagCyl_frame_progHit_le fwdSig fwdSan pkSan a H sanLog sanTags pst' hpinv' seen' h0'
        hnh' (rem * T) rem pkSig m sig proof
    | sanit pkSig m sig mMut' st' =>
      cases rem with
      | zero =>
        simp only [progHitStepCont, run_pure, ProbComp.eval_pure, PMF.pure_apply,
          Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, sliceCyl_zero]
        exact mul_nonneg (by positivity) (sliceCyl_nonneg _ _ fun _ => zero_le_one)
      | succ rem' =>
        simp only [progHitStepCont, run_bind, run_verify_plantTag, ProbComp.eval_bind,
          Probability.PMF.bind_apply_toReal_tsum]
        refine sliceCyl_tsum_pmf_le _ seen' h0' _
          (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
          fun ⟨⟨h, ver⟩, pst''⟩ hsupp => ?_
        have hpinv'' : ProgTagInv pst'' sanTags :=
          fun u v hlu => hpinv' u v (run_simulateState_prog_const a H _ pst' _ hsupp ▸ hlu)
        by_cases hv : ver
        · simp only [hv, ↓reduceIte, run_bind, run_sample, ProbComp.probability_bind,
            ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal]
          rw [sliceCyl_sum_mul]
          refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t' _ =>
            tagCyl_sanit_valid_step (T := T) fwdSig fwdSan pkSan a H B rem' sanLog m sig mMut' st'
              h pst'' sanTags seen' h0' hpinv'' hnh' (fun sl st1 p1 stags hi hn =>
                tagCyl_sigAccProgHit_le fwdSig fwdSan pkSan a H hB rem' sl st1 p1 stags seen' h0'
                  hi hn) t') (by positivity)).trans ?_
          rw [← Finset.sum_mul, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (sliceCyl_nonneg _ _ fun _ => zero_le_one)
          have hcard : ((Finset.univ.filter fun t' : R => ∃ u ∈ seen', h0' u = t').card : ℝ) ≤
              (seen'.length : ℝ) := by
            exact_mod_cast List.length_map h0' ▸ ((Finset.card_le_card
              (t := (seen'.map h0').toFinset) fun t' ht' =>
                List.mem_toFinset.mpr (List.mem_map.mpr (Finset.mem_filter.mp ht').2)).trans
              (List.toFinset_card_le _))
          have hsum := sum_ite_one_else_le (fun t' : R => ∃ u ∈ seen', h0' u = t')
            (c := ((tagPot ((rem' + 1) * T) rem' seen'.length (sanTags.length + 1) : ℕ) : ℝ) /
              (Fintype.card R : ℝ)) (by positivity) hcard
          rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hsum
          refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
          rw [show (seen'.length : ℝ) +
              ((tagPot ((rem' + 1) * T) rem' seen'.length (sanTags.length + 1) : ℕ) : ℝ) =
              ((tagPot ((rem' + 1) * T) (rem' + 1) seen'.length sanTags.length : ℕ) : ℝ) from by
            exact_mod_cast tagPot_fresh_sanit ((rem' + 1) * T) rem' seen'.length sanTags.length,
            div_eq_inv_mul]
        · simp only [hv]
          exact (tagCyl_sigAccProgHit_le fwdSig fwdSan pkSan a H hB rem' sanLog (some (st', none))
            pst'' sanTags seen' h0' hpinv'' hnh').trans (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by exact_mod_cast tagPot_mono le_rfl (Nat.le_succ rem'))
                (Nat.cast_nonneg _)) (sliceCyl_nonneg _ _ fun _ => zero_le_one))

/-- On any good salt `a` outside `O.fixed.image Prod.fst`, the `BF-ROM` acceptance probability of
the Case-2a loop `sigAccProgModeLoop .progHit` is at most `q * ((q + 1) * T + 1) / |R|`. -/
public theorem bfrom_sigAcc_goodSalt_progHit_le
    [Fintype SanPK] [DecidableEq SanPK] [Fintype Salt] [Fintype FixMsg] [Fintype MutMsg]
    [Fintype Nonce] {P q T : ℕ}
    (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R) (pkSan : SanPK)
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (hB : ∀ c, (B c).IsQueryBounded T) {a : Salt} (ha : a ∉ O.fixed.image Prod.fst) :
    ∑ H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R, (O.toPMF H).toReal *
        Pr[(sigAccProgModeLoop .progHit fwdSig fwdSan pkSan a B q [] none ⟨[], []⟩).run
          fun q => pure (H q)] ≤
      ((q * ((q + 1) * T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have hfree : ∀ u : TagDom FixMsg MutMsg Nonce,
      tagEmbed (SanPK := SanPK) (R := R) a u ∉ O.fixed := fun u hu =>
    ha (Finset.mem_image.mpr ⟨tagEmbed a u, hu, rfl⟩)
  have hres : ∑ H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R, (O.toPMF H).toReal *
        Pr[(sigAccProgModeLoop .progHit fwdSig fwdSan pkSan a B q [] none ⟨[], []⟩).run
          fun q => pure (H q)] =
      ∑ H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R, (O.toPMF H).toReal *
        sliceCyl [] (fun _ => (0 : R)) (fun hTag =>
          Pr[(sigAccProgModeLoop .progHit fwdSig fwdSan pkSan a B q [] none ⟨[], []⟩).run
            fun q => pure (plantTag a H hTag q)]) := by
    have hpmf := congrArg (fun ν : PMF Bool => (ν true).toReal)
      (O.toPMF_bind_bind_extend (tagEmbed_injective (SanPK := SanPK) (R := R) a) hfree
        fun H => ProbComp.eval
          ((sigAccProgModeLoop .progHit fwdSig fwdSan pkSan a B q [] none ⟨[], []⟩).run
            fun q => pure (H q)))
    simp only [Probability.PMF.bind_apply_toReal, extend_eq_plantTag] at hpmf
    simpa only [sliceCyl, List.not_mem_nil, false_implies, implies_true, ↓reduceIte] using hpmf.symm
  rw [hres]
  have hpt (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) :
      sliceCyl [] (fun _ => (0 : R)) (fun hTag =>
          Pr[(sigAccProgModeLoop .progHit fwdSig fwdSan pkSan a B q [] none ⟨[], []⟩).run
            fun q => pure (plantTag a H hTag q)]) ≤
        ((q * ((q + 1) * T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
    have h1 := tagCyl_sigAccProgHit_le fwdSig fwdSan pkSan a H hB q [] none ⟨[], []⟩ [] []
      (fun _ => 0) (by simp [ProgTagInv, lookupProg]) (by simp [TagNoHit])
    have hpot : tagPot ((q + 1) * T) q 0 0 = q * ((q + 1) * T + 1) := by
      simp only [tagPot, zero_add, mul_zero, Nat.sub_zero, Nat.mul_comm]
    simpa only [sliceCyl_nil_one, mul_one, List.length_nil, hpot] using h1
  refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (hpt H)
    ENNReal.toReal_nonneg).trans_eq ?_
  rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

end TagHit

end Cslib.Crypto.AIROM.SaltedSanitizableSig
