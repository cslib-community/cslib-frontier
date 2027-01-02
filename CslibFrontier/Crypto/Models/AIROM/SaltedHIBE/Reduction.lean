/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.TargetBDH
import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.SimTrace
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Salted Random-Oracle HIBE: `BF-ROM` Selective-ID Security Reduction

Reduces selective-ID real-vs-random (`sID-IND$-CPA`) and left-vs-right (`sID-IND-CPA`) salted
Gentry-Silverberg HIBE security in the bit-fixing random-oracle model (`BF-ROM`) conditionally to
the trapdoor-free bilinear Diffie-Hellman target game `saltedHibeBDHGame`.

## Main results

* `Cslib.Crypto.AIROM.SaltedHIBE.bfrom_avg_of_unfixed_salt_le`: reusable salt-averaging lemma
  splitting fixed salts (`<= P / |Salt|`) from unfixed salts.
* `Cslib.Crypto.AIROM.SaltedHIBE.bfrom_saltedHibeAt_realRand_le_of_bdh_le`: fixed-salt unfixed-slice
  conditional selective-ID bound against `saltedHibeBDHGameAt` (reused in `AdaptiveReduction`).
* `Cslib.Crypto.AIROM.SaltedHIBE.bfrom_saltedHibeRealRand_le_of_bdh_le`: `(P, T)`-`BF-ROM`
  selective-ID `IND$-CPA` conditional reduction step `P / |Salt| + ((q + 2) * T) * eps_bdh`.
* `Cslib.Crypto.AIROM.SaltedHIBE.bfrom_saltedHibeLR_le_of_bdh_le`: `(P, T)`-`BF-ROM` selective-ID
  left-vs-right `IND-CPA` conditional reduction step `P / |Salt| + 2 * ((q + 2) * T) * eps_bdh`.
-/

namespace Cslib.Crypto.AIROM.SaltedHIBE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Helpers

private theorem closeTo_bind_tsum {α β : Type} (μ : PMF α) {f g : α → PMF β} {ε : α → ℝ≥0∞}
    (h : ∀ a, CloseTo (f a) (g a) (ε a)) :
    CloseTo (μ.bind f) (μ.bind g) (∑' a, μ a * ε a) := fun E => by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, ← tsum_add]
  exact tsum_le_tsum fun a => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h a E) zero_le

private theorem closeTo_update_simPreLoop {L mLen : ℕ} {F G₁ G₂ Gₜ Salt Id State Req : Type}
    [Field F] [Fintype F] [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [DecidableEq Salt] [DecidableEq Id] [DecidableEq Gₜ]
    (g₁ : G₁) (g₂ : G₂) (A₁ : G₁) (A₂ B₂ : G₂) (C₁ : G₁) (C₂ : G₂) (sel : Req → BitString mLen)
    (idStar : HibeId L Id) (a : Salt) (x : Fin (L + 1) × Id → F)
    (H : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen)
    (qStar : SaltedHibeDomain L Salt Id Gₜ) (gDummy : G₂) (u : BitString mLen) (q : ℕ)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    let prog := hibeSimPreLoop g₁ g₂ A₁ A₂ B₂ C₁ C₂ (some sel) u idStar a x B q none
    CloseTo
      (ProbComp.eval (prog.run fun d => pure (Function.update H qStar (gDummy, u) d)))
      (ProbComp.eval (prog.run fun d => pure (H d)))
      (((ProbComp.eval (prog.runLog fun d => pure (H d))).map
        fun z => z.2.any fun p => decide (p.1 = qStar)) true) := by
  intro prog
  let bad : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen → Bool :=
    fun d _ => decide (d = qStar)
  have hclose := (((ProbOracleComp.identicalUntilBad_latchHandler (fun d => PMF.pure (H d))
    (fun d => PMF.pure (Function.update H qStar (gDummy, u) d)) bad fun d _ hd => by
      have hne : d ≠ qStar := fun h => by simp [bad, h] at hd
      simp [hne]).closeTo_run prog false).map Prod.fst).symm
  rw [ProbOracleComp.runWith_latchHandler_map_fst, ProbOracleComp.runWith_latchHandler_map_fst,
    interpret_pure_eq_eval_run, interpret_pure_eq_eval_run,
    show (fun d => PMF.pure (H d)) = fun d => ProbComp.eval (pure (H d)) from rfl,
    ProbOracleComp.runWith_latchHandler_eq_eval_runLog (fun d => pure (H d)) bad prog,
    PMF.toOuterMeasure_map_apply] at hclose
  rwa [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]

private theorem hit_le_mul_extract {L q T : ℕ} {Gₜ Salt Id : Type}
    [DecidableEq Salt] [DecidableEq Id] [DecidableEq Gₜ]
    (a : Salt) (gtStar : Gₜ)
    (μ : PMF (List (SaltedHibeDomain L Salt Id Gₜ)))
    (hlen : ∀ l ∈ μ.support, l.length ≤ (q + 2) * T) :
    (μ.map fun l => l.any fun d => decide (d = (a, Sum.inr gtStar))) true ≤
      (((q + 2) * T : ℕ) : ℝ≥0∞) *
        if hT : 0 < T then
          haveI : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos _) hT⟩⟩
          ((PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idx =>
            μ.map fun l => match hibeExtractTargetGt a l idx.val with
              | none => false
              | some w => decide (w = gtStar)) true
        else 0 := by
  by_cases hT : 0 < T
  · have hQ : 0 < (q + 2) * T := Nat.mul_pos (Nat.succ_pos _) hT
    have : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, hQ⟩⟩
    simp only [dite_eq_left hT, PMF.map_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left,
      PMF.uniformOfFintype_apply, Fintype.card_fin, ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hQ.ne') (ENNReal.natCast_ne_top _), one_mul]
    rw [tsum_comm]
    refine tsum_le_tsum fun l => ?_
    rw [tsum_fintype]
    by_cases hsupp : l ∈ μ.support
    · by_cases hmem : (a, Sum.inr gtStar) ∈ l
      · obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
        split_ifs
        · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
            (Finset.mem_univ (⟨i, lt_of_lt_of_le hi (hlen l hsupp)⟩ : Fin ((q + 2) * T))))
          simp [hibeExtractTargetGt, List.getElem?_eq_getElem hi, hget]
        · exact zero_le
      · have hfalse : l.any (fun d => decide (d = (a, Sum.inr gtStar))) = false :=
          List.any_eq_false.mpr fun d hd h => hmem (of_decide_eq_true h ▸ hd)
        simp [hfalse]
    · rw [PMF.mem_support_iff, not_not] at hsupp
      simp [hsupp]
  · have hT0 : T = 0 := Nat.eq_zero_of_not_pos hT
    subst hT0
    simp only [lt_self_iff_false, ↓reduceDIte, mul_zero, nonpos_iff_eq_zero, PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun l => ?_
    by_cases hsupp : l ∈ μ.support
    · have hnil : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen l hsupp)
      subst hnil
      simp
    · rw [PMF.mem_support_iff, not_not] at hsupp
      simp [hsupp]

private theorem inner_simUpdate_closeTo {L mLen q T : ℕ} {F G₁ G₂ Gₜ Salt Id State Req : Type}
    [Field F] [Fintype F] [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup G₂] [Module F G₂] [Fintype G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    [DecidableEq Salt] [DecidableEq Id] [DecidableEq Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (sel : Req → BitString mLen) (idStar : HibeId L Id) (a : Salt)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen) (hB : ∀ c, (B c).IsQueryBounded T)
    (a_sk b c : F) (H0 : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen)
    (x : Fin (L + 1) × Id → F) :
    let H := hibeProgramH1 a idStar g₂ (b • g₂) x H0
    let qStar : SaltedHibeDomain L Salt Id Gₜ := (a, Sum.inr ((a_sk * b * c) • pair g₁ g₂))
    CloseTo
      ((PMF.uniformOfFintype G₂).bind fun gDummy =>
        (PMF.uniformOfFintype (BitString mLen)).bind fun u =>
          ProbComp.eval ((hibeSimPreLoop g₁ g₂ (a_sk • g₁) (a_sk • g₂) (b • g₂) (c • g₁) (c • g₂)
            (some sel) u idStar a x B q none).run
            fun d => pure (Function.update H qStar (gDummy, u) d)))
      ((PMF.uniformOfFintype G₂).bind fun _ =>
        (PMF.uniformOfFintype (BitString mLen)).bind fun u =>
          ProbComp.eval ((hibeSimPreLoop g₁ g₂ (a_sk • g₁) (a_sk • g₂) (b • g₂) (c • g₁) (c • g₂)
            (some sel) u idStar a x B q none).run fun d => pure (H d)))
      ((((q + 2) * T : ℕ) : ℝ≥0∞) *
        if hT : 0 < T then
          haveI : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos _) hT⟩⟩
          ((PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idx =>
            (ProbComp.eval ((hibeBDHSimPreLoop g₁ g₂ (a_sk • g₁) (a_sk • g₂) (b • g₂) (c • g₁)
              (c • g₂) idStar a x B q none []).run fun d => pure (H d))).map fun log =>
                match hibeExtractTargetGt a log idx.val with
                | none => false
                | some w => decide (w = (a_sk * b * c) • pair g₁ g₂)) true
        else 0) := by
  intro H qStar
  have h1 := closeTo_bind_tsum (PMF.uniformOfFintype G₂) fun gDummy =>
    closeTo_bind_tsum (PMF.uniformOfFintype (BitString mLen)) fun u =>
      closeTo_update_simPreLoop g₁ g₂ (a_sk • g₁) (a_sk • g₂) (b • g₂) (c • g₁) (c • g₂) sel
        idStar a x H qStar gDummy u q B
  have hlog := bind_unif_hibeSimPreLoop_runLog_eq_trace g₁ g₂ (a_sk • g₁) (a_sk • g₂) (b • g₂)
    (c • g₁) (c • g₂) sel idStar a x H B qStar q none []
  simp only [List.any_nil, Bool.false_or] at hlog
  have herr :
      (∑' gDummy : G₂, (PMF.uniformOfFintype G₂) gDummy *
        ∑' u : BitString mLen, (PMF.uniformOfFintype (BitString mLen)) u *
          ((ProbComp.eval ((hibeSimPreLoop g₁ g₂ (a_sk • g₁) (a_sk • g₂) (b • g₂) (c • g₁)
            (c • g₂) (some sel) u idStar a x B q none).runLog fun d => pure (H d))).map
            fun z => z.2.any fun p => decide (p.1 = qStar)) true) =
      ((ProbComp.eval ((hibeBDHSimPreLoop g₁ g₂ (a_sk • g₁) (a_sk • g₂) (b • g₂) (c • g₁) (c • g₂)
        idStar a x B q none []).run fun d => pure (H d))).map
        fun l => l.any fun d => decide (d = qStar)) true := by
    rw [← PMF.bind_apply, ← PMF.bind_apply, PMF.bind_const, hlog]
  rw [herr] at h1
  exact h1.mono (hit_le_mul_extract (q := q) (T := T) a ((a_sk * b * c) • pair g₁ g₂) _ fun l hl =>
    by simpa using length_hibeBDHSimPreLoop_le g₁ g₂ _ _ _ _ _ idStar a x H hB q none [] l hl)

end Helpers

section SaltAvg

/-- Salt-averaging inequality splitting fixed salts (`<= P / |Salt|`) from unfixed salts. -/
public theorem bfrom_avg_of_unfixed_salt_le {L mLen P : ℕ} {G₂ Gₜ Salt Id : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (G₁_fn G₂_fn : Salt → Game) {c : ℝ} (hc : 0 ≤ c) (bdhProb : Salt → ℝ)
    (hunfixed : ∀ a : Salt, a ∉ O.fixed.image Prod.fst →
      (Game.advantage (G₁_fn a) (G₂_fn a) : ℝ) ≤ c * bdhProb a)
    (hnn : ∀ a : Salt, 0 ≤ bdhProb a) :
    (Game.advantage ((PMF.uniformOfFintype Salt).bind G₁_fn)
      ((PMF.uniformOfFintype Salt).bind G₂_fn) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        c * ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, bdhProb a) := by
  have h1 : (Game.advantage ((PMF.uniformOfFintype Salt).bind G₁_fn)
      ((PMF.uniformOfFintype Salt).bind G₂_fn) : ℝ) ≤
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Game.advantage (G₁_fn a) (G₂_fn a) : ℝ) := by
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
      Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal]
    simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card Salt) : (0 : ℝ) ≤ _)),
      ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) (by positivity)
    exact Finset.sum_congr rfl fun a _ => (Game.coe_advantage (G₁_fn a) (G₂_fn a)).symm
  refine h1.trans ?_
  have hsum : ∑ a : Salt, (Game.advantage (G₁_fn a) (G₂_fn a) : ℝ) ≤
      ((O.fixed.image Prod.fst).card : ℝ) + c * ∑ a : Salt, bdhProb a := by
    calc ∑ a : Salt, (Game.advantage (G₁_fn a) (G₂_fn a) : ℝ)
        ≤ ∑ a : Salt, ((if a ∈ O.fixed.image Prod.fst then (1 : ℝ) else 0) + c * bdhProb a) := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases ha : a ∈ O.fixed.image Prod.fst
          · simp only [ha, ↓reduceIte]
            have hle1 : (Game.advantage (G₁_fn a) (G₂_fn a) : ℝ) ≤ 1 :=
              NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)
            have hcnn : 0 ≤ c * bdhProb a := mul_nonneg hc (hnn a)
            linarith
          · simp only [ha, ↓reduceIte, zero_add]
            exact hunfixed a ha
      _ = ((O.fixed.image Prod.fst).card : ℝ) + c * ∑ a : Salt, bdhProb a := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
            Finset.univ_inter, ← Finset.mul_sum]
  have hcard : ((O.fixed.image Prod.fst).card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast Finset.card_image_le.trans O.card_le
  have hinv : (0 : ℝ) ≤ (Fintype.card Salt : ℝ)⁻¹ := by positivity
  calc (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Game.advantage (G₁_fn a) (G₂_fn a) : ℝ)
      ≤ (Fintype.card Salt : ℝ)⁻¹ * ((P : ℝ) + c * ∑ a : Salt, bdhProb a) :=
        mul_le_mul_of_nonneg_left (hsum.trans (add_le_add hcard le_rfl)) hinv
    _ = (P : ℝ) / (Fintype.card Salt : ℝ) +
          c * ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, bdhProb a) := by ring

end SaltAvg

section BFROMReduction

variable {L mLen : ℕ} {F G₁ G₂ Gₜ Salt Id State Req : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂] [Fintype G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Id] [DecidableEq Id]

omit [Nonempty Salt] in
private theorem bfrom_unfixed_sel_rand_le {P q T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂)
    (sel : Req → BitString mLen) (idStar : HibeId L Id)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen)
    (hB : ∀ c, (B c).IsQueryBounded T) {a : Salt} (hfree : a ∉ O.fixed.image Prod.fst) :
    (Game.advantage
      ((PMF.uniformOfFintype F).bind fun a_sk =>
        (PMF.uniformOfFintype F).bind fun c =>
          evalAgainstOracle O.toPMF (hibePreLoop pair g₁ (some sel) idStar a a_sk c B q none))
      ((PMF.uniformOfFintype F).bind fun a_sk =>
        (PMF.uniformOfFintype F).bind fun c =>
          evalAgainstOracle O.toPMF (hibePreLoop pair g₁ none idStar a a_sk c B q none)) : ℝ) ≤
      (((q + 2) * T : ℕ) : ℝ) *
        (Game.succProbability (saltedHibeBDHGameAt pair g₁ g₂ idStar a q T O B) : ℝ) := by
  have hclose : CloseTo
      ((PMF.uniformOfFintype F).bind fun a_sk =>
        (PMF.uniformOfFintype F).bind fun c =>
          evalAgainstOracle O.toPMF (hibePreLoop pair g₁ (some sel) idStar a a_sk c B q none))
      ((PMF.uniformOfFintype F).bind fun a_sk =>
        (PMF.uniformOfFintype F).bind fun c =>
          evalAgainstOracle O.toPMF (hibePreLoop pair g₁ none idStar a a_sk c B q none))
      ((((q + 2) * T : ℕ) : ℝ≥0∞) * (saltedHibeBDHGameAt pair g₁ g₂ idStar a q T O B) true) := by
    rw [eval_hibePreLoop_real_eq_simUpdate pair g₁ g₂ hg₂ sel idStar O B hfree,
      eval_hibePreLoop_rand_eq_simUnif pair g₁ g₂ hg₂ sel idStar O B hfree]
    have hc := closeTo_bind_tsum (PMF.uniformOfFintype F) fun a_sk =>
      closeTo_bind_tsum (PMF.uniformOfFintype F) fun b =>
        closeTo_bind_tsum (PMF.uniformOfFintype F) fun c =>
          closeTo_bind_tsum O.toPMF fun H0 =>
            closeTo_bind_tsum (PMF.uniformOfFintype (Fin (L + 1) × Id → F)) fun x =>
              inner_simUpdate_closeTo (q := q) pair g₁ g₂ sel idStar a B hB a_sk b c H0 x
    refine hc.mono (le_of_eq ?_)
    unfold saltedHibeBDHGameAt
    have hpull {α : Type} (μ : PMF α) (k : ℝ≥0∞) (f : α → ℝ≥0∞) :
        ∑' y : α, μ y * (k * f y) = k * ∑' y : α, μ y * f y := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun y => mul_left_comm _ _ _
    by_cases hT : 0 < T
    · simp only [dite_eq_left hT, hpull, PMF.bind_apply]
      convert rfl
      cases hibeExtractTargetGt a _ _ <;> simp
    · simp [hT]
  have hne : ((((q + 2) * T : ℕ) : ℝ≥0∞) *
      (saltedHibeBDHGameAt pair g₁ g₂ idStar a q T O B) true) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)
  have h1 := hclose {true}
  have h2 := hclose.symm {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at h1 h2
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Game.coe_succProbability] using
    Game.advantage_le_of_apply_le hne h1 h2

omit [Nonempty Salt] in
/-- Fixed-salt unfixed-slice selective-ID `IND$-CPA` conditional reduction step against
`saltedHibeBDHGameAt` (reused by the adaptive-ID guessing reduction). -/
public theorem bfrom_saltedHibeAt_realRand_le_of_bdh_le {P q T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂)
    (sel : Req → BitString mLen) (idStar : HibeId L Id)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen)
    (hB : ∀ c, (B c).IsQueryBounded T) {a : Salt} (hfree : a ∉ O.fixed.image Prod.fst)
    {eps_bdh : ℝ}
    (hBdh : (Game.succProbability (saltedHibeBDHGameAt pair g₁ g₂ idStar a q T O B) : ℝ) ≤
      eps_bdh) :
    (Game.advantage
      ((PMF.uniformOfFintype F).bind fun a_sk =>
        (PMF.uniformOfFintype F).bind fun c =>
          evalAgainstOracle O.toPMF (hibePreLoop pair g₁ (some sel) idStar a a_sk c B q none))
      ((PMF.uniformOfFintype F).bind fun a_sk =>
        (PMF.uniformOfFintype F).bind fun c =>
          evalAgainstOracle O.toPMF (hibePreLoop pair g₁ none idStar a a_sk c B q none)) : ℝ) ≤
      (((q + 2) * T : ℕ) : ℝ) * eps_bdh :=
  (bfrom_unfixed_sel_rand_le pair g₁ g₂ hg₂ sel idStar O B hB hfree).trans
    (mul_le_mul_of_nonneg_left hBdh (Nat.cast_nonneg _))

private theorem avg_saltedHibeBDHGameAt_eq {P q T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (idStar : HibeId L Id)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    (Fintype.card Salt : ℝ)⁻¹ *
        ∑ a : Salt, (Game.succProbability (saltedHibeBDHGameAt pair g₁ g₂ idStar a q T O B) : ℝ) =
      (Game.succProbability (saltedHibeBDHGame pair g₁ g₂ idStar q T O B) : ℝ) := by
  rw [Game.coe_succProbability, saltedHibeBDHGame, Probability.PMF.bind_apply_toReal]
  simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum,
    Game.coe_succProbability]

private theorem eval_exp_eq_bind_salt (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (sel? : Option (Req → BitString mLen)) (idStar : HibeId L Id) (q : ℕ)
    {P : ℕ} (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    evalAgainstOracle O.toPMF (do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let msk ← ProbOracleComp.sample ($ᵗ F)
      let r ← ProbOracleComp.sample ($ᵗ F)
      hibePreLoop pair g₁ sel? idStar a msk r B q none) =
    (PMF.uniformOfFintype Salt).bind fun a =>
      (PMF.uniformOfFintype F).bind fun a_sk =>
        (PMF.uniformOfFintype F).bind fun c =>
          evalAgainstOracle O.toPMF (hibePreLoop pair g₁ sel? idStar a a_sk c B q none) := by
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm O.toPMF]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_comm O.toPMF]
  refine congrArg (PMF.bind _) (funext fun a_sk => ?_)
  rw [PMF.bind_comm O.toPMF]

/-- **BF-ROM Selective-ID Salted HIBE `IND$-CPA` Conditional Reduction Step.**
For any `P`-bit-fixing oracle `O`, adaptive `q`-extraction-query, per-round `T`-query adversary
`B`, and upper bound `eps_bdh` on `saltedHibeBDHGame`, the selective-ID real-vs-random advantage
is at most `P / |Salt| + ((q + 2) * T) * eps_bdh`.

**Scope disclosure:** Intermediate reduction step conditioned directly on `saltedHibeBDHGame`
without an adversary efficiency class or reduction efficiency certificate. -/
public theorem bfrom_saltedHibeRealRand_le_of_bdh_le {P q T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂) (idStar : HibeId L Id)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State (BitString mLen) mLen)
    (hB : ∀ c, (B c).IsQueryBounded T) {eps_bdh : ℝ}
    (hBdh : (Game.succProbability (saltedHibeBDHGame pair g₁ g₂ idStar q T O B) : ℝ) ≤ eps_bdh) :
    (Game.advantage
      (bfromGame O (saltedHibeRealExp pair g₁ id idStar q) B)
      (bfromGame O (saltedHibeRandExp pair g₁ idStar q) B) : ℝ) ≤
    (P : ℝ) / (Fintype.card Salt : ℝ) + (((q + 2) * T : ℕ) : ℝ) * eps_bdh := by
  rw [bfromGame_eq, bfromGame_eq, saltedHibeRealExp, saltedHibeRandExp,
    eval_exp_eq_bind_salt pair g₁ (some id), eval_exp_eq_bind_salt pair g₁ none]
  have h := bfrom_avg_of_unfixed_salt_le O
    (fun a => (PMF.uniformOfFintype F).bind fun a_sk =>
      (PMF.uniformOfFintype F).bind fun c =>
        evalAgainstOracle O.toPMF (hibePreLoop pair g₁ (some id) idStar a a_sk c B q none))
    (fun a => (PMF.uniformOfFintype F).bind fun a_sk =>
      (PMF.uniformOfFintype F).bind fun c =>
        evalAgainstOracle O.toPMF (hibePreLoop pair g₁ none idStar a a_sk c B q none))
    (c := (((q + 2) * T : ℕ) : ℝ)) (Nat.cast_nonneg _)
    (fun a => (Game.succProbability (saltedHibeBDHGameAt pair g₁ g₂ idStar a q T O B) : ℝ))
    (fun a hfree => bfrom_unfixed_sel_rand_le pair g₁ g₂ hg₂ id idStar O B hB hfree)
    (fun _ => NNReal.coe_nonneg _)
  rw [avg_saltedHibeBDHGameAt_eq] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hBdh (Nat.cast_nonneg _)))

/-- **BF-ROM Selective-ID Salted HIBE Left-vs-Right `IND-CPA` Conditional Reduction Step.**
Splits fixed salts before the triangle inequality so `P / |Salt|` is charged once:
`P / |Salt| + 2 * ((q + 2) * T) * eps_bdh`.

**Scope disclosure:** Intermediate reduction step conditioned directly on `saltedHibeBDHGame`
without an adversary efficiency class or reduction efficiency certificate. -/
public theorem bfrom_saltedHibeLR_le_of_bdh_le {P q T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂) (idStar : HibeId L Id)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State (BitString mLen × BitString mLen) mLen)
    (hB : ∀ c, (B c).IsQueryBounded T) {eps_bdh : ℝ}
    (hBdh : (Game.succProbability (saltedHibeBDHGame pair g₁ g₂ idStar q T O B) : ℝ) ≤ eps_bdh) :
    (Game.advantage
      (bfromGame O (saltedHibeLRExp pair g₁ false idStar q) B)
      (bfromGame O (saltedHibeLRExp pair g₁ true idStar q) B) : ℝ) ≤
    (P : ℝ) / (Fintype.card Salt : ℝ) + 2 * (((q + 2) * T : ℕ) : ℝ) * eps_bdh := by
  simp only [bfromGame_eq, saltedHibeLRExp, saltedHibeRealExp, Bool.false_eq_true, ↓reduceIte]
  rw [eval_exp_eq_bind_salt pair g₁ (some Prod.fst), eval_exp_eq_bind_salt pair g₁ (some Prod.snd)]
  have h := bfrom_avg_of_unfixed_salt_le O
    (fun a => (PMF.uniformOfFintype F).bind fun a_sk =>
      (PMF.uniformOfFintype F).bind fun c =>
        evalAgainstOracle O.toPMF (hibePreLoop pair g₁ (some Prod.fst) idStar a a_sk c B q none))
    (fun a => (PMF.uniformOfFintype F).bind fun a_sk =>
      (PMF.uniformOfFintype F).bind fun c =>
        evalAgainstOracle O.toPMF (hibePreLoop pair g₁ (some Prod.snd) idStar a a_sk c B q none))
    (c := 2 * (((q + 2) * T : ℕ) : ℝ)) (by positivity)
    (fun a => (Game.succProbability (saltedHibeBDHGameAt pair g₁ g₂ idStar a q T O B) : ℝ))
    (fun a hfree => by
      let gL := (PMF.uniformOfFintype F).bind fun a_sk => (PMF.uniformOfFintype F).bind fun c =>
        evalAgainstOracle O.toPMF (hibePreLoop pair g₁ (some Prod.fst) idStar a a_sk c B q none)
      let gM := (PMF.uniformOfFintype F).bind fun a_sk => (PMF.uniformOfFintype F).bind fun c =>
        evalAgainstOracle O.toPMF (hibePreLoop pair g₁ none idStar a a_sk c B q none)
      let gR := (PMF.uniformOfFintype F).bind fun a_sk => (PMF.uniformOfFintype F).bind fun c =>
        evalAgainstOracle O.toPMF (hibePreLoop pair g₁ (some Prod.snd) idStar a a_sk c B q none)
      have htri : (Game.advantage gL gR : ℝ) ≤
          (Game.advantage gL gM : ℝ) + (Game.advantage gR gM : ℝ) := by
        have ht := Game.advantage_triangle gL gM gR
        rw [Game.advantage_comm gM gR] at ht
        exact_mod_cast ht
      have hL := bfrom_unfixed_sel_rand_le (q := q) pair g₁ g₂ hg₂ Prod.fst idStar O B hB hfree
      have hR := bfrom_unfixed_sel_rand_le (q := q) pair g₁ g₂ hg₂ Prod.snd idStar O B hB hfree
      linarith)
    (fun _ => NNReal.coe_nonneg _)
  rw [avg_saltedHibeBDHGameAt_eq] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hBdh (by positivity)))

end BFROMReduction

end Cslib.Crypto.AIROM.SaltedHIBE
