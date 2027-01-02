/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.TargetBDH
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.SimTrace
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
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
* `Cslib.Crypto.AIROM.SaltedHIBE.evalAgainstOracle_salt_msk_r_eq`: pulls the uniform salt and the
  two uniform field scalars out of `evalAgainstOracle` (shared with `AdaptiveReduction`).
* `Cslib.Crypto.AIROM.SaltedHIBE.bfrom_saltedHibeAt_realRand_le_of_bdh_le`: fixed-salt unfixed-slice
  conditional selective-ID bound against `saltedHibeBDHGameAt` (reused in `AdaptiveReduction`).
* `Cslib.Crypto.AIROM.SaltedHIBE.bfrom_saltedHibeRealRand_le_of_bdh_le`: `(P, T)`-`BF-ROM`
  selective-ID `IND$-CPA` conditional reduction step `P / |Salt| + ((q + 2) * T) * eps_bdh`.
* `Cslib.Crypto.AIROM.SaltedHIBE.bfrom_saltedHibeLR_le_of_bdh_le`: `(P, T)`-`BF-ROM` selective-ID
  left-vs-right `IND-CPA` conditional reduction step `P / |Salt| + 2 * ((q + 2) * T) * eps_bdh`.
-/

namespace Cslib.Crypto.AIROM.SaltedHIBE

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal Probability

section Helpers

private theorem closeTo_update_run {D R : Type} [DecidableEq D]
    (prog : ProbOracleComp (fun _ : D => R) Bool) (H : D → R) (qStar : D) (rStar : R) :
    CloseTo (ProbComp.eval (prog.run fun d => pure (Function.update H qStar rStar d)))
      (ProbComp.eval (prog.run fun d => pure (H d)))
      (((ProbComp.eval (prog.runLog fun d => pure (H d))).map
        fun z => z.2.any fun p => decide (p.1 = qStar)) true) := by
  let bad : D → R → Bool := fun d _ => decide (d = qStar)
  have hclose := (((ProbOracleComp.identicalUntilBad_latchHandler (fun d => PMF.pure (H d))
    (fun d => PMF.pure (Function.update H qStar rStar d)) bad fun d _ hd => by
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
    (a : Salt) (gtStar : Gₜ) (μ : PMF (List (SaltedHibeDomain L Salt Id Gₜ)))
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
      · simp [hmem]
    · rw [PMF.mem_support_iff, not_not] at hsupp
      simp [hsupp]
  · obtain rfl : T = 0 := Nat.eq_zero_of_not_pos hT
    simp only [lt_self_iff_false, ↓reduceDIte, mul_zero, nonpos_iff_eq_zero, PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun l => ?_
    by_cases hsupp : l ∈ μ.support
    · simp [List.eq_nil_of_length_eq_zero (by simpa using hlen l hsupp)]
    · rw [PMF.mem_support_iff, not_not] at hsupp
      simp [hsupp]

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
    have h := NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg G₁_fn G₂_fn)
    rwa [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, div_eq_inv_mul] at h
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

/-- Pulls the uniform salt and the two uniform field scalars sampled by the salted HIBE
experiments out of `evalAgainstOracle` against any oracle distribution `μ` (shared with
`AdaptiveReduction`). -/
public theorem evalAgainstOracle_salt_msk_r_eq {L mLen : ℕ} {F G₂ Gₜ Salt Id : Type}
    [Fintype F] [Nonempty F] [Fintype Salt] [Nonempty Salt]
    (μ : PMF (SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen))
    (k : Salt → F → F →
      ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen) Bool) :
    evalAgainstOracle μ (do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let msk ← ProbOracleComp.sample ($ᵗ F)
      let r ← ProbOracleComp.sample ($ᵗ F)
      k a msk r) =
    (PMF.uniformOfFintype Salt).bind fun a =>
      (PMF.uniformOfFintype F).bind fun a_sk =>
        (PMF.uniformOfFintype F).bind fun c => evalAgainstOracle μ (k a a_sk c) := by
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  exact bind_comm_triple ..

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
/-- Intermediate reduction step (not a standalone computational security theorem, #25914),
conditioned directly on `saltedHibeBDHGameAt` without an adversary efficiency class or reduction
efficiency certificate: fixed-salt unfixed-slice selective-ID `IND$-CPA` bound (reused by the
adaptive-ID guessing reduction). -/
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
      (((q + 2) * T : ℕ) : ℝ) * eps_bdh := by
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
    have hc := CloseTo.bind_right_tsum (PMF.uniformOfFintype F) fun a_sk _ =>
      CloseTo.bind_right_tsum (PMF.uniformOfFintype F) fun b _ =>
        CloseTo.bind_right_tsum (PMF.uniformOfFintype F) fun c _ =>
          CloseTo.bind_right_tsum O.toPMF fun H0 _ =>
            CloseTo.bind_right_tsum (PMF.uniformOfFintype (Fin (L + 1) × Id → F)) fun x _ => by
              let H := hibeProgramH1 a idStar g₂ (b • g₂) x H0
              let qStar : SaltedHibeDomain L Salt Id Gₜ :=
                (a, Sum.inr ((a_sk * b * c) • pair g₁ g₂))
              have h1 := CloseTo.bind_right_tsum (PMF.uniformOfFintype G₂) fun gDummy _ =>
                CloseTo.bind_right_tsum (PMF.uniformOfFintype (BitString mLen)) fun u _ =>
                  closeTo_update_run (hibeSimPreLoop g₁ g₂ (a_sk • g₁) (a_sk • g₂) (b • g₂)
                    (c • g₁) (c • g₂) (some sel) u idStar a x B q none) H qStar (gDummy, u)
              have hlog := bind_unif_hibeSimPreLoop_runLog_eq_trace g₁ g₂ (a_sk • g₁) (a_sk • g₂)
                (b • g₂) (c • g₁) (c • g₂) sel idStar a x H B qStar q none []
              simp only [List.any_nil, Bool.false_or] at hlog
              conv at h1 =>
                arg 3
                rw [← PMF.bind_apply, ← PMF.bind_apply, PMF.bind_const, hlog]
              exact h1.mono (hit_le_mul_extract (q := q) (T := T) a ((a_sk * b * c) • pair g₁ g₂) _
                (fun l hl => by
                  simpa using length_hibeBDHSimPreLoop_le g₁ g₂ _ _ _ _ _ idStar a x H hB q none
                    [] l hl))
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
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hBdh (Nat.cast_nonneg _))
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Game.coe_succProbability] using
    Game.advantage_le_of_apply_le hne
      (by simpa only [PMF.toOuterMeasure_apply_singleton] using hclose {true})
      (by simpa only [PMF.toOuterMeasure_apply_singleton] using hclose.symm {true})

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

/-- Intermediate reduction step (not a standalone computational security theorem, #25914),
conditioned directly on `saltedHibeBDHGame` without an adversary efficiency class or reduction
efficiency certificate: **BF-ROM selective-ID salted HIBE `IND$-CPA`.** For any `P`-bit-fixing
oracle `O`, adaptive `q`-extraction-query, per-round `T`-query adversary `B`, and upper bound
`eps_bdh` on `saltedHibeBDHGame`, the selective-ID real-vs-random advantage is at most
`P / |Salt| + ((q + 2) * T) * eps_bdh`. -/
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
  simp only [bfromGame_eq, saltedHibeRealExp, saltedHibeRandExp, evalAgainstOracle_salt_msk_r_eq]
  have h := bfrom_avg_of_unfixed_salt_le O
    (fun a => (PMF.uniformOfFintype F).bind fun a_sk =>
      (PMF.uniformOfFintype F).bind fun c =>
        evalAgainstOracle O.toPMF (hibePreLoop pair g₁ (some id) idStar a a_sk c B q none))
    (fun a => (PMF.uniformOfFintype F).bind fun a_sk =>
      (PMF.uniformOfFintype F).bind fun c =>
        evalAgainstOracle O.toPMF (hibePreLoop pair g₁ none idStar a a_sk c B q none))
    (c := (((q + 2) * T : ℕ) : ℝ)) (Nat.cast_nonneg _)
    (fun a => (Game.succProbability (saltedHibeBDHGameAt pair g₁ g₂ idStar a q T O B) : ℝ))
    (fun a hfree => bfrom_saltedHibeAt_realRand_le_of_bdh_le pair g₁ g₂ hg₂ id idStar O B hB hfree
      le_rfl)
    (fun _ => NNReal.coe_nonneg _)
  rw [avg_saltedHibeBDHGameAt_eq] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hBdh (Nat.cast_nonneg _)))

/-- Intermediate reduction step (not a standalone computational security theorem, #25914),
conditioned directly on `saltedHibeBDHGame` without an adversary efficiency class or reduction
efficiency certificate: **BF-ROM selective-ID salted HIBE left-vs-right `IND-CPA`.** Splits fixed
salts before the triangle inequality so `P / |Salt|` is charged once:
`P / |Salt| + 2 * ((q + 2) * T) * eps_bdh`. -/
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
  simp only [bfromGame_eq, saltedHibeLRExp, saltedHibeRealExp, Bool.false_eq_true, ↓reduceIte,
    evalAgainstOracle_salt_msk_r_eq]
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
      have hL := bfrom_saltedHibeAt_realRand_le_of_bdh_le (q := q) pair g₁ g₂ hg₂ Prod.fst idStar
        O B hB hfree le_rfl
      have hR := bfrom_saltedHibeAt_realRand_le_of_bdh_le (q := q) pair g₁ g₂ hg₂ Prod.snd idStar
        O B hB hfree le_rfl
      linarith)
    (fun _ => NNReal.coe_nonneg _)
  rw [avg_saltedHibeBDHGameAt_eq] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hBdh (by positivity)))

end BFROMReduction

end Cslib.Crypto.AIROM.SaltedHIBE
