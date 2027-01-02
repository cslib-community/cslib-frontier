/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Internal.Coupling
import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Internal.DeferredBad
import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Internal.DeferredBounds
import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Internal.LazyEquiv
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BoolPairDiff
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Product.CompleteTbl
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deferred Bad-Event Bound for Secret-IV Salted Merkle-Damgard PRF

Internal proof module (not re-exported by `SaltedMD`) completing `bfrom_saltedMDPRF_le_aux` by
combining `Internal.LazyEquiv`, `Internal.Coupling`, `Internal.DeferredBad`, and
`Internal.DeferredBounds`.
-/

namespace Cslib.Crypto.AIROM.SaltedMD

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Deferred

variable {Salt CV B State : Type} {L : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype CV] [Nonempty CV] [DecidableEq CV]
  [Fintype B] [DecidableEq B]

private abbrev initReal {P : ℕ} (O : BitFixingOracle (OracleDom Salt CV B L) CV P)
    (a : Salt) (k : CV) : RealSt Salt CV B L :=
  { tbl := oracleToOpt O, outTbl := fun _ => none
    dataTbl := Function.update (fun _ => none) [] (some k)
    seen := [k], advCVs := fixedCVs O a, bad := decide (k ∈ fixedCVs O a) }

private abbrev initIdeal {P : ℕ} (O : BitFixingOracle (OracleDom Salt CV B L) CV P)
    (a : Salt) (k : CV) : IdealSt Salt CV B L :=
  { advTbl := oracleToOpt O, outTbl := fun _ => none
    dataTbl := Function.update (fun _ => none) [] (some k)
    seen := [k], advCVs := fixedCVs O a, bad := decide (k ∈ fixedCVs O a) }

omit [Fintype Salt] [Nonempty Salt] [Fintype CV] [Nonempty CV] [Fintype B] in
private theorem initGood {P : ℕ} (O : BitFixingOracle (OracleDom Salt CV B L) CV P)
    (a : Salt) (k : CV) (hk : k ∉ fixedCVs O a) :
    Good a k (initReal O a k) (initIdeal O a k) := by
  have hnone (blk : MDBlock B L) : oracleToOpt O (a, (k, blk)) = none := by
    simp only [oracleToOpt]
    split_ifs with hf
    · have hm : k ∈ fixedCVs O a :=
        Finset.mem_image.mpr ⟨(a, (k, blk)), Finset.mem_filter.mpr ⟨hf, rfl⟩, rfl⟩
      exact absurd hm hk
    · rfl
  refine
    { rbad := decide_eq_false hk, sbad := decide_eq_false hk, outEq := rfl, dataEq := rfl
      seenEq := rfl, advEq := rfl, rootEq := by simp, nodup := List.nodup_singleton k
      dataMem := fun p _ h => by by_cases hp : p = [] <;> simp_all
      dataInj := fun p₁ p₂ _ _ _ => by by_cases h1 : p₁ = [] <;> by_cases h2 : p₂ = [] <;> simp_all
      dataPrefix := fun _ _ h => by simp at h, outDom := fun _ h => by simp at h
      tblAgree := fun _ _ => rfl, disjoint := fun _ hc => (List.mem_singleton.mp hc) ▸ hk
      advAvoid := fun q hq hqa => by
        simp only [oracleToOpt] at hq
        split_ifs at hq with hf
        · exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hf, hqa⟩, rfl⟩
        · simp at hq
      tblData := fun p _ _ hp => by by_cases h0 : p = [] <;> simp_all
      tblOut := fun m _ hm => by
        by_cases h0 : m.val = []
        · rw [h0] at hm
          exact (Option.some.inj (by simpa using hm)) ▸ hnone _
        · simp_all }

private theorem completeTbl_oracleToOpt {α CV : Type} [Fintype α] [DecidableEq α]
    [Fintype CV] [Nonempty CV] {P : ℕ} (O : BitFixingOracle α CV P) :
    Probability.PMF.completeTbl (oracleToOpt O) = O.toPMF := by
  rw [Probability.PMF.completeTbl_eq_pi, O.toPMF_eq_pi]
  congr 1
  funext x
  by_cases hx : x ∈ O.fixed
  · simp [oracleToOpt, hx]
  · simp [oracleToOpt, hx]

private theorem bfrom_real_eq_lazy {P q : ℕ} (O : BitFixingOracle (OracleDom Salt CV B L) CV P)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool)) :
    bfromGame O (saltedMDRealExp L q) B' =
      (PMF.uniformOfFintype Salt).bind fun a =>
        ((PMF.uniformOfFintype CV).bind fun k =>
          ProbComp.eval (realLoop a k B' q none (initReal O a k))).map Prod.fst := by
  simp only [bfromGame, evalAgainstOracle, saltedMDRealExp, AdaptivePRF.saltedPrfRealExperiment,
    run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.map_bind, PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun k => ?_)
  rw [← completeTbl_oracleToOpt O]
  exact (eval_realLoop_eq a k B' q none (initReal O a k) fun _ hH =>
    ⟨fun x v hx => Probability.PMF.completeTbl_support_of_some _ x v hx hH,
     fun p _ hp => by by_cases h0 : p = [] <;> simp_all,
     fun _ _ h => by simp at h⟩).symm

private theorem bfrom_ideal_eq_lazy {P q : ℕ} (O : BitFixingOracle (OracleDom Salt CV B L) CV P)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool)) :
    bfromGame O (saltedMDIdealExp L q) B' =
      (PMF.uniformOfFintype Salt).bind fun a =>
        ((PMF.uniformOfFintype CV).bind fun k =>
          ProbComp.eval (idealLoop a k B' q none (initIdeal O a k))).map Prod.fst := by
  simp only [bfromGame, evalAgainstOracle, saltedMDIdealExp, AdaptivePRF.saltedPrfRandExperiment,
    run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.map_bind]
  symm
  refine (congrArg (PMF.bind _) (funext fun k => ?_)).trans (PMF.bind_const _ _)
  rw [← completeTbl_oracleToOpt O,
    ← Probability.PMF.completeTbl_none (α := MDMsg B L) (CV := CV)]
  exact eval_idealLoop_eq a k B' q none _

omit [Fintype Salt] [Nonempty Salt] [Fintype B] in
private theorem idealLoop_uniform_bad_eq {P q : ℕ}
    (O : BitFixingOracle (OracleDom Salt CV B L) CV P)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (a : Salt) :
    (((PMF.uniformOfFintype CV).bind fun k =>
      ProbComp.eval (idealLoop a k B' q none (initIdeal O a k))).map Prod.snd true).toReal =
    Pr[defLoop a B' q none
      ⟨oracleToOpt O, fun _ => none, {[]}, fixedCVs O a⟩ >>= fun z => badDraw z.1.card [] z.2] := by
  let d₀ : DefSt Salt CV B L := ⟨oracleToOpt O, fun _ => none, {[]}, fixedCVs O a⟩
  rw [PMF.map_bind, Probability.PMF.uniformOfFintype_bind_apply_toReal]
  have hterm (k : CV) :
      ((ProbComp.eval (idealLoop a k B' q none (initIdeal O a k))).map Prod.snd true).toReal =
        Pr[defLoop a B' q none d₀ >>= fun z => badDraw (z.1.card - 1) [k] z.2] := by
    simpa [Finset.card_singleton, d₀, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map] using
      idealLoop_bad_eq a k B' q none (initIdeal O a k) {[]}
        (fun p => by by_cases hp : p = [] <;> simp [hp]) (by simp)
  simp_rw [hterm]
  rw [← Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, ← ProbComp.eval_uniform,
    ← ProbComp.probability_bind]
  simpa [d₀] using uniform_bind_badDraw_eq (defLoop a B' q none d₀) [] 0 fun z hz => by
    simpa [d₀] using Finset.card_le_card (defLoop_dom_subset a B' q none d₀ z hz)

omit [Fintype Salt] [Nonempty Salt] [Fintype B] in
private theorem prob_bind_decide_eq {α : Type} [DecidableEq α] (p : ProbComp α) (y : α) :
    Pr[p >>= fun x => pure (decide (x = y))] = (ProbComp.eval p y).toReal := by
  rw [ProbComp.eval_bind, PMF.bind_apply, tsum_eq_single y]
  · simp [ProbComp.eval_pure, PMF.pure_apply]
  · intro x hx
    simp [ProbComp.eval_pure, PMF.pure_apply, hx]

omit [Fintype Salt] [Nonempty Salt] [Fintype B] in
private theorem saltedMDPRF_perSalt_le {P q T : ℕ}
    (O : BitFixingOracle (OracleDom Salt CV B L) CV P)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (hB : ∀ c, (B' c).IsQueryBounded T) (a : Salt) :
    (Game.advantage
      (((PMF.uniformOfFintype CV).bind fun k =>
        ProbComp.eval (realLoop a k B' q none (initReal O a k))).map Prod.fst)
      (((PMF.uniformOfFintype CV).bind fun k =>
        ProbComp.eval (idealLoop a k B' q none (initIdeal O a k))).map Prod.fst) : ℝ) ≤
    (((q * L + 1) * ((fixedCVs O a).card + (q + 1) * T) + (q * L + 1).choose 2 : ℕ) : ℝ) /
      (Fintype.card CV : ℝ) := by
  have hCV : (0 : ℝ) < Fintype.card CV := by exact_mod_cast Fintype.card_pos (α := CV)
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  refine (Probability.PMF.abs_fst_sub_le_of_eq_on_false _ _ fun o => ?_).trans ?_
  · rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun k => congrArg (_ * ·) ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      ← prob_bind_decide_eq (realLoop a k B' q none (initReal O a k)),
      ← prob_bind_decide_eq (idealLoop a k B' q none (initIdeal O a k))]
    by_cases hk : k ∈ fixedCVs O a
    · exact (realLoop_bad_true a k B' q none (initReal O a k) (decide_eq_true hk) o).trans
        (idealLoop_bad_true a k B' q none (initIdeal O a k) (decide_eq_true hk) o).symm
    · exact realLoop_eq_ideal_on_false a k B' q none _ _ (initGood O a k hk) o
  · rw [idealLoop_uniform_bad_eq O B' a]
    let d₀ : DefSt Salt CV B L := ⟨oracleToOpt O, fun _ => none, {[]}, fixedCVs O a⟩
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [ProbComp.eval_bind]
    refine Probability.PMF.bind_apply_le_on_support _ fun z hz => ?_
    obtain ⟨hdC, haC⟩ := defLoop_bounds a hB q none d₀ z (ProbComp.support_eval _ ▸ hz)
    have h1 : z.1.card ≤ q * L + 1 := by simpa [d₀, Nat.add_comm] using hdC
    have hnat := Nat.add_le_add (Nat.mul_le_mul h1 haC) (Nat.choose_le_choose 2 h1)
    have hb := (prob_badDraw_le z.1.card [] z.2 List.nodup_nil (by simp)).trans
      (div_le_div_of_nonneg_right
        (by simpa only [List.length_nil, zero_add] using (Nat.cast_le (α := ℝ)).mpr hnat) hCV.le)
    exact (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm.le.trans
      (ENNReal.ofReal_le_ofReal hb)

/-- Unconditional `(P, T)`-`BF-ROM` bound for secret-IV salted length-padded Merkle-Damgard PRF. -/
public theorem bfrom_saltedMDPRF_le_aux
    {P q T : ℕ} (O : BitFixingOracle (OracleDom Salt CV B L) CV P)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (hB : ∀ c, (B' c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedMDRealExp L q) B')
      (bfromGame O (saltedMDIdealExp L q) B') : ℝ) ≤
      ((q * L + 1 : ℕ) : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card CV : ℝ)) +
        (((q * L + 1) * ((q + 1) * T) + (q * L + 1).choose 2 : ℕ) : ℝ) /
          (Fintype.card CV : ℝ) := by
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  rw [bfrom_real_eq_lazy O B', bfrom_ideal_eq_lazy O B', Game.coe_advantage,
    Game.coe_succProbability, Game.coe_succProbability,
    Probability.PMF.uniformOfFintype_bind_apply_toReal,
    Probability.PMF.uniformOfFintype_bind_apply_toReal,
    ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hSalt]
  refine (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => saltedMDPRF_perSalt_le O B' hB a)) hSalt.le).trans ?_
  rw [← Finset.sum_div, div_div, mul_comm (Fintype.card CV : ℝ)]
  have hsum : ∑ a : Salt, (((q * L + 1) * ((fixedCVs O a).card + (q + 1) * T) +
      (q * L + 1).choose 2 : ℕ) : ℝ) =
      ((q * L + 1 : ℕ) : ℝ) * (∑ a : Salt, ((fixedCVs O a).card : ℝ)) +
      (Fintype.card Salt : ℝ) *
        (((q * L + 1) * ((q + 1) * T) + (q * L + 1).choose 2 : ℕ) : ℝ) := by
    push_cast
    simp_rw [mul_add, add_assoc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum, add_div, mul_div_mul_left _ _ hSalt.ne']
  gcongr
  exact_mod_cast sum_card_fixedCVs_le O

end Deferred

end Cslib.Crypto.AIROM.SaltedMD
