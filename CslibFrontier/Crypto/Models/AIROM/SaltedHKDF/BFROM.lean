/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHKDF.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith

/-!
# Salted Two-Stage HKDF Concrete `BF-ROM` Bounds

This module proves the two-hop concrete `(P, T)`-`BF-ROM` distinguishing bounds for the salted
two-stage Extract-then-Expand HKDF defined in `CslibFrontier.Crypto.Models.AIROM.SaltedHKDF.Defs`,
reusing `bfrom_weighted_resample_le` from `CslibFrontier.Crypto.Models.AIROM.SaltedSlice` and the
sticky-flag handler lemmas from `CslibFrontier.Languages.Probabilistic.Oracle.Latch`:

* Hop 1 (Extract): replacing `prk = H (a, Sum.inl ikm)` (for `ikm <- ikmDist` with pointwise
  probability at most `pmax`) by a uniform `prk : Key` incurs advantage at most
  `P * pmax / |Salt| + T * pmax`.
* Hop 2 (Expand): replacing `okm i = H (a, Sum.inr (prk, info, i))` (for uniform `prk : Key`) by
  a uniform `okm : Fin L -> Key` incurs advantage at most `P / (|Salt| * |Key|) + T / |Key|`.

Combining the two hops via `Game.advantage_triangle` yields a bound valid at all boundary values
`P = 0`, `T = 0`, and `L = 0`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedHkdf_extract_le`: Hop 1 (Extract) `(P, T)`-`BF-ROM` bound.
* `Cslib.Crypto.AIROM.bfrom_saltedHkdf_expand_le`: Hop 2 (Expand) `(P, T)`-`BF-ROM` bound.
* `Cslib.Crypto.AIROM.bfrom_saltedHkdf_le`: combined two-hop `(P, T)`-`BF-ROM` bound.
* `Cslib.Crypto.AIROM.bfrom_saltedHkdf_uniform_le`: specialization to uniform `IKM`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

section Helpers

private theorem eval_realExp_toReal {Salt IKM Info Key : Type} {L : ℕ}
    [Fintype Salt] [Nonempty Salt]
    (ikm : IKM) (info : Info) (H : SaltedHKDFDomain Salt IKM Info Key L → Key)
    (B : Salt × (Fin L → Key) →
      ProbOracleComp (fun _ : SaltedHKDFDomain Salt IKM Info Key L => Key) Bool) :
    Pr[(saltedHkdfRealExp ikm info B).run fun x => pure (H x)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        Pr[(B (a, hkdfDerive a H ikm info)).run fun x => pure (H x)] := by
  unfold saltedHkdfRealExp
  simp only [run_bind, run_sample, run_hkdfDeriveM, pure_bind, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]

private theorem eval_hybridExp_toReal {Salt IKM Info Key : Type} {L : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype Key] [Nonempty Key]
    (info : Info) (H : SaltedHKDFDomain Salt IKM Info Key L → Key)
    (B : Salt × (Fin L → Key) →
      ProbOracleComp (fun _ : SaltedHKDFDomain Salt IKM Info Key L => Key) Bool) :
    Pr[(saltedHkdfHybridExp info B).run fun x => pure (H x)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ prk : Key,
        (PMF.uniformOfFintype Key prk).toReal *
          Pr[(B (a, hkdfExpand a H prk info)).run fun x => pure (H x)] := by
  unfold saltedHkdfHybridExp
  simp only [run_bind, run_sample, run_hkdfExpandM, pure_bind, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]

private theorem eval_idealExp_toReal {Salt IKM Info Key : Type} {L : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype Key] [Nonempty Key]
    (H : SaltedHKDFDomain Salt IKM Info Key L → Key)
    (B : Salt × (Fin L → Key) →
      ProbOracleComp (fun _ : SaltedHKDFDomain Salt IKM Info Key L => Key) Bool) :
    Pr[(saltedHkdfIdealExp B).run fun x => pure (H x)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        (Fintype.card (Fin L → Key) : ℝ)⁻¹ * ∑ okm : Fin L → Key,
          Pr[(B (a, okm)).run fun x => pure (H x)] := by
  unfold saltedHkdfIdealExp
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]

private theorem sum_uniform_unit_eq {Key : Type} [Fintype Key] [Nonempty Key] (g : Key → ℝ) :
    ∑ f : Unit → Key, (uniformOracle Unit Key f).toReal * g (f ()) =
      ∑ prk : Key, (PMF.uniformOfFintype Key prk).toReal * g prk := by
  let e : (Unit → Key) ≃ Key := Equiv.funUnique Unit Key
  refine Fintype.sum_equiv e _ _ fun f => ?_
  simp [uniformOracle, e]

private noncomputable def predHitProb {D R : Type}
    (H : D → R) (pred : D → Bool)
    (p : ProbOracleComp (fun _ : D => R) Bool) : ℝ :=
  ((ProbOracleComp.runWith
    (OracleComp.latchHandler (fun q => PMF.pure (H q)) (fun q _ => pred q)) p
    false).toOuterMeasure {x | x.2 = true}).toReal

private theorem abs_run_agree_sub_le {D R : Type} (H₁ H₂ : D → R) (pred : D → Bool)
    (hagree : ∀ q, pred q = false → H₁ q = H₂ q)
    (p : ProbOracleComp (fun _ : D => R) Bool) :
    |Pr[p.run fun x => pure (H₁ x)] - Pr[p.run fun x => pure (H₂ x)]| ≤
      predHitProb H₂ pred p := by
  have hiub := ProbOracleComp.identicalUntilBad_latchHandler
    (fun q => PMF.pure (H₁ q)) (fun q => PMF.pure (H₂ q)) (fun q _ => pred q)
    fun q _ hq => by rw [hagree q hq]
  have hdiff := hiub.abs_sub_le p false (fun x => PMF.pure x.1) true
  have hfst (K : D → R) :
      ((ProbOracleComp.runWith
          (OracleComp.latchHandler (fun q => PMF.pure (K q)) (fun q _ => pred q)) p
          false).bind fun x => PMF.pure x.1) = ProbComp.eval (p.run fun q => pure (K q)) := by
    rw [show ((ProbOracleComp.runWith
          (OracleComp.latchHandler (fun q => PMF.pure (K q)) (fun q _ => pred q)) p
          false).bind fun x => PMF.pure x.1) =
        (ProbOracleComp.runWith
          (OracleComp.latchHandler (fun q => PMF.pure (K q)) (fun q _ => pred q)) p
          false).map Prod.fst from rfl,
      runWith_latchHandler_map_fst, eval_run]
    simp [OracleComp.interpret]
  rw [hfst, hfst, hiub.bad_eq p false] at hdiff
  exact hdiff

private theorem sum_predHitProb_le {D R K : Type} [Fintype K] [DecidableEq K]
    (H : D → R) (proj : D → Option K)
    {p : ProbOracleComp (fun _ : D => R) Bool} {T : ℕ} (hp : p.IsQueryBounded T) :
    ∑ k : K, predHitProb H (fun q => decide (proj q = some k)) p ≤ (T : ℝ) := by
  let O : D → ProbComp R := fun q => pure (H q)
  let μ := ProbComp.eval (p.runLog O)
  let hitKeys (z : Bool × List (D × R)) : Finset K := (z.2.filterMap fun e => proj e.1).toFinset
  have hterm (k : K) :
      (ProbOracleComp.runWith
        (OracleComp.latchHandler (fun q => PMF.pure (H q))
          (fun q _ => decide (proj q = some k))) p false).toOuterMeasure {x | x.2 = true} =
        ∑' z, μ z * if k ∈ hitKeys z then 1 else 0 := by
    have hlog := runWith_latchHandler_eq_eval_runLog O (fun q _ => decide (proj q = some k)) p
    simp only [O, ProbComp.eval_pure] at hlog
    rw [hlog, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun z => ?_
    have hiff : z ∈ (fun x : Bool × List (D × R) =>
        (x.1, x.2.any fun e => decide (proj e.1 = some k))) ⁻¹' {x | x.2 = true} ↔
        k ∈ hitKeys z := by
      simp [hitKeys, List.any_eq_true]
    by_cases hk : k ∈ hitKeys z
    · rw [Set.indicator_of_mem (hiff.mpr hk), ite_eq_left hk, mul_one]
    · rw [Set.indicator_of_notMem (mt hiff.mp hk), ite_eq_right hk, mul_zero]
  have hsum_enn : ∑ k : K,
      (ProbOracleComp.runWith
        (OracleComp.latchHandler (fun q => PMF.pure (H q))
          (fun q _ => decide (proj q = some k))) p false).toOuterMeasure {x | x.2 = true} ≤
      (T : ℝ≥0∞) := by
    simp_rw [hterm]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    calc ∑' z, ∑ k : K, μ z * (if k ∈ hitKeys z then (1 : ℝ≥0∞) else 0)
        = ∑' z, μ z * ((hitKeys z).card : ℝ≥0∞) :=
          tsum_congr fun z => by
            rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
              nsmul_eq_mul, mul_one]
      _ ≤ ∑' z, μ z * (T : ℝ≥0∞) :=
          tsum_le_tsum fun z => by
            by_cases hz : z ∈ μ.support
            · gcongr
              exact_mod_cast (List.toFinset_card_le _).trans
                ((List.length_filterMap_le _ _).trans (hp.length_runLog_le O z hz))
            · simp [(μ.apply_eq_zero_iff z).mpr hz]
      _ = (T : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  have hfin (k : K) :
      (ProbOracleComp.runWith
        (OracleComp.latchHandler (fun q => PMF.pure (H q))
          (fun q _ => decide (proj q = some k))) p false).toOuterMeasure {x | x.2 = true} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top <| by
      rw [PMF.toOuterMeasure_apply]
      exact (tsum_le_tsum fun z => Set.indicator_le_self _ _ z).trans_eq (PMF.tsum_coe _)
  simp_rw [predHitProb]
  rw [← ENNReal.toReal_sum fun k _ => hfin k]
  exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg T) (by simpa using hsum_enn)

private theorem card_fiber_biUnion_le {Salt K X R : Type} {P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [DecidableEq K]
    (O : BitFixingOracle (Salt × X) R P) (proj : X → Option K) :
    ∑ a : Salt, ((O.fixed.filter fun q => q.1 = a).biUnion fun q =>
      match proj q.2 with
      | some k => {k}
      | none => ∅).card ≤ P := by
  have hopt (x : X) : (match proj x with | some k => ({k} : Finset K) | none => ∅).card ≤ 1 := by
    cases proj x with
    | none => simp
    | some k => simp
  have hfib (a : Salt) :
      ((O.fixed.filter fun q => q.1 = a).biUnion fun q =>
        match proj q.2 with
        | some k => ({k} : Finset K)
        | none => ∅).card ≤ (O.fixed.filter fun q => q.1 = a).card :=
    Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun q _ => hopt q.2).trans_eq (by simp)
  exact (Finset.sum_le_sum fun a _ => hfib a).trans <|
    (Finset.card_eq_sum_card_fiberwise
      (f := fun q => q.1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm.le.trans
      O.card_le

private theorem avg_sub_rearrange {Salt K H : Type} [Fintype Salt] [Fintype K] [Fintype H]
    (μ : PMF H) (w : PMF K) (c : ℝ) (f : Salt → K → H → ℝ) (g : Salt → H → ℝ) :
    (∑ k : K, (w k).toReal * ∑ h : H, (μ h).toReal * (c * ∑ a : Salt, f a k h)) -
      (∑ h : H, (μ h).toReal * (c * ∑ a : Salt, g a h)) =
      c * ∑ a : Salt, ∑ k : K, (w k).toReal * ∑ h : H, (μ h).toReal * (f a k h - g a h) := by
  have hL : ∑ k : K, (w k).toReal * ∑ h : H, (μ h).toReal * (c * ∑ a : Salt, f a k h) =
      c * ∑ a : Salt, ∑ k : K, (w k).toReal * ∑ h : H, (μ h).toReal * f a k h := by
    have hs1 : ∑ k : K, (w k).toReal * ∑ h : H, (μ h).toReal * (c * ∑ a : Salt, f a k h) =
        ∑ k : K, ∑ h : H, ∑ a : Salt, c * ((w k).toReal * ((μ h).toReal * f a k h)) :=
      Finset.sum_congr rfl fun k _ => by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun a _ => by ring
    rw [hs1]
    have hs2 : ∑ k : K, ∑ h : H, ∑ a : Salt, c * ((w k).toReal * ((μ h).toReal * f a k h)) =
        ∑ a : Salt, ∑ k : K, ∑ h : H, c * ((w k).toReal * ((μ h).toReal * f a k h)) := by
      calc _ = ∑ k : K, ∑ a : Salt, ∑ h : H, c * ((w k).toReal * ((μ h).toReal * f a k h)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hs2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by
        rw [Finset.mul_sum, Finset.mul_sum]
  have hR : ∑ h : H, (μ h).toReal * (c * ∑ a : Salt, g a h) =
      c * ∑ a : Salt, ∑ k : K, (w k).toReal * ∑ h : H, (μ h).toReal * g a h := by
    calc _ = ∑ h : H, ∑ a : Salt, c * ((μ h).toReal * g a h) :=
          Finset.sum_congr rfl fun h _ => by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a : Salt, c * ∑ h : H, (μ h).toReal * g a h := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = c * ∑ a : Salt, (∑ k : K, (w k).toReal) * ∑ h : H, (μ h).toReal * g a h := by
          rw [Probability.PMF.sum_toReal w, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = _ := congrArg (c * ·) (Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _)
  rw [hL, hR, ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg (c * ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg ((w k).toReal * ·) (Finset.sum_congr rfl fun h _ => by ring)

private def extractProj {IKM Info Key : Type} {L : ℕ} :
    SaltedHKDFInput IKM Info Key L → Option IKM
  | Sum.inl ikm => some ikm
  | Sum.inr _ => none

private def expandProj {IKM Info Key : Type} {L : ℕ} :
    SaltedHKDFInput IKM Info Key L → Option Key
  | Sum.inl _ => none
  | Sum.inr (prk, _, _) => some prk

private def extractBad {Salt IKM Info Key : Type} {L P : ℕ}
    [DecidableEq Salt] [DecidableEq IKM]
    (O : BitFixingOracle (SaltedHKDFDomain Salt IKM Info Key L) Key P) (a : Salt) : Finset IKM :=
  (O.fixed.filter fun q => q.1 = a).biUnion fun q =>
    match extractProj q.2 with
    | some ikm => {ikm}
    | none => ∅

private def expandBad {Salt IKM Info Key : Type} {L P : ℕ}
    [DecidableEq Salt] [DecidableEq Key]
    (O : BitFixingOracle (SaltedHKDFDomain Salt IKM Info Key L) Key P) (a : Salt) : Finset Key :=
  (O.fixed.filter fun q => q.1 = a).biUnion fun q =>
    match expandProj q.2 with
    | some prk => {prk}
    | none => ∅

private def liftProj {Salt X K : Type} [DecidableEq Salt]
    (a : Salt) (proj : X → Option K) (q : Salt × X) : Option K :=
  if q.1 = a then proj q.2 else none

end Helpers

section BFROMBounds

private theorem pmf_avg_prob_mem_Icc {α : Type} [Fintype α] (μ : PMF α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ ∑ x, (μ x).toReal * f x ∧ ∑ x, (μ x).toReal * f x ≤ 1 :=
  ⟨Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hf x).1,
    Probability.PMF.sum_mul_le μ f 1 fun x => (hf x).2⟩

variable {Salt IKM Info Key : Type} {L P T : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype IKM] [Nonempty IKM] [DecidableEq IKM]
  [Fintype Info] [DecidableEq Info]
  [Fintype Key] [Nonempty Key] [DecidableEq Key]

omit [Nonempty IKM] in
/-- **Hop 1 (Extract) concrete `(P, T)`-`BF-ROM` bound.** Replacing the extracted key
`prk = H (a, Sum.inl ikm)` (for `ikm <- ikmDist` with `Pr[ikmDist, {x}] <= pmax`) by a uniform
`prk : Key` incurs advantage at most `P * pmax / |Salt| + T * pmax`. -/
public theorem bfrom_saltedHkdf_extract_le
    (O : BitFixingOracle (SaltedHKDFDomain Salt IKM Info Key L) Key P)
    (ikmDist : PMF IKM) {pmax : ℝ} (hmax : ∀ x : IKM, Pr[ikmDist, {x}] ≤ pmax)
    (info : Info)
    (B : Salt × (Fin L → Key) →
      ProbOracleComp (fun _ : SaltedHKDFDomain Salt IKM Info Key L => Key) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromSaltedHkdfRealGame O ikmDist info B)
      (bfromGame O (saltedHkdfHybridExp info) B) : ℝ) ≤
      (P : ℝ) * pmax / (Fintype.card Salt : ℝ) + (T : ℝ) * pmax := by
  let e : Salt → IKM → Unit → SaltedHKDFDomain Salt IKM Info Key L :=
    fun a ikm _ => (a, Sum.inl ikm)
  have hfree : ∀ a ikm, ikm ∉ extractBad O a → ∀ x : Unit, e a ikm x ∉ O.fixed :=
    fun a ikm hnot _ hx => hnot <| Finset.mem_biUnion.mpr
      ⟨(a, Sum.inl ikm), Finset.mem_filter.mpr ⟨hx, rfl⟩, by simp [extractProj]⟩
  have hsplit : (Game.advantage (bfromSaltedHkdfRealGame O ikmDist info B)
      (bfromGame O (saltedHkdfHybridExp info) B) : ℝ) =
      |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ ikm : IKM, (ikmDist ikm).toReal *
        ∑ H, (O.toPMF H).toReal *
          (Pr[(B (a, hkdfDerive a H ikm info)).run fun x => pure (H x)] -
            ∑ prk : Key, (PMF.uniformOfFintype Key prk).toReal *
              Pr[(B (a, hkdfExpand a H prk info)).run fun x => pure (H x)])| := by
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
      bfromSaltedHkdfRealGame, Probability.PMF.bind_apply_toReal, bfromGame, evalAgainstOracle,
      Probability.PMF.bind_apply_toReal]
    simp_rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
      eval_realExp_toReal, eval_hybridExp_toReal]
    exact congrArg abs (avg_sub_rearrange O.toPMF ikmDist (Fintype.card Salt : ℝ)⁻¹ _ _)
  have hmax' : ∀ x : IKM, (ikmDist x).toReal ≤ pmax := fun x => by
    simpa [PMF.toOuterMeasure_apply_singleton] using hmax x
  have hstep (a : Salt) (ikm : IKM) (H : SaltedHKDFDomain Salt IKM Info Key L → Key)
      (f : Unit → Key) :
      |Pr[(B (a, hkdfDerive a (Function.extend (e a ikm) f H) ikm info)).run
            fun x => pure (Function.extend (e a ikm) f H x)] -
          Pr[(B (a, hkdfExpand a H (f ()) info)).run fun x => pure (H x)]| ≤
        predHitProb H (fun q => decide (liftProj a extractProj q = some ikm))
          (B (a, hkdfExpand a H (f ()) info)) := by
    have hinj : Function.Injective (e a ikm) := fun _ _ _ => rfl
    have hderiv : hkdfDerive a (Function.extend (e a ikm) f H) ikm info =
        hkdfExpand a H (f ()) info := funext fun i => by
      have hprk : Function.extend (e a ikm) f H (a, Sum.inl ikm) = f () :=
        hinj.extend_apply f H ()
      rw [hkdfDerive, hkdfExtract, hkdfExpand, hkdfExpand, hprk]
      exact Function.extend_apply' _ _ _ fun hex => by
        obtain ⟨_, hu⟩ := hex
        cases hu
    rw [hderiv]
    exact abs_run_agree_sub_le _ _ _ (fun q hq =>
      Function.extend_apply' _ _ _ fun hex => by
        obtain ⟨_, rfl⟩ := hex
        simp [e, liftProj, extractProj] at hq) _
  rw [hsplit]
  refine (bfrom_weighted_resample_le O ikmDist hmax' e (fun _ _ _ _ _ => rfl) (extractBad O) hfree
    (card_fiber_biUnion_le O extractProj)
    (fun a ikm H => Pr[(B (a, hkdfDerive a H ikm info)).run fun x => pure (H x)])
    (fun a H f => Pr[(B (a, hkdfExpand a H (f ()) info)).run fun x => pure (H x)])
    (fun a ikm H f => predHitProb H (fun q => decide (liftProj a extractProj q = some ikm))
      (B (a, hkdfExpand a H (f ()) info)))
    (fun a H => ∑ prk : Key, (PMF.uniformOfFintype Key prk).toReal *
      Pr[(B (a, hkdfExpand a H prk info)).run fun x => pure (H x)])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun a H => pmf_avg_prob_mem_Icc (PMF.uniformOfFintype Key) _
      fun _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (err := 0) hstep
    (fun a H => by
      rw [sum_uniform_unit_eq fun prk =>
        Pr[(B (a, hkdfExpand a H prk info)).run fun x => pure (H x)]]
      simp)
    (fun a H f => sum_predHitProb_le H (liftProj a extractProj)
      (hB (a, hkdfExpand a H (f ()) info)))).trans_eq (add_zero _)

omit [Nonempty IKM] in
/-- **Hop 2 (Expand) concrete `(P, T)`-`BF-ROM` bound.** Under a uniform `prk : Key`, replacing
`okm i = H (a, Sum.inr (prk, info, i))` by a uniform `okm : Fin L -> Key` incurs advantage at most
`P / (|Salt| * |Key|) + T / |Key|`. -/
public theorem bfrom_saltedHkdf_expand_le
    (O : BitFixingOracle (SaltedHKDFDomain Salt IKM Info Key L) Key P) (info : Info)
    (B : Salt × (Fin L → Key) →
      ProbOracleComp (fun _ : SaltedHKDFDomain Salt IKM Info Key L => Key) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedHkdfHybridExp info) B)
      (bfromGame O saltedHkdfIdealExp B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Key : ℝ)) +
        (T : ℝ) / (Fintype.card Key : ℝ) := by
  let e : Salt → Key → Fin L → SaltedHKDFDomain Salt IKM Info Key L :=
    fun a prk i => (a, Sum.inr (prk, info, i))
  have hsplit : (Game.advantage (bfromGame O (saltedHkdfHybridExp info) B)
      (bfromGame O saltedHkdfIdealExp B) : ℝ) =
      |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ prk : Key,
        (PMF.uniformOfFintype Key prk).toReal * ∑ H, (O.toPMF H).toReal *
          (Pr[(B (a, hkdfExpand a H prk info)).run fun x => pure (H x)] -
            (Fintype.card (Fin L → Key) : ℝ)⁻¹ * ∑ okm : Fin L → Key,
              Pr[(B (a, okm)).run fun x => pure (H x)])| := by
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, bfromGame,
      bfromGame, evalAgainstOracle, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
      Probability.PMF.bind_apply_toReal]
    simp_rw [eval_hybridExp_toReal, eval_idealExp_toReal]
    have hL : ∑ H, (O.toPMF H).toReal * ((Fintype.card Salt : ℝ)⁻¹ *
          ∑ a : Salt, ∑ prk : Key, (PMF.uniformOfFintype Key prk).toReal *
            Pr[(B (a, hkdfExpand a H prk info)).run fun x => pure (H x)]) =
        ∑ prk : Key, (PMF.uniformOfFintype Key prk).toReal *
          ∑ H, (O.toPMF H).toReal * ((Fintype.card Salt : ℝ)⁻¹ *
            ∑ a : Salt, Pr[(B (a, hkdfExpand a H prk info)).run fun x => pure (H x)]) := by
      simp_rw [Finset.mul_sum]
      exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans <|
        Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    exact congrArg abs ((congrArg (· - _) hL).trans
      (avg_sub_rearrange O.toPMF (PMF.uniformOfFintype Key) (Fintype.card Salt : ℝ)⁻¹ _ _))
  rw [hsplit]
  exact (bfrom_weighted_resample_le O (PMF.uniformOfFintype Key)
    (wmax := (Fintype.card Key : ℝ)⁻¹)
    (fun prk => by rw [Probability.PMF.uniformOfFintype_apply_toReal])
    e (fun _ _ _ _ h => by simpa [e] using h) (expandBad O)
    (fun a prk hnot i hx => hnot <| Finset.mem_biUnion.mpr
      ⟨(a, Sum.inr (prk, info, i)), Finset.mem_filter.mpr ⟨hx, rfl⟩, by simp [expandProj]⟩)
    (card_fiber_biUnion_le O expandProj)
    (fun a prk H => Pr[(B (a, hkdfExpand a H prk info)).run fun x => pure (H x)])
    (fun a H f => Pr[(B (a, f)).run fun x => pure (H x)])
    (fun a prk H f => predHitProb H (fun q => decide (liftProj a expandProj q = some prk))
      (B (a, f)))
    (fun a H => (Fintype.card (Fin L → Key) : ℝ)⁻¹ * ∑ okm : Fin L → Key,
      Pr[(B (a, okm)).run fun x => pure (H x)])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun a H => by
      rw [← div_eq_inv_mul, ← Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div]
      exact pmf_avg_prob_mem_Icc (PMF.uniformOfFintype (Fin L → Key)) _
        fun _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (err := 0)
    (fun a prk H f => by
      have hinj : Function.Injective (e a prk) := fun _ _ h => by simpa [e] using h
      rw [show hkdfExpand a (Function.extend (e a prk) f H) prk info = f from
        funext fun i => hinj.extend_apply f H i]
      exact abs_run_agree_sub_le _ _ _ (fun q hq =>
        Function.extend_apply' _ _ _ fun hex => by
          obtain ⟨i, rfl⟩ := hex
          simp [e, liftProj, expandProj] at hq) _)
    (fun a H => by
      rw [uniformOracle, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
      simp)
    (fun a H f => sum_predHitProb_le H (liftProj a expandProj) (hB (a, f)))).trans_eq (by ring)

omit [Nonempty IKM] in
/-- **Combined Two-Hop Concrete `(P, T)`-`BF-ROM` Salted HKDF Bound.** Valid unconditionally for
all `P`, `T`, and `L` (including `P = 0`, `T = 0`, and `L = 0`). -/
public theorem bfrom_saltedHkdf_le
    (O : BitFixingOracle (SaltedHKDFDomain Salt IKM Info Key L) Key P)
    (ikmDist : PMF IKM) {pmax : ℝ} (hmax : ∀ x : IKM, Pr[ikmDist, {x}] ≤ pmax)
    (info : Info)
    (B : Salt × (Fin L → Key) →
      ProbOracleComp (fun _ : SaltedHKDFDomain Salt IKM Info Key L => Key) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromSaltedHkdfRealGame O ikmDist info B)
      (bfromGame O saltedHkdfIdealExp B) : ℝ) ≤
      (P : ℝ) * pmax / (Fintype.card Salt : ℝ) + (T : ℝ) * pmax +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Key : ℝ)) +
        (T : ℝ) / (Fintype.card Key : ℝ) := by
  have h1 := bfrom_saltedHkdf_extract_le O ikmDist hmax info B hB
  have h2 := bfrom_saltedHkdf_expand_le O info B hB
  have htri : (Game.advantage (bfromSaltedHkdfRealGame O ikmDist info B)
      (bfromGame O saltedHkdfIdealExp B) : ℝ) ≤
      (Game.advantage (bfromSaltedHkdfRealGame O ikmDist info B)
        (bfromGame O (saltedHkdfHybridExp info) B) : ℝ) +
      (Game.advantage (bfromGame O (saltedHkdfHybridExp info) B)
        (bfromGame O saltedHkdfIdealExp B) : ℝ) := by
    exact_mod_cast Game.advantage_triangle
      (bfromSaltedHkdfRealGame O ikmDist info B)
      (bfromGame O (saltedHkdfHybridExp info) B)
      (bfromGame O saltedHkdfIdealExp B)
  linarith

/-- Specialization of `bfrom_saltedHkdf_le` to uniformly random `IKM`. -/
public theorem bfrom_saltedHkdf_uniform_le
    (O : BitFixingOracle (SaltedHKDFDomain Salt IKM Info Key L) Key P) (info : Info)
    (B : Salt × (Fin L → Key) →
      ProbOracleComp (fun _ : SaltedHKDFDomain Salt IKM Info Key L => Key) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromSaltedHkdfRealGame O (PMF.uniformOfFintype IKM) info B)
      (bfromGame O saltedHkdfIdealExp B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card IKM : ℝ)) +
        (T : ℝ) / (Fintype.card IKM : ℝ) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Key : ℝ)) +
        (T : ℝ) / (Fintype.card Key : ℝ) := by
  have h := bfrom_saltedHkdf_le O (PMF.uniformOfFintype IKM)
    (pmax := (Fintype.card IKM : ℝ)⁻¹)
    (fun x => by
      rw [PMF.toOuterMeasure_apply_singleton, Probability.PMF.uniformOfFintype_apply_toReal])
    info B hB
  refine h.trans_eq ?_
  ring

end BFROMBounds

end Cslib.Crypto.AIROM
