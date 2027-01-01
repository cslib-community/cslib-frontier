/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.OmInv
import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.Coupling
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tight `BF-ROM` Tag-Isolated One-More Unforgeability Reduction

This module proves the tight `(P, T)`-`BF-ROM` reductions for adaptive `q`-blind-signing-query
tag-isolated one-more unforgeability (`OMUF`) and zero-signing-query (`KOA`) security of salted
random-oracle partially blind signatures over any tag-indexed homomorphic trapdoor permutation
family `f : PK -> Info -> (G ~+ G)`:

* `Cslib.Crypto.AIROM.SaltedPartBlindSig.bfrom_saltedPbsOmuf_le`:
  `Pr[OMUF] <= P / |Salt| + 1 / |G| + Pr[saltedPbsOmInvGame]` (factor `1` on `OM-INV`, zero
  guessing loss).
* `Cslib.Crypto.AIROM.SaltedPartBlindSig.bfrom_saltedPbsKoa_le`:
  `Pr[KOA] <= P / |Salt| + 1 / |G| + Pr[saltedPbsZeroSignInvGame]` (forward-only `q = 0` target
  inversion).

Both bounds handle all boundary cases `P = 0`, `q = 0`, and `T = 0` cleanly.
-/

namespace Cslib.Crypto.AIROM.SaltedPartBlindSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Salt-Slice Planting and Unqueried vs. All-Queried Partition -/

section Partition

variable {PK Salt Info M G State : Type}

private theorem extend_eq_plantSalt [DecidableEq Salt] (a : Salt)
    (H0 : SaltedPBSDomain Salt Info M → G) (h : Info × M → G) :
    Function.extend (fun p : Info × M => (⟨a, p.1, p.2⟩ : SaltedPBSDomain Salt Info M)) h H0 =
      plantSalt a H0 h := by
  funext ⟨a', info', m'⟩
  by_cases ha : a' = a
  · subst ha
    have hinj : Function.Injective (fun p : Info × M => (⟨a', p.1, p.2⟩ :
        SaltedPBSDomain Salt Info M)) := fun ⟨_, _⟩ ⟨_, _⟩ hq => by
      cases hq
      rfl
    simpa [plantSalt] using hinj.extend_apply h H0 (info', m')
  · have hnot : ¬ ∃ p : Info × M, (⟨a, p.1, p.2⟩ : SaltedPBSDomain Salt Info M) =
        ⟨a', info', m'⟩ := by
      rintro ⟨_, hq⟩
      cases hq
      exact ha rfl
    simp [plantSalt, ha, Function.extend_apply' _ _ _ hnot]

private theorem trackLoop_map_isSome [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info]
    [DecidableEq M] [DecidableEq G]
    (f : PK → Info → (G ≃+ G)) (pk : PK) (a : Salt)
    (H0 : SaltedPBSDomain Salt Info M → G) (h : Info × M → G)
    (B : SaltedPBSOnline PK Salt Info M G State) :
    ∀ (rem : ℕ) (signedTags : List Info) (roList : List (Info × M)) (st : Option (State × G)),
      ProbComp.eval (Option.isSome <$>
          saltedPbsTrackLoop (fun p i x => f p i x) (fun p i x => (f p i).symm x)
            pk a H0 h B rem signedTags roList st) =
        ProbComp.eval ((saltedPbsOmufLoop f pk a B rem signedTags st).run fun q =>
          pure (plantSalt a H0 h q))
  | rem, signedTags, roList, st => by
    rw [saltedPbsTrackLoop, saltedPbsOmufLoop, ProbComp.eval_map, ProbComp.eval_bind, run_bind,
      ProbComp.eval_bind]
    have hmap := runWith_map_state
      (fun q s => ProbComp.eval (saltedPbsTrackOracle a H0 h q s))
      (fun q (_ : Unit) => ProbComp.eval
        (StateT.lift (pure (plantSalt a H0 h q)) ()))
      (fun _ => ()) (fun q s => by
        dsimp only [saltedPbsTrackOracle, plantSalt, StateT.lift, pure, StateT.pure]
        by_cases ha : q.salt = a
        · by_cases hm : (q.info, q.msg) ∈ s
          · simp [ha, hm, ProbComp.eval_pure, PMF.pure_map]
          · simp [ha, hm, ProbComp.eval_pure, PMF.pure_map]
        · simp [ha, ProbComp.eval_pure, PMF.pure_map]) (B ⟨pk, a, st⟩) roList
    have hfst : (ProbComp.eval ((ProbOracleComp.runState (B ⟨pk, a, st⟩)
          (saltedPbsTrackOracle a H0 h)).run roList)).map Prod.fst =
        ProbComp.eval ((B ⟨pk, a, st⟩).run fun q => pure (plantSalt a H0 h q)) := by
      rw [eval_runState, ← show Prod.fst ∘ (fun z : _ × List (Info × M) => (z.1, ())) = Prod.fst
        from rfl, ← PMF.map_comp, hmap, ← eval_runState, runState_lift, ProbComp.eval_map,
        PMF.map_comp]
      exact PMF.map_id _
    rw [← hfst, PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨resp, roList'⟩ => ?_)
    dsimp only [Function.comp_def]
    cases resp with
    | forge info items =>
      dsimp only
      by_cases hpre : items.length = signedTags.count info + 1 ∧
          (items.map SaltedPBSForgeItem.msg).Nodup
      · rw [ite_eq_left hpre, run_saltedPbsVerifyItems]
        simp only [plantSalt, ↓reduceIte, ProbComp.eval_pure]
        by_cases hall : items.all (fun item => decide (item.sig.salt = a ∧ item.sig.info = info ∧
            f pk info item.sig.elem = h (info, item.msg))) = true
        · rw [ite_eq_left ⟨hpre.1, hpre.2, hall⟩, hall, ProbComp.eval_pure, PMF.pure_map]
          rfl
        · have hnot : ¬ (items.length = signedTags.count info + 1 ∧
              (items.map SaltedPBSForgeItem.msg).Nodup ∧
              items.all (fun item => decide (item.sig.salt = a ∧ item.sig.info = info ∧
                f pk info item.sig.elem = h (info, item.msg))) = true) :=
            fun h' => hall h'.2.2
          rw [ite_eq_right hnot, Bool.eq_false_iff.mpr hall, ProbComp.eval_pure, PMF.pure_map]
          rfl
      · have hnot : ¬ (items.length = signedTags.count info + 1 ∧
            (items.map SaltedPBSForgeItem.msg).Nodup ∧
            items.all (fun item => decide (item.sig.salt = a ∧ item.sig.info = info ∧
              f pk info item.sig.elem = h (info, item.msg))) = true) :=
          fun h' => hpre ⟨h'.1, h'.2.1⟩
        rw [ite_eq_right hpre, ite_eq_right hnot, run_pure, ProbComp.eval_pure, ProbComp.eval_pure,
          PMF.pure_map]
        rfl
    | sign info blinded st' =>
      cases rem with
      | zero => simp [run_pure, ProbComp.eval_pure]
      | succ rem' =>
        rw [← ProbComp.eval_map]
        exact trackLoop_map_isSome f pk a H0 h B rem' (info :: signedTags) roList'
          (some (st', (f pk info).symm blinded))

private theorem trackLoop_unqueried_le [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info]
    [DecidableEq M] [DecidableEq G]
    (fwd inv : PK → Info → G → G) (pk : PK) (a : Salt)
    (H0 : SaltedPBSDomain Salt Info M → G) (h : Info × M → G)
    (B : SaltedPBSOnline PK Salt Info M G State) :
    ∀ (rem : ℕ) (signedTags : List Info) (roList : List (Info × M)) (st : Option (State × G)),
      Pr[(fun o => match o with
          | none => false
          | some w => w.items.any fun item => decide ((w.info, item.msg) ∉ w.roList)) <$>
          saltedPbsTrackLoop fwd inv pk a H0 h B rem signedTags roList st] ≤
        Pr[saltedPbsUnqueriedLoop fwd inv pk a H0 h B rem roList st]
  | rem, signedTags, roList, st => by
    rw [saltedPbsTrackLoop, saltedPbsUnqueriedLoop, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_bind, PMF.map_bind]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun ⟨resp, roList'⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
    dsimp only [Function.comp_def]
    cases resp with
    | forge info items =>
      dsimp only
      by_cases hwin : items.length = signedTags.count info + 1 ∧
          (items.map SaltedPBSForgeItem.msg).Nodup ∧
          items.all (fun item => decide (item.sig.salt = a ∧ item.sig.info = info ∧
            fwd pk info item.sig.elem = h (info, item.msg))) = true
      · rw [ite_eq_left hwin, ProbComp.eval_pure, PMF.pure_map]
        dsimp only
        by_cases hany : items.any (fun item => decide ((info, item.msg) ∉ roList')) = true
        · rw [hany]
          cases hfind : items.find? (fun item => decide ((info, item.msg) ∉ roList')) with
          | none =>
            have hnone := List.find?_eq_none.mp hfind
            obtain ⟨item, hmem, hpred⟩ := List.any_eq_true.mp hany
            exact absurd hpred (hnone item hmem)
          | some item =>
            have hmem := List.mem_of_find?_eq_some hfind
            have hok := List.all_eq_true.mp hwin.2.2 item hmem
            simp only [decide_eq_true_eq] at hok
            simp [hok.2.2, ProbComp.eval_pure]
        · rw [Bool.eq_false_iff.mpr hany]
          simp
      · rw [ite_eq_right hwin, ProbComp.eval_pure, PMF.pure_map]
        simp
    | sign info blinded st' =>
      cases rem with
      | zero => simp [ProbComp.eval_pure]
      | succ rem' =>
        have hrec := trackLoop_unqueried_le fwd inv pk a H0 h B rem' (info :: signedTags) roList'
          (some (st', inv pk info blinded))
        rw [ProbComp.eval_map] at hrec
        exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hrec

private theorem trackLoop_allQueried_eq [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info]
    [DecidableEq M] [DecidableEq G]
    (fwd inv : PK → Info → G → G) (pk : PK) (a : Salt)
    (H0 : SaltedPBSDomain Salt Info M → G) (h : Info × M → G)
    (B : SaltedPBSOnline PK Salt Info M G State) :
    ∀ (rem : ℕ) (signedTags : List Info) (roList : List (Info × M)) (st : Option (State × G)),
      ProbComp.eval ((fun o => match o with
          | none => false
          | some w => w.items.all fun item => decide ((w.info, item.msg) ∈ w.roList)) <$>
          saltedPbsTrackLoop fwd inv pk a H0 h B rem signedTags roList st) =
        ProbComp.eval (saltedPbsAllQueriedLoop fwd inv pk a H0 h B rem signedTags roList st)
  | rem, signedTags, roList, st => by
    rw [saltedPbsTrackLoop, saltedPbsAllQueriedLoop, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨resp, roList'⟩ => ?_)
    dsimp only [Function.comp_def]
    cases resp with
    | forge info items =>
      dsimp only
      have hiff : ((items.length = signedTags.count info + 1 ∧
            (items.map SaltedPBSForgeItem.msg).Nodup ∧
            items.all (fun item => decide (item.sig.salt = a ∧ item.sig.info = info ∧
              fwd pk info item.sig.elem = h (info, item.msg))) = true) ∧
            items.all (fun item => decide ((info, item.msg) ∈ roList')) = true) ↔
          saltedPbsAllQueriedCheck fwd pk a h signedTags roList' info items = true := by
        simp only [saltedPbsAllQueriedCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        constructor
        · rintro ⟨⟨hlen, hnd, hall⟩, hmem⟩
          exact ⟨⟨hlen, hnd⟩, fun item hi => ⟨hmem item hi, hall item hi⟩⟩
        · rintro ⟨⟨hlen, hnd⟩, hall⟩
          exact ⟨⟨hlen, hnd, fun item hi => (hall item hi).2⟩, fun item hi => (hall item hi).1⟩
      by_cases hwin : items.length = signedTags.count info + 1 ∧
          (items.map SaltedPBSForgeItem.msg).Nodup ∧
          items.all (fun item => decide (item.sig.salt = a ∧ item.sig.info = info ∧
            fwd pk info item.sig.elem = h (info, item.msg))) = true
      · rw [ite_eq_left hwin, ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
        dsimp only
        congr 1
        exact Bool.eq_iff_iff.mpr ⟨fun hm => hiff.mp ⟨hwin, hm⟩, fun hc => (hiff.mpr hc).2⟩
      · rw [ite_eq_right hwin, ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
        congr 1
        exact (Bool.eq_false_iff.mpr fun hchk => hwin (hiff.mpr hchk).1).symm
    | sign info blinded st' =>
      cases rem with
      | zero => simp [ProbComp.eval_pure]
      | succ rem' =>
        rw [← ProbComp.eval_map]
        exact trackLoop_allQueried_eq fwd inv pk a H0 h B rem' (info :: signedTags) roList'
          (some (st', inv pk info blinded))

private theorem prob_plantSalt_le_unqueried_add_allQueried [AddCommGroup G] [DecidableEq Salt]
    [DecidableEq Info] [DecidableEq M] [DecidableEq G] {q : ℕ}
    (f : PK → Info → (G ≃+ G)) (pk : PK) (a : Salt)
    (H0 : SaltedPBSDomain Salt Info M → G) (h : Info × M → G)
    (B : SaltedPBSOnline PK Salt Info M G State) :
    Pr[(saltedPbsOmufLoop f pk a B q [] none).run fun x => pure (plantSalt a H0 h x)] ≤
      Pr[saltedPbsUnqueriedLoop (fun p i x => f p i x) (fun p i x => (f p i).symm x)
          pk a H0 h B q [] none] +
        Pr[saltedPbsAllQueriedLoop (fun p i x => f p i x) (fun p i x => (f p i).symm x)
          pk a H0 h B q [] [] none] := by
  let μ := ProbComp.eval (saltedPbsTrackLoop (fun p i x => f p i x)
    (fun p i x => (f p i).symm x) pk a H0 h B q [] [] none)
  let pUnq : Option (SaltedPBSTrackWin Salt Info M G) → Bool
    | none => false
    | some w => w.items.any fun item => decide ((w.info, item.msg) ∉ w.roList)
  let pAll : Option (SaltedPBSTrackWin Salt Info M G) → Bool
    | none => false
    | some w => w.items.all fun item => decide ((w.info, item.msg) ∈ w.roList)
  have hadd : (μ.map Option.isSome) true ≤ (μ.map pUnq) true + (μ.map pAll) true :=
    Probability.PMF.map_true_le_add μ fun o _ ho => by
      cases o with
      | none => simp at ho
      | some w =>
        by_cases hall : ∀ item ∈ w.items, (w.info, item.msg) ∈ w.roList
        · exact Or.inr (List.all_eq_true.mpr fun item hi => decide_eq_true (hall item hi))
        · push Not at hall
          obtain ⟨item, hmem, hnot⟩ := hall
          exact Or.inl (List.any_eq_true.mpr ⟨item, hmem, decide_eq_true hnot⟩)
  have hreal : ((μ.map Option.isSome) true).toReal ≤
      ((μ.map pUnq) true).toReal + ((μ.map pAll) true).toReal := by ennreal_to_real using hadd
  have h1 := congrArg (fun ν : PMF Bool => (ν true).toReal)
    ((ProbComp.eval_map Option.isSome _).symm.trans
      (trackLoop_map_isSome f pk a H0 h B q [] [] none))
  have h2 := (congrArg (fun ν : PMF Bool => (ν true).toReal)
    (ProbComp.eval_map pUnq _).symm).trans_le
    (trackLoop_unqueried_le (fun p i x => f p i x) (fun p i x => (f p i).symm x)
      pk a H0 h B q [] [] none)
  have h3 := congrArg (fun ν : PMF Bool => (ν true).toReal)
    ((ProbComp.eval_map pAll _).symm.trans
      (trackLoop_allQueried_eq (fun p i x => f p i x) (fun p i x => (f p i).symm x)
        pk a H0 h B q [] [] none))
  linarith

private theorem goodSalt_omuf_le [Fintype Salt] [DecidableEq Salt]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G] {P q T : ℕ}
    (f : PK → Info → (G ≃+ G)) (O : BitFixingOracle (SaltedPBSDomain Salt Info M) G P)
    {B : SaltedPBSOnline PK Salt Info M G State} (hB : ∀ c, (B c).IsQueryBounded T)
    (pk : PK) (a : Salt) (ha : a ∉ O.fixed.image SaltedPBSDomain.salt) :
    ∑ H : SaltedPBSDomain Salt Info M → G, (O.toPMF H).toReal *
        Pr[(saltedPbsOmufLoop f pk a B q [] none).run fun x => pure (H x)] ≤
      1 / (Fintype.card G : ℝ) +
        ∑ H0 : SaltedPBSDomain Salt Info M → G, (O.toPMF H0).toReal *
          ∑ y : Fin ((q + 1) * T) → G, (uniformOracle (Fin ((q + 1) * T)) G y).toReal *
            Pr[saltedPbsOmInvLoop (fun p i x => f p i x) (fun p i x => (f p i).symm x)
              pk a H0 y B q [] [] none] := by
  have hreparam := congrArg (fun ν : PMF Bool => (ν true).toReal)
    (O.toPMF_bind_bind_extend
      (e := fun p : Info × M => (⟨a, p.1, p.2⟩ : SaltedPBSDomain Salt Info M))
      (by
        rintro ⟨_, _⟩ ⟨_, _⟩ ⟨⟩
        rfl)
      (fun p hp => ha (Finset.mem_image.mpr ⟨⟨a, p.1, p.2⟩, hp, rfl⟩))
      fun H => ProbComp.eval ((saltedPbsOmufLoop f pk a B q [] none).run fun x => pure (H x))).symm
  simp_rw [extend_eq_plantSalt, Probability.PMF.bind_apply_toReal] at hreparam
  rw [hreparam, show 1 / (Fintype.card G : ℝ) = (∑ H0, (O.toPMF H0).toReal) *
      (1 / (Fintype.card G : ℝ)) by rw [Probability.PMF.sum_toReal, one_mul],
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun H0 _ => (mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
      (prob_plantSalt_le_unqueried_add_allQueried f pk a H0 h B) ENNReal.toReal_nonneg).trans
      (by
        simp_rw [mul_add, Finset.sum_add_distrib]
        exact add_le_add (expected_saltedPbsUnqueriedLoop_le _ _ pk a H0 q B)
          (expected_saltedPbsAllQueried_eq_omInvLoop _ _ pk a H0 hB).le))
    ENNReal.toReal_nonneg).trans_eq (mul_add _ _ _)

private theorem bfrom_saltedPbsOmuf_split [Fintype PK] [Nonempty PK]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G] {P q : ℕ}
    (f : PK → Info → (G ≃+ G)) (O : BitFixingOracle (SaltedPBSDomain Salt Info M) G P)
    (B : SaltedPBSOnline PK Salt Info M G State) :
    (Game.succProbability (bfromGame O (saltedPbsOmufExperiment f q) B) : ℝ) =
      (Fintype.card PK : ℝ)⁻¹ * ∑ pk : PK, (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ H : SaltedPBSDomain Salt Info M → G, (O.toPMF H).toReal *
          Pr[(saltedPbsOmufLoop f pk a B q [] none).run fun x => pure (H x)] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [saltedPbsOmufExperiment, run_bind, run_sample, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun pk _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H _ => by ring)

end Partition

/-! ### Main `BF-ROM` Tag-Isolated OMUF and KOA Reductions -/

/-- **Tight `BF-ROM` Tag-Isolated One-More Unforgeability Reduction.** Against any `P`-bit-fixing
oracle `O` on `SaltedPBSDomain Salt Info M -> G` and any tag-indexed homomorphic trapdoor
permutation family `f : PK -> Info -> (G ~+ G)`, every adaptive `q`-blind-signing-query adversary
`B` making at most `T` random-oracle queries per round wins tag-isolated OMUF with probability at
most `P / |Salt| + 1 / |G| + Pr[saltedPbsOmInvGame]` (factor `1`, zero guessing loss). Handles
`P = 0`, `q = 0`, and `T = 0` cleanly. -/
public theorem bfrom_saltedPbsOmuf_le {PK Salt Info M G State : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {P q T : ℕ} (f : PK → Info → (G ≃+ G))
    (O : BitFixingOracle (SaltedPBSDomain Salt Info M) G P)
    (B : SaltedPBSOnline PK Salt Info M G State)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedPbsOmufExperiment f q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        1 / (Fintype.card G : ℝ) +
        (Game.succProbability (saltedPbsOmInvGame (fun p i x => f p i x)
          (fun p i x => (f p i).symm x) q T O B) : ℝ) := by
  let badSalts : Finset Salt := O.fixed.image SaltedPBSDomain.salt
  let simTerm (pk : PK) (a : Salt) : ℝ :=
    ∑ H0, (O.toPMF H0).toReal * ∑ y : Fin ((q + 1) * T) → G,
      (uniformOracle (Fin ((q + 1) * T)) G y).toReal * Pr[saltedPbsOmInvLoop
        (fun p i x => f p i x) (fun p i x => (f p i).symm x) pk a H0 y B q [] [] none]
  have hterm (pk : PK) (a : Salt) :
      (∑ H, (O.toPMF H).toReal *
          Pr[(saltedPbsOmufLoop f pk a B q [] none).run fun x => pure (H x)]) ≤
        (if a ∈ badSalts then (1 : ℝ) else 0) + 1 / (Fintype.card G : ℝ) + simTerm pk a := by
    by_cases ha : a ∈ badSalts
    · rw [ite_eq_left ha]
      have hle1 : (∑ H, (O.toPMF H).toReal *
          Pr[(saltedPbsOmufLoop f pk a B q [] none).run fun x => pure (H x)]) ≤ 1 :=
        (Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
          (Probability.PMF.toReal_apply_le_one _ _)).trans_eq (Probability.PMF.sum_toReal _)
      have hnn : 0 ≤ 1 / (Fintype.card G : ℝ) + simTerm pk a := add_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      linarith
    · rw [ite_eq_right ha, zero_add]
      exact goodSalt_omuf_le f O hB pk a ha
  have hbad_le : (badSalts.card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (Finset.card_image_le (f := SaltedPBSDomain.salt)).trans O.card_le
  have hS_ne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
  have hPK_ne : (Fintype.card PK : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := PK)
  have hinv_eq : (Game.succProbability (saltedPbsOmInvGame (fun p i x => f p i x)
      (fun p i x => (f p i).symm x) q T O B) : ℝ) =
      (Fintype.card PK : ℝ)⁻¹ * ∑ pk, (Fintype.card Salt : ℝ)⁻¹ * ∑ a, simTerm pk a := by
    simp only [Game.coe_succProbability, saltedPbsOmInvGame, Probability.PMF.bind_apply_toReal,
      Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
    rfl
  rw [bfrom_saltedPbsOmuf_split, hinv_eq]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun pk _ =>
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm pk a) (by positivity)).trans_eq
      (by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_add, mul_add, inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ hS_ne, one_mul]))
    (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
    ← mul_assoc, inv_mul_cancel₀ hPK_ne, one_mul]
  gcongr

/-- **Tight `BF-ROM` Key-Only (`KOA`) Reduction.** Specializes `bfrom_saltedPbsOmuf_le` to `q = 0`
using the forward-only target-inversion game `saltedPbsZeroSignInvGame`. -/
public theorem bfrom_saltedPbsKoa_le {PK Salt Info M G : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {P T : ℕ} (f : PK → Info → (G ≃+ G))
    (O : BitFixingOracle (SaltedPBSDomain Salt Info M) G P)
    (B : SaltedPBSKoaOnline PK Salt Info M G)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedPbsKoaExperiment f) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        1 / (Fintype.card G : ℝ) +
        (Game.succProbability (saltedPbsZeroSignInvGame (fun p i x => f p i x) T O B) : ℝ) := by
  let B' : SaltedPBSOnline PK Salt Info M G Unit :=
    fun c => B (c.pk, c.salt) >>= fun out => pure (.forge out.info [⟨out.msg, out.sig⟩])
  have heq : saltedPbsKoaExperiment f B = saltedPbsOmufExperiment f 0 B' := by
    unfold saltedPbsKoaExperiment saltedPbsOmufExperiment
    refine congrArg (_ >>= ·) (funext fun pk => congrArg (_ >>= ·) (funext fun a => ?_))
    rw [saltedPbsOmufLoop]
    simp only [B', bind_assoc, pure_bind]
    refine congrArg (_ >>= ·) (funext fun out => ?_)
    simp [saltedPbsVerifyItems]
  have hB' : ∀ c, (B' c).IsQueryBounded T := fun c =>
    ((hB (c.pk, c.salt)).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
  have hmain := bfrom_saltedPbsOmuf_le (q := 0) f O B' hB'
  have hinv_eq : saltedPbsOmInvGame (fun p i x => f p i x) (fun p i x => (f p i).symm x) 0 T O B' =
      saltedPbsZeroSignInvGame (fun p i x => f p i x) T O B := by
    unfold saltedPbsZeroSignInvGame saltedPbsOmInvGame
    refine congrArg (PMF.bind _) (funext fun pk => congrArg (PMF.bind _) (funext fun a =>
      congrArg (PMF.bind _) (funext fun H0 => congrArg (PMF.bind _) (funext fun y => ?_))))
    rw [saltedPbsOmInvLoop, saltedPbsOmInvLoop]
  rw [bfromGame_eq, ← heq, ← bfromGame_eq, hinv_eq] at hmain
  exact hmain

end Cslib.Crypto.AIROM.SaltedPartBlindSig
