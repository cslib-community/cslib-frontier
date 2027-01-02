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
  · exact (Function.extend_apply' _ _ _ fun ⟨_, hq⟩ => by
      cases hq
      exact ha rfl).trans (by simp [plantSalt, ha])

private theorem eval_trackOracle_fst {α : Type} [DecidableEq Salt] [DecidableEq Info]
    [DecidableEq M] (a : Salt) (H0 : SaltedPBSDomain Salt Info M → G) (h : Info × M → G)
    (p : ProbOracleComp (fun _ : SaltedPBSDomain Salt Info M => G) α) (roList : List (Info × M)) :
    (ProbComp.eval ((ProbOracleComp.runState p (saltedPbsTrackOracle a H0 h)).run roList)).map
      Prod.fst = ProbComp.eval (p.run fun q => pure (plantSalt a H0 h q)) := by
  have hmap := runWith_map_state
    (fun q s => ProbComp.eval (saltedPbsTrackOracle a H0 h q s))
    (fun q (_ : Unit) => ProbComp.eval (StateT.lift (pure (plantSalt a H0 h q)) ()))
    (fun _ => ()) (fun q s => by
      dsimp only [saltedPbsTrackOracle, plantSalt, StateT.lift, pure, StateT.pure]
      by_cases ha : q.salt = a
      · by_cases hm : (q.info, q.msg) ∈ s
        · simp [ha, hm, ProbComp.eval_pure, PMF.pure_map]
        · simp [ha, hm, ProbComp.eval_pure, PMF.pure_map]
      · simp [ha, ProbComp.eval_pure, PMF.pure_map]) p roList
  rw [eval_runState, ← show Prod.fst ∘ (fun z : α × List (Info × M) => (z.1, ())) = Prod.fst
    from rfl, ← PMF.map_comp, hmap, ← eval_runState, runState_lift, ProbComp.eval_map,
    PMF.map_comp]
  exact PMF.map_id _

private theorem omufLoop_plantSalt_le [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info]
    [DecidableEq M] [DecidableEq G]
    (f : PK → Info → (G ≃+ G)) (pk : PK) (a : Salt)
    (H0 : SaltedPBSDomain Salt Info M → G) (h : Info × M → G)
    (B : SaltedPBSOnline PK Salt Info M G State) :
    ∀ (rem : ℕ) (signedTags : List Info) (roList : List (Info × M)) (st : Option (State × G)),
      ProbComp.eval ((saltedPbsOmufLoop f pk a B rem signedTags st).run
          fun x => pure (plantSalt a H0 h x)) true ≤
        ProbComp.eval (saltedPbsUnqueriedLoop (fun p i x => f p i x) (fun p i x => (f p i).symm x)
            pk a H0 h B rem roList st) true +
          ProbComp.eval (saltedPbsAllQueriedLoop (fun p i x => f p i x)
            (fun p i x => (f p i).symm x) pk a H0 h B rem signedTags roList st) true
  | rem, signedTags, roList, st => by
    rw [saltedPbsOmufLoop, run_bind, ProbComp.eval_bind, ← eval_trackOracle_fst a H0 h _ roList,
      PMF.bind_map, saltedPbsUnqueriedLoop, saltedPbsAllQueriedLoop,
      ProbComp.eval_bind, ProbComp.eval_bind, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply,
      ← tsum_add]
    refine tsum_le_tsum fun ⟨resp, roList'⟩ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    cases resp with
    | forge info items =>
      dsimp only [Function.comp_def]
      by_cases hpre : items.length = signedTags.count info + 1 ∧
          (items.map SaltedPBSForgeItem.msg).Nodup
      · rw [ite_eq_left hpre, run_saltedPbsVerifyItems, ProbComp.eval_pure]
        simp only [plantSalt, ↓reduceIte]
        by_cases hall : items.all (fun ⟨m, sig⟩ =>
            saltedPbsSigMatches (fun p i x => f p i x) pk a info (h (info, m)) sig) = true
        · rw [hall]
          cases hfind : items.find? (fun item => decide ((info, item.msg) ∉ roList')) with
          | none =>
            have hchk : saltedPbsAllQueriedCheck (fun p i x => f p i x) pk a h signedTags roList'
                info items = true := by
              simp only [saltedPbsAllQueriedCheck, Bool.and_eq_true, decide_eq_true_eq,
                List.all_eq_true]
              exact ⟨hpre, fun ⟨m, sig⟩ hi =>
                ⟨by simpa using List.find?_eq_none.mp hfind ⟨m, sig⟩ hi,
                  List.all_eq_true.mp hall ⟨m, sig⟩ hi⟩⟩
            simp [hchk, ProbComp.eval_pure]
          | some item =>
            rcases item with ⟨m, sig⟩
            have hok : sig.salt = a ∧ sig.info = info ∧ f pk info sig.elem = h (info, m) := by
              simpa [saltedPbsSigMatches] using
                List.all_eq_true.mp hall ⟨m, sig⟩ (List.mem_of_find?_eq_some hfind)
            obtain ⟨_, _, helem⟩ := hok
            simp [helem, ProbComp.eval_pure]
        · simp [Bool.eq_false_iff.mpr hall, ProbComp.eval_pure]
      · simp [hpre, run_pure, ProbComp.eval_pure]
    | sign info blinded st' =>
      cases rem with
      | zero => simp [run_pure, ProbComp.eval_pure]
      | succ rem' =>
        exact omufLoop_plantSalt_le f pk a H0 h B rem' (info :: signedTags) roList'
          (some (st', (f pk info).symm blinded))

private theorem goodSalt_omuf_le [Fintype Salt] [DecidableEq Salt]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G] {P q T : ℕ}
    (f : PK → Info → (G ≃+ G)) (O : BitFixingOracle (SaltedPBSDomain Salt Info M) G P)
    {B : SaltedPBSOnline PK Salt Info M G State} (hB : ∀ c, (B c).IsQueryBounded T)
    (pk : PK) (a : Salt) (ha : a ∉ Finset.image SaltedPBSDomain.salt O.fixed) :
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
      (fun ⟨_, _⟩ ⟨_, _⟩ hq => by
        cases hq
        rfl)
      (fun p hp => ha (Finset.mem_image.mpr ⟨⟨a, p.1, p.2⟩, hp, rfl⟩))
      fun H => ProbComp.eval ((saltedPbsOmufLoop f pk a B q [] none).run fun x => pure (H x))).symm
  simp_rw [extend_eq_plantSalt, Probability.PMF.bind_apply_toReal] at hreparam
  rw [hreparam, show 1 / (Fintype.card G : ℝ) = (∑ H0, (O.toPMF H0).toReal) *
      (1 / (Fintype.card G : ℝ)) by rw [Probability.PMF.sum_toReal, one_mul],
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun H0 _ => (mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
      (by have hle := omufLoop_plantSalt_le f pk a H0 h B q [] [] none
          ennreal_to_real using hle) ENNReal.toReal_nonneg).trans (by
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
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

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
  let badSalts : Finset Salt := Finset.image SaltedPBSDomain.salt O.fixed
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
        (Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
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
