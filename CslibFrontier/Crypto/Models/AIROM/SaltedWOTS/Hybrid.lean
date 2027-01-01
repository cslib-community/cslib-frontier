/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.EventB
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hybrid Assembly for the `(P, T)`-`BF-ROM` Salted WOTS Bound

Assembles the chain-planting coupling (`ChainPlant`), round-1/round-2 and below-cut bounds
(`BelowCut`), and Event-B target-watcher bound (`EventB`) into modular public intermediate lemmas
and the unified `bfrom_saltedWotsAux_le` bound.
-/

namespace Cslib.Crypto.AIROM.SaltedWOTS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-- Winning predicate for the EUF-1-CMA experiment given oracle `H`, salt `a`, public key `pk`,
optional signed message `om0`, and adversary response `resp`. -/
@[expose] public def wotsWin {Salt X Msg State : Type} {L w : ℕ}
    [DecidableEq X] [DecidableEq Msg]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w) (H : WotsDom Salt X L w → X)
    (a : Salt) (pk : Fin L → X) (om₀ : Option Msg) (resp : WotsQuery Msg X State L) : Bool :=
  match resp with
  | .sign _ _ => false
  | .forge m sig =>
    match om₀ with
    | none => if requireSign then false else wotsVerify enc H a pk m sig
    | some m₀ => decide (m ≠ m₀) && wotsVerify enc H a pk m sig

/-- Two-round experiment evaluation against oracle `H`, salt `a`, and chain table `y`. -/
@[expose] public noncomputable def wotsRunReal {Salt X Msg State : Type} {L w : ℕ}
    [DecidableEq X] [DecidableEq Msg] [Nonempty X]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L))
    (a : Salt) (H : WotsDom Salt X L w → X) (y : Fin L × Fin w → X) : ℝ :=
  Pr[ProbOracleComp.run (B ⟨a, tablePk y, none⟩) (fun q => pure (H q)) >>= fun resp =>
    match resp with
    | .forge _ _ => pure (wotsWin requireSign enc H a (tablePk y) none resp)
    | .sign m₀ st' =>
      ProbOracleComp.run (B ⟨a, tablePk y, some (st', fun i => y (i, enc m₀ i))⟩)
        (fun q => pure (H q)) >>= fun resp₂ =>
          pure (wotsWin requireSign enc H a (tablePk y) (some m₀) resp₂)]

private theorem prob_bind_eq_tsum {α : Type} (p : ProbComp α) (f : α → ProbComp Bool) :
    Pr[p >>= f] = ∑' v : α, (ProbComp.eval p v).toReal * Pr[f v] := by
  have hne (v : α) : ProbComp.eval p v * ProbComp.eval (f v) true ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [ProbComp.eval_bind, PMF.bind_apply, ENNReal.tsum_toReal_eq hne]
  exact tsum_congr fun _ => ENNReal.toReal_mul

private theorem prob_and_sub_le {α : Type} (p : ProbComp α) (f g : α → Bool) :
    Pr[p >>= fun v => pure (f v)] - Pr[p >>= fun v => pure (g v)] ≤
      Pr[p >>= fun v => pure (f v && !g v)] := by
  have hsum_bd (h : α → Bool) :
      Summable fun v => (ProbComp.eval p v).toReal * if h v = true then (1 : ℝ) else 0 :=
    Summable.of_norm_bounded (Probability.PMF.summable_toReal (ProbComp.eval p)) fun v => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      cases h v with
      | false => simp
      | true => simp
  rw [prob_bind_eq_tsum, prob_bind_eq_tsum, prob_bind_eq_tsum]
  have hpure (b : Bool) : Pr[(pure b : ProbComp Bool)] = if b = true then (1 : ℝ) else 0 := by
    cases b with
    | false => simp [ProbComp.eval_pure]
    | true => simp [ProbComp.eval_pure]
  simp_rw [hpure]
  have hsub (v : α) : (if f v = true then (1 : ℝ) else 0) - (if g v = true then 1 else 0) ≤
      if (f v && !g v) = true then 1 else 0 := by
    cases f v with
    | false =>
      cases g v with
      | false => norm_num
      | true => norm_num
    | true =>
      cases g v with
      | false => norm_num
      | true => norm_num
  refine (Summable.tsum_sub (hsum_bd f) (hsum_bd g)).symm.trans_le ?_
  rw [show (∑' v, ((ProbComp.eval p v).toReal * (if f v = true then 1 else 0) -
        (ProbComp.eval p v).toReal * (if g v = true then 1 else 0))) =
      ∑' v, (ProbComp.eval p v).toReal *
        ((if f v = true then 1 else 0) - (if g v = true then 1 else 0)) from
    tsum_congr fun v => (mul_sub _ _ _).symm]
  have hsum_fg : Summable fun v => (ProbComp.eval p v).toReal *
      ((if f v = true then (1 : ℝ) else 0) - (if g v = true then 1 else 0)) :=
    ((hsum_bd f).sub (hsum_bd g)).congr fun v => (mul_sub _ _ _).symm
  exact hsum_fg.tsum_le_tsum
    (fun v => mul_le_mul_of_nonneg_left (hsub v) ENNReal.toReal_nonneg)
    (hsum_bd fun v => f v && !g v)

private theorem bfrom_saltedWots_win_sub_hitA_le {Salt X Msg State : Type} {L w : ℕ}
    [DecidableEq Salt] [DecidableEq X] [DecidableEq Msg]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w)
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i)
    (hdom : requireSign = false → ∀ m : Msg, ∃ i : Fin L, (enc m i).val + 1 < w)
    (H₀ : WotsDom Salt X L w → X) (a : Salt) (k : Fin L × Fin w → X) (pk : Fin L → X)
    (hpk : ∀ i : Fin L, ∀ hw : 0 < w, pk i = k (i, ⟨w - 1, by omega⟩))
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L)) :
    let runR2 (resp : WotsQuery Msg X State L) : ProbComp Bool :=
      match resp with
      | .forge _ _ => pure (wotsWin requireSign enc (plantAll H₀ a k) a pk none resp)
      | .sign m₀ st' =>
        ProbOracleComp.run (B ⟨a, pk, some (st', fun i => k (i, enc m₀ i))⟩)
          (fun q => pure (plantCut H₀ a k (fun i => (enc m₀ i).val) q)) >>=
          fun resp₂ => pure (wotsWin requireSign enc (plantAll H₀ a k) a pk (some m₀) resp₂)
    let hitR2 (resp : WotsQuery Msg X State L) : ProbComp Bool :=
      match resp with
      | .forge m sig =>
        pure (if requireSign then false else hitBelowCut enc H₀ a k (fun _ => w - 1) m sig)
      | .sign m₀ st' =>
        ProbOracleComp.run (B ⟨a, pk, some (st', fun i => k (i, enc m₀ i))⟩)
          (fun q => pure (plantCut H₀ a k (fun i => (enc m₀ i).val) q)) >>=
          fun resp₂ => pure (match resp₂ with
            | .sign _ _ => false
            | .forge m sig => hitBelowCut enc H₀ a k (fun i => (enc m₀ i).val) m sig)
    Pr[ProbOracleComp.run (B ⟨a, pk, none⟩) (fun q => pure (H₀ q)) >>= runR2] -
      Pr[ProbOracleComp.run (B ⟨a, pk, none⟩) (fun q => pure (H₀ q)) >>= hitR2] ≤
      Pr[ProbOracleComp.run (hybridWatchProg requireSign enc a k pk B) fun q => pure (H₀ q)] := by
  intro runR2 hitR2
  refine le_trans ?_ (hybrid_win_sub_hitA_le_watch requireSign enc hinc hdom H₀ a k pk hpk B)
  let p := ProbOracleComp.run (B ⟨a, pk, none⟩) (fun q => pure (H₀ q))
  have hsb (f : WotsQuery Msg X State L → ProbComp Bool) :
      Summable fun r => (ProbComp.eval p r).toReal * Pr[f r] :=
    Summable.of_norm_bounded (Probability.PMF.summable_toReal (ProbComp.eval p)) fun r => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Probability.PMF.toReal_apply_le_one _ _)
  rw [prob_bind_eq_tsum, prob_bind_eq_tsum, prob_bind_eq_tsum,
    ← Summable.tsum_sub (hsb runR2) (hsb hitR2)]
  refine ((hsb runR2).sub (hsb hitR2)).tsum_le_tsum (fun resp => ?_) (hsb _)
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  cases resp with
  | forge m sig =>
    exact prob_and_sub_le (pure ())
      (fun _ => wotsWin requireSign enc (plantAll H₀ a k) a pk none (.forge m sig))
      (fun _ => if requireSign then false else hitBelowCut enc H₀ a k (fun _ => w - 1) m sig)
  | sign m₀ st' =>
    refine (prob_and_sub_le _
      (fun (resp₂ : WotsQuery Msg X State L) =>
        wotsWin requireSign enc (plantAll H₀ a k) a pk (some m₀) resp₂)
      (fun (resp₂ : WotsQuery Msg X State L) => match resp₂ with
        | .sign _ _ => false
        | .forge m sig => hitBelowCut enc H₀ a k (fun i => (enc m₀ i).val) m sig)).trans_eq ?_
    dsimp only
    exact congrArg (fun g => Pr[_ >>= g]) (funext fun resp₂ => by
      cases resp₂ with
      | sign _ _ => simp [wotsWin]
      | forge _ _ => simp [wotsWin])

/-- Exact expansion of the `BF-ROM` EUF-1-CMA experiment into an expectation over salt `a`,
oracle `H`, and secret key `sk` (whenever `not (w = 0 and 0 < L)`). -/
public theorem bfrom_wots1CmaExpAux_eq_avg {Salt X Msg State : Type} {L w P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq Msg]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w) (hwL : ¬ (w = 0 ∧ 0 < L))
    (O : BitFixingOracle (WotsDom Salt X L w) X P)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L)) :
    (Game.succProbability (bfromGame O (wots1CmaExpAux requireSign enc) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
        ∑ sk, (uniformOracle (Fin L) X sk).toReal *
          wotsRunReal requireSign enc B a H
            (fun p : Fin L × Fin w => wotsChain H a p.1 0 p.2.val (sk p.1)) := by
  have hpk_real (H : WotsDom Salt X L w → X) (a : Salt) (sk : Fin L → X) :
      wotsPk H a sk = tablePk (fun p : Fin L × Fin w => wotsChain H a p.1 0 p.2.val (sk p.1)) :=
    funext fun i => by
      by_cases h0 : 0 < w
      · simp [tablePk, wotsPk, h0]
      · exact absurd ⟨by omega, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ hwL
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  have hswap (H : WotsDom Salt X L w → X) :
      Pr[ProbOracleComp.run (wots1CmaExpAux requireSign enc B) fun q => pure (H q)] =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ sk, (uniformOracle (Fin L) X sk).toReal *
          wotsRunReal requireSign enc B a H
            (fun p : Fin L × Fin w => wotsChain H a p.1 0 p.2.val (sk p.1)) := by
    simp only [wots1CmaExpAux, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
      div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun sk _ => ?_
    simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal]
    congr 1
    let y : Fin L × Fin w → X := fun p => wotsChain H a p.1 0 p.2.val (sk p.1)
    simp only [run_wotsPkM, wotsRunReal, hpk_real]
    rw [Finset.sum_eq_single (tablePk y)
      (fun x _ hx => by simp [ProbComp.eval_pure, PMF.pure_apply, show x ≠ tablePk y from hx, y])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [ProbComp.eval_pure, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul, y]
    refine congrArg (fun g =>
      Pr[ProbOracleComp.run (B ⟨a, tablePk y, none⟩) (fun q => pure (H q)) >>= g])
      (funext fun resp => ?_)
    cases resp with
    | forge _ _ =>
      cases requireSign with
      | false => simp [wotsWin]
      | true => simp [wotsWin]
    | sign _ _ =>
      simp only [run_wotsSignM, pure_bind, run_bind]
      congr 1
      funext resp₂
      cases resp₂ with
      | sign _ _ => simp [wotsWin]
      | forge _ _ => simp [wotsWin]
  simp_rw [hswap, mul_left_comm _ ((Fintype.card Salt : ℝ)⁻¹)]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- For fixed base oracle `H0` and salt `a`, combines round-1/round-2 hops, Event A, and Event B
dominance over a uniform chain table `k`. -/
public theorem hybrid_planted_win_le {Salt X Msg State : Type} {L w T : ℕ}
    [Fintype X] [Nonempty X] [DecidableEq Salt] [DecidableEq X] [DecidableEq Msg]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w)
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i)
    (hdom : requireSign = false → ∀ m : Msg, ∃ i : Fin L, (enc m i).val + 1 < w)
    (H₀ : WotsDom Salt X L w → X) (a : Salt)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∑ k, (uniformOracle (Fin L × Fin w) X k).toReal *
      wotsRunReal requireSign enc B a (plantAll H₀ a k) k ≤
      2 * (T : ℝ) / (Fintype.card X : ℝ) + ((L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) +
      ∑ k, (uniformOracle (Fin L × Fin w) X k).toReal *
        Pr[ProbOracleComp.run (hybridWatchProg requireSign enc a k (tablePk k) B)
          fun q => pure (H₀ q)] := by
  let runR2 (useAll : Bool) (k : Fin L × Fin w → X) (pk : Fin L → X)
      (resp : WotsQuery Msg X State L) : ProbComp Bool :=
    match resp with
    | .forge _ _ => pure (wotsWin requireSign enc (plantAll H₀ a k) a pk none resp)
    | .sign m₀ st' =>
      let O2 := if useAll then plantAll H₀ a k else plantCut H₀ a k (fun i => (enc m₀ i).val)
      ProbOracleComp.run (B ⟨a, pk, some (st', fun i => k (i, enc m₀ i))⟩)
        (fun q => pure (O2 q)) >>=
        fun resp₂ => pure (wotsWin requireSign enc (plantAll H₀ a k) a pk (some m₀) resp₂)
  let hitR2 (k : Fin L × Fin w → X) (pk : Fin L → X)
      (resp : WotsQuery Msg X State L) : ProbComp Bool :=
    match resp with
    | .forge m sig =>
      pure (if requireSign then false else hitBelowCut enc H₀ a k (fun _ => w - 1) m sig)
    | .sign m₀ st' =>
      ProbOracleComp.run (B ⟨a, pk, some (st', fun i => k (i, enc m₀ i))⟩)
        (fun q => pure (plantCut H₀ a k (fun i => (enc m₀ i).val) q)) >>=
        fun resp₂ => pure (match resp₂ with
          | .sign _ _ => false
          | .forge m sig => hitBelowCut enc H₀ a k (fun i => (enc m₀ i).val) m sig)
  let pAll (k : Fin L × Fin w → X) := ProbOracleComp.run (B ⟨a, tablePk k, none⟩)
    fun q => pure (plantAll H₀ a k q)
  let pH0 (k : Fin L × Fin w → X) := ProbOracleComp.run (B ⟨a, tablePk k, none⟩)
    fun q => pure (H₀ q)
  let wK (k : Fin L × Fin w → X) := (uniformOracle (Fin L × Fin w) X k).toReal
  have hh1 := hop1_round1_le H₀ a B hB (runR2 true)
  have hh2 := hop2_round2_le enc H₀ a B hB
    (fun k pk om₀ r => wotsWin requireSign enc (plantAll H₀ a k) a pk om₀ r)
  have hA := eventA_hitBelowCut_le requireSign enc H₀ a B
  have hBpt : ∑ k, wK k * (Pr[pH0 k >>= runR2 false k (tablePk k)] -
        Pr[pH0 k >>= hitR2 k (tablePk k)]) ≤
      ∑ k, wK k * Pr[ProbOracleComp.run (hybridWatchProg requireSign enc a k (tablePk k) B)
          fun q => pure (H₀ q)] :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (bfrom_saltedWots_win_sub_hitA_le requireSign enc hinc hdom H₀ a k (tablePk k)
        (fun i hw => by simp [tablePk, hw]) B) ENNReal.toReal_nonneg
  have htele : ∑ k, wK k * wotsRunReal requireSign enc B a (plantAll H₀ a k) k =
      (∑ k, wK k * (Pr[pAll k >>= runR2 true k (tablePk k)] -
          Pr[pH0 k >>= runR2 true k (tablePk k)])) +
      (∑ k, wK k * (Pr[pH0 k >>= runR2 true k (tablePk k)] -
          Pr[pH0 k >>= runR2 false k (tablePk k)])) +
      (∑ k, wK k * (Pr[pH0 k >>= runR2 false k (tablePk k)] -
          Pr[pH0 k >>= hitR2 k (tablePk k)])) +
      (∑ k, wK k * Pr[pH0 k >>= hitR2 k (tablePk k)]) := by
    simp_rw [← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
    have h1 : wotsRunReal requireSign enc B a (plantAll H₀ a k) k =
        Pr[pAll k >>= runR2 true k (tablePk k)] := by
      dsimp only [wotsRunReal, pAll, runR2]
      exact congrArg (fun g => Pr[ProbOracleComp.run _ _ >>= g])
        (funext fun r => match r with | .sign _ _ => rfl | .forge _ _ => rfl)
    linarith
  exact htele.trans_le ((add_le_add (add_le_add (add_le_add hh1 hh2) hBpt) hA).trans_eq (by ring))

/-- Averages `evalAgainstOracle_hybridWatchProg_le` over uniform chain tables `k`, separating the
`badVal O a k` event. -/
public theorem avg_hybridWatchProg_le {Salt X Msg State : Type} {L w P T : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [Nonempty X] [DecidableEq X]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w) (a : Salt)
    (O : BitFixingOracle (WotsDom Salt X L w) X P)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∑ k, (uniformOracle (Fin L × Fin w) X k).toReal * ∑ H₀, (O.toPMF H₀).toReal *
        Pr[ProbOracleComp.run (hybridWatchProg requireSign enc a k (tablePk k) B)
          fun q => pure (H₀ q)] ≤
      (∑ k, (uniformOracle (Fin L × Fin w) X k).toReal *
        (if badVal O a k then (1 : ℝ) else 0)) +
      ((2 * T + L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  calc _ ≤ ∑ k, (uniformOracle (Fin L × Fin w) X k).toReal *
            ((if badVal O a k then (1 : ℝ) else 0) +
              ((2 * T + L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ)) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases hbv : badVal O a k
          · rw [ite_eq_left hbv]
            have h1 : ∑ H₀, (O.toPMF H₀).toReal *
                Pr[ProbOracleComp.run (hybridWatchProg requireSign enc a k (tablePk k) B)
                  fun q => pure (H₀ q)] ≤ 1 :=
              (Finset.sum_le_sum fun H₀ _ => mul_le_mul_of_nonneg_left
                (Probability.PMF.toReal_apply_le_one _ _) ENNReal.toReal_nonneg).trans_eq
                (by simp [Probability.PMF.sum_toReal])
            linarith [show (0 : ℝ) ≤ ((2 * T + L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) by
              positivity]
          · rw [ite_eq_right hbv, zero_add]
            have h := evalAgainstOracle_hybridWatchProg_le requireSign enc a k (tablePk k) O
              hbv B hB
            rwa [evalAgainstOracle, Probability.PMF.bind_apply_toReal] at h
    _ = _ := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul,
            Probability.PMF.sum_toReal (uniformOracle _ X), one_mul]

/-- Per-salt `(P, T)`-`BF-ROM` bound combining chain-planting coupling, hybrid hops, Event A, and
Event B. -/
public theorem bfrom_saltedWots_fixed_salt_le {Salt X Msg State : Type} {L w P T : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq Msg]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w)
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i)
    (hdom : requireSign = false → ∀ m : Msg, ∃ i : Fin L, (enc m i).val + 1 < w)
    (O : BitFixingOracle (WotsDom Salt X L w) X P) (a : Salt)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∑ H, (O.toPMF H).toReal * ∑ sk, (uniformOracle (Fin L) X sk).toReal *
      wotsRunReal requireSign enc B a H
        (fun p : Fin L × Fin w => wotsChain H a p.1 0 p.2.val (sk p.1)) ≤
      (∑ k, (uniformOracle (Fin L × Fin w) X k).toReal *
          (if badFix O a k then (1 : ℝ) else 0)) +
        (∑ k, (uniformOracle (Fin L × Fin w) X k).toReal *
          (if badVal O a k then (1 : ℝ) else 0)) +
        ((4 * T + 2 * (L * (w - 1)) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  refine (plantAll_coupling_le O a (wotsRunReal requireSign enc B a)
    (fun _ _ => by
      dsimp only [wotsRunReal]
      exact ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)).trans ?_
  have hsplit_bf :
      ∑ H₀, (O.toPMF H₀).toReal * ∑ k, (uniformOracle (Fin L × Fin w) X k).toReal *
        (wotsRunReal requireSign enc B a (plantAll H₀ a k) k +
          if badFix O a k then (1 : ℝ) else 0) =
      (∑ H₀, (O.toPMF H₀).toReal * ∑ k, (uniformOracle (Fin L × Fin w) X k).toReal *
          wotsRunReal requireSign enc B a (plantAll H₀ a k) k) +
        ∑ k, (uniformOracle (Fin L × Fin w) X k).toReal *
          (if badFix O a k then (1 : ℝ) else 0) := by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul]
  rw [hsplit_bf]
  have hsum_w :
      ∑ H₀, (O.toPMF H₀).toReal * ∑ k, (uniformOracle (Fin L × Fin w) X k).toReal *
          wotsRunReal requireSign enc B a (plantAll H₀ a k) k ≤
        2 * (T : ℝ) / (Fintype.card X : ℝ) + ((L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) +
        ∑ k, (uniformOracle (Fin L × Fin w) X k).toReal * ∑ H₀, (O.toPMF H₀).toReal *
          Pr[ProbOracleComp.run (hybridWatchProg requireSign enc a k (tablePk k) B)
            fun q => pure (H₀ q)] := by
    calc _ ≤ ∑ H₀, (O.toPMF H₀).toReal *
              (2 * (T : ℝ) / (Fintype.card X : ℝ) +
                ((L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) +
                ∑ k, (uniformOracle (Fin L × Fin w) X k).toReal *
                  Pr[ProbOracleComp.run (hybridWatchProg requireSign enc a k (tablePk k) B)
                    fun q => pure (H₀ q)]) :=
            Finset.sum_le_sum fun H₀ _ => mul_le_mul_of_nonneg_left
              (hybrid_planted_win_le requireSign enc hinc hdom H₀ a B hB) ENNReal.toReal_nonneg
      _ = _ := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
              ← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul, one_mul]
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hwatch_avg := avg_hybridWatchProg_le requireSign enc a O B hB
  have hnum : 2 * (T : ℝ) / (Fintype.card X : ℝ) +
      ((L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) +
      ((2 * T + L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) =
      ((4 * T + 2 * (L * (w - 1)) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
    push_cast
    ring
  linarith

/-- Unified unconditional `(P, T)`-`BF-ROM` EUF-1-CMA bound for `wots1CmaExpAux`. -/
public theorem bfrom_saltedWotsAux_le {Salt X Msg State : Type} {L w P T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq Msg]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w)
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i)
    (hdom : requireSign = false → ∀ m : Msg, ∃ i : Fin L, (enc m i).val + 1 < w)
    (O : BitFixingOracle (WotsDom Salt X L w) X P)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (wots1CmaExpAux requireSign enc) B) : ℝ) ≤
      2 * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
        ((4 * T + 2 * (L * (w - 1)) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  by_cases hwL : w = 0 ∧ 0 < L
  · exfalso
    obtain ⟨q, _⟩ := (ProbComp.eval (ProbOracleComp.run
      (B ⟨Classical.arbitrary Salt, fun _ => Classical.arbitrary X, none⟩)
      fun _ => pure (Classical.arbitrary X))).support_nonempty
    cases q with
    | sign m _ => exact absurd (enc m ⟨0, hwL.2⟩).isLt (by simp [hwL.1])
    | forge m _ => exact absurd (enc m ⟨0, hwL.2⟩).isLt (by simp [hwL.1])
  rw [bfrom_wots1CmaExpAux_eq_avg requireSign enc hwL O B]
  have hSalt_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have havg_fix := avg_badFix_le O
  have havg_val := avg_badVal_le O
  have h2p : 2 * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) =
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) := by ring
  calc _ ≤ (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
            ((∑ k, (uniformOracle (Fin L × Fin w) X k).toReal *
                (if badFix O a k then (1 : ℝ) else 0)) +
              (∑ k, (uniformOracle (Fin L × Fin w) X k).toReal *
                (if badVal O a k then (1 : ℝ) else 0)) +
              ((4 * T + 2 * (L * (w - 1)) : ℕ) : ℝ) / (Fintype.card X : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
            bfrom_saltedWots_fixed_salt_le requireSign enc hinc hdom O a B hB) (by positivity)
    _ = ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ k, (uniformOracle (Fin L × Fin w) X k).toReal *
            (if badFix O a k then 1 else 0)) +
          ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ k, (uniformOracle (Fin L × Fin w) X k).toReal *
            (if badVal O a k then 1 else 0)) +
          ((4 * T + 2 * (L * (w - 1)) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_add, inv_mul_cancel_left₀ hSalt_pos.ne']
    _ ≤ _ := by linarith

end Cslib.Crypto.AIROM.SaltedWOTS
