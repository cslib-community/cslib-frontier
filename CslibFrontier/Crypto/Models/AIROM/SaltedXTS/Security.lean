/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedXTS.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedXTS.Blind
import CslibFrontier.Crypto.Models.AIROM.SaltedXTS.Curry
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `BF-ROM` and `AI-ROM` Security Bounds for Salted Sector-Tweakable XTS Encryption

This module proves concrete `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` adaptive `q`-sector
`IND$-CPA` and left-vs-right `IND-CPA` bounds and asymptotic `Negligible` corollaries for the
distinct-tweak salted random-oracle sector-tweakable XTS scheme defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedXTS.Defs`.

The `BF-ROM` bounds follow from `CslibFrontier.Crypto.Models.AIROM.SaltedXTS.Blind`, giving zero
tweak-collision error and zero dependence on the sector length `L`. Lifting through the exact
currying reduction in `CslibFrontier.Crypto.Models.AIROM.SaltedXTS.Curry` yields `AI-ROM` and
asymptotic `Negligible` theorems requiring neither `hSalt` nor `PolynomiallyBounded L`.

## Main results

* `Cslib.Crypto.AIROM.SaltedXTS.bfrom_realRand_le`,
  `Cslib.Crypto.AIROM.SaltedXTS.bfrom_lr_le`: concrete `(P, T)`-`BF-ROM` bounds valid at all
  boundaries `P = 0, T = 0, q = 0, L = 0`.
* `Cslib.Crypto.AIROM.SaltedXTS.airom_realRand_le`,
  `Cslib.Crypto.AIROM.SaltedXTS.airom_realRand_le_sqrt`,
  `Cslib.Crypto.AIROM.SaltedXTS.airom_lr_le`,
  `Cslib.Crypto.AIROM.SaltedXTS.airom_lr_le_sqrt`: concrete `(S, T)`-`AI-ROM` bounds independent
  of `L`.
* `Cslib.Crypto.AIROM.SaltedXTS.negligible_airom_realRand`,
  `Cslib.Crypto.AIROM.SaltedXTS.negligible_airom_lr`: sharp `Filter.Eventually` asymptotic lifts
  without `hSalt` or `PolynomiallyBounded L`.
-/

namespace Cslib.Crypto.AIROM.SaltedXTS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Uncurried Loop Decoupling -/

section UncurriedHelpers

variable {Salt K Tweak Req State : Type} {L m : ℕ}

private theorem abs_realLoop_plant_sub_blind [DecidableEq Salt] [DecidableEq K] [DecidableEq Tweak]
    (sel : Req → XTSSector L m) (H : XTSDomain Salt K Tweak L → BitString m)
    (f : Tweak × Fin L → BitString m) (a : Salt) (k : K)
    (B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m)
        ((Tweak × Req × State) ⊕ Bool)) :
    ∀ (r : ℕ) (used : Finset Tweak) (st : Option (State × Option (XTSSector L m))),
      |Pr[(realLoop sel a k B r used st).run fun x => pure (plantOracle a k H f x)] -
        Pr[(blindSectorLoop sel (fun c => (B (a, c)).run fun x => pure (H x)) r used st).run
          fun tw => pure (fun i => f (tw, i))]| ≤
      Pr[hitLoop sel H (fun g tw i => g (tw, i)) a k f B r used st]
  | 0, used, st => by
    let c : (Tweak × Req × State) ⊕ Bool →
        ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m) Bool
      | .inr b => pure b
      | .inl _ => pure false
    have h0 : Pr[(blindSectorLoop sel (fun c => (B (a, c)).run fun x => pure (H x)) 0 used st).run
          fun tw => pure (fun i => f (tw, i))] =
        Pr[(B (a, st) >>= c).run fun x => pure (H x)] := by
      rw [blindSectorLoop, run_bind, run_sample, run_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => by cases resp <;> simp [c]))
    rw [realLoop, h0, hitLoop]
    exact abs_plant_step_le H f a k c c _ fun resp => by cases resp <;> simp [c]
  | r' + 1, used, st => by
    let nextC (p : Tweak × Req × State) :=
      if p.1 ∈ used then (used, some (p.2.2, none))
      else (insert p.1 used, some (p.2.2, some (fun i => sel p.2.1 i + f (p.1, i))))
    let c1 : (Tweak × Req × State) ⊕ Bool →
        ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m) Bool
      | .inr b => pure b
      | .inl (tw, req, st') =>
        if tw ∈ used then realLoop sel a k B r' used (some (st', none))
        else querySectorM a k tw >>= fun pad =>
          realLoop sel a k B r' (insert tw used) (some (st', some (fun i => sel req i + pad i)))
    let c2 : (Tweak × Req × State) ⊕ Bool →
        ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m) Bool
      | .inr b => pure b
      | .inl p => ProbOracleComp.sample <|
        (blindSectorLoop sel (fun c => (B (a, c)).run fun x => pure (H x)) r'
          (nextC p).1 (nextC p).2).run fun tw => pure (fun i => f (tw, i))
    have h0 : Pr[(blindSectorLoop sel (fun c => (B (a, c)).run fun x => pure (H x))
          (r' + 1) used st).run fun tw => pure (fun i => f (tw, i))] =
        Pr[(B (a, st) >>= c2).run fun x => pure (H x)] := by
      rw [blindSectorLoop, run_bind, run_sample, run_bind]
      refine congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => ?_))
      cases resp with
      | inr b => simp [c2]
      | inl p => by_cases hmem : p.1 ∈ used <;> simp [c2, nextC, hmem]
    rw [realLoop, h0, hitLoop]
    refine abs_plant_step_le H f a k c1 c2 _ fun resp => ?_
    cases resp with
    | inr b => simp [c1, c2]
    | inl p =>
      by_cases hmem : p.1 ∈ used
      · simpa [c1, c2, nextC, hmem] using
          abs_realLoop_plant_sub_blind sel H f a k B r' used (some (p.2.2, none))
      · simpa [c1, c2, nextC, hmem, run_bind, run_querySectorM, plantOracle] using
          abs_realLoop_plant_sub_blind sel H f a k B r' (insert p.1 used)
            (some (p.2.2, some (fun i => sel p.2.1 i + f (p.1, i))))

private theorem randLoop_run_eq_idealProb [DecidableEq Tweak]
    (H : XTSDomain Salt K Tweak L → BitString m) (a : Salt)
    (B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m)
        ((Tweak × Req × State) ⊕ Bool)) :
    ∀ (r : ℕ) (used : Finset Tweak) (st : Option (State × Option (XTSSector L m))),
      (randLoop a B r used st).run (fun x => pure (H x)) =
        idealSectorProbLoop (fun c => (B (a, c)).run fun x => pure (H x)) r used st
  | 0, _, st => by
    rw [randLoop, idealSectorProbLoop, run_bind]
    exact congrArg (_ >>= ·) (funext fun resp => by cases resp <;> simp)
  | r' + 1, used, st => by
    rw [randLoop, idealSectorProbLoop, run_bind]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | inr b => simp
    | inl p =>
      by_cases hmem : p.1 ∈ used
      · simp only [hmem, ↓reduceIte]
        exact randLoop_run_eq_idealProb H a B r' used _
      · simp only [hmem, ↓reduceIte, run_bind, run_sample]
        exact congrArg (_ >>= ·) (funext fun _ => randLoop_run_eq_idealProb H a B r' _ _)

private theorem bfrom_real_eq_avg [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype Tweak] [DecidableEq Tweak]
    {P q : ℕ} (O : BitFixingOracle (XTSDomain Salt K Tweak L) (BitString m) P)
    (sel : Req → XTSSector L m)
    (B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m)
        ((Tweak × Req × State) ⊕ Bool)) :
    Pr[bfromGame O (fun B' => do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let k ← ProbOracleComp.sample ($ᵗ K)
      realLoop sel a k B' q ∅ none) B] =
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
      ∑ H, (O.toPMF H).toReal *
        Pr[(realLoop sel a k B q ∅ none).run fun x => pure (H x)] := by
  simp_rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal, run_bind, run_sample,
    ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

private theorem bfrom_rand_eq_avg [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype Tweak] [DecidableEq Tweak]
    {P q : ℕ} (O : BitFixingOracle (XTSDomain Salt K Tweak L) (BitString m) P)
    (B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m)
        ((Tweak × Req × State) ⊕ Bool)) :
    Pr[bfromGame O (fun B' => do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      randLoop a B' q ∅ none) B] =
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ _k : K,
      ∑ H, (O.toPMF H).toReal *
        Pr[idealSectorProbLoop (fun c => (B (a, c)).run fun x => pure (H x)) q ∅ none] := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  simp_rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal, run_bind, run_sample,
    ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [randLoop_run_eq_idealProb H a B q ∅ none]
  have hK_ne : (Fintype.card K : ℝ) ≠ 0 := hK.ne'
  field_simp [hK_ne]

end UncurriedHelpers

/-! ### Public `BF-ROM` and `AI-ROM` Security Theorems -/

section MainBounds

variable {Salt K Tweak State : Type} {L m : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype Tweak] [DecidableEq Tweak]

/-- **BF-ROM Salted XTS `IND$-CPA` Bound.** Valid for all `P, q, T, L` (including `0`). -/
public theorem bfrom_realRand_le {P q T : ℕ}
    (O : BitFixingOracle (XTSDomain Salt K Tweak L) (BitString m) P)
    (B : XTSOnline Salt K Tweak State L m) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (realExp q) B) (bfromGame O (randExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  unfold realExp randExp
  rw [bfrom_real_eq_avg O id B, bfrom_rand_eq_avg O B,
    ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
  simpa only [add_zero] using bfrom_slice_avg_le O
    (fun a k H => Pr[(realLoop id a k B q ∅ none).run fun x => pure (H x)])
    (fun a H f => Pr[(blindSectorLoop id (fun c => (B (a, c)).run fun x => pure (H x))
      q ∅ none).run fun tw => pure (fun i => f (tw, i))])
    (fun a k H f => Pr[hitLoop id H (fun g tw i => g (tw, i)) a k f B q ∅ none])
    (fun a H => Pr[idealSectorProbLoop (fun c => (B (a, c)).run fun x => pure (H x)) q ∅ none])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun a k H f => abs_realLoop_plant_sub_blind id H f a k B q ∅ none)
    (fun a H f => sum_hitLoop_le id H (fun g tw i => g (tw, i)) a f hB q ∅ none)
    (err := 0) (fun a H => by
      rw [blindSector_avg_uncurried_eq_ideal id (fun c => (B (a, c)).run fun x => pure (H x)) q,
        sub_self, abs_zero])

/-- **BF-ROM Salted XTS Left-vs-Right `IND-CPA` Bound.** Valid for all `P, q, T, L`. -/
public theorem bfrom_lr_le {P q T : ℕ}
    (O : BitFixingOracle (XTSDomain Salt K Tweak L) (BitString m) P)
    (B : XTSLROnline Salt K Tweak State L m) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (lrExp q false) B) (bfromGame O (lrExp q true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        2 * (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  unfold lrExp
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [bfrom_real_eq_avg O Prod.fst B, bfrom_real_eq_avg O Prod.snd B,
    ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
  exact bfrom_slice_lr_avg_le O
    (fun a k H => Pr[(realLoop Prod.fst a k B q ∅ none).run fun x => pure (H x)])
    (fun a k H => Pr[(realLoop Prod.snd a k B q ∅ none).run fun x => pure (H x)])
    (fun a H f => Pr[(blindSectorLoop Prod.fst (fun c => (B (a, c)).run fun x => pure (H x))
      q ∅ none).run fun tw => pure (fun i => f (tw, i))])
    (fun a H f => Pr[(blindSectorLoop Prod.snd (fun c => (B (a, c)).run fun x => pure (H x))
      q ∅ none).run fun tw => pure (fun i => f (tw, i))])
    (fun a k H f => Pr[hitLoop Prod.fst H (fun g tw i => g (tw, i)) a k f B q ∅ none])
    (fun a k H f => Pr[hitLoop Prod.snd H (fun g tw i => g (tw, i)) a k f B q ∅ none])
    (fun a H => Pr[idealSectorProbLoop (fun c => (B (a, c)).run fun x => pure (H x)) q ∅ none])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun a k H f => abs_realLoop_plant_sub_blind Prod.fst H f a k B q ∅ none)
    (fun a k H f => abs_realLoop_plant_sub_blind Prod.snd H f a k B q ∅ none)
    (fun a H f => sum_hitLoop_le Prod.fst H (fun g tw i => g (tw, i)) a f hB q ∅ none)
    (fun a H f => sum_hitLoop_le Prod.snd H (fun g tw i => g (tw, i)) a f hB q ∅ none)
    (fun a H => blindSector_avg_uncurried_eq_ideal Prod.fst _ q)
    (fun a H => blindSector_avg_uncurried_eq_ideal Prod.snd _ q)

/-- **AI-ROM Salted XTS `IND$-CPA` Bound.** Independent of sector length `L`. -/
public theorem airom_realRand_le {S q T P : ℕ}
    (A : XTSAdversary Salt K Tweak State L m S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (realGame q A) (randGame q A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ)) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) := by
  rw [realGame]
  unfold realExp
  rw [airom_realGame_eq_curried id A, airom_randGame_eq_curried A]
  exact airom_to_bfrom_distinguish_exp_of_le (curriedRealExp id q) (curriedRandExp q)
    (fun _ hB => isQueryBounded_curriedRealExp id hB)
    (fun _ hB => isQueryBounded_curriedRandExp hB)
    (curryAdversary A) (isQueryBounded_curryAdversary hA) hP hslack
    fun O σ => bfrom_curriedRealRand_le O ((curryAdversary A).online σ)
      ((isQueryBounded_curryAdversary hA).online_bounded σ)

/-- **AI-ROM Salted XTS Left-vs-Right `IND-CPA` Bound.** Independent of sector length `L`. -/
public theorem airom_lr_le {S q T P : ℕ}
    (A : XTSLRAdversary Salt K Tweak State L m S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (lrGame q false A) (lrGame q true A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        2 * (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ)) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) := by
  rw [lrGame, lrGame]
  unfold lrExp
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [airom_realGame_eq_curried Prod.fst A, airom_realGame_eq_curried Prod.snd A]
  exact airom_to_bfrom_distinguish_exp_of_le (curriedRealExp Prod.fst q) (curriedRealExp Prod.snd q)
    (fun _ hB => isQueryBounded_curriedRealExp Prod.fst hB)
    (fun _ hB => isQueryBounded_curriedRealExp Prod.snd hB)
    (curryAdversary A) (isQueryBounded_curryAdversary hA) hP hslack
    fun O σ => bfrom_curriedLR_le O ((curryAdversary A).online σ)
      ((isQueryBounded_curryAdversary hA).online_bounded σ)

private theorem airom_sqrt_of_exp_le {S q T Scard Kcard : ℕ} {c slack adv : ℝ}
    (hScard : 0 < Scard) (hKcard : 0 < Kcard) (hslack : 0 < slack)
    (hbd : ∀ P : ℕ, 1 ≤ P →
      adv ≤ (P : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        c * (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack)) :
    let T_exp : ℝ := (((q + 1) * T + q : ℕ) : ℝ)
    let SK : ℝ := (Scard : ℝ) * (Kcard : ℝ)
    adv ≤ (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
      1 / SK + c * (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) + (2 : ℝ) ^ (-slack) := by
  intro T_exp SK
  set num : ℝ := ((S : ℝ) + slack) * T_exp
  set P : ℕ := max 1 (Nat.ceil (Real.sqrt (num * SK)))
  have hSK_pos : 0 < SK := by positivity
  have hnum_nn : 0 ≤ num := by positivity
  have h1 := hbd P (le_max_left _ _)
  have hlin : 1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * T_exp / (P : ℝ))) ≤
      Real.log 2 * num / (P : ℝ) := by
    have h := Real.add_one_le_exp (-(Real.log 2 * num / (P : ℝ)))
    have harg : Real.log 2 * ((S : ℝ) + slack) * T_exp / (P : ℝ) = Real.log 2 * num / (P : ℝ) := by
      dsimp only [num]
      ring
    linarith [harg ▸ h]
  have hP_ge : Real.sqrt (num * SK) ≤ (P : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hP_le : (P : ℝ) ≤ Real.sqrt (num * SK) + 1 := by
    rw [show (P : ℝ) = max (1 : ℝ) (Nat.ceil (Real.sqrt (num * SK)) : ℝ) by simp [P]]
    exact max_le (by linarith [Real.sqrt_nonneg (num * SK)])
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have hterm1 : (P : ℝ) / SK ≤ Real.sqrt (num / SK) + 1 / SK := by
    refine (div_le_div_of_nonneg_right hP_le hSK_pos.le).trans_eq ?_
    rw [add_div, Real.sqrt_div hnum_nn, Real.sqrt_mul hnum_nn]
    have hs : 0 < Real.sqrt SK := Real.sqrt_pos.mpr hSK_pos
    congr 1
    field_simp [hs.ne', hSK_pos.ne']
    rw [Real.sq_sqrt hSK_pos.le]
  have hterm2 : 2 * (Real.log 2 * num / (P : ℝ)) ≤ 2 * Real.log 2 * Real.sqrt (num / SK) := by
    have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    by_cases hnum0 : num = 0
    · simp [hnum0]
    · have hnum_pos : 0 < num := lt_of_le_of_ne hnum_nn (Ne.symm hnum0)
      have hdiv : num / (P : ℝ) ≤ Real.sqrt (num / SK) :=
        (div_le_div_of_nonneg_left hnum_nn (Real.sqrt_pos.mpr (mul_pos hnum_pos hSK_pos))
          hP_ge).trans_eq <| by
          rw [Real.sqrt_mul hnum_nn, Real.sqrt_div hnum_nn]
          have hs1 := Real.sqrt_pos.mpr hnum_pos
          have hs2 := Real.sqrt_pos.mpr hSK_pos
          field_simp [hs1.ne', hs2.ne']
          rw [Real.sq_sqrt hnum_pos.le]
      calc 2 * (Real.log 2 * num / (P : ℝ)) = 2 * Real.log 2 * (num / (P : ℝ)) := by ring
        _ ≤ 2 * Real.log 2 * Real.sqrt (num / SK) := by gcongr
  linarith

/-- **Balanced Square-Root `AI-ROM` Salted XTS `IND$-CPA` Bound.** Valid for all `S, q, T, L`. -/
public theorem airom_realRand_le_sqrt {S q T : ℕ}
    (A : XTSAdversary Salt K Tweak State L m S)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := (((q + 1) * T + q : ℕ) : ℝ)
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    (Game.advantage (realGame q A) (randGame q A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
        1 / SK + (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (2 : ℝ) ^ (-slack) := by
  simpa only [one_mul] using
    airom_sqrt_of_exp_le (c := 1) Fintype.card_pos Fintype.card_pos hslack fun P hP => by
      simpa only [one_mul] using airom_realRand_le (q := q) (P := P) A hA hP hslack

/-- **Balanced Square-Root `AI-ROM` Salted XTS `LR IND-CPA` Bound.** Valid for all `S, q, T, L`. -/
public theorem airom_lr_le_sqrt {S q T : ℕ}
    (A : XTSLRAdversary Salt K Tweak State L m S)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := (((q + 1) * T + q : ℕ) : ℝ)
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    (Game.advantage (lrGame q false A) (lrGame q true A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
        1 / SK + 2 * (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (2 : ℝ) ^ (-slack) :=
  airom_sqrt_of_exp_le (c := 2) Fintype.card_pos Fintype.card_pos hslack fun P hP =>
    airom_lr_le (q := q) (P := P) A hA hP hslack

end MainBounds

/-! ### Asymptotic `AI-ROM` Security (Without `hSalt` or `PolynomiallyBounded L`) -/

private theorem airom_asymp_step {S q T Scard Kcard n : ℕ} {c adv : ℝ}
    (hc : 0 ≤ c) (hS_pos : 0 < Scard) (hK : 2 ^ n ≤ Kcard)
    (hbd : ∀ P : ℕ, 1 ≤ P →
      adv ≤ (P : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        c * (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + q : ℕ) : ℝ) /
            (P : ℝ)))) +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ 3 * Real.sqrt (((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (((q + 1) * T + q : ℕ) : ℝ)) +
      (1 + c * ((q + 1) * T : ℕ)) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hK_pos : 0 < Kcard := Nat.lt_of_lt_of_le (by positivity) hK
  have hsqrt := airom_sqrt_of_exp_le hS_pos hK_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hbd
  dsimp only at hsqrt
  have hSK_ge : (2 : ℝ) ^ n ≤ (Scard : ℝ) * (Kcard : ℝ) := by
    exact_mod_cast hK.trans (Nat.le_mul_of_pos_left Kcard hS_pos)
  have hlog : 1 + 2 * Real.log 2 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hrad : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + q : ℕ) : ℝ) /
      ((Scard : ℝ) * (Kcard : ℝ)) ≤
      ((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) + ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) *
        (((q + 1) * T + q : ℕ) : ℝ) := by
    rw [add_mul, add_div, mul_div_right_comm, mul_div_right_comm, ← add_mul]
    gcongr
  have ht_sqrt : (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) *
      (((q + 1) * T + q : ℕ) : ℝ) / ((Scard : ℝ) * (Kcard : ℝ))) ≤
      3 * Real.sqrt (((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (((q + 1) * T + q : ℕ) : ℝ)) :=
    mul_le_mul hlog (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num)
  have h1_le : 1 / ((Scard : ℝ) * (Kcard : ℝ)) ≤ 1 / (2 : ℝ) ^ n := by gcongr
  have hK_le : c * (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) ≤
      c * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    gcongr
    exact_mod_cast hK
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hsqrt
  linarith [show 1 / (2 : ℝ) ^ n + c * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ n =
      (1 + c * ((q + 1) * T : ℕ)) / (2 : ℝ) ^ n by ring]

section Asymptotic

variable {Salt K Tweak State : ℕ → Type} {L m S q T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
  [∀ n, Fintype (Tweak n)] [∀ n, DecidableEq (Tweak n)]

/-- **Asymptotic `AI-ROM` Salted XTS `IND$-CPA` Security.** Requires neither `hSalt` nor
`PolynomiallyBounded L`. -/
public theorem negligible_airom_realRand
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (A : ∀ n, XTSAdversary (Salt n) (K n) (Tweak n) (State n) (L n) (m n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (realGame (q n) (A n)) (randGame (q n) (A n))) := by
  let poly1 : ℕ → ℕ := fun n => (q n + 1) * T n + q n
  let poly2 : ℕ → ℕ := fun n => 1 + (q n + 1) * T n
  have hpoly1 : PolynomiallyBounded poly1 := ((hq.add (.const 1)).mul hT).add hq
  have hpoly2 : PolynomiallyBounded poly2 :=
    (PolynomiallyBounded.const 1).add ((hq.add (.const 1)).mul hT)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (realGame (q n) (A n)) (randGame (q n) (A n)) : ℝ) ≤
      3 * Real.sqrt (((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (poly1 n : ℝ)) +
        (poly2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hA] with n hKn hAn
    exact (airom_asymp_step (c := 1) zero_le_one Fintype.card_pos hKn fun P hP => by
      simpa only [one_mul] using airom_realRand_le (q := q n) (P := P) (A n) hAn hP
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)).trans_eq (by
      simp only [poly1, poly2]
      push_cast
      ring)
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

/-- **Asymptotic `AI-ROM` Salted XTS Left-vs-Right `IND-CPA` Security.** Requires neither `hSalt`
nor `PolynomiallyBounded L`. -/
public theorem negligible_airom_lr
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (A : ∀ n, XTSLRAdversary (Salt n) (K n) (Tweak n) (State n) (L n) (m n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (lrGame (q n) false (A n)) (lrGame (q n) true (A n))) := by
  let poly1 : ℕ → ℕ := fun n => (q n + 1) * T n + q n
  let poly2 : ℕ → ℕ := fun n => 1 + 2 * ((q n + 1) * T n)
  have hpoly1 : PolynomiallyBounded poly1 := ((hq.add (.const 1)).mul hT).add hq
  have hpoly2 : PolynomiallyBounded poly2 :=
    (PolynomiallyBounded.const 1).add
      ((PolynomiallyBounded.const 2).mul ((hq.add (.const 1)).mul hT))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (lrGame (q n) false (A n)) (lrGame (q n) true (A n)) : ℝ) ≤
      3 * Real.sqrt (((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (poly1 n : ℝ)) +
        (poly2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hA] with n hKn hAn
    exact (airom_asymp_step (c := 2) zero_le_two Fintype.card_pos hKn fun P hP => by
      simpa only [mul_div_assoc] using airom_lr_le (q := q n) (P := P) (A n) hAn hP
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)).trans_eq (by
      simp only [poly1, poly2]
      push_cast
      ring)
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

private example {State : ℕ → Type}
    (A : ∀ n, XTSAdversary (BitString n) (BitString n) (BitString n) (State n) (2 ^ n) 4 0)
    (hA : ∀ n, (A n).IsQueryBounded 1) :
    Negligible (fun n => Game.advantage (realGame 1 (A n)) (randGame 1 (A n))) :=
  negligible_airom_realRand (by fun_prop) (by fun_prop) (by simp)
    (.of_forall fun n => by simp [BitString]) A (.of_forall hA)

private example {State : ℕ → Type}
    (A : ∀ n, XTSLRAdversary (BitString n) (BitString n) (BitString n) (State n) (2 ^ n) 4 0)
    (hA : ∀ n, (A n).IsQueryBounded 1) :
    Negligible (fun n => Game.advantage (lrGame 1 false (A n)) (lrGame 1 true (A n))) :=
  negligible_airom_lr (by fun_prop) (by fun_prop) (by simp)
    (.of_forall fun n => by simp [BitString]) A (.of_forall hA)

end Asymptotic

end Cslib.Crypto.AIROM.SaltedXTS
