/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.PRF
import CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.Combiner
import CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.DomSepCombiner
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted Preprocessing Separation and Witnesses for Salted Dual-PRF

This module proves that salting is necessary for both left-key and right-key adaptive PRF
security of `saltedDualPrf H a k1 k2 = H (a, k1, k2)` in `AI-ROM`. Whenever `x0 != x1` and
`|Out -> Out| <= 2 ^ S`, zero-RO-query, two-query table-lookup preprocessing adversaries break
unsalted (`Salt = Unit`) left-key and right-key dual-PRF with advantage at least

```
(|Out| / |K_honest|) * (1 - (1 - 1 / |Out|) ^ |K_honest|) - 1 / |Out|.
```

Instantiating `K1 = K2 = Out = BitString 5`, `S = 160`, `q = 2`, `T = 0` yields a concrete
separation witness between `Salt = Unit` (`>= 1 / 2` in both games) and `Salt = BitString 32`
(`< 1 / 4` in both games). It also records closed `T = 1` distinguishing and positive-bound
witnesses covering every public security game in `SaltedDualPRF`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedDualPRF.unsaltedDualPrfLeftAdversary`: zero-RO-query, two-query
  left-key PRF distinguisher against unsalted `saltedDualPrf`.
* `Cslib.Crypto.AIROM.SaltedDualPRF.unsaltedDualPrfRightAdversary`: zero-RO-query, two-query
  right-key PRF distinguisher obtained via `dualPrfSwapEquiv.symm`.

## Main results

* `Cslib.Crypto.AIROM.SaltedDualPRF.isQueryBounded_unsaltedDualPrfLeftAdversary`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.isQueryBounded_unsaltedDualPrfRightAdversary`: zero-query
  bounds.
* `Cslib.Crypto.AIROM.SaltedDualPRF.advantage_unsaltedDualPrfLeftAdversary_ge`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.advantage_unsaltedDualPrfRightAdversary_ge`: unsalted
  distinguishing lower bounds.
* `Cslib.Crypto.AIROM.SaltedDualPRF.salted_vs_unsalted_dualPrf_separation`: concrete separation
  witness (`>= 1 / 2` unsalted vs `< 1 / 4` salted for both left-key and right-key games).
-/

namespace Cslib.Crypto.AIROM.SaltedDualPRF

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal Probability

/-! ### Local Key-Swap Helpers -/

private theorem run_saltedPrfLoop_reindex {D D' R Salt X State : Type} (e : D' ≃ D) (a : Salt)
    (f : X → ProbOracleComp (fun _ : D => R) R)
    (f' : X → ProbOracleComp (fun _ : D' => R) R)
    (hf : ∀ x (H'' : D' → R),
      (f' x).run (fun q => pure (H'' q)) = (f x).run (fun q => pure (H'' (e.symm q))))
    (B : Salt × Option (State × R) → ProbOracleComp (fun _ : D => R) ((X × State) ⊕ Bool))
    (H' : D' → R) :
    ∀ (r : ℕ) (st : Option (State × R)),
      (AdaptivePRF.saltedPrfLoop a f' (reindexOnline e B) r st).run (fun q => pure (H' q)) =
        (AdaptivePRF.saltedPrfLoop a f B r st).run (fun q => pure (H' (e.symm q)))
  | r, st => by
    unfold AdaptivePRF.saltedPrfLoop
    simp only [run_bind, run_reindexOnline e B]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    match resp, r with
    | .inr _, _ | .inl _, 0 => rfl
    | .inl p, r' + 1 =>
      dsimp only
      rw [run_bind, run_bind, hf p.1 H']
      exact congrArg (_ >>= ·) (funext fun t =>
        run_saltedPrfLoop_reindex e a f f' hf B H' r' (some (p.2, t)))

private theorem dualPrfRight_adv_eq_left {Salt K1 K2 Out State : Type} {S q : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K1] [DecidableEq K1]
    [Fintype K2] [Nonempty K2] [DecidableEq K2]
    [Fintype Out] [Nonempty Out]
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K1 × State) ⊕ Bool)) :
    Game.advantage (saltedDualPrfRightRealGame q A) (saltedDualPrfRightRandGame q A) =
      Game.advantage (saltedDualPrfLeftRealGame q (reindexAdversary dualPrfSwapEquiv A))
        (saltedDualPrfLeftRandGame q (reindexAdversary dualPrfSwapEquiv A)) := by
  rw [saltedDualPrfRightRealGame, saltedDualPrfRightRandGame,
      airomGame_reindex_eq dualPrfSwapEquiv _ (saltedDualPrfLeftRealExp q) A fun σ H' => by
        simp only [saltedDualPrfLeftRealExp, saltedDualPrfRightRealExp,
          AdaptivePRF.saltedPrfRealExperiment, run_bind, run_sample]
        congr 1
        refine congrArg (_ >>= ·) (funext fun (a : Salt) =>
          congrArg (_ >>= ·) (funext fun (k2 : K2) =>
            run_saltedPrfLoop_reindex dualPrfSwapEquiv a (fun x => saltedDualPrfM a x k2)
              (saltedDualPrfM a k2)
              (fun _ _ => by simp [saltedDualPrfM, dualPrfSwapEquiv, run_query])
              (A.online σ) H' q none)),
      airomGame_reindex_eq dualPrfSwapEquiv _ (saltedDualPrfLeftRandExp q) A fun σ H' => by
        simp only [saltedDualPrfLeftRandExp, saltedDualPrfRightRandExp,
          AdaptivePRF.saltedPrfRandExperiment, run_bind, run_sample]
        congr 1
        refine congrArg (_ >>= ·) (funext fun (a : Salt) =>
          congrArg (_ >>= ·) (funext fun (rf : K1 → Out) =>
            run_saltedPrfLoop_reindex dualPrfSwapEquiv a (fun x => pure (rf x))
              (fun x => pure (rf x)) (fun _ _ => by simp [run_pure]) (A.online σ) H' q none))]
  rfl

private theorem combineRight_adv_eq_left {Salt K1 K2 Out State : Type} {S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K1] [DecidableEq K1]
    [Fintype K2] [Nonempty K2] [DecidableEq K2]
    [Fintype Out] [Nonempty Out]
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K1 × State) ⊕ Bool)) :
    Game.advantage (dualPrfCombineRightRealGame A) (dualPrfCombineRightIdealGame A) =
      Game.advantage (dualPrfCombineLeftRealGame (reindexAdversary dualPrfSwapEquiv A))
        (dualPrfCombineLeftIdealGame (reindexAdversary dualPrfSwapEquiv A)) := by
  rw [dualPrfCombineRightRealGame, dualPrfCombineRightIdealGame,
      airomGame_reindex_eq dualPrfSwapEquiv _ dualPrfCombineLeftRealExp A fun σ H' => by
        simp only [dualPrfCombineLeftRealExp, dualPrfCombineRightRealExp, run_bind, run_sample]
        congr 1
        refine congrArg (_ >>= ·) (funext fun (a : Salt) =>
          congrArg (_ >>= ·) (funext fun (k2 : K2) =>
            run_twoPhaseProg_reindex dualPrfSwapEquiv a (fun k1 => saltedDualPrfM a k1 k2)
              (saltedDualPrfM a k2)
              (fun _ _ => by simp [saltedDualPrfM, dualPrfSwapEquiv, run_query])
              (A.online σ) H')),
      airomGame_reindex_eq dualPrfSwapEquiv _ dualPrfCombineLeftIdealExp A fun σ H' => by
        simp only [dualPrfCombineLeftIdealExp, dualPrfCombineRightIdealExp, run_bind, run_sample]
        congr 1
        refine congrArg (_ >>= ·) (funext fun (a : Salt) =>
          run_twoPhaseProg_reindex dualPrfSwapEquiv a (fun _ => ProbOracleComp.sample ($ᵗ Out))
            (fun _ => ProbOracleComp.sample ($ᵗ Out)) (fun _ _ => by simp [run_sample])
            (A.online σ) H')]
  rfl

private theorem domSepRight_adv_eq_left {Salt K1 K2 Out Ctx State : Type} {S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K1] [DecidableEq K1]
    [Fintype K2] [Nonempty K2] [DecidableEq K2]
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    [Fintype Ctx] [DecidableEq Ctx]
    (A : AIROMAdversary (DualPrfCombineDomain Salt K1 K2 Out Ctx) Out S
      (Salt × Option (State × Out)) (((K1 × Ctx) × State) ⊕ Bool)) :
    Game.advantage (domSepCombineRightRealGame A) (domSepCombineRightIdealGame A) =
      Game.advantage (domSepCombineLeftRealGame (reindexAdversary domSepCombineSwapEquiv A))
        (domSepCombineLeftIdealGame (reindexAdversary domSepCombineSwapEquiv A)) := by
  rw [domSepCombineRightRealGame, domSepCombineRightIdealGame,
      airomGame_reindex_eq domSepCombineSwapEquiv _ domSepCombineLeftRealExp A fun σ H' => by
        simp only [domSepCombineLeftRealExp, domSepCombineRightRealExp, run_bind, run_sample]
        congr 1
        refine congrArg (_ >>= ·) (funext fun (a : Salt) =>
          congrArg (_ >>= ·) (funext fun (k2 : K2) =>
            run_twoPhaseProg_reindex domSepCombineSwapEquiv a
              (fun p => saltedDomSepCombineM a p.2 p.1 k2)
              (fun p => saltedDomSepCombineM a p.2 k2 p.1)
              (fun _ _ => by
                simp [saltedDomSepCombineM, domSepCombineSwapEquiv, run_bind, run_query])
              (A.online σ) H')),
      airomGame_reindex_eq domSepCombineSwapEquiv _ domSepCombineLeftIdealExp A fun σ H' => by
        simp only [domSepCombineLeftIdealExp, domSepCombineRightIdealExp, run_bind, run_sample]
        congr 1
        refine congrArg (_ >>= ·) (funext fun (a : Salt) =>
          run_twoPhaseProg_reindex domSepCombineSwapEquiv a
            (fun _ => ProbOracleComp.sample ($ᵗ Out))
            (fun _ => ProbOracleComp.sample ($ᵗ Out)) (fun _ _ => by simp [run_sample])
            (A.online σ) H')]
  rfl

/-! ### Unsalted Table-Lookup Adversaries -/

section Attacks

variable {K1 K2 Out : Type}

private noncomputable def leftTable [Nonempty Out] (x0 x1 : K2)
    (H : DualPrfDomain Unit K1 K2 → Out) : Out → Out :=
  open scoped Classical in
  Function.extend (fun k1 : K1 => saltedDualPrf H () k1 x0)
    (fun k1 : K1 => saltedDualPrf H () k1 x1) fun _ => Classical.choice ‹Nonempty Out›

/-- Zero-RO-query, two-query preprocessing left-key PRF distinguisher against unsalted
(`Salt = Unit`) `saltedDualPrf`: queries `x0` and `x1` and checks whether the second output matches
the precomputed transition table. -/
public noncomputable def unsaltedDualPrfLeftAdversary
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (x0 x1 : K2) {S : ℕ} (hS : Fintype.card (Out → Out) ≤ 2 ^ S) :
    AIROMAdversary (DualPrfDomain Unit K1 K2) Out S
      (Unit × Option (Option Out × Out)) ((K2 × Option Out) ⊕ Bool) where
  preprocess H := BitString.fintypeEncodingOfCardLe (Out → Out) hS (leftTable x0 x1 H)
  online σ c :=
    match c.2 with
    | none => pure (Sum.inl (x0, none))
    | some (none, t0) => pure (Sum.inl (x1, some t0))
    | some (some t0, t1) =>
      pure (Sum.inr (decide (t1 =
        Function.invFun (BitString.fintypeEncodingOfCardLe (Out → Out) hS) σ t0)))

/-- Zero-RO-query, two-query preprocessing right-key PRF distinguisher against unsalted
(`Salt = Unit`) `saltedDualPrf`, obtained by swapping the key coordinates of
`unsaltedDualPrfLeftAdversary`. -/
public noncomputable def unsaltedDualPrfRightAdversary
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (x0 x1 : K1) {S : ℕ} (hS : Fintype.card (Out → Out) ≤ 2 ^ S) :
    AIROMAdversary (DualPrfDomain Unit K1 K2) Out S
      (Unit × Option (Option Out × Out)) ((K1 × Option Out) ⊕ Bool) :=
  reindexAdversary dualPrfSwapEquiv.symm
    (unsaltedDualPrfLeftAdversary (K1 := K2) x0 x1 hS)

/-- `unsaltedDualPrfLeftAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedDualPrfLeftAdversary
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (x0 x1 : K2) {S : ℕ} (hS : Fintype.card (Out → Out) ≤ 2 ^ S) :
    (unsaltedDualPrfLeftAdversary (K1 := K1) x0 x1 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedDualPrfLeftAdversary]
    split <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `unsaltedDualPrfRightAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedDualPrfRightAdversary
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (x0 x1 : K1) {S : ℕ} (hS : Fintype.card (Out → Out) ≤ 2 ^ S) :
    (unsaltedDualPrfRightAdversary (K2 := K2) x0 x1 hS).IsQueryBounded 0 :=
  isQueryBounded_reindexAdversary dualPrfSwapEquiv.symm
    (isQueryBounded_unsaltedDualPrfLeftAdversary x0 x1 hS)

private theorem expected_left_table_hits_ge
    [Fintype K1] [DecidableEq K1]
    [Fintype K2] [DecidableEq K2]
    [Fintype Out] [Nonempty Out] [DecidableEq Out] (x0 x1 : K2) :
    ((Fintype.card Out : ℝ) / (Fintype.card K1 : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Out : ℝ)) ^ Fintype.card K1) ≤
      ∑ H : DualPrfDomain Unit K1 K2 → Out,
        (uniformOracle (DualPrfDomain Unit K1 K2) Out H).toReal *
          ((Fintype.card K1 : ℝ)⁻¹ * ∑ k1 : K1,
            if saltedDualPrf H () k1 x1 = leftTable x0 x1 H (saltedDualPrf H () k1 x0)
            then (1 : ℝ) else 0) := by
  classical
  let dEqv : ((K1 × { x : K2 // x ≠ x0 }) ⊕ (K1 × Unit)) ≃ DualPrfDomain Unit K1 K2 :=
    { toFun := fun
        | Sum.inl (k1, x) => ((), k1, x.val)
        | Sum.inr (k1, ()) => ((), k1, x0)
      invFun := fun
        | (_, k1, x) => if hx : x = x0 then Sum.inr (k1, ()) else Sum.inl (k1, ⟨x, hx⟩)
      left_inv := by
        rintro (⟨k1, ⟨x, hx⟩⟩ | ⟨k1, ⟨⟩⟩)
        · simp [hx]
        · simp
      right_inv := by
        rintro ⟨⟨⟩, k1, x⟩
        by_cases hx : x = x0 <;> simp [hx] }
  let eAll : (((K1 × { x : K2 // x ≠ x0 }) → Out) × (K1 × Unit → Out)) ≃
      (DualPrfDomain Unit K1 K2 → Out) :=
    (Equiv.sumArrowEquivProdArrow (K1 × { x : K2 // x ≠ x0 }) (K1 × Unit) Out).symm.trans
      (Equiv.arrowCongr dEqv (Equiv.refl Out))
  have hexp : (Fintype.card Out : ℝ) *
        (1 - (1 - 1 / (Fintype.card Out : ℝ)) ^ Fintype.card K1) =
      ∑ H : DualPrfDomain Unit K1 K2 → Out,
        (uniformOracle (DualPrfDomain Unit K1 K2) Out H).toReal *
          ((Finset.univ.image fun k1 : K1 => saltedDualPrf H () k1 x0).card : ℝ) :=
    (AdaptivePRF.expected_image_card_of_equiv_prod eAll
      (fun H k1 => saltedDualPrf H () k1 x0) (fun _ _ => ())
      fun _ _ _ => by simp [saltedDualPrf, eAll, dEqv]).symm
  rw [show ((Fintype.card Out : ℝ) / (Fintype.card K1 : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Out : ℝ)) ^ Fintype.card K1) =
      (Fintype.card K1 : ℝ)⁻¹ * ((Fintype.card Out : ℝ) *
        (1 - (1 - 1 / (Fintype.card Out : ℝ)) ^ Fintype.card K1)) by ring, hexp, Finset.mul_sum]
  exact Finset.sum_le_sum fun H _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (image_card_le_sum_extend (fun k1 : K1 => saltedDualPrf H () k1 x0)
        (fun k1 _ => saltedDualPrf H () k1 x1) (fun _ => Classical.choice ‹Nonempty Out›))
      (by positivity)) ENNReal.toReal_nonneg

private theorem unsaltedLeft_rand_eq
    [Fintype K1] [DecidableEq K1] [Fintype K2] [DecidableEq K2]
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    {x0 x1 : K2} (hne : x0 ≠ x1) {S : ℕ} (hS : Fintype.card (Out → Out) ≤ 2 ^ S) :
    (Game.succProbability
      (saltedDualPrfLeftRandGame 2
        (unsaltedDualPrfLeftAdversary (K1 := K1) x0 x1 hS)) : ℝ) =
      1 / (Fintype.card Out : ℝ) := by
  let A := unsaltedDualPrfLeftAdversary (K1 := K1) x0 x1 hS
  let enc := BitString.fintypeEncodingOfCardLe (Out → Out) hS
  have hrun (H : DualPrfDomain Unit K1 K2 → Out) :
      ProbComp.eval ((saltedDualPrfLeftRandExp 2 (A.online (A.preprocess H))).run
        fun x => pure (H x)) true = (Fintype.card Out : ℝ≥0∞)⁻¹ := by
    have hrf : (PMF.uniformOfFintype (K2 → Out)).bind
        (fun rf => PMF.pure (decide (rf x1 = leftTable x0 x1 H (rf x0)))) true =
        (Fintype.card Out : ℝ≥0∞)⁻¹ := by
      rw [Probability.PMF.bind_uniformOfFintype_pi_pair hne
        (fun t0 t1 => PMF.pure (decide (t1 = leftTable x0 x1 H t0))), PMF.bind_apply]
      trans ∑' t0 : Out, (PMF.uniformOfFintype Out) t0 * (Fintype.card Out : ℝ≥0∞)⁻¹
      · exact tsum_congr fun t0 => congrArg (_ * ·) (by simpa only [eq_comm] using
          Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (leftTable x0 x1 H t0))
      · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    convert hrf using 1
    simp only [saltedDualPrfLeftRandExp, AdaptivePRF.saltedPrfRandExperiment,
      AdaptivePRF.saltedPrfLoop, A, unsaltedDualPrfLeftAdversary, run_bind, run_sample, run_pure,
      pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_apply,
      tsum_fintype, Fintype.sum_unique, PMF.uniformOfFintype_apply, Fintype.card_unique,
      Nat.cast_one, inv_one, one_mul]
    rw [Function.leftInverse_invFun enc.injective]
  rw [Game.coe_succProbability, saltedDualPrfLeftRandGame, airomGame, PMF.bind_apply]
  have hts : ∑' H, (uniformOracle (DualPrfDomain Unit K1 K2) Out) H *
      ((saltedDualPrfLeftRandExp 2 (A.online (A.preprocess H))).run
        fun x => pure (H x)).eval true =
      ∑' H, (uniformOracle (DualPrfDomain Unit K1 K2) Out) H * (Fintype.card Out : ℝ≥0∞)⁻¹ :=
    tsum_congr fun H => congrArg (_ * ·) (hrun H)
  rw [hts, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, one_div]

/-- **Unsalted Left-Key Dual-PRF Break.** Whenever `x0 != x1` and `|Out -> Out| <= 2 ^ S`, the
zero-RO-query, two-query `unsaltedDualPrfLeftAdversary` distinguishes unsalted left-key
`saltedDualPrf` from a random function with advantage at least
`(|Out| / |K1|) * (1 - (1 - 1 / |Out|) ^ |K1|) - 1 / |Out|`. -/
public theorem advantage_unsaltedDualPrfLeftAdversary_ge
    [Fintype K1] [Nonempty K1] [DecidableEq K1] [Fintype K2] [DecidableEq K2]
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    {x0 x1 : K2} (hne : x0 ≠ x1) {S : ℕ} (hS : Fintype.card (Out → Out) ≤ 2 ^ S) :
    ((Fintype.card Out : ℝ) / (Fintype.card K1 : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Out : ℝ)) ^ Fintype.card K1) - 1 / (Fintype.card Out : ℝ) ≤
      (Game.advantage
        (saltedDualPrfLeftRealGame 2 (unsaltedDualPrfLeftAdversary (K1 := K1) x0 x1 hS))
        (saltedDualPrfLeftRandGame 2 (unsaltedDualPrfLeftAdversary (K1 := K1) x0 x1 hS)) : ℝ) := by
  let A := unsaltedDualPrfLeftAdversary (K1 := K1) x0 x1 hS
  let enc := BitString.fintypeEncodingOfCardLe (Out → Out) hS
  have hreal_ge : ((Fintype.card Out : ℝ) / (Fintype.card K1 : ℝ)) *
      (1 - (1 - 1 / (Fintype.card Out : ℝ)) ^ Fintype.card K1) ≤
      (Game.succProbability (saltedDualPrfLeftRealGame 2 A) : ℝ) := by
    refine (expected_left_table_hits_ge x0 x1).trans_eq ?_
    rw [Game.coe_succProbability, saltedDualPrfLeftRealGame, airomGame,
      Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun H _ => congrArg (_ * ·) ?_
    simp only [saltedDualPrfLeftRealExp, AdaptivePRF.saltedPrfRealExperiment, run_bind, run_sample,
      ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
      one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, ← Finset.mul_sum]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun k1 _ => ?_)
    simp only [AdaptivePRF.saltedPrfLoop, saltedDualPrfM, A, unsaltedDualPrfLeftAdversary,
      run_bind, run_query, run_pure, pure_bind]
    change (if saltedDualPrf H () k1 x1 = leftTable x0 x1 H (saltedDualPrf H () k1 x0)
        then (1 : ℝ) else 0) =
      Pr[pure (decide (saltedDualPrf H () k1 x1 =
        Function.invFun enc (enc (leftTable x0 x1 H)) (saltedDualPrf H () k1 x0)))]
    rw [Function.leftInverse_invFun enc.injective]
    by_cases h : saltedDualPrf H () k1 x1 = leftTable x0 x1 H (saltedDualPrf H () k1 x0) <;>
      simp [h, ProbComp.eval_pure]
  have hrand_eq := unsaltedLeft_rand_eq (K1 := K1) hne hS
  rw [Game.coe_advantage]
  linarith [le_abs_self ((Game.succProbability (saltedDualPrfLeftRealGame 2 A) : ℝ) -
    (Game.succProbability (saltedDualPrfLeftRandGame 2 A) : ℝ))]

/-- **Unsalted Right-Key Dual-PRF Break.** Proved by key-swap symmetry from
`advantage_unsaltedDualPrfLeftAdversary_ge`. -/
public theorem advantage_unsaltedDualPrfRightAdversary_ge
    [Fintype K1] [DecidableEq K1] [Fintype K2] [Nonempty K2] [DecidableEq K2]
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    {x0 x1 : K1} (hne : x0 ≠ x1) {S : ℕ} (hS : Fintype.card (Out → Out) ≤ 2 ^ S) :
    ((Fintype.card Out : ℝ) / (Fintype.card K2 : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Out : ℝ)) ^ Fintype.card K2) - 1 / (Fintype.card Out : ℝ) ≤
      (Game.advantage
        (saltedDualPrfRightRealGame 2 (unsaltedDualPrfRightAdversary (K2 := K2) x0 x1 hS))
        (saltedDualPrfRightRandGame 2 (unsaltedDualPrfRightAdversary (K2 := K2) x0 x1 hS)) :
        ℝ) := by
  have heq :
      Game.advantage
        (saltedDualPrfRightRealGame 2 (unsaltedDualPrfRightAdversary (K2 := K2) x0 x1 hS))
        (saltedDualPrfRightRandGame 2 (unsaltedDualPrfRightAdversary (K2 := K2) x0 x1 hS)) =
      Game.advantage
        (saltedDualPrfLeftRealGame 2 (unsaltedDualPrfLeftAdversary (K1 := K2) x0 x1 hS))
        (saltedDualPrfLeftRandGame 2 (unsaltedDualPrfLeftAdversary (K1 := K2) x0 x1 hS)) := by
    have h1 := dualPrfRight_adv_eq_left (q := 2)
      (unsaltedDualPrfRightAdversary (K2 := K2) x0 x1 hS)
    rw [unsaltedDualPrfRightAdversary,
      reindexAdversary_symm_cancel dualPrfSwapEquiv] at h1
    exact h1
  rw [heq]
  exact advantage_unsaltedDualPrfLeftAdversary_ge hne hS

end Attacks

/-! ### Concrete Separation Witness and Non-Vacuity Examples -/

private def sepZero : BitString 5 := fun _ => false
private def sepOne : BitString 5 := fun _ => true

/-- **Salted vs. Unsalted Dual-PRF Separation Witness.** On `K1 = K2 = Out = BitString 5`,
`S = 160`, `q = 2`, and `T = 0`: unsalted (`Salt = Unit`) dual-PRF is broken with advantage
`>= 1 / 2` in both the left-key and right-key games, whereas every `(160, 0)`-`AI-ROM` adversary
against salted dual-PRF with `Salt = BitString 32` achieves strictly below `1 / 4` in both. -/
public theorem salted_vs_unsalted_dualPrf_separation :
    (∃ (x0 x1 : BitString 5) (hS : Fintype.card (BitString 5 → BitString 5) ≤ 2 ^ 160),
      (unsaltedDualPrfLeftAdversary (K1 := BitString 5) x0 x1 hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedDualPrfLeftRealGame 2
          (unsaltedDualPrfLeftAdversary (K1 := BitString 5) x0 x1 hS))
        (saltedDualPrfLeftRandGame 2
          (unsaltedDualPrfLeftAdversary (K1 := BitString 5) x0 x1 hS)) : ℝ) ∧
      (unsaltedDualPrfRightAdversary (K2 := BitString 5) x0 x1 hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedDualPrfRightRealGame 2
          (unsaltedDualPrfRightAdversary (K2 := BitString 5) x0 x1 hS))
        (saltedDualPrfRightRandGame 2
          (unsaltedDualPrfRightAdversary (K2 := BitString 5) x0 x1 hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (DualPrfDomain (BitString 32) (BitString 5) (BitString 5)) (BitString 5)
        160 (BitString 32 × Option (State × BitString 5)) ((BitString 5 × State) ⊕ Bool)),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedDualPrfLeftRealGame 2 A) (saltedDualPrfLeftRandGame 2 A) : ℝ) <
        1 / 4) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (DualPrfDomain (BitString 32) (BitString 5) (BitString 5)) (BitString 5)
        160 (BitString 32 × Option (State × BitString 5)) ((BitString 5 × State) ⊕ Bool)),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedDualPrfRightRealGame 2 A) (saltedDualPrfRightRandGame 2 A) : ℝ) <
        1 / 4) := by
  have hS : Fintype.card (BitString 5 → BitString 5) ≤ 2 ^ 160 := by simp [BitString]
  have hne : sepZero ≠ sepOne := fun h => by cases congrFun h 0
  have hcard : Fintype.card (BitString 5) = 32 := by simp [BitString]
  have hSalt : Fintype.card (BitString 32) = 2 ^ 32 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  have hpow32 : ((1 - 1 / (32 : ℝ)) ^ 32 : ℝ) ≤ 2 / 5 := by
    simpa only [Nat.cast_ofNat] using one_sub_inv_pow_le_two_fifths (n := 32) (by norm_num)
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  refine ⟨⟨sepZero, sepOne, hS, isQueryBounded_unsaltedDualPrfLeftAdversary _ _ hS, ?_,
      isQueryBounded_unsaltedDualPrfRightAdversary _ _ hS, ?_⟩, ?_, ?_⟩
  · have h := advantage_unsaltedDualPrfLeftAdversary_ge (K1 := BitString 5) hne hS
    rw [hcard] at h
    linarith
  · have h := advantage_unsaltedDualPrfRightAdversary_ge (K2 := BitString 5) hne hS
    rw [hcard] at h
    linarith
  · intro State A hA
    have h := airom_saltedDualPrfLeft_le (q := 2) (P := 32768) A hA (by norm_num)
      (slack := 5) (by norm_num)
    simp only [Nat.cast_ofNat, mul_zero, Nat.cast_zero, zero_div, add_zero, hSalt, hcard,
      h2pow] at h
    linarith
  · intro State A hA
    have h := airom_saltedDualPrfRight_le (q := 2) (P := 32768) A hA (by norm_num)
      (slack := 5) (by norm_num)
    simp only [Nat.cast_ofNat, mul_zero, Nat.cast_zero, zero_div, add_zero, hSalt, hcard,
      h2pow] at h
    linarith

/-! ### Closed `T = 1` Distinguishing and Positive-Bound Witnesses -/

private def combineLeftDistAdv :
    AIROMAdversary (DualPrfDomain Unit Bool Unit) Bool 0
      (Unit × Option (Unit × Bool)) ((Unit × Unit) ⊕ Bool) where
  preprocess _ := Fin.elim0
  online _ c :=
    match c.2 with
    | none => pure (Sum.inl ((), ()))
    | some (_, y) => do
      let y' ← ProbOracleComp.query ((), false, ())
      pure (Sum.inr (decide (y = y')))

private theorem combineLeftDistAdv_isQueryBounded :
    combineLeftDistAdv.IsQueryBounded 1 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [combineLeftDistAdv]
    cases c.2 with
    | none => exact .pure _ 1
    | some _ => exact (IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem combineLeftDistAdv_adv_ge :
    (1 / 4 : ℝ) ≤ (Game.advantage
      (dualPrfCombineLeftRealGame combineLeftDistAdv)
      (dualPrfCombineLeftIdealGame combineLeftDistAdv) : ℝ) := by
  let e : (Bool × Bool) ≃ (DualPrfDomain Unit Bool Unit → Bool) :=
    { toFun := fun (b0, b1) (_, k1, _) => if k1 then b1 else b0
      invFun := fun H => (H ((), false, ()), H ((), true, ()))
      left_inv := fun (_, _) => by simp
      right_inv := fun H => funext fun ⟨⟨⟩, k1, ⟨⟩⟩ => by cases k1 <;> rfl }
  have hreal : (Game.succProbability (dualPrfCombineLeftRealGame combineLeftDistAdv) : ℝ) =
      3 / 4 := by
    rw [Game.coe_succProbability, dualPrfCombineLeftRealGame, airomGame,
      Probability.PMF.bind_apply_toReal, ← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal,
      dualPrfCombineLeftRealExp, combineLeftDistAdv, twoPhaseProg, saltedDualPrfM, run_bind,
      run_sample, run_query, run_pure, pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique,
      Fintype.card_unique, Fintype.card_bool, e,
      Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, decide_true, decide_false]
    norm_num
  have hideal : (Game.succProbability (dualPrfCombineLeftIdealGame combineLeftDistAdv) : ℝ) =
      1 / 2 := by
    rw [Game.coe_succProbability, dualPrfCombineLeftIdealGame, airomGame,
      Probability.PMF.bind_apply_toReal, ← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal,
      dualPrfCombineLeftIdealExp, combineLeftDistAdv, twoPhaseProg, run_bind, run_sample,
      run_query, run_pure, pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique,
      Fintype.card_unique, Fintype.card_bool, e,
      Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, decide_true, decide_false]
    norm_num
  rw [Game.coe_advantage, hreal, hideal]
  norm_num

/-- Closed `T = 1` distinguishing witness for `saltedDualPrfLeftRealGame 1` and
`saltedDualPrfLeftRandGame 1`: advantage `1 / 4 > 0`. -/
private example :
    combineLeftDistAdv.IsQueryBounded 1 ∧
    (1 / 4 : ℝ) ≤ (Game.advantage
      (saltedDualPrfLeftRealGame 1 combineLeftDistAdv)
      (saltedDualPrfLeftRandGame 1 combineLeftDistAdv) : ℝ) := by
  obtain ⟨hr, hi⟩ := combineLeft_airom_eq combineLeftDistAdv
  rw [← hr, ← hi]
  exact ⟨combineLeftDistAdv_isQueryBounded, combineLeftDistAdv_adv_ge⟩

/-- Closed `T = 1` distinguishing witness for `saltedDualPrfRightRealGame 1` and
`saltedDualPrfRightRandGame 1` via key-swap symmetry. -/
private example :
    let A := reindexAdversary dualPrfSwapEquiv.symm combineLeftDistAdv
    A.IsQueryBounded 1 ∧
    (1 / 4 : ℝ) ≤ (Game.advantage
      (saltedDualPrfRightRealGame 1 A)
      (saltedDualPrfRightRandGame 1 A) : ℝ) := by
  intro A
  refine ⟨isQueryBounded_reindexAdversary dualPrfSwapEquiv.symm combineLeftDistAdv_isQueryBounded,
    ?_⟩
  have heq := dualPrfRight_adv_eq_left (q := 1) A
  rw [show A = reindexAdversary dualPrfSwapEquiv.symm combineLeftDistAdv from rfl,
    reindexAdversary_symm_cancel dualPrfSwapEquiv] at heq
  obtain ⟨hr, hi⟩ := combineLeft_airom_eq combineLeftDistAdv
  rw [heq, ← hr, ← hi]
  exact combineLeftDistAdv_adv_ge

/-- Closed `T = 1` distinguishing witness for `dualPrfCombineLeftRealGame` and
`dualPrfCombineLeftIdealGame`: advantage `1 / 4 > 0`. -/
private example :
    combineLeftDistAdv.IsQueryBounded 1 ∧
    (1 / 4 : ℝ) ≤ (Game.advantage
      (dualPrfCombineLeftRealGame combineLeftDistAdv)
      (dualPrfCombineLeftIdealGame combineLeftDistAdv) : ℝ) :=
  ⟨combineLeftDistAdv_isQueryBounded, combineLeftDistAdv_adv_ge⟩

/-- Closed `T = 1` distinguishing witness for `dualPrfCombineRightRealGame` and
`dualPrfCombineRightIdealGame` via key-swap symmetry. -/
private example :
    let A := reindexAdversary dualPrfSwapEquiv.symm combineLeftDistAdv
    A.IsQueryBounded 1 ∧
    (1 / 4 : ℝ) ≤ (Game.advantage
      (dualPrfCombineRightRealGame A)
      (dualPrfCombineRightIdealGame A) : ℝ) := by
  intro A
  refine ⟨isQueryBounded_reindexAdversary dualPrfSwapEquiv.symm combineLeftDistAdv_isQueryBounded,
    ?_⟩
  have heq := combineRight_adv_eq_left A
  rw [show A = reindexAdversary dualPrfSwapEquiv.symm combineLeftDistAdv from rfl,
    reindexAdversary_symm_cancel dualPrfSwapEquiv] at heq
  rw [heq]
  exact combineLeftDistAdv_adv_ge

private def domSepLeftDistAdv :
    AIROMAdversary (DualPrfCombineDomain Unit Bool Unit Bool Unit) Bool 1
      (Unit × Option (Unit × Bool)) (((Unit × Unit) × Unit) ⊕ Bool) where
  preprocess H _ := H ((), Sum.inl (false, ()))
  online σ c :=
    match c.2 with
    | none => pure (Sum.inl (((), ()), ()))
    | some (_, y) => do
      let y' ← ProbOracleComp.query ((), Sum.inr (σ 0, ()))
      pure (Sum.inr (decide (y = y')))

private theorem domSepLeftDistAdv_isQueryBounded :
    domSepLeftDistAdv.IsQueryBounded 1 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [domSepLeftDistAdv]
    cases c.2 with
    | none => exact .pure _ 1
    | some _ => exact (IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem domSepLeftDistAdv_adv_ge :
    (1 / 4 : ℝ) ≤ (Game.advantage
      (domSepCombineLeftRealGame domSepLeftDistAdv)
      (domSepCombineLeftIdealGame domSepLeftDistAdv) : ℝ) := by
  let e : ((Bool × Bool) × (Bool × Bool)) ≃
      (DualPrfCombineDomain Unit Bool Unit Bool Unit → Bool) :=
    { toFun := fun ((i0, i1), (o0, o1)) (_, x) =>
        match x with
        | Sum.inl (k1, _) => if k1 then i1 else i0
        | Sum.inr (prk, _) => if prk then o1 else o0
      invFun := fun H =>
        ((H ((), Sum.inl (false, ())), H ((), Sum.inl (true, ()))),
         (H ((), Sum.inr (false, ())), H ((), Sum.inr (true, ()))))
      left_inv := fun ((_, _), (_, _)) => by simp
      right_inv := fun H => funext fun ⟨⟨⟩, x⟩ => by
        rcases x with ⟨k1, ⟨⟩⟩ | ⟨prk, ⟨⟩⟩
        · cases k1 <;> rfl
        · cases prk <;> rfl }
  have hreal : (Game.succProbability (domSepCombineLeftRealGame domSepLeftDistAdv) : ℝ) =
      7 / 8 := by
    rw [Game.coe_succProbability, domSepCombineLeftRealGame, airomGame,
      Probability.PMF.bind_apply_toReal, ← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal,
      domSepCombineLeftRealExp, domSepLeftDistAdv, twoPhaseProg, saltedDomSepCombineM, run_bind,
      run_sample, run_query, run_pure, pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique,
      Fintype.card_unique, Fintype.card_bool, e,
      Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, decide_true, decide_false]
    norm_num
  have hideal : (Game.succProbability (domSepCombineLeftIdealGame domSepLeftDistAdv) : ℝ) =
      1 / 2 := by
    rw [Game.coe_succProbability, domSepCombineLeftIdealGame, airomGame,
      Probability.PMF.bind_apply_toReal, ← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal,
      domSepCombineLeftIdealExp, domSepLeftDistAdv, twoPhaseProg, run_bind, run_sample, run_query,
      run_pure, pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique,
      Fintype.card_unique, Fintype.card_bool, e, Equiv.coe_fn_mk,
      Bool.false_eq_true, ↓reduceIte, decide_true, decide_false]
    norm_num
  rw [Game.coe_advantage, hreal, hideal]
  norm_num

/-- Closed `T = 1` distinguishing witness for `domSepCombineLeftRealGame` and
`domSepCombineLeftIdealGame`: advantage `3 / 8 >= 1 / 4`. -/
private example :
    domSepLeftDistAdv.IsQueryBounded 1 ∧
    (1 / 4 : ℝ) ≤ (Game.advantage
      (domSepCombineLeftRealGame domSepLeftDistAdv)
      (domSepCombineLeftIdealGame domSepLeftDistAdv) : ℝ) :=
  ⟨domSepLeftDistAdv_isQueryBounded, domSepLeftDistAdv_adv_ge⟩

/-- Closed `T = 1` distinguishing witness for `domSepCombineRightRealGame` and
`domSepCombineRightIdealGame` via key-swap symmetry. -/
private example :
    let A := reindexAdversary domSepCombineSwapEquiv.symm domSepLeftDistAdv
    A.IsQueryBounded 1 ∧
    (1 / 4 : ℝ) ≤ (Game.advantage
      (domSepCombineRightRealGame A)
      (domSepCombineRightIdealGame A) : ℝ) := by
  intro A
  refine ⟨isQueryBounded_reindexAdversary domSepCombineSwapEquiv.symm
    domSepLeftDistAdv_isQueryBounded, ?_⟩
  have heq := domSepRight_adv_eq_left A
  rw [show A = reindexAdversary domSepCombineSwapEquiv.symm domSepLeftDistAdv from rfl,
    reindexAdversary_symm_cancel domSepCombineSwapEquiv] at heq
  rw [heq]
  exact domSepLeftDistAdv_adv_ge

/-- Closed `T = 1` concrete `BF-ROM` and `S = 0` pure-ROM positive-bound witnesses. -/
private example :
    let O : BitFixingOracle (DualPrfDomain (BitString 8) (BitString 8) Bool) (BitString 8) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ _ => false }
    let B (c : BitString 8 × Option (Unit × BitString 8)) :
        ProbOracleComp (fun _ : DualPrfDomain (BitString 8) (BitString 8) Bool => BitString 8)
          ((Bool × Unit) ⊕ Bool) :=
      match c.2 with
      | none => ProbOracleComp.query (c.1, fun _ => false, false) >>= fun _ =>
          pure (Sum.inl (false, ()))
      | some _ => pure (Sum.inr false)
    (Game.advantage (bfromGame O (saltedDualPrfLeftRealExp 2) B)
      (bfromGame O (saltedDualPrfLeftRandExp 2) B) : ℝ) ≤ 4 / 65536 + 3 / 256 := by
  intro O B
  refine (bfrom_saltedDualPrfLeft_le (T := 1) O B fun c => by
    dsimp only [B]
    cases c.2 with
    | none => exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    | some _ => exact .pure _ 1).trans_eq ?_
  simp [BitString]
  norm_num

private example :
    let A : AIROMAdversary (DualPrfDomain (BitString 8) (BitString 8) (BitString 8))
        (BitString 8) 0 (BitString 8 × Option (Unit × BitString 8))
        ((BitString 8 × Unit) ⊕ Bool) :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ c =>
          match c.2 with
          | none => ProbOracleComp.query (c.1, fun _ => false, fun _ => false) >>= fun _ =>
              pure (Sum.inl (fun _ => false, ()))
          | some _ => pure (Sum.inr false) }
    (Game.advantage (dualPrfCombineLeftRealGame A) (dualPrfCombineLeftIdealGame A) : ℝ) ≤
      2 / 256 := by
  intro A
  refine (airom_dualPrfCombineLeft_zero_le (T := 1) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ c => by
      dsimp only [A]
      cases c.2 with
      | none => exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
      | some _ => exact .pure _ 1)).trans_eq ?_
  simp [BitString]

/-- Closed `T = 1` asymptotic `Negligible` non-vacuity witnesses for left-key PRF, right-key PRF,
direct combiner, and domain-separated combiner. -/
private example {State : ℕ → Type}
    (A : ∀ n, AIROMAdversary (DualPrfDomain (BitString n) (BitString n) (BitString n))
      (BitString n) (2 ^ n) (BitString n × Option (State n × BitString n))
      ((BitString n × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded 1) :
    Negligible (fun n => Game.advantage (saltedDualPrfLeftRealGame n (A n))
      (saltedDualPrfLeftRandGame n (A n))) ∧
    Negligible (fun n => Game.advantage (saltedDualPrfRightRealGame n (A n))
      (saltedDualPrfRightRandGame n (A n))) ∧
    Negligible (fun n => Game.advantage (dualPrfCombineLeftRealGame (A n))
      (dualPrfCombineLeftIdealGame (A n))) ∧
    Negligible (fun n => Game.advantage (dualPrfCombineRightRealGame (A n))
      (dualPrfCombineRightIdealGame (A n))) :=
  ⟨negligible_airom_saltedDualPrfLeft .id (.const 1) negligible_bitString_two_pow
      (.of_forall fun n => by simp [BitString]) A hA,
   negligible_airom_saltedDualPrfRight .id (.const 1) negligible_bitString_two_pow
      (.of_forall fun n => by simp [BitString]) A hA,
   negligible_airom_dualPrfCombineLeft (.const 1) negligible_bitString_two_pow
      (.of_forall fun n => by simp [BitString]) A hA,
   negligible_airom_dualPrfCombineRight (.const 1) negligible_bitString_two_pow
      (.of_forall fun n => by simp [BitString]) A hA⟩

private example {State : ℕ → Type}
    (A : ∀ n, AIROMAdversary
      (DualPrfCombineDomain (BitString n) (BitString n) (BitString n) (BitString n) (BitString n))
      (BitString n) (2 ^ n) (BitString n × Option (State n × BitString n))
      (((BitString n × BitString n) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded 1) :
    Negligible (fun n => Game.advantage (domSepCombineLeftRealGame (A n))
      (domSepCombineLeftIdealGame (A n))) ∧
    Negligible (fun n => Game.advantage (domSepCombineRightRealGame (A n))
      (domSepCombineRightIdealGame (A n))) :=
  ⟨negligible_airom_domSepCombineLeft (.const 1) negligible_bitString_two_pow
      negligible_bitString_two_pow (.of_forall fun n => by simp [BitString])
      (.of_forall fun n => by simp [BitString]) A hA,
   negligible_airom_domSepCombineRight (.const 1) negligible_bitString_two_pow
      negligible_bitString_two_pow (.of_forall fun n => by simp [BitString])
      (.of_forall fun n => by simp [BitString]) A hA⟩

end Cslib.Crypto.AIROM.SaltedDualPRF
