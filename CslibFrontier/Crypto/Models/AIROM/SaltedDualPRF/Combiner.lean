/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.PRF
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible

/-!
# Robust Key-Combiner IND$ Security for Salted Dual-PRF

This module proves unconditional information-theoretic IND$ security for the direct dual-PRF key
combiner `saltedDualPrf H a k1 k2 = H (a, k1, k2)` in `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM`:

When either `k1` is uniform and independent (while `k2` is chosen adaptively by the adversary after
seeing `a`, advice `sigma`, and up to `T` oracle queries) or symmetrically `k2` is uniform and
independent (while `k1` is chosen adaptively), the combined key is indistinguishable from uniform
`Out`:

```
Adv_left(P, T) <= P / (|Salt| * |K1|) + (2 * T) / |K1|
```

and symmetrically with `|K2|`. Left-honest bounds follow as exact `q = 1` corollaries of
`PRF.lean`, and right-honest bounds delegate to left-honest bounds via `dualPrfSwapEquiv`.

## Main results

* `Cslib.Crypto.AIROM.SaltedDualPRF.run_twoPhaseProg_reindex`: reindexing helper for two-phase
  combiner programs (shared with `DomSepCombiner.lean`).
* `Cslib.Crypto.AIROM.SaltedDualPRF.bfrom_dualPrfCombineLeft_le`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.airom_dualPrfCombineLeft_exp_le`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.airom_dualPrfCombineLeft_zero_le`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.airom_dualPrfCombineLeft_le_sqrt`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.negligible_airom_dualPrfCombineLeft`: left-honest IND$ bounds.
* `Cslib.Crypto.AIROM.SaltedDualPRF.bfrom_dualPrfCombineRight_le`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.airom_dualPrfCombineRight_exp_le`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.airom_dualPrfCombineRight_zero_le`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.airom_dualPrfCombineRight_le_sqrt`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.negligible_airom_dualPrfCombineRight`: right-honest IND$ bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedDualPRF

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Shared Two-Phase Helpers -/

private theorem twoPhase_eq_prfLoop_one {D R X Salt State : Type} (a : Salt)
    (eval : X → ProbOracleComp (fun _ : D => R) R)
    (B : Salt × Option (State × R) → ProbOracleComp (fun _ : D => R) ((X × State) ⊕ Bool)) :
    twoPhaseProg a eval B = AdaptivePRF.saltedPrfLoop a eval B 1 none := by
  unfold twoPhaseProg AdaptivePRF.saltedPrfLoop
  refine congrArg (B (a, none) >>= ·) (funext fun resp => ?_)
  cases resp with
  | inr b => rfl
  | inl p =>
    refine congrArg (eval p.1 >>= ·) (funext fun y => ?_)
    rw [AdaptivePRF.saltedPrfLoop]
    refine congrArg (B (a, some (p.2, y)) >>= ·) (funext fun r => ?_)
    cases r <;> rfl

/-- Evaluating a reindexed `twoPhaseProg` against `H'` matches running the original program against
`H' . e.symm`. -/
public theorem run_twoPhaseProg_reindex {D D' R X Salt State : Type} (e : D' ≃ D) (a : Salt)
    (eval : X → ProbOracleComp (fun _ : D => R) R)
    (eval' : X → ProbOracleComp (fun _ : D' => R) R)
    (heval : ∀ x (H'' : D' → R), (eval' x).run (fun q => pure (H'' q)) =
      (eval x).run (fun q => pure (H'' (e.symm q))))
    (B : Salt × Option (State × R) → ProbOracleComp (fun _ : D => R) ((X × State) ⊕ Bool))
    (H' : D' → R) :
    (twoPhaseProg a eval' (reindexOnline e B)).run (fun q => pure (H' q)) =
      (twoPhaseProg a eval B).run (fun q => pure (H' (e.symm q))) := by
  unfold twoPhaseProg
  simp only [run_bind, run_reindexOnline e B]
  refine congrArg (_ >>= ·) (funext fun resp => ?_)
  cases resp with
  | inr _ => rfl
  | inl p =>
    dsimp only
    rw [run_bind, run_bind, heval p.1 H']
    refine congrArg (_ >>= ·) (funext fun y => ?_)
    rw [run_bind, run_bind, run_reindexOnline e B]
    refine congrArg (_ >>= ·) (funext fun r => ?_)
    cases r <;> rfl

/-! ### Direct `saltedDualPrf` Robust Key-Combiner IND$ Bounds -/

private theorem combineLeftReal_eval_eq {Salt K1 K2 Out State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K1] [Nonempty K1]
    (B : PrfOnline Salt K1 K2 K2 Out State)
    (H : DualPrfDomain Salt K1 K2 → Out) :
    ProbComp.eval ((dualPrfCombineLeftRealExp B).run fun x => pure (H x)) =
      ProbComp.eval ((saltedDualPrfLeftRealExp 1 B).run fun x => pure (H x)) := by
  unfold dualPrfCombineLeftRealExp saltedDualPrfLeftRealExp AdaptivePRF.saltedPrfRealExperiment
  simp_rw [fun a k1 => twoPhase_eq_prfLoop_one a (saltedDualPrfM a k1) B]

private theorem combineLeftIdeal_eval_eq {Salt K1 K2 Out State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K2] [DecidableEq K2] [Fintype Out] [Nonempty Out]
    (B : PrfOnline Salt K1 K2 K2 Out State)
    (H : DualPrfDomain Salt K1 K2 → Out) :
    ProbComp.eval ((dualPrfCombineLeftIdealExp B).run fun x => pure (H x)) =
      ProbComp.eval ((saltedDualPrfLeftRandExp 1 B).run fun x => pure (H x)) := by
  simp only [dualPrfCombineLeftIdealExp, saltedDualPrfLeftRandExp,
    AdaptivePRF.saltedPrfRandExperiment, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  symm
  simp_rw [← twoPhase_eq_prfLoop_one a]
  simp only [twoPhaseProg, run_bind, ProbComp.eval_bind]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun resp => ?_)
  cases resp with
  | inr b => simp [run_pure]
  | inl p =>
    simp only [run_bind, run_sample, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    rw [← Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : K2 => Out) p.1, PMF.bind_map]
    rfl

private theorem combineRightReal_reindex_eq {Salt K1 K2 Out State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K2] [Nonempty K2]
    (B : PrfOnline Salt K1 K2 K1 Out State)
    (H' : DualPrfDomain Salt K2 K1 → Out) :
    ProbComp.eval ((dualPrfCombineLeftRealExp (dualPrfSwapOnline B)).run fun x => pure (H' x)) =
      ProbComp.eval ((dualPrfCombineRightRealExp B).run
        fun x => pure (H' (dualPrfSwapEquiv.symm x))) := by
  simp only [dualPrfCombineLeftRealExp, dualPrfCombineRightRealExp, dualPrfSwapOnline,
    run_bind, run_sample]
  congr 1
  refine congrArg (_ >>= ·) (funext fun (a : Salt) =>
    congrArg (_ >>= ·) (funext fun (k2 : K2) =>
      run_twoPhaseProg_reindex dualPrfSwapEquiv a (fun k1 => saltedDualPrfM a k1 k2)
        (saltedDualPrfM a k2) (fun _ _ => by simp [saltedDualPrfM, dualPrfSwapEquiv, run_query])
        B H'))

private theorem combineRightIdeal_reindex_eq {Salt K1 K2 Out State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Out] [Nonempty Out]
    (B : PrfOnline Salt K1 K2 K1 Out State)
    (H' : DualPrfDomain Salt K2 K1 → Out) :
    ProbComp.eval ((dualPrfCombineLeftIdealExp (dualPrfSwapOnline B)).run fun x => pure (H' x)) =
      ProbComp.eval ((dualPrfCombineRightIdealExp B).run
        fun x => pure (H' (dualPrfSwapEquiv.symm x))) := by
  simp only [dualPrfCombineLeftIdealExp, dualPrfCombineRightIdealExp, dualPrfSwapOnline,
    run_bind, run_sample]
  congr 1
  refine congrArg (_ >>= ·) (funext fun (a : Salt) =>
    run_twoPhaseProg_reindex dualPrfSwapEquiv a (fun _ => ProbOracleComp.sample ($ᵗ Out))
      (fun _ => ProbOracleComp.sample ($ᵗ Out)) (fun _ _ => by simp [run_sample]) B H')

section DirectCombine

variable {Salt K1 K2 Out State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K1] [Nonempty K1] [DecidableEq K1]
  [Fintype K2] [Nonempty K2] [DecidableEq K2]
  [Fintype Out] [Nonempty Out]

omit [Nonempty K2] in
private theorem combineLeft_bfrom_eq {P : ℕ}
    (O : BitFixingOracle (DualPrfDomain Salt K1 K2) Out P)
    (B : PrfOnline Salt K1 K2 K2 Out State) :
    bfromGame O dualPrfCombineLeftRealExp B = bfromGame O (saltedDualPrfLeftRealExp 1) B ∧
    bfromGame O dualPrfCombineLeftIdealExp B = bfromGame O (saltedDualPrfLeftRandExp 1) B :=
  ⟨congrArg (PMF.bind O.toPMF) (funext fun H => combineLeftReal_eval_eq B H),
   congrArg (PMF.bind O.toPMF) (funext fun H => combineLeftIdeal_eval_eq B H)⟩

omit [Nonempty K2] in
private theorem combineLeft_airom_eq {S : ℕ}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K2 × State) ⊕ Bool)) :
    dualPrfCombineLeftRealGame A = saltedDualPrfLeftRealGame 1 A ∧
    dualPrfCombineLeftIdealGame A = saltedDualPrfLeftRandGame 1 A :=
  ⟨congrArg (PMF.bind _) (funext fun H => combineLeftReal_eval_eq (A.online (A.preprocess H)) H),
   congrArg (PMF.bind _) (funext fun H => combineLeftIdeal_eval_eq (A.online (A.preprocess H)) H)⟩

omit [Nonempty K2] in
/-- **BF-ROM Left-Honest Key-Combiner IND$ Bound.** Holds unconditionally for all `P, T : Nat`. -/
public theorem bfrom_dualPrfCombineLeft_le {P T : ℕ}
    (O : BitFixingOracle (DualPrfDomain Salt K1 K2) Out P)
    (B : PrfOnline Salt K1 K2 K2 Out State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O dualPrfCombineLeftRealExp B)
      (bfromGame O dualPrfCombineLeftIdealExp B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K1 : ℝ)) +
        ((2 * T : ℕ) : ℝ) / (Fintype.card K1 : ℝ) := by
  obtain ⟨hr, hi⟩ := combineLeft_bfrom_eq O B
  rw [hr, hi]
  exact bfrom_saltedDualPrfLeft_le (q := 1) O B hB

omit [Nonempty K2] in
/-- **AI-ROM Left-Honest Key-Combiner IND$ Bound (exponential form).** -/
public theorem airom_dualPrfCombineLeft_exp_le {S T P : ℕ}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K2 × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (dualPrfCombineLeftRealGame A) (dualPrfCombineLeftIdealGame A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K1 : ℝ)) +
        ((2 * T : ℕ) : ℝ) / (Fintype.card K1 : ℝ) +
      2 * (1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 1 : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) := by
  obtain ⟨hr, hi⟩ := combineLeft_airom_eq A
  rw [hr, hi]
  exact airom_saltedDualPrfLeft_exp_le (q := 1) A hA hP hslack

omit [Nonempty K2] in
/-- **Pure-ROM (`S = 0`) Left-Honest Key-Combiner IND$ Bound.** -/
public theorem airom_dualPrfCombineLeft_zero_le {T : ℕ}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out 0
      (Salt × Option (State × Out)) ((K2 × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) :
    (Game.advantage (dualPrfCombineLeftRealGame A) (dualPrfCombineLeftIdealGame A) : ℝ) ≤
      ((2 * T : ℕ) : ℝ) / (Fintype.card K1 : ℝ) := by
  obtain ⟨hr, hi⟩ := combineLeft_airom_eq A
  rw [hr, hi]
  exact airom_saltedDualPrfLeft_zero_le (q := 1) A hA

omit [Nonempty K2] in
/-- **Balanced Square-Root `AI-ROM` Left-Honest Key-Combiner IND$ Bound.** -/
public theorem airom_dualPrfCombineLeft_le_sqrt {S T : ℕ}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K2 × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := ((2 * T + 1 : ℕ) : ℝ)
    let SK1 : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K1 : ℝ)
    (Game.advantage (dualPrfCombineLeftRealGame A) (dualPrfCombineLeftIdealGame A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK1) +
        1 / SK1 + ((2 * T : ℕ) : ℝ) / (Fintype.card K1 : ℝ) + (2 : ℝ) ^ (-slack) := by
  obtain ⟨hr, hi⟩ := combineLeft_airom_eq A
  rw [hr, hi]
  exact airom_saltedDualPrfLeft_le_sqrt (q := 1) A hA hslack

omit [Nonempty K1] in
/-- Key-swap equality reducing right-honest combiner advantage to left-honest advantage. -/
public theorem airom_combineRight_adv_eq_left {S : ℕ}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K1 × State) ⊕ Bool)) :
    Game.advantage (dualPrfCombineRightRealGame A) (dualPrfCombineRightIdealGame A) =
      Game.advantage (dualPrfCombineLeftRealGame (dualPrfSwapAdversary A))
        (dualPrfCombineLeftIdealGame (dualPrfSwapAdversary A)) := by
  rw [dualPrfCombineRightRealGame, dualPrfCombineRightIdealGame,
      airomGame_reindex_eq dualPrfSwapEquiv _ _ A (fun σ => combineRightReal_reindex_eq _),
      airomGame_reindex_eq dualPrfSwapEquiv _ _ A (fun σ => combineRightIdeal_reindex_eq _)]
  rfl

omit [Nonempty K1] in
/-- **BF-ROM Right-Honest Key-Combiner IND$ Bound.** Proved by key-swap symmetry. -/
public theorem bfrom_dualPrfCombineRight_le {P T : ℕ}
    (O : BitFixingOracle (DualPrfDomain Salt K1 K2) Out P)
    (B : PrfOnline Salt K1 K2 K1 Out State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O dualPrfCombineRightRealExp B)
      (bfromGame O dualPrfCombineRightIdealExp B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K2 : ℝ)) +
        ((2 * T : ℕ) : ℝ) / (Fintype.card K2 : ℝ) := by
  rw [bfromGame_reindex_eq dualPrfSwapEquiv O _ _ B (dualPrfSwapOnline B)
        (combineRightReal_reindex_eq B),
      bfromGame_reindex_eq dualPrfSwapEquiv O _ _ B (dualPrfSwapOnline B)
        (combineRightIdeal_reindex_eq B)]
  exact bfrom_dualPrfCombineLeft_le (O.reindex dualPrfSwapEquiv) (dualPrfSwapOnline B)
    (isQueryBounded_reindexOnline dualPrfSwapEquiv hB)

omit [Nonempty K1] in
/-- **AI-ROM Right-Honest Key-Combiner IND$ Bound (exponential form).** -/
public theorem airom_dualPrfCombineRight_exp_le {S T P : ℕ}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K1 × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (dualPrfCombineRightRealGame A) (dualPrfCombineRightIdealGame A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K2 : ℝ)) +
        ((2 * T : ℕ) : ℝ) / (Fintype.card K2 : ℝ) +
      2 * (1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 1 : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) := by
  rw [airom_combineRight_adv_eq_left]
  exact airom_dualPrfCombineLeft_exp_le (dualPrfSwapAdversary A)
    (isQueryBounded_reindexAdversary dualPrfSwapEquiv hA) hP hslack

omit [Nonempty K1] in
/-- **Pure-ROM (`S = 0`) Right-Honest Key-Combiner IND$ Bound.** -/
public theorem airom_dualPrfCombineRight_zero_le {T : ℕ}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out 0
      (Salt × Option (State × Out)) ((K1 × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) :
    (Game.advantage (dualPrfCombineRightRealGame A) (dualPrfCombineRightIdealGame A) : ℝ) ≤
      ((2 * T : ℕ) : ℝ) / (Fintype.card K2 : ℝ) := by
  rw [airom_combineRight_adv_eq_left]
  exact airom_dualPrfCombineLeft_zero_le (dualPrfSwapAdversary A)
    (isQueryBounded_reindexAdversary dualPrfSwapEquiv hA)

omit [Nonempty K1] in
/-- **Balanced Square-Root `AI-ROM` Right-Honest Key-Combiner IND$ Bound.** -/
public theorem airom_dualPrfCombineRight_le_sqrt {S T : ℕ}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K1 × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := ((2 * T + 1 : ℕ) : ℝ)
    let SK2 : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K2 : ℝ)
    (Game.advantage (dualPrfCombineRightRealGame A) (dualPrfCombineRightIdealGame A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK2) +
        1 / SK2 + ((2 * T : ℕ) : ℝ) / (Fintype.card K2 : ℝ) + (2 : ℝ) ^ (-slack) := by
  rw [airom_combineRight_adv_eq_left]
  exact airom_dualPrfCombineLeft_le_sqrt (dualPrfSwapAdversary A)
    (isQueryBounded_reindexAdversary dualPrfSwapEquiv hA) hslack

end DirectCombine

/-- **Sharp Asymptotic `AI-ROM` Left-Honest Key-Combiner IND$ Security.** -/
public theorem negligible_airom_dualPrfCombineLeft
    {Salt K1 K2 Out State : ℕ → Type} {S T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K1 n)] [∀ n, Nonempty (K1 n)] [∀ n, DecidableEq (K1 n)]
    [∀ n, Fintype (K2 n)] [∀ n, DecidableEq (K2 n)]
    [∀ n, Fintype (Out n)] [∀ n, Nonempty (Out n)]
    (hT : PolynomiallyBounded T)
    (hSK1 : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K1 n) : ℝ≥0))))
    (hK1 : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K1 n))
    (A : ∀ n, AIROMAdversary (DualPrfDomain (Salt n) (K1 n) (K2 n)) (Out n) (S n)
      (Salt n × Option (State n × Out n)) ((K2 n × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (dualPrfCombineLeftRealGame (A n))
      (dualPrfCombineLeftIdealGame (A n))) := by
  have heq : (fun n => Game.advantage (dualPrfCombineLeftRealGame (A n))
        (dualPrfCombineLeftIdealGame (A n))) =
      (fun n => Game.advantage (saltedDualPrfLeftRealGame 1 (A n))
        (saltedDualPrfLeftRandGame 1 (A n))) := funext fun n => by
    obtain ⟨hr, hi⟩ := combineLeft_airom_eq (A n)
    rw [hr, hi]
  rw [heq]
  exact negligible_airom_saltedDualPrfLeft (.const 1) hT hSK1 hK1 A hA

/-- **Sharp Asymptotic `AI-ROM` Right-Honest Key-Combiner IND$ Security.** -/
public theorem negligible_airom_dualPrfCombineRight
    {Salt K1 K2 Out State : ℕ → Type} {S T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K1 n)] [∀ n, DecidableEq (K1 n)]
    [∀ n, Fintype (K2 n)] [∀ n, Nonempty (K2 n)] [∀ n, DecidableEq (K2 n)]
    [∀ n, Fintype (Out n)] [∀ n, Nonempty (Out n)]
    (hT : PolynomiallyBounded T)
    (hSK2 : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K2 n) : ℝ≥0))))
    (hK2 : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K2 n))
    (A : ∀ n, AIROMAdversary (DualPrfDomain (Salt n) (K1 n) (K2 n)) (Out n) (S n)
      (Salt n × Option (State n × Out n)) ((K1 n × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (dualPrfCombineRightRealGame (A n))
      (dualPrfCombineRightIdealGame (A n))) := by
  have heq : (fun n => Game.advantage (dualPrfCombineRightRealGame (A n))
        (dualPrfCombineRightIdealGame (A n))) =
      (fun n => Game.advantage (dualPrfCombineLeftRealGame (dualPrfSwapAdversary (A n)))
        (dualPrfCombineLeftIdealGame (dualPrfSwapAdversary (A n)))) :=
    funext fun n => airom_combineRight_adv_eq_left (A n)
  rw [heq]
  exact negligible_airom_dualPrfCombineLeft hT hSK2 hK2 (fun n => dualPrfSwapAdversary (A n))
    (fun n => isQueryBounded_reindexAdversary dualPrfSwapEquiv (hA n))

end Cslib.Crypto.AIROM.SaltedDualPRF
