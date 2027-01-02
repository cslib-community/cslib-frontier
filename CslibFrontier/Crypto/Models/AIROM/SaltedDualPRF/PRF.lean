/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Adaptive Left-Key and Right-Key PRF Bounds for Salted Dual-PRF

This module proves unconditional information-theoretic adaptive `q`-query PRF distinguishing bounds
for `saltedDualPrf H a k1 k2 = H (a, k1, k2)` in both `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM`.
Because each evaluation makes a single direct random-oracle call, there is no birthday loss:

```
Adv(P, T) <= P / (|Salt| * |K1|) + ((q + 1) * T) / |K1|
```

for left-key security, and symmetrically with `|K2|` for right-key security. All right-key theorems
are proved by delegating to the left-key theorems through the key-swap equivalence
`dualPrfSwapEquiv` and `ProbOracleComp.simulate`, with zero proof duplication.

## Main results

* `Cslib.Crypto.AIROM.SaltedDualPRF.bfrom_saltedDualPrfLeft_le`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.airom_saltedDualPrfLeft_exp_le`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.airom_saltedDualPrfLeft_le`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.airom_saltedDualPrfLeft_zero_le`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.airom_saltedDualPrfLeft_le_sqrt`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.negligible_airom_saltedDualPrfLeft`: left-key PRF bounds.
* `Cslib.Crypto.AIROM.SaltedDualPRF.bfrom_saltedDualPrfRight_le`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.airom_saltedDualPrfRight_exp_le`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.airom_saltedDualPrfRight_le`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.airom_saltedDualPrfRight_zero_le`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.airom_saltedDualPrfRight_le_sqrt`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.negligible_airom_saltedDualPrfRight`: right-key PRF bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedDualPRF

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Reindexing Equivalence Bridge -/

section ReindexBridge

private theorem run_simulate_equiv {D D' R α : Type} (e : D' ≃ D)
    (p : ProbOracleComp (fun _ : D => R) α) (H' : D' → R) :
    (ProbOracleComp.simulate (fun q => ProbOracleComp.query (e.symm q)) p).run
        (fun q => pure (H' q)) =
      p.run (fun q => pure (H' (e.symm q))) := by
  let h : (q : D) → ProbOracleComp (fun _ : D' => R) R :=
    fun q => ProbOracleComp.query (e.symm q)
  change (ProbOracleComp.simulate h p).run (fun q => pure (H' q)) = _
  induction p with
  | pure a => simp [ProbOracleComp.simulate]
  | liftBind q cont ih =>
    rw [show PFunctor.FreeM.liftBind q cont = (OracleComp.query q >>= cont) from rfl,
      ProbOracleComp.simulate_bind, run_bind, run_bind]
    cases q with
    | inl m =>
      have hq : ProbOracleComp.simulate h (OracleComp.query (Sum.inl m)) =
          OracleComp.query (Sum.inl m) := by
        rw [ProbOracleComp.simulate, OracleComp.substitute_query]
        change sample (ProbComp.unifFin m) = _
        rw [sample_eq_liftLeft, ProbComp.unifFin, OracleComp.liftLeft_query]
      rw [hq]
      exact congrArg (OracleComp.query m >>= ·) (funext ih)
    | inr r =>
      have hq : ProbOracleComp.simulate h (OracleComp.query (Sum.inr r)) =
          ProbOracleComp.query (e.symm r) := by
        rw [ProbOracleComp.simulate, OracleComp.substitute_query]
      rw [hq]
      simp only [run_query, pure_bind]
      exact ih (H' (e.symm r))

/-- Evaluating a domain-reindexed program against `H'` matches running the original program against
`H' . e.symm`. -/
public theorem run_reindexOnline {D D' R γ α : Type} (e : D' ≃ D)
    (B : γ → ProbOracleComp (fun _ : D => R) α) (c : γ) (H' : D' → R) :
    (reindexOnline e B c).run (fun q => pure (H' q)) =
      (B c).run (fun q => pure (H' (e.symm q))) :=
  run_simulate_equiv e (B c) H'

/-- Running `saltedPrfLoop` with reindexed online distinguisher matches running against
`H' . e.symm`. -/
public theorem run_saltedPrfLoop_reindex {D D' R Salt X State : Type} (e : D' ≃ D) (a : Salt)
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

/-- Reindexing a `BitFixingOracle` preserves `bfromGame` when the experiment evaluation commutes
with `e.symm`. -/
public theorem bfromGame_reindex_eq {D D' R γ α γ' α' : Type} {P : ℕ}
    [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    [Fintype R] [Nonempty R]
    (e : D' ≃ D) (O : BitFixingOracle D R P)
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (exp' : (γ' → ProbOracleComp (fun _ : D' => R) α') → ProbOracleComp (fun _ : D' => R) Bool)
    (B : γ → ProbOracleComp (fun _ : D => R) α)
    (B' : γ' → ProbOracleComp (fun _ : D' => R) α')
    (heq : ∀ H' : D' → R,
      ProbComp.eval ((exp' B').run fun q => pure (H' q)) =
        ProbComp.eval ((exp B).run fun q => pure (H' (e.symm q)))) :
    bfromGame O exp B = bfromGame (O.reindex e) exp' B' := by
  classical
  have hsum : ∀ b : Bool,
      (∑ H : D → R, (O.toPMF H).toReal *
          (ProbComp.eval ((exp B).run fun q => pure (H q)) b).toReal) =
        ∑ H' : D' → R, ((O.reindex e).toPMF H').toReal *
          (ProbComp.eval ((exp' B').run fun q => pure (H' q)) b).toReal := fun b =>
    (O.sum_toReal_reindex e _).trans <| Finset.sum_congr rfl fun H' _ => by
      simp only [Function.comp_apply, ← heq H']
  refine PMF.ext fun b => ?_
  have hr := hsum b
  have htoReal : (bfromGame O exp B b).toReal = (bfromGame (O.reindex e) exp' B' b).toReal := by
    simpa only [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal] using hr
  have hfin1 : bfromGame O exp B b ≠ ⊤ := PMF.apply_ne_top _ _
  have hfin2 : bfromGame (O.reindex e) exp' B' b ≠ ⊤ := PMF.apply_ne_top _ _
  exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp htoReal

/-- Reindexing an `AIROMAdversary` preserves `airomGame` when the experiment evaluation commutes
with `e.symm`. -/
public theorem airomGame_reindex_eq {D D' R γ α : Type} {S : ℕ}
    [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    [Fintype R] [Nonempty R]
    (e : D' ≃ D)
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (exp' : (γ → ProbOracleComp (fun _ : D' => R) α) → ProbOracleComp (fun _ : D' => R) Bool)
    (A : AIROMAdversary D R S γ α)
    (heq : ∀ (σ : BitString S) (H' : D' → R),
      ProbComp.eval ((exp' (reindexOnline e (A.online σ))).run fun q => pure (H' q)) =
        ProbComp.eval ((exp (A.online σ)).run fun q => pure (H' (e.symm q)))) :
    airomGame exp A = airomGame exp' (reindexAdversary e A) := by
  let eqv : (D' → R) ≃ (D → R) := Equiv.arrowCongr e (Equiv.refl R)
  have hmap : (uniformOracle D' R).map eqv = uniformOracle D R := by
    simpa [uniformOracle] using Probability.PMF.uniformOfFintype_map_equiv eqv
  simp only [airomGame, reindexAdversary]
  rw [← hmap, PMF.bind_map]
  exact congrArg (PMF.bind (uniformOracle D' R)) (funext fun H' => (heq _ H').symm)

private theorem rightRealExp_reindex_eq {Salt K1 K2 Out State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K2] [Nonempty K2] (q : ℕ)
    (B : PrfOnline Salt K1 K2 K1 Out State) (H' : DualPrfDomain Salt K2 K1 → Out) :
    ProbComp.eval ((saltedDualPrfLeftRealExp q (dualPrfSwapOnline B)).run
        fun x => pure (H' x)) =
      ProbComp.eval ((saltedDualPrfRightRealExp q B).run
        fun x => pure (H' (dualPrfSwapEquiv.symm x))) := by
  simp only [saltedDualPrfLeftRealExp, saltedDualPrfRightRealExp,
    AdaptivePRF.saltedPrfRealExperiment, dualPrfSwapOnline, run_bind, run_sample]
  congr 1
  refine congrArg (_ >>= ·) (funext fun (a : Salt) =>
    congrArg (_ >>= ·) (funext fun (k2 : K2) =>
      run_saltedPrfLoop_reindex dualPrfSwapEquiv a (fun x => saltedDualPrfM a x k2)
        (saltedDualPrfM a k2) (fun _ _ => by simp [saltedDualPrfM, dualPrfSwapEquiv, run_query])
        B H' q none))

private theorem rightRandExp_reindex_eq {Salt K1 K2 Out State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K1] [DecidableEq K1]
    [Fintype Out] [Nonempty Out] (q : ℕ)
    (B : PrfOnline Salt K1 K2 K1 Out State) (H' : DualPrfDomain Salt K2 K1 → Out) :
    ProbComp.eval ((saltedDualPrfLeftRandExp q (dualPrfSwapOnline B)).run
        fun x => pure (H' x)) =
      ProbComp.eval ((saltedDualPrfRightRandExp q B).run
        fun x => pure (H' (dualPrfSwapEquiv.symm x))) := by
  simp only [saltedDualPrfLeftRandExp, saltedDualPrfRightRandExp,
    AdaptivePRF.saltedPrfRandExperiment, dualPrfSwapOnline, run_bind, run_sample]
  congr 1
  refine congrArg (_ >>= ·) (funext fun (a : Salt) =>
    congrArg (_ >>= ·) (funext fun (rf : K1 → Out) =>
      run_saltedPrfLoop_reindex dualPrfSwapEquiv a (fun x => pure (rf x))
        (fun x => pure (rf x)) (fun _ _ => by simp [run_pure]) B H' q none))

end ReindexBridge

/-! ### Left-Key Adaptive PRF Bounds (`BF-ROM`, `AI-ROM`, Pure-ROM, Asymptotic) -/

section LeftPRF

variable {Salt K1 K2 Out State : Type}

private theorem eval_leftLoop_plant_eq_pure [DecidableEq Salt] [DecidableEq K1]
    (a : Salt) (k1 : K1) (H : DualPrfDomain Salt K1 K2 → Out) (f : K2 → Out)
    (B : PrfOnline Salt K1 K2 K2 Out State) :
    ∀ (r : ℕ) (st : Option (State × Out)),
      let H' := plantOracle a k1 H f
      ProbComp.eval ((AdaptivePRF.saltedPrfLoop a (saltedDualPrfM a k1) B r st).run
          fun x => pure (H' x)) =
        ProbComp.eval ((AdaptivePRF.saltedPrfLoop a (fun x => pure (f x)) B r st).run
          fun x => pure (H' x))
  | r, st => by
    dsimp only
    unfold AdaptivePRF.saltedPrfLoop
    simp only [run_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    match resp, r with
    | .inr _, _ | .inl _, 0 => rfl
    | .inl p, r' + 1 =>
      have hpt : plantOracle a k1 H f (a, k1, p.1) = f p.1 := by simp [plantOracle]
      simpa only [saltedDualPrfM, run_bind, run_query, run_pure, pure_bind, hpt] using
        eval_leftLoop_plant_eq_pure a k1 H f B r' (some (p.2, f p.1))

private def leftKeyProj [DecidableEq Salt] (a : Salt) :
    DualPrfDomain Salt K1 K2 → Option K1
  | (a', k1, _) => if a' = a then some k1 else none

/-- **BF-ROM Left-Key Adaptive Dual-PRF Bound.** Holds unconditionally for all `P, q, T : Nat`
with zero birthday loss. -/
public theorem bfrom_saltedDualPrfLeft_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K1] [Nonempty K1] [DecidableEq K1]
    [Fintype K2] [DecidableEq K2]
    [Fintype Out] [Nonempty Out]
    {P q T : ℕ} (O : BitFixingOracle (DualPrfDomain Salt K1 K2) Out P)
    (B : PrfOnline Salt K1 K2 K2 Out State)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedDualPrfLeftRealExp q) B)
      (bfromGame O (saltedDualPrfLeftRandExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K1 : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K1 : ℝ) := by
  let blind (a : Salt) (f : K2 → Out) :=
    AdaptivePRF.saltedPrfLoop a (fun x => pure (f x)) B q none
  let ideal (a : Salt) :=
    ProbOracleComp.sample ($ᵗ (K2 → Out)) >>= fun rf => blind a rf
  have hreal_eq : bfromGame O (saltedDualPrfLeftRealExp q) B =
      evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let k1 ← ProbOracleComp.sample ($ᵗ K1)
        AdaptivePRF.saltedPrfLoop a (saltedDualPrfM a k1) B q none) := rfl
  have hrand_eq : bfromGame O (saltedDualPrfLeftRandExp q) B =
      evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        ideal a) := rfl
  rw [hreal_eq, hrand_eq, bfrom_salted_adv_eq_avg]
  refine (bfrom_slice_avg_le O
    (fun a k1 H => Pr[(AdaptivePRF.saltedPrfLoop a (saltedDualPrfM a k1) B q none).run
      fun x => pure (H x)])
    (fun a H f => Pr[(blind a f).run fun x => pure (H x)])
    (fun a k1 H f => predHitProb H (fun x => decide (leftKeyProj a x = some k1)) (blind a f))
    (fun a H => Pr[(ideal a).run fun x => pure (H x)])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (budget := (((q + 1) * T : ℕ) : ℝ)) (err := 0)
    (fun a k1 H f => by
      rw [show Pr[(AdaptivePRF.saltedPrfLoop a (saltedDualPrfM a k1) B q none).run
            fun x => pure (plantOracle a k1 H f x)] =
          Pr[(blind a f).run fun x => pure (plantOracle a k1 H f x)] from
        congrArg (fun μ => (μ true).toReal) (eval_leftLoop_plant_eq_pure a k1 H f B q none)]
      exact abs_run_agree_sub_le (plantOracle a k1 H f) H
        (fun x => decide (leftKeyProj a x = some k1)) (fun x hx => by
          rcases x with ⟨a', k1', k2'⟩
          by_cases h : a' = a ∧ k1' = k1
          · simp [leftKeyProj, h.1, h.2] at hx
          · simp [plantOracle, h]) (blind a f))
    (fun a H f => sum_predHitProb_le H (leftKeyProj a) <| by
      simpa using AdaptivePRF.isQueryBounded_saltedPrfLoop (cf := 0) a
        (fun _ => .pure _ 0) hB q none)
    (fun a H => by
      simp only [ideal, run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
        uniformOracle, sub_self, abs_zero, le_rfl])).trans_eq (add_zero _)

variable [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K1] [Nonempty K1] [DecidableEq K1]
  [Fintype K2] [Nonempty K2] [DecidableEq K2]
  [Fintype Out] [Nonempty Out]

omit [Nonempty K2] in
/-- **AI-ROM Left-Key Adaptive Dual-PRF Bound (exponential form).** Valid for all `1 <= P` and
`0 < slack`. -/
public theorem airom_saltedDualPrfLeft_exp_le {S q T P : ℕ}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K2 × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedDualPrfLeftRealGame q A) (saltedDualPrfLeftRandGame q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K1 : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K1 : ℝ) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedDualPrfLeftRealExp q) (saltedDualPrfLeftRandExp q)
    (fun _ hB => isQueryBounded_saltedDualPrfLeftRealExp hB)
    (fun _ hB => (isQueryBounded_saltedDualPrfLeftRandExp hB).mono (Nat.le_add_right _ _))
    A hA hP hslack fun O σ => bfrom_saltedDualPrfLeft_le O (A.online σ) (hA.online_bounded σ)

omit [Nonempty K2] in
/-- **AI-ROM Left-Key Adaptive Dual-PRF Bound (linear form).** Valid for all `1 <= P` and
`0 < slack`. -/
public theorem airom_saltedDualPrfLeft_le {S q T P : ℕ}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K2 × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedDualPrfLeftRealGame q A) (saltedDualPrfLeftRandGame q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K1 : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K1 : ℝ) +
      2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-slack) := by
  have h1 := airom_saltedDualPrfLeft_exp_le (q := q) (P := P) A hA hP hslack
  have h2 := Real.add_one_le_exp
    (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ)))
  have h3 : 2 * (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ)) =
      2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ) := by ring
  linarith

omit [Nonempty K2] in
/-- **Pure-ROM (`S = 0`) Left-Key Adaptive Dual-PRF Bound.** Junk-free corollary with no
presampling budget `P` or failure `slack` and no salt-size overhead. -/
public theorem airom_saltedDualPrfLeft_zero_le {q T : ℕ}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out 0
      (Salt × Option (State × Out)) ((K2 × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedDualPrfLeftRealGame q A) (saltedDualPrfLeftRandGame q A) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K1 : ℝ) := by
  let v₀ : DualPrfDomain Salt K1 K2 → Out := fun _ => Classical.choice ‹Nonempty Out›
  let O0 : BitFixingOracle (DualPrfDomain Salt K1 K2) Out 0 := ⟨∅, le_rfl, v₀⟩
  rw [saltedDualPrfLeftRealGame, saltedDualPrfLeftRandGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0]
  simpa using bfrom_saltedDualPrfLeft_le (P := 0) (q := q) O0 (A.online Fin.elim0)
    (hA.online_bounded Fin.elim0)

omit [Nonempty K2] in
/-- **Balanced Square-Root `AI-ROM` Left-Key Adaptive Dual-PRF Bound.** Valid for all
`S, q, T : Nat` and `slack > 0` at the single balanced budget
`P* = max 1 (ceil (sqrt (((S + slack) * ((q + 1) * T + q)) * (|Salt| * |K1|))))`. -/
public theorem airom_saltedDualPrfLeft_le_sqrt {S q T : ℕ}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K2 × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := (((q + 1) * T + q : ℕ) : ℝ)
    let SK1 : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K1 : ℝ)
    (Game.advantage (saltedDualPrfLeftRealGame q A) (saltedDualPrfLeftRandGame q A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK1) +
        1 / SK1 + (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K1 : ℝ) + (2 : ℝ) ^ (-slack) := by
  have h := airom_sqrt_of_exp_le
    (adv := (Game.advantage (saltedDualPrfLeftRealGame q A) (saltedDualPrfLeftRandGame q A) : ℝ))
    (SK := (Fintype.card Salt : ℝ) * (Fintype.card K1 : ℝ))
    (num := ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ))
    (rest := (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K1 : ℝ))
    (slack := slack) (by positivity) (by positivity) fun P hP => by
      have hp := airom_saltedDualPrfLeft_exp_le (q := q) (P := P) A hA hP hslack
      have harg : Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ) =
          Real.log 2 * (((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ)) / (P : ℝ) := by ring
      rw [harg] at hp
      linarith
  linarith

end LeftPRF

/-- Algebraic single-step lift for sharp asymptotic dual-PRF security, splitting `S = 0` from
`1 <= S` so no lower bound on `|Salt|` is required. -/
public theorem dualPrf_asymp_step {S Texp Kcard Scard n : ℕ} {adv extra : ℝ}
    (hS_pos : 0 < Scard) (hK : 2 ^ n ≤ Kcard)
    (hzero : S = 0 → adv ≤ extra)
    (hsqrt : adv ≤ (1 + 2 * Real.log 2) *
        Real.sqrt (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) /
          ((Scard : ℝ) * (Kcard : ℝ))) +
      1 / ((Scard : ℝ) * (Kcard : ℝ)) + extra + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ 3 * Real.sqrt ((((n + 2) * Texp : ℕ) : ℝ) *
        ((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)))) +
      1 / (2 : ℝ) ^ n + extra + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  by_cases hS0 : S = 0
  · subst hS0
    have hz := hzero rfl
    have hnn1 : 0 ≤ 3 * Real.sqrt ((((n + 2) * Texp : ℕ) : ℝ) *
        ((0 : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)))) := by positivity
    have hnn2 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n := by positivity
    have hnn3 : (0 : ℝ) ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
    simpa only [Nat.cast_zero] using show _ ≤ _ by linarith
  · have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
    have hlog : 1 + 2 * Real.log 2 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos two_pos]
    have hSK_ge : (2 : ℝ) ^ n ≤ (Scard : ℝ) * (Kcard : ℝ) := by
      exact_mod_cast hK.trans (Nat.le_mul_of_pos_left _ hS_pos)
    have hrad : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) ≤
        (((n + 2) * Texp : ℕ) : ℝ) * ((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ))) := by
      have hslack_le : (S : ℝ) + ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * (S : ℝ) := by
        push_cast
        nlinarith
      calc _ ≤ (((n + 2 : ℕ) : ℝ) * (S : ℝ)) * (Texp : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) := by
            gcongr
        _ = _ := by
            push_cast
            ring
    have ht_sqrt := mul_le_mul hlog (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num)
    have ht1 : 1 / ((Scard : ℝ) * (Kcard : ℝ)) ≤ 1 / (2 : ℝ) ^ n := by gcongr
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hsqrt
    linarith

private theorem saltedDualPrfLeft_zero_of_eq
    {Salt K1 K2 Out State : Type} {S q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K1] [Nonempty K1] [DecidableEq K1]
    [Fintype K2] [DecidableEq K2]
    [Fintype Out] [Nonempty Out]
    (hS : S = 0)
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K2 × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedDualPrfLeftRealGame q A) (saltedDualPrfLeftRandGame q A) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K1 : ℝ) := by
  subst hS
  exact airom_saltedDualPrfLeft_zero_le A hA

/-- **Sharp Asymptotic `AI-ROM` Left-Key Adaptive Dual-PRF Security.** Requires only polynomially
bounded `(q, T)`, negligible `S n / (|Salt n| * |K1 n|)`, and eventually `2 ^ n <= |K1 n|` (no
size bound on `Salt n`, `K2 n`, or `Out n` is needed). -/
public theorem negligible_airom_saltedDualPrfLeft
    {Salt K1 K2 Out State : ℕ → Type} {S q T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K1 n)] [∀ n, Nonempty (K1 n)] [∀ n, DecidableEq (K1 n)]
    [∀ n, Fintype (K2 n)] [∀ n, DecidableEq (K2 n)]
    [∀ n, Fintype (Out n)] [∀ n, Nonempty (Out n)]
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK1 : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K1 n) : ℝ≥0))))
    (hK1 : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K1 n))
    (A : ∀ n, AIROMAdversary (DualPrfDomain (Salt n) (K1 n) (K2 n)) (Out n) (S n)
      (Salt n × Option (State n × Out n)) ((K2 n × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedDualPrfLeftRealGame (q n) (A n))
      (saltedDualPrfLeftRandGame (q n) (A n))) := by
  let poly1 : ℕ → ℕ := fun n => (n + 2) * ((q n + 1) * T n + q n)
  let poly2 : ℕ → ℕ := fun n => 1 + (q n + 1) * T n
  have hpoly1 : PolynomiallyBounded poly1 :=
    (PolynomiallyBounded.id.add (.const 2)).mul (((hq.add (.const 1)).mul hT).add hq)
  have hpoly2 : PolynomiallyBounded poly2 :=
    (PolynomiallyBounded.const 1).add ((hq.add (.const 1)).mul hT)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedDualPrfLeftRealGame (q n) (A n))
        (saltedDualPrfLeftRandGame (q n) (A n)) : ℝ) ≤
      3 * Real.sqrt ((poly1 n : ℝ) *
          ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K1 n) : ℝ)))) +
        (poly2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK1] with n hKn
    have hstep := dualPrf_asymp_step Fintype.card_pos hKn
      (fun h0 => saltedDualPrfLeft_zero_of_eq h0 (A n) (hA n))
      (airom_saltedDualPrfLeft_le_sqrt (q := q n) (A n) (hA n)
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity))
    have ht : (((q n + 1) * T n : ℕ) : ℝ) / (Fintype.card (K1 n) : ℝ) ≤
        (((q n + 1) * T n : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      gcongr
      exact_mod_cast hKn
    have hcomb : 1 / (2 : ℝ) ^ n + (((q n + 1) * T n : ℕ) : ℝ) / (2 : ℝ) ^ n =
        (poly2 n : ℝ) / (2 : ℝ) ^ n := by
      dsimp only [poly2]
      push_cast
      ring
    linarith
  have hSK1' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K1 n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK1
  negligible eventually hle

/-! ### Right-Key Adaptive PRF Bounds (Via Key-Swap Symmetry) -/

section RightPRF

variable {Salt K1 K2 Out State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K1] [Nonempty K1] [DecidableEq K1]
  [Fintype K2] [Nonempty K2] [DecidableEq K2]
  [Fintype Out] [Nonempty Out]

omit [Nonempty K1] in
/-- **BF-ROM Right-Key Adaptive Dual-PRF Bound.** Proved by key-swap reduction to
`bfrom_saltedDualPrfLeft_le`. -/
public theorem bfrom_saltedDualPrfRight_le {P q T : ℕ}
    (O : BitFixingOracle (DualPrfDomain Salt K1 K2) Out P)
    (B : PrfOnline Salt K1 K2 K1 Out State)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedDualPrfRightRealExp q) B)
      (bfromGame O (saltedDualPrfRightRandExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K2 : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K2 : ℝ) := by
  rw [bfromGame_reindex_eq dualPrfSwapEquiv O _ _ B (dualPrfSwapOnline B)
        (rightRealExp_reindex_eq q B),
      bfromGame_reindex_eq dualPrfSwapEquiv O _ _ B (dualPrfSwapOnline B)
        (rightRandExp_reindex_eq q B)]
  exact bfrom_saltedDualPrfLeft_le (O.reindex dualPrfSwapEquiv) (dualPrfSwapOnline B)
    (isQueryBounded_reindexOnline dualPrfSwapEquiv hB)

omit [Nonempty K1] in
public theorem airom_dualPrfRight_adv_eq_left {S q : ℕ}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K1 × State) ⊕ Bool)) :
    Game.advantage (saltedDualPrfRightRealGame q A) (saltedDualPrfRightRandGame q A) =
      Game.advantage (saltedDualPrfLeftRealGame q (dualPrfSwapAdversary A))
        (saltedDualPrfLeftRandGame q (dualPrfSwapAdversary A)) := by
  rw [saltedDualPrfRightRealGame, saltedDualPrfRightRandGame,
      airomGame_reindex_eq dualPrfSwapEquiv _ _ A (fun σ => rightRealExp_reindex_eq q (A.online σ)),
      airomGame_reindex_eq dualPrfSwapEquiv _ _ A (fun σ => rightRandExp_reindex_eq q (A.online σ))]
  rfl

omit [Nonempty K1] in
/-- **AI-ROM Right-Key Adaptive Dual-PRF Bound (exponential form).** -/
public theorem airom_saltedDualPrfRight_exp_le {S q T P : ℕ}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K1 × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedDualPrfRightRealGame q A) (saltedDualPrfRightRandGame q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K2 : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K2 : ℝ) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) := by
  rw [airom_dualPrfRight_adv_eq_left]
  exact airom_saltedDualPrfLeft_exp_le (dualPrfSwapAdversary A)
    (isQueryBounded_reindexAdversary dualPrfSwapEquiv hA) hP hslack

omit [Nonempty K1] in
/-- **AI-ROM Right-Key Adaptive Dual-PRF Bound (linear form).** -/
public theorem airom_saltedDualPrfRight_le {S q T P : ℕ}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K1 × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedDualPrfRightRealGame q A) (saltedDualPrfRightRandGame q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K2 : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K2 : ℝ) +
      2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-slack) := by
  rw [airom_dualPrfRight_adv_eq_left]
  exact airom_saltedDualPrfLeft_le (dualPrfSwapAdversary A)
    (isQueryBounded_reindexAdversary dualPrfSwapEquiv hA) hP hslack

omit [Nonempty K1] in
/-- **Pure-ROM (`S = 0`) Right-Key Adaptive Dual-PRF Bound.** -/
public theorem airom_saltedDualPrfRight_zero_le {q T : ℕ}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out 0
      (Salt × Option (State × Out)) ((K1 × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedDualPrfRightRealGame q A) (saltedDualPrfRightRandGame q A) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K2 : ℝ) := by
  rw [airom_dualPrfRight_adv_eq_left]
  exact airom_saltedDualPrfLeft_zero_le (dualPrfSwapAdversary A)
    (isQueryBounded_reindexAdversary dualPrfSwapEquiv hA)

omit [Nonempty K1] in
/-- **Balanced Square-Root `AI-ROM` Right-Key Adaptive Dual-PRF Bound.** -/
public theorem airom_saltedDualPrfRight_le_sqrt {S q T : ℕ}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K1 × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := (((q + 1) * T + q : ℕ) : ℝ)
    let SK2 : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K2 : ℝ)
    (Game.advantage (saltedDualPrfRightRealGame q A) (saltedDualPrfRightRandGame q A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK2) +
        1 / SK2 + (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K2 : ℝ) + (2 : ℝ) ^ (-slack) := by
  rw [airom_dualPrfRight_adv_eq_left]
  exact airom_saltedDualPrfLeft_le_sqrt (dualPrfSwapAdversary A)
    (isQueryBounded_reindexAdversary dualPrfSwapEquiv hA) hslack

end RightPRF

/-- **Sharp Asymptotic `AI-ROM` Right-Key Adaptive Dual-PRF Security.** Proved by key-swap
reduction to `negligible_airom_saltedDualPrfLeft`. -/
public theorem negligible_airom_saltedDualPrfRight
    {Salt K1 K2 Out State : ℕ → Type} {S q T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K1 n)] [∀ n, DecidableEq (K1 n)]
    [∀ n, Fintype (K2 n)] [∀ n, Nonempty (K2 n)] [∀ n, DecidableEq (K2 n)]
    [∀ n, Fintype (Out n)] [∀ n, Nonempty (Out n)]
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK2 : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K2 n) : ℝ≥0))))
    (hK2 : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K2 n))
    (A : ∀ n, AIROMAdversary (DualPrfDomain (Salt n) (K1 n) (K2 n)) (Out n) (S n)
      (Salt n × Option (State n × Out n)) ((K1 n × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedDualPrfRightRealGame (q n) (A n))
      (saltedDualPrfRightRandGame (q n) (A n))) := by
  have heq : (fun n => Game.advantage (saltedDualPrfRightRealGame (q n) (A n))
        (saltedDualPrfRightRandGame (q n) (A n))) =
      (fun n => Game.advantage (saltedDualPrfLeftRealGame (q n) (dualPrfSwapAdversary (A n)))
        (saltedDualPrfLeftRandGame (q n) (dualPrfSwapAdversary (A n)))) :=
    funext fun n => airom_dualPrfRight_adv_eq_left (A n)
  rw [heq]
  exact negligible_airom_saltedDualPrfLeft hq hT hSK2 hK2 (fun n => dualPrfSwapAdversary (A n))
    (fun n => isQueryBounded_reindexAdversary dualPrfSwapEquiv (hA n))

end Cslib.Crypto.AIROM.SaltedDualPRF
