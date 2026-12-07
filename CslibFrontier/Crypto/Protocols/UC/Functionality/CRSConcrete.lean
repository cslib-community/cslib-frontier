/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Functionality.CRS
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness

/-!
# Sampler Total-Variation Transfer and `1`-Query Sharpness for `fcrs`

This module equips the local ideal common-reference-string functionality `fcrs`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/CRS.lean`) with original library
characterizations (no cited theorem from a paper):

1. Exact `1×` total-variation transfer when replacing the CRS sampler `sample₁` by a `CloseTo`
   sampler `sample₂` (`advantage_fcrs_le_of_closeTo`) via `Machine.closeTo_eval_run`, lifting to
   asymptotic `UC.Computational.Close` (`fcrs_close_of_closeTo`).
2. Single-query backdoor distinguishing environment `crsDistinguishEnv`
   (`crsDistinguishEnv_isQueryBounded`), exact characterization against `dummyAdversary` via
   `exec_dummyAdversary` (`exec_fcrs_dummy_crsDistinguishEnv`,
   `advantage_exec_fcrs_crsDistinguishEnv`), and the concrete `m⁻¹` guessing probability against a
   uniform `Fin m` sampler (`succProbability_exec_fcrs_dummy_unifFin`).

## Scope

Game-based concrete security is tracked in `#4088`, whereas runtime-aware concrete UC reductions
are tracked in `#11047`. This module restricts itself to sampler-closeness transfer and single-query
distinguishing sharpness for `fcrs`; concrete machine-cost and runtime certificates remain out of
scope here.

## Main definitions

* `Cslib.Crypto.Protocols.UC.crsDistinguishEnv`: `1`-query UC environment querying the `fcrs`
  backdoor and evaluating a Boolean predicate.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_fcrs_le_of_closeTo`,
  `Cslib.Crypto.Protocols.UC.fcrs_close_of_closeTo`: `1×` total-variation transfer across `fcrs`
  samplers and its lift to `UC.Computational.Close`.
* `Cslib.Crypto.Protocols.UC.crsDistinguishEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.exec_fcrs_dummy_crsDistinguishEnv`,
  `Cslib.Crypto.Protocols.UC.advantage_exec_fcrs_crsDistinguishEnv`,
  `Cslib.Crypto.Protocols.UC.succProbability_exec_fcrs_dummy_unifFin`: exact `1`-query evaluation,
  distinguishing advantage, and uniform guessing probability against `dummyAdversary`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open Cslib.Probability
open scoped NNReal ENNReal

/-! ### Exact `1×` TV transfer across CRS samplers -/

private theorem execMachine_fcrs_handle_eq {n : ℕ} {CRS AdvQ AdvR : Type}
    (sample₁ sample₂ : ℕ → ProbComp CRS)
    (A : ExecAdversary n Unit CRS Unit CRS AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (q : (Fin n × Unit) ⊕ AdvQ)
    (st : (liftAdversary (A κ C)).State × CRS) :
    Machine.closeEval (((execMachine (fcrs n sample₁).toProtocol A κ C).handle q).run st) =
      Machine.closeEval (((execMachine (fcrs n sample₂).toProtocol A κ C).handle q).run st) := by
  rcases q with ⟨i, ⟨⟩⟩ | aq
  · by_cases hi : i ∈ C
    · rw [execMachine_handle_inl_of_mem (fcrs n sample₁).toProtocol A κ C hi,
        execMachine_handle_inl_of_mem (fcrs n sample₂).toProtocol A κ C hi]
      rfl
    · erw [execMachine_handle_inl_of_notMem _ _ κ C hi]
      rfl
  · erw [execMachine_handle_inr, Machine.closeEval_map]

/-- Exact `1×` total-variation transfer: replacing `sample₁` by `sample₂` within `CloseTo`
distance `ε` changes the execution distinguishing advantage by at most `ε` for every adversary,
corruption set, environment, and auxiliary word. -/
theorem advantage_fcrs_le_of_closeTo {n : ℕ} {CRS AdvQ AdvR : Type}
    {sample₁ sample₂ : ℕ → ProbComp CRS} {ε : ℝ≥0}
    (A : ExecAdversary n Unit CRS Unit CRS AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n Unit CRS AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hclose : CloseTo (sample₁ κ).eval (sample₂ κ).eval ε) :
    Game.advantage (exec (fcrs n sample₁).toProtocol A C Z κ z).eval
      (exec (fcrs n sample₂).toProtocol A C Z κ z).eval ≤ ε := by
  refine Game.closeTo_iff_advantage_le.mp ?_
  refine Machine.closeTo_eval_run
    (execMachine (fcrs n sample₁).toProtocol A κ C)
    (execMachine (fcrs n sample₂).toProtocol A κ C)
    Eq (fun _ => 0) (ε : ℝ≥0∞) (Z κ z) ?_ ?_
  · intro k₁ k₂ hk
    have hk' : ∀ (u : (liftAdversary (A κ C)).State) (crs : CRS),
        CloseTo (k₁ (u, crs)) (k₂ (u, crs)) 0 :=
      fun u crs => hk (u, crs) (u, crs) rfl
    have hinit : ∀ (s : ℕ → ProbComp CRS)
        (k : (liftAdversary (A κ C)).State × CRS → PMF Bool),
        (execMachine (fcrs n s).toProtocol A κ C).init.eval.bind k =
          (s κ).eval.bind fun crs => ((liftAdversary (A κ C)).init).eval.bind fun u =>
            k (u, crs) := by
      intro s k
      dsimp only [execMachine, Machine.comp, corruptRouter, IdealFunctionality.toProtocol, fcrs]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    rw [hinit sample₁ k₁, hinit sample₂ k₂]
    exact (hclose.bind (ν := (sample₂ κ).eval)
      fun crs _ => CloseTo.bind_right ((liftAdversary (A κ C)).init).eval
        fun u _ => hk' u crs).mono (by simp)
  · intro q s₁ s₂ k₁ k₂ hR hk
    subst hR
    rw [execMachine_fcrs_handle_eq sample₁ sample₂ A κ C q s₁]
    exact CloseTo.bind_right _ fun ⟨r, st'⟩ _ => hk r st' st' rfl

/-- Asymptotic `UC.Computational.Close` transfer across `fcrs` samplers within negligible total
variation distance. -/
theorem fcrs_close_of_closeTo {n : ℕ} {CRS AdvQ AdvR : Type}
    {sample₁ sample₂ : ℕ → ProbComp CRS} {ε : ℕ → ℝ≥0}
    (hclose : ∀ κ, CloseTo (sample₁ κ).eval (sample₂ κ).eval (ε κ))
    (hneg : Negligible ε)
    (A : ExecAdversary n Unit CRS Unit CRS AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n Unit CRS AdvQ AdvR) :
    Computational.Close (exec (fcrs n sample₁).toProtocol A C Z)
      (exec (fcrs n sample₂).toProtocol A C Z) := by
  intro draw _
  refine negligible_of_le hneg fun κ => ?_
  dsimp only [Computational.sampled]
  exact Game.advantage_bind_le_nnreal (draw κ).eval
    (fun z => (exec (fcrs n sample₁).toProtocol A C Z κ z).eval)
    (fun z => (exec (fcrs n sample₂).toProtocol A C Z κ z).eval)
    (fun z => advantage_fcrs_le_of_closeTo A C Z κ z (hclose κ))

/-! ### `1`-query backdoor distinguisher and sharpness -/

/-- `1`-query UC environment querying the `fcrs` backdoor and applying a Boolean predicate
`pred κ`. -/
@[expose] def crsDistinguishEnv {n : ℕ} {CRS : Type} (pred : ℕ → CRS → Bool) :
    Environment n Unit CRS (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS) := fun κ _ => do
  let r ← queryAdv (In := Unit) (Out := CRS) (.inr () : RoutedNetQ n Unit Unit)
  match r with
  | .inr crs => return pred κ crs
  | .inl _ => return false

/-- `crsDistinguishEnv` makes at most `1` oracle query per execution for any word `z`. -/
theorem crsDistinguishEnv_isQueryBounded {n : ℕ} {CRS : Type}
    (pred : ℕ → CRS → Bool) (κ : ℕ) (z : List Bool) :
    (crsDistinguishEnv (n := n) pred κ z).IsQueryBounded 1 := by
  dsimp only [crsDistinguishEnv, queryAdv]
  have hq : (ProbOracleComp.query (spec := execSpec n Unit CRS (RoutedNetQ n Unit Unit)
      (RoutedNetR CRS CRS))
      (.inr (.inr () : RoutedNetQ n Unit Unit))).IsQueryBounded 1 :=
    OracleComp.IsCostBounded.query _
  have hb : (crsDistinguishEnv (n := n) pred κ z).IsQueryBounded (1 + 0) :=
    hq.bind fun r => by rcases r with _ | _ <;> exact OracleComp.IsCostBounded.pure _ 0
  exact hb.mono (by decide)

/-- Executing `crsDistinguishEnv pred` against `fcrs n sample` and `dummyAdversary` reduces
directly via `exec_dummyAdversary` to mapping `pred κ` over `(sample κ).eval`. -/
theorem exec_fcrs_dummy_crsDistinguishEnv {n : ℕ} {CRS : Type}
    (sample : ℕ → ProbComp CRS) (pred : ℕ → CRS → Bool)
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    (exec (fcrs n sample).toProtocol (dummyAdversary n _ _) C (crsDistinguishEnv pred) κ z).eval =
      (sample κ).eval.map (pred κ) := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  refine congrArg (PMF.bind (sample κ).eval) (funext fun crs => ?_)
  dsimp only [crsDistinguishEnv, queryAdv]
  rw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inr_inr]
  dsimp only [IdealFunctionality.toProtocol, fcrs]
  erw [StateT.run_map, Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample,
    ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure,
    PMF.pure_map]
  rfl

/-- Exact `1`-query distinguishing advantage attained by `crsDistinguishEnv pred` between
`sample₁` and `sample₂`. -/
theorem advantage_exec_fcrs_crsDistinguishEnv {n : ℕ} {CRS : Type}
    (sample₁ sample₂ : ℕ → ProbComp CRS) (pred : ℕ → CRS → Bool)
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    Game.advantage
      (exec (fcrs n sample₁).toProtocol (dummyAdversary n _ _) C
        (crsDistinguishEnv pred) κ z).eval
      (exec (fcrs n sample₂).toProtocol (dummyAdversary n _ _) C
        (crsDistinguishEnv pred) κ z).eval =
      Game.advantage ((sample₁ κ).eval.map (pred κ)) ((sample₂ κ).eval.map (pred κ)) := by
  rw [exec_fcrs_dummy_crsDistinguishEnv, exec_fcrs_dummy_crsDistinguishEnv]

/-- Exact `1`-query guessing probability `m⁻¹` for `Fin.val <$> ProbComp.unifFin (m - 1)` at any
single parameter `κ`, positive range `0 < m`, and target `guess : Fin m`. -/
theorem succProbability_exec_fcrs_dummy_unifFin {n m : ℕ} (hm : 0 < m) (guess : Fin m)
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (exec (fcrs n (fun _ => Fin.val <$> ProbComp.unifFin (m - 1))).toProtocol
        (dummyAdversary n _ _) C
        (crsDistinguishEnv (fun _ crs => decide (crs = guess.val))) κ z).eval =
      (m : ℝ≥0)⁻¹ := by
  rw [exec_fcrs_dummy_crsDistinguishEnv, ProbComp.eval_map, ProbComp.eval_unifFin]
  apply NNReal.coe_inj.mp
  rw [Game.coe_succProbability, PMF.map_apply]
  let target : Fin (m - 1 + 1) := guess.cast (Nat.sub_add_cancel hm).symm
  rw [tsum_eq_single guess.val]
  · simp only [decide_true, ↓reduceIte, PMF.map_apply]
    rw [tsum_eq_single target]
    · simp [target, PMF.uniformOfFintype_apply, Nat.sub_add_cancel hm]
    · intro a ha
      have hne : guess.val ≠ a.val := fun hval => ha (Fin.ext (by simpa [target] using hval.symm))
      simp [hne]
  · intro b hb
    simp [hb]

end Cslib.Crypto.Protocols.UC
