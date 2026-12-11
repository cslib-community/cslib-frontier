/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.MachineClosenessConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Tactic.GameHop

/-!
# Concrete budgets and statistical closeness for UC execution

This module builds a concrete security and resource-accounting layer directly on top of
`CslibFrontier.Crypto.Protocols.UC.Execution` and `CslibFrontier.Crypto.Protocols.UC.ConcreteCalls`.
All results are original formalizations for this library in the statistical, call-bounded,
fixed-`n`-party, static-corruption, pull-only UC port model (#6043, #11047); no external paper
theorem is claimed as a cited headline.

## Main results

* **Tight execution budgets & zero-query invariance:**
  `Cslib.Crypto.Protocols.UC.isBounded_execMachine` (dropping the `liftRight` and per-call `+ 1`
  slack to `tP + tA * max 1 tP`), `Cslib.Crypto.Protocols.UC.isQueryBounded_exec`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_permuteEnv`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_permuteEnv`, and
  `Cslib.Crypto.Protocols.UC.eval_exec_eq_of_isExtQueryBounded_zero` (external-query `0`
  invariance with arbitrary private coins).
* **Statistical closeness & exact simulation:** per-port activation closeness
  `Cslib.Crypto.Protocols.UC.closeTo_closeEval_execMachine_handle_of_protocol` (`0` on corrupted
  party queries, `ε` on honest party queries, `qA * ε` on adversary queries counting external
  queries only), `Cslib.Crypto.Protocols.UC.closeTo_eval_exec_of_protocol`, handle-level adversary
  replacement `Cslib.Crypto.Protocols.UC.closeTo_eval_exec_of_adversary` (party queries and
  private coins free), and unbounded-query `0`-error simulation
  `Cslib.Crypto.Protocols.UC.eval_exec_eq_of_protocol_represent`.
* **`{Resource : Type*}`-polymorphic concrete `Game.IndistinguishableWithin` UC transfers:**
  `Cslib.Crypto.Protocols.UC.ucGame_indistinguishableWithin_of_protocol_closeTo` and
  `Cslib.Crypto.Protocols.UC.ucGame_indistinguishableWithin_of_adversary_closeTo`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR α : Type}

/-! ### 1. Concrete call and external-query budgets for `Execution` primitives -/

/-- Tight `Machine.runFrom` call budget `m * max 1 t` (saving `m` calls whenever `t ≥ 1` compared
to `Machine.isQueryBounded_runFrom`'s `m * (t + 1)`). -/
private theorem isQueryBounded_runFrom_tight {ιI ιJ : Type} {I : ιI → Type} {J : ιJ → Type}
    {P : Machine I J} {t m : ℕ} (hP : P.IsBounded t) {program : ProbOracleComp J α}
    (h : OracleComp.IsQueryBounded program m) (s : P.State) :
    OracleComp.IsQueryBounded (P.runFrom program s) (m * max 1 t) := by
  refine OracleComp.IsCostBounded.run_interpret (fun q s' => ?_)
    (OracleComp.IsQueryBounded.isCostBounded_mul_of_forall_le h fun _ => le_rfl) s
  cases q with
  | inl k =>
    change OracleComp.IsQueryBounded
      ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s') _
    rw [StateT.run_lift, bind_pure_comp]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query k)).mono (le_max_left 1 t))
  | inr j => exact (hP.2 j s').mono (le_max_right 1 t)

/-- Tight per-activation call budget of `execMachine π A κ C`: `tP + tA * max 1 tP`. Directly
inspects party and adversary ports to drop both `liftRight`'s `+ 1` slack and per-call `+ 1` slack
when `tP ≥ 1`. -/
theorem isBounded_execMachine {π : Protocol n In Out NetQ NetR}
    {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR} {κ tP tA : ℕ} {C : Finset (Fin n)}
    (hP : (π κ C).IsBounded tP) (hA : (A κ C).IsBounded tA) :
    (execMachine π A κ C).IsBounded (tP + tA * max 1 tP) := by
  have hR : (corruptRouter C (π κ C)).IsBounded tP := isBounded_routeCorrupt C hP
  refine ⟨?_, fun q s => ?_⟩
  · have hinit : OracleComp.IsQueryBounded (execMachine π A κ C).init (tP + tA) :=
      (hP.1.bind fun _ => hA.1.bind fun _ => .pure _ 0).mono (by omega)
    have hle : tA ≤ tA * max 1 tP := Nat.le_mul_of_pos_right tA (by omega)
    exact hinit.mono (by omega)
  · rcases q with ⟨i, x⟩ | a
    · by_cases hi : i ∈ C
      · rw [execMachine_handle_inl_of_mem π A κ C hi]
        exact .pure _ _
      · rw [execMachine_handle_inl_of_notMem π A κ C hi]
        exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hP.2 (.inl (i, x)) s.2)).mono
          (Nat.le_add_right _ _)
    · rw [execMachine_handle_inr]
      have hrun := isQueryBounded_runFrom_tight hR
        (Machine.isQueryBounded_liftRightProgram (partySpec n In Out) (hA.2 a s.1)) s.2
      exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr hrun).mono (Nat.le_add_left _ _)

/-- Tight total-call budget of a full UC execution `exec π A C Z κ z`: initialization takes at most
`tP + tA` calls, and each call of `Z` takes at most `max (max 1 tP) (tA * max 1 tP)` calls. -/
theorem isQueryBounded_exec {π : Protocol n In Out NetQ NetR}
    {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR} {C : Finset (Fin n)}
    {Z : Environment n In Out AdvQ AdvR} {κ tP tA qZ : ℕ} {z : List Bool}
    (hP : (π κ C).IsBounded tP) (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    OracleComp.IsQueryBounded (exec π A C Z κ z)
      (tP + tA + qZ * max (max 1 tP) (tA * max 1 tP)) := by
  have hR : (corruptRouter C (π κ C)).IsBounded tP := isBounded_routeCorrupt C hP
  let M := execMachine π A κ C
  let stepCost := max (max 1 tP) (tA * max 1 tP)
  have hinit : OracleComp.IsQueryBounded M.init (tP + tA) :=
    (hP.1.bind fun _ => hA.1.bind fun _ => .pure _ 0).mono (by omega)
  have hhand : ∀ q (s : M.State), OracleComp.IsQueryBounded ((M.handler q).run s) stepCost := by
    intro q s
    rcases q with k | ⟨⟨i, x⟩ | a⟩
    · change OracleComp.IsQueryBounded
        ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s) _
      rw [StateT.run_lift, bind_pure_comp]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query k)).mono
          ((le_max_left 1 tP).trans (le_max_left _ _)))
    · by_cases hi : i ∈ C
      · change OracleComp.IsQueryBounded (((execMachine π A κ C).handle (.inl (i, x))).run s) _
        rw [execMachine_handle_inl_of_mem π A κ C hi]
        exact .pure _ _
      · change OracleComp.IsQueryBounded (((execMachine π A κ C).handle (.inl (i, x))).run s) _
        rw [execMachine_handle_inl_of_notMem π A κ C hi]
        exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hP.2 (.inl (i, x)) s.2)).mono
          ((le_max_right 1 tP).trans (le_max_left _ _))
    · change OracleComp.IsQueryBounded (((execMachine π A κ C).handle (.inr a)).run s) _
      rw [execMachine_handle_inr]
      have hrun := isQueryBounded_runFrom_tight hR
        (Machine.isQueryBounded_liftRightProgram (partySpec n In Out) (hA.2 a s.1)) s.2
      exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr hrun).mono (le_max_right _ _)
  have hlink : OracleComp.IsQueryBounded (M.link (Z κ z)) (tP + tA + qZ * stepCost) :=
    (Machine.isQueryBounded_sample hinit).bind fun s =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.run_interpret hhand
          (OracleComp.IsQueryBounded.isCostBounded_mul_of_forall_le hZ fun _ => le_rfl) s)
  exact Machine.isQueryBounded_closeProgram hlink

/-- Permuting party identities preserves any pointwise total-call budget on `Z κ z`
(non-polynomial counterpart of `Environment.PolyBounded.permuteEnv`). -/
theorem isQueryBounded_permuteEnv (σ : Equiv.Perm (Fin n))
    {Z : Environment n In Out AdvQ AdvR} {κ q : ℕ} {z : List Bool}
    (hZ : OracleComp.IsQueryBounded (Z κ z) q) :
    OracleComp.IsQueryBounded (permuteEnv σ Z κ z) q := by
  refine hZ.interpret fun r => ?_
  rcases r with k | ⟨⟨i, x⟩ | a⟩ <;> exact OracleComp.IsCostBounded.query _

/-- Permuting party identities preserves any external-only query budget on `Z κ z`
(`ProbOracleComp.IsQueryBounded`, where private coin samples cost `0`). -/
theorem isExtQueryBounded_permuteEnv (σ : Equiv.Perm (Fin n))
    {Z : Environment n In Out AdvQ AdvR} {κ q : ℕ} {z : List Bool}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) q) :
    ProbOracleComp.IsQueryBounded (permuteEnv σ Z κ z) q := by
  refine hZ.interpret fun r => ?_
  rcases r with k | ⟨⟨i, x⟩ | a⟩
  · exact OracleComp.IsCostBounded.query
      (spec := probOracleSpec (execSpec n In Out AdvQ AdvR)) (Sum.inl k)
  · exact ProbOracleComp.isCostBounded_query _ (Sum.inl (β := AdvQ) (σ i, x))
  · exact ProbOracleComp.isCostBounded_query _ (Sum.inr (α := Fin n × In) a)

/-- Zero-external-query invariance: if `Z κ z` makes `0` external queries (with arbitrarily many
private coins), then `(exec π₁ A₁ C₁ Z κ z).eval = (exec π₂ A₂ C₂ Z κ z).eval` for any protocols,
adversaries, and corruption sets. -/
theorem eval_exec_eq_of_isExtQueryBounded_zero
    {NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    (π₁ : Protocol n In Out NetQ₁ NetR₁) (π₂ : Protocol n In Out NetQ₂ NetR₂)
    (A₁ : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (A₂ : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR)
    (C₁ C₂ : Finset (Fin n)) {Z : Environment n In Out AdvQ AdvR} {κ : ℕ} {z : List Bool}
    (h0 : ProbOracleComp.IsQueryBounded (Z κ z) 0) :
    (exec π₁ A₁ C₁ Z κ z).eval = (exec π₂ A₂ C₂ Z κ z).eval := by
  have hpair (s₁ : (execMachine π₁ A₁ κ C₁).State) (s₂ : (execMachine π₂ A₂ κ C₂).State) :
      (Machine.closeEval ((execMachine π₁ A₁ κ C₁).runFrom (Z κ z) s₁)).map Prod.fst =
        (Machine.closeEval ((execMachine π₂ A₂ κ C₂).runFrom (Z κ z) s₂)).map Prod.fst := by
    rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom]
    exact ProbOracleComp.map_fst_runWith_of_isQueryBounded_zero _ _ h0 s₁ s₂
  rw [exec, exec, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  have hconst : ∀ s₁,
      (Machine.closeEval ((execMachine π₁ A₁ κ C₁).runFrom (Z κ z) s₁)).map Prod.fst =
        (execMachine π₂ A₂ κ C₂).init.eval.bind fun s₂ =>
          (Machine.closeEval ((execMachine π₂ A₂ κ C₂).runFrom (Z κ z) s₂)).map Prod.fst :=
    fun s₁ => by simp only [fun s₂ => (hpair s₁ s₂).symm, PMF.bind_const]
  simp only [hconst, PMF.bind_const]

/-! ### 2. Concrete statistical closeness and exact simulation for `execMachine` and `exec` -/

/-- Helper: `execMachine` initial-state distribution unfolds to sampling `π` then `A`. -/
private theorem eval_execMachine_init (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n)) :
    (execMachine π A κ C).init.eval =
      (π κ C).init.eval.bind fun sP => (A κ C).init.eval.bind fun sA => PMF.pure (sA, sP) := by
  simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
    ProbComp.eval_bind, ProbComp.eval_pure]

/-- Helper: closed evaluation of an honest party activation in `execMachine`. -/
private theorem closeEval_execMachine_handle_inl_of_notMem
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C) (x : In)
    (s : (execMachine π A κ C).State) :
    Machine.closeEval (((execMachine π A κ C).handle (.inl (i, x))).run s) =
      (Machine.closeEval (((π κ C).handle (.inl (i, x))).run s.2)).map
        fun p => (p.1, (s.1, p.2)) := by
  rw [execMachine_handle_inl_of_notMem π A κ C hi]
  uc_norm

/-- Helper: closed evaluation of an adversary activation in `execMachine`. -/
private theorem closeEval_execMachine_handle_inr
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (a : AdvQ) (s : (execMachine π A κ C).State) :
    Machine.closeEval (((execMachine π A κ C).handle (.inr a)).run s) =
      (Machine.closeEval ((corruptRouter C (π κ C)).runFrom
        (liftNet (((A κ C).handle a).run s.1)) s.2)).map fun p => (p.1.1, (p.1.2, p.2)) := by
  rw [execMachine_handle_inr]
  uc_norm

/-- Per-port statistical closeness of `execMachine` activations when replacing protocol `π₁` by `π₂`
along a state map `rep`, under an adversary `A` making at most `qA` external network queries per
activation (private coins of `A` are free):
* corrupted party query `.inl (i, x)` (`i ∈ C`): `0`;
* honest party query `.inl (i, x)` (`i ∉ C`): `ε`;
* adversary query `.inr a`: `qA * ε`. -/
theorem closeTo_closeEval_execMachine_handle_of_protocol
    (π₁ π₂ : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (rep : (π₁ κ C).State → (π₂ κ C).State)
    {qA : ℕ} {ε : ℝ≥0∞}
    (hA : ∀ a sA, ProbOracleComp.IsQueryBounded (((A κ C).handle a).run sA) qA)
    (hstep : ∀ q s, CloseTo
      ((Machine.closeEval (((π₁ κ C).handle q).run s)).map (Prod.map _root_.id rep))
      (Machine.closeEval (((π₂ κ C).handle q).run (rep s))) ε)
    (q : (Fin n × In) ⊕ AdvQ) (s : (execMachine π₁ A κ C).State) :
    CloseTo
      ((Machine.closeEval (((execMachine π₁ A κ C).handle q).run s)).map
        (Prod.map _root_.id (Prod.map _root_.id rep)))
      (Machine.closeEval (((execMachine π₂ A κ C).handle q).run (Prod.map _root_.id rep s)))
      (match q with
        | .inl (i, _) => if i ∈ C then 0 else ε
        | .inr _ => qA * ε) := by
  let s₂ : (execMachine π₂ A κ C).State := (s.1, rep s.2)
  change CloseTo ((Machine.closeEval (((execMachine π₁ A κ C).handle q).run s)).map
      (Prod.map _root_.id (Prod.map _root_.id rep)))
    (Machine.closeEval (((execMachine π₂ A κ C).handle q).run s₂)) _
  rcases q with ⟨i, x⟩ | a
  · by_cases hi : i ∈ C
    · rw [execMachine_handle_inl_of_mem π₁ A κ C hi,
        execMachine_handle_inl_of_mem π₂ A κ C hi]
      uc_norm [hi]
      exact CloseTo.refl _
    · have hL := congrArg (PMF.map (Prod.map _root_.id (Prod.map _root_.id rep)))
        (closeEval_execMachine_handle_inl_of_notMem π₁ A κ C hi x s)
      have hR := closeEval_execMachine_handle_inl_of_notMem π₂ A κ C hi x s₂
      have h := (hstep (.inl (i, x)) s.2).map
        (fun p : Option Out × (π₂ κ C).State => (p.1, (s.1, p.2)))
      uc_norm at hL
      uc_norm [s₂] at hR
      uc_norm at h
      uc_norm [hi]
      exact hL.symm ▸ hR.symm ▸ h
  · have hL := congrArg (PMF.map (Prod.map _root_.id (Prod.map _root_.id rep)))
      (closeEval_execMachine_handle_inr π₁ A κ C a s)
    have hR := closeEval_execMachine_handle_inr π₂ A κ C a s₂
    have hRouter := closeTo_closeEval_corruptRouter_handle C (π₁ κ C) (π₂ κ C) rep hstep
    have hLift := Machine.isExtQueryBounded_liftRightProgram (partySpec n In Out) (hA a s.1)
    have hrun := Machine.closeTo_closeEval_runFrom_of_isQueryBounded
      (corruptRouter C (π₁ κ C)) (corruptRouter C (π₂ κ C)) rep hRouter hLift s.2
    have hm := hrun.map fun p : (AdvR × (A κ C).State) × (π₂ κ C).State => (p.1.1, (p.1.2, p.2))
    uc_norm at hL
    uc_norm [s₂] at hR
    uc_norm at hm
    exact hL.symm ▸ hR.symm ▸ hm

/-- Statistical closeness of `exec` when replacing protocol `π₁` by `π₂` under any adversary `A`
making at most `qA` external network queries per activation and any environment `Z` making at most
`qZ` external queries (private coin samples of both `A` and `Z` are free). -/
theorem closeTo_eval_exec_of_protocol
    (π₁ π₂ : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (rep : (π₁ κ C).State → (π₂ κ C).State) {qA qZ : ℕ} {δ ε : ℝ≥0∞}
    (hinit : CloseTo ((π₁ κ C).init.eval.map rep) (π₂ κ C).init.eval δ)
    (hstep : ∀ q s, CloseTo
      ((Machine.closeEval (((π₁ κ C).handle q).run s)).map (Prod.map _root_.id rep))
      (Machine.closeEval (((π₂ κ C).handle q).run (rep s))) ε)
    (hA : ∀ a sA, ProbOracleComp.IsQueryBounded (((A κ C).handle a).run sA) qA)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) qZ) :
    CloseTo (exec π₁ A C Z κ z).eval (exec π₂ A C Z κ z).eval
      (δ + qZ * (((max 1 qA : ℕ) : ℝ≥0∞) * ε)) := by
  have hinitM : CloseTo ((execMachine π₁ A κ C).init.eval.map (Prod.map _root_.id rep))
      (execMachine π₂ A κ C).init.eval δ := by
    have h := hinit.bind_left fun sP => (A κ C).init.eval.bind fun sA => PMF.pure (sA, sP)
    uc_norm at h
    uc_norm [eval_execMachine_init]
    exact h
  have hstepM : ∀ q s, CloseTo
      ((Machine.closeEval (((execMachine π₁ A κ C).handle q).run s)).map
        (Prod.map _root_.id (Prod.map _root_.id rep)))
      (Machine.closeEval (((execMachine π₂ A κ C).handle q).run (Prod.map _root_.id rep s)))
      (((max 1 qA : ℕ) : ℝ≥0∞) * ε) := by
    intro q s
    refine (closeTo_closeEval_execMachine_handle_of_protocol π₁ π₂ A κ C rep hA hstep q s).mono ?_
    rcases q with ⟨i, _⟩ | _
    · by_cases hi : i ∈ C
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        have h1 : (1 : ℝ≥0∞) ≤ (max 1 qA : ℕ) := by exact_mod_cast le_max_left 1 qA
        calc ε = 1 * ε := (one_mul ε).symm
          _ ≤ (max 1 qA : ℕ) * ε := mul_le_mul_left h1 ε
    · dsimp only
      have h2 : (qA : ℝ≥0∞) ≤ (max 1 qA : ℕ) := by exact_mod_cast le_max_right 1 qA
      exact mul_le_mul_left h2 ε
  exact Machine.closeTo_eval_run_of_isQueryBounded
    (execMachine π₁ A κ C) (execMachine π₂ A κ C) (Prod.map _root_.id rep) hinitM hstepM hZ

/-- Statistical closeness of `exec` when replacing adversary `A₁` by `A₂` against a fixed
protocol `π` along a state map `repA`, charging only adversary port queries `.inr a` in `qAdv`
(private coins and `.inl` party queries of `Z` are free). -/
theorem closeTo_eval_exec_of_adversary
    (π : Protocol n In Out NetQ NetR)
    (A₁ A₂ : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (repA : (A₁ κ C).State → (A₂ κ C).State) {qAdv : ℕ} {δA εA : ℝ≥0∞}
    (hinitA : CloseTo ((A₁ κ C).init.eval.map repA) (A₂ κ C).init.eval δA)
    (hstepA : ∀ {σ : Type}
      (O : (q : RoutedNetQ n In NetQ) → StateT σ PMF (RoutedNetR Out NetR))
      a sA (sσ : σ), CloseTo
        ((ProbOracleComp.runWith O (((A₁ κ C).handle a).run sA) sσ).map
          (Prod.map (Prod.map _root_.id repA) _root_.id))
        (ProbOracleComp.runWith O (((A₂ κ C).handle a).run (repA sA)) sσ) εA)
    (hZ : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) (Z κ z) qAdv) :
    CloseTo (exec π A₁ C Z κ z).eval (exec π A₂ C Z κ z).eval (δA + qAdv * εA) := by
  let M₁ := execMachine π A₁ κ C
  let M₂ := execMachine π A₂ κ C
  let repM : M₁.State → M₂.State := Prod.map repA _root_.id
  have hrun : ∀ s : M₁.State, CloseTo
      ((Machine.closeEval (M₁.runFrom (Z κ z) s)).map (Prod.map _root_.id repM))
      (Machine.closeEval (M₂.runFrom (Z κ z) (repM s))) (qAdv * εA) := fun s => by
    have hsim := OracleComp.closeTo_run_interpret_simulation
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
        fun q t => Machine.closeEval ((M₁.handle q).run t))
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
        fun q t => Machine.closeEval ((M₂.handle q).run t))
      (fun t => PMF.pure (repM t)) εA (fun q t => ?_) (Z κ z) hZ s
    · rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom,
        ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret, PMF.map]
      simp only [PMF.pure_bind, PMF.pure_map] at hsim
      exact hsim
    · rcases q with k | ⟨⟨i, x⟩ | a⟩
      · simp only [OracleComp.sumHandler, Sum.elim_inl, Nat.cast_zero, zero_mul, PMF.pure_bind]
        uc_norm [StateT.lift, repM]
        exact CloseTo.refl _
      · simp only [OracleComp.sumHandler, Sum.elim_inr, Sum.elim_inl, Nat.cast_zero, zero_mul,
          PMF.pure_bind, PMF.pure_map, M₁, M₂]
        by_cases hi : i ∈ C
        · rw [execMachine_handle_inl_of_mem π A₁ κ C hi, execMachine_handle_inl_of_mem π A₂ κ C hi]
          uc_norm [repM]
          exact (CloseTo.refl _).mono zero_le
        · rw [execMachine_handle_inl_of_notMem π A₁ κ C hi,
            execMachine_handle_inl_of_notMem π A₂ κ C hi]
          uc_norm [repM]
          exact (CloseTo.refl _).mono zero_le
      · simp only [OracleComp.sumHandler, Sum.elim_inr, Nat.cast_one, one_mul, PMF.pure_bind,
          PMF.pure_map, M₁, M₂]
        rw [execMachine_handle_inr, execMachine_handle_inr]
        uc_norm [repM, closeEval_runFrom_liftNet]
        have hm := (hstepA (fun q' st =>
            Machine.closeEval (((corruptRouter C (π κ C)).handle (.inr q')).run st))
          a t.1 t.2).map fun p : (AdvR × (A₂ κ C).State) × (π κ C).State => (p.1.1, (p.1.2, p.2))
        uc_norm at hm
        exact hm
  rw [exec, exec, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval,
    eval_execMachine_init, eval_execMachine_init, add_comm]
  uc_norm
  peel_binds sP
  game_trans
    ((A₁ κ C).init.eval.map repA).bind
      (fun sA => (Machine.closeEval (M₂.runFrom (Z κ z) (sA, sP))).map Prod.fst) using
    [by rw [PMF.bind_map]
        exact CloseTo.bind_right (A₁ κ C).init.eval fun sA _ => by
          have hm := (hrun (sA, sP)).map Prod.fst
          uc_norm [repM] at hm
          exact hm,
     hinitA.bind_left _]

/-- Helper: network-port simulation of `corruptRouter` from `0`-error protocol representation. -/
private theorem closeEval_corruptRouter_inr_represent
    {P₁ P₂ : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR)}
    (C : Finset (Fin n)) (rep : P₁.State → P₂.State)
    (hstep : ∀ q s,
      (Machine.closeEval ((P₁.handle q).run s)).map (Prod.map _root_.id rep) =
        Machine.closeEval ((P₂.handle q).run (rep s)))
    (q : RoutedNetQ n In NetQ) (s : P₁.State) :
    (Machine.closeEval (((corruptRouter C P₁).handle (.inr q)).run s)).map
        (fun (a, s') => (a, rep s')) =
      Machine.closeEval (((corruptRouter C P₂).handle (.inr q)).run (rep s)) := by
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · refine (congrArg (PMF.map fun (a, s') => (a, rep s'))
        (closeEval_corruptRouter_inr_inl_mem C P₁ hi x s)).trans ?_
      refine Eq.trans ?_
        (congrArg (PMF.map fun p => (Sum.inl p.1, p.2)) (hstep (.inl (i, x)) s) |>.trans
          (closeEval_corruptRouter_inr_inl_mem C P₂ hi x (rep s)).symm)
      uc_norm
    · exact (congrArg (PMF.map fun (a, s') => (a, rep s'))
        (closeEval_corruptRouter_inr_inl_notMem C P₁ hi x s)).trans
        (by uc_norm; exact (closeEval_corruptRouter_inr_inl_notMem C P₂ hi x (rep s)).symm)
  · refine (congrArg (PMF.map fun (a, s') => (a, rep s'))
      (closeEval_corruptRouter_inr_inr C P₁ q s)).trans ?_
    refine Eq.trans ?_
      (congrArg (PMF.map fun p => (Sum.inr p.1, p.2)) (hstep (.inr q) s) |>.trans
        (closeEval_corruptRouter_inr_inr C P₂ q (rep s)).symm)
    uc_norm

/-- Exact `0`-error protocol simulation without any query bound on `A` or `Z`: if `π₁ κ C` and
`π₂ κ C` have identical `closeEval` initial states and activations along `rep`, then
`(exec π₁ A C Z κ z).eval = (exec π₂ A C Z κ z).eval` for every adversary `A` and environment `Z`.
-/
theorem eval_exec_eq_of_protocol_represent
    (π₁ π₂ : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (rep : (π₁ κ C).State → (π₂ κ C).State)
    (hinit : (π₁ κ C).init.eval.map rep = (π₂ κ C).init.eval)
    (hstep : ∀ q s,
      (Machine.closeEval (((π₁ κ C).handle q).run s)).map (Prod.map _root_.id rep) =
        Machine.closeEval (((π₂ κ C).handle q).run (rep s))) :
    (exec π₁ A C Z κ z).eval = (exec π₂ A C Z κ z).eval := by
  have hR := closeEval_corruptRouter_inr_represent C rep hstep
  have hM : ∀ q (s : (execMachine π₁ A κ C).State),
      (Machine.closeEval (((execMachine π₁ A κ C).handle q).run s)).map
          (fun (a, s') => (a, Prod.map _root_.id rep s')) =
        Machine.closeEval (((execMachine π₂ A κ C).handle q).run (Prod.map _root_.id rep s)) := by
    intro q s
    let s₂ : (execMachine π₂ A κ C).State := (s.1, rep s.2)
    change (Machine.closeEval (((execMachine π₁ A κ C).handle q).run s)).map
        (fun (a, s') => (a, Prod.map _root_.id rep s')) =
      Machine.closeEval (((execMachine π₂ A κ C).handle q).run s₂)
    rcases q with ⟨i, x⟩ | a
    · by_cases hi : i ∈ C
      · rw [execMachine_handle_inl_of_mem π₁ A κ C hi, execMachine_handle_inl_of_mem π₂ A κ C hi]
        uc_norm
      · have hL := congrArg (PMF.map fun (a, s') => (a, Prod.map _root_.id rep s'))
          (closeEval_execMachine_handle_inl_of_notMem π₁ A κ C hi x s)
        have hR' := closeEval_execMachine_handle_inl_of_notMem π₂ A κ C hi x s₂
        have h := congrArg (PMF.map fun p : Option Out × (π₂ κ C).State => (p.1, (s.1, p.2)))
          (hstep (.inl (i, x)) s.2)
        uc_norm at hL
        uc_norm [s₂] at hR'
        uc_norm at h
        exact hL.trans (h.trans hR'.symm)
    · have hL := congrArg (PMF.map fun (a, s') => (a, Prod.map _root_.id rep s'))
        (closeEval_execMachine_handle_inr π₁ A κ C a s)
      have hR' := closeEval_execMachine_handle_inr π₂ A κ C a s₂
      have hrun := ProbOracleComp.runWith_map_state
        (fun q' t => Machine.closeEval (((corruptRouter C (π₁ κ C)).handle (.inr q')).run t))
        (fun q' t => Machine.closeEval (((corruptRouter C (π₂ κ C)).handle (.inr q')).run t))
        rep hR (((A κ C).handle a).run s.1) s.2
      have h := congrArg (PMF.map fun p : (AdvR × (A κ C).State) × (π₂ κ C).State =>
        (p.1.1, (p.1.2, p.2))) hrun
      rw [closeEval_runFrom_liftNet] at hL hR'
      uc_norm at hL
      uc_norm [s₂] at hR'
      uc_norm at h
      exact hL.trans (h.trans hR'.symm)
  have hinitM : (execMachine π₁ A κ C).init.eval.map (Prod.map _root_.id rep) =
      (execMachine π₂ A κ C).init.eval := by
    rw [eval_execMachine_init, eval_execMachine_init]
    uc_norm [← hinit]
  exact SSP.eval_run_eq_of_represent
    (execMachine π₁ A κ C) (execMachine π₂ A κ C) (Prod.map _root_.id rep) hinitM hM (Z κ z)

/-! ### 3. `{Resource : Type*}`-polymorphic concrete `Game.IndistinguishableWithin` transfers -/

/-- `{Resource : Type*}`-polymorphic concrete `Game.IndistinguishableWithin` transfer for protocol
closeness under an arbitrary adversary `A` with external network query budget `qA κ` and any
environment admissibility predicate `Within` implying external query budget `qZ κ r`. -/
theorem ucGame_indistinguishableWithin_of_protocol_closeTo {Resource : Type*}
    {π₁ π₂ : Protocol n In Out NetQ NetR}
    {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop}
    {qZ : ℕ → Resource → ℕ} {qA : ℕ → ℕ} {δ ε : ℕ → ℝ≥0}
    (rep : ∀ κ C, (π₁ κ C).State → (π₂ κ C).State)
    (hinit : ∀ κ C, CloseTo ((π₁ κ C).init.eval.map (rep κ C)) (π₂ κ C).init.eval (δ κ))
    (hstep : ∀ κ C q s, CloseTo
      ((Machine.closeEval (((π₁ κ C).handle q).run s)).map (Prod.map _root_.id (rep κ C)))
      (Machine.closeEval (((π₂ κ C).handle q).run (rep κ C s))) (ε κ))
    (hA : ∀ κ C a sA, ProbOracleComp.IsQueryBounded (((A κ C).handle a).run sA) (qA κ))
    (hWithin : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (qZ κ r)) :
    Game.IndistinguishableWithin (ucGame π₁ A) (ucGame π₂ A) Within
      (fun κ r => δ κ + (qZ κ r : ℝ≥0) * (max 1 (qA κ) * ε κ)) := fun κ r test hw => by
  have hc := closeTo_eval_exec_of_protocol π₁ π₂ A test.corrupted test.env κ test.aux
    (rep κ test.corrupted) (hinit κ test.corrupted) (hstep κ test.corrupted)
    (hA κ test.corrupted) (hWithin κ r test hw)
  dsimp only [ucGame]
  refine Game.closeTo_iff_advantage_le.mp ?_
  simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast] using hc

/-- `{Resource : Type*}`-polymorphic concrete `Game.IndistinguishableWithin` transfer for adversary
closeness against a fixed protocol `π` from adversary handle-level closeness: only adversary queries
`.inr a` contribute to `qAdv κ r`, while party queries and private coins are free. -/
theorem ucGame_indistinguishableWithin_of_adversary_closeTo {Resource : Type*}
    {π : Protocol n In Out NetQ NetR}
    {A₁ A₂ : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop}
    {qAdv : ℕ → Resource → ℕ} {δA εA : ℕ → ℝ≥0}
    (repA : ∀ κ C, (A₁ κ C).State → (A₂ κ C).State)
    (hinitA : ∀ κ C, CloseTo ((A₁ κ C).init.eval.map (repA κ C)) (A₂ κ C).init.eval (δA κ))
    (hstepA : ∀ κ C {σ : Type}
      (O : (q : RoutedNetQ n In NetQ) → StateT σ PMF (RoutedNetR Out NetR))
      a sA (sσ : σ), CloseTo
        ((ProbOracleComp.runWith O (((A₁ κ C).handle a).run sA) sσ).map
          (Prod.map (Prod.map _root_.id (repA κ C)) _root_.id))
        (ProbOracleComp.runWith O (((A₂ κ C).handle a).run (repA κ C sA)) sσ) (εA κ))
    (hWithin : ∀ κ r test, Within κ r test →
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
        (test.env κ test.aux) (qAdv κ r)) :
    Game.IndistinguishableWithin (ucGame π A₁) (ucGame π A₂) Within
      (fun κ r => δA κ + (qAdv κ r : ℝ≥0) * εA κ) := fun κ r test hw => by
  have hc := closeTo_eval_exec_of_adversary π A₁ A₂ test.corrupted test.env κ test.aux
    (repA κ test.corrupted) (hinitA κ test.corrupted) (hstepA κ test.corrupted)
    (hWithin κ r test hw)
  dsimp only [ucGame]
  refine Game.closeTo_iff_advantage_le.mp ?_
  simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast] using hc

end Cslib.Crypto.Protocols.UC
