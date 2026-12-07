/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveDummyAdversary
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.PMFSwap

/-!
# Static-vs-adaptive UC emulation separation for erasing protocols

Original separation in this library's snapshot, call-bounded UC model
(`CslibFrontier.Crypto.Protocols.UC.Adaptive`): proves that the converse of
`CslibFrontier.Crypto.Protocols.UC.AdaptiveToStatic` (`AdaptiveEmulatesWithin.static_of_adaptive`,
`AdaptiveEmulates.static_of_adaptive`) fails even for a `1`-party `.erasing` protocol pair
(`staticVsAdaptReal`, `staticVsAdaptIdeal`). This is **not** a theorem of [Canetti2020] (which
models runtime-bounded PPT interactive Turing machines); in this library's call-bounded model,
local computation is unbounded and budgets count oracle calls together with private samples.

In `.static` mode (`adaptiveEmulatesWithin_static_sep`, `adaptiveEmulates_static_sep`),
`0 ∉ A.initial κ` prevents any post-invocation `.corrupt 0` report while `0 ∈ A.initial κ`
blocks honest-party activation via `.inl (.party 0 ())`, so a `0`-query dummy simulator
`staticSepDummySim C₀` mimics `staticVsAdaptReal` with `0` error and linear simulator overhead
`Polynomial.X` via `AdaptiveEmulatesDummyWithin.emulatesWithin`.

In `.adaptive` mode, the `3`-call environment `sepAdaptEnv` interacting with
`adaptiveDummyAdversary (fun _ => ∅) Unit Unit` flips a uniform bit via `ProbComp.unifFin 1`,
activates party `0` iff `u = 0`, and corrupts party `0` via `.inr (.corrupt 0)`, achieving
acceptance `1` on `staticVsAdaptReal` and exact acceptance `1 / 2` on `staticVsAdaptIdeal` for
every simulator `S` (`adaptiveAdvantage_sepAdapt_eq_half`), refuting concrete and asymptotic
`.adaptive` emulation (`not_adaptiveEmulatesDummyWithin_sepAdapt`,
`not_adaptiveEmulatesWithin_sepAdapt`, `not_adaptiveEmulates_sepAdapt`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.staticVsAdaptReal`: `1`-party `.erasing` protocol setting a secret
  flag upon activation and revealing it on corruption.
* `Cslib.Crypto.Protocols.UC.staticVsAdaptIdeal`: `1`-party `.erasing` protocol returning constant
  `false` view on corruption.
* `Cslib.Crypto.Protocols.UC.sepAdaptEnv`: `3`-call adaptive separating environment against
  `adaptiveDummyAdversary (fun _ => ∅) Unit Unit`.

## Main results

* `Cslib.Crypto.Protocols.UC.adaptiveEmulatesWithin_static_sep`,
  `Cslib.Crypto.Protocols.UC.adaptiveEmulates_static_sep`: unconditional `0`-error static emulation.
* `Cslib.Crypto.Protocols.UC.sepAdaptEnv_polyBounded`: constant call budget `Polynomial.C 3`.
* `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_sepAdapt_real`,
  `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_sepAdapt_ideal_eq_half`,
  `Cslib.Crypto.Protocols.UC.adaptiveAdvantage_sepAdapt_eq_half`: real acceptance `1`, ideal
  acceptance `1 / 2`, and exact distinguishing advantage `1 / 2` for every simulator `S`.
* `Cslib.Crypto.Protocols.UC.not_adaptiveEmulatesDummyWithin_sepAdapt`,
  `Cslib.Crypto.Protocols.UC.not_adaptiveEmulatesWithin_sepAdapt`,
  `Cslib.Crypto.Protocols.UC.not_adaptiveEmulates_sepAdapt`: concrete and asymptotic adaptive
  impossibility results.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020:
  call-bounded comparison context only; the separation itself is original to this library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped ENNReal NNReal

section Separation

/-! ### Static-secure, adaptively-broken concrete separation witness -/

/-- Real `1`-party `.erasing` protocol: starts at `false`, sets its secret flag to `true` upon any
party activation, and reveals the flag via `view` when party `0` is corrupted. -/
@[expose] def staticVsAdaptReal : AdaptiveProtocol 1 Unit Unit Unit Unit Bool where
  machine _ := {
    State := Bool
    init := pure false
    handle
      | .inl _, _ => pure (none, true)
      | .inr _, s => pure ((), s) }
  view _ _ s := s
  onCorrupt _ _ s := s
  memory := .erasing

/-- Ideal `1`-party `.erasing` protocol: constant `Unit` state returning `none` / `()` and fixed
view `false` upon corruption. -/
@[expose] def staticVsAdaptIdeal : AdaptiveProtocol 1 Unit Unit Unit Unit Bool where
  machine _ := {
    State := Unit
    init := pure ()
    handle
      | .inl _, _ => pure (none, ())
      | .inr _, _ => pure ((), ()) }
  view _ _ _ := false
  onCorrupt _ _ s := s
  memory := .erasing

private def staticSepDummySim (C₀ : ℕ → Finset (Fin 1)) :
    AdaptiveAdversary 1 Unit Unit Unit Unit Bool
      (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool) where
  initial := C₀
  machine κ := {
    State := Bool
    init := pure false
    handle
      | .party _ _, flag =>
        pure (.party none, if (0 : Fin 1) ∈ C₀ κ then true else flag)
      | .corrupt _, flag =>
        if (0 : Fin 1) ∈ C₀ κ then
          pure (.corrupt (some { current := flag, history := none }), flag)
        else pure (.corrupt none, flag)
      | .net _, flag => pure (.net (), flag) }

private theorem staticSepDummySim_polyBounded (C₀ : ℕ → Finset (Fin 1)) :
    (staticSepDummySim C₀).PolyBounded 0 := by
  intro κ
  rw [Polynomial.eval_zero]
  refine ⟨OracleComp.IsCostBounded.pure false 0, fun q _ => ?_⟩
  cases q <;> simp only [staticSepDummySim]
  · exact OracleComp.IsCostBounded.pure _ 0
  · split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0
  · exact OracleComp.IsCostBounded.pure _ 0

private theorem adaptiveExec_static_dummy_eq (C₀ : ℕ → Finset (Fin 1))
    (Z : AdaptiveEnvironment 1 Unit Unit (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool))
    (κ : ℕ) (z : List Bool) :
    adaptiveExec .static staticVsAdaptReal (adaptiveDummyAdversary C₀ Unit Unit) Z κ z =
      adaptiveExec .static staticVsAdaptIdeal (staticSepDummySim C₀) Z κ z := by
  rw [adaptiveExec_dummyAdversary]
  simp only [adaptiveExec, Machine.run, Machine.link]
  refine congrArg Machine.closeProgram ?_
  have hinit₁ : (adaptiveRouter .static staticVsAdaptReal κ (C₀ κ)).init =
      pure { inner := false, corrupted := C₀ κ, trace := fun _ => [false] } := by
    simp [adaptiveRouter, staticVsAdaptReal, AdaptiveProtocol.applyInitialCorruptions]
  erw [hinit₁, ProbOracleComp.sample_pure, pure_bind, sample_adaptiveExecMachine_init]
  simp only [staticVsAdaptIdeal, staticSepDummySim, AdaptiveProtocol.applyInitialCorruptions,
    List.finRange_succ, List.finRange_zero, List.foldl_cons,
    ProbOracleComp.sample_pure, pure_bind, map_eq_pure_bind]
  refine Machine.runFrom_intertwine (adaptiveRouter .static staticVsAdaptReal κ (C₀ κ))
    (adaptiveExecMachine .static staticVsAdaptIdeal (staticSepDummySim C₀) κ) (fun _ => True)
    (fun rs₁ x₂ => rs₁.corrupted = C₀ κ ∧ x₂.2.corrupted = C₀ κ ∧
      ((0 : Fin 1) ∈ C₀ κ → rs₁.inner = x₂.1))
    (Z κ z) (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    _ (false, _) ⟨rfl, rfl, fun _ => rfl⟩ (fun x => pure x.1) (fun x => pure x.1)
    (fun _ _ _ _ => rfl) fun q rs₁ ⟨flag, rs₂⟩ k₁ k₂ _ ⟨hc1, hc2, hfl⟩ hcont => ?_
  rcases q with (⟨i, x⟩ | _) | a
  · obtain rfl := Fin.eq_zero i
    erw [adaptiveExecMachine_handle_inl_party]
    dsimp only [adaptiveRouter, staticVsAdaptReal, StateT.run]
    by_cases h0 : (0 : Fin 1) ∈ C₀ κ <;>
      simp only [hc1 ▸ h0, hc2 ▸ h0, ↓reduceIte, staticVsAdaptIdeal, pure_bind]
    · exact hcont none _ _ ⟨hc1, hc2, hfl⟩
    · exact hcont none _ _ ⟨hc1, hc2, fun hc => absurd hc h0⟩
  · have hst : ((adaptiveRouter .static staticVsAdaptReal κ (C₀ κ)).handle (.inl .status)).run rs₁ =
        pure (rs₁.corrupted, rs₁) := rfl
    erw [hst, adaptiveExecMachine_handle_inl_status, pure_bind, pure_bind, hc1, hc2]
    exact hcont (C₀ κ) _ _ ⟨hc1, hc2, hfl⟩
  · have hsim (r : AdaptiveNetR Unit Unit Bool) (f' : Bool)
        (h : ((staticSepDummySim C₀).machine κ).handle a flag = pure (r, f')) :
        (adaptiveExecMachine .static staticVsAdaptIdeal (staticSepDummySim C₀) κ).handle
          (.inr a) (flag, rs₂) = pure (r, (f', rs₂)) := by
      dsimp only [adaptiveExecMachine, liftAdaptiveAdversary, Machine.comp, Machine.liftRight,
        StateT.run]
      erw [h, Machine.liftRightProgram_pure, Machine.runFrom_pure, map_pure]
      rfl
    dsimp only [adaptiveRouter, staticVsAdaptReal, AdaptiveProtocol.recordSnapshot,
      AdaptiveProtocol.corruptionReport, StateT.run]
    cases a with
    | party i _ =>
      obtain rfl := Fin.eq_zero i
      by_cases h0 : (0 : Fin 1) ∈ C₀ κ <;> simp only [hc1 ▸ h0, ↓reduceIte]
      · erw [hsim (.party none) true (by simp [staticSepDummySim, h0]), pure_bind, pure_bind]
        exact hcont (.party none) _ _ ⟨hc1, hc2, fun _ => rfl⟩
      · erw [hsim (.party none) flag (by simp [staticSepDummySim, h0]), pure_bind, pure_bind]
        exact hcont (.party none) _ _ ⟨hc1, hc2, fun hc => absurd hc h0⟩
    | corrupt i =>
      obtain rfl := Fin.eq_zero i
      by_cases h0 : (0 : Fin 1) ∈ C₀ κ <;> simp only [hc1 ▸ h0, ↓reduceIte, reduceCtorEq]
      · erw [hsim (.corrupt (some { current := flag, history := none })) flag
          (by simp [staticSepDummySim, h0]), pure_bind, pure_bind, hfl h0]
        exact hcont (.corrupt (some { current := flag, history := none })) _ _ ⟨hc1, hc2, hfl⟩
      · erw [hsim (.corrupt none) flag (by simp [staticSepDummySim, h0]), pure_bind, pure_bind]
        exact hcont (.corrupt none) _ _ ⟨hc1, hc2, hfl⟩
    | net _ =>
      erw [hsim (.net ()) flag rfl, pure_bind, pure_bind]
      exact hcont (.net ()) _ _ ⟨hc1, hc2, hfl⟩

/-- **Static separation security:** `staticVsAdaptReal` emulates `staticVsAdaptIdeal` in
`.static` mode with `0` error and linear simulator overhead `Polynomial.X`. -/
theorem adaptiveEmulatesWithin_static_sep :
    AdaptiveEmulatesWithin .static staticVsAdaptReal staticVsAdaptIdeal Polynomial.X
      (fun _ _ _ => 0) := by
  have hdum :
      AdaptiveEmulatesDummyWithin .static staticVsAdaptReal staticVsAdaptIdeal 0 (fun _ _ => 0) :=
    fun C₀ => ⟨staticSepDummySim C₀, staticSepDummySim_polyBounded C₀, fun Z _ _ κ z => by
      rw [adaptiveAdvantage, adaptiveExec_static_dummy_eq]
      exact (Game.advantage_self _).le⟩
  simpa only [compSimPoly, zero_add, mul_one, add_zero] using hdum.emulatesWithin

/-- **Asymptotic static separation security:** `staticVsAdaptReal` emulates `staticVsAdaptIdeal`
in `.static` mode. -/
theorem adaptiveEmulates_static_sep :
    AdaptiveEmulates .static staticVsAdaptReal staticVsAdaptIdeal :=
  adaptiveEmulatesWithin_static_sep.emulates (fun _ _ => negligible_zero)

/-- `3`-call adaptive environment separating `staticVsAdaptReal` from `staticVsAdaptIdeal` against
`adaptiveDummyAdversary (fun _ => ∅) Unit Unit`: flips a secret bit `u == 0` via
`ProbComp.unifFin 1`, activates party `0` iff `u = 0`, corrupts party `0` via `.inr (.corrupt 0)`,
and checks whether `current` equals `decide (u = 0)`. -/
@[expose] def sepAdaptEnv :
    AdaptiveEnvironment 1 Unit Unit (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool) :=
  fun _ _ => do
    let u ← ProbOracleComp.sample (ProbComp.unifFin 1)
    if u = 0 then
      let _ ← ProbOracleComp.query (Sum.inl (AdaptivePartyQ.party 0 ()))
      let rep ← ProbOracleComp.query (Sum.inr (AdaptiveNetQ.corrupt (NetQ := Unit) 0))
      pure (match rep with
        | AdaptiveNetR.corrupt (some r) => r.current
        | _ => false)
    else
      let rep ← ProbOracleComp.query (Sum.inr (AdaptiveNetQ.corrupt (NetQ := Unit) 0))
      pure (!(match rep with
        | AdaptiveNetR.corrupt (some r) => r.current
        | _ => false))

/-- Constant `Polynomial.C 3` call budget for `sepAdaptEnv`. -/
theorem sepAdaptEnv_polyBounded : sepAdaptEnv.PolyBounded (Polynomial.C 3) := by
  intro κ z
  rw [Polynomial.eval_C]
  dsimp only [sepAdaptEnv]
  refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 2) fun u =>
    ?_).mono (by omega)
  split_ifs
  · refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun _ => ?_
    exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 0
  · refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 0).mono (by omega)

/-- Exact probability-`1` real execution output for
`(staticVsAdaptReal, adaptiveDummyAdversary (fun _ => ∅) Unit Unit)` against `sepAdaptEnv`. -/
theorem eval_adaptiveExec_sepAdapt_real (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive staticVsAdaptReal (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
      sepAdaptEnv κ z).eval = PMF.pure true := by
  rw [adaptiveExec_dummyAdversary]
  simp only [Machine.run, Machine.link]
  change Machine.closeEval _ = PMF.pure true
  let rs₀ : AdaptiveRouterState Bool Bool 1 :=
    { inner := false, corrupted := ∅, trace := fun _ => [false] }
  have hinit : (adaptiveRouter .adaptive staticVsAdaptReal κ ∅).init = pure rs₀ := by
    simp [adaptiveRouter, staticVsAdaptReal, AdaptiveProtocol.applyInitialCorruptions, rs₀]
  erw [hinit, ProbOracleComp.sample_pure, pure_bind]
  dsimp only [sepAdaptEnv]
  erw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, map_bind,
    Machine.closeEval_bind, Machine.closeEval_sample, ProbComp.eval_unifFin]
  have hbranch : ∀ u : Fin 2,
      Machine.closeEval (Prod.fst <$>
        (adaptiveRouter .adaptive staticVsAdaptReal κ ∅).runFrom
          (if u = 0 then do
            let _ ← ProbOracleComp.query
              (spec := adaptiveExecSpec 1 Unit Unit (AdaptiveNetQ 1 Unit Unit)
                (AdaptiveNetR Unit Unit Bool)) (.inl (.party 0 ()))
            let rep ← ProbOracleComp.query
              (spec := adaptiveExecSpec 1 Unit Unit (AdaptiveNetQ 1 Unit Unit)
                (AdaptiveNetR Unit Unit Bool)) (.inr (.corrupt 0))
            pure (match rep with | .corrupt (some r) => r.current | _ => false)
          else do
            let rep ← ProbOracleComp.query
              (spec := adaptiveExecSpec 1 Unit Unit (AdaptiveNetQ 1 Unit Unit)
                (AdaptiveNetR Unit Unit Bool)) (.inr (.corrupt 0))
            pure (!(match rep with | .corrupt (some r) => r.current | _ => false)))
          rs₀) =
        PMF.pure true := by
    intro u
    rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨j, rfl⟩
    · simp only [↓reduceIte]
      erw [Machine.runFrom_bind, Machine.runFrom_query]
      simp only [adaptiveRouter, staticVsAdaptReal, StateT.run, rs₀, Finset.notMem_empty,
        ↓reduceIte, pure_bind]
      erw [Machine.runFrom_bind, Machine.runFrom_query]
      simp only [AdaptiveProtocol.corruptionReport, AdaptiveProtocol.recordSnapshot, StateT.run,
        Finset.notMem_empty, ↓reduceIte, pure_bind]
      erw [Machine.runFrom_pure, map_pure, Machine.closeEval_pure]
    · obtain rfl := Fin.eq_zero j
      simp only [Fin.succ_ne_zero, ↓reduceIte]
      erw [Machine.runFrom_bind, Machine.runFrom_query]
      simp only [adaptiveRouter, staticVsAdaptReal, AdaptiveProtocol.corruptionReport, StateT.run,
        Finset.notMem_empty, ↓reduceIte, pure_bind, rs₀]
      erw [Machine.runFrom_pure, map_pure, Machine.closeEval_pure]
      rfl
  exact (congrArg (PMF.bind _) (funext hbranch)).trans (PMF.bind_const _ _)

private theorem ideal_erasing_corrupt_intertwine (C₀ : Finset (Fin 1)) (κ : ℕ) {α β : Type}
    (netProg :
      ProbOracleComp (netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)) α)
    (rs₁ rs₂ : AdaptiveRouterState Unit Bool 1) (hC : rs₁.corrupted = rs₂.corrupted)
    (f g : α × AdaptiveRouterState Unit Bool 1 → ProbOracleComp OracleSpec.empty β)
    (hfg : ∀ a rs₁' rs₂', rs₁'.corrupted = rs₂'.corrupted → f (a, rs₁') = g (a, rs₂')) :
    ((adaptiveRouter .adaptive staticVsAdaptIdeal κ C₀).runFrom (liftAdaptiveNet netProg) rs₁ >>=
        f) =
      ((adaptiveRouter .adaptive staticVsAdaptIdeal κ C₀).runFrom (liftAdaptiveNet netProg) rs₂ >>=
        g) := by
  refine Machine.runFrom_interpret_intertwine (adaptiveRouter .adaptive staticVsAdaptIdeal κ C₀)
    (adaptiveRouter .adaptive staticVsAdaptIdeal κ C₀)
    (fun q => ProbOracleComp.query
      (spec := adaptiveProtocolSpec 1 Unit Unit Unit Unit Bool) (Sum.inr q))
    (fun q => ProbOracleComp.query
      (spec := adaptiveProtocolSpec 1 Unit Unit Unit Unit Bool) (Sum.inr q))
    (fun _ => True) (fun s₁ s₂ => s₁.corrupted = s₂.corrupted) netProg
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) rs₁ rs₂ hC f g
    hfg fun q s₁' s₂' k₁ k₂ _ hs hcont => ?_
  erw [Machine.runFrom_query, Machine.runFrom_query]
  dsimp only [adaptiveRouter, staticVsAdaptIdeal, AdaptiveProtocol.corruptionReport, StateT.run]
  cases q with
  | party i _ =>
    by_cases hi : i ∈ s₁'.corrupted <;>
      simp only [hi, hs ▸ hi, ↓reduceIte, pure_bind] <;>
      exact hcont (.party none) _ _ hs
  | corrupt i =>
    by_cases hi : i ∈ s₁'.corrupted <;>
      simp only [hi, hs ▸ hi, ↓reduceIte] <;>
      exact hcont (.corrupt (some { current := false, history := none })) _ _ (by simp [hs])
  | net _ =>
    simp only [pure_bind]
    exact hcont (.net ()) _ _ hs

private theorem sepAdapt_ideal_party0_noop
    (S : AdaptiveAdversary 1 Unit Unit Unit Unit Bool
      (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool))
    (κ : ℕ) (sA : (S.machine κ).State) (rs : AdaptiveRouterState Unit Bool 1)
    (k : ProbOracleComp (adaptiveExecSpec 1 Unit Unit (AdaptiveNetQ 1 Unit Unit)
      (AdaptiveNetR Unit Unit Bool)) Bool) :
    Prod.fst <$> (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ).runFrom
        (ProbOracleComp.query (.inl (.party 0 ())) >>= fun _ => k) (sA, rs) =
      Prod.fst <$> (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ).runFrom k (sA, rs) := by
  by_cases h0 : (0 : Fin 1) ∈ rs.corrupted
  · erw [Machine.runFrom_bind, Machine.runFrom_query, adaptiveExecMachine_handle_inl_party]
    simp only [h0, ↓reduceIte]
    erw [pure_bind]
    rfl
  · erw [Machine.runFrom_bind, Machine.runFrom_query, adaptiveExecMachine_handle_inl_party]
    simp only [h0, ↓reduceIte, staticVsAdaptIdeal, StateT.run, pure_bind]
    rw [map_eq_pure_bind, map_eq_pure_bind]
    refine Machine.runFrom_intertwine (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ)
      (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ) (fun _ => True)
      (fun x₁ x₂ => x₁.1 = x₂.1 ∧ x₁.2.corrupted = x₂.2.corrupted) k
      (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
      (sA, staticVsAdaptIdeal.recordSnapshot κ () rs.corrupted rs.trace)
      (sA, rs) ⟨rfl, rfl⟩
      (fun x => pure x.1) (fun x => pure x.1) (fun _ _ _ _ => rfl)
      fun q ⟨sA₁, rs₁⟩ ⟨sA₂, rs₂⟩ k₁ k₂ _ ⟨hA, hC⟩ hcont => ?_
    dsimp only at hA
    subst hA
    rcases q with (⟨i, x⟩ | _) | a
    · erw [adaptiveExecMachine_handle_inl_party, adaptiveExecMachine_handle_inl_party]
      by_cases hi : i ∈ rs₁.corrupted <;>
        simp only [hi, hC ▸ hi, ↓reduceIte, staticVsAdaptIdeal] <;>
        exact hcont none _ _ ⟨rfl, by simpa [AdaptiveProtocol.recordSnapshot] using hC⟩
    · erw [adaptiveExecMachine_handle_inl_status, adaptiveExecMachine_handle_inl_status,
        pure_bind, pure_bind, hC]
      exact hcont rs₂.corrupted _ _ ⟨rfl, hC⟩
    · change (fun p => (p.1.1, (p.1.2, p.2))) <$>
          (adaptiveRouter .adaptive staticVsAdaptIdeal κ (S.initial κ)).runFrom
            (liftAdaptiveNet (((S.machine κ).handle a).run sA₁)) rs₁ >>= k₁ =
        (fun p => (p.1.1, (p.1.2, p.2))) <$>
          (adaptiveRouter .adaptive staticVsAdaptIdeal κ (S.initial κ)).runFrom
            (liftAdaptiveNet (((S.machine κ).handle a).run sA₁)) rs₂ >>= k₂
      erw [bind_map_left, bind_map_left]
      exact ideal_erasing_corrupt_intertwine (S.initial κ) κ _ rs₁ rs₂ hC _ _
        fun res rs₁' rs₂' hC' => hcont res.1 (res.2, rs₁') (res.2, rs₂') ⟨rfl, hC'⟩

/-- For **every** simulator `S`, `sepAdaptEnv` against `(staticVsAdaptIdeal, S)` in `.adaptive`
mode succeeds with exact probability `1 / 2`. -/
theorem eval_adaptiveExec_sepAdapt_ideal_eq_half
    (S : AdaptiveAdversary 1 Unit Unit Unit Unit Bool
      (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool))
    (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive staticVsAdaptIdeal S sepAdaptEnv κ z).eval true = (2 : ℝ≥0∞)⁻¹ := by
  let M := adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ
  let guessProg : ProbOracleComp
      (adaptiveExecSpec 1 Unit Unit (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool))
      Bool := do
    let rep ← ProbOracleComp.query (Sum.inr (AdaptiveNetQ.corrupt (NetQ := Unit) 0))
    pure (match rep with | .corrupt (some r) => r.current | _ => false)
  let μ : PMF Bool := Machine.closeEval (ProbOracleComp.sample M.init >>= fun s =>
    Prod.fst <$> M.runFrom guessProg s)
  have hneg :
      Machine.closeEval (ProbOracleComp.sample M.init >>= fun s => Prod.fst <$> M.runFrom (do
        let rep ← ProbOracleComp.query (Sum.inr (AdaptiveNetQ.corrupt (NetQ := Unit) 0))
        pure (!(match rep with | .corrupt (some r) => r.current | _ => false))) s) =
        μ.map Bool.not := by
    dsimp only [μ]
    rw [← Machine.closeEval_map]
    erw [map_bind (g := fun s => Prod.fst <$> M.runFrom guessProg s)]
    refine congrArg Machine.closeEval (bind_congr fun s => ?_)
    dsimp only [guessProg]
    erw [Machine.runFrom_bind, Machine.runFrom_bind, map_bind, Functor.map_map, map_bind]
    refine bind_congr fun x => ?_
    erw [Machine.runFrom_pure, Machine.runFrom_pure, map_pure]
  have hsplit :
      (adaptiveExec .adaptive staticVsAdaptIdeal S sepAdaptEnv κ z).eval =
        (Probability.PMF.uniformOfFintype (Fin 2)).bind fun u =>
          if u = 0 then μ else μ.map Bool.not := by
    simp only [adaptiveExec, Machine.run, Machine.link]
    change Machine.closeEval (ProbOracleComp.sample M.init >>= fun s =>
      Prod.fst <$> M.runFrom (sepAdaptEnv κ z) s) = _
    have hcomm :
        (ProbOracleComp.sample M.init >>= fun s => Prod.fst <$> M.runFrom (sepAdaptEnv κ z) s) =
          ProbOracleComp.sample M.init >>= fun s => ProbOracleComp.sample (ProbComp.unifFin 1) >>=
            fun u => Prod.fst <$> M.runFrom (if u = 0 then
              ProbOracleComp.query (.inl (.party 0 ())) >>= fun _ => guessProg
              else (do
                let rep ← ProbOracleComp.query (Sum.inr (AdaptiveNetQ.corrupt (NetQ := Unit) 0))
                pure (!(match rep with | .corrupt (some r) => r.current | _ => false)))) s := by
      refine bind_congr fun s => ?_
      dsimp only [sepAdaptEnv, guessProg]
      erw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, map_bind]
      rfl
    rw [hcomm, Machine.closeEval_bind]
    simp_rw [Machine.closeEval_bind, Machine.closeEval_sample (ProbComp.unifFin 1),
      ProbComp.eval_unifFin]
    pmf_hoist (Probability.PMF.uniformOfFintype (Fin 2))
    refine congrArg _ (funext fun u => ?_)
    split_ifs with hu
    · rw [← Machine.closeEval_bind]
      exact congrArg Machine.closeEval (bind_congr fun ⟨sA, rs⟩ =>
        sepAdapt_ideal_party0_noop S κ sA rs guessProg)
    · rw [← Machine.closeEval_bind, hneg]
  rw [hsplit, PMF.bind_apply]
  have hsum : μ true + μ false = 1 := by simpa [Fintype.sum_bool] using μ.tsum_coe
  simp only [Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat,
    Fin.isValue, tsum_fintype, Fin.sum_univ_two, ↓reduceIte, one_ne_zero, PMF.map_apply,
    Fintype.sum_bool, Bool.not_true, Bool.not_false, Bool.true_eq_false, zero_add]
  rw [← mul_add, hsum, mul_one]

/-- For every simulator `S`, `(staticVsAdaptReal, adaptiveDummyAdversary (fun _ => ∅) Unit Unit)`
and `(staticVsAdaptIdeal, S)` have exact distinguishing advantage `1 / 2` against `sepAdaptEnv`
in `.adaptive` mode. -/
theorem adaptiveAdvantage_sepAdapt_eq_half
    (S : AdaptiveAdversary 1 Unit Unit Unit Unit Bool
      (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool))
    (κ : ℕ) (z : List Bool) :
    adaptiveAdvantage .adaptive staticVsAdaptReal staticVsAdaptIdeal
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) S sepAdaptEnv κ z = (1 / 2 : ℝ≥0) := by
  have hreal : Game.succProbability (adaptiveExec .adaptive staticVsAdaptReal
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) sepAdaptEnv κ z).eval = 1 := by
    simp only [eval_adaptiveExec_sepAdapt_real, Game.succProbability, PMF.pure_apply,
      ↓reduceIte, ENNReal.toNNReal_one]
  have hideal : Game.succProbability
      (adaptiveExec .adaptive staticVsAdaptIdeal S sepAdaptEnv κ z).eval = 1 / 2 := by
    rw [Game.succProbability, eval_adaptiveExec_sepAdapt_ideal_eq_half]
    simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]
  apply NNReal.eq
  rw [adaptiveAdvantage, Game.coe_advantage, hreal, hideal]
  norm_num

/-- **Concrete dummy-adversary adaptive separation:** `staticVsAdaptReal` cannot `.adaptive`-emulate
`staticVsAdaptIdeal` against the dummy adversary whenever `ε (Polynomial.C 3) κ < 1 / 2` at some
`κ`. -/
theorem not_adaptiveEmulatesDummyWithin_sepAdapt
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (κ : ℕ) (hε : ε (Polynomial.C 3) κ < 1 / 2) :
    ¬ AdaptiveEmulatesDummyWithin .adaptive staticVsAdaptReal staticVsAdaptIdeal pD ε := by
  intro h
  obtain ⟨S, -, hadv⟩ := h (fun _ => ∅)
  have hb := hadv sepAdaptEnv (Polynomial.C 3) sepAdaptEnv_polyBounded κ []
  rw [adaptiveAdvantage_sepAdapt_eq_half] at hb
  exact absurd hb (not_le_of_gt hε)

/-- **Concrete adaptive separation (`¬ AdaptiveEmulatesWithin .adaptive`):** `staticVsAdaptReal`
cannot `.adaptive`-emulate `staticVsAdaptIdeal` whenever `ε 1 (Polynomial.C 3) κ < 1 / 2` at some
`κ`. -/
theorem not_adaptiveEmulatesWithin_sepAdapt
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (κ : ℕ) (hε : ε 1 (Polynomial.C 3) κ < 1 / 2) :
    ¬ AdaptiveEmulatesWithin .adaptive staticVsAdaptReal staticVsAdaptIdeal g ε :=
  fun h => not_adaptiveEmulatesDummyWithin_sepAdapt κ hε h.emulatesDummyWithin

/-- **Asymptotic adaptive separation (`¬ AdaptiveEmulates .adaptive`):** `staticVsAdaptReal` does
not `.adaptive`-emulate `staticVsAdaptIdeal` (strictly separating `.static` from `.adaptive`
emulation together with `adaptiveEmulates_static_sep`). -/
theorem not_adaptiveEmulates_sepAdapt :
    ¬ AdaptiveEmulates .adaptive staticVsAdaptReal staticVsAdaptIdeal := by
  intro h
  obtain ⟨S, _, _, hper⟩ := h _ _ (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) 1
    (adaptiveDummyAdversary_polyBounded (fun _ => ∅) Unit Unit)
  obtain ⟨ν, hν, hadv⟩ := hper (Polynomial.C 3)
  exact Cslib.Crypto.not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num)
    (negligible_of_le hν fun κ => by
      simpa [adaptiveAdvantage_sepAdapt_eq_half] using
        hadv sepAdaptEnv sepAdaptEnv_polyBounded κ [])

end Separation

end Cslib.Crypto.Protocols.UC
