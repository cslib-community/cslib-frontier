/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

/-!
# Shared static-corruption routing steps and network-call batching for UC protocols

Provides general routing infrastructure for UC `IdealFunctionality` instances behind
`corruptRouter` (`IdealFunctionality.routedStep`, `IdealFunctionality.routedStep_eq_corruptRouter`,
`IdealFunctionality.routedStep_run_pure`, and deterministic `corruptRouter` single-step equations),
together with sequential network-call batching (`queryNetAll`, `runFrom_liftNet_queryNetAll`,
`isQueryBounded_queryNetAll`) used across UC constructions.

## Main definitions

* `Cslib.Crypto.Protocols.UC.IdealFunctionality.routedStep`: one step of a functionality seen
  through static-corruption routing.
* `Cslib.Crypto.Protocols.UC.queryNetAll`: issue a list of network queries in order and ignore the
  replies.

## Main results

* `Cslib.Crypto.Protocols.UC.IdealFunctionality.routedStep_eq_corruptRouter`: the routed step is
  the network port of the ideal protocol behind `corruptRouter`.
* `Cslib.Crypto.Protocols.UC.IdealFunctionality.routedStep_run_pure`: pure-handler unfolding for
  `IdealFunctionality.routedStep`.
* `Cslib.Crypto.Protocols.UC.IdealFunctionality.corruptRouter_handle_inl_run_pure`,
  `Cslib.Crypto.Protocols.UC.IdealFunctionality.corruptRouter_handle_inr_inl_run_pure`,
  `Cslib.Crypto.Protocols.UC.IdealFunctionality.corruptRouter_handle_inr_inr_run_pure`,
  `Cslib.Crypto.Protocols.UC.IdealFunctionality.corruptRouter_handle_inr_run_pure`: deterministic
  `corruptRouter` step laws.
* `Cslib.Crypto.Protocols.UC.runFrom_liftNet_queryNet_pure`,
  `Cslib.Crypto.Protocols.UC.runFrom_liftNet_queryNet_map_pure`,
  `Cslib.Crypto.Protocols.UC.runFrom_liftNet_queryNetAll`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_queryNetAll`: network-call evaluation and query
  budgets.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: the UC framework.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Routed steps -/

/-- One step of the functionality `G` as it is seen through static-corruption routing with
corrupted parties `C`: an input to a corrupted party runs the party's step, an input to an honest
party is refused, and a backdoor query runs the backdoor step. A protocol that keeps the state of
`G` and answers its network port with this step embeds `G`
(`IdealFunctionality.routedStep_eq_corruptRouter`). -/
def IdealFunctionality.routedStep {n : ℕ} {In Out BackQ BackR : Type}
    (G : IdealFunctionality n In Out BackQ BackR) (C : Finset (Fin n)) :
    RoutedNetQ n In BackQ → StateT G.State ProbComp (RoutedNetR Out BackR) :=
  routeNet C G.onInput G.onBackdoor

/-- Library infrastructure (no cited result): the routed step of a functionality is the network
port of its ideal protocol behind `corruptRouter`, as a private sample of the caller. -/
theorem IdealFunctionality.routedStep_eq_corruptRouter {n : ℕ} {In Out BackQ BackR : Type}
    (G : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    (q : RoutedNetQ n In BackQ) (s : G.State) :
    ((corruptRouter C (G.toProtocol κ C)).handle (.inr q)).run s =
      ProbOracleComp.sample ((G.routedStep C q).run s) := by
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
      simp only [IdealFunctionality.routedStep, routeNet, hi, ↓reduceIte, StateT.run_map,
        ProbOracleComp.sample_map]
      exact StateT.run_map _ _ _
    · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
      simp only [IdealFunctionality.routedStep, routeNet, hi, ↓reduceIte]
      rfl
  · rw [corruptRouter_handle_inr_inr]
    simp only [IdealFunctionality.routedStep, routeNet, StateT.run_map, ProbOracleComp.sample_map]
    exact StateT.run_map _ _ _

/-- Library infrastructure (no cited result): if the handlers of a functionality return the step
functions `onIn` and `onBack`, its routed step returns `routedPure`. -/
theorem IdealFunctionality.routedStep_run_pure {n : ℕ} {In Out BackQ BackR : Type}
    (G : IdealFunctionality n In Out BackQ BackR) (C : Finset (Fin n))
    {onIn : Fin n → In → G.State → Option Out × G.State}
    {onBack : BackQ → G.State → BackR × G.State}
    (hIn : ∀ i x s, (G.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (G.onBackdoor q).run s = pure (onBack q s))
    (q : RoutedNetQ n In BackQ) (s : G.State) :
    (G.routedStep C q).run s = pure (routedPure C onIn onBack q s) := by
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · simp only [IdealFunctionality.routedStep, routedPure, routeNet, hi, ↓reduceIte]
      rw [StateT.run_map, hIn, map_pure]
      rfl
    · simp only [IdealFunctionality.routedStep, routedPure, routeNet, hi, ↓reduceIte]
      rfl
  · simp only [IdealFunctionality.routedStep, routedPure, routeNet]
    rw [StateT.run_map, hBack, map_pure]
    rfl

/-! ### Deterministic functionalities behind static-corruption routing -/

/-- Library infrastructure (no cited result): a party activation of a deterministic functionality
behind `corruptRouter` runs `onIn` only for honest parties. -/
theorem IdealFunctionality.corruptRouter_handle_inl_run_pure {n : ℕ} {In Out BackQ BackR : Type}
    (G : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    {onIn : Fin n → In → G.State → Option Out × G.State}
    (hIn : ∀ i x s, (G.onInput i x).run s = pure (onIn i x s)) (i : Fin n) (x : In)
    (s : G.State) :
    ((corruptRouter C (G.toProtocol κ C)).handle (.inl (i, x))).run s =
      pure (if i ∈ C then (none, s) else onIn i x s) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inl_of_mem C _ hi]
    simp only [hi, ↓reduceIte]
    rfl
  · rw [corruptRouter_handle_inl_of_notMem C _ hi]
    simp only [hi, ↓reduceIte]
    change ProbOracleComp.sample ((G.onInput i x).run s) = _
    rw [hIn]
    rfl

/-- Library infrastructure (no cited result): a routed party network query of a deterministic
functionality behind `corruptRouter` runs `onIn` only for corrupted parties. -/
theorem IdealFunctionality.corruptRouter_handle_inr_inl_run_pure {n : ℕ} {In Out BackQ BackR : Type}
    (G : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    {onIn : Fin n → In → G.State → Option Out × G.State}
    (hIn : ∀ i x s, (G.onInput i x).run s = pure (onIn i x s)) (i : Fin n) (x : In)
    (s : G.State) :
    ((corruptRouter C (G.toProtocol κ C)).handle (.inr (.inl (i, x)))).run s =
      pure (if i ∈ C then ((Sum.inl (onIn i x s).1 : RoutedNetR Out BackR), (onIn i x s).2)
        else (Sum.inl none, s)) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
    refine (StateT.run_map _ _ _).trans ?_
    simp only [hi, ↓reduceIte]
    change _ <$> ProbOracleComp.sample ((G.onInput i x).run s) = _
    rw [hIn]
    rfl
  · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
    simp only [hi, ↓reduceIte]
    rfl

/-- Library infrastructure (no cited result): a backdoor network query of a deterministic
functionality behind `corruptRouter` runs `onBack`. -/
theorem IdealFunctionality.corruptRouter_handle_inr_inr_run_pure {n : ℕ} {In Out BackQ BackR : Type}
    (G : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    {onBack : BackQ → G.State → BackR × G.State}
    (hBack : ∀ q s, (G.onBackdoor q).run s = pure (onBack q s)) (q : BackQ) (s : G.State) :
    ((corruptRouter C (G.toProtocol κ C)).handle (.inr (.inr q))).run s =
      pure ((Sum.inr (onBack q s).1 : RoutedNetR Out BackR), (onBack q s).2) := by
  rw [corruptRouter_handle_inr_inr]
  refine (StateT.run_map _ _ _).trans ?_
  change _ <$> ProbOracleComp.sample ((G.onBackdoor q).run s) = _
  rw [hBack]
  rfl

/-- Library infrastructure (no cited result): any network activation of a deterministic
functionality behind `corruptRouter` evaluates to `routedPure`. -/
theorem IdealFunctionality.corruptRouter_handle_inr_run_pure {n : ℕ} {In Out BackQ BackR : Type}
    (G : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    {onIn : Fin n → In → G.State → Option Out × G.State}
    {onBack : BackQ → G.State → BackR × G.State}
    (hIn : ∀ i x s, (G.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (G.onBackdoor q).run s = pure (onBack q s))
    (q : RoutedNetQ n In BackQ) (s : G.State) :
    ((corruptRouter C (G.toProtocol κ C)).handle (.inr q)).run s =
      pure (routedPure C onIn onBack q s) := by
  rw [G.routedStep_eq_corruptRouter κ C q s, G.routedStep_run_pure C hIn hBack]
  rfl

/-! ### Batching network calls -/

/-- Issue the network calls of a list in order and ignore the replies. -/
def queryNetAll {Q R : Type} (qs : List Q) : ProbOracleComp (netSpec Q R) Unit :=
  qs.foldlM (fun _ q => (fun _ => ()) <$> queryNet q) ()

/-- Library infrastructure (no cited result): one network call against a deterministic protocol-port
machine evaluates to `step q s`. -/
theorem runFrom_liftNet_queryNet_pure {n : ℕ} {In Out NetQ NetR : Type}
    (R : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (step : NetQ → R.State → NetR × R.State)
    (hstep : ∀ q s, (R.handle (.inr q)).run s = pure (step q s))
    (q : NetQ) (s : R.State) :
    R.runFrom (liftNet (queryNet q)) s = pure (step q s) := by
  dsimp only [liftNet]
  erw [Machine.liftRightProgram_query, Machine.runFrom_query, hstep]

/-- Library infrastructure (no cited result): a mapped network call against a deterministic
protocol-port machine maps `g` over `(step q s).1`. -/
theorem runFrom_liftNet_queryNet_map_pure {n : ℕ} {In Out NetQ NetR β : Type}
    (R : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (step : NetQ → R.State → NetR × R.State)
    (hstep : ∀ q s, (R.handle (.inr q)).run s = pure (step q s))
    (g : NetR → β) (q : NetQ) (s : R.State) :
    R.runFrom (liftNet (g <$> queryNet q)) s = pure (g (step q s).1, (step q s).2) := by
  dsimp only [liftNet]
  erw [Machine.liftRightProgram_map, Machine.runFrom_map, Machine.liftRightProgram_query,
    Machine.runFrom_query, hstep]
  rfl

/-- Library infrastructure (no cited result): running `queryNetAll qs` against a deterministic
protocol-port machine folds `(step q s).2` over `qs`. -/
theorem runFrom_liftNet_queryNetAll {n : ℕ} {In Out NetQ NetR : Type}
    (R : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (step : NetQ → R.State → NetR × R.State)
    (hstep : ∀ q s, (R.handle (.inr q)).run s = pure (step q s))
    (qs : List NetQ) (s : R.State) :
    R.runFrom (liftNet (queryNetAll (R := NetR) qs)) s =
      pure ((), qs.foldl (fun s q => (step q s).2) s) := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    rw [queryNetAll, List.foldlM_cons]
    exact (runFrom_liftNet_bind_of_pure R _
      (runFrom_liftNet_queryNet_map_pure R step hstep (fun _ => ()) q s)).trans (ih _)

/-- Library infrastructure (no cited result): `queryNetAll qs` makes at most `qs.length` calls. -/
theorem isQueryBounded_queryNetAll {Q R : Type} (qs : List Q) :
    (queryNetAll (R := R) qs).IsQueryBounded qs.length := by
  have hf : ∀ (_ : Unit) (q : Q),
      ((fun _ => ()) <$> queryNet (NetR := R) q).IsQueryBounded 1 := fun _ q =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  simpa only [queryNetAll, Nat.mul_one] using OracleComp.IsCostBounded.foldlM hf () qs

end Cslib.Crypto.Protocols.UC

end
