/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.SFE

/-!
# Concrete UC Security, Composition, and Separations for `fsfe` and `otSFE`

This module lifts the deterministic `n`-party SFE-with-abort ideal functionality `fsfe` and its
2-party oblivious-transfer instantiation `otSFE` (`CslibFrontier/Crypto/Protocols/UC/SFE.lean`)
into concrete resource-indexed security (`Game.IndistinguishableWithin`, `Game.SuccWithin`,
`RealizesWithin`, `EmulatesDummyWithin`) together with matching concrete counterexample breaks:

1. **Concrete SFE honest-input privacy (`Game.IndistinguishableWithin`):** lifts
   `eval_runFrom_fsfe_corrupt_eq`, `eval_runFrom_fsfe_corrupt_inputs_eq`,
   `eval_runFrom_fsfe_corrupt_preAllSubmitted_eq`, and
   `eval_runFrom_fsfe_corrupt_preDeliver_eq` to `0`-error concrete games over arbitrary resource
   predicates `Within`, paired with an explicit `2`-query output-distinguishing break (`= 1`
   advantage) when two honest input vectors induce distinct corrupted-party outputs.
2. **Concrete monotonicity, output/abort safety, and correctness (`Game.SuccWithin`):** lifts
   `SFEState.monotone_of_mem_support_runFrom`, `eval_exec_honestSFEEnv`, and
   `eval_exec_abortSFEEnv` to `0`-error state-monotonicity and protocol-agnostic observable
   output/abort safety games over arbitrary `ExecAdversary` and `Within`, paired with an explicit
   counterexample (`abortOverridesDeliveredSFE`) demonstrating why `SFEState.partyOutput` must check
   `delivered` before `aborted`.
3. **Concrete `otInSFEHybrid` UC realization and vertical composition:** lifts
   `exec_compose_otInSFEHybrid_eq`, `otInSFEHybrid_polyBounded`, and `otInSFESim_polyBounded` to
   `0`-error `Game.IndistinguishableWithin`, `EmulatesDummyWithin`, `RealizesWithin`, and concrete
   modular composition theorems for any protocol `π` realizing `otSFE M`.
4. **Concrete `otSFE` vs `fot` separation refutations (`= 1` advantage):** lifts
   `otSFE_sender_abort_differs_from_fot` and `otSFE_selective_deliver_zero` into unadapted
   hybrid wrappers (`naiveOTHybrid`, `selectiveDeliverHybrid`) and explicit environments proving
   that no simulator for `fot M` can UC-emulate unadapted `otSFE M` (`< 1` advantage fails over
   arbitrary `Within`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.sfeNetworkGame`,
  `Cslib.Crypto.Protocols.UC.WithinPreDeliver`,
  `Cslib.Crypto.Protocols.UC.sfeOutputDistNetProg`: concrete SFE network-port privacy game and
  `2`-query output distinguisher.
* `Cslib.Crypto.Protocols.UC.sfeMonotoneViolationGame`,
  `Cslib.Crypto.Protocols.UC.SFEOutputSafetyState`,
  `Cslib.Crypto.Protocols.UC.sfeOutputSafetyMonitor`,
  `Cslib.Crypto.Protocols.UC.sfeOutputSafetyGame`,
  `Cslib.Crypto.Protocols.UC.abortOverridesDeliveredSFE`,
  `Cslib.Crypto.Protocols.UC.sfeOutputSafetyBreakEnv`: concrete state-monotonicity and
  observable output/abort safety games with counterexample.
* `Cslib.Crypto.Protocols.UC.naiveOTHybrid`,
  `Cslib.Crypto.Protocols.UC.senderAbortSepEnv`,
  `Cslib.Crypto.Protocols.UC.selectiveDeliverHybrid`,
  `Cslib.Crypto.Protocols.UC.selectiveDeliverSepEnv`: unadapted OT-in-SFE hybrid wrappers and
  explicit separation environments against arbitrary `fot` simulators.

## Main results

* `Cslib.Crypto.Protocols.UC.fsfe_corrupt_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.fsfe_corrupt_inputs_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.fsfe_preAllSubmitted_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.fsfe_preDeliver_indistinguishableWithin`: `0`-error concrete SFE
  honest-input privacy bounds.
* `Cslib.Crypto.Protocols.UC.not_fsfe_corrupt_inputs_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.not_fsfe_corrupt_inputs_withinQueries`: `2`-query output separation
  refuting SFE privacy when corrupted outputs differ.
* `Cslib.Crypto.Protocols.UC.fsfe_monotone_succWithin`,
  `Cslib.Crypto.Protocols.UC.fsfe_outputSafety_succWithin`,
  `Cslib.Crypto.Protocols.UC.not_abortOverridesDeliveredSFE_outputSafety_succWithin`: `0`-error
  monotonicity/safety bounds for `fsfe` and sharpness break for `abortOverridesDeliveredSFE`.
* `Cslib.Crypto.Protocols.UC.otInSFEHybrid_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.otInSFEHybrid_emulatesDummyWithin`,
  `Cslib.Crypto.Protocols.UC.otInSFEHybrid_realizesWithin`,
  `Cslib.Crypto.Protocols.UC.otInSFEHybrid_realizes_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.realizesWithin_fot_of_realizesWithin_otSFE`,
  `Cslib.Crypto.Protocols.UC.emulatesDummyWithin_fot_of_emulatesDummyWithin_otSFE`: concrete
  `otInSFEHybrid` UC realization and vertical composition theorems.
* `Cslib.Crypto.Protocols.UC.not_compose_naiveOTHybrid_indistinguishableWithin_fot`,
  `Cslib.Crypto.Protocols.UC.not_realizesWithin_naiveOTHybrid_fot`,
  `Cslib.Crypto.Protocols.UC.not_realizes_naiveOTHybrid_fot`,
  `Cslib.Crypto.Protocols.UC.not_selectiveDeliver_indistinguishableWithin_fot`,
  `Cslib.Crypto.Protocols.UC.not_realizes_selectiveDeliverHybrid_fot`: exact `1`-advantage
  separations proving the necessity of suppressing sender `.query` in `otInSFEHybrid`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open Polynomial
open scoped NNReal

/-! ### Concrete SFE honest-input privacy (`Game.IndistinguishableWithin`) -/

/-- Network-and-corrupt-party concrete game executing `prog κ (z κ)` against `corruptRouter C` and
`(fsfe f).toProtocol κ C` starting from SFE state `s`. -/
@[expose] noncomputable def sfeNetworkGame {n : ℕ} {In Out : Type}
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out))
    (s : SFEState n In) (z : ℕ → List Bool)
    (prog : ℕ → List Bool → ProbOracleComp
      (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
        (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) Bool)
    (κ : ℕ) : Game :=
  (Prod.fst <$> Machine.closeProgram
    ((corruptRouter C ((fsfe f).toProtocol κ C)).runFrom (liftNet (prog κ (z κ))) s)).eval

/-- Auxiliary resource-predicate modifier restricting `Within` to programs that never invoke
`.deliver i` for a corrupted party `i ∈ C`. -/
@[expose] def WithinPreDeliver {n : ℕ} {In Out : Type} {Resource : Type*}
    (C : Finset (Fin n)) (z : ℕ → List Bool)
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp
        (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
          (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) Bool) → Prop)
    (κ : ℕ) (r : Resource)
    (prog : ℕ → List Bool → ProbOracleComp
      (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
        (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) Bool) : Prop :=
  Within κ r prog ∧
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) fun q =>
        match q with | .inr (.deliver i) => i ∉ C | _ => True)
      (prog κ (z κ))

/-- **Concrete honest-input privacy (post-output):** any `SFECorruptEquiv C f s₁ s₂` yields
`0`-error `Game.IndistinguishableWithin` over every resource predicate `Within`. -/
theorem fsfe_corrupt_indistinguishableWithin {n : ℕ} {In Out : Type}
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out))
    {s₁ s₂ : SFEState n In} (h : SFECorruptEquiv C f s₁ s₂) (z : ℕ → List Bool)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp
        (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
          (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun P κ => sfeNetworkGame C f s₁ z P κ)
      (fun P κ => sfeNetworkGame C f s₂ z P κ)
      Within (fun _ _ => 0) := by
  intro κ r P _
  dsimp only [sfeNetworkGame]
  rw [eval_runFrom_fsfe_corrupt_eq C f κ h (P κ (z κ)), Game.advantage_self]

/-- **Concrete honest-input privacy (input-vector form):** two full input vectors `x₁, x₂`
agreeing on `C` and inducing identical `f`-outputs on `C` achieve `0`-error
`Game.IndistinguishableWithin` over every `Within`. -/
theorem fsfe_corrupt_inputs_indistinguishableWithin {n : ℕ} {In Out : Type}
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out))
    {x₁ x₂ : Fin n → In} (hxC : ∀ i ∈ C, x₁ i = x₂ i) (hfC : ∀ i ∈ C, f x₁ i = f x₂ i)
    (delivered : Fin n → Bool) (aborted : Bool) (z : ℕ → List Bool) {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp
        (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
          (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun P κ => sfeNetworkGame C f { inputs := fun i => some (x₁ i), delivered, aborted } z P κ)
      (fun P κ => sfeNetworkGame C f { inputs := fun i => some (x₂ i), delivered, aborted } z P κ)
      Within (fun _ _ => 0) := by
  intro κ r P _
  dsimp only [sfeNetworkGame]
  rw [eval_runFrom_fsfe_corrupt_inputs_eq C f κ hxC hfC delivered aborted (P κ (z κ)),
    Game.advantage_self]

/-- **Concrete honest-input privacy (pre-all-submitted):** before all honest inputs arrive
(`∃ j ∉ C, s₁.inputs j = none`), `SFEPreOutputEquiv C s₁ s₂` yields `0`-error
`Game.IndistinguishableWithin` over every `Within`. -/
theorem fsfe_preAllSubmitted_indistinguishableWithin {n : ℕ} {In Out : Type}
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out))
    {s₁ s₂ : SFEState n In} (h : SFEPreOutputEquiv C s₁ s₂)
    (hhonest : ∃ j ∉ C, s₁.inputs j = none) (z : ℕ → List Bool) {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp
        (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
          (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun P κ => sfeNetworkGame C f s₁ z P κ)
      (fun P κ => sfeNetworkGame C f s₂ z P κ)
      Within (fun _ _ => 0) := by
  intro κ r P _
  dsimp only [sfeNetworkGame]
  rw [eval_runFrom_fsfe_corrupt_preAllSubmitted_eq C f κ h hhonest (P κ (z κ)), Game.advantage_self]

/-- **Concrete honest-input privacy (pre-output, post-submission):** under `WithinPreDeliver`,
`SFEPreOutputEquiv C s₁ s₂` yields `0`-error `Game.IndistinguishableWithin`. -/
theorem fsfe_preDeliver_indistinguishableWithin {n : ℕ} {In Out : Type}
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out))
    {s₁ s₂ : SFEState n In} (h : SFEPreOutputEquiv C s₁ s₂) (z : ℕ → List Bool) {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp
        (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
          (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun P κ => sfeNetworkGame C f s₁ z P κ)
      (fun P κ => sfeNetworkGame C f s₂ z P κ)
      (WithinPreDeliver C z Within) (fun _ _ => 0) := by
  intro κ r P hP
  dsimp only [sfeNetworkGame]
  rw [eval_runFrom_fsfe_corrupt_preDeliver_eq C f κ h (P κ (z κ)) hP.2, Game.advantage_self]

/-- Explicit `2`-query network-port distinguisher targeting corrupted party `iC`: delivers output to
`iC`, queries `(iC, .query)`, and tests equality with `expectedOut`. -/
@[expose] def sfeOutputDistNetProg {n : ℕ} {In Out : Type} [DecidableEq Out]
    (iC : Fin n) (expectedOut : Out) :
    ℕ → List Bool → ProbOracleComp
      (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
        (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) Bool := fun _ _ => do
  let _ ← ProbOracleComp.query
    (spec := netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
      (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n)))
    (Sum.inr (.deliver iC))
  let r ← ProbOracleComp.query
    (spec := netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
      (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n)))
    (Sum.inl (iC, .query))
  return match r with
    | .inl (some (.output y)) => decide (y = expectedOut)
    | _ => false

/-- `sfeOutputDistNetProg` makes at most `2` oracle queries. -/
theorem sfeOutputDistNetProg_isQueryBounded {n : ℕ} {In Out : Type} [DecidableEq Out]
    (iC : Fin n) (expectedOut : Out) (κ : ℕ) (aux : List Bool) :
    (sfeOutputDistNetProg (n := n) (In := In) iC expectedOut κ aux).IsQueryBounded 2 := by
  dsimp only [sfeOutputDistNetProg]
  exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp)

private theorem sfeNetworkGame_outputDist_eval {n : ℕ} {In Out : Type} [DecidableEq Out]
    {C : Finset (Fin n)} {f : (Fin n → In) → (Fin n → Out)} {iC : Fin n} (hiC : iC ∈ C)
    (expectedOut : Out) (x : Fin n → In) (delivered : Fin n → Bool) (z : ℕ → List Bool) (κ : ℕ) :
    sfeNetworkGame C f
        { inputs := fun i => some (x i), delivered := delivered, aborted := false } z
        (sfeOutputDistNetProg iC expectedOut) κ =
      PMF.pure (decide (f x iC = expectedOut)) := by
  let s0 : SFEState n In := { inputs := fun i => some (x i), delivered := delivered }
  let s1 : SFEState n In := { s0 with delivered := Function.update delivered iC true }
  dsimp only [sfeNetworkGame, sfeOutputDistNetProg, liftNet]
  have hstep1 : ((corruptRouter C ((fsfe f).toProtocol κ C)).handle
      (.inr (.inr (.deliver iC)))).run s0 = pure (.inr .ack, s1) := by
    dsimp only [corruptRouter, routeNet]
    erw [StateT.run_map]
    simp only [IdealFunctionality.toProtocol, fsfe, SFEState.backdoor, SFEState.allSubmitted,
      StateT.run, ProbOracleComp.sample_pure, s0, s1, Option.isSome_some, implies_true,
      Bool.not_false]
    erw [map_pure]; rfl
  have hstep2 : ((corruptRouter C ((fsfe f).toProtocol κ C)).handle
      (.inr (.inl (iC, .query)))).run s1 = pure (.inl (some (.output (f x iC))), s1) := by
    simp only [corruptRouter, routeNet, hiC, ↓reduceIte]
    erw [StateT.run_map]
    simp only [IdealFunctionality.toProtocol, fsfe, SFEState.input, SFEState.partyOutput,
      SFEState.eval?, StateT.run, ProbOracleComp.sample_pure, s1, s0, Function.update_self,
      Option.isSome_some, implies_true, ↓reduceIte, ↓reduceDIte, Option.get_some,
      Option.map_some]
    erw [map_pure]
  erw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query, Machine.runFrom_bind,
    Machine.runFrom_query, hstep1, pure_bind, Machine.liftRightProgram_bind,
    Machine.liftRightProgram_query, Machine.runFrom_bind, Machine.runFrom_query, hstep2,
    pure_bind]
  dsimp only [corruptRouter, IdealFunctionality.toProtocol]
  erw [Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure]

/-- When `f x₁ iC ≠ f x₂ iC` for some corrupted `iC ∈ C` (before abort), `sfeOutputDistNetProg`
achieves distinguishing advantage `1` on `sfeNetworkGame`. -/
theorem advantage_sfeNetworkGame_outputDist {n : ℕ} {In Out : Type} [DecidableEq Out]
    {C : Finset (Fin n)} {f : (Fin n → In) → (Fin n → Out)} {iC : Fin n} (hiC : iC ∈ C)
    {x₁ x₂ : Fin n → In} (hne : f x₁ iC ≠ f x₂ iC) (delivered : Fin n → Bool) (z : ℕ → List Bool)
    (κ : ℕ) :
    Game.advantage
      (sfeNetworkGame C f { inputs := fun i => some (x₁ i), delivered, aborted := false } z
        (sfeOutputDistNetProg iC (f x₁ iC)) κ)
      (sfeNetworkGame C f { inputs := fun i => some (x₂ i), delivered, aborted := false } z
        (sfeOutputDistNetProg iC (f x₁ iC)) κ) = 1 := by
  rw [sfeNetworkGame_outputDist_eval hiC, sfeNetworkGame_outputDist_eval hiC]
  simp [Game.advantage, Game.succProbability, hne.symm]

/-- Sharpness of `fsfe_corrupt_inputs_indistinguishableWithin`: whenever `f x₁ iC ≠ f x₂ iC` at
some `iC ∈ C`, no `Game.IndistinguishableWithin` bound `< 1` holds over any `Within` admitting
`sfeOutputDistNetProg`. -/
theorem not_fsfe_corrupt_inputs_indistinguishableWithin {n : ℕ} {In Out : Type} [DecidableEq Out]
    {C : Finset (Fin n)} {f : (Fin n → In) → (Fin n → Out)} {iC : Fin n} (hiC : iC ∈ C)
    {x₁ x₂ : Fin n → In} (hne : f x₁ iC ≠ f x₂ iC) (delivered : Fin n → Bool) (z : ℕ → List Bool)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp
        (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
          (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hZ : Within κ r (sfeOutputDistNetProg iC (f x₁ iC))) (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun P κ' =>
        sfeNetworkGame C f { inputs := fun i => some (x₁ i), delivered, aborted := false } z P κ')
      (fun P κ' =>
        sfeNetworkGame C f { inputs := fun i => some (x₂ i), delivered, aborted := false } z P κ')
      Within ε := by
  intro hind
  have hle := hind κ r (sfeOutputDistNetProg iC (f x₁ iC)) hZ
  rw [advantage_sfeNetworkGame_outputDist hiC hne delivered z κ] at hle
  exact (not_lt_of_ge hle) hε

/-- Concrete `Game.WithinQueries 2` specialization refuting SFE privacy when `f x₁ iC ≠ f x₂ iC`
at `iC ∈ C`. -/
theorem not_fsfe_corrupt_inputs_withinQueries {n : ℕ} {In Out : Type}
    {C : Finset (Fin n)} {f : (Fin n → In) → (Fin n → Out)} {iC : Fin n} (hiC : iC ∈ C)
    {x₁ x₂ : Fin n → In} (hne : f x₁ iC ≠ f x₂ iC) (delivered : Fin n → Bool) (z : ℕ → List Bool)
    {ε : ℕ → ℕ → ℝ≥0} (κ : ℕ) (hε : ε κ 2 < 1) :
    ¬ Game.IndistinguishableWithin
      (fun P κ' =>
        sfeNetworkGame C f { inputs := fun i => some (x₁ i), delivered, aborted := false } z P κ')
      (fun P κ' =>
        sfeNetworkGame C f { inputs := fun i => some (x₂ i), delivered, aborted := false } z P κ')
      Game.WithinQueries ε :=
  @not_fsfe_corrupt_inputs_indistinguishableWithin n In Out (Classical.typeDecidableEq Out)
    C f iC hiC x₁ x₂ hne delivered z ℕ Game.WithinQueries ε κ 2
    (@sfeOutputDistNetProg_isQueryBounded n In Out (Classical.typeDecidableEq Out)
      iC (f x₁ iC) κ []) hε

/-! ### Concrete monotonicity, output/abort safety, and correctness (`Game.SuccWithin`) -/

/-- Concrete state-monotonicity violation game for `fsfe f`: runs `prog κ (z κ)` against
`corruptRouter C ((fsfe f).toProtocol κ C)` from starting state `s` and returns `true` iff the
resulting state violates `SFEState.Monotone s out.2`. -/
@[expose] noncomputable def sfeMonotoneViolationGame {n : ℕ} {In Out : Type}
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out))
    (s : SFEState n In) (z : ℕ → List Bool)
    (prog : ℕ → List Bool → ProbOracleComp
      (protocolSpec n (SFEInput In) (SFEOutput Out) (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
        (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) Bool)
    (κ : ℕ) : Game :=
  let _ : Decidable (∃ _ : SFEState n In, True) := Classical.propDecidable _
  ProbComp.eval do
    let out ← Machine.closeProgram
      ((corruptRouter C ((fsfe f).toProtocol κ C)).runFrom (prog κ (z κ)) s)
    return @decide (¬ SFEState.Monotone s out.2) (Classical.propDecidable _)

private theorem succProbability_bind_eq_zero {α : Type*} (p : PMF α) (f : α → Game)
    (hf : ∀ a ∈ p.support, (f a) true = 0) :
    Game.succProbability (p.bind f) = 0 := by
  suffices h : (p.bind f) true = 0 by simp [Game.succProbability, h]
  erw [PMF.bind_apply, tsum_eq_zero_iff]
  intro a
  by_cases ha : a ∈ p.support
  · simp [hf a ha]
  · erw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

/-- **Concrete `0`-error state monotonicity for `fsfe`:** no program against `corruptRouter C` and
`(fsfe f).toProtocol` can violate `SFEState.Monotone s` under any resource predicate `Within`. -/
theorem fsfe_monotone_succWithin {n : ℕ} {In Out : Type}
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out))
    (s : SFEState n In) (z : ℕ → List Bool) {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp
        (protocolSpec n (SFEInput In) (SFEOutput Out) (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
          (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) Bool) → Prop) :
    Game.SuccWithin (fun P κ => sfeMonotoneViolationGame C f s z P κ) Within (fun _ _ => 0) := by
  intro κ r P _
  dsimp only [sfeMonotoneViolationGame]
  rw [ProbComp.eval_bind]
  refine le_of_eq (succProbability_bind_eq_zero _ _ fun x hx => ?_)
  have hm := SFEState.monotone_of_mem_support_runFrom f κ C (P κ (z κ)) s hx
  simp [hm]

/-- Honest evaluation agreement in concrete `Game.succProbability` form (`= 1`). -/
theorem succProbability_exec_honestSFEEnv {n : ℕ} {In Out : Type} [DecidableEq Out]
    (f : (Fin n → In) → (Fin n → Out)) (x : Fin n → In) (target : Fin n)
    (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (exec (fsfe f).toProtocol (dummyAdversary n _ _) ∅ (honestSFEEnv f x target) κ z).eval =
      1 := by
  rw [eval_exec_honestSFEEnv]
  simp [Game.succProbability]

/-- Abort correctness in concrete `Game.succProbability` form (`= 1`). -/
theorem succProbability_exec_abortSFEEnv {n : ℕ} {In Out : Type}
    (f : (Fin n → In) → (Fin n → Out)) (x : Fin n → In) (target : Fin n)
    (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (exec (fsfe f).toProtocol (dummyAdversary n _ _) ∅ (abortSFEEnv x target) κ z).eval =
      1 := by
  rw [eval_exec_abortSFEEnv]
  simp [Game.succProbability]

/-- State of the observable SFE output/abort-safety monitor wrapping `EM`. -/
structure SFEOutputSafetyState (n : ℕ) (Out S : Type) : Type where
  /-- First output value observed by honest party `i ∉ C`. -/
  seenOutput : Fin n → Option Out := fun _ => none
  /-- Whether honest party `i ∉ C` has observed `.aborted`. -/
  seenAborted : Fin n → Bool := fun _ => false
  /-- Raised iff an honest party observes inconsistent outputs or both `.output` and `.aborted`. -/
  violated : Bool := false
  /-- Underlying state of the monitored execution machine. -/
  inner : S

/-- Protocol-agnostic execution monitor checking that honest parties never observe inconsistent
outputs or both `.output` and `.aborted` (in either order) during an SFE UC execution. -/
@[expose] def sfeOutputSafetyMonitor {n : ℕ} {In Out AdvQ AdvR : Type} [DecidableEq Out]
    (C : Finset (Fin n))
    (EM : Machine OracleSpec.empty (execSpec n (SFEInput In) (SFEOutput Out) AdvQ AdvR)) :
    Machine OracleSpec.empty (execSpec n (SFEInput In) (SFEOutput Out) AdvQ AdvR) where
  State := SFEOutputSafetyState n Out EM.State
  init := (fun s => { inner := s }) <$> EM.init
  handle
    | .inl (i, .query) => fun st => do
      let res ← (EM.handle (.inl (i, .query))).run st.inner
      if _ : i ∉ C then
        match res.1 with
        | some (.output v) =>
          return (res.1,
            { st with
              seenOutput := match st.seenOutput i with
                | none => Function.update st.seenOutput i (some v)
                | some _ => st.seenOutput
              violated := st.violated || (st.seenAborted i || match st.seenOutput i with
                | none => false
                | some v₀ => decide (v ≠ v₀))
              inner := res.2 })
        | some .aborted =>
          return (res.1,
            { st with
              seenAborted := Function.update st.seenAborted i true
              violated := st.violated || (st.seenOutput i).isSome
              inner := res.2 })
        | none => return (none, { st with inner := res.2 })
      else return (res.1, { st with inner := res.2 })
    | .inl (i, .input val) => fun st => do
      let res ← (EM.handle (.inl (i, .input val))).run st.inner
      return (res.1, { st with inner := res.2 })
    | .inr aq => fun st => do
      let res ← (EM.handle (.inr aq)).run st.inner
      return (res.1, { st with inner := res.2 })

private theorem sfeOutputSafetyMonitor_handle_inl_input {n : ℕ} {In Out AdvQ AdvR : Type}
    [DecidableEq Out] (C : Finset (Fin n))
    (EM : Machine OracleSpec.empty (execSpec n (SFEInput In) (SFEOutput Out) AdvQ AdvR))
    (i : Fin n) (val : In) (st : SFEOutputSafetyState n Out EM.State) :
    ((sfeOutputSafetyMonitor C EM).handle (.inl (i, .input val))).run st =
      (fun res => (res.1, { st with inner := res.2 })) <$>
        (EM.handle (.inl (i, .input val))).run st.inner := by
  dsimp only [sfeOutputSafetyMonitor, StateT.run]
  rw [bind_pure_comp]

private theorem sfeOutputSafetyMonitor_handle_inr {n : ℕ} {In Out AdvQ AdvR : Type}
    [DecidableEq Out] (C : Finset (Fin n))
    (EM : Machine OracleSpec.empty (execSpec n (SFEInput In) (SFEOutput Out) AdvQ AdvR))
    (aq : AdvQ) (st : SFEOutputSafetyState n Out EM.State) :
    ((sfeOutputSafetyMonitor C EM).handle (.inr aq)).run st =
      (fun res => (res.1, { st with inner := res.2 })) <$> (EM.handle (.inr aq)).run st.inner := by
  dsimp only [sfeOutputSafetyMonitor, StateT.run]
  rw [bind_pure_comp]

/-- Concrete UC output/abort-safety game for any SFE protocol `π`, adversary `A`, corruption set
`C`, auxiliary-input schedule `z`, environment `Z`, and security parameter `κ`. -/
@[expose] noncomputable def sfeOutputSafetyGame {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    [DecidableEq Out]
    (π : Protocol n (SFEInput In) (SFEOutput Out) NetQ NetR)
    (A : ExecAdversary n (SFEInput In) (SFEOutput Out) NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (z : ℕ → List Bool)
    (Z : Environment n (SFEInput In) (SFEOutput Out) AdvQ AdvR) (κ : ℕ) : Game :=
  ProbComp.eval do
    let s ← (sfeOutputSafetyMonitor C (execMachine π A κ C)).init
    let out ← Machine.closeProgram
      ((sfeOutputSafetyMonitor C (execMachine π A κ C)).runFrom (Z κ (z κ)) s)
    return out.2.violated

private structure SafetyMonInv {n : ℕ} {In Out AdvQ AdvR : Type}
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out))
    (A : ExecAdversary n (SFEInput In) (SFEOutput Out)
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR)
    (κ : ℕ)
    (st : SFEOutputSafetyState n Out (execMachine (fsfe f).toProtocol A κ C).State) : Prop where
  not_violated : st.violated = false
  out_ok : ∀ i ∉ C, ∀ v, st.seenOutput i = some v →
    st.inner.2.delivered i = true ∧ st.inner.2.allSubmitted = true ∧
      st.inner.2.partyOutput f i = some (.output v)
  abort_ok : ∀ i ∉ C, st.seenAborted i = true →
    st.inner.2.aborted = true ∧ st.inner.2.delivered i = false

private theorem fsfe_step_aborted_preserves {n : ℕ} {In Out : Type}
    (f : (Fin n → In) → (Fin n → Out)) (κ : ℕ) (C : Finset (Fin n))
    (q₀ : (Fin n × SFEInput In) ⊕ SFEBackdoor n) (s : SFEState n In)
    (r : protocolSpec n (SFEInput In) (SFEOutput Out) (SFEBackdoor n) (SFEBackdoorReply n) q₀ ×
      SFEState n In)
    (hr : r ∈ (Machine.closeEval (((fsfe f).toProtocol κ C).handle q₀ |>.run s)).support) :
    s.aborted = true → r.2.aborted = true ∧ r.2.delivered = s.delivered := by
  intro hab
  rcases q₀ with ⟨i, x⟩ | bq
  · rw [show (((fsfe f).toProtocol κ C).handle (.inl (i, x))).run s =
        pure ((SFEState.input f i x s).1, (SFEState.input f i x s).2) from rfl] at hr
    obtain rfl := Machine.mem_support_closeEval_pure.mp hr
    cases x with
    | input val => dsimp only [SFEState.input]; split_ifs <;> exact ⟨hab, rfl⟩
    | query => exact ⟨hab, rfl⟩
  · rw [show (((fsfe f).toProtocol κ C).handle (.inr bq)).run s =
        pure ((SFEState.backdoor bq s).1, (SFEState.backdoor bq s).2) from rfl] at hr
    obtain rfl := Machine.mem_support_closeEval_pure.mp hr
    cases bq with
    | query => exact ⟨hab, rfl⟩
    | deliver j => simp [SFEState.backdoor, hab]
    | abort => exact ⟨rfl, rfl⟩

private theorem fsfe_corruptRouter_aborted_preserves_delivered {n : ℕ} {In Out α : Type}
    (f : (Fin n → In) → (Fin n → Out)) (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp
      (protocolSpec n (SFEInput In) (SFEOutput Out) (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
        (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) α)
    (s : SFEState n In) {x : α × SFEState n In}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fsfe f).toProtocol κ C)).runFrom prog s)).support)
    (hab : s.aborted = true) :
    x.2.delivered = s.delivered := by
  have hrel := corruptRouter_invariant_of_mem_support_runFrom C ((fsfe f).toProtocol κ C)
    (fun a b => a.aborted = true → b.aborted = true ∧ b.delivered = a.delivered)
    (fun _ h => ⟨h, rfl⟩)
    (fun {a b c} h₁ h₂ ha => ⟨(h₂ (h₁ ha).1).1, (h₂ (h₁ ha).1).2.trans (h₁ ha).2⟩)
    (fun q₀ s' r hr hs' => fsfe_step_aborted_preserves f κ C q₀ s' r hr hs')
    prog s hx
  exact (hrel hab).2

private theorem sfeState_partyOutput_of_monotone {n : ℕ} {In Out : Type}
    {f : (Fin n → In) → (Fin n → Out)} {s s' : SFEState n In}
    (hm : SFEState.Monotone s s') {i : Fin n} {v : Out}
    (hdel : s.delivered i = true) (hall : s.allSubmitted = true)
    (hout : s.partyOutput f i = some (.output v)) :
    s'.delivered i = true ∧ s'.allSubmitted = true ∧ s'.partyOutput f i = some (.output v) := by
  have hall_s : ∀ j : Fin n, (s.inputs j).isSome = true := by
    simpa [SFEState.allSubmitted] using hall
  have hin : s'.inputs = s.inputs := funext fun j => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hall_s j)
    rw [hw, hm.inputs_lock j w hw]
  have heval : s'.eval? f = s.eval? f := by simp [SFEState.eval?, hin]
  have hdel' : s'.delivered i = true := hm.delivered_mono i hdel
  have hall' : s'.allSubmitted = true := by simp [SFEState.allSubmitted, hin, hall_s]
  refine ⟨hdel', hall', ?_⟩
  simpa [SFEState.partyOutput, hdel, hdel', heval] using hout

private theorem fsfe_outputSafety_step_query_output {n : ℕ} {In Out AdvQ AdvR : Type}
    [DecidableEq Out] (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out))
    (A : ExecAdversary n (SFEInput In) (SFEOutput Out)
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR)
    (κ : ℕ) {i : Fin n} (hi : i ∉ C)
    (st : SFEOutputSafetyState n Out (execMachine (fsfe f).toProtocol A κ C).State)
    {v : Out} (hout : st.inner.2.partyOutput f i = some (.output v))
    (hpre : SafetyMonInv C f A κ st) :
    SafetyMonInv C f A κ
      { st with
        seenOutput := match st.seenOutput i with
          | none => Function.update st.seenOutput i (some v)
          | some _ => st.seenOutput
        violated := st.violated || (st.seenAborted i || match st.seenOutput i with
          | none => false
          | some v₀ => decide (v ≠ v₀)) } := by
  have hdel : st.inner.2.delivered i = true := by
    rcases Bool.dichotomy (st.inner.2.delivered i) with hd | hd
    · exfalso
      rcases Bool.dichotomy st.inner.2.aborted with hab | hab <;>
        simp [SFEState.partyOutput, hd, hab] at hout
    · exact hd
  have hall : st.inner.2.allSubmitted = true := by
    simp only [SFEState.partyOutput, hdel, ↓reduceIte, SFEState.eval?] at hout
    split_ifs at hout with hall' <;> [simpa [SFEState.allSubmitted] using hall'; cases hout]
  have hnab : st.seenAborted i = false := by
    by_contra hab
    obtain ⟨_, hd'⟩ := hpre.abort_ok i hi (Bool.eq_true_of_not_eq_false hab)
    rw [hd'] at hdel
    cases hdel
  have hbad : (match st.seenOutput i with | none => false | some v₀ => !decide (v = v₀)) =
      false := by
    cases ho : st.seenOutput i with
    | none => rfl
    | some v₀ =>
      obtain ⟨_, _, hp⟩ := hpre.out_ok i hi v₀ ho
      rw [hout] at hp
      cases hp
      simp
  refine ⟨by
      dsimp only
      simp [hpre.not_violated, hnab, hbad],
    fun j hj w hw => ?_, fun j hj hb => ?_⟩
  · dsimp only at hw
    by_cases hji : j = i
    · subst hji
      cases ho : st.seenOutput j with
      | none =>
        rw [ho] at hw
        dsimp only at hw
        rw [Function.update_self] at hw
        cases hw
        exact ⟨hdel, hall, hout⟩
      | some v₀ =>
        rw [ho] at hw
        dsimp only at hw
        exact hpre.out_ok j hj w hw
    · have : st.seenOutput j = some w := by
        cases ho : st.seenOutput j <;> cases ho' : st.seenOutput i <;> simp_all
      exact hpre.out_ok j hj w this
  · dsimp only at hb
    exact hpre.abort_ok j hj hb

private theorem fsfe_outputSafety_step_query_aborted {n : ℕ} {In Out AdvQ AdvR : Type}
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out))
    (A : ExecAdversary n (SFEInput In) (SFEOutput Out)
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR)
    (κ : ℕ) {i : Fin n} (hi : i ∉ C)
    (st : SFEOutputSafetyState n Out (execMachine (fsfe f).toProtocol A κ C).State)
    (hout : st.inner.2.partyOutput f i = some .aborted)
    (hpre : SafetyMonInv C f A κ st) :
    SafetyMonInv C f A κ
      { st with
        seenAborted := Function.update st.seenAborted i true
        violated := st.violated || (st.seenOutput i).isSome } := by
  have hndel : st.inner.2.delivered i = false ∧ st.inner.2.aborted = true := by
    rcases Bool.dichotomy (st.inner.2.delivered i) with hd | hd
    · rcases Bool.dichotomy st.inner.2.aborted with hab | hab
      · exfalso; simp [SFEState.partyOutput, hd, hab] at hout
      · exact ⟨hd, hab⟩
    · exfalso
      simp only [SFEState.partyOutput, hd, ↓reduceIte] at hout
      cases he : st.inner.2.eval? f <;> simp [he] at hout
  have hnone : st.seenOutput i = none := by
    cases ho : st.seenOutput i with
    | none => rfl
    | some v₀ =>
      obtain ⟨hd', _⟩ := hpre.out_ok i hi v₀ ho
      rw [hndel.1] at hd'; cases hd'
  refine ⟨by dsimp only; simp [hpre.not_violated, hnone],
    fun j hj w hw => hpre.out_ok j hj w hw, fun j hj hb => ?_⟩
  dsimp only at hb
  by_cases hji : j = i
  · subst hji; exact ⟨hndel.2, hndel.1⟩
  · rw [Function.update_of_ne hji] at hb; exact hpre.abort_ok j hj hb

private theorem fsfe_outputSafety_step_query {n : ℕ} {In Out AdvQ AdvR : Type} [DecidableEq Out]
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out))
    (A : ExecAdversary n (SFEInput In) (SFEOutput Out)
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR)
    (κ : ℕ) (i : Fin n)
    (st : SFEOutputSafetyState n Out (execMachine (fsfe f).toProtocol A κ C).State)
    {y : Option (SFEOutput Out) ×
      SFEOutputSafetyState n Out (execMachine (fsfe f).toProtocol A κ C).State}
    (hpre : SafetyMonInv C f A κ st)
    (hy : y ∈ (Machine.closeEval (((sfeOutputSafetyMonitor C
      (execMachine (fsfe f).toProtocol A κ C)).handle (.inl (i, .query))).run st)).support) :
    SafetyMonInv C f A κ y.2 := by
  dsimp only [sfeOutputSafetyMonitor, StateT.run] at hy
  erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy
  obtain ⟨res, hres, hy⟩ := hy
  by_cases hi : i ∈ C
  · change res ∈ (Machine.closeEval (((execMachine (fsfe f).toProtocol A κ C).handle
      (.inl (i, .query))).run st.inner)).support at hres
    erw [execMachine_handle_inl_of_mem _ _ _ _ hi, StateT.run_pure,
      Machine.mem_support_closeEval_pure] at hres
    subst hres; simp only [hi, not_true_eq_false, ↓reduceDIte] at hy
    rw [Machine.mem_support_closeEval_pure.mp hy]; exact hpre
  · change res ∈ (Machine.closeEval (((execMachine (fsfe f).toProtocol A κ C).handle
      (.inl (i, .query))).run st.inner)).support at hres
    erw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map,
      PMF.mem_support_map_iff] at hres
    obtain ⟨r, hr, hEq⟩ := hres
    rw [Machine.mem_support_closeEval_pure.mp hr] at hEq; cases hEq
    simp only [hi, not_false_eq_true, ↓reduceDIte] at hy
    cases hout : st.inner.2.partyOutput f i with
    | none =>
      simp only [SFEState.input, hout] at hy
      rw [Machine.mem_support_closeEval_pure.mp hy]; exact hpre
    | some out =>
      simp only [SFEState.input, hout] at hy
      cases out with
      | output v =>
        rw [Machine.mem_support_closeEval_pure.mp hy]
        exact fsfe_outputSafety_step_query_output C f A κ hi st hout hpre
      | aborted =>
        rw [Machine.mem_support_closeEval_pure.mp hy]
        exact fsfe_outputSafety_step_query_aborted C f A κ hi st hout hpre

private theorem fsfe_outputSafety_step {n : ℕ} {In Out AdvQ AdvR : Type} [DecidableEq Out]
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out))
    (A : ExecAdversary n (SFEInput In) (SFEOutput Out)
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR)
    (κ : ℕ) (q : (Fin n × SFEInput In) ⊕ AdvQ)
    (st : SFEOutputSafetyState n Out (execMachine (fsfe f).toProtocol A κ C).State)
    {y : execSpec n (SFEInput In) (SFEOutput Out) AdvQ AdvR q ×
      SFEOutputSafetyState n Out (execMachine (fsfe f).toProtocol A κ C).State}
    (hpre : SafetyMonInv C f A κ st)
    (hy : y ∈ (Machine.closeEval (((sfeOutputSafetyMonitor C
      (execMachine (fsfe f).toProtocol A κ C)).handle q).run st)).support) :
    SafetyMonInv C f A κ y.2 := by
  rcases q with ⟨i, x⟩ | aq
  · cases x with
    | query => exact fsfe_outputSafety_step_query C f A κ i st hpre hy
    | input val =>
      rw [sfeOutputSafetyMonitor_handle_inl_input] at hy
      erw [Machine.closeEval_map, PMF.mem_support_map_iff] at hy
      obtain ⟨res, hres, hy⟩ := hy
      subst hy
      by_cases hi : i ∈ C
      · erw [execMachine_handle_inl_of_mem _ _ _ _ hi, StateT.run_pure,
          Machine.mem_support_closeEval_pure] at hres
        subst hres; exact hpre
      · erw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map,
          PMF.mem_support_map_iff] at hres
        obtain ⟨r, hr, rfl⟩ := hres
        have hm := SFEState.monotone_of_mem_support_runFrom f κ C
          (ProbOracleComp.query (.inl (i, .input val))) st.inner.2
          (by erw [Machine.runFrom_query, corruptRouter_handle_inl_of_notMem _ _ hi]; exact hr)
        have hdel := fsfe_corruptRouter_aborted_preserves_delivered f κ C
          (ProbOracleComp.query (.inl (i, .input val))) st.inner.2
          (by erw [Machine.runFrom_query, corruptRouter_handle_inl_of_notMem _ _ hi]; exact hr)
        refine ⟨hpre.not_violated, fun j hj v hv => ?_, fun j hj hb => ?_⟩
        · obtain ⟨hd, ha, ho⟩ := hpre.out_ok j hj v hv
          exact sfeState_partyOutput_of_monotone hm hd ha ho
        · obtain ⟨hab, hd⟩ := hpre.abort_ok j hj hb
          exact ⟨hm.aborted_mono hab, (congrFun (hdel hab) j).trans hd⟩
  · rw [sfeOutputSafetyMonitor_handle_inr] at hy
    erw [Machine.closeEval_map, PMF.mem_support_map_iff] at hy
    obtain ⟨res, hres, hy⟩ := hy
    subst hy
    erw [execMachine_handle_inr, Machine.closeEval_map, PMF.mem_support_map_iff] at hres
    obtain ⟨⟨⟨r', sA'⟩, sF'⟩, hx, rfl⟩ := hres
    have hm := SFEState.monotone_of_mem_support_runFrom f κ C
      (liftNet (((A κ C).handle aq).run st.inner.1)) st.inner.2 hx
    have hdel := fsfe_corruptRouter_aborted_preserves_delivered f κ C
      (liftNet (((A κ C).handle aq).run st.inner.1)) st.inner.2 hx
    refine ⟨hpre.not_violated, fun j hj v hv => ?_, fun j hj hb => ?_⟩
    · obtain ⟨hd, ha, ho⟩ := hpre.out_ok j hj v hv
      exact sfeState_partyOutput_of_monotone hm hd ha ho
    · obtain ⟨hab, hd⟩ := hpre.abort_ok j hj hb
      exact ⟨hm.aborted_mono hab, (congrFun (hdel hab) j).trans hd⟩

/-- **Concrete `0`-error observable output/abort safety for `fsfe`:** for every function `f`,
adversary `A`, static corruption set `C`, auxiliary input schedule `z`, and resource predicate
`Within`, `sfeOutputSafetyGame` returns `true` with probability `0`. -/
theorem fsfe_outputSafety_succWithin {n : ℕ} {In Out AdvQ AdvR : Type} [DecidableEq Out]
    (f : (Fin n → In) → (Fin n → Out))
    (A : ExecAdversary n (SFEInput In) (SFEOutput Out)
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR)
    (C : Finset (Fin n)) (z : ℕ → List Bool) {Resource : Type*}
    (Within : ℕ → Resource → Environment n (SFEInput In) (SFEOutput Out) AdvQ AdvR → Prop) :
    Game.SuccWithin (fun Z κ => sfeOutputSafetyGame (fsfe f).toProtocol A C z Z κ) Within
      (fun _ _ => 0) := by
  intro κ r Z _
  dsimp only [sfeOutputSafetyGame, sfeOutputSafetyMonitor]
  rw [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine le_of_eq (succProbability_bind_eq_zero _ _ fun s hs => ?_)
  erw [PMF.bind_apply, tsum_eq_zero_iff]
  intro x
  by_cases hx : x ∈ (Machine.closeEval ((sfeOutputSafetyMonitor C
      (execMachine (fsfe f).toProtocol A κ C)).runFrom (Z κ (z κ)) { inner := s })).support
  · let mon := sfeOutputSafetyMonitor C (execMachine (fsfe f).toProtocol A κ C)
    let R : mon.State → mon.State → Prop := fun a b =>
      SafetyMonInv C f A κ a → SafetyMonInv C f A κ b
    have hinv := Machine.mem_support_closeEval_runFrom_invariant mon (fun _ => True) R
      (fun _ h => h) (fun hab hbc h => hbc (hab h)) (Z κ (z κ))
      (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
      { inner := s } hx (fun q s' {y} _ hy hpre => fsfe_outputSafety_step C f A κ q s' hpre hy)
    have h0 : SafetyMonInv C f A κ { inner := s } := by
      refine ⟨rfl, ?_, ?_⟩
      · intro _ _ _ ho; cases ho
      · intro _ _ hb; cases hb
    have hv := (hinv h0).not_violated
    simp [hv]
  · erw [PMF.mem_support_iff, not_not] at hx
    exact mul_eq_zero_of_left hx _

/-- Broken SFE functionality illustrating why `SFEState.partyOutput` must check `delivered` before
`aborted`: delegates `.input` and `.backdoor` to `fsfe f`, but returns `some .aborted` on `.query`
whenever `s.aborted = true` even if the party already received its output. -/
@[expose] def abortOverridesDeliveredSFE {n : ℕ} {In Out : Type}
    (f : (Fin n → In) → (Fin n → Out)) :
    IdealFunctionality n (SFEInput In) (SFEOutput Out) (SFEBackdoor n) (SFEBackdoorReply n) where
  State := SFEState n In
  init := (fsfe f).init
  onInput i x := fun s =>
    match x with
    | .query => if s.aborted then pure (some .aborted, s) else ((fsfe f).onInput i .query).run s
    | .input val => ((fsfe f).onInput i (.input val)).run s
  onBackdoor := (fsfe f).onBackdoor

/-- Helper program submitting the first `k ≤ n` party inputs `x` to an SFE execution. -/
@[expose] def submitSFEInputs {n : ℕ} {In Out AdvQ AdvR : Type} (x : Fin n → In) :
    (k : ℕ) → k ≤ n → ProbOracleComp (execSpec n (SFEInput In) (SFEOutput Out) AdvQ AdvR) Unit
  | 0, _ => pure ()
  | k + 1, hk => do
    submitSFEInputs x k (Nat.le_of_succ_le hk)
    let _ ← ProbOracleComp.query
      (spec := execSpec n (SFEInput In) (SFEOutput Out) AdvQ AdvR)
      (Sum.inl (⟨k, hk⟩, .input (x ⟨k, hk⟩)))
    return ()

/-- Explicit `(n + 4)`-query environment triggering `violated := true` on
`abortOverridesDeliveredSFE`: submits `x`, releases output to `0`, reads `some (.output _)`,
aborts, and reads `some .aborted`. -/
@[expose] def sfeOutputSafetyBreakEnv {n : ℕ} {In Out : Type} (hn : 0 < n) (x : Fin n → In) :
    Environment n (SFEInput In) (SFEOutput Out)
      (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
      (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n)) := fun _ _ => do
  submitSFEInputs x n (le_refl n)
  let _ ← queryAdv (.inr (.deliver ⟨0, hn⟩))
  let _ ← queryParty ⟨0, hn⟩ .query
  let _ ← queryAdv (.inr .abort)
  let _ ← queryParty ⟨0, hn⟩ .query
  return true

private theorem submitSFEInputs_isQueryBounded {n : ℕ} {In Out AdvQ AdvR : Type}
    (x : Fin n → In) : ∀ (k : ℕ) (hk : k ≤ n),
      (submitSFEInputs (n := n) (Out := Out) (AdvQ := AdvQ) (AdvR := AdvR) x k hk).IsQueryBounded k
  | 0, _ => OracleComp.IsCostBounded.pure _ 0
  | k + 1, hk => by
    dsimp only [submitSFEInputs]
    refine (submitSFEInputs_isQueryBounded x k (Nat.le_of_succ_le hk)).bind fun _ => ?_
    exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp)

/-- `sfeOutputSafetyBreakEnv` makes at most `n + 4` oracle queries. -/
theorem sfeOutputSafetyBreakEnv_isQueryBounded {n : ℕ} {In Out : Type} (hn : 0 < n)
    (x : Fin n → In) (κ : ℕ) (aux : List Bool) :
    (sfeOutputSafetyBreakEnv (Out := Out) hn x κ aux).IsQueryBounded (n + 4) := by
  dsimp only [sfeOutputSafetyBreakEnv, queryAdv, queryParty]
  exact ((submitSFEInputs_isQueryBounded x n (le_refl n)).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono
    (by simp only [Sum.elim_inr]; omega)

private theorem runFrom_safetyMon_abortBreak_submit {n : ℕ} {In Out : Type} [DecidableEq Out]
    (f : (Fin n → In) → (Fin n → Out)) (κ : ℕ) (x : Fin n → In) :
    ∀ (k : ℕ) (hk : k ≤ n) (u : (liftAdversary (dummyAdversary n
        (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
        (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n)) κ ∅)).State),
      Machine.closeEval
        ((sfeOutputSafetyMonitor ∅ (execMachine (abortOverridesDeliveredSFE f).toProtocol
        (dummyAdversary n _ _) κ ∅)).runFrom (submitSFEInputs x k hk) { inner := (u, {}) }) =
        PMF.pure ((), { inner := (u,
          { inputs := fun i => if i.val < k then some (x i) else none }) })
  | 0, _, u => by
    dsimp only [submitSFEInputs]
    erw [Machine.runFrom_pure, Machine.closeEval_pure]
    simp only [Nat.not_lt_zero, ↓reduceIte]
  | k + 1, hk, u => by
    dsimp only [submitSFEInputs]
    erw [Machine.runFrom_bind, Machine.closeEval_bind,
      runFrom_safetyMon_abortBreak_submit f κ x k (Nat.le_of_succ_le hk) u, PMF.pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query]
    have hnone :
        ((if (⟨k, hk⟩ : Fin n).val < k then some (x ⟨k, hk⟩) else none) : Option In).isNone =
          true := by simp
    erw [Machine.closeEval_bind, sfeOutputSafetyMonitor_handle_inl_input, Machine.closeEval_map,
      execMachine_handle_inl_of_notMem _ _ κ ∅ (Finset.notMem_empty _), Machine.closeEval_map]
    dsimp only [abortOverridesDeliveredSFE, IdealFunctionality.toProtocol, fsfe, SFEState.input,
      StateT.run]
    have hupd : Function.update (fun i : Fin n => if i.val < k then some (x i) else none)
        ⟨k, hk⟩ (some (x ⟨k, hk⟩)) =
        fun i : Fin n => if i.val < k + 1 then some (x i) else none := by
      ext j
      by_cases hjk : j = ⟨k, hk⟩
      · subst hjk; simp
      · rw [Function.update_of_ne hjk]
        have hval : j.val ≠ k := fun h => hjk (Fin.ext h)
        by_cases hlt : j.val < k
        · have hlt' : j.val < k + 1 := Nat.lt_succ_of_lt hlt
          simp [hlt, hlt']
        · have hnlt : ¬ j.val < k + 1 := by omega
          simp [hlt, hnlt]
    erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
    simp only [hnone, ↓reduceIte]
    erw [Machine.runFrom_pure, Machine.closeEval_pure, hupd]

private theorem safetyBreak_step_deliver_query {n : ℕ} {In Out : Type} [DecidableEq Out]
    (f : (Fin n → In) → (Fin n → Out)) (κ : ℕ) (hn : 0 < n) (x : Fin n → In)
    (u : (liftAdversary (dummyAdversary n (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
      (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n)) κ ∅)).State) :
    let EM := execMachine (abortOverridesDeliveredSFE f).toProtocol (dummyAdversary n _ _) κ ∅
    let mon := sfeOutputSafetyMonitor ∅ EM
    let sAll : SFEState n In := { inputs := fun i => some (x i) }
    let sDel : SFEState n In :=
      { sAll with delivered := Function.update (fun _ => false) ⟨0, hn⟩ true }
    (Machine.closeEval ((mon.handle (.inr (.inr (.deliver ⟨0, hn⟩)))).run
        { inner := (u, sAll) }) =
      PMF.pure (.inr .ack, { inner := (u, sDel) })) ∧
    (Machine.closeEval ((mon.handle (.inl (⟨0, hn⟩, .query))).run { inner := (u, sDel) }) =
      PMF.pure (some (.output (f x ⟨0, hn⟩)),
        { seenOutput := Function.update (fun _ => none) ⟨0, hn⟩ (some (f x ⟨0, hn⟩)),
          inner := (u, sDel) })) := by
  intro EM mon sAll sDel
  have hall : sAll.allSubmitted = true := by simp [sAll, SFEState.allSubmitted]
  have heval : sAll.eval? f = some (f x) := by simp [sAll, SFEState.eval?]
  constructor
  · dsimp only [mon]
    rw [sfeOutputSafetyMonitor_handle_inr, Machine.closeEval_map, execMachine_handle_inr,
      Machine.closeEval_map]
    dsimp only [dummyAdversary, liftAdversary, Machine.liftRight, Machine.id, liftNet, StateT.run]
    erw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query, Machine.runFrom_bind,
      Machine.runFrom_query, corruptRouter_handle_inr_inr, StateT.run_map]
    simp only [Machine.liftRightProgram_pure, abortOverridesDeliveredSFE,
      IdealFunctionality.toProtocol, fsfe, SFEState.backdoor, StateT.run]
    erw [hall]
    dsimp only [sAll, sDel]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, ProbOracleComp.sample_pure, Bool.true_and,
      ↓reduceIte, Machine.runFrom_pure, bind_pure_comp, Machine.closeEval_map]
    erw [map_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  · dsimp only [mon, sfeOutputSafetyMonitor]
    erw [Machine.closeEval_bind, execMachine_handle_inl_of_notMem _ _ κ ∅ (Finset.notMem_empty _),
      Machine.closeEval_map]
    dsimp only [abortOverridesDeliveredSFE, IdealFunctionality.toProtocol, fsfe, SFEState.input,
      SFEState.partyOutput, StateT.run]
    erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
    simp only [sDel, ↓reduceIte, Function.update_self]
    erw [heval]
    simp [Machine.closeEval_pure]

private theorem safetyBreak_step_abort_query {n : ℕ} {In Out : Type} [DecidableEq Out]
    (f : (Fin n → In) → (Fin n → Out)) (κ : ℕ) (hn : 0 < n) (x : Fin n → In)
    (u : (liftAdversary (dummyAdversary n (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
      (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n)) κ ∅)).State) :
    let EM := execMachine (abortOverridesDeliveredSFE f).toProtocol (dummyAdversary n _ _) κ ∅
    let mon := sfeOutputSafetyMonitor ∅ EM
    let sAll : SFEState n In := { inputs := fun i => some (x i) }
    let sDel : SFEState n In :=
      { sAll with delivered := Function.update (fun _ => false) ⟨0, hn⟩ true }
    let sAb : SFEState n In := { sDel with aborted := true }
    (Machine.closeEval ((mon.handle (.inr (.inr .abort))).run
        { seenOutput := Function.update (fun _ => none) ⟨0, hn⟩ (some (f x ⟨0, hn⟩)),
          inner := (u, sDel) }) =
      PMF.pure (.inr .ack,
        { seenOutput := Function.update (fun _ => none) ⟨0, hn⟩ (some (f x ⟨0, hn⟩)),
          inner := (u, sAb) })) ∧
    (Machine.closeEval ((mon.handle (.inl (⟨0, hn⟩, .query))).run
        { seenOutput := Function.update (fun _ => none) ⟨0, hn⟩ (some (f x ⟨0, hn⟩)),
          inner := (u, sAb) }) =
      PMF.pure (some .aborted,
        { seenOutput := Function.update (fun _ => none) ⟨0, hn⟩ (some (f x ⟨0, hn⟩)),
          seenAborted := Function.update (fun _ => false) ⟨0, hn⟩ true,
          violated := true, inner := (u, sAb) })) := by
  intro EM mon sAll sDel sAb
  constructor
  · dsimp only [mon]
    rw [sfeOutputSafetyMonitor_handle_inr, Machine.closeEval_map, execMachine_handle_inr,
      Machine.closeEval_map]
    dsimp only [dummyAdversary, liftAdversary, Machine.liftRight, Machine.id, liftNet, StateT.run]
    erw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query, Machine.runFrom_bind,
      Machine.runFrom_query, corruptRouter_handle_inr_inr, StateT.run_map]
    dsimp only [abortOverridesDeliveredSFE, IdealFunctionality.toProtocol, fsfe, SFEState.backdoor,
      StateT.run, sAb, sDel]
    rw [ProbOracleComp.sample_pure]
    simp only [Machine.liftRightProgram_pure, Machine.runFrom_pure, bind_pure_comp,
      Machine.closeEval_map]
    erw [map_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  · dsimp only [mon, sfeOutputSafetyMonitor]
    erw [Machine.closeEval_bind, execMachine_handle_inl_of_notMem _ _ κ ∅ (Finset.notMem_empty _),
      Machine.closeEval_map]
    dsimp only [abortOverridesDeliveredSFE, IdealFunctionality.toProtocol, StateT.run]
    erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
    simp [sAb, Machine.closeEval_pure]

/-- Against `abortOverridesDeliveredSFE`, `sfeOutputSafetyBreakEnv` raises `violated := true` with
probability `1`. -/
theorem succProbability_sfeOutputSafetyGame_abortOverridesDelivered {n : ℕ} {In Out : Type}
    [DecidableEq Out] (f : (Fin n → In) → (Fin n → Out)) (hn : 0 < n) (x : Fin n → In)
    (z : ℕ → List Bool) (κ : ℕ) :
    Game.succProbability (sfeOutputSafetyGame (abortOverridesDeliveredSFE f).toProtocol
      (dummyAdversary n _ _) ∅ z (sfeOutputSafetyBreakEnv hn x) κ) = 1 := by
  have hgame : sfeOutputSafetyGame (abortOverridesDeliveredSFE f).toProtocol
      (dummyAdversary n _ _) ∅ z (sfeOutputSafetyBreakEnv hn x) κ = PMF.pure true := by
    let EM := execMachine (abortOverridesDeliveredSFE f).toProtocol (dummyAdversary n _ _) κ ∅
    let mon := sfeOutputSafetyMonitor ∅ EM
    let u : (liftAdversary (n := n) (In := SFEInput In) (Out := SFEOutput Out)
      (dummyAdversary n (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
        (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n)) κ ∅)).State := PUnit.unit
    have hinit : mon.init.eval = PMF.pure { inner := (u, ({} : SFEState n In)) } := by
      dsimp only [mon, sfeOutputSafetyMonitor, EM, execMachine, Machine.comp, dummyAdversary,
        liftAdversary, Machine.liftRight, Machine.id, corruptRouter, abortOverridesDeliveredSFE,
        IdealFunctionality.toProtocol, fsfe]
      simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        PMF.pure_map]
      rfl
    have hsub : Machine.closeEval (mon.runFrom (submitSFEInputs x n (le_refl n))
        { inner := (u, ({} : SFEState n In)) }) =
        PMF.pure ((), { inner := (u, { inputs := fun i => some (x i) }) }) := by
      simpa [Fin.isLt] using runFrom_safetyMon_abortBreak_submit f κ x n (le_refl n) u
    obtain ⟨hdel, hq1⟩ := safetyBreak_step_deliver_query f κ hn x u
    obtain ⟨hab, hq2⟩ := safetyBreak_step_abort_query f κ hn x u
    dsimp only [sfeOutputSafetyGame]
    erw [ProbComp.eval_bind, hinit, PMF.pure_bind, ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    change (Machine.closeEval (mon.runFrom (sfeOutputSafetyBreakEnv hn x κ (z κ))
      { inner := (u, {}) })).bind (fun out => PMF.pure out.2.violated) = PMF.pure true
    dsimp only [sfeOutputSafetyBreakEnv, queryAdv, queryParty]
    erw [Machine.runFrom_bind, Machine.closeEval_bind, hsub, PMF.pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hdel, PMF.pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hq1, PMF.pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hab, PMF.pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hq2, PMF.pure_bind,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind]
  rw [hgame]; simp [Game.succProbability]

/-- Over any `Within` admitting `sfeOutputSafetyBreakEnv`, `abortOverridesDeliveredSFE` fails
`sfeOutputSafetyGame` whenever `ε κ r < 1`. -/
theorem not_abortOverridesDeliveredSFE_outputSafety_succWithin {n : ℕ} {In Out : Type}
    [DecidableEq Out] (f : (Fin n → In) → (Fin n → Out)) (hn : 0 < n) (x : Fin n → In)
    (z : ℕ → List Bool) {Resource : Type*}
    (Within : ℕ → Resource → Environment n (SFEInput In) (SFEOutput Out)
      (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
      (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n)) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hZ : Within κ r (sfeOutputSafetyBreakEnv hn x)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (fun Z κ' => sfeOutputSafetyGame (abortOverridesDeliveredSFE f).toProtocol
      (dummyAdversary n _ _) ∅ z Z κ') Within ε := by
  intro hsucc
  have hle := hsucc κ r (sfeOutputSafetyBreakEnv hn x) hZ
  rw [succProbability_sfeOutputSafetyGame_abortOverridesDelivered f hn x z κ] at hle
  exact (not_lt_of_ge hle) hε

/-! ### Concrete `otInSFEHybrid` UC realization and vertical composition -/

/-- Exact `0`-advantage UC emulation between `compose (otInSFEHybrid M) (otSFE M).toProtocol` with
`dummyAdversary` and `fot M` with `otInSFESim M`. -/
theorem exec_compose_otInSFEHybrid_advantage_zero (M : Type) (C : Finset (Fin 2))
    (Z : Environment 2 (OTInput M) (OTOutput M)
      (RoutedNetQ 2 (OTInput M)
        (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2)))
      (RoutedNetR (OTOutput M)
        (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2))))
    (κ : ℕ) (z : List Bool) :
    advantage (compose (otInSFEHybrid M) (otSFE M).toProtocol) (fot M).toProtocol
      (dummyAdversary 2 _ _) (otInSFESim M) C Z κ z = 0 := by
  rw [advantage, exec_compose_otInSFEHybrid_eq, Game.advantage_self]

/-- **Concrete `0`-error dummy-adversary UC emulation (`Game.IndistinguishableWithin`):** over every
resource predicate `Within`, `compose (otInSFEHybrid M) (otSFE M).toProtocol` with `dummyAdversary`
is `0`-indistinguishable from `fot M` with `otInSFESim M`. -/
theorem otInSFEHybrid_dummy_indistinguishableWithin (M : Type) (C : Finset (Fin 2))
    (z : ℕ → List Bool) {Resource : Type*}
    (Within : ℕ → Resource → Environment 2 (OTInput M) (OTOutput M)
      (RoutedNetQ 2 (OTInput M)
        (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2)))
      (RoutedNetR (OTOutput M)
        (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2))) → Prop) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (compose (otInSFEHybrid M) (otSFE M).toProtocol)
        (dummyAdversary 2 _ _) C Z κ (z κ)).eval)
      (fun Z κ => (exec (fot M).toProtocol (otInSFESim M) C Z κ (z κ)).eval)
      Within (fun _ _ => 0) := by
  intro κ r Z _
  exact le_of_eq (exec_compose_otInSFEHybrid_advantage_zero M C Z κ (z κ))

/-- Concrete dummy-adversary UC emulation (`EmulatesDummyWithin`) of `fot M` with simulator query
budget `2` and `0` error. -/
theorem otInSFEHybrid_emulatesDummyWithin (M : Type) :
    EmulatesDummyWithin (compose (otInSFEHybrid M) (otSFE M).toProtocol) (fot M).toProtocol
      2 (fun _ _ => 0) :=
  ⟨otInSFESim M, otInSFESim_polyBounded M, fun C Z _ _ κ z =>
    le_of_eq (exec_compose_otInSFEHybrid_advantage_zero M C Z κ z)⟩

/-- Concrete call-bounded UC realization (`RealizesWithin`) of `fot M` by
`compose (otInSFEHybrid M) (otSFE M).toProtocol` with simulator overhead `compSimPoly 2` and `0`
error. -/
theorem otInSFEHybrid_realizesWithin (M : Type) :
    RealizesWithin (compose (otInSFEHybrid M) (otSFE M).toProtocol) (fot M)
      (compSimPoly 2) (fun _ _ _ => 0) :=
  (otInSFEHybrid_emulatesDummyWithin M).emulatesWithin

/-- **Concrete arbitrary-adversary UC realization (`Game.IndistinguishableWithin`):** for every
adversary `A` with call budget `pA`, `compSim (otInSFESim M) A` satisfies
`PolyBounded (pA * (2 + 1) + 2)` and achieves `0` distinguishing advantage over arbitrary
`Within`. -/
theorem otInSFEHybrid_realizes_indistinguishableWithin (M : Type) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (OTInput M) (OTOutput M)
      (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2))
      (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2)) AdvQ AdvR)
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) (C : Finset (Fin 2)) (z : ℕ → List Bool)
    {Resource : Type*}
    (Within : ℕ → Resource → Environment 2 (OTInput M) (OTOutput M) AdvQ AdvR → Prop) :
    (compSim (otInSFESim M) A).PolyBounded (pA * (2 + 1) + 2) ∧
      Game.IndistinguishableWithin
        (fun Z κ => (exec (compose (otInSFEHybrid M) (otSFE M).toProtocol) A C Z κ (z κ)).eval)
        (fun Z κ => (exec (fot M).toProtocol (compSim (otInSFESim M) A) C Z κ (z κ)).eval)
        Within (fun _ _ => 0) := by
  refine ⟨compSim_polyBounded (otInSFESim_polyBounded M) hA, fun κ r Z _ => ?_⟩
  change advantage (compose (otInSFEHybrid M) (otSFE M).toProtocol) (fot M).toProtocol
    A (compSim (otInSFESim M) A) C Z κ (z κ) ≤ 0
  rw [advantage_compSim]
  exact le_of_eq (exec_compose_otInSFEHybrid_advantage_zero M C _ κ (z κ))

/-- Vertical UC composition helper for `RealizesWithin`: transfers any concrete realization
`RealizesWithin π (otSFE M) g ε` across `otInSFEHybrid M` (which has `PolyBounded 1`) to a
concrete realization of `fot M` with overhead
`(compSimPoly 2).comp (Polynomial.X + compSimPoly (g.comp (Polynomial.X + 1) + 1))` and exact
absorbed error `ε 1 (absorbPoly (absorbPoly pZ pA) 1) κ`. -/
theorem realizesWithin_fot_of_realizesWithin_otSFE {M NQ NR : Type}
    {π : Protocol 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEOutput (Unit ⊕ M)) NQ NR}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hπ : RealizesWithin π (otSFE M) g ε) :
    RealizesWithin (compose (otInSFEHybrid M) π) (fot M)
      ((compSimPoly 2).comp (Polynomial.X + compSimPoly (g.comp (Polynomial.X + 1) + 1)))
      (fun pA pZ κ => ε 1 (absorbPoly (absorbPoly pZ pA) 1) κ) := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S₂, pS₂, hS₂, hS₂g, hadv₁₂⟩ :=
    EmulatesWithin.compose (otInSFEHybrid_polyBounded M) hπ AdvQ AdvR A pA hA
  let pMid : Polynomial ℕ := (compSimPoly (g.comp (Polynomial.X + 1) + 1)).comp (Polynomial.X + pA)
  obtain ⟨S₃, pS₃, hS₃, hS₃g, hadv₂₃⟩ :=
    otInSFEHybrid_realizesWithin M AdvQ AdvR S₂ pMid (hS₂.mono hS₂g.le_eval_comp)
  have hbound : SimPolyBound
      ((compSimPoly 2).comp (Polynomial.X + compSimPoly (g.comp (Polynomial.X + 1) + 1)))
      pA pS₃ :=
    SimPolyBound.trans (fun κ => by
      simp only [pMid, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, le_rfl])
      hS₃g
  refine ⟨S₃, pS₃, hS₃, hbound, fun C Z pZ hZ κ z => ?_⟩
  have htri := advantage_triangle (compose (otInSFEHybrid M) π)
    (compose (otInSFEHybrid M) (otSFE M).toProtocol) (fot M).toProtocol
    A S₂ S₃ C Z κ z
  have hsum : advantage (compose (otInSFEHybrid M) π)
        (compose (otInSFEHybrid M) (otSFE M).toProtocol) A S₂ C Z κ z +
      advantage (compose (otInSFEHybrid M) (otSFE M).toProtocol) (fot M).toProtocol
        S₂ S₃ C Z κ z ≤ ε 1 (absorbPoly (absorbPoly pZ pA) 1) κ := by
    simpa only [add_zero] using add_le_add (hadv₁₂ C Z pZ hZ κ z) (hadv₂₃ C Z pZ hZ κ z)
  exact htri.trans hsum

/-- Dummy-adversary vertical UC composition helper for `EmulatesDummyWithin`: transfers any
concrete dummy-adversary realization `EmulatesDummyWithin π (otSFE M).toProtocol pD ε` across
`otInSFEHybrid M` to `fot M` with simulator budget `(pD + 1) * (2 + 1) + 2` and error
`ε (absorbPoly pZ 1) κ`. -/
theorem emulatesDummyWithin_fot_of_emulatesDummyWithin_otSFE {M NQ NR : Type}
    {π : Protocol 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEOutput (Unit ⊕ M)) NQ NR}
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (hπ : EmulatesDummyWithin π (otSFE M).toProtocol pD ε) :
    EmulatesDummyWithin (compose (otInSFEHybrid M) π) (fot M).toProtocol
      ((pD + 1) * (2 + 1) + 2) (fun pZ κ => ε (absorbPoly pZ 1) κ) := by
  obtain ⟨Sπ, hSπ, hadv⟩ := hπ.compose (otInSFEHybrid_polyBounded M)
  refine ⟨compSim (otInSFESim M) Sπ, compSim_polyBounded (otInSFESim_polyBounded M) hSπ,
    fun C Z pZ hZ κ z => ?_⟩
  have h1 := hadv C Z pZ hZ κ z
  have h2 : advantage (compose (otInSFEHybrid M) (otSFE M).toProtocol) (fot M).toProtocol
      Sπ (compSim (otInSFESim M) Sπ) C Z κ z = 0 := by
    rw [advantage_compSim]
    exact exec_compose_otInSFEHybrid_advantage_zero M C _ κ z
  have htri := advantage_triangle (compose (otInSFEHybrid M) π)
    (compose (otInSFEHybrid M) (otSFE M).toProtocol) (fot M).toProtocol
    (dummyAdversary 2 _ _) Sπ (compSim (otInSFESim M) Sπ) C Z κ z
  have hsum : advantage (compose (otInSFEHybrid M) π)
        (compose (otInSFEHybrid M) (otSFE M).toProtocol) (dummyAdversary 2 _ _) Sπ C Z κ z +
      advantage (compose (otInSFEHybrid M) (otSFE M).toProtocol) (fot M).toProtocol
        Sπ (compSim (otInSFESim M) Sπ) C Z κ z ≤
      ε (absorbPoly pZ 1) κ := by
    rw [h2, add_zero]
    exact h1
  exact htri.trans hsum

/-! ### Concrete `otSFE` vs `fot` separation refutations (`= 1` advantage) -/

/-- Unadapted OT-in-SFE hybrid wrapper sharing `otInSFEHybrid M`'s interface, except that it
forwards sender `0`'s `.query` to `(otSFE M)` and exposes `some .aborted` instead of suppressing
party-`0` polling. -/
@[expose] def naiveOTHybrid (M : Type) :
    HybridProtocol 2 (OTInput M) (OTOutput M) Unit Unit
      (SFEInput (OTMessages M ⊕ Bool)) (SFEOutput (Unit ⊕ M)) := fun κ C => {
  State := Unit
  init := pure ()
  handle q s :=
    match q with
    | .inl (0, .query) => do
      let out ← ProbOracleComp.query
        (spec := partySpec 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEOutput (Unit ⊕ M)))
        (0, .query)
      let mapped : Option (OTOutput M) := match out with
        | some .aborted => some .aborted
        | _ => none
      return (mapped, ())
    | other => (otInSFEHybrid M κ C).handle other s }

/-- Explicit `2`-query UC environment separating `compose (naiveOTHybrid M) (otSFE M).toProtocol`
from `(fot M).toProtocol` under ANY simulator `S`: triggers backdoor `.abort` and polls honest
sender `0`'s `.query` (`C = {1}`). -/
@[expose] def senderAbortSepEnv (M : Type) :
    Environment 2 (OTInput M) (OTOutput M)
      (RoutedNetQ 2 (OTInput M)
        (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2)))
      (RoutedNetR (OTOutput M)
        (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2))) := fun _ _ => do
  let _ ← queryAdv (.inr (.inr (.inr .abort)))
  let r₀ ← queryParty 0 .query
  return match r₀ with | some .aborted => true | _ => false

/-- `senderAbortSepEnv` makes at most `2` oracle queries. -/
theorem senderAbortSepEnv_isQueryBounded (M : Type) (κ : ℕ) (aux : List Bool) :
    OracleComp.IsQueryBounded (senderAbortSepEnv M κ aux) 2 := by
  dsimp only [senderAbortSepEnv, queryAdv, queryParty]
  exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp)

private theorem senderAbortSepEnv_polyBounded (M : Type) :
    (senderAbortSepEnv M).PolyBounded 2 := by
  intro κ aux
  rw [show (2 : Polynomial ℕ).eval κ = 2 by simp [Polynomial.eval_ofNat]]
  exact senderAbortSepEnv_isQueryBounded M κ aux

private theorem fot_honest_sender_query_eq_none {M AdvQ AdvR : Type}
    (S : ExecAdversary 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply AdvQ AdvR)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (s : (execMachine (fot M).toProtocol S κ C).State) :
    ((execMachine (fot M).toProtocol S κ C).handle (.inl (0, .query))).run s =
      pure (none, s) := by
  rcases s with ⟨sA, sF⟩
  rw [execMachine_handle_inl_of_notMem (fot M).toProtocol S κ C h0 .query (sA, sF)]
  have hfot : (((fot M).toProtocol κ C).handle (.inl (0, .query))).run sF =
      pure (none, sF) := by
    erw [show (((fot M).toProtocol κ C).handle (.inl (0, .query))).run sF =
      ProbOracleComp.sample (pure (none, sF)) from rfl, ProbOracleComp.sample_pure]
  rw [hfot]
  rfl

private theorem exec_fot_senderAbortSepEnv_eval {M AdvQ AdvR : Type}
    (S : ExecAdversary 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply AdvQ AdvR)
    {Z : Environment 2 (OTInput M) (OTOutput M) AdvQ AdvR}
    {pre : ℕ → List Bool → ProbOracleComp (execSpec 2 (OTInput M) (OTOutput M) AdvQ AdvR) Unit}
    (hZ : ∀ κ z, Z κ z = (do
      let _ ← pre κ z
      let r₀ ← queryParty 0 .query
      return match r₀ with | some .aborted => true | _ => false))
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (κ : ℕ) (z : List Bool) :
    (exec (fot M).toProtocol S C Z κ z).eval = PMF.pure false := by
  dsimp only [exec, Machine.run, Machine.link]
  rw [hZ κ z]
  erw [Machine.closeProgram_bind, ProbComp.eval_bind]
  simp only [Machine.closeProgram_map, ProbComp.eval_map]
  have hstep : ∀ s' : (execMachine (fot M).toProtocol S κ C).State,
      PMF.map Prod.fst (Machine.closeProgram ((execMachine (fot M).toProtocol S κ C).runFrom (do
        let r₀ ← queryParty (n := 2) (In := OTInput M) (Out := OTOutput M)
          (AdvQ := AdvQ) (AdvR := AdvR) 0 .query
        return match r₀ with | some .aborted => true | _ => false) s')).eval =
        PMF.pure false := by
    intro s'
    dsimp only [queryParty]
    erw [Machine.runFrom_bind, Machine.runFrom_query, fot_honest_sender_query_eq_none S κ h0 s',
      pure_bind, Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure,
      PMF.pure_map]
  have hrun : ∀ s : (execMachine (fot M).toProtocol S κ C).State,
      PMF.map Prod.fst (Machine.closeProgram ((execMachine (fot M).toProtocol S κ C).runFrom (do
        let _ ← pre κ z
        let r₀ ← queryParty (n := 2) (In := OTInput M) (Out := OTOutput M)
          (AdvQ := AdvQ) (AdvR := AdvR) 0 .query
        return match r₀ with | some .aborted => true | _ => false) s)).eval =
        PMF.pure false := by
    intro s
    rw [Machine.runFrom_bind, Machine.closeProgram_bind, ProbComp.eval_bind, PMF.map_bind]
    exact (congrArg (PMF.bind _) (funext fun ⟨_, s'⟩ => hstep s')).trans (PMF.bind_const _ _)
  exact (congrArg (PMF.bind _) (funext hrun)).trans (PMF.bind_const _ _)

private theorem compose_handle_inr_inr_inr {M : Type}
    (H : HybridProtocol 2 (OTInput M) (OTOutput M) Unit Unit
      (SFEInput (OTMessages M ⊕ Bool)) (SFEOutput (Unit ⊕ M)))
    (κ : ℕ) (C : Finset (Fin 2)) (sH : (hybridWrap (H κ C)).State)
    (bq : SFEBackdoor 2) (sfe : SFEState 2 (OTMessages M ⊕ Bool)) :
    ((corruptRouter C (compose H (otSFE M).toProtocol κ C)).handle
        (.inr (.inr (.inr (.inr bq))))).run (sH, sfe) =
      (fun p : RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2) ×
          SFEState 2 (OTMessages M ⊕ Bool) =>
        ((.inr (.inr p.1) : RoutedNetR (OTOutput M)
          (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2))), (sH, p.2))) <$>
        ((corruptRouter C ((otSFE M).toProtocol κ C)).handle (.inr (.inr bq))).run sfe := by
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map]
  change Prod.map Sum.inr _root_.id <$>
    (Equiv.prodAssoc _ (hybridWrap (H κ C)).State _ <$>
      (corruptRouter C ((otSFE M).toProtocol κ C)).runFrom
        ((StateT.lift (Sum.inr <$> queryAdv (.inr bq))).run sH) sfe) = _
  dsimp only [StateT.run_lift, queryAdv]
  rw [Functor.map_map]
  erw [bind_pure_comp, Machine.runFrom_map, Machine.runFrom_map, Machine.runFrom_query]
  rfl

private theorem exec_naiveOTHybrid_senderAbortSepEnv_eval (M : Type) (κ : ℕ) (z : List Bool) :
    (exec (compose (naiveOTHybrid M) (otSFE M).toProtocol) (dummyAdversary 2 _ _)
      {1} (senderAbortSepEnv M) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  let CR := corruptRouter ({1} : Finset (Fin 2))
    (compose (naiveOTHybrid M) (otSFE M).toProtocol κ {1})
  have h1 : (CR.handle (.inr (.inr (.inr (.inr .abort))))).run
      ((), ({} : SFEState 2 (OTMessages M ⊕ Bool))) =
      pure (.inr (.inr (.inr .ack)), ((), { aborted := true })) := by
    dsimp only [CR]
    erw [compose_handle_inr_inr_inr, corruptRouter_handle_inr_inr, StateT.run_map]
    dsimp only [IdealFunctionality.toProtocol, otSFE, fsfe, SFEState.backdoor, StateT.run]
    rw [ProbOracleComp.sample_pure]
    erw [map_pure]; rfl
  have h2 : (CR.handle (.inl (0, .query))).run ((), { aborted := true }) =
      pure (some .aborted, ((), { aborted := true })) := by
    dsimp only [CR]
    rw [corruptRouter_handle_inl_of_notMem _ _ h0]
    dsimp only [compose, Machine.comp, hybridWrap, naiveOTHybrid, StateT.run]
    change Equiv.prodAssoc _ Unit _ <$> (corruptRouter {1} ((otSFE M).toProtocol κ {1})).runFrom
      (liftParty (do
        let out ← ProbOracleComp.query
          (spec := partySpec 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEOutput (Unit ⊕ M)))
          (0, .query)
        let mapped : Option (OTOutput M) := match out with
          | some .aborted => some .aborted
          | _ => none
        return (mapped, ()))) { aborted := true } = _
    simp only [liftParty_bind, liftParty_query, liftParty_pure]
    erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inl_of_notMem _ _ h0]
    dsimp only [IdealFunctionality.toProtocol, otSFE, fsfe, SFEState.input, SFEState.partyOutput,
      StateT.run]
    rw [ProbOracleComp.sample_pure]
    simp only [Fin.isValue, Machine.runFrom_pure]
    erw [pure_bind, map_pure]; rfl
  have hinit : CR.init = pure ((), ({} : SFEState 2 (OTMessages M ⊕ Bool))) := rfl
  dsimp only [exec, Machine.run, Machine.link, senderAbortSepEnv, queryAdv, queryParty]
  erw [hinit, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    h1, pure_bind, Machine.runFrom_bind, Machine.runFrom_query, h2, pure_bind, Machine.runFrom_pure,
    Machine.closeProgram_map, Machine.closeProgram_pure, ProbComp.eval_map, ProbComp.eval_pure]
  simp [PMF.pure_map]

/-- For EVERY simulator `S` of `fot M`, `senderAbortSepEnv M` distinguishes
`compose (naiveOTHybrid M) (otSFE M).toProtocol` (under `dummyAdversary`, `C = {1}`) from
`(fot M).toProtocol` with `S` with exact advantage `1`. -/
theorem advantage_compose_naiveOTHybrid_fot_eq_one (M : Type)
    (S : ExecAdversary 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput M)
        (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2)))
      (RoutedNetR (OTOutput M)
        (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2))))
    (κ : ℕ) (z : List Bool) :
    advantage (compose (naiveOTHybrid M) (otSFE M).toProtocol) (fot M).toProtocol
      (dummyAdversary 2 _ _) S {1} (senderAbortSepEnv M) κ z = 1 := by
  have hreal := exec_naiveOTHybrid_senderAbortSepEnv_eval M κ z
  have hideal := exec_fot_senderAbortSepEnv_eval (M := M) S
    (Z := senderAbortSepEnv M)
    (pre := fun _ _ => queryAdv (.inr (.inr (.inr .abort))) >>= fun _ => pure ())
    (fun κ' z' => by simp only [senderAbortSepEnv, bind_assoc, pure_bind]; rfl)
    (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))) κ z
  rw [advantage, hreal, hideal]
  simp [Game.advantage, Game.succProbability]

/-- No `Game.IndistinguishableWithin` bound `< 1` can hold between
`compose (naiveOTHybrid M) (otSFE M).toProtocol` and `(fot M).toProtocol` for ANY simulator `S`
over any resource predicate `Within` admitting `senderAbortSepEnv M`. -/
theorem not_compose_naiveOTHybrid_indistinguishableWithin_fot (M : Type)
    (S : ExecAdversary 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput M)
        (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2)))
      (RoutedNetR (OTOutput M)
        (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2))))
    (z : ℕ → List Bool) {Resource : Type*}
    (Within : ℕ → Resource → Environment 2 (OTInput M) (OTOutput M)
      (RoutedNetQ 2 (OTInput M)
        (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2)))
      (RoutedNetR (OTOutput M)
        (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2))) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hZ : Within κ r (senderAbortSepEnv M)) (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun Z κ' => (exec (compose (naiveOTHybrid M) (otSFE M).toProtocol)
        (dummyAdversary 2 _ _) {1} Z κ' (z κ')).eval)
      (fun Z κ' => (exec (fot M).toProtocol S {1} Z κ' (z κ')).eval)
      Within ε := by
  intro hind
  have hle := hind κ r (senderAbortSepEnv M) hZ
  have h1 := advantage_compose_naiveOTHybrid_fot_eq_one M S κ (z κ)
  dsimp only [advantage] at h1
  rw [h1] at hle
  exact (not_lt_of_ge hle) hε

/-- Concrete `RealizesWithin` refutation: `compose (naiveOTHybrid M) (otSFE M).toProtocol` cannot
realize `fot M` with error `< 1` at `(pA := 1, pZ := 2)`. -/
theorem not_realizesWithin_naiveOTHybrid_fot (M : Type) (g : Polynomial ℕ)
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ) (hε : ε 1 2 κ < 1) :
    ¬ RealizesWithin (compose (naiveOTHybrid M) (otSFE M).toProtocol) (fot M) g ε := by
  intro hreal
  obtain ⟨S, _, _, _, hadv⟩ := hreal _ _ (dummyAdversary 2 _ _) 1
    (dummyAdversary_polyBounded 2 _ _)
  have hle := hadv {1} (senderAbortSepEnv M) 2 (senderAbortSepEnv_polyBounded M) κ []
  rw [advantage_compose_naiveOTHybrid_fot_eq_one] at hle
  exact (not_lt_of_ge hle) hε

private theorem not_realizes_of_sepEnv {n : ℕ} {In Out NetQ NetR NetQ' NetR' : Type}
    (π : Protocol n In Out NetQ NetR) (F : IdealFunctionality n In Out NetQ' NetR')
    (C : Finset (Fin n)) (Z : Environment n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
    (pZ : Polynomial ℕ) (hZ : Z.PolyBounded pZ)
    (hadv : ∀ S κ z, advantage π F.toProtocol
      (dummyAdversary n (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) S C Z κ z = 1) :
    ¬ Realizes π F := by
  intro hreal
  rw [Realizes, emulates_iff_emulatesDummy] at hreal
  obtain ⟨_, _, _, h⟩ := hreal
  obtain ⟨ν, hν, hbound⟩ := h pZ
  have ht : Filter.Tendsto ν Filter.atTop (nhds 0) := by simpa using hν 0
  obtain ⟨κ, hlt⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1))).exists
  have hle := hbound C Z hZ κ []
  rw [hadv] at hle
  exact (not_lt_of_ge hle) hlt

/-- Asymptotic separation corollary: unadapted `compose (naiveOTHybrid M) (otSFE M).toProtocol`
does NOT UC-realize `fot M`. -/
theorem not_realizes_naiveOTHybrid_fot (M : Type) :
    ¬ Realizes (compose (naiveOTHybrid M) (otSFE M).toProtocol) (fot M) :=
  not_realizes_of_sepEnv _ _ {1} (senderAbortSepEnv M) 2 (senderAbortSepEnv_polyBounded M)
    (advantage_compose_naiveOTHybrid_fot_eq_one M)

/-- Unadapted OT-in-SFE hybrid wrapper exposing sender `0`'s selective `.output (.inl ())` (mapped
to `.delivered m₀`) and `.aborted` on `(0, .query)`. -/
@[expose] def selectiveDeliverHybrid (M : Type) (m₀ : M) :
    HybridProtocol 2 (OTInput M) (OTOutput M) Unit Unit
      (SFEInput (OTMessages M ⊕ Bool)) (SFEOutput (Unit ⊕ M)) := fun κ C => {
  State := Unit
  init := pure ()
  handle q s :=
    match q with
    | .inl (0, .query) => do
      let out ← ProbOracleComp.query
        (spec := partySpec 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEOutput (Unit ⊕ M)))
        (0, .query)
      let mapped : Option (OTOutput M) := match out with
        | some (.output (.inl ())) => some (.delivered m₀)
        | some .aborted => some .aborted
        | _ => none
      return (mapped, ())
    | other => (otInSFEHybrid M κ C).handle other s }

/-- Explicit `7`-query environment turning `otSFE_selective_deliver_zero` into a UC distinguisher
between `compose (selectiveDeliverHybrid M m₀) (otSFE M).toProtocol` and `fot M`: submits
`msgs` and `b`, calls `.deliver 0`, reads `r₁Before = none`, calls `.abort`, reads `r₀After` and
`r₁After`, and checks `r₀After = some (.delivered m₀)` (together with `r₁Before = none` and
`r₁After = some .aborted`). -/
@[expose] def selectiveDeliverSepEnv (M : Type) [DecidableEq M] (msgs : OTMessages M)
    (b : Bool) (m₀ : M) :
    Environment 2 (OTInput M) (OTOutput M)
      (RoutedNetQ 2 (OTInput M)
        (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2)))
      (RoutedNetR (OTOutput M)
        (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2))) := fun _ _ => do
  let _ ← queryParty 0 (.send msgs)
  let _ ← queryParty 1 (.choose b)
  let _ ← queryAdv (.inr (.inr (.inr (.deliver 0))))
  let r₁Before ← queryParty 1 .query
  let _ ← queryAdv (.inr (.inr (.inr .abort)))
  let r₀After ← queryParty 0 .query
  let r₁After ← queryParty 1 .query
  let ok₀ := match r₀After with
    | some (.delivered m) => decide (m = m₀)
    | _ => false
  let ok₁ := match r₁After with
    | some .aborted => true
    | _ => false
  return r₁Before.isNone && ok₀ && ok₁

/-- `selectiveDeliverSepEnv` makes at most `7` oracle queries. -/
theorem selectiveDeliverSepEnv_isQueryBounded (M : Type) [DecidableEq M] (msgs : OTMessages M)
    (b : Bool) (m₀ : M) (κ : ℕ) (aux : List Bool) :
    OracleComp.IsQueryBounded (selectiveDeliverSepEnv M msgs b m₀ κ aux) 7 := by
  dsimp only [selectiveDeliverSepEnv, queryParty, queryAdv]
  exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ =>
              (OracleComp.IsCostBounded.query _).bind fun _ =>
                OracleComp.IsCostBounded.pure _ 0).mono (by simp)

private theorem selectiveDeliverSepEnv_polyBounded (M : Type) [DecidableEq M] (msgs : OTMessages M)
    (b : Bool) (m₀ : M) : (selectiveDeliverSepEnv M msgs b m₀).PolyBounded 7 := by
  intro κ aux
  rw [show (7 : Polynomial ℕ).eval κ = 7 by simp [Polynomial.eval_ofNat]]
  exact selectiveDeliverSepEnv_isQueryBounded M msgs b m₀ κ aux

private theorem selectiveDeliver_step_inl {M : Type} (m₀ : M) (κ : ℕ)
    (i : Fin 2) (x : OTInput M) (sfe : SFEState 2 (OTMessages M ⊕ Bool)) :
    ((corruptRouter ∅ (compose (selectiveDeliverHybrid M m₀) (otSFE M).toProtocol κ ∅)).handle
        (.inl (i, x))).run ((), sfe) =
      Equiv.prodAssoc (protocolSpec 2 (OTInput M) (OTOutput M) Unit Unit (.inl (i, x))) Unit
        (corruptRouter ∅ ((otSFE M).toProtocol κ ∅)).State <$>
        (corruptRouter ∅ ((otSFE M).toProtocol κ ∅)).runFrom
          (liftParty (((selectiveDeliverHybrid M m₀ κ ∅).handle (.inl (i, x))).run ())) sfe := by
  rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty i)]; rfl

private theorem selectiveDeliver_step_setup {M : Type} (msgs : OTMessages M) (b : Bool)
    (m₀ : M) (κ : ℕ) :
    let CR := corruptRouter ∅ (compose (selectiveDeliverHybrid M m₀) (otSFE M).toProtocol κ ∅)
    let s1 : SFEState 2 (OTMessages M ⊕ Bool) :=
      { inputs := Function.update (fun _ : Fin 2 => none) 0 (some (Sum.inl msgs)) }
    let sAll : SFEState 2 (OTMessages M ⊕ Bool) :=
      { s1 with inputs := Function.update s1.inputs 1 (some (Sum.inr b)) }
    let sDel : SFEState 2 (OTMessages M ⊕ Bool) :=
      { sAll with delivered := Function.update sAll.delivered 0 true }
    ((CR.handle (.inl (0, .send msgs))).run ((), ({} : SFEState 2 (OTMessages M ⊕ Bool))) =
      pure (none, ((), s1))) ∧
    ((CR.handle (.inl (1, .choose b))).run ((), s1) = pure (none, ((), sAll))) ∧
    ((CR.handle (.inr (.inr (.inr (.inr (.deliver 0)))))).run ((), sAll) =
      pure (.inr (.inr (.inr .ack)), ((), sDel))) := by
  intro CR s1 sAll sDel
  have hall : sAll.allSubmitted = true := by
    simp [sAll, s1, SFEState.allSubmitted, Fin.forall_fin_two, Function.update_self,
      Function.update_of_ne]
  refine ⟨?_, ?_, ?_⟩
  · have hCR : ((corruptRouter ∅ ((otSFE M).toProtocol κ ∅)).handle
        (.inl (0, .input (.inl msgs)))).run {} = pure (none, s1) := by
      simp [corruptRouter, IdealFunctionality.toProtocol, otSFE, fsfe, SFEState.input, StateT.run,
        ProbOracleComp.sample_pure, s1]
    dsimp only [CR]; rw [selectiveDeliver_step_inl]
    dsimp only [selectiveDeliverHybrid, otInSFEHybrid, StateT.run]
    erw [liftParty_bind, liftParty_query, liftParty_pure, Machine.runFrom_bind,
      Machine.runFrom_query, hCR, pure_bind, Machine.runFrom_pure, map_pure]; rfl
  · have hCR : ((corruptRouter ∅ ((otSFE M).toProtocol κ ∅)).handle
        (.inl (1, .input (.inr b)))).run s1 = pure (none, sAll) := by
      simp [corruptRouter, IdealFunctionality.toProtocol, otSFE, fsfe, SFEState.input, StateT.run,
        ProbOracleComp.sample_pure, s1, sAll, Function.update_of_ne]
    dsimp only [CR]; rw [selectiveDeliver_step_inl]
    dsimp only [selectiveDeliverHybrid, otInSFEHybrid, StateT.run]
    erw [liftParty_bind, liftParty_query, liftParty_pure, Machine.runFrom_bind,
      Machine.runFrom_query, hCR, pure_bind, Machine.runFrom_pure, map_pure]; rfl
  · dsimp only [CR]; erw [compose_handle_inr_inr_inr, corruptRouter_handle_inr_inr, StateT.run_map]
    dsimp only [IdealFunctionality.toProtocol, otSFE, fsfe, SFEState.backdoor, StateT.run, sDel]
    erw [hall, ProbOracleComp.sample_pure, map_pure]; rfl

private theorem selectiveDeliver_step_abort {M : Type} (msgs : OTMessages M) (b : Bool)
    (m₀ : M) (κ : ℕ) :
    let CR := corruptRouter ∅ (compose (selectiveDeliverHybrid M m₀) (otSFE M).toProtocol κ ∅)
    let s1 : SFEState 2 (OTMessages M ⊕ Bool) :=
      { inputs := Function.update (fun _ : Fin 2 => none) 0 (some (Sum.inl msgs)) }
    let sAll : SFEState 2 (OTMessages M ⊕ Bool) :=
      { s1 with inputs := Function.update s1.inputs 1 (some (Sum.inr b)) }
    let sDel : SFEState 2 (OTMessages M ⊕ Bool) :=
      { sAll with delivered := Function.update sAll.delivered 0 true }
    let sAb : SFEState 2 (OTMessages M ⊕ Bool) := { sDel with aborted := true }
    ((CR.handle (.inl (1, .query))).run ((), sDel) = pure (none, ((), sDel))) ∧
    ((CR.handle (.inr (.inr (.inr (.inr .abort))))).run ((), sDel) =
      pure (.inr (.inr (.inr .ack)), ((), sAb))) ∧
    ((CR.handle (.inl (0, .query))).run ((), sAb) = pure (some (.delivered m₀), ((), sAb))) ∧
    ((CR.handle (.inl (1, .query))).run ((), sAb) = pure (some .aborted, ((), sAb))) := by
  intro CR s1 sAll sDel sAb
  have heval : sAll.eval? (otEvalFn M) = some (otEvalFn M fun i =>
      match i with | 0 => Sum.inl msgs | 1 => Sum.inr b) := by
    simp only [sAll, s1, SFEState.eval?, Fin.forall_fin_two,
      Function.update_self, Option.isSome_some]
    congr 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hCR : ((corruptRouter ∅ ((otSFE M).toProtocol κ ∅)).handle (.inl (1, .query))).run
        sDel = pure (none, sDel) := by
      simp [corruptRouter, IdealFunctionality.toProtocol, otSFE, fsfe, SFEState.input,
        SFEState.partyOutput, StateT.run, ProbOracleComp.sample_pure, sDel, sAll,
        Function.update_of_ne]
    dsimp only [CR]
    rw [selectiveDeliver_step_inl]
    dsimp only [selectiveDeliverHybrid, otInSFEHybrid, StateT.run]
    simp only [liftParty_bind, liftParty_query, liftParty_pure]
    erw [Machine.runFrom_bind, Machine.runFrom_query, hCR, pure_bind, Machine.runFrom_pure,
      map_pure]
    rfl
  · dsimp only [CR]
    erw [compose_handle_inr_inr_inr, corruptRouter_handle_inr_inr, StateT.run_map]
    dsimp only [IdealFunctionality.toProtocol, otSFE, fsfe, SFEState.backdoor, StateT.run, sAb]
    rw [ProbOracleComp.sample_pure]
    erw [map_pure]
    rfl
  · have hCR : ((corruptRouter ∅ ((otSFE M).toProtocol κ ∅)).handle (.inl (0, .query))).run
        sAb = pure (some (.output (.inl ())), sAb) := by
      have hheval : sAb.eval? (otEvalFn M) = sAll.eval? (otEvalFn M) := rfl
      rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty 0)]
      dsimp only [IdealFunctionality.toProtocol, otSFE, fsfe, SFEState.input,
        SFEState.partyOutput, StateT.run]
      rw [hheval, heval]
      simp only [sAb, sDel, Function.update_self, ↓reduceIte, Option.map_some, otEvalFn,
        ProbOracleComp.sample_pure]
      rfl
    dsimp only [CR]
    rw [selectiveDeliver_step_inl]
    dsimp only [selectiveDeliverHybrid, otInSFEHybrid, StateT.run]
    simp only [liftParty_bind, liftParty_query, liftParty_pure]
    erw [Machine.runFrom_bind, Machine.runFrom_query, hCR, pure_bind, Machine.runFrom_pure,
      map_pure]
    rfl
  · have hCR : ((corruptRouter ∅ ((otSFE M).toProtocol κ ∅)).handle (.inl (1, .query))).run
        sAb = pure (some .aborted, sAb) := by
      simp [corruptRouter, IdealFunctionality.toProtocol, otSFE, fsfe, SFEState.input,
        SFEState.partyOutput, StateT.run, ProbOracleComp.sample_pure, sAb, sDel, sAll,
        Function.update_of_ne]
    dsimp only [CR]
    rw [selectiveDeliver_step_inl]
    dsimp only [selectiveDeliverHybrid, otInSFEHybrid, StateT.run]
    simp only [liftParty_bind, liftParty_query, liftParty_pure]
    erw [Machine.runFrom_bind, Machine.runFrom_query, hCR, pure_bind, Machine.runFrom_pure,
      map_pure]
    rfl

private theorem exec_selectiveDeliverSepEnv_real {M : Type} [DecidableEq M]
    (msgs : OTMessages M) (b : Bool) (m₀ : M) (κ : ℕ) (z : List Bool) :
    (exec (compose (selectiveDeliverHybrid M m₀) (otSFE M).toProtocol) (dummyAdversary 2 _ _)
      ∅ (selectiveDeliverSepEnv M msgs b m₀) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  dsimp only [exec, Machine.run, Machine.link, selectiveDeliverSepEnv, queryParty, queryAdv]
  let CR := corruptRouter ∅ (compose (selectiveDeliverHybrid M m₀) (otSFE M).toProtocol κ ∅)
  obtain ⟨h1, h2, h3⟩ := selectiveDeliver_step_setup msgs b m₀ κ
  obtain ⟨h4, h5, h6, h7⟩ := selectiveDeliver_step_abort msgs b m₀ κ
  have hinit : CR.init = pure ((), ({} : SFEState 2 (OTMessages M ⊕ Bool))) := rfl
  erw [hinit, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    h1, pure_bind, Machine.runFrom_bind, Machine.runFrom_query, h2, pure_bind, Machine.runFrom_bind,
    Machine.runFrom_query, h3, pure_bind, Machine.runFrom_bind, Machine.runFrom_query, h4,
    pure_bind, Machine.runFrom_bind, Machine.runFrom_query, h5, pure_bind, Machine.runFrom_bind,
    Machine.runFrom_query, h6, pure_bind, Machine.runFrom_bind, Machine.runFrom_query, h7,
    pure_bind, Machine.runFrom_pure, Machine.closeProgram_map, Machine.closeProgram_pure,
    ProbComp.eval_map, ProbComp.eval_pure]
  simp [PMF.pure_map]

private def selectiveDeliverTail {M : Type} [DecidableEq M] {AdvQ AdvR : Type}
    (m₀ : M) (r₁Before : Option (OTOutput M)) :
    ProbOracleComp (execSpec 2 (OTInput M) (OTOutput M) AdvQ AdvR) Bool := do
  let r₀After ← queryParty 0 .query
  let r₁After ← queryParty 1 .query
  let ok₀ := match r₀After with
    | some (.delivered m) => decide (m = m₀)
    | _ => false
  let ok₁ := match r₁After with
    | some .aborted => true
    | _ => false
  return r₁Before.isNone && ok₀ && ok₁

private theorem exec_selectiveDeliverSepEnv_ideal {M : Type} [DecidableEq M]
    (S : ExecAdversary 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput M)
        (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2)))
      (RoutedNetR (OTOutput M)
        (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2))))
    (msgs : OTMessages M) (b : Bool) (m₀ : M) (κ : ℕ) (z : List Bool) :
    (exec (fot M).toProtocol S ∅ (selectiveDeliverSepEnv M msgs b m₀) κ z).eval =
      PMF.pure false := by
  let AdvQ := RoutedNetQ 2 (OTInput M)
    (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2))
  let AdvR := RoutedNetR (OTOutput M)
    (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2))
  let EM := execMachine (fot M).toProtocol S κ ∅
  let pre : ProbOracleComp (execSpec 2 (OTInput M) (OTOutput M) AdvQ AdvR)
      (Option (OTOutput M)) := do
    let _ ← queryParty 0 (.send msgs)
    let _ ← queryParty 1 (.choose b)
    let _ ← queryAdv (.inr (.inr (.inr (.deliver 0))))
    let r₁Before ← queryParty 1 .query
    let _ ← queryAdv (.inr (.inr (.inr .abort)))
    return r₁Before
  have hZ : selectiveDeliverSepEnv M msgs b m₀ κ z =
      (pre >>= fun r₁ => selectiveDeliverTail m₀ r₁) := by
    simp only [selectiveDeliverSepEnv, selectiveDeliverTail, pre, bind_assoc, pure_bind]; rfl
  dsimp only [exec, Machine.run, Machine.link]
  rw [hZ]
  erw [Machine.closeProgram_bind, ProbComp.eval_bind]
  simp only [Machine.closeProgram_map, ProbComp.eval_map]
  have hstep : ∀ (r₁ : Option (OTOutput M)) (s' : EM.State),
      PMF.map Prod.fst (Machine.closeProgram (EM.runFrom (selectiveDeliverTail m₀ r₁) s')).eval =
        PMF.pure false := by
    intro r₁ s'
    dsimp only [EM, selectiveDeliverTail, queryParty]
    erw [Machine.runFrom_bind, Machine.runFrom_query,
      fot_honest_sender_query_eq_none S κ (Finset.notMem_empty 0) s', pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.closeProgram_bind, ProbComp.eval_bind]
    simp only [Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure,
      Bool.and_false, Bool.false_and, PMF.map_bind, PMF.pure_map, PMF.bind_const]
  have hrun : ∀ s : EM.State,
      PMF.map Prod.fst (Machine.closeProgram
        (EM.runFrom (pre >>= fun r₁ => selectiveDeliverTail m₀ r₁) s)).eval = PMF.pure false := by
    intro s
    rw [Machine.runFrom_bind, Machine.closeProgram_bind, ProbComp.eval_bind, PMF.map_bind]
    exact (congrArg (PMF.bind _) (funext fun ⟨r₁, s'⟩ => hstep r₁ s')).trans (PMF.bind_const _ _)
  exact (congrArg (PMF.bind _) (funext hrun)).trans (PMF.bind_const _ _)

/-- For EVERY simulator `S` of `fot M`, `selectiveDeliverSepEnv M msgs b m₀` distinguishes
`compose (selectiveDeliverHybrid M m₀) (otSFE M).toProtocol` from `(fot M).toProtocol` with `S`
with exact advantage `1`. -/
theorem advantage_compose_selectiveDeliver_fot_eq_one {M : Type} [DecidableEq M]
    (msgs : OTMessages M) (b : Bool) (m₀ : M)
    (S : ExecAdversary 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput M)
        (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2)))
      (RoutedNetR (OTOutput M)
        (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2))))
    (κ : ℕ) (z : List Bool) :
    advantage (compose (selectiveDeliverHybrid M m₀) (otSFE M).toProtocol) (fot M).toProtocol
      (dummyAdversary 2 _ _) S ∅ (selectiveDeliverSepEnv M msgs b m₀) κ z = 1 := by
  rw [advantage, exec_selectiveDeliverSepEnv_real, exec_selectiveDeliverSepEnv_ideal]
  simp [Game.advantage, Game.succProbability]

/-- No `Game.IndistinguishableWithin` bound `< 1` holds between
`compose (selectiveDeliverHybrid M m₀) (otSFE M).toProtocol` and `(fot M).toProtocol` for ANY
simulator `S` over any `Within` admitting `selectiveDeliverSepEnv M msgs b m₀`. -/
theorem not_selectiveDeliver_indistinguishableWithin_fot {M : Type} [DecidableEq M]
    (msgs : OTMessages M) (b : Bool) (m₀ : M)
    (S : ExecAdversary 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput M)
        (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2)))
      (RoutedNetR (OTOutput M)
        (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2))))
    (z : ℕ → List Bool) {Resource : Type*}
    (Within : ℕ → Resource → Environment 2 (OTInput M) (OTOutput M)
      (RoutedNetQ 2 (OTInput M)
        (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2)))
      (RoutedNetR (OTOutput M)
        (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2))) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hZ : Within κ r (selectiveDeliverSepEnv M msgs b m₀)) (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun Z κ' => (exec (compose (selectiveDeliverHybrid M m₀) (otSFE M).toProtocol)
        (dummyAdversary 2 _ _) ∅ Z κ' (z κ')).eval)
      (fun Z κ' => (exec (fot M).toProtocol S ∅ Z κ' (z κ')).eval)
      Within ε := by
  intro hind
  have hle := hind κ r (selectiveDeliverSepEnv M msgs b m₀) hZ
  have h1 := advantage_compose_selectiveDeliver_fot_eq_one msgs b m₀ S κ (z κ)
  dsimp only [advantage] at h1
  rw [h1] at hle
  exact (not_lt_of_ge hle) hε

/-- Asymptotic separation corollary: `compose (selectiveDeliverHybrid M m₀) (otSFE M).toProtocol`
does NOT UC-realize `fot M` whenever `M` is nonempty (`m₀ : M`). -/
theorem not_realizes_selectiveDeliverHybrid_fot {M : Type} (msgs : OTMessages M)
    (b : Bool) (m₀ : M) :
    ¬ Realizes (compose (selectiveDeliverHybrid M m₀) (otSFE M).toProtocol) (fot M) :=
  not_realizes_of_sepEnv _ _ ∅
    (@selectiveDeliverSepEnv M (Classical.typeDecidableEq M) msgs b m₀) 7
    (@selectiveDeliverSepEnv_polyBounded M (Classical.typeDecidableEq M) msgs b m₀)
    (@advantage_compose_selectiveDeliver_fot_eq_one M (Classical.typeDecidableEq M) msgs b m₀)

/-- Concrete separation games lifting `otSFE_sender_abort_differs_from_fot` and
`otSFE_selective_deliver_zero` into `Game.succProbability = 1` witnesses. -/
theorem otSFE_protocol_level_concrete_diff {M : Type} [DecidableEq M] (msgs : OTMessages M)
    (b : Bool) (κ : ℕ) (C : Finset (Fin 2)) :
    Game.succProbability
      ((fun o : Option (SFEOutput (Unit ⊕ M)) => decide (o = some .aborted)) <$>
        (((otSFE M).toProtocol κ C).run do
          let _ ← ProbOracleComp.query (Sum.inr SFEBackdoor.abort)
          ProbOracleComp.query (Sum.inl ((0 : Fin 2), .query)))).eval = 1 ∧
    Game.succProbability
      ((fun t : Option (SFEOutput (Unit ⊕ M)) × Option (SFEOutput (Unit ⊕ M)) ×
          Option (SFEOutput (Unit ⊕ M)) =>
        decide (t = (none, some (.output (.inl ())), some .aborted))) <$>
        (((otSFE M).toProtocol κ ∅).run do
          let _ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), .input (.inl msgs)))
          let _ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), .input (.inr b)))
          let _ ← ProbOracleComp.query (Sum.inr (SFEBackdoor.deliver 0))
          let r₁Before ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), .query))
          let _ ← ProbOracleComp.query (Sum.inr SFEBackdoor.abort)
          let r₀After ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), .query))
          let r₁After ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), .query))
          return (r₁Before, r₀After, r₁After))).eval = 1 := by
  constructor
  · rw [ProbComp.eval_map, (otSFE_sender_abort_differs_from_fot M κ C).1]
    simp [Game.succProbability]
  · rw [ProbComp.eval_map, otSFE_selective_deliver_zero msgs b κ]
    simp [Game.succProbability]

end Cslib.Crypto.Protocols.UC
