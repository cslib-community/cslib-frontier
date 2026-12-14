/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Certificates
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulation
import CslibFrontier.Crypto.Protocols.UC.PPT.Composition

/-!
# Uniform Strict-PPT Word-Port UC Realization for `fAuthGMW`-Hybrid Malicious GMW

Pairs the exact zero-error execution theorem (`exec_maliciousGMWAuth_eq` in `Simulation.lean`)
with the uniform strict-PPT certificates (`Certificates.lean`) to establish computational word-port
UC realization (`Computational.Witness`, `Computational.EmulatesOn`) of
`fsfe (MPC.circuitFunctionality n wIn wOut C)` by both:
* the original `fAuthGMW`-hybrid protocol `maliciousGMWAuthProtocol n wIn wOut C`; and
* the capacity-matched finite-state equivalent `maliciousGMWAuthBoundedProtocol n wIn wOut C`
  (with `Protocol.IsPPT` certificate `maliciousGMWAuthBoundedProtocol_isPPT`),

in this library's static-corruption, fixed-rank (`n ≥ 1`, `[NeZero n]`), pull-based, uniform
strict-PPT word model (`CslibFrontier/Crypto/Protocols/UC/Computational.lean`), for arbitrary
control word ports `ctl : WordPort AdvQ AdvR`.

Also provides the `ExecCap`-hardened target profile `maliciousGMWAuthExecCutTarget` (via
`Computational.Profile.execCut`) together with uniform strict-PPT closed-execution laws for both
the ideal and real worlds (`isPPT_ideal_exec_maliciousGMWAuth`, `isPPT_real_exec_maliciousGMWAuth`).

## Model boundary

Security holds in Frontier's static-corruption, pull-based, uniform strict-PPT word model over
fixed `(n, wIn, wOut, C)`. No equivalence with interactive Turing machine UC ([Canetti2020]) is
claimed, and `fAuthGMW` itself remains an ideal hybrid functionality (its OT-hybrid realization
is tracked separately under `#1212`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthTarget`: unrestricted baseline strict-PPT profiles
  (`Computational.Profile.all`) over `gmwAuthRealNetPort n wIn wOut` and
  `gmwAuthIdealNetPort n wIn wOut`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthExecCutSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthExecCutTarget`: reply-bounded adversary source and
  `ExecCap`-capped target profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_maliciousGMWAuthBounded_eq`: exact `ProbComp Bool` equality
  between `maliciousGMWAuthBoundedProtocol` and `maliciousGMWAuthProtocol` for all adversaries,
  corruption sets, environments, security parameters, and auxiliary inputs.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuth_witness`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuth_emulatesOn`: uniform strict-PPT realization of
  `fsfe (MPC.circuitFunctionality n wIn wOut C)` by `maliciousGMWAuthProtocol n wIn wOut C`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthBounded_witness`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthBounded_emulatesOn`: uniform strict-PPT realization
  of `fsfe (MPC.circuitFunctionality n wIn wOut C)` by `maliciousGMWAuthBoundedProtocol n wIn
  wOut C`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuth_execCut_witness`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuth_emulatesOn_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_maliciousGMWAuth`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_maliciousGMWAuth`: `ExecCap`-hardened realization and
  strict-PPT closed execution laws for both ideal and real executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party Boolean circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Turing.MultiTapeTM Cslib.Probability

/-! ### Exact coupling between `maliciousGMWAuthBoundedProtocol` and `maliciousGMWAuthProtocol` -/

private theorem fAuthGMW_handle_map_state {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (q : (Fin n × AuthGMWInput n) ⊕ AuthGMWBackQ n)
    (b : BoundedAuthState n (gmwCapVal n wIn wOut C)) :
    (((fAuthGMW n (gmwCap n wIn wOut C)).toProtocol κ Cset).handle q).run b.toAuthState =
      Prod.map _root_.id BoundedAuthState.toAuthState <$>
        (((fAuthGMWBounded n (gmwCapVal n wIn wOut C)).toProtocol κ Cset).handle q).run b := by
  rcases q with ⟨i, x⟩ | bq
  · change ProbOracleComp.sample (pure (b.toAuthState.onInput i x)) =
      Prod.map _root_.id BoundedAuthState.toAuthState <$>
        ProbOracleComp.sample (pure (b.stepInput i x))
    rw [ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, map_pure]
    exact congrArg pure (Prod.ext rfl (BoundedAuthState.toAuthState_stepInput i x b).symm)
  · change ProbOracleComp.sample (pure (b.toAuthState.onBackdoor bq)) =
      Prod.map _root_.id BoundedAuthState.toAuthState <$>
        ProbOracleComp.sample (pure (b.stepBackdoor bq))
    rw [ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, map_pure]
    exact congrArg pure (Prod.ext rfl (BoundedAuthState.toAuthState_stepBackdoor bq b).symm)

/-- `maliciousGMWAuthBoundedProtocol` and `maliciousGMWAuthProtocol` define the exact same `UC.exec`
probabilistic computation for every adversary, corruption set, environment, security parameter, and
auxiliary input. -/
theorem exec_maliciousGMWAuthBounded_eq (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (maliciousGMWAuthBoundedProtocol n wIn wOut C) A Cset Z κ z =
      exec (maliciousGMWAuthProtocol n wIn wOut C) A Cset Z κ z := by
  let hSub := fAuthGMW_handle_map_state C κ Cset
  let hSubR := handle_corruptRouter_map_state Cset
    ((fAuthGMW n (gmwCap n wIn wOut C)).toProtocol κ Cset)
    ((fAuthGMWBounded n (gmwCapVal n wIn wOut C)).toProtocol κ Cset)
    BoundedAuthState.toAuthState hSub
  let hProto := Machine.comp_handle_map_state
    (hybridWrap (maliciousGMWAuthHybrid n wIn wOut C κ Cset))
    (corruptRouter Cset ((fAuthGMW n (gmwCap n wIn wOut C)).toProtocol κ Cset))
    (corruptRouter Cset ((fAuthGMWBounded n (gmwCapVal n wIn wOut C)).toProtocol κ Cset))
    BoundedAuthState.toAuthState hSubR
  let hProtoR := handle_corruptRouter_map_state Cset
    (maliciousGMWAuthProtocol n wIn wOut C κ Cset)
    (maliciousGMWAuthBoundedProtocol n wIn wOut C κ Cset)
    (Prod.map _root_.id BoundedAuthState.toAuthState) hProto
  let hExec := Machine.comp_handle_map_state (liftAdversary (A κ Cset))
    (corruptRouter Cset (maliciousGMWAuthProtocol n wIn wOut C κ Cset))
    (corruptRouter Cset (maliciousGMWAuthBoundedProtocol n wIn wOut C κ Cset))
    (Prod.map _root_.id BoundedAuthState.toAuthState) hProtoR
  let f : (execMachine (maliciousGMWAuthBoundedProtocol n wIn wOut C) A κ Cset).State →
      (execMachine (maliciousGMWAuthProtocol n wIn wOut C) A κ Cset).State :=
    Prod.map _root_.id (Prod.map _root_.id BoundedAuthState.toAuthState)
  symm
  dsimp only [exec, Machine.run, Machine.link]
  simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_map]
  have hinit : (execMachine (maliciousGMWAuthProtocol n wIn wOut C) A κ Cset).init =
      f <$> (execMachine (maliciousGMWAuthBoundedProtocol n wIn wOut C) A κ Cset).init := by
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      maliciousGMWAuthProtocol, maliciousGMWAuthBoundedProtocol, compose, hybridWrap,
      hybridWrapWith, maliciousGMWAuthHybrid, fAuthGMW, fAuthGMWBounded,
      IdealFunctionality.toProtocol, f]
    simp only [pure_bind, gmwCap, map_bind, map_pure]
    refine bind_congr fun sA => ?_
    exact congrArg pure (by simp only [Prod.map_apply, id_eq,
      BoundedAuthState.toAuthState_empty])
  rw [hinit, ← bind_pure_comp, bind_assoc]
  simp only [pure_bind]
  refine congrArg (Bind.bind _) (funext fun s => ?_)
  rw [Machine.runFrom_map_state (execMachine (maliciousGMWAuthProtocol n wIn wOut C) A κ Cset)
    (execMachine (maliciousGMWAuthBoundedProtocol n wIn wOut C) A κ Cset) f hExec (Z κ z) s,
    Machine.closeProgram_map, ← bind_pure_comp (f := Prod.map _root_.id f),
    ← bind_pure_comp (f := Prod.fst), bind_assoc]
  simp only [pure_bind, Prod.map_fst, id_eq]
  exact bind_pure_comp Prod.fst _

/-- Exact distributional equality between `exec (maliciousGMWAuthProtocol ...)` with any adversary
`A` and `exec (fsfe ...).toProtocol` with `compSim (maliciousGMWAuthSim ...) A`. -/
theorem eval_exec_maliciousGMWAuth_compSim_eq (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWAuthProtocol n wIn wOut C) A Cset Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (compSim (maliciousGMWAuthSim n wIn wOut C) A) Cset Z κ z).eval := by
  rw [exec_eq_exec_dummy (maliciousGMWAuthProtocol n wIn wOut C) A Cset Z κ z,
    exec_compSim (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (maliciousGMWAuthSim n wIn wOut C) A Cset Z κ z,
    exec_maliciousGMWAuth_eq]

/-- Exact distributional equality between `exec (maliciousGMWAuthBoundedProtocol ...)` with any
adversary `A` and `exec (fsfe ...).toProtocol` with `compSim (maliciousGMWAuthSim ...) A`. -/
theorem eval_exec_maliciousGMWAuthBounded_compSim_eq (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWAuthBoundedProtocol n wIn wOut C) A Cset Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (compSim (maliciousGMWAuthSim n wIn wOut C) A) Cset Z κ z).eval := by
  rw [exec_maliciousGMWAuthBounded_eq, eval_exec_maliciousGMWAuth_compSim_eq]

/-! ### Unrestricted strict-PPT profiles, witnesses, and emulation -/

/-- Unrestricted uniform strict-PPT real-world profile for `maliciousGMWAuthProtocol` over
`gmwAuthRealNetPort n wIn wOut` (`[NeZero n]`). -/
@[expose] def maliciousGMWAuthSource (n wIn wOut : ℕ) [NeZero n] (AdvQ AdvR : Type) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR :=
  Computational.Profile.all (gmwAuthRealNetPort n wIn wOut)

/-- Unrestricted uniform strict-PPT ideal-world profile for `fsfe` over
`gmwAuthIdealNetPort n wIn wOut` (`[NeZero n]`). -/
@[expose] def maliciousGMWAuthTarget (n wIn wOut : ℕ) [NeZero n] (AdvQ AdvR : Type) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR :=
  Computational.Profile.all (gmwAuthIdealNetPort n wIn wOut)

/-- Uniform strict-PPT `Computational.Witness` for `maliciousGMWAuthProtocol n wIn wOut C`
realizing `(fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol` with unrestricted baseline
profiles (#1212; static-corruption, fixed-rank, pull-based word model, not ITM UC [Canetti2020]).
-/
theorem maliciousGMWAuth_witness (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR}
    (hA : (maliciousGMWAuthSource n wIn wOut AdvQ AdvR).Eligible ctl A) :
    Computational.Witness (sfePartyPort n wIn wOut) ctl
      (maliciousGMWAuthSource n wIn wOut AdvQ AdvR)
      (maliciousGMWAuthTarget n wIn wOut AdvQ AdvR)
      (maliciousGMWAuthProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWAuthSim n wIn wOut C) A) :=
  ⟨⟨isPPT_compSim_maliciousGMWAuthSim n wIn wOut C ctl hA.1, trivial⟩,
    fun _ _ hZ => ⟨hZ.1, trivial⟩,
    fun Cset Z _ => Computational.Close.of_eval_eq
      (eval_exec_maliciousGMWAuth_compSim_eq n wIn wOut C A Cset Z)⟩

/-- Uniform strict-PPT computational UC emulation (`Computational.EmulatesOn`) of
`(fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol` by `maliciousGMWAuthProtocol n wIn wOut
C` over arbitrary control word port `ctl : WordPort AdvQ AdvR` with zero hardness assumption and
unrestricted baseline profiles (#1212; static-corruption, fixed-rank, pull-based word model, not
ITM UC [Canetti2020]). -/
theorem maliciousGMWAuth_emulatesOn (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (sfePartyPort n wIn wOut) ctl
      (maliciousGMWAuthSource n wIn wOut AdvQ AdvR)
      (maliciousGMWAuthTarget n wIn wOut AdvQ AdvR)
      (maliciousGMWAuthProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  fun _ hA => ⟨compSim (maliciousGMWAuthSim n wIn wOut C) _,
    maliciousGMWAuth_witness n wIn wOut C ctl hA⟩

/-- Uniform strict-PPT `Computational.Witness` for `maliciousGMWAuthBoundedProtocol n wIn wOut C`
(the finite-state variant certified `Protocol.IsPPT` by `maliciousGMWAuthBoundedProtocol_isPPT`)
realizing `(fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol` (#1212; static-corruption,
fixed-rank, pull-based word model, not ITM UC [Canetti2020]). -/
theorem maliciousGMWAuthBounded_witness (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR}
    (hA : (maliciousGMWAuthSource n wIn wOut AdvQ AdvR).Eligible ctl A) :
    Computational.Witness (sfePartyPort n wIn wOut) ctl
      (maliciousGMWAuthSource n wIn wOut AdvQ AdvR)
      (maliciousGMWAuthTarget n wIn wOut AdvQ AdvR)
      (maliciousGMWAuthBoundedProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWAuthSim n wIn wOut C) A) :=
  ⟨⟨isPPT_compSim_maliciousGMWAuthSim n wIn wOut C ctl hA.1, trivial⟩,
    fun _ _ hZ => ⟨hZ.1, trivial⟩,
    fun Cset Z _ => Computational.Close.of_eval_eq
      (eval_exec_maliciousGMWAuthBounded_compSim_eq n wIn wOut C A Cset Z)⟩

/-- Uniform strict-PPT computational UC emulation (`Computational.EmulatesOn`) of
`(fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol` by the `Protocol.IsPPT`-certified
protocol `maliciousGMWAuthBoundedProtocol n wIn wOut C` (#1212; static-corruption, fixed-rank,
pull-based word model, not ITM UC [Canetti2020]). -/
theorem maliciousGMWAuthBounded_emulatesOn (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (sfePartyPort n wIn wOut) ctl
      (maliciousGMWAuthSource n wIn wOut AdvQ AdvR)
      (maliciousGMWAuthTarget n wIn wOut AdvQ AdvR)
      (maliciousGMWAuthBoundedProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  fun _ hA => ⟨compSim (maliciousGMWAuthSim n wIn wOut C) _,
    maliciousGMWAuthBounded_witness n wIn wOut C ctl hA⟩

/-! ### `ExecCap`-hardened target profile and strict-PPT closed execution laws -/

/-- Reply-bounded strict-PPT real-world profile over `gmwAuthRealNetPort n wIn wOut` and control
port `ctl`. -/
@[expose] def maliciousGMWAuthExecCutSource (n wIn wOut : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR where
  network := gmwAuthRealNetPort n wIn wOut
  adversary A :=
    Machine.IsReplyBounded A (WordInterface.net (gmwAuthRealNetPort n wIn wOut))
      (WordInterface.net ctl)
  tester _ _ _ := True

/-- `ExecCap`-hardened ideal-world target profile for `fsfe (MPC.circuitFunctionality n wIn wOut C)`
built via `Computational.Profile.execCut`. -/
@[expose] def maliciousGMWAuthExecCutTarget (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR :=
  Computational.Profile.execCut (sfePartyPort n wIn wOut) (sfeBackPort n) ctl
    (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol

/-- `ExecCap`-hardened `Computational.Witness` for `maliciousGMWAuthProtocol n wIn wOut C`
realizing `(fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol`. Every reply-bounded
strict-PPT `ExecAdversary` yields `ExecCap` for `compSim (maliciousGMWAuthSim n wIn wOut C) A`
against `fsfe` automatically via `maliciousGMWAuthSim_isReplyBounded` and
`fsfe_circuitFunctionality_isReplyBounded`. -/
theorem maliciousGMWAuth_execCut_witness (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR}
    (hA : (maliciousGMWAuthExecCutSource n wIn wOut ctl).Eligible ctl A) :
    Computational.Witness (sfePartyPort n wIn wOut) ctl
      (maliciousGMWAuthExecCutSource n wIn wOut ctl)
      (maliciousGMWAuthExecCutTarget n wIn wOut C ctl)
      (maliciousGMWAuthProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWAuthSim n wIn wOut C) A) := by
  refine ⟨⟨isPPT_compSim_maliciousGMWAuthSim n wIn wOut C ctl hA.1, trivial⟩,
    fun Cset Z hZ => ?_,
    fun Cset Z _ => Computational.Close.of_eval_eq
      (eval_exec_maliciousGMWAuth_compSim_eq n wIn wOut C A Cset Z)⟩
  rw [maliciousGMWAuthExecCutTarget, Computational.Profile.tests_execCut_iff]
  refine ⟨hZ.1, ?_⟩
  have hSimR :
      Machine.IsReplyBounded (compSim (maliciousGMWAuthSim n wIn wOut C) A)
        (WordInterface.net (gmwAuthIdealNetPort n wIn wOut)) (WordInterface.net ctl) :=
    Machine.IsReplyBounded.comp hA.2 (maliciousGMWAuthSim_isReplyBounded n wIn wOut C)
  exact ⟨Computational.ReplyCap.of_global Z Cset
      (Machine.IsReplyBounded.liftRight (iL := WordInterface.net (sfePartyPort n wIn wOut))
        hSimR),
    Computational.ReplyCap.of_global
      (absorbAdversary Cset (compSim (maliciousGMWAuthSim n wIn wOut C) A) Z) Cset
      (fsfe_circuitFunctionality_isReplyBounded n wIn wOut C).routeCorrupt⟩

/-- `ExecCap`-hardened `Computational.EmulatesOn` for `maliciousGMWAuthProtocol n wIn wOut C`. -/
theorem maliciousGMWAuth_emulatesOn_execCut (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (sfePartyPort n wIn wOut) ctl
      (maliciousGMWAuthExecCutSource n wIn wOut ctl)
      (maliciousGMWAuthExecCutTarget n wIn wOut C ctl)
      (maliciousGMWAuthProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  fun _ hA => ⟨compSim (maliciousGMWAuthSim n wIn wOut C) _,
    maliciousGMWAuth_execCut_witness n wIn wOut C ctl hA⟩

/-- Under `maliciousGMWAuthExecCutSource`, the untruncated ideal execution against `fsfe` is
realized by one uniform closed strict-PPT machine in `(1^κ, z)` via `Witness.isPPT_ideal_exec`. -/
theorem isPPT_ideal_exec_maliciousGMWAuth (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR}
    (hA : (maliciousGMWAuthExecCutSource n wIn wOut ctl).Eligible ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR}
    (hZ : (maliciousGMWAuthExecCutSource n wIn wOut ctl).Tests (sfePartyPort n wIn wOut) ctl
      A Cset Z) :
    IsPPT encBool (fun κ z => exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (compSim (maliciousGMWAuthSim n wIn wOut C) A) Cset Z κ z) :=
  (maliciousGMWAuth_execCut_witness n wIn wOut C ctl hA).isPPT_ideal_exec rfl
    (fun h => (Computational.Profile.tests_execCut_iff (sfePartyPort n wIn wOut) (sfeBackPort n)
      ctl (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol _ Cset Z).mp h |>.2)
    (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (fsfe_circuitFunctionality_toProtocol_isPPT n wIn wOut C) hZ

/-- Under `maliciousGMWAuthExecCutSource`, the untruncated real execution of
`maliciousGMWAuthProtocol` (equivalently `maliciousGMWAuthBoundedProtocol`) is realized by one
uniform closed strict-PPT machine in `(1^κ, z)`. -/
theorem isPPT_real_exec_maliciousGMWAuth (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR}
    (hA : (maliciousGMWAuthExecCutSource n wIn wOut ctl).Eligible ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR}
    (hZ : (maliciousGMWAuthExecCutSource n wIn wOut ctl).Tests (sfePartyPort n wIn wOut) ctl
      A Cset Z) :
    IsPPT encBool (fun κ z => exec (maliciousGMWAuthProtocol n wIn wOut C) A Cset Z κ z) := by
  have hBounded : IsPPT encBool (fun κ z =>
      exec (maliciousGMWAuthBoundedProtocol n wIn wOut C) A Cset Z κ z) :=
    isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
      (maliciousGMWAuthBoundedProtocol_isPPT n wIn wOut C) hA.1 hZ.1 Cset
      (Computational.ReplyCap.of_global Z Cset
        (Machine.IsReplyBounded.liftRight (iL := WordInterface.net (sfePartyPort n wIn wOut))
          hA.2))
      (Computational.ReplyCap.of_global _ Cset
        (maliciousGMWAuthBoundedProtocol_isReplyBounded n wIn wOut C).routeCorrupt)
  exact hBounded.congr fun κ z =>
    congrArg ProbComp.eval (exec_maliciousGMWAuthBounded_eq n wIn wOut C A Cset Z κ z)

end Cslib.Crypto.Protocols.UC

end
