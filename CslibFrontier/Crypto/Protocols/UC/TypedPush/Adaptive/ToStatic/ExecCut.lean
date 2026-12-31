/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStaticSeparation
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveToStaticExecCut
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.ToStatic
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveToStaticExecCut.Clamp
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveToStaticExecCut.Separations
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveToStaticExecCut.Sharpness
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.ToStatic.Separations
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-Capped Static-from-Adaptive Transfers, Separations, and Sharpness in `UC.TypedPush`

This module lifts the execution-capped computational static-from-adaptive theorems of
`CslibFrontier/Crypto/Protocols/UC/PPT/AdaptiveToStaticExecCut.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT/AdaptiveToStaticExecCut/Separations.lean`, and
`CslibFrontier/Crypto/Protocols/UC/PPT/AdaptiveToStaticExecCut/Sharpness.lean` into the
statically typed three-role push runtime `adaptiveTypedPushSystem`, pairing every
`UC.Computational.Close` transfer with closed strict-PPT output-distribution laws (`IsPPT encBool`)
and reusing `CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/StaticBridge.lean` for
unconditional all-fuel mode independence and static-bridge agreement.

## Model and scope

All results are original library infrastructure (no cited theorem) in the fixed-`n`,
single-session, snapshot adaptive-corruption model embedded as wrapper-only pull components
(`adaptiveEnvComp`, `adaptiveAdvComp`) inside `adaptiveTypedPushSystem`, not arbitrary native
push participants, not Canetti's PPT ITM UC model ([Canetti2020]), and not ordinary static
`UC.exec`. `IsPPT encBool` certificates describe the output distribution of the embedded push
execution when external query bounds meet `ucPullBridgeFuel`; they do not certify a PPT push
scheduler. The `2`-party `Unit`-view `.erasing` `= 1` separation uses shared protocol state
updated by `onCorrupt` rather than isolated per-party local states.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveTypedPushSampled`: auxiliary-averaged `Game` view
  of `adaptiveTypedPushSystem`, matching `UC.Computational.sampled`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveTypedPushSampled_eq_sampled`,
  `adaptiveTypedPushSampled_ofStatic_eq_ucTypedPushSampled`,
  `adaptiveTypedPushSampled_static_eq_adaptive_of_noCorrupt`,
  `isPPT_adaptiveTypedPush_of_eq`: sampled-game bridge, unconditional all-fuel `StaticBridge`
  sampled identities, and `IsPPT encBool` output-law transport.
* `Cslib.Crypto.Protocols.UC.TypedPush.sampled_advantage_adaptiveTypedPush_static_clampStatic_le`,
  `adaptiveTypedPush_static_clampStatic_of_adaptive_witness`,
  `adaptiveTypedPush_static_execCut_of_adaptive`,
  `adaptiveTypedPush_static_steadyExecCut_of_adaptive`,
  `adaptiveTypedPush_static_execCut_to_adversaryCap`,
  `adaptiveTypedPush_of_adaptiveBoundedEmulation_static`: factor-1 sampled advantage transfer and
  execution-capped `execCut` / `steadyExecCut` / `AdaptiveBoundedEmulation` lifts with closed
  `IsPPT encBool` output laws.
* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveTypedPush_execCut_sep_bool`,
  `adaptiveTypedPush_execCut_sep_unit`,
  `exists_adaptiveTypedPush_execCut_clampStatic_protocolCap_failure`: execution-capped `1 / 2`
  and `= 1` separations (the `= 1` witness refuting every unbounded simulator and every ideal fuel
  `fuel₂` at `9 ≤ fuel₁`) and exponential `2 ^ (κ + 1) + 2 ≤ L` `AdaptiveProtocolCap .static`
  sharpness under `clampStatic`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4.4 and 7.1: background
  context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Sampled games, `StaticBridge` identities, and `IsPPT` transport -/

section SampledAndPPT
variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}

/-- Auxiliary-averaged `Game` view of `adaptiveTypedPushSystem`. -/
noncomputable abbrev adaptiveTypedPushSampled (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ) (draw : UC.Computational.Sampler) (κ : ℕ) : Game :=
  UC.Computational.sampled
    (fun κ' aux => exec (adaptiveTypedPushSystem mode P A Z κ') aux (fuel κ' aux)) draw κ

/-- `adaptiveTypedPushSampled` matches `UC.Computational.sampled (UC.adaptiveExec ...)` on
auxiliary support meeting `ucPullBridgeFuel`. -/
theorem adaptiveTypedPushSampled_eq_sampled (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ) (draw : UC.Computational.Sampler) {κ tA : ℕ}
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) tA)
    (hsuff : ∀ aux ∈ (draw κ).eval.support,
      ∃ bZ, ProbOracleComp.IsQueryBounded (Z κ aux) bZ ∧ ucPullBridgeFuel bZ tA ≤ fuel κ aux) :
    adaptiveTypedPushSampled mode P A Z fuel draw κ =
      UC.Computational.sampled (UC.adaptiveExec mode P A Z) draw κ :=
  PMF.bind_congr_on_support _ _ _ fun aux haux => by
    obtain ⟨bZ, hZ, hfuel⟩ := hsuff aux haux
    exact eval_exec_adaptiveTypedPushSystem mode P A Z κ aux hZ hA hfuel

/-- Unconditional all-fuel equality between lifted static `adaptiveTypedPushSampled` and
`ucTypedPushSampled`. -/
theorem adaptiveTypedPushSampled_ofStatic_eq_ucTypedPushSampled (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : ℕ → Finset (Fin n))
    (Z : UC.Environment n In Out AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ) (draw : UC.Computational.Sampler) (κ : ℕ) :
    adaptiveTypedPushSampled mode P (UC.AdaptiveAdversary.ofStatic A C) Z.toAdaptive fuel draw κ =
      ucTypedPushSampled P.toStatic A (C κ) Z fuel draw κ :=
  PMF.bind_congr_on_support _ _ _ fun aux _ =>
    eval_exec_adaptiveTypedPushSystem_ofStatic mode P A C Z κ aux (fuel κ aux)

/-- Unconditional all-fuel mode independence for `adaptiveTypedPushSampled` under `NoNewCorrupt`. -/
theorem adaptiveTypedPushSampled_static_eq_adaptive_of_noCorrupt
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) (hno : A.NoNewCorrupt)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ) (draw : UC.Computational.Sampler) (κ : ℕ) :
    adaptiveTypedPushSampled .static P A Z fuel draw κ =
      adaptiveTypedPushSampled .adaptive P A Z fuel draw κ :=
  PMF.bind_congr_on_support _ _ _ fun aux _ =>
    eval_exec_adaptiveTypedPushSystem_static_eq_adaptive_of_noCorrupt P A hno Z κ aux (fuel κ aux)

/-- Transport `IsPPT encBool` from `UC.adaptiveExec` to `exec (adaptiveTypedPushSystem ...)`. -/
theorem isPPT_adaptiveTypedPush_of_eq (mode : UC.CorruptionMode)
    {P : UC.AdaptiveProtocol n In Out NetQ NetR View}
    {A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR}
    {Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR} {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hppt : IsPPT encBool (UC.adaptiveExec mode P A Z))
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ κ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => exec (adaptiveTypedPushSystem mode P A Z κ) z (fuel κ z)) :=
  hppt.congr fun κ z =>
    (eval_exec_adaptiveTypedPushSystem mode P A Z κ z (hZ κ z) (hA κ) (hfuel κ z)).symm

private theorem isExtQueryBounded_clampStatic' {κ tA : ℕ}
    {A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR}
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) tA) :
    ∀ q s, ProbOracleComp.IsQueryBounded (((A.clampStatic.machine κ).handle q).run s) tA :=
  fun q s => OracleComp.IsCostBounded.interpret (fun
    | .inl _ => OracleComp.IsCostBounded.query _
    | .inr (.corrupt i) => by
      dsimp only [OracleComp.sumHandler, Sum.elim_inr]; split_ifs
      exacts [.query _, (OracleComp.IsCostBounded.pure _ 0).mono (by simp)]
    | .inr (.party _ _) | .inr (.net _) => .query _) (hA q s)

private theorem isExtQueryBounded_statusPost' (C₀ : ℕ → Finset (Fin n)) (target : Bool)
    {Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR} {κ bZ : ℕ} {z : List Bool}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) :
    ProbOracleComp.IsQueryBounded (UC.statusPostEnv C₀ target Z κ z) (bZ + 1) :=
  hZ.bind (m := 1) fun _ => (OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0

private theorem isExtQueryBounded_statusProbe' (C₀ : ℕ → Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded
      (UC.statusProbeEnv (In := In) (Out := Out) (AdvQ := AdvQ) (AdvR := AdvR) C₀ κ z) 1 :=
  (OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0

private theorem close_adaptiveTypedPush_of_close {N₁ R₁ V₁ N₂ R₂ V₂ : Type}
    {m₁ m₂ : UC.CorruptionMode}
    {X : UC.AdaptiveProtocol n In Out N₁ R₁ V₁} {F : UC.AdaptiveProtocol n In Out N₂ R₂ V₂}
    {A : UC.AdaptiveAdversary n In Out N₁ R₁ V₁ AdvQ AdvR}
    {S : UC.AdaptiveAdversary n In Out N₂ R₂ V₂ AdvQ AdvR}
    {Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR}
    {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA tS : ℕ → ℕ}
    (hclose : UC.Computational.Close (UC.adaptiveExec m₁ X A Z) (UC.adaptiveExec m₂ F S Z))
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ κ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) (tA κ))
    (hS : ∀ κ q s, ProbOracleComp.IsQueryBounded (((S.machine κ).handle q).run s) (tS κ))
    (hf₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hf₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tS κ) ≤ fuel₂ κ z) :
    UC.Computational.Close
      (fun κ z => exec (adaptiveTypedPushSystem m₁ X A Z κ) z (fuel₁ κ z))
      (fun κ z => exec (adaptiveTypedPushSystem m₂ F S Z κ) z (fuel₂ κ z)) := by
  intro draw hdraw
  have h1 : ∀ κ, adaptiveTypedPushSampled m₁ X A Z fuel₁ draw κ =
      UC.Computational.sampled (UC.adaptiveExec m₁ X A Z) draw κ := fun κ =>
    adaptiveTypedPushSampled_eq_sampled m₁ X A Z fuel₁ draw (hA κ) fun aux _ =>
      ⟨bZ κ aux, hZ κ aux, hf₁ κ aux⟩
  have h2 : ∀ κ, adaptiveTypedPushSampled m₂ F S Z fuel₂ draw κ =
      UC.Computational.sampled (UC.adaptiveExec m₂ F S Z) draw κ := fun κ =>
    adaptiveTypedPushSampled_eq_sampled m₂ F S Z fuel₂ draw (hS κ) fun aux _ =>
      ⟨bZ κ aux, hZ κ aux, hf₂ κ aux⟩
  simpa only [h1, h2] using hclose draw hdraw
end SampledAndPPT

/-! ### Factor-1 sampled transfer and execution-capped `execCut` lifts -/

section ExecCutLifts

variable {n : ℕ} {I O N₁ R₁ V₁ N₂ R₂ V₂ Q R : Type}
  {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
  {realNet : WordPort N₁ R₁} {encV₁ : V₁ ↪ List Bool} {dV₁ : Decoder encV₁}
  {idealNet : WordPort N₂ R₂} {encV₂ : V₂ ↪ List Bool} {dV₂ : Decoder encV₂}
  {X : UC.AdaptiveProtocol n I O N₁ R₁ V₁} {F : UC.AdaptiveProtocol n I O N₂ R₂ V₂}
  {A : UC.AdaptiveAdversary n I O N₁ R₁ V₁ Q R} {S : UC.AdaptiveAdversary n I O N₂ R₂ V₂ Q R}

/-- Factor-1 concrete sampled static-from-adaptive distinguishing-advantage bound on
`adaptiveTypedPushSystem`, lifting `sampled_advantage_static_clampStatic_le` with separated
real/ideal fuels `fuel₁, fuel₂` (meeting `ucPullBridgeFuel (bZ κ z)`) and `fuel₁', fuel₂'`
(meeting `ucPullBridgeFuel (bZ κ z + 1)`). -/
theorem sampled_advantage_adaptiveTypedPush_static_clampStatic_le
    (X : UC.AdaptiveProtocol n I O N₁ R₁ V₁) (F : UC.AdaptiveProtocol n I O N₂ R₂ V₂)
    (A : UC.AdaptiveAdversary n I O N₁ R₁ V₁ Q R) (S : UC.AdaptiveAdversary n I O N₂ R₂ V₂ Q R)
    (Z : UC.AdaptiveEnvironment n I O Q R) (draw : UC.Computational.Sampler) (κ : ℕ)
    {bZ fuel₁ fuel₂ fuel₁' fuel₂' : ℕ → List Bool → ℕ} {tA tS : ℕ}
    (hZ : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) tA)
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S.machine κ).handle q).run s) tS)
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ κ z) tA ≤ fuel₁ κ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ κ z) tS ≤ fuel₂ κ z)
    (hfuel₁' : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ κ z + 1) tA ≤ fuel₁' κ z)
    (hfuel₂' : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ κ z + 1) tS ≤ fuel₂' κ z) :
    Game.advantage
        (adaptiveTypedPushSampled .static X A Z fuel₁ draw κ)
        (adaptiveTypedPushSampled .static F S.clampStatic Z fuel₂ draw κ) ≤
      max (max
        (Game.advantage
          (adaptiveTypedPushSampled .adaptive X A.clampStatic
            (UC.statusPostEnv A.initial true Z) fuel₁' draw κ)
          (adaptiveTypedPushSampled .adaptive F S
            (UC.statusPostEnv A.initial true Z) fuel₂' draw κ))
        (Game.advantage
          (adaptiveTypedPushSampled .adaptive X A.clampStatic
            (UC.statusPostEnv A.initial false Z) fuel₁' draw κ)
          (adaptiveTypedPushSampled .adaptive F S
            (UC.statusPostEnv A.initial false Z) fuel₂' draw κ)))
        (Game.advantage
          (adaptiveTypedPushSampled .adaptive X A.clampStatic
            (UC.statusProbeEnv A.initial) fuel₁' draw κ)
          (adaptiveTypedPushSampled .adaptive F S
            (UC.statusProbeEnv A.initial) fuel₂' draw κ)) := by
  have hAc := isExtQueryBounded_clampStatic' hA
  have hSc := isExtQueryBounded_clampStatic' hS
  rw [adaptiveTypedPushSampled_eq_sampled .static X A Z fuel₁ draw hA
      (fun z hz => ⟨bZ κ z, hZ z hz, hfuel₁ z hz⟩),
    adaptiveTypedPushSampled_eq_sampled .static F S.clampStatic Z fuel₂ draw hSc
      (fun z hz => ⟨bZ κ z, hZ z hz, hfuel₂ z hz⟩),
    adaptiveTypedPushSampled_eq_sampled .adaptive X A.clampStatic _ fuel₁' draw hAc
      (fun z hz => ⟨bZ κ z + 1, isExtQueryBounded_statusPost' _ true (hZ z hz), hfuel₁' z hz⟩),
    adaptiveTypedPushSampled_eq_sampled .adaptive F S _ fuel₂' draw hS
      (fun z hz => ⟨bZ κ z + 1, isExtQueryBounded_statusPost' _ true (hZ z hz), hfuel₂' z hz⟩),
    adaptiveTypedPushSampled_eq_sampled .adaptive X A.clampStatic _ fuel₁' draw hAc
      (fun z hz => ⟨bZ κ z + 1, isExtQueryBounded_statusPost' _ false (hZ z hz), hfuel₁' z hz⟩),
    adaptiveTypedPushSampled_eq_sampled .adaptive F S _ fuel₂' draw hS
      (fun z hz => ⟨bZ κ z + 1, isExtQueryBounded_statusPost' _ false (hZ z hz), hfuel₂' z hz⟩),
    adaptiveTypedPushSampled_eq_sampled .adaptive X A.clampStatic _ fuel₁' draw hAc
      (fun z hz => ⟨1, isExtQueryBounded_statusProbe' _ κ z,
        (ucPullBridgeFuel_mono (Nat.succ_le_succ (Nat.zero_le _)) le_rfl).trans (hfuel₁' z hz)⟩),
    adaptiveTypedPushSampled_eq_sampled .adaptive F S _ fuel₂' draw hS
      (fun z hz => ⟨1, isExtQueryBounded_statusProbe' _ κ z,
        (ucPullBridgeFuel_mono (Nat.succ_le_succ (Nat.zero_le _)) le_rfl).trans (hfuel₂' z hz)⟩)]
  exact UC.Computational.sampled_advantage_static_clampStatic_le X F A S Z draw κ

/-- Lift a matched `.adaptive` `execCut` witness for `(A.clampStatic, S)` to a matched `.static`
`execCut` witness for `(A, S.clampStatic)` together with `Close` and closed `IsPPT encBool` output
laws on `adaptiveTypedPushSystem` (for every ideal `mode : UC.CorruptionMode` via `StaticBridge`)
with separated real/ideal fuels. -/
theorem adaptiveTypedPush_static_clampStatic_of_adaptive_witness
    (mode : UC.CorruptionMode)
    (hrouting : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hX : X.IsPPT party realNet dV₁) (hF : F.IsPPT party idealNet dV₂)
    (hA : A.IsPPT (WordPort.adaptiveNet party realNet dV₁) control)
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (w : UC.Computational.AdaptiveWitness .adaptive party control
      (UC.Computational.AdaptiveProfile.execCut .adaptive party realNet dV₁ control X)
      (UC.Computational.AdaptiveProfile.execCut .adaptive party idealNet dV₂ control F)
      X F A.clampStatic S)
    (hcapF : ∀ Z,
      (UC.Computational.AdaptiveProfile.execCut .static party realNet dV₁ control X).Tests
        party control A Z →
      UC.Computational.AdaptiveProtocolCap .static party idealNet dV₂ F S.clampStatic Z)
    {Z : UC.AdaptiveEnvironment n I O Q R}
    (hz : (UC.Computational.AdaptiveProfile.execCut .static party realNet dV₁ control X).Tests
      party control A Z)
    {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA tS : ℕ → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAb : ∀ κ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) (tA κ))
    (hSb : ∀ κ q s, ProbOracleComp.IsQueryBounded (((S.machine κ).handle q).run s) (tS κ))
    (hf₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hf₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tS κ) ≤ fuel₂ κ z) :
    UC.Computational.AdaptiveWitness .static party control
      (UC.Computational.AdaptiveProfile.execCut .static party realNet dV₁ control X)
      (UC.Computational.AdaptiveProfile.execCut .static party idealNet dV₂ control F)
      X F A S.clampStatic ∧
    UC.Computational.Close
      (fun κ z => exec (adaptiveTypedPushSystem .static X A Z κ) z (fuel₁ κ z))
      (fun κ z => exec (adaptiveTypedPushSystem mode F S.clampStatic Z κ) z (fuel₂ κ z)) ∧
    IsPPT encBool (fun κ z => exec (adaptiveTypedPushSystem .static X A Z κ) z (fuel₁ κ z)) ∧
    IsPPT encBool (fun κ z =>
      exec (adaptiveTypedPushSystem mode F S.clampStatic Z κ) z (fuel₂ κ z)) := by
  have wSt := w.static_of_adaptive_of_protocolCap hAinit hcapF
  have hSc : ∀ κ q s,
      ProbOracleComp.IsQueryBounded (((S.clampStatic.machine κ).handle q).run s) (tS κ) :=
    fun κ => isExtQueryBounded_clampStatic' (hSb κ)
  have hEqMode : ∀ κ z,
      (exec (adaptiveTypedPushSystem mode F S.clampStatic Z κ) z (fuel₂ κ z)).eval =
      (exec (adaptiveTypedPushSystem .static F S.clampStatic Z κ) z (fuel₂ κ z)).eval := by
    intro κ z
    cases mode
    · rfl
    · exact (eval_exec_adaptiveTypedPushSystem_static_eq_adaptive_of_noCorrupt F S.clampStatic
        S.noNewCorrupt_clampStatic Z κ z (fuel₂ κ z)).symm
  have hRppt := isPPT_adaptiveTypedPush_of_eq .static
    (UC.Computational.isPPT_adaptiveExec_of_reachable .static hrouting hX hA hAinit hz.1 hz.2)
    hZ hAb hf₁
  have hIppt := (isPPT_adaptiveTypedPush_of_eq .static
    (wSt.isPPT_ideal_exec rfl id (fun ht => ht.2) hrouting hF hz) hZ hSc hf₂).congr
    (fun κ z => (hEqMode κ z).symm)
  have hCl : UC.Computational.Close
      (fun κ z => exec (adaptiveTypedPushSystem .static X A Z κ) z (fuel₁ κ z))
      (fun κ z => exec (adaptiveTypedPushSystem mode F S.clampStatic Z κ) z (fuel₂ κ z)) := by
    intro draw hdraw
    have he : ∀ κ, adaptiveTypedPushSampled mode F S.clampStatic Z fuel₂ draw κ =
        adaptiveTypedPushSampled .static F S.clampStatic Z fuel₂ draw κ :=
      fun κ => PMF.bind_congr_on_support _ _ _ fun z _ => hEqMode κ z
    simpa only [he] using
      close_adaptiveTypedPush_of_close (wSt.close Z hz) hZ hAb hSc hf₁ hf₂ draw hdraw
  exact ⟨wSt, hCl, hRppt, hIppt⟩

/-- Matched `execCut` `.adaptive`-to-`.static` transfer in `adaptiveTypedPushSystem` for `.erasing`,
`IsReachableReplyBounded` ideal protocols `F`. -/
theorem adaptiveTypedPush_static_execCut_of_adaptive
    (hFE : F.memory = .erasing)
    (hFR : F.IsReachableReplyBounded party idealNet encV₂)
    (h : UC.Computational.AdaptiveEmulatesOn .adaptive party control
      (UC.Computational.AdaptiveProfile.execCut .adaptive party realNet dV₁ control X)
      (UC.Computational.AdaptiveProfile.execCut .adaptive party idealNet dV₂ control F) X F) :
    UC.Computational.AdaptiveEmulatesOn .static party control
      (UC.Computational.AdaptiveProfile.execCut .static party realNet dV₁ control X)
      (UC.Computational.AdaptiveProfile.execCut .static party idealNet dV₂ control F) X F :=
  UC.Computational.adaptiveEmulatesOn_static_execCut_of_adaptive hFE hFR h

/-- Matched `steadyExecCut → execCut` `.adaptive`-to-`.static` transfer in
`UC.Computational.AdaptiveEmulatesOn` for `.erasing`, `IsReachableReplyBounded` ideal `F`. -/
theorem adaptiveTypedPush_static_steadyExecCut_of_adaptive
    (hFE : F.memory = .erasing)
    (hFR : F.IsReachableReplyBounded party idealNet encV₂)
    (h : UC.Computational.AdaptiveEmulatesOn .adaptive party control
      (UC.Computational.AdaptiveProfile.steadyExecCut .adaptive party realNet dV₁ control X)
      (UC.Computational.AdaptiveProfile.execCut .adaptive party idealNet dV₂ control F) X F) :
    UC.Computational.AdaptiveEmulatesOn .static party control
      (UC.Computational.AdaptiveProfile.steadyExecCut .static party realNet dV₁ control X)
      (UC.Computational.AdaptiveProfile.execCut .static party idealNet dV₂ control F) X F :=
  UC.Computational.adaptiveEmulatesOn_static_steadyExecCut_of_adaptive hFE hFR h

/-- Unconditional `.adaptive`-to-`.static` `execCut` transfer for arbitrary `X` and `F` (dropping
ideal-side `AdaptiveProtocolCap .static`), bundling `Close` and real `IsPPT encBool` on
`adaptiveTypedPushSystem .static` with separated real/ideal fuels. -/
theorem adaptiveTypedPush_static_execCut_to_adversaryCap
    (hrouting : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hX : X.IsPPT party realNet dV₁)
    (h : UC.Computational.AdaptiveEmulatesOn .adaptive party control
      (UC.Computational.AdaptiveProfile.execCut .adaptive party realNet dV₁ control X)
      (UC.Computational.AdaptiveProfile.execCut .adaptive party idealNet dV₂ control F) X F)
    (A : UC.AdaptiveAdversary n I O N₁ R₁ V₁ Q R)
    (hA : (UC.Computational.AdaptiveProfile.execCut .static party realNet dV₁ control X).Eligible
      control A) :
    ∃ S : UC.AdaptiveAdversary n I O N₂ R₂ V₂ Q R,
      UC.Computational.AdaptiveWitness .static party control
        (UC.Computational.AdaptiveProfile.execCut .static party realNet dV₁ control X)
        { (UC.Computational.AdaptiveProfile.all
            (WordPort.adaptiveNet party idealNet dV₂)).withAdversaryCap party control with
          adversary := fun S' =>
            ComputableInPolyTime S'.initial encUnary (encFinite (Finset (Fin n))) }
        X F A S ∧
      ∀ Z, (UC.Computational.AdaptiveProfile.execCut .static party realNet dV₁ control X).Tests
          party control A Z →
        ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA tS : ℕ → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) (tA κ)) →
          (∀ κ q s, ProbOracleComp.IsQueryBounded (((S.machine κ).handle q).run s) (tS κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tS κ) ≤ fuel₂ κ z) →
          UC.Computational.Close
            (fun κ z => exec (adaptiveTypedPushSystem .static X A Z κ) z (fuel₁ κ z))
            (fun κ z => exec (adaptiveTypedPushSystem .static F S Z κ) z (fuel₂ κ z)) ∧
          IsPPT encBool (fun κ z =>
            exec (adaptiveTypedPushSystem .static X A Z κ) z (fuel₁ κ z)) := by
  obtain ⟨S, w⟩ := UC.Computational.adaptiveEmulatesOn_static_execCut_to_adversaryCap h A hA
  exact ⟨S, w, fun Z hz _ _ _ _ _ hZ hAb hSb hf₁ hf₂ =>
    ⟨close_adaptiveTypedPush_of_close (w.close Z hz) hZ hAb hSb hf₁ hf₂,
      isPPT_adaptiveTypedPush_of_eq .static
        (UC.Computational.isPPT_adaptiveExec_of_reachable .static hrouting hX hA.1 hA.2 hz.1 hz.2)
        hZ hAb hf₁⟩⟩

/-- Lift `AdaptiveBoundedEmulation .adaptive` for `.erasing`, `IsReachableReplyBounded` ideal `F`
to `AdaptiveBoundedEmulation .static` together with `Close` and closed `IsPPT encBool` output laws
on both `adaptiveTypedPushSystem .static` endpoints (with separated real/ideal fuels). -/
theorem adaptiveTypedPush_of_adaptiveBoundedEmulation_static
    (hFE : F.memory = .erasing) (hFR : F.IsReachableReplyBounded party idealNet encV₂)
    (h : UC.Computational.AdaptiveBoundedEmulation .adaptive party control realNet dV₁
      idealNet dV₂ X F)
    (A : UC.AdaptiveAdversary n I O N₁ R₁ V₁ Q R)
    (hA : (UC.Computational.AdaptiveProfile.execCut .static party realNet dV₁ control X).Eligible
      control A) :
    UC.Computational.AdaptiveBoundedEmulation .static party control realNet dV₁ idealNet dV₂ X F ∧
    ∃ S : UC.AdaptiveAdversary n I O N₂ R₂ V₂ Q R,
      UC.Computational.AdaptiveWitness .static party control
        (UC.Computational.AdaptiveProfile.execCut .static party realNet dV₁ control X)
        (UC.Computational.AdaptiveProfile.execCut .static party idealNet dV₂ control F)
        X F A S ∧
      ∀ Z, (UC.Computational.AdaptiveProfile.execCut .static party realNet dV₁ control X).Tests
          party control A Z →
        ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA tS : ℕ → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) (tA κ)) →
          (∀ κ q s, ProbOracleComp.IsQueryBounded (((S.machine κ).handle q).run s) (tS κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tS κ) ≤ fuel₂ κ z) →
          UC.Computational.Close
            (fun κ z => exec (adaptiveTypedPushSystem .static X A Z κ) z (fuel₁ κ z))
            (fun κ z => exec (adaptiveTypedPushSystem .static F S Z κ) z (fuel₂ κ z)) ∧
          IsPPT encBool (fun κ z => exec (adaptiveTypedPushSystem .static X A Z κ) z (fuel₁ κ z)) ∧
          IsPPT encBool (fun κ z =>
            exec (adaptiveTypedPushSystem .static F S Z κ) z (fuel₂ κ z)) := by
  have hSt := h.static_of_adaptive hFE hFR
  obtain ⟨S, w, heff⟩ := hSt.exists_efficient_exec A hA
  exact ⟨hSt, S, w, fun Z hz _ _ _ _ _ hZ hAb hSb hf₁ hf₂ =>
    ⟨close_adaptiveTypedPush_of_close (w.close Z hz) hZ hAb hSb hf₁ hf₂,
      isPPT_adaptiveTypedPush_of_eq .static (heff Z hz).1 hZ hAb hf₁,
      isPPT_adaptiveTypedPush_of_eq .static (heff Z hz).2 hZ hSb hf₂⟩⟩

end ExecCutLifts

/-! ### Execution-capped separations and `clampStatic` protocol-cap sharpness in `UC.TypedPush` -/

section ExecCutSeparations

/-- Execution-capped `1`-party `Bool`-view `.erasing` separation lifted to `UC.TypedPush`:
matched `.static` `steadyExecCut` emulation holds over every control port, while
`adaptiveTypedPushSampled .adaptive` exhibits exact advantage `1 / 2` at real fuel
`ucPullBridgeFuel 3 1 ≤ fuel₁` and ideal fuel `ucPullBridgeFuel 3 tS ≤ fuel₂` (refuting
`steadyExecCut → all` and `AdaptiveBoundedEmulation .adaptive`). -/
theorem adaptiveTypedPush_execCut_sep_bool {Q R : Type} (ctrl : WordPort Q R) :
    let uP : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit
    let pP : WordPort (Fin 1 × Unit) (Option Unit) := WordPort.party uP
    let aNet := WordPort.adaptiveNet pP uP Decoder.bool
    UC.Computational.AdaptiveEmulatesOn .static pP ctrl
      (UC.Computational.AdaptiveProfile.steadyExecCut .static pP uP Decoder.bool ctrl
        UC.staticVsAdaptReal)
      (UC.Computational.AdaptiveProfile.execCut .static pP uP Decoder.bool ctrl
        UC.staticVsAdaptIdeal)
      UC.staticVsAdaptReal UC.staticVsAdaptIdeal ∧
    ¬ UC.Computational.AdaptiveEmulatesOn .adaptive pP aNet
      (UC.Computational.AdaptiveProfile.steadyExecCut .adaptive pP uP Decoder.bool aNet
        UC.staticVsAdaptReal)
      (UC.Computational.AdaptiveProfile.all aNet) UC.staticVsAdaptReal UC.staticVsAdaptIdeal ∧
    ∀ (S : UC.AdaptiveAdversary 1 Unit Unit Unit Unit Bool
          (UC.AdaptiveNetQ 1 Unit Unit) (UC.AdaptiveNetR Unit Unit Bool))
      (draw : UC.Computational.Sampler) (κ : ℕ) {tS fuel₁ fuel₂ : ℕ},
      (∀ q s, ProbOracleComp.IsQueryBounded (((S.machine κ).handle q).run s) tS) →
      ucPullBridgeFuel 3 1 ≤ fuel₁ → ucPullBridgeFuel 3 tS ≤ fuel₂ →
      Game.advantage
        (adaptiveTypedPushSampled .adaptive UC.staticVsAdaptReal
          (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.sepAdaptEnv
          (fun _ _ => fuel₁) draw κ)
        (adaptiveTypedPushSampled .adaptive UC.staticVsAdaptIdeal S UC.sepAdaptEnv
          (fun _ _ => fuel₂) draw κ) = 1 / 2 := by
  refine ⟨UC.Computational.adaptiveEmulatesOn_static_steadyExecCut_sep ctrl,
    UC.Computational.not_adaptiveEmulatesOn_adaptive_sep.1,
    fun S draw κ tS fuel₁ fuel₂ hS hf₁ hf₂ => ?_⟩
  have hZ : ∀ z, ProbOracleComp.IsQueryBounded (UC.sepAdaptEnv κ z) 3 := fun z => by
    simpa only [Polynomial.eval_C] using
      (UC.sepAdaptEnv_polyBounded κ z).of_le fun q => by cases q <;> simp
  have hD : ∀ q s, ProbOracleComp.IsQueryBounded
      ((((UC.adaptiveDummyAdversary (n := 1) (In := Unit) (Out := Unit) (View := Bool)
        (fun _ => ∅) Unit Unit).machine κ).handle q).run s) 1 :=
    fun _ _ => (OracleComp.isCostBounded_map_iff ..).mpr (.query _)
  rw [adaptiveTypedPushSampled_eq_sampled .adaptive UC.staticVsAdaptReal _ _ _ draw hD
      (fun z _ => ⟨3, hZ z, hf₁⟩),
    adaptiveTypedPushSampled_eq_sampled .adaptive UC.staticVsAdaptIdeal S _ _ draw hS
      (fun z _ => ⟨3, hZ z, hf₂⟩)]
  have hR : UC.Computational.sampled (UC.adaptiveExec .adaptive UC.staticVsAdaptReal
      (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.sepAdaptEnv) draw κ =
      PMF.pure true := by
    simp only [UC.Computational.sampled, UC.eval_adaptiveExec_sepAdapt_real, PMF.bind_const]
  have hI : (UC.Computational.sampled (UC.adaptiveExec .adaptive UC.staticVsAdaptIdeal S
      UC.sepAdaptEnv) draw κ) true = 1 / 2 := by
    simp only [UC.Computational.sampled, PMF.bind_apply,
      UC.eval_adaptiveExec_sepAdapt_ideal_eq_half]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, one_div]
  rw [hR, Game.advantage_pure_true_left, Game.failProbability_eq,
    (Game.succProbability_eq_iff_apply_true_eq (c := 1 / 2)).mpr (by rw [hI]; norm_num)]
  exact (eq_tsub_of_add_eq (add_halves (1 : ℝ≥0))).symm

private abbrev uPort2 : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit
private abbrev bPort2 : WordPort Unit Bool := WordPort.ofDecoder Decoder.unit Decoder.bool
private abbrev p2 : WordPort (Fin 2 × Unit) (Option Bool) := WordPort.party bPort2
private noncomputable abbrev aNet2 :
    WordPort (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit) :=
  WordPort.adaptiveNet p2 uPort2 Decoder.unit

-- Kept private to stay strictly additive without editing
-- `UC/PPT/AdaptiveToStaticExecCut/Separations.lean` (where these helpers are private).
private theorem adaptLeakReal_isPPT' : UC.adaptLeakReal.IsPPT p2 uPort2 Decoder.unit := by
  let dSt := Decoder.finite (Bool × Bool)
  let EIn := encHandlerCall (encPPTParam 0) (encFinite (Unit ⊕ Unit)) encBits
  let br : Unit ⊕ Unit → PPTParam 0 × ((Unit ⊕ Unit) × List Bool) × List Bool →
      List Bool × List Bool
    | .inl (), ⟨_, ⟨_, w⟩, stW⟩ =>
        let st := dSt.decode stW
        if (p2.queryDecoder.decode w).1 = 0 then
          (p2.reply none, encFinite (Bool × Bool) (true, st.2))
        else (p2.reply (some st.2), encFinite (Bool × Bool) st)
    | .inr (), ⟨_, _, stW⟩ => ([], encFinite (Bool × Bool) (dSt.decode stW))
  have hh : ComputableInPolyTime (fun ⟨p, ⟨ch, w⟩, st⟩ => br ch (p, (ch, w), st)) EIn
      (encProd encBits encBits) :=
    ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Unit ⊕ Unit))
      (tag := fun ⟨_, ⟨ch, _⟩, _⟩ => ch) (branch := br) (by realize_ppt [EIn, encHandlerCall]) fun
        | .inl () => by
          have := p2.queryDecoder.computableInPolyTime; realize_ppt [br, dSt, EIn, encHandlerCall]
        | .inr () => by realize_ppt [br, dSt, EIn, encHandlerCall]
  exact ⟨{
    machine := {
      codec := fun _ _ => WordCodec.ofDecoder dSt
      init := (ComputableInPolyTime.const (encFinite (Bool × Bool) (false, false))).isPPTOn.congr
        fun _ => rfl
      normalize := WordCodec.computable_normalize_ofDecoder dSt
      growth := fun _ _ => Nat.card (Bool × Bool), growth_poly := .const _
      handle := hh.isOraclePPTOn.of_eq fun ⟨_, ⟨ch, w⟩, st⟩ => by
        rcases ch with ⟨⟩ | ⟨⟩
        · dsimp only [wordHandle, UC.adaptLeakReal, StateT.run, br, WordInterface.protocol,
            WordInterface.sum, WordInterface.net, WordCodec.ofDecoder]
          split_ifs <;> simp [ProbOracleComp.lowerWith_pure]
        · rfl
      preserve := fun _ _ _ _ hx => by
        obtain ⟨⟨_, (s' : Bool × Bool)⟩, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
        exact (length_encFinite_lt s').le.trans (Nat.le_add_left _ _) }
    view_poly := .const (), viewBound := fun _ => 0, viewBound_poly := .const 0
    view_le := fun _ _ _ => le_rfl
    onCorrupt_poly := by
      change ComputableInPolyTime (fun x : UC.AdaptiveStateArg 2 =>
        let st := dSt.decode x.stateWord
        encFinite (Bool × Bool) (if x.party = 0 then (st.1, st.2 || st.1) else st)) _ encBits
      realize_ppt [dSt]
    corruptGrowth := fun _ => Nat.card (Bool × Bool), corruptGrowth_poly := .const _
    corrupt_le := fun _ _ (s : Bool × Bool) =>
      (length_encFinite_lt (α := Bool × Bool) _).le.trans (Nat.le_add_left _ _) }⟩

private theorem adaptLeakIdeal_isPPT' : UC.adaptLeakIdeal.IsPPT p2 uPort2 Decoder.unit := by
  let EIn := encHandlerCall (encPPTParam 0) (encFinite (Unit ⊕ Unit)) encBits
  let br : Unit ⊕ Unit → PPTParam 0 × ((Unit ⊕ Unit) × List Bool) × List Bool →
      List Bool × List Bool
    | .inl (), ⟨_, ⟨_, w⟩, _⟩ =>
        (if (p2.queryDecoder.decode w).1 = 0 then p2.reply none
         else p2.reply (some false), [])
    | .inr (), _ => ([], [])
  have hh : ComputableInPolyTime (fun ⟨p, ⟨ch, w⟩, st⟩ => br ch (p, (ch, w), st)) EIn
      (encProd encBits encBits) :=
    ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Unit ⊕ Unit))
      (tag := fun ⟨_, ⟨ch, _⟩, _⟩ => ch) (branch := br) (by realize_ppt [EIn, encHandlerCall]) fun
        | .inl () => by
          have := p2.queryDecoder.computableInPolyTime
          realize_ppt [br, EIn, encHandlerCall]
        | .inr () => by realize_ppt [br, EIn, encHandlerCall]
  exact ⟨{
    machine := {
      codec := fun _ _ => WordCodec.ofDecoder Decoder.unit
      init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => rfl
      normalize := WordCodec.computable_normalize_ofDecoder Decoder.unit
      growth := fun _ _ => 0, growth_poly := .const 0
      handle := hh.isOraclePPTOn.of_eq fun ⟨_, ⟨ch, w⟩, _⟩ => by
        rcases ch with ⟨⟩ | ⟨⟩
        · dsimp only [wordHandle, UC.adaptLeakIdeal, StateT.run, br, WordInterface.protocol,
            WordInterface.sum, WordInterface.net, WordCodec.ofDecoder]
          split_ifs <;> simp [ProbOracleComp.lowerWith_pure]
        · rfl
      preserve := fun _ _ _ _ hx => by
        obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
        exact le_rfl }
    view_poly := .const (), viewBound := fun _ => 0, viewBound_poly := .const 0
    view_le := fun _ _ _ => le_rfl, onCorrupt_poly := .const []
    corruptGrowth := fun _ => 0, corruptGrowth_poly := .const 0
    corrupt_le := fun _ _ _ => le_rfl }⟩

private theorem adaptLeak_reachable' (P : UC.AdaptiveProtocol 2 Unit Bool Unit Unit Unit) :
    P.IsReachableReplyBounded p2 uPort2 encUnit :=
  .of_isReplyBounded P.onCorrupt
    ⟨fun _ => (p2.reply none).length + (p2.reply (some false)).length +
        (p2.reply (some true)).length, .const _, fun _ q _ x _ => by
      rcases q with _ | _
      · dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net]
        rcases x.1 with _ | b
        · omega
        · cases b <;> omega
      · exact Nat.zero_le _⟩ (.const 0) fun _ _ _ => le_rfl

private theorem adaptLeakEnv_isPPT' : UC.adaptLeakEnv.IsPPT p2 aNet2 := by
  let iE := WordInterface.adaptiveExec p2 aNet2
  have hlast : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith iE e.replyBound
        (ProbOracleComp.query
          (spec := UC.adaptiveExecSpec 2 Unit Bool (UC.AdaptiveNetQ 2 Unit Unit)
            (UC.AdaptiveNetR Bool Unit Unit)) (.inl (.party 1 ())) >>=
          fun (out : Option Bool) => pure (out == some true)) := by
    refine ((iE.isOraclePPTOn_lowerWith_query (input := encEnvParam)
      (query := fun _ => .inl (.party 1 ())) (limit := EnvParam.replyBound)
      (.const (iE.channel (.inl (.party 1 ())))) (.const (iE.request (.inl (.party 1 ()))))
      (by fun_prop)).map (f := fun w => decide (w = p2.reply (some true))) (by realize_ppt)).of_eq
      fun e => ?_
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    congr 1
    funext (out : Option Bool)
    change pure (decide (p2.reply out = p2.reply (some true))) = pure (out == some true)
    rw [decide_eq_decide.mpr p2.reply.injective.eq_iff]
    rcases out with _ | b
    · rfl
    · cases b <;> rfl
  exact iE.isOraclePPTOn_lowerWith_queryIgnore (fun _ => .inl (.party 0 ()))
    (.const (iE.channel (.inl (.party 0 ())))) (.const (iE.request (.inl (.party 0 ()))))
    (by fun_prop) (iE.isOraclePPTOn_lowerWith_queryIgnore (fun _ => .inr (.corrupt 0))
      (.const (iE.channel (.inr (.corrupt 0)))) (.const (iE.request (.inr (.corrupt 0))))
      (by fun_prop) hlast)

/-- Execution-capped `2`-party `Unit`-view `.erasing` separation lifted to `UC.TypedPush`:
`AdaptiveBoundedEmulation .static` holds over every control port (and `0`-error static
`ucTypedPushGame` equality holds at every fuel), while `adaptiveTypedPushSampled .adaptive` has
exact advantage `1` against **every** unbounded simulator `S` and **every** ideal fuel `fuel₂`
once `9 ≤ fuel₁` (refuting `steadyExecCut → all` and `AdaptiveBoundedEmulation .adaptive`). -/
theorem adaptiveTypedPush_execCut_sep_unit :
    let uP : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit
    let bP : WordPort Unit Bool := WordPort.ofDecoder Decoder.unit Decoder.bool
    let pP : WordPort (Fin 2 × Unit) (Option Bool) := WordPort.party bP
    let aNet := WordPort.adaptiveNet pP uP Decoder.unit
    ∃ (P Q : UC.AdaptiveProtocol 2 Unit Bool Unit Unit Unit)
      (Z : UC.AdaptiveEnvironment 2 Unit Bool (UC.AdaptiveNetQ 2 Unit Unit)
        (UC.AdaptiveNetR Bool Unit Unit)),
      P.memory = .erasing ∧ Q.memory = .erasing ∧
      P.IsPPT pP uP Decoder.unit ∧ Q.IsPPT pP uP Decoder.unit ∧
      (∀ {AdvQ AdvR : Type} (ctrl : WordPort AdvQ AdvR),
        UC.Computational.AdaptiveBoundedEmulation .static pP ctrl uP Decoder.unit uP Decoder.unit
          P Q) ∧
      Z.IsPPT pP aNet ∧
      (∀ (S : UC.AdaptiveAdversary 2 Unit Bool Unit Unit Unit
            (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit))
        (draw : UC.Computational.Sampler) (κ : ℕ) {fuel₁ : ℕ} (fuel₂ : ℕ),
        9 ≤ fuel₁ →
        Game.advantage
          (adaptiveTypedPushSampled .adaptive P
            (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) Z (fun _ _ => fuel₁) draw κ)
          (adaptiveTypedPushSampled .adaptive Q S Z (fun _ _ => fuel₂) draw κ) = 1) ∧
      ¬ UC.Computational.AdaptiveEmulatesOn .adaptive pP aNet
          (UC.Computational.AdaptiveProfile.steadyExecCut .adaptive pP uP Decoder.unit aNet P)
          (UC.Computational.AdaptiveProfile.all aNet) P Q ∧
      ¬ UC.Computational.AdaptiveBoundedEmulation .adaptive pP aNet uP Decoder.unit uP Decoder.unit
          P Q := by
  have hadv : ∀ S draw κ {fuel₁ : ℕ} (fuel₂ : ℕ), 9 ≤ fuel₁ →
      Game.advantage
        (adaptiveTypedPushSampled .adaptive UC.adaptLeakReal
          (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.adaptLeakEnv
          (fun _ _ => fuel₁) draw κ)
        (adaptiveTypedPushSampled .adaptive UC.adaptLeakIdeal S UC.adaptLeakEnv
          (fun _ _ => fuel₂) draw κ) = 1 := by
    intro S draw κ fuel₁ fuel₂ hf₁
    have hR : adaptiveTypedPushSampled .adaptive UC.adaptLeakReal
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.adaptLeakEnv
        (fun _ _ => fuel₁) draw κ = PMF.pure true := by
      simp only [adaptiveTypedPushSampled, UC.Computational.sampled, eval_exec,
        eval_run_adaptiveTypedPushSystem_adaptLeak_real, ite_eq_left hf₁, PMF.pure_map,
        PMF.bind_const]
      rfl
    have hI : adaptiveTypedPushSampled .adaptive UC.adaptLeakIdeal S UC.adaptLeakEnv
        (fun _ _ => fuel₂) draw κ = PMF.pure false := by
      simp only [adaptiveTypedPushSampled, UC.Computational.sampled,
        eval_exec_adaptiveTypedPushSystem_adaptLeak_ideal, PMF.bind_const]
    rw [hR, hI, Game.advantage_pure_true_left, Game.failProbability_eq,
      Game.succProbability_pure_false, tsub_zero]
  have hnot : ¬ UC.Computational.AdaptiveEmulatesOn .adaptive p2 aNet2
      (UC.Computational.AdaptiveProfile.steadyExecCut .adaptive p2 uPort2 Decoder.unit aNet2
        UC.adaptLeakReal)
      (UC.Computational.AdaptiveProfile.all aNet2) UC.adaptLeakReal UC.adaptLeakIdeal :=
      fun hem => by
    let D := UC.adaptiveDummyAdversary (n := 2) (In := Unit) (Out := Bool) (View := Unit)
      (fun _ => ∅) Unit Unit
    obtain ⟨S, w⟩ := hem D ⟨Machine.isPPTFamily_id _, .const ∅,
      UC.steadyAdversaryAdmissible_dummy 0 _⟩
    have hcl := w.close UC.adaptLeakEnv
      ⟨adaptLeakEnv_isPPT', UC.Computational.adaptiveAdversaryCap_dummy p2 aNet2 _ UC.adaptLeakEnv,
        (adaptLeak_reachable' UC.adaptLeakReal).replyCapOn_router Decoder.unit rfl .adaptive _ _⟩
      _ (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    refine not_negligible_const one_ne_zero
      ((congrArg Negligible (funext fun κ => ?_)).mpr hcl)
    simpa only [D, UC.Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
      UC.adaptiveAdvantage] using (UC.adaptiveAdvantage_adaptLeak_eq_one S κ []).symm
  refine ⟨UC.adaptLeakReal, UC.adaptLeakIdeal, UC.adaptLeakEnv, rfl, rfl,
    adaptLeakReal_isPPT', adaptLeakIdeal_isPPT', fun ctrl =>
      ⟨WordPort.computable_partyIndex bPort2, adaptLeakReal_isPPT', adaptLeakIdeal_isPPT',
        fun A hA => ⟨A, hA, fun Z ⟨hZ', hcapA, _⟩ =>
          ⟨hZ', hcapA,
            (adaptLeak_reachable' UC.adaptLeakIdeal).replyCapOn_router Decoder.unit rfl .static
              _ _⟩,
          fun Z _ => UC.Computational.Close.of_eval_eq fun κ z =>
            congrArg ProbComp.eval (UC.adaptiveExec_static_adaptLeak_eq A Z κ z)⟩⟩,
    adaptLeakEnv_isPPT', hadv, hnot, fun hb => hnot (hb.emulates.mono
      (fun _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩)
      (fun _ h => ⟨h.1, trivial⟩) (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => ⟨h.1, trivial⟩))⟩

/-- Exponential `clampStatic` protocol-cap sharpness paired with `adaptiveTypedPushSystem`
execution equality at `ucPullBridgeFuel 1 1 = 5 ≤ fuel`. -/
theorem exists_adaptiveTypedPush_execCut_clampStatic_protocolCap_failure :
    let uPort : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit
    let bitsP : WordPort (List Bool) (List Bool) := WordPort.ofDecoder Decoder.bits Decoder.bits
    let pP : WordPort (Fin 1 × Unit) (Option Unit) := WordPort.party uPort
    let aNet := WordPort.adaptiveNet pP bitsP Decoder.unit
    let D : UC.AdaptiveAdversary 1 Unit Unit (List Bool) (List Bool) Unit
        (UC.AdaptiveNetQ 1 Unit (List Bool)) (UC.AdaptiveNetR Unit (List Bool) Unit) :=
      UC.adaptiveDummyAdversary (fun _ => ∅) (List Bool) (List Bool)
    ∃ (P : UC.AdaptiveProtocol 1 Unit Unit (List Bool) (List Bool) Unit)
      (S : UC.AdaptiveAdversary 1 Unit Unit (List Bool) (List Bool) Unit
        (UC.AdaptiveNetQ 1 Unit (List Bool)) (UC.AdaptiveNetR Unit (List Bool) Unit))
      (Z₁ : UC.AdaptiveEnvironment 1 Unit Unit
        (UC.AdaptiveNetQ 1 Unit (List Bool)) (UC.AdaptiveNetR Unit (List Bool) Unit)),
      P.memory = .erasing ∧ P.IsPPT pP bitsP Decoder.unit ∧
      (UC.Computational.AdaptiveProfile.execCut .static pP bitsP Decoder.unit aNet P).Tests
        pP aNet D Z₁ ∧
      UC.Computational.AdaptiveWitness .adaptive pP aNet
        (UC.Computational.AdaptiveProfile.execCut .adaptive pP bitsP Decoder.unit aNet P)
        (UC.Computational.AdaptiveProfile.execCut .adaptive pP bitsP Decoder.unit aNet P)
        P P D.clampStatic S ∧
      ¬ UC.Computational.AdaptiveProtocolCap .static pP bitsP Decoder.unit P S.clampStatic Z₁ ∧
      ¬ (UC.Computational.AdaptiveProfile.execCut .static pP bitsP Decoder.unit aNet P).Tests
          pP aNet S.clampStatic Z₁ ∧
      (∀ κ z {bZ fuel : ℕ},
        ProbOracleComp.IsQueryBounded (Z₁ κ z) bZ → ucPullBridgeFuel bZ 1 ≤ fuel →
        (exec (adaptiveTypedPushSystem .static P D Z₁ κ) z fuel).eval =
          (UC.adaptiveExec .static P D Z₁ κ z).eval) := by
  obtain ⟨P, S, Z₁, hmem, hPppt, hT, hW, hnotCap, hnotT⟩ :=
    UC.Computational.exists_adaptive_execCut_clampStatic_protocolCap_failure
  refine ⟨P, S, Z₁, hmem, hPppt, hT, hW, hnotCap, hnotT, fun κ z bZ fuel hZ hf => ?_⟩
  exact eval_exec_adaptiveTypedPushSystem .static P
    (UC.adaptiveDummyAdversary (fun _ => ∅) (List Bool) (List Bool)) Z₁ κ z hZ
    (fun _ _ => (OracleComp.isCostBounded_map_iff ..).mpr (.query _)) hf

end ExecCutSeparations

/-! ### Closed non-vacuous witnesses -/

private example :
    let D := UC.adaptiveDummyAdversary (n := 2) (In := Unit) (Out := Bool) (View := Unit)
      (fun _ => ∅) Unit Unit
    IsPPT encBool (fun κ z =>
      exec (adaptiveTypedPushSystem .static UC.adaptLeakIdeal D UC.adaptLeakEnv κ) z 13) ∧
    IsPPT encBool (fun κ z =>
      exec (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal D.clampStatic.clampStatic
        UC.adaptLeakEnv κ) z 13) ∧
    UC.Computational.Close
      (fun κ z => exec (adaptiveTypedPushSystem .static UC.adaptLeakIdeal D UC.adaptLeakEnv κ) z 13)
      (fun κ z => exec (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal
        D.clampStatic.clampStatic UC.adaptLeakEnv κ) z 13) := by
  intro D
  have hD : ∀ κ q s, ProbOracleComp.IsQueryBounded (((D.machine κ).handle q).run s) 1 :=
    fun _ _ _ => (OracleComp.isCostBounded_map_iff ..).mpr (.query _)
  have hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (UC.adaptLeakEnv κ z) 3 := fun _ _ =>
    (OracleComp.IsCostBounded.query _).bind (m := 2) fun _ =>
      (OracleComp.IsCostBounded.query _).bind (m := 1) fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
  have hT : (UC.Computational.AdaptiveProfile.execCut .static p2 uPort2 Decoder.unit aNet2
      UC.adaptLeakIdeal).Tests p2 aNet2 D UC.adaptLeakEnv :=
    ⟨adaptLeakEnv_isPPT', UC.Computational.adaptiveAdversaryCap_dummy p2 aNet2 _ UC.adaptLeakEnv,
      (adaptLeak_reachable' UC.adaptLeakIdeal).replyCapOn_router Decoder.unit rfl .static _ _⟩
  have hDp : D.IsPPT aNet2 aNet2 := Machine.isPPTFamily_id _
  have w : UC.Computational.AdaptiveWitness .adaptive p2 aNet2
      (UC.Computational.AdaptiveProfile.execCut .adaptive p2 uPort2 Decoder.unit aNet2
        UC.adaptLeakIdeal)
      (UC.Computational.AdaptiveProfile.execCut .adaptive p2 uPort2 Decoder.unit aNet2
        UC.adaptLeakIdeal)
      UC.adaptLeakIdeal UC.adaptLeakIdeal D.clampStatic D.clampStatic :=
    ⟨⟨UC.AdaptiveAdversary.IsPPT.clampStatic hDp (.const ∅), .const ∅⟩, fun _ h => h,
      fun _ _ => UC.Computational.Close.of_eval_eq fun _ _ => rfl⟩
  obtain ⟨_, hCl, hRppt, hIppt⟩ := adaptiveTypedPush_static_clampStatic_of_adaptive_witness
    .adaptive (WordPort.computable_partyIndex bPort2) adaptLeakIdeal_isPPT' adaptLeakIdeal_isPPT'
    hDp (.const ∅) w
    (fun _ _ => (adaptLeak_reachable' UC.adaptLeakIdeal).replyCapOn_router Decoder.unit rfl
      .static _ _)
    hT hZ hD (fun κ => isExtQueryBounded_clampStatic' (hD κ))
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  exact ⟨hRppt, hIppt, hCl⟩

end Cslib.Crypto.Protocols.UC.TypedPush
