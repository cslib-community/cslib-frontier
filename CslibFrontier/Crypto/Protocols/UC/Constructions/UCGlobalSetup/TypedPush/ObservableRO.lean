/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ObservableROConcrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ObservableROExecCutSeparation
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.GlobalSetupBridge
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.TypedPush.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.TypedPush.PartyOnly
import CslibFrontier.Probability.PMF.Bind

/-!
# Typed-Push (`UC.TypedPush`) Lift of `ObservableRO`

Original library infrastructure (no cited theorem, no hardness assumption) lifting `UC.ObservableRO`
into `ucTypedPushSystem` and `ucGTypedPushSystem`. Quantifies strictly over embedded pull-model
wrappers, not arbitrary native push components; adversary-free separations require no query bound on
`A` or `S`, and the replay separation (`advantage_obsROReplay_typedPush_ge`,
`not_obsROReplay_typedPush_indistinguishableWithin`) holds for every embedded simulator `S` with no
query bound and every ideal fuel `fuel₂` (real fuel `≥ 7`). No equivalence with ITM UC [Canetti2020]
or GUC [CanettiDPW2007] is claimed.

## Main results

* `obsROReaderProto_isExtQueryBounded_iff`, `obsROCheckObserveProto_isExtQueryBounded_iff`: exact
  per-activation external-query bounds (`1` and `2`).
* `obsROTranscriptProto_typedPush_indistinguishableWithin`,
  `obsROTranscriptProto_typedPush_execCut_runtime`, `obsROTranscriptProto_typedPush_execCut`,
  `isPPT_exec_obsROTranscriptProto_typedPush`, `isPPT_exec_obsROTranscriptFunc_typedPush`: plain-UC
  transcript realization and strict-PPT laws.
* `localObsROLogProto_typedPush_advantage_eq_one`, `advantage_obsROReplay_typedPush_ge`,
  `not_obsROReplay_typedPush_indistinguishableWithin`: plain-UC logging and replay separations.
* `obsRO_typedPush_hashOnly_eq_progResource`, `obsRO_typedPush_policy_eq_of_auth`,
  `obsROCheckObserve_typedPush_eq_reader`, `obsROCheckObserve_typedPush_compose`,
  `obsRO_typedPush_checkObserve_unauth_advantage_eq_one`,
  `obsRO_typedPush_crossSession_selfLog_within_one_eq_zero`,
  `obsRO_typedPush_selfLog_false_advantage_eq_one`,
  `obsRO_typedPush_selfLog_nonFunc_oneQuery_advantage_eq_one`: global `obsResource` invariance,
  composition, and `1`-vs-`2` separations.
* `localObsRO_typedPush_fuel_sharpness`, `obsROCheckObserve_typedPush_probe_fuel_sharpness`: exact
  fuel-timeout sharpness witnesses.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2.
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007] (ePrint 2006/432).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.ObservableRO
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open scoped ENNReal NNReal

local notation "Pos" => Position
local notation:max "ORep " S:max X:max V:max => ObsReply S (fun _ : X => V)
local notation:max "OSt " S:max n:max X:max V:max =>
  Stamped (Position S n) (ObsReply S (fun _ : X => V))
local notation:max "OSt1 " S:max X:max V:max =>
  Stamped (Position S 1) (ObsReply S (fun _ : X => V))
local notation:max "OPol " S:max n:max => Caller (Position S n) → S → Bool
local notation:max "TAdv " n:max X:max V:max => UC.ExecAdversary n X V Unit (List (X × V))
local notation:max "ORes " n:max S:max X:max V:max => obsResource n S (fun _ : X => V)

/-! ### Per-activation call budgets -/

section ObsBudgets

variable {n : ℕ} {Sid X Val : Type}

private theorem obsROReaderProto_isBounded (t : Sid) (D : Set (Pos Sid n))
    (ht : ∀ i : Fin n, (⟨t, some i⟩ : Pos Sid n) ∈ D) (κ : ℕ) (C : Finset (Fin n)) :
    (obsROReaderProto X Val t D ht κ C).IsBounded 1 :=
  ⟨.pure _ 1, fun
    | .inl _, _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
    | .inr _, _ => .pure _ 1⟩

private theorem obsROCheckObserveProto_isBounded (t : Sid) (D : Set (Pos Sid n))
    (hf : (⟨t, none⟩ : Pos Sid n) ∈ D) (hp : ∀ i : Fin n, (⟨t, some i⟩ : Pos Sid n) ∈ D)
    (κ : ℕ) (C : Finset (Fin n)) :
    (obsROCheckObserveProto X Val t D hf hp κ C).IsBounded 2 :=
  ⟨.pure _ 2, fun
    | .inl _, _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
    | .inr _, _ => .pure _ 2⟩

private theorem obsROUnauthObserveProto_isBounded (t : Sid) (D : Set (Pos Sid 1))
    (hp : (⟨t, some 0⟩ : Pos Sid 1) ∈ D) (κ : ℕ) (C : Finset (Fin 1)) :
    (obsROUnauthObserveProto X Val t D hp κ C).IsBounded 2 :=
  ⟨.pure _ 2, fun
    | .inl _, _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
    | .inr _, _ => .pure _ 2⟩

private theorem obsROSelfLogProbeProto_isBounded (t : Sid) (D : Set (Pos Sid 1))
    (hf : (⟨t, none⟩ : Pos Sid 1) ∈ D) (hp : (⟨t, some 0⟩ : Pos Sid 1) ∈ D)
    (κ : ℕ) (C : Finset (Fin 1)) :
    (obsROSelfLogProbeProto X Val t D hf hp κ C).IsBounded 2 :=
  ⟨.pure _ 2, fun
    | .inl _, _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
    | .inr _, _ => .pure _ 2⟩

private theorem obsROFalseProto_isBounded (D : Set (Pos Sid 1)) (κ : ℕ) (C : Finset (Fin 1)) :
    (obsROFalseProto X Val D κ C).IsBounded 0 :=
  ⟨.pure _ 0, fun | .inl _, _ => .pure _ 0 | .inr _, _ => .pure _ 0⟩

/-- Exact external-query characterization of `obsROReaderProto` (`0 < n`, `Nonempty X`). -/
theorem obsROReaderProto_isExtQueryBounded_iff [Nonempty X] (hn : 0 < n) (t : Sid)
    (D : Set (Pos Sid n)) (hp : ∀ i : Fin n, (⟨t, some i⟩ : Pos Sid n) ∈ D)
    (κ : ℕ) (C : Finset (Fin n)) (q : ℕ) :
    (obsROReaderProto X Val t D hp κ C).IsExtQueryBounded q ↔ 1 ≤ q :=
  ⟨fun h =>
      (OracleComp.IsCostBounded.liftBind_iff.mp (h (.inl (⟨0, hn⟩, Classical.arbitrary X)) ())).1,
    (obsROReaderProto_isBounded t D hp κ C).isExtQueryBounded.mono⟩

/-- Exact external-query characterization of `obsROCheckObserveProto` (`0 < n`, `Nonempty X`,
`Nonempty Val`). -/
theorem obsROCheckObserveProto_isExtQueryBounded_iff [Nonempty X] [Nonempty Val] (hn : 0 < n)
    (t : Sid) (D : Set (Pos Sid n)) (hf : (⟨t, none⟩ : Pos Sid n) ∈ D)
    (hp : ∀ i : Fin n, (⟨t, some i⟩ : Pos Sid n) ∈ D) (κ : ℕ) (C : Finset (Fin n)) (q : ℕ) :
    (obsROCheckObserveProto X Val t D hf hp κ C).IsExtQueryBounded q ↔ 2 ≤ q :=
  ⟨fun h => by
      obtain ⟨h1, hk1⟩ := OracleComp.IsCostBounded.liftBind_iff.mp
        (h (.inl (⟨0, hn⟩, Classical.arbitrary X)) ())
      obtain ⟨h2, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (hk1 (Classical.arbitrary Val))
      simp only [Sum.elim_inr] at h1 h2
      omega,
    (obsROCheckObserveProto_isBounded t D hf hp κ C).isExtQueryBounded.mono⟩

end ObsBudgets

/-! ### Plain-UC `obsROTranscriptProto` realization, `Profile.execCut`, and separations -/

section ObsPlainUC

variable {n : ℕ} {X Val : Type} [DecidableEq X] [Fintype Val] [Nonempty Val]

/-- Zero-error embedded typed-push realization of `obsROTranscriptFunc`. -/
theorem obsROTranscriptProto_typedPush_indistinguishableWithin (shouldLog : OPol Unit n)
    {Q R : Type} (A : TAdv n X Val Q R) {Resource : Type*}
    (Within : ℕ → Resource → UCTest n X Val Q R → Prop) {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r t, Within κ r t → ∃ bZ tA,
      ProbOracleComp.IsQueryBounded (t.env κ t.aux) bZ ∧
        (A κ t.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ t.aux ∧ ucPullBridgeFuel bZ tA ≤ fuel₂ κ t.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame (obsROTranscriptProto n X Val shouldLog) A fuel₁)
      (ucTypedPushGame (obsROTranscriptFunc n X Val fun i =>
        shouldLog (.component ⟨(), some i⟩) ()).toProtocol A fuel₂) Within 0 :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ _ t _ => by
      dsimp only [ucGame]
      rw [eval_exec_obsROTranscriptProto, Game.advantage_self]
      exact le_rfl)
    (fun κ r t hw => match hsuff κ r t hw with | ⟨b, a, hZ, hA, hf₁, _⟩ => ⟨b, a, hZ, hA, hf₁⟩)
    (fun κ r t hw => match hsuff κ r t hw with | ⟨b, a, hZ, hA, _, hf₂⟩ => ⟨b, a, hZ, hA, hf₂⟩)

variable [NeZero n] {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}
  (decX : Turing.MultiTapeTM.Decoder encX) (decVal : Turing.MultiTapeTM.Decoder encVal)

local notation "samp" => UC.Computational.sampled

/-- Zero-error `RuntimeBudget` `Profile.execCut` lift of `obsROTranscriptProto`. -/
theorem obsROTranscriptProto_typedPush_execCut_runtime (shouldLog : OPol Unit n) {Q R : Type}
    (control : UC.WordPort Q R) (minCap : ℕ → ℕ) {A : TAdv n X Val Q R}
    (hA : (obsROExecCutSource decX decVal shouldLog control).Eligible control A) (κ : ℕ)
    (b : UC.Computational.RuntimeBudget) (C : Finset (Fin n)) (Z : UC.Environment n X Val Q R)
    (draw : UC.Computational.Sampler)
    (htest : (UC.Computational.ConcreteProfile.ofRuntime (obsROPartyPort n decX decVal) control
      (obsROExecCutSource decX decVal shouldLog control) minCap).tester κ b A C Z draw)
    {tA : ℕ} {bZ : List Bool → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hAb : (A κ C).IsExtQueryBounded tA)
    (hZb : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hf₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z)
    (hf₂ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₂ κ z) :
    let logged i := shouldLog (.component ⟨(), some i⟩) ()
    (obsROExecCutTarget decX decVal logged control).Eligible control A ∧
      (UC.Computational.ConcreteProfile.ofRuntime (obsROPartyPort n decX decVal) control
        (obsROExecCutTarget decX decVal logged control) minCap).tester κ b A C Z draw ∧
      Game.advantage
        (samp (fun κ' z => exec (ucTypedPushSystem
          (obsROTranscriptProto n X Val shouldLog) A C Z κ') z (fuel₁ κ' z)) draw κ)
        (samp (fun κ' z => exec (ucTypedPushSystem
          (obsROTranscriptFunc n X Val logged).toProtocol A C Z κ') z (fuel₂ κ' z)) draw κ) = 0 :=
  by
  rcases htest with ⟨⟨ht1, ht2⟩, ht3⟩
  refine ⟨hA, ⟨⟨ht1, (protocolCap_obsROTranscriptProto_iff ..).mp ht2⟩, ht3⟩, ?_⟩
  have h1 := ucTypedPushSampled_eq_sampled (obsROTranscriptProto n X Val shouldLog) A C Z fuel₁ draw
    hAb fun z hz => ⟨bZ z, hZb z hz, hf₁ z hz⟩
  have h2 := ucTypedPushSampled_eq_sampled (obsROTranscriptFunc n X Val fun i =>
    shouldLog (.component ⟨(), some i⟩) ()).toProtocol A C Z fuel₂ draw hAb
    fun z hz => ⟨bZ z, hZb z hz, hf₂ z hz⟩
  have heq : samp (UC.exec (obsROTranscriptProto n X Val shouldLog) A C Z) draw κ =
      samp (UC.exec (obsROTranscriptFunc n X Val fun i =>
        shouldLog (.component ⟨(), some i⟩) ()).toProtocol A C Z) draw κ :=
    PMF.bind_congr_on_support _ _ _ fun z _ => eval_exec_obsROTranscriptProto shouldLog A C Z κ z
  exact (congrArg₂ Game.advantage (h1.trans heq) h2).trans (Game.advantage_self _)

/-- Asymptotic `Profile.execCut` lift of `obsROTranscriptProto_execCut_emulatesOn`. -/
theorem obsROTranscriptProto_typedPush_execCut (shouldLog : OPol Unit n) {Q R : Type}
    (control : UC.WordPort Q R) {A : TAdv n X Val Q R}
    (hA : (obsROExecCutSource decX decVal shouldLog control).Eligible control A) :
    let logged i := shouldLog (.component ⟨(), some i⟩) ()
    (obsROExecCutTarget decX decVal logged control).Eligible control A ∧
      ∀ C Z, (obsROExecCutSource decX decVal shouldLog control).Tests
          (obsROPartyPort n decX decVal) control A C Z →
        (obsROExecCutTarget decX decVal logged control).Tests
            (obsROPartyPort n decX decVal) control A C Z ∧
          ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
            (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₂ κ z) →
            UC.Computational.Close
              (fun κ z => exec (ucTypedPushSystem (obsROTranscriptProto n X Val shouldLog) A C Z κ)
                z (fuel₁ κ z))
              (fun κ z => exec (ucTypedPushSystem
                (obsROTranscriptFunc n X Val logged).toProtocol A C Z κ) z (fuel₂ κ z)) :=
  ⟨hA, fun C Z ⟨hZ1, hZ2, hZ3⟩ =>
    ⟨⟨hZ1, hZ2, (protocolCap_obsROTranscriptProto_iff ..).mp hZ3⟩,
      fun hZb hAb hf₁ hf₂ => typedPush_of_close_two_fuel
        (UC.Computational.Close.of_eval_eq (eval_exec_obsROTranscriptProto shouldLog A C Z))
        hZb hAb hAb hf₁ hf₂⟩⟩

/-- Closed strict-PPT (`IsPPT encBool`) law for the fueled real `obsROTranscriptProto` run. -/
theorem isPPT_exec_obsROTranscriptProto_typedPush (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    {shouldLog : OPol Unit n} {Q R : Type} {control : UC.WordPort Q R} {A : TAdv n X Val Q R}
    (hA : (obsROExecCutSource decX decVal shouldLog control).Eligible control A)
    {C : Finset (Fin n)} {Z : UC.Environment n X Val Q R}
    (hZ : (obsROExecCutSource decX decVal shouldLog control).Tests (obsROPartyPort n decX decVal)
      control A C Z) {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAb : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT Turing.MultiTapeTM.encBool fun κ z =>
      exec (ucTypedPushSystem (obsROTranscriptProto n X Val shouldLog) A C Z κ) z (fuel κ z) :=
  isPPT_typedPush_of_eq (isPPT_exec_obsROTranscriptProto decX decVal hdyad hA hZ) hZb hAb hfuel

/-- Closed strict-PPT (`IsPPT encBool`) law for the fueled ideal `obsROTranscriptFunc` run. -/
theorem isPPT_exec_obsROTranscriptFunc_typedPush (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    {logged : Fin n → Bool} {Q R : Type} {control : UC.WordPort Q R} {S : TAdv n X Val Q R}
    (hS : (obsROExecCutTarget decX decVal logged control).Eligible control S)
    {C : Finset (Fin n)} {Z : UC.Environment n X Val Q R}
    (hZ : (obsROExecCutTarget decX decVal logged control).Tests (obsROPartyPort n decX decVal)
      control S C Z) {bZ fuel : ℕ → List Bool → ℕ} {tS : ℕ → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hSb : ∀ κ, (S κ C).IsExtQueryBounded (tS κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tS κ) ≤ fuel κ z) :
    IsPPT Turing.MultiTapeTM.encBool fun κ z =>
      exec (ucTypedPushSystem (obsROTranscriptFunc n X Val logged).toProtocol S C Z κ) z
        (fuel κ z) :=
  isPPT_typedPush_of_eq (isPPT_exec_obsROTranscriptFunc decX decVal hdyad hS hZ) hZb hSb hfuel

end ObsPlainUC

private theorem localObsROProbeEnv_partyOnly {X Q R : Type} (x₀ : X) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.QueriesSatisfy (fun q => q.isLeft)
      (localObsROProbeEnv X (AdvQ := Q) (AdvR := R) x₀ κ z) :=
  OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query rfl) fun _ => .pure _

private theorem obsROReplayEnv_isExtQueryBounded {n : ℕ} {X Val : Type} [DecidableEq Val]
    (p₀ : Fin n) (x₀ : X) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (obsROReplayEnv (Val := Val) p₀ x₀ κ z) 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

section ObsPlainUCSep

variable {X Val : Type} [DecidableEq X] [Fintype Val] [Nonempty Val]

/-- Exact-`1` plain-UC logging-policy separation at minimal fuel `3`, for every `A` and `S`. -/
theorem localObsROLogProto_typedPush_advantage_eq_one {Q R : Type} (x₀ : X)
    (A S : UC.ExecAdversary 1 X Bool Unit Unit Q R) (κ : ℕ) (z : List Bool)
    {fuel₁ fuel₂ : ℕ} (hf₁ : 3 ≤ fuel₁) (hf₂ : 3 ≤ fuel₂) :
    Game.advantage
      (exec (ucTypedPushSystem (localObsROLogProto X Val crossSessionLog) A ∅
        (localObsROProbeEnv X x₀) κ) z fuel₁).eval
      (exec (ucTypedPushSystem (localObsROLogProto X Val nonFuncLog) S ∅
        (localObsROProbeEnv X x₀) κ) z fuel₂).eval = 1 := by
  have hp := ext_of_total (localObsROProbeEnv_isQueryBounded X (AdvQ := Q) (AdvR := R) x₀ κ z)
  have hpo := localObsROProbeEnv_partyOnly (Q := Q) (R := R) x₀ κ z
  rw [ucTypedPushSystem, ucTypedPushSystem,
    eval_exec_execSystem_of_partyOnly _ _ ∅ _ κ z A hpo hp hf₁,
    eval_exec_execSystem_of_partyOnly _ _ ∅ _ κ z S hpo hp hf₂]
  exact localObsROLogProto_advantage_eq_one X Val x₀ A S κ z

/-- Replay lower bound in `ucTypedPushSystem` at real fuel `≥ 7`, for every embedded simulator `S`
(no query bound) and every ideal fuel `fuel₂ : ℕ`. -/
theorem advantage_obsROReplay_typedPush_ge {n : ℕ} [DecidableEq Val] {shouldLog : OPol Unit n}
    {logged' : Fin n → Bool} {p₀ : Fin n} (hlog : shouldLog (.component ⟨(), some p₀⟩) () = true)
    (hlog' : logged' p₀ = false) (x₀ : X)
    (S : TAdv n X Val (UC.RoutedNetQ n X Unit) (UC.RoutedNetR Val (List (X × Val))))
    {κ fuel₁ fuel₂ : ℕ} (z : List Bool) (hf₁ : 7 ≤ fuel₁) :
    1 - (Fintype.card Val : ℝ≥0)⁻¹ ≤
      Game.advantage
        (exec (ucTypedPushSystem (obsROTranscriptProto n X Val shouldLog)
          (UC.dummyAdversary n _ _) ∅ (obsROReplayEnv p₀ x₀) κ) z fuel₁).eval
        (exec (ucTypedPushSystem (obsROTranscriptFunc n X Val logged').toProtocol S ∅
          (obsROReplayEnv p₀ x₀) κ) z fuel₂).eval := by
  let logged : Fin n → Bool := fun i => shouldLog (.component ⟨(), some i⟩) ()
  have hZ : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 2 * (1 + 1))))
      (obsROReplayEnv (Val := Val) p₀ x₀ κ z) 6 :=
    ((OracleComp.IsCostBounded.query (cost := _) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := _) _).bind fun _ => .pure _ 0).mono le_rfl
  have hD : (UC.dummyAdversary n (UC.RoutedNetQ n X Unit)
      (UC.RoutedNetR Val (List (X × Val))) κ ∅).IsExtQueryBounded 1 :=
    Machine.isExtQueryBounded_id _
  have hR : (run (ucTypedPushSystem (obsROTranscriptProto n X Val shouldLog)
      (UC.dummyAdversary n _ _) ∅ (obsROReplayEnv p₀ x₀) κ) z fuel₁).eval =
      PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem_of_cost _ _ ∅ _ κ z hZ hD hf₁,
      eval_exec_obsROTranscriptProto, eval_exec_replay_logged (logged := logged) hlog, PMF.pure_map]
  have hle := (isLeast_advantage_obsROReplay (X := X) (Val := Val) (logged := logged)
    hlog hlog' x₀ κ z).2 ⟨S, rfl⟩
  dsimp only at hle
  rw [UC.advantage, eval_exec_replay_logged (logged := logged) hlog, Game.advantage_pure_true_left,
    Game.failProbability_eq] at hle
  rw [eval_exec, hR, PMF.pure_map, Option.getD_some, Game.advantage_pure_true_left,
    Game.failProbability_eq]
  refine hle.trans (tsub_le_tsub_left ?_ 1)
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal]
  exact (eval_typedPushGame_true _ z fuel₂).trans_le
    (eval_run_ucTypedPushSystem_some_le _ S ∅ _ κ z fuel₂ true)

/-- Refutes `ucTypedPushGame` replay indistinguishability below `1 - (card Val)⁻¹` for every
embedded simulator `S` (no query bound) and every ideal fuel schedule `fuel₂`. -/
theorem not_obsROReplay_typedPush_indistinguishableWithin {n : ℕ} [DecidableEq Val]
    {Resource : Type*} {Within : ℕ → Resource → UCTest n X Val
      (UC.RoutedNetQ n X Unit) (UC.RoutedNetR Val (List (X × Val))) → Prop}
    {shouldLog : OPol Unit n} {logged' : Fin n → Bool} {p₀ : Fin n}
    (hlog : shouldLog (.component ⟨(), some p₀⟩) () = true) (hlog' : logged' p₀ = false)
    (x₀ : X) (S : TAdv n X Val (UC.RoutedNetQ n X Unit) (UC.RoutedNetR Val (List (X × Val))))
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} (r : Resource)
    (z : List Bool) (hW : Within κ r ⟨∅, obsROReplayEnv p₀ x₀, z⟩) (hf₁ : 7 ≤ fuel₁ κ z)
    (hε : ε κ r < 1 - (Fintype.card Val : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame (obsROTranscriptProto n X Val shouldLog) (UC.dummyAdversary n _ _) fuel₁)
      (ucTypedPushGame (obsROTranscriptFunc n X Val logged').toProtocol S fuel₂) Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ r ⟨∅, obsROReplayEnv p₀ x₀, z⟩ hW
    (hε.trans_le (advantage_obsROReplay_typedPush_ge hlog hlog' x₀ S z hf₁))

end ObsPlainUCSep

/-! ### Shared `obsResource` erasure, invariance, realization, and separations -/

section ObsGlobal

variable {n : ℕ} {Sid X Val : Type} [DecidableEq Sid] [DecidableEq X]

/-- Passive-observation erasure lifted to `ucGTypedPushSystem`. -/
theorem obsRO_typedPush_hashOnly_eq_progResource {V : X → Type}
    [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] {In Out NQ NR Q R : Type}
    (shouldLog : OPol Sid n)
    (π : UC.GlobalProtocol n In Out NQ NR (Stamped (Pos Sid n) (HashReply Sid V)))
    (A : UC.GlobalExecAdversary n In Out NQ NR Q R (Stamped (Pos Sid n) (HashReply Sid V)))
    (C : Finset (Fin n))
    (Z : UC.GlobalEnvironment n In Out Q R (Stamped (Pos Sid n) (HashReply Sid V)))
    {κ bZ tA tP fuel₁ fuel₂ : ℕ} (z : List Bool)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hP : (π κ C).IsExtQueryBounded tP)
    (hf₁ : ucGPullBridgeFuel bZ tA tP ≤ fuel₁) (hf₂ : ucGPullBridgeFuel bZ tA tP ≤ fuel₂) :
    (exec (ucGTypedPushSystem (obsResource n Sid V shouldLog)
      (bindTarget (B := Stamped (Pos Sid n) (ObsReply Sid V)) (Prod.map id toObsReq) π)
      (bindAdv (B := Stamped (Pos Sid n) (ObsReply Sid V)) (Prod.map id toObsReq) A) C
      (bindEnv (B := Stamped (Pos Sid n) (ObsReply Sid V)) (Prod.map id toObsReq) Z) κ) z
      fuel₁).eval =
    (exec (ucGTypedPushSystem (UC.ProgrammableRO.resource n Sid V)
      (bindTarget (B := Stamped (Pos Sid n) (UC.ProgrammableRO.Reply Sid V))
        (Prod.map id toProgReq) π)
      (bindAdv (B := Stamped (Pos Sid n) (UC.ProgrammableRO.Reply Sid V))
        (Prod.map id toProgReq) A) C
      (bindEnv (B := Stamped (Pos Sid n) (UC.ProgrammableRO.Reply Sid V))
        (Prod.map id toProgReq) Z) κ) z fuel₂).eval := by
  let BO := Stamped (Pos Sid n) (ObsReply Sid V)
  let BP := Stamped (Pos Sid n) (UC.ProgrammableRO.Reply Sid V)
  rw [eval_exec_ucGTypedPushSystem (obsResource n Sid V shouldLog) _ _ C _ κ z
        (extQueryBounded_bindEnv (B := BO) (Prod.map id toObsReq) hZ)
        (extQueryBounded_bindAdv (B := BO) (Prod.map id toObsReq) hA)
        (extQueryBounded_bindTarget (B := BO) (Prod.map id toObsReq) hP) hf₁,
      eval_exec_ucGTypedPushSystem (UC.ProgrammableRO.resource n Sid V) _ _ C _ κ z
        (extQueryBounded_bindEnv (B := BP) (Prod.map id toProgReq) hZ)
        (extQueryBounded_bindAdv (B := BP) (Prod.map id toProgReq) hA)
        (extQueryBounded_bindTarget (B := BP) (Prod.map id toProgReq) hP) hf₂]
  exact eval_globalExec_obsResource_hashOnly_eq_progResource shouldLog π A C Z κ z

/-- Authenticated log-access-control invariance lifted to `ucGTypedPushSystem`. -/
theorem obsRO_typedPush_policy_eq_of_auth {V : X → Type}
    [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] {D : Set (Pos Sid n)} {In Out NQ NR Aq Ar : Type}
    (hfunc : ∀ i : Sid, (⟨i, none⟩ : Pos Sid n) ∈ D) (shouldLog₁ shouldLog₂ : OPol Sid n)
    (π : UC.GlobalProtocol n In Out NQ NR (Inside D (ObsReply Sid V)))
    (A : ScopedAdv D Position.party Aq Ar (UC.RoutedNetQ n In NQ)
      (UC.RoutedNetR Out NR) (ObsReply Sid V)) (C : Finset (Fin n))
    (Z : UC.GlobalEnvironment n In Out Aq Ar (Inside (outside D Position.party C) (ObsReply Sid V)))
    {κ bZ tA tP fuel₁ fuel₂ : ℕ} (z : List Bool)
    (hπ : ∀ q s, (((π κ C).handle q).run s).QueriesSatisfy
      (fun r => r.2 = .observe → r.1.val.party ≠ none))
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ C).IsExtQueryBounded tA) (hP : (π κ C).IsExtQueryBounded tP)
    (hf₁ : ucGPullBridgeFuel bZ tA tP ≤ fuel₁) (hf₂ : ucGPullBridgeFuel bZ tA tP ≤ fuel₂) :
    (exec (ucGTypedPushSystem (obsResource n Sid V shouldLog₁) (bindTarget (inside D) π)
      (routeAccess A) C (bindEnv (install (outside D Position.party C)) Z) κ) z fuel₁).eval =
    (exec (ucGTypedPushSystem (obsResource n Sid V shouldLog₂) (bindTarget (inside D) π)
      (routeAccess A) C (bindEnv (install (outside D Position.party C)) Z) κ) z fuel₂).eval := by
  let BO := Stamped (Pos Sid n) (ObsReply Sid V)
  have hZb := extQueryBounded_bindEnv (B := BO) (install (outside D Position.party C)) hZ
  have hAr : (routeAccess A κ C).IsExtQueryBounded tA := extQueryBounded_bindAdv (B := BO) _ hA
  have hPb := extQueryBounded_bindTarget (B := BO) (inside D) hP
  rw [eval_exec_ucGTypedPushSystem (obsResource n Sid V shouldLog₁) _ _ C _ κ z hZb hAr hPb hf₁,
      eval_exec_ucGTypedPushSystem (obsResource n Sid V shouldLog₂) _ _ C _ κ z hZb hAr hPb hf₂]
  exact eval_globalExec_obsResource_policy_eq_of_auth hfunc shouldLog₁ shouldLog₂ π A C Z κ z hπ

variable [Fintype Val] [Nonempty Val]

/-- Exact execution equality between `obsROCheckObserveProto` (`2`) and `obsROReaderProto` (`1`). -/
theorem obsROCheckObserve_typedPush_eq_reader (shouldLog : OPol Sid n) (t : Sid)
    (D : Set (Pos Sid n)) (hf : (⟨t, none⟩ : Pos Sid n) ∈ D)
    (hp : ∀ i : Fin n, (⟨t, some i⟩ : Pos Sid n) ∈ D) {Q R : Type}
    (A : UC.GlobalExecAdversary n X Val Unit Unit Q R (OSt Sid n X Val)) (C : Finset (Fin n))
    (Z : UC.GlobalEnvironment n X Val Q R (OSt Sid n X Val))
    {κ bZ tA fuel₁ fuel₂ : ℕ} (z : List Bool)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hf₁ : ucGPullBridgeFuel bZ tA 2 ≤ fuel₁) (hf₂ : ucGPullBridgeFuel bZ tA 1 ≤ fuel₂) :
    (exec (ucGTypedPushSystem (ORes n Sid X Val shouldLog)
      (bindTarget (inside D) (obsROCheckObserveProto X Val t D hf hp)) A C Z κ) z fuel₁).eval =
    (exec (ucGTypedPushSystem (ORes n Sid X Val shouldLog)
      (bindTarget (inside D) (obsROReaderProto X Val t D hp)) A C Z κ) z fuel₂).eval := by
  rw [eval_exec_ucGTypedPushSystem (ORes n Sid X Val shouldLog) _ A C Z κ z hZ hA
        (extQueryBounded_bindTarget (B := OSt Sid n X Val) (inside D)
          (obsROCheckObserveProto_isBounded t D hf hp κ C).isExtQueryBounded) hf₁,
      eval_exec_ucGTypedPushSystem (ORes n Sid X Val shouldLog) _ A C Z κ z hZ hA
        (extQueryBounded_bindTarget (B := OSt Sid n X Val) (inside D)
          (obsROReaderProto_isBounded t D hp κ C).isExtQueryBounded) hf₂]
  exact globalExec_obsROCheckObserve_eq_reader shouldLog t D hf hp A C Z κ z

/-- Authenticated zero-error composition lift of `obsROCheckObserve_compose`. -/
theorem obsROCheckObserve_typedPush_compose {In Out NQ NR Aq Ar : Type} (shouldLog : OPol Sid n)
    (t : Sid) (D E : Set (Pos Sid n)) (hf : (⟨t, none⟩ : Pos Sid n) ∈ D)
    (hp : ∀ i : Fin n, (⟨t, some i⟩ : Pos Sid n) ∈ D)
    (ρ : UC.GlobalHybridProtocol n In Out NQ NR X Val (Inside E (ORep Sid X Val)))
    {tρ : ℕ → ℕ} (hρ : ∀ κ C, (ρ κ C).IsExtQueryBounded (tρ κ))
    (A : ScopedAdv (D ∪ E) Position.party Aq Ar
      (UC.RoutedNetQ n In (NQ ⊕ UC.RoutedNetQ n X Unit))
      (UC.RoutedNetR Out (NR ⊕ UC.RoutedNetR Val Unit)) (ORep Sid X Val))
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    ∃ (S : ScopedAdv (D ∪ E) Position.party Aq Ar
        (UC.RoutedNetQ n In (NQ ⊕ UC.RoutedNetQ n X Unit))
        (UC.RoutedNetR Out (NR ⊕ UC.RoutedNetR Val Unit)) (ORep Sid X Val))
      (pS : Polynomial ℕ), S.PolyBounded pS ∧ UC.SimPolyBound Polynomial.X pA pS ∧
      ∀ (C : Finset (Fin n)) (Z : UC.GlobalEnvironment n In Out Aq Ar
          (Inside (outside (D ∪ E) Position.party C) (ORep Sid X Val)))
        {pZ : Polynomial ℕ}, Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ},
          ucGPullBridgeFuel (pZ.eval κ) (pA.eval κ) (max (tρ κ) 1 * 2) ≤ fuel₁ →
          ucGPullBridgeFuel (pZ.eval κ) (pS.eval κ) (max (tρ κ) 1) ≤ fuel₂ →
          Game.advantage
            (exec (ucGTypedPushSystem (ORes n Sid X Val shouldLog)
              (bindTarget (inside (D ∪ E)) (GlobalPort.compose ρ
                (obsROCheckObserveProto X Val t D hf hp))) (routeAccess A) C
              (bindEnv (install (outside (D ∪ E) Position.party C)) Z) κ) z fuel₁).eval
            (exec (ucGTypedPushSystem (ORes n Sid X Val shouldLog)
              (bindTarget (inside (D ∪ E)) (GlobalPort.compose ρ
                (obsROReaderProto X Val t D hp))) (routeAccess S) C
              (bindEnv (install (outside (D ∪ E) Position.party C)) Z) κ) z fuel₂).eval = 0 := by
  simpa only [show max 2 1 = 2 from rfl, max_self, Nat.mul_one] using
    typedPush_compose_auth_zero (obsROCheckObserve_compose shouldLog t D E hf hp ρ) hρ
      (fun κ C => (obsROCheckObserveProto_isBounded t D hf hp κ C).isExtQueryBounded)
      (fun κ C => (obsROReaderProto_isBounded t D hp κ C).isExtQueryBounded) A hA

/-- Exact-`1` separation between authorized and unauthorized `.observe` at minimal fuel `7`. -/
theorem obsRO_typedPush_checkObserve_unauth_advantage_eq_one (shouldLog : OPol Sid 1) (t : Sid)
    (x₀ : X) (D : Set (Pos Sid 1)) (hf : (⟨t, none⟩ : Pos Sid 1) ∈ D)
    (hp : (⟨t, some 0⟩ : Pos Sid 1) ∈ D) {Q R : Type}
    (A S : UC.GlobalExecAdversary 1 X Val Unit Unit Q R (OSt1 Sid X Val))
    (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ} (hf₁ : 7 ≤ fuel₁) (hf₂ : 7 ≤ fuel₂) :
    let Z := bindEnv (Prod.mk (.environment : Caller (Pos Sid 1)))
      (obsROObserveCheckEnv (Sid := Sid) X Val x₀)
    Game.advantage
      (exec (ucGTypedPushSystem (ORes 1 Sid X Val shouldLog)
        (bindTarget (inside D) (obsROCheckObserveProto X Val t D hf
          fun i => Fin.eq_zero i ▸ hp)) A ∅ Z κ) z fuel₁).eval
      (exec (ucGTypedPushSystem (ORes 1 Sid X Val shouldLog)
        (bindTarget (inside D) (obsROUnauthObserveProto X Val t D hp)) S ∅ Z κ) z fuel₂).eval
      = 1 := by
  intro Z
  have hZ : Z κ z = ProbOracleComp.query (.inl (.inl ((0 : Fin 1), x₀))) >>=
      fun r => pure r.isSome := by
    uc_norm [Z, bindEnv, rename, onRight, obsROObserveCheckEnv,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure]
  have hno : ProbOracleComp.QueriesSatisfy (Sum.elim (fun q => q.isLeft) (fun _ => True)) (Z κ z) :=
    hZ ▸ OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query rfl) fun _ => .pure _
  have hpc : OracleComp.IsCostBounded (ucGNoAdvCost 2) (Z κ z) 6 :=
    hZ ▸ (OracleComp.IsCostBounded.query (cost := ucGNoAdvCost 2) _).bind fun _ => .pure _ 0
  rw [eval_exec_ucGTypedPushSystem_of_noAdv (ORes 1 Sid X Val shouldLog) _ A ∅ Z κ z hno hpc
        (extQueryBounded_bindTarget (B := OSt Sid 1 X Val) (inside D)
          (obsROCheckObserveProto_isBounded t D hf _ κ ∅).isExtQueryBounded) hf₁,
      eval_exec_ucGTypedPushSystem_of_noAdv (ORes 1 Sid X Val shouldLog) _ S ∅ Z κ z hno hpc
        (extQueryBounded_bindTarget (B := OSt Sid 1 X Val) (inside D)
          (obsROUnauthObserveProto_isBounded t D hp κ ∅).isExtQueryBounded) hf₂]
  exact gAdvantage_obsROCheckObserve_unauth_eq_one shouldLog t x₀ D hf hp A S κ z

/-- Query minimality (`q = 1`) for `obsROSelfLogProbeProto` (`9` vs. `5`). -/
theorem obsRO_typedPush_crossSession_selfLog_within_one_eq_zero (t : Sid) (D : Set (Pos Sid 1))
    (hf : (⟨t, none⟩ : Pos Sid 1) ∈ D) (hp : (⟨t, some 0⟩ : Pos Sid 1) ∈ D) (C : Finset (Fin 1))
    (Z : UC.GlobalEnvironment 1 X Bool (UC.RoutedNetQ 1 X Unit) (UC.RoutedNetR Bool Unit)
      (Stamped (Pos Sid 1) (ORep Sid X Val))) (κ : ℕ) (z : List Bool)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1)
    {fuel₁ fuel₂ : ℕ} (hf₁ : ucGPullBridgeFuel 1 1 2 ≤ fuel₁)
    (hf₂ : ucGPullBridgeFuel 1 1 0 ≤ fuel₂) :
    Game.advantage
      (exec (ucGTypedPushSystem (ORes 1 Sid X Val crossSessionLog)
        (bindTarget (inside D) (obsROSelfLogProbeProto X Val t D hf hp))
        (UC.gDummyAdversary 1 _ _ _) C Z κ) z fuel₁).eval
      (exec (ucGTypedPushSystem (ORes 1 Sid X Val crossSessionLog)
        (bindTarget (inside D) (obsROFalseProto X Val D))
        (UC.gDummyAdversary 1 _ _ _) C Z κ) z fuel₂).eval = 0 := by
  have hD := gDummyAdversary_isExtQueryBounded 1 (UC.RoutedNetQ 1 X Unit)
    (UC.RoutedNetR Bool Unit) (OSt Sid 1 X Val) κ C
  rw [eval_exec_ucGTypedPushSystem (ORes 1 Sid X Val crossSessionLog) _ _ C Z κ z hZ hD
        (extQueryBounded_bindTarget (B := OSt Sid 1 X Val) (inside D)
          (obsROSelfLogProbeProto_isBounded t D hf hp κ C).isExtQueryBounded) hf₁,
      eval_exec_ucGTypedPushSystem (ORes 1 Sid X Val crossSessionLog) _ _ C Z κ z hZ hD
        (extQueryBounded_bindTarget (B := OSt Sid 1 X Val) (inside D)
          (obsROFalseProto_isBounded D κ C).isExtQueryBounded) hf₂]
  exact obsRO_crossSession_selfLog_within_one_eq_zero t D hf hp C Z κ z hZ

/-- Exact-`1` `2`-query observability separation at minimal fuels `9` vs. `5`. -/
theorem obsRO_typedPush_selfLog_false_advantage_eq_one (shouldLog : OPol Sid 1) (t : Sid) (x₀ : X)
    (hlog : shouldLog .environment t = true) (D : Set (Pos Sid 1))
    (hf : (⟨t, none⟩ : Pos Sid 1) ∈ D) (hp : (⟨t, some 0⟩ : Pos Sid 1) ∈ D) {Q R : Type}
    (A S : UC.GlobalExecAdversary 1 X Bool Unit Unit Q R (OSt1 Sid X Val))
    (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ} (hf₁ : 9 ≤ fuel₁) (hf₂ : 5 ≤ fuel₂) :
    let Z := bindEnv (Prod.mk (.environment : Caller (Pos Sid 1)))
      (obsROLogProbeEnv (Sid := Sid) X Val t x₀)
    Game.advantage
      (exec (ucGTypedPushSystem (ORes 1 Sid X Val shouldLog)
        (bindTarget (inside D) (obsROSelfLogProbeProto X Val t D hf hp)) A ∅ Z κ) z fuel₁).eval
      (exec (ucGTypedPushSystem (ORes 1 Sid X Val shouldLog)
        (bindTarget (inside D) (obsROFalseProto X Val D)) S ∅ Z κ) z fuel₂).eval = 1 := by
  intro Z
  have hZ : Z κ z = ProbOracleComp.query (.inr (.environment, .hash t x₀)) >>= fun _ =>
      ProbOracleComp.query (.inl (.inl ((0 : Fin 1), x₀))) >>= fun r => pure (r.getD false) := by
    uc_norm [Z, bindEnv, rename, onRight, obsROLogProbeEnv,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure]
  have hno : ProbOracleComp.QueriesSatisfy (Sum.elim (fun q => q.isLeft) (fun _ => True)) (Z κ z) :=
    hZ ▸ OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query trivial) fun _ =>
      OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query rfl) fun _ => .pure _
  have hc (tP : ℕ) : OracleComp.IsCostBounded (ucGNoAdvCost tP) (Z κ z) (2 + 2 * (tP + 1)) :=
    hZ ▸ (OracleComp.IsCostBounded.query (cost := ucGNoAdvCost tP) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := ucGNoAdvCost tP) _).bind fun _ => .pure _ 0
  rw [eval_exec_ucGTypedPushSystem_of_noAdv (ORes 1 Sid X Val shouldLog) _ A ∅ Z κ z hno (hc 2)
        (extQueryBounded_bindTarget (B := OSt Sid 1 X Val) (inside D)
          (obsROSelfLogProbeProto_isBounded t D hf hp κ ∅).isExtQueryBounded) hf₁,
      eval_exec_ucGTypedPushSystem_of_noAdv (ORes 1 Sid X Val shouldLog) _ S ∅ Z κ z hno (hc 0)
        (extQueryBounded_bindTarget (B := OSt Sid 1 X Val) (inside D)
          (obsROFalseProto_isBounded D κ ∅).isExtQueryBounded) hf₂]
  exact gAdvantage_obsROSelfLog_false_eq_one shouldLog t x₀ hlog D hf hp A S κ z

/-- Exact-`1` `1`-query separation under `nonFuncLog` at minimal fuels `7` vs. `3`. -/
theorem obsRO_typedPush_selfLog_nonFunc_oneQuery_advantage_eq_one (t : Sid) (x₀ : X)
    (D : Set (Pos Sid 1)) (hf : (⟨t, none⟩ : Pos Sid 1) ∈ D) (hp : (⟨t, some 0⟩ : Pos Sid 1) ∈ D)
    {Q R : Type} (A S : UC.GlobalExecAdversary 1 X Bool Unit Unit Q R (OSt1 Sid X Val))
    (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ} (hf₁ : 7 ≤ fuel₁) (hf₂ : 3 ≤ fuel₂) :
    let Z := bindEnv (Prod.mk (.environment : Caller (Pos Sid 1)))
      (obsROSinglePartyProbeEnv (Sid := Sid) X Val x₀)
    Game.advantage
      (exec (ucGTypedPushSystem (ORes 1 Sid X Val nonFuncLog)
        (bindTarget (inside D) (obsROSelfLogProbeProto X Val t D hf hp)) A ∅ Z κ) z fuel₁).eval
      (exec (ucGTypedPushSystem (ORes 1 Sid X Val nonFuncLog)
        (bindTarget (inside D) (obsROFalseProto X Val D)) S ∅ Z κ) z fuel₂).eval = 1 := by
  intro Z
  have hZ : Z κ z = ProbOracleComp.query (.inl (.inl ((0 : Fin 1), x₀))) >>=
      fun r => pure (r.getD false) := by
    uc_norm [Z, bindEnv, rename, onRight, obsROSinglePartyProbeEnv,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure]
  have hno : ProbOracleComp.QueriesSatisfy (Sum.elim (fun q => q.isLeft) (fun _ => True)) (Z κ z) :=
    hZ ▸ OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query rfl) fun _ => .pure _
  have hc (tP : ℕ) : OracleComp.IsCostBounded (ucGNoAdvCost tP) (Z κ z) (2 * (tP + 1)) :=
    hZ ▸ (OracleComp.IsCostBounded.query (cost := ucGNoAdvCost tP) _).bind fun _ => .pure _ 0
  rw [eval_exec_ucGTypedPushSystem_of_noAdv (ORes 1 Sid X Val nonFuncLog) _ A ∅ Z κ z hno (hc 2)
        (extQueryBounded_bindTarget (B := OSt Sid 1 X Val) (inside D)
          (obsROSelfLogProbeProto_isBounded t D hf hp κ ∅).isExtQueryBounded) hf₁,
      eval_exec_ucGTypedPushSystem_of_noAdv (ORes 1 Sid X Val nonFuncLog) _ S ∅ Z κ z hno (hc 0)
        (extQueryBounded_bindTarget (B := OSt Sid 1 X Val) (inside D)
          (obsROFalseProto_isBounded D κ ∅).isExtQueryBounded) hf₂]
  exact gAdvantage_obsROSelfLog_nonFunc_oneQuery_eq_one t x₀ D hf hp A S κ z

end ObsGlobal

/-! ### Exact fuel-timeout sharpness witnesses -/

section ObsSharpness

/-- **Exact plain-UC fuel sharpness (`3` vs. `2`)** on `localObsROProbeEnv x₀` at `C = ∅`. -/
theorem localObsRO_typedPush_fuel_sharpness {X Val : Type} [DecidableEq X] [Fintype Val]
    [Nonempty Val] {Q R : Type} (x₀ : X) (A : UC.ExecAdversary 1 X Bool Unit Unit Q R)
    (κ : ℕ) (z : List Bool) {fuel : ℕ} (hf : fuel < 3) :
    let S := ucTypedPushSystem (localObsROLogProto X Val nonFuncLog) A ∅
      (localObsROProbeEnv X x₀) κ
    (run S z fuel).eval none = 1 ∧ (run S z 3).eval none = 0 := by
  refine ⟨?_, ?_⟩
  · rw [ucTypedPushSystem, eval_run_execSystem_party_eq_none _ _ ∅ κ rfl hf, PMF.pure_apply_self]
  · rw [ucTypedPushSystem, eval_run_execSystem_of_partyOnly _ _ ∅ _ κ z A (fuel := 3)
      (localObsROProbeEnv_partyOnly x₀ κ z)
      (ext_of_total (localObsROProbeEnv_isQueryBounded X x₀ κ z)) le_rfl, PMF.map_apply]
    simp

/-- **Exact `(1, 1, 2)` vs. `(1, 1, 1)` probe fuel sharpness (`9` vs. `8` and `7` vs. `6`).** -/
theorem obsROCheckObserve_typedPush_probe_fuel_sharpness {n : ℕ} {Sid X Val : Type}
    [DecidableEq Sid] [DecidableEq X] [Fintype Val] [Nonempty Val] (shouldLog : OPol Sid n)
    (t : Sid) (i : Fin n) (x₀ : X) (D : Set (Pos Sid n)) (hf : (⟨t, none⟩ : Pos Sid n) ∈ D)
    (hp : ∀ j : Fin n, (⟨t, some j⟩ : Pos Sid n) ∈ D) (κ : ℕ) (z : List Bool)
    {fuel₁ fuel₂ : ℕ} (hf₁ : fuel₁ < ucGPullBridgeFuel 1 1 2)
    (hf₂ : fuel₂ < ucGPullBridgeFuel 1 1 1) :
    let SR := ucGTypedPushSystem (ORes n Sid X Val shouldLog)
      (bindTarget (inside D) (obsROCheckObserveProto X Val t D hf hp))
      (UC.gDummyAdversary n _ _ _) {i} (gAdvPartyProbeEnv i x₀) κ
    let SI := ucGTypedPushSystem (ORes n Sid X Val shouldLog)
      (bindTarget (inside D) (obsROReaderProto X Val t D hp))
      (UC.gDummyAdversary n _ _ _) {i} (gAdvPartyProbeEnv i x₀) κ
    (run SR z fuel₁).eval none = 1 ∧ (run SR z (ucGPullBridgeFuel 1 1 2)).eval none = 0 ∧
      (run SI z fuel₂).eval none = 1 ∧ (run SI z (ucGPullBridgeFuel 1 1 1)).eval none = 0 ∧
      Game.advantage (exec SR z 8).eval (exec SI z 8).eval = 1 ∧
      Game.advantage (exec SR z 9).eval (exec SI z 6).eval = 1 := by
  simpa only [Nat.reduceMul, Nat.reduceAdd] using
    probe_fuel_sharpness_bindTarget (B := OSt Sid n X Val) (inside D) (ORes n Sid X Val shouldLog)
      x₀ κ z 2 1 (by decide) (obsROCheckObserveProto_isBounded t D hf hp κ {i}).isExtQueryBounded
      (obsROReaderProto_isBounded t D hp κ {i}).isExtQueryBounded (fun _ _ _ _ => trivial)
      (fun _ _ _ => trivial) hf₁ hf₂

end ObsSharpness

/-! ### Closed non-vacuity witnesses -/

-- Witness: closed plain-UC transcript realization + strict-PPT witness on infinite `List Bool`.
private example (C : Finset (Fin 2)) :
    let R κ z := exec (ucTypedPushSystem (obsROTranscriptProto 2 (List Bool) Bool nonFuncLog)
      (UC.dummyAdversary 2 _ _) C (obsROReplayEnv 0 [true]) κ) z 9
    let I κ z := exec (ucTypedPushSystem (obsROTranscriptFunc 2 (List Bool) Bool fun i =>
      nonFuncLog (.component ⟨(), some i⟩) ()).toProtocol (UC.dummyAdversary 2 _ _) C
      (obsROReplayEnv 0 [true]) κ) z 9
    UC.Computational.Close R I ∧
      IsPPT Turing.MultiTapeTM.encBool R ∧ IsPPT Turing.MultiTapeTM.encBool I := by
  let party := obsROPartyPort 2 Turing.MultiTapeTM.Decoder.bits Turing.MultiTapeTM.Decoder.bool
  let net := UC.WordPort.sum party
    (obsROLogPort Turing.MultiTapeTM.Decoder.bits Turing.MultiTapeTM.Decoder.bool)
  have hA : (obsROExecCutSource Turing.MultiTapeTM.Decoder.bits Turing.MultiTapeTM.Decoder.bool
      nonFuncLog net).Eligible net (UC.dummyAdversary 2 _ _) :=
    ⟨UC.Adversary.isPPT_dummyAdversary 2 net, trivial⟩
  have hT : (obsROExecCutSource Turing.MultiTapeTM.Decoder.bits Turing.MultiTapeTM.Decoder.bool
      nonFuncLog net).Tests party net (UC.dummyAdversary 2 _ _) C (obsROReplayEnv 0 [true]) :=
    ⟨obsROReplayEnv_isPPT _ _ 0 [true], execCap_obsROTranscriptProto_of_cost _ _ _ net hA.1
      (UC.adversaryRequestCostBounded_dummyAdversary 2 net) C
      (obsROReplayEnv_hasPolyRequestCost _ _ 0 [true])⟩
  have hZ := fun κ z => obsROReplayEnv_isExtQueryBounded (n := 2) (X := List Bool) (Val := Bool)
    0 [true] κ z
  have hAb := fun _ : ℕ => Machine.isExtQueryBounded_id
    (UC.netSpec (UC.RoutedNetQ 2 (List Bool) Unit)
      (UC.RoutedNetR Bool (List (List Bool × Bool))))
  have he := obsROTranscriptProto_typedPush_execCut Turing.MultiTapeTM.Decoder.bits
    Turing.MultiTapeTM.Decoder.bool nonFuncLog net hA
  exact ⟨(he.2 C _ hT).2 hZ hAb (fun _ _ => by decide) (fun _ _ => by decide),
    isPPT_exec_obsROTranscriptProto_typedPush _ _ ⟨1, by decide⟩ hA hT hZ hAb
      (fun _ _ => by decide),
    isPPT_exec_obsROTranscriptFunc_typedPush _ _ ⟨1, by decide⟩ he.1 (he.2 C _ hT).1 hZ hAb
      (fun _ _ => by decide)⟩

end Cslib.Crypto.Protocols.UC.TypedPush
