/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ObservableROConcrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ObservableROExecCutSeparation
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.TypedPush.Bridge
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Typed-Push (`UC.TypedPush`) Lift of `ObservableRO`

Original library infrastructure (no cited theorem, no hardness assumption) lifting `UC.ObservableRO`
into `ucTypedPushSystem` and `ucGTypedPushSystem`. Quantifies strictly over embedded pull-model
wrappers, not arbitrary native push components; adversary-free separations require no query bound on
`A` or `S`, while `not_obsROReplay_typedPush_indistinguishableWithin` takes a `tS`-bounded `S`. No
equivalence with ITM UC [Canetti2020] or GUC [CanettiDPW2007] is claimed.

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

variable {n : ℕ} {Sid X Val : Type} [DecidableEq X] [Fintype Val] [Nonempty Val]

/-- `obsROTranscriptProto` makes at most `1` total call per activation. -/
theorem obsROTranscriptProto_isBounded (shouldLog : OPol Unit n) (κ : ℕ) (C : Finset (Fin n)) :
    (obsROTranscriptProto n X Val shouldLog κ C).IsBounded 1 :=
  isBounded_hybridClose _ _ rfl rfl
    (fun _ _ _ s => (obsResource_runFrom_isQueryBounded_of_hashCost shouldLog κ _
      (((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).bind fun _ => .pure _ 0) s).mono
        (by simp [obsROHashCost]))
    (fun _ _ s => (obsResource_runFrom_isQueryBounded_of_hashCost shouldLog κ _
      (((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).bind fun _ => .pure _ 0) s).mono
        (by simp [obsROHashCost]))

/-- `(obsROTranscriptFunc n X Val logged).toProtocol` makes at most `1` call per activation. -/
theorem obsROTranscriptFunc_isBounded (logged : Fin n → Bool) (κ : ℕ) (C : Finset (Fin n)) :
    ((obsROTranscriptFunc n X Val logged).toProtocol κ C).IsBounded 1 := by
  refine ⟨.pure _ 1, fun q s => ?_⟩
  rcases q with ⟨_, x⟩ | ⟨⟩
  · change OracleComp.IsQueryBounded (ProbOracleComp.sample (_ <$>
      UC.ProgrammableRO.read (X := X) (V := fun _ => Val) () x s.table)) 1
    refine Machine.isQueryBounded_sample ((OracleComp.isCostBounded_map_iff _ _ _).mpr ?_)
    cases h : s.table.cells () x with
    | some v =>
      rw [UC.ProgrammableRO.read_hit () x _ v h]
      exact .pure _ 1
    | none =>
      rw [UC.ProgrammableRO.read_miss () x _ h]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _))
  · exact .pure _ 1

/-- `localObsROLogProto` makes at most `1` total call per activation (`.observe` costs `0`). -/
theorem localObsROLogProto_isBounded (shouldLog : OPol Unit 1) (κ : ℕ) (C : Finset (Fin 1)) :
    (localObsROLogProto X Val shouldLog κ C).IsBounded 1 :=
  isBounded_hybridClose _ _ rfl rfl
    (fun _ _ _ s => (obsResource_runFrom_isQueryBounded_of_hashCost shouldLog κ _
      ((OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.pure _ 0).bind fun _ => .pure _ 0) s).mono
        (by simp [obsROHashCost]))
    (fun _ _ _ => .pure _ 1)

omit [DecidableEq X] [Fintype Val] [Nonempty Val] in
/-- `obsROReaderProto` makes at most `1` total call per activation. -/
theorem obsROReaderProto_isBounded (t : Sid) (D : Set (Pos Sid n))
    (ht : ∀ i : Fin n, (⟨t, some i⟩ : Pos Sid n) ∈ D) (κ : ℕ) (C : Finset (Fin n)) :
    (obsROReaderProto X Val t D ht κ C).IsBounded 1 :=
  ⟨.pure _ 1, fun | .inl _, _ => isCostBounded_seq_one _ _ | .inr _, _ => .pure _ 1⟩

omit [DecidableEq X] [Fintype Val] [Nonempty Val] in
/-- `obsROCheckObserveProto` makes at most `2` total calls per activation. -/
theorem obsROCheckObserveProto_isBounded (t : Sid) (D : Set (Pos Sid n))
    (hf : (⟨t, none⟩ : Pos Sid n) ∈ D) (hp : ∀ i : Fin n, (⟨t, some i⟩ : Pos Sid n) ∈ D)
    (κ : ℕ) (C : Finset (Fin n)) :
    (obsROCheckObserveProto X Val t D hf hp κ C).IsBounded 2 :=
  ⟨.pure _ 2, fun
    | .inl _, _ => isCostBounded_seq_two _ (fun _ => _) (fun _ _ => _) fun _ => le_rfl
    | .inr _, _ => .pure _ 2⟩

omit [DecidableEq X] [Fintype Val] [Nonempty Val] in
/-- `obsROUnauthObserveProto` makes at most `2` total calls per activation. -/
theorem obsROUnauthObserveProto_isBounded (t : Sid) (D : Set (Pos Sid 1))
    (hp : (⟨t, some 0⟩ : Pos Sid 1) ∈ D) (κ : ℕ) (C : Finset (Fin 1)) :
    (obsROUnauthObserveProto X Val t D hp κ C).IsBounded 2 :=
  ⟨.pure _ 2, fun
    | .inl _, _ => isCostBounded_seq_two _ (fun _ => _) (fun _ _ => _) fun _ => le_rfl
    | .inr _, _ => .pure _ 2⟩

omit [DecidableEq X] [Fintype Val] [Nonempty Val] in
/-- `obsROSelfLogProbeProto` makes at most `2` total calls per activation. -/
theorem obsROSelfLogProbeProto_isBounded (t : Sid) (D : Set (Pos Sid 1))
    (hf : (⟨t, none⟩ : Pos Sid 1) ∈ D) (hp : (⟨t, some 0⟩ : Pos Sid 1) ∈ D)
    (κ : ℕ) (C : Finset (Fin 1)) :
    (obsROSelfLogProbeProto X Val t D hf hp κ C).IsBounded 2 :=
  ⟨.pure _ 2, fun
    | .inl _, _ => isCostBounded_seq_two _ (fun _ => _) (fun _ _ => _) fun _ => le_rfl
    | .inr _, _ => .pure _ 2⟩

omit [DecidableEq X] [Fintype Val] [Nonempty Val] in
/-- `obsROFalseProto` makes `0` calls per activation. -/
theorem obsROFalseProto_isBounded (D : Set (Pos Sid 1)) (κ : ℕ) (C : Finset (Fin 1)) :
    (obsROFalseProto X Val D κ C).IsBounded 0 :=
  ⟨.pure _ 0, fun | .inl _, _ => .pure _ 0 | .inr _, _ => .pure _ 0⟩

omit [DecidableEq X] [Fintype Val] [Nonempty Val] in
/-- Exact external-query characterization of `obsROReaderProto` (`0 < n`, `Nonempty X`). -/
theorem obsROReaderProto_isExtQueryBounded_iff [Nonempty X] (hn : 0 < n) (t : Sid)
    (D : Set (Pos Sid n)) (hp : ∀ i : Fin n, (⟨t, some i⟩ : Pos Sid n) ∈ D)
    (κ : ℕ) (C : Finset (Fin n)) (q : ℕ) :
    (obsROReaderProto X Val t D hp κ C).IsExtQueryBounded q ↔ 1 ≤ q :=
  ⟨fun h =>
      (OracleComp.IsCostBounded.liftBind_iff.mp (h (.inl (⟨0, hn⟩, Classical.arbitrary X)) ())).1,
    (obsROReaderProto_isBounded t D hp κ C).isExtQueryBounded.mono⟩

omit [DecidableEq X] [Fintype Val] in
/-- Exact external-query characterization of `obsROCheckObserveProto` (`0 < n`, `Nonempty X`). -/
theorem obsROCheckObserveProto_isExtQueryBounded_iff [Nonempty X] (hn : 0 < n) (t : Sid)
    (D : Set (Pos Sid n)) (hf : (⟨t, none⟩ : Pos Sid n) ∈ D)
    (hp : ∀ i : Fin n, (⟨t, some i⟩ : Pos Sid n) ∈ D) (κ : ℕ) (C : Finset (Fin n)) (q : ℕ) :
    (obsROCheckObserveProto X Val t D hf hp κ C).IsExtQueryBounded q ↔ 2 ≤ q :=
  ⟨fun h => two_le_of_isQueryBounded_seq_two (h (.inl (⟨0, hn⟩, Classical.arbitrary X)) ())
      (Classical.arbitrary Val),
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
  typedPush_sameAdv_indistinguishableWithin A
    (fun κ _ t _ => by
      dsimp only [ucGame]
      rw [eval_exec_obsROTranscriptProto, Game.advantage_self]
      exact le_rfl) hsuff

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
  refine ⟨hA, ⟨⟨ht1, (protocolCap_obsROTranscriptProto_iff ..).mp ht2⟩, ht3⟩,
    le_antisymm (typedPush_sampled_advantage_le ?_ hZb hAb hAb hf₁ hf₂) zero_le⟩
  have heq : samp (UC.exec (obsROTranscriptProto n X Val shouldLog) A C Z) draw κ =
      samp (UC.exec (obsROTranscriptFunc n X Val fun i =>
        shouldLog (.component ⟨(), some i⟩) ()).toProtocol A C Z) draw κ :=
    PMF.bind_congr_on_support _ _ _ fun z _ => eval_exec_obsROTranscriptProto shouldLog A C Z κ z
  rw [heq, Game.advantage_self]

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
      fun hZb hAb hf₁ hf₂ => typedPush_close_two_fuel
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
  (isPPT_exec_obsROTranscriptProto decX decVal hdyad hA hZ).congr fun κ z =>
    (eval_exec_ucTypedPushSystem _ A C Z κ z (hZb κ z) (hAb κ) (hfuel κ z)).symm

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
  (isPPT_exec_obsROTranscriptFunc decX decVal hdyad hS hZ).congr fun κ z =>
    (eval_exec_ucTypedPushSystem _ S C Z κ z (hZb κ z) (hSb κ) (hfuel κ z)).symm

end ObsPlainUC

private def localObsROProbeParty {X : Type} (x₀ : X) :
    ProbOracleComp (UC.partySpec 1 X Bool) Bool := do
  let r ← ProbOracleComp.query (spec := UC.partySpec 1 X Bool) ((0 : Fin 1), x₀)
  return r.getD false

private theorem localObsROProbeEnv_eq_lift {X Q R : Type} (x₀ : X) (κ : ℕ) (z : List Bool) :
    localObsROProbeEnv X (AdvQ := Q) (AdvR := R) x₀ κ z =
      liftPartyOnly (localObsROProbeParty x₀) := by
  simp only [localObsROProbeEnv, localObsROProbeParty, liftPartyOnly, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure]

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
  have hp : ProbOracleComp.IsQueryBounded (localObsROProbeParty x₀) 1 :=
    isCostBounded_seq_one (spec := UC.partySpec 1 X Bool) ((0 : Fin 1), x₀) (·.getD false)
  rw [eval_exec_ucTypedPush_of_partyOnly _ A ∅ _ κ z _ (localObsROProbeEnv_eq_lift x₀ κ z) hp hf₁,
      eval_exec_ucTypedPush_of_partyOnly _ S ∅ _ κ z _ (localObsROProbeEnv_eq_lift x₀ κ z) hp hf₂]
  exact localObsROLogProto_advantage_eq_one X Val x₀ A S κ z

/-- Replay lower bound in `ucTypedPushSystem` for any `tS`-ext-query-bounded simulator `S`. -/
theorem advantage_obsROReplay_typedPush_ge {n : ℕ} [DecidableEq Val] {shouldLog : OPol Unit n}
    {logged' : Fin n → Bool} {p₀ : Fin n} (hlog : shouldLog (.component ⟨(), some p₀⟩) () = true)
    (hlog' : logged' p₀ = false) (x₀ : X)
    (S : TAdv n X Val (UC.RoutedNetQ n X Unit) (UC.RoutedNetR Val (List (X × Val))))
    {κ tS fuel₁ fuel₂ : ℕ} (z : List Bool) (hS : (S κ ∅).IsExtQueryBounded tS)
    (hf₁ : ucPullBridgeFuel 2 1 ≤ fuel₁) (hf₂ : ucPullBridgeFuel 2 tS ≤ fuel₂) :
    1 - (Fintype.card Val : ℝ≥0)⁻¹ ≤
      Game.advantage
        (exec (ucTypedPushSystem (obsROTranscriptProto n X Val shouldLog)
          (UC.dummyAdversary n _ _) ∅ (obsROReplayEnv p₀ x₀) κ) z fuel₁).eval
        (exec (ucTypedPushSystem (obsROTranscriptFunc n X Val logged').toProtocol S ∅
          (obsROReplayEnv p₀ x₀) κ) z fuel₂).eval := by
  have hZ : ProbOracleComp.IsQueryBounded (obsROReplayEnv (Val := Val) p₀ x₀ κ z) 2 :=
    isCostBounded_seq_two _ (fun _ => _) (fun _ _ => _) fun _ => le_rfl
  have hD : (UC.dummyAdversary n (UC.RoutedNetQ n X Unit)
      (UC.RoutedNetR Val (List (X × Val))) κ ∅).IsExtQueryBounded 1 :=
    Machine.isExtQueryBounded_id _
  rw [eval_exec_ucTypedPushSystem _ _ ∅ _ κ z hZ hD hf₁,
      eval_exec_ucTypedPushSystem _ S ∅ _ κ z hZ hS hf₂, eval_exec_obsROTranscriptProto]
  exact (isLeast_advantage_obsROReplay (X := X) (Val := Val)
    (logged := fun i => shouldLog (.component ⟨(), some i⟩) ()) hlog hlog' x₀ κ z).2 ⟨S, rfl⟩

/-- Refutes `ucTypedPushGame` replay indistinguishability below `1 - (card Val)⁻¹`. -/
theorem not_obsROReplay_typedPush_indistinguishableWithin {n : ℕ} [DecidableEq Val]
    {Resource : Type*} {Within : ℕ → Resource → UCTest n X Val
      (UC.RoutedNetQ n X Unit) (UC.RoutedNetR Val (List (X × Val))) → Prop}
    {shouldLog : OPol Unit n} {logged' : Fin n → Bool} {p₀ : Fin n}
    (hlog : shouldLog (.component ⟨(), some p₀⟩) () = true) (hlog' : logged' p₀ = false)
    (x₀ : X) (S : TAdv n X Val (UC.RoutedNetQ n X Unit) (UC.RoutedNetR Val (List (X × Val))))
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0} {κ tS : ℕ} (r : Resource)
    (z : List Bool) (hW : Within κ r ⟨∅, obsROReplayEnv p₀ x₀, z⟩)
    (hS : (S κ ∅).IsExtQueryBounded tS) (hf₁ : ucPullBridgeFuel 2 1 ≤ fuel₁ κ z)
    (hf₂ : ucPullBridgeFuel 2 tS ≤ fuel₂ κ z) (hε : ε κ r < 1 - (Fintype.card Val : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame (obsROTranscriptProto n X Val shouldLog) (UC.dummyAdversary n _ _) fuel₁)
      (ucTypedPushGame (obsROTranscriptFunc n X Val logged').toProtocol S fuel₂) Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ r ⟨∅, obsROReplayEnv p₀ x₀, z⟩ hW
    (hε.trans_le (advantage_obsROReplay_typedPush_ge hlog hlog' x₀ S z hS hf₁ hf₂))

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
          ucGPullBridgeFuel (pZ.eval κ) (pA.eval κ) (max (tρ κ) 1 * max 2 1) ≤ fuel₁ →
          ucGPullBridgeFuel (pZ.eval κ) (pS.eval κ) (max (tρ κ) 1 * max 1 1) ≤ fuel₂ →
          Game.advantage
            (exec (ucGTypedPushSystem (ORes n Sid X Val shouldLog)
              (bindTarget (inside (D ∪ E)) (GlobalPort.compose ρ
                (obsROCheckObserveProto X Val t D hf hp))) (routeAccess A) C
              (bindEnv (install (outside (D ∪ E) Position.party C)) Z) κ) z fuel₁).eval
            (exec (ucGTypedPushSystem (ORes n Sid X Val shouldLog)
              (bindTarget (inside (D ∪ E)) (GlobalPort.compose ρ
                (obsROReaderProto X Val t D hp))) (routeAccess S) C
              (bindEnv (install (outside (D ∪ E) Position.party C)) Z) κ) z fuel₂).eval = 0 :=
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
  let sp := UC.partySpec 1 X Val ⊕ₒ OSt Sid 1 X Val
  let p : ProbOracleComp sp Bool :=
    ProbOracleComp.query (spec := sp) (.inl (0, x₀)) >>= fun r => pure r.isSome
  have hZ : bindEnv (Prod.mk (.environment : Caller (Pos Sid 1)))
      (obsROObserveCheckEnv (Sid := Sid) X Val (AdvQ := Q) (AdvR := R) x₀) κ z =
      liftPartyGlobal p := by
    uc_norm [bindEnv, rename, onRight, obsROObserveCheckEnv, liftPartyGlobal, p,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure]
  have hpc : OracleComp.IsCostBounded (noAdvEnvCost 2) p 6 :=
    (isCostBounded_seq_one (w := noAdvEnvCost 2) (spec := sp) (.inl (0, x₀))
      Option.isSome).mono le_rfl
  dsimp only
  rw [eval_exec_ucGTypedPush_of_partyGlobal (ORes 1 Sid X Val shouldLog) _ A ∅ _ κ z p hZ
        (extQueryBounded_bindTarget (B := OSt Sid 1 X Val) (inside D)
          (obsROCheckObserveProto_isBounded t D hf _ κ ∅).isExtQueryBounded) hpc hf₁,
      eval_exec_ucGTypedPush_of_partyGlobal (ORes 1 Sid X Val shouldLog) _ S ∅ _ κ z p hZ
        (extQueryBounded_bindTarget (B := OSt Sid 1 X Val) (inside D)
          (obsROUnauthObserveProto_isBounded t D hp κ ∅).isExtQueryBounded) hpc hf₂]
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
  let sp := UC.partySpec 1 X Bool ⊕ₒ OSt Sid 1 X Val
  let p : ProbOracleComp sp Bool :=
    ProbOracleComp.query (spec := sp) (.inr (.environment, .hash t x₀)) >>= fun _ =>
      ProbOracleComp.query (spec := sp) (.inl (0, x₀)) >>= fun r => pure (r.getD false)
  have hZ : bindEnv (Prod.mk (.environment : Caller (Pos Sid 1)))
      (obsROLogProbeEnv (Sid := Sid) X Val (AdvQ := Q) (AdvR := R) t x₀) κ z =
      liftPartyGlobal p := by
    uc_norm [bindEnv, rename, onRight, obsROLogProbeEnv, liftPartyGlobal, p,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure]
  have hc (tP : ℕ) : OracleComp.IsCostBounded (noAdvEnvCost tP) p (2 + 2 * (tP + 1)) :=
    isCostBounded_seq_two (w := noAdvEnvCost tP) (spec := sp)
      (.inr (.environment, .hash t x₀)) (fun _ => .inl (0, x₀)) (fun _ r => r.getD false)
      fun _ => le_rfl
  dsimp only
  rw [eval_exec_ucGTypedPush_of_partyGlobal (ORes 1 Sid X Val shouldLog) _ A ∅ _ κ z p hZ
        (extQueryBounded_bindTarget (B := OSt Sid 1 X Val) (inside D)
          (obsROSelfLogProbeProto_isBounded t D hf hp κ ∅).isExtQueryBounded) (hc 2) hf₁,
      eval_exec_ucGTypedPush_of_partyGlobal (ORes 1 Sid X Val shouldLog) _ S ∅ _ κ z p hZ
        (extQueryBounded_bindTarget (B := OSt Sid 1 X Val) (inside D)
          (obsROFalseProto_isBounded D κ ∅).isExtQueryBounded) (hc 0) hf₂]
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
  let sp := UC.partySpec 1 X Bool ⊕ₒ OSt Sid 1 X Val
  let p : ProbOracleComp sp Bool :=
    ProbOracleComp.query (spec := sp) (.inl (0, x₀)) >>= fun r => pure (r.getD false)
  have hZ : bindEnv (Prod.mk (.environment : Caller (Pos Sid 1)))
      (obsROSinglePartyProbeEnv (Sid := Sid) X Val (AdvQ := Q) (AdvR := R) x₀) κ z =
      liftPartyGlobal p := by
    uc_norm [bindEnv, rename, onRight, obsROSinglePartyProbeEnv, liftPartyGlobal, p,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure]
  have hc (tP : ℕ) : OracleComp.IsCostBounded (noAdvEnvCost tP) p (2 * (tP + 1)) :=
    isCostBounded_seq_one (w := noAdvEnvCost tP) (spec := sp) (.inl (0, x₀)) (·.getD false)
  dsimp only
  rw [eval_exec_ucGTypedPush_of_partyGlobal (ORes 1 Sid X Val nonFuncLog) _ A ∅ _ κ z p hZ
        (extQueryBounded_bindTarget (B := OSt Sid 1 X Val) (inside D)
          (obsROSelfLogProbeProto_isBounded t D hf hp κ ∅).isExtQueryBounded) (hc 2) hf₁,
      eval_exec_ucGTypedPush_of_partyGlobal (ORes 1 Sid X Val nonFuncLog) _ S ∅ _ κ z p hZ
        (extQueryBounded_bindTarget (B := OSt Sid 1 X Val) (inside D)
          (obsROFalseProto_isBounded D κ ∅).isExtQueryBounded) (hc 0) hf₂]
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
  let S := ucTypedPushSystem (localObsROLogProto X Val nonFuncLog) A ∅ (localObsROProbeEnv X x₀) κ
  have h2 : (run S z 2).eval = PMF.pure none :=
    eval_run_ucTypedPush_of_start _ A ∅ _ κ 1 z rfl fun _ _ _ _ =>
      eval_runFrom_node_one_none S _ rfl rfl (Finset.notMem_empty _)
  exact ⟨by rw [eval_run_eq_pure_none_of_le S z (Nat.le_of_lt_succ hf) h2, PMF.pure_apply_self],
    eval_run_partyOnly_none_zero _ A ∅ _ κ z _ (localObsROProbeEnv_eq_lift x₀ κ z)
      (isCostBounded_seq_one (spec := UC.partySpec 1 X Bool) ((0 : Fin 1), x₀) (·.getD false))
      le_rfl⟩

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
      Game.advantage (exec SR z 9).eval (exec SI z 6).eval = 1 :=
  probe_fuel_sharpness_of_none (ORes n Sid X Val shouldLog)
    (bindTarget (inside D) (obsROCheckObserveProto X Val t D hf hp))
    (bindTarget (inside D) (obsROReaderProto X Val t D hp)) x₀ κ z (fR := 9) (fRm := 8) (fI := 7)
    (fIm := 6) (by decide) rfl rfl rfl rfl
    (extQueryBounded_bindTarget (B := OSt Sid n X Val) (inside D)
      (obsROCheckObserveProto_isBounded t D hf hp κ {i}).isExtQueryBounded)
    (extQueryBounded_bindTarget (B := OSt Sid n X Val) (inside D)
      (obsROReaderProto_isBounded t D hp κ {i}).isExtQueryBounded)
    (eval_run_gAdvPartyProbe_eight_none _ _ (Finset.mem_singleton_self i) x₀ κ z
      (.component ⟨t, some i⟩, .hash t x₀) (fun _ => (.component ⟨t, none⟩, .observe))
      (fun v log? s => (cond log?.isSome (some v) none, s)) fun _ => by
        simp [bindTarget, obsROCheckObserveProto, inside, StateT.run, ProbOracleComp.simulate_map])
    (eval_run_gAdvPartyProbe_six_none _ _ (Finset.mem_singleton_self i) x₀ κ z
      (.component ⟨t, some i⟩, .hash t x₀) (fun v s => (some v, s)) fun _ => by
        simp [bindTarget, obsROReaderProto, inside, StateT.run, ProbOracleComp.simulate_map])
    hf₁ hf₂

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
  have hZ : ∀ κ z, ProbOracleComp.IsQueryBounded
      (obsROReplayEnv (n := 2) (X := List Bool) (Val := Bool) 0 [true] κ z) 2 :=
    fun _ _ => isCostBounded_seq_two _ (fun _ => _) (fun _ _ => _) fun _ => le_rfl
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
