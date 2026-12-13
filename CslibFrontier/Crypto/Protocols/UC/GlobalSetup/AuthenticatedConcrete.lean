/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Authenticated
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetupConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.GlobalSetup
public import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Control.Monad.StateT
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete `Game.IndistinguishableWithin` transfers and composition for authenticated global setup

Original library infrastructure equipping authenticated shared-setup UC
(`CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Authenticated`) with direct
`Game.IndistinguishableWithin` transfers, view/origin preservation laws, single-session
disjoint-reservation composition, application-boundary specialization, and bidirectional
bridges with `AuthEmulatesWithin` and `AuthEmulatesDummyWithin` over arbitrary `ℕ → ℕ` call
schedules (`#11047`).

## Model and scope

* Lives in CSLib's statistical, static-corruption (`C : Finset (Fin n)`), fixed-`n`-party,
  call-bounded shared-setup port model (`Machine.IsBounded` and `OracleComp.IsQueryBounded` charge
  `1` per external oracle query and private random sample; local computation and runtime are not
  tracked, and dynamic allocation remains open in `#6043` / `#11047`).
* Every concrete theorem avoids `Polynomial` budget requirements:
  `authCompSim_indistinguishableWithin` uses `gCompSimBound (qD κ) (qA κ)` and
  `ucAbsorbBound qZ (qA κ)`, `authCompose_dummy_indistinguishableWithin` and
  `authCompose_indistinguishableWithin` require only `Disjoint D E` (or sibling `SessionPath`
  branches in `authCompose_children_indistinguishableWithin`), and
  `authApplication_indistinguishableWithin` specializes `outside D owner C` to `.environment`
  without call overhead.

## Main definitions

* `Cslib.Crypto.Protocols.UC.GlobalPort.AuthTest`: concrete distinguisher bundle
  `(corrupted, env, aux)` with `env` restricted to `Inside (outside D owner corrupted) B`.
* `Cslib.Crypto.Protocols.UC.GlobalPort.authWithinCalls`: concrete total-call budget predicate on
  `AuthTest`.
* `Cslib.Crypto.Protocols.UC.GlobalPort.authGame`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.authDummyGame`: `Game` adapters for authenticated
  shared-setup execution.
* `Cslib.Crypto.Protocols.UC.GlobalPort.appTest`: embeds a raw-setup `GlobalTest` into the
  `.environment`-stamped setup view.
* `Cslib.Crypto.Protocols.UC.GlobalPort.authCompSim`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.authHybridSim`: scoped black-box and composition
  simulators preserving delegated corruption access.

## Main results

* `Cslib.Crypto.Protocols.UC.GlobalPort.routeAccess_isBounded`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.bindTarget_inside_queriesSatisfy`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.bindEnv_outside_queriesSatisfy`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.isPPT_bindEnv`: pointwise call-budget,
  direct-origin view preservation, and strict-PPT preservation laws.
* `Cslib.Crypto.Protocols.UC.GlobalPort.authCompSim_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.authCompose_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.authCompose_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.authCompose_children_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.authTrans_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.authApplication_indistinguishableWithin`: concrete
  simulation, composition, transitivity, and application-boundary transfers over arbitrary `ℕ → ℕ`
  call budgets.
* `Cslib.Crypto.Protocols.UC.GlobalPort.authEmulatesDummyWithin_to_game`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.authEmulatesDummyWithin_of_game`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.authEmulatesWithin_to_game`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.authEmulatesWithin_of_game`: bridges with
  `AuthEmulatesDummyWithin` and `AuthEmulatesWithin`.
* `Cslib.Crypto.Protocols.UC.GlobalPort.not_authIndistinguishableWithin_stampedCoinSetup`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.not_authCompose_indistinguishableWithin_overlap`: sharp
  concrete separations for global-setup non-programmability (`1 / 2` at `qZ = 2`) and overlapping
  parent/child reservations (`1` at `qZ = 1` when `¬ Disjoint D E`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.GlobalPort

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open scoped NNReal ENNReal

variable {I Q : Type} {B : Q → Type} {D E : Set I}
variable {n : ℕ} {In Out X Y U V U' V' NQ NR AQ AR : Type}

/-! ### Concrete authenticated-view game adapters and call-origin invariants -/

/-- A concrete authenticated shared-setup UC distinguisher bundle fixing the static corruption set
`corrupted`, environment `env` restricted to `Inside (outside D owner corrupted) B`, and auxiliary
input `aux`. -/
structure AuthTest (n : ℕ) (In Out AQ AR : Type) {I Q : Type} (B : Q → Type)
    (D : Set I) (owner : I → Option (Fin n)) : Type 1 where
  /-- Static corruption set `C`. -/
  corrupted : Finset (Fin n)
  /-- Interactive environment restricted to allowed outside/corrupted positions. -/
  env : GlobalEnvironment n In Out AQ AR (Inside (outside D owner corrupted) B)
  /-- Auxiliary input string passed to `env`. -/
  aux : List Bool

/-- Concrete total-call budget predicate on `AuthTest`: at security parameter `κ`,
`test.env κ test.aux` satisfies `OracleComp.IsQueryBounded · qZ`, charging `1` per external oracle
query and private random sample. -/
@[expose] def authWithinCalls (owner : I → Option (Fin n)) (κ qZ : ℕ)
    (test : AuthTest n In Out AQ AR B D owner) : Prop :=
  OracleComp.IsQueryBounded (test.env κ test.aux) qZ

/-- `Game` view of an authenticated global-setup execution with protocol `π` bound to `D`. -/
@[expose] noncomputable def authGame (owner : I → Option (Fin n))
    (G : GlobalSetup (Stamped I B)) (π : GlobalProtocol n X Y U V (Inside D B))
    (A : GlobalExecAdversary n X Y U V AQ AR (Stamped I B))
    (test : AuthTest n X Y AQ AR B D owner) (κ : ℕ) : Game :=
  gGame G (bindTarget (inside D) π) A
    ⟨test.corrupted, bindEnv (install (outside D owner test.corrupted)) test.env, test.aux⟩ κ

/-- `Game` view of an authenticated global-setup execution against `gDummyAdversary`. -/
@[expose] noncomputable def authDummyGame (owner : I → Option (Fin n))
    (G : GlobalSetup (Stamped I B)) (π : GlobalProtocol n X Y U V (Inside D B)) :
    AuthTest n X Y (RoutedNetQ n X U) (RoutedNetR Y V) B D owner → ℕ → Game :=
  authGame owner G π (gDummyAdversary n _ _ _)

/-- Embed a raw-setup `GlobalTest` into the `.environment`-stamped setup view for application
executions. -/
@[expose] def appTest {n : ℕ} {In Out AQ AR I Q : Type} {B : Q → Type}
    (test : GlobalTest n In Out AQ AR B) : GlobalTest n In Out AQ AR (Stamped I B) :=
  ⟨test.corrupted, bindEnv (Prod.mk .environment) test.env, test.aux⟩

/-- Pointwise-at-`(κ, C)` call budget preservation for `routeAccess`: installing authorized caller
stamps adds zero oracle-query or sampling overhead. -/
theorem routeAccess_isBounded {owner : I → Option (Fin n)}
    {A : ScopedAdv D owner AQ AR NQ NR B} {κ q : ℕ} {C : Finset (Fin n)}
    (h : (A κ C).IsBounded q) : (routeAccess A κ C).IsBounded q :=
  bindAdv_isBounded (B := Stamped I B) (install (access D owner C)) h

/-- Every direct setup call emitted by `bindTarget (inside D) π` carries a `.component i` caller
origin with `i ∈ D`, preserving the protocol reservation on every activation and state. -/
theorem bindTarget_inside_queriesSatisfy (π : GlobalProtocol n X Y U V (Inside D B))
    (κ : ℕ) (C : Finset (Fin n)) (q : (Fin n × X) ⊕ U)
    (s : (bindTarget (B := Stamped I B) (inside D) π κ C).State) :
    ProbOracleComp.QueriesSatisfy (fun r : Caller I × Q => ∃ i ∈ D, r.1 = .component i)
      (((bindTarget (B := Stamped I B) (inside D) π κ C).handle q).run s) := by
  dsimp only [bindTarget]
  apply ProbOracleComp.queriesSatisfy_simulate
  rintro ⟨⟨i, hi⟩, x⟩
  exact ProbOracleComp.QueriesSatisfy.query ⟨i, hi, rfl⟩

/-- Every direct setup call emitted by `bindEnv (install (outside D owner C)) Z` carries a caller
origin in `outside D owner C`, leaving execution calls unrestricted. -/
theorem bindEnv_outside_queriesSatisfy {owner : I → Option (Fin n)}
    (C : Finset (Fin n)) (Z : GlobalEnvironment n In Out AQ AR (Inside (outside D owner C) B))
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (fun r : Caller I × Q => r.1 ∈ outside D owner C))
      (bindEnv (B := Stamped I B) (install (outside D owner C)) Z κ z) := by
  apply ProbOracleComp.QueriesSatisfy.mono (queriesSatisfy_rename (B := Stamped I B)
    (install (outside D owner C)) (Z κ z))
  rintro (u | r) h
  · trivial
  · obtain ⟨⟨c, x⟩, rfl⟩ := h
    exact c.property

/-- Binding `.environment` into a raw `GlobalTest` preserves any `gWithinCalls` query budget. -/
theorem gWithinCalls_appTest {κ qZ : ℕ} {test : GlobalTest n In Out AQ AR B}
    (h : gWithinCalls κ qZ test) : gWithinCalls κ qZ (appTest (I := I) test) :=
  bindEnv_isQueryBounded (B := Stamped I B) (Prod.mk .environment) h

/-- Definitional bridge equating `authGame` distinguishing advantage to `gAdvantage`. -/
theorem authGame_advantage_eq {owner : I → Option (Fin n)}
    (G : GlobalSetup (Stamped I B))
    (π : GlobalProtocol n X Y U V (Inside D B))
    (φ : GlobalProtocol n X Y U' V' (Inside D B))
    (A : GlobalExecAdversary n X Y U V AQ AR (Stamped I B))
    (S : GlobalExecAdversary n X Y U' V' AQ AR (Stamped I B))
    (test : AuthTest n X Y AQ AR B D owner) (κ : ℕ) :
    Game.advantage (authGame owner G π A test κ) (authGame owner G φ S test κ) =
      gAdvantage G (bindTarget (inside D) π) (bindTarget (inside D) φ) A S
        test.corrupted (bindEnv (install (outside D owner test.corrupted)) test.env) κ test.aux :=
  rfl

section BindEnvPPT

open Cslib.Probability Turing.MultiTapeTM

private def sumRightPortMap {ιL ιJ ιK : Type} {L : ιL → Type} {J : ιJ → Type} {K : ιK → Type}
    (iL : WordInterface L) {iJ : WordInterface J} {iK : WordInterface K}
    (m : WordInterface.PortMap iJ iK) :
    WordInterface.PortMap (iL.sum iJ) (iL.sum iK) where
  queryMap
    | .inl l => .inl l
    | .inr j => .inr (m.queryMap j)
  replyBack
    | .inl _, r => r
    | .inr j, r => m.replyBack j r
  channelMap
    | .inl c => .inl c
    | .inr c => .inr (m.channelMap c)
  wordMap := Sum.elim (fun _ w => w) m.wordMap
  replyMap := Sum.elim (fun _ w => w) m.replyMap
  channelMap_channel
    | .inl _ => rfl
    | .inr j => congrArg Sum.inr (m.channelMap_channel j)
  wordMap_request
    | .inl _ => rfl
    | .inr j => m.wordMap_request j
  decodeReply_replyMap
    | .inl _, _ => rfl
    | .inr j, w => m.decodeReply_replyMap j w
  wordMap_poly := by
    simpa only [WordInterface.sum] using
      WordInterface.computable_sum_channel_word
        (ComputableInPolyTime.snd (encFinite iL.Channel) encBits) m.wordMap_poly
  replyMap_poly := by
    simpa only [WordInterface.sum] using
      WordInterface.computable_sum_channel_word
        (ComputableInPolyTime.snd (encFinite iL.Channel) encBits) m.replyMap_poly

/-- Binding a global-setup view `f` through a polynomial-time `WordInterface.PortMap` with a
polynomial-time reply-length shift preserves `GlobalEnvironment.IsPPT`. -/
theorem isPPT_bindEnv {n : ℕ} {In Out AdvQ AdvR Q R : Type} {B : R → Type}
    {f : Q → R} {Z : GlobalEnvironment n In Out AdvQ AdvR (fun x => B (f x))}
    {party : WordPort (Fin n × In) (Option Out)} {adv : WordPort AdvQ AdvR}
    {iQ : WordInterface (fun x => B (f x))} {iR : WordInterface B}
    (m : WordInterface.PortMap iQ iR) (hm_query : m.queryMap = f)
    (hm_reply : ∀ q (r : B (m.queryMap q)), HEq (m.replyBack q r) r)
    {cap : ℕ → ℕ} (hcap_poly : ComputableInPolyTime cap encUnary encUnary)
    (hfit : ∀ c w b, (m.replyMap c (List.take b w)).length ≤ cap b)
    (hZ : Z.IsPPT party adv iQ) :
    (bindEnv (B := B) f Z).IsPPT party adv iR := by
  let pm := sumRightPortMap (WordInterface.exec party adv) m
  let shift (e : EnvParam) : EnvParam :=
    ⟨e.secParam, max e.replyBound (cap e.replyBound), e.aux⟩
  have hshift : ComputableInPolyTime shift encEnvParam encEnvParam := by
    have : ∀ e : EnvParam, shift e = EnvParam.mk e.secParam
        (Nat.max e.replyBound (cap e.replyBound)) e.aux := fun _ => rfl
    realize_ppt
  have hZ' : IsOraclePPTOn (Operation := ((WordInterface.exec party adv).sum iQ).Channel)
      encEnvParam encBool
      (fun e => ProbOracleComp.lowerWith ((WordInterface.exec party adv).sum iQ)
        (max e.replyBound (cap e.replyBound)) (Z e.secParam e.aux)) :=
    hZ.preprocess hshift
  have hfit' : ∀ e : EnvParam,
      ∀ c : ((WordInterface.exec party adv).sum iQ).Channel, ∀ w : List Bool,
        (pm.replyMap c (List.take e.replyBound w)).length ≤
          max e.replyBound (cap e.replyBound) := by
    intro e c w
    cases c with
    | inl _ =>
      exact (List.length_take_le _ _).trans (le_max_left _ _)
    | inr cQ =>
      exact (hfit cQ w e.replyBound).trans (le_max_right _ _)
  refine (WordInterface.isOraclePPTOn_lowerWith_adapt pm hZ' (by realize_ppt) hfit').congr
    fun e _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _
      (ProbOracleComp.simulate (((WordInterface.exec party adv).sum iR).lowerQuery e.replyBound)
        p) _) ?_
  dsimp only [bindEnv, rename]
  rw [WordInterface.PortMap.adapt, ProbOracleComp.simulate, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.substitute_eq_interpret]
  refine congrArg (OracleComp.interpret · (Z e.secParam e.aux)) (funext fun q => ?_)
  rcases q with k | (l | q)
  · rfl
  · rfl
  · simp only [OracleComp.sumHandler, pm, sumRightPortMap, onRight]
    have haux : ∀ (g : Q → R) (rb : ∀ q, B (g q) → B (f q)),
        g = f → (∀ q x, HEq (rb q x) x) →
        ∀ q, (Functor.map (f := ProbOracleComp (execSpec n In Out AdvQ AdvR ⊕ₒ B))
          (rb q) (ProbOracleComp.query (spec := execSpec n In Out AdvQ AdvR ⊕ₒ B)
            (.inr (g q)))) =
          ProbOracleComp.query (spec := execSpec n In Out AdvQ AdvR ⊕ₒ B) (.inr (f q)) := by
      rintro g rb rfl hrb q
      rw [show rb q = id from funext fun x => eq_of_heq (hrb q x), id_map]
    exact haux m.queryMap m.replyBack hm_query hm_reply q

end BindEnvPPT

/-! ### Concrete black-box simulation, composition, transitivity, and application boundary -/

private def accessToOutside (D : Set I) (owner : I → Option (Fin n)) (C : Finset (Fin n)) :
    ↥(access D owner C) × Q → ↥(outside D owner C) × Q :=
  Prod.map (Set.inclusion (by
    rintro (_ | _ | i) h
    · exact False.elim h
    · trivial
    · exact fun _ => h.2)) id

private def widenOutside (D E : Set I) (owner : I → Option (Fin n)) (C : Finset (Fin n)) :
    ↥(outside (D ∪ E) owner C) × Q → ↥(outside D owner C) × Q :=
  Prod.map (Set.inclusion (by
    rintro (_ | _ | i) h
    · exact h
    · exact h
    · exact fun hd => h (Or.inl hd))) id

private def sibling_conc (h : Disjoint D E) (owner : I → Option (Fin n)) (C : Finset (Fin n))
    (r : E × Q) : ↥(outside D owner C) × Q :=
  (⟨.component r.1, fun hd => False.elim (Set.disjoint_left.mp h hd r.1.property)⟩, r.2)

/-- Scoped black-box simulator compiler preserving delegated corruption access under `D`. -/
@[expose] def authCompSim {owner : I → Option (Fin n)}
    (S_D : ScopedAdv D owner (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') B)
    (A : ScopedAdv D owner AQ AR (RoutedNetQ n X U) (RoutedNetR Y V) B) :
    ScopedAdv D owner AQ AR (RoutedNetQ n X U') (RoutedNetR Y V') B :=
  fun κ C => gCompSim (fun k _ => S_D k C) (fun k _ => A k C) κ C

/-- Scoped hybrid-composition simulator lifting a child simulator from `D` to `D ∪ E`. -/
@[expose] def authHybridSim (D E : Set I) (owner : I → Option (Fin n))
    (S_D : ScopedAdv D owner (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') B) :
    ScopedAdv (D ∪ E) owner
      (RoutedNetQ n In (NQ ⊕ RoutedNetQ n X U)) (RoutedNetR Out (NR ⊕ RoutedNetR Y V))
      (RoutedNetQ n In (NQ ⊕ RoutedNetQ n X U')) (RoutedNetR Out (NR ⊕ RoutedNetR Y V')) B :=
  fun κ C =>
    let f : ↥(access D owner C) × Q → ↥(access (D ∪ E) owner C) × Q :=
      Prod.map (Set.inclusion (by
        rintro (_ | _ | i) h
        · exact h
        · exact h
        · exact ⟨Or.inl h.1, h.2⟩)) (id : Q → Q)
    gHybridSim (bindAdv (B := Inside (access (D ∪ E) owner C) B) f (fun k _ => S_D k C)) κ C

private def authAbsorbTest {owner : I → Option (Fin n)}
    (A : ScopedAdv D owner AQ AR (RoutedNetQ n X U) (RoutedNetR Y V) B)
    (test : AuthTest n X Y AQ AR B D owner) :
    AuthTest n X Y (RoutedNetQ n X U) (RoutedNetR Y V) B D owner :=
  let A_out : GlobalAdversary n AQ AR (RoutedNetQ n X U) (RoutedNetR Y V)
      (Inside (outside D owner test.corrupted) B) :=
    bindAdv (B := Inside (outside D owner test.corrupted) B)
      (accessToOutside D owner test.corrupted) (fun k _ => A k test.corrupted)
  ⟨test.corrupted, gAbsorbAdversary test.corrupted A_out test.env, test.aux⟩

private def authAbsorbHybridTest {owner : I → Option (Fin n)} (hd : Disjoint D E)
    (ρ : GlobalHybridProtocol n In Out NQ NR X Y (Inside E B))
    (test : AuthTest n In Out
      (RoutedNetQ n In (NQ ⊕ RoutedNetQ n X U))
      (RoutedNetR Out (NR ⊕ RoutedNetR Y V)) B (D ∪ E) owner) :
    AuthTest n X Y (RoutedNetQ n X U) (RoutedNetR Y V) B D owner :=
  let ho := bindOuter (B := Inside (outside D owner test.corrupted) B)
    (sibling_conc hd owner test.corrupted) ρ
  let Z_out := bindEnv (B := Inside (outside D owner test.corrupted) B)
    (widenOutside D E owner test.corrupted) test.env
  ⟨test.corrupted, gAbsorbHybrid test.corrupted ho Z_out, test.aux⟩

/-- Concrete black-box dummy-to-general compiler with authenticated setup positions: for arbitrary
`ℕ → ℕ` call schedules `qD` and `qA`, `authCompSim S_D A` has budget `gCompSimBound (qD κ) (qA κ)`
and concrete distinguishing error `fun κ qZ => ε κ (ucAbsorbBound qZ (qA κ))`. -/
theorem authCompSim_indistinguishableWithin {owner : I → Option (Fin n)}
    {G : GlobalSetup (Stamped I B)}
    {π : GlobalProtocol n X Y U V (Inside D B)}
    {φ : GlobalProtocol n X Y U' V' (Inside D B)}
    {S_D : ScopedAdv D owner (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') B}
    {qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (authDummyGame owner G π)
      (authGame owner G φ (routeAccess S_D)) (authWithinCalls owner) ε)
    (A : ScopedAdv D owner AQ AR (RoutedNetQ n X U) (RoutedNetR Y V) B)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    (∀ κ C, (authCompSim S_D A κ C).IsBounded (gCompSimBound (qD κ) (qA κ))) ∧
      Game.IndistinguishableWithin
        (authGame owner G π (routeAccess A))
        (authGame owner G φ (routeAccess (authCompSim S_D A)))
        (authWithinCalls owner) (fun κ qZ => ε κ (ucAbsorbBound qZ (qA κ))) := by
  refine ⟨fun κ C => ?_, fun κ qZ test hZ => ?_⟩
  · exact gCompSim_isBounded_at (S_D := fun k _ => S_D k C) (A := fun k _ => A k C)
      (fun _ => hSD κ C) (fun _ => hA κ C) C
  · have hA_out : (bindAdv (B := Inside (outside D owner test.corrupted) B)
        (accessToOutside D owner test.corrupted) (fun k _ => A k test.corrupted)
        κ test.corrupted).IsBounded (qA κ) :=
      bindAdv_isBounded (B := Inside (outside D owner test.corrupted) B)
        (accessToOutside D owner test.corrupted) (hA κ test.corrupted)
    have hZabs :
        authWithinCalls owner κ (ucAbsorbBound qZ (qA κ)) (authAbsorbTest A test) :=
      gAbsorbAdversary_isBounded_at test.corrupted hA_out hZ
    have ht := hReal κ (ucAbsorbBound qZ (qA κ)) (authAbsorbTest A test) hZabs
    rw [authDummyGame, authGame_advantage_eq] at ht
    erw [← gAbsorbAdversary_bind, bindAdv_comp] at ht
    have he : routeAccess.atSet (authCompSim S_D A) test.corrupted =
        gCompSim (routeAccess.atSet S_D test.corrupted) (routeAccess.atSet A test.corrupted) :=
      bindAdv_gCompSim (B := Stamped I B) (install (access D owner test.corrupted))
        (fun k _ => S_D k test.corrupted) (fun k _ => A k test.corrupted)
    rw [authGame_advantage_eq]
    change gAdvantage G _ _ (routeAccess.atSet A test.corrupted)
      (routeAccess.atSet (authCompSim S_D A) test.corrupted) test.corrupted _ κ test.aux ≤ _
    rw [he, gAdvantage_gCompSim]
    exact ht

/-- Concrete single-session shared-setup EUC composition for dummy-adversary realizations under
disjoint authenticated reservations `Disjoint D E`: `authHybridSim` has budget `qD κ + 1` and
absorbed call budget `ucAbsorbBound qZ (qρ κ)`. -/
theorem authCompose_dummy_indistinguishableWithin {owner : I → Option (Fin n)}
    {G : GlobalSetup (Stamped I B)}
    {ρ : GlobalHybridProtocol n In Out NQ NR X Y (Inside E B)}
    {π : GlobalProtocol n X Y U V (Inside D B)}
    {φ : GlobalProtocol n X Y U' V' (Inside D B)}
    {S_D : ScopedAdv D owner (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') B}
    {qρ qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hd : Disjoint D E)
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (authDummyGame owner G π)
      (authGame owner G φ (routeAccess S_D)) (authWithinCalls owner) ε) :
    (∀ κ C, (authHybridSim (In := In) (Out := Out) (NQ := NQ) (NR := NR)
        D E owner S_D κ C).IsBounded (qD κ + 1)) ∧
      Game.IndistinguishableWithin
        (authDummyGame owner G (GlobalPort.compose ρ π))
        (authGame owner G (GlobalPort.compose ρ φ) (routeAccess (authHybridSim D E owner S_D)))
        (authWithinCalls owner) (fun κ qZ => ε κ (ucAbsorbBound qZ (qρ κ))) := by
  refine ⟨fun κ C => ?_, fun κ qZ test hZ => ?_⟩
  · let f : ↥(access D owner C) × Q → ↥(access (D ∪ E) owner C) × Q :=
      Prod.map (Set.inclusion (by
        rintro (_ | _ | i) h
        · exact h
        · exact h
        · exact ⟨Or.inl h.1, h.2⟩)) (id : Q → Q)
    dsimp only [authHybridSim]
    exact gHybridSim_isBounded_at (S := fun k _ => bindAdv (B := Inside (access (D ∪ E) owner C) B)
      f (fun k' _ => S_D k' C) k C) (fun _ =>
        bindAdv_isBounded (B := Inside (access (D ∪ E) owner C) B) f (hSD κ C)) C
  · have ho : (bindOuter (B := Inside (outside D owner test.corrupted) B)
        (sibling_conc hd owner test.corrupted) ρ κ test.corrupted).IsBounded (qρ κ) :=
      bindOuter_isBounded (sibling_conc hd owner test.corrupted) (hρ κ test.corrupted)
    have hz : OracleComp.IsQueryBounded (bindEnv (B := Inside (outside D owner test.corrupted) B)
        (widenOutside D E owner test.corrupted) test.env κ test.aux) qZ :=
      bindEnv_isQueryBounded (widenOutside D E owner test.corrupted) hZ
    have hZabs : authWithinCalls owner κ (ucAbsorbBound qZ (qρ κ))
        (authAbsorbHybridTest hd ρ test) :=
      gAbsorbHybrid_isBounded_at test.corrupted ho hz
    have ht := hReal κ (ucAbsorbBound qZ (qρ κ)) (authAbsorbHybridTest hd ρ test) hZabs
    rw [authDummyGame, authGame_advantage_eq] at ht
    erw [← gAbsorbHybrid_bind, bindOuter_comp, bindEnv_comp] at ht
    have he : routeAccess.atSet
          (authHybridSim (In := In) (Out := Out) (NQ := NQ) (NR := NR) D E owner S_D)
          test.corrupted =
        gHybridSim (In := In) (Out := Out) (NetQ := NQ) (NetR := NR)
          (routeAccess.atSet S_D test.corrupted) := by
      let f : ↥(access D owner test.corrupted) × Q → ↥(access (D ∪ E) owner test.corrupted) × Q :=
        Prod.map (Set.inclusion (by
          rintro (_ | _ | i) h
          · exact h
          · exact h
          · exact ⟨Or.inl h.1, h.2⟩)) (id : Q → Q)
      let T : GlobalAdversary n (RoutedNetQ n X U) (RoutedNetR Y V)
          (RoutedNetQ n X U') (RoutedNetR Y V') (Inside (access (D ∪ E) owner test.corrupted) B) :=
        bindAdv (B := Inside (access (D ∪ E) owner test.corrupted) B)
          f (fun k _ => S_D k test.corrupted)
      change bindAdv (B := Stamped I B) (install (access (D ∪ E) owner test.corrupted))
        (gHybridSim (In := In) (Out := Out) (NetQ := NQ) (NetR := NR) T) = _
      erw [bindAdv_gHybridSim]
      dsimp only [T]
      erw [bindAdv_comp]
      rfl
    rw [authDummyGame, authGame_advantage_eq]
    change gAdvantage G _ _ (gDummyAdversary n _ _ _)
      (routeAccess.atSet
        (authHybridSim (In := In) (Out := Out) (NQ := NQ) (NR := NR) D E owner S_D)
        test.corrupted)
      test.corrupted _ κ test.aux ≤ _
    unfold GlobalPort.compose
    erw [bindTarget_gCompose, bindTarget_gCompose, he, gAdvantage_gCompose,
      bindOuter_comp, bindTarget_comp, bindTarget_comp]
    exact ht

/-- Concrete single-session shared-setup EUC composition for arbitrary concrete adversaries `A` of
budget `qA : ℕ → ℕ` under disjoint authenticated reservations `Disjoint D E`. -/
theorem authCompose_indistinguishableWithin {owner : I → Option (Fin n)}
    {G : GlobalSetup (Stamped I B)}
    {ρ : GlobalHybridProtocol n In Out NQ NR X Y (Inside E B)}
    {π : GlobalProtocol n X Y U V (Inside D B)}
    {φ : GlobalProtocol n X Y U' V' (Inside D B)}
    {S_D : ScopedAdv D owner (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') B}
    {qρ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hd : Disjoint D E)
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (authDummyGame owner G π)
      (authGame owner G φ (routeAccess S_D)) (authWithinCalls owner) ε)
    (A : ScopedAdv (D ∪ E) owner AQ AR
      (RoutedNetQ n In (NQ ⊕ RoutedNetQ n X U)) (RoutedNetR Out (NR ⊕ RoutedNetR Y V)) B)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    let S_out := authCompSim (authHybridSim D E owner S_D) A
    (∀ κ C, (S_out κ C).IsBounded (gCompSimBound (qD κ + 1) (qA κ))) ∧
      Game.IndistinguishableWithin
        (authGame owner G (GlobalPort.compose ρ π) (routeAccess A))
        (authGame owner G (GlobalPort.compose ρ φ) (routeAccess S_out))
        (authWithinCalls owner)
        (fun κ qZ => ε κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))) :=
  let ⟨hHD, hIndD⟩ := authCompose_dummy_indistinguishableWithin hρ hd hSD hReal
  authCompSim_indistinguishableWithin hHD hIndD A hA

/-- Concrete single-session authenticated composition when child and parent reservations map into
distinct sibling subtrees of a `SessionPath`. -/
theorem authCompose_children_indistinguishableWithin {Root Label : Type}
    {p : SessionPath Root Label} {i j : Label} {owner : I → Option (Fin n)}
    {G : GlobalSetup (Stamped I B)}
    {ρ : GlobalHybridProtocol n In Out NQ NR X Y (Inside E B)}
    {π : GlobalProtocol n X Y U V (Inside D B)}
    {φ : GlobalProtocol n X Y U' V' (Inside D B)}
    {S_D : ScopedAdv D owner (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') B}
    {qρ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (path : I → SessionPath Root Label) (hne : i ≠ j)
    (hd : Set.MapsTo path D (p.child i).subtree)
    (he : Set.MapsTo path E (p.child j).subtree)
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (authDummyGame owner G π)
      (authGame owner G φ (routeAccess S_D)) (authWithinCalls owner) ε)
    (A : ScopedAdv (D ∪ E) owner AQ AR
      (RoutedNetQ n In (NQ ⊕ RoutedNetQ n X U)) (RoutedNetR Out (NR ⊕ RoutedNetR Y V)) B)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    let S_out := authCompSim (authHybridSim D E owner S_D) A
    (∀ κ C, (S_out κ C).IsBounded (gCompSimBound (qD κ + 1) (qA κ))) ∧
      Game.IndistinguishableWithin
        (authGame owner G (GlobalPort.compose ρ π) (routeAccess A))
        (authGame owner G (GlobalPort.compose ρ φ) (routeAccess S_out))
        (authWithinCalls owner)
        (fun κ qZ => ε κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))) :=
  authCompose_indistinguishableWithin hρ
    (Set.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp (p.disjoint_children hne) (hd hx) (he hy))
    hSD hReal A hA

/-- Concrete transitivity under a common authenticated reservation `D`. -/
theorem authTrans_indistinguishableWithin {owner : I → Option (Fin n)}
    {G : GlobalSetup (Stamped I B)}
    {π : GlobalProtocol n X Y U V (Inside D B)}
    {φ : GlobalProtocol n X Y U' V' (Inside D B)}
    {ψ : GlobalProtocol n X Y NQ NR (Inside D B)}
    {A : GlobalExecAdversary n X Y U V AQ AR (Stamped I B)}
    {S₁ : GlobalExecAdversary n X Y U' V' AQ AR (Stamped I B)}
    {S₂ : GlobalExecAdversary n X Y NQ NR AQ AR (Stamped I B)}
    {ε₁ ε₂ : ℕ → ℕ → ℝ≥0}
    (h₁ : Game.IndistinguishableWithin
      (authGame owner G π A) (authGame owner G φ S₁) (authWithinCalls owner) ε₁)
    (h₂ : Game.IndistinguishableWithin
      (authGame owner G φ S₁) (authGame owner G ψ S₂) (authWithinCalls owner) ε₂) :
    Game.IndistinguishableWithin
      (authGame owner G π A) (authGame owner G ψ S₂) (authWithinCalls owner)
      (fun κ qZ => ε₁ κ qZ + ε₂ κ qZ) :=
  fun κ qZ test hZ =>
    (Game.advantage_triangle _ (authGame owner G φ S₁ test κ) _).trans
      (add_le_add (h₁ κ qZ test hZ) (h₂ κ qZ test hZ))

/-- Specialize concrete authenticated indistinguishability to an external application environment
restricted to `Caller.environment`, preserving the environment query budget with zero overhead. -/
theorem authApplication_indistinguishableWithin {owner : I → Option (Fin n)}
    {G : GlobalSetup (Stamped I B)}
    {π : GlobalProtocol n X Y U V (Inside D B)}
    {φ : GlobalProtocol n X Y U' V' (Inside D B)}
    {A : ScopedAdv D owner AQ AR (RoutedNetQ n X U) (RoutedNetR Y V) B}
    {S : ScopedAdv D owner AQ AR (RoutedNetQ n X U') (RoutedNetR Y V') B}
    {ε : ℕ → ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (authGame owner G π (routeAccess A))
      (authGame owner G φ (routeAccess S)) (authWithinCalls owner) ε) :
    Game.IndistinguishableWithin
      (fun test κ => gGame G (bindTarget (inside D) π) (routeAccess A) (appTest test) κ)
      (fun test κ => gGame G (bindTarget (inside D) φ) (routeAccess S) (appTest test) κ)
      gWithinCalls ε := by
  intro κ qZ test hZ
  let Z_out : GlobalEnvironment n X Y AQ AR (Inside (outside D owner test.corrupted) B) :=
    bindEnv (B := Inside (outside D owner test.corrupted) B)
      (Prod.mk ⟨.environment, trivial⟩) test.env
  have hZ_out : authWithinCalls owner κ qZ ⟨test.corrupted, Z_out, test.aux⟩ :=
    bindEnv_isQueryBounded (B := Inside (outside D owner test.corrupted) B)
      (Prod.mk ⟨.environment, trivial⟩) hZ
  have ht := h κ qZ ⟨test.corrupted, Z_out, test.aux⟩ hZ_out
  erw [authGame_advantage_eq, bindEnv_comp (B := Stamped I B)
    (install (outside D owner test.corrupted)) (Prod.mk ⟨.environment, trivial⟩) test.env] at ht
  exact ht

/-! ### Compatibility bridges with `AuthEmulatesDummyWithin` and `AuthEmulatesWithin` -/

/-- Every `AuthEmulatesDummyWithin` witness yields concrete dummy-adversary
`Game.IndistinguishableWithin` security over `authWithinCalls`. -/
theorem authEmulatesDummyWithin_to_game {owner : I → Option (Fin n)}
    {G : GlobalSetup (Stamped I B)}
    {π : GlobalProtocol n X Y U V (Inside D B)}
    {φ : GlobalProtocol n X Y U' V' (Inside D B)}
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : AuthEmulatesDummyWithin G owner π φ pD ε) :
    ∃ S_D : ScopedAdv D owner (RoutedNetQ n X U) (RoutedNetR Y V)
        (RoutedNetQ n X U') (RoutedNetR Y V') B,
      (∀ κ C, (S_D κ C).IsBounded (pD.eval κ)) ∧
        Game.IndistinguishableWithin
          (authDummyGame owner G π) (authGame owner G φ (routeAccess S_D))
          (authWithinCalls owner) (fun κ qZ => ε (Polynomial.C qZ) κ) := by
  obtain ⟨S_D, hS, hadv⟩ := h
  refine ⟨S_D, hS, fun κ qZ test hZ => ?_⟩
  let Z_fix : GlobalEnvironment n X Y (RoutedNetQ n X U) (RoutedNetR Y V)
      (Inside (outside D owner test.corrupted) B) := fun _ _ => test.env κ test.aux
  have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hZ
  rw [authDummyGame, authGame_advantage_eq]
  exact hadv test.corrupted Z_fix (Polynomial.C qZ) hZ_fix κ test.aux

/-- Lifting a concrete `authWithinCalls` dummy-adversary witness with polynomial simulator budget
back to `AuthEmulatesDummyWithin`. -/
theorem authEmulatesDummyWithin_of_game {owner : I → Option (Fin n)}
    {G : GlobalSetup (Stamped I B)}
    {π : GlobalProtocol n X Y U V (Inside D B)}
    {φ : GlobalProtocol n X Y U' V' (Inside D B)}
    {S_D : ScopedAdv D owner (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') B}
    {pD : Polynomial ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hS : S_D.PolyBounded pD)
    (hInd : Game.IndistinguishableWithin
      (authDummyGame owner G π) (authGame owner G φ (routeAccess S_D))
      (authWithinCalls owner) ε) :
    AuthEmulatesDummyWithin G owner π φ pD (fun pZ κ => ε κ (pZ.eval κ)) :=
  ⟨S_D, hS, fun C Z pZ hZ κ z => hInd κ (pZ.eval κ) ⟨C, Z, z⟩ (by exact hZ κ z)⟩

/-- Every `AuthEmulatesWithin` witness yields concrete `Game.IndistinguishableWithin` simulation
for every concrete scoped adversary `A` of budget `qA : ℕ → ℕ`. -/
theorem authEmulatesWithin_to_game {owner : I → Option (Fin n)}
    {G : GlobalSetup (Stamped I B)}
    {π : GlobalProtocol n X Y U V (Inside D B)}
    {φ : GlobalProtocol n X Y U' V' (Inside D B)}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : AuthEmulatesWithin G owner π φ g ε)
    (A : ScopedAdv D owner AQ AR (RoutedNetQ n X U) (RoutedNetR Y V) B)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    ∃ S : ScopedAdv D owner AQ AR (RoutedNetQ n X U') (RoutedNetR Y V') B,
      (∀ κ C, (S κ C).IsBounded (g.eval (κ + qA κ))) ∧
        Game.IndistinguishableWithin
          (authGame owner G π (routeAccess A))
          (authGame owner G φ (routeAccess S))
          (authWithinCalls owner) (fun κ qZ => ε (Polynomial.C (qA κ)) (Polynomial.C qZ) κ) := by
  let ex (κ : ℕ) :=
    h AQ AR (fun _ C => A κ C) (Polynomial.C (qA κ))
      fun _ C => by simpa only [Polynomial.eval_C] using hA κ C
  refine ⟨fun κ C => (ex κ).choose κ C, fun κ C => ?_, fun κ qZ test hZ => ?_⟩
  · obtain ⟨pS, hS, hSim, _⟩ := (ex κ).choose_spec
    have hle : pS.eval κ ≤ g.eval (κ + qA κ) := by
      simpa only [Polynomial.eval_C] using hSim κ
    exact (hS κ C).mono hle
  · obtain ⟨_, _, _, hbound⟩ := (ex κ).choose_spec
    let Z_fix : GlobalEnvironment n X Y AQ AR
        (Inside (outside D owner test.corrupted) B) := fun _ _ => test.env κ test.aux
    have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
      rw [Polynomial.eval_C]
      exact hZ
    rw [authGame_advantage_eq]
    dsimp only [gAdvantage, GlobalExec, gExecMachine]
    exact hbound test.corrupted Z_fix (Polynomial.C qZ) hZ_fix κ test.aux

/-- Lifting any concrete `authWithinCalls` simulator family with overhead `g.eval (κ + qA κ)` back
to `AuthEmulatesWithin`. -/
theorem authEmulatesWithin_of_game {owner : I → Option (Fin n)}
    {G : GlobalSetup (Stamped I B)}
    {π : GlobalProtocol n X Y U V (Inside D B)}
    {φ : GlobalProtocol n X Y U' V' (Inside D B)}
    {g : Polynomial ℕ} {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (h : ∀ (AQ AR : Type) (A : ScopedAdv D owner AQ AR (RoutedNetQ n X U) (RoutedNetR Y V) B)
      (qA : ℕ → ℕ), (∀ κ C, (A κ C).IsBounded (qA κ)) →
      ∃ S : ScopedAdv D owner AQ AR (RoutedNetQ n X U') (RoutedNetR Y V') B,
        (∀ κ C, (S κ C).IsBounded (g.eval (κ + qA κ))) ∧
          Game.IndistinguishableWithin
            (authGame owner G π (routeAccess A))
            (authGame owner G φ (routeAccess S)) (authWithinCalls owner) (ε qA)) :
    AuthEmulatesWithin G owner π φ g (fun pA pZ κ => ε (fun κ' => pA.eval κ') κ (pZ.eval κ)) := by
  intro AQ AR A pA hA
  obtain ⟨S, hS, hInd⟩ := h AQ AR A (fun κ => pA.eval κ) hA
  refine ⟨S, g.comp (Polynomial.X + pA), fun κ C => ?_, fun κ => ?_,
    fun C Z pZ hZ κ z => hInd κ (pZ.eval κ) ⟨C, Z, z⟩ (by exact hZ κ z)⟩
  · simpa only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] using hS κ C
  · simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, le_rfl]

/-! ### Sharp concrete separations: non-programmability and overlapping reservations -/

private noncomputable def stampedUniformCoin : PMF Bool :=
  (ProbComp.unifFin 1).eval.map (fun r => decide (r.val = 1))

private theorem stampedUniformCoin_apply (b : Bool) : stampedUniformCoin b = (1 / 2 : ℝ≥0∞) := by
  simp only [stampedUniformCoin, ProbComp.eval_unifFin, PMF.map_apply,
    Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [tsum_fintype, Fin.sum_univ_two]
  cases b <;> norm_num

/-- A shared single-bit global setup carrying authenticated `Caller I` stamps, ignoring the stamp
and returning the same immutable random bit to every caller. -/
@[expose] def stampedCoinSetup (I : Type) : GlobalSetup (Stamped I (fun _ : Unit => Bool)) :=
  fun _ => {
    State := Bool
    init := do
      let b ← ProbComp.unifFin 1
      return decide (b.val = 1)
    handle := fun _ s => pure (s, s) }

/-- Protocol bound to position `i ∈ D` that queries `stampedCoinSetup` directly and outputs the
global bit at party `0`. -/
@[expose] def stampedCoinReaderProto {D : Set I} (i : D) :
    GlobalProtocol 1 Unit Bool Unit Unit (Inside D (fun _ : Unit => Bool)) := fun _ _ => {
  State := Unit
  init := pure ()
  handle
    | .inl (_, _) => StateT.lift (some <$> ProbOracleComp.query (spec := Inside D _) (i, ()))
    | .inr _ => pure () }

/-- Ideal independent-coin protocol bound to `Inside D`. -/
@[expose] def stampedIndepCoinProto (D : Set I) :
    GlobalProtocol 1 Unit Bool Unit Unit (Inside D (fun _ : Unit => Bool)) :=
  fun κ C => {
    State := (indepCoinFunc.toGlobalProtocol κ C).State
    init := (indepCoinFunc.toGlobalProtocol κ C).init
    handle := fun q s => ((indepCoinFunc.toGlobalProtocol κ C).handle q).run s }

private def stampedCoinEnv (D : Set I) (owner : I → Option (Fin 1)) :
    GlobalEnvironment 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
      (Inside (outside D owner ∅) (fun _ : Unit => Bool)) := fun _ _ => do
  let pOut ← ProbOracleComp.query
    (spec := execSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) ⊕ₒ
      Inside (outside D owner ∅) (fun _ : Unit => Bool))
    (Sum.inl (Sum.inl ((0 : Fin 1), ())))
  let gBit ← ProbOracleComp.query
    (spec := execSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) ⊕ₒ
      Inside (outside D owner ∅) (fun _ : Unit => Bool))
    (Sum.inr (⟨.environment, trivial⟩, ()))
  return decide (pOut = some gBit)

private theorem stampedCoinEnv_withinCalls (D : Set I) (owner : I → Option (Fin 1)) (κ : ℕ) :
    authWithinCalls owner κ 2 (⟨∅, stampedCoinEnv D owner, []⟩ :
      AuthTest 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
        (fun _ : Unit => Bool) D owner) :=
  (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

private theorem eval_authDummy_stampedCoinReader (D : Set I) (i : D)
    (owner : I → Option (Fin 1)) (κ : ℕ) :
    (authDummyGame owner (stampedCoinSetup I) (stampedCoinReaderProto i)
      ⟨∅, stampedCoinEnv D owner, []⟩ κ) = PMF.pure true := by
  dsimp only [authDummyGame, authGame, gGame]
  rw [gExec_dummyAdversary, Machine.run, Machine.link, Machine.link]
  uc_norm [bindEnv, stampedCoinEnv, GlobalPort.rename, onRight, install,
    stampedCoinSetup, shareRight, routeCorrupt, bindTarget, stampedCoinReaderProto,
    inside, Finset.notMem_empty, ↓reduceIte, StateT.run, StateT.lift,
    StateT.map_apply, StateT.bind_apply, StateT.pure_apply,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_pure, decide_true, PMF.bind_const]

private theorem eval_auth_stampedIndepCoin_any (D : Set I) (owner : I → Option (Fin 1))
    (S : GlobalAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) (Stamped I (fun _ : Unit => Bool)))
    (κ : ℕ) :
    (authGame owner (stampedCoinSetup I) (stampedIndepCoinProto D) S
      ⟨∅, stampedCoinEnv D owner, []⟩ κ) =
      stampedUniformCoin.bind (fun c => stampedUniformCoin.map (fun r => decide (r = c))) := by
  let M := gExecMachine (stampedCoinSetup I)
    (bindTarget (inside D) (stampedIndepCoinProto D)) S κ ∅
  have hrunFrom (sS : (S κ ∅).State) (r c : Bool) :
      M.runFrom (bindEnv (install (outside D owner ∅)) (stampedCoinEnv D owner) κ []) ((sS, r), c) =
      pure (decide (r = c), ((sS, r), c)) := by
    have hq1 : (M.handle (Sum.inl (Sum.inl ((0 : Fin 1), ())))).run ((sS, r), c) =
        pure (some r, ((sS, r), c)) := by uc_norm [M, gExecMachine, Machine.comp, gLiftAdversary,
      shareRight, routeCorrupt, bindTarget, stampedIndepCoinProto,
      IdealFunctionality.toGlobalProtocol, indepCoinFunc, stampedCoinSetup, StateT.run, StateT.lift,
      bind_pure_comp, Finset.notMem_empty, ↓reduceIte, ProbOracleComp.simulate_pure]
    have hq2 : (M.handle (Sum.inr (.environment, ()))).run ((sS, r), c) =
        pure (c, ((sS, r), c)) := by
      uc_norm [M, gExecMachine, Machine.comp, gLiftAdversary, shareRight, routeCorrupt, bindTarget,
        stampedIndepCoinProto, IdealFunctionality.toGlobalProtocol, indepCoinFunc, stampedCoinSetup,
        StateT.run, StateT.lift, bind_pure_comp]
    dsimp only [bindEnv, stampedCoinEnv, GlobalPort.rename]
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_pure]
    dsimp only [onRight, install]
    erw [Machine.runFrom_bind, Machine.runFrom_query, hq1]
    uc_norm
    erw [hq2]
    uc_norm [Option.some.injEq]
  have hconst (rG rP : Fin 2) :
      (fun sS : (S κ ∅).State => PMF.map Prod.fst (Machine.closeEval (M.runFrom
        (bindEnv (install (outside D owner ∅)) (stampedCoinEnv D owner) κ [])
        ((sS, decide (rP.val = 1)), decide (rG.val = 1))))) =
      fun _ => PMF.pure (decide (decide (rP.val = 1) = decide (rG.val = 1))) := by
    funext sS
    erw [hrunFrom sS (decide (rP.val = 1)) (decide (rG.val = 1))]
    uc_norm
  dsimp only [authGame, gGame, GlobalExec]
  rw [Machine.eval_run_eq_bind_closeEval]
  simp only [M, gExecMachine, Machine.comp, shareRight, routeCorrupt, gLiftAdversary, bindTarget,
    stampedIndepCoinProto, IdealFunctionality.toGlobalProtocol, indepCoinFunc,
    stampedCoinSetup] at hconst ⊢
  simp only [stampedUniformCoin, pmf_norm]
  congr 1 with rG
  simp_rw [hconst rG, PMF.bind_const]
  simp only [PMF.map, Function.comp_def]

/-- **Sharp global-setup non-programmability separation (`1 / 2`):** even with authenticated
stamps and an unbounded simulator `S`, `stampedCoinReaderProto i` does not realize
`stampedIndepCoinProto D` against `stampedCoinSetup I` with concrete error `< 1 / 2` at call
budget `qZ = 2`. -/
theorem not_authIndistinguishableWithin_stampedCoinSetup {D : Set I} (i : D)
    (owner : I → Option (Fin 1))
    (S : GlobalAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) (Stamped I (fun _ : Unit => Bool)))
    {ε : ℕ → ℕ → ℝ≥0} (κ : ℕ) (hε : ε κ 2 < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (authDummyGame owner (stampedCoinSetup I) (stampedCoinReaderProto i))
      (authGame owner (stampedCoinSetup I) (stampedIndepCoinProto D) S)
      (authWithinCalls owner) ε := by
  intro hInd
  have hle := hInd κ 2 ⟨∅, stampedCoinEnv D owner, []⟩ (stampedCoinEnv_withinCalls D owner κ)
  rw [eval_authDummy_stampedCoinReader, eval_auth_stampedIndepCoin_any,
    Game.advantage_pure_true_left] at hle
  have hfalse : (stampedUniformCoin.bind (fun c =>
      stampedUniformCoin.map (fun r => decide (r = c)))) false = (1 / 2 : ℝ≥0∞) := by
    rw [PMF.bind_apply, tsum_bool]
    simp only [PMF.map_apply, tsum_bool, stampedUniformCoin_apply]
    simp only [decide_false, Bool.false_eq, decide_true, Bool.true_eq_false, ↓reduceIte,
      zero_add, add_zero]
    rw [show (1 / 2 : ℝ≥0∞) * (1 / 2) + (1 / 2) * (1 / 2) = (1 / 2 + 1 / 2) * (1 / 2) by ring,
      ENNReal.add_halves, one_mul]
  rw [Game.failProbability, hfalse, ← ENNReal.coe_le_coe,
    ENNReal.coe_toNNReal (by norm_num)] at hle
  exact not_lt_of_ge (ENNReal.coe_le_coe.mp (by simpa [ENNReal.coe_ofNat] using hle)) hε

/-- Stamped write-once flag setup on `Bool`: only `Caller.component false` can write (`true`) or
read the stored bit; all other callers (`.environment`, `.adversary`, `.component true`) receive
`false`. -/
@[expose] def tagFlagSetup : GlobalSetup (Stamped Bool (fun _ : Bool => Bool)) := fun _ => {
  State := Bool
  init := pure false
  handle := fun (c, isWrite) s =>
    if c = .component false then
      if isWrite then pure (true, true) else pure (s, s)
    else pure (false, s) }

/-- Real child protocol on `{false}` that sets the protected flag at `.component false`. -/
@[expose] def tagWriteProto :
    GlobalProtocol 1 Unit Bool Unit Unit (Inside ({false} : Set Bool) (fun _ : Bool => Bool)) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (_, _) => StateT.lift (do
          let _ ← ProbOracleComp.query
            (spec := Inside ({false} : Set Bool) _) (⟨false, rfl⟩, true)
          return some false)
      | .inr _ => pure () }

/-- Ideal child protocol on `{false}` that ignores the setup and outputs `false`. -/
@[expose] def tagIdleProto :
    GlobalProtocol 1 Unit Bool Unit Unit (Inside ({false} : Set Bool) (fun _ : Bool => Bool)) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (_, _) => pure (some false)
      | .inr _ => pure () }

/-- Outer hybrid protocol on `E` reading the protected flag at position `i : E`. When `i = false`
(`¬ Disjoint {false} E`), this observes `tagWriteProto`'s flag write. -/
@[expose] def tagReadHybrid (E : Set Bool) (i : E) :
    GlobalHybridProtocol 1 Unit Bool Unit Unit Unit Bool (Inside E (fun _ : Bool => Bool)) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (p, _) => StateT.lift (do
          let _ ← ProbOracleComp.query
            (spec := partySpec 1 Unit Bool ⊕ₒ Inside E (fun _ : Bool => Bool)) (.inl (p, ()))
          let flg ← ProbOracleComp.query
            (spec := partySpec 1 Unit Bool ⊕ₒ Inside E (fun _ : Bool => Bool)) (.inr (i, false))
          return some flg)
      | .inr _ => pure () }

private theorem tagWrite_handle_step (κ : ℕ) (C : Finset (Fin 1)) :
    ∀ q (s : Unit × Bool),
      (((shareRight (routeCorrupt C (bindTarget (B := Stamped Bool (fun _ : Bool => Bool))
          (inside ({false} : Set Bool)) tagWriteProto κ C))).comp
          (tagFlagSetup κ)).handle q).run s =
        match q with
        | .inl (.inl (i, ())) =>
            if i ∈ C then pure (none, ((), s.2)) else pure (some false, ((), true))
        | .inl (.inr (.inl (i, ()))) =>
            if i ∈ C then pure (Sum.inl (some false), ((), true))
            else pure (Sum.inl none, ((), s.2))
        | .inl (.inr (.inr ())) => pure (Sum.inr (), s)
        | .inr (c, isWrite) =>
            if c = .component false then
              if isWrite then pure (true, ((), true)) else pure (s.2, ((), s.2))
            else pure (false, s) := by
  intro q ⟨u, st⟩
  rcases q with (⟨i, x⟩ | ⟨i, x⟩ | x) | ⟨c, isWrite⟩
  · by_cases hi : i ∈ C <;>
      uc_norm [Machine.comp, shareRight, routeCorrupt, bindTarget, tagWriteProto, tagFlagSetup,
        inside, StateT.run, StateT.lift, StateT.map_apply, StateT.bind_apply, StateT.pure_apply,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_pure, ↓reduceIte, hi]
  · by_cases hi : i ∈ C <;>
      uc_norm [Machine.comp, shareRight, routeCorrupt, routeNet, bindTarget, tagWriteProto,
        tagFlagSetup, inside, StateT.run, StateT.lift, StateT.map_apply, StateT.bind_apply,
        StateT.pure_apply, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_map, ProbOracleComp.simulate_pure, ↓reduceIte, hi]
  · rfl
  · by_cases hc : c = .component false <;> by_cases hw : isWrite <;>
      uc_norm [Machine.comp, shareRight, tagFlagSetup, StateT.run, StateT.lift, ↓reduceIte, hc, hw]

/-- Against `outside {false} (fun _ => none)`, `tagWriteProto` and `tagIdleProto` are `0`-error
indistinguishable (`AuthEmulatesDummyWithin`) because no unreserved caller can query
`.component false` or distinguish the updated flag bit. -/
theorem authEmulatesDummyWithin_tagWrite_tagIdle :
    AuthEmulatesDummyWithin tagFlagSetup (fun _ => none) tagWriteProto tagIdleProto 1
      (fun _ _ => 0) := by
  refine ⟨fun κ C => gDummyAdversary 1 _ _ _ κ C,
    fun κ C => gDummyAdversary_polyBounded 1 _ _ _ κ C, fun C Z _ _ κ z => ?_⟩
  have hd : routeAccess (fun κ C => gDummyAdversary 1 _ _ _ κ C) =
      gDummyAdversary 1 _ _ (Stamped Bool (fun _ : Bool => Bool)) :=
    funext fun k => funext fun c => congrFun (congrFun (bindAdv_dummy (n := 1)
      (U := RoutedNetQ 1 Unit Unit) (V := RoutedNetR Bool Unit)
      (B := Stamped Bool (fun _ : Bool => Bool)) (install (access {false} (fun _ => none) c))) k) c
  let M₁ := (shareRight (routeCorrupt C (bindTarget (B := Stamped Bool (fun _ : Bool => Bool))
    (inside ({false} : Set Bool)) tagWriteProto κ C))).comp (tagFlagSetup κ)
  let M₂ := (shareRight (routeCorrupt C (bindTarget (B := Stamped Bool (fun _ : Bool => Bool))
    (inside ({false} : Set Bool)) tagIdleProto κ C))).comp (tagFlagSetup κ)
  let prog := bindEnv (B := Stamped Bool (fun _ : Bool => Bool))
    (install (outside ({false} : Set Bool) (fun _ => none) C)) Z κ z
  have hrun : M₁.run prog = M₂.run prog := by
    have hlink (M : Machine OracleSpec.empty _) (s₀ : M.State) (hi : M.init = pure s₀) :
        M.link prog = (M.runFrom prog s₀ >>= fun x => pure x.1) := by
      rw [Machine.link, hi, ProbOracleComp.sample_pure, pure_bind, bind_pure_comp]
    rw [Machine.run, Machine.run, hlink M₁ ((), false) (by simp [M₁, Machine.comp, shareRight,
        routeCorrupt, bindTarget, tagWriteProto, tagFlagSetup]), hlink M₂ ((), false) (by simp [M₂,
        Machine.comp, shareRight, routeCorrupt, bindTarget, tagIdleProto, tagFlagSetup])]
    congr 1
    refine Machine.runFrom_intertwine M₁ M₂ (Sum.elim (fun _ => True)
        (fun r : Caller Bool × Bool => r.1 ∈ outside ({false} : Set Bool) (fun _ => none) C))
      (fun _ _ => True) prog (bindEnv_outside_queriesSatisfy C Z κ z) ((), false) ((), false)
      trivial (fun x => pure x.1) (fun x => pure x.1) (fun _ _ _ _ => rfl) ?_
    intro q ⟨_, _⟩ ⟨_, _⟩ k₁ k₂ hq _ hk
    erw [tagWrite_handle_step]
    rcases q with (⟨i, _⟩ | ⟨i, _⟩ | _) | ⟨c, hw⟩
    · by_cases hi : i ∈ C <;> uc_norm [M₂, Machine.comp, shareRight, routeCorrupt, routeNet,
        bindTarget, tagIdleProto, tagFlagSetup, StateT.run, StateT.lift, StateT.map_apply,
        StateT.bind_apply, StateT.pure_apply, ProbOracleComp.simulate_pure, ↓reduceIte, hi] <;>
        exact hk _ _ _ trivial
    · by_cases hi : i ∈ C <;> uc_norm [M₂, Machine.comp, shareRight, routeCorrupt, routeNet,
        bindTarget, tagIdleProto, tagFlagSetup, StateT.run, StateT.lift, StateT.map_apply,
        StateT.bind_apply, StateT.pure_apply, ProbOracleComp.simulate_pure, ↓reduceIte, hi] <;>
        exact hk _ _ _ trivial
    · uc_norm [M₂, Machine.comp, shareRight, routeCorrupt, routeNet, bindTarget, tagIdleProto,
        tagFlagSetup, StateT.run, StateT.lift, StateT.map_apply, StateT.bind_apply,
        StateT.pure_apply, ProbOracleComp.simulate_pure]
      exact hk _ _ _ trivial
    · have hc : c ≠ .component false := fun heq => absurd (heq ▸ hq) (by simp [outside])
      by_cases hw : hw <;> uc_norm [M₂, Machine.comp, shareRight, tagFlagSetup, StateT.run,
        StateT.lift, ↓reduceIte, hc, hw] <;> exact hk _ _ _ trivial
  erw [hd, gAdvantage, gExec_dummyAdversary, gExec_dummyAdversary, ← Machine.run_comp,
    ← Machine.run_comp, hrun, Game.advantage_self]

private def tagReadEnv :
    GlobalEnvironment 1 Unit Bool
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))
      (Inside (outside (({false} : Set Bool) ∪ {false}) (fun _ => (none : Option (Fin 1))) ∅)
        (fun _ : Bool => Bool)) :=
  fun _ _ => do
    let out ← ProbOracleComp.query
      (spec := execSpec 1 Unit Bool _ _ ⊕ₒ
        Inside (outside (({false} : Set Bool) ∪ {false}) (fun _ => (none : Option (Fin 1))) ∅)
          (fun _ : Bool => Bool))
      (Sum.inl (Sum.inl ((0 : Fin 1), ())))
    return out.getD false

private theorem tagReadEnv_withinCalls (κ : ℕ) :
    authWithinCalls (fun _ => (none : Option (Fin 1))) κ 1 (⟨∅, tagReadEnv, []⟩ :
      AuthTest 1 Unit Bool
        (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
        (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))
        (fun _ : Bool => Bool) (({false} : Set Bool) ∪ {false})
        (fun _ => (none : Option (Fin 1)))) :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

private theorem eval_tagReadEnv_of (κ : ℕ)
    (M : Machine OracleSpec.empty
      (execSpec 1 Unit Bool (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
        (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)) ⊕ₒ
        Stamped Bool (fun _ : Bool => Bool)))
    {S0 : Type} (initComp : ProbComp S0) (mk : S0 → M.State) (b : Bool)
    (hi : M.init = (initComp >>= fun s => pure (mk s)))
    (hq : ∀ s, ∃ s', (M.handle (Sum.inl (Sum.inl ((0 : Fin 1), ())))).run (mk s) =
      pure (some b, s')) :
    (M.run (bindEnv (B := Stamped Bool (fun _ : Bool => Bool))
      (install (outside (({false} : Set Bool) ∪ {false}) (fun _ => (none : Option (Fin 1))) ∅))
      tagReadEnv κ [])).eval = PMF.pure b := by
  rw [Machine.eval_run_eq_bind_closeEval, hi]
  dsimp only [bindEnv, tagReadEnv, GlobalPort.rename]
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure, onRight, install]
  uc_norm
  rw [← PMF.bind_const initComp.eval (PMF.pure b)]
  congr 1
  funext s
  obtain ⟨s', hs'⟩ := hq s
  erw [hs']
  uc_norm [Option.getD_some]

/-- **Sharpness of `Disjoint D E` in `authCompose_*`:** although `tagWriteProto` and `tagIdleProto`
are `0`-indistinguishable under `{false}` (`authEmulatesDummyWithin_tagWrite_tagIdle`), composing
with `tagReadHybrid {false} ⟨false, rfl⟩` (violating `Disjoint D E`) enables any `1`-query test to
distinguish every simulator `S` with advantage `1`, refuting `ε κ 1 < 1`. -/
theorem not_authCompose_indistinguishableWithin_overlap
    (S : GlobalAdversary 1
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))
      (Stamped Bool (fun _ : Bool => Bool)))
    {ε : ℕ → ℕ → ℝ≥0} (κ : ℕ) (hε : ε κ 1 < 1) :
    ¬ Game.IndistinguishableWithin
      (authDummyGame (fun _ => (none : Option (Fin 1))) tagFlagSetup
        (GlobalPort.compose (tagReadHybrid {false} ⟨false, rfl⟩) tagWriteProto))
      (authGame (fun _ => (none : Option (Fin 1))) tagFlagSetup
        (GlobalPort.compose (tagReadHybrid {false} ⟨false, rfl⟩) tagIdleProto) S)
      (authWithinCalls (fun _ => (none : Option (Fin 1)))) ε := by
  intro hInd
  have hle := hInd κ 1 ⟨∅, tagReadEnv, []⟩ (tagReadEnv_withinCalls κ)
  have hreal : authDummyGame (fun _ => (none : Option (Fin 1))) tagFlagSetup
      (GlobalPort.compose (tagReadHybrid {false} ⟨false, rfl⟩) tagWriteProto)
      ⟨∅, tagReadEnv, []⟩ κ = PMF.pure true := by
    let M₁ := gExecMachine tagFlagSetup (bindTarget (inside (({false} : Set Bool) ∪ {false}))
      (GlobalPort.compose (tagReadHybrid {false} ⟨false, rfl⟩) tagWriteProto))
      (gDummyAdversary 1 _ _ _) κ ∅
    dsimp only [authDummyGame, authGame, gGame, GlobalExec]
    exact eval_tagReadEnv_of κ M₁ (pure ()) (fun _ => (((), (), ()), false)) true
      (by simp [M₁, gExecMachine, Machine.comp, shareRight, routeCorrupt, gLiftAdversary,
        gDummyAdversary, bindTarget, GlobalPort.compose, gCompose, gHybridWrap, hybridWrapWith,
        bindOuter, tagReadHybrid, tagWriteProto, tagFlagSetup, StateT.run])
      (fun _ => ⟨(((), (), ()), true), by
        uc_norm [M₁, gExecMachine, Machine.comp, gLiftAdversary, gDummyAdversary, shareRight,
          routeCorrupt, routeNet, bindTarget, GlobalPort.compose, gCompose, gHybridWrap,
          hybridWrapWith, bindOuter, GlobalPort.rename, onRight, liftPartyWithG, tagReadHybrid,
          tagWriteProto, tagFlagSetup, inside, OracleComp.sumHandler, OracleComp.interpret_bind,
          OracleComp.interpret_query, OracleComp.interpret_map, OracleComp.interpret_pure,
          ProbOracleComp.interpret_query, ProbOracleComp.interpret_sample, StateT.run, StateT.lift,
          StateT.map_apply, StateT.bind_apply, StateT.pure_apply, Finset.notMem_empty, ↓reduceIte,
          ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_map,
          ProbOracleComp.simulate_pure, Equiv.prodAssoc_apply]⟩)
  have hideal : authGame (fun _ => (none : Option (Fin 1))) tagFlagSetup
      (GlobalPort.compose (tagReadHybrid {false} ⟨false, rfl⟩) tagIdleProto) S
      ⟨∅, tagReadEnv, []⟩ κ = PMF.pure false := by
    let M₂ := gExecMachine tagFlagSetup (bindTarget (inside (({false} : Set Bool) ∪ {false}))
      (GlobalPort.compose (tagReadHybrid {false} ⟨false, rfl⟩) tagIdleProto)) S κ ∅
    dsimp only [authGame, gGame, GlobalExec]
    exact eval_tagReadEnv_of κ M₂ (S κ ∅).init (fun sS => ((sS, ((), ())), false)) false
      (by simp [M₂, gExecMachine, Machine.comp, shareRight, routeCorrupt, gLiftAdversary,
        bindTarget, GlobalPort.compose, gCompose, gHybridWrap, hybridWrapWith, bindOuter,
        tagReadHybrid, tagIdleProto, tagFlagSetup, StateT.run])
      (fun sS => ⟨((sS, ((), ())), false), by
        uc_norm [M₂, gExecMachine, Machine.comp, gLiftAdversary, shareRight, routeCorrupt, routeNet,
          bindTarget, GlobalPort.compose, gCompose, gHybridWrap, hybridWrapWith, bindOuter,
          GlobalPort.rename, onRight, liftPartyWithG, tagReadHybrid, tagIdleProto, tagFlagSetup,
          inside, OracleComp.sumHandler, OracleComp.interpret_bind, OracleComp.interpret_query,
          OracleComp.interpret_map, OracleComp.interpret_pure, ProbOracleComp.interpret_query,
          ProbOracleComp.interpret_sample, StateT.run, StateT.lift, StateT.map_apply,
          StateT.bind_apply, StateT.pure_apply, Finset.notMem_empty, ↓reduceIte,
          Bool.false_eq_true, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
          ProbOracleComp.simulate_map, ProbOracleComp.simulate_pure, Equiv.prodAssoc_apply]⟩)
  rw [hreal, hideal, Game.advantage_pure_of_ne Bool.false_ne_true.symm] at hle
  exact not_lt_of_ge hle hε

end Cslib.Crypto.Protocols.UC.GlobalPort
