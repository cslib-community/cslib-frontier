/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.VSS
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete

/-!
# Statically Typed `UC.TypedPush` Lift for 3-Party Plain-Model UC VSS Impossibility

This module lifts the plain-model 3-party UC VSS impossibility theorem (`n = 3, t = 1` without
PKI or broadcast) of `CslibFrontier/Crypto/Protocols/UC/Impossibility/VSS.lean` into the
statically typed three-role pull-to-push execution model `ucTypedPushSystem` / `ucTypedPushGame`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`, `PullBridgeConcrete.lean`,
`Concrete.lean`).

## Model and scope

* **Embedded pull components only:** all statements quantify over `ucTypedPushSystem` (`ucEnvComp`,
  `ucAdvComp`, `ucProtoComp`) and do not cover arbitrary native `PushComponent` adversaries or
  `EnvComponent` environments, nor computational ITM UC.
* **Explicit scheduler step budgets (`vssHexFuel`):** every hexagon attack environment makes at
  most `hexEnvExtQueries P = 5 * (P.dealRounds + P.openRounds) + 4` external queries (independent
  of private coin draws). Hence `vssHexFuel P 1` steps suffice for zero-timeout completion on the
  real side (`dummyAdversary`) and `vssHexFuel P tS` steps suffice on the ideal side against any
  simulator with per-activation external-query budget `tS`.
* **Threshold-1 (`C.card <= 1`) and arbitrary leakage (`leak : S -> L`):** as in the pull layer,
  the concrete and asymptotic `UC.TypedPush` impossibilities require security only for single-party
  corruptions `C.card <= 1` and apply to `fvss 3 0 S L leak` for every leakage map `leak`
  (covering both `fvssHiding` and `fvssCommitted`).
* **Fuel-timeout boundary (`plainVSS_typedPush_lowFuel_sharpness`):** a minimal 1-query probe
  environment (`vssHexProbeEnv`) times out with probability `1` at `fuel = 4` (`exec = pure false`)
  and `0` at `fuel = 5 = ucPullBridgeFuel 1 1` (`exec = pure true`), witnessing that sufficient
  scheduler fuel is genuinely required in the push model.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.vssHexFuel`: sufficient pull-to-push scheduler step budget
  `ucPullBridgeFuel (hexEnvExtQueries P) tA` for all three hexagon environments.
* `Cslib.Crypto.Protocols.UC.TypedPush.vssHexProbeEnv`: minimal 1-query routed network probe
  environment witnessing exact `4` vs `5` real-side fuel sharpness.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_plainVSS_hexTests_typedPush`:
  reachable-run sampling-call budgets for all three hexagon tests in `ucTypedPushSystem`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plainVSS_hexTests_typedPush_none_eq_zero`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_fvss_hexTests_typedPush_none_eq_zero`: zero timeout
  probabilities for all three hexagon tests once fuel reaches `vssHexFuel P 1` / `vssHexFuel P tS`.
* `Cslib.Crypto.Protocols.UC.TypedPush.termProb_add_le_one_add_typedPush_advantage`,
  `Cslib.Crypto.Protocols.UC.TypedPush.termProb_add_le_of_typedPush_indistinguishableWithin`:
  concrete `UC.TypedPush` quantitative 3-party plain-model VSS trade-offs.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_indistinguishableWithin_threshold_fvss`,
  `Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_realizes_threshold_fvss`: concrete and
  asymptotic threshold-1 (`C.card <= 1`) impossibility of realizing `fvss 3 0 S L leak` in
  embedded `UC.TypedPush`.
* `Cslib.Crypto.Protocols.UC.TypedPush.plainVSS_typedPush_lowFuel_sharpness`: exact `4` vs `5`
  real-side scheduler fuel sharpness separation for `PlainVSSProtocol`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: Sections 3.1.2 and 4.
* [M. J. Fischer, N. A. Lynch, M. Merritt, *Easy impossibility proofs for distributed consensus
  problems*][FischerLynchMerritt1985]: Section 3.1.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Polynomial Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

/-! ### Sufficient scheduler fuel and budgets for hexagon tests -/

/-- Sufficient pull-to-push scheduler step budget `ucPullBridgeFuel (hexEnvExtQueries P) tA` for
all three hexagon attack environments against an adversary with per-activation external-query
budget `tA`. -/
@[expose] def vssHexFuel {S PartyState Msg : Type}
    (P : PlainVSSProtocol S PartyState Msg) (tA : ℕ) : ℕ :=
  ucPullBridgeFuel (hexEnvExtQueries P) tA

/-- Minimal 1-query environment sending `.inr (.readMsg 0 2)` and deciding `true`, used to witness
exact `4` vs `5 = ucPullBridgeFuel 1 1` real-side fuel sharpness in `ucTypedPushSystem`. -/
@[expose] def vssHexProbeEnv {S Msg : Type} : PlainVSSEnv S Msg :=
  pushProbeEnv (.inr (.readMsg 0 2))

section BudgetsAndCompletion

variable {S L PartyState Msg : Type}

private theorem dummyAdversary_extQueryBounded {AdvQ AdvR : Type} (κ : ℕ) (C : Finset (Fin 3))
    (q : AdvQ) (s : Unit) :
    ProbOracleComp.IsQueryBounded (((dummyAdversary 3 AdvQ AdvR κ C).handle q).run s) 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((OracleComp.IsCostBounded.query (Sum.inr q)).mono (by simp))

/-- Reachable-run sampling-call budgets for all three hexagon tests (`C = {2}`, `{1}`, `{0}`) on
`P.toProtocol` with `dummyAdversary` inside `ucTypedPushSystem`. -/
theorem isQueryBounded_run_plainVSS_hexTests_typedPush [DecidableEq S]
    {P : PlainVSSProtocol S PartyState Msg} {κ bInit bDeal bOpen bStep : ℕ}
    (hP : P.IsCallBounded κ bInit bDeal bOpen bStep) (s₀ s₁ : S) (z : List Bool) (fuel : ℕ) :
    let tP := 3 * bInit + bDeal + bOpen + 3 * bStep
    let tZ := hexEnvCalls (P.dealRounds + P.openRounds) bInit bDeal bOpen bStep
    let bound := 1 + tP + fuel * max tZ (max 1 tP)
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary 3 _ _) {2} (hexBadC2Env P s₀ s₁) κ)
        z fuel).IsQueryBounded bound ∧
      (run (ucTypedPushSystem P.toProtocol (dummyAdversary 3 _ _) {1} (hexBadC1Env P s₀ s₁) κ)
        z fuel).IsQueryBounded bound ∧
      (run (ucTypedPushSystem P.toProtocol (dummyAdversary 3 _ _) {0} (hexSplitC0Env P s₀ s₁) κ)
        z fuel).IsQueryBounded bound := by
  have hd : ∀ C, (dummyAdversary 3 (RoutedNetQ 3 (VSSInput S) (PlainVSSNetQ Msg))
      (RoutedNetR (VSSOutput S) (PlainVSSNetR Msg)) κ C).IsBounded 1 := fun C => by
    simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded 3
      (RoutedNetQ 3 (VSSInput S) (PlainVSSNetQ Msg))
      (RoutedNetR (VSSOutput S) (PlainVSSNetR Msg)) κ C
  exact ⟨isQueryBounded_run_ucTypedPushSystem (P.toProtocol_isBounded hP {2}) (hd {2})
      (isQueryBounded_hexBadC2Env hP s₀ s₁ z) fuel,
    isQueryBounded_run_ucTypedPushSystem (P.toProtocol_isBounded hP {1}) (hd {1})
      (isQueryBounded_hexBadC1Env hP s₀ s₁ z) fuel,
    isQueryBounded_run_ucTypedPushSystem (P.toProtocol_isBounded hP {0}) (hd {0})
      (isQueryBounded_hexSplitC0Env hP s₀ s₁ z) fuel⟩

/-- Zero timeout probability for all three real-world hexagon tests (`dummyAdversary`) once
`vssHexFuel P 1 <= fuel`. -/
theorem eval_run_plainVSS_hexTests_typedPush_none_eq_zero [DecidableEq S]
    (P : PlainVSSProtocol S PartyState Msg) (s₀ s₁ : S) (κ : ℕ) (z : List Bool) {fuel : ℕ}
    (hfuel : vssHexFuel P 1 ≤ fuel) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary 3 _ _) {2} (hexBadC2Env P s₀ s₁) κ)
        z fuel).eval none = 0 ∧
      (run (ucTypedPushSystem P.toProtocol (dummyAdversary 3 _ _) {1} (hexBadC1Env P s₀ s₁) κ)
        z fuel).eval none = 0 ∧
      (run (ucTypedPushSystem P.toProtocol (dummyAdversary 3 _ _) {0} (hexSplitC0Env P s₀ s₁) κ)
        z fuel).eval none = 0 :=
  ⟨eval_run_ucTypedPushSystem_none_eq_zero _ _ {2} _ κ z (isExtQueryBounded_hexBadC2Env P s₀ s₁ κ z)
      (dummyAdversary_extQueryBounded κ {2}) hfuel,
   eval_run_ucTypedPushSystem_none_eq_zero _ _ {1} _ κ z (isExtQueryBounded_hexBadC1Env P s₀ s₁ κ z)
      (dummyAdversary_extQueryBounded κ {1}) hfuel,
   eval_run_ucTypedPushSystem_none_eq_zero _ _ {0} _ κ z
      (isExtQueryBounded_hexSplitC0Env P s₀ s₁ κ z) (dummyAdversary_extQueryBounded κ {0}) hfuel⟩

/-- Zero timeout probability for all three ideal-world hexagon tests against `fvss 3 0 S L leak`
and any simulator `Sim` with per-activation external-query budget `tS` once `vssHexFuel P tS <=
fuel`. -/
theorem eval_run_fvss_hexTests_typedPush_none_eq_zero [DecidableEq S]
    (leak : S → L) (P : PlainVSSProtocol S PartyState Msg) (Sim : PlainVSSSim S L Msg)
    (s₀ s₁ : S) (κ : ℕ) (z : List Bool) {tS fuel : ℕ}
    (hS2 : ∀ q s, ProbOracleComp.IsQueryBounded (((Sim κ {2}).handle q).run s) tS)
    (hS1 : ∀ q s, ProbOracleComp.IsQueryBounded (((Sim κ {1}).handle q).run s) tS)
    (hS0 : ∀ q s, ProbOracleComp.IsQueryBounded (((Sim κ {0}).handle q).run s) tS)
    (hfuel : vssHexFuel P tS ≤ fuel) :
    (run (ucTypedPushSystem (fvss 3 0 S L leak).toProtocol Sim {2} (hexBadC2Env P s₀ s₁) κ)
        z fuel).eval none = 0 ∧
      (run (ucTypedPushSystem (fvss 3 0 S L leak).toProtocol Sim {1} (hexBadC1Env P s₀ s₁) κ)
        z fuel).eval none = 0 ∧
      (run (ucTypedPushSystem (fvss 3 0 S L leak).toProtocol Sim {0} (hexSplitC0Env P s₀ s₁) κ)
        z fuel).eval none = 0 :=
  ⟨eval_run_ucTypedPushSystem_none_eq_zero _ Sim {2} _ κ z
      (isExtQueryBounded_hexBadC2Env P s₀ s₁ κ z) hS2 hfuel,
   eval_run_ucTypedPushSystem_none_eq_zero _ Sim {1} _ κ z
      (isExtQueryBounded_hexBadC1Env P s₀ s₁ κ z) hS1 hfuel,
   eval_run_ucTypedPushSystem_none_eq_zero _ Sim {0} _ κ z
      (isExtQueryBounded_hexSplitC0Env P s₀ s₁ κ z) hS0 hfuel⟩

end BudgetsAndCompletion

/-! ### Concrete and asymptotic `UC.TypedPush` trade-off and impossibility -/

section TypedPushImpossibility

variable {S L PartyState Msg : Type}

/-- **Quantitative `UC.TypedPush` 3-Party Plain-Model VSS Trade-Off:** for any simulators
`S2, S1, S0` with per-activation external-query bounds `t2, t1, t0` and fuels meeting
`vssHexFuel P 1` (real) and `vssHexFuel P ti` (ideal), the 1-corrupt termination sum is bounded by
`1` plus the three `ucTypedPushGame` distinguishing advantages against `fvss 3 0 S L leak`. -/
theorem termProb_add_le_one_add_typedPush_advantage [DecidableEq S]
    (leak : S → L) (P : PlainVSSProtocol S PartyState Msg) (S₂ S₁ S₀ : PlainVSSSim S L Msg)
    {s₀ s₁ : S} (hne : s₀ ≠ s₁) (κ : ℕ) (z : List Bool)
    {t₂ t₁ t₀ : ℕ}
    (hS2 : ∀ q s, ProbOracleComp.IsQueryBounded (((S₂ κ {2}).handle q).run s) t₂)
    (hS1 : ∀ q s, ProbOracleComp.IsQueryBounded (((S₁ κ {1}).handle q).run s) t₁)
    (hS0 : ∀ q s, ProbOracleComp.IsQueryBounded (((S₀ κ {0}).handle q).run s) t₀)
    {fuelR fuel₂ fuel₁ fuel₀ : ℕ → List Bool → ℕ}
    (hfR : vssHexFuel P 1 ≤ fuelR κ z) (hf2 : vssHexFuel P t₂ ≤ fuel₂ κ z)
    (hf1 : vssHexFuel P t₁ ≤ fuel₁ κ z) (hf0 : vssHexFuel P t₀ ≤ fuel₀ κ z) :
    P.termProb1 s₀ s₁ κ + P.termProb2 s₀ s₁ κ ≤
      1 +
      Game.advantage
        (ucTypedPushGame P.toProtocol (dummyAdversary 3 _ _) fuelR (hexBadC2Test P s₀ s₁ z) κ)
        (ucTypedPushGame (fvss 3 0 S L leak).toProtocol S₂ fuel₂ (hexBadC2Test P s₀ s₁ z) κ) +
      Game.advantage
        (ucTypedPushGame P.toProtocol (dummyAdversary 3 _ _) fuelR (hexBadC1Test P s₀ s₁ z) κ)
        (ucTypedPushGame (fvss 3 0 S L leak).toProtocol S₁ fuel₁ (hexBadC1Test P s₀ s₁ z) κ) +
      Game.advantage
        (ucTypedPushGame P.toProtocol (dummyAdversary 3 _ _) fuelR (hexSplitC0Test P s₀ s₁ z) κ)
        (ucTypedPushGame (fvss 3 0 S L leak).toProtocol S₀ fuel₀ (hexSplitC0Test P s₀ s₁ z) κ) := by
  have hR2 := ucTypedPushGame_eq_ucGame P.toProtocol (dummyAdversary 3 _ _) fuelR
    (test := hexBadC2Test P s₀ s₁ z) (isExtQueryBounded_hexBadC2Env P s₀ s₁ κ z)
    (dummyAdversary_extQueryBounded κ {2}) hfR
  have hR1 := ucTypedPushGame_eq_ucGame P.toProtocol (dummyAdversary 3 _ _) fuelR
    (test := hexBadC1Test P s₀ s₁ z) (isExtQueryBounded_hexBadC1Env P s₀ s₁ κ z)
    (dummyAdversary_extQueryBounded κ {1}) hfR
  have hR0 := ucTypedPushGame_eq_ucGame P.toProtocol (dummyAdversary 3 _ _) fuelR
    (test := hexSplitC0Test P s₀ s₁ z) (isExtQueryBounded_hexSplitC0Env P s₀ s₁ κ z)
    (dummyAdversary_extQueryBounded κ {0}) hfR
  have hI2 := ucTypedPushGame_eq_ucGame (fvss 3 0 S L leak).toProtocol S₂ fuel₂
    (test := hexBadC2Test P s₀ s₁ z) (isExtQueryBounded_hexBadC2Env P s₀ s₁ κ z) hS2 hf2
  have hI1 := ucTypedPushGame_eq_ucGame (fvss 3 0 S L leak).toProtocol S₁ fuel₁
    (test := hexBadC1Test P s₀ s₁ z) (isExtQueryBounded_hexBadC1Env P s₀ s₁ κ z) hS1 hf1
  have hI0 := ucTypedPushGame_eq_ucGame (fvss 3 0 S L leak).toProtocol S₀ fuel₀
    (test := hexSplitC0Test P s₀ s₁ z) (isExtQueryBounded_hexSplitC0Env P s₀ s₁ κ z) hS0 hf0
  rw [hR2, hR1, hR0, hI2, hI1, hI0]
  exact termProb_add_le_one_add_advantage leak P S₂ S₁ S₀ hne κ z

/-- **Concrete Threshold-1 (`C.card <= 1`) `UC.TypedPush` Trade-Off:** threshold-1 concrete
`ucTypedPushGame` indistinguishability against `fvss 3 0 S L leak` with error `eps` implies
`P.termProb1 s0 s1 k + P.termProb2 s0 s1 k <= 1 + 3 * eps k (hexEnvCalls ...)` whenever fuel
covers `vssHexFuel P 1` and `vssHexFuel P tS`. -/
theorem termProb_add_le_of_typedPush_indistinguishableWithin
    (leak : S → L) {P : PlainVSSProtocol S PartyState Msg}
    {κ bInit bDeal bOpen bStep tS : ℕ} (hP : P.IsCallBounded κ bInit bDeal bOpen bStep)
    {Sim : PlainVSSSim S L Msg}
    (hS2 : ∀ q s, ProbOracleComp.IsQueryBounded (((Sim κ {2}).handle q).run s) tS)
    (hS1 : ∀ q s, ProbOracleComp.IsQueryBounded (((Sim κ {1}).handle q).run s) tS)
    (hS0 : ∀ q s, ProbOracleComp.IsQueryBounded (((Sim κ {0}).handle q).run s) tS)
    {fuelR fuelI : ℕ → List Bool → ℕ}
    (hfR : vssHexFuel P 1 ≤ fuelR κ []) (hfI : vssHexFuel P tS ≤ fuelI κ [])
    {ε : ℕ → ℕ → ℝ≥0}
    (hInd : Game.IndistinguishableWithin
      (ucTypedPushGame P.toProtocol (dummyAdversary 3 _ _) fuelR)
      (ucTypedPushGame (fvss 3 0 S L leak).toProtocol Sim fuelI)
      (fun κ' q test => test.corrupted.card ≤ 1 ∧ ucWithinCalls κ' q test) ε)
    {s₀ s₁ : S} (hne : s₀ ≠ s₁) :
    P.termProb1 s₀ s₁ κ + P.termProb2 s₀ s₁ κ ≤
      1 + 3 * ε κ (hexEnvCalls (P.dealRounds + P.openRounds) bInit bDeal bOpen bStep) := by
  classical
  let q := hexEnvCalls (P.dealRounds + P.openRounds) bInit bDeal bOpen bStep
  have h2 := hInd κ q (hexBadC2Test P s₀ s₁)
    ⟨by simp [hexBadC2Test], isQueryBounded_hexBadC2Env hP s₀ s₁ []⟩
  have h1 := hInd κ q (hexBadC1Test P s₀ s₁)
    ⟨by simp [hexBadC1Test], isQueryBounded_hexBadC1Env hP s₀ s₁ []⟩
  have h0 := hInd κ q (hexSplitC0Test P s₀ s₁)
    ⟨by simp [hexSplitC0Test], isQueryBounded_hexSplitC0Env hP s₀ s₁ []⟩
  calc P.termProb1 s₀ s₁ κ + P.termProb2 s₀ s₁ κ
      ≤ 1 + ε κ q + ε κ q + ε κ q :=
        (termProb_add_le_one_add_typedPush_advantage leak P Sim Sim Sim hne κ []
            hS2 hS1 hS0 hfR hfI hfI hfI).trans
          (add_le_add (add_le_add (add_le_add le_rfl h2) h1) h0)
    _ = 1 + 3 * ε κ q := by ring

/-- **Concrete Threshold-1 (`C.card <= 1`) `UC.TypedPush` Impossibility:** refutes concrete
threshold-1 `ucTypedPushGame` indistinguishability whenever `1 + 3 * eps k q < termProb1 +
termProb2`. -/
theorem not_typedPush_indistinguishableWithin_threshold_fvss
    (leak : S → L) {P : PlainVSSProtocol S PartyState Msg}
    {κ bInit bDeal bOpen bStep tS : ℕ} (hP : P.IsCallBounded κ bInit bDeal bOpen bStep)
    (Sim : PlainVSSSim S L Msg)
    (hS2 : ∀ q s, ProbOracleComp.IsQueryBounded (((Sim κ {2}).handle q).run s) tS)
    (hS1 : ∀ q s, ProbOracleComp.IsQueryBounded (((Sim κ {1}).handle q).run s) tS)
    (hS0 : ∀ q s, ProbOracleComp.IsQueryBounded (((Sim κ {0}).handle q).run s) tS)
    {fuelR fuelI : ℕ → List Bool → ℕ}
    (hfR : vssHexFuel P 1 ≤ fuelR κ []) (hfI : vssHexFuel P tS ≤ fuelI κ [])
    (ε : ℕ → ℕ → ℝ≥0) {s₀ s₁ : S} (hne : s₀ ≠ s₁)
    (hgap : 1 + 3 * ε κ (hexEnvCalls (P.dealRounds + P.openRounds) bInit bDeal bOpen bStep) <
      P.termProb1 s₀ s₁ κ + P.termProb2 s₀ s₁ κ) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary 3 _ _) fuelR)
        (ucTypedPushGame (fvss 3 0 S L leak).toProtocol Sim fuelI)
        (fun κ' q test => test.corrupted.card ≤ 1 ∧ ucWithinCalls κ' q test) ε :=
  fun hInd => not_lt_of_ge
    (termProb_add_le_of_typedPush_indistinguishableWithin leak hP hS2 hS1 hS0
      hfR hfI hInd hne) hgap

/-- **Asymptotic Threshold-1 (`C.card <= 1`) Embedded `UC.TypedPush` Impossibility:** no
polynomial-call-bounded plain-model 3-party VSS protocol with `1 + c <= termProb1 + termProb2`
eventually (`0 < c`) achieves threshold-1 embedded `UC.TypedPush` realization of
`fvss 3 0 S L leak` with per-`(C, Z)` negligible error (strictly stronger than uniform-over-`pZ`
error, refuting the `typedPush_of_emulates` quantifier even when restricted to `C.card <= 1`). -/
theorem not_typedPush_realizes_threshold_fvss
    (leak : S → L) {P : PlainVSSProtocol S PartyState Msg}
    {pInit pDeal pOpen pStep : Polynomial ℕ} (hP : P.IsPolyBounded pInit pDeal pOpen pStep)
    {s₀ s₁ : S} (hne : s₀ ≠ s₁) {c : ℝ≥0} (hc : 0 < c)
    (hterm : ∀ᶠ κ in Filter.atTop, 1 + c ≤ P.termProb1 s₀ s₁ κ + P.termProb2 s₀ s₁ κ) :
    ¬ ∃ (Sim : PlainVSSSim S L Msg) (pS : Polynomial ℕ),
        Sim.PolyBounded pS ∧
          ∀ (C : Finset (Fin 3)), C.card ≤ 1 →
            ∀ (Z : PlainVSSEnv S Msg) (pZ : Polynomial ℕ), Z.PolyBounded pZ →
              ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
                ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
                  ucPullBridgeFuel (pZ.eval κ) (max 1 (pS.eval κ)) ≤ fuel →
                  Game.advantage
                    (exec (ucTypedPushSystem P.toProtocol (dummyAdversary 3 _ _) C Z κ) z
                      fuel).eval
                    (exec (ucTypedPushSystem (fvss 3 0 S L leak).toProtocol Sim C Z κ) z
                      fuel).eval ≤ ν κ := by
  classical
  rintro ⟨Sim, pS, hS_poly, hsim⟩
  let pZ := hexEnvPoly (P.dealRounds + P.openRounds) pInit pDeal pOpen pStep
  obtain ⟨ν₂, hν₂_neg, hν₂⟩ :=
    hsim {2} (by decide) (hexBadC2Env P s₀ s₁) pZ (hexBadC2Env_polyBounded hP s₀ s₁)
  obtain ⟨ν₁, hν₁_neg, hν₁⟩ :=
    hsim {1} (by decide) (hexBadC1Env P s₀ s₁) pZ (hexBadC1Env_polyBounded hP s₀ s₁)
  obtain ⟨ν₀, hν₀_neg, hν₀⟩ :=
    hsim {0} (by decide) (hexSplitC0Env P s₀ s₁) pZ (hexSplitC0Env_polyBounded hP s₀ s₁)
  have ht : Filter.Tendsto (fun κ => ν₂ κ + ν₁ κ + ν₀ κ) Filter.atTop (nhds 0) := by
    simpa using ((hν₂_neg.add hν₁_neg).add hν₀_neg) 0
  obtain ⟨κ, hκ_term, hκ_lt⟩ := (hterm.and (ht.eventually_lt_const hc)).exists
  let fuel : ℕ → List Bool → ℕ := fun k _ => ucPullBridgeFuel (pZ.eval k) (max 1 (pS.eval k))
  have hExtLe : hexEnvExtQueries P ≤ pZ.eval κ := by
    simp only [pZ, hexEnvPoly, hexEnvExtQueries, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_ofNat]
    omega
  have hfR : vssHexFuel P 1 ≤ fuel κ [] := by
    simp only [vssHexFuel, fuel, ucPullBridgeFuel]
    have h1 : 1 ≤ max 1 (pS.eval κ) := le_max_left _ _
    nlinarith
  have hfI : vssHexFuel P (pS.eval κ) ≤ fuel κ [] := by
    simp only [vssHexFuel, fuel, ucPullBridgeFuel]
    have h2 : pS.eval κ ≤ max 1 (pS.eval κ) := le_max_right _ _
    nlinarith
  have hSext (C : Finset (Fin 3)) (q : _) (st : _) :
      ProbOracleComp.IsQueryBounded (((Sim κ C).handle q).run st) (pS.eval κ) :=
    ((hS_poly κ C).2 q st).of_le fun u => by cases u <;> simp
  have htr := termProb_add_le_one_add_typedPush_advantage leak P Sim Sim Sim hne κ []
    (hSext {2}) (hSext {1}) (hSext {0}) hfR hfI hfI hfI
  simp only [ucTypedPushGame, typedPushGame, hexBadC2Test, hexBadC1Test, hexSplitC0Test] at htr
  refine not_lt_of_ge ?_ (add_lt_add_right hκ_lt 1)
  grw [hκ_term, htr, hν₂ κ [] le_rfl, hν₁ κ [] le_rfl, hν₀ κ [] le_rfl]
  exact le_of_eq (by ring)

end TypedPushImpossibility

/-! ### Exact fuel-timeout boundary witness (`4` vs `5 = ucPullBridgeFuel 1 1`) -/

section FuelSharpness

variable {S PartyState Msg : Type}

/-- **Exact real-side fuel sharpness (`4` vs `5 = ucPullBridgeFuel 1 1`):** for any
`PlainVSSProtocol`, running `vssHexProbeEnv` with `dummyAdversary` in `ucTypedPushSystem` times
out with probability `1` at `fuel = 4` (`exec = PMF.pure false`) and completes with probability `1`
at `fuel = 5` (`exec = PMF.pure true`), witnessing necessity of the `ucPullBridgeFuel` step budget
in the push layer. -/
theorem plainVSS_typedPush_lowFuel_sharpness (P : PlainVSSProtocol S PartyState Msg)
    (C : Finset (Fin 3)) (κ : ℕ) (z : List Bool) :
    let R := ucTypedPushSystem P.toProtocol (dummyAdversary 3 _ _) C vssHexProbeEnv κ
    (run R z 4).eval none = 1 ∧ (exec R z 4).eval = PMF.pure false ∧
      (run R z 5).eval none = 0 ∧ (exec R z 5).eval = PMF.pure true := by
  let R := ucTypedPushSystem P.toProtocol (dummyAdversary 3 _ _) C vssHexProbeEnv κ
  let q : RoutedNetQ 3 (VSSInput S) (PlainVSSNetQ Msg) := .inr (.readMsg 0 2)
  have hZ : ProbOracleComp.IsQueryBounded (vssHexProbeEnv (S := S) (Msg := Msg) κ z) 1 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inr q))).mono (by simp))
  have hfour : (run R z 4).eval = PMF.pure none :=
    eval_run_typedPush_pushProbeEnv_four P.toProtocol C (.inr (.readMsg 0 2)) κ z
  have hfour_exec : (exec R z 4).eval = PMF.pure false := by
    rw [eval_exec, hfour, PMF.pure_map]; rfl
  have hfive_none : (run R z 5).eval none = 0 :=
    eval_run_ucTypedPushSystem_none_eq_zero P.toProtocol (dummyAdversary 3 _ _) C vssHexProbeEnv
      κ z hZ (dummyAdversary_extQueryBounded κ C) (by decide)
  have hfive_exec : (exec R z 5).eval = PMF.pure true := by
    rw [eval_exec_ucTypedPushSystem P.toProtocol (dummyAdversary 3 _ _) C vssHexProbeEnv κ z hZ
      (dummyAdversary_extQueryBounded κ C) (by decide)]
    exact eval_exec_pushProbeEnv P.toProtocol (dummyAdversary 3 _ _) C (.inr (.readMsg 0 2)) κ z
  exact ⟨by rw [hfour]; simp, hfour_exec, hfive_none, hfive_exec⟩

end FuelSharpness

/-! ### Closed non-vacuous witnesses (`fvssHiding` and identity leakage) -/

section Witnesses

private def echoPushVSS (S : Type) : PlainVSSProtocol S (Option S) S where
  dealRounds := 1
  openRounds := 0
  initParty _ _ := pure none
  onDeal _ _ s := pure (some s)
  onOpen _ _ st := pure st
  send _ i st _ := if i = 0 then st else none
  step _ _ i st inbox := pure (if i = 0 then st else inbox 0)
  output i st := if i = 0 then none else st.map VSSOutput.reconstructed

private theorem echoPushVSS_polyBounded (S : Type) : (echoPushVSS S).IsPolyBounded 0 0 0 0 :=
  ⟨fun _ => ⟨fun _ => .pure _ _, fun _ _ => .pure _ _, fun _ _ => .pure _ _,
    fun _ _ _ _ => .pure _ _⟩⟩

private theorem termProb_echoPushVSS {S : Type} (s₀ s₁ : S) (κ : ℕ) :
    (echoPushVSS S).termProb1 s₀ s₁ κ = 1 ∧ (echoPushVSS S).termProb2 s₀ s₁ κ = 1 := by
  have heq : (hexGame (echoPushVSS S) s₀ s₁ κ).eval =
      PMF.pure (some (.reconstructed s₀), some (.reconstructed s₁)) := by
    simp [hexGame, hexInit, hexAfterInit, hexRounds, hexStep, hexOpen, hexInbox, hexNbr, hexCross,
      HexState.get, echoPushVSS]
  simp [PlainVSSProtocol.termProb1, PlainVSSProtocol.termProb2, heq, vssIsTerminal,
    Game.succProbability]

/-- Closed non-vacuous witness: `echoPushVSS Bool` fails threshold-1 embedded `UC.TypedPush`
realization of `fvssHiding 3 0 Bool`. -/
private example :
    ¬ ∃ (Sim : PlainVSSSim Bool Unit Bool) (pS : Polynomial ℕ),
        Sim.PolyBounded pS ∧
          ∀ (C : Finset (Fin 3)), C.card ≤ 1 →
            ∀ (Z : PlainVSSEnv Bool Bool) (pZ : Polynomial ℕ), Z.PolyBounded pZ →
              ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
                ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
                  ucPullBridgeFuel (pZ.eval κ) (max 1 (pS.eval κ)) ≤ fuel →
                  Game.advantage
                    (exec (ucTypedPushSystem (echoPushVSS Bool).toProtocol
                      (dummyAdversary 3 _ _) C Z κ) z fuel).eval
                    (exec (ucTypedPushSystem (fvssHiding 3 0 Bool).toProtocol Sim C Z κ)
                      z fuel).eval ≤ ν κ :=
  not_typedPush_realizes_threshold_fvss (fun _ => ()) (echoPushVSS_polyBounded Bool)
    Bool.false_ne_true (c := 1) zero_lt_one (Filter.Eventually.of_forall fun κ => by
      rw [(termProb_echoPushVSS false true κ).1, (termProb_echoPushVSS false true κ).2])

/-- Closed non-vacuous witness for arbitrary/identity leakage (`fvss 3 0 Bool Bool id`): even with
full identity leakage (`leak = id` on `Bool`), `echoPushVSS Bool` fails concrete threshold-1
`UC.TypedPush` indistinguishability at error `1 / 4` for every `2`-query-bounded simulator at fuel
`vssHexFuel (echoPushVSS Bool) 2 = 55`. -/
private example (Sim : PlainVSSSim Bool Bool Bool)
    (hS : ∀ (C : Finset (Fin 3)) q s,
      ProbOracleComp.IsQueryBounded (((Sim 0 C).handle q).run s) 2) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame (echoPushVSS Bool).toProtocol (dummyAdversary 3 _ _) (fun _ _ => 37))
      (ucTypedPushGame (fvss 3 0 Bool Bool id).toProtocol Sim (fun _ _ => 55))
      (fun κ q test => test.corrupted.card ≤ 1 ∧ ucWithinCalls κ q test) (fun _ _ => 1 / 4) :=
  not_typedPush_indistinguishableWithin_threshold_fvss id
    ((echoPushVSS_polyBounded Bool).atParam 0) Sim (hS {2}) (hS {1}) (hS {0})
    (by decide) (by decide) (fun _ _ => 1 / 4) Bool.false_ne_true (by
      rw [(termProb_echoPushVSS false true 0).1, (termProb_echoPushVSS false true 0).2]; norm_num)

/-- Closed non-vacuous fuel-sharpness and zero-timeout witness on `echoPushVSS Bool`. -/
private example :
    let R := ucTypedPushSystem (echoPushVSS Bool).toProtocol (dummyAdversary 3 _ _) {2}
      vssHexProbeEnv 0
    (run R [] 4).eval none = 1 ∧ (exec R [] 5).eval = PMF.pure true ∧
      (run (ucTypedPushSystem (echoPushVSS Bool).toProtocol (dummyAdversary 3 _ _) {2}
        (hexBadC2Env (echoPushVSS Bool) false true) 0) [] 37).eval none = 0 :=
  let ⟨h4, _, _, h5⟩ := plainVSS_typedPush_lowFuel_sharpness (echoPushVSS Bool) {2} 0 []
  let ⟨hz0, _, _⟩ := eval_run_plainVSS_hexTests_typedPush_none_eq_zero (echoPushVSS Bool)
    false true 0 [] (fuel := 37) (by decide)
  ⟨h4, h5, hz0⟩

end Witnesses

end Cslib.Crypto.Protocols.UC.TypedPush

end
