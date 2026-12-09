/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
import CslibFrontier.Crypto.Protocols.UC.MachineClosenessConcrete
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-!
# Concrete single-session UC composition, transitivity, and sharpness

Original library infrastructure (no cited result) complementing
`CslibFrontier.Crypto.Protocols.UC.ConcreteCalls` with concrete `Game.IndistinguishableWithin`
single-session UC universal composition, vertical transitivity, nested hybrid chaining,
bidirectional bridges with polynomial `EmulatesWithin` / `Emulates`, and minimal-query sharpness
separations:

1. **Pointwise `(κ, C)` call-budget formulas and general-adversary universal composition:**
   pointwise call bounds `hybridSim_isBounded`, `absorbHybrid_isQueryBounded`, and
   `compose_isBounded` (`UC.compose`), arbitrary-`{Resource}` budget-transfer closures
   (`compSim_indistinguishableWithin_of_transfer`,
   `compose_dummy_indistinguishableWithin_of_transfer`,
   `compose_indistinguishableWithin_of_transfer`), and `ucWithinCalls` general-adversary
   composition `compose_indistinguishableWithin`.
2. **Concrete transitivity, nested hybrid chaining, and bridges:** explicit additive-error
   dummy and general-adversary transitivity (`uc_emulatesDummyWithin_trans_game`,
   `uc_emulatesWithin_trans_game`), two-level nested hybrid replacement
   (`compose_nested_dummy_indistinguishableWithin`, `compose_nested_indistinguishableWithin`),
   modular replacement-plus-realization chaining (`compose_trans_dummy_indistinguishableWithin`,
   `compose_trans_indistinguishableWithin`), and bidirectional bridges with `EmulatesDummyWithin`,
   `EmulatesWithin.compose`, and `Emulates.compose`.
3. **Minimal-query concrete sharpness separations (`Game.IndistinguishableWithin.not_of_lt`):**
   * *Multiplicative error amplification:* a `k`-call outer hybrid `orRepeatHybrid k` querying a
     `bernStepProto L` subroutine (`1 / 2 ^ L` error at `qZ = 1`) yields exact distinguishing
     advantage `1 - (1 - 1 / 2 ^ L) ^ k` against every (even unbounded) simulator `S` for the
     `1`-call environment `askOnceEnv`, refuting every factor `c < k` (`not_compose_factor_lt`).
   * *Absorbed call-budget amplification:* a `thresholdProto k` subroutine indistinguishable from
     `falseCountProto` (`0` error for all `qZ < k`) composed with `orRepeatHybrid k` yields exact
     advantage `= 1` for `1`-call `askOnceEnv` against every simulator, refuting dropping the `qρ`
     budget scaling (`not_compose_threshold_drop_budget`).

## Model and scope

All theorems operate in `cslib-frontier`'s **statistical, unbounded-local-computation, call-bounded,
static-corruption, fixed-`n`-party, single-session, pull-only UC port model** (#6043, #11047), not
Canetti's PPT or dynamic-session Theorem 22. Both `ucWithinCalls` (`OracleComp.IsQueryBounded`) and
`Machine.IsBounded` charge `1` per **external oracle query and private random sample**.

## Main definitions

* `Cslib.Crypto.Protocols.UC.absorbAdversaryGameTest`,
  `Cslib.Crypto.Protocols.UC.absorbHybridGameTest`,
  `Cslib.Crypto.Protocols.UC.composeDummyGame`: `UCTest` and `Game` wrappers for adversary and
  hybrid absorption and composed execution.
* `Cslib.Crypto.Protocols.UC.orRepeatHybrid`, `Cslib.Crypto.Protocols.UC.askOnceEnv`:
  `k`-call outer hybrid and `1`-call environment shared by both sharpness separations.
* `Cslib.Crypto.Protocols.UC.bernStepProto`, `Cslib.Crypto.Protocols.UC.falseStepProto`:
  per-query `1 / 2 ^ L` Bernoulli subroutine and `false` ideal reference.
* `Cslib.Crypto.Protocols.UC.thresholdProto`, `Cslib.Crypto.Protocols.UC.falseCountProto`:
  `k`-call threshold trigger subroutine (`0`-indistinguishable below `k` calls) and matching
  counter reference.

## Main results

* `Cslib.Crypto.Protocols.UC.hybridSim_isBounded`,
  `Cslib.Crypto.Protocols.UC.absorbHybrid_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.compose_isBounded`: pointwise `(κ, C)` call-budget bounds.
* `Cslib.Crypto.Protocols.UC.compose_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.compose_indistinguishableWithin_of_transfer`: general-adversary
  concrete universal composition under `ucWithinCalls` and arbitrary `{Resource}` transfers.
* `Cslib.Crypto.Protocols.UC.uc_emulatesWithin_trans_game`,
  `Cslib.Crypto.Protocols.UC.compose_nested_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.compose_trans_indistinguishableWithin`: concrete transitivity and
  modular hybrid chaining.
* `Cslib.Crypto.Protocols.UC.compose_emulatesDummyWithin_of_game`,
  `Cslib.Crypto.Protocols.UC.compose_emulatesWithin_of_game`,
  `Cslib.Crypto.Protocols.UC.compose_emulates_of_game`,
  `Cslib.Crypto.Protocols.UC.emulatesDummyWithin_compose_to_game`,
  `Cslib.Crypto.Protocols.UC.emulatesWithin_compose_to_game`,
  `Cslib.Crypto.Protocols.UC.emulates_compose_to_game`: bridges with `EmulatesDummyWithin`,
  `EmulatesWithin.compose`, and `Emulates.compose`.
* `Cslib.Crypto.Protocols.UC.advantage_compose_bernStep_eq`,
  `Cslib.Crypto.Protocols.UC.not_compose_factor_lt`: exact multiplicative error sharpness.
* `Cslib.Crypto.Protocols.UC.advantage_compose_threshold_eq_one`,
  `Cslib.Crypto.Protocols.UC.not_compose_threshold_drop_budget`: absorbed call-budget sharpness.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

variable {n : ℕ} {In Out NetQ NetR NetQ₁ NetR₁ NetQ₂ NetR₂ NetQ₃ NetR₃ : Type}
variable {SubIn SubOut NQ NR NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}

/-! ### 1. Pointwise `(κ, C)` budgets and general-adversary universal composition -/

/-- `UCTest` wrapper absorbing an adversary `A` into `test.env` for concrete game transfers. -/
@[expose] def absorbAdversaryGameTest (A : Adversary n AdvQ AdvR NetQ NetR)
    (test : UCTest n In Out AdvQ AdvR) : UCTest n In Out NetQ NetR :=
  ⟨test.corrupted, absorbAdversary test.corrupted A test.env, test.aux⟩

/-- `UCTest` wrapper absorbing a hybrid protocol `ρ` into `test.env` for concrete game transfers. -/
@[expose] def absorbHybridGameTest (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (test : UCTest n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))) :
    UCTest n SubIn SubOut (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR) :=
  ⟨test.corrupted, absorbHybrid test.corrupted ρ test.env, test.aux⟩

/-- `Game` view of `UC.compose ρ σ` against `dummyAdversary`. -/
@[expose] noncomputable def composeDummyGame
    (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR)
    (test : UCTest n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))) (κ : ℕ) : Game :=
  ucDummyGame (UC.compose ρ σ) test κ

/-- Pointwise at `(κ, C)`: if subroutine simulator `S κ C` has call budget `qS`, then
`hybridSim S κ C` has call budget `qS + 1`. -/
theorem hybridSim_isBounded
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) (RoutedNetQ n SubIn NQ₂)
      (RoutedNetR SubOut NR₂)} {κ qS : ℕ} {C : Finset (Fin n)} (hS : (S κ C).IsBounded qS) :
    ((hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S) κ C).IsBounded
      (qS + 1) :=
  hybridSim_isBounded_at (κ := κ) (S := fun _ _ => S κ C) (fun _ => hS) C

/-- Pointwise at `(κ, C)`: absorbing a `qρ`-bounded hybrid protocol `ρ κ C` into an environment
`Z κ z` of budget `qZ` yields call budget `ucAbsorbBound qZ qρ = qρ + 1 + qZ * (qρ + 2)`. -/
theorem absorbHybrid_isQueryBounded {C : Finset (Fin n)}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {Z : Environment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))} {κ qρ qZ : ℕ} {z : List Bool}
    (hρ : (ρ κ C).IsBounded qρ) (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    OracleComp.IsQueryBounded (absorbHybrid C ρ Z κ z) (ucAbsorbBound qZ qρ) := by
  dsimp only [absorbHybrid, ucAbsorbBound]
  have h := Machine.isQueryBounded_link
    (isBounded_routeCorrupt C
      (isBounded_hybridWrap (NQ := RoutedNetQ n SubIn NQ) (NR := RoutedNetR SubOut NR) hρ))
    hZ
  exact h.mono (le_of_eq (by ring))

/-- Pointwise at `(κ, C)`: `UC.compose ρ σ κ C` has call budget `(qρ + 1) * (qσ + 1) + qσ`
whenever `ρ κ C` is `qρ`-bounded and `σ κ C` is `qσ`-bounded. -/
theorem compose_isBounded {C : Finset (Fin n)}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {σ : Protocol n SubIn SubOut NQ NR} {κ qρ qσ : ℕ}
    (hρ : (ρ κ C).IsBounded qρ) (hσ : (σ κ C).IsBounded qσ) :
    (UC.compose ρ σ κ C).IsBounded ((qρ + 1) * (qσ + 1) + qσ) :=
  (isBounded_hybridWrap hρ).comp (isBounded_routeCorrupt C hσ)

/-- Arbitrary-resource black-box `compSim` transfer through an abstract budget map `mapRes`
taking any `UCTest` in `WithinOut` to `absorbAdversaryGameTest A test` in `WithinSub`. -/
theorem compSim_indistinguishableWithin_of_transfer {ResourceOut ResourceSub : Type*}
    {π : Protocol n In Out NetQ₁ NetR₁} {φ : Protocol n In Out NetQ₂ NetR₂}
    {S_D : Adversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
      (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂)}
    {WithinOut : ℕ → ResourceOut → UCTest n In Out AdvQ AdvR → Prop}
    {WithinSub : ℕ → ResourceSub → UCTest n In Out (RoutedNetQ n In NetQ₁)
      (RoutedNetR Out NetR₁) → Prop}
    {mapRes : ℕ → ResourceOut → ResourceSub} {ε : ℕ → ResourceSub → ℝ≥0}
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (htransfer : ∀ κ r test, WithinOut κ r test →
      WithinSub κ (mapRes κ r) (absorbAdversaryGameTest A test))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) WithinSub ε) :
    Game.IndistinguishableWithin (ucGame π A) (ucGame φ (compSim S_D A)) WithinOut
      (fun κ r => ε κ (mapRes κ r)) := fun κ r test hW =>
  (le_of_eq (advantage_compSim π φ S_D A test.corrupted test.env κ test.aux)).trans
    (hReal κ (mapRes κ r) (absorbAdversaryGameTest A test) (htransfer κ r test hW))

/-- Arbitrary-resource dummy-adversary single-session hybrid composition through an abstract
budget map `mapRes` taking any outer `UCTest` in `WithinOut` to `absorbHybridGameTest ρ test` in
`WithinSub`. -/
theorem compose_dummy_indistinguishableWithin_of_transfer {ResourceOut ResourceSub : Type*}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S_D : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {WithinOut : ℕ → ResourceOut → UCTest n In Out
      (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)) → Prop}
    {WithinSub : ℕ → ResourceSub → UCTest n SubIn SubOut (RoutedNetQ n SubIn NQ₁)
      (RoutedNetR SubOut NR₁) → Prop}
    {mapRes : ℕ → ResourceOut → ResourceSub} {ε : ℕ → ResourceSub → ℝ≥0}
    (htransfer : ∀ κ r test, WithinOut κ r test →
      WithinSub κ (mapRes κ r) (absorbHybridGameTest ρ test))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) WithinSub ε) :
    Game.IndistinguishableWithin (ucDummyGame (UC.compose ρ π))
      (ucGame (UC.compose ρ φ) (hybridSim S_D)) WithinOut
      (fun κ r => ε κ (mapRes κ r)) := fun κ r test hW =>
  (le_of_eq (advantage_compose ρ π φ S_D test.corrupted test.env κ test.aux)).trans
    (hReal κ (mapRes κ r) (absorbHybridGameTest ρ test) (htransfer κ r test hW))

/-- Arbitrary-resource general-adversary single-session hybrid composition with pointwise `(κ, C)`
call-budget certificate `ucCompSimBound (qD κ C + 1) (qA κ C)` and abstract resource transfer
`WithinOut → WithinSub` along `absorbHybridGameTest ρ (absorbAdversaryGameTest A test)`. -/
theorem compose_indistinguishableWithin_of_transfer {ResourceOut ResourceSub : Type*}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S_D : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {WithinOut : ℕ → ResourceOut → UCTest n In Out AdvQ AdvR → Prop}
    {WithinSub : ℕ → ResourceSub → UCTest n SubIn SubOut (RoutedNetQ n SubIn NQ₁)
      (RoutedNetR SubOut NR₁) → Prop}
    {mapRes : ℕ → ResourceOut → ResourceSub} {ε : ℕ → ResourceSub → ℝ≥0}
    {qD qA : ℕ → Finset (Fin n) → ℕ}
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ C))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) WithinSub ε)
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ C))
    (htransfer : ∀ κ r test, WithinOut κ r test →
      WithinSub κ (mapRes κ r) (absorbHybridGameTest ρ (absorbAdversaryGameTest A test))) :
    let S_out := compSim (hybridSim S_D) A
    (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (qD κ C + 1) (qA κ C))) ∧
      Game.IndistinguishableWithin (ucGame (UC.compose ρ π) A) (ucGame (UC.compose ρ φ) S_out)
        WithinOut (fun κ r => ε κ (mapRes κ r)) :=
  have hDummy := compose_dummy_indistinguishableWithin_of_transfer
    (WithinOut := fun κ r test => WithinSub κ (mapRes κ r) (absorbHybridGameTest ρ test))
    (WithinSub := WithinSub) (mapRes := mapRes) (fun _ _ _ hM => hM) hReal
  ⟨fun κ C => (hA κ C).comp (hybridSim_isBounded (hSD κ C)),
    compSim_indistinguishableWithin_of_transfer A (mapRes := fun _ r => r) htransfer hDummy⟩

/-- **Concrete single-session general-adversary UC composition** (`UC.compose`): in the
statistical, call-bounded, static-corruption, fixed-`n`-party, pull-only UC port model
(#6043, #11047), replacing subroutine `π` by `φ` inside a hybrid protocol `ρ` (`qρ`-bounded)
against any concrete adversary `A` (`qA`-bounded) yields `compSim (hybridSim S_D) A` of call budget
`ucCompSimBound (qD κ + 1) (qA κ)` and error
`fun κ qZ => ε κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))` under `ucWithinCalls`. -/
theorem compose_indistinguishableWithin
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S_D : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {qρ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε)
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    let S_out := compSim (hybridSim S_D) A
    (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (qD κ + 1) (qA κ))) ∧
      Game.IndistinguishableWithin (ucGame (UC.compose ρ π) A) (ucGame (UC.compose ρ φ) S_out)
        ucWithinCalls (fun κ qZ => ε κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))) :=
  compSim_indistinguishableWithin (fun κ C => hybridSim_isBounded (hSD κ C))
    (compose_dummy_indistinguishableWithin hρ hReal) A hA

/-! ### 2. Concrete transitivity, nested hybrid chaining, and bridges -/

/-- Concrete vertical transitivity for dummy-adversary realizations under `ucWithinCalls`:
`π₁ ≈_{ε₁} π₂` and `π₂ ≈_{ε₂} π₃` compose to `compSim S₂₃ S₁₂` of call budget
`ucCompSimBound (qD₂ κ) (qD₁ κ)` and additive error
`fun κ qZ => ε₁ κ qZ + ε₂ κ (ucAbsorbBound qZ (qD₁ κ))`. -/
theorem uc_emulatesDummyWithin_trans_game
    {π₁ : Protocol n In Out NetQ₁ NetR₁} {π₂ : Protocol n In Out NetQ₂ NetR₂}
    {π₃ : Protocol n In Out NetQ₃ NetR₃}
    {S₁₂ : Adversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
      (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂)}
    {S₂₃ : Adversary n (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂)
      (RoutedNetQ n In NetQ₃) (RoutedNetR Out NetR₃)}
    {qD₁ qD₂ : ℕ → ℕ} {ε₁ ε₂ : ℕ → ℕ → ℝ≥0}
    (hS₁ : ∀ κ C, (S₁₂ κ C).IsBounded (qD₁ κ))
    (h₁₂ : Game.IndistinguishableWithin (ucDummyGame π₁) (ucGame π₂ S₁₂) ucWithinCalls ε₁)
    (hS₂ : ∀ κ C, (S₂₃ κ C).IsBounded (qD₂ κ))
    (h₂₃ : Game.IndistinguishableWithin (ucDummyGame π₂) (ucGame π₃ S₂₃) ucWithinCalls ε₂) :
    let S_out := compSim S₂₃ S₁₂
    (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (qD₂ κ) (qD₁ κ))) ∧
      Game.IndistinguishableWithin (ucDummyGame π₁) (ucGame π₃ S_out) ucWithinCalls
        (fun κ qZ => ε₁ κ qZ + ε₂ κ (ucAbsorbBound qZ (qD₁ κ))) :=
  ⟨fun κ C => (hS₁ κ C).comp (hS₂ κ C),
    h₁₂.trans (compSim_indistinguishableWithin hS₂ h₂₃ S₁₂ hS₁).2⟩

/-- Concrete general-adversary transitivity under `ucWithinCalls`: any adversary `A` of budget
`qA` against `π₁` is simulated in `π₃` by `compSim S₂₃ (compSim S₁₂ A)` of call budget
`ucCompSimBound (qD₂ κ) (ucCompSimBound (qD₁ κ) (qA κ))` and additive error
`ε₁ κ (ucAbsorbBound qZ (qA κ)) + ε₂ κ (ucAbsorbBound qZ (ucCompSimBound (qD₁ κ) (qA κ)))`. -/
theorem uc_emulatesWithin_trans_game
    {π₁ : Protocol n In Out NetQ₁ NetR₁} {π₂ : Protocol n In Out NetQ₂ NetR₂}
    {π₃ : Protocol n In Out NetQ₃ NetR₃}
    {S₁₂ : Adversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
      (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂)}
    {S₂₃ : Adversary n (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂)
      (RoutedNetQ n In NetQ₃) (RoutedNetR Out NetR₃)}
    {qD₁ qD₂ qA : ℕ → ℕ} {ε₁ ε₂ : ℕ → ℕ → ℝ≥0}
    (hS₁ : ∀ κ C, (S₁₂ κ C).IsBounded (qD₁ κ))
    (h₁₂ : Game.IndistinguishableWithin (ucDummyGame π₁) (ucGame π₂ S₁₂) ucWithinCalls ε₁)
    (hS₂ : ∀ κ C, (S₂₃ κ C).IsBounded (qD₂ κ))
    (h₂₃ : Game.IndistinguishableWithin (ucDummyGame π₂) (ucGame π₃ S₂₃) ucWithinCalls ε₂)
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    let S₁ := compSim S₁₂ A
    let S_out := compSim S₂₃ S₁
    (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (qD₂ κ) (ucCompSimBound (qD₁ κ) (qA κ)))) ∧
      Game.IndistinguishableWithin (ucGame π₁ A) (ucGame π₃ S_out) ucWithinCalls
        (fun κ qZ => ε₁ κ (ucAbsorbBound qZ (qA κ)) +
          ε₂ κ (ucAbsorbBound qZ (ucCompSimBound (qD₁ κ) (qA κ)))) :=
  have ⟨hB₁, hG₁⟩ := compSim_indistinguishableWithin hS₁ h₁₂ A hA
  have ⟨hB₂, hG₂⟩ := compSim_indistinguishableWithin hS₂ h₂₃ (compSim S₁₂ A) hB₁
  ⟨hB₂, hG₁.trans hG₂⟩

/-- Concrete two-level nested hybrid replacement (`UC.compose ρ₁ (UC.compose ρ₂ _)`), dummy
adversary: yields simulator `hybridSim (hybridSim S_D)` of budget `qD κ + 2` and error
`ε κ (ucAbsorbBound (ucAbsorbBound qZ (qρ₁ κ)) (qρ₂ κ))`. -/
theorem compose_nested_dummy_indistinguishableWithin {MidIn MidOut MidQ MidR : Type}
    {ρ₁ : HybridProtocol n In Out NetQ NetR MidIn MidOut}
    {ρ₂ : HybridProtocol n MidIn MidOut MidQ MidR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S_D : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {qρ₁ qρ₂ qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ₁ : ∀ κ C, (ρ₁ κ C).IsBounded (qρ₁ κ))
    (hρ₂ : ∀ κ C, (ρ₂ κ C).IsBounded (qρ₂ κ))
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε) :
    let S_nest := hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (hybridSim (In := MidIn) (Out := MidOut) (NetQ := MidQ) (NetR := MidR) S_D)
    (∀ κ C, (S_nest κ C).IsBounded (qD κ + 2)) ∧
      Game.IndistinguishableWithin
        (ucDummyGame (UC.compose ρ₁ (UC.compose ρ₂ π)))
        (ucGame (UC.compose ρ₁ (UC.compose ρ₂ φ)) S_nest)
        ucWithinCalls (fun κ qZ => ε κ (ucAbsorbBound (ucAbsorbBound qZ (qρ₁ κ)) (qρ₂ κ))) :=
  ⟨fun κ C => hybridSim_isBounded (hybridSim_isBounded (hSD κ C)),
    compose_dummy_indistinguishableWithin hρ₁ (compose_dummy_indistinguishableWithin hρ₂ hReal)⟩

/-- Concrete two-level nested hybrid replacement (`UC.compose ρ₁ (UC.compose ρ₂ _)`), general
adversary `A` of budget `qA`: yields `compSim (hybridSim (hybridSim S_D)) A` of budget
`ucCompSimBound (qD κ + 2) (qA κ)`. -/
theorem compose_nested_indistinguishableWithin {MidIn MidOut MidQ MidR : Type}
    {ρ₁ : HybridProtocol n In Out NetQ NetR MidIn MidOut}
    {ρ₂ : HybridProtocol n MidIn MidOut MidQ MidR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S_D : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {qρ₁ qρ₂ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ₁ : ∀ κ C, (ρ₁ κ C).IsBounded (qρ₁ κ))
    (hρ₂ : ∀ κ C, (ρ₂ κ C).IsBounded (qρ₂ κ))
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε)
    (A : ExecAdversary n In Out
      (NetQ ⊕ RoutedNetQ n MidIn (MidQ ⊕ RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR MidOut (MidR ⊕ RoutedNetR SubOut NR₁)) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    let S_out := compSim (hybridSim (hybridSim S_D)) A
    (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (qD κ + 2) (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (UC.compose ρ₁ (UC.compose ρ₂ π)) A)
        (ucGame (UC.compose ρ₁ (UC.compose ρ₂ φ)) S_out)
        ucWithinCalls
        (fun κ qZ => ε κ (ucAbsorbBound (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ₁ κ))
          (qρ₂ κ))) :=
  have ⟨hHD, hInd⟩ := compose_nested_dummy_indistinguishableWithin hρ₁ hρ₂ hSD hReal
  compSim_indistinguishableWithin hHD hInd A hA

/-- Concrete modular composition (`RealizesWithin.compose_trans` analogue, dummy adversary):
if `π ≈_{ε₁} φ` with dummy simulator `S₁` (`qD₁`-bounded) and `UC.compose ρ φ ≈_{ε₂} ψ` with dummy
simulator `S₂` (`qD₂`-bounded) where `ρ` is `qρ`-bounded, then `UC.compose ρ π` emulates `ψ` with
dummy simulator `compSim S₂ (hybridSim S₁)` of budget `ucCompSimBound (qD₂ κ) (qD₁ κ + 1)`. -/
theorem compose_trans_dummy_indistinguishableWithin
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {ψ : Protocol n In Out NQ NR}
    {S₁ : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {S₂ : Adversary n
      (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))
      (RoutedNetQ n In NQ) (RoutedNetR Out NR)}
    {qρ qD₁ qD₂ : ℕ → ℕ} {ε₁ ε₂ : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hS₁ : ∀ κ C, (S₁ κ C).IsBounded (qD₁ κ))
    (hπ : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S₁) ucWithinCalls ε₁)
    (hS₂ : ∀ κ C, (S₂ κ C).IsBounded (qD₂ κ))
    (hρψ : Game.IndistinguishableWithin (composeDummyGame ρ φ) (ucGame ψ S₂)
      ucWithinCalls ε₂) :
    let S_out := compSim S₂ (hybridSim S₁)
    (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (qD₂ κ) (qD₁ κ + 1))) ∧
      Game.IndistinguishableWithin (ucDummyGame (UC.compose ρ π)) (ucGame ψ S_out)
        ucWithinCalls
        (fun κ qZ => ε₁ κ (ucAbsorbBound qZ (qρ κ)) + ε₂ κ (ucAbsorbBound qZ (qD₁ κ + 1))) :=
  uc_emulatesDummyWithin_trans_game (fun κ C => hybridSim_isBounded (hS₁ κ C))
    (compose_dummy_indistinguishableWithin hρ hπ) hS₂ hρψ

/-- Concrete general-adversary modular composition (`RealizesWithin.compose_trans` analogue). -/
theorem compose_trans_indistinguishableWithin
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {ψ : Protocol n In Out NQ NR}
    {S₁ : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {S₂ : Adversary n
      (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))
      (RoutedNetQ n In NQ) (RoutedNetR Out NR)}
    {qρ qD₁ qD₂ qA : ℕ → ℕ} {ε₁ ε₂ : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hS₁ : ∀ κ C, (S₁ κ C).IsBounded (qD₁ κ))
    (hπ : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S₁) ucWithinCalls ε₁)
    (hS₂ : ∀ κ C, (S₂ κ C).IsBounded (qD₂ κ))
    (hρψ : Game.IndistinguishableWithin (composeDummyGame ρ φ) (ucGame ψ S₂)
      ucWithinCalls ε₂)
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    let S_out := compSim S₂ (compSim (hybridSim S₁) A)
    (∀ κ C, (S_out κ C).IsBounded
      (ucCompSimBound (qD₂ κ) (ucCompSimBound (qD₁ κ + 1) (qA κ)))) ∧
      Game.IndistinguishableWithin (ucGame (UC.compose ρ π) A) (ucGame ψ S_out) ucWithinCalls
        (fun κ qZ => ε₁ κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ)) +
          ε₂ κ (ucAbsorbBound qZ (ucCompSimBound (qD₁ κ + 1) (qA κ)))) :=
  uc_emulatesWithin_trans_game (fun κ C => hybridSim_isBounded (hS₁ κ C))
    (compose_dummy_indistinguishableWithin hρ hπ) hS₂ hρψ A hA

/-- Lifting a concrete dummy-adversary realization `Game.IndistinguishableWithin` witness with
polynomial budgets `pρ, pD` to `EmulatesDummyWithin (UC.compose ρ π) (UC.compose ρ φ)`. -/
theorem compose_emulatesDummyWithin_of_game
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S_D : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {pρ pD : Polynomial ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hS : S_D.PolyBounded pD)
    (hInd : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε) :
    EmulatesDummyWithin (UC.compose ρ π) (UC.compose ρ φ) (pD + 1)
      (fun pZ κ => ε κ ((absorbPoly pZ pρ).eval κ)) :=
  ⟨hybridSim S_D, hybridSim_polyBounded hS, fun C Z pZ hZ κ z =>
    (compose_dummy_indistinguishableWithin hρ hInd κ (pZ.eval κ) ⟨C, Z, z⟩ (hZ κ z)).trans_eq
      (congrArg (ε κ) (eval_absorbPoly pZ pρ κ).symm)⟩

/-- Lifting a concrete dummy-adversary realization `Game.IndistinguishableWithin` witness with
polynomial budgets `pρ, pD` to `EmulatesWithin (UC.compose ρ π) (UC.compose ρ φ)`. -/
theorem compose_emulatesWithin_of_game
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S_D : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {pρ pD : Polynomial ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hS : S_D.PolyBounded pD)
    (hInd : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε) :
    EmulatesWithin (UC.compose ρ π) (UC.compose ρ φ) (compSimPoly (pD + 1))
      (fun pA pZ κ => ε κ ((absorbPoly (absorbPoly pZ pA) pρ).eval κ)) :=
  (compose_emulatesDummyWithin_of_game hρ hS hInd).emulatesWithin

/-- Lifting a concrete dummy-adversary realization `Game.IndistinguishableWithin` witness with
polynomial budgets and negligible error along polynomial schedules to
`Emulates (UC.compose ρ π) (UC.compose ρ φ)`. -/
theorem compose_emulates_of_game
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S_D : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {pρ pD : Polynomial ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hS : S_D.PolyBounded pD)
    (hInd : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε)
    (hNeg : ∀ pZ : Polynomial ℕ, Negligible (fun κ => ε κ (pZ.eval κ))) :
    Emulates (UC.compose ρ π) (UC.compose ρ φ) :=
  (compose_emulatesWithin_of_game hρ hS hInd).emulates fun pA pZ =>
    hNeg (absorbPoly (absorbPoly pZ pA) pρ)

/-- Every `EmulatesDummyWithin` premise composed with `ρ.PolyBounded pρ` produces a concrete
`Game.IndistinguishableWithin` witness for `UC.compose ρ π` vs `UC.compose ρ φ`. -/
theorem emulatesDummyWithin_compose_to_game
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (h : EmulatesDummyWithin π φ pD ε) :
    ∃ S_D : Adversary n
        (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))
        (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)),
      (∀ κ C, (S_D κ C).IsBounded ((pD + 1).eval κ)) ∧
        Game.IndistinguishableWithin (ucDummyGame (UC.compose ρ π))
          (ucGame (UC.compose ρ φ) S_D) ucWithinCalls
          (fun κ qZ => ε (absorbPoly (Polynomial.C qZ) pρ) κ) := by
  obtain ⟨S_D, hSD, hadv⟩ := h.compose hρ
  refine ⟨S_D, hSD, fun κ qZ test hZ => ?_⟩
  let Z_fix : Environment n In Out
      (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)) := fun _ _ => test.env κ test.aux
  have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hZ
  exact hadv test.corrupted Z_fix (Polynomial.C qZ) hZ_fix κ test.aux

/-- Every `EmulatesWithin` premise composed via `UC.EmulatesWithin.compose` produces a concrete
`Game.IndistinguishableWithin` simulator for every concrete adversary `A` of budget
`qA : ℕ → ℕ`. -/
theorem emulatesWithin_compose_to_game
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (h : EmulatesWithin π φ g ε)
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    ∃ S : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₂)
        (NetR ⊕ RoutedNetR SubOut NR₂) AdvQ AdvR,
      (∀ κ C, (S κ C).IsBounded
        ((compSimPoly (g.comp (Polynomial.X + 1) + 1)).eval (κ + qA κ))) ∧
        Game.IndistinguishableWithin (ucGame (UC.compose ρ π) A)
          (ucGame (UC.compose ρ φ) S) ucWithinCalls
          (fun κ qZ => ε 1 (absorbPoly (absorbPoly (Polynomial.C qZ) (Polynomial.C (qA κ))) pρ)
            κ) := by
  have hComp := h.compose hρ
  let ex (κ : ℕ) :=
    hComp AdvQ AdvR (fun _ => A κ) (Polynomial.C (qA κ))
      fun _ C' => by simpa only [Polynomial.eval_C] using hA κ C'
  refine ⟨fun κ C => (ex κ).choose κ C, fun κ C => ?_, fun κ qZ test hZ => ?_⟩
  · obtain ⟨pS, hS, hSim, _⟩ := (ex κ).choose_spec
    have hle : pS.eval κ ≤ (compSimPoly (g.comp (Polynomial.X + 1) + 1)).eval (κ + qA κ) := by
      simpa only [Polynomial.eval_C] using hSim κ
    exact (hS κ C).mono hle
  · obtain ⟨_, _, _, hbound⟩ := (ex κ).choose_spec
    let Z_fix : Environment n In Out AdvQ AdvR := fun _ _ => test.env κ test.aux
    have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
      rw [Polynomial.eval_C]
      exact hZ
    exact hbound test.corrupted Z_fix (Polynomial.C qZ) hZ_fix κ test.aux

/-- Every `Emulates` premise composed via `UC.Emulates.compose` guarantees concrete vanishing error
along any polynomial resource schedule `pZ` for every polynomially bounded adversary `A`. -/
theorem emulates_compose_to_game
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) (h : Emulates π φ)
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR)
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    ∃ (S : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₂)
        (NetR ⊕ RoutedNetR SubOut NR₂) AdvQ AdvR)
      (pS : Polynomial ℕ), S.PolyBounded pS ∧
        ∀ pZ : Polynomial ℕ, ∃ ε : ℕ → ℕ → ℝ≥0,
          Negligible (fun κ => ε κ (pZ.eval κ)) ∧
            Game.IndistinguishableWithin (ucGame (UC.compose ρ π) A)
              (ucGame (UC.compose ρ φ) S) ucWithinCalls ε := by
  obtain ⟨S, pS, hS, hadv⟩ := (h.compose hρ) AdvQ AdvR A pA hA
  refine ⟨S, pS, hS, fun pZ => ?_⟩
  obtain ⟨ν, hν, hbound⟩ := hadv pZ
  refine ⟨fun κ qZ => if qZ ≤ pZ.eval κ then ν κ else 1, ?_, fun κ qZ test hZ => ?_⟩
  · simpa using hν
  · by_cases hle : qZ ≤ pZ.eval κ
    · simp only [hle, ↓reduceIte]
      let Z_fix : Environment n In Out AdvQ AdvR := fun κ' _ =>
        if κ' = κ then test.env κ test.aux else pure false
      have hZ_fix : Z_fix.PolyBounded pZ := fun κ' _ => by
        dsimp only [Z_fix]
        split_ifs with hκ
        · subst hκ; exact hZ.mono hle
        · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
      simpa only [ucGame, advantage, exec, Machine.run, Z_fix, ↓reduceIte] using
        hbound test.corrupted Z_fix hZ_fix κ test.aux
    · simp only [hle, ↓reduceIte]
      exact Game.advantage_le_one _ _

/-! ### 3. Minimal-query concrete sharpness separations -/

private def readUnitPartyBit : ProbOracleComp (partySpec 1 Unit Bool) Bool :=
  (Option.getD · false) <$> ProbOracleComp.query (spec := partySpec 1 Unit Bool) (0, ())

/-- `1`-query environment invoking party `0` once and outputting its Boolean response. -/
def askOnceEnv : Environment 1 Unit Bool AdvQ AdvR := fun _ _ =>
  (Option.getD · false) <$> ProbOracleComp.query (spec := execSpec 1 Unit Bool AdvQ AdvR)
    (Sum.inl ((0 : Fin 1), ()))

/-- `askOnceEnv` satisfies `ucWithinCalls κ 1` at `C = ∅`. -/
theorem askOnceEnv_withinCalls (κ : ℕ) :
    ucWithinCalls κ 1 (⟨∅, askOnceEnv (AdvQ := AdvQ) (AdvR := AdvR), []⟩) :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (OracleComp.IsCostBounded.query
      (spec := probOracleSpec (execSpec 1 Unit Bool AdvQ AdvR))
      (Sum.inr (Sum.inl ((0 : Fin 1), ()))))

/-- Hybrid protocol calling party `0` of its single-session subroutine `k` times and returning
the logical OR of the `k` answers. -/
def orRepeatHybrid (k : ℕ) : HybridProtocol 1 Unit Bool Unit Unit Unit Bool := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun q _ => match q with
      | .inl _ => (fun b => (some b, ())) <$>
          ((List.finRange k).foldlM (fun acc _ => (fun b => acc || b) <$> readUnitPartyBit) false)
      | .inr _ => pure ((), ()) }

private theorem isQueryBounded_finRange_repeatFoldlM {k : ℕ} (l : List (Fin k)) (acc : Bool) :
    OracleComp.IsQueryBounded
      (l.foldlM (fun a _ => (fun b => a || b) <$> readUnitPartyBit) acc) l.length := by
  induction l generalizing acc with
  | nil => exact OracleComp.IsCostBounded.pure acc 0
  | cons _ js ih =>
    simp only [List.foldlM_cons, List.length_cons]
    have hread : OracleComp.IsQueryBounded readUnitPartyBit 1 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
    exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr hread).bind fun a' =>
      ih a').mono (by omega)

/-- `orRepeatHybrid k` makes at most `k` subroutine party calls per activation. -/
theorem orRepeatHybrid_isBounded (k κ : ℕ) (C : Finset (Fin 1)) :
    (orRepeatHybrid k κ C).IsBounded k := by
  refine ⟨(OracleComp.IsCostBounded.pure () 0).mono (Nat.zero_le k), fun q _ => ?_⟩
  rcases q with p | u
  · dsimp only [orRepeatHybrid, StateT.run]
    have hfold := isQueryBounded_finRange_repeatFoldlM (List.finRange k) false
    rw [List.length_finRange] at hfold
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hfold
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le k)

private noncomputable def bernCoinSample (L : ℕ) : ProbComp Bool :=
  (· == 0) <$> ProbComp.sampleBinaryNat L

private def coinStepProto (coin : ProbComp Bool) : Protocol 1 Unit Bool Unit Unit := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun q _ => match q with
      | .inl _ => (fun b => (some b, ())) <$> ProbOracleComp.sample coin
      | .inr _ => pure ((), ()) }

/-- Single-session `1`-party protocol drawing a fresh `1 / 2 ^ L` Bernoulli bit on each honest
party query. -/
noncomputable def bernStepProto (L : ℕ) : Protocol 1 Unit Bool Unit Unit :=
  coinStepProto (bernCoinSample L)

/-- Ideal stateless `1`-party reference protocol returning `false` on every party query. -/
def falseStepProto : Protocol 1 Unit Bool Unit Unit :=
  coinStepProto (pure false)

private theorem bernCoinSample_eval_true (L : ℕ) :
    (bernCoinSample L).eval true = (1 : ℝ≥0∞) / 2 ^ L := by
  have hmap : (bernCoinSample L).eval =
      (PMF.uniformOfFintype (Fin (2 ^ L))).map (fun i : Fin (2 ^ L) => i.val == 0) := by
    simp only [bernCoinSample, ProbComp.eval_map, ProbComp.eval_sampleBinaryNat, PMF.map_comp]
    rfl
  rw [hmap, PMF.map_apply]
  refine (tsum_eq_single (0 : Fin (2 ^ L)) ?_).trans ?_
  · intro i hi
    have hval : (i.val == 0) = false := beq_false_of_ne (Fin.val_ne_of_ne hi)
    simp [hval]
  · simp [PMF.uniformOfFintype_apply, one_div]

private theorem bernCoinSample_eval_false (L : ℕ) :
    (bernCoinSample L).eval false = (((1 - (1 : ℝ≥0) / 2 ^ L : ℝ≥0) : ℝ≥0∞)) := by
  have hsum := Probability.PMF.apply_true_add_apply_false (bernCoinSample L).eval
  rw [bernCoinSample_eval_true, add_comm] at hsum
  have hsub := ENNReal.eq_sub_of_add_eq (by simp) hsum
  simpa only [← ENNReal.coe_one, ← ENNReal.coe_div (pow_ne_zero L two_ne_zero),
    ← ENNReal.coe_ofNat, ← ENNReal.coe_pow, ← ENNReal.coe_sub] using hsub

private theorem closeTo_bernCoinSample_pure_false (L : ℕ) :
    CloseTo (bernCoinSample L).eval (PMF.pure false) ((1 : ℝ≥0∞) / 2 ^ L) := by
  rw [closeTo_pure_iff]
  have hcompl : ({false}ᶜ : Set Bool) = {true} := by ext b; cases b <;> simp
  rw [hcompl, PMF.toOuterMeasure_apply_singleton, bernCoinSample_eval_true]

/-- **Subroutine upper bound (`≤ qZ * (1 / 2 ^ L)`)**: `bernStepProto L` and `falseStepProto` are
`ucWithinCalls`-indistinguishable against the dummy adversary with error `qZ * (1 / 2 ^ L)` (hence
`1 / 2 ^ L` at `qZ = 1`). -/
theorem bernStepProto_dummy_indistinguishableWithin (L : ℕ) :
    Game.IndistinguishableWithin (ucDummyGame (bernStepProto L))
      (ucGame falseStepProto (dummyAdversary 1 _ _)) ucWithinCalls
      (fun _ qZ => (qZ : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L)) := by
  intro κ qZ test hZ
  have hN : ProbOracleComp.IsQueryBounded (test.env κ test.aux) qZ :=
    hZ.of_le fun q => by cases q <;> simp
  have hstep : ∀ (C : Finset (Fin 1)) q s, CloseTo
      ((Machine.closeEval (((bernStepProto L κ C).handle q).run s)).map (Prod.map _root_.id id))
      (Machine.closeEval (((falseStepProto κ C).handle q).run s))
      ((((1 : ℝ≥0) / 2 ^ L : ℝ≥0) : ℝ≥0∞)) := fun C q s => by
    rcases q with ⟨i, u⟩ | u
    · change CloseTo
        ((Machine.closeEval
            ((fun b => (some b, ())) <$> ProbOracleComp.sample (bernCoinSample L))).map id)
        (Machine.closeEval
            ((fun b => (some b, ())) <$> ProbOracleComp.sample (pure false))) _
      rw [PMF.map_id, Machine.closeEval_map, Machine.closeEval_map, Machine.closeEval_sample,
        Machine.closeEval_sample, ProbComp.eval_pure]
      have h := (closeTo_bernCoinSample_pure_false L).map (fun b => (some b, ()))
      simpa only [PMF.pure_map, ENNReal.coe_div (pow_ne_zero L two_ne_zero), ENNReal.coe_one,
        ENNReal.coe_pow, ENNReal.coe_ofNat] using h
    · have hSame₁ : ((bernStepProto L κ C).handle (.inr u)).run s = pure ((), s) := rfl
      have hSame₂ : ((falseStepProto κ C).handle (.inr u)).run s = pure ((), s) := rfl
      rw [hSame₁, hSame₂]
      change CloseTo
        ((Machine.closeEval (pure ((), s))).map (Prod.map _root_.id id))
        (Machine.closeEval (pure ((), s))) _
      rw [Machine.closeEval_pure, PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
  have hrun := Machine.indistinguishableWithin_run
    (M₁ := fun _ => corruptRouter test.corrupted (bernStepProto L κ test.corrupted))
    (M₂ := fun _ => corruptRouter test.corrupted (falseStepProto κ test.corrupted))
    (δ := fun _ => (0 : ℝ≥0)) (ε := fun _ => (1 : ℝ≥0) / 2 ^ L)
    (fun _ => id)
    (fun _ => by
      change CloseTo ((ProbComp.eval (pure ())).map id) (ProbComp.eval (pure ())) _
      rw [ProbComp.eval_pure, PMF.map_id]
      exact (CloseTo.refl _).mono zero_le)
    (fun _ => closeTo_closeEval_corruptRouter_handle test.corrupted
      (bernStepProto L κ test.corrupted) (falseStepProto κ test.corrupted) id
      (hstep test.corrupted))
    κ qZ (fun _ => test.env κ test.aux) hN
  simpa only [ucDummyGame, ucGame, exec_dummyAdversary, zero_add] using hrun

private theorem eval_exec_askOnceEnv_eq_dummy {NQ NR AdvQ AdvR : Type}
    (π : Protocol 1 Unit Bool NQ NR)
    (S : ExecAdversary 1 Unit Bool NQ NR AdvQ AdvR) (κ : ℕ) :
    (exec π S ∅ askOnceEnv κ []).eval =
      (exec π (dummyAdversary 1 _ _) ∅ askOnceEnv κ []).eval := by
  rw [exec_eq_exec_dummy π S, exec_dummyAdversary, exec_dummyAdversary]
  have habs :
      absorbAdversary ∅ S askOnceEnv κ [] =
        ProbOracleComp.sample (S κ ∅).init >>= fun _ => askOnceEnv κ [] := by
    dsimp only [absorbAdversary, Machine.link, liftAdversary, askOnceEnv]
    refine congrArg (ProbOracleComp.sample (S κ ∅).init >>= ·) (funext fun sS => ?_)
    change Prod.fst <$> (Machine.liftRight (partySpec 1 Unit Bool) (S κ ∅)).runFrom
        ((Option.getD · false) <$>
          ProbOracleComp.query (spec := execSpec 1 Unit Bool AdvQ AdvR) (Sum.inl ((0 : Fin 1), ())))
        sS = _
    rw [Machine.runFrom_map, Machine.runFrom_query]
    change Prod.fst <$> (Prod.map (Option.getD · false) _root_.id <$>
        (StateT.lift (ProbOracleComp.query
          (spec := execSpec 1 Unit Bool _ _) (Sum.inl ((0 : Fin 1), ())))).run sS) = _
    rw [StateT.run_lift]
    simp [Functor.map_map, bind_pure_comp]
  rw [habs, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  refine congrArg (corruptRouter ∅ (π κ ∅)).init.eval.bind (funext fun s => ?_)
  rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, Machine.closeEval_bind,
    Machine.closeEval_sample, PMF.map_bind]
  dsimp only
  exact PMF.bind_const _ _

private noncomputable def evalCoinFold (p : PMF Bool) : ∀ {k : ℕ}, List (Fin k) → Bool → PMF Bool
  | _, [], acc => PMF.pure acc
  | _, _ :: js, acc => p.bind fun b => evalCoinFold p js (acc || b)

private theorem evalCoinFold_true (p : PMF Bool) {k : ℕ} (l : List (Fin k)) :
    evalCoinFold p l true = PMF.pure true := by
  induction l with
  | nil => simp [evalCoinFold]
  | cons _ js ih => simp only [evalCoinFold, Bool.true_or, ih, PMF.bind_const]

private theorem evalCoinFold_pure_false {k : ℕ} (l : List (Fin k)) (acc : Bool) :
    evalCoinFold (PMF.pure false) l acc = PMF.pure acc := by
  induction l with
  | nil => simp [evalCoinFold]
  | cons _ js ih => simp only [evalCoinFold, PMF.pure_bind, Bool.or_false, ih]

private theorem evalCoinFold_false_apply_false (p : PMF Bool) {k : ℕ} (l : List (Fin k)) :
    (evalCoinFold p l false) false = (p false) ^ l.length := by
  induction l with
  | nil => simp [evalCoinFold]
  | cons _ js ih =>
    simp only [evalCoinFold, PMF.bind_apply, List.length_cons, pow_succ']
    rw [tsum_fintype, Fintype.sum_bool]
    simp [evalCoinFold_true, PMF.pure_apply, ih]

private theorem eval_exec_compose_orRepeat_eq_runWith
    (π : Protocol 1 Unit Bool Unit Unit) {κ : ℕ} (s₀ : (corruptRouter ∅ (π κ ∅)).State)
    (hinit : (corruptRouter ∅ (π κ ∅)).init.eval = PMF.pure s₀) {k : ℕ}
    (S : ExecAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))) :
    (exec (UC.compose (orRepeatHybrid k) π) S ∅ askOnceEnv κ []).eval =
      (ProbOracleComp.runWith
        (fun q t => Machine.closeEval (((corruptRouter ∅ (π κ ∅)).handle (.inl q)).run t))
        ((List.finRange k).foldlM
          (fun acc _ => (fun b => acc || b) <$> readUnitPartyBit) false) s₀).map Prod.fst := by
  have hlink :
      absorbHybrid ∅ (orRepeatHybrid k) askOnceEnv κ [] =
        liftParty (NetQ := RoutedNetQ 1 Unit Unit) (NetR := RoutedNetR Bool Unit)
          ((List.finRange k).foldlM
            (fun acc _ => (fun b => acc || b) <$> readUnitPartyBit) false) := by
    dsimp only [absorbHybrid, Machine.link, askOnceEnv, routeCorrupt, hybridWrap,
      hybridWrapWith, orRepeatHybrid]
    rw [ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_map, Machine.runFrom_query]
    simp only [Finset.notMem_empty, ↓reduceIte, StateT.run, liftParty_map, Functor.map_map]
    exact id_map _
  rw [eval_exec_askOnceEnv_eq_dummy, exec_compose_dummy, exec_dummyAdversary, hlink,
    Machine.eval_run_eq_bind_closeEval, hinit, PMF.pure_bind, closeEval_runFrom_liftParty]

private theorem runWith_coinStep_foldlM {k : ℕ} (p : PMF Bool)
    (oracle : (q : Fin 1 × Unit) → Unit → PMF (partySpec 1 Unit Bool q × Unit))
    (horacle : oracle ((0 : Fin 1), ()) () = PMF.map (fun b => (some b, ())) p)
    (l : List (Fin k)) (acc : Bool) :
    (ProbOracleComp.runWith oracle
        (l.foldlM (fun a _ => (fun b => a || b) <$> readUnitPartyBit) acc) ()).map Prod.fst =
      evalCoinFold p l acc := by
  induction l generalizing acc with
  | nil => simp [evalCoinFold]
  | cons _ js ih =>
    rw [List.foldlM_cons, ProbOracleComp.runWith_bind, readUnitPartyBit,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      horacle, PMF.map_comp, PMF.map_comp, PMF.bind_map, PMF.map_bind]
    rw [evalCoinFold]
    refine congrArg p.bind (funext fun b => ?_)
    exact ih (acc || b)

private theorem eval_exec_compose_orRepeat_coinStep {k : ℕ} (coin : ProbComp Bool) (κ : ℕ)
    (S : ExecAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))) :
    (exec (UC.compose (orRepeatHybrid k) (coinStepProto coin)) S ∅ askOnceEnv κ []).eval =
      evalCoinFold coin.eval (List.finRange k) false := by
  have hinit : (corruptRouter ∅ (coinStepProto coin κ ∅)).init.eval = PMF.pure () :=
    ProbComp.eval_pure _
  rw [eval_exec_compose_orRepeat_eq_runWith (coinStepProto coin) () hinit S]
  refine runWith_coinStep_foldlM coin.eval
    (fun q t => Machine.closeEval
      (((corruptRouter ∅ (coinStepProto coin κ ∅)).handle (.inl q)).run t))
    ?_ (List.finRange k) false
  rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty _)]
  dsimp only [coinStepProto, StateT.run]
  rw [Machine.closeEval_map, Machine.closeEval_sample]

/-- **Exact single-session error amplification (`= 1 - (1 - 1 / 2 ^ L) ^ k`)**: against ANY
(possibly unbounded) simulator `S`, `1`-call `askOnceEnv` distinguishes
`UC.compose (orRepeatHybrid k) (bernStepProto L)` vs
`UC.compose (orRepeatHybrid k) falseStepProto` with exact advantage `1 - (1 - 1 / 2 ^ L) ^ k`. -/
theorem advantage_compose_bernStep_eq (k L : ℕ)
    (S : ExecAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
    (κ : ℕ) :
    Game.advantage
        (ucDummyGame (UC.compose (orRepeatHybrid k) (bernStepProto L)) ⟨∅, askOnceEnv, []⟩ κ)
        (ucGame (UC.compose (orRepeatHybrid k) falseStepProto) S ⟨∅, askOnceEnv, []⟩ κ) =
      1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k := by
  have hreal :
      ucDummyGame (UC.compose (orRepeatHybrid k) (bernStepProto L)) ⟨∅, askOnceEnv, []⟩ κ =
        evalCoinFold (bernCoinSample L).eval (List.finRange k) false :=
    eval_exec_compose_orRepeat_coinStep (bernCoinSample L) κ (dummyAdversary 1 _ _)
  have hideal :
      ucGame (UC.compose (orRepeatHybrid k) falseStepProto) S ⟨∅, askOnceEnv, []⟩ κ =
        PMF.pure false := by
    rw [ucGame, falseStepProto, eval_exec_compose_orRepeat_coinStep (pure false) κ S,
      ProbComp.eval_pure, evalCoinFold_pure_false]
  have hfalse :
      (ucDummyGame (UC.compose (orRepeatHybrid k) (bernStepProto L)) ⟨∅, askOnceEnv, []⟩ κ)
        false = (((1 - (1 : ℝ≥0) / 2 ^ L) ^ k : ℝ≥0) : ℝ≥0∞) := by
    rw [hreal, evalCoinFold_false_apply_false, List.length_finRange, bernCoinSample_eval_false,
      ENNReal.coe_pow]
  have htrue :
      (ucDummyGame (UC.compose (orRepeatHybrid k) (bernStepProto L)) ⟨∅, askOnceEnv, []⟩ κ)
        true = (((1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k : ℝ≥0) : ℝ≥0∞)) := by
    have hsum := Probability.PMF.apply_true_add_apply_false
      (ucDummyGame (UC.compose (orRepeatHybrid k) (bernStepProto L)) ⟨∅, askOnceEnv, []⟩ κ)
    rw [hfalse] at hsum
    have hsub := ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top hsum
    simpa only [← ENNReal.coe_one, ← ENNReal.coe_sub] using hsub
  rw [hideal, Game.advantage_pure_false, Game.succProbability, htrue, ENNReal.toNNReal_coe]

/-- **Sharpness of the `k`-factor multiplicative error**: for every `k : ℕ` and factor `c < k`,
there exists `L : ℕ` where `bernStepProto L` vs `falseStepProto` has dummy-adversary `1`-call
error `1 / 2 ^ L`, yet NO simulator `S` can achieve error at most `c * (1 / 2 ^ L)` at `(0, 1)` for
`UC.compose (orRepeatHybrid k)` via `Game.IndistinguishableWithin.not_of_lt`. -/
theorem not_compose_factor_lt (k : ℕ) {c : ℝ≥0} (hc : c < k) :
    ∃ L : ℕ,
      Game.IndistinguishableWithin (ucDummyGame (bernStepProto L))
        (ucGame falseStepProto (dummyAdversary 1 _ _)) ucWithinCalls
        (fun _ qZ => (qZ : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L)) ∧
      ∀ S : ExecAdversary 1 Unit Bool
          (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
          (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
          (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)),
        ∀ ε_bad : ℕ → ℕ → ℝ≥0, ε_bad 0 1 ≤ c * ((1 : ℝ≥0) / 2 ^ L) →
          ¬ Game.IndistinguishableWithin
              (ucDummyGame (UC.compose (orRepeatHybrid k) (bernStepProto L)))
              (ucGame (UC.compose (orRepeatHybrid k) falseStepProto) S) ucWithinCalls ε_bad := by
  have hgap : (0 : ℝ) < (k : ℝ) - c := sub_pos.mpr (by exact_mod_cast hc)
  have htend :
      Filter.Tendsto (fun L : ℕ => (k : ℝ) ^ 2 / 2 / (2 : ℝ) ^ L) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨L, hL⟩ := (htend.eventually_lt_const hgap).exists
  refine ⟨L, bernStepProto_dummy_indistinguishableWithin L, fun S ε_bad hbad => ?_⟩
  refine Game.IndistinguishableWithin.not_of_lt 0 1 ⟨∅, askOnceEnv, []⟩
    (askOnceEnv_withinCalls 0) ?_
  rw [advantage_compose_bernStep_eq]
  have hdiv_le : (1 : ℝ≥0) / 2 ^ L ≤ 1 :=
    div_le_self zero_le_one (by exact_mod_cast Nat.one_le_two_pow)
  have hpow_le : ((1 : ℝ≥0) - (1 : ℝ≥0) / 2 ^ L) ^ k ≤ 1 :=
    pow_le_one₀ zero_le tsub_le_self
  have hp1 : 1 / (2 : ℝ) ^ L ≤ 1 := by exact_mod_cast hdiv_le
  have hpoly : (1 - 1 / (2 : ℝ) ^ L) ^ k ≤
      1 - k * (1 / (2 : ℝ) ^ L) + (k * (1 / (2 : ℝ) ^ L)) ^ 2 / 2 :=
    (Real.one_sub_pow_le_exp hp1 le_rfl).trans
      (Real.exp_neg_le_one_sub_add_sq_div_two (by positivity))
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ L := by positivity
  have hmul : (k : ℝ) ^ 2 / 2 * (1 / (2 : ℝ) ^ L) < (k : ℝ) - c := by
    rw [mul_one_div]
    exact hL
  have hstrict : (c : ℝ) * (1 / (2 : ℝ) ^ L) < 1 - (1 - 1 / (2 : ℝ) ^ L) ^ k := by
    nlinarith [mul_lt_mul_of_pos_right hmul hpos]
  have hnn : c * ((1 : ℝ≥0) / 2 ^ L) < 1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k := by
    refine NNReal.coe_lt_coe.mp ?_
    simpa only [NNReal.coe_sub hpow_le, NNReal.coe_pow, NNReal.coe_sub hdiv_le,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_ofNat] using hstrict
  exact lt_of_le_of_lt hbad hnn

private def countStepProto (step : ℕ → Bool × ℕ) : Protocol 1 Unit Bool Unit Unit := fun _ _ =>
  { State := ℕ
    init := pure 0
    handle := fun q c => match q with
      | .inl _ => pure (some (step c).1, (step c).2)
      | .inr _ => pure ((), c) }

/-- Deterministic `1`-party counter protocol returning `false` on its first `k - 1` party
queries and `true` from the `k`-th party query onward (`k ≥ 1`). -/
@[expose] def thresholdProto (k : ℕ) : Protocol 1 Unit Bool Unit Unit := fun _ _ =>
  { State := ℕ
    init := pure 0
    handle := fun q c => match q with
      | .inl _ => pure (some (decide (k ≤ c + 1)), c + 1)
      | .inr _ => pure ((), c) }

/-- Matching counter reference returning `false` on every party query while advancing state
identically to `thresholdProto`. -/
@[expose] def falseCountProto : Protocol 1 Unit Bool Unit Unit := fun _ _ =>
  { State := ℕ
    init := pure 0
    handle := fun q c => match q with
      | .inl _ => pure (some false, c + 1)
      | .inr _ => pure ((), c) }

private theorem runWith_eq_of_add_lt {ιE : Type} {E : ιE → Type} {k : ℕ}
    (o₁ o₂ : (q : ιE) → ℕ → PMF (E q × ℕ))
    (ho : ∀ q (c : ℕ), c + 1 < k → o₁ q c = o₂ q c ∧
      ∀ r c', (r, c') ∈ (o₂ q c).support → c' ≤ c + 1)
    {α : Type} (prog : ProbOracleComp E α)
    {m c : ℕ} (hm : OracleComp.IsQueryBounded prog m) (hcm : c + m < k) :
    ProbOracleComp.runWith o₁ prog c = ProbOracleComp.runWith o₂ prog c := by
  induction prog using ProbOracleComp.induction generalizing m c with
  | pure a => rfl
  | sample_bind i_coin cont ih =>
    rw [ProbOracleComp.sample_unifFin] at hm
    have ⟨hm₁, hm₂⟩ :=
      (OracleComp.IsCostBounded.liftBind_iff (spec := probOracleSpec E)
        (q := Sum.inl i_coin) (cont := cont)).mp hm
    rcases m with _ | m
    · exact absurd hm₁ (by simp)
    · rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind]
      exact congrArg ((ProbComp.unifFin i_coin).eval.bind)
        (funext fun x => ih x (by simpa only [Nat.add_sub_cancel] using hm₂ x) (by omega))
  | query_bind q cont ih =>
    dsimp only [ProbOracleComp.query] at hm
    have ⟨hm₁, hm₂⟩ :=
      (OracleComp.IsCostBounded.liftBind_iff (spec := probOracleSpec E)
        (q := Sum.inr q) (cont := cont)).mp hm
    rcases m with _ | m
    · exact absurd hm₁ (by simp)
    · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_query]
      have hstep := ho q c (by omega)
      rw [hstep.1]
      refine PMF.ext fun y => by
        simp only [PMF.bind_apply]
        refine tsum_congr fun p => ?_
        by_cases hp : p ∈ (o₂ q c).support
        · rw [ih p.1 (by simpa only [Nat.add_sub_cancel] using hm₂ p.1)
            (lt_of_le_of_lt (Nat.add_le_add_right (hstep.2 p.1 p.2 hp) m) (by omega))]
        · rw [PMF.mem_support_iff, not_not] at hp
          simp [hp]

/-- **Below-`k`-calls dummy indistinguishability (`0` error for `qZ < k`)**: against any
dummy-adversary environment making fewer than `k` calls (`ucWithinCalls κ qZ` with `qZ < k`),
`thresholdProto k` is identically distributed (`0` error) to `falseCountProto`. -/
theorem thresholdProto_dummy_indistinguishableWithin (k : ℕ) :
    Game.IndistinguishableWithin (ucDummyGame (thresholdProto k))
      (ucGame falseCountProto (dummyAdversary 1 _ _)) ucWithinCalls
      (fun _ qZ => if qZ < k then 0 else 1) := by
  intro κ qZ test hZ
  by_cases hlt : qZ < k
  · simp only [hlt, ↓reduceIte, nonpos_iff_eq_zero, ucDummyGame, ucGame, exec_dummyAdversary]
    dsimp only [corruptRouter, thresholdProto, falseCountProto]
    rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval,
      ProbComp.eval_pure, PMF.pure_bind, PMF.pure_bind,
      Machine.closeEval_runFrom, Machine.closeEval_runFrom]
    rw [runWith_eq_of_add_lt _ _ ?_ (test.env κ test.aux) hZ (by simpa only [zero_add] using hlt)]
    · exact Game.advantage_self _
    · intro q c hc
      have hlt' : ¬ (k ≤ c + 1) := by omega
      rcases q with ⟨i, _⟩ | ⟨⟨i, _⟩ | _⟩
      · by_cases hi : i ∈ test.corrupted
        · simp [hi, StateT.run_pure]
        · simp [StateT.run, hi, hlt']
      · by_cases hi : i ∈ test.corrupted
        · simp only [routeNet, hi, ↓reduceIte, StateT.run_map]
          simp [StateT.run, hlt']
        · simp [routeNet, hi, StateT.run_pure]
      · simp only [routeNet, StateT.run_map]
        simp [StateT.run]
  · simp only [hlt, ↓reduceIte]
    exact Game.advantage_le_one _ _

private theorem runWith_countStep_foldlM {k : ℕ} (step : ℕ → Bool × ℕ)
    (oracle : (q : Fin 1 × Unit) → ℕ → PMF (partySpec 1 Unit Bool q × ℕ))
    (horacle : ∀ c, oracle ((0 : Fin 1), ()) c = PMF.pure (some (step c).1, (step c).2))
    (l : List (Fin k)) (acc : Bool) (c : ℕ) :
    (ProbOracleComp.runWith oracle
        (l.foldlM (fun a _ => (fun b => a || b) <$> readUnitPartyBit) acc) c).map Prod.fst =
      PMF.pure
        (l.foldl (fun (p : Bool × ℕ) _ => (p.1 || (step p.2).1, (step p.2).2)) (acc, c)).1 := by
  induction l generalizing acc c with
  | nil => simp
  | cons _ js ih =>
    rw [List.foldlM_cons, ProbOracleComp.runWith_bind, readUnitPartyBit,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      horacle c, PMF.pure_map, PMF.pure_map, PMF.pure_bind, List.foldl_cons]
    exact ih (acc || (step c).1) (step c).2

private theorem eval_exec_compose_orRepeat_countStep {k : ℕ} (step : ℕ → Bool × ℕ) (κ : ℕ)
    (S : ExecAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))) :
    (exec (UC.compose (orRepeatHybrid k) (countStepProto step)) S ∅ askOnceEnv κ []).eval =
      PMF.pure
        ((List.finRange k).foldl
          (fun (p : Bool × ℕ) _ => (p.1 || (step p.2).1, (step p.2).2)) (false, 0)).1 := by
  have hinit : (corruptRouter ∅ (countStepProto step κ ∅)).init.eval = PMF.pure (0 : ℕ) :=
    ProbComp.eval_pure _
  rw [eval_exec_compose_orRepeat_eq_runWith (countStepProto step) (0 : ℕ) hinit S]
  refine runWith_countStep_foldlM step
    (fun q t => Machine.closeEval
      (((corruptRouter ∅ (countStepProto step κ ∅)).handle (.inl q)).run t))
    (fun c => by rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty _)]; rfl)
    (List.finRange k) false 0

private theorem foldl_falseCount_fst {k : ℕ} (l : List (Fin k)) (c : ℕ) :
    (l.foldl (fun (p : Bool × ℕ) _ => (p.1 || false, p.2 + 1)) (false, c)).1 = false := by
  induction l generalizing c with
  | nil => rfl
  | cons _ js ih => simpa only [List.foldl_cons, Bool.false_or] using ih (c + 1)

private theorem foldl_threshold_fst {k : ℕ} (l : List (Fin k)) (acc : Bool) (c : ℕ) :
    (l.foldl (fun (p : Bool × ℕ) _ => (p.1 || decide (k ≤ p.2 + 1), p.2 + 1)) (acc, c)).1 =
      (acc || (!l.isEmpty && decide (k ≤ c + l.length))) := by
  induction l generalizing acc c with
  | nil => simp
  | cons _ js ih =>
    rw [List.foldl_cons, ih]
    rcases js with _ | ⟨y, ys⟩
    · simp
    · cases h1 : decide (k ≤ c + 1)
      · simp [show c + 1 + (ys.length + 1) = c + (ys.length + 1 + 1) from by omega]
      · simp only [decide_eq_true_eq] at h1
        have h2 : decide (k ≤ c + (ys.length + 1 + 1)) = true :=
          decide_eq_true (by omega)
        simp [List.isEmpty_cons, List.length_cons, h2]

/-- **Exact absorbed-budget break (`= 1`)**: for `1 ≤ k`, against ANY (possibly unbounded)
simulator `S`, `1`-call `askOnceEnv` distinguishes
`UC.compose (orRepeatHybrid k) (thresholdProto k)` from
`UC.compose (orRepeatHybrid k) falseCountProto` with exact advantage `= 1`. -/
theorem advantage_compose_threshold_eq_one {k : ℕ} (hk : 1 ≤ k)
    (S : ExecAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
    (κ : ℕ) :
    Game.advantage
        (ucDummyGame (UC.compose (orRepeatHybrid k) (thresholdProto k)) ⟨∅, askOnceEnv, []⟩ κ)
        (ucGame (UC.compose (orRepeatHybrid k) falseCountProto) S ⟨∅, askOnceEnv, []⟩ κ) = 1 := by
  have hreal :
      ucDummyGame (UC.compose (orRepeatHybrid k) (thresholdProto k)) ⟨∅, askOnceEnv, []⟩ κ =
        PMF.pure true := by
    rw [ucDummyGame, ucGame,
      show thresholdProto k = countStepProto (fun c => (decide (k ≤ c + 1), c + 1)) from rfl,
      eval_exec_compose_orRepeat_countStep, foldl_threshold_fst, List.length_finRange,
      List.isEmpty_eq_false_iff.mpr (by simp [List.finRange, Nat.ne_of_gt hk])]
    simp
  have hideal :
      ucGame (UC.compose (orRepeatHybrid k) falseCountProto) S ⟨∅, askOnceEnv, []⟩ κ =
        PMF.pure false := by
    rw [ucGame, show falseCountProto = countStepProto (fun c => (false, c + 1)) from rfl,
      eval_exec_compose_orRepeat_countStep, foldl_falseCount_fst]
  rw [hreal, hideal, Game.advantage_pure_false]
  simp [Game.succProbability, PMF.pure_apply]

/-- **Sharpness of the absorbed call-budget `qρ` factor**: for `2 ≤ k`, `thresholdProto k` vs
`falseCountProto` satisfies `ucWithinCalls` indistinguishability with error
`if qZ < k then 0 else 1` (`0` for all `qZ < k`, including `qZ = 1`), yet NO simulator `S`
satisfies any naive composed bound dropping `qρ` scaling (`qSub 1 k < k`). -/
theorem not_compose_threshold_drop_budget {k : ℕ} (hk : 2 ≤ k)
    {qSub : ℕ → ℕ → ℕ} (hdrop : qSub 1 k < k) :
    Game.IndistinguishableWithin (ucDummyGame (thresholdProto k))
      (ucGame falseCountProto (dummyAdversary 1 _ _)) ucWithinCalls
      (fun _ qZ => if qZ < k then 0 else 1) ∧
    ∀ S : ExecAdversary 1 Unit Bool
        (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
        (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
        (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)),
      ¬ Game.IndistinguishableWithin
          (ucDummyGame (UC.compose (orRepeatHybrid k) (thresholdProto k)))
          (ucGame (UC.compose (orRepeatHybrid k) falseCountProto) S)
          ucWithinCalls (fun _ qZ => if qSub qZ k < k then 0 else 1) :=
  ⟨thresholdProto_dummy_indistinguishableWithin k, fun S =>
    Game.IndistinguishableWithin.not_of_lt 0 1 ⟨∅, askOnceEnv, []⟩ (askOnceEnv_withinCalls 0) (by
      rw [advantage_compose_threshold_eq_one (Nat.le_of_succ_le hk)]
      simp [hdrop])⟩

end Cslib.Crypto.Protocols.UC
