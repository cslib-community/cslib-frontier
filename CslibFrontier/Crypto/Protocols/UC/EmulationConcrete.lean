/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Rational
import CslibFrontier.Probability.PMF.Bool
import Mathlib.Tactic.Ring

/-!
# Pointwise concrete UC emulation, transitivity, and sharpness separations

This module provides original library infrastructure (no cited result) equipping plain
static-corruption UC emulation (`CslibFrontier.Crypto.Protocols.UC.Emulation`) with explicit
non-polynomial pointwise call budgets (`ConcreteEmulatesWithin`), `{Resource : Type*}`-general
`Game.IndistinguishableWithin` transfers, multiplicative simulator-budget composition, and
minimal-query sharpness separations in the statistical, call-bounded, fixed-`n`-party, pull-only UC
port model (#6043, #11047).

## Model and scope

* **Pointwise interaction budgets:** Unlike `UC.EmulatesWithin` (which packs simulator overheads and
  error bounds inside `Polynomial ℕ`), `ConcreteEmulatesWithin π φ simBudget ε` tracks explicit
  call-budget functions `qA : ℕ → ℕ`, `simBudget : (ℕ → ℕ) → ℕ → ℕ`, and concrete advantage
  surfaces `ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0` against `ucWithinCalls` (`OracleComp.IsQueryBounded` and
  `Machine.IsBounded`, charging `1` per external oracle query and `1` per private random sample).
* **Exact transitivity and multiplicative budgets:** Pointwise transitivity
  (`ConcreteEmulatesWithin.trans`) composes simulator budgets `sim₂₃ (sim₁₂ qA)` directly without
  polynomial normalization and adds concrete errors `ε₁₂ + ε₂₃`, alongside `compSim` budget
  associativity (`ucCompSimBound_assoc`) and two-stage chains (`compSim_trans_isBounded`).
* **Sharpness separations:**
  1. `initBitProto` attains exact `ε₁ + ε₂` additive transitivity advantage (including `= 1`)
     against every simulator on a `1`-query environment (`askBitOnceEnv`).
  2. `netThreshProto` proves exact `= 1` advantage against any simulator whose per-activation call
     budget drops strictly below a multiplicative `d₂ * d₁ * qA` target (`probeSimEnv`).
  3. `partyThreshProto` matches `falseConstProto` with `0` advantage for all environments within `k`
     calls at `C = ∅` (and `q = 0` universally across `C`), while `k + 1` calls achieve `= 1`
     advantage against every adversary and simulator (`repeatAskPartyEnv`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.ConcreteEmulatesWithin`: pointwise concrete UC emulation over
  arbitrary `ℕ → ℕ` call-budget schedules without polynomial overhead wrapping.
* `Cslib.Crypto.Protocols.UC.initBitProto`, `Cslib.Crypto.Protocols.UC.askBitOnceEnv`:
  one-bit-initialized protocol and `1`-query distinguisher witnessing exact `ε₁ + ε₂` additive
  transitivity tightness.
* `Cslib.Crypto.Protocols.UC.netThreshProto`, `Cslib.Crypto.Protocols.UC.repeatNetAdv`,
  `Cslib.Crypto.Protocols.UC.scaleNetSim`, `Cslib.Crypto.Protocols.UC.probeSimEnv`:
  network-call-threshold protocol, `qA`-call adversary, `d`-fold simulator, and `2`-query
  distinguisher witnessing multiplicative simulator call-budget sharpness.
* `Cslib.Crypto.Protocols.UC.partyThreshProto`, `Cslib.Crypto.Protocols.UC.falseConstProto`,
  `Cslib.Crypto.Protocols.UC.repeatAskPartyEnv`: party-call-threshold protocol, constant-`false`
  reference protocol, and `m`-query distinguisher witnessing exact `k` vs `k + 1` budget sharpness.

## Main results

* `Cslib.Crypto.Protocols.UC.concreteEmulatesWithin_iff_advantage`,
  `Cslib.Crypto.Protocols.UC.emulatesWithin_to_concreteEmulatesWithin`,
  `Cslib.Crypto.Protocols.UC.emulatesWithin_of_concreteEmulatesWithin`,
  `Cslib.Crypto.Protocols.UC.emulates_of_concreteEmulatesWithin`,
  `Cslib.Crypto.Protocols.UC.concreteEmulatesWithin_of_dummy`: equivalences and bridges linking
  `ConcreteEmulatesWithin`, `UC.EmulatesWithin`, `UC.Emulates`, and dummy-adversary `compSim`.
* `Cslib.Crypto.Protocols.UC.concreteEmulatesWithin_refl`,
  `Cslib.Crypto.Protocols.UC.ConcreteEmulatesWithin.mono`,
  `Cslib.Crypto.Protocols.UC.ConcreteEmulatesWithin.trans`,
  `Cslib.Crypto.Protocols.UC.ucCompSimBound_assoc`,
  `Cslib.Crypto.Protocols.UC.compSim_trans_isBounded`: reflexivity, budget/error monotonicity,
  pointwise additive transitivity, and multiplicative simulator-budget composition.
* `Cslib.Crypto.Protocols.UC.ucGame_indistinguishableWithin_of_concreteEmulatesWithin`,
  `Cslib.Crypto.Protocols.UC.ucGame_compSim_trans_indistinguishableWithin`:
  `{Resource : Type*}`-general concrete `Game.IndistinguishableWithin` transfers and transitive
  `compSim` chaining.
* `Cslib.Crypto.Protocols.UC.advantage_eq_zero_of_withinCalls_zero`,
  `Cslib.Crypto.Protocols.UC.ucWithinCalls_zero_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.advantage_init_closeTo_le`: universal `0`-query indistinguishability
  and query-unbounded initial-distribution statistical closeness transfer.
* `Cslib.Crypto.Protocols.UC.initBitProto_concreteEmulatesWithin`,
  `Cslib.Crypto.Protocols.UC.askBitOnceEnv_withinCalls`,
  `Cslib.Crypto.Protocols.UC.advantage_initBitProto_askBitOnceEnv`,
  `Cslib.Crypto.Protocols.UC.repeatNetAdv_isBounded`,
  `Cslib.Crypto.Protocols.UC.scaleNetSim_isBounded`,
  `Cslib.Crypto.Protocols.UC.netThreshProto_concreteEmulatesWithin`,
  `Cslib.Crypto.Protocols.UC.probeSimEnv_withinCalls`,
  `Cslib.Crypto.Protocols.UC.advantage_netThreshProto_eq_one`,
  `Cslib.Crypto.Protocols.UC.partyThreshProto_withinCalls_eq_zero`,
  `Cslib.Crypto.Protocols.UC.repeatAskPartyEnv_withinCalls`,
  `Cslib.Crypto.Protocols.UC.advantage_partyThreshProto_succ_eq_one`: exact upper bounds and `= 1` /
  `ε₁ + ε₂` concrete sharpness separations composing directly with
  `Game.IndistinguishableWithin.not_of_lt`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

section PointwiseEmulation

variable {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ NetQ₃ NetR₃ : Type}

/-- Pointwise concrete UC emulation: protocol `π` emulates protocol `φ` with simulator call-budget
map `simBudget : (ℕ → ℕ) → ℕ → ℕ` and concrete advantage bound `ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0`,
without requiring polynomial overhead or error schedules. -/
@[expose] def ConcreteEmulatesWithin (π : Protocol n In Out NetQ₁ NetR₁)
    (φ : Protocol n In Out NetQ₂ NetR₂)
    (simBudget : (ℕ → ℕ) → ℕ → ℕ) (ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ (AdvQ AdvR : Type) (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (qA : ℕ → ℕ), (∀ κ C, (A κ C).IsBounded (qA κ)) →
    ∃ S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR,
      (∀ κ C, (S κ C).IsBounded (simBudget qA κ)) ∧
        Game.IndistinguishableWithin (ucGame π A) (ucGame φ S) ucWithinCalls (ε qA)

/-- Equivalence between `ConcreteEmulatesWithin` and explicit per-instance `UC.advantage` bounds
against `OracleComp.IsQueryBounded` environments. -/
theorem concreteEmulatesWithin_iff_advantage {π : Protocol n In Out NetQ₁ NetR₁}
    {φ : Protocol n In Out NetQ₂ NetR₂}
    {simBudget : (ℕ → ℕ) → ℕ → ℕ} {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0} :
    ConcreteEmulatesWithin π φ simBudget ε ↔
      ∀ (AdvQ AdvR : Type) (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
        (qA : ℕ → ℕ), (∀ κ C, (A κ C).IsBounded (qA κ)) →
        ∃ S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR,
          (∀ κ C, (S κ C).IsBounded (simBudget qA κ)) ∧
            ∀ (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR)
              (qZ κ : ℕ) (z : List Bool),
              OracleComp.IsQueryBounded (Z κ z) qZ → advantage π φ A S C Z κ z ≤ ε qA κ qZ := by
  constructor
  · intro h AdvQ AdvR A qA hA
    obtain ⟨S, hS, hInd⟩ := h AdvQ AdvR A qA hA
    exact ⟨S, hS, fun C Z qZ κ z hZ => hInd κ qZ ⟨C, Z, z⟩ hZ⟩
  · intro h AdvQ AdvR A qA hA
    obtain ⟨S, hS, hadv⟩ := h AdvQ AdvR A qA hA
    exact ⟨S, hS, fun κ qZ test hZ => hadv test.corrupted test.env qZ κ test.aux hZ⟩

/-- Every polynomial `EmulatesWithin` witness specializes to pointwise `ConcreteEmulatesWithin`. -/
theorem emulatesWithin_to_concreteEmulatesWithin {π : Protocol n In Out NetQ₁ NetR₁}
    {φ : Protocol n In Out NetQ₂ NetR₂} {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : EmulatesWithin π φ g ε) :
    ConcreteEmulatesWithin π φ (fun qA κ => g.eval (κ + qA κ))
      (fun qA κ qZ => ε (Polynomial.C (qA κ)) (Polynomial.C qZ) κ) := by
  intro AdvQ AdvR A qA hA
  let ex (κ : ℕ) :=
    h AdvQ AdvR (fun _ => A κ) (Polynomial.C (qA κ))
      fun _ C' => by simpa only [Polynomial.eval_C] using hA κ C'
  refine ⟨fun κ C => (ex κ).choose κ C, fun κ C => ?_, fun κ qZ test hZ => ?_⟩
  · obtain ⟨pS, hS, hSim, _⟩ := (ex κ).choose_spec
    exact (hS κ C).mono (by simpa only [Polynomial.eval_C] using hSim κ)
  · obtain ⟨_, _, _, hadv⟩ := (ex κ).choose_spec
    let Z_fix : Environment n In Out AdvQ AdvR := fun _ _ => test.env κ test.aux
    have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
      simpa only [Polynomial.eval_C, ucWithinCalls] using hZ
    exact hadv test.corrupted Z_fix (Polynomial.C qZ) hZ_fix κ test.aux

/-- Any `ConcreteEmulatesWithin` witness whose simulator budget is bounded by `g.eval (κ + qA κ)`
lifts back to polynomial `UC.EmulatesWithin`. -/
theorem emulatesWithin_of_concreteEmulatesWithin {π : Protocol n In Out NetQ₁ NetR₁}
    {φ : Protocol n In Out NetQ₂ NetR₂} {g : Polynomial ℕ}
    {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (h : ConcreteEmulatesWithin π φ (fun qA κ => g.eval (κ + qA κ)) ε) :
    EmulatesWithin π φ g (fun pA pZ κ => ε (fun κ' => pA.eval κ') κ (pZ.eval κ)) := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S, hS, hInd⟩ := h AdvQ AdvR A (fun κ => pA.eval κ) hA
  refine ⟨S, g.comp (Polynomial.X + pA), fun κ C => ?_, fun κ => ?_,
    fun C Z pZ hZ κ z => hInd κ (pZ.eval κ) ⟨C, Z, z⟩ (hZ κ z)⟩
  · simpa only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] using hS κ C
  · simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, le_rfl]

/-- Lifting `ConcreteEmulatesWithin` with polynomial-preserving simulator overhead and negligible
error along all polynomial schedules to asymptotic `UC.Emulates`. -/
theorem emulates_of_concreteEmulatesWithin {π : Protocol n In Out NetQ₁ NetR₁}
    {φ : Protocol n In Out NetQ₂ NetR₂} {simBudget : (ℕ → ℕ) → ℕ → ℕ}
    {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0} (h : ConcreteEmulatesWithin π φ simBudget ε)
    (hpoly : ∀ pA : Polynomial ℕ, ∃ pS : Polynomial ℕ, ∀ κ, simBudget (pA.eval ·) κ ≤ pS.eval κ)
    (hε : ∀ pA pZ : Polynomial ℕ, Negligible (fun κ => ε (fun κ' => pA.eval κ') κ (pZ.eval κ))) :
    Emulates π φ := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S, hS, hInd⟩ := h AdvQ AdvR A (fun κ => pA.eval κ) hA
  obtain ⟨pS, hpS⟩ := hpoly pA
  exact ⟨S, pS, fun κ C => (hS κ C).mono (hpS κ),
    fun pZ => ⟨fun κ => ε (fun κ' => pA.eval κ') κ (pZ.eval κ), hε pA pZ,
      fun C Z hZ κ z => hInd κ (pZ.eval κ) ⟨C, Z, z⟩ (hZ κ z)⟩⟩

/-- Every concrete dummy-adversary `Game.IndistinguishableWithin` realization compiles via
`compSim` into pointwise `ConcreteEmulatesWithin`. -/
theorem concreteEmulatesWithin_of_dummy {π : Protocol n In Out NetQ₁ NetR₁}
    {φ : Protocol n In Out NetQ₂ NetR₂}
    {S_D : Adversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
      (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂)}
    {qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0} (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε) :
    ConcreteEmulatesWithin π φ (fun qA κ => ucCompSimBound (qD κ) (qA κ))
      (fun qA κ qZ => ε κ (ucAbsorbBound qZ (qA κ))) := fun _ _ A _ hA =>
  ⟨compSim S_D A, compSim_indistinguishableWithin hSD hReal A hA⟩

/-- Pointwise concrete UC emulation is reflexive with identity simulator budget and `0`
advantage. -/
theorem concreteEmulatesWithin_refl (π : Protocol n In Out NetQ₁ NetR₁) :
    ConcreteEmulatesWithin π π (fun qA => qA) (fun _ _ _ => 0) :=
  fun _ _ A _ hA => ⟨A, hA, fun _ _ _ _ => by simp [ucGame]⟩

/-- Enlarging both the simulator call budget and the error surface preserves
`ConcreteEmulatesWithin`. -/
theorem ConcreteEmulatesWithin.mono {π : Protocol n In Out NetQ₁ NetR₁}
    {φ : Protocol n In Out NetQ₂ NetR₂}
    {sim₁ sim₂ : (ℕ → ℕ) → ℕ → ℕ} {ε₁ ε₂ : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (h : ConcreteEmulatesWithin π φ sim₁ ε₁)
    (hsim : ∀ qA κ, sim₁ qA κ ≤ sim₂ qA κ)
    (hε : ∀ qA κ qZ, ε₁ qA κ qZ ≤ ε₂ qA κ qZ) :
    ConcreteEmulatesWithin π φ sim₂ ε₂ := by
  intro AdvQ AdvR A qA hA
  obtain ⟨S, hS, hInd⟩ := h AdvQ AdvR A qA hA
  exact ⟨S, fun κ C => (hS κ C).mono (hsim qA κ), hInd.mono (fun κ qZ => hε qA κ qZ)⟩

/-- **Pointwise concrete UC transitivity:** composing `ConcreteEmulatesWithin π₁ π₂ sim₁₂ ε₁₂`
with `ConcreteEmulatesWithin π₂ π₃ sim₂₃ ε₂₃` requires no polynomial budget normalization, yields
composed simulator budget `sim₂₃ (sim₁₂ qA)`, and adds advantages directly via
`Game.IndistinguishableWithin.trans`. -/
theorem ConcreteEmulatesWithin.trans {π₁ : Protocol n In Out NetQ₁ NetR₁}
    {π₂ : Protocol n In Out NetQ₂ NetR₂} {π₃ : Protocol n In Out NetQ₃ NetR₃}
    {sim₁₂ sim₂₃ : (ℕ → ℕ) → ℕ → ℕ} {ε₁₂ ε₂₃ : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (h₁₂ : ConcreteEmulatesWithin π₁ π₂ sim₁₂ ε₁₂)
    (h₂₃ : ConcreteEmulatesWithin π₂ π₃ sim₂₃ ε₂₃) :
    ConcreteEmulatesWithin π₁ π₃ (fun qA κ => sim₂₃ (sim₁₂ qA) κ)
      (fun qA κ qZ => ε₁₂ qA κ qZ + ε₂₃ (sim₁₂ qA) κ qZ) := by
  intro AdvQ AdvR A qA hA
  obtain ⟨S₂, hS₂, hInd₁₂⟩ := h₁₂ AdvQ AdvR A qA hA
  obtain ⟨S₃, hS₃, hInd₂₃⟩ := h₂₃ AdvQ AdvR S₂ (sim₁₂ qA) hS₂
  exact ⟨S₃, hS₃, hInd₁₂.trans hInd₂₃⟩

/-- Nested `ucCompSimBound` associates identically across two black-box simulator stages. -/
theorem ucCompSimBound_assoc (qD₂ qD₁ qA : ℕ) :
    ucCompSimBound qD₂ (ucCompSimBound qD₁ qA) =
      ucCompSimBound (ucCompSimBound qD₂ qD₁) qA := by
  simp only [ucCompSimBound]
  ring

/-- Pointwise call budget of chaining two black-box dummy simulators via `compSim`. -/
theorem compSim_trans_isBounded
    {S_D₁ : Adversary n NetQ₁ NetR₁ NetQ₂ NetR₂}
    {S_D₂ : Adversary n NetQ₂ NetR₂ NetQ₃ NetR₃}
    {AdvQ AdvR : Type} {A : Adversary n AdvQ AdvR NetQ₁ NetR₁}
    {qD₁ qD₂ qA : ℕ → ℕ}
    (hD₁ : ∀ κ C, (S_D₁ κ C).IsBounded (qD₁ κ))
    (hD₂ : ∀ κ C, (S_D₂ κ C).IsBounded (qD₂ κ))
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    ∀ κ C, ((compSim S_D₂ (compSim S_D₁ A)) κ C).IsBounded
      (ucCompSimBound (ucCompSimBound (qD₂ κ) (qD₁ κ)) (qA κ)) := fun κ C => by
  rw [← ucCompSimBound_assoc]
  exact ((hA κ C).comp (hD₁ κ C)).comp (hD₂ κ C)

/-- Lifting `ConcreteEmulatesWithin` to arbitrary `{Resource : Type*}` and environment admissibility
predicates `Within` through a call-budget map `mapQ : ℕ → Resource → ℕ`. -/
theorem ucGame_indistinguishableWithin_of_concreteEmulatesWithin {Resource : Type*}
    {π : Protocol n In Out NetQ₁ NetR₁} {φ : Protocol n In Out NetQ₂ NetR₂}
    {simBudget : (ℕ → ℕ) → ℕ → ℕ} {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (h : ConcreteEmulatesWithin π φ simBudget ε)
    {AdvQ AdvR : Type} (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop)
    (mapQ : ℕ → Resource → ℕ)
    (hwithin : ∀ κ r test, Within κ r test → ucWithinCalls κ (mapQ κ r) test) :
    ∃ S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR,
      (∀ κ C, (S κ C).IsBounded (simBudget qA κ)) ∧
        Game.IndistinguishableWithin (ucGame π A) (ucGame φ S) Within
          (fun κ r => ε qA κ (mapQ κ r)) := by
  obtain ⟨S, hS, hInd⟩ := h AdvQ AdvR A qA hA
  exact ⟨S, hS, hInd.of_within mapQ hwithin⟩

/-- Arbitrary-resource two-step `compSim` transitive composition: given dummy-adversary
realizations `π₁ ≈ φ₁` and `φ₁ ≈ φ₂`, an arbitrary bounded adversary `A` obtains a composed
simulator `compSim S_D₂ (compSim S_D₁ A)` of budget
`ucCompSimBound (ucCompSimBound (qD₂ κ) (qD₁ κ)) (qA κ)` and explicit `{Resource}`-general
advantage bound `ε₁ κ (ucAbsorbBound (mapQ κ r) (qA κ)) + ε₂ κ (ucAbsorbBound (mapQ κ r) _)`. -/
theorem ucGame_compSim_trans_indistinguishableWithin
    {Resource : Type*} {AdvQ AdvR : Type}
    (Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop)
    {π₁ : Protocol n In Out NetQ₁ NetR₁} {π₂ : Protocol n In Out NetQ₂ NetR₂}
    {π₃ : Protocol n In Out NetQ₃ NetR₃}
    {S_D₁ : Adversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
      (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂)}
    {S_D₂ : Adversary n (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂)
      (RoutedNetQ n In NetQ₃) (RoutedNetR Out NetR₃)}
    {qD₁ qD₂ qA : ℕ → ℕ} {ε₁ ε₂ : ℕ → ℕ → ℝ≥0}
    (hD₁ : ∀ κ C, (S_D₁ κ C).IsBounded (qD₁ κ))
    (hD₂ : ∀ κ C, (S_D₂ κ C).IsBounded (qD₂ κ))
    (h₁₂ : Game.IndistinguishableWithin (ucDummyGame π₁) (ucGame π₂ S_D₁) ucWithinCalls ε₁)
    (h₂₃ : Game.IndistinguishableWithin (ucDummyGame π₂) (ucGame π₃ S_D₂) ucWithinCalls ε₂)
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (mapQ : ℕ → Resource → ℕ)
    (hwithin : ∀ κ r test, Within κ r test → ucWithinCalls κ (mapQ κ r) test) :
    let S_out := compSim S_D₂ (compSim S_D₁ A)
    (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (ucCompSimBound (qD₂ κ) (qD₁ κ)) (qA κ))) ∧
      Game.IndistinguishableWithin (ucGame π₁ A) (ucGame π₃ S_out) Within
        (fun κ r =>
          ε₁ κ (ucAbsorbBound (mapQ κ r) (qA κ)) +
            ε₂ κ (ucAbsorbBound (mapQ κ r) (ucCompSimBound (qD₁ κ) (qA κ)))) := by
  refine ⟨compSim_trans_isBounded hD₁ hD₂ hA, ?_⟩
  have hHop₁ := compSim_indistinguishableWithin_of_dummy h₁₂ A hA
  have hComp1 : ∀ κ C, ((compSim S_D₁ A) κ C).IsBounded (ucCompSimBound (qD₁ κ) (qA κ)) :=
    fun κ C => (hA κ C).comp (hD₁ κ C)
  have hHop₂ := compSim_indistinguishableWithin_of_dummy h₂₃ (compSim S_D₁ A) hComp1
  exact (hHop₁.trans hHop₂).of_within mapQ hwithin

end PointwiseEmulation

section ZeroQueryAndInitCloseness

variable {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type}

/-- An environment making zero oracle queries (`(Z κ z).IsQueryBounded 0`) is purely a returned
value, so every pair of `(protocol, adversary)` executions agrees with zero advantage. -/
theorem advantage_eq_zero_of_withinCalls_zero
    (π : Protocol n In Out NetQ₁ NetR₁) (φ : Protocol n In Out NetQ₂ NetR₂)
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hZ : OracleComp.IsQueryBounded (Z κ z) 0) :
    advantage π φ A S C Z κ z = 0 := by
  generalize hp : Z κ z = p at hZ
  cases hZ with
  | pure a _ =>
    have heval {NQ NR : Type} (P : Protocol n In Out NQ NR)
        (B : ExecAdversary n In Out NQ NR AdvQ AdvR) :
        (exec P B C Z κ z).eval = PMF.pure a := by
      simp only [exec, Machine.run, Machine.link, hp, Machine.runFrom_pure,
        Machine.closeProgram_bind, Machine.closeProgram_map, Machine.closeProgram_sample,
        Machine.closeProgram_pure, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
        PMF.pure_map]
      exact PMF.bind_const _ _
    rw [advantage, heval π A, heval φ S, Game.advantage_self]

/-- Zero-query `Game.IndistinguishableWithin` holds unconditionally for every `{Resource : Type*}`
and every pair of protocols and adversaries whenever `Within` enforces `ucWithinCalls κ 0`. -/
theorem ucWithinCalls_zero_indistinguishableWithin {Resource : Type*}
    (π : Protocol n In Out NetQ₁ NetR₁) (φ : Protocol n In Out NetQ₂ NetR₂)
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR)
    (Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop)
    (hzero : ∀ κ r test, Within κ r test → ucWithinCalls κ 0 test) :
    Game.IndistinguishableWithin (ucGame π A) (ucGame φ S) Within (fun _ _ => 0) :=
  fun κ r test htest =>
    (advantage_eq_zero_of_withinCalls_zero π φ A S test.corrupted test.env κ test.aux
      (hzero κ r test htest)).le

/-- **Query-unbounded initial-state statistical transfer:** if two protocols with matching
state types and transition handlers have `ε`-close initial state distributions, then running ANY
adversary `A` and ANY environment `Z` (without query bounds) yields advantage at most `ε`. -/
theorem advantage_init_closeTo_le {π₁ π₂ : Protocol n In Out NetQ₁ NetR₁}
    (rep : ∀ κ C, (π₁ κ C).State → (π₂ κ C).State)
    (hHandle : ∀ κ C q s,
      (Prod.map _root_.id (rep κ C)) <$> ((π₁ κ C).handle q).run s =
        ((π₂ κ C).handle q).run (rep κ C s))
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    {ε : ℝ≥0}
    (hinit : CloseTo ((π₁ κ C).init.eval.map (rep κ C)) (π₂ κ C).init.eval ε) :
    advantage π₁ π₂ A A C Z κ z ≤ ε := by
  have hrun : ∀ (prog : ProbOracleComp (execSpec n In Out (RoutedNetQ n In NetQ₁)
        (RoutedNetR Out NetR₁)) Bool) (s : (π₁ κ C).State),
      (Machine.closeEval ((corruptRouter C (π₁ κ C)).runFrom prog s)).map Prod.fst =
        (Machine.closeEval ((corruptRouter C (π₂ κ C)).runFrom prog (rep κ C s))).map Prod.fst := by
    intro prog s
    have hmap := Machine.runFrom_map_state (corruptRouter C (π₂ κ C)) (corruptRouter C (π₁ κ C))
      (rep κ C) (fun q s => ?_) prog s
    · rw [Machine.closeEval, Machine.closeEval, hmap, Machine.closeProgram_map, ProbComp.eval_map,
        PMF.map_comp]
      rfl
    · rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | q⟩
      · by_cases hi : i ∈ C
        · simp [corruptRouter_handle_inl_of_mem, hi]; rfl
        · rw [corruptRouter_handle_inl_of_notMem _ _ hi,
            corruptRouter_handle_inl_of_notMem _ _ hi]
          exact (hHandle κ C (.inl (i, x)) s).symm
      · by_cases hi : i ∈ C
        · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi,
            corruptRouter_handle_inr_inl_of_mem _ _ hi]
          erw [StateT.run_map, StateT.run_map, ← hHandle κ C (.inl (i, x)) s,
            Functor.map_map, Functor.map_map]
          rfl
        · simp [corruptRouter_handle_inr_inl_of_notMem, hi]; rfl
      · rw [corruptRouter_handle_inr_inr, corruptRouter_handle_inr_inr]
        erw [StateT.run_map, StateT.run_map, ← hHandle κ C (.inr q) s,
          Functor.map_map, Functor.map_map]
        rfl
  rw [advantage, exec_eq_exec_dummy π₁ A, exec_eq_exec_dummy π₂ A,
    exec_dummyAdversary, exec_dummyAdversary,
    Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  have hcl : CloseTo
      ((π₁ κ C).init.eval.bind fun s =>
        (Machine.closeEval ((corruptRouter C (π₁ κ C)).runFrom
          (absorbAdversary C A Z κ z) s)).map Prod.fst)
      ((π₂ κ C).init.eval.bind fun s =>
        (Machine.closeEval ((corruptRouter C (π₂ κ C)).runFrom
          (absorbAdversary C A Z κ z) s)).map Prod.fst) ε := by
    have h1 := hinit.bind_left fun s =>
      (Machine.closeEval ((corruptRouter C (π₂ κ C)).runFrom (absorbAdversary C A Z κ z) s)).map
        Prod.fst
    simpa only [PMF.bind_map, Function.comp_def, hrun] using h1
  exact Game.closeTo_iff_advantage_le.mp hcl

end ZeroQueryAndInitCloseness

section Sharpness

/-! ### 1. Additive transitivity tightness (`initBitProto`) -/

/-- One-party protocol sampling a clamped rational Bernoulli coin `ProbComp.bernoulliRat p` at
initialization and answering every party query with that fixed bit. -/
def initBitProto (p : ℚ) : Protocol 1 Unit Bool Unit Unit :=
  fun _ _ =>
    { State := Bool
      init := ProbComp.bernoulliRat p
      handle := fun
        | .inl (_, ()) => get >>= fun b => pure (some b)
        | .inr () => pure () }

private theorem advantage_bernoulliRat {p₁ p₂ : ℚ}
    (hp₁0 : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hle : p₁ ≤ p₂) :
    Game.advantage (ProbComp.bernoulliRat p₁).eval (ProbComp.bernoulliRat p₂).eval =
      Real.toNNReal ((p₂ - p₁ : ℚ) : ℝ) := by
  apply NNReal.eq
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    ProbComp.toReal_eval_bernoulliRat_true_of_mem_Icc hp₁0 hp₁₁,
    ProbComp.toReal_eval_bernoulliRat_true_of_mem_Icc hp₂₀ hp₂₁,
    abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hle)), neg_sub,
    Real.coe_toNNReal _ (by exact_mod_cast sub_nonneg.mpr hle)]
  push_cast
  rfl

/-- `initBitProto p₁` pointwise `ConcreteEmulatesWithin`-emulates `initBitProto p₂` with zero
simulator overhead (`simBudget = id`) and constant advantage `Real.toNNReal ((p₂ - p₁ : ℚ) : ℝ)`,
even for arbitrary unbounded environments and adversaries. -/
theorem initBitProto_concreteEmulatesWithin {p₁ p₂ : ℚ}
    (hp₁0 : 0 ≤ p₁) (hp₂₁ : p₂ ≤ 1) (hle : p₁ ≤ p₂) :
    ConcreteEmulatesWithin (initBitProto p₁) (initBitProto p₂) (fun qA => qA)
      (fun _ _ _ => Real.toNNReal ((p₂ - p₁ : ℚ) : ℝ)) := by
  intro AdvQ AdvR A qA hA
  refine ⟨A, hA, fun κ qZ test _ => ?_⟩
  rw [ucGame, ucGame, ← UC.advantage]
  refine advantage_init_closeTo_le (π₁ := initBitProto p₁) (π₂ := initBitProto p₂)
    (fun _ _ => _root_.id) (fun _ _ q s => by dsimp only [initBitProto] at s ⊢; simp)
    A test.corrupted test.env κ test.aux ?_
  have hcl : CloseTo (ProbComp.bernoulliRat p₁).eval (ProbComp.bernoulliRat p₂).eval
      (Game.advantage (ProbComp.bernoulliRat p₁).eval (ProbComp.bernoulliRat p₂).eval : ℝ≥0∞) :=
    Game.closeTo_iff_coe_advantage_le.mpr le_rfl
  rw [advantage_bernoulliRat hp₁0 (hle.trans hp₂₁) (hp₁0.trans hle) hp₂₁ hle] at hcl
  simpa only [initBitProto, PMF.map_id] using hcl

/-- `1`-query environment polling party `0` once and outputting whether it returned `some true`. -/
@[expose] def askBitOnceEnv {AdvQ AdvR : Type} : Environment 1 Unit Bool AdvQ AdvR :=
  fun _ _ => do
    let r ← queryParty 0 ()
    return decide (r = some true)

/-- `askBitOnceEnv` makes at most `1` query under `ucWithinCalls`. -/
theorem askBitOnceEnv_withinCalls {AdvQ AdvR : Type} (C : Finset (Fin 1)) (z : List Bool)
    (κ : ℕ) :
    ucWithinCalls κ 1 ⟨C, (askBitOnceEnv : Environment 1 Unit Bool AdvQ AdvR), z⟩ :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

private theorem eval_exec_initBitProto_askBitOnceEnv (p : ℚ) {AdvQ AdvR : Type}
    (S : ExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (initBitProto p) S ∅ askBitOnceEnv κ z).eval = (ProbComp.bernoulliRat p).eval := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  have hi : (execMachine (initBitProto p) S κ ∅).init.eval =
      ((ProbComp.bernoulliRat p).eval).bind fun b =>
        (liftAdversary (S κ ∅)).init.eval.map fun sS =>
          ((sS, b) : (execMachine (initBitProto p) S κ ∅).State) := by
    simp only [execMachine, Machine.comp, corruptRouter, initBitProto,
      ProbComp.eval_bind, ProbComp.eval_pure]
    rfl
  change ((execMachine (initBitProto p) S κ ∅).init.eval.bind fun s =>
      (Machine.closeEval ((execMachine (initBitProto p) S κ ∅).runFrom
        (askBitOnceEnv κ z) s)).map Prod.fst) = _
  have hstep : ∀ (s : (execMachine (initBitProto p) S κ ∅).State),
      (Machine.closeEval ((execMachine (initBitProto p) S κ ∅).runFrom
        (askBitOnceEnv κ z) s)).map Prod.fst = PMF.pure (show Bool from s.2) := by
    intro s
    erw [askBitOnceEnv, Machine.runFrom_bind, Machine.runFrom_query,
      execMachine_handle_inl_of_notMem _ _ _ _ (by simp)]
    have hp : ((initBitProto p κ ∅).handle (.inl ((0 : Fin 1), ()))).run s.2 =
        pure (some s.2, s.2) := rfl
    erw [hp, map_pure, pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    dsimp only [corruptRouter, initBitProto] at s ⊢
    simp
  simp_rw [hstep]
  erw [hi, PMF.bind_bind]
  refine Eq.trans (congr_arg ((ProbComp.bernoulliRat p).eval.bind) (funext fun b => ?_))
    (PMF.bind_pure _)
  have hbm : ∀ (q : PMF (liftAdversary (S κ ∅)).State),
      (q.map fun sS => ((sS, b) : (execMachine (initBitProto p) S κ ∅).State)).bind
        (fun s => PMF.pure (show Bool from s.2)) = q.bind fun _ => PMF.pure b := by
    intro q
    rw [PMF.bind_map]
    rfl
  erw [hbm]
  exact PMF.bind_const _ _

/-- **Exact additive transitivity tightness:** for any `0 ≤ p₁ ≤ p₃ ≤ 1` and ANY (even unbounded)
simulator `S`, the `1`-query environment `askBitOnceEnv` attains exact distinguishing advantage
`Real.toNNReal ((p₃ - p₁ : ℚ) : ℝ)` (`= ε₁ + ε₂`) between `initBitProto p₁` and `initBitProto p₃`,
composing directly with `Game.IndistinguishableWithin.not_of_lt` (attaining `= 1` when
`p₁ = 0, p₃ = 1`). -/
theorem advantage_initBitProto_askBitOnceEnv {p₁ p₃ : ℚ}
    (hp₁0 : 0 ≤ p₁) (hp₃₁ : p₃ ≤ 1) (hle : p₁ ≤ p₃) {AdvQ AdvR : Type}
    (A S : ExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    advantage (initBitProto p₁) (initBitProto p₃) A S ∅ askBitOnceEnv κ z =
      Real.toNNReal ((p₃ - p₁ : ℚ) : ℝ) := by
  rw [advantage, eval_exec_initBitProto_askBitOnceEnv, eval_exec_initBitProto_askBitOnceEnv]
  exact advantage_bernoulliRat hp₁0 (hle.trans hp₃₁) (hp₁0.trans hle) hp₃₁ hle

/-! ### 2. Multiplicative simulator call-budget sharpness (`netThreshProto`) -/

private def repeatQuery {ι : Type} {spec : ι → Type} (q : ι) : ℕ → ProbOracleComp spec Unit
  | 0 => pure ()
  | k + 1 => ProbOracleComp.query q >>= fun _ => repeatQuery q k

private theorem repeatQuery_isQueryBounded {ι : Type} {spec : ι → Type} (q : ι) (k : ℕ) :
    OracleComp.IsQueryBounded (repeatQuery (spec := spec) q k) k := by
  induction k with
  | zero => exact OracleComp.IsCostBounded.pure () 0
  | succ k ih =>
    change OracleComp.IsQueryBounded
      (OracleComp.query (spec := probOracleSpec spec) (.inr q) >>= fun _ =>
        repeatQuery (spec := spec) q k) (k + 1)
    exact ((OracleComp.IsCostBounded.query
      (spec := probOracleSpec spec) (.inr q) : OracleComp.IsQueryBounded _ 1).bind
      fun _ => ih).mono (by omega)

private theorem mem_support_closeEval_runFrom_nat_le {ιE : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) (count : M.State → ℕ)
    (hstep : ∀ q s r s',
      (r, s') ∈ (Machine.closeEval ((M.handle q).run s)).support → count s' ≤ count s + 1)
    {α : Type} (prog : ProbOracleComp E α) {b : ℕ} (hb : OracleComp.IsQueryBounded prog b)
    (s : M.State) {a : α} {s' : M.State}
    (hx : (a, s') ∈ (Machine.closeEval (M.runFrom prog s)).support) :
    count s' ≤ count s + b := by
  induction prog using OracleComp.induction generalizing s b with
  | pure x =>
    rcases Machine.mem_support_closeEval_pure.mp hx with ⟨rfl, rfl⟩
    exact Nat.le_add_right _ _
  | query_bind q _ ih =>
    simp only [PFunctor.FreeM.bind_eq_bind] at hb hx
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hb
    rcases q with k | q
    · erw [Machine.runFrom_bind, Machine.runFrom_query_inl, bind_map_left] at hx
      obtain ⟨y, _, hx'⟩ := Machine.mem_support_closeEval_bind.mp hx
      exact (ih y (hcont y) s hx').trans (by omega)
    · erw [Machine.runFrom_bind, Machine.runFrom_query] at hx
      obtain ⟨⟨r, s₁⟩, hs₁, hs₂⟩ := Machine.mem_support_closeEval_bind.mp hx
      have h1 := hstep q s r s₁ hs₁
      exact (ih r (hcont r) s₁ hs₂).trans (by omega)

/-- One-party threshold protocol counting network queries: each `.inr ()` network query increments
the counter by `1`, and party `0` outputs `decide (B ≤ count)`. -/
def netThreshProto (B : ℕ) : Protocol 1 Unit Bool Unit Unit :=
  fun _ _ =>
    { State := ℕ
      init := pure 0
      handle := fun
        | .inl (_, ()) => get >>= fun c => pure (some (decide (B ≤ c)))
        | .inr () => modify (· + 1) }

/-- Adversary making `m` sequential `.inr ()` network queries per adversary activation. -/
def repeatNetAdv (m : ℕ) : ExecAdversary 1 Unit Bool Unit Unit Unit Unit :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun () => do
        let _ ← StateT.lift (repeatQuery (spec := netSpec (RoutedNetQ 1 Unit Unit)
          (RoutedNetR Bool Unit)) (.inr ()) m)
        pure () }

private theorem repeatNetQuery_isQueryBounded (m : ℕ) {α : Type} (a : α) :
    OracleComp.IsQueryBounded
      ((StateT.lift (repeatQuery (spec := netSpec (RoutedNetQ 1 Unit Unit)
        (RoutedNetR Bool Unit)) (.inr ()) m) >>= fun _ => pure a).run ()) m := by
  rw [StateT.run_bind, StateT.run_lift]
  exact (((repeatQuery_isQueryBounded (spec := netSpec (RoutedNetQ 1 Unit Unit)
      (RoutedNetR Bool Unit)) (.inr ()) m).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by simp)

/-- `repeatNetAdv m` makes at most `m` calls per activation and none at initialization. -/
theorem repeatNetAdv_isBounded (m : ℕ) (κ : ℕ) (C : Finset (Fin 1)) :
    ((repeatNetAdv m) κ C).IsBounded m :=
  ⟨OracleComp.IsCostBounded.pure () m, fun () () => repeatNetQuery_isQueryBounded m ()⟩

/-- Multiplicative network simulator forwarding each routed `.inl` party query once and each routed
`.inr ()` network query `d` times. -/
def scaleNetSim (d : ℕ) :
    Adversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun
        | .inl q => StateT.lift (queryNet (.inl q))
        | .inr () => do
          let _ ← StateT.lift (repeatQuery (spec := netSpec (RoutedNetQ 1 Unit Unit)
            (RoutedNetR Bool Unit)) (.inr ()) d)
          pure (.inr ()) }

/-- `scaleNetSim d` makes at most `d` calls per activation whenever `1 ≤ d`. -/
theorem scaleNetSim_isBounded {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) (C : Finset (Fin 1)) :
    ((scaleNetSim d) κ C).IsBounded d := by
  refine ⟨OracleComp.IsCostBounded.pure () d, fun q () => ?_⟩
  dsimp only [scaleNetSim]
  rcases q with q | ⟨⟩
  · rw [StateT.run_lift]
    exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (cost := fun _ => 1)
        (spec := probOracleSpec (netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)))
        (.inr (.inl q)))).mono hd
  · exact repeatNetQuery_isQueryBounded d (Sum.inr () : RoutedNetR Bool Unit)

private theorem corruptRouter_netThresh_runFrom_repeatQuery (B d c κ : ℕ) (C : Finset (Fin 1)) :
    (corruptRouter C (netThreshProto B κ C)).runFrom
        (liftNet (repeatQuery (.inr ()) d)) c =
      pure ((), c + d) := by
  induction d generalizing c with
  | zero =>
    erw [repeatQuery, liftNet, Machine.liftRightProgram_pure, Machine.runFrom_pure]
    rfl
  | succ d ih =>
    simp only [repeatQuery, liftNet, Machine.liftRightProgram_bind,
      Machine.liftRightProgram_query]
    erw [Machine.runFrom_bind]
    have h1 : (corruptRouter C (netThreshProto B κ C)).runFrom
        (ProbOracleComp.query (Sum.inr (Sum.inr ()))) c =
        pure ((Sum.inr () :
          protocolSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
            (.inr (.inr ()))),
          ((c + 1 : ℕ) : (corruptRouter C (netThreshProto B κ C)).State)) := by
      erw [Machine.runFrom_query, corruptRouter_handle_inr_inr, StateT.run_map]
      rfl
    erw [h1, pure_bind, ih (c + 1), Nat.add_assoc, Nat.add_comm 1 d]

private theorem liftNet_scaleNetSim_inl (d κ : ℕ) (C : Finset (Fin 1)) (i : Fin 1) :
    liftNet (n := 1) (In := Unit) (Out := Bool)
        (((scaleNetSim d κ C).handle (.inl (i, ()))).run ()) =
      (fun a => (a, (() : (scaleNetSim d κ C).State))) <$>
        ProbOracleComp.query
          (spec := protocolSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
          (.inr (.inl (i, ()))) := by
  simp [scaleNetSim, queryNet, StateT.run_lift, liftNet, Machine.liftRightProgram_map,
    Machine.liftRightProgram_query]

private theorem liftNet_scaleNetSim_inr (d κ : ℕ) (C : Finset (Fin 1)) :
    liftNet (n := 1) (In := Unit) (Out := Bool)
        (((scaleNetSim d κ C).handle (.inr ())).run ()) =
      (fun _ => ((Sum.inr () :
        netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) (.inr ())),
          (() : (scaleNetSim d κ C).State))) <$>
        liftNet (n := 1) (In := Unit) (Out := Bool)
          (repeatQuery (spec := netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
            (.inr ()) d) := by
  simp [scaleNetSim, StateT.run_lift, liftNet, Machine.liftRightProgram_map]

private theorem netThreshProto_handle_inl (B κ : ℕ) (C : Finset (Fin 1)) (i : Fin 1) (c : ℕ) :
    ((netThreshProto B κ C).handle (.inl (i, ()))).run c =
      pure (some (decide (B ≤ c)), c) := rfl

private theorem scaleNetSim_handle_inl (B d κ : ℕ) (C : Finset (Fin 1)) (i : Fin 1) (c₀ : ℕ) :
    (((Machine.liftRight (partySpec 1 Unit Bool) (scaleNetSim d κ C)).comp
        (corruptRouter C (netThreshProto (d * B) κ C))).handle (.inr (.inl (i, ())))).run
        ((), d * c₀) =
      Equiv.prodAssoc _ ((scaleNetSim d κ C).State) _ <$>
        Prod.map (fun a => (a, ())) _root_.id <$>
          ((corruptRouter C (netThreshProto (d * B) κ C)).handle
            (.inr (.inl (i, ())))).run (d * c₀) := by
  change Equiv.prodAssoc _ ((scaleNetSim d κ C).State) _ <$> (corruptRouter C
    (netThreshProto (d * B) κ C)).runFrom
    (liftNet (((scaleNetSim d κ C).handle (.inl (i, ()))).run ())) (d * c₀) = _
  erw [liftNet_scaleNetSim_inl, Machine.runFrom_map, Machine.runFrom_query]
  rfl

private theorem netThreshProto_scale_exec_eq {B d : ℕ} (hd : 1 ≤ d)
    {AdvQ AdvR : Type} (A : ExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR)
    (C : Finset (Fin 1)) (Z : Environment 1 Unit Bool AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (netThreshProto (d * B)) (compSim (scaleNetSim d) A) C Z κ z =
      exec (netThreshProto B) A C Z κ z := by
  have hd0 : 0 < d := by omega
  rw [exec_compSim, exec_eq_exec_dummy (netThreshProto B) A, exec_dummyAdversary]
  simp only [exec, execMachine, liftAdversary, Machine.run, Machine.link]
  let f : (corruptRouter C (netThreshProto B κ C)).State →
      ((Machine.liftRight (partySpec 1 Unit Bool) (scaleNetSim d κ C)).comp
        (corruptRouter C (netThreshProto (d * B) κ C))).State := fun (c : ℕ) => ((), d * c)
  have hcomp : ∀ (prog : ProbOracleComp (execSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit)
      (RoutedNetR Bool Unit)) Bool) (c : (corruptRouter C (netThreshProto B κ C)).State),
      ((Machine.liftRight (partySpec 1 Unit Bool) (scaleNetSim d κ C)).comp
          (corruptRouter C (netThreshProto (d * B) κ C))).runFrom prog (f c) =
        Prod.map _root_.id f <$> (corruptRouter C (netThreshProto B κ C)).runFrom prog c := by
    refine Machine.runFrom_map_state _ _ f (fun q (c₀ : ℕ) => ?_)
    rcases q with ⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩
    · by_cases hi : i ∈ C
      · change Equiv.prodAssoc _ _ _ <$> (corruptRouter C (netThreshProto (d * B) κ C)).runFrom
          ((·, ()) <$> ProbOracleComp.query (.inl (i, ()))) (d * c₀) = _
        erw [Machine.runFrom_map, Machine.runFrom_query, corruptRouter_handle_inl_of_mem _ _ hi,
          corruptRouter_handle_inl_of_mem _ _ hi]
        rfl
      · change Equiv.prodAssoc _ _ _ <$> (corruptRouter C (netThreshProto (d * B) κ C)).runFrom
          ((·, ()) <$> ProbOracleComp.query (.inl (i, ()))) (d * c₀) = _
        erw [Machine.runFrom_map, Machine.runFrom_query, corruptRouter_handle_inl_of_notMem _ _ hi,
          corruptRouter_handle_inl_of_notMem _ _ hi, netThreshProto_handle_inl,
          netThreshProto_handle_inl]
        simp only [f, Nat.mul_le_mul_left_iff hd0]
        rfl
    · by_cases hi : i ∈ C
      · erw [scaleNetSim_handle_inl, corruptRouter_handle_inr_inl_of_mem _ _ hi,
          corruptRouter_handle_inr_inl_of_mem _ _ hi, StateT.run_map, StateT.run_map,
          netThreshProto_handle_inl, netThreshProto_handle_inl]
        simp only [f, Equiv.prodAssoc_apply, Functor.map_map, Nat.mul_le_mul_left_iff hd0]
        rfl
      · erw [scaleNetSim_handle_inl, corruptRouter_handle_inr_inl_of_notMem _ _ hi,
          corruptRouter_handle_inr_inl_of_notMem _ _ hi]
        rfl
    · change Equiv.prodAssoc _ _ _ <$> (corruptRouter C (netThreshProto (d * B) κ C)).runFrom
        (liftNet (((scaleNetSim d κ C).handle (.inr ())).run ())) (d * c₀) = _
      erw [liftNet_scaleNetSim_inr, Machine.runFrom_map,
        corruptRouter_netThresh_runFrom_repeatQuery (d * B) d (d * c₀) κ C, StateT.run_map,
        (rfl : ((netThreshProto B κ C).handle (.inr ())).run c₀ = pure ((), c₀ + 1)),
        (by rw [Nat.mul_succ] : d * c₀ + d = d * (c₀ + 1))]
      simp only [f]
      rfl
  let z0 : (corruptRouter C (netThreshProto B κ C)).State := (0 : ℕ)
  have hinit : ((Machine.liftRight (partySpec 1 Unit Bool) (scaleNetSim d κ C)).comp
      (corruptRouter C (netThreshProto (d * B) κ C))).init = pure (f z0) := by
    simp [f, z0, Machine.comp, Machine.liftRight, scaleNetSim, corruptRouter, netThreshProto]
  simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_map]
  erw [hinit, (rfl : (corruptRouter C (netThreshProto B κ C)).init = pure z0),
    pure_bind, pure_bind, hcomp, Machine.closeProgram_map, Functor.map_map]
  rfl

/-- `netThreshProto B` pointwise `ConcreteEmulatesWithin`-emulates `netThreshProto (d * B)` for
any scaling factor `1 ≤ d`, with simulator budget `ucCompSimBound d (qA κ)` and `0` advantage. -/
theorem netThreshProto_concreteEmulatesWithin (B : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ConcreteEmulatesWithin (netThreshProto B) (netThreshProto (d * B))
      (fun qA κ => ucCompSimBound d (qA κ)) (fun _ _ _ => 0) := by
  intro AdvQ AdvR A qA hA
  refine ⟨compSim (scaleNetSim d) A, fun κ C => (hA κ C).comp (scaleNetSim_isBounded hd κ C),
    fun κ qZ test _ => ?_⟩
  rw [ucGame, ucGame, ← UC.advantage, advantage_comm, advantage,
    netThreshProto_scale_exec_eq hd A test.corrupted test.env κ test.aux, Game.advantage_self]

/-- `2`-query distinguishing environment invoking the adversary once and then polling party `0`. -/
@[expose] def probeSimEnv : Environment 1 Unit Bool Unit Unit :=
  fun _ _ => do
    let _ ← queryAdv ()
    let r ← queryParty 0 ()
    return decide (r = some true)

/-- `probeSimEnv` makes at most `2` oracle queries under `ucWithinCalls`. -/
theorem probeSimEnv_withinCalls (C : Finset (Fin 1)) (z : List Bool) (κ : ℕ) :
    ucWithinCalls κ 2 ⟨C, probeSimEnv, z⟩ := by
  apply OracleComp.IsCostBounded.mono
  · exact (OracleComp.IsCostBounded.query (cost := fun _ => 1)
      (spec := probOracleSpec (execSpec 1 Unit Bool Unit Unit)) (.inr (.inr ()))).bind
      fun () => (OracleComp.IsCostBounded.query (cost := fun _ => 1)
        (spec := probOracleSpec (execSpec 1 Unit Bool Unit Unit))
        (.inr (.inl ((0 : Fin 1), ())))).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
  · simp

private theorem eval_exec_netThreshProto_repeatNetAdv {B m : ℕ} (hm : B ≤ m)
    (κ : ℕ) (z : List Bool) :
    (exec (netThreshProto B) (repeatNetAdv m) ∅ probeSimEnv κ z).eval = PMF.pure true := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  have hi : (execMachine (netThreshProto B) (repeatNetAdv m) κ ∅).init.eval =
      PMF.pure (((), (0 : ℕ)) : (execMachine (netThreshProto B) (repeatNetAdv m) κ ∅).State) := by
    simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      repeatNetAdv, netThreshProto]
  have h1 : (execMachine (netThreshProto B) (repeatNetAdv m) κ ∅).runFrom
      (ProbOracleComp.query (.inr ())) ((), (0 : ℕ)) = pure ((), ((), m)) := by
    erw [Machine.runFrom_query, execMachine_handle_inr,
      (by simp [repeatNetAdv, StateT.run_lift, liftNet] :
        liftNet (n := 1) (In := Unit) (Out := Bool) ((((repeatNetAdv m) κ ∅).handle ()).run ()) =
          (fun _ => ((), ())) <$> liftNet (n := 1) (In := Unit) (Out := Bool)
            (repeatQuery (spec := netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
              (.inr ()) m)),
      Machine.runFrom_map, corruptRouter_netThresh_runFrom_repeatQuery B m 0 κ ∅, Nat.zero_add]
    rfl
  have h2 : ((execMachine (netThreshProto B) (repeatNetAdv m) κ ∅).handle
      (.inl ((0 : Fin 1), ()))).run ((), m) = pure (some true, ((), m)) := by
    erw [execMachine_handle_inl_of_notMem _ _ _ _ (by simp)]
    have hp : ((netThreshProto B κ ∅).handle (.inl ((0 : Fin 1), ()))).run m =
        pure (some (decide (B ≤ m)), m) := rfl
    erw [hp, decide_eq_true_iff.mpr hm]
    rfl
  erw [hi, PMF.pure_bind, Machine.runFrom_bind, h1, pure_bind, Machine.runFrom_bind,
    Machine.runFrom_query, h2, pure_bind, Machine.runFrom_pure]
  simp [Machine.closeEval_pure, PMF.pure_map]

private theorem netThreshProto_corruptRouter_step_le (B κ : ℕ)
    (q : Fin 1 × Unit ⊕ RoutedNetQ 1 Unit Unit) (c : (corruptRouter ∅ (netThreshProto B κ ∅)).State)
    (r : protocolSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) q)
    (c' : (corruptRouter ∅ (netThreshProto B κ ∅)).State)
    (hmem_step : (r, c') ∈ (Machine.closeEval
      (((corruptRouter ∅ (netThreshProto B κ ∅)).handle q).run c)).support) :
    (show ℕ from c') ≤ (show ℕ from c) + 1 := by
  rcases q with ⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩
  · rw [corruptRouter_handle_inl_of_notMem _ _ (by simp)] at hmem_step
    erw [Machine.closeEval_pure, PMF.mem_support_pure_iff] at hmem_step
    cases hmem_step
    exact Nat.le_succ _
  · rw [corruptRouter_handle_inr_inl_of_notMem _ _ (by simp)] at hmem_step
    erw [StateT.run_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hmem_step
    cases hmem_step
    exact Nat.le_succ _
  · rw [corruptRouter_handle_inr_inr] at hmem_step
    erw [StateT.run_map, Machine.mem_support_closeEval_map] at hmem_step
    rcases hmem_step with ⟨⟨_, c''⟩, hc'', hEq⟩
    cases hEq
    erw [Machine.closeEval_pure, PMF.mem_support_pure_iff] at hc''
    cases hc''
    exact le_rfl

private theorem eval_exec_netThreshProto_bounded_sim {B b : ℕ} (hbB : b < B)
    (S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit) (κ : ℕ)
    (hS : (S κ ∅).IsBounded b) (z : List Bool) :
    (exec (netThreshProto B) S ∅ probeSimEnv κ z).eval = PMF.pure false := by
  apply Cslib.Probability.PMF.ext_bool
  rw [PMF.pure_apply, ite_eq_right (by decide)]
  by_contra hne
  have hmem := (PMF.mem_support_iff _ _).mpr hne
  rw [exec, Machine.eval_run_eq_bind_closeEval, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨st₀, hst₀, hrun⟩
  have hst0_eq : (show ℕ from st₀.2) = 0 := by
    have hmem0 := (mem_support_execMachine_init hst₀).2
    erw [ProbComp.eval_pure, PMF.support_pure] at hmem0
    exact Set.mem_singleton_iff.mp hmem0
  rw [PMF.mem_support_map_iff] at hrun
  rcases hrun with ⟨⟨out, st₂⟩, hrun, rfl⟩
  erw [Machine.runFrom_bind, Machine.mem_support_closeEval_bind] at hrun
  rcases hrun with ⟨⟨_, st₁⟩, hq1, hq2⟩
  erw [Machine.runFrom_query, execMachine_handle_inr, Machine.mem_support_closeEval_map] at hq1
  rcases hq1 with ⟨⟨⟨_, _⟩, c₁⟩, hc1, hst1⟩
  have hc1_le : (show ℕ from st₁.2) ≤ b := by
    rw [(congrArg (·.2.2) hst1).symm]
    simpa [hst0_eq, Nat.zero_add] using
      mem_support_closeEval_runFrom_nat_le (corruptRouter ∅ (netThreshProto B κ ∅))
        (fun (c : (corruptRouter ∅ (netThreshProto B κ ∅)).State) => (show ℕ from c))
        (netThreshProto_corruptRouter_step_le B κ)
        (liftNet (((S κ ∅).handle ()).run st₀.1))
        (Machine.isQueryBounded_liftRightProgram (L := partySpec 1 Unit Bool) (hS.2 () st₀.1))
        st₀.2 hc1
  erw [Machine.runFrom_bind, Machine.mem_support_closeEval_bind] at hq2
  rcases hq2 with ⟨⟨r0, st1'⟩, hr0, hfin⟩
  erw [Machine.runFrom_pure, Machine.mem_support_closeEval_pure] at hfin
  erw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ _ _ _ (by simp),
    Machine.mem_support_closeEval_map] at hr0
  rcases hr0 with ⟨⟨x0, c2⟩, hc2, hEq⟩
  erw [Machine.closeEval_pure, PMF.mem_support_pure_iff] at hc2
  rcases hc2 with ⟨rfl, rfl⟩
  have hdec : decide (r0 = some true) = true := (Prod.mk.inj hfin).1.symm
  rw [(Prod.mk.inj hEq).1.symm] at hdec
  have hB : B ≤ (show ℕ from st₁.2) := by simpa using hdec
  omega

/-- **Multiplicative simulator call-budget sharpness:** for any source threshold `B_src ≤ qA`
(e.g., `B_src = qA` matched against `netThreshProto (d₂ * d₁ * qA)` with `b < d₂ * d₁ * qA`),
`repeatNetAdv qA` (`IsBounded qA`) achieves exact distinguishing advantage `1` on the `2`-query
environment `probeSimEnv` against every simulator `S` whose per-activation budget `b` falls
strictly below `B_tgt` (`b < B_tgt`). Composes directly with
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_netThreshProto_eq_one {B_src B_tgt qA b : ℕ}
    (hsrc : B_src ≤ qA) (hb : b < B_tgt)
    (S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit) (κ : ℕ)
    (hS : (S κ ∅).IsBounded b) (z : List Bool) :
    advantage (netThreshProto B_src) (netThreshProto B_tgt) (repeatNetAdv qA) S
      ∅ probeSimEnv κ z = 1 := by
  simp [advantage, eval_exec_netThreshProto_repeatNetAdv hsrc,
    eval_exec_netThreshProto_bounded_sim hb S κ hS, Game.succProbability, PMF.pure_apply]

/-! ### 3. Call-budget threshold sharpness (`partyThreshProto`, `q ≤ k` vs `q = k + 1`) -/

/-- One-party protocol counting party `0` inputs: returns `some false` on the first `k` party
activations and `some true` starting at the `(k + 1)`-th activation. -/
@[expose] def partyThreshProto (k : ℕ) : Protocol 1 Unit Bool Unit Unit :=
  fun _ _ =>
    { State := ℕ
      init := pure 0
      handle := fun
        | .inl (_, ()) => do
          let c ← get
          set (c + 1)
          pure (some (decide (k ≤ c)))
        | .inr () => pure () }

/-- Constant-`false` one-party protocol returning `some false` on every party input. -/
@[expose] def falseConstProto : Protocol 1 Unit Bool Unit Unit :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun
        | .inl (_, ()) => pure (some false)
        | .inr () => pure () }

private theorem runFrom_corruptRouter_liftNet_partyThresh_eq (k κ c : ℕ) {β : Type}
    (progN : ProbOracleComp (netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)) β) :
    (corruptRouter ∅ (partyThreshProto k κ ∅)).runFrom (liftNet progN) c =
      (fun (x, _) => (x, c)) <$>
        (corruptRouter ∅ (falseConstProto κ ∅)).runFrom (liftNet progN) () := by
  have h := Machine.runFrom_interpret_intertwine
    (corruptRouter ∅ (partyThreshProto k κ ∅)) (corruptRouter ∅ (falseConstProto κ ∅))
    (fun q => ProbOracleComp.query
      (spec := protocolSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)) (.inr q))
    (fun q => ProbOracleComp.query
      (spec := protocolSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)) (.inr q))
    (fun _ => True) (fun s₁ _ => s₁ = c) progN
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) progN)
    c () rfl pure (fun (x, _) => pure (x, c)) (fun _ _ _ h => h ▸ rfl)
    (fun q s₁ _ k₁ k₂ _ hs₁ hk => by
      subst hs₁
      rcases q with ⟨i, ⟨⟩⟩ | ⟨⟩
      · erw [Machine.runFrom_query, Machine.runFrom_query,
          corruptRouter_handle_inr_inl_of_notMem _ _ (by simp),
          corruptRouter_handle_inr_inl_of_notMem _ _ (by simp), pure_bind, pure_bind]
        exact hk _ _ _ rfl
      · erw [Machine.runFrom_query, Machine.runFrom_query,
          corruptRouter_handle_inr_inr, corruptRouter_handle_inr_inr, pure_bind, pure_bind]
        exact hk _ _ _ rfl)
  simpa [liftNet, Machine.liftRightProgram, map_eq_bind_pure_comp] using h

private theorem closeEval_execMachine_partyThresh_runFrom_eq {k : ℕ}
    {AdvQ AdvR : Type} (A : ExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR)
    (κ : ℕ) {α : Type} (prog : ProbOracleComp (execSpec 1 Unit Bool AdvQ AdvR) α)
    {m : ℕ} (hm : OracleComp.IsQueryBounded prog m) (sA : (A κ ∅).State) (c : ℕ)
    (hcm : c + m ≤ k) :
    (Machine.closeEval ((execMachine (partyThreshProto k) A κ ∅).runFrom prog (sA, c))).map
        (fun (x, st) => (x, st.1)) =
      (Machine.closeEval ((execMachine falseConstProto A κ ∅).runFrom prog (sA, ()))).map
        (fun (x, st) => (x, st.1)) := by
  induction prog using OracleComp.induction generalizing sA c m with
  | pure x =>
    erw [Machine.runFrom_pure, Machine.runFrom_pure]
    simp [Machine.closeEval_pure, PMF.pure_map]
  | query_bind q _ ih =>
    simp only [PFunctor.FreeM.bind_eq_bind] at hm ⊢
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hm
    erw [Machine.runFrom_bind, Machine.runFrom_bind]
    rcases q with u | ⟨⟨i, ⟨⟩⟩ | a⟩
    · erw [Machine.runFrom_query_inl, Machine.runFrom_query_inl, bind_map_left, bind_map_left]
      simp only [Machine.closeEval_bind, PMF.map_bind]
      exact congrArg _ (funext fun i => ih i (hcont i) sA c (by omega))
    · simp only [Machine.closeEval_bind, PMF.map_bind]
      have h1 : Machine.closeEval ((execMachine (partyThreshProto k) A κ ∅).runFrom
          (ProbOracleComp.query (.inl (i, ()))) (sA, c)) =
          PMF.pure (some false,
            ((sA, c + 1) : (execMachine (partyThreshProto k) A κ ∅).State)) := by
        erw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ _ _ _ (by simp),
          (rfl : ((partyThreshProto k κ ∅).handle (.inl (i, ()))).run c =
            pure (some (decide (k ≤ c)), c + 1)),
          map_pure, Machine.closeEval_pure, decide_eq_false (by omega)]
        rfl
      have h2 : Machine.closeEval ((execMachine falseConstProto A κ ∅).runFrom
          (ProbOracleComp.query (.inl (i, ()))) (sA, ())) =
          PMF.pure (some false, ((sA, ()) : (execMachine falseConstProto A κ ∅).State)) := by
        erw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ _ _ _ (by simp),
          (rfl : ((falseConstProto κ ∅).handle (.inl (i, ()))).run () = pure (some false, ())),
          map_pure, Machine.closeEval_pure]
        rfl
      erw [h1, h2, PMF.pure_bind, PMF.pure_bind]
      exact ih (some false) (hcont _) sA (c + 1) (by omega)
    · simp only [Machine.closeEval_bind, PMF.map_bind]
      have ha : ((execMachine (partyThreshProto k) A κ ∅).runFrom
          (ProbOracleComp.query (.inr a)) (sA, c)) =
          (fun (r, st) => (r, (st.1, c))) <$>
            ((execMachine falseConstProto A κ ∅).runFrom
              (ProbOracleComp.query (.inr a)) (sA, ())) := by
        erw [Machine.runFrom_query, Machine.runFrom_query, execMachine_handle_inr,
          execMachine_handle_inr,
          runFrom_corruptRouter_liftNet_partyThresh_eq k κ c (((A κ ∅).handle a).run sA),
          Functor.map_map, Functor.map_map]
      erw [ha, Machine.closeEval_map, PMF.bind_map]
      exact congrArg _ (funext fun ⟨r, ⟨sA', _⟩⟩ => ih r (hcont r) sA' c (by omega))

/-- For any environment making at most `k` calls at `C = ∅`, `partyThreshProto k` agrees with
`falseConstProto` with zero distinguishing advantage against any shared adversary `A`. -/
theorem partyThreshProto_withinCalls_eq_zero (k : ℕ)
    {AdvQ AdvR : Type} (A : ExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR)
    (Z : Environment 1 Unit Bool AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hZ : OracleComp.IsQueryBounded (Z κ z) k) :
    advantage (partyThreshProto k) falseConstProto A A ∅ Z κ z = 0 := by
  rw [advantage]
  have heq : (exec (partyThreshProto k) A ∅ Z κ z).eval =
      (exec falseConstProto A ∅ Z κ z).eval := by
    rw [exec, exec, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
    have hi1 : (execMachine (partyThreshProto k) A κ ∅).init.eval =
        ((liftAdversary (A κ ∅)).init.eval).map fun sA =>
          ((sA, (0 : ℕ)) : (execMachine (partyThreshProto k) A κ ∅).State) := by
      simp [execMachine, Machine.comp, corruptRouter, partyThreshProto]
    have hi2 : (execMachine falseConstProto A κ ∅).init.eval =
        ((liftAdversary (A κ ∅)).init.eval).map fun sA =>
          ((sA, ()) : (execMachine falseConstProto A κ ∅).State) := by
      simp [execMachine, Machine.comp, corruptRouter, falseConstProto]
    erw [hi1, hi2, PMF.bind_map, PMF.bind_map]
    congr 1
    funext sA
    have hrun := congrArg (PMF.map Prod.fst)
      (closeEval_execMachine_partyThresh_runFrom_eq A κ (Z κ z) hZ sA 0 (Nat.zero_add k).le)
    rw [PMF.map_comp, PMF.map_comp] at hrun
    exact hrun
  rw [heq, Game.advantage_self]

/-- Environment polling party `0` `m` times sequentially and returning whether the final query
answered `some true`. -/
def repeatAskPartyEnv : ℕ → {AdvQ AdvR : Type} → Environment 1 Unit Bool AdvQ AdvR
  | 0, _, _ => fun _ _ => pure false
  | m + 1, _, _ => fun _ _ => do
    let _ ← repeatQuery (spec := execSpec 1 Unit Bool _ _) (.inl (0, ())) m
    let r ← queryParty 0 ()
    return decide (r = some true)

/-- `repeatAskPartyEnv m` makes at most `m` queries under `ucWithinCalls`. -/
theorem repeatAskPartyEnv_withinCalls (m : ℕ) {AdvQ AdvR : Type} (C : Finset (Fin 1))
    (z : List Bool) (κ : ℕ) :
    ucWithinCalls κ m ⟨C, (repeatAskPartyEnv m : Environment 1 Unit Bool AdvQ AdvR), z⟩ := by
  cases m with
  | zero => exact OracleComp.IsCostBounded.pure false 0
  | succ m =>
    apply OracleComp.IsCostBounded.mono
    · exact (repeatQuery_isQueryBounded (spec := execSpec 1 Unit Bool AdvQ AdvR)
        (.inl ((0 : Fin 1), ())) m).bind fun () =>
        (OracleComp.IsCostBounded.query (cost := fun _ => 1)
          (spec := probOracleSpec (execSpec 1 Unit Bool AdvQ AdvR))
          (.inr (.inl ((0 : Fin 1), ())))).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0
    · simp

private theorem runFrom_repeatQuery_partyThresh (k κ m : ℕ)
    {AdvQ AdvR : Type} (A : ExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR)
    (sA : (A κ ∅).State) (c : ℕ) :
    (execMachine (partyThreshProto k) A κ ∅).runFrom
        (repeatQuery (spec := execSpec 1 Unit Bool AdvQ AdvR) (.inl (0, ())) m) (sA, c) =
      pure ((), (sA, c + m)) := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih =>
    simp only [repeatQuery]
    erw [Machine.runFrom_bind]
    have hq : (execMachine (partyThreshProto k) A κ ∅).runFrom
        (ProbOracleComp.query (.inl ((0 : Fin 1), ()))) (sA, c) =
        pure (some (decide (k ≤ c)),
          ((sA, c + 1) : (execMachine (partyThreshProto k) A κ ∅).State)) := by
      erw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ _ _ _ (by simp)]
      rfl
    erw [hq, pure_bind, ih (c + 1), Nat.add_assoc, Nat.add_comm 1 m]

private theorem runFrom_repeatQuery_falseConst (κ m : ℕ)
    {AdvQ AdvR : Type} (S : ExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR)
    (sS : (S κ ∅).State) :
    (execMachine falseConstProto S κ ∅).runFrom
        (repeatQuery (spec := execSpec 1 Unit Bool AdvQ AdvR) (.inl (0, ())) m) (sS, ()) =
      pure ((), (sS, ())) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [repeatQuery]
    erw [Machine.runFrom_bind]
    have hq : (execMachine falseConstProto S κ ∅).runFrom
        (ProbOracleComp.query (.inl ((0 : Fin 1), ()))) (sS, ()) =
        pure (some false, ((sS, ()) : (execMachine falseConstProto S κ ∅).State)) := by
      erw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ _ _ _ (by simp)]
      rfl
    erw [hq, pure_bind, ih]

private theorem eval_exec_empty_bind_const (P : Protocol 1 Unit Bool Unit Unit)
    {AdvQ AdvR : Type} (A : ExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR)
    (Z : Environment 1 Unit Bool AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (z0 : (corruptRouter ∅ (P κ ∅)).State)
    (hi : (execMachine P A κ ∅).init.eval =
      ((liftAdversary (A κ ∅)).init.eval).map fun sA => ((sA, z0) : (execMachine P A κ ∅).State))
    (out : Bool) (hstep : ∀ sA : (liftAdversary (A κ ∅)).State,
      (Machine.closeEval ((execMachine P A κ ∅).runFrom (Z κ z)
        ((sA, z0) : (execMachine P A κ ∅).State))).map Prod.fst = PMF.pure out) :
    (exec P A ∅ Z κ z).eval = PMF.pure out := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  have hbm : ∀ (q : PMF (liftAdversary (A κ ∅)).State)
      (f : (execMachine P A κ ∅).State → PMF Bool),
      (q.map fun sA => ((sA, z0) : (execMachine P A κ ∅).State)).bind f =
        q.bind fun sA => f (sA, z0) := fun q f => PMF.bind_map _ _ _
  erw [hi, hbm]
  simp_rw [hstep]
  exact PMF.bind_const _ _

/-- **Budget-threshold sharpness (`k` vs `k + 1`):** on `k + 1` queries
(`repeatAskPartyEnv (k + 1)`), every pair `(A, S)` (even unbounded) distinguishes
`partyThreshProto k` from `falseConstProto` at `C = ∅` with exact advantage `1`,
composing directly with `Game.IndistinguishableWithin.not_of_lt` (with `k = 0` recovering the
`q = 0` vs `q = 1` threshold). -/
theorem advantage_partyThreshProto_succ_eq_one (k : ℕ) {AdvQ AdvR : Type}
    (A S : ExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    advantage (partyThreshProto k) falseConstProto A S ∅ (repeatAskPartyEnv (k + 1)) κ z = 1 := by
  let z0 : (corruptRouter ∅ (partyThreshProto k κ ∅)).State := (0 : ℕ)
  have he1 : (exec (partyThreshProto k) A ∅ (repeatAskPartyEnv (k + 1)) κ z).eval =
      PMF.pure true := by
    refine eval_exec_empty_bind_const (partyThreshProto k) A (repeatAskPartyEnv (k + 1)) κ z z0
      (by simp [z0, execMachine, Machine.comp, corruptRouter, partyThreshProto]) true fun sA => ?_
    simp only [repeatAskPartyEnv]
    erw [Machine.runFrom_bind, runFrom_repeatQuery_partyThresh, Nat.zero_add, pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query,
      execMachine_handle_inl_of_notMem _ _ _ _ (by simp)]
    have hp : ((partyThreshProto k κ ∅).handle (.inl ((0 : Fin 1), ()))).run k =
        pure (some (decide (k ≤ k)), k + 1) := rfl
    erw [hp, map_pure, pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp
  have he2 : (exec falseConstProto S ∅ (repeatAskPartyEnv (k + 1)) κ z).eval =
      PMF.pure false := by
    refine eval_exec_empty_bind_const falseConstProto S (repeatAskPartyEnv (k + 1)) κ z ()
      (by simp [execMachine, Machine.comp, corruptRouter, falseConstProto]) false fun sS => ?_
    simp only [repeatAskPartyEnv]
    erw [Machine.runFrom_bind, runFrom_repeatQuery_falseConst, pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query,
      execMachine_handle_inl_of_notMem _ _ _ _ (by simp)]
    have hp : ((falseConstProto κ ∅).handle (.inl ((0 : Fin 1), ()))).run () =
        pure (some false, ()) := rfl
    erw [hp, map_pure, pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    rfl
  simp [advantage, he1, he2, Game.succProbability, PMF.pure_apply]

end Sharpness

end Cslib.Crypto.Protocols.UC
