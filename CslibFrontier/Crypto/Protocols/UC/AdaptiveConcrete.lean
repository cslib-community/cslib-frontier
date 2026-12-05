/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition

import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Concrete `Game.IndistinguishableWithin` security for snapshot adaptive UC

This module reformulates adaptive UC emulation in this library's snapshot, call-bounded port model
(`CslibFrontier/Crypto/Protocols/UC/Adaptive.lean`,
`CslibFrontier/Crypto/Protocols/UC/AdaptiveDummyAdversary.lean`, and
`CslibFrontier/Crypto/Protocols/UC/AdaptiveComposition.lean`) directly over
`Cslib.Crypto.Game.IndistinguishableWithin`, parameterized by concrete `ℕ → ℕ` call schedules
(`qA`, `qD`, `qS`, `qZ`) and an explicit concrete error `ε : ℕ → ℝ≥0` without requiring `Polynomial`
bounds.

## Scope

All definitions and theorems operate in `cslib-frontier`'s snapshot, call-bounded, fixed-`n`-party
adaptive UC model (`CorruptionMode` and `PartyMemory`): budgets count oracle calls per activation
or total environment calls via `Machine.IsBounded` and `OracleComp.IsQueryBounded` rather than
Turing-machine runtime, and `.nonErasing` histories expose caller-supplied `AdaptiveProtocol.view`
snapshots rather than enforcing [Canetti2020] §7.1.1's write-once storage or coin-exposure rules.
Single-session concrete adaptive composition without `CorruptSync` works via
`AdaptiveEmulatesDummyWithin.composeConcrete`, `AdaptiveEmulatesWithin.composeConcrete`, and
`AdaptiveRealizesConcrete.compose_trans`, inheriting polynomial hybrid/simulator schedules from
`CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition` (since `adaptiveHybridSim` and
`absorbAdaptiveHybrid` are non-exposed in that module).

## Main definitions

* `Cslib.Crypto.Protocols.UC.AdaptiveTest`,
  `Cslib.Crypto.Protocols.UC.adaptiveWorld`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEnvWithin`: `Game`-valued adaptive execution family and
  concrete environment query-budget predicate.
* `Cslib.Crypto.Protocols.UC.absorbConcreteBound`,
  `Cslib.Crypto.Protocols.UC.compConcreteBudget`: explicit `ℕ → ℕ` call-budget transfers.
* `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesDummyConcrete`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesConcrete`,
  `Cslib.Crypto.Protocols.UC.AdaptiveRealizesConcrete`: concrete `Game.IndistinguishableWithin`
  adaptive emulation and realization predicates.

## Main results

* `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesConcrete.refl`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesConcrete.trans`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesDummyConcrete.mono`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesConcrete.mono`: reflexivity, transitivity, and error
  monotonicity.
* `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesDummyConcrete.emulatesConcrete`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesConcrete.emulatesDummyConcrete`: concrete adaptive
  dummy-adversary equivalence with zero error loss.
* `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesDummyWithin.composeConcrete`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesWithin.composeConcrete`,
  `Cslib.Crypto.Protocols.UC.AdaptiveRealizesConcrete.compose_trans`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesDummyWithin.compose_erasing_concrete`: concrete
  single-session adaptive composition theorems.
* `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesDummyWithin.toConcrete`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesWithin.toConcrete`,
  `Cslib.Crypto.Protocols.UC.adaptiveEmulatesDummyWithin_of_concrete`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulates.of_concrete`: compatibility bridges between concrete
  `Game.IndistinguishableWithin` bounds and `AdaptiveEmulatesDummyWithin` /
  `AdaptiveEmulatesWithin` / `AdaptiveEmulates`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4.3, 7.1, 7.1.1, and 7.2
  (J. ACM 67(5), Art. 28, 2020; ePrint 2000/067 of Feb 11, 2020).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR BackQ BackR : Type}
  {NetQ₁ NetR₁ View₁ NetQ₂ NetR₂ View₂ NetQ₃ NetR₃ View₃ : Type}
  {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ Viewρ GQ GR : Type}

/-! ### Game-valued adaptive execution and concrete `ℕ → ℕ` budgets -/

/-- A concrete adaptive UC distinguisher: an adaptive environment together with an auxiliary input
word `z : List Bool`. -/
abbrev AdaptiveTest (n : ℕ) (In Out AdvQ AdvR : Type) : Type :=
  AdaptiveEnvironment n In Out AdvQ AdvR × List Bool

/-- The `Game` experiment induced by running `P` and `A` under corruption mode `mode` against test
`(Z, z)` at security parameter `κ`. -/
@[expose] noncomputable def adaptiveWorld (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) :
    AdaptiveTest n In Out AdvQ AdvR → ℕ → Game :=
  fun test κ => (adaptiveExec mode P A test.1 κ test.2).eval

/-- At security parameter `κ`, test `(Z, z)` issues at most `qZ κ` queries in total. -/
@[expose] def AdaptiveEnvWithin (qZ : ℕ → ℕ) :
    ℕ → Unit → AdaptiveTest n In Out AdvQ AdvR → Prop :=
  fun κ _ test => OracleComp.IsQueryBounded (test.1 κ test.2) (qZ κ)

/-- Query-budget bound of absorbing a `qA`-bounded machine or protocol into a `qZ`-bounded
environment: `qA κ + 1 + qZ κ * (qA κ + 2)`. -/
@[expose] def absorbConcreteBound (qZ qA : ℕ → ℕ) : ℕ → ℕ :=
  fun κ => qA κ + 1 + qZ κ * (qA κ + 2)

/-- Per-activation call budget of `compAdaptiveSim S_D A`: `qA κ * (qD κ + 1) + qD κ`. -/
@[expose] def compConcreteBudget (qA qD : ℕ → ℕ) : ℕ → ℕ :=
  fun κ => qA κ * (qD κ + 1) + qD κ

/-- Pointwise per-activation call budget transfer for `compAdaptiveSim S_D A` along concrete
`ℕ → ℕ` schedules `qD` and `qA`. -/
theorem isBounded_compAdaptiveSim_concrete
    {S_D : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂
      (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁)}
    {A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR}
    {qD qA : ℕ → ℕ}
    (hS : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hA : ∀ κ, (A.machine κ).IsBounded (qA κ)) :
    ∀ κ, ((compAdaptiveSim S_D A).machine κ).IsBounded (compConcreteBudget qA qD κ) := by
  intro κ
  let S₀ : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂
      (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁) :=
    { initial := S_D.initial, machine := fun _ => S_D.machine κ }
  let A₀ : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR :=
    { initial := A.initial, machine := fun _ => A.machine κ }
  have hS₀ : S₀.PolyBounded (Polynomial.C (qD κ)) := fun _ => by simpa [S₀] using hS κ
  have hA₀ : A₀.PolyBounded (Polynomial.C (qA κ)) := fun _ => by simpa [A₀] using hA κ
  have hcomp := compAdaptiveSim_polyBounded hS₀ hA₀ κ
  simpa [compAdaptiveSim, compConcreteBudget, S₀, A₀, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_one, Polynomial.eval_C] using hcomp

/-- Pointwise query-budget transfer for `absorbAdaptiveAdversary A Z` along concrete `ℕ → ℕ`
schedules `qA` and `qZ`. -/
theorem isQueryBounded_absorbAdaptiveAdversary_concrete
    {A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR}
    {Z : AdaptiveEnvironment n In Out AdvQ AdvR}
    {qA qZ : ℕ → ℕ} {κ : ℕ} {z : List Bool}
    (hA : (A.machine κ).IsBounded (qA κ))
    (hZ : OracleComp.IsQueryBounded (Z κ z) (qZ κ)) :
    OracleComp.IsQueryBounded (absorbAdaptiveAdversary A Z κ z) (absorbConcreteBound qZ qA κ) := by
  let A₀ : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR :=
    { initial := A.initial, machine := fun _ => A.machine κ }
  let Z₀ : AdaptiveEnvironment n In Out AdvQ AdvR := fun _ _ => Z κ z
  have hA₀ : A₀.PolyBounded (Polynomial.C (qA κ)) := fun _ => by simpa [A₀] using hA
  have hZ₀ : Z₀.PolyBounded (Polynomial.C (qZ κ)) := fun _ _ => by simpa [Z₀] using hZ
  have hbound := absorbAdaptiveAdversary_polyBounded hA₀ hZ₀ κ z
  simpa [absorbAdaptiveAdversary, absorbConcreteBound, eval_absorbPoly, A₀, Z₀,
    Polynomial.eval_C] using hbound

/-! ### Canonical `Game.IndistinguishableWithin` adaptive UC predicates -/

/-- Concrete `Game.IndistinguishableWithin` emulation of the adaptive dummy adversary in the
snapshot adaptive UC model: for every initial corruption schedule `C₀`, some dummy simulator `S_D`
has per-activation call bound `qD κ` and satisfies `Game.IndistinguishableWithin` against every
`qZ`-bounded test `(Z, z)` within concrete advantage `ε κ`. -/
@[expose] def AdaptiveEmulatesDummyConcrete (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁)
    (Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂)
    (qD qZ : ℕ → ℕ) (ε : ℕ → ℝ≥0) : Prop :=
  ∀ C₀ : ℕ → Finset (Fin n),
    ∃ S_D : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂
        (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁),
      (∀ κ, (S_D.machine κ).IsBounded (qD κ)) ∧
        Game.IndistinguishableWithin
          (adaptiveWorld mode P (adaptiveDummyAdversary C₀ NetQ₁ NetR₁))
          (adaptiveWorld mode Q S_D)
          (AdaptiveEnvWithin qZ) (fun κ _ => ε κ)

/-- Concrete `Game.IndistinguishableWithin` adaptive UC emulation along concrete `ℕ → ℕ` schedules
`(qA, qS, qZ)` and error `ε : ℕ → ℝ≥0`. -/
@[expose] def AdaptiveEmulatesConcrete (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁)
    (Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂)
    (qA qS qZ : ℕ → ℕ) (ε : ℕ → ℝ≥0) : Prop :=
  ∀ (AdvQ AdvR : Type) (A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR),
    (∀ κ, (A.machine κ).IsBounded (qA κ)) →
    ∃ S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR,
      (∀ κ, (S.machine κ).IsBounded (qS κ)) ∧
        Game.IndistinguishableWithin
          (adaptiveWorld mode P A) (adaptiveWorld mode Q S)
          (AdaptiveEnvWithin qZ) (fun κ _ => ε κ)

/-- Concrete `Game.IndistinguishableWithin` adaptive UC realization of an ideal functionality `F`
with view-leakage map `reveal`. -/
abbrev AdaptiveRealizesConcrete (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View₁)
    (F : IdealFunctionality n In Out BackQ BackR)
    (reveal : (κ : ℕ) → F.State → Fin n → View₂)
    (qA qS qZ : ℕ → ℕ) (ε : ℕ → ℝ≥0) : Prop :=
  AdaptiveEmulatesConcrete mode P (F.toAdaptive reveal) qA qS qZ ε

/-! ### Monotonicity, reflexivity, and transitivity -/

/-- Enlarging the simulator budget or error bound preserves `AdaptiveEmulatesDummyConcrete`. -/
theorem AdaptiveEmulatesDummyConcrete.mono {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {qD qD' qZ : ℕ → ℕ} {ε ε' : ℕ → ℝ≥0}
    (h : AdaptiveEmulatesDummyConcrete mode P Q qD qZ ε)
    (hq : ∀ κ, qD κ ≤ qD' κ) (hε : ∀ κ, ε κ ≤ ε' κ) :
    AdaptiveEmulatesDummyConcrete mode P Q qD' qZ ε' := fun C₀ =>
  let ⟨S_D, hSD, hadv⟩ := h C₀
  ⟨S_D, fun κ => (hSD κ).mono (hq κ), hadv.mono fun κ _ => hε κ⟩

/-- Enlarging the simulator budget or error bound preserves `AdaptiveEmulatesConcrete`. -/
theorem AdaptiveEmulatesConcrete.mono {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {qA qS qS' qZ : ℕ → ℕ} {ε ε' : ℕ → ℝ≥0}
    (h : AdaptiveEmulatesConcrete mode P Q qA qS qZ ε)
    (hq : ∀ κ, qS κ ≤ qS' κ) (hε : ∀ κ, ε κ ≤ ε' κ) :
    AdaptiveEmulatesConcrete mode P Q qA qS' qZ ε' := fun AdvQ AdvR A hA =>
  let ⟨S, hS, hadv⟩ := h AdvQ AdvR A hA
  ⟨S, fun κ => (hS κ).mono (hq κ), hadv.mono fun κ _ => hε κ⟩

/-- Every adaptive protocol concretely dummy-emulates itself with zero error. -/
theorem AdaptiveEmulatesDummyConcrete.refl (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View) (qZ : ℕ → ℕ) :
    AdaptiveEmulatesDummyConcrete mode P P (fun _ => 1) qZ (fun _ => 0) := fun C₀ =>
  ⟨adaptiveDummyAdversary C₀ NetQ NetR,
    fun κ => by
      have h := adaptiveDummyAdversary_polyBounded (n := n) (In := In) (Out := Out)
        (View := View) C₀ NetQ NetR κ
      simpa using h,
    Game.IndistinguishableWithin.refl _ _⟩

/-- Every adaptive protocol concretely emulates itself with zero error (`qS = qA`). -/
theorem AdaptiveEmulatesConcrete.refl (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View) (qA qZ : ℕ → ℕ) :
    AdaptiveEmulatesConcrete mode P P qA qA qZ (fun _ => 0) := fun _ _ A hA =>
  ⟨A, hA, Game.IndistinguishableWithin.refl _ _⟩

/-- Concrete adaptive transitivity: concrete errors add cleanly (`ε₁ + ε₂`) through intermediate
simulator budget `qS₁`. -/
theorem AdaptiveEmulatesConcrete.trans {mode : CorruptionMode}
    {P₁ : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {P₂ : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {P₃ : AdaptiveProtocol n In Out NetQ₃ NetR₃ View₃}
    {qA qS₁ qS₂ qZ : ℕ → ℕ} {ε₁ ε₂ : ℕ → ℝ≥0}
    (h₁₂ : AdaptiveEmulatesConcrete mode P₁ P₂ qA qS₁ qZ ε₁)
    (h₂₃ : AdaptiveEmulatesConcrete mode P₂ P₃ qS₁ qS₂ qZ ε₂) :
    AdaptiveEmulatesConcrete mode P₁ P₃ qA qS₂ qZ (fun κ => ε₁ κ + ε₂ κ) := by
  intro AdvQ AdvR A hA
  obtain ⟨S₂, hS₂, hadv₁₂⟩ := h₁₂ AdvQ AdvR A hA
  obtain ⟨S₃, hS₃, hadv₂₃⟩ := h₂₃ AdvQ AdvR S₂ hS₂
  exact ⟨S₃, hS₃, hadv₁₂.trans hadv₂₃⟩

/-! ### Concrete adaptive dummy-adversary completeness -/

/-- **Concrete adaptive dummy-adversary completeness:** concrete dummy-adversary emulation at
absorbed budget `absorbConcreteBound qZ qA` implies general `AdaptiveEmulatesConcrete` with
concrete simulator budget `compConcreteBudget qA qD` and zero extra error. -/
theorem AdaptiveEmulatesDummyConcrete.emulatesConcrete {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {qD qZ qA : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    (h : AdaptiveEmulatesDummyConcrete mode P Q qD (absorbConcreteBound qZ qA) ε) :
    AdaptiveEmulatesConcrete mode P Q qA (compConcreteBudget qA qD) qZ ε := by
  intro AdvQ AdvR A hA
  obtain ⟨S_D, hSD, hadv⟩ := h A.initial
  refine ⟨compAdaptiveSim S_D A, isBounded_compAdaptiveSim_concrete hSD hA, ?_⟩
  intro κ _ ⟨Z, z⟩ hZ
  change adaptiveAdvantage mode P Q A (compAdaptiveSim S_D A) Z κ z ≤ ε κ
  rw [adaptiveAdvantage_compAdaptiveSim]
  exact hadv κ () (absorbAdaptiveAdversary A Z, z)
    (isQueryBounded_absorbAdaptiveAdversary_concrete (hA κ) hZ)

/-- **Concrete adaptive dummy specialization:** `AdaptiveEmulatesConcrete` at `qA = 1` implies
`AdaptiveEmulatesDummyConcrete` with the same error and simulator budget. -/
theorem AdaptiveEmulatesConcrete.emulatesDummyConcrete {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {qS qZ : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    (h : AdaptiveEmulatesConcrete mode P Q (fun _ => 1) qS qZ ε) :
    AdaptiveEmulatesDummyConcrete mode P Q qS qZ ε := by
  intro C₀
  exact h _ _ (adaptiveDummyAdversary C₀ NetQ₁ NetR₁) fun κ => by
    have hbd := adaptiveDummyAdversary_polyBounded (n := n) (In := In) (Out := Out)
      (View := View₁) C₀ NetQ₁ NetR₁ κ
    simpa using hbd

/-! ### Compatibility bridges with `AdaptiveEmulatesDummyWithin`, `AdaptiveEmulatesWithin`, and
`AdaptiveEmulates` -/

private theorem polyBounded_singleKappa_adaptiveEnv
    {Z : AdaptiveEnvironment n In Out AdvQ AdvR}
    {qZ : ℕ → ℕ} {pZ : Polynomial ℕ} (hqZ : ∀ κ, qZ κ ≤ pZ.eval κ)
    {κ : ℕ} {z : List Bool} (hZ : OracleComp.IsQueryBounded (Z κ z) (qZ κ)) :
    AdaptiveEnvironment.PolyBounded (n := n) (In := In) (Out := Out) (AdvQ := AdvQ) (AdvR := AdvR)
      (fun κ' _ => if κ' = κ then Z κ z else pure false) pZ := fun κ' _ => by
  dsimp only
  split_ifs with hκ
  · rw [hκ]; exact hZ.mono (hqZ κ)
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)

/-- Any polynomial concrete dummy emulation (`AdaptiveEmulatesDummyWithin`) yields
`AdaptiveEmulatesDummyConcrete` for every `ℕ → ℕ` environment budget dominated by `pZ`. -/
theorem AdaptiveEmulatesDummyWithin.toConcrete {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : AdaptiveEmulatesDummyWithin mode P Q pD ε)
    {qZ : ℕ → ℕ} (pZ : Polynomial ℕ) (hqZ : ∀ κ, qZ κ ≤ pZ.eval κ) :
    AdaptiveEmulatesDummyConcrete mode P Q (fun κ => pD.eval κ) qZ (ε pZ) := by
  intro C₀
  obtain ⟨S_D, hSD, hadv⟩ := h C₀
  refine ⟨S_D, hSD, fun κ _ ⟨Z, z⟩ hZ => ?_⟩
  let Z₀ : AdaptiveEnvironment n In Out (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁) :=
    fun κ' _ => if κ' = κ then Z κ z else pure false
  have hZ₀ : Z₀.PolyBounded pZ := polyBounded_singleKappa_adaptiveEnv hqZ hZ
  change adaptiveAdvantage mode P Q (adaptiveDummyAdversary C₀ NetQ₁ NetR₁) S_D Z κ z ≤ ε pZ κ
  simpa only [adaptiveAdvantage, adaptiveExec, Z₀, ↓reduceIte] using hadv Z₀ pZ hZ₀ κ z

/-- Polynomial concrete adaptive emulation (`AdaptiveEmulatesWithin`) yields
`AdaptiveEmulatesConcrete` for every `qA ≤ pA.eval` and `qZ ≤ pZ.eval`. -/
theorem AdaptiveEmulatesWithin.toConcrete {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : AdaptiveEmulatesWithin mode P Q g ε)
    {qA qZ : ℕ → ℕ} (pA pZ : Polynomial ℕ)
    (hqA : ∀ κ, qA κ ≤ pA.eval κ) (hqZ : ∀ κ, qZ κ ≤ pZ.eval κ) :
    AdaptiveEmulatesConcrete mode P Q qA (fun κ => g.eval (κ + pA.eval κ)) qZ (ε pA pZ) := by
  intro AdvQ AdvR A hA
  obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA fun κ => (hA κ).mono (hqA κ)
  refine ⟨S, fun κ => (hS κ).mono (hSg κ), fun κ _ ⟨Z, z⟩ hZ => ?_⟩
  let Z₀ : AdaptiveEnvironment n In Out AdvQ AdvR :=
    fun κ' _ => if κ' = κ then Z κ z else pure false
  have hZ₀ : Z₀.PolyBounded pZ := polyBounded_singleKappa_adaptiveEnv hqZ hZ
  change adaptiveAdvantage mode P Q A S Z κ z ≤ ε pA pZ κ
  simpa only [adaptiveAdvantage, adaptiveExec, Z₀, ↓reduceIte] using hadv Z₀ pZ hZ₀ κ z

/-! ### Concrete single-session adaptive composition -/

/-- Concrete single-session adaptive dummy composition from polynomial-schedule
`AdaptiveEmulatesDummyWithin` (without assuming `CorruptSync`). -/
theorem AdaptiveEmulatesDummyWithin.composeConcrete {mode : CorruptionMode}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    {pρ pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pρ) (h : AdaptiveEmulatesDummyWithin mode π φ pD ε)
    {qZ : ℕ → ℕ} (pZ : Polynomial ℕ) (hqZ : ∀ κ, qZ κ ≤ pZ.eval κ) :
    AdaptiveEmulatesDummyConcrete mode (composeAdaptive ρ π) (composeAdaptive ρ φ)
      (fun κ => (pD + 1).eval κ) qZ (fun κ => ε (absorbAdaptiveCheckPoly pZ pρ) κ) :=
  (h.compose hρ_view hπ_view hφ_view hρ).toConcrete pZ hqZ

/-- Concrete single-session adaptive composition for general adversaries from
`AdaptiveEmulatesWithin` (without assuming `CorruptSync`). -/
theorem AdaptiveEmulatesWithin.composeConcrete {mode : CorruptionMode}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    {pρ g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pρ) (h : AdaptiveEmulatesWithin mode π φ g ε)
    {qA qZ : ℕ → ℕ} (pA pZ : Polynomial ℕ)
    (hqA : ∀ κ, qA κ ≤ pA.eval κ) (hqZ : ∀ κ, qZ κ ≤ pZ.eval κ) :
    AdaptiveEmulatesConcrete mode (composeAdaptive ρ π) (composeAdaptive ρ φ)
      qA
      (fun κ =>
        (Polynomial.X * (g.comp (Polynomial.X + 1) + 1 + 1) +
          (g.comp (Polynomial.X + 1) + 1)).eval (κ + pA.eval κ))
      qZ (fun κ => ε 1 (absorbAdaptiveCheckPoly (absorbPoly pZ pA) pρ) κ) :=
  (h.compose hρ_view hπ_view hφ_view hρ).toConcrete pA pZ hqA hqZ

/-- Transitive hybrid replacement for `AdaptiveRealizesConcrete` without `CorruptSync`. -/
theorem AdaptiveRealizesConcrete.compose_trans {mode : CorruptionMode}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {G : IdealFunctionality n In Out GQ GR}
    {revealF : (κ : ℕ) → F.State → Fin n → View₂}
    {revealG : (κ : ℕ) → G.State → Fin n → View₃}
    {pρ pD : Polynomial ℕ} {ε₁ : Polynomial ℕ → ℕ → ℝ≥0}
    {qA qS' qZ : ℕ → ℕ} {ε₂ : ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pρ)
    (hπ : AdaptiveEmulatesDummyWithin mode π (F.toAdaptive revealF) pD ε₁)
    (hρG : AdaptiveRealizesConcrete mode (composeAdaptive ρ (F.toAdaptive revealF)) G revealG
      (compConcreteBudget qA (fun κ => (pD + 1).eval κ)) qS' qZ ε₂)
    (pZ : Polynomial ℕ) (hqZ : ∀ κ, absorbConcreteBound qZ qA κ ≤ pZ.eval κ) :
    AdaptiveRealizesConcrete mode (composeAdaptive ρ π) G revealG qA qS' qZ
      (fun κ => ε₁ (absorbAdaptiveCheckPoly pZ pρ) κ + ε₂ κ) := by
  have hcomp :
      AdaptiveEmulatesDummyConcrete mode (composeAdaptive ρ π)
        (composeAdaptive ρ (F.toAdaptive revealF))
        (fun κ => (pD + 1).eval κ) (absorbConcreteBound qZ qA)
        (fun κ => ε₁ (absorbAdaptiveCheckPoly pZ pρ) κ) :=
    hπ.composeConcrete hρ_view hπ_view (.of_erasing rfl) hρ pZ hqZ
  exact (hcomp.emulatesConcrete.mono (fun _ => le_rfl) fun _ => le_rfl).trans hρG

/-- Wait-free composition specialization for erasing-memory protocols (`ViewStableOnCorrupt` holds
automatically). -/
theorem AdaptiveEmulatesDummyWithin.compose_erasing_concrete {mode : CorruptionMode}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    {pρ pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (hρ_mem : ρ.memory = .erasing) (hπ_mem : π.memory = .erasing) (hφ_mem : φ.memory = .erasing)
    (hρ : ρ.PolyBounded pρ) (h : AdaptiveEmulatesDummyWithin mode π φ pD ε)
    {qZ : ℕ → ℕ} (pZ : Polynomial ℕ) (hqZ : ∀ κ, qZ κ ≤ pZ.eval κ) :
    AdaptiveEmulatesDummyConcrete mode (composeAdaptive ρ π) (composeAdaptive ρ φ)
      (fun κ => (pD + 1).eval κ) qZ (fun κ => ε (absorbAdaptiveCheckPoly pZ pρ) κ) :=
  h.composeConcrete (.of_erasing hρ_mem) (.of_erasing hπ_mem) (.of_erasing hφ_mem) hρ pZ hqZ

/-- Uniform `Game.IndistinguishableWithin` dummy-adversary bounds over polynomial budgets imply
`AdaptiveEmulatesDummyWithin`. -/
theorem adaptiveEmulatesDummyWithin_of_concrete {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : ∀ C₀ : ℕ → Finset (Fin n),
      ∃ S_D : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂
          (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁),
        S_D.PolyBounded pD ∧
          ∀ pZ : Polynomial ℕ,
            Game.IndistinguishableWithin
              (adaptiveWorld mode P (adaptiveDummyAdversary C₀ NetQ₁ NetR₁))
              (adaptiveWorld mode Q S_D)
              (AdaptiveEnvWithin fun κ => pZ.eval κ) (fun κ _ => ε pZ κ)) :
    AdaptiveEmulatesDummyWithin mode P Q pD ε := by
  intro C₀
  obtain ⟨S_D, hSD, hadv⟩ := h C₀
  exact ⟨S_D, hSD, fun Z pZ hZ κ z => by
    change Game.advantage ((adaptiveExec mode P (adaptiveDummyAdversary C₀ NetQ₁ NetR₁) Z κ z).eval)
      ((adaptiveExec mode Q S_D Z κ z).eval) ≤ ε pZ κ
    exact hadv pZ κ () (Z, z) (hZ κ z)⟩

/-- Uniform `Game.IndistinguishableWithin` dummy-adversary concrete bounds with
polynomially bounded simulator budget and negligible error per polynomial budget imply asymptotic
`AdaptiveEmulates`. -/
theorem AdaptiveEmulates.of_concrete {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    (h : ∀ C₀ : ℕ → Finset (Fin n),
      ∃ (S_D : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂
          (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁)) (qD : ℕ → ℕ),
        (∀ κ, (S_D.machine κ).IsBounded (qD κ)) ∧ PolynomiallyBounded qD ∧
          ∀ pZ : Polynomial ℕ, ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
            Game.IndistinguishableWithin
              (adaptiveWorld mode P (adaptiveDummyAdversary C₀ NetQ₁ NetR₁))
              (adaptiveWorld mode Q S_D)
              (AdaptiveEnvWithin fun κ => pZ.eval κ) (fun κ _ => ε κ)) :
    AdaptiveEmulates mode P Q := by
  rw [adaptiveEmulates_iff_adaptiveEmulatesDummy]
  intro C₀
  obtain ⟨S_D, qD, hSD, hpoly, hadv⟩ := h C₀
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp hpoly
  let pD : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  have hpD : S_D.PolyBounded pD := fun κ => (hSD κ).mono (by
    simpa [pD, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C] using hle κ)
  refine ⟨S_D, pD, hpD, fun pZ => ?_⟩
  obtain ⟨ε, hneg, hbound⟩ := hadv pZ
  exact ⟨ε, hneg, fun Z hZ κ z => hbound κ () (Z, z) (hZ κ z)⟩

end Cslib.Crypto.Protocols.UC

end
