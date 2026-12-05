/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSession
public import CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete

import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Concrete `Game.IndistinguishableWithin` dynamic multi-session UC composition

This module states and proves concrete `Cslib.Crypto.Game.IndistinguishableWithin` bounds for
dynamic first-touch multi-session universal composition (`UC.composeDyn`) over arbitrary
`[DecidableEq SID]` (`CslibFrontier/Crypto/Protocols/UC/DynamicMultiSession.lean`).

The headline dummy-adversary composition theorem
`indistinguishableWithin_composeDyn_dummy_of_routerBound` is parameterized directly by an exact
concrete bound `b : ℕ` on queries made by `absorbDynHybrid C ρ Z κ z` to the dynamic session router
(via `SSP.allocMachine` and `SSP.parFinLazy`), yielding the sharp concrete dynamic session-count
error bound `((b + 1 : ℕ) : ℝ≥0) * ε κ b` without pre-declaring a static session count or
requiring `Polynomial` schedules. We also package concrete `(qρ, qπ, qφ, qD, qA, qZ)` transfers for
arbitrary adversaries and compatibility bridges back to `EmulatesDummyWithin`, `EmulatesWithin`,
`Emulates`, and `Realizes`.

## Scope

All theorems live in `cslib-frontier`'s call-bounded, statistical, static-corruption, depth-1
dynamic-SID UC port model (`CslibFrontier/Crypto/Protocols/UC/DynamicMultiSession.lean`). Call
budgets bound oracle calls via `Machine.IsBounded` and `OracleComp.IsQueryBounded`, not
Turing-machine runtime. No existing files in `CslibFrontier/Crypto/Protocols/UC/` are modified.

## Main definitions

* `Cslib.Crypto.Protocols.UC.StaticTest`,
  `Cslib.Crypto.Protocols.UC.staticWorld`,
  `Cslib.Crypto.Protocols.UC.StaticEnvWithin`,
  `Cslib.Crypto.Protocols.UC.StaticDynRouterWithin`: `Game`-valued static execution family and
  concrete environment and dynamic-router query predicates.
* `Cslib.Crypto.Protocols.UC.dynSessionUnitBound`,
  `Cslib.Crypto.Protocols.UC.dynSessionHopBound`,
  `Cslib.Crypto.Protocols.UC.compDynSimConcreteBudget`: explicit concrete call-budget formulas.

## Main results

* `Cslib.Crypto.Protocols.UC.isBounded_dynHybridSim_concrete`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_absorbDynHybrid_concrete`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_dynSessionHopEnv_concrete`: pointwise concrete
  `ℕ → ℕ` call-budget transfers for `dynHybridSim`, `absorbDynHybrid`, and `dynSessionHopEnv`.
* `Cslib.Crypto.Protocols.UC.indistinguishableWithin_composeDyn_dummy_of_routerBound`: sharp
  `(b + 1) * ε` dynamic multi-session concrete composition indexed by exact router query count `b`.
* `Cslib.Crypto.Protocols.UC.indistinguishableWithin_composeDyn_dummy`,
  `Cslib.Crypto.Protocols.UC.indistinguishableWithin_composeDyn`: concrete dummy and
  general-adversary dynamic multi-session composition along `ℕ → ℕ` schedules.
* `Cslib.Crypto.Protocols.UC.emulatesDummyWithin_composeDyn_of_concrete`,
  `Cslib.Crypto.Protocols.UC.emulates_composeDyn_of_concrete`,
  `Cslib.Crypto.Protocols.UC.realizes_composeDyn_of_concrete`: bridges back to
  `DynamicMultiSession.lean` polynomial and asymptotic composition.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 6.1 (Theorem 22 and
  Corollaries 23–24; ePrint 2000/067 of Feb 11, 2020, pp. 61–62).
* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: `SSP.parFin`, `SSP.advantage_parFin_le_sum`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR BackQ BackR : Type}
  {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}

/-! ### Static execution experiments and dynamic-router query predicates -/

/-- A concrete static UC distinguisher: a static corruption set `C`, an environment `Z`, and an
auxiliary input word `z : List Bool`. -/
abbrev StaticTest (n : ℕ) (In Out AdvQ AdvR : Type) : Type :=
  Finset (Fin n) × Environment n In Out AdvQ AdvR × List Bool

/-- The `Game` experiment induced by running static protocol `π` and adversary `A` against test
`(C, Z, z)` at security parameter `κ`. -/
@[expose] noncomputable def staticWorld (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) :
    StaticTest n In Out AdvQ AdvR → ℕ → Game :=
  fun (C, Z, z) κ => (exec π A C Z κ z).eval

/-- At security parameter `κ`, test `(C, Z, z)` issues at most `qZ κ` calls in total. -/
@[expose] def StaticEnvWithin (qZ : ℕ → ℕ) :
    ℕ → Unit → StaticTest n In Out AdvQ AdvR → Prop :=
  fun κ _ (_, Z, z) => OracleComp.IsQueryBounded (Z κ z) (qZ κ)

/-- Dynamic router query predicate: at security parameter `κ`, the absorbed dynamic-SID environment
`absorbDynHybrid C ρ Z κ z` makes at most `b` queries to `SSP.dynSessionSpec`. -/
@[expose] def StaticDynRouterWithin {SID : Type}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut) :
    ℕ → ℕ → StaticTest n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)) → Prop :=
  fun κ b (C, Z, z) => OracleComp.IsQueryBounded (absorbDynHybrid C ρ Z κ z) b

/-! ### Concrete call-budget transfers -/

/-- Per-activation call budget dominating both `corruptRouter C (π κ C)` and
`execMachine φ S κ C`. -/
@[expose] def dynSessionUnitBound (qπ qφ qD : ℕ) : ℕ :=
  qπ + ((qD + 1) * (qφ + 1) + qφ)

/-- Query budget of each single-hop distinguisher `dynSessionHopEnv` when `absorbDynHybrid` makes
at most `b` calls to the dynamic session router. -/
@[expose] def dynSessionHopBound (b qπ qφ qD : ℕ) : ℕ :=
  (b + 1) * dynSessionUnitBound qπ qφ qD + 1 + b * ((b + 1) * dynSessionUnitBound qπ qφ qD + 2)

/-- Per-activation simulator budget of `compSim (dynHybridSim S_D) A`:
`qA κ * (2 * qD κ + 2) + (2 * qD κ + 1)`. -/
@[expose] def compDynSimConcreteBudget (qA qD : ℕ → ℕ) : ℕ → ℕ :=
  fun κ => qA κ * (2 * qD κ + 2) + (2 * qD κ + 1)

/-- Pointwise concrete call-budget transfer for `dynHybridSim S` along any `qS : ℕ → ℕ`. -/
theorem isBounded_dynHybridSim_concrete {SID : Type} [DecidableEq SID]
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {qS : ℕ → ℕ} (hS : ∀ κ C, (S κ C).IsBounded (qS κ)) :
    ∀ κ C,
      ((dynHybridSim (SID := SID) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S) κ
        C).IsBounded (2 * qS κ + 1) := by
  intro κ C
  let S₀ : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) := fun _ => S κ
  have hS₀ : S₀.PolyBounded (Polynomial.C (qS κ)) := fun _ C' => by
    simpa [S₀] using hS κ C'
  simpa [dynHybridSim, S₀] using dynHybridSim_polyBounded (SID := SID) (In := In) (Out := Out)
    (NetQ := NetQ) (NetR := NetR) hS₀ κ C

/-- Pointwise concrete query-budget transfer for `absorbDynHybrid C ρ Z κ z`. -/
theorem isQueryBounded_absorbDynHybrid_concrete {SID : Type}
    (C : Finset (Fin n))
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))}
    {qρ qZ : ℕ → ℕ} {κ : ℕ} {z : List Bool}
    (hρ : (ρ κ C).IsBounded (qρ κ)) (hZ : OracleComp.IsQueryBounded (Z κ z) (qZ κ)) :
    OracleComp.IsQueryBounded (absorbDynHybrid C ρ Z κ z) (absorbConcreteBound qZ qρ κ) := by
  have hM : (routeCorrupt C
      (dynHybridWrap (NQ := RoutedNetQ n SubIn NQ₁) (NR := RoutedNetR SubOut NR₁)
        (ρ κ C))).IsBounded (qρ κ + 1) :=
    isBounded_routeCorrupt C (isBounded_dynHybridWrap hρ)
  exact (Machine.isQueryBounded_link hM hZ).mono (by dsimp only [absorbConcreteBound]; rfl)

/-- Pointwise concrete query-budget transfer for each single-hop distinguisher
`dynSessionHopEnv` under an exact dynamic router query bound `b`. -/
theorem isQueryBounded_dynSessionHopEnv_concrete {SID : Type} [DecidableEq SID]
    (C : Finset (Fin n))
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))}
    {qπ qφ qD : ℕ} {κ : ℕ} {z : List Bool} {b : ℕ}
    (hπ : (π κ C).IsBounded qπ) (hφ : (φ κ C).IsBounded qφ) (hS : (S κ C).IsBounded qD)
    (hb : OracleComp.IsQueryBounded (absorbDynHybrid C ρ Z κ z) b)
    (j₀ : Fin (b + 1)) :
    ∀ κ' z', OracleComp.IsQueryBounded (dynSessionHopEnv C ρ π φ S Z κ z b j₀ κ' z')
      (dynSessionHopBound b qπ qφ qD) := by
  intro κ' z'
  dsimp only [dynSessionHopEnv]
  by_cases hcond : κ' = κ ∧ z' = z
  · rcases hcond with ⟨rfl, rfl⟩
    simp only [↓reduceIte, and_self]
    have hreal : ∀ _ : Fin (b + 1),
        (corruptRouter C (π κ' C)).IsBounded (dynSessionUnitBound qπ qφ qD) := fun _ =>
      (isBounded_routeCorrupt C hπ).mono (by dsimp [dynSessionUnitBound]; omega)
    have hideal : ∀ _ : Fin (b + 1),
        (execMachine φ S κ' C).IsBounded (dynSessionUnitBound qπ qφ qD) := fun _ => by
      have hcomp := (Machine.isBounded_liftRight (partySpec n SubIn SubOut) hS).comp
        (isBounded_routeCorrupt C hφ)
      exact hcomp.mono (by dsimp [dynSessionUnitBound]; omega)
    have habs :
        OracleComp.IsQueryBounded ((SSP.allocMachine SID b _).link (absorbDynHybrid C ρ Z κ' z'))
          b :=
      SSP.isQueryBounded_link_allocMachine b _ hb
    exact (SSP.isQueryBounded_hybridDistinguisher
      (fun _ : Fin (b + 1) => corruptRouter C (π κ' C))
      (fun _ : Fin (b + 1) => execMachine φ S κ' C)
      j₀ hreal hideal habs)
  · simp only [hcond, ↓reduceIte]
    exact OracleComp.IsCostBounded.pure false _

/-! ### Concrete dynamic multi-session composition via `Game.IndistinguishableWithin` -/

/-- **Sharp router-query-bounded concrete dynamic multi-session composition:** for any `[DecidableEq
SID]` and any exact concrete router query bound `b : ℕ` (no pre-declared static session count or
`Polynomial` schedules needed), if single-session `(π, φ, S)` is concretely indistinguishable
within `(κ, dynSessionHopBound b (qπ κ) (qφ κ) (qD κ))` up to `ε κ b`, then `(composeDyn ρ π,
composeDyn ρ φ, dynHybridSim S)` is concretely `Game.IndistinguishableWithin` under
`StaticDynRouterWithin ρ` at error `((b + 1 : ℕ) : ℝ≥0) * ε κ b`. -/
theorem indistinguishableWithin_composeDyn_dummy_of_routerBound
    {SID : Type} [DecidableEq SID]
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {qπ qφ qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hπ : ∀ κ C, (π κ C).IsBounded (qπ κ))
    (hφ : ∀ κ C, (φ κ C).IsBounded (qφ κ))
    (hS : ∀ κ C, (S κ C).IsBounded (qD κ))
    (h : ∀ b : ℕ,
      Game.IndistinguishableWithin (staticWorld π (dummyAdversary n _ _)) (staticWorld φ S)
        (StaticEnvWithin fun κ => dynSessionHopBound b (qπ κ) (qφ κ) (qD κ))
        (fun κ _ => ε κ b)) :
    Game.IndistinguishableWithin
      (staticWorld (composeDyn ρ π) (dummyAdversary n _ _))
      (staticWorld (composeDyn ρ φ) (dynHybridSim S))
      (StaticDynRouterWithin ρ)
      (fun κ b => ((b + 1 : ℕ) : ℝ≥0) * ε κ b) := by
  intro κ b ⟨C, Z, z⟩ hb
  refine (advantage_composeDyn_le_sum ρ π φ S C Z κ z hb).trans ?_
  calc ∑ j : Fin (b + 1),
        advantage π φ (dummyAdversary n _ _) S C
          (dynSessionHopEnv C ρ π φ S Z κ z b j) κ z
      ≤ ∑ _j : Fin (b + 1), ε κ b :=
        Finset.sum_le_sum fun j _ =>
          h b κ () (C, dynSessionHopEnv C ρ π φ S Z κ z b j, z)
            (isQueryBounded_dynSessionHopEnv_concrete C (hπ κ C) (hφ κ C) (hS κ C) hb j κ z)
    _ = ((b + 1 : ℕ) : ℝ≥0) * ε κ b := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- **Concrete dummy dynamic multi-session composition** along arbitrary concrete `ℕ → ℕ` schedules
`qρ`, `qπ`, `qφ`, `qD`, `qZ` (no `Polynomial` required). -/
theorem indistinguishableWithin_composeDyn_dummy
    {SID : Type} [DecidableEq SID]
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {qρ qπ qφ qD qZ : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hπ : ∀ κ C, (π κ C).IsBounded (qπ κ))
    (hφ : ∀ κ C, (φ κ C).IsBounded (qφ κ))
    (hS : ∀ κ C, (S κ C).IsBounded (qD κ))
    (h : Game.IndistinguishableWithin
      (staticWorld π (dummyAdversary n _ _)) (staticWorld φ S)
      (StaticEnvWithin fun κ =>
        dynSessionHopBound (absorbConcreteBound qZ qρ κ) (qπ κ) (qφ κ) (qD κ))
      (fun κ _ => ε κ)) :
    Game.IndistinguishableWithin
      (staticWorld (composeDyn ρ π) (dummyAdversary n _ _))
      (staticWorld (composeDyn ρ φ) (dynHybridSim S))
      (StaticEnvWithin qZ)
      (fun κ _ => ((absorbConcreteBound qZ qρ κ + 1 : ℕ) : ℝ≥0) * ε κ) := by
  intro κ _ ⟨C, Z, z⟩ hZ
  let b := absorbConcreteBound qZ qρ κ
  have hb : OracleComp.IsQueryBounded (absorbDynHybrid C ρ Z κ z) b :=
    isQueryBounded_absorbDynHybrid_concrete C (hρ κ C) hZ
  refine (advantage_composeDyn_le_sum ρ π φ S C Z κ z hb).trans ?_
  calc ∑ j : Fin (b + 1),
        advantage π φ (dummyAdversary n _ _) S C
          (dynSessionHopEnv C ρ π φ S Z κ z b j) κ z
      ≤ ∑ _j : Fin (b + 1), ε κ :=
        Finset.sum_le_sum fun j _ =>
          h κ () (C, dynSessionHopEnv C ρ π φ S Z κ z b j, z)
            (isQueryBounded_dynSessionHopEnv_concrete C (hπ κ C) (hφ κ C) (hS κ C) hb j κ z)
    _ = ((b + 1 : ℕ) : ℝ≥0) * ε κ := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- **Concrete general-adversary dynamic multi-session composition** along arbitrary `ℕ → ℕ`
schedules `qρ`, `qπ`, `qφ`, `qD`, `qA`, `qZ` (no `Polynomial` required). -/
theorem indistinguishableWithin_composeDyn
    {SID : Type} [DecidableEq SID]
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (A : ExecAdversary n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)) (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR)
    {qρ qπ qφ qD qA qZ : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hπ : ∀ κ C, (π κ C).IsBounded (qπ κ))
    (hφ : ∀ κ C, (φ κ C).IsBounded (qφ κ))
    (hS : ∀ κ C, (S κ C).IsBounded (qD κ))
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (h : Game.IndistinguishableWithin
      (staticWorld π (dummyAdversary n _ _)) (staticWorld φ S)
      (StaticEnvWithin fun κ =>
        dynSessionHopBound (absorbConcreteBound (absorbConcreteBound qZ qA) qρ κ)
          (qπ κ) (qφ κ) (qD κ))
      (fun κ _ => ε κ)) :
    Game.IndistinguishableWithin
      (staticWorld (composeDyn ρ π) A)
      (staticWorld (composeDyn ρ φ) (compSim (dynHybridSim S) A))
      (StaticEnvWithin qZ)
      (fun κ _ =>
        ((absorbConcreteBound (absorbConcreteBound qZ qA) qρ κ + 1 : ℕ) : ℝ≥0) * ε κ) := by
  have hdummy := indistinguishableWithin_composeDyn_dummy (ρ := ρ) hρ hπ hφ hS h
  intro κ _ ⟨C, Z, z⟩ hZ
  change advantage (composeDyn ρ π) (composeDyn ρ φ) A (compSim (dynHybridSim S) A) C Z κ z ≤ _
  rw [advantage_compSim]
  refine hdummy κ () (C, absorbAdversary C A Z, z) ?_
  have hlink := Machine.isQueryBounded_link
    (Machine.isBounded_liftRight (partySpec n In Out) (hA κ C)) hZ
  exact hlink.mono (by dsimp only [absorbConcreteBound]; rfl)

/-! ### Compatibility bridges back to `DynamicMultiSession.lean` -/

/-- Bridge from concrete `Game.IndistinguishableWithin` dynamic composition to
`EmulatesDummyWithin (composeDyn ρ π) (composeDyn ρ φ)`. -/
theorem emulatesDummyWithin_composeDyn_of_concrete
    {SID : Type} [DecidableEq SID]
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pπ pφ pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hφ : φ.PolyBounded pφ)
    (h : ∃ S_D : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
        (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂),
      S_D.PolyBounded pD ∧
        ∀ pZ : Polynomial ℕ,
          Game.IndistinguishableWithin (staticWorld π (dummyAdversary n _ _)) (staticWorld φ S_D)
            (StaticEnvWithin fun κ => pZ.eval κ) (fun κ _ => ε pZ κ)) :
    EmulatesDummyWithin (composeDyn ρ π) (composeDyn ρ φ) (2 * pD + 1)
      (fun pZ κ => ((absorbPoly pZ pρ).eval κ + 1) •
        ε (dynSessionHopPoly pZ pρ pπ pφ pD) κ) := by
  obtain ⟨S_D, hSD, hadv⟩ := h
  exact EmulatesDummyWithin.composeDyn hρ hπ hφ
    ⟨S_D, hSD, fun C Z pZ hZ κ z => hadv pZ κ () (C, Z, z) (hZ κ z)⟩

/-- Bridge from concrete `Game.IndistinguishableWithin` single-session bounds to asymptotic
`Emulates (composeDyn ρ π) (composeDyn ρ φ)`. -/
theorem emulates_composeDyn_of_concrete
    {SID : Type} [DecidableEq SID]
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pπ pφ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hφ : φ.PolyBounded pφ)
    (h : ∃ (S_D : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
        (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)) (qD : ℕ → ℕ),
      (∀ κ C, (S_D κ C).IsBounded (qD κ)) ∧ PolynomiallyBounded qD ∧
        ∀ pZ : Polynomial ℕ, ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
          Game.IndistinguishableWithin (staticWorld π (dummyAdversary n _ _)) (staticWorld φ S_D)
            (StaticEnvWithin fun κ => pZ.eval κ) (fun κ _ => ε κ)) :
    Emulates (composeDyn ρ π) (composeDyn ρ φ) := by
  obtain ⟨S_D, qD, hSD, hpoly, hadv⟩ := h
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp hpoly
  let pD : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  have hpD : S_D.PolyBounded pD := fun κ C => (hSD κ C).mono (by
    simpa [pD, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C] using hle κ)
  refine Emulates.composeDyn hρ hπ hφ ((emulates_iff_emulatesDummy π φ).mpr ?_)
  refine ⟨S_D, pD, hpD, fun pZ => ?_⟩
  obtain ⟨ε, hneg, hbound⟩ := hadv pZ
  exact ⟨ε, hneg, fun C Z hZ κ z => hbound κ () (C, Z, z) (hZ κ z)⟩

/-- Bridge from concrete `Game.IndistinguishableWithin` realization of `F` to asymptotic
`Realizes (composeDyn ρ π) G`. -/
theorem realizes_composeDyn_of_concrete
    {SID : Type} [DecidableEq SID]
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {G : IdealFunctionality n In Out NQ₂ NR₂}
    {pρ pπ pF : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hF : F.toProtocol.PolyBounded pF)
    (h : ∃ (S_D : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
        (RoutedNetQ n SubIn BackQ) (RoutedNetR SubOut BackR)) (qD : ℕ → ℕ),
      (∀ κ C, (S_D κ C).IsBounded (qD κ)) ∧ PolynomiallyBounded qD ∧
        ∀ pZ : Polynomial ℕ, ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
          Game.IndistinguishableWithin (staticWorld π (dummyAdversary n _ _))
            (staticWorld F.toProtocol S_D) (StaticEnvWithin fun κ => pZ.eval κ) (fun κ _ => ε κ))
    (hρG : Realizes (composeDyn ρ F.toProtocol) G) :
    Realizes (composeDyn ρ π) G :=
  (emulates_composeDyn_of_concrete hρ hπ hF h).trans hρG

end Cslib.Crypto.Protocols.UC

end
