/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.MultiSession
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-!
# Concrete `Game.IndistinguishableWithin` multi-session UC composition and sharpness

Original library infrastructure (no cited theorem) lifting fixed-arity heterogeneous and
homogeneous multi-session UC hybrid composition (`CslibFrontier.Crypto.Protocols.UC.HetMultiSession`
and `CslibFrontier.Crypto.Protocols.UC.MultiSession`) to explicit resource-indexed
`Game.IndistinguishableWithin` bounds under `ucWithinCalls`, bidirectional bridges back to
`UC.EmulatesWithin` / `UC.Emulates`, and an exact multi-session factor sharpness construction:

1. **Concrete call-budget formulas (`ucMultiSimBound`, `ucSessionUnitBound`,
   `ucSessionHopBound`):** exact non-polynomial call budgets matching `multiHybridSim_polyBounded`,
   `hetMultiHybridSim_polyBounded`, `sessionUnitPoly`, and `sessionHopPoly`.
2. **Concrete fixed-arity composition (`composeHetFamily_*`, `composeFamily_*`,
   `composeMulti_*`):** heterogeneous and homogeneous `Fin m` composition over arbitrary `ℕ → ℕ`
   call schedules `qρ`, `qπ`, `qφ`, `qD`, `qA` for both dummy-adversary realizations and compiled
   `compSim` general adversaries.
3. **Bridges to `UC.EmulatesWithin` / `UC.Emulates` (`emulatesDummyWithin_to_game`,
   `composeHetFamily_concrete_to_emulatesWithin`, `composeHetFamily_concrete_to_emulates`,
   `composeMulti_concrete_to_emulatesWithin`, `composeMulti_concrete_to_emulates`):** equivalence
   with polynomial multi-session UC emulation.
4. **Sharpness of the `m * ε` hybrid factor (`bernInitProto`, `falseInitProto`, `orMultiHybrid`,
   `orMultiEnv`, `advantage_composeMulti_bernInit_eq`, `not_composeMulti_factor_lt`):** `m`
   independent sessions of a `1`-party protocol sampling a `1 / 2 ^ L` trigger coin in `init` are
   `1 / 2 ^ L`-indistinguishable in one session, yet any honest `orMultiHybrid m` polling all `m`
   sessions exhibits distinguishing advantage `1 - (1 - 1 / 2 ^ L) ^ m` against every (even
   unbounded) simulator `S`, refuting every factor `c < m` in place of `m`.

## Model and scope

All composition theorems operate in `cslib-frontier`'s **statistical, unbounded-local-computation,
call-bounded, static-corruption, fixed-`n`-party, fixed-`Fin m`-session, pull-only UC port model**
(#6043, #11047, #4088; fixed-arity companion to dynamic-SID composition, not Canetti's PPT or
recursive-ITI Theorem 22). Both `ucWithinCalls` (`OracleComp.IsQueryBounded`) and
`Machine.IsBounded` charge `1` per **external oracle query and private random sample** on every
execution path.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ucMultiSimBound`,
  `Cslib.Crypto.Protocols.UC.ucSessionUnitBound`,
  `Cslib.Crypto.Protocols.UC.ucSessionHopBound`: concrete multi-session simulator, per-session,
  and single-hop environment call-budget formulas.
* `Cslib.Crypto.Protocols.UC.bernInitProto`, `Cslib.Crypto.Protocols.UC.falseInitProto`,
  `Cslib.Crypto.Protocols.UC.orMultiHybrid`, `Cslib.Crypto.Protocols.UC.orMultiEnv`: concrete
  `m`-session sharpness protocols, caller hybrid, and `1`-query environment.

## Main results

* `Cslib.Crypto.Protocols.UC.composeHetFamily_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.composeHetFamily_indistinguishableWithin`: concrete heterogeneous
  multi-session UC composition under `ucWithinCalls`.
* `Cslib.Crypto.Protocols.UC.composeFamily_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.composeFamily_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.composeMulti_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.composeMulti_indistinguishableWithin`: concrete homogeneous-interface
  and identical-session UC composition under `ucWithinCalls`.
* `Cslib.Crypto.Protocols.UC.emulatesDummyWithin_to_game`,
  `Cslib.Crypto.Protocols.UC.composeHetFamily_concrete_to_emulatesWithin`,
  `Cslib.Crypto.Protocols.UC.composeHetFamily_concrete_to_emulates`,
  `Cslib.Crypto.Protocols.UC.composeMulti_concrete_to_emulatesWithin`,
  `Cslib.Crypto.Protocols.UC.composeMulti_concrete_to_emulates`: bridges with
  `EmulatesDummyWithin`, `EmulatesWithin`, and `Emulates`.
* `Cslib.Crypto.Protocols.UC.bernInitProto_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.advantage_composeMulti_bernInit_eq`,
  `Cslib.Crypto.Protocols.UC.not_composeMulti_factor_lt`: single-session upper bound, exact
  `1 - (1 - 1 / 2 ^ L) ^ m` multi-session lower bound against arbitrary simulators, and proof that
  no factor `c < m` holds in general.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020,
  Section 6.1–6.3 (Theorem 22, Corollaries 23–24, heterogeneous families).
* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: `SSP.parFin`, `SSP.parFinDep`, and telescoping
  hybrid advantage bounds.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Concrete multi-session call budgets -/

/-- Concrete call-budget bound `m * qD + 1` for `hetMultiHybridSim` and `multiHybridSim`,
matching `(Polynomial.C m * pD + 1).eval κ`. -/
@[expose] def ucMultiSimBound (m qD : ℕ) : ℕ :=
  m * qD + 1

/-- Concrete per-session call budget `qπ + ((qD + 1) * (qφ + 1) + qφ)` dominating both a real
session (`qπ`) and a simulated ideal session (`(qD + 1) * (qφ + 1) + qφ`), matching
`sessionUnitPoly`. -/
@[expose] def ucSessionUnitBound (qπ qφ qD : ℕ) : ℕ :=
  qπ + ((qD + 1) * (qφ + 1) + qφ)

/-- Concrete call budget for single-hop multi-session distinguishers (`hetSessionHopEnv`),
matching `(sessionHopPoly m pZ pρ pπ pφ pD).eval κ`. -/
@[expose] def ucSessionHopBound (m qZ qρ qπ qφ qD : ℕ) : ℕ :=
  ucAbsorbBound (ucAbsorbBound qZ qρ) (m * ucSessionUnitBound qπ qφ qD)

/-! ### 2. Concrete multi-session UC composition (`Game.IndistinguishableWithin`) -/

private theorem pkgComposeHetFamily_dummy_indistinguishableWithin {m n : ℕ}
    {In Out NetQ NetR : Type} {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    {OuterR₁ OuterR₂ : Type}
    (P₁ : MultiReplyPkg m SubOut NR₁ OuterR₁) (P₂ : MultiReplyPkg m SubOut NR₂ OuterR₂)
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))}
    {qρ qπ qφ qD : ℕ → ℕ} {ε : Fin m → ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hπ : ∀ j κ C, (π j κ C).IsBounded (qπ κ))
    (hφ : ∀ j κ C, (φ j κ C).IsBounded (qφ κ))
    (hS : ∀ j κ C, (S j κ C).IsBounded (qD κ))
    (h : ∀ j, Game.IndistinguishableWithin (ucDummyGame (π j)) (ucGame (φ j) (S j))
      ucWithinCalls (ε j)) :
    (∀ κ C, ((pkgMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        P₁ P₂ S) κ C).IsBounded (ucMultiSimBound m (qD κ))) ∧
      Game.IndistinguishableWithin
        (ucDummyGame (pkgComposeHetFamily P₁ ρ π))
        (ucGame (pkgComposeHetFamily P₂ ρ φ) (pkgMultiHybridSim P₁ P₂ S))
        ucWithinCalls
        (fun κ qZ => ∑ j : Fin m, ε j κ (ucSessionHopBound m qZ (qρ κ) (qπ κ) (qφ κ) (qD κ))) :=
  ⟨fun κ C => pkgMultiHybridSim_isBounded_at P₁ P₂ (fun j => hS j κ C), fun κ qZ test hZ =>
    (advantage_pkgComposeHetFamily_le_sum P₁ P₂ ρ π φ S test.corrupted test.env κ test.aux).trans
      (Finset.sum_le_sum fun j _ =>
        h j κ (ucSessionHopBound m qZ (qρ κ) (qπ κ) (qφ κ) (qD κ))
          ⟨test.corrupted, pkgSessionHopEnv P₁ test.corrupted ρ π φ S test.env j, test.aux⟩
          (by
            simpa only [ucWithinCalls, ucSessionHopBound, ucSessionUnitBound, ucAbsorbBound] using
              pkgSessionHopEnv_isQueryBounded_at P₁ test.corrupted (hρ κ test.corrupted)
                (fun i => hπ i κ test.corrupted) (fun i => hφ i κ test.corrupted)
                (fun i => hS i κ test.corrupted) hZ j))⟩

/-- **Concrete heterogeneous multi-session dummy-adversary composition**: in the statistical,
call-bounded, fixed-`n`-party, fixed-`Fin m`-session, static-corruption, pull-only UC model
(#6043, #11047, #4088), replacing each session protocol `π j` with `φ j` (per-session real/ideal
and simulator call budgets `qπ`, `qφ`, `qD : ℕ → ℕ`) inside `composeHetFamily ρ` yields simulator
`hetMultiHybridSim S` of budget `ucMultiSimBound m (qD κ)` and error
`∑ j : Fin m, ε j κ (ucSessionHopBound m qZ (qρ κ) (qπ κ) (qφ κ) (qD κ))`. -/
theorem composeHetFamily_dummy_indistinguishableWithin {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))}
    {qρ qπ qφ qD : ℕ → ℕ} {ε : Fin m → ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hπ : ∀ j κ C, (π j κ C).IsBounded (qπ κ))
    (hφ : ∀ j κ C, (φ j κ C).IsBounded (qφ κ))
    (hS : ∀ j κ C, (S j κ C).IsBounded (qD κ))
    (h : ∀ j, Game.IndistinguishableWithin (ucDummyGame (π j)) (ucGame (φ j) (S j))
      ucWithinCalls (ε j)) :
    (∀ κ C, ((hetMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        S) κ C).IsBounded (ucMultiSimBound m (qD κ))) ∧
      Game.IndistinguishableWithin
        (ucDummyGame (composeHetFamily ρ π))
        (ucGame (composeHetFamily ρ φ) (hetMultiHybridSim S))
        ucWithinCalls
        (fun κ qZ => ∑ j : Fin m, ε j κ (ucSessionHopBound m qZ (qρ κ) (qπ κ) (qφ κ) (qD κ))) := by
  simpa only [← hetMultiHybridSim_eq_pkg, composeHetFamily] using
    pkgComposeHetFamily_dummy_indistinguishableWithin
      (hetReplyPkg m SubOut NR₁) (hetReplyPkg m SubOut NR₂) hρ hπ hφ hS h

/-- **Concrete heterogeneous multi-session general-adversary composition**: wraps
`hetMultiHybridSim S` with `compSim _ A` for any adversary `A` of concrete call budget `qA : ℕ → ℕ`,
yielding compiled simulator budget `ucCompSimBound (ucMultiSimBound m (qD κ)) (qA κ)` and error
evaluated at `ucSessionHopBound m (ucAbsorbBound qZ (qA κ)) (qρ κ) (qπ κ) (qφ κ) (qD κ)`. -/
theorem composeHetFamily_indistinguishableWithin {m n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))}
    {qρ qπ qφ qD qA : ℕ → ℕ} {ε : Fin m → ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hπ : ∀ j κ C, (π j κ C).IsBounded (qπ κ))
    (hφ : ∀ j κ C, (φ j κ C).IsBounded (qφ κ))
    (hS : ∀ j κ C, (S j κ C).IsBounded (qD κ))
    (h : ∀ j, Game.IndistinguishableWithin (ucDummyGame (π j)) (ucGame (φ j) (S j))
      ucWithinCalls (ε j))
    (A : ExecAdversary n In Out
      (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ₁ j))
      (NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR₁ j))) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    let S_out := compSim (hetMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      S) A
    (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (ucMultiSimBound m (qD κ)) (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (composeHetFamily ρ π) A)
        (ucGame (composeHetFamily ρ φ) S_out)
        ucWithinCalls
        (fun κ qZ => ∑ j : Fin m,
          ε j κ (ucSessionHopBound m (ucAbsorbBound qZ (qA κ)) (qρ κ) (qπ κ) (qφ κ) (qD κ))) :=
  have ⟨hSD, hInd⟩ := composeHetFamily_dummy_indistinguishableWithin hρ hπ hφ hS h
  compSim_indistinguishableWithin hSD hInd A hA

/-- **Concrete untagged-interface multi-session dummy-adversary composition** (`composeFamily`):
heterogeneous session implementations `(π j, φ j)` behind one shared interface
`(SubIn, SubOut, NQ, NR)`. -/
theorem composeFamily_dummy_indistinguishableWithin {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Fin m → Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Fin m → Protocol n SubIn SubOut NQ₂ NR₂}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
        (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {qρ qπ qφ qD : ℕ → ℕ} {ε : Fin m → ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hπ : ∀ j κ C, (π j κ C).IsBounded (qπ κ))
    (hφ : ∀ j κ C, (φ j κ C).IsBounded (qφ κ))
    (hS : ∀ j κ C, (S j κ C).IsBounded (qD κ))
    (h : ∀ j, Game.IndistinguishableWithin (ucDummyGame (π j)) (ucGame (φ j) (S j))
      ucWithinCalls (ε j)) :
    (∀ κ C, ((multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        S) κ C).IsBounded (ucMultiSimBound m (qD κ))) ∧
      Game.IndistinguishableWithin
        (ucDummyGame (composeFamily ρ π))
        (ucGame (composeFamily ρ φ) (multiHybridSim S))
        ucWithinCalls
        (fun κ qZ => ∑ j : Fin m, ε j κ (ucSessionHopBound m qZ (qρ κ) (qπ κ) (qφ κ) (qD κ))) := by
  have ⟨hSD, hInd⟩ := pkgComposeHetFamily_dummy_indistinguishableWithin
    (multiReplyPkg m SubOut NR₁) (multiReplyPkg m SubOut NR₂) hρ hπ hφ hS h
  rw [← multiHybridSim_eq_pkg] at hSD hInd
  refine ⟨hSD, fun κ qZ test hZ => ?_⟩
  change advantage (composeFamily ρ π) (composeFamily ρ φ) (dummyAdversary n _ _)
      (multiHybridSim S) test.corrupted test.env κ test.aux ≤ _
  rw [advantage_composeFamily_eq_pkgCompose]
  exact hInd κ qZ test hZ

/-- **Concrete untagged-interface multi-session general-adversary composition** (`composeFamily`).
-/
theorem composeFamily_indistinguishableWithin {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Fin m → Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Fin m → Protocol n SubIn SubOut NQ₂ NR₂}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
        (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {qρ qπ qφ qD qA : ℕ → ℕ} {ε : Fin m → ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hπ : ∀ j κ C, (π j κ C).IsBounded (qπ κ))
    (hφ : ∀ j κ C, (φ j κ C).IsBounded (qφ κ))
    (hS : ∀ j κ C, (S j κ C).IsBounded (qD κ))
    (h : ∀ j, Game.IndistinguishableWithin (ucDummyGame (π j)) (ucGame (φ j) (S j))
      ucWithinCalls (ε j))
    (A : ExecAdversary n In Out
      (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    let S_out := compSim (multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S) A
    (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (ucMultiSimBound m (qD κ)) (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (composeFamily ρ π) A)
        (ucGame (composeFamily ρ φ) S_out)
        ucWithinCalls
        (fun κ qZ => ∑ j : Fin m,
          ε j κ (ucSessionHopBound m (ucAbsorbBound qZ (qA κ)) (qρ κ) (qπ κ) (qφ κ) (qD κ))) :=
  have ⟨hSD, hInd⟩ := composeFamily_dummy_indistinguishableWithin hρ hπ hφ hS h
  compSim_indistinguishableWithin hSD hInd A hA

/-- **Concrete homogeneous multi-session dummy-adversary composition** (`composeMulti`):
`m` instances of a single protocol `π` replaced by `φ`, incurring error `m * ε` at the
single-hop call budget `ucSessionHopBound m qZ (qρ κ) (qπ κ) (qφ κ) (qD κ)`. -/
theorem composeMulti_dummy_indistinguishableWithin {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {qρ qπ qφ qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hπ : ∀ κ C, (π κ C).IsBounded (qπ κ))
    (hφ : ∀ κ C, (φ κ C).IsBounded (qφ κ))
    (hS : ∀ κ C, (S κ C).IsBounded (qD κ))
    (h : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S) ucWithinCalls ε) :
    (∀ κ C, ((multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        fun _ : Fin m => S) κ C).IsBounded (ucMultiSimBound m (qD κ))) ∧
      Game.IndistinguishableWithin
        (ucDummyGame (composeMulti ρ π))
        (ucGame (composeMulti ρ φ) (multiHybridSim fun _ => S))
        ucWithinCalls
        (fun κ qZ => (m : ℝ≥0) * ε κ (ucSessionHopBound m qZ (qρ κ) (qπ κ) (qφ κ) (qD κ))) := by
  have ⟨hSD, hInd⟩ := composeFamily_dummy_indistinguishableWithin (ρ := ρ)
    (π := fun _ => π) (φ := fun _ => φ) (S := fun _ => S)
    hρ (fun _ => hπ) (fun _ => hφ) (fun _ => hS) (fun _ => h)
  simpa only [composeMulti, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    And.intro hSD hInd

/-- **Concrete homogeneous multi-session general-adversary composition** (`composeMulti`). -/
theorem composeMulti_indistinguishableWithin {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {qρ qπ qφ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hπ : ∀ κ C, (π κ C).IsBounded (qπ κ))
    (hφ : ∀ κ C, (φ κ C).IsBounded (qφ κ))
    (hS : ∀ κ C, (S κ C).IsBounded (qD κ))
    (h : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S) ucWithinCalls ε)
    (A : ExecAdversary n In Out
      (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    let S_out := compSim (multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      fun _ : Fin m => S) A
    (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (ucMultiSimBound m (qD κ)) (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (composeMulti ρ π) A)
        (ucGame (composeMulti ρ φ) S_out)
        ucWithinCalls
        (fun κ qZ => (m : ℝ≥0) *
          ε κ (ucSessionHopBound m (ucAbsorbBound qZ (qA κ)) (qρ κ) (qπ κ) (qφ κ) (qD κ))) :=
  have ⟨hSD, hInd⟩ := composeMulti_dummy_indistinguishableWithin hρ hπ hφ hS h
  compSim_indistinguishableWithin hSD hInd A hA

/-! ### 3. Bridges to `UC.EmulatesDummyWithin`, `UC.EmulatesWithin`, and `UC.Emulates` -/

/-- Every polynomial `EmulatesDummyWithin` witness yields a concrete `Game.IndistinguishableWithin`
dummy-adversary statement under `ucWithinCalls`. -/
theorem emulatesDummyWithin_to_game {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : Protocol n In Out NetQ₁ NetR₁} {φ : Protocol n In Out NetQ₂ NetR₂}
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : EmulatesDummyWithin π φ pD ε) :
    ∃ S_D : Adversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
        (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂),
      (∀ κ C, (S_D κ C).IsBounded (pD.eval κ)) ∧
        Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls
          (fun κ qZ => ε (Polynomial.C qZ) κ) := by
  obtain ⟨S_D, hSD, hadv⟩ := h
  refine ⟨S_D, hSD, fun κ qZ test hZ => ?_⟩
  let Z_fix : Environment n In Out (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁) :=
    fun _ _ => test.env κ test.aux
  have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hZ
  exact hadv test.corrupted Z_fix (Polynomial.C qZ) hZ_fix κ test.aux

private theorem eval_sessionHopPoly_eq {m : ℕ} (pZ pρ pπ pφ pD : Polynomial ℕ) (κ : ℕ) :
    (sessionHopPoly m pZ pρ pπ pφ pD).eval κ =
      ucSessionHopBound m (pZ.eval κ) (pρ.eval κ) (pπ.eval κ) (pφ.eval κ) (pD.eval κ) := by
  simp only [sessionHopPoly, sessionUnitPoly, ucSessionHopBound, ucSessionUnitBound,
    ucAbsorbBound, eval_absorbPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_one]

/-- Lifting concrete heterogeneous multi-session `Game.IndistinguishableWithin` realizations with
polynomial budgets back to `EmulatesWithin (composeHetFamily ρ π) (composeHetFamily ρ φ)`. -/
theorem composeHetFamily_concrete_to_emulatesWithin {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))}
    {pρ pπ pφ pD : Polynomial ℕ} {ε : Fin m → ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ)
    (hπ : ∀ j, (π j).PolyBounded pπ)
    (hφ : ∀ j, (φ j).PolyBounded pφ)
    (hS : ∀ j, (S j).PolyBounded pD)
    (h : ∀ j, Game.IndistinguishableWithin (ucDummyGame (π j)) (ucGame (φ j) (S j))
      ucWithinCalls (ε j)) :
    EmulatesWithin (composeHetFamily ρ π) (composeHetFamily ρ φ)
      (compSimPoly (Polynomial.C m * pD + 1))
      (fun pA pZ κ => ∑ j : Fin m,
        ε j κ ((sessionHopPoly m (absorbPoly pZ pA) pρ pπ pφ pD).eval κ)) := by
  intro AdvQ AdvR A pA hA
  have hRes := composeHetFamily_indistinguishableWithin hρ hπ hφ hS h A hA
  refine ⟨compSim (hetMultiHybridSim S) A, pA * ((Polynomial.C m * pD + 1) + 1) +
      (Polynomial.C m * pD + 1),
    fun κ C => ?_, simPolyBound_compSim (Polynomial.C m * pD + 1) pA, fun C Z pZ hZ κ z => ?_⟩
  · simpa only [ucCompSimBound, ucMultiSimBound, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_one] using hRes.1 κ C
  · have hbound := hRes.2 κ (pZ.eval κ) ⟨C, Z, z⟩ (by exact hZ κ z)
    simpa only [ucGame, advantage, eval_sessionHopPoly_eq, eval_absorbPoly, ucAbsorbBound] using
      hbound

/-- Lifting concrete heterogeneous multi-session realizations with negligible error along polynomial
schedules to asymptotic `Emulates (composeHetFamily ρ π) (composeHetFamily ρ φ)`. -/
theorem composeHetFamily_concrete_to_emulates {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))}
    {pρ pπ pφ pD : Polynomial ℕ} {ε : Fin m → ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ)
    (hπ : ∀ j, (π j).PolyBounded pπ)
    (hφ : ∀ j, (φ j).PolyBounded pφ)
    (hS : ∀ j, (S j).PolyBounded pD)
    (h : ∀ j, Game.IndistinguishableWithin (ucDummyGame (π j)) (ucGame (φ j) (S j))
      ucWithinCalls (ε j))
    (hNeg : ∀ j (pZ : Polynomial ℕ), Negligible (fun κ => ε j κ (pZ.eval κ))) :
    Emulates (composeHetFamily ρ π) (composeHetFamily ρ φ) :=
  (composeHetFamily_concrete_to_emulatesWithin hρ hπ hφ hS h).emulates fun pA pZ => by
    rw [← Finset.sum_fn]
    exact Negligible.sum Finset.univ fun j _ =>
      hNeg j (sessionHopPoly m (absorbPoly pZ pA) pρ pπ pφ pD)

/-- Lifting concrete homogeneous multi-session `Game.IndistinguishableWithin` realizations with
polynomial budgets back to `EmulatesWithin (composeMulti ρ π) (composeMulti ρ φ)`. -/
theorem composeMulti_concrete_to_emulatesWithin {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {pρ pπ pφ pD : Polynomial ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hφ : φ.PolyBounded pφ)
    (hS : S.PolyBounded pD)
    (h : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S) ucWithinCalls ε) :
    EmulatesWithin (composeMulti ρ π) (composeMulti ρ φ)
      (compSimPoly (Polynomial.C m * pD + 1))
      (fun pA pZ κ => (m : ℝ≥0) *
        ε κ ((sessionHopPoly m (absorbPoly pZ pA) pρ pπ pφ pD).eval κ)) := by
  intro AdvQ AdvR A pA hA
  have hRes := composeMulti_indistinguishableWithin hρ hπ hφ hS h A hA
  refine ⟨compSim (multiHybridSim fun _ => S) A, pA * ((Polynomial.C m * pD + 1) + 1) +
      (Polynomial.C m * pD + 1),
    fun κ C => ?_, simPolyBound_compSim (Polynomial.C m * pD + 1) pA, fun C Z pZ hZ κ z => ?_⟩
  · simpa only [ucCompSimBound, ucMultiSimBound, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_one] using hRes.1 κ C
  · have hbound := hRes.2 κ (pZ.eval κ) ⟨C, Z, z⟩ (by exact hZ κ z)
    simpa only [ucGame, advantage, eval_sessionHopPoly_eq, eval_absorbPoly, ucAbsorbBound] using
      hbound

/-- Lifting concrete homogeneous multi-session realizations with negligible error along polynomial
schedules to asymptotic `Emulates (composeMulti ρ π) (composeMulti ρ φ)`. -/
theorem composeMulti_concrete_to_emulates {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {pρ pπ pφ pD : Polynomial ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hφ : φ.PolyBounded pφ)
    (hS : S.PolyBounded pD)
    (h : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S) ucWithinCalls ε)
    (hNeg : ∀ pZ : Polynomial ℕ, Negligible (fun κ => ε κ (pZ.eval κ))) :
    Emulates (composeMulti ρ π) (composeMulti ρ φ) :=
  (composeMulti_concrete_to_emulatesWithin hρ hπ hφ hS h).emulates fun pA pZ =>
    (hNeg (sessionHopPoly m (absorbPoly pZ pA) pρ pπ pφ pD)).const_mul m

/-! ### 4. Tightness and sharpness of the `m * ε` multi-session hybrid factor -/

private noncomputable def bernCoin (L : ℕ) : ProbComp Bool :=
  (· == 0) <$> ProbComp.sampleBinaryNat L

private noncomputable def coinOutputProto (coin : ProbComp Bool) :
    Protocol 1 Unit Bool Unit Unit :=
  fun _ _ =>
    { State := Bool
      init := coin
      handle := fun q b => match q with
        | .inl _ => pure (some b, b)
        | .inr _ => pure ((), b) }

/-- `1`-party protocol sampling a `1 / 2 ^ L` Bernoulli trigger bit at initialization and
returning it on honest party input. -/
noncomputable def bernInitProto (L : ℕ) : Protocol 1 Unit Bool Unit Unit :=
  coinOutputProto (bernCoin L)

/-- Ideal reference protocol returning `false` on every honest party activation. -/
noncomputable def falseInitProto : Protocol 1 Unit Bool Unit Unit :=
  coinOutputProto (pure false)

private def readSubSessionBit {m : ℕ} (j : Fin m) :
    ProbOracleComp (multiPartySpec m 1 Unit Bool) Bool :=
  ProbOracleComp.query (spec := multiPartySpec m 1 Unit Bool) ⟨j, 0, ()⟩ >>= fun o =>
    pure (Option.getD (α := Bool) o false)

/-- Multi-session hybrid calling party `0` of all `m` subroutine sessions in order and returning
their Boolean OR. -/
def orMultiHybrid (m : ℕ) : MultiHybridProtocol m 1 Unit Bool Unit Unit Unit Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun q _ => match q with
        | .inl _ => (fun b => (some b, ())) <$>
            ((List.finRange m).foldlM
              (fun acc j => (fun b => acc || b) <$> readSubSessionBit j) false)
        | .inr _ => pure ((), ()) }

/-- `1`-query environment invoking party `0` of the composed protocol and returning its output
Boolean. -/
def orMultiEnv (m : ℕ) :
    Environment 1 Unit Bool
      (RoutedNetQ 1 Unit (MultiNetQ m Unit (RoutedNetQ 1 Unit Unit)))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)) :=
  fun _ _ => (fun o : Option Bool => o.getD false) <$>
    ProbOracleComp.query (spec := execSpec 1 Unit Bool _ _) (Sum.inl ((0 : Fin 1), ()))

private theorem isQueryBounded_sampleList (L : ℕ) :
    OracleComp.IsQueryBounded (BitString.sampleList L) L := by
  induction L with
  | zero => exact OracleComp.IsCostBounded.pure [] 0
  | succ n ih =>
    have hbit : OracleComp.IsQueryBounded (ProbComp.uniform Bool) 1 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query 1)
    rw [BitString.sampleList, show n + 1 = 1 + (n + 0) by omega]
    exact hbit.bind fun bit => ih.bind fun rest => OracleComp.IsCostBounded.pure (bit :: rest) 0

/-- `bernInitProto L` uses `L` initialization coins and `0` calls per activation. -/
theorem bernInitProto_isBounded (L κ : ℕ) (C : Finset (Fin 1)) :
    (bernInitProto L κ C).IsBounded L := by
  refine ⟨?_, fun q b => by
    rcases q with p | u <;> exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le L)⟩
  simpa only [bernInitProto, coinOutputProto, bernCoin, ProbComp.sampleBinaryNat,
    OracleComp.isCostBounded_map_iff] using isQueryBounded_sampleList L

/-- `falseInitProto` makes `0` queries and draws `0` private coins. -/
theorem falseInitProto_isBounded (κ : ℕ) (C : Finset (Fin 1)) :
    (falseInitProto κ C).IsBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure false 0, fun q b => by
    rcases q with p | u <;> exact OracleComp.IsCostBounded.pure _ 0⟩

private theorem isQueryBounded_finRange_foldlM {m : ℕ} (l : List (Fin m)) (acc : Bool) :
    OracleComp.IsQueryBounded
      (l.foldlM (fun a j => (fun b => a || b) <$> readSubSessionBit j) acc)
      l.length := by
  induction l generalizing acc with
  | nil => exact OracleComp.IsCostBounded.pure acc 0
  | cons j js ih =>
    simp only [List.foldlM_cons, List.length_cons]
    have hread : OracleComp.IsQueryBounded (readSubSessionBit j) 1 :=
      ((OracleComp.IsCostBounded.query (spec := probOracleSpec (multiPartySpec m 1 Unit Bool))
        (Sum.inr (⟨j, (0 : Fin 1), ()⟩ : SubSessionCall m 1 Unit))).bind fun o =>
        OracleComp.IsCostBounded.pure (Option.getD (α := Bool) o false) 0).mono (by omega)
    exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr hread).bind fun a' =>
      ih a').mono (by omega)

/-- `orMultiHybrid m` makes at most `m` subroutine party queries per activation. -/
theorem orMultiHybrid_isBounded (m κ : ℕ) (C : Finset (Fin 1)) :
    (orMultiHybrid m κ C).IsBounded m := by
  refine ⟨(OracleComp.IsCostBounded.pure () 0).mono (Nat.zero_le m), fun q _ => ?_⟩
  rcases q with p | u
  · dsimp only [orMultiHybrid, StateT.run]
    have hfold := isQueryBounded_finRange_foldlM (List.finRange m) false
    rw [List.length_finRange] at hfold
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hfold
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le m)

/-- `orMultiEnv m` satisfies `ucWithinCalls κ 1` at `C = ∅`. -/
theorem orMultiEnv_withinCalls (m κ : ℕ) :
    ucWithinCalls κ 1 ⟨∅, orMultiEnv m, []⟩ :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (OracleComp.IsCostBounded.query
      (spec := probOracleSpec (execSpec 1 Unit Bool _ _)) (Sum.inr (Sum.inl ((0 : Fin 1), ()))))

private theorem bernCoin_eval_true (L : ℕ) :
    (bernCoin L).eval true = (1 : ℝ≥0∞) / 2 ^ L := by
  have hmap : (bernCoin L).eval =
      (PMF.uniformOfFintype (Fin (2 ^ L))).map (fun i : Fin (2 ^ L) => i.val == 0) := by
    simp only [bernCoin, ProbComp.eval_map, ProbComp.eval_sampleBinaryNat, PMF.map_comp]
    rfl
  rw [hmap, PMF.map_apply]
  refine (tsum_eq_single (0 : Fin (2 ^ L)) ?_).trans ?_
  · intro i hi
    have hval : (i.val == 0) = false := beq_false_of_ne (Fin.val_ne_of_ne hi)
    simp [hval]
  · simp [PMF.uniformOfFintype_apply, one_div]

private theorem closeTo_bernCoin_pure_false (L : ℕ) :
    CloseTo (bernCoin L).eval (PMF.pure false) ((1 : ℝ≥0∞) / 2 ^ L) := by
  rw [closeTo_pure_iff]
  have hcompl : ({false}ᶜ : Set Bool) = {true} := by ext b; cases b <;> simp
  rw [hcompl, PMF.toOuterMeasure_apply_singleton, bernCoin_eval_true]

/-- **Single-session upper bound (`≤ 1 / 2 ^ L`)**: `bernInitProto L` and `falseInitProto` are
indistinguishable against every `dummyAdversary` environment (regardless of call count) with error
at most `1 / 2 ^ L`. -/
theorem bernInitProto_dummy_indistinguishableWithin (L : ℕ) :
    Game.IndistinguishableWithin
      (ucDummyGame (bernInitProto L))
      (ucGame falseInitProto (dummyAdversary 1 _ _))
      ucWithinCalls
      (fun _ _ => (1 : ℝ≥0) / 2 ^ L) := by
  intro κ _ test _
  simp only [ucDummyGame, ucGame, exec_dummyAdversary]
  rw [SSP.eval_run_eq_runWith, SSP.eval_run_eq_runWith]
  change Game.advantage
      ((bernCoin L).eval.bind fun s =>
        (ProbOracleComp.runWith
          (fun q st => Machine.closeEval
            (((corruptRouter test.corrupted (coinOutputProto (bernCoin L) κ test.corrupted)).handle
              q).run st))
          (test.env κ test.aux) s).map Prod.fst)
      ((PMF.pure false).bind fun s =>
        (ProbOracleComp.runWith
          (fun q st => Machine.closeEval
            (((corruptRouter test.corrupted (coinOutputProto (pure false) κ test.corrupted)).handle
              q).run st))
          (test.env κ test.aux) s).map Prod.fst) ≤
      (1 : ℝ≥0) / 2 ^ L
  have hclose : CloseTo (bernCoin L).eval (PMF.pure false) (((1 : ℝ≥0) / 2 ^ L : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_div (pow_ne_zero L two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
      ENNReal.coe_ofNat] using closeTo_bernCoin_pure_false L
  exact Game.advantage_bind_le_of_closeTo hclose _

private theorem closeEval_runFrom_foldlM_sessionRouter {m : ℕ}
    (coin : ProbComp Bool) (κ : ℕ) (l : List (Fin m)) (acc : Bool) (s : Fin m → Bool) :
    Machine.closeEval
        ((sessionRouter (∅ : Finset (Fin 1)) fun _ => coinOutputProto coin κ ∅).runFrom
          (liftMultiParty (NQ := RoutedNetQ 1 Unit Unit) (NR := RoutedNetR Bool Unit)
            (l.foldlM (fun a j => (fun b => a || b) <$> readSubSessionBit j) acc))
          s) =
      PMF.pure (acc || l.any (fun j => s j), s) := by
  induction l generalizing acc with
  | nil => simp only [List.foldlM_nil, liftMultiParty_pure, List.any_nil, Bool.or_false]; rfl
  | cons j js ih =>
    rw [List.foldlM_cons, readSubSessionBit, map_bind, bind_assoc]
    have hstep :
        Machine.closeEval
          (((corruptRouter (∅ : Finset (Fin 1)) (coinOutputProto coin κ ∅)).handle
            (.inl ((0 : Fin 1), ()))).run (s j)) =
          PMF.pure (some (s j), s j) := by
      rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty _)]
      exact Machine.closeEval_pure (some (s j), s j)
    refine (closeEval_runFrom_sessionRouter_liftMultiParty_query_pure (∅ : Finset (Fin 1))
      (fun _ => coinOutputProto coin κ ∅) ⟨j, 0, ()⟩ s (some (s j)) (s j) _ hstep).trans ?_
    simp only [Option.getD_some, map_pure, pure_bind]
    erw [Function.update_eq_self]
    rw [ih (acc || s j), List.any_cons, Bool.or_assoc]

private theorem eval_exec_orMultiEnv_eq_dummy (m : ℕ)
    (π : Protocol 1 Unit Bool (MultiNetQ m Unit (RoutedNetQ 1 Unit Unit))
      (Unit ⊕ RoutedNetR Bool Unit))
    (S : ExecAdversary 1 Unit Bool
      (MultiNetQ m Unit (RoutedNetQ 1 Unit Unit))
      (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (MultiNetQ m Unit (RoutedNetQ 1 Unit Unit)))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
    (κ : ℕ) :
    (exec π S ∅ (orMultiEnv m) κ []).eval =
      (exec π (dummyAdversary 1 _ _) ∅ (orMultiEnv m) κ []).eval := by
  rw [exec_eq_exec_dummy π S, exec_dummyAdversary, exec_dummyAdversary]
  have habs :
      absorbAdversary ∅ S (orMultiEnv m) κ [] =
        ProbOracleComp.sample (S κ ∅).init >>= fun _ => orMultiEnv m κ [] := by
    dsimp only [absorbAdversary, Machine.link, liftAdversary, orMultiEnv]
    refine congrArg (ProbOracleComp.sample (S κ ∅).init >>= ·) (funext fun sS => ?_)
    change Prod.fst <$> (Machine.liftRight (partySpec 1 Unit Bool) (S κ ∅)).runFrom
        ((fun o : Option Bool => o.getD false) <$>
          ProbOracleComp.query (spec := execSpec 1 Unit Bool _ _) (Sum.inl ((0 : Fin 1), ())))
        sS = _
    rw [Machine.runFrom_map, Machine.runFrom_query]
    change Prod.fst <$> (Prod.map (fun o : Option Bool => o.getD false) _root_.id <$>
        (StateT.lift (ProbOracleComp.query
          (spec := execSpec 1 Unit Bool _ _) (Sum.inl ((0 : Fin 1), ())))).run sS) = _
    rw [StateT.run_lift, bind_pure_comp, Functor.map_map, Functor.map_map]
    rfl
  rw [habs, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  refine congrArg (corruptRouter ∅ (π κ ∅)).init.eval.bind (funext fun s => ?_)
  rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom, ProbOracleComp.runWith_sample_bind,
    PMF.bind_const]

private theorem eval_exec_composeMulti_orMultiHybrid (m : ℕ) (coin : ProbComp Bool)
    (S : ExecAdversary 1 Unit Bool
      (MultiNetQ m Unit (RoutedNetQ 1 Unit Unit))
      (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (MultiNetQ m Unit (RoutedNetQ 1 Unit Unit)))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
    (κ : ℕ) :
    (exec (composeMulti (orMultiHybrid m) (coinOutputProto coin)) S ∅ (orMultiEnv m) κ []).eval =
      (PMF.piFin fun _ : Fin m => coin.eval).map fun s => decide (∃ j : Fin m, s j = true) := by
  rw [eval_exec_orMultiEnv_eq_dummy]
  change (exec (composeFamily (orMultiHybrid m) fun _ => coinOutputProto coin)
      (dummyAdversary 1 _ _) ∅ (orMultiEnv m) κ []).eval = _
  rw [exec_composeFamily_dummy]
  have habs_prog :
      absorbMultiHybrid ∅ (orMultiHybrid m) (orMultiEnv m) κ [] =
        liftMultiParty (NQ := RoutedNetQ 1 Unit Unit) (NR := RoutedNetR Bool Unit)
          ((List.finRange m).foldlM
            (fun acc j => (fun b => acc || b) <$> readSubSessionBit j) false) := by
    dsimp only [absorbMultiHybrid, Machine.link, orMultiEnv]
    change (ProbOracleComp.sample (pure () : ProbComp Unit) >>= fun s : Unit =>
      Prod.fst <$> (routeCorrupt (∅ : Finset (Fin 1))
        (multiHybridWrap (orMultiHybrid m κ ∅))).runFrom
          ((fun o : Option Bool => o.getD false) <$>
            ProbOracleComp.query
              (spec := execSpec 1 Unit Bool _ _) (Sum.inl ((0 : Fin 1), ())))
          s) = _
    rw [ProbOracleComp.sample_pure, pure_bind]
    erw [Machine.runFrom_map, Machine.runFrom_query, routeCorrupt_handle_inl]
    simp only [Finset.notMem_empty, ↓reduceIte]
    erw [multiHybridWrap_handle_inl]
    have hstep : ((orMultiHybrid m κ ∅).handle (.inl ((0 : Fin 1), ()))).run () =
        (fun b : Bool => (some b, ())) <$>
          ((List.finRange m).foldlM
            (fun acc j => (fun b => acc || b) <$> readSubSessionBit j) false) := rfl
    erw [hstep, liftMultiParty_map, Functor.map_map, Functor.map_map]
    exact id_map _
  rw [habs_prog, Machine.eval_run_eq_bind_closeEval]
  have hinit :
      (sessionRouter (∅ : Finset (Fin 1)) fun _ => coinOutputProto coin κ ∅).init.eval =
        PMF.piFin fun _ : Fin m => coin.eval := by
    change ProbComp.eval (OracleComp.pi fun _ : Fin m => coin) = _
    exact ProbComp.eval_pi_eq_piFin _
  rw [hinit, ← PMF.bind_pure_comp]
  refine congrArg (PMF.piFin fun _ : Fin m => coin.eval).bind (funext fun s : Fin m → Bool => ?_)
  erw [closeEval_runFrom_foldlM_sessionRouter, Bool.false_or, PMF.pure_map]
  have hany : (List.finRange m).any (fun j => s j) = decide (∃ j : Fin m, s j = true) :=
    Bool.eq_iff_iff.mpr (by simp [List.any_eq_true, List.mem_finRange])
  rw [hany]
  rfl

/-- **Exact multi-session lower bound (`= 1 - (1 - 1 / 2 ^ L) ^ m`)**: against ANY (possibly
computationally and call-unbounded) simulator `S`, `orMultiEnv m` distinguishes
`composeMulti (orMultiHybrid m) (bernInitProto L)` with the dummy adversary from
`composeMulti (orMultiHybrid m) falseInitProto` with `S` at every `κ` with exact advantage
`1 - (1 - 1 / 2 ^ L) ^ m`. -/
theorem advantage_composeMulti_bernInit_eq (m L : ℕ)
    (S : ExecAdversary 1 Unit Bool
      (MultiNetQ m Unit (RoutedNetQ 1 Unit Unit))
      (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (MultiNetQ m Unit (RoutedNetQ 1 Unit Unit)))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
    (κ : ℕ) :
    Game.advantage
        (ucDummyGame (composeMulti (orMultiHybrid m) (bernInitProto L)) ⟨∅, orMultiEnv m, []⟩ κ)
        (ucGame (composeMulti (orMultiHybrid m) falseInitProto) S ⟨∅, orMultiEnv m, []⟩ κ) =
      1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ m := by
  have hreal :
      ucDummyGame (composeMulti (orMultiHybrid m) (bernInitProto L)) ⟨∅, orMultiEnv m, []⟩ κ =
        (PMF.piFin fun _ : Fin m => (bernCoin L).eval).map
          fun s => decide (∃ j : Fin m, s j = true) :=
    eval_exec_composeMulti_orMultiHybrid m (bernCoin L) (dummyAdversary 1 _ _) κ
  have hideal :
      ucGame (composeMulti (orMultiHybrid m) falseInitProto) S ⟨∅, orMultiEnv m, []⟩ κ =
        PMF.pure false := by
    rw [ucGame, falseInitProto, eval_exec_composeMulti_orMultiHybrid m (pure false) S κ]
    have hconst : (PMF.piFin fun _ : Fin m => (pure false : ProbComp Bool).eval) =
        PMF.pure (fun _ : Fin m => false) := by
      ext s
      simp only [ProbComp.eval_pure, PMF.piFin_apply, PMF.pure_apply]
      by_cases hs : s = fun _ => false
      · subst hs; simp
      · obtain ⟨j, hj⟩ : ∃ j, s j ≠ false := by
          by_contra hnone
          exact hs (funext fun j => by push Not at hnone; exact hnone j)
        simp only [hs, ite_false]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    rw [hconst, PMF.pure_map]
    simp
  have hfalse :
      (ucDummyGame (composeMulti (orMultiHybrid m) (bernInitProto L)) ⟨∅, orMultiEnv m, []⟩ κ)
        false = (((1 - (1 : ℝ≥0) / 2 ^ L) ^ m : ℝ≥0) : ℝ≥0∞) := by
    rw [hreal, PMF.map_apply]
    refine (tsum_eq_single (fun _ : Fin m => false) ?_).trans ?_
    · intro s hs
      have hex : ∃ j : Fin m, s j = true := by
        by_contra hnone
        push Not at hnone
        exact hs (funext fun j => Bool.eq_false_iff.mpr (hnone j))
      simp [hex]
    · have hcond : (false = decide (∃ j : Fin m, (fun _ : Fin m => false) j = true)) = True :=
        eq_true (by simp)
      rw [hcond, ite_true, PMF.piFin_apply]
      have hbf : (bernCoin L).eval false = 1 - (1 : ℝ≥0∞) / 2 ^ L := by
        have hsum := Probability.PMF.apply_true_add_apply_false (bernCoin L).eval
        rw [bernCoin_eval_true, add_comm] at hsum
        exact ENNReal.eq_sub_of_add_eq (by simp) hsum
      have hcoe : (1 - (1 : ℝ≥0∞) / 2 ^ L) = (((1 - (1 : ℝ≥0) / 2 ^ L : ℝ≥0) : ℝ≥0∞)) := by
        simp [ENNReal.coe_sub]
      rw [Finset.prod_congr rfl (fun _ _ => hbf.trans hcoe), Finset.prod_const,
        Finset.card_fin, ENNReal.coe_pow]
  have htrue :
      (ucDummyGame (composeMulti (orMultiHybrid m) (bernInitProto L)) ⟨∅, orMultiEnv m, []⟩ κ)
        true = (((1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ m : ℝ≥0) : ℝ≥0∞)) := by
    have hsum := Probability.PMF.apply_true_add_apply_false
      (ucDummyGame (composeMulti (orMultiHybrid m) (bernInitProto L)) ⟨∅, orMultiEnv m, []⟩ κ)
    rw [hfalse] at hsum
    have hsub := ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top hsum
    simpa only [← ENNReal.coe_one, ← ENNReal.coe_sub] using hsub
  rw [hideal, Game.advantage, NNReal.nnDist_eq, Game.succProbability, Game.succProbability, htrue]
  simp only [ENNReal.toNNReal_coe, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
    ENNReal.toNNReal_zero, tsub_zero, zero_tsub]
  exact max_eq_left zero_le

private theorem one_sub_pow_le_of_nonneg (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) ^ m ≤ 1 - (m : ℝ) * p + ((m * (m - 1) : ℕ) : ℝ) / 2 * p ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hkp : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hstep : (1 - p) ^ (k + 1) ≤
        (1 - (k : ℝ) * p + ((k * (k - 1) : ℕ) : ℝ) / 2 * p ^ 2) * (1 - p) :=
      by rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih hkp
    have hcube : 0 ≤ ((k * (k - 1) : ℕ) : ℝ) / 2 * p ^ 3 := by positivity
    have hcast : ((k + 1) * (k + 1 - 1) : ℕ) = k * (k - 1) + 2 * k := by
      cases k with
      | zero => simp
      | succ j => simp [Nat.mul_succ]; ring
    have hcast_real : (((k + 1) * (k + 1 - 1) : ℕ) : ℝ) =
        ((k * (k - 1) : ℕ) : ℝ) + 2 * (k : ℝ) := by
      exact_mod_cast hcast
    have hk_real : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    nlinarith [sq_nonneg p]

/-- **Sharpness of the `m * ε` hybrid factor**: for every `m : ℕ` and every factor `c < m`
(which implies `1 ≤ m`), there exists a coin parameter `L : ℕ` where single-session
`bernInitProto L` vs. `falseInitProto` has dummy-adversary `ucWithinCalls` error `1 / 2 ^ L`, yet
NO simulator `S` (even unbounded) can achieve multi-session `ucWithinCalls` error
`c * (1 / 2 ^ L)` for `composeMulti (orMultiHybrid m)`. -/
theorem not_composeMulti_factor_lt (m : ℕ) {c : ℝ≥0} (hc : c < m) :
    ∃ L : ℕ,
      Game.IndistinguishableWithin
        (ucDummyGame (bernInitProto L))
        (ucGame falseInitProto (dummyAdversary 1 _ _))
        ucWithinCalls (fun _ _ => (1 : ℝ≥0) / 2 ^ L) ∧
      ∀ S : ExecAdversary 1 Unit Bool
          (MultiNetQ m Unit (RoutedNetQ 1 Unit Unit))
          (Unit ⊕ RoutedNetR Bool Unit)
          (RoutedNetQ 1 Unit (MultiNetQ m Unit (RoutedNetQ 1 Unit Unit)))
          (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)),
        ¬ Game.IndistinguishableWithin
            (ucDummyGame (composeMulti (orMultiHybrid m) (bernInitProto L)))
            (ucGame (composeMulti (orMultiHybrid m) falseInitProto) S)
            ucWithinCalls (fun _ _ => c * ((1 : ℝ≥0) / 2 ^ L)) := by
  have hgap : (0 : ℝ) < (m : ℝ) - c := sub_pos.mpr (by exact_mod_cast hc)
  have htend :
      Filter.Tendsto (fun L : ℕ => ((m * (m - 1) : ℕ) : ℝ) / 2 / (2 : ℝ) ^ L)
        Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨L, hL⟩ := (htend.eventually_lt_const hgap).exists
  refine ⟨L, bernInitProto_dummy_indistinguishableWithin L, fun S hInd => ?_⟩
  have hle := hInd 0 1 ⟨∅, orMultiEnv m, []⟩ (orMultiEnv_withinCalls m 0)
  rw [advantage_composeMulti_bernInit_eq] at hle
  have hdiv_le : (1 : ℝ≥0) / 2 ^ L ≤ 1 :=
    div_le_self zero_le_one (by exact_mod_cast Nat.one_le_two_pow)
  have hpow_le : ((1 : ℝ≥0) - (1 : ℝ≥0) / 2 ^ L) ^ m ≤ 1 :=
    pow_le_one₀ zero_le tsub_le_self
  have hle_real : (1 : ℝ) - (1 - 1 / (2 : ℝ) ^ L) ^ m ≤ (c : ℝ) * (1 / (2 : ℝ) ^ L) := by
    have hr := NNReal.coe_le_coe.mpr hle
    simpa only [NNReal.coe_sub hpow_le, NNReal.coe_pow, NNReal.coe_sub hdiv_le,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_ofNat] using hr
  have hp0 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ L := by positivity
  have hp1 : 1 / (2 : ℝ) ^ L ≤ 1 := by exact_mod_cast hdiv_le
  have hpoly := one_sub_pow_le_of_nonneg m hp0 hp1
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ L := by positivity
  have hmul : ((m * (m - 1) : ℕ) : ℝ) / 2 * (1 / (2 : ℝ) ^ L) < (m : ℝ) - c := by
    rw [mul_one_div]
    exact hL
  nlinarith

end Cslib.Crypto.Protocols.UC
