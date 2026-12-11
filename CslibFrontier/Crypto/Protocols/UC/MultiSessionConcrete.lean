/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.HetMultiSessionConcrete
public import CslibFrontier.Crypto.Protocols.UC.MultiSession
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Concrete `Game.IndistinguishableWithin` multi-session UC composition and sharpness

Original library infrastructure (no cited theorem) lifting fixed-arity heterogeneous and
homogeneous multi-session UC hybrid composition (`CslibFrontier.Crypto.Protocols.UC.HetMultiSession`
and `CslibFrontier.Crypto.Protocols.UC.MultiSession`) to explicit resource-indexed
`Game.IndistinguishableWithin` bounds under `ucWithinCalls`, bidirectional bridges back to
`UC.EmulatesWithin` / `UC.Emulates`, and an exact multi-session factor sharpness construction:

1. **Concrete call-budget formulas (`ucMultiSimBound`, `ucSessionHopBound`):** exact
   non-polynomial call budgets matching `multiHybridSim_polyBounded`,
   `hetMultiHybridSim_polyBounded`, and `sessionHopPoly`, built on the per-session budget
   `ucSessionUnitBound` (`CslibFrontier.Crypto.Protocols.UC.ConcreteCalls`, matching
   `sessionUnitPoly`).
2. **Concrete fixed-arity composition (`composeHetFamily_*`, `composeFamily_*`,
   `composeMulti_*`):** heterogeneous and homogeneous `Fin m` composition over arbitrary `ℕ → ℕ`
   call schedules `qρ`, `qπ`, `qφ`, `qD`, `qA` for both dummy-adversary realizations and compiled
   `compSim` general adversaries.
3. **Bridges to `UC.EmulatesWithin` / `UC.Emulates` (`composeHetFamily_concrete_to_emulatesWithin`,
   `composeHetFamily_concrete_to_emulates`, `composeMulti_concrete_to_emulatesWithin`,
   `composeMulti_concrete_to_emulates`):** equivalence with polynomial multi-session UC emulation,
   routed through the single-session bridge `emulatesDummyWithin_of_game`
   (`CslibFrontier.Crypto.Protocols.UC.ConcreteCalls`).
4. **Sharpness of the `m * ε` hybrid factor (`bernInitProto`,
   `advantage_composeMulti_bernInit_eq`, `not_composeMulti_factor_lt`):** `m` independent sessions
   of a `1`-party protocol sampling a `1 / 2 ^ L` trigger coin in `init` are
   `1 / 2 ^ L`-indistinguishable in one session, yet any honest `orMultiHybrid m` polling all `m`
   sessions exhibits distinguishing advantage `1 - (1 - 1 / 2 ^ L) ^ m` against every (even
   unbounded) simulator `S`, refuting every factor `c < m` in place of `m`. The ideal protocol
   `falseInitProto`, the caller hybrid `orMultiHybrid` and the environment `orMultiEnv` are the
   shared OR-hybrid family of `CslibFrontier.Crypto.Protocols.UC.HetMultiSessionConcrete`.

## Model and scope

All composition theorems operate in `cslib-frontier`'s **statistical, unbounded-local-computation,
call-bounded, static-corruption, fixed-`n`-party, fixed-`Fin m`-session, pull-only UC port model**
(#6043, #11047, #4088; fixed-arity companion to dynamic-SID composition, not Canetti's PPT or
recursive-ITI Theorem 22). Both `ucWithinCalls` (`OracleComp.IsQueryBounded`) and
`Machine.IsBounded` charge `1` per **external oracle query and private random sample** on every
execution path.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ucMultiSimBound`,
  `Cslib.Crypto.Protocols.UC.ucSessionHopBound`: concrete multi-session simulator and single-hop
  environment call-budget formulas.
* `Cslib.Crypto.Protocols.UC.bernInitProto`: concrete `m`-session sharpness protocol, an
  instance of `coinOutputProto` from the shared OR-hybrid family in
  `CslibFrontier.Crypto.Protocols.UC.HetMultiSessionConcrete`.

## Main results

* `Cslib.Crypto.Protocols.UC.composeHetFamily_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.composeHetFamily_indistinguishableWithin`: concrete heterogeneous
  multi-session UC composition under `ucWithinCalls`.
* `Cslib.Crypto.Protocols.UC.composeFamily_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.composeFamily_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.composeMulti_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.composeMulti_indistinguishableWithin`: concrete homogeneous-interface
  and identical-session UC composition under `ucWithinCalls`.
* `Cslib.Crypto.Protocols.UC.composeHetFamily_concrete_to_emulatesWithin`,
  `Cslib.Crypto.Protocols.UC.composeHetFamily_concrete_to_emulates`,
  `Cslib.Crypto.Protocols.UC.composeMulti_concrete_to_emulatesWithin`,
  `Cslib.Crypto.Protocols.UC.composeMulti_concrete_to_emulates`: bridges with `EmulatesWithin`
  and `Emulates`.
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
    advantage_pkgComposeHetFamily_le_sum_of_bound P₁ P₂ test.corrupted (hρ κ test.corrupted)
      (fun i => hπ i κ test.corrupted) (fun i => hφ i κ test.corrupted)
      (fun i => hS i κ test.corrupted) hZ fun j Z' hZ' =>
      h j κ (ucSessionHopBound m qZ (qρ κ) (qπ κ) (qφ κ) (qD κ)) ⟨test.corrupted, Z', test.aux⟩
        (by
          simpa only [ucWithinCalls, ucSessionHopBound, ucSessionUnitBound, ucAbsorbBound] using
            hZ')⟩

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
        (fun κ qZ => ∑ j : Fin m, ε j κ (ucSessionHopBound m qZ (qρ κ) (qπ κ) (qφ κ) (qD κ))) :=
  pkgComposeHetFamily_dummy_indistinguishableWithin
    (multiReplyPkg m SubOut NR₁) (multiReplyPkg m SubOut NR₂) hρ hπ hφ hS h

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

/-! ### 3. Bridges to `UC.EmulatesWithin` and `UC.Emulates` -/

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
  simpa only [eval_sessionHopPoly_eq] using
    (emulatesDummyWithin_of_game (hetMultiHybridSim_polyBounded hS)
      (composeHetFamily_dummy_indistinguishableWithin hρ hπ hφ hS h).2).emulatesWithin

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
  simpa only [eval_sessionHopPoly_eq] using
    (emulatesDummyWithin_of_game (multiHybridSim_polyBounded fun _ : Fin m => hS)
      (composeMulti_dummy_indistinguishableWithin hρ hπ hφ hS h).2).emulatesWithin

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

/-- `1`-party protocol sampling a `1 / 2 ^ L` Bernoulli trigger bit at initialization and
returning it on honest party input, for any party input type `In` and network query type `NQ`
(both ignored). -/
noncomputable def bernInitProto {In NQ : Type} (L : ℕ) : Protocol 1 In Bool NQ Unit :=
  coinOutputProto (bernCoin L)

/-- `bernInitProto L` uses `L` initialization coins and `0` calls per activation. -/
theorem bernInitProto_isBounded {In NQ : Type} (L κ : ℕ) (C : Finset (Fin 1)) :
    (bernInitProto (In := In) (NQ := NQ) L κ C).IsBounded L := by
  refine coinOutputProto_isBounded ?_ κ C
  simpa only [bernCoin, ProbComp.sampleBinaryNat, OracleComp.isCostBounded_map_iff,
    Nat.mul_one] using BitString.isCostBounded_sampleList (fun _ => 1) L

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

private theorem bernCoin_eval_true_toNNReal (L : ℕ) :
    ((bernCoin L).eval true).toNNReal = (1 : ℝ≥0) / 2 ^ L := by
  have h := bernCoin_eval_true L
  ennreal_to_nnreal at h
  exact h

/-- **Single-session upper bound (`≤ 1 / 2 ^ L`)**: `bernInitProto L` and `falseInitProto` are
indistinguishable against every `dummyAdversary` environment (regardless of call count) with error
at most `1 / 2 ^ L`. -/
theorem bernInitProto_dummy_indistinguishableWithin {In NQ : Type} (L : ℕ) :
    Game.IndistinguishableWithin
      (ucDummyGame (bernInitProto (In := In) (NQ := NQ) L))
      (ucGame (falseInitProto (In := In) (NQ := NQ)) (dummyAdversary 1 _ _))
      ucWithinCalls
      (fun _ _ => (1 : ℝ≥0) / 2 ^ L) := by
  have h := coinOutputProto_dummy_indistinguishableWithin (In := In) (NQ := NQ) (bernCoin L)
  simpa only [bernInitProto, bernCoin_eval_true_toNNReal L] using h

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
  simpa only [composeMulti, bernInitProto, bernCoin_eval_true_toNNReal L,
    Finset.prod_const, Finset.card_fin] using
    advantage_composeFamily_coinOutput_eq (fun _ : Fin m => bernCoin L) S κ

/-- **Sharpness of the `m * ε` hybrid factor**: for every `m : ℕ` and every factor `c < m`
(which implies `1 ≤ m`), there exists a coin parameter `L : ℕ` where single-session
`bernInitProto L` vs. `falseInitProto` has dummy-adversary `ucWithinCalls` error `1 / 2 ^ L`, yet
NO simulator `S` (even unbounded) can achieve multi-session `ucWithinCalls` error
`c * (1 / 2 ^ L)` for `composeMulti (orMultiHybrid m)`. -/
theorem not_composeMulti_factor_lt (m : ℕ) {c : ℝ≥0} (hc : c < m) :
    ∃ L : ℕ,
      Game.IndistinguishableWithin
        (ucDummyGame (bernInitProto (In := Unit) (NQ := Unit) L))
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
      Filter.Tendsto (fun L : ℕ => (m : ℝ) ^ 2 / 2 / (2 : ℝ) ^ L) Filter.atTop (nhds 0) :=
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
  have hp1 : 1 / (2 : ℝ) ^ L ≤ 1 := by exact_mod_cast hdiv_le
  have hpoly : (1 - 1 / (2 : ℝ) ^ L) ^ m ≤
      1 - m * (1 / (2 : ℝ) ^ L) + (m * (1 / (2 : ℝ) ^ L)) ^ 2 / 2 :=
    (Real.one_sub_pow_le_exp hp1 le_rfl).trans
      (Real.exp_neg_le_one_sub_add_sq_div_two (by positivity))
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ L := by positivity
  have hmul : (m : ℝ) ^ 2 / 2 * (1 / (2 : ℝ) ^ L) < (m : ℝ) - c := by
    rw [mul_one_div]
    exact hL
  nlinarith [mul_lt_mul_of_pos_right hmul hpos]

end Cslib.Crypto.Protocols.UC
