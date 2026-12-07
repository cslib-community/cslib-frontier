/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup

/-!
# Concrete-security (`Game.IndistinguishableWithin`) global-setup UC transfers

This module equips global-setup UC (`CslibFrontier.Crypto.Protocols.UC.GlobalSetup`) with direct
`Game.IndistinguishableWithin` transfers over explicit non-polynomial query schedules (`ℕ → ℕ`,
without requiring `Polynomial` bounds) and explicit distinguishing error surfaces (`ℕ → ℕ → ℝ≥0`).

## Model and scope

All theorems are original library infrastructure in the **statistical, call-bounded port model**
(#6043, #11047):
* Participants have unbounded local computation; computational polynomial-time execution and runtime
  UC bounds remain open in #6043 and #11047.
* Corruptions are static (`C : Finset (Fin n)`), protocols have a fixed party count `n` and fixed
  single-session structure sharing one global setup `G : GlobalSetup GSpec`, and communication is
  pull-only.
* `gWithinCalls` (`OracleComp.IsQueryBounded`) and `Machine.IsBounded` charge `1` per **external
  oracle query and private random sample** (unlike `ProbOracleComp.IsQueryBounded`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.GlobalTest`: concrete GUC distinguisher bundle `(corrupted, env, aux)`.
* `Cslib.Crypto.Protocols.UC.gWithinCalls`: concrete total-call budget predicate on `GlobalTest`.
* `Cslib.Crypto.Protocols.UC.gGame`, `Cslib.Crypto.Protocols.UC.gDummyGame`: `Game` adapters for
  global-setup UC execution.
* `Cslib.Crypto.Protocols.UC.gCompSimBound`: explicit black-box simulator call overhead
  `qA * (qD + 2) + (qD + 1)` matching `gCompSim_polyBounded`.

## Main results

* `Cslib.Crypto.Protocols.UC.gCompSim_indistinguishableWithin`: concrete black-box dummy-to-general
  compiler under `gWithinCalls` using `ucAbsorbBound`.
* `Cslib.Crypto.Protocols.UC.gCompose_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.gCompose_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.gCompose_of_gEmulates_indistinguishableWithin`: single-session
  shared-setup EUC composition over arbitrary `ℕ → ℕ` budgets and `ℕ → ℕ → ℕ` simulator overheads.
* `Cslib.Crypto.Protocols.UC.gEmulatesDummyWithin_to_game`,
  `Cslib.Crypto.Protocols.UC.gEmulatesDummyWithin_of_game`,
  `Cslib.Crypto.Protocols.UC.gEmulatesDummy_of_game`,
  `Cslib.Crypto.Protocols.UC.gEmulatesWithin_to_game`,
  `Cslib.Crypto.Protocols.UC.gEmulatesWithin_of_game`,
  `Cslib.Crypto.Protocols.UC.gEmulates_of_game`: bridges with `GEmulatesDummyWithin`,
  `GEmulatesWithin`, `GEmulatesDummy`, and `GEmulates`.
* `Cslib.Crypto.Protocols.UC.not_gIndistinguishableWithin_coinSetup`,
  `Cslib.Crypto.Protocols.UC.localCoinProto_concrete_indistinguishableWithin`: concrete `1 / 2`
  global-vs-local non-programmability separation against `coinSetup`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open scoped NNReal

variable {ιG : Type} {GSpec : ιG → Type}
variable {n : ℕ} {In Out NetQ NetR NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
variable {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ BackQ BackR AdvQ AdvR : Type}

/-! ### Concrete GUC game adapters and resource helpers -/

/-- A concrete global-setup UC distinguisher bundle fixing the static corruption set `C`,
global-setup environment `env`, and auxiliary input `aux`. -/
structure GlobalTest (n : ℕ) (In Out AdvQ AdvR : Type) {ιG : Type} (GSpec : ιG → Type) :
    Type 1 where
  /-- Static corruption set `C`. -/
  corrupted : Finset (Fin n)
  /-- Interactive environment querying `(execSpec, GSpec)`. -/
  env : GlobalEnvironment n In Out AdvQ AdvR GSpec
  /-- Auxiliary input string passed to `env`. -/
  aux : List Bool

/-- Concrete total-call budget predicate on `GlobalTest`: at security parameter `κ`,
`test.env κ test.aux` satisfies `OracleComp.IsQueryBounded · qZ`, which counts **external oracle
queries and private random samples** (contrast `ProbOracleComp.IsQueryBounded`). -/
@[expose] def gWithinCalls (κ qZ : ℕ) (test : GlobalTest n In Out AdvQ AdvR GSpec) : Prop :=
  OracleComp.IsQueryBounded (test.env κ test.aux) qZ

/-- `Game` view of a global-setup UC execution `GlobalExec G π A`. -/
@[expose] noncomputable def gGame (G : GlobalSetup GSpec)
    (π : GlobalProtocol n In Out NetQ NetR GSpec)
    (A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec)
    (test : GlobalTest n In Out AdvQ AdvR GSpec) (κ : ℕ) : Game :=
  (GlobalExec G π A test.corrupted test.env κ test.aux).eval

/-- `Game` view of a global-setup UC execution against `gDummyAdversary`. -/
@[expose] noncomputable def gDummyGame (G : GlobalSetup GSpec)
    (π : GlobalProtocol n In Out NetQ NetR GSpec) :
    GlobalTest n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) GSpec → ℕ → Game :=
  gGame G π (gDummyAdversary n _ _ GSpec)

/-- Explicit black-box simulator call overhead `qA * (qD + 2) + (qD + 1)` matching
`gCompSim_polyBounded`. -/
@[expose] def gCompSimBound (qD qA : ℕ) : ℕ :=
  qA * (qD + 2) + (qD + 1)

private def gAbsorbTest (A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec)
    (test : GlobalTest n In Out AdvQ AdvR GSpec) :
    GlobalTest n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) GSpec :=
  ⟨test.corrupted, gAbsorbAdversary test.corrupted A test.env, test.aux⟩

private def gAbsorbHybridTest
    (ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec)
    (test : GlobalTest n In Out
      (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)) GSpec) :
    GlobalTest n SubIn SubOut (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) GSpec :=
  ⟨test.corrupted, gAbsorbHybrid test.corrupted ρ test.env, test.aux⟩

private theorem gAbsorbAdversary_withinCalls_at {κ qA qZ : ℕ}
    {A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec}
    {test : GlobalTest n In Out AdvQ AdvR GSpec}
    (hA : ∀ C, (A κ C).IsBounded qA) (hZ : gWithinCalls κ qZ test) :
    gWithinCalls κ (ucAbsorbBound qZ qA) (gAbsorbTest A test) := by
  let A_fix : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec := fun _ => A κ
  let Z_fix : GlobalEnvironment n In Out AdvQ AdvR GSpec := fun _ _ => test.env κ test.aux
  have hA_fix : A_fix.PolyBounded (Polynomial.C qA) := fun _ C => by
    simpa only [Polynomial.eval_C] using hA C
  have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hZ
  have hbound := gAbsorbAdversary_polyBounded test.corrupted hA_fix hZ_fix κ test.aux
  dsimp only [gWithinCalls, gAbsorbTest]
  simp only [ucAbsorbBound, eval_absorbPoly, Polynomial.eval_C] at hbound ⊢
  exact hbound

private theorem gCompSim_isBounded_at {κ qD qA : ℕ}
    {S_D : GlobalAdversary n NetQ₁ NetR₁ NetQ₂ NetR₂ GSpec}
    {A : GlobalAdversary n AdvQ AdvR NetQ₁ NetR₁ GSpec}
    (hS : ∀ C, (S_D κ C).IsBounded qD) (hA : ∀ C, (A κ C).IsBounded qA) :
    ∀ C, ((gCompSim S_D A) κ C).IsBounded (gCompSimBound qD qA) := fun C => by
  let S_fix : GlobalAdversary n NetQ₁ NetR₁ NetQ₂ NetR₂ GSpec := fun _ => S_D κ
  let A_fix : GlobalAdversary n AdvQ AdvR NetQ₁ NetR₁ GSpec := fun _ => A κ
  have hS_fix : S_fix.PolyBounded (Polynomial.C qD) := fun _ C' => by
    simpa only [Polynomial.eval_C] using hS C'
  have hA_fix : A_fix.PolyBounded (Polynomial.C qA) := fun _ C' => by
    simpa only [Polynomial.eval_C] using hA C'
  have hbound := gCompSim_polyBounded hS_fix hA_fix κ C
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat,
    Polynomial.eval_C, gCompSimBound, gCompSim, S_fix, A_fix] using hbound

private theorem gAbsorbHybrid_withinCalls_at {κ qρ qZ : ℕ}
    {ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec}
    {test : GlobalTest n In Out
      (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)) GSpec}
    (hρ : ∀ C, (ρ κ C).IsBounded qρ) (hZ : gWithinCalls κ qZ test) :
    gWithinCalls κ (ucAbsorbBound qZ qρ) (gAbsorbHybridTest ρ test) := by
  let ρ_fix : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec := fun _ => ρ κ
  let Z_fix : GlobalEnvironment n In Out
      (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)) GSpec := fun _ _ => test.env κ test.aux
  have hρ_fix : ρ_fix.PolyBounded (Polynomial.C qρ) := fun _ C => by
    simpa only [Polynomial.eval_C] using hρ C
  have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hZ
  have hbound := gAbsorbHybrid_polyBounded test.corrupted hρ_fix hZ_fix κ test.aux
  dsimp only [gWithinCalls, gAbsorbHybridTest]
  simp only [ucAbsorbBound, eval_absorbPoly, Polynomial.eval_C] at hbound ⊢
  exact hbound

private theorem gHybridSim_isBounded_at {κ qS : ℕ}
    {S : GlobalAdversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) GSpec}
    (hS : ∀ C, (S κ C).IsBounded qS) :
    ∀ C, ((gHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S) κ C).IsBounded
      (qS + 1) := fun C => by
  let S_fix : GlobalAdversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) GSpec := fun _ => S κ
  have hS_fix : S_fix.PolyBounded (Polynomial.C qS) := fun _ C' => by
    simpa only [Polynomial.eval_C] using hS C'
  have hbound := gHybridSim_polyBounded (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
    hS_fix κ C
  simpa only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C, gHybridSim, S_fix] using
    hbound

/-! ### Direct concrete `Game.IndistinguishableWithin` GUC transfers and composition -/

/-- Concrete black-box dummy-to-general GUC compiler: in the statistical, call-bounded shared-`G`
port model (#6043, #11047), any concrete dummy-adversary simulator `S_D` of call budget `qD κ`
compiles via `gCompSim S_D A` to a simulator of call budget `gCompSimBound (qD κ) (qA κ)` for any
adversary `A` of call budget `qA κ`, with absorbed call budget `ucAbsorbBound qZ (qA κ)`. -/
theorem gCompSim_indistinguishableWithin {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {S_D : GlobalAdversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
      (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂) GSpec}
    {qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (gDummyGame G π) (gGame G φ S_D) gWithinCalls ε)
    (A : GlobalExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR GSpec)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    (∀ κ C, ((gCompSim S_D A) κ C).IsBounded (gCompSimBound (qD κ) (qA κ))) ∧
      Game.IndistinguishableWithin (gGame G π A) (gGame G φ (gCompSim S_D A))
        gWithinCalls (fun κ qZ => ε κ (ucAbsorbBound qZ (qA κ))) := by
  refine ⟨fun κ => gCompSim_isBounded_at (hSD κ) (hA κ), fun κ qZ test hZ => ?_⟩
  have hAbs : gWithinCalls κ (ucAbsorbBound qZ (qA κ)) (gAbsorbTest A test) :=
    gAbsorbAdversary_withinCalls_at (hA κ) hZ
  have hbound := hReal κ (ucAbsorbBound qZ (qA κ)) (gAbsorbTest A test) hAbs
  dsimp only [gGame, gDummyGame, gAbsorbTest] at hbound ⊢
  change gAdvantage G π φ (gDummyAdversary n _ _ GSpec) S_D test.corrupted
      (gAbsorbAdversary test.corrupted A test.env) κ test.aux ≤ _ at hbound
  rw [← gAdvantage_gCompSim] at hbound
  exact hbound

/-- Concrete single-session shared-setup EUC composition for dummy-adversary realizations: in the
statistical, call-bounded shared-`G` port model (#6043, #11047), replacing subroutine `π` by `φ`
inside a concrete hybrid protocol `ρ` (per-activation call budget `qρ κ`) yields `gHybridSim S_D` of
budget `qD κ + 1` and absorbed error `fun κ qZ => ε κ (ucAbsorbBound qZ (qρ κ))`. -/
theorem gCompose_dummy_indistinguishableWithin {G : GlobalSetup GSpec}
    {ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec}
    {π : GlobalProtocol n SubIn SubOut NQ₁ NR₁ GSpec}
    {φ : GlobalProtocol n SubIn SubOut NQ₂ NR₂ GSpec}
    {S_D : GlobalAdversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) GSpec}
    {qρ qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (gDummyGame G π) (gGame G φ S_D) gWithinCalls ε) :
    (∀ κ C, ((gHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        S_D) κ C).IsBounded (qD κ + 1)) ∧
      Game.IndistinguishableWithin (gDummyGame G (gCompose ρ π))
        (gGame G (gCompose ρ φ)
          (gHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S_D))
        gWithinCalls (fun κ qZ => ε κ (ucAbsorbBound qZ (qρ κ))) := by
  refine ⟨fun κ => gHybridSim_isBounded_at (hSD κ), fun κ qZ test hZ => ?_⟩
  have hAbs : gWithinCalls κ (ucAbsorbBound qZ (qρ κ)) (gAbsorbHybridTest ρ test) :=
    gAbsorbHybrid_withinCalls_at (hρ κ) hZ
  have hbound := hReal κ (ucAbsorbBound qZ (qρ κ)) (gAbsorbHybridTest ρ test) hAbs
  dsimp only [gGame, gDummyGame, gAbsorbHybridTest] at hbound ⊢
  change gAdvantage G π φ (gDummyAdversary n _ _ GSpec) S_D test.corrupted
      (gAbsorbHybrid test.corrupted ρ test.env) κ test.aux ≤ _ at hbound
  rw [← gAdvantage_gCompose] at hbound
  exact hbound

/-- Concrete single-session shared-setup EUC composition for arbitrary concrete adversaries `A` of
call budget `qA : ℕ → ℕ` and arbitrary dummy simulator budget `qD : ℕ → ℕ`: in the statistical,
call-bounded shared-`G` port model (#6043, #11047), `gCompSim (gHybridSim S_D) A` has budget
`gCompSimBound (qD κ + 1) (qA κ)` and error
`fun κ qZ => ε κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))`. -/
theorem gCompose_indistinguishableWithin {G : GlobalSetup GSpec}
    {ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec}
    {π : GlobalProtocol n SubIn SubOut NQ₁ NR₁ GSpec}
    {φ : GlobalProtocol n SubIn SubOut NQ₂ NR₂ GSpec}
    {S_D : GlobalAdversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) GSpec}
    {qρ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (gDummyGame G π) (gGame G φ S_D) gWithinCalls ε)
    (A : GlobalExecAdversary n In Out
      (NetQ ⊕ RoutedNetQ n SubIn NQ₁) (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR GSpec)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    let S_out := gCompSim (gHybridSim S_D) A
    (∀ κ C, (S_out κ C).IsBounded (gCompSimBound (qD κ + 1) (qA κ))) ∧
      Game.IndistinguishableWithin (gGame G (gCompose ρ π) A) (gGame G (gCompose ρ φ) S_out)
        gWithinCalls (fun κ qZ => ε κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))) :=
  have ⟨hHD, hIndD⟩ := gCompose_dummy_indistinguishableWithin hρ hSD hReal
  gCompSim_indistinguishableWithin hHD hIndD A hA

/-- General-to-general concrete single-session shared-setup EUC composition: starting from any
concrete emulation guarantee for `π` vs `φ` under `G` (with simulator overhead `g : ℕ → ℕ → ℕ`),
specializing to `gDummyAdversary` (`qA = 1`) yields concrete composition for every adversary `A` of
budget `qA : ℕ → ℕ` with simulator overhead `gCompSimBound (g κ 1 + 1) (qA κ)`. -/
theorem gCompose_of_gEmulates_indistinguishableWithin {G : GlobalSetup GSpec}
    {ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec}
    {π : GlobalProtocol n SubIn SubOut NQ₁ NR₁ GSpec}
    {φ : GlobalProtocol n SubIn SubOut NQ₂ NR₂ GSpec}
    {qρ : ℕ → ℕ} {g : ℕ → ℕ → ℕ} {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hReal : ∀ (SubAdvQ SubAdvR : Type)
        (A_sub : GlobalExecAdversary n SubIn SubOut NQ₁ NR₁ SubAdvQ SubAdvR GSpec)
        (qA_sub : ℕ → ℕ), (∀ κ C, (A_sub κ C).IsBounded (qA_sub κ)) →
        ∃ S_sub : GlobalExecAdversary n SubIn SubOut NQ₂ NR₂ SubAdvQ SubAdvR GSpec,
          (∀ κ C, (S_sub κ C).IsBounded (g κ (qA_sub κ))) ∧
            Game.IndistinguishableWithin (gGame G π A_sub) (gGame G φ S_sub) gWithinCalls
              (ε qA_sub))
    (A : GlobalExecAdversary n In Out
      (NetQ ⊕ RoutedNetQ n SubIn NQ₁) (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR GSpec)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    ∃ S_out : GlobalExecAdversary n In Out
        (NetQ ⊕ RoutedNetQ n SubIn NQ₂) (NetR ⊕ RoutedNetR SubOut NR₂) AdvQ AdvR GSpec,
      (∀ κ C, (S_out κ C).IsBounded (gCompSimBound (g κ 1 + 1) (qA κ))) ∧
        Game.IndistinguishableWithin (gGame G (gCompose ρ π) A) (gGame G (gCompose ρ φ) S_out)
          gWithinCalls
          (fun κ qZ => ε (fun _ => 1) κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))) := by
  have hDum : ∀ κ C, ((gDummyAdversary n (RoutedNetQ n SubIn NQ₁)
      (RoutedNetR SubOut NR₁) GSpec) κ C).IsBounded 1 := fun κ C => by
    simpa only [Polynomial.eval_one] using gDummyAdversary_polyBounded n _ _ GSpec κ C
  obtain ⟨S_D, hSD, hInd⟩ := hReal _ _ (gDummyAdversary n _ _ GSpec) (fun _ => 1) hDum
  have hRes := gCompose_indistinguishableWithin hρ hSD hInd A hA
  exact ⟨gCompSim (gHybridSim S_D) A, hRes.1, hRes.2⟩

/-! ### Compatibility bridges with `GEmulatesDummyWithin`, `GEmulatesWithin`, and `GEmulates` -/

/-- Every polynomial `GEmulatesDummyWithin` witness yields a concrete `Game.IndistinguishableWithin`
dummy-adversary statement under `gWithinCalls`. -/
theorem gEmulatesDummyWithin_to_game {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : GEmulatesDummyWithin G π φ pD ε) :
    ∃ S_D : GlobalAdversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
        (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂) GSpec,
      (∀ κ C, (S_D κ C).IsBounded (pD.eval κ)) ∧
        Game.IndistinguishableWithin (gDummyGame G π) (gGame G φ S_D) gWithinCalls
          (fun κ qZ => ε (Polynomial.C qZ) κ) := by
  obtain ⟨S_D, hS, hadv⟩ := h
  refine ⟨S_D, hS, fun κ qZ test hZ => ?_⟩
  let Z_fix : GlobalEnvironment n In Out (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁) GSpec :=
    fun _ _ => test.env κ test.aux
  have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hZ
  exact hadv test.corrupted Z_fix (Polynomial.C qZ) hZ_fix κ test.aux

/-- Lifting a concrete `Game.IndistinguishableWithin` dummy-adversary witness with polynomial
simulator budget `pD` back to `GEmulatesDummyWithin`. -/
theorem gEmulatesDummyWithin_of_game {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {S_D : GlobalAdversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
      (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂) GSpec}
    {pD : Polynomial ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hS : S_D.PolyBounded pD)
    (hInd : Game.IndistinguishableWithin (gDummyGame G π) (gGame G φ S_D) gWithinCalls ε) :
    GEmulatesDummyWithin G π φ pD (fun pZ κ => ε κ (pZ.eval κ)) :=
  ⟨S_D, hS, fun C Z pZ hZ κ z => hInd κ (pZ.eval κ) ⟨C, Z, z⟩ (by exact hZ κ z)⟩

/-- Lifting a concrete `Game.IndistinguishableWithin` dummy-adversary witness with polynomial
simulator budget and negligible error along polynomial schedules to asymptotic `GEmulatesDummy`. -/
theorem gEmulatesDummy_of_game {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {S_D : GlobalAdversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
      (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂) GSpec}
    {pD : Polynomial ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hS : S_D.PolyBounded pD)
    (hInd : Game.IndistinguishableWithin (gDummyGame G π) (gGame G φ S_D) gWithinCalls ε)
    (hε : ∀ pZ : Polynomial ℕ, Negligible (fun κ => ε κ (pZ.eval κ))) :
    GEmulatesDummy G π φ :=
  ⟨S_D, pD, hS, fun pZ => ⟨fun κ => ε κ (pZ.eval κ), hε pZ,
    fun C Z hZ κ z => hInd κ (pZ.eval κ) ⟨C, Z, z⟩ (by exact hZ κ z)⟩⟩

/-- Every polynomial `GEmulatesWithin` witness yields concrete `Game.IndistinguishableWithin`
simulation for every concrete adversary `A` of budget `qA : ℕ → ℕ`. -/
theorem gEmulatesWithin_to_game {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : GEmulatesWithin G π φ g ε)
    (A : GlobalExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR GSpec)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    ∃ S : GlobalExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR GSpec,
      (∀ κ C, (S κ C).IsBounded (g.eval (κ + qA κ))) ∧
        Game.IndistinguishableWithin (gGame G π A) (gGame G φ S) gWithinCalls
          (fun κ qZ => ε (Polynomial.C (qA κ)) (Polynomial.C qZ) κ) := by
  let ex (κ : ℕ) :=
    h AdvQ AdvR (fun _ => A κ) (Polynomial.C (qA κ))
      fun _ C' => by simpa only [Polynomial.eval_C] using hA κ C'
  refine ⟨fun κ C => (ex κ).choose κ C, fun κ C => ?_, fun κ qZ test hZ => ?_⟩
  · obtain ⟨pS, hS, hSim, _⟩ := (ex κ).choose_spec
    have hle : pS.eval κ ≤ g.eval (κ + qA κ) := by
      simpa only [Polynomial.eval_C] using hSim κ
    exact (hS κ C).mono hle
  · obtain ⟨_, _, _, hbound⟩ := (ex κ).choose_spec
    let Z_fix : GlobalEnvironment n In Out AdvQ AdvR GSpec := fun _ _ => test.env κ test.aux
    have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
      rw [Polynomial.eval_C]
      exact hZ
    exact hbound test.corrupted Z_fix (Polynomial.C qZ) hZ_fix κ test.aux

/-- Lifting any concrete `Game.IndistinguishableWithin` simulator family with overhead bounded by
`g.eval (κ + qA)` back to `GEmulatesWithin`. -/
theorem gEmulatesWithin_of_game {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {g : Polynomial ℕ} {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (h : ∀ (AdvQ AdvR : Type) (A : GlobalExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR GSpec)
      (qA : ℕ → ℕ), (∀ κ C, (A κ C).IsBounded (qA κ)) →
      ∃ S : GlobalExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR GSpec,
        (∀ κ C, (S κ C).IsBounded (g.eval (κ + qA κ))) ∧
          Game.IndistinguishableWithin (gGame G π A) (gGame G φ S) gWithinCalls (ε qA)) :
    GEmulatesWithin G π φ g (fun pA pZ κ => ε (fun κ' => pA.eval κ') κ (pZ.eval κ)) := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S, hS, hInd⟩ := h AdvQ AdvR A (fun κ => pA.eval κ) hA
  refine ⟨S, g.comp (Polynomial.X + pA), fun κ C => ?_, fun κ => ?_,
    fun C Z pZ hZ κ z => hInd κ (pZ.eval κ) ⟨C, Z, z⟩ (by exact hZ κ z)⟩
  · simpa only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] using hS κ C
  · simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, le_rfl]

/-- Lifting any concrete `Game.IndistinguishableWithin` simulator family with polynomial-preserving
overhead and negligible error along polynomial schedules to asymptotic `GEmulates`. -/
theorem gEmulates_of_game {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {simOverhead : ℕ → ℕ → ℕ} {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (h : ∀ (AdvQ AdvR : Type) (A : GlobalExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR GSpec)
      (qA : ℕ → ℕ), (∀ κ C, (A κ C).IsBounded (qA κ)) →
      ∃ S : GlobalExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR GSpec,
        (∀ κ C, (S κ C).IsBounded (simOverhead κ (qA κ))) ∧
          Game.IndistinguishableWithin (gGame G π A) (gGame G φ S) gWithinCalls (ε qA))
    (hpoly : ∀ pA : Polynomial ℕ, ∃ pS : Polynomial ℕ, ∀ κ, simOverhead κ (pA.eval κ) ≤ pS.eval κ)
    (hε : ∀ pA pZ : Polynomial ℕ, Negligible (fun κ => ε (fun κ' => pA.eval κ') κ (pZ.eval κ))) :
    GEmulates G π φ := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S, hS, hInd⟩ := h AdvQ AdvR A (fun κ => pA.eval κ) hA
  obtain ⟨pS, hpS⟩ := hpoly pA
  exact ⟨S, pS, fun κ C => (hS κ C).mono (hpS κ),
    fun pZ => ⟨fun κ => ε (fun κ' => pA.eval κ') κ (pZ.eval κ), hε pA pZ,
      fun C Z hZ κ z => hInd κ (pZ.eval κ) ⟨C, Z, z⟩ (by exact hZ κ z)⟩⟩

/-! ### Concrete `1 / 2` global-vs-local non-programmability separation -/

private def coinDistinguisherTest {AdvQ AdvR : Type} :
    GlobalTest 1 Unit Bool AdvQ AdvR (netSpec Unit Bool) :=
  ⟨∅, coinDistinguisherEnv, []⟩

private theorem coinDistinguisherTest_withinCalls {AdvQ AdvR : Type} (κ : ℕ) :
    gWithinCalls κ 2 (coinDistinguisherTest :
      GlobalTest 1 Unit Bool AdvQ AdvR (netSpec Unit Bool)) :=
  ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query _)).mono (by omega)

/-- **Concrete global-setup non-programmability lower bound (`1 / 2`):** against shared `coinSetup`,
no simulator `S` (even computationally and call-unbounded) can make
`(coinReaderProto, gDummyAdversary)` `Game.IndistinguishableWithin`-indistinguishable from
`(indepCoinFunc.toGlobalProtocol, S)` with
concrete error strictly below `1 / 2` at call budget `qZ = 2`. -/
theorem not_gIndistinguishableWithin_coinSetup
    (S : GlobalExecAdversary 1 Unit Bool Unit Unit
      (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) (netSpec Unit Bool))
    {ε : ℕ → ℕ → ℝ≥0} (κ : ℕ) (hε : ε κ 2 < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (gDummyGame coinSetup coinReaderProto)
      (gGame coinSetup indepCoinFunc.toGlobalProtocol S) gWithinCalls ε := by
  intro hInd
  have hle := hInd κ 2 coinDistinguisherTest (coinDistinguisherTest_withinCalls κ)
  have hEq : Game.advantage
      (gDummyGame coinSetup coinReaderProto coinDistinguisherTest κ)
      (gGame coinSetup indepCoinFunc.toGlobalProtocol S coinDistinguisherTest κ) =
      gAdvantage coinSetup coinReaderProto indepCoinFunc.toGlobalProtocol
        (gDummyAdversary 1 _ _ _) S ∅ coinDistinguisherEnv κ [] := rfl
  rw [hEq, gAdvantage_coinSetup_eq_half] at hle
  exact not_lt_of_ge hle hε

/-- **Local private setup (`0`-error positive contrast):** closing `coinSetup` locally makes
`localCoinProto` concretely `Game.IndistinguishableWithin`-indistinguishable from
`indepCoinFunc.toProtocol` against self-simulation `S = A` (preserving exact budget `qA κ`) with
error `0` over arbitrary resource predicate `Within : ℕ → Resource → UCTest 1 Unit Bool AdvQ AdvR →
Prop`. -/
theorem localCoinProto_concrete_indistinguishableWithin
    {AdvQ AdvR : Type} (A : ExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR)
    {Resource : Type*} (Within : ℕ → Resource → UCTest 1 Unit Bool AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (ucGame localCoinProto A) (ucGame indepCoinFunc.toProtocol A) Within (fun _ _ => 0) :=
  fun κ _ test _ => by
    simp only [ucGame, eval_exec_localCoinProto, Game.advantage_self, le_rfl]

end Cslib.Crypto.Protocols.UC
