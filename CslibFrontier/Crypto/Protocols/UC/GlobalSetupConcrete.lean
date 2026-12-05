/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup

/-!
# Concrete-security (`Game.IndistinguishableWithin`) global-setup UC emulation and composition

This module recasts global-setup universal composition (GUC / EUC) in the library's
call-bounded shared-setup model (`CslibFrontier.Crypto.Protocols.UC.GlobalSetup`) directly in
terms of `Game.IndistinguishableWithin`, using explicit concrete query budgets (`ℕ → ℕ`, without
requiring `Polynomial` bounds) and explicit concrete distinguishing error surfaces (`ℕ → ℕ → ℝ≥0`).

All theorems hold in this library's call-bounded (computationally unbounded), fixed-`n`-party,
static-corruption shared-`GSpec` port model (`GEmulatesWithin`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.GlobalTest`: concrete GUC distinguisher bundle
  `(corrupted, env, aux)`.
* `Cslib.Crypto.Protocols.UC.gWithinQueries`: concrete environment query-budget predicate.
* `Cslib.Crypto.Protocols.UC.gGame`, `Cslib.Crypto.Protocols.UC.gDummyGame`: `Game` adapters for
  global-setup UC execution.
* `Cslib.Crypto.Protocols.UC.gAbsorbBound`, `Cslib.Crypto.Protocols.UC.gCompSimBound`,
  `Cslib.Crypto.Protocols.UC.gComposeBound`: explicit non-polynomial concrete call-overhead helpers.
* `Cslib.Crypto.Protocols.UC.GEmulatesDummyConcrete`: concrete `Game.IndistinguishableWithin`-based
  dummy-adversary GUC emulation.
* `Cslib.Crypto.Protocols.UC.GEmulatesConcrete`, `Cslib.Crypto.Protocols.UC.GRealizesConcrete`:
  concrete `Game.IndistinguishableWithin`-based GUC emulation and functionality realization.
* `Cslib.Crypto.Protocols.UC.coinDistinguisherTest`: concrete distinguisher witness witnessing
  `1 / 2` advantage against `coinSetup`.

## Main results

* `Cslib.Crypto.Protocols.UC.GEmulatesDummyConcrete.gEmulatesConcrete`,
  `Cslib.Crypto.Protocols.UC.GEmulatesConcrete.gEmulatesDummyConcrete`: concrete GUC dummy-adversary
  completeness (with zero extra distinguishing error).
* `Cslib.Crypto.Protocols.UC.GEmulatesConcrete.refl`,
  `Cslib.Crypto.Protocols.UC.GEmulatesConcrete.trans`: concrete GUC reflexivity and transitivity.
* `Cslib.Crypto.Protocols.UC.GEmulatesDummyConcrete.compose`,
  `Cslib.Crypto.Protocols.UC.GEmulatesConcrete.compose`,
  `Cslib.Crypto.Protocols.UC.GRealizesConcrete.compose_trans`: single-session shared-setup EUC
  composition with explicit absorbed-environment query overhead.
* `Cslib.Crypto.Protocols.UC.GEmulatesDummyWithin.toConcrete`,
  `Cslib.Crypto.Protocols.UC.GEmulatesDummyConcrete.toWithin`,
  `Cslib.Crypto.Protocols.UC.GEmulatesWithin.toConcrete`,
  `Cslib.Crypto.Protocols.UC.GEmulatesConcrete.toWithin`,
  `Cslib.Crypto.Protocols.UC.GEmulatesConcrete.gEmulates`: bridges with polynomial
  `GEmulatesDummyWithin`, `GEmulatesWithin`, and asymptotic `GEmulates`.
* `Cslib.Crypto.Protocols.UC.not_gRealizesConcrete_coinSetup`,
  `Cslib.Crypto.Protocols.UC.localCoinProto_concrete_indistinguishableWithin`: concrete `1 / 2`
  global-vs-local non-programmability separation against `coinSetup`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open scoped NNReal

variable {ιG : Type} {GSpec : ιG → Type}
variable {n : ℕ} {In Out NetQ NetR NetQ₁ NetR₁ NetQ₂ NetR₂ NetQ₃ NetR₃ : Type}
variable {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ BackQ BackR AdvQ AdvR : Type}

/-! ### Concrete GUC game adapters and resource helpers -/

/-- A concrete global-setup UC distinguisher bundle fixing the corruption set, global-setup
environment, and auxiliary input. -/
structure GlobalTest (n : ℕ) (In Out AdvQ AdvR : Type) {ιG : Type} (GSpec : ιG → Type) :
    Type 1 where
  /-- Static corruption set `C`. -/
  corrupted : Finset (Fin n)
  /-- Interactive environment querying `(execSpec, GSpec)`. -/
  env : GlobalEnvironment n In Out AdvQ AdvR GSpec
  /-- Auxiliary input string passed to `env`. -/
  aux : List Bool

/-- Concrete query-budget predicate on `GlobalTest`: at security parameter `κ`,
`test.env κ test.aux` makes at most `qZ` oracle calls. -/
@[expose] def gWithinQueries (κ qZ : ℕ) (test : GlobalTest n In Out AdvQ AdvR GSpec) : Prop :=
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

/-- Explicit absorbed-environment query budget `qA + 1 + qZ * (qA + 2)` matching
`eval_absorbPoly`. -/
@[expose] def gAbsorbBound (qZ qA : ℕ) : ℕ :=
  qA + 1 + qZ * (qA + 2)

/-- Explicit black-box simulator query overhead `qA * (qD + 2) + (qD + 1)` matching
`gCompSim_polyBounded`. -/
@[expose] def gCompSimBound (qD qA : ℕ) : ℕ :=
  qA * (qD + 2) + (qD + 1)

/-- Explicit composed-protocol query overhead `(qρ + 1) * (qσ + 2) + (qσ + 1)` matching
`gCompose_polyBounded`. -/
@[expose] def gComposeBound (qρ qσ : ℕ) : ℕ :=
  (qρ + 1) * (qσ + 2) + (qσ + 1)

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

private theorem gAbsorbAdversary_withinQueries_at {κ qA qZ : ℕ}
    {A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec}
    {test : GlobalTest n In Out AdvQ AdvR GSpec}
    (hA : ∀ C, (A κ C).IsBounded qA) (hZ : gWithinQueries κ qZ test) :
    gWithinQueries κ (gAbsorbBound qZ qA) (gAbsorbTest A test) := by
  let A_fix : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec := fun _ => A κ
  let Z_fix : GlobalEnvironment n In Out AdvQ AdvR GSpec := fun _ _ => test.env κ test.aux
  have hA_fix : A_fix.PolyBounded (Polynomial.C qA) := fun _ C => by
    simpa only [Polynomial.eval_C] using hA C
  have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hZ
  have hbound := gAbsorbAdversary_polyBounded test.corrupted hA_fix hZ_fix κ test.aux
  dsimp only [gWithinQueries, gAbsorbTest]
  simp only [eval_absorbPoly, Polynomial.eval_C] at hbound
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

private theorem gAbsorbHybrid_withinQueries_at {κ qρ qZ : ℕ}
    {ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec}
    {test : GlobalTest n In Out
      (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)) GSpec}
    (hρ : ∀ C, (ρ κ C).IsBounded qρ) (hZ : gWithinQueries κ qZ test) :
    gWithinQueries κ (gAbsorbBound qZ qρ) (gAbsorbHybridTest ρ test) := by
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
  dsimp only [gWithinQueries, gAbsorbHybridTest]
  simp only [eval_absorbPoly, Polynomial.eval_C] at hbound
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

/-- Concrete per-activation query preservation for `gCompose ρ σ` at every `κ`. -/
theorem gCompose_isBounded_at {κ qρ qσ : ℕ}
    {ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec}
    {σ : GlobalProtocol n SubIn SubOut NQ₁ NR₁ GSpec}
    (hρ : ∀ C, (ρ κ C).IsBounded qρ) (hσ : ∀ C, (σ κ C).IsBounded qσ) :
    ∀ C, ((gCompose ρ σ) κ C).IsBounded (gComposeBound qρ qσ) := fun C => by
  let ρ_fix : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec := fun _ => ρ κ
  let σ_fix : GlobalProtocol n SubIn SubOut NQ₁ NR₁ GSpec := fun _ => σ κ
  have hρ_fix : ρ_fix.PolyBounded (Polynomial.C qρ) := fun _ C' => by
    simpa only [Polynomial.eval_C] using hρ C'
  have hσ_fix : σ_fix.PolyBounded (Polynomial.C qσ) := fun _ C' => by
    simpa only [Polynomial.eval_C] using hσ C'
  have hbound := gCompose_polyBounded hρ_fix hσ_fix κ C
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat,
    Polynomial.eval_C, gComposeBound, gCompose, ρ_fix, σ_fix] using hbound

/-! ### Concrete `Game.IndistinguishableWithin` GUC emulation predicates -/

/-- Concrete `Game.IndistinguishableWithin`-based GUC dummy-adversary emulation: there exists a
simulator `S_D` of concrete per-activation call budget `qD κ` such that every concrete
`GlobalTest` making at most `qZ` calls distinguishes `(π, gDummyAdversary)` from `(φ, S_D)` with
advantage at most `ε κ qZ`, while all participants share `G`. -/
@[expose] def GEmulatesDummyConcrete (G : GlobalSetup GSpec)
    (π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec)
    (φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec)
    (qD : ℕ → ℕ) (ε : ℕ → ℕ → ℝ≥0) : Prop :=
  ∃ S_D : GlobalAdversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
      (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂) GSpec,
    (∀ κ C, (S_D κ C).IsBounded (qD κ)) ∧
      Game.IndistinguishableWithin (gDummyGame G π) (gGame G φ S_D) gWithinQueries ε

/-- Concrete `Game.IndistinguishableWithin`-based GUC emulation: every adversary `A` of concrete
per-activation call budget `qA κ` admits a simulator `S` of concrete budget `simOverhead κ (qA κ)`
such that every concrete `GlobalTest` making at most `qZ` calls distinguishes `(π, A)` from
`(φ, S)` with advantage at most `ε qA κ qZ`, while all participants share `G`. -/
@[expose] def GEmulatesConcrete (G : GlobalSetup GSpec)
    (π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec)
    (φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec)
    (simOverhead : ℕ → ℕ → ℕ) (ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ (AdvQ AdvR : Type) (A : GlobalExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR GSpec)
    (qA : ℕ → ℕ), (∀ κ C, (A κ C).IsBounded (qA κ)) →
    ∃ S : GlobalExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR GSpec,
      (∀ κ C, (S κ C).IsBounded (simOverhead κ (qA κ))) ∧
        Game.IndistinguishableWithin (gGame G π A) (gGame G φ S) gWithinQueries (ε qA)

/-- Concrete `Game.IndistinguishableWithin`-based GUC realization of an ideal functionality `F`. -/
abbrev GRealizesConcrete (G : GlobalSetup GSpec)
    (π : GlobalProtocol n In Out NetQ NetR GSpec)
    (F : IdealFunctionality n In Out BackQ BackR)
    (simOverhead : ℕ → ℕ → ℕ) (ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0) : Prop :=
  GEmulatesConcrete G π F.toGlobalProtocol simOverhead ε

namespace GEmulatesDummyConcrete

/-- Weakening the concrete dummy-adversary simulator budget or error preserves
`GEmulatesDummyConcrete`. -/
theorem mono {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {qD qD' : ℕ → ℕ} {ε ε' : ℕ → ℕ → ℝ≥0}
    (h : GEmulatesDummyConcrete G π φ qD ε)
    (hq : ∀ κ, qD κ ≤ qD' κ) (hε : ∀ κ qZ, ε κ qZ ≤ ε' κ qZ) :
    GEmulatesDummyConcrete G π φ qD' ε' := by
  obtain ⟨S_D, hS, hInd⟩ := h
  exact ⟨S_D, fun κ C => (hS κ C).mono (hq κ), hInd.mono hε⟩

/-- Every global-setup protocol dummy-emulates itself concretely with zero error and overhead `1`.
-/
theorem refl (G : GlobalSetup GSpec) (π : GlobalProtocol n In Out NetQ NetR GSpec) :
    GEmulatesDummyConcrete G π π (fun _ => 1) (fun _ _ => 0) :=
  ⟨gDummyAdversary n _ _ GSpec,
    fun κ C => by
      simpa only [Polynomial.eval_one] using gDummyAdversary_polyBounded n _ _ GSpec κ C,
    Game.IndistinguishableWithin.refl _ _⟩

end GEmulatesDummyConcrete

namespace GEmulatesConcrete

/-- Weakening the concrete simulator overhead or error preserves `GEmulatesConcrete`. -/
theorem mono {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {g g' : ℕ → ℕ → ℕ} {ε ε' : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (h : GEmulatesConcrete G π φ g ε)
    (hg : ∀ κ qA, g κ qA ≤ g' κ qA) (hε : ∀ qA κ qZ, ε qA κ qZ ≤ ε' qA κ qZ) :
    GEmulatesConcrete G π φ g' ε' := by
  intro AdvQ AdvR A qA hA
  obtain ⟨S, hS, hInd⟩ := h AdvQ AdvR A qA hA
  exact ⟨S, fun κ C => (hS κ C).mono (hg κ (qA κ)), hInd.mono (hε qA)⟩

/-- Every global-setup protocol emulates itself concretely with zero error and identity overhead. -/
theorem refl (G : GlobalSetup GSpec) (π : GlobalProtocol n In Out NetQ NetR GSpec) :
    GEmulatesConcrete G π π (fun _ qA => qA) (fun _ _ _ => 0) :=
  fun _ _ A _ hA => ⟨A, hA, Game.IndistinguishableWithin.refl _ _⟩

/-- Transitivity of concrete GUC emulation via `Game.IndistinguishableWithin.trans`: error surfaces
add unconditionally, evaluating the second overhead and error at `fun κ => g₁₂ κ (qA κ)`. -/
theorem trans {G : GlobalSetup GSpec}
    {π₁ : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {π₂ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {π₃ : GlobalProtocol n In Out NetQ₃ NetR₃ GSpec}
    {g₁₂ g₂₃ : ℕ → ℕ → ℕ} {ε₁₂ ε₂₃ : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (h₁₂ : GEmulatesConcrete G π₁ π₂ g₁₂ ε₁₂)
    (h₂₃ : GEmulatesConcrete G π₂ π₃ g₂₃ ε₂₃) :
    GEmulatesConcrete G π₁ π₃ (fun κ qA => g₂₃ κ (g₁₂ κ qA))
      (fun qA κ qZ => ε₁₂ qA κ qZ + ε₂₃ (fun κ' => g₁₂ κ' (qA κ')) κ qZ) := by
  intro AdvQ AdvR A qA hA
  obtain ⟨S₂, hS₂, hInd₁₂⟩ := h₁₂ AdvQ AdvR A qA hA
  obtain ⟨S₃, hS₃, hInd₂₃⟩ := h₂₃ AdvQ AdvR S₂ (fun κ => g₁₂ κ (qA κ)) hS₂
  exact ⟨S₃, hS₃, hInd₁₂.trans hInd₂₃⟩

end GEmulatesConcrete

/-! ### Dummy-adversary completeness (`GEmulatesDummyConcrete ↔ GEmulatesConcrete`) -/

/-- Dummy-adversary completeness (sufficiency): a concrete dummy-adversary simulator of budget `qD`
yields concrete GUC emulation for every concrete adversary via `gCompSim`, with zero extra error and
absorbed environment budget `gAbsorbBound qZ (qA κ)`. -/
theorem GEmulatesDummyConcrete.gEmulatesConcrete {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (h : GEmulatesDummyConcrete G π φ qD ε) :
    GEmulatesConcrete G π φ (fun κ qA => gCompSimBound (qD κ) qA)
      (fun qA κ qZ => ε κ (gAbsorbBound qZ (qA κ))) := by
  obtain ⟨S_D, hSD, hInd⟩ := h
  intro AdvQ AdvR A qA hA
  refine ⟨gCompSim S_D A, fun κ => gCompSim_isBounded_at (hSD κ) (hA κ), fun κ qZ test hZ => ?_⟩
  have hAbs : gWithinQueries κ (gAbsorbBound qZ (qA κ)) (gAbsorbTest A test) :=
    gAbsorbAdversary_withinQueries_at (hA κ) hZ
  have hbound := hInd κ (gAbsorbBound qZ (qA κ)) (gAbsorbTest A test) hAbs
  dsimp only [gGame, gDummyGame, gAbsorbTest] at hbound ⊢
  change gAdvantage G π φ (gDummyAdversary n _ _ GSpec) S_D test.corrupted
      (gAbsorbAdversary test.corrupted A test.env) κ test.aux ≤ _ at hbound
  rw [← gAdvantage_gCompSim] at hbound
  exact hbound

/-- Dummy-adversary completeness (necessity): specializing concrete GUC emulation to
`gDummyAdversary` (`qA := fun _ => 1`) extracts a concrete dummy-adversary simulator with budget
`fun κ => simOverhead κ 1`. -/
theorem GEmulatesConcrete.gEmulatesDummyConcrete {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {simOverhead : ℕ → ℕ → ℕ} {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (h : GEmulatesConcrete G π φ simOverhead ε) :
    GEmulatesDummyConcrete G π φ (fun κ => simOverhead κ 1) (ε (fun _ => 1)) := by
  have hDum : ∀ κ C, ((gDummyAdversary n (RoutedNetQ n In NetQ₁)
      (RoutedNetR Out NetR₁) GSpec) κ C).IsBounded 1 := fun κ C => by
    simpa only [Polynomial.eval_one] using gDummyAdversary_polyBounded n _ _ GSpec κ C
  exact h _ _ (gDummyAdversary n _ _ GSpec) (fun _ => 1) hDum

/-! ### Concrete single-session shared-setup EUC composition -/

/-- Shared-setup composition for `GEmulatesDummyConcrete`: replacing subroutine `π` by `φ` inside
a concrete hybrid protocol `ρ` (with per-activation budget `qρ κ`) yields concrete dummy-adversary
GUC emulation for `gCompose ρ π` vs `gCompose ρ φ` with simulator budget `qD κ + 1` and error
evaluated at `gAbsorbBound qZ (qρ κ)`. -/
theorem GEmulatesDummyConcrete.compose {G : GlobalSetup GSpec}
    {ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec}
    {π : GlobalProtocol n SubIn SubOut NQ₁ NR₁ GSpec}
    {φ : GlobalProtocol n SubIn SubOut NQ₂ NR₂ GSpec}
    {qρ qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (h : GEmulatesDummyConcrete G π φ qD ε) :
    GEmulatesDummyConcrete G (gCompose ρ π) (gCompose ρ φ) (fun κ => qD κ + 1)
      (fun κ qZ => ε κ (gAbsorbBound qZ (qρ κ))) := by
  obtain ⟨S_D, hSD, hInd⟩ := h
  refine ⟨gHybridSim S_D, fun κ => gHybridSim_isBounded_at (hSD κ), fun κ qZ test hZ => ?_⟩
  have hAbs : gWithinQueries κ (gAbsorbBound qZ (qρ κ)) (gAbsorbHybridTest ρ test) :=
    gAbsorbHybrid_withinQueries_at (hρ κ) hZ
  have hbound := hInd κ (gAbsorbBound qZ (qρ κ)) (gAbsorbHybridTest ρ test) hAbs
  dsimp only [gGame, gDummyGame, gAbsorbHybridTest] at hbound ⊢
  change gAdvantage G π φ (gDummyAdversary n _ _ GSpec) S_D test.corrupted
      (gAbsorbHybrid test.corrupted ρ test.env) κ test.aux ≤ _ at hbound
  rw [← gAdvantage_gCompose] at hbound
  exact hbound

/-- Shared-setup composition for `GEmulatesConcrete`: replacing subroutine `π` by `φ` inside a
concrete hybrid protocol `ρ` (budget `qρ κ`) preserves `GEmulatesConcrete` with explicit concrete
simulator overhead `gCompSimBound (simOverhead κ 1 + 1)` and tight error at `qA = 1` and twice-
absorbed environment budget `gAbsorbBound (gAbsorbBound qZ qA) (qρ κ)`. -/
theorem GEmulatesConcrete.compose {G : GlobalSetup GSpec}
    {ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec}
    {π : GlobalProtocol n SubIn SubOut NQ₁ NR₁ GSpec}
    {φ : GlobalProtocol n SubIn SubOut NQ₂ NR₂ GSpec}
    {qρ : ℕ → ℕ} {simOverhead : ℕ → ℕ → ℕ} {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (h : GEmulatesConcrete G π φ simOverhead ε) :
    GEmulatesConcrete G (gCompose ρ π) (gCompose ρ φ)
      (fun κ qA => gCompSimBound (simOverhead κ 1 + 1) qA)
      (fun qA κ qZ => ε (fun _ => 1) κ (gAbsorbBound (gAbsorbBound qZ (qA κ)) (qρ κ))) :=
  (h.gEmulatesDummyConcrete.compose hρ).gEmulatesConcrete

/-- Substituting an ideal functionality `F` by a concrete GUC realization `π` inside `gCompose ρ`.
-/
theorem GRealizesConcrete.compose {G : GlobalSetup GSpec}
    {ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec}
    {π : GlobalProtocol n SubIn SubOut NQ₁ NR₁ GSpec}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {qρ : ℕ → ℕ} {simOverhead : ℕ → ℕ → ℕ} {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (h : GRealizesConcrete G π F simOverhead ε) :
    GEmulatesConcrete G (gCompose ρ π) (gCompose ρ F.toGlobalProtocol)
      (fun κ qA => gCompSimBound (simOverhead κ 1 + 1) qA)
      (fun qA κ qZ => ε (fun _ => 1) κ (gAbsorbBound (gAbsorbBound qZ (qA κ)) (qρ κ))) :=
  GEmulatesConcrete.compose hρ h

/-- Modular protocol composition for `GRealizesConcrete`: if `π` concretely GUC-realizes `F` and
`gCompose ρ F.toGlobalProtocol` concretely GUC-realizes `I`, then `gCompose ρ π` concretely
GUC-realizes `I` with additive concrete errors. -/
theorem GRealizesConcrete.compose_trans {G : GlobalSetup GSpec}
    {ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec}
    {π : GlobalProtocol n SubIn SubOut NQ₁ NR₁ GSpec}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {I : IdealFunctionality n In Out NQ₂ NR₂}
    {qρ : ℕ → ℕ} {gπ gI : ℕ → ℕ → ℕ} {επ εI : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hπ : GRealizesConcrete G π F gπ επ)
    (hρI : GRealizesConcrete G (gCompose ρ F.toGlobalProtocol) I gI εI) :
    GRealizesConcrete G (gCompose ρ π) I
      (fun κ qA => gI κ (gCompSimBound (gπ κ 1 + 1) qA))
      (fun qA κ qZ => επ (fun _ => 1) κ (gAbsorbBound (gAbsorbBound qZ (qA κ)) (qρ κ)) +
        εI (fun κ' => gCompSimBound (gπ κ' 1 + 1) (qA κ')) κ qZ) :=
  (hπ.compose hρ).trans hρI

/-! ### Compatibility bridges with `GEmulatesDummyWithin`, `GEmulatesWithin`, and `GEmulates` -/

/-- Every polynomial `GEmulatesDummyWithin` witness yields `GEmulatesDummyConcrete` directly via
constant polynomials `Polynomial.C qZ`. -/
theorem GEmulatesDummyWithin.toConcrete {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : GEmulatesDummyWithin G π φ pD ε) :
    GEmulatesDummyConcrete G π φ (fun κ => pD.eval κ) (fun κ qZ => ε (Polynomial.C qZ) κ) := by
  obtain ⟨S_D, hS, hadv⟩ := h
  refine ⟨S_D, hS, fun κ qZ test hZ => ?_⟩
  let Z_fix : GlobalEnvironment n In Out (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁) GSpec :=
    fun _ _ => test.env κ test.aux
  have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hZ
  exact hadv test.corrupted Z_fix (Polynomial.C qZ) hZ_fix κ test.aux

/-- Every `GEmulatesDummyConcrete` witness with a polynomial simulator budget `pD` yields
`GEmulatesDummyWithin` with error `fun pZ κ => ε κ (pZ.eval κ)`. -/
theorem GEmulatesDummyConcrete.toWithin {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {pD : Polynomial ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (h : GEmulatesDummyConcrete G π φ (fun κ => pD.eval κ) ε) :
    GEmulatesDummyWithin G π φ pD (fun pZ κ => ε κ (pZ.eval κ)) := by
  obtain ⟨S_D, hS, hInd⟩ := h
  exact ⟨S_D, hS, fun C Z pZ hZ κ z => hInd κ (pZ.eval κ) ⟨C, Z, z⟩ (by exact hZ κ z)⟩

/-- Every polynomial `GEmulatesWithin` witness yields `GEmulatesConcrete` directly via constant
polynomials `Polynomial.C (qA κ)` and `Polynomial.C qZ`. -/
theorem GEmulatesWithin.toConcrete {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : GEmulatesWithin G π φ g ε) :
    GEmulatesConcrete G π φ (fun κ qA => g.eval (κ + qA))
      (fun qA κ qZ => ε (Polynomial.C (qA κ)) (Polynomial.C qZ) κ) := by
  intro AdvQ AdvR A qA hA
  refine ⟨fun κ C =>
      (h AdvQ AdvR (fun _ => A κ) (Polynomial.C (qA κ))
        (fun _ C' => by simpa only [Polynomial.eval_C] using hA κ C')).choose κ C,
    fun κ C => ?_, fun κ qZ test hZ => ?_⟩
  · have hadv := (h AdvQ AdvR (fun _ => A κ) (Polynomial.C (qA κ))
      (fun _ C' => by simpa only [Polynomial.eval_C] using hA κ C')).choose_spec
    obtain ⟨pS, hS, hSim, _⟩ := hadv
    have hle : pS.eval κ ≤ g.eval (κ + qA κ) := by
      simpa only [Polynomial.eval_C] using hSim κ
    exact (hS κ C).mono hle
  · have hadv := (h AdvQ AdvR (fun _ => A κ) (Polynomial.C (qA κ))
      (fun _ C' => by simpa only [Polynomial.eval_C] using hA κ C')).choose_spec
    obtain ⟨_, _, _, hbound⟩ := hadv
    let Z_fix : GlobalEnvironment n In Out AdvQ AdvR GSpec := fun _ _ => test.env κ test.aux
    have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
      rw [Polynomial.eval_C]
      exact hZ
    exact hbound test.corrupted Z_fix (Polynomial.C qZ) hZ_fix κ test.aux

/-- Every `GEmulatesConcrete` witness with overhead bounded by `g.eval (κ + qA)` yields
`GEmulatesWithin`. -/
theorem GEmulatesConcrete.toWithin {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {g : Polynomial ℕ} {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (h : GEmulatesConcrete G π φ (fun κ qA => g.eval (κ + qA)) ε) :
    GEmulatesWithin G π φ g (fun pA pZ κ => ε (fun κ' => pA.eval κ') κ (pZ.eval κ)) := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S, hS, hInd⟩ := h AdvQ AdvR A (fun κ => pA.eval κ) hA
  refine ⟨S, g.comp (Polynomial.X + pA), fun κ C => ?_, fun κ => ?_,
    fun C Z pZ hZ κ z => hInd κ (pZ.eval κ) ⟨C, Z, z⟩ (by exact hZ κ z)⟩
  · simpa only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] using hS κ C
  · simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, le_rfl]

/-- Every `GEmulatesDummyConcrete` witness whose simulator budget is bounded by a polynomial `pD`
and whose error is negligible along every polynomial environment budget implies asymptotic
`GEmulatesDummy`. -/
theorem GEmulatesDummyConcrete.gEmulatesDummy {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {pD : Polynomial ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (h : GEmulatesDummyConcrete G π φ (fun κ => pD.eval κ) ε)
    (hε : ∀ pZ : Polynomial ℕ, Negligible (fun κ => ε κ (pZ.eval κ))) :
    GEmulatesDummy G π φ := by
  obtain ⟨S_D, hS, hInd⟩ := h
  exact ⟨S_D, pD, hS, fun pZ => ⟨fun κ => ε κ (pZ.eval κ), hε pZ,
    fun C Z hZ κ z => hInd κ (pZ.eval κ) ⟨C, Z, z⟩ (by exact hZ κ z)⟩⟩

/-- Every `GEmulatesConcrete` witness whose concrete simulator overhead preserves polynomial
budgets and whose error is negligible along every polynomial adversary and environment schedule
implies asymptotic `GEmulates`. -/
theorem GEmulatesConcrete.gEmulates {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {simOverhead : ℕ → ℕ → ℕ} {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (h : GEmulatesConcrete G π φ simOverhead ε)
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

/-- Concrete `GlobalTest` bundling `coinDistinguisherEnv` (`∅` corrupted, `aux := []`). -/
@[expose] def coinDistinguisherTest {AdvQ AdvR : Type} :
    GlobalTest 1 Unit Bool AdvQ AdvR (netSpec Unit Bool) :=
  ⟨∅, coinDistinguisherEnv, []⟩

/-- `coinDistinguisherTest` makes at most `2` oracle calls at every security parameter `κ`. -/
theorem coinDistinguisherTest_withinQueries {AdvQ AdvR : Type} (κ : ℕ) :
    gWithinQueries κ 2 (coinDistinguisherTest :
      GlobalTest 1 Unit Bool AdvQ AdvR (netSpec Unit Bool)) := by
  have h : (coinDistinguisherEnv :
      GlobalEnvironment 1 Unit Bool AdvQ AdvR (netSpec Unit Bool)).PolyBounded 2 := fun _ _ => by
    rw [Polynomial.eval_ofNat]
    refine ((OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query _)).mono (by omega)
  have h2 := h κ []
  rw [Polynomial.eval_ofNat] at h2
  exact h2

/-- **Concrete global-setup non-programmability lower bound (`1 / 2`):** against `coinSetup`,
no simulator `S` can GUC-realize `indepCoinFunc` by `coinReaderProto` with concrete error strictly
below `1 / 2` at adversary budget `qA = 1` and distinguisher query budget `qZ = 2`. -/
theorem not_gRealizesConcrete_coinSetup
    (simOverhead : ℕ → ℕ → ℕ) (ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hε : ε (fun _ => 1) κ 2 < 1 / 2) :
    ¬ GRealizesConcrete coinSetup coinReaderProto indepCoinFunc simOverhead ε := by
  intro h
  have hDum : ∀ κ' C, ((gDummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
      (netSpec Unit Bool)) κ' C).IsBounded 1 := fun κ' C => by
    simpa only [Polynomial.eval_one] using
      gDummyAdversary_polyBounded 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
        (netSpec Unit Bool) κ' C
  obtain ⟨S, _, hInd⟩ := h _ _ (gDummyAdversary 1 _ _ _) (fun _ => 1) hDum
  have hle := hInd κ 2 coinDistinguisherTest (coinDistinguisherTest_withinQueries κ)
  have hEq : Game.advantage
      (gGame coinSetup coinReaderProto (gDummyAdversary 1 _ _ _) coinDistinguisherTest κ)
      (gGame coinSetup indepCoinFunc.toGlobalProtocol S coinDistinguisherTest κ) =
      gAdvantage coinSetup coinReaderProto indepCoinFunc.toGlobalProtocol
        (gDummyAdversary 1 _ _ _) S ∅ coinDistinguisherEnv κ [] := rfl
  rw [hEq, gAdvantage_coinSetup_eq_half] at hle
  exact not_lt_of_ge hle hε

/-- **Local private setup (`0`-error positive contrast):** closing `coinSetup` locally makes
`localCoinProto` concretely `Game.IndistinguishableWithin`-indistinguishable from
`indepCoinFunc.toProtocol` with error `0` against every adversary and environment budget. -/
theorem localCoinProto_concrete_indistinguishableWithin
    {AdvQ AdvR : Type} (A : ExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    ∃ S : ExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR,
      (∀ κ C, (S κ C).IsBounded (κ + qA κ)) ∧
      Game.IndistinguishableWithin
        (fun (t : Finset (Fin 1) × Environment 1 Unit Bool AdvQ AdvR × List Bool) κ =>
          let (C, t') := t
          let (Z, z) := t'
          (exec localCoinProto A C Z κ z).eval)
        (fun (t : Finset (Fin 1) × Environment 1 Unit Bool AdvQ AdvR × List Bool) κ =>
          let (C, t') := t
          let (Z, z) := t'
          (exec indepCoinFunc.toProtocol S C Z κ z).eval)
        (fun κ (qZ : ℕ) (t : Finset (Fin 1) × Environment 1 Unit Bool AdvQ AdvR × List Bool) =>
          let (_, t') := t
          let (Z, z) := t'
          OracleComp.IsQueryBounded (Z κ z) qZ)
        (fun _ _ => 0) := by
  have hex (κ : ℕ) :=
    localCoinProto_realizesWithin_indepCoinFunc AdvQ AdvR (fun _ => A κ) (Polynomial.C (qA κ))
      fun _ C' => by simpa only [Polynomial.eval_C] using hA κ C'
  refine ⟨fun κ => (hex κ).choose κ, fun κ C => ?_, fun κ qZ ⟨C, Z, z⟩ hZ => ?_⟩
  · obtain ⟨pS, hSB, hSim, _⟩ := (hex κ).choose_spec
    have hle : pS.eval κ ≤ κ + qA κ := by
      simpa only [Polynomial.eval_X, Polynomial.eval_C] using hSim κ
    exact (hSB κ C).mono hle
  · obtain ⟨_, _, _, hadv⟩ := (hex κ).choose_spec
    let Z_fix : Environment 1 Unit Bool AdvQ AdvR := fun _ _ => Z κ z
    have hZ' : OracleComp.IsQueryBounded (Z κ z) qZ := hZ
    have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
      rw [Polynomial.eval_C]
      exact hZ'
    exact hadv C Z_fix (Polynomial.C qZ) hZ_fix κ z

end Cslib.Crypto.Protocols.UC
