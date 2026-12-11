/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial

/-!
# Concrete `Game.IndistinguishableWithin` transfers and bridges for snapshot adaptive UC

Original library infrastructure equipping this library's snapshot, call-bounded, fixed-`n`-party
adaptive UC port model (`CslibFrontier/Crypto/Protocols/UC/Adaptive.lean`,
`CslibFrontier/Crypto/Protocols/UC/AdaptiveDummyAdversary.lean`, and
`CslibFrontier/Crypto/Protocols/UC/AdaptiveComposition.lean`) with direct
`Game.IndistinguishableWithin` transfers and composition over explicit non-polynomial query
schedules (`ℕ → ℕ`, without requiring `Polynomial` bounds) and explicit distinguishing error
surfaces (`ℕ → ℕ → ℝ≥0`), aligned with `CslibFrontier.Crypto.Protocols.UC.GlobalSetupConcrete`.

## Model and scope

* All definitions and theorems live in `cslib-frontier`'s statistical, unbounded-local-computation,
  snapshot, call-bounded, fixed-`n`-party adaptive UC port model (`CorruptionMode` and
  `PartyMemory`; #6043, #11047). They do not formalize [Canetti2020]'s PPT ITM runtime model, and
  `.nonErasing` histories expose caller-supplied `AdaptiveProtocol.view` snapshots rather than
  enforcing [Canetti2020] §7.1.1's write-once storage or coin-exposure rules.
* Both `AdaptiveEnvWithin` (`OracleComp.IsQueryBounded`) and `Machine.IsBounded` charge `1` per
  **external oracle query and private random sample** on every execution path (unlike
  `ProbOracleComp.IsQueryBounded`).
* Dummy-to-general black-box simulation (`compAdaptiveSim_indistinguishableWithin`) and
  single-session composition (`composeAdaptive_dummy_indistinguishableWithin` and
  `composeAdaptive_indistinguishableWithin`, without `CorruptSync`) hold for arbitrary `ℕ → ℕ`
  call schedules `qρ`, `qD`, and `qA`, using `ucAbsorbBound`, `ucCompSimBound`, and
  `absorbAdaptiveCheckBound`.
* Compatibility bridges (`adaptiveEmulatesDummyWithin_to_game`,
  `adaptiveEmulatesDummyWithin_of_game`, `adaptiveEmulatesDummy_of_game`,
  `adaptiveEmulatesWithin_to_game`, `adaptiveEmulatesWithin_of_game`, and
  `adaptiveEmulates_of_game`) translate between direct `Game.IndistinguishableWithin` security on
  `adaptiveWorld` and the polynomial / asymptotic predicates of `Adaptive.lean` and
  `AdaptiveDummyAdversary.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AdaptiveTest`: concrete adaptive UC distinguisher bundle `(env, aux)`.
* `Cslib.Crypto.Protocols.UC.adaptiveWorld`: `Game` adapter for `adaptiveExec`.
* `Cslib.Crypto.Protocols.UC.AdaptiveEnvWithin`: `Resource := ℕ` total-call budget predicate on
  `AdaptiveTest`.
* `Cslib.Crypto.Protocols.UC.absorbAdaptiveCheckBound`: explicit non-polynomial call-budget
  formula `qρ + 1 + qZ * (qρ + 3)` matching `eval_absorbAdaptiveCheckPoly`.

## Main results

* `Cslib.Crypto.Protocols.UC.adaptiveRouter_isBounded`: wrapping any `AdaptiveProtocol` in
  `adaptiveRouter` adds zero call overhead.
* `Cslib.Crypto.Protocols.UC.compAdaptiveSim_indistinguishableWithin`: concrete black-box
  dummy-to-general adaptive UC compiler under `AdaptiveEnvWithin` using `ucAbsorbBound` and
  `ucCompSimBound`.
* `Cslib.Crypto.Protocols.UC.composeAdaptive_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.composeAdaptive_indistinguishableWithin`: concrete single-session
  adaptive UC composition without `CorruptSync` over arbitrary `ℕ → ℕ` schedules.
* `Cslib.Crypto.Protocols.UC.adaptiveEmulatesDummyWithin_to_game`,
  `Cslib.Crypto.Protocols.UC.adaptiveEmulatesDummyWithin_of_game`,
  `Cslib.Crypto.Protocols.UC.adaptiveEmulatesDummy_of_game`,
  `Cslib.Crypto.Protocols.UC.adaptiveEmulatesWithin_to_game`,
  `Cslib.Crypto.Protocols.UC.adaptiveEmulatesWithin_of_game`,
  `Cslib.Crypto.Protocols.UC.adaptiveEmulates_of_game`: bridges with
  `AdaptiveEmulatesDummyWithin`, `AdaptiveEmulatesWithin`, `AdaptiveEmulatesDummy`, and
  `AdaptiveEmulates`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4.3, 7.1, 7.1.1, and 7.2
  (J. ACM 67(5), Art. 28, 2020; ePrint 2000/067 of Feb 11, 2020).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open scoped NNReal

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
  {NetQ₁ NetR₁ View₁ NetQ₂ NetR₂ View₂ : Type}
  {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ Viewρ : Type}

/-! ### Concrete adaptive game adapters and resource helpers -/

/-- A concrete adaptive UC distinguisher bundle pairing an adaptive environment `env` with an
auxiliary input word `aux : List Bool`. -/
structure AdaptiveTest (n : ℕ) (In Out AdvQ AdvR : Type) : Type 1 where
  /-- Interactive adaptive UC environment `Z`. -/
  env : AdaptiveEnvironment n In Out AdvQ AdvR
  /-- Auxiliary input word passed to `env`. -/
  aux : List Bool

/-- `Game` view of an adaptive UC execution `adaptiveExec mode P A`. -/
@[expose] noncomputable def adaptiveWorld (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) :
    AdaptiveTest n In Out AdvQ AdvR → ℕ → Game :=
  fun test κ => (adaptiveExec mode P A test.env κ test.aux).eval

/-- Concrete total-call budget predicate on `AdaptiveTest` indexed by `Resource := ℕ`: at security
parameter `κ`, `test.env κ test.aux` satisfies `OracleComp.IsQueryBounded · qZ`, which charges `1`
per external oracle query and `1` per private random sample (unlike `ProbOracleComp.IsQueryBounded`
and mirroring `ucWithinCalls`). -/
@[expose] def AdaptiveEnvWithin (κ qZ : ℕ) (test : AdaptiveTest n In Out AdvQ AdvR) : Prop :=
  OracleComp.IsQueryBounded (test.env κ test.aux) qZ

/-- Explicit non-polynomial call budget `qρ + 1 + qZ * (qρ + 3)` of the status-checked
absorbed adaptive environment matching `eval_absorbAdaptiveCheckPoly`. -/
@[expose] def absorbAdaptiveCheckBound (qZ qρ : ℕ) : ℕ :=
  qρ + 1 + qZ * (qρ + 3)

private def adaptiveAbsorbTest
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (test : AdaptiveTest n In Out AdvQ AdvR) :
    AdaptiveTest n In Out (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View) :=
  ⟨absorbAdaptiveAdversary A test.env, test.aux⟩

private theorem adaptiveAbsorbAdversary_withinCalls_at
    {A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR}
    {test : AdaptiveTest n In Out AdvQ AdvR} {κ qA qZ : ℕ}
    (hA : (A.machine κ).IsBounded qA) (hZ : AdaptiveEnvWithin κ qZ test) :
    AdaptiveEnvWithin κ (ucAbsorbBound qZ qA) (adaptiveAbsorbTest A test) :=
  Machine.isQueryBounded_link (Machine.isBounded_liftRight _ hA) hZ

/-- Wrapping any `AdaptiveProtocol` in `adaptiveRouter` adds zero call overhead: initial
corruptions, snapshot recording, `.status`, and `.corrupt` are pure operations. -/
theorem adaptiveRouter_isBounded (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ) (C₀ : Finset (Fin n)) {b : ℕ}
    (hM : (P.machine κ).IsBounded b) : (adaptiveRouter mode P κ C₀).IsBounded b := by
  have hpure {α : Type} (x : α) :
      OracleComp.IsQueryBounded (pure x : ProbOracleComp OracleSpec.empty α) b :=
    (OracleComp.IsCostBounded.pure x 0).mono (Nat.zero_le b)
  refine ⟨(hM.1.bind fun _ => .pure _ 0).mono (by simp), fun q s => ?_⟩
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | nq)
  · dsimp only [adaptiveRouter, StateT.run]
    split_ifs
    · exact hpure _
    · exact ((hM.2 (.inl (i, x)) s.inner).bind fun _ => .pure _ 0).mono (by simp)
  · exact hpure _
  · dsimp only [adaptiveRouter, StateT.run]
    split_ifs
    · exact ((hM.2 (.inl (i, x)) s.inner).bind fun _ => .pure _ 0).mono (by simp)
    · exact hpure _
  · cases mode <;> dsimp only [adaptiveRouter, StateT.run]
    · split_ifs <;> exact hpure _
    · exact hpure _
  · dsimp only [adaptiveRouter, StateT.run]
    exact ((hM.2 (.inr nq) s.inner).bind fun _ => .pure _ 0).mono (by simp)

/-! ### Direct concrete `Game.IndistinguishableWithin` adaptive transfers and composition -/

/-- Concrete black-box dummy-to-general adaptive UC compiler: in the snapshot, call-bounded
port model (#6043, #11047), any concrete dummy-adversary simulator `S_D` of per-activation call
budget `qD κ` compiles via `compAdaptiveSim S_D A` to a simulator of call budget
`ucCompSimBound (qD κ) (qA κ)` for any adversary `A` of call budget `qA κ`, with absorbed
environment call budget `ucAbsorbBound qZ (qA κ)`. -/
theorem compAdaptiveSim_indistinguishableWithin {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {S_D : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂
      (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁)}
    {qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR)
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hA : ∀ κ, (A.machine κ).IsBounded (qA κ))
    (hReal : Game.IndistinguishableWithin
      (adaptiveWorld mode P (adaptiveDummyAdversary A.initial NetQ₁ NetR₁))
      (adaptiveWorld mode Q S_D) AdaptiveEnvWithin ε) :
    (∀ κ, ((compAdaptiveSim S_D A).machine κ).IsBounded (ucCompSimBound (qD κ) (qA κ))) ∧
      Game.IndistinguishableWithin (adaptiveWorld mode P A)
        (adaptiveWorld mode Q (compAdaptiveSim S_D A)) AdaptiveEnvWithin
        (fun κ qZ => ε κ (ucAbsorbBound qZ (qA κ))) :=
  ⟨fun κ => (hA κ).comp (hSD κ), fun κ qZ test hZ => by
    change adaptiveAdvantage mode P Q A (compAdaptiveSim S_D A) test.env κ test.aux ≤ _
    rw [adaptiveAdvantage_compAdaptiveSim]
    exact hReal κ (ucAbsorbBound qZ (qA κ)) (adaptiveAbsorbTest A test)
      (adaptiveAbsorbAdversary_withinCalls_at (hA κ) hZ)⟩

/-- Concrete single-session adaptive UC composition for dummy-adversary realizations without
`CorruptSync` in the snapshot, call-bounded port model (#6043, #11047): for arbitrary non-polynomial
budgets `qρ, qD : ℕ → ℕ`, replacing subroutine `π` by `φ` inside `composeAdaptive ρ` yields
`adaptiveHybridSim mode C₀ S_D` of budget `qD κ + 1` and status-checked absorbed error
`fun κ qZ => ε κ (absorbAdaptiveCheckBound qZ (qρ κ))`. -/
theorem composeAdaptive_dummy_indistinguishableWithin {mode : CorruptionMode}
    {C₀ : ℕ → Finset (Fin n)}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    {S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)}
    {qρ qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ∀ κ, (ρ.machine κ).IsBounded (qρ κ))
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin
      (adaptiveWorld mode π (adaptiveDummyAdversary C₀ NQ₁ NR₁))
      (adaptiveWorld mode φ S_D) AdaptiveEnvWithin ε) :
    (∀ κ, ((adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (Viewρ := Viewρ) mode C₀ S_D).machine κ).IsBounded (qD κ + 1)) ∧
      Game.IndistinguishableWithin
        (adaptiveWorld mode (composeAdaptive ρ π) (adaptiveDummyAdversary C₀ _ _))
        (adaptiveWorld mode (composeAdaptive ρ φ)
          (adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
            (Viewρ := Viewρ) mode C₀ S_D))
        AdaptiveEnvWithin
        (fun κ qZ => ε κ (absorbAdaptiveCheckBound qZ (qρ κ))) :=
  ⟨fun κ => adaptiveHybridSim_isBounded_at mode C₀ (hSD κ), fun κ qZ test hZ => by
    obtain ⟨Z', hZ', hle⟩ := adaptiveAdvantage_compose_dummy_le_at mode C₀ hρ_view hπ_view hφ_view
      S_D test.env κ test.aux (hρ κ) hZ
    exact hle.trans (hReal κ (absorbAdaptiveCheckBound qZ (qρ κ)) ⟨Z', test.aux⟩ hZ')⟩

/-- Concrete single-session adaptive UC composition without `CorruptSync` for arbitrary adversaries
`A` of call budget `qA : ℕ → ℕ` and arbitrary hybrid/dummy-simulator call budgets `qρ, qD : ℕ → ℕ`:
`compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A` has budget
`ucCompSimBound (qD κ + 1) (qA κ)` and error
`fun κ qZ => ε κ (absorbAdaptiveCheckBound (ucAbsorbBound qZ (qA κ)) (qρ κ))`. -/
theorem composeAdaptive_indistinguishableWithin {mode : CorruptionMode}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    {S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)}
    (A : AdaptiveAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁) AdvQ AdvR)
    {qρ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ∀ κ, (ρ.machine κ).IsBounded (qρ κ))
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hA : ∀ κ, (A.machine κ).IsBounded (qA κ))
    (hReal : Game.IndistinguishableWithin
      (adaptiveWorld mode π (adaptiveDummyAdversary A.initial NQ₁ NR₁))
      (adaptiveWorld mode φ S_D) AdaptiveEnvWithin ε) :
    let S_out := compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A
    (∀ κ, (S_out.machine κ).IsBounded (ucCompSimBound (qD κ + 1) (qA κ))) ∧
      Game.IndistinguishableWithin
        (adaptiveWorld mode (composeAdaptive ρ π) A)
        (adaptiveWorld mode (composeAdaptive ρ φ) S_out)
        AdaptiveEnvWithin
        (fun κ qZ => ε κ (absorbAdaptiveCheckBound (ucAbsorbBound qZ (qA κ)) (qρ κ))) :=
  have ⟨hHD, hIndD⟩ :=
    composeAdaptive_dummy_indistinguishableWithin hρ_view hπ_view hφ_view hρ hSD hReal
  compAdaptiveSim_indistinguishableWithin A hHD hA hIndD

/-! ### Compatibility bridges with `AdaptiveEmulatesDummyWithin`, `AdaptiveEmulatesWithin`, and
`AdaptiveEmulates` -/

/-- Every polynomial `AdaptiveEmulatesDummyWithin` witness yields a concrete
`Game.IndistinguishableWithin` dummy-adversary bound under `AdaptiveEnvWithin` for each initial
corruption schedule `C₀`. -/
theorem adaptiveEmulatesDummyWithin_to_game {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : AdaptiveEmulatesDummyWithin mode P Q pD ε) (C₀ : ℕ → Finset (Fin n)) :
    ∃ S_D : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂
        (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁),
      (∀ κ, (S_D.machine κ).IsBounded (pD.eval κ)) ∧
        Game.IndistinguishableWithin
          (adaptiveWorld mode P (adaptiveDummyAdversary C₀ NetQ₁ NetR₁))
          (adaptiveWorld mode Q S_D) AdaptiveEnvWithin
          (fun κ qZ => ε (Polynomial.C qZ) κ) := by
  obtain ⟨S_D, hS, hadv⟩ := h C₀
  refine ⟨S_D, hS, fun κ qZ test hZ => ?_⟩
  let Z_fix : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁) := fun _ _ => test.env κ test.aux
  have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hZ
  exact hadv Z_fix (Polynomial.C qZ) hZ_fix κ test.aux

/-- Lifting concrete `Game.IndistinguishableWithin` dummy-adversary witnesses with polynomial
simulator budget `pD` back to `AdaptiveEmulatesDummyWithin`. -/
theorem adaptiveEmulatesDummyWithin_of_game {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {pD : Polynomial ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (h : ∀ C₀ : ℕ → Finset (Fin n),
      ∃ S_D : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂
          (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁),
        S_D.PolyBounded pD ∧
          Game.IndistinguishableWithin
            (adaptiveWorld mode P (adaptiveDummyAdversary C₀ NetQ₁ NetR₁))
            (adaptiveWorld mode Q S_D) AdaptiveEnvWithin ε) :
    AdaptiveEmulatesDummyWithin mode P Q pD (fun pZ κ => ε κ (pZ.eval κ)) := fun C₀ =>
  let ⟨S_D, hSD, hadv⟩ := h C₀
  ⟨S_D, hSD, fun Z pZ hZ κ z => hadv κ (pZ.eval κ) ⟨Z, z⟩ (hZ κ z)⟩

/-- Lifting concrete `Game.IndistinguishableWithin` dummy-adversary witnesses with a polynomially
bounded simulator schedule `qD` and negligible error along polynomial environment schedules to
asymptotic `AdaptiveEmulatesDummy`. -/
theorem adaptiveEmulatesDummy_of_game {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hpoly : PolynomiallyBounded qD)
    (hneg : ∀ pZ : Polynomial ℕ, Negligible (fun κ => ε κ (pZ.eval κ)))
    (h : ∀ C₀ : ℕ → Finset (Fin n),
      ∃ S_D : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂
          (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁),
        (∀ κ, (S_D.machine κ).IsBounded (qD κ)) ∧
          Game.IndistinguishableWithin
            (adaptiveWorld mode P (adaptiveDummyAdversary C₀ NetQ₁ NetR₁))
            (adaptiveWorld mode Q S_D) AdaptiveEnvWithin ε) :
    AdaptiveEmulatesDummy mode P Q := by
  obtain ⟨pD, hpD⟩ := hpoly.exists_polynomial_le
  intro C₀
  obtain ⟨S_D, hSD, hadv⟩ := h C₀
  exact ⟨S_D, pD, fun κ => (hSD κ).mono (hpD κ).2, fun pZ =>
    ⟨fun κ => ε κ (pZ.eval κ), hneg pZ,
      fun Z hZ κ z => hadv κ (pZ.eval κ) ⟨Z, z⟩ (hZ κ z)⟩⟩

/-- Every polynomial `AdaptiveEmulatesWithin` witness yields concrete
`Game.IndistinguishableWithin` simulation for every concrete adversary `A` of arbitrary budget
`qA : ℕ → ℕ` (without requiring a polynomial dominating `qA`). -/
theorem adaptiveEmulatesWithin_to_game {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : AdaptiveEmulatesWithin mode P Q g ε)
    (A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR)
    (qA : ℕ → ℕ) (hA : ∀ κ, (A.machine κ).IsBounded (qA κ)) :
    ∃ S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR,
      (∀ κ, (S.machine κ).IsBounded (g.eval (κ + qA κ))) ∧
        Game.IndistinguishableWithin (adaptiveWorld mode P A) (adaptiveWorld mode Q S)
          AdaptiveEnvWithin (fun κ qZ => ε (Polynomial.C (qA κ)) (Polynomial.C qZ) κ) := by
  let ex (κ : ℕ) :=
    h AdvQ AdvR ⟨A.initial, fun _ => A.machine κ⟩ (Polynomial.C (qA κ))
      fun _ => by simpa only [Polynomial.eval_C] using hA κ
  refine ⟨⟨fun κ => (ex κ).choose.initial κ, fun κ => (ex κ).choose.machine κ⟩,
    fun κ => ?_, fun κ qZ test hZ => ?_⟩
  · obtain ⟨pS, hS, hSim, _⟩ := (ex κ).choose_spec
    have hle : pS.eval κ ≤ g.eval (κ + qA κ) := by
      simpa only [Polynomial.eval_C] using hSim κ
    exact (hS κ).mono hle
  · obtain ⟨_, _, _, hbound⟩ := (ex κ).choose_spec
    let Z_fix : AdaptiveEnvironment n In Out AdvQ AdvR := fun _ _ => test.env κ test.aux
    have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
      rw [Polynomial.eval_C]
      exact hZ
    exact hbound Z_fix (Polynomial.C qZ) hZ_fix κ test.aux

/-- Lifting any concrete `Game.IndistinguishableWithin` simulator family with overhead bounded by
`g.eval (κ + qA)` back to `AdaptiveEmulatesWithin`. -/
theorem adaptiveEmulatesWithin_of_game {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {g : Polynomial ℕ} {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (h : ∀ (AdvQ AdvR : Type) (A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR)
      (qA : ℕ → ℕ), (∀ κ, (A.machine κ).IsBounded (qA κ)) →
      ∃ S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR,
        (∀ κ, (S.machine κ).IsBounded (g.eval (κ + qA κ))) ∧
          Game.IndistinguishableWithin (adaptiveWorld mode P A) (adaptiveWorld mode Q S)
            AdaptiveEnvWithin (ε qA)) :
    AdaptiveEmulatesWithin mode P Q g (fun pA pZ κ => ε (fun κ' => pA.eval κ') κ (pZ.eval κ)) := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S, hS, hInd⟩ := h AdvQ AdvR A (fun κ => pA.eval κ) hA
  refine ⟨S, g.comp (Polynomial.X + pA), fun κ => ?_, fun κ => ?_,
    fun Z pZ hZ κ z => hInd κ (pZ.eval κ) ⟨Z, z⟩ (by exact hZ κ z)⟩
  · simpa only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] using hS κ
  · simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, le_rfl]

/-- Lifting any concrete `Game.IndistinguishableWithin` simulator family with polynomial-preserving
overhead and negligible error along polynomial schedules to asymptotic `AdaptiveEmulates`. -/
theorem adaptiveEmulates_of_game {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {simOverhead : ℕ → ℕ → ℕ} {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (h : ∀ (AdvQ AdvR : Type) (A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR)
      (qA : ℕ → ℕ), (∀ κ, (A.machine κ).IsBounded (qA κ)) →
      ∃ S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR,
        (∀ κ, (S.machine κ).IsBounded (simOverhead κ (qA κ))) ∧
          Game.IndistinguishableWithin (adaptiveWorld mode P A) (adaptiveWorld mode Q S)
            AdaptiveEnvWithin (ε qA))
    (hpoly : ∀ pA : Polynomial ℕ, ∃ pS : Polynomial ℕ, ∀ κ, simOverhead κ (pA.eval κ) ≤ pS.eval κ)
    (hε : ∀ pA pZ : Polynomial ℕ,
      Negligible (fun κ => ε (fun κ' => pA.eval κ') κ (pZ.eval κ))) :
    AdaptiveEmulates mode P Q := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S, hS, hInd⟩ := h AdvQ AdvR A (fun κ => pA.eval κ) hA
  obtain ⟨pS, hpS⟩ := hpoly pA
  exact ⟨S, pS, fun κ => (hS κ).mono (hpS κ),
    fun pZ => ⟨fun κ => ε (fun κ' => pA.eval κ') κ (pZ.eval κ), hε pA pZ,
      fun Z hZ κ z => hInd κ (pZ.eval κ) ⟨Z, z⟩ (by exact hZ κ z)⟩⟩

end Cslib.Crypto.Protocols.UC

end
