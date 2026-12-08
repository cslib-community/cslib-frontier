/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSession
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Concrete `Game.IndistinguishableWithin` dynamic multi-session UC composition

Original library infrastructure equipping dynamic first-touch multi-session UC composition
(`UC.composeDyn`) over arbitrary `[DecidableEq SID]`
(`CslibFrontier/Crypto/Protocols/UC/DynamicMultiSession.lean`) with `Game.IndistinguishableWithin`
bounds, reusing `UCTest`, `ucWithinCalls`, `ucGame`, `ucDummyGame`, and `ucAbsorbBound` from
`CslibFrontier.Crypto.Protocols.UC.ConcreteCalls`.

The router-bounded dummy composition theorem
`indistinguishableWithin_composeDyn_dummy_of_routerBound` is indexed by the exact concrete query
count `b : ℕ` issued by `absorbDynHybrid` to the dynamic session router, yielding error
`((b + 1 : ℕ) : ℝ≥0) * ε κ (dynSessionHopBound b (qπ κ) (qφ κ) (qD κ))` for arbitrary `ℕ → ℕ`
protocol/simulator schedules and error surface `ε : ℕ → ℕ → ℝ≥0`. Both
`indistinguishableWithin_composeDyn_dummy` and `indistinguishableWithin_composeDyn` specialize it
under `ucWithinCalls` (`Resource := ℕ`, no `Polynomial` bounds needed); the compatibility bridges
back to `EmulatesDummyWithin`, `Emulates`, and `Realizes` take `Polynomial ℕ` schedules where those
notions require them.

## Model and scope

All theorems live in `cslib-frontier`'s statistical, unbounded-local-computation, call-bounded,
static-corruption, fixed-`n`-party, depth-1 dynamic-SID, pull-only UC port model (#6043, #11047).
Both `ucWithinCalls` (`OracleComp.IsQueryBounded`) and `Machine.IsBounded` charge `1` per **external
oracle query and private random sample** on every execution path (unlike
`ProbOracleComp.IsQueryBounded`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.StaticDynRouterWithin`: `Resource := ℕ` predicate bounding total calls
  of `absorbDynHybrid test.corrupted ρ test.env κ test.aux` by `b`.
* `Cslib.Crypto.Protocols.UC.dynSessionUnitBound`,
  `Cslib.Crypto.Protocols.UC.dynSessionHopBound`: explicit concrete single-session and single-hop
  distinguisher call-budget formulas.

## Main results

* `Cslib.Crypto.Protocols.UC.isQueryBounded_absorbDynHybrid_concrete`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_dynSessionHopEnv_concrete`: pointwise concrete
  call-budget transfers for `absorbDynHybrid` and `dynSessionHopEnv`.
* `Cslib.Crypto.Protocols.UC.indistinguishableWithin_composeDyn_dummy_of_routerBound`:
  router-bounded `(b + 1) * ε` concrete dynamic multi-session composition indexed by call bound `b`.
* `Cslib.Crypto.Protocols.UC.indistinguishableWithin_composeDyn_dummy`,
  `Cslib.Crypto.Protocols.UC.indistinguishableWithin_composeDyn`: dummy and general-adversary
  concrete dynamic multi-session composition under `ucWithinCalls` for arbitrary `ℕ → ℕ` schedules.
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

/-! ### Dynamic-router call predicate and concrete call-budget formulas -/

/-- Dynamic router call predicate: at security parameter `κ`, the absorbed dynamic-SID environment
`absorbDynHybrid test.corrupted ρ test.env κ test.aux` satisfies `OracleComp.IsQueryBounded · b`
(counting both external oracle queries and private random samples). -/
@[expose] def StaticDynRouterWithin {SID : Type}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut) :
    ℕ → ℕ → UCTest n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)) → Prop :=
  fun κ b test => OracleComp.IsQueryBounded (absorbDynHybrid test.corrupted ρ test.env κ test.aux) b

/-- Per-activation call budget dominating both `corruptRouter C (π κ C)` and
`execMachine φ S κ C`. -/
@[expose] def dynSessionUnitBound (qπ qφ qD : ℕ) : ℕ :=
  qπ + ((qD + 1) * (qφ + 1) + qφ)

/-- Total-call budget of each single-hop distinguisher `dynSessionHopEnv` when `absorbDynHybrid`
satisfies `OracleComp.IsQueryBounded · b`. -/
@[expose] def dynSessionHopBound (b qπ qφ qD : ℕ) : ℕ :=
  ucAbsorbBound b ((b + 1) * dynSessionUnitBound qπ qφ qD)

/-- Pointwise concrete call-budget transfer for `absorbDynHybrid C ρ Z κ z`. -/
theorem isQueryBounded_absorbDynHybrid_concrete {SID : Type}
    (C : Finset (Fin n))
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))}
    {qρ qZ κ : ℕ} {z : List Bool}
    (hρ : (ρ κ C).IsBounded qρ) (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    OracleComp.IsQueryBounded (absorbDynHybrid C ρ Z κ z) (ucAbsorbBound qZ qρ) :=
  Machine.isQueryBounded_link (isBounded_routeCorrupt C (isBounded_dynHybridWrap hρ)) hZ

/-- Pointwise concrete call-budget transfer for each single-hop distinguisher `dynSessionHopEnv`
under an exact dynamic router call bound `b`. -/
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
    {qπ qφ qD κ b : ℕ} {z : List Bool}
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
        (execMachine φ S κ' C).IsBounded (dynSessionUnitBound qπ qφ qD) := fun _ =>
      ((Machine.isBounded_liftRight (partySpec n SubIn SubOut) hS).comp
        (isBounded_routeCorrupt C hφ)).mono (by dsimp [dynSessionUnitBound]; omega)
    exact SSP.isQueryBounded_hybridDistinguisher _ _ j₀ hreal hideal
      (SSP.isQueryBounded_link_allocMachine b _ hb)
  · simp only [hcond, ↓reduceIte]
    exact OracleComp.IsCostBounded.pure false _

/-! ### Concrete dynamic multi-session composition via `Game.IndistinguishableWithin` -/

/-- Router-call-bounded concrete dynamic multi-session composition in the statistical, call-bounded
port model (#6043, #11047): for any `[DecidableEq SID]` and single-session `ucWithinCalls` bound
`ε : ℕ → ℕ → ℝ≥0`, `composeDyn ρ π` and `composeDyn ρ φ` (under `dynHybridSim S`) are
indistinguishable within `((b + 1 : ℕ) : ℝ≥0) * ε κ (dynSessionHopBound b (qπ κ) (qφ κ) (qD κ))`
against every `test` whose absorbed environment satisfies `StaticDynRouterWithin ρ κ b`. -/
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
    (h : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S) ucWithinCalls ε) :
    Game.IndistinguishableWithin
      (ucDummyGame (composeDyn ρ π))
      (ucGame (composeDyn ρ φ) (dynHybridSim S))
      (StaticDynRouterWithin ρ)
      (fun κ b => ((b + 1 : ℕ) : ℝ≥0) * ε κ (dynSessionHopBound b (qπ κ) (qφ κ) (qD κ))) := by
  intro κ b test hb
  refine (advantage_composeDyn_le_sum ρ π φ S test.corrupted test.env κ test.aux hb).trans ?_
  calc ∑ j : Fin (b + 1),
        advantage π φ (dummyAdversary n _ _) S test.corrupted
          (dynSessionHopEnv test.corrupted ρ π φ S test.env κ test.aux b j) κ test.aux
      ≤ ∑ _j : Fin (b + 1), ε κ (dynSessionHopBound b (qπ κ) (qφ κ) (qD κ)) :=
        Finset.sum_le_sum fun j _ =>
          h κ (dynSessionHopBound b (qπ κ) (qφ κ) (qD κ))
            ⟨test.corrupted, dynSessionHopEnv test.corrupted ρ π φ S test.env κ test.aux b j,
              test.aux⟩
            (isQueryBounded_dynSessionHopEnv_concrete test.corrupted (hπ κ test.corrupted)
              (hφ κ test.corrupted) (hS κ test.corrupted) hb j κ test.aux)
    _ = ((b + 1 : ℕ) : ℝ≥0) * ε κ (dynSessionHopBound b (qπ κ) (qφ κ) (qD κ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Concrete dummy dynamic multi-session composition under `ucWithinCalls` (`Resource := ℕ`) along
arbitrary `ℕ → ℕ` schedules `qρ`, `qπ`, `qφ`, `qD` (no `Polynomial` required). -/
theorem indistinguishableWithin_composeDyn_dummy
    {SID : Type} [DecidableEq SID]
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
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
    Game.IndistinguishableWithin
      (ucDummyGame (composeDyn ρ π))
      (ucGame (composeDyn ρ φ) (dynHybridSim S))
      ucWithinCalls
      (fun κ qZ => ((ucAbsorbBound qZ (qρ κ) + 1 : ℕ) : ℝ≥0) *
        ε κ (dynSessionHopBound (ucAbsorbBound qZ (qρ κ)) (qπ κ) (qφ κ) (qD κ))) :=
  fun κ qZ test hZ =>
    indistinguishableWithin_composeDyn_dummy_of_routerBound hπ hφ hS h κ (ucAbsorbBound qZ (qρ κ))
      test (isQueryBounded_absorbDynHybrid_concrete test.corrupted (hρ κ test.corrupted) hZ)

/-- Concrete general-adversary dynamic multi-session composition under `ucWithinCalls`
(`Resource := ℕ`) along arbitrary `ℕ → ℕ` schedules `qρ`, `qπ`, `qφ`, `qD`, `qA` (no `Polynomial`
required). -/
theorem indistinguishableWithin_composeDyn
    {SID : Type} [DecidableEq SID]
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (A : ExecAdversary n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)) (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR)
    {qρ qπ qφ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hπ : ∀ κ C, (π κ C).IsBounded (qπ κ))
    (hφ : ∀ κ C, (φ κ C).IsBounded (qφ κ))
    (hS : ∀ κ C, (S κ C).IsBounded (qD κ))
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (h : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S) ucWithinCalls ε) :
    Game.IndistinguishableWithin
      (ucGame (composeDyn ρ π) A)
      (ucGame (composeDyn ρ φ) (compSim (dynHybridSim S) A))
      ucWithinCalls
      (fun κ qZ =>
        let b := ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ)
        ((b + 1 : ℕ) : ℝ≥0) * ε κ (dynSessionHopBound b (qπ κ) (qφ κ) (qD κ))) := by
  intro κ qZ test hZ
  change advantage (composeDyn ρ π) (composeDyn ρ φ) A (compSim (dynHybridSim S) A)
    test.corrupted test.env κ test.aux ≤ _
  rw [advantage_compSim]
  exact indistinguishableWithin_composeDyn_dummy (ρ := ρ) hρ hπ hφ hS h κ
    (ucAbsorbBound qZ (qA κ))
    ⟨test.corrupted, absorbAdversary test.corrupted A test.env, test.aux⟩
    (Machine.isQueryBounded_link (Machine.isBounded_liftRight (partySpec n In Out)
      (hA κ test.corrupted)) hZ)

/-! ### Compatibility bridges back to `DynamicMultiSession.lean` -/

/-- Bridge from concrete `ucWithinCalls` single-session indistinguishability to
`EmulatesDummyWithin (composeDyn ρ π) (composeDyn ρ φ)`. -/
theorem emulatesDummyWithin_composeDyn_of_concrete
    {SID : Type} [DecidableEq SID]
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pπ pφ pD : Polynomial ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hφ : φ.PolyBounded pφ)
    (h : ∃ S_D : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
        (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂),
      S_D.PolyBounded pD ∧
        Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε) :
    EmulatesDummyWithin (composeDyn ρ π) (composeDyn ρ φ) (2 * pD + 1)
      (fun pZ κ => ((absorbPoly pZ pρ).eval κ + 1) •
        ε κ ((dynSessionHopPoly pZ pρ pπ pφ pD).eval κ)) :=
  let ⟨S_D, hSD, hadv⟩ := h
  EmulatesDummyWithin.composeDyn hρ hπ hφ
    ⟨S_D, hSD, fun C Z pZ hZ κ z => hadv κ (pZ.eval κ) ⟨C, Z, z⟩ (hZ κ z)⟩

/-- Bridge from concrete `ucWithinCalls` single-session indistinguishability with polynomially
bounded simulator and negligible error along polynomial call schedules to asymptotic
`Emulates (composeDyn ρ π) (composeDyn ρ φ)`. -/
theorem emulates_composeDyn_of_concrete
    {SID : Type} [DecidableEq SID]
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pπ pφ : Polynomial ℕ} {qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hφ : φ.PolyBounded pφ)
    (hpoly : PolynomiallyBounded qD)
    (hneg : ∀ pZ : Polynomial ℕ, Negligible fun κ => ε κ (pZ.eval κ))
    (h : ∃ S_D : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
        (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂),
      (∀ κ C, (S_D κ C).IsBounded (qD κ)) ∧
        Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε) :
    Emulates (composeDyn ρ π) (composeDyn ρ φ) := by
  obtain ⟨S_D, hSD, hadv⟩ := h
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp hpoly
  let pD : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  have hpD : S_D.PolyBounded pD := fun κ C => (hSD κ C).mono (by
    simpa [pD, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C] using hle κ)
  refine Emulates.composeDyn hρ hπ hφ ((emulates_iff_emulatesDummy π φ).mpr ?_)
  exact ⟨S_D, pD, hpD, fun pZ =>
    ⟨fun κ => ε κ (pZ.eval κ), hneg pZ, fun C Z hZ κ z => hadv κ (pZ.eval κ) ⟨C, Z, z⟩ (hZ κ z)⟩⟩

/-- Bridge from concrete `ucWithinCalls` realization of `F` to asymptotic
`Realizes (composeDyn ρ π) G`. -/
theorem realizes_composeDyn_of_concrete
    {SID : Type} [DecidableEq SID]
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {G : IdealFunctionality n In Out NQ₂ NR₂}
    {pρ pπ pF : Polynomial ℕ} {qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hF : F.toProtocol.PolyBounded pF)
    (hpoly : PolynomiallyBounded qD)
    (hneg : ∀ pZ : Polynomial ℕ, Negligible fun κ => ε κ (pZ.eval κ))
    (h : ∃ S_D : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
        (RoutedNetQ n SubIn BackQ) (RoutedNetR SubOut BackR),
      (∀ κ C, (S_D κ C).IsBounded (qD κ)) ∧
        Game.IndistinguishableWithin (ucDummyGame π) (ucGame F.toProtocol S_D) ucWithinCalls ε)
    (hρG : Realizes (composeDyn ρ F.toProtocol) G) :
    Realizes (composeDyn ρ π) G :=
  (emulates_composeDyn_of_concrete hρ hπ hF hpoly hneg h).trans hρG

end Cslib.Crypto.Protocols.UC

end
