/-
Copyright (c) 2026 Phillipp Schoppmann, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.HybridFunctionalityConcrete
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic

/-!
# Concrete UC hybrid-functionality security theorem tests

Non-trivial concrete witnesses checking
`CslibFrontier/Crypto/Protocols/UC/HybridFunctionalityConcrete.lean`:

1. **SSP-to-UC transfer and emulation (`coinLeakHybrid`, `constCoinResource false`,
   `rareTrueResource`):** a 2-party 1-query hybrid functionality (following `coinRelay` from
   `UCHybridFunctionality.lean`) closed with an always-`false` coin resource vs. a resource drawing
   `true` with exponentially small probability `1 / 2 ^ (κ + 1)` exercises `sspResourceGame`,
   `hybridClose_indistinguishableWithin_of_ssp`, `hybridClose_emulatesWithin_of_ssp`, and
   `hybridClose_emulates_of_ssp`.
2. **Tightness and mediation separation (`constCoinResource true` / `false`):** honest-party
   query `coinLeakEnv` has budget `1` and separates `constCoinResource true` from
   `constCoinResource false` with advantage `1`, while querying only `onBackdoor` via
   `coinLeakBackdoorEnv` preserves advantage `0` for arbitrary closed resources `R₁`, `R₂`.
3. **Empty-resource independence (`hybridClose_empty_indistinguishableWithin`):** closing both a
   native `OracleSpec.empty` hybrid functionality and an `IdealFunctionality.toHybrid` with two
   arbitrary closed `OracleSpec.empty` resources gives advantage `0`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcHybridFunctionality

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal NNReal

/-! ### Shared 2-party coin-leak hybrid functionality -/

/-- Minimal `2`-party hybrid functionality with outgoing port `netSpec Unit Bool`: party `0`
forwards one coin call and increments a cumulative call counter; party `1` returns `none`;
`onBackdoor` returns only the call counter. -/
private def coinLeakHybrid :
    HybridFunctionality 2 Unit Bool Unit ℕ (netSpec Unit Bool) where
  State := ℕ
  init _ _ := pure 0
  onInput i _ :=
    if i = 0 then do
      let b ← StateT.lift (queryNet ())
      modify (· + 1)
      return some b
    else
      return none
  onBackdoor _ := get

private theorem coinLeakHybrid_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (coinLeakHybrid.toMachine κ C).IsBounded ((1 : Polynomial ℕ).eval κ) := by
  rw [Polynomial.eval_one]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, _⟩ | _
  · by_cases hi : i = 0
    · subst hi
      simp only [HybridFunctionality.toMachine, coinLeakHybrid, ↓reduceIte, bind_pure_comp]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
    · simp only [HybridFunctionality.toMachine, coinLeakHybrid, hi, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _

/-- Closed resource always answering `b`. -/
private def constCoinResource (b : Bool) :
    ℕ → Finset (Fin 2) → Machine OracleSpec.empty (netSpec Unit Bool) :=
  fun _ _ => { State := Unit, init := pure (), handle _ := pure b }

/-- Closed resource sampling a fresh `(κ + 1)`-bit integer per call and returning `true` iff it is
zero (probability `1 / 2 ^ (κ + 1)`). -/
private noncomputable def rareTrueCoin (κ : ℕ) : ProbComp Bool := do
  let x ← $ᵗ Fin (2 ^ (κ + 1))
  return decide (x.val = 0)

private noncomputable def rareTrueResource :
    ℕ → Finset (Fin 2) → Machine OracleSpec.empty (netSpec Unit Bool) :=
  fun κ _ => {
    State := Unit
    init := pure ()
    handle _ := StateT.lift (ProbOracleComp.sample (rareTrueCoin κ)) }

private theorem closeTo_rareTrueCoin (κ : ℕ) :
    CloseTo (rareTrueCoin κ).eval (PMF.pure false) (((2 : ℝ≥0) ^ (κ + 1) : ℝ≥0)⁻¹) := by
  rw [closeTo_pure_iff]
  have hcompl : ({false}ᶜ : Set Bool) = {true} := by ext b; cases b <;> simp
  rw [hcompl, PMF.toOuterMeasure_apply_singleton]
  simp only [rareTrueCoin, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_apply]
  calc ∑' x : Fin (2 ^ (κ + 1)),
        (PMF.uniformOfFintype (Fin (2 ^ (κ + 1)))) x * (PMF.pure (decide (x.val = 0))) true
      = ∑' x : Fin (2 ^ (κ + 1)), if x = 0 then ((2 : ℝ≥0∞) ^ (κ + 1))⁻¹ else 0 := by
        refine tsum_congr fun x => ?_
        simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_fin]
        by_cases hx : x = 0
        · subst hx; simp
        · have hval : x.val ≠ 0 := Fin.val_ne_of_ne hx
          simp [hx, hval]
    _ = ((2 : ℝ≥0∞) ^ (κ + 1))⁻¹ := tsum_ite_eq _ _
    _ ≤ (((2 : ℝ≥0) ^ (κ + 1) : ℝ≥0)⁻¹ : ℝ≥0∞) := by
        simp only [ENNReal.coe_pow, ENNReal.coe_ofNat, le_refl]

private theorem sspResourceGame_false_rareTrue_indistinguishableWithin (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (sspResourceGame fun κ => constCoinResource false κ C)
      (sspResourceGame fun κ => rareTrueResource κ C)
      (fun κ q (D : ℕ → ProbOracleComp (netSpec Unit Bool) Bool) =>
        OracleComp.IsQueryBounded (D κ) q)
      (fun κ q => q * ((2 : ℝ≥0) ^ (κ + 1))⁻¹) := by
  intro κ q D hD
  simp only [sspResourceGame, constCoinResource, rareTrueResource]
  rw [SSP.eval_run_eq_runWith_of_pure_init _ () (by simp),
    SSP.eval_run_eq_runWith_of_pure_init _ () (by simp)]
  refine Game.closeTo_iff_advantage_le.mp ?_
  have hstep : ∀ r (s : Unit),
      CloseTo
        ((OracleComp.sumHandler (m := fun α => Unit → PMF (α × Unit))
          (fun n s => (ProbComp.unifOracle n).map (·, s))
          (fun (_ : Unit) s => Machine.closeEval (pure (false, s)))) r s)
        ((OracleComp.sumHandler (m := fun α => Unit → PMF (α × Unit))
          (fun n s => (ProbComp.unifOracle n).map (·, s))
          (fun (_ : Unit) s =>
            Machine.closeEval ((StateT.lift (ProbOracleComp.sample (rareTrueCoin κ))).run s))) r s)
        ((1 : ℕ) * (((2 : ℝ≥0) ^ (κ + 1) : ℝ≥0)⁻¹ : ℝ≥0∞)) := fun r s => by
    rcases r with n | _
    · exact (CloseTo.refl _).mono zero_le
    · simp only [OracleComp.sumHandler, StateT.run_lift, Machine.closeEval_pure,
        Machine.closeEval_map, Machine.closeEval_sample, bind_pure_comp, Nat.cast_one, one_mul]
      simpa only [PMF.map, Function.comp_def, PMF.pure_bind, PMF.bind_pure] using
        (closeTo_rareTrueCoin κ).symm.map (·, s)
  have hrun := (OracleComp.IsCostBounded.closeTo_runWith (cost := fun _ => 1) hD hstep ()).map
    Prod.fst
  simpa only [ProbOracleComp.runWith, Machine.handle, StateT.run_pure, ENNReal.coe_mul,
    ENNReal.coe_natCast,
    ENNReal.coe_inv (pow_ne_zero (κ + 1) (by norm_num : (2 : ℝ≥0) ≠ 0))] using hrun

/-- Concrete `Game.IndistinguishableWithin` transfer (`hybridClose_indistinguishableWithin_of_ssp`)
at fixed `(A, C, z)` for `coinLeakHybrid` between `constCoinResource false` and `rareTrueResource`.
-/
private theorem coinLeak_close_false_rareTrue_indistinguishableWithin {AdvQ AdvR : Type}
    (A : ExecAdversary 2 Unit Bool Unit ℕ AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool) {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    Game.IndistinguishableWithin
      (hybridCloseGame coinLeakHybrid (constCoinResource false) A C z)
      (hybridCloseGame coinLeakHybrid rareTrueResource A C z)
      (fun _ (pZ : Polynomial ℕ) (Z : Environment 2 Unit Bool AdvQ AdvR) => Z.PolyBounded pZ)
      (fun κ pZ =>
        ((1 + (absorbPoly pZ pA).eval κ * 2 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ (κ + 1))⁻¹) := by
  simpa only [Polynomial.eval_one] using
    hybridClose_indistinguishableWithin_of_ssp coinLeakHybrid
      (constCoinResource false) rareTrueResource A C z
      (fun κ => coinLeakHybrid_isBounded κ C) hA
      (sspResourceGame_false_rareTrue_indistinguishableWithin C)

/-- Concrete `UC.EmulatesWithin` lift (`hybridClose_emulatesWithin_of_ssp`) for `coinLeakHybrid`
between `constCoinResource false` and `rareTrueResource`. -/
private theorem coinLeak_close_false_rareTrue_emulatesWithin :
    EmulatesWithin (coinLeakHybrid.close (constCoinResource false))
      (coinLeakHybrid.close rareTrueResource) Polynomial.X
      (fun pA pZ κ =>
        ((1 + (absorbPoly pZ pA).eval κ * 2 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ (κ + 1))⁻¹) := by
  simpa only [Polynomial.eval_one] using
    hybridClose_emulatesWithin_of_ssp coinLeakHybrid
      (constCoinResource false) rareTrueResource coinLeakHybrid_isBounded
      sspResourceGame_false_rareTrue_indistinguishableWithin

/-- Asymptotic `UC.Emulates` bridge (`hybridClose_emulates_of_ssp`) showing
`coinLeakHybrid.close (constCoinResource false)` UC-emulates
`coinLeakHybrid.close rareTrueResource`. -/
private theorem coinLeak_close_false_rareTrue_emulates :
    Emulates (coinLeakHybrid.close (constCoinResource false))
      (coinLeakHybrid.close rareTrueResource) :=
  hybridClose_emulates_of_ssp coinLeakHybrid (constCoinResource false) rareTrueResource
    coinLeakHybrid_isBounded sspResourceGame_false_rareTrue_indistinguishableWithin
    fun p => by
      simpa only [one_div] using
        (negligible_inv_two_pow_of_le Nat.le_succ).polynomiallyBounded_mul
          (Cslib.PolynomiallyBounded.polynomial_eval p)

/-! ### Tightness and backdoor-mediation separation -/

/-- Explicit `1`-query environment invoking honest party `0` once via `queryParty`. -/
private def coinLeakEnv :
    Environment 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ) :=
  fun _ _ => do
    let r ← queryParty 0 ()
    return r.getD false

private theorem coinLeakEnv_polyBounded : coinLeakEnv.PolyBounded 1 := fun κ z => by
  rw [Polynomial.eval_one]
  simp only [coinLeakEnv, bind_pure_comp]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-- Explicit `1`-query backdoor environment querying only `coinLeakHybrid.onBackdoor` via
`queryAdv`. -/
private def coinLeakBackdoorEnv :
    Environment 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ) :=
  fun _ _ => do
    let r ← queryAdv (Sum.inr ())
    return decide (r = Sum.inr 0)

private theorem eval_coinLeak_close_const (b : Bool) (C : Finset (Fin 2))
    (h0 : (0 : Fin 2) ∉ C) (κ : ℕ) (z : List Bool) :
    hybridCloseGame coinLeakHybrid (constCoinResource b) (dummyAdversary 2 _ _) C z
      coinLeakEnv κ = PMF.pure b := by
  rw [hybridCloseGame, HybridFunctionality.exec_close]
  have hlink :
      ((routeCorrupt C (coinLeakHybrid.toMachine κ C)).link
          (absorbAdversary C (dummyAdversary 2 _ _) coinLeakEnv κ z)) =
        queryNet () := by
    rw [absorbAdversary_dummy]
    simp only [Machine.link, coinLeakEnv, queryParty, Machine.runFrom_map,
      Machine.runFrom_query, routeCorrupt, h0, ↓reduceIte, coinLeakHybrid,
      HybridFunctionality.toMachine, queryNet, ProbOracleComp.sample_pure, StateT.run_bind,
      StateT.run_lift, StateT.run_map, StateT.run_modify, pure_bind, bind_pure_comp, map_pure,
      Functor.map_map, Prod.map_fst, Option.getD_some, id_map']
  rw [hlink]
  simp only [Machine.run, Machine.link, constCoinResource, Machine.runFrom_query, StateT.run_pure,
    ProbOracleComp.sample_pure, bind_pure_comp, map_pure, Machine.closeProgram_pure,
    ProbComp.eval_pure]

/-- Exact distinguishing advantage `1` for `coinLeakEnv` between `constCoinResource true` and
`constCoinResource false` when party `0` is honest (`0 ∉ C`). -/
private theorem coinLeak_advantage_eq_one (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C) (κ : ℕ)
    (z : List Bool) :
    Game.advantage
      (hybridCloseGame coinLeakHybrid (constCoinResource true) (dummyAdversary 2 _ _) C z
        coinLeakEnv κ)
      (hybridCloseGame coinLeakHybrid (constCoinResource false) (dummyAdversary 2 _ _) C z
        coinLeakEnv κ) = 1 := by
  rw [eval_coinLeak_close_const true C h0 κ z, eval_coinLeak_close_const false C h0 κ z]
  simp [Game.advantage, Game.succProbability, PMF.pure_apply]

/-- Tightness witness: `coinLeakEnv.PolyBounded 1` refutes concrete indistinguishability below `1`
between `constCoinResource true` and `constCoinResource false` when party `0` is honest. -/
private theorem coinLeak_not_indistinguishableWithin_lt (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C)
    (κ : ℕ) (z : List Bool) {ε : ℕ → Polynomial ℕ → ℝ≥0} (hε : ε κ 1 < 1) :
    ¬ Game.IndistinguishableWithin
        (hybridCloseGame coinLeakHybrid (constCoinResource true) (dummyAdversary 2 _ _) C z)
        (hybridCloseGame coinLeakHybrid (constCoinResource false) (dummyAdversary 2 _ _) C z)
        (fun _ (pZ : Polynomial ℕ) Z => Z.PolyBounded pZ) ε := by
  intro hind
  have h1 : (1 : ℝ≥0) ≤ ε κ 1 := by
    calc (1 : ℝ≥0)
        = Game.advantage
            (hybridCloseGame coinLeakHybrid (constCoinResource true) (dummyAdversary 2 _ _) C z
              coinLeakEnv κ)
            (hybridCloseGame coinLeakHybrid (constCoinResource false) (dummyAdversary 2 _ _) C z
              coinLeakEnv κ) :=
          (coinLeak_advantage_eq_one C h0 κ z).symm
      _ ≤ ε κ 1 := hind κ 1 coinLeakEnv coinLeakEnv_polyBounded
  exact hε.not_ge h1

/-- Backdoor mediation separation: querying only `coinLeakHybrid.onBackdoor` via
`coinLeakBackdoorEnv` yields distinguishing advantage `0` between any two closed resources `R₁`
and `R₂`. -/
private theorem coinLeak_backdoor_advantage_eq_zero
    (R₁ R₂ : ℕ → Finset (Fin 2) → Machine OracleSpec.empty (netSpec Unit Bool))
    (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    Game.advantage
      (hybridCloseGame coinLeakHybrid R₁ (dummyAdversary 2 _ _) C z coinLeakBackdoorEnv κ)
      (hybridCloseGame coinLeakHybrid R₂ (dummyAdversary 2 _ _) C z coinLeakBackdoorEnv κ) =
      0 := by
  have heval (R : ℕ → Finset (Fin 2) → Machine OracleSpec.empty (netSpec Unit Bool)) :
      hybridCloseGame coinLeakHybrid R (dummyAdversary 2 _ _) C z coinLeakBackdoorEnv κ =
        PMF.pure true := by
    rw [hybridCloseGame, HybridFunctionality.exec_close]
    have hlink :
        ((routeCorrupt C (coinLeakHybrid.toMachine κ C)).link
            (absorbAdversary C (dummyAdversary 2 _ _) coinLeakBackdoorEnv κ z)) =
          pure true := by
      rw [absorbAdversary_dummy]
      simp only [Machine.link, coinLeakBackdoorEnv, queryAdv, Machine.runFrom_map,
        Machine.runFrom_query, routeCorrupt, routeNet, coinLeakHybrid,
        HybridFunctionality.toMachine, ProbOracleComp.sample_pure, pure_bind, bind_pure_comp]
      rfl
    rw [hlink]
    simp only [Machine.run, Machine.link, Machine.runFrom_pure, map_pure,
      Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  rw [heval R₁, heval R₂, Game.advantage_self]

/-! ### Empty-resource independence (`OracleSpec.empty`) -/

private def emptyHybrid : HybridFunctionality 2 Unit Unit Unit Unit OracleSpec.empty where
  State := Unit
  init _ _ := pure ()
  onInput _ _ s := pure (none, s)
  onBackdoor _ s := pure ((), s)

private def emptyIdeal : IdealFunctionality 2 Unit Unit Unit Unit where
  State := Unit
  init _ _ := pure ()
  onInput _ _ s := pure (none, s)
  onBackdoor _ s := pure ((), s)

private def emptyRes (b : Bool) :
    ℕ → Finset (Fin 2) → Machine OracleSpec.empty OracleSpec.empty :=
  fun _ _ => { State := Bool, init := pure b, handle q := q.elim }

/-- Native `OracleSpec.empty` hybrid functionalities and `IdealFunctionality.toHybrid` both have
distinguishing advantage `0` under arbitrary closed `OracleSpec.empty` resources. -/
private theorem empty_close_witness {Resource : Type*}
    (Within : ℕ → Resource →
      Environment 2 Unit Unit (RoutedNetQ 2 Unit Unit) (RoutedNetR Unit Unit) → Prop) :
    Game.IndistinguishableWithin
        (hybridCloseGame emptyHybrid (emptyRes true) (dummyAdversary 2 _ _) ∅ [])
        (hybridCloseGame emptyHybrid (emptyRes false) (dummyAdversary 2 _ _) ∅ [])
        Within (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (hybridCloseGame emptyIdeal.toHybrid (emptyRes true) (dummyAdversary 2 _ _) ∅ [])
        (hybridCloseGame emptyIdeal.toHybrid (emptyRes false) (dummyAdversary 2 _ _) ∅ [])
        Within (fun _ _ => 0) :=
  ⟨hybridClose_empty_indistinguishableWithin emptyHybrid (emptyRes true) (emptyRes false)
      (dummyAdversary 2 _ _) ∅ [] Within,
    hybridClose_empty_indistinguishableWithin emptyIdeal.toHybrid (emptyRes true)
      (emptyRes false) (dummyAdversary 2 _ _) ∅ [] Within⟩

end CslibFrontierTests.Crypto.ConcreteUcHybridFunctionality
