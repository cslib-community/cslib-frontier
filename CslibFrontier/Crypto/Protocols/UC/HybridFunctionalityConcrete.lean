/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.HybridFunctionality
import CslibFrontier.Crypto.Protocols.UC.Machine

/-!
# Concrete Security Bounds and Divergence Breaks for `UC.HybridFunctionality`

This module equips `UC.HybridFunctionality.close`
(`CslibFrontier/Crypto/Protocols/UC/HybridFunctionality.lean`) with `Game.IndistinguishableWithin`
transfers, `UC.EmulatesWithin` / `UC.Emulates` resource-swap bridges, and sharp counterexamples:

* **Concrete SSP resource-swap transfer (`hybridClose_indistinguishableWithin_of_ssp`):**
  Lifts `HybridFunctionality.advantage_close` and
  `HybridFunctionality.isQueryBounded_closeReduction` to a `Game.IndistinguishableWithin` bound
  between `F.close R₁` and `F.close R₂` against `Z.PolyBounded pZ` environments whenever
  `R₁ κ C` and `R₂ κ C` are concretely indistinguishable in `sspResourceGame` against query-bounded
  programs.
* **UC emulation and asymptotic bridge (`hybridClose_emulatesWithin_of_ssp`,
  `hybridClose_emulates_of_ssp`):**
  Packages the concrete bound into `UC.EmulatesWithin` with self-simulation overhead
  `Polynomial.X`, and recovers asymptotic `UC.Emulates` whenever the resulting error surface is
  negligible for all polynomial budgets.
* **Empty-resource independence (`toHybrid_close_indistinguishableWithin`):**
  Any two closed `OracleSpec.empty` resources attached to `F.toHybrid` have `0` distinguishing
  advantage against arbitrary unbounded environments (`Within := fun _ _ _ => True`), because
  `F.toHybrid` never queries the empty resource port.
* **Concrete divergence & mediation separation (`coinLeakHybrid`,
  `not_hybridClose_indistinguishableWithin_lt`,
  `advantage_hybridClose_coinLeak_backdoor_eq_zero`):**
  A `1`-query `coinLeakHybrid` functionality querying a `netSpec Unit Bool` coin resource yields
  exact advantage `1` between `alwaysTrueResource` and `alwaysFalseResource` via a `1`-query
  environment `coinLeakEnv` (refuting `Game.IndistinguishableWithin` below `1` over arbitrary
  `{Within}`), whereas querying only `onBackdoor` preserves exact `0` distinguishing advantage.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped ENNReal NNReal

section HybridConcrete

variable {n : ℕ} {In Out BackQ BackR AdvQ AdvR : Type} {ιG : Type} {G : ιG → Type}

/-- Concrete distinguishing experiment for closing a hybrid functionality `F` with private
resource `R`, indexed by the environment `Z` and security parameter `κ`. -/
@[expose] noncomputable def hybridCloseGame (F : HybridFunctionality n In Out BackQ BackR G)
    (R : ℕ → Finset (Fin n) → Machine OracleSpec.empty G)
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  (exec (F.close R) A C Z κ z).eval

/-- Concrete SSP distinguishing experiment running a query-bounded program `D κ` against closed
resource machine `R κ`. -/
@[expose] noncomputable def sspResourceGame (R : ℕ → Machine OracleSpec.empty G)
    (D : ℕ → ProbOracleComp G Bool) (κ : ℕ) : Game :=
  ((R κ).run (D κ)).eval

/-- **Concrete `HybridFunctionality.close` transfer (`Game.IndistinguishableWithin`):**
if `R₁ (·) C` and `R₂ (·) C` are `εR`-indistinguishable in `sspResourceGame` against query-bounded
programs, `(F.toMachine κ C').IsBounded (pF.eval κ)`, and `A.PolyBounded pA`, then `F.close R₁`
and `F.close R₂` are concretely indistinguishable against `Z.PolyBounded pZ` environments with
explicit query-budget translation `pF.eval κ + (absorbPoly pZ pA).eval κ * (pF.eval κ + 1)`. -/
theorem hybridClose_indistinguishableWithin_of_ssp
    (F : HybridFunctionality n In Out BackQ BackR G)
    (R₁ R₂ : ℕ → Finset (Fin n) → Machine OracleSpec.empty G)
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    {pF pA : Polynomial ℕ} {εR : ℕ → ℕ → ℝ≥0}
    (hF : ∀ κ C', (F.toMachine κ C').IsBounded (pF.eval κ))
    (hA : A.PolyBounded pA)
    (hR : Game.IndistinguishableWithin
      (sspResourceGame fun κ => R₁ κ C) (sspResourceGame fun κ => R₂ κ C)
      (fun κ q (D : ℕ → ProbOracleComp G Bool) => OracleComp.IsQueryBounded (D κ) q) εR) :
    Game.IndistinguishableWithin (hybridCloseGame F R₁ A C z) (hybridCloseGame F R₂ A C z)
      (fun _ (pZ : Polynomial ℕ) (Z : Environment n In Out AdvQ AdvR) => Z.PolyBounded pZ)
      (fun κ pZ => εR κ (pF.eval κ + (absorbPoly pZ pA).eval κ * (pF.eval κ + 1))) := by
  intro κ pZ Z hZ
  have hqb := HybridFunctionality.isQueryBounded_closeReduction
    (F := F) (A := A) (Z := Z) (pF := pF) (pA := pA) (pZ := pZ) hF hA hZ C κ z
  rw [hybridCloseGame, hybridCloseGame, ← UC.advantage]
  rw [HybridFunctionality.advantage_close F R₁ R₂ A C Z κ z, SSP.advantage]
  exact hR κ (pF.eval κ + (absorbPoly pZ pA).eval κ * (pF.eval κ + 1))
    (fun κ' => (routeCorrupt C (F.toMachine κ' C)).link (absorbAdversary C A Z κ' z)) hqb

/-- **Query-budget-indexed concrete transfer (`Nat` resource):** specialization of
`hybridClose_indistinguishableWithin_of_ssp` when the environment call budget is given by a
polynomial `Polynomial.C q` (`Within := fun κ q Z => Z.PolyBounded (Polynomial.C q)`). -/
theorem hybridClose_indistinguishableWithin_const_of_ssp
    (F : HybridFunctionality n In Out BackQ BackR G)
    (R₁ R₂ : ℕ → Finset (Fin n) → Machine OracleSpec.empty G)
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    {pF pA : Polynomial ℕ} {εR : ℕ → ℕ → ℝ≥0}
    (hF : ∀ κ C', (F.toMachine κ C').IsBounded (pF.eval κ))
    (hA : A.PolyBounded pA)
    (hR : Game.IndistinguishableWithin
      (sspResourceGame fun κ => R₁ κ C) (sspResourceGame fun κ => R₂ κ C)
      (fun κ q (D : ℕ → ProbOracleComp G Bool) => OracleComp.IsQueryBounded (D κ) q) εR) :
    Game.IndistinguishableWithin (hybridCloseGame F R₁ A C z) (hybridCloseGame F R₂ A C z)
      (fun _ (qZ : ℕ) (Z : Environment n In Out AdvQ AdvR) => Z.PolyBounded (Polynomial.C qZ))
      (fun κ qZ =>
        εR κ (pF.eval κ + (absorbPoly (Polynomial.C qZ) pA).eval κ * (pF.eval κ + 1))) :=
  (hybridClose_indistinguishableWithin_of_ssp F R₁ R₂ A C z hF hA hR).of_within
    (fun _ qZ => Polynomial.C qZ) (fun _ _ _ hZ => hZ)

/-- **Concrete `UC.EmulatesWithin` lift for `HybridFunctionality.close`:** if `R₁ κ C` and
`R₂ κ C` are uniformly `εR`-indistinguishable in `sspResourceGame` across all `C` and `(F.toMachine
κ C).IsBounded (pF.eval κ)`, then `F.close R₁` emulates `F.close R₂` with self-simulation overhead
`Polynomial.X`. -/
theorem hybridClose_emulatesWithin_of_ssp
    (F : HybridFunctionality n In Out BackQ BackR G)
    (R₁ R₂ : ℕ → Finset (Fin n) → Machine OracleSpec.empty G)
    {pF : Polynomial ℕ} {εR : ℕ → ℕ → ℝ≥0}
    (hF : ∀ κ C, (F.toMachine κ C).IsBounded (pF.eval κ))
    (hR : ∀ C, Game.IndistinguishableWithin
      (sspResourceGame fun κ => R₁ κ C) (sspResourceGame fun κ => R₂ κ C)
      (fun κ q (D : ℕ → ProbOracleComp G Bool) => OracleComp.IsQueryBounded (D κ) q) εR) :
    EmulatesWithin (F.close R₁) (F.close R₂) Polynomial.X
      (fun pA pZ κ => εR κ (pF.eval κ + (absorbPoly pZ pA).eval κ * (pF.eval κ + 1))) := by
  intro AdvQ AdvR A pA hA
  refine ⟨A, pA, hA, SimPolyBound.refl pA, fun C Z pZ hZ κ z => ?_⟩
  exact hybridClose_indistinguishableWithin_of_ssp F R₁ R₂ A C z hF hA (hR C) κ pZ Z hZ

/-- **Asymptotic UC emulation bridge for `HybridFunctionality.close`:** if the translated concrete
SSP resource bound is negligible for every pair of polynomial adversary and environment budgets,
then `F.close R₁` asymptotically UC-emulates `F.close R₂`. -/
theorem hybridClose_emulates_of_ssp
    (F : HybridFunctionality n In Out BackQ BackR G)
    (R₁ R₂ : ℕ → Finset (Fin n) → Machine OracleSpec.empty G)
    {pF : Polynomial ℕ} {εR : ℕ → ℕ → ℝ≥0}
    (hF : ∀ κ C, (F.toMachine κ C).IsBounded (pF.eval κ))
    (hR : ∀ C, Game.IndistinguishableWithin
      (sspResourceGame fun κ => R₁ κ C) (sspResourceGame fun κ => R₂ κ C)
      (fun κ q (D : ℕ → ProbOracleComp G Bool) => OracleComp.IsQueryBounded (D κ) q) εR)
    (hneg : ∀ pA pZ : Polynomial ℕ,
      Negligible (fun κ => εR κ (pF.eval κ + (absorbPoly pZ pA).eval κ * (pF.eval κ + 1)))) :
    Emulates (F.close R₁) (F.close R₂) :=
  (hybridClose_emulatesWithin_of_ssp F R₁ R₂ hF hR).emulates hneg

/-! ### Empty-resource independence for `IdealFunctionality.toHybrid` -/

private theorem empty_machine_eval_run_eq {α : Type}
    (R : Machine OracleSpec.empty OracleSpec.empty)
    (prog : ProbOracleComp OracleSpec.empty α) :
    (R.run prog).eval = (Machine.closeProgram prog).eval := by
  have hrw : ∀ s, Prod.fst <$> R.runFrom prog s = prog := by
    intro s
    induction prog using OracleComp.induction generalizing s with
    | pure a =>
      rw [Machine.runFrom_pure, map_pure]
    | query_bind q _ ih =>
      simp only [PFunctor.FreeM.bind_eq_bind]
      rcases q with k | e
      · change Prod.fst <$> R.runFrom
            (ProbOracleComp.sample (ProbComp.unifFin k) >>= _) s = _
        rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, map_bind]
        exact bind_congr fun a => ih a s
      · exact e.elim
  simp only [Machine.run, Machine.link]
  change (Machine.closeProgram (ProbOracleComp.sample R.init >>= fun s =>
      Prod.fst <$> R.runFrom prog s)).eval = _
  simp_rw [hrw]
  rw [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind,
    PMF.bind_const]

/-- **Concrete empty-resource independence (`Game.IndistinguishableWithin`):** `F.toHybrid` makes no
queries to `OracleSpec.empty`, so closing it with any two `OracleSpec.empty` resources gives `0`
distinguishing advantage against arbitrary environments (`Within := fun _ _ _ => True`). -/
theorem toHybrid_close_indistinguishableWithin
    (F : IdealFunctionality n In Out BackQ BackR)
    (R₁ R₂ : ℕ → Finset (Fin n) → Machine OracleSpec.empty OracleSpec.empty)
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool) {Resource : Type*}
    (Within : ℕ → Resource → Environment n In Out AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (hybridCloseGame F.toHybrid R₁ A C z) (hybridCloseGame F.toHybrid R₂ A C z)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  rw [hybridCloseGame, hybridCloseGame, ← UC.advantage,
    HybridFunctionality.advantage_close F.toHybrid R₁ R₂ A C Z κ z, SSP.advantage,
    Experiment.advantage]
  rw [empty_machine_eval_run_eq, empty_machine_eval_run_eq]
  simp

/-! ### Concrete divergence and mediated-access counterexamples (`coinLeakHybrid`) -/

/-- Minimal `2`-party hybrid functionality with a private outgoing coin port `netSpec Unit Bool`:
party `0` queries `()` once, stores the last bit and call count, and returns `some b`; party `1`
returns `none`; the backdoor returns only the cumulative call count `ℕ`. -/
@[expose] def coinLeakHybrid :
    HybridFunctionality 2 Unit Bool Unit ℕ (netSpec Unit Bool) where
  State := Option Bool × ℕ
  init _ _ := pure (none, 0)
  onInput i _ :=
    if i = 0 then do
      let b ← StateT.lift (ProbOracleComp.query (spec := netSpec Unit Bool) ())
      modify fun s => (some b, s.2 + 1)
      return some b
    else
      return none
  onBackdoor _ := do
    let s ← get
    return s.2

/-- Closed private resource always answering `true`. -/
@[expose] def alwaysTrueResource :
    ℕ → Finset (Fin 2) → Machine OracleSpec.empty (netSpec Unit Bool) :=
  fun _ _ => { State := Unit, init := pure (), handle _ := pure true }

/-- Closed private resource always answering `false`. -/
@[expose] def alwaysFalseResource :
    ℕ → Finset (Fin 2) → Machine OracleSpec.empty (netSpec Unit Bool) :=
  fun _ _ => { State := Unit, init := pure (), handle _ := pure false }

/-- Explicit `1`-query environment invoking honest party `0` once and outputting the returned bit.
-/
@[expose] def coinLeakEnv :
    Environment 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ) :=
  fun _ _ => do
    let r ← ProbOracleComp.query
      (spec := execSpec 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ))
      (Sum.inl (0, ()))
    return r.getD false

/-- Explicit `1`-query backdoor environment querying only `coinLeakHybrid.onBackdoor`. -/
@[expose] def coinLeakBackdoorEnv :
    Environment 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ) :=
  fun _ _ => do
    let r ← ProbOracleComp.query
      (spec := execSpec 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ))
      (Sum.inr (Sum.inr ()))
    return decide (r = Sum.inr 0)

/-- Dummy adversary for `coinLeakHybrid`'s routed network port. -/
abbrev coinLeakDummyAdv :
    ExecAdversary 2 Unit Bool Unit ℕ (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ) :=
  dummyAdversary 2 (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ)

private theorem eval_coinLeak_close_const (b : Bool)
    (R : ℕ → Finset (Fin 2) → Machine OracleSpec.empty (netSpec Unit Bool))
    (hR : R = fun _ _ => { State := Unit, init := pure (), handle _ := pure b })
    (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C) (κ : ℕ) (z : List Bool) :
    hybridCloseGame coinLeakHybrid R coinLeakDummyAdv C z coinLeakEnv κ = PMF.pure b := by
  subst hR
  rw [hybridCloseGame, HybridFunctionality.exec_close]
  have hlink :
      ((routeCorrupt C (coinLeakHybrid.toMachine κ C)).link
          (absorbAdversary C coinLeakDummyAdv coinLeakEnv κ z)) =
        ProbOracleComp.query (spec := netSpec Unit Bool) () := by
    rw [coinLeakDummyAdv, absorbAdversary_dummy]
    simp only [coinLeakEnv, Machine.link]
    have hinit1 : (routeCorrupt C (coinLeakHybrid.toMachine κ C)).init =
        pure ((none, 0) : Option Bool × ℕ) := rfl
    erw [hinit1, ProbOracleComp.sample_pure, pure_bind]
    erw [Machine.runFrom_bind, Machine.runFrom_query]
    dsimp only [routeCorrupt]
    simp only [coinLeakHybrid, HybridFunctionality.toMachine, h0, ↓reduceIte,
      StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
      pure_bind, Machine.runFrom_pure, map_pure, map_bind]
    rfl
  rw [hlink]
  simp only [Machine.run, Machine.link, ProbOracleComp.sample_pure, pure_bind]
  erw [Machine.runFrom_query, StateT.run_pure]
  simp [Machine.closeProgram_pure, ProbComp.eval_pure]

/-- Exact distinguishing advantage `1` for `coinLeakEnv` between `alwaysTrueResource` and
`alwaysFalseResource` when party `0` is honest (`0 ∉ C`). -/
theorem advantage_hybridClose_coinLeak_eq_one (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C)
    (κ : ℕ) (z : List Bool) :
    Game.advantage
      (hybridCloseGame coinLeakHybrid alwaysTrueResource coinLeakDummyAdv C z coinLeakEnv κ)
      (hybridCloseGame coinLeakHybrid alwaysFalseResource coinLeakDummyAdv C z coinLeakEnv κ) =
      1 := by
  rw [eval_coinLeak_close_const true alwaysTrueResource rfl C h0 κ z,
    eval_coinLeak_close_const false alwaysFalseResource rfl C h0 κ z]
  simp [Game.advantage, Game.succProbability, PMF.pure_apply]

/-- **Sharp resource-divergence counterexample:** over any `{Within}` admitting `coinLeakEnv`,
`hybridCloseGame coinLeakHybrid alwaysTrueResource` and `alwaysFalseResource` refute
`Game.IndistinguishableWithin` below `1`. -/
theorem not_hybridClose_indistinguishableWithin_lt (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C)
    (z : List Bool) {Resource : Type*}
    {Within : ℕ → Resource →
      Environment 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hZ : Within κ r coinLeakEnv) (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (hybridCloseGame coinLeakHybrid alwaysTrueResource coinLeakDummyAdv C z)
      (hybridCloseGame coinLeakHybrid alwaysFalseResource coinLeakDummyAdv C z)
      Within ε := by
  intro hind
  have h1 : (1 : ℝ≥0) ≤ ε κ r := by
    calc (1 : ℝ≥0)
        = Game.advantage
            (hybridCloseGame coinLeakHybrid alwaysTrueResource coinLeakDummyAdv C z coinLeakEnv κ)
            (hybridCloseGame coinLeakHybrid alwaysFalseResource coinLeakDummyAdv C z
              coinLeakEnv κ) :=
          (advantage_hybridClose_coinLeak_eq_one C h0 κ z).symm
      _ ≤ ε κ r := hind κ r coinLeakEnv hZ
  exact hε.not_ge h1

/-- **Backdoor mediation separation:** an environment `coinLeakBackdoorEnv` that only queries
`coinLeakHybrid.onBackdoor` sees advantage `0` between `alwaysTrueResource` and
`alwaysFalseResource` for any corruption set `C`. -/
theorem advantage_hybridClose_coinLeak_backdoor_eq_zero (C : Finset (Fin 2)) (κ : ℕ)
    (z : List Bool) :
    Game.advantage
      (hybridCloseGame coinLeakHybrid alwaysTrueResource coinLeakDummyAdv C z
        coinLeakBackdoorEnv κ)
      (hybridCloseGame coinLeakHybrid alwaysFalseResource coinLeakDummyAdv C z
        coinLeakBackdoorEnv κ) = 0 := by
  have heval (b : Bool)
      (R : ℕ → Finset (Fin 2) → Machine OracleSpec.empty (netSpec Unit Bool))
      (hR : R = fun _ _ => { State := Unit, init := pure (), handle _ := pure b }) :
      hybridCloseGame coinLeakHybrid R coinLeakDummyAdv C z coinLeakBackdoorEnv κ =
        PMF.pure true := by
    subst hR
    rw [hybridCloseGame, HybridFunctionality.exec_close]
    have hlink :
        ((routeCorrupt C (coinLeakHybrid.toMachine κ C)).link
            (absorbAdversary C coinLeakDummyAdv coinLeakBackdoorEnv κ z)) =
          pure true := by
      rw [coinLeakDummyAdv, absorbAdversary_dummy]
      simp only [coinLeakBackdoorEnv, Machine.link]
      have hinit1 : (routeCorrupt C (coinLeakHybrid.toMachine κ C)).init =
          pure ((none, 0) : Option Bool × ℕ) := rfl
      erw [hinit1, ProbOracleComp.sample_pure, pure_bind]
      erw [Machine.runFrom_bind, Machine.runFrom_query]
      dsimp only [routeCorrupt]
      simp only [routeNet, coinLeakHybrid, HybridFunctionality.toMachine, Machine.runFrom_pure,
        MonadState.get]
      rfl
    rw [hlink]
    simp only [Machine.run, Machine.link, ProbOracleComp.sample_pure, pure_bind]
    erw [Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure]
  rw [heval true alwaysTrueResource rfl, heval false alwaysFalseResource rfl]
  simp

end HybridConcrete

end Cslib.Crypto.Protocols.UC
