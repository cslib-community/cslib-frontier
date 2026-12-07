/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.FirstOrder.Operator.InflationaryFixedPoint
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests: First-Order Logic with Inflationary Fixed Points and Gurevich–Shelah (`FO(IFP) = FO(LFP)`)

Concrete finite witnesses exercising:
* Inflationary stabilization of non-monotone operators (`R ↦ Rᶜ` and a 2-stage non-monotone toggle),
  contrasting `IFP.ifpVal` (`Set.univ`) with oscillating `PFP.pfpVal` (`∅`), and verifying
  `IFP.ifpVal_eq_pfpVal_inflate`.
* Gurevich–Shelah translation `IFP.toLFP` on a non-positive `FO(IFP)` formula (failing
  `LFP.policy`, accepted by `IFP.policy`) across all domain-size regimes (`|M| = 2`, `|M| = 1`,
  and `|M| = 0`), plus a nested non-monotone `FO(IFP)` formula on `Fin 2`.
* Forward embedding `IFP.realize_lfp_eq_ifp` on a checked positive `FO(LFP)` formula.
-/

set_option linter.privateModule false

open FirstOrder Language Cslib.Logic Cslib.Logic.FO

namespace CslibFrontierTests.Logics.FirstOrder.Operator.InflationaryFixedPoint

/-! ### 1. Non-monotone inflationary stabilization vs oscillating `PFP` -/

/-- Under inflationary semantics, `R ↦ Rᶜ` fills `Set.univ` at stage 1 and stabilizes immediately,
unlike `PFP.pfpVal` where `R ↦ Rᶜ` oscillates to `∅`. -/
example : IFP.ifpVal (fun R : Set (Fin 2) => Rᶜ) = Set.univ := by
  have h1 : IFP.stage (fun R : Set (Fin 2) => Rᶜ) 1 = Set.univ := by
    rw [IFP.stage_one, Set.compl_empty]
  have hfix : IFP.stage (fun R : Set (Fin 2) => Rᶜ) 2 =
      IFP.stage (fun R : Set (Fin 2) => Rᶜ) 1 := by
    rw [IFP.stage_succ, h1, Set.univ_union]
  rw [IFP.ifpVal_eq_of_fix hfix, h1]

private noncomputable def twoStageNonMono (S : Set (Fin 3)) : Set (Fin 3) :=
  by classical exact if (0 : Fin 3) ∈ S then {1, 2} else {0}

/-- A genuinely non-monotone operator taking 2 inflationary stages to stabilize on `Fin 3`,
agreeing with `PFP.pfpVal (IFP.inflate twoStageNonMono)`. -/
example : ¬ Monotone twoStageNonMono ∧ IFP.ifpVal twoStageNonMono = Set.univ ∧
    IFP.ifpVal twoStageNonMono = PFP.pfpVal (IFP.inflate twoStageNonMono) := by
  refine ⟨?_, ?_, IFP.ifpVal_eq_pfpVal_inflate twoStageNonMono⟩
  · intro hmono
    have h0 : (0 : Fin 3) ∈ twoStageNonMono ∅ := by simp [twoStageNonMono]
    have h0' : (0 : Fin 3) ∈ twoStageNonMono Set.univ := hmono (Set.empty_subset _) h0
    simp [twoStageNonMono] at h0'
  · have h1 : IFP.stage twoStageNonMono 1 = {(0 : Fin 3)} := by
      simp [IFP.stage_one, twoStageNonMono]
    have h2 : IFP.stage twoStageNonMono 2 = Set.univ := by
      rw [IFP.stage_succ, h1]
      ext x
      fin_cases x <;> simp [twoStageNonMono]
    have hfix : IFP.stage twoStageNonMono 3 = IFP.stage twoStageNonMono 2 := by
      rw [IFP.stage_succ, h2, Set.univ_union]
    rw [IFP.ifpVal_eq_of_fix hfix, h2]

/-! ### 2. Gurevich–Shelah `toLFP` on non-positive `FO(IFP)` across `|M| = 2, 1, 0` -/

private def nonPosIFP : IFP.Formula Language.empty [] (Fin 1) :=
  IFP.ifp (.neg (.rel .here ![.var (.inr 0)])) ![.var 0]

/-- `nonPosIFP` is rejected by `LFP.policy` (negative self-reference), accepted by `IFP.policy`,
and compiled by `IFP.toLFP` into a checked positive `FO(LFP)` formula. -/
example : nonPosIFP.wellFormed LFP.policy = false ∧
    nonPosIFP.wellFormed IFP.policy = true ∧
    (IFP.toLFP nonPosIFP).val.wellFormed LFP.policy = true :=
  ⟨by decide, PFP.wellFormed_eq_true nonPosIFP, (IFP.toLFP nonPosIFP).property⟩

private theorem realize_nonPosIFP {M : Type} [Language.empty.Structure M] (x : M) :
    nonPosIFP.Realize IFP.interpretation ScopedEnv.empty ![x] := by
  rw [nonPosIFP, IFP.realize_ifp]
  refine IFP.stage_subset_ifpVal _ 1 ?_
  rw [IFP.stage_one]
  change ¬ (fun _ : Fin 1 => x) ∈ (∅ : Set (Fin 1 → M))
  exact Set.notMem_empty _

private local instance : Language.empty.Structure (Fin 2) where
  funMap f := Empty.elim f
  RelMap r := Empty.elim r

private local instance : Language.empty.Structure Unit where
  funMap f := Empty.elim f
  RelMap r := Empty.elim r

private local instance : Language.empty.Structure Empty where
  funMap f := Empty.elim f
  RelMap r := Empty.elim r

/-- On `Fin 2` (`|M| ≥ 2`, stage-comparison branch), `IFP.toLFP nonPosIFP` holds on every
element. -/
example (x : Fin 2) : (IFP.toLFP nonPosIFP).Realize ScopedEnv.empty ![x] :=
  (IFP.realize_toLFP nonPosIFP ScopedEnv.empty ![x]).mpr (realize_nonPosIFP x)

/-- On `Unit` (`|M| = 1`, subsingleton branch), `IFP.toLFP nonPosIFP` holds. -/
example : (IFP.toLFP nonPosIFP).Realize ScopedEnv.empty ![()] :=
  (IFP.realize_toLFP nonPosIFP ScopedEnv.empty ![()]).mpr (realize_nonPosIFP ())

/-- On `Empty` (`|M| = 0`), a closed sentence wrapping `nonPosIFP` under `∃` is falsified equally by
`IFP.toLFP` and `IFP.interpretation`. -/
private def closedNonPos : IFP.Formula Language.empty [] Empty :=
  .ex (IFP.ifp (.neg (.rel .here ![.var (.inr 0)])) ![.var none])

example : ¬ (IFP.toLFP closedNonPos).Realize (M := Empty) ScopedEnv.empty Empty.elim := by
  rw [IFP.realize_toLFP]
  rintro ⟨x, -⟩
  exact Empty.elim x

/-- Nested non-monotone `FO(IFP)` sentence (nullary `IFP` over `closedNonPos`) compiled by
`IFP.toLFP` holds on `Fin 2`. -/
private def nestedNonPos : IFP.Formula Language.empty [] Empty :=
  IFP.ifp (k := 0) (.conj (.neg (.rel .here Fin.elim0)) (.ex
    (IFP.ifp (.neg (.rel .here ![.var (.inr 0)])) ![.var none]))) Fin.elim0

example : (IFP.toLFP nestedNonPos).Realize (M := Fin 2) ScopedEnv.empty Empty.elim := by
  rw [IFP.realize_toLFP, nestedNonPos, IFP.realize_ifp]
  refine IFP.stage_subset_ifpVal _ 1 ?_
  rw [IFP.stage_one]
  refine ⟨Set.notMem_empty _, 0, ?_⟩
  rw [IFP.realize_ifp]
  refine IFP.stage_subset_ifpVal _ 1 ?_
  rw [IFP.stage_one]
  exact Set.notMem_empty _

/-! ### 3. Forward embedding `FO(LFP) ⊆ FO(IFP)` -/

/-- A checked positive `FO(LFP)` formula agrees under `LFP.interpretation` and `IFP.interpretation`
on every finite structure (`IFP.realize_lfp_eq_ifp`). -/
example :
    let φ : LFP.RawFormula Language.empty [] (Fin 1) :=
      LFP.lfp (.ofFO ((Term.var (.inr 0)).equal (.var (.inr 0)))) ![.var 0]
    φ.Realize (M := Fin 2) LFP.interpretation ScopedEnv.empty ![0] ↔
      φ.Realize (M := Fin 2) IFP.interpretation ScopedEnv.empty ![0] :=
  IFP.realize_lfp_eq_ifp _ (by decide) ScopedEnv.empty ![0]

end CslibFrontierTests.Logics.FirstOrder.Operator.InflationaryFixedPoint
