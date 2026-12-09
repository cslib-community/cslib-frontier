/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.HetMultiSessionConcrete

/-!
# Concrete heterogeneous multi-session UC composition and sharpness tests

Non-vacuous concrete witnesses checking `HetMultiSessionConcrete.lean`:
1. **Budgets & composition (`m = 2`, `ε 0 ≠ ε 1`):** the pointwise bounds
   `hetSessionRouter_isBounded`, `composeHetFamily_isBounded`, `pkgComposeHetFamily_isBounded`,
   `absorbHetMultiHybrid_isQueryBounded`, and `pkgAbsorbHetMultiHybrid_isQueryBounded`;
   the per-session polynomial lifts
   `hetMultiHybridSim_polyBounded_family`, `pkgMultiHybridSim_polyBounded_family`, and
   `hetSessionHopEnv_polyBounded_family` at the distinct budgets `1` and `X + 1`; and
   `EmulatesDummyWithin.pkgComposeHetFamily_het`, `EmulatesDummyWithin.composeHetFamily_het`, and
   `EmulatesWithin.composeHetFamily_het` (`Fin 1 → Fin 2` vs `Fin 2 → Fin 3`, `1/10 ≠ 3/10`, `2/5`).
2. **Transitive composition (`EmulatesDummyWithin.trans`):** non-dummy `1`-query simulator
   `hetOuterSim` realizing `hetConstFalseIdeal` (`0` error), composed with `m = 2` (`2/5`, `11`).
3. **Heterogeneous sharpness (`m = 3`):** `62/125` OR, Bonferroni `[49/100, 3/5]`, zero-overlap
   (`2/5`), selector (`1/5`), and refutations (`ucWithinCalls`, custom `Within`,
   `EmulatesDummyWithin`, `EmulatesWithin`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcHetMultiSession

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

private abbrev HetSharpNQ (m : ℕ) :=
  HetMultiNetQ m Unit fun j => RoutedNetQ 2 (Fin (j + 1)) (Fin (j + 1))

private abbrev HetSharpNR (m : ℕ) := Unit ⊕ ((j : Fin m) × RoutedNetR (Fin (j + 2)) Unit)

private abbrev HetSharpAdv (m : ℕ) :=
  ExecAdversary 2 Unit Bool (HetSharpNQ m) (HetSharpNR m)
    (RoutedNetQ 2 Unit (HetSharpNQ m)) (RoutedNetR Bool (HetSharpNR m))

private noncomputable abbrev hetReal {m : ℕ} (w : Fin m → ℕ) :=
  composeHetFamily (hetSharpOuter m 2) (hetSharpReal 2 w 10 (by omega))

private abbrev hetIdeal (m : ℕ) :=
  composeHetFamily (hetSharpOuter m 2) fun j : Fin m => (hetSharpIdeal 2 j).toProtocol

/-! ### 1. Heterogeneous 2-session call budgets and composition (`ε 0 ≠ ε 1`) -/

private def wHet2 : Fin 2 → ℕ := fun j => if j.val = 0 then 1 else 3
private theorem hwHet2 : ∀ j, wHet2 j ≤ 10 := fun j => by fin_cases j <;> simp [wHet2]
private noncomputable def εHet2 : Fin 2 → ℝ≥0 := fun j => (wHet2 j : ℝ≥0) / (10 : ℕ)

private theorem εHet2_ne_and_sum : εHet2 0 ≠ εHet2 1 ∧ (∑ j : Fin 2, εHet2 j) = (2 / 5 : ℝ≥0) := by
  rw [Fin.sum_univ_two]
  simp only [εHet2, wHet2, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
  constructor <;> norm_num

/-- Distinct per-session polynomial budgets `1` and `X + 1`. -/
private noncomputable def pHet2 : Fin 2 → Polynomial ℕ :=
  fun j => if j.val = 0 then 1 else Polynomial.X + 1

private theorem one_le_pHet2 (j : Fin 2) (κ : ℕ) : 1 ≤ (pHet2 j).eval κ := by
  fin_cases j <;> simp [pHet2]

private theorem sum_pHet2 : ∑ j : Fin 2, pHet2 j = 1 + (Polynomial.X + 1) := by
  simp [Fin.sum_univ_two, pHet2]

private abbrev hetDummy (j : Fin 2) :=
  dummyAdversary 2 (RoutedNetQ 2 (Fin (j + 1)) (Fin (j + 1))) (RoutedNetR (Fin (j + 2)) Unit)

private abbrev hetPkg2 := hetReplyPkg 2 (fun j : Fin 2 => Fin (j + 2)) fun _ => Unit

private theorem hetSharp2_budgets_test (C : Finset (Fin 2)) (i₀ j₀ : Fin 2) (κ : ℕ)
    (z : List Bool) :
    (hetSessionRouter C fun j => hetSharpReal 2 wHet2 10 (by omega) j κ C).IsBounded 2 ∧
      (hetReal wHet2 κ C).IsBounded 11 ∧
      (pkgComposeHetFamily hetPkg2 (hetSharpOuter 2 2) (hetSharpReal 2 wHet2 10 (by omega))
        κ C).IsBounded 11 ∧
      OracleComp.IsQueryBounded (absorbHetMultiHybrid (NQ := fun j => Fin (j + 1))
        (NR := fun _ => Unit) C (hetSharpOuter 2 2) (hetSharpEnv i₀) κ z) 7 ∧
      OracleComp.IsQueryBounded (pkgAbsorbHetMultiHybrid (NQ := fun j => Fin (j + 1)) hetPkg2 C
        (hetSharpOuter 2 2) (hetSharpEnv i₀) κ z) 7 ∧
      (hetMultiHybridSim (In := Unit) (Out := Bool) (NetQ := Unit) (NetR := Unit)
        hetDummy).PolyBounded (Polynomial.C 2 * (1 + (Polynomial.X + 1)) + 1) ∧
      (pkgMultiHybridSim (In := Unit) (Out := Bool) (NetQ := Unit) (NetR := Unit) hetPkg2 hetPkg2
        hetDummy).PolyBounded (Polynomial.C 2 * (1 + (Polynomial.X + 1)) + 1) ∧
      (hetSessionHopEnv C (hetSharpOuter 2 2) (hetSharpReal 2 wHet2 10 (by omega))
        (fun j => (hetSharpIdeal 2 j).toProtocol) hetDummy (hetSharpEnv i₀) j₀).PolyBounded
        (sessionHopPoly 2 1 2 (1 + (Polynomial.X + 1)) 0 (1 + (Polynomial.X + 1))) := by
  have hReal (j : Fin 2) := hetSharpReal_isBounded wHet2 10 (by omega) j κ C
  have hSD (j : Fin 2) : (hetDummy j).PolyBounded (pHet2 j) := fun κ' C' =>
    (by simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded 2 _ _ κ' C' :
      (hetDummy j κ' C').IsBounded 1).mono (one_le_pHet2 j κ')
  refine ⟨(hetSessionRouter_isBounded hReal).mono (by simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hb := composeHetFamily_isBounded (hetSharpOuter_isBounded 2 2 κ C) hReal
    rw [Fin.sum_univ_two] at hb
    exact hb.mono (by dsimp only [hetComposeBound]; norm_num)
  · have hb := pkgComposeHetFamily_isBounded hetPkg2 (hetSharpOuter_isBounded 2 2 κ C) hReal
    rw [Fin.sum_univ_two] at hb
    exact hb.mono (by dsimp only [hetComposeBound]; norm_num)
  · simpa only [ucAbsorbBound] using absorbHetMultiHybrid_isQueryBounded C
      (hetSharpOuter_isBounded 2 2 κ C) (hetSharpEnv_withinCalls i₀ C z κ)
  · simpa only [ucAbsorbBound] using pkgAbsorbHetMultiHybrid_isQueryBounded hetPkg2 C
      (hetSharpOuter_isBounded 2 2 κ C) (hetSharpEnv_withinCalls i₀ C z κ)
  · simpa only [sum_pHet2] using hetMultiHybridSim_polyBounded_family hSD
  · simpa only [sum_pHet2] using pkgMultiHybridSim_polyBounded_family hetPkg2 hetPkg2 hSD
  · simpa only [sum_pHet2, Finset.sum_const_zero] using hetSessionHopEnv_polyBounded_family C
      (pρ := 2) (pφ := fun _ => 0)
      (fun κ' C' => by simpa only [Polynomial.eval_ofNat] using hetSharpOuter_isBounded 2 2 κ' C')
      (fun j κ' C' =>
        (hetSharpReal_isBounded wHet2 10 (by omega) j κ' C').mono (one_le_pHet2 j κ'))
      (fun j κ' C' => by simpa only [Polynomial.eval_zero] using hetSharpIdeal_isBounded j κ' C')
      hSD (hetSharpEnv_polyBounded i₀) j₀

private theorem hetSharp_compose_tests :
    EmulatesDummyWithin (pkgComposeHetFamily hetPkg2 (hetSharpOuter 2 2)
        (hetSharpReal 2 wHet2 10 (by omega)))
      (pkgComposeHetFamily hetPkg2 (hetSharpOuter 2 2) fun j => (hetSharpIdeal 2 j).toProtocol)
      5 (fun _ _ => (2 / 5 : ℝ≥0)) ∧
    EmulatesDummyWithin (hetReal wHet2) (hetIdeal 2) 5 (fun _ _ => (2 / 5 : ℝ≥0)) ∧
      EmulatesWithin (hetReal wHet2) (hetIdeal 2)
        (compSimPoly (Polynomial.C 2 * (∑ _j : Fin 2, (compSimPoly 1).comp (Polynomial.X + 1))
          + 1)) (fun _ _ _ => (2 / 5 : ℝ≥0)) := by
  have hpoly : (Polynomial.C 2 * (∑ _j : Fin 2, (1 : Polynomial ℕ)) + 1) = (5 : Polynomial ℕ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  have hρ : (hetSharpOuter 2 2).PolyBounded 2 := fun κ C => by
    simpa only [Polynomial.eval_ofNat] using hetSharpOuter_isBounded 2 2 κ C
  have hπ (j : Fin 2) : (hetSharpReal 2 wHet2 10 (by omega) j).PolyBounded 1 := fun κ C => by
    simpa only [Polynomial.eval_one] using hetSharpReal_isBounded wHet2 10 (by omega) j κ C
  have hφ (j : Fin 2) : (hetSharpIdeal 2 j).toProtocol.PolyBounded 0 := fun κ C => by
    simpa only [Polynomial.eval_zero] using hetSharpIdeal_isBounded j κ C
  have hD (j : Fin 2) : EmulatesDummyWithin (hetSharpReal 2 wHet2 10 (by omega) j)
      (hetSharpIdeal 2 j).toProtocol 1 (fun _ _ => εHet2 j) := by
    simpa only [εHet2] using hetSharp_emulatesDummyWithin wHet2 10 (by omega) hwHet2 j
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hpoly, εHet2_ne_and_sum.2] using
      EmulatesDummyWithin.pkgComposeHetFamily_het hetPkg2 hetPkg2 hρ hπ hφ hD
  · simpa only [hpoly, εHet2_ne_and_sum.2] using
      EmulatesDummyWithin.composeHetFamily_het hρ hπ hφ hD
  · simpa only [εHet2_ne_and_sum.2] using EmulatesWithin.composeHetFamily_het
      (g := fun _ => compSimPoly 1) hρ hπ hφ fun j => (hD j).emulatesWithin

/-! ### 2. Transitive modular composition (`EmulatesDummyWithin.trans`) -/

private def hetConstFalseIdeal : IdealFunctionality 2 Unit Bool Unit Unit where
  State := Unit
  init _ _ := pure ()
  onInput _ _ _ := pure (some false, ())
  onBackdoor _ _ := pure ((), ())

private def hetOuterSim :
    Adversary 2 (RoutedNetQ 2 Unit (HetSharpNQ 2)) (RoutedNetR Bool (HetSharpNR 2))
      (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Unit) :=
  fun _ C =>
    { State := Unit
      init := pure ()
      handle
        | .inl p => StateT.lift (do
            let r ← ProbOracleComp.query
              (spec := netSpec (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Unit)) (.inl p)
            pure (match r with | .inl o => .inl o | .inr () => .inr (.inl ())))
        | .inr (.outer ()) => StateT.lift (do
            let r ← ProbOracleComp.query
              (spec := netSpec (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Unit)) (.inr ())
            pure (match r with | .inl o => .inl o | .inr () => .inr (.inl ())))
        | .inr (.sub j (.inl (i, _))) => fun s =>
            pure (.inr (.inr ⟨j, .inl (if i ∈ C then some 0 else none)⟩), s)
        | .inr (.sub j (.inr _)) => fun s => pure (.inr (.inr ⟨j, .inr ()⟩), s) }

private theorem hetOuterSim_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (hetOuterSim κ C).IsBounded 1 := by
  refine ⟨(OracleComp.IsCostBounded.pure () 0).mono (Nat.zero_le 1), fun q _ => ?_⟩
  rcases q with p | (⟨⟩ | ⟨j, ⟨i, _⟩ | _⟩) <;> first
    | exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
    | (change OracleComp.IsQueryBounded ((StateT.lift (σ := Unit) _).run ()) 1
       rw [StateT.run_lift, bind_assoc]
       exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
         (OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
           OracleComp.IsCostBounded.pure _ 0).mono (by simp))

private theorem run_hetSessionRouter_ideal (C : Finset (Fin 2)) (κ : ℕ) (i : Fin 2) :
    ∀ (k : ℕ) (hk : k ≤ 2)
      (s : (hetSessionRouter C fun j : Fin 2 => (hetSharpIdeal 2 j).toProtocol κ C).State),
      (hetSessionRouter C fun j : Fin 2 => (hetSharpIdeal 2 j).toProtocol κ C).runFrom
        (liftHetMultiParty (queryAnySharp i k hk)) s = pure (false, s)
  | 0, _, s => by
      dsimp only [queryAnySharp, liftHetMultiParty]
      erw [OracleComp.interpret_pure, Machine.runFrom_pure]
  | k + 1, hk, s => by
      dsimp only [queryAnySharp]; rw [liftHetMultiParty_bind]
      erw [liftHetMultiParty_query_inr, Machine.runFrom_bind, Machine.runFrom_query,
        SSP.parFinDep_handle]
      have hcr : ((corruptRouter C ((hetSharpIdeal 2 ⟨k, hk⟩).toProtocol κ C)).handle
          (Sum.inl (i, 0))).run (s ⟨k, hk⟩) =
          pure (if i ∈ C then none else some 0, s ⟨k, hk⟩) := by
        by_cases hi : i ∈ C
        · rw [corruptRouter_handle_inl_of_mem C _ hi, StateT.run_pure]; simp [hi]
        · rw [corruptRouter_handle_inl_of_notMem C _ hi]
          dsimp only [hetSharpIdeal, IdealFunctionality.toProtocol, StateT.run]
          rw [ProbOracleComp.sample_pure]; simp [hi]; rfl
      erw [hcr, map_pure, Function.update_eq_self, pure_bind, liftHetMultiParty_bind,
        Machine.runFrom_bind, run_hetSessionRouter_ideal C κ i k (Nat.le_of_lt hk) s, pure_bind]
      have hne : ((if i ∈ C then (none : Option (Fin (k + 2))) else some 0).elim false
          (fun x => decide (x.val = 1))) = false := by by_cases hi : i ∈ C <;> simp [hi]
      rw [hne]; dsimp only [liftHetMultiParty]; simp only [Bool.false_or]
      erw [OracleComp.interpret_pure, Machine.runFrom_pure]

private theorem hetOuterSim_step (C : Finset (Fin 2)) (κ : ℕ)
    (q : (Fin 2 × Unit) ⊕ RoutedNetQ 2 Unit (HetSharpNQ 2))
    (s : (corruptRouter C (hetIdeal 2 κ C)).State) :
    PMF.map (fun x => (x.1, ((), ())))
        (Machine.closeProgram (((corruptRouter C (hetIdeal 2 κ C)).handle q).run s)).eval =
      Machine.closeEval (((execMachine hetConstFalseIdeal.toProtocol hetOuterSim κ C).handle
        q).run ((), ())) := by
  change PMF.map (fun x : _ × ((pkgMultiHybridWrap _ (hetSharpOuter 2 2 κ C)).State ×
    (hetSessionRouter C fun j : Fin 2 => (hetSharpIdeal 2 j).toProtocol κ C).State) =>
      (x.1, ((), ()))) (Machine.closeEval _) = Machine.closeEval _
  dsimp only [hetIdeal] at s ⊢
  rcases s with ⟨s₁, s₂⟩
  rcases q with ⟨i, ⟨⟩⟩ | qh
  · erw [closeEval_execMachine_ideal_inl]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      erw [corruptRouter_handle_inl_of_mem C _ hi, StateT.run_pure,
        Machine.closeEval_pure, PMF.pure_map]
      rfl
    · simp only [hi, ↓reduceIte]
      erw [corruptRouter_handle_inl_of_notMem C _ hi,
        Machine.closeEval_comp_handle]
      dsimp only [pkgMultiHybridWrap, hetSharpOuter, StateT.run]
      erw [liftHetMultiParty_bind, Machine.runFrom_bind,
        run_hetSessionRouter_ideal C κ i 2 (le_refl 2) s₂, pure_bind]
      dsimp only [liftHetMultiParty]
      erw [OracleComp.interpret_pure, Machine.runFrom_pure,
        Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]
      simp [hetConstFalseIdeal, ProbComp.eval_pure]
      rfl
  · erw [closeEval_execMachine_ideal_inr]
    rcases qh with ⟨i, ⟨⟩⟩ | (⟨⟩ | ⟨j, qsub⟩)
    · dsimp only [hetOuterSim]
      rw [StateT.run_lift, bind_assoc]
      simp only [pure_bind]
      erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, idealNetOracle_inl]
      by_cases hi : i ∈ C
      · erw [corruptRouter_handle_inr_inl_of_mem C _ hi, StateT.run_map, Machine.closeEval_map,
          PMF.map_comp, Machine.closeEval_comp_handle]
        simp only [hi, ↓reduceIte, hetConstFalseIdeal, StateT.run, ProbComp.eval_pure,
          PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
        dsimp only [pkgMultiHybridWrap, hetSharpOuter, StateT.run]
        erw [liftHetMultiParty_bind, Machine.runFrom_bind,
          run_hetSessionRouter_ideal C κ i 2 (le_refl 2) s₂, pure_bind]
        dsimp only [liftHetMultiParty]
        erw [OracleComp.interpret_pure, Machine.runFrom_pure,
          Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]
        rfl
      · erw [corruptRouter_handle_inr_inl_of_notMem C _ hi, StateT.run_pure,
          Machine.closeEval_pure, PMF.pure_map]
        simp only [hi, ↓reduceIte, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
        rfl
    · erw [corruptRouter_handle_inr_inr, StateT.run_map, Machine.closeEval_map, PMF.map_comp,
        Machine.closeEval_comp_handle]
      dsimp only [hetOuterSim]
      rw [StateT.run_lift, bind_assoc]
      simp only [pure_bind]
      erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, idealNetOracle_inr]
      simp only [hetConstFalseIdeal, StateT.run, ProbComp.eval_pure, PMF.pure_bind,
        ProbOracleComp.runWith_pure, PMF.pure_map]
      dsimp only [pkgMultiHybridWrap, hetSharpOuter, liftHetMultiParty]
      erw [StateT.run_map]
      dsimp only [StateT.run]
      erw [map_pure, OracleComp.interpret_pure, Machine.runFrom_pure,
        Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]
      rfl
    · erw [corruptRouter_handle_inr_inr, StateT.run_map, Machine.closeEval_map, PMF.map_comp]
      dsimp only [Function.comp]
      erw [Machine.closeEval_comp_handle]
      have hpkg : ((pkgMultiHybridWrap (NQ := fun j => RoutedNetQ 2 (Fin (j + 1)) (Fin (j + 1)))
          (hetReplyPkg 2 (fun j => Fin (j + 2)) fun _ => Unit).inj
          (hetSharpOuter 2 2 κ C)).handle (.inr (.sub j qsub))).run s₁ =
          ((fun r => Sum.inr ((hetReplyPkg 2 (fun j => Fin (j + 2)) fun _ => Unit).inj j r)) <$>
            ProbOracleComp.query (spec := hetSessionSpec 2 (fun j => Fin (j + 1))
              (fun j => Fin (j + 2)) (fun j => RoutedNetQ 2 (Fin (j + 1)) (Fin (j + 1)))
              (fun j => RoutedNetR (Fin (j + 2)) Unit)) ⟨j, Sum.inr qsub⟩) >>=
            fun r => pure (r, s₁) := by rcases qsub with ⟨i, _⟩ | v <;> rfl
      erw [hpkg, Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query,
        SSP.parFinDep_handle]
      rcases qsub with ⟨i, _⟩ | v
      · dsimp only [hetOuterSim, StateT.run]
        erw [ProbOracleComp.runWith_pure, PMF.pure_map]
        by_cases hi : i ∈ C
        · erw [corruptRouter_handle_inr_inl_of_mem C _ hi]
          dsimp only [hetSharpIdeal, IdealFunctionality.toProtocol, Functor.map, StateT.map]
          erw [ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_pure,
            Machine.closeEval_pure, PMF.pure_map, PMF.pure_map,
            show (if i ∈ C then some (0 : Fin _) else none) = some 0 by simp [hi]]
          rfl
        · erw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
          dsimp only [Pure.pure, StateT.pure]
          erw [map_pure, pure_bind, Machine.runFrom_pure, Machine.closeEval_pure,
            PMF.pure_map, PMF.pure_map,
            show (if i ∈ C then some (0 : Fin _) else none) = none by simp [hi]]
          rfl
      · erw [corruptRouter_handle_inr_inr, StateT.run_map]
        dsimp only [hetOuterSim, hetSharpIdeal, IdealFunctionality.toProtocol, StateT.run]
        erw [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_map, PMF.pure_map]
        rfl

private theorem hetSharp_trans_emulatesDummyWithin :
    EmulatesDummyWithin (hetReal wHet2) hetConstFalseIdeal.toProtocol
      11 (fun _ _ => (2 / 5 : ℝ≥0)) := by
  have houter :
      EmulatesDummyWithin (hetIdeal 2) hetConstFalseIdeal.toProtocol 1 (fun _ _ => 0) := by
    refine ⟨hetOuterSim, fun κ C =>
      by simpa only [Polynomial.eval_one] using hetOuterSim_isBounded κ C, fun C Z _ _ κ z => ?_⟩
    have heq : (exec (hetIdeal 2) (dummyAdversary 2 _ _) C Z κ z).eval =
        (exec hetConstFalseIdeal.toProtocol hetOuterSim C Z κ z).eval := by
      rw [exec_dummyAdversary, exec]
      exact SSP.eval_run_eq_of_represent _ (execMachine hetConstFalseIdeal.toProtocol
        hetOuterSim κ C) (fun _ => ((), ())) (by
          simp [hetIdeal, corruptRouter, composeHetFamily, pkgComposeHetFamily, pkgMultiHybridWrap,
            hetSharpOuter, hetSessionRouter, SSP.parFinDep, hetSharpIdeal,
            IdealFunctionality.toProtocol, execMachine, liftAdversary, Machine.liftRight,
            hetOuterSim, hetConstFalseIdeal, Machine.comp]) (hetOuterSim_step C κ) (Z κ z)
    rw [advantage, heq, Game.advantage_self]
  have ht := EmulatesDummyWithin.trans hetSharp_compose_tests.2.1 houter
  simpa only [show (5 : Polynomial ℕ) * (1 + 1) + 1 = 11 by norm_num, zero_add] using ht

/-! ### 3. Concrete heterogeneous sharpness (`m = 3` OR, Bonferroni, selector) -/

private def wSharp3 : Fin 3 → ℕ := fun j => j.val + 1
private theorem hwSharp3 : ∀ j, wSharp3 j ≤ 10 := fun j => by fin_cases j <;> simp [wSharp3]

private theorem wSharp3_or_eval :
    1 - ∏ j : Fin 3, (1 - (wSharp3 j : ℝ≥0) / (10 : ℕ)) = (62 / 125 : ℝ≥0) := by
  apply NNReal.coe_injective
  have hle1 : ∏ j : Fin 3, (1 - (wSharp3 j : ℝ≥0) / (10 : ℕ)) ≤ 1 :=
    Finset.prod_le_one fun _ _ => tsub_le_self
  have hj : ∀ j : Fin 3, (wSharp3 j : ℝ≥0) / (10 : ℕ) ≤ 1 := fun j =>
    (div_le_one (by norm_num)).mpr (by exact_mod_cast hwSharp3 j)
  rw [NNReal.coe_sub hle1, NNReal.coe_one, NNReal.coe_prod]
  simp only [NNReal.coe_sub (hj _), NNReal.coe_one, NNReal.coe_div, NNReal.coe_natCast]
  rw [Fin.prod_univ_three]
  simp only [wSharp3, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, Nat.cast_one]; norm_num

private theorem hetSharp3_sharpness_test (S : HetSharpAdv 3) (pD g : Polynomial ℕ) (κ : ℕ)
    (z : List Bool) :
    advantage (hetReal wSharp3) (hetIdeal 3) (dummyAdversary 2 _ _) S ({1} : Finset (Fin 2))
        (hetSharpEnv 0) κ z = (62 / 125 : ℝ≥0) ∧
      ((49 / 100 : ℝ) ≤ (advantage (hetReal wSharp3) (hetIdeal 3) (dummyAdversary 2 _ _) S
        ({1} : Finset (Fin 2)) (hetSharpEnv 0) κ z : ℝ) ∧
        (advantage (hetReal wSharp3) (hetIdeal 3) (dummyAdversary 2 _ _) S ({1} : Finset (Fin 2))
          (hetSharpEnv 0) κ z : ℝ) ≤ (3 / 5 : ℝ)) ∧
      (let wS : Fin 3 → ℕ := fun j => if j.val = 2 then 4 else 0
       advantage (hetReal wS) (hetIdeal 3) (dummyAdversary 2 _ _) S ∅ (hetSharpEnv 1) κ z =
         (2 / 5 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin (ucDummyGame (hetReal wSharp3)) (ucGame (hetIdeal 3) S)
        ucWithinCalls (fun _ _ => (49 / 100 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin (ucDummyGame (hetReal wSharp3)) (ucGame (hetIdeal 3) S)
        (fun _ (_ : Unit) test => test.corrupted = {1}) (fun _ _ => (49 / 100 : ℝ≥0)) ∧
      ¬ EmulatesDummyWithin (hetReal wSharp3) (hetIdeal 3) pD (fun _ _ => (49 / 100 : ℝ≥0)) ∧
      ¬ EmulatesWithin (hetReal wSharp3) (hetIdeal 3) g (fun _ _ _ => (49 / 100 : ℝ≥0)) := by
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hlt : (49 / 100 : ℝ≥0) < 1 - ∏ j : Fin 3, (1 - (wSharp3 j : ℝ≥0) / (10 : ℕ)) := by
    rw [wSharp3_or_eval]; norm_num
  refine ⟨by rw [advantage_composeHetFamily_hetSharp_eq wSharp3 10 (by omega) hwSharp3 {1} h0 S κ z,
    wSharp3_or_eval], ?_, ?_,
    Game.IndistinguishableWithin.not_of_lt κ 1 ⟨{1}, hetSharpEnv 0, []⟩
      (hetSharpEnv_withinCalls 0 {1} [] κ) (by
        dsimp only [ucDummyGame]
        exact hlt.trans_eq (advantage_composeHetFamily_hetSharp_eq wSharp3 10 (by omega)
          hwSharp3 {1} h0 S κ []).symm),
    Game.IndistinguishableWithin.not_of_lt κ () ⟨{1}, hetSharpEnv 0, []⟩ rfl (by
        dsimp only [ucDummyGame]
        exact hlt.trans_eq (advantage_composeHetFamily_hetSharp_eq wSharp3 10 (by omega)
          hwSharp3 {1} h0 S κ []).symm),
    not_emulatesDummyWithin_hetSharp_of_lt wSharp3 10 (by omega) hwSharp3 {1} h0 κ hlt,
    not_emulatesWithin_hetSharp_of_lt wSharp3 10 (by omega) hwSharp3 {1} h0 κ hlt⟩
  · have hb := bonferroni_le_advantage_hetSharp wSharp3 10 (by omega) hwSharp3 {1} h0 S κ z
    have hsum : (∑ j : Fin 3, (wSharp3 j : ℝ) / (10 : ℕ)) = (3 / 5 : ℝ) := by
      rw [Fin.sum_univ_three]
      simp only [wSharp3, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, Nat.cast_one]; norm_num
    have hpair : (∑ i : Fin 3, ∑ j ∈ Finset.Ioi i,
        ((wSharp3 i : ℝ) / (10 : ℕ)) * ((wSharp3 j : ℝ) / (10 : ℕ))) = (11 / 100 : ℝ) := by
      rw [Fin.sum_univ_three, show (Finset.Ioi (0 : Fin 3)) = {1, 2} by decide,
        show (Finset.Ioi (1 : Fin 3)) = {2} by decide, show (Finset.Ioi (2 : Fin 3)) = ∅ by decide]
      simp only [Finset.sum_empty, add_zero, Finset.sum_singleton,
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), wSharp3, Fin.val_zero, Fin.val_one,
        Fin.val_two, zero_add, Nat.cast_one]; norm_num
    dsimp only at hb; rw [hsum, hpair] at hb; norm_num at hb; exact ⟨hb.1, hb.2⟩
  · intro wS; have h1 : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty 1
    rw [advantage_composeHetFamily_hetSharp_single_eq wS 10 (by omega)
      (fun j => by fin_cases j <;> simp [wS]) 2 (fun j hj => by fin_cases j <;> simp_all [wS])
      ∅ h1 S κ z, Fin.sum_univ_three]
    simp only [wS, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num

private theorem hetSharpSelect3_checks (S : HetSharpAdv 3) (pD : Polynomial ℕ) (κ : ℕ)
    (z : List Bool) :
    let selR := composeHetFamily (hetSharpSelectOuter 3 2 (by omega))
      (hetSharpReal 2 wSharp3 10 (by omega))
    let selI := composeHetFamily (hetSharpSelectOuter 3 2 (by omega))
      fun j => (hetSharpIdeal 2 j).toProtocol
    advantage selR selI (dummyAdversary 2 _ _) S ∅ (hetSharpEnv 0) κ z = (1 / 5 : ℝ≥0) ∧
      ¬ Game.IndistinguishableWithin (ucDummyGame selR) (ucGame selI S)
        ucWithinCalls (fun _ _ => (3 / 16 : ℝ≥0)) ∧
      ¬ EmulatesDummyWithin selR selI pD (fun _ _ => (3 / 16 : ℝ≥0)) := by
  intro selR selI
  have h0 : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty 0
  have hsum : (∑ j : Fin 3, (wSharp3 j : ℝ≥0) / ((3 : ℕ) * (10 : ℕ))) = (1 / 5 : ℝ≥0) := by
    rw [Fin.sum_univ_three]
    simp only [wSharp3, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, Nat.cast_one]; norm_num
  have hlt : (3 / 16 : ℝ≥0) < ∑ j : Fin 3, (wSharp3 j : ℝ≥0) / ((3 : ℕ) * (10 : ℕ)) := by
    rw [hsum]; norm_num
  exact
    ⟨by rw [advantage_composeHetFamily_hetSharpSelect_eq (by omega) wSharp3 10 (by omega) hwSharp3
        ∅ h0 S κ z, hsum],
    Game.IndistinguishableWithin.not_of_lt κ 1 ⟨∅, hetSharpEnv 0, []⟩
      (hetSharpEnv_withinCalls 0 ∅ [] κ) (by
        dsimp only [ucDummyGame]
        exact hlt.trans_eq (advantage_composeHetFamily_hetSharpSelect_eq (by omega) wSharp3 10
          (by omega) hwSharp3 ∅ h0 S κ []).symm),
    not_emulatesDummyWithin_hetSharpSelect_of_lt (by omega) wSharp3 10 (by omega)
      hwSharp3 ∅ h0 κ hlt⟩

end CslibFrontierTests.Crypto.ConcreteUcHetMultiSession
