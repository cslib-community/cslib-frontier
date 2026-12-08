/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.MultiSessionConcrete
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Tactic.Negligible

/-!
# Concrete multi-session UC composition and sharpness tests

Checked witnesses exercising `CslibFrontier.Crypto.Protocols.UC.MultiSessionConcrete`:
- Concrete fixed-arity heterogeneous (`composeHetFamily_*`) and untagged/homogeneous
  (`composeFamily_*`, `composeMulti_*`) `Game.IndistinguishableWithin` transfers in the `< 1`
  error regime (`3 / 16 < 1`), including `κ`-dependent adversary call schedules and `m = 0` /
  `m = 1` boundaries.
- Exact `3 / 4 > 1 / 2` multi-session gap at `m = 2, L = 1` (`advantage_composeMulti_bernInit_eq`)
  and explicit factor-sharpness separation at `m = 5, c = 4` (`not_composeMulti_factor_lt`).
- Round-trip bridges with `EmulatesDummyWithin`, `EmulatesWithin`, and `Emulates`
  (`emulatesDummyWithin_to_game`, `composeHetFamily_concrete_to_emulates*`,
  `composeMulti_concrete_to_emulates*`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcMultiSession

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal NNReal

/-! ### Part 1: Fixed-arity heterogeneous (`Fin 2`) concrete composition witnesses -/

private abbrev HetSubIn : Fin 2 → Type
  | ⟨0, _⟩ => Unit
  | ⟨1, _⟩ => Bool

private abbrev HetNQ : Fin 2 → Type
  | ⟨0, _⟩ => Unit
  | ⟨1, _⟩ => Bool

private noncomputable def bernTrigger (L : ℕ) : ProbComp Bool :=
  (fun x : Fin (2 ^ L) => decide (x.val = 0)) <$> ProbComp.uniform (Fin (2 ^ L))

private noncomputable def hetCoinProto {In NQ : Type} (coin : ProbComp Bool) :
    Protocol 1 In Bool NQ Unit :=
  fun _ _ =>
    { State := Bool
      init := coin
      handle := fun q b => match q with
        | .inl _ => pure (some b, b)
        | .inr _ => pure ((), b) }

private theorem bernTrigger_isBounded (L : ℕ) :
    OracleComp.IsQueryBounded (bernTrigger L) 1 := by
  simp only [bernTrigger, ProbComp.uniform]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _))

private theorem hetCoinProto_isBounded {In NQ : Type} (coin : ProbComp Bool) {q : ℕ}
    (hc : OracleComp.IsQueryBounded coin q) (κ : ℕ) (C : Finset (Fin 1)) :
    (hetCoinProto (In := In) (NQ := NQ) coin κ C).IsBounded q := by
  refine ⟨hc, fun msg _ => ?_⟩
  rcases msg with _ | _ <;> exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le q)

private theorem bernTrigger_eval_true (L : ℕ) :
    (bernTrigger L).eval true = (1 : ℝ≥0∞) / 2 ^ L := by
  have hmap : (bernTrigger L).eval =
      (PMF.uniformOfFintype (Fin (2 ^ L))).map (fun x : Fin (2 ^ L) => decide (x.val = 0)) := by
    simp only [bernTrigger, ProbComp.eval_map, ProbComp.eval_uniform]
  rw [hmap, PMF.map_apply]
  refine (tsum_eq_single (0 : Fin (2 ^ L)) ?_).trans ?_
  · intro i hi
    have hne : i.val ≠ 0 := Fin.val_ne_of_ne hi
    simp [hne]
  · simp [PMF.uniformOfFintype_apply, one_div]

private theorem closeTo_bernTrigger_false (L : ℕ) :
    CloseTo (bernTrigger L).eval (PMF.pure false) (((1 : ℝ≥0) / 2 ^ L : ℝ≥0) : ℝ≥0∞) := by
  rw [closeTo_pure_iff]
  have hcompl : ({false}ᶜ : Set Bool) = {true} := by ext b; cases b <;> simp
  rw [hcompl, PMF.toOuterMeasure_apply_singleton, bernTrigger_eval_true,
    ENNReal.coe_div (pow_ne_zero L two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
    ENNReal.coe_ofNat]

private theorem hetCoinProto_indistinguishableWithin {In NQ : Type} (L : ℕ) :
    Game.IndistinguishableWithin
      (ucDummyGame (hetCoinProto (In := In) (NQ := NQ) (bernTrigger L)))
      (ucGame (hetCoinProto (In := In) (NQ := NQ) (pure false)) (dummyAdversary 1 _ _))
      ucWithinCalls (fun _ _ => (1 : ℝ≥0) / 2 ^ L) := by
  intro κ _ test _
  simp only [ucDummyGame, ucGame, exec_dummyAdversary]
  rw [SSP.eval_run_eq_runWith, SSP.eval_run_eq_runWith]
  change Game.advantage
      ((bernTrigger L).eval.bind fun s =>
        (ProbOracleComp.runWith
          (fun q st => Machine.closeEval
            (((corruptRouter test.corrupted
              (hetCoinProto (In := In) (NQ := NQ) (bernTrigger L) κ test.corrupted)).handle
              q).run st))
          (test.env κ test.aux) s).map Prod.fst)
      ((PMF.pure false).bind fun s =>
        (ProbOracleComp.runWith
          (fun q st => Machine.closeEval
            (((corruptRouter test.corrupted
              (hetCoinProto (In := In) (NQ := NQ) (pure false) κ test.corrupted)).handle
              q).run st))
          (test.env κ test.aux) s).map Prod.fst) ≤
      (1 : ℝ≥0) / 2 ^ L
  exact Game.advantage_bind_le_of_closeTo (closeTo_bernTrigger_false L) _

private def hetOrHybrid :
    HetMultiHybridProtocol 2 1 Unit Bool Unit Unit HetSubIn (fun _ => Bool) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun q _ => match q with
        | .inl _ => do
            let a ← ProbOracleComp.query
              (spec := hetMultiPartySpec 2 1 HetSubIn (fun _ => Bool)) ⟨0, 0, ()⟩
            let b ← ProbOracleComp.query
              (spec := hetMultiPartySpec 2 1 HetSubIn (fun _ => Bool)) ⟨1, 0, true⟩
            pure (some (a.getD false || b.getD false), ())
        | .inr _ => pure ((), ()) }

private theorem hetOrHybrid_isBounded (κ : ℕ) (C : Finset (Fin 1)) :
    (hetOrHybrid κ C).IsBounded 2 := by
  refine ⟨(OracleComp.IsCostBounded.pure () 0).mono (Nat.zero_le 2), fun q _ => ?_⟩
  rcases q with p | _
  · exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  · dsimp only [hetOrHybrid, StateT.run]
    exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 2)

private theorem dummyAdversary_isBounded_one {NetQ NetR : Type} (κ : ℕ) (C : Finset (Fin 1)) :
    (dummyAdversary 1 NetQ NetR κ C).IsBounded 1 := by
  refine ⟨(OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1), fun q s => ?_⟩
  change OracleComp.IsQueryBounded ((fun a => (a, s)) <$> ProbOracleComp.query _) 1
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-- Concrete `Fin 2` heterogeneous composition witness in the `< 1` regime (`3 / 16 < 1`) with
non-constant `κ`-dependent adversary call budget `qA κ = κ + 1`. -/
private theorem hetCompose_concrete_lt_one
    {AdvQ AdvR : Type}
    (A : ExecAdversary 1 Unit Bool
      (HetMultiNetQ 2 Unit fun j => RoutedNetQ 1 (HetSubIn j) (HetNQ j))
      (Unit ⊕ ((_ : Fin 2) × RoutedNetR Bool Unit)) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (κ + 1)) :
    let π : (j : Fin 2) → Protocol 1 (HetSubIn j) Bool (HetNQ j) Unit := fun
      | ⟨0, _⟩ => hetCoinProto (bernTrigger 3)
      | ⟨1, _⟩ => hetCoinProto (bernTrigger 4)
    let φ : (j : Fin 2) → Protocol 1 (HetSubIn j) Bool (HetNQ j) Unit := fun
      | ⟨0, _⟩ => hetCoinProto (pure false)
      | ⟨1, _⟩ => hetCoinProto (pure false)
    let S : (j : Fin 2) → Adversary 1 (RoutedNetQ 1 (HetSubIn j) (HetNQ j)) (RoutedNetR Bool Unit)
        (RoutedNetQ 1 (HetSubIn j) (HetNQ j)) (RoutedNetR Bool Unit) :=
      fun _ => dummyAdversary 1 _ _
    let S_out := compSim (hetMultiHybridSim S) A
    (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (ucMultiSimBound 2 1) (κ + 1))) ∧
      Game.IndistinguishableWithin
        (ucGame (composeHetFamily hetOrHybrid π) A)
        (ucGame (composeHetFamily hetOrHybrid φ) S_out)
        ucWithinCalls (fun _ _ => (3 : ℝ≥0) / 16) := by
  intro π φ S S_out
  have hπ : ∀ j κ C, (π j κ C).IsBounded 1 := fun
    | ⟨0, _⟩ => hetCoinProto_isBounded (bernTrigger 3) (bernTrigger_isBounded 3)
    | ⟨1, _⟩ => hetCoinProto_isBounded (bernTrigger 4) (bernTrigger_isBounded 4)
  have hφ : ∀ j κ C, (φ j κ C).IsBounded 0 := fun
    | ⟨0, _⟩ => hetCoinProto_isBounded (pure false) (OracleComp.IsCostBounded.pure false 0)
    | ⟨1, _⟩ => hetCoinProto_isBounded (pure false) (OracleComp.IsCostBounded.pure false 0)
  have hInd : ∀ j, Game.IndistinguishableWithin (ucDummyGame (π j)) (ucGame (φ j) (S j))
      ucWithinCalls (fun _ _ => match j with | ⟨0, _⟩ => 1 / 2 ^ 3 | ⟨1, _⟩ => 1 / 2 ^ 4) := fun
    | ⟨0, _⟩ => hetCoinProto_indistinguishableWithin 3
    | ⟨1, _⟩ => hetCoinProto_indistinguishableWithin 4
  have hRes := composeHetFamily_indistinguishableWithin (ρ := hetOrHybrid)
    (fun κ C => hetOrHybrid_isBounded κ C) hπ hφ (fun _ => dummyAdversary_isBounded_one) hInd A hA
  refine ⟨hRes.1, hRes.2.mono fun _ _ => ?_⟩
  simp only [Fin.sum_univ_two]
  norm_num

/-! ### Part 2: Homogeneous concrete bounds (`m = 0`, `m = 1`, `m = 3`) & exact `3 / 4` witness -/

/-- `m = 0` boundary yields `0` multi-session distinguishing advantage; `m = 1` reduces to
`1 * (1 / 2 ^ L) = 1 / 2 ^ L`; `m = 3, L = 4` lies cleanly below `1` (`3 / 16 < 1`). -/
private theorem homogeneous_boundary_and_lt_one_regimes
    {AdvQ AdvR : Type}
    (A : ExecAdversary 1 Unit Bool
      (MultiNetQ 3 Unit (RoutedNetQ 1 Unit Unit))
      (Unit ⊕ RoutedNetR Bool Unit) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (κ + 2)) :
    (ucSessionHopBound 0 1 0 3 0 1 = 7 ∧
      Game.IndistinguishableWithin
        (ucDummyGame (composeMulti (orMultiHybrid 0) (bernInitProto 4)))
        (ucGame (composeMulti (orMultiHybrid 0) falseInitProto)
          (multiHybridSim fun _ => dummyAdversary 1 _ _))
        ucWithinCalls (fun _ _ => 0)) ∧
      Game.IndistinguishableWithin
        (ucDummyGame (composeMulti (orMultiHybrid 1) (bernInitProto 4)))
        (ucGame (composeMulti (orMultiHybrid 1) falseInitProto)
          (multiHybridSim fun _ => dummyAdversary 1 _ _))
        ucWithinCalls (fun _ _ => 1 / 16) ∧
      ((∀ κ C, ((compSim (multiHybridSim fun _ : Fin 3 => dummyAdversary 1 _ _) A) κ C).IsBounded
          (ucCompSimBound (ucMultiSimBound 3 1) (κ + 2))) ∧
        Game.IndistinguishableWithin
          (ucGame (composeMulti (orMultiHybrid 3) (bernInitProto 4)) A)
          (ucGame (composeMulti (orMultiHybrid 3) falseInitProto)
            (compSim (multiHybridSim fun _ : Fin 3 => dummyAdversary 1 _ _) A))
          ucWithinCalls (fun _ _ => (3 : ℝ≥0) / 16)) := by
  have hm0 := (composeMulti_dummy_indistinguishableWithin (m := 0) (ρ := orMultiHybrid 0)
    (orMultiHybrid_isBounded 0) (bernInitProto_isBounded 4) falseInitProto_isBounded
    (fun κ C => dummyAdversary_isBounded_one κ C)
    (bernInitProto_dummy_indistinguishableWithin 4)).2
  have hm1 := (composeMulti_dummy_indistinguishableWithin (m := 1) (ρ := orMultiHybrid 1)
    (orMultiHybrid_isBounded 1) (bernInitProto_isBounded 4) falseInitProto_isBounded
    (fun κ C => dummyAdversary_isBounded_one κ C)
    (bernInitProto_dummy_indistinguishableWithin 4)).2
  have hm3 := composeMulti_indistinguishableWithin (m := 3) (ρ := orMultiHybrid 3)
    (orMultiHybrid_isBounded 3) (bernInitProto_isBounded 4) falseInitProto_isBounded
    (fun κ C => dummyAdversary_isBounded_one κ C)
    (bernInitProto_dummy_indistinguishableWithin 4) A hA
  refine ⟨⟨by simp [ucSessionHopBound, ucAbsorbBound],
      hm0.mono fun _ _ => by simp⟩,
    hm1.mono fun _ _ => by norm_num, hm3.1, hm3.2.mono fun _ _ => by norm_num⟩

/-- Exact `3 / 4 > 1 / 2` multi-session gap at `m = 2, L = 1` against every simulator `S`,
plus explicit sharpness witness rejecting factor `c = 4 < 5` (`not_composeMulti_factor_lt`). -/
private theorem sharpness_and_nonvacuity_checks
    (S : ExecAdversary 1 Unit Bool
      (MultiNetQ 2 Unit (RoutedNetQ 1 Unit Unit))
      (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (MultiNetQ 2 Unit (RoutedNetQ 1 Unit Unit)))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
    (κ : ℕ) :
    (Game.advantage
        (ucDummyGame (composeMulti (orMultiHybrid 2) (bernInitProto 1)) ⟨∅, orMultiEnv 2, []⟩ κ)
        (ucGame (composeMulti (orMultiHybrid 2) falseInitProto) S ⟨∅, orMultiEnv 2, []⟩ κ) =
          (3 : ℝ≥0) / 4 ∧
      ((1 : ℝ≥0) / 2 <
        Game.advantage
          (ucDummyGame (composeMulti (orMultiHybrid 2) (bernInitProto 1)) ⟨∅, orMultiEnv 2, []⟩ κ)
          (ucGame (composeMulti (orMultiHybrid 2) falseInitProto) S ⟨∅, orMultiEnv 2, []⟩ κ))) ∧
      (∃ L : ℕ,
        Game.IndistinguishableWithin
          (ucDummyGame (bernInitProto L))
          (ucGame falseInitProto (dummyAdversary 1 _ _))
          ucWithinCalls (fun _ _ => (1 : ℝ≥0) / 2 ^ L) ∧
        ∀ S₅ : ExecAdversary 1 Unit Bool
            (MultiNetQ 5 Unit (RoutedNetQ 1 Unit Unit))
            (Unit ⊕ RoutedNetR Bool Unit)
            (RoutedNetQ 1 Unit (MultiNetQ 5 Unit (RoutedNetQ 1 Unit Unit)))
            (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)),
          ¬ Game.IndistinguishableWithin
              (ucDummyGame (composeMulti (orMultiHybrid 5) (bernInitProto L)))
              (ucGame (composeMulti (orMultiHybrid 5) falseInitProto) S₅)
              ucWithinCalls (fun _ _ => (4 : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L))) := by
  have heq : Game.advantage
      (ucDummyGame (composeMulti (orMultiHybrid 2) (bernInitProto 1)) ⟨∅, orMultiEnv 2, []⟩ κ)
      (ucGame (composeMulti (orMultiHybrid 2) falseInitProto) S ⟨∅, orMultiEnv 2, []⟩ κ) =
        (3 : ℝ≥0) / 4 := by
    rw [advantage_composeMulti_bernInit_eq 2 1 S κ, ← NNReal.coe_inj,
      NNReal.coe_sub (pow_le_one₀ zero_le tsub_le_self), NNReal.coe_pow,
      NNReal.coe_sub (by norm_num)]
    norm_num
  exact ⟨⟨heq, by rw [heq]; norm_num⟩,
    not_composeMulti_factor_lt 5 (c := 4) (by norm_num)⟩

/-! ### Part 3: Bidirectional bridges (`EmulatesDummyWithin`, `EmulatesWithin`, `Emulates`) -/

private noncomputable def bernInitSeq : Protocol 1 Unit Bool Unit Unit :=
  fun κ C => bernInitProto (κ + 4) κ C

private theorem bernInitSeq_polyBounded :
    bernInitSeq.PolyBounded (Polynomial.X + 4) := fun κ C => by
  simpa only [bernInitSeq, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat] using
    bernInitProto_isBounded (κ + 4) κ C

private theorem falseInit_polyBounded : falseInitProto.PolyBounded 0 := fun κ C => by
  simpa only [Polynomial.eval_zero] using falseInitProto_isBounded κ C

private theorem bernInitSeq_emulatesDummyWithin :
    EmulatesDummyWithin bernInitSeq falseInitProto 1
      (fun _ κ => (1 : ℝ≥0) / 2 ^ (κ + 4)) := by
  refine ⟨dummyAdversary 1 _ _, dummyAdversary_polyBounded 1 _ _, fun C Z pZ hZ κ z => ?_⟩
  exact bernInitProto_dummy_indistinguishableWithin (κ + 4) κ (pZ.eval κ) ⟨C, Z, z⟩ (hZ κ z)

private noncomputable def hetCoinSeq (j : Fin 2) :
    Protocol 1 (HetSubIn j) Bool (HetNQ j) Unit :=
  fun κ C => hetCoinProto (bernTrigger (κ + 4)) κ C

private noncomputable def hetFalseSeq (j : Fin 2) :
    Protocol 1 (HetSubIn j) Bool (HetNQ j) Unit :=
  hetCoinProto (pure false)

private theorem multi_and_het_concrete_bridges :
    Emulates (composeMulti (orMultiHybrid 3) bernInitSeq)
        (composeMulti (orMultiHybrid 3) falseInitProto) ∧
      EmulatesWithin (composeMulti (orMultiHybrid 3) bernInitSeq)
        (composeMulti (orMultiHybrid 3) falseInitProto)
        (compSimPoly (Polynomial.C 3 * 1 + 1))
        (fun _ _ κ => ((3 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ (κ + 4))) ∧
      EmulatesWithin (composeHetFamily hetOrHybrid hetCoinSeq)
        (composeHetFamily hetOrHybrid hetFalseSeq)
        (compSimPoly (Polynomial.C 2 * 1 + 1))
        (fun _ _ κ => ∑ _j : Fin 2, (1 : ℝ≥0) / 2 ^ (κ + 4)) ∧
      Emulates (composeHetFamily hetOrHybrid hetCoinSeq)
        (composeHetFamily hetOrHybrid hetFalseSeq) := by
  obtain ⟨S_D, hSD, hInd⟩ := emulatesDummyWithin_to_game bernInitSeq_emulatesDummyWithin
  have hSD_poly : S_D.PolyBounded 1 := hSD
  have hInd' : Game.IndistinguishableWithin (ucDummyGame bernInitSeq)
      (ucGame falseInitProto S_D) ucWithinCalls (fun κ _ => (1 : ℝ≥0) / 2 ^ (κ + 4)) := hInd
  have hNeg : ∀ pZ : Polynomial ℕ, Negligible (fun κ => (1 : ℝ≥0) / 2 ^ (κ + 4)) := fun _ => by
    have hpow : Negligible (fun κ => (2⁻¹ : ℝ≥0) ^ κ) := by negligible
    have hmul := hpow.const_mul ((2⁻¹ : ℝ≥0) ^ 4)
    simpa [div_eq_mul_inv, pow_add, mul_inv, mul_comm, inv_pow] using hmul
  have hρ_hom : (orMultiHybrid 3).PolyBounded 3 := fun κ C => by
    simpa only [Polynomial.eval_ofNat] using orMultiHybrid_isBounded 3 κ C
  have hρ_het : hetOrHybrid.PolyBounded 2 := fun κ C => by
    simpa only [Polynomial.eval_ofNat] using hetOrHybrid_isBounded κ C
  have hπ_het : ∀ j, (hetCoinSeq j).PolyBounded 1 := fun _ κ C => by
    simpa only [hetCoinSeq, Polynomial.eval_one] using
      hetCoinProto_isBounded (bernTrigger (κ + 4)) (bernTrigger_isBounded _) κ C
  have hφ_het : ∀ j, (hetFalseSeq j).PolyBounded 0 := fun _ κ C => by
    simpa only [hetFalseSeq, Polynomial.eval_zero] using
      hetCoinProto_isBounded (pure false) (OracleComp.IsCostBounded.pure false 0) κ C
  have hInd_het : ∀ j, Game.IndistinguishableWithin (ucDummyGame (hetCoinSeq j))
      (ucGame (hetFalseSeq j) (dummyAdversary 1 _ _)) ucWithinCalls
      (fun κ _ => (1 : ℝ≥0) / 2 ^ (κ + 4)) := fun _ κ qZ test hZ =>
    hetCoinProto_indistinguishableWithin (κ + 4) κ qZ test hZ
  have hhet_within := composeHetFamily_concrete_to_emulatesWithin (ρ := hetOrHybrid)
    hρ_het hπ_het hφ_het (fun _ => dummyAdversary_polyBounded 1 _ _) hInd_het
  have hhet_asym := composeHetFamily_concrete_to_emulates (ρ := hetOrHybrid)
    hρ_het hπ_het hφ_het (fun _ => dummyAdversary_polyBounded 1 _ _) hInd_het (fun _ => hNeg)
  have hhom_within := composeMulti_concrete_to_emulatesWithin (ρ := orMultiHybrid 3)
    hρ_hom bernInitSeq_polyBounded falseInit_polyBounded hSD_poly hInd'
  have hhom_asym := composeMulti_concrete_to_emulates (ρ := orMultiHybrid 3)
    hρ_hom bernInitSeq_polyBounded falseInit_polyBounded hSD_poly hInd' hNeg
  exact ⟨hhom_asym, hhom_within, hhet_within, hhet_asym⟩

end CslibFrontierTests.Crypto.ConcreteUcMultiSession
