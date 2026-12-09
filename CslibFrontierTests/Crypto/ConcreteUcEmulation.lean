/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.EmulationConcrete
import CslibFrontier.Crypto.Protocols.UC.Emulation
import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Languages.Probabilistic.QueryCount
import Mathlib.Tactic.NormNum

/-!
# Tests for pointwise concrete UC emulation, transitivity, and sharpness separations

Exercises `CslibFrontier.Crypto.Protocols.UC.EmulationConcrete`:

1. Non-reflexive bridges between `ConcreteEmulatesWithin`, `EmulatesWithin`, `Emulates`, and
   `dummyAdversary` on distinct protocols (`initBitProto 0` vs `initBitProto (1 / 4)` in the
   `< 1` regime and `netThreshProto 2` vs `netThreshProto 6` at `0` error), together with
   monotonicity and right-identity reflexivity composition.
2. `{Resource : Type*}`-general `Game.IndistinguishableWithin` transfer
   (`ucGame_indistinguishableWithin_of_concreteEmulatesWithin`) at a custom `(Bool × ℕ)` resource
   type and non-reflexive two-hop `compSim` chaining
   (`ucGame_compSim_trans_indistinguishableWithin`) along `initBitProto 0 → 1 / 4 → 1 / 2` with
   total statistical error `1 / 4 + 1 / 4 = 1 / 2 < 1`.
3. Universal `{Resource : Type*}`-general zero-query indistinguishability
   (`advantage_eq_zero_of_withinCalls_zero`, `ucWithinCalls_zero_indistinguishableWithin`) and
   query-unbounded initial-state transfer (`advantage_init_closeTo_le`) yielding `≤ 1 / 2` on
   `unifFin 1` vs constant `false`.
4. Sharpness separations with `Game.IndistinguishableWithin.not_of_lt`:
   * `initBitProto` additive transitivity tightness (`1 / 3 + 1 / 3 = 2 / 3` and exact `1`);
   * `netThreshProto` multiplicative simulator-budget threshold (`2 → 6 → 12`, combining
     `compSim_trans_isBounded`, `scaleNetSim_isBounded`, `repeatNetAdv_isBounded`, and
     `ucCompSimBound_assoc` for the `35`-call composed simulator vs failure at `b = 11 < 12`
     against `repeatNetAdv 2` and `probeSimEnv`);
   * `partyThreshProto` vs `falseConstProto` call-budget threshold (`0` advantage for `q ≤ k` at
     `C = ∅`, broken with advantage `1` at `q = k + 1` including `k = 0`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcEmulation

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

/-- Custom one-party adversary ignoring all activations in `0` calls. -/
private def idleAdv : ExecAdversary 1 Unit Bool Unit Unit Unit Unit :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun () => pure () }

private theorem idleAdv_isBounded (κ : ℕ) (C : Finset (Fin 1)) : (idleAdv κ C).IsBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure () 0, fun () () => OracleComp.IsCostBounded.pure ((), ()) 0⟩

/-- Locally transparent fair-coin protocol used to test `advantage_init_closeTo_le`. -/
private def coinHalfProto : Protocol 1 Unit Bool Unit Unit :=
  fun _ _ =>
    { State := Bool
      init := (fun u : Fin 2 => decide (u.val = 0)) <$> Cslib.ProbComp.unifFin 1
      handle := fun
        | .inl (_, ()) => get >>= fun b => pure (some b)
        | .inr () => pure () }

/-- Statefully identical constant-`false` protocol paired with `coinHalfProto`. -/
private def coinZeroProto : Protocol 1 Unit Bool Unit Unit :=
  fun _ _ =>
    { State := Bool
      init := pure false
      handle := fun
        | .inl (_, ()) => get >>= fun b => pure (some b)
        | .inr () => pure () }

private theorem dummyAdv1_isBounded (κ : ℕ) (C : Finset (Fin 1)) :
    (dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) κ C).IsBounded 1 := by
  simpa using dummyAdversary_polyBounded 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) κ C

private theorem nonreflexive_bridges_and_mono_checks :
    ConcreteEmulatesWithin (initBitProto 0) (initBitProto (1 / 4))
        (fun qA κ => κ + qA κ) (fun _ _ _ => (1 / 4 : ℝ≥0)) ∧
      Emulates (netThreshProto 2) (netThreshProto 6) ∧
      (∃ S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit,
        (∀ κ C, (S κ C).IsBounded 2) ∧
          ∀ C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
            advantage (initBitProto 0) (initBitProto (1 / 4)) idleAdv S C Z κ z ≤
              (1 / 3 : ℝ≥0)) := by
  have h01 := initBitProto_concreteEmulatesWithin (p₁ := 0) (p₂ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have h01' : ConcreteEmulatesWithin (initBitProto 0) (initBitProto (1 / 4))
      (fun qA => qA) (fun _ _ _ => (1 / 4 : ℝ≥0)) := by
    refine (h01.trans (concreteEmulatesWithin_refl (initBitProto (1 / 4)))).mono
      (fun _ _ => le_rfl) (fun _ _ _ => ?_)
    apply NNReal.coe_le_coe.mp
    push_cast [Real.coe_toNNReal]
    norm_num
  have hmono : ConcreteEmulatesWithin (initBitProto 0) (initBitProto (1 / 4))
      (fun qA κ => qA κ + 2) (fun _ _ _ => (1 / 3 : ℝ≥0)) :=
    h01'.mono (fun _ _ => Nat.le_add_right _ 2)
      (fun _ _ _ => NNReal.coe_le_coe.mp (by push_cast; norm_num))
  have hiff : ∃ S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit,
      (∀ κ C, (S κ C).IsBounded 2) ∧
        ∀ C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
          advantage (initBitProto 0) (initBitProto (1 / 4)) idleAdv S C Z κ z ≤ (1 / 3 : ℝ≥0) := by
    simpa using concreteEmulatesWithin_iff_advantage.mp hmono Unit Unit idleAdv
      (fun _ => 0) idleAdv_isBounded
  have hemWithin : EmulatesWithin (initBitProto 0) (initBitProto (1 / 4))
      Polynomial.X (fun _ _ _ => (1 / 4 : ℝ≥0)) :=
    emulatesWithin_of_concreteEmulatesWithin (g := Polynomial.X)
      (h01'.mono (fun (qA : ℕ → ℕ) κ => by
          simp : ∀ (qA : ℕ → ℕ) (κ : ℕ), qA κ ≤ Polynomial.eval (κ + qA κ) Polynomial.X)
        (fun _ _ _ => le_rfl))
  have hBack : ConcreteEmulatesWithin (initBitProto 0) (initBitProto (1 / 4))
      (fun qA κ => κ + qA κ) (fun _ _ _ => (1 / 4 : ℝ≥0)) := by
    simpa using emulatesWithin_to_concreteEmulatesWithin hemWithin
  have hNet26 := netThreshProto_concreteEmulatesWithin 2 (d := 3) (by norm_num)
  have hEmNet : Emulates (netThreshProto 2) (netThreshProto 6) :=
    emulates_of_concreteEmulatesWithin hNet26
      (fun pA => ⟨Polynomial.C 4 * pA + Polynomial.C 3, fun κ => by
        simp only [ucCompSimBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega⟩)
      (fun _ _ => negligible_zero)
  exact ⟨hBack, hEmNet, hiff⟩

private theorem custom_resource_and_dummy_compSim_transfer :
    (∃ S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit,
        (∀ κ C, (S κ C).IsBounded 1) ∧
          Game.IndistinguishableWithin (ucGame (initBitProto 0) idleAdv)
            (ucGame (initBitProto (1 / 4)) S)
            (fun κ (r : Bool × ℕ) test => ucWithinCalls κ (r.2 + 1) test)
            (fun _ _ => (1 / 4 : ℝ≥0))) ∧
      (∃ S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit,
        (∀ κ C, (S κ C).IsBounded 3) ∧
          Game.IndistinguishableWithin (ucGame (initBitProto 0) idleAdv)
            (ucGame (initBitProto (1 / 2)) S)
            (fun κ (r : Bool × ℕ) test => ucWithinCalls κ (r.2 + 1) test)
            (fun _ _ => (1 / 2 : ℝ≥0))) := by
  have h01 := initBitProto_concreteEmulatesWithin (p₁ := 0) (p₂ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have h12 := initBitProto_concreteEmulatesWithin (p₁ := 1 / 4) (p₂ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨S_D₁, hD₁, hDummy1⟩ := h01 _ _
    (dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)) (fun _ => 1)
    dummyAdv1_isBounded
  obtain ⟨S_D₂, hD₂, hDummy2⟩ := h12 _ _
    (dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)) (fun _ => 1)
    dummyAdv1_isBounded
  have hDummy1' : Game.IndistinguishableWithin (ucDummyGame (initBitProto 0))
      (ucGame (initBitProto (1 / 4)) S_D₁) ucWithinCalls (fun _ _ => (1 / 4 : ℝ≥0)) := by
    refine hDummy1.mono fun _ _ => ?_
    apply NNReal.coe_le_coe.mp
    push_cast [Real.coe_toNNReal]
    norm_num
  have hDummy2' : Game.IndistinguishableWithin (ucDummyGame (initBitProto (1 / 4)))
      (ucGame (initBitProto (1 / 2)) S_D₂) ucWithinCalls (fun _ _ => (1 / 4 : ℝ≥0)) := by
    refine hDummy2.mono fun _ _ => ?_
    apply NNReal.coe_le_coe.mp
    push_cast [Real.coe_toNNReal]
    norm_num
  have hCE := concreteEmulatesWithin_of_dummy hD₁ hDummy1'
  have hRes := ucGame_indistinguishableWithin_of_concreteEmulatesWithin (Resource := Bool × ℕ)
    hCE idleAdv (fun _ => 0) idleAdv_isBounded
    (fun κ (r : Bool × ℕ) test => ucWithinCalls κ (r.2 + 1) test)
    (fun _ r => r.2 + 1) (fun _ _ _ h => h)
  have hChain := ucGame_compSim_trans_indistinguishableWithin
    (fun κ (r : Bool × ℕ) test => ucWithinCalls κ (r.2 + 1) test)
    hD₁ hD₂ hDummy1' hDummy2' idleAdv idleAdv_isBounded
    (fun _ r => r.2 + 1) (fun _ _ _ h => h)
  refine ⟨⟨hRes.choose, fun κ C => by simpa [ucCompSimBound] using hRes.choose_spec.1 κ C,
      hRes.choose_spec.2⟩,
    ⟨compSim S_D₂ (compSim S_D₁ idleAdv),
      fun κ C => by simpa [ucCompSimBound] using hChain.1 κ C,
      hChain.2.mono fun _ _ => by norm_num⟩⟩

private theorem zero_query_and_init_closeness_checks :
    advantage coinHalfProto coinZeroProto idleAdv idleAdv ∅ askBitOnceEnv 0 [] ≤ 1 / 2 ∧
      advantage (initBitProto (1 / 4)) (initBitProto (3 / 4)) idleAdv idleAdv
        ∅ (fun _ _ => pure true) 0 [] = 0 ∧
      Game.IndistinguishableWithin
        (ucGame (initBitProto (1 / 4)) idleAdv) (ucGame (initBitProto (3 / 4)) idleAdv)
        (fun κ (_ : Bool × ℕ) test => ucWithinCalls κ 0 test) (fun _ _ => 0) := by
  have h0 := ucWithinCalls_zero_indistinguishableWithin (Resource := Bool × ℕ)
    (initBitProto (1 / 4)) (initBitProto (3 / 4)) idleAdv idleAdv
    (fun κ (_ : Bool × ℕ) test => ucWithinCalls κ 0 test) (fun _ _ _ h => h)
  have hZero : advantage (initBitProto (1 / 4)) (initBitProto (3 / 4)) idleAdv idleAdv
      ∅ (fun _ _ => pure true) 0 [] = 0 :=
    advantage_eq_zero_of_withinCalls_zero _ _ _ _ ∅ _ 0 [] (OracleComp.IsCostBounded.pure true 0)
  have hAdvHalf : Game.advantage (coinHalfProto 0 ∅).init.eval (coinZeroProto 0 ∅).init.eval ≤
      (1 / 2 : ℝ≥0) := by
    let cGame : Game := Cslib.ProbComp.eval
      ((fun u : Fin 2 => decide (u.val = 0)) <$> Cslib.ProbComp.unifFin 1)
    have hHalf : cGame true = 2⁻¹ := by
      rw [show cGame = Cslib.ProbComp.eval
        ((fun u : Fin 2 => decide (u.val = 0)) <$> Cslib.ProbComp.unifFin 1) from rfl]
      rw [Cslib.ProbComp.eval_map, Cslib.ProbComp.eval_unifFin, PMF.map_apply, tsum_fintype,
        Fin.sum_univ_two]
      simp
    change Game.advantage cGame (PMF.pure false) ≤ 1 / 2
    rw [Game.advantage_pure_false]
    apply NNReal.coe_le_coe.mp
    rw [Game.coe_succProbability, hHalf]
    norm_num
  have hcl : CloseTo ((coinHalfProto 0 ∅).init.eval.map _root_.id) (coinZeroProto 0 ∅).init.eval
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [PMF.map_id]
    exact Game.closeTo_iff_coe_advantage_le.mpr (ENNReal.coe_le_coe.mpr hAdvHalf)
  have hle := advantage_init_closeTo_le (π₁ := coinHalfProto) (π₂ := coinZeroProto)
    (fun _ _ => _root_.id)
    (fun _ _ q s => by
      dsimp only [coinHalfProto, coinZeroProto] at s ⊢
      rcases q with ⟨_, ⟨⟩⟩ | ⟨⟩
      · erw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure, map_pure]
        rfl
      · erw [StateT.run_pure, map_pure]
        rfl)
    idleAdv ∅ askBitOnceEnv 0 [] hcl
  exact ⟨hle, hZero, h0⟩

private theorem initBitProto_trans_sharpness_two_thirds :
    ConcreteEmulatesWithin (initBitProto (1 / 3)) (initBitProto 1) (fun qA => qA)
      (fun _ _ _ => Real.toNNReal ((2 / 3 : ℚ) : ℝ)) ∧
      (∀ S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit,
        ¬ Game.IndistinguishableWithin (ucGame (initBitProto (1 / 3)) idleAdv)
          (ucGame (initBitProto 1) S) ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0))) := by
  have h12 := initBitProto_concreteEmulatesWithin (p₁ := 1 / 3) (p₂ := 2 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  have h23 := initBitProto_concreteEmulatesWithin (p₁ := 2 / 3) (p₂ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have h13 : ConcreteEmulatesWithin (initBitProto (1 / 3)) (initBitProto 1) (fun qA => qA)
      (fun _ _ _ => Real.toNNReal ((2 / 3 : ℚ) : ℝ)) := by
    refine (h12.trans h23).mono (fun _ _ => le_rfl) (fun _ _ _ => ?_)
    apply NNReal.coe_le_coe.mp
    push_cast [Real.coe_toNNReal]
    norm_num
  refine ⟨h13, fun S => Game.IndistinguishableWithin.not_of_lt 0 1 ⟨∅, askBitOnceEnv, []⟩
    (askBitOnceEnv_withinCalls ∅ [] 0) ?_⟩
  rw [ucGame, ucGame, ← advantage]
  dsimp only
  rw [advantage_initBitProto_askBitOnceEnv (p₁ := 1 / 3) (p₃ := 1)
    (by norm_num) (by norm_num) (by norm_num)]
  apply NNReal.coe_lt_coe.mp
  push_cast [Real.coe_toNNReal]
  norm_num

private theorem initBitProto_sharpness_eq_one (S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit) :
    ¬ Game.IndistinguishableWithin (ucGame (initBitProto 0) idleAdv) (ucGame (initBitProto 1) S)
      ucWithinCalls (fun _ _ => (3 / 4 : ℝ≥0)) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 1 ⟨∅, askBitOnceEnv, []⟩
    (askBitOnceEnv_withinCalls ∅ [] 0) ?_
  rw [ucGame, ucGame, ← advantage]
  dsimp only
  rw [advantage_initBitProto_askBitOnceEnv (p₁ := 0) (p₃ := 1)
    (by norm_num) (by norm_num) (by norm_num)]
  apply NNReal.coe_lt_coe.mp
  push_cast [Real.coe_toNNReal]
  norm_num

private theorem netThreshProto_multiplicative_sharpness :
    (∀ κ C, ((compSim (scaleNetSim 2) (compSim (scaleNetSim 3) (repeatNetAdv 2))) κ C).IsBounded
        35) ∧
      (∃ S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit,
        (∀ κ C, (S κ C).IsBounded 35) ∧
          Game.IndistinguishableWithin (ucGame (netThreshProto 2) (repeatNetAdv 2))
            (ucGame (netThreshProto 12) S) ucWithinCalls (fun _ _ => 0)) ∧
      (∀ S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit,
        (∀ κ C, (S κ C).IsBounded 11) →
        ¬ Game.IndistinguishableWithin (ucGame (netThreshProto 2) (repeatNetAdv 2))
          (ucGame (netThreshProto 12) S) ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0))) := by
  have h12 := netThreshProto_concreteEmulatesWithin 2 (d := 3) (by norm_num)
  have h23 := netThreshProto_concreteEmulatesWithin 6 (d := 2) (by norm_num)
  have h13 : ConcreteEmulatesWithin (netThreshProto 2) (netThreshProto 12)
      (fun qA κ => ucCompSimBound 2 (ucCompSimBound 3 (qA κ))) (fun _ _ _ => 0) := by
    simpa using (h12.trans h23)
  have hComp : ∀ κ C,
      ((compSim (scaleNetSim 2) (compSim (scaleNetSim 3) (repeatNetAdv 2))) κ C).IsBounded 35 :=
    fun κ C => by
      simpa [ucCompSimBound] using compSim_trans_isBounded
        (scaleNetSim_isBounded (d := 3) (by norm_num))
        (scaleNetSim_isBounded (d := 2) (by norm_num))
        (repeatNetAdv_isBounded 2) κ C
  obtain ⟨S₃₅, hS₃₅, hInd₃₅⟩ := h13 Unit Unit (repeatNetAdv 2) (fun _ => 2)
    (repeatNetAdv_isBounded 2)
  have hS₃₅' : ∀ κ C, (S₃₅ κ C).IsBounded 35 := fun κ C => by
    have h := hS₃₅ κ C
    dsimp only at h
    rw [ucCompSimBound_assoc 2 3 2] at h
    simpa [ucCompSimBound] using h
  refine ⟨hComp, ⟨S₃₅, hS₃₅', hInd₃₅⟩,
    fun S hS => Game.IndistinguishableWithin.not_of_lt 0 2 ⟨∅, probeSimEnv, []⟩
      (probeSimEnv_withinCalls ∅ [] 0) ?_⟩
  rw [ucGame, ucGame, ← advantage]
  dsimp only
  rw [advantage_netThreshProto_eq_one (B_src := 2) (B_tgt := 12)
    (qA := 2) (b := 11) le_rfl (by norm_num) S 0 (hS 0 ∅) []]
  exact show ((1 / 2 : ℝ≥0) < 1) by norm_num

private theorem partyThreshProto_budget_threshold_checks :
    (∀ κ z, advantage (partyThreshProto 2) falseConstProto idleAdv idleAdv
        ∅ (repeatAskPartyEnv 2) κ z = 0) ∧
      (∀ κ z, advantage (partyThreshProto 0) falseConstProto idleAdv idleAdv
        ∅ (repeatAskPartyEnv 0) κ z = 0) ∧
      (∀ (S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit),
        ¬ Game.IndistinguishableWithin (ucGame (partyThreshProto 2) idleAdv)
          (ucGame falseConstProto S) ucWithinCalls (fun _ _ => (3 / 4 : ℝ≥0))) ∧
      (∀ (S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit),
        ¬ Game.IndistinguishableWithin (ucGame (partyThreshProto 0) idleAdv)
          (ucGame falseConstProto S) ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0))) := by
  refine ⟨fun κ z => partyThreshProto_withinCalls_eq_zero 2 idleAdv (repeatAskPartyEnv 2) κ z
      (repeatAskPartyEnv_withinCalls 2 ∅ z κ),
    fun κ z => partyThreshProto_withinCalls_eq_zero 0 idleAdv (repeatAskPartyEnv 0) κ z
      (repeatAskPartyEnv_withinCalls 0 ∅ z κ),
    fun S => Game.IndistinguishableWithin.not_of_lt 0 3 ⟨∅, repeatAskPartyEnv 3, []⟩
      (repeatAskPartyEnv_withinCalls 3 ∅ [] 0) ?_,
    fun S => Game.IndistinguishableWithin.not_of_lt 0 1 ⟨∅, repeatAskPartyEnv 1, []⟩
      (repeatAskPartyEnv_withinCalls 1 ∅ [] 0) ?_⟩
  · rw [ucGame, ucGame, ← advantage]
    dsimp only
    rw [advantage_partyThreshProto_succ_eq_one 2 idleAdv S 0 []]
    norm_num
  · rw [ucGame, ucGame, ← advantage]
    dsimp only
    rw [advantage_partyThreshProto_succ_eq_one 0 idleAdv S 0 []]
    norm_num

end CslibFrontierTests.Crypto.ConcreteUcEmulation
