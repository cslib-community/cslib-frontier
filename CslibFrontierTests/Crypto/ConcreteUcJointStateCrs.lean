/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Concrete
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete Corrupted-Committer UC and Honest-Committer Separation Tests for `UCJointStateCRS`

Standalone private `module` tests for
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Concrete`:
1. Simulator call budgets (`jucCRSSimBound`, `jucCRSSim_isBounded`, `jucCRSSim_polyBounded`) on the
   concrete Schnorr group `d23` of order `11` (`3 * (κ + 4) + 2`, independent of `m`).
2. Corrupted-committer `< 1` regimes on `d23` with concrete `1`-call environments: exact `0`
   advantage for `{0, 1}` and `1 / 11 + 1 / 2 ^ κ ≤ 13 / 22 < 1` for both `{0}` and `{0, 1}`.
3. Black-box `compSim` transfer and factor-`1` joint-state composition into a concrete `2`-call
   outer protocol over `10` sessions for a corrupted committer on `d23`.
4. Honest-committer separation: error `1 / 2` fails at `κ = 6` on `d23` for every `m`, the
   corrupted-receiver set `{1}` has a `1`-call environment with advantage above `1 / 2`, and error
   `1 / 4` fails for every prime-order group family.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcJointStateCrs

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.JointStateCRS
  Cslib.Crypto.Protocols.UC.JointStateCRS.JointStateCRSInternal
open scoped NNReal ENNReal

/-! ### 1. Concrete Schnorr group `d23` and simulator call budgets -/

private def d23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private def constD23 : ℕ → schnorrGroups.Desc := fun _ => d23

private theorem order_d23 : schnorrGroups.order d23 = 11 := rfl

private theorem jucCRSSimBound_d23 (κ : ℕ) :
    jucCRSSimBound schnorrGroups constD23 κ = 3 * (κ + 4) + 2 := by
  have h11 : (Turing.MultiTapeTM.encNat 11).length = 4 := by decide
  simp only [jucCRSSimBound, constD23, order_d23, h11]

private theorem jucCRSSim_d23_budget (m κ : ℕ) (C : Finset (Fin 2)) :
    (jucCRSSim schnorrGroups constD23 m κ C).IsBounded (3 * (κ + 4) + 2) := by
  simpa only [jucCRSSimBound_d23] using jucCRSSim_isBounded schnorrGroups constD23 m κ C

private theorem jucCRSSim_d23_polyBudget (m : ℕ) :
    (jucCRSSim schnorrGroups constD23 m).PolyBounded (3 * (Polynomial.X + 4) + 2) :=
  jucCRSSim_polyBounded schnorrGroups constD23 m (pOrd := 4) fun _ => by
    simp only [constD23, order_d23, Polynomial.eval_ofNat]
    decide

private theorem jucCRSSim_d23_concrete_values (m : ℕ) (C : Finset (Fin 2)) :
    (jucCRSSim schnorrGroups constD23 m 0 C).IsBounded 14 ∧
      (jucCRSSim schnorrGroups constD23 m 4 C).IsBounded 26 :=
  ⟨jucCRSSim_d23_budget m 0 C, jucCRSSim_d23_budget m 4 C⟩

/-! ### 2. Corrupted-committer `< 1` regimes -/

private noncomputable def corruptCommitCRSEnv (m : ℕ) :
    Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR := fun _ _ => do
  let rCRS ← queryAdv (.inr (.inr (.inr ())))
  match rCRS with
  | .inr (.inr (.inr _)) => return true
  | _ => return false

private theorem corruptCommitCRSEnv_withinCalls (m κ : ℕ) (C : Finset (Fin 2)) (z : List Bool) :
    ucWithinCalls κ 1 ⟨C, corruptCommitCRSEnv m, z⟩ := by
  dsimp only [ucWithinCalls, corruptCommitCRSEnv, queryAdv, ProbOracleComp.query]
  have hq : OracleComp.IsQueryBounded
      (OracleComp.query (spec := probOracleSpec (JucCRSExecSpec m))
        (Sum.inr (.inr (.inr (.inr (.inr ())))))) 1 :=
    OracleComp.IsCostBounded.query _
  have hb : OracleComp.IsQueryBounded (corruptCommitCRSEnv m κ z) (1 + 0) :=
    hq.bind fun r => by
      rcases r with _ | _ | _ | _ <;> exact OracleComp.IsCostBounded.pure _ 0
  exact hb.mono le_rfl

private theorem jucCRS_corruptBoth_d23_oneCall (m κ : ℕ) (z : List Bool) :
    let test : UCTest 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
        (JucCRSRoutedQ m) JucCRSRoutedR := ⟨{(0 : Fin 2), 1}, corruptCommitCRSEnv m, z⟩
    ucWithinCalls κ 1 test ∧
      Game.advantage (ucDummyGame (jucCRSProtocol schnorrGroups constD23 m) test κ)
          (ucGame (fcom.multiSession (Fin m)).toProtocol
            (jucCRSSim schnorrGroups constD23 m) test κ) = 0 := by
  intro test
  have hw : ucWithinCalls κ 1 test := corruptCommitCRSEnv_withinCalls m κ {(0 : Fin 2), 1} z
  have hle := jucCRS_corruptBoth_indistinguishableWithin (Within := ucWithinCalls)
    schnorrGroups constD23 m κ 1 test ⟨by simp [test], by simp [test], hw⟩
  exact ⟨hw, le_antisymm hle zero_le⟩

private theorem jucCRS_corruptCommitter_d23_lt_one (m κ : ℕ) (hκ : 1 ≤ κ) (z : List Bool) :
    let t0 : UCTest 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
        (JucCRSRoutedQ m) JucCRSRoutedR := ⟨{(0 : Fin 2)}, corruptCommitCRSEnv m, z⟩
    let t01 : UCTest 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
        (JucCRSRoutedQ m) JucCRSRoutedR := ⟨{(0 : Fin 2), 1}, corruptCommitCRSEnv m, z⟩
    Game.IndistinguishableWithin
        (ucDummyGame (jucCRSProtocol schnorrGroups constD23 m))
        (ucGame (fcom.multiSession (Fin m)).toProtocol
          (jucCRSSim schnorrGroups constD23 m))
        (fun κ qZ test => (0 : Fin 2) ∈ test.corrupted ∧ ucWithinCalls κ qZ test)
        (fun κ _ => (11 : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) ∧
      ucWithinCalls κ 1 t0 ∧ ucWithinCalls κ 1 t01 ∧
      Game.advantage (ucDummyGame (jucCRSProtocol schnorrGroups constD23 m) t0 κ)
          (ucGame (fcom.multiSession (Fin m)).toProtocol
            (jucCRSSim schnorrGroups constD23 m) t0 κ) ≤ (13 / 22 : ℝ≥0) ∧
      Game.advantage (ucDummyGame (jucCRSProtocol schnorrGroups constD23 m) t01 κ)
          (ucGame (fcom.multiSession (Fin m)).toProtocol
            (jucCRSSim schnorrGroups constD23 m) t01 κ) ≤ (13 / 22 : ℝ≥0) ∧
      (13 / 22 : ℝ≥0) < 1 := by
  intro t0 t01
  have h11 : ∀ k, (schnorrGroups.order (constD23 k) : ℝ≥0) = 11 := fun _ => by
    simp only [constD23, order_d23, Nat.cast_ofNat]
  have hw0 : ucWithinCalls κ 1 t0 := corruptCommitCRSEnv_withinCalls m κ {(0 : Fin 2)} z
  have hw01 : ucWithinCalls κ 1 t01 := corruptCommitCRSEnv_withinCalls m κ {(0 : Fin 2), 1} z
  have hpow : (2 : ℝ≥0) ^ 1 ≤ (2 : ℝ≥0) ^ κ := pow_le_pow_right₀ (by norm_num) hκ
  have hle : (11 : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ ≤ (13 / 22 : ℝ≥0) := by
    have hinv : 1 / (2 : ℝ≥0) ^ κ ≤ 1 / (2 : ℝ≥0) ^ 1 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) hpow
    calc (11 : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ ≤ (11 : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ 1 := by gcongr
      _ = 13 / 22 := by norm_num
  have hle' : (fun k _ => (schnorrGroups.order (constD23 k) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ k) κ 1 ≤
      (13 / 22 : ℝ≥0) := by
    simpa only [h11 κ] using hle
  refine ⟨?_, hw0, hw01, ?_, ?_, by norm_num⟩
  · intro κ' qZ test htest
    have hraw := jucCRS_corruptCommitter_indistinguishableWithin (Within := ucWithinCalls)
      schnorrGroups constD23 m κ' qZ test htest
    dsimp only at hraw ⊢
    rw [h11 κ'] at hraw
    exact hraw
  · dsimp only [JucCRSRoutedQ, JucCRSRoutedR]
    exact (jucCRS_corruptCommitter_indistinguishableWithin (Within := ucWithinCalls)
      schnorrGroups constD23 m κ 1 t0 ⟨by simp [t0], hw0⟩).trans hle'
  · dsimp only [JucCRSRoutedQ, JucCRSRoutedR]
    exact (jucCRS_corruptCommitter_indistinguishableWithin (Within := ucWithinCalls)
      schnorrGroups constD23 m κ 1 t01 ⟨by simp [t01], hw01⟩).trans hle'

/-! ### 3. Corrupted-committer `compSim` transfer and factor-`1` joint-state composition -/

private def twoSessionComOuter (m : ℕ) (hm : 1 < m) :
    MultiHybridProtocol m 2 CommitmentInput (Option CommitmentOutput) Unit Unit
      CommitmentInput CommitmentOutput := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl (p, inp) => fun s => do
          let r0 ← ProbOracleComp.query ⟨⟨0, by omega⟩, p, inp⟩
          let r1 ← ProbOracleComp.query ⟨⟨m - 1, by omega⟩, p, inp⟩
          pure (some (if p = 0 then r0 else r1), s)
      | .inr () => fun s => pure ((), s) }

private theorem jucCRS_corruptCommitter_compSim_and_compose_d23 :
    let ρ := twoSessionComOuter 10 (by omega)
    let A := dummyAdversary 2 (RoutedNetQ 2 (SubSessionInput (Fin 10) CommitmentInput)
      (JucCRSFullNetQ 10)) JucCRSRoutedR
    Game.IndistinguishableWithin
        (ucGame (jucCRSProtocol schnorrGroups constD23 10) A)
        (ucGame (fcom.multiSession (Fin 10)).toProtocol
          (compSim (jucCRSSim schnorrGroups constD23 10) A))
        (fun κ qZ test => (0 : Fin 2) ∈ test.corrupted ∧ ucWithinCalls κ qZ test)
        (fun κ _ => (11 : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) ∧
      Game.IndistinguishableWithin
        (ucDummyGame (UC.compose ρ.toJoint (jucCRSProtocol schnorrGroups constD23 10)))
        (ucGame (UC.composeMulti ρ fcom.toProtocol)
          (jointDemux (hybridSim (jucCRSSim schnorrGroups constD23 10))))
        (fun κ qZ test => (0 : Fin 2) ∈ test.corrupted ∧ ucWithinCalls κ qZ test)
        (fun κ _ => (11 : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) ∧
      (11 : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ 1 < 1 := by
  intro ρ A
  refine ⟨?_, ?_, by norm_num⟩
  · simpa only [constD23, order_d23, Nat.cast_ofNat] using
      jucCRS_corruptCommitter_compSim_indistinguishableWithin schnorrGroups constD23 10 A
  · simpa only [constD23, order_d23, Nat.cast_ofNat] using
      jucCRS_corruptCommitter_compose_toJoint_indistinguishableWithin schnorrGroups constD23 10 ρ

/-! ### 4. Honest-committer separation -/

/-- Error `1 / 2` fails at `κ = 6` on `d23` for every session count
(`1 / 2 + (1 / 11 + 1 / 64) < 1`). -/
private theorem jucCRS_d23_not_indistinguishableWithin_half (m : ℕ) :
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (jucCRSProtocol schnorrGroups constD23 m))
        (ucGame (fcom.multiSessionProtocol (Fin m)) (jucCRSSim schnorrGroups constD23 m))
        ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨Z, hZ⟩ :=
    jucCRS_honestCommitter_advantage_ge schnorrGroups constD23 m (C := ∅) (by decide)
  obtain ⟨hw, hge⟩ := hZ 6 []
  dsimp only [JucCRSRoutedQ, JucCRSRoutedR] at hw hge ⊢
  have hlt : (1 / 2 : ℝ≥0) +
      ((schnorrGroups.order (constD23 6) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ 6) < 1 := by
    simp only [constD23, order_d23, Nat.cast_ofNat]
    norm_num
  have hadv := lt_of_add_lt_add_right (hlt.trans_le hge)
  intro hind
  have hle := hind 6 1 ⟨∅, Z, []⟩ hw
  exact not_le_of_gt hadv hle

/-- With only the receiver corrupted, a `1`-call environment reaches advantage above `1 / 2` at
`κ = 6` on `d23`. -/
private theorem jucCRS_d23_corruptReceiver_advantage (m : ℕ) :
    ∃ Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
        (JucCRSRoutedQ m) JucCRSRoutedR,
      ucWithinCalls 6 1 ⟨{1}, Z, []⟩ ∧
        (1 / 2 : ℝ≥0) < Game.advantage
          (ucDummyGame (jucCRSProtocol schnorrGroups constD23 m) ⟨{1}, Z, []⟩ 6)
          (ucGame (fcom.multiSessionProtocol (Fin m)) (jucCRSSim schnorrGroups constD23 m)
            ⟨{1}, Z, []⟩ 6) := by
  obtain ⟨Z, hZ⟩ := jucCRS_honestCommitter_advantage_ge schnorrGroups constD23 m (C := {1})
    (by decide)
  obtain ⟨hw, hge⟩ := hZ 6 []
  refine ⟨Z, hw, lt_of_add_lt_add_right (lt_of_lt_of_le ?_ hge)⟩
  simp only [constD23, order_d23, Nat.cast_ofNat]
  norm_num

/-- Error `1 / 4` fails for every prime-order group family and session count. -/
private theorem jucCRS_not_indistinguishableWithin_quarter (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (m : ℕ) :
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (jucCRSProtocol F d m))
        (ucGame (fcom.multiSessionProtocol (Fin m)) (jucCRSSim F d m))
        ucWithinCalls (fun _ _ => (1 / 4 : ℝ≥0)) := by
  obtain ⟨Z, hZ⟩ := jucCRS_honestCommitter_advantage_ge F d m (C := ∅) (by decide)
  obtain ⟨hw, hge⟩ := hZ 3 []
  dsimp only [JucCRSRoutedQ, JucCRSRoutedR] at hw hge ⊢
  have hord : (F.order (d 3) : ℝ≥0)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast (F.prime_order (d 3)).two_le)
  have hlt : (1 / 4 : ℝ≥0) + ((F.order (d 3) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ 3) < 1 := by
    have hsub : (1 / 4 : ℝ≥0) + ((1 / 2 : ℝ≥0) + 1 / (2 : ℝ≥0) ^ 3) < 1 := by norm_num
    exact lt_of_le_of_lt (by gcongr) hsub
  have hadv := lt_of_add_lt_add_right (hlt.trans_le hge)
  intro hind
  have hle := hind 3 1 ⟨∅, Z, []⟩ hw
  exact not_le_of_gt hadv hle

end CslibFrontierTests.Crypto.ConcreteUcJointStateCrs
