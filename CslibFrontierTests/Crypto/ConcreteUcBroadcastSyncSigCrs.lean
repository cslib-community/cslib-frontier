/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Functionality.BroadcastConcrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.CRSConcrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.SyncSigConcrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import Mathlib.Tactic.NormNum

/-!
# Concrete UC Tests for `fbc`, `fsyncSig`, and `fcrs`

Direct concrete-security client tests covering:
1. `fbc` `0`-error agreement and validity (`fbc_agreement_succWithin`, `fbc_validity_succWithin`),
   plus the `3`-query equivocation break against `equivocatingBroadcast`.
2. `fsyncSig` `0`-error unforgeability (`fsyncSig_unforgeable_succWithin`,
   `fsyncSig_inject_unforgeable_succWithin`), plus the `1`-query `.inject` and `(n + 3)`-query
   `readInbox` forgery breaks against `acceptAllSyncSig`.
3. `fcrs` `0`-error honest and backdoor replay consistency (`fcrs_consistency_succWithin`,
   `fcrs_backdoor_consistency_succWithin`), tight `1/4` total-variation transfer matching the
   `1`-query predicate refutation, `1/4` uniform guessing lower bound, `1/2` Boolean TV sharpness,
   and `fcrs_ppt_transfer` packaging.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteUcBroadcastSyncSigCrs

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
  Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### `fbc` and `equivocatingBroadcast` -/

/-- `fbc` achieves `0`-error concrete agreement over `3` parties with corrupted sender `0`. -/
theorem fbc_concrete_agreement_test {AdvQ AdvR : Type}
    (A : ExecAdversary 3 (BroadcastInput Bool) (BroadcastOutput Bool)
      (BroadcastBackQ 3 Bool) (BroadcastBackR 3 Bool) AdvQ AdvR)
    (z : ℕ → List Bool) {Resource : Type*}
    (Within : ℕ → Resource → Environment 3 (BroadcastInput Bool) (BroadcastOutput Bool) AdvQ AdvR →
      Prop) :
    Game.SuccWithin (fun Z κ => broadcastAgreementGame (fbc 3 0 Bool).toProtocol A {0} z Z κ)
      Within (fun _ _ => 0) :=
  fbc_agreement_succWithin A {0} z Within

/-- `fbc` achieves `0`-error concrete validity when the sender `0` is honest (`C = {1}`). -/
theorem fbc_concrete_validity_test {AdvQ AdvR : Type}
    (A : ExecAdversary 3 (BroadcastInput Bool) (BroadcastOutput Bool)
      (BroadcastBackQ 3 Bool) (BroadcastBackR 3 Bool) AdvQ AdvR)
    (z : ℕ → List Bool) {Resource : Type*}
    (Within : ℕ → Resource → Environment 3 (BroadcastInput Bool) (BroadcastOutput Bool) AdvQ AdvR →
      Prop) :
    Game.SuccWithin (fun Z κ => broadcastValidityGame 0 (fbc 3 0 Bool).toProtocol A {1} z Z κ)
      Within (fun _ _ => 0) :=
  fbc_validity_succWithin A {1} (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))) z Within

/-- `equivocatingBroadcast` is `PolyBounded 0`, `equivocationEnv` uses at most `3` queries, and
no `SuccWithin` bound `< 1` holds against `Game.WithinQueries 3`. -/
theorem equivocatingBroadcast_break_test (z : ℕ → List Bool) (κ : ℕ) :
    (equivocatingBroadcast 3 0 Bool).toProtocol.PolyBounded 0 ∧
      (equivocationEnv (n := 3) 1 2 true false κ []).IsQueryBounded 3 ∧
      ¬ Game.SuccWithin (fun Z κ' => broadcastAgreementGame
          (equivocatingBroadcast 3 0 Bool).toProtocol (dummyAdversary 3 _ _) {0} z Z κ')
        Game.WithinQueries (fun _ _ => (2⁻¹ : ℝ≥0)) := by
  refine ⟨equivocatingBroadcast_polyBounded 3 0 Bool,
    equivocationEnv_isQueryBounded 1 2 true false κ [], ?_⟩
  exact not_equivocatingBroadcast_agreement_succWithin_withinQueries
    (C := ({0} : Finset (Fin 3))) (i₁ := 1) (i₂ := 2) (κ := κ) (by decide) (by decide) (by decide)
    (by decide) (by decide : true ≠ false) z (q := fun _ => 3) (le_refl 3)
    (by norm_num : (2⁻¹ : ℝ≥0) < 1)

/-! ### `fsyncSig` and `acceptAllSyncSig` -/

/-- `fsyncSig` achieves `0`-error unforgeability (`readInbox` and `.inject`) for arbitrary `A` and
`Within`. -/
theorem fsyncSig_concrete_unforgeability_test {AdvQ AdvR : Type}
    (A : ExecAdversary 3 (SyncSigIn 3 Bool) (SyncSigOut 3 Bool)
      (SyncSigBackQ 3 Bool) (SyncSigBackR 3 Bool) AdvQ AdvR)
    (z : ℕ → List Bool) {Resource : Type*}
    (Within : ℕ → Resource → Environment 3 (SyncSigIn 3 Bool) (SyncSigOut 3 Bool) AdvQ AdvR →
      Prop) :
    Game.SuccWithin (fun Z κ => syncSigForgeGame 0 (fsyncSig 3 0 2 Bool).toProtocol A {1} z Z κ)
        Within (fun _ _ => 0) ∧
      Game.SuccWithin (fun Z κ => syncSigInjectGame 0 (fsyncSig 3 0 2 Bool).toProtocol A {1} z Z κ)
        Within (fun _ _ => 0) :=
  ⟨fsyncSig_unforgeable_succWithin A {1} z Within,
    fsyncSig_inject_unforgeable_succWithin A {1} z Within⟩

/-- `acceptAllSyncSig` is `PolyBounded 0`, admits a `1`-query `.inject` forgery, and admits a
`6`-query end-to-end `readInbox` forgery. -/
theorem acceptAllSyncSig_break_test (z : ℕ → List Bool) (κ : ℕ) :
    (acceptAllSyncSig 3 0 2 Bool).toProtocol.PolyBounded 0 ∧
      ¬ Game.SuccWithin (fun Z κ' => syncSigInjectGame 0
          (acceptAllSyncSig 3 0 2 Bool).toProtocol (dummyAdversary 3 _ _) {1} z Z κ')
        Game.WithinQueries (fun _ _ => (2⁻¹ : ℝ≥0)) ∧
      ¬ Game.SuccWithin (fun Z κ' => syncSigForgeGame 0
          (acceptAllSyncSig 3 0 2 Bool).toProtocol (dummyAdversary 3 _ _) {1} z Z κ')
        Game.WithinQueries (fun _ _ => (2⁻¹ : ℝ≥0)) := by
  refine ⟨acceptAllSyncSig_polyBounded 3 0 2 Bool, ?_, ?_⟩
  · exact not_acceptAllSyncSig_inject_succWithin_withinQueries (by decide : 0 < 2)
      (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))) 2 true z κ (by norm_num)
  · exact not_acceptAllSyncSig_forge_succWithin_withinQueries (by decide : 0 < 2)
      (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)))
      (by decide : (2 : Fin 3) ∉ ({1} : Finset (Fin 3))) true z κ (by norm_num)

/-! ### `fcrs` replay consistency, tight TV transfer, sharpness, and PPT packaging -/

/-- `fcrs` achieves `0`-error honest-party and backdoor consistency over `3` parties. -/
theorem fcrs_concrete_consistency_test {AdvQ AdvR : Type}
    (A : ExecAdversary 3 Unit Bool Unit Bool AdvQ AdvR)
    (z : ℕ → List Bool) {Resource : Type*}
    (Within : ℕ → Resource → Environment 3 Unit Bool AdvQ AdvR → Prop)
    (WithinBack : ℕ → Resource →
      Environment 3 Unit Bool (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Bool) → Prop) :
    Game.SuccWithin
        (fun Z κ => crsConsistencyGame (fcrs 3 (fun _ => ProbComp.uniform Bool)).toProtocol
          A {1} z Z κ) Within (fun _ _ => 0) ∧
      Game.SuccWithin
        (fun Z κ => crsBackdoorConsistencyGame
          (fcrs 3 (fun _ => ProbComp.uniform Bool)).toProtocol {1} z Z κ)
        WithinBack (fun _ _ => 0) :=
  ⟨fcrs_consistency_succWithin (fun _ => ProbComp.uniform Bool) A {1} z Within,
    fcrs_backdoor_consistency_succWithin (fun _ => ProbComp.uniform Bool) {1} z WithinBack⟩

/-- Biased Boolean sampler outputting `true` with probability `3/4` and `false` with `1/4`. -/
@[expose] noncomputable def biasBoolSampler : ℕ → ProbComp Bool :=
  fun _ => (fun i : Fin 4 => decide (i.val < 3)) <$> ProbComp.unifFin 3

private theorem biasBoolSampler_eval (κ : ℕ) :
    (biasBoolSampler κ).eval true = (3 : ℝ≥0∞) / 4 ∧
      (biasBoolSampler κ).eval false = (4 : ℝ≥0∞)⁻¹ := by
  constructor
  · suffices (4 : ℝ≥0∞)⁻¹ + 4⁻¹ + 4⁻¹ = (3 : ℝ≥0∞) / 4 by
      simpa [biasBoolSampler, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.map_apply,
        PMF.uniformOfFintype_apply, Fin.sum_univ_four] using this
    rw [div_eq_mul_inv, show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
  · simp [biasBoolSampler, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.map_apply,
      PMF.uniformOfFintype_apply, Fin.sum_univ_four]

/-- Tightness check: `fair` (`1/2`) vs `biasBoolSampler` (`3/4`) has exact `CloseTo` distance
`1/4`, yielding a `≤ 1/4` upper bound for every adversary and a `1`-query break below `1/4`. -/
theorem fcrs_tight_tv_transfer_test (C : Finset (Fin 3)) (z : ℕ → List Bool) (κ : ℕ) :
    (∀ {AdvQ AdvR : Type} (A : ExecAdversary 3 Unit Bool Unit Bool AdvQ AdvR)
        (Z : Environment 3 Unit Bool AdvQ AdvR),
      Game.advantage
        (exec (fcrs 3 (fun _ => ProbComp.uniform Bool)).toProtocol A C Z κ (z κ)).eval
        (exec (fcrs 3 biasBoolSampler).toProtocol A C Z κ (z κ)).eval ≤ (4⁻¹ : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
        (fun Z κ' => (exec (fcrs 3 (fun _ => ProbComp.uniform Bool)).toProtocol
          (dummyAdversary 3 _ _) C Z κ' (z κ')).eval)
        (fun Z κ' => (exec (fcrs 3 biasBoolSampler).toProtocol
          (dummyAdversary 3 _ _) C Z κ' (z κ')).eval)
        Game.WithinQueries (fun _ _ => (5⁻¹ : ℝ≥0)) := by
  have hclose : ∀ k, CloseTo (ProbComp.uniform Bool).eval (biasBoolSampler k).eval (4⁻¹ : ℝ≥0) := by
    intro k
    rw [Game.closeTo_iff_advantage_le]
    have h1 : (ProbComp.uniform Bool).eval true = (2 : ℝ≥0∞)⁻¹ := by
      simp [PMF.uniformOfFintype_apply]
    have h2 : (biasBoolSampler k).eval true = (3 : ℝ≥0∞) / 4 := (biasBoolSampler_eval k).1
    have hadv : Game.advantage (ProbComp.uniform Bool).eval (biasBoolSampler k).eval =
        (4⁻¹ : ℝ≥0) := by
      apply NNReal.coe_inj.mp
      rw [Game.coe_advantage]
      simp only [Game.succProbability, h1, h2, ENNReal.toNNReal_inv, ENNReal.toNNReal_div,
        ENNReal.toNNReal_ofNat, NNReal.coe_inv, NNReal.coe_div, NNReal.coe_ofNat]
      norm_num
    exact le_of_eq hadv
  refine ⟨fun A Z => advantage_fcrs_le_of_closeTo hclose A C Z κ (z κ), ?_⟩
  let pred : ℕ → Bool → Bool := fun _ b => b
  have hgap : Game.advantage ((ProbComp.uniform Bool).eval.map (pred κ))
      ((biasBoolSampler κ).eval.map (pred κ)) = (4⁻¹ : ℝ≥0) := by
    have hp1 : ((ProbComp.uniform Bool).eval.map (pred κ)) = (ProbComp.uniform Bool).eval := by
      change PMF.map id (ProbComp.uniform Bool).eval = _; exact PMF.map_id _
    have hp2 : ((biasBoolSampler κ).eval.map (pred κ)) = (biasBoolSampler κ).eval := by
      change PMF.map id (biasBoolSampler κ).eval = _; exact PMF.map_id _
    rw [hp1, hp2]
    apply NNReal.coe_inj.mp
    rw [Game.coe_advantage]
    simp only [Game.succProbability, ProbComp.eval_uniform, PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, (biasBoolSampler_eval κ).1, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_div, ENNReal.toNNReal_ofNat, NNReal.coe_inv, NNReal.coe_div,
      NNReal.coe_ofNat]
    norm_num
  exact not_fcrs_indistinguishableWithin_of_pred_gap
    (fun _ => ProbComp.uniform Bool) biasBoolSampler pred C z Game.WithinQueries κ 1
    (ε := fun _ _ => (5⁻¹ : ℝ≥0)) (crsDistinguishEnv_isQueryBounded pred κ [])
    (by rw [hgap]; norm_num)

/-- Explicit `1`-query guessing (`1/4` for uniform `Fin 4`) and `1`-query `Bool` TV sharpness
(`1/2`). -/
theorem fcrs_guessing_and_sharpness_test (C : Finset (Fin 3)) (z : ℕ → List Bool) (κ : ℕ) :
    Game.succProbability
        (exec (fcrs 3 (fun _ => Fin.val <$> ProbComp.unifFin 3)).toProtocol
          (dummyAdversary 3 _ _) C (crsGuessEnv (n := 3) (fun _ => 2)) κ (z κ)).eval =
        (4⁻¹ : ℝ≥0) ∧
      ¬ Game.SuccWithin
        (fun Z κ' => (exec (fcrs 3 (fun _ => Fin.val <$> ProbComp.unifFin 3)).toProtocol
          (dummyAdversary 3 _ _) C Z κ' (z κ')).eval)
        Game.WithinQueries (fun _ _ => (5⁻¹ : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
        (fun Z κ' => (exec (fcrs 3 (fun _ => ProbComp.uniform Bool)).toProtocol
          (dummyAdversary 3 _ _) C Z κ' (z κ')).eval)
        (fun Z κ' => (exec (fcrs 3 (fun _ => (pure true : ProbComp Bool))).toProtocol
          (dummyAdversary 3 _ _) C Z κ' (z κ')).eval)
        Game.WithinQueries (fun _ _ => (3⁻¹ : ℝ≥0)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using succProbability_exec_fcrs_crsGuessEnv_unifFin (n := 3) (fun _ => 4)
      (fun _ => by decide) (fun _ => (2 : Fin 4)) C z κ
  · exact not_fcrs_guess_succWithin_unifFin_withinQueries (n := 3) (fun _ => 4)
      (fun _ => by decide) (fun _ => (2 : Fin 4)) C z κ (by norm_num)
  · exact not_fcrs_indistinguishableWithin_bool_withinQueries (n := 3) C z κ (by norm_num)

/-- Fair two-bit coin-flip sampler used in the strict-PPT `fcrs_ppt_transfer` check. -/
@[expose] noncomputable def coinSampler : ℕ → ProbComp (List Bool) :=
  fun _ => (fun b => if b then [true, false] else [false, true]) <$> ProbComp.uniform Bool

private theorem coinSampler_isPPT : IsPPTOn encUnary encBits coinSampler := by
  refine IsPPTOn.map_with (isPPTOn_uniform_bool encUnary) ?_
  exact ComputableInPolyTime.ite (ComputableInPolyTime.snd encUnary encBool)
    (ComputableInPolyTime.const [true, false])
    (ComputableInPolyTime.const [false, true])

/-- `fcrs_ppt_transfer` packages strict-PPT certificates, `2 + 2` reachable reply bounds, and
asymptotic `Computational.Close` on `coinSampler`. -/
theorem fcrs_ppt_transfer_test :
    (fcrs 3 coinSampler).toProtocol.IsPPT (crsPartyPort 3 Decoder.bits)
        (crsBackPort Decoder.bits) ∧
      (∀ {AdvQ AdvR : Type} (A : ExecAdversary 3 Unit (List Bool) Unit (List Bool) AdvQ AdvR)
        (C : Finset (Fin 3)) (Z : Environment 3 Unit (List Bool) AdvQ AdvR),
        Computational.Close (exec (fcrs 3 coinSampler).toProtocol A C Z)
          (exec (fcrs 3 coinSampler).toProtocol A C Z)) := by
  have hpack := fcrs_ppt_transfer (n := 3) Decoder.bits coinSampler_isPPT coinSampler_isPPT
    (ε := fun _ => 0) (B := fun _ => 2)
    (fun _ => by simp)
    negligible_zero
    (fun κ x hx => by
      simp only [coinSampler, ProbComp.eval_map, PMF.mem_support_map_iff] at hx
      rcases hx with ⟨b, _, rfl⟩
      cases b <;> decide)
  exact ⟨hpack.1, hpack.2.2.2⟩

end CslibFrontierTests.Crypto.ConcreteUcBroadcastSyncSigCrs
