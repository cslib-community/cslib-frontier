/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.Concrete
import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete-Security Tests for Shipped UC Constructions (`UCSymmetricAE`, `CRSCommitment`,
  `UCSignature`)

Exercises positive concrete bounds, `1:1` and `3 * q + 6` query preservation, asymptotic bridges,
and non-vacuity negative witnesses across all three constructions:

1. **`UCSymmetricAE.Concrete`:**
   - Explicit `plainCipher` satisfies concrete `(WithinTimeAndQueries, 1)` real/ideal AE security
     and fails `(WithinTimeAndQueries, 0)` (non-vacuity).
   - Corrupted-party exact `0`-error UC bound (`uc_ae_advantage_le_of_queryWithin`), `1:1` query
     preservation (`isQueryBounded_ucToAEAdversary`), and asymptotic bridge
     (`uc_ae_emulatesOn_of_within`).
2. **`CRSCommitment.Concrete`:**
   - Group descriptor `d23` (`order = 11`) gives unconditional concrete bounds `0` for `C = {0, 1}`
     and `(11 : ℝ≥0)⁻¹ + 1 / 2 ^ κ` for `C = {0}` via
     `crsCommit_corrupt_indistinguishableWithin`, plus honest-committer `DDHWithinTime` bounds
     (`crsCommit_advantage_le_of_ddhWithin`) and `ddh_of_indistinguishableWithin`.
3. **`UCSignature.Concrete`:**
   - Tight `6`-query UC impossibility (`3 * 0 + 6 = 6`) for `testEchoScheme` via the concrete
     query-bounded converse `eufCma_succWithin_of_ucQueryWithin`, plus `WithinTime` impossibility
     via `eufCma_concrete_of_ucWithinTime` and forward `1:1` query transfer
     (`sig_indistinguishableWithin_of_querySuccWithin`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCConstructionsConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Symmetric AE concrete bounds & non-vacuity -/

private noncomputable def plainCipher : SymmetricCipher where
  keyGen _ := pure []
  encrypt _ _ msg := pure msg
  decrypt _ _ ct := some ct
  keyGen_ppt := by ppt
  encrypt_ppt := by ppt
  decrypt_polyTime := by polytime
  decrypt_encrypt := by
    intro _ _ _ _ _ _ hct
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    rfl

private theorem plainCipher_realIdealAEWithin_one :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (plainCipher.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (plainCipher.aeIdealGame adversary n))
      (Game.WithinTimeAndQueries encBool) (fun _ _ => 1) :=
  fun _ _ _ _ => Game.advantage_le_one _ _

private def oneQueryAEDistinguisher : CCAAdversary := fun _ _ => do
  let ct ← List.take 1 <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, [true])
  return ct.headD false

private theorem oneQueryAEDistinguisher_isOraclePPT :
    IsOraclePPT encBool oneQueryAEDistinguisher := by
  have hq : IsOraclePPTOn (Operation := Bool) (encProd encUnary encBits) encBits
      (fun _ => List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, [true])) :=
    IsOraclePPTOn.query_take false (ComputableInPolyTime.const [true])
      (ComputableInPolyTime.const 1)
  have hret : ComputableInPolyTime (fun ct : List Bool => ct.headD false) encBits encBool :=
    ComputableInPolyTime.headD false
  exact (hq.map hret).congr fun _ _ _ _ => by
    simp only [oneQueryAEDistinguisher, map_eq_bind_pure_comp, bind_assoc]; rfl

private theorem plainCipher_not_realIdealAEWithin_zero :
    ¬ Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (plainCipher.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (plainCipher.aeIdealGame adversary n))
      (Game.WithinTimeAndQueries encBool) (fun _ _ => 0) := by
  intro hAE
  obtain ⟨T₀, Q₀, _, _, hcomp, hq⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTimeAndQueries.mp
      oneQueryAEDistinguisher_isOraclePPT
  have hadv := hAE 1 (T₀ 1 0, Q₀ 1 0) oneQueryAEDistinguisher
    ⟨Game.withinOracleTime_iff.mpr ⟨T₀, le_rfl, hcomp⟩, hq 1 []⟩
  dsimp only at hadv
  have hreal : ProbComp.eval (plainCipher.aeRealGame oneQueryAEDistinguisher 1) =
      PMF.pure true := by
    dsimp only [SymmetricCipher.aeRealGame, plainCipher, oneQueryAEDistinguisher]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_map, OracleComp.interpret_pure,
      ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_map, StateT.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, pure_bind, bind_assoc]
    dsimp only [StateT.run, SymmetricCipher.aeRealOracle]
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil, BEq.refl,
      pure_bind, map_pure, ProbComp.eval_pure, PMF.pure_bind]
    rfl
  have hideal : ProbComp.eval (plainCipher.aeIdealGame oneQueryAEDistinguisher 1) =
      PMF.pure false := by
    dsimp only [SymmetricCipher.aeIdealGame, plainCipher, oneQueryAEDistinguisher]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_map, OracleComp.interpret_pure,
      ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_map, StateT.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, pure_bind, bind_assoc]
    dsimp only [StateT.run, SymmetricCipher.aeIdealOracle]
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil, BEq.refl,
      pure_bind, map_pure, ProbComp.eval_pure, PMF.pure_bind, List.replicate]
    rfl
  rw [hreal, hideal] at hadv
  have hadv' := NNReal.coe_le_coe.mpr hadv
  simp only [Game.advantage, Game.succProbability, PMF.pure_apply, ↓reduceIte, Bool.true_eq_false,
    NNReal.coe_zero] at hadv'
  norm_num at hadv'

example (κ q : ℕ)
    (Z : Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR))
    (draw : Computational.Sampler) :
    Game.advantage
        (Computational.sampled (exec (aeProtocol plainCipher) (dummyAdversary 2 _ _) {0} Z) draw κ)
        (Computational.sampled
          (exec faeFixedLen.toProtocol (compSim (aeSim plainCipher) (dummyAdversary 2 _ _)) {0} Z)
          draw κ) ≤ 0 := by
  have h := uc_ae_advantage_le_of_queryWithin (E := plainCipher)
    (hAE := fun _ _ _ _ => Game.advantage_le_one _ _)
    (dummyAdversary 2 _ _) Z draw {0} κ q (fun h0 => absurd h0 (by simp))
  simpa using h

example (E : SymmetricCipher) {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      (Game.WithinTimeAndQueries encBool) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n)))
    {Q R : Type} (ctl : WordPort Q R) :
    Computational.EmulatesOn aePartyPort ctl (aeSourceProfile ctl) (aeTargetProfile Q R)
      (aeProtocol E) faeFixedLen.toProtocol :=
  uc_ae_emulatesOn_of_within hAE hneg ctl

/-! ### 2. CRS commitment concrete bounds (`d23` Schnorr group, `order = 11`) -/

private def d23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private def constD23 : ℕ → schnorrGroups.Desc := fun _ => d23

private theorem computable_constD23 :
    ComputableInPolyTime constD23 encUnary schnorrGroups.encDesc :=
  ComputableInPolyTime.const d23

example (κ : ℕ) :
    Game.advantage
        (Computational.sampled
          (exec (crsCommitProtocol schnorrGroups constD23) (dummyAdversary 2 _ _) {0, 1}
            (fun _ _ => pure false))
          (fun _ => pure []) κ)
        (Computational.sampled
          (exec fcom.toProtocol (crsCommitSim schnorrGroups constD23) {0, 1}
            (fun _ _ => pure false))
          (fun _ => pure []) κ) ≤ 0 := by
  have h := crsCommit_corrupt_indistinguishableWithin (F := schnorrGroups) constD23
    (C := {0, 1}) (by decide) κ () (fun _ _ => pure false, fun _ => pure []) trivial
  simpa using h

example (κ : ℕ) :
    Game.advantage
        (Computational.sampled
          (exec (crsCommitProtocol schnorrGroups constD23) (dummyAdversary 2 _ _) {0}
            (fun _ _ => pure false))
          (fun _ => pure []) κ)
        (Computational.sampled
          (exec fcom.toProtocol (crsCommitSim schnorrGroups constD23) {0}
            (fun _ _ => pure false))
          (fun _ => pure []) κ) ≤ (11 : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ := by
  have h := crsCommit_corrupt_indistinguishableWithin (F := schnorrGroups) constD23
    (C := {0}) (by decide) κ () (fun _ _ => pure false, fun _ => pure []) trivial
  simpa [constD23, d23, schnorrGroups] using h

example {ε : ℕ → ℕ → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (schnorrGroups.ddhRealGame (fun n => PMF.pure (constD23 n)))
      (schnorrGroups.ddhRandomGame (fun n => PMF.pure (constD23 n)))
      (DDHWithinTime schnorrGroups constD23) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n)))
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.EmulatesOn fcomPartyPort control (crsCommitSource control)
      (crsCommitTarget AdvQ AdvR) (crsCommitProtocol schnorrGroups constD23) fcom.toProtocol :=
  crsCommit_emulatesOn_of_ddhWithin computable_constD23 hDDH hneg control

/-! ### 3. UC signature concrete bidirectional bounds & `6`-query impossibility -/

private noncomputable def testEchoScheme : WordSignatureScheme where
  keyGen _ := pure ([true], [false])
  sign _ msg := pure msg
  verify _ msg sig := decide (msg = sig)
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign _ _ _ _ _ _ hsig := by
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp
      (by simpa only [ProbComp.eval_pure] using hsig)
    simp

private def zeroQueryEchoForger : Forger := fun _ _ => pure ([true], [true])

private theorem isOraclePPT_zeroQueryEchoForger :
    IsOraclePPT (encProd encBits encBits) zeroQueryEchoForger :=
  (ComputableInPolyTime.const (encIn := encProd encUnary encBits)
    (encOut := encProd encBits encBits) ([true], [true])).isPPTOn.isOraclePPTOn.congr
      fun _ _ _ _ => by
        simp only [zeroQueryEchoForger, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
          ProbComp.eval_pure, PMF.pure_map]

private theorem zeroQueryEchoForger_isQueryBounded (κ : ℕ) (pk : List Bool) :
    (zeroQueryEchoForger κ pk).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

private theorem testEchoScheme_zeroQuery_win (κ : ℕ) :
    Game.succProbability (ProbComp.eval (testEchoScheme.eufCmaGame zeroQueryEchoForger κ)) = 1 := by
  have heq : ProbComp.eval (testEchoScheme.eufCmaGame zeroQueryEchoForger κ) = PMF.pure true := by
    simp only [WordSignatureScheme.eufCmaGame, testEchoScheme, zeroQueryEchoForger,
      OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure, pure_bind]
    rfl
  rw [heq]
  simp [Game.succProbability]

private theorem not_testEchoScheme_querySuccWithin_half :
    ¬ Game.SuccWithin (fun forger n => ProbComp.eval (testEchoScheme.eufCmaGame forger n))
      (fun n q forger =>
        IsOraclePPT (encProd encBits encBits) forger ∧ ∀ pk, (forger n pk).IsQueryBounded q)
      (fun _ _ => 1 / 2) := by
  intro h
  have hle := h 0 0 zeroQueryEchoForger
    ⟨isOraclePPT_zeroQueryEchoForger, zeroQueryEchoForger_isQueryBounded 0⟩
  rw [testEchoScheme_zeroQuery_win] at hle
  have hle' := NNReal.coe_le_coe.mpr hle
  norm_num at hle'

/-- Tight `6`-query UC concrete impossibility (`3 * 0 + 6 = 6`) for `testEchoScheme` derived
directly through `eufCma_succWithin_of_ucQueryWithin`. -/
private theorem testEchoScheme_not_ucQueryWithin_six :
    ¬ (∀ (κ qUC : ℕ)
      (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
        (RoutedNetR SigOutput Unit))
      (draw : Computational.Sampler),
      (sigSource testEchoScheme sigRealNetPort).Tests sigPartyPort sigRealNetPort
        (dummyAdversary 2 _ _) ∅ Z →
      IsPPTOn encUnary encBits draw →
      (∀ z, (Z κ z).IsQueryBounded qUC) →
      ∃ sim : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
        (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit),
        Game.advantage
          (Computational.sampled (exec (sigProtocol testEchoScheme) (dummyAdversary 2 _ _) ∅ Z)
            draw κ)
          (Computational.sampled (exec fsig.toProtocol sim ∅ Z) draw κ) ≤ 1 / 2) := by
  intro hUC
  have hbad := eufCma_succWithin_of_ucQueryWithin testEchoScheme (εUC := fun _ _ => 1 / 2) hUC
  exact not_testEchoScheme_querySuccWithin_half hbad

/-- Concrete `WithinTime` UC impossibility for `testEchoScheme` via
`eufCma_concrete_of_ucWithinTime`. -/
private theorem testEchoScheme_not_ucWithinTime_half :
    ¬ (∀ (κ t : ℕ)
      (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
        (RoutedNetR SigOutput Unit))
      (draw : Computational.Sampler),
      (sigSource testEchoScheme sigRealNetPort).Tests sigPartyPort sigRealNetPort
        (dummyAdversary 2 _ _) ∅ Z →
      IsPPTOn encUnary encBits draw →
      Game.WithinTime encBool κ t
        (fun κ z => exec (sigProtocol testEchoScheme) (dummyAdversary 2 _ _) ∅ Z κ z) →
      ∃ sim : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
        (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit),
        Game.advantage
          (Computational.sampled (exec (sigProtocol testEchoScheme) (dummyAdversary 2 _ _) ∅ Z)
            draw κ)
          (Computational.sampled (exec fsig.toProtocol sim ∅ Z) draw κ) ≤ 1 / 2) := by
  intro hUC
  obtain ⟨T, _, hbound⟩ :=
    eufCma_concrete_of_ucWithinTime testEchoScheme (εUC := fun _ _ => 1 / 2) hUC
      zeroQueryEchoForger isOraclePPT_zeroQueryEchoForger
  have hle := hbound 0
  rw [testEchoScheme_zeroQuery_win] at hle
  have hle' := NNReal.coe_le_coe.mpr hle
  norm_num at hle'

example (S : WordSignatureScheme) {εQ : ℕ → ℕ → ℝ≥0}
    (hEUF : Game.SuccWithin (fun forger n => ProbComp.eval (S.eufCmaGame forger n))
      (fun n q forger => ∀ pk, (forger n pk).IsQueryBounded q) εQ)
    {Q R : Type} (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R)
    (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (fun tester κ => Computational.sampled (exec (sigProtocol S) A C tester.1) tester.2 κ)
      (fun tester κ =>
        Computational.sampled (exec fsig.toProtocol (compSim (sigSim S) A) C tester.1)
          tester.2 κ)
      (SigUCQueryWithin A C) (fun κ q => if (0 : Fin 2) ∈ C then 0 else εQ κ q) :=
  sig_indistinguishableWithin_of_querySuccWithin hEUF A C

end CslibFrontierTests.Crypto.UCConstructionsConcrete
