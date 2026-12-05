/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests of candidate modules)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryTake
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Tidy
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg

/-!
# Shared closed-run halting laws and binary division degree tests

Behavioral tests for:
* `Turing.MultiTapeTM.ofBits_reverse`, `ComputableInDegree.bitsToNat`,
  `ComputableInDegree.binaryValue` in `Encodings.Decoder.Nat`,
* `Turing.MultiTapeTM.ComputableInDegree.binary_divMod`, `.binary_div`, `.binary_mod` in
  `Internal.PolyTimeBinaryDivision`, and
* `Turing.MultiTapePTM.runOracleConfigFrom_empty`, `runsWords_closed_halted`,
  `ComputesTidily.closed_halted`, and `ComputesTidily.eval_runClosed_sample` in
  `Probabilistic.RunsWords` and `Probabilistic.Tidy`, instantiated on `coinMachine`.
-/

public section

namespace CslibFrontierTests.Machines.Turing.MultiTape.Probabilistic.ClosedRunAndBinaryDivision

open Cslib Cslib.Probability _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

/-! ### Little-endian vs MSB decoding and degree certificates -/

theorem ofBits_reverse_examples :
    ofBits [true, false, true].reverse = 5 ∧
    Cslib.BitString.binaryValue [true, false, true] = 5 ∧
    ofBits ([] : List Bool).reverse = 0 ∧
    ofBits [true, false, false, false, false] = 1 ∧
    ofBits [false, false, false, false, true] = 16 ∧
    Cslib.BitString.binaryValue [true, false, false, false, false] = 16 := by
  decide

theorem ofBits_reverse_law (w : List Bool) :
    ofBits w.reverse = Cslib.BitString.binaryValue w :=
  ofBits_reverse w

theorem degree_decode_pair :
    ComputableInDegree
      (fun p : List Bool × List Bool => (ofBits p.1, Cslib.BitString.binaryValue p.2))
      (encProd encBits encBits) (encProd encNat encNat) 1 1 :=
  (ComputableInDegree.bitsToNat.comp (.fst encBits encBits)).prod_le
    (ComputableInDegree.binaryValue.comp (.snd encBits encBits)) (by decide) (by decide)

/-! ### Degree-(2, 1) binary division and remainder certificates -/

theorem binary_divMod_values :
    (13 / 5, 13 % 5) = (2, 3) ∧ (7 / 0, 7 % 0) = (0, 7) := by
  decide

theorem degree_binary_divMod_pair :
    ComputableInDegree (fun p : ℕ × ℕ => (p.1 / p.2, p.1 % p.2))
      (encProd encNat encNat) (encProd encNat encNat) 2 1 :=
  ComputableInDegree.binary_div.prod_le ComputableInDegree.binary_mod (by decide) (by decide)

theorem polyTime_binary_divMod :
    ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 / p.2, p.1 % p.2))
      (encProd encNat encNat) (encProd encNat encNat) :=
  ComputableInDegree.binary_divMod.computableInPolyTime

/-! ### Closed-run halting and sampling laws on `coinMachine` -/

private theorem coinMachine_computesTidily :
    (coinMachine (Operation := Empty)).ComputesTidily [] 1
      (ProbOracleComp.sample (encBool <$> ProbComp.uniform Bool)) := by
  have htidy := (runsWords_coinMachine (Operation := Empty) [] []).computesTidily_map
  rwa [← ProbOracleComp.sample_map] at htidy

theorem coinMachine_runOracleConfigFrom_empty (fuel : ℕ)
    (cfg : MultiTapeMachine.Config 0 Bool Unit Empty [true]) :
    (coinMachine (Operation := Empty)).runOracleConfigFrom fuel cfg =
      ProbOracleComp.sample ((coinMachine (Operation := Empty)).runClosedConfigFrom fuel cfg) :=
  runOracleConfigFrom_empty (coinMachine (Operation := Empty)) fuel cfg

theorem coinMachine_runsWords_closed_halted
    (cfg : MultiTapeMachine.Config 0 Bool Unit Empty [true])
    (htapes : cfg.tapes = wordsCfg [true] (some ()) (fun _ => []) [false])
    {final : MultiTapeMachine.Config 0 Bool Unit Empty [true]}
    (hfinal : final ∈
      (ProbComp.eval ((coinMachine (Operation := Empty)).runClosedConfigFrom 1 cfg)).support) :
    final.tapes.state = none :=
  (coinMachine (Operation := Empty)).runsWords_closed_halted
    (runsWords_coinMachine (Operation := Empty) [true] [false]) cfg htapes final hfinal

theorem coinMachine_closed_halted
    {final : MultiTapeMachine.Config 0 Bool Unit Empty []}
    (hfinal : final ∈ (ProbComp.eval
      ((coinMachine (Operation := Empty)).runClosedConfigFrom 1
        ((coinMachine (Operation := Empty)).initialConfig []))).support) :
    final.tapes.state = none :=
  coinMachine_computesTidily.closed_halted final hfinal

theorem coinMachine_eval_runClosed_weights :
    ProbComp.eval ((coinMachine (Operation := Empty)).runClosed 1 []) [true] =
      (1 / 2 : ENNReal) ∧
    ProbComp.eval ((coinMachine (Operation := Empty)).runClosed 1 []) [false] =
      (1 / 2 : ENNReal) ∧
    ProbComp.eval ((coinMachine (Operation := Empty)).runClosed 1 []) [] = 0 := by
  rw [coinMachine_computesTidily.eval_runClosed_sample, ProbComp.eval_map]
  simp only [PMF.map_apply, ProbComp.eval_uniform, PMF.uniformOfFintype_apply]
  have htrue : (∑' a : Bool, if [true] = encBool a then
      (Fintype.card Bool : ENNReal)⁻¹ else 0) = (1 / 2 : ENNReal) := by
    simp [encBool, one_div]
  have hfalse : (∑' a : Bool, if [false] = encBool a then
      (Fintype.card Bool : ENNReal)⁻¹ else 0) = (1 / 2 : ENNReal) := by
    simp [encBool, one_div]
  have hnil : (∑' a : Bool, if [] = encBool a then
      (Fintype.card Bool : ENNReal)⁻¹ else 0) = 0 := by
    simp [encBool]
  exact ⟨htrue, hfalse, hnil⟩

end CslibFrontierTests.Machines.Turing.MultiTape.Probabilistic.ClosedRunAndBinaryDivision
