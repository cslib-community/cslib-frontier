/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Concrete
import CslibFrontier.Crypto.Protocols.MPC.SharedMul.Concrete
import CslibFrontier.Crypto.Protocols.MPC.OTMultiplication.Concrete
import Mathlib.Tactic.FinCases

/-!
# Checked Concrete Security and Attack Tests for SPDZCircuit, SharedMul, and OTMultiplication

Standalone private test module (`q = 7`, `m = 3`, plus boundary cases `m = 0` and `q = 1`)
exercising the concrete `0`-error privacy/correctness theorems, `2 / q` `MACCheck` bounds, and
exact quantitative sharpness refutations in:

* `CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Concrete`
* `CslibFrontier.Crypto.Protocols.MPC.SharedMul.Concrete`
* `CslibFrontier.Crypto.Protocols.MPC.OTMultiplication.Concrete`
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteMpcSpdzSharedOtMul

open Cslib Cslib.Circuits Cslib.Probability Cslib.ProbComp Cslib.Crypto
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.SPDZ
open scoped ENNReal NNReal

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Finite SPDZCircuit witnesses (`q = 7`, `m = 3` and `m = 0`) -/

private def mkShare3 {q : ℕ} (alpha v d v0 v1 m0 m1 : ZMod q) : AuthShare q 3 where
  delta := d
  valShares := ![v0, v1, v - v0 - v1]
  macShares := ![m0, m1, alpha * (v + d) - m0 - m1]

private theorem mkShare3_secret {q : ℕ} (alpha v d v0 v1 m0 m1 : ZMod q) :
    (mkShare3 alpha v d v0 v1 m0 m1).secret = v := by
  simp [mkShare3, AuthShare.secret, Fin.sum_univ_three]

private def mulAddMulProgram (q : ℕ) (c : ZMod q) :
    Program (arithSignature (ZMod q)) 3 5 :=
  let p0 : Program (arithSignature (ZMod q)) 3 0 := .empty
  let p1 := p0.gate ⟨.mul, ![.input 0, .input 1]⟩
  let p2 := p1.gate ⟨.const c, Fin.elim0⟩
  let p3 := p2.gate ⟨.add, ![.gate 0, .gate 1]⟩
  let p4 := p3.gate ⟨.add, ![.input 0, .input 2]⟩
  p4.gate ⟨.mul, ![.gate 2, .gate 3]⟩

private def C7 : Circuit (arithSignature (ZMod 7)) 3 1 where
  program := mulAddMulProgram 7 3
  outputs := ![.gate 4]

private def g0 : ProgramMulGate C7.program := ⟨⟨0, by decide⟩, rfl⟩

private def alpha7 : ZMod 7 := 5

private def inputs7 : Fin 3 → AuthShare 7 3 :=
  ![mkShare3 alpha7 2 1 5 4 3 1,
    mkShare3 alpha7 4 2 1 6 4 0,
    mkShare3 alpha7 1 0 3 2 5 6]

private def inputs7Alt : Fin 3 → AuthShare 7 3 :=
  ![mkShare3 alpha7 1 0 2 3 4 1,
    mkShare3 alpha7 2 0 1 0 5 6,
    mkShare3 alpha7 0 0 0 0 0 0]

private def triple7A : AuthTriple 7 3 where
  a := mkShare3 alpha7 3 0 2 6 1 4
  b := mkShare3 alpha7 5 0 4 0 2 3
  c := mkShare3 alpha7 1 0 3 5 6 2

private def triple7B : AuthTriple 7 3 where
  a := mkShare3 alpha7 2 0 1 1 5 0
  b := mkShare3 alpha7 6 0 2 3 4 1
  c := mkShare3 alpha7 5 0 4 4 3 6

private def triples7 : ProgramMulGate C7.program → AuthTriple 7 3 :=
  fun g => if g.val.val = 0 then triple7A else triple7B

private theorem triples7_secret_mul :
    ∀ g, (triples7 g).c.secret = (triples7 g).a.secret * (triples7 g).b.secret := by
  intro g
  by_cases hg : g.val.val = 0
  · simp only [triples7, hg, ↓reduceIte, triple7A, mkShare3_secret]
    decide
  · simp only [triples7, hg, ↓reduceIte, triple7B, mkShare3_secret]
    decide

private def tamperMulShifts7 : ProgramMulGate C7.program → ZMod 7 × ZMod 7 :=
  fun g => if g.val.val = 0 then (1, 0) else (0, 0)

private theorem tamperMulShifts7_ne :
    ∃ j, (evalAuthCircuitWith C7 inputs7 triples7 tamperMulShifts7 (fun _ => 0)).openedOutputs j ≠
      C7.eval (arithInterpretation (ZMod 7)) (fun i => (inputs7 i).secret) j := by
  refine ⟨0, ?_⟩
  have h1 :
      (evalAuthCircuitWith C7 inputs7 triples7 tamperMulShifts7 (fun _ => 0)).openedOutputs 0 =
        3 := by
    decide
  have h2 :
      C7.eval (arithInterpretation (ZMod 7)) (fun i => (inputs7 i).secret) 0 = 5 := by
    have hs : (fun i => (inputs7 i).secret) = ![2, 4, 1] := by
      ext i
      fin_cases i <;> simp [inputs7, mkShare3_secret]
    rw [hs]
    decide
  rw [h1, h2]
  decide

private theorem spdz7_online_privacy_and_masks :
    Game.IndistinguishableWithin (spdzOnlineRealGame C7 ({0, 2} : Finset (Fin 3)) alpha7 inputs7)
        (spdzOnlineSimGame C7 ({0, 2} : Finset (Fin 3)) inputs7)
        (fun _ (S : Set (AuthCircuitOnlineView C7 ({0, 2} : Finset (Fin 3)) → ProbComp Bool)) D =>
          D ∈ S) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (openedMasksRealGame C7 alpha7 inputs7)
        (openedMasksIdealGame C7)
        (fun _ (S : Set ((ProgramMulGate C7.program → ZMod 7 × ZMod 7) → ProbComp Bool)) D =>
          D ∈ S) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (openedMasksRealGame C7 alpha7 inputs7)
        (openedMasksRealGame C7 alpha7 inputs7Alt)
        (fun _ (S : Set ((ProgramMulGate C7.program → ZMod 7 × ZMod 7) → ProbComp Bool)) D =>
          D ∈ S) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (openedMasksRealGame (q := 7) (m := 0) C7 alpha7 default)
        (openedMasksRealGame (q := 7) (m := 0) C7 alpha7 default)
        (fun _ (S : Set ((ProgramMulGate C7.program → ZMod 7 × ZMod 7) → ProbComp Bool)) D =>
          D ∈ S) (fun _ _ => 0) :=
  ⟨indistinguishableWithin_spdzOnlineGame C7 (by decide) alpha7 inputs7 _,
   indistinguishableWithin_openedMasks C7 alpha7 inputs7 _,
   indistinguishableWithin_openedMasks_inputs C7 alpha7 alpha7 inputs7 inputs7Alt _,
   indistinguishableWithin_openedMasks_inputs C7 alpha7 alpha7 default default _⟩

private theorem spdz7_macCheck_bound :
    Game.SuccWithin (spdzMacCheckSoundGame C7 inputs7 triples7 tamperMulShifts7 (fun _ => 0))
        (fun _ (S : Set ((Fin (circuitBatchLen C7) → ZMod 7) → ZMod 7)) A => A ∈ S)
        (fun _ _ => (2 : ℝ≥0) / 7) :=
  succWithin_spdzMacCheckSoundGame C7 inputs7 triples7 tamperMulShifts7 (fun _ => 0)
    triples7_secret_mul tamperMulShifts7_ne _

private theorem spdz7_concrete_attacks :
    (¬ Game.SuccWithin (spdzMacCheckSoundGame C7 inputs7 triples7 tamperMulShifts7 (fun _ => 0))
        (fun _ (_ : Unit) A => A = zeroShiftMacAdversary (circuitBatchLen C7) 7)
        (fun _ _ => (7 : ℝ≥0)⁻¹)) ∧
      (¬ Game.IndistinguishableWithin (spdzOnlineRealGame C7 Finset.univ alpha7 inputs7)
        (spdzOnlineRealGame C7 Finset.univ alpha7 inputs7Alt)
        (fun _ (_ : Unit) D => D = fullCoalitionMaskDistinguisher C7 g0
          (C7.program.trace (arithInterpretation (ZMod 7)) (fun i => (inputs7 i).secret)
            (mulLeftWire g0)))
        (fun _ _ => (2 : ℝ≥0)⁻¹)) ∧
      (¬ Game.IndistinguishableWithin (detZeroTripleOnlineGame C7 ∅ inputs7)
        (detZeroTripleOnlineGame C7 ∅ inputs7Alt)
        (fun _ (_ : Unit) D => D = detZeroTripleDistinguisher C7 ∅ g0
          ((evalAuthCircuit C7 inputs7 (fun _ => default)).wireShares (mulLeftWire g0)).secret)
        (fun _ _ => (2 : ℝ≥0)⁻¹)) := by
  have h17le : (7 : ℝ≥0)⁻¹ ≤ 1 := by exact_mod_cast (by norm_num : (7 : ℝ)⁻¹ ≤ 1)
  have h67 : (1 - (7 : ℝ≥0)⁻¹ : ℝ≥0) = 6 / 7 := by
    rw [tsub_eq_iff_eq_add_of_le h17le]
    apply NNReal.eq
    norm_num
  have hlt7 : (7 : ℝ≥0)⁻¹ < 1 - (1 - (7 : ℝ≥0)⁻¹) ^ 2 := by
    rw [h67, lt_tsub_iff_right]
    exact_mod_cast (by norm_num : (7 : ℝ)⁻¹ + (6 / 7 : ℝ) ^ 2 < 1)
  have hlt2 : (2 : ℝ≥0)⁻¹ < 1 := by norm_num
  have hs : (fun i => (inputs7 i).secret) = ![2, 4, 1] := by
    ext i
    fin_cases i <;> simp [inputs7, mkShare3_secret]
  have hsAlt : (fun i => (inputs7Alt i).secret) = ![1, 2, 0] := by
    ext i
    fin_cases i <;> simp [inputs7Alt, mkShare3_secret]
  have htr1 :
      C7.program.trace (arithInterpretation (ZMod 7)) (fun i => (inputs7 i).secret)
          (mulLeftWire g0) = 2 := by
    rw [hs]
    decide
  have htr2 :
      C7.program.trace (arithInterpretation (ZMod 7)) (fun i => (inputs7Alt i).secret)
          (mulLeftWire g0) = 1 := by
    rw [hsAlt]
    decide
  have hfullNe :
      C7.program.trace (arithInterpretation (ZMod 7)) (fun i => (inputs7 i).secret)
          (mulLeftWire g0) ≠
        C7.program.trace (arithInterpretation (ZMod 7)) (fun i => (inputs7Alt i).secret)
          (mulLeftWire g0) := by
    rw [htr1, htr2]
    decide
  have hzero3 : ∀ _ : ProgramMulGate C7.program,
      (default : AuthTriple 7 3).c.secret =
        (default : AuthTriple 7 3).a.secret * (default : AuthTriple 7 3).b.secret := by
    intro _
    change (∑ _ : Fin 3, (0 : ZMod 7)) =
      (∑ _ : Fin 3, (0 : ZMod 7)) * (∑ _ : Fin 3, (0 : ZMod 7))
    simp
  have hdetNe :
      ((evalAuthCircuit C7 inputs7 (fun _ => default)).wireShares (mulLeftWire g0)).secret ≠
        ((evalAuthCircuit C7 inputs7Alt (fun _ => default)).wireShares
          (mulLeftWire g0)).secret := by
    rw [(evalAuthCircuit_secret C7 inputs7 _ hzero3).1 (mulLeftWire g0),
      (evalAuthCircuit_secret C7 inputs7Alt _ hzero3).1 (mulLeftWire g0)]
    exact hfullNe
  refine ⟨?_, ?_, ?_⟩
  · exact not_succWithin_spdzMacCheckSoundGame_zeroShift C7 inputs7 triples7 tamperMulShifts7
      (fun _ => 0) triples7_secret_mul tamperMulShifts7_ne (n := 0) (res := ()) rfl hlt7
  · exact not_indistinguishableWithin_spdzOnline_fullCoalition C7 g0 alpha7 inputs7 inputs7Alt
      hfullNe (n := 0) (res := ()) rfl hlt2
  · exact not_indistinguishableWithin_detZeroTriple C7 ∅ g0 inputs7 inputs7Alt hdetNe
      (n := 0) (res := ()) rfl hlt2

/-! ### 2. Finite SharedMul witnesses (`m = 3` and `m = 0`) -/

private def mulInputs3 : Fin 3 → Bool × Bool :=
  ![(true, false), (false, true), (false, true)]

private def mulInputs3Alt : Fin 3 → Bool × Bool :=
  ![(false, false), (false, true), (true, true)]

private theorem sharedMul3_privacy_and_correctness :
    Game.IndistinguishableWithin (multiPartyMulRealGame 3 ({1} : Finset (Fin 3)) mulInputs3)
        (multiPartyMulIdealGame 3 ({1} : Finset (Fin 3)) mulInputs3)
        (fun _ (S : Set _) D => D ∈ S) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (multiPartyMulRealGame 3 ({1} : Finset (Fin 3)) mulInputs3)
        (multiPartyMulRealGame 3 ({1} : Finset (Fin 3)) mulInputs3Alt)
        (fun _ (S : Set _) D => D ∈ S) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (multiPartyMulRealGame 0 ∅ Fin.elim0)
        (multiPartyMulRealGame 0 ∅ Fin.elim0)
        (fun _ (S : Set _) D => D ∈ S) (fun _ _ => 0) ∧
      Game.SuccWithin (multiPartyMulIncorrectGame 3 mulInputs3)
        (fun _ (S : Set _) A => A ∈ S) (fun _ _ => 0) :=
  ⟨indistinguishableWithin_multiPartyMul 3 ({1} : Finset (Fin 3)) mulInputs3 _,
   indistinguishableWithin_multiPartyMul_same_product 3
    (fun ⟨i, hi⟩ => by
      have hi1 : i = 1 := Finset.mem_singleton.mp hi
      subst hi1
      rfl)
    (by decide) _,
   indistinguishableWithin_multiPartyMul_same_product 0 (fun ⟨i, _⟩ => i.elim0) rfl _,
   succWithin_multiPartyMulIncorrectGame_zero 3 mulInputs3 _⟩

private theorem sharedMul3_detZero_attack :
    ¬ Game.IndistinguishableWithin (detZeroMulRealGame 3 ({1} : Finset (Fin 3)) mulInputs3)
      (detZeroMulRealGame 3 ({1} : Finset (Fin 3)) mulInputs3Alt)
      (fun _ (_ : Unit) D => D = pairTargetDistinguisher ({1} : Finset (Fin 3))
        (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) ∈ ({1} : Finset (Fin 3)))
        (MultiPartyMul.pairTarget mulInputs3 1 0))
      (fun _ _ => (2 : ℝ≥0)⁻¹) :=
  not_indistinguishableWithin_detZeroMul_pairTarget (hj := (by decide : (0 : Fin 3) < 1))
    (hi₀ := (by decide : (1 : Fin 3) ∈ ({1} : Finset (Fin 3))))
    (by decide : MultiPartyMul.pairTarget mulInputs3 1 0 ≠
      MultiPartyMul.pairTarget mulInputs3Alt 1 0)
    (n := 0) (res := ()) rfl (by norm_num)

/-! ### 3. Finite OTMultiplication witnesses (`q = 7` and `q = 1`) -/

private def otInputs7 : Fin 2 → ZMod 7 × ZMod 7 :=
  ![(2, -1), (1, 1)]

private def otInputs7Alt : Fin 2 → ZMod 7 × ZMod 7 :=
  ![(5, -1), (1, 1)]

private theorem otMul7_privacy_and_correctness :
    Game.IndistinguishableWithin (shareMulFromOTRealGame 7 ({1} : Finset (Fin 2)) otInputs7)
        (shareMulFromOTRealGame 7 ({1} : Finset (Fin 2)) otInputs7Alt)
        (fun _ (S : Set _) D => D ∈ S) (fun _ _ => 0) ∧
      Game.SuccWithin (shareMulFromOTIncorrectGame 7 otInputs7)
        (fun _ (S : Set _) A => A ∈ S) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (tripleFromOTMulRealGame 7 ({1} : Finset (Fin 2)))
        (tripleFromOTMulIdealGame 7 ({1} : Finset (Fin 2)))
        (fun _ (S : Set _) D => D ∈ S) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (tripleFromOTMulOutRealGame 7 ({1} : Finset (Fin 2)))
        (tripleFromOTMulOutUniformGame 7 ({1} : Finset (Fin 2)))
        (fun _ (S : Set _) D => D ∈ S) (fun _ _ => 0) ∧
      Game.SuccWithin (tripleFromOTMulIncorrectGame 7)
        (fun _ (S : Set _) A => A ∈ S) (fun _ _ => 0) :=
  ⟨indistinguishableWithin_shareMulFromOT_same_product 7
    (fun ⟨i, hi⟩ => by
      have hi1 : i = 1 := Finset.mem_singleton.mp hi
      subst hi1
      rfl)
    (by decide) _,
   succWithin_shareMulFromOTIncorrectGame_zero 7 otInputs7 _,
   indistinguishableWithin_tripleFromOTMul 7 {1} _,
   indistinguishableWithin_tripleFromOTMul_restrict_output 7 {1} (by decide) _,
   succWithin_tripleFromOTMulIncorrectGame_zero 7 _⟩

private theorem otMul1_boundary_privacy_and_correctness :
    Game.IndistinguishableWithin (shareMulFromOTRealGame 1 ({1} : Finset (Fin 2)) 0)
        (shareMulFromOTIdealGame 1 ({1} : Finset (Fin 2)) 0)
        (fun _ (S : Set _) D => D ∈ S) (fun _ _ => 0) ∧
      Game.SuccWithin (shareMulFromOTIncorrectGame 1 0)
        (fun _ (S : Set _) A => A ∈ S) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (tripleFromOTMulRealGame 1 ({1} : Finset (Fin 2)))
        (tripleFromOTMulIdealGame 1 ({1} : Finset (Fin 2)))
        (fun _ (S : Set _) D => D ∈ S) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (tripleFromOTMulOutRealGame 1 ({1} : Finset (Fin 2)))
        (tripleFromOTMulOutUniformGame 1 ({1} : Finset (Fin 2)))
        (fun _ (S : Set _) D => D ∈ S) (fun _ _ => 0) :=
  ⟨indistinguishableWithin_shareMulFromOT 1 {1} 0 _,
   succWithin_shareMulFromOTIncorrectGame_zero 1 0 _,
   indistinguishableWithin_tripleFromOTMul 1 {1} _,
   indistinguishableWithin_tripleFromOTMul_restrict_output 1 {1} (by decide) _⟩

private theorem otMul7_concrete_attacks :
    (¬ Game.IndistinguishableWithin (tripleFromOTMulOutRealGame 7 Finset.univ)
        (tripleFromOTMulOutUniformGame 7 Finset.univ)
        (fun _ (_ : Unit) D => D = beaverEqDistinguisher 7) (fun _ _ => (2 : ℝ≥0)⁻¹)) ∧
      (¬ Game.IndistinguishableWithin
        (shareMulZeroCoinsRealGame 7 ({1} : Finset (Fin 2)) otInputs7)
        (shareMulZeroCoinsRealGame 7 ({1} : Finset (Fin 2)) otInputs7Alt)
        (fun _ (_ : Unit) D => D = zeroCoinsOTRecvDistinguisher ({1} : Finset (Fin 2))
          (by decide : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)))
          ((otInputs7 0).1 * (otInputs7 1).2))
        (fun _ _ => (2 : ℝ≥0)⁻¹)) ∧
      (¬ Game.IndistinguishableWithin
        (tripleFromOTMulZeroCoinsRealGame 7 ({1} : Finset (Fin 2)))
        (tripleFromOTMulRealGame 7 ({1} : Finset (Fin 2)))
        (fun _ (_ : Unit) D => D = zeroTripleShareDistinguisher ({1} : Finset (Fin 2))
          (by decide : (1 : Fin 2) ∈ ({1} : Finset (Fin 2))))
        (fun _ _ => (2 : ℝ≥0)⁻¹)) := by
  have hlt1 : (2 : ℝ≥0)⁻¹ < 1 := by norm_num
  have hlt7 : (2 : ℝ≥0)⁻¹ < 1 - (7 : ℝ≥0)⁻¹ := by
    rw [lt_tsub_iff_right]
    norm_num
  have hlt73 : (2 : ℝ≥0)⁻¹ < 1 - (7 : ℝ≥0)⁻¹ ^ 3 := by
    rw [lt_tsub_iff_right]
    norm_num
  exact
    ⟨not_indistinguishableWithin_tripleFromOTMul_out_fullCoalition 7
      (n := 0) (res := ()) rfl hlt7,
     not_indistinguishableWithin_shareMulZeroCoins_properCoalition (q := 7)
      (by decide : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)))
      (by decide : (otInputs7 0).1 * (otInputs7 1).2 ≠ (otInputs7Alt 0).1 * (otInputs7Alt 1).2)
      (n := 0) (res := ()) rfl hlt1,
     not_indistinguishableWithin_tripleFromOTMulZeroCoins 7
      (by decide : (1 : Fin 2) ∈ ({1} : Finset (Fin 2))) (n := 0) (res := ()) rfl hlt73⟩

end CslibFrontierTests.Crypto.ConcreteMpcSpdzSharedOtMul
