/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.SharedMul.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.OTMultiplication.Concrete
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases

/-!
# Checked Concrete Security and Attack Tests for SPDZCircuit, SharedMul, and OTMultiplication

Finite concrete witnesses (`ZMod 7`, `m = 3` parties, `q = 7`) exercising all concrete `0`-error
privacy/correctness theorems, `1 / q` and `2 / q` `MACCheck` bounds, and exact quantitative
sharpness refutations in:

* `CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Concrete`
* `CslibFrontier.Crypto.Protocols.MPC.SharedMul.Concrete`
* `CslibFrontier.Crypto.Protocols.MPC.OTMultiplication.Concrete`
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteMpcSpdzSharedOtMul

open Cslib.Circuits Cslib.Probability Cslib.ProbComp Cslib.Crypto
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.SPDZ
open scoped ENNReal NNReal

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Finite SPDZCircuit witnesses (`q = 7`, `m = 3`) -/

/-- Build a 3-party authenticated share over `ZMod q` with secret `v` and modifier `d`. -/
@[expose] def mkShare3 {q : ℕ} (alpha v d v0 v1 m0 m1 : ZMod q) : AuthShare q 3 where
  delta := d
  valShares := ![v0, v1, v - v0 - v1]
  macShares := ![m0, m1, alpha * (v + d) - m0 - m1]

private theorem mkShare3_secret {q : ℕ} (alpha v d v0 v1 m0 m1 : ZMod q) :
    (mkShare3 alpha v d v0 v1 m0 m1).secret = v := by
  simp [mkShare3, AuthShare.secret, Fin.sum_univ_three]

/-- Depth-2 arithmetic program `(x * y + c) * (x + z)` with two multiplication gates. -/
@[expose] def mulAddMulProgram (q : ℕ) (c : ZMod q) :
    Program (arithSignature (ZMod q)) 3 5 :=
  let p0 : Program (arithSignature (ZMod q)) 3 0 := .empty
  let p1 := p0.gate ⟨.mul, ![.input 0, .input 1]⟩
  let p2 := p1.gate ⟨.const c, Fin.elim0⟩
  let p3 := p2.gate ⟨.add, ![.gate 0, .gate 1]⟩
  let p4 := p3.gate ⟨.add, ![.input 0, .input 2]⟩
  p4.gate ⟨.mul, ![.gate 2, .gate 3]⟩

/-- Depth-2 test circuit `(x * y + 3) * (x + z)` over `ZMod 7`. -/
@[expose] def C7 : Circuit (arithSignature (ZMod 7)) 3 1 where
  program := mulAddMulProgram 7 3
  outputs := ![.gate 4]

/-- First multiplication gate of `C7`. -/
@[expose] def g0 : ProgramMulGate C7.program := ⟨⟨0, by decide⟩, rfl⟩

/-- Concrete global MAC key for `ZMod 7` tests. -/
@[expose] def alpha7 : ZMod 7 := 5

/-- Primary 3-party authenticated inputs `(2, 4, 1)` over `ZMod 7` (`C7 = 5`). -/
@[expose] def inputs7 : Fin 3 → AuthShare 7 3 :=
  ![mkShare3 alpha7 2 1 5 4 3 1,
    mkShare3 alpha7 4 2 1 6 4 0,
    mkShare3 alpha7 1 0 3 2 5 6]

/-- Alternative 3-party inputs `(1, 2, 0)` over `ZMod 7` yielding identical output `C7 = 5`. -/
@[expose] def inputs7Alt : Fin 3 → AuthShare 7 3 :=
  ![mkShare3 alpha7 1 0 2 3 4 1,
    mkShare3 alpha7 2 0 1 0 5 6,
    mkShare3 alpha7 0 0 0 0 0 0]

/-- Beaver triple `(3, 5, 1)` over `ZMod 7` for gate 0. -/
@[expose] def triple7A : AuthTriple 7 3 where
  a := mkShare3 alpha7 3 0 2 6 1 4
  b := mkShare3 alpha7 5 0 4 0 2 3
  c := mkShare3 alpha7 1 0 3 5 6 2

/-- Beaver triple `(2, 6, 5)` over `ZMod 7` for gate 1. -/
@[expose] def triple7B : AuthTriple 7 3 where
  a := mkShare3 alpha7 2 0 1 1 5 0
  b := mkShare3 alpha7 6 0 2 3 4 1
  c := mkShare3 alpha7 5 0 4 4 3 6

/-- Gate-indexed triple assignment for `C7`. -/
@[expose] def triples7 : ProgramMulGate C7.program → AuthTriple 7 3 :=
  fun g => if g.val.val = 0 then triple7A else triple7B

private theorem triples7_secret_mul :
    ∀ g, (triples7 g).c.secret = (triples7 g).a.secret * (triples7 g).b.secret := by
  intro g
  by_cases hg : g.val.val = 0
  · simp only [triples7, hg, ↓reduceIte, triple7A, mkShare3_secret]
    decide
  · simp only [triples7, hg, ↓reduceIte, triple7B, mkShare3_secret]
    decide

/-- Additive shift `(1, 0)` on the first multiplication gate's opened masks. -/
@[expose] def tamperMulShifts7 : ProgramMulGate C7.program → ZMod 7 × ZMod 7 :=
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

/-- Concrete `0`-error online simulation and mask-uniformity properties on `C7`. -/
theorem spdz7_online_privacy_and_masks :
    Game.IndistinguishableWithin (spdzOnlineRealGame C7 ({0, 2} : Finset (Fin 3)) alpha7 inputs7)
        (spdzOnlineSimGame C7 ({0, 2} : Finset (Fin 3)) inputs7)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (openedMasksRealGame C7 alpha7 inputs7)
        (openedMasksIdealGame C7) (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (openedMasksRealGame C7 alpha7 inputs7)
        (openedMasksRealGame C7 alpha7 inputs7Alt) (fun _ (_ : Unit) _ => True)
        (fun _ _ => 0) :=
  ⟨indistinguishableWithin_spdzOnlineGame C7 (by decide) alpha7 inputs7 _,
   indistinguishableWithin_openedMasks C7 alpha7 inputs7 _,
   indistinguishableWithin_openedMasks_inputs C7 alpha7 alpha7 inputs7 inputs7Alt _⟩

/-- Concrete `1 / 7` and `2 / 7` `MACCheck` soundness bounds on tampered `C7`. -/
theorem spdz7_macCheck_bounds :
    Game.SuccWithin (spdzLinearCombZeroGame C7 inputs7 triples7 tamperMulShifts7 (fun _ => 0))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (7 : ℝ≥0)⁻¹) ∧
      Game.SuccWithin (spdzMacKeyGuessGame 7 (1 : ZMod 7))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (7 : ℝ≥0)⁻¹) ∧
      Game.SuccWithin (spdzMacCheckSoundGame C7 inputs7 triples7 tamperMulShifts7 (fun _ => 0))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0) / 7) ∧
      Game.SuccWithin (spdzMacCheckAdvGame 7 (circuitBatchLen C7) (pure ()))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0) / 7) :=
  ⟨succWithin_spdzLinearCombZeroGame C7 inputs7 triples7 tamperMulShifts7 (fun _ => 0)
    triples7_secret_mul tamperMulShifts7_ne _,
   succWithin_spdzMacKeyGuessGame (by decide : (1 : ZMod 7) ≠ 0) _,
   succWithin_spdzMacCheckSoundGame C7 inputs7 triples7 tamperMulShifts7 (fun _ => 0)
    triples7_secret_mul tamperMulShifts7_ne _,
   succWithin_spdzMacCheckAdvGame 7 (circuitBatchLen C7) (pure ()) _⟩

/-- Concrete `MACCheck` forgery (`zeroShiftMacAdversary`, known key), triple reuse, full-coalition
mask recovery, and deterministic zero-triple refutations on `C7`. -/
theorem spdz7_concrete_attacks :
    (¬ Game.SuccWithin (spdzMacCheckSoundGame C7 inputs7 triples7 tamperMulShifts7 (fun _ => 0))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (7 : ℝ≥0)⁻¹)) ∧
      (¬ Game.SuccWithin
        (spdzKnownKeyMacForgeGame C7 inputs7 triples7 tamperMulShifts7 (fun _ => 0))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹)) ∧
      (¬ Game.IndistinguishableWithin (spdzReuseTripleGame 7 3 alpha7 (1, 2) (1, 5))
        (spdzReuseTripleGame 7 3 alpha7 (1, 2) (4, 5))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹)) ∧
      (¬ Game.IndistinguishableWithin (spdzFullCoalitionOnlineGame C7 alpha7 inputs7)
        (spdzFullCoalitionOnlineGame C7 alpha7 inputs7Alt)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹)) ∧
      (¬ Game.IndistinguishableWithin (detZeroTripleOnlineGame C7 ∅ inputs7)
        (detZeroTripleOnlineGame C7 ∅ inputs7Alt)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹)) := by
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact not_succWithin_spdzMacCheckSoundGame_zeroShift C7 inputs7 triples7 tamperMulShifts7
      (fun _ => 0) triples7_secret_mul tamperMulShifts7_ne (n := 0) (res := ()) trivial hlt7
  · exact not_succWithin_spdzKnownKeyMacForgeGame C7 inputs7 triples7 tamperMulShifts7
      (fun _ => 0) (n := 0) (res := ()) trivial hlt2
  · exact not_indistinguishableWithin_spdzReuseTripleGame (p₁ := (1, 2)) (q₁ := (1, 5))
      (p₂ := (1, 2)) (q₂ := (4, 5)) alpha7 rfl (by decide) (n := 0) (res := ()) trivial hlt2
  · exact not_indistinguishableWithin_spdzOnline_fullCoalition C7 g0 alpha7 inputs7 inputs7Alt
      hfullNe (n := 0) (res := ()) trivial hlt2
  · exact not_indistinguishableWithin_detZeroTriple C7 ∅ g0 inputs7 inputs7Alt hdetNe
      (n := 0) (res := ()) trivial hlt2

/-! ### 2. Finite SharedMul witnesses (`m = 3`) -/

/-- Primary 3-party Boolean shared-multiplication inputs (`product = false`). -/
@[expose] def mulInputs3 : Fin 3 → Bool × Bool :=
  ![(true, false), (false, true), (false, true)]

/-- Alternative 3-party Boolean shared-multiplication inputs agreeing on `{1}` and `product`. -/
@[expose] def mulInputs3Alt : Fin 3 → Bool × Bool :=
  ![(false, false), (false, true), (true, true)]

/-- Concrete `0`-error privacy, equal-product hiding, and product-sum correctness on `m = 3`. -/
theorem sharedMul3_privacy_and_correctness :
    Game.IndistinguishableWithin (multiPartyMulRealGame 3 ({1} : Finset (Fin 3)) mulInputs3)
        (multiPartyMulIdealGame 3 ({1} : Finset (Fin 3)) mulInputs3)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (multiPartyMulRealGame 3 ({1} : Finset (Fin 3)) mulInputs3)
        (multiPartyMulRealGame 3 ({1} : Finset (Fin 3)) mulInputs3Alt)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin (multiPartyMulIncorrectGame 3 mulInputs3)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  ⟨indistinguishableWithin_multiPartyMul_of_proper 3 (by decide) mulInputs3 _,
   indistinguishableWithin_multiPartyMul_same_product 3
    (fun ⟨i, hi⟩ => by
      have hi1 : i = 1 := Finset.mem_singleton.mp hi
      subst hi1
      rfl)
    (by decide) _,
   succWithin_multiPartyMulIncorrectGame_zero 3 mulInputs3 _⟩

/-- Full-coalition input recovery and deterministic zero-coin proper-coalition break (`m = 3`). -/
theorem sharedMul3_concrete_attacks :
    (¬ Game.IndistinguishableWithin (multiPartyMulRealGame 3 Finset.univ mulInputs3)
        (multiPartyMulRealGame 3 Finset.univ mulInputs3Alt)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹)) ∧
      (¬ Game.IndistinguishableWithin (detZeroMulRealGame 3 ({1} : Finset (Fin 3)) mulInputs3)
        (detZeroMulRealGame 3 ({1} : Finset (Fin 3)) mulInputs3Alt)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹)) := by
  have hlt2 : (2 : ℝ≥0)⁻¹ < 1 := by norm_num
  exact
    ⟨not_indistinguishableWithin_multiPartyMul_fullCoalition 3 (0 : Fin 3)
      (by decide : mulInputs3 0 ≠ mulInputs3Alt 0) (n := 0) (res := ()) trivial hlt2,
     not_indistinguishableWithin_detZeroMul_pairTarget (hj := (by decide : (0 : Fin 3) < 1))
      (hi₀ := (by decide : (1 : Fin 3) ∈ ({1} : Finset (Fin 3))))
      (by decide : MultiPartyMul.pairTarget mulInputs3 1 0 ≠
        MultiPartyMul.pairTarget mulInputs3Alt 1 0)
      (n := 0) (res := ()) trivial hlt2⟩

/-! ### 3. Finite OTMultiplication witnesses (`q = 7`) -/

/-- Primary 2-party OT-multiplication inputs over `ZMod 7` (`product = 0`). -/
@[expose] def otInputs7 : Fin 2 → ZMod 7 × ZMod 7 :=
  ![(2, -1), (1, 1)]

/-- Alternative 2-party OT-multiplication inputs agreeing on `{1}` and `product = 0`. -/
@[expose] def otInputs7Alt : Fin 2 → ZMod 7 × ZMod 7 :=
  ![(5, -1), (1, 1)]

/-- Concrete `0`-error OT multiplication and Beaver triple privacy, uniformity, and correctness on
`q = 7`. -/
theorem otMul7_privacy_and_correctness :
    Game.IndistinguishableWithin (shareMulFromOTRealGame 7 ({1} : Finset (Fin 2)) otInputs7)
        (shareMulFromOTRealGame 7 ({1} : Finset (Fin 2)) otInputs7Alt)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin (shareMulFromOTIncorrectGame 7 otInputs7)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (tripleFromOTMulRealGame 7 ({1} : Finset (Fin 2)))
        (tripleFromOTMulIdealGame 7 ({1} : Finset (Fin 2)))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (tripleFromOTMulOutRealGame 7 ({1} : Finset (Fin 2)))
        (tripleFromOTMulOutUniformGame 7 ({1} : Finset (Fin 2)))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin (tripleFromOTMulIncorrectGame 7)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  ⟨indistinguishableWithin_shareMulFromOT_same_product 7 (by decide)
    (fun ⟨i, hi⟩ => by
      have hi1 : i = 1 := Finset.mem_singleton.mp hi
      subst hi1
      rfl)
    (by decide) _,
   succWithin_shareMulFromOTIncorrectGame_zero 7 (by decide) otInputs7 _,
   indistinguishableWithin_tripleFromOTMul 7 (by decide) {1} _,
   indistinguishableWithin_tripleFromOTMul_restrict_output 7 (by decide) {1} (by decide) _,
   succWithin_tripleFromOTMulIncorrectGame_zero 7 _⟩

/-- Both-corrupted and deterministic zero-coin refutations for `shareMulFromOT` and
`tripleFromOTMul` on `q = 7`. -/
theorem otMul7_concrete_attacks :
    (¬ Game.IndistinguishableWithin (shareMulFromOTRealGame 7 Finset.univ otInputs7)
        (shareMulFromOTRealGame 7 Finset.univ otInputs7Alt)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹)) ∧
      (¬ Game.IndistinguishableWithin (tripleFromOTMulOutRealGame 7 Finset.univ)
        (tripleFromOTMulOutUniformGame 7 Finset.univ)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹)) ∧
      (¬ Game.IndistinguishableWithin
        (shareMulZeroCoinsRealGame 7 ({1} : Finset (Fin 2)) otInputs7)
        (shareMulZeroCoinsRealGame 7 ({1} : Finset (Fin 2)) otInputs7Alt)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹)) ∧
      (¬ Game.IndistinguishableWithin
        (tripleFromOTMulZeroCoinsRealGame 7 ({1} : Finset (Fin 2)))
        (tripleFromOTMulRealGame 7 ({1} : Finset (Fin 2)))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹)) := by
  have hlt1 : (2 : ℝ≥0)⁻¹ < 1 := by norm_num
  have hlt7 : (2 : ℝ≥0)⁻¹ < 1 - (7 : ℝ≥0)⁻¹ := by
    rw [lt_tsub_iff_right]
    norm_num
  have hlt73 : (2 : ℝ≥0)⁻¹ < 1 - (7 : ℝ≥0)⁻¹ ^ 3 := by
    rw [lt_tsub_iff_right]
    norm_num
  exact
    ⟨not_indistinguishableWithin_shareMulFromOT_fullCoalition 0
      (by decide : otInputs7 0 ≠ otInputs7Alt 0) (n := 0) (res := ()) trivial hlt1,
     not_indistinguishableWithin_tripleFromOTMul_out_fullCoalition 7
      (n := 0) (res := ()) trivial hlt7,
     not_indistinguishableWithin_shareMulZeroCoins_properCoalition (q := 7)
      (by decide : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)))
      (by decide : (otInputs7 0).1 * (otInputs7 1).2 ≠ (otInputs7Alt 0).1 * (otInputs7Alt 1).2)
      (n := 0) (res := ()) trivial hlt1,
     not_indistinguishableWithin_tripleFromOTMulZeroCoins 7 (by decide)
      (by decide : ({1} : Finset (Fin 2)) ≠ Finset.univ)
      (by decide : (1 : Fin 2) ∈ ({1} : Finset (Fin 2))) (n := 0) (res := ()) trivial hlt73⟩

end CslibFrontierTests.Crypto.ConcreteMpcSpdzSharedOtMul
