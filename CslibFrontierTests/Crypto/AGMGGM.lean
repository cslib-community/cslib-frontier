/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Models.GGM
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.KZG
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests, Non-Vacuity Witnesses, and Attacks for `AGM` and `GGM`

Checked regression tests and non-vacuity / attack witnesses for `CslibFrontier.Crypto.Models.AGM`
and `CslibFrontier.Crypto.Models.GGM`:

1. **Concrete AGM linear representations (`ZMod 11` / `primeFields`):** valid representation and
   word-level representation, plus rejected invalid representations (wrong linear combination and
   wrong coefficient length).
2. **Concrete bilinear `(G₀, G₁)` and KZG algebraic extraction witnesses (`testPairing` at `d11`):**
   valid `IsValidBilinearRep`, concrete `bilinearPairingCheck_eq_zero_iff`, and
   `kzgCheatPoly_ne_zero_of_eval_ne` extracting a nonzero polynomial vanishing at `τ = 7`.
3. **Concrete PPT attack witnesses with `succProbability = 1`:**
   - `primeFieldsSingleRelAdversary` breaks `agmSingleRelGame` with `succProbability = 1`, refuting
     `primeFields.DiscreteLog setup`.
   - `primeFieldsMultiRelAdversary` breaks `agmMultiRelGame` at `len _ := 1` with
     `succProbability = 1`, exercising `negligible_agmMultiRelGame_of_discreteLog`.
   - `primeFieldsAGMCDHAdversary` breaks `agmCDHGame` with `succProbability = 1`, exercising
     `agmCDHToDL` and `succProbability_agmCDHGame_le_two_mul_discreteLogGame`.
   - `testPairingSRSPolyRelAdversary` breaks `agmSRSPolyRelGame` with `succProbability = 1` for
     every degree schedule with `1 ≤ deg n`, refuting `BonehBoyenSig.QSDHHard testPairing setup`.
4. **Concrete GGM DDH lower-bound and GGM-to-AGM compiler witnesses:**
   - 0-query and 1-query DDH distinguishers at `q = 101, S = Fin 128` verifying non-trivial bounds
     `18 / 101 < 1` and `63 / 101 < 1`.
   - Concrete GGM program over `ZMod 11` compiled via `compileGGMToAGM` outputting a valid AGM
     linear representation vector in its support.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AGMGGM

open Cslib Cslib.Crypto Cslib.Crypto.Models Cslib.Crypto.Models.AGM Cslib.Crypto.Models.GGM
open Cslib.Crypto.BonehBoyenSig Cslib.Crypto.GenericGroup Cslib.Crypto.Protocols.KZG
open Cslib.Probability
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.KZG
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete valid and rejected AGM linear representations -/

local instance (p : PrimeDesc) : NeZero p.val := ⟨p.property.ne_zero⟩

local instance : Fact (Nat.Prime 11) := ⟨d11.property⟩

example : IsValidAlgebraicRep (q := 11) [3, 2, 5] [(1 : ZMod 11), 4, 7] (2 : ZMod 11) := by
  refine ⟨rfl, ?_⟩
  simp only [evalLinearRep_cons, evalLinearRep_nil_left, add_zero, smul_eq_mul]
  decide

example :
    IsValidWordAlgebraicRep primeFields d11 [(1 : ZMod 11), 4, 7]
      ⟨(2 : ℕ).bits, [3, 2, 5]⟩ := by
  rw [isValidWordAlgebraicRep_iff]
  refine ⟨(2 : ZMod 11), by decide, rfl, ?_⟩
  simp only [List.map_cons, List.map_nil, evalLinearRep_cons, evalLinearRep_nil_left,
    add_zero, smul_eq_mul]
  decide

/-- Rejected AGM representation: wrong linear combination (`2 ≠ 3` in `ZMod 11`). -/
example : ¬ IsValidAlgebraicRep (q := 11) [3, 2, 5] [(1 : ZMod 11), 4, 7] (3 : ZMod 11) := by
  rintro ⟨-, h⟩
  simp only [evalLinearRep_cons, evalLinearRep_nil_left, add_zero, smul_eq_mul] at h
  exact absurd h (by decide)

/-- Rejected word-level AGM representation: wrong target element word. -/
example :
    ¬ IsValidWordAlgebraicRep primeFields d11 [(1 : ZMod 11), 4, 7]
      ⟨(3 : ℕ).bits, [3, 2, 5]⟩ := by
  intro h
  obtain ⟨z, hword, hrep⟩ := (isValidWordAlgebraicRep_iff primeFields d11 _ _).mp h
  have hz : z = (3 : ZMod 11) := primeFields.encode_injective d11 (hword.symm.trans (by decide))
  subst hz
  rcases hrep with ⟨-, heval⟩
  simp only [List.map_cons, List.map_nil, evalLinearRep_cons, evalLinearRep_nil_left,
    add_zero, smul_eq_mul] at heval
  exact absurd heval (by decide)

/-- Rejected AGM representation: wrong coefficient vector length (`2 ≠ 3`). -/
example : ¬ IsValidAlgebraicRep (q := 11) [3, 2] [(1 : ZMod 11), 4, 7] (0 : ZMod 11) := by
  rintro ⟨hlen, -⟩
  simp at hlen

/-- Rejected word-level AGM representation: wrong coefficient vector length. -/
example :
    ¬ IsValidWordAlgebraicRep primeFields d11 [(1 : ZMod 11), 4, 7]
      ⟨(0 : ℕ).bits, [3, 2]⟩ := by
  rintro ⟨hlen, -⟩
  simp at hlen

/-! ### Concrete bilinear `(G₀, G₁)` and KZG algebraic extraction witnesses -/

private theorem validBilinearRep_zmod11 :
    IsValidBilinearRep testPairing d11
      ((List.range 2).map fun i => ((7 : ZMod 11) ^ i) • testPairing.G₀.generator d11)
      ((List.range 2).map fun i => ((7 : ZMod 11) ^ i) • testPairing.G₁.generator d11)
      ⟨(4 : ZMod 11), [2, 5], (0 : ZMod 11), [1, 3]⟩ := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
  · simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, evalLinearRep_cons, evalLinearRep_nil_left, add_zero,
      testPairing, PairingGroupFamily.ofSmulGenerator, primeFields,
      PrimeOrderGroupFamily.self, smul_eq_mul, mul_one]
    decide
  · simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, evalLinearRep_cons, evalLinearRep_nil_left, add_zero,
      testPairing, PairingGroupFamily.ofSmulGenerator, primeFields,
      PrimeOrderGroupFamily.self, smul_eq_mul, mul_one]
    decide

/-- Concrete check of `bilinearPairingCheck_eq_zero_iff` over `testPairing` at `d11` (`τ = 7`):
`e(4, 0) = 0` translates to `((2 + 5X) * (1 + 3X)).eval 7 = 0`. -/
example :
    Polynomial.eval (7 : ZMod 11)
      ([BilinearAlgebraicRep.mk (P := testPairing) (d := d11)
          (4 : ZMod 11) [2, 5] (0 : ZMod 11) [1, 3]].map fun r =>
        Polynomial.ofCoeffList r.coeffs₀ * Polynomial.ofCoeffList r.coeffs₁).sum = 0 := by
  rw [← bilinearPairingCheck_eq_zero_iff testPairing d11 1 (7 : ZMod 11)
    [⟨(4 : ZMod 11), [2, 5], (0 : ZMod 11), [1, 3]⟩]
    (fun r hr => by simpa using (List.mem_singleton.mp hr) ▸ validBilinearRep_zmod11)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, testPairing,
    PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply, primeFields,
    PrimeOrderGroupFamily.self, mul_zero]

/-- Concrete KZG AGM cheating-polynomial extraction over `ZMod 11` with `τ = 7`, `z = 4`, `y = 3`,
`f(X) = 2 + 5X` (`f(4) = 0 ≠ 3`), and forged proof `h(X) = 4`: `kzgCheatPoly_ne_zero_of_eval_ne`
extracts the nonzero polynomial `Q = (2 + 5X) - 3 - 4(X - 4)` of degree `≤ 2` with `Q(7) = 0`. -/
example :
    let Q : Polynomial (ZMod 11) :=
      Polynomial.ofCoeffList [2, 5] - Polynomial.C 3 -
        Polynomial.ofCoeffList [4, 0] * (Polynomial.X - Polynomial.C 4)
    Q ≠ 0 ∧ Q.natDegree ≤ 2 ∧ Q.eval 7 = 0 := by
  have hC : IsValidAlgebraicRep [(2 : ZMod 11), 5]
      ((List.range 2).map fun i => ((7 : ZMod 11) ^ i) • testPairing.G₀.generator d11)
      (4 : ZMod 11) := validBilinearRep_zmod11.1
  have hπ : IsValidAlgebraicRep [(4 : ZMod 11), 0]
      ((List.range 2).map fun i => ((7 : ZMod 11) ^ i) • testPairing.G₀.generator d11)
      (4 : ZMod 11) := by
    refine ⟨by decide, ?_⟩
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, evalLinearRep_cons, evalLinearRep_nil_left, add_zero,
      testPairing, PairingGroupFamily.ofSmulGenerator, primeFields, smul_eq_mul, mul_one]
    decide
  have hver :
      kzgVerifySingle (KZGSRS.setup testPairing d11 1 7) (4 : ZMod 11) 4 3 (4 : ZMod 11) =
        true := by
    rw [kzgVerifySingle_eq_true_iff]
    simp only [KZGSRS.setup, testPairing, PairingGroupFamily.ofSmulGenerator,
      bilinearOfSmulGenerator_apply, primeFields, PrimeOrderGroupFamily.self, smul_eq_mul, mul_one]
    decide
  have hcheat : (Polynomial.ofCoeffList [(2 : ZMod 11), 5]).eval 4 ≠ 3 := by
    rw [Polynomial.eval_ofCoeffList]
    simp only [Polynomial.evalCoeffList_cons, Polynomial.evalCoeffList_nil]
    decide
  exact kzgCheatPoly_ne_zero_of_eval_ne testPairing d11 1 7 4 3 hC hπ hver hcheat

/-! ### Concrete PPT attack witnesses with `succProbability = 1` -/

/-- Input-reading PPT algebraic single-relation adversary on `primeFields`: reads `x` from `xWord`
and returns `[p - (x % p), 1]`, satisfying `(p - x) • 1 + 1 • x = 0` in `ZMod p`. -/
private def primeFieldsSingleRelAdversary : AGMSingleRelAdversary primeFields :=
  fun _ input =>
    let (p, xWord) := input
    let x := ofBits xWord % p.val
    pure [p.val - x, 1]

private theorem isPPT_primeFieldsSingleRelAdversary :
    primeFieldsSingleRelAdversary.IsPPT := by
  unfold AGMSingleRelAdversary.IsPPT primeFieldsSingleRelAdversary
  have hdet : ComputableInPolyTime
      (fun input : ℕ × PrimeDesc × List Bool =>
        [input.2.1.val - ofBits input.2.2 % input.2.1.val, 1])
      primeFields.encDiscreteLogInput (encList encNat) := by
    have hp : ComputableInPolyTime (fun input : ℕ × PrimeDesc × List Bool => input.2.1.val)
        primeFields.encDiscreteLogInput encNat :=
      computableInPolyTime_val.comp (by realize_ppt)
    have hx : ComputableInPolyTime (fun input : ℕ × PrimeDesc × List Bool => ofBits input.2.2)
        primeFields.encDiscreteLogInput encNat :=
      Decoder.nat.computableInPolyTime.comp (by realize_ppt)
    have hmod : ComputableInPolyTime
        (fun input : ℕ × PrimeDesc × List Bool => ofBits input.2.2 % input.2.1.val)
        primeFields.encDiscreteLogInput encNat :=
      ComputableInPolyTime.binary_mod' hx hp
    have hsub : ComputableInPolyTime
        (fun input : ℕ × PrimeDesc × List Bool => input.2.1.val - ofBits input.2.2 % input.2.1.val)
        primeFields.encDiscreteLogInput encNat :=
      ComputableInPolyTime.binary_sub' hp hmod
    realize_ppt
  exact hdet.isPPTOn

/-- `primeFieldsSingleRelAdversary` wins `agmSingleRelGame` with probability `1`. -/
private theorem succProbability_agmSingleRelGame_primeFields (setup : ℕ → PMF PrimeDesc) (n : ℕ) :
    Game.succProbability
      (agmSingleRelGame primeFields setup primeFieldsSingleRelAdversary n) = 1 := by
  have htrue : agmSingleRelGame primeFields setup primeFieldsSingleRelAdversary n true = 1 := by
    unfold agmSingleRelGame primeFieldsSingleRelAdversary
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind]
    have hinner (p : PrimeDesc) (x : ZMod p.val) :
        IsNonTrivialSingleRel primeFields p (x • primeFields.generator p)
          [p.val - ofBits (primeFields.encode p (x • primeFields.generator p)) % p.val, 1] := by
      have : Fact p.val.Prime := ⟨p.property⟩
      have hlt : x.val < p.val := x.val_lt
      refine ⟨rfl, ⟨1, by simp, by simp⟩, ?_⟩
      simp only [List.map_cons, List.map_nil, evalLinearRep_cons, evalLinearRep_nil_left,
        add_zero, primeFields, smul_eq_mul, mul_one, ofBits_bits, Nat.mod_eq_of_lt hlt,
        Nat.cast_sub hlt.le, Nat.cast_one, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub,
        one_mul, neg_add_cancel]
    have hbind : ∀ p : PrimeDesc,
        ((PMF.uniformOfFintype (ZMod (primeFields.order p))).bind fun x =>
          PMF.pure (@decide
            (IsNonTrivialSingleRel primeFields p (x • primeFields.generator p)
              [p.val - ofBits (primeFields.encode p (x • primeFields.generator p)) % p.val, 1])
            (Classical.propDecidable _))) = PMF.pure true := fun p => by
      have hfun : (fun x : ZMod (primeFields.order p) =>
          PMF.pure (@decide
            (IsNonTrivialSingleRel primeFields p (x • primeFields.generator p)
              [p.val - ofBits (primeFields.encode p (x • primeFields.generator p)) % p.val, 1])
            (Classical.propDecidable _))) = fun _ => PMF.pure true :=
        funext fun x =>
          congrArg PMF.pure (@decide_eq_true _ (Classical.propDecidable _) (hinner p x))
      rw [hfun, PMF.bind_const]
    simp_rw [hbind]
    simp [PMF.bind_const]
  simp [Game.succProbability, htrue]

/-- Non-vacuity refutation: `primeFields.DiscreteLog` is false for every setup distribution. -/
example (setup : ℕ → PMF PrimeDesc) : ¬ primeFields.DiscreteLog setup := by
  intro hDL
  have hneg := negligible_agmSingleRelGame_of_discreteLog hDL isPPT_primeFieldsSingleRelAdversary
  simp_rw [succProbability_agmSingleRelGame_primeFields setup] at hneg
  exact not_negligible_const (by norm_num : (1 : ℝ≥0) ≠ 0) hneg

/-- Input-reading PPT multi-element algebraic relation adversary on `primeFields` for length `1`:
reads the first generator word `x₀` and outputs `[p - (x₀ % p), 1]`. -/
private def primeFieldsMultiRelAdversary : AGMMultiRelAdversary primeFields :=
  fun _ input =>
    let (p, gensWord) := input
    let x₀ := ofBits (gensWord.getD 0 []) % p.val
    pure [p.val - x₀, 1]

private theorem isPPT_primeFieldsMultiRelAdversary :
    primeFieldsMultiRelAdversary.IsPPT := by
  unfold AGMMultiRelAdversary.IsPPT primeFieldsMultiRelAdversary
  have hdet : ComputableInPolyTime
      (fun input : ℕ × PrimeDesc × List (List Bool) =>
        [input.2.1.val - ofBits (input.2.2.getD 0 []) % input.2.1.val, 1])
      (encProd encUnary (encProd primeFields.encDesc (encList encBits))) (encList encNat) := by
    have hp : ComputableInPolyTime
        (fun input : ℕ × PrimeDesc × List (List Bool) => input.2.1.val)
        (encProd encUnary (encProd primeFields.encDesc (encList encBits))) encNat :=
      computableInPolyTime_val.comp (by realize_ppt)
    have hx : ComputableInPolyTime
        (fun input : ℕ × PrimeDesc × List (List Bool) => ofBits (input.2.2.getD 0 []))
        (encProd encUnary (encProd primeFields.encDesc (encList encBits))) encNat :=
      Decoder.nat.computableInPolyTime.comp (by realize_ppt)
    have hmod := ComputableInPolyTime.binary_mod' hx hp
    have hsub := ComputableInPolyTime.binary_sub' hp hmod
    realize_ppt
  exact hdet.isPPTOn

/-- `primeFieldsMultiRelAdversary` breaks `agmMultiRelGame` at `len _ := 1` with probability `1`. -/
private theorem succProbability_agmMultiRelGame_primeFields (setup : ℕ → PMF PrimeDesc) (n : ℕ) :
    Game.succProbability (agmMultiRelGame primeFields setup (fun _ => 1)
      primeFieldsMultiRelAdversary n) = 1 := by
  have htrue : agmMultiRelGame primeFields setup (fun _ => 1)
      primeFieldsMultiRelAdversary n true = 1 := by
    unfold agmMultiRelGame primeFieldsMultiRelAdversary
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind]
    have hinner (p : PrimeDesc) (gens : Fin 1 → primeFields.Carrier p) :
        IsNonTrivialMultiRel primeFields p gens
          [p.val - ofBits ((List.ofFn fun j => primeFields.encode p (gens j)).getD 0 []) % p.val,
            1] := by
      have : Fact p.val.Prime := ⟨p.property⟩
      have hlt : (gens 0).val < p.val := (gens 0).val_lt
      refine ⟨rfl, ⟨1, by simp, by simp⟩, ?_⟩
      simp only [List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero, List.map_cons, List.map_nil,
        evalLinearRep_cons, evalLinearRep_nil_left, add_zero, primeFields, ofBits_bits,
        Nat.mod_eq_of_lt hlt, Nat.cast_sub hlt.le, Nat.cast_one, ZMod.natCast_self,
        ZMod.natCast_zmod_val, zero_sub, smul_eq_mul, mul_one, one_mul, neg_add_cancel]
    have hbind (p : PrimeDesc) :
        ((ProbComp.eval (primeFields.vectorSampleGensWord n p 1)).bind fun gensWord =>
          PMF.pure (@decide
            (∃ gens : Fin 1 → primeFields.Carrier p,
              gensWord = List.ofFn (fun j => primeFields.encode p (gens j)) ∧
              IsNonTrivialMultiRel primeFields p gens
                [p.val - ofBits (gensWord.getD 0 []) % p.val, 1])
            (Classical.propDecidable _))) = PMF.pure true := by
      rw [PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun gw hgw => ?_, PMF.bind_const]
      obtain ⟨gens, rfl⟩ := primeFields.mem_support_vectorSampleGensWord n p 1 hgw
      exact congrArg PMF.pure
        (@decide_eq_true _ (Classical.propDecidable _) ⟨gens, rfl, hinner p gens⟩)
    simp_rw [hbind]
    simp [PMF.bind_const]
  simp [Game.succProbability, htrue]

/-- Combining `succProbability_agmMultiRelGame_primeFields` with
`negligible_agmMultiRelGame_of_discreteLog` refutes `primeFields.DiscreteLog setup`. -/
example (setup : ℕ → PMF PrimeDesc) : ¬ primeFields.DiscreteLog setup := by
  intro hDL
  have hneg := negligible_agmMultiRelGame_of_discreteLog hDL (len := fun _ => 1)
    (by realize_ppt) isPPT_primeFieldsMultiRelAdversary
  simp_rw [succProbability_agmMultiRelGame_primeFields setup] at hneg
  exact not_negligible_const (by norm_num : (1 : ℝ≥0) ≠ 0) hneg

/-- `agmMultiRelToDL` applied to `primeFieldsMultiRelAdversary` is uniform strict PPT. -/
example :
    IsPPTOn primeFields.encDiscreteLogInput encBits fun input =>
      agmMultiRelToDL primeFields (fun _ => 1) primeFieldsMultiRelAdversary input.1 input.2 :=
  isPPT_agmMultiRelToDL primeFields (by realize_ppt) isPPT_primeFieldsMultiRelAdversary

/-- Input-reading PPT algebraic CDH adversary on `primeFields`: reads `x, y` from `(xWord, yWord)`
and outputs `⟨((x * y) % p).bits, [0, 0, x]⟩`. -/
private def primeFieldsAGMCDHAdversary : AGMCDHAdversary primeFields :=
  fun _ input =>
    let (p, xWord, yWord) := input
    let x := ofBits xWord
    let y := ofBits yWord
    pure ⟨((x * y) % p.val).bits, [0, 0, x]⟩

private theorem isPPT_primeFieldsAGMCDHAdversary :
    primeFieldsAGMCDHAdversary.IsPPT := by
  unfold AGMCDHAdversary.IsPPT primeFieldsAGMCDHAdversary
  have hdet : ComputableInPolyTime
      (fun input : ℕ × PrimeDesc × List Bool × List Bool =>
        AlgebraicWordOutput.mk
          ((ofBits input.2.2.1 * ofBits input.2.2.2 % input.2.1.val).bits)
          [0, 0, ofBits input.2.2.1])
      primeFields.encWordCDHInput encAlgebraicWordOutput := by
    have hp : ComputableInPolyTime
        (fun input : ℕ × PrimeDesc × List Bool × List Bool => input.2.1.val)
        primeFields.encWordCDHInput encNat :=
      computableInPolyTime_val.comp (by realize_ppt)
    have hx : ComputableInPolyTime
        (fun input : ℕ × PrimeDesc × List Bool × List Bool => ofBits input.2.2.1)
        primeFields.encWordCDHInput encNat :=
      Decoder.nat.computableInPolyTime.comp (by realize_ppt)
    have hy : ComputableInPolyTime
        (fun input : ℕ × PrimeDesc × List Bool × List Bool => ofBits input.2.2.2)
        primeFields.encWordCDHInput encNat :=
      Decoder.nat.computableInPolyTime.comp (by realize_ppt)
    have hword : ComputableInPolyTime
        (fun input : ℕ × PrimeDesc × List Bool × List Bool =>
          (ofBits input.2.2.1 * ofBits input.2.2.2 % input.2.1.val).bits)
        primeFields.encWordCDHInput encBits :=
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hx hy) hp).encoding_comp
    realize_ppt
  exact hdet.isPPTOn

/-- `primeFieldsAGMCDHAdversary` wins `agmCDHGame` with probability `1`. -/
private theorem succProbability_agmCDHGame_primeFields (setup : ℕ → PMF PrimeDesc) (n : ℕ) :
    Game.succProbability (agmCDHGame primeFields setup primeFieldsAGMCDHAdversary n) = 1 := by
  have htrue : agmCDHGame primeFields setup primeFieldsAGMCDHAdversary n true = 1 := by
    unfold agmCDHGame primeFieldsAGMCDHAdversary
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind]
    let pred (p : PrimeDesc) (x y : ZMod (primeFields.order p)) : Prop :=
      let out : AlgebraicWordOutput :=
        ⟨((ofBits (primeFields.encode p (x • primeFields.generator p)) *
            ofBits (primeFields.encode p (y • primeFields.generator p))) % p.val).bits,
          [0, 0, ofBits (primeFields.encode p (x • primeFields.generator p))]⟩
      IsValidWordAlgebraicRep primeFields p
          [primeFields.generator p, x • primeFields.generator p, y • primeFields.generator p]
          out ∧
        out.elemWord = primeFields.encode p ((x * y) • primeFields.generator p)
    have hinner (p : PrimeDesc) (x y : ZMod (primeFields.order p)) : pred p x y := by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      have hword :
          ((ofBits (primeFields.encode p (x • primeFields.generator p)) *
              ofBits (primeFields.encode p (y • primeFields.generator p))) % p.val).bits =
            primeFields.encode p ((x * y) • primeFields.generator p) := by
        simp only [primeFields, smul_eq_mul, mul_one, ofBits_bits, ZMod.val_mul]
      refine ⟨?_, hword⟩
      rw [isValidWordAlgebraicRep_iff]
      refine ⟨(x * y) • primeFields.generator p, hword, rfl, ?_⟩
      simp only [List.map_cons, List.map_nil, evalLinearRep_cons, evalLinearRep_nil_left,
        add_zero, primeFields, smul_eq_mul, mul_one, ofBits_bits, Nat.cast_zero, zero_mul,
        zero_add, ZMod.natCast_zmod_val]
    have hbind (p : PrimeDesc) :
        ((PMF.uniformOfFintype (ZMod (primeFields.order p))).bind fun x =>
          (PMF.uniformOfFintype (ZMod (primeFields.order p))).bind fun y =>
            PMF.pure (@decide (pred p x y) (Classical.propDecidable _))) = PMF.pure true := by
      have h1 (x : ZMod (primeFields.order p)) :
          ((PMF.uniformOfFintype (ZMod (primeFields.order p))).bind fun y =>
            PMF.pure (@decide (pred p x y) (Classical.propDecidable _))) = PMF.pure true := by
        have h2 : (fun y : ZMod (primeFields.order p) =>
            PMF.pure (@decide (pred p x y) (Classical.propDecidable _))) = fun _ => PMF.pure true :=
          funext fun y =>
            congrArg PMF.pure (@decide_eq_true _ (Classical.propDecidable _) (hinner p x y))
        rw [h2, PMF.bind_const]
      simp_rw [h1]
      exact PMF.bind_const _ _
    change ((setup n).bind fun p =>
      (PMF.uniformOfFintype (ZMod (primeFields.order p))).bind fun x =>
        (PMF.uniformOfFintype (ZMod (primeFields.order p))).bind fun y =>
          PMF.pure (@decide (pred p x y) (Classical.propDecidable _))) true = 1
    simp_rw [hbind]
    simp [PMF.bind_const]
  simp [Game.succProbability, htrue]

/-- Concrete check of `succProbability_agmCDHGame_le_two_mul_discreteLogGame` on the attacking
adversary: the extracted DL reduction wins with probability at least `1 / 2 - 1 / 2 ^ n`. -/
example (setup : ℕ → PMF PrimeDesc) (n : ℕ) :
    (1 : ℝ≥0) ≤
      2 * Game.succProbability
        (primeFields.discreteLogGame setup (agmCDHToDL primeFields primeFieldsAGMCDHAdversary) n) +
        2 / (2 : ℝ≥0) ^ n := by
  have h := succProbability_agmCDHGame_le_two_mul_discreteLogGame primeFields setup
    primeFieldsAGMCDHAdversary n
  rwa [succProbability_agmCDHGame_primeFields] at h

/-- Input-reading PPT adaptive SRS polynomial-relation adversary on `testPairing`: reads `τ` from
entry `1` of `inp.powers` and emits `[p - (τ % p), 1]`, i.e. the linear polynomial `X - τ`. -/
private def testPairingSRSPolyRelAdversary : AGMSRSPolyRelAdversary testPairing :=
  fun _ inp =>
    let p := inp.desc
    let τ := ofBits (inp.powers.getD 1 []) % p.val
    pure [p.val - τ, 1]

private theorem isPPT_testPairingSRSPolyRelAdversary :
    testPairingSRSPolyRelAdversary.IsPPT := by
  unfold AGMSRSPolyRelAdversary.IsPPT testPairingSRSPolyRelAdversary
  have hdet : ComputableInPolyTime
      (fun input : ℕ × QSDHInput testPairing =>
        [input.2.desc.val - ofBits (input.2.powers.getD 1 []) % input.2.desc.val, 1])
      (encProd encUnary (encQSDHInput testPairing)) (encList encNat) := by
    have hp : ComputableInPolyTime
        (fun input : ℕ × QSDHInput testPairing => input.2.desc.val)
        (encProd encUnary (encQSDHInput testPairing)) encNat :=
      computableInPolyTime_val.comp (by realize_ppt)
    have htau : ComputableInPolyTime
        (fun input : ℕ × QSDHInput testPairing => ofBits (input.2.powers.getD 1 []))
        (encProd encUnary (encQSDHInput testPairing)) encNat :=
      Decoder.nat.computableInPolyTime.comp (by realize_ppt)
    have hmod : ComputableInPolyTime
        (fun input : ℕ × QSDHInput testPairing =>
          ofBits (input.2.powers.getD 1 []) % input.2.desc.val)
        (encProd encUnary (encQSDHInput testPairing)) encNat :=
      ComputableInPolyTime.binary_mod' htau hp
    have hsub : ComputableInPolyTime
        (fun input : ℕ × QSDHInput testPairing =>
          input.2.desc.val - ofBits (input.2.powers.getD 1 []) % input.2.desc.val)
        (encProd encUnary (encQSDHInput testPairing)) encNat :=
      ComputableInPolyTime.binary_sub' hp hmod
    realize_ppt
  exact hdet.isPPTOn

/-- `testPairingSRSPolyRelAdversary` wins `agmSRSPolyRelGame` with probability `1` whenever
`1 ≤ deg n`. -/
private theorem succProbability_agmSRSPolyRelGame_testPairing (deg : ℕ → ℕ)
    (setup : ℕ → PMF PrimeDesc) (n : ℕ) (hdeg : 1 ≤ deg n) :
    Game.succProbability
      (agmSRSPolyRelGame testPairing deg setup testPairingSRSPolyRelAdversary n) = 1 := by
  have htrue :
      agmSRSPolyRelGame testPairing deg setup testPairingSRSPolyRelAdversary n true = 1 := by
    unfold agmSRSPolyRelGame testPairingSRSPolyRelAdversary
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind]
    have hinner (p : PrimeDesc) (τ : ZMod p.val) :
        IsValidSRSPolyRel testPairing p (deg n) τ
          [p.val - ofBits ((testPairing.G₀.powerTable p (deg n) τ).getD 1 []) % p.val, 1] := by
      have : Fact p.val.Prime := ⟨p.property⟩
      have h1lt : 1 < (testPairing.G₀.powerTable p (deg n) τ).length := by
        rw [PrimeOrderGroupFamily.length_powerTable]
        omega
      have hget1 : (testPairing.G₀.powerTable p (deg n) τ).getD 1 [] =
          testPairing.G₀.encode p (τ ^ 1 • testPairing.G₀.generator p) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1lt, Option.getD_some,
          PrimeOrderGroupFamily.getElem_powerTable]
      have htau : ofBits ((testPairing.G₀.powerTable p (deg n) τ).getD 1 []) % p.val = τ.val := by
        rw [hget1]
        simp only [testPairing, PairingGroupFamily.ofSmulGenerator, primeFields, pow_one,
          smul_eq_mul, mul_one, ofBits_bits, Nat.mod_eq_of_lt τ.val_lt]
      rw [htau]
      refine ⟨by simp; omega, ?_, ?_⟩
      · intro h0
        have hc1 := congrArg (fun f : Polynomial (ZMod p.val) => f.coeff 1) h0
        simp only [Polynomial.coeff_ofCoeffList, Polynomial.coeff_zero, List.map_cons,
          List.map_nil, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_one] at hc1
        exact one_ne_zero hc1
      · simp only [Polynomial.eval_ofCoeffList, List.map_cons, List.map_nil,
          Polynomial.evalCoeffList_cons, Polynomial.evalCoeffList_nil, Nat.cast_one, mul_zero,
          add_zero, mul_one, Nat.cast_sub τ.val_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val,
          zero_sub, neg_add_cancel]
    have hbind : ∀ p : PrimeDesc,
        ((PMF.uniformOfFintype (ZMod (testPairing.G₀.order p))).bind fun τ =>
          PMF.pure (@decide
            (IsValidSRSPolyRel testPairing p (deg n) τ
              [p.val - ofBits ((testPairing.G₀.powerTable p (deg n) τ).getD 1 []) % p.val, 1])
            (Classical.propDecidable _))) = PMF.pure true := fun p => by
      have hfun : (fun τ : ZMod (testPairing.G₀.order p) =>
          PMF.pure (@decide
            (IsValidSRSPolyRel testPairing p (deg n) τ
              [p.val - ofBits ((testPairing.G₀.powerTable p (deg n) τ).getD 1 []) % p.val, 1])
            (Classical.propDecidable _))) = fun _ => PMF.pure true :=
        funext fun τ =>
          congrArg PMF.pure (@decide_eq_true _ (Classical.propDecidable _) (hinner p τ))
      rw [hfun, PMF.bind_const]
    simp_rw [hbind]
    simp [PMF.bind_const]
  simp [Game.succProbability, htrue]

/-- Non-vacuity refutation: `QSDHHard testPairing setup` is false for every setup distribution,
proved through `negligible_agmSRSPolyRelGame_of_qsdhHard`. -/
example (setup : ℕ → PMF PrimeDesc) : ¬ QSDHHard testPairing setup := by
  intro hQSDH
  have hneg := negligible_agmSRSPolyRelGame_of_qsdhHard hQSDH (Cslib.PolynomiallyBounded.const 1)
    isPPT_testPairingSRSPolyRelAdversary
  simp_rw [succProbability_agmSRSPolyRelGame_testPairing (fun _ => 1) setup _ le_rfl] at hneg
  exact not_negligible_const (by norm_num : (1 : ℝ≥0) ≠ 0) hneg

/-! ### Concrete GGM DDH lower-bound and GGM-to-AGM compiler witnesses -/

local instance : Nonempty (ZMod 101 ↪ Fin 128) :=
  Function.Embedding.nonempty_iff_card_le.mpr (by simp [ZMod.card])

/-- Zero-query GGM DDH distinguisher returning `decide (w = u)`. -/
private def ddhAdv0 (_g u _v w : Fin 128) : ProbOracleComp (GroupOracleSpec 101 (Fin 128)) Bool :=
  pure (decide (w = u))

/-- One-query GGM DDH distinguisher querying `u + v` and comparing against `w`. -/
private def ddhAdv1 (_g u v w : Fin 128) : ProbOracleComp (GroupOracleSpec 101 (Fin 128)) Bool := do
  let r ← ProbOracleComp.query (spec := GroupOracleSpec 101 (Fin 128)) (.op u v 1 1)
  pure (decide (r = some w))

/-- Non-vacuity check: 0-query DDH advantage over `ZMod 101` is bounded by `18 / 101 < 1`. -/
example :
    Game.advantage (ggmDdhRealGame ddhAdv0) (ggmDdhRandomGame ddhAdv0) ≤ 18 / 101 ∧
      (18 : ℝ≥0) / 101 < 1 := by
  refine ⟨?_, by norm_num⟩
  refine (advantage_ggmDdh_le_choose (T := 0) (by norm_num)
    fun _ _ _ _ => OracleComp.IsCostBounded.pure _ 0).trans_eq ?_
  norm_num [Nat.choose]

/-- Non-vacuity check: 1-query DDH advantage over `ZMod 101` is bounded by `63 / 101 < 1`. -/
example :
    Game.advantage (ggmDdhRealGame ddhAdv1) (ggmDdhRandomGame ddhAdv1) ≤ 63 / 101 ∧
      (63 : ℝ≥0) / 101 < 1 := by
  refine ⟨?_, by norm_num⟩
  have hbd : ∀ g u v w, (ddhAdv1 g u v w).IsQueryBounded 1 := fun _ _ _ _ =>
    ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono
      (by norm_num)
  refine (advantage_ggmDdh_le_choose (T := 1) (by norm_num) hbd).trans_eq ?_
  norm_num [Nat.choose]

/-- Concrete 1-query GGM program computing `2 • x + 3 • y` from received elements `(x, y)`. -/
private def ggmLinProg (x y : ZMod 11) :
    ProbOracleComp (GroupOracleSpec 11 (ZMod 11)) (ZMod 11) := do
  let r ← ProbOracleComp.query (spec := GroupOracleSpec 11 (ZMod 11)) (.op x y 2 3)
  pure (r.getD 0)

/-- Concrete GGM-to-AGM compiler witness: compiling `ggmLinProg 4 7` over basis `[1, 4, 7]` in
`ZMod 11` places `(7, some [0, 2, 3])` in the support (`2 * 4 + 3 * 7 = 29 ≡ 7 (mod 11)`), and
`isValidAlgebraicRep_of_mem_support_compileGGMToAGM` certifies `[0, 2, 3]`. -/
example :
    ((7 : ZMod 11), some [(0 : ZMod 11), 2, 3]) ∈
      (compileGGMToAGM (q := 11) (1 : ZMod 11) [4, 7] (ggmLinProg 4 7)).support ∧
    IsValidAlgebraicRep (q := 11) [0, 2, 3] [(1 : ZMod 11), 4, 7] (7 : ZMod 11) := by
  have hmem : ((7 : ZMod 11), some [(0 : ZMod 11), 2, 3]) ∈
      (compileGGMToAGM (q := 11) (1 : ZMod 11) [4, 7] (ggmLinProg 4 7)).support := by
    unfold compileGGMToAGM ggmLinProg
    rw [PMF.mem_support_map_iff]
    refine ⟨((7 : ZMod 11),
      ((7 : ZMod 11), [(0 : ZMod 11), 2, 3]) :: initRepTable (q := 11) [(1 : ZMod 11), 4, 7]),
      ?_, ?_⟩
    · simp only [ProbOracleComp.query, OracleComp.run_interpret_bind,
        OracleComp.run_interpret_query, OracleComp.run_interpret_pure, OracleComp.sumHandler,
        agmTrackStep, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
        PMF.mem_support_pure_iff]
      decide
    · decide
  exact ⟨hmem, isValidAlgebraicRep_of_mem_support_compileGGMToAGM 1 [4, 7] (ggmLinProg 4 7) hmem⟩

end CslibFrontierTests.Crypto.AGMGGM
