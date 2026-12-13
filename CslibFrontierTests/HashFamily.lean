/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.HashFamily.Memory
import CslibFrontier.Probability.BitString.LinearHash
import CslibFrontier.Probability.BitString.SubsetSum
import CslibFrontier.Probability.HashFamily.MultiplyShift
import CslibFrontier.Probability.HashFamily.Polynomial
import CslibFrontier.Probability.HashFamily.Transport
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PairwiseIndependentHash.Affine
import CslibFrontier.Probability.PairwiseIndependentHash.Universal
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for universal and Δ-universal hash families

The affine family over `ZMod 3` is universal and Δ-universal through pairwise independence; Boolean
matrices and subset sums are Δ-universal; a constant family is not universal for any bound below
`1`; and the bounds are exact for a two-element family. Carter–Wegman polynomial evaluation is
evaluated over `ZMod 5`, and multiply-shift on `4`-bit words, where its collision bound is attained.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.HashFamily

open Cslib Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The affine maps `ZMod 3 → ZMod 3` are `1 / 3`-universal, two-universal, and
`1 / 3`-Δ-universal; Boolean `2 × 3` matrices are `1 / 4`-XOR-universal and `1 / 4`-universal;
and subset sums with weights in `ZMod 5` are `1 / 5`-Δ-universal on binary words of length `2`. -/
example :
    IsUniversalHash
      (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (ZMod 3) × (Fin 1 → ZMod 3))) affineHash
      (Fintype.card (Fin 1 → ZMod 3) : ℝ≥0∞)⁻¹ ∧
    IsTwoUniversal
      (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (ZMod 3) × (Fin 1 → ZMod 3))) affineHash ∧
    IsDeltaUniversalHash
      (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (ZMod 3) × (Fin 1 → ZMod 3)))
      affineHash (Fintype.card (Fin 1 → ZMod 3) : ℝ≥0∞)⁻¹ ∧
    IsDeltaUniversalHash (PMF.uniformOfFintype (Fin 2 → BitString 3))
      BitString.LinearHash.hash (4 : ℝ≥0∞)⁻¹ ∧
    IsUniversalHash (PMF.uniformOfFintype (Fin 2 → BitString 3)) BitString.LinearHash.hash
      (4 : ℝ≥0∞)⁻¹ ∧
    IsDeltaUniversalHash (PMF.uniformOfFintype (Fin 2 → ZMod 5))
      (BitString.SubsetSum.hash (ι := Fin 2)) (5 : ℝ≥0∞)⁻¹ := by
  refine ⟨isPairwiseIndependentHash_affineHash.isUniversalHash,
    isPairwiseIndependentHash_affineHash.isTwoUniversal,
    isPairwiseIndependentHash_affineHash.isDeltaUniversalHash,
    ?_, ?_, ?_⟩
  · simpa using BitString.LinearHash.isDeltaUniversalHash 3 2
  · simpa using (BitString.LinearHash.isDeltaUniversalHash 3 2).isUniversalHash
  · simpa using BitString.SubsetSum.isDeltaUniversalHash (ι := Fin 2) (G := ZMod 5)

/-- A constant family always collides, so it is not universal for any bound below `1`;
selecting one of two input bits with a uniform key collides on `(0, 0)` and `(1, 0)` with
probability `1 / 2` and is `1 / 2`-universal. -/
example :
    ¬IsUniversalHash (PMF.uniformOfFintype Bool) (fun _ (_ : Bool) => (0 : ZMod 2)) (1 / 2) ∧
    (PMF.uniformOfFintype Bool).toOuterMeasure
      {key | (if key then (false, false).1 else (false, false).2) =
        (if key then (true, false).1 else (true, false).2)} = 2⁻¹ ∧
    IsUniversalHash (PMF.uniformOfFintype Bool)
      (fun key (input : Bool × Bool) => if key then input.1 else input.2)
      (Fintype.card Bool : ℝ≥0∞)⁻¹ := by
  refine ⟨fun h => ?_, ?_, isTwoUniversal_iff_sum_ite_le.mpr <| ?_⟩
  · have h := h false true (by decide)
    rw [PMF.toOuterMeasure_uniformOfFintype] at h
    have h' := ENNReal.toReal_mono (by norm_num) h
    norm_num at h'
  · rw [PMF.toOuterMeasure_uniformOfFintype]
    simp [Finset.filter_insert, Finset.filter_singleton]
  · rintro ⟨a, b⟩ ⟨c, d⟩ hne
    cases a <;> cases b <;> cases c <;> cases d <;>
      norm_num [Fintype.sum_bool, PMF.uniformOfFintype_apply] at *

/-! ### Carter–Wegman polynomial evaluation over `ZMod 5` -/

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- `Hpoly` of `(1, 2)` at key `3` is `4`, `Hxpoly` is `2`, and `()` and `(0)` collide at key `1`
but not at key `2`. -/
example :
    -- At key 3, Hpoly is 3² + 3 + 2 = 14 = 4 modulo 5; Hxpoly is 3 · 4 = 2.
    polyHash (3 : ZMod 5) [1, 2] = 4 ∧
    xpolyHash (3 : ZMod 5) [1, 2] = 2 ∧
    -- The key power separates [] and [0] at key 2; at key 1, 1 = 1 + 0.
    polyHash (1 : ZMod 5) [] = polyHash 1 [0] ∧
    polyHash (2 : ZMod 5) [] ≠ polyHash 2 [0] := by decide

/-- Messages of length at most `2` collide with probability at most `2 / 5` under `polyHash`,
and `xpolyHash` is `3 / 5`-Δ-universal. -/
example :
    IsUniversalHash (PMF.uniformOfFintype (ZMod 5))
      (fun k (m : {m : List (ZMod 5) // m.length ≤ 2}) => polyHash k m) (2 / 5) ∧
    IsDeltaUniversalHash (PMF.uniformOfFintype (ZMod 5))
      (fun k (m : {m : List (ZMod 5) // m.length ≤ 2}) => xpolyHash k m) (3 / 5) := by
  refine ⟨by simpa using isUniversalHash_polyHash (F := ZMod 5) 2, ?_⟩
  have h := isDeltaUniversalHash_xpolyHash (F := ZMod 5) 2
  norm_num at h
  exact h

/-- The polynomial difference bound is preserved when residues modulo 5 are read modulo 9. -/
example :
    IsDeltaUniversalHash (PMF.uniformOfFintype (ZMod 5))
      (fun k (m : {m : List (ZMod 5) // m.length ≤ 2}) => (ZMod.cast (xpolyHash k m.val) : ZMod 9))
      (3 / 5) := by
  have h := (isDeltaUniversalHash_xpolyHash (F := ZMod 5) 2).zmod_cast (N := 9) (by decide)
  norm_num at h
  exact h

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Reducing `Hxpoly` digests modulo 11 to residues modulo 9 gives a bound below one. -/
example :
    IsDeltaUniversalHash (PMF.uniformOfFintype (ZMod 11))
      (fun k (m : {m : List (ZMod 11) // m.length ≤ 1}) => (ZMod.cast (xpolyHash k m.val) : ZMod 9))
      (8 / 9) := by
  have h := (isDeltaUniversalHash_xpolyHash (F := ZMod 11) 1).zmod_cast_div (N := 9) (by decide)
  norm_num at h
  exact h

/-! ### Multiply-shift on `4`-bit words -/

/-- Multiply-shift evaluations and collision counts on `4`-bit words: half of the eight
multipliers make `3` and `1` collide in the top two bits, matching `2 ^ (4 - 2) = 4`. -/
example :
    -- Multiplier 2 · 3 + 1 = 7 gives products 21 ≡ 5 (mod 16) and 7, both with top bits 01.
    multiplyShift 4 2 3 3 = 1 ∧ multiplyShift 4 2 3 1 = 1 ∧
    -- Multiplier 3 gives products 9 and 3, which differ in the top two bits.
    multiplyShift 4 2 1 3 = 2 ∧ multiplyShift 4 2 1 1 = 0 ∧
    (Finset.univ.filter fun b => multiplyShift 4 2 b 3 = multiplyShift 4 2 b 1).card = 4 ∧
    (Finset.univ.filter fun b => multiplyShift 4 2 b 3 = multiplyShift 4 2 b 1).card ≤
      2 ^ (4 - 2) ∧
    IsUniversalHash (PMF.uniformOfFintype (Fin (2 ^ (4 - 1)))) (multiplyShift 4 2)
      (2 / 2 ^ 2) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    card_filter_multiplyShift_eq_le (by norm_num) (by norm_num) (by decide),
    isUniversalHash_multiplyShift (by norm_num) (by norm_num)⟩

end CslibFrontierTests.HashFamily

/-!
# Polynomial hash clients

These ordinary-module clients exercise the public coefficient-order bridges, a nonvacuous
restricted seed-space bound, the empty vector, both full-field bounds, and the power-of-two
modulus counterexample.
-/


namespace CslibFrontierTests.HashFamilyPolynomial

open Cslib Cslib.Probability
open scoped ENNReal

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def finThreeToZModFive : Fin 3 ↪ ZMod 5 := Fin.castLEEmb (by decide : 3 ≤ 5)

private def restrictedX : Fin 2 → ZMod 5 := ![1, 0]

private def restrictedY : Fin 2 → ZMod 5 := ![0, 0]

/-- The two distinct messages collide at exactly the embedded point zero. -/
example :
    restrictedX ≠ restrictedY ∧
    (Finset.univ.filter fun s : Fin 3 =>
      coeffPolyHash (finThreeToZModFive s) restrictedX =
        coeffPolyHash (finThreeToZModFive s) restrictedY).card = 1 := by
  decide

/-- Source-order Horner evaluation agrees with both existing polynomial-evaluation APIs. -/
example :
    coeffPolyHash (3 : ZMod 5) restrictedX =
        polynomialHash (restrictedX ∘ Fin.rev) 3 ∧
      polyHash (3 : ZMod 5) (List.ofFn restrictedX) =
        3 ^ 2 + coeffPolyHash 3 restrictedX :=
  ⟨coeffPolyHash_eq_polynomialHash_rev 3 restrictedX, polyHash_ofFn_eq 3 restrictedX⟩

/-- The three-point embedding gives the nontrivial theorem bound `1 / 3 < 1`. -/
example :
    IsUniversalHash (PMF.uniformOfFintype (Fin 3))
        (fun s (x : Fin 2 → ZMod 5) => coeffPolyHash (finThreeToZModFive s) x) (1 / 3) ∧
      (1 / 3 : ℝ≥0∞) < 1 := by
  constructor
  · simpa using isUniversalHash_coeffPolyHash_of_embedding finThreeToZModFive 2
  · rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
    norm_num

/-- The empty coefficient vector evaluates to zero. -/
example (k : ZMod 5) (x : Fin 0 → ZMod 5) : coeffPolyHash k x = 0 := by
  simp [coeffPolyHash]

/-- Allowing the zero-block and one-block messages defeats universality. -/
example : ¬ IsUniversalHash (PMF.uniformOfFintype (ZMod 5))
    (fun k (m : {m : List (ZMod 5) // m.length ≤ 1}) =>
      coeffPolyHash k (fun i : Fin m.val.length => m.val[i])) (1 / 5) :=
  not_isUniversalHash_coeffPolyHash_variableLength _ le_rfl (by norm_num)

/-- Sampling the point from all of `ZMod 5` gives the full-field specialization. -/
example :
    IsUniversalHash (PMF.uniformOfFintype (ZMod 5))
      (fun k (x : Fin 2 → ZMod 5) => coeffPolyHash k x)
      (1 / Fintype.card (ZMod 5)) := by
  simpa using isUniversalHash_coeffPolyHash (F := ZMod 5) 2

/-- The one-block family is `1 / 5`-universal, while a fixed difference occurs at every key. -/
example :
    IsUniversalHash (PMF.uniformOfFintype (ZMod 5))
      (fun k (m : {m : List (ZMod 5) // m.length ≤ 1}) => polyHash k m) (1 / 5) ∧
    ¬ IsDeltaUniversalHash (PMF.uniformOfFintype (ZMod 5))
      (fun k (m : {m : List (ZMod 5) // m.length ≤ 1}) => polyHash k m) (1 / 5) := by
  exact ⟨by simpa using isUniversalHash_polyHash (F := ZMod 5) 1,
    not_isDeltaUniversalHash_polyHash _ le_rfl (by norm_num)⟩

/-- A one-coefficient hash never collides. After multiplication by the key, each
specified difference has probability at most one over the field size. -/
example :
    IsUniversalHash (PMF.uniformOfFintype (ZMod 5))
        (fun k (x : Fin 1 → ZMod 5) => coeffPolyHash k x) 0 ∧
    IsDeltaUniversalHash (PMF.uniformOfFintype (ZMod 5))
        (fun k (x : Fin 1 → ZMod 5) => k * coeffPolyHash k x)
          (1 / Fintype.card (ZMod 5)) := by
  exact ⟨by simpa using isUniversalHash_coeffPolyHash (F := ZMod 5) 1,
    by simpa using isDeltaUniversalHash_mul_coeffPolyHash (F := ZMod 5) 1⟩

/-- A nonzero difference is attained at two keys for these length-two messages. -/
example :
    (Finset.univ.filter fun k : ZMod 5 =>
      k * coeffPolyHash k restrictedX - k * coeffPolyHash k restrictedY = 1).card = 2 := by
  decide

/-- The two-block messages with these same leading coefficients are separated by some key. -/
example : ¬ ∀ k : ZMod 8, polyHash k [4, 4] = polyHash k [0, 0] :=
  fun h => (by decide : (4 : ZMod 8) ≠ 0) (polyHash_two_blocks_eq_iff.mp h).1

/-- In a composite modulus, the three-block witness collides at all eight keys. -/
example : ∀ k : ZMod 8, polyHash k [4, 4, 0] = polyHash k [0, 0, 0] := by decide

/-- The obstruction applies even to a seed distribution concentrated on one key. -/
example : ¬ IsUniversalHash (PMF.pure (1 : ZMod 8))
    (fun k (m : {m : List (ZMod 8) // m.length ≤ 3}) => polyHash k m) (1 / 2) :=
  not_isUniversalHash_polyHash_zmod_pow_two 2 (by omega) _ (by norm_num)

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The one-block hash reduces 20 modulo 11 and then modulo 9, and its difference
bound is `8/9`. -/
example :
    xpolyHashMod (p := 11) (N := 9) 2 [8] = 0 ∧
    IsDeltaUniversalHash (PMF.uniformOfFintype (ZMod 11))
      (fun k (m : {m : List (ZMod 9) // m.length ≤ 1}) => xpolyHashMod k m.val) (8 / 9) := by
  refine ⟨by decide, ?_⟩
  have h := isDeltaUniversalHash_xpolyHashMod (p := 11) (N := 9) (by decide) 1
  norm_num at h
  exact h

/-- The empty digest is zero, and the last block is added after reducing the prefix hash.
The two-block family has collision bound `8/9`. -/
example :
    polyHashMod (p := 11) (N := 9) 2 [] = 0 ∧
    polyHashMod (p := 11) (N := 9) 2 [8, 8] = 8 ∧
    IsUniversalHash (PMF.uniformOfFintype (ZMod 11))
      (fun k (m : {m : List (ZMod 9) // m.length ≤ 2}) => polyHashMod k m.val) (8 / 9) := by
  refine ⟨by decide, by decide, ?_⟩
  have h := isUniversalHash_polyHashMod (p := 11) (N := 9) (by decide) 2
  norm_num at h
  exact h

end CslibFrontierTests.HashFamilyPolynomial

/-!
# A random table over the memory oracle, on concrete parameters

A table of two one-bit cells at word size `8`. The tests evaluate a lookup on concrete memory,
check that the general theorems apply (room in empty memory, admissibility of every memory call,
the transcript law `evalOps` and the `kWiseSpec` contract, call counts for a concrete operation
list), and instantiate the expected amortized certificate and the identical-until-bad step, so
that none of their hypotheses is vacuous here. A small upper hop with coins of its own is stacked
on the table with `compCoins`, and the stacked law and expected costs are instantiated.
-/


namespace CslibFrontierTests.HashFamilyMemory

open Cslib Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.HashFamily
  Cslib.DataStructure.HashFamily.RandomTable

/-- Empty memory with nothing allocated. -/
def empty : Memory.State := ⟨fun _ => 0, 0⟩

/-- A table of two cells at address `0`, holding `0` and `1`. -/
def stored : Memory.State := ⟨fun a => if a = 1 then 1 else 0, 2⟩

/-- Looking up cell `1` answers the stored bit and leaves memory unchanged. -/
example : (Memory.spec 8).toRandomized.withCoins.run (methods ⟨0, 2⟩ 1 2 (.eval 1)) stored =
    PMF.pure (1, stored) := by
  rw [run_methods_eval]
  rfl

/-- Empty memory has room for the table at this word size. -/
theorem room : Fits 8 (empty.frontier + 2) := by decide

/-- An operation list: two lookups around a resample. -/
def ops : List (HashFamily.Op 2) := [.eval 0, .resample, .eval 0, .eval 1]

/-- Every memory call of the run is admissible. -/
example : (Memory.spec 8).toRandomized.withCoins.toSpec.DemonicValid empty
    (run 1 2 ((tableSpec 2 1).obliviousClient ops)) :=
  demonicValid_run (by omega) _ room

/-- The transcript law of the run from allocation is `evalOps` of the random function. -/
example : ((Memory.spec 8).toRandomized.withCoins.run
      (run 1 2 ((tableSpec 2 1).obliviousClient ops)) empty).map Prod.fst =
    evalOps (Probability.PMF.uniformOfFintype (Fin 2 → Fin (2 ^ 1))) (fun θ u => θ u) ops :=
  run_obliviousClient (w := 8) ops empty

/-- The run makes at most `1 + 4 + 7 = 12` calls: one allocation, a fill of two cells, and the
operations, at one call per lookup and four per resample. -/
example : OracleComp.IsQueryBounded (run 1 2 ((tableSpec 2 1).obliviousClient ops)) 12 :=
  isQueryBounded_run ((tableSpec 2 1).isCostBounded_obliviousClient (budget 2) ops)

/-- The refinement and its expected amortized certificate exist on these parameters. -/
example : (refinement (w := 8) ⟨0, 2⟩ 1 rfl (by omega)).ExpectedAmortized (fun _ _ => 1)
    (fun _ o => budget 2 o) fun _ => 0 :=
  expectedAmortized rfl (by omega)

/-- The identical-until-bad step applies to the table: with no bad state, an experiment on the
real run accepts at most as often as on the specification. -/
example {β : Type} (next : List (Sigma (HashFamily.Result (U := 2) (2 ^ 1))) ×
      (Fin 2 → Fin (2 ^ 1)) → PMF β) (b : β) :
    let M := refinement (w := 8) ⟨0, 2⟩ 1 rfl (by omega)
    ((Memory.spec 8).toRandomized.withCoins.run
        (link M.methods ((tableSpec 2 1).obliviousClient ops)) ⟨empty.mem, 2⟩).bind
        (fun (a, e') => next (a, M.abs e')) b ≤
      ((tableSpec 2 1).run ((tableSpec 2 1).obliviousClient ops)
        (M.abs ⟨empty.mem, 2⟩)).bind next b +
      ((Memory.spec 8).toRandomized.withCoins.run
        (link M.methods ((tableSpec 2 1).obliviousClient ops)) ⟨empty.mem, 2⟩).toOuterMeasure
        ∅ := by
  intro M
  exact M.bind_apply_le_of_identicalUntilBad M.methods (bad := fun _ => False)
    ⟨fun _ _ _ _ _ _ => rfl, fun _ _ h => h.elim, fun _ _ h => h.elim⟩ _ le_rfl
    ((tableSpec 2 1).toSpec.demonicValid_of_forall_valid (fun _ _ => trivial) _ _) next b

/-- The operation list has at most two keys per epoch. -/
theorem bounded : BoundedEpochKeys 2 ops := by
  rw [BoundedEpochKeys.eq_1]
  refine ⟨by decide, ?_⟩
  change BoundedEpochKeys 2 ([.eval 0, .eval 1] : List (HashFamily.Op 2))
  rw [BoundedEpochKeys.eq_1]
  exact ⟨by decide, trivial⟩

/-- The run from allocation meets the `kWiseSpec` contract on the operation list. -/
example : (kWiseSpec 2 2 (2 ^ 1)).Contract ops
    (((Memory.spec 8).toRandomized.withCoins.run
      (run 1 2 ((tableSpec 2 1).obliviousClient ops)) empty).map Prod.fst) :=
  kWiseSpec_contract_run bounded empty

/-! ## A coin-using hop over a coin-using hop -/

/-- An upper hop with coins of its own: before each resample it draws a bit and ignores it. -/
noncomputable def wastefulMethods :
    Methods (tableSpec 2 1).toSpec (tableSpec 2 1).withCoins.toSpec
  | .resample => do
    let _ ← ProbOracleComp.sample (ProbComp.unifFin 1)
    ProbOracleComp.query (spec := HashFamily.Result (U := 2) (2 ^ 1)) .resample
  | .eval u => ProbOracleComp.query (spec := HashFamily.Result (U := 2) (2 ^ 1)) (.eval u)

/-- The wasteful hop refines the random function, since the ignored bit changes no law. -/
noncomputable def wasteful : RandomizedRefinement (tableSpec 2 1) (tableSpec 2 1).withCoins :=
  .ofLaw wastefulMethods (fun _ => True) id
    (fun _ _ _ => (tableSpec 2 1).withCoins.toSpec.demonicValid_of_forall_valid
      (fun _ o => by cases o <;> trivial) _ _)
    (fun _ _ _ _ _ _ => trivial)
    (fun {θ} o _ _ => by
      cases o with
      | resample =>
        have h : (tableSpec 2 1).withCoins.run (wastefulMethods .resample) θ =
            (tableSpec 2 1).law .resample θ := by
          rw [wastefulMethods, RandomizedSpec.run_bind, RandomizedSpec.withCoins_run_sample,
            PMF.bind_map]
          change ((ProbComp.unifFin 1).eval.bind fun _ => (tableSpec 2 1).withCoins.run
            (OracleComp.query (spec := probOracleSpec _)
              (.inr (.resample : HashFamily.Op 2))) θ) = _
          rw [PMF.bind_const, RandomizedSpec.run_query]
        rw [h]
        exact PMF.map_id _
      | eval u =>
        rw [wastefulMethods]
        exact (congrArg (PMF.map _) (RandomizedSpec.run_query _ _ _)).trans (PMF.map_id _))

/-- The wasteful hop composed over the random table: one stream of coins over memory. -/
noncomputable def stacked :
    RandomizedRefinement (tableSpec 2 1) (Memory.spec 8).toRandomized.withCoins :=
  wasteful.compCoins (refinement ⟨0, 2⟩ 1 rfl (by omega))

/-- The law of a client through both coin-using hops is its law on the random function. -/
example : ((Memory.spec 8).toRandomized.withCoins.run
      (link stacked.methods ((tableSpec 2 1).obliviousClient ops)) ⟨empty.mem, 2⟩).map
        (fun (a, e') => (a, stacked.abs e')) =
    (tableSpec 2 1).run ((tableSpec 2 1).obliviousClient ops)
      (stacked.abs ⟨empty.mem, 2⟩) :=
  stacked.run_link _ ((RandomizedRefinement.compCoins_inv _ _ _).mpr ⟨le_rfl, trivial⟩)
    ((tableSpec 2 1).toSpec.demonicValid_of_forall_valid (fun _ _ => trivial) _ _)

/-- Expected costs stack across both hops: one unit per memory call or coin, against one more
unit per operation than the table's budget. -/
example : stacked.ExpectedAmortized (fun _ _ => 1) (fun _ o => budget 2 o + 1) fun _ => 0 := by
  have hlower : (tableSpec 2 1).coinCharge (fun _ => 1) (fun _ o => budget 2 o) =
      fun _ q => Sum.elim (fun _ => 1) (budget 2) q := by
    funext _ q
    cases q <;> rfl
  have A : wasteful.ExpectedAmortized (fun _ q => Sum.elim (fun _ => 1) (budget 2) q)
      (fun _ o => budget 2 o + 1) fun _ => 0 :=
    .of_isCostBounded fun o => by
      cases o with
      | resample =>
        exact OracleComp.IsCostBounded.liftBind_iff.mpr
          ⟨by decide, fun _ => (OracleComp.IsCostBounded.query _).mono (by decide)⟩
      | eval u => exact (OracleComp.IsCostBounded.query _).mono (Nat.le_succ _)
  rw [← hlower] at A
  have B := expectedAmortized (w := 8) (table := ⟨0, 2⟩) (b := 1) rfl (by omega)
  rw [← RandomizedSpec.coinCharge_const (D := (Memory.spec 8).toRandomized) 1] at B
  unfold stacked
  simpa using A.compCoins B

end CslibFrontierTests.HashFamilyMemory
