/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.TwistShout.Shout
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Concrete Witnesses for Twist and Shout (`OneHot` and `Shout`)

External-module tests for `CslibFrontier.Crypto.Protocols.TwistShout.OneHot` and
`CslibFrontier.Crypto.Protocols.TwistShout.Shout` (compiled without `import all`):

* **2D Shout lookup witness over `ZMod 37`** (`d = 2, c = 1, t = 2`): 4-entry table decomposed
  into two `2^1`-entry chunks with 4 lookup queries, witnessing valid lookup completeness
  (`shoutExample_valid`, `shoutExample_complete`), straight-line RBR knowledge soundness
  (`shoutExample_knowledgeSound_le`), and nontrivial `29 / 37 < 1` soundness against an invalid
  lookup instance (`shoutBad_invalid`, `shoutBad_sound_le`).
* **Sharp small-characteristic counterexamples**: witnesses over `ZMod 2` (`(1, 1, 1, 0)`) and
  `ZMod 3` (`(1, 1, 1, 1)`) showing that Booleanity plus Hamming-weight-1 fails to imply
  `IsOneHot` as soon as `2 ^ c > ringChar F`, while the characteristic-free pairwise-orthogonality
  characterization `isOneHot_iff_boolean_orthog_sum` rejects both and the sharp boundary
  `2 ^ 1 = 2 ≤ ringChar (ZMod 2)` succeeds.
-/

public section

namespace CslibFrontierTests.Crypto.TwistShout

open Cslib Cslib.Interactive Cslib.Crypto.Protocols.TwistShout

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

/-! ### Concrete 2D Shout Lookup Instance over `ZMod 37` (`d = 2, c = 1, t = 2`) -/

/-- Concrete 4-entry table indexed by `AddrIdx 2 1` (`2 × 2` tensor chunks) over `ZMod 37`. -/
def shoutExampleTable : AddrIdx 2 1 → ZMod 37 :=
  fun k => match k 0 0, k 1 0 with
    | false, false => 5
    | false, true  => 11
    | true,  false => 3
    | true,  true  => 14

/-- Valid lookup address sequence over 4 cycles (`CycleIdx 2`). -/
def shoutExampleAddr : CycleIdx 2 → AddrIdx 2 1 :=
  fun j => match j 0, j 1 with
    | false, false => ![fun _ => false, fun _ => true]
    | false, true  => ![fun _ => true,  fun _ => true]
    | true,  false => ![fun _ => false, fun _ => false]
    | true,  true  => ![fun _ => false, fun _ => true]

/-- Valid Shout lookup instance with claimed outputs `(11, 14, 5, 11)`. -/
def shoutExampleInst : ShoutInstance (ZMod 37) 2 1 2 where
  table := shoutExampleTable
  rv j := match j 0, j 1 with
    | false, false => 11
    | false, true  => 14
    | true,  false => 5
    | true,  true  => 11

/-- Invalid Shout lookup instance whose cycle `(false, false)` claims `9 ∉ {5, 11, 3, 14}`. -/
def shoutBadInst : ShoutInstance (ZMod 37) 2 1 2 where
  table := shoutExampleTable
  rv j := match j 0, j 1 with
    | false, false => 9
    | false, true  => 14
    | true,  false => 5
    | true,  true  => 11

private lemma zmod37_char_ge : ringChar (ZMod 37) = 0 ∨ 2 ^ 1 ≤ ringChar (ZMod 37) := by
  right
  rw [ZMod.ringChar_zmod_n]
  norm_num

theorem shoutExample_valid : shoutExampleInst.Valid shoutExampleAddr := by
  have h : ∀ j : CycleIdx 2,
      shoutExampleInst.rv j = shoutExampleInst.table (shoutExampleAddr j) := by
    decide
  exact h

theorem shoutBad_invalid : ¬ ∃ addr, shoutBadInst.Valid addr := by
  rintro ⟨addr, hval⟩
  have h0 := hval ![false, false]
  have hne : ∀ a : AddrIdx 2 1, shoutExampleTable a ≠ (9 : ZMod 37) := by decide
  exact hne (addr ![false, false]) h0.symm

theorem shoutExample_complete :
    (shoutPIOP (ZMod 37) 2 1 2).Complete World.plain ShoutInstance.Valid Accept 0 :=
  shoutPIOP_complete

theorem shoutExample_knowledgeSound_le
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (shoutSpec (ZMod 37) 2 1 2) Unit)) :
    ((World.plain.eval ((shoutVerifier (ZMod 37) 2 1 2).execute shoutExampleInst P)).toOuterMeasure
      {r | r.output = some () ∧
        ¬ shoutExampleInst.Valid
          (shoutExtractor (ZMod 37) 2 1 2 shoutExampleInst r.transcript ())}).toReal ≤
      (29 : ℝ) / 37 := by
  have h := shoutPIOP_knowledgeSound_le (F := ZMod 37) (d := 2) (c := 1) (t := 2)
    zmod37_char_ge shoutExampleInst P
  refine h.trans_eq ?_
  rw [ZMod.card 37]
  norm_num

theorem shoutBad_sound_le {α : Type}
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (shoutSpec (ZMod 37) 2 1 2) α)) :
    ((World.plain.eval ((shoutVerifier (ZMod 37) 2 1 2).execute shoutBadInst P)).toOuterMeasure
      {r | r.output = some ()}).toReal ≤ (29 : ℝ) / 37 := by
  have h := shoutPIOP_sound_le (F := ZMod 37) (d := 2) (c := 1) (t := 2)
    zmod37_char_ge shoutBad_invalid P
  refine h.trans_eq ?_
  rw [ZMod.card 37]
  norm_num

/-! ### Sharp Small-Characteristic One-Hot Counterexamples -/

/-- Weight-3 Boolean vector `(1, 1, 1, 0)` over `ZMod 2` (`2 ^ 2 = 4 > 2 = ringChar (ZMod 2)`). -/
def badChar2Vec : ChunkIdx 2 → ZMod 2 :=
  fun k => if k 0 && k 1 then 0 else 1

theorem badChar2Vec_boolean_and_sum :
    (∀ k, badChar2Vec k * (badChar2Vec k - 1) = 0) ∧ ∑ k, badChar2Vec k = 1 := by
  decide

theorem badChar2Vec_not_isOneHot : ¬ IsOneHot badChar2Vec := by
  rintro ⟨a, _, ha0⟩
  by_cases h : a = ![false, false]
  · have h1 := ha0 ![false, true] (by rw [h]; decide)
    revert h1
    decide
  · have h1 := ha0 ![false, false] (Ne.symm h)
    revert h1
    decide

/-- Weight-4 Boolean vector `(1, 1, 1, 1)` over `ZMod 3` (`2 ^ 2 = 4 > 3 = ringChar (ZMod 3)`). -/
def badChar3Vec : ChunkIdx 2 → ZMod 3 := fun _ => 1

theorem badChar3Vec_boolean_and_sum :
    (∀ k, badChar3Vec k * (badChar3Vec k - 1) = 0) ∧ ∑ k, badChar3Vec k = 1 := by
  decide

theorem badChar3Vec_not_isOneHot : ¬ IsOneHot badChar3Vec := by
  rintro ⟨a, _, ha0⟩
  by_cases h : a = ![false, false]
  · have h1 := ha0 ![false, true] (by rw [h]; decide)
    revert h1
    decide
  · have h1 := ha0 ![false, false] (Ne.symm h)
    revert h1
    decide

/-- At the sharp boundary `2 ^ 1 = 2 = ringChar (ZMod 2)`, Booleanity + Hamming-weight-1 still
characterizes one-hotness over `ZMod 2`. -/
theorem zmod2_boundary_oneHot_iff (v : ChunkIdx 1 → ZMod 2) :
    IsOneHot v ↔ (∀ k, v k * (v k - 1) = 0) ∧ ∑ k, v k = 1 := by
  refine isOneHot_iff_boolean_and_sum_eq_one ?_ v
  right
  rw [ZMod.ringChar_zmod_n]
  simp [ChunkIdx]

end CslibFrontierTests.Crypto.TwistShout
