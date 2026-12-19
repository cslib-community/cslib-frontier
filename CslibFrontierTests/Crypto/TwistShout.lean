/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.TwistShout.Soundness
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Concrete Witnesses for Twist and Shout (`OneHot`, `Shout`, `Twist`, `Soundness`)

External-module tests for `CslibFrontier.Crypto.Protocols.TwistShout.{OneHot,Shout,Twist,Soundness}`
(compiled without `import all`):

* **2D Shout lookup witness over `ZMod 37`** (`d = 2, c = 1, t = 2`): 4-entry table decomposed
  into two `2^1`-entry chunks with 4 lookup queries, witnessing valid lookup completeness
  (`shoutExample_valid`, `shoutExample_complete`), straight-line RBR knowledge soundness
  (`shoutExample_knowledgeSound_le`), and nontrivial `29 / 37 < 1` soundness against an invalid
  lookup instance (`shoutBad_invalid`, `shoutBad_sound_le`).
* **2D Twist read/write RAM witness over `ZMod 67`** (`d = 2, c = 1, t = 2`): 4-cell RAM with
  read-after-write and overwrite cycles (`twistExample_valid`, `twistExample_complete`,
  `twistExample_knowledgeSound_le` with nontrivial `44 / 67 < 1` bound), plus a strict
  read-before-write causality counterexample (`twistBad_invalid`, `twistBad_sound_le`).
* **Committed-witness PCS compilation (`shoutCommitted_complete`, `twistCommitted_complete`,
  `twistCommitted_sound_le`)**: concrete transparent multilinear PCS instantiating both
  `shoutCommittedIOP` and `twistCommittedIOP`.
* **Sharp small-characteristic counterexamples**: witnesses over `ZMod 2` (`(1, 1, 1, 0)`) and
  `ZMod 3` (`(1, 1, 1, 1)`) showing that Booleanity plus Hamming-weight-1 fails to imply
  `IsOneHot` as soon as `2 ^ c > ringChar F`, while the characteristic-free pairwise-orthogonality
  characterization `isOneHot_iff_boolean_orthog_sum` rejects both and the sharp boundary
  `2 ^ 1 = 2 ≤ ringChar (ZMod 2)` succeeds.
-/

public section

namespace CslibFrontierTests.Crypto.TwistShout

open MvPolynomial Cslib Cslib.BitString Cslib.Interactive Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.TwistShout

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩
local instance : Fact (Nat.Prime 67) := ⟨by decide⟩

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

/-! ### Concrete 2D Twist Read/Write RAM Witness over `ZMod 67` (`d = 2, c = 1, t = 2`) -/

/-- Concrete 4-cell RAM initial memory `[10, 20, 30, 40]` over `ZMod 67`. -/
def twistExampleInit : AddrIdx 2 1 → ZMod 67 :=
  fun k => match k 0 0, k 1 0 with
    | false, false => 10
    | false, true  => 20
    | true,  false => 30
    | true,  true  => 40

/-- Valid 4-cycle read/write witness testing read-after-write and overwrite semantics:
cycle 0 reads cell 1 (`20`), writes cell 1 := `55`;
cycle 1 reads cell 1 (`55`), writes cell 3 := `12`;
cycle 2 reads cell 3 (`12`), writes cell 1 := `7`;
cycle 3 reads cell 1 (`7`), writes cell 0 := `42`. -/
def twistExampleWitness : TwistWitness 2 1 2 where
  readAddr j := match j 0, j 1 with
    | false, false => ![fun _ => false, fun _ => true]
    | false, true  => ![fun _ => false, fun _ => true]
    | true,  false => ![fun _ => true,  fun _ => true]
    | true,  true  => ![fun _ => false, fun _ => true]
  writeAddr j := match j 0, j 1 with
    | false, false => ![fun _ => false, fun _ => true]
    | false, true  => ![fun _ => true,  fun _ => true]
    | true,  false => ![fun _ => false, fun _ => true]
    | true,  true  => ![fun _ => false, fun _ => false]

/-- Valid Twist read/write memory-checking instance over `ZMod 67`. -/
def twistExampleInst : TwistInstance (ZMod 67) 2 1 2 where
  initVal := twistExampleInit
  rv j := match j 0, j 1 with
    | false, false => 20
    | false, true  => 55
    | true,  false => 12
    | true,  true  => 7
  wv j := match j 0, j 1 with
    | false, false => 55
    | false, true  => 12
    | true,  false => 7
    | true,  true  => 42

/-- Invalid Twist instance violating strict read-before-write causality: every initial RAM cell is
`10`, every write writes `55`, yet cycle `0` claims to read `55` before cycle `0`'s write. -/
def twistBadInst : TwistInstance (ZMod 67) 2 1 2 where
  initVal _ := 10
  rv _ := 55
  wv _ := 55

private lemma zmod67_char_ge : ringChar (ZMod 67) = 0 ∨ 2 ^ 1 ≤ ringChar (ZMod 67) := by
  right
  rw [ZMod.ringChar_zmod_n]
  norm_num

theorem twistExample_valid : twistExampleInst.Valid twistExampleWitness := by
  have h : ∀ j : CycleIdx 2,
      twistExampleInst.rv j =
        memStateBefore twistExampleInst twistExampleWitness.writeAddr
          (twistExampleWitness.readAddr j) j := by
    decide
  exact h

theorem twistBad_invalid : ¬ ∃ w, twistBadInst.Valid w := by
  rintro ⟨w, hval⟩
  have h0 := hval ![false, false]
  have hzero : cycleToNat (![false, false] : CycleIdx 2) = 0 := by decide
  rw [memStateBefore, hzero, memStateAtStep] at h0
  exact (by decide : (55 : ZMod 67) ≠ 10) h0

theorem twistExample_complete :
    (twistPIOP (ZMod 67) 2 1 2).Complete World.plain TwistInstance.Valid Accept 0 :=
  twistPIOP_complete

theorem twistExample_knowledgeSound_le
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (twistSpec (ZMod 67) 2 1 2) Unit)) :
    ((World.plain.eval ((twistVerifier (ZMod 67) 2 1 2).execute twistExampleInst P)).toOuterMeasure
      {r | r.output = some () ∧
        ¬ twistExampleInst.Valid
          (twistExtractor (ZMod 67) 2 1 2 twistExampleInst r.transcript ())}).toReal ≤
      (44 : ℝ) / 67 := by
  have h := twistPIOP_knowledgeSound_le (F := ZMod 67) (d := 2) (c := 1) (t := 2)
    zmod67_char_ge twistExampleInst P
  refine h.trans_eq ?_
  rw [ZMod.card 67]
  norm_num

theorem twistBad_sound_le {α : Type}
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (twistSpec (ZMod 67) 2 1 2) α)) :
    ((World.plain.eval ((twistVerifier (ZMod 67) 2 1 2).execute twistBadInst P)).toOuterMeasure
      {r | r.output = some ()}).toReal ≤ (44 : ℝ) / 67 := by
  have h := twistPIOP_sound_le (F := ZMod 67) (d := 2) (c := 1) (t := 2)
    zmod67_char_ge twistBad_invalid P
  refine h.trans_eq ?_
  rw [ZMod.card 67]
  norm_num

/-! ### Committed-Witness PCS Compilation Witnesses -/

/-- Transparent multilinear PCS over `MvPolynomial (Fin s) F` for committed Twist & Shout tests. -/
noncomputable def twistShoutDirectPCS (F : Type) [CommRing F] (s : ℕ) :
    PolyCommitScheme (MvPolynomial (Fin s) F) Unit (Fin s → F) F (MvPolynomial (Fin s) F) Unit
    where
  eval p z := MvPolynomial.eval z p
  ValidPoly p := ∀ i : Fin s, p.degreeOf i ≤ 1
  commit p _ := p
  openEval p _ z := { value := MvPolynomial.eval z p, proof := () }
  verifyEval c z y _ :=
    letI := Classical.propDecidable ((∀ i : Fin s, c.degreeOf i ≤ 1) ∧ MvPolynomial.eval z c = y)
    decide ((∀ i : Fin s, c.degreeOf i ≤ 1) ∧ MvPolynomial.eval z c = y)

private lemma twistShoutDirectPCS_evalComplete (F : Type) [CommRing F] (s : ℕ) :
    (twistShoutDirectPCS F s).EvalComplete := by
  intro p _ z hp
  refine ⟨rfl, ?_⟩
  simp only [twistShoutDirectPCS, decide_eq_true_eq]
  exact ⟨hp, trivial⟩

private lemma twistShoutDirectPCS_evaluationBinding (F : Type) [CommRing F] (s : ℕ) :
    (twistShoutDirectPCS F s).EvaluationBinding := by
  intro c z y₁ π₁ y₂ π₂ hv₁ hv₂
  simp only [twistShoutDirectPCS, decide_eq_true_eq] at hv₁ hv₂
  exact hv₁.2.symm.trans hv₂.2

theorem shoutCommitted_complete :
    (shoutCommittedIOP (twistShoutDirectPCS (ZMod 37) (1 + 2))
      (honestChunkTable shoutExampleAddr) (fun _ => ())).Complete
      World.plain (fun inst _ => ShoutBodyRel (honestChunkTable shoutExampleAddr) inst)
      Accept 0 :=
  shoutCommittedIOP_complete (twistShoutDirectPCS (ZMod 37) (1 + 2)) (fun _ _ => rfl)
    (twistShoutDirectPCS_evalComplete _ _) (fun _ _ _ _ => rfl)
    (honestChunkTable shoutExampleAddr) (fun _ => ())
    (fun _ => degreeOf_multilinearExtension_le_one _)

theorem twistCommitted_complete :
    (twistCommittedIOP (twistShoutDirectPCS (ZMod 67) (1 + 2))
      (twistShoutDirectPCS (ZMod 67) 2)
      (honestTwistTable twistExampleInst twistExampleWitness) (fun _ => ()) ()).Complete
      World.plain
      (fun inst _ => TwistBodyRel (honestTwistTable twistExampleInst twistExampleWitness) inst)
      Accept 0 :=
  twistCommittedIOP_complete (twistShoutDirectPCS (ZMod 67) (1 + 2))
    (twistShoutDirectPCS (ZMod 67) 2) (fun _ _ => rfl) (fun _ _ => rfl)
    (twistShoutDirectPCS_evalComplete _ _) (fun _ _ _ _ => rfl)
    (twistShoutDirectPCS_evalComplete _ _) (fun _ _ _ _ => rfl)
    (honestTwistTable twistExampleInst twistExampleWitness) (fun _ => ()) ()
    (fun _ => degreeOf_multilinearExtension_le_one _) (degreeOf_multilinearExtension_le_one _)

theorem twistCommitted_sound_le {α : Type}
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (twistCommittedSpec (ZMod 67) Unit Unit 2 1 2) α)) :
    ((World.plain.eval ((twistCommittedVerifier (twistShoutDirectPCS (ZMod 67) (1 + 2))
        (twistShoutDirectPCS (ZMod 67) 2)
        (fun i => (twistShoutDirectPCS (ZMod 67) (1 + 2)).commit
          (multilinearExtension (flatPairTable
            ((honestTwistTable twistExampleInst twistExampleWitness).addrChunks i))) ())
        ((twistShoutDirectPCS (ZMod 67) 2).commit
          (multilinearExtension (honestTwistTable twistExampleInst twistExampleWitness).inc)
          ())).execute twistBadInst P)).toOuterMeasure {r | r.output = some ()}).toReal ≤
      (44 : ℝ) / 67 := by
  have hbad :
      ¬ TwistBodyRel (honestTwistTable twistExampleInst twistExampleWitness) twistBadInst := by
    intro ⟨h1, h2, h3⟩
    exact twistBad_invalid ⟨_, twist_valid_of_invariants h1 h2 h3⟩
  have h := twistCommittedIOP_sound_le (F := ZMod 67) (d := 2) (c := 1) (t := 2)
    zmod67_char_ge (twistShoutDirectPCS (ZMod 67) (1 + 2)) (twistShoutDirectPCS (ZMod 67) 2)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (twistShoutDirectPCS_evalComplete _ _) (twistShoutDirectPCS_evaluationBinding _ _)
    (twistShoutDirectPCS_evalComplete _ _) (twistShoutDirectPCS_evaluationBinding _ _)
    (honestTwistTable twistExampleInst twistExampleWitness) (fun _ => ()) ()
    (fun _ => degreeOf_multilinearExtension_le_one _) (degreeOf_multilinearExtension_le_one _)
    hbad P
  refine h.trans_eq ?_
  rw [ZMod.card 67]
  norm_num

end CslibFrontierTests.Crypto.TwistShout
