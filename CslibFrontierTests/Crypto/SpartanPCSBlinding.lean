/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.Spartan.MultilinearPCS
public import CslibFrontier.Crypto.Protocols.Spartan.ZKBlinding
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity Tests for Spartan Multilinear PCS & ZK Blinding

External-module tests for `CslibFrontier.Crypto.Protocols.Spartan.MultilinearPCS` and
`CslibFrontier.Crypto.Protocols.Spartan.ZKBlinding` (compiled without `import all`):

* `spartanTestR1CS`, `spartanTestSatInstance`, `spartanTestUnsatInstance`: concrete sparse affine
  R1CS instance `w₀^2 = 1 + io` over `ZMod 101` (`s = 1, k = 1`) with satisfying instance `io = 3`
  (witness `w = 2`) and unsatisfiable instance `io = 1` (`2` is a quadratic non-residue mod `101`).
* `spartanSparkPCS_test_complete`, `spartanSparkPCS_test_knowledgeSound`,
  `spartanSparkPCS_test_unsat_sound`: exercises PCS-compiled Spartan+Spark with
  `directMultilinearPCS (ZMod 101) 1`, confirming `0`-error completeness and explicit `58 / 101 < 1`
  straight-line knowledge soundness and unsatisfiable soundness bounds.
* `pedersenMultilinear_test_perfectHiding`, `pedersenMask_test_perfectHiding`: exercises concrete
  exact `PerfectHiding` over `ZMod 101`.
* `spartanOuterZK_test_perfectHVZK`, `spartanInnerZK_test_perfectHVZK`,
  `spartanOuterZK_test_sound`: exercises exact `0`-error `PerfectHVZK` for both outer (`d = 3`) and
  inner (`d = 2`) Spartan ZK-blinded sumchecks with `pedersenMaskPCS`, plus explicit `7 / 101 < 1`
  soundness via `directMaskPCS`.
-/

public section

namespace CslibFrontierTests.Crypto.SpartanPCSBlinding

open MvPolynomial Cslib Cslib.BitString Cslib.Interactive
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.Spartan

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

private theorem testCharBound : ringChar (ZMod 101) = 0 ∨ 2 ^ (1 + 1) ≤ ringChar (ZMod 101) :=
  Or.inr (by rw [ZMod.ringChar_zmod_n]; norm_num)

private theorem testSparkCharBound : 2 ^ 1 < ringChar (ZMod 101) := by
  rw [ZMod.ringChar_zmod_n]; norm_num

/-- Concrete `ZMod 101` hypercube address embedding (`s + 1 = 2`). -/
def testAddrEnc : (Fin 2 → Bool) ↪ ZMod 101 :=
  addrEncBits (s := 2) (F := ZMod 101) testCharBound

/-- Concrete sparse affine R1CS encoding `w₀^2 = 1 + io` over `ZMod 101` (`s = 1, k = 1`). -/
def spartanTestR1CS : SparseAffineR1CS (ZMod 101) 1 1 where
  A :=
    { row := fun _ => ![false, false]
      col := fun _ => ![true, false]
      val := fun j => if j 0 then 0 else 1 }
  B :=
    { row := fun _ => ![false, false]
      col := fun _ => ![true, false]
      val := fun j => if j 0 then 0 else 1 }
  C :=
    { row := fun _ => ![false, false]
      col := fun j => if j 0 then ![false, true] else ![false, false]
      val := fun _ => 1 }

/-- Satisfiable sparse affine instance (`io = 3`, solved by `w₀ = 2`). -/
def spartanTestSatInstance : SparseAffineInstance (ZMod 101) 1 1 :=
  ⟨spartanTestR1CS, fun _ => 3⟩

/-- Unsatisfiable sparse affine instance (`io = 1`, since `2` is a non-square in `ZMod 101`). -/
def spartanTestUnsatInstance : SparseAffineInstance (ZMod 101) 1 1 :=
  ⟨spartanTestR1CS, fun _ => 1⟩

/-- Witness `w ≡ 2` satisfies `spartanTestSatInstance`. -/
theorem spartanTestSat_holds : spartanTestSatInstance.Sat (fun _ => 2) := by
  intro x
  fin_cases x <;> decide

/-- No witness satisfies `spartanTestUnsatInstance`. -/
theorem spartanTestUnsat_holds : ∀ w, ¬ spartanTestUnsatInstance.Sat w := by
  have hmA : ∀ y : Fin 2 → Bool,
      spartanTestR1CS.A.toDense ![false, false] y = if y = ![true, false] then 1 else 0 := by
    intro y; fin_cases y <;> decide
  have hmC : ∀ y : Fin 2 → Bool,
      spartanTestR1CS.C.toDense ![false, false] y =
        if y = ![false, false] ∨ y = ![false, true] then 1 else 0 := by
    intro y; fin_cases y <;> decide
  intro w h
  have hA : matVec spartanTestR1CS.A.toDense (affineAssign spartanTestUnsatInstance.io w)
      ![false, false] = w ![false] := by
    simp only [matVec, hmA, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rfl
  have hC : matVec spartanTestR1CS.C.toDense (affineAssign spartanTestUnsatInstance.io w)
      ![false, false] = 2 := by
    rw [matVec, Finset.sum_congr rfl fun y _ => by rw [hmC y]]
    rw [Finset.sum_eq_add (![false, false] : Fin 2 → Bool) (![false, true] : Fin 2 → Bool)
      (by decide) (fun y _ ⟨hy1, hy2⟩ => by simp [hy1, hy2])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
    have h1 : affineAssign spartanTestUnsatInstance.io w ![false, false] = 1 :=
      affineAssign_zero_eq_one spartanTestUnsatInstance.io w
    have h2 : affineAssign spartanTestUnsatInstance.io w ![false, true] = 1 := by
      simp only [affineAssign, spartanTestUnsatInstance, pubVec, Matrix.cons_val_zero,
        Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> rfl
    simp only [true_or, or_true, ↓reduceIte, one_mul, h1, h2]
    norm_num
  have h0 := h ![false, false]
  change matVec spartanTestR1CS.A.toDense (affineAssign spartanTestUnsatInstance.io w)
        ![false, false] *
      matVec spartanTestR1CS.A.toDense (affineAssign spartanTestUnsatInstance.io w)
        ![false, false] =
      matVec spartanTestR1CS.C.toDense (affineAssign spartanTestUnsatInstance.io w)
        ![false, false] at h0
  rw [hA, hC] at h0
  have hno : ∀ a : ZMod 101, a * a ≠ 2 := by decide
  exact hno (w ![false]) h0

/-- PCS-compiled Spartan+Spark over `directMultilinearPCS (ZMod 101) 1` is perfectly complete. -/
theorem spartanSparkPCS_test_complete :
    (spartanSparkPCS 1 testAddrEnc (directMultilinearPCS (ZMod 101) 1) (pure ())).Complete
      World.plain SparseAffineInstance.Sat Accept 0 :=
  spartanSparkPCS_complete 1 testAddrEnc (directMultilinearPCS (ZMod 101) 1) (pure ())
    (fun _ _ => rfl) (directMultilinearPCS_evalComplete (ZMod 101) 1)
    (fun w i => degreeOf_multilinearExtension_le_one w i)

/-- PCS-compiled Spartan+Spark satisfies the concrete `58 / 101 < 1` straight-line knowledge
soundness bound against arbitrary plain-model provers. -/
theorem spartanSparkPCS_test_knowledgeSound
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (spartanSparkPCSSpec (ZMod 101) (MvPolynomial (Fin 1) (ZMod 101)) Unit 1 1) Unit)) :
    ((World.plain.eval
      ((spartanSparkPCSVerifier 1 testAddrEnc (directMultilinearPCS (ZMod 101) 1)).execute
        spartanTestSatInstance P)).toOuterMeasure
      {r | r.output = some () ∧
        ¬ spartanTestSatInstance.Sat
          (spartanSparkPCSExtractor (extract := fun c => tableOfPoly c)
            spartanTestSatInstance r.transcript ())}).toReal ≤
      (58 : ℝ) / 101 ∧ (58 : ℝ) / 101 < 1 := by
  refine ⟨?_, by norm_num⟩
  have h := spartanSparkPCS_knowledgeSound_le 1 testAddrEnc (directMultilinearPCS (ZMod 101) 1)
    (directMultilinearPCS_extractable (F := ZMod 101) 1) testSparkCharBound
    spartanTestSatInstance P
  refine h.trans_eq ?_
  rw [ZMod.card 101]
  norm_num

/-- PCS-compiled Spartan+Spark rejects the unsatisfiable instance `spartanTestUnsatInstance` except
with probability at most `58 / 101 < 1`. -/
theorem spartanSparkPCS_test_unsat_sound {α : Type}
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (spartanSparkPCSSpec (ZMod 101) (MvPolynomial (Fin 1) (ZMod 101)) Unit 1 1) α)) :
    ((World.plain.eval
      ((spartanSparkPCSVerifier 1 testAddrEnc (directMultilinearPCS (ZMod 101) 1)).execute
        spartanTestUnsatInstance P)).toOuterMeasure
      {r | r.output = some ()}).toReal ≤ (58 : ℝ) / 101 := by
  have h := spartanSparkPCS_sound_le 1 testAddrEnc (directMultilinearPCS (ZMod 101) 1)
    (directMultilinearPCS_extractable (F := ZMod 101) 1) testSparkCharBound
    spartanTestUnsat_holds P
  refine h.trans_eq ?_
  rw [ZMod.card 101]
  norm_num

/-- Concrete Pedersen multilinear key over `G = ZMod 101` (`s = 1`, blinding generator `1`). -/
def testPedersenMLEKey : PedersenMultilinearKey (ZMod 101) (ZMod 101) 1 where
  gens b := if b 0 then 3 else 5
  blind := 1

/-- `pedersenMultilinearPCS testPedersenMLEKey` is exactly `PerfectHiding`. -/
theorem pedersenMultilinear_test_perfectHiding :
    (pedersenMultilinearPCS testPedersenMLEKey).PerfectHiding (ProbComp.uniform (ZMod 101)) :=
  pedersenMultilinearPCS_perfectHiding testPedersenMLEKey fun b =>
    ⟨testPedersenMLEKey.gens b, by simp [testPedersenMLEKey]⟩

/-- Concrete Pedersen masking key over `G = ZMod 101` for `n = 2`, degree `d`. -/
def testPedersenMaskKey (d : ℕ) : PedersenMaskKey (ZMod 101) (ZMod 101) 2 d where
  constGen := 7
  coeffGens i j := (i.val + 1 : ZMod 101) * (j.val + 2 : ZMod 101)
  blind := 1

/-- `pedersenMaskPCS (testPedersenMaskKey d)` is exactly `PerfectHiding`. -/
theorem pedersenMask_test_perfectHiding (d : ℕ) :
    (pedersenMaskPCS (testPedersenMaskKey d)).PerfectHiding (ProbComp.uniform (ZMod 101)) :=
  pedersenMaskPCS_perfectHiding (testPedersenMaskKey d) ⟨7, by simp [testPedersenMaskKey]⟩
    fun i j => ⟨(testPedersenMaskKey d).coeffGens i j, by simp [testPedersenMaskKey]⟩

/-- Outer Spartan ZK-blinded sumcheck (`d = 3`, `s + 1 = 2`) with `pedersenMaskPCS` achieves exact
`0`-error completeness and exact `0`-error `PerfectHVZK`. -/
theorem spartanOuterZK_test_perfectHVZK :
    (spartanOuterZKSumcheck (k := 1) (pedersenMaskPCS (testPedersenMaskKey 3))
        (ProbComp.uniform (ZMod 101))).Complete World.plain (fun p w => p.1.Sat w)
      (zkSumcheckRelOut (pedersenMaskPCS (testPedersenMaskKey 3)) 3
        (fun p w => affineOuterPoly p.1 w p.2)) 0 ∧
    (spartanOuterZKSumcheck (k := 1) (pedersenMaskPCS (testPedersenMaskKey 3))
        (ProbComp.uniform (ZMod 101))).PerfectHVZK (fun p w => p.1.Sat w)
      (zkSumcheckSim (pedersenMaskPCS (testPedersenMaskKey 3)) (ProbComp.uniform (ZMod 101)) 3
        (fun _ => 0)) :=
  ⟨spartanOuterZKSumcheck_complete _ _ fun a => ⟨a, rfl⟩,
    spartanOuterZKSumcheck_perfectHVZK _ _ (by decide) (pedersenMask_test_perfectHiding 3)
      fun a => ⟨a, rfl⟩⟩

/-- Inner Spartan ZK-blinded sumcheck (`d = 2`, `s + 1 = 2`) with `pedersenMaskPCS` achieves exact
`0`-error completeness and exact `0`-error `PerfectHVZK`. -/
theorem spartanInnerZK_test_perfectHVZK :
    (spartanInnerZKSumcheck (k := 1) (pedersenMaskPCS (testPedersenMaskKey 2))
        (ProbComp.uniform (ZMod 101))).Complete World.plain (fun _ _ => True)
      (zkSumcheckRelOut (pedersenMaskPCS (testPedersenMaskKey 2)) 2
        (fun (x, rx, r) w => affineInnerShiftedPoly x w rx r)) 0 ∧
    (spartanInnerZKSumcheck (k := 1) (pedersenMaskPCS (testPedersenMaskKey 2))
        (ProbComp.uniform (ZMod 101))).PerfectHVZK (fun _ _ => True)
      (zkSumcheckSim (pedersenMaskPCS (testPedersenMaskKey 2)) (ProbComp.uniform (ZMod 101)) 2
        (fun _ => 0)) :=
  ⟨spartanInnerZKSumcheck_complete _ _ (by decide) fun a => ⟨a, rfl⟩,
    spartanInnerZKSumcheck_perfectHVZK _ _ (by decide) (pedersenMask_test_perfectHiding 2)
      fun a => ⟨a, rfl⟩⟩

/-- Outer ZK-blinded sumcheck with unconditionally binding `directMaskPCS (ZMod 101) 2 3` satisfies
the explicit `7 / 101 < 1` soundness bound against false outer zero-check claims. -/
theorem spartanOuterZK_test_sound (w : (Fin 1 → Bool) → ZMod 101)
    (p : SparseAffineInstance (ZMod 101) 1 1 × (Fin 2 → ZMod 101))
    (hfalse : Sumcheck.partialSum (affineOuterPoly p.1 w p.2) Fin.elim0 ≠ 0) {α : Type}
    (Pstar : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (zkSumcheckSpec (ZMod 101) (MaskCoins (ZMod 101) 2 3) 2) α)) :
    ((World.plain.eval
      ((zkSumcheckVerifier (ZMod 101) (MaskCoins (ZMod 101) 2 3)
          (SparseAffineInstance (ZMod 101) 1 1 × (Fin 2 → ZMod 101)) 3 2 (fun _ => 0)).execute
        p Pstar)).toOuterMeasure
      {r | ∃ y ∈ {y | zkSumcheckRelOut (directMaskPCS (ZMod 101) 2 3) 3
          (fun q _ => affineOuterPoly q.1 w q.2) y ()}, r.output = some y}).toReal ≤
      (7 : ℝ) / 101 ∧ (7 : ℝ) / 101 < 1 := by
  refine ⟨?_, by norm_num⟩
  have h := zkSumcheck_sound_le (directMaskPCS (ZMod 101) 2 3)
    (directMaskPCS_commitmentBinding (F := ZMod 101) 2 3) 3
    (fun _ : SparseAffineInstance (ZMod 101) 1 1 × (Fin 2 → ZMod 101) => (0 : ZMod 101))
    (fun q => affineOuterPoly q.1 w q.2)
    (fun q i => degreeOf_affineOuterPoly_le q.1 w q.2 i) p hfalse Pstar
  refine h.trans_eq ?_
  rw [ZMod.card 101]
  norm_num

end CslibFrontierTests.Crypto.SpartanPCSBlinding
