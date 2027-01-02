/-
Copyright (c) 2026 Samuel Schlesinger, Josh Liebow-Feeser, Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Josh Liebow-Feeser, Aviv Bar Natan
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.LinearSolve
import CslibFrontier.Foundations.LinearAlgebra.FinSpan
import CslibFrontier.Foundations.LinearAlgebra.IsolatedBasis
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation
meta import CslibFrontier.Crypto.Computational.PostQuantum.MinRank
meta import CslibFrontier.Crypto.Computational.PostQuantum.RankSyndromeDecoding
meta import CslibFrontier.Foundations.LinearAlgebra.KernelVector
meta import CslibFrontier.Foundations.LinearAlgebra.LinearSolve
meta import Mathlib.Algebra.Order.Field.Rat
meta import Mathlib.Data.ZMod.Defs
meta import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.privateModule false

/-!
# Tests for elimination linear solving and full-basis circuit bounds

Exercises `CslibFrontier.Foundations.LinearAlgebra.LinearSolve` and
`CslibFrontier.Computability.Circuit.LinearSolve` through ordinary `module` imports over `ZMod 5`:
`kernelVecAt` produces a kernel vector normalized to `1` at the prescribed entry when one exists and
`0` when every kernel vector vanishes there; `vecMulSolve` finds the Lagrange weights solving
`w ᵥ* M = ![1, 0]` and returns `0` on an inconsistent system; and `full_kernelBasis`,
`full_kernelVecAt`, and `full_vecMulSolve` instantiate cleanly on coordinate inputs.
-/

namespace Cslib.LinearAlgebra.LinearSolveTests

open Cslib.Circuits Cslib.Circuits.Synthesis Cslib.LinearAlgebra
open scoped Matrix

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def row123 : Matrix (Fin 1) (Fin 3) (ZMod 5) := !![1, 2, 3]

private def row010 : Matrix (Fin 1) (Fin 3) (ZMod 5) := !![0, 1, 0]

private def vandermonde12 : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![1, 1; 1, 2]

private def singular1122 : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![1, 1; 2, 2]

/-- On `(1, 2, 3)` over `ZMod 5`, `kernelVecAt` produces `![3, 1, 0]`, which lies in the kernel
(`mulVec_kernelVecAt`) and has entry `1` equal to `1` (`kernelVecAt_apply_self_eq_one_iff`). -/
example :
    kernelVecAt row123 1 = ![3, 1, 0] ∧
    row123 *ᵥ kernelVecAt row123 1 = 0 ∧
    kernelVecAt row123 1 1 = 1 :=
  ⟨by decide +kernel,
    mulVec_kernelVecAt row123 1,
    (kernelVecAt_apply_self_eq_one_iff row123 1).2 ⟨![3, 1, 0], by decide +kernel, by decide⟩⟩

/-- On `(0, 1, 0)` over `ZMod 5`, `kernelVecAt` evaluates to `0` at index `1`; on `1 : Fin 2`,
every kernel vector of `(1 : Matrix (Fin 2) (Fin 2) (ZMod 5))` has first entry zero, so
`kernelVecAt_eq_zero` yields `0`. -/
example :
    kernelVecAt row010 1 = 0 ∧
    kernelVecAt (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 = 0 :=
  ⟨by decide +kernel,
    kernelVecAt_eq_zero (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 fun v hv => by
      have h0 := congrFun hv 0
      simpa using h0⟩

/-- On rows `(1, 1)` and `(1, 2)` over `ZMod 5`, `vecMulSolve` produces the Lagrange weights
`![2, 4]` at `0` for points `1, 2`, and `vecMul_vecMulSolve` certifies `w ᵥ* M = ![1, 0]`. -/
example :
    vecMulSolve vandermonde12 ![1, 0] = ![2, 4] ∧
    vecMulSolve vandermonde12 ![1, 0] ᵥ* vandermonde12 = ![1, 0] :=
  ⟨by decide +kernel,
    vecMul_vecMulSolve vandermonde12 ![1, 0] ⟨![2, 4], by decide +kernel⟩⟩

/-- When `![1, 0]` is outside the row span of `!![1, 1; 2, 2]` over `ZMod 5`, `vecMulSolve` returns
`0` (`vecMulSolve_eq_zero`), and no `w` satisfies `w ᵥ* M = ![1, 0]` (exercising
`vecMul_vecMulSolve_iff`). -/
example :
    vecMulSolve singular1122 ![1, 0] = 0 ∧
    (¬ ∃ w : Fin 2 → ZMod 5, w ᵥ* singular1122 = ![1, 0]) ∧
    vecMulSolve singular1122 ![1, 0] ᵥ* singular1122 ≠ ![1, 0] := by
  have hno : ¬ ∃ w : Fin 2 → ZMod 5, w ᵥ* singular1122 = ![1, 0] := by decide +kernel
  exact ⟨vecMulSolve_eq_zero singular1122 ![1, 0] hno, hno,
    (vecMul_vecMulSolve_iff singular1122 ![1, 0]).not.2 hno⟩

private abbrev wireInputs (N : ℕ) : Set ((Fin N → ZMod 5) → ZMod 5) :=
  Set.range fun i x => x i

private def wireMatrix13 : Fin 1 → Fin 3 → (Fin 3 → ZMod 5) → ZMod 5 := fun _ l x => x l

private def wireMatrix22 : Fin 2 → Fin 2 → (Fin 6 → ZMod 5) → ZMod 5 :=
  fun k l x => x ⟨2 * k.val + l.val, by omega⟩

private def wireTarget2 : Fin 2 → (Fin 6 → ZMod 5) → ZMod 5 :=
  fun l x => x ⟨4 + l.val, by omega⟩

/-- `full_kernelBasis` synthesizes the spanning kernel family of a `1 × 3` coordinate matrix over
`ZMod 5` within `(3 + 1) ^ 2 + 1 * (8 * (3 + 1) ^ 2)` gates of the full binary basis. -/
example :
    Synthesis (fullInterpretation (k := 2)) (wireInputs 3)
      (Set.range fun il : Fin 3 × Fin 3 =>
        fun x => kernelBasis (fun k l => wireMatrix13 k l x) il.1 il.2)
      ((3 + 1) ^ 2 + 1 * (8 * (3 + 1) ^ 2)) :=
  full_kernelBasis (s := wireInputs 3) wireMatrix13 fun _ l => ⟨l, rfl⟩

/-- `full_kernelVecAt` synthesizes `kernelVecAt` at coordinate `1` for a `1 × 3` matrix over
`ZMod 5` within `kernelVecCost 1 3` gates. -/
example :
    Synthesis (fullInterpretation (k := 2)) (wireInputs 3)
      (Set.range fun l (x : Fin 3 → ZMod 5) =>
        kernelVecAt (fun k l => wireMatrix13 k l x) 1 l)
      (kernelVecCost 1 3) :=
  full_kernelVecAt (s := wireInputs 3) wireMatrix13 (fun _ l => ⟨l, rfl⟩) 1

/-- `full_vecMulSolve` synthesizes `vecMulSolve` for a `2 × 2` matrix and `2`-vector on six
coordinate wires over `ZMod 5` within `kernelVecCost 2 (2 + 1) + 2` gates. -/
example :
    Synthesis (fullInterpretation (k := 2)) (wireInputs 6)
      (Set.range fun k x => vecMulSolve (fun k l => wireMatrix22 k l x)
        (fun l => wireTarget2 l x) k)
      (kernelVecCost 2 (2 + 1) + 2) :=
  full_vecMulSolve (s := wireInputs 6) wireMatrix22 wireTarget2
    (fun k l => ⟨⟨2 * k.val + l.val, by omega⟩, rfl⟩) (fun l => ⟨⟨4 + l.val, by omega⟩, rfl⟩)

end Cslib.LinearAlgebra.LinearSolveTests

/-! ## Consolidated tests from `LinearAlgebra/FinSpan.lean` -/

/-! # Client Tests for Computable `ZMod p` Spans and Pivot-Based `finrank` Certification -/

namespace CslibFrontierTests.Foundations.LinearAlgebra.FinSpan

open Cslib.LinearAlgebra

-- Computable span certification over `ZMod 2`.
example :
    let vs : List (Fin 3 → ZMod 2) := [![1, 0, 0], ![0, 1, 1], ![1, 1, 1]]
    Module.finrank (ZMod 2)
      ↥(Submodule.span (ZMod 2) (vs.toFinset : Set (Fin 3 → ZMod 2))) = 2 := by
  intro vs
  exact finrank_span_eq_of_spanList_length vs (by decide)

-- Pivot-based linear independence and `finrank` certification over `ℚ`.
example :
    let b : Fin 2 → (Fin 3 → ℚ) := ![![1, 2, 0], ![0, 3, 1]]
    LinearIndependent ℚ b ∧
      Module.finrank ℚ ↥(Submodule.span ℚ (Set.range b)) = 2 := by
  intro b
  let j : Fin 2 → Fin 3 := ![0, 1]
  have hdiag : ∀ r, b r (j r) ≠ 0 := by decide
  have htri : ∀ r s, r < s → b s (j r) = 0 := by decide
  exact ⟨linearIndependent_of_pivot b j hdiag htri,
    finrank_eq_of_pivot (fun i => Submodule.subset_span ⟨i, rfl⟩) le_rfl j hdiag htri⟩

end CslibFrontierTests.Foundations.LinearAlgebra.FinSpan

/-! ## Consolidated tests from `LinearAlgebra/IsolatedBasis.lean` -/

/-!
# Weights isolating a spanning set: concrete checks

For the constant family `1` of rational numbers indexed by `{0, 1, 2}` and the identity weight,
the set `{0}` is isolated: the vectors at `1` and `2` are multiples of the vector at `0`, which
has smaller weight. The general construction gives a set with at most one element, also for a
product of two such families.
-/

namespace CslibFrontierTests.IsolatedBasis

open scoped Pointwise

open Cslib

/-- The identity weight isolates `{0}` inside `{0, 1, 2}` for the constant family `1`. -/
theorem isolates_const : Isolates ℚ id (fun _ : ℕ => (1 : ℚ)) {0, 1, 2} {0} := by
  refine ⟨by simp, by simp, fun m hm hm0 => Submodule.subset_span ⟨0, ⟨by simp, ?_⟩, rfl⟩⟩
  exact Nat.pos_of_ne_zero (by simpa using hm0)

/-- The set `{0, 1}` is not isolated inside itself by a constant weight: the weight is not
injective on it. -/
theorem not_isolates_const_weight :
    ¬ Isolates ℚ (fun _ => 0) (fun _ : ℕ => (1 : ℚ)) {0, 1} {0, 1} := fun h =>
  absurd (h.2.1 (by simp) (by simp) rfl : (0 : ℕ) = 1) (by decide)

/-- An injective weight isolates a set with at most one element in a one-dimensional space. -/
theorem exists_isolates_const :
    ∃ S, S.card ≤ 1 ∧ Isolates ℚ id (fun _ : ℕ => (1 : ℚ)) {0, 1, 2} S := by
  simpa using exists_isolates_of_injOn (F := ℚ) (D := fun _ : ℕ => (1 : ℚ)) (T := {0, 1, 2})
    (Set.injOn_id _)

/-- Isolation for the product of two constant families. -/
theorem exists_isolates_const_add :
    ∃ S ⊆ ({0} + {0} : Finset ℕ), S.card ≤ 1 ∧
      Isolates ℚ (AddMonoidHom.id ℕ) (fun _ : ℕ => (1 : ℚ)) ({0, 1, 2} + {0}) S := by
  simpa using exists_isolates_add (wt := AddMonoidHom.id ℕ) isolates_const
    (⟨subset_rfl, by simp, by simp⟩ : Isolates ℚ id (fun _ : ℕ => (1 : ℚ)) {0} {0})
    (D := fun _ => 1) (by simp) (by simp)

end CslibFrontierTests.IsolatedBasis

/-! ## Compiled `@[csimp]` and `Vector`-builder execution guards -/

namespace CslibFrontierTests.Foundations.LinearAlgebra.CompiledGuards

open _root_.Matrix Cslib.LinearAlgebra
open Cslib.Crypto.PostQuantum.RankSyndromeDecoding
open Cslib.Crypto.PostQuantum.MinRank

-- Compiled execution guard for shared `kernelBasisVec`, `kernelVecVec`, `kernelVecAtVec`,
-- `vecMulSolveVec`, and their `@[csimp]` wrappers over `ℚ` (0 stdout).
set_option linter.hashCommand false in
#guard
  let A : Matrix (Fin 2) (Fin 4) ℚ := !![1, 2, 0, 1; 0, 1, 1, -1]
  let kv := kernelVecVec A
  let kvAt := kernelVecAtVec A 2
  let M : Matrix (Fin 3) (Fin 3) ℚ := !![1, 1, 1; 0, 1, 2; 0, 0, 1]
  let b : Fin 3 → ℚ := ![2, 5, 9]
  let sol := vecMulSolveVec M b
  let solFn := vecMulSolve M b
  let sing : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 2, 4]
  let noSol := vecMulSolveVec sing ![1, 0]
  let fullRank : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 1]
  let trivKv := kernelVecVec fullRank
  decide (kv.toArray != #[0, 0, 0, 0] ∧
    A *ᵥ (fun i => kv[i.val]) = 0 ∧
    kvAt[2] = 1 ∧ A *ᵥ (fun i => kvAt[i.val]) = 0 ∧
    (fun i => sol[i.val]) ᵥ* M = b ∧
    solFn ᵥ* M = b ∧
    noSol.toArray = #[0, 0] ∧
    trivKv.toArray = #[0, 0])

-- Compiled `@[csimp]` execution guard for `rsdLinearPreimageFind` and `rsdLinearPreimageVec` on
-- nontrivial `4 × 4` binary instances (solvable and unsolvable, 0 stdout).
set_option linter.hashCommand false in
#guard
  let instPos : RSDInstance (ZMod 2) 4 4 4 :=
    { checkMaps := fun i => Matrix.of fun a b =>
        if a.val == i.val && b.val == i.val then 1 else 0
      syndrome := fun i => if i.val % 2 == 0 then 1 else 0
      rankBound := 4 }
  let instNeg : RSDInstance (ZMod 2) 4 4 4 :=
    { checkMaps := fun i => Matrix.of fun a b =>
        if i.val < 3 && a.val == i.val && b.val == i.val then 1 else 0
      syndrome := fun i => if i.val == 3 then 1 else 0
      rankBound := 4 }
  let EPos := rsdLinearPreimageFind instPos
  let ENeg := rsdLinearPreimageFind instNeg
  let vPos := rsdLinearPreimageVec instPos
  decide (rsdSyndrome instPos.checkMaps EPos = instPos.syndrome ∧
    ENeg = 0 ∧ rsdSyndrome instNeg.checkMaps ENeg ≠ instNeg.syndrome ∧
    vPos[0] = 1 ∧ vPos[5] = 0 ∧ vPos[10] = 1 ∧ vPos[15] = 0)

-- Compiled `@[csimp]` execution guard for `minRankZeroRankFind` and `minRankZeroRankVec` on
-- nontrivial inhomogeneous and homogeneous solvable and unsolvable `3 × 3` binary instances.
set_option linter.hashCommand false in
#guard
  let MInhom : Fin 4 → Matrix (Fin 3) (Fin 3) (ZMod 2) := fun i =>
    Matrix.of fun a b => if a.val == i.val % 3 && b.val == i.val / 3 then 1 else 0
  let instInhom : MinRankInstance (ZMod 2) 4 3 3 :=
    ⟨MInhom, linearComb MInhom ![1, 0, 1, 1], 0⟩
  let MHom : Fin 4 → Matrix (Fin 3) (Fin 3) (ZMod 2) := fun i =>
    if i.val == 3 then
      Matrix.of fun a b => if a.val == 0 && b.val == 0 then 1 else 0
    else
      Matrix.of fun a b => if a.val == i.val && b.val == 0 then 1 else 0
  let instHom : MinRankInstance (ZMod 2) 4 3 3 := MinRankInstance.homogeneous MHom 0
  let MIndep : Fin 3 → Matrix (Fin 3) (Fin 3) (ZMod 2) := fun i =>
    Matrix.of fun a b => if a.val == i.val && b.val == i.val then 1 else 0
  let instNeg : MinRankInstance (ZMod 2) 3 3 3 :=
    ⟨MIndep, Matrix.of fun a b => if a.val == 0 && b.val == 1 then 1 else 0, 0⟩
  let instNegHom : MinRankInstance (ZMod 2) 3 3 3 := MinRankInstance.homogeneous MIndep 0
  let xInhom := minRankZeroRankFind instInhom
  let xHom := minRankZeroRankFind instHom
  let vInhom := minRankZeroRankVec instInhom
  decide (xInhom ≠ 0 ∧ instInhom.eval xInhom = 0 ∧
    (fun i => vInhom[i.val]) = xInhom ∧
    xHom ≠ 0 ∧ instHom.eval xHom = 0 ∧
    minRankZeroRankFind instNeg = 0 ∧ minRankZeroRankFind instNegHom = 0)

end CslibFrontierTests.Foundations.LinearAlgebra.CompiledGuards
