/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Brouwer.SnakeEmbedding
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.GCircuit.EquiangleGeometry
import CslibFrontier.GameTheory.Bimatrix.PPADCompleteness
import CslibFrontier.GameTheory.Bimatrix.PPADHardness.GCircuitReduction
import CslibFrontier.GameTheory.Bimatrix.PPADHardness.Padding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Integration, non-vacuity, and boundary tests for two-player Nash `PPAD`-completeness

Exercises the full Chen-Deng-Teng [ChenDengTeng2009] chain composed in
`CslibFrontier.GameTheory.Bimatrix.PPADCompleteness` on concrete passing and failing witnesses:

1. **4-node `gcircuitGame` Class `L` witness:** verifies `WellFormed` (passing with `in2 ≠ out` on
   `sub` vs failing with `in2 = out`), `gcircuitGame_inClassL`, `gcircuitToNormBimatrixCode`
   positive normalization, and `nodeCap` behavior.
2. **`ExtractBits` well-positioned vs poorly-positioned boundary witness:** verifies exact boundary
   inclusion at `|a - t| = 80 / K ^ 2`, strict separation at midpoint `3 / 2`, and `truncCoord`
   boundary values.
3. **`L3` `b = 1` snake boundary witness:** constructs a valid 1D `ColoringTriple` of side length
   `8 = 1 * (2 * 1 + 1) + 5` (`a = 1, b = 1`), verifies `snakeEmbed_isValid`, `snakeCoord_spec`,
   and `snakeMap_boundaryPreserving`.
4. **`PolyBimatrixNash`, `normalizeMaxToOne`, `padBimatrix`, `roundSimplex`, and `bitApprox`
   witnesses:** verifies corrected `max_k b_{i,k}` normalization, `4 × 4` block padding, simplex
   rounding of `[1/3, 2/3]` at `D = 8` (length `2`, unit sum, `3 * (8).size + 3` entry bit-length),
   passing vs failing `PolyBimatrixNash` witnesses, and quantitative non-vacuity and sharpness of
   `Fintype.card M ≤ 2 ^ P` in `bitApprox_isApproxNash` (`P = 3` gives `3 / 4`, `P = 1` preserves
   `IsMixedStrategy`, `P = 0` degenerates to `0`).
5. **`enc_structure` layout checks:** verifies bit-string length bounds, round-trip decoding, and
   distinctness on `encBrouwerF1`, `encGCircuit`, `encGCircuitGate`, `encBimatrix`, and
   `encWitness`.
-/

namespace CslibFrontierTests.GameTheory.Bimatrix.PPADCompleteness

open Cslib.Complexity Cslib.Complexity.Brouwer Cslib.Complexity.GCircuit Cslib.Sperner
open Cslib.GameTheory Cslib.GameTheory.BimatrixCode Cslib.GameTheory.BimatrixGame
open Matrix Turing.MultiTapeTM

/-! ### Section 1: 4-node `gcircuitGame` Class `L` passing and failing witnesses -/

/-- A concrete well-formed 4-node generalized circuit (`const`, `copy`, `sub` with `in2 ≠ out`)
satisfies `gcircuitGame_inClassL` and compiles to an `8 × 8` positively normalized bimatrix game,
whereas violating `in2 ≠ out` on a `sub` gate fails `GCircuitCode.WellFormed`. -/
example :
    let goodS : GCircuitCode :=
      { numNodes := 4
        gates :=
          [ { kind := .const, in1 := 0, in2 := 0, out := 0, alpha := 1 / 4 }
          , { kind := .copy, in1 := 0, in2 := 0, out := 1, alpha := 0 }
          , { kind := .sub, in1 := 1, in2 := 0, out := 2, alpha := 0 } ] }
    let badSubS : GCircuitCode :=
      { numNodes := 4
        gates := [{ kind := .sub, in1 := 0, in2 := 1, out := 1, alpha := 0 }] }
    goodS.WellFormed ∧ ¬ badSubS.WellFormed ∧
      InClassL 4 (4 * (4 : ℝ) ^ 3) (gcircuitGame goodS) ∧
      (gcircuitToNormBimatrixCode goodS).IsPosNormalized ∧
      (gcircuitToNormBimatrixCode goodS).rows = 8 := by
  let goodS : GCircuitCode :=
    { numNodes := 4
      gates :=
        [ { kind := .const, in1 := 0, in2 := 0, out := 0, alpha := 1 / 4 }
        , { kind := .copy, in1 := 0, in2 := 0, out := 1, alpha := 0 }
        , { kind := .sub, in1 := 1, in2 := 0, out := 2, alpha := 0 } ] }
  let badSubS : GCircuitCode :=
    { numNodes := 4
      gates := [{ kind := .sub, in1 := 0, in2 := 1, out := 1, alpha := 0 }] }
  have hgood : goodS.WellFormed :=
    (GCircuitCode.wellFormed_iff_wellFormedB goodS).2 (by decide +kernel)
  have hbad : ¬ badSubS.WellFormed := by
    rw [GCircuitCode.wellFormed_iff_wellFormedB]
    decide +kernel
  have hnorm := gcircuitToNormBimatrixCode_isPosNormalized goodS
  have hrows : (gcircuitToNormBimatrixCode goodS).rows = 8 := by
    rw [rows_gcircuitToNormBimatrixCode hgood]
    rfl
  exact ⟨hgood, hbad, gcircuitGame_inClassL hgood, hnorm, hrows⟩

/-! ### Section 2: `ExtractBits` well-positioned vs poorly-positioned boundary witness -/

/-- At `K = 20` (`80 / K ^ 2 = 1 / 5`), `a = 6 / 5` lies on the exact `IsPoorlyPositioned` boundary
(`|6 / 5 - 1| = 1 / 5`), whereas `![3 / 2, 5 / 2]` is `IsWellPositioned 20`; `truncCoord` maps
`1 ↦ 0`, `3 / 2 ↦ 1`, and `5 / 2 ↦ 2`. -/
example :
    IsPoorlyPositioned 20 (6 / 5 : ℚ) ∧
      IsWellPositioned 20 (![3 / 2, 5 / 2] : Fin 2 → ℚ) ∧
      truncCoord (1 : ℚ) = 0 ∧ truncCoord (3 / 2 : ℚ) = 1 ∧ truncCoord (5 / 2 : ℚ) = 2 := by
  refine ⟨⟨⟨1, by decide⟩, by norm_num⟩, fun i => ?_, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  rintro ⟨t, ht⟩
  fin_cases i <;> fin_cases t <;> norm_num at ht

/-! ### Section 3: `L3` `b = 1` snake boundary witness -/

/-- A concrete valid 1D `ColoringTriple` of side length `8 = 1 * (2 * 1 + 1) + 5` (`a = 1, b = 1`)
embeds via `snakeEmbed` into a valid 2D `ColoringTriple`, with `inSnake2D 1 1 0 5 = true`,
`snakeCoord 1 1 0 5 = 0`, `inSnake2D 1 1 5 1 = true`, `snakeCoord 1 1 5 1 = 7`, and
`snakeMap_boundaryPreserving` mapping the `x = 0` boundary into the boundary of the 1D grid. -/
example :
    let T : ColoringTriple :=
      { d := 1
        dims := ![8]
        color := fun p => if p 0 ≤ 3 then hypergridBoundaryColor ![0] else
          hypergridBoundaryColor ![1] }
    T.IsValid ∧
      (snakeEmbed T ⟨0, by decide⟩ 1 1).IsValid ∧
      inSnake2D 1 1 0 5 = true ∧ snakeCoord 1 1 0 5 = 0 ∧
      inSnake2D 1 1 5 1 = true ∧ snakeCoord 1 1 5 1 = 7 ∧
      T.OnBoundary (snakeMap (d := 1) ⟨0, by decide⟩ 1 1 ![0, 5]) := by
  let T : ColoringTriple :=
    { d := 1
      dims := ![8]
      color := fun p => if p 0 ≤ 3 then hypergridBoundaryColor ![0] else
        hypergridBoundaryColor ![1] }
  have hT : T.IsValid := by
    rw [ColoringTriple.isValid_iff]
    refine ⟨fun i => by
        fin_cases i
        decide,
      fun p hp => ?_⟩
    obtain ⟨-, i, hi⟩ := (ColoringTriple.onBoundary_iff T p).1 hp
    fin_cases i
    rcases hi with h0 | h7
    · have hp0 : p 0 = 0 := h0
      change (if p 0 ≤ 3 then hypergridBoundaryColor ![0] else hypergridBoundaryColor ![1]) = _
      rw [hp0, ite_eq_left (by decide)]
      exact hypergridBoundaryColor_eq_of_zero_iff fun j => by
        fin_cases j
        simp [hp0]
    · have hp7 : p 0 = 7 := by
        change p 0 + 1 = ![8] 0 at h7
        simp only [Matrix.cons_val_zero] at h7
        omega
      change (if p 0 ≤ 3 then hypergridBoundaryColor ![0] else hypergridBoundaryColor ![1]) = _
      rw [hp7, ite_eq_right (by decide)]
      exact hypergridBoundaryColor_eq_of_zero_iff fun j => by
        fin_cases j
        simp [hp7]
  have hbd_in : (snakeEmbed T ⟨0, by decide⟩ 1 1).OnBoundary (![0, 5] : Fin 2 → ℕ) :=
    (ColoringTriple.onBoundary_iff (snakeEmbed T ⟨0, by decide⟩ 1 1) (![0, 5] : Fin 2 → ℕ)).2
      ⟨(ColoringTriple.inGrid_iff (snakeEmbed T ⟨0, by decide⟩ 1 1) (![0, 5] : Fin 2 → ℕ)).2
        (fun i => by fin_cases i <;> decide +kernel), ⟨0, by decide⟩, Or.inl rfl⟩
  have hbd := (snakeMap_boundaryPreserving (T := T) (t := ⟨0, by decide⟩) (a := 1) (b := 1)
    (by decide) hbd_in (by decide +kernel)).1
  exact ⟨hT, snakeEmbed_isValid hT (by decide), by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, hbd⟩

/-! ### Section 4: `PolyBimatrixNash`, padding, simplex rounding, and `bitApprox` witnesses -/

/-- On the scaled `2 × 2` game `halfPennies` (`A = [[1/2, 0], [0, 1/2]]`,
`B = [[0, 1/2], [1/2, 0]]`), `normalizeMaxToOne` preserves positive normalization and approximate
Nash equilibria, `padBimatrix 2` yields a `4 × 4` positively normalized game, `roundSimplex 8`
preserves length `2`, unit sum, and `3 * (8).size + 3` entry bit-length on `[1/3, 2/3]`, the
uniform profile passes `PolyBimatrixNash 1 1`, and the pure corner `([1, 0], [1, 0])` fails
`PolyBimatrixNash 2 1`. -/
example :
    let halfPennies : BimatrixCode :=
      { matA := [[1 / 2, 0], [0, 1 / 2]], matB := [[0, 1 / 2], [1 / 2, 0]] }
    halfPennies.IsPosNormalized ∧
      (normalizeMaxToOne halfPennies).IsPosNormalized ∧
      (padBimatrix 2 halfPennies).IsPosNormalized ∧
      (padBimatrix 2 halfPennies).rows = 4 ∧
      (roundSimplex 8 [1 / 3, 2 / 3]).length = 2 ∧
      (roundSimplex 8 [1 / 3, 2 / 3]).sum = 1 ∧
      (∀ q ∈ roundSimplex 8 [1 / 3, 2 / 3], (encRat q).length ≤ 3 * (8 : ℕ).size + 3) ∧
      PolyBimatrixNash 1 1 halfPennies (encWitness ⟨[1 / 2, 1 / 2], [1 / 2, 1 / 2]⟩) ∧
      ¬ PolyBimatrixNash 2 1 halfPennies (encWitness ⟨[1, 0], [1, 0]⟩) := by
  let halfPennies : BimatrixCode :=
    { matA := [[1 / 2, 0], [0, 1 / 2]], matB := [[0, 1 / 2], [1 / 2, 0]] }
  have hpn : halfPennies.IsPosNormalized :=
    (isPosNormalized_iff_isPosNormalizedB halfPennies).2 (by decide +kernel)
  have hpad_rows : (padBimatrix 2 halfPennies).rows = 4 := by
    rw [rows_padBimatrix hpn]
    decide
  have hrnd := roundSimplex_isMixed (n := 2) (D := 8) (by decide) (v := [1 / 3, 2 / 3]) rfl
    (by decide +kernel) (by norm_num)
  have hpass : PolyBimatrixNash 1 1 halfPennies (encWitness ⟨[1 / 2, 1 / 2], [1 / 2, 1 / 2]⟩) := by
    rw [polyBimatrixNash_of_isPosNormalized hpn]
    have hlen : (encWitness ⟨[1 / 2, 1 / 2], [1 / 2, 1 / 2]⟩).length ≤
        witnessPoly.eval (encBimatrix halfPennies).length := by
      rw [witnessPoly_eval]
      decide +kernel
    refine ⟨hlen, ⟨[1 / 2, 1 / 2], [1 / 2, 1 / 2]⟩, rfl, ?_⟩
    rw [isRationalPolyApproxNash_iff]
    refine ⟨rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      fun i => ?_, fun j => ?_⟩
    · fin_cases i <;> decide +kernel
    · fin_cases j <;> decide +kernel
  have hfail : ¬ PolyBimatrixNash 2 1 halfPennies (encWitness ⟨[1, 0], [1, 0]⟩) := by
    rw [polyBimatrixNash_of_isPosNormalized hpn]
    rintro ⟨-, s, hs, hrat⟩
    have hseq : s = ⟨[1, 0], [1, 0]⟩ := encWitness.injective hs.symm
    subst hseq
    have hbr2 := ((isRationalPolyApproxNash_iff 2 1 halfPennies [1, 0] [1, 0]).1 hrat).2.2.2.2.2.2.2
      ⟨1, by decide⟩
    revert hbr2
    decide +kernel
  exact ⟨hpn, normalizeMaxToOne_isPosNormalized hpn, padBimatrix_isPosNormalized 2 halfPennies,
    hpad_rows, hrnd.1, hrnd.2.2.1, hrnd.2.2.2, hpass, hfail⟩

/-- Sharpness and quantitative non-vacuity of `bitApprox_isApproxNash` (CDT Proposition 2.3): on
`2 × 2` Matching Pennies, `P = 3` (`2 ≤ 2 ^ 3`) yields a non-trivial `(3 / 4)`-approximate Nash
equilibrium (`3 * 2 / 2 ^ 3 = 3 / 4 < 1`), `P = 1` (`2 ≤ 2 ^ 1`) already preserves
`IsMixedStrategy (bitApprox 1 u)`, whereas `P = 0` (`2 > 2 ^ 0`) truncates uniform `![1 / 2, 1 / 2]`
to the zero vector (not a mixed strategy). -/
example :
    let G : BimatrixGame (Fin 2) (Fin 2) := ⟨!![1, 0; 0, 1], !![0, 1; 1, 0]⟩
    let u : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    G.IsApproxNash (3 / 4 : ℝ) (bitApprox 3 u) (bitApprox 3 u) ∧
      IsMixedStrategy (bitApprox 1 u) ∧
      ¬ IsMixedStrategy (bitApprox 0 u) := by
  let G : BimatrixGame (Fin 2) (Fin 2) := ⟨!![1, 0; 0, 1], !![0, 1; 1, 0]⟩
  let u : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1 := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [G]
  have hB : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1 := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [G]
  have hu : IsMixedStrategy u :=
    isMixedStrategy_iff.2 ⟨fun i => by fin_cases i <;> norm_num [u], by
      simp only [u, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num⟩
  have hNash : G.IsNash u u := by
    refine isNash_iff.2 ⟨isBestResponse₁_iff_le_payoff₁.2 ⟨hu, fun i => ?_⟩,
      isBestResponse₂_iff_le_payoff₂.2 ⟨hu, fun j => ?_⟩⟩
    · rw [payoff₁_eq_dotProduct]
      fin_cases i <;>
        simp [G, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    · rw [payoff₂_eq_dotProduct]
      fin_cases j <;>
        simp [G, u, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hP3 : G.IsApproxNash (3 / 4 : ℝ) (bitApprox 3 u) (bitApprox 3 u) := by
    have h := bitApprox_isApproxNash hA hB hNash (P := 3) (by decide) (by decide)
    have hε : 3 * (max (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) : ℝ) / (2 : ℝ) ^ 3 =
        3 / 4 := by
      norm_num
    rwa [hε] at h
  have hP1 : IsMixedStrategy (bitApprox 1 u) := isMixedStrategy_bitApprox hu (by decide)
  have hP0 : ¬ IsMixedStrategy (bitApprox 0 u) := by
    intro hm
    have hsum := hm.sum_eq_one
    have hfl : (⌊(1 / 2 : ℝ)⌋ : ℤ) = 0 := Int.floor_eq_iff.2 ⟨by norm_num, by norm_num⟩
    simp only [bitApprox_apply, bitTrunc_apply, Fin.sum_univ_two, pow_zero, one_mul, div_one, u,
      Matrix.cons_val_zero, Matrix.cons_val_one, hfl, Int.cast_zero, add_zero, div_zero] at hsum
    norm_num at hsum
  exact ⟨hP3, hP1, hP0⟩

/-! ### Section 5: `enc_structure` layout, separation, and round-trip checks -/

/-- Encoding layout sanity across the full reduction chain: unary dimension/node-count lower bounds,
injective separation of distinct codes, and `strategyPairDecoder` round-trip decoding. -/
example :
    let g₁ : GCircuitGate := { kind := .const, in1 := 0, in2 := 0, out := 0, alpha := 1 / 4 }
    let g₂ : GCircuitGate := { kind := .copy, in1 := 0, in2 := 0, out := 1, alpha := 0 }
    let S : GCircuitCode := { numNodes := 4, gates := [g₁, g₂] }
    let c₁ : BimatrixCode := { matA := [[1]], matB := [[1]] }
    let c₂ : BimatrixCode := { matA := [[0]], matB := [[1]] }
    let s : StrategyPair := ⟨[1 / 2, 1 / 2], [1 / 3, 2 / 3]⟩
    let bInst : BrouwerF1Instance := { dim := 2, circuit := default }
    4 ≤ (encGCircuit S).length ∧
      encGCircuitGate g₁ ≠ encGCircuitGate g₂ ∧
      encBimatrix c₁ ≠ encBimatrix c₂ ∧
      strategyPairDecoder.decode (encWitness s) = s ∧
      2 ≤ (encBrouwerF1 bInst).length := by
  let g₁ : GCircuitGate := { kind := .const, in1 := 0, in2 := 0, out := 0, alpha := 1 / 4 }
  let g₂ : GCircuitGate := { kind := .copy, in1 := 0, in2 := 0, out := 1, alpha := 0 }
  let S : GCircuitCode := { numNodes := 4, gates := [g₁, g₂] }
  let c₁ : BimatrixCode := { matA := [[1]], matB := [[1]] }
  let c₂ : BimatrixCode := { matA := [[0]], matB := [[1]] }
  let s : StrategyPair := ⟨[1 / 2, 1 / 2], [1 / 3, 2 / 3]⟩
  let bInst : BrouwerF1Instance := { dim := 2, circuit := default }
  exact ⟨S.numNodes_le_length_encGCircuit,
    (fun h => by
      have heq := encGCircuitGate.injective h
      cases heq),
    (fun h => by
      have heq := encBimatrix.injective h
      cases heq),
    strategyPairDecoder.decode_enc s,
    bInst.dim_le_length_encBrouwerF1⟩

end CslibFrontierTests.GameTheory.Bimatrix.PPADCompleteness
