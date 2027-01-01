/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Brouwer.SnakeEmbedding
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Sperner
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.SpernerHardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FinCases

/-!
# `PPAD`-hardness of high-dimensional discrete Brouwer (`BrouwerF1`)

This module proves that `BrouwerF1` (the `d`-dimensional discrete Brouwer problem on `[0, 7]^d`,
`f₁ = 3`) is `PPAD`-hard (`BrouwerF1_searchHard`) by reducing `Sperner2D` to `BrouwerF1`
(`Sperner2D_searchReducible_BrouwerF1`) following Section 7.2 and Theorem 4.6 of [ChenDengTeng2009]:

1. **2D refinement (`refineCoord`, `refinedTriple`):** Refines `[0, 2^m]^2` to `[0, 2^(m+1)]^2`,
   enforcing `3 ≤ dims i` at `m = 0`, preserving `hypergridBoundaryColor`, making odd-row squares
   2-colored, and mapping even-row squares to `GridTriangle`s.
2. **Closed-form `b = 1` schedule (`scheduleDim`, `foldedTriple`):** Pads both sides to
   `3^(m+1) + 5`, runs `m + 1` snake rounds (`a = 3^(m - j)`) on each side (padding `7 → 8`), pads
   shrunk sides `6 → 8`, and appends `4` length-`8` sides to reach `[0, 7]^(2 * m + 8)`.
3. **Single-pass evaluation and pullback (`foldEval`, `extractSperner2D`):** `foldEval` traces a
   query backward in one polynomial-time `List.foldl` (calling `inst.circuit` at most once) for
   `exists_uniformCircuitCodes`, and `extractSperner2D` pulls back a witness to `Sperner2D`.

## Main definitions

* `Cslib.Complexity.Brouwer.refineCoord`, `refinedColor`, `refinedTriple`, `extractTriangle2D`,
  `scheduleDim`, `foldedTriple`, `foldEval`, `pullbackSimplex`, `extractSperner2D`.

## Main results

* `Cslib.Complexity.Brouwer.hypergridBoundaryColor_fin2`, `refinedTriple_isValid`,
  `refinedTriple_extractTriangle2D`, `foldedTriple_spec`, `foldedTriple_d`, `foldedTriple_dims`,
  `foldEval_eq_encodeColorBits`, `foldEval_polytime`, `pullbackSimplex_spec`,
  `extractSperner2D_spec`, `extractSperner2D_polytime`.
* `Cslib.Complexity.Sperner2D_searchReducible_BrouwerF1`, `BrouwerF1_searchHard`
  ([ChenDengTeng2009], Theorem 4.6 for `f₁ = 3`, `PPAD`-hardness direction).

## References

* [X. Chen, X. Deng, and S.-H. Teng, *Settling the Complexity of Computing Two-Player Nash
  Equilibria*][ChenDengTeng2009], Section 4.1 (Theorem 4.6) and Section 7.2 (Figures 8-9).
* [X. Chen and X. Deng, *On the complexity of 2D discrete fixed point problem*][ChenDeng2006]
  (via `Sperner2D_searchHard`).
* Reuses in-repo list-lookup (`Foundations.Data.List.Lookup`), `enc_len` (`Tactic.EncLen`), and
  multi-tape polynomial-time (`PolyTime.Nat.BinaryOrder` and related) infrastructure authored by
  Christian Reitwiessner, Erik Demaine, Karn Seth, and Samuel Schlesinger, and Mathlib's
  `fin_cases` tactic (`Mathlib.Tactic.FinCases`) authored by Kim Morrison and Hanting Zhang.
-/

public section

namespace Cslib.Complexity

open Cslib.BitString Cslib.Circuits.Boolean Cslib.Sperner Cslib.Sperner.GridTriangle
open Turing.MultiTapeTM ComputableInPolyTime

namespace Brouwer

/-! ### 2D triangulation refinement bridge (`Sperner2D` to 2D `ColoringTriple`) -/

/-- On two-dimensional grid points, `hypergridBoundaryColor` coincides with
`Cslib.Sperner.boundaryColor`. -/
theorem hypergridBoundaryColor_fin2 (p : Fin 2 → ℕ) :
    hypergridBoundaryColor p = boundaryColor (p 0, p 1) := by
  by_cases h1 : p 1 = 0 <;> by_cases h0 : p 0 = 0 <;>
    simp [hypergridBoundaryColor, boundaryColor, Fin.last, Fin.init, h1, h0]

/-- `2 × 2` refinement map from `[0, 2^(m+1)]^2` to `[0, 2^m]^2` aligning even-row unit squares with
the upper and lower `GridTriangle`s of the main-diagonal triangulation. -/
@[expose] def refineCoord (u v : ℕ) : ℕ × ℕ := (u / 2 + (u % 2) * (v % 2), (v + 1) / 2)

/-- Refined 2D coloring on `[0, 2^(m+1)]^2`: `boundaryColor` on the outer boundary and
`Sperner2D.color inst ∘ refineCoord` in the interior. -/
@[expose] def refinedColor (inst : Sperner2DInstance) (u v : ℕ) : Fin 3 :=
  let M := 2 ^ (inst.gridExp + 1)
  if u = 0 ∨ v = 0 ∨ u = M ∨ v = M then boundaryColor (u, v)
  else Sperner2D.color inst (refineCoord u v)

/-- The valid 2D `ColoringTriple` on `[0, 2^(m+1)]^2` induced by a `Sperner2DInstance`. -/
@[expose] def refinedTriple (inst : Sperner2DInstance) : ColoringTriple where
  d := 2
  dims := fun _ => 2 ^ (inst.gridExp + 1) + 1
  color := fun p => refinedColor inst (p 0) (p 1)

@[simp, scoped grind =] theorem refinedTriple_d (inst : Sperner2DInstance) :
    (refinedTriple inst).d = 2 := rfl

@[simp, scoped grind =] theorem refinedTriple_dims (inst : Sperner2DInstance) (i : Fin 2) :
    (refinedTriple inst).dims i = 2 ^ (inst.gridExp + 1) + 1 := rfl

/-- Every side length of `refinedTriple inst` is at least `3` (even when `inst.gridExp = 0`). -/
theorem refinedTriple_dims_ge_three (inst : Sperner2DInstance) (i : Fin 2) :
    3 ≤ (refinedTriple inst).dims i := by
  have h1 : 1 ≤ 2 ^ inst.gridExp := Nat.one_le_two_pow
  simp only [refinedTriple_dims, Nat.pow_succ]
  omega

/-- `refinedTriple inst` is a valid 2D `ColoringTriple`. -/
theorem refinedTriple_isValid (inst : Sperner2DInstance) : (refinedTriple inst).IsValid := by
  rw [ColoringTriple.isValid_iff]
  refine ⟨fun i => (by omega : 2 ≤ 3).trans (refinedTriple_dims_ge_three inst i), ?_⟩
  change ∀ p : Fin 2 → ℕ, (refinedTriple inst).OnBoundary p →
    refinedColor inst (p 0) (p 1) = hypergridBoundaryColor p
  intro p hp
  obtain ⟨-, i, hi⟩ := (ColoringTriple.onBoundary_iff (refinedTriple inst) p).mp hp
  have hb : p 0 = 0 ∨ p 1 = 0 ∨ p 0 = 2 ^ (inst.gridExp + 1) ∨ p 1 = 2 ^ (inst.gridExp + 1) := by
    fin_cases i <;> rcases hi with h | h <;> dsimp [refinedTriple] at h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  rw [refinedColor, ite_eq_left hb, hypergridBoundaryColor_fin2]

/-- `refinedColor` equals `Sperner2D.color ∘ refineCoord` everywhere except at `(1, 2^(m+1))`,
where it equals `0`. -/
theorem refinedColor_eq (inst : Sperner2DInstance) (u v : ℕ) :
    refinedColor inst u v =
      if u = 1 ∧ v = 2 ^ (inst.gridExp + 1) then 0
      else Sperner2D.color inst (refineCoord u v) := by
  have hN : 1 ≤ 2 ^ inst.gridExp := Nat.one_le_two_pow
  have hM : 2 ^ (inst.gridExp + 1) = 2 * 2 ^ inst.gridExp := by simp [Nat.pow_succ, Nat.mul_comm]
  unfold refinedColor
  by_cases hbd : u = 0 ∨ v = 0 ∨ u = 2 ^ (inst.gridExp + 1) ∨ v = 2 ^ (inst.gridExp + 1)
  · rw [ite_eq_left hbd]
    by_cases hex : u = 1 ∧ v = 2 ^ (inst.gridExp + 1)
    · rw [ite_eq_left hex, hex.1, hex.2]
      simp [boundaryColor]
    · rw [ite_eq_right hex]
      unfold Sperner2D.color refineCoord
      rcases hbd with rfl | rfl | rfl | rfl
      · by_cases hv0 : v = 0 <;> simp [boundaryColor, hv0, show v ≠ 0 → (v + 1) / 2 ≠ 0 by omega]
      · simp [boundaryColor]
      · by_cases hv0 : v = 0 <;> simp [boundaryColor, hv0,
          show 2 ^ (inst.gridExp + 1) / 2 = 2 ^ inst.gridExp by omega,
          show 2 ^ (inst.gridExp + 1) % 2 = 0 by omega, show v ≠ 0 → (v + 1) / 2 ≠ 0 by omega]
      · by_cases hu0 : u = 0 <;> simp [boundaryColor, hu0,
          show (2 ^ (inst.gridExp + 1) + 1) / 2 = 2 ^ inst.gridExp by omega,
          show 2 ^ (inst.gridExp + 1) % 2 = 0 by omega, show u ≠ 0 → u / 2 ≠ 0 by omega]
  · rw [ite_eq_right hbd, ite_eq_right (fun hex => hbd (Or.inr (Or.inr (Or.inr hex.2))))]

/-- On any odd-row unit square `[u, u + 1] × [v, v + 1]`, every corner receives one of at most
two colors. -/
theorem refinedColor_odd_row_two_colors (inst : Sperner2DInstance) {u v a b : ℕ}
    (hvodd : v % 2 = 1) (ha : a = u ∨ a = u + 1) (hb : b = v ∨ b = v + 1) :
    refinedColor inst a b = Sperner2D.color inst (u / 2, (v + 1) / 2) ∨
      refinedColor inst a b = Sperner2D.color inst (u / 2 + 1, (v + 1) / 2) := by
  have hN : 1 ≤ 2 ^ inst.gridExp := Nat.one_le_two_pow
  have hM : 2 ^ (inst.gridExp + 1) = 2 * 2 ^ inst.gridExp := by simp [Nat.pow_succ, Nat.mul_comm]
  rw [refinedColor_eq]
  by_cases hex : a = 1 ∧ b = 2 ^ (inst.gridExp + 1)
  · rw [ite_eq_left hex]
    right
    rw [show u / 2 + 1 = 1 by omega, show (v + 1) / 2 = 2 ^ inst.gridExp by omega,
      Sperner2D.color, ite_eq_left (Or.inr (Or.inr (Or.inr rfl)))]
    simp [boundaryColor]
  · rw [ite_eq_right hex]
    rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
    · rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;>
        simp only [refineCoord, hu0, hvodd, show (u + 1) % 2 = 1 by omega,
          show (v + 1) % 2 = 0 by omega, Nat.zero_mul, Nat.one_mul, Nat.mul_zero, Nat.add_zero,
          show (u + 1) / 2 = u / 2 by omega, show (v + 1 + 1) / 2 = (v + 1) / 2 by omega] <;>
        simp
    · rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;>
        simp only [refineCoord, hu1, hvodd, show (u + 1) % 2 = 0 by omega,
          show (v + 1) % 2 = 0 by omega, Nat.zero_mul, Nat.one_mul, Nat.mul_zero, Nat.add_zero,
          show (u + 1) / 2 = u / 2 + 1 by omega, show (v + 1 + 1) / 2 = (v + 1) / 2 by omega] <;>
        simp

/-- Extract a `GridTriangle` of `[0, 2^m]^2` from a 2D indexed simplex of `refinedTriple`. -/
@[expose] def extractTriangle2D (q : Fin 3 → Fin 2 → ℕ) : GridTriangle :=
  let u := min (q 0 0) (min (q 1 0) (q 2 0))
  let v := min (q 0 1) (min (q 1 1) (q 2 1))
  ⟨decide (u % 2 = 1), u / 2, v / 2⟩

/-- Every corner of an even-row unit square `[u, u + 1] × [v, v + 1]` maps under `refineCoord` to a
corner of the corresponding `GridTriangle`. -/
theorem refineCoord_mem_corners {u v a b : ℕ} (hv : v % 2 = 0)
    (ha : a = u ∨ a = u + 1) (hb : b = v ∨ b = v + 1) :
    ∃ k : Fin 3, (⟨decide (u % 2 = 1), u / 2, v / 2⟩ : GridTriangle).corner k =
      refineCoord a b := by
  have hv1 : (v + 1) % 2 = 1 := by omega
  rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
  · have hdec : decide (u % 2 = 1) = false := by simp [hu0]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb, hdec] <;>
      simp only [refineCoord, hu0, hv, hv1, show (u + 1) % 2 = 1 by omega, Nat.zero_mul,
        Nat.mul_zero, Nat.one_mul, Nat.add_zero, show (u + 1) / 2 = u / 2 by omega,
        show (v + 1) / 2 = v / 2 by omega, show (v + 1 + 1) / 2 = v / 2 + 1 by omega]
    · exact ⟨0, by simp [corner]⟩
    · exact ⟨2, by simp [corner]⟩
    · exact ⟨0, by simp [corner]⟩
    · exact ⟨1, by simp [corner]⟩
  · have hdec : decide (u % 2 = 1) = true := by simp [hu1]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb, hdec] <;>
      simp only [refineCoord, hu1, hv, hv1, show (u + 1) % 2 = 0 by omega, Nat.zero_mul,
        Nat.mul_zero, Nat.one_mul, Nat.add_zero, show (u + 1) / 2 = u / 2 + 1 by omega,
        show (v + 1) / 2 = v / 2 by omega, show (v + 1 + 1) / 2 = v / 2 + 1 by omega]
    · exact ⟨0, by simp [corner]⟩
    · exact ⟨2, by simp [corner]⟩
    · exact ⟨1, by simp [corner]⟩
    · exact ⟨2, by simp [corner]⟩

/-- Every 2D color-indexed panchromatic simplex of `refinedTriple inst` yields an in-grid
trichromatic `GridTriangle` of `Sperner2D.color inst`. -/
theorem refinedTriple_extractTriangle2D {inst : Sperner2DInstance} {q : Fin 3 → Fin 2 → ℕ}
    (hq : (refinedTriple inst).IsIndexedSimplex q) :
    InGrid (2 ^ inst.gridExp) (2 ^ inst.gridExp) (extractTriangle2D q) ∧
      Trichromatic (Sperner2D.color inst) (extractTriangle2D q) := by
  obtain ⟨hqgrid, hqcol, hqadj⟩ :=
    (ColoringTriple.isIndexedSimplex_iff (refinedTriple inst) q).mp hq
  dsimp only [refinedTriple] at hqgrid hqcol hqadj
  set M := 2 ^ (inst.gridExp + 1)
  set u := min (q 0 0) (min (q 1 0) (q 2 0))
  set v := min (q 0 1) (min (q 1 1) (q 2 1))
  have hN : 1 ≤ 2 ^ inst.gridExp := Nat.one_le_two_pow
  have hM : M = 2 * 2 ^ inst.gridExp := by simp [M, Nat.pow_succ, Nat.mul_comm]
  have hqM (c : Fin 3) : q c 0 ≤ M ∧ q c 1 ≤ M := by
    have hg : ∀ i : Fin 2, q c i < M + 1 := (ColoringTriple.inGrid_iff _ _).mp (hqgrid c)
    exact ⟨Nat.le_of_lt_succ (hg 0), Nat.le_of_lt_succ (hg 1)⟩
  have hbox (c : Fin 3) : (q c 0 = u ∨ q c 0 = u + 1) ∧ (q c 1 = v ∨ q c 1 = v + 1) := by
    have h00 := hqadj c 0 0
    have h10 := hqadj c 1 0
    have h20 := hqadj c 2 0
    have h01 := hqadj c 0 1
    have h11 := hqadj c 1 1
    have h21 := hqadj c 2 1
    fin_cases c <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h00 h10 h20 h01 h11 h21 ⊢ <;>
      exact ⟨by omega, by omega⟩
  have hu_lt : u < M := by
    by_contra hge
    obtain ⟨hq1le, -⟩ := hqM 1
    obtain ⟨hq1b, -⟩ := hbox 1
    have hq1 : q 1 0 = M := by omega
    have hc1 := hqcol 1
    rw [refinedColor, ite_eq_left (Or.inr (Or.inr (Or.inl hq1))), boundaryColor, hq1,
      ite_eq_right (show M ≠ 0 by omega)] at hc1
    split_ifs at hc1 <;> exact absurd hc1 (by decide)
  have hv_lt : v < M := by
    by_contra hge
    obtain ⟨-, hq2le⟩ := hqM 2
    obtain ⟨-, hq2b⟩ := hbox 2
    have hq2 : q 2 1 = M := by omega
    have hc2 := hqcol 2
    rw [refinedColor, ite_eq_left (Or.inr (Or.inr (Or.inr hq2))), boundaryColor, hq2,
      ite_eq_right (show M ≠ 0 by omega)] at hc2
    split_ifs at hc2 <;> exact absurd hc2 (by decide)
  have hv_even : v % 2 = 0 := by
    by_contra hodd
    have htwo (c : Fin 3) :=
      hqcol c ▸ refinedColor_odd_row_two_colors inst (by omega) (hbox c).1 (hbox c).2
    rcases htwo 0 with h0 | h0 <;> rcases htwo 1 with h1 | h1 <;> rcases htwo 2 with h2 | h2 <;>
      first
      | exact absurd (h0.trans h1.symm) (by decide)
      | exact absurd (h0.trans h2.symm) (by decide)
      | exact absurd (h1.trans h2.symm) (by decide)
  refine ⟨⟨show u / 2 < 2 ^ inst.gridExp by omega, show v / 2 < 2 ^ inst.gridExp by omega⟩,
    Finite.injective_iff_surjective.mpr fun c => ?_⟩
  have hc := hqcol c
  have hcb := (hbox c).2
  have hlt1 : q c 1 < M := by omega
  rw [refinedColor_eq, ite_eq_right (fun h => Nat.ne_of_lt hlt1 h.2)] at hc
  obtain ⟨k, hk⟩ := refineCoord_mem_corners hv_even (hbox c).1 (hbox c).2
  refine ⟨k, ?_⟩
  change Sperner2D.color inst ((⟨decide (u % 2 = 1), u / 2, v / 2⟩ : GridTriangle).corner k) = c
  rwa [hk]

/-! ### Closed-form `b = 1` snake-embedding reduction schedule -/

/-- Target dimension `2 * m + 8` of the `BrouwerF1` instance for `Sperner2D` grid exponent `m`. -/
@[expose] def scheduleDim (m : ℕ) : ℕ := 2 * m + 8

private inductive FoldKind | padDim | addDim | snakeEmbed deriving DecidableEq, Repr

private instance : FinEnum FoldKind :=
  FinEnum.ofList [.padDim, .addDim, .snakeEmbed] fun k => by cases k <;> simp

private structure FoldStep where
  kind : FoldKind
  coord : ℕ
  param : ℕ
  target : ℕ
  inDim : ℕ
  outDims : List ℕ
  deriving DecidableEq

private enc_structure encFoldStep : FoldStep where
  kind : (encFinEnum FoldKind),
  coord : encUnary,
  param : encNat,
  target : encNat,
  inDim : encUnary,
  outDims : (encList encNat)

private def applyStep (T : ColoringTriple) (s : FoldStep) : ColoringTriple :=
  match s.kind with
  | .padDim => if h : s.coord < T.d then padDim T ⟨s.coord, h⟩ s.target else T
  | .addDim => addDim T s.target
  | .snakeEmbed => if h : s.coord < T.d then snakeEmbed T ⟨s.coord, h⟩ s.param 1 else T

private def foldTriple : ColoringTriple → List FoldStep → ColoringTriple
  | T, [] => T
  | T, s :: rest => foldTriple (applyStep T s) rest

private def StepValidDims (dims : List ℕ) (s : FoldStep) : Prop :=
  s.inDim = dims.length ∧
  match s.kind with
  | .padDim => s.coord < dims.length ∧ dims.getD s.coord 0 = s.param ∧ s.param ≤ s.target ∧
      s.outDims = dims.set s.coord s.target
  | .addDim => 3 ≤ s.target ∧ s.outDims = dims ++ [s.target]
  | .snakeEmbed => s.coord < dims.length ∧
      dims.getD s.coord 0 = 3 * s.param + 5 ∧
      s.outDims = (dims.set s.coord (s.param + 5)) ++ [7]

private def StepsValidDims : List ℕ → List FoldStep → List ℕ → Prop
  | dims, [], outDims => dims = outDims
  | dims, s :: rest, outDims => StepValidDims dims s ∧ StepsValidDims s.outDims rest outDims

private theorem stepsValidDims_append {d1 d2 d3 : List ℕ} {l1 l2 : List FoldStep}
    (h1 : StepsValidDims d1 l1 d2) (h2 : StepsValidDims d2 l2 d3) :
    StepsValidDims d1 (l1 ++ l2) d3 := by
  induction l1 generalizing d1 with
  | nil => exact h1 ▸ h2
  | cons s rest ih => exact ⟨h1.1, ih h1.2⟩

private theorem list_ofFn_snoc {d : ℕ} (f : Fin d → ℕ) (v : ℕ) :
    List.ofFn (Fin.snoc (α := fun _ => ℕ) f v) = List.ofFn f ++ [v] := by
  rw [List.ofFn_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]

private theorem take_ofFn_init {d : ℕ} (p : Fin (d + 1) → ℕ) :
    (List.ofFn p).take d = List.ofFn (Fin.init p) :=
  List.ext_getElem (by simp) fun _ _ _ => by
    simp only [List.getElem_take, List.getElem_ofFn, Fin.init]
    rfl

private theorem applyStep_spec {T : ColoringTriple} {dims : List ℕ} {s : FoldStep}
    (hT : T.IsValid) (h3 : ∀ i, 3 ≤ T.dims i) (hdims : List.ofFn T.dims = dims)
    (hs : StepValidDims dims s) :
    (applyStep T s).IsValid ∧ (∀ i, 3 ≤ (applyStep T s).dims i) ∧
      List.ofFn (applyStep T s).dims = s.outDims := by
  have hd : dims.length = T.d := by rw [← hdims, List.length_ofFn]
  rcases s with ⟨kind, coord, param, target, inDim, outDims⟩
  dsimp only [StepValidDims] at hs
  cases kind with
  | padDim =>
    obtain ⟨_, hlt, hget, hle, hout⟩ := hs
    have hlt' : coord < T.d := by omega
    have hTd : T.dims ⟨coord, hlt'⟩ = param := by
      rwa [← hdims, List.getD_ofFn_of_lt T.dims hlt' 0] at hget
    have happ : applyStep T ⟨.padDim, coord, param, target, inDim, outDims⟩ =
        padDim T ⟨coord, hlt'⟩ target := by
      simp only [applyStep, dite_eq_left hlt']
    rw [happ]
    have h2t : 2 ≤ target := by
      have := h3 ⟨coord, hlt'⟩
      omega
    refine ⟨padDim_isValid hT ⟨coord, hlt'⟩ h2t, ?_, ?_⟩
    · change ∀ i : Fin T.d, 3 ≤ Function.update T.dims ⟨coord, hlt'⟩ target i
      intro i
      by_cases hi : i = ⟨coord, hlt'⟩
      · rw [hi, Function.update_self]
        have := h3 ⟨coord, hlt'⟩
        omega
      · rw [Function.update_of_ne hi]
        exact h3 i
    · change List.ofFn (Function.update T.dims ⟨coord, hlt'⟩ target) = outDims
      rw [← List.set_ofFn, hdims, hout]
  | addDim =>
    obtain ⟨_, h3t, hout⟩ := hs
    dsimp only [applyStep]
    refine ⟨addDim_isValid hT (by omega), ?_, ?_⟩
    · change ∀ i : Fin (T.d + 1), 3 ≤ Fin.snoc (α := fun _ => ℕ) T.dims target i
      exact Fin.lastCases (by simpa using h3t) (fun j => by simpa using h3 j)
    · change List.ofFn (Fin.snoc (α := fun _ => ℕ) T.dims target) = outDims
      rw [list_ofFn_snoc, hdims, hout]
  | snakeEmbed =>
    obtain ⟨_, hlt, hget, hout⟩ := hs
    have hlt' : coord < T.d := by omega
    have hTd : T.dims ⟨coord, hlt'⟩ = param * (2 * 1 + 1) + 5 := by
      rw [← hdims, List.getD_ofFn_of_lt T.dims hlt' 0] at hget
      omega
    have happ : applyStep T ⟨.snakeEmbed, coord, param, target, inDim, outDims⟩ =
        snakeEmbed T ⟨coord, hlt'⟩ param 1 := by
      simp only [applyStep, dite_eq_left hlt']
    rw [happ]
    refine ⟨snakeEmbed_isValid hT hTd, ?_, ?_⟩
    · change ∀ i : Fin (T.d + 1), 3 ≤ snakeDims T.dims ⟨coord, hlt'⟩ param 1 i
      refine Fin.lastCases (by simp) fun j => ?_
      by_cases hjt : j = ⟨coord, hlt'⟩
      · rw [hjt, snakeDims_castSucc_self]
        omega
      · rw [snakeDims_castSucc_of_ne _ hjt]
        exact h3 j
    · change List.ofFn (snakeDims T.dims ⟨coord, hlt'⟩ param 1) = outDims
      rw [snakeDims, list_ofFn_snoc, ← List.set_ofFn, hdims, hout]

private theorem foldTriple_spec {T : ColoringTriple} {dims outDims : List ℕ} {steps : List FoldStep}
    (hT : T.IsValid) (h3 : ∀ i, 3 ≤ T.dims i) (hdims : List.ofFn T.dims = dims)
    (hval : StepsValidDims dims steps outDims) :
    (foldTriple T steps).IsValid ∧ (∀ i, 3 ≤ (foldTriple T steps).dims i) ∧
      List.ofFn (foldTriple T steps).dims = outDims := by
  induction steps generalizing T dims with
  | nil => exact ⟨hT, h3, hdims.trans hval⟩
  | cons s rest ih =>
    obtain ⟨hT', h3', hdims'⟩ := applyStep_spec hT h3 hdims hval.1
    exact ih hT' h3' hdims' hval.2

private def buildSchedule (m : ℕ) : List FoldStep :=
  let R0 := 2 ^ (m + 1) + 1
  let P := 3 ^ (m + 1) + 5
  [⟨.padDim, 0, R0, P, 2, [P, R0]⟩, ⟨.padDim, 1, R0, P, 2, [P, P]⟩] ++
  ((List.range (m + 1)).flatMap fun j =>
    let a := 3 ^ (m - j)
    [⟨.snakeEmbed, 0, a, 0, 2 + j, [a + 5, P] ++ List.replicate j 8 ++ [7]⟩,
     ⟨.padDim, 2 + j, 7, 8, 3 + j, [a + 5, P] ++ List.replicate (j + 1) 8⟩]) ++
  [⟨.padDim, 0, 6, 8, m + 3, [8, P] ++ List.replicate (m + 1) 8⟩] ++
  ((List.range (m + 1)).flatMap fun j =>
    let a := 3 ^ (m - j)
    [⟨.snakeEmbed, 1, a, 0, m + 3 + j, [8, a + 5] ++ List.replicate (m + 1 + j) 8 ++ [7]⟩,
     ⟨.padDim, m + 3 + j, 7, 8, m + 4 + j, [8, a + 5] ++ List.replicate (m + 2 + j) 8⟩]) ++
  [⟨.padDim, 1, 6, 8, 2 * m + 4, List.replicate (2 * m + 4) 8⟩] ++
  ((List.range 4).map fun j => ⟨.addDim, 0, 0, 8, 2 * m + 4 + j, List.replicate (2 * m + 5 + j) 8⟩)

private theorem length_pair_rep (a b n : ℕ) : ([a, b] ++ List.replicate n 8).length = n + 2 := by
  simp

private theorem length_pair_rep_one (a b n x : ℕ) :
    ([a, b] ++ List.replicate n 8 ++ [x]).length = n + 3 := by simp

private theorem shrink0_valid (m k : ℕ) (hk : k ≤ m + 1) :
    let P := 3 ^ (m + 1) + 5
    StepsValidDims ([P, P])
      ((List.range k).flatMap fun j =>
        let a := 3 ^ (m - j)
        [⟨.snakeEmbed, 0, a, 0, 2 + j, [a + 5, P] ++ List.replicate j 8 ++ [7]⟩,
         ⟨.padDim, 2 + j, 7, 8, 3 + j, [a + 5, P] ++ List.replicate (j + 1) 8⟩])
      ([3 ^ (m + 1 - k) + 5, P] ++ List.replicate k 8) := by
  induction k with
  | zero => simp [StepsValidDims]
  | succ k ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    refine stepsValidDims_append (ih (by omega)) ⟨?_, ?_, ?_⟩
    · dsimp only [StepValidDims]
      refine ⟨by simp only [length_pair_rep, Nat.add_comm], by simp, ?_, by simp⟩
      have he : m + 1 - k = (m - k) + 1 := by omega
      simp [he, Nat.pow_succ, Nat.mul_comm]
    · dsimp only [StepValidDims]
      have hlen : ([3 ^ (m - k) + 5, 3 ^ (m + 1) + 5] ++ List.replicate k 8).length = 2 + k := by
        simp only [length_pair_rep, Nat.add_comm]
      refine ⟨by simp only [length_pair_rep_one, Nat.add_comm],
        by simpa only [length_pair_rep_one] using (by omega : 2 + k < k + 3), ?_, by omega, ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hlen.le, hlen, Nat.sub_self]
        rfl
      · rw [List.set_append, ite_eq_right (by omega), hlen, Nat.sub_self, List.set_cons_zero,
          List.replicate_succ', List.append_assoc]
    · simp [StepsValidDims, show m + 1 - (k + 1) = m - k by omega]

private theorem shrink1_valid (m k : ℕ) (hk : k ≤ m + 1) :
    let P := 3 ^ (m + 1) + 5
    StepsValidDims ([8, P] ++ List.replicate (m + 1) 8)
      ((List.range k).flatMap fun j =>
        let a := 3 ^ (m - j)
        [⟨.snakeEmbed, 1, a, 0, m + 3 + j, [8, a + 5] ++ List.replicate (m + 1 + j) 8 ++ [7]⟩,
         ⟨.padDim, m + 3 + j, 7, 8, m + 4 + j, [8, a + 5] ++ List.replicate (m + 2 + j) 8⟩])
      ([8, 3 ^ (m + 1 - k) + 5] ++ List.replicate (m + 1 + k) 8) := by
  induction k with
  | zero => simp [StepsValidDims]
  | succ k ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    refine stepsValidDims_append (ih (by omega)) ⟨?_, ?_, ?_⟩
    · dsimp only [StepValidDims]
      refine ⟨by simpa only [length_pair_rep] using (by omega : m + 3 + k = m + 1 + k + 2), by simp,
        ?_, by simp⟩
      have he : m + 1 - k = (m - k) + 1 := by omega
      simp [he, Nat.pow_succ, Nat.mul_comm]
    · dsimp only [StepValidDims]
      have hlen : ([8, 3 ^ (m - k) + 5] ++ List.replicate (m + 1 + k) 8).length = m + 3 + k := by
        rw [length_pair_rep]
        omega
      refine ⟨by simpa only [length_pair_rep_one] using (by omega : m + 4 + k = m + 1 + k + 3),
        by simpa only [length_pair_rep_one] using (by omega : m + 3 + k < m + 1 + k + 3),
        ?_, by omega, ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hlen.le, hlen, Nat.sub_self]
        rfl
      · rw [List.set_append, ite_eq_right (by omega), hlen, Nat.sub_self, List.set_cons_zero,
          show m + 2 + k = (m + 1 + k) + 1 by omega, List.replicate_succ', List.append_assoc]
    · simp [StepsValidDims, show m + 1 - (k + 1) = m - k by omega,
        show m + 2 + k = m + 1 + (k + 1) by omega]

private theorem buildSchedule_stepsValidDims (m : ℕ) :
    StepsValidDims [2 ^ (m + 1) + 1, 2 ^ (m + 1) + 1] (buildSchedule m)
      (List.replicate (scheduleDim m) 8) := by
  have hpow23 : 2 ^ (m + 1) ≤ 3 ^ (m + 1) := Nat.pow_le_pow_left (by omega) _
  unfold buildSchedule
  have hs0 := shrink0_valid m (m + 1) le_rfl
  rw [Nat.sub_self, Nat.pow_zero] at hs0
  have hs1 := shrink1_valid m (m + 1) le_rfl
  rw [Nat.sub_self, Nat.pow_zero, show m + 1 + (m + 1) = 2 * m + 2 by omega] at hs1
  have hadd (k : ℕ) : StepsValidDims (List.replicate (2 * m + 4) 8)
      ((List.range k).map fun j => ⟨.addDim, 0, 0, 8, 2 * m + 4 + j,
        List.replicate (2 * m + 5 + j) 8⟩) (List.replicate (2 * m + 4 + k) 8) := by
    induction k with
    | zero => simp [StepsValidDims]
    | succ k ih =>
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil]
      refine stepsValidDims_append ih ?_
      dsimp only [StepsValidDims, StepValidDims]
      refine ⟨⟨by simp, by omega, ?_⟩, congrArg (List.replicate · 8) (by omega)⟩
      rw [show 2 * m + 5 + k = (2 * m + 4 + k) + 1 by omega, List.replicate_succ']
  refine stepsValidDims_append (stepsValidDims_append (stepsValidDims_append
    (stepsValidDims_append (stepsValidDims_append ?_ hs0) ?_) hs1) ?_) (hadd 4)
  · dsimp only [StepsValidDims, StepValidDims]
    exact ⟨⟨rfl, by simp, rfl, by omega, rfl⟩, ⟨rfl, by simp, rfl, by omega, rfl⟩, rfl⟩
  · dsimp only [StepsValidDims, StepValidDims]
    exact ⟨⟨by simp, by simp, rfl, by omega, rfl⟩, rfl⟩
  · dsimp only [StepsValidDims, StepValidDims]
    refine ⟨⟨by simp, by simp, rfl, by omega, ?_⟩, rfl⟩
    rw [show 2 * m + 4 = (2 * m + 2) + 2 by omega, List.replicate_succ, List.replicate_succ]
    rfl

private theorem buildSchedule_mem_bounds (m : ℕ) :
    ∀ s ∈ buildSchedule m, s.param < 2 ^ (2 * m + 4) ∧ s.inDim ≤ scheduleDim m := by
  have hpow23 : 2 ^ (m + 1) ≤ 3 ^ (m + 1) := Nat.pow_le_pow_left (by omega) _
  have hpow34 : 3 ^ (m + 1) ≤ 2 ^ (2 * m + 2) :=
    (Nat.pow_le_pow_left (by omega : 3 ≤ 4) _).trans_eq (by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← Nat.pow_mul, show 2 * (m + 1) = 2 * m + 2 by omega])
  have hP_lt : 16 ≤ 2 ^ (2 * m + 4) ∧ 3 ^ (m + 1) + 5 < 2 ^ (2 * m + 4) := by
    have h1 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (2 * m + 2) := Nat.one_le_two_pow
    have h4 : 2 ^ (2 * m + 4) = 4 * 2 ^ (2 * m + 2) := by
      rw [show 2 * m + 4 = (2 * m + 2) + 2 by omega, Nat.pow_add, Nat.mul_comm]
    have h16 : 2 ^ (2 * m + 4) = 16 * 2 ^ (2 * m) := by rw [Nat.pow_add, Nat.mul_comm]
    omega
  intro s hs
  simp only [buildSchedule, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range, List.mem_map] at hs
  rcases hs with (((((rfl | rfl) | ⟨j, hj, rfl | rfl⟩) | rfl) | ⟨j, hj, rfl | rfl⟩) | rfl) |
    ⟨j, hj, rfl⟩ <;> dsimp only [scheduleDim] <;>
    try exact ⟨by omega, by omega⟩
  · have := Nat.pow_le_pow_right (by omega : 1 ≤ 3) (show m - j ≤ m + 1 by omega)
    exact ⟨by omega, by omega⟩
  · have := Nat.pow_le_pow_right (by omega : 1 ≤ 3) (show m - j ≤ m + 1 by omega)
    exact ⟨by omega, by omega⟩

/-- The `[0, 7]^(scheduleDim inst.gridExp)` coloring triple obtained from `refinedTriple inst`. -/
def foldedTriple (inst : Sperner2DInstance) : ColoringTriple :=
  foldTriple (refinedTriple inst) (buildSchedule inst.gridExp)

/-- Dimension, validity, and side-length `8` specification of `foldedTriple inst`. -/
theorem foldedTriple_spec (inst : Sperner2DInstance) :
    (foldedTriple inst).d = scheduleDim inst.gridExp ∧ (foldedTriple inst).IsValid ∧
      ∀ i, (foldedTriple inst).dims i = 8 := by
  obtain ⟨hTv, _, hTd⟩ := foldTriple_spec (refinedTriple_isValid inst)
    (refinedTriple_dims_ge_three inst) rfl (buildSchedule_stepsValidDims inst.gridExp)
  have hd : (foldedTriple inst).d = scheduleDim inst.gridExp := by
    have := congrArg List.length hTd
    simpa [foldedTriple] using this
  refine ⟨hd, hTv, fun i => ?_⟩
  dsimp only [foldedTriple] at hd i ⊢
  have hget := congrArg (fun l => l.getD i.val 0) hTd
  rw [List.getD_ofFn _ i 0] at hget
  simpa [List.getD_eq_getElem?_getD, List.getElem?_replicate,
    show i.val < scheduleDim inst.gridExp by omega] using hget

/-- The dimension of `foldedTriple inst` equals `scheduleDim inst.gridExp`. -/
@[simp, scoped grind =]
theorem foldedTriple_d (inst : Sperner2DInstance) :
    (foldedTriple inst).d = scheduleDim inst.gridExp := (foldedTriple_spec inst).1

/-- Every side length of `foldedTriple inst` equals `8`. -/
@[simp, scoped grind =]
theorem foldedTriple_dims (inst : Sperner2DInstance) (i : Fin (foldedTriple inst).d) :
    (foldedTriple inst).dims i = 8 := (foldedTriple_spec inst).2.2 i

/-! ### Backward point tracing and single-pass circuit evaluator (`foldEval`) -/

private def listBoundaryColor (coords : List ℕ) : ℕ :=
  Option.elim ((coords.zipIdx.reverse).find? fun x => decide (x.1 = 0)) 0 (fun x => x.2 + 1)

private theorem listBoundaryColor_ofFn {d : ℕ} (p : Fin d → ℕ) :
    listBoundaryColor (List.ofFn p) = (hypergridBoundaryColor p).val := by
  induction d with
  | zero => rfl
  | succ n ih =>
    unfold listBoundaryColor
    have hzip : (List.ofFn p).zipIdx =
        (List.ofFn (Fin.init p)).zipIdx ++ [(p (Fin.last n), n)] := by
      rw [List.ofFn_succ', List.concat_eq_append, List.zipIdx_append]
      simp only [List.length_ofFn, List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add]
      rfl
    rw [hzip, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.find?_cons, hypergridBoundaryColor]
    by_cases hl : p (Fin.last n) = 0
    · simp [hl]
    · simp only [hl, decide_false, ↓reduceIte, Fin.val_castSucc]
      exact ih (Fin.init p)

private theorem listBoundaryColor_le_length (coords : List ℕ) :
    listBoundaryColor coords ≤ coords.length := by
  unfold listBoundaryColor
  cases hf : (coords.zipIdx.reverse).find? fun x => decide (x.1 = 0) with
  | none => simp
  | some x =>
    obtain ⟨i, hi, heq⟩ :=
      List.mem_iff_getElem.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hf))
    simp only [List.length_zipIdx, List.getElem_zipIdx, Nat.zero_add] at hi heq
    cases heq
    simpa only [Option.elim_some] using Nat.succ_le_of_lt hi

private def onBdyList (coords dims : List ℕ) : Bool :=
  (coords.zip dims).any fun x => decide (x.1 = 0 ∨ x.1 + 1 = x.2)

private theorem onBdyList_ofFn {d : ℕ} (p dims : Fin d → ℕ) :
    onBdyList (List.ofFn p) (List.ofFn dims) = true ↔ ∃ i : Fin d, p i = 0 ∨ p i + 1 = dims i := by
  simp only [onBdyList, List.any_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨⟨a, b⟩, hmem, h⟩ => ?_, fun ⟨i, hi⟩ =>
    ⟨(p i, dims i), List.mem_iff_getElem.mpr ⟨i.val, by simp, by simp⟩, hi⟩⟩
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
  simp only [List.length_zip, List.length_ofFn, min_self, List.getElem_zip,
    List.getElem_ofFn] at hi heq
  cases heq
  exact ⟨⟨i, hi⟩, h⟩

private def traceStep (acc : List ℕ ⊕ ℕ) (s : FoldStep) : List ℕ ⊕ ℕ :=
  acc.elim (fun coords =>
    if s.kind = .padDim then
      if onBdyList coords s.outDims then Sum.inr (listBoundaryColor coords)
      else if coords.getD s.coord 0 < s.param then Sum.inl coords
      else Sum.inr 0
    else if s.kind = .addDim then
      if onBdyList coords s.outDims then Sum.inr (listBoundaryColor coords)
      else if coords.getD s.inDim 0 = 1 then Sum.inl (coords.take s.inDim)
      else Sum.inr 0
    else
      let x := coords.getD s.coord 0
      let y := coords.getD s.inDim 0
      if inSnake2D s.param 1 x y then
        Sum.inl ((coords.take s.inDim).set s.coord (snakeCoord s.param 1 x y))
      else if onBdyList coords s.outDims then Sum.inr (listBoundaryColor coords)
      else if (y = 4 ∧ 1 ≤ x ∧ x ≤ s.param + 1) ∨ (1 ≤ y ∧ y ≤ 3 ∧ x = 1) then
        Sum.inr (s.inDim + 1)
      else Sum.inr 0)
    Sum.inr

private theorem traceStep_padDim {T : ColoringTriple} {outDims : List ℕ} {t : Fin T.d}
    {target inDim : ℕ} (hout : List.ofFn (padDim T t target).dims = outDims) (p' : Fin T.d → ℕ) :
    let s : FoldStep := ⟨.padDim, t.val, T.dims t, target, inDim, outDims⟩
    (traceStep (Sum.inl (List.ofFn p')) s = Sum.inr ((padDim T t target).color p').val) ∨
      ∃ p : Fin T.d → ℕ, traceStep (Sum.inl (List.ofFn p')) s = Sum.inl (List.ofFn p) ∧
        ((padDim T t target).color p').val = (T.color p).val := by
  simp only [traceStep, Sum.elim_inl, ↓reduceIte, ← hout, padDim, List.getD_ofFn p' t 0]
  by_cases hb : onBdyList (List.ofFn p') (List.ofFn (Function.update T.dims t target)) = true
  · exact Or.inl (by simp only [hb, ↓reduceIte, ite_eq_left ((onBdyList_ofFn p' _).mp hb),
      listBoundaryColor_ofFn])
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, ite_eq_right (mt (onBdyList_ofFn p' _).mpr hb)]
    by_cases hltp : p' t < T.dims t
    · exact Or.inr ⟨p', ite_eq_left hltp, by rw [ite_eq_left hltp]⟩
    · exact Or.inl (by simp only [hltp, ↓reduceIte, Fin.val_zero])

private theorem traceStep_addDim {T : ColoringTriple} {outDims : List ℕ} {coord param target : ℕ}
    (hout : List.ofFn (addDim T target).dims = outDims) (p' : Fin (T.d + 1) → ℕ) :
    let s : FoldStep := ⟨.addDim, coord, param, target, T.d, outDims⟩
    (traceStep (Sum.inl (List.ofFn p')) s = Sum.inr ((addDim T target).color p').val) ∨
      ∃ p : Fin T.d → ℕ, traceStep (Sum.inl (List.ofFn p')) s = Sum.inl (List.ofFn p) ∧
        ((addDim T target).color p').val = (T.color p).val := by
  simp only [traceStep, Sum.elim_inl, reduceCtorEq, ↓reduceIte, ← hout, addDim]
  rw [show (List.ofFn p').getD T.d 0 = p' (Fin.last T.d) from List.getD_ofFn p' (Fin.last T.d) 0]
  by_cases hb : onBdyList (List.ofFn p') (List.ofFn (Fin.snoc (α := fun _ => ℕ) T.dims target)) =
      true
  · exact Or.inl (by simp only [hb, ↓reduceIte, ite_eq_left ((onBdyList_ofFn p' _).mp hb),
      listBoundaryColor_ofFn])
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, ite_eq_right (mt (onBdyList_ofFn p' _).mpr hb)]
    by_cases hy1 : p' (Fin.last T.d) = 1
    · exact Or.inr ⟨Fin.init p', by rw [ite_eq_left hy1, take_ofFn_init],
        by simp only [hy1, ↓reduceIte, Fin.val_castSucc]⟩
    · exact Or.inl (by simp only [hy1, ↓reduceIte, Fin.val_zero])

private theorem traceStep_snakeEmbed {T : ColoringTriple} {outDims : List ℕ} {t : Fin T.d}
    {param target : ℕ} (hout : List.ofFn (snakeEmbed T t param 1).dims = outDims)
    (p' : Fin (T.d + 1) → ℕ) :
    let s : FoldStep := ⟨.snakeEmbed, t.val, param, target, T.d, outDims⟩
    (traceStep (Sum.inl (List.ofFn p')) s = Sum.inr ((snakeEmbed T t param 1).color p').val) ∨
      ∃ p : Fin T.d → ℕ, traceStep (Sum.inl (List.ofFn p')) s = Sum.inl (List.ofFn p) ∧
        ((snakeEmbed T t param 1).color p').val = (T.color p).val := by
  simp only [traceStep, Sum.elim_inl, reduceCtorEq, ↓reduceIte, ← hout, snakeEmbed]
  rw [show (List.ofFn p').getD t.val 0 = p' t.castSucc from List.getD_ofFn p' t.castSucc 0,
    show (List.ofFn p').getD T.d 0 = p' (Fin.last T.d) from List.getD_ofFn p' (Fin.last T.d) 0]
  set x := p' t.castSucc
  set y := p' (Fin.last T.d)
  by_cases hW : inSnake2D param 1 x y = true
  · exact Or.inr ⟨snakeMap t param 1 p',
      by simp only [hW, ↓reduceIte, take_ofFn_init, snakeMap, List.set_ofFn, x, y],
      by simp only [hW, ↓reduceIte, Fin.val_castSucc]⟩
  · simp only [hW, Bool.false_eq_true, ↓reduceIte]
    by_cases hb : onBdyList (List.ofFn p') (List.ofFn (snakeDims T.dims t param 1)) = true
    · exact Or.inl (by simp only [hb, ↓reduceIte, ite_eq_left ((onBdyList_ofFn p' _).mp hb),
        listBoundaryColor_ofFn])
    · left
      simp only [hb, Bool.false_eq_true, ↓reduceIte, ite_eq_right (mt (onBdyList_ofFn p' _).mpr hb),
        show (y % 4 = 0 ∧ 4 ≤ y ∧ y ≤ 4 * 1 ∧ 1 ≤ x ∧ x ≤ param + 1) ↔
          (y = 4 ∧ 1 ≤ x ∧ x ≤ param + 1) by omega,
        show (y % 4 ≠ 0 ∧ 1 ≤ y ∧ y ≤ 4 * 1 - 1 ∧ x = 1) ↔ (1 ≤ y ∧ y ≤ 3 ∧ x = 1) by omega]
      by_cases h8 : y = 4 ∧ 1 ≤ x ∧ x ≤ param + 1
      · simp [h8]
      · by_cases h10 : 1 ≤ y ∧ y ≤ 3 ∧ x = 1 <;> simp [h8, h10]

private theorem traceStep_spec {T : ColoringTriple} {dims : List ℕ} {s : FoldStep}
    (hdims : List.ofFn T.dims = dims) (hs : StepValidDims dims s)
    (hout : List.ofFn (applyStep T s).dims = s.outDims) (p' : Fin (applyStep T s).d → ℕ) :
    (traceStep (Sum.inl (List.ofFn p')) s = Sum.inr ((applyStep T s).color p').val) ∨
      ∃ q : Fin T.d → ℕ, traceStep (Sum.inl (List.ofFn p')) s = Sum.inl (List.ofFn q) ∧
        ((applyStep T s).color p').val = (T.color q).val := by
  have hd : dims.length = T.d := by rw [← hdims, List.length_ofFn]
  revert hout p'
  rcases s with ⟨kind, coord, param, target, inDim, outDims⟩
  dsimp only [StepValidDims] at hs
  cases kind with
  | padDim =>
    obtain ⟨_, hlt, hget, _, _⟩ := hs
    have hlt' : coord < T.d := by omega
    have hTd : T.dims ⟨coord, hlt'⟩ = param := by
      rwa [← hdims, List.getD_ofFn_of_lt T.dims hlt' 0] at hget
    subst hTd
    rw [show applyStep T ⟨.padDim, coord, T.dims ⟨coord, hlt'⟩, target, inDim, outDims⟩ =
      padDim T ⟨coord, hlt'⟩ target by simp only [applyStep, dite_eq_left hlt']]
    exact fun hout p' => traceStep_padDim hout p'
  | addDim =>
    obtain ⟨hin, _, _⟩ := hs
    have hi : inDim = T.d := by omega
    subst hi
    dsimp only [applyStep]
    exact fun hout p' => traceStep_addDim hout p'
  | snakeEmbed =>
    obtain ⟨hin, hlt, _, _⟩ := hs
    have hi : inDim = T.d := by omega
    have hlt' : coord < T.d := by omega
    subst hi
    rw [show applyStep T ⟨.snakeEmbed, coord, param, target, T.d, outDims⟩ =
      snakeEmbed T ⟨coord, hlt'⟩ param 1 by simp only [applyStep, dite_eq_left hlt']]
    exact fun hout p' => traceStep_snakeEmbed hout p'

private theorem traceSteps_spec {T : ColoringTriple} {dims outDims : List ℕ} {steps : List FoldStep}
    (hT : T.IsValid) (h3 : ∀ i, 3 ≤ T.dims i) (hdims : List.ofFn T.dims = dims)
    (hval : StepsValidDims dims steps outDims) (p : Fin (foldTriple T steps).d → ℕ) :
    (steps.reverse.foldl traceStep (Sum.inl (List.ofFn p)) =
        Sum.inr ((foldTriple T steps).color p).val) ∨
      ∃ q : Fin T.d → ℕ, steps.reverse.foldl traceStep (Sum.inl (List.ofFn p)) =
          Sum.inl (List.ofFn q) ∧ ((foldTriple T steps).color p).val = (T.color q).val := by
  induction steps generalizing T dims with
  | nil => exact Or.inr ⟨p, rfl, rfl⟩
  | cons s rest ih =>
    dsimp only [foldTriple] at p ⊢
    obtain ⟨hT', h3', hdims'⟩ := applyStep_spec hT h3 hdims hval.1
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases ih hT' h3' hdims' hval.2 p with hr | ⟨p', hp', hcol⟩
    · exact Or.inl (by simp only [hr, traceStep, Sum.elim_inr])
    · rw [hp']
      rcases traceStep_spec hdims hval.1 hdims' p' with hr' | ⟨q, hq, hcq⟩
      · exact Or.inl (by rw [hr', hcol])
      · exact Or.inr ⟨q, hq, hcol.trans hcq⟩

/-- Single-pass backward evaluator computing the `2 * scheduleDim inst.gridExp`-bit color code. -/
def foldEval (p : Sperner2DInstance × List Bool) : List Bool :=
  let (inst, u) := p
  let d := scheduleDim inst.gridExp
  let coords := (List.range d).map fun i => lsbValue ((u.drop (3 * i)).take 3)
  encodeColorBitsRaw d (((buildSchedule inst.gridExp).reverse.foldl traceStep (Sum.inl coords)).elim
    (fun q => (refinedColor inst (q.getD 0 0) (q.getD 1 0)).val) id)

/-- `foldEval (inst, u)` always has length `2 * scheduleDim inst.gridExp`. -/
@[simp, scoped grind =]
theorem length_foldEval (inst : Sperner2DInstance) (u : List Bool) :
    (foldEval (inst, u)).length = 2 * scheduleDim inst.gridExp := length_encodeColorBitsRaw _ _

private theorem decodeCoords_encodeGridPoint {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, p i < 8) :
    ((List.range d).map fun i => lsbValue (((encodeGridPoint p).drop (3 * i)).take 3)) =
      List.ofFn p :=
  List.ext_getElem (by simp) fun i h1 _ => by
    simpa only [List.getElem_map, List.getElem_range, List.getElem_ofFn, decodeGridPoint,
      Nat.mul_comm 3] using congrFun (decodeGridPoint_encodeGridPoint hp) ⟨i, by simpa using h1⟩

/-- On every `[0, 7]^d` grid point, `foldEval` computes the exact color bits of `foldedTriple`. -/
theorem foldEval_eq_encodeColorBits (inst : Sperner2DInstance)
    (p : Fin (foldedTriple inst).d → ℕ) (hp : ∀ i, p i < 8) :
    foldEval (inst, encodeGridPoint p) =
      encodeColorBits (foldedTriple inst).d ((foldedTriple inst).color p) := by
  have hd := foldedTriple_d inst
  unfold foldEval
  dsimp only [foldedTriple] at hd p hp ⊢
  rw [← hd, decodeCoords_encodeGridPoint hp]
  rcases traceSteps_spec (refinedTriple_isValid inst) (refinedTriple_dims_ge_three inst) rfl
      (buildSchedule_stepsValidDims inst.gridExp) p with hr | ⟨q, hq, hcol⟩
  · rw [hr]
    rfl
  · rw [hq, Sum.elim_inl, List.getD_ofFn_of_lt q (by decide : 0 < 2) 0,
      List.getD_ofFn_of_lt q (by decide : 1 < 2) 0]
    exact congrArg (encodeColorBitsRaw _) hcol.symm

/-! ### Backward simplex pullback (`extractSperner2D`) -/

private def pullbackSimplexStep (pts : List (List ℕ)) (s : FoldStep) : List (List ℕ) :=
  if s.kind = .padDim then pts
  else if s.kind = .addDim then (pts.take (s.inDim + 1)).map fun q => q.take s.inDim
  else
    let yStar := pts.foldl (fun acc q => min acc (q.getD s.inDim 0)) ((pts.headD []).getD s.inDim 0)
    (pts.take (s.inDim + 1)).map fun q =>
      let x' := if yStar = 4 then q.getD s.coord 0
        else if yStar = 1 ∨ yStar = 2 then 2 else max 2 (q.getD s.coord 0)
      let y' := if yStar = 4 then 5 else if yStar = 0 then 1 else if yStar = 3 then 3
        else q.getD s.inDim 0
      (q.take s.inDim).set s.coord (min (snakeCoord s.param 1 x' y') (3 * s.param + 5))

private theorem foldl_min_spec {n : ℕ} (f : Fin (n + 1) → ℕ) :
    let m := (List.ofFn f).foldl min (f 0)
    (∀ c : Fin (n + 1), m ≤ f c) ∧ ∃ c : Fin (n + 1), f c = m := by
  have hgen (l : List ℕ) (a : ℕ) :
      (l.foldl min a ≤ a ∧ ∀ x ∈ l, l.foldl min a ≤ x) ∧
        (l.foldl min a = a ∨ ∃ x ∈ l, l.foldl min a = x) := by
    induction l generalizing a with
    | nil => exact ⟨⟨le_rfl, fun _ h => nomatch h⟩, Or.inl rfl⟩
    | cons y ys ih =>
      obtain ⟨⟨hle, hall⟩, heq⟩ := ih (min a y)
      refine ⟨⟨hle.trans (Nat.min_le_left _ _), fun x hx =>
        (List.mem_cons.mp hx).elim (fun h => h ▸ hle.trans (Nat.min_le_right _ _)) (hall x)⟩,
        heq.elim (fun h => (min_choice a y).elim (fun hm => Or.inl (h.trans hm))
          (fun hm => Or.inr ⟨y, List.mem_cons_self, h.trans hm⟩))
          (fun ⟨x, hx, h⟩ => Or.inr ⟨x, List.mem_cons_of_mem _ hx, h⟩)⟩
  obtain ⟨⟨_, hall⟩, heq⟩ := hgen (List.ofFn f) (f 0)
  refine ⟨fun c => hall (f c) (List.mem_ofFn.mpr ⟨c, rfl⟩),
    heq.elim (fun h => ⟨0, h.symm⟩) fun ⟨_, hx, h⟩ =>
      match List.mem_ofFn.mp hx with
      | ⟨c, hc⟩ => ⟨c, hc.symm ▸ h.symm⟩⟩

/-- For `b = 1` and `yStar ≤ 4`, `snakePullbackPoint` matches the simplified coordinate formula
with a `3 * a + 5` upper clamp whenever its `t`-coordinate lies below `3 * a + 5`. -/
private theorem snakePullbackPoint_b1_eq {d : ℕ} (t : Fin d) (a yStar : ℕ) (hy : yStar ≤ 4)
    (q : Fin (d + 1) → ℕ) (hlt : snakePullbackPoint t a 1 yStar q t < 3 * a + 5) :
    snakePullbackPoint t a 1 yStar q =
      Function.update (Fin.init q) t
        (min (snakeCoord a 1
          (if yStar = 4 then q t.castSucc else if yStar = 1 ∨ yStar = 2 then 2
            else max 2 (q t.castSucc))
          (if yStar = 4 then 5 else if yStar = 0 then 1 else if yStar = 3 then 3
            else q (Fin.last d))) (3 * a + 5)) := by
  rcases (by omega : yStar = 0 ∨ yStar = 1 ∨ yStar = 2 ∨ yStar = 3 ∨ yStar = 4) with
    rfl | rfl | rfl | rfl | rfl <;>
    · simp only [snakePullbackPoint, Function.update_self, Nat.mul_one, Nat.reduceMod,
        Nat.reduceAdd, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self,
        or_true, true_or, ↓reduceIte] at hlt ⊢
      rw [Nat.min_eq_left hlt.le]

private theorem pullbackSimplexStep_snake {T : ColoringTriple} {t : Fin T.d} {a : ℕ}
    (hT : T.IsValid) (h3 : ∀ i, 3 ≤ T.dims i) (ht : T.dims t = 3 * a + 5)
    {q : Fin (T.d + 2) → Fin (T.d + 1) → ℕ} (hq : (snakeEmbed T t a 1).IsIndexedSimplex q)
    {s : FoldStep} (hk : s.kind = .snakeEmbed) (hc : s.coord = t.val) (hp : s.param = a)
    (hi : s.inDim = T.d) :
    ∃ q' : Fin (T.d + 1) → Fin T.d → ℕ, T.IsIndexedSimplex q' ∧
      pullbackSimplexStep (List.ofFn fun c => List.ofFn (q c)) s =
        List.ofFn fun c => List.ofFn (q' c) := by
  set yStar := (List.ofFn fun c : Fin (T.d + 2) => q c (Fin.last T.d)).foldl min
    (q 0 (Fin.last T.d))
  have hyStar := foldl_min_spec (fun c : Fin (T.d + 2) => q c (Fin.last T.d))
  have hpb := snakeEmbed_pullback_indexed hT h3 (le_refl 1) (by omega) hq hyStar
  have hyStar_le : yStar ≤ 4 := by
    have hle := hyStar.1 (Fin.last (T.d + 1))
    have hcol := ((ColoringTriple.isIndexedSimplex_iff _ _).mp hq).2.1 (Fin.last (T.d + 1))
    rcases snakeEmbed_color_eq_last_imp hcol with h0 | h8 | h10 <;> omega
  refine ⟨fun c => snakePullbackPoint t a 1 yStar (q c.castSucc), hpb, ?_⟩
  have hfold_eq : (List.ofFn fun c => List.ofFn (q c)).foldl (fun acc l => min acc (l.getD T.d 0))
      (((List.ofFn fun c => List.ofFn (q c)).headD []).getD T.d 0) = yStar := by
    rw [← List.foldl_map (f := fun l : List ℕ => l.getD T.d 0), List.map_ofFn,
      List.ofFn_succ, List.headD_cons]
    exact congrArg₂ (List.foldl min) (List.getD_ofFn (q 0) (Fin.last T.d) 0)
      (congrArg List.ofFn (funext fun c => List.getD_ofFn (q c) (Fin.last T.d) 0))
  simp only [pullbackSimplexStep, hk, reduceCtorEq, ↓reduceIte, hi, hc, hp, hfold_eq]
  refine List.ext_getElem (by simp) fun i h1 _ => ?_
  set c : Fin (T.d + 1) := ⟨i, Nat.lt_succ_of_le (by simpa using h1)⟩
  simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn,
    show (⟨i, Nat.lt_succ_of_lt c.isLt⟩ : Fin (T.d + 2)) = c.castSucc from rfl]
  rw [take_ofFn_init, List.getD_ofFn_of_lt _ (Nat.lt_succ_of_lt t.isLt) 0,
    List.getD_ofFn_of_lt _ (Nat.lt_succ_self T.d) 0,
    snakePullbackPoint_b1_eq t a yStar hyStar_le (q c.castSucc)
      (ht ▸ ((ColoringTriple.inGrid_iff T _).mp
        (((ColoringTriple.isIndexedSimplex_iff _ _).mp hpb).1 c)) t),
    List.set_ofFn]
  rfl

private theorem pullbackSimplexStep_spec {T : ColoringTriple} {dims : List ℕ} {s : FoldStep}
    (hT : T.IsValid) (h3 : ∀ i, 3 ≤ T.dims i) (hdims : List.ofFn T.dims = dims)
    (hs : StepValidDims dims s) {q : Fin ((applyStep T s).d + 1) → Fin (applyStep T s).d → ℕ}
    (hq : (applyStep T s).IsIndexedSimplex q) :
    ∃ q' : Fin (T.d + 1) → Fin T.d → ℕ, T.IsIndexedSimplex q' ∧
      pullbackSimplexStep (List.ofFn fun c => List.ofFn (q c)) s =
        List.ofFn fun c => List.ofFn (q' c) := by
  have hd : dims.length = T.d := by rw [← hdims, List.length_ofFn]
  revert q hq
  rcases s with ⟨kind, coord, param, target, inDim, outDims⟩
  dsimp only [StepValidDims] at hs
  cases kind with
  | padDim =>
    obtain ⟨_, hlt, hget, hle, _⟩ := hs
    have hlt' : coord < T.d := by omega
    have hTd : T.dims ⟨coord, hlt'⟩ = param := by
      rwa [← hdims, List.getD_ofFn_of_lt T.dims hlt' 0] at hget
    rw [show applyStep T ⟨.padDim, coord, param, target, inDim, outDims⟩ =
      padDim T ⟨coord, hlt'⟩ target by simp only [applyStep, dite_eq_left hlt']]
    exact fun q hq => ⟨q, padDim_pullback_indexed hT ⟨coord, hlt'⟩ (by omega) hq,
      by simp [pullbackSimplexStep]⟩
  | addDim =>
    obtain ⟨hin, h3t, _⟩ := hs
    dsimp only [applyStep]
    intro q hq
    refine ⟨fun c => Fin.init (q c.castSucc), addDim_pullback_indexed hT h3t hq, ?_⟩
    simp only [pullbackSimplexStep, reduceCtorEq, ↓reduceIte, show inDim = T.d by omega]
    refine List.ext_getElem (by simp) fun i h1 _ => ?_
    simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn]
    exact take_ofFn_init (q (⟨i, Nat.lt_succ_of_le (by simpa using h1)⟩ : Fin (T.d + 1)).castSucc)
  | snakeEmbed =>
    obtain ⟨hin, hlt, hget, _⟩ := hs
    have hlt' : coord < T.d := by omega
    have hTd : T.dims ⟨coord, hlt'⟩ = 3 * param + 5 := by
      rwa [← hdims, List.getD_ofFn_of_lt T.dims hlt' 0] at hget
    rw [show applyStep T ⟨.snakeEmbed, coord, param, target, inDim, outDims⟩ =
      snakeEmbed T ⟨coord, hlt'⟩ param 1 by simp only [applyStep, dite_eq_left hlt']]
    exact fun q hq =>
      pullbackSimplexStep_snake hT h3 hTd hq rfl rfl rfl (show inDim = T.d by omega)

private theorem pullbackSimplexSteps_spec {T : ColoringTriple} {dims outDims : List ℕ}
    {steps : List FoldStep} (hT : T.IsValid) (h3 : ∀ i, 3 ≤ T.dims i)
    (hdims : List.ofFn T.dims = dims) (hval : StepsValidDims dims steps outDims)
    {q : Fin ((foldTriple T steps).d + 1) → Fin (foldTriple T steps).d → ℕ}
    (hq : (foldTriple T steps).IsIndexedSimplex q) :
    ∃ q' : Fin (T.d + 1) → Fin T.d → ℕ, T.IsIndexedSimplex q' ∧
      steps.reverse.foldl pullbackSimplexStep (List.ofFn fun c => List.ofFn (q c)) =
        List.ofFn fun c => List.ofFn (q' c) := by
  induction steps generalizing T dims with
  | nil => exact ⟨q, hq, rfl⟩
  | cons s rest ih =>
    dsimp only [foldTriple] at q hq ⊢
    obtain ⟨hT', h3', hdims'⟩ := applyStep_spec hT h3 hdims hval.1
    obtain ⟨q1, hq1, hfold1⟩ := ih hT' h3' hdims' hval.2 hq
    obtain ⟨q2, hq2, hstep2⟩ := pullbackSimplexStep_spec hT h3 hdims hval.1 hq1
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, hfold1, hstep2]
    exact ⟨q2, hq2, rfl⟩

/-- Backward simplex pullback through the entire schedule for grid exponent `m`. -/
def pullbackSimplex (m : ℕ) (pts : List (List ℕ)) : List (List ℕ) :=
  (buildSchedule m).reverse.foldl pullbackSimplexStep pts

/-- Pulling back an indexed simplex of `foldedTriple inst` yields one of `refinedTriple inst`. -/
theorem pullbackSimplex_spec {inst : Sperner2DInstance}
    {q : Fin ((foldedTriple inst).d + 1) → Fin (foldedTriple inst).d → ℕ}
    (hq : (foldedTriple inst).IsIndexedSimplex q) :
    ∃ q2 : Fin 3 → Fin 2 → ℕ, (refinedTriple inst).IsIndexedSimplex q2 ∧
      pullbackSimplex inst.gridExp (List.ofFn fun c => List.ofFn (q c)) =
        List.ofFn fun c => List.ofFn (q2 c) :=
  pullbackSimplexSteps_spec (refinedTriple_isValid inst) (refinedTriple_dims_ge_three inst) rfl
    (buildSchedule_stepsValidDims inst.gridExp) hq

/-- Backward witness extractor mapping a `BrouwerF1` simplex witness to a `Sperner2D` witness. -/
def extractSperner2D (p : Sperner2DInstance × List Bool) : List Bool :=
  let (inst, w) := p
  let d := scheduleDim inst.gridExp
  let body := w.tail
  let pts0 := (List.range (d + 1)).map fun c =>
    let slice := (body.drop (c * (3 * d))).take (3 * d)
    (List.range d).map fun i => lsbValue ((slice.drop (3 * i)).take 3)
  let pts2 := pullbackSimplex inst.gridExp pts0
  let u := min ((pts2.getD 0 []).getD 0 0)
    (min ((pts2.getD 1 []).getD 0 0) ((pts2.getD 2 []).getD 0 0))
  let v := min ((pts2.getD 0 []).getD 1 0)
    (min ((pts2.getD 1 []).getD 1 0) ((pts2.getD 2 []).getD 1 0))
  Sperner2D.encodeTriangle inst.gridExp ⟨decide (u &&& 1 = 1), u >>> 1, v >>> 1⟩

/-- If `body` decodes to an indexed panchromatic simplex of `foldedTriple inst`, then
`extractSperner2D (inst, true :: body)` is a valid `Sperner2D` witness for `inst`. -/
theorem extractSperner2D_spec {inst : Sperner2DInstance} {body : List Bool}
    {q : Fin ((foldedTriple inst).d + 1) → Fin (foldedTriple inst).d → ℕ}
    (hq : (foldedTriple inst).IsIndexedSimplex q)
    (hdec : ∀ (c : Fin ((foldedTriple inst).d + 1)) (i : Fin (foldedTriple inst).d),
      decodeSimplex (scheduleDim inst.gridExp) body
        (c.cast (congrArg (· + 1) (foldedTriple_d inst)))
        (i.cast (foldedTriple_d inst)) = q c i) :
    Sperner2D inst (extractSperner2D (inst, true :: body)) := by
  obtain ⟨q2, hq2, hfold⟩ := pullbackSimplex_spec hq
  obtain ⟨hIn, hTri⟩ := refinedTriple_extractTriangle2D hq2
  have hpts0 : ((List.range (scheduleDim inst.gridExp + 1)).map fun c =>
      let slice := (body.drop (c * (3 * scheduleDim inst.gridExp))).take
        (3 * scheduleDim inst.gridExp)
      (List.range (scheduleDim inst.gridExp)).map fun i =>
        lsbValue ((slice.drop (3 * i)).take 3)) = List.ofFn fun c => List.ofFn (q c) :=
    List.ext_getElem (by simp) fun c hc1 _ => by
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      refine List.ext_getElem (by simp) fun i hi1 _ => ?_
      simpa only [List.getElem_map, List.getElem_range, List.getElem_ofFn, decodeSimplex,
        decodeGridPoint, Fin.val_cast, Nat.mul_comm 3] using
        hdec ⟨c, by simpa using hc1⟩ ⟨i, by simpa using hi1⟩
  have htri_eq : extractSperner2D (inst, true :: body) =
      Sperner2D.encodeTriangle inst.gridExp (extractTriangle2D q2) := by
    simp only [extractSperner2D, List.tail_cons, hpts0, hfold, extractTriangle2D]
    have hg (c i : ℕ) (hc : c < 3) (hi : i < 2) :
        ((List.ofFn fun k : Fin 3 => List.ofFn (q2 k)).getD c []).getD i 0 =
          q2 ⟨c, hc⟩ ⟨i, hi⟩ := by
      rw [List.getD_ofFn_of_lt (fun k : Fin 3 => List.ofFn (q2 k)) hc [],
        List.getD_ofFn_of_lt (q2 ⟨c, hc⟩) hi 0]
    rw [hg 0 0 (by decide) (by decide), hg 1 0 (by decide) (by decide),
      hg 2 0 (by decide) (by decide), hg 0 1 (by decide) (by decide),
      hg 1 1 (by decide) (by decide), hg 2 1 (by decide) (by decide)]
    simp only [Nat.shiftRight_eq_div_pow, show ∀ n : ℕ, n &&& 1 = n % 2 from fun n => by
      simp [Nat.and_two_pow_sub_one_eq_mod n 1], Nat.pow_one]
    rfl
  rw [htri_eq]
  exact ⟨Sperner2D.length_encodeTriangle inst.gridExp _,
    by rwa [Sperner2D.decodeTriangle_encodeTriangle hIn]⟩

/-! ### Polynomial-time computability of schedule, evaluator, and extractor -/

@[local fun_prop]
private theorem scheduleDim_polytime {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x => scheduleDim (f x)) enc encUnary := by
  unfold scheduleDim
  polytime

attribute [local fun_prop] binary_min' binary_max'

/-- Closed-form Boolean characterization of `inSnake2D a 1 x y`. -/
private theorem inSnake2D_one_eq (a x y : ℕ) :
    inSnake2D a 1 x y =
      ((decide (y = 1) && decide (2 ≤ x) && decide (x ≤ a + 4)) ||
       (decide (y = 5) && decide (x ≤ a + 2)) ||
       (decide (y = 4) && decide (x = a + 2)) ||
       (decide (y = 2) && decide (x = 2)) ||
       (decide (y = 3) && decide (2 ≤ x) && decide (x ≤ a + 2))) := by
  unfold inSnake2D
  by_cases hy6 : 6 ≤ y
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [show y ≠ 1 by omega, show y ≠ 2 by omega, show y ≠ 3 by omega,
      show y ≠ 4 by omega, show y ≠ 5 by omega, show ¬(y ≤ 4) by omega]
  · rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Bit-operation characterization of `snakeCoord a 1 x y` avoiding general division/modulo. -/
private theorem snakeCoord_one_eq (a x y : ℕ) :
    snakeCoord a 1 x y =
      if y = 1 then 2 * a + x
      else if y = 5 then x
      else if y &&& 3 = 0 then (2 * (1 - (y >>> 2)) + 1) * a + 2
      else if y &&& 3 = 1 then 2 * a + x
      else if y &&& 3 = 2 then 2 * a + 2
      else 2 * a + 4 - x := by
  have hmod : y &&& 3 = y % 4 := by simpa using Nat.and_two_pow_sub_one_eq_mod y 2
  have hdiv : y >>> 2 = y / 4 := Nat.shiftRight_eq_div_pow y 2
  unfold snakeCoord
  rw [hmod, hdiv]
  by_cases h1 : y = 1
  · rw [ite_eq_left h1, ite_eq_left h1]
    ring
  · by_cases h5 : y = 5
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left (by omega), ite_eq_left h5]
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right (by omega), ite_eq_right h5]
      rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with hm | hm | hm | hm <;>
        simp [hm]

@[local fun_prop]
private theorem inSnake2D_one_polytime {α : Type} {enc : α ↪ List Bool} {a x y : α → ℕ}
    (ha : ComputableInPolyTime a enc encNat) (hx : ComputableInPolyTime x enc encNat)
    (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime (fun p => inSnake2D (a p) 1 (x p) (y p)) enc encBool := by
  simp_rw [inSnake2D_one_eq]
  polytime

@[local fun_prop]
private theorem snakeCoord_one_polytime {α : Type} {enc : α ↪ List Bool} {a x y : α → ℕ}
    (ha : ComputableInPolyTime a enc encNat) (hx : ComputableInPolyTime x enc encNat)
    (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime (fun p => snakeCoord (a p) 1 (x p) (y p)) enc encNat := by
  simp_rw [snakeCoord_one_eq]
  polytime

@[local fun_prop]
private theorem listBoundaryColor_polytime {α : Type} {enc : α ↪ List Bool}
    {coords : α → List ℕ} (hc : ComputableInPolyTime coords enc (encList encNat)) :
    ComputableInPolyTime (fun x => listBoundaryColor (coords x)) enc encUnary := by
  unfold listBoundaryColor
  polytime

@[local fun_prop]
private theorem onBdyList_polytime {α : Type} {enc : α ↪ List Bool}
    {coords dims : α → List ℕ} (hc : ComputableInPolyTime coords enc (encList encNat))
    (hd : ComputableInPolyTime dims enc (encList encNat)) :
    ComputableInPolyTime (fun x => onBdyList (coords x) (dims x)) enc encBool := by
  unfold onBdyList
  polytime

private theorem buildSchedule_steps_rev_polytime :
    ComputableInPolyTime (fun p : Sperner2DInstance × List Bool =>
      (buildSchedule p.1.gridExp).reverse)
      (encProd encSperner2D encBits) (encList encFoldStep) := by
  have hbs : ComputableInPolyTime buildSchedule encUnary (encList encFoldStep) := by
    unfold buildSchedule
    polytime
  exact (listReverse encFoldStep).comp (hbs.comp (by polytime))

@[local fun_prop]
private theorem foldKind_eq_polytime {α : Type} {enc : α ↪ List Bool} {f : α → FoldKind}
    {k : FoldKind} (hf : ComputableInPolyTime f enc (encFinEnum FoldKind)) :
    ComputableInPolyTime (fun x => decide (f x = k)) enc encBool :=
  (of_finite fun x : FoldKind => decide (x = k)).comp hf

private theorem traceStep_polytime :
    ComputableInPolyTime (fun p : (List ℕ ⊕ ℕ) × FoldStep => traceStep p.1 p.2)
      (encProd (encSum (encList encNat) encUnary) encFoldStep)
      (encSum (encList encNat) encUnary) := by
  unfold traceStep
  polytime

@[local fun_prop]
private theorem refinedColor_val_polytime {α : Type} {enc : α ↪ List Bool}
    {inst : α → Sperner2DInstance} {u v : α → ℕ}
    (hinst : ComputableInPolyTime inst enc encSperner2D)
    (hu : ComputableInPolyTime u enc encNat) (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun a => (refinedColor (inst a) (u a) (v a)).val) enc encUnary := by
  have heq (a : α) : (refinedColor (inst a) (u a) (v a)).val =
      let m := (inst a).gridExp
      if u a = 0 ∨ v a = 0 ∨ u a = 2 ^ (m + 1) ∨ v a = 2 ^ (m + 1) then
        if v a = 0 then 2 else if u a = 0 then 1 else 0
      else
        let rx := (u a >>> 1) + (u a &&& 1) * (v a &&& 1)
        let ry := (v a + 1) >>> 1
        if rx = 0 ∨ ry = 0 ∨ rx = 2 ^ m ∨ ry = 2 ^ m then
          if ry = 0 then 2 else if rx = 0 then 1 else 0
        else
          let out := evalCircuitOutputs (inst a).circuit (lowBits m rx ++ lowBits m ry)
          if out.getD 0 false then 1 else if out.getD 2 false then 2 else 0 := by
    dsimp only [refinedColor, Sperner2D.color, refineCoord, boundaryColor, Sperner2D.outputColor]
    simp only [Nat.shiftRight_eq_div_pow, show ∀ n : ℕ, n &&& 1 = n % 2 from fun n => by
      simp [Nat.and_two_pow_sub_one_eq_mod n 1], Nat.pow_one]
    split_ifs <;> rfl
  simp_rw [heq]
  polytime

private theorem pow_two_add_six (m a : ℕ) (ha : a < 2 ^ (2 * m + 4)) :
    3 * a + 5 < 2 ^ (2 * m + 6) := by
  have : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
  rw [show 2 * m + 6 = (2 * m + 4) + 2 by omega, Nat.pow_add, Nat.pow_add]
  rw [Nat.pow_add] at ha
  omega

private theorem lsbValue_take3_lt (l : List Bool) (m : ℕ) :
    lsbValue (l.take 3) < 2 ^ (2 * m + 6) := by
  have h1 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
  have h8 : lsbValue (l.take 3) < 8 :=
    (lsbValue_lt _).trans_le (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (List.length_take_le _ _))
  rw [Nat.pow_add]
  omega

private theorem traceStep_inv {m : ℕ} {acc : List ℕ ⊕ ℕ} {s : FoldStep}
    (hs : s ∈ buildSchedule m)
    (hinv : match acc with
      | Sum.inl coords => coords.length ≤ scheduleDim m ∧ ∀ v ∈ coords, v < 2 ^ (2 * m + 6)
      | Sum.inr c => c ≤ scheduleDim m + 1) :
    match traceStep acc s with
    | Sum.inl coords => coords.length ≤ scheduleDim m ∧ ∀ v ∈ coords, v < 2 ^ (2 * m + 6)
    | Sum.inr c => c ≤ scheduleDim m + 1 := by
  obtain ⟨hp, hin⟩ := buildSchedule_mem_bounds m s hs
  cases acc with
  | inr c => exact hinv
  | inl coords =>
    obtain ⟨hlen, hv⟩ := hinv
    have h64 := pow_two_add_six m s.param hp
    have hbc := listBoundaryColor_le_length coords
    simp only [traceStep, Sum.elim_inl]
    split_ifs with h1 _ _ h4 _ _ hW _ _ <;> try omega
    · exact ⟨hlen, hv⟩
    · exact ⟨(List.length_take_le _ _).trans hin, fun v h => hv v (List.mem_of_mem_take h)⟩
    · have := (snakeCoord_spec hW).2.2.2.1
      exact ⟨(List.length_set .. ▸ List.length_take_le _ _).trans hin,
        List.forall_mem_set_of_forall_mem (fun v h => hv v (List.mem_of_mem_take h)) (by omega)⟩

/-- `foldEval` is computable in polynomial time. -/
theorem foldEval_polytime :
    ComputableInPolyTime foldEval (encProd encSperner2D encBits) encBits := by
  let coordsFun : Sperner2DInstance × List Bool → List ℕ := fun p =>
    (List.range (scheduleDim p.1.gridExp)).map fun i => lsbValue ((p.2.drop (3 * i)).take 3)
  have hcoords : ComputableInPolyTime coordsFun (encProd encSperner2D encBits)
      (encList encNat) := by
    dsimp only [coordsFun]
    polytime
  have hfold : ComputableInPolyTime
      (fun p => (buildSchedule p.1.gridExp).reverse.foldl traceStep (Sum.inl (coordsFun p)))
      (encProd encSperner2D encBits) (encSum (encList encNat) encUnary) :=
    foldl_inv (encA := encFoldStep) (encB := encSum (encList encNat) encUnary)
      (encL := encList encFoldStep) buildSchedule_steps_rev_polytime
      ((sumInl (encList encNat) encUnary).comp hcoords) traceStep_polytime
      (inv := fun p acc => match acc with
        | Sum.inl coords => coords.length ≤ scheduleDim p.1.gridExp ∧
            ∀ v ∈ coords, v < 2 ^ (2 * p.1.gridExp + 6)
        | Sum.inr c => c ≤ scheduleDim p.1.gridExp + 1)
      (fun p => ⟨by simp [coordsFun], fun v hv => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
        exact lsbValue_take3_lt _ p.1.gridExp⟩)
      (fun _ _ _ hs hinv => traceStep_inv (List.mem_reverse.mp hs) hinv)
      (size := fun p => 1 + (2 * p.1.gridExp + 8) * (2 * (2 * p.1.gridExp + 6) + 1) +
        (2 * p.1.gridExp + 9))
      (ComputableInPolyTime.polyBounded (by polytime))
      fun p acc hinv => by
        cases acc with
        | inl coords =>
          have h1 := length_encList_le_mul encNat hinv.1 fun v h =>
            length_encNat_le_of_lt_two_pow (hinv.2 v h)
          enc_len [scheduleDim] at h1 ⊢
        | inr c =>
          enc_len [scheduleDim] at hinv ⊢
  have _ : ComputableInPolyTime (fun p : Sperner2DInstance × List Bool =>
      ((buildSchedule p.1.gridExp).reverse.foldl traceStep (Sum.inl (coordsFun p))).elim
        (fun q => (refinedColor p.1 (q.getD 0 0) (q.getD 1 0)).val) id)
      (encProd encSperner2D encBits) encUnary := sumElimWithInput hfold (by polytime) (snd _ _)
  unfold foldEval encodeColorBitsRaw colorBitPair
  dsimp only [coordsFun] at *
  refine flatMapToBitsWithInput (range.comp (by polytime)) ?_
  polytime

private theorem pullbackSimplexStep_polytime :
    ComputableInPolyTime (fun p : List (List ℕ) × FoldStep => pullbackSimplexStep p.1 p.2)
      (encProd (encList (encList encNat)) encFoldStep) (encList (encList encNat)) := by
  unfold pullbackSimplexStep
  have _ : ComputableInPolyTime (fun p : List (List ℕ) × FoldStep =>
      p.1.foldl (fun acc q => min acc (q.getD p.2.inDim 0)) ((p.1.headD []).getD p.2.inDim 0))
      (encProd (encList (encList encNat)) encFoldStep) encNat :=
    foldlWith_nat_le (encA := encList encNat) (encL := encList (encList encNat)) (encP := encUnary)
      (par := fun p : List (List ℕ) × FoldStep => p.2.inDim) (list := Prod.fst)
      (init := fun p : List (List ℕ) × FoldStep => (p.1.headD []).getD p.2.inDim 0)
      (bound := fun p : List (List ℕ) × FoldStep => (p.1.headD []).getD p.2.inDim 0)
      (step := fun d acc q => min acc (q.getD d 0)) (by polytime) (fst _ _) (by polytime)
      (by polytime) (by polytime) (fun _ => le_rfl)
      (fun _ _ _ _ hle => (Nat.min_le_left _ _).trans hle)
  polytime

/-- `extractSperner2D` is computable in polynomial time. -/
theorem extractSperner2D_polytime :
    ComputableInPolyTime extractSperner2D (encProd encSperner2D encBits) encBits := by
  let pts0Fun : Sperner2DInstance × List Bool → List (List ℕ) := fun p =>
    let d := scheduleDim p.1.gridExp
    (List.range (d + 1)).map fun c =>
      let slice := (p.2.tail.drop (c * (3 * d))).take (3 * d)
      (List.range d).map fun i => lsbValue ((slice.drop (3 * i)).take 3)
  have hpts0 : ComputableInPolyTime pts0Fun (encProd encSperner2D encBits)
      (encList (encList encNat)) := by
    dsimp only [pts0Fun]
    polytime
  have hfold : ComputableInPolyTime (fun p => pullbackSimplex p.1.gridExp (pts0Fun p))
      (encProd encSperner2D encBits) (encList (encList encNat)) :=
    foldl_inv (encA := encFoldStep) (encB := encList (encList encNat))
      (encL := encList encFoldStep) buildSchedule_steps_rev_polytime hpts0
      pullbackSimplexStep_polytime
      (inv := fun p pts => pts.length ≤ scheduleDim p.1.gridExp + 1 ∧
        ∀ q ∈ pts, q.length ≤ scheduleDim p.1.gridExp ∧ ∀ v ∈ q, v < 2 ^ (2 * p.1.gridExp + 6))
      (fun p => ⟨by simp [pts0Fun], fun q hq => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp hq
        refine ⟨by simp, fun v hv => ?_⟩
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
        exact lsbValue_take3_lt _ p.1.gridExp⟩)
      (fun p pts s hs hinv => by
        obtain ⟨hlen, hqall⟩ := hinv
        obtain ⟨hp, hin⟩ := buildSchedule_mem_bounds p.1.gridExp s (List.mem_reverse.mp hs)
        have h64 := pow_two_add_six p.1.gridExp s.param hp
        have htake : (pts.take (s.inDim + 1)).length ≤ scheduleDim p.1.gridExp + 1 :=
          (List.length_take_le _ _).trans (by omega)
        unfold pullbackSimplexStep
        by_cases h1 : s.kind = .padDim
        · exact ite_eq_left h1 ▸ ⟨hlen, hqall⟩
        · rw [ite_eq_right h1]
          by_cases h2 : s.kind = .addDim
          · rw [ite_eq_left h2]
            refine ⟨by simpa using htake, fun q hq => ?_⟩
            obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
            exact ⟨(List.length_take_le _ _).trans hin,
              fun v hv => (hqall q0 (List.mem_of_mem_take hq0)).2 v (List.mem_of_mem_take hv)⟩
          · rw [ite_eq_right h2]
            refine ⟨by simpa using htake, fun q hq => ?_⟩
            obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
            exact ⟨(List.length_set .. ▸ List.length_take_le _ _).trans hin,
              List.forall_mem_set_of_forall_mem (fun v hv => (hqall q0 (List.mem_of_mem_take hq0)).2
                v (List.mem_of_mem_take hv)) (by omega)⟩)
      (size := fun p => (2 * p.1.gridExp + 9) *
        (2 * ((2 * p.1.gridExp + 8) * (2 * (2 * p.1.gridExp + 6) + 1)) + 1))
      (ComputableInPolyTime.polyBounded (by polytime))
      fun p pts hinv => length_encList_le_mul (encList encNat) hinv.1 fun q hq =>
        length_encList_le_mul encNat (hinv.2 q hq).1 fun v hv =>
          length_encNat_le_of_lt_two_pow ((hinv.2 q hq).2 v hv)
  unfold extractSperner2D Sperner2D.encodeTriangle
  dsimp only [pts0Fun] at hfold ⊢
  polytime

/-! ### `PPAD`-hardness of `BrouwerF1` -/

end Brouwer

open Brouwer

private theorem encodeGridPoint_cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (p : Fin d₂ → ℕ) :
    encodeGridPoint p = encodeGridPoint (fun i : Fin d₁ => p (i.cast h)) := by
  simp only [encodeGridPoint, encodeGridPointList]
  congr 2
  exact List.ext_getElem (by simp [h]) fun _ _ _ => by simp

private theorem decodeColorBitsRaw_cast {d₁ d₂ n : ℕ} (hd : d₁ = d₂) (hn : n < d₁ + 1) :
    decodeColorBitsRaw d₂ (encodeColorBitsRaw d₁ n) = n := by
  rw [← hd, decodeColorBitsRaw_encodeColorBitsRaw (by omega)]

private theorem compiled_isValidCircuit {inst : Sperner2DInstance} {circ : CircuitCode}
    (hsem : ∀ u, u.length = 3 * scheduleDim inst.gridExp →
      evalCircuitOutputs circ u = foldEval (inst, u)) :
    (⟨scheduleDim inst.gridExp, circ⟩ : BrouwerF1Instance).IsValidCircuit := by
  obtain ⟨hd, hTv, hdims8⟩ := foldedTriple_spec inst
  set finalT := foldedTriple inst
  rw [BrouwerF1Instance.isValidCircuit_iff]
  intro p hp
  rw [BrouwerF1Instance.isValidAt_iff]
  have hbits : (⟨scheduleDim inst.gridExp, circ⟩ : BrouwerF1Instance).evalColorBits p =
      encodeColorBits finalT.d (finalT.color (fun i : Fin finalT.d => p (i.cast hd))) := by
    dsimp only [BrouwerF1Instance.evalColorBits]
    rw [hsem _ (length_encodeGridPoint p), encodeGridPoint_cast hd p,
      foldEval_eq_encodeColorBits inst _ (fun i => hp (i.cast hd))]
  refine ⟨(isValidColorBits_iff _ _).mpr ?_, fun ⟨i, hi⟩ => ?_⟩
  · have hcb : encodeColorBits finalT.d (finalT.color (fun i : Fin finalT.d => p (i.cast hd))) =
        encodeColorBits (scheduleDim inst.gridExp)
          ((finalT.color (fun i : Fin finalT.d => p (i.cast hd))).cast (congrArg (· + 1) hd)) := by
      simp only [encodeColorBits, hd, Fin.val_cast]
    simp [hbits, hcb]
  · have hgrid : finalT.InGrid (fun j : Fin finalT.d => p (j.cast hd)) :=
      (ColoringTriple.inGrid_iff _ _).mpr fun j => hdims8 j ▸ hp _
    have hon : finalT.OnBoundary (fun j : Fin finalT.d => p (j.cast hd)) :=
      (ColoringTriple.onBoundary_iff _ _).mpr ⟨hgrid, i.cast hd.symm, by simpa [hdims8] using hi⟩
    have hcol := ((ColoringTriple.isValid_iff _).mp hTv).2 _ hon
    apply Fin.ext
    rw [BrouwerF1Instance.color_eq, val_decodeColorBits, hbits, encodeColorBits]
    dsimp only
    rw [decodeColorBitsRaw_cast hd (finalT.color _).isLt, hcol,
      ← listBoundaryColor_ofFn (fun j : Fin finalT.d => p (j.cast hd)), ← listBoundaryColor_ofFn p]
    exact congrArg listBoundaryColor (List.ext_getElem (by simp [hd]) fun _ _ _ => by simp)

/-- `Sperner2D` reduces in polynomial time to `BrouwerF1` ([ChenDengTeng2009], Section 7.2). -/
theorem Sperner2D_searchReducible_BrouwerF1 :
    SearchReducible encSperner2D encBrouwerF1 Sperner2D BrouwerF1 := by
  have hsd : ComputableInPolyTime (fun inst : Sperner2DInstance => scheduleDim inst.gridExp)
      encSperner2D encUnary := by
    unfold scheduleDim
    polytime
  obtain ⟨circ, hcircPoly, hcircSem⟩ := exists_uniformCircuitCodes
    (n := fun inst : Sperner2DInstance => 3 * scheduleDim inst.gridExp)
    (m := fun inst : Sperner2DInstance => 2 * scheduleDim inst.gridExp)
    (by polytime) (by polytime) foldEval_polytime (fun inst u _ => length_foldEval inst u)
  refine SearchReducible.of_isTotalSearch BrouwerF1_isTotalSearch
    (f := fun inst => ⟨scheduleDim inst.gridExp, circ inst⟩)
    (encBrouwerF1_mk_polyTime hsd hcircPoly) extractSperner2D_polytime ?_
  intro inst w hw
  have hd := foldedTriple_d inst
  set finalT := foldedTriple inst
  have hvalid := compiled_isValidCircuit (inst := inst) (hcircSem inst)
  obtain ⟨body, rfl, hbody⟩ := (brouwerF1_of_isValidCircuit_iff hvalid w).mp hw
  obtain ⟨_, hbody_col, hbody_adj⟩ :=
    (BrouwerF1Instance.isPanchromaticSimplexWitness_iff _ _).mp hbody
  set q : Fin (finalT.d + 1) → Fin finalT.d → ℕ := fun c i =>
    decodeSimplex (scheduleDim inst.gridExp) body (c.cast (congrArg (· + 1) hd)) (i.cast hd)
  have hqIdx : finalT.IsIndexedSimplex q := by
    rw [ColoringTriple.isIndexedSimplex_iff]
    refine ⟨fun c => (ColoringTriple.inGrid_iff _ _).mpr fun i => by
      rw [foldedTriple_dims inst i]
      exact decodeSimplex_lt _ _ _ _, fun c => ?_, fun c₁ c₂ i => hbody_adj _ _ _⟩
    have hcb := hbody_col (c.cast (congrArg (· + 1) hd))
    dsimp only [BrouwerF1Instance.evalColorBits] at hcb
    rw [hcircSem inst _ (length_encodeGridPoint _), encodeGridPoint_cast hd _,
      foldEval_eq_encodeColorBits inst (q c) (fun i => decodeSimplex_lt _ _ _ _)] at hcb
    have hval := congrArg (decodeColorBitsRaw (scheduleDim inst.gridExp)) hcb
    simp only [encodeColorBits] at hval
    rw [decodeColorBitsRaw_cast hd (finalT.color (q c)).isLt,
      decodeColorBitsRaw_encodeColorBitsRaw (by omega)] at hval
    exact Fin.ext (by simpa using hval)
  exact extractSperner2D_spec hqIdx fun _ _ => rfl

/-- `BrouwerF1` is `PPAD`-hard under polynomial-time search reductions ([ChenDengTeng2009],
Theorem 4.6 for `f₁ = 3`). This establishes the `PPAD`-hardness direction; membership in `PPAD`
and `PPAD`-completeness are proved separately. -/
theorem BrouwerF1_searchHard : SearchHard @PPAD encBrouwerF1 BrouwerF1 :=
  Sperner2D_searchHard.trans Sperner2D_searchReducible_BrouwerF1

/-! ### Inline boundary and schedule witnesses -/

private example : scheduleDim 0 = 8 ∧ scheduleDim 1 = 10 ∧ (buildSchedule 0).length = 12 ∧
    refineCoord 0 0 = (0, 0) ∧ refineCoord 1 0 = (0, 0) ∧
    refineCoord 0 1 = (0, 1) ∧ refineCoord 1 1 = (1, 1) := by decide

end Cslib.Complexity
