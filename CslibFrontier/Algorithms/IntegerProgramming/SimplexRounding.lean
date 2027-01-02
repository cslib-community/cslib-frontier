/-
Copyright (c) 2027 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.IntegerProgramming.SimplexBasis
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Rat.DotProduct
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive rational simplex volume-doubling rounding

Implements Lenstra's (1983) and Schrijver's (1986, Section 18.4) constructive rational simplex
volume-doubling rounding `simplexRound` atop `buildSimplex` without irrational square roots or
bit-length drift across iterations.

## Main definitions

* `encSimplexExpandInput`: multi-tape binary encoding of `(((S, fuel), origin), vertices)`.
* `simplexCenter`, `simplexInnerRadius`, `simplexOuterRadius`, `simplexRoundRatio`,
  `simplexExpandFuel`, `simplexExpand`, `simplexRound`.

## Main results

* `simplexOuterRadius_eq_roundRatio_mul_innerRadius`, `simplexOuterRadius_div_innerRadius`,
  `simplexExpand_one`, `simplexExpand_steps_le_log2`, `simplexExpand_spec`,
  `simplexRound_eq_empty_iff`, `buildSimplex_eq_hyperplane_iff`, `simplexRound_hyperplane_spec`,
  `simplexRound_hyperplane_over`, `simplexRound_hyperplane_bounds`,
  `simplexRound_fullSimplex_sandwich`, `simplexRound_fullSimplex_spec`,
  `simplexRound_fullSimplex_bounds`, `computableInPolyTime_simplexExpandFuel`,
  `computableInPolyTime_simplexExpand`, `computableInPolyTime_simplexRound`.

## Attribution

Greenfield formalization in `cslib-frontier` (Apache-2.0); no external Lean repositories copied.
Simplex-ball containment mirrors Edward Lockhart's simplex-sandwich construction in
`CslibFrontier/Foundations/Geometry/Flatness.lean`
(`https://github.com/cslib-community/cslib-frontier`, commit
`5b0d2ec5d2afd4884e1cd41c92831dd7e9209a92`, Apache-2.0). Builds read-only on Apache-2.0 modules by
Edward Lockhart, Brandon Weeks, Samuel Schlesinger, Christian Reitwiessner, Erik Demaine, Anton
Kovsharov, Karn Seth, and OpenAI.

## References

* [H. W. Lenstra Jr., *Integer Programming with a Fixed Number of Variables*][Lenstra1983]
* [A. Schrijver, *Theory of Linear and Integer Programming*][Schrijver1986], Section 18.4
* [O. Regev, *Lattices in Computer Science, Lecture 5: Integer Programming*][Regev2004IP], Sec. 1
* [D. N. Dadush, *Integer Programming, Lattice Algorithms, and Deterministic Volume
  Estimation*][Dadush2012Thesis], Section 7.1 (pp. 221-223)
-/

public section

namespace Cslib.Algorithms.IntegerProgramming

open Finset Matrix Cslib.Complexity Cslib.LinearAlgebra
open Mathlib.Tactic.Matrix (ofList ofList_apply)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped Nat

/-! ### 1. Encodings and geometric sandwich constants -/

/-- Binary encoding of `(((S, fuel), origin), vertices)` for `simplexExpand`: left-nested
`encProd` framing pairing `IntLPSystem.enc S` with unary `encUnary fuel`, then framed with
`encList encRat origin`, and finally paired with `encRatMatrixRows vertices`. -/
abbrev encSimplexExpandInput : ((IntLPSystem × ℕ) × List ℚ) × List (List ℚ) ↪ List Bool :=
  encProd (encProd (encProd IntLPSystem.enc encUnary) (encList encRat)) encRatMatrixRows

/-- Barycenter `p = (1 / (d + 1), ..., 1 / (d + 1))` of the standard `d`-simplex. -/
@[expose] def simplexCenter (d : ℕ) : Fin d → ℚ := fun _ => 1 / ((d + 1 : ℕ) : ℚ)

/-- Coordinate evaluation of `simplexCenter`. -/
@[simp, scoped grind =]
theorem simplexCenter_apply (d : ℕ) (j : Fin d) :
    simplexCenter d j = 1 / ((d + 1 : ℕ) : ℚ) := rfl

/-- Inner Euclidean radius `r = 1 / (d * (d + 1))` inscribed in the standard `d`-simplex. -/
@[expose] def simplexInnerRadius (d : ℕ) : ℚ := 1 / ((d : ℚ) * ((d + 1 : ℕ) : ℚ))

/-- Outer Euclidean radius `R = 3 * d` containing `[-2, 2]^d` around `simplexCenter d`. -/
@[expose] def simplexOuterRadius (d : ℕ) : ℚ := 3 * (d : ℚ)

/-- Aspect ratio `R / r = 3 * d^2 * (d + 1)` of the constructive simplex rounding sandwich. -/
@[expose] def simplexRoundRatio (d : ℕ) : ℕ := 3 * d ^ 2 * (d + 1)

/-- For `1 ≤ d`, `simplexInnerRadius d` is strictly positive. -/
theorem simplexInnerRadius_pos {d : ℕ} (hd : 1 ≤ d) : 0 < simplexInnerRadius d :=
  one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr (Nat.succ_pos d)))

/-- `simplexInnerRadius d` is nonnegative. -/
theorem simplexInnerRadius_nonneg (d : ℕ) : 0 ≤ simplexInnerRadius d :=
  one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg _))

/-- `simplexOuterRadius d` is nonnegative. -/
theorem simplexOuterRadius_nonneg (d : ℕ) : 0 ≤ simplexOuterRadius d :=
  mul_nonneg (by norm_num) (Nat.cast_nonneg d)

scoped grind_pattern simplexInnerRadius_nonneg => simplexInnerRadius d
scoped grind_pattern simplexOuterRadius_nonneg => simplexOuterRadius d

/-- Division-free aspect-ratio identity `R = (3 d^2 (d + 1)) * r`, holding for all `d`. -/
theorem simplexOuterRadius_eq_roundRatio_mul_innerRadius (d : ℕ) :
    simplexOuterRadius d = (simplexRoundRatio d : ℚ) * simplexInnerRadius d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [simplexOuterRadius, simplexRoundRatio]
  · simp only [simplexOuterRadius, simplexInnerRadius, simplexRoundRatio]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr hd.ne']

/-- Exact aspect-ratio identity `simplexOuterRadius d / simplexInnerRadius d = 3 d^2 (d + 1)`
for positive dimension `1 ≤ d`. -/
@[simp, scoped grind =]
theorem simplexOuterRadius_div_innerRadius {d : ℕ} (hd : 1 ≤ d) :
    simplexOuterRadius d / simplexInnerRadius d = (simplexRoundRatio d : ℚ) :=
  (div_eq_iff (simplexInnerRadius_pos hd).ne').mpr
    (simplexOuterRadius_eq_roundRatio_mul_innerRadius d)

/-! ### 2. Volume-doubling expansion loop and `simplexRound` -/

/-- Unary polynomial fuel bound for `D`-free termination of volume-doubling expansion. -/
def simplexExpandFuel (S : IntLPSystem) : ℕ :=
  S.numVars * S.numVars + 2 * S.numVars + (2 * S.numVars + 1) * vertBitCap S + 3

/-- Explicit formula for `simplexExpandFuel S`. -/
theorem simplexExpandFuel_eq (S : IntLPSystem) :
    simplexExpandFuel S =
      S.numVars * S.numVars + 2 * S.numVars + (2 * S.numVars + 1) * vertBitCap S + 3 := by rfl

private def checkExpandCoord (S : IntLPSystem) (cap : ℕ) (v₀ : List ℚ) (Minv : RatTable)
    (j : ℕ) : Option (ℕ × List ℚ) :=
  let rowJ := normalizedRatRow Minv j
  let base := Mathlib.Tactic.Matrix.ListMatrix.dotProduct S.numVars rowJ v₀
  (lpExtremeProbe S (clearRow rowJ) fun v =>
    let y := Mathlib.Tactic.Matrix.ListMatrix.dotProduct S.numVars rowJ v - base
    vecWithinBits cap S.numVars v && (decide (2 < y) || decide (y < -2))).map (j, ·)

private def expandStep (S : IntLPSystem) (cap : ℕ) (v₀ : List ℚ) (vs : List (List ℚ)) :
    List (List ℚ) :=
  let Minv := ratMatrixInvViaSolve (edgeTable S.numVars v₀ vs)
  match (List.range S.numVars).findSome? (checkExpandCoord S cap v₀ Minv) with
  | some (j, v') => vs.set j v'
  | none => vs

/-- Volume-doubling expansion loop iterating `expandStep` for `fuel` rounds. -/
def simplexExpand (S : IntLPSystem) (fuel : ℕ) (origin : List ℚ) (vertices : List (List ℚ)) :
    List (List ℚ) :=
  (expandStep S (vertBitCap S) origin)^[fuel] vertices

/-- Zero rounds of `simplexExpand` leave the vertex list unchanged. -/
@[simp, scoped grind =]
theorem simplexExpand_zero (S : IntLPSystem) (origin : List ℚ) (vertices : List (List ℚ)) :
    simplexExpand S 0 origin vertices = vertices := by rfl

/-- Additive composition law for `simplexExpand` iteration counts. -/
theorem simplexExpand_add (S : IntLPSystem) (m n : ℕ) (origin : List ℚ)
    (vertices : List (List ℚ)) :
    simplexExpand S (m + n) origin vertices =
      simplexExpand S m origin (simplexExpand S n origin vertices) :=
  Function.iterate_add_apply _ m n vertices

/-- Constructive rational simplex rounding (`buildSimplex` followed by `simplexExpand`). -/
def simplexRound (S : IntLPSystem) : SimplexRoundResult :=
  match buildSimplex S with
  | .empty => .empty
  | .hyperplane w rhs => .hyperplane w rhs
  | .fullSimplex v₀ M _ =>
    let d := S.numVars
    let vs₀ := (List.range d).map fun j => (List.range d).map fun i => v₀.getD i 0 + M.entry i j
    let vs := simplexExpand S (simplexExpandFuel S) v₀ vs₀
    let M' := edgeTable d v₀ vs
    .fullSimplex v₀ M' (ratMatrixInvViaSolve M')

/-- Explicit defining equation for `simplexRound S` via `buildSimplex S` and `simplexExpand`. -/
theorem simplexRound_eq (S : IntLPSystem) :
    simplexRound S = match buildSimplex S with
      | .empty => .empty
      | .hyperplane w rhs => .hyperplane w rhs
      | .fullSimplex v₀ M _ =>
        let vs := simplexExpand S (simplexExpandFuel S) v₀ ((List.range S.numVars).map fun j =>
          (List.range S.numVars).map fun i => v₀.getD i 0 + M.entry i j)
        let M' := edgeTable S.numVars v₀ vs
        .fullSimplex v₀ M' (ratMatrixInvViaSolve M') := by rfl

/-! ### 3. Volume-doubling step, logarithmic fuel bound, and `D`-free termination -/

private theorem invCoord_eq_dotSub {d : ℕ} {v₀ : List ℚ} {vs : List (List ℚ)}
    (hdet : (edgeMatrix d v₀ vs).det ≠ 0) (j : Fin d) (v : List ℚ) :
    let Minv := ratMatrixInvViaSolve (edgeTable d v₀ vs)
    Mathlib.Tactic.Matrix.ListMatrix.dotProduct d (normalizedRatRow Minv j.val) v -
        Mathlib.Tactic.Matrix.ListMatrix.dotProduct d (normalizedRatRow Minv j.val) v₀ =
      ((edgeMatrix d v₀ vs)⁻¹ *ᵥ (ofList d v - ofList d v₀)) j := by
  intro Minv
  rw [Mathlib.Tactic.Matrix.ListMatrix.dotProduct_eq,
    Mathlib.Tactic.Matrix.ListMatrix.dotProduct_eq, edgeTable_inv_row hdet j, ← dotProduct_sub]
  rfl

private theorem expandStep_fixed_bound {S : IntLPSystem} {D : ℚ} (hB : S.HasBoxBound D)
    {v₀ : List ℚ} {vs : List (List ℚ)}
    (hdet : (edgeMatrix S.numVars v₀ vs).det ≠ 0)
    (hnone : ∀ j : Fin S.numVars,
      checkExpandCoord S (vertBitCap S) v₀ (ratMatrixInvViaSolve (edgeTable S.numVars v₀ vs))
        j.val = none)
    {x : Fin S.numVars → ℚ} (hx : S.Satisfies x) (j : Fin S.numVars) :
    |((edgeMatrix S.numVars v₀ vs)⁻¹ *ᵥ (x - ofList S.numVars v₀)) j| ≤ 2 := by
  let rowJ := normalizedRatRow (ratMatrixInvViaSolve (edgeTable S.numVars v₀ vs)) j.val
  have hprobe : lpExtremeProbe S (clearRow rowJ) (fun v =>
      let y := Mathlib.Tactic.Matrix.ListMatrix.dotProduct S.numVars rowJ v -
        Mathlib.Tactic.Matrix.ListMatrix.dotProduct S.numVars rowJ v₀
      vecWithinBits (vertBitCap S) S.numVars v && (decide (2 < y) || decide (y < -2))) = none := by
    simpa [checkExpandCoord, rowJ] using hnone j
  obtain ⟨vMax, vMin, hl1, hv1, hf1, ho1, hl2, hv2, hf2, ho2⟩ :=
    lpExtremeProbe_eq_none hB ⟨x, hx⟩ hprobe
  simp only [vecWithinBits_of_isVertex hl1 hv1, vecWithinBits_of_isVertex hl2 hv2, Bool.true_and,
    Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hf1 hf2
  rw [invCoord_eq_dotSub hdet j vMax] at hf1
  rw [invCoord_eq_dotSub hdet j vMin] at hf2
  have hscale : objVec S.numVars (clearRow rowJ) =
      (rowDenomProd rowJ : ℚ) • fun i => (edgeMatrix S.numVars v₀ vs)⁻¹ j i := funext fun i => by
    rw [objVec_apply, Pi.smul_apply, smul_eq_mul, clearRow_getD,
      congrFun (edgeTable_inv_row hdet j) i]
  have hpos : (0 : ℚ) < rowDenomProd rowJ := Nat.cast_pos.mpr (rowDenomProd_pos rowJ)
  have hup := le_of_mul_le_mul_left (by simpa [hscale, smul_dotProduct] using ho1 x hx) hpos
  have hlo := le_of_mul_le_mul_left (by simpa [hscale, smul_dotProduct] using ho2 x hx) hpos
  simp only [mulVec, dotProduct_sub] at hf1 hf2 ⊢
  exact abs_le.mpr ⟨by linarith [hf2.2], by linarith [hf1.1]⟩

private theorem expandStep_preserves_ker {S : IntLPSystem}
    (hker : ∀ u : Fin S.numVars → ℚ, S.matrixQ *ᵥ u = 0 → u = 0)
    {v₀ : List ℚ} {vs : List (List ℚ)} (hvs_len : vs.length = S.numVars)
    (hvs_vert : ∀ v ∈ vs, S.IsVertex (ofList S.numVars v))
    (hdet : (edgeMatrix S.numVars v₀ vs).det ≠ 0) :
    let vs' := expandStep S (vertBitCap S) v₀ vs
    vs'.length = S.numVars ∧ (∀ v ∈ vs', S.IsVertex (ofList S.numVars v)) ∧
      (edgeMatrix S.numVars v₀ vs').det ≠ 0 ∧
      ((vs' = vs ∧ ∀ j : Fin S.numVars,
          checkExpandCoord S (vertBitCap S) v₀
            (ratMatrixInvViaSolve (edgeTable S.numVars v₀ vs)) j.val = none) ∨
        2 * |(edgeMatrix S.numVars v₀ vs).det| < |(edgeMatrix S.numVars v₀ vs').det|) := by
  dsimp only
  cases hfind : (List.range S.numVars).findSome?
      (checkExpandCoord S (vertBitCap S) v₀ (ratMatrixInvViaSolve (edgeTable S.numVars v₀ vs))) with
  | some p =>
    obtain ⟨j, hj_mem, hchk⟩ := List.exists_of_findSome?_eq_some hfind
    obtain ⟨v', hp, rfl⟩ := Option.map_eq_some_iff.mp hchk
    obtain ⟨hok, hsrc⟩ := lpExtremeProbe_eq_some hp
    have hj_lt : j < S.numVars := List.mem_range.mp hj_mem
    have hv'_vert : S.IsVertex (ofList S.numVars v') :=
      hsrc.elim (fun h => (lpMaxVertex_of_eq_some hker h).2.1)
        (fun h => (lpMaxVertex_of_eq_some hker h).2.1)
    have hgt2 : 2 < |((edgeMatrix S.numVars v₀ vs)⁻¹ *ᵥ
        (ofList S.numVars v' - ofList S.numVars v₀)) ⟨j, hj_lt⟩| := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        invCoord_eq_dotSub hdet ⟨j, hj_lt⟩] at hok
      exact hok.2.elim (fun h => h.trans_le (le_abs_self _))
        (fun h => lt_of_lt_of_le (by linarith) (neg_le_abs _))
    have hvs'_eq : expandStep S (vertBitCap S) v₀ vs = vs.set j v' := by simp [expandStep, hfind]
    have hdouble : 2 * |(edgeMatrix S.numVars v₀ vs).det| <
        |(edgeMatrix S.numVars v₀ (expandStep S (vertBitCap S) v₀ vs)).det| := by
      rw [hvs'_eq, abs_det_edgeMatrix_set hvs_len.ge hdet ⟨j, hj_lt⟩]
      exact mul_lt_mul_of_pos_right hgt2 (abs_pos.mpr hdet)
    refine ⟨by rw [hvs'_eq, List.length_set, hvs_len], fun v hv =>
      (List.mem_or_eq_of_mem_set (hvs'_eq ▸ hv)).elim (hvs_vert v) (· ▸ hv'_vert),
      abs_pos.mp (lt_of_le_of_lt (by positivity) hdouble), Or.inr hdouble⟩
  | none =>
    rw [show expandStep S (vertBitCap S) v₀ vs = vs by simp [expandStep, hfind]]
    exact ⟨hvs_len, hvs_vert, hdet, Or.inl ⟨rfl, fun k =>
      List.findSome?_eq_none_iff.mp hfind k.val (List.mem_range.mpr k.isLt)⟩⟩

private theorem simplexExpand_preserves_ker {S : IntLPSystem}
    (hker : ∀ u : Fin S.numVars → ℚ, S.matrixQ *ᵥ u = 0 → u = 0)
    {v₀ : List ℚ} {vs₀ : List (List ℚ)} (hvs_len : vs₀.length = S.numVars)
    (hvs_vert : ∀ v ∈ vs₀, S.IsVertex (ofList S.numVars v))
    (hdet₀ : (edgeMatrix S.numVars v₀ vs₀).det ≠ 0) (t : ℕ) :
    let vs := simplexExpand S t v₀ vs₀
    vs.length = S.numVars ∧ (∀ v ∈ vs, S.IsVertex (ofList S.numVars v)) ∧
      (edgeMatrix S.numVars v₀ vs).det ≠ 0 := by
  induction t with
  | zero => exact ⟨hvs_len, hvs_vert, hdet₀⟩
  | succ k ih =>
    obtain ⟨hlen, hvert, hdet⟩ := ih
    rw [show simplexExpand S (k + 1) v₀ vs₀ =
      expandStep S (vertBitCap S) v₀ (simplexExpand S k v₀ vs₀) from
        Function.iterate_succ_apply' _ _ _]
    obtain ⟨hlen', hvert', hdet', -⟩ := expandStep_preserves_ker hker hlen hvert hdet
    exact ⟨hlen', hvert', hdet'⟩

/-- Single volume-doubling step: either `|M⁻¹(x - v₀)|_∞ ≤ 2` on `P` or `|det|` strictly doubles. -/
theorem simplexExpand_one {S : IntLPSystem} {D : ℚ} (hB : S.HasBoxBound D)
    {v₀ : List ℚ} {vs : List (List ℚ)} (hvs_len : vs.length = S.numVars)
    (hvs_vert : ∀ v ∈ vs, S.IsVertex (ofList S.numVars v))
    (hdet : (edgeMatrix S.numVars v₀ vs).det ≠ 0) :
    let vs' := simplexExpand S 1 v₀ vs
    vs'.length = S.numVars ∧ (∀ v ∈ vs', S.IsVertex (ofList S.numVars v)) ∧
      (edgeMatrix S.numVars v₀ vs').det ≠ 0 ∧
      ((vs' = vs ∧ ∀ x, S.Satisfies x → ∀ j : Fin S.numVars,
          |((edgeMatrix S.numVars v₀ vs)⁻¹ *ᵥ (x - ofList S.numVars v₀)) j| ≤ 2) ∨
        2 * |(edgeMatrix S.numVars v₀ vs).det| < |(edgeMatrix S.numVars v₀ vs').det|) := by
  dsimp only
  rw [show simplexExpand S 1 v₀ vs = expandStep S (vertBitCap S) v₀ vs from
    congrFun (Function.iterate_one _) vs]
  have hker : ∀ u : Fin S.numVars → ℚ, S.matrixQ *ᵥ u = 0 → u = 0 := fun u hu => by
    rcases Nat.eq_zero_or_pos S.numVars with hd0 | hd_pos
    · exact funext fun i => Fin.elim0 (hd0 ▸ i)
    · exact hB.mulVec_eq_zero
        ⟨_, (hvs_vert _ (List.getElem_mem (hvs_len.symm ▸ hd_pos))).satisfies⟩ u hu
  obtain ⟨hlen, hvert, hdet', hdisj⟩ := expandStep_preserves_ker hker hvs_len hvs_vert hdet
  exact ⟨hlen, hvert, hdet', hdisj.imp
    (fun ⟨heq, hnone⟩ => ⟨heq, fun x hx j => expandStep_fixed_bound hB hdet hnone hx j⟩) id⟩

private theorem simplexExpand_iterate_inv {S : IntLPSystem} {D : ℚ} (hB : S.HasBoxBound D)
    {v₀ : List ℚ} {vs₀ : List (List ℚ)} (hvs_len : vs₀.length = S.numVars)
    (hvs_vert : ∀ v ∈ vs₀, S.IsVertex (ofList S.numVars v))
    (hdet₀ : (edgeMatrix S.numVars v₀ vs₀).det ≠ 0) (t : ℕ) :
    let vs := simplexExpand S t v₀ vs₀
    vs.length = S.numVars ∧ (∀ v ∈ vs, S.IsVertex (ofList S.numVars v)) ∧
      (edgeMatrix S.numVars v₀ vs).det ≠ 0 ∧
      ((simplexExpand S 1 v₀ vs = vs ∧ ∀ x, S.Satisfies x → ∀ j : Fin S.numVars,
          |((edgeMatrix S.numVars v₀ vs)⁻¹ *ᵥ (x - ofList S.numVars v₀)) j| ≤ 2) ∨
        (2 : ℚ) ^ t * |(edgeMatrix S.numVars v₀ vs₀).det| ≤
          |(edgeMatrix S.numVars v₀ vs).det|) := by
  induction t with
  | zero => exact ⟨hvs_len, hvs_vert, hdet₀, Or.inr (by simp [simplexExpand])⟩
  | succ k ih =>
    obtain ⟨hlen, hvert, hdet, hdisj⟩ := ih
    dsimp only
    rw [show simplexExpand S (k + 1) v₀ vs₀ =
      simplexExpand S 1 v₀ (simplexExpand S k v₀ vs₀) from Function.iterate_succ_apply' _ _ _]
    rcases hdisj with ⟨hfix, hdone⟩ | hpow
    · rw [hfix]
      exact ⟨hlen, hvert, hdet, Or.inl ⟨hfix, hdone⟩⟩
    · obtain ⟨hlen', hvert', hdet', hstep⟩ := simplexExpand_one hB hlen hvert hdet
      refine ⟨hlen', hvert', hdet', hstep.elim (fun ⟨heq, hdone⟩ =>
        Or.inl ⟨by rw [heq, heq], heq.symm ▸ hdone⟩) (fun hdouble => Or.inr ?_)⟩
      have hmul : (2 : ℚ) ^ (k + 1) * |(edgeMatrix S.numVars v₀ vs₀).det| =
          2 * ((2 : ℚ) ^ k * |(edgeMatrix S.numVars v₀ vs₀).det|) := by
        rw [pow_succ']
        ring
      linarith [mul_le_mul_of_nonneg_left hpow (show (0 : ℚ) ≤ 2 by norm_num)]

private theorem simplexExpand_terminates_of_fuel {S : IntLPSystem} {D : ℚ} (hB : S.HasBoxBound D)
    {M_ent : ℕ} (hM : S.EntryBound M_ent) {v₀ : List ℚ} (hv₀ : S.IsVertex (ofList S.numVars v₀))
    {vs₀ : List (List ℚ)} (hvs_len : vs₀.length = S.numVars)
    (hvs_vert : ∀ v ∈ vs₀, S.IsVertex (ofList S.numVars v))
    (hdet₀ : (edgeMatrix S.numVars v₀ vs₀).det ≠ 0) {B_v : ℚ}
    (hBv : ∀ v : Fin S.numVars → ℚ, S.IsVertex v → ∀ i, |v i| ≤ B_v) {t : ℕ}
    (ht : (S.numVars.factorial : ℚ) * (2 * B_v) ^ S.numVars *
      ((S.numVars.factorial * M_ent ^ S.numVars : ℕ) : ℚ) ^ (S.numVars + 1) < (2 : ℚ) ^ t) :
    let d := S.numVars
    let vs := simplexExpand S t v₀ vs₀
    vs.length = d ∧ (∀ v ∈ vs, S.IsVertex (ofList d v)) ∧ (edgeMatrix d v₀ vs).det ≠ 0 ∧
      ∀ x, S.Satisfies x → ∀ j : Fin d, |((edgeMatrix d v₀ vs)⁻¹ *ᵥ (x - ofList d v₀)) j| ≤ 2 := by
  dsimp only
  obtain ⟨hlen, hvert, hdet, hdisj⟩ := simplexExpand_iterate_inv hB hvs_len hvs_vert hdet₀ t
  refine ⟨hlen, hvert, hdet, hdisj.elim And.right fun hpow => False.elim ?_⟩
  let vs := simplexExpand S t v₀ vs₀
  let v_init : Fin (S.numVars + 1) → Fin S.numVars → ℚ :=
    Fin.cons (ofList S.numVars v₀) fun j => ofList S.numVars (vs₀[j.val]'(hvs_len.symm ▸ j.isLt))
  let v_fin : Fin (S.numVars + 1) → Fin S.numVars → ℚ :=
    Fin.cons (ofList S.numVars v₀) fun j => ofList S.numVars (vs[j.val]'(hlen.symm ▸ j.isLt))
  have hM0 : edgeMatrix S.numVars v₀ vs₀ = Matrix.of fun i j => v_init j.succ i - v_init 0 i :=
    edgeMatrix_of_vertices hvs_len
  have hMf : edgeMatrix S.numVars v₀ vs = Matrix.of fun i j => v_fin j.succ i - v_fin 0 i :=
    edgeMatrix_of_vertices hlen
  obtain ⟨hQ_pos, hlow⟩ := abs_edgeMatrix_det_ge hM
    (Fin.cases hv₀ fun j => hvs_vert _ (List.getElem_mem (hvs_len.symm ▸ j.isLt))) (hM0 ▸ hdet₀)
  have hhigh :
      |(edgeMatrix S.numVars v₀ vs).det| ≤ (S.numVars.factorial : ℚ) * (2 * B_v) ^ S.numVars :=
    hMf ▸ abs_edgeMatrix_det_le fun k i =>
      hBv (v_fin k) (Fin.cases hv₀ (fun j => hvert _ (List.getElem_mem (hlen.symm ▸ j.isLt))) k) i
  have h1 : (2 : ℚ) ^ t / ((S.numVars.factorial * M_ent ^ S.numVars : ℕ) : ℚ) ^ (S.numVars + 1) ≤
      |(edgeMatrix S.numVars v₀ vs).det| :=
    (by ring : _ = (2 : ℚ) ^ t * (1 / _)).trans_le <|
      (mul_le_mul_of_nonneg_left (hM0 ▸ hlow) (by positivity)).trans hpow
  linarith [(div_le_iff₀ hQ_pos).mp (h1.trans hhigh)]

/-- Explicit logarithmic volume-doubling termination bound on `simplexExpand` rounds. -/
theorem simplexExpand_steps_le_log2 {S : IntLPSystem} {D : ℚ} {M_ent : ℕ}
    (hB : S.HasBoxBound D) (hM : S.EntryBound M_ent) {v₀ : List ℚ}
    (hv₀ : S.IsVertex (ofList S.numVars v₀)) {vs₀ : List (List ℚ)}
    (hvs_len : vs₀.length = S.numVars) (hvs_vert : ∀ v ∈ vs₀, S.IsVertex (ofList S.numVars v))
    (hdet₀ : (edgeMatrix S.numVars v₀ vs₀).det ≠ 0) {fuel : ℕ}
    (hfuel : Nat.log2 (S.numVars.factorial * (2 * ⌈D⌉₊) ^ S.numVars *
      (S.numVars.factorial * M_ent ^ S.numVars) ^ (S.numVars + 1)) + 1 ≤ fuel) :
    let d := S.numVars
    let vs := simplexExpand S fuel v₀ vs₀
    vs.length = d ∧ (∀ v ∈ vs, S.IsVertex (ofList d v)) ∧ (edgeMatrix d v₀ vs).det ≠ 0 ∧
      ∀ x, S.Satisfies x → ∀ j : Fin d, |((edgeMatrix d v₀ vs)⁻¹ *ᵥ (x - ofList d v₀)) j| ≤ 2 := by
  refine simplexExpand_terminates_of_fuel hB hM hv₀ hvs_len hvs_vert hdet₀ (B_v := (⌈D⌉₊ : ℚ))
    (fun v hv i => ((IntLPSystem.hasBoxBound_iff S D).mp hB v hv.satisfies i).trans (Nat.le_ceil D))
    ?_
  have hlog := Nat.lt_pow_succ_log_self Nat.one_lt_two
    (S.numVars.factorial * (2 * ⌈D⌉₊) ^ S.numVars *
      (S.numVars.factorial * M_ent ^ S.numVars) ^ (S.numVars + 1))
  rw [← Nat.log2_eq_log_two] at hlog
  exact_mod_cast hlog.trans_le (Nat.pow_le_pow_right (by omega) hfuel)

/-- **Unconditional `D`-free expansion termination** using `simplexExpandFuel S`. -/
theorem simplexExpand_spec {S : IntLPSystem} {D : ℚ} (hB : S.HasBoxBound D)
    {v₀ : List ℚ} (hv₀ : S.IsVertex (ofList S.numVars v₀)) {vs₀ : List (List ℚ)}
    (hvs_len : vs₀.length = S.numVars) (hvs_vert : ∀ v ∈ vs₀, S.IsVertex (ofList S.numVars v))
    (hdet₀ : (edgeMatrix S.numVars v₀ vs₀).det ≠ 0) :
    let d := S.numVars
    let vs := simplexExpand S (simplexExpandFuel S) v₀ vs₀
    vs.length = d ∧ (∀ v ∈ vs, S.IsVertex (ofList d v)) ∧ (edgeMatrix d v₀ vs).det ≠ 0 ∧
      ∀ x, S.Satisfies x → ∀ j : Fin d, |((edgeMatrix d v₀ vs)⁻¹ *ᵥ (x - ofList d v₀)) j| ≤ 2 := by
  let Q := S.numVars.factorial * (2 ^ (IntLPSystem.enc S).length) ^ S.numVars
  refine simplexExpand_terminates_of_fuel hB (IntLPSystem.entryBound_two_pow_enc S) hv₀ hvs_len
    hvs_vert hdet₀ (B_v := (Q : ℚ)) (fun v hv i => ?_) ?_
  · have hle : |v i| ≤ ((v i).num.natAbs : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den (v i)]
      rw [abs_div, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
        abs_of_pos (Nat.cast_pos.mpr (v i).den_pos)]
      exact div_le_self (by positivity) (Nat.one_le_cast.mpr (v i).den_pos)
    exact hle.trans (Nat.cast_le.mpr (hv.cramer_bound (IntLPSystem.entryBound_two_pow_enc S) i).1)
  · have hsz : (S.numVars.factorial * (2 * Q) ^ S.numVars * Q ^ (S.numVars + 1)).size ≤
        simplexExpandFuel S := by
      unfold simplexExpandFuel
      nlinarith [Nat.size_mul_le (S.numVars.factorial * (2 * Q) ^ S.numVars) (Q ^ (S.numVars + 1)),
        Nat.size_mul_le S.numVars.factorial ((2 * Q) ^ S.numVars), Nat.size_factorial_le S.numVars,
        Nat.mul_le_mul_left S.numVars (Nat.size_le_self S.numVars),
        Nat.size_pow_le (2 * Q) S.numVars,
        Nat.mul_le_mul_left S.numVars ((Nat.size_mul_le 2 Q).trans
          (Nat.add_le_add_left (size_cramer_le_vertBitCap S) 2)),
        Nat.size_pow_le Q (S.numVars + 1),
        Nat.mul_le_mul_left (S.numVars + 1) (size_cramer_le_vertBitCap S)]
    exact_mod_cast (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) hsz)

/-! ### 4. Exact Euclidean sandwich, correctness, and bit-length theorems -/

private theorem simplex_inner_ball_mem {S : IntLPSystem}
    {v₀ : Fin S.numVars → ℚ} {v : Fin S.numVars → Fin S.numVars → ℚ}
    (hv₀ : S.Satisfies v₀) (hv : ∀ j, S.Satisfies (v j))
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {M : Matrix (Fin S.numVars) (Fin S.numVars) K} (hM : ∀ i j, M i j = ((v j i - v₀ i : ℚ) : K))
    {y : Fin S.numVars → K}
    (hy : ∑ j : Fin S.numVars, (y j - (simplexCenter S.numVars j : K)) ^ 2 ≤
      (simplexInnerRadius S.numVars : K) ^ 2) :
    S.matrix.map (Int.cast : ℤ → K) *ᵥ ((fun i => (v₀ i : K)) + M *ᵥ y) ≤
      fun i => (S.rhs i : K) := by
  let A := S.matrix.map (Int.cast : ℤ → K)
  have hcast {u : Fin S.numVars → ℚ} (hu : S.Satisfies u) (a : Fin S.rows.length) :
      (A *ᵥ fun i => (u i : K)) a ≤ (S.rhs a : K) := by
    simpa [A, mulVec, dotProduct, IntLPSystem.matrixQ_apply, IntLPSystem.rhsQ_apply,
      IntLPSystem.matrix_apply, IntLPSystem.rhs_apply] using
      (Rat.cast_le (K := K)).mpr ((IntLPSystem.satisfies_iff_mulVec_le S u).mp hu a)
  rcases Nat.eq_zero_or_pos S.numVars with hd0 | hd_pos
  · exact (show (fun i => (v₀ i : K)) + M *ᵥ y = fun i => (v₀ i : K) from
      funext fun i => Fin.elim0 (hd0 ▸ i)).symm ▸ hcast hv₀
  · have hcoord (j : Fin S.numVars) :
        |y j - (simplexCenter S.numVars j : K)| ≤ (simplexInnerRadius S.numVars : K) :=
      (sq_le_sq.mp ((Finset.single_le_sum (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)).trans hy)).trans_eq
        (abs_of_pos (Rat.cast_pos.mpr (simplexInnerRadius_pos hd_pos)))
    have hr_le (j : Fin S.numVars) :
        (simplexInnerRadius S.numVars : K) ≤ (simplexCenter S.numVars j : K) :=
      (Rat.cast_le (K := K)).mpr (one_div_le_one_div_of_le (by positivity)
        (by nlinarith [Nat.one_le_cast (α := ℚ).mpr hd_pos]))
    have hsum_le : ∑ j : Fin S.numVars, y j ≤ 1 :=
      (Finset.sum_le_sum fun j _ => show y j ≤ (simplexCenter S.numVars j : K) +
          (simplexInnerRadius S.numVars : K) by linarith [(abs_le.mp (hcoord j)).2]).trans_eq <| by
        simpa [Finset.sum_const, nsmul_eq_mul, mul_add] using congrArg (Rat.cast (K := K))
          (show (S.numVars : ℚ) * (1 / ((S.numVars + 1 : ℕ) : ℚ) +
              simplexInnerRadius S.numVars) = 1 by
            simp only [simplexInnerRadius, Nat.cast_add, Nat.cast_one]
            field_simp [Nat.cast_ne_zero.mpr hd_pos.ne'])
    intro a
    refine (show (A *ᵥ ((fun i => (v₀ i : K)) + M *ᵥ y)) a =
        (1 - ∑ j, y j) * (A *ᵥ fun i => (v₀ i : K)) a +
          ∑ j, y j * (A *ᵥ fun i => (v j i : K)) a by
      simp only [mulVec, dotProduct, Pi.add_apply, hM, Rat.cast_sub, mul_add, sub_mul, mul_sub,
        one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (f := fun j x => y j * (A a x * (v j x : K)))]
      simp only [mul_comm (y _), mul_assoc]
      ring).trans_le <| (add_le_add
        (mul_le_mul_of_nonneg_left (hcast hv₀ a) (sub_nonneg.mpr hsum_le))
        (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcast (hv j) a)
          (by linarith [(abs_le.mp (hcoord j)).1, hr_le j]))).trans_eq
        (by rw [← Finset.sum_mul, ← add_mul, sub_add_cancel, one_mul])

private theorem outer_l2_of_linf_two {d : ℕ} {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {y : Fin d → K} (hy : ∀ j : Fin d, |y j| ≤ 2) :
    ∑ j : Fin d, (y j - (simplexCenter d j : K)) ^ 2 ≤ (simplexOuterRadius d : K) ^ 2 := by
  have hc (j : Fin d) : 0 ≤ (simplexCenter d j : K) ∧ (simplexCenter d j : K) ≤ 1 :=
    ⟨Rat.cast_nonneg.mpr (one_div_nonneg.mpr (Nat.cast_nonneg _)), by
      simpa only [simplexCenter_apply, Rat.cast_one] using (Rat.cast_le (K := K)).mpr
        (div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_left 1 d) (by positivity))⟩
  refine (Finset.sum_le_sum fun j _ => show (y j - (simplexCenter d j : K)) ^ 2 ≤ 9 by
      nlinarith [(abs_le.mp (hy j)).1, (abs_le.mp (hy j)).2, (hc j).1, (hc j).2]).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    simplexOuterRadius, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
  nlinarith [show (d : K) ≤ (d : K) ^ 2 by exact_mod_cast (show d ≤ d ^ 2 by nlinarith)]

private theorem buildSimplex_initial_vertices {S : IntLPSystem} {v₀ : List ℚ} {M₀ Minv₀ : RatTable}
    (hb : buildSimplex S = .fullSimplex v₀ M₀ Minv₀) :
    let d := S.numVars
    let vs₀ := (List.range d).map fun j => (List.range d).map fun i => v₀.getD i 0 + M₀.entry i j
    v₀.length = d ∧ S.IsVertex (ofList d v₀) ∧ vs₀.length = d ∧
      (∀ v ∈ vs₀, S.IsVertex (ofList d v)) ∧ (edgeMatrix d v₀ vs₀).det ≠ 0 := by
  dsimp only
  obtain ⟨hv₀_len, -, -, -, -, -, -, hv₀_vert, hvj, hdet₀, -, -⟩ := buildSimplex_fullSimplex_spec hb
  let vs₀ := (List.range S.numVars).map fun j =>
    (List.range S.numVars).map fun i => v₀.getD i 0 + M₀.entry i j
  have hvs₀_vert : ∀ v ∈ vs₀, S.IsVertex (ofList S.numVars v) := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact (funext fun i => by
      rw [ofList_apply, Pi.add_apply, ofList_apply,
        List.getD_eq_getElem _ 0 (by simp [i.isLt]), List.getElem_map, List.getElem_range] :
      ofList S.numVars ((List.range S.numVars).map fun i => v₀.getD i 0 + M₀.entry i j) =
        ofList S.numVars v₀ + fun i => M₀.entry i.val j) ▸ hvj ⟨j, List.mem_range.mp hj⟩
  have hM₀_eq : edgeMatrix S.numVars v₀ vs₀ =
      Matrix.of fun i j : Fin S.numVars => M₀.entry i.val j.val := Matrix.ext fun i j => by
    rw [edgeMatrix_apply, Matrix.of_apply,
      List.getD_eq_getElem vs₀ [] (by simp [vs₀, j.isLt]), List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ 0 (by simp [i.isLt]), List.getElem_map, List.getElem_range]
    ring
  exact ⟨hv₀_len, hv₀_vert, by simp, hvs₀_vert, hM₀_eq ▸ hdet₀⟩

private theorem simplexRound_unpack_full_ker {S : IntLPSystem}
    {v₀ : List ℚ} {M Minv : RatTable} (hres : simplexRound S = .fullSimplex v₀ M Minv) :
    ∃ vs : List (List ℚ),
      v₀.length = S.numVars ∧ S.IsVertex (ofList S.numVars v₀) ∧
      vs.length = S.numVars ∧ (∀ v ∈ vs, S.IsVertex (ofList S.numVars v)) ∧
      M = edgeTable S.numVars v₀ vs ∧ Minv = ratMatrixInvViaSolve M ∧
      (edgeMatrix S.numVars v₀ vs).det ≠ 0 := by
  rw [simplexRound_eq] at hres
  cases hb : buildSimplex S with
  | empty | hyperplane _ _ => simp [hb] at hres
  | fullSimplex v₀' M₀ Minv₀ =>
    simp only [hb] at hres
    obtain ⟨rfl, rfl, rfl⟩ := SimplexRoundResult.fullSimplex.inj hres
    obtain ⟨hv₀_len, hv₀_vert, hvs₀_len, hvs₀_vert, hdet₀⟩ := buildSimplex_initial_vertices hb
    have hker : ∀ u : Fin S.numVars → ℚ, S.matrixQ *ᵥ u = 0 → u = 0 :=
      fun u hu => ((IntLPSystem.isVertex_iff S _).mp hv₀_vert).2 u fun i _ => congrFun hu i
    obtain ⟨hlen, hvert, hdet⟩ :=
      simplexExpand_preserves_ker hker hvs₀_len hvs₀_vert hdet₀ (simplexExpandFuel S)
    exact ⟨_, hv₀_len, hv₀_vert, hlen, hvert, rfl, rfl, hdet⟩

private theorem simplexRound_unpack_full {S : IntLPSystem} {D : ℚ} (hB : S.HasBoxBound D)
    {v₀ : List ℚ} {M Minv : RatTable} (hres : simplexRound S = .fullSimplex v₀ M Minv) :
    ∃ vs : List (List ℚ),
      v₀.length = S.numVars ∧ S.IsVertex (ofList S.numVars v₀) ∧
      vs.length = S.numVars ∧ (∀ v ∈ vs, S.IsVertex (ofList S.numVars v)) ∧
      M = edgeTable S.numVars v₀ vs ∧ Minv = ratMatrixInvViaSolve M ∧
      (edgeMatrix S.numVars v₀ vs).det ≠ 0 ∧
      ∀ x, S.Satisfies x → ∀ j : Fin S.numVars,
        |((edgeMatrix S.numVars v₀ vs)⁻¹ *ᵥ (x - ofList S.numVars v₀)) j| ≤ 2 := by
  rw [simplexRound_eq] at hres
  cases hb : buildSimplex S with
  | empty | hyperplane _ _ => simp [hb] at hres
  | fullSimplex v₀' M₀ Minv₀ =>
    simp only [hb] at hres
    obtain ⟨rfl, rfl, rfl⟩ := SimplexRoundResult.fullSimplex.inj hres
    obtain ⟨hv₀_len, hv₀_vert, hvs₀_len, hvs₀_vert, hdet₀⟩ := buildSimplex_initial_vertices hb
    obtain ⟨hlen, hvert, hdet, hbound⟩ :=
      simplexExpand_spec hB hv₀_vert hvs₀_len hvs₀_vert hdet₀
    exact ⟨_, hv₀_len, hv₀_vert, hlen, hvert, rfl, rfl, hdet, hbound⟩

/-- Unconditional emptiness characterization of `simplexRound S`. -/
theorem simplexRound_eq_empty_iff (S : IntLPSystem) :
    simplexRound S = .empty ↔ ¬∃ x, S.Satisfies x := by
  rw [← buildSimplex_eq_empty_iff S, simplexRound_eq]
  cases buildSimplex S <;> simp

/-- `buildSimplex S` and `simplexRound S` return the exact same `.hyperplane` output. -/
theorem buildSimplex_eq_hyperplane_iff (S : IntLPSystem) (w : List ℤ) (rhs : ℚ) :
    buildSimplex S = .hyperplane w rhs ↔ simplexRound S = .hyperplane w rhs := by
  rw [simplexRound_eq]
  cases buildSimplex S <;> simp

/-- Hyperplane soundness of `simplexRound S`: primitive normal `w` and exact equality on `P`. -/
theorem simplexRound_hyperplane_spec {S : IntLPSystem} {D : ℚ} (hB : S.HasBoxBound D)
    {w : List ℤ} {rhs : ℚ} (hres : simplexRound S = .hyperplane w rhs) :
    IsPrimitiveIntList S.numVars w ∧ ∀ x, S.Satisfies x → objVec S.numVars w ⬝ᵥ x = rhs :=
  buildSimplex_hyperplane_spec hB ((buildSimplex_eq_hyperplane_iff S w rhs).mpr hres)

/-- Hyperplane soundness lifted over any linearly ordered field `K` (both `ℚ` and `ℝ`). -/
theorem simplexRound_hyperplane_over {S : IntLPSystem} {D : ℚ} (hB : S.HasBoxBound D)
    {w : List ℤ} {rhs : ℚ} (hres : simplexRound S = .hyperplane w rhs)
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x : Fin S.numVars → K}
    (hx : S.matrix.map (Int.cast : ℤ → K) *ᵥ x ≤ fun i => (S.rhs i : K)) :
    (fun j : Fin S.numVars => (w.getD j.val 0 : K)) ⬝ᵥ x = (rhs : K) :=
  buildSimplex_hyperplane_over hB ((buildSimplex_eq_hyperplane_iff S w rhs).mpr hres) hx

/-- `O(d^2 log(d M))` entry bit-length bounds on `normal` and `rhs` for `simplexRound S` on any
line-free system. -/
theorem simplexRound_hyperplane_bounds {S : IntLPSystem} {M_ent : ℕ}
    (hker : ∀ u : Fin S.numVars → ℚ, S.matrixQ *ᵥ u = 0 → u = 0) (hM : S.EntryBound M_ent)
    {w : List ℤ} {rhs : ℚ} (hres : simplexRound S = .hyperplane w rhs) :
    let d := S.numVars
    let Q := d.factorial * M_ent ^ d
    (∀ j : Fin d, |w.getD j.val 0| ≤ (d.factorial * (2 * Q ^ 2 + 1) ^ d : ℤ)) ∧
      rhs.num.natAbs ≤ d * d.factorial * (2 * Q ^ 2 + 1) ^ d * Q ∧ rhs.den ≤ Q :=
  buildSimplex_hyperplane_bounds hker hM ((buildSimplex_eq_hyperplane_iff S w rhs).mpr hres)

/-- Exact Euclidean sandwich over any ordered field `K`: `B₂(p, r) ⊆ M⁻¹(P - v₀) ⊆ B₂(p, R)`. -/
theorem simplexRound_fullSimplex_sandwich {S : IntLPSystem} {D : ℚ} (hB : S.HasBoxBound D)
    {v₀ : List ℚ} {M Minv : RatTable} (hres : simplexRound S = .fullSimplex v₀ M Minv)
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    let d := S.numVars
    let v₀K : Fin d → K := fun i => (v₀.getD i.val 0 : K)
    let AK : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => (M.entry i.val j.val : K)
    let AinvK : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => (Minv.entry i.val j.val : K)
    (∀ y : Fin d → K,
      ∑ j : Fin d, (y j - (simplexCenter d j : K)) ^ 2 ≤ (simplexInnerRadius d : K) ^ 2 →
        S.matrix.map (Int.cast : ℤ → K) *ᵥ (v₀K + AK *ᵥ y) ≤ fun i => (S.rhs i : K)) ∧
    (∀ x : Fin d → K,
      S.matrix.map (Int.cast : ℤ → K) *ᵥ x ≤ (fun i => (S.rhs i : K)) →
        (∀ j : Fin d, |(AinvK *ᵥ (x - v₀K)) j| ≤ 2) ∧
        ∑ j : Fin d, ((AinvK *ᵥ (x - v₀K)) j - (simplexCenter d j : K)) ^ 2 ≤
          (simplexOuterRadius d : K) ^ 2) := by
  dsimp only
  obtain ⟨vs, -, hv₀, hvs_len, hvs_vert, rfl, rfl, hdet, hlinf⟩ := simplexRound_unpack_full hB hres
  refine ⟨fun y hy => ?_, fun x hx => ?_⟩
  · simpa only [ofList_apply] using simplex_inner_ball_mem hv₀.satisfies
      (fun j => (hvs_vert _ (List.getElem_mem (j.isLt.trans_eq hvs_len.symm))).satisfies)
      (M := Matrix.of fun i j => ((edgeTable S.numVars v₀ vs).entry i.val j.val : K))
      (fun i j => by rw [Matrix.of_apply, edgeTable_entry v₀ vs i.isLt j.isLt, ofList_apply,
        ofList_apply, List.getD_eq_getElem vs [] (j.isLt.trans_eq hvs_len.symm)]) hy
  · refine (fun hinf => ⟨hinf, outer_l2_of_linf_two hinf⟩) fun j => ?_
    simpa only [mulVec, Matrix.of_apply, edgeTable_inv_entry hdet, ofList_apply, Rat.cast_ofNat]
      using S.lift_abs_dotProduct_sub_le (fun i => (edgeMatrix S.numVars v₀ vs)⁻¹ j i)
        (ofList S.numVars v₀) (B := 2) (fun z hz => hlinf z hz j) hx

/-- Structural, vertex, and exact inverse specification of `simplexRound S = .fullSimplex ...`. -/
theorem simplexRound_fullSimplex_spec {S : IntLPSystem}
    {v₀ : List ℚ} {M Minv : RatTable} (hres : simplexRound S = .fullSimplex v₀ M Minv) :
    let d := S.numVars
    let A : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => M.entry i.val j.val
    let Ainv : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => Minv.entry i.val j.val
    v₀.length = d ∧ M.numRows = d ∧ M.numCols = d ∧ M.WellFormed ∧
      Minv.numRows = d ∧ Minv.numCols = d ∧ Minv.WellFormed ∧
      S.IsVertex (ofList d v₀) ∧
      (∀ j : Fin d, S.IsVertex (ofList d v₀ + fun i => M.entry i.val j.val)) ∧
      A.det ≠ 0 ∧ A * Ainv = 1 ∧ Ainv * A = 1 := by
  obtain ⟨vs, hv₀_len, hv₀, hvs_len, hvs_vert, rfl, rfl, hdet⟩ :=
    simplexRound_unpack_full_ker hres
  exact fullSimplex_spec_of_vertices hv₀_len hv₀ hvs_len hvs_vert hdet

/-- `O(d^2 log(d M))` entry bit-length bounds for `simplexRound S = .fullSimplex v₀ M Minv`. -/
theorem simplexRound_fullSimplex_bounds {S : IntLPSystem} {M_ent : ℕ}
    (hM : S.EntryBound M_ent)
    {v₀ : List ℚ} {M Minv : RatTable} (hres : simplexRound S = .fullSimplex v₀ M Minv) :
    let d := S.numVars
    let Q := d.factorial * M_ent ^ d
    (∀ i : Fin d, (v₀.getD i.val 0).num.natAbs ≤ Q ∧ (v₀.getD i.val 0).den ≤ Q) ∧
      (∀ i j : Fin d, (M.entry i.val j.val).num.natAbs ≤ 2 * Q ^ 2 ∧
        (M.entry i.val j.val).den ≤ Q ^ 2) ∧
      (∀ j i : Fin d, (Minv.entry j.val i.val).num.natAbs ≤ d.factorial * (2 * Q ^ 2) ^ d ∧
        (Minv.entry j.val i.val).den ≤ d.factorial * (2 * Q ^ 2) ^ d) := by
  obtain ⟨vs, -, hv₀, hvs_len, hvs_vert, rfl, rfl, hdet⟩ := simplexRound_unpack_full_ker hres
  exact fullSimplex_entry_bounds hM hv₀ hvs_len hvs_vert hdet

/-! ### 5. Multi-tape Turing machine polynomial-time certificates -/

section PolyTime

open scoped IntLPSystem Cslib.LinearAlgebra.RatTable SimplexRoundResult

attribute [local irreducible] encRat encIntBin encNat encUnary encLinearInequality
  IntLPSystem.enc RatTable.enc SimplexRoundResult.enc

variable {α : Type} {encIn : α ↪ List Bool}

/-- `simplexExpandFuel` is unary-computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_simplexExpandFuel :
    ComputableInPolyTime simplexExpandFuel IntLPSystem.enc encUnary := by
  unfold simplexExpandFuel
  polytime

@[local fun_prop]
private theorem checkExpandCoord_poly {S : α → IntLPSystem} {v₀ : α → List ℚ}
    {Minv : α → RatTable} {j : α → ℕ} (hS : ComputableInPolyTime S encIn IntLPSystem.enc)
    (hv₀ : ComputableInPolyTime v₀ encIn (encList encRat))
    (hMinv : ComputableInPolyTime Minv encIn RatTable.enc)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime
      (fun a => checkExpandCoord (S a) (vertBitCap (S a)) (v₀ a) (Minv a) (j a)) encIn
      (encSilentOption (encProd encUnary (encList encRat))) := by
  dsimp only [checkExpandCoord, normalizedRatRow]
  polytime

@[local fun_prop]
private theorem expandStep_poly :
    ComputableInPolyTime
      (fun p : (IntLPSystem × List ℚ) × List (List ℚ) =>
        expandStep p.1.1 (vertBitCap p.1.1) p.1.2 p.2)
      (encProd (encProd IntLPSystem.enc (encList encRat)) encRatMatrixRows) encRatMatrixRows := by
  dsimp only [expandStep]
  option_match_to_elim
  polytime

/-- `simplexExpand` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_simplexExpand :
    ComputableInPolyTime
      (fun p : ((IntLPSystem × ℕ) × List ℚ) × List (List ℚ) =>
        simplexExpand p.1.1.1 p.1.1.2 p.1.2 p.2)
      encSimplexExpandInput encRatMatrixRows := by
  unfold simplexExpand
  have hpoly : PolyBounded (fun p : ((IntLPSystem × ℕ) × List ℚ) × List (List ℚ) =>
      (encSimplexExpandInput p).length)
      (fun p => p.2.length * (2 * (max (encRatMatrixRows p.2).length
        (p.1.1.1.numVars * (2 * (3 * vertBitCap p.1.1.1 + 3) + 1))) + 1)) := by
    have hrows : PolyBounded (fun p => (encSimplexExpandInput p).length)
        (fun p => (encRatMatrixRows p.2).length) :=
      PolyBounded.self.mono fun p => length_le_encProd_right _ _ p
    have hlen : PolyBounded (fun p => (encSimplexExpandInput p).length) (fun p => p.2.length) :=
      hrows.mono fun p => length_le_length_encList (encList encRat) p.2
    have hS : PolyBounded (fun p => (encSimplexExpandInput p).length)
        (fun p => (IntLPSystem.enc p.1.1.1).length) :=
      PolyBounded.self.mono fun p => (length_le_encProd_left _ _ p.1.1).trans
        ((length_le_encProd_left _ _ p.1).trans (length_le_encProd_left _ _ p))
    have hd : PolyBounded (fun p => (encSimplexExpandInput p).length) (fun p => p.1.1.1.numVars) :=
      hS.mono fun p => IntLPSystem.numVars_le_length_enc p.1.1.1
    simp only [vertBitCap_eq]
    growth_poly
  refine (iterateWith_spec (encPar := encProd IntLPSystem.enc (encList encRat))
    (par := fun p => (p.1.1.1, p.1.2)) (count := fun p => p.1.1.2) (init := fun p => p.2)
    (step := fun q vs => expandStep q.1 (vertBitCap q.1) q.2 vs)
    (by polytime) (by polytime) (by polytime) expandStep_poly
    (fun p _ vs => vs.length = p.2.length ∧
      ∀ v ∈ vs, v ∈ p.2 ∨ vecWithinBits (vertBitCap p.1.1.1) p.1.1.1.numVars v = true)
    (fun _ => ⟨rfl, fun _ h => Or.inl h⟩) (fun p _ vs _ ⟨hlen, hcap⟩ => by
      dsimp only [expandStep]
      cases hfind : (List.range p.1.1.1.numVars).findSome? _ with
      | none => exact ⟨hlen, hcap⟩
      | some kv =>
        obtain ⟨j, _, hchk⟩ := List.exists_of_findSome?_eq_some hfind
        obtain ⟨v', hp, rfl⟩ := Option.map_eq_some_iff.mp hchk
        exact ⟨by simp [hlen], fun v hv => (List.mem_or_eq_of_mem_set hv).elim (hcap v)
          (fun h => Or.inr (h ▸ (Bool.and_eq_true _ _ ▸ (lpExtremeProbe_eq_some hp).1).1))⟩)
    hpoly (fun p _ vs _ ⟨hlen, hcap⟩ => (length_encList_le (encList encRat) vs
      (b := max (encRatMatrixRows p.2).length
        (p.1.1.1.numVars * (2 * (3 * vertBitCap p.1.1.1 + 3) + 1))) fun v hv =>
      (hcap v hv).elim
        (fun hm => (length_le_encList_of_mem (encList encRat) hm).trans (le_max_left _ _))
        (fun hb => (length_encList_vecWithinBits hb).trans (le_max_right _ _))).trans
      (by rw [hlen]))).1

@[local fun_prop]
private theorem simplexExpand_poly {S : α → IntLPSystem} {f : α → ℕ} {v₀ : α → List ℚ}
    {vs : α → List (List ℚ)} (hS : ComputableInPolyTime S encIn IntLPSystem.enc)
    (hf : ComputableInPolyTime f encIn encUnary)
    (hv₀ : ComputableInPolyTime v₀ encIn (encList encRat))
    (hvs : ComputableInPolyTime vs encIn encRatMatrixRows) :
    ComputableInPolyTime (fun a => simplexExpand (S a) (f a) (v₀ a) (vs a)) encIn
      encRatMatrixRows := by
  have harg : ComputableInPolyTime (fun a => (((S a, f a), v₀ a), vs a)) encIn
      encSimplexExpandInput := by
    dsimp only [encSimplexExpandInput]
    polytime
  exact computableInPolyTime_simplexExpand.comp harg

/-- `simplexRound` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_simplexRound :
    ComputableInPolyTime simplexRound IntLPSystem.enc SimplexRoundResult.enc := by
  have hstep := SimplexRoundResult.enc_elim_polyTime
    (encP := IntLPSystem.enc) (encE := SimplexRoundResult.enc)
    (g0 := fun _ => SimplexRoundResult.empty)
    (g1 := fun p => SimplexRoundResult.hyperplane p.2.1 p.2.2)
    (g2 := fun p =>
      let d := p.1.numVars
      let vs₀ := (List.range d).map fun j =>
        (List.range d).map fun i => p.2.1.getD i 0 + p.2.2.1.entry i j
      let vs := simplexExpand p.1 (simplexExpandFuel p.1) p.2.1 vs₀
      let M' := edgeTable d p.2.1 vs
      SimplexRoundResult.fullSimplex p.2.1 M' (ratMatrixInvViaSolve M'))
    (by polytime) (by polytime) (by polytime)
  refine (hstep.comp (id'.prod computableInPolyTime_buildSimplex)).of_enc_eq fun S =>
    congrArg SimplexRoundResult.enc <| by
      rw [simplexRound_eq]
      cases h : buildSimplex S <;>
        simp [h, SimplexRoundResult.enc_elim, SimplexRoundResult.enc_toSum]

end PolyTime

/-! ### 6. Concrete boundary, hyperplane, and full-simplex witnesses -/

/-- On the 0-dimensional infeasible system `0 ≤ -1`, `simplexRound` returns `.empty`. -/
private example : simplexRound ⟨0, [⟨[], -1⟩]⟩ = .empty :=
  (simplexRound_eq_empty_iff _).mpr fun ⟨x, hx⟩ => by
    have h0 := (IntLPSystem.satisfies_iff _ x).mp hx ⟨0, by simp⟩
    norm_num at h0

/-- On the 0-dimensional feasible system `0 ≤ 2`, `simplexRound` returns the 0D full simplex. -/
private example :
    simplexRound ⟨0, [⟨[], 2⟩]⟩ = .fullSimplex [] ⟨0, 0, []⟩ ⟨0, 0, []⟩ := by
  have hB : (⟨0, [⟨[], 2⟩]⟩ : IntLPSystem).HasBoxBound 0 :=
    (IntLPSystem.hasBoxBound_iff _ _).mpr fun _ _ j => Fin.elim0 j
  cases h : simplexRound ⟨0, [⟨[], 2⟩]⟩ with
  | empty => exact absurd ⟨Fin.elim0, (IntLPSystem.satisfies_iff _ _).mpr fun i => by
      fin_cases i
      norm_num⟩ ((simplexRound_eq_empty_iff _).mp h)
  | hyperplane _ _ => exact Fin.elim0 (simplexRound_hyperplane_spec hB h).1.exists_ne_zero.choose
  | fullSimplex v₀ M Minv =>
    obtain ⟨hv₀, hMr, hMc, hMwf, hIr, hIc, hIwf, -⟩ := simplexRound_fullSimplex_spec h
    rw [List.eq_nil_of_length_eq_zero hv₀,
      show M = ⟨0, 0, []⟩ from
        RowTable.ext hMr hMc (List.eq_nil_of_length_eq_zero (hMwf.1.trans hMr)),
      show Minv = ⟨0, 0, []⟩ from
        RowTable.ext hIr hIc (List.eq_nil_of_length_eq_zero (hIwf.1.trans hIr))]

/-- On the 1D singleton `x = 0` (`x ≤ 0, -x ≤ 0`), `simplexRound` returns a primitive hyperplane. -/
private example :
    let S : IntLPSystem := ⟨1, [⟨[1], 0⟩, ⟨[-1], 0⟩]⟩
    ∃ w rhs, simplexRound S = .hyperplane w rhs ∧ IsPrimitiveIntList 1 w ∧
      ∀ x, S.Satisfies x → objVec 1 w ⬝ᵥ x = rhs := by
  intro S
  have hsat (x : Fin 1 → ℚ) : S.Satisfies x ↔ x 0 = 0 := by
    rw [IntLPSystem.satisfies_iff]
    exact ⟨fun h => by
      linarith [show x 0 ≤ 0 by simpa [S] using h ⟨0, by decide⟩,
        show -x 0 ≤ 0 by simpa [S] using h ⟨1, by decide⟩],
      fun hx i => by fin_cases i <;> simp [S, hx]⟩
  have hB : S.HasBoxBound 0 := (IntLPSystem.hasBoxBound_iff _ _).mpr fun x hx j => by
    fin_cases j
    simp [(hsat x).mp hx]
  cases h : simplexRound S with
  | empty => exact absurd ⟨![0], (hsat _).mpr rfl⟩ ((simplexRound_eq_empty_iff S).mp h)
  | hyperplane w rhs => exact ⟨w, rhs, rfl, simplexRound_hyperplane_spec hB h⟩
  | fullSimplex v₀ M Minv =>
    obtain ⟨-, -, -, -, -, -, -, hv₀, hvj, hdet, -⟩ := simplexRound_fullSimplex_spec h
    have h0 := (hsat _).mp hv₀.satisfies
    have h1 := (hsat _).mp (hvj 0).satisfies
    exact absurd (by simp [show M.entry 0 0 = 0 by
      simpa only [Pi.add_apply, Fin.val_zero, h0, zero_add] using h1]) hdet

/-- On the 2D unit triangle `0 ≤ x, 0 ≤ y, x + y ≤ 1`, `simplexRound` returns ratio `36`. -/
private example :
    let S : IntLPSystem := ⟨2, [⟨[-1, 0], 0⟩, ⟨[0, -1], 0⟩, ⟨[1, 1], 1⟩]⟩
    ∃ v₀ M Minv, simplexRound S = .fullSimplex v₀ M Minv ∧
      simplexOuterRadius 2 / simplexInnerRadius 2 = 36 := by
  intro S
  have hsat (x : Fin 2 → ℚ) : S.Satisfies x ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
    rw [IntLPSystem.satisfies_iff]
    refine ⟨fun h => ⟨
        by linarith [show -x 0 ≤ 0 by simpa [S, Fin.sum_univ_two] using h ⟨0, by decide⟩],
        by linarith [show -x 1 ≤ 0 by simpa [S, Fin.sum_univ_two] using h ⟨1, by decide⟩],
        by simpa [S, Fin.sum_univ_two] using h ⟨2, by decide⟩⟩,
      fun ⟨h1, h2, h3⟩ i => by fin_cases i <;> simp [S, Fin.sum_univ_two] <;> linarith⟩
  have hB : S.HasBoxBound 1 := (IntLPSystem.hasBoxBound_iff _ _).mpr fun x hx j => by
    obtain ⟨h1, h2, h3⟩ := (hsat x).mp hx
    fin_cases j <;> simp [abs_of_nonneg, h1, h2] <;> linarith
  cases h : simplexRound S with
  | empty => exact absurd ⟨![0, 0], (hsat _).mpr (by norm_num)⟩ ((simplexRound_eq_empty_iff S).mp h)
  | fullSimplex v₀ M Minv => exact ⟨v₀, M, Minv, rfl, by simp [simplexRoundRatio]⟩
  | hyperplane w rhs =>
    obtain ⟨hprim, heq⟩ := simplexRound_hyperplane_spec hB h
    have h0 := heq ![0, 0] ((hsat _).mpr (by norm_num))
    have h1 := heq ![1, 0] ((hsat _).mpr (by norm_num))
    have h2 := heq ![0, 1] ((hsat _).mpr (by norm_num))
    simp only [S, dotProduct, Fin.sum_univ_two, objVec_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.val_zero, Fin.val_one, mul_zero, mul_one, add_zero, zero_add]
      at h0 h1 h2
    obtain ⟨j, hj⟩ := hprim.exists_ne_zero
    exact False.elim <| by fin_cases j <;> exact hj ((Int.cast_eq_zero (α := ℚ)).mp (by linarith))

end Cslib.Algorithms.IntegerProgramming
