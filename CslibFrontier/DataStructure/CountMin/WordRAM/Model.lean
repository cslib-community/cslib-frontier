/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.CountMin.Basic
public import CslibFrontier.DataStructure.WordRAM.StateTransition
public import CslibFrontier.Probability.HashFamily.MultiplyShift
import CslibFrontier.Tactic.Fits

/-!
# Memory layout, register convention, and specification for Word-RAM Count-Min sketches

This module defines the contiguous Word-RAM memory layout, multiply-shift row hash bank,
register bank (`Fin 16`), state-transition specification (`spec`), and representation invariant
(`Rep`) for the Word-RAM Count-Min sketch.

## Memory layout

At relocatable base address `base`, a Count-Min sketch with `d` hash rows (`0 < d`), `w₀`-bit
keys (`0 < w₀`), and `2 ^ M` buckets per row (`M ≤ w₀`) occupies
`sketchSpace d M := 3 + d * (1 + 2 ^ M)` contiguous words:

* `base + 0`: `d` (row count)
* `base + 1`: `w₀` (key bit-width)
* `base + 2`: `M` (bucket log-width)
* `base + 3 + r` (`0 ≤ r < d`): multiply-shift seed `b_r < 2 ^ (w₀ - 1)` for row `r`
* `base + 3 + d + r * 2 ^ M + j` (`0 ≤ r < d`, `0 ≤ j < 2 ^ M`): bucket counter `(r, j)`

Storing `(d, w₀, M)` in the 3-word header allows a single fixed runtime-parameterized Word-RAM
program to serve all `(d, w₀, M)` with only `1` persistent register (`rBase`).

## Main definitions

* `Cslib.DataStructure.CountMin.WordRAM.sketchSpace`,
  `Cslib.DataStructure.CountMin.WordRAM.seedAddr`,
  `Cslib.DataStructure.CountMin.WordRAM.counterBase`,
  `Cslib.DataStructure.CountMin.WordRAM.counterAddr`: contiguous memory layout.
* `Cslib.DataStructure.CountMin.WordRAM.rowHash`,
  `Cslib.DataStructure.CountMin.WordRAM.rowHashBank`: `Fin (2 ^ M)`-valued multiply-shift hashes.
* `Cslib.DataStructure.CountMin.WordRAM.SketchState`,
  `Cslib.DataStructure.CountMin.WordRAM.CountMinOp`,
  `Cslib.DataStructure.CountMin.WordRAM.spec`: state-transition specification over weighted
  insertion streams and point queries.
* `Cslib.DataStructure.CountMin.WordRAM.Rep`: Word-RAM representation invariant.

## Main results

* `Cslib.DataStructure.CountMin.WordRAM.isUniversalHash_rowHash`: `rowHash` is
  `(2 / 2 ^ M)`-universal ([DietzfelbingerHagerupKatajainenPenttonen1997], Lemma 2.4).
* `Cslib.DataStructure.CountMin.WordRAM.frequency_le_stepFn_query`: point queries in `spec` never
  underestimate the true stream frequency ([CormodeMuthukrishnan2005], Section 3).

## References

* [G. Cormode, S. Muthukrishnan, *An Improved Data Stream Summary: The Count-Min Sketch and its
  Applications*, Sections 3 and 4.1][CormodeMuthukrishnan2005]
* [M. Dietzfelbinger, T. Hagerup, J. Katajainen, M. Penttonen, *A Reliable Randomized Algorithm
  for the Closest-Pair Problem*, Lemma 2.4][DietzfelbingerHagerupKatajainenPenttonen1997]
-/

@[expose] public section

namespace Cslib.DataStructure.CountMin.WordRAM

open Cslib.WordRAM Cslib.Probability
open scoped ENNReal

/-! ## Memory layout -/

/-- Total word footprint of a Count-Min sketch with `d` rows and `2 ^ M` buckets per row:
3 header words `[d, w₀, M]`, `d` row seeds, and `d * 2 ^ M` counters. -/
def sketchSpace (d M : ℕ) : ℕ := 3 + d * (1 + 2 ^ M)

/-- Address of the multiply-shift seed for row `r`. -/
def seedAddr (base r : ℕ) : ℕ := base + 3 + r

/-- Base address of the row-major counter matrix. -/
def counterBase (base d : ℕ) : ℕ := base + 3 + d

/-- Address of counter `(r, j)` in row-major order. -/
def counterAddr (base d M r j : ℕ) : ℕ := base + 3 + d + r * 2 ^ M + j

theorem seedAddr_lt_counterBase {base d r : ℕ} (hr : r < d) :
    seedAddr base r < counterBase base d := by
  unfold seedAddr counterBase; omega

theorem counterBase_le_counterAddr (base d M r j : ℕ) :
    counterBase base d ≤ counterAddr base d M r j := by
  unfold counterBase counterAddr; omega

theorem counterAddr_lt_base_add_space {base d M r j : ℕ} (hr : r < d) (hj : j < 2 ^ M) :
    counterAddr base d M r j < base + sketchSpace d M := by
  unfold counterAddr sketchSpace
  have h1 : (r + 1) * 2 ^ M ≤ d * 2 ^ M := Nat.mul_le_mul_right _ hr
  have h2 : d * (1 + 2 ^ M) = d + d * 2 ^ M := by rw [Nat.mul_add, Nat.mul_one]
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem seedAddr_mem_footprint {base d M r : ℕ} (hr : r < d) :
    seedAddr base r ∈ (Block.mk base (sketchSpace d M)).footprint := by
  have h2 : d * (1 + 2 ^ M) = d + d * 2 ^ M := by rw [Nat.mul_add, Nat.mul_one]
  simp [Block.mem_footprint, Block.Owns, seedAddr, sketchSpace, h2]; omega

theorem counterAddr_mem_footprint {base d M r j : ℕ} (hr : r < d) (hj : j < 2 ^ M) :
    counterAddr base d M r j ∈ (Block.mk base (sketchSpace d M)).footprint := by
  have hlt := counterAddr_lt_base_add_space (base := base) hr hj
  simp [Block.mem_footprint, Block.Owns, counterAddr] at hlt ⊢; omega

theorem counterAddr_inj {base d M r₁ r₂ j₁ j₂ : ℕ} (hj₁ : j₁ < 2 ^ M) (hj₂ : j₂ < 2 ^ M)
    (h : counterAddr base d M r₁ j₁ = counterAddr base d M r₂ j₂) : r₁ = r₂ ∧ j₁ = j₂ := by
  unfold counterAddr at h
  have heq : 2 ^ M * r₁ + j₁ = 2 ^ M * r₂ + j₂ := by
    rw [Nat.mul_comm _ r₁, Nat.mul_comm _ r₂]; omega
  have hdiv : (2 ^ M * r₁ + j₁) / 2 ^ M = (2 ^ M * r₂ + j₂) / 2 ^ M := congrArg (· / 2 ^ M) heq
  have hpos : 0 < 2 ^ M := by positivity
  rw [Nat.mul_add_div hpos, Nat.mul_add_div hpos, Nat.div_eq_of_lt hj₁, Nat.div_eq_of_lt hj₂,
    Nat.add_zero, Nat.add_zero] at hdiv
  exact ⟨hdiv, by subst hdiv; omega⟩

/-! ## Multiply-shift row hash family -/

/-- `multiplyShift w₀ M b x` lands in `[0, 2 ^ M)` whenever `M ≤ w₀`. -/
theorem multiplyShift_lt (w₀ M : ℕ) (hM : M ≤ w₀) (b : Fin (2 ^ (w₀ - 1))) (x : Fin (2 ^ w₀)) :
    multiplyShift w₀ M b x < 2 ^ M := by
  unfold multiplyShift
  refine Nat.div_lt_of_lt_mul ?_
  have hpow : 2 ^ (w₀ - M) * 2 ^ M = 2 ^ w₀ := by
    rw [← pow_add, Nat.sub_add_cancel hM]
  rw [hpow]
  exact Nat.mod_lt _ (by positivity)

/-- `Fin (2 ^ M)`-valued multiply-shift hash function for one Count-Min row. -/
def rowHash (w₀ M : ℕ) (hM : M ≤ w₀) (b : Fin (2 ^ (w₀ - 1))) (x : Fin (2 ^ w₀)) : Fin (2 ^ M) :=
  ⟨multiplyShift w₀ M b x, multiplyShift_lt w₀ M hM b x⟩

/-- Bank of `d` multiply-shift row hash functions indexed by `seeds`. -/
def rowHashBank {d w₀ M : ℕ} (hM : M ≤ w₀) (seeds : Fin d → Fin (2 ^ (w₀ - 1))) :
    Fin d → Fin (2 ^ w₀) → Fin (2 ^ M) :=
  fun r => rowHash w₀ M hM (seeds r)

/-- **Universality of `rowHash`** ([DietzfelbingerHagerupKatajainenPenttonen1997], Lemma 2.4):
with a uniform seed in `Fin (2 ^ (w₀ - 1))`, `rowHash w₀ M hM` is `(2 / 2 ^ M)`-universal. -/
theorem isUniversalHash_rowHash {w₀ M : ℕ} (hw₀ : 0 < w₀) (hM : M ≤ w₀) :
    IsUniversalHash (PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1)))) (rowHash w₀ M hM)
      (2 / (2 ^ M : ℝ≥0∞)) := by
  intro x y hxy
  have h := isUniversalHash_multiplyShift hw₀ hM x y hxy
  convert h using 2
  ext b
  simp [rowHash, Fin.ext_iff]

/-! ## Register convention (`Fin 16`) -/

/-- Register count for the Word-RAM Count-Min sketch subroutine. -/
abbrev rCM : ℕ := 16

/-- Register `0`: persistent base address `base` of the sketch memory block. -/
abbrev rBase : Fin rCM := 0
/-- Register `1`: operation tag (`0 = update`, `1 = query`). -/
abbrev rTag : Fin rCM := 1
/-- Register `2`: input key `x` (also `initParams 0 = d`). -/
abbrev rKey : Fin rCM := 2
/-- Register `3`: input weight `c` (also `initParams 1 = w₀`). -/
abbrev rVal : Fin rCM := 3
/-- Register `4`: primary output register `ans` (also `initParams 2 = M`). -/
abbrev rAns : Fin rCM := 4
/-- Register `5`: bump-pointer allocation frontier. -/
abbrev rFrontier : Fin rCM := 5
/-- Register `6`: loop row index / `initClear` cursor. -/
abbrev rCur : Fin rCM := 6
/-- Register `7`: constant `0` scratch register. -/
abbrev rZero : Fin rCM := 7
/-- Register `8`: constant `1` scratch register. -/
abbrev rOne : Fin rCM := 8
/-- Register `9`: cached row count `d`. -/
abbrev rD : Fin rCM := 9
/-- Register `10`: cached bitmask `2 ^ w₀ - 1` (or seed bound `2 ^ (w₀ - 1) - 1`). -/
abbrev rMask : Fin rCM := 10
/-- Register `11`: cached right shift `w₀ - M`. -/
abbrev rShift : Fin rCM := 11
/-- Register `12`: running counter row pointer `base + 3 + d + r * 2 ^ M`. -/
abbrev rRowPtr : Fin rCM := 12
/-- Register `13`: cached bucket count `2 ^ M`. -/
abbrev rWidth : Fin rCM := 13
/-- Register `14`: first scratch register. -/
abbrev rTmp1 : Fin rCM := 14
/-- Register `15`: second scratch register. -/
abbrev rTmp2 : Fin rCM := 15

/-! ## State-transition specification and representation invariant -/

/-- Abstract state of a Word-RAM Count-Min sketch: fixed row seeds and processed weighted stream. -/
structure SketchState (d w₀ M : ℕ) where
  /-- Multiply-shift seed for each of the `d` rows. -/
  seeds : Fin d → Fin (2 ^ (w₀ - 1))
  /-- Weighted insertion stream processed so far. -/
  stream : List (Fin (2 ^ w₀) × ℕ)

/-- Initial state with zero seeds and empty stream (matching zeroed-memory deterministic init). -/
def SketchState.empty (d w₀ M : ℕ) : SketchState d w₀ M where
  seeds _ := ⟨0, by positivity⟩
  stream := []

/-- Operations supported by the Count-Min sketch. -/
inductive CountMinOp : Type where
  /-- Add weight `c` to key `x`. -/
  | update (x c : ℕ)
  /-- Point-frequency query for key `x`. -/
  | query (x : ℕ)
  deriving DecidableEq

/-- Typed return value for each Count-Min operation. -/
abbrev CountMinOp.Result : CountMinOp → Type
  | .update _ _ => PUnit
  | .query _ => ℕ

instance (o : CountMinOp) : Inhabited o.Result := by
  cases o <;> infer_instance

/-- Functional state transition for Count-Min operations. -/
def stepFn {d w₀ M : ℕ} (hM : M ≤ w₀) [NeZero d] (s : SketchState d w₀ M) :
    (o : CountMinOp) → SketchState d w₀ M × o.Result
  | .update x c =>
    if hx : x < 2 ^ w₀ then (⟨s.seeds, s.stream ++ [(⟨x, hx⟩, c)]⟩, PUnit.unit)
    else (s, PUnit.unit)
  | .query x =>
    if hx : x < 2 ^ w₀ then
      (s, CountMin.estimate (rowHashBank hM s.seeds)
        (CountMin.run (rowHashBank hM s.seeds) s.stream) ⟨x, hx⟩)
    else (s, 0)

/-- State-transition specification for a `w`-bit Count-Min sketch over `w₀`-bit keys with `d`
multiply-shift rows and `2 ^ M` buckets per row. -/
abbrev spec (w d w₀ M : ℕ) (hM : M ≤ w₀) [NeZero d] : StateTransitionSpec :=
  StateTransitionSpec.ofFn
    (State := SketchState d w₀ M)
    (Op := CountMinOp)
    (Result := CountMinOp.Result)
    (valid := fun s o => match o with
      | .update x c => x < 2 ^ w₀ ∧ Fits w (CountMin.mass s.stream + c)
      | .query x => x < 2 ^ w₀)
    (stepFn hM)

/-- Point queries in `spec` never underestimate the true stream frequency. -/
theorem frequency_le_stepFn_query {d w₀ M : ℕ} (hM : M ≤ w₀) [NeZero d]
    (s : SketchState d w₀ M) {x : ℕ} (hx : x < 2 ^ w₀) :
    CountMin.frequency s.stream ⟨x, hx⟩ ≤ (stepFn hM s (.query x)).2 := by
  simp only [stepFn, hx, ↓reduceDIte]
  exact CountMin.frequency_le_estimate_run (rowHashBank hM s.seeds) s.stream ⟨x, hx⟩

/-- Representation invariant linking an abstract `SketchState d w₀ M` to a Word-RAM machine state
`x : Data rCM` whose sketch block lives at `[base, base + sketchSpace d M)`. -/
structure Rep (base d w₀ M w : ℕ) (hM : M ≤ w₀) (s : SketchState d w₀ M)
    (x : Data rCM) : Prop where
  /-- All machine registers and memory words fit in `w` bits. -/
  bounded : x.Bounded w
  /-- Persistent register `rBase` holds `base`. -/
  base_eq : x.regs rBase = base
  /-- Header slot `base + 0` stores `d`. -/
  header_d : x.mem base = d
  /-- Header slot `base + 1` stores `w₀`. -/
  header_w0 : x.mem (base + 1) = w₀
  /-- Header slot `base + 2` stores `M`. -/
  header_M : x.mem (base + 2) = M
  /-- Row seeds are stored contiguously at `seedAddr base r`. -/
  seeds_mem : ∀ r : Fin d, x.mem (seedAddr base r.val) = (s.seeds r).val
  /-- Every counter matches the exact `CountMin.run` bucket counter. -/
  counters_mem : ∀ (r : Fin d) (j : Fin (2 ^ M)),
    x.mem (counterAddr base d M r.val j.val) =
      CountMin.get (CountMin.run (rowHashBank hM s.seeds) s.stream) r j
  /-- Total stream mass fits in a `w`-bit word, preventing counter overflow. -/
  mass_fits : Fits w (CountMin.mass s.stream)

/-- `Rep` depends only on `rBase` and memory inside `[base, base + sketchSpace d M)`. -/
theorem Rep.congr {base d w₀ M w : ℕ} {hM : M ≤ w₀} {s : SketchState d w₀ M}
    {x x' : Data rCM}
    (hreg : x'.regs rBase = x.regs rBase)
    (hmem : ∀ a ∈ (Block.mk base (sketchSpace d M)).footprint, x'.mem a = x.mem a)
    (hbdd : x'.Bounded w) (hr : Rep base d w₀ M w hM s x) :
    Rep base d w₀ M w hM s x' where
  bounded := hbdd
  base_eq := hreg.trans hr.base_eq
  header_d := (hmem base (by simp [Block.mem_footprint, Block.Owns, sketchSpace])).trans
    hr.header_d
  header_w0 := (hmem (base + 1)
    (by simp [Block.mem_footprint, Block.Owns, sketchSpace]; omega)).trans hr.header_w0
  header_M := (hmem (base + 2)
    (by simp [Block.mem_footprint, Block.Owns, sketchSpace]; omega)).trans hr.header_M
  seeds_mem r := (hmem _ (seedAddr_mem_footprint r.isLt)).trans (hr.seeds_mem r)
  counters_mem r j := (hmem _ (counterAddr_mem_footprint r.isLt j.isLt)).trans
    (hr.counters_mem r j)
  mass_fits := hr.mass_fits

end Cslib.DataStructure.CountMin.WordRAM
