/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.ExactTriangle.Defs
public import CslibFrontier.Algorithms.ThreeSum.Defs
public import CslibFrontier.Algorithms.ThreeSum.Convolution
public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Signed.Encoding
public import CslibFrontier.Computability.WordRAM.Time
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Algorithms.Lean.Query.BinarySearch
import CslibFrontier.Algorithms.WordRAM.NatLog
import CslibFrontier.Algorithms.WordRAM.NatSqrt
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Deterministic Subquadratic Unrestricted-Universe Zero-Weight Triangle and Convolution-3SUM
This module formalizes deterministic (`IsRandFree`, `¬ReadsWidth`), standard-basis
(`Cslib.WordRAM.Basis.standard`) Word-RAM algorithms over **arbitrary `W`-bit signed integer
weights** with **no polynomial magnitude restriction** (unlike
`CslibFrontier/Algorithms/WordRAM/ThreeSum/Decision/One9992.lean`, which assumes
`|z| ≤ (n + 2) ^ κ`), together with the pure combinatorial foundations for unrestricted
distinct-position 3SUM:
1. **Unrestricted-Weight Zero-Weight Triangle (`chanDomZeroTriangleProgram`):**
   Following `[Chan2008]`, partitions the middle layer into slabs of size
   `d(t) = max 1 (⌊log₂(t + 2)⌋ / (3 * ⌊log₂(⌊log₂(t + 2)⌋ + 2)⌋))` (depending only on `t`,
   never on `W`), enumerates slab permutations via Fisher–Yates decoding, and executes an
   explicit-stack dominance recursion using in-place key-indexed heapsort and bisection.
   Decides `Cslib.Algorithms.ExactTriangle.HasZeroTriangle` in `O(t³ (log log t)² / log t)`
   Word-RAM instructions and `O(t log t)` extra working space for arbitrary signed weights
   satisfying `z.natAbs < 2 ^ (W - 4)` at width `W ≥ 6 * ⌈log₂(t + 2)⌉`.
2. **Unrestricted Convolution-3SUM (`unrestrictedConv3SumProgram`):**
   Reuses `Cslib.Algorithms.ThreeSum.convolution_iff_sqrt` (`[VassilevskaWilliamsWilliams2013]`)
   with `t = ⌊√n⌋ + 1` and calls the Zero-Weight Triangle subroutine `2 * t` times with filler
   `2 * M + 1`. Decides `Cslib.Algorithms.ThreeSum.Convolution` in
   `O(n² (log log n)² / log n)` Word-RAM instructions and `O(n)` total space for arbitrary signed
   weights satisfying `z.natAbs < 2 ^ (W - 6)` at width `W ≥ max 8 (6 * ⌈log₂(n + 2)⌉)`.
3. **Combinatorial & Asymptotic Foundations for Unrestricted Distinct-Position 3SUM:**
   Following `[GronlundPettie2018]`, establishes `threeSumAdmissible`,
   `hasSolution_iff_compressed`, `exists_distinct_triple_of_four_pairs`, tie-cycle-safe
   `insertSortByCmp_spec`, `indexBucket_collision_bound`, `threeSumBlockSize_spec`,
   `threeSum_tableSize_le_sqrt`, and `threeSumBlockSize_asymptotics`
   (`O(n² (log log n)^(3/2) / √(log n))`).
## Main definitions
* `ZeroTriangleInstance`, `ZeroTriangleInstance.encode`, `ZeroTriangleInstance.Admissible`:
  unrestricted-weight tripartite Zero-Weight Triangle instances and width admissibility.
* `conv3SumAdmissible`, `threeSumAdmissible`: unrestricted-weight width admissibility for
  Convolution-3SUM and distinct-position 3SUM over arbitrary `List ℤ`.
* `chanSlabSize`, `threeSumBlockSize`: length-only discrete parameter schedules.
* `chanDomZeroTriangleCode`, `chanDomZeroTriangleProgram`: deterministic Word-RAM Zero-Weight
  Triangle decider.
* `unrestrictedConv3SumCode`, `unrestrictedConv3SumProgram`: deterministic Word-RAM
  Convolution-3SUM decider.
## Main results
* `uniformDecidableInO_chanDomZeroTriangle`: `UniformDecidableInO .standard` certificate for
  unrestricted-weight Zero-Weight Triangle in `O(t³ (log log t)² / log t)`.
* `uniformDecidableInO_unrestrictedConv3Sum`: `UniformDecidableInO .standard` certificate for
  unrestricted Convolution-3SUM in `O(n² (log log n)² / log n)`.
* `hasSolution_iff_compressed`, `exists_distinct_triple_of_four_pairs`, `insertSortByCmp_spec`,
  `indexBucket_collision_bound`, `threeSum_tableSize_le_sqrt`, `threeSumBlockSize_asymptotics`:
  combinatorial and asymptotic foundations for unrestricted distinct-position 3SUM.
## References
* [T. M. Chan, *All-Pairs Shortest Paths with Real Weights in O(n³ / log n) Time*][Chan2008]
* [A. Grønlund and S. Pettie, *Threesomes, Degenerates, and Love Triangles*][GronlundPettie2018]
* [V. Vassilevska Williams and R. Williams, *Finding, minimizing, and counting weighted
  subgraphs*][VassilevskaWilliamsWilliams2013]
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

open Cslib.WordRAM
open Cslib.Algorithms.ExactTriangle (HasZeroTriangle)
open Cslib.Algorithms.ThreeSum (HasSolution Convolution weightAB weightBC weightAC)
open scoped Finset

/-! ## Part 1: Input Domains, Encodings, and Unrestricted Width Admissibility -/

/-- An unrestricted-weight Zero-Weight Triangle instance: `t` vertices per part and three
`t × t` signed integer edge-weight matrices, with no polynomial magnitude restriction. -/
structure ZeroTriangleInstance where
  /-- Number of vertices in each of the three parts `A`, `B`, `C`. -/
  t : ℕ
  /-- Edge weights between parts `A` and `B`. -/
  wAB : Fin t → Fin t → ℤ
  /-- Edge weights between parts `B` and `C`. -/
  wBC : Fin t → Fin t → ℤ
  /-- Edge weights between parts `A` and `C`. -/
  wAC : Fin t → Fin t → ℤ

/-- Row-major `Signed.encode` flattening of a `t × t` integer matrix. -/
@[expose] def encodeMatrix {t : ℕ} (M : Fin t → Fin t → ℤ) : List ℕ :=
  (List.finRange t).flatMap fun a =>
    (List.finRange t).map fun b => Signed.encode (M a b)

/-- Flat unsigned Word-RAM encoding of a `ZeroTriangleInstance`: `t` followed by row-major
`Signed.encode` entries of `wAB`, `wBC`, and `wAC` (length `1 + 3 * t * t`). -/
@[expose] def ZeroTriangleInstance.encode (I : ZeroTriangleInstance) : List ℕ :=
  I.t :: (encodeMatrix I.wAB ++ encodeMatrix I.wBC ++ encodeMatrix I.wAC)

/-- Unrestricted-weight width admissibility for Zero-Weight Triangle: physical word width
`W ≥ 6 * ⌈log₂(t + 2)⌉` and arbitrary `W`-bit signed weights with `z.natAbs < 2 ^ (W - 4)`. -/
@[expose] def ZeroTriangleInstance.Admissible (I : ZeroTriangleInstance) (W : ℕ) : Prop :=
  6 * Nat.clog 2 (I.t + 2) ≤ W ∧
    ∀ a b : Fin I.t,
      (I.wAB a b).natAbs < 2 ^ (W - 4) ∧
      (I.wBC a b).natAbs < 2 ^ (W - 4) ∧
      (I.wAC a b).natAbs < 2 ^ (W - 4)

/-- Unrestricted-weight width admissibility for Convolution-3SUM over an arbitrary integer list:
`W ≥ max 8 (6 * ⌈log₂(n + 2)⌉)` and every entry satisfies `z.natAbs < 2 ^ (W - 6)`. -/
@[expose] def conv3SumAdmissible (input : List ℤ) (W : ℕ) : Prop :=
  max 8 (6 * Nat.clog 2 (input.length + 2)) ≤ W ∧
    ∀ z ∈ input, z.natAbs < 2 ^ (W - 6)

/-- Unrestricted-weight width admissibility for distinct-position 3SUM over an arbitrary integer
list: `W ≥ 8 * ⌈log₂(n + 2)⌉` and every entry satisfies `z.natAbs < 2 ^ (W - 4)`. -/
@[expose] def threeSumAdmissible (input : List ℤ) (W : ℕ) : Prop :=
  8 * Nat.clog 2 (input.length + 2) ≤ W ∧
    ∀ z ∈ input, z.natAbs < 2 ^ (W - 4)

private def maxAbsList : List ℤ → ℕ
  | [] => 0
  | z :: zs => max z.natAbs (maxAbsList zs)

private theorem le_maxAbsList {xs : List ℤ} {z : ℤ} (hz : z ∈ xs) :
    z.natAbs ≤ maxAbsList xs := by
  induction xs with
  | nil => cases hz
  | cons a tl ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

private theorem length_encodeMatrix {t : ℕ} (M : Fin t → Fin t → ℤ) :
    (encodeMatrix M).length = t * t := by
  unfold encodeMatrix
  rw [List.length_flatMap]
  have hmap : (List.finRange t).map (fun a : Fin t =>
      ((List.finRange t).map fun b => Signed.encode (M a b)).length) =
      List.replicate t t := by
    refine List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

private theorem getElem_encodeMatrix {t : ℕ} (M : Fin t → Fin t → ℤ)
    (a b : Fin t) (h : a.val * t + b.val < (encodeMatrix M).length) :
    (encodeMatrix M)[a.val * t + b.val]'h = Signed.encode (M a b) := by
  let row : Fin t → List ℕ := fun r => (List.finRange t).map fun c => Signed.encode (M r c)
  have hrow_len (r : Fin t) : (row r).length = t := by
    simp only [row, List.length_map, List.length_finRange]
  have hflat : ∀ (L : List (Fin t)) (p q : ℕ) (hp : p < L.length) (hq : q < t)
      (hidx : p * t + q < (L.flatMap row).length),
      (L.flatMap row)[p * t + q]'hidx = (row (L[p]'hp))[q]'(by rw [hrow_len]; exact hq) := by
    intro L
    induction L with
    | nil =>
      intro p _ hp
      cases hp
    | cons x xs ih =>
      intro p q hp hq hidx
      cases p with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
        exact List.getElem_append_left (by rw [hrow_len]; exact hq)
      | succ p =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hrow_len]; nlinarith)]
        have hsub : (p + 1) * t + q - (row x).length = p * t + q := by
          rw [hrow_len]
          ring_nf
          omega
        simp only [hsub]
        exact ih p q (Nat.lt_of_succ_lt_succ hp) hq _
  have hres := hflat (List.finRange t) a.val b.val
    (by simp only [List.length_finRange]; exact a.isLt) b.isLt h
  simp only [row, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta] at hres
  exact hres

private theorem mem_encodeMatrix_iff {t : ℕ} {M : Fin t → Fin t → ℤ} {v : ℕ} :
    v ∈ encodeMatrix M ↔ ∃ a b : Fin t, Signed.encode (M a b) = v := by
  simp only [encodeMatrix, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]

private theorem two_pow_mul_clog_ge (k t : ℕ) :
    (t + 2) ^ k ≤ 2 ^ (k * Nat.clog 2 (t + 2)) := by
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two (t + 2)) k

private theorem fits_signed_encode_of_lt_two_pow_sub {z : ℤ} {W k : ℕ}
    (hk : 1 ≤ k) (hkW : k ≤ W) (hm : z.natAbs < 2 ^ (W - k)) : Fits W (Signed.encode z) := by
  have he := Signed.encode_le_two_mul_add_one (Nat.le_sub_one_of_lt hm)
  have hpos : 0 < 2 ^ (W - k) := Nat.two_pow_pos _
  have hpow : 2 * 2 ^ (W - k) ≤ 2 ^ W := by
    calc 2 * 2 ^ (W - k) = 2 ^ (W - k + 1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by omega)
  unfold Fits
  omega

private theorem fits_of_mul_add_le_pow {W k m c d : ℕ}
    (hk : k ≤ W) (hc : 0 < c) (hm : m < 2 ^ (W - k)) (hcd : c + d ≤ 2 ^ k) :
    Fits W (c * m + d) := by
  have hpos : 1 ≤ 2 ^ (W - k) := Nat.one_le_two_pow
  have hpow : 2 ^ k * 2 ^ (W - k) = 2 ^ W := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  have h1 : c * m + c ≤ c * 2 ^ (W - k) := by
    have : m + 1 ≤ 2 ^ (W - k) := hm
    nlinarith
  have h2 : d ≤ d * 2 ^ (W - k) := Nat.le_mul_of_pos_right d hpos
  have h3 : (c + d) * 2 ^ (W - k) ≤ 2 ^ k * 2 ^ (W - k) := Nat.mul_le_mul_right _ hcd
  unfold Fits
  nlinarith

private theorem natAbs_lt_two_pow_of_le_maxAbs {M W k : ℕ} {z : ℤ}
    (hW : Nat.log 2 (M + 1) + (k + 1) ≤ W) (hz : z.natAbs ≤ M) :
    z.natAbs < 2 ^ (W - k) := by
  have h1 : M + 1 < 2 ^ (Nat.log 2 (M + 1) + 1) :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two (M + 1)
  have h2 : Nat.log 2 (M + 1) + 1 ≤ W - k := by omega
  exact (hz.trans_lt (Nat.lt_succ_self M)).trans (h1.trans_le (Nat.pow_le_pow_right (by decide) h2))

private theorem inputFits_signedMap {input : List ℤ} {W c k : ℕ}
    (hc : 2 ≤ c) (hk : 1 ≤ k) (hkW : k ≤ W) (hWc : c * Nat.clog 2 (input.length + 2) ≤ W)
    (hbd : ∀ z ∈ input, z.natAbs < 2 ^ (W - k)) : InputFits W (input.map Signed.encode) := by
  have hpow : (input.length + 2) ^ c ≤ 2 ^ W :=
    (two_pow_mul_clog_ge c input.length).trans (Nat.pow_le_pow_right (by decide) hWc)
  refine ⟨?_, fun v hv => ?_⟩
  · unfold Fits
    rw [List.length_map]
    have h1 : input.length < (input.length + 2) ^ 2 := by nlinarith
    have h2 : (input.length + 2) ^ 2 ≤ (input.length + 2) ^ c :=
      Nat.pow_le_pow_right (by omega) hc
    omega
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
    exact fits_signed_encode_of_lt_two_pow_sub hk hkW (hbd z hz)

/-- Every `ZeroTriangleInstance` fits at any admissible width `W`. -/
theorem ZeroTriangleInstance.inputFits_of_admissible {I : ZeroTriangleInstance} {W : ℕ}
    (hW : I.Admissible W) : InputFits W I.encode := by
  obtain ⟨hW6, hbd⟩ := hW
  have hclog : 1 ≤ Nat.clog 2 (I.t + 2) := Nat.clog_pos Nat.one_lt_two (by omega)
  have hpow6 : (I.t + 2) ^ 6 ≤ 2 ^ W :=
    (two_pow_mul_clog_ge 6 I.t).trans (Nat.pow_le_pow_right (by decide) hW6)
  have hpow_ge : (I.t + 2) ^ 2 ≤ (I.t + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpow_3 : (I.t + 2) ^ 3 ≤ (I.t + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hlen : I.encode.length = 1 + 3 * (I.t * I.t) := by
    simp only [ZeroTriangleInstance.encode, List.length_cons, List.length_append,
      length_encodeMatrix]
    omega
  refine ⟨?_, fun v hv => ?_⟩
  · unfold Fits
    rw [hlen]
    have h1 : 1 + 3 * (I.t * I.t) < (I.t + 2) ^ 3 := by
      have : (I.t + 2) ^ 3 = I.t * I.t * I.t + 6 * (I.t * I.t) + 12 * I.t + 8 := by ring
      omega
    omega
  · simp only [ZeroTriangleInstance.encode, List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | ((h1 | h2) | h3)
    · unfold Fits
      have : I.t < (I.t + 2) ^ 2 := by nlinarith
      omega
    · obtain ⟨a, b, rfl⟩ := mem_encodeMatrix_iff.mp h1
      exact fits_signed_encode_of_lt_two_pow_sub (by decide) (by omega) (hbd a b).1
    · obtain ⟨a, b, rfl⟩ := mem_encodeMatrix_iff.mp h2
      exact fits_signed_encode_of_lt_two_pow_sub (by decide) (by omega) (hbd a b).2.1
    · obtain ⟨a, b, rfl⟩ := mem_encodeMatrix_iff.mp h3
      exact fits_signed_encode_of_lt_two_pow_sub (by decide) (by omega) (hbd a b).2.2

/-- Every `ZeroTriangleInstance` has an admissible fitting word width (unrestricted universe). -/
theorem inputAdmissible_zeroTriangle :
    InputAdmissible (fun _ (I : ZeroTriangleInstance) => I.encode)
      ZeroTriangleInstance.Admissible := by
  intro I
  let flatM : List ℤ :=
    (List.finRange I.t).flatMap fun a =>
      (List.finRange I.t).flatMap fun b => [I.wAB a b, I.wBC a b, I.wAC a b]
  let M := maxAbsList flatM
  let W := max (6 * Nat.clog 2 (I.t + 2)) (Nat.log 2 (M + 1) + 5)
  have hAd : I.Admissible W := by
    refine ⟨le_max_left _ _, fun a b => ?_⟩
    have hlt (z : ℤ) (hz : z ∈ ([I.wAB a b, I.wBC a b, I.wAC a b] : List ℤ)) :
        z.natAbs < 2 ^ (W - 4) :=
      natAbs_lt_two_pow_of_le_maxAbs (le_max_right _ _) (le_maxAbsList (by
        simp only [flatM, List.mem_flatMap, List.mem_finRange, true_and]
        exact ⟨a, b, hz⟩))
    exact ⟨hlt _ (by simp), hlt _ (by simp), hlt _ (by simp)⟩
  exact ⟨W, hAd, I.inputFits_of_admissible hAd⟩

/-- Every list of integers fits at any `conv3SumAdmissible` width `W`. -/
theorem inputFits_of_conv3SumAdmissible {input : List ℤ} {W : ℕ}
    (hW : conv3SumAdmissible input W) : InputFits W (input.map Signed.encode) :=
  inputFits_signedMap (by decide) (by decide) (by have := (le_max_left _ _).trans hW.1; omega)
    ((le_max_right _ _).trans hW.1) hW.2

/-- Every list of integers has a `conv3SumAdmissible` fitting width (unrestricted universe). -/
theorem inputAdmissible_conv3Sum :
    InputAdmissible (fun _ (input : List ℤ) => input.map Signed.encode) conv3SumAdmissible := by
  intro input
  let W := max (max 8 (6 * Nat.clog 2 (input.length + 2))) (Nat.log 2 (maxAbsList input + 1) + 7)
  have hAd : conv3SumAdmissible input W :=
    ⟨le_max_left _ _, fun _ hz =>
      natAbs_lt_two_pow_of_le_maxAbs (le_max_right _ _) (le_maxAbsList hz)⟩
  exact ⟨W, hAd, inputFits_of_conv3SumAdmissible hAd⟩

/-- Every list of integers fits at any `threeSumAdmissible` width `W`. -/
theorem inputFits_of_threeSumAdmissible {input : List ℤ} {W : ℕ}
    (hW : threeSumAdmissible input W) : InputFits W (input.map Signed.encode) := by
  have hclog : 1 ≤ Nat.clog 2 (input.length + 2) := Nat.clog_pos Nat.one_lt_two (by omega)
  exact inputFits_signedMap (by decide) (by decide) (by have := hW.1; omega) hW.1 hW.2

/-- Every list of integers has a `threeSumAdmissible` fitting width (unrestricted universe). -/
theorem inputAdmissible_threeSum :
    InputAdmissible (fun _ (input : List ℤ) => input.map Signed.encode) threeSumAdmissible := by
  intro input
  let W := max (8 * Nat.clog 2 (input.length + 2)) (Nat.log 2 (maxAbsList input + 1) + 5)
  have hAd : threeSumAdmissible input W :=
    ⟨le_max_left _ _, fun _ hz =>
      natAbs_lt_two_pow_of_le_maxAbs (le_max_right _ _) (le_maxAbsList hz)⟩
  exact ⟨W, hAd, inputFits_of_threeSumAdmissible hAd⟩

/-! ## Part 2: Length-Only Discrete Parameter Schedules & Pure Combinatorial Lemmas -/

/-- `[Chan2008]` slab size `d(t) = max 1 (⌊log₂(t + 2)⌋ / (3 * ⌊log₂(⌊log₂(t + 2)⌋ + 2)⌋))`,
depending strictly on the matrix dimension `t` (never on physical word width `W`). -/
@[expose] def chanSlabSize (t : ℕ) : ℕ :=
  let b := Nat.log 2 (t + 2)
  max 1 (b / (3 * Nat.log 2 (b + 2)))

/-- Iterative helper computing the discrete maximizer `s ≥ 1` satisfying
`5 * s * (s - 1) * (Nat.log 2 s + 1) ≤ budget`. -/
@[expose] def threeSumBlockSizeAux (budget s : ℕ) : ℕ → ℕ
  | 0 => s
  | fuel + 1 =>
    let s' := s + 1
    if 5 * s' * (s' - 1) * (Nat.log 2 s' + 1) ≤ budget then
      threeSumBlockSizeAux budget s' fuel
    else
      s

/-- Block size `s(r)` for unrestricted distinct-position 3SUM, depending only on `r`
(never on physical word width `W`). -/
@[expose] def threeSumBlockSize (r : ℕ) : ℕ :=
  threeSumBlockSizeAux (Nat.log 2 r / 2) 1 (Nat.log 2 r / 2)

private def shiftSigned (M : ℕ) (z : ℤ) : ℕ :=
  if z < 0 then M - z.natAbs else M + z.natAbs

private theorem shiftSigned_coe {M : ℕ} {z : ℤ} (hz : z.natAbs ≤ M) :
    (shiftSigned M z : ℤ) = z + (M : ℤ) := by
  unfold shiftSigned
  split_ifs with h
  · have hna : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos (le_of_lt h)
    rw [Nat.cast_sub hz, hna]
    omega
  · have hna : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg (by omega)
    rw [Nat.cast_add, hna]
    omega

private theorem shiftSigned_le_two_mul {M : ℕ} {z : ℤ} (hz : z.natAbs ≤ M) :
    shiftSigned M z ≤ 2 * M := by
  unfold shiftSigned
  split_ifs <;> omega

private theorem shiftSigned_sum_three_iff {M : ℕ} {a b c : ℤ}
    (ha : a.natAbs ≤ M) (hb : b.natAbs ≤ M) (hc : c.natAbs ≤ M) :
    shiftSigned M a + shiftSigned M b + shiftSigned M c = 3 * M ↔ a + b + c = 0 := by
  have ha' := shiftSigned_coe ha
  have hb' := shiftSigned_coe hb
  have hc' := shiftSigned_coe hc
  omega

private theorem chanSlabSize_pos (t : ℕ) : 1 ≤ chanSlabSize t :=
  le_max_left 1 _

private theorem factorial_le_pow_self : ∀ n : ℕ, n.factorial ≤ n ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (n + 1)
      ((factorial_le_pow_self n).trans (Nat.pow_le_pow_left (Nat.le_succ n) n))

/-- Pure-`ℕ` key inequality for Chan's slab size: whenever `chanSlabSize t ≥ 2`,
`d! * (Nat.clog 2 (2 * t) + 2) ^ d * 2 ^ d ≤ t + 2` holds unconditionally with zero
crossover threshold. -/
theorem chanSlabSize_work_le {t : ℕ} (hd2 : 2 ≤ chanSlabSize t) :
    let d := chanSlabSize t; let L := Nat.clog 2 (2 * t)
    d.factorial * (L + 2) ^ d * 2 ^ d ≤ t + 2 := by
  dsimp only
  set b := Nat.log 2 (t + 2)
  set ll := Nat.log 2 (b + 2)
  set d := chanSlabSize t
  set L := Nat.clog 2 (2 * t)
  have hd_eq : d = b / (3 * ll) := by
    have : d = max 1 (b / (3 * ll)) := rfl
    omega
  have hll4 : 4 ≤ ll := by
    by_contra hlt
    have hlt_b : b + 2 < 2 ^ (ll + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two (b + 2)
    rcases (by omega : ll = 0 ∨ ll = 1 ∨ ll = 2 ∨ ll = 3) with h | h | h | h <;>
      rw [h] at hd_eq hlt_b <;> norm_num at hd_eq hlt_b <;> omega
  have hb_ge : 24 ≤ b := by
    have := Nat.mul_div_le b (3 * ll)
    have : 2 ≤ b / (3 * ll) := by omega
    nlinarith
  have ht_lt : t + 2 < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two (t + 2)
  have hL_le : L ≤ b + 2 := by
    refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr ?_
    calc 2 * t ≤ 2 * (t + 2) := by omega
      _ ≤ 2 * 2 ^ (b + 1) := Nat.mul_le_mul_left 2 (le_of_lt ht_lt)
      _ = 2 ^ (b + 2) := by ring
  have hb2_lt : b + 2 < 2 ^ (ll + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two (b + 2)
  have hL2_le : L + 2 ≤ 2 ^ (ll + 2) := by
    calc L + 2 ≤ 2 * (b + 2) := by omega
      _ ≤ 2 * 2 ^ (ll + 1) := Nat.mul_le_mul_left 2 (le_of_lt hb2_lt)
      _ = 2 ^ (ll + 2) := by ring
  have hd_le : d ≤ 2 ^ (ll + 1) := by
    have : d ≤ b := hd_eq ▸ Nat.div_le_self b (3 * ll)
    omega
  have hmul_exp : d * (2 * ll + 4) ≤ b := by
    have h2 : d * (2 * ll + 4) ≤ d * (3 * ll) := Nat.mul_le_mul_left d (by omega)
    have h3 : d * (3 * ll) ≤ b := by
      rw [hd_eq, Nat.mul_comm]
      exact Nat.mul_div_le b (3 * ll)
    omega
  calc d.factorial * (L + 2) ^ d * 2 ^ d
      ≤ d ^ d * (L + 2) ^ d * 2 ^ d := by
        gcongr
        exact factorial_le_pow_self d
    _ ≤ (2 ^ (ll + 1)) ^ d * (2 ^ (ll + 2)) ^ d * 2 ^ d := by gcongr
    _ = 2 ^ ((ll + 1) * d) * 2 ^ ((ll + 2) * d) * 2 ^ (1 * d) := by
        rw [← pow_mul, ← pow_mul, Nat.one_mul]
    _ = 2 ^ (d * (2 * ll + 4)) := by
        rw [← pow_add, ← pow_add]
        congr 1
        ring
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hmul_exp
    _ ≤ t + 2 := Nat.pow_log_le_self 2 (by omega)
private theorem clog_half_le {sz : ℕ} (hsz : 2 ≤ sz) :
    Nat.clog 2 (sz / 2) ≤ Nat.clog 2 sz - 1 ∧
      Nat.clog 2 (sz - sz / 2) ≤ Nat.clog 2 sz - 1 := by
  set k := Nat.clog 2 sz; have hk1 : 1 ≤ k := Nat.clog_pos Nat.one_lt_two (by omega)
  have hsz_le : sz ≤ 2 ^ k := Nat.le_pow_clog Nat.one_lt_two sz
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  constructor
  · exact Nat.clog_le_of_le_pow (by omega)
  · exact Nat.clog_le_of_le_pow (by omega)

/-! ### Fisher–Yates Factorial Decoding Bijection -/

/-- One Fisher–Yates swap-and-pop step: given remaining pool `pool` of length `len`, swap
`pool[q]` with `pool[len - 1]`, yielding `(pool[q], newPoolPrefix)`. -/
@[expose] def fyStep (pool : List ℕ) (q : ℕ) : ℕ × List ℕ :=
  let v := pool.getD q 0; let last := pool.getD (pool.length - 1) 0
  let p' := (pool.set q last).take (pool.length - 1)
  (v, p')

/-- Decode a factorial-number-system index `idx < n!` into a permutation of `List.range n`
via Fisher–Yates swaps (matching our `O(n)` Word-RAM loop identically). -/
@[expose] def fyDecodeLoop : ℕ → List ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, pool, rem =>
    let q := rem % (k + 1); let (v, pool') := fyStep pool q
    v :: fyDecodeLoop k pool' (rem / (k + 1))

/-- Fisher–Yates decoded permutation of `0 .. n - 1` for `idx < n!`. -/
@[expose] def fyDecode (n idx : ℕ) : List ℕ :=
  fyDecodeLoop n (List.range n) idx
private theorem fyStep_perm {pool : List ℕ} {q : ℕ} (hq : q < pool.length) :
    let res := fyStep pool q
    (res.1 :: res.2).Perm pool ∧ res.2.length = pool.length - 1 := by
  have hpos : 0 < pool.length := by omega
  have hlast_lt : pool.length - 1 < pool.length := by omega
  have hsplit : pool = pool.take (pool.length - 1) ++ [pool[pool.length - 1]'hlast_lt] := by
    have h1 := List.take_append_drop (pool.length - 1) pool
    have h2 : pool.drop (pool.length - 1) = [pool[pool.length - 1]'hlast_lt] := by
      refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp [List.getElem_drop]
    rw [h2] at h1; exact h1.symm
  dsimp only [fyStep]
  have hv : pool.getD q 0 = pool[q]'hq := by simp [List.getD_eq_getElem?_getD, hq]
  have hl : pool.getD (pool.length - 1) 0 = pool[pool.length - 1]'hlast_lt := by
    simp [List.getD_eq_getElem?_getD, hlast_lt]
  rw [hv, hl]; refine ⟨?_, by simp [List.length_take, List.length_set]⟩
  by_cases hqe : q = pool.length - 1
  · subst hqe
    have htake : (pool.set (pool.length - 1) (pool[pool.length - 1]'hlast_lt)).take
        (pool.length - 1) = pool.take (pool.length - 1) := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.getElem_take, List.getElem_set]
      have hne : pool.length - 1 ≠ i := by simp at hi; omega
      simp [hne]
    rw [htake]
    conv_rhs => rw [hsplit]
    exact (List.perm_append_singleton _ _).symm
  · have hq_lt' : q < pool.length - 1 := by omega
    let pref := pool.take (pool.length - 1)
    have hpref_len : pref.length = pool.length - 1 := by simp [pref]
    have hq_pref : q < pref.length := by omega
    have hpref_q : pref[q]'hq_pref = pool[q]'hq := by simp [pref]
    have hset_take : (pool.set q (pool[pool.length - 1]'hlast_lt)).take (pool.length - 1) =
        pref.set q (pool[pool.length - 1]'hlast_lt) := by
      refine List.ext_getElem (by simp [pref]) fun i hi _ => ?_
      simp only [List.getElem_take, List.getElem_set, pref]
    rw [hset_take]
    have hpref_split : pref = pref.take q ++ [pref[q]'hq_pref] ++ pref.drop (q + 1) := by
      have h1 := List.take_append_drop q pref
      have h2 : pref.drop q = pref[q]'hq_pref :: pref.drop (q + 1) :=
        List.drop_eq_getElem_cons hq_pref
      rw [h2] at h1
      conv_lhs => rw [← h1]
      rw [List.append_assoc, List.singleton_append]
    have hset_split : pref.set q (pool[pool.length - 1]'hlast_lt) =
        pref.take q ++ [pool[pool.length - 1]'hlast_lt] ++ pref.drop (q + 1) := by
      rw [List.set_eq_take_cons_drop _ hq_pref]; simp [List.append_assoc]
    rw [hset_split]
    conv_rhs => rw [hsplit]
    change (pool[q]'hq :: (pref.take q ++ [pool[pool.length - 1]'hlast_lt] ++
      pref.drop (q + 1))).Perm (pref ++ [pool[pool.length - 1]'hlast_lt])
    conv_rhs => rw [hpref_split, hpref_q]
    have h1 : (pool[q]'hq :: (pref.take q ++ [pool[pool.length - 1]'hlast_lt] ++
        pref.drop (q + 1))).Perm
        (pool[q]'hq :: (pref.take q ++ pref.drop (q + 1) ++
          [pool[pool.length - 1]'hlast_lt])) := by
      refine List.Perm.cons _ ?_
      simp only [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm
    have h2 : (pool[q]'hq :: (pref.take q ++ pref.drop (q + 1) ++
        [pool[pool.length - 1]'hlast_lt])).Perm
        (pref.take q ++ (pool[q]'hq :: pref.drop (q + 1)) ++
          [pool[pool.length - 1]'hlast_lt]) := by
      simp only [List.append_assoc]; exact List.perm_middle.symm
    have h3 : pref.take q ++ (pool[q]'hq :: pref.drop (q + 1)) ++
        [pool[pool.length - 1]'hlast_lt] =
        pref.take q ++ [pool[q]'hq] ++ pref.drop (q + 1) ++
          [pool[pool.length - 1]'hlast_lt] := by
      simp [List.append_assoc]
    exact h3 ▸ (h1.trans h2)
private theorem fyDecodeLoop_perm : ∀ (k : ℕ) (pool : List ℕ) (rem : ℕ),
    pool.length = k → (fyDecodeLoop k pool rem).Perm pool
  | 0, pool, _, hlen => by
    cases pool with
    | nil => exact List.Perm.refl _
    | cons _ _ => simp at hlen
  | k + 1, pool, rem, hlen => by
    unfold fyDecodeLoop
    have hq : rem % (k + 1) < pool.length := by rw [hlen]; exact Nat.mod_lt rem (by omega)
    obtain ⟨hperm, hlen'⟩ := fyStep_perm hq
    have hrec := fyDecodeLoop_perm k (fyStep pool (rem % (k + 1))).2 (rem / (k + 1)) (by omega)
    exact (List.Perm.cons _ hrec).trans hperm
private theorem fyDecodeLoop_injective : ∀ (k : ℕ) (pool : List ℕ),
    pool.length = k → pool.Nodup →
    ∀ r₁ r₂ : ℕ, r₁ < k.factorial → r₂ < k.factorial →
      fyDecodeLoop k pool r₁ = fyDecodeLoop k pool r₂ → r₁ = r₂
  | 0, _, _, _, r₁, r₂, hr₁, hr₂, _ => by
    simp only [Nat.factorial_zero] at hr₁ hr₂
    omega
  | k + 1, pool, hlen, hnd, r₁, r₂, hr₁, hr₂, heq => by
    unfold fyDecodeLoop at heq
    obtain ⟨hv_eq, htl_eq⟩ := List.cons.inj heq
    have hq₁ : r₁ % (k + 1) < pool.length := by rw [hlen]; exact Nat.mod_lt r₁ (Nat.succ_pos k)
    have hq₂ : r₂ % (k + 1) < pool.length := by rw [hlen]; exact Nat.mod_lt r₂ (Nat.succ_pos k)
    simp only [List.getD_eq_getElem?_getD, hq₁, hq₂, getElem?_pos, Option.getD_some] at hv_eq
    have hmod_eq : r₁ % (k + 1) = r₂ % (k + 1) := (List.Nodup.getElem_inj_iff hnd).mp hv_eq
    rw [hmod_eq] at htl_eq
    obtain ⟨hperm, hlen'⟩ := fyStep_perm hq₂
    have hnd' : (fyStep pool (r₂ % (k + 1))).2.Nodup :=
      (List.nodup_cons.mp (hperm.nodup_iff.mpr hnd)).2
    have hdiv₁ : r₁ / (k + 1) < k.factorial := Nat.div_lt_of_lt_mul (Nat.factorial_succ k ▸ hr₁)
    have hdiv₂ : r₂ / (k + 1) < k.factorial := Nat.div_lt_of_lt_mul (Nat.factorial_succ k ▸ hr₂)
    have hdiv_eq : r₁ / (k + 1) = r₂ / (k + 1) :=
      fyDecodeLoop_injective k _ (by omega) hnd' _ _ hdiv₁ hdiv₂ htl_eq
    have h1 := Nat.div_add_mod r₁ (k + 1)
    have h2 := Nat.div_add_mod r₂ (k + 1)
    rw [hdiv_eq, hmod_eq] at h1
    omega

/-- Every `fyDecode n idx` is a permutation of `List.range n`. -/
theorem fyDecode_perm (n idx : ℕ) : (fyDecode n idx).Perm (List.range n) :=
  fyDecodeLoop_perm n (List.range n) idx (List.length_range)

/-- Distinct indices `idx₁, idx₂ < n!` decode to distinct permutations of `List.range n`. -/
theorem fyDecode_injective {n idx₁ idx₂ : ℕ} (h₁ : idx₁ < n.factorial) (h₂ : idx₂ < n.factorial)
    (heq : fyDecode n idx₁ = fyDecode n idx₂) : idx₁ = idx₂ :=
  fyDecodeLoop_injective n (List.range n) List.length_range List.nodup_range idx₁ idx₂ h₁ h₂ heq

/-- Surjectivity of Fisher–Yates decoding: every permutation `p` of `List.range n` arises as
`fyDecode n idx` for a unique `idx < n!`. -/
theorem fyDecode_surjective {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range n)) :
    ∃ idx < n.factorial, fyDecode n idx = p := by
  have aux : ∀ (k : ℕ) (pool p : List ℕ), pool.length = k → p.Perm pool →
      ∃ idx < k.factorial, fyDecodeLoop k pool idx = p := by
    intro k
    induction k with
    | zero =>
      intro pool p hlen hp; have hpnil : pool = [] := List.eq_nil_of_length_eq_zero hlen
      subst hpnil; have hp' : p = [] := (List.Perm.nil_eq hp.symm).symm
      exact ⟨0, by simp, by simp [fyDecodeLoop, hp']⟩
    | succ k ih =>
      intro pool p hlen hp
      cases p with
      | nil =>
        have := hp.length_eq; simp [hlen] at this
      | cons hd tl =>
        have hmem : hd ∈ pool := hp.subset List.mem_cons_self
        obtain ⟨q, hq, hpool_q⟩ := List.getElem_of_mem hmem; have hq_k : q < k + 1 := by omega
        obtain ⟨hstep_perm, hstep_len⟩ := fyStep_perm hq
        have hstep1 : (fyStep pool q).1 = hd := by
          simp [fyStep, List.getD_eq_getElem?_getD, hq, hpool_q]
        rw [hstep1] at hstep_perm
        have htl_perm : tl.Perm (fyStep pool q).2 :=
          (List.perm_cons hd).mp (hp.trans hstep_perm.symm)
        obtain ⟨rem, hrem_lt, hrec⟩ := ih (fyStep pool q).2 tl (by omega) htl_perm
        refine ⟨(k + 1) * rem + q, ?_, ?_⟩
        · rw [Nat.factorial_succ]; nlinarith
        · unfold fyDecodeLoop
          have hmod : ((k + 1) * rem + q) % (k + 1) = q := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hq_k]
          have hdiv : ((k + 1) * rem + q) / (k + 1) = rem := by
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq_k, Nat.add_zero]
          dsimp only
          rw [hmod, hdiv, hstep1, hrec]
  exact aux n (List.range n) p List.length_range hp

/-! ### Exact Lexicographic Partition Across Slab Permutations -/

/-- The lexicographic-order dominance predicate for permutation `π` of `List.range d` on a
pair `(a, c)` with edge weights `wAB, wBC`: for every adjacent pair `r, r + 1`, the pair
`(v(π[r]), π[r]) <lex (v(π[r+1]), π[r+1])` where `v(k) = wAB a k + wBC k c`. -/
@[expose] def SlabPermMatches (d : ℕ) (v : ℕ → ℤ) (π : List ℕ) : Prop :=
  ∀ r : ℕ, (hr : r + 1 < d) →
    let u := π.getD r 0; let w := π.getD (r + 1) 0
    v u < v w ∨ (v u = v w ∧ u < w)
private theorem slabPermMatches_iff_shifted {d M : ℕ} {wAB wBC : ℕ → ℤ} {π : List ℕ}
    (hπ_len : π.length = d) (hπ_nd : π.Nodup)
    (hAB : ∀ k, (wAB k).natAbs ≤ M) (hBC : ∀ k, (wBC k).natAbs ≤ M) :
    SlabPermMatches d (fun k => wAB k + wBC k) π ↔
      ∀ r : ℕ, r + 1 < d →
        let u := π.getD r 0; let w := π.getD (r + 1) 0
        shiftSigned M (wAB u) + (2 * M - shiftSigned M (wAB w)) + (if w < u then 1 else 0) ≤
          shiftSigned M (wBC w) + (2 * M - shiftSigned M (wBC u)) := by
  refine forall₂_congr fun r hr => ?_
  dsimp only
  have hr0 : r < π.length := by omega
  have hr1 : r + 1 < π.length := by omega
  have hne : π.getD r 0 ≠ π.getD (r + 1) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr0,
      List.getElem?_eq_getElem hr1, Option.getD_some]
    intro heq; have := (List.Nodup.getElem_inj_iff hπ_nd).mp heq; omega
  set u := π.getD r 0; set w := π.getD (r + 1) 0
  have hABu := shiftSigned_coe (hAB u); have hABw := shiftSigned_coe (hAB w)
  have hBCu := shiftSigned_coe (hBC u); have hBCw := shiftSigned_coe (hBC w)
  have hle1 := shiftSigned_le_two_mul (hAB w); have hle2 := shiftSigned_le_two_mul (hBC u)
  have hsub1 : ((2 * M - shiftSigned M (wAB w) : ℕ) : ℤ) =
      2 * (M : ℤ) - (shiftSigned M (wAB w) : ℤ) := by omega
  have hsub2 : ((2 * M - shiftSigned M (wBC u) : ℕ) : ℤ) =
      2 * (M : ℤ) - (shiftSigned M (wBC u) : ℤ) := by omega
  by_cases hwu : w < u <;> simp only [hwu, ↓reduceIte, add_zero]
  · constructor <;> intro h
    · omega
    · have h1z : ((shiftSigned M (wAB u) + (2 * M - shiftSigned M (wAB w)) + 1 : ℕ) : ℤ) ≤
          ((shiftSigned M (wBC w) + (2 * M - shiftSigned M (wBC u)) : ℕ) : ℤ) := by
        exact_mod_cast h
      simp only [Nat.cast_add, Nat.cast_one, hsub1, hsub2] at h1z; omega
  · constructor <;> intro h
    · omega
    · have h1z : ((shiftSigned M (wAB u) + (2 * M - shiftSigned M (wAB w)) : ℕ) : ℤ) ≤
          ((shiftSigned M (wBC w) + (2 * M - shiftSigned M (wBC u)) : ℕ) : ℤ) := by
        exact_mod_cast h
      simp only [Nat.cast_add, hsub1, hsub2] at h1z; omega

/-- For any value function `v : ℕ → ℤ` on `0 .. d - 1`, there exists a **unique** factorial index
`idx < d!` whose Fisher–Yates permutation `π = fyDecode d idx` satisfies `SlabPermMatches d v π`
(in particular, `r ↦ v (π[r])` is monotonically non-decreasing). -/
theorem existsUnique_fyDecode_slabPermMatches (d : ℕ) (v : ℕ → ℤ) :
    ∃! idx : ℕ, idx < d.factorial ∧ SlabPermMatches d v (fyDecode d idx) := by
  let leKey : ℕ → ℕ → Bool := fun i j => decide (v i < v j ∨ (v i = v j ∧ i ≤ j))
  let p := (List.range d).mergeSort leKey
  have hp_perm : p.Perm (List.range d) := List.mergeSort_perm (List.range d) leKey
  have hp_len : p.length = d := hp_perm.length_eq.trans List.length_range
  have hp_nd : p.Nodup := hp_perm.nodup_iff.mpr List.nodup_range
  have hp_pw : p.Pairwise (fun i j => leKey i j = true) :=
    List.pairwise_mergeSort (le := leKey)
      (fun a b c hab hbc => by
        simp only [leKey, decide_eq_true_eq] at hab hbc ⊢
        omega)
      (fun a b => by
        simp only [leKey, Bool.or_eq_true, decide_eq_true_eq]
        omega)
      (List.range d)
  have hp_match : SlabPermMatches d v p := by
    intro r hr
    have hr0 : r < p.length := by omega
    have hr1 : r + 1 < p.length := by omega
    have hrel := List.pairwise_iff_getElem.mp hp_pw r (r + 1) hr0 hr1 (by omega)
    have hne : p[r]'hr0 ≠ p[r + 1]'hr1 := fun heq => by
      have := (List.Nodup.getElem_inj_iff hp_nd).mp heq
      omega
    simp only [leKey, decide_eq_true_eq] at hrel
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr0,
      List.getElem?_eq_getElem hr1, Option.getD_some]
    omega
  obtain ⟨idx₀, hidx₀_lt, hidx₀_eq⟩ := fyDecode_surjective hp_perm
  refine ⟨idx₀, ⟨hidx₀_lt, hidx₀_eq.symm ▸ hp_match⟩, ?_⟩
  rintro idx ⟨hidx_lt, hmatch⟩
  apply fyDecode_injective hidx_lt hidx₀_lt
  rw [hidx₀_eq]
  set q := fyDecode d idx
  have hq_perm : q.Perm (List.range d) := fyDecode_perm d idx
  have hq_len : q.length = d := hq_perm.length_eq.trans List.length_range
  have hstrict : ∀ (L : List ℕ), L.length = d → SlabPermMatches d v L →
      L.Pairwise (fun a b => v a < v b ∨ (v a = v b ∧ a < b)) := by
    intro L hL hm
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    induction j with
    | zero => omega
    | succ j ih =>
      have hstep := hm j (by omega)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < L.length),
        List.getElem?_eq_getElem hj, Option.getD_some] at hstep
      by_cases hij' : i = j
      · subst hij'
        exact hstep
      · have hprev := ih (by omega) (by omega)
        omega
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ _ _ => by omega)
    (hstrict q hq_len hmatch) (hstrict p hp_len hp_match) (hq_perm.trans hp_perm.symm)

/-- If `SlabPermMatches d v π`, then `r ↦ v (π.getD r 0)` is monotonically non-decreasing on
`0 .. d - 1`. -/
theorem slabPermMatches_mono {d : ℕ} {v : ℕ → ℤ} {π : List ℕ}
    (hm : SlabPermMatches d v π) {i j : ℕ} (hij : i ≤ j) (hj : j < d) :
    v (π.getD i 0) ≤ v (π.getD j 0) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ j ih =>
    by_cases hij' : i = j + 1
    · subst hij'; exact le_rfl
    · have hprev := ih (by omega) (by omega)
      have hstep := hm j hj
      dsimp only at hstep; omega

/-! ### Pure Combinatorics for Unrestricted Distinct-Position 3SUM -/

private theorem card_filter_getElem_eq_count {α : Type*} [DecidableEq α] (A : List α) (z : α) :
    #(Finset.univ.filter fun p : Fin A.length => A[p.val] = z) = A.count z := by
  rw [List.count_eq_length_filter]
  have h1 : #(Finset.univ.filter fun p : Fin A.length => A[p.val] = z) =
      ((List.finRange A.length).filter fun p => decide (A[p.val] = z)).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange A.length).filter _)]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_filter, List.mem_finRange, decide_eq_true_eq]
  rw [h1]
  have h2 : A = (List.finRange A.length).map fun p => A[p.val] :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  conv_rhs => rw [h2, List.filter_map]
  rw [List.length_map]
  rfl

/-- Run-length compression correctness: given a duplicate-free value list `V` with positive
multiplicities `cnt` matching `xs.count` for every value in `V`, `HasSolution xs` splits
exhaustively into `(0, 0, 0)`, `(a, a, -2a)` with `a ≠ 0`, or three distinct indices in `V`. -/
theorem hasSolution_iff_compressed {xs : List ℤ} {V : List ℤ} {cnt : List ℕ}
    (hV_nodup : V.Nodup)
    (hcnt_eq : ∀ i : Fin V.length, cnt.getD i.val 0 = xs.count V[i.val])
    (hcnt_pos : ∀ i : Fin V.length, 1 ≤ xs.count V[i.val])
    (hcover : ∀ z ∈ xs, z ∈ V) :
    HasSolution (fun i : Fin xs.length => xs[i.val]) ↔
      (∃ i : Fin V.length, V[i.val] = 0 ∧ 3 ≤ cnt.getD i.val 0) ∨
      (∃ i j : Fin V.length, V[i.val] ≠ 0 ∧ 2 ≤ cnt.getD i.val 0 ∧
        2 * V[i.val] + V[j.val] = 0) ∨
      (∃ i j k : Fin V.length, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ V[i.val] + V[j.val] + V[k.val] = 0) := by
  have hV_inj : ∀ a b : Fin V.length, V[a.val] = V[b.val] → a = b := fun a b hab =>
    Fin.ext ((List.Nodup.getElem_inj_iff hV_nodup).mp hab)
  constructor
  · rintro ⟨p, q, r, hpq, hqr, hpr, hsum⟩
    dsimp only at hsum
    obtain ⟨ip, hip_lt, hip_eq⟩ := List.getElem_of_mem (hcover _ (List.getElem_mem p.isLt))
    obtain ⟨iq, hiq_lt, hiq_eq⟩ := List.getElem_of_mem (hcover _ (List.getElem_mem q.isLt))
    obtain ⟨ir, hir_lt, hir_eq⟩ := List.getElem_of_mem (hcover _ (List.getElem_mem r.isLt))
    let fi : Fin V.length := ⟨ip, hip_lt⟩
    let fj : Fin V.length := ⟨iq, hiq_lt⟩
    let fk : Fin V.length := ⟨ir, hir_lt⟩
    change V[fi.val] = xs[p.val] at hip_eq
    change V[fj.val] = xs[q.val] at hiq_eq
    change V[fk.val] = xs[r.val] at hir_eq
    have hcnt_le (a : Fin V.length) (S : Finset (Fin xs.length))
        (hS : ∀ u ∈ S, xs[u.val] = V[a.val]) : #S ≤ cnt.getD a.val 0 :=
      (hcnt_eq a).symm ▸ (card_filter_getElem_eq_count xs V[a.val]).symm ▸
        Finset.card_le_card fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, hS u hu⟩
    have hpair {a b : Fin xs.length} {fa fb : Fin V.length} (hab : a ≠ b)
        (hfa : xs[a.val] = V[fa.val]) (hfb : xs[b.val] = V[fa.val])
        (hsum2 : 2 * V[fa.val] + V[fb.val] = 0) (hne : fa ≠ fb) :
        ∃ i j : Fin V.length, V[i.val] ≠ 0 ∧ 2 ≤ cnt.getD i.val 0 ∧
          2 * V[i.val] + V[j.val] = 0 := by
      have hc := hcnt_le fa {a, b} fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hfa
        · exact Finset.mem_singleton.mp hu' ▸ hfb
      have hcard2 : #({a, b} : Finset (Fin xs.length)) = 2 := by finset_card
      exact ⟨fa, fb, fun h0 => hne (hV_inj fa fb (by omega)), by omega, hsum2⟩
    by_cases h1 : fi = fj
    · have hq' : xs[q.val] = V[fi.val] := hiq_eq.symm.trans (congrArg (V[·.val]) h1.symm)
      by_cases h2 : fj = fk
      · left
        have hr' : xs[r.val] = V[fi.val] :=
          hir_eq.symm.trans (congrArg (V[·.val]) (h1.trans h2).symm)
        have hc := hcnt_le fi {p, q, r} fun u hu => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact hip_eq.symm
          · exact hq'
          · exact hr'
        have hcard3 : #({p, q, r} : Finset (Fin xs.length)) = 3 := by finset_card
        exact ⟨fi, by omega, by omega⟩
      · exact Or.inr (Or.inl (hpair hpq hip_eq.symm hq' (by omega) fun e => h2 (h1.symm.trans e)))
    · by_cases h2 : fj = fk
      · have hr' : xs[r.val] = V[fj.val] := hir_eq.symm.trans (congrArg (V[·.val]) h2.symm)
        exact Or.inr (Or.inl (hpair hqr hiq_eq.symm hr' (by omega) (Ne.symm h1)))
      · by_cases h3 : fi = fk
        · have hr' : xs[r.val] = V[fi.val] := hir_eq.symm.trans (congrArg (V[·.val]) h3.symm)
          exact Or.inr (Or.inl (hpair hpr hip_eq.symm hr' (by omega) h1))
        · exact Or.inr (Or.inr ⟨fi, fj, fk, h1, h2, h3, by omega⟩)
  · have hpick (a : Fin V.length) : ∃ u : Fin xs.length, xs[u.val] = V[a.val] := by
      have hpos : 0 < #(Finset.univ.filter fun u : Fin xs.length => xs[u.val] = V[a.val]) := by
        rw [card_filter_getElem_eq_count]
        exact hcnt_pos a
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      exact ⟨u, (Finset.mem_filter.mp hu).right⟩
    rintro (⟨i, hV0, h3⟩ | ⟨i, j, hne0, h2, hsum⟩ | ⟨i, j, k, hij, hjk, hik, hsum⟩)
    · have hgt : 2 < #(Finset.univ.filter fun p : Fin xs.length => xs[p.val] = V[i.val]) := by
        rw [card_filter_getElem_eq_count, ← hcnt_eq i]
        omega
      obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.mp hgt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq hr
      exact ⟨p, q, r, hpq, hqr, hpr, by change xs[p.val] + xs[q.val] + xs[r.val] = 0; omega⟩
    · have hgt1 : 1 < #(Finset.univ.filter fun p : Fin xs.length => xs[p.val] = V[i.val]) := by
        rw [card_filter_getElem_eq_count, ← hcnt_eq i]
        omega
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt1
      obtain ⟨r, hr⟩ := hpick j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      exact ⟨p, q, r, hpq, fun h => by subst h; omega, fun h => by subst h; omega,
        by change xs[p.val] + xs[q.val] + xs[r.val] = 0; omega⟩
    · obtain ⟨p, hp⟩ := hpick i
      obtain ⟨q, hq⟩ := hpick j
      obtain ⟨r, hr⟩ := hpick k
      exact ⟨p, q, r, fun e => hij (hV_inj i j (hp.symm.trans (e ▸ hq))),
        fun e => hjk (hV_inj j k (hq.symm.trans (e ▸ hr))),
        fun e => hik (hV_inj i k (hp.symm.trans (e ▸ hr))),
        by change xs[p.val] + xs[q.val] + xs[r.val] = 0; omega⟩

/-- **Exact 3-Bad-Pair Distinctness Lemma:** On any sequence `V` injective on `{0, ..., r - 1}`,
for any fixed `k`, at most 3 pairs `(i, j)` satisfying `V[i] + V[j] = target` can fail
`i ≠ j ∧ j ≠ k ∧ i ≠ k`. Hence any set of `≥ 4` distinct pairs `(i, j)` with `V[i] + V[j] = target`
unconditionally contains a pairwise-distinct triple `(i, j, k)`. -/
theorem exists_distinct_triple_of_four_pairs {r target k : ℕ} {V : ℕ → ℕ}
    (hV_inj : ∀ a b, a < r → b < r → V a = V b → a = b)
    (S : Finset (ℕ × ℕ)) (hS_card : 4 ≤ S.card)
    (hS_mem : ∀ p ∈ S, p.1 < r ∧ p.2 < r ∧ V p.1 + V p.2 = target) :
    ∃ p ∈ S, p.1 ≠ p.2 ∧ p.2 ≠ k ∧ p.1 ≠ k := by
  let B := S.filter fun p => p.1 = p.2 ∨ p.2 = k ∨ p.1 = k
  have hB1 : #(S.filter fun p => p.1 = p.2) ≤ 1 := by
    refine Finset.card_le_one.mpr fun p hp q hq => ?_
    simp only [Finset.mem_filter] at hp hq
    have hp' := hS_mem p hp.1
    have hq' := hS_mem q hq.1
    have h1 : V p.1 = V q.1 := by
      rw [← hp.2] at hp'
      rw [← hq.2] at hq'
      omega
    have h2 : p.1 = q.1 := hV_inj p.1 q.1 hp'.1 hq'.1 h1
    exact Prod.ext h2 (by omega)
  have hB_coord (useFirst : Bool) :
      #(S.filter fun p => (if useFirst then p.1 else p.2) = k) ≤ 1 := by
    refine Finset.card_le_one.mpr fun p hp q hq => ?_
    simp only [Finset.mem_filter] at hp hq
    have hp' := hS_mem p hp.1
    have hq' := hS_mem q hq.1
    cases useFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp hq
    · have h1 : V p.1 = V q.1 := by
        rw [hp.2] at hp'
        rw [hq.2] at hq'
        omega
      exact Prod.ext (hV_inj p.1 q.1 hp'.1 hq'.1 h1) (by omega)
    · have h1 : V p.2 = V q.2 := by
        rw [hp.2] at hp'
        rw [hq.2] at hq'
        omega
      exact Prod.ext (by omega) (hV_inj p.2 q.2 hp'.2.1 hq'.2.1 h1)
  have hB2 := hB_coord false
  have hB3 := hB_coord true
  simp only [Bool.false_eq_true, ↓reduceIte] at hB2 hB3
  have hB_le : #B ≤ 3 := by
    have hsub : B ⊆ (S.filter fun p => p.1 = p.2) ∪
        ((S.filter fun p => p.2 = k) ∪ (S.filter fun p => p.1 = k)) := by
      intro p hp
      simp only [B, Finset.mem_filter, Finset.mem_union] at hp ⊢
      rcases hp.2 with h1 | h2 | h3
      · exact Or.inl ⟨hp.1, h1⟩
      · exact Or.inr (Or.inl ⟨hp.1, h2⟩)
      · exact Or.inr (Or.inr ⟨hp.1, h3⟩)
    finset_card
  have hdiff : (S \ B).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hsub : S ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨p, hp⟩ := hdiff
  rw [Finset.mem_sdiff] at hp
  refine ⟨p, hp.1, ?_⟩
  have hnotB := hp.2
  simp only [B, Finset.mem_filter, hp.1, true_and, not_or] at hnotB
  exact ⟨hnotB.1, hnotB.2.1, hnotB.2.2⟩

/-- Right-to-left insertion step scanning a reversed prefix `revPref` into suffix `suf`. -/
@[expose] def insertByCmpGo {α : Type*} (cmp : α → α → Bool) (x : α) :
    List α → List α → List α
  | [], suf => x :: suf
  | y :: rest, suf =>
    if cmp x y then insertByCmpGo cmp x rest (y :: suf)
    else rest.reverse ++ (y :: x :: suf)

/-- **Tie-Cycle Monotonicity Lemma for Right-Scan Insertion:** If a comparator `cmp` preserves all
strict inequalities of a valuation `val` (`val x < val y → cmp x y = true ∧ cmp y x = false`),
then even when `cmp` has arbitrary directed cycles among tied elements (`val x = val y`),
inserting `x` into a `val`-monotone list by scanning from the right preserves `val`-monotonicity. -/
@[expose] def insertByCmp {α : Type*} (cmp : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | ys => insertByCmpGo cmp x ys.reverse []

/-- Insertion sort using `insertByCmp` (matching our Word-RAM inner insertion loop). -/
@[expose] def insertSortByCmp {α : Type*} (cmp : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertByCmp cmp x (insertSortByCmp cmp xs)
private theorem insertByCmp_go_spec {α : Type*} (val : α → ℕ) (cmp : α → α → Bool)
    (hcmp : ∀ a b, val a < val b → cmp a b = true ∧ cmp b a = false) (x : α)
    (revPref suf : List α)
    (hpw : (revPref.reverse ++ suf).Pairwise (fun a b => val a ≤ val b))
    (hsuf : ∀ z ∈ suf, val x ≤ val z) :
    (insertByCmpGo cmp x revPref suf).Pairwise (fun a b => val a ≤ val b) ∧
      (insertByCmpGo cmp x revPref suf).Perm (x :: (revPref.reverse ++ suf)) := by
  induction revPref generalizing suf with
  | nil =>
    simp only [insertByCmpGo, List.reverse_nil, List.nil_append]
    exact ⟨List.pairwise_cons.mpr ⟨hsuf, hpw⟩, List.Perm.refl _⟩
  | cons y rest ih =>
    simp only [insertByCmpGo]
    have hrew : (y :: rest).reverse ++ suf = rest.reverse ++ (y :: suf) := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrew] at hpw ⊢
    by_cases hc : cmp x y = true
    · simp only [hc, ↓reduceIte]
      have hxy : val x ≤ val y := by
        by_contra hlt
        have hfalse := (hcmp y x (by omega)).2
        rw [hfalse] at hc
        cases hc
      refine ih (y :: suf) hpw fun z hz => ?_
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hxy
      · exact hsuf z hz'
    · have hcf : cmp x y = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      have hyx : val y ≤ val x := by
        by_contra hlt
        exact hc (hcmp x y (by omega)).1
      obtain ⟨hrest_pw, hysuf_pw, hcross⟩ := List.pairwise_append.mp hpw
      obtain ⟨hy_suf, hsuf_pw⟩ := List.pairwise_cons.mp hysuf_pw
      refine ⟨List.pairwise_append.mpr ⟨hrest_pw,
          List.pairwise_cons.mpr ⟨fun z hz => ?_, List.pairwise_cons.mpr ⟨hsuf, hsuf_pw⟩⟩,
          fun a ha z hz => ?_⟩,
        (List.Perm.append_left _ (List.Perm.swap x y suf)).trans List.perm_middle⟩
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact hyx
        · exact hy_suf z hz'
      · have hay : val a ≤ val y := hcross a ha y List.mem_cons_self
        simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | hz'
        · exact hay
        · exact hay.trans hyx
        · exact hcross a ha z (List.mem_cons_of_mem y hz')

/-- **Tie-Cycle Monotonicity Theorem:** `insertSortByCmp cmp xs` is always a permutation of `xs`
and is monotonically non-decreasing in `val`, even when `cmp` contains cycles among equal `val`s. -/
theorem insertSortByCmp_spec {α : Type*} (val : α → ℕ) (cmp : α → α → Bool)
    (hcmp : ∀ a b, val a < val b → cmp a b = true ∧ cmp b a = false) (xs : List α) :
    (insertSortByCmp cmp xs).Pairwise (fun a b => val a ≤ val b) ∧
      (insertSortByCmp cmp xs).Perm xs := by
  induction xs with
  | nil => exact ⟨.nil, .nil⟩
  | cons x tl ih =>
    unfold insertSortByCmp
    cases hys : insertSortByCmp cmp tl with
    | nil =>
      rw [hys] at ih; simp only [insertByCmp]
      exact ⟨List.pairwise_singleton _ _, List.Perm.cons x ih.2⟩
    | cons y ys =>
      rw [hys] at ih; unfold insertByCmp
      have hgo := insertByCmp_go_spec val cmp hcmp x (y :: ys).reverse []
        (by simpa using ih.1) (fun _ h => by simp at h)
      refine ⟨hgo.1, hgo.2.trans ?_⟩
      simpa using List.Perm.cons x ih.2

/-- **Index-Bucketed Collision Bound:** Partitioning `L` sorted differences into `K ≥ 1` equal
index buckets of size at most `B = (L + K - 1) / K` produces at most `K * B ^ 2` colliding
ordered pairs, bounded unconditionally by `L ^ 2 / K + 2 * L + K` (even on all-zeros inputs). -/
theorem indexBucket_collision_bound {L K : ℕ} (hK : 1 ≤ K) :
    let B := (L + K - 1) / K
    K * B ^ 2 ≤ L ^ 2 / K + 2 * L + K := by
  dsimp only
  set B := (L + K - 1) / K; have hKB : K * B ≤ L + K - 1 := Nat.mul_div_le (L + K - 1) K
  have hKB_le : K * B ≤ L + K := (by omega); have h1 : K * (K * B ^ 2) = (K * B) ^ 2 := by ring
  have h2 : (K * B) ^ 2 ≤ (L + K) ^ 2 := Nat.pow_le_pow_left hKB_le 2
  have h3 : (L + K) ^ 2 = L ^ 2 + 2 * K * L + K * K := by ring
  have h4 : K * (L ^ 2 / K + 2 * L + K) + (K - 1) ≥ L ^ 2 + 2 * K * L + K * K := by
    have hdm := Nat.div_add_mod (L ^ 2) K
    have hmod : L ^ 2 % K ≤ K - 1 := by
      have := Nat.mod_lt (L ^ 2) (by omega : 0 < K); omega
    nlinarith
  have h5 : K * (K * B ^ 2) ≤ K * (L ^ 2 / K + 2 * L + K) + (K - 1) := by omega
  by_contra hgt
  push Not at hgt
  have h6 : K * (L ^ 2 / K + 2 * L + K + 1) ≤ K * (K * B ^ 2) := Nat.mul_le_mul_left K hgt
  rw [Nat.mul_add, Nat.mul_one] at h6; omega

/-- Properties of `threeSumBlockSize r`: always `≥ 1`, satisfies the table-size budget
`5 * s * (s - 1) * (Nat.log 2 s + 1) ≤ Nat.log 2 r / 2`, and is maximal. -/
theorem threeSumBlockSize_spec (r : ℕ) :
    let s := threeSumBlockSize r
    1 ≤ s ∧
    5 * s * (s - 1) * (Nat.log 2 s + 1) ≤ Nat.log 2 r / 2 ∧
    Nat.log 2 r / 2 < 5 * (s + 1) * s * (Nat.log 2 (s + 1) + 1) := by
  dsimp only [threeSumBlockSize]; set B := Nat.log 2 r / 2
  suffices ∀ (fuel s : ℕ), 1 ≤ s → 5 * s * (s - 1) * (Nat.log 2 s + 1) ≤ B → B < s + fuel →
      let t := threeSumBlockSizeAux B s fuel
      1 ≤ t ∧ 5 * t * (t - 1) * (Nat.log 2 t + 1) ≤ B ∧
      B < 5 * (t + 1) * t * (Nat.log 2 (t + 1) + 1) by
    exact this B 1 le_rfl (by simp) (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro s hs hle hB; simp only [threeSumBlockSizeAux]; refine ⟨hs, hle, ?_⟩
    have h1 : 1 ≤ Nat.log 2 (s + 1) + 1 := by omega
    have h2 : s ≤ 5 * (s + 1) * s := by nlinarith
    have h3 : 5 * (s + 1) * s ≤ 5 * (s + 1) * s * (Nat.log 2 (s + 1) + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  | succ fuel ih =>
    intro s hs hle hB; unfold threeSumBlockSizeAux
    dsimp only
    split_ifs with hnext
    · exact ih (s + 1) (by omega) (by simpa using hnext) (by omega)
    · refine ⟨hs, hle, ?_⟩
      simpa using (Nat.lt_of_not_ge hnext)

/-- The Four-Russians table size `K ^ (s * (s - 1))` with `K = s ^ 5` and
`s = threeSumBlockSize r` is unconditionally at most `Nat.sqrt r` for every `r ≥ 1`. -/
theorem threeSum_tableSize_le_sqrt {r : ℕ} (hr : 1 ≤ r) :
    let s := threeSumBlockSize r
    (s ^ 5) ^ (s * (s - 1)) ≤ Nat.sqrt r := by
  dsimp only
  set s := threeSumBlockSize r; obtain ⟨hs1, hbud, _⟩ := threeSumBlockSize_spec r
  have hr0 : r ≠ 0 := by omega
  have hs_pow : s ≤ 2 ^ (Nat.log 2 s + 1) := le_of_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two s)
  have htab : (s ^ 5) ^ (s * (s - 1)) ≤ 2 ^ (Nat.log 2 r / 2) := by
    calc (s ^ 5) ^ (s * (s - 1))
        = s ^ (5 * (s * (s - 1))) := by rw [← pow_mul]
      _ ≤ (2 ^ (Nat.log 2 s + 1)) ^ (5 * (s * (s - 1))) := Nat.pow_le_pow_left hs_pow _
      _ = 2 ^ ((Nat.log 2 s + 1) * (5 * (s * (s - 1)))) := by rw [← pow_mul]
      _ ≤ 2 ^ (Nat.log 2 r / 2) := Nat.pow_le_pow_right (by decide) (by
          have hcomm : (Nat.log 2 s + 1) * (5 * (s * (s - 1))) =
              5 * s * (s - 1) * (Nat.log 2 s + 1) := by ring
          rw [hcomm]; exact hbud)
  refine htab.trans (Nat.le_sqrt.mpr ?_)
  calc 2 ^ (Nat.log 2 r / 2) * 2 ^ (Nat.log 2 r / 2)
      = 2 ^ (Nat.log 2 r / 2 + Nat.log 2 r / 2) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ Nat.log 2 r := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ r := Nat.pow_log_le_self 2 hr0

/-! ### Real Asymptotic Bounds for All Three Engines -/
private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  simpa only [Real.log_exp] using Real.log_le_log (by positivity) h


private theorem log_add_four_bounds {n : ℕ} (hn : 16 ≤ n) :
    0 < Real.log (n + 4 : ℝ) ∧ 2 ≤ Real.log (n + 4 : ℝ) ∧
    1 ≤ Real.log (Real.log (n + 4 : ℝ) + 2) ∧ (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hn4_ge : (20 : ℝ) ≤ (n + 4 : ℝ) := by cast_linarith
  have hlog_pos : 0 < Real.log (n + 4 : ℝ) := Real.log_pos (by linarith)
  have hlog_ge2 : 2 ≤ Real.log (n + 4 : ℝ) := by
    have h2 : Real.exp 2 ≤ 20 := by
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
        _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
        _ ≤ 3 * 3 := by nlinarith [Real.exp_pos 1]
        _ ≤ 20 := by norm_num
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) (h2.trans hn4_ge)
  have hll_ge1 : 1 ≤ Real.log (Real.log (n + 4 : ℝ) + 2) := by
    have h1 : Real.exp 1 ≤ Real.log (n + 4 : ℝ) + 2 := by linarith [Real.exp_one_lt_d9]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  exact ⟨hlog_pos, hlog_ge2, hll_ge1, hlog2_ge⟩

private theorem nat_log_two_le_two_mul_real_log {m : ℕ} (hm : 0 < m) :
    (Nat.log 2 m : ℝ) ≤ 2 * Real.log (m : ℝ) := by
  have hlog2 := (log_add_four_bounds (n := 16) le_rfl).2.2.2
  have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h1 := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at h1
  nlinarith

private theorem real_log_add_four_le_nat_log {m a : ℕ} (hm : 16 ≤ m) (ha : a ≤ 2) :
    Real.log (m + 4 : ℝ) ≤ ((Nat.log 2 (m + a) + 2 : ℕ) : ℝ) := by
  have hlt : m + a < 2 ^ (Nat.log 2 (m + a) + 1) :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two (m + a)
  have hpow : m + 4 ≤ 2 ^ (Nat.log 2 (m + a) + 2) := by
    have : 2 ^ (Nat.log 2 (m + a) + 2) = 2 * 2 ^ (Nat.log 2 (m + a) + 1) := by
      rw [pow_succ, Nat.mul_comm]
    omega
  have h1 : Real.log (m + 4 : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 (m + a) + 2)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  rw [Real.log_pow] at h1
  nlinarith [log_two_le_one]

private theorem nat_log_two_le_four_ll {n k : ℕ} (hn : 16 ≤ n) (hk0 : 0 < k)
    (hk : k ≤ Nat.log 2 (n + 2) + 2) :
    (Nat.log 2 k : ℝ) ≤ 4 * Real.log (Real.log (n + 4 : ℝ) + 2) := by
  obtain ⟨_, _, hll_ge1, _⟩ := log_add_four_bounds hn
  have h1 : (Nat.log 2 k : ℝ) ≤ 2 * Real.log (k : ℝ) := nat_log_two_le_two_mul_real_log hk0
  have hb_le : (Nat.log 2 (n + 2) : ℝ) ≤ 2 * Real.log (n + 4 : ℝ) := by
    have hlog := nat_log_two_le_two_mul_real_log (m := n + 2) (by omega)
    have hmono : Real.log ((n + 2 : ℕ) : ℝ) ≤ Real.log (n + 4 : ℝ) :=
      Real.log_le_log (by positivity) (by cast_linarith)
    linarith
  have hk_le : (k : ℝ) ≤ 2 * (Real.log (n + 4 : ℝ) + 2) := by cast_linarith
  have h2 : Real.log (k : ℝ) ≤ Real.log (2 * (Real.log (n + 4 : ℝ) + 2)) :=
    Real.log_le_log (by positivity) hk_le
  rw [Real.log_mul (by norm_num) (by positivity)] at h2
  linarith [log_two_le_one]

/-- Asymptotic lower bound on `chanSlabSize t`: `chanSlabSize t = Ω(log t / log log t)`
and `Nat.log 2 (chanSlabSize t) + 2 = O(log log t)`. -/
theorem chanSlabSize_asymptotics :
    ∃ C : ℝ, 0 < C ∧ ∀ t ≥ 16,
      (((t + chanSlabSize t - 1) / chanSlabSize t : ℕ) : ℝ) *
        ((Nat.log 2 (chanSlabSize t) + 2 : ℕ) : ℝ) ≤
        C * ((t : ℝ) * (Real.log (Real.log (t + 4) + 2)) ^ 2 / Real.log (t + 4)) := by
  refine ⟨1000, by norm_num, fun t ht => ?_⟩
  set d := chanSlabSize t
  set b := Nat.log 2 (t + 2)
  set ll := Nat.log 2 (b + 2)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  obtain ⟨hlog_t4_pos, _, hll_log_ge, _⟩ := log_add_four_bounds ht
  have hb4 : 4 ≤ b := Nat.le_log_of_pow_le Nat.one_lt_two (by omega : 2 ^ 4 ≤ t + 2)
  have hll2 : 2 ≤ ll := Nat.le_log_of_pow_le Nat.one_lt_two (by omega : 2 ^ 2 ≤ b + 2)
  have hd_pos : 1 ≤ d := chanSlabSize_pos t
  have hll_le : (ll : ℝ) ≤ 4 * Real.log (Real.log (t + 4 : ℝ) + 2) :=
    nat_log_two_le_four_ll ht (by omega) le_rfl
  have hlog_le_dll : Real.log (t + 4 : ℝ) ≤ 12 * (d : ℝ) * (ll : ℝ) := by
    have hdiv : b ≤ (b / (3 * ll) + 1) * (3 * ll) := by
      have h1 := Nat.div_add_mod b (3 * ll)
      have h2 := Nat.mod_lt b (by omega : 0 < 3 * ll)
      nlinarith
    have hd_ge : b / (3 * ll) ≤ d := le_max_right 1 _
    have hbd : b + 2 ≤ 12 * d * ll := by nlinarith
    exact (real_log_add_four_le_nat_log ht (by decide : 2 ≤ 2)).trans (by exact_mod_cast hbd)
  have hlogd_le : ((Nat.log 2 d + 2 : ℕ) : ℝ) ≤ 6 * Real.log (Real.log (t + 4 : ℝ) + 2) := by
    have hd_le_b2 : d ≤ b + 2 := by
      have : b / (3 * ll) ≤ b := Nat.div_le_self b (3 * ll)
      have : d = max 1 (b / (3 * ll)) := rfl
      omega
    have hlogd : Nat.log 2 d ≤ ll := Nat.log_mono_right hd_le_b2
    cast_linarith
  have hceil_le : (((t + d - 1) / d : ℕ) : ℝ) ≤ 2 * (t : ℝ) / (d : ℝ) := by
    have hd_le_t : d ≤ t := by
      have h2b : b < 2 ^ b := Nat.lt_two_pow_self
      have h2b_le : 2 ^ b ≤ t + 2 := Nat.pow_log_le_self 2 (by omega : t + 2 ≠ 0)
      have : b / (3 * ll) ≤ b / 2 := Nat.div_le_div_left (by omega : 2 ≤ 3 * ll) (by omega)
      have : d = max 1 (b / (3 * ll)) := rfl
      omega
    have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    rw [le_div_iff₀ hd_r]
    have h1 : (t + d - 1) / d * d ≤ t + d - 1 := Nat.div_mul_le_self (t + d - 1) d
    exact_mod_cast (by omega : (t + d - 1) / d * d ≤ 2 * t)
  have hd_r_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hinv_d : 1 / (d : ℝ) ≤
      48 * Real.log (Real.log (t + 4 : ℝ) + 2) / Real.log (t + 4 : ℝ) := by
    rw [div_le_div_iff₀ hd_r_pos hlog_t4_pos]
    nlinarith
  calc (((t + d - 1) / d : ℕ) : ℝ) * ((Nat.log 2 d + 2 : ℕ) : ℝ)
      ≤ (2 * (t : ℝ) / (d : ℝ)) * (6 * Real.log (Real.log (t + 4 : ℝ) + 2)) := by gcongr
    _ = 12 * (t : ℝ) * Real.log (Real.log (t + 4 : ℝ) + 2) * (1 / (d : ℝ)) := by ring
    _ ≤ 12 * (t : ℝ) * Real.log (Real.log (t + 4 : ℝ) + 2) *
          (48 * Real.log (Real.log (t + 4 : ℝ) + 2) / Real.log (t + 4 : ℝ)) := by gcongr
    _ = 576 * ((t : ℝ) * (Real.log (Real.log (t + 4 : ℝ) + 2)) ^ 2 / Real.log (t + 4 : ℝ)) := by
          ring
    _ ≤ 1000 * ((t : ℝ) * (Real.log (Real.log (t + 4 : ℝ) + 2)) ^ 2 / Real.log (t + 4 : ℝ)) := by
          gcongr
          norm_num

/-- Asymptotic bound for unrestricted distinct-position 3SUM's `threeSumBlockSize`:
`r / s * (Nat.log 2 s + 2) = O(r * (log log r)^(3/2) / √(log r))`. -/
theorem threeSumBlockSize_asymptotics :
    ∃ C : ℝ, 0 < C ∧ ∀ r ≥ 16,
      ((r / threeSumBlockSize r + 1 : ℕ) : ℝ) * ((Nat.log 2 (threeSumBlockSize r) + 2 : ℕ) : ℝ) ≤
        C * ((r : ℝ) * (Real.log (Real.log (r + 4 : ℝ) + 2)) ^ (3 / 2 : ℝ) /
          Real.sqrt (Real.log (r + 4 : ℝ))) := by
  refine ⟨2000, by norm_num, fun r hr => ?_⟩
  set s := threeSumBlockSize r
  obtain ⟨hs1, hbud, hmax⟩ := threeSumBlockSize_spec r
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  obtain ⟨hlog_r4_pos, _, hll_ge1, _⟩ := log_add_four_bounds hr
  set b := Nat.log 2 r
  have hb4 : 4 ≤ b := Nat.le_log_of_pow_le Nat.one_lt_two (by omega : 2 ^ 4 ≤ r)
  have hlog_r4_le_b : Real.log (r + 4 : ℝ) ≤ 2 * (b : ℝ) := by
    have h1 : Real.log (r + 4 : ℝ) ≤ ((b + 2 : ℕ) : ℝ) := by
      simpa only [Nat.add_zero] using real_log_add_four_le_nat_log hr (by decide : 0 ≤ 2)
    cast_linarith
  have hs_le_b1 : s ≤ b + 1 := by
    change 5 * s * (s - 1) * (Nat.log 2 s + 1) ≤ b / 2 at hbud
    rcases (by omega : s = 1 ∨ 2 ≤ s) with hs1' | hs2
    · omega
    · have h1 : 5 * s ≤ 5 * s * (s - 1) * (Nat.log 2 s + 1) :=
        (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
      omega
  have hlogs_le : ((Nat.log 2 (s + 1) + 2 : ℕ) : ℝ) ≤ 6 * Real.log (Real.log (r + 4 : ℝ) + 2) := by
    have hs1_le : s + 1 ≤ Nat.log 2 (r + 2) + 2 := by
      have : b ≤ Nat.log 2 (r + 2) := Nat.log_mono_right (by omega)
      omega
    have h4 := nat_log_two_le_four_ll hr (by omega) hs1_le
    cast_linarith
  have hlog_le_sq : Real.log (r + 4 : ℝ) ≤
      360 * (s : ℝ) ^ 2 * Real.log (Real.log (r + 4 : ℝ) + 2) := by
    change b / 2 < 5 * (s + 1) * s * (Nat.log 2 (s + 1) + 1) at hmax
    have hmax' : b / 2 + 1 ≤ 10 * s * s * (Nat.log 2 (s + 1) + 2) :=
      Nat.succ_le_of_lt (lt_of_lt_of_le hmax (Nat.mul_le_mul (by nlinarith) (by omega)))
    have hb_nat : b ≤ 20 * s ^ 2 * (Nat.log 2 (s + 1) + 2) := by
      have h1 : 2 * (b / 2 + 1) ≤ 20 * s ^ 2 * (Nat.log 2 (s + 1) + 2) := by
        have : 2 * (10 * s * s * (Nat.log 2 (s + 1) + 2)) =
            20 * s ^ 2 * (Nat.log 2 (s + 1) + 2) := by ring
        omega
      omega
    have hb_r : (b : ℝ) ≤ 20 * (s : ℝ) ^ 2 * ((Nat.log 2 (s + 1) + 2 : ℕ) : ℝ) := by
      exact_mod_cast hb_nat
    have : (0 : ℝ) ≤ 20 * (s : ℝ) ^ 2 := by positivity
    nlinarith
  have hsqrt_le : Real.sqrt (Real.log (r + 4 : ℝ)) ≤
      20 * (s : ℝ) * Real.sqrt (Real.log (Real.log (r + 4 : ℝ) + 2)) := by
    have hsq : Real.log (r + 4 : ℝ) ≤
        (20 * (s : ℝ) * Real.sqrt (Real.log (Real.log (r + 4 : ℝ) + 2))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith [sq_nonneg (s : ℝ)]
    simpa only [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 20 * (s : ℝ) *
      Real.sqrt (Real.log (Real.log (r + 4 : ℝ) + 2)))] using Real.sqrt_le_sqrt hsq
  have hinv_s : 1 / (s : ℝ) ≤
      20 * Real.sqrt (Real.log (Real.log (r + 4 : ℝ) + 2)) / Real.sqrt (Real.log (r + 4 : ℝ)) := by
    rw [div_le_div_iff₀ hs_pos (Real.sqrt_pos.mpr hlog_r4_pos)]
    linarith
  have hdiv_le : ((r / s + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) / (s : ℝ) := by
    have hs_le_r : s ≤ r := by
      have h2b_le : 2 ^ b ≤ r := Nat.pow_log_le_self 2 (by omega : r ≠ 0)
      have : b < 2 ^ b := Nat.lt_two_pow_self
      omega
    rw [le_div_iff₀ hs_pos]
    have h1 : (r / s + 1) * s ≤ r + s := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self r s) s
    exact_mod_cast (by omega : (r / s + 1) * s ≤ 2 * r)
  have hlogs_mono : ((Nat.log 2 s + 2 : ℕ) : ℝ) ≤ ((Nat.log 2 (s + 1) + 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (Nat.le_succ s)) 2
  set L := Real.log (Real.log (r + 4 : ℝ) + 2)
  have hL_pow : L * Real.sqrt L = L ^ (3 / 2 : ℝ) := by
    calc L * Real.sqrt L = L ^ (1 : ℝ) * L ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = L ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add (by linarith) 1 (1 / 2)).symm
      _ = L ^ (3 / 2 : ℝ) := by norm_num
  have hL_nonneg : 0 ≤ L := by linarith
  calc ((r / s + 1 : ℕ) : ℝ) * ((Nat.log 2 s + 2 : ℕ) : ℝ)
      ≤ (2 * (r : ℝ) / (s : ℝ)) * (6 * L) := by
        gcongr
        exact hlogs_mono.trans hlogs_le
    _ = 12 * (r : ℝ) * L * (1 / (s : ℝ)) := by ring
    _ ≤ 12 * (r : ℝ) * L * (20 * Real.sqrt L / Real.sqrt (Real.log (r + 4 : ℝ))) := by gcongr
    _ = 240 * ((r : ℝ) * (L * Real.sqrt L) / Real.sqrt (Real.log (r + 4 : ℝ))) := by ring
    _ = 240 * ((r : ℝ) * L ^ (3 / 2 : ℝ) / Real.sqrt (Real.log (r + 4 : ℝ))) := by rw [hL_pow]
    _ ≤ 2000 * ((r : ℝ) * L ^ (3 / 2 : ℝ) / Real.sqrt (Real.log (r + 4 : ℝ))) := by
        gcongr
        norm_num

/-! ## Part 3: Reusable Unsigned-Shifted Word-RAM Building Blocks -/
private def decodeShiftCode {r : ℕ} (src dst mag sgn zero two M : Fin r) : Code .standard r := ram[
  mag ← src / two;
  sgn ← src % two;
  if sgn = zero then [ dst ← M + mag ] else [ dst ← M - mag ] ]

private theorem exec_decodeShiftCode {r w M : ℕ} {src dst mag sgn zero two regM : Fin r}
    (hnd : [src, dst, mag, sgn, zero, two, regM].Nodup)
    (x : Data r) {z : ℤ} (hsrc : x.regs src = Signed.encode z) (hz : z.natAbs ≤ M)
    (hzero : x.regs zero = 0) (htwo : x.regs two = 2) (hM : x.regs regM = M)
    (hfit : Fits w (2 * M)) :
    ∃ y, ExecWithin w (decodeShiftCode src dst mag sgn zero two regM) x y 7 ∧
      y.regs dst = shiftSigned M z ∧ y.mem = x.mem ∧
      ∀ i, i ≠ dst → i ≠ mag → i ≠ sgn → y.regs i = x.regs i := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨h_sd, h_sm, h_ss, h_sz, h_st, h_sM⟩, ⟨h_dm, h_ds, h_dz, h_dt, h_dM⟩,
    ⟨h_ms, h_mz, h_mt, h_mM⟩, ⟨h_sz', h_st', h_sM'⟩, ⟨h_zt, h_zM⟩, ⟨h_tM, _⟩⟩ := hnd
  have hfit_mag : Fits w z.natAbs := hfit.of_le (by omega)
  have hfit_sgn : Fits w (if z < 0 then 1 else 0) := by
    by_cases hM0 : M = 0
    · have hz0 : z = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp (hM0 ▸ hz))
      rw [hz0]
      simp only [lt_self_iff_false, ↓reduceIte]
      exact fits_zero w
    · split_ifs <;> exact hfit.of_le (by omega)
  have h1 : Exec w (.op (.bin .div mag src two)) x (x.set mag z.natAbs) 1 := by
    have hdiv : x.regs src / x.regs two = z.natAbs := by rw [hsrc, htwo, Signed.encode_div_two]
    simpa only [BinOp.eval, hdiv] using
      Exec.bin (w := w) (x := x) (f := .div) (d := mag) (i := src) (j := two)
        (by simp only [BinOp.eval, hdiv, hfit_mag])
  set x₁ := x.set mag z.natAbs
  have h2 : Exec w (.op (.bin .mod sgn src two)) x₁
      (x₁.set sgn (if z < 0 then 1 else 0)) 1 := by
    have hmod : x₁.regs src % x₁.regs two = if z < 0 then 1 else 0 := by
      simp only [x₁, Data.set_regs, Function.update_of_ne h_sm,
        Function.update_of_ne (Ne.symm h_mt), hsrc, htwo, Signed.encode_mod_two]
    simpa only [BinOp.eval, hmod] using
      Exec.bin (w := w) (x := x₁) (f := .mod) (d := sgn) (i := src) (j := two)
        (by simp only [BinOp.eval, hmod, hfit_sgn])
  set x₂ := x₁.set sgn (if z < 0 then 1 else 0)
  have hx₂_sgn : x₂.regs sgn = if z < 0 then 1 else 0 := by simp [x₂]
  have hx₂_zero : x₂.regs zero = 0 := by simp [x₂, x₁, Ne.symm h_sz', Ne.symm h_mz, hzero]
  have hx₂_M : x₂.regs regM = M := by simp [x₂, x₁, Ne.symm h_sM', Ne.symm h_mM, hM]
  have hx₂_mag : x₂.regs mag = z.natAbs := by simp [x₂, x₁, h_ms]
  have hrun : ∃ y, ExecWithin w (decodeShiftCode src dst mag sgn zero two regM) x y 7 ∧
      y.regs dst = shiftSigned M z ∧ y.mem = x.mem := by
    by_cases hneg : z < 0
    · have hc : ¬(Cond.eq sgn zero).Holds x₂ := by
        simp only [Cond.holds_eq, hx₂_sgn, hx₂_zero, hneg, ↓reduceIte]
        omega
      have hfit_sub : Fits w (M - z.natAbs) := hfit.of_le (by omega)
      have h3 : Exec w (.op (.bin .sub dst regM mag)) x₂ (x₂.set dst (M - z.natAbs)) 1 := by
        have hv : x₂.regs regM - x₂.regs mag = M - z.natAbs := by rw [hx₂_M, hx₂_mag]
        simpa only [BinOp.eval, hv] using
          Exec.bin (w := w) (x := x₂) (f := .sub) (d := dst) (i := regM) (j := mag)
            (by simp only [BinOp.eval, hv, hfit_sub])
      refine ⟨x₂.set dst (M - z.natAbs),
        (Exec.seq h1 (Exec.seq h2 (Exec.branch_neg hc h3))).within.mono (by decide), ?_, rfl⟩
      simp [shiftSigned, hneg]
    · have hc : (Cond.eq sgn zero).Holds x₂ := by
        simp only [Cond.holds_eq, hx₂_sgn, hx₂_zero, hneg, ↓reduceIte]
      have hfit_add : Fits w (M + z.natAbs) := hfit.of_le (by omega)
      have h3 : Exec w (.op (.bin .add dst regM mag)) x₂ (x₂.set dst (M + z.natAbs)) 1 := by
        have hv : x₂.regs regM + x₂.regs mag = M + z.natAbs := by rw [hx₂_M, hx₂_mag]
        simpa only [BinOp.eval, hv] using
          Exec.bin (w := w) (x := x₂) (f := .add) (d := dst) (i := regM) (j := mag)
            (by simp only [BinOp.eval, hv, hfit_add])
      refine ⟨x₂.set dst (M + z.natAbs),
        (Exec.seq h1 (Exec.seq h2 (Exec.branch_pos hc h3))).within.mono (by decide), ?_, rfl⟩
      simp [shiftSigned, hneg]
  obtain ⟨y, he, hd, hm⟩ := hrun
  refine ⟨y, he, hd, hm, fun i hi1 hi2 hi3 => he.regs_eq ?_⟩
  simp only [decodeShiftCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq]
  exact ⟨Ne.symm hi2, Ne.symm hi3, Ne.symm hi1, Ne.symm hi1⟩

private def scanMaxMagCode {r : ℕ} (base len idx maxR cur two one : Fin r) : Code .standard r :=
  ram[
  maxR ← #0; idx ← #0; one ← #1; two ← #2;
  while idx < len do [
    cur ← base + idx; cur ← *cur; cur ← cur / two;
    if maxR < cur then [ maxR ← cur ] else [ maxR ← maxR ];
    idx ← idx + one ] ]

private def prefixMax (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (prefixMax f k) (f k)

private theorem le_prefixMax {f : ℕ → ℕ} {i k : ℕ} (hi : i < k) : f i ≤ prefixMax f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold prefixMax
    by_cases hik : i = k
    · subst hik
      exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

private theorem prefixMax_le_iff {f : ℕ → ℕ} {k M : ℕ} :
    prefixMax f k ≤ M ↔ ∀ i < k, f i ≤ M := by
  induction k with
  | zero => simp only [prefixMax, Nat.zero_le, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true]
  | succ k ih =>
    simp only [prefixMax, Nat.max_le, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hik : i = k
      · subst hik
        exact h2
      · exact h1 i (by omega)
    · exact fun h => ⟨fun i hi => h i (by omega), h k (Nat.lt_succ_self k)⟩

private theorem exec_scanMaxMagCode {r w b N : ℕ} {base len idx maxR cur two one : Fin r}
    (hnd : [base, len, idx, maxR, cur, two, one].Nodup)
    (x : Data r) (hbase : x.regs base = b) (hlen : x.regs len = N)
    (hfit_addr : Fits w (b + N + 2))
    (hfit_vals : ∀ i < N, Fits w (x.mem (b + i) / 2)) :
    ∃ y, ExecWithin w (scanMaxMagCode base len idx maxR cur two one) x y (10 * N + 6) ∧
      y.regs maxR = prefixMax (fun i => x.mem (b + i) / 2) N ∧
      y.mem = x.mem ∧
      ∀ i, i ≠ idx → i ≠ maxR → i ≠ cur → i ≠ two → i ≠ one → y.regs i = x.regs i := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨h_bl, h_bi, h_bm, h_bc, h_bt, h_bo⟩, ⟨h_li, h_lm, h_lc, h_lt, h_lo⟩,
    ⟨h_im, h_ic, h_it, h_io⟩, ⟨h_mc, h_mt, h_mo⟩, ⟨h_ct, h_co⟩, ⟨h_to, _⟩⟩ := hnd
  have hfit2 : Fits w 2 := hfit_addr.of_le (by omega)
  have hfit1 : Fits w 1 := hfit_addr.of_le (by omega)
  have hne_tc : two ≠ cur := Ne.symm h_ct
  have hne_oc : one ≠ cur := Ne.symm h_co
  have hne_om : one ≠ maxR := Ne.symm h_mo
  have hne_ot : one ≠ two := Ne.symm h_to
  let f : ℕ → ℕ := fun i => x.mem (b + i) / 2
  let P (k : ℕ) (s : Data r) : Prop :=
    s.regs base = b ∧ s.regs len = N ∧ s.regs one = 1 ∧ s.regs two = 2 ∧
    s.regs maxR = prefixMax f k ∧ s.mem = x.mem
  have hrun : ∃ y, ExecWithin w (scanMaxMagCode base len idx maxR cur two one) x y (10 * N + 6) ∧
      y.regs maxR = prefixMax f N ∧ y.mem = x.mem := by
    refine WP.exists_execWithin (w := w) ?_
    wram_exec (disch := first | assumption | fits | omega) [scanMaxMagCode]
    refine WP.of_spec (ExecWithin.loop_count (B := .standard) (w := w) (index := idx)
      (limit := len) (N := N) (T := 8) P (fun _ hs => hs.2.1) (by
        intro s ⟨hsb, hsl, hso, hst, hsm, hmem⟩ hlt
        set k := s.regs idx with hk_eq
        symm at hk_eq
        have hfit_bi : Fits w (b + k) := hfit_addr.of_le (by omega)
        have hfit_cur : Fits w (f k) := hfit_vals k hlt
        have hfit_k1 : Fits w (k + 1) := hfit_addr.of_le (by omega)
        have hmem_k : s.mem (b + k) = x.mem (b + k) := congrFun hmem (b + k)
        refine WP.exists_execWithin (w := w) ?_
        by_cases hlt_mc : prefixMax f k < f k
        · wram_exec (disch := first | assumption | fits | omega)
            [hsb, hso, hst, hsm, hk_eq, hmem_k, hlt_mc]
          refine ⟨⟨by simp [h_bi, h_bm, h_bc, hsb], by simp [h_li, h_lm, h_lc, hsl],
            by simp [Ne.symm h_io, hne_om, hne_oc, hso],
            by simp [Ne.symm h_it, Ne.symm h_mt, hne_tc, hst], ?_, hmem⟩, by simp⟩
          simp [Ne.symm h_im, prefixMax, Nat.max_eq_right (le_of_lt hlt_mc), f]
        · wram_exec (disch := first | assumption | fits | omega)
            [hsb, hso, hst, hsm, hk_eq, hmem_k, hlt_mc]
          refine ⟨⟨by simp [h_bi, h_bm, h_bc, hsb], by simp [h_li, h_lm, h_lc, hsl],
            by simp [Ne.symm h_io, hne_om, hne_oc, hso],
            by simp [Ne.symm h_it, Ne.symm h_mt, hne_tc, hst], ?_, hmem⟩, by simp⟩
          simp [Ne.symm h_im, prefixMax, Nat.max_eq_left (Nat.le_of_not_lt hlt_mc), f])
      (by simp [h_it, h_io])
      ⟨by simp [h_bt, h_bo, h_bi, h_bm, hbase], by simp [h_lt, h_lo, h_li, h_lm, hlen],
        by simp [hne_ot], by simp, by simp [h_mt, h_mo, Ne.symm h_im, h_it, h_io, prefixMax], rfl⟩)
      fun y ⟨hPy, _⟩ => ⟨by simp [h_it, h_io]; omega, hPy.2.2.2.2.1, hPy.2.2.2.2.2⟩
  obtain ⟨y, he, hm, hmem⟩ := hrun
  refine ⟨y, he, hm, hmem, fun i h1 h2 h3 h4 h5 => he.regs_eq ?_⟩
  simp only [scanMaxMagCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq]
  exact ⟨Ne.symm h2, Ne.symm h1, Ne.symm h5, Ne.symm h4,
    Ne.symm h3, Ne.symm h3, Ne.symm h3, ⟨Ne.symm h2, Ne.symm h2⟩, Ne.symm h1⟩

private def bisectLoop {r : ℕ} (lo hi mid res zero one : Fin r) (probe : Code .standard r) :
    Code .standard r := ram[
  while lo < hi do [
    mid ← hi - lo;
    mid ← mid >>> one;
    mid ← lo + mid;
    ⟪probe⟫;
    if zero < res then [ lo ← mid + one ] else [ hi ← mid ] ] ]

private theorem exec_bisectLoop {r w T_probe L R : ℕ} {lo hi mid res zero one : Fin r}
    (hd : [lo, hi, mid, res, zero, one].Nodup)
    {probe : Code .standard r} {Inv : Data r → Prop} (t : ℕ → Bool)
    (hz : ∀ s, Inv s → s.regs zero = 0) (ho : ∀ s, Inv s → s.regs one = 1)
    (hset_lo : ∀ s v, Inv s → Inv (s.set lo v))
    (hset_hi : ∀ s v, Inv s → Inv (s.set hi v))
    (hset_mid : ∀ s v, Inv s → Inv (s.set mid v))
    (hprobe : ∀ s, Inv s → L ≤ s.regs mid → s.regs mid < R →
      ∃ s', ExecWithin w probe s s' T_probe ∧ Inv s' ∧
        s'.regs lo = s.regs lo ∧ s'.regs hi = s.regs hi ∧ s'.regs mid = s.regs mid ∧
        (0 < s'.regs res ↔ t (s.regs mid) = true))
    (x : Data r) (hx : Inv x) (hL : L ≤ x.regs lo) (hR : x.regs hi ≤ R)
    (hfit_hi : Fits w (x.regs hi)) :
    ∃ y, ExecWithin w (bisectLoop lo hi mid res zero one probe) x y
        ((T_probe + 8) * (Nat.log 2 (x.regs hi - x.regs lo) + 1) + 2) ∧
      Inv y ∧ y.regs lo = Cslib.Algorithms.Lean.lowerBound t (x.regs lo) (x.regs hi) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨h_lh, h_lm, h_lr, h_lz, h_lo⟩, ⟨h_hm, h_hr, h_hz, h_ho⟩,
    ⟨h_mr, h_mz, h_mo⟩, ⟨h_rz, h_ro⟩, ⟨h_zo, _⟩⟩ := hd
  have hne_om : one ≠ mid := Ne.symm h_mo
  have hlog_half : ∀ {d k' : ℕ}, 0 < d → 2 * k' ≤ d →
      Nat.log 2 (2 * k') + 1 ≤ Nat.log 2 (2 * d) := fun {d k'} hd0 hk => by
    rcases Nat.eq_zero_or_pos k' with rfl | hpos
    · simpa only [Nat.mul_zero, Nat.log_zero_right, Nat.zero_add] using
        Nat.le_log_of_pow_le Nat.one_lt_two (by omega : 2 ^ 1 ≤ 2 * d)
    · rw [← Nat.log_mul_base Nat.one_lt_two (by omega)]
      exact Nat.log_mono_right (by omega)
  suffices hmain : ∀ (a b : ℕ) (s : Data r), s.regs lo = a → s.regs hi = b → Inv s →
      L ≤ a → b ≤ R → Fits w b →
      ∃ y, ExecWithin w (bisectLoop lo hi mid res zero one probe) s y
          ((T_probe + 8) * Nat.log 2 (2 * (b - a)) + 2) ∧
        Inv y ∧ y.regs lo = Cslib.Algorithms.Lean.lowerBound t a b by
    obtain ⟨y, hy, hIy, hlo⟩ := hmain (x.regs lo) (x.regs hi) x rfl rfl hx hL hR hfit_hi
    have hlog : Nat.log 2 (2 * (x.regs hi - x.regs lo)) ≤
        Nat.log 2 (x.regs hi - x.regs lo) + 1 := by
      rcases Nat.eq_zero_or_pos (x.regs hi - x.regs lo) with h0 | hpos
      · simp only [h0, Nat.mul_zero, Nat.log_zero_right, Nat.zero_le]
      · rw [Nat.mul_comm 2, Nat.log_mul_base Nat.one_lt_two (by omega)]
    exact ⟨y, hy.mono (by have := Nat.mul_le_mul_left (T_probe + 8) hlog; omega), hIy, hlo⟩
  let body := ram[
    mid ← hi - lo;
    mid ← mid >>> one;
    mid ← lo + mid;
    ⟪probe⟫;
    if zero < res then [ lo ← mid + one ] else [ hi ← mid ] ]
  have hbody {a b : ℕ} (hlt : a < b) (s : Data r) (hsa : s.regs lo = a) (hsb : s.regs hi = b)
      (hs : Inv s) (hLa : L ≤ a) (hbR : b ≤ R) (hfit : Fits w b) :
      ∃ s'', ExecWithin w body s s'' (T_probe + 6) ∧ Inv s'' ∧
        (t ((a + b) / 2) = true → s''.regs lo = (a + b) / 2 + 1 ∧ s''.regs hi = b) ∧
        (t ((a + b) / 2) ≠ true → s''.regs lo = a ∧ s''.regs hi = (a + b) / 2) := by
    have hmid_eq : a + ((b - a) >>> 1) = (a + b) / 2 := by
      rw [Nat.shiftRight_eq_div_pow, pow_one]
      omega
    have hfit_ba : Fits w (b - a) := hfit.of_le (by omega)
    have hfit_shr : Fits w ((b - a) >>> 1) :=
      hfit.of_le (by rw [Nat.shiftRight_eq_div_pow]; omega)
    have hfit_mid : Fits w ((a + b) / 2) := hfit.of_le (by omega)
    have hfit_m1 : Fits w ((a + b) / 2 + 1) := hfit.of_le (by omega)
    have hs1 : s.regs one = 1 := ho s hs
    refine WP.exists_execWithin (w := w) (c := body) ?_
    wram_exec (disch := first | assumption | fits | omega) [body, hsa, hsb, hs1, hmid_eq]
    refine WP.of_spec (hprobe _ (hset_mid _ _ (hset_mid _ _ (hset_mid _ _ hs)))
        (by simp; omega) (by simp; omega))
      fun s' ⟨hIs', hs'lo, hs'hi, hs'mid, hs'res⟩ => ?_
    have hlo' : s'.regs lo = a := by simpa [h_lm, hsa] using hs'lo
    have hhi' : s'.regs hi = b := by simpa [h_hm, hsb] using hs'hi
    have hmid' : s'.regs mid = (a + b) / 2 := by simpa using hs'mid
    have hres' : 0 < s'.regs res ↔ t ((a + b) / 2) = true := by simpa using hs'res
    by_cases htm : t ((a + b) / 2) = true
    · have hpos : 0 < s'.regs res := hres'.mpr htm
      wram_exec (disch := first | assumption | fits | omega)
        [hz s' hIs', ho s' hIs', hmid', hpos]
      exact ⟨hset_lo _ _ hIs',
        fun _ => ⟨by simp, by simp [Ne.symm h_lh, hhi']⟩, fun h => absurd htm h⟩
    · have hnpos : ¬(0 < s'.regs res) := fun h => htm (hres'.mp h)
      wram_exec (disch := first | assumption | fits | omega) [hz s' hIs', hmid', hnpos]
      exact ⟨hset_hi _ _ hIs',
        fun h => absurd h htm, fun _ => ⟨by simp [h_lh, hlo'], by simp⟩⟩
  intro a b
  fun_induction Cslib.Algorithms.Lean.lowerBound t a b with
  | case1 a b hlt htm ihR =>
    intro s hsa hsb hs hLa hbR hfit
    obtain ⟨s'', hs''_ex, hIs'', htrue, _⟩ := hbody hlt s hsa hsb hs hLa hbR hfit
    obtain ⟨hlo'', hhi''⟩ := htrue htm
    obtain ⟨y, hrec, hIy, hylo⟩ := ihR s'' hlo'' hhi'' hIs'' (by omega) hbR hfit
    have hc : (Cond.lt lo hi).Holds s := by simp only [Cond.holds_lt, hsa, hsb]; exact hlt
    have hlog := Nat.mul_le_mul_left (T_probe + 8)
      (hlog_half (d := b - a) (k' := b - ((a + b) / 2 + 1)) (by omega) (by omega))
    exact ⟨y, (ExecWithin.loop_iter hc hs''_ex hrec).mono (by nlinarith), hIy, hylo⟩
  | case2 a b hlt htm ihL =>
    intro s hsa hsb hs hLa hbR hfit
    obtain ⟨s'', hs''_ex, hIs'', _, hfalse⟩ := hbody hlt s hsa hsb hs hLa hbR hfit
    obtain ⟨hlo'', hhi''⟩ := hfalse htm
    obtain ⟨y, hrec, hIy, hylo⟩ := ihL s'' hlo'' hhi'' hIs'' hLa (by omega) (hfit.of_le (by omega))
    have hc : (Cond.lt lo hi).Holds s := by simp only [Cond.holds_lt, hsa, hsb]; exact hlt
    have hlog := Nat.mul_le_mul_left (T_probe + 8)
      (hlog_half (d := b - a) (k' := (a + b) / 2 - a) (by omega) (by omega))
    exact ⟨y, (ExecWithin.loop_iter hc hs''_ex hrec).mono (by nlinarith), hIy, hylo⟩
  | case3 a b hle =>
    intro s hsa hsb hs _ _ _
    have hc : ¬(Cond.lt lo hi).Holds s := by simp only [Cond.holds_lt, hsa, hsb]; exact hle
    exact ⟨s, (ExecWithin.loop_exit hc).mono (by omega), hs, hsa⟩

/-! ### Exposed In-Place Key-Indexed Heapsort (`O(n log n)`, `¬ReadsWidth`, `IsRandFree`) -/
private theorem loop_inv_state_spec {B : Basis} {r w T : ℕ} {σ : Type*}
    (I : σ → Data r → Prop) (μ : σ → ℕ) {cond : Cond r} {body : Code B r}
    (hbody : ∀ s x, I s x → cond.Holds x →
      ∃ s' y, ExecWithin w body x y T ∧ I s' y ∧ μ s' < μ s)
    {s : σ} {x : Data r} (hx : I s x) :
    ∃ y, ExecWithin w (.loop cond body) x y (μ s * (T + 2) + 2) ∧
      (∃ s', I s' y) ∧ ¬cond.Holds y := by
  obtain ⟨s', y, he, hI, hc⟩ := ExecWithin.loop_invariant_state I μ hbody hx
  exact ⟨y, he, ⟨s', hI⟩, hc⟩
private theorem loop_pot_state_spec {B : Basis} {r w : ℕ} {σ : Type*}
    (I : σ → Data r → Prop) (μ : σ → ℕ) {cond : Cond r} {body : Code B r}
    (hbody : ∀ s x, I s x → cond.Holds x →
      ∃ s' y t, ExecWithin w body x y t ∧ I s' y ∧ t + 2 + μ s' ≤ μ s)
    {s : σ} {x : Data r} (hx : I s x) :
    ∃ y, ExecWithin w (.loop cond body) x y (μ s + 2) ∧
      (∃ s', I s' y) ∧ ¬cond.Holds y := by
  obtain ⟨s', y, he, hI, hc⟩ := ExecWithin.loop_potential_state I μ hbody hx
  exact ⟨y, he, ⟨s', hI⟩, hc⟩
private def listSwap (L : List ℕ) (i j : ℕ) : List ℕ :=
  (L.set i (L.getD j 0)).set j (L.getD i 0)
private theorem listSwap_length (L : List ℕ) (i j : ℕ) : (listSwap L i j).length = L.length := by
  simp only [listSwap, List.length_set]
private theorem listSwap_getD {L : List ℕ} {i j k : ℕ} (hi : i < L.length) (hj : j < L.length) :
    (listSwap L i j).getD k 0 =
      if k = j then L.getD i 0 else if k = i then L.getD j 0 else L.getD k 0 := by
  unfold listSwap
  have hlen : ((L.set i (L.getD j 0)).set j (L.getD i 0)).length = L.length := by simp
  by_cases hk : k < L.length
  · have hk' : k < ((L.set i (L.getD j 0)).set j (L.getD i 0)).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    by_cases hkj : k = j
    · subst hkj; simp only [↓reduceIte, List.getElem_set_self]
    · simp only [hkj, ↓reduceIte, List.getElem_set_ne (Ne.symm hkj)]
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte, List.getElem_set_self]
      · simp only [hki, ↓reduceIte, List.getElem_set_ne (Ne.symm hki),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  · have hkj : k ≠ j := by omega
    have hki : k ≠ i := by omega
    have hnone1 : ((L.set i (L.getD j 0)).set j (L.getD i 0))[k]? = none :=
      List.getElem?_eq_none_iff.mpr (by omega)
    have hnone2 : L[k]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    rw [ite_eq_right hkj, ite_eq_right hki, List.getD_eq_getElem?_getD, hnone1,
      List.getD_eq_getElem?_getD, hnone2]
private theorem listSwap_perm {L : List ℕ} {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    (listSwap L i j).Perm L := by
  refine List.perm_iff_count.mpr fun x => ?_
  rw [← card_filter_getElem_eq_count, ← card_filter_getElem_eq_count]
  let fi : Fin L.length := ⟨i, hi⟩
  let fj : Fin L.length := ⟨j, hj⟩
  let e : Fin (listSwap L i j).length ≃ Fin L.length :=
    (finCongr (listSwap_length L i j)).trans (Equiv.swap fi fj)
  have hsw (p : Fin (listSwap L i j).length) :
      (listSwap L i j)[p.val] = L[(e p).val] := by
    have hl : (listSwap L i j)[p.val] = (listSwap L i j).getD p.val 0 := by
      simp [List.getD_eq_getElem?_getD]
    have hr : L[(e p).val] = L.getD (e p).val 0 := by
      simp [List.getD_eq_getElem?_getD]
    rw [hl, hr, listSwap_getD hi hj]
    let p' : Fin L.length := finCongr (listSwap_length L i j) p
    change (if p'.val = j then L.getD i 0 else if p'.val = i then L.getD j 0 else L.getD p'.val 0) =
      L.getD (Equiv.swap fi fj p').val 0
    by_cases h1 : p' = fj
    · rw [h1]
      simp [fj, fi]
    · by_cases h2 : p' = fi
      · rw [h2]
        have hne : i ≠ j := fun h => h1 (h2.trans (Fin.ext h))
        simp [fi, fj, hne]
      · rw [Equiv.swap_apply_of_ne_of_ne h2 h1]
        have hne1 : p'.val ≠ j := fun h => h1 (Fin.ext h)
        have hne2 : p'.val ≠ i := fun h => h2 (Fin.ext h)
        simp [hne1, hne2]
  refine Finset.card_bij (fun p _ => e p)
    (fun p hp => by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hsw] using hp)
    (fun _ _ _ _ h => e.injective h)
    fun q hq => ⟨e.symm q, by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hsw, e.apply_symm_apply] using hq,
      e.apply_symm_apply q⟩
private def IsMaxHeap (key : ℕ → ℕ) (L : List ℕ) (m : ℕ) : Prop :=
  ∀ j, 0 < j → j < m → key (L.getD j 0) ≤ key (L.getD ((j - 1) / 2) 0)
private theorem isMaxHeap_root {key : ℕ → ℕ} {L : List ℕ} {m : ℕ}
    (hh : IsMaxHeap key L m) : ∀ j < m, key (L.getD j 0) ≤ key (L.getD 0 0) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjm; rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact le_rfl
    · exact (hh j hjpos hjm).trans (ih ((j - 1) / 2) (by omega) (by omega))

/-! Register file (`Fin 14`) for exposed in-place key-indexed Heapsort (`heapSortPermCode`). -/
namespace HeapSortReg
private abbrev hLen : Fin 14 := 0
private abbrev hKey : Fin 14 := 1
private abbrev hPerm : Fin 14 := 2
private abbrev hZero : Fin 14 := 3
private abbrev hOne : Fin 14 := 4
private abbrev hTwo : Fin 14 := 5
private abbrev hI : Fin 14 := 6
private abbrev hCur : Fin 14 := 7
private abbrev hPar : Fin 14 := 8
private abbrev hA : Fin 14 := 9
private abbrev hB : Fin 14 := 10
private abbrev hKa : Fin 14 := 11
private abbrev hKb : Fin 14 := 12
private abbrev hTmp : Fin 14 := 13

end HeapSortReg

open HeapSortReg
private def heapSiftUpBody : Code .standard 14 := ram[
  hPar ← hCur - hOne;
  hPar ← hPar / hTwo;
  hTmp ← hPerm + hCur; hA ← *hTmp; hTmp ← hKey + hA; hKa ← *hTmp;
  hTmp ← hPerm + hPar; hB ← *hTmp; hTmp ← hKey + hB; hKb ← *hTmp;
  if hKb < hKa then [
    hTmp ← hPerm + hCur; *hTmp ← hB;
    hTmp ← hPerm + hPar; *hTmp ← hA;
    hCur ← hPar
  ] else [ hCur ← #0 ] ]
private def heapSiftDownSel : Code .standard 14 := ram[
  hB ← hPar + hOne;
  hTmp ← hPerm + hPar; hA ← *hTmp; hTmp ← hKey + hA; hKb ← *hTmp;
  if hB < hI then [
    hTmp ← hPerm + hB; hA ← *hTmp; hTmp ← hKey + hA; hKa ← *hTmp;
    if hKb < hKa then [ hPar ← hB; hKb ← hKa ] else [ hPar ← hPar ]
  ] else [ hPar ← hPar ] ]
private def heapSiftDownTail : Code .standard 14 := ram[
  hTmp ← hPerm + hCur; hA ← *hTmp; hTmp ← hKey + hA; hKa ← *hTmp;
  if hKa < hKb then [
    hTmp ← hPerm + hPar; hB ← *hTmp;
    hTmp ← hPerm + hCur; *hTmp ← hB;
    hTmp ← hPerm + hPar; *hTmp ← hA;
    hCur ← hPar; hTmp ← #1
  ] else [ hTmp ← #0 ] ]
private def heapSiftDownBody : Code .standard 14 := ram[
  hPar ← hCur + hCur;
  hPar ← hPar + hOne;
  if hPar < hI then [ ⟪heapSiftDownSel⟫; ⟪heapSiftDownTail⟫ ] else [ hTmp ← #0 ] ]
private def heapSortPermCode : Code .standard 14 := ram[
  hZero ← #0; hOne ← #1; hTwo ← #2;
  hI ← #0;
  while hI < hLen do [
    hTmp ← hPerm + hI; *hTmp ← hI; hI ← hI + hOne ];
  hI ← #1;
  while hI < hLen do [
    hCur ← hI;
    while hZero < hCur do [ ⟪heapSiftUpBody⟫ ];
    hI ← hI + hOne ];
  hI ← hLen;
  while hOne < hI do [
    hI ← hI - hOne;
    hTmp ← hPerm + hI; hB ← *hTmp;
    hA ← *hPerm;
    *hPerm ← hB;
    *hTmp ← hA;
    hCur ← #0; hTmp ← #1;
    while hZero < hTmp do [ ⟪heapSiftDownBody⟫ ] ] ]
private def SiftUpInv (key : ℕ → ℕ) (L : List ℕ) (m cur : ℕ) : Prop :=
  (∀ j, 0 < j → j < m → j ≠ cur → key (L.getD j 0) ≤ key (L.getD ((j - 1) / 2) 0)) ∧
  (0 < cur → ∀ c, 0 < c → c < m → (c - 1) / 2 = cur →
    key (L.getD c 0) ≤ key (L.getD ((cur - 1) / 2) 0))

private theorem siftUpInv_swap {key : ℕ → ℕ} {L : List ℕ} {m cur : ℕ}
    (hm : m ≤ L.length) (hcur_pos : 0 < cur) (hcur_lt : cur < m)
    (hinv : SiftUpInv key L m cur)
    (hlt : key (L.getD ((cur - 1) / 2) 0) < key (L.getD cur 0)) :
    SiftUpInv key (listSwap L cur ((cur - 1) / 2)) m ((cur - 1) / 2) := by
  set par := (cur - 1) / 2 with hpar_def
  have hcur_ne_par : cur ≠ par := by omega
  have hget (k : ℕ) := listSwap_getD (L := L) (i := cur) (j := par) (k := k) (by omega) (by omega)
  refine ⟨fun j hj0 hjm hjne => ?_, fun hpar0 c hc0 hcm hcpar => ?_⟩
  · rw [hget j, hget ((j - 1) / 2)]
    by_cases hjcur : j = cur
    · rw [hjcur, ← hpar_def]
      simp only [hcur_ne_par, ↓reduceIte]
      exact le_of_lt hlt
    · simp only [hjne, hjcur, ↓reduceIte]
      by_cases hjp_par : (j - 1) / 2 = par
      · simp only [hjp_par, ↓reduceIte]
        have h1 := hinv.1 j hj0 hjm hjcur
        rw [hjp_par] at h1
        exact h1.trans (le_of_lt hlt)
      · by_cases hjp_cur : (j - 1) / 2 = cur
        · simp only [hjp_cur, hcur_ne_par, ↓reduceIte]
          have h2 := hinv.2 hcur_pos j hj0 hjm hjp_cur
          rwa [← hpar_def] at h2
        · simp only [hjp_par, hjp_cur, ↓reduceIte]
          exact hinv.1 j hj0 hjm hjcur
  · rw [hget c, hget ((par - 1) / 2)]
    have hgp_ne_par : (par - 1) / 2 ≠ par := by omega
    have hgp_ne_cur : (par - 1) / 2 ≠ cur := by omega
    have hc_ne_par : c ≠ par := by omega
    simp only [hgp_ne_par, hgp_ne_cur, hc_ne_par, ↓reduceIte]
    by_cases hccur : c = cur
    · simp only [hccur, ↓reduceIte]
      exact hinv.1 par hpar0 (by omega) (by omega)
    · simp only [hccur, ↓reduceIte]
      have h1 := hinv.1 c hc0 hcm hccur
      rw [hcpar] at h1
      exact h1.trans (hinv.1 par hpar0 (by omega) (by omega))

private def SiftDownInv (key : ℕ → ℕ) (L : List ℕ) (m cur : ℕ) : Prop :=
  (∀ j, 0 < j → j < m → (j - 1) / 2 ≠ cur → key (L.getD j 0) ≤ key (L.getD ((j - 1) / 2) 0)) ∧
  (0 < cur → ∀ c, 0 < c → c < m → (c - 1) / 2 = cur →
    key (L.getD c 0) ≤ key (L.getD ((cur - 1) / 2) 0))

private theorem siftDownInv_swap {key : ℕ → ℕ} {L : List ℕ} {m cur best : ℕ}
    (hm : m ≤ L.length) (hcur_lt : cur < m) (hbest_pos : 0 < best) (hbest_lt : best < m)
    (hbest_ch : (best - 1) / 2 = cur)
    (hbest_max : ∀ c, 0 < c → c < m → (c - 1) / 2 = cur → key (L.getD c 0) ≤ key (L.getD best 0))
    (hlt : key (L.getD cur 0) < key (L.getD best 0))
    (hinv : SiftDownInv key L m cur) :
    SiftDownInv key (listSwap L cur best) m best := by
  have hget (k : ℕ) := listSwap_getD (L := L) (i := cur) (j := best) (k := k) (by omega) (by omega)
  have hcur_ne_best : cur ≠ best := by omega
  refine ⟨fun j hj0 hjm hjne => ?_, fun _ c hc0 hcm hcbest => ?_⟩
  · rw [hget j, hget ((j - 1) / 2)]
    by_cases hjbest : j = best
    · subst hjbest
      simp only [hbest_ch, hcur_ne_best, ↓reduceIte]
      exact le_of_lt hlt
    · by_cases hjcur : j = cur
      · have hcur0 : 0 < cur := hjcur ▸ hj0
        rw [hjcur]
        have hgp_ne_best : (cur - 1) / 2 ≠ best := by omega
        have hgp_ne_cur : (cur - 1) / 2 ≠ cur := by omega
        simp only [hcur_ne_best, hgp_ne_best, hgp_ne_cur, ↓reduceIte]
        exact hinv.2 hcur0 best hbest_pos hbest_lt hbest_ch
      · simp only [hjbest, hjcur, ↓reduceIte]
        by_cases hjp_cur : (j - 1) / 2 = cur
        · simp only [hjp_cur, hcur_ne_best, ↓reduceIte]
          exact hbest_max j hj0 hjm hjp_cur
        · simp only [hjne, hjp_cur, ↓reduceIte]
          exact hinv.1 j hj0 hjm hjp_cur
  · rw [hget c, hget ((best - 1) / 2), hbest_ch]
    have hc_ne_best : c ≠ best := by omega
    have hc_ne_cur : c ≠ cur := by omega
    simp only [hc_ne_best, hc_ne_cur, hcur_ne_best, ↓reduceIte]
    have h1 := hinv.1 c hc0 hcm (by omega)
    rwa [hcbest] at h1
private theorem hmem_swap_holds {pb : ℕ} {mem : ℕ → ℕ} {L : List ℕ} {i j : ℕ}
    (hL : Block.HoldsList pb L mem) (hi : i < L.length) (hj : j < L.length) :
    Block.HoldsList pb (listSwap L i j)
      (Function.update (Function.update mem (pb + i) (L.getD j 0)) (pb + j) (L.getD i 0)) := by
  intro q; have hq_len : q.val < L.length := by simpa only [listSwap_length] using q.isLt
  change Function.update (Function.update mem (pb + i) (L.getD j 0)) (pb + j) (L.getD i 0)
      (pb + q.val) = (listSwap L i j)[q.val]
  have hget := listSwap_getD (k := q.val) hi hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem q.isLt, Option.getD_some] at hget
  rw [hget]
  by_cases hqj : q.val = j
  · have h1 : pb + q.val = pb + j := by omega
    rw [h1, Function.update_self]; simp only [hqj, ↓reduceIte]
  · rw [Function.update_of_ne (by omega : pb + q.val ≠ pb + j)]
    by_cases hqi : q.val = i
    · have h1 : pb + q.val = pb + i := by omega
      rw [h1, Function.update_self, ite_eq_right hqj, ite_eq_left hqi]
    · rw [Function.update_of_ne (by omega : pb + q.val ≠ pb + i), hL.get q.val hq_len]
      simp only [hqj, hqi, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hq_len, Option.getD_some]

private theorem perm_range_getD_lt {π : List ℕ} {n : ℕ} (h : π.Perm (List.range n)) :
    π.length = n ∧ ∀ r < n, π.getD r 0 < n := by
  have hlen : π.length = n := by rw [h.length_eq, List.length_range]
  refine ⟨hlen, fun r hr => ?_⟩
  have hm : π[r]'(by omega) ∈ List.range n := h.subset (List.getElem_mem (by omega))
  rw [List.mem_range] at hm
  simpa [List.getD_eq_getElem?_getD, show r < π.length by omega] using hm

private abbrev HeapRegInv (n kb pb : ℕ) (origMem : ℕ → ℕ) (s : Data 14) : Prop :=
  s.regs hLen = n ∧ s.regs hKey = kb ∧ s.regs hPerm = pb ∧
  s.regs hZero = 0 ∧ s.regs hOne = 1 ∧ s.regs hTwo = 2 ∧
  Modifies (Block.mk pb n).footprint origMem s.mem
private theorem holdsList_getD {pb k : ℕ} {L : List ℕ} {mem : ℕ → ℕ}
    (h : Block.HoldsList pb L mem) (hk : k < L.length) : mem (pb + k) = L.getD k 0 := by
  rw [h.get k hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

private theorem modifies_update_of_mem {base len a v : ℕ} {m0 m : ℕ → ℕ}
    (hmod : Modifies (Block.mk base len).footprint m0 m) (ha : base ≤ a ∧ a < base + len) :
    Modifies (Block.mk base len).footprint m0 (Function.update m a v) := by
  rw [Modifies.block_iff]
  intro q hq
  dsimp only at hq
  rw [Function.update_of_ne (by omega)]
  exact Modifies.block_iff.mp hmod q (by dsimp only; omega)

private theorem holdsList_append_singleton_update {base v : ℕ} {L : List ℕ} {m : ℕ → ℕ}
    (h : Block.HoldsList base L m) :
    Block.HoldsList base (L ++ [v]) (Function.update m (base + L.length) v) := by
  intro i
  have hi : i.val < L.length + 1 := by simpa using i.isLt
  change Function.update m (base + L.length) v (base + i.val) = (L ++ [v])[i.val]
  by_cases hlt : i.val < L.length
  · rw [Function.update_of_ne (by omega), h.get i.val hlt, List.getElem_append_left hlt]
  · have heq : i.val = L.length := by omega
    simp only [heq, Function.update_self, List.getElem_append_right (le_refl L.length),
      Nat.sub_self, List.getElem_singleton]

private theorem modifies_swap {pb n i j a b : ℕ} {origMem mem : ℕ → ℕ}
    (hmod : Modifies (Block.mk pb n).footprint origMem mem) (hi : i < n) (hj : j < n) :
    Modifies (Block.mk pb n).footprint origMem
      (Function.update (Function.update mem (pb + i) a) (pb + j) b) :=
  modifies_update_of_mem (modifies_update_of_mem hmod (by omega)) (by omega)

private theorem exec_heapSiftDownSel {w kb pb m' cur : ℕ} {keys L' : List ℕ}
    {origMem : ℕ → ℕ} (v0 : Data 14)
    (hkeys : Block.HoldsList kb keys origMem)
    (hdisj : kb + keys.length ≤ pb ∨ pb + keys.length ≤ kb)
    (hfit : Fits w (max kb pb + 2 * keys.length + 2))
    (hm'_le : m' ≤ keys.length) (hl_lt : cur + cur + 1 < m')
    (hreg : HeapRegInv keys.length kb pb origMem v0)
    (hvi : v0.regs hI = m') (hvcur : v0.regs hCur = cur)
    (hvpar : v0.regs hPar = cur + cur + 1)
    (hhold : Block.HoldsList pb L' v0.mem) (hperm : L'.Perm (List.range keys.length)) :
    let keyFn : ℕ → ℕ := fun idx => keys.getD idx 0
    let left := cur + cur + 1
    let right := left + 1
    let best := if right < m' ∧ keyFn (L'.getD left 0) < keyFn (L'.getD right 0)
      then right else left
    ∃ v₁, ExecWithin w heapSiftDownSel v0 v₁ 16 ∧
      v₁.mem = v0.mem ∧ HeapRegInv keys.length kb pb origMem v₁ ∧
      v₁.regs hI = m' ∧ v₁.regs hCur = cur ∧ v₁.regs hPar = best ∧
      v₁.regs hKb = keyFn (L'.getD best 0) := by
  obtain ⟨hvn, hvkb, hvpb, hv0, hv1, hv2, hmod⟩ := hreg
  set n := keys.length
  let keyFn : ℕ → ℕ := fun idx => keys.getD idx 0
  set left := cur + cur + 1
  set right := left + 1 with hright_def
  obtain ⟨hL'_len, hL'_lt⟩ := perm_range_getD_lt hperm
  have hkeys_r {idx : ℕ} (hidx : idx < n) : v0.mem (kb + idx) = keyFn idx := by
    rw [Modifies.block_iff.mp hmod (kb + idx) (by dsimp only; omega)]
    exact holdsList_getD hkeys hidx
  have hmem_l : v0.mem (pb + left) = L'.getD left 0 := holdsList_getD hhold (by omega)
  have hkl : v0.mem (kb + L'.getD left 0) = keyFn (L'.getD left 0) :=
    hkeys_r (hL'_lt left (by omega))
  have hfit_kl : Fits w (kb + L'.getD left 0) :=
    hfit.of_le (by have := hL'_lt left (by omega); omega)
  by_cases hr_lt : right < m'
  · have hmem_r : v0.mem (pb + right) = L'.getD right 0 := holdsList_getD hhold (by omega)
    have hkr : v0.mem (kb + L'.getD right 0) = keyFn (L'.getD right 0) :=
      hkeys_r (hL'_lt right (by omega))
    have hfit_kr : Fits w (kb + L'.getD right 0) :=
      hfit.of_le (by have := hL'_lt right (by omega); omega)
    by_cases hlr : keyFn (L'.getD left 0) < keyFn (L'.getD right 0)
    · wram_exec (disch := first | assumption | fits | omega)
        [heapSiftDownSel, hvpar, hv1, hvi, hvpb, hvkb, ← hright_def,
          hr_lt, hlr, hmem_l, hmem_r, hkl, hkr]
      exact ⟨rfl, ⟨by wram_simp [hvn], by wram_simp [hvkb], by wram_simp [hvpb],
        by wram_simp [hv0], by wram_simp [hv1], by wram_simp [hv2], hmod⟩,
        by wram_simp [hvi], by wram_simp [hvcur],
        by wram_simp [hr_lt, hlr, right, keyFn], by wram_simp [hr_lt, hlr, right, keyFn]⟩
    · wram_exec (disch := first | assumption | fits | omega)
        [heapSiftDownSel, hvpar, hv1, hvi, hvpb, hvkb, ← hright_def,
          hr_lt, hlr, hmem_l, hmem_r, hkl, hkr]
      exact ⟨rfl, ⟨by wram_simp [hvn], by wram_simp [hvkb], by wram_simp [hvpb],
        by wram_simp [hv0], by wram_simp [hv1], by wram_simp [hv2], hmod⟩,
        by wram_simp [hvi], by wram_simp [hvcur],
        by wram_simp [hr_lt, hlr, right, keyFn], by wram_simp [hr_lt, hlr, right, keyFn]⟩
  · wram_exec (disch := first | assumption | fits | omega)
      [heapSiftDownSel, hvpar, hv1, hvi, hvpb, hvkb, ← hright_def, hr_lt, hmem_l, hkl]
    exact ⟨rfl, ⟨by wram_simp [hvn], by wram_simp [hvkb], by wram_simp [hvpb],
      by wram_simp [hv0], by wram_simp [hv1], by wram_simp [hv2], hmod⟩,
      by wram_simp [hvi], by wram_simp [hvcur],
      by wram_simp [hr_lt, false_and, right, keyFn],
      by wram_simp [hr_lt, false_and, right, keyFn]⟩

private theorem heapRegInv_of_regs_eq {n kb pb : ℕ} {origMem : ℕ → ℕ} {s s' : Data 14}
    (h : HeapRegInv n kb pb origMem s)
    (hreg : ∀ r : Fin 14, r.val < 6 → s'.regs r = s.regs r)
    (hmod : Modifies (Block.mk pb n).footprint origMem s'.mem) :
    HeapRegInv n kb pb origMem s' :=
  ⟨(hreg hLen (by decide)).trans h.1, (hreg hKey (by decide)).trans h.2.1,
   (hreg hPerm (by decide)).trans h.2.2.1, (hreg hZero (by decide)).trans h.2.2.2.1,
   (hreg hOne (by decide)).trans h.2.2.2.2.1, (hreg hTwo (by decide)).trans h.2.2.2.2.2.1, hmod⟩

private theorem heapRegInv_set_ge6 {n kb pb : ℕ} {origMem : ℕ → ℕ} {s : Data 14}
    {r : Fin 14} {v : ℕ} (h : HeapRegInv n kb pb origMem s) (hr : 6 ≤ r.val) :
    HeapRegInv n kb pb origMem (s.set r v) :=
  heapRegInv_of_regs_eq h (fun q hq => by
    have hne : q ≠ r := fun e => by subst e; omega
    simp [hne]) h.2.2.2.2.2.2

private theorem heapRegInv_ne_of_lt6 {r s : Fin 14} (hr : r.val < 6) (hs : 6 ≤ s.val) : r ≠ s :=
  fun e => by subst e; omega

private theorem exec_heapSiftDownTail {w kb pb m' cur best : ℕ} {keys L' : List ℕ}
    {origMem : ℕ → ℕ} (v₁ : Data 14)
    (hkeys : Block.HoldsList kb keys origMem)
    (hdisj : kb + keys.length ≤ pb ∨ pb + keys.length ≤ kb)
    (hfit : Fits w (max kb pb + 2 * keys.length + 2))
    (hm'_le : m' ≤ keys.length) (hcur_lt : cur < m') (hbest_lt : best < m')
    (hreg : HeapRegInv keys.length kb pb origMem v₁)
    (hv1i : v₁.regs hI = m') (hv1cur : v₁.regs hCur = cur) (hv1par : v₁.regs hPar = best)
    (hv1k : v₁.regs hKb = keys.getD (L'.getD best 0) 0)
    (hhold' : Block.HoldsList pb L' v₁.mem) (hperm' : L'.Perm (List.range keys.length)) :
    if keys.getD (L'.getD cur 0) 0 < keys.getD (L'.getD best 0) 0 then
      ∃ y, ExecWithin w heapSiftDownTail v₁ y 15 ∧
        HeapRegInv keys.length kb pb origMem y ∧ y.regs hI = m' ∧ y.regs hCur = best ∧
        y.regs hTmp = 1 ∧ Block.HoldsList pb (listSwap L' cur best) y.mem
    else
      ∃ y, ExecWithin w heapSiftDownTail v₁ y 15 ∧
        HeapRegInv keys.length kb pb origMem y ∧ y.regs hI = m' ∧ y.regs hCur = cur ∧
        y.regs hTmp = 0 ∧ y.mem = v₁.mem := by
  set n := keys.length
  have hmod' := hreg.2.2.2.2.2.2
  obtain ⟨hL'_len, hL'_lt⟩ := perm_range_getD_lt hperm'
  have hmem_c : v₁.mem (pb + cur) = L'.getD cur 0 := holdsList_getD hhold' (by omega)
  have hmem_b : v₁.mem (pb + best) = L'.getD best 0 := holdsList_getD hhold' (by omega)
  have hkc : v₁.mem (kb + L'.getD cur 0) = keys.getD (L'.getD cur 0) 0 := by
    have hlt := hL'_lt cur (by omega)
    rw [Modifies.block_iff.mp hmod' (kb + L'.getD cur 0) (by dsimp only; omega)]
    exact holdsList_getD hkeys hlt
  have hfit_kc : Fits w (kb + L'.getD cur 0) := hfit.of_le (by have := hL'_lt cur (by omega); omega)
  split_ifs with hcb
  · wram_exec (disch := first | assumption | fits | omega)
      [heapSiftDownTail, hreg.2.2.1, hreg.2.1, hv1cur, hv1par, hv1k, hmem_c, hmem_b, hkc, hcb]
    exact ⟨heapRegInv_of_regs_eq hreg (fun r hr => by
        simp only [Data.set_regs, Data.write_regs,
          Function.update_of_ne (heapRegInv_ne_of_lt6 hr (by decide : 6 ≤ hTmp.val)),
          Function.update_of_ne (heapRegInv_ne_of_lt6 hr (by decide : 6 ≤ hCur.val)),
          Function.update_of_ne (heapRegInv_ne_of_lt6 hr (by decide : 6 ≤ hB.val)),
          Function.update_of_ne (heapRegInv_ne_of_lt6 hr (by decide : 6 ≤ hKa.val)),
          Function.update_of_ne (heapRegInv_ne_of_lt6 hr (by decide : 6 ≤ hA.val))])
        (by
          wram_simp [Data.write_mem]
          exact modifies_swap hmod' (by dsimp only [n] at *; omega)
            (by dsimp only [n] at *; omega)),
      by wram_simp [hv1i], by wram_simp, by wram_simp,
      by
        wram_simp [Data.write_mem]
        exact hmem_swap_holds hhold' (by dsimp only [n] at *; omega)
          (by dsimp only [n] at *; omega)⟩
  · wram_exec (disch := first | assumption | fits | omega)
      [heapSiftDownTail, hreg.2.2.1, hreg.2.1, hv1cur, hv1par, hv1k, hmem_c, hkc, hcb]
    exact ⟨heapRegInv_of_regs_eq hreg (fun r hr => by
        simp only [Data.set_regs,
          Function.update_of_ne (heapRegInv_ne_of_lt6 hr (by decide : 6 ≤ hTmp.val)),
          Function.update_of_ne (heapRegInv_ne_of_lt6 hr (by decide : 6 ≤ hKa.val)),
          Function.update_of_ne (heapRegInv_ne_of_lt6 hr (by decide : 6 ≤ hA.val))])
        (by simp only [Data.set_mem]; exact hmod'),
      by wram_simp [hv1i], by wram_simp [hv1cur], by wram_simp, rfl⟩

private theorem exec_heapSiftDownBody {w kb pb m' cur : ℕ} {keys L' Ls : List ℕ}
    {origMem : ℕ → ℕ} (v : Data 14)
    (hkeys : Block.HoldsList kb keys origMem)
    (hdisj : kb + keys.length ≤ pb ∨ pb + keys.length ≤ kb)
    (hfit : Fits w (max kb pb + 2 * keys.length + 2))
    (hm'_le : m' ≤ keys.length) (hcur_lt : cur < m')
    (hreg : HeapRegInv keys.length kb pb origMem v)
    (hvi : v.regs hI = m') (hvcur : v.regs hCur = cur)
    (hhold' : Block.HoldsList pb L' v.mem) (hperm' : L'.Perm (List.range keys.length))
    (hsd : SiftDownInv (fun q => keys.getD q 0) L' m' cur)
    (htail : ∀ j, m' ≤ j → j < keys.length → L'.getD j 0 = Ls.getD j 0) :
    ∃ (L'' : List ℕ) (cur' act' : ℕ) (y : Data 14),
      ExecWithin w heapSiftDownBody v y 36 ∧
      HeapRegInv keys.length kb pb origMem y ∧ y.regs hI = m' ∧
      y.regs hCur = cur' ∧ y.regs hTmp = act' ∧ cur' < m' ∧ act' ≤ 1 ∧
      Block.HoldsList pb L'' y.mem ∧ L''.Perm (List.range keys.length) ∧
      SiftDownInv (fun q => keys.getD q 0) L'' m' cur' ∧
      (act' = 0 → IsMaxHeap (fun q => keys.getD q 0) L'' m') ∧
      (∀ j, m' ≤ j → j < keys.length → L''.getD j 0 = Ls.getD j 0) ∧
      (if act' = 0 then 0 else Nat.log 2 m' + 1 - Nat.log 2 (cur' + 1)) <
        Nat.log 2 m' + 1 - Nat.log 2 (cur + 1) := by
  have ⟨_, _, _, _, hv1, _, _⟩ := hreg
  let keyFn : ℕ → ℕ := fun idx => keys.getD idx 0
  have hL'_len : L'.length = keys.length := hperm'.length_eq.trans List.length_range
  have hlog_pos : 0 < Nat.log 2 m' + 1 - Nat.log 2 (cur + 1) := by
    have := Nat.log_mono_right (b := 2) (by omega : cur + 1 ≤ m')
    omega
  by_cases hl_lt : cur + cur + 1 < m'
  · set left := cur + cur + 1 with hleft_def
    set right := left + 1
    set best := if right < m' ∧ keyFn (L'.getD left 0) < keyFn (L'.getD right 0)
      then right else left
    obtain ⟨hbest_pos, hbest_lt, hbest_ch⟩ : 0 < best ∧ best < m' ∧ (best - 1) / 2 = cur := by
      dsimp only [best]
      split_ifs <;> omega
    have hbest_max : ∀ c, 0 < c → c < m' → (c - 1) / 2 = cur →
        keyFn (L'.getD c 0) ≤ keyFn (L'.getD best 0) := fun c hc0 hcm hc => by
      dsimp only [best]
      rcases (by omega : c = left ∨ c = right) with rfl | rfl
      · split_ifs <;> omega
      · split_ifs with h
        · exact le_rfl
        · exact Nat.le_of_not_lt (not_and.mp h hcm)
    have hlog_dec : Nat.log 2 m' + 1 - Nat.log 2 (best + 1) <
        Nat.log 2 m' + 1 - Nat.log 2 (cur + 1) := by
      have h2 := (Nat.log_mul_base (b := 2) (by decide) (by omega : cur + 1 ≠ 0)).symm
      have h3 := Nat.log_mono_right (b := 2) (by omega : (cur + 1) * 2 ≤ best + 1)
      have h4 := Nat.log_mono_right (b := 2) (by omega : best + 1 ≤ m')
      omega
    set v0 := (v.set hPar (cur + cur)).set hPar left
    obtain ⟨v₁, hsel_ex, hv1m, hv1reg, hv1i, hv1cur, hv1par, hv1k⟩ :=
      exec_heapSiftDownSel v0 hkeys hdisj hfit hm'_le hl_lt
        (heapRegInv_set_ge6 (heapRegInv_set_ge6 hreg (by decide)) (by decide))
        (by wram_simp [v0, hvi]) (by wram_simp [v0, hvcur]) (by wram_simp [v0, hleft_def])
        hhold' hperm'
    have hmk {y : Data 14} (hy_ex : ExecWithin w heapSiftDownTail v₁ y 15) :
        ExecWithin w heapSiftDownBody v y 36 := by
      have h12 : ExecWithin w (ram[ hPar ← hCur + hCur; hPar ← hPar + hOne ]) v v0 2 := by
        wram_exec (disch := first | assumption | fits | omega) [hvcur, hv1, ← hleft_def]
      have hcond : (Cond.lt hPar hI).Holds v0 := by wram_simp [Cond.holds_lt, v0, hvi, hl_lt]
      exact (execWithin_append h12 ((ExecWithin.branch_pos (neg := .op (.const hTmp 0)) hcond
        (hsel_ex.seq hy_ex)).mono (by omega : 16 + 15 + 1 ≤ 34))).mono (by omega)
    have htail_res := exec_heapSiftDownTail v₁ hkeys hdisj hfit hm'_le hcur_lt hbest_lt hv1reg
      hv1i hv1cur hv1par hv1k (hv1m.symm ▸ hhold') hperm'
    by_cases hcb : keyFn (L'.getD cur 0) < keyFn (L'.getD best 0)
    · rw [ite_eq_left (by exact hcb)] at htail_res
      obtain ⟨y, hy_ex, hy_reg, hy_i, hy_cur, hy_tmp, hy_hold⟩ := htail_res
      exact ⟨listSwap L' cur best, best, 1, y, hmk hy_ex, hy_reg, hy_i, hy_cur, hy_tmp, hbest_lt,
        le_rfl, hy_hold, (listSwap_perm (by omega) (by omega)).trans hperm',
        siftDownInv_swap (by omega) hcur_lt hbest_pos hbest_lt hbest_ch hbest_max hcb hsd,
        fun h => by omega, fun j hj1 hj2 => by
          rw [listSwap_getD (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          exact htail j hj1 hj2, by simpa using hlog_dec⟩
    · rw [ite_eq_right (by exact hcb)] at htail_res
      obtain ⟨y, hy_ex, hy_reg, hy_i, hy_cur, hy_tmp, hy_m⟩ := htail_res
      exact ⟨L', cur, 0, y, hmk hy_ex, hy_reg, hy_i, hy_cur, hy_tmp, hcur_lt, Nat.zero_le 1,
        (hy_m.trans hv1m).symm ▸ hhold', hperm', hsd, fun _ j hj0 hjm => by
          by_cases hjc : (j - 1) / 2 = cur
          · exact hjc.symm ▸ (hbest_max j hj0 hjm hjc).trans (Nat.le_of_not_lt hcb)
          · exact hsd.1 j hj0 hjm hjc, htail, by simp [hlog_pos]⟩
  · refine ⟨L', cur, 0, ?_⟩
    wram_exec (disch := first | assumption | fits | omega)
      [heapSiftDownBody, hvcur, hv1, hvi, hl_lt]
    exact ⟨heapRegInv_set_ge6 (heapRegInv_set_ge6 (heapRegInv_set_ge6 hreg (by decide))
        (by decide)) (by decide),
      by wram_simp [hvi], by wram_simp [hvcur], by wram_simp, hcur_lt, Nat.zero_le 1, hhold',
      hperm', hsd, fun _ j hj0 hjm => hsd.1 j hj0 hjm fun h => by
        have hdiv := Nat.div_add_mod (j - 1) 2
        omega, htail, by simp [hlog_pos]⟩

private theorem exec_heapSiftUpBody {w kb pb i cur : ℕ} {keys L' : List ℕ}
    {origMem : ℕ → ℕ} (u : Data 14)
    (hkeys : Block.HoldsList kb keys origMem)
    (hdisj : kb + keys.length ≤ pb ∨ pb + keys.length ≤ kb)
    (hfit : Fits w (max kb pb + 2 * keys.length + 2))
    (hi_lt : i < keys.length) (hcur_pos : 0 < cur) (hcur_le : cur ≤ i)
    (hun : u.regs hLen = keys.length) (hukb : u.regs hKey = kb) (hupb : u.regs hPerm = pb)
    (hu0 : u.regs hZero = 0) (hu1 : u.regs hOne = 1) (hu2 : u.regs hTwo = 2)
    (hui : u.regs hI = i) (hcur_eq : u.regs hCur = cur)
    (hmod' : Modifies (Block.mk pb keys.length).footprint origMem u.mem)
    (hhold' : Block.HoldsList pb L' u.mem) (hperm' : L'.Perm (List.range keys.length))
    (hsu : SiftUpInv (fun idx => keys.getD idx 0) L' (i + 1) cur) :
    ∃ (p' : List ℕ × ℕ) (y : Data 14), ExecWithin w heapSiftUpBody u y 18 ∧
      y.regs hLen = keys.length ∧ y.regs hKey = kb ∧ y.regs hPerm = pb ∧
      y.regs hZero = 0 ∧ y.regs hOne = 1 ∧ y.regs hTwo = 2 ∧ y.regs hI = i ∧
      y.regs hCur = p'.2 ∧ p'.2 ≤ i ∧
      Modifies (Block.mk pb keys.length).footprint origMem y.mem ∧
      Block.HoldsList pb p'.1 y.mem ∧ p'.1.Perm (List.range keys.length) ∧
      SiftUpInv (fun idx => keys.getD idx 0) p'.1 (i + 1) p'.2 ∧
      Nat.log 2 (p'.2 + 1) < Nat.log 2 (cur + 1) := by
  set n := keys.length
  let keyFn : ℕ → ℕ := fun idx => keys.getD idx 0
  obtain ⟨hL'_len, hL'_lt⟩ := perm_range_getD_lt hperm'
  set par := (cur - 1) / 2 with hpar_def
  have hmem_cur : u.mem (pb + cur) = L'.getD cur 0 := holdsList_getD hhold' (by omega)
  have hmem_par : u.mem (pb + par) = L'.getD par 0 := holdsList_getD hhold' (by omega)
  have hkeys_r {idx : ℕ} (hidx : idx < n) : u.mem (kb + idx) = keyFn idx := by
    rw [Modifies.block_iff.mp hmod' (kb + idx) (by dsimp only; omega)]
    exact holdsList_getD hkeys hidx
  have hka : u.mem (kb + L'.getD cur 0) = keyFn (L'.getD cur 0) := hkeys_r (hL'_lt cur (by omega))
  have hkb' : u.mem (kb + L'.getD par 0) = keyFn (L'.getD par 0) := hkeys_r (hL'_lt par (by omega))
  have hfit_c1 : Fits w (cur - 1) := hfit.of_le (by omega)
  have hfit_par : Fits w par := hfit.of_le (by omega)
  have hfit_pc : Fits w (pb + cur) := hfit.of_le (by omega)
  have hfit_pp : Fits w (pb + par) := hfit.of_le (by omega)
  have hfit_ka : Fits w (kb + L'.getD cur 0) := hfit.of_le (by have := hL'_lt cur (by omega); omega)
  have hfit_kb : Fits w (kb + L'.getD par 0) := hfit.of_le (by have := hL'_lt par (by omega); omega)
  have hlog_dec : Nat.log 2 (par + 1) < Nat.log 2 (cur + 1) := by
    have h2 : Nat.log 2 (par + 1) + 1 = Nat.log 2 ((par + 1) * 2) :=
      (Nat.log_mul_base (by decide) (by omega)).symm
    have h3 : Nat.log 2 ((par + 1) * 2) ≤ Nat.log 2 (cur + 1) := Nat.log_mono_right (by omega)
    omega
  by_cases hcmp : keyFn (L'.getD par 0) < keyFn (L'.getD cur 0)
  · refine ⟨(listSwap L' cur par, par), ?_⟩
    wram_exec [heapSiftUpBody, hcur_eq, hu1, hu2, hupb, hukb, ← hpar_def, hmem_cur,
      hmem_par, hka, hkb', hcmp, hfit_c1, hfit_par, hfit_pc, hfit_pp, hfit_ka, hfit_kb]
    exact ⟨by wram_simp [hun], by wram_simp [hukb], by wram_simp [hupb],
      by wram_simp [hu0], by wram_simp [hu1], by wram_simp [hu2], by wram_simp [hui],
      by wram_simp, by dsimp only; omega,
      by wram_simp [Data.write_mem]; exact modifies_swap hmod' (by omega) (by omega),
      by wram_simp [Data.write_mem]; exact hmem_swap_holds hhold' (by omega) (by omega),
      (listSwap_perm (by omega) (by omega)).trans hperm',
      siftUpInv_swap (by omega) hcur_pos (by omega) hsu hcmp, hlog_dec⟩
  · refine ⟨(L', 0), ?_⟩
    wram_exec [heapSiftUpBody, hcur_eq, hu1, hu2, hupb, hukb, ← hpar_def, hmem_cur,
      hmem_par, hka, hkb', hcmp, hfit_c1, hfit_par, hfit_pc, hfit_pp, hfit_ka, hfit_kb]
    have hheap_full : IsMaxHeap keyFn L' (i + 1) := fun j hj0 hjm => by
      by_cases hjc : j = cur
      · subst hjc
        rw [← hpar_def]
        omega
      · exact hsu.1 j hj0 hjm hjc
    have hlog0 : Nat.log 2 (0 + 1) < Nat.log 2 (cur + 1) := by
      simp only [Nat.zero_add, Nat.log_one_right]
      exact Nat.log_pos Nat.one_lt_two (by omega)
    exact ⟨by wram_simp [hun], by wram_simp [hukb], by wram_simp [hupb],
      by wram_simp [hu0], by wram_simp [hu1], by wram_simp [hu2], by wram_simp [hui],
      by wram_simp, Nat.zero_le i, by wram_simp [hmod'], by wram_simp [hhold'], hperm',
      ⟨fun j hj0 hjm _ => hheap_full j hj0 hjm, fun h => by omega⟩, hlog0⟩

private theorem exec_heapBuildLoop {w kb pb : ℕ} {keys : List ℕ} {origMem : ℕ → ℕ} (y₁ : Data 14)
    (hn_pos : 1 ≤ keys.length) (hkeys : Block.HoldsList kb keys origMem)
    (hdisj : kb + keys.length ≤ pb ∨ pb + keys.length ≤ kb)
    (hfit : Fits w (max kb pb + 2 * keys.length + 2))
    (hy1n : y₁.regs hLen = keys.length) (hy1kb : y₁.regs hKey = kb) (hy1pb : y₁.regs hPerm = pb)
    (hy10 : y₁.regs hZero = 0) (hy11 : y₁.regs hOne = 1) (hy12 : y₁.regs hTwo = 2)
    (hy1i : y₁.regs hI = 1)
    (hmod1 : Modifies (Block.mk pb keys.length).footprint origMem y₁.mem)
    (hpre1 : ∀ j < keys.length, y₁.mem (pb + j) = j) :
    let keyFn : ℕ → ℕ := fun idx => keys.getD idx 0
    ∃ y₂ : Data 14, ExecWithin w
        (.loop (.lt hI hLen)
          (ram[ hCur ← hI; while hZero < hCur do [ ⟪heapSiftUpBody⟫ ]; hI ← hI + hOne ]))
        y₁ y₂ ((keys.length - 1) * (20 * (Nat.log 2 keys.length + 1) + 8) + 2) ∧
      y₂.regs hLen = keys.length ∧ y₂.regs hKey = kb ∧ y₂.regs hPerm = pb ∧
      y₂.regs hZero = 0 ∧ y₂.regs hOne = 1 ∧ y₂.regs hTwo = 2 ∧
      Modifies (Block.mk pb keys.length).footprint origMem y₂.mem ∧
      ∃ L : List ℕ, Block.HoldsList pb L y₂.mem ∧ L.Perm (List.range keys.length) ∧
        IsMaxHeap keyFn L keys.length := by
  dsimp only
  set n := keys.length
  let keyFn : ℕ → ℕ := fun idx => keys.getD idx 0
  let P2 (i : ℕ) (s : Data 14) : Prop :=
    HeapRegInv n kb pb origMem s ∧
    ∃ L : List ℕ, Block.HoldsList pb L s.mem ∧ L.Perm (List.range n) ∧ IsMaxHeap keyFn L i
  let T_su : ℕ := 20 * (Nat.log 2 n + 1) + 6
  obtain ⟨y₂, hy₂, hP2, _⟩ := ExecWithin.loop_count (B := .standard) (w := w) (index := hI)
    (limit := hLen) (N := n) (T := T_su)
    (body := ram[ hCur ← hI; while hZero < hCur do [ ⟪heapSiftUpBody⟫ ]; hI ← hI + hOne ]) P2
    (fun _ hs => hs.1.1) (by
      intro s ⟨⟨hsn, hskb, hspb, hs0, hs1, hs2, hmod⟩, L, hL_hold, hL_perm, hL_heap⟩ hlt
      set i := s.regs hI
      let Isu (p : List ℕ × ℕ) (u : Data 14) : Prop :=
        u.regs hLen = n ∧ u.regs hKey = kb ∧ u.regs hPerm = pb ∧
        u.regs hZero = 0 ∧ u.regs hOne = 1 ∧ u.regs hTwo = 2 ∧ u.regs hI = i ∧
        u.regs hCur = p.2 ∧ p.2 ≤ i ∧
        Modifies (Block.mk pb n).footprint origMem u.mem ∧
        Block.HoldsList pb p.1 u.mem ∧ p.1.Perm (List.range n) ∧
        SiftUpInv keyFn p.1 (i + 1) p.2
      refine WP.exists_execWithin ?_
      wram_exec [hsn, hskb, hspb, hs0, hs1, hs2]
      refine WP.of_spec (loop_inv_state_spec (T := 18) Isu (fun p => Nat.log 2 (p.2 + 1)) (by
        rintro ⟨L', cur⟩ u ⟨hun, hukb, hupb, hu0, hu1, hu2, hui, hcur_eq, hcur_le, hmod',
          hhold', hperm', hsu⟩ hc
        dsimp only at hcur_eq hcur_le hhold' hperm' hsu
        have hcur_pos : 0 < cur := by
          simp only [Cond.holds_lt, hu0, hcur_eq] at hc
          omega
        obtain ⟨p', y, hy_ex, hyn, hykb, hypb, hy0, hy1, hy2, hyi, hycur, hp2_le, hymod, hyhold,
          hyperm, hysu, hydec⟩ := exec_heapSiftUpBody u hkeys hdisj hfit hlt hcur_pos hcur_le
          hun hukb hupb hu0 hu1 hu2 hui hcur_eq hmod' hhold' hperm' hsu
        exact ⟨p', y, hy_ex, ⟨hyn, hykb, hypb, hy0, hy1, hy2, hyi, hycur, hp2_le, hymod, hyhold,
          hyperm, hysu⟩, hydec⟩)
        (s := (L, i)) ⟨by wram_simp [hsn], by wram_simp [hskb], by wram_simp [hspb],
          by wram_simp [hs0], by wram_simp [hs1], by wram_simp [hs2], by wram_simp; rfl,
          by wram_simp; rfl, le_rfl, hmod, hL_hold, hL_perm,
          ⟨fun j hj0 hjm hjne => hL_heap j hj0 (by omega), fun _ c hc0 hcm hc => by omega⟩⟩) ?_
      rintro u ⟨⟨⟨L', cur'⟩, hun, hukb, hupb, hu0, hu1, hu2, hui, hcur'_eq, _, hmod', hhold',
        hperm', hsu'⟩, hstop⟩
      have hcur0 : cur' = 0 := by
        simp only [Cond.holds_lt, hu0, hcur'_eq] at hstop
        omega
      have hheap' : IsMaxHeap keyFn L' (i + 1) := fun j hj0 hjm => hsu'.1 j hj0 hjm (by omega)
      have hfit_i1 : Fits w (i + 1) := hfit.of_le (by omega)
      wram_exec [hui, hu1, hfit_i1]
      have hlog_le : Nat.log 2 (i + 1) ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
      refine ⟨?_, ⟨⟨by wram_simp [hun], by wram_simp [hukb], by wram_simp [hupb],
          by wram_simp [hu0], by wram_simp [hu1], by wram_simp [hu2], hmod'⟩,
         L', hhold', hperm', hheap'⟩, by wram_simp [i]⟩
      have := Nat.mul_le_mul_right 20 hlog_le
      dsimp only [T_su]
      omega)
    (by rw [hy1i]; exact hn_pos)
    ⟨⟨hy1n, hy1kb, hy1pb, hy10, hy11, hy12, hmod1⟩,
     List.range n, fun j => by
       have hj : j.val < n := by simpa using j.isLt
       change y₁.mem (pb + j.val) = (List.range n)[j.val]
       rw [List.getElem_range]
       exact hpre1 j.val hj,
     List.Perm.refl _, fun j hj0 hjm => by omega⟩
  obtain ⟨⟨hy2n, hy2kb, hy2pb, hy20, hy21, hy22, hmod2⟩, hL2⟩ := hP2
  rw [hy1i] at hy₂
  exact ⟨y₂, hy₂, hy2n, hy2kb, hy2pb, hy20, hy21, hy22, hmod2, hL2⟩

private theorem listSwap_zero_extract_props {keyFn : ℕ → ℕ} {L : List ℕ} {n m : ℕ}
    (hL_perm : L.Perm (List.range n)) (hm2 : 2 ≤ m) (hmn : m ≤ n)
    (hL_heap : IsMaxHeap keyFn L m)
    (hL_dom : ∀ a < m, ∀ b, m ≤ b → b < n → keyFn (L.getD a 0) ≤ keyFn (L.getD b 0))
    (hL_pw : (L.drop m).Pairwise (fun a b => keyFn a ≤ keyFn b)) :
    let m' := m - 1
    let Ls := listSwap L 0 m'
    Ls.Perm (List.range n) ∧
    (∀ a < m', ∀ b, m' ≤ b → b < n → keyFn (Ls.getD a 0) ≤ keyFn (Ls.getD b 0)) ∧
    (Ls.drop m').Pairwise (fun a b => keyFn a ≤ keyFn b) ∧
    SiftDownInv keyFn Ls m' 0 := by
  set m' := m - 1
  set Ls := listSwap L 0 m'
  have hL_len : L.length = n := hL_perm.length_eq.trans List.length_range
  have hLs_perm : Ls.Perm (List.range n) := (listSwap_perm (by omega) (by omega)).trans hL_perm
  have hLs_len : Ls.length = n := hLs_perm.length_eq.trans List.length_range
  have hg (k : ℕ) := listSwap_getD (L := L) (i := 0) (j := m') (k := k) (by omega) (by omega)
  refine ⟨hLs_perm, fun a ha b hb1 hb2 => ?_, ?_, ?_⟩
  · rw [hg a, hg b, ite_eq_right (by omega : a ≠ m')]
    by_cases hbm' : b = m'
    · subst hbm'
      simp only [↓reduceIte]
      by_cases ha0 : a = 0
      · subst ha0
        exact isMaxHeap_root hL_heap m' (by omega)
      · rw [ite_eq_right ha0]
        exact isMaxHeap_root hL_heap a (by omega)
    · rw [ite_eq_right hbm', ite_eq_right (by omega : b ≠ 0)]
      by_cases ha0 : a = 0
      · subst ha0
        exact hL_dom m' (by omega) b (by omega) hb2
      · rw [ite_eq_right ha0]
        exact hL_dom a (by omega) b (by omega) hb2
  · have hdrop : Ls.drop m' = L.getD 0 0 :: L.drop m := by
      refine List.ext_getElem
        (by rw [List.length_drop, List.length_cons, List.length_drop, hLs_len, hL_len]; omega)
        fun q hq _ => ?_
      simp only [List.getElem_drop]
      cases q with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        have h1 := hg m'
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : m' < Ls.length),
          Option.getD_some] at h1
        simpa [Ls] using h1
      | succ q' =>
        have hmq_Ls : m' + (q' + 1) < Ls.length := by
          simp only [List.length_drop, hLs_len] at hq
          omega
        have h1 := hg (m' + (q' + 1))
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmq_Ls, Option.getD_some,
          ite_eq_right (by omega), ite_eq_right (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : m' + (q' + 1) < L.length), Option.getD_some] at h1
        rw [h1, List.getElem_cons_succ, List.getElem_drop]
        congr 1
        omega
    rw [hdrop, List.pairwise_cons]
    refine ⟨fun z hz => ?_, hL_pw⟩
    obtain ⟨q, hq_lt, rfl⟩ := List.getElem_of_mem hz
    simp only [List.length_drop] at hq_lt
    rw [List.getElem_drop]
    have h1 := hL_dom 0 (by omega) (m + q) (by omega) (by omega)
    simpa [List.getD_eq_getElem?_getD, show m + q < L.length by omega] using h1
  · refine ⟨fun j hj0 hjm hjne => ?_, fun h => by omega⟩
    rw [hg j, hg ((j - 1) / 2), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right hjne]
    exact hL_heap j hj0 (by omega)

private theorem heapExtract_tail_preserve {keyFn : ℕ → ℕ} {L' Ls : List ℕ} {n m' : ℕ}
    (hperm' : L'.Perm (List.range n)) (hLs_perm : Ls.Perm (List.range n)) (hm' : m' ≤ n)
    (htail : ∀ j, m' ≤ j → j < n → L'.getD j 0 = Ls.getD j 0)
    (hLs_dom : ∀ a < m', ∀ b, m' ≤ b → b < n → keyFn (Ls.getD a 0) ≤ keyFn (Ls.getD b 0)) :
    L'.drop m' = Ls.drop m' ∧
    (∀ a < m', ∀ b, m' ≤ b → b < n → keyFn (L'.getD a 0) ≤ keyFn (L'.getD b 0)) := by
  have hL'_len : L'.length = n := hperm'.length_eq.trans List.length_range
  have hLs_len : Ls.length = n := hLs_perm.length_eq.trans List.length_range
  have hdrop_eq : L'.drop m' = Ls.drop m' := by
    refine List.ext_getElem (by simp [hL'_len, hLs_len]) fun q hq _ => ?_
    simp only [List.getElem_drop]
    have hq' : m' + q < n := by
      simp [hL'_len] at hq
      omega
    simpa [List.getD_eq_getElem?_getD, show m' + q < L'.length by omega,
      show m' + q < Ls.length by omega] using htail (m' + q) (by omega) hq'
  refine ⟨hdrop_eq, fun a ha b hb1 hb2 => ?_⟩
  have hpref_perm : (L'.take m').Perm (Ls.take m') := by
    have h1 : (L'.take m' ++ L'.drop m').Perm (Ls.take m' ++ Ls.drop m') := by
      rw [List.take_append_drop, List.take_append_drop]
      exact hperm'.trans hLs_perm.symm
    rw [hdrop_eq] at h1
    exact (List.perm_append_right_iff _).mp h1
  have hmem_pref : L'[a]'(by omega) ∈ Ls.take m' :=
    hpref_perm.subset (by
      have : L'[a]'(by omega) = (L'.take m')[a]'(by simp [hL'_len]; omega) := by simp
      rw [this]
      exact List.getElem_mem _)
  obtain ⟨a₀, ha₀_lt, ha₀_eq⟩ := List.getElem_of_mem hmem_pref
  simp only [List.length_take, hLs_len] at ha₀_lt
  rw [List.getElem_take] at ha₀_eq
  rw [htail b hb1 hb2, show L'.getD a 0 = Ls.getD a₀ 0 by
    simp [List.getD_eq_getElem?_getD, show a < L'.length by omega,
      show a₀ < Ls.length by omega, ha₀_eq]]
  exact hLs_dom a₀ (by omega) b hb1 hb2

private theorem exec_heapExtractLoop {w kb pb : ℕ} {keys L2 : List ℕ} {origMem : ℕ → ℕ}
    (y₂ : Data 14) (hn_pos : 1 ≤ keys.length) (hkeys : Block.HoldsList kb keys origMem)
    (hdisj : kb + keys.length ≤ pb ∨ pb + keys.length ≤ kb)
    (hfit : Fits w (max kb pb + 2 * keys.length + 2))
    (hy2n : y₂.regs hLen = keys.length) (hy2kb : y₂.regs hKey = kb) (hy2pb : y₂.regs hPerm = pb)
    (hy20 : y₂.regs hZero = 0) (hy21 : y₂.regs hOne = 1) (hy22 : y₂.regs hTwo = 2)
    (hy2i : y₂.regs hI = keys.length)
    (hmod2 : Modifies (Block.mk pb keys.length).footprint origMem y₂.mem)
    (hL2_hold : Block.HoldsList pb L2 y₂.mem) (hL2_perm : L2.Perm (List.range keys.length))
    (hL2_heap : IsMaxHeap (fun idx => keys.getD idx 0) L2 keys.length) :
    ∃ y₃ : Data 14, ExecWithin w
        (.loop (.lt hOne hI) (ram[
          hI ← hI - hOne;
          hTmp ← hPerm + hI; hB ← *hTmp;
          hA ← *hPerm; *hPerm ← hB; *hTmp ← hA;
          hCur ← #0; hTmp ← #1;
          while hZero < hTmp do [ ⟪heapSiftDownBody⟫ ] ]))
        y₂ y₃ ((keys.length - 1) * (38 * (Nat.log 2 keys.length + 1) + 18) + 2) ∧
      ∃ perm : List ℕ,
        Modifies (Block.mk pb keys.length).footprint origMem y₃.mem ∧
        Block.HoldsList pb perm y₃.mem ∧
        perm.Perm (List.range keys.length) ∧
        perm.Pairwise (fun a b => keys.getD a 0 ≤ keys.getD b 0) ∧
        y₃.regs hLen = keys.length ∧ y₃.regs hKey = kb ∧ y₃.regs hPerm = pb := by
  set n := keys.length
  let keyFn : ℕ → ℕ := fun idx => keys.getD idx 0
  let P3 (m : ℕ) (s : Data 14) : Prop :=
    HeapRegInv n kb pb origMem s ∧
    ∃ L : List ℕ, Block.HoldsList pb L s.mem ∧ L.Perm (List.range n) ∧ IsMaxHeap keyFn L m ∧
      (∀ a < m, ∀ b, m ≤ b → b < n → keyFn (L.getD a 0) ≤ keyFn (L.getD b 0)) ∧
      (L.drop m).Pairwise (fun a b => keyFn a ≤ keyFn b)
  obtain ⟨y₃, hy₃, ⟨m_end, ⟨⟨hy3n, hy3kb, hy3pb, _, hy31, _, hmod3⟩, L3, hL3_hold, hL3_perm, _,
    hL3_dom, hL3_pw⟩, hy3i, hm1, hmn⟩, hstop3⟩ := loop_inv_state_spec (B := .standard) (w := w)
    (cond := .lt hOne hI)
    (body := ram[
      hI ← hI - hOne; hTmp ← hPerm + hI; hB ← *hTmp; hA ← *hPerm; *hPerm ← hB; *hTmp ← hA;
      hCur ← #0; hTmp ← #1; while hZero < hTmp do [ ⟪heapSiftDownBody⟫ ] ])
    (T := 38 * (Nat.log 2 n + 1) + 16) (σ := ℕ)
    (fun m u => P3 m u ∧ u.regs hI = m ∧ 1 ≤ m ∧ m ≤ n) (fun m => m - 1) (by
      intro m u ⟨⟨hureg, L, hL_hold, hL_perm, hL_heap, hL_dom, hL_pw⟩, hui, hm1, hmn⟩ hc
      have ⟨_, _, hupb, _, hu1, _, hmod⟩ := hureg
      have hm2 : 2 ≤ m := by
        simp only [Cond.holds_lt, hu1, hui] at hc
        omega
      set m' := m - 1 with hm'_def
      have hL_len : L.length = n := hL_perm.length_eq.trans List.length_range
      have hmem_0 : u.mem pb = L.getD 0 0 := Nat.add_zero pb ▸ holdsList_getD hL_hold (by omega)
      have hmem_m' : u.mem (pb + m') = L.getD m' 0 := holdsList_getD hL_hold (by omega)
      set Ls := listSwap L 0 m'
      obtain ⟨hLs_perm, hLs_dom, hLs_pw, hLs_sd⟩ :=
        listSwap_zero_extract_props hL_perm hm2 hmn hL_heap hL_dom hL_pw
      refine ⟨m', WP.exists_execWithin ?_⟩
      wram_exec (disch := first | assumption | fits | omega)
        [hui, hu1, hupb, ← hm'_def, hmem_0, hmem_m']
      let Isd (p : List ℕ × ℕ × ℕ) (v : Data 14) : Prop :=
        HeapRegInv n kb pb origMem v ∧ v.regs hI = m' ∧ v.regs hCur = p.2.1 ∧ v.regs hTmp = p.2.2 ∧
        p.2.1 < m' ∧ p.2.2 ≤ 1 ∧ Block.HoldsList pb p.1 v.mem ∧ p.1.Perm (List.range n) ∧
        SiftDownInv keyFn p.1 m' p.2.1 ∧ (p.2.2 = 0 → IsMaxHeap keyFn p.1 m') ∧
        (∀ j, m' ≤ j → j < n → p.1.getD j 0 = Ls.getD j 0)
      refine WP.of_spec (loop_inv_state_spec (T := 36) Isd
        (fun p => if p.2.2 = 0 then 0 else Nat.log 2 m' + 1 - Nat.log 2 (p.2.1 + 1)) (by
          rintro ⟨L', cur, act⟩ v ⟨hreg', hvi, hvcur, hvtmp,
            hcur_lt, hact_le, hhold', hperm', hsd, _, htail⟩ hcv
          dsimp only at hvcur hvtmp hcur_lt hact_le hhold' hperm' hsd htail
          have hact1 : act = 1 := by
            simp only [Cond.holds_lt, hreg'.2.2.2.1, hvtmp] at hcv
            omega
          obtain ⟨L'', cur', act', y, hy_ex, hyreg, hyi, hycur, hytmp,
            hcur'_lt, hact'1, hyhold, hyperm, hysd, hyh0, hytail, hydec⟩ :=
            exec_heapSiftDownBody v hkeys hdisj hfit (by omega) hcur_lt hreg'
              hvi hvcur hhold' hperm' hsd htail
          exact ⟨(L'', cur', act'), y, hy_ex, ⟨hyreg, hyi, hycur, hytmp,
            hcur'_lt, hact'1, hyhold, hyperm, hysd, hyh0, hytail⟩,
            by simpa [hact1] using hydec⟩)
        (s := (Ls, 0, 1)) ⟨heapRegInv_of_regs_eq hureg (fun r hr => by
            simp only [Data.set_regs, Data.write_regs,
              Function.update_of_ne (heapRegInv_ne_of_lt6 hr (by decide : 6 ≤ hTmp.val)),
              Function.update_of_ne (heapRegInv_ne_of_lt6 hr (by decide : 6 ≤ hCur.val)),
              Function.update_of_ne (heapRegInv_ne_of_lt6 hr (by decide : 6 ≤ hA.val)),
              Function.update_of_ne (heapRegInv_ne_of_lt6 hr (by decide : 6 ≤ hB.val)),
              Function.update_of_ne (heapRegInv_ne_of_lt6 hr (by decide : 6 ≤ hI.val))])
            (by wram_simp [Data.write_mem]
                simpa only [Nat.add_zero] using modifies_swap hmod (by omega : 0 < n) (by omega)),
          by wram_simp, by wram_simp, by wram_simp, by dsimp only; omega, le_rfl,
          by wram_simp [Data.write_mem, hmem_m']
             simpa only [Nat.add_zero] using hmem_swap_holds hL_hold (i := 0) (j := m')
               (by omega) (by omega),
          hLs_perm, hLs_sd, fun h => by dsimp only at h; omega, fun _ _ _ => rfl⟩) ?_
      rintro v ⟨⟨⟨L', cur', act'⟩, hreg', hvi, _, hvtmp, _, _,
        hhold', hperm', _, hheap_of_0, htail⟩, hstop⟩
      have hact0 : act' = 0 := by simp only [Cond.holds_lt, hreg'.2.2.2.1, hvtmp] at hstop; omega
      obtain ⟨hdrop_eq, hdom'⟩ :=
        heapExtract_tail_preserve hperm' hLs_perm (by omega) htail hLs_dom
      have hmul := Nat.mul_le_mul_right 38 (Nat.log_mono_right (b := 2) (by omega : m' ≤ n))
      refine ⟨?_, ⟨⟨hreg', L', hhold', hperm', hheap_of_0 hact0, hdom', hdrop_eq ▸ hLs_pw⟩,
        hvi, by omega, by omega⟩, by omega⟩
      simp only [Nat.one_ne_zero, ↓reduceIte, Nat.zero_add, Nat.log_one_right, Nat.sub_zero]
      omega)
    (s := n) ⟨⟨⟨hy2n, hy2kb, hy2pb, hy20, hy21, hy22, hmod2⟩,
      L2, hL2_hold, hL2_perm, hL2_heap, fun _ _ _ hb1 hb2 => by omega,
      by rw [List.drop_eq_nil_of_le (by rw [hL2_perm.length_eq, List.length_range])]; exact .nil⟩,
      hy2i, hn_pos, le_rfl⟩
  have hm_eq1 : m_end = 1 := by simp only [Cond.holds_lt, hy31, hy3i] at hstop3; omega
  subst hm_eq1
  have hL3_len : L3.length = n := hL3_perm.length_eq.trans List.length_range
  refine ⟨y₃, hy₃, L3, hmod3, hL3_hold, hL3_perm, ?_, hy3n, hy3kb, hy3pb⟩
  match hL3 : L3 with
  | [] => simp at hL3_len; omega
  | a :: tl =>
    rw [List.pairwise_cons]
    refine ⟨fun z hz => ?_, by simpa [keyFn] using hL3_pw⟩
    obtain ⟨q, hq_lt, rfl⟩ := List.getElem_of_mem hz
    simpa [keyFn, List.getD_eq_getElem?_getD, hq_lt] using
      hL3_dom 0 (by omega) (q + 1) (by omega) (by simp at hL3_len; omega)

private theorem exec_heapSortPermCode {w kb pb : ℕ} (keys : List ℕ) (x : Data 14)
    (hn : x.regs hLen = keys.length) (hkb : x.regs hKey = kb) (hpb : x.regs hPerm = pb)
    (hkeys : Block.HoldsList kb keys x.mem)
    (hdisj : kb + keys.length ≤ pb ∨ pb + keys.length ≤ kb)
    (hfit : Fits w (max kb pb + 2 * keys.length + 2)) :
    ∃ y : Data 14, ExecWithin w heapSortPermCode x y
        (90 * keys.length * (Nat.log 2 keys.length + 1) + 24) ∧
      ∃ perm : List ℕ,
        Modifies (Block.mk pb keys.length).footprint x.mem y.mem ∧
        Block.HoldsList pb perm y.mem ∧
        perm.Perm (List.range keys.length) ∧
        perm.Pairwise (fun a b => keys.getD a 0 ≤ keys.getD b 0) ∧
        y.regs hLen = keys.length ∧ y.regs hKey = kb ∧ y.regs hPerm = pb := by
  set n := keys.length
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  have hfit2 : Fits w 2 := hfit.of_le (by omega)
  let P1 (k : ℕ) (s : Data 14) : Prop :=
    HeapRegInv n kb pb x.mem s ∧ ∀ j < k, s.mem (pb + j) = j
  refine WP.exists_execWithin ?_
  unfold heapSortPermCode
  wram_exec [hfit1, hfit2]
  refine WP.of_spec (ExecWithin.loop_count (index := hI) (limit := hLen) (N := n) (T := 3) P1
    (fun _ hs => hs.1.1) (by
      intro s ⟨⟨hsn, hskb, hspb, hs0, hs1, hs2, hmod⟩, hpre⟩ hlt
      have hfit_a : Fits w (pb + s.regs hI) := hfit.of_le (by omega)
      have hfit_i1 : Fits w (s.regs hI + 1) := hfit.of_le (by omega)
      wram_exec [hsn, hskb, hspb, hs0, hs1, hs2, hfit_a, hfit_i1]
      refine ⟨⟨⟨by wram_simp [hsn], by wram_simp [hskb], by wram_simp [hspb],
        by wram_simp [hs0], by wram_simp [hs1], by wram_simp [hs2], ?_⟩, ?_⟩, by wram_simp⟩
      · wram_simp [Data.write_mem]
        rw [Modifies.block_iff]
        intro a ha
        dsimp only at ha
        rw [Function.update_of_ne (by omega)]
        exact Modifies.block_iff.mp hmod a (by dsimp only; omega)
      · intro j hj
        wram_simp [Data.write_mem]
        by_cases hjeq : j = s.regs hI
        · subst hjeq
          exact Function.update_self _ _ _
        · rw [Function.update_of_ne (by omega)]
          exact hpre j (by omega))
    (by wram_simp; exact Nat.zero_le n)
    ⟨⟨by wram_simp [hn], by wram_simp [hkb], by wram_simp [hpb],
      by wram_simp, by wram_simp, by wram_simp, Modifies.refl _ _⟩,
        fun _ hj => by wram_simp at hj⟩) ?_
  rintro y₁ ⟨⟨⟨hy1n, hy1kb, hy1pb, hy10, hy11, hy12, hmod1⟩, hpre1⟩, _⟩
  wram_exec [hfit1]
  by_cases hn0 : n = 0
  · refine WP.of_spec (⟨y₁.set hI 1, ExecWithin.loop_exit (by
        simp only [Cond.holds_lt, Data.set_regs, Function.update_self,
          Function.update_of_ne (by decide : hLen ≠ hI), hy1n, hn0]
        omega), rfl⟩ :
        ∃ z, ExecWithin w (.loop (.lt hI hLen)
          (ram[ hCur ← hI; while hZero < hCur do [ ⟪heapSiftUpBody⟫ ]; hI ← hI + hOne ]))
          (y₁.set hI 1) z 2 ∧ z = y₁.set hI 1) ?_
    rintro y₂ rfl
    wram_exec [hy1n, hn0]
    refine WP.of_spec (⟨(y₁.set hI 1).set hI 0, ExecWithin.loop_exit (by
        simp only [Cond.holds_lt, Data.set_regs, Function.update_self,
          Function.update_of_ne (by decide : hOne ≠ hI), hy11]
        omega), rfl⟩ :
        ∃ z, ExecWithin w (.loop (.lt hOne hI) (ram[
          hI ← hI - hOne; hTmp ← hPerm + hI; hB ← *hTmp;
          hA ← *hPerm; *hPerm ← hB; *hTmp ← hA;
          hCur ← #0; hTmp ← #1; while hZero < hTmp do [ ⟪heapSiftDownBody⟫ ] ]))
          ((y₁.set hI 1).set hI 0) z 2 ∧ z = (y₁.set hI 1).set hI 0) ?_
    rintro y₃ rfl
    refine ⟨by wram_simp [hn0], [], hmod1,
      fun j => Fin.elim0 (by simpa only [List.length_nil] using j),
      by simp only [hn0, List.range_zero, List.Perm.refl], .nil,
      by wram_simp [hn0, hy1n], by wram_simp [hy1kb], by wram_simp [hy1pb]⟩
  · have hn_pos : 1 ≤ n := by omega
    refine WP.of_spec (exec_heapBuildLoop (y₁.set hI 1) hn_pos hkeys hdisj hfit
      (by wram_simp [hy1n]; rfl) (by wram_simp [hy1kb]) (by wram_simp [hy1pb])
      (by wram_simp [hy10]) (by wram_simp [hy11]) (by wram_simp [hy12]) (by wram_simp)
      hmod1 hpre1) ?_
    rintro y₂ ⟨hy2n, hy2kb, hy2pb, hy20, hy21, hy22, hmod2, L2, hL2_hold, hL2_perm, hL2_heap⟩
    wram_exec [hy2n]
    refine WP.of_spec (exec_heapExtractLoop (y₂.set hI keys.length) hn_pos hkeys hdisj hfit
      (by wram_simp [hy2n]) (by wram_simp [hy2kb]) (by wram_simp [hy2pb])
      (by wram_simp [hy20]) (by wram_simp [hy21]) (by wram_simp [hy22]) (by wram_simp)
      hmod2 hL2_hold hL2_perm hL2_heap) ?_
    rintro y₃ ⟨perm, hmod3, hhold3, hperm3, hpw3, hy3n, hy3kb, hy3pb⟩
    refine ⟨?_, perm, hmod3, hhold3, hperm3, hpw3, hy3n, hy3kb, hy3pb⟩
    wram_simp
    have h1 : (n - 1) * (20 * (Nat.log 2 n + 1) + 8) ≤ n * (20 * (Nat.log 2 n + 1) + 8) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (n - 1) * (38 * (Nat.log 2 n + 1) + 18) ≤ n * (38 * (Nat.log 2 n + 1) + 18) :=
      Nat.mul_le_mul_right _ (by omega)
    have hlog1 : 1 ≤ Nat.log 2 n + 1 := by omega
    dsimp only [n] at h1 h2 hlog1 ⊢
    nlinarith

/-! ## Part 4: `[Chan2008]` Dominance Zero-Weight Triangle on the Word RAM -/

/-! Register file (`Fin 44`) for the `[Chan2008]` dominance Zero-Weight Triangle engine.
Registers `26..43` form an 18-register scratch bank completely disjoint from outer loop state
`0..25`, so `NatLog.program.rename` and `heapSortPermCode.rename` preserve all outer
registers automatically. -/
namespace ChanDomReg
private abbrev zT : Fin 44 := 0
private abbrev zBaseAB : Fin 44 := 1
private abbrev zBaseBC : Fin 44 := 2
private abbrev zBaseAC : Fin 44 := 3
private abbrev zM : Fin 44 := 4
private abbrev zWork : Fin 44 := 5
private abbrev zAns : Fin 44 := 6
private abbrev zZero : Fin 44 := 7
private abbrev zOne : Fin 44 := 8
private abbrev zTwo : Fin 44 := 9
private abbrev zTwoM : Fin 44 := 10
private abbrev zThreeM : Fin 44 := 11
private abbrev zD : Fin 44 := 12
private abbrev zB0 : Fin 44 := 13
private abbrev zDs : Fin 44 := 14
private abbrev zFact : Fin 44 := 15
private abbrev zPIdx : Fin 44 := 16
private abbrev zMCoord : Fin 44 := 17
private abbrev zSp : Fin 44 := 18
private abbrev zCoord : Fin 44 := 19
private abbrev zL : Fin 44 := 20
private abbrev zR : Fin 44 := 21
private abbrev zMid : Fin 44 := 22
private abbrev zI : Fin 44 := 23
private abbrev zJ : Fin 44 := 24
private abbrev zK : Fin 44 := 25
private abbrev hsMap (i : Fin 14) : Fin 44 := ⟨i.val + 26, by omega⟩
private abbrev logMap (i : Fin 4) : Fin 44 := ⟨i.val + 26, by omega⟩
private abbrev zS0 : Fin 44 := 26
private abbrev zS1 : Fin 44 := 27
private abbrev zS2 : Fin 44 := 28
private abbrev zS3 : Fin 44 := 29
private abbrev zS4 : Fin 44 := 30
private abbrev zS5 : Fin 44 := 31
private abbrev zS6 : Fin 44 := 32
private abbrev zS7 : Fin 44 := 33
private abbrev zS8 : Fin 44 := 34
private abbrev zS9 : Fin 44 := 35
private abbrev zS10 : Fin 44 := 36
private abbrev zS11 : Fin 44 := 37
private abbrev zS14 : Fin 44 := 40
private abbrev zS15 : Fin 44 := 41
private abbrev zS16 : Fin 44 := 42
private abbrev zS17 : Fin 44 := 43

end ChanDomReg

open ChanDomReg
private theorem ne_of_lt_26_le {r s : Fin 44} (hr : r.val < 26) (hs : 26 ≤ s.val) : r ≠ s :=
  fun e => by subst e; omega
private theorem hsMap_injective : Function.Injective hsMap := by
  intro a b h; simp only [hsMap, Fin.mk.injEq] at h; exact Fin.ext (by omega)
private theorem logMap_injective : Function.Injective logMap := by
  intro a b h; simp only [logMap, Fin.mk.injEq] at h; exact Fin.ext (by omega)
private def computeChanSlabSizeCode : Code .standard 44 := ram[
  zS0 ← zT + zTwo;
  ⟪NatLog.program.rename logMap⟫;
  zD ← zS1;
  zS0 ← zS1 + zTwo;
  ⟪NatLog.program.rename logMap⟫;
  zS2 ← #3;
  zS2 ← zS2 * zS1;
  zD ← zD / zS2;
  if zD < zOne then [ zD ← #1 ] else [ zD ← zD ] ]
private theorem exec_computeChanSlabSizeCode {w t : ℕ} (x : Data 44)
    (ht : x.regs zT = t) (ho : x.regs zOne = 1) (htwo : x.regs zTwo = 2)
    (hfit : Fits w (3 * (t + 2) + 4)) :
    ∃ y, ExecWithin w computeChanSlabSizeCode x y (8 * Nat.log 2 (t + 2) + 30) ∧
      y.regs zD = chanSlabSize t ∧ y.mem = x.mem ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zD → y.regs i = x.regs i := by
  set b := Nat.log 2 (t + 2)
  set ll := Nat.log 2 (b + 2)
  have hb_le : b ≤ t + 2 := Nat.log_le_self 2 (t + 2)
  have hll_le : ll ≤ b + 2 := Nat.log_le_self 2 (b + 2)
  have hll_le_b : ll ≤ b := by
    rcases (by omega : b = 0 ∨ b = 1 ∨ 2 ≤ b) with hb0 | hb1 | hb2
    · have h1 : 1 ≤ b := Nat.le_log_of_pow_le Nat.one_lt_two (by omega : 2 ^ 1 ≤ t + 2)
      omega
    · simp only [ll, hb1]
      decide
    · have h1 : b + 2 < 2 ^ (b + 1) := by
        have hlt : b < 2 ^ b := Nat.lt_two_pow_self
        have hpos : 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ b)
        rw [pow_succ]
        omega
      exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr h1)
  have hlog_ne (r : Fin 44) (hr : r.val < 26) : ∀ j : Fin 4, logMap j ≠ r := fun j heq => by
    have : (logMap j).val = r.val := congrArg Fin.val heq
    dsimp only [logMap] at this
    omega
  have hfit2 : Fits w 2 := hfit.of_le (by omega)
  have hfit_div : Fits w (b / (3 * ll)) := hfit.of_le ((Nat.div_le_self _ _).trans (by omega))
  have hrun : ∃ y, ExecWithin w computeChanSlabSizeCode x y (8 * b + 30) ∧
      y.regs zD = chanSlabSize t ∧ y.mem = x.mem := by
    refine WP.exists_execWithin ?_
    unfold computeChanSlabSizeCode
    wram_exec (disch := first | assumption | fits | omega) [ht, htwo]
    refine WP.of_spec (ExecWithin.rename_post logMap_injective
      (NatLog.exec ((x.set zS0 (t + 2)).comap logMap) hfit2
        (by simp [Data.comap, logMap, NatLog.arg, hfit.of_le (by omega : t + 2 ≤ _)])
        (by simp [Data.comap, logMap, NatLog.arg, b, hfit.of_le (by omega : b + 1 ≤ _)]))) ?_
    rintro y₁ ⟨⟨hy1_res, hy1_mem, _, _⟩, hy1_frame⟩
    have hy1_b : y₁.regs zS1 = b := by
      simpa [Data.comap, logMap, NatLog.result, NatLog.arg, b] using hy1_res
    have hy1_two : y₁.regs zTwo = 2 := by
      have hf := hy1_frame zTwo (hlog_ne zTwo (by decide))
      wram_simp [htwo] at hf
      exact hf
    have hy1_one : y₁.regs zOne = 1 := by
      have hf := hy1_frame zOne (hlog_ne zOne (by decide))
      wram_simp [ho] at hf
      exact hf
    wram_exec (disch := first | assumption | fits | omega) [hy1_b, hy1_two]
    refine WP.of_spec (ExecWithin.rename_post logMap_injective
      (NatLog.exec (((y₁.set zD b).set zS0 (b + 2)).comap logMap) hfit2
        (by simp [Data.comap, logMap, NatLog.arg, hfit.of_le (by omega : b + 2 ≤ _)])
        (by simp [Data.comap, logMap, NatLog.arg, ll, hfit.of_le (by omega : ll + 1 ≤ _)]))) ?_
    rintro y₂ ⟨⟨hy2_res, hy2_mem, _, _⟩, hy2_frame⟩
    have hy2_ll : y₂.regs zS1 = ll := by
      simpa [Data.comap, logMap, NatLog.result, NatLog.arg, ll] using hy2_res
    have hy2_D : y₂.regs zD = b := by
      have hf := hy2_frame zD (hlog_ne zD (by decide))
      wram_simp at hf
      exact hf
    have hy2_one : y₂.regs zOne = 1 := by
      have hf := hy2_frame zOne (hlog_ne zOne (by decide))
      wram_simp [hy1_one] at hf
      exact hf
    have hy2_m : y₂.mem = x.mem := hy2_mem.trans hy1_mem
    have harg1 : ((x.set zS0 (t + 2)).comap logMap).regs NatLog.arg = t + 2 := by
      simp [Data.comap, logMap, NatLog.arg]
    have harg2 : (((y₁.set zD b).set zS0 (b + 2)).comap logMap).regs NatLog.arg = b + 2 := by
      simp [Data.comap, logMap, NatLog.arg]
    wram_exec (disch := first | assumption | fits | omega) [hy2_ll, hy2_D, hy2_one, hfit_div]
    · refine ⟨by rw [harg1, harg2]; omega, ?_, by wram_simp [hy2_m]⟩
      wram_simp [chanSlabSize]
      change 1 = max 1 (b / (3 * ll))
      exact (Nat.max_eq_left (by omega)).symm
    · refine ⟨by rw [harg1, harg2]; omega, ?_, by wram_simp [hy2_m]⟩
      wram_simp [chanSlabSize]
      change b / (3 * ll) = max 1 (b / (3 * ll))
      exact (Nat.max_eq_right (by omega)).symm
  obtain ⟨y, he, hyD, hymem⟩ := hrun
  refine ⟨y, he, hyD, hymem, fun i hi hne => he.regs_eq ?_⟩
  have hpres_log : (NatLog.program.rename logMap).Preserves i :=
    Code.preserves_rename_of_forall_ne NatLog.program logMap i (hlog_ne i hi)
  simp only [computeChanSlabSizeCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    hpres_log, true_and, Fin.ext_iff, zS0, zS1, zS2, zD]
  have hne' : i.val ≠ 12 := fun h => hne (Fin.ext h)
  omega

/-! ### Shared Range-Fill and Fisher–Yates Decoding Subroutines in WordRAM -/
private def fillRangeLoop (rBase rLim rIdx rOne rTmp : Fin 44) : Code .standard 44 := ram[
  rIdx ← #0;
  while rIdx < rLim do [
    rTmp ← rBase + rIdx;
    *rTmp ← rIdx;
    rIdx ← rIdx + rOne ] ]

private theorem exec_fillRangeLoop {w base N : ℕ} {rBase rLim rIdx rOne rTmp : Fin 44}
    (hdisj : rIdx ≠ rBase ∧ rIdx ≠ rLim ∧ rIdx ≠ rOne ∧ rIdx ≠ rTmp ∧
      rTmp ≠ rBase ∧ rTmp ≠ rLim ∧ rTmp ≠ rOne)
    (x : Data 44) (hB : x.regs rBase = base) (hL : x.regs rLim = N) (hO : x.regs rOne = 1)
    (hfit : Fits w (base + N + 1)) :
    ∃ y, ExecWithin w (fillRangeLoop rBase rLim rIdx rOne rTmp) x y (5 * N + 3) ∧
      Modifies (Block.mk base N).footprint x.mem y.mem ∧
      Block.HoldsList base (List.range N) y.mem ∧
      ∀ i : Fin 44, i ≠ rIdx → i ≠ rTmp → y.regs i = x.regs i := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hdisj
  let P (k : ℕ) (s : Data 44) : Prop :=
    s.regs rBase = base ∧ s.regs rLim = N ∧ s.regs rOne = 1 ∧
    Modifies (Block.mk base N).footprint x.mem s.mem ∧
    Block.HoldsList base (List.range k) s.mem
  have hrun : ∃ y, ExecWithin w (fillRangeLoop rBase rLim rIdx rOne rTmp) x y (5 * N + 3) ∧
      P N y := by
    refine WP.exists_execWithin ?_
    unfold fillRangeLoop
    wram_exec
    refine WP.of_spec (ExecWithin.loop_count (index := rIdx) (limit := rLim) (N := N) (T := 3) P
      (fun _ hs => hs.2.1) (by
        intro s ⟨hsB, hsL, hsO, hmod, hhold⟩ hlt
        set k := s.regs rIdx
        have hfit_a : Fits w (base + k) := hfit.of_le (by omega)
        have hfit_k1 : Fits w (k + 1) := hfit.of_le (by omega)
        have he1 : Exec (B := .standard) w (.op (.bin .add rTmp rBase rIdx)) s
            (s.set rTmp (base + k)) 1 := by
          simpa [hsB, BinOp.eval, k] using Exec.bin (w := w) (x := s) (f := .add)
            (d := rTmp) (i := rBase) (j := rIdx) (by simpa [hsB, BinOp.eval, k] using hfit_a)
        have he2 : Exec (B := .standard) w (.op (.store rTmp rIdx)) (s.set rTmp (base + k))
            ((s.set rTmp (base + k)).write (base + k) k) 1 :=
          Exec.op (by simp [Op.eval, h4, k])
        have he3 : Exec (B := .standard) w (.op (.bin .add rIdx rIdx rOne))
            ((s.set rTmp (base + k)).write (base + k) k)
            (((s.set rTmp (base + k)).write (base + k) k).set rIdx (k + 1)) 1 := by
          simpa [h4, h7.symm, hsO, BinOp.eval, k] using
            Exec.bin (w := w) (x := (s.set rTmp (base + k)).write (base + k) k)
              (f := .add) (d := rIdx) (i := rIdx) (j := rOne)
              (by simpa [h4, h7.symm, hsO, BinOp.eval, k] using hfit_k1)
        refine ⟨_, (he1.seq (he2.seq he3)).within,
          ⟨by simp [Data.set_regs, Data.write_regs, h1.symm, h5.symm, hsB],
           by simp [Data.set_regs, Data.write_regs, h2.symm, h6.symm, hsL],
           by simp [Data.set_regs, Data.write_regs, h3.symm, h7.symm, hsO],
           by simpa [Data.write_mem] using modifies_update_of_mem hmod (by omega),
           by
             rw [List.range_succ]
             simpa [Data.write_mem, List.length_range] using
               holdsList_append_singleton_update (v := k) hhold⟩,
          by simp [Data.set_regs, Data.write_regs]⟩)
      (by simp)
      ⟨by simp [Data.set_regs, h1.symm, hB], by simp [Data.set_regs, h2.symm, hL],
       by simp [Data.set_regs, h3.symm, hO], Modifies.refl _ _,
       fun q => by have := q.isLt; simp at this⟩) ?_
    rintro y ⟨hPy, _⟩
    exact ⟨by simp [Data.set_regs]; omega, hPy⟩
  obtain ⟨y, he, _, _, _, hmod, hhold⟩ := hrun
  refine ⟨y, he, hmod, hhold, fun i hi1 hi2 => he.regs_eq ?_⟩
  simp only [fillRangeLoop, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    reduceCtorEq, not_false_eq_true, true_and]
  exact ⟨hi1.symm, hi2.symm, hi1.symm⟩

private def fyDecodeCode : Code .standard 44 := ram[
  zS0 ← zWork + zD;
  ⟪fillRangeLoop zS0 zDs zI zOne zS1⟫;
  zS1 ← zPIdx;
  zI ← #0;
  while zI < zDs do [
    zS2 ← zDs - zI;
    zS3 ← zS1 % zS2;
    zS1 ← zS1 / zS2;
    zS4 ← zS0 + zS3;
    zS5 ← *zS4;
    zS6 ← zWork + zI;
    *zS6 ← zS5;
    zS2 ← zS2 - zOne;
    zS6 ← zS0 + zS2;
    zS5 ← *zS6;
    *zS4 ← zS5;
    zI ← zI + zOne ] ]
private def fyIterState : ℕ → ℕ → List ℕ → ℕ → List ℕ × List ℕ × ℕ
  | 0, _, pool, rem => ([], pool, rem)
  | k + 1, ds, pool, rem =>
    let len := ds - k
    let (pref, pool', rem') := fyIterState k ds pool rem
    let q := rem' % len
    let step := fyStep pool' q
    (pref ++ [step.1], step.2, rem' / len)
private theorem fyIterState_append (k ds : ℕ) (pool : List ℕ) (rem : ℕ) (hds : k ≤ ds)
    (hlen : pool.length = ds) :
    let st := fyIterState k ds pool rem
    st.1.length = k ∧ st.2.1.length = ds - k ∧
      st.1 ++ fyDecodeLoop (ds - k) st.2.1 st.2.2 = fyDecodeLoop ds pool rem := by
  induction k with
  | zero =>
    simp only [fyIterState, Nat.sub_zero, List.length_nil, List.nil_append, hlen, and_self]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    dsimp only [fyIterState]
    set st := fyIterState k ds pool rem
    have hsub : ds - k = (ds - (k + 1)) + 1 := by omega
    have hq_lt : st.2.2 % (ds - k) < st.2.1.length := by
      rw [h2]
      exact Nat.mod_lt _ (by omega)
    obtain ⟨_, hstep_len⟩ := fyStep_perm hq_lt
    refine ⟨by simp [h1], by rw [hstep_len, h2]; omega, ?_⟩
    rw [List.append_assoc, List.singleton_append]
    have hloop : fyDecodeLoop (ds - k) st.2.1 st.2.2 =
        (fyStep st.2.1 (st.2.2 % (ds - k))).1 ::
          fyDecodeLoop (ds - (k + 1)) (fyStep st.2.1 (st.2.2 % (ds - k))).2
            (st.2.2 / (ds - k)) := by
      conv_lhs => rw [hsub, fyDecodeLoop]
      simp only [← hsub]
    rw [← hloop, h3]
private theorem exec_fyDecodeCode {w work d ds idx : ℕ} (x : Data 44)
    (hwork : x.regs zWork = work) (hd : x.regs zD = d) (hds : x.regs zDs = ds)
    (hidx : x.regs zPIdx = idx) (ho : x.regs zOne = 1) (hds_le : ds ≤ d)
    (hfit : Fits w (work + 2 * d + 2)) (hfit_idx : Fits w idx) :
    ∃ y, ExecWithin w fyDecodeCode x y (20 * ds + 10) ∧
      Modifies (Block.mk work (2 * d)).footprint x.mem y.mem ∧
      Block.HoldsList work (fyDecode ds idx) y.mem ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zI → y.regs i = x.regs i := by
  let poolBase := work + d
  let P2 (k : ℕ) (s : Data 44) : Prop :=
    let st := fyIterState k ds (List.range ds) idx
    s.regs zWork = work ∧ s.regs zDs = ds ∧ s.regs zOne = 1 ∧
    s.regs zS0 = poolBase ∧ s.regs zS1 = st.2.2 ∧
    Modifies (Block.mk work (2 * d)).footprint x.mem s.mem ∧
    Block.HoldsList work st.1 s.mem ∧ Block.HoldsList poolBase st.2.1 s.mem
  have hrun : ∃ y, ExecWithin w fyDecodeCode x y (20 * ds + 10) ∧ P2 ds y := by
    refine WP.exists_execWithin ?_
    unfold fyDecodeCode
    wram_exec (disch := first | assumption | fits | omega) [hwork, hd]
    refine WP.of_spec (exec_fillRangeLoop (base := poolBase) (N := ds) (by decide) _
      (by wram_simp [poolBase]) (by wram_simp [hds]) (by wram_simp [ho])
      (hfit.of_le (by dsimp only [poolBase]; omega))) ?_
    rintro y₁ ⟨hmod1, hpool1, hy1_r⟩
    have hmod1' : Modifies (Block.mk work (2 * d)).footprint x.mem y₁.mem := fun a ha => by
      simp only [Block.mem_footprint, Block.Owns] at ha
      exact Modifies.block_iff.mp hmod1 a (by dsimp only [poolBase]; omega)
    wram_exec [hy1_r zPIdx (by decide) (by decide), hidx]
    refine WP.of_spec (ExecWithin.loop_count (index := zI) (limit := zDs) (N := ds) (T := 13) P2
      (fun _ hs => hs.2.1) (by
        intro s ⟨hsw, hsds, hso, hss0, hss1, hmod, hpref, hpool⟩ hlt
        set k := s.regs zI
        set st := fyIterState k ds (List.range ds) idx
        set len := ds - k
        obtain ⟨hst1_len, hst2_len, _⟩ := fyIterState_append k ds (List.range ds) idx
          (by omega) List.length_range
        have hrem_le : ∀ j, (fyIterState j ds (List.range ds) idx).2.2 ≤ idx := fun j =>
          Nat.rec le_rfl (fun _ ih => (Nat.div_le_self _ _).trans ih) j
        have hq_lt : st.2.2 % len < len := Nat.mod_lt _ (by omega)
        have hfit_div : Fits w (st.2.2 / len) :=
          hfit_idx.of_le ((Nat.div_le_self _ _).trans (hrem_le k))
        have hv_mem : s.mem (poolBase + st.2.2 % len) = st.2.1.getD (st.2.2 % len) 0 :=
          holdsList_getD hpool (by dsimp only [st, len] at *; omega)
        have hlast_mem : s.mem (poolBase + (len - 1)) = st.2.1.getD (len - 1) 0 :=
          holdsList_getD hpool (by dsimp only [st, len] at *; omega)
        wram_exec (disch := first | assumption | fits | (dsimp only [poolBase, len] at *; omega))
          [hsw, hsds, hso, hss0, hss1, hfit_div, hv_mem]
        refine ⟨⟨by wram_simp [hsw], by wram_simp [hsds], by wram_simp [hso],
          by wram_simp [hss0], by wram_simp; dsimp only [fyIterState, k, st, len], ?_, ?_, ?_⟩,
          by wram_simp [k]⟩
        · wram_simp [Data.write_mem]
          exact modifies_update_of_mem (modifies_update_of_mem hmod (by omega))
            (by dsimp only [poolBase, len, k] at *; omega)
        · have h1 := holdsList_append_singleton_update (v := (fyStep st.2.1 (st.2.2 % len)).1) hpref
          intro j
          have hj_lt : j.val < st.1.length + 1 := by simpa [fyIterState, st] using j.isLt
          dsimp only [Block.read]
          wram_simp [Data.write_mem]
          rw [Function.update_of_ne (by dsimp only [poolBase, st, len, k] at *; omega :
            work + j.val ≠ poolBase + st.2.2 % len), show s.mem (poolBase + st.2.2 % len) = _ from
              hv_mem, Fin.getElem_fin]
          simpa only [fyIterState, fyStep, st, len, k, hst1_len] using
            h1.get j.val (by simpa using hj_lt)
        · intro j
          have hj_lt : j.val < len - 1 := by
            simpa [fyIterState, fyStep, hst2_len, st, len] using j.isLt
          dsimp only [Block.read]
          wram_simp [Data.write_mem]
          rw [Fin.getElem_fin]
          simp only [fyIterState, fyStep, st, hst2_len, List.getElem_take, List.getElem_set]
          by_cases hjq : j.val = st.2.2 % len
          · rw [show poolBase + j.val = poolBase + st.2.2 % len by omega,
              Function.update_self, hlast_mem, ite_eq_left hjq.symm]
          · rw [Function.update_of_ne (by omega : poolBase + j.val ≠ poolBase + st.2.2 % len),
              Function.update_of_ne (by dsimp only [poolBase, len, k] at *; omega :
                poolBase + j.val ≠ work + k), ite_eq_right (Ne.symm hjq)]
            exact hpool.get j.val (by dsimp only [st, len] at *; omega))
      (by wram_simp; omega)
      ⟨by wram_simp [hy1_r zWork (by decide) (by decide), hwork],
       by wram_simp [hy1_r zDs (by decide) (by decide), hds],
       by wram_simp [hy1_r zOne (by decide) (by decide), ho],
       by wram_simp [hy1_r zS0 (by decide) (by decide), poolBase],
       by wram_simp [fyIterState], hmod1', fun j => Fin.elim0 j,
       by simpa [fyIterState] using hpool1⟩) ?_
    rintro y ⟨hPy, _⟩
    exact ⟨by wram_simp; omega, hPy⟩
  obtain ⟨y, he, _, _, _, _, _, hmod, hhold, _⟩ := hrun
  have heq_fy : (fyIterState ds ds (List.range ds) idx).1 = fyDecode ds idx := by
    simpa only [fyDecode, Nat.sub_self, fyDecodeLoop, List.append_nil] using
      (fyIterState_append ds ds (List.range ds) idx le_rfl List.length_range).2.2
  refine ⟨y, he, hmod, heq_fy ▸ hhold, fun i hi hne => he.regs_eq ?_⟩
  simp only [fyDecodeCode, fillRangeLoop, Code.Preserves, Op.bin, Op.dest, ne_eq,
    Option.some.injEq, reduceCtorEq, not_false_eq_true, true_and, Fin.ext_iff,
    zS0, zS1, zS2, zS3, zS4, zS5, zS6, zI]
  have hne' : i.val ≠ 23 := fun h => hne (Fin.ext h)
  omega

private theorem fin_mul_add_lt {t : ℕ} (a b : Fin t) : a.val * t + b.val < t * t := by
  have ha : a.val + 1 ≤ t := a.isLt
  have hb : b.val < t := b.isLt
  nlinarith

/-! ### Base-Case Binary Search Subroutine (`O(log d_s)` per `(a, c)` pair) -/
private def baseCaseEvalSumCode : Code .standard 44 := ram[
  zS8 ← zWork + zS7;
  zS8 ← *zS8;
  zS8 ← zB0 + zS8;
  zS9 ← zS2 * zT;
  zS9 ← zS9 + zS8;
  zS9 ← zBaseAB + zS9;
  zS9 ← *zS9;
  ⟪decodeShiftCode zS9 zS10 zS11 zS0 zZero zTwo zM⟫;
  zS9 ← zS8 * zT;
  zS9 ← zS9 + zS3;
  zS9 ← zBaseBC + zS9;
  zS9 ← *zS9;
  ⟪decodeShiftCode zS9 zS8 zS11 zS0 zZero zTwo zM⟫;
  zS8 ← zS10 + zS8 ]
private def baseCaseProbeCode : Code .standard 44 := ram[
  ⟪baseCaseEvalSumCode⟫;
  if zS8 < zS4 then [ zS0 ← #1 ] else [ zS0 ← #0 ] ]
private def baseCaseCheckCode : Code .standard 44 := ram[
  if zS5 < zDs then [
    zS7 ← zS5;
    ⟪baseCaseEvalSumCode⟫;
    if zS8 = zS4 then [ zAns ← #1 ] else [ zAns ← zAns ]
  ] else [ zAns ← zAns ] ]
private def baseCaseBSearchCode : Code .standard 44 := ram[
  zS9 ← zS2 * zT;
  zS9 ← zS9 + zS3;
  zS9 ← zBaseAC + zS9;
  zS9 ← *zS9;
  ⟪decodeShiftCode zS9 zS8 zS11 zS0 zZero zTwo zM⟫;
  zS4 ← zThreeM - zS8;
  zS5 ← #0;
  zS6 ← zDs;
  ⟪bisectLoop zS5 zS6 zS7 zS0 zZero zOne baseCaseProbeCode⟫;
  ⟪baseCaseCheckCode⟫ ]
private theorem lowerBound_lt_eq_iff {N target : ℕ} {f : ℕ → ℕ}
    (hf : ∀ i j, i ≤ j → j < N → f i ≤ f j) :
    let p := Cslib.Algorithms.Lean.lowerBound (fun r => decide (f r < target)) 0 N
    (p < N ∧ f p = target) ↔ ∃ r < N, f r = target := by
  dsimp only
  set p := Cslib.Algorithms.Lean.lowerBound (fun r => decide (f r < target)) 0 N
  obtain ⟨_, hp_le, hlt_p, hge_p⟩ := Cslib.Algorithms.Lean.lowerBound_spec
    (fun r => decide (f r < target)) (lo := 0) (hi := N) (by
      intro m m' _ hmm' hm' ht; simp only [decide_eq_true_eq] at ht ⊢
      have := hf m m' hmm' hm'; omega)
  constructor
  · rintro ⟨hpN, hfp⟩; exact ⟨p, hpN, hfp⟩
  · rintro ⟨r, hrN, hfr⟩
    have hpr : p ≤ r := by
      by_contra hlt
      have h1 := hlt_p r (Nat.zero_le r) (by omega); simp only [decide_eq_true_eq] at h1; omega
    have hpN : p < N := lt_of_le_of_lt hpr hrN
    have hge : ¬(f p < target) := by
      have h1 := hge_p p le_rfl hpN; simp only [decide_eq_false_iff_not] at h1; exact h1
    have hle : f p ≤ f r := hf p r hpr hrN; exact ⟨hpN, by omega⟩
private structure MatrixMem (I : ZeroTriangleInstance) (bAB bBC bAC M : ℕ) (mem : ℕ →
  ℕ) : Prop where
  /-- `wAB` stored row-major at `bAB`. -/
  ab : ∀ a b : Fin I.t, mem (bAB + (a.val * I.t + b.val)) = Signed.encode (I.wAB a b)
  /-- `wBC` stored row-major at `bBC`. -/
  bc : ∀ b c : Fin I.t, mem (bBC + (b.val * I.t + c.val)) = Signed.encode (I.wBC b c)
  /-- `wAC` stored row-major at `bAC`. -/
  ac : ∀ a c : Fin I.t, mem (bAC + (a.val * I.t + c.val)) = Signed.encode (I.wAC a c)
  /-- Every matrix entry has magnitude at most `M`. -/
  bound : ∀ a b : Fin I.t,
    (I.wAB a b).natAbs ≤ M ∧ (I.wBC a b).natAbs ≤ M ∧ (I.wAC a b).natAbs ≤ M

private theorem regs_after_decodeShift_baseCase {u y : Data 44}
    (hpres : ∀ i, i ≠ zS10 → i ≠ zS11 → i ≠ zS0 → y.regs i = u.regs i) :
    y.regs zS8 = u.regs zS8 ∧ y.regs zT = u.regs zT ∧ y.regs zS3 = u.regs zS3 ∧
    y.regs zBaseBC = u.regs zBaseBC ∧ y.regs zZero = u.regs zZero ∧
    y.regs zTwo = u.regs zTwo ∧ y.regs zM = u.regs zM :=
  ⟨hpres zS8 (by decide) (by decide) (by decide), hpres zT (by decide) (by decide) (by decide),
   hpres zS3 (by decide) (by decide) (by decide),
   hpres zBaseBC (by decide) (by decide) (by decide),
   hpres zZero (by decide) (by decide) (by decide),
   hpres zTwo (by decide) (by decide) (by decide),
   hpres zM (by decide) (by decide) (by decide)⟩
private theorem exec_baseCaseEvalSumCode {w bAB bBC bAC M work b0 ds : ℕ}
    {I : ZeroTriangleInstance} {π : List ℕ} {a c : Fin I.t}
    (x : Data 44) (hmat : MatrixMem I bAB bBC bAC M x.mem)
    (hπ_hold : Block.HoldsList work π x.mem) (hπ_perm : π.Perm (List.range ds))
    (hb0_ds : b0 + ds ≤ I.t)
    (hT : x.regs zT = I.t) (hAB : x.regs zBaseAB = bAB) (hBC : x.regs zBaseBC = bBC)
    (hM : x.regs zM = M) (hwork : x.regs zWork = work) (hB0 : x.regs zB0 = b0)
    (hzero : x.regs zZero = 0) (htwo : x.regs zTwo = 2)
    (ha : x.regs zS2 = a.val) (hc : x.regs zS3 = c.val)
    (hmid : x.regs zS7 < ds)
    (hfit_val : Fits w (4 * M + 2))
    (hfit_addr : Fits w (max (max bAB bBC) work + I.t * I.t + ds + 2)) :
    let bk : Fin I.t := ⟨b0 + π.getD (x.regs zS7) 0, by
      have := (perm_range_getD_lt hπ_perm).2 (x.regs zS7) hmid
      omega⟩
    ∃ y, ExecWithin w baseCaseEvalSumCode x y 29 ∧
      y.mem = x.mem ∧
      y.regs zS8 = shiftSigned M (I.wAB a bk) + shiftSigned M (I.wBC bk c) ∧
      ∀ i : Fin 44,
        i.val < 26 ∨ i = zS2 ∨ i = zS3 ∨ i = zS4 ∨ i = zS5 ∨ i = zS6 ∨ i = zS7 →
        y.regs i = x.regs i := by
  obtain ⟨hπ_len, hπ_lt⟩ := perm_range_getD_lt hπ_perm
  have hk_lt : π.getD (x.regs zS7) 0 < ds := hπ_lt _ hmid
  let bk : Fin I.t := ⟨b0 + π.getD (x.regs zS7) 0, by omega⟩
  have hfit2M : Fits w (2 * M) := hfit_val.of_le (by omega)
  have hmem_pi : x.mem (work + x.regs zS7) = π.getD (x.regs zS7) 0 :=
    holdsList_getD hπ_hold (by omega)
  have hle_t : I.t ≤ I.t * I.t := Nat.le_mul_self I.t
  have hat_lt : a.val * I.t + (b0 + π.getD (x.regs zS7) 0) < I.t * I.t := by
    have := a.isLt
    nlinarith
  have hbkt_lt : (b0 + π.getD (x.regs zS7) 0) * I.t + c.val < I.t * I.t := by
    have := c.isLt
    nlinarith
  have hshAB_le := shiftSigned_le_two_mul (hmat.bound a bk).1
  have hshBC_le := shiftSigned_le_two_mul (hmat.bound bk c).2.1
  have hrun : ∃ y, ExecWithin w baseCaseEvalSumCode x y 29 ∧
      y.mem = x.mem ∧ y.regs zS8 = shiftSigned M (I.wAB a bk) + shiftSigned M (I.wBC bk c) := by
    refine WP.exists_execWithin ?_
    unfold baseCaseEvalSumCode
    wram_exec (disch := first | assumption | fits | omega) [hwork, hB0, ha, hT, hAB, hmem_pi]
    refine WP.of_spec (exec_decodeShiftCode (r := 44) (w := w) (M := M)
      (src := zS9) (dst := zS10) (mag := zS11) (sgn := zS0)
      (zero := zZero) (two := zTwo) (regM := zM) (by decide)
      _ (by wram_simp; exact hmat.ab a bk) (hmat.bound a bk).1
      (by wram_simp [hzero]) (by wram_simp [htwo]) (by wram_simp [hM]) hfit2M) ?_
    rintro y₁ ⟨hy1_sh, hy1_mem, hy1_pres⟩
    obtain ⟨hy1_s8, hy1_T, hy1_s3, hy1_BC, hy1_zero, hy1_two, hy1_M⟩ :=
      regs_after_decodeShift_baseCase hy1_pres
    wram_simp [hT, hc, hBC, hzero, htwo, hM] at hy1_s8 hy1_T hy1_s3 hy1_BC hy1_zero hy1_two hy1_M
    wram_exec (disch := first | assumption | fits | omega) [hy1_s8, hy1_T, hy1_s3, hy1_BC]
    refine WP.of_spec (exec_decodeShiftCode (r := 44) (w := w) (M := M)
      (src := zS9) (dst := zS8) (mag := zS11) (sgn := zS0)
      (zero := zZero) (two := zTwo) (regM := zM) (by decide)
      _ (by wram_simp [hy1_mem]; exact hmat.bc bk c) (hmat.bound bk c).2.1
      (by wram_simp [hy1_zero]) (by wram_simp [hy1_two]) (by wram_simp [hy1_M]) hfit2M) ?_
    rintro y₂ ⟨hy2_sh, hy2_mem, hy2_pres⟩
    have hy2_s10 : y₂.regs zS10 = shiftSigned M (I.wAB a bk) := by
      have := hy2_pres zS10 (by decide) (by decide) (by decide)
      wram_simp [this, hy1_sh]
    wram_exec (disch := first | assumption | fits | omega) [hy2_s10, hy2_sh]
    exact ⟨hy2_mem.trans hy1_mem, by wram_simp⟩
  obtain ⟨y, he, hymem, hys8⟩ := hrun
  refine ⟨y, he, hymem, hys8, fun i hi => he.regs_eq ?_⟩
  simp only [baseCaseEvalSumCode, decodeShiftCode, Code.Preserves, Op.bin, Op.dest, ne_eq,
    Option.some.injEq, Fin.ext_iff, zS0, zS2, zS3, zS7, zS8, zS9, zS10, zS11]
  rcases hi with h | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [zS2, zS3, zS4, zS5, zS6, zS7] at * <;> omega

private theorem exec_baseCaseProbeCode {w bAB bBC bAC M work b0 ds : ℕ}
    {I : ZeroTriangleInstance} {π : List ℕ} {a c : Fin I.t} {target : ℕ}
    (x : Data 44) (hmat : MatrixMem I bAB bBC bAC M x.mem)
    (hπ_hold : Block.HoldsList work π x.mem) (hπ_perm : π.Perm (List.range ds))
    (hb0_ds : b0 + ds ≤ I.t)
    (hT : x.regs zT = I.t) (hAB : x.regs zBaseAB = bAB) (hBC : x.regs zBaseBC = bBC)
    (hM : x.regs zM = M) (hwork : x.regs zWork = work) (hB0 : x.regs zB0 = b0)
    (hzero : x.regs zZero = 0) (htwo : x.regs zTwo = 2)
    (ha : x.regs zS2 = a.val) (hc : x.regs zS3 = c.val) (htgt : x.regs zS4 = target)
    (hmid : x.regs zS7 < ds)
    (hfit_val : Fits w (4 * M + 2))
    (hfit_addr : Fits w (max (max bAB bBC) work + I.t * I.t + ds + 2)) :
    let bk : Fin I.t := ⟨b0 + π.getD (x.regs zS7) 0, by
      have := (perm_range_getD_lt hπ_perm).2 (x.regs zS7) hmid
      omega⟩
    ∃ y, ExecWithin w baseCaseProbeCode x y 32 ∧
      y.mem = x.mem ∧
      (y.regs zS0 = if shiftSigned M (I.wAB a bk) + shiftSigned M (I.wBC bk c) < target
        then 1 else 0) ∧
      ∀ i : Fin 44,
        i.val < 26 ∨ i = zS2 ∨ i = zS3 ∨ i = zS4 ∨ i = zS5 ∨ i = zS6 ∨ i = zS7 →
        y.regs i = x.regs i := by
  dsimp only
  obtain ⟨u, hu_ex, hum, hu8, hup⟩ := exec_baseCaseEvalSumCode x hmat hπ_hold hπ_perm hb0_ds
    hT hAB hBC hM hwork hB0 hzero htwo ha hc hmid hfit_val hfit_addr
  have hu4 : u.regs zS4 = target := (hup zS4 (by decide)).trans htgt
  have hbr : ∃ y, ExecWithin (B := .standard) w
      (ram[ if zS8 < zS4 then [ zS0 ← #1 ] else [ zS0 ← #0 ] ] : Code .standard 44) u y 3 ∧
      y.mem = u.mem ∧
      (y.regs zS0 = if shiftSigned M (I.wAB a ⟨b0 + π.getD (x.regs zS7) 0, by
          have := (perm_range_getD_lt hπ_perm).2 (x.regs zS7) hmid; omega⟩) +
        shiftSigned M (I.wBC ⟨b0 + π.getD (x.regs zS7) 0, by
          have := (perm_range_getD_lt hπ_perm).2 (x.regs zS7) hmid; omega⟩ c) < target
        then 1 else 0) := by
    wram_exec (disch := first | assumption | fits | omega) [hu8, hu4]
    · exact ⟨rfl, by wram_simp [hc]⟩
    · exact ⟨rfl, by wram_simp [hc]⟩
  obtain ⟨y, hy_ex, hym, hs0⟩ := hbr
  have hfull : ExecWithin w baseCaseProbeCode x y 32 := (hu_ex.seq hy_ex).mono (by omega)
  refine ⟨y, hfull, hym.trans hum, hs0, fun i hi => hfull.regs_eq ?_⟩
  simp only [baseCaseProbeCode, baseCaseEvalSumCode, decodeShiftCode, Code.Preserves, Op.bin,
    Op.dest, ne_eq, Option.some.injEq, Fin.ext_iff, zS0, zS2, zS3, zS4, zS7, zS8, zS9, zS10, zS11]
  rcases hi with h | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [zS2, zS3, zS4, zS5, zS6, zS7] at * <;> omega

private theorem exec_baseCaseCheckCode {w bAB bBC bAC M work b0 ds p target : ℕ}
    {I : ZeroTriangleInstance} {π : List ℕ} {a c : Fin I.t}
    (x : Data 44) (hmat : MatrixMem I bAB bBC bAC M x.mem)
    (hπ_hold : Block.HoldsList work π x.mem) (hπ_perm : π.Perm (List.range ds))
    (hb0_ds : b0 + ds ≤ I.t)
    (hT : x.regs zT = I.t) (hAB : x.regs zBaseAB = bAB) (hBC : x.regs zBaseBC = bBC)
    (hM : x.regs zM = M) (hwork : x.regs zWork = work) (hB0 : x.regs zB0 = b0)
    (hDs : x.regs zDs = ds) (hzero : x.regs zZero = 0) (htwo : x.regs zTwo = 2)
    (hans : x.regs zAns ≤ 1) (ha : x.regs zS2 = a.val) (hc : x.regs zS3 = c.val)
    (htgt : x.regs zS4 = target) (hp : x.regs zS5 = p)
    (hfit_val : Fits w (4 * M + 2))
    (hfit_addr : Fits w (max (max (max bAB bBC) bAC) work + I.t * I.t + ds + 2)) :
    let sumFn : ℕ → ℕ := fun r =>
      if hr : b0 + π.getD r 0 < I.t then
        let bk : Fin I.t := ⟨b0 + π.getD r 0, hr⟩
        shiftSigned M (I.wAB a bk) + shiftSigned M (I.wBC bk c)
      else 0
    ∃ y, ExecWithin w baseCaseCheckCode x y 40 ∧
      y.mem = x.mem ∧ y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ x.regs zAns = 1 ∨ (p < ds ∧ sumFn p = target)) := by
  dsimp only
  refine WP.exists_execWithin ?_
  unfold baseCaseCheckCode
  by_cases hp_lt : p < ds
  · have hltI : b0 + π.getD p 0 < I.t := by
      have := (perm_range_getD_lt hπ_perm).2 p hp_lt
      omega
    wram_exec [hp, hDs, hp_lt]
    refine WP.of_spec (exec_baseCaseEvalSumCode (a := a) (c := c) (x.set zS7 p) hmat hπ_hold
      hπ_perm hb0_ds (by wram_simp [hT]) (by wram_simp [hAB]) (by wram_simp [hBC])
      (by wram_simp [hM]) (by wram_simp [hwork]) (by wram_simp [hB0]) (by wram_simp [hzero])
      (by wram_simp [htwo]) (by wram_simp [ha]) (by wram_simp [hc]) (by wram_simp [hp_lt]) hfit_val
      (hfit_addr.of_le (by omega))) ?_
    rintro u ⟨hum, hu8, hup⟩
    have hu4 : u.regs zS4 = target := (hup zS4 (by decide)).trans (by wram_simp [htgt])
    have huAns : u.regs zAns = x.regs zAns := (hup zAns (by decide)).trans (by wram_simp)
    have hu8' : u.regs zS8 =
        shiftSigned M (I.wAB a ⟨b0 + π.getD p 0, hltI⟩) +
          shiftSigned M (I.wBC ⟨b0 + π.getD p 0, hltI⟩ c) := by
      simpa [Data.set_regs, Function.update_self] using hu8
    wram_exec (disch := first | assumption | fits | omega) [hu8', hu4, huAns]
    · refine ⟨hum, by wram_simp, ?_⟩
      wram_simp
      exact ⟨fun _ => Or.inr ⟨hp_lt, by simpa only [hltI, ↓reduceDIte] using hc⟩, fun _ => trivial⟩
    · refine ⟨hum, by wram_simp [hans], ?_⟩
      wram_simp
      simp only [hltI, ↓reduceDIte]
      exact ⟨Or.inl, fun h => h.elim id fun ⟨_, heq⟩ => absurd heq hc⟩
  · wram_exec [hp, hDs, hp_lt]
    refine ⟨rfl, by wram_simp [hans], ?_⟩
    wram_simp
    exact ⟨Or.inl, fun h => h.elim id fun ⟨hlt', _⟩ => absurd hlt' hp_lt⟩

private theorem slab_sumFn_mono {b0 ds M : ℕ} {I : ZeroTriangleInstance} {π : List ℕ}
    {a c : Fin I.t} (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t)
    (hbound : ∀ u v : Fin I.t, (I.wAB u v).natAbs ≤ M ∧ (I.wBC u v).natAbs ≤ M ∧
      (I.wAC u v).natAbs ≤ M)
    (hmatch : SlabPermMatches ds (fun k =>
      if hk : b0 + k < I.t then I.wAB a ⟨b0 + k, hk⟩ + I.wBC ⟨b0 + k, hk⟩ c else 0) π) :
    let sumFn : ℕ → ℕ := fun r =>
      if hr : b0 + π.getD r 0 < I.t then
        let bk : Fin I.t := ⟨b0 + π.getD r 0, hr⟩
        shiftSigned M (I.wAB a bk) + shiftSigned M (I.wBC bk c)
      else 0
    ∀ i j, i ≤ j → j < ds → sumFn i ≤ sumFn j := by
  intro sumFn i j hij hj
  obtain ⟨_, hπ_lt⟩ := perm_range_getD_lt hπ_perm
  have hki : b0 + π.getD i 0 < I.t := by have := hπ_lt i (lt_of_le_of_lt hij hj); omega
  have hkj : b0 + π.getD j 0 < I.t := by have := hπ_lt j hj; omega
  have hmono := slabPermMatches_mono hmatch hij hj; simp only [hki, hkj, ↓reduceDIte] at hmono
  simp only [sumFn, hki, hkj, ↓reduceDIte]
  have h1 := shiftSigned_coe (hbound a ⟨b0 + π.getD i 0, hki⟩).1
  have h2 := shiftSigned_coe (hbound ⟨b0 + π.getD i 0, hki⟩ c).2.1
  have h3 := shiftSigned_coe (hbound a ⟨b0 + π.getD j 0, hkj⟩).1
  have h4 := shiftSigned_coe (hbound ⟨b0 + π.getD j 0, hkj⟩ c).2.1; omega
private theorem slab_bsearch_iff {b0 ds M : ℕ} {I : ZeroTriangleInstance} {π : List ℕ}
    {a c : Fin I.t} (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t)
    (hbound : ∀ u v : Fin I.t, (I.wAB u v).natAbs ≤ M ∧ (I.wBC u v).natAbs ≤ M ∧
      (I.wAC u v).natAbs ≤ M)
    (hmatch : SlabPermMatches ds (fun k =>
      if hk : b0 + k < I.t then I.wAB a ⟨b0 + k, hk⟩ + I.wBC ⟨b0 + k, hk⟩ c else 0) π) :
    let target := 3 * M - shiftSigned M (I.wAC a c)
    let sumFn : ℕ → ℕ := fun r =>
      if hr : b0 + π.getD r 0 < I.t then
        let bk : Fin I.t := ⟨b0 + π.getD r 0, hr⟩
        shiftSigned M (I.wAB a bk) + shiftSigned M (I.wBC bk c)
      else 0
    let p := Cslib.Algorithms.Lean.lowerBound (fun r => decide (sumFn r < target)) 0 ds
    (p < ds ∧ sumFn p = target) ↔
      ∃ b : Fin I.t, b0 ≤ b.val ∧ b.val < b0 + ds ∧ I.wAB a b + I.wBC b c + I.wAC a c = 0 := by
  intro target sumFn p
  obtain ⟨_, hπ_lt⟩ := perm_range_getD_lt hπ_perm
  have hshAC_le : shiftSigned M (I.wAC a c) ≤ 2 * M := shiftSigned_le_two_mul (hbound a c).2.2
  have hsum_mono := slab_sumFn_mono hπ_perm hb0_ds hbound hmatch
  have hlb := lowerBound_lt_eq_iff (target := target) hsum_mono
  dsimp only [p, sumFn, target] at hlb ⊢
  rw [hlb]; constructor
  · rintro ⟨r, hr, hfr⟩
    have hkr : π.getD r 0 < ds := hπ_lt r hr; have hltI : b0 + π.getD r 0 < I.t := by omega
    refine ⟨⟨b0 + π.getD r 0, hltI⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
    simp only [hltI, ↓reduceDIte] at hfr
    have hsum3 : shiftSigned M (I.wAB a ⟨b0 + π.getD r 0, hltI⟩) +
        shiftSigned M (I.wBC ⟨b0 + π.getD r 0, hltI⟩ c) +
        shiftSigned M (I.wAC a c) = 3 * M := by omega
    exact (shiftSigned_sum_three_iff (hbound a _).1 (hbound _ c).2.1 (hbound a c).2.2).mp hsum3
  · rintro ⟨b, hb1, hb2, hsum0⟩
    have hmem_range : b.val - b0 ∈ List.range ds := List.mem_range.mpr (by omega)
    have hmem_pi : b.val - b0 ∈ π := hπ_perm.symm.subset hmem_range
    obtain ⟨r, hr_len, hr_eq⟩ := List.getElem_of_mem hmem_pi; refine ⟨r, by omega, ?_⟩
    have hgetD : π.getD r 0 = b.val - b0 := by simp [List.getD_eq_getElem?_getD, hr_len, hr_eq]
    have hadd : b0 + π.getD r 0 = b.val := by omega
    have hltI : b0 + π.getD r 0 < I.t := by omega
    simp only [hltI, ↓reduceDIte]
    have hfin : (⟨b0 + π.getD r 0, hltI⟩ : Fin I.t) = b := Fin.ext hadd; rw [hfin]
    have hsh := (shiftSigned_sum_three_iff (hbound a b).1 (hbound b c).2.1
      (hbound a c).2.2).mpr hsum0
    omega
private theorem exec_baseCaseBSearchCode {w bAB bBC bAC M work b0 ds : ℕ}
    {I : ZeroTriangleInstance} {π : List ℕ} {a c : Fin I.t}
    (x : Data 44) (hmat : MatrixMem I bAB bBC bAC M x.mem)
    (hπ_hold : Block.HoldsList work π x.mem) (hπ_perm : π.Perm (List.range ds))
    (hb0_ds : b0 + ds ≤ I.t)
    (hmatch : SlabPermMatches ds (fun k =>
      if hk : b0 + k < I.t then I.wAB a ⟨b0 + k, hk⟩ + I.wBC ⟨b0 + k, hk⟩ c else 0) π)
    (hT : x.regs zT = I.t) (hAB : x.regs zBaseAB = bAB) (hBC : x.regs zBaseBC = bBC)
    (hAC : x.regs zBaseAC = bAC) (hM : x.regs zM = M) (h3M : x.regs zThreeM = 3 * M)
    (hwork : x.regs zWork = work) (hB0 : x.regs zB0 = b0) (hDs : x.regs zDs = ds)
    (hzero : x.regs zZero = 0) (ho : x.regs zOne = 1) (htwo : x.regs zTwo = 2)
    (hans : x.regs zAns ≤ 1)
    (ha : x.regs zS2 = a.val) (hc : x.regs zS3 = c.val)
    (hfit_val : Fits w (4 * M + 2))
    (hfit_addr : Fits w (max (max (max bAB bBC) bAC) work + I.t * I.t + ds + 2)) :
    ∃ y, ExecWithin w baseCaseBSearchCode x y (40 * (Nat.log 2 ds + 1) + 60) ∧
      y.mem = x.mem ∧
      y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ x.regs zAns = 1 ∨
        ∃ b : Fin I.t, b0 ≤ b.val ∧ b.val < b0 + ds ∧
          I.wAB a b + I.wBC b c + I.wAC a c = 0) ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zAns → y.regs i = x.regs i := by
  obtain ⟨_, hπ_lt⟩ := perm_range_getD_lt hπ_perm
  let target := 3 * M - shiftSigned M (I.wAC a c)
  let sumFn : ℕ → ℕ := fun r =>
    if hr : b0 + π.getD r 0 < I.t then
      shiftSigned M (I.wAB a ⟨b0 + π.getD r 0, hr⟩) + shiftSigned M (I.wBC ⟨b0 + π.getD r 0, hr⟩ c)
    else 0
  have hshAC_le : shiftSigned M (I.wAC a c) ≤ 2 * M := shiftSigned_le_two_mul (hmat.bound a c).2.2
  have hat_lt := fin_mul_add_lt a c
  have hne_hr {r s : Fin 44} (hr : r.val < 26 ∨ r = zS2 ∨ r = zS3)
      (hs : 30 ≤ s.val ∨ s = zS0) : r ≠ s := fun e => by
    have hv := congrArg Fin.val e
    rcases hr with _ | rfl | rfl <;> rcases hs with _ | rfl <;>
      simp only [zS0, zS2, zS3] at * <;> omega
  let Inv (s : Data 44) : Prop :=
    s.mem = x.mem ∧ (∀ r : Fin 44, r.val < 26 ∨ r = zS2 ∨ r = zS3 → s.regs r = x.regs r) ∧
    s.regs zS4 = target
  have hInv_set {reg : Fin 44} (hreg : 31 ≤ reg.val) (s : Data 44) (v : ℕ) (hs : Inv s) :
      Inv (s.set reg v) :=
    ⟨hs.1, fun r hr => by
      simpa only [Data.set_regs,
        Function.update_of_ne (hne_hr (s := reg) hr (Or.inl (by omega)))] using hs.2.1 r hr,
     by simpa only [Data.set_regs, Function.update_of_ne (show zS4 ≠ reg from fun e => by
       subst e; dsimp only [zS4] at hreg; omega)] using hs.2.2⟩
  let lft {s : Data 44}
      (hsr : ∀ r : Fin 44, r.val < 26 ∨ r = zS2 ∨ r = zS3 → s.regs r = x.regs r)
      {r : Fin 44} (hr : r.val < 26 ∨ r = zS2 ∨ r = zS3) {v} (hx : x.regs r = v) :=
    (hsr r hr).trans hx
  let Post (y : Data 44) : Prop :=
    y.mem = x.mem ∧ y.regs zAns ≤ 1 ∧ (y.regs zAns = 1 ↔ x.regs zAns = 1 ∨
      ∃ b : Fin I.t, b0 ≤ b.val ∧ b.val < b0 + ds ∧ I.wAB a b + I.wBC b c + I.wAC a c = 0)
  have hrun : ∃ y, ExecWithin w baseCaseBSearchCode x y (40 * (Nat.log 2 ds + 1) + 60) ∧
      Post y := by
    refine WP.exists_execWithin ?_
    unfold baseCaseBSearchCode
    wram_exec (disch := first | assumption | fits | omega) [ha, hT, hc, hAC]
    refine WP.of_spec (exec_decodeShiftCode (r := 44) (w := w) (M := M) (src := zS9) (dst := zS8)
      (mag := zS11) (sgn := zS0) (zero := zZero) (two := zTwo) (regM := zM) (by decide)
      _ (by wram_simp; exact hmat.ac a c) (hmat.bound a c).2.2
      (by wram_simp [hzero]) (by wram_simp [htwo]) (by wram_simp [hM])
      (hfit_val.of_le (by omega))) ?_
    rintro y₁ ⟨hy1_sh, hy1_mem, hy1_pres⟩
    have hy1_r (r : Fin 44) (hr : r.val < 26 ∨ r = zS2 ∨ r = zS3) : y₁.regs r = x.regs r := by
      simpa only [Data.set_regs,
        Function.update_of_ne (hne_hr hr (Or.inl (by decide : 30 ≤ zS9.val)))] using
        hy1_pres r (hne_hr hr (Or.inl (by decide))) (hne_hr hr (Or.inl (by decide)))
          (hne_hr hr (Or.inr rfl))
    wram_exec (disch := first | assumption | fits | omega)
      [hy1_r zThreeM (by decide), h3M, hy1_sh, hy1_r zDs (by decide), hDs]
    refine WP.of_spec (exec_bisectLoop (lo := zS5) (hi := zS6) (mid := zS7)
      (res := zS0) (zero := zZero) (one := zOne) (probe := baseCaseProbeCode) (L := 0) (R := ds)
      (T_probe := 32) (by decide) (Inv := Inv) (fun r => decide (sumFn r < target))
      (fun _ hs => lft hs.2.1 (by decide) hzero) (fun _ hs => lft hs.2.1 (by decide) ho)
      (hInv_set (by decide)) (hInv_set (by decide)) (hInv_set (by decide))
      (fun s ⟨hsm, hsr, hst⟩ _ hmid_lt => by
        obtain ⟨s', he, hsm', hs0', hpres⟩ :=
          exec_baseCaseProbeCode s (hsm ▸ hmat) (hsm ▸ hπ_hold) hπ_perm hb0_ds
            (lft hsr (by decide) hT) (lft hsr (by decide) hAB) (lft hsr (by decide) hBC)
            (lft hsr (by decide) hM) (lft hsr (by decide) hwork) (lft hsr (by decide) hB0)
            (lft hsr (by decide) hzero) (lft hsr (by decide) htwo) (lft hsr (by decide) ha)
            (lft hsr (by decide) hc) hst hmid_lt hfit_val (hfit_addr.of_le (by omega))
        have hkm : b0 + π.getD (s.regs zS7) 0 < I.t := by have := hπ_lt _ hmid_lt; omega
        refine ⟨s', he, ⟨hsm'.trans hsm, fun r hr => (hpres r (by tauto)).trans (hsr r hr),
          (hpres zS4 (by decide)).trans hst⟩, hpres zS5 (by decide), hpres zS6 (by decide),
          hpres zS7 (by decide), ?_⟩
        simp only [hs0', sumFn, hkm, ↓reduceDIte]
        split_ifs with hlt <;>
          simp only [hlt, decide_true, decide_false, Nat.zero_lt_one, lt_self_iff_false,
            Bool.false_eq_true])
      _ (hInv_set (by decide) _ _ (hInv_set (by decide) _ _
          ⟨by wram_simp [hy1_mem], fun r hr => by
            simpa only [Data.set_regs,
              Function.update_of_ne (hne_hr hr (Or.inl (by decide : 30 ≤ zS4.val)))]
              using hy1_r r hr, by wram_simp [target]⟩))
      (by wram_simp) (by wram_simp; exact le_rfl)
      (by wram_simp; exact hfit_addr.of_le (by omega))) ?_
    rintro y₂ ⟨⟨hy2m, hy2r, hy2t⟩, hy2_lo⟩
    refine WP.of_spec (exec_baseCaseCheckCode y₂ (hy2m ▸ hmat) (hy2m ▸ hπ_hold) hπ_perm hb0_ds
      (lft hy2r (by decide) hT) (lft hy2r (by decide) hAB) (lft hy2r (by decide) hBC)
      (lft hy2r (by decide) hM) (lft hy2r (by decide) hwork) (lft hy2r (by decide) hB0)
      (lft hy2r (by decide) hDs) (lft hy2r (by decide) hzero) (lft hy2r (by decide) htwo)
      ((hy2r zAns (by decide)).symm ▸ hans) (lft hy2r (by decide) ha) (lft hy2r (by decide) hc)
      hy2t (by simpa [Data.set_regs] using hy2_lo) hfit_val hfit_addr) ?_
    rintro y₃ ⟨hy3m, hy3ans, hy3iff⟩
    exact ⟨by wram_simp; omega, hy3m.trans hy2m, hy3ans,
      by rw [hy3iff, hy2r zAns (by decide)]
         exact or_congr_right (slab_bsearch_iff hπ_perm hb0_ds hmat.bound hmatch)⟩
  obtain ⟨y, he, h1, h2, h3⟩ := hrun
  refine ⟨y, he, h1, h2, h3, fun i hi hne => he.regs_eq ?_⟩
  simp only [baseCaseBSearchCode, baseCaseCheckCode, bisectLoop, baseCaseProbeCode,
    baseCaseEvalSumCode, decodeShiftCode, Code.Preserves, Op.bin, Op.dest, ne_eq,
    Option.some.injEq, Fin.ext_iff, zAns, zS0, zS4, zS5, zS6, zS7, zS8, zS9, zS10, zS11]
  have hne' : i.val ≠ 6 := fun h => hne (Fin.ext h)
  omega

/-! ### Coordinate Key Computation, Sorting, and Dominance DFS Stack -/
private abbrev chanKeyBase (work d : ℕ) : ℕ := work + 2 * d
private abbrev chanSortPermBase (work d t : ℕ) : ℕ := work + 2 * d + 2 * t
private abbrev chanTmpPtsBase (work d t : ℕ) : ℕ := work + 2 * d + 4 * t
private abbrev chanLevelBase (work d t : ℕ) : ℕ := work + 2 * d + 6 * t
private abbrev chanStackBase (work d t : ℕ) : ℕ := work + 2 * d + 6 * t + d * (2 * t)
attribute [local wram_arith]
  chanKeyBase chanSortPermBase chanTmpPtsBase chanLevelBase chanStackBase
private theorem chanLevel_add_lt_of_lt {work d t c c' q : ℕ}
    (hcc : c < c') (hq : q < 2 * t) :
    chanLevelBase work d t + c * (2 * t) + q < chanLevelBase work d t + c' * (2 * t) := by
  have h1 : (c + 1) * (2 * t) ≤ c' * (2 * t) := Nat.mul_le_mul_right _ hcc
  rw [Nat.add_mul, Nat.one_mul] at h1; omega
private theorem chanLevel_add_lt_stackBase {work d t c q : ℕ}
    (hc : c < d) (hq : q < 2 * t) :
    chanLevelBase work d t + c * (2 * t) + q < chanStackBase work d t :=
  chanLevel_add_lt_of_lt hc hq
private def domCoordKey (I : ZeroTriangleInstance) (M b0 : ℕ) (π : List ℕ) (c pt : ℕ) : ℕ :=
  let u := π.getD c 0; let w := π.getD (c + 1) 0; let ind := if w < u then 1 else 0
  if hu : b0 + u < I.t then
    if hw : b0 + w < I.t then
      if hred : pt < I.t then
        let a : Fin I.t := ⟨pt, hred⟩; let sh1 := shiftSigned M (I.wAB a ⟨b0 + u, hu⟩)
        let sh2 := shiftSigned M (I.wAB a ⟨b0 + w, hw⟩)
        2 * (sh1 + (2 * M - sh2) + ind)
      else if hblue : pt - I.t < I.t then
        let b : Fin I.t := ⟨pt - I.t, hblue⟩; let sh1 := shiftSigned M (I.wBC ⟨b0 + w, hw⟩ b)
        let sh2 := shiftSigned M (I.wBC ⟨b0 + u, hu⟩ b)
        2 * (sh1 + (2 * M - sh2)) + 1
      else 0
    else 0
  else 0
private theorem domCoordKey_red_le_blue_iff {I : ZeroTriangleInstance} {M b0 : ℕ} {π : List ℕ}
    {c : ℕ} {a b : Fin I.t} (hu : b0 + π.getD c 0 < I.t) (hw : b0 + π.getD (c + 1) 0 < I.t) :
    domCoordKey I M b0 π c a.val ≤ domCoordKey I M b0 π c (I.t + b.val) ↔
      let u := π.getD c 0; let w := π.getD (c + 1) 0
      shiftSigned M (I.wAB a ⟨b0 + u, hu⟩) + (2 * M - shiftSigned M (I.wAB a ⟨b0 + w, hw⟩)) +
        (if w < u then 1 else 0) ≤
        shiftSigned M (I.wBC ⟨b0 + w, hw⟩ b) + (2 * M - shiftSigned M (I.wBC ⟨b0 + u, hu⟩ b)) := by
  have hnot : ¬(I.t + b.val < I.t) := by omega
  have hsub : I.t + b.val - I.t = b.val := Nat.add_sub_cancel_left I.t b.val
  have hbl : I.t + b.val - I.t < I.t := by rw [hsub]; exact b.isLt
  simp only [domCoordKey, hu, hw, a.isLt, hnot, hbl, ↓reduceDIte]
  have hbf : (⟨I.t + b.val - I.t, hbl⟩ : Fin I.t) = b := Fin.ext hsub; simp only [hbf, Fin.eta]
  omega
private theorem domCoordKey_blue_le_red_iff {I : ZeroTriangleInstance} {M b0 : ℕ} {π : List ℕ}
    {c : ℕ} {a b : Fin I.t} (hu : b0 + π.getD c 0 < I.t) (hw : b0 + π.getD (c + 1) 0 < I.t) :
    domCoordKey I M b0 π c (I.t + b.val) ≤ domCoordKey I M b0 π c a.val ↔
      ¬(domCoordKey I M b0 π c a.val ≤ domCoordKey I M b0 π c (I.t + b.val)) := by
  have hnot : ¬(I.t + b.val < I.t) := by omega
  have hsub : I.t + b.val - I.t = b.val := Nat.add_sub_cancel_left I.t b.val
  have hbl : I.t + b.val - I.t < I.t := by rw [hsub]; exact b.isLt
  simp only [domCoordKey, hu, hw, a.isLt, hnot, hbl, ↓reduceDIte]; omega
private def coordKeyDiffCode : Code .standard 44 := ram[
  ⟪decodeShiftCode zS7 zS11 zS9 zS10 zZero zTwo zM⟫;
  zS11 ← zTwoM - zS11;
  zS8 ← zS8 + zS11 ]
private def buildCoordKeyRedCode : Code .standard 44 := ram[
  zS6 ← zS5 * zT; zS7 ← zS6 + zS1; zS7 ← zBaseAB + zS7; zS7 ← *zS7;
  ⟪decodeShiftCode zS7 zS8 zS9 zS10 zZero zTwo zM⟫;
  zS7 ← zS6 + zS2; zS7 ← zBaseAB + zS7; zS7 ← *zS7;
  ⟪coordKeyDiffCode⟫;
  zS8 ← zS8 + zS3; zS8 ← zS8 + zS8 ]
private def buildCoordKeyBlueCode : Code .standard 44 := ram[
  zS5 ← zS5 - zT;
  zS6 ← zS2 * zT; zS7 ← zS6 + zS5; zS7 ← zBaseBC + zS7; zS7 ← *zS7;
  ⟪decodeShiftCode zS7 zS8 zS9 zS10 zZero zTwo zM⟫;
  zS6 ← zS1 * zT; zS7 ← zS6 + zS5; zS7 ← zBaseBC + zS7; zS7 ← *zS7;
  ⟪coordKeyDiffCode⟫;
  zS8 ← zS8 + zS8; zS8 ← zS8 + zOne ]
private def buildCoordKeysPreCode : Code .standard 44 := ram[
  zS14 ← zD + zD; zS14 ← zWork + zS14;
  zS15 ← zT + zT; zS15 ← zS14 + zS15;
  zS16 ← zT + zT; zS16 ← zS15 + zS16;
  zS17 ← zT + zT; zS17 ← zS16 + zS17;
  zS0 ← zT + zT; zS0 ← zCoord * zS0; zS17 ← zS17 + zS0;
  zS0 ← zWork + zCoord; zS1 ← *zS0;
  zS0 ← zS0 + zOne; zS2 ← *zS0;
  if zS2 < zS1 then [ zS3 ← #1 ] else [ zS3 ← #0 ];
  zS1 ← zB0 + zS1; zS2 ← zB0 + zS2;
  zS4 ← #0 ]
private def scatterPermLoop : Code .standard 44 := ram[
  zS4 ← #0;
  while zS4 < zK do [
    zS5 ← zS15 + zS4; zS5 ← *zS5;
    zS5 ← zS16 + zS5; zS5 ← *zS5;
    zS6 ← zS17 + zS4; *zS6 ← zS5;
    zS4 ← zS4 + zOne ] ]
private def buildCoordKeysAndSortCode : Code .standard 44 := ram[
  ⟪buildCoordKeysPreCode⟫;
  while zS4 < zK do [
    zS5 ← zS16 + zS4; zS5 ← *zS5;
    if zS5 < zT then [ ⟪buildCoordKeyRedCode⟫ ] else [ ⟪buildCoordKeyBlueCode⟫ ];
    zS5 ← zS14 + zS4; *zS5 ← zS8;
    zS4 ← zS4 + zOne ];
  zS0 ← zK; zS1 ← zS14; zS2 ← zS15;
  ⟪heapSortPermCode.rename hsMap⟫;
  ⟪scatterPermLoop⟫ ]

private theorem regs_after_decodeShift_coordKey {u y : Data 44}
    (hpres : ∀ i, i ≠ zS8 → i ≠ zS9 → i ≠ zS10 → y.regs i = u.regs i) :
    y.regs zZero = u.regs zZero ∧ y.regs zTwo = u.regs zTwo ∧ y.regs zM = u.regs zM ∧
    y.regs zBaseAB = u.regs zBaseAB ∧ y.regs zBaseBC = u.regs zBaseBC ∧
    y.regs zT = u.regs zT ∧ y.regs zS1 = u.regs zS1 ∧ y.regs zS2 = u.regs zS2 ∧
    y.regs zS5 = u.regs zS5 ∧ y.regs zS6 = u.regs zS6 :=
  ⟨hpres zZero (by decide) (by decide) (by decide),
   hpres zTwo (by decide) (by decide) (by decide),
   hpres zM (by decide) (by decide) (by decide),
   hpres zBaseAB (by decide) (by decide) (by decide),
   hpres zBaseBC (by decide) (by decide) (by decide),
   hpres zT (by decide) (by decide) (by decide),
   hpres zS1 (by decide) (by decide) (by decide),
   hpres zS2 (by decide) (by decide) (by decide),
   hpres zS5 (by decide) (by decide) (by decide),
   hpres zS6 (by decide) (by decide) (by decide)⟩

private theorem exec_coordKeyDiffCode {w M v1 : ℕ} {z : ℤ} (u : Data 44)
    (hu7 : u.regs zS7 = Signed.encode z) (hz : z.natAbs ≤ M)
    (hu8 : u.regs zS8 = v1) (hv1 : v1 ≤ 2 * M)
    (hu0 : u.regs zZero = 0) (hu2 : u.regs zTwo = 2) (huM : u.regs zM = M)
    (hu2M : u.regs zTwoM = 2 * M) (hfit : Fits w (8 * M + 4)) :
    ∃ y, ExecWithin w coordKeyDiffCode u y 9 ∧
      y.mem = u.mem ∧ y.regs zS8 = v1 + (2 * M - shiftSigned M z) ∧
      ∀ i : Fin 44, i ≠ zS8 → i ≠ zS9 → i ≠ zS10 → i ≠ zS11 → y.regs i = u.regs i := by
  have hsh2_le := shiftSigned_le_two_mul hz
  obtain ⟨u₂, hu2_ex, hu2_sh, hu2_m, hu2_p⟩ := exec_decodeShiftCode (r := 44) (w := w) (M := M)
    (src := zS7) (dst := zS11) (mag := zS9) (sgn := zS10) (zero := zZero) (two := zTwo)
    (regM := zM) (by decide) u hu7 hz hu0 hu2 huM (hfit.of_le (by omega))
  have hu2_8 : u₂.regs zS8 = v1 := (hu2_p zS8 (by decide) (by decide) (by decide)).trans hu8
  have hu2_2M : u₂.regs zTwoM = 2 * M :=
    (hu2_p zTwoM (by decide) (by decide) (by decide)).trans hu2M
  have htail : ∃ y, ExecWithin w (ram[ zS11 ← zTwoM - zS11; zS8 ← zS8 + zS11 ]) u₂ y 2 ∧
      y.mem = u₂.mem ∧ y.regs zS8 = v1 + (2 * M - shiftSigned M z) := by
    wram_exec (disch := first | assumption | fits | omega) [hu2_2M, hu2_sh, hu2_8]
    exact ⟨rfl, by wram_simp⟩
  obtain ⟨y, hy_ex, hym, hy8⟩ := htail
  have hfull : ExecWithin w coordKeyDiffCode u y 9 := (hu2_ex.seq hy_ex).mono (by omega)
  refine ⟨y, hfull, hym.trans hu2_m, hy8, fun i h8 h9 h10 h11 => hfull.regs_eq ?_⟩
  simp only [coordKeyDiffCode, decodeShiftCode, Code.Preserves, Op.bin, Op.dest, ne_eq,
    Option.some.injEq, h8.symm, h9.symm, h10.symm, h11.symm, not_false_eq_true, and_self]

private theorem exec_buildCoordKeyRed {w bAB bBC bAC M b0 c pt bu bw ind t : ℕ}
    {I : ZeroTriangleInstance} {π : List ℕ} (s : Data 44) (ht : I.t = t)
    (hmat : MatrixMem I bAB bBC bAC M s.mem) (hred : pt < t)
    (hbu_lt : bu < I.t) (hbw_lt : bw < I.t)
    (hbu_eq : bu = b0 + π.getD c 0) (hbw_eq : bw = b0 + π.getD (c + 1) 0)
    (hind_eq : ind = if π.getD (c + 1) 0 < π.getD c 0 then 1 else 0)
    (hsT : s.regs zT = t) (hsAB : s.regs zBaseAB = bAB) (hsM : s.regs zM = M)
    (hs2M : s.regs zTwoM = 2 * M) (hs0 : s.regs zZero = 0) (hs2 : s.regs zTwo = 2)
    (hss1 : s.regs zS1 = bu) (hss2 : s.regs zS2 = bw) (hss3 : s.regs zS3 = ind)
    (hss5 : s.regs zS5 = pt)
    (hfit_val : Fits w (8 * M + 4)) (hfit_addr : Fits w (bAB + t * t + 2)) :
    ∃ y, ExecWithin w buildCoordKeyRedCode s y 26 ∧
      y.mem = s.mem ∧ y.regs zS8 = domCoordKey I M b0 π c pt ∧
      ∀ i : Fin 44, i.val < 26 ∨ i = zS1 ∨ i = zS2 ∨ i = zS3 ∨ i = zS4 ∨ i = zS14 ∨
        i = zS15 ∨ i = zS16 ∨ i = zS17 → y.regs i = s.regs i := by
  have hredI : pt < I.t := by omega
  have hbuI : b0 + π.getD c 0 < I.t := by omega
  have hbwI : b0 + π.getD (c + 1) 0 < I.t := by omega
  let a : Fin I.t := ⟨pt, hredI⟩
  let fu : Fin I.t := ⟨bu, hbu_lt⟩
  let fw : Fin I.t := ⟨bw, hbw_lt⟩
  have hfu_eq : fu = ⟨b0 + π.getD c 0, hbuI⟩ := Fin.ext hbu_eq
  have hfw_eq : fw = ⟨b0 + π.getD (c + 1) 0, hbwI⟩ := Fin.ext hbw_eq
  have hat_lt1 : pt * t + bu < t * t := by nlinarith [hbu_lt, ht]
  have hat_lt2 : pt * t + bw < t * t := by nlinarith [hbw_lt, ht]
  have hm_ab1 : s.mem (bAB + (pt * t + bu)) = Signed.encode (I.wAB a fu) := by
    simpa [ht, a, fu] using hmat.ab a fu
  have hm_ab2 : s.mem (bAB + (pt * t + bw)) = Signed.encode (I.wAB a fw) := by
    simpa [ht, a, fw] using hmat.ab a fw
  have hsh1_le := shiftSigned_le_two_mul (hmat.bound a fu).1
  have hsh2_le := shiftSigned_le_two_mul (hmat.bound a fw).1
  have hind_le : ind ≤ 1 := by
    rw [hind_eq]
    split_ifs <;> omega
  have hrun : ∃ y, ExecWithin w buildCoordKeyRedCode s y 26 ∧
      y.mem = s.mem ∧ y.regs zS8 = domCoordKey I M b0 π c pt := by
    refine WP.exists_execWithin ?_
    unfold buildCoordKeyRedCode
    wram_exec (disch := first | assumption | fits | omega) [hss5, hsT, hss1, hsAB, hm_ab1]
    refine WP.of_spec (exec_decodeShiftCode (r := 44) (w := w) (M := M)
      (src := zS7) (dst := zS8) (mag := zS9) (sgn := zS10)
      (zero := zZero) (two := zTwo) (regM := zM) (by decide)
      _ (by wram_simp) (hmat.bound a fu).1
      (by wram_simp [hs0]) (by wram_simp [hs2]) (by wram_simp [hsM])
      (hfit_val.of_le (by omega))) ?_
    rintro u₁ ⟨hu1_sh, hu1_m, hu1_p⟩
    obtain ⟨hu1_0, hu1_t2, hu1_M, hu1_AB, _, _, _, hu1_2, _, hu1_6⟩ :=
      regs_after_decodeShift_coordKey hu1_p
    wram_simp [hss2, hsAB, hs0, hs2, hsM] at hu1_6 hu1_2 hu1_AB hu1_0 hu1_t2 hu1_M
    wram_exec (disch := first | assumption | fits | omega) [hu1_6, hu1_2, hu1_AB, hu1_m, hm_ab2]
    refine WP.of_spec (exec_coordKeyDiffCode _ (by wram_simp) (hmat.bound a fw).1
      (by wram_simp [hu1_sh]) hsh1_le (by wram_simp [hu1_0]) (by wram_simp [hu1_t2])
      (by wram_simp [hu1_M])
      (by have h := hu1_p zTwoM (by decide) (by decide) (by decide); wram_simp [hs2M] at h; exact h)
      hfit_val) ?_
    rintro u₂ ⟨hu2_m, hu2_8, hu2_p⟩
    have hu2_3 : u₂.regs zS3 = ind := by
      have h1 := hu2_p zS3 (by decide) (by decide) (by decide) (by decide)
      have h2 := hu1_p zS3 (by decide) (by decide) (by decide)
      wram_simp [hss3] at h1 h2
      exact h1.trans h2
    wram_exec (disch := first | assumption | fits | omega) [hu2_8, hu2_3]
    refine ⟨by wram_simp [hu2_m, hu1_m], ?_⟩
    wram_simp
    simp only [domCoordKey, hbuI, hbwI, hredI, ↓reduceDIte, ← hfu_eq, ← hfw_eq, ← hind_eq, a]
    omega
  obtain ⟨y, he, hm, h8⟩ := hrun
  refine ⟨y, he, hm, h8, fun i hi => he.regs_eq ?_⟩
  simp only [buildCoordKeyRedCode, coordKeyDiffCode, decodeShiftCode, Code.Preserves, Op.bin,
    Op.dest, ne_eq, Option.some.injEq, Fin.ext_iff, zS6, zS7, zS8, zS9, zS10, zS11]
  rcases hi with h | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [zS1, zS2, zS3, zS4, zS14, zS15, zS16, zS17] at * <;> omega

private theorem exec_buildCoordKeyBlue {w bAB bBC bAC M b0 c pt bu bw t : ℕ}
    {I : ZeroTriangleInstance} {π : List ℕ} (s : Data 44) (ht : I.t = t)
    (hmat : MatrixMem I bAB bBC bAC M s.mem) (hge : t ≤ pt) (hlt : pt < 2 * t)
    (hbu_lt : bu < I.t) (hbw_lt : bw < I.t)
    (hbu_eq : bu = b0 + π.getD c 0) (hbw_eq : bw = b0 + π.getD (c + 1) 0)
    (hsT : s.regs zT = t) (hsBC : s.regs zBaseBC = bBC) (hsM : s.regs zM = M)
    (hs2M : s.regs zTwoM = 2 * M) (hs0 : s.regs zZero = 0) (hs1 : s.regs zOne = 1)
    (hs2 : s.regs zTwo = 2) (hss1 : s.regs zS1 = bu) (hss2 : s.regs zS2 = bw)
    (hss5 : s.regs zS5 = pt)
    (hfit_val : Fits w (8 * M + 4)) (hfit_addr : Fits w (bBC + t * t + 2 * t + 2)) :
    ∃ y, ExecWithin w buildCoordKeyBlueCode s y 28 ∧
      y.mem = s.mem ∧ y.regs zS8 = domCoordKey I M b0 π c pt ∧
      ∀ i : Fin 44, i.val < 26 ∨ i = zS1 ∨ i = zS2 ∨ i = zS3 ∨ i = zS4 ∨ i = zS14 ∨
        i = zS15 ∨ i = zS16 ∨ i = zS17 → y.regs i = s.regs i := by
  have hredI : ¬(pt < I.t) := by omega
  have hblI : pt - I.t < I.t := by omega
  have hbuI : b0 + π.getD c 0 < I.t := by omega
  have hbwI : b0 + π.getD (c + 1) 0 < I.t := by omega
  let b : Fin I.t := ⟨pt - I.t, hblI⟩
  let fu : Fin I.t := ⟨bu, hbu_lt⟩
  let fw : Fin I.t := ⟨bw, hbw_lt⟩
  have hfu_eq : fu = ⟨b0 + π.getD c 0, hbuI⟩ := Fin.ext hbu_eq
  have hfw_eq : fw = ⟨b0 + π.getD (c + 1) 0, hbwI⟩ := Fin.ext hbw_eq
  have hbt_lt1 : bw * t + (pt - t) < t * t := by
    have : bw + 1 ≤ t := by omega
    have : pt - t < t := by omega
    nlinarith
  have hbt_lt2 : bu * t + (pt - t) < t * t := by
    have : bu + 1 ≤ t := by omega
    have : pt - t < t := by omega
    nlinarith
  have hm_bc1 : s.mem (bBC + (bw * t + (pt - t))) = Signed.encode (I.wBC fw b) := by
    simpa [ht, b, fw] using hmat.bc fw b
  have hm_bc2 : s.mem (bBC + (bu * t + (pt - t))) = Signed.encode (I.wBC fu b) := by
    simpa [ht, b, fu] using hmat.bc fu b
  have hsh1_le := shiftSigned_le_two_mul (hmat.bound fw b).2.1
  have hsh2_le := shiftSigned_le_two_mul (hmat.bound fu b).2.1
  have hrun : ∃ y, ExecWithin w buildCoordKeyBlueCode s y 28 ∧
      y.mem = s.mem ∧ y.regs zS8 = domCoordKey I M b0 π c pt := by
    refine WP.exists_execWithin ?_
    unfold buildCoordKeyBlueCode
    wram_exec (disch := first | assumption | fits | omega) [hss5, hsT, hss2, hsBC, hm_bc1]
    refine WP.of_spec (exec_decodeShiftCode (r := 44) (w := w) (M := M)
      (src := zS7) (dst := zS8) (mag := zS9) (sgn := zS10)
      (zero := zZero) (two := zTwo) (regM := zM) (by decide)
      _ (by wram_simp) (hmat.bound fw b).2.1
      (by wram_simp [hs0]) (by wram_simp [hs2]) (by wram_simp [hsM])
      (hfit_val.of_le (by omega))) ?_
    rintro u₁ ⟨hu1_sh, hu1_m, hu1_p⟩
    obtain ⟨hu1_0, hu1_t2, hu1_M, _, hu1_BC, hu1_T, hu1_1, _, hu1_5, _⟩ :=
      regs_after_decodeShift_coordKey hu1_p
    wram_simp [hss1, hsT, hsBC, hs0, hs2, hsM] at hu1_1 hu1_T hu1_5 hu1_BC hu1_0 hu1_t2 hu1_M
    wram_exec (disch := first | assumption | fits | omega)
      [hu1_1, hu1_T, hu1_5, hu1_BC, hu1_m, hm_bc2]
    refine WP.of_spec (exec_coordKeyDiffCode _ (by wram_simp) (hmat.bound fu b).2.1
      (by wram_simp [hu1_sh]) hsh1_le (by wram_simp [hu1_0]) (by wram_simp [hu1_t2])
      (by wram_simp [hu1_M])
      (by have h := hu1_p zTwoM (by decide) (by decide) (by decide); wram_simp [hs2M] at h; exact h)
      hfit_val) ?_
    rintro u₂ ⟨hu2_m, hu2_8, hu2_p⟩
    have hu2_o : u₂.regs zOne = 1 := by
      have h1 := hu2_p zOne (by decide) (by decide) (by decide) (by decide)
      have h2 := hu1_p zOne (by decide) (by decide) (by decide)
      wram_simp [hs1] at h1 h2
      exact h1.trans h2
    wram_exec (disch := first | assumption | fits | omega) [hu2_8, hu2_o]
    refine ⟨by wram_simp [hu2_m, hu1_m], ?_⟩
    wram_simp
    simp only [domCoordKey, hbuI, hbwI, hredI, hblI, ↓reduceDIte, ← hfu_eq, ← hfw_eq, b]
    omega
  obtain ⟨y, he, hm, h8⟩ := hrun
  refine ⟨y, he, hm, h8, fun i hi => he.regs_eq ?_⟩
  simp only [buildCoordKeyBlueCode, coordKeyDiffCode, decodeShiftCode, Code.Preserves, Op.bin,
    Op.dest, ne_eq, Option.some.injEq, Fin.ext_iff, zS5, zS6, zS7, zS8, zS9, zS10, zS11]
  rcases hi with h | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [zS1, zS2, zS3, zS4, zS14, zS15, zS16, zS17] at * <;> omega

private theorem MatrixMem.of_modifies_ge {I : ZeroTriangleInstance}
    {bAB bBC bAC M base len : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hmat : MatrixMem I bAB bBC bAC M m₁)
    (hmod : Modifies (Block.mk base len).footprint m₁ m₂)
    (hdisj : bAB + I.t * I.t ≤ base ∧ bBC + I.t * I.t ≤ base ∧ bAC + I.t * I.t ≤ base) :
    MatrixMem I bAB bBC bAC M m₂ :=
  ⟨fun a b => by
    have := fin_mul_add_lt a b
    rw [Modifies.block_iff.mp hmod _ (by dsimp only; omega)]
    exact hmat.ab a b,
   fun b c => by
    have := fin_mul_add_lt b c
    rw [Modifies.block_iff.mp hmod _ (by dsimp only; omega)]
    exact hmat.bc b c,
   fun a c => by
    have := fin_mul_add_lt a c
    rw [Modifies.block_iff.mp hmod _ (by dsimp only; omega)]
    exact hmat.ac a c,
   hmat.bound⟩

private theorem exec_buildCoordKeyLoop {w bAB bBC bAC M work d t b0 c sz bu bw ind : ℕ}
    {I : ZeroTriangleInstance} {π pts : List ℕ}
    (x : Data 44) (ht : I.t = t) (hmat : MatrixMem I bAB bBC bAC M x.mem)
    (hbu_lt : bu < I.t) (hbw_lt : bw < I.t)
    (hbu_eq : bu = b0 + π.getD c 0) (hbw_eq : bw = b0 + π.getD (c + 1) 0)
    (hind_eq : ind = if π.getD (c + 1) 0 < π.getD c 0 then 1 else 0)
    (hpts_len : pts.length = sz) (hsz_le : sz ≤ 2 * t)
    (hpts_lt : ∀ p ∈ pts, p < 2 * t)
    (hpts_hold : Block.HoldsList (chanTmpPtsBase work d t) pts x.mem)
    (hdisj : bAB + t * t ≤ work ∧ bBC + t * t ≤ work ∧ bAC + t * t ≤ work)
    (hT : x.regs zT = t) (hAB : x.regs zBaseAB = bAB) (hBC : x.regs zBaseBC = bBC)
    (hM : x.regs zM = M) (h2M : x.regs zTwoM = 2 * M)
    (hzero : x.regs zZero = 0) (ho : x.regs zOne = 1) (htwo : x.regs zTwo = 2)
    (hK : x.regs zK = sz) (h14 : x.regs zS14 = chanKeyBase work d)
    (h16 : x.regs zS16 = chanTmpPtsBase work d t)
    (h1 : x.regs zS1 = bu) (h2 : x.regs zS2 = bw) (h3 : x.regs zS3 = ind) (h4 : x.regs zS4 = 0)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work d t + 2 * t + 4)) :
    let keyList := pts.map (domCoordKey I M b0 π c)
    ∃ y, ExecWithin w (.loop (.lt zS4 zK) (ram[
        zS5 ← zS16 + zS4; zS5 ← *zS5;
        if zS5 < zT then [ ⟪buildCoordKeyRedCode⟫ ] else [ ⟪buildCoordKeyBlueCode⟫ ];
        zS5 ← zS14 + zS4; *zS5 ← zS8;
        zS4 ← zS4 + zOne ])) x y (38 * sz + 2) ∧
      Modifies (Block.mk (chanKeyBase work d) sz).footprint x.mem y.mem ∧
      Block.HoldsList (chanKeyBase work d) keyList y.mem ∧
      ∀ i : Fin 44, i.val < 26 ∨ i = zS14 ∨ i = zS15 ∨ i = zS16 ∨ i = zS17 →
        y.regs i = x.regs i := by
  dsimp only
  let keyList := pts.map (domCoordKey I M b0 π c)
  have hfit_flat : Fits w (work + 2 * d + 6 * t + d * (2 * t) + 2 * t + 4) := hfit_addr
  have hfit_ab : Fits w (bAB + t * t + 2) := hfit_flat.of_le (by omega)
  have hfit_bc : Fits w (bBC + t * t + 2 * t + 2) := hfit_flat.of_le (by omega)
  let Keep (r : Fin 44) : Prop :=
    r.val < 26 ∨ r = zS1 ∨ r = zS2 ∨ r = zS3 ∨ r = zS14 ∨ r = zS16
  let P (j : ℕ) (s : Data 44) : Prop :=
    (∀ r : Fin 44, Keep r → s.regs r = x.regs r) ∧
    Modifies (Block.mk (chanKeyBase work d) sz).footprint x.mem s.mem ∧
    Block.HoldsList (chanKeyBase work d) (keyList.take j) s.mem
  obtain ⟨y, hy, ⟨_, hmod_y, hhold_y⟩, _⟩ := ExecWithin.loop_count (B := .standard) (w := w)
    (index := zS4) (limit := zK) (N := sz) (T := 36)
    (body := ram[
      zS5 ← zS16 + zS4; zS5 ← *zS5;
      if zS5 < zT then [ ⟪buildCoordKeyRedCode⟫ ] else [ ⟪buildCoordKeyBlueCode⟫ ];
      zS5 ← zS14 + zS4; *zS5 ← zS8;
      zS4 ← zS4 + zOne ]) P (fun _ hs => (hs.1 zK (by decide)).trans hK) (by
    intro s ⟨hsr, hmod, hhold⟩ hlt
    set j := s.regs zS4
    have hlt' : s.regs zS4 < sz := hlt
    have hj_pts : j < pts.length := by omega
    set pt := pts[j]'hj_pts
    have hpt_lt : pt < 2 * t := hpts_lt pt (List.getElem_mem hj_pts)
    have hmem_pt : s.mem (chanTmpPtsBase work d t + s.regs zS4) = pt := by
      rw [Modifies.block_iff.mp hmod (chanTmpPtsBase work d t + j)
        (by dsimp only [chanKeyBase, chanTmpPtsBase]; omega)]
      exact hpts_hold.get j hj_pts
    have hmat_s : MatrixMem I bAB bBC bAC M s.mem :=
      hmat.of_modifies_ge hmod (by subst ht; dsimp only [chanKeyBase]; omega)
    have hfit_kb : Fits w (chanKeyBase work d + s.regs zS4) :=
      hfit_flat.of_le (by dsimp only [chanKeyBase]; omega)
    have hfit_tp : Fits w (chanTmpPtsBase work d t + s.regs zS4) :=
      hfit_flat.of_le (by dsimp only [chanTmpPtsBase]; omega)
    have hne_Keep {r : Fin 44} (hr : Keep r) : r ≠ zS4 ∧ r ≠ zS5 := by
      rcases hr with h | rfl | rfl | rfl | rfl | rfl
      · exact ⟨ne_of_lt_26_le h (by decide), ne_of_lt_26_le h (by decide)⟩
      all_goals decide
    have hstore_next (u : Data 44) (hum : u.mem = s.mem)
        (hu8 : u.regs zS8 = domCoordKey I M b0 π c pt)
        (hup : ∀ i : Fin 44, i.val < 26 ∨ i = zS1 ∨ i = zS2 ∨ i = zS3 ∨ i = zS4 ∨ i = zS14 ∨
          i = zS15 ∨ i = zS16 ∨ i = zS17 →
          u.regs i = ((s.set zS5 (chanTmpPtsBase work d t + s.regs zS4)).set zS5 pt).regs i) :
        ∃ y, ExecWithin w (ram[ zS5 ← zS14 + zS4; *zS5 ← zS8; zS4 ← zS4 + zOne ]) u y 3 ∧
          P (j + 1) y ∧ y.regs zS4 = j + 1 := by
      have hu_r (r : Fin 44) (hr : Keep r ∨ r = zS4) : u.regs r = s.regs r := by
        have hne : r ≠ zS5 := hr.elim (fun h => (hne_Keep h).2) (fun h => h ▸ by decide)
        simpa only [Data.set_regs, Function.update_of_ne hne] using hup r (by tauto)
      wram_exec (disch := first | assumption | fits | omega)
        [(hu_r zS14 (by decide)).trans ((hsr zS14 (by decide)).trans h14),
         hu_r zS4 (by decide), hu8,
         (hu_r zOne (by decide)).trans ((hsr zOne (by decide)).trans ho)]
      refine ⟨⟨fun r hr => by
          simpa [Data.set_regs, hne_Keep hr] using (hu_r r (Or.inl hr)).trans (hsr r hr),
        by
          wram_simp [Data.write_mem, hum]
          exact modifies_update_of_mem hmod (by omega), ?_⟩, by wram_simp [j]⟩
      wram_simp [Data.write_mem, hum]
      have htk : keyList.take (j + 1) = keyList.take j ++ [domCoordKey I M b0 π c pt] := by
        rw [List.take_succ_eq_append_getElem (by simp [keyList, hj_pts])]
        simp [keyList, pt]
      rw [htk]
      simpa [List.length_take, keyList, hpts_len, Nat.min_eq_left (le_of_lt hlt)] using
        holdsList_append_singleton_update (v := domCoordKey I M b0 π c pt) hhold
    let ls {r : Fin 44} (hr : Keep r) {v} (hx : x.regs r = v) :
        ((s.set zS5 (chanTmpPtsBase work d t + s.regs zS4)).set zS5 pt).regs r = v := by
      simpa only [Data.set_regs, Function.update_of_ne (hne_Keep hr).2] using (hsr r hr).trans hx
    refine WP.exists_execWithin ?_
    wram_exec (disch := first | assumption | fits | omega)
      [(hsr zS16 (by decide)).trans h16, (hsr zT (by decide)).trans hT, hmem_pt]
    · exact WP.of_spec (exec_buildCoordKeyRed _ ht hmat_s hc hbu_lt hbw_lt hbu_eq hbw_eq hind_eq
        (ls (by decide) hT) (ls (by decide) hAB) (ls (by decide) hM) (ls (by decide) h2M)
        (ls (by decide) hzero) (ls (by decide) htwo) (ls (by decide) h1) (ls (by decide) h2)
        (ls (by decide) h3) (by wram_simp) hfit_val hfit_ab)
        fun u ⟨hum, hu8, hup⟩ => WP.of_spec (hstore_next u hum hu8 hup) fun y hy => ⟨by omega, hy⟩
    · exact WP.of_spec (exec_buildCoordKeyBlue _ ht hmat_s (Nat.le_of_not_lt hc) hpt_lt
        hbu_lt hbw_lt hbu_eq hbw_eq (ls (by decide) hT) (ls (by decide) hBC) (ls (by decide) hM)
        (ls (by decide) h2M) (ls (by decide) hzero) (ls (by decide) ho) (ls (by decide) htwo)
        (ls (by decide) h1) (ls (by decide) h2) (by wram_simp) hfit_val hfit_bc)
        fun u ⟨hum, hu8, hup⟩ => WP.of_spec (hstore_next u hum hu8 hup) fun y hy => ⟨by omega, hy⟩)
    (h4 ▸ Nat.zero_le sz)
    ⟨fun _ _ => rfl, Modifies.refl _ _, h4 ▸ fun q => Fin.elim0 q⟩
  rw [h4, Nat.sub_zero] at hy
  rw [List.take_of_length_le (by simp [keyList, hpts_len])] at hhold_y
  refine ⟨y, hy.mono (by omega), hmod_y, hhold_y, fun i hi => hy.regs_eq ?_⟩
  simp only [buildCoordKeyRedCode, buildCoordKeyBlueCode, coordKeyDiffCode, decodeShiftCode,
    Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq, reduceCtorEq, not_false_eq_true,
    true_and, Fin.ext_iff, zS4, zS5, zS6, zS7, zS8, zS9, zS10, zS11]
  rcases hi with h | rfl | rfl | rfl | rfl <;>
    simp only [zS14, zS15, zS16, zS17] at * <;> omega
private theorem exec_buildCoordKeysPreCode {w work d ds t b0 c : ℕ} {π : List ℕ} (x : Data 44)
    (hπ_hold : Block.HoldsList work π x.mem) (hπ_perm : π.Perm (List.range ds))
    (hb0_ds : b0 + ds ≤ t) (hds_le : ds ≤ d) (hc_lt : c + 1 < ds)
    (hT : x.regs zT = t) (hwork : x.regs zWork = work) (hD : x.regs zD = d)
    (hB0 : x.regs zB0 = b0) (ho : x.regs zOne = 1) (hCoord : x.regs zCoord = c)
    (hfit_val : Fits w 2) (hfit_addr : Fits w (chanStackBase work d t + 2 * t + 4)) :
    let u := π.getD c 0; let wv := π.getD (c + 1) 0
    ∃ u₀, ExecWithin w buildCoordKeysPreCode x u₀ 22 ∧
      u₀.mem = x.mem ∧ (∀ i : Fin 44, i.val < 26 → u₀.regs i = x.regs i) ∧
      u₀.regs zS14 = chanKeyBase work d ∧ u₀.regs zS15 = chanSortPermBase work d t ∧
      u₀.regs zS16 = chanTmpPtsBase work d t ∧
      u₀.regs zS17 = chanLevelBase work d t + c * (2 * t) ∧
      u₀.regs zS1 = b0 + u ∧ u₀.regs zS2 = b0 + wv ∧
      u₀.regs zS3 = (if wv < u then 1 else 0) ∧ u₀.regs zS4 = 0 := by
  dsimp only
  obtain ⟨hπ_len, hπ_lt⟩ := perm_range_getD_lt hπ_perm
  set u := π.getD c 0; set wv := π.getD (c + 1) 0; have hu_lt : u < ds := hπ_lt c (by omega)
  have hw_lt : wv < ds := hπ_lt (c + 1) hc_lt
  have hmem_u : x.mem (work + c) = u := by
    rw [hπ_hold.get c (by omega)]; simp [u, List.getD_eq_getElem?_getD, show c < π.length by omega]
  have hmem_w : x.mem (work + c + 1) = wv := by
    have : work + c + 1 = work + (c + 1) := by omega
    rw [this, hπ_hold.get (c + 1) (by omega)]
    simp [wv, List.getD_eq_getElem?_getD, show c + 1 < π.length by omega]
  have hfit_1 : Fits w 1 := hfit_val.of_le (by omega)
  have hc_le_d : c * (t + t) ≤ d * (2 * t) := by
    have h1 : c ≤ d := (by omega); have h2 : c * (t + t) = c * (2 * t) := by ring
    rw [h2]; exact Nat.mul_le_mul_right _ h1
  have hfit_2d : Fits w (d + d) := hfit_addr.of_le (by dsimp only [chanStackBase]; omega)
  have hfit_2t : Fits w (t + t) := hfit_addr.of_le (by dsimp only [chanStackBase]; omega)
  have hfit_kb : Fits w (chanKeyBase work d) :=
    hfit_addr.of_le (by dsimp only [chanKeyBase, chanStackBase]; omega)
  have hfit_sp : Fits w (chanSortPermBase work d t) :=
    hfit_addr.of_le (by dsimp only [chanSortPermBase, chanStackBase]; omega)
  have hfit_tp : Fits w (chanTmpPtsBase work d t) :=
    hfit_addr.of_le (by dsimp only [chanTmpPtsBase, chanStackBase]; omega)
  have hfit_lb : Fits w (chanLevelBase work d t) :=
    hfit_addr.of_le (by dsimp only [chanLevelBase, chanStackBase]; omega)
  have hfit_c2t : Fits w (c * (t + t)) := hfit_addr.of_le (by dsimp only [chanStackBase]; omega)
  have hfit_lc : Fits w (chanLevelBase work d t + c * (t + t)) :=
    hfit_addr.of_le (by dsimp only [chanLevelBase, chanStackBase]; omega)
  have hfit_wc : Fits w (work + c) := hfit_addr.of_le (by dsimp only [chanStackBase]; omega)
  have hfit_wc1 : Fits w (work + c + 1) := hfit_addr.of_le (by dsimp only [chanStackBase]; omega)
  have hfit_bu : Fits w (b0 + u) := hfit_addr.of_le (by dsimp only [chanStackBase]; omega)
  have hfit_bw : Fits w (b0 + wv) := hfit_addr.of_le (by dsimp only [chanStackBase]; omega)
  have hkb_eq : work + (d + d) = chanKeyBase work d := by dsimp only [chanKeyBase]; omega
  have hsp_eq : chanKeyBase work d + (t + t) = chanSortPermBase work d t := by
    dsimp only [chanKeyBase, chanSortPermBase]; omega
  have htp_eq : chanSortPermBase work d t + (t + t) = chanTmpPtsBase work d t := by
    dsimp only [chanSortPermBase, chanTmpPtsBase]; omega
  have hlb_eq : chanTmpPtsBase work d t + (t + t) = chanLevelBase work d t := by
    dsimp only [chanTmpPtsBase, chanLevelBase]; omega
  have hc2_eq : c * (t + t) = c * (2 * t) := by ring
  have hrun : ∃ u₀, ExecWithin w buildCoordKeysPreCode x u₀ 22 ∧
      u₀.mem = x.mem ∧ u₀.regs zS14 = chanKeyBase work d ∧
      u₀.regs zS15 = chanSortPermBase work d t ∧ u₀.regs zS16 = chanTmpPtsBase work d t ∧
      u₀.regs zS17 = chanLevelBase work d t + c * (2 * t) ∧
      u₀.regs zS1 = b0 + u ∧ u₀.regs zS2 = b0 + wv ∧
      u₀.regs zS3 = (if wv < u then 1 else 0) ∧ u₀.regs zS4 = 0 := by
    by_cases hwu : wv < u
    · wram_exec [buildCoordKeysPreCode, hD, hwork, hT, hCoord, ho, hB0, hmem_u, hmem_w, hwu,
      hfit_1, hfit_2d, hfit_2t, hkb_eq, hsp_eq, htp_eq, hlb_eq, hfit_kb, hfit_sp, hfit_tp,
      hfit_lb, hfit_c2t, hfit_lc, hfit_wc, hfit_wc1, hfit_bu, hfit_bw]
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hc2_eq],
        by wram_simp, by wram_simp, by wram_simp [hwu], by wram_simp⟩
    · wram_exec [buildCoordKeysPreCode, hD, hwork, hT, hCoord, ho, hB0, hmem_u, hmem_w, hwu,
      hfit_1, hfit_2d, hfit_2t, hkb_eq, hsp_eq, htp_eq, hlb_eq, hfit_kb, hfit_sp, hfit_tp,
      hfit_lb, hfit_c2t, hfit_lc, hfit_wc, hfit_wc1, hfit_bu, hfit_bw]
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hc2_eq],
        by wram_simp, by wram_simp, by wram_simp [hwu], by wram_simp⟩
  obtain ⟨u₀, he, hm, h14, h15, h16, h17, h1, h2, h3, h4⟩ := hrun
  refine ⟨u₀, he, hm, fun i hi => he.regs_eq ?_, h14, h15, h16, h17, h1, h2, h3, h4⟩
  simp only [buildCoordKeysPreCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    Fin.ext_iff, zS0, zS1, zS2, zS3, zS4, zS14, zS15, zS16, zS17]
  omega
private theorem exec_scatterPermLoop {w spBase tpBase dstBase sz : ℕ}
    {perm pts : List ℕ} (x : Data 44)
    (hperm_perm : perm.Perm (List.range sz)) (hpts_len : pts.length = sz)
    (hperm_hold : Block.HoldsList spBase perm x.mem)
    (hpts_hold : Block.HoldsList tpBase pts x.mem)
    (hdisj_sp : spBase + sz ≤ dstBase) (hdisj_tp : tpBase + sz ≤ dstBase)
    (hK : x.regs zK = sz) (ho : x.regs zOne = 1)
    (h15 : x.regs zS15 = spBase) (h16 : x.regs zS16 = tpBase) (h17 : x.regs zS17 = dstBase)
    (hfit : Fits w (dstBase + sz + 1)) :
    ∃ y, ExecWithin w scatterPermLoop x y (9 * sz + 3) ∧
      Modifies (Block.mk dstBase sz).footprint x.mem y.mem ∧
      Block.HoldsList dstBase (perm.map fun idx => pts.getD idx 0) y.mem := by
  obtain ⟨hperm_len, hperm_lt⟩ := perm_range_getD_lt hperm_perm
  let sortedPts := perm.map fun idx => pts.getD idx 0
  let Psc (j : ℕ) (s : Data 44) : Prop :=
    s.regs zK = sz ∧ s.regs zOne = 1 ∧ s.regs zS15 = spBase ∧
    s.regs zS16 = tpBase ∧ s.regs zS17 = dstBase ∧
    Modifies (Block.mk dstBase sz).footprint x.mem s.mem ∧
    Block.HoldsList dstBase (sortedPts.take j) s.mem
  refine WP.exists_execWithin ?_
  unfold scatterPermLoop
  wram_exec
  refine WP.of_spec (ExecWithin.loop_count (index := zS4) (limit := zK) (N := sz) (T := 7) Psc
    (fun _ hs => hs.1) (by
      intro s ⟨hsK, hso, hs15, hs16, hs17, hmod, hhold⟩ hlt
      set j := s.regs zS4
      have hpj_lt : perm.getD j 0 < sz := hperm_lt j hlt
      have hmem_p : s.mem (spBase + s.regs zS4) = perm.getD j 0 := by
        rw [Modifies.block_iff.mp hmod _ (by dsimp only; omega)]
        exact holdsList_getD hperm_hold (by omega)
      have hmem_pt : s.mem (tpBase + perm.getD j 0) = pts.getD (perm.getD j 0) 0 := by
        rw [Modifies.block_iff.mp hmod _ (by dsimp only; omega)]
        exact holdsList_getD hpts_hold (by omega)
      wram_exec (disch := first | assumption | fits | omega)
        [hs15, hs16, hs17, hso, hmem_p, hmem_pt]
      refine ⟨⟨by wram_simp [hsK], by wram_simp [hso], by wram_simp [hs15],
        by wram_simp [hs16], by wram_simp [hs17],
        by wram_simp [Data.write_mem]; exact modifies_update_of_mem hmod (by omega), ?_⟩,
        by wram_simp; rfl⟩
      wram_simp [Data.write_mem]
      have htk : sortedPts.take (j + 1) = sortedPts.take j ++ [pts.getD (perm.getD j 0) 0] := by
        rw [List.take_succ_eq_append_getElem (by simp [sortedPts, hperm_len, hlt])]
        simp [sortedPts, List.getD_eq_getElem?_getD, show j < perm.length by omega]
      rw [htk]
      simpa [List.length_take, sortedPts, hperm_len, Nat.min_eq_left (le_of_lt hlt)] using
        holdsList_append_singleton_update (v := pts.getD (perm.getD j 0) 0) hhold)
    (by wram_simp; exact Nat.zero_le sz)
    ⟨by wram_simp [hK], by wram_simp [ho], by wram_simp [h15], by wram_simp [h16],
     by wram_simp [h17], Modifies.refl _ _, fun q => Fin.elim0 q⟩) ?_
  rintro y ⟨⟨_, _, _, _, _, hmod, hhold⟩, _⟩
  rw [List.take_of_length_le (by simp [sortedPts, hperm_len])] at hhold
  exact ⟨by wram_simp; omega, hmod, hhold⟩

private theorem exec_buildCoordKeysAndSortCode {w bAB bBC bAC M work d ds t b0 c sz : ℕ}
    {I : ZeroTriangleInstance} {π pts : List ℕ}
    (x : Data 44) (ht : I.t = t) (hmat : MatrixMem I bAB bBC bAC M x.mem)
    (hπ_hold : Block.HoldsList work π x.mem) (hπ_perm : π.Perm (List.range ds))
    (hb0_ds : b0 + ds ≤ t) (hds_le : ds ≤ d) (hc_lt : c + 1 < ds)
    (hpts_len : pts.length = sz) (hsz_le : sz ≤ 2 * t) (hpts_lt : ∀ p ∈ pts, p < 2 * t)
    (hpts_hold : Block.HoldsList (chanTmpPtsBase work d t) pts x.mem)
    (hdisj : bAB + t * t ≤ work ∧ bBC + t * t ≤ work ∧ bAC + t * t ≤ work)
    (hT : x.regs zT = t) (hAB : x.regs zBaseAB = bAB) (hBC : x.regs zBaseBC = bBC)
    (hM : x.regs zM = M) (h2M : x.regs zTwoM = 2 * M)
    (hwork : x.regs zWork = work) (hD : x.regs zD = d) (hB0 : x.regs zB0 = b0)
    (hzero : x.regs zZero = 0) (ho : x.regs zOne = 1) (htwo : x.regs zTwo = 2)
    (hCoord : x.regs zCoord = c) (hK : x.regs zK = sz)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work d t + 2 * t + 4)) :
    ∃ y, ExecWithin w buildCoordKeysAndSortCode x y (90 * sz * (Nat.log 2 sz + 1) + 47 * sz + 56) ∧
      ∃ sortedPts : List ℕ,
        Modifies ((Block.mk (chanKeyBase work d) (4 * t)).footprint ∪
          (Block.mk (chanLevelBase work d t + c * (2 * t)) sz).footprint) x.mem y.mem ∧
        Block.HoldsList (chanLevelBase work d t + c * (2 * t)) sortedPts y.mem ∧
        sortedPts.Perm pts ∧
        sortedPts.Pairwise (fun p q => domCoordKey I M b0 π c p ≤ domCoordKey I M b0 π c q) ∧
        ∀ i : Fin 44, i.val < 26 → y.regs i = x.regs i := by
  obtain ⟨_, hπ_lt⟩ := perm_range_getD_lt hπ_perm
  obtain ⟨u₀, hu0_ex, hu0_m, hu0_r, hu0_14, hu0_15, hu0_16, hu0_17, hu0_1, hu0_2, hu0_3, hu0_4⟩ :=
    exec_buildCoordKeysPreCode x hπ_hold hπ_perm hb0_ds hds_le hc_lt hT hwork hD hB0 ho hCoord
      (hfit_val.of_le (by omega)) hfit_addr
  have hu_lt : π.getD c 0 < ds := hπ_lt c (by omega)
  have hw_lt : π.getD (c + 1) 0 < ds := hπ_lt (c + 1) hc_lt
  let l0 {r : Fin 44} (hr : r.val < 26) {v} (hx : x.regs r = v) := (hu0_r r hr).trans hx
  obtain ⟨u₁, hu1_ex, hu1_mod, hu1_keys, hu1_pres⟩ := exec_buildCoordKeyLoop u₀ ht
    (hu0_m ▸ hmat) (by omega) (by omega) rfl rfl rfl hpts_len hsz_le hpts_lt (hu0_m ▸ hpts_hold)
    hdisj (l0 (by decide) hT) (l0 (by decide) hAB) (l0 (by decide) hBC) (l0 (by decide) hM)
    (l0 (by decide) h2M) (l0 (by decide) hzero) (l0 (by decide) ho) (l0 (by decide) htwo)
    (l0 (by decide) hK) hu0_14 hu0_16 hu0_1 hu0_2 hu0_3 hu0_4 hfit_val hfit_addr
  set u₁' := ((u₁.set zS0 sz).set zS1 (chanKeyBase work d)).set zS2 (chanSortPermBase work d t)
  have hprep_hs : ExecWithin (B := .standard) w
      (ram[ zS0 ← zK; zS1 ← zS14; zS2 ← zS15 ]) u₁ u₁' 3 := by
    wram_exec [(hu1_pres zK (by decide)).trans (l0 (by decide) hK),
      (hu1_pres zS14 (by decide)).trans hu0_14, (hu1_pres zS15 (by decide)).trans hu0_15]
  let keyList := pts.map (domCoordKey I M b0 π c)
  have hkeyList_len : keyList.length = sz := by simp [keyList, hpts_len]
  obtain ⟨u₂, hu2_ex, ⟨perm, hu2_mod, hu2_hold, hu2_perm, hu2_pw, _, _, _⟩, hu2_frame⟩ :=
    ExecWithin.rename_post hsMap_injective (exec_heapSortPermCode (w := w)
      (kb := chanKeyBase work d) (pb := chanSortPermBase work d t) keyList (u₁'.comap hsMap)
      (by wram_simp [Data.comap, Function.comp_apply, hLen, u₁', hkeyList_len, hsMap])
      (by wram_simp [Data.comap, Function.comp_apply, hKey, u₁', hsMap])
      (by wram_simp [Data.comap, Function.comp_apply, hPerm, u₁', hsMap]) hu1_keys
      (Or.inl (by dsimp only [chanKeyBase, chanSortPermBase]; omega))
      (hfit_addr.of_le (by dsimp only [chanKeyBase, chanSortPermBase, chanStackBase]; omega)))
  have hu2_r (r : Fin 44) (hr : r.val < 26 ∨ 40 ≤ r.val) : u₂.regs r = u₁.regs r := by
    have h1 := hu2_frame r fun q heq => by
      have := congrArg Fin.val heq
      dsimp only [hsMap] at this
      omega
    have hne (s : Fin 44) (hs : 26 ≤ s.val ∧ s.val < 40) : r ≠ s := fun e => by
      subst e
      omega
    simpa [u₁', hne zS0 (by decide), hne zS1 (by decide), hne zS2 (by decide)] using h1
  have hu2_mod' : Modifies (Block.mk (chanSortPermBase work d t) sz).footprint u₁.mem u₂.mem :=
    hkeyList_len ▸ hu2_mod
  have hu2_pts : Block.HoldsList (chanTmpPtsBase work d t) pts u₂.mem := fun q => by
    have hql : q.val < sz := hpts_len ▸ q.isLt
    change u₂.mem (chanTmpPtsBase work d t + q.val) = pts[q.val]
    rw [Modifies.block_iff.mp hu2_mod' _ (by dsimp only [chanSortPermBase, chanTmpPtsBase]; omega),
      Modifies.block_iff.mp hu1_mod _ (by dsimp only [chanKeyBase, chanTmpPtsBase]; omega), hu0_m]
    exact hpts_hold q
  have hc_le : c * (2 * t) + sz ≤ d * (2 * t) :=
    (Nat.add_le_add_left hsz_le _).trans
      ((Nat.succ_mul c (2 * t)).symm ▸ Nat.mul_le_mul_right (2 * t) (by omega))
  obtain ⟨y, hy_sc, hy_mod, hy_hold⟩ := exec_scatterPermLoop u₂ (hkeyList_len ▸ hu2_perm) hpts_len
    hu2_hold hu2_pts (by dsimp only [chanSortPermBase, chanLevelBase]; omega)
    (by dsimp only [chanTmpPtsBase, chanLevelBase]; omega)
    ((hu2_r zK (by decide)).trans ((hu1_pres zK (by decide)).trans (l0 (by decide) hK)))
    ((hu2_r zOne (by decide)).trans ((hu1_pres zOne (by decide)).trans (l0 (by decide) ho)))
    ((hu2_r zS15 (by decide)).trans ((hu1_pres zS15 (by decide)).trans hu0_15))
    ((hu2_r zS16 (by decide)).trans ((hu1_pres zS16 (by decide)).trans hu0_16))
    ((hu2_r zS17 (by decide)).trans ((hu1_pres zS17 (by decide)).trans hu0_17))
    (hfit_addr.of_le (by dsimp only [chanLevelBase, chanStackBase]; omega))
  have hfull : ExecWithin w buildCoordKeysAndSortCode x y
      (90 * sz * (Nat.log 2 sz + 1) + 47 * sz + 56) :=
    (hu0_ex.seq (hu1_ex.seq (execWithin_append hprep_hs (hu2_ex.seq hy_sc)))).mono
      (by rw [hkeyList_len]; omega)
  let sortedPts := perm.map fun idx => pts.getD idx 0
  have hrange_map : (List.range sz).map (fun idx => pts.getD idx 0) = pts :=
    List.ext_getElem (by simp [hpts_len]) fun j hj _ => by
      have hj' : j < pts.length := by simpa [hpts_len] using hj
      simp [List.getD_eq_getElem?_getD, hj']
  have hsorted_perm : sortedPts.Perm pts := hrange_map ▸ List.Perm.map _ (hkeyList_len ▸ hu2_perm)
  have hsorted_pw : sortedPts.Pairwise (fun p q =>
      domCoordKey I M b0 π c p ≤ domCoordKey I M b0 π c q) :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {a b} ha hb hle => by
      have ha_lt : a < sz := by simpa [hkeyList_len] using hu2_perm.subset ha
      have hb_lt : b < sz := by simpa [hkeyList_len] using hu2_perm.subset hb
      simpa [keyList, List.getD_eq_getElem?_getD, show a < pts.length by omega,
        show b < pts.length by omega] using hle) hu2_pw)
  refine ⟨y, hfull, sortedPts, fun addr haddr => ?_, hy_hold, hsorted_perm, hsorted_pw,
    fun i hi => hfull.regs_eq ?_⟩
  · simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, not_or, chanKeyBase,
      chanLevelBase] at haddr
    exact (Modifies.block_iff.mp hy_mod addr (by dsimp only [chanLevelBase]; omega)).trans
      ((Modifies.block_iff.mp hu2_mod' addr (by dsimp only [chanSortPermBase]; omega)).trans
        ((Modifies.block_iff.mp hu1_mod addr (by dsimp only [chanKeyBase]; omega)).trans
          (congrFun hu0_m addr)))
  · have hpres_hs : (heapSortPermCode.rename hsMap).Preserves i :=
      Code.preserves_rename_of_forall_ne heapSortPermCode hsMap i fun j heq => by
        have := congrArg Fin.val heq
        dsimp only [hsMap] at this
        omega
    simp only [buildCoordKeysAndSortCode, buildCoordKeysPreCode, buildCoordKeyRedCode,
      buildCoordKeyBlueCode, coordKeyDiffCode, scatterPermLoop, decodeShiftCode, Code.Preserves,
      Op.bin, Op.dest, ne_eq, Option.some.injEq, reduceCtorEq, not_false_eq_true, true_and,
      hpres_hs, Fin.ext_iff, zS0, zS1, zS2, zS3, zS4, zS5, zS6, zS7, zS8, zS9, zS10, zS11, zS14,
      zS15, zS16, zS17]
    omega

/-! ### Chan Dominance DFS Potential, Subroutines, and Stack-Machine Proof -/
private def domPot : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | rem + 1, lvl + 1 => 1 + domPot (rem + 1) lvl + domPot rem (lvl + 1)
private theorem domPot_mono_right {rem lvl₁ lvl₂ : ℕ} (h : lvl₁ ≤ lvl₂) :
    domPot rem lvl₁ ≤ domPot rem lvl₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    cases rem with
    | zero => simp [domPot]
    | succ r => exact ih.trans (by simp only [domPot]; omega)
private theorem domPot_add_one_le_choose : ∀ rem lvl : ℕ,
    domPot rem lvl + 1 ≤ Nat.choose (rem + lvl + 1) rem
  | 0, lvl => by simp [domPot]
  | rem + 1, 0 => by simp [domPot, Nat.choose_succ_self_right]
  | rem + 1, lvl + 1 => by
    have h1 := domPot_add_one_le_choose (rem + 1) lvl
    have h2 := domPot_add_one_le_choose rem (lvl + 1)
    have hpas : Nat.choose (rem + 1 + (lvl + 1) + 1) (rem + 1) =
        Nat.choose (rem + lvl + 2) rem + Nat.choose (rem + lvl + 2) (rem + 1) := by
      rw [show rem + 1 + (lvl + 1) + 1 = (rem + lvl + 2) + 1 by omega, Nat.choose_succ_succ]
    have heq1 : rem + 1 + lvl + 1 = rem + lvl + 2 := by omega
    have heq2 : rem + (lvl + 1) + 1 = rem + lvl + 2 := by omega
    rw [heq1] at h1; rw [heq2] at h2; simp only [domPot]; omega
private theorem domPot_add_one_le_chan {rem lvl L : ℕ} (hrem : rem ≤ L + 1) (hlvl : lvl ≤ L) :
    domPot rem lvl + 1 ≤ (L + 2) ^ rem * 2 ^ rem := by
  calc domPot rem lvl + 1
      ≤ Nat.choose (rem + lvl + 1) rem := domPot_add_one_le_choose rem lvl
    _ ≤ (rem + lvl + 1) ^ rem := Nat.choose_le_pow _ _
    _ ≤ (2 * (L + 2)) ^ rem := Nat.pow_le_pow_left (by omega) rem
    _ = (L + 2) ^ rem * 2 ^ rem := by rw [Nat.mul_pow, Nat.mul_comm]
private def domDfsFilterLoop (keepRed : Bool) (rLim : Fin 44) : Code .standard 44 := ram[
  while zI < rLim do [
    zS3 ← zS17 + zI;
    zS4 ← *zS3;
    if zS4 < zT then [
      ⟪if keepRed then ram[ zS5 ← zS16 + zK; *zS5 ← zS4; zK ← zK + zOne ] else ram[ zS0 ← zS0 ]⟫ ]
    else [
      ⟪if keepRed then ram[ zS0 ← zS0 ] else ram[ zS5 ← zS16 + zK; *zS5 ← zS4; zK ← zK + zOne ]⟫ ];
    zI ← zI + zOne ] ]

private def domDfsCollectCode : Code .standard 44 := ram[
  zS0 ← zD + zD;
  zS1 ← zT + zT;
  zS16 ← zWork + zS0;
  zS16 ← zS16 + zS1;
  zS16 ← zS16 + zS1;
  zS17 ← zS16 + zS1;
  zS2 ← zCoord * zS1;
  zS17 ← zS17 + zS2;
  zK ← #0;
  zI ← zL;
  ⟪domDfsFilterLoop true zMid⟫;
  zJ ← zK;
  zI ← zMid;
  ⟪domDfsFilterLoop false zR⟫ ]

private theorem chanStackBase_fits_parts {w n : ℕ} (work d t : ℕ)
    (hfit : Fits w n) (hle : chanStackBase work d t ≤ n) :
    Fits w (d + d) ∧ Fits w (t + t) ∧ Fits w (work + (d + d)) ∧
    Fits w (work + (d + d) + (t + t)) ∧ Fits w (work + (d + d) + (t + t) + (t + t)) ∧
    Fits w (work + (d + d) + (t + t) + (t + t) + (t + t)) ∧
    Fits w (chanTmpPtsBase work d t) ∧ Fits w (chanLevelBase work d t) ∧ Fits w (d * (t + t)) ∧
    work + (d + d) + (t + t) + (t + t) = chanTmpPtsBase work d t ∧
    chanTmpPtsBase work d t + (t + t) = chanLevelBase work d t ∧
    work + (d + d) + (t + t) + (t + t) + (t + t) + d * (t + t) = chanStackBase work d t := by
  have hfit' : Fits w (chanStackBase work d t) := hfit.of_le hle
  have hd2t : d * (t + t) = d * (2 * t) := by ring
  refine ⟨hfit'.of_le (by dsimp only [chanStackBase]; omega),
    hfit'.of_le (by dsimp only [chanStackBase]; omega),
    hfit'.of_le (by dsimp only [chanStackBase]; omega),
    hfit'.of_le (by dsimp only [chanStackBase]; omega),
    hfit'.of_le (by dsimp only [chanStackBase]; omega),
    hfit'.of_le (by dsimp only [chanStackBase]; omega),
    hfit'.of_le (by dsimp only [chanTmpPtsBase, chanStackBase]; omega),
    hfit'.of_le (by dsimp only [chanLevelBase, chanStackBase]; omega),
    hfit'.of_le (by dsimp only [chanStackBase]; rw [hd2t]; omega),
    by dsimp only [chanTmpPtsBase]; omega,
    by dsimp only [chanTmpPtsBase, chanLevelBase]; omega,
    by dsimp only [chanStackBase]; rw [hd2t]; omega⟩
private theorem exec_domDfsFilterLoop {w t tmpBase lvlBase start lim : ℕ}
    {keepRed : Bool} {rLim : Fin 44} {src pref : List ℕ} (x : Data 44)
    (hrLim : rLim = zMid ∨ rLim = zR) (hord : start ≤ lim) (hlim : lim ≤ 2 * t)
    (hsrc_len : src.length = lim - start) (hpref_le : pref.length + src.length ≤ 2 * t)
    (hdisj : tmpBase + 2 * t ≤ lvlBase)
    (hsrc : Block.HoldsList (lvlBase + start) src x.mem)
    (hpref : Block.HoldsList tmpBase pref x.mem)
    (hT : x.regs zT = t) (ho : x.regs zOne = 1) (hI : x.regs zI = start)
    (hLim : x.regs rLim = lim) (hK : x.regs zK = pref.length)
    (h16 : x.regs zS16 = tmpBase) (h17 : x.regs zS17 = lvlBase)
    (hfit : Fits w (lvlBase + 2 * t + 2)) :
    let pred : ℕ → Bool := fun p => if keepRed then decide (p < t) else !decide (p < t)
    let out := pref ++ src.filter pred
    ∃ y, ExecWithin w (domDfsFilterLoop keepRed rLim) x y (12 * (lim - start) + 2) ∧
      Modifies (Block.mk tmpBase (2 * t)).footprint x.mem y.mem ∧
      Block.HoldsList tmpBase out y.mem ∧
      y.regs zK = out.length ∧
      ∀ i : Fin 44, i.val < 26 ∨ i = zS16 ∨ i = zS17 → i ≠ zI → i ≠ zK → y.regs i = x.regs i := by
  dsimp only
  let pred : ℕ → Bool := fun p => if keepRed then decide (p < t) else !decide (p < t)
  have hne_lim : rLim ≠ zI ∧ rLim ≠ zK ∧ rLim ≠ zS0 ∧ rLim ≠ zS3 ∧ rLim ≠ zS4 ∧ rLim ≠ zS5 := by
    rcases hrLim with rfl | rfl <;> decide
  let P (k : ℕ) (s : Data 44) : Prop :=
    let cur := pref ++ (src.take (k - start)).filter pred
    start ≤ k ∧ s.regs zT = t ∧ s.regs zOne = 1 ∧ s.regs rLim = lim ∧
    s.regs zS16 = tmpBase ∧ s.regs zS17 = lvlBase ∧ s.regs zK = cur.length ∧
    Modifies (Block.mk tmpBase (2 * t)).footprint x.mem s.mem ∧
    Block.HoldsList tmpBase cur s.mem
  obtain ⟨y, hy, ⟨_, _, _, _, _, _, hKy, hmod, hhold⟩, _⟩ :=
    ExecWithin.loop_count (B := .standard) (w := w) (index := zI) (limit := rLim) (N := lim)
      (T := 10) (body := ram[
        zS3 ← zS17 + zI; zS4 ← *zS3;
        if zS4 < zT then [
          ⟪if keepRed then ram[ zS5 ← zS16 + zK; *zS5 ← zS4; zK ← zK + zOne ]
           else ram[ zS0 ← zS0 ]⟫ ]
        else [
          ⟪if keepRed then ram[ zS0 ← zS0 ]
           else ram[ zS5 ← zS16 + zK; *zS5 ← zS4; zK ← zK + zOne ]⟫ ];
        zI ← zI + zOne ]) P (fun _ hs => hs.2.2.2.1) (by
      intro s ⟨hsk, hsT, hso, hsLim, hs16, hs17, hsK, hmod, hhold⟩ hlt
      set k := s.regs zI
      set cur := pref ++ (src.take (k - start)).filter pred
      have hcur_len : cur.length < 2 * t := by
        have := (List.length_filter_le pred (src.take (k - start))).trans (List.length_take_le _ _)
        simp only [cur, List.length_append]
        omega
      have hk_sub : k - start < src.length := by omega
      set elem := src[k - start]'hk_sub
      have hmem_pt : s.mem (lvlBase + s.regs zI) = elem := by
        rw [Modifies.block_iff.mp hmod _ (by dsimp only; omega),
          show lvlBase + s.regs zI = lvlBase + start + (k - start) by omega]
        exact hsrc.get (k - start) hk_sub
      have htake_succ : src.take (k + 1 - start) = src.take (k - start) ++ [elem] := by
        rw [show k + 1 - start = (k - start) + 1 by omega, List.take_succ_eq_append_getElem hk_sub]
      have hstep_app (hpr : pred elem = true) :
          WP w (ram[ zS5 ← zS16 + zK; *zS5 ← zS4; zK ← zK + zOne ] : Code .standard 44)
              ((s.set zS3 (lvlBase + k)).set zS4 elem)
            fun u t => t ≤ 3 ∧ u.regs zI = k ∧ u.regs zOne = 1 ∧ P (k + 1) (u.set zI (k + 1)) := by
        wram_exec (disch := first | assumption | fits | omega) [hs16, hsK, hso]
        have hcur' : pref ++ (src.take (k + 1 - start)).filter pred = cur ++ [elem] := by
          simp [cur, htake_succ, hpr, List.append_assoc]
        exact ⟨by wram_simp [k], by wram_simp [hso], by omega, by wram_simp [hsT],
          by wram_simp [hso],
          by wram_simp [hne_lim.1, hne_lim.2.1, hne_lim.2.2.2.1, hne_lim.2.2.2.2.1,
            hne_lim.2.2.2.2.2, hsLim],
          by wram_simp [hs16], by wram_simp [hs17],
          by wram_simp [hcur', List.length_append, List.length_singleton],
          by wram_simp [Data.write_mem]; exact modifies_update_of_mem hmod (by omega),
          by wram_simp [Data.write_mem, hcur']; exact holdsList_append_singleton_update hhold⟩
      have hstep_skip (hpr : pred elem = false) :
          WP w (ram[ zS0 ← zS0 ] : Code .standard 44) ((s.set zS3 (lvlBase + k)).set zS4 elem)
            fun u t => t ≤ 3 ∧ u.regs zI = k ∧ u.regs zOne = 1 ∧ P (k + 1) (u.set zI (k + 1)) := by
        wram_exec
        have hcur' : pref ++ (src.take (k + 1 - start)).filter pred = cur := by
          simp [cur, htake_succ, hpr]
        exact ⟨by wram_simp [k], by wram_simp [hso], by omega, by wram_simp [hsT],
          by wram_simp [hso],
          by wram_simp [hne_lim.1, hne_lim.2.2.1, hne_lim.2.2.2.1, hne_lim.2.2.2.2.1, hsLim],
          by wram_simp [hs16], by wram_simp [hs17], by wram_simp [hsK, hcur'], hmod,
          hcur'.symm ▸ hhold⟩
      have htail {c : Code .standard 44} {d : ℕ} (hd : d ≤ 2)
          (h : WP w c ((s.set zS3 (lvlBase + k)).set zS4 elem) fun u t =>
            t ≤ 3 ∧ u.regs zI = k ∧ u.regs zOne = 1 ∧ P (k + 1) (u.set zI (k + 1))) :
          WP w c ((s.set zS3 (lvlBase + k)).set zS4 elem) fun y T =>
            WP w (.op (.bin .add zI zI zOne)) y fun z T₂ =>
              T₂ + (T + d) + 1 + 1 ≤ 10 ∧ P (k + 1) z ∧ z.regs zI = k + 1 :=
        WP.mono h fun u _ ⟨ht, hi, h1, hP⟩ => by
          wram_exec (disch := first | assumption | fits | omega) [hi, h1]
          exact ⟨hP, by wram_simp⟩
      refine WP.exists_execWithin ?_
      wram_exec (disch := first | assumption | fits | omega) [hs17, hsT, hmem_pt]
      · cases keepRed
        · exact htail (by omega) (hstep_skip (by simp [pred, hc]))
        · exact htail (by omega) (hstep_app (by simp [pred, hc]))
      · cases keepRed
        · exact htail (by omega) (hstep_app (by simp [pred, hc]))
        · exact htail (by omega) (hstep_skip (by simp [pred, hc])))
      (hI ▸ hord)
      ⟨hI ▸ le_rfl, hT, ho, hLim, h16, h17, by simp [hI, hK], Modifies.refl _ _,
       by simpa [hI] using hpref⟩
  rw [hI] at hy
  rw [List.take_of_length_le (by omega)] at hKy hhold
  refine ⟨y, hy.mono (by omega), hmod, hhold, hKy, fun i hi hneI hneK => hy.regs_eq ?_⟩
  cases keepRed <;>
    (simp only [Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
      reduceCtorEq, not_false_eq_true, true_and, ↓reduceIte, Bool.false_eq_true, Fin.ext_iff,
      zS0, zS3, zS4, zS5, zI, zK]
     rcases hi with h | rfl | rfl
     · have : i.val ≠ 23 := fun e => hneI (Fin.ext e)
       have : i.val ≠ 25 := fun e => hneK (Fin.ext e)
       omega
     all_goals simp only [zS16, zS17]; omega)

private theorem exec_domDfsCollectCode {w work d t c l mid r : ℕ} {pts : List ℕ} (x : Data 44)
    (hpts_len : pts.length = r - l) (hord : l ≤ mid) (hord2 : mid ≤ r) (hr : r ≤ 2 * t)
    (hc : c < d) (hpts : Block.HoldsList (chanLevelBase work d t + c * (2 * t) + l) pts x.mem)
    (hT : x.regs zT = t) (hwork : x.regs zWork = work) (hD : x.regs zD = d)
    (ho : x.regs zOne = 1) (hC : x.regs zCoord = c) (hL : x.regs zL = l)
    (hMid : x.regs zMid = mid) (hR : x.regs zR = r)
    (hfit : Fits w (chanStackBase work d t + 2 * t + 4)) :
    let redPts := (pts.take (mid - l)).filter (fun p => decide (p < t))
    let bluePts := (pts.drop (mid - l)).filter (fun p => !decide (p < t))
    ∃ y, ExecWithin w domDfsCollectCode x y (12 * (r - l) + 22) ∧
      Modifies (Block.mk (chanTmpPtsBase work d t) (2 * t)).footprint x.mem y.mem ∧
      Block.HoldsList (chanTmpPtsBase work d t) (redPts ++ bluePts) y.mem ∧
      y.regs zJ = redPts.length ∧ y.regs zK = redPts.length + bluePts.length ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zI → i ≠ zJ → i ≠ zK → y.regs i = x.regs i := by
  dsimp only
  set tmpBase := chanTmpPtsBase work d t
  set lvlBase := chanLevelBase work d t + c * (2 * t)
  set redPts := (pts.take (mid - l)).filter (fun p => decide (p < t))
  set bluePts := (pts.drop (mid - l)).filter (fun p => !decide (p < t))
  have hc_le : c * (2 * t) ≤ d * (2 * t) := Nat.mul_le_mul_right _ (by omega)
  have hc2 : c * (t + t) = c * (2 * t) := by ring
  have hfit_flat : Fits w (work + 2 * d + 6 * t + d * (2 * t) + 2 * t + 4) := hfit
  have hfit_lvl : Fits w (lvlBase + 2 * t + 2) := by
    have h1 := Nat.mul_le_mul_right (2 * t) (show c + 1 ≤ d by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact hfit_flat.of_le (by dsimp only [lvlBase, chanLevelBase]; omega)
  have hpts_L : Block.HoldsList (lvlBase + l) (pts.take (mid - l)) x.mem := fun q => by
    dsimp only [Block.read]
    have hq : q.val < pts.length := by
      have := q.isLt
      simp only [List.length_take, hpts_len] at this
      omega
    simpa only [Fin.getElem_fin, List.getElem_take] using hpts.get q.val hq
  have hpts_R : Block.HoldsList (lvlBase + mid) (pts.drop (mid - l)) x.mem := fun q => by
    dsimp only [Block.read]
    have hq : mid - l + q.val < pts.length := by
      have := q.isLt
      simp only [List.length_drop, hpts_len] at this
      omega
    have h1 := hpts.get (mid - l + q.val) hq
    rw [show chanLevelBase work d t + c * (2 * t) + l + (mid - l + q.val) = lvlBase + mid + q.val by
      dsimp only [lvlBase]
      omega] at h1
    simpa only [Fin.getElem_fin, List.getElem_drop] using h1
  have hdisj_tl : tmpBase + 2 * t ≤ lvlBase := by
    dsimp only [tmpBase, lvlBase, chanTmpPtsBase, chanLevelBase]
    omega
  have hrun : ∃ y, ExecWithin w domDfsCollectCode x y (12 * (r - l) + 22) ∧
      Modifies (Block.mk tmpBase (2 * t)).footprint x.mem y.mem ∧
      Block.HoldsList tmpBase (redPts ++ bluePts) y.mem ∧
      y.regs zJ = redPts.length ∧ y.regs zK = redPts.length + bluePts.length := by
    refine WP.exists_execWithin ?_
    unfold domDfsCollectCode
    wram_exec (disch := first | assumption | fits | omega) [hD, hT, hwork, hC, hL, hc2]
    have htp : work + (d + d) + (t + t) + (t + t) = tmpBase := by
      dsimp only [tmpBase, chanTmpPtsBase]
      omega
    have hlb : work + (d + d) + (t + t) + (t + t) + (t + t) + c * (2 * t) = lvlBase := by
      dsimp only [lvlBase, chanLevelBase]
      omega
    refine WP.of_spec (exec_domDfsFilterLoop (keepRed := true) (rLim := zMid)
      (src := pts.take (mid - l)) (pref := []) _ (Or.inl rfl) hord (by omega)
      (by simp only [List.length_take, hpts_len]; omega)
      (by simp only [List.length_nil, List.length_take, hpts_len]; omega) hdisj_tl hpts_L
      (fun q => Fin.elim0 q) (by wram_simp [hT]) (by wram_simp [ho]) (by wram_simp)
      (by wram_simp [hMid]) (by wram_simp; rfl) (by wram_simp [htp]) (by wram_simp [hlb])
      hfit_lvl) ?_
    rintro y₁ ⟨hmod1, hhold1, hy1K, hy1_r⟩
    have hy1K' : y₁.regs zK = redPts.length := by
      simpa only [List.nil_append, ↓reduceIte, redPts] using hy1K
    have hy1_mid : y₁.regs zMid = mid := by
      rw [hy1_r zMid (by decide) (by decide) (by decide)]
      wram_simp [hMid]
    have hy1_ptsR : Block.HoldsList (lvlBase + mid) (pts.drop (mid - l)) y₁.mem := fun q => by
      dsimp only [Block.read]
      rw [Modifies.block_iff.mp hmod1 _ (by dsimp only; omega)]
      exact hpts_R q
    wram_exec [hy1K', hy1_mid]
    have hred_len : redPts.length ≤ mid - l :=
      (List.length_filter_le _ _).trans (List.length_take_le _ _)
    refine WP.of_spec (exec_domDfsFilterLoop (keepRed := false) (rLim := zR)
      (src := pts.drop (mid - l)) (pref := redPts) _ (Or.inr rfl) hord2 hr
      (by simp only [List.length_drop, hpts_len]; omega)
      (by simp only [List.length_drop, hpts_len]; omega) hdisj_tl hy1_ptsR
      (by simpa [redPts] using hhold1)
      (by wram_simp [hy1_r zT (by decide) (by decide) (by decide), hT])
      (by wram_simp [hy1_r zOne (by decide) (by decide) (by decide), ho])
      (by wram_simp [hy1_mid])
      (by wram_simp [hy1_r zR (by decide) (by decide) (by decide), hR])
      (by wram_simp [hy1K'])
      (by wram_simp [hy1_r zS16 (by decide) (by decide) (by decide), htp])
      (by wram_simp [hy1_r zS17 (by decide) (by decide) (by decide), hlb]) hfit_lvl) ?_
    rintro y₂ ⟨hmod2, hhold2, hy2K, hy2_r⟩
    refine ⟨by omega, fun a ha => (hmod2 a ha).trans (hmod1 a ha), by simpa [bluePts] using hhold2,
      by rw [hy2_r zJ (by decide) (by decide) (by decide)]; wram_simp,
      by simpa [bluePts, List.length_append] using hy2K⟩
  obtain ⟨y, he, hmod, hhold, hJ, hK⟩ := hrun
  refine ⟨y, he, hmod, hhold, hJ, hK, fun i hi hI hJ' hK' => he.regs_eq ?_⟩
  simp only [domDfsCollectCode, domDfsFilterLoop, Code.Preserves, Op.bin, Op.dest, ne_eq,
    Option.some.injEq, reduceCtorEq, not_false_eq_true, true_and, ↓reduceIte, Bool.false_eq_true,
    Fin.ext_iff, zS0, zS1, zS2, zS3, zS4, zS5, zS16, zS17, zI, zJ, zK]
  have hiI : i.val ≠ 23 := fun h => hI (Fin.ext h)
  have hiJ : i.val ≠ 24 := fun h => hJ' (Fin.ext h)
  have hiK : i.val ≠ 25 := fun h => hK' (Fin.ext h)
  omega
private def domDfsBaseCaseInnerCode : Code .standard 44 := ram[
  while zMid < zK do [
    zS2 ← zR;
    zS0 ← zL + zMid;
    zS3 ← *zS0;
    zS3 ← zS3 - zT;
    ⟪baseCaseBSearchCode⟫;
    zMid ← zMid + zOne ] ]
private def domDfsBaseCaseCode : Code .standard 44 := ram[
  zS0 ← zD + zD;
  zS1 ← zT + zT;
  zL ← zWork + zS0;
  zL ← zL + zS1;
  zL ← zL + zS1;
  zI ← #0;
  while zI < zJ do [
    zS0 ← zL + zI;
    zR ← *zS0;
    zMid ← zJ;
    ⟪domDfsBaseCaseInnerCode⟫;
    zI ← zI + zOne ] ]
private abbrev SlabPairMatches (I : ZeroTriangleInstance) (b0 ds : ℕ) (π : List ℕ)
    (a c : Fin I.t) : Prop :=
  SlabPermMatches ds (fun k =>
    if hk : b0 + k < I.t then I.wAB a ⟨b0 + k, hk⟩ + I.wBC ⟨b0 + k, hk⟩ c else 0) π
private abbrev SlabHasHit (I : ZeroTriangleInstance) (b0 ds : ℕ) (a c : Fin I.t) : Prop :=
  ∃ b : Fin I.t, b0 ≤ b.val ∧ b.val < b0 + ds ∧ I.wAB a b + I.wBC b c + I.wAC a c = 0
private theorem slabPairMatches_iff_forall_domCoordKey
    {I : ZeroTriangleInstance} {M b0 ds : ℕ} {π : List ℕ}
    (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t)
    (hbound : ∀ a b : Fin I.t,
      (I.wAB a b).natAbs ≤ M ∧ (I.wBC a b).natAbs ≤ M ∧ (I.wAC a b).natAbs ≤ M)
    (a b : Fin I.t) :
    SlabPairMatches I b0 ds π a b ↔
      ∀ r, r + 1 < ds →
        domCoordKey I M b0 π r a.val ≤ domCoordKey I M b0 π r (I.t + b.val) := by
  obtain ⟨hπ_len, hπ_lt⟩ := perm_range_getD_lt hπ_perm
  let wAB' : ℕ → ℤ := fun k => if hk : b0 + k < I.t then I.wAB a ⟨b0 + k, hk⟩ else 0
  let wBC' : ℕ → ℤ := fun k => if hk : b0 + k < I.t then I.wBC ⟨b0 + k, hk⟩ b else 0
  have hbridge : SlabPairMatches I b0 ds π a b ↔ SlabPermMatches ds (fun k => wAB' k + wBC' k) π :=
    forall₂_congr fun r _ => by dsimp only [wAB', wBC']; split_ifs <;> omega
  rw [hbridge, slabPermMatches_iff_shifted hπ_len (hπ_perm.nodup_iff.mpr List.nodup_range)
    (fun k => by
      dsimp only [wAB']; split_ifs with hk
      · exact (hbound a ⟨b0 + k, hk⟩).1
      · simp)
    (fun k => by
      dsimp only [wBC']; split_ifs with hk
      · exact (hbound ⟨b0 + k, hk⟩ b).2.1
      · simp)]
  refine forall₂_congr fun r hr => ?_
  have hu : b0 + π.getD r 0 < I.t := by have := hπ_lt r (by omega); omega
  have hw : b0 + π.getD (r + 1) 0 < I.t := by have := hπ_lt (r + 1) hr; omega
  dsimp only [wAB', wBC']
  rw [dite_eq_left hu, dite_eq_left hw, dite_eq_left hu, dite_eq_left hw]
  exact (domCoordKey_red_le_blue_iff hu hw).symm
private theorem exec_domDfsBaseCaseInnerCode {w bAB bBC bAC M work d b0 ds nR : ℕ}
    {I : ZeroTriangleInstance} {π bluePts : List ℕ} {a : Fin I.t} (s : Data 44)
    (hmat : MatrixMem I bAB bBC bAC M s.mem)
    (hπ_hold : Block.HoldsList work π s.mem) (hπ_perm : π.Perm (List.range ds))
    (hb0_ds : b0 + ds ≤ I.t) (_ : ds ≤ d)
    (hblue : Block.HoldsList (chanTmpPtsBase work d I.t + nR) bluePts s.mem)
    (hlen_le : nR + bluePts.length ≤ 2 * I.t)
    (hblue_rng : ∀ p ∈ bluePts, I.t ≤ p ∧ p < 2 * I.t)
    (hmatch_a : ∀ b (hb : b < I.t), I.t + b ∈ bluePts → SlabPairMatches I b0 ds π a ⟨b, hb⟩)
    (hT : s.regs zT = I.t) (hAB : s.regs zBaseAB = bAB) (hBC : s.regs zBaseBC = bBC)
    (hAC : s.regs zBaseAC = bAC) (hM : s.regs zM = M) (hwork : s.regs zWork = work)
    (hB0 : s.regs zB0 = b0) (hDs : s.regs zDs = ds) (h0 : s.regs zZero = 0)
    (h1 : s.regs zOne = 1) (h2 : s.regs zTwo = 2) (h3M : s.regs zThreeM = 3 * M)
    (hL : s.regs zL = chanTmpPtsBase work d I.t) (hR : s.regs zR = a.val)
    (hMid : s.regs zMid = nR) (hK : s.regs zK = nR + bluePts.length) (hans : s.regs zAns ≤ 1)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work d I.t + I.t * I.t + 2 * I.t + 4))
    (hwork_ge : bAB + I.t * I.t ≤ work ∧ bBC + I.t * I.t ≤ work ∧ bAC + I.t * I.t ≤ work) :
    ∃ y, ExecWithin w domDfsBaseCaseInnerCode s y
        (bluePts.length * (40 * (Nat.log 2 ds + 1) + 69) + 2) ∧
      y.mem = s.mem ∧ y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ s.regs zAns = 1 ∨
        ∃ b : Fin I.t, I.t + b.val ∈ bluePts ∧ SlabHasHit I b0 ds a b) ∧
      ∀ r : Fin 44, r.val < 26 → r ≠ zAns → r ≠ zMid → y.regs r = s.regs r := by
  set tmpBase := chanTmpPtsBase work d I.t
  have hfit_flat : Fits w (work + 2 * d + 6 * I.t + d * (2 * I.t) + I.t * I.t + 2 * I.t + 4) :=
    hfit_addr
  have hfit_bs : Fits w (max (max (max bAB bBC) bAC) work + I.t * I.t + ds + 2) :=
    (show max (max (max bAB bBC) bAC) work = work by omega) ▸ hfit_flat.of_le (by omega)
  let P (m : ℕ) (u : Data 44) : Prop :=
    nR ≤ m ∧ u.mem = s.mem ∧
    (∀ r : Fin 44, r.val < 26 → r ≠ zAns → r ≠ zMid → u.regs r = s.regs r) ∧ u.regs zAns ≤ 1 ∧
    (u.regs zAns = 1 ↔ s.regs zAns = 1 ∨
      ∃ jj < m - nR, ∃ hjj : jj < bluePts.length,
        SlabHasHit I b0 ds a
          ⟨bluePts[jj]'hjj - I.t, by have := hblue_rng _ (List.getElem_mem hjj); omega⟩)
  obtain ⟨y, hy, ⟨_, hym, hyr, hyans, hyiff⟩, _⟩ :=
    ExecWithin.loop_count (B := .standard) (w := w) (index := zMid) (limit := zK)
      (N := nR + bluePts.length) (T := 40 * (Nat.log 2 ds + 1) + 67)
      (body := ram[
        zS2 ← zR; zS0 ← zL + zMid; zS3 ← *zS0; zS3 ← zS3 - zT;
        ⟪baseCaseBSearchCode⟫; zMid ← zMid + zOne ])
      P (fun _ hu => (hu.2.2.1 zK (by decide) (by decide) (by decide)).trans hK) (by
        intro u ⟨hmge, hum, hur, huans, huiff⟩ hlt_m
        set m := u.regs zMid
        set jj := m - nR
        have hjj : jj < bluePts.length := by omega
        have hbr := hblue_rng _ (List.getElem_mem hjj)
        let b : Fin I.t := ⟨bluePts[jj]'hjj - I.t, by omega⟩
        have hmem_b : u.mem (tmpBase + u.regs zMid) = bluePts[jj]'hjj := by
          rw [hum, show tmpBase + u.regs zMid = tmpBase + nR + jj by omega]
          exact hblue.get jj hjj
        have hfit_m : Fits w (tmpBase + u.regs zMid) :=
          hfit_flat.of_le (by dsimp only [tmpBase, chanTmpPtsBase, m] at *; omega)
        refine WP.exists_execWithin ?_
        wram_exec (disch := first | assumption | fits | omega)
          [(hur zR (by decide) (by decide) (by decide)).trans hR,
           (hur zL (by decide) (by decide) (by decide)).trans hL,
           (hur zT (by decide) (by decide) (by decide)).trans hT, hmem_b, hfit_m]
        let u0 := (((u.set zS2 a.val).set zS0 (tmpBase + u.regs zMid)).set
          zS3 (bluePts[jj]'hjj)).set zS3 (bluePts[jj]'hjj - I.t)
        have hu0_r (r : Fin 44) (hr : r.val < 26) : u0.regs r = u.regs r := by
          simp only [u0, Data.set_regs,
            Function.update_of_ne (ne_of_lt_26_le hr (by decide : 26 ≤ zS3.val)),
            Function.update_of_ne (ne_of_lt_26_le hr (by decide : 26 ≤ zS0.val)),
            Function.update_of_ne (ne_of_lt_26_le hr (by decide : 26 ≤ zS2.val))]
        let ur {r : Fin 44} (hr : r.val < 26) (ha' : r ≠ zAns) (hm' : r ≠ zMid) {v}
            (hs : s.regs r = v) : u0.regs r = v := (hu0_r r hr).trans ((hur r hr ha' hm').trans hs)
        refine WP.of_spec (exec_baseCaseBSearchCode (I := I) (π := π) (a := a) (c := b) u0
          (by wram_simp [u0, hum]; exact hmat) (by wram_simp [u0, hum]; exact hπ_hold)
          hπ_perm hb0_ds
          (hmatch_a b.val b.isLt (by
            rw [show I.t + b.val = bluePts[jj]'hjj by dsimp only [b]; omega]
            exact List.getElem_mem hjj))
          (ur (by decide) (by decide) (by decide) hT) (ur (by decide) (by decide) (by decide) hAB)
          (ur (by decide) (by decide) (by decide) hBC) (ur (by decide) (by decide) (by decide) hAC)
          (ur (by decide) (by decide) (by decide) hM) (ur (by decide) (by decide) (by decide) h3M)
          (ur (by decide) (by decide) (by decide) hwork)
          (ur (by decide) (by decide) (by decide) hB0) (ur (by decide) (by decide) (by decide) hDs)
          (ur (by decide) (by decide) (by decide) h0) (ur (by decide) (by decide) (by decide) h1)
          (ur (by decide) (by decide) (by decide) h2) (by wram_simp [u0, huans]) (by wram_simp [u0])
          (by wram_simp [u0, b]) (hfit_val.of_le (by omega)) hfit_bs) ?_
        rintro v ⟨hvm, hvans, hviff, hvpres⟩
        have hv_r (r : Fin 44) (hr : r.val < 26) (hneA : r ≠ zAns) : v.regs r = u.regs r :=
          (hvpres r hr hneA).trans (hu0_r r hr)
        wram_exec (disch := first | assumption | fits | omega)
          [(hv_r zOne (by decide) (by decide)).trans
            ((hur zOne (by decide) (by decide) (by decide)).trans h1),
           hv_r zMid (by decide) (by decide)]
        have hsub : u.regs zMid + 1 - nR = jj + 1 := Nat.sub_add_comm hmge
        refine ⟨⟨by omega, by wram_simp [u0, hvm, hum], fun r hr hneA hneM => by
            simp only [Data.set_regs, Function.update_of_ne hneM]
            exact (hv_r r hr hneA).trans (hur r hr hneA hneM),
          by wram_simp [hvans], ?_⟩, by wram_simp [m]⟩
        wram_simp [u0, hviff, huiff, m, hsub]
        refine ⟨fun h => h.elim (fun h' => h'.elim Or.inl fun ⟨j', hj', hj'b, hh⟩ =>
            Or.inr ⟨j', Nat.lt_succ_of_lt hj', hj'b, hh⟩) (fun hh =>
            Or.inr ⟨jj, Nat.lt_succ_self jj, hjj, hh⟩),
          fun h => h.elim (fun h0 => Or.inl (Or.inl h0)) fun ⟨j', hj', hj'b, hh⟩ =>
            (Nat.lt_succ_iff_lt_or_eq.mp hj').elim
              (fun hlt' => Or.inl (Or.inr ⟨j', hlt', hj'b, hh⟩))
              (fun heq => by subst heq; exact Or.inr hh)⟩)
      (hMid ▸ Nat.le_add_right nR bluePts.length)
      ⟨hMid ▸ le_rfl, rfl, fun _ _ _ _ => rfl, hans, by simp [hMid]⟩
  rw [hMid, Nat.add_sub_cancel_left] at hy
  refine ⟨y, hy.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _), hym, hyans, ?_,
    hyr⟩
  rw [hyiff, Nat.add_sub_cancel_left]
  refine or_congr_right ⟨fun ⟨jj, _, hjj, hh⟩ => ?_, fun ⟨b, hb_mem, hh⟩ => ?_⟩
  · have hbr := hblue_rng _ (List.getElem_mem hjj)
    exact ⟨⟨bluePts[jj]'hjj - I.t, by omega⟩, by
      rw [show I.t + (bluePts[jj]'hjj - I.t) = bluePts[jj]'hjj by omega]
      exact List.getElem_mem hjj, hh⟩
  · obtain ⟨jj, hjj, hbj⟩ := List.getElem_of_mem hb_mem
    have hbr := hblue_rng _ (List.getElem_mem hjj)
    exact ⟨jj, hjj, hjj, (show (⟨bluePts[jj]'hjj - I.t, by omega⟩ : Fin I.t) = b from
      Fin.ext (by simp only; omega)).symm ▸ hh⟩

private theorem exec_domDfsBaseCaseCode {w bAB bBC bAC M work d b0 ds : ℕ}
    {I : ZeroTriangleInstance} {π redPts bluePts : List ℕ} (x : Data 44)
    (hmat : MatrixMem I bAB bBC bAC M x.mem)
    (hπ_hold : Block.HoldsList work π x.mem) (hπ_perm : π.Perm (List.range ds))
    (hb0_ds : b0 + ds ≤ I.t) (hds_le : ds ≤ d)
    (hpts : Block.HoldsList (chanTmpPtsBase work d I.t) (redPts ++ bluePts) x.mem)
    (hlen_le : redPts.length + bluePts.length ≤ 2 * I.t)
    (hred_lt : ∀ p ∈ redPts, p < I.t)
    (hblue_rng : ∀ p ∈ bluePts, I.t ≤ p ∧ p < 2 * I.t)
    (hmatch_all : ∀ a (ha : a < I.t), a ∈ redPts → ∀ b (hb : b < I.t), I.t + b ∈ bluePts →
      SlabPairMatches I b0 ds π ⟨a, ha⟩ ⟨b, hb⟩)
    (hT : x.regs zT = I.t) (hAB : x.regs zBaseAB = bAB) (hBC : x.regs zBaseBC = bBC)
    (hAC : x.regs zBaseAC = bAC) (hM : x.regs zM = M) (hwork : x.regs zWork = work)
    (hD : x.regs zD = d) (hB0 : x.regs zB0 = b0) (hDs : x.regs zDs = ds)
    (h0 : x.regs zZero = 0) (h1 : x.regs zOne = 1) (h2 : x.regs zTwo = 2)
    (h3M : x.regs zThreeM = 3 * M)
    (hJ : x.regs zJ = redPts.length) (hK : x.regs zK = redPts.length + bluePts.length)
    (hans : x.regs zAns ≤ 1)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work d I.t + I.t * I.t + 2 * I.t + 4))
    (hwork_ge : bAB + I.t * I.t ≤ work ∧ bBC + I.t * I.t ≤ work ∧ bAC + I.t * I.t ≤ work) :
    ∃ y, ExecWithin w domDfsBaseCaseCode x y
        (redPts.length * bluePts.length * (40 * (Nat.log 2 ds + 1) + 70) +
          12 * redPts.length + 12) ∧
      y.mem = x.mem ∧ y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ x.regs zAns = 1 ∨
        ∃ a : Fin I.t, a.val ∈ redPts ∧ ∃ b : Fin I.t, I.t + b.val ∈ bluePts ∧
          SlabHasHit I b0 ds a b) ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zAns → i ≠ zL → i ≠ zR → i ≠ zMid → i ≠ zI →
        y.regs i = x.regs i := by
  set tmpBase := chanTmpPtsBase work d I.t
  have hfit_flat : Fits w (work + 2 * d + 6 * I.t + d * (2 * I.t) + I.t * I.t + 2 * I.t + 4) :=
    hfit_addr
  have hblue_hold : Block.HoldsList (tmpBase + redPts.length) bluePts x.mem := fun q => by
    have hq' := hpts.get (redPts.length + q.val)
      (by have : q.val < bluePts.length := q.isLt; rw [List.length_append]; omega)
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hq'
    rwa [Block.read, show tmpBase + redPts.length + q.val = tmpBase + (redPts.length + q.val) by
      omega]
  let Keep (r : Fin 44) : Prop := r.val < 26 ∧ r ≠ zAns ∧ r ≠ zL ∧ r ≠ zR ∧ r ≠ zMid ∧ r ≠ zI
  let Pouter (i : ℕ) (s : Data 44) : Prop :=
    s.mem = x.mem ∧ (∀ r, Keep r → s.regs r = x.regs r) ∧ s.regs zL = tmpBase ∧ s.regs zAns ≤ 1 ∧
    (s.regs zAns = 1 ↔ x.regs zAns = 1 ∨
      ∃ ii < i, ∃ hii : ii < redPts.length, ∃ b : Fin I.t, I.t + b.val ∈ bluePts ∧
        SlabHasHit I b0 ds ⟨redPts[ii]'hii, hred_lt _ (List.getElem_mem hii)⟩ b)
  have hrun : ∃ y, ExecWithin w domDfsBaseCaseCode x y
      (redPts.length * bluePts.length * (40 * (Nat.log 2 ds + 1) + 70) +
        12 * redPts.length + 12) ∧ Pouter redPts.length y := by
    refine WP.exists_execWithin ?_
    unfold domDfsBaseCaseCode
    wram_exec (disch := first | assumption | fits | omega) [hD, hT, hwork]
    refine WP.of_spec (ExecWithin.loop_count (index := zI) (limit := zJ) (N := redPts.length)
      (T := bluePts.length * (40 * (Nat.log 2 ds + 1) + 69) + 6) Pouter
      (fun _ hs => (hs.2.1 zJ (by decide)).trans hJ) (by
        intro s ⟨hsm, hsr, hsL, hsans, hsiff⟩ hlt
        set ii := s.regs zI
        let a : Fin I.t := ⟨redPts[ii]'hlt, hred_lt _ (List.getElem_mem hlt)⟩
        have hmem_a : s.mem (tmpBase + s.regs zI) = a.val := by
          have hq' := hpts.get ii (by rw [List.length_append]; omega)
          simp only [List.getElem_append_left (show ii < redPts.length from hlt)] at hq'
          rwa [hsm]
        have hfit_i : Fits w (tmpBase + s.regs zI) :=
          hfit_flat.of_le (by dsimp only [tmpBase, chanTmpPtsBase, ii] at *; omega)
        refine WP.exists_execWithin ?_
        wram_exec (disch := first | assumption | fits | omega)
          [hsL, (hsr zJ (by decide)).trans hJ, hmem_a, hfit_i]
        let sr {r : Fin 44} (hr : Keep r) {v} (hx : x.regs r = v) :
            (((s.set zS0 (tmpBase + s.regs zI)).set zR a.val).set zMid redPts.length).regs r =
              v := by
          simp only [Data.set_regs, Function.update_of_ne hr.2.2.2.2.1,
            Function.update_of_ne hr.2.2.2.1,
            Function.update_of_ne (ne_of_lt_26_le hr.1 (by decide : 26 ≤ zS0.val))]
          exact (hsr r hr).trans hx
        refine WP.of_spec (exec_domDfsBaseCaseInnerCode (a := a) _ (hsm ▸ hmat) (hsm ▸ hπ_hold)
          hπ_perm hb0_ds hds_le (hsm ▸ hblue_hold) hlen_le hblue_rng
          (fun b hb hbB => hmatch_all a.val a.isLt (List.getElem_mem hlt) b hb hbB)
          (sr (by decide) hT) (sr (by decide) hAB) (sr (by decide) hBC) (sr (by decide) hAC)
          (sr (by decide) hM) (sr (by decide) hwork) (sr (by decide) hB0) (sr (by decide) hDs)
          (sr (by decide) h0) (sr (by decide) h1) (sr (by decide) h2) (sr (by decide) h3M)
          (by wram_simp [hsL]; rfl) (by wram_simp) (by wram_simp) (sr (by decide) hK)
          (by wram_simp [hsans]) hfit_val hfit_addr hwork_ge) ?_
        rintro u₂ ⟨hu2m, hu2ans, hu2iff, hu2r⟩
        have hu2I : u₂.regs zI = ii :=
          (hu2r zI (by decide) (by decide) (by decide)).trans (by wram_simp [ii])
        wram_exec (disch := first | assumption | fits | omega)
          [hu2I, (hu2r zOne (by decide) (by decide) (by decide)).trans (sr (by decide) h1)]
        refine ⟨⟨by wram_simp [hu2m, hsm], fun r hr => by
            simp only [Data.set_regs, Function.update_of_ne hr.2.2.2.2.2]
            exact (hu2r r hr.1 hr.2.1 hr.2.2.2.2.1).trans (sr hr rfl),
          by wram_simp [hu2r zL (by decide) (by decide) (by decide), hsL],
          by wram_simp [hu2ans], ?_⟩, by wram_simp [hu2I, ii]⟩
        wram_simp [hu2iff, hsiff]
        refine ⟨fun h => h.elim (fun h' => h'.elim Or.inl fun ⟨i', hi', hi'r, b, hbB, hh⟩ =>
            Or.inr ⟨i', by omega, hi'r, b, hbB, hh⟩) (fun ⟨b, hbB, hh⟩ =>
            Or.inr ⟨ii, by omega, hlt, b, hbB, hh⟩),
          fun h => h.elim (fun h0 => Or.inl (Or.inl h0)) fun ⟨i', hi', hi'r, b, hbB, hh⟩ =>
            (Nat.lt_succ_iff_lt_or_eq.mp hi').elim
              (fun hlt' => Or.inl (Or.inr ⟨i', hlt', hi'r, b, hbB, hh⟩))
              (fun heq => by subst heq; exact Or.inr ⟨b, hbB, hh⟩)⟩)
      (by wram_simp; exact Nat.zero_le _)
      ⟨rfl, fun r hr => by
          simp only [Data.set_regs, Function.update_of_ne hr.2.2.2.2.2,
            Function.update_of_ne hr.2.2.1,
            Function.update_of_ne (ne_of_lt_26_le hr.1 (by decide : 26 ≤ zS1.val)),
            Function.update_of_ne (ne_of_lt_26_le hr.1 (by decide : 26 ≤ zS0.val))],
        by
          wram_simp [tmpBase, chanTmpPtsBase]
          omega,
        by wram_simp [hans], by wram_simp; simp⟩) ?_
    rintro y ⟨hPy, _⟩
    refine ⟨?_, hPy⟩
    wram_simp
    nlinarith
  obtain ⟨y, he, hym, hyr, _, hyans, hyiff⟩ := hrun
  refine ⟨y, he, hym, hyans, ?_, fun i hi hA hL' hR' hM' hI' => hyr i ⟨hi, hA, hL', hR', hM', hI'⟩⟩
  rw [hyiff]
  refine or_congr_right ⟨fun ⟨ii, _, hii, b, hbB, hh⟩ =>
      ⟨⟨redPts[ii]'hii, hred_lt _ (List.getElem_mem hii)⟩, List.getElem_mem hii, b, hbB, hh⟩,
    fun ⟨a, ha_mem, b, hbB, hh⟩ => ?_⟩
  obtain ⟨ii, hii, hai⟩ := List.getElem_of_mem ha_mem
  exact ⟨ii, hii, hii, b, hbB, (show (⟨redPts[ii]'hii, hred_lt _ (List.getElem_mem hii)⟩ :
    Fin I.t) = a from Fin.ext hai).symm ▸ hh⟩
private def domDfsPushCode (rc rl rr : Fin 44) : Code .standard 44 := ram[
  zS0 ← zD + zD;
  zS1 ← zT + zT;
  zS2 ← zWork + zS0;
  zS2 ← zS2 + zS1;
  zS2 ← zS2 + zS1;
  zS2 ← zS2 + zS1;
  zS3 ← zD * zS1;
  zS2 ← zS2 + zS3;
  zS3 ← zSp + zSp;
  zS3 ← zS3 + zSp;
  zS2 ← zS2 + zS3;
  *zS2 ← rc;
  zS2 ← zS2 + zOne;
  *zS2 ← rl;
  zS2 ← zS2 + zOne;
  *zS2 ← rr;
  zSp ← zSp + zOne ]
private def domDfsPopCode : Code .standard 44 := ram[
  zSp ← zSp - zOne;
  zS0 ← zD + zD;
  zS1 ← zT + zT;
  zS2 ← zWork + zS0;
  zS2 ← zS2 + zS1;
  zS2 ← zS2 + zS1;
  zS2 ← zS2 + zS1;
  zS3 ← zD * zS1;
  zS2 ← zS2 + zS3;
  zS3 ← zSp + zSp;
  zS3 ← zS3 + zSp;
  zS2 ← zS2 + zS3;
  zCoord ← *zS2;
  zS2 ← zS2 + zOne;
  zL ← *zS2;
  zS2 ← zS2 + zOne;
  zR ← *zS2;
  zMid ← zL + zR;
  zMid ← zMid / zTwo ]
private def domDfsCondPushCode (rl rr : Fin 44) : Code .standard 44 := ram[
  zS4 ← rl + zOne; if zS4 < rr then [ ⟪domDfsPushCode zCoord rl rr⟫ ] else [ zS0 ← zS0 ] ]
private def domDfsPopSplitCollectCode : Code .standard 44 := ram[
  ⟪domDfsPopCode⟫;
  ⟪domDfsCondPushCode zL zMid⟫;
  ⟪domDfsCondPushCode zMid zR⟫;
  ⟪domDfsCollectCode⟫ ]
private def domDfsRecChildCode : Code .standard 44 := ram[
  ⟪buildCoordKeysAndSortCode⟫;
  ⟪domDfsPushCode zCoord zZero zK⟫ ]
private def domDfsStepCode : Code .standard 44 := ram[
  ⟪domDfsPopSplitCollectCode⟫;
  if zZero < zJ then [
    if zJ < zK then [
      zCoord ← zCoord + zOne;
      if zCoord < zMCoord then [ ⟪domDfsRecChildCode⟫ ]
      else [ ⟪domDfsBaseCaseCode⟫ ] ]
    else [ zS0 ← zS0 ] ]
  else [ zS0 ← zS0 ] ]
private def domDfsLoopCode : Code .standard 44 := ram[
  while zZero < zSp do [ ⟪domDfsStepCode⟫ ] ]
private theorem exec_domDfsPushCode {w work d t sp c l r : ℕ} {rc rl rr : Fin 44} (x : Data 44)
    (hrc : rc.val < 26) (hrl : rl.val < 26) (hrr : rr.val < 26)
    (hT : x.regs zT = t) (hwork : x.regs zWork = work) (hD : x.regs zD = d)
    (ho : x.regs zOne = 1) (hSp : x.regs zSp = sp)
    (hvc : x.regs rc = c) (hvl : x.regs rl = l) (hvr : x.regs rr = r)
    (hfit : Fits w (chanStackBase work d t + 3 * sp + 4)) :
    ∃ y, ExecWithin w (domDfsPushCode rc rl rr) x y 17 ∧
      Modifies (Block.mk (chanStackBase work d t + 3 * sp) 3).footprint x.mem y.mem ∧
      y.mem (chanStackBase work d t + 3 * sp) = c ∧
      y.mem (chanStackBase work d t + 3 * sp + 1) = l ∧
      y.mem (chanStackBase work d t + 3 * sp + 2) = r ∧
      y.regs zSp = sp + 1 ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zSp → y.regs i = x.regs i := by
  set sb := chanStackBase work d t
  have hfit_flat : Fits w (work + 2 * d + 6 * t + d * (2 * t) + 3 * sp + 4) := hfit
  have hd2t : d * (t + t) = d * (2 * t) := by ring
  let addrCode : Code .standard 44 := ram[
    zS0 ← zD + zD; zS1 ← zT + zT; zS2 ← zWork + zS0;
    zS2 ← zS2 + zS1; zS2 ← zS2 + zS1; zS2 ← zS2 + zS1;
    zS3 ← zD * zS1; zS2 ← zS2 + zS3; zS3 ← zSp + zSp;
    zS3 ← zS3 + zSp; zS2 ← zS2 + zS3 ]
  have haddr : ∃ u, ExecWithin w addrCode x u 11 ∧ u.mem = x.mem ∧
      u.regs zS2 = sb + 3 * sp ∧ ∀ i : Fin 44, i.val < 26 → u.regs i = x.regs i := by
    have h1 : ∃ u, ExecWithin w addrCode x u 11 ∧ u.mem = x.mem ∧ u.regs zS2 = sb + 3 * sp := by
      wram_exec (disch := first | assumption | fits | omega) [addrCode, hD, hT, hwork, hSp, hd2t]
      exact ⟨rfl, by wram_simp [sb, chanStackBase]; omega⟩
    obtain ⟨u, he, hm, hs2⟩ := h1
    refine ⟨u, he, hm, hs2, fun i hi => he.regs_eq ?_⟩
    simp only [addrCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
      Fin.ext_iff, zS0, zS1, zS2, zS3]
    omega
  obtain ⟨u, hu_ex, hu_m, hu_s2, hu_r⟩ := haddr
  have hu_rc : u.regs rc = c := (hu_r rc hrc).trans hvc
  have hu_rl : u.regs rl = l := (hu_r rl hrl).trans hvl
  have hu_rr : u.regs rr = r := (hu_r rr hrr).trans hvr
  have hu_o : u.regs zOne = 1 := (hu_r zOne (by decide)).trans ho
  have hu_sp : u.regs zSp = sp := (hu_r zSp (by decide)).trans hSp
  have hne_s2 {q : Fin 44} (hq : q.val < 26) : q ≠ zS2 := ne_of_lt_26_le hq (by decide)
  let u1 := u.write (sb + 3 * sp) c
  let u2 := u1.set zS2 (sb + 3 * sp + 1)
  let u3 := u2.write (sb + 3 * sp + 1) l
  let u4 := u3.set zS2 (sb + 3 * sp + 2)
  let u5 := u4.write (sb + 3 * sp + 2) r
  let y := u5.set zSp (sp + 1)
  have hs1 : Exec (B := .standard) w (.op (.store zS2 rc)) u u1 1 :=
    Exec.op (by simp only [Op.eval, hu_s2, hu_rc, u1])
  have hs2 : Exec (B := .standard) w (.op (.bin .add zS2 zS2 zOne)) u1 u2 1 := by
    simpa only [u1, u2, Data.write_regs, hu_s2, hu_o, BinOp.eval] using
      Exec.bin (w := w) (x := u1) (f := .add) (d := zS2) (i := zS2) (j := zOne)
        (by simpa only [u1, Data.write_regs, hu_s2, hu_o, BinOp.eval] using hfit.of_le (by omega))
  have hs3 : Exec (B := .standard) w (.op (.store zS2 rl)) u2 u3 1 :=
    Exec.op (by simp only [Op.eval, u2, u3, u1, Data.set_regs, Data.write_regs,
      Function.update_self, Function.update_of_ne (hne_s2 hrl), hu_rl])
  have hs4 : Exec (B := .standard) w (.op (.bin .add zS2 zS2 zOne)) u3 u4 1 := by
    simpa only [u4, u3, u2, u1, Data.write_regs, Data.set_regs, Function.update_self,
        Function.update_of_ne (hne_s2 (by decide : zOne.val < 26)), hu_o, BinOp.eval] using
      Exec.bin (w := w) (x := u3) (f := .add) (d := zS2) (i := zS2) (j := zOne)
        (by simpa only [u3, u2, u1, Data.write_regs, Data.set_regs, Function.update_self,
              Function.update_of_ne (hne_s2 (by decide : zOne.val < 26)), hu_o, BinOp.eval] using
            hfit.of_le (by omega))
  have hs5 : Exec (B := .standard) w (.op (.store zS2 rr)) u4 u5 1 :=
    Exec.op (by simp only [Op.eval, u5, u4, u3, u2, u1, Data.set_regs, Data.write_regs,
      Function.update_self, Function.update_of_ne (hne_s2 hrr), hu_rr])
  have hs6 : Exec (B := .standard) w (.op (.bin .add zSp zSp zOne)) u5 y 1 := by
    simpa only [y, u5, u4, u3, u2, u1, Data.write_regs, Data.set_regs,
        Function.update_of_ne (hne_s2 (by decide : zSp.val < 26)),
        Function.update_of_ne (hne_s2 (by decide : zOne.val < 26)), hu_sp, hu_o, BinOp.eval] using
      Exec.bin (w := w) (x := u5) (f := .add) (d := zSp) (i := zSp) (j := zOne)
        (by simpa only [u5, u4, u3, u2, u1, Data.write_regs, Data.set_regs,
              Function.update_of_ne (hne_s2 (by decide : zSp.val < 26)),
              Function.update_of_ne (hne_s2 (by decide : zOne.val < 26)),
              hu_sp, hu_o, BinOp.eval] using hfit.of_le (by omega))
  have hfull : ExecWithin w (domDfsPushCode rc rl rr) x y 17 :=
    (execWithin_append hu_ex (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq hs6))))).within).mono
      (by omega)
  refine ⟨y, hfull, ?_, ?_, ?_, ?_, by simp [y], fun i hi hneSp => ?_⟩
  · rw [Modifies.block_iff]
    intro a ha
    dsimp only at ha
    simp only [y, u5, u4, u3, u2, u1, Data.set_mem, Data.write_mem, hu_m]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  · simp only [y, u5, u4, u3, u2, u1, Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  · simp only [y, u5, u4, u3, u2, u1, Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega), Function.update_self]
  · simp only [y, u5, u4, u3, u2, u1, Data.set_mem, Data.write_mem, Function.update_self]
  · simp only [y, u5, u4, u3, u2, u1, Data.set_regs, Data.write_regs,
      Function.update_of_ne hneSp, Function.update_of_ne (hne_s2 hi), hu_r i hi]
private theorem exec_domDfsPopCode {w work d t sp c l r : ℕ} (x : Data 44)
    (hsp_pos : 0 < sp)
    (hT : x.regs zT = t) (hwork : x.regs zWork = work) (hD : x.regs zD = d)
    (ho : x.regs zOne = 1) (htwo : x.regs zTwo = 2) (hSp : x.regs zSp = sp)
    (hm0 : x.mem (chanStackBase work d t + 3 * (sp - 1)) = c)
    (hm1 : x.mem (chanStackBase work d t + 3 * (sp - 1) + 1) = l)
    (hm2 : x.mem (chanStackBase work d t + 3 * (sp - 1) + 2) = r)
    (hfit : Fits w (chanStackBase work d t + 3 * sp + 4))
    (hfit_lr : Fits w (l + r)) :
    ∃ y, ExecWithin w domDfsPopCode x y 19 ∧ y.mem = x.mem ∧
      y.regs zSp = sp - 1 ∧ y.regs zCoord = c ∧ y.regs zL = l ∧ y.regs zR = r ∧
      y.regs zMid = (l + r) / 2 ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zSp → i ≠ zCoord → i ≠ zL → i ≠ zR → i ≠ zMid →
        y.regs i = x.regs i := by
  set sb := chanStackBase work d t; have hfit_sp' : Fits w (sp - 1) := hfit.of_le (by omega)
  obtain ⟨hfit2d, hfit2t, hfit_kb, hfit_sp, hfit_tp, hfit_lb, _, _, hfit_d2t, _, _, hsb_eq⟩ :=
    chanStackBase_fits_parts work d t hfit (by omega)
  change _ = sb at hsb_eq
  have hfit_sb : Fits w sb := hfit.of_le (by omega)
  have hfit_2sp : Fits w ((sp - 1) + (sp - 1)) := hfit.of_le (by omega)
  have hfit_3sp : Fits w ((sp - 1) + (sp - 1) + (sp - 1)) := hfit.of_le (by omega)
  have h3sp : (sp - 1) + (sp - 1) + (sp - 1) = 3 * (sp - 1) := by omega
  have hfit_a0 : Fits w (sb + 3 * (sp - 1)) := hfit.of_le (by omega)
  have hfit_a1 : Fits w (sb + 3 * (sp - 1) + 1) := hfit.of_le (by omega)
  have ha2 : sb + 3 * (sp - 1) + 1 + 1 = sb + 3 * (sp - 1) + 2 := by omega
  have hfit_a2 : Fits w (sb + 3 * (sp - 1) + 2) := hfit.of_le (by omega)
  have hfit_mid : Fits w ((l + r) / 2) := hfit_lr.of_le (Nat.div_le_self _ _)
  have hrun : ∃ y, ExecWithin w domDfsPopCode x y 19 ∧ y.mem = x.mem ∧
      y.regs zSp = sp - 1 ∧ y.regs zCoord = c ∧ y.regs zL = l ∧ y.regs zR = r ∧
      y.regs zMid = (l + r) / 2 := by
    wram_exec [domDfsPopCode, hD, hT, hwork, ho, htwo, hSp, hfit_sp', hfit2d, hfit2t, hfit_kb,
      hfit_sp, hfit_tp, hfit_lb, hfit_d2t, hsb_eq, hfit_sb, hfit_2sp, hfit_3sp, h3sp, hfit_a0,
      hfit_a1, ha2, hfit_a2, hm0, hm1, hm2, hfit_lr, hfit_mid]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨y, he, hm, hsp, hc, hl, hr, hmid⟩ := hrun
  refine ⟨y, he, hm, hsp, hc, hl, hr, hmid, fun i hi h1 h2 h3 h4 h5 => he.regs_eq ?_⟩
  simp only [domDfsPopCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    Fin.ext_iff, zS0, zS1, zS2, zS3, zSp, zCoord, zL, zR, zMid]
  have hi1 : i.val ≠ 18 := fun h => h1 (Fin.ext h)
  have hi2 : i.val ≠ 19 := fun h => h2 (Fin.ext h)
  have hi3 : i.val ≠ 20 := fun h => h3 (Fin.ext h)
  have hi4 : i.val ≠ 21 := fun h => h4 (Fin.ext h)
  have hi5 : i.val ≠ 22 := fun h => h5 (Fin.ext h); omega
private structure DomFrame where
  c : ℕ
  l : ℕ
  r : ℕ
  pts : List ℕ
private noncomputable def domFramePairs (I : ZeroTriangleInstance) (b0 ds : ℕ) (π pts : List ℕ) :
    Finset (Fin I.t × Fin I.t) :=
  open Classical in
  Finset.univ.filter fun p =>
    p.1.val ∈ pts ∧ I.t + p.2.val ∈ pts ∧ SlabPairMatches I b0 ds π p.1 p.2
private theorem domFramePairs_split {I : ZeroTriangleInstance} {M b0 ds c m : ℕ}
    {π pts : List ℕ} (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t)
    (hc_lt : c + 1 < ds) (hnd : pts.Nodup) (hbound : ∀ a b, (I.wAB a b).natAbs ≤ M ∧
      (I.wBC a b).natAbs ≤ M ∧ (I.wAC a b).natAbs ≤ M)
    (hpw : pts.Pairwise (fun p q => domCoordKey I M b0 π c p ≤ domCoordKey I M b0 π c q)) :
    let L := pts.take m; let R := pts.drop m; let redPts := L.filter (fun p => decide (p < I.t))
    let bluePts := R.filter (fun p => !decide (p < I.t)); let crossPts := redPts ++ bluePts
    L.Nodup ∧ R.Nodup ∧ crossPts.Nodup ∧
    L.Pairwise (fun p q => domCoordKey I M b0 π c p ≤ domCoordKey I M b0 π c q) ∧
    R.Pairwise (fun p q => domCoordKey I M b0 π c p ≤ domCoordKey I M b0 π c q) ∧
    (∀ a, a < I.t → a ∈ redPts → ∀ b, b < I.t → I.t + b ∈ bluePts →
      domCoordKey I M b0 π c a ≤ domCoordKey I M b0 π c (I.t + b)) ∧
    Disjoint (domFramePairs I b0 ds π L) (domFramePairs I b0 ds π R) ∧
    Disjoint (domFramePairs I b0 ds π L) (domFramePairs I b0 ds π crossPts) ∧
    Disjoint (domFramePairs I b0 ds π R) (domFramePairs I b0 ds π crossPts) ∧
    domFramePairs I b0 ds π pts =
      domFramePairs I b0 ds π L ∪ domFramePairs I b0 ds π R ∪
        domFramePairs I b0 ds π crossPts := by
  dsimp only
  set L := pts.take m
  set R := pts.drop m
  set redPts := L.filter (fun p => decide (p < I.t))
  set bluePts := R.filter (fun p => !decide (p < I.t))
  set crossPts := redPts ++ bluePts
  have hLR : L ++ R = pts := List.take_append_drop m pts
  obtain ⟨hL_nd, hR_nd, hLR_disj⟩ := List.nodup_append.mp (hLR.symm ▸ hnd)
  have hpw_app := List.pairwise_append.mp (hLR.symm ▸ hpw)
  have hcross_nd : crossPts.Nodup := List.nodup_append.mpr ⟨hL_nd.filter _, hR_nd.filter _,
    fun a ha b hb => by
      simp only [redPts, bluePts, List.mem_filter, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
        Bool.not_true, decide_eq_false_iff_not] at ha hb
      omega⟩
  have hcross_key : ∀ a (ha : a < I.t), a ∈ redPts → ∀ b (hb : b < I.t), I.t + b ∈ bluePts →
      domCoordKey I M b0 π c a ≤ domCoordKey I M b0 π c (I.t + b) := fun a _ ha b _ hb =>
    hpw_app.2.2 a (List.mem_of_mem_filter ha) (I.t + b) (List.mem_of_mem_filter hb)
  have hno_RL : ∀ (a b : Fin I.t), a.val ∈ R → I.t + b.val ∈ L → ¬SlabPairMatches I b0 ds π a b :=
    fun a b haR hbL hmatch =>
      (domCoordKey_blue_le_red_iff
        (by have := (perm_range_getD_lt hπ_perm).2 c (by omega); omega)
        (by have := (perm_range_getD_lt hπ_perm).2 (c + 1) hc_lt; omega)).mp
        (hpw_app.2.2 (I.t + b.val) hbL a.val haR)
        ((slabPairMatches_iff_forall_domCoordKey hπ_perm hb0_ds hbound a b).mp hmatch c hc_lt)
  have hmem_cross_red : ∀ a : Fin I.t, a.val ∈ crossPts ↔ a.val ∈ L := fun a => by
    simp only [crossPts, redPts, bluePts, List.mem_append, List.mem_filter, decide_eq_true_eq,
      Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, a.isLt, and_true,
      not_true_eq_false, and_false, or_false]
  have hmem_cross_blue : ∀ b : Fin I.t, I.t + b.val ∈ crossPts ↔ I.t + b.val ∈ R := fun b => by
    have hge : ¬(I.t + b.val < I.t) := by omega
    simp only [crossPts, redPts, bluePts, List.mem_append, List.mem_filter, decide_eq_true_eq,
      Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, hge, and_false,
      not_false_eq_true, and_true, false_or]
  refine ⟨hL_nd, hR_nd, hcross_nd, hpw_app.1, hpw_app.2.1, hcross_key,
    Finset.disjoint_left.mpr fun p hpL hpR => by
      simp only [domFramePairs, Finset.mem_filter] at hpL hpR
      exact hLR_disj p.1.val hpL.2.1 p.1.val hpR.2.1 rfl,
    Finset.disjoint_left.mpr fun p hpL hpC => by
      simp only [domFramePairs, Finset.mem_filter, hmem_cross_blue] at hpL hpC
      exact hLR_disj (I.t + p.2.val) hpL.2.2.1 (I.t + p.2.val) hpC.2.2.1 rfl,
    Finset.disjoint_left.mpr fun p hpR hpC => by
      simp only [domFramePairs, Finset.mem_filter, hmem_cross_red] at hpR hpC
      exact hLR_disj p.1.val hpC.2.1 p.1.val hpR.2.1 rfl, ?_⟩
  ext p
  simp only [domFramePairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    hmem_cross_red, hmem_cross_blue, ← hLR, List.mem_append]
  constructor
  · rintro ⟨haL | haR, hbL | hbR, hm⟩
    · exact Or.inl (Or.inl ⟨haL, hbL, hm⟩)
    · exact Or.inr ⟨haL, hbR, hm⟩
    · exact absurd hm (hno_RL p.1 p.2 haR hbL)
    · exact Or.inl (Or.inr ⟨haR, hbR, hm⟩)
  · rintro ((⟨ha, hb, hm⟩ | ⟨ha, hb, hm⟩) | ⟨ha, hb, hm⟩)
    · exact ⟨Or.inl ha, Or.inl hb, hm⟩
    · exact ⟨Or.inr ha, Or.inr hb, hm⟩
    · exact ⟨Or.inl ha, Or.inr hb, hm⟩
private theorem domFramePairs_eq_empty_of_length_le_one {I : ZeroTriangleInstance}
    {b0 ds : ℕ} {π pts : List ℕ} (hlen : pts.length ≤ 1) :
    domFramePairs I b0 ds π pts = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
  simp only [domFramePairs, Finset.mem_filter] at hp
  obtain ⟨i, hi, hai⟩ := List.getElem_of_mem hp.2.1
  obtain ⟨j, hj, hbj⟩ := List.getElem_of_mem hp.2.2.1; have hij : i = j := by omega
  subst hij; have := p.1.isLt; omega
private theorem domStack_length_le {m t : ℕ} (frames : List DomFrame)
    (hvalid : ∀ f ∈ frames, f.c < m ∧ f.l + 2 ≤ f.r ∧ f.r ≤ 2 * t)
    (hdisj : frames.Pairwise (fun f₁ f₂ => f₁.c = f₂.c → f₁.r ≤ f₂.l ∨ f₂.r ≤ f₁.l)) :
    frames.length ≤ m * t := by
  have hpart : frames.length = ∑ c ∈ Finset.range m,
    (frames.filter (fun f => decide (f.c = c))).length := by
    clear hdisj
    induction frames with
    | nil => simp
    | cons hd tl ih =>
      have hhd := (hvalid hd (List.mem_cons_self ..)).1
      rw [List.length_cons, ih (fun f hf => hvalid f (List.mem_cons_of_mem _ hf))]
      simp only [List.filter_cons]
      have hsum_add : ∑ c ∈ Finset.range m,
          (if decide (hd.c = c) then hd :: tl.filter (fun f => decide (f.c = c))
            else tl.filter (fun f => decide (f.c = c))).length =
          ∑ c ∈ Finset.range m, ((tl.filter (fun f => decide (f.c = c))).length +
            if hd.c = c then 1 else 0) :=
        Finset.sum_congr rfl fun c _ => by by_cases h : hd.c = c <;> simp [h]
      rw [hsum_add, Finset.sum_add_distrib, Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_range.mpr hhd)]
  have hlevel : ∀ c < m, (frames.filter (fun f => decide (f.c = c))).length ≤ t := by
    intro c _
    set L := frames.filter (fun f => decide (f.c = c))
    have hL_val : ∀ i : Fin L.length, L[i].l + 2 ≤ L[i].r ∧ L[i].r ≤ 2 * t := fun i => by
      have hm := List.mem_of_mem_filter (List.getElem_mem i.isLt)
      exact ⟨(hvalid _ hm).2.1, (hvalid _ hm).2.2⟩
    have hL_disj : ∀ i j : Fin L.length, i ≠ j →
        Disjoint (Finset.Ico L[i].l L[i].r) (Finset.Ico L[j].l L[j].r) := by
      have hpwL : L.Pairwise (fun f₁ f₂ => f₁.r ≤ f₂.l ∨ f₂.r ≤ f₁.l) := by
        refine (hdisj.filter _).imp_of_mem fun {a b} ha hb hab => ?_
        have ha' : a.c = c := by simpa using (List.mem_filter.mp ha).2
        have hb' : b.c = c := by simpa using (List.mem_filter.mp hb).2
        exact hab (ha'.trans hb'.symm)
      intro i j hij
      refine Finset.disjoint_left.mpr fun x hxi hxj => ?_
      simp only [Finset.mem_Ico, Fin.getElem_fin] at hxi hxj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · rcases List.pairwise_iff_getElem.mp hpwL i.val j.val i.isLt j.isLt hlt with h | h <;> omega
      · rcases List.pairwise_iff_getElem.mp hpwL j.val i.val j.isLt i.isLt hgt with h | h <;> omega
    have hsum : ∑ i : Fin L.length, (Finset.Ico L[i].l L[i].r).card ≤ 2 * t := by
      rw [← Finset.card_biUnion (fun i _ j _ hij => hL_disj i j hij)]
      calc (Finset.univ.biUnion fun i : Fin L.length => Finset.Ico L[i].l L[i].r).card
          ≤ (Finset.range (2 * t)).card := Finset.card_le_card fun x hx => by
            simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_Ico, true_and,
              Finset.mem_range] at hx ⊢
            obtain ⟨i, _, hxr⟩ := hx
            exact lt_of_lt_of_le hxr (hL_val i).2
        _ = 2 * t := Finset.card_range _
    have hlb : 2 * L.length ≤ ∑ i : Fin L.length, (Finset.Ico L[i].l L[i].r).card := by
      calc 2 * L.length = ∑ _i : Fin L.length, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ i : Fin L.length, (Finset.Ico L[i].l L[i].r).card := Finset.sum_le_sum fun i _ => by
            rw [Nat.card_Ico]
            have := (hL_val i).1
            omega
    omega
  rw [hpart]
  calc ∑ c ∈ Finset.range m, (frames.filter (fun f => decide (f.c = c))).length
      ≤ ∑ _c ∈ Finset.range m, t := Finset.sum_le_sum fun c hc => hlevel c (Finset.mem_range.mp hc)
    _ = m * t := by simp
private structure ChanDomCtx (I : ZeroTriangleInstance) (bAB bBC bAC M work d b0 ds : ℕ)
    (π : List ℕ) (s : Data 44) : Prop where
  mat : MatrixMem I bAB bBC bAC M s.mem
  π_hold : Block.HoldsList work π s.mem
  rT : s.regs zT = I.t
  rAB : s.regs zBaseAB = bAB
  rBC : s.regs zBaseBC = bBC
  rAC : s.regs zBaseAC = bAC
  rM : s.regs zM = M
  rWork : s.regs zWork = work
  rD : s.regs zD = d
  rB0 : s.regs zB0 = b0
  rDs : s.regs zDs = ds
  rMCoord : s.regs zMCoord = ds - 1
  rZero : s.regs zZero = 0
  rOne : s.regs zOne = 1
  rTwo : s.regs zTwo = 2
  rTwoM : s.regs zTwoM = 2 * M
  rThreeM : s.regs zThreeM = 3 * M
  ans_le : s.regs zAns ≤ 1
private theorem ChanDomCtx.of_mem_eq {I : ZeroTriangleInstance} {bAB bBC bAC M work d b0 ds : ℕ}
    {π : List ℕ} {s s' : Data 44} (h : ChanDomCtx I bAB bBC bAC M work d b0 ds π s)
    (hmem_lt : ∀ a < work + d, s'.mem a = s.mem a)
    (hdisj : bAB + I.t * I.t ≤ work ∧ bBC + I.t * I.t ≤ work ∧ bAC + I.t * I.t ≤ work)
    (hπ_len : π.length ≤ d)
    (hregs : s'.regs zT = I.t ∧ s'.regs zBaseAB = bAB ∧ s'.regs zBaseBC = bBC ∧
      s'.regs zBaseAC = bAC ∧ s'.regs zM = M ∧ s'.regs zWork = work ∧ s'.regs zD = d ∧
      s'.regs zB0 = b0 ∧ s'.regs zDs = ds ∧ s'.regs zMCoord = ds - 1 ∧
      s'.regs zZero = 0 ∧ s'.regs zOne = 1 ∧ s'.regs zTwo = 2 ∧
      s'.regs zTwoM = 2 * M ∧ s'.regs zThreeM = 3 * M)
    (hans : s'.regs zAns ≤ 1) : ChanDomCtx I bAB bBC bAC M work d b0 ds π s' := by
  rcases hregs with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
  refine ⟨⟨fun a b => ?_, fun b c => ?_, fun a c => ?_, h.mat.bound⟩, fun q => ?_,
    r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, hans⟩
  · have := fin_mul_add_lt a b; rw [hmem_lt _ (by omega)]; exact h.mat.ab a b
  · have := fin_mul_add_lt b c; rw [hmem_lt _ (by omega)]; exact h.mat.bc b c
  · have := fin_mul_add_lt a c; rw [hmem_lt _ (by omega)]; exact h.mat.ac a c
  · dsimp only [Block.read]
    have hql : q.val < π.length := q.isLt; rw [hmem_lt _ (by omega)]; exact h.π_hold q
private structure DomFrameValid (I : ZeroTriangleInstance) (M work d b0 ds : ℕ) (π : List ℕ)
    (f : DomFrame) (mem : ℕ → ℕ) : Prop where
  c_lt : f.c < ds - 1
  len_ge : f.l + 2 ≤ f.r
  r_le : f.r ≤ 2 * I.t
  pts_len : f.pts.length = f.r - f.l
  holds : Block.HoldsList (chanLevelBase work d I.t + f.c * (2 * I.t) + f.l) f.pts mem
  nodup : f.pts.Nodup
  lt_two_t : ∀ p ∈ f.pts, p < 2 * I.t
  sorted : f.pts.Pairwise (fun p q => domCoordKey I M b0 π f.c p ≤ domCoordKey I M b0 π f.c q)
  pre_dom : ∀ a, a < I.t → a ∈ f.pts → ∀ b, b < I.t → I.t + b ∈ f.pts →
    ∀ r' < f.c, domCoordKey I M b0 π r' a ≤ domCoordKey I M b0 π r' (I.t + b)
private abbrev chanDfsFootprint (work d t : ℕ) : Finset ℕ :=
  (Block.mk (chanKeyBase work d) (6 * t + d * (2 * t) + 3 * d * t)).footprint
private noncomputable def stackPairs (I : ZeroTriangleInstance) (b0 ds : ℕ) (π : List ℕ) :
    List DomFrame → Finset (Fin I.t × Fin I.t)
  | [] => ∅
  | f :: fs => domFramePairs I b0 ds π f.pts ∪ stackPairs I b0 ds π fs
private theorem stackPairs_append (I : ZeroTriangleInstance) (b0 ds : ℕ) (π : List ℕ)
    (fs₁ fs₂ : List DomFrame) :
    stackPairs I b0 ds π (fs₁ ++ fs₂) = stackPairs I b0 ds π fs₁ ∪ stackPairs I b0 ds π fs₂ := by
  induction fs₁ with
  | nil => simp [stackPairs]
  | cons hd tl ih => simp [stackPairs, ih, Finset.union_assoc]
private def stackPairsDisjoint (I : ZeroTriangleInstance) (b0 ds : ℕ) (π : List ℕ)
    (frames : List DomFrame) : Prop :=
  frames.Pairwise (fun f₁ f₂ => Disjoint (domFramePairs I b0 ds π f₁.pts)
    (domFramePairs I b0 ds π f₂.pts))
private theorem mem_stackPairs_iff {I : ZeroTriangleInstance} {b0 ds : ℕ} {π : List ℕ}
    {gs : List DomFrame} {p : Fin I.t × Fin I.t} :
    p ∈ stackPairs I b0 ds π gs ↔ ∃ g ∈ gs, p ∈ domFramePairs I b0 ds π g.pts := by
  induction gs with
  | nil => simp [stackPairs]
  | cons g tl ih => simp [stackPairs, ih]
private noncomputable def domFramePot (I : ZeroTriangleInstance) (b0 ds : ℕ) (π : List ℕ)
    (f : DomFrame) : ℕ :=
  (90 * (Nat.log 2 (2 * I.t) + 1) + 150) * (f.r - f.l) *
      domPot (ds - 1 - f.c) (Nat.clog 2 (f.r - f.l)) +
    (40 * (Nat.log 2 ds + 1) + 70) * (domFramePairs I b0 ds π f.pts).card
private noncomputable def domStackPot (I : ZeroTriangleInstance) (b0 ds : ℕ) (π : List ℕ)
    (frames : List DomFrame) : ℕ :=
  (frames.map (domFramePot I b0 ds π)).sum
private structure DomStackInv (I : ZeroTriangleInstance) (bAB bBC bAC M work d b0 ds initAns : ℕ)
    (π : List ℕ) (xmem : ℕ → ℕ) (st : List DomFrame × Finset (Fin I.t × Fin I.t))
    (s : Data 44) : Prop where
  ctx : ChanDomCtx I bAB bBC bAC M work d b0 ds π s
  mod : Modifies (chanDfsFootprint work d I.t) xmem s.mem
  sp_eq : s.regs zSp = st.1.length
  stack_mem : ∀ idx (hidx : idx < st.1.length),
    s.mem (chanStackBase work d I.t + 3 * idx) = st.1[idx].c ∧
    s.mem (chanStackBase work d I.t + 3 * idx + 1) = st.1[idx].l ∧
    s.mem (chanStackBase work d I.t + 3 * idx + 2) = st.1[idx].r
  mono_c : st.1.Pairwise (fun f₁ f₂ => f₁.c ≤ f₂.c)
  disj_lvl : st.1.Pairwise (fun f₁ f₂ => f₁.c = f₂.c → f₁.r ≤ f₂.l ∨ f₂.r ≤ f₁.l)
  frames_valid : ∀ f ∈ st.1, DomFrameValid I M work d b0 ds π f s.mem
  pairs_disj : stackPairsDisjoint I b0 ds π st.1
  done_disj : Disjoint st.2 (stackPairs I b0 ds π st.1)
  pairs_cover : st.2 ∪ stackPairs I b0 ds π st.1 =
    domFramePairs I b0 ds π (List.range (2 * I.t))
  ans_iff : s.regs zAns = 1 ↔ initAns = 1 ∨ ∃ p ∈ st.2, SlabHasHit I b0 ds p.1 p.2
private theorem domFrameValid_of_mem_eq {I : ZeroTriangleInstance} {M work d b0 ds : ℕ}
    {π : List ℕ} {f : DomFrame} {m₁ m₂ : ℕ → ℕ}
    (hf : DomFrameValid I M work d b0 ds π f m₁)
    (heq : ∀ q < f.r - f.l, m₂ (chanLevelBase work d I.t + f.c * (2 * I.t) + f.l + q) =
      m₁ (chanLevelBase work d I.t + f.c * (2 * I.t) + f.l + q)) :
    DomFrameValid I M work d b0 ds π f m₂ :=
  ⟨hf.c_lt, hf.len_ge, hf.r_le, hf.pts_len, fun q => by
    dsimp only [Block.read]; rw [heq q.val (by rw [← hf.pts_len]; exact q.isLt)]; exact hf.holds q,
    hf.nodup, hf.lt_two_t, hf.sorted, hf.pre_dom⟩
private theorem exec_domDfsCondPush {w work d t c lv rv : ℕ} {rl rr : Fin 44}
    {fs : List DomFrame} {fNew : DomFrame} (x : Data 44)
    (hrl : rl.val < 26) (hrr : rr.val < 26) (hfNew : fNew.c = c ∧ fNew.l = lv ∧ fNew.r = rv)
    (hT : x.regs zT = t) (hwork : x.regs zWork = work) (hD : x.regs zD = d)
    (ho : x.regs zOne = 1) (hSp : x.regs zSp = fs.length)
    (hc : x.regs zCoord = c) (hl : x.regs rl = lv) (hr : x.regs rr = rv)
    (hsm : ∀ idx (hidx : idx < fs.length),
      x.mem (chanStackBase work d t + 3 * idx) = fs[idx].c ∧
      x.mem (chanStackBase work d t + 3 * idx + 1) = fs[idx].l ∧
      x.mem (chanStackBase work d t + 3 * idx + 2) = fs[idx].r)
    (hlen : lv + 1 < rv → fs.length < d * t)
    (hfit : Fits w (chanStackBase work d t + 3 * d * t + 4))
    (hfit_l1 : Fits w (lv + 1)) :
    let fs' := fs ++ if lv + 1 < rv then [fNew] else []
    ∃ y, ExecWithin w (domDfsCondPushCode rl rr) x y 19 ∧
      Modifies (Block.mk (chanStackBase work d t) (3 * d * t)).footprint x.mem y.mem ∧
      y.regs zSp = fs'.length ∧
      (∀ idx (hidx : idx < fs'.length),
        y.mem (chanStackBase work d t + 3 * idx) = fs'[idx].c ∧
        y.mem (chanStackBase work d t + 3 * idx + 1) = fs'[idx].l ∧
        y.mem (chanStackBase work d t + 3 * idx + 2) = fs'[idx].r) ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zSp → y.regs i = x.regs i := by
  dsimp only
  refine WP.exists_execWithin ?_
  unfold domDfsCondPushCode
  have hne4 {q : Fin 44} (hq : q.val < 26) : q ≠ zS4 := ne_of_lt_26_le hq (by decide)
  have hne0 {q : Fin 44} (hq : q.val < 26) : q ≠ zS0 := ne_of_lt_26_le hq (by decide)
  have hrl4 : rl ≠ zS4 := hne4 hrl
  have hrr4 : rr ≠ zS4 := hne4 hrr
  by_cases hcond : lv + 1 < rv
  · wram_exec [hl, ho, hr, hcond, hfit_l1]
    have hlt_dt : fs.length < d * t := hlen hcond
    have h3dt : 3 * d * t = 3 * (d * t) := Nat.mul_assoc 3 d t
    wram_call exec_domDfsPushCode [hT, hwork, hD, ho, hSp, hc, hl, hr]
      with y ⟨hy_mod, hm0, hm1, hm2, hy_sp, hy_reg⟩
    refine ⟨by omega, by mem_frame, by simp [hcond, hy_sp], fun idx hidx => ?_, fun i hi hne => ?_⟩
    · simp only [hcond, ↓reduceIte] at hidx ⊢
      by_cases hlt : idx < fs.length
      · simp only [List.getElem_append_left hlt]
        have := hsm idx hlt
        refine ⟨?_, ?_, ?_⟩ <;> mem_frame
      · have heq : idx = fs.length := by simp at hidx; omega
        subst heq
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
        exact ⟨hm0.trans hfNew.1.symm, hm1.trans hfNew.2.1.symm, hm2.trans hfNew.2.2.symm⟩
    · have hi4 := hne4 hi
      regs_frame
  · wram_exec [hl, ho, hr, hcond, hfit_l1]
    refine ⟨by mem_frame, ?_, fun idx hidx => ?_, fun i hi hne => ?_⟩
    · simp only [hcond, ↓reduceIte, List.length_append, List.length_nil, Nat.add_zero]
      regs_frame
    · simp only [hcond, ↓reduceIte, List.append_nil] at hidx ⊢
      have := hsm idx hidx
      refine ⟨?_, ?_, ?_⟩ <;> mem_frame
    · have hi4 := hne4 hi
      have hi0 := hne0 hi
      regs_frame

private theorem pairwise_append_ite_two {α : Type*} {R : α → α → Prop} {xs : List α}
    {p₁ p₂ : Prop} [Decidable p₁] [Decidable p₂] {a b : α}
    (hxs : xs.Pairwise R) (ha : p₁ → ∀ x ∈ xs, R x a) (hb : p₂ → ∀ x ∈ xs, R x b)
    (hab : p₁ → p₂ → R a b) :
    (xs ++ (if p₁ then [a] else []) ++ (if p₂ then [b] else [])).Pairwise R := by
  split_ifs <;> simp only [List.append_nil, List.pairwise_append, List.pairwise_singleton,
    List.mem_append, List.mem_singleton, forall_eq, true_and]
  · exact ⟨⟨hxs, fun x hx => ha ‹_› x hx⟩, fun x hx => hx.elim (hb ‹_› x) (· ▸ hab ‹_› ‹_›)⟩
  · exact ⟨hxs, fun x hx => ha ‹_› x hx⟩
  · exact ⟨hxs, fun x hx => hb ‹_› x hx⟩
  · exact hxs

private theorem forall_mem_append_ite_two {α : Type*} {P : α → Prop} {xs : List α}
    {p₁ p₂ : Prop} [Decidable p₁] [Decidable p₂] {a b : α}
    (hxs : ∀ x ∈ xs, P x) (ha : p₁ → P a) (hb : p₂ → P b) :
    ∀ x ∈ xs ++ (if p₁ then [a] else []) ++ (if p₂ then [b] else []), P x := by
  intro x hx
  split_ifs at hx <;> simp only [List.append_nil, List.mem_append, List.mem_singleton] at hx
  · rcases hx with (h | rfl) | rfl
    · exact hxs x h
    · exact ha ‹_›
    · exact hb ‹_›
  · rcases hx with h | rfl
    · exact hxs x h
    · exact ha ‹_›
  · rcases hx with h | rfl
    · exact hxs x h
    · exact hb ‹_›
  · exact hxs x hx

private theorem domDfsStep_half_pot_le {I : ZeroTriangleInstance} {b0 ds : ℕ} {π : List ℕ}
    {f : DomFrame} (hsz : f.l + 2 ≤ f.r) (L R : List ℕ) :
    let mid := (f.l + f.r) / 2
    let listL : List DomFrame := if f.l + 1 < mid then [⟨f.c, f.l, mid, L⟩] else []
    let listR : List DomFrame := if mid + 1 < f.r then [⟨f.c, mid, f.r, R⟩] else []
    (listL.map (domFramePot I b0 ds π)).sum + (listR.map (domFramePot I b0 ds π)).sum ≤
      (90 * (Nat.log 2 (2 * I.t) + 1) + 150) * (f.r - f.l) *
          domPot (ds - 1 - f.c) (Nat.clog 2 (f.r - f.l) - 1) +
        (40 * (Nat.log 2 ds + 1) + 70) *
          ((domFramePairs I b0 ds π L).card + (domFramePairs I b0 ds π R).card) := by
  dsimp only
  set mid := (f.l + f.r) / 2
  set Brec := 90 * (Nat.log 2 (2 * I.t) + 1) + 150
  set Cbs := 40 * (Nat.log 2 ds + 1) + 70
  have hclog_half := clog_half_le (by omega : 2 ≤ f.r - f.l)
  have hhalf (a b : ℕ) (P : List ℕ) (hc : Nat.clog 2 (b - a) ≤ Nat.clog 2 (f.r - f.l) - 1) :
      ((if a + 1 < b then [(⟨f.c, a, b, P⟩ : DomFrame)] else []).map
        (domFramePot I b0 ds π)).sum ≤
        Brec * (b - a) * domPot (ds - 1 - f.c) (Nat.clog 2 (f.r - f.l) - 1) +
          Cbs * (domFramePairs I b0 ds π P).card := by
    split_ifs
    · simp only [List.map_singleton, List.sum_singleton, domFramePot]
      have hmul := Nat.mul_le_mul_left (Brec * (b - a))
        (domPot_mono_right (rem := ds - 1 - f.c) hc)
      dsimp only [Brec, Cbs] at hmul ⊢
      omega
    · simp
  have hL_pot := hhalf f.l mid L
    (by rw [show mid - f.l = (f.r - f.l) / 2 by omega]; exact hclog_half.1)
  have hR_pot := hhalf mid f.r R
    (by rw [show f.r - mid = (f.r - f.l) - (f.r - f.l) / 2 by omega]; exact hclog_half.2)
  have hsum_eq : Brec * (mid - f.l) * domPot (ds - 1 - f.c) (Nat.clog 2 (f.r - f.l) - 1) +
      Brec * (f.r - mid) * domPot (ds - 1 - f.c) (Nat.clog 2 (f.r - f.l) - 1) =
      Brec * (f.r - f.l) * domPot (ds - 1 - f.c) (Nat.clog 2 (f.r - f.l) - 1) := by
    rw [← show (mid - f.l) + (f.r - mid) = f.r - f.l by omega]
    ring
  have hmul_c : Cbs * (domFramePairs I b0 ds π L).card + Cbs * (domFramePairs I b0 ds π R).card =
      Cbs * ((domFramePairs I b0 ds π L).card + (domFramePairs I b0 ds π R).card) := by ring
  dsimp only [Brec, Cbs] at hL_pot hR_pot hsum_eq hmul_c ⊢
  linarith

private theorem domDfsStep_restLR_props {I : ZeroTriangleInstance} {M work d b0 ds : ℕ}
    {π : List ℕ} {mem : ℕ → ℕ} {rest : List DomFrame} {f : DomFrame}
    {done : Finset (Fin I.t × Fin I.t)}
    (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t)
    (hbound : ∀ a b, (I.wAB a b).natAbs ≤ M ∧ (I.wBC a b).natAbs ≤ M ∧ (I.wAC a b).natAbs ≤ M)
    (hf_val : DomFrameValid I M work d b0 ds π f mem)
    (hrest_val : ∀ g ∈ rest, DomFrameValid I M work d b0 ds π g mem)
    (hmono : (rest ++ [f]).Pairwise (fun f₁ f₂ => f₁.c ≤ f₂.c))
    (hdisj : (rest ++ [f]).Pairwise (fun f₁ f₂ => f₁.c = f₂.c → f₁.r ≤ f₂.l ∨ f₂.r ≤ f₁.l))
    (hpdisj : stackPairsDisjoint I b0 ds π (rest ++ [f]))
    (hddisj : Disjoint done (stackPairs I b0 ds π (rest ++ [f]))) :
    let mid := (f.l + f.r) / 2; let L := f.pts.take (mid - f.l); let R := f.pts.drop (mid - f.l)
    let redPts := L.filter (fun p => decide (p < I.t))
    let bluePts := R.filter (fun p => !decide (p < I.t)); let crossPts := redPts ++ bluePts
    let fL : DomFrame := ⟨f.c, f.l, mid, L⟩; let fR : DomFrame := ⟨f.c, mid, f.r, R⟩
    let listL : List DomFrame := if f.l + 1 < mid then [fL] else []
    let listR : List DomFrame := if mid + 1 < f.r then [fR] else []
    let restLR := rest ++ listL ++ listR
    crossPts.Nodup ∧
    (∀ a, a < I.t → a ∈ redPts → ∀ b, b < I.t → I.t + b ∈ bluePts →
      domCoordKey I M b0 π f.c a ≤ domCoordKey I M b0 π f.c (I.t + b)) ∧
    restLR.Pairwise (fun f₁ f₂ => f₁.c ≤ f₂.c) ∧
    restLR.Pairwise (fun f₁ f₂ => f₁.c = f₂.c → f₁.r ≤ f₂.l ∨ f₂.r ≤ f₁.l) ∧
    (∀ g ∈ restLR, g.c ≤ f.c) ∧
    (∀ g ∈ restLR, DomFrameValid I M work d b0 ds π g mem) ∧
    stackPairsDisjoint I b0 ds π restLR ∧
    Disjoint done (stackPairs I b0 ds π restLR) ∧
    Disjoint (stackPairs I b0 ds π restLR) (domFramePairs I b0 ds π crossPts) ∧
    stackPairs I b0 ds π (rest ++ [f]) =
      stackPairs I b0 ds π restLR ∪ domFramePairs I b0 ds π crossPts ∧
    (domFramePairs I b0 ds π f.pts).card =
      (domFramePairs I b0 ds π L).card + (domFramePairs I b0 ds π R).card +
        (domFramePairs I b0 ds π crossPts).card ∧
    (listL.map (domFramePot I b0 ds π)).sum + (listR.map (domFramePot I b0 ds π)).sum ≤
      (90 * (Nat.log 2 (2 * I.t) + 1) + 150) * (f.r - f.l) *
          domPot (ds - 1 - f.c) (Nat.clog 2 (f.r - f.l) - 1) +
        (40 * (Nat.log 2 ds + 1) + 70) *
          ((domFramePairs I b0 ds π L).card + (domFramePairs I b0 ds π R).card) := by
  dsimp only
  set mid := (f.l + f.r) / 2
  set L := f.pts.take (mid - f.l)
  set R := f.pts.drop (mid - f.l)
  set redPts := L.filter (fun p => decide (p < I.t))
  set bluePts := R.filter (fun p => !decide (p < I.t))
  set crossPts := redPts ++ bluePts
  let fL : DomFrame := ⟨f.c, f.l, mid, L⟩
  let fR : DomFrame := ⟨f.c, mid, f.r, R⟩
  have hord : f.l < mid ∧ mid < f.r := by
    have := hf_val.len_ge
    omega
  have hL_len : L.length = mid - f.l := by
    simp only [L, List.length_take, hf_val.pts_len]
    omega
  have hR_len : R.length = f.r - mid := by
    simp only [R, List.length_drop, hf_val.pts_len]
    omega
  obtain ⟨hL_nd, hR_nd, hcross_nd, hL_pw, hR_pw, hcross_key,
      hdisj_LR, hdisj_LC, hdisj_RC, hsplit_eq⟩ :=
    domFramePairs_split hπ_perm hb0_ds (by have := hf_val.c_lt; omega) hf_val.nodup hbound
      hf_val.sorted (m := mid - f.l)
  have hrest_c_le : ∀ g ∈ rest, g.c ≤ f.c := fun g hg =>
    (List.pairwise_append.mp hmono).2.2 g hg f (List.mem_singleton_self _)
  have hrest_disj_f : ∀ g ∈ rest, g.c = f.c → g.r ≤ f.l ∨ f.r ≤ g.l := fun g hg =>
    (List.pairwise_append.mp hdisj).2.2 g hg f (List.mem_singleton_self _)
  have hL_val (h1 : f.l + 1 < mid) : DomFrameValid I M work d b0 ds π fL mem :=
    ⟨hf_val.c_lt, h1, Nat.le_trans (le_of_lt hord.2) hf_val.r_le, hL_len, fun q => by
        have hq : q.val < L.length := q.isLt
        simpa only [Block.read, fL, L, Fin.getElem_fin, List.getElem_take] using
          hf_val.holds.get q.val (by have := hf_val.pts_len; omega),
      hL_nd, fun p hp => hf_val.lt_two_t p (List.mem_of_mem_take hp), hL_pw,
      fun a ha haL b hb hbL r' hr' =>
        hf_val.pre_dom a ha (List.mem_of_mem_take haL) b hb (List.mem_of_mem_take hbL) r' hr'⟩
  have hR_val (h2 : mid + 1 < f.r) : DomFrameValid I M work d b0 ds π fR mem :=
    ⟨hf_val.c_lt, h2, hf_val.r_le, hR_len, fun q => by
        have hq : q.val < R.length := q.isLt
        have hq' := hf_val.holds.get (mid - f.l + q.val) (by have := hf_val.pts_len; omega)
        rw [show chanLevelBase work d I.t + f.c * (2 * I.t) + f.l + (mid - f.l + q.val) =
          chanLevelBase work d I.t + f.c * (2 * I.t) + mid + q.val by omega] at hq'
        simpa only [Block.read, fR, R, Fin.getElem_fin, List.getElem_drop] using hq',
      hR_nd, fun p hp => hf_val.lt_two_t p (List.mem_of_mem_drop hp), hR_pw,
      fun a ha haR b hb hbR r' hr' =>
        hf_val.pre_dom a ha (List.mem_of_mem_drop haR) b hb (List.mem_of_mem_drop hbR) r' hr'⟩
  have hsp_ite {g : DomFrame} {cond : Prop} [Decidable cond] (hlo : ¬cond → g.pts.length ≤ 1) :
      stackPairs I b0 ds π (if cond then [g] else []) = domFramePairs I b0 ds π g.pts := by
    split_ifs with h
    · simp [stackPairs]
    · simp [stackPairs, domFramePairs_eq_empty_of_length_le_one (hlo h)]
  have hsp_st : stackPairs I b0 ds π (rest ++ [f]) =
      stackPairs I b0 ds π rest ∪ domFramePairs I b0 ds π f.pts := by
    simp [stackPairs_append, stackPairs]
  have hsp_LR : stackPairs I b0 ds π
      (rest ++ (if f.l + 1 < mid then [fL] else []) ++ (if mid + 1 < f.r then [fR] else [])) =
      stackPairs I b0 ds π rest ∪ domFramePairs I b0 ds π L ∪ domFramePairs I b0 ds π R := by
    simp only [stackPairs_append,
      hsp_ite (g := fL) (cond := f.l + 1 < mid) (fun h => by dsimp only [fL]; omega),
      hsp_ite (g := fR) (cond := mid + 1 < f.r) (fun h => by dsimp only [fR]; omega), fL, fR]
  have hsub_L := hsplit_eq ▸ Finset.subset_union_left.trans Finset.subset_union_left
  have hsub_R := hsplit_eq ▸ Finset.subset_union_right.trans Finset.subset_union_left
  refine ⟨hcross_nd, hcross_key,
    pairwise_append_ite_two (List.pairwise_append.mp hmono).1 (fun _ => hrest_c_le)
      (fun _ => hrest_c_le) (fun _ _ => le_rfl),
    pairwise_append_ite_two (List.pairwise_append.mp hdisj).1
      (fun _ a ha hce => (hrest_disj_f a ha hce).elim Or.inl
        fun h => Or.inr (Nat.le_trans (le_of_lt hord.2) h))
      (fun _ a ha hce => (hrest_disj_f a ha hce).elim
        (fun h => Or.inl (Nat.le_trans h (le_of_lt hord.1))) Or.inr)
      (fun _ _ _ => Or.inl le_rfl),
    forall_mem_append_ite_two hrest_c_le (fun _ => le_rfl) (fun _ => le_rfl),
    forall_mem_append_ite_two hrest_val hL_val hR_val,
    pairwise_append_ite_two (List.pairwise_append.mp hpdisj).1
      (fun _ a ha => ((List.pairwise_append.mp hpdisj).2.2 a ha f
        (List.mem_singleton_self _)).mono_right hsub_L)
      (fun _ a ha => ((List.pairwise_append.mp hpdisj).2.2 a ha f
        (List.mem_singleton_self _)).mono_right hsub_R)
      (fun _ _ => hdisj_LR),
    by
      rw [hsp_LR]
      rw [hsp_st, Finset.disjoint_union_right] at hddisj
      exact Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hddisj.1, hddisj.2.mono_right hsub_L⟩,
         hddisj.2.mono_right hsub_R⟩,
    hsp_LR ▸ Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨(Finset.disjoint_left.mpr fun p hp =>
          let ⟨g, hg, hpg⟩ := mem_stackPairs_iff.mp hp
          Finset.disjoint_left.mp ((List.pairwise_append.mp hpdisj).2.2 g hg f
            (List.mem_singleton_self _)) hpg).mono_right (hsplit_eq ▸ Finset.subset_union_right),
        hdisj_LC⟩, hdisj_RC⟩,
    by dsimp only [fL, fR] at hsp_LR
       simp only [hsp_st, hsp_LR, hsplit_eq, Finset.union_assoc, L, R, crossPts, redPts, bluePts],
    by rw [hsplit_eq,
         Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_LC, hdisj_RC⟩),
         Finset.card_union_of_disjoint hdisj_LR],
    domDfsStep_half_pot_le hf_val.len_ge L R⟩

private theorem exec_domDfsStep_recChild {w bAB bBC bAC M work d b0 ds initAns c : ℕ}
    {I : ZeroTriangleInstance} {π redPts bluePts : List ℕ} {xmem : ℕ → ℕ}
    {restLR : List DomFrame} {done : Finset (Fin I.t × Fin I.t)} (u₄ : Data 44)
    (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t) (hds_le : ds ≤ d)
    (hdisj : bAB + I.t * I.t ≤ work ∧ bBC + I.t * I.t ≤ work ∧ bAC + I.t * I.t ≤ work)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work d I.t + 3 * d * I.t + I.t * I.t + 2 * I.t + 4))
    (hrec : c + 1 < ds - 1) (hnR_pos : 0 < redPts.length) (hnB_pos : 0 < bluePts.length)
    (hlen_le : (redPts ++ bluePts).length ≤ 2 * I.t)
    (hcross_nd : (redPts ++ bluePts).Nodup)
    (hcross_lt2t : ∀ p ∈ redPts ++ bluePts, p < 2 * I.t)
    (hred_lt : ∀ p ∈ redPts, p < I.t) (hblue_ge : ∀ p ∈ bluePts, I.t ≤ p)
    (hpre_dom : ∀ a, a < I.t → a ∈ redPts → ∀ b, b < I.t → I.t + b ∈ bluePts →
      ∀ r' < c, domCoordKey I M b0 π r' a ≤ domCoordKey I M b0 π r' (I.t + b))
    (hcross_key : ∀ a, a < I.t → a ∈ redPts → ∀ b, b < I.t → I.t + b ∈ bluePts →
      domCoordKey I M b0 π c a ≤ domCoordKey I M b0 π c (I.t + b))
    (hu4_ctx : ChanDomCtx I bAB bBC bAC M work d b0 ds π u₄)
    (hu4_mod : Modifies (chanDfsFootprint work d I.t) xmem u₄.mem)
    (hu4_cross : Block.HoldsList (chanTmpPtsBase work d I.t) (redPts ++ bluePts) u₄.mem)
    (hu4_c : u₄.regs zCoord = c + 1) (hu4_K : u₄.regs zK = (redPts ++ bluePts).length)
    (hu4_sp : u₄.regs zSp = restLR.length)
    (hu4_sm : ∀ idx (hidx : idx < restLR.length),
      u₄.mem (chanStackBase work d I.t + 3 * idx) = restLR[idx].c ∧
      u₄.mem (chanStackBase work d I.t + 3 * idx + 1) = restLR[idx].l ∧
      u₄.mem (chanStackBase work d I.t + 3 * idx + 2) = restLR[idx].r)
    (hLR_mono : restLR.Pairwise (fun f₁ f₂ => f₁.c ≤ f₂.c))
    (hLR_disj : restLR.Pairwise (fun f₁ f₂ => f₁.c = f₂.c → f₁.r ≤ f₂.l ∨ f₂.r ≤ f₁.l))
    (hLR_cle : ∀ g ∈ restLR, g.c ≤ c)
    (hu4_LR_val : ∀ g ∈ restLR, DomFrameValid I M work d b0 ds π g u₄.mem)
    (hLR_pdisj : stackPairsDisjoint I b0 ds π restLR)
    (hLR_ddisj : Disjoint done (stackPairs I b0 ds π restLR))
    (hLR_cdisj : Disjoint (stackPairs I b0 ds π restLR)
      (domFramePairs I b0 ds π (redPts ++ bluePts)))
    (hcover : done ∪ (stackPairs I b0 ds π restLR ∪
        domFramePairs I b0 ds π (redPts ++ bluePts)) =
      domFramePairs I b0 ds π (List.range (2 * I.t)))
    (hdone_cdisj : Disjoint done (domFramePairs I b0 ds π (redPts ++ bluePts)))
    (hu4_ans : u₄.regs zAns = 1 ↔ initAns = 1 ∨ ∃ p ∈ done, SlabHasHit I b0 ds p.1 p.2) :
    ∃ y, ExecWithin w domDfsRecChildCode u₄ y
        (90 * (redPts ++ bluePts).length * (Nat.log 2 (redPts ++ bluePts).length + 1) +
          47 * (redPts ++ bluePts).length + 73) ∧
      ∃ fC : DomFrame, fC.c = c + 1 ∧ fC.l = 0 ∧ fC.r = (redPts ++ bluePts).length ∧
        domFramePairs I b0 ds π fC.pts = domFramePairs I b0 ds π (redPts ++ bluePts) ∧
        DomStackInv I bAB bBC bAC M work d b0 ds initAns π xmem (restLR ++ [fC], done) y := by
  set crossPts := redPts ++ bluePts
  have hπ_len : π.length ≤ d := (hπ_perm.length_eq.trans List.length_range).trans_le hds_le
  have h3dt : 3 * d * I.t = 3 * (d * I.t) := Nat.mul_assoc 3 d I.t
  have hrec_ub : (c + 1) * (2 * I.t) + crossPts.length ≤ d * (2 * I.t) := by
    have := Nat.mul_le_mul_right (2 * I.t) (show c + 2 ≤ d by omega)
    nlinarith
  have hsp_C_lt : restLR.length < d * I.t := by
    have h1 := domStack_length_le restLR (fun g hg => let hv := hu4_LR_val g hg
      ⟨Nat.lt_succ_of_le (hLR_cle g hg), hv.len_ge, hv.r_le⟩) hLR_disj
    have ht_pos : 0 < I.t := Nat.lt_of_lt_of_le (by omega)
      (hred_lt _ (List.head_mem (List.ne_nil_of_length_pos hnR_pos)))
    have := Nat.mul_le_mul_right I.t (show c + 2 ≤ d by omega)
    nlinarith
  obtain ⟨u₅, hu5_ex, sortedCross, hu5_mod, hu5_hold, hu5_perm, hu5_pw, hu5_reg⟩ :=
    exec_buildCoordKeysAndSortCode (I := I) (M := M) (b0 := b0) (ds := ds) (c := c + 1)
      (sz := crossPts.length) u₄ rfl hu4_ctx.mat hu4_ctx.π_hold hπ_perm hb0_ds hds_le (by omega)
      rfl hlen_le hcross_lt2t hu4_cross hdisj hu4_ctx.rT hu4_ctx.rAB hu4_ctx.rBC hu4_ctx.rM
      hu4_ctx.rTwoM hu4_ctx.rWork hu4_ctx.rD hu4_ctx.rB0 hu4_ctx.rZero hu4_ctx.rOne hu4_ctx.rTwo
      hu4_c hu4_K hfit_val (hfit_addr.of_le (by omega))
  let l5 {r : Fin 44} (hr : r.val < 26) {v} (h : u₄.regs r = v) := (hu5_reg r hr).trans h
  obtain ⟨y, hy_ex, hy_mod, hym0, hym1, hym2, hy_sp, hy_reg⟩ :=
    exec_domDfsPushCode (rc := zCoord) (rl := zZero) (rr := zK) (sp := restLR.length) u₅
      (by decide) (by decide) (by decide) (l5 (by decide) hu4_ctx.rT) (l5 (by decide) hu4_ctx.rWork)
      (l5 (by decide) hu4_ctx.rD) (l5 (by decide) hu4_ctx.rOne) (l5 (by decide) hu4_sp)
      (l5 (by decide) hu4_c) (l5 (by decide) hu4_ctx.rZero) (l5 (by decide) hu4_K)
      (hfit_addr.of_le (by omega))
  let fC : DomFrame := ⟨c + 1, 0, crossPts.length, sortedCross⟩
  have hpairs_fC : domFramePairs I b0 ds π sortedCross = domFramePairs I b0 ds π crossPts :=
    Finset.ext fun p => by simp only [domFramePairs, Finset.mem_filter, hu5_perm.mem_iff]
  have hy_u4_r (r : Fin 44) (hr : r.val < 26) (hne : r ≠ zSp) : y.regs r = u₄.regs r :=
    (hy_reg r hr hne).trans (hu5_reg r hr)
  have hfC_val : DomFrameValid I M work d b0 ds π fC y.mem := by
    refine ⟨hrec, by simp only [fC, crossPts, List.length_append]; omega, hlen_le,
      by simp only [fC, hu5_perm.length_eq, Nat.sub_zero], fun q => ?_,
      hu5_perm.nodup_iff.mpr hcross_nd, fun p hp => hcross_lt2t p (hu5_perm.subset hp),
      hu5_pw, fun a ha haC b hb hbC r' hr' => ?_⟩
    · dsimp only [Block.read, fC]
      have hq : q.val < crossPts.length := hu5_perm.length_eq ▸ q.isLt
      have hlt_sb := chanLevel_add_lt_stackBase (work := work) (d := d)
        (show c + 1 < d by omega) (show 0 + q.val < 2 * I.t by omega)
      rw [Nat.add_zero, Modifies.block_iff.mp hy_mod _ (by dsimp only; omega)]
      exact hu5_hold q
    · have haRed : a ∈ redPts := (List.mem_append.mp (hu5_perm.subset haC)).resolve_right
        fun h => Nat.not_lt.mpr (hblue_ge a h) ha
      have hbBlue : I.t + b ∈ bluePts := (List.mem_append.mp (hu5_perm.subset hbC)).resolve_left
        fun h => Nat.not_le.mpr (hred_lt (I.t + b) h) (Nat.le_add_right _ _)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr') with hrc | rfl
      · exact hpre_dom a ha haRed b hb hbBlue r' hrc
      · exact hcross_key a ha haRed b hb hbBlue
  refine ⟨y, (hu5_ex.seq hy_ex).mono (by omega), fC, rfl, rfl, rfl, hpairs_fC,
    ⟨hu4_ctx.of_mem_eq (by mem_frame) hdisj hπ_len (by regs_frame)
        (by rw [hy_u4_r zAns (by decide) (by decide)]; exact hu4_ctx.ans_le),
      by dsimp only [chanDfsFootprint] at hu4_mod ⊢; mem_frame,
      by rw [hy_sp, List.length_append, List.length_singleton],
      fun idx hidx => by
        by_cases hlt : idx < restLR.length
        · simp only [List.getElem_append_left hlt]
          have hm := hu4_sm idx hlt
          have hne (o : ℕ) (ho : o < 3) : y.mem (chanStackBase work d I.t + 3 * idx + o) =
              u₄.mem (chanStackBase work d I.t + 3 * idx + o) := by mem_frame
          exact ⟨(hne 0 (by omega)).trans hm.1, (hne 1 (by omega)).trans hm.2.1,
            (hne 2 (by omega)).trans hm.2.2⟩
        · have heq : idx = restLR.length := by simp at hidx; omega
          subst heq
          simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton, fC]
          exact ⟨hym0, hym1, hym2⟩,
      List.pairwise_append.mpr ⟨hLR_mono, List.pairwise_singleton _ _, fun a ha b hb =>
        List.mem_singleton.mp hb ▸ Nat.le_succ_of_le (hLR_cle a ha)⟩,
      List.pairwise_append.mpr ⟨hLR_disj, List.pairwise_singleton _ _, fun a ha b hb hce => by
        rw [List.mem_singleton.mp hb] at hce
        exact absurd hce (Nat.ne_of_lt (Nat.lt_succ_of_le (hLR_cle a ha)))⟩,
      fun g hg => by
        rcases List.mem_append.mp hg with hg | hg
        · refine domFrameValid_of_mem_eq (hu4_LR_val g hg) fun q hq => ?_
          have hgv := hu4_LR_val g hg
          have hqlt : g.l + q < 2 * I.t := by have := hgv.pts_len; have := hgv.r_le; omega
          have hlt_c1 := chanLevel_add_lt_of_lt (work := work) (d := d)
            (Nat.lt_succ_of_le (hLR_cle g hg)) hqlt
          have hlt_sb := chanLevel_add_lt_stackBase (work := work) (d := d)
            (Nat.lt_of_lt_of_le hgv.c_lt (by omega)) hqlt
          exact (Modifies.block_iff.mp hy_mod _ (by dsimp only; omega)).trans
            (hu5_mod _ (by simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, not_or,
              chanKeyBase, chanLevelBase, Nat.succ_eq_add_one] at hlt_c1 ⊢; omega))
        · exact List.mem_singleton.mp hg ▸ hfC_val,
      List.pairwise_append.mpr ⟨hLR_pdisj, List.pairwise_singleton _ _, fun a ha b hb => by
        rw [List.mem_singleton.mp hb, show fC.pts = sortedCross from rfl, hpairs_fC]
        exact hLR_cdisj.mono_left fun p hp => mem_stackPairs_iff.mpr ⟨a, ha, hp⟩⟩,
      by
        simp only [stackPairs_append, stackPairs, Finset.union_empty, fC, hpairs_fC]
        exact Finset.disjoint_union_right.mpr ⟨hLR_ddisj, hdone_cdisj⟩,
      by
        simp only [stackPairs_append, stackPairs, Finset.union_empty, fC, hpairs_fC]
        exact hcover,
      (hy_u4_r zAns (by decide) (by decide)).symm ▸ hu4_ans⟩⟩

private theorem exec_domDfsStep_baseCase {w bAB bBC bAC M work d b0 ds initAns c : ℕ}
    {I : ZeroTriangleInstance} {π redPts bluePts : List ℕ} {xmem : ℕ → ℕ}
    {restLR : List DomFrame} {done : Finset (Fin I.t × Fin I.t)} (u₄ : Data 44)
    (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t) (hds_le : ds ≤ d)
    (hdisj : bAB + I.t * I.t ≤ work ∧ bBC + I.t * I.t ≤ work ∧ bAC + I.t * I.t ≤ work)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work d I.t + 3 * d * I.t + I.t * I.t + 2 * I.t + 4))
    (hc_last : c + 1 = ds - 1)
    (hlen_le : redPts.length + bluePts.length ≤ 2 * I.t)
    (hcross_nd : (redPts ++ bluePts).Nodup)
    (hred_lt : ∀ p ∈ redPts, p < I.t) (hblue_rng : ∀ p ∈ bluePts, I.t ≤ p ∧ p < 2 * I.t)
    (hpre_dom : ∀ a, a < I.t → a ∈ redPts → ∀ b, b < I.t → I.t + b ∈ bluePts →
      ∀ r' < c, domCoordKey I M b0 π r' a ≤ domCoordKey I M b0 π r' (I.t + b))
    (hcross_key : ∀ a, a < I.t → a ∈ redPts → ∀ b, b < I.t → I.t + b ∈ bluePts →
      domCoordKey I M b0 π c a ≤ domCoordKey I M b0 π c (I.t + b))
    (hu4_ctx : ChanDomCtx I bAB bBC bAC M work d b0 ds π u₄)
    (hu4_mod : Modifies (chanDfsFootprint work d I.t) xmem u₄.mem)
    (hu4_cross : Block.HoldsList (chanTmpPtsBase work d I.t) (redPts ++ bluePts) u₄.mem)
    (hu4_J : u₄.regs zJ = redPts.length) (hu4_K : u₄.regs zK = redPts.length + bluePts.length)
    (hu4_sp : u₄.regs zSp = restLR.length)
    (hu4_sm : ∀ idx (hidx : idx < restLR.length),
      u₄.mem (chanStackBase work d I.t + 3 * idx) = restLR[idx].c ∧
      u₄.mem (chanStackBase work d I.t + 3 * idx + 1) = restLR[idx].l ∧
      u₄.mem (chanStackBase work d I.t + 3 * idx + 2) = restLR[idx].r)
    (hLR_mono : restLR.Pairwise (fun f₁ f₂ => f₁.c ≤ f₂.c))
    (hLR_disj : restLR.Pairwise (fun f₁ f₂ => f₁.c = f₂.c → f₁.r ≤ f₂.l ∨ f₂.r ≤ f₁.l))
    (hu4_LR_val : ∀ g ∈ restLR, DomFrameValid I M work d b0 ds π g u₄.mem)
    (hLR_pdisj : stackPairsDisjoint I b0 ds π restLR)
    (hLR_ddisj : Disjoint done (stackPairs I b0 ds π restLR))
    (hLR_cdisj : Disjoint (stackPairs I b0 ds π restLR)
      (domFramePairs I b0 ds π (redPts ++ bluePts)))
    (hcover : done ∪ (stackPairs I b0 ds π restLR ∪
        domFramePairs I b0 ds π (redPts ++ bluePts)) =
      domFramePairs I b0 ds π (List.range (2 * I.t)))
    (hu4_ans : u₄.regs zAns = 1 ↔ initAns = 1 ∨ ∃ p ∈ done, SlabHasHit I b0 ds p.1 p.2) :
    ∃ y, ExecWithin w domDfsBaseCaseCode u₄ y
        ((domFramePairs I b0 ds π (redPts ++ bluePts)).card * (40 * (Nat.log 2 ds + 1) + 70) +
          12 * redPts.length + 12) ∧
      DomStackInv I bAB bBC bAC M work d b0 ds initAns π xmem
        (restLR, done ∪ domFramePairs I b0 ds π (redPts ++ bluePts)) y := by
  set crossPts := redPts ++ bluePts
  have hπ_len : π.length ≤ d := (hπ_perm.length_eq.trans List.length_range).trans_le hds_le
  have hmatch_all : ∀ a (ha : a < I.t), a ∈ redPts → ∀ b (hb : b < I.t), I.t + b ∈ bluePts →
      SlabPairMatches I b0 ds π ⟨a, ha⟩ ⟨b, hb⟩ := fun a ha haR b hb hbB =>
    (slabPairMatches_iff_forall_domCoordKey hπ_perm hb0_ds hu4_ctx.mat.bound ⟨a, ha⟩ ⟨b, hb⟩).mpr
      fun r' hr' => by
        rcases Nat.lt_or_eq_of_le (by omega : r' ≤ c) with hlt | rfl
        · exact hpre_dom a ha haR b hb hbB r' hlt
        · exact hcross_key a ha haR b hb hbB
  have hmem_cross_pairs (p : Fin I.t × Fin I.t) :
      p ∈ domFramePairs I b0 ds π crossPts ↔ p.1.val ∈ redPts ∧ I.t + p.2.val ∈ bluePts := by
    have hmr : p.1.val ∈ crossPts ↔ p.1.val ∈ redPts :=
      ⟨fun h => (List.mem_append.mp h).resolve_right fun hb => by have := (hblue_rng _ hb).1; omega,
       List.mem_append_left _⟩
    have hmb : I.t + p.2.val ∈ crossPts ↔ I.t + p.2.val ∈ bluePts :=
      ⟨fun h => (List.mem_append.mp h).resolve_left fun hr => by have := hred_lt _ hr; omega,
       List.mem_append_right _⟩
    simp only [domFramePairs, Finset.mem_filter, Finset.mem_univ, true_and, hmr, hmb]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hmatch_all _ p.1.isLt h.1 _ p.2.isLt h.2⟩⟩
  obtain ⟨y, hy_ex, hy_m, hy_ans_le, hy_ans_iff, hy_reg⟩ :=
    exec_domDfsBaseCaseCode u₄ hu4_ctx.mat hu4_ctx.π_hold hπ_perm hb0_ds hds_le hu4_cross hlen_le
      hred_lt hblue_rng hmatch_all hu4_ctx.rT hu4_ctx.rAB hu4_ctx.rBC hu4_ctx.rAC hu4_ctx.rM
      hu4_ctx.rWork hu4_ctx.rD hu4_ctx.rB0 hu4_ctx.rDs hu4_ctx.rZero hu4_ctx.rOne hu4_ctx.rTwo
      hu4_ctx.rThreeM hu4_J hu4_K hu4_ctx.ans_le hfit_val (hfit_addr.of_le (by omega)) hdisj
  obtain ⟨hred_nd, hblue_nd, _⟩ := List.nodup_append.mp hcross_nd
  have hcross_card : (domFramePairs I b0 ds π crossPts).card = redPts.length * bluePts.length := by
    rw [← List.toFinset_card_of_nodup hred_nd, ← List.toFinset_card_of_nodup hblue_nd,
      ← Finset.card_product]
    refine Finset.card_bij (fun p _ => (p.1.val, I.t + p.2.val))
      (fun p hp => by simpa only [Finset.mem_product, List.mem_toFinset, hmem_cross_pairs] using hp)
      (fun p₁ _ p₂ _ h => Prod.ext (Fin.ext (congrArg Prod.fst h))
        (Fin.ext (by
          have := congrArg Prod.snd h
          dsimp only at this
          omega)))
      fun q hq => by
        simp only [Finset.mem_product, List.mem_toFinset] at hq
        have hbr := hblue_rng _ hq.2
        exact ⟨(⟨q.1, hred_lt _ hq.1⟩, ⟨q.2 - I.t, by omega⟩),
          (hmem_cross_pairs _).mpr ⟨hq.1, by simpa [Nat.add_sub_cancel' hbr.1] using hq.2⟩,
          Prod.ext rfl (by
            dsimp only
            omega)⟩
  refine ⟨y, hcross_card.symm ▸ hy_ex,
    hu4_ctx.of_mem_eq (fun _ _ => congrFun hy_m _) hdisj hπ_len (by regs_frame) hy_ans_le,
    hy_m.symm ▸ hu4_mod, by rw [hy_reg zSp (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hu4_sp],
    fun idx hidx => by simpa only [hy_m] using hu4_sm idx hidx, hLR_mono, hLR_disj,
    fun g hg => by simpa only [hy_m] using hu4_LR_val g hg, hLR_pdisj,
    Finset.disjoint_union_left.mpr ⟨hLR_ddisj, hLR_cdisj.symm⟩,
    by rw [Finset.union_assoc, Finset.union_comm (domFramePairs I b0 ds π crossPts)]
       exact hcover, ?_⟩
  rw [hy_ans_iff, hu4_ans]
  simp only [Finset.mem_union, Prod.exists, hmem_cross_pairs]
  refine ⟨?_, ?_⟩
  · rintro ((h0 | ⟨a, b, hp, hh⟩) | ⟨a, ha, b, hb, hh⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨a, b, Or.inl hp, hh⟩
    · exact Or.inr ⟨a, b, Or.inr ⟨ha, hb⟩, hh⟩
  · rintro (h0 | ⟨a, b, hp | ⟨ha, hb⟩, hh⟩)
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr ⟨a, b, hp, hh⟩)
    · exact Or.inr ⟨a, ha, b, hb, hh⟩

private theorem exec_domDfsPopSplitCollect {w bAB bBC bAC M work d b0 ds initAns : ℕ}
    {I : ZeroTriangleInstance} {π : List ℕ} {xmem : ℕ → ℕ}
    {rest : List DomFrame} {f : DomFrame} {done : Finset (Fin I.t × Fin I.t)} (x : Data 44)
    (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t) (hds_le : ds ≤ d)
    (hdisj : bAB + I.t * I.t ≤ work ∧ bBC + I.t * I.t ≤ work ∧ bAC + I.t * I.t ≤ work)
    (hfit_addr : Fits w (chanStackBase work d I.t + 3 * d * I.t + I.t * I.t + 2 * I.t + 4))
    (hinv : DomStackInv I bAB bBC bAC M work d b0 ds initAns π xmem (rest ++ [f], done) x)
    (hrestLR_len_le :
      (rest ++ (if f.l + 1 < (f.l + f.r) / 2 then [DomFrame.mk f.c f.l ((f.l + f.r) / 2)
          (f.pts.take ((f.l + f.r) / 2 - f.l))] else []) ++
        (if (f.l + f.r) / 2 + 1 < f.r then [DomFrame.mk f.c ((f.l + f.r) / 2) f.r
          (f.pts.drop ((f.l + f.r) / 2 - f.l))] else [])).length ≤ d * I.t)
    (hLR_val_x : ∀ g ∈ rest ++ (if f.l + 1 < (f.l + f.r) / 2 then [DomFrame.mk f.c f.l
          ((f.l + f.r) / 2) (f.pts.take ((f.l + f.r) / 2 - f.l))] else []) ++
        (if (f.l + f.r) / 2 + 1 < f.r then [DomFrame.mk f.c ((f.l + f.r) / 2) f.r
          (f.pts.drop ((f.l + f.r) / 2 - f.l))] else []),
      DomFrameValid I M work d b0 ds π g x.mem) :
    let mid := (f.l + f.r) / 2
    let redPts := (f.pts.take (mid - f.l)).filter (fun p => decide (p < I.t))
    let bluePts := (f.pts.drop (mid - f.l)).filter (fun p => !decide (p < I.t))
    let restLR := rest ++ (if f.l + 1 < mid then [DomFrame.mk f.c f.l mid
        (f.pts.take (mid - f.l))] else []) ++
      (if mid + 1 < f.r then [DomFrame.mk f.c mid f.r (f.pts.drop (mid - f.l))] else [])
    ∃ u₃, ExecWithin w domDfsPopSplitCollectCode x u₃ (12 * (f.r - f.l) + 79) ∧
      ChanDomCtx I bAB bBC bAC M work d b0 ds π u₃ ∧
      Modifies (chanDfsFootprint work d I.t) xmem u₃.mem ∧
      Block.HoldsList (chanTmpPtsBase work d I.t) (redPts ++ bluePts) u₃.mem ∧
      u₃.regs zCoord = f.c ∧ u₃.regs zJ = redPts.length ∧
      u₃.regs zK = redPts.length + bluePts.length ∧ u₃.regs zSp = restLR.length ∧
      (∀ idx (hidx : idx < restLR.length),
        u₃.mem (chanStackBase work d I.t + 3 * idx) = restLR[idx].c ∧
        u₃.mem (chanStackBase work d I.t + 3 * idx + 1) = restLR[idx].l ∧
        u₃.mem (chanStackBase work d I.t + 3 * idx + 2) = restLR[idx].r) ∧
      (∀ g ∈ restLR, DomFrameValid I M work d b0 ds π g u₃.mem) ∧
      u₃.regs zAns = x.regs zAns := by
  dsimp only
  set mid := (f.l + f.r) / 2
  set L := f.pts.take (mid - f.l)
  set R := f.pts.drop (mid - f.l)
  let fL : DomFrame := ⟨f.c, f.l, mid, L⟩
  let fR : DomFrame := ⟨f.c, mid, f.r, R⟩
  let listL : List DomFrame := if f.l + 1 < mid then [fL] else []
  let listR : List DomFrame := if mid + 1 < f.r then [fR] else []
  let restLR := rest ++ listL ++ listR
  have hf_val := hinv.frames_valid f (List.mem_append_right _ (List.mem_singleton_self _))
  have hsp_eq : x.regs zSp = rest.length + 1 := by simpa using hinv.sp_eq
  have hst_len_le : rest.length + 1 ≤ d * I.t :=
    ((by simp : (rest ++ [f]).length = rest.length + 1) ▸ domStack_length_le (rest ++ [f])
      (fun g hg => let hv := hinv.frames_valid g hg; ⟨hv.c_lt, hv.len_ge, hv.r_le⟩)
      hinv.disj_lvl).trans (Nat.mul_le_mul_right I.t (by omega))
  have hπ_len : π.length ≤ d := (hπ_perm.length_eq.trans List.length_range).trans_le hds_le
  have hinv_mod : Modifies (Block.mk (chanKeyBase work d) _).footprint xmem x.mem := hinv.mod
  have hord : f.l < mid ∧ mid < f.r := by
    have := hf_val.len_ge
    omega
  have hfr_le := hf_val.r_le
  have htop_mem : x.mem (chanStackBase work d I.t + 3 * ((rest.length + 1) - 1)) = f.c ∧
      x.mem (chanStackBase work d I.t + 3 * ((rest.length + 1) - 1) + 1) = f.l ∧
      x.mem (chanStackBase work d I.t + 3 * ((rest.length + 1) - 1) + 2) = f.r := by
    have hm := hinv.stack_mem rest.length (by simp)
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at hm
    rwa [Nat.add_sub_cancel]
  obtain ⟨u₀, hu0_ex, hu0_m, hu0_sp, hu0_c, hu0_l, hu0_r, hu0_mid, hu0_reg⟩ :=
    exec_domDfsPopCode x (by omega) hinv.ctx.rT hinv.ctx.rWork hinv.ctx.rD hinv.ctx.rOne
      hinv.ctx.rTwo hsp_eq htop_mem.1 htop_mem.2.1 htop_mem.2.2
      (hfit_addr.of_le (by rw [Nat.mul_assoc 3 d I.t]; omega))
      (hfit_addr.of_le (by dsimp only [chanStackBase]; omega))
  rw [Nat.add_sub_cancel] at hu0_sp
  have hsm_rest (idx : ℕ) (hidx : idx < rest.length) :
      u₀.mem (chanStackBase work d I.t + 3 * idx) = rest[idx].c ∧
      u₀.mem (chanStackBase work d I.t + 3 * idx + 1) = rest[idx].l ∧
      u₀.mem (chanStackBase work d I.t + 3 * idx + 2) = rest[idx].r := by
    have hm := hinv.stack_mem idx (by simp; omega)
    simp only [List.getElem_append_left hidx] at hm
    simpa only [hu0_m] using hm
  have hfit_2t : Fits w (2 * I.t + 2) := hfit_addr.of_le (by dsimp only [chanStackBase]; omega)
  obtain ⟨u₁, hu1_ex, hu1_mod, hu1_sp, hu1_sm, hu1_reg⟩ :=
    exec_domDfsCondPush (rl := zL) (rr := zMid) (fs := rest) (fNew := fL) u₀ (by decide) (by decide)
      ⟨rfl, rfl, rfl⟩ (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
      hu0_sp hu0_c hu0_l hu0_mid hsm_rest (fun _ => by omega) (hfit_addr.of_le (by omega))
      (hfit_2t.of_le (by dsimp only [fL]; omega))
  obtain ⟨u₂, hu2_ex, hu2_mod, hu2_sp, hu2_sm, hu2_reg⟩ :=
    exec_domDfsCondPush (rl := zMid) (rr := zR) (fs := rest ++ listL) (fNew := fR) u₁
      (by decide) (by decide) ⟨rfl, rfl, rfl⟩ (by regs_frame) (by regs_frame) (by regs_frame)
      (by regs_frame) hu1_sp (by regs_frame) (by regs_frame) (by regs_frame) hu1_sm
      (fun h2' => by
        have hlen_eq : restLR.length = (rest ++ listL).length + 1 := by
          simp only [restLR, listR, show mid + 1 < f.r from h2', ↓reduceIte, List.length_append,
            List.length_singleton]
        change restLR.length ≤ d * I.t at hrestLR_len_le
        omega) (hfit_addr.of_le (by omega)) (hfit_2t.of_le (by dsimp only [fR]; omega))
  have hf_holds_u2 :
      Block.HoldsList (chanLevelBase work d I.t + f.c * (2 * I.t) + f.l) f.pts u₂.mem :=
    fun q => by
      have hql : q.val < f.pts.length := q.isLt
      have hlt_sb := chanLevel_add_lt_stackBase (work := work) (d := d) (t := I.t)
        (q := f.l + q.val) (Nat.lt_of_lt_of_le hf_val.c_lt (by omega))
        (by have := hf_val.pts_len; omega)
      change u₂.mem (chanLevelBase work d I.t + f.c * (2 * I.t) + f.l + q.val) = f.pts[q.val]
      rw [show u₂.mem (chanLevelBase work d I.t + f.c * (2 * I.t) + f.l + q.val) =
        x.mem (chanLevelBase work d I.t + f.c * (2 * I.t) + f.l + q.val) by
        rw [Nat.add_assoc]
        mem_frame]
      exact hf_val.holds q
  obtain ⟨u₃, hu3_ex, hu3_mod, hu3_cross, hu3_J, hu3_K, hu3_reg⟩ :=
    exec_domDfsCollectCode u₂ hf_val.pts_len (le_of_lt hord.1) (le_of_lt hord.2) hfr_le
      (Nat.lt_of_lt_of_le hf_val.c_lt (by omega)) hf_holds_u2 (by regs_frame) (by regs_frame)
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
      (by regs_frame) (hfit_addr.of_le (by omega))
  refine ⟨u₃, (hu0_ex.seq (hu1_ex.seq (hu2_ex.seq hu3_ex))).mono (by omega),
    hinv.ctx.of_mem_eq (by mem_frame) hdisj hπ_len (by regs_frame)
      (by
        rw [show u₃.regs zAns = x.regs zAns by regs_frame]
        exact hinv.ctx.ans_le),
    by
      dsimp only [chanDfsFootprint]
      mem_frame, hu3_cross, by regs_frame, hu3_J, hu3_K,
    by regs_frame, fun idx hidx =>
      ⟨(show u₃.mem _ = u₂.mem _ by mem_frame).trans (hu2_sm idx hidx).1,
       (show u₃.mem _ = u₂.mem _ by mem_frame).trans (hu2_sm idx hidx).2.1,
       (show u₃.mem _ = u₂.mem _ by mem_frame).trans (hu2_sm idx hidx).2.2⟩,
    fun g hg => domFrameValid_of_mem_eq (hLR_val_x g hg) fun q hq => by
      have hgv := hLR_val_x g hg
      have hlt_sb := chanLevel_add_lt_stackBase (work := work) (d := d) (t := I.t) (q := g.l + q)
        (Nat.lt_of_lt_of_le hgv.c_lt (by omega)) (by have := hgv.pts_len; have := hgv.r_le; omega)
      rw [Nat.add_assoc]
      mem_frame, by regs_frame⟩

private theorem domFramePot_split_eq {I : ZeroTriangleInstance} {b0 ds : ℕ} {π : List ℕ}
    {f : DomFrame} {L R crossPts : List ℕ} (hc_lt : f.c < ds - 1) (hlen_ge : f.l + 2 ≤ f.r)
    (hcard : (domFramePairs I b0 ds π f.pts).card =
      (domFramePairs I b0 ds π L).card + (domFramePairs I b0 ds π R).card +
        (domFramePairs I b0 ds π crossPts).card) :
    let Brec := 90 * (Nat.log 2 (2 * I.t) + 1) + 150
    let Cbs := 40 * (Nat.log 2 ds + 1) + 70
    domFramePot I b0 ds π f =
      Brec * (f.r - f.l) + Brec * (f.r - f.l) * domPot (ds - 1 - f.c) (Nat.clog 2 (f.r - f.l) - 1) +
      Brec * (f.r - f.l) * domPot (ds - 1 - (f.c + 1)) (Nat.clog 2 (f.r - f.l)) +
      Cbs * ((domFramePairs I b0 ds π L).card + (domFramePairs I b0 ds π R).card) +
      Cbs * (domFramePairs I b0 ds π crossPts).card := by
  dsimp only
  have hpot_rec : 1 + domPot (ds - 1 - f.c) (Nat.clog 2 (f.r - f.l) - 1) +
      domPot (ds - 1 - (f.c + 1)) (Nat.clog 2 (f.r - f.l)) =
      domPot (ds - 1 - f.c) (Nat.clog 2 (f.r - f.l)) := by
    have h1 : ds - 1 - f.c = (ds - 1 - (f.c + 1)) + 1 := by omega
    have h2 : Nat.clog 2 (f.r - f.l) = (Nat.clog 2 (f.r - f.l) - 1) + 1 := by
      have := Nat.clog_pos Nat.one_lt_two (by omega : 1 < f.r - f.l)
      omega
    rw [h1, h2, Nat.add_sub_cancel]
    simp only [domPot]
  dsimp only [domFramePot]
  rw [hcard, ← hpot_rec]
  ring

private theorem exec_domDfsStep_emptyCross {w bAB bBC bAC M work d b0 ds initAns : ℕ}
    {I : ZeroTriangleInstance} {π redPts bluePts : List ℕ} {xmem : ℕ → ℕ}
    {restLR : List DomFrame} {done : Finset (Fin I.t × Fin I.t)} (u₃ : Data 44)
    (hπ_len : π.length ≤ d)
    (hdisj : bAB + I.t * I.t ≤ work ∧ bBC + I.t * I.t ≤ work ∧ bAC + I.t * I.t ≤ work)
    (hcross_ne : ¬(0 < redPts.length ∧ 0 < bluePts.length))
    (hred_lt : ∀ p ∈ redPts, p < I.t) (hblue_rng : ∀ p ∈ bluePts, I.t ≤ p ∧ p < 2 * I.t)
    (hu3_ctx : ChanDomCtx I bAB bBC bAC M work d b0 ds π u₃)
    (hu3_mod : Modifies (chanDfsFootprint work d I.t) xmem u₃.mem)
    (hu3_J : u₃.regs zJ = redPts.length) (hu3_K : u₃.regs zK = redPts.length + bluePts.length)
    (hu3_sp : u₃.regs zSp = restLR.length)
    (hu3_sm : ∀ idx (hidx : idx < restLR.length),
      u₃.mem (chanStackBase work d I.t + 3 * idx) = restLR[idx].c ∧
      u₃.mem (chanStackBase work d I.t + 3 * idx + 1) = restLR[idx].l ∧
      u₃.mem (chanStackBase work d I.t + 3 * idx + 2) = restLR[idx].r)
    (hLR_mono : restLR.Pairwise (fun f₁ f₂ => f₁.c ≤ f₂.c))
    (hLR_disj : restLR.Pairwise (fun f₁ f₂ => f₁.c = f₂.c → f₁.r ≤ f₂.l ∨ f₂.r ≤ f₁.l))
    (hu3_LR_val : ∀ g ∈ restLR, DomFrameValid I M work d b0 ds π g u₃.mem)
    (hLR_pdisj : stackPairsDisjoint I b0 ds π restLR)
    (hLR_ddisj : Disjoint done (stackPairs I b0 ds π restLR))
    (hcover : done ∪ (stackPairs I b0 ds π restLR ∪
        domFramePairs I b0 ds π (redPts ++ bluePts)) =
      domFramePairs I b0 ds π (List.range (2 * I.t)))
    (hu3_ans : u₃.regs zAns = 1 ↔ initAns = 1 ∨ ∃ p ∈ done, SlabHasHit I b0 ds p.1 p.2) :
    domFramePairs I b0 ds π (redPts ++ bluePts) = ∅ ∧
    WP w (ram[
      if zZero < zJ then [
        if zJ < zK then [
          zCoord ← zCoord + zOne;
          if zCoord < zMCoord then [ ⟪domDfsRecChildCode⟫ ]
          else [ ⟪domDfsBaseCaseCode⟫ ] ]
        else [ zS0 ← zS0 ] ]
      else [ zS0 ← zS0 ] ] : Code .standard 44) u₃ fun y steps =>
      steps ≤ 4 ∧ DomStackInv I bAB bBC bAC M work d b0 ds initAns π xmem (restLR, done) y := by
  have hcross_empty : domFramePairs I b0 ds π (redPts ++ bluePts) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    simp only [domFramePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hp1 : p.1.val ∈ redPts := (List.mem_append.mp hp.1).resolve_right
      fun hb => by
        have := (hblue_rng _ hb).1
        omega
    have hp2 : I.t + p.2.val ∈ bluePts := (List.mem_append.mp hp.2.1).resolve_left
      fun hr => by
        have := hred_lt _ hr
        omega
    rcases not_and_or.mp hcross_ne with h0 | h0
    · exact absurd (List.length_pos_of_mem hp1) (by omega)
    · exact absurd (List.length_pos_of_mem hp2) (by omega)
  refine ⟨hcross_empty, WP.mono' (Q := fun y t => t ≤ 4 ∧ y = u₃.set zS0 (u₃.regs zS0)) ?_
    fun y t _ ⟨ht_le, hy_eq⟩ => ⟨ht_le, ?_⟩⟩
  · by_cases hR0 : 0 < redPts.length
    · have hB0 : bluePts.length = 0 := by omega
      wram_exec [hu3_ctx.rZero, hu3_J, hu3_K, hR0, hB0]
      exact rfl
    · wram_exec [hu3_ctx.rZero, hu3_J, hR0]
      exact rfl
  · subst hy_eq
    exact ⟨hu3_ctx.of_mem_eq (fun _ _ => rfl) hdisj hπ_len (by regs_frame)
        (by
          rw [show (u₃.set zS0 (u₃.regs zS0)).regs zAns = u₃.regs zAns by regs_frame]
          exact hu3_ctx.ans_le),
      hu3_mod, by wram_simp [hu3_sp], hu3_sm, hLR_mono, hLR_disj, hu3_LR_val, hLR_pdisj,
      hLR_ddisj, by rwa [hcross_empty, Finset.union_empty] at hcover,
      by
        rw [show (u₃.set zS0 (u₃.regs zS0)).regs zAns = u₃.regs zAns by regs_frame]
        exact hu3_ans⟩

private theorem exec_domDfsStep_nonEmptyCross {w bAB bBC bAC M work d b0 ds initAns : ℕ}
    {I : ZeroTriangleInstance} {π redPts bluePts : List ℕ} {xmem : ℕ → ℕ}
    {rest restLR : List DomFrame} {f : DomFrame} {done : Finset (Fin I.t × Fin I.t)} (u₃ : Data 44)
    (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t) (hds_le : ds ≤ d)
    (hdisj : bAB + I.t * I.t ≤ work ∧ bBC + I.t * I.t ≤ work ∧ bAC + I.t * I.t ≤ work)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work d I.t + 3 * d * I.t + I.t * I.t + 2 * I.t + 4))
    (hc_lt : f.c < ds - 1) (hlen_ge : f.l + 2 ≤ f.r) (hr_le : f.r ≤ 2 * I.t)
    (hnR_pos : 0 < redPts.length) (hnB_pos : 0 < bluePts.length)
    (hred_len : redPts.length ≤ (f.l + f.r) / 2 - f.l)
    (hcross_le_sz : (redPts ++ bluePts).length ≤ f.r - f.l)
    (hcross_nd : (redPts ++ bluePts).Nodup)
    (hred_lt : ∀ p ∈ redPts, p < I.t) (hblue_rng : ∀ p ∈ bluePts, I.t ≤ p ∧ p < 2 * I.t)
    (hpre_dom : ∀ a, a < I.t → a ∈ redPts → ∀ b, b < I.t → I.t + b ∈ bluePts →
      ∀ r' < f.c, domCoordKey I M b0 π r' a ≤ domCoordKey I M b0 π r' (I.t + b))
    (hcross_key : ∀ a, a < I.t → a ∈ redPts → ∀ b, b < I.t → I.t + b ∈ bluePts →
      domCoordKey I M b0 π f.c a ≤ domCoordKey I M b0 π f.c (I.t + b))
    (hu3_ctx : ChanDomCtx I bAB bBC bAC M work d b0 ds π u₃)
    (hu3_mod : Modifies (chanDfsFootprint work d I.t) xmem u₃.mem)
    (hu3_cross : Block.HoldsList (chanTmpPtsBase work d I.t) (redPts ++ bluePts) u₃.mem)
    (hu3_c : u₃.regs zCoord = f.c) (hu3_J : u₃.regs zJ = redPts.length)
    (hu3_K : u₃.regs zK = redPts.length + bluePts.length) (hu3_sp : u₃.regs zSp = restLR.length)
    (hu3_sm : ∀ idx (hidx : idx < restLR.length),
      u₃.mem (chanStackBase work d I.t + 3 * idx) = restLR[idx].c ∧
      u₃.mem (chanStackBase work d I.t + 3 * idx + 1) = restLR[idx].l ∧
      u₃.mem (chanStackBase work d I.t + 3 * idx + 2) = restLR[idx].r)
    (hLR_mono : restLR.Pairwise (fun f₁ f₂ => f₁.c ≤ f₂.c))
    (hLR_disj : restLR.Pairwise (fun f₁ f₂ => f₁.c = f₂.c → f₁.r ≤ f₂.l ∨ f₂.r ≤ f₁.l))
    (hLR_cle : ∀ g ∈ restLR, g.c ≤ f.c)
    (hu3_LR_val : ∀ g ∈ restLR, DomFrameValid I M work d b0 ds π g u₃.mem)
    (hLR_pdisj : stackPairsDisjoint I b0 ds π restLR)
    (hLR_ddisj : Disjoint done (stackPairs I b0 ds π restLR))
    (hLR_cdisj : Disjoint (stackPairs I b0 ds π restLR)
      (domFramePairs I b0 ds π (redPts ++ bluePts)))
    (hdone_cdisj : Disjoint done (domFramePairs I b0 ds π (redPts ++ bluePts)))
    (hcover : done ∪ (stackPairs I b0 ds π restLR ∪
        domFramePairs I b0 ds π (redPts ++ bluePts)) =
      domFramePairs I b0 ds π (List.range (2 * I.t)))
    (hu3_ans : u₃.regs zAns = 1 ↔ initAns = 1 ∨ ∃ p ∈ done, SlabHasHit I b0 ds p.1 p.2)
    (hpot_budget :
      domStackPot I b0 ds π restLR +
        (90 * (Nat.log 2 (2 * I.t) + 1) + 150) * (f.r - f.l) +
        (90 * (Nat.log 2 (2 * I.t) + 1) + 150) * (f.r - f.l) *
          domPot (ds - 1 - (f.c + 1)) (Nat.clog 2 (f.r - f.l)) +
        (40 * (Nat.log 2 ds + 1) + 70) * (domFramePairs I b0 ds π (redPts ++ bluePts)).card ≤
      domStackPot I b0 ds π (rest ++ [f])) :
    WP w (ram[
      if zZero < zJ then [
        if zJ < zK then [
          zCoord ← zCoord + zOne;
          if zCoord < zMCoord then [ ⟪domDfsRecChildCode⟫ ]
          else [ ⟪domDfsBaseCaseCode⟫ ] ]
        else [ zS0 ← zS0 ] ]
      else [ zS0 ← zS0 ] ] : Code .standard 44) u₃ fun y steps =>
      ∃ st', DomStackInv I bAB bBC bAC M work d b0 ds initAns π xmem st' y ∧
        steps + (12 * (f.r - f.l) + 79) + 2 + domStackPot I b0 ds π st'.1 ≤
          domStackPot I b0 ds π (rest ++ [f]) := by
  let Brec := 90 * (Nat.log 2 (2 * I.t) + 1) + 150
  let Cbs := 40 * (Nat.log 2 ds + 1) + 70
  have hπ_len : π.length ≤ d := (hπ_perm.length_eq.trans List.length_range).trans_le hds_le
  have hfit_c1 : Fits w (f.c + 1) := hfit_addr.of_le (by dsimp only [chanStackBase]; omega)
  have hJK_lt : redPts.length < redPts.length + bluePts.length := by omega
  have hu4_ctx : ChanDomCtx I bAB bBC bAC M work d b0 ds π (u₃.set zCoord (f.c + 1)) :=
    hu3_ctx.of_mem_eq (fun _ _ => rfl) hdisj hπ_len (by regs_frame)
      (by
        rw [show (u₃.set zCoord (f.c + 1)).regs zAns = u₃.regs zAns by regs_frame]
        exact hu3_ctx.ans_le)
  have hu4_ans : (u₃.set zCoord (f.c + 1)).regs zAns = 1 ↔
      initAns = 1 ∨ ∃ p ∈ done, SlabHasHit I b0 ds p.1 p.2 := by
    rw [show (u₃.set zCoord (f.c + 1)).regs zAns = u₃.regs zAns by regs_frame]
    exact hu3_ans
  have hcross_le_2t : (redPts ++ bluePts).length ≤ 2 * I.t :=
    hcross_le_sz.trans ((Nat.sub_le _ _).trans hr_le)
  by_cases hrec : f.c + 1 < ds - 1
  · wram_exec [hu3_c, hu3_ctx.rZero, hu3_ctx.rOne, hu3_J, hu3_K, hu3_ctx.rMCoord, hnR_pos,
      hJK_lt, hfit_c1, hrec]
    refine WP.of_spec (exec_domDfsStep_recChild (u₃.set zCoord (f.c + 1)) hπ_perm hb0_ds hds_le
      hdisj hfit_val hfit_addr hrec hnR_pos hnB_pos hcross_le_2t hcross_nd
      (fun p hp => (List.mem_append.mp hp).elim
        (fun h => by have := hred_lt p h; omega) fun h => (hblue_rng p h).2)
      hred_lt (fun p hp => (hblue_rng p hp).1) hpre_dom hcross_key hu4_ctx hu3_mod
      hu3_cross (by wram_simp) (by wram_simp [hu3_K, List.length_append]) (by wram_simp [hu3_sp])
      hu3_sm hLR_mono hLR_disj hLR_cle hu3_LR_val hLR_pdisj hLR_ddisj hLR_cdisj hcover hdone_cdisj
      hu4_ans) ?_
    rintro y ⟨fC, hfCc, hfCl, hfCr, hfCp, hinv'⟩
    refine ⟨(restLR ++ [fC], done), hinv', ?_⟩
    have hfC_pot : domFramePot I b0 ds π fC ≤
        Brec * (f.r - f.l) * domPot (ds - 1 - (f.c + 1)) (Nat.clog 2 (f.r - f.l)) +
          Cbs * (domFramePairs I b0 ds π (redPts ++ bluePts)).card := by
      simp only [domFramePot, hfCc, hfCl, hfCr, Nat.sub_zero, hfCp]
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left Brec hcross_le_sz)
        (domPot_mono_right (rem := ds - 1 - (f.c + 1)) (Nat.clog_mono_right 2 hcross_le_sz))
      dsimp only [Brec, Cbs] at h1 ⊢
      omega
    have hstep_le : (90 * (redPts ++ bluePts).length * (Nat.log 2 (redPts ++ bluePts).length + 1) +
        47 * (redPts ++ bluePts).length + 73) + 4 + (12 * (f.r - f.l) + 79) + 2 ≤
        Brec * (f.r - f.l) := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 90 hcross_le_sz)
        (Nat.add_le_add_right (Nat.log_mono_right (b := 2) hcross_le_2t) 1)
      have h2 : Brec * (f.r - f.l) = 90 * (f.r - f.l) * (Nat.log 2 (2 * I.t) + 1) +
          150 * (f.r - f.l) := by
        dsimp only [Brec]
        ring
      have hge2 : 2 ≤ f.r - f.l := Nat.le_sub_of_add_le' hlen_ge
      linarith
    have hpot_lhs : domStackPot I b0 ds π (restLR ++ [fC]) =
        domStackPot I b0 ds π restLR + domFramePot I b0 ds π fC := by
      simp only [domStackPot, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
    rw [hpot_lhs]
    dsimp only [Brec, Cbs] at hfC_pot hstep_le ⊢
    linarith [hpot_budget, hfC_pot, hstep_le]
  · wram_exec [hu3_c, hu3_ctx.rZero, hu3_ctx.rOne, hu3_J, hu3_K, hu3_ctx.rMCoord, hnR_pos,
      hJK_lt, hfit_c1, hrec]
    refine WP.of_spec (exec_domDfsStep_baseCase (u₃.set zCoord (f.c + 1)) hπ_perm hb0_ds hds_le
      hdisj hfit_val hfit_addr (by omega) (by rw [← List.length_append]; exact hcross_le_2t)
      hcross_nd hred_lt hblue_rng hpre_dom hcross_key hu4_ctx hu3_mod hu3_cross
      (by wram_simp [hu3_J]) (by wram_simp [hu3_K]) (by wram_simp [hu3_sp]) hu3_sm hLR_mono
      hLR_disj hu3_LR_val hLR_pdisj hLR_ddisj hLR_cdisj hcover hu4_ans) ?_
    rintro y hinv'
    refine ⟨(restLR, done ∪ domFramePairs I b0 ds π (redPts ++ bluePts)), hinv', ?_⟩
    have hBrec_ge : 150 * (f.r - f.l) ≤ Brec * (f.r - f.l) :=
      Nat.mul_le_mul_right _ (by dsimp only [Brec]; omega)
    have hred_le_sz : redPts.length ≤ f.r - f.l :=
      hred_len.trans (Nat.sub_le_sub_right (by omega) _)
    have hge2 : 2 ≤ f.r - f.l := Nat.le_sub_of_add_le' hlen_ge
    have hp0 : 0 ≤ Brec * (f.r - f.l) *
        domPot (ds - 1 - (f.c + 1)) (Nat.clog 2 (f.r - f.l)) := Nat.zero_le _
    dsimp only [Brec, Cbs] at hBrec_ge hpot_budget hp0 ⊢
    rw [Nat.mul_comm (domFramePairs I b0 ds π (redPts ++ bluePts)).card]
    linarith [hpot_budget, hBrec_ge, hred_le_sz, hge2, hp0]

private theorem exec_domDfsStepCode {w bAB bBC bAC M work d b0 ds initAns : ℕ}
    {I : ZeroTriangleInstance} {π : List ℕ} {xmem : ℕ → ℕ}
    (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t) (hds_le : ds ≤ d)
    (hdisj : bAB + I.t * I.t ≤ work ∧ bBC + I.t * I.t ≤ work ∧ bAC + I.t * I.t ≤ work)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work d I.t + 3 * d * I.t + I.t * I.t + 2 * I.t + 4))
    (st : List DomFrame × Finset (Fin I.t × Fin I.t)) (x : Data 44)
    (hinv : DomStackInv I bAB bBC bAC M work d b0 ds initAns π xmem st x)
    (hcond : (Cond.lt zZero zSp).Holds x) :
    ∃ st' y steps, ExecWithin w domDfsStepCode x y steps ∧
      DomStackInv I bAB bBC bAC M work d b0 ds initAns π xmem st' y ∧
      steps + 2 + domStackPot I b0 ds π st'.1 ≤ domStackPot I b0 ds π st.1 := by
  let Brec := 90 * (Nat.log 2 (2 * I.t) + 1) + 150
  let Cbs := 40 * (Nat.log 2 ds + 1) + 70
  have hne_nil : st.1 ≠ [] := List.ne_nil_of_length_pos (by
    simpa only [Cond.holds_lt, hinv.ctx.rZero, hinv.sp_eq] using hcond)
  set rest := st.1.dropLast
  set f := st.1.getLast hne_nil
  have hst_eq : st.1 = rest ++ [f] := (List.dropLast_append_getLast hne_nil).symm
  have hf_val := hinv.frames_valid f (List.getLast_mem hne_nil)
  have hπ_len : π.length ≤ d := (hπ_perm.length_eq.trans List.length_range).trans_le hds_le
  set mid := (f.l + f.r) / 2
  set L := f.pts.take (mid - f.l)
  set R := f.pts.drop (mid - f.l)
  set redPts := L.filter (fun p => decide (p < I.t))
  set bluePts := R.filter (fun p => !decide (p < I.t))
  let listL : List DomFrame := if f.l + 1 < mid then [⟨f.c, f.l, mid, L⟩] else []
  let listR : List DomFrame := if mid + 1 < f.r then [⟨f.c, mid, f.r, R⟩] else []
  let restLR := rest ++ listL ++ listR
  obtain ⟨hcross_nd, hcross_key, hLR_mono, hLR_disj, hLR_cle, hLR_val_x, hLR_pdisj, hLR_ddisj,
    hLR_cdisj, hLR_sp_eq, hcard_split, hLR_sum_pot⟩ :=
    domDfsStep_restLR_props hπ_perm hb0_ds hinv.ctx.mat.bound hf_val
      (fun g hg => hinv.frames_valid g (hst_eq ▸ List.mem_append_left _ hg))
      (hst_eq ▸ hinv.mono_c) (hst_eq ▸ hinv.disj_lvl) (hst_eq ▸ hinv.pairs_disj)
      (hst_eq ▸ hinv.done_disj)
  have hrestLR_len_le : restLR.length ≤ d * I.t :=
    (domStack_length_le restLR (fun g hg => let hv := hLR_val_x g hg
      ⟨hv.c_lt, hv.len_ge, hv.r_le⟩) hLR_disj).trans (Nat.mul_le_mul_right I.t (by omega))
  obtain ⟨u₃, hu3_ex, hu3_ctx, hu3_mod_all, hu3_cross, hu3_c, hu3_J, hu3_K, hu3_sp, hu3_sm,
      hu3_LR_val, hu3_ans⟩ :=
    exec_domDfsPopSplitCollect x hπ_perm hb0_ds hds_le hdisj hfit_addr
      ((Prod.ext hst_eq rfl : st = (rest ++ [f], st.2)) ▸ hinv) hrestLR_len_le hLR_val_x
  have hred_len : redPts.length ≤ mid - f.l :=
    (List.length_filter_le _ _).trans (by simp [L, List.length_take, hf_val.pts_len])
  have hcross_le_sz : (redPts ++ bluePts).length ≤ f.r - f.l := by
    have hblue_len : bluePts.length ≤ f.r - mid := (List.length_filter_le _ _).trans (by
      simp only [R, List.length_drop, hf_val.pts_len]
      have := hf_val.len_ge
      omega)
    simp only [List.length_append]
    have := hf_val.len_ge
    omega
  have hred_lt : ∀ p ∈ redPts, p < I.t := fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2
  have hblue_rng : ∀ p ∈ bluePts, I.t ≤ p ∧ p < 2 * I.t := fun p hp => by
    have h1 := List.mem_filter.mp hp
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h1
    exact ⟨Nat.le_of_not_lt h1.2, hf_val.lt_two_t p (List.mem_of_mem_drop h1.1)⟩
  have hcover : st.2 ∪ (stackPairs I b0 ds π restLR ∪ domFramePairs I b0 ds π (redPts ++ bluePts)) =
      domFramePairs I b0 ds π (List.range (2 * I.t)) := by
    rw [← hLR_sp_eq, ← hst_eq]
    exact hinv.pairs_cover
  have hpot_budget :
      domStackPot I b0 ds π restLR + Brec * (f.r - f.l) +
        Brec * (f.r - f.l) * domPot (ds - 1 - (f.c + 1)) (Nat.clog 2 (f.r - f.l)) +
        Cbs * (domFramePairs I b0 ds π (redPts ++ bluePts)).card ≤
      domStackPot I b0 ds π (rest ++ [f]) := by
    have h3 := domFramePot_split_eq hf_val.c_lt hf_val.len_ge hcard_split
    dsimp only at h3
    simp only [domStackPot, restLR, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    rw [h3]
    dsimp only [Brec, Cbs, listL, listR, L, R, mid, redPts, bluePts] at hLR_sum_pot ⊢
    omega
  suffices h : WP w (ram[
      if zZero < zJ then [
        if zJ < zK then [
          zCoord ← zCoord + zOne;
          if zCoord < zMCoord then [ ⟪domDfsRecChildCode⟫ ]
          else [ ⟪domDfsBaseCaseCode⟫ ] ]
        else [ zS0 ← zS0 ] ]
      else [ zS0 ← zS0 ] ] : Code .standard 44) u₃ fun y steps =>
      ∃ st', DomStackInv I bAB bBC bAC M work d b0 ds initAns π xmem st' y ∧
        steps + (12 * (f.r - f.l) + 79) + 2 + domStackPot I b0 ds π st'.1 ≤
          domStackPot I b0 ds π (rest ++ [f]) by
    obtain ⟨y, steps, he, st', hinv', hpot⟩ := h
    exact ⟨st', y, (12 * (f.r - f.l) + 79) + steps, hu3_ex.seq he, hinv', by rw [hst_eq]; omega⟩
  by_cases hcross_ne : 0 < redPts.length ∧ 0 < bluePts.length
  · exact exec_domDfsStep_nonEmptyCross u₃ hπ_perm hb0_ds hds_le hdisj hfit_val hfit_addr
      hf_val.c_lt hf_val.len_ge hf_val.r_le hcross_ne.1 hcross_ne.2 hred_len hcross_le_sz hcross_nd
      hred_lt hblue_rng (fun a ha haR b hb hbB r' hr' => hf_val.pre_dom a ha
        (List.mem_of_mem_take (List.mem_of_mem_filter haR)) b hb
        (List.mem_of_mem_drop (List.mem_of_mem_filter hbB)) r' hr')
      hcross_key hu3_ctx hu3_mod_all hu3_cross hu3_c hu3_J hu3_K hu3_sp hu3_sm hLR_mono hLR_disj
      hLR_cle hu3_LR_val hLR_pdisj hLR_ddisj hLR_cdisj
      (Finset.disjoint_union_right.mp (hLR_sp_eq ▸ hst_eq ▸ hinv.done_disj)).2 hcover
      (by rw [hu3_ans]; exact hinv.ans_iff) hpot_budget
  · obtain ⟨_, hwp⟩ := exec_domDfsStep_emptyCross u₃ hπ_len hdisj hcross_ne hred_lt
      hblue_rng hu3_ctx hu3_mod_all hu3_J hu3_K hu3_sp hu3_sm hLR_mono hLR_disj hu3_LR_val
      hLR_pdisj hLR_ddisj hcover (by rw [hu3_ans]; exact hinv.ans_iff)
    refine WP.mono hwp fun y steps ⟨ht_le, hinv'⟩ => ⟨(restLR, st.2), hinv', ?_⟩
    have hBrec_ge : 150 * (f.r - f.l) ≤ Brec * (f.r - f.l) :=
      Nat.mul_le_mul_right _ (by dsimp only [Brec]; omega)
    have := hf_val.len_ge
    dsimp only [Brec, Cbs] at hpot_budget hBrec_ge ⊢
    omega

private theorem exec_domDfsLoopCode {w bAB bBC bAC M work d b0 ds : ℕ}
    {I : ZeroTriangleInstance} {π pts0 : List ℕ} (x : Data 44)
    (hctx : ChanDomCtx I bAB bBC bAC M work d b0 ds π x)
    (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t) (hds_le : ds ≤ d)
    (hds_ge2 : 2 ≤ ds) (ht_pos : 1 ≤ I.t)
    (hpts0_hold : Block.HoldsList (chanLevelBase work d I.t) pts0 x.mem)
    (hpts0_perm : pts0.Perm (List.range (2 * I.t)))
    (hpts0_pw : pts0.Pairwise (fun p q => domCoordKey I M b0 π 0 p ≤ domCoordKey I M b0 π 0 q))
    (hsp1 : x.regs zSp = 1)
    (hs0 : x.mem (chanStackBase work d I.t) = 0)
    (hs1 : x.mem (chanStackBase work d I.t + 1) = 0)
    (hs2 : x.mem (chanStackBase work d I.t + 2) = 2 * I.t)
    (hdisj : bAB + I.t * I.t ≤ work ∧ bBC + I.t * I.t ≤ work ∧ bAC + I.t * I.t ≤ work)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work d I.t + 3 * d * I.t + I.t * I.t + 2 * I.t + 4)) :
    ∃ y, ExecWithin w domDfsLoopCode x y
        ((90 * (Nat.log 2 (2 * I.t) + 1) + 150) * (2 * I.t) *
            domPot (ds - 1) (Nat.clog 2 (2 * I.t)) +
          (40 * (Nat.log 2 ds + 1) + 70) *
            (domFramePairs I b0 ds π (List.range (2 * I.t))).card + 2) ∧
      ChanDomCtx I bAB bBC bAC M work d b0 ds π y ∧
      Modifies (chanDfsFootprint work d I.t) x.mem y.mem ∧
      (y.regs zAns = 1 ↔ x.regs zAns = 1 ∨
        ∃ p ∈ domFramePairs I b0 ds π (List.range (2 * I.t)), SlabHasHit I b0 ds p.1 p.2) ∧
      ∀ i : Fin 44, i.val < 18 → i ≠ zAns → y.regs i = x.regs i := by
  let f0 : DomFrame := ⟨0, 0, 2 * I.t, pts0⟩
  have hf0_pairs :
      domFramePairs I b0 ds π pts0 = domFramePairs I b0 ds π (List.range (2 * I.t)) := by
    ext p
    simp only [domFramePairs, Finset.mem_filter, hpts0_perm.mem_iff]
  have hf0_val : DomFrameValid I M work d b0 ds π f0 x.mem :=
    ⟨by dsimp only [f0]; omega, by dsimp only [f0]; omega, le_rfl,
      by dsimp only [f0]; rw [hpts0_perm.length_eq, List.length_range]; omega,
      by simpa [f0] using hpts0_hold, hpts0_perm.nodup_iff.mpr List.nodup_range,
      fun p hp => List.mem_range.mp (hpts0_perm.subset hp), hpts0_pw,
      fun _ _ _ _ _ _ r' hr' => by dsimp only [f0] at hr'; omega⟩
  have hinit : DomStackInv I bAB bBC bAC M work d b0 ds (x.regs zAns) π x.mem ([f0], ∅) x :=
    ⟨hctx, Modifies.refl _ _, by simp [hsp1], fun idx hidx => by
      have hi0 : idx = 0 := by simp at hidx; omega
      subst hi0
      simpa [f0] using ⟨hs0, hs1, hs2⟩,
      by simp, by simp,
      fun g hg => by rw [List.mem_singleton.mp hg]; exact hf0_val,
      by simp [stackPairsDisjoint], by simp,
      by simp [stackPairs, f0, hf0_pairs], by simp⟩
  obtain ⟨y, hy_ex, ⟨st', hinv'⟩, hstop⟩ := loop_pot_state_spec
    (DomStackInv I bAB bBC bAC M work d b0 ds (x.regs zAns) π x.mem)
    (fun st => domStackPot I b0 ds π st.1)
    (exec_domDfsStepCode hπ_perm hb0_ds hds_le hdisj hfit_val hfit_addr) hinit
  have hnil : st'.1 = [] := by
    simp only [Cond.holds_lt, hinv'.ctx.rZero, hinv'.sp_eq, not_lt, Nat.le_zero] at hstop
    exact List.eq_nil_of_length_eq_zero hstop
  have hdone_eq : st'.2 = domFramePairs I b0 ds π (List.range (2 * I.t)) := by
    have := hinv'.pairs_cover
    rw [hnil] at this
    simpa [stackPairs] using this
  have hpot0 : domStackPot I b0 ds π [f0] =
      (90 * (Nat.log 2 (2 * I.t) + 1) + 150) * (2 * I.t) *
          domPot (ds - 1) (Nat.clog 2 (2 * I.t)) +
        (40 * (Nat.log 2 ds + 1) + 70) *
          (domFramePairs I b0 ds π (List.range (2 * I.t))).card := by
    simp [domStackPot, domFramePot, f0, hf0_pairs]
  rw [hpot0] at hy_ex
  refine ⟨y, hy_ex, hinv'.ctx, hinv'.mod, hdone_eq ▸ hinv'.ans_iff,
    fun i hi hne => hy_ex.regs_eq ?_⟩
  have hpres_hs : (heapSortPermCode.rename hsMap).Preserves i :=
    Code.preserves_rename_of_forall_ne heapSortPermCode hsMap i fun j heq => by
      have := congrArg Fin.val heq
      dsimp only [hsMap] at this
      omega
  simp only [domDfsStepCode, domDfsPopSplitCollectCode, domDfsCondPushCode, domDfsPopCode,
    domDfsPushCode, domDfsCollectCode, domDfsFilterLoop, domDfsRecChildCode,
    buildCoordKeysAndSortCode, buildCoordKeysPreCode, buildCoordKeyRedCode, buildCoordKeyBlueCode,
    coordKeyDiffCode, scatterPermLoop, domDfsBaseCaseCode, domDfsBaseCaseInnerCode,
    baseCaseBSearchCode, baseCaseCheckCode, bisectLoop, baseCaseProbeCode, baseCaseEvalSumCode,
    decodeShiftCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq, reduceCtorEq,
    not_false_eq_true, true_and, ↓reduceIte, Bool.false_eq_true, hpres_hs, Fin.ext_iff, zAns, zSp,
    zCoord, zL, zR, zMid, zI, zJ, zK, zS0, zS1, zS2, zS3, zS4, zS5, zS6, zS7, zS8, zS9, zS10, zS11,
    zS14, zS15, zS16, zS17]
  have hne6 : i.val ≠ 6 := fun h => hne (Fin.ext h)
  omega

/-! ### Complete `[Chan2008]` Zero-Weight Triangle Program & Subcubic Bounds -/
private def chanDomSlab1CellCode : Code .standard 44 := ram[
  zS0 ← zI * zT; zS0 ← zS0 + zB0; zS0 ← zBaseAB + zS0; zS0 ← *zS0;
  ⟪decodeShiftCode zS0 zS1 zS2 zS3 zZero zTwo zM⟫;
  zS0 ← zB0 * zT; zS0 ← zS0 + zJ; zS0 ← zBaseBC + zS0; zS0 ← *zS0;
  ⟪decodeShiftCode zS0 zS4 zS2 zS3 zZero zTwo zM⟫;
  zS1 ← zS1 + zS4;
  zS0 ← zI * zT; zS0 ← zS0 + zJ; zS0 ← zBaseAC + zS0; zS0 ← *zS0;
  ⟪decodeShiftCode zS0 zS4 zS2 zS3 zZero zTwo zM⟫;
  zS1 ← zS1 + zS4;
  if zS1 = zThreeM then [ zAns ← zOne ] else [ zS0 ← zS0 ] ]
private def chanDomSlab1InnerCode : Code .standard 44 := ram[
  while zJ < zT do [
    ⟪chanDomSlab1CellCode⟫;
    zJ ← zJ + zOne ] ]
private def chanDomSlab1Code : Code .standard 44 := ram[
  zI ← #0;
  while zI < zT do [
    zJ ← #0;
    ⟪chanDomSlab1InnerCode⟫;
    zI ← zI + zOne ] ]
private theorem exec_chanDomSlab1Cell {w bAB bBC bAC M : ℕ} {I : ZeroTriangleInstance}
    {a b c : Fin I.t} (u : Data 44) (hmat : MatrixMem I bAB bBC bAC M u.mem)
    (hT : u.regs zT = I.t) (hAB : u.regs zBaseAB = bAB) (hBC : u.regs zBaseBC = bBC)
    (hAC : u.regs zBaseAC = bAC) (hM : u.regs zM = M) (h3M : u.regs zThreeM = 3 * M)
    (hB0 : u.regs zB0 = b.val) (h0 : u.regs zZero = 0) (h1 : u.regs zOne = 1) (h2 : u.regs zTwo = 2)
    (hI : u.regs zI = a.val) (hJ : u.regs zJ = c.val) (hans : u.regs zAns ≤ 1)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (max (max bAB bBC) bAC + I.t * I.t + I.t + 2)) :
    ∃ v, ExecWithin w chanDomSlab1CellCode u v 41 ∧
      v.mem = u.mem ∧ v.regs zAns ≤ 1 ∧
      (v.regs zAns = 1 ↔ u.regs zAns = 1 ∨ I.wAB a b + I.wBC b c + I.wAC a c = 0) ∧
      ∀ r : Fin 44, r.val < 26 → r ≠ zAns → v.regs r = u.regs r := by
  have hfit2M : Fits w (2 * M) := hfit_val.of_le (by omega)
  have h1ab := fin_mul_add_lt a b
  have h2bc := fin_mul_add_lt b c
  have h3ac := fin_mul_add_lt a c
  have hs_ab := shiftSigned_le_two_mul (hmat.bound a b).1
  have hs_bc := shiftSigned_le_two_mul (hmat.bound b c).2.1
  have hs_ac := shiftSigned_le_two_mul (hmat.bound a c).2.2
  have hsum_iff := shiftSigned_sum_three_iff (hmat.bound a b).1 (hmat.bound b c).2.1
    (hmat.bound a c).2.2
  refine WP.exists_execWithin ?_
  unfold chanDomSlab1CellCode
  wram_exec (disch := first | assumption | fits | omega) [hI, hT, hB0, hAB, hmat.ab a b]
  refine WP.of_spec (exec_decodeShiftCode (M := M) (z := I.wAB a b) (by decide) _ (by wram_simp)
    (hmat.bound a b).1 (by wram_simp [h0]) (by wram_simp [h2]) (by wram_simp [hM]) hfit2M) ?_
  rintro v₁ ⟨hv1_sh, hv1_m, hv1_p⟩
  have hv1_r (q : Fin 44) (hq : q.val < 26) : v₁.regs q = u.regs q := by
    have h := hv1_p q (ne_of_lt_26_le hq (by decide)) (ne_of_lt_26_le hq (by decide))
      (ne_of_lt_26_le hq (by decide))
    simpa only [Data.set_regs,
      Function.update_of_ne (ne_of_lt_26_le hq (by decide : 26 ≤ zS0.val))] using h
  wram_exec (disch := first | assumption | fits | omega)
    [(hv1_r zB0 (by decide)).trans hB0, (hv1_r zT (by decide)).trans hT,
     (hv1_r zJ (by decide)).trans hJ, (hv1_r zBaseBC (by decide)).trans hBC,
     hv1_m.symm ▸ hmat.bc b c]
  refine WP.of_spec (exec_decodeShiftCode (M := M) (z := I.wBC b c) (by decide) _ (by wram_simp)
    (hmat.bound b c).2.1 (by wram_simp [hv1_r zZero (by decide), h0])
    (by wram_simp [hv1_r zTwo (by decide), h2]) (by wram_simp [hv1_r zM (by decide), hM]) hfit2M) ?_
  rintro v₂ ⟨hv2_sh, hv2_m, hv2_p⟩
  have hv2_r (q : Fin 44) (hq : q.val < 26) : v₂.regs q = u.regs q := by
    have h := hv2_p q (ne_of_lt_26_le hq (by decide)) (ne_of_lt_26_le hq (by decide))
      (ne_of_lt_26_le hq (by decide))
    simp only [Data.set_regs,
      Function.update_of_ne (ne_of_lt_26_le hq (by decide : 26 ≤ zS0.val))] at h
    exact h.trans (hv1_r q hq)
  have hv2_s1 : v₂.regs zS1 = shiftSigned M (I.wAB a b) := by
    have h := hv2_p zS1 (by decide) (by decide) (by decide)
    wram_simp [hv1_sh] at h
    exact h
  wram_exec (disch := first | assumption | fits | omega)
    [hv2_s1, hv2_sh, (hv2_r zI (by decide)).trans hI, (hv2_r zT (by decide)).trans hT,
     (hv2_r zJ (by decide)).trans hJ, (hv2_r zBaseAC (by decide)).trans hAC,
     (hv2_m.trans hv1_m).symm ▸ hmat.ac a c]
  refine WP.of_spec (exec_decodeShiftCode (M := M) (z := I.wAC a c) (by decide) _ (by wram_simp)
    (hmat.bound a c).2.2 (by wram_simp [hv2_r zZero (by decide), h0])
    (by wram_simp [hv2_r zTwo (by decide), h2]) (by wram_simp [hv2_r zM (by decide), hM]) hfit2M) ?_
  rintro v₃ ⟨hv3_sh, hv3_m, hv3_p⟩
  have hv3_r (q : Fin 44) (hq : q.val < 26) : v₃.regs q = u.regs q := by
    have h := hv3_p q (ne_of_lt_26_le hq (by decide)) (ne_of_lt_26_le hq (by decide))
      (ne_of_lt_26_le hq (by decide))
    simp only [Data.set_regs,
      Function.update_of_ne (ne_of_lt_26_le hq (by decide : 26 ≤ zS0.val)),
      Function.update_of_ne (ne_of_lt_26_le hq (by decide : 26 ≤ zS1.val))] at h
    exact h.trans (hv2_r q hq)
  have hv3_s1 : v₃.regs zS1 = shiftSigned M (I.wAB a b) + shiftSigned M (I.wBC b c) := by
    have h := hv3_p zS1 (by decide) (by decide) (by decide)
    wram_simp at h
    exact h
  have hmem3 : v₃.mem = u.mem := hv3_m.trans (hv2_m.trans hv1_m)
  by_cases hhit : shiftSigned M (I.wAB a b) + shiftSigned M (I.wBC b c) +
      shiftSigned M (I.wAC a c) = 3 * M
  · wram_exec (disch := first | assumption | fits | omega)
      [hv3_s1, hv3_sh, (hv3_r zThreeM (by decide)).trans h3M, hhit,
       (hv3_r zOne (by decide)).trans h1]
    exact ⟨hmem3, by wram_simp,
      by wram_simp; exact ⟨fun _ => Or.inr (hsum_iff.mp hhit), fun _ => trivial⟩,
      fun r hr hneA => by
        simp only [Data.set_regs, Function.update_of_ne hneA,
          Function.update_of_ne (ne_of_lt_26_le hr (by decide : 26 ≤ zS1.val))]
        exact hv3_r r hr⟩
  · wram_exec (disch := first | assumption | fits | omega)
      [hv3_s1, hv3_sh, (hv3_r zThreeM (by decide)).trans h3M, hhit]
    exact ⟨hmem3, by wram_simp [hv3_r zAns (by decide), hans],
      by
        wram_simp [hv3_r zAns (by decide)]
        exact ⟨Or.inl, fun h => h.elim id fun h0 => absurd (hsum_iff.mpr h0) hhit⟩,
      fun r hr _ => by
        simp only [Data.set_regs,
          Function.update_of_ne (ne_of_lt_26_le hr (by decide : 26 ≤ zS0.val)),
          Function.update_of_ne (ne_of_lt_26_le hr (by decide : 26 ≤ zS1.val))]
        exact hv3_r r hr⟩

private theorem exec_chanDomSlab1Inner {w bAB bBC bAC M b0 : ℕ} {I : ZeroTriangleInstance}
    {a : Fin I.t} (s : Data 44) (hmat : MatrixMem I bAB bBC bAC M s.mem) (hb0 : b0 < I.t)
    (hT : s.regs zT = I.t) (hAB : s.regs zBaseAB = bAB) (hBC : s.regs zBaseBC = bBC)
    (hAC : s.regs zBaseAC = bAC) (hM : s.regs zM = M) (h3M : s.regs zThreeM = 3 * M)
    (hB0 : s.regs zB0 = b0) (h0 : s.regs zZero = 0) (h1 : s.regs zOne = 1) (h2 : s.regs zTwo = 2)
    (hI : s.regs zI = a.val) (hJ : s.regs zJ = 0) (hans : s.regs zAns ≤ 1)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (max (max bAB bBC) bAC + I.t * I.t + I.t + 2)) :
    ∃ y, ExecWithin w chanDomSlab1InnerCode s y (44 * I.t + 2) ∧
      y.mem = s.mem ∧ y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ s.regs zAns = 1 ∨
        ∃ c : Fin I.t, I.wAB a ⟨b0, hb0⟩ + I.wBC ⟨b0, hb0⟩ c + I.wAC a c = 0) ∧
      ∀ r : Fin 44, r.val < 26 → r ≠ zAns → r ≠ zJ → y.regs r = s.regs r := by
  let b : Fin I.t := ⟨b0, hb0⟩
  let Keep (r : Fin 44) : Prop := r.val < 26 ∧ r ≠ zAns ∧ r ≠ zJ
  let Pi (jj : ℕ) (u : Data 44) : Prop :=
    u.mem = s.mem ∧ (∀ r, Keep r → u.regs r = s.regs r) ∧ u.regs zAns ≤ 1 ∧
    (u.regs zAns = 1 ↔ s.regs zAns = 1 ∨
      ∃ c : Fin I.t, c.val < jj ∧ I.wAB a b + I.wBC b c + I.wAC a c = 0)
  obtain ⟨y, hy, ⟨hym, hyr, hyans, hyiff⟩, _⟩ := ExecWithin.loop_count (B := .standard) (w := w)
    (index := zJ) (limit := zT) (N := I.t) (T := 42)
    (body := ram[ ⟪chanDomSlab1CellCode⟫; zJ ← zJ + zOne ]) Pi
    (fun _ hu => (hu.2.1 zT (by decide)).trans hT) (by
      intro u ⟨hum, hur, huans, huiff⟩ hltj
      set jj := u.regs zJ
      let c : Fin I.t := ⟨jj, hltj⟩
      let lu {r : Fin 44} (hr : Keep r) {v} (hs : s.regs r = v) := (hur r hr).trans hs
      refine WP.exists_execWithin ?_
      refine WP.seq (WP.of_spec (exec_chanDomSlab1Cell (a := a) (b := b) (c := c) u (hum ▸ hmat)
        (lu (by decide) hT) (lu (by decide) hAB) (lu (by decide) hBC) (lu (by decide) hAC)
        (lu (by decide) hM) (lu (by decide) h3M) (lu (by decide) hB0) (lu (by decide) h0)
        (lu (by decide) h1) (lu (by decide) h2) (lu (by decide) hI) rfl huans hfit_val
        hfit_addr) ?_)
      rintro v ⟨hvm, hvans, hviff, hvr⟩
      have hfit_j1 : Fits w (jj + 1) := hfit_addr.of_le (by omega)
      wram_exec [hvr zJ (by decide) (by decide), jj,
        (hvr zOne (by decide) (by decide)).trans (lu (by decide) h1), hfit_j1]
      refine ⟨⟨hvm.trans hum, fun r hr => by
          simp only [Data.set_regs, Function.update_of_ne hr.2.2]
          exact (hvr r hr.1 hr.2.1).trans (hur r hr),
        by wram_simp [hvans], ?_⟩, by wram_simp; rfl⟩
      wram_simp [hviff, huiff]
      refine ⟨?_, ?_⟩
      · rintro ((h0 | ⟨c', hc', h0⟩) | h0)
        · exact Or.inl h0
        · exact Or.inr ⟨c', by omega, h0⟩
        · exact Or.inr ⟨c, by dsimp only [c]; omega, h0⟩
      · rintro (h0 | ⟨c', hc', h0⟩)
        · exact Or.inl (Or.inl h0)
        · by_cases hce : c'.val = jj
          · exact Or.inr ((show c' = c from Fin.ext hce) ▸ h0)
          · exact Or.inl (Or.inr ⟨c', by omega, h0⟩))
    (hJ ▸ Nat.zero_le I.t) ⟨rfl, fun _ _ => rfl, hans, by simp [hJ]⟩
  rw [hJ, Nat.sub_zero] at hy
  refine ⟨y, hy.mono (by omega), hym, hyans, ?_, fun r hr hA hJ' => hyr r ⟨hr, hA, hJ'⟩⟩
  rw [hyiff]
  exact or_congr_right ⟨fun ⟨c, _, h0⟩ => ⟨c, h0⟩, fun ⟨c, h0⟩ => ⟨c, c.isLt, h0⟩⟩

private theorem exec_chanDomSlab1Code {w bAB bBC bAC M b0 : ℕ} {I : ZeroTriangleInstance}
    (x : Data 44) (hmat : MatrixMem I bAB bBC bAC M x.mem) (hb0 : b0 < I.t)
    (hT : x.regs zT = I.t) (hAB : x.regs zBaseAB = bAB) (hBC : x.regs zBaseBC = bBC)
    (hAC : x.regs zBaseAC = bAC) (hM : x.regs zM = M) (h3M : x.regs zThreeM = 3 * M)
    (hB0 : x.regs zB0 = b0) (h0 : x.regs zZero = 0) (h1 : x.regs zOne = 1) (h2 : x.regs zTwo = 2)
    (hans : x.regs zAns ≤ 1)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (max (max bAB bBC) bAC + I.t * I.t + I.t + 2)) :
    ∃ y, ExecWithin w chanDomSlab1Code x y (44 * I.t * I.t + 8 * I.t + 4) ∧
      y.mem = x.mem ∧ y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ x.regs zAns = 1 ∨
        ∃ a c : Fin I.t, I.wAB a ⟨b0, hb0⟩ + I.wBC ⟨b0, hb0⟩ c + I.wAC a c = 0) ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zAns → i ≠ zI → i ≠ zJ → y.regs i = x.regs i := by
  let b : Fin I.t := ⟨b0, hb0⟩
  let Keep (r : Fin 44) : Prop := r.val < 26 ∧ r ≠ zAns ∧ r ≠ zI ∧ r ≠ zJ
  let Po (ii : ℕ) (s : Data 44) : Prop :=
    s.mem = x.mem ∧ (∀ r, Keep r → s.regs r = x.regs r) ∧ s.regs zAns ≤ 1 ∧
    (s.regs zAns = 1 ↔ x.regs zAns = 1 ∨
      ∃ a : Fin I.t, a.val < ii ∧ ∃ c : Fin I.t, I.wAB a b + I.wBC b c + I.wAC a c = 0)
  have hrun : ∃ y, ExecWithin w chanDomSlab1Code x y (44 * I.t * I.t + 8 * I.t + 4) ∧ Po I.t y := by
    refine WP.exists_execWithin ?_
    unfold chanDomSlab1Code
    wram_exec
    refine WP.of_spec (ExecWithin.loop_count (index := zI) (limit := zT) (N := I.t)
      (T := 44 * I.t + 6) Po (fun _ hs => (hs.2.1 zT (by decide)).trans hT) (by
        intro s ⟨hsm, hsr, hsans, hsiff⟩ hlt
        set ii := s.regs zI
        let a : Fin I.t := ⟨ii, hlt⟩
        refine WP.exists_execWithin ?_
        wram_exec
        refine WP.of_spec (exec_chanDomSlab1Inner (a := a) _ (hsm ▸ hmat) hb0
          (by wram_simp [hsr zT (by decide), hT]) (by wram_simp [hsr zBaseAB (by decide), hAB])
          (by wram_simp [hsr zBaseBC (by decide), hBC])
          (by wram_simp [hsr zBaseAC (by decide), hAC])
          (by wram_simp [hsr zM (by decide), hM]) (by wram_simp [hsr zThreeM (by decide), h3M])
          (by wram_simp [hsr zB0 (by decide), hB0]) (by wram_simp [hsr zZero (by decide), h0])
          (by wram_simp [hsr zOne (by decide), h1]) (by wram_simp [hsr zTwo (by decide), h2])
          (by wram_simp [a, ii]) (by wram_simp) (by wram_simp [hsans]) hfit_val hfit_addr) ?_
        rintro u₂ ⟨hu2m, hu2ans, hu2iff, hu2r⟩
        have hu2I : u₂.regs zI = ii := by
          rw [hu2r zI (by decide) (by decide) (by decide)]
          wram_simp [ii]
        have hu2o : u₂.regs zOne = 1 := by
          rw [hu2r zOne (by decide) (by decide) (by decide)]
          wram_simp [hsr zOne (by decide), h1]
        have hfit_i1 : Fits w (ii + 1) := hfit_addr.of_le (by omega)
        wram_exec [hu2I, hu2o, hfit_i1]
        refine ⟨⟨hu2m.trans hsm, fun r hr => by
            simp only [Data.set_regs, Function.update_of_ne hr.2.2.1]
            rw [hu2r r hr.1 hr.2.1 hr.2.2.2]
            simp only [Data.set_regs, Function.update_of_ne hr.2.2.2]
            exact hsr r hr,
          by wram_simp [hu2ans], ?_⟩, by wram_simp⟩
        wram_simp [hu2iff, hsiff]
        refine ⟨?_, ?_⟩
        · rintro ((h0 | ⟨a', ha', c', h0⟩) | ⟨c', h0⟩)
          · exact Or.inl h0
          · exact Or.inr ⟨a', by omega, c', h0⟩
          · exact Or.inr ⟨a, by dsimp only [a]; omega, c', h0⟩
        · rintro (h0 | ⟨a', ha', c', h0⟩)
          · exact Or.inl (Or.inl h0)
          · by_cases hae : a'.val = ii
            · exact Or.inr ⟨c', (show a' = a from Fin.ext hae) ▸ h0⟩
            · exact Or.inl (Or.inr ⟨a', by omega, c', h0⟩))
      (by wram_simp; exact Nat.zero_le I.t)
      ⟨rfl, fun r hr => by simp only [Data.set_regs, Function.update_of_ne hr.2.2.1],
       by wram_simp [hans], by wram_simp; simp⟩) ?_
    rintro y ⟨hPy, _⟩
    refine ⟨?_, hPy⟩
    wram_simp
    have : I.t * (44 * I.t + 6 + 2) = 44 * I.t * I.t + 8 * I.t := by ring
    omega
  obtain ⟨y, he, hym, hyr, hyans, hyiff⟩ := hrun
  refine ⟨y, he, hym, hyans, ?_, fun i hi hA hI hJ => hyr i ⟨hi, hA, hI, hJ⟩⟩
  rw [hyiff]
  exact or_congr_right ⟨fun ⟨a, _, c, h0⟩ => ⟨a, c, h0⟩, fun ⟨a, c, h0⟩ => ⟨a, a.isLt, c, h0⟩⟩

private def computeFactCode : Code .standard 44 := ram[
  zFact ← #1; zI ← #1;
  while zI < zDs do [ zI ← zI + zOne; zFact ← zFact * zI ];
  zMCoord ← zDs - zOne; zPIdx ← #0 ]

private def chanDomSlabPermPrepCode : Code .standard 44 := ram[
  ⟪fyDecodeCode⟫;
  zS0 ← zD + zD; zS1 ← zT + zT; zK ← zS1;
  zS2 ← zWork + zS0; zS2 ← zS2 + zS1; zS2 ← zS2 + zS1;
  ⟪fillRangeLoop zS2 zK zI zOne zS3⟫;
  zCoord ← #0;
  ⟪buildCoordKeysAndSortCode⟫ ]

private def chanDomSlabPermStepCode : Code .standard 44 := ram[
  ⟪chanDomSlabPermPrepCode⟫;
  zSp ← #0;
  ⟪domDfsPushCode zZero zZero zK⟫;
  ⟪domDfsLoopCode⟫;
  zPIdx ← zPIdx + zOne ]

private def chanDomSlabPermLoopCode : Code .standard 44 := ram[
  while zPIdx < zFact do [ ⟪chanDomSlabPermStepCode⟫ ] ]

private def chanDomSlabStepCode : Code .standard 44 := ram[
  zDs ← zT - zB0;
  if zD < zDs then [ zDs ← zD ] else [ zS0 ← zS0 ];
  if zDs = zOne then [ ⟪chanDomSlab1Code⟫ ] else [
    ⟪computeFactCode⟫;
    ⟪chanDomSlabPermLoopCode⟫ ];
  zB0 ← zB0 + zDs ]

private def chanDomZeroTriangleSub : Code .standard 44 := ram[
  zZero ← #0; zOne ← #1; zTwo ← #2;
  zTwoM ← zM + zM; zThreeM ← zTwoM + zM;
  ⟪computeChanSlabSizeCode⟫;
  zB0 ← #0;
  while zB0 < zT do [ ⟪chanDomSlabStepCode⟫ ] ]

/-- Exact non-asymptotic step bound for `chanDomZeroTriangleCode` on a `t × t` instance. -/
@[expose] def chanDomZeroTriangleSteps (t : ℕ) : ℕ :=
  (t / chanSlabSize t + 1) *
    (t * t * (40 * (Nat.log 2 (chanSlabSize t) + 1) + 1600) + 600 * t + 600) + 50 * t * t + 300

/-- Standalone `[Chan2008]` Zero-Weight Triangle structured Word-RAM code. -/
def chanDomZeroTriangleCode : Code .standard 44 := ram[
  zS0 ← #1; zT ← *zS0;
  zS1 ← zT * zT;
  zBaseAB ← #2; zBaseBC ← zBaseAB + zS1; zBaseAC ← zBaseBC + zS1; zWork ← zBaseAC + zS1;
  zS2 ← zS1 + zS1; zS2 ← zS2 + zS1;
  zOne ← #1; zTwo ← #2;
  ⟪scanMaxMagCode zBaseAB zS2 zS3 zM zS4 zTwo zOne⟫;
  zAns ← #0;
  ⟪chanDomZeroTriangleSub⟫ ]

/-- Compiled flat `Program .standard 44` for unrestricted-weight Zero-Weight Triangle. -/
def chanDomZeroTriangleProgram : Program .standard 44 :=
  chanDomZeroTriangleCode.program zAns

/-- List-output wrapper writing `[ans]` at address `0` and halting with address `0`. -/
def chanDomZeroTriangleListCode : Code .standard 44 := ram[
  ⟪chanDomZeroTriangleCode⟫;
  zS0 ← #0; zOne ← #1; *zS0 ← zOne;
  zS1 ← #1; *zS1 ← zAns ]

/-- Compiled list-output `Program .standard 44` for `ExecutesList`. -/
def chanDomZeroTriangleListProgram : Program .standard 44 :=
  chanDomZeroTriangleListCode.program zS0

/-- `chanDomZeroTriangleCode` never reads the physical word width `W`. -/
theorem not_readsWidth_chanDomZeroTriangleCode : ¬chanDomZeroTriangleCode.ReadsWidth := by decide

/-- `chanDomZeroTriangleCode` is completely deterministic (randomness-free). -/
theorem isRandFree_chanDomZeroTriangleCode : chanDomZeroTriangleCode.IsRandFree := by decide

/-- `chanDomZeroTriangleListCode` never reads the physical word width `W`. -/
theorem not_readsWidth_chanDomZeroTriangleListCode :
    ¬chanDomZeroTriangleListCode.ReadsWidth := by decide

/-- `chanDomZeroTriangleListCode` is completely deterministic (randomness-free). -/
theorem isRandFree_chanDomZeroTriangleListCode : chanDomZeroTriangleListCode.IsRandFree := by decide
private theorem sum_card_domFramePairs_fyDecode (I : ZeroTriangleInstance) (b0 ds : ℕ) :
    ∑ j ∈ Finset.range ds.factorial,
      (domFramePairs I b0 ds (fyDecode ds j) (List.range (2 * I.t))).card = I.t * I.t := by
  have hmem_iff : ∀ j (p : Fin I.t × Fin I.t),
      p ∈ domFramePairs I b0 ds (fyDecode ds j) (List.range (2 * I.t)) ↔
        SlabPairMatches I b0 ds (fyDecode ds j) p.1 p.2 := fun j p => by
    simp only [domFramePairs, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_range]
    have h1 := p.1.isLt; have h2 := p.2.isLt
    exact ⟨fun h => h.2.2, fun h => ⟨by omega, by omega, h⟩⟩
  have hdisj : ∀ j₁ ∈ Finset.range ds.factorial, ∀ j₂ ∈ Finset.range ds.factorial, j₁ ≠ j₂ →
      Disjoint (domFramePairs I b0 ds (fyDecode ds j₁) (List.range (2 * I.t)))
        (domFramePairs I b0 ds (fyDecode ds j₂) (List.range (2 * I.t))) := by
    intro j₁ hj₁ j₂ hj₂ hne; rw [Finset.disjoint_left]; intro p hp₁ hp₂; rw [hmem_iff] at hp₁ hp₂
    obtain ⟨u, _, huniq⟩ := existsUnique_fyDecode_slabPermMatches ds
      (fun k => if hk : b0 + k < I.t then I.wAB p.1 ⟨b0 + k, hk⟩ + I.wBC ⟨b0 + k, hk⟩ p.2 else 0)
    have h1 := huniq j₁ ⟨Finset.mem_range.mp hj₁, hp₁⟩
    have h2 := huniq j₂ ⟨Finset.mem_range.mp hj₂, hp₂⟩; exact hne (h1.trans h2.symm)
  rw [← Finset.card_biUnion hdisj]
  have huniv : (Finset.range ds.factorial).biUnion
      (fun j => domFramePairs I b0 ds (fyDecode ds j) (List.range (2 * I.t))) = Finset.univ := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true, hmem_iff]
    obtain ⟨j, ⟨hj, hm⟩, _⟩ := existsUnique_fyDecode_slabPermMatches ds
      (fun k => if hk : b0 + k < I.t then I.wAB p.1 ⟨b0 + k, hk⟩ + I.wBC ⟨b0 + k, hk⟩ p.2 else 0)
    exact ⟨j, hj, hm⟩
  rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
private theorem chanSlabSize_le_clog_add_one (t : ℕ) :
    chanSlabSize t ≤ Nat.clog 2 (2 * t) + 1 := by
  unfold chanSlabSize; rcases Nat.eq_zero_or_pos t with rfl | ht
  · decide
  · set b := Nat.log 2 (t + 2)
    have hb_le : b ≤ Nat.clog 2 (2 * t) + 1 := by
      have h1 : t + 2 ≤ 2 ^ (Nat.clog 2 (2 * t) + 1) := by
        have := Nat.le_pow_clog Nat.one_lt_two (2 * t); rw [pow_succ]; omega
      calc b = Nat.log 2 (t + 2) := rfl
        _ ≤ Nat.log 2 (2 ^ (Nat.clog 2 (2 * t) + 1)) := Nat.log_mono_right h1
        _ = Nat.clog 2 (2 * t) + 1 := Nat.log_pow Nat.one_lt_two _
    have hdiv : b / (3 * Nat.log 2 (b + 2)) ≤ b := Nat.div_le_self _ _
    dsimp only [b] at hb_le hdiv ⊢; exact max_le (by omega) (hdiv.trans hb_le)
private theorem chanDomSlab_cost_le {t ds : ℕ} (ht : 1 ≤ t) (hds_ge2 : 2 ≤ ds)
    (hds_le : ds ≤ chanSlabSize t) :
    let d := chanSlabSize t; let L := Nat.clog 2 (2 * t)
    let Bperm := 20 * ds + 10 + (10 * t + 12) +
      (90 * (2 * t) * (Nat.log 2 (2 * t) + 1) + 47 * (2 * t) + 56) + 17 +
      (90 * (Nat.log 2 (2 * t) + 1) + 150) * (2 * t) * domPot (ds - 1) L + 20
    ds.factorial * Bperm + (40 * (Nat.log 2 ds + 1) + 70) * (t * t) + 4 * ds + 12 ≤
      t * t * (40 * (Nat.log 2 d + 1) + 1600) + 600 * t + 590 := by
  dsimp only
  set d := chanSlabSize t; set L := Nat.clog 2 (2 * t); set P := domPot (ds - 1) L
  set Bperm := 20 * ds + 10 + (10 * t + 12) +
    (90 * (2 * t) * (Nat.log 2 (2 * t) + 1) + 47 * (2 * t) + 56) + 17 +
    (90 * (Nat.log 2 (2 * t) + 1) + 150) * (2 * t) * P + 20
  have hd_ge2 : 2 ≤ d := le_trans hds_ge2 hds_le
  have hwork_le := chanSlabSize_work_le (t := t) hd_ge2
  have hlog_le : Nat.log 2 (2 * t) ≤ L := Nat.log_le_clog 2 (2 * t)
  have hd_le_L : ds - 1 ≤ L + 1 := (by omega : ds - 1 ≤ d).trans (chanSlabSize_le_clog_add_one t)
  have hpot_le : P + 1 ≤ (L + 2) ^ (ds - 1) * 2 ^ (ds - 1) :=
    domPot_add_one_le_chan hd_le_L le_rfl
  have hprod_le : ds.factorial * ((L + 2) * (P + 1) * 2) ≤ t + 2 := by
    have h1 : (L + 2) * (P + 1) * 2 ≤ (L + 2) ^ ds * 2 ^ ds := by
      have h1a : (L + 2) * ((L + 2) ^ (ds - 1) * 2 ^ (ds - 1)) * 2 = (L + 2) ^ ds * 2 ^ ds := by
        have hds_eq : ds = (ds - 1) + 1 := by omega
        conv_rhs => rw [hds_eq, pow_succ, pow_succ]
        ring
      calc (L + 2) * (P + 1) * 2
          ≤ (L + 2) * ((L + 2) ^ (ds - 1) * 2 ^ (ds - 1)) * 2 :=
            Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left _ hpot_le)
        _ = (L + 2) ^ ds * 2 ^ ds := h1a
    have h2 : ds.factorial * ((L + 2) ^ ds * 2 ^ ds) ≤ d.factorial * (L + 2) ^ d * 2 ^ d := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.factorial_le hds_le)
        (Nat.pow_le_pow_right (by omega) hds_le)) (Nat.pow_le_pow_right (by omega) hds_le)
    exact (Nat.mul_le_mul_left _ h1).trans (h2.trans hwork_le)
  have hfact_le : ds.factorial ≤ t + 2 :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (L + 2) * (P + 1) * 2)).trans hprod_le
  have hds_prod_le : ds.factorial * ds ≤ t + 2 := by
    have h1 : ds ≤ (L + 2) * (P + 1) * 2 := by
      calc ds ≤ L + 2 := by omega
        _ ≤ (L + 2) * ((P + 1) * 2) := Nat.le_mul_of_pos_right _ (by omega)
        _ = (L + 2) * (P + 1) * 2 := by ring
    exact (Nat.mul_le_mul_left _ h1).trans hprod_le
  have hBperm_le : Bperm ≤ 300 * t * ((L + 2) * (P + 1) * 2) + 20 * ds + 120 := by
    have h1 : 90 * (2 * t) * (Nat.log 2 (2 * t) + 1) ≤ 90 * (2 * t) * (L + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (90 * (Nat.log 2 (2 * t) + 1) + 150) * (2 * t) * P ≤
        240 * (L + 2) * (2 * t) * P :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 90 * (Nat.log 2 (2 * t) + 1) +
        150 ≤ 240 * (L + 2)))
    have h3 : 10 * t + 47 * (2 * t) ≤ 60 * (2 * t) * (L + 2) := by
      have h3a : 60 * (2 * t) * 2 ≤ 60 * (2 * t) * (L + 2) := Nat.mul_le_mul_left _ (by omega)
      linarith
    have h4 : 240 * (L + 2) * (2 * t) * P ≤ 300 * (L + 2) * (2 * t) * P :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    have h5 : 90 * (2 * t) * (L + 2) + 60 * (2 * t) * (L + 2) ≤ 300 * (L + 2) * (2 * t) := by
      have : 90 * (2 * t) * (L + 2) + 60 * (2 * t) * (L + 2) = 150 * (L + 2) * (2 * t) := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have h6 : 300 * t * ((L + 2) * (P + 1) * 2) =
        300 * (L + 2) * (2 * t) * P + 300 * (L + 2) * (2 * t) := by ring
    dsimp only [Bperm]; linarith
  have hB_total : ds.factorial * Bperm ≤ 300 * t * (t + 2) + 140 * (t + 2) := by
    have h1 := Nat.mul_le_mul_left ds.factorial hBperm_le
    have h2 : ds.factorial * (300 * t * ((L + 2) * (P + 1) * 2) + 20 * ds + 120) =
        300 * t * (ds.factorial * ((L + 2) * (P + 1) * 2)) +
        20 * (ds.factorial * ds) + 120 * ds.factorial := by ring
    have h3 := Nat.mul_le_mul_left (300 * t) hprod_le; linarith
  have hCbs_le : (40 * (Nat.log 2 ds + 1) + 70) * (t * t) ≤ t * t * (40 * (Nat.log 2 d + 1) +
    70) := by
    have hlog : Nat.log 2 ds ≤ Nat.log 2 d := Nat.log_mono_right hds_le
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have hds_le_t : ds ≤ t + 2 := (Nat.le_mul_of_pos_left _ (Nat.factorial_pos ds)).trans hds_prod_le
  have h144t : 144 * t ≤ t * t * 144 := by
    have : 144 * t * 1 ≤ 144 * t * t := Nat.mul_le_mul_left _ ht; linarith
  have hcomb : t * t * 300 + t * t * 144 + t * t * (40 * (Nat.log 2 d + 1) + 70) ≤
      t * t * (40 * (Nat.log 2 d + 1) + 1600) := by
    have : t * t * 300 + t * t * 144 + t * t * (40 * (Nat.log 2 d + 1) + 70) =
        t * t * (40 * (Nat.log 2 d + 1) + 514) := by ring
    rw [this]; exact Nat.mul_le_mul_left _ (by omega)
  have h300 : 300 * t * (t + 2) = t * t * 300 + 600 * t := by ring
  linarith
private structure ChanSlabRegs (t bAB bBC bAC M work d : ℕ) (s : Data 44) : Prop where
  rT : s.regs zT = t
  rAB : s.regs zBaseAB = bAB
  rBC : s.regs zBaseBC = bBC
  rAC : s.regs zBaseAC = bAC
  rM : s.regs zM = M
  rWork : s.regs zWork = work
  rD : s.regs zD = d
  rZero : s.regs zZero = 0
  rOne : s.regs zOne = 1
  rTwo : s.regs zTwo = 2
  rTwoM : s.regs zTwoM = 2 * M
  rThreeM : s.regs zThreeM = 3 * M

private theorem ChanSlabRegs.of_regs_lt13 {t bAB bBC bAC M work d : ℕ} {s u : Data 44}
    (hs : ChanSlabRegs t bAB bBC bAC M work d s)
    (heq : ∀ i : Fin 44, i.val < 13 → i ≠ zAns → u.regs i = s.regs i) :
    ChanSlabRegs t bAB bBC bAC M work d u :=
  ⟨(heq zT (by decide) (by decide)).trans hs.rT,
   (heq zBaseAB (by decide) (by decide)).trans hs.rAB,
   (heq zBaseBC (by decide) (by decide)).trans hs.rBC,
   (heq zBaseAC (by decide) (by decide)).trans hs.rAC,
   (heq zM (by decide) (by decide)).trans hs.rM,
   (heq zWork (by decide) (by decide)).trans hs.rWork,
   (heq zD (by decide) (by decide)).trans hs.rD,
   (heq zZero (by decide) (by decide)).trans hs.rZero,
   (heq zOne (by decide) (by decide)).trans hs.rOne,
   (heq zTwo (by decide) (by decide)).trans hs.rTwo,
   (heq zTwoM (by decide) (by decide)).trans hs.rTwoM,
   (heq zThreeM (by decide) (by decide)).trans hs.rThreeM⟩

private theorem exec_chanDomSlabPermPrep {w bAB bBC bAC M work d b0 ds pIdx : ℕ}
    {I : ZeroTriangleInstance} {ufMem : ℕ → ℕ} (v : Data 44)
    (hds_ge2 : 2 ≤ ds) (hds_le : ds ≤ d) (hb0_ds : b0 + ds ≤ I.t) (hlt_p : pIdx < ds.factorial)
    (hmat_of_mod : ∀ {m : ℕ → ℕ},
      Modifies (Block.mk work (2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t)).footprint ufMem m →
      MatrixMem I bAB bBC bAC M m)
    (hv_mod : Modifies (Block.mk work (2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t)).footprint
      ufMem v.mem)
    (hreg : ChanSlabRegs I.t bAB bBC bAC M work d v)
    (hvB0 : v.regs zB0 = b0) (hvDs : v.regs zDs = ds) (hvPIdx : v.regs zPIdx = pIdx)
    (hdisj : bAB + I.t * I.t ≤ work ∧ bBC + I.t * I.t ≤ work ∧ bAC + I.t * I.t ≤ work)
    (hfit_val : Fits w (8 * M + 4)) (hfit_fact : Fits w ds.factorial)
    (hfit_addr : Fits w (chanStackBase work d I.t + 3 * d * I.t + I.t * I.t + 2 * I.t + 4)) :
    let Fsub := (Block.mk work (2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t)).footprint
    let π := fyDecode ds pIdx
    ∃ v₃ pts0, ExecWithin w chanDomSlabPermPrepCode v v₃
        (20 * ds + 10 + (10 * I.t + 12) +
          (90 * (2 * I.t) * (Nat.log 2 (2 * I.t) + 1) + 47 * (2 * I.t) + 56)) ∧
      Modifies Fsub ufMem v₃.mem ∧ Block.HoldsList work π v₃.mem ∧
      Block.HoldsList (chanLevelBase work d I.t) pts0 v₃.mem ∧
      pts0.Perm (List.range (2 * I.t)) ∧
      pts0.Pairwise (fun p q => domCoordKey I M b0 π 0 p ≤ domCoordKey I M b0 π 0 q) ∧
      v₃.regs zK = 2 * I.t ∧ ∀ i : Fin 44, i.val < 18 → v₃.regs i = v.regs i := by
  dsimp only
  set Fsub := (Block.mk work (2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t)).footprint
  set π := fyDecode ds pIdx
  have hπ_perm : π.Perm (List.range ds) := fyDecode_perm ds pIdx
  have hfit_flat : Fits w (work + 2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t +
      I.t * I.t + 2 * I.t + 4) := hfit_addr
  have h1_d2t : 2 * I.t ≤ d * (2 * I.t) := by
    have := Nat.mul_le_mul_right (2 * I.t) (show 1 ≤ d by omega)
    rwa [Nat.one_mul] at this
  obtain ⟨v₁, hv1_ex, hv1_mod, hv1_π, hv1_r⟩ :=
    exec_fyDecodeCode v hreg.rWork hreg.rD hvDs hvPIdx hreg.rOne hds_le
      (hfit_flat.of_le (by omega)) (hfit_fact.of_le (le_of_lt hlt_p))
  have hv1_r18 (i : Fin 44) (hi : i.val < 18) : v₁.regs i = v.regs i :=
    hv1_r i (by omega) (fun e => by
      have := congrArg Fin.val e
      dsimp only [zI] at this
      omega)
  have htp_eq : work + (d + d) + (I.t + I.t) + (I.t + I.t) = chanTmpPtsBase work d I.t := by
    dsimp only [chanTmpPtsBase]
    omega
  have hfill : ∃ v₂, ExecWithin w (ram[
        zS0 ← zD + zD; zS1 ← zT + zT; zK ← zS1;
        zS2 ← zWork + zS0; zS2 ← zS2 + zS1; zS2 ← zS2 + zS1;
        ⟪fillRangeLoop zS2 zK zI zOne zS3⟫;
        zCoord ← #0 ] : Code .standard 44) v₁ v₂ (10 * I.t + 12) ∧
      Modifies (Block.mk (chanTmpPtsBase work d I.t) (2 * I.t)).footprint v₁.mem v₂.mem ∧
      Block.HoldsList (chanTmpPtsBase work d I.t) (List.range (2 * I.t)) v₂.mem ∧
      v₂.regs zK = 2 * I.t ∧ v₂.regs zCoord = 0 ∧
      ∀ i : Fin 44, i.val < 18 → v₂.regs i = v₁.regs i := by
    refine WP.exists_execWithin ?_
    wram_exec (disch := first | assumption | fits | omega)
      [(hv1_r18 zD (by decide)).trans hreg.rD, (hv1_r18 zT (by decide)).trans hreg.rT,
       (hv1_r18 zWork (by decide)).trans hreg.rWork]
    refine WP.of_spec (exec_fillRangeLoop (base := chanTmpPtsBase work d I.t) (N := 2 * I.t)
      (by decide) _ (by wram_simp [htp_eq]) (by wram_simp; omega)
      (by wram_simp [hv1_r18 zOne (by decide), hreg.rOne])
      (hfit_flat.of_le (by dsimp only [chanTmpPtsBase]; omega))) ?_
    rintro v₂' ⟨hmod2', hhold2', hr2'⟩
    wram_exec
    refine ⟨hmod2', hhold2',
      by
        wram_simp [hr2' zK (by decide) (by decide)]
        omega,
      by wram_simp, fun i hi => ?_⟩
    have hne : i ≠ zCoord ∧ i ≠ zI ∧ i ≠ zS3 ∧ i ≠ zS2 ∧ i ≠ zK ∧ i ≠ zS1 ∧ i ≠ zS0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        intro e
        have := congrArg Fin.val e
        dsimp only [zCoord, zI, zS3, zS2, zK, zS1, zS0] at this
        omega
    rw [Data.set_regs, Function.update_of_ne hne.1, hr2' i hne.2.1 hne.2.2.1]
    simp only [Data.set_regs, Function.update_of_ne hne.2.2.2.1,
      Function.update_of_ne hne.2.2.2.2.1, Function.update_of_ne hne.2.2.2.2.2.1,
      Function.update_of_ne hne.2.2.2.2.2.2]
  obtain ⟨v₂, hv2_ex, hv2_mod, hv2_pts, hv2_K, hv2_C, hv2_r18⟩ := hfill
  have hv2_mod_F : Modifies Fsub ufMem v₂.mem := fun a ha => by
    simp only [Fsub, Block.mem_footprint, Block.Owns] at ha
    have h1 := Modifies.block_iff.mp hv2_mod a (by dsimp only [chanTmpPtsBase]; omega)
    have h2 := Modifies.block_iff.mp hv1_mod a (by dsimp only; omega)
    exact h1.trans (h2.trans (hv_mod a
      (by simpa only [Fsub, Block.mem_footprint, Block.Owns] using ha)))
  have hv2_π : Block.HoldsList work π v₂.mem := fun q => by
    dsimp only [Block.read]
    have hql : q.val < ds := lt_of_lt_of_eq q.isLt (hπ_perm.length_eq.trans List.length_range)
    rw [Modifies.block_iff.mp hv2_mod _ (by dsimp only [chanTmpPtsBase]; omega)]
    exact hv1_π q
  have hv2_r (i : Fin 44) (hi : i.val < 18) : v₂.regs i = v.regs i :=
    (hv2_r18 i hi).trans (hv1_r18 i hi)
  let l2 {r : Fin 44} (hr : r.val < 18) {val} (hv : v.regs r = val) := (hv2_r r hr).trans hv
  obtain ⟨v₃, hv3_ex, pts0, hv3_mod, hv3_hold, hv3_perm, hv3_pw, hv3_r⟩ :=
    exec_buildCoordKeysAndSortCode (I := I) (M := M) (b0 := b0) (c := 0) (sz := 2 * I.t)
      v₂ rfl (hmat_of_mod hv2_mod_F) hv2_π hπ_perm hb0_ds hds_le (by omega)
      List.length_range le_rfl (fun p hp => List.mem_range.mp hp) hv2_pts hdisj
      (l2 (by decide) hreg.rT) (l2 (by decide) hreg.rAB) (l2 (by decide) hreg.rBC)
      (l2 (by decide) hreg.rM) (l2 (by decide) hreg.rTwoM) (l2 (by decide) hreg.rWork)
      (l2 (by decide) hreg.rD) (l2 (by decide) hvB0) (l2 (by decide) hreg.rZero)
      (l2 (by decide) hreg.rOne) (l2 (by decide) hreg.rTwo) hv2_C hv2_K hfit_val
      (hfit_addr.of_le (by omega))
  refine ⟨v₃, pts0, (hv1_ex.seq (execWithin_append hv2_ex hv3_ex)).mono (by omega), fun a ha => ?_,
    fun q => ?_, by simpa only [Nat.zero_mul, Nat.add_zero] using hv3_hold, hv3_perm, hv3_pw,
    (hv3_r zK (by decide)).trans hv2_K, fun i hi => (hv3_r i (by omega)).trans (hv2_r i hi)⟩
  · exact (hv3_mod a (by
      simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, chanKeyBase, chanLevelBase,
        Fsub, not_or] at ha ⊢
      omega)).trans (hv2_mod_F a ha)
  · dsimp only [Block.read]
    have hql : q.val < ds := lt_of_lt_of_eq q.isLt (hπ_perm.length_eq.trans List.length_range)
    rw [hv3_mod _ (by
      simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, chanKeyBase,
        chanLevelBase, not_or]
      omega)]
    exact hv2_π q

private theorem exec_chanDomSlabPermStep {w bAB bBC bAC M work d b0 ds pIdx : ℕ}
    {I : ZeroTriangleInstance} {ufMem : ℕ → ℕ} (v : Data 44)
    (hds_ge2 : 2 ≤ ds) (hds_le : ds ≤ d) (hb0_ds : b0 + ds ≤ I.t) (hlt_p : pIdx < ds.factorial)
    (hmat_of_mod : ∀ {m : ℕ → ℕ},
      Modifies (Block.mk work (2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t)).footprint ufMem m →
      MatrixMem I bAB bBC bAC M m)
    (hv_mod : Modifies (Block.mk work (2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t)).footprint
      ufMem v.mem)
    (hreg : ChanSlabRegs I.t bAB bBC bAC M work d v)
    (hvB0 : v.regs zB0 = b0) (hvDs : v.regs zDs = ds) (hvFact : v.regs zFact = ds.factorial)
    (hvPIdx : v.regs zPIdx = pIdx) (hvMC : v.regs zMCoord = ds - 1) (hvans : v.regs zAns ≤ 1)
    (hdisj : bAB + I.t * I.t ≤ work ∧ bBC + I.t * I.t ≤ work ∧ bAC + I.t * I.t ≤ work)
    (hfit_val : Fits w (8 * M + 4)) (hfit_fact : Fits w ds.factorial)
    (hfit_addr : Fits w (chanStackBase work d I.t + 3 * d * I.t + I.t * I.t + 2 * I.t + 4)) :
    let Fsub := (Block.mk work (2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t)).footprint
    let Bperm := 20 * ds + 10 + (10 * I.t + 12) +
      (90 * (2 * I.t) * (Nat.log 2 (2 * I.t) + 1) + 47 * (2 * I.t) + 56) + 17 +
      (90 * (Nat.log 2 (2 * I.t) + 1) + 150) * (2 * I.t) *
        domPot (ds - 1) (Nat.clog 2 (2 * I.t)) + 20
    let Cbs := 40 * (Nat.log 2 ds + 1) + 70
    ∃ v', ExecWithin w chanDomSlabPermStepCode v v'
        (Bperm - 2 + Cbs * (domFramePairs I b0 ds (fyDecode ds pIdx) (List.range (2 * I.t))).card) ∧
      Modifies Fsub ufMem v'.mem ∧ v'.regs zAns ≤ 1 ∧ v'.regs zPIdx = pIdx + 1 ∧
      (v'.regs zAns = 1 ↔ v.regs zAns = 1 ∨
        ∃ p ∈ domFramePairs I b0 ds (fyDecode ds pIdx) (List.range (2 * I.t)),
          SlabHasHit I b0 ds p.1 p.2) ∧
      ∀ i : Fin 44, i.val < 18 → i ≠ zAns → i ≠ zPIdx → v'.regs i = v.regs i := by
  dsimp only
  set Fsub := (Block.mk work (2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t)).footprint
  set π := fyDecode ds pIdx
  have hπ_perm : π.Perm (List.range ds) := fyDecode_perm ds pIdx
  have h3dt_ge3 : 3 ≤ 3 * d * I.t := by
    have : 1 ≤ d * I.t := Nat.mul_pos (by omega) (by omega)
    rw [Nat.mul_assoc]
    omega
  obtain ⟨v₃, pts0, hv3_ex, hv3_mod_F, hv3_π, hv3_hold, hv3_perm, hv3_pw, hv3_K, hv3_r⟩ :=
    exec_chanDomSlabPermPrep v hds_ge2 hds_le hb0_ds hlt_p hmat_of_mod hv_mod hreg hvB0 hvDs
      hvPIdx hdisj hfit_val hfit_fact hfit_addr
  let v₃' := v₃.set zSp 0
  have hv3_sp0 : Exec (B := .standard) w (.op (.const zSp 0)) v₃ v₃' 1 := Exec.const (fits_zero w)
  have hv3_r18 (i : Fin 44) (hi : i.val < 18) : v₃'.regs i = v.regs i := by
    have hne : i ≠ zSp := fun e => by
      have := congrArg Fin.val e
      dsimp only [zSp] at this
      omega
    rw [Data.set_regs, Function.update_of_ne hne, hv3_r i hi]
  obtain ⟨v₄, hv4_ex, hv4_mod, hsm0, hsm1, hsm2, hv4_sp, hv4_r⟩ :=
    exec_domDfsPushCode (rc := zZero) (rl := zZero) (rr := zK) (sp := 0) v₃'
      (by decide) (by decide) (by decide) ((hv3_r18 zT (by decide)).trans hreg.rT)
      ((hv3_r18 zWork (by decide)).trans hreg.rWork) ((hv3_r18 zD (by decide)).trans hreg.rD)
      ((hv3_r18 zOne (by decide)).trans hreg.rOne)
      (by simp only [v₃', Data.set_regs, Function.update_self])
      ((hv3_r18 zZero (by decide)).trans hreg.rZero) ((hv3_r18 zZero (by decide)).trans hreg.rZero)
      (by rw [Data.set_regs, Function.update_of_ne (by decide), hv3_K])
      (hfit_addr.of_le (by omega))
  have hv4_r18 (i : Fin 44) (hi : i.val < 18) : v₄.regs i = v.regs i :=
    (hv4_r i (by omega) (fun e => by
      have := congrArg Fin.val e
      dsimp only [zSp] at this
      omega)).trans (hv3_r18 i hi)
  have hv4_mod_F : Modifies Fsub ufMem v₄.mem := fun a ha =>
    (Modifies.block_iff.mp hv4_mod a (by
      simp only [Fsub, Block.mem_footprint, Block.Owns, chanStackBase] at ha ⊢
      omega)).trans (hv3_mod_F a ha)
  have hv4_π : Block.HoldsList work π v₄.mem := fun q => by
    dsimp only [Block.read]
    have hql : q.val < ds := lt_of_lt_of_eq q.isLt (hπ_perm.length_eq.trans List.length_range)
    rw [Modifies.block_iff.mp hv4_mod _ (by dsimp only [chanStackBase]; omega)]
    exact hv3_π q
  have hv4_pts0 : Block.HoldsList (chanLevelBase work d I.t) pts0 v₄.mem := fun q => by
    dsimp only [Block.read]
    have hql : q.val < 2 * I.t :=
      lt_of_lt_of_eq q.isLt (hv3_perm.length_eq.trans List.length_range)
    have h1_d2t : 2 * I.t ≤ d * (2 * I.t) := by
      have := Nat.mul_le_mul_right (2 * I.t) (show 1 ≤ d by omega)
      rwa [Nat.one_mul] at this
    rw [Modifies.block_iff.mp hv4_mod _ (by dsimp only [chanLevelBase, chanStackBase]; omega)]
    exact hv3_hold q
  let l4 {r : Fin 44} (hr : r.val < 18) {val} (hv : v.regs r = val) := (hv4_r18 r hr).trans hv
  have hv4_ctx : ChanDomCtx I bAB bBC bAC M work d b0 ds π v₄ :=
    ⟨hmat_of_mod hv4_mod_F, hv4_π, l4 (by decide) hreg.rT, l4 (by decide) hreg.rAB,
      l4 (by decide) hreg.rBC, l4 (by decide) hreg.rAC, l4 (by decide) hreg.rM,
      l4 (by decide) hreg.rWork, l4 (by decide) hreg.rD, l4 (by decide) hvB0, l4 (by decide) hvDs,
      l4 (by decide) hvMC, l4 (by decide) hreg.rZero, l4 (by decide) hreg.rOne,
      l4 (by decide) hreg.rTwo, l4 (by decide) hreg.rTwoM, l4 (by decide) hreg.rThreeM,
      (hv4_r18 zAns (by decide)).symm ▸ hvans⟩
  obtain ⟨v₅, hv5_ex, hv5_ctx, hv5_mod, hv5_ans, hv5_r⟩ :=
    exec_domDfsLoopCode v₄ hv4_ctx hπ_perm hb0_ds hds_le hds_ge2 (by omega)
      hv4_pts0 hv3_perm hv3_pw (by simpa using hv4_sp)
      (by simpa using hsm0) (by simpa using hsm1) (by simpa using hsm2) hdisj hfit_val hfit_addr
  let v' := v₅.set zPIdx (pIdx + 1)
  have hv5_pidx : v₅.regs zPIdx = pIdx :=
    (hv5_r zPIdx (by decide) (by decide)).trans (l4 (by decide) hvPIdx)
  have hstep_p1 : Exec (B := .standard) w (.op (.bin .add zPIdx zPIdx zOne)) v₅ v' 1 := by
    simpa only [v', hv5_pidx, hv5_ctx.rOne, BinOp.eval] using
      Exec.bin (w := w) (x := v₅) (f := .add) (d := zPIdx) (i := zPIdx) (j := zOne)
        (by simp only [hv5_pidx, hv5_ctx.rOne, BinOp.eval]; exact hfit_fact.of_le (by omega))
  have hfull_p := hv3_ex.seq (hv3_sp0.within.seq (hv4_ex.seq (hv5_ex.seq hstep_p1.within)))
  refine ⟨v', hfull_p.mono (by omega), fun a ha => ?_,
    by rw [Data.set_regs, Function.update_of_ne (by decide)]; exact hv5_ctx.ans_le,
    by simp only [v', Data.set_regs, Function.update_self],
    by rw [Data.set_regs, Function.update_of_ne (by decide), hv5_ans, hv4_r18 zAns (by decide)],
    fun i hi hneA hneP => by
      rw [Data.set_regs, Function.update_of_ne hneP, hv5_r i hi hneA, hv4_r18 i hi]⟩
  exact (hv5_mod a (by
    simp only [chanDfsFootprint, Fsub, Block.mem_footprint, Block.Owns, chanKeyBase] at ha ⊢
    omega)).trans (hv4_mod_F a ha)

private theorem exec_chanDomSlabPermLoop {w bAB bBC bAC M work d b0 ds initAns : ℕ}
    {I : ZeroTriangleInstance} (uf : Data 44)
    (hd_eq : d = chanSlabSize I.t) (hds_ge2 : 2 ≤ ds) (hds_le : ds ≤ d) (hb0_ds : b0 + ds ≤ I.t)
    (hmat_of_mod : ∀ {m : ℕ → ℕ},
      Modifies (Block.mk work (2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t)).footprint
      uf.mem m → MatrixMem I bAB bBC bAC M m)
    (hreg : ChanSlabRegs I.t bAB bBC bAC M work d uf)
    (hB0 : uf.regs zB0 = b0) (hDs : uf.regs zDs = ds) (hFact : uf.regs zFact = ds.factorial)
    (hPIdx : uf.regs zPIdx = 0) (hMC : uf.regs zMCoord = ds - 1)
    (hans : uf.regs zAns ≤ 1) (hans_eq : uf.regs zAns = initAns)
    (hdisj : bAB + I.t * I.t ≤ work ∧ bBC + I.t * I.t ≤ work ∧ bAC + I.t * I.t ≤ work)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work d I.t + 3 * d * I.t + I.t * I.t + 2 * I.t + 4)) :
    let Fsub := (Block.mk work (2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t)).footprint
    let Bperm := 20 * ds + 10 + (10 * I.t + 12) +
      (90 * (2 * I.t) * (Nat.log 2 (2 * I.t) + 1) + 47 * (2 * I.t) + 56) + 17 +
      (90 * (Nat.log 2 (2 * I.t) + 1) + 150) * (2 * I.t) *
        domPot (ds - 1) (Nat.clog 2 (2 * I.t)) + 20
    ∃ u₁, ExecWithin w chanDomSlabPermLoopCode uf u₁
        (ds.factorial * Bperm + (40 * (Nat.log 2 ds + 1) + 70) * (I.t * I.t) + 2) ∧
      Modifies Fsub uf.mem u₁.mem ∧ u₁.regs zAns ≤ 1 ∧
      (u₁.regs zAns = 1 ↔ initAns = 1 ∨
        ∃ a b c : Fin I.t, b0 ≤ b.val ∧ b.val < b0 + ds ∧ I.wAB a b + I.wBC b c + I.wAC a c = 0) ∧
      ∀ i : Fin 44, i.val < 15 → i ≠ zAns → u₁.regs i = uf.regs i := by
  dsimp only
  set L := Nat.clog 2 (2 * I.t)
  set Fsub := (Block.mk work (2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t)).footprint
  set Bperm := 20 * ds + 10 + (10 * I.t + 12) +
    (90 * (2 * I.t) * (Nat.log 2 (2 * I.t) + 1) + 47 * (2 * I.t) + 56) + 17 +
    (90 * (Nat.log 2 (2 * I.t) + 1) + 150) * (2 * I.t) * domPot (ds - 1) L + 20
  set Cbs := 40 * (Nat.log 2 ds + 1) + 70
  have hfact_le : ds.factorial ≤ I.t + 2 := by
    have hwork := chanSlabSize_work_le (t := I.t) (by omega : 2 ≤ chanSlabSize I.t)
    have h1 : ds.factorial ≤ (chanSlabSize I.t).factorial := Nat.factorial_le (hd_eq ▸ hds_le)
    have h2 : (chanSlabSize I.t).factorial ≤
        (chanSlabSize I.t).factorial * ((L + 2) ^ chanSlabSize I.t * 2 ^ chanSlabSize I.t) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← Nat.mul_assoc] at h2
    exact h1.trans (h2.trans hwork)
  have hfit_fact : Fits w ds.factorial := hfit_addr.of_le (by dsimp only [chanStackBase]; omega)
  let μperm (pIdx : ℕ) : ℕ :=
    ∑ j ∈ Finset.Ico pIdx ds.factorial,
      (Bperm + Cbs * (domFramePairs I b0 ds (fyDecode ds j) (List.range (2 * I.t))).card)
  let Pperm (pIdx : ℕ) (v : Data 44) : Prop :=
    pIdx ≤ ds.factorial ∧ Modifies Fsub uf.mem v.mem ∧
    (∀ i : Fin 44, i.val < 18 → i ≠ zAns → i ≠ zPIdx → v.regs i = uf.regs i) ∧
    v.regs zPIdx = pIdx ∧ v.regs zAns ≤ 1 ∧
    (v.regs zAns = 1 ↔ initAns = 1 ∨
      ∃ j < pIdx, ∃ p ∈ domFramePairs I b0 ds (fyDecode ds j) (List.range (2 * I.t)),
        SlabHasHit I b0 ds p.1 p.2)
  have hinit_perm : Pperm 0 uf :=
    ⟨Nat.zero_le _, Modifies.refl _ _, fun _ _ _ _ => rfl, hPIdx, hans, by
      rw [hans_eq]
      exact ⟨Or.inl, fun h => h.elim id fun ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)⟩⟩
  obtain ⟨u₁, hu1_loop, ⟨pEnd, hpEnd_le, hu1_mod, hu1_r, hu1_pidx, hu1_ans, hu1_iff⟩, hstop_p⟩ :=
    loop_pot_state_spec (cond := Cond.lt zPIdx zFact) (body := chanDomSlabPermStepCode) Pperm μperm
      (fun pIdx v ⟨hp_le, hv_mod, hv_r, hvPIdx, hvans, hviff⟩ hlt_p => by
      have hv_fact : v.regs zFact = ds.factorial :=
        (hv_r zFact (by decide) (by decide) (by decide)).trans hFact
      simp only [Cond.holds_lt, hvPIdx, hv_fact] at hlt_p
      obtain ⟨v', hv'_ex, hv'_mod, hv'_ans, hv'_pidx, hv'_iff, hv'_r⟩ :=
        exec_chanDomSlabPermStep v hds_ge2 hds_le hb0_ds hlt_p hmat_of_mod hv_mod
          (hreg.of_regs_lt13 fun i hi hne => hv_r i (by omega) hne (fun e => by
            have := congrArg Fin.val e; dsimp only [zPIdx] at this; omega))
          ((hv_r zB0 (by decide) (by decide) (by decide)).trans hB0)
          ((hv_r zDs (by decide) (by decide) (by decide)).trans hDs) hv_fact hvPIdx
          ((hv_r zMCoord (by decide) (by decide) (by decide)).trans hMC) hvans
          hdisj hfit_val hfit_fact hfit_addr
      refine ⟨pIdx + 1, v', _, hv'_ex, ⟨by omega, hv'_mod, fun i hi hA hP =>
        (hv'_r i hi hA hP).trans (hv_r i hi hA hP), hv'_pidx, hv'_ans, ?_⟩, ?_⟩
      · rw [hv'_iff, hviff]
        refine ⟨?_, ?_⟩
        · rintro ((h0 | ⟨j, hj, p, hp, hhit⟩) | ⟨p, hp, hhit⟩)
          · exact Or.inl h0
          · exact Or.inr ⟨j, by omega, p, hp, hhit⟩
          · exact Or.inr ⟨pIdx, by omega, p, hp, hhit⟩
        · rintro (h0 | ⟨j, hj, p, hp, hhit⟩)
          · exact Or.inl (Or.inl h0)
          · by_cases hje : j = pIdx
            · subst hje
              exact Or.inr ⟨p, hp, hhit⟩
            · exact Or.inl (Or.inr ⟨j, by omega, p, hp, hhit⟩)
      · have hsplit_μ : μperm pIdx =
            (Bperm + Cbs * (domFramePairs I b0 ds (fyDecode ds pIdx) (List.range (2 * I.t))).card) +
              μperm (pIdx + 1) := Finset.sum_eq_sum_Ico_succ_bot hlt_p _
        rw [hsplit_μ]
        dsimp only [Bperm, Cbs, L]
        omega) hinit_perm
  have hpEnd_eq : pEnd = ds.factorial := by
    have hu1_fact : u₁.regs zFact = ds.factorial :=
      (hu1_r zFact (by decide) (by decide) (by decide)).trans hFact
    simp only [Cond.holds_lt, hu1_pidx, hu1_fact, not_lt] at hstop_p
    omega
  have hsum_eq : μperm 0 = ds.factorial * Bperm + Cbs * (I.t * I.t) := by
    dsimp only [μperm]
    rw [Nat.Ico_zero_eq_range, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, ← Finset.mul_sum, sum_card_domFramePairs_fyDecode]
  rw [hsum_eq] at hu1_loop
  refine ⟨u₁, hu1_loop, hu1_mod, hu1_ans, ?_, fun i hi hne => hu1_r i (by omega) hne
    (fun e => by have := congrArg Fin.val e; dsimp only [zPIdx] at this; omega)⟩
  rw [hu1_iff, hpEnd_eq]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨_, _, ⟨a, c⟩, _, ⟨b, hlo, hhi, hsum⟩⟩
    exact ⟨a, b, c, hlo, hhi, hsum⟩
  · rintro ⟨a, b, c, hlo, hhi, hsum⟩
    obtain ⟨j, ⟨hj, hmatch⟩, _⟩ := existsUnique_fyDecode_slabPermMatches ds
      (fun k => if hk : b0 + k < I.t then I.wAB a ⟨b0 + k, hk⟩ + I.wBC ⟨b0 + k, hk⟩ c else 0)
    refine ⟨j, hj, (a, c), ?_, ⟨b, hlo, hhi, hsum⟩⟩
    simp only [domFramePairs, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_range]
    exact ⟨by have := a.isLt; omega, by have := c.isLt; omega, hmatch⟩

private theorem exec_computeFactCode {w ds : ℕ} (u₀ : Data 44) (hds : 2 ≤ ds)
    (hu0_ds : u₀.regs zDs = ds) (hu0_1 : u₀.regs zOne = 1) (hfit_fact : Fits w ds.factorial) :
    ∃ uf, ExecWithin w computeFactCode u₀ uf (4 * ds + 8) ∧
      uf.mem = u₀.mem ∧ uf.regs zFact = ds.factorial ∧ uf.regs zMCoord = ds - 1 ∧
      uf.regs zPIdx = 0 ∧ ∀ i : Fin 44, i.val < 15 → uf.regs i = u₀.regs i := by
  have hds_le_fact : ds ≤ ds.factorial := Nat.self_le_factorial ds
  have hfit1 : Fits w 1 := hfit_fact.of_le (by omega)
  let Pfact (k : ℕ) (v : Data 44) : Prop :=
    1 ≤ k ∧ k ≤ ds ∧ v.mem = u₀.mem ∧ v.regs zDs = ds ∧ v.regs zOne = 1 ∧
    v.regs zFact = k.factorial
  have h1 : ∃ uf, ExecWithin w computeFactCode u₀ uf (4 * ds + 8) ∧
      uf.mem = u₀.mem ∧ uf.regs zFact = ds.factorial ∧ uf.regs zMCoord = ds - 1 ∧
      uf.regs zPIdx = 0 := by
    refine WP.exists_execWithin ?_
    unfold computeFactCode
    wram_exec [hfit1]
    refine WP.of_spec (ExecWithin.loop_count (index := zI) (limit := zDs) (N := ds) (T := 2)
      Pfact (fun _ hv => hv.2.2.2.1) (by
        intro v ⟨hk1, hkle, hvm, hvds, hvo, hvf⟩ hlt_k
        set k := v.regs zI
        have hfit_k1 : Fits w (k + 1) := hfit_fact.of_le (by omega)
        have hfit_fk1 : Fits w (k.factorial * (k + 1)) := by
          rw [Nat.mul_comm, ← Nat.factorial_succ]
          exact hfit_fact.of_le (Nat.factorial_le (by omega))
        wram_exec [hvo, hvf, hfit_k1, hfit_fk1]
        refine ⟨⟨by omega, by omega, hvm, by wram_simp [hvds], by wram_simp [hvo], ?_⟩,
          by wram_simp; rfl⟩
        wram_simp [Nat.factorial_succ, Nat.mul_comm, k])
      (by wram_simp; omega)
      ⟨by wram_simp, by wram_simp; omega, rfl, by wram_simp [hu0_ds],
       by wram_simp [hu0_1], by wram_simp [Nat.factorial_one]⟩) ?_
    rintro v ⟨⟨_, _, hvm, hvds, hvo, hvf⟩, _⟩
    wram_exec (disch := first | assumption | fits | omega) [hvds, hvo]
    exact ⟨hvm, by wram_simp [hvf], by wram_simp, by wram_simp⟩
  obtain ⟨uf, he, hm, hf, hmc, hp⟩ := h1
  refine ⟨uf, he, hm, hf, hmc, hp, fun i hi => he.regs_eq ?_⟩
  simp only [computeFactCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    Fin.ext_iff, zFact, zI, zMCoord, zPIdx]
  omega

private theorem exec_chanDomSlabBody {w bAB bBC bAC M work b0 : ℕ}
    {I : ZeroTriangleInstance} {xmem : ℕ → ℕ} (u₀ : Data 44) (hlt_b0 : b0 < I.t)
    (hmat_of_mod : ∀ {m : ℕ → ℕ},
      Modifies (Block.mk work (2 * chanSlabSize I.t + 6 * I.t +
        chanSlabSize I.t * (2 * I.t) + 3 * chanSlabSize I.t * I.t)).footprint xmem m →
      MatrixMem I bAB bBC bAC M m)
    (hu0_mod : Modifies (Block.mk work (2 * chanSlabSize I.t + 6 * I.t +
      chanSlabSize I.t * (2 * I.t) + 3 * chanSlabSize I.t * I.t)).footprint xmem u₀.mem)
    (hu0_reg : ChanSlabRegs I.t bAB bBC bAC M work (chanSlabSize I.t) u₀)
    (hu0_B0 : u₀.regs zB0 = b0) (hu0_ds : u₀.regs zDs = min (chanSlabSize I.t) (I.t - b0))
    (hu0_ans : u₀.regs zAns ≤ 1)
    (hdisj : bAB + I.t * I.t ≤ work ∧ bBC + I.t * I.t ≤ work ∧ bAC + I.t * I.t ≤ work)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work (chanSlabSize I.t) I.t +
      3 * chanSlabSize I.t * I.t + I.t * I.t + 2 * I.t + 12)) :
    let d := chanSlabSize I.t
    let ds := min d (I.t - b0)
    let Fsub := (Block.mk work (2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t)).footprint
    let Tslab := I.t * I.t * (40 * (Nat.log 2 d + 1) + 1600) + 600 * I.t + 600
    ∃ u₁, ExecWithin w (ram[
        if zDs = zOne then [ ⟪chanDomSlab1Code⟫ ] else [
          ⟪computeFactCode⟫; ⟪chanDomSlabPermLoopCode⟫ ] ] : Code .standard 44) u₀ u₁
        (Tslab - 10) ∧
      Modifies Fsub xmem u₁.mem ∧ u₁.regs zAns ≤ 1 ∧
      (u₁.regs zAns = 1 ↔ u₀.regs zAns = 1 ∨
        ∃ a b c : Fin I.t, b0 ≤ b.val ∧ b.val < b0 + ds ∧
          I.wAB a b + I.wBC b c + I.wAC a c = 0) ∧
      ∀ i : Fin 44, i.val < 15 → i ≠ zAns → u₁.regs i = u₀.regs i := by
  dsimp only
  set d := chanSlabSize I.t
  set ds := min d (I.t - b0)
  set Fsub := (Block.mk work (2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t)).footprint
  set Tslab := I.t * I.t * (40 * (Nat.log 2 d + 1) + 1600) + 600 * I.t + 600
  have hd_pos : 1 ≤ d := chanSlabSize_pos I.t
  have hds_le_d : ds ≤ d := Nat.min_le_left _ _
  have hb0_ds : b0 + ds ≤ I.t := by dsimp only [ds]; omega
  have hfit_flat : Fits w (work + 2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t +
      I.t * I.t + 2 * I.t + 12) := hfit_addr
  by_cases hds1 : ds = 1
  · obtain ⟨u₁, hu1_ex, hu1_m, hu1_ans, hu1_iff, hu1_r⟩ :=
      exec_chanDomSlab1Code u₀ (hmat_of_mod hu0_mod) hlt_b0 hu0_reg.rT hu0_reg.rAB
        hu0_reg.rBC hu0_reg.rAC hu0_reg.rM hu0_reg.rThreeM hu0_B0 hu0_reg.rZero hu0_reg.rOne
        hu0_reg.rTwo hu0_ans hfit_val (hfit_flat.of_le (by omega))
    obtain ⟨n, hn, he⟩ := hu1_ex
    refine ⟨u₁, ⟨n + 1, ?_, Exec.branch_pos (by
        rw [Cond.holds_eq, hu0_ds, hu0_reg.rOne, hds1]) he⟩,
      hu1_m.symm ▸ hu0_mod, hu1_ans, ?_, fun i hi hne => hu1_r i (by omega) hne
        (fun e => by have := congrArg Fin.val e; dsimp only [zI] at this; omega)
        (fun e => by have := congrArg Fin.val e; dsimp only [zJ] at this; omega)⟩
    · dsimp only [Tslab]
      have h44 : 44 * I.t * I.t ≤ I.t * I.t * (40 * (Nat.log 2 d + 1) + 1600) := by
        calc 44 * I.t * I.t = I.t * I.t * 44 := by ring
          _ ≤ I.t * I.t * (40 * (Nat.log 2 d + 1) + 1600) := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [hu1_iff]
      refine or_congr_right ⟨fun ⟨a, c, h0⟩ =>
        ⟨a, ⟨b0, hlt_b0⟩, c, le_rfl, by dsimp only; omega, h0⟩,
        fun ⟨a, b, c, hlo, hhi, h0⟩ =>
          ⟨a, c, (show b = ⟨b0, hlt_b0⟩ from Fin.ext (by dsimp only at *; omega)) ▸ h0⟩⟩
  · have hds_ge2 : 2 ≤ ds := by dsimp only [ds]; omega
    have hfact_le : ds.factorial ≤ I.t + 2 := by
      have hwork := chanSlabSize_work_le (t := I.t) (by omega : 2 ≤ chanSlabSize I.t)
      have h2 : d.factorial ≤ d.factorial * ((Nat.clog 2 (2 * I.t) + 2) ^ d * 2 ^ d) :=
        Nat.le_mul_of_pos_right _ (by positivity)
      rw [← Nat.mul_assoc] at h2
      exact (Nat.factorial_le hds_le_d).trans (h2.trans hwork)
    obtain ⟨uf, huf_ex, huf_m, huf_fact, huf_mc, huf_pidx, huf_r⟩ :=
      exec_computeFactCode u₀ hds_ge2 hu0_ds hu0_reg.rOne (hfit_flat.of_le (by omega))
    obtain ⟨u₁, hu1_loop, hu1_mod_uf, hu1_ans, hu1_iff, hu1_r⟩ :=
      exec_chanDomSlabPermLoop (initAns := u₀.regs zAns) uf rfl hds_ge2 hds_le_d hb0_ds
        (fun hm => hmat_of_mod fun a ha =>
          (hm a ha).trans ((congrFun huf_m a).trans (hu0_mod a ha)))
        (hu0_reg.of_regs_lt13 fun i hi _ => huf_r i (by omega))
        ((huf_r zB0 (by decide)).trans hu0_B0) ((huf_r zDs (by decide)).trans hu0_ds)
        huf_fact huf_pidx huf_mc (huf_r zAns (by decide) ▸ hu0_ans) (huf_r zAns (by decide))
        hdisj hfit_val (hfit_addr.of_le (by dsimp only [d]; omega))
    have hcost := chanDomSlab_cost_le (t := I.t) (ds := ds) (by omega) hds_ge2 hds_le_d
    obtain ⟨n, hn, he⟩ := huf_ex.seq hu1_loop
    refine ⟨u₁, ⟨n + 2, by
          dsimp only at hcost
          dsimp only [Tslab, d] at hn hcost ⊢
          omega,
        Exec.branch_neg (by
          rw [Cond.holds_eq, hu0_ds, hu0_reg.rOne]
          exact hds1) he⟩,
      fun a ha => (hu1_mod_uf a ha).trans ((congrFun huf_m a).trans (hu0_mod a ha)),
      hu1_ans, hu1_iff, fun i hi hne => (hu1_r i hi hne).trans (huf_r i hi)⟩

private theorem exec_chanDomSlabStep {w bAB bBC bAC M work b0 : ℕ}
    {I : ZeroTriangleInstance} {xmem : ℕ → ℕ} (s : Data 44) (hlt_b0 : b0 < I.t)
    (hmat_of_mod : ∀ {m : ℕ → ℕ},
      Modifies (Block.mk work (2 * chanSlabSize I.t + 6 * I.t +
        chanSlabSize I.t * (2 * I.t) + 3 * chanSlabSize I.t * I.t)).footprint xmem m →
      MatrixMem I bAB bBC bAC M m)
    (hs_mod : Modifies (Block.mk work (2 * chanSlabSize I.t + 6 * I.t +
      chanSlabSize I.t * (2 * I.t) + 3 * chanSlabSize I.t * I.t)).footprint xmem s.mem)
    (hreg : ChanSlabRegs I.t bAB bBC bAC M work (chanSlabSize I.t) s)
    (hsB0 : s.regs zB0 = b0) (hsans : s.regs zAns ≤ 1)
    (hdisj : bAB + I.t * I.t ≤ work ∧ bBC + I.t * I.t ≤ work ∧ bAC + I.t * I.t ≤ work)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work (chanSlabSize I.t) I.t +
      3 * chanSlabSize I.t * I.t + I.t * I.t + 2 * I.t + 12)) :
    let d := chanSlabSize I.t
    let ds := min d (I.t - b0)
    let Fsub := (Block.mk work (2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t)).footprint
    let Tslab := I.t * I.t * (40 * (Nat.log 2 d + 1) + 1600) + 600 * I.t + 600
    ∃ y, ExecWithin w chanDomSlabStepCode s y (Tslab - 4) ∧
      Modifies Fsub xmem y.mem ∧ ChanSlabRegs I.t bAB bBC bAC M work d y ∧
      y.regs zB0 = b0 + ds ∧ y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ s.regs zAns = 1 ∨
        ∃ a b c : Fin I.t, b0 ≤ b.val ∧ b.val < b0 + ds ∧
          I.wAB a b + I.wBC b c + I.wAC a c = 0) := by
  dsimp only
  set d := chanSlabSize I.t
  set ds := min d (I.t - b0)
  set Fsub := (Block.mk work (2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t)).footprint
  set Tslab := I.t * I.t * (40 * (Nat.log 2 d + 1) + 1600) + 600 * I.t + 600
  have hb0_ds : b0 + ds ≤ I.t := by dsimp only [ds]; omega
  have hfit_flat : Fits w (work + 2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t +
      I.t * I.t + 2 * I.t + 12) := hfit_addr
  have hcomp_ds : ∃ u₀, ExecWithin w (ram[
        zDs ← zT - zB0;
        if zD < zDs then [ zDs ← zD ] else [ zS0 ← zS0 ] ] : Code .standard 44) s u₀ 4 ∧
      u₀.mem = s.mem ∧ u₀.regs zDs = ds ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zDs → u₀.regs i = s.regs i := by
    refine WP.exists_execWithin ?_
    by_cases hlt : d < I.t - b0
    · wram_exec (disch := first | assumption | fits | omega) [hreg.rT, hsB0, hreg.rD, hlt]
      exact ⟨rfl, by wram_simp [ds, Nat.min_eq_left (le_of_lt hlt)], fun i _ hne => by
        simp only [Data.set_regs, Function.update_of_ne hne]⟩
    · wram_exec (disch := first | assumption | fits | omega) [hreg.rT, hsB0, hreg.rD, hlt]
      exact ⟨rfl, by wram_simp [ds, Nat.min_eq_right (Nat.le_of_not_lt hlt)], fun i hi hne => by
        simp only [Data.set_regs,
          Function.update_of_ne (ne_of_lt_26_le hi (by decide : 26 ≤ zS0.val)),
          Function.update_of_ne hne]⟩
  obtain ⟨u₀, hu0_ex, hu0_m, hu0_ds, hu0_r⟩ := hcomp_ds
  have hu0_reg : ChanSlabRegs I.t bAB bBC bAC M work d u₀ :=
    hreg.of_regs_lt13 fun i hi _ => hu0_r i (by omega) (fun e => by
      have := congrArg Fin.val e
      dsimp only [zDs] at this
      omega)
  obtain ⟨u₁, hu1_ex, hu1_mod, hu1_ans, hu1_iff, hu1_r⟩ :=
    exec_chanDomSlabBody u₀ hlt_b0 hmat_of_mod (hu0_m.symm ▸ hs_mod) hu0_reg
      ((hu0_r zB0 (by decide) (by decide)).trans hsB0) hu0_ds
      (hu0_r zAns (by decide) (by decide) ▸ hsans) hdisj hfit_val hfit_addr
  have hu1_b0 : u₁.regs zB0 = b0 :=
    (hu1_r zB0 (by decide) (by decide)).trans ((hu0_r zB0 (by decide) (by decide)).trans hsB0)
  have hu1_ds : u₁.regs zDs = ds := (hu1_r zDs (by decide) (by decide)).trans hu0_ds
  let y := u₁.set zB0 (b0 + ds)
  have hadd_b0 : Exec (B := .standard) w (.op (.bin .add zB0 zB0 zDs)) u₁ y 1 := by
    simpa only [y, hu1_b0, hu1_ds, BinOp.eval] using
      Exec.bin (w := w) (x := u₁) (f := .add) (d := zB0) (i := zB0) (j := zDs)
        (by
          simp only [hu1_b0, hu1_ds, BinOp.eval]
          exact hfit_flat.of_le (by omega))
  refine ⟨y, (execWithin_append hu0_ex (hu1_ex.seq hadd_b0.within)).mono
      (by dsimp only [Tslab, d]; omega), hu1_mod,
    hreg.of_regs_lt13 fun i hi hne => by
      have hneB : i ≠ zB0 := fun e => by
        have := congrArg Fin.val e
        dsimp only [zB0] at this
        omega
      have hneD : i ≠ zDs := fun e => by
        have := congrArg Fin.val e
        dsimp only [zDs] at this
        omega
      rw [Data.set_regs, Function.update_of_ne hneB, hu1_r i (by omega) hne,
        hu0_r i (by omega) hneD],
    by simp only [y, Data.set_regs, Function.update_self],
    by
      rw [Data.set_regs, Function.update_of_ne (by decide)]
      exact hu1_ans,
    by
      rw [Data.set_regs, Function.update_of_ne (by decide), hu1_iff,
        hu0_r zAns (by decide) (by decide)]⟩

private theorem exec_chanDomZeroTriangleSub {w bAB bBC bAC M work : ℕ} {I : ZeroTriangleInstance}
    (x : Data 44) (hmat : MatrixMem I bAB bBC bAC M x.mem)
    (hT : x.regs zT = I.t) (hAB : x.regs zBaseAB = bAB) (hBC : x.regs zBaseBC = bBC)
    (hAC : x.regs zBaseAC = bAC) (hM : x.regs zM = M) (hwork : x.regs zWork = work)
    (hans : x.regs zAns = 0)
    (hdisj : bAB + I.t * I.t ≤ work ∧ bBC + I.t * I.t ≤ work ∧ bAC + I.t * I.t ≤ work)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work (chanSlabSize I.t) I.t +
      3 * chanSlabSize I.t * I.t + I.t * I.t + 2 * I.t + 12)) :
    ∃ y, ExecWithin w chanDomZeroTriangleSub x y
        ((I.t / chanSlabSize I.t + 1) *
          (I.t * I.t * (40 * (Nat.log 2 (chanSlabSize I.t) + 1) + 1600) +
            600 * I.t + 600) + 12 * I.t + 120) ∧
      Modifies (Block.mk work (2 * chanSlabSize I.t + 6 * I.t +
        chanSlabSize I.t * (2 * I.t) + 3 * chanSlabSize I.t * I.t)).footprint x.mem y.mem ∧
      y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ ExactTriangle.HasZeroTriangle I.wAB I.wBC I.wAC) := by
  set d := chanSlabSize I.t
  set Fsub := (Block.mk work (2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t)).footprint
  set Tslab := I.t * I.t * (40 * (Nat.log 2 d + 1) + 1600) + 600 * I.t + 600
  have hd_pos : 1 ≤ d := chanSlabSize_pos I.t
  have hfit_log : Fits w (3 * (I.t + 2) + 4) :=
    hfit_addr.of_le (by dsimp only [chanStackBase]; omega)
  have hmat_of_mod : ∀ {m : ℕ → ℕ}, Modifies Fsub x.mem m → MatrixMem I bAB bBC bAC M m :=
    fun hm => hmat.of_modifies_ge hm hdisj
  let Pslab (b0 : ℕ) (s : Data 44) : Prop :=
    b0 ≤ I.t ∧ Modifies Fsub x.mem s.mem ∧ ChanSlabRegs I.t bAB bBC bAC M work d s ∧
    s.regs zB0 = b0 ∧ s.regs zAns ≤ 1 ∧
    (s.regs zAns = 1 ↔ ∃ a b c : Fin I.t, b.val < b0 ∧ I.wAB a b + I.wBC b c + I.wAC a c = 0)
  refine WP.exists_execWithin ?_
  unfold chanDomZeroTriangleSub
  wram_exec (disch := first | assumption | fits | omega) [hM]
  refine WP.of_spec (exec_computeChanSlabSizeCode (t := I.t) _ (by wram_simp [hT]) (by wram_simp)
    (by wram_simp) hfit_log) ?_
  rintro u ⟨hud, hum, hup⟩
  have hu_r (i : Fin 44) (hi : i.val < 12) : (u.set zB0 0).regs i =
      (((((x.set zZero 0).set zOne 1).set zTwo 2).set zTwoM (2 * M)).set zThreeM (3 * M)).regs
        i := by
    have hneB : i ≠ zB0 := fun e => by
      have := congrArg Fin.val e
      dsimp only [zB0] at this
      omega
    have hneD : i ≠ zD := fun e => by
      have := congrArg Fin.val e
      dsimp only [zD] at this
      omega
    have h1 := hup i (by omega) hneD
    rw [Data.set_regs, Function.update_of_ne hneB]
    rwa [show M + M = 2 * M by omega, show 2 * M + M = 3 * M by omega] at h1
  have hu_x (i : Fin 44) (hi : i.val < 7) : (u.set zB0 0).regs i = x.regs i := by
    rw [hu_r i (by omega)]
    have hne (r : Fin 44) (hr : 7 ≤ r.val) : i ≠ r := fun e => by subst e; omega
    simp only [Data.set_regs, Function.update_of_ne (hne zThreeM (by decide)),
      Function.update_of_ne (hne zTwoM (by decide)), Function.update_of_ne (hne zTwo (by decide)),
      Function.update_of_ne (hne zOne (by decide)), Function.update_of_ne (hne zZero (by decide))]
  wram_exec
  have hu_ans : (u.set zB0 0).regs zAns = 0 := (hu_x zAns (by decide)).trans hans
  have hinit_slab : Pslab 0 (u.set zB0 0) :=
    ⟨Nat.zero_le I.t, by rw [Data.set_mem, hum]; exact Modifies.refl _ _,
      ⟨(hu_x zT (by decide)).trans hT, (hu_x zBaseAB (by decide)).trans hAB,
       (hu_x zBaseBC (by decide)).trans hBC, (hu_x zBaseAC (by decide)).trans hAC,
       (hu_x zM (by decide)).trans hM, (hu_x zWork (by decide)).trans hwork,
       by rw [Data.set_regs, Function.update_of_ne (by decide), hud],
       (hu_r zZero (by decide)).trans (by wram_simp),
       (hu_r zOne (by decide)).trans (by wram_simp),
       (hu_r zTwo (by decide)).trans (by wram_simp),
       (hu_r zTwoM (by decide)).trans (by wram_simp),
       (hu_r zThreeM (by decide)).trans (by wram_simp)⟩,
      by simp, hu_ans ▸ Nat.zero_le 1, by simp [hu_ans]⟩
  refine WP.of_spec (loop_pot_state_spec Pslab
    (fun b0 => ((I.t - b0 + d - 1) / d) * (Tslab + 2))
    (fun b0 s ⟨_, hs_mod, hreg, hsB0, hsans, hsiff⟩ hlt_b0 => by
      simp only [Cond.holds_lt, hsB0, hreg.rT] at hlt_b0
      set ds := min d (I.t - b0)
      obtain ⟨y, hy_ex, hy_mod, hy_reg, hyB0, hyans, hyiff⟩ :=
        exec_chanDomSlabStep s hlt_b0 hmat_of_mod hs_mod hreg hsB0 hsans hdisj hfit_val hfit_addr
      have hdiv_drop : (I.t - (b0 + ds) + d - 1) / d + 1 ≤ (I.t - b0 + d - 1) / d := by
        dsimp only [ds]
        by_cases hfull : d < I.t - b0
        · rw [Nat.min_eq_left (le_of_lt hfull),
            show I.t - b0 + d - 1 = (I.t - (b0 + d) + d - 1) + d by omega,
            Nat.add_div_right _ hd_pos]
        · rw [Nat.min_eq_right (Nat.le_of_not_lt hfull),
            show I.t - (b0 + (I.t - b0)) = 0 by omega, Nat.zero_add,
            Nat.div_eq_of_lt (by omega : d - 1 < d), Nat.zero_add]
          exact Nat.div_pos (by omega) hd_pos
      refine ⟨b0 + ds, y, Tslab - 4, hy_ex, ⟨by dsimp only [ds]; omega, hy_mod, hy_reg, hyB0,
        hyans, ?_⟩, ?_⟩
      · rw [hyiff, hsiff]
        refine ⟨fun h => h.elim (fun ⟨a, b, c, hlt, h0⟩ => ⟨a, b, c, by omega, h0⟩)
            (fun ⟨a, b, c, _, hhi, h0⟩ => ⟨a, b, c, hhi, h0⟩),
          fun ⟨a, b, c, hlt, h0⟩ => if hlt' : b.val < b0 then Or.inl ⟨a, b, c, hlt', h0⟩
            else Or.inr ⟨a, b, c, by omega, hlt, h0⟩⟩
      · have hmul := Nat.mul_le_mul_right (Tslab + 2) hdiv_drop
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega) hinit_slab) ?_
  rintro y ⟨⟨bEnd, hbEnd_le, hy_mod, hy_reg, hyB0, hyans, hyiff⟩, hstop⟩
  have hbEnd : bEnd = I.t := by
    simp only [Cond.holds_lt, hyB0, hy_reg.rT, not_lt] at hstop
    omega
  subst hbEnd
  refine ⟨?_, hy_mod, hyans, ?_⟩
  · have hdiv_le : (I.t - 0 + d - 1) / d ≤ I.t / d + 1 :=
      (Nat.div_le_div_right (by omega : I.t - 0 + d - 1 ≤ I.t + d)).trans
        (by rw [Nat.add_div_right _ hd_pos])
    have hlog_t : Nat.log 2 (I.t + 2) ≤ I.t + 1 := Nat.le_of_lt_succ (Nat.log_lt_self 2 (by omega))
    have ha := Nat.mul_le_mul_right (Tslab + 2) hdiv_le
    have hb : I.t / d ≤ I.t := Nat.div_le_self I.t d
    linarith
  · rw [hyiff]
    exact ⟨fun ⟨a, b, c, _, h0⟩ => ⟨a, b, c, h0⟩, fun ⟨a, b, c, h0⟩ => ⟨a, b, c, b.isLt, h0⟩⟩

private theorem init_zeroTriangle_matrixMem (I : ZeroTriangleInstance) (W : ℕ)
    (hadm : I.Admissible W) :
    let M := prefixMax (fun q => (Data.init I.encode : Data 44).mem (2 + q) / 2) (3 * (I.t * I.t))
    M < 2 ^ (W - 4) ∧
    MatrixMem I 2 (2 + I.t * I.t) (2 + I.t * I.t + I.t * I.t) M
      (Data.init I.encode : Data 44).mem ∧
    ∀ q < 3 * (I.t * I.t), (Data.init I.encode : Data 44).mem (2 + q) / 2 ≤ M := by
  let rawEntries : List ℕ := encodeMatrix I.wAB ++ encodeMatrix I.wBC ++ encodeMatrix I.wAC
  have hlen_ab : (encodeMatrix I.wAB).length = I.t * I.t := length_encodeMatrix I.wAB
  have hlen_bc : (encodeMatrix I.wBC).length = I.t * I.t := length_encodeMatrix I.wBC
  have hraw_len : rawEntries.length = 3 * (I.t * I.t) := by
    simp only [rawEntries, List.length_append, hlen_ab, hlen_bc, length_encodeMatrix]
    ring
  have hinit_raw (q : ℕ) (hq : q < 3 * (I.t * I.t)) :
      (Data.init I.encode : Data 44).mem (2 + q) = rawEntries[q]'(hraw_len.symm ▸ hq) := by
    have h1 := Data.init_mem_succ (r := 44) I.encode (q + 1)
    rw [show 2 + q = q + 2 by omega, h1]
    simp only [ZeroTriangleInstance.encode, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
      List.getElem?_eq_getElem (hraw_len.symm ▸ hq), Option.getD_some, rawEntries]
  let magFn (q : ℕ) : ℕ := (Data.init I.encode : Data 44).mem (2 + q) / 2
  set M := prefixMax magFn (3 * (I.t * I.t))
  have hraw_ab (a b : Fin I.t) :
      (Data.init I.encode : Data 44).mem (2 + (a.val * I.t + b.val)) =
        Signed.encode (I.wAB a b) := by
    have hlt := fin_mul_add_lt a b
    rw [hinit_raw _ (by omega)]
    have h1 : a.val * I.t + b.val < (encodeMatrix I.wAB).length := hlen_ab ▸ hlt
    have h2 : a.val * I.t + b.val < (encodeMatrix I.wAB ++ encodeMatrix I.wBC).length := by
      rw [List.length_append, hlen_ab, hlen_bc]
      omega
    simp only [rawEntries, List.getElem_append_left h2, List.getElem_append_left h1]
    exact getElem_encodeMatrix I.wAB a b _
  have hraw_bc (b c : Fin I.t) :
      (Data.init I.encode : Data 44).mem (2 + (I.t * I.t + (b.val * I.t + c.val))) =
        Signed.encode (I.wBC b c) := by
    have hlt := fin_mul_add_lt b c
    rw [hinit_raw _ (by omega)]
    have h1 : (encodeMatrix I.wAB).length ≤ I.t * I.t + (b.val * I.t + c.val) := by
      rw [hlen_ab]
      omega
    have h2 : I.t * I.t + (b.val * I.t + c.val) <
        (encodeMatrix I.wAB ++ encodeMatrix I.wBC).length := by
      rw [List.length_append, hlen_ab, hlen_bc]
      omega
    simp only [rawEntries, List.getElem_append_left h2, List.getElem_append_right h1,
      hlen_ab, Nat.add_sub_cancel_left]
    exact getElem_encodeMatrix I.wBC b c _
  have hraw_ac (a c : Fin I.t) :
      (Data.init I.encode : Data 44).mem (2 + (2 * (I.t * I.t) + (a.val * I.t + c.val))) =
        Signed.encode (I.wAC a c) := by
    have hlt := fin_mul_add_lt a c
    rw [hinit_raw _ (by omega)]
    have h1 : (encodeMatrix I.wAB ++ encodeMatrix I.wBC).length ≤
        2 * (I.t * I.t) + (a.val * I.t + c.val) := by
      rw [List.length_append, hlen_ab, hlen_bc]
      omega
    simp only [rawEntries, List.getElem_append_right h1, List.length_append, hlen_ab, hlen_bc,
      show 2 * (I.t * I.t) + (a.val * I.t + c.val) - (I.t * I.t + I.t * I.t) =
        a.val * I.t + c.val by omega]
    exact getElem_encodeMatrix I.wAC a c _
  refine ⟨?_, ⟨hraw_ab, fun b c => by
      rw [show 2 + I.t * I.t + (b.val * I.t + c.val) =
        2 + (I.t * I.t + (b.val * I.t + c.val)) by omega]
      exact hraw_bc b c,
    fun a c => by
      rw [show 2 + I.t * I.t + I.t * I.t + (a.val * I.t + c.val) =
        2 + (2 * (I.t * I.t) + (a.val * I.t + c.val)) by omega]
      exact hraw_ac a c, fun a b => ?_⟩, fun q hq => le_prefixMax (f := magFn) hq⟩
  · have hpos : 0 < 2 ^ (W - 4) := Nat.two_pow_pos _
    have hle : M ≤ 2 ^ (W - 4) - 1 := prefixMax_le_iff.mpr fun q hq => by
      dsimp only [magFn]
      rw [hinit_raw q hq]
      have hmem : rawEntries[q]'(hraw_len.symm ▸ hq) ∈ rawEntries := List.getElem_mem _
      simp only [rawEntries, List.mem_append, mem_encodeMatrix_iff] at hmem
      rcases hmem with (⟨a, b, heq⟩ | ⟨b, c, heq⟩) | ⟨a, c, heq⟩
      · rw [← heq, Signed.encode_div_two]
        have := (hadm.2 a b).1
        omega
      · rw [← heq, Signed.encode_div_two]
        have := (hadm.2 b c).2.1
        omega
      · rw [← heq, Signed.encode_div_two]
        have := (hadm.2 a c).2.2
        omega
    omega
  · have hlt := fin_mul_add_lt a b
    have h1 := le_prefixMax (f := magFn) (k := 3 * (I.t * I.t)) (i := a.val * I.t + b.val)
      (by omega)
    have h2 := le_prefixMax (f := magFn) (k := 3 * (I.t * I.t))
      (i := I.t * I.t + (a.val * I.t + b.val)) (by omega)
    have h3 := le_prefixMax (f := magFn) (k := 3 * (I.t * I.t))
      (i := 2 * (I.t * I.t) + (a.val * I.t + b.val)) (by omega)
    dsimp only [magFn] at h1 h2 h3
    rw [hraw_ab a b, Signed.encode_div_two] at h1
    rw [hraw_bc a b, Signed.encode_div_two] at h2
    rw [hraw_ac a b, Signed.encode_div_two] at h3
    exact ⟨h1, h2, h3⟩

private theorem exec_chanDomZeroTriangleCode (I : ZeroTriangleInstance) (W : ℕ)
    (hadm : I.Admissible W) :
    ∃ y : Data 44, ExecWithin W chanDomZeroTriangleCode (.init I.encode) y
        (chanDomZeroTriangleSteps I.t) ∧
      y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ ExactTriangle.HasZeroTriangle I.wAB I.wBC I.wAC) := by
  have hW6 : 6 ≤ W := by
    have : 1 ≤ Nat.clog 2 (I.t + 2) := Nat.clog_pos Nat.one_lt_two (by omega)
    have := hadm.1
    omega
  set t := I.t
  set d := chanSlabSize t
  have hpow6 : (t + 2) ^ 6 ≤ 2 ^ W :=
    (two_pow_mul_clog_ge 6 t).trans (Nat.pow_le_pow_right (by decide) hadm.1)
  have hd_le_t2 : d ≤ t + 2 := by
    have h1 := chanSlabSize_le_clog_add_one t
    have h2 : Nat.clog 2 (2 * t) ≤ t + 1 := Nat.clog_le_of_le_pow (by
      have := Nat.lt_two_pow_self (n := t)
      rw [pow_succ]
      omega)
    omega
  have hfit_addr : Fits W (chanStackBase (2 + 3 * (t * t)) d t +
      3 * d * t + t * t + 2 * t + 12) := by
    change _ < 2 ^ W
    have h1 : chanStackBase (2 + 3 * (t * t)) d t + 3 * d * t + t * t + 2 * t + 12 =
        4 * t * t + 5 * d * t + 8 * t + 2 * d + 14 := by
      dsimp only [chanStackBase]
      ring
    rw [h1]
    have hdt : d * t ≤ (t + 2) * (t + 2) := Nat.mul_le_mul hd_le_t2 (by omega)
    have htt : t * t ≤ (t + 2) * (t + 2) := Nat.mul_le_mul (by omega) (by omega)
    have hpow4 : (t + 2) ^ 6 = (t + 2) ^ 2 * (t + 2) ^ 4 := by ring
    have hge16 : 16 ≤ (t + 2) ^ 4 := Nat.pow_le_pow_left (by omega : 2 ≤ t + 2) 4
    have hsq : (t + 2) ^ 2 = (t + 2) * (t + 2) := sq _
    nlinarith
  have hfit_flat : Fits W (2 + 3 * (t * t) + 2 * d + 6 * t + d * (2 * t) + 3 * d * t +
      t * t + 2 * t + 12) := hfit_addr
  have hinit_len : (Data.init I.encode : Data 44).mem 1 = t := by
    simp [ZeroTriangleInstance.encode, t]
  obtain ⟨hM_lt, hmat_init, hmag_le⟩ := init_zeroTriangle_matrixMem I W hadm
  set M := prefixMax (fun q => (Data.init I.encode : Data 44).mem (2 + q) / 2) (3 * (t * t))
  have hfit_val : Fits W (8 * M + 4) :=
    fits_of_mul_add_le_pow (k := 4) (by omega) (by decide) hM_lt (by decide)
  have h3tt : t * t + t * t + t * t = 3 * (t * t) := by ring
  have hwk_eq : 2 + t * t + t * t + t * t = 2 + 3 * (t * t) := by omega
  refine WP.exists_execWithin ?_
  unfold chanDomZeroTriangleCode
  wram_exec (disch := first | assumption | fits | omega) [hinit_len, h3tt]
  refine WP.of_spec (exec_scanMaxMagCode (b := 2) (N := 3 * (t * t)) (by decide) _
    (by wram_simp) (by wram_simp) (hfit_flat.of_le (by omega)) (fun q hq => by
      wram_simp [Data.set_mem]
      exact hfit_val.of_le (by have := hmag_le q hq; omega))) ?_
  rintro u ⟨huM, hum, hup⟩
  wram_exec
  have hu_reg (r : Fin 44) (hr : r.val < 6) (hneM : r ≠ zM) :
      (u.set zAns 0).regs r =
        ((((((((((((Data.init I.encode : Data 44).set zS0 1).set zT t).set zS1 (t * t)).set
          zBaseAB 2).set zBaseBC (2 + t * t)).set zBaseAC (2 + t * t + t * t)).set
          zWork (2 + t * t + t * t + t * t)).set zS2 (t * t + t * t)).set
          zS2 (3 * (t * t))).set zOne 1).set zTwo 2).regs r := by
    have hne : r ≠ zAns ∧ r ≠ zS3 ∧ r ≠ zS4 ∧ r ≠ zTwo ∧ r ≠ zOne := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      all_goals
        intro e
        have := congrArg Fin.val e
        dsimp only [zAns, zS3, zS4, zTwo, zOne] at this
        omega
    rw [Data.set_regs, Function.update_of_ne hne.1,
      hup r hne.2.1 hneM hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2]
  refine WP.of_spec (exec_chanDomZeroTriangleSub (I := I) (bAB := 2) (bBC := 2 + t * t)
    (bAC := 2 + t * t + t * t) (M := M) (work := 2 + 3 * (t * t)) (u.set zAns 0)
    (by rw [Data.set_mem, hum]; exact hmat_init)
    ((hu_reg zT (by decide) (by decide)).trans (by wram_simp; rfl))
    ((hu_reg zBaseAB (by decide) (by decide)).trans (by wram_simp))
    ((hu_reg zBaseBC (by decide) (by decide)).trans (by wram_simp))
    ((hu_reg zBaseAC (by decide) (by decide)).trans (by wram_simp))
    (by rw [Data.set_regs, Function.update_of_ne (by decide)]; exact huM)
    ((hu_reg zWork (by decide) (by decide)).trans (by wram_simp [hwk_eq]))
    (by simp) (by dsimp only [t]; omega) hfit_val hfit_addr) ?_
  rintro y ⟨_, hy_ans, hy_iff⟩
  refine ⟨?_, hy_ans, hy_iff⟩
  dsimp only [chanDomZeroTriangleSteps, t, d]
  have h12t : 12 * I.t ≤ 2 * (I.t * I.t) + 18 := by
    have hsq : 0 ≤ ((I.t : ℤ) - 3) * ((I.t : ℤ) - 3) := mul_self_nonneg _
    zify
    linarith
  have h50 : 50 * I.t * I.t = 50 * (I.t * I.t) := by ring
  omega

/-- **Headline Theorem (Unrestricted-Weight Zero-Weight Triangle `DecidesInTime`):**
The deterministic, width-oblivious standard Word-RAM program `chanDomZeroTriangleProgram` decides
unrestricted `W`-bit signed Zero-Weight Triangle on every admissible instance (`|z| < 2^(W-4)`,
`W ≥ max 6 (6 * Nat.clog 2 (t + 2))`) within `chanDomZeroTriangleSteps I.t + 1` instructions. -/
theorem chanDomZeroTriangleProgram_decidesInTime :
    chanDomZeroTriangleProgram.DecidesInTime (fun _ (I : ZeroTriangleInstance) => I.encode)
      {I | ExactTriangle.HasZeroTriangle I.wAB I.wBC I.wAC}
      (fun I _ => chanDomZeroTriangleSteps I.t + 1) ZeroTriangleInstance.Admissible := by
  intro I W hadm _; obtain ⟨y, ⟨n, hn, he⟩, hans, hiff⟩ := exec_chanDomZeroTriangleCode I W hadm
  exact ⟨y.regs zAns, n + 1, he.executes zAns, by dsimp only; omega, by omega, hiff⟩

private theorem execWithin_singleton_output {B : Basis} {r W steps : ℕ}
    {c : Code B r} {r0 r1 rOne rAns : Fin r} {input : List ℕ} {P : Prop} [Decidable P]
    (he : ∃ y : Data r, ExecWithin W c (.init input) y steps ∧
      y.regs rAns ≤ 1 ∧ (y.regs rAns = 1 ↔ P))
    (hne01 : r0 ≠ r1) (hne0o : r0 ≠ rOne) (hne0a : r0 ≠ rAns)
    (hne1a : r1 ≠ rAns) (hneoa : rOne ≠ rAns) (hfit1 : Fits W 1) :
    ∃ z : Data r, ExecWithin W (ram[ ⟪c⟫; r0 ← #0; rOne ← #1; *r0 ← rOne; r1 ← #1; *r1 ← rAns ])
        (.init input) z (steps + 5) ∧
      outputList z.mem (z.regs r0) = [if P then 1 else 0] ∧
      Fits W (z.regs r0 + [if P then 1 else 0].length) := by
  obtain ⟨y, hy_ex, hy_ans, hy_iff⟩ := he
  let z := ((((y.set r0 0).set rOne 1).write 0 1).set r1 1).write 1 (y.regs rAns)
  have htail : ExecWithin W (ram[ r0 ← #0; rOne ← #1; *r0 ← rOne; r1 ← #1; *r1 ← rAns ] :
      Code B r) y z 5 := by
    wram_exec [hfit1, hne01, hne0o, hne0a, hne1a, hneoa]
  have hz0 : z.regs r0 = 0 := by
    simp only [z, Data.write_regs, Data.set_regs, Function.update_of_ne hne01,
      Function.update_of_ne hne0o, Function.update_self]
  have hbit : y.regs rAns = if P then 1 else 0 := by
    split_ifs with h
    · exact hy_iff.mpr h
    · have hne : y.regs rAns ≠ 1 := fun h1 => h (hy_iff.mp h1)
      omega
  refine ⟨z, (hy_ex.seq htail).mono (by omega), ?_, by rw [hz0]; simpa using hfit1⟩
  rw [outputList_eq_iff, hz0]
  refine ⟨by simp [z, Data.write_mem, Data.set_mem], fun i => ?_⟩
  have hi0 : i.val = 0 := by
    have h := i.isLt
    simp only [List.length_singleton] at h
    omega
  dsimp only [Block.read]
  rw [hi0, Nat.add_zero]
  simp [z, Data.write_mem, Data.set_mem, hbit]

/-- **Headline Theorem (Unrestricted-Weight Zero-Weight Triangle `ComputesListInTime` /
`ExecutesList`):** `chanDomZeroTriangleListProgram` halts with a length-1 list `[0]` or `[1]`
deciding `HasZeroTriangle` on every admissible unrestricted-weight instance. -/
theorem chanDomZeroTriangleListProgram_computesListInTime :
    chanDomZeroTriangleListProgram.ComputesListInTime
      (fun _ (I : ZeroTriangleInstance) => I.encode)
      (fun I _ => chanDomZeroTriangleSteps I.t + 6) ZeroTriangleInstance.Admissible
      (fun I => by classical
        exact [if ExactTriangle.HasZeroTriangle I.wAB I.wBC I.wAC then 1 else 0]) := by
  apply Code.computesListInTime_program
  intro I W hadm _
  have hfit1 : Fits W 1 := by
    have h1 : 1 ≤ Nat.clog 2 (I.t + 2) := Nat.clog_pos Nat.one_lt_two (by omega)
    have h6 : 6 ≤ W := by
      have := hadm.1
      omega
    have : 2 ^ 6 ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) h6
    unfold Fits
    omega
  classical
  refine execWithin_singleton_output (exec_chanDomZeroTriangleCode I W hadm)
    ?_ ?_ ?_ ?_ ?_ hfit1 <;> decide

/-- **Asymptotic Subcubic Upper Bound (`O(t^3 (log log t)^2 / log t)`):**
Every `t ≥ 16` satisfies `chanDomZeroTriangleSteps t ≤ C * t^3 * (log (log (t + 4) +
  2))^2 / log (t + 4)`. -/
theorem chanDomZeroTriangleSteps_le_div_log :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 16 ≤ t →
      (chanDomZeroTriangleSteps t : ℝ) ≤
        C * (t : ℝ) ^ 3 * (Real.log (Real.log ((t : ℝ) + 4) + 2)) ^ 2 / Real.log ((t : ℝ) + 4) := by
  obtain ⟨C₁, hC₁, hratio⟩ := chanSlabSize_asymptotics
  refine ⟨10000 * C₁, by positivity, fun t ht => ?_⟩
  set d := chanSlabSize t
  have hd_pos : 1 ≤ d := chanSlabSize_pos t
  have hceil_pos : 1 ≤ (t + d - 1) / d := Nat.div_pos (by omega) hd_pos
  have hdiv_le : t / d + 1 ≤ 2 * ((t + d - 1) / d) := by
    have h1 : t / d ≤ (t + d - 1) / d := Nat.div_le_div_right (by omega)
    omega
  have hnat : chanDomZeroTriangleSteps t ≤
      5000 * (t * t) * (((t + d - 1) / d) * (Nat.log 2 d + 2)) := by
    unfold chanDomZeroTriangleSteps
    have h16 : 16 * t ≤ t * t := Nat.mul_le_mul_right t ht
    have h1 : 600 * t + 600 ≤ 400 * (t * t) :=
      (by omega : 600 * t + 600 ≤ 400 * (16 * t)).trans (Nat.mul_le_mul_left 400 h16)
    have hinner : t * t * (40 * (Nat.log 2 d + 1) + 1600) + 600 * t + 600 ≤
        2000 * (t * t) * (Nat.log 2 d + 2) := by
      have h2 : t * t * (40 * (Nat.log 2 d + 1) + 1600) + 400 * (t * t) =
          t * t * (40 * Nat.log 2 d + 2040) := by ring
      have h4 := Nat.mul_le_mul_left (t * t)
        (by omega : 40 * Nat.log 2 d + 2040 ≤ 2000 * (Nat.log 2 d + 2))
      linarith
    have hprod : (t / d + 1) * (t * t * (40 * (Nat.log 2 d + 1) + 1600) + 600 * t + 600) ≤
        4000 * (t * t) * (((t + d - 1) / d) * (Nat.log 2 d + 2)) := by
      calc (t / d + 1) * (t * t * (40 * (Nat.log 2 d + 1) + 1600) + 600 * t + 600)
          ≤ (2 * ((t + d - 1) / d)) * (2000 * (t * t) * (Nat.log 2 d + 2)) :=
            Nat.mul_le_mul hdiv_le hinner
        _ = 4000 * (t * t) * (((t + d - 1) / d) * (Nat.log 2 d + 2)) := by ring
    have htail : 50 * t * t + 300 ≤ 1000 * (t * t) * (((t + d - 1) / d) * (Nat.log 2 d + 2)) := by
      have h2' : 50 * t * t + 300 ≤ 1000 * (t * t) := by
        have hb : 950 * (16 * t) ≤ 950 * (t * t) := Nat.mul_le_mul_left 950 h16
        linarith
      exact h2'.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hceil_pos (by omega)))
    dsimp only [d] at hprod htail ⊢
    linarith
  have hreal : (chanDomZeroTriangleSteps t : ℝ) ≤
      5000 * (t : ℝ) ^ 2 * ((((t + d - 1) / d : ℕ) : ℝ) * ((Nat.log 2 d + 2 : ℕ) : ℝ)) := by
    have hsq : (t : ℝ) * (t : ℝ) = (t : ℝ) ^ 2 := (sq _).symm
    have h1 : (chanDomZeroTriangleSteps t : ℝ) ≤
        ((5000 * (t * t) * (((t + d - 1) / d) * (Nat.log 2 d + 2)) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_ofNat, hsq] using h1
  have hlog_pos : (0 : ℝ) < Real.log ((t : ℝ) + 4) := Real.log_pos (by cast_linarith)
  calc (chanDomZeroTriangleSteps t : ℝ)
      ≤ 5000 * (t : ℝ) ^ 2 *
          (C₁ * ((t : ℝ) * (Real.log (Real.log ((t : ℝ) + 4) + 2)) ^ 2 / Real.log ((t : ℝ) + 4))) :=
        hreal.trans (mul_le_mul_of_nonneg_left (hratio t ht) (by positivity))
    _ = 5000 * C₁ * (t : ℝ) ^ 3 * (Real.log (Real.log ((t : ℝ) + 4) + 2)) ^ 2 /
          Real.log ((t : ℝ) + 4) := by ring
    _ ≤ 10000 * C₁ * (t : ℝ) ^ 3 * (Real.log (Real.log ((t : ℝ) + 4) + 2)) ^ 2 /
          Real.log ((t : ℝ) + 4) := by
        gcongr
        linarith


private theorem tendsto_div_pow_zero_of_le_div_log {f : ℕ → ℕ} {k n₀ : ℕ} (hn₀ : 16 ≤ n₀)
    (hbound : ∃ C : ℝ, 0 < C ∧ ∀ n ≥ n₀,
      (f n : ℝ) ≤ C * (n : ℝ) ^ k * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 /
        Real.log ((n : ℝ) + 4)) :
    Filter.Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ) ^ k) Filter.atTop (nhds 0) := by
  obtain ⟨C, _, hbound⟩ := hbound
  have hupper : Filter.Tendsto (fun n : ℕ =>
      C * ((Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 / Real.log ((n : ℝ) + 4)))
      Filter.atTop (nhds 0) := by
    have hlog_atTop : Filter.Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 4))
        Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp (Filter.tendsto_atTop_add_const_right _ 4
        tendsto_natCast_atTop_atTop)
    have hbase : Filter.Tendsto (fun x : ℝ => (Real.log (x + 2)) ^ 2 / x)
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun y : ℝ => Real.log y / y ^ (1 / 2 : ℝ)) Filter.atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      have h2 : Filter.Tendsto (fun y : ℝ => (Real.log y / y ^ (1 / 2 : ℝ)) ^ 2)
          Filter.atTop (nhds 0) := by simpa using h1.pow 2
      have h3 : Filter.Tendsto (fun x : ℝ => (Real.log (x + 2) / (x + 2) ^ (1 / 2 : ℝ)) ^ 2)
          Filter.atTop (nhds 0) :=
        h2.comp (Filter.tendsto_atTop_add_const_right _ 2 Filter.tendsto_id)
      have h4 : Filter.Tendsto (fun x : ℝ => (x + 2) / x) Filter.atTop (nhds 1) := by
        have : Filter.Tendsto (fun x : ℝ => (1 : ℝ) + 2 / x) Filter.atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
        rw [add_zero] at this; refine this.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx; field_simp
      have hprod := h3.mul h4; rw [zero_mul] at hprod; refine hprod.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast ((x + 2) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by linarith)]
      norm_num; field_simp
    simpa [mul_zero] using (hbase.comp hlog_atTop).const_mul C
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hupper
  filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
  have hnk : (0 : ℝ) < (n : ℝ) ^ k := by
    have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hn₀.trans hn)
    positivity
  rw [div_le_iff₀ hnk]; have h1 := hbound n hn
  have heq : C * ((Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 / Real.log ((n : ℝ) + 4)) *
      (n : ℝ) ^ k =
      C * (n : ℝ) ^ k * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 / Real.log ((n : ℝ) + 4) := by
    ring
  linarith

private theorem steps_add_one_le_ceil_mul {f : ℕ → ℕ} {C : ℝ} {n k : ℕ}
    (hC : 0 < C) (hn : 16 ≤ n) (hk : 2 ≤ k)
    (h1 : (f n : ℝ) ≤ C * (n : ℝ) ^ k * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 /
      Real.log ((n : ℝ) + 4)) :
    f n + 1 ≤ ⌈C + 1⌉₊ *
      ⌈(n : ℝ) ^ k * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 / Real.log ((n : ℝ) + 4)⌉₊ := by
  apply (Nat.cast_le (α := ℝ)).mp; push_cast
  have hnr : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hlog_pos, _, hll_ge, _⟩ := log_add_four_bounds hn
  have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ k * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 /
      Real.log ((n : ℝ) + 4) := by
    rw [le_div_iff₀ hlog_pos, one_mul]
    have hlog_le : Real.log ((n : ℝ) + 4) ≤ ((n : ℝ) + 4) - 1 :=
      Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (n : ℝ) + 4)
    have hll_sq : (1 : ℝ) ≤ (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 := by nlinarith
    have hpow : (n : ℝ) + 4 ≤ (n : ℝ) ^ k :=
      (by nlinarith : (n : ℝ) + 4 ≤ (n : ℝ) ^ 2).trans
        (pow_le_pow_right₀ (by linarith) hk)
    have hmul : (n : ℝ) ^ k * 1 ≤ (n : ℝ) ^ k * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 :=
      mul_le_mul_of_nonneg_left hll_sq (by positivity)
    linarith
  calc (f n : ℝ) + 1
      ≤ (C + 1) * ((n : ℝ) ^ k * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 /
          Real.log ((n : ℝ) + 4)) := by
        have : C * (n : ℝ) ^ k * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 /
            Real.log ((n : ℝ) + 4) = C * ((n : ℝ) ^ k *
            (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 / Real.log ((n : ℝ) + 4)) := by ring
        linarith
    _ ≤ (⌈C + 1⌉₊ : ℝ) * (⌈(n : ℝ) ^ k * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 /
          Real.log ((n : ℝ) + 4)⌉₊ : ℝ) :=
        mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by linarith) (by positivity)
/-- **Subcubic Limit (`o(t^3)`):**
`chanDomZeroTriangleSteps t / t^3 → 0` as `t → ∞`. -/
theorem tendsto_chanDomZeroTriangleSteps_div_cube_zero :
    Filter.Tendsto (fun t : ℕ => (chanDomZeroTriangleSteps t : ℝ) / (t : ℝ) ^ 3)
      Filter.atTop (nhds 0) := by
  exact tendsto_div_pow_zero_of_le_div_log le_rfl chanDomZeroTriangleSteps_le_div_log

/-- **Headline Theorem (Uniform Subcubic `UniformDecidableInO` for Unrestricted Zero-Weight
  Triangle):**
Unrestricted `W`-bit signed Zero-Weight Triangle is uniformly decidable on `Basis.standard` in
`O(t^3 (log log t)^2 / log t)` instructions. -/
theorem uniformDecidableInO_chanDomZeroTriangle :
    UniformDecidableInO .standard
      {I : ZeroTriangleInstance | ExactTriangle.HasZeroTriangle I.wAB I.wBC I.wAC}
      (fun _ I => I.encode) ZeroTriangleInstance.t
      (fun t _ => ⌈(t : ℝ) ^ 3 * (Real.log (Real.log ((t : ℝ) + 4) + 2)) ^ 2 /
        Real.log ((t : ℝ) + 4)⌉₊)
      ZeroTriangleInstance.Admissible := by
  obtain ⟨C, hC, hbound⟩ := chanDomZeroTriangleSteps_le_div_log
  refine ⟨fun I _ => chanDomZeroTriangleSteps I.t + 1,
    ⟨44, chanDomZeroTriangleProgram, chanDomZeroTriangleProgram_decidesInTime,
      inputAdmissible_zeroTriangle⟩,
    ⌈C + 1⌉₊, 16, Nat.ceil_pos.mpr (by linarith), fun I _ ht _ => ?_⟩
  exact steps_add_one_le_ceil_mul hC ht (by decide) (hbound I.t ht)

/-! ## Part 5: Unrestricted-Universe Convolution-3SUM on the Word RAM -/

/-! Register file (`Fin 52`) for the unrestricted-weight Convolution-3SUM engine. Registers `0..43`
embed `chanDomZeroTriangleSub`, and registers `44..51` hold outer reduction state. -/
namespace Conv3Reg
private abbrev chanMap (i : Fin 44) : Fin 52 := ⟨i.val, by omega⟩
private abbrev sqrtMap (i : Fin 6) : Fin 52 := ⟨i.val + 26, by omega⟩
private abbrev cN : Fin 52 := 44
private abbrev cT : Fin 52 := 45
private abbrev cTwoT : Fin 52 := 46
private abbrev cS : Fin 52 := 47
private abbrev cFillEnc : Fin 52 := 48
private abbrev cM2 : Fin 52 := 49
private abbrev cAns : Fin 52 := 50
private abbrev cOne : Fin 52 := 51
private abbrev cZAns : Fin 52 := chanMap zAns
private abbrev cR0 : Fin 52 := 26
private abbrev cR1 : Fin 52 := 27
private abbrev cR2 : Fin 52 := 28
private abbrev cR3 : Fin 52 := 29
private abbrev cR4 : Fin 52 := 30
private abbrev cR5 : Fin 52 := 31
private abbrev cR6 : Fin 52 := 32
private abbrev cR7 : Fin 52 := 33
private abbrev cR8 : Fin 52 := 34
private abbrev cR9 : Fin 52 := 35
private abbrev cR10 : Fin 52 := 36

end Conv3Reg

open Conv3Reg
private theorem chanMap_injective : Function.Injective chanMap := fun _ _ h =>
  Fin.ext (by simp only [chanMap, Fin.mk.injEq] at h; exact h)
private theorem sqrtMap_injective : Function.Injective sqrtMap := fun _ _ h =>
  Fin.ext (by simp only [sqrtMap, Fin.mk.injEq] at h; omega)
private theorem ne_of_ge_44_lt {r s : Fin 52} (hr : 44 ≤ r.val) (hs : s.val < 44) : r ≠ s :=
  fun e => by
    have := congrArg Fin.val e
    omega
private theorem signed_encode_neg (z : ℤ) :
    Signed.encode (-z) = if Signed.encode z = 0 then 0 else
      if Signed.encode z % 2 = 0 then Signed.encode z + 1 else Signed.encode z - 1 := by
  unfold Signed.encode
  by_cases hz0 : z = 0
  · subst hz0; simp
  · by_cases hneg : z < 0
    · have hpos : ¬(-z < 0) := by omega
      have hna : (-z).natAbs = z.natAbs := Int.natAbs_neg z
      have hnz : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
      have hne0 : 2 * z.natAbs + 1 ≠ 0 := by omega
      have hmod : (2 * z.natAbs + 1) % 2 ≠ 0 := by omega
      simp only [hneg, hpos, hna, ↓reduceIte, hne0, hmod]; omega
    · have hpos : -z < 0 := by omega
      have hna : (-z).natAbs = z.natAbs := Int.natAbs_neg z
      have hnz : 0 < z.natAbs := Int.natAbs_pos.mpr hz0; have hne0 : 2 * z.natAbs ≠ 0 := by omega
      have hmod : 2 * z.natAbs % 2 = 0 := by omega
      simp only [hneg, hpos, hna, Nat.add_zero, ↓reduceIte, hne0, hmod]
private def convFill2DLoop (cell : Code .standard 52) : Code .standard 52 := ram[
  cR0 ← #0;
  while cR0 < cT do [
    cR1 ← #0;
    while cR1 < cT do [
      ⟪cell⟫;
      cR1 ← cR1 + cOne ];
    cR0 ← cR0 + cOne ] ]
private def convABCellCode : Code .standard 52 := ram[
  cR2 ← cR0 * cT; cR2 ← cR2 + cR1;
  if cR2 < cN then [ cR3 ← cR2 + cOne; cR4 ← *cR3 ] else [ cR4 ← cFillEnc ];
  cR5 ← cR9 + cR2; *cR5 ← cR4 ]
private def convBCCellCode : Code .standard 52 := ram[
  cR2 ← cR1 * cT; cR2 ← cR2 + cS;
  if cR2 < cR0 then [ cR4 ← cFillEnc ] else [
    cR3 ← cR2 - cR0;
    if cR3 < cN then [ cR3 ← cR3 + cOne; cR4 ← *cR3 ] else [ cR4 ← cFillEnc ] ];
  cR5 ← cR0 * cT; cR5 ← cR5 + cR1; cR5 ← cR9 + cR5; *cR5 ← cR4 ]
private def convACCellCode : Code .standard 52 := ram[
  cR2 ← cR0 + cR1; cR2 ← cR2 * cT; cR2 ← cR2 + cS;
  if cR2 < cN then [
    cR3 ← cR2 + cOne; cR4 ← *cR3;
    if cR4 = cR8 then [ cR4 ← cR4 ] else [
      cR7 ← cR4 % cR10;
      if cR7 = cR8 then [ cR4 ← cR4 + cOne ] else [ cR4 ← cR4 - cOne ] ] ]
  else [ cR4 ← cFillEnc ];
  cR5 ← cR0 * cT; cR5 ← cR5 + cR1; cR5 ← cR9 + cR5; *cR5 ← cR4 ]
private def convBuildABCode : Code .standard 52 := ram[
  cR9 ← cN + cOne; cR9 ← cR9 + cOne;
  ⟪convFill2DLoop convABCellCode⟫ ]
private def convBuildBCACCode : Code .standard 52 := ram[
  cR8 ← #0; cR10 ← #2;
  cR6 ← cT * cT;
  cR9 ← cN + cOne; cR9 ← cR9 + cOne; cR9 ← cR9 + cR6;
  ⟪convFill2DLoop convBCCellCode⟫;
  cR9 ← cR9 + cR6;
  ⟪convFill2DLoop convACCellCode⟫ ]
private def conv3SumIterCode : Code .standard 52 := ram[
  ⟪convBuildBCACCode⟫;
  cR0 ← cT * cT;
  cR1 ← cN + cOne; cR1 ← cR1 + cOne;
  ⟪.op (.copy (chanMap zT) cT)⟫;
  ⟪.op (.copy (chanMap zBaseAB) cR1)⟫;
  cR1 ← cR1 + cR0;
  ⟪.op (.copy (chanMap zBaseBC) cR1)⟫;
  cR1 ← cR1 + cR0;
  ⟪.op (.copy (chanMap zBaseAC) cR1)⟫;
  cR1 ← cR1 + cR0;
  ⟪.op (.copy (chanMap zWork) cR1)⟫;
  ⟪.op (.copy (chanMap zM) cM2)⟫;
  ⟪.op (.const (chanMap zAns) 0)⟫;
  ⟪chanDomZeroTriangleSub.rename chanMap⟫;
  cR0 ← #1;
  if cR0 = cZAns then [ cAns ← cOne ] else [ cR0 ← cR0 ];
  cS ← cS + cOne ]

private def conv3SumInitCode : Code .standard 52 := ram[
  cR0 ← #0; cN ← *cR0; cOne ← #1; cAns ← #0;
  cR1 ← #1; cR2 ← #2;
  ⟪scanMaxMagCode cR1 cN cR3 cR4 cR5 cR2 cR6⟫;
  cM2 ← cR4 + cR4; cM2 ← cM2 + cOne;
  cFillEnc ← cM2 + cM2;
  cR0 ← cN;
  ⟪NatSqrt.program.rename sqrtMap⟫;
  cT ← cR1 + cOne;
  cTwoT ← cT + cT;
  ⟪convBuildABCode⟫ ]

/-- Deterministic, width-oblivious standard Word-RAM algorithm for unrestricted-universe
Convolution-3SUM in `O(n^2 (log log n)^2 / log n)` instructions via `[Chan2008]`. -/
def unrestrictedConv3SumCode : Code .standard 52 := ram[
  ⟪conv3SumInitCode⟫;
  cS ← #0;
  while cS < cTwoT do [ ⟪conv3SumIterCode⟫ ] ]

/-- Exact non-asymptotic step bound for `unrestrictedConv3SumCode` on an array of length `N`. -/
@[expose] def unrestrictedConv3SumSteps (N : ℕ) : ℕ :=
  let t := Nat.sqrt N + 1
  2 * t * (chanDomZeroTriangleSteps t + 64 * t * t + 40 * t + 60) +
    20 * t * t + 20 * N + 20 * t + 100

/-- Compiled flat `Program .standard 52` for unrestricted Convolution-3SUM. -/
def unrestrictedConv3SumProgram : Program .standard 52 :=
  unrestrictedConv3SumCode.program cAns

/-- List-output wrapper writing `[ans]` at address `0` and halting with address `0`. -/
def unrestrictedConv3SumListCode : Code .standard 52 := ram[
  ⟪unrestrictedConv3SumCode⟫;
  cR0 ← #0; cOne ← #1; *cR0 ← cOne;
  cR1 ← #1; *cR1 ← cAns ]

/-- Compiled list-output `Program .standard 52` for `ExecutesList`. -/
def unrestrictedConv3SumListProgram : Program .standard 52 :=
  unrestrictedConv3SumListCode.program cR0

/-- `unrestrictedConv3SumCode` never reads the physical word width `W`. -/
theorem not_readsWidth_unrestrictedConv3SumCode : ¬unrestrictedConv3SumCode.ReadsWidth := by decide

/-- `unrestrictedConv3SumCode` is completely deterministic (randomness-free). -/
theorem isRandFree_unrestrictedConv3SumCode : unrestrictedConv3SumCode.IsRandFree := by decide

/-- `unrestrictedConv3SumListCode` never reads the physical word width `W`. -/
theorem not_readsWidth_unrestrictedConv3SumListCode :
    ¬unrestrictedConv3SumListCode.ReadsWidth := by decide

/-- `unrestrictedConv3SumListCode` is completely deterministic (randomness-free). -/
theorem isRandFree_unrestrictedConv3SumListCode :
    unrestrictedConv3SumListCode.IsRandFree := by decide
private theorem exec_convFill2DLoop {w t dstBase Tcell : ℕ} {F : Finset ℕ}
    {cell : Code .standard 52} {RegInv : Data 52 → Prop} {valFn : Fin t → Fin t → ℕ} (x : Data 52)
    (hT : ∀ s, RegInv s → s.regs cT = t) (h1 : ∀ s, RegInv s → s.regs cOne = 1)
    (hset0 : ∀ s v, RegInv s → RegInv (s.set cR0 v))
    (hset1 : ∀ s v, RegInv s → RegInv (s.set cR1 v))
    (hown : ∀ a b : Fin t, dstBase + (a.val * t + b.val) ∈ F)
    (hcell : ∀ (u : Data 52) (a b : Fin t), RegInv u → u.regs cR0 = a.val → u.regs cR1 = b.val →
      Modifies F x.mem u.mem →
      ∃ v, ExecWithin w cell u v Tcell ∧ RegInv v ∧ v.regs cR0 = a.val ∧ v.regs cR1 = b.val ∧
        v.mem = Function.update u.mem (dstBase + (a.val * t + b.val)) (valFn a b))
    (hinv0 : RegInv x) (hfit : Fits w (t + 1)) :
    ∃ y, ExecWithin w (convFill2DLoop cell) x y ((Tcell + 3) * t * t + 6 * t + 3) ∧
      RegInv y ∧ Modifies F x.mem y.mem ∧
      (∀ a b : Fin t, y.mem (dstBase + (a.val * t + b.val)) = valFn a b) ∧
      (∀ addr, (∀ a b : Fin t, addr ≠ dstBase + (a.val * t + b.val)) →
        y.mem addr = x.mem addr) := by
  let OutEq (m : ℕ → ℕ) : Prop :=
    ∀ addr, (∀ a b : Fin t, addr ≠ dstBase + (a.val * t + b.val)) → m addr = x.mem addr
  let Po (ii : ℕ) (s : Data 52) : Prop :=
    RegInv s ∧ Modifies F x.mem s.mem ∧ OutEq s.mem ∧
    ∀ a : Fin t, a.val < ii → ∀ b : Fin t, s.mem (dstBase + (a.val * t + b.val)) = valFn a b
  have hrun : ∃ y, ExecWithin w (convFill2DLoop cell) x y ((Tcell + 3) * t * t + 6 * t + 3) ∧
      Po t y := by
    refine WP.exists_execWithin ?_
    unfold convFill2DLoop
    wram_exec
    refine WP.of_spec (ExecWithin.loop_count (index := cR0) (limit := cT) (N := t)
      (T := t * (Tcell + 3) + 4) Po (fun _ hs => hT _ hs.1) (by
        intro s ⟨hsReg, hsMod, hsOut, hsPre⟩ hlt
        set ii := s.regs cR0
        let a : Fin t := ⟨ii, hlt⟩
        let Pi (jj : ℕ) (u : Data 52) : Prop :=
          RegInv u ∧ u.regs cR0 = ii ∧ Modifies F x.mem u.mem ∧ OutEq u.mem ∧
          (∀ a' : Fin t, a'.val < ii → ∀ b : Fin t,
            u.mem (dstBase + (a'.val * t + b.val)) = valFn a' b) ∧
          (∀ b : Fin t, b.val < jj → u.mem (dstBase + (ii * t + b.val)) = valFn a b)
        refine WP.exists_execWithin ?_
        wram_exec
        refine WP.of_spec (ExecWithin.loop_count (index := cR1) (limit := cT) (N := t)
          (T := Tcell + 1) Pi (fun _ hu => hT _ hu.1) (by
            intro u ⟨huReg, hu0, huMod, huOut, huA, huB⟩ hltj
            set jj := u.regs cR1
            let b : Fin t := ⟨jj, hltj⟩
            refine WP.exists_execWithin ?_
            refine WP.seq (WP.of_spec (hcell u a b huReg hu0 rfl huMod) ?_)
            rintro v ⟨hvReg, hv0, hv1, hvm⟩
            wram_exec (disch := first | assumption | fits | omega) [hv1, b, h1 v hvReg]
            refine ⟨⟨hset1 v (jj + 1) hvReg, by wram_simp [hv0, a], ?_, ?_, ?_, ?_⟩,
              by wram_simp [b]⟩
            · intro addr haddr
              rw [Data.set_mem, hvm,
                Function.update_of_ne (fun h => haddr (by rw [h]; exact hown a b))]
              exact huMod addr haddr
            · intro addr haddr
              rw [Data.set_mem, hvm, Function.update_of_ne (haddr a b)]
              exact huOut addr haddr
            · intro a' ha' b'
              have hne : a'.val * t + b'.val ≠ ii * t + jj := by
                have := b'.isLt
                have := Nat.mul_le_mul_right t (show a'.val + 1 ≤ ii by omega)
                rw [Nat.add_mul, Nat.one_mul] at this
                omega
              rw [Data.set_mem, hvm, Function.update_of_ne (by dsimp only [a, b]; omega)]
              exact huA a' ha' b'
            · intro b' hb'
              rw [Data.set_mem, hvm]
              by_cases hbe : b'.val = jj
              · rw [hbe, show a.val = ii from rfl, show b.val = jj from rfl, Function.update_self,
                  show b' = b from Fin.ext hbe]
              · rw [Function.update_of_ne (by dsimp only [a, b]; omega)]
                exact huB b' (by omega))
          (by wram_simp; exact Nat.zero_le t)
          ⟨hset1 s 0 hsReg, by wram_simp [ii], hsMod, hsOut, hsPre,
           fun _ hb => by wram_simp at hb⟩) ?_
        rintro u₂ ⟨⟨hu2Reg, hu20, hu2Mod, hu2Out, hu2A, hu2B⟩, _⟩
        wram_exec (disch := first | assumption | fits | omega) [hu20, h1 u₂ hu2Reg]
        refine ⟨by wram_simp; rw [show Tcell + 1 + 2 = Tcell + 3 by omega]; omega,
          ⟨hset0 u₂ (ii + 1) hu2Reg, hu2Mod, hu2Out, fun a' ha' b' => ?_⟩, by wram_simp [a]⟩
        by_cases hae : a'.val = ii
        · exact (show a' = a from Fin.ext hae) ▸ hu2B b' b'.isLt
        · exact hu2A a' (by omega) b')
      (by wram_simp; exact Nat.zero_le t)
      ⟨hset0 x 0 hinv0, Modifies.refl _ _, fun _ _ => rfl, fun _ ha => by wram_simp at ha⟩) ?_
    rintro y ⟨hPy, _⟩
    refine ⟨?_, hPy⟩
    wram_simp
    have : t * (t * (Tcell + 3) + 4 + 2) = (Tcell + 3) * t * t + 6 * t := by ring
    omega
  obtain ⟨y, he, hyReg, hyMod, hyOut, hyPre⟩ := hrun
  exact ⟨y, he, hyReg, hyMod, fun a b => hyPre a a.isLt b, hyOut⟩

private theorem exec_convBuildABCode {w N t M : ℕ} {input : List ℤ} (x : Data 52)
    (_ : input.length = N) (hinp : ∀ q < N, x.mem (1 + q) = Signed.encode (input.getD q 0))
    (hrN : x.regs cN = N) (hrT : x.regs cT = t)
    (hrFill : x.regs cFillEnc = Signed.encode (2 * (M : ℤ) + 1)) (hr1 : x.regs cOne = 1)
    (hfit : Fits w (N + 2 + t * t + 4)) :
    let arr := fun q => input.getD q 0
    ∃ y, ExecWithin w convBuildABCode x y (12 * t * t + 8 * t + 8) ∧
      Modifies (Block.mk (N + 2) (t * t)).footprint x.mem y.mem ∧
      (∀ a b : Fin t, y.mem (N + 2 + (a.val * t + b.val)) =
        Signed.encode (Cslib.Algorithms.ThreeSum.weightAB N arr (2 * (M : ℤ) + 1) a b)) ∧
      ∀ i : Fin 52, 44 ≤ i.val → y.regs i = x.regs i := by
  dsimp only
  let arr := fun q => input.getD q 0
  let fill : ℤ := 2 * (M : ℤ) + 1
  have ht_le_tt : t ≤ t * t := Nat.le_mul_self t
  let RegInv (s : Data 52) : Prop :=
    (∀ i : Fin 52, 44 ≤ i.val → s.regs i = x.regs i) ∧ s.regs cR9 = N + 2
  have hReg_set {r : Fin 52} (hr : r.val < 44) (hr9 : r ≠ cR9) (s : Data 52) (v : ℕ)
      (hs : RegInv s) : RegInv (s.set r v) :=
    ⟨fun i hi => by
      rw [Data.set_regs, Function.update_of_ne (ne_of_ge_44_lt hi hr)]
      exact hs.1 i hi,
     by
      rw [Data.set_regs, Function.update_of_ne hr9.symm]
      exact hs.2⟩
  refine WP.exists_execWithin ?_
  unfold convBuildABCode
  wram_exec (disch := first | assumption | fits | omega) [hrN, hr1]
  have hN2 : N + 1 + 1 = N + 2 := by omega
  refine WP.of_spec (exec_convFill2DLoop (t := t) (dstBase := N + 2)
    (F := (Block.mk (N + 2) (t * t)).footprint) (cell := convABCellCode) (Tcell := 9)
    (RegInv := RegInv) (valFn := fun a b =>
      Signed.encode (Cslib.Algorithms.ThreeSum.weightAB N arr fill a b)) _
    (fun _ hs => (hs.1 cT (by decide)).trans hrT) (fun _ hs => (hs.1 cOne (by decide)).trans hr1)
    (hReg_set (by decide) (by decide)) (hReg_set (by decide) (by decide))
    (fun a b => by
      simp only [Block.mem_footprint, Block.Owns]
      have := fin_mul_add_lt a b
      omega)
    (fun u a b huReg hu0 hu1 huMod => by
      have hlt_tt := fin_mul_add_lt a b
      have huN := (huReg.1 cN (by decide)).trans hrN
      have huT := (huReg.1 cT (by decide)).trans hrT
      have huF := (huReg.1 cFillEnc (by decide)).trans hrFill
      have hu1' := (huReg.1 cOne (by decide)).trans hr1
      by_cases hin : a.val * t + b.val < N
      · have hmem_in : u.mem (a.val * t + b.val + 1) = Signed.encode (arr (a.val * t + b.val)) := by
          rw [Modifies.block_iff.mp huMod _ (by dsimp only; omega),
            show a.val * t + b.val + 1 = 1 + (a.val * t + b.val) by omega]
          exact hinp _ hin
        wram_exec (disch := first | assumption | fits | omega)
          [convABCellCode, hu0, hu1, huT, huN, hu1', huReg.2, hin, hmem_in]
        refine ⟨⟨fun i hi => by
            simp only [Data.write_regs, Data.set_regs,
              Function.update_of_ne (ne_of_ge_44_lt hi (by decide : cR5.val < 44)),
              Function.update_of_ne (ne_of_ge_44_lt hi (by decide : cR4.val < 44)),
              Function.update_of_ne (ne_of_ge_44_lt hi (by decide : cR3.val < 44)),
              Function.update_of_ne (ne_of_ge_44_lt hi (by decide : cR2.val < 44))]
            exact huReg.1 i hi, by wram_simp [huReg.2]⟩,
          by wram_simp [hu0], by wram_simp [hu1],
          by wram_simp [Data.write_mem, Cslib.Algorithms.ThreeSum.weightAB, hin, arr]⟩
      · wram_exec (disch := first | assumption | fits | omega)
          [convABCellCode, hu0, hu1, huT, huN, huF, huReg.2, hin]
        refine ⟨⟨fun i hi => by
            simp only [Data.write_regs, Data.set_regs,
              Function.update_of_ne (ne_of_ge_44_lt hi (by decide : cR5.val < 44)),
              Function.update_of_ne (ne_of_ge_44_lt hi (by decide : cR4.val < 44)),
              Function.update_of_ne (ne_of_ge_44_lt hi (by decide : cR2.val < 44))]
            exact huReg.1 i hi, by wram_simp [huReg.2]⟩,
          by wram_simp [hu0], by wram_simp [hu1],
          by wram_simp [Data.write_mem, Cslib.Algorithms.ThreeSum.weightAB, hin, fill]⟩)
    ⟨fun i hi => by
      simp only [Data.set_regs,
        Function.update_of_ne (ne_of_ge_44_lt hi (by decide : cR9.val < 44))],
     by wram_simp [hN2]⟩ (hfit.of_le (by omega))) ?_
  rintro y ⟨hyReg, hyMod, hyAB, _⟩
  refine ⟨?_, hyMod, hyAB, hyReg.1⟩
  have h12 : (9 + 3) * t * t = 12 * t * t := by ring
  omega

private theorem exec_convBCCell {w N t M s : ℕ} {input : List ℤ} {xmem : ℕ → ℕ}
    (u : Data 52) (a b : Fin t)
    (hinp : ∀ q < N, xmem (1 + q) = Signed.encode (input.getD q 0))
    (hs_lt : s < 2 * t) (huN : u.regs cN = N) (huT : u.regs cT = t) (huS : u.regs cS = s)
    (huF : u.regs cFillEnc = Signed.encode (2 * (M : ℤ) + 1)) (hu1 : u.regs cOne = 1)
    (hu0 : u.regs cR0 = a.val) (hu1' : u.regs cR1 = b.val) (hu9 : u.regs cR9 = N + 2 + t * t)
    (huMod : Modifies (Block.mk (N + 2 + t * t) (2 * (t * t))).footprint xmem u.mem)
    (hfit : Fits w (N + 2 + 3 * (t * t) + 2 * t + 4)) :
    let arr := fun q => input.getD q 0
    ∃ v, ExecWithin w convBCCellCode u v 19 ∧
      (∀ i : Fin 52, (44 ≤ i.val ∨ i = cR0 ∨ i = cR1 ∨ i = cR6 ∨ i = cR8 ∨ i = cR9 ∨ i = cR10) →
        v.regs i = u.regs i) ∧
      v.mem = Function.update u.mem (N + 2 + t * t + (a.val * t + b.val))
        (Signed.encode (Cslib.Algorithms.ThreeSum.weightBC N s arr (2 * (M : ℤ) + 1) a b)) := by
  dsimp only
  let arr := fun q => input.getD q 0
  let fill : ℤ := 2 * (M : ℤ) + 1
  have hlt_tt := fin_mul_add_lt a b
  have hlt_bt : b.val * t ≤ t * t := Nat.mul_le_mul_right t (le_of_lt b.isLt)
  have hpres (v : Data 52) (he : ExecWithin w convBCCellCode u v 19) (i : Fin 52)
      (hi : 44 ≤ i.val ∨ i = cR0 ∨ i = cR1 ∨ i = cR6 ∨ i = cR8 ∨ i = cR9 ∨ i = cR10) :
      v.regs i = u.regs i := he.regs_eq (by
    rcases hi with h | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv : i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 := by
        simp only [Fin.ext_iff]
        have := i.isLt
        omega
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    all_goals decide)
  suffices h : ∃ v, ExecWithin w convBCCellCode u v 19 ∧
      v.mem = Function.update u.mem (N + 2 + t * t + (a.val * t + b.val))
        (Signed.encode (Cslib.Algorithms.ThreeSum.weightBC N s arr fill a b)) by
    obtain ⟨v, he, hm⟩ := h
    exact ⟨v, he, hpres v he, hm⟩
  by_cases hlt_b : b.val * t + s < a.val
  · wram_exec (disch := first | assumption | fits | omega)
      [convBCCellCode, hu0, hu1', huT, huS, huF, hu9, hlt_b]
    simp only [Data.write_mem, Data.set_mem, Cslib.Algorithms.ThreeSum.weightBC, fill]
    split_ifs <;> first | rfl | omega
  · by_cases hin : b.val * t + s - a.val < N
    · have hmem_in : u.mem (b.val * t + s - a.val + 1) =
          Signed.encode (arr (b.val * t + s - a.val)) := by
        rw [Modifies.block_iff.mp huMod _ (by dsimp only; omega),
          show b.val * t + s - a.val + 1 = 1 + (b.val * t + s - a.val) by omega]
        exact hinp _ hin
      wram_exec (disch := first | assumption | fits | omega)
        [convBCCellCode, hu0, hu1', huT, huS, huN, hu1, hu9, hlt_b, hin, hmem_in]
      simp only [Data.write_mem, Data.set_mem, Cslib.Algorithms.ThreeSum.weightBC, arr]
      split_ifs <;> first | rfl | omega
    · wram_exec (disch := first | assumption | fits | omega)
        [convBCCellCode, hu0, hu1', huT, huS, huN, huF, hu9, hlt_b, hin]
      simp only [Data.write_mem, Data.set_mem, Cslib.Algorithms.ThreeSum.weightBC, fill]
      split_ifs <;> first | rfl | omega

private theorem exec_convACCell {w N t M s : ℕ} {input : List ℤ} {xmem : ℕ → ℕ}
    (u : Data 52) (a c : Fin t)
    (hinp : ∀ q < N, xmem (1 + q) = Signed.encode (input.getD q 0))
    (hs_lt : s < 2 * t) (hbound : ∀ q < N, (input.getD q 0).natAbs ≤ M)
    (huN : u.regs cN = N) (huT : u.regs cT = t) (huS : u.regs cS = s)
    (huF : u.regs cFillEnc = Signed.encode (2 * (M : ℤ) + 1)) (hu1 : u.regs cOne = 1)
    (hu0 : u.regs cR0 = a.val) (hu1' : u.regs cR1 = c.val) (hu8 : u.regs cR8 = 0)
    (hu9 : u.regs cR9 = N + 2 + t * t + t * t) (hu10 : u.regs cR10 = 2)
    (huMod : Modifies (Block.mk (N + 2 + t * t) (2 * (t * t))).footprint xmem u.mem)
    (hfit_val : Fits w (4 * M + 4)) (hfit : Fits w (N + 2 + 3 * (t * t) + 2 * t + 4)) :
    let arr := fun q => input.getD q 0
    ∃ v, ExecWithin w convACCellCode u v 25 ∧
      (∀ i : Fin 52, (44 ≤ i.val ∨ i = cR0 ∨ i = cR1 ∨ i = cR6 ∨ i = cR8 ∨ i = cR9 ∨ i = cR10) →
        v.regs i = u.regs i) ∧
      v.mem = Function.update u.mem (N + 2 + t * t + t * t + (a.val * t + c.val))
        (Signed.encode (Cslib.Algorithms.ThreeSum.weightAC N s arr (2 * (M : ℤ) + 1) a c)) := by
  dsimp only
  let arr := fun q => input.getD q 0
  let fill : ℤ := 2 * (M : ℤ) + 1
  have hlt_tt := fin_mul_add_lt a c
  have h2t_le : (a.val + c.val) * t ≤ 2 * (t * t) := by
    have := Nat.mul_le_mul_right t (show a.val + c.val ≤ 2 * t by omega)
    rwa [Nat.mul_assoc] at this
  have hpres (v : Data 52) (he : ExecWithin w convACCellCode u v 25) (i : Fin 52)
      (hi : 44 ≤ i.val ∨ i = cR0 ∨ i = cR1 ∨ i = cR6 ∨ i = cR8 ∨ i = cR9 ∨ i = cR10) :
      v.regs i = u.regs i := he.regs_eq (by
    rcases hi with h | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv : i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 := by
        simp only [Fin.ext_iff]
        have := i.isLt
        omega
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    all_goals decide)
  suffices h : ∃ v, ExecWithin w convACCellCode u v 25 ∧
      v.mem = Function.update u.mem (N + 2 + t * t + t * t + (a.val * t + c.val))
        (Signed.encode (Cslib.Algorithms.ThreeSum.weightAC N s arr fill a c)) by
    obtain ⟨v, he, hm⟩ := h
    exact ⟨v, he, hpres v he, hm⟩
  by_cases hin : (a.val + c.val) * t + s < N
  · set e := Signed.encode (arr ((a.val + c.val) * t + s))
    have he_le : e ≤ 2 * M + 1 := Signed.encode_le_two_mul_add_one (hbound _ hin)
    have hmem_in : u.mem ((a.val + c.val) * t + s + 1) = e := by
      rw [Modifies.block_iff.mp huMod _ (by dsimp only; omega),
        show (a.val + c.val) * t + s + 1 = 1 + ((a.val + c.val) * t + s) by omega]
      exact hinp _ hin
    have hneg := signed_encode_neg (arr ((a.val + c.val) * t + s))
    by_cases he0 : e = 0
    · wram_exec (disch := first | assumption | fits | omega)
        [convACCellCode, hu0, hu1', huT, huS, huN, hu1, hu8, hu9, hin, hmem_in, he0]
      wram_simp [Data.write_mem, Cslib.Algorithms.ThreeSum.weightAC, hin, hneg,
        show Signed.encode (arr ((a.val + c.val) * t + s)) = 0 from he0]
    · by_cases hmod0 : e % 2 = 0
      · wram_exec (disch := first | assumption | fits | omega)
          [convACCellCode, hu0, hu1', huT, huS, huN, hu1, hu8, hu9, hu10, hin, hmem_in, he0, hmod0]
        wram_simp [Data.write_mem, Cslib.Algorithms.ThreeSum.weightAC, hin, hneg,
          show Signed.encode (arr ((a.val + c.val) * t + s)) = e from rfl, he0, hmod0]
      · wram_exec (disch := first | assumption | fits | omega)
          [convACCellCode, hu0, hu1', huT, huS, huN, hu1, hu8, hu9, hu10, hin, hmem_in, he0, hmod0]
        wram_simp [Data.write_mem, Cslib.Algorithms.ThreeSum.weightAC, hin, hneg,
          show Signed.encode (arr ((a.val + c.val) * t + s)) = e from rfl, he0, hmod0]
  · wram_exec (disch := first | assumption | fits | omega)
      [convACCellCode, hu0, hu1', huT, huS, huN, huF, hu9, hin]
    wram_simp [Data.write_mem, Cslib.Algorithms.ThreeSum.weightAC, hin, fill]

private theorem exec_convBuildBCACCode {w N t M s : ℕ} {input : List ℤ} (x : Data 52)
    (hinp : ∀ q < N, x.mem (1 + q) = Signed.encode (input.getD q 0))
    (hs_lt : s < 2 * t) (hbound : ∀ q < N, (input.getD q 0).natAbs ≤ M)
    (hrN : x.regs cN = N) (hrT : x.regs cT = t) (hrS : x.regs cS = s)
    (hrFill : x.regs cFillEnc = Signed.encode (2 * (M : ℤ) + 1)) (hr1 : x.regs cOne = 1)
    (hfit_val : Fits w (4 * M + 4))
    (hfit : Fits w (N + 2 + 3 * (t * t) + 2 * t + 4)) :
    let arr := fun q => input.getD q 0
    ∃ y, ExecWithin w convBuildBCACCode x y (52 * t * t + 18 * t + 16) ∧
      Modifies (Block.mk (N + 2 + t * t) (2 * (t * t))).footprint x.mem y.mem ∧
      (∀ b c : Fin t, y.mem (N + 2 + t * t + (b.val * t + c.val)) =
        Signed.encode (Cslib.Algorithms.ThreeSum.weightBC N s arr (2 * (M : ℤ) + 1) b c)) ∧
      (∀ a c : Fin t, y.mem (N + 2 + t * t + t * t + (a.val * t + c.val)) =
        Signed.encode (Cslib.Algorithms.ThreeSum.weightAC N s arr (2 * (M : ℤ) + 1) a c)) ∧
      ∀ i : Fin 52, 44 ≤ i.val → y.regs i = x.regs i := by
  dsimp only
  let arr := fun q => input.getD q 0
  let fill : ℤ := 2 * (M : ℤ) + 1
  set bBC := N + 2 + t * t
  set bAC := bBC + t * t
  let F := (Block.mk bBC (2 * (t * t))).footprint
  let RegInv (r9 : ℕ) (st : Data 52) : Prop :=
    (∀ i : Fin 52, 44 ≤ i.val → st.regs i = x.regs i) ∧
    st.regs cR6 = t * t ∧ st.regs cR8 = 0 ∧ st.regs cR9 = r9 ∧ st.regs cR10 = 2
  have hReg_set {r9 : ℕ} {r : Fin 52} (hr : r = cR0 ∨ r = cR1) (st : Data 52) (v : ℕ)
      (hs : RegInv r9 st) : RegInv r9 (st.set r v) := by
    rcases hr with rfl | rfl
    · exact ⟨fun i hi => by
          rw [Data.set_regs, Function.update_of_ne (ne_of_ge_44_lt hi (by decide : cR0.val < 44))]
          exact hs.1 i hi,
        by wram_simp [hs.2.1], by wram_simp [hs.2.2.1], by wram_simp [hs.2.2.2.1],
        by wram_simp [hs.2.2.2.2]⟩
    · exact ⟨fun i hi => by
          rw [Data.set_regs, Function.update_of_ne (ne_of_ge_44_lt hi (by decide : cR1.val < 44))]
          exact hs.1 i hi,
        by wram_simp [hs.2.1], by wram_simp [hs.2.2.1], by wram_simp [hs.2.2.2.1],
        by wram_simp [hs.2.2.2.2]⟩
  have hN2 : N + 1 + 1 = N + 2 := by omega
  refine WP.exists_execWithin ?_
  unfold convBuildBCACCode
  wram_exec (disch := first | assumption | fits | omega) [hrT, hrN, hr1, hN2]
  refine WP.of_spec (exec_convFill2DLoop (t := t) (dstBase := bBC) (F := F)
    (cell := convBCCellCode) (Tcell := 19) (RegInv := RegInv bBC)
    (valFn := fun b c => Signed.encode (Cslib.Algorithms.ThreeSum.weightBC N s arr fill b c)) _
    (fun _ hs => (hs.1 cT (by decide)).trans hrT) (fun _ hs => (hs.1 cOne (by decide)).trans hr1)
    (hReg_set (Or.inl rfl)) (hReg_set (Or.inr rfl))
    (fun b c => by
      simp only [F, Block.mem_footprint, Block.Owns]
      have := fin_mul_add_lt b c
      omega)
    (fun u b c huReg hu0 hu1 huMod => by
      obtain ⟨v, hv_ex, hv_r, hv_m⟩ := exec_convBCCell (xmem := x.mem) u b c hinp hs_lt
        ((huReg.1 cN (by decide)).trans hrN) ((huReg.1 cT (by decide)).trans hrT)
        ((huReg.1 cS (by decide)).trans hrS) ((huReg.1 cFillEnc (by decide)).trans hrFill)
        ((huReg.1 cOne (by decide)).trans hr1) hu0 hu1 huReg.2.2.2.1 huMod hfit
      exact ⟨v, hv_ex, ⟨fun i hi => (hv_r i (Or.inl hi)).trans (huReg.1 i hi),
        (hv_r cR6 (by decide)).trans huReg.2.1, (hv_r cR8 (by decide)).trans huReg.2.2.1,
        (hv_r cR9 (by decide)).trans huReg.2.2.2.1, (hv_r cR10 (by decide)).trans huReg.2.2.2.2⟩,
        (hv_r cR0 (by decide)).trans hu0, (hv_r cR1 (by decide)).trans hu1, hv_m⟩)
    ⟨fun i hi => by
        simp only [Data.set_regs,
          Function.update_of_ne (ne_of_ge_44_lt hi (by decide : cR9.val < 44)),
          Function.update_of_ne (ne_of_ge_44_lt hi (by decide : cR6.val < 44)),
          Function.update_of_ne (ne_of_ge_44_lt hi (by decide : cR10.val < 44)),
          Function.update_of_ne (ne_of_ge_44_lt hi (by decide : cR8.val < 44))],
      by wram_simp, by wram_simp, by wram_simp [bBC], by wram_simp⟩ (hfit.of_le (by omega))) ?_
  rintro y₁ ⟨hy1Reg, hy1Mod, hy1BC, _⟩
  wram_exec (disch := first | assumption | fits | (dsimp only [bBC] at *; omega))
    [hy1Reg.2.2.2.1, hy1Reg.2.1]
  refine WP.of_spec (exec_convFill2DLoop (t := t) (dstBase := bAC) (F := F)
    (cell := convACCellCode) (Tcell := 25) (RegInv := RegInv bAC)
    (valFn := fun a c => Signed.encode (Cslib.Algorithms.ThreeSum.weightAC N s arr fill a c)) _
    (fun _ hs => (hs.1 cT (by decide)).trans hrT) (fun _ hs => (hs.1 cOne (by decide)).trans hr1)
    (hReg_set (Or.inl rfl)) (hReg_set (Or.inr rfl))
    (fun a c => by
      simp only [F, Block.mem_footprint, Block.Owns, bAC, bBC]
      have := fin_mul_add_lt a c
      omega)
    (fun u a c huReg hu0 hu1 huMod => by
      have huModX : Modifies F x.mem u.mem := fun addr haddr =>
        (huMod addr haddr).trans (hy1Mod addr haddr)
      obtain ⟨v, hv_ex, hv_r, hv_m⟩ := exec_convACCell (xmem := x.mem) u a c hinp hs_lt hbound
        ((huReg.1 cN (by decide)).trans hrN) ((huReg.1 cT (by decide)).trans hrT)
        ((huReg.1 cS (by decide)).trans hrS) ((huReg.1 cFillEnc (by decide)).trans hrFill)
        ((huReg.1 cOne (by decide)).trans hr1) hu0 hu1 huReg.2.2.1 huReg.2.2.2.1 huReg.2.2.2.2
        huModX hfit_val hfit
      exact ⟨v, hv_ex, ⟨fun i hi => (hv_r i (Or.inl hi)).trans (huReg.1 i hi),
        (hv_r cR6 (by decide)).trans huReg.2.1, (hv_r cR8 (by decide)).trans huReg.2.2.1,
        (hv_r cR9 (by decide)).trans huReg.2.2.2.1, (hv_r cR10 (by decide)).trans huReg.2.2.2.2⟩,
        (hv_r cR0 (by decide)).trans hu0, (hv_r cR1 (by decide)).trans hu1, hv_m⟩)
    ⟨fun i hi => by
        rw [Data.set_regs, Function.update_of_ne (ne_of_ge_44_lt hi (by decide : cR9.val < 44))]
        exact hy1Reg.1 i hi,
      by wram_simp [hy1Reg.2.1], by wram_simp [hy1Reg.2.2.1], by wram_simp [bAC],
      by wram_simp [hy1Reg.2.2.2.2]⟩ (hfit.of_le (by omega))) ?_
  rintro y ⟨hyReg, hyMod, hyAC, hyOut⟩
  refine ⟨?_, fun addr haddr => (hyMod addr haddr).trans (hy1Mod addr haddr), fun b c => ?_, hyAC,
    hyReg.1⟩
  · have h50 : (19 + 3) * t * t + 6 * t + 3 + ((25 + 3) * t * t + 6 * t + 3) ≤
        52 * t * t + 12 * t + 6 := by nlinarith
    omega
  · rw [hyOut (bBC + (b.val * t + c.val)) (fun a' c' => by
      have := fin_mul_add_lt b c
      dsimp only [bAC, bBC]
      omega)]
    exact hy1BC b c

private structure ConvBaseRegs (N t M : ℕ) (s : Data 52) : Prop where
  rN : s.regs cN = N
  rT : s.regs cT = t
  rTwoT : s.regs cTwoT = 2 * t
  rFill : s.regs cFillEnc = Signed.encode (2 * (M : ℤ) + 1)
  rM2 : s.regs cM2 = 2 * M + 1
  rOne : s.regs cOne = 1

private theorem ConvBaseRegs.of_regs_ge44 {N t M : ℕ} {s u : Data 52}
    (hs : ConvBaseRegs N t M s)
    (heq : ∀ i : Fin 52, 44 ≤ i.val → i ≠ cS → i ≠ cAns → u.regs i = s.regs i) :
    ConvBaseRegs N t M u :=
  ⟨(heq cN (by decide) (by decide) (by decide)).trans hs.rN,
   (heq cT (by decide) (by decide) (by decide)).trans hs.rT,
   (heq cTwoT (by decide) (by decide) (by decide)).trans hs.rTwoT,
   (heq cFillEnc (by decide) (by decide) (by decide)).trans hs.rFill,
   (heq cM2 (by decide) (by decide) (by decide)).trans hs.rM2,
   (heq cOne (by decide) (by decide) (by decide)).trans hs.rOne⟩

private theorem exec_conv3SumIter {W N t M s : ℕ} {input : List ℤ} (st : Data 52)
    (hs_lt : s < 2 * t)
    (hinp : ∀ q < N, st.mem (1 + q) = Signed.encode (input.getD q 0))
    (hM_bound : ∀ q < N, (input.getD q 0).natAbs ≤ M)
    (hsAB : ∀ a b : Fin t, st.mem (N + 2 + (a.val * t + b.val)) =
      Signed.encode (Cslib.Algorithms.ThreeSum.weightAB N (fun q => input.getD q 0)
        (2 * (M : ℤ) + 1) a b))
    (hreg : ConvBaseRegs N t M st) (hsS : st.regs cS = s) (hsans : st.regs cAns ≤ 1)
    (hfit_val : Fits W (8 * (2 * M + 1) + 4))
    (hfit_addr : Fits W (chanStackBase (N + 2 + 3 * (t * t)) (chanSlabSize t) t +
      3 * chanSlabSize t * t + t * t + 2 * t + 12)) :
    ∃ y : Data 52,
      ExecWithin W conv3SumIterCode st y (chanDomZeroTriangleSteps t + 64 * t * t + 40 * t + 56) ∧
      Modifies (Block.mk (N + 2 + t * t) (2 * (t * t) + 2 * chanSlabSize t + 6 * t +
        chanSlabSize t * (2 * t) + 3 * chanSlabSize t * t)).footprint st.mem y.mem ∧
      ConvBaseRegs N t M y ∧ y.regs cS = s + 1 ∧ y.regs cAns ≤ 1 ∧
      (y.regs cAns = 1 ↔ st.regs cAns = 1 ∨
        ExactTriangle.HasZeroTriangle
          (Cslib.Algorithms.ThreeSum.weightAB (t := t) N (fun q => input.getD q 0)
            (2 * (M : ℤ) + 1))
          (Cslib.Algorithms.ThreeSum.weightBC (t := t) N s (fun q => input.getD q 0)
            (2 * (M : ℤ) + 1))
          (Cslib.Algorithms.ThreeSum.weightAC (t := t) N s (fun q => input.getD q 0)
            (2 * (M : ℤ) + 1))) := by
  let arr : ℕ → ℤ := fun q => input.getD q 0
  set d := chanSlabSize t
  set bAB := N + 2
  set bBC := bAB + t * t
  set bAC := bBC + t * t
  set work := bAC + t * t
  have hfit_flat : Fits W (N + 2 + 3 * (t * t) + 2 * d + 6 * t + d * (2 * t) + 3 * d * t +
      t * t + 2 * t + 12) := hfit_addr
  refine WP.exists_execWithin ?_
  unfold conv3SumIterCode
  refine WP.seq (WP.of_spec (exec_convBuildBCACCode (N := N) (t := t) (M := M) (s := s)
    (input := input) st hinp hs_lt hM_bound hreg.rN hreg.rT hsS hreg.rFill hreg.rOne
    (hfit_val.of_le (by omega)) (hfit_flat.of_le (by omega))) ?_)
  rintro v₁ ⟨hv1_mod, hv1_BC, hv1_AC, hv1_r⟩
  wram_exec (disch := first | assumption | fits | omega)
    [(hv1_r cT (by decide)).trans hreg.rT, (hv1_r cN (by decide)).trans hreg.rN,
     (hv1_r cOne (by decide)).trans hreg.rOne, (hv1_r cM2 (by decide)).trans hreg.rM2,
     (rfl : N + 1 + 1 = bAB)]
  let Inst : ZeroTriangleInstance :=
    ⟨t, Cslib.Algorithms.ThreeSum.weightAB N arr (2 * (M : ℤ) + 1),
        Cslib.Algorithms.ThreeSum.weightBC N s arr (2 * (M : ℤ) + 1),
        Cslib.Algorithms.ThreeSum.weightAC N s arr (2 * (M : ℤ) + 1)⟩
  have hInst_mat : MatrixMem Inst bAB bBC bAC (2 * M + 1) v₁.mem := by
    refine ⟨fun a b => ?_, hv1_BC, hv1_AC, fun a b => ?_⟩
    · have hlt := fin_mul_add_lt a b
      rw [Modifies.block_iff.mp hv1_mod _ (by dsimp only [Inst, bAB] at hlt ⊢; omega)]
      exact hsAB a b
    · have hw := Cslib.Algorithms.ThreeSum.weights_abs_le (t := t) (s := s) (Nat.cast_nonneg M)
        fun i hi => by
          rw [Int.abs_eq_natAbs]
          exact_mod_cast hM_bound i hi
      have hcast {z : ℤ} (h : |z| ≤ 2 * (M : ℤ) + 1) : z.natAbs ≤ 2 * M + 1 := by
        rw [Int.abs_eq_natAbs] at h
        exact_mod_cast h
      exact ⟨hcast (hw a b b).1, hcast (hw a a b).2.1, hcast (hw a a b).2.2⟩
  refine WP.of_spec (ExecWithin.rename_post chanMap_injective
    (exec_chanDomZeroTriangleSub (I := Inst) (bAB := bAB) (bBC := bBC) (bAC := bAC)
      (M := 2 * M + 1) (work := work) _
      (by simpa [Data.comap, Data.set_mem] using hInst_mat)
      (by wram_simp [Data.comap, Function.comp_apply, Inst, chanMap])
      (by wram_simp [Data.comap, Function.comp_apply, bAB, chanMap])
      (by wram_simp [Data.comap, Function.comp_apply, bBC, bAB, chanMap])
      (by wram_simp [Data.comap, Function.comp_apply, bAC, bBC, bAB, chanMap])
      (by wram_simp [Data.comap, Function.comp_apply, chanMap])
      (by wram_simp [Data.comap, Function.comp_apply, work, bAC, bBC, bAB, chanMap])
      (by wram_simp [Data.comap, Function.comp_apply, chanMap])
      (by dsimp only [Inst, work, bAC, bBC, bAB]; omega) hfit_val
      (by simpa only [Inst, work, bAC, bBC, bAB,
        show N + 2 + t * t + t * t + t * t = N + 2 + 3 * (t * t) by omega] using hfit_addr))) ?_
  rintro v₂ ⟨⟨hv2_mod, hv2_ans, hv2_iff⟩, hv2_fr⟩
  have hv2_r (i : Fin 52) (hi : 44 ≤ i.val) : v₂.regs i = st.regs i := by
    have h1 := hv2_fr i fun j heq => by
      have := congrArg Fin.val heq
      dsimp only [chanMap] at this
      omega
    have hupd {s : Data 52} {r : Fin 52} {v : ℕ} (hr : r.val < 44) :
        (s.set r v).regs i = s.regs i :=
      Data.set_regs s r v ▸ Function.update_of_ne (ne_of_ge_44_lt hi hr) _ _
    repeat rw [hupd (by decide)] at h1
    exact h1.trans (hv1_r i hi)
  have hv2_mod_all : Modifies (Block.mk (N + 2 + t * t) (2 * (t * t) + 2 * d + 6 * t + d * (2 * t) +
      3 * d * t)).footprint st.mem v₂.mem := fun a ha => by
    simp only [Block.mem_footprint, Block.Owns] at ha
    exact (Modifies.block_iff.mp hv2_mod a
      (by dsimp only [Inst, d, work, bAC, bBC, bAB] at ha ⊢; omega)).trans
      (Modifies.block_iff.mp hv1_mod a (by dsimp only [bAB] at ha ⊢; omega))
  have htime_step : (52 * t * t + 18 * t + 16) + 13 +
      ((t / d + 1) * (t * t * (40 * (Nat.log 2 d + 1) + 1600) + 600 * t + 600) + 12 * t + 120) +
      5 ≤ chanDomZeroTriangleSteps t + 64 * t * t + 40 * t + 56 := by
    dsimp only [chanDomZeroTriangleSteps, d]
    nlinarith
  have hv2_c1 : v₂.regs cOne = 1 := (hv2_r cOne (by decide)).trans hreg.rOne
  have hv2_cS : v₂.regs cS = s := (hv2_r cS (by decide)).trans hsS
  by_cases hhit : v₂.regs cZAns = 1
  · wram_exec (disch := first | assumption | fits | omega) [hhit, hv2_c1, hv2_cS]
    refine ⟨by dsimp only [Inst, d] at *; linarith, hv2_mod_all,
      hreg.of_regs_ge44 fun i hi hS hA => by
        rw [Data.set_regs, Function.update_of_ne hS, Data.set_regs, Function.update_of_ne hA,
          Data.set_regs, Function.update_of_ne (ne_of_ge_44_lt hi (by decide))]
        exact hv2_r i hi,
      by wram_simp, by wram_simp, by
      wram_simp
      exact ⟨fun _ => Or.inr (hv2_iff.mp hhit), fun _ => trivial⟩⟩
  · wram_exec (disch := first | assumption | fits | omega) [Ne.symm hhit, hv2_c1, hv2_cS]
    refine ⟨by dsimp only [Inst, d] at *; linarith, hv2_mod_all,
      hreg.of_regs_ge44 fun i hi hS _ => by
        rw [Data.set_regs, Function.update_of_ne hS, Data.set_regs,
          Function.update_of_ne (ne_of_ge_44_lt hi (by decide)), Data.set_regs,
          Function.update_of_ne (ne_of_ge_44_lt hi (by decide))]
        exact hv2_r i hi,
      by wram_simp, by wram_simp [hv2_r cAns (by decide), hsans], by
      wram_simp [hv2_r cAns (by decide)]
      exact ⟨Or.inl, fun h => h.elim id fun htri => absurd (hv2_iff.mpr htri) hhit⟩⟩

private theorem conv3Sum_setup_bounds (input : List ℤ) (W : ℕ)
    (hadm : conv3SumAdmissible input W) :
    let N := input.length
    let t := Nat.sqrt N + 1
    let d := chanSlabSize t
    let M := prefixMax (fun q => (Data.init (input.map Signed.encode) : Data 52).mem (1 + q) / 2) N
    Fits W (chanStackBase (N + 2 + 3 * (t * t)) d t + 3 * d * t + t * t + 2 * t + 12) ∧
    (∀ q < N, (Data.init (input.map Signed.encode) : Data 52).mem (1 + q) =
      Signed.encode (input.getD q 0)) ∧
    (∀ q < N, (input.getD q 0).natAbs ≤ M) ∧
    Fits W (8 * (2 * M + 1) + 4) ∧
    Signed.encode (2 * (M : ℤ) + 1) = (2 * M + 1) + (2 * M + 1) := by
  obtain ⟨hWle, hbound⟩ := hadm
  have hW8 : 8 ≤ W := le_trans (le_max_left _ _) hWle
  have hWclog : 6 * Nat.clog 2 (input.length + 2) ≤ W := le_trans (le_max_right _ _) hWle
  set N := input.length
  set t := Nat.sqrt N + 1
  set d := chanSlabSize t
  have hpow6 : (N + 2) ^ 6 ≤ 2 ^ W :=
    (two_pow_mul_clog_ge 6 N).trans (Nat.pow_le_pow_right (by decide) hWclog)
  have ht_le : t ≤ N + 1 := by
    have := Nat.sqrt_le_self N
    omega
  have htt_le : t * t ≤ 3 * N + 1 := by
    have h1 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have h2 : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
    have : t * t = Nat.sqrt N * Nat.sqrt N + 2 * Nat.sqrt N + 1 := by dsimp only [t]; ring
    omega
  have hd_le_t2 : d ≤ t + 2 := by
    have h1 := chanSlabSize_le_clog_add_one t
    have h2 : Nat.clog 2 (2 * t) ≤ t + 1 := Nat.clog_le_of_le_pow (by
      have := Nat.lt_two_pow_self (n := t)
      rw [pow_succ]
      omega)
    omega
  have hfit_addr :
      Fits W (chanStackBase (N + 2 + 3 * (t * t)) d t + 3 * d * t + t * t + 2 * t + 12) := by
    change _ < 2 ^ W
    have h1 : chanStackBase (N + 2 + 3 * (t * t)) d t + 3 * d * t + t * t + 2 * t + 12 =
        N + 4 * (t * t) + 5 * (d * t) + 8 * t + 2 * d + 14 := by
      dsimp only [chanStackBase]
      ring
    rw [h1]
    have hdt : d * t ≤ (N + 3) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
    have hdt2 : d * t ≤ (N + 2) * (N + 2) := by
      have : (N + 3) * (N + 1) + 1 = (N + 2) * (N + 2) := by ring
      omega
    have hpow4 : (N + 2) ^ 6 = (N + 2) ^ 2 * (N + 2) ^ 4 := by ring
    have hge16 : 16 ≤ (N + 2) ^ 4 := Nat.pow_le_pow_left (by omega : 2 ≤ N + 2) 4
    have hsq : (N + 2) ^ 2 = (N + 2) * (N + 2) := sq _
    nlinarith
  have hinp_el (q : ℕ) (hq : q < N) : (Data.init (input.map Signed.encode) : Data 52).mem (1 + q) =
      Signed.encode (input.getD q 0) := by
    have h1 := Data.init_mem_succ (r := 52) (input.map Signed.encode) q
    rw [Nat.add_comm] at h1
    rw [h1]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : q < input.length), Option.map_some, Option.getD_some]
  set M := prefixMax (fun q => (Data.init (input.map Signed.encode) : Data 52).mem (1 + q) / 2) N
  have hM_bound (q : ℕ) (hq : q < N) : (input.getD q 0).natAbs ≤ M := by
    have h1 := le_prefixMax
      (f := fun q => (Data.init (input.map Signed.encode) : Data 52).mem (1 + q) / 2) hq
    rwa [hinp_el q hq, Signed.encode_div_two] at h1
  have hM_lt : M < 2 ^ (W - 6) := by
    have hpos : 0 < 2 ^ (W - 6) := Nat.two_pow_pos _
    have hle : M ≤ 2 ^ (W - 6) - 1 := prefixMax_le_iff.mpr fun q hq => by
      rw [hinp_el q hq, Signed.encode_div_two]
      have hmem : input.getD q 0 ∈ input := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
        exact List.getElem_mem hq
      have := hbound _ hmem
      omega
    omega
  refine ⟨hfit_addr, hinp_el, hM_bound,
    (fits_of_mul_add_le_pow (k := 6) (c := 16) (d := 12) (by omega) (by decide) hM_lt
      (by decide)).of_le (by omega), ?_⟩
  unfold Signed.encode
  split_ifs <;> omega

private theorem exec_conv3SumInitCode (input : List ℤ) (W : ℕ)
    (hadm : conv3SumAdmissible input W) :
    let N := input.length
    let t := Nat.sqrt N + 1
    let M := prefixMax (fun q => (Data.init (input.map Signed.encode) : Data 52).mem (1 + q) / 2) N
    ∃ u₃ : Data 52, ExecWithin W conv3SumInitCode (.init (input.map Signed.encode)) u₃
        (12 * t * t + 14 * N + 15 * t + 50) ∧
      Modifies (Block.mk (N + 2) (t * t)).footprint
        (Data.init (input.map Signed.encode) : Data 52).mem u₃.mem ∧
      (∀ a b : Fin t, u₃.mem (N + 2 + (a.val * t + b.val)) =
        Signed.encode (Cslib.Algorithms.ThreeSum.weightAB N (fun q => input.getD q 0)
          (2 * (M : ℤ) + 1) a b)) ∧
      ConvBaseRegs N t M u₃ ∧ u₃.regs cAns = 0 := by
  dsimp only
  set N := input.length
  set t := Nat.sqrt N + 1
  set d := chanSlabSize t
  obtain ⟨hfit_addr, hinp_el, hM_bound, hfit_val, hfill_enc⟩ :=
    conv3Sum_setup_bounds input W hadm
  set M := prefixMax (fun q => (Data.init (input.map Signed.encode) : Data 52).mem (1 + q) / 2) N
  have hfit_flat : Fits W (N + 2 + 3 * (t * t) + 2 * d + 6 * t + d * (2 * t) + 3 * d * t +
      t * t + 2 * t + 12) := hfit_addr
  have hinp_len : (Data.init (input.map Signed.encode) : Data 52).mem 0 = N := by
    simp [Data.init, N]
  have h2t_eq : t + t = 2 * t := by omega
  have hM2_eq : M + M + 1 = 2 * M + 1 := by omega
  refine WP.exists_execWithin ?_
  unfold conv3SumInitCode
  wram_exec (disch := first | assumption | fits | omega) [hinp_len]
  refine WP.of_spec (exec_scanMaxMagCode (b := 1) (N := N) (by decide) _
    (by wram_simp) (by wram_simp) (hfit_flat.of_le (by omega)) (fun q hq => by
      wram_simp [Data.set_mem]
      rw [hinp_el q hq, Signed.encode_div_two]
      exact hfit_val.of_le (by have := hM_bound q hq; omega))) ?_
  rintro u₁ ⟨hu1_M, hu1_m, hu1_p⟩
  have hu1_r (r : Fin 52) (hr : 44 ≤ r.val) : u₁.regs r =
      ((((((Data.init (input.map Signed.encode) : Data 52).set cR0 0).set cN N).set cOne 1).set
        cAns 0).set cR1 1 |>.set cR2 2).regs r :=
    hu1_p r (ne_of_ge_44_lt hr (by decide)) (ne_of_ge_44_lt hr (by decide))
      (ne_of_ge_44_lt hr (by decide)) (ne_of_ge_44_lt hr (by decide))
      (ne_of_ge_44_lt hr (by decide))
  have hu1_N : u₁.regs cN = N := (hu1_r cN (by decide)).trans (by wram_simp)
  have hu1_1 : u₁.regs cOne = 1 := (hu1_r cOne (by decide)).trans (by wram_simp)
  have hu1_ans : u₁.regs cAns = 0 := (hu1_r cAns (by decide)).trans (by wram_simp)
  wram_exec (disch := first | assumption | fits | omega) [hu1_M, hu1_1, hu1_N, hM2_eq]
  refine WP.of_spec (ExecWithin.rename_post sqrtMap_injective (NatSqrt.exec (Data.comap sqrtMap _)
    (by
      simp only [Data.comap, Function.comp_apply, sqrtMap, NatSqrt.arg, cR0]
      wram_simp
      exact hfit_flat.of_le (by
        have hlt := Nat.lt_succ_sqrt N
        rw [Nat.succ_eq_add_one] at hlt
        dsimp only [t]
        omega)))) ?_
  rintro u₂ ⟨⟨hu2_rt, _, hu2_m, _⟩, hu2_fr⟩
  have hu2_r (i : Fin 52) (hi : 44 ≤ i.val) : u₂.regs i =
      (((u₁.set cM2 (2 * M + 1)).set cFillEnc ((2 * M + 1) + (2 * M + 1))).set cR0 N).regs i := by
    have h1 := hu2_fr i fun j heq => by
      have := congrArg Fin.val heq
      dsimp only [sqrtMap] at this
      omega
    have hM_def : prefixMax (fun i =>
        (Data.init (input.map Signed.encode) : Data 52).mem (1 + i) / 2) N = M := rfl
    simp only [Data.set_regs, Function.update_of_ne (ne_of_ge_44_lt hi (by decide : cR0.val < 44)),
      hM_def, hM2_eq] at h1 ⊢
    by_cases hcf : i = cFillEnc
    · subst hcf
      simpa only [Function.update_self] using h1
    · simp only [Function.update_of_ne hcf] at h1 ⊢
      by_cases hcm : i = cM2
      · subst hcm
        simpa only [Function.update_self] using h1
      · simpa only [Function.update_of_ne hcm] using h1
  have hu2_mem_eq : u₂.mem = (Data.init (input.map Signed.encode) : Data 52).mem := by
    change (u₂.comap sqrtMap).mem = _
    rw [hu2_m]
    wram_simp [Data.comap, Data.set_mem, hu1_m]
  have hu2_N : u₂.regs cN = N := (hu2_r cN (by decide)).trans (by wram_simp [hu1_N])
  have hu2_1 : u₂.regs cOne = 1 := (hu2_r cOne (by decide)).trans (by wram_simp [hu1_1])
  have hu2_F : u₂.regs cFillEnc = Signed.encode (2 * (M : ℤ) + 1) :=
    (hu2_r cFillEnc (by decide)).trans (by wram_simp [hfill_enc])
  have hu2_rt' : u₂.regs cR1 = Nat.sqrt N := by simpa [sqrtMap, cR1] using hu2_rt
  wram_exec (disch := first | assumption | fits | omega) [hu2_rt', hu2_1, h2t_eq]
  refine WP.of_spec (exec_convBuildABCode (N := N) (t := t) (M := M) (input := input) _ rfl
    (fun q hq => by wram_simp [Data.set_mem, hu2_mem_eq]; exact hinp_el q hq)
    (by wram_simp [hu2_N]) (by wram_simp [t]) (by wram_simp [hu2_F]) (by wram_simp [hu2_1])
    (hfit_flat.of_le (by omega))) ?_
  rintro u₃ ⟨hu3_mod, hu3_AB, hu3_r⟩
  have harg : (Data.comap sqrtMap ((((u₁.set cM2 (M + M)).set cM2 (M + M + 1)).set
      cFillEnc (M + M + 1 + (M + M + 1))).set cR0 N)).regs NatSqrt.arg = N := by
    simp [Data.comap, sqrtMap, NatSqrt.arg, cR0]
  have hsqrt_le : Nat.sqrt N ≤ t := Nat.le_succ _
  refine ⟨by rw [show (Data.comap sqrtMap _).regs NatSqrt.arg = N from harg]; omega,
    hu2_mem_eq ▸ hu3_mod, hu3_AB,
    ⟨(hu3_r cN (by decide)).trans (by wram_simp [hu2_N]),
     (hu3_r cT (by decide)).trans (by wram_simp [t]),
     (hu3_r cTwoT (by decide)).trans (by wram_simp [h2t_eq, t]),
     (hu3_r cFillEnc (by decide)).trans (by wram_simp [hu2_F]),
     (hu3_r cM2 (by decide)).trans (by wram_simp [hu2_r cM2 (by decide)]),
     (hu3_r cOne (by decide)).trans (by wram_simp [hu2_1])⟩,
    (hu3_r cAns (by decide)).trans (by wram_simp [hu2_r cAns (by decide), hu1_ans])⟩

private theorem exec_unrestrictedConv3SumCode (input : List ℤ) (W : ℕ)
    (hadm : conv3SumAdmissible input W) :
    ∃ y : Data 52, ExecWithin W unrestrictedConv3SumCode (.init (input.map Signed.encode)) y
        (unrestrictedConv3SumSteps input.length) ∧
      y.regs cAns ≤ 1 ∧
      (y.regs cAns = 1 ↔
        Cslib.Algorithms.ThreeSum.Convolution input.length (fun i => input.getD i 0)) := by
  set N := input.length
  set t := Nat.sqrt N + 1
  set d := chanSlabSize t
  let arr := fun q => input.getD q 0
  obtain ⟨hfit_addr, hinp_el, hM_bound, hfit_val, _⟩ := conv3Sum_setup_bounds input W hadm
  set M := prefixMax (fun q => (Data.init (input.map Signed.encode) : Data 52).mem (1 + q) / 2) N
  set bAB := N + 2
  let Ploop (s : ℕ) (st : Data 52) : Prop :=
    s ≤ 2 * t ∧
    Modifies (Block.mk bAB (3 * (t * t) + 2 * d + 6 * t + d * (2 * t) + 3 * d * t)).footprint
      (Data.init (input.map Signed.encode) : Data 52).mem st.mem ∧
    (∀ a b : Fin t, st.mem (bAB + (a.val * t + b.val)) =
      Signed.encode (Cslib.Algorithms.ThreeSum.weightAB N arr (2 * (M : ℤ) + 1) a b)) ∧
    ConvBaseRegs N t M st ∧ st.regs cS = s ∧ st.regs cAns ≤ 1 ∧
    (st.regs cAns = 1 ↔ ∃ s' < s, ExactTriangle.HasZeroTriangle
      (Cslib.Algorithms.ThreeSum.weightAB (t := t) N arr (2 * (M : ℤ) + 1))
      (Cslib.Algorithms.ThreeSum.weightBC N s' arr (2 * (M : ℤ) + 1))
      (Cslib.Algorithms.ThreeSum.weightAC N s' arr (2 * (M : ℤ) + 1)))
  refine WP.exists_execWithin ?_
  unfold unrestrictedConv3SumCode
  refine WP.seq (WP.of_spec (exec_conv3SumInitCode input W hadm) ?_)
  rintro u₃ ⟨hu3_mod, hu3_AB, hu3_reg, hu3_ans⟩
  wram_exec
  have hinit_loop : Ploop 0 (u₃.set cS 0) :=
    ⟨Nat.zero_le _, fun a ha => by
      simp only [Data.set_mem, Block.mem_footprint, Block.Owns] at ha ⊢
      exact Modifies.block_iff.mp hu3_mod a (by dsimp only [bAB, t, N] at ha ⊢; omega),
     by simpa only [Data.set_mem] using hu3_AB,
     hu3_reg.of_regs_ge44 fun i _ hS _ => by rw [Data.set_regs, Function.update_of_ne hS],
     by simp, by wram_simp [hu3_ans], by wram_simp [hu3_ans]; simp⟩
  refine WP.of_spec (ExecWithin.loop_count (index := cS) (limit := cTwoT) (N := 2 * t)
    (T := chanDomZeroTriangleSteps t + 64 * t * t + 40 * t + 56) Ploop
    (fun _ hs => hs.2.2.2.1.rTwoT)
    (fun st ⟨hs_le, hmod, hsAB, hsReg, hsS, hsans, hsiff⟩ hlt_s => by
      set s := st.regs cS
      have hst_in (q : ℕ) (hq : q < N) : st.mem (1 + q) = Signed.encode (arr q) := by
        rw [Modifies.block_iff.mp hmod _ (by dsimp only [bAB]; omega)]
        exact hinp_el q hq
      obtain ⟨y, hy_ex, hy_mod, hyReg, hyS, hyans, hyiff⟩ :=
        exec_conv3SumIter (W := W) (N := N) (t := t) (M := M) (s := s) (input := input) st
          (by omega) hst_in hM_bound hsAB hsReg rfl hsans hfit_val hfit_addr
      refine ⟨y, hy_ex, ⟨by omega, fun a ha => ?_, fun a b => ?_, hyReg, hyS, hyans, ?_⟩, hyS⟩
      · simp only [Block.mem_footprint, Block.Owns] at ha
        exact (Modifies.block_iff.mp hy_mod a (by dsimp only [bAB, d] at ha ⊢; omega)).trans
          (hmod a (by simp only [Block.mem_footprint, Block.Owns]; omega))
      · have hlt := fin_mul_add_lt a b
        rw [Modifies.block_iff.mp hy_mod _ (by dsimp only [bAB]; omega)]
        exact hsAB a b
      · rw [hyiff, hsiff]
        refine ⟨?_, ?_⟩
        · rintro (⟨s', hs', htr⟩ | htr)
          · exact ⟨s', by omega, htr⟩
          · exact ⟨s, by omega, htr⟩
        · rintro ⟨s', hs', htr⟩
          by_cases hse : s' = s
          · exact Or.inr (hse ▸ htr)
          · exact Or.inl ⟨s', by omega, htr⟩)
    (by wram_simp; exact Nat.zero_le _) hinit_loop) ?_
  rintro y ⟨⟨_, _, _, _, _, hyans, hyiff⟩, _⟩
  refine ⟨?_, hyans, ?_⟩
  · simp only [Data.set_regs, Function.update_self, Nat.sub_zero]
    dsimp only [unrestrictedConv3SumSteps, t, N]
    have h1 : 2 * (input.length.sqrt + 1) * (chanDomZeroTriangleSteps (input.length.sqrt + 1) +
        64 * (input.length.sqrt + 1) * (input.length.sqrt + 1) +
        40 * (input.length.sqrt + 1) + 56 + 2) ≤
        2 * (input.length.sqrt + 1) * (chanDomZeroTriangleSteps (input.length.sqrt + 1) +
        64 * (input.length.sqrt + 1) * (input.length.sqrt + 1) +
        40 * (input.length.sqrt + 1) + 60) := Nat.mul_le_mul_left _ (by omega)
    have hsq_ge : 12 * (input.length.sqrt + 1) * (input.length.sqrt + 1) ≤
        20 * (input.length.sqrt + 1) * (input.length.sqrt + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    omega
  · rw [hyiff]
    exact (Cslib.Algorithms.ThreeSum.convolution_iff_sqrt (Nat.cast_nonneg M)
      (fun i hi => by rw [Int.abs_eq_natAbs]; exact_mod_cast hM_bound i hi)).symm

/-- **Headline Theorem (Unrestricted Convolution-3SUM `DecidesInTime`):**
`unrestrictedConv3SumProgram` decides one-array Convolution-3SUM for arbitrary `W`-bit signed
integers (`|z| < 2^(W-6)`, `W ≥ max 8 (6 * Nat.clog 2 (n + 2))`) within
`unrestrictedConv3SumSteps input.length + 1` instructions. -/
theorem unrestrictedConv3SumProgram_decidesInTime :
    unrestrictedConv3SumProgram.DecidesInTime (fun _ (input : List ℤ) => input.map Signed.encode)
      {input | Cslib.Algorithms.ThreeSum.Convolution input.length (fun i => input.getD i 0)}
      (fun input _ => unrestrictedConv3SumSteps input.length + 1) conv3SumAdmissible := by
  intro input W hadm _
  obtain ⟨y, ⟨n, hn, he⟩, hans, hiff⟩ := exec_unrestrictedConv3SumCode input W hadm
  exact ⟨y.regs cAns, n + 1, he.executes cAns, by dsimp only; omega, by omega, hiff⟩

/-- **Headline Theorem (Unrestricted Convolution-3SUM `ComputesListInTime` / `ExecutesList`):**
`unrestrictedConv3SumListProgram` halts with `[0]` or `[1]` deciding `Convolution`. -/
theorem unrestrictedConv3SumListProgram_computesListInTime :
    unrestrictedConv3SumListProgram.ComputesListInTime
      (fun _ (input : List ℤ) => input.map Signed.encode)
      (fun input _ => unrestrictedConv3SumSteps input.length + 6) conv3SumAdmissible
      (fun input => by classical
        exact [if Cslib.Algorithms.ThreeSum.Convolution input.length (fun i => input.getD i 0)
          then 1 else 0]) := by
  apply Code.computesListInTime_program
  intro input W hadm _
  have hfit1 : Fits W 1 := by
    have h8 : 8 ≤ W := le_trans (le_max_left _ _) hadm.1
    have : 2 ^ 8 ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) h8
    unfold Fits
    omega
  classical
  refine execWithin_singleton_output (exec_unrestrictedConv3SumCode input W hadm)
    ?_ ?_ ?_ ?_ ?_ hfit1 <;> decide

/-- **Asymptotic Subquadratic Upper Bound for Unrestricted Convolution-3SUM
(`O(n^2 (log log n)^2 / log n)`):** -/
theorem unrestrictedConv3SumSteps_le_div_log :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 256 ≤ n →
      (unrestrictedConv3SumSteps n : ℝ) ≤
        C * (n : ℝ) ^ 2 * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 / Real.log ((n : ℝ) + 4) := by
  obtain ⟨C₀, hC₀, hchan⟩ := chanDomZeroTriangleSteps_le_div_log
  refine ⟨200 * (C₀ + 200), by positivity, fun n hn => ?_⟩
  set t := Nat.sqrt n + 1
  have hsq16 : 16 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have ht16 : 16 ≤ t := by omega
  have ht_le_2sqrt : (t : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity), sq]
      exact_mod_cast Nat.sqrt_le n
    have h2 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt (by cast_linarith)
    have ht_r : (t : ℝ) = (Nat.sqrt n : ℝ) + 1 := by simp [t]
    linarith
  have ht4_le : (t : ℝ) ^ 4 ≤ 16 * (n : ℝ) ^ 2 := by
    calc (t : ℝ) ^ 4 ≤ (2 * Real.sqrt (n : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) ht_le_2sqrt 4
      _ = 16 * ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 := by ring
      _ = 16 * (n : ℝ) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
  have hlog_ge : Real.log ((n : ℝ) + 4) / 2 ≤ Real.log ((t : ℝ) + 4) := by
    have h1 : n < t * t := Nat.lt_succ_sqrt n
    have hlog := Real.log_le_log (by positivity) (show (n : ℝ) + 4 ≤ ((t : ℝ) + 4) ^ 2 by
      cast_nlinarith)
    rw [Real.log_pow] at hlog
    cast_linarith
  have hlog_le : Real.log ((t : ℝ) + 4) ≤ Real.log ((n : ℝ) + 4) := by
    have htle : t ≤ n := by
      have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      have h1 : 16 * Nat.sqrt n ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul_right _ hsq16
      omega
    exact Real.log_le_log (by positivity) (by cast_linarith)
  obtain ⟨hlogn_pos, _, hlln_ge1, _⟩ := log_add_four_bounds (by omega : 16 ≤ n)
  obtain ⟨hlogt_pos, _, _, _⟩ := log_add_four_bounds ht16
  have hll_le : Real.log (Real.log ((t : ℝ) + 4) + 2) ≤ Real.log (Real.log ((n : ℝ) + 4) + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hstep_r : (unrestrictedConv3SumSteps n : ℝ) ≤
      2 * (t : ℝ) * (chanDomZeroTriangleSteps t : ℝ) + 200 * (t : ℝ) ^ 3 := by
    have hnat : unrestrictedConv3SumSteps n ≤
        2 * t * chanDomZeroTriangleSteps t + 200 * (t * t * t) := by
      have hu : unrestrictedConv3SumSteps n =
          2 * t * (chanDomZeroTriangleSteps t + 64 * t * t + 40 * t + 60) +
          20 * t * t + 20 * n + 20 * t + 100 := rfl
      have ht_sq : n ≤ t * t := le_of_lt (Nat.lt_succ_sqrt n)
      have h16t : 16 * t ≤ t * t := Nat.mul_le_mul_right t ht16
      have h16t2 : 16 * (t * t) ≤ t * t * t := by
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (t * t) ht16
      have hexp : 2 * t * (chanDomZeroTriangleSteps t + 64 * t * t + 40 * t + 60) =
          2 * t * chanDomZeroTriangleSteps t + 128 * (t * t * t) + 80 * (t * t) + 120 * t := by ring
      have h3 := Nat.mul_le_mul_left 72 h16t2
      have h4 : 20 * t * t = 20 * (t * t) := by ring
      omega
    have hcube : (t : ℝ) * (t : ℝ) * (t : ℝ) = (t : ℝ) ^ 3 := by ring
    have h1 : (unrestrictedConv3SumSteps n : ℝ) ≤
        ((2 * t * chanDomZeroTriangleSteps t + 200 * (t * t * t) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hcube] using h1
  set R := (n : ℝ) ^ 2 * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 / Real.log ((n : ℝ) + 4)
  have hpart1 : 2 * (t : ℝ) * (chanDomZeroTriangleSteps t : ℝ) ≤ 64 * C₀ * R := by
    calc 2 * (t : ℝ) * (chanDomZeroTriangleSteps t : ℝ)
        ≤ 2 * (t : ℝ) * (C₀ * (t : ℝ) ^ 3 * (Real.log (Real.log ((t : ℝ) + 4) + 2)) ^ 2 /
            Real.log ((t : ℝ) + 4)) :=
          mul_le_mul_of_nonneg_left (hchan t ht16) (by positivity)
      _ = 2 * C₀ * (t : ℝ) ^ 4 * (Real.log (Real.log ((t : ℝ) + 4) + 2)) ^ 2 /
            Real.log ((t : ℝ) + 4) := by ring
      _ ≤ 2 * C₀ * (16 * (n : ℝ) ^ 2) * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 /
            (Real.log ((n : ℝ) + 4) / 2) := by gcongr
      _ = 64 * C₀ * R := by dsimp only [R]; ring
  have hpart2 : 200 * (t : ℝ) ^ 3 ≤ 6400 * R := by
    have hlog_le_t : Real.log ((n : ℝ) + 4) ≤ 2 * (t : ℝ) := by
      have h3 : Real.log ((t : ℝ) + 4) = 2 * Real.log (Real.sqrt ((t : ℝ) + 4)) := by
        rw [Real.log_sqrt (by positivity)]; ring
      have h4 := Real.log_le_sub_one_of_pos
        (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (t : ℝ) + 4))
      have h5 : Real.sqrt ((t : ℝ) + 4) ≤ (t : ℝ) / 2 + 1 :=
        (Real.sqrt_le_left (by positivity)).mpr (by cast_nlinarith)
      linarith
    have hll_sq : (1 : ℝ) ≤ (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 := by nlinarith
    rw [show 6400 * R = 6400 * (n : ℝ) ^ 2 * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 /
        Real.log ((n : ℝ) + 4) by dsimp only [R]; ring, le_div_iff₀ hlogn_pos]
    calc 200 * (t : ℝ) ^ 3 * Real.log ((n : ℝ) + 4)
        ≤ 200 * (t : ℝ) ^ 3 * (2 * (t : ℝ)) := by gcongr
      _ = 400 * (t : ℝ) ^ 4 := by ring
      _ ≤ 6400 * (n : ℝ) ^ 2 := by linarith
      _ ≤ 6400 * (n : ℝ) ^ 2 * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 :=
          le_mul_of_one_le_right (by positivity) hll_sq
  have hR_nn : 0 ≤ R := by positivity
  calc (unrestrictedConv3SumSteps n : ℝ)
      ≤ (64 * C₀ + 6400) * R := by linarith
    _ ≤ (200 * C₀ + 40000) * R := by gcongr <;> linarith
    _ = 200 * (C₀ + 200) * (n : ℝ) ^ 2 * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 /
          Real.log ((n : ℝ) + 4) := by dsimp only [R]; ring

/-- **Subquadratic Limit (`o(n^2)`) for Unrestricted Convolution-3SUM:** -/
theorem tendsto_unrestrictedConv3SumSteps_div_sq_zero :
    Filter.Tendsto (fun n : ℕ => (unrestrictedConv3SumSteps n : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  exact tendsto_div_pow_zero_of_le_div_log (by decide) unrestrictedConv3SumSteps_le_div_log

/-- **Headline Theorem (Uniform Subquadratic `UniformDecidableInO` for Unrestricted
  Convolution-3SUM):**
Unrestricted `W`-bit signed Convolution-3SUM is uniformly decidable on `Basis.standard` in
`O(n^2 (log log n)^2 / log n)` instructions. -/
theorem uniformDecidableInO_unrestrictedConv3Sum :
    UniformDecidableInO .standard
      {input : List ℤ | Cslib.Algorithms.ThreeSum.Convolution input.length (fun i => input.getD i
        0)}
      (fun _ input => input.map Signed.encode) List.length
      (fun n _ => ⌈(n : ℝ) ^ 2 * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 /
        Real.log ((n : ℝ) + 4)⌉₊)
      conv3SumAdmissible := by
  obtain ⟨C, hC, hbound⟩ := unrestrictedConv3SumSteps_le_div_log
  refine ⟨fun input _ => unrestrictedConv3SumSteps input.length + 1,
    ⟨52, unrestrictedConv3SumProgram, unrestrictedConv3SumProgram_decidesInTime,
      inputAdmissible_conv3Sum⟩,
    ⌈C + 1⌉₊, 256, Nat.ceil_pos.mpr (by linarith), fun input _ hn _ => ?_⟩
  exact steps_add_one_le_ceil_mul hC (by omega) le_rfl (hbound input.length hn)

end Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad
