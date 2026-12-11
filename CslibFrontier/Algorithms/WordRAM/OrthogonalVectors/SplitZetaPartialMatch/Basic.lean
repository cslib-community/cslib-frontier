/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Tactic.Fits
import Mathlib.Tactic.Ring

/-!
# Canonical Partial Match, `OV` Embedding Definitions, and Flat Word-RAM Encodings

Defines the canonical batch wildcard `PartialMatch` decision and per-query counting problems, the
`2d`-coordinate embedding `pmToOV` into `Cslib.Complexity.OV`, and the flat Word-RAM layouts and
width envelopes for both split-ternary-zeta `#PartialMatch` and binary Yates `#OV`.

## Main definitions

* `Cslib.Algorithms.WordRAM.OrthogonalVectors.WildcardSym`, `encWildcardSym`,
  `encWildcardQueries`: ternary query alphabet `{0, 1, ⋆}` and its 2-bit framed encodings.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.MatchesWildcard`: coordinatewise wildcard matching
  on potentially ragged `List Bool` and `List WildcardSym` inputs.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.PartialMatchInstance`, `encPartialMatchInstance`,
  `PartialMatch`, `sharpPartialMatch`, `sharpOV`: canonical decision and per-query counting
  formulations.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.pmDataDim`, `pmEffectiveDim`, `pmEmbedPoint`,
  `pmEmbedQuery`, `pmToOV`: dimension-doubling reduction from `PartialMatch` to `OV`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.PartialMatchInstance.encodeFlat`,
  `PartialMatchInstance.wordBound`, `PartialMatchInstance.FitsWidth`: parameterized flat Word-RAM
  layout and word-size admissibility.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.PartialMatchInstance.optimalSplitDim`,
  `PartialMatchInstance.encodeAutoFlat`, `PartialMatchInstance.autoWordBound`,
  `PartialMatchInstance.AutoFitsWidth`: autonomous split selection
  `min (pmEffectiveDim I) ⌊log_3 (max 1 |queries|)⌋` and its flat Word-RAM layout.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.encodeOVFlat`, `ovZetaWordBound`, `OVFitsWidth`:
  flat Word-RAM layout and word-size admissibility for `#OV`.

## Main results

* `Cslib.Algorithms.WordRAM.OrthogonalVectors.PartialMatchInstance.length_encodeFlat`,
  `PartialMatchInstance.length_encodeAutoFlat`, `length_encodeOVFlat`: `@[simp]` length normal
  forms for the three flat Word-RAM encodings.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.PartialMatchInstance.inputFits`,
  `PartialMatchInstance.autoInputFits`, `ovInputFits`: width admissibility implies `InputFits`.

## Implementation notes

* **Ragged-vector convention:** missing database coordinates default to `false` (`x.getD k false`),
  while missing query coordinates default to `.star` (`u.getD k .star`), so instances need not
  pre-pad every vector to `dim`.
* **`pmDataDim` vs. `pmEffectiveDim`:** because `I.dim` is binary-encoded in
  `encPartialMatchInstance`, the streaming Turing-machine reduction `pmToOV` expands vectors to the
  data-intrinsic dimension `pmDataDim I` (avoiding unary blowup in `I.dim`), whereas the flat
  Word-RAM encodings pad to `pmEffectiveDim I = max I.dim (pmDataDim I)`.
* **Length normal forms:** `length_encodeFlat`, `length_encodeAutoFlat`, and `length_encodeOVFlat`
  are `@[simp]` lemmas so downstream Word-RAM layout proofs avoid repeating `List.flatMap` length
  expansions.
-/

public section

namespace Cslib.Algorithms.WordRAM.OrthogonalVectors

open Cslib.Complexity Cslib.WordRAM Turing.MultiTapeTM

/-! ## 1. Wildcard alphabet, `PartialMatch`, `#PartialMatch`, and `#OV` -/

/-- Alphabet `{0, 1, ⋆}` for partial-match query coordinates. -/
inductive WildcardSym : Type where
  /-- Exact zero bit requirement (`x_i = false`). -/
  | zero : WildcardSym
  /-- Exact one bit requirement (`x_i = true`). -/
  | one : WildcardSym
  /-- Unconstrained wildcard (`⋆`). -/
  | star : WildcardSym
  deriving DecidableEq, Repr

instance : Finite WildcardSym :=
  Finite.of_injective (fun | .zero => (0 : Fin 3) | .one => 1 | .star => 2) fun a b h => by
    cases a <;> cases b <;> simp at h <;> rfl

/-- Encoding of `WildcardSym` as 2-bit words (`0 ↦ [false, false]`, `1 ↦ [true, false]`,
`⋆ ↦ [false, true]`). -/
@[expose] def encWildcardSym : WildcardSym ↪ List Bool where
  toFun
    | .zero => [false, false]
    | .one => [true, false]
    | .star => [false, true]
  inj' a b h := by cases a <;> cases b <;> simp at h <;> rfl

/-- Framed list of wildcard query vectors, where each query is a framed list of 2-bit
`WildcardSym` codes. -/
abbrev encWildcardQueries : List (List WildcardSym) ↪ List Bool :=
  encList (encList encWildcardSym)

/-- Coordinatewise wildcard match: missing database bits default to `false`, and coordinates at or
beyond `u.length` are unconstrained (`⋆`). -/
@[expose] def MatchesWildcard (x : List Bool) (u : List WildcardSym) : Prop :=
  ∀ i < u.length, match u.getD i .star with
    | .zero => x.getD i false = false
    | .one => x.getD i false = true
    | .star => True

instance (x : List Bool) (u : List WildcardSym) : Decidable (MatchesWildcard x u) :=
  @Nat.decidableBallLT u.length _ fun i _ =>
    match u.getD i .star with
    | .zero => inferInstance
    | .one => inferInstance
    | .star => inferInstance

/-- Batch Partial-Match problem instance with declared ambient dimension `dim`, database bit
vectors `db`, and wildcard query strings `queries`. -/
structure PartialMatchInstance where
  /-- Declared ambient coordinate dimension (encoded in binary in `encPartialMatchInstance`). -/
  dim : ℕ
  /-- Database bit vectors (missing trailing coordinates default to `false`). -/
  db : List (List Bool)
  /-- Query wildcard strings (missing trailing coordinates default to `.star`). -/
  queries : List (List WildcardSym)
  deriving DecidableEq, Repr

/-- Binary-header framed tuple encoding of `PartialMatchInstance`: `dim` as binary `encNat`,
`db` as `encList encBits`, and `queries` as `encWildcardQueries`. -/
enc_structure encPartialMatchInstance : PartialMatchInstance where
  dim : encNat,
  db : (encList encBits),
  queries : encWildcardQueries

/-- Canonical decision language `PartialMatch`: at least one query matches a database vector. -/
@[expose] def PartialMatch : Set PartialMatchInstance :=
  {I | ∃ x ∈ I.db, ∃ u ∈ I.queries, MatchesWildcard x u}

instance : DecidablePred (· ∈ PartialMatch) := fun I =>
  decidable_of_iff (∃ x ∈ I.db, ∃ u ∈ I.queries, MatchesWildcard x u) Iff.rfl

/-- Exact per-query match counts `[#{x ∈ I.db | MatchesWildcard x u} | u ← I.queries]`. -/
@[expose] def sharpPartialMatch (I : PartialMatchInstance) : List ℕ :=
  I.queries.map fun u => I.db.countP fun x => decide (MatchesWildcard x u)

/-- Exact per-query orthogonal-vector counts on canonical `(A, B)`. -/
@[expose] def sharpOV (p : List (List Bool) × List (List Bool)) : List ℕ :=
  p.snd.map fun b => p.fst.countP fun a => decide (OV.Orthogonal a b)

/-! ## 2. Dimension-doubling reduction `pmToOV : PartialMatch → OV` -/

/-- Data-intrinsic coordinate dimension of `I`: maximum vector length across `I.db` and
`I.queries`. -/
@[expose] def pmDataDim (I : PartialMatchInstance) : ℕ :=
  max (listMax List.length I.db) (listMax List.length I.queries)

/-- Effective ambient dimension of `I`: `max I.dim (pmDataDim I)`. -/
@[expose] def pmEffectiveDim (I : PartialMatchInstance) : ℕ :=
  max I.dim (pmDataDim I)

/-- Embed a database bit vector `x` into `2 * d` bits via `k ↦ [!x_k, x_k]`. -/
@[expose] def pmEmbedPoint (d : ℕ) (x : List Bool) : List Bool :=
  (List.range d).flatMap fun k => [!x.getD k false, x.getD k false]

/-- Embed a wildcard query `u` into `2 * d` bits via `0 ↦ [0, 1]`, `1 ↦ [1, 0]`, `⋆ ↦ [0, 0]`. -/
@[expose] def pmEmbedQuery (d : ℕ) (u : List WildcardSym) : List Bool :=
  (List.range d).flatMap fun k =>
    match u.getD k .star with
    | .zero => [false, true]
    | .one => [true, false]
    | .star => [false, false]

/-- Dimension-doubling reduction `PartialMatch(n, d) → OV(n, 2d)` using data dimension
`d = pmDataDim I`. -/
@[expose] def pmToOV (I : PartialMatchInstance) : List (List Bool) × List (List Bool) :=
  let d := pmDataDim I
  (I.db.map (pmEmbedPoint d), I.queries.map (pmEmbedQuery d))

/-! ## 3. Flat Word-RAM encodings and width admissibility -/

/-- Flat Word-RAM encoding `[d, d₁, |db|, |queries|] ++ flat(db) ++ flat(queries)` with
`d = pmEffectiveDim I` and caller-supplied split threshold `d₁ = min splitDim d`. -/
@[expose] def PartialMatchInstance.encodeFlat (I : PartialMatchInstance) (splitDim : ℕ) : List ℕ :=
  let d := pmEffectiveDim I
  let d1 := min splitDim d
  [d, d1, I.db.length, I.queries.length] ++
    (I.db.flatMap fun x => (List.range d).map fun k => (x.getD k false).toNat) ++
    (I.queries.flatMap fun u => (List.range d).map fun k =>
      match u.getD k .star with | .zero => 0 | .one => 1 | .star => 2)

/-- Word-size envelope covering the `3 ^ d₁ * 2 ^ (d - d₁)` split-zeta table, suffix buffer,
input/output buffers, and intermediate counts at split threshold `splitDim`. -/
@[expose] def PartialMatchInstance.wordBound (I : PartialMatchInstance) (splitDim : ℕ) : ℕ :=
  let d := pmEffectiveDim I
  let d1 := min splitDim d
  8 * (3 ^ d1 * 2 ^ (d - d1) + (I.db.length + I.queries.length + 1) * (d + 2) + 32)

/-- Width admissibility predicate for parameterized `SplitZetaPartialMatch`. -/
abbrev PartialMatchInstance.FitsWidth (I : PartialMatchInstance) (splitDim w : ℕ) : Prop :=
  Fits w (I.wordBound splitDim)

/-- Optimal split coordinate count `min (pmEffectiveDim I) (Nat.log 3 (max 1 I.queries.length))`
balancing the `3 ^ d₁ * 2 ^ (d - d₁)` table against `q * 2 ^ (d - d₁)` query completions. -/
@[expose] def PartialMatchInstance.optimalSplitDim (I : PartialMatchInstance) : ℕ :=
  min (pmEffectiveDim I) (Nat.log 3 (max 1 I.queries.length))

/-- Autonomous flat Word-RAM encoding `[d, |db|, |queries|] ++ flat(db) ++ flat(queries)` requiring
no caller-supplied split parameter. -/
@[expose] def PartialMatchInstance.encodeAutoFlat (I : PartialMatchInstance) : List ℕ :=
  let d := pmEffectiveDim I
  [d, I.db.length, I.queries.length] ++
    (I.db.flatMap fun x => (List.range d).map fun k => (x.getD k false).toNat) ++
    (I.queries.flatMap fun u => (List.range d).map fun k =>
      match u.getD k .star with | .zero => 0 | .one => 1 | .star => 2)

/-- Word-size envelope at the automatically selected split `I.optimalSplitDim`. -/
@[expose] def PartialMatchInstance.autoWordBound (I : PartialMatchInstance) : ℕ :=
  let d := pmEffectiveDim I
  let d1 := I.optimalSplitDim
  8 * (3 ^ d1 * 2 ^ (d - d1) + (I.db.length + I.queries.length + 1) * (d + 2) + 32)

/-- Width admissibility predicate for autonomous `SplitZetaPartialMatch`. -/
abbrev PartialMatchInstance.AutoFitsWidth (I : PartialMatchInstance) (w : ℕ) : Prop :=
  Fits w I.autoWordBound

/-- Flat Word-RAM encoding `[d, |A|, |B|] ++ flat(A) ++ flat(B)` for `#OV` (`d = OV.dim p`). -/
@[expose] def encodeOVFlat (p : List (List Bool) × List (List Bool)) : List ℕ :=
  let d := OV.dim p
  [d, p.fst.length, p.snd.length] ++
    (p.fst.flatMap fun a => (List.range d).map fun k => (a.getD k false).toNat) ++
    (p.snd.flatMap fun b => (List.range d).map fun k => (b.getD k false).toNat)

/-- Word-size envelope for native Yates `#OV` on `p`. -/
@[expose] def ovZetaWordBound (p : List (List Bool) × List (List Bool)) : ℕ :=
  8 * (2 ^ OV.dim p + (p.fst.length + p.snd.length + 1) * (OV.dim p + 2) + 32)

/-- Width admissibility predicate for native Yates `#OV`. -/
abbrev OVFitsWidth (p : List (List Bool) × List (List Bool)) (w : ℕ) : Prop :=
  Fits w (ovZetaWordBound p)

section FlatEncodings

/-- Length of the parameterized flat Partial-Match encoding `I.encodeFlat splitDim`. -/
@[simp] theorem PartialMatchInstance.length_encodeFlat (I : PartialMatchInstance) (splitDim : ℕ) :
    (I.encodeFlat splitDim).length = 4 + (I.db.length + I.queries.length) * pmEffectiveDim I := by
  simp only [PartialMatchInstance.encodeFlat, List.length_append, List.length_cons,
    List.length_nil, List.length_flatMap, List.length_map, List.length_range, List.map_const',
    List.sum_replicate, smul_eq_mul]
  ring

/-- Length of the autonomous flat Partial-Match encoding `I.encodeAutoFlat`. -/
@[simp] theorem PartialMatchInstance.length_encodeAutoFlat (I : PartialMatchInstance) :
    I.encodeAutoFlat.length = 3 + (I.db.length + I.queries.length) * pmEffectiveDim I := by
  simp only [PartialMatchInstance.encodeAutoFlat, List.length_append, List.length_cons,
    List.length_nil, List.length_flatMap, List.length_map, List.length_range, List.map_const',
    List.sum_replicate, smul_eq_mul]
  ring

/-- Length of the flat `#OV` encoding `encodeOVFlat p`. -/
@[simp] theorem length_encodeOVFlat (p : List (List Bool) × List (List Bool)) :
    (encodeOVFlat p).length = 3 + (p.fst.length + p.snd.length) * OV.dim p := by
  simp only [encodeOVFlat, List.length_append, List.length_cons, List.length_nil,
    List.length_flatMap, List.length_map, List.length_range, List.map_const', List.sum_replicate,
    smul_eq_mul]
  ring

private theorem inputFits_flatEncoding {α β : Type*} {w table d : ℕ}
    (hdr : List ℕ) (xs : List α) (ys : List β) (fx : α → ℕ → ℕ) (fy : β → ℕ → ℕ)
    (hfit : Fits w (8 * (table + (xs.length + ys.length + 1) * (d + 2) + 32)))
    (hlen : hdr.length ≤ 4) (hhdr : ∀ v ∈ hdr, v ≤ d + xs.length + ys.length)
    (hfx : ∀ a k, fx a k ≤ 2) (hfy : ∀ b k, fy b k ≤ 2) :
    InputFits w (hdr ++ (xs.flatMap fun a => (List.range d).map (fx a)) ++
      (ys.flatMap fun b => (List.range d).map (fy b))) := by
  refine ⟨hfit.of_le ?_, fun v hv => ?_⟩
  · simp only [List.length_append, List.length_flatMap, List.length_map, List.length_range,
      List.map_const', List.sum_replicate, smul_eq_mul]
    have hmul : (xs.length + ys.length + 1) * (d + 2) =
        xs.length * d + ys.length * d + 2 * xs.length + 2 * ys.length + d + 2 := by ring
    omega
  · simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hv
    rcases hv with (hv | ⟨a, _, k, _, rfl⟩) | ⟨b, _, k, _, rfl⟩
    · exact hfit.of_le (by
        have h1 := hhdr v hv
        have hmul : (xs.length + ys.length + 1) * (d + 2) =
            xs.length * d + ys.length * d + 2 * xs.length + 2 * ys.length + d + 2 := by ring
        omega)
    · fits [hfx a k]
    · fits [hfy b k]

/-- Every width satisfying `I.FitsWidth splitDim w` admits `I.encodeFlat splitDim`. -/
theorem PartialMatchInstance.inputFits (I : PartialMatchInstance) (splitDim : ℕ) {w : ℕ}
    (hfit : I.FitsWidth splitDim w) : InputFits w (I.encodeFlat splitDim) :=
  inputFits_flatEncoding _ I.db I.queries _ _ hfit (by simp)
    (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      have hmin : min splitDim (pmEffectiveDim I) ≤ pmEffectiveDim I := min_le_right _ _
      rcases hv with rfl | rfl | rfl | rfl <;> omega)
    (fun a k => by cases a.getD k false <;> decide)
    (fun u k => by cases u.getD k .star <;> decide)

/-- Every width satisfying `I.AutoFitsWidth w` admits `I.encodeAutoFlat`. -/
theorem PartialMatchInstance.autoInputFits (I : PartialMatchInstance) {w : ℕ}
    (hfit : I.AutoFitsWidth w) : InputFits w I.encodeAutoFlat :=
  inputFits_flatEncoding _ I.db I.queries _ _ hfit (by simp)
    (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> omega)
    (fun a k => by cases a.getD k false <;> decide)
    (fun u k => by cases u.getD k .star <;> decide)

/-- Every width satisfying `OVFitsWidth p w` admits `encodeOVFlat p`. -/
theorem ovInputFits (p : List (List Bool) × List (List Bool)) {w : ℕ}
    (hfit : OVFitsWidth p w) : InputFits w (encodeOVFlat p) :=
  inputFits_flatEncoding _ p.fst p.snd _ _ hfit (by simp)
    (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> omega)
    (fun a k => by cases a.getD k false <;> decide)
    (fun b k => by cases b.getD k false <;> decide)

end FlatEncodings

end Cslib.Algorithms.WordRAM.OrthogonalVectors
