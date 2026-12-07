/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.WordRAM.ListOutput
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Computability.WordRAM.Realization.Structure
import CslibFrontier.DataStructure.StateTransition
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.Realize
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Partial Match, `OV` Dimension-Doubling Bridge, and Native Split-Zeta Word-RAM Solvers

Defines the canonical batch wildcard `PartialMatch` decision and counting problems, proves the
quasilinear-time dimension-doubling reduction `pmToOV` into `Cslib.Complexity.OV`, and constructs
width-blind deterministic `Basis.standard` Word-RAM programs (`¬prog.ReadsWidth`, `prog.IsRandFree`,
`Program.ComputesListInTime`, zero `TimeM`) together with explicit subquadratic running-time bounds
on moderate logarithmic dimensions:

1. **Dimension-doubling `PartialMatch → OV` bridge (`pmToOV`):** maps each database vector
   `x ∈ {0, 1}^d` to `pmEmbedPoint d x ∈ {0, 1}^{2d}` (`k ↦ [!x_k, x_k]`) and each wildcard query
   `u ∈ {0, 1, ⋆}^d` to `pmEmbedQuery d u ∈ {0, 1}^{2d}`, preserving both exact per-query counts
   (`sharpPartialMatch_eq_sharpOV_pmToOV`) and decision membership (`pmToOV_mem_OV_iff`), with
   single-pass `MultiTapeTM` streaming complexity `O(|enc| + (|db| + |queries| + 1) · (d + 1)^e)`
   (`exists_computableInO_pmToOV`).
2. **Native `Basis.standard` Word-RAM `#OV` solver (`exists_sharpOV_zeta_program`):** scatters
   database vectors into a `2 ^ d` frequency array, executes `d` binary Yates zeta passes
   ([BjorklundHusfeldtKoivisto2009], [Williams2014]), and looks up bitwise complements in
   `O(n(d + 1) + (d + 1) 2^d + q(d + 1))` instructions — strictly subquadratic
   `O(N^{max 1 c} log N)` for every `d ≤ c log_2 N` with `c < 2` (`sharpOV_zeta_time_le_rpow`).
3. **Native `Basis.standard` Word-RAM split-ternary-zeta `#PartialMatch` solvers
   (`exists_sharpPartialMatch_splitZeta_program`, `exists_sharpPartialMatch_subquad_program`):**
   splits `[d] = [0..d₁-1] ⊔ [d₁..d-1]`, builds a mixed-radix table of size
   `3 ^ d₁ * 2 ^ (d - d₁)`, executes `d₁` ternary wildcard passes, and answers each query by
   expanding its right half into at most `2 ^ (d - d₁)` matching suffixes in
   `O(n(d + 1) + (d₁ + 1) · 3^{d₁} 2^{d - d₁} + q(d + 2^{d - d₁} + 1))` instructions. Selecting
   `d₁ = min d ⌊log_3 (max 1 q)⌋` on-chip achieves `O((d + 2) · N ^ max 1 (1 + c - log_3 2))`
   instructions (`splitZeta_optimal_time_le_rpow`), strictly subquadratic (`< 2`) for every
   `c < log_3 6 ≈ 1.63093` (`splitZeta_exponent_lt_two`).

## Main definitions

* `Cslib.Algorithms.WordRAM.OrthogonalVectors.WildcardSym`, `encWildcardSym`, `encWildcardQueries`:
  ternary query alphabet `{0, 1, ⋆}` and its 2-bit framed encodings.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.MatchesWildcard`: coordinatewise wildcard matching on
  potentially ragged `List Bool` and `List WildcardSym` inputs.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.PartialMatchInstance`, `encPartialMatchInstance`,
  `PartialMatch`, `sharpPartialMatch`, `sharpOV`: canonical decision and per-query counting
  formulations.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.pmDataDim`, `pmEffectiveDim`, `pmEmbedPoint`,
  `pmEmbedQuery`, `pmToOV`: dimension-doubling reduction from `PartialMatch` to `OV`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.PartialMatchInstance.encodeFlat`,
  `PartialMatchInstance.wordBound`, `PartialMatchInstance.FitsWidth`: flat Word-RAM layout and
  word-size admissibility for caller-specified `splitDim`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.PartialMatchInstance.optimalSplitDim`,
  `PartialMatchInstance.encodeAutoFlat`, `PartialMatchInstance.autoWordBound`,
  `PartialMatchInstance.AutoFitsWidth`: autonomous split selection `min d ⌊log_3 (max 1 q)⌋` and
  its flat Word-RAM layout.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.encodeOVFlat`, `ovZetaWordBound`, `OVFitsWidth`:
  flat Word-RAM layout and word-size admissibility for `#OV`.

## Main results

* `Cslib.Algorithms.WordRAM.OrthogonalVectors.orthogonal_pmEmbed_iff`,
  `sharpPartialMatch_eq_sharpOV_pmToOV`, `pmToOV_mem_OV_iff`, `dim_pmToOV_le`: exactness and
  dimension bound of `pmToOV`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_computableInO_pmToOV`: single-pass streaming
  `MultiTapeTM` bound for `pmToOV`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.PartialMatchInstance.inputFits`,
  `PartialMatchInstance.autoInputFits`, `ovInputFits`: `FitsWidth` implies `InputFits`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_sharpPartialMatch_splitZeta_program`:
  width-blind deterministic `Program .standard` computing `sharpPartialMatch` on `encodeFlat`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_sharpPartialMatch_subquad_program`:
  autonomous width-blind deterministic `Program .standard` computing `sharpPartialMatch` on
  `encodeAutoFlat` with on-chip optimal split selection.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.splitZeta_optimal_time_le_rpow`,
  `splitZeta_exponent_lt_two`: explicit `O((d + 2) · N ^ max 1 (1 + c - log_3 2))` subquadratic
  bound for `c < log_3 6`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_sharpOV_zeta_program`,
  `sharpOV_zeta_time_le_rpow`: width-blind deterministic `Program .standard` computing `sharpOV` in
  `O(n(d + 1) + (d + 1) 2^d + q(d + 1))` instructions, subquadratic for `c < 2`.

## References

* [A. Björklund, T. Husfeldt, M. Koivisto, *Set Partitioning via
  Inclusion–Exclusion*][BjorklundHusfeldtKoivisto2009]
* [T. M. Chan, R. Williams, *Deterministic APSP, Orthogonal Vectors, and More: Quickly
  Derandomizing Razborov–Smolensky*][ChanWilliams2016]
* [R. Williams, *A new algorithm for optimal 2-constraint satisfaction and its
  implications*][Williams2005]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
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
  Finite.of_injective (fun | .zero => (0 : Fin 3) | .one => 1 | .star => 2)
    (by intro a b h; cases a <;> cases b <;> simp at h <;> rfl)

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

/-- Batch Partial-Match problem instance with declared ambient dimension `dim` and split threshold
`splitDim` for parameterized split-zeta execution. -/
structure PartialMatchInstance where
  /-- Declared ambient coordinate dimension (encoded in binary in `encPartialMatchInstance`). -/
  dim : ℕ
  /-- Number of leading coordinates processed via ternary wildcard passes (`splitDim`). -/
  splitDim : ℕ
  /-- Database bit vectors (`missing` trailing coordinates default to `false`). -/
  db : List (List Bool)
  /-- Query wildcard strings (`missing` trailing coordinates default to `.star`). -/
  queries : List (List WildcardSym)
  deriving DecidableEq, Repr

/-- Binary-header framed tuple encoding of `PartialMatchInstance`: `dim` and `splitDim` as binary
`encNat` fields, `db` as `encList encBits`, and `queries` as `encWildcardQueries`. -/
enc_structure encPartialMatchInstance : PartialMatchInstance where
  dim : encNat,
  splitDim : encNat,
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

private theorem length_pmEmbedPoint (d : ℕ) (x : List Bool) :
    (pmEmbedPoint d x).length = 2 * d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [pmEmbedPoint, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
    rw [ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
      List.length_nil]
    omega

private theorem length_pmEmbedQuery (d : ℕ) (u : List WildcardSym) :
    (pmEmbedQuery d u).length = 2 * d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    unfold pmEmbedQuery at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    cases hs : u.getD d .star <;>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hs, List.length_cons,
        List.length_nil] <;> omega

private theorem orthogonal_append_iff {a₁ a₂ b₁ b₂ : List Bool} (hlen : a₁.length = b₁.length) :
    OV.Orthogonal (a₁ ++ a₂) (b₁ ++ b₂) ↔ OV.Orthogonal a₁ b₁ ∧ OV.Orthogonal a₂ b₂ := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rcases lt_or_ge i a₁.length with hi | hi
      · have hbi : i < b₁.length := hlen ▸ hi
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
          List.getElem?_append_left hbi] using h i
      · left
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
    · have hj := h (a₁.length + j)
      have ha : (a₁ ++ a₂).getD (a₁.length + j) false = a₂.getD j false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]
      have hb : (b₁ ++ b₂).getD (a₁.length + j) false = b₂.getD j false := by
        rw [hlen]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]
      rwa [ha, hb] at hj
  · rintro ⟨h₁, h₂⟩ i
    rcases lt_or_ge i a₁.length with hi | hi
    · have hbi : i < b₁.length := hlen ▸ hi
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
        List.getElem?_append_left hbi] using h₁ i
    · have ha : (a₁ ++ a₂).getD i false = a₂.getD (i - a₁.length) false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]
      have hb : (b₁ ++ b₂).getD i false = b₂.getD (i - a₁.length) false := by
        have hbi : b₁.length ≤ i := hlen ▸ hi
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hbi, hlen]
      rw [ha, hb]
      exact h₂ (i - a₁.length)

private theorem orthogonal_pair_iff (b : Bool) (s : WildcardSym) :
    OV.Orthogonal [!b, b]
      (match s with | .zero => [false, true] | .one => [true, false] | .star => [false, false]) ↔
      (match s with | .zero => b = false | .one => b = true | .star => True) := by
  cases b <;> cases s <;> decide

/-- **Pointwise exactness of the `2d`-coordinate embedding.** Whenever `u.length ≤ d`, the embedded
vectors `pmEmbedPoint d x` and `pmEmbedQuery d u` are orthogonal iff `MatchesWildcard x u`. -/
theorem orthogonal_pmEmbed_iff {d : ℕ} {x : List Bool} {u : List WildcardSym}
    (hu : u.length ≤ d) :
    OV.Orthogonal (pmEmbedPoint d x) (pmEmbedQuery d u) ↔ MatchesWildcard x u := by
  induction d generalizing u with
  | zero =>
    have hu0 : u.length = 0 := Nat.eq_zero_of_le_zero hu
    simp [pmEmbedPoint, pmEmbedQuery, MatchesWildcard, OV.Orthogonal, hu0]
  | succ d ih =>
    have hp : pmEmbedPoint (d + 1) x = pmEmbedPoint d x ++ [!x.getD d false, x.getD d false] := by
      simp [pmEmbedPoint, List.range_succ]
    have hq : pmEmbedQuery (d + 1) u = pmEmbedQuery d u ++
        (match u.getD d .star with
          | .zero => [false, true] | .one => [true, false] | .star => [false, false]) := by
      unfold pmEmbedQuery
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      rfl
    rw [hp, hq, orthogonal_append_iff
      ((length_pmEmbedPoint d x).trans (length_pmEmbedQuery d u).symm), orthogonal_pair_iff]
    rcases lt_or_ge d u.length with hlt | hge
    · have hm : MatchesWildcard x u ↔
          (∀ i < d, match u.getD i .star with
            | .zero => x.getD i false = false
            | .one => x.getD i false = true
            | .star => True) ∧
          (match u.getD d .star with
            | .zero => x.getD d false = false
            | .one => x.getD d false = true
            | .star => True) := by
        unfold MatchesWildcard
        constructor
        · intro h
          exact ⟨fun i hi => h i (lt_trans hi hlt), h d hlt⟩
        · rintro ⟨hpre, hd_eq⟩ i hi
          rcases lt_trichotomy i d with hid | rfl | hdi
          · exact hpre i hid
          · exact hd_eq
          · omega
      have ih' : OV.Orthogonal (pmEmbedPoint d x) (pmEmbedQuery d u) ↔
          ∀ i < d, match u.getD i .star with
            | .zero => x.getD i false = false
            | .one => x.getD i false = true
            | .star => True := by
        have htake_len : (u.take d).length ≤ d := List.length_take_le d u
        have hq_eq : pmEmbedQuery d u = pmEmbedQuery d (u.take d) := by
          unfold pmEmbedQuery
          refine List.flatMap_congr fun k hk => ?_
          have hk' : k < d := List.mem_range.mp hk
          have hget : (u.take d).getD k .star = u.getD k .star := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_take_of_lt hk']
          rw [hget]
        rw [hq_eq, ih htake_len]
        unfold MatchesWildcard
        have hlen_eq : (u.take d).length = d := List.length_take_of_le hlt.le
        rw [hlen_eq]
        refine forall₂_congr fun i hi => ?_
        have hget : (u.take d).getD i .star = u.getD i .star := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
        rw [hget]
        rfl
      rw [hm, ih']
    · have hget_star : u.getD d .star = .star := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
      rw [hget_star, and_true]
      exact ih hge

/-- **Exactness of `pmToOV` for per-query counting (`#PartialMatch = #OV ∘ pmToOV`).** -/
theorem sharpPartialMatch_eq_sharpOV_pmToOV (I : PartialMatchInstance) :
    sharpPartialMatch I = sharpOV (pmToOV I) := by
  simp only [sharpPartialMatch, sharpOV, pmToOV, List.map_map]
  refine List.map_congr_left fun u hu => ?_
  dsimp only [Function.comp_apply]
  have hu_le : u.length ≤ pmDataDim I :=
    (le_listMax (f := List.length) hu).trans (le_max_right _ _)
  rw [List.countP_map]
  refine List.countP_congr fun x _ => ?_
  dsimp only [Function.comp_apply]
  simp only [decide_eq_true_eq]
  exact (orthogonal_pmEmbed_iff hu_le).symm

/-- **Exactness of `pmToOV` for decision membership (`pmToOV I ∈ OV ↔ I ∈ PartialMatch`).** -/
theorem pmToOV_mem_OV_iff (I : PartialMatchInstance) :
    pmToOV I ∈ OV ↔ I ∈ PartialMatch := by
  simp only [OV, PartialMatch, pmToOV, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨u, hu, rfl⟩, horth⟩
    have hu_le : u.length ≤ pmDataDim I :=
      (le_listMax (f := List.length) hu).trans (le_max_right _ _)
    exact ⟨x, hx, u, hu, (orthogonal_pmEmbed_iff hu_le).mp horth⟩
  · rintro ⟨x, hx, u, hu, hm⟩
    have hu_le : u.length ≤ pmDataDim I :=
      (le_listMax (f := List.length) hu).trans (le_max_right _ _)
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨u, hu, rfl⟩, (orthogonal_pmEmbed_iff hu_le).mpr hm⟩

/-- **Dimension bound for `pmToOV`:** `OV.dim (pmToOV I) ≤ 2 * pmEffectiveDim I`. -/
theorem dim_pmToOV_le (I : PartialMatchInstance) :
    OV.dim (pmToOV I) ≤ 2 * pmEffectiveDim I := by
  refine listMax_le fun v hv => ?_
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
    rw [length_pmEmbedPoint]
    exact Nat.mul_le_mul_left 2 (le_max_right _ _)
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    rw [length_pmEmbedQuery]
    exact Nat.mul_le_mul_left 2 (le_max_right _ _)

private theorem foldl_max_eq_max_listMax {α : Type*} (f : α → ℕ) (l : List α) (s : ℕ) :
    l.foldl (fun m a => max m (f a)) s = max s (listMax f l) := by
  induction l generalizing s with
  | nil =>
    simp [listMax]
  | cons _ t ih =>
    simp only [List.foldl_cons, listMax, List.map_cons, List.foldr_cons]
    rw [ih, ← max_assoc]
    rfl

private theorem listMax_take_le {α : Type*} (f : α → ℕ) (l : List α) (j : ℕ) :
    listMax f (l.take j) ≤ listMax f l :=
  listMax_le fun _ ha => le_listMax (List.mem_of_mem_take ha)

private theorem length_encWildcardSym (s : WildcardSym) : (encWildcardSym s).length = 2 := by
  cases s <;> rfl

private theorem length_encList_encWildcardSym (u : List WildcardSym) :
    (encList encWildcardSym u).length = 5 * u.length := by
  induction u with
  | nil => rfl
  | cons s t ih =>
    rw [encList_cons, List.length_append, length_delimit, length_encWildcardSym, ih,
      List.length_cons]
    omega

open ComputableInPolyTime in
private theorem computableInPolyTime_pmEmbedPoint :
    ComputableInPolyTime (fun p : ℕ × List Bool => pmEmbedPoint p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have hbit : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.1.2.getD q.2 false)
      (encProd (encProd encUnary encBits) encUnary) encBool :=
    bitsGetDWithInput (snd encUnary encBits |>.comp (fst _ _)) (snd _ _) false
  have hpair : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ => [!q.1.2.getD q.2 false, q.1.2.getD q.2 false])
      (encProd (encProd encUnary encBits) encUnary) encBits := by
    have h1 : ComputableInPolyTime (fun b : Bool => [!b, b]) encBool encBits := of_finite _
    exact h1.comp hbit
  exact flatMapToBitsWithInput (range.comp (fst encUnary encBits)) hpair

open ComputableInPolyTime in
private theorem computableInPolyTime_pmEmbedQuery :
    ComputableInPolyTime (fun p : ℕ × List WildcardSym => pmEmbedQuery p.1 p.2)
      (encProd encUnary (encList encWildcardSym)) encBits := by
  let symCode : WildcardSym → List Bool := fun
    | .zero => [false, true]
    | .one => [true, false]
    | .star => [false, false]
  have hget : ComputableInPolyTime
      (fun q : (ℕ × List WildcardSym) × ℕ => q.1.2.getD q.2 .star)
      (encProd (encProd encUnary (encList encWildcardSym)) encUnary) encWildcardSym :=
    (listGetD (encA := encWildcardSym) (encL := encList encWildcardSym) .star).comp
      ((snd encUnary (encList encWildcardSym) |>.comp (fst _ _)).prod (snd _ _))
  have hpair : ComputableInPolyTime
      (fun q : (ℕ × List WildcardSym) × ℕ => symCode (q.1.2.getD q.2 .star))
      (encProd (encProd encUnary (encList encWildcardSym)) encUnary) encBits :=
    (of_finite symCode).comp hget
  exact flatMapToBitsWithInput (range.comp (fst encUnary (encList encWildcardSym))) hpair

/-- Streaming `MultiTapeTM` computation of `pmDataDim I` in unary. -/
private theorem exists_computableInO_pmDataDim :
    ∃ D₁ D₂ D₃ : ℕ,
      ComputableInO pmDataDim encPartialMatchInstance encUnary
        (fun I =>
          (2 * (encPartialMatchInstance I).length +
            (I.db.length + 1) * (pmDataDim I + 1) ^ D₁) +
          (2 * (encPartialMatchInstance I).length +
            5 ^ D₂ * ((I.queries.length + 1) * (pmDataDim I + 1) ^ D₂)) +
          ((encProd encUnary encUnary
            (listMax List.length I.db, listMax List.length I.queries)).length + 1) ^ D₃)
        (fun I =>
          ((encPartialMatchInstance I).length + (pmDataDim I + 1) ^ D₁) +
          ((encPartialMatchInstance I).length + 5 ^ D₂ * (pmDataDim I + 1) ^ D₂) +
          ((encProd encUnary encUnary
            (listMax List.length I.db, listMax List.length I.queries)).length + 1) ^ D₃) := by
  have hnext_db : ComputableInPolyTime (fun p : ℕ × List Bool => max p.1 p.2.length)
      (encProd encUnary encBits) encUnary := by
    polytime
  obtain ⟨D₁, hmax_db₀⟩ := ComputableInO.streamFold_pair_final
    (encA := encBits) (encS := encUnary) (encOut := encUnary)
    hnext_db (ComputableInPolyTime.of_eq (f := _root_.id) fun _ => rfl)
    (lMax := fun p => p.1 + listMax List.length p.2)
    (fun p j _ => by
      simp only [streamState, encUnary_apply, List.length_replicate, foldl_max_eq_max_listMax]
      have := listMax_take_le List.length p.2 j
      omega)
    (fun p j hj => by
      simp only [encBits_apply]
      exact (le_listMax (f := List.length) (List.getElem_mem hj)).trans (Nat.le_add_left _ _))
  have hdb_in : ComputableInO (fun I : PartialMatchInstance => (0, I.db))
      encPartialMatchInstance (encProd encUnary (encList encBits))
      (fun I => (encPartialMatchInstance I).length + (encPartialMatchInstance I).length)
      (fun I => 0 + (encPartialMatchInstance I).length) :=
    (ComputableInO.constZero 0).prod encPartialMatchInstance_db_inO
  have hpow_db (I : PartialMatchInstance) :
      (0 + listMax List.length I.db + 1) ^ D₁ ≤ (pmDataDim I + 1) ^ D₁ :=
    Nat.pow_le_pow_left (by have : listMax List.length I.db ≤ pmDataDim I := le_max_left _ _; omega) D₁
  have hmax_db : ComputableInO (fun I : PartialMatchInstance => listMax List.length I.db)
      encPartialMatchInstance encUnary
      (fun I => 2 * (encPartialMatchInstance I).length +
        (I.db.length + 1) * (pmDataDim I + 1) ^ D₁)
      (fun I => (encPartialMatchInstance I).length + (pmDataDim I + 1) ^ D₁) := by
    refine ((hmax_db₀.comp hdb_in).of_enc_eq fun I => ?_).mono 1 (fun I => ?_) (fun I => ?_)
    · simp [Function.comp_apply, foldl_max_eq_max_listMax]
    · dsimp only [Function.comp_apply]
      have hm := Nat.mul_le_mul_left (I.db.length + 1) (hpow_db I)
      omega
    · dsimp only [Function.comp_apply]
      have := hpow_db I
      omega
  have hnext_q : ComputableInPolyTime (fun p : ℕ × List WildcardSym => max p.1 p.2.length)
      (encProd encUnary (encList encWildcardSym)) encUnary := by
    polytime
  obtain ⟨D₂, hmax_q₀⟩ := ComputableInO.streamFold_pair_final
    (encA := encList encWildcardSym) (encS := encUnary) (encOut := encUnary)
    hnext_q (ComputableInPolyTime.of_eq (f := _root_.id) fun _ => rfl)
    (lMax := fun p => p.1 + 5 * listMax List.length p.2)
    (fun p j _ => by
      simp only [streamState, encUnary_apply, List.length_replicate, foldl_max_eq_max_listMax]
      have := listMax_take_le List.length p.2 j
      omega)
    (fun p j hj => by
      rw [length_encList_encWildcardSym]
      have := le_listMax (f := List.length) (List.getElem_mem hj)
      omega)
  have hq_in : ComputableInO (fun I : PartialMatchInstance => (0, I.queries))
      encPartialMatchInstance (encProd encUnary encWildcardQueries)
      (fun I => (encPartialMatchInstance I).length + (encPartialMatchInstance I).length)
      (fun I => 0 + (encPartialMatchInstance I).length) :=
    (ComputableInO.constZero 0).prod encPartialMatchInstance_queries_inO
  have hpow_q (I : PartialMatchInstance) :
      (0 + 5 * listMax List.length I.queries + 1) ^ D₂ ≤ 5 ^ D₂ * (pmDataDim I + 1) ^ D₂ := by
    have hle : listMax List.length I.queries ≤ pmDataDim I := le_max_right _ _
    calc (0 + 5 * listMax List.length I.queries + 1) ^ D₂
        ≤ (5 * (pmDataDim I + 1)) ^ D₂ := Nat.pow_le_pow_left (by omega) D₂
      _ = 5 ^ D₂ * (pmDataDim I + 1) ^ D₂ := Nat.mul_pow _ _ _
  have hmax_q : ComputableInO (fun I : PartialMatchInstance => listMax List.length I.queries)
      encPartialMatchInstance encUnary
      (fun I => 2 * (encPartialMatchInstance I).length +
        5 ^ D₂ * ((I.queries.length + 1) * (pmDataDim I + 1) ^ D₂))
      (fun I => (encPartialMatchInstance I).length + 5 ^ D₂ * (pmDataDim I + 1) ^ D₂) := by
    refine ((hmax_q₀.comp hq_in).of_enc_eq fun I => ?_).mono 1 (fun I => ?_) (fun I => ?_)
    · simp [Function.comp_apply, foldl_max_eq_max_listMax]
    · dsimp only [Function.comp_apply]
      have hm := Nat.mul_le_mul_left (I.queries.length + 1) (hpow_q I)
      linarith
    · dsimp only [Function.comp_apply]
      linarith [hpow_q I]
  obtain ⟨D₃, _, hmax_deg⟩ := ComputableInPolyTime.unary_max.exists_degree
  exact ⟨D₁, D₂, D₃, hmax_deg.inO.comp (hmax_db.prod hmax_q)⟩

private theorem pmToOV_bound_common (D₁ D₂ D₃ D₄ D₅ : ℕ) (I : PartialMatchInstance) :
    let E := D₁ + D₂ + D₃ + D₄ + D₅ + 1
    let K := 20 + (2 * 5 ^ D₂ + 2 * 4 ^ D₃ + 2 ^ D₄ + 6 ^ D₅)
    let P := (pmDataDim I + 1) ^ E
    let N1 := I.db.length + I.queries.length + 1
    let L := (encPartialMatchInstance I).length
    (2 * L + (I.db.length + 1) * (pmDataDim I + 1) ^ D₁) +
      (2 * L + 5 ^ D₂ * ((I.queries.length + 1) * (pmDataDim I + 1) ^ D₂)) +
      ((encProd encUnary encUnary
        (listMax List.length I.db, listMax List.length I.queries)).length + 1) ^ D₃ + L +
      ((encProd encUnary (encList encBits) (pmDataDim I, I.db)).length +
        (I.db.length + 1) * ((encUnary (pmDataDim I)).length +
          listMax (fun x => (encBits x).length) I.db + 1) ^ D₄) +
      ((2 * L + (I.db.length + 1) * (pmDataDim I + 1) ^ D₁) +
        (2 * L + 5 ^ D₂ * ((I.queries.length + 1) * (pmDataDim I + 1) ^ D₂)) +
        ((encProd encUnary encUnary
          (listMax List.length I.db, listMax List.length I.queries)).length + 1) ^ D₃ + L +
        ((encProd encUnary encWildcardQueries (pmDataDim I, I.queries)).length +
          (I.queries.length + 1) * ((encUnary (pmDataDim I)).length +
            listMax (fun u => (encList encWildcardSym u).length) I.queries + 1) ^ D₅)) ≤
      K * (L + N1 * P + 1) := by
  intro E K P N1 L
  have hN_ge : 1 ≤ N1 := Nat.succ_pos _
  have hpow_le {k : ℕ} (hk : k ≤ E) : (pmDataDim I + 1) ^ k ≤ P :=
    Nat.pow_le_pow_right (Nat.succ_pos _) hk
  have hpair_max :
      (encProd encUnary encUnary (listMax List.length I.db, listMax List.length I.queries)).length +
        1 ≤ 4 * (pmDataDim I + 1) := by
    rw [length_encProd]
    simp only [encUnary_apply, List.length_replicate]
    have h1 : listMax List.length I.db ≤ pmDataDim I := le_max_left _ _
    have h2 : listMax List.length I.queries ≤ pmDataDim I := le_max_right _ _
    omega
  have hlmax_db : listMax (fun x => (encBits x).length) I.db ≤ pmDataDim I :=
    listMax_le fun _ hx => (le_listMax (f := List.length) hx).trans (le_max_left _ _)
  have hlmax_q : listMax (fun u => (encList encWildcardSym u).length) I.queries ≤ 5 * pmDataDim I :=
    listMax_le fun u hu => by
      rw [length_encList_encWildcardSym]
      exact Nat.mul_le_mul_left 5 ((le_listMax (f := List.length) hu).trans (le_max_right _ _))
  have hmul_pow {c k m n : ℕ} (hk : k ≤ E) (hm : m ≤ N1) (hn : n ≤ c * (pmDataDim I + 1)) :
      m * n ^ k ≤ c ^ k * (N1 * P) := by
    have hpow : n ^ k ≤ c ^ k * P := by
      calc n ^ k ≤ (c * (pmDataDim I + 1)) ^ k := Nat.pow_le_pow_left hn k
        _ = c ^ k * (pmDataDim I + 1) ^ k := Nat.mul_pow _ _ _
        _ ≤ c ^ k * P := Nat.mul_le_mul_left _ (hpow_le hk)
    calc m * n ^ k ≤ N1 * (c ^ k * P) := Nat.mul_le_mul hm hpow
      _ = c ^ k * (N1 * P) := by ring
  have hp1 : (I.db.length + 1) * (pmDataDim I + 1) ^ D₁ ≤ N1 * P :=
    Nat.mul_le_mul (by dsimp [N1]; omega) (hpow_le (by dsimp [E]; omega))
  have hp2 : 5 ^ D₂ * ((I.queries.length + 1) * (pmDataDim I + 1) ^ D₂) ≤ 5 ^ D₂ * (N1 * P) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (by dsimp [N1]; omega) (hpow_le (by dsimp [E]; omega)))
  have hp3 : ((encProd encUnary encUnary
        (listMax List.length I.db, listMax List.length I.queries)).length + 1) ^ D₃ ≤
      4 ^ D₃ * (N1 * P) := by
    simpa only [one_mul] using hmul_pow (c := 4) (k := D₃) (m := 1) (by dsimp [E]; omega) hN_ge hpair_max
  have hp4 : (I.db.length + 1) * ((encUnary (pmDataDim I)).length +
        listMax (fun x => (encBits x).length) I.db + 1) ^ D₄ ≤ 2 ^ D₄ * (N1 * P) := by
    simp only [encUnary_apply, List.length_replicate]
    exact hmul_pow (c := 2) (by dsimp [E]; omega) (by dsimp [N1]; omega) (by omega)
  have hp5 : (I.queries.length + 1) * ((encUnary (pmDataDim I)).length +
        listMax (fun u => (encList encWildcardSym u).length) I.queries + 1) ^ D₅ ≤
      6 ^ D₅ * (N1 * P) := by
    simp only [encUnary_apply, List.length_replicate]
    exact hmul_pow (c := 6) (by dsimp [E]; omega) (by dsimp [N1]; omega) (by omega)
  have hd_le : pmDataDim I + 1 ≤ N1 * P :=
    (Nat.le_self_pow (by dsimp [E]; omega) _).trans (Nat.le_mul_of_pos_left P hN_ge)
  have hdb_len : (encProd encUnary (encList encBits) (pmDataDim I, I.db)).length ≤
      2 * (N1 * P) + L := by
    rw [length_encProd]
    simp only [encUnary_apply, List.length_replicate]
    have := encPartialMatchInstance_db_length_le I
    change _ ≤ 2 * (N1 * P) + (encPartialMatchInstance I).length
    linarith
  have hq_len : (encProd encUnary encWildcardQueries (pmDataDim I, I.queries)).length ≤
      2 * (N1 * P) + L := by
    rw [length_encProd]
    simp only [encUnary_apply, List.length_replicate]
    have := encPartialMatchInstance_queries_length_le I
    change _ ≤ 2 * (N1 * P) + (encPartialMatchInstance I).length
    linarith
  have hK_L : 20 * L ≤ K * L := Nat.mul_le_mul_right L (Nat.le_add_right 20 _)
  have hK_exp : K * (L + N1 * P + 1) =
      K * L + 20 * (N1 * P) + 2 * (5 ^ D₂ * (N1 * P)) + 2 * (4 ^ D₃ * (N1 * P)) +
        2 ^ D₄ * (N1 * P) + 6 ^ D₅ * (N1 * P) +
        (20 + 2 * 5 ^ D₂ + 2 * 4 ^ D₃ + 2 ^ D₄ + 6 ^ D₅) := by
    dsimp [K]
    ring
  rw [hK_exp]
  linarith

/-- **Streaming `MultiTapeTM` complexity of `pmToOV`:** computable in time and space
`O(|encPartialMatchInstance I| + (|I.db| + |I.queries| + 1) · (pmDataDim I + 1) ^ e)`. -/
theorem exists_computableInO_pmToOV :
    ∃ e : ℕ, ComputableInO pmToOV encPartialMatchInstance encOV
      (fun I => (encPartialMatchInstance I).length +
        (I.db.length + I.queries.length + 1) * (pmDataDim I + 1) ^ e)
      (fun I => (encPartialMatchInstance I).length +
        (I.db.length + I.queries.length + 1) * (pmDataDim I + 1) ^ e) := by
  obtain ⟨D₁, D₂, D₃, hdim_raw⟩ := exists_computableInO_pmDataDim
  obtain ⟨D₄, hmap_db⟩ := computableInO_streamMapWith _ computableInPolyTime_pmEmbedPoint
  obtain ⟨D₅, hmap_q⟩ := computableInO_streamMapWith _ computableInPolyTime_pmEmbedQuery
  have hout_db := hmap_db.comp (hdim_raw.prod encPartialMatchInstance_db_inO)
  have hout_q := hmap_q.comp (hdim_raw.prod encPartialMatchInstance_queries_inO)
  have hfull := (hout_db.prod hout_q).of_enc_eq (g := pmToOV) fun _ => rfl
  let E := D₁ + D₂ + D₃ + D₄ + D₅ + 1
  let K := 20 + (2 * 5 ^ D₂ + 2 * 4 ^ D₃ + 2 ^ D₄ + 6 ^ D₅)
  refine ⟨E, hfull.mono K (pmToOV_bound_common D₁ D₂ D₃ D₄ D₅) fun I => ?_⟩
  refine le_trans ?_ (pmToOV_bound_common D₁ D₂ D₃ D₄ D₅ I)
  dsimp only [Function.comp_apply, encWildcardQueries, pmDataDim]
  have h1 : (max (listMax List.length I.db) (listMax List.length I.queries) + 1) ^ D₁ ≤
      (I.db.length + 1) *
        (max (listMax List.length I.db) (listMax List.length I.queries) + 1) ^ D₁ :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h2 : 5 ^ D₂ * (max (listMax List.length I.db) (listMax List.length I.queries) + 1) ^ D₂ ≤
      5 ^ D₂ * ((I.queries.length + 1) *
        (max (listMax List.length I.db) (listMax List.length I.queries) + 1) ^ D₂) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  linarith

/-! ## 3. Flat Word-RAM encodings and native `Basis.standard` solvers -/

/-- Flat Word-RAM encoding `[d, d₁, |db|, |queries|] ++ flat(db) ++ flat(queries)` with
`d = pmEffectiveDim I` and `d₁ = min I.splitDim d`. -/
@[expose] def PartialMatchInstance.encodeFlat (I : PartialMatchInstance) : List ℕ :=
  let d := pmEffectiveDim I
  let d1 := min I.splitDim d
  [d, d1, I.db.length, I.queries.length] ++
    (I.db.flatMap fun x => (List.range d).map fun k => (x.getD k false).toNat) ++
    (I.queries.flatMap fun u => (List.range d).map fun k =>
      match u.getD k .star with | .zero => 0 | .one => 1 | .star => 2)

/-- Word-size envelope covering the `3 ^ d₁ * 2 ^ (d - d₁)` split-zeta table, suffix buffer,
input/output buffers, and intermediate counts. -/
@[expose] def PartialMatchInstance.wordBound (I : PartialMatchInstance) : ℕ :=
  let d := pmEffectiveDim I
  let d1 := min I.splitDim d
  8 * (3 ^ d1 * 2 ^ (d - d1) + (I.db.length + I.queries.length + 1) * (d + 2) + 32)

/-- Width admissibility predicate for parameterized `SplitZetaPartialMatch`. -/
abbrev PartialMatchInstance.FitsWidth (I : PartialMatchInstance) (w : ℕ) : Prop :=
  Fits w I.wordBound

private theorem length_flatMap_range {α : Type*} (l : List α) (d : ℕ) (f : α → ℕ → ℕ) :
    (l.flatMap fun a => (List.range d).map (f a)).length = l.length * d := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih,
      List.length_cons]
    ring

private theorem inputFits_flatEncoding {α β : Type*} {w table d : ℕ}
    (hdr : List ℕ) (xs : List α) (ys : List β) (fx : α → ℕ → ℕ) (fy : β → ℕ → ℕ)
    (hfit : Fits w (8 * (table + (xs.length + ys.length + 1) * (d + 2) + 32)))
    (hlen : hdr.length ≤ 4) (hhdr : ∀ v ∈ hdr, v ≤ d + xs.length + ys.length)
    (hfx : ∀ a k, fx a k ≤ 2) (hfy : ∀ b k, fy b k ≤ 2) :
    InputFits w (hdr ++ (xs.flatMap fun a => (List.range d).map (fx a)) ++
      (ys.flatMap fun b => (List.range d).map (fy b))) := by
  refine ⟨hfit.of_le ?_, fun v hv => ?_⟩
  · simp only [List.length_append, length_flatMap_range]
    nlinarith
  · simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hv
    rcases hv with (hv | ⟨a, _, k, _, rfl⟩) | ⟨b, _, k, _, rfl⟩
    · exact hfit.of_le (by have := hhdr v hv; nlinarith)
    · exact hfit.of_le (by have := hfx a k; omega)
    · exact hfit.of_le (by have := hfy b k; omega)

/-- Every width satisfying `I.FitsWidth w` admits `I.encodeFlat`. -/
theorem PartialMatchInstance.inputFits (I : PartialMatchInstance) {w : ℕ}
    (hfit : I.FitsWidth w) : InputFits w I.encodeFlat :=
  inputFits_flatEncoding _ I.db I.queries _ _ hfit (by decide)
    (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      have hmin : min I.splitDim (pmEffectiveDim I) ≤ pmEffectiveDim I := min_le_right _ _
      rcases hv with rfl | rfl | rfl | rfl <;> omega)
    (fun a k => by cases a.getD k false <;> decide)
    (fun u k => by cases u.getD k .star <;> decide)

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

/-- Every width satisfying `I.AutoFitsWidth w` admits `I.encodeAutoFlat`. -/
theorem PartialMatchInstance.autoInputFits (I : PartialMatchInstance) {w : ℕ}
    (hfit : I.AutoFitsWidth w) : InputFits w I.encodeAutoFlat :=
  inputFits_flatEncoding _ I.db I.queries _ _ hfit (by decide)
    (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> omega)
    (fun a k => by cases a.getD k false <;> decide)
    (fun u k => by cases u.getD k .star <;> decide)

private theorem two_pow_le_rpow_of_le_logb {d N : ℕ} {c : ℝ}
    (hN : 2 ≤ N) (hd : (d : ℝ) ≤ c * Real.logb 2 (N : ℝ)) :
    ((2 ^ d : ℕ) : ℝ) ≤ (N : ℝ) ^ c := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by cast_linarith
  calc ((2 ^ d : ℕ) : ℝ)
      = (2 : ℝ) ^ (d : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ (c * Real.logb 2 (N : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hd
    _ = ((2 : ℝ) ^ Real.logb 2 (N : ℝ)) ^ c := by rw [mul_comm c, Real.rpow_mul (by norm_num)]
    _ = (N : ℝ) ^ c := by rw [Real.rpow_logb (by norm_num) (by norm_num) hN_pos]

private theorem nat_le_ceil_rpow_of_one_le {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hα : 1 ≤ α) :
    N ≤ ⌈(N : ℝ) ^ α⌉₊ := by
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := by cast_linarith
  have h1 : (N : ℝ) ≤ (N : ℝ) ^ α := by
    calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hN_one hα
  exact Nat.cast_le.mp (h1.trans (Nat.le_ceil _))

/-- **Quantitative subquadratic runtime bound at `optimalSplitDim`:** whenever
`(pmEffectiveDim I : ℝ) ≤ c * Real.logb 2 ((I.db.length + I.queries.length + 2 : ℕ) : ℝ)`, the
optimal-split work factor is at most `6 * (pmEffectiveDim I + 2) * ⌈N ^ max 1 (1 + c - log_3 2)⌉₊`
where `N = |I.db| + |I.queries| + 2`. -/
theorem splitZeta_optimal_time_le_rpow (I : PartialMatchInstance) {c : ℝ}
    (hd : (pmEffectiveDim I : ℝ) ≤
      c * Real.logb 2 ((I.db.length + I.queries.length + 2 : ℕ) : ℝ)) :
    let d := pmEffectiveDim I
    let d1 := I.optimalSplitDim
    let N := I.db.length + I.queries.length + 2
    I.db.length * (d + 1) + (d1 + 1) * 3 ^ d1 * 2 ^ (d - d1) +
        I.queries.length * (d + 2 ^ (d - d1) + 1) + 1 ≤
      6 * (d + 2) * ⌈(N : ℝ) ^ max (1 : ℝ) (1 + c - Real.logb 3 2)⌉₊ := by
  set d := pmEffectiveDim I
  set q := I.queries.length
  set n := I.db.length
  set d1 := I.optimalSplitDim
  set N := n + q + 2
  set α : ℝ := max (1 : ℝ) (1 + c - Real.logb 3 2)
  set M : ℕ := ⌈(N : ℝ) ^ α⌉₊
  have hN_ge2 : 2 ≤ N := by omega
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := by cast_linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by cast_linarith
  have hd1_le_d : d1 ≤ d := min_le_left _ _
  have hd1_le_log : d1 ≤ Nat.log 3 (max 1 q) := min_le_right _ _
  have hN_le_M : N ≤ M := nat_le_ceil_rpow_of_one_le (by omega) (le_max_left _ _)
  have h2d_le : ((2 ^ d : ℕ) : ℝ) ≤ (N : ℝ) ^ c := two_pow_le_rpow_of_le_logb hN_ge2 hd
  have h3d1_le_N : 3 ^ d1 ≤ N := by
    have hmax_pos : max 1 q ≠ 0 := by positivity
    calc 3 ^ d1 ≤ 3 ^ Nat.log 3 (max 1 q) := Nat.pow_le_pow_right (by norm_num) hd1_le_log
      _ ≤ max 1 q := Nat.pow_log_le_self 3 hmax_pos
      _ ≤ N := by omega
  have hlog32_le_one : Real.logb 3 2 ≤ 1 := by
    calc Real.logb 3 2 ≤ Real.logb 3 3 :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      _ = 1 := Real.logb_self_eq_one (by norm_num)
  have h3_div_2 : (3 : ℝ) / 2 = (3 : ℝ) ^ (1 - Real.logb 3 2) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one,
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  have hratio_le : ((3 : ℝ) / 2) ^ d1 ≤ (N : ℝ) ^ (1 - Real.logb 3 2) := by
    calc ((3 : ℝ) / 2) ^ d1 = ((3 : ℝ) ^ (1 - Real.logb 3 2)) ^ (d1 : ℝ) := by
          rw [h3_div_2, Real.rpow_natCast]
      _ = ((3 : ℝ) ^ (d1 : ℝ)) ^ (1 - Real.logb 3 2) := by
          rw [← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num)]
      _ = ((3 ^ d1 : ℕ) : ℝ) ^ (1 - Real.logb 3 2) := by
          rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (N : ℝ) ^ (1 - Real.logb 3 2) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast h3d1_le_N) (by linarith)
  have htbl_le_M : 3 ^ d1 * 2 ^ (d - d1) ≤ M := by
    have hsplit : ((3 ^ d1 * 2 ^ (d - d1) : ℕ) : ℝ) = ((2 ^ d : ℕ) : ℝ) * ((3 : ℝ) / 2) ^ d1 := by
      have hd_eq : (2 : ℝ) ^ d = (2 : ℝ) ^ d1 * (2 : ℝ) ^ (d - d1) := by
        rw [← pow_add, Nat.add_sub_of_le hd1_le_d]
      push_cast
      rw [hd_eq, div_pow]
      have h2ne : ((2 : ℝ) ^ d1) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h2ne]
    have hreal : ((3 ^ d1 * 2 ^ (d - d1) : ℕ) : ℝ) ≤ (N : ℝ) ^ α := by
      calc ((3 ^ d1 * 2 ^ (d - d1) : ℕ) : ℝ)
          = ((2 ^ d : ℕ) : ℝ) * ((3 : ℝ) / 2) ^ d1 := hsplit
        _ ≤ (N : ℝ) ^ c * (N : ℝ) ^ (1 - Real.logb 3 2) :=
            mul_le_mul h2d_le hratio_le (by positivity) (by positivity)
        _ = (N : ℝ) ^ (1 + c - Real.logb 3 2) := by
            rw [← Real.rpow_add hN_pos]
            congr 1; ring
        _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hN_one (le_max_right _ _)
    exact Nat.cast_le.mp (hreal.trans (Nat.le_ceil _))
  have hq_pow_le : q * 2 ^ (d - d1) ≤ 3 * M := by
    rcases le_or_gt d (Nat.log 3 (max 1 q)) with hle | hgt
    · have hd1_eq : d1 = d := min_eq_left hle
      rw [hd1_eq, Nat.sub_self, pow_zero, mul_one]
      omega
    · have hd1_eq : d1 = Nat.log 3 (max 1 q) := min_eq_right hgt.le
      have hlt3 : max 1 q < 3 ^ (d1 + 1) := by
        rw [hd1_eq]
        exact Nat.lt_pow_succ_log_self (by decide) (max 1 q)
      have hq_le_3 : q ≤ 3 * 3 ^ d1 := by
        have : 3 ^ (d1 + 1) = 3 * 3 ^ d1 := by ring
        omega
      calc q * 2 ^ (d - d1) ≤ (3 * 3 ^ d1) * 2 ^ (d - d1) := Nat.mul_le_mul_right _ hq_le_3
        _ = 3 * (3 ^ d1 * 2 ^ (d - d1)) := by ring
        _ ≤ 3 * M := Nat.mul_le_mul_left 3 htbl_le_M
  have hlin : n * (d + 1) + q * (d + 1) + 1 ≤ (d + 2) * M := by
    have : n + q + 2 ≤ M := hN_le_M
    nlinarith
  have htbl_mul : (d1 + 1) * (3 ^ d1 * 2 ^ (d - d1)) ≤ (d + 2) * M :=
    Nat.mul_le_mul (by omega) htbl_le_M
  have hq_mul : q * 2 ^ (d - d1) ≤ 3 * (d + 2) * M := by
    have : 1 ≤ d + 2 := by omega
    nlinarith
  change n * (d + 1) + (d1 + 1) * 3 ^ d1 * 2 ^ (d - d1) + q * (d + 2 ^ (d - d1) + 1) + 1 ≤
    6 * (d + 2) * M
  nlinarith

/-- **Strict subquadraticity threshold (`c < log_3 6 ≈ 1.63093`):** for every dimension constant
`c < Real.logb 3 6`, the split-zeta exponent `max 1 (1 + c - Real.logb 3 2)` is strictly below
`2`. -/
theorem splitZeta_exponent_lt_two {c : ℝ} (hc : c < Real.logb 3 6) :
    max (1 : ℝ) (1 + c - Real.logb 3 2) < 2 := by
  have hlog6 : Real.logb 3 6 = 1 + Real.logb 3 2 := by
    rw [show (6 : ℝ) = 3 * 2 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
      Real.logb_self_eq_one (by norm_num)]
  exact max_lt (by norm_num) (by linarith)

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

/-- Every width satisfying `OVFitsWidth p w` admits `encodeOVFlat p`. -/
theorem ovInputFits (p : List (List Bool) × List (List Bool)) {w : ℕ}
    (hfit : OVFitsWidth p w) : InputFits w (encodeOVFlat p) :=
  inputFits_flatEncoding _ p.fst p.snd _ _ hfit (by decide)
    (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> omega)
    (fun a k => by cases a.getD k false <;> decide)
    (fun b k => by cases b.getD k false <;> decide)

/-! ### Shared pure radix/count lemmas and `Memory.Prog` realization building blocks -/

section WordRAMImpl

open Cslib.DataStructure Cslib.WordRAM.Realization Cslib.WordRAM.Realization.FramedLoop

private def evalRadix (mult len : ℕ) (digitAt : ℕ → ℕ) : ℕ :=
  ∑ k ∈ Finset.range len, digitAt k * mult ^ k

private theorem evalRadix_succ (mult len : ℕ) (digitAt : ℕ → ℕ) :
    evalRadix mult (len + 1) digitAt = evalRadix mult len digitAt + digitAt len * mult ^ len :=
  Finset.sum_range_succ _ _

private theorem evalRadix_congr {mult len : ℕ} {f g : ℕ → ℕ} (h : ∀ k < len, f k = g k) :
    evalRadix mult len f = evalRadix mult len g :=
  Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]

private theorem evalRadix_lt_pow {mult len : ℕ} {digitAt : ℕ → ℕ}
    (hd : ∀ k < len, digitAt k < mult) :
    evalRadix mult len digitAt < mult ^ len := by
  induction len with
  | zero => simp [evalRadix]
  | succ len ih =>
    rw [evalRadix_succ, pow_succ']
    have hlt := ih fun k hk => hd k (Nat.lt_succ_of_lt hk)
    have hdig : digitAt len + 1 ≤ mult := hd len (Nat.lt_succ_self len)
    have hmul : (digitAt len + 1) * mult ^ len ≤ mult * mult ^ len :=
      Nat.mul_le_mul_right _ hdig
    linarith

private theorem evalRadix_div_mod {mult len : ℕ} (hmult : 0 < mult) {digitAt : ℕ → ℕ}
    (hd : ∀ k < len, digitAt k < mult) {i : ℕ} (hi : i < len) :
    (evalRadix mult len digitAt / mult ^ i) % mult = digitAt i := by
  induction len with
  | zero => omega
  | succ len ih =>
    rw [evalRadix_succ]
    have hpi : 0 < mult ^ i := Nat.pow_pos hmult
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · have hpow_split : mult ^ len = mult * mult ^ (len - 1 - i) * mult ^ i := by
        calc mult ^ len = mult ^ (1 + (len - 1 - i) + i) := by
              congr 1; omega
          _ = mult ^ 1 * mult ^ (len - 1 - i) * mult ^ i := by rw [pow_add, pow_add]
          _ = mult * mult ^ (len - 1 - i) * mult ^ i := by rw [pow_one]
      have hterm : digitAt len * mult ^ len =
          (digitAt len * mult ^ (len - 1 - i) * mult) * mult ^ i := by
        rw [hpow_split]; ring
      rw [hterm, Nat.add_mul_div_right _ _ hpi, Nat.add_mul_mod_self_right]
      exact ih (fun k hk => hd k (Nat.lt_succ_of_lt hk)) hlt
    · subst heq
      have hpre : evalRadix mult i digitAt < mult ^ i :=
        evalRadix_lt_pow fun k hk => hd k (Nat.lt_succ_of_lt hk)
      rw [Nat.add_mul_div_right _ _ hpi, Nat.div_eq_of_lt hpre, zero_add,
        Nat.mod_eq_of_lt (hd i (Nat.lt_succ_self i))]

private theorem self_eq_evalRadix_digits {mult len m : ℕ} (hmult : 0 < mult) (hm : m < mult ^ len) :
    evalRadix mult len (fun k => (m / mult ^ k) % mult) = m := by
  induction len generalizing m with
  | zero =>
    have hm0 : m = 0 := by simpa using hm
    simp [evalRadix, hm0]
  | succ len ih =>
    rw [evalRadix_succ]
    have hplen : 0 < mult ^ len := Nat.pow_pos hmult
    have hrem_lt : m % mult ^ len < mult ^ len := Nat.mod_lt m hplen
    have hquot_lt : m / mult ^ len < mult :=
      Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
    have hcongr : evalRadix mult len (fun k => (m / mult ^ k) % mult) =
        evalRadix mult len (fun k => ((m % mult ^ len) / mult ^ k) % mult) := by
      refine evalRadix_congr fun k hk => ?_
      have hsplit : mult ^ len = mult ^ k * (mult * mult ^ (len - 1 - k)) := by
        calc mult ^ len = mult ^ (k + (1 + (len - 1 - k))) := by congr 1; omega
          _ = mult ^ k * (mult ^ 1 * mult ^ (len - 1 - k)) := by rw [pow_add, pow_add]
          _ = mult ^ k * (mult * mult ^ (len - 1 - k)) := by rw [pow_one]
      have hdiv_add : m = m % mult ^ len +
          ((m / mult ^ len) * mult ^ (len - 1 - k) * mult) * mult ^ k := by
        have hdm := Nat.div_add_mod m (mult ^ len)
        have hmul : mult ^ len * (m / mult ^ len) =
            ((m / mult ^ len) * mult ^ (len - 1 - k) * mult) * mult ^ k := by
          rw [hsplit]; ring
        linarith
      conv_lhs => rw [hdiv_add]
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hmult), Nat.add_mul_mod_self_right]
    rw [hcongr, ih hrem_lt, Nat.mod_eq_of_lt hquot_lt]
    have hdm := Nat.div_add_mod m (mult ^ len)
    linarith [show (m / mult ^ len) * mult ^ len = mult ^ len * (m / mult ^ len) by ring]

private theorem evalRadix_eq_iff_digits {mult len m : ℕ} (hmult : 0 < mult)
    {digitAt : ℕ → ℕ} (hd : ∀ k < len, digitAt k < mult) (hm : m < mult ^ len) :
    evalRadix mult len digitAt = m ↔ ∀ k < len, digitAt k = (m / mult ^ k) % mult := by
  constructor
  · rintro rfl k hk
    exact (evalRadix_div_mod hmult hd hk).symm
  · intro h
    rw [← self_eq_evalRadix_digits hmult hm]
    exact evalRadix_congr h

private theorem countP_disjoint_or {α : Type*} (xs : List α)
    (P P₁ P₂ : α → Prop) [DecidablePred P] [DecidablePred P₁] [DecidablePred P₂]
    (hor : ∀ x ∈ xs, P x ↔ P₁ x ∨ P₂ x)
    (hdisj : ∀ x ∈ xs, ¬(P₁ x ∧ P₂ x)) :
    xs.countP (fun x => decide (P x)) =
      xs.countP (fun x => decide (P₁ x)) + xs.countP (fun x => decide (P₂ x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx_or := hor x (List.mem_cons_self ..)
    have hx_disj := hdisj x (List.mem_cons_self ..)
    have hrest := ih (fun y hy => hor y (List.mem_cons_of_mem _ hy))
      (fun y hy => hdisj y (List.mem_cons_of_mem _ hy))
    simp only [List.countP_cons, hrest]
    by_cases h1 : P₁ x <;> by_cases h2 : P₂ x
    · exact absurd ⟨h1, h2⟩ hx_disj
    · have hp : P x := hx_or.mpr (Or.inl h1)
      simp [hp, h1, h2]; omega
    · have hp : P x := hx_or.mpr (Or.inr h2)
      simp [hp, h1, h2]; omega
    · have hp : ¬P x := fun h => (hx_or.mp h).elim h1 h2
      simp [hp, h1, h2]

private theorem getElem?_flatMap_range {α : Type*} (l : List α) (d : ℕ) (f : α → ℕ → ℕ)
    {i k : ℕ} (hi : i < l.length) (hk : k < d) :
    (l.flatMap fun a => (List.range d).map (f a))[i * d + k]? = some (f l[i] k) := by
  rw [List.getElem?_flatMap_mul_add l (fun a => (List.range d).map (f a)) d
    (fun _ _ => by simp) hi hk, List.getElem?_map, List.getElem?_range hk]
  rfl

private theorem init_mem_of_getElem? {words : List ℕ} {idx v : ℕ} (h : words[idx]? = some v) :
    (Memory.State.init words).mem (1 + idx) = v := by
  unfold Memory.State.init
  dsimp only
  rw [Nat.add_comm 1 idx, Data.init_mem_succ, List.getD_eq_getElem?_getD, h]
  rfl

/-- Generic lift from a zero-local-work `Realizes .exact` program returning an output list base
address to a width-blind, random-free `Program .standard`. -/
private theorem exists_standard_list_program_of_realizes_zero {Inst Hdr : Type} {k : ℕ}
    {encHdr : Hdr ↪ (Fin k → ℕ)} {progM : Hdr → Memory.Prog ℕ}
    {safe : ℕ → Hdr → Memory.State → Prop}
    (hreal : Realizes .exact progM encHdr wordWords safe (fun _ _ => 0))
    (hdrOf : Inst → Hdr) (encode : Inst → List ℕ) (FitsW : Inst → ℕ → Prop)
    (budget : Inst → ℕ) (expected : Inst → List ℕ)
    (hlayout : ∀ I (j : Fin k), (encode I).getD j.val 0 = encHdr (hdrOf I) j)
    (hlen : ∀ I, k ≤ (encode I).length)
    (hfit_len : ∀ I {w}, FitsW I w → Fits w ((encode I).length + 1))
    (hbudget_pos : ∀ I, 1 ≤ budget I)
    (hspec : ∀ (I : Inst) {w : ℕ} {S : Set ℕ}, FitsW I w → S = Set.univ →
      safe w (hdrOf I) (Memory.State.init (encode I)) ∧
        Memory.FramedTriple w (Memory.State.init (encode I)) (progM (hdrOf I))
          (budget I) S fun r t =>
            outputList t.mem r = expected I ∧ Fits w (r + (expected I).length)) :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesListInTime (fun _ I => encode I) (fun I _ => C * budget I) FitsW expected := by
  obtain ⟨r, C₁, pc, prog₀, hnw₀, _, _, he⟩ :=
    hreal.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, 2 * C₁ + 1, stripRand prog₀, not_readsWidth_stripRand hnw₀,
    isRandFree_stripRand prog₀, fun I w hfw hin_fits => ?_⟩
  have hs := hspec I hfw rfl
  obtain ⟨y, m, hruns, hhalt, hmem, _, hsteps⟩ :=
    he w (hdrOf I) (encode I) (hlayout I) (hlen I) (hfit_len I hfw) hin_fits hs.1 hs.2.validHistory
  dsimp only [wordWords] at hhalt
  have hymem : y.mem = ((Memory.spec w).clientState (Memory.State.init (encode I))
      (progM (hdrOf I))).mem := congrArg Memory.State.mem hmem
  refine ⟨m + 1, ⟨⟨pc, y⟩, m, _, runs_stripRand hruns, step_stripRand_of_halt hhalt,
    hymem ▸ hs.2.post.1, hs.2.post.2, rfl⟩, ?_⟩
  have hmc := (framedTriple_iff_realization.mp hs.2).2.1
  have hbp := hbudget_pos I
  have hmul : C₁ * (memoryCost (progM (hdrOf I)) (Memory.State.init (encode I)) + 0 + 1) ≤
      C₁ * (2 * budget I) :=
    Nat.mul_le_mul_left C₁ (by omega)
  have hring : C₁ * (2 * budget I) + budget I = (2 * C₁ + 1) * budget I := by ring
  linarith

/-! #### `powProg` and `radixEncodeProg` -/

private def powStep (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let _ ← Memory.read 0
  pure (Prod.fst x * Prod.snd x)

private abbrev PowStepSafe (w : ℕ) (x : ℕ × ℕ) (_ : Memory.State) : Prop :=
  Fits w (Prod.fst x * Prod.snd x)

private theorem powStep_realizes :
    Realizes .exact powStep (appendWords wordWords wordWords) wordWords
      PowStepSafe (fun _ _ => 0) := by
  unfold powStep
  realize
  exact h

private def powProg (p : ℕ × ℕ) : Memory.Prog ℕ :=
  iterate powStep (Prod.fst p) (Prod.snd p) 1

private abbrev PowProgSafe (w : ℕ) (p : ℕ × ℕ) (s : Memory.State) : Prop :=
  Fits w 1 ∧ iterationSafe powStep PowStepSafe w (Prod.fst p) (Prod.snd p) 1 s

private theorem powProg_realizes :
    Realizes .exact powProg (appendWords wordWords wordWords) wordWords
      PowProgSafe (fun _ _ => 0) := by
  unfold powProg
  realize [powStep_realizes]
  · exact h.1
  · exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)

private theorem powProg_spec {w : ℕ} (b e : ℕ) (hb : 1 ≤ b) (s₀ : Memory.State)
    (hfr : 0 < s₀.frontier) (hfit : Fits w (b ^ e)) :
    PowProgSafe w (b, e) s₀ ∧
      Memory.FramedTriple w s₀ (powProg (b, e)) e ∅ fun r t => r = b ^ e ∧ t = s₀ := by
  have hfit1 : Fits w 1 := hfit.of_le (Nat.one_le_pow e b hb)
  obtain ⟨hsafe, hloop⟩ := Memory.FramedTriple.iterate (w := w) (body := powStep)
    (safe := PowStepSafe) (d := b) (c := 1) (n := e) (a₀ := 1) (s := s₀) (S := ∅)
    (Q := fun r t => r = b ^ e ∧ t = s₀)
    (fun k acc t => acc = b ^ k ∧ t = s₀) ⟨by simp, rfl⟩
    (fun k hk acc t ⟨hacc, ht⟩ _ => by
      subst acc t
      have hfit_mul : Fits w (b * b ^ k) := hfit.of_le (by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right hb hk)
      refine ⟨hfit_mul, ?_⟩
      unfold powStep
      exact Memory.FramedTriple.read_bind hfr
        (Memory.FramedTriple.pure (c := 0) ⟨by rw [pow_succ'], rfl⟩))
    fun _ _ h _ => h
  exact ⟨⟨hfit1, hsafe⟩, hloop.mono (by omega) fun _ _ => id⟩

private structure RadixArgs where
  mult : ℕ
  len : ℕ
  base : ℕ

private word_enc_structure encRadixArgs : RadixArgs where
  mult : wordWords, len : wordWords, base : wordWords

private instance : WordEncoding RadixArgs := ⟨3, encRadixArgs⟩

private structure RadixState where
  idx : ℕ
  acc : ℕ
  pow : ℕ

private word_enc_structure encRadixState : RadixState where
  idx : wordWords, acc : wordWords, pow : wordWords

private instance : WordEncoding RadixState := ⟨3, encRadixState⟩

private def radixStep (x : RadixArgs × RadixState) : Memory.Prog RadixState := do
  let a := Prod.fst x
  let st := Prod.snd x
  let digit ← Memory.read (a.base + st.idx)
  pure ⟨st.idx + 1, st.acc + digit * st.pow, a.mult * st.pow⟩

private abbrev RadixStepSafe (w : ℕ) (x : RadixArgs × RadixState) (s : Memory.State) : Prop :=
  let a := Prod.fst x
  let st := Prod.snd x
  Fits w (a.base + st.idx) ∧ Fits w (st.idx + 1) ∧
    Fits w (st.acc + s.mem (a.base + st.idx) * st.pow) ∧ Fits w (a.mult * st.pow)

private theorem radixStep_realizes :
    Realizes .exact radixStep (appendWords encRadixArgs encRadixState) encRadixState
      RadixStepSafe (fun _ _ => 0) := by
  unfold radixStep
  realize
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

private def radixEncodeProg (a : RadixArgs) : Memory.Prog ℕ := do
  let st ← iterate radixStep a a.len ⟨0, 0, 1⟩
  pure st.acc

private abbrev RadixEncodeSafe (w : ℕ) (a : RadixArgs) (s : Memory.State) : Prop :=
  Fits w 1 ∧ iterationSafe radixStep RadixStepSafe w a a.len ⟨0, 0, 1⟩ s

private theorem radixEncodeProg_realizes :
    Realizes .exact radixEncodeProg encRadixArgs wordWords
      RadixEncodeSafe (fun _ _ => 0) := by
  unfold radixEncodeProg
  realize [radixStep_realizes]
  · exact h.1
  · exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)

private theorem radixEncodeProg_spec {w : ℕ} (a : RadixArgs) (s₀ : Memory.State)
    (hmult : 1 ≤ a.mult) (hfr : a.base + a.len ≤ s₀.frontier)
    (hdig : ∀ k < a.len, s₀.mem (a.base + k) < a.mult)
    (hfit_addr : Fits w (a.base + a.len)) (hfit_pow : Fits w (a.mult ^ a.len)) :
    let res := evalRadix a.mult a.len (fun k => s₀.mem (a.base + k))
    RadixEncodeSafe w a s₀ ∧
      Memory.FramedTriple w s₀ (radixEncodeProg a) a.len ∅ fun r t => r = res ∧ t = s₀ := by
  have hfit1 : Fits w 1 := hfit_pow.of_le (Nat.one_le_pow a.len a.mult hmult)
  obtain ⟨hsafe, hloop⟩ := Memory.FramedTriple.iterate (w := w) (body := radixStep)
    (safe := RadixStepSafe) (d := a) (c := 1) (n := a.len) (a₀ := ⟨0, 0, 1⟩) (s := s₀) (S := ∅)
    (Q := fun st t => st.acc = evalRadix a.mult a.len (fun k => s₀.mem (a.base + k)) ∧ t = s₀)
    (fun k st t => st.idx = k ∧ st.acc = evalRadix a.mult k (fun j => s₀.mem (a.base + j)) ∧
      st.pow = a.mult ^ k ∧ t = s₀)
    ⟨rfl, by simp [evalRadix], by simp, rfl⟩
    (fun k hk st t ⟨hidx, hacc, hpow, ht⟩ _ => by
      subst t
      have hacc_lt : evalRadix a.mult k (fun j => s₀.mem (a.base + j)) < a.mult ^ k :=
        evalRadix_lt_pow fun j hj => hdig j (lt_trans hj hk)
      have hpow_le : a.mult ^ (k + 1) ≤ a.mult ^ a.len := Nat.pow_le_pow_right hmult hk
      have hsum_lt : st.acc + s₀.mem (a.base + st.idx) * st.pow < a.mult ^ (k + 1) := by
        rw [hidx, hacc, hpow, pow_succ']
        have hd_le : s₀.mem (a.base + k) + 1 ≤ a.mult := hdig k hk
        have hmul : (s₀.mem (a.base + k) + 1) * a.mult ^ k ≤ a.mult * a.mult ^ k :=
          Nat.mul_le_mul_right _ hd_le
        linarith
      refine ⟨⟨hfit_addr.of_le (by dsimp only; omega), hfit_addr.of_le (by dsimp only; omega),
        hfit_pow.of_le (hsum_lt.le.trans hpow_le),
        hfit_pow.of_le (by rw [hpow, ← pow_succ']; exact hpow_le)⟩, ?_⟩
      unfold radixStep
      have hread_lt : a.base + st.idx < s₀.frontier := by omega
      exact Memory.FramedTriple.read_bind hread_lt
        (Memory.FramedTriple.pure (c := 0)
          ⟨by dsimp only; omega, by dsimp only; rw [hidx, hacc, hpow, evalRadix_succ],
            by dsimp only; rw [hpow, pow_succ'], rfl⟩))
    fun st t ⟨_, hacc, _, ht⟩ _ => ⟨hacc, ht⟩
  refine ⟨⟨hfit1, hsafe⟩, ?_⟩
  unfold radixEncodeProg
  exact (Memory.FramedTriple.call hloop subset_rfl fun st t h _ =>
    Memory.FramedTriple.pure (c := 0) h).mono (by omega) fun _ _ => id

/-! ### Native `Basis.standard` `#OV` Yates solver -/

private def loIdx (step p : ℕ) : ℕ :=
  p + (p / step) * step

private def hiIdx (step p : ℕ) : ℕ :=
  loIdx step p + step

private theorem loIdx_eq_block (step p : ℕ) :
    loIdx step p = step * (2 * (p / step)) + p % step := by
  have hdiv := Nat.div_add_mod p step
  unfold loIdx
  linarith [show step * (2 * (p / step)) = step * (p / step) + (p / step) * step by ring]

private theorem hiIdx_eq_block (step p : ℕ) :
    hiIdx step p = step * (2 * (p / step) + 1) + p % step := by
  unfold hiIdx
  rw [loIdx_eq_block]
  ring

private theorem hiIdx_lt_two_pow {d i p : ℕ} (hi : i < d) (hp : p < 2 ^ (d - 1)) :
    hiIdx (2 ^ i) p < 2 ^ d := by
  have hdiv : p / 2 ^ i * 2 ^ i + p % 2 ^ i = p := by
    rw [mul_comm]
    exact Nat.div_add_mod p (2 ^ i)
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    rw [← pow_succ', show d - 1 + 1 = d by omega]
  have hq_le : (p / 2 ^ i + 1) * 2 ^ i ≤ 2 ^ (d - 1) := by
    have hsplit : 2 ^ (d - 1) = 2 ^ (d - 1 - i) * 2 ^ i := by
      rw [← pow_add, show d - 1 - i + i = d - 1 by omega]
    rw [hsplit]
    exact Nat.mul_le_mul_right _ (Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hsplit]; exact hp))
  unfold hiIdx loIdx
  nlinarith

private theorem binDigit_block_bit {i q j : ℕ} (hj : j < 2 ^ i) (b : ℕ) (hb : b < 2) (r : ℕ) :
    ((2 ^ i * (2 * q + b) + j) / 2 ^ r) % 2 =
      if r < i then (j / 2 ^ r) % 2 else if r = i then b else (q / 2 ^ (r - i - 1)) % 2 := by
  split_ifs with hlt heq
  · have hsplit : 2 ^ i = 2 ^ r * 2 ^ (i - r) := by
      rw [← pow_add, show r + (i - r) = i by omega]
    have h2div : 2 ∣ 2 ^ (i - r) := dvd_pow_self 2 (by omega)
    rw [hsplit, show 2 ^ r * 2 ^ (i - r) * (2 * q + b) + j =
        j + (2 ^ (i - r) * (2 * q + b)) * 2 ^ r by ring,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos r), Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2div _), add_zero, Nat.mod_mod]
  · subst heq
    rw [show 2 ^ r * (2 * q + b) + j = j + (2 * q + b) * 2 ^ r by ring,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos r), Nat.div_eq_of_lt hj, zero_add,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  · have hsplit : 2 ^ r = 2 ^ i * (2 * 2 ^ (r - i - 1)) := by
      calc 2 ^ r = 2 ^ i * 2 ^ (r - i) := by rw [← pow_add, show i + (r - i) = r by omega]
        _ = 2 ^ i * (2 * 2 ^ (r - i - 1)) := by
            rw [← pow_succ', show r - i - 1 + 1 = r - i by omega]
    rw [hsplit, ← Nat.div_div_eq_div_mul,
      show 2 ^ i * (2 * q + b) + j = j + (2 * q + b) * 2 ^ i by ring,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hj, zero_add,
      ← Nat.div_div_eq_div_mul, show (2 * q + b) / 2 = q by omega]

private theorem binDigit_lo_hi {i q j : ℕ} (hj : j < 2 ^ i) (r : ℕ) :
    ((2 ^ i * (2 * q) + j) / 2 ^ r) % 2 =
        (if r < i then (j / 2 ^ r) % 2 else if r = i then 0 else (q / 2 ^ (r - i - 1)) % 2) ∧
      ((2 ^ i * (2 * q + 1) + j) / 2 ^ r) % 2 =
        (if r < i then (j / 2 ^ r) % 2 else if r = i then 1 else (q / 2 ^ (r - i - 1)) % 2) :=
  ⟨by simpa using binDigit_block_bit hj 0 (by decide) r, binDigit_block_bit hj 1 (by decide) r⟩

private theorem hiIdx_strictMono (step : ℕ) : StrictMono (hiIdx step) := by
  intro p₁ p₂ hp
  unfold hiIdx loIdx
  have hle : (p₁ / step) * step ≤ (p₂ / step) * step :=
    Nat.mul_le_mul_right step (Nat.div_le_div_right hp.le)
  omega

private theorem exists_hiIdx_iff {d i m : ℕ} (hi : i < d) (hm : m < 2 ^ d) :
    (∃ p < 2 ^ (d - 1), hiIdx (2 ^ i) p = m) ↔ (m / 2 ^ i) % 2 = 1 := by
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  constructor
  · rintro ⟨p, _, rfl⟩
    rw [hiIdx_eq_block]
    simpa using (binDigit_lo_hi (q := p / 2 ^ i) (Nat.mod_lt _ hpos) i).2
  · intro hbit
    set q := (m / 2 ^ i) / 2
    set j := m % 2 ^ i
    have hj : j < 2 ^ i := Nat.mod_lt m hpos
    have hm_eq : 2 ^ i * (2 * q + 1) + j = m := by
      have h1 := Nat.div_add_mod m (2 ^ i)
      have h2 : m / 2 ^ i = 2 * q + 1 := by dsimp [q]; omega
      rw [← h2]
      exact h1
    have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
      rw [← pow_succ', show d - 1 + 1 = d by omega]
    refine ⟨2 ^ i * q + j, by nlinarith, ?_⟩
    rw [hiIdx_eq_block, Nat.mul_add_div hpos, Nat.div_eq_of_lt hj, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hj, hm_eq]

private def MatchesOVPass (d pass m : ℕ) (a : List Bool) : Prop :=
  ∀ r < d, if r < pass then (a.getD r false = true → (m / 2 ^ r) % 2 = 1)
    else (a.getD r false).toNat = (m / 2 ^ r) % 2

private instance (d pass m : ℕ) (a : List Bool) : Decidable (MatchesOVPass d pass m a) :=
  @Nat.decidableBallLT d _ fun r _ =>
    if r < pass then inferInstance else inferInstance

private structure OVScatterEnv where
  d : ℕ
  baseF : ℕ

private word_enc_structure encOVScatterEnv : OVScatterEnv where
  d : wordWords, baseF : wordWords

private instance : WordEncoding OVScatterEnv := ⟨2, encOVScatterEnv⟩

private def ovScatterStep (x : OVScatterEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let i := Prod.snd x
  let _ ← Memory.read 0
  let mask ← radixEncodeProg ⟨2, env.d, 4 + i * env.d⟩
  let cell := env.baseF + mask
  let cur ← Memory.read cell
  Memory.write cell (cur + 1)
  pure (i + 1)

private abbrev OVScatterStepSafe (w : ℕ) (x : OVScatterEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let i := Prod.snd x
  let rArgs : RadixArgs := ⟨2, env.d, 4 + i * env.d⟩
  let mask := (Memory.spec 0).clientResult s (radixEncodeProg rArgs)
  let s₁ := (Memory.spec 0).clientState s (radixEncodeProg rArgs)
  let cell := env.baseF + mask
  Fits w 2 ∧ Fits w (4 + i * env.d) ∧ RadixEncodeSafe w rArgs s ∧
    Fits w cell ∧ Fits w (s₁.mem cell + 1) ∧ Fits w (i + 1)

private theorem ovScatterStep_realizes :
    Realizes .exact ovScatterStep (appendWords encOVScatterEnv wordWords) wordWords
      OVScatterStepSafe (fun _ _ => 0) := by
  unfold ovScatterStep
  realize [radixEncodeProg_realizes]
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

private structure OVPassEnv where
  baseF : ℕ
  step : ℕ

private word_enc_structure encOVPassEnv : OVPassEnv where
  baseF : wordWords, step : wordWords

private instance : WordEncoding OVPassEnv := ⟨2, encOVPassEnv⟩

private def ovPassStep (x : OVPassEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let p := Prod.snd x
  let lo := env.baseF + loIdx env.step p
  let hi := env.baseF + hiIdx env.step p
  let vHi ← Memory.read hi
  let vLo ← Memory.read lo
  Memory.write hi (vHi + vLo)
  pure (p + 1)

private abbrev OVPassStepSafe (w : ℕ) (x : OVPassEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let p := Prod.snd x
  let lo := env.baseF + loIdx env.step p
  let hi := env.baseF + hiIdx env.step p
  env.step ≠ 0 ∧ Fits w hi ∧ Fits w (s.mem hi + s.mem lo) ∧ Fits w (p + 1)

private theorem ovPassStep_realizes :
    Realizes .exact ovPassStep (appendWords encOVPassEnv wordWords) wordWords
      OVPassStepSafe (fun _ _ => 0) := by
  unfold ovPassStep hiIdx loIdx
  realize
  all_goals
    first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2
    | exact h.2.1.of_le (by
        unfold hiIdx loIdx
        have := Nat.div_mul_le_self d.2 d.1.step
        omega)

private structure OVOuterEnv where
  baseF : ℕ
  half : ℕ

private word_enc_structure encOVOuterEnv : OVOuterEnv where
  baseF : wordWords, half : wordWords

private instance : WordEncoding OVOuterEnv := ⟨2, encOVOuterEnv⟩

private def ovOuterStep (x : OVOuterEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let step := Prod.snd x
  let _ ← Memory.read 0
  let _ ← iterate ovPassStep ⟨env.baseF, step⟩ env.half 0
  pure (step + step)

private abbrev OVOuterStepSafe (w : ℕ) (x : OVOuterEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let step := Prod.snd x
  iterationSafe ovPassStep OVPassStepSafe w ⟨env.baseF, step⟩ env.half 0 s ∧
    Fits w (step + step)

private theorem ovOuterStep_realizes :
    Realizes .exact ovOuterStep (appendWords encOVOuterEnv wordWords) wordWords
      OVOuterStepSafe (fun _ _ => 0) := by
  unfold ovOuterStep
  realize [ovPassStep_realizes]
  · exact iterationSafe_imp h.1 (fun _ => rfl) (fun _ _ hs => hs)
  · exact h.2

private structure OVQueryEnv where
  d : ℕ
  qBase : ℕ
  twoPowD : ℕ
  baseF : ℕ
  outBase : ℕ

private word_enc_structure encOVQueryEnv : OVQueryEnv where
  d : wordWords, qBase : wordWords, twoPowD : wordWords, baseF : wordWords, outBase : wordWords

private instance : WordEncoding OVQueryEnv := ⟨5, encOVQueryEnv⟩

private def ovQueryStep (x : OVQueryEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let j := Prod.snd x
  let _ ← Memory.read 0
  let maskB ← radixEncodeProg ⟨2, env.d, env.qBase + j * env.d⟩
  let compB := (env.twoPowD - 1) - maskB
  let ans ← Memory.read (env.baseF + compB)
  Memory.write (env.outBase + 1 + j) ans
  pure (j + 1)

private abbrev OVQueryStepSafe (w : ℕ) (x : OVQueryEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let j := Prod.snd x
  let rArgs : RadixArgs := ⟨2, env.d, env.qBase + j * env.d⟩
  let maskB := (Memory.spec 0).clientResult s (radixEncodeProg rArgs)
  let compB := (env.twoPowD - 1) - maskB
  Fits w 2 ∧ Fits w (env.qBase + j * env.d) ∧ RadixEncodeSafe w rArgs s ∧
    1 ≤ env.twoPowD ∧ maskB ≤ env.twoPowD - 1 ∧
    Fits w (env.baseF + compB) ∧ Fits w (env.outBase + 1 + j) ∧ Fits w (j + 1)

private theorem ovQueryStep_realizes :
    Realizes .exact ovQueryStep (appendWords encOVQueryEnv wordWords) wordWords
      OVQueryStepSafe (fun _ _ => 0) := by
  unfold ovQueryStep
  realize [radixEncodeProg_realizes]
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2

private structure OVHeader where
  d : ℕ
  nA : ℕ
  nB : ℕ

private word_enc_structure encOVHeader : OVHeader where
  d : wordWords, nA : wordWords, nB : wordWords

private instance : WordEncoding OVHeader := ⟨3, encOVHeader⟩

private def ovZetaProg (hdr : OVHeader) : Memory.Prog ℕ := do
  let twoPowD ← powProg (2, hdr.d)
  let baseF ← Memory.alloc twoPowD
  let _ ← iterate ovScatterStep ⟨hdr.d, baseF⟩ hdr.nA 0
  let half ← pure (twoPowD / 2)
  let _ ← iterate ovOuterStep ⟨baseF, half⟩ hdr.d 1
  let outLen ← pure (hdr.nB + 1)
  let outBase ← Memory.allocDirty outLen
  Memory.write outBase hdr.nB
  let qBase ← pure (4 + hdr.nA * hdr.d)
  let _ ← iterate ovQueryStep ⟨hdr.d, qBase, twoPowD, baseF, outBase⟩ hdr.nB 0
  pure outBase

private abbrev OVZetaSafe (w : ℕ) (hdr : OVHeader) (s : Memory.State) : Prop :=
  let twoPowD := (Memory.spec 0).clientResult s (powProg (2, hdr.d))
  let s₁ := (Memory.spec 0).clientState s (powProg (2, hdr.d))
  let baseF := s₁.frontier
  let s₂ : Memory.State := ⟨clear s₁.mem baseF twoPowD, baseF + twoPowD⟩
  let s₃ := (Memory.spec 0).clientState s₂ (iterate ovScatterStep ⟨hdr.d, baseF⟩ hdr.nA 0)
  let s₄ := (Memory.spec 0).clientState s₃ (iterate ovOuterStep ⟨baseF, twoPowD / 2⟩ hdr.d 1)
  let outBase := s₄.frontier
  let s₅ : Memory.State := ⟨s₄.mem, outBase + (hdr.nB + 1)⟩
  let s₆ : Memory.State := ⟨Function.update s₅.mem outBase hdr.nB, s₅.frontier⟩
  Fits w 4 ∧ PowProgSafe w (2, hdr.d) s ∧
    iterationSafe ovScatterStep OVScatterStepSafe w ⟨hdr.d, baseF⟩ hdr.nA 0 s₂ ∧
    iterationSafe ovOuterStep OVOuterStepSafe w ⟨baseF, twoPowD / 2⟩ hdr.d 1 s₃ ∧
    Fits w (hdr.nB + 1) ∧ Fits w (4 + hdr.nA * hdr.d) ∧
    iterationSafe ovQueryStep OVQueryStepSafe w
      ⟨hdr.d, 4 + hdr.nA * hdr.d, twoPowD, baseF, outBase⟩ hdr.nB 0 s₆

private theorem ovZetaProg_realizes :
    Realizes .exact ovZetaProg encOVHeader wordWords OVZetaSafe (fun _ _ => 0) := by
  unfold ovZetaProg
  realize [powProg_realizes, ovScatterStep_realizes, ovOuterStep_realizes, ovQueryStep_realizes]
  all_goals
    first
    | exact h.1.of_le (by omega)
    | exact h.2.1
    | exact iterationSafe_imp h.2.2.1 (fun _ => rfl) (fun _ _ hs => hs)
    | exact by omega
    | exact iterationSafe_imp h.2.2.2.1 (fun _ => rfl) (fun _ _ hs => hs)
    | exact h.2.2.2.2.1
    | exact h.2.2.2.2.2.1
    | exact iterationSafe_imp h.2.2.2.2.2.2 (fun _ => rfl) (fun _ _ hs => hs)

private theorem geom_sum_two_pow (d : ℕ) :
    evalRadix 2 d (fun _ => 1) = 2 ^ d - 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [evalRadix_succ, ih, one_mul, pow_succ']
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega

private theorem comp_vecBitMask_eq (d : ℕ) (b : List Bool) :
    (2 ^ d - 1) - evalRadix 2 d (fun k => (b.getD k false).toNat) =
      evalRadix 2 d (fun k => 1 - (b.getD k false).toNat) := by
  have hsum : evalRadix 2 d (fun k => (b.getD k false).toNat) +
      evalRadix 2 d (fun k => 1 - (b.getD k false).toNat) = 2 ^ d - 1 := by
    rw [← geom_sum_two_pow d]
    unfold evalRadix
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    cases hb : b.getD k false
    · simp
    · simp
  omega

private theorem ovScatter_spec (A : List (List Bool)) (d baseF : ℕ) {w : ℕ} (s₂ : Memory.State)
    (hs₂_fr : s₂.frontier = baseF + 2 ^ d)
    (hbaseF_ge : 4 + A.length * d ≤ baseF)
    (hs₂_zero : ∀ m < 2 ^ d, s₂.mem (baseF + m) = 0)
    (hmemA : ∀ i (hi : i < A.length), ∀ k < d,
      s₂.mem (4 + i * d + k) = (A[i].getD k false).toNat)
    (hfit_env : Fits w (baseF + 2 ^ d) ∧ Fits w (A.length + 2)) :
    iterationSafe ovScatterStep OVScatterStepSafe w ⟨d, baseF⟩ A.length 0 s₂ ∧
      Memory.FramedTriple w s₂ (iterate ovScatterStep ⟨d, baseF⟩ A.length 0)
        ((d + 3) * A.length) (Set.Ico baseF (baseF + 2 ^ d)) fun _ t =>
          t.frontier = s₂.frontier ∧
          ∀ m < 2 ^ d, t.mem (baseF + m) = A.countP fun a => decide (MatchesOVPass d 0 m a) := by
  have hpow2_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  refine Memory.FramedTriple.iterate (w := w)
    (fun i cur t => cur = i ∧ t.frontier = s₂.frontier ∧
      ∀ m < 2 ^ d, t.mem (baseF + m) =
        (A.take i).countP fun a => decide (MatchesOVPass d 0 m a))
    ⟨rfl, rfl, fun m hm => by simp [hs₂_zero m hm]⟩
    (fun i hi cur t ⟨hcur, ht_fr, ht_arr⟩ ⟨_, hframe⟩ => ?_)
    fun _ t ⟨_, ht_fr, harr⟩ _ =>
      ⟨ht_fr, fun m hm => by rw [harr m hm, List.take_of_length_le le_rfl]⟩
  subst cur
  have hvec_mem : ∀ k < d, t.mem (4 + i * d + k) = (A[i].getD k false).toNat := by
    intro k hk
    have hlt_base : 4 + i * d + k < baseF := by
      have : i * d + k < A.length * d := by
        calc i * d + k < i * d + d := Nat.add_lt_add_left hk _
          _ = (i + 1) * d := by ring
          _ ≤ A.length * d := Nat.mul_le_mul_right d hi
      omega
    rw [hframe (4 + i * d + k) (by omega) (by simp [Set.mem_Ico]; omega)]
    exact hmemA i hi k hk
  have hrad_dig : ∀ k < d, t.mem (4 + i * d + k) < 2 := by
    intro k hk; rw [hvec_mem k hk]; cases A[i].getD k false <;> decide
  have hrad_fr : 4 + i * d + d ≤ t.frontier := by
    have : (i + 1) * d ≤ A.length * d := Nat.mul_le_mul_right d hi
    linarith
  obtain ⟨hr_safe, hr_ft⟩ := radixEncodeProg_spec (w := w) ⟨2, d, 4 + i * d⟩ t (by dsimp; omega)
    hrad_fr hrad_dig
    (hfit_env.1.of_le (by
      have : (i + 1) * d ≤ A.length * d := Nat.mul_le_mul_right d hi
      dsimp only; linarith))
    (hfit_env.1.of_le (by dsimp only; omega))
  have hr_post := hr_ft.post
  rw [clientResult_width, clientState_width] at hr_post
  let mask := evalRadix 2 d (fun k => (A[i].getD k false).toNat)
  have hmask_eq : evalRadix 2 d (fun k => t.mem (4 + i * d + k)) = mask :=
    evalRadix_congr fun k hk => hvec_mem k hk
  have hmask_lt : mask < 2 ^ d :=
    evalRadix_lt_pow fun k _ => by cases A[i].getD k false <;> decide
  have hcur_le : t.mem (baseF + mask) ≤ i := by
    rw [ht_arr mask hmask_lt]
    exact List.countP_le_length.trans (by simp [hi.le])
  have hs_step : OVScatterStepSafe w (⟨d, baseF⟩, i) t := by
    dsimp only [OVScatterStepSafe]
    rw [hr_post.1, hr_post.2]
    dsimp only at hmask_eq ⊢
    rw [hmask_eq]
    exact ⟨hfit_env.1.of_le (by omega),
      hfit_env.1.of_le (by
        have : i * d ≤ A.length * d := Nat.mul_le_mul_right d hi.le
        linarith),
      hr_safe,
      hfit_env.1.of_le (by omega),
      hfit_env.2.of_le (by omega),
      hfit_env.2.of_le (by omega)⟩
  refine ⟨hs_step, ?_⟩
  have hfr0_pos : 0 < t.frontier := by omega
  have hr_ft' : Memory.FramedTriple w t (radixEncodeProg ⟨2, d, 4 + i * d⟩) d ∅
      fun r t' => r = mask ∧ t' = t := by
    simpa only [hmask_eq] using hr_ft
  have hcell_lt : baseF + mask < t.frontier := by omega
  have hfit_inc : Fits w (t.mem (baseF + mask) + 1) := hfit_env.2.of_le (by omega)
  unfold ovScatterStep
  framed_triple
  refine ⟨rfl, ht_fr, fun m hm => ?_⟩
  dsimp only
  have hmatch_iff (a : List Bool) :
      MatchesOVPass d 0 m a ↔ evalRadix 2 d (fun k => (a.getD k false).toNat) = m := by
    rw [evalRadix_eq_iff_digits (by decide)
      (fun k _ => by cases a.getD k false <;> decide) hm]
    unfold MatchesOVPass
    refine forall₂_congr fun r _ => ?_
    simp
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.countP_append,
    List.countP_singleton]
  by_cases hm_eq : m = mask
  · subst hm_eq
    rw [Function.update_self, ht_arr mask hmask_lt,
      decide_eq_true ((hmatch_iff _).mpr rfl)]
    simp
  · rw [Function.update_of_ne (by omega), ht_arr m hm,
      decide_eq_false (mt (hmatch_iff _).mp (Ne.symm hm_eq))]
    simp

private theorem matchesOVPass_succ_countP_hiIdx (A : List (List Bool)) {d pass q : ℕ}
    (hpass : pass < d) :
    (A.countP fun a => decide (MatchesOVPass d (pass + 1) (hiIdx (2 ^ pass) q) a)) =
      (A.countP fun a => decide (MatchesOVPass d pass (hiIdx (2 ^ pass) q) a)) +
        (A.countP fun a => decide (MatchesOVPass d pass (loIdx (2 ^ pass) q) a)) := by
  have hdig := fun r => binDigit_lo_hi (q := q / 2 ^ pass) (Nat.mod_lt q (Nat.two_pow_pos pass)) r
  refine countP_disjoint_or A _ _ _ (fun a _ => ?_) (fun a _ => ?_)
  · unfold MatchesOVPass
    constructor
    · intro hall
      rcases Bool.dichotomy (a.getD pass false) with ha0 | ha1
      · right
        intro r hr
        have h_r := hall r hr
        have hpair := hdig r
        rw [← loIdx_eq_block, ← hiIdx_eq_block] at hpair
        by_cases hrp : r = pass
        · subst hrp
          have hb0 := hpair.1
          simp only [↓reduceIte] at hb0
          rw [ha0]
          simp [hb0]
        · have heq_dig : (loIdx (2 ^ pass) q / 2 ^ r) % 2 = (hiIdx (2 ^ pass) q / 2 ^ r) % 2 := by
            rw [hpair.1, hpair.2]
            simp [hrp]
          rw [heq_dig]
          split_ifs at h_r ⊢ <;> first | exact h_r | omega
      · left
        intro r hr
        have h_r := hall r hr
        by_cases hrp : r = pass
        · subst hrp
          have hb1 := (hdig r).2
          rw [← hiIdx_eq_block] at hb1
          simp only [↓reduceIte] at hb1
          rw [ha1]
          simp [hb1]
        · split_ifs at h_r ⊢ <;> first | exact h_r | omega
    · rintro (h1 | h0) r hr
      · have h_r := h1 r hr
        by_cases hrp : r = pass
        · subst hrp
          have hb1 := (hdig r).2
          rw [← hiIdx_eq_block] at hb1
          simp only [↓reduceIte] at hb1
          simp [hb1]
        · split_ifs at h_r ⊢ <;> first | exact h_r | omega
      · have h_r := h0 r hr
        have hpair := hdig r
        rw [← loIdx_eq_block, ← hiIdx_eq_block] at hpair
        by_cases hrp : r = pass
        · subst hrp
          have hb1 := hpair.2
          simp only [↓reduceIte] at hb1
          simp [hb1]
        · have heq_dig : (loIdx (2 ^ pass) q / 2 ^ r) % 2 = (hiIdx (2 ^ pass) q / 2 ^ r) % 2 := by
            rw [hpair.1, hpair.2]
            simp [hrp]
          rw [← heq_dig]
          split_ifs at h_r ⊢ <;> first | exact h_r | omega
  · rintro ⟨h1, h0⟩
    have hb1 := h1 pass hpass
    have hb0 := h0 pass hpass
    have hpair := hdig pass
    rw [← loIdx_eq_block, ← hiIdx_eq_block] at hpair
    simp only [lt_irrefl, ↓reduceIte] at hpair hb0 hb1
    rw [hpair.1] at hb0
    rw [hpair.2] at hb1
    omega

private theorem ovPass_spec (A : List (List Bool)) (d baseF pass : ℕ) (hpass : pass < d)
    {w : ℕ} (t : Memory.State) (ht_fr : baseF + 2 ^ d ≤ t.frontier)
    (ht_arr : ∀ m < 2 ^ d, t.mem (baseF + m) = A.countP fun a => decide (MatchesOVPass d pass m a))
    (hfit_env : Fits w (baseF + 2 ^ d) ∧ Fits w A.length) :
    iterationSafe ovPassStep OVPassStepSafe w ⟨baseF, 2 ^ pass⟩ (2 ^ d / 2) 0 t ∧
      Memory.FramedTriple w t (iterate ovPassStep ⟨baseF, 2 ^ pass⟩ (2 ^ d / 2) 0)
        (3 * (2 ^ d / 2)) (Set.Ico baseF (baseF + 2 ^ d)) fun _ t' =>
          t'.frontier = t.frontier ∧
          ∀ m < 2 ^ d, t'.mem (baseF + m) =
            A.countP fun a => decide (MatchesOVPass d (pass + 1) m a) := by
  have hhalf : 2 ^ d / 2 = 2 ^ (d - 1) := by
    simpa only [pow_one] using Nat.pow_div (show 1 ≤ d by omega) (by decide)
  refine Memory.FramedTriple.iterate (w := w)
    (fun q cur u => cur = q ∧ u.frontier = t.frontier ∧
      ∀ m < 2 ^ d, u.mem (baseF + m) =
        if ∃ r < q, hiIdx (2 ^ pass) r = m then
          A.countP fun a => decide (MatchesOVPass d (pass + 1) m a)
        else A.countP fun a => decide (MatchesOVPass d pass m a))
    ⟨rfl, rfl, fun m hm => by simpa using ht_arr m hm⟩
    (fun q hq cur u ⟨hcur, hu_fr, hu_arr⟩ _ => ?_)
    fun _ t' ⟨_, ht'_fr, harr'⟩ _ =>
      ⟨ht'_fr, fun m hm => by
        rw [harr' m hm]
        simp only [hhalf, exists_hiIdx_iff hpass hm]
        by_cases hbit : (m / 2 ^ pass) % 2 = 1
        · simp [hbit]
        · rw [ite_eq_right hbit]
          refine List.countP_congr fun a _ => ?_
          simp only [decide_eq_true_eq]
          unfold MatchesOVPass
          refine forall₂_congr fun r _ => ?_
          by_cases hrp : r = pass
          · subst hrp
            have hbit0 : (m / 2 ^ r) % 2 = 0 := by
              rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ r) with h0 | h1
              · exact h0
              · exact absurd h1 hbit
            simp only [Nat.lt_succ_self, lt_irrefl, ↓reduceIte, hbit0]
            cases a.getD r false <;> decide
          · split_ifs <;> first | rfl | omega⟩
  subst cur
  have hq' : q < 2 ^ (d - 1) := hhalf ▸ hq
  have hhi_lt : hiIdx (2 ^ pass) q < 2 ^ d := hiIdx_lt_two_pow hpass hq'
  have hlo_lt : loIdx (2 ^ pass) q < 2 ^ d := by
    unfold hiIdx at hhi_lt
    have := Nat.two_pow_pos pass
    omega
  have hnot_hi : ¬∃ r < q, hiIdx (2 ^ pass) r = hiIdx (2 ^ pass) q := by
    rintro ⟨r, hr, heq⟩
    exact Nat.ne_of_lt (hiIdx_strictMono (2 ^ pass) hr) heq
  have hnot_lo : ¬∃ r < q, hiIdx (2 ^ pass) r = loIdx (2 ^ pass) q := by
    rintro ⟨r, _, heq⟩
    have hb1 := (binDigit_lo_hi (q := r / 2 ^ pass)
      (Nat.mod_lt r (Nat.two_pow_pos pass)) pass).2
    have hb0 := (binDigit_lo_hi (q := q / 2 ^ pass)
      (Nat.mod_lt q (Nat.two_pow_pos pass)) pass).1
    rw [← hiIdx_eq_block, heq, loIdx_eq_block] at hb1
    simp only [lt_irrefl, ↓reduceIte] at hb0 hb1
    omega
  have hmem_hi : u.mem (baseF + hiIdx (2 ^ pass) q) =
      A.countP fun a => decide (MatchesOVPass d pass (hiIdx (2 ^ pass) q) a) := by
    simpa [hnot_hi] using hu_arr _ hhi_lt
  have hmem_lo : u.mem (baseF + loIdx (2 ^ pass) q) =
      A.countP fun a => decide (MatchesOVPass d pass (loIdx (2 ^ pass) q) a) := by
    simpa [hnot_lo] using hu_arr _ hlo_lt
  have hsum_eq : u.mem (baseF + hiIdx (2 ^ pass) q) + u.mem (baseF + loIdx (2 ^ pass) q) =
      A.countP fun a => decide (MatchesOVPass d (pass + 1) (hiIdx (2 ^ pass) q) a) := by
    rw [hmem_hi, hmem_lo, matchesOVPass_succ_countP_hiIdx A hpass]
  have hsum_le : u.mem (baseF + hiIdx (2 ^ pass) q) + u.mem (baseF + loIdx (2 ^ pass) q) ≤
      A.length := hsum_eq ▸ List.countP_le_length
  have hhi_fr : baseF + hiIdx (2 ^ pass) q < u.frontier := by omega
  have hlo_fr : baseF + loIdx (2 ^ pass) q < u.frontier := by omega
  have hfit_sum : Fits w (u.mem (baseF + hiIdx (2 ^ pass) q) +
      u.mem (baseF + loIdx (2 ^ pass) q)) := hfit_env.2.of_le hsum_le
  refine ⟨⟨Nat.ne_of_gt (Nat.two_pow_pos pass),
    hfit_env.1.of_le (by dsimp only; omega), hfit_sum,
    hfit_env.1.of_le (by dsimp only; have : 2 ^ d / 2 ≤ 2 ^ d := Nat.div_le_self _ _; omega)⟩, ?_⟩
  unfold ovPassStep
  framed_triple
  refine ⟨rfl, hu_fr, fun m hm => ?_⟩
  dsimp only
  by_cases hm_eq : m = hiIdx (2 ^ pass) q
  · subst hm_eq
    rw [Function.update_self, hsum_eq, ite_eq_left ⟨q, Nat.lt_succ_self q, rfl⟩]
  · rw [Function.update_of_ne (by omega), hu_arr m hm]
    simp only [Nat.exists_lt_succ_right, Ne.symm hm_eq, or_false]

private theorem framedTriple_read0_call_pure {w c : ℕ} {t : Memory.State} {α β : Type}
    {S : Set ℕ} {p : Memory.Prog α} {Q : α → Memory.State → Prop} {R : β → Memory.State → Prop}
    (h0 : 0 < t.frontier) (hp : Memory.FramedTriple w t p c S Q) {b : β}
    (hcont : ∀ r t', Q r t' → R b t') :
    Memory.FramedTriple w t (do let _ ← Memory.read 0; let _ ← p; pure b) (1 + c) S R :=
  Memory.FramedTriple.mono (by omega) (fun _ _ => id)
    (Memory.FramedTriple.read_bind h0
      (Memory.FramedTriple.call hp subset_rfl fun r t' hr _ =>
        Memory.FramedTriple.pure (c := 0) (hcont r t' hr)))

private theorem ovYates_spec (A : List (List Bool)) (d baseF : ℕ) {w : ℕ} (s₃ : Memory.State)
    (hs₃_fr : baseF + 2 ^ d ≤ s₃.frontier)
    (hs₃_arr : ∀ m < 2 ^ d, s₃.mem (baseF + m) = A.countP fun a => decide (MatchesOVPass d 0 m a))
    (hfit_env : Fits w (baseF + 2 ^ d) ∧ Fits w A.length) :
    iterationSafe ovOuterStep OVOuterStepSafe w ⟨baseF, 2 ^ d / 2⟩ d 1 s₃ ∧
      Memory.FramedTriple w s₃ (iterate ovOuterStep ⟨baseF, 2 ^ d / 2⟩ d 1)
        ((1 + 3 * (2 ^ d / 2)) * d) (Set.Ico baseF (baseF + 2 ^ d)) fun _ t =>
          t.frontier = s₃.frontier ∧
          ∀ m < 2 ^ d, t.mem (baseF + m) = A.countP fun a => decide (MatchesOVPass d d m a) := by
  refine Memory.FramedTriple.iterate (w := w)
    (fun pass step t => step = 2 ^ pass ∧ t.frontier = s₃.frontier ∧
      ∀ m < 2 ^ d, t.mem (baseF + m) = A.countP fun a => decide (MatchesOVPass d pass m a))
    ⟨by simp, rfl, hs₃_arr⟩
    (fun pass hpass step t ⟨hstep, ht_fr, ht_arr⟩ _ => ?_)
    fun _ t ⟨_, ht_fr, harr⟩ _ => ⟨ht_fr, harr⟩
  subst step
  obtain ⟨hpass_safe, hpass_ft⟩ := ovPass_spec A d baseF pass hpass t (by omega) ht_arr hfit_env
  have hfit_step2 : Fits w (2 ^ pass + 2 ^ pass) :=
    hfit_env.1.of_le (by
      have : 2 ^ (pass + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hpass
      rw [pow_succ'] at this
      omega)
  refine ⟨⟨hpass_safe, hfit_step2⟩, ?_⟩
  have hfr0_pos : 0 < t.frontier := by have := Nat.one_le_two_pow (n := d); omega
  exact framedTriple_read0_call_pure hfr0_pos hpass_ft fun _ _ ht' =>
    ⟨by rw [pow_succ']; ring, ht'.1.trans ht_fr, ht'.2⟩

private theorem matchesOVPass_comp_countP_eq (p : List (List Bool) × List (List Bool))
    {j : ℕ} (hj : j < p.snd.length) :
    let d := OV.dim p
    let compB := (2 ^ d - 1) - evalRadix 2 d (fun k => (p.snd[j].getD k false).toNat)
    (p.fst.countP fun a => decide (MatchesOVPass d d compB a)) = (sharpOV p).getD j 0 := by
  intro d compB
  have hj_len : j < (sharpOV p).length := by simp [sharpOV, hj]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_len]
  dsimp only [Option.getD]
  simp only [sharpOV, List.getElem_map]
  refine List.countP_congr fun a ha => ?_
  simp only [decide_eq_true_eq]
  have ha_len : a.length ≤ d := le_listMax (f := List.length) (List.mem_append_left _ ha)
  have hcomp_dig : ∀ r < d, (compB / 2 ^ r) % 2 = 1 - (p.snd[j].getD r false).toNat := by
    intro r hr
    dsimp [compB]
    rw [comp_vecBitMask_eq]
    exact evalRadix_div_mod (by decide) (fun k _ => by cases p.snd[j].getD k false <;> decide) hr
  rw [OV.orthogonal_iff_forall_lt]
  unfold MatchesOVPass
  constructor
  · intro h r hr
    have hr_d : r < d := lt_of_lt_of_le hr ha_len
    have h_r := h r hr_d
    simp only [hr_d, ↓reduceIte, hcomp_dig r hr_d] at h_r
    rcases Bool.dichotomy (a.getD r false) with ha0 | ha1
    · exact Or.inl ha0
    · rcases Bool.dichotomy (p.snd[j].getD r false) with hb0 | hb1
      · exact Or.inr hb0
      · exfalso
        rw [hb1] at h_r
        exact absurd (h_r ha1) (by decide)
  · intro h r hr
    simp only [hr, ↓reduceIte, hcomp_dig r hr]
    rcases lt_or_ge r a.length with hr_a | hr_ge
    · intro ha1
      rcases h r hr_a with ha0 | hb0
      · rw [ha0] at ha1
        cases ha1
      · rw [hb0]
        rfl
    · intro ha_true
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hr_ge] at ha_true
      cases ha_true

private theorem ovQuery_spec (p : List (List Bool) × List (List Bool)) (baseF outBase : ℕ) {w : ℕ}
    (s₆ : Memory.State)
    (hout_eq : outBase = baseF + 2 ^ OV.dim p)
    (hs₆_fr : s₆.frontier = outBase + (p.snd.length + 1))
    (hs₆_out0 : s₆.mem outBase = p.snd.length)
    (hbaseF_ge : 4 + (p.fst.length + p.snd.length) * OV.dim p ≤ baseF)
    (hs₆_memB : ∀ j (hj : j < p.snd.length), ∀ k < OV.dim p,
      s₆.mem (4 + p.fst.length * OV.dim p + j * OV.dim p + k) = (p.snd[j].getD k false).toNat)
    (hs₆_freq : ∀ m < 2 ^ OV.dim p,
      s₆.mem (baseF + m) = p.fst.countP fun a => decide (MatchesOVPass (OV.dim p) (OV.dim p) m a))
    (hfit_env : Fits w (outBase + (p.snd.length + 1)) ∧ Fits w p.fst.length) :
    let d := OV.dim p
    iterationSafe ovQueryStep OVQueryStepSafe w
      ⟨d, 4 + p.fst.length * d, 2 ^ d, baseF, outBase⟩ p.snd.length 0 s₆ ∧
      Memory.FramedTriple w s₆
        (iterate ovQueryStep ⟨d, 4 + p.fst.length * d, 2 ^ d, baseF, outBase⟩ p.snd.length 0)
        ((d + 3) * p.snd.length) (Set.Ico (outBase + 1) (outBase + 1 + p.snd.length)) fun _ t =>
          t.mem outBase = p.snd.length ∧
          ∀ j, j < p.snd.length → t.mem (outBase + 1 + j) = (sharpOV p).getD j 0 := by
  intro d
  have hpow2_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  refine Memory.FramedTriple.iterate (w := w)
    (fun j cur t => cur = j ∧ t.frontier = s₆.frontier ∧ t.mem outBase = p.snd.length ∧
      ∀ r, r < j → t.mem (outBase + 1 + r) = (sharpOV p).getD r 0)
    ⟨rfl, rfl, hs₆_out0, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
    (fun j hj cur t ⟨hcur, ht_fr, ht_out0, ht_prev⟩ ⟨_, hframe⟩ => ?_)
    fun _ t ⟨_, _, ht_out0, ht_prev⟩ _ => ⟨ht_out0, ht_prev⟩
  subst cur
  have hmul_split : (p.fst.length + p.snd.length) * d = p.fst.length * d + p.snd.length * d :=
    Nat.add_mul _ _ _
  have hj_end : (j + 1) * d ≤ p.snd.length * d := Nat.mul_le_mul_right d hj
  have hvecB : ∀ k < d,
      t.mem (4 + p.fst.length * d + j * d + k) = (p.snd[j].getD k false).toNat := by
    intro k hk
    have hlt_out : 4 + p.fst.length * d + j * d + k < outBase := by
      have : j * d + k < p.snd.length * d := by nlinarith
      dsimp only [d] at *
      omega
    rw [hframe (4 + p.fst.length * d + j * d + k) (by omega) (by simp [Set.mem_Ico]; omega)]
    exact hs₆_memB j hj k hk
  have hrad_dig : ∀ k < d, t.mem (4 + p.fst.length * d + j * d + k) < 2 := fun k hk => by
    rw [hvecB k hk]
    cases p.snd[j].getD k false <;> decide
  obtain ⟨hr_safe, hr_ft⟩ := radixEncodeProg_spec (w := w)
    ⟨2, d, 4 + p.fst.length * d + j * d⟩ t (by dsimp; omega)
    (by dsimp only [d] at *; linarith) hrad_dig
    (hfit_env.1.of_le (by dsimp only [d] at *; linarith))
    (hfit_env.1.of_le (by dsimp only [d] at *; omega))
  have hr_post := hr_ft.post
  rw [clientResult_width, clientState_width] at hr_post
  let maskB := evalRadix 2 d (fun k => (p.snd[j].getD k false).toNat)
  have hmask_eq : evalRadix 2 d (fun k => t.mem (4 + p.fst.length * d + j * d + k)) = maskB :=
    evalRadix_congr fun k hk => hvecB k hk
  have hmask_lt : maskB < 2 ^ d :=
    evalRadix_lt_pow fun k _ => by cases p.snd[j].getD k false <;> decide
  let compB := (2 ^ d - 1) - maskB
  have hcomp_lt : compB < 2 ^ d := by omega
  have hfreq_val : t.mem (baseF + compB) =
      p.fst.countP fun a => decide (MatchesOVPass d d compB a) := by
    rw [hframe (baseF + compB) (by dsimp only [d] at *; omega) (by
      simp only [Set.mem_Ico]; dsimp only [d] at *; omega)]
    exact hs₆_freq compB hcomp_lt
  have horth_eq := matchesOVPass_comp_countP_eq p hj
  have hcnt_le : t.mem (baseF + compB) ≤ p.fst.length := hfreq_val ▸ List.countP_le_length
  have hs_q : OVQueryStepSafe w
      (⟨d, 4 + p.fst.length * d, 2 ^ d, baseF, outBase⟩, j) t := by
    dsimp only [OVQueryStepSafe]
    rw [hr_post.1]
    dsimp only at hmask_eq ⊢
    rw [hmask_eq]
    exact ⟨hfit_env.1.of_le (by dsimp only [d] at *; omega),
      hfit_env.1.of_le (by dsimp only [d] at *; nlinarith), hr_safe, hpow2_pos, by omega,
      hfit_env.1.of_le (by dsimp only [d] at *; omega),
      hfit_env.1.of_le (by omega), hfit_env.1.of_le (by omega)⟩
  refine ⟨hs_q, ?_⟩
  have hfr0_pos : 0 < t.frontier := by omega
  have hr_ft' : Memory.FramedTriple w t (radixEncodeProg ⟨2, d, 4 + p.fst.length * d + j * d⟩) d ∅
      fun r t' => r = maskB ∧ t' = t := by
    simpa only [hmask_eq] using hr_ft
  have hread_fr : baseF + compB < t.frontier := by dsimp only [d] at *; omega
  have hwrite_fr : outBase + 1 + j < t.frontier := by omega
  have hfit_ans : Fits w (t.mem (baseF + compB)) := hfit_env.2.of_le hcnt_le
  unfold ovQueryStep
  framed_triple
  refine ⟨rfl, ht_fr, ?_, fun r hr => ?_⟩
  · dsimp only
    rw [Function.update_of_ne (by omega), ht_out0]
  · dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · rw [Function.update_of_ne (by omega)]
      exact ht_prev r hlt
    · rw [Function.update_self, hfreq_val, horth_eq]

private theorem init_mem_flatBlock {α β : Type*} (hdr : List ℕ) (xs : List α) (ys : List β)
    (d : ℕ) (fx : α → ℕ → ℕ) (fy : β → ℕ → ℕ) :
    let enc := hdr ++ (xs.flatMap fun a => (List.range d).map (fx a)) ++
      (ys.flatMap fun b => (List.range d).map (fy b))
    let s₀ := Memory.State.init enc
    (∀ i (hi : i < xs.length), ∀ k < d, s₀.mem (1 + hdr.length + i * d + k) = fx xs[i] k) ∧
    (∀ j (hj : j < ys.length), ∀ k < d,
      s₀.mem (1 + hdr.length + xs.length * d + j * d + k) = fy ys[j] k) := by
  intro enc s₀
  have hlen1 : (xs.flatMap fun a => (List.range d).map (fx a)).length = xs.length * d :=
    length_flatMap_range _ _ _
  refine ⟨fun i hi k hk => ?_, fun j hj k hk => ?_⟩
  · rw [show 1 + hdr.length + i * d + k = 1 + (hdr.length + (i * d + k)) by omega]
    refine init_mem_of_getElem? ?_
    dsimp only [enc]
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left (by
        rw [hlen1]
        have : (i + 1) * d ≤ xs.length * d := Nat.mul_le_mul_right d hi
        nlinarith)]
    exact getElem?_flatMap_range xs d fx hi hk
  · rw [show 1 + hdr.length + xs.length * d + j * d + k =
        1 + (hdr.length + (xs.length * d + (j * d + k))) by omega]
    refine init_mem_of_getElem? ?_
    dsimp only [enc]
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_right (by rw [hlen1]; omega),
      hlen1, Nat.add_sub_cancel_left]
    exact getElem?_flatMap_range ys d fy hj hk

private theorem outputList_eq_of_mem_getD {mem : ℕ → ℕ} {outBase : ℕ} {xs : List ℕ}
    (h0 : mem outBase = xs.length)
    (helem : ∀ j < xs.length, mem (outBase + 1 + j) = xs.getD j 0) :
    outputList mem outBase = xs := by
  rw [outputList_eq_iff]
  refine ⟨h0, fun j => ?_⟩
  rw [helem j.val j.isLt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt]
  rfl

private theorem ovZetaProg_spec (p : List (List Bool) × List (List Bool)) {w : ℕ}
    (hfit : OVFitsWidth p w) :
    let d := OV.dim p
    let hdr : OVHeader := ⟨d, p.fst.length, p.snd.length⟩
    let s₀ := Memory.State.init (encodeOVFlat p)
    let budget := 5 * (p.fst.length * (d + 1) + (d + 1) * 2 ^ d + p.snd.length * (d + 1) + 1)
    OVZetaSafe w hdr s₀ ∧
      Memory.FramedTriple w s₀ (ovZetaProg hdr) budget Set.univ fun r t =>
        outputList t.mem r = sharpOV p ∧ Fits w (r + (sharpOV p).length) := by
  intro d hdr s₀ budget
  have hpow2_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hlen_enc : (encodeOVFlat p).length = 3 + (p.fst.length + p.snd.length) * d := by
    simp only [encodeOVFlat, List.length_append, List.length_cons, List.length_nil,
      length_flatMap_range]
    ring
  have hfr0 : s₀.frontier = 4 + (p.fst.length + p.snd.length) * d := by
    simp only [s₀, Memory.State.init, hlen_enc]
    omega
  have hfit_bound : ∀ v, v ≤ ovZetaWordBound p → Fits w v := fun _ hv => hfit.of_le hv
  obtain ⟨hmemA, hmemB⟩ := init_mem_flatBlock [d, p.fst.length, p.snd.length] p.fst p.snd d
    (fun a r => (a.getD r false).toNat) (fun b r => (b.getD r false).toNat)
  obtain ⟨hp_safe, hp⟩ := powProg_spec (w := w) 2 d (by decide) s₀ (by omega)
    (hfit_bound _ (by dsimp only [ovZetaWordBound, d] at *; nlinarith))
  have hp_post := hp.post
  rw [clientResult_width, clientState_width] at hp_post
  let baseF := s₀.frontier
  have hbaseF : baseF = 4 + (p.fst.length + p.snd.length) * d := hfr0
  let s₂ : Memory.State := ⟨clear s₀.mem baseF (2 ^ d), baseF + 2 ^ d⟩
  have hfit_allocF : Fits w (baseF + 2 ^ d) :=
    hfit_bound _ (by dsimp only [ovZetaWordBound, d] at hbaseF ⊢; nlinarith)
  obtain ⟨hsc_safe, hsc⟩ := ovScatter_spec p.fst d baseF s₂ rfl
    (by rw [hbaseF, Nat.add_mul]; omega)
    (fun m hm => clear_of_owns (by dsimp [Block.Owns]; omega))
    (fun i hi k hk => by
      have hlt : 4 + i * d + k < baseF := by
        have : (i + 1) * d ≤ p.fst.length * d := Nat.mul_le_mul_right d hi
        rw [hbaseF, Nat.add_mul]
        nlinarith
      exact (clear_of_not_owns (by dsimp [Block.Owns]; omega)).trans (hmemA i hi k hk))
    ⟨hfit_allocF, hfit_bound _ (by dsimp only [ovZetaWordBound, d] at *; nlinarith)⟩
  have hsc_mod := (framedTriple_iff_realization.mp hsc).2.2.1
  have hsc_post := hsc.post
  rw [clientState_width] at hsc_post
  let s₃ := (Memory.spec 0).clientState s₂ (iterate ovScatterStep ⟨d, baseF⟩ p.fst.length 0)
  obtain ⟨hyt_safe, hyt⟩ := ovYates_spec p.fst d baseF s₃ (by rw [hsc_post.1])
    hsc_post.2 ⟨hfit_allocF, hfit_bound _ (by dsimp only [ovZetaWordBound, d] at *; nlinarith)⟩
  have hyt_mod := (framedTriple_iff_realization.mp hyt).2.2.1
  have hyt_post := hyt.post
  rw [clientState_width] at hyt_post
  let s₄ := (Memory.spec 0).clientState s₃ (iterate ovOuterStep ⟨baseF, 2 ^ d / 2⟩ d 1)
  let outBase := s₄.frontier
  have houtBase_eq : outBase = baseF + 2 ^ d := hyt_post.1.trans hsc_post.1
  let s₅ : Memory.State := ⟨s₄.mem, outBase + (p.snd.length + 1)⟩
  let s₆ : Memory.State := ⟨Function.update s₅.mem outBase p.snd.length, s₅.frontier⟩
  have hfit_allocOut : Fits w (outBase + (p.snd.length + 1)) :=
    hfit_bound _ (by dsimp only [ovZetaWordBound, d] at houtBase_eq hbaseF ⊢; nlinarith)
  obtain ⟨hq_safe, hq_ft⟩ := ovQuery_spec p baseF outBase s₆ houtBase_eq rfl
    (Function.update_self _ _ _) hbaseF
    (fun j hj k hk => by
      let addr := 4 + p.fst.length * d + j * d + k
      have hlt_base : addr < baseF := by
        have : (j + 1) * d ≤ p.snd.length * d := Nat.mul_le_mul_right d hj
        rw [hbaseF, Nat.add_mul]
        dsimp only [addr]
        nlinarith
      have h0 : s₆.mem addr = s₄.mem addr := Function.update_of_ne (by omega) _ _
      have h1 := hyt_mod.2 addr (by rw [hsc_post.1]; dsimp [s₂]; omega) (by simp [Set.mem_Ico]; omega)
      have h2 := hsc_mod.2 addr (by dsimp [s₂]; omega) (by simp [Set.mem_Ico]; omega)
      exact (h0.trans (h1.trans h2)).trans
        ((clear_of_not_owns (by dsimp [Block.Owns]; omega)).trans (hmemB j hj k hk)))
    (fun m hm => (Function.update_of_ne (by dsimp only [d] at *; omega) _ _).trans (hyt_post.2 m hm))
    ⟨hfit_allocOut, hfit_bound _ (by dsimp only [ovZetaWordBound, d] at *; nlinarith)⟩
  refine ⟨by
    dsimp only [OVZetaSafe]
    rw [hp_post.1, hp_post.2]
    exact ⟨hfit_bound _ (by dsimp only [ovZetaWordBound, d] at *; omega), hp_safe, hsc_safe,
      hyt_safe, hfit_bound _ (by dsimp only [ovZetaWordBound, d] at *; nlinarith),
      hfit_bound _ (by dsimp only [ovZetaWordBound, d] at *; nlinarith), hq_safe⟩, ?_⟩
  have hfit_nB : Fits w p.snd.length :=
    hfit_bound p.snd.length (by dsimp only [ovZetaWordBound, d] at *; nlinarith)
  have hout_lt : outBase < s₅.frontier := by dsimp [s₅]; omega
  unfold ovZetaProg
  simp only [pure_bind]
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  · dsimp only [hdr]
    eapply Memory.FramedTriple.call_eq hp (Set.subset_univ _)
    eapply Memory.FramedTriple.alloc_bind hfit_allocF
    eapply Memory.FramedTriple.seq (hsc.frame_mono (Set.subset_univ _)) (Set.subset_univ _)
    eapply Memory.FramedTriple.seq (hyt.frame_mono (Set.subset_univ _)) (Set.subset_univ _)
    eapply Memory.FramedTriple.allocDirty_bind hfit_allocOut
    eapply Memory.FramedTriple.write_bind_of_mem hout_lt hfit_nB (Set.mem_univ _)
    exact Memory.FramedTriple.call (hq_ft.frame_mono (Set.subset_univ _)) (Set.subset_univ _)
      fun _ t ht _ => Memory.FramedTriple.pure (c := 0)
        ⟨outputList_eq_of_mem_getD (by simpa [sharpOV, outBase] using ht.1)
          (fun j hj => ht.2 j (by simpa [sharpOV] using hj)),
         hfit_allocOut.of_le (by simp only [sharpOV, List.length_map, outBase]; omega)⟩
  · have h2div : 2 * (2 ^ d / 2) ≤ 2 ^ d := Nat.mul_div_le _ _
    have hd_mul : (1 + 3 * (2 ^ d / 2)) * d ≤ 3 * d * 2 ^ d := by nlinarith
    dsimp only [budget]
    nlinarith [hpow2_pos]

end WordRAMImpl

/-- **Native width-blind deterministic `Basis.standard` Word-RAM `#OV` solver** via frequency
scatter, binary Yates fast zeta passes, and complement lookup
(`O(|A|(d + 1) + (d + 1) 2^d + |B|(d + 1))` instructions, subquadratic for
`d ≤ (2 - ε) log_2 N`). -/
theorem exists_sharpOV_zeta_program :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesListInTime
        (fun _ (p : List (List Bool) × List (List Bool)) =>
          let d := OV.dim p
          [d, p.fst.length, p.snd.length] ++
            (p.fst.flatMap fun a => (List.range d).map fun k => (a.getD k false).toNat) ++
            (p.snd.flatMap fun b => (List.range d).map fun k => (b.getD k false).toNat))
        (fun p _ =>
          let d := OV.dim p
          C * (p.fst.length * (d + 1) + (d + 1) * 2 ^ d + p.snd.length * (d + 1) + 1))
        (fun p w =>
          Fits w (8 * (2 ^ OV.dim p + (p.fst.length + p.snd.length + 1) * (OV.dim p + 2) + 32)))
        sharpOV := by
  obtain ⟨r, C₀, prog, hnw, hrf, hcomp⟩ := exists_standard_list_program_of_realizes_zero
    ovZetaProg_realizes
    (fun p : List (List Bool) × List (List Bool) =>
      (⟨OV.dim p, p.fst.length, p.snd.length⟩ : OVHeader))
    encodeOVFlat OVFitsWidth
    (fun p => 5 * (p.fst.length * (OV.dim p + 1) + (OV.dim p + 1) * 2 ^ OV.dim p +
      p.snd.length * (OV.dim p + 1) + 1))
    sharpOV
    (fun p j => by
      rcases j with ⟨_ | _ | _ | j, hj⟩
      · rfl
      · rfl
      · rfl
      · omega)
    (fun p => by simp [encodeOVFlat])
    (fun p {w} hfit => hfit.of_le (by
      have := Nat.one_le_two_pow (n := OV.dim p)
      simp only [encodeOVFlat, List.length_append, List.length_cons, List.length_nil,
        length_flatMap_range]
      unfold ovZetaWordBound; nlinarith))
    (fun _ => by omega)
    (fun p {w} {_} hfit hS => by subst hS; exact ovZetaProg_spec p hfit)
  refine ⟨r, 5 * C₀, prog, hnw, hrf, hcomp.mono (fun p _ => ?_) (fun _ _ h => h)⟩
  dsimp only
  ring_nf
  exact le_rfl

/-! ### Native `Basis.standard` Split-Ternary-Zeta `#PartialMatch` solvers -/

section SplitZetaImpl

open Cslib.DataStructure Cslib.WordRAM.Realization Cslib.WordRAM.Realization.FramedLoop

/-! #### 1. On-chip optimal split `min d (Nat.log 3 (max 1 q))` -/

private structure OptSplitState where
  cnt : ℕ
  rem : ℕ

private word_enc_structure encOptSplitState : OptSplitState where
  cnt : wordWords, rem : wordWords

private instance : WordEncoding OptSplitState := ⟨2, encOptSplitState⟩

private def optSplitStep (x : Unit × OptSplitState) : Memory.Prog OptSplitState := do
  let st := Prod.snd x
  let _ ← Memory.read 0
  if 3 ≤ st.rem then
    let q ← pure (st.rem / 3)
    pure ⟨st.cnt + 1, q⟩
  else
    pure st

private abbrev OptSplitStepSafe (w : ℕ) (x : Unit × OptSplitState) (_ : Memory.State) : Prop :=
  Fits w 3 ∧ Fits w ((Prod.snd x).cnt + 1)

private theorem optSplitStep_realizes :
    Realizes .exact optSplitStep (appendWords WordEncoding.encode encOptSplitState)
      encOptSplitState OptSplitStepSafe (fun _ _ => 0) := by
  unfold optSplitStep
  realize
  all_goals first | exact h.1 | exact h.2 | omega

private def optSplitProg (dq : ℕ × ℕ) : Memory.Prog ℕ := do
  let st ← iterate optSplitStep () (Prod.fst dq) ⟨0, Prod.snd dq⟩
  pure st.cnt

private abbrev OptSplitProgSafe (w : ℕ) (dq : ℕ × ℕ) (s : Memory.State) : Prop :=
  iterationSafe optSplitStep OptSplitStepSafe w () (Prod.fst dq) ⟨0, Prod.snd dq⟩ s

private theorem optSplitProg_realizes :
    Realizes .exact optSplitProg (appendWords wordWords wordWords) wordWords
      OptSplitProgSafe (fun _ _ => 0) := by
  unfold optSplitProg
  realize [optSplitStep_realizes]
  exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)

private theorem log3_eq_log3_max_one (q : ℕ) : Nat.log 3 q = Nat.log 3 (max 1 q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hpos
  · simp
  · rw [max_eq_right hpos]

private theorem optSplitProg_spec {w : ℕ} (d q : ℕ) (s₀ : Memory.State) (hfr : 0 < s₀.frontier)
    (hfit3 : Fits w 3) (hfit_d : Fits w d) :
    OptSplitProgSafe w (d, q) s₀ ∧
      Memory.FramedTriple w s₀ (optSplitProg (d, q)) d ∅
        fun r t => r = min d (Nat.log 3 (max 1 q)) ∧ t = s₀ := by
  obtain ⟨hsafe, hloop⟩ := Memory.FramedTriple.iterate (w := w) (body := optSplitStep)
    (safe := OptSplitStepSafe) (d := ()) (c := 1) (n := d) (a₀ := ⟨0, q⟩) (s := s₀) (S := ∅)
    (Q := fun st t => st.cnt = min d (Nat.log 3 q) ∧ t = s₀)
    (fun k st t => st.cnt = min k (Nat.log 3 q) ∧ st.rem = q / 3 ^ st.cnt ∧ t = s₀)
    ⟨by simp, by simp, rfl⟩
    (fun k hk st t ⟨hcnt, hrem, ht⟩ _ => by
      subst t
      have hcnt_lt_d : st.cnt + 1 ≤ d := by
        have : st.cnt ≤ k := hcnt ▸ min_le_left _ _
        omega
      refine ⟨⟨hfit3, hfit_d.of_le hcnt_lt_d⟩, ?_⟩
      unfold optSplitStep
      simp only [pure_bind]
      eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
      · apply Memory.FramedTriple.read_bind hfr
        refine Memory.FramedTriple.ite_max (c₁ := 0) (c₂ := 0) (fun hge => ?_) (fun hlt => ?_)
        · refine Memory.FramedTriple.pure (c := 0) ⟨?_, ?_, rfl⟩
          · dsimp only
            have hpow_le : 3 ^ (st.cnt + 1) ≤ q := by
              rw [pow_succ']
              exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mp (hrem ▸ hge)
            have hlog_ge : st.cnt + 1 ≤ Nat.log 3 q := Nat.le_log_of_pow_le (by decide) hpow_le
            have hcnt_eq : st.cnt = k := by omega
            omega
          · dsimp only
            rw [hrem, Nat.div_div_eq_div_mul, ← pow_succ]
        · refine Memory.FramedTriple.pure (c := 0) ⟨?_, hrem, rfl⟩
          have hlt' : q / 3 ^ st.cnt < 3 := hrem ▸ not_le.mp hlt
          have hq_lt : q < 3 ^ (st.cnt + 1) := by
            rw [pow_succ']
            exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp hlt'
          have hlog_le : Nat.log 3 q ≤ st.cnt := by
            rcases Nat.eq_zero_or_pos q with rfl | hqpos
            · simp
            · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (Nat.ne_of_gt hqpos) hq_lt)
          omega
      · omega)
    fun st t ⟨hcnt, _, ht⟩ _ => ⟨hcnt, ht⟩
  refine ⟨hsafe, ?_⟩
  unfold optSplitProg
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  · exact Memory.FramedTriple.call hloop subset_rfl fun st t h _ =>
      Memory.FramedTriple.pure (c := 0) ⟨by rw [h.1, log3_eq_log3_max_one], h.2⟩
  · omega

/-! #### 2. Mixed-radix ternary butterfly arithmetic and `MatchesSplitPass` -/

private def symCodeNat : WildcardSym → ℕ
  | .zero => 0
  | .one => 1
  | .star => 2

private theorem symCodeNat_lt_three (s : WildcardSym) : symCodeNat s < 3 := by
  cases s <;> decide

private def ternIdx0 (step p : ℕ) : ℕ :=
  (p / step) * (3 * step) + p % step

private def ternIdx1 (step p : ℕ) : ℕ :=
  ternIdx0 step p + step

private def ternIdx2 (step p : ℕ) : ℕ :=
  ternIdx0 step p + 2 * step

private theorem ternIdx_eq_block (step p t : ℕ) :
    ternIdx0 step p + t * step = step * (3 * (p / step) + t) + p % step := by
  unfold ternIdx0
  ring

private theorem ternIdx2_lt_table {d1 d2 pass p : ℕ} (hpass : pass < d1)
    (hp : p < (3 ^ d1 * 2 ^ d2) / 3) :
    ternIdx2 (3 ^ pass * 2 ^ d2) p < 3 ^ d1 * 2 ^ d2 := by
  let step := 3 ^ pass * 2 ^ d2
  have hstep_pos : 0 < step := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have htbl_eq : 3 ^ d1 * 2 ^ d2 = 3 * (3 ^ (d1 - 1) * 2 ^ d2) := by
    have : 3 ^ d1 = 3 * 3 ^ (d1 - 1) := by
      rw [← pow_succ', show d1 - 1 + 1 = d1 by omega]
    rw [this]; ring
  have hthird : (3 ^ d1 * 2 ^ d2) / 3 = step * 3 ^ (d1 - 1 - pass) := by
    rw [htbl_eq, Nat.mul_div_right _ (by decide)]
    dsimp [step]
    have : 3 ^ (d1 - 1) = 3 ^ pass * 3 ^ (d1 - 1 - pass) := by
      rw [← pow_add, show pass + (d1 - 1 - pass) = d1 - 1 by omega]
    rw [this]; ring
  have hq : p / step < 3 ^ (d1 - 1 - pass) :=
    Nat.div_lt_of_lt_mul (by rwa [← hthird])
  have hrem : p % step < step := Nat.mod_lt p hstep_pos
  have hfull : step * (3 * 3 ^ (d1 - 1 - pass)) = 3 ^ d1 * 2 ^ d2 := by
    rw [htbl_eq, ← Nat.mul_div_right (3 ^ (d1 - 1) * 2 ^ d2) (by decide : 0 < 3), ← htbl_eq,
      hthird]
    ring
  have hle : step * (3 * (p / step) + 3) ≤ 3 ^ d1 * 2 ^ d2 := by
    rw [← hfull]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold ternIdx2
  rw [ternIdx_eq_block]
  have hsplit_step : step * (3 * (p / step) + 3) = step * (3 * (p / step) + 2) + step := by ring
  dsimp only [step] at *
  linarith

private theorem ternDigit_block {pass q u t : ℕ} (hu : u < 3 ^ pass) (ht : t < 3) (r : ℕ) :
    ((3 ^ pass * (3 * q + t) + u) / 3 ^ r) % 3 =
      if r < pass then (u / 3 ^ r) % 3
      else if r = pass then t
      else (q / 3 ^ (r - pass - 1)) % 3 := by
  split_ifs with hlt heq
  · have hsplit : 3 ^ pass = 3 * 3 ^ (pass - 1 - r) * 3 ^ r := by
      calc 3 ^ pass = 3 ^ (1 + (pass - 1 - r) + r) := by congr 1; omega
        _ = 3 ^ 1 * 3 ^ (pass - 1 - r) * 3 ^ r := by rw [pow_add, pow_add]
        _ = 3 * 3 ^ (pass - 1 - r) * 3 ^ r := by rw [pow_one]
    have hrew : 3 ^ pass * (3 * q + t) + u =
        u + ((3 * q + t) * 3 ^ (pass - 1 - r) * 3) * 3 ^ r := by
      rw [hsplit]; ring
    rw [hrew, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.add_mul_mod_self_right]
  · subst heq
    rw [show 3 ^ r * (3 * q + t) + u = u + (3 * q + t) * 3 ^ r by ring,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hu, zero_add,
      show 3 * q + t = t + q * 3 by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  · have hsplit : 3 ^ r = 3 ^ pass * (3 * 3 ^ (r - pass - 1)) := by
      calc 3 ^ r = 3 ^ (pass + (1 + (r - pass - 1))) := by congr 1; omega
        _ = 3 ^ pass * (3 ^ 1 * 3 ^ (r - pass - 1)) := by rw [pow_add, pow_add]
        _ = 3 ^ pass * (3 * 3 ^ (r - pass - 1)) := by rw [pow_one]
    rw [hsplit, ← Nat.div_div_eq_div_mul,
      show 3 ^ pass * (3 * q + t) + u = u + (3 * q + t) * 3 ^ pass by ring,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hu, zero_add,
      ← Nat.div_div_eq_div_mul, show 3 * q + t = t + q * 3 by ring,
      Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt ht, zero_add]

private theorem ternIdx_mod_div_pow2 (d2 pass p t : ℕ) :
    let step := 3 ^ pass * 2 ^ d2
    (ternIdx0 step p + t * step) % 2 ^ d2 = (p % step) % 2 ^ d2 ∧
      (ternIdx0 step p + t * step) / 2 ^ d2 =
        3 ^ pass * (3 * (p / step) + t) + (p % step) / 2 ^ d2 ∧
      (p % step) / 2 ^ d2 < 3 ^ pass := by
  intro step
  have hp2 : 0 < 2 ^ d2 := Nat.two_pow_pos d2
  have hstep_pos : 0 < step := Nat.mul_pos (Nat.pow_pos (by decide)) hp2
  have hrem_lt : p % step < 3 ^ pass * 2 ^ d2 := Nat.mod_lt p hstep_pos
  have heq : ternIdx0 step p + t * step =
      (p % step) + (3 ^ pass * (3 * (p / step) + t)) * 2 ^ d2 := by
    rw [ternIdx_eq_block]
    dsimp [step]
    ring
  refine ⟨?_, ?_, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  · rw [heq, Nat.add_mul_mod_self_right]
  · rw [heq, Nat.add_mul_div_right _ _ hp2, add_comm]

private theorem exists_ternIdx2_iff {d1 d2 pass idx : ℕ} (hpass : pass < d1)
    (hidx : idx < 3 ^ d1 * 2 ^ d2) :
    (∃ p < (3 ^ d1 * 2 ^ d2) / 3, ternIdx2 (3 ^ pass * 2 ^ d2) p = idx) ↔
      ((idx / 2 ^ d2) / 3 ^ pass) % 3 = 2 := by
  let step := 3 ^ pass * 2 ^ d2
  have hp2 : 0 < 2 ^ d2 := Nat.two_pow_pos d2
  have hp3 : 0 < 3 ^ pass := Nat.pow_pos (by decide)
  have hstep_pos : 0 < step := Nat.mul_pos hp3 hp2
  constructor
  · rintro ⟨p, _, rfl⟩
    obtain ⟨_, hdiv, hu_lt⟩ := ternIdx_mod_div_pow2 d2 pass p 2
    change (((ternIdx0 step p + 2 * step) / 2 ^ d2) / 3 ^ pass) % 3 = 2
    rw [hdiv, ternDigit_block hu_lt (by decide) pass]
    simp
  · intro hdig
    let alpha := idx / 2 ^ d2
    let beta := idx % 2 ^ d2
    have hidx_eq : 2 ^ d2 * alpha + beta = idx := Nat.div_add_mod idx (2 ^ d2)
    have hbeta_lt : beta < 2 ^ d2 := Nat.mod_lt idx hp2
    have halpha_lt : alpha < 3 ^ d1 :=
      Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    let b := alpha / 3 ^ pass
    let u := alpha % 3 ^ pass
    have halpha_eq : 3 ^ pass * b + u = alpha := Nat.div_add_mod alpha (3 ^ pass)
    have hu_lt : u < 3 ^ pass := Nat.mod_lt alpha hp3
    let q := b / 3
    have hb_eq : b = 3 * q + 2 := by
      have : b % 3 = 2 := hdig
      omega
    have hpow_split : 3 ^ pass * (3 * 3 ^ (d1 - 1 - pass)) = 3 ^ d1 := by
      calc 3 ^ pass * (3 * 3 ^ (d1 - 1 - pass))
          = 3 ^ (pass + (1 + (d1 - 1 - pass))) := by
            rw [pow_add, pow_add, pow_one]
        _ = 3 ^ d1 := by congr 1; omega
    have hb_lt : b < 3 * 3 ^ (d1 - 1 - pass) :=
      Nat.div_lt_of_lt_mul (by rwa [hpow_split])
    have hq_lt : q < 3 ^ (d1 - 1 - pass) := by omega
    let low := u * 2 ^ d2 + beta
    have hlow_lt : low < step := by
      dsimp [low, step]
      have : (u + 1) * 2 ^ d2 ≤ 3 ^ pass * 2 ^ d2 := Nat.mul_le_mul_right _ hu_lt
      linarith [show (u + 1) * 2 ^ d2 = u * 2 ^ d2 + 2 ^ d2 by ring]
    refine ⟨q * step + low, ?_, ?_⟩
    · have htbl_eq : 3 ^ d1 * 2 ^ d2 = 3 * (step * 3 ^ (d1 - 1 - pass)) := by
        dsimp [step]
        calc 3 ^ d1 * 2 ^ d2 = (3 ^ pass * (3 * 3 ^ (d1 - 1 - pass))) * 2 ^ d2 := by
              rw [hpow_split]
          _ = 3 * (3 ^ pass * 2 ^ d2 * 3 ^ (d1 - 1 - pass)) := by ring
      rw [htbl_eq, Nat.mul_div_right _ (by decide)]
      have : (q + 1) * step ≤ 3 ^ (d1 - 1 - pass) * step := Nat.mul_le_mul_right _ hq_lt
      linarith [show (q + 1) * step = q * step + step by ring,
        show 3 ^ (d1 - 1 - pass) * step = step * 3 ^ (d1 - 1 - pass) by ring]
    · have hp_div : (q * step + low) / step = q := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hstep_pos, Nat.div_eq_of_lt hlow_lt, zero_add]
      have hp_mod : (q * step + low) % step = low := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlow_lt]
      unfold ternIdx2
      rw [ternIdx_eq_block, hp_div, hp_mod]
      dsimp [step, low]
      calc 3 ^ pass * 2 ^ d2 * (3 * q + 2) + (u * 2 ^ d2 + beta)
          = 2 ^ d2 * (3 ^ pass * b + u) + beta := by rw [hb_eq]; ring
        _ = idx := by rw [halpha_eq, hidx_eq]

private def MatchesSplitPass (d1 d2 pass idx : ℕ) (x : List Bool) : Prop :=
  (∀ k, pass ≤ k → k < d1 → ((idx / 2 ^ d2) / 3 ^ k) % 3 < 2) ∧
    (∀ k < d1, ((idx / 2 ^ d2) / 3 ^ k) % 3 = 2 ∨
      (x.getD k false).toNat = ((idx / 2 ^ d2) / 3 ^ k) % 3) ∧
    (∀ j < d2, (x.getD (d1 + j) false).toNat = ((idx % 2 ^ d2) / 2 ^ j) % 2)

private instance (d1 d2 pass idx : ℕ) (x : List Bool) :
    Decidable (MatchesSplitPass d1 d2 pass idx x) := by
  unfold MatchesSplitPass
  exact instDecidableAnd

/-! #### 3. Right-half wildcard suffix completions (`matchPrefix`) -/

private def matchPrefix (symAt : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [0]
  | r + 1 =>
    let prev := matchPrefix symAt r
    if symAt r = 0 then prev
    else if symAt r = 1 then prev.map (· + 2 ^ r)
    else prev ++ prev.map (· + 2 ^ r)

private theorem length_matchPrefix_le (symAt : ℕ → ℕ) (r : ℕ) :
    (matchPrefix symAt r).length ≤ 2 ^ r := by
  induction r with
  | zero => simp [matchPrefix]
  | succ r ih =>
    unfold matchPrefix
    split_ifs <;> simp only [List.length_append, List.length_map, pow_succ'] <;> omega

private theorem lt_two_pow_of_mem_matchPrefix {symAt : ℕ → ℕ} {r beta : ℕ}
    (h : beta ∈ matchPrefix symAt r) : beta < 2 ^ r := by
  induction r generalizing beta with
  | zero =>
    simp only [matchPrefix, List.mem_singleton] at h
    omega
  | succ r ih =>
    unfold matchPrefix at h
    split_ifs at h with h0 h1
    · exact lt_of_lt_of_le (ih h) (Nat.pow_le_pow_right (by decide) (Nat.le_succ r))
    · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp h
      have := ih hb0
      rw [pow_succ']; omega
    · rcases List.mem_append.mp h with hb0 | hmap
      · exact lt_of_lt_of_le (ih hb0) (Nat.pow_le_pow_right (by decide) (Nat.le_succ r))
      · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hmap
        have := ih hb0
        rw [pow_succ']; omega

private theorem nodup_matchPrefix (symAt : ℕ → ℕ) (r : ℕ) :
    (matchPrefix symAt r).Nodup := by
  induction r with
  | zero => simp [matchPrefix]
  | succ r ih =>
    unfold matchPrefix
    have hmap : ((matchPrefix symAt r).map (· + 2 ^ r)).Nodup :=
      ih.map fun a b hab => by omega
    split_ifs with h0 h1
    · exact ih
    · exact hmap
    · refine List.nodup_append.mpr ⟨ih, hmap, fun a ha b hb h_eq => ?_⟩
      obtain ⟨b0, _, rfl⟩ := List.mem_map.mp hb
      have := lt_two_pow_of_mem_matchPrefix ha
      omega

private theorem mem_matchPrefix_iff {symAt : ℕ → ℕ} {r : ℕ}
    (hsym : ∀ j < r, symAt j < 3) (beta : ℕ) :
    beta ∈ matchPrefix symAt r ↔
      beta < 2 ^ r ∧ ∀ j < r, symAt j = 2 ∨ (beta / 2 ^ j) % 2 = symAt j := by
  induction r generalizing beta with
  | zero =>
    simp only [matchPrefix, List.mem_singleton, pow_zero, Nat.lt_one_iff, Nat.not_lt_zero,
      IsEmpty.forall_iff, implies_true, and_true]
  | succ r ih =>
    have hsym_pre : ∀ j < r, symAt j < 3 := fun j hj => hsym j (Nat.lt_succ_of_lt hj)
    have hsym_r : symAt r < 3 := hsym r (Nat.lt_succ_self r)
    have hshift_dig (b0 : ℕ) (hb0 : b0 < 2 ^ r) (j : ℕ) (hj : j < r) :
        ((b0 + 2 ^ r) / 2 ^ j) % 2 = (b0 / 2 ^ j) % 2 := by
      have hsplit : 2 ^ r = (2 ^ (r - 1 - j) * 2) * 2 ^ j := by
        calc 2 ^ r = 2 ^ ((r - 1 - j) + 1 + j) := by congr 1; omega
          _ = 2 ^ (r - 1 - j) * 2 ^ 1 * 2 ^ j := by rw [pow_add, pow_add]
          _ = (2 ^ (r - 1 - j) * 2) * 2 ^ j := by rw [pow_one]
      rw [hsplit, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j), Nat.add_mul_mod_self_right]
    unfold matchPrefix
    split_ifs with h0 h1
    · rw [ih hsym_pre]
      constructor
      · rintro ⟨hb_lt, hall⟩
        refine ⟨lt_of_lt_of_le hb_lt (Nat.pow_le_pow_right (by decide) (Nat.le_succ r)),
          fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hall j hlt
        · right; rw [h0, Nat.div_eq_of_lt hb_lt, Nat.zero_mod]
      · rintro ⟨hb_lt, hall⟩
        have hr_cond := hall r (Nat.lt_succ_self r)
        simp only [h0, OfNat.zero_ne_ofNat, false_or] at hr_cond
        have hb_lt_r : beta < 2 ^ r := by
          by_contra hge
          have hge' : 2 ^ r ≤ beta := not_lt.mp hge
          have hlt2 : beta < 2 * 2 ^ r := by rwa [pow_succ'] at hb_lt
          have hdiv1 : beta / 2 ^ r = 1 := by
            apply Nat.le_antisymm
            · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by linarith))
            · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos r)).mpr (by linarith)
          rw [hdiv1] at hr_cond; norm_num at hr_cond
        exact ⟨hb_lt_r, fun j hj => hall j (Nat.lt_succ_of_lt hj)⟩
    · simp only [List.mem_map]
      constructor
      · rintro ⟨b0, hb0, rfl⟩
        obtain ⟨hb0_lt, hall⟩ := (ih hsym_pre b0).mp hb0
        refine ⟨by rw [pow_succ']; omega, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · rw [hshift_dig b0 hb0_lt j hlt]
          exact hall j hlt
        · right
          rw [h1, show b0 + 2 ^ j = b0 + 1 * 2 ^ j by ring,
            Nat.add_mul_div_right _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hb0_lt]
      · rintro ⟨hb_lt, hall⟩
        have hr_cond := hall r (Nat.lt_succ_self r)
        simp only [h1, Nat.reduceEqDiff, false_or] at hr_cond
        have hge : 2 ^ r ≤ beta := by
          by_contra hlt_r
          rw [Nat.div_eq_of_lt (not_le.mp hlt_r)] at hr_cond
          norm_num at hr_cond
        let b0 := beta - 2 ^ r
        have hb_eq : b0 + 2 ^ r = beta := Nat.sub_add_cancel hge
        have hb0_lt : b0 < 2 ^ r := by rw [pow_succ'] at hb_lt; omega
        refine ⟨b0, (ih hsym_pre b0).mpr ⟨hb0_lt, fun j hj => ?_⟩, hb_eq⟩
        have hj_cond := hall j (Nat.lt_succ_of_lt hj)
        rw [← hb_eq, hshift_dig b0 hb0_lt j hj] at hj_cond
        exact hj_cond
    · have h2 : symAt r = 2 := by omega
      simp only [List.mem_append, List.mem_map]
      constructor
      · rintro (hb0 | ⟨b0, hb0, rfl⟩)
        · obtain ⟨hb0_lt, hall⟩ := (ih hsym_pre beta).mp hb0
          refine ⟨lt_of_lt_of_le hb0_lt (Nat.pow_le_pow_right (by decide) (Nat.le_succ r)),
            fun j hj => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hall j hlt
          · exact Or.inl h2
        · obtain ⟨hb0_lt, hall⟩ := (ih hsym_pre b0).mp hb0
          refine ⟨by rw [pow_succ']; omega, fun j hj => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · rw [hshift_dig b0 hb0_lt j hlt]
            exact hall j hlt
          · exact Or.inl h2
      · rintro ⟨hb_lt, hall⟩
        rcases lt_or_ge beta (2 ^ r) with hlt_r | hge_r
        · left
          exact (ih hsym_pre beta).mpr ⟨hlt_r, fun j hj => hall j (Nat.lt_succ_of_lt hj)⟩
        · right
          let b0 := beta - 2 ^ r
          have hb_eq : b0 + 2 ^ r = beta := Nat.sub_add_cancel hge_r
          have hb0_lt : b0 < 2 ^ r := by rw [pow_succ'] at hb_lt; omega
          refine ⟨b0, (ih hsym_pre b0).mpr ⟨hb0_lt, fun j hj => ?_⟩, hb_eq⟩
          have hj_cond := hall j (Nat.lt_succ_of_lt hj)
          rw [← hb_eq, hshift_dig b0 hb0_lt j hj] at hj_cond
          exact hj_cond

private theorem sum_map_countP_eq {α β : Type*} [DecidableEq β] (xs : List α)
    (P : α → Prop) [DecidablePred P] (f : α → β) {L : List β} (hnd : L.Nodup) :
    (L.map fun b => xs.countP fun x => decide (P x ∧ f x = b)).sum =
      xs.countP fun x => decide (P x ∧ f x ∈ L) := by
  induction L with
  | nil => simp
  | cons b rest ih =>
    obtain ⟨hb_not_mem, hnd_rest⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons, ih hnd_rest]
    symm
    refine countP_disjoint_or xs _ _ _ (fun x _ => ?_) (fun x _ => ?_)
    · simp only [List.mem_cons]
      tauto
    · rintro ⟨⟨_, rfl⟩, ⟨_, hmem⟩⟩
      exact hb_not_mem hmem

private theorem sum_expand_cost_le (m : ℕ) :
    ∑ r ∈ Finset.range m, (1 + 2 * 2 ^ r) ≤ m + 2 * 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ']
    omega

/-! #### 4. `Memory.Prog` subroutines and `Realizes` certificates for `splitZetaCoreProg` -/

private structure PMScatterEnv where
  d : ℕ
  d1 : ℕ
  d2 : ℕ
  dataBase : ℕ
  pow2D2 : ℕ
  baseG : ℕ

private word_enc_structure encPMScatterEnv : PMScatterEnv where
  d : wordWords, d1 : wordWords, d2 : wordWords, dataBase : wordWords,
  pow2D2 : wordWords, baseG : wordWords

private instance : WordEncoding PMScatterEnv := ⟨6, encPMScatterEnv⟩

private def pmScatterStep (x : PMScatterEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let i := Prod.snd x
  let _ ← Memory.read 0
  let vecBase ← pure (env.dataBase + i * env.d)
  let ternX ← radixEncodeProg ⟨3, env.d1, vecBase⟩
  let rightBase ← pure (vecBase + env.d1)
  let binX ← radixEncodeProg ⟨2, env.d2, rightBase⟩
  let cell ← pure (env.baseG + (ternX * env.pow2D2 + binX))
  let cur ← Memory.read cell
  Memory.write cell (cur + 1)
  pure (i + 1)

private abbrev PMScatterStepSafe (w : ℕ) (x : PMScatterEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let i := Prod.snd x
  let vecBase := env.dataBase + i * env.d
  let rArgs1 : RadixArgs := ⟨3, env.d1, vecBase⟩
  let ternX := (Memory.spec 0).clientResult s (radixEncodeProg rArgs1)
  let s₁ := (Memory.spec 0).clientState s (radixEncodeProg rArgs1)
  let rightBase := vecBase + env.d1
  let rArgs2 : RadixArgs := ⟨2, env.d2, rightBase⟩
  let binX := (Memory.spec 0).clientResult s₁ (radixEncodeProg rArgs2)
  let s₂ := (Memory.spec 0).clientState s₁ (radixEncodeProg rArgs2)
  let cell := env.baseG + (ternX * env.pow2D2 + binX)
  Fits w 3 ∧ Fits w rightBase ∧ RadixEncodeSafe w rArgs1 s ∧ RadixEncodeSafe w rArgs2 s₁ ∧
    Fits w cell ∧ Fits w (s₂.mem cell + 1) ∧ Fits w (i + 1)

private theorem pmScatterStep_realizes :
    Realizes .exact pmScatterStep (appendWords encPMScatterEnv wordWords) wordWords
      PMScatterStepSafe (fun _ _ => 0) := by
  unfold pmScatterStep
  realize [radixEncodeProg_realizes]
  all_goals
    first
    | exact h.1
    | exact h.1.of_le (by omega)
    | exact h.2.1
    | exact h.2.1.of_le (Nat.le_add_right _ _)
    | exact h.2.2.1
    | exact h.2.2.2.1
    | exact h.2.2.2.2.1
    | exact h.2.2.2.2.2.1
    | exact h.2.2.2.2.2.2

private def pmTernPassStep (x : OVPassEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let p := Prod.snd x
  let a0 ← pure (env.baseF + ternIdx0 env.step p)
  let a1 ← pure (a0 + env.step)
  let a2 ← pure (a1 + env.step)
  let v0 ← Memory.read a0
  let v1 ← Memory.read a1
  Memory.write a2 (v0 + v1)
  pure (p + 1)

private abbrev PMTernPassStepSafe (w : ℕ) (x : OVPassEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let p := Prod.snd x
  let a0 := env.baseF + ternIdx0 env.step p
  let a1 := a0 + env.step
  let a2 := a1 + env.step
  env.step ≠ 0 ∧ Fits w (3 * env.step) ∧ Fits w a2 ∧
    Fits w (s.mem a0 + s.mem a1) ∧ Fits w (p + 1)

private theorem pmTernPassStep_realizes :
    Realizes .exact pmTernPassStep (appendWords encOVPassEnv wordWords) wordWords
      PMTernPassStepSafe (fun _ _ => 0) := by
  unfold pmTernPassStep ternIdx0
  realize
  all_goals
    unfold PMTernPassStepSafe ternIdx0 at h
    first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.1.of_le (Nat.le_add_right _ _)
    | exact h.2.2.1.of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    | exact h.2.2.2.1
    | exact h.2.2.2.2

private def pmTernOuterStep (x : OVOuterEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let step := Prod.snd x
  let _ ← Memory.read 0
  let _ ← iterate pmTernPassStep ⟨env.baseF, step⟩ env.half 0
  pure (3 * step)

private abbrev PMTernOuterStepSafe (w : ℕ) (x : OVOuterEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let step := Prod.snd x
  Fits w 3 ∧ iterationSafe pmTernPassStep PMTernPassStepSafe w ⟨env.baseF, step⟩ env.half 0 s ∧
    Fits w (3 * step)

private theorem pmTernOuterStep_realizes :
    Realizes .exact pmTernOuterStep (appendWords encOVOuterEnv wordWords) wordWords
      PMTernOuterStepSafe (fun _ _ => 0) := by
  unfold pmTernOuterStep
  realize [pmTernPassStep_realizes]
  · exact iterationSafe_imp h.2.1 (fun _ => rfl) (fun _ _ hs => hs)
  · exact h.2.2

private def addPowStep (x : OVPassEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let m := Prod.snd x
  let addr ← pure (env.baseF + m)
  let v ← Memory.read addr
  Memory.write addr (v + env.step)
  pure (m + 1)

private abbrev AddPowStepSafe (w : ℕ) (x : OVPassEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let m := Prod.snd x
  let addr := env.baseF + m
  Fits w addr ∧ Fits w (s.mem addr + env.step) ∧ Fits w (m + 1)

private theorem addPowStep_realizes :
    Realizes .exact addPowStep (appendWords encOVPassEnv wordWords) wordWords
      AddPowStepSafe (fun _ _ => 0) := by
  unfold addPowStep
  realize
  all_goals first | exact h.1 | exact h.2.1 | exact h.2.2

private structure DupPowEnv where
  bufBase : ℕ
  curLen : ℕ
  pow2 : ℕ

private word_enc_structure encDupPowEnv : DupPowEnv where
  bufBase : wordWords, curLen : wordWords, pow2 : wordWords

private instance : WordEncoding DupPowEnv := ⟨3, encDupPowEnv⟩

private def dupPowStep (x : DupPowEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let m := Prod.snd x
  let v ← Memory.read (env.bufBase + m)
  Memory.write (env.bufBase + env.curLen + m) (v + env.pow2)
  pure (m + 1)

private abbrev DupPowStepSafe (w : ℕ) (x : DupPowEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let m := Prod.snd x
  Fits w (env.bufBase + env.curLen + m) ∧
    Fits w (s.mem (env.bufBase + m) + env.pow2) ∧ Fits w (m + 1)

private theorem dupPowStep_realizes :
    Realizes .exact dupPowStep (appendWords encDupPowEnv wordWords) wordWords
      DupPowStepSafe (fun _ _ => 0) := by
  unfold dupPowStep
  realize
  all_goals
    first
    | exact h.1
    | exact h.1.of_le (by omega)
    | exact h.2.1
    | exact h.2.2

private structure ExpandEnv where
  qRightBase : ℕ
  bufBase : ℕ

private word_enc_structure encExpandEnv : ExpandEnv where
  qRightBase : wordWords, bufBase : wordWords

private instance : WordEncoding ExpandEnv := ⟨2, encExpandEnv⟩

private structure ExpandState where
  idx : ℕ
  len : ℕ
  pow2 : ℕ

private word_enc_structure encExpandState : ExpandState where
  idx : wordWords, len : wordWords, pow2 : wordWords

private instance : WordEncoding ExpandState := ⟨3, encExpandState⟩

private def expandStep (x : ExpandEnv × ExpandState) : Memory.Prog ExpandState := do
  let env := Prod.fst x
  let st := Prod.snd x
  let sym ← Memory.read (env.qRightBase + st.idx)
  let nextIdx ← pure (st.idx + 1)
  let nextPow ← pure (st.pow2 + st.pow2)
  if sym = 0 then
    pure ⟨nextIdx, st.len, nextPow⟩
  else if sym = 1 then
    let _ ← iterate addPowStep ⟨env.bufBase, st.pow2⟩ st.len 0
    pure ⟨nextIdx, st.len, nextPow⟩
  else
    let _ ← iterate dupPowStep ⟨env.bufBase, st.len, st.pow2⟩ st.len 0
    let nextLen ← pure (st.len + st.len)
    pure ⟨nextIdx, nextLen, nextPow⟩

private abbrev ExpandStepSafe (w : ℕ) (x : ExpandEnv × ExpandState) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let st := Prod.snd x
  let sym := s.mem (env.qRightBase + st.idx)
  Fits w 1 ∧ Fits w (env.qRightBase + st.idx) ∧ Fits w (st.idx + 1) ∧
    Fits w (st.pow2 + st.pow2) ∧
    (if sym = 0 then True
     else if sym = 1 then
       iterationSafe addPowStep AddPowStepSafe w ⟨env.bufBase, st.pow2⟩ st.len 0 s
     else
       iterationSafe dupPowStep DupPowStepSafe w ⟨env.bufBase, st.len, st.pow2⟩ st.len 0 s ∧
         Fits w (st.len + st.len))

private theorem expandStep_realizes :
    Realizes .exact expandStep (appendWords encExpandEnv encExpandState) encExpandState
      ExpandStepSafe (fun _ _ => 0) := by
  unfold expandStep
  realize [addPowStep_realizes, dupPowStep_realizes]
  all_goals
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    first
    | exact h1
    | exact h2
    | exact h3
    | exact h4
    | (split_ifs at h5;
        first
        | exact iterationSafe_imp h5 (fun _ => rfl) (fun _ _ hs => hs)
        | exact iterationSafe_imp h5.1 (fun _ => rfl) (fun _ _ hs => hs)
        | exact h5.2)

private structure SumBufEnv where
  bufBase : ℕ
  rowBase : ℕ

private word_enc_structure encSumBufEnv : SumBufEnv where
  bufBase : wordWords, rowBase : wordWords

private instance : WordEncoding SumBufEnv := ⟨2, encSumBufEnv⟩

private structure SumBufState where
  idx : ℕ
  acc : ℕ

private word_enc_structure encSumBufState : SumBufState where
  idx : wordWords, acc : wordWords

private instance : WordEncoding SumBufState := ⟨2, encSumBufState⟩

private def sumBufStep (x : SumBufEnv × SumBufState) : Memory.Prog SumBufState := do
  let env := Prod.fst x
  let st := Prod.snd x
  let beta ← Memory.read (env.bufBase + st.idx)
  let cnt ← Memory.read (env.rowBase + beta)
  pure ⟨st.idx + 1, st.acc + cnt⟩

private abbrev SumBufStepSafe (w : ℕ) (x : SumBufEnv × SumBufState) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let st := Prod.snd x
  let beta := s.mem (env.bufBase + st.idx)
  Fits w (env.bufBase + st.idx) ∧ Fits w (env.rowBase + beta) ∧
    Fits w (st.idx + 1) ∧ Fits w (st.acc + s.mem (env.rowBase + beta))

private theorem sumBufStep_realizes :
    Realizes .exact sumBufStep (appendWords encSumBufEnv encSumBufState) encSumBufState
      SumBufStepSafe (fun _ _ => 0) := by
  unfold sumBufStep
  realize
  all_goals first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2

private structure PMQueryEnv where
  d : ℕ
  d1 : ℕ
  d2 : ℕ
  qDataBase : ℕ
  pow2D2 : ℕ
  baseG : ℕ
  bufBase : ℕ
  outBase : ℕ

private word_enc_structure encPMQueryEnv : PMQueryEnv where
  d : wordWords, d1 : wordWords, d2 : wordWords, qDataBase : wordWords,
  pow2D2 : wordWords, baseG : wordWords, bufBase : wordWords, outBase : wordWords

private instance : WordEncoding PMQueryEnv := ⟨8, encPMQueryEnv⟩

private def pmQueryStep (x : PMQueryEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let j := Prod.snd x
  let _ ← Memory.read 0
  let qVecBase ← pure (env.qDataBase + j * env.d)
  let ternU ← radixEncodeProg ⟨3, env.d1, qVecBase⟩
  let rowBase ← pure (env.baseG + ternU * env.pow2D2)
  Memory.write env.bufBase 0
  let qRightBase ← pure (qVecBase + env.d1)
  let expSt ← iterate expandStep ⟨qRightBase, env.bufBase⟩ env.d2 ⟨0, 1, 1⟩
  let sumSt ← iterate sumBufStep ⟨env.bufBase, rowBase⟩ expSt.len ⟨0, 0⟩
  Memory.write (env.outBase + 1 + j) sumSt.acc
  pure (j + 1)

private abbrev PMQueryStepSafe (w : ℕ) (x : PMQueryEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let j := Prod.snd x
  let qVecBase := env.qDataBase + j * env.d
  let rArgs : RadixArgs := ⟨3, env.d1, qVecBase⟩
  let ternU := (Memory.spec 0).clientResult s (radixEncodeProg rArgs)
  let s₁ := (Memory.spec 0).clientState s (radixEncodeProg rArgs)
  let rowBase := env.baseG + ternU * env.pow2D2
  let s₂ : Memory.State := ⟨Function.update s₁.mem env.bufBase 0, s₁.frontier⟩
  let qRightBase := qVecBase + env.d1
  let expProg := iterate expandStep ⟨qRightBase, env.bufBase⟩ env.d2 ⟨0, 1, 1⟩
  let expSt := (Memory.spec 0).clientResult s₂ expProg
  let s₃ := (Memory.spec 0).clientState s₂ expProg
  Fits w 3 ∧ Fits w qRightBase ∧ RadixEncodeSafe w rArgs s ∧ Fits w rowBase ∧
    iterationSafe expandStep ExpandStepSafe w ⟨qRightBase, env.bufBase⟩ env.d2 ⟨0, 1, 1⟩ s₂ ∧
    iterationSafe sumBufStep SumBufStepSafe w ⟨env.bufBase, rowBase⟩ expSt.len ⟨0, 0⟩ s₃ ∧
    Fits w (env.outBase + 1 + j) ∧ Fits w (j + 1)

private theorem pmQueryStep_realizes :
    Realizes .exact pmQueryStep (appendWords encPMQueryEnv wordWords) wordWords
      PMQueryStepSafe (fun _ _ => 0) := by
  unfold pmQueryStep
  realize [radixEncodeProg_realizes, expandStep_realizes, sumBufStep_realizes]
  all_goals
    first
    | exact h.1
    | exact h.1.of_le (by omega)
    | exact h.2.1
    | exact h.2.1.of_le (Nat.le_add_right _ _)
    | exact h.2.2.1
    | exact h.2.2.2.1
    | exact iterationSafe_imp h.2.2.2.2.1 (fun _ => rfl) (fun _ _ hs => hs)
    | exact iterationSafe_imp h.2.2.2.2.2.1 (fun _ => rfl) (fun _ _ hs => hs)
    | exact h.2.2.2.2.2.2.1
    | exact h.2.2.2.2.2.2.2

private structure SplitCoreArgs where
  d : ℕ
  d1 : ℕ
  n : ℕ
  q : ℕ
  dataBase : ℕ

private word_enc_structure encSplitCoreArgs : SplitCoreArgs where
  d : wordWords, d1 : wordWords, n : wordWords, q : wordWords, dataBase : wordWords

private instance : WordEncoding SplitCoreArgs := ⟨5, encSplitCoreArgs⟩

private def splitZetaCoreProg (a : SplitCoreArgs) : Memory.Prog ℕ := do
  let d1 ← pure (min a.d1 a.d)
  let d2 ← pure (a.d - d1)
  let pow3D1 ← powProg (3, d1)
  let pow2D2 ← powProg (2, d2)
  let tableSize ← pure (pow3D1 * pow2D2)
  let baseG ← Memory.alloc tableSize
  let bufBase ← Memory.allocDirty pow2D2
  let outLen ← pure (a.q + 1)
  let outBase ← Memory.allocDirty outLen
  let _ ← iterate pmScatterStep ⟨a.d, d1, d2, a.dataBase, pow2D2, baseG⟩ a.n 0
  let third ← pure (tableSize / 3)
  let _ ← iterate pmTernOuterStep ⟨baseG, third⟩ d1 pow2D2
  Memory.write outBase a.q
  let qDataBase ← pure (a.dataBase + a.n * a.d)
  let _ ← iterate pmQueryStep
    ⟨a.d, d1, d2, qDataBase, pow2D2, baseG, bufBase, outBase⟩ a.q 0
  pure outBase

private abbrev SplitCoreSafe (w : ℕ) (a : SplitCoreArgs) (s : Memory.State) : Prop :=
  let d1 := min a.d1 a.d
  let d2 := a.d - d1
  let pow3D1 := (Memory.spec 0).clientResult s (powProg (3, d1))
  let s₁ := (Memory.spec 0).clientState s (powProg (3, d1))
  let pow2D2 := (Memory.spec 0).clientResult s₁ (powProg (2, d2))
  let s₂ := (Memory.spec 0).clientState s₁ (powProg (2, d2))
  let tableSize := pow3D1 * pow2D2
  let baseG := s₂.frontier
  let s₃ : Memory.State := ⟨clear s₂.mem baseG tableSize, baseG + tableSize⟩
  let bufBase := s₃.frontier
  let s₄ : Memory.State := ⟨s₃.mem, bufBase + pow2D2⟩
  let outBase := s₄.frontier
  let s₅ : Memory.State := ⟨s₄.mem, outBase + (a.q + 1)⟩
  let s₆ := (Memory.spec 0).clientState s₅
    (iterate pmScatterStep ⟨a.d, d1, d2, a.dataBase, pow2D2, baseG⟩ a.n 0)
  let third := tableSize / 3
  let s₇ := (Memory.spec 0).clientState s₆ (iterate pmTernOuterStep ⟨baseG, third⟩ d1 pow2D2)
  let s₈ : Memory.State := ⟨Function.update s₇.mem outBase a.q, s₇.frontier⟩
  let qDataBase := a.dataBase + a.n * a.d
  Fits w 3 ∧ PowProgSafe w (3, d1) s ∧ PowProgSafe w (2, d2) s₁ ∧
    Fits w tableSize ∧ Fits w (a.q + 1) ∧
    iterationSafe pmScatterStep PMScatterStepSafe w
      ⟨a.d, d1, d2, a.dataBase, pow2D2, baseG⟩ a.n 0 s₅ ∧
    iterationSafe pmTernOuterStep PMTernOuterStepSafe w ⟨baseG, third⟩ d1 pow2D2 s₆ ∧
    Fits w qDataBase ∧
    iterationSafe pmQueryStep PMQueryStepSafe w
      ⟨a.d, d1, d2, qDataBase, pow2D2, baseG, bufBase, outBase⟩ a.q 0 s₈

private theorem splitZetaCoreProg_realizes :
    Realizes .exact splitZetaCoreProg encSplitCoreArgs wordWords
      SplitCoreSafe (fun _ _ => 0) := by
  unfold splitZetaCoreProg
  realize [powProg_realizes, pmScatterStep_realizes, pmTernOuterStep_realizes,
    pmQueryStep_realizes]
  all_goals
    first
    | exact min_le_right _ _
    | exact h.1
    | exact h.1.of_le (by omega)
    | exact by omega
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2.1
    | exact h.2.2.2.2.1
    | exact iterationSafe_imp h.2.2.2.2.2.1 (fun _ => rfl) (fun _ _ hs => hs)
    | exact iterationSafe_imp h.2.2.2.2.2.2.1 (fun _ => rfl) (fun _ _ hs => hs)
    | exact h.2.2.2.2.2.2.2.1
    | exact iterationSafe_imp h.2.2.2.2.2.2.2.2 (fun _ => rfl) (fun _ _ hs => hs)

/-! #### 5. Modular `FramedTriple` specifications for `splitZetaCoreProg` -/

private theorem matchesSplitPass_zero_iff {d1 d2 idx : ℕ} (hidx : idx < 3 ^ d1 * 2 ^ d2)
    (x : List Bool) :
    MatchesSplitPass d1 d2 0 idx x ↔
      evalRadix 3 d1 (fun k => (x.getD k false).toNat) * 2 ^ d2 +
        evalRadix 2 d2 (fun j => (x.getD (d1 + j) false).toNat) = idx := by
  have hp2_pos : 0 < 2 ^ d2 := Nat.two_pow_pos d2
  let tx := evalRadix 3 d1 (fun k => (x.getD k false).toNat)
  let bx := evalRadix 2 d2 (fun j => (x.getD (d1 + j) false).toNat)
  have hbx_lt : bx < 2 ^ d2 := evalRadix_lt_pow fun j _ => by cases x.getD (d1 + j) false <;> decide
  have hidx_div_lt : idx / 2 ^ d2 < 3 ^ d1 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hidx_mod_lt : idx % 2 ^ d2 < 2 ^ d2 := Nat.mod_lt idx hp2_pos
  have hpair_eq : tx * 2 ^ d2 + bx = idx ↔ tx = idx / 2 ^ d2 ∧ bx = idx % 2 ^ d2 := by
    constructor
    · rintro rfl
      rw [Nat.add_comm (tx * 2 ^ d2) bx, Nat.add_mul_div_right _ _ hp2_pos,
        Nat.div_eq_of_lt hbx_lt, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbx_lt]
      exact ⟨rfl, rfl⟩
    · rintro ⟨htx, hbx⟩
      rw [htx, hbx]
      have := Nat.div_add_mod idx (2 ^ d2)
      linarith [show (idx / 2 ^ d2) * 2 ^ d2 = 2 ^ d2 * (idx / 2 ^ d2) by ring]
  rw [hpair_eq,
    evalRadix_eq_iff_digits (by decide) (fun k _ => by cases x.getD k false <;> decide) hidx_div_lt,
    evalRadix_eq_iff_digits (by decide) (fun j _ => by cases x.getD (d1 + j) false <;> decide)
      hidx_mod_lt]
  unfold MatchesSplitPass
  constructor
  · rintro ⟨hno2, hleft, hright⟩
    refine ⟨fun k hk => ?_, hright⟩
    rcases hleft k hk with h2 | heq
    · have := hno2 k (Nat.zero_le k) hk
      omega
    · exact heq
  · rintro ⟨hleft, hright⟩
    refine ⟨fun k _ hk => ?_, fun k hk => Or.inr (hleft k hk), hright⟩
    rw [← hleft k hk]
    cases x.getD k false <;> decide

private theorem pmScatter_spec (db : List (List Bool)) (d d1 d2 dataBase baseG : ℕ)
    (hd_eq : d1 + d2 = d) {w : ℕ} (s₅ : Memory.State)
    (hfr_G : baseG + 3 ^ d1 * 2 ^ d2 ≤ s₅.frontier)
    (hdata_lt : dataBase + db.length * d ≤ baseG)
    (hzero : ∀ idx < 3 ^ d1 * 2 ^ d2, s₅.mem (baseG + idx) = 0)
    (hmem_db : ∀ i (hi : i < db.length), ∀ k < d,
      s₅.mem (dataBase + i * d + k) = (db[i].getD k false).toNat)
    (hfit_env : Fits w 3 ∧ Fits w (baseG + 3 ^ d1 * 2 ^ d2) ∧ Fits w (db.length + 2)) :
    let tableSize := 3 ^ d1 * 2 ^ d2
    iterationSafe pmScatterStep PMScatterStepSafe w
      ⟨d, d1, d2, dataBase, 2 ^ d2, baseG⟩ db.length 0 s₅ ∧
      Memory.FramedTriple w s₅
        (iterate pmScatterStep ⟨d, d1, d2, dataBase, 2 ^ d2, baseG⟩ db.length 0)
        ((d + 3) * db.length) (Set.Ico baseG (baseG + tableSize)) fun _ t =>
          t.frontier = s₅.frontier ∧
          ∀ idx < tableSize, t.mem (baseG + idx) =
            db.countP fun x => decide (MatchesSplitPass d1 d2 0 idx x) := by
  intro tableSize
  have hp3_pos : 1 ≤ 3 ^ d1 := Nat.one_le_pow d1 3 (by decide)
  have hp2_pos : 1 ≤ 2 ^ d2 := Nat.one_le_two_pow
  refine Memory.FramedTriple.iterate (w := w) (c := d + 3)
    (fun i cur t => cur = i ∧ t.frontier = s₅.frontier ∧
      ∀ idx < tableSize, t.mem (baseG + idx) =
        (db.take i).countP fun x => decide (MatchesSplitPass d1 d2 0 idx x))
    ⟨rfl, rfl, fun idx hidx => by simp [hzero idx hidx]⟩
    (fun i hi cur t ⟨hcur, ht_fr, ht_arr⟩ ⟨_, hframe⟩ => ?_)
    fun _ t ⟨_, ht_fr, harr⟩ _ =>
      ⟨ht_fr, fun idx hidx => by rw [harr idx hidx, List.take_of_length_le le_rfl]⟩
  subst cur
  let vecBase := dataBase + i * d
  have hvec_end : vecBase + d ≤ baseG := by
    have : (i + 1) * d ≤ db.length * d := Nat.mul_le_mul_right d hi
    dsimp [vecBase]
    linarith
  have hvec_mem : ∀ k < d, t.mem (vecBase + k) = (db[i].getD k false).toNat := fun k hk => by
    rw [hframe (vecBase + k) (by dsimp [tableSize] at *; omega) (by simp [Set.mem_Ico]; omega)]
    exact hmem_db i hi k hk
  obtain ⟨hr1_safe, hr1_ft⟩ := radixEncodeProg_spec (w := w) ⟨3, d1, vecBase⟩ t
    (by dsimp; omega) (by dsimp only [tableSize, vecBase] at *; omega)
    (fun k hk => by rw [hvec_mem k (by omega)]; cases db[i].getD k false <;> decide)
    (hfit_env.2.1.of_le (by dsimp only [vecBase] at *; omega))
    (hfit_env.2.1.of_le (by have := Nat.le_mul_of_pos_right (3 ^ d1) hp2_pos; dsimp only; omega))
  obtain ⟨hr2_safe, hr2_ft⟩ := radixEncodeProg_spec (w := w) ⟨2, d2, vecBase + d1⟩ t
    (by dsimp; omega) (by dsimp only [tableSize, vecBase] at *; omega)
    (fun j hj => by
      rw [show vecBase + d1 + j = vecBase + (d1 + j) by omega, hvec_mem (d1 + j) (by omega)]
      cases db[i].getD (d1 + j) false <;> decide)
    (hfit_env.2.1.of_le (by dsimp only [vecBase] at *; omega))
    (hfit_env.2.1.of_le (by have := Nat.le_mul_of_pos_left (2 ^ d2) hp3_pos; dsimp only; omega))
  have hr1_post := hr1_ft.post
  have hr2_post := hr2_ft.post
  rw [clientResult_width, clientState_width] at hr1_post hr2_post
  let ternX := evalRadix 3 d1 (fun k => (db[i].getD k false).toNat)
  let binX := evalRadix 2 d2 (fun j => (db[i].getD (d1 + j) false).toNat)
  have htern_eq : evalRadix 3 d1 (fun k => t.mem (vecBase + k)) = ternX :=
    evalRadix_congr fun k hk => hvec_mem k (by omega)
  have hbin_eq : evalRadix 2 d2 (fun j => t.mem (vecBase + d1 + j)) = binX :=
    evalRadix_congr fun j hj => by
      rw [show vecBase + d1 + j = vecBase + (d1 + j) by omega]
      exact hvec_mem (d1 + j) (by omega)
  have htern_lt : ternX < 3 ^ d1 := evalRadix_lt_pow fun k _ => by cases db[i].getD k false <;> decide
  have hbin_lt : binX < 2 ^ d2 := evalRadix_lt_pow fun j _ => by cases db[i].getD (d1 + j) false <;> decide
  let idxX := ternX * 2 ^ d2 + binX
  have hidx_lt : idxX < tableSize := by
    have : (ternX + 1) * 2 ^ d2 ≤ 3 ^ d1 * 2 ^ d2 := Nat.mul_le_mul_right _ htern_lt
    dsimp [idxX, tableSize]
    linarith [show (ternX + 1) * 2 ^ d2 = ternX * 2 ^ d2 + 2 ^ d2 by ring]
  have hcur_le : t.mem (baseG + idxX) ≤ i := by
    rw [ht_arr idxX hidx_lt]
    exact List.countP_le_length.trans (by simp [hi.le])
  have hs_step : PMScatterStepSafe w (⟨d, d1, d2, dataBase, 2 ^ d2, baseG⟩, i) t := by
    dsimp only [PMScatterStepSafe]
    rw [hr1_post.1, hr1_post.2, hr2_post.1, hr2_post.2]
    dsimp only at htern_eq hbin_eq ⊢
    rw [htern_eq, hbin_eq]
    exact ⟨hfit_env.1, hfit_env.2.1.of_le (by omega), hr1_safe, hr2_safe,
      hfit_env.2.1.of_le (by dsimp [tableSize, idxX] at hidx_lt; omega),
      hfit_env.2.2.of_le (by dsimp [idxX] at hcur_le; omega), hfit_env.2.2.of_le (by omega)⟩
  refine ⟨hs_step, ?_⟩
  have hfr0_pos : 0 < t.frontier := by dsimp [tableSize] at *; omega
  have hr1_ft' : Memory.FramedTriple w t (radixEncodeProg ⟨3, d1, vecBase⟩) d1 ∅
      fun r t' => r = ternX ∧ t' = t := by simpa only [htern_eq] using hr1_ft
  have hr2_ft' : Memory.FramedTriple w t (radixEncodeProg ⟨2, d2, vecBase + d1⟩) d2 ∅
      fun r t' => r = binX ∧ t' = t := by simpa only [hbin_eq] using hr2_ft
  have hcell_lt : baseG + idxX < t.frontier := by dsimp [tableSize] at *; omega
  have hfit_inc : Fits w (t.mem (baseG + idxX) + 1) := hfit_env.2.2.of_le (by omega)
  unfold pmScatterStep
  simp only [pure_bind]
  eapply Memory.FramedTriple.mono (by omega) (fun _ _ => id)
  apply Memory.FramedTriple.read_bind hfr0_pos
  eapply Memory.FramedTriple.call_eq hr1_ft' (Set.empty_subset _)
  eapply Memory.FramedTriple.call_eq hr2_ft' (Set.empty_subset _)
  apply Memory.FramedTriple.read_bind hcell_lt
  apply Memory.FramedTriple.write_bind_of_mem hcell_lt hfit_inc
    (by simp only [Set.mem_Ico]; dsimp [idxX] at hidx_lt; omega)
  refine Memory.FramedTriple.pure (c := 0) ⟨rfl, ht_fr, fun idx hidx => ?_⟩
  dsimp only
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.countP_append,
    List.countP_singleton]
  by_cases hidx_eq : idx = idxX
  · subst hidx_eq
    rw [Function.update_self, ht_arr idxX hidx_lt,
      decide_eq_true ((matchesSplitPass_zero_iff hidx_lt _).mpr rfl)]
    simp
  · rw [Function.update_of_ne (by dsimp [idxX]; omega), ht_arr idx hidx,
      decide_eq_false (mt (matchesSplitPass_zero_iff hidx _).mp (Ne.symm hidx_eq))]
    simp

private theorem three_mul_ternStep_le {d1 d2 pass : ℕ} (hpass : pass < d1) :
    3 * (3 ^ pass * 2 ^ d2) ≤ 3 ^ d1 * 2 ^ d2 := by
  have h3 : 3 ^ (pass + 1) ≤ 3 ^ d1 := Nat.pow_le_pow_right (by decide) hpass
  rw [pow_succ'] at h3
  calc 3 * (3 ^ pass * 2 ^ d2) = (3 * 3 ^ pass) * 2 ^ d2 := by ring
    _ ≤ 3 ^ d1 * 2 ^ d2 := Nat.mul_le_mul_right _ h3

private theorem matchesSplitPass_succ_countP_ternIdx2 (db : List (List Bool))
    {d1 d2 pass p : ℕ} (hpass : pass < d1) :
    let step := 3 ^ pass * 2 ^ d2
    (db.countP fun x => decide (MatchesSplitPass d1 d2 (pass + 1) (ternIdx2 step p) x)) =
      (db.countP fun x => decide (MatchesSplitPass d1 d2 pass (ternIdx0 step p) x)) +
        (db.countP fun x => decide (MatchesSplitPass d1 d2 pass (ternIdx1 step p) x)) := by
  intro step
  have hmod_div (t : ℕ) (ht : t < 3) :
      (ternIdx0 step p + t * step) % 2 ^ d2 = p % 2 ^ d2 ∧
      ∀ r, (((ternIdx0 step p + t * step) / 2 ^ d2) / 3 ^ r) % 3 =
        if r < pass then ((p % step) / 2 ^ d2 / 3 ^ r) % 3
        else if r = pass then t
        else ((p / step) / 3 ^ (r - pass - 1)) % 3 := by
    obtain ⟨hmod, hdiv, hu_lt⟩ := ternIdx_mod_div_pow2 d2 pass p t
    exact ⟨hmod, fun r => by
      dsimp only [step] at hdiv ⊢
      rw [hdiv]
      exact ternDigit_block (q := p / step) hu_lt ht r⟩
  have hstep_fwd {x : List Bool} {t : ℕ} (ht : t < 2) (hbit : (x.getD pass false).toNat = t)
      (h : MatchesSplitPass d1 d2 (pass + 1) (ternIdx2 step p) x) :
      MatchesSplitPass d1 d2 pass (ternIdx0 step p + t * step) x := by
    obtain ⟨hno2, hleft, hright⟩ := h
    obtain ⟨hmod2, hdig2⟩ := hmod_div 2 (by decide)
    obtain ⟨hmodt, hdigt⟩ := hmod_div t (by omega)
    refine ⟨fun k hk1 hk2 => ?_, fun k hk => ?_, ?_⟩
    · rw [hdigt k]
      by_cases hkp : k = pass
      · subst hkp
        simp [ht]
      · have h2 := hno2 k (by omega) hk2
        rw [show ternIdx2 step p = ternIdx0 step p + 2 * step from rfl, hdig2 k] at h2
        simpa only [hkp, ↓reduceIte] using h2
    · rw [hdigt k]
      by_cases hkp : k = pass
      · subst hkp
        right
        simp [hbit]
      · have h2 := hleft k hk
        rw [show ternIdx2 step p = ternIdx0 step p + 2 * step from rfl, hdig2 k] at h2
        simpa only [hkp, ↓reduceIte] using h2
    · rw [hmodt, ← hmod2]
      exact hright
  have hstep_bwd {x : List Bool} {t : ℕ} (ht : t < 2)
      (h : MatchesSplitPass d1 d2 pass (ternIdx0 step p + t * step) x) :
      MatchesSplitPass d1 d2 (pass + 1) (ternIdx2 step p) x := by
    obtain ⟨hno2, hleft, hright⟩ := h
    obtain ⟨hmod2, hdig2⟩ := hmod_div 2 (by decide)
    obtain ⟨hmodt, hdigt⟩ := hmod_div t (by omega)
    refine ⟨fun k hk1 hk2 => ?_, fun k hk => ?_, ?_⟩
    · have hkp : k ≠ pass := by omega
      have ht' := hno2 k (by omega) hk2
      rw [hdigt k] at ht'
      rw [show ternIdx2 step p = ternIdx0 step p + 2 * step from rfl, hdig2 k]
      simpa only [hkp, ↓reduceIte] using ht'
    · rw [show ternIdx2 step p = ternIdx0 step p + 2 * step from rfl, hdig2 k]
      by_cases hkp : k = pass
      · subst hkp
        left
        simp
      · have ht' := hleft k hk
        rw [hdigt k] at ht'
        simpa only [hkp, ↓reduceIte] using ht'
    · rw [show ternIdx2 step p = ternIdx0 step p + 2 * step from rfl, hmod2, ← hmodt]
      exact hright
  refine countP_disjoint_or db _ _ _ (fun x _ => ⟨fun h => ?_, ?_⟩) (fun x _ => ?_)
  · cases hx : x.getD pass false
    · left
      simpa using hstep_fwd (t := 0) (by decide) (by simp [hx]) h
    · right
      simpa [ternIdx1] using hstep_fwd (t := 1) (by decide) (by simp [hx]) h
  · rintro (h0 | h1)
    · exact hstep_bwd (t := 0) (by decide) (by simpa using h0)
    · exact hstep_bwd (t := 1) (by decide) (by simpa [ternIdx1] using h1)
  · rintro ⟨⟨_, hleft0, _⟩, ⟨_, hleft1, _⟩⟩
    have hc0 := hleft0 pass hpass
    have hc1 := hleft1 pass hpass
    have hd0 := (hmod_div 0 (by decide)).2 pass
    have hd1 := (hmod_div 1 (by decide)).2 pass
    simp only [zero_mul, add_zero, one_mul, lt_irrefl, ↓reduceIte] at hd0 hd1
    rw [hd0] at hc0
    rw [show ternIdx1 step p = ternIdx0 step p + step from rfl, hd1] at hc1
    omega

private theorem pmTernPass_spec (db : List (List Bool)) (d1 d2 baseG pass : ℕ)
    (hpass : pass < d1) {w : ℕ} (t : Memory.State)
    (ht_fr : baseG + 3 ^ d1 * 2 ^ d2 ≤ t.frontier)
    (ht_arr : ∀ idx < 3 ^ d1 * 2 ^ d2,
      t.mem (baseG + idx) = db.countP fun x => decide (MatchesSplitPass d1 d2 pass idx x))
    (hfit_env : Fits w (baseG + 3 ^ d1 * 2 ^ d2) ∧ Fits w db.length) :
    let step := 3 ^ pass * 2 ^ d2
    let third := (3 ^ d1 * 2 ^ d2) / 3
    iterationSafe pmTernPassStep PMTernPassStepSafe w ⟨baseG, step⟩ third 0 t ∧
      Memory.FramedTriple w t (iterate pmTernPassStep ⟨baseG, step⟩ third 0)
        (3 * third) (Set.Ico baseG (baseG + 3 ^ d1 * 2 ^ d2)) fun _ t' =>
          t'.frontier = t.frontier ∧
          ∀ idx < 3 ^ d1 * 2 ^ d2, t'.mem (baseG + idx) =
            db.countP fun x => decide (MatchesSplitPass d1 d2 (pass + 1) idx x) := by
  intro step third
  have hstep_pos : 0 < step := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos d2)
  refine Memory.FramedTriple.iterate (w := w)
    (fun p cur u => cur = p ∧ u.frontier = t.frontier ∧
      ∀ idx < 3 ^ d1 * 2 ^ d2, u.mem (baseG + idx) =
        if ∃ r < p, ternIdx2 step r = idx then
          db.countP fun x => decide (MatchesSplitPass d1 d2 (pass + 1) idx x)
        else db.countP fun x => decide (MatchesSplitPass d1 d2 pass idx x))
    ⟨rfl, rfl, fun idx hidx => by simpa using ht_arr idx hidx⟩
    (fun p hp cur u ⟨hcur, hu_fr, hu_arr⟩ _ => ?_)
    fun _ t' ⟨_, ht'_fr, harr'⟩ _ =>
      ⟨ht'_fr, fun idx hidx => by
        rw [harr' idx hidx]
        simp only [third, step, exists_ternIdx2_iff hpass hidx]
        by_cases hdig2 : ((idx / 2 ^ d2) / 3 ^ pass) % 3 = 2
        · simp [hdig2]
        · rw [ite_eq_right hdig2]
          refine List.countP_congr fun x _ => ?_
          simp only [decide_eq_true_eq]
          unfold MatchesSplitPass
          refine and_congr ?_ Iff.rfl
          constructor
          · intro h k _ hk2
            exact h k (by omega) hk2
          · intro h k hk1 hk2
            by_cases hk_eq : k = pass
            · subst hk_eq
              have hlt3 : ((idx / 2 ^ d2) / 3 ^ k) % 3 < 3 := Nat.mod_lt _ (by decide)
              omega
            · exact h k (by omega) hk2⟩
  subst cur
  have hi2_lt : ternIdx2 step p < 3 ^ d1 * 2 ^ d2 := ternIdx2_lt_table hpass hp
  have hi1_lt : ternIdx1 step p < 3 ^ d1 * 2 ^ d2 := by
    dsimp only [ternIdx1, ternIdx2] at hi2_lt ⊢
    omega
  have hi0_lt : ternIdx0 step p < 3 ^ d1 * 2 ^ d2 := by
    dsimp only [ternIdx2] at hi2_lt
    omega
  have hnot_other (t_val : ℕ) (ht_lt : t_val < 2) :
      ¬∃ r < p, ternIdx2 step r = ternIdx0 step p + t_val * step := by
    rintro ⟨r, _, heq⟩
    obtain ⟨_, hdiv2, hu2⟩ := ternIdx_mod_div_pow2 d2 pass r 2
    obtain ⟨_, hdiv_t, hut⟩ := ternIdx_mod_div_pow2 d2 pass p t_val
    have hd2 := ternDigit_block (q := r / (3 ^ pass * 2 ^ d2)) (t := 2) hu2 (by decide) pass
    have hdt := ternDigit_block (q := p / (3 ^ pass * 2 ^ d2)) (t := t_val) hut (by omega) pass
    simp only [lt_irrefl, ↓reduceIte] at hd2 hdt
    have hcongr : (((ternIdx0 step r + 2 * step) / 2 ^ d2) / 3 ^ pass) % 3 =
        (((ternIdx0 step p + t_val * step) / 2 ^ d2) / 3 ^ pass) % 3 := by
      dsimp only [ternIdx2] at heq
      rw [heq]
    dsimp only [step] at hcongr
    rw [hdiv2, hdiv_t, hd2, hdt] at hcongr
    omega
  have hmem0 : u.mem (baseG + ternIdx0 step p) =
      db.countP fun x => decide (MatchesSplitPass d1 d2 pass (ternIdx0 step p) x) := by
    simpa [show ¬∃ r < p, ternIdx2 step r = ternIdx0 step p by simpa using hnot_other 0 (by decide)]
      using hu_arr _ hi0_lt
  have hmem1 : u.mem (baseG + ternIdx1 step p) =
      db.countP fun x => decide (MatchesSplitPass d1 d2 pass (ternIdx1 step p) x) := by
    simpa [show ¬∃ r < p, ternIdx2 step r = ternIdx1 step p by
        simpa [ternIdx1] using hnot_other 1 (by decide)]
      using hu_arr _ hi1_lt
  have hsum_eq : u.mem (baseG + ternIdx0 step p) + u.mem (baseG + ternIdx1 step p) =
      db.countP fun x => decide (MatchesSplitPass d1 d2 (pass + 1) (ternIdx2 step p) x) := by
    rw [hmem0, hmem1, matchesSplitPass_succ_countP_ternIdx2 db hpass]
  have hsum_le : u.mem (baseG + ternIdx0 step p) + u.mem (baseG + ternIdx1 step p) ≤ db.length :=
    hsum_eq ▸ List.countP_le_length
  have h3step_le : 3 * step ≤ 3 ^ d1 * 2 ^ d2 := three_mul_ternStep_le hpass
  have ha2_eq : baseG + ternIdx0 step p + step + step = baseG + ternIdx2 step p := by
    dsimp only [ternIdx2]; omega
  have ha1_eq : baseG + ternIdx0 step p + step = baseG + ternIdx1 step p := by
    dsimp only [ternIdx1]; omega
  have ha0_fr : baseG + ternIdx0 step p < u.frontier := by omega
  have ha1_fr : baseG + ternIdx0 step p + step < u.frontier := by omega
  have ha2_fr : baseG + ternIdx0 step p + step + step < u.frontier := by omega
  have hfit_sum : Fits w (u.mem (baseG + ternIdx0 step p) +
      u.mem (baseG + ternIdx0 step p + step)) := ha1_eq.symm ▸ hfit_env.2.of_le hsum_le
  refine ⟨⟨Nat.ne_of_gt hstep_pos, hfit_env.1.of_le (by dsimp only; omega),
    hfit_env.1.of_le (by dsimp only; omega), hfit_sum,
    hfit_env.1.of_le (by dsimp only [third] at hp ⊢; omega)⟩, ?_⟩
  unfold pmTernPassStep
  simp only [pure_bind]
  framed_triple
  refine ⟨rfl, hu_fr, fun idx hidx => ?_⟩
  dsimp only
  rw [ha2_eq, ha1_eq]
  by_cases hidx_eq : idx = ternIdx2 step p
  · subst hidx_eq
    rw [Function.update_self, hsum_eq, ite_eq_left ⟨p, Nat.lt_succ_self p, rfl⟩]
  · rw [Function.update_of_ne (by omega), hu_arr idx hidx]
    simp only [Nat.exists_lt_succ_right, Ne.symm hidx_eq, or_false]

private theorem pmTernYates_spec (db : List (List Bool)) (d1 d2 baseG : ℕ) {w : ℕ}
    (s₆ : Memory.State) (hs₆_fr : baseG + 3 ^ d1 * 2 ^ d2 ≤ s₆.frontier)
    (hs₆_arr : ∀ idx < 3 ^ d1 * 2 ^ d2,
      s₆.mem (baseG + idx) = db.countP fun x => decide (MatchesSplitPass d1 d2 0 idx x))
    (hfit_env : Fits w 3 ∧ Fits w (baseG + 3 ^ d1 * 2 ^ d2) ∧ Fits w db.length) :
    let third := (3 ^ d1 * 2 ^ d2) / 3
    iterationSafe pmTernOuterStep PMTernOuterStepSafe w ⟨baseG, third⟩ d1 (2 ^ d2) s₆ ∧
      Memory.FramedTriple w s₆ (iterate pmTernOuterStep ⟨baseG, third⟩ d1 (2 ^ d2))
        ((1 + 3 * third) * d1) (Set.Ico baseG (baseG + 3 ^ d1 * 2 ^ d2)) fun _ t =>
          t.frontier = s₆.frontier ∧
          ∀ idx < 3 ^ d1 * 2 ^ d2, t.mem (baseG + idx) =
            db.countP fun x => decide (MatchesSplitPass d1 d2 d1 idx x) := by
  intro third
  refine Memory.FramedTriple.iterate (w := w)
    (fun pass step t => step = 3 ^ pass * 2 ^ d2 ∧ t.frontier = s₆.frontier ∧
      ∀ idx < 3 ^ d1 * 2 ^ d2, t.mem (baseG + idx) =
        db.countP fun x => decide (MatchesSplitPass d1 d2 pass idx x))
    ⟨by simp, rfl, hs₆_arr⟩
    (fun pass hpass step t ⟨hstep, ht_fr, ht_arr⟩ _ => ?_)
    fun _ t ⟨_, ht_fr, harr⟩ _ => ⟨ht_fr, harr⟩
  subst step
  obtain ⟨hpass_safe, hpass_ft⟩ := pmTernPass_spec db d1 d2 baseG pass hpass t (by omega)
    ht_arr ⟨hfit_env.2.1, hfit_env.2.2⟩
  have h3step_le : 3 * (3 ^ pass * 2 ^ d2) ≤ 3 ^ d1 * 2 ^ d2 := three_mul_ternStep_le hpass
  refine ⟨⟨hfit_env.1, hpass_safe, hfit_env.2.1.of_le (by omega)⟩, ?_⟩
  have hfr0_pos : 0 < t.frontier := by
    have : 1 ≤ 3 ^ d1 * 2 ^ d2 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos d2)
    omega
  exact framedTriple_read0_call_pure hfr0_pos hpass_ft fun _ _ ht' =>
    ⟨by rw [pow_succ']; ring, ht'.1.trans ht_fr, ht'.2⟩

private theorem addPow_spec (prev : List ℕ) (bufBase pow2 : ℕ) (r d2 : ℕ) (hr : r < d2)
    (hprev_len : prev.length ≤ 2 ^ r) (hprev_lt : ∀ b ∈ prev, b < 2 ^ r) (hpow : pow2 = 2 ^ r)
    {w : ℕ} (t : Memory.State) (ht_fr : bufBase + 2 ^ d2 ≤ t.frontier)
    (hbuf : ∀ m (hm : m < prev.length), t.mem (bufBase + m) = prev[m])
    (hfit_buf : Fits w (bufBase + 2 ^ d2)) :
    iterationSafe addPowStep AddPowStepSafe w ⟨bufBase, pow2⟩ prev.length 0 t ∧
      Memory.FramedTriple w t (iterate addPowStep ⟨bufBase, pow2⟩ prev.length 0)
        (2 * prev.length) (Set.Ico bufBase (bufBase + 2 ^ d2)) fun _ t' =>
          t'.frontier = t.frontier ∧
          ∀ m (hm : m < prev.length), t'.mem (bufBase + m) = prev[m] + pow2 := by
  have hpow2_le : 2 ^ (r + 1) ≤ 2 ^ d2 := Nat.pow_le_pow_right (by decide) hr
  refine Memory.FramedTriple.iterate (w := w)
    (fun k cur u => cur = k ∧ u.frontier = t.frontier ∧
      ∀ m (hm : m < prev.length), u.mem (bufBase + m) = if m < k then prev[m] + pow2 else prev[m])
    ⟨rfl, rfl, fun m hm => by simp [hbuf m hm]⟩
    (fun k hk cur u ⟨hcur, hu_fr, hu_buf⟩ _ => ?_)
    fun _ t' ⟨_, ht'_fr, hbuf'⟩ _ =>
      ⟨ht'_fr, fun m hm => by simpa [hm] using hbuf' m hm⟩
  subst cur
  have huk : u.mem (bufBase + k) = prev[k] := by simpa using hu_buf k hk
  have hv_lt : prev[k] < 2 ^ r := hprev_lt prev[k] (List.getElem_mem hk)
  have hsum_lt : u.mem (bufBase + k) + pow2 < 2 ^ d2 := by
    rw [huk, hpow]; rw [pow_succ'] at hpow2_le; omega
  have haddr_lt : bufBase + k < u.frontier := by
    have : 2 ^ r ≤ 2 ^ d2 := Nat.pow_le_pow_right (by decide) hr.le
    omega
  refine ⟨⟨hfit_buf.of_le (by
      dsimp only
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr.le; omega),
    hfit_buf.of_le (by dsimp only; omega),
    hfit_buf.of_le (by
      dsimp only
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr.le; omega)⟩, ?_⟩
  have hfit_wr : Fits w (u.mem (bufBase + k) + pow2) := hfit_buf.of_le (by omega)
  unfold addPowStep
  simp only [pure_bind]
  framed_triple
  refine ⟨rfl, hu_fr, fun m hm => ?_⟩
  dsimp only
  by_cases hmk : m = k
  · subst hmk
    rw [Function.update_self, huk, ite_eq_left (Nat.lt_succ_self m)]
  · rw [Function.update_of_ne (by omega), hu_buf m hm]
    by_cases hlt : m < k
    · simp [hlt, Nat.lt_succ_of_lt hlt]
    · have : ¬m < k + 1 := by omega
      simp [hlt, this]

private theorem dupPow_spec (prev : List ℕ) (bufBase pow2 : ℕ) (r d2 : ℕ) (hr : r < d2)
    (hprev_len : prev.length ≤ 2 ^ r) (hprev_lt : ∀ b ∈ prev, b < 2 ^ r) (hpow : pow2 = 2 ^ r)
    {w : ℕ} (t : Memory.State) (ht_fr : bufBase + 2 ^ d2 ≤ t.frontier)
    (hbuf : ∀ m (hm : m < prev.length), t.mem (bufBase + m) = prev[m])
    (hfit_buf : Fits w (bufBase + 2 ^ d2)) :
    iterationSafe dupPowStep DupPowStepSafe w ⟨bufBase, prev.length, pow2⟩ prev.length 0 t ∧
      Memory.FramedTriple w t (iterate dupPowStep ⟨bufBase, prev.length, pow2⟩ prev.length 0)
        (2 * prev.length) (Set.Ico bufBase (bufBase + 2 ^ d2)) fun _ t' =>
          t'.frontier = t.frontier ∧
          ∀ m (hm : m < (prev ++ prev.map (· + pow2)).length),
            t'.mem (bufBase + m) = (prev ++ prev.map (· + pow2))[m] := by
  have hpow2_le : 2 ^ (r + 1) ≤ 2 ^ d2 := Nat.pow_le_pow_right (by decide) hr
  have h2len_le : 2 * prev.length ≤ 2 ^ d2 := by rw [pow_succ'] at hpow2_le; omega
  refine Memory.FramedTriple.iterate (w := w)
    (fun k cur u => cur = k ∧ u.frontier = t.frontier ∧
      (∀ m (hm : m < prev.length), u.mem (bufBase + m) = prev[m]) ∧
      (∀ m, m < k → (hm : m < prev.length) →
        u.mem (bufBase + prev.length + m) = prev[m] + pow2))
    ⟨rfl, rfl, hbuf, fun _ hm _ => absurd hm (Nat.not_lt_zero _)⟩
    (fun k hk cur u ⟨hcur, hu_fr, hu_lo, hu_hi⟩ _ => ?_)
    fun _ t' ⟨hcur, ht'_fr, hlo, hhi⟩ _ =>
      ⟨ht'_fr, fun m hm => by
        rcases lt_or_ge m prev.length with hlt | hge
        · rw [List.getElem_append_left hlt]
          exact hlo m hlt
        · have hm' : m - prev.length < prev.length := by
            simp only [List.length_append, List.length_map] at hm; omega
          rw [List.getElem_append_right hge, List.getElem_map]
          have hadd : bufBase + m = bufBase + prev.length + (m - prev.length) := by omega
          rw [hadd]
          exact hhi (m - prev.length) (hcur ▸ hm') hm'⟩
  subst cur
  have huk : u.mem (bufBase + k) = prev[k] := hu_lo k hk
  have hv_lt : prev[k] < 2 ^ r := hprev_lt prev[k] (List.getElem_mem hk)
  have hsum_lt : u.mem (bufBase + k) + pow2 < 2 ^ d2 := by
    rw [huk, hpow]; rw [pow_succ'] at hpow2_le; omega
  have hr_fr : bufBase + k < u.frontier := by omega
  have hw_fr : bufBase + prev.length + k < u.frontier := by omega
  have hfit_wr : Fits w (u.mem (bufBase + k) + pow2) := hfit_buf.of_le (by omega)
  refine ⟨⟨hfit_buf.of_le (by dsimp only; omega), hfit_wr,
    hfit_buf.of_le (by dsimp only; omega)⟩, ?_⟩
  unfold dupPowStep
  framed_triple
  refine ⟨rfl, hu_fr, fun m hm => ?_, fun m hlt_k hm => ?_⟩
  · dsimp only
    rw [Function.update_of_ne (by omega)]
    exact hu_lo m hm
  · dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt_k with hlt | rfl
    · rw [Function.update_of_ne (by omega)]
      exact hu_hi m hlt hm
    · rw [Function.update_self, huk]

private theorem expandStep_spec (symAt : ℕ → ℕ) (qRightBase bufBase d2 r : ℕ) (hr : r < d2)
    {w : ℕ} (t : Memory.State) (ht_fr : bufBase + 2 ^ d2 ≤ t.frontier)
    (hq_lt : qRightBase + d2 ≤ bufBase) (hsym_mem : t.mem (qRightBase + r) = symAt r)
    (ht_buf : ∀ m (hm : m < (matchPrefix symAt r).length),
      t.mem (bufBase + m) = (matchPrefix symAt r)[m])
    (hfit_buf : Fits w 1 ∧ Fits w (bufBase + 2 ^ d2)) :
    let st : ExpandState := ⟨r, (matchPrefix symAt r).length, 2 ^ r⟩
    ExpandStepSafe w (⟨qRightBase, bufBase⟩, st) t ∧
      Memory.FramedTriple w t (expandStep (⟨qRightBase, bufBase⟩, st)) (1 + 2 * 2 ^ r)
        (Set.Ico bufBase (bufBase + 2 ^ d2)) fun st' t' =>
          st'.idx = r + 1 ∧ st'.len = (matchPrefix symAt (r + 1)).length ∧
          st'.pow2 = 2 ^ (r + 1) ∧ t'.frontier = t.frontier ∧
          ∀ m (hm : m < (matchPrefix symAt (r + 1)).length),
            t'.mem (bufBase + m) = (matchPrefix symAt (r + 1))[m] := by
  intro st
  let prev := matchPrefix symAt r
  have hprev_len : prev.length ≤ 2 ^ r := length_matchPrefix_le symAt r
  have hprev_lt : ∀ b ∈ prev, b < 2 ^ r := fun _ hb => lt_two_pow_of_mem_matchPrefix hb
  have hpow2_le : 2 ^ (r + 1) ≤ 2 ^ d2 := Nat.pow_le_pow_right (by decide) hr
  have hq_fr : qRightBase + r < t.frontier := by omega
  have hfit_q : Fits w (qRightBase + r) := hfit_buf.2.of_le (by omega)
  have hfit_idx1 : Fits w (r + 1) :=
    hfit_buf.2.of_le (by have := Nat.lt_two_pow_self (n := d2); omega)
  have hfit_pow2 : Fits w (2 ^ r + 2 ^ r) :=
    hfit_buf.2.of_le (by rw [pow_succ'] at hpow2_le; omega)
  have hpow2_eq : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by
    rw [pow_succ']
    ring
  by_cases h0 : symAt r = 0
  · have hmp : matchPrefix symAt (r + 1) = prev := by
      unfold matchPrefix
      rw [ite_eq_left h0]
    refine ⟨⟨hfit_buf.1, hfit_q, hfit_idx1, hfit_pow2, by simp [st, hsym_mem, h0]⟩, ?_⟩
    unfold expandStep
    simp only [pure_bind]
    refine Memory.FramedTriple.mono (by omega) (fun _ _ => id)
      (Memory.FramedTriple.read_bind hq_fr ?_)
    rw [ite_eq_left (hsym_mem.trans h0)]
    exact Memory.FramedTriple.pure (c := 0)
      ⟨rfl, hmp.symm ▸ rfl, hpow2_eq, rfl, fun m hm => by simpa only [hmp] using ht_buf m (hmp ▸ hm)⟩
  · by_cases h1 : symAt r = 1
    · have hmp : matchPrefix symAt (r + 1) = prev.map (· + 2 ^ r) := by
        unfold matchPrefix
        rw [ite_eq_right h0, ite_eq_left h1]
      obtain ⟨hadd_safe, hadd_ft⟩ := addPow_spec prev bufBase (2 ^ r) r d2 hr hprev_len
        hprev_lt rfl t ht_fr ht_buf hfit_buf.2
      refine ⟨⟨hfit_buf.1, hfit_q, hfit_idx1, hfit_pow2, by
        dsimp only [st]
        rw [ite_eq_right (hsym_mem ▸ h0), ite_eq_left (hsym_mem.trans h1)]
        exact hadd_safe⟩, ?_⟩
      unfold expandStep
      simp only [pure_bind]
      refine Memory.FramedTriple.mono (by omega) (fun _ _ => id)
        (Memory.FramedTriple.read_bind hq_fr ?_)
      rw [ite_eq_right (hsym_mem ▸ h0), ite_eq_left (hsym_mem.trans h1)]
      exact Memory.FramedTriple.call hadd_ft subset_rfl fun _ t' ht' _ =>
        Memory.FramedTriple.pure (c := 0)
          ⟨rfl, by dsimp only; rw [hmp, List.length_map], hpow2_eq, ht'.1, fun m hm => by
            simp only [hmp, List.length_map, List.getElem_map] at hm ⊢
            exact ht'.2 m hm⟩
    · have hmp : matchPrefix symAt (r + 1) = prev ++ prev.map (· + 2 ^ r) := by
        unfold matchPrefix
        rw [ite_eq_right h0, ite_eq_right h1]
      obtain ⟨hdup_safe, hdup_ft⟩ := dupPow_spec prev bufBase (2 ^ r) r d2 hr hprev_len
        hprev_lt rfl t ht_fr ht_buf hfit_buf.2
      have hfit_len2 : Fits w (prev.length + prev.length) :=
        hfit_buf.2.of_le (by rw [pow_succ'] at hpow2_le; omega)
      refine ⟨⟨hfit_buf.1, hfit_q, hfit_idx1, hfit_pow2, by
        dsimp only [st]
        rw [ite_eq_right (hsym_mem ▸ h0), ite_eq_right (hsym_mem ▸ h1)]
        exact ⟨hdup_safe, hfit_len2⟩⟩, ?_⟩
      unfold expandStep
      simp only [pure_bind]
      refine Memory.FramedTriple.mono (by omega) (fun _ _ => id)
        (Memory.FramedTriple.read_bind hq_fr ?_)
      rw [ite_eq_right (hsym_mem ▸ h0), ite_eq_right (hsym_mem ▸ h1)]
      exact Memory.FramedTriple.call hdup_ft subset_rfl fun _ t' ht' _ =>
        Memory.FramedTriple.pure (c := 0)
          ⟨rfl, by dsimp only; rw [hmp, List.length_append, List.length_map], hpow2_eq, ht'.1,
            fun m hm => by
              simp only [hmp] at hm ⊢
              exact ht'.2 m hm⟩

private theorem pmExpand_spec (symAt : ℕ → ℕ) (qRightBase bufBase d2 : ℕ) {w : ℕ}
    (s₂ : Memory.State)
    (hfr_buf : bufBase + 2 ^ d2 ≤ s₂.frontier)
    (hq_lt : qRightBase + d2 ≤ bufBase)
    (hs₂_buf0 : s₂.mem bufBase = 0)
    (hs₂_q : ∀ r < d2, s₂.mem (qRightBase + r) = symAt r)
    (hfit_buf : Fits w 1 ∧ Fits w (bufBase + 2 ^ d2)) :
    iterationSafe expandStep ExpandStepSafe w ⟨qRightBase, bufBase⟩ d2 ⟨0, 1, 1⟩ s₂ ∧
      Memory.FramedTriple w s₂ (iterate expandStep ⟨qRightBase, bufBase⟩ d2 ⟨0, 1, 1⟩)
        (d2 + 2 * 2 ^ d2) (Set.Ico bufBase (bufBase + 2 ^ d2)) fun st t =>
          t.frontier = s₂.frontier ∧
          st.len = (matchPrefix symAt d2).length ∧
          ∀ m (hm : m < (matchPrefix symAt d2).length),
            t.mem (bufBase + m) = (matchPrefix symAt d2)[m] := by
  have hiter := Memory.FramedTriple.iterate_sum (w := w)
    (body := expandStep) (safe := ExpandStepSafe)
    (d := (⟨qRightBase, bufBase⟩ : ExpandEnv)) (n := d2) (a₀ := (⟨0, 1, 1⟩ : ExpandState))
    (s := s₂) (S := Set.Ico bufBase (bufBase + 2 ^ d2))
    (Q := fun (st : ExpandState) (t : Memory.State) =>
      t.frontier = s₂.frontier ∧
      st.len = (matchPrefix symAt d2).length ∧
      ∀ m (hm : m < (matchPrefix symAt d2).length),
        t.mem (bufBase + m) = (matchPrefix symAt d2)[m])
    (cost := fun r => 1 + 2 * 2 ^ r)
    (fun (r : ℕ) (st : ExpandState) (t : Memory.State) =>
      st.idx = r ∧ st.len = (matchPrefix symAt r).length ∧ st.pow2 = 2 ^ r ∧
      t.frontier = s₂.frontier ∧
      ∀ m (hm : m < (matchPrefix symAt r).length), t.mem (bufBase + m) = (matchPrefix symAt r)[m])
    ⟨rfl, rfl, rfl, rfl, fun m hm => by
      have hm0 : m = 0 := by simp [matchPrefix] at hm; omega
      subst hm0
      simpa [matchPrefix] using hs₂_buf0⟩
    (fun r hr st t ⟨hidx, hlen, hpow, ht_fr, ht_buf⟩ ⟨_, hframe⟩ => by
      rcases st with ⟨idx, len, pow2⟩
      dsimp only at hidx hlen hpow ⊢
      subst idx len pow2
      have hsym_mem : t.mem (qRightBase + r) = symAt r := by
        rw [hframe (qRightBase + r) (by omega) (by simp [Set.mem_Ico]; omega)]
        exact hs₂_q r hr
      obtain ⟨hsafe, hft⟩ := expandStep_spec symAt qRightBase bufBase d2 r hr t (by omega) hq_lt
        hsym_mem ht_buf hfit_buf
      exact ⟨hsafe, hft.mono le_rfl fun _ _ h =>
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans ht_fr, h.2.2.2.2⟩⟩)
    fun st t ⟨_, hlen, _, ht_fr, hbuf⟩ _ => ⟨ht_fr, hlen, hbuf⟩
  exact ⟨hiter.1, hiter.2.mono (sum_expand_cost_le d2) fun _ _ => id⟩

private theorem sumBuf_spec (db : List (List Bool)) (L : List ℕ) (hnd : L.Nodup)
    (P : List Bool → Prop) [DecidablePred P] (f : List Bool → ℕ)
    (bufBase rowBase boundR : ℕ) (hL_bound : ∀ b ∈ L, b < boundR) (hL_len : L.length ≤ boundR)
    {w : ℕ} (s₃ : Memory.State)
    (hfr_buf : bufBase + L.length ≤ s₃.frontier)
    (hfr_row : rowBase + boundR ≤ s₃.frontier)
    (hbuf : ∀ m (hm : m < L.length), s₃.mem (bufBase + m) = L[m])
    (hrow : ∀ b < boundR, s₃.mem (rowBase + b) = db.countP fun x => decide (P x ∧ f x = b))
    (hfit_env : Fits w (bufBase + boundR) ∧ Fits w (rowBase + boundR) ∧ Fits w db.length) :
    iterationSafe sumBufStep SumBufStepSafe w ⟨bufBase, rowBase⟩ L.length ⟨0, 0⟩ s₃ ∧
      Memory.FramedTriple w s₃ (iterate sumBufStep ⟨bufBase, rowBase⟩ L.length ⟨0, 0⟩)
        (2 * L.length) ∅ fun st t =>
          t = s₃ ∧ st.acc = db.countP fun x => decide (P x ∧ f x ∈ L) := by
  refine Memory.FramedTriple.iterate (w := w)
    (fun k st t => st.idx = k ∧ t = s₃ ∧
      st.acc = ((L.take k).map fun b => db.countP fun x => decide (P x ∧ f x = b)).sum)
    ⟨rfl, rfl, by simp⟩
    (fun k hk st t ⟨hidx, ht, hacc⟩ _ => ?_)
    fun st t ⟨_, ht, hacc⟩ _ =>
      ⟨ht, by rw [hacc, List.take_of_length_le le_rfl, sum_map_countP_eq db P f hnd]⟩
  subst t
  have hidx_lt : st.idx < L.length := hidx ▸ hk
  have hbeta_eq : s₃.mem (bufBase + st.idx) = L[st.idx] := hbuf st.idx hidx_lt
  have hbeta_lt : L[st.idx] < boundR := hL_bound L[st.idx] (List.getElem_mem hidx_lt)
  have hrow_eq : s₃.mem (rowBase + L[st.idx]) =
      db.countP fun x => decide (P x ∧ f x = L[st.idx]) := hrow L[st.idx] hbeta_lt
  have hsum_next : st.acc + s₃.mem (rowBase + s₃.mem (bufBase + st.idx)) =
      ((L.take (k + 1)).map fun b => db.countP fun x => decide (P x ∧ f x = b)).sum := by
    rw [hbeta_eq, hrow_eq, hacc, List.take_add_one, List.getElem?_eq_getElem hk,
      Option.toList_some, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    rw [show L[st.idx] = L[k] by simp [hidx]]
  have hsum_le : st.acc + s₃.mem (rowBase + s₃.mem (bufBase + st.idx)) ≤ db.length := by
    rw [hsum_next, sum_map_countP_eq db P f hnd.take]
    exact List.countP_le_length
  have hfr_b : bufBase + st.idx < s₃.frontier := by omega
  have hfr_r : rowBase + s₃.mem (bufBase + st.idx) < s₃.frontier := by rw [hbeta_eq]; omega
  refine ⟨⟨hfit_env.1.of_le (by dsimp only; omega),
    hfit_env.2.1.of_le (by dsimp only; rw [hbeta_eq]; omega),
    hfit_env.1.of_le (by dsimp only; omega),
    hfit_env.2.2.of_le hsum_le⟩, ?_⟩
  unfold sumBufStep
  framed_triple

private theorem matchesSplitPass_full_iff (u : List WildcardSym) (d1 d2 b : ℕ)
    (hb : b < 2 ^ d2) (x : List Bool) :
    let ternU := evalRadix 3 d1 (fun k => symCodeNat (u.getD k .star))
    MatchesSplitPass d1 d2 d1 (ternU * 2 ^ d2 + b) x ↔
      (∀ k < d1, symCodeNat (u.getD k .star) = 2 ∨
        (x.getD k false).toNat = symCodeNat (u.getD k .star)) ∧
      evalRadix 2 d2 (fun r => (x.getD (d1 + r) false).toNat) = b := by
  intro ternU
  have hdiv_tern : (ternU * 2 ^ d2 + b) / 2 ^ d2 = ternU := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos d2), Nat.div_eq_of_lt hb, zero_add]
  have hmod_bin : (ternU * 2 ^ d2 + b) % 2 ^ d2 = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have htern_dig : ∀ k < d1, (ternU / 3 ^ k) % 3 = symCodeNat (u.getD k .star) :=
    fun k hk => evalRadix_div_mod (by decide) (fun _ _ => symCodeNat_lt_three _) hk
  unfold MatchesSplitPass
  rw [hdiv_tern, hmod_bin,
    evalRadix_eq_iff_digits (by decide) (fun r _ => by cases x.getD (d1 + r) false <;> decide) hb]
  constructor
  · rintro ⟨_, hleft, hright⟩
    exact ⟨fun k hk => by simpa [htern_dig k hk] using hleft k hk, hright⟩
  · rintro ⟨hleft, hright⟩
    exact ⟨fun _ hk1 hk2 => absurd (lt_of_le_of_lt hk1 hk2) (lt_irrefl _),
      fun k hk => by simpa [htern_dig k hk] using hleft k hk, hright⟩

private theorem splitMatch_countP_eq_sharpPartialMatch (I : PartialMatchInstance) {d1 j : ℕ}
    (hd1_le : d1 ≤ pmEffectiveDim I) (hj : j < I.queries.length) :
    let d2 := pmEffectiveDim I - d1
    let symRight : ℕ → ℕ := fun r => symCodeNat (I.queries[j].getD (d1 + r) .star)
    (I.db.countP fun x => decide (
      (∀ k < d1, symCodeNat (I.queries[j].getD k .star) = 2 ∨
        (x.getD k false).toNat = symCodeNat (I.queries[j].getD k .star)) ∧
      evalRadix 2 d2 (fun r => (x.getD (d1 + r) false).toNat) ∈ matchPrefix symRight d2)) =
      (sharpPartialMatch I).getD j 0 := by
  intro d2 symRight
  have hj_len : j < (sharpPartialMatch I).length := by simp [sharpPartialMatch, hj]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_len]
  dsimp only [Option.getD]
  unfold sharpPartialMatch at hj_len ⊢
  rw [List.getElem_map]
  refine List.countP_congr fun x _ => ?_
  simp only [decide_eq_true_eq]
  rw [mem_matchPrefix_iff (fun _ _ => symCodeNat_lt_three _)]
  have hrc_lt : evalRadix 2 d2 (fun r => (x.getD (d1 + r) false).toNat) < 2 ^ d2 :=
    evalRadix_lt_pow fun r _ => by cases x.getD (d1 + r) false <;> decide
  have hrc_dig : ∀ r < d2,
      (evalRadix 2 d2 (fun r => (x.getD (d1 + r) false).toNat) / 2 ^ r) % 2 =
        (x.getD (d1 + r) false).toNat :=
    fun r hr => evalRadix_div_mod (by decide)
      (fun _ _ => by cases x.getD (d1 + _) false <;> decide) hr
  have hu_len : I.queries[j].length ≤ pmEffectiveDim I :=
    (le_listMax (f := List.length) (List.getElem_mem hj)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hcoord (k : ℕ) : (symCodeNat (I.queries[j].getD k .star) = 2 ∨
      (x.getD k false).toNat = symCodeNat (I.queries[j].getD k .star)) ↔
      (match I.queries[j].getD k .star with
        | .zero => x.getD k false = false
        | .one => x.getD k false = true
        | .star => True) := by
    cases I.queries[j].getD k .star <;> cases x.getD k false <;> decide
  unfold MatchesWildcard
  constructor
  · rintro ⟨hleft, _, hright⟩ k hk
    rcases lt_or_ge k d1 with hlt1 | hge1
    · exact (hcoord k).mp (hleft k hlt1)
    · have hr_lt : k - d1 < d2 := by dsimp [d2]; omega
      have hr_c := hright (k - d1) hr_lt
      rw [hrc_dig (k - d1) hr_lt] at hr_c
      change symCodeNat (I.queries[j].getD (d1 + (k - d1)) .star) = 2 ∨ _ at hr_c
      rw [Nat.add_sub_of_le hge1] at hr_c
      exact (hcoord k).mp hr_c
  · intro hm
    refine ⟨fun k hk => ?_, hrc_lt, fun r hr => ?_⟩
    · rcases lt_or_ge k I.queries[j].length with hk_u | hk_ge
      · exact (hcoord k).mpr (hm k hk_u)
      · left
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk_ge]
        rfl
    · rw [hrc_dig r hr]
      rcases lt_or_ge (d1 + r) I.queries[j].length with h_u | h_ge
      · exact (hcoord (d1 + r)).mpr (hm (d1 + r) h_u)
      · left
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h_ge]
        rfl

private theorem pmQueryStep_rowMem_eq (I : PartialMatchInstance)
    (d1 d2 baseG bufBase j : ℕ) (hj : j < I.queries.length) {t t₃ : Memory.State}
    (hbuf_eq : bufBase = baseG + 3 ^ d1 * 2 ^ d2)
    (ht_fr : bufBase + 2 ^ d2 ≤ t.frontier)
    (hG_mem : ∀ idx < 3 ^ d1 * 2 ^ d2,
      t.mem (baseG + idx) = I.db.countP fun x => decide (MatchesSplitPass d1 d2 d1 idx x))
    (hexp_frame : ∀ a < t.frontier, a ∉ Set.Ico bufBase (bufBase + 2 ^ d2) →
      t₃.mem a = Function.update t.mem bufBase 0 a) :
    let ternU := evalRadix 3 d1 (fun k => symCodeNat (I.queries[j].getD k .star))
    ∀ b < 2 ^ d2,
      t₃.mem (baseG + ternU * 2 ^ d2 + b) = I.db.countP fun x => decide (
        (∀ k < d1, symCodeNat (I.queries[j].getD k .star) = 2 ∨
          (x.getD k false).toNat = symCodeNat (I.queries[j].getD k .star)) ∧
        evalRadix 2 d2 (fun r => (x.getD (d1 + r) false).toNat) = b) := by
  intro ternU b hb
  have htern_lt : ternU < 3 ^ d1 := evalRadix_lt_pow fun k _ => symCodeNat_lt_three _
  have hidx_lt : ternU * 2 ^ d2 + b < 3 ^ d1 * 2 ^ d2 := by
    have : (ternU + 1) * 2 ^ d2 ≤ 3 ^ d1 * 2 ^ d2 := Nat.mul_le_mul_right _ htern_lt
    nlinarith
  have h1 := hexp_frame (baseG + ternU * 2 ^ d2 + b) (by omega) (by simp [Set.mem_Ico]; omega)
  have h2 : Function.update t.mem bufBase 0 (baseG + ternU * 2 ^ d2 + b) =
      t.mem (baseG + (ternU * 2 ^ d2 + b)) := by
    rw [Function.update_of_ne (by omega), Nat.add_assoc]
  rw [h1, h2, hG_mem _ hidx_lt]
  exact List.countP_congr fun x _ => by
    simp only [decide_eq_true_eq]
    exact matchesSplitPass_full_iff I.queries[j] d1 d2 b hb x

private theorem pmQueryStep_spec (I : PartialMatchInstance) (d1 dataBase baseG bufBase outBase j : ℕ)
    (hd1_le : d1 ≤ pmEffectiveDim I) (hj : j < I.queries.length) {w : ℕ} (t : Memory.State)
    (hbuf_eq : bufBase = baseG + 3 ^ d1 * 2 ^ (pmEffectiveDim I - d1))
    (hout_eq : outBase = bufBase + 2 ^ (pmEffectiveDim I - d1))
    (ht_fr : t.frontier = outBase + (I.queries.length + 1))
    (ht_out0 : t.mem outBase = I.queries.length)
    (ht_prev : ∀ r < j, t.mem (outBase + 1 + r) = (sharpPartialMatch I).getD r 0)
    (hq_lt_G : dataBase + (I.db.length + I.queries.length) * pmEffectiveDim I ≤ baseG)
    (hq_mem : ∀ k < pmEffectiveDim I,
      t.mem (dataBase + I.db.length * pmEffectiveDim I + j * pmEffectiveDim I + k) =
        symCodeNat (I.queries[j].getD k .star))
    (hG_mem : ∀ idx < 3 ^ d1 * 2 ^ (pmEffectiveDim I - d1),
      t.mem (baseG + idx) =
        I.db.countP fun x => decide (MatchesSplitPass d1 (pmEffectiveDim I - d1) d1 idx x))
    (hfit_env : Fits w 3 ∧ Fits w (outBase + (I.queries.length + 1)) ∧ Fits w I.db.length) :
    let d := pmEffectiveDim I
    let d2 := d - d1
    let qDataBase := dataBase + I.db.length * d
    PMQueryStepSafe w (⟨d, d1, d2, qDataBase, 2 ^ d2, baseG, bufBase, outBase⟩, j) t ∧
      Memory.FramedTriple w t (pmQueryStep (⟨d, d1, d2, qDataBase, 2 ^ d2, baseG, bufBase, outBase⟩, j))
        (4 * (d + 2 ^ d2 + 1))
        (Set.Ico bufBase (bufBase + 2 ^ d2) ∪
          Set.Ico (outBase + 1) (outBase + 1 + I.queries.length))
        fun cur' t' => cur' = j + 1 ∧ t'.frontier = t.frontier ∧
          t'.mem outBase = I.queries.length ∧
          ∀ r < j + 1, t'.mem (outBase + 1 + r) = (sharpPartialMatch I).getD r 0 := by
  intro d d2 qDataBase
  have hp3_pos : 1 ≤ 3 ^ d1 := Nat.one_le_pow d1 3 (by decide)
  have hp2_pos : 1 ≤ 2 ^ d2 := Nat.one_le_two_pow
  let qVecBase := qDataBase + j * d
  have hq_end : qVecBase + d ≤ baseG := by
    have hmul := Nat.add_mul I.db.length I.queries.length d
    have : (j + 1) * d ≤ I.queries.length * d := Nat.mul_le_mul_right _ hj
    dsimp [qVecBase, qDataBase, d] at *
    linarith
  obtain ⟨hr_safe, hr_ft⟩ := radixEncodeProg_spec (w := w) ⟨3, d1, qVecBase⟩ t
    (by dsimp; omega) (by dsimp only [qVecBase, qDataBase, d, d2] at *; omega)
    (fun k hk => by rw [hq_mem k (by omega)]; exact symCodeNat_lt_three _)
    (hfit_env.2.1.of_le (by dsimp only [qVecBase, qDataBase, d, d2] at *; omega))
    (hfit_env.2.1.of_le (by
      have := Nat.le_mul_of_pos_right (3 ^ d1) hp2_pos
      dsimp only [d, d2] at *
      omega))
  have hr_post := hr_ft.post
  rw [clientResult_width, clientState_width] at hr_post
  let ternU := evalRadix 3 d1 (fun k => symCodeNat (I.queries[j].getD k .star))
  have htern_eq : evalRadix 3 d1 (fun k => t.mem (qVecBase + k)) = ternU :=
    evalRadix_congr fun k hk => hq_mem k (by omega)
  have htern_lt : ternU < 3 ^ d1 := evalRadix_lt_pow fun k _ => symCodeNat_lt_three _
  let rowBase := baseG + ternU * 2 ^ d2
  have hrow_end : rowBase + 2 ^ d2 ≤ bufBase := by
    have : (ternU + 1) * 2 ^ d2 ≤ 3 ^ d1 * 2 ^ d2 := Nat.mul_le_mul_right _ htern_lt
    dsimp [rowBase, d, d2] at *
    nlinarith
  let t₂ : Memory.State := ⟨Function.update t.mem bufBase 0, t.frontier⟩
  let symRight : ℕ → ℕ := fun r => symCodeNat (I.queries[j].getD (d1 + r) .star)
  obtain ⟨hexp_safe, hexp_ft⟩ := pmExpand_spec symRight (qVecBase + d1) bufBase d2 t₂
    (by dsimp [t₂, d, d2] at *; omega) (by dsimp [d, d2] at *; omega)
    (Function.update_self _ _ _)
    (fun r hr => by
      dsimp [t₂]
      rw [Function.update_of_ne (by dsimp [d, d2] at *; omega),
        show qVecBase + d1 + r = qVecBase + (d1 + r) by omega]
      exact hq_mem (d1 + r) (by omega))
    ⟨hfit_env.1.of_le (by omega), hfit_env.2.1.of_le (by dsimp [d, d2] at *; omega)⟩
  have hexp_mod := (framedTriple_iff_realization.mp hexp_ft).2.2.1
  have hexp_post := hexp_ft.post
  rw [clientResult_width, clientState_width] at hexp_post
  let expProg := iterate expandStep ⟨qVecBase + d1, bufBase⟩ d2 ⟨0, 1, 1⟩
  let t₃ := (Memory.spec 0).clientState t₂ expProg
  have hrow_t₃ := pmQueryStep_rowMem_eq I d1 d2 baseG bufBase j hj hbuf_eq (by omega) hG_mem
    hexp_mod.2
  obtain ⟨hsum_safe, hsum_ft⟩ := sumBuf_spec I.db (matchPrefix symRight d2)
    (nodup_matchPrefix symRight d2) _ _ bufBase rowBase (2 ^ d2)
    (fun _ hb => lt_two_pow_of_mem_matchPrefix hb) (length_matchPrefix_le symRight d2) t₃
    (by have := length_matchPrefix_le symRight d2; dsimp only [d, d2] at *; omega)
    (by dsimp only [rowBase, d, d2] at *; omega)
    hexp_post.2.2 hrow_t₃
    ⟨hfit_env.2.1.of_le (by dsimp [d, d2] at *; omega),
      hfit_env.2.1.of_le (by dsimp only [rowBase, d, d2] at *; omega), hfit_env.2.2⟩
  have hsum_safe' := hexp_post.2.1.symm ▸ hsum_safe
  have hsum_ft' := hexp_post.2.1.symm ▸ hsum_ft
  refine ⟨by
    dsimp only [PMQueryStepSafe]
    rw [hr_post.1, hr_post.2]
    dsimp only at htern_eq ⊢
    rw [htern_eq]
    exact ⟨hfit_env.1, hfit_env.2.1.of_le (by dsimp only [qVecBase, qDataBase, d, d2] at *; omega),
      hr_safe, hfit_env.2.1.of_le (by dsimp only [rowBase, d, d2] at *; omega),
      hexp_safe, hsum_safe', hfit_env.2.1.of_le (by omega), hfit_env.2.1.of_le (by omega)⟩, ?_⟩
  have hr_ft' : Memory.FramedTriple w t (radixEncodeProg ⟨3, d1, qVecBase⟩) d1 ∅
      fun r t' => r = ternU ∧ t' = t := by simpa only [htern_eq] using hr_ft
  have hlen_le_pow : ((Memory.spec 0).clientResult t₂ expProg).len ≤ 2 ^ d2 :=
    hexp_post.2.1 ▸ length_matchPrefix_le symRight d2
  unfold pmQueryStep
  simp only [pure_bind]
  eapply Memory.FramedTriple.mono (by have : d1 + d2 = d := Nat.add_sub_of_le hd1_le; omega)
    (fun _ _ => id)
  eapply Memory.FramedTriple.read_bind (by dsimp [d, d2] at *; omega)
  eapply Memory.FramedTriple.call_eq hr_ft' (Set.empty_subset _)
  eapply Memory.FramedTriple.write_bind_of_mem (by dsimp [d, d2] at *; omega)
    (hfit_env.1.of_le (by omega)) (Or.inl ⟨le_rfl, by omega⟩)
  eapply Memory.FramedTriple.seq (hexp_ft.frame_mono Set.subset_union_left) subset_rfl
  exact Memory.FramedTriple.call (c₂ := 1 + 0)
    (hsum_ft'.mono (Nat.mul_le_mul_left 2 hlen_le_pow) fun _ _ => id) (Set.empty_subset _)
    fun sumSt t₄ hsum_post _ => hsum_post.1 ▸ Memory.FramedTriple.write_bind_of_mem (by omega)
      (hfit_env.2.2.of_le (hsum_post.2 ▸ List.countP_le_length)) (Or.inr ⟨by omega, by omega⟩)
      (Memory.FramedTriple.pure (c := 0) ⟨rfl, hexp_post.1, by
        rw [Function.update_of_ne (by omega),
          hexp_mod.2 outBase (by dsimp [t₂]; omega) (by simp [Set.mem_Ico]; omega)]
        exact (Function.update_of_ne (by omega) _ _).trans ht_out0, fun r hr => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · rw [Function.update_of_ne (by omega),
            hexp_mod.2 (outBase + 1 + r) (by dsimp [t₂]; omega) (by simp [Set.mem_Ico]; omega)]
          exact (Function.update_of_ne (by omega) _ _).trans (ht_prev r hlt)
        · rw [Function.update_self, hsum_post.2,
            splitMatch_countP_eq_sharpPartialMatch I hd1_le hj]⟩)

private theorem pmQuery_spec (I : PartialMatchInstance) (d1 dataBase baseG bufBase outBase : ℕ)
    (hd1_le : d1 ≤ pmEffectiveDim I) {w : ℕ} (s₈ : Memory.State)
    (hbuf_eq : bufBase = baseG + 3 ^ d1 * 2 ^ (pmEffectiveDim I - d1))
    (hout_eq : outBase = bufBase + 2 ^ (pmEffectiveDim I - d1))
    (hs₈_fr : s₈.frontier = outBase + (I.queries.length + 1))
    (hs₈_out0 : s₈.mem outBase = I.queries.length)
    (hq_lt_G : dataBase + (I.db.length + I.queries.length) * pmEffectiveDim I ≤ baseG)
    (hs₈_memQ : ∀ j (hj : j < I.queries.length), ∀ k < pmEffectiveDim I,
      s₈.mem (dataBase + I.db.length * pmEffectiveDim I + j * pmEffectiveDim I + k) =
        symCodeNat (I.queries[j].getD k .star))
    (hs₈_G : ∀ idx < 3 ^ d1 * 2 ^ (pmEffectiveDim I - d1),
      s₈.mem (baseG + idx) =
        I.db.countP fun x => decide (MatchesSplitPass d1 (pmEffectiveDim I - d1) d1 idx x))
    (hfit_env : Fits w 3 ∧ Fits w (outBase + (I.queries.length + 1)) ∧ Fits w I.db.length) :
    let d := pmEffectiveDim I
    let d2 := d - d1
    let qDataBase := dataBase + I.db.length * d
    iterationSafe pmQueryStep PMQueryStepSafe w
      ⟨d, d1, d2, qDataBase, 2 ^ d2, baseG, bufBase, outBase⟩ I.queries.length 0 s₈ ∧
      Memory.FramedTriple w s₈
        (iterate pmQueryStep ⟨d, d1, d2, qDataBase, 2 ^ d2, baseG, bufBase, outBase⟩
          I.queries.length 0)
        ((4 * (d + 2 ^ d2 + 1)) * I.queries.length)
        (Set.Ico bufBase (bufBase + 2 ^ d2) ∪
          Set.Ico (outBase + 1) (outBase + 1 + I.queries.length))
        fun _ t =>
          t.mem outBase = I.queries.length ∧
          ∀ j < I.queries.length, t.mem (outBase + 1 + j) = (sharpPartialMatch I).getD j 0 := by
  intro d d2 qDataBase
  refine Memory.FramedTriple.iterate (w := w) (c := 4 * (d + 2 ^ d2 + 1))
    (fun j cur t => cur = j ∧ t.frontier = s₈.frontier ∧ t.mem outBase = I.queries.length ∧
      ∀ r < j, t.mem (outBase + 1 + r) = (sharpPartialMatch I).getD r 0)
    ⟨rfl, rfl, hs₈_out0, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
    (fun j hj cur t ⟨hcur, ht_fr, ht_out0, ht_prev⟩ ⟨_, hframe⟩ => by
      subst cur
      have hmul_split : (I.db.length + I.queries.length) * d =
          I.db.length * d + I.queries.length * d := Nat.add_mul _ _ _
      have hq_mem : ∀ k < d,
          t.mem (qDataBase + j * d + k) = symCodeNat (I.queries[j].getD k .star) := fun k hk => by
        have : (j + 1) * d ≤ I.queries.length * d := Nat.mul_le_mul_right _ hj
        have hlt_G : qDataBase + j * d + k < baseG := by dsimp [qDataBase, d] at *; nlinarith
        rw [hframe (qDataBase + j * d + k) (by dsimp [d, d2] at *; omega)
          (by simp only [Set.mem_union, Set.mem_Ico]; dsimp [d, d2] at *; omega)]
        exact hs₈_memQ j hj k hk
      have hG_mem : ∀ idx < 3 ^ d1 * 2 ^ d2,
          t.mem (baseG + idx) = I.db.countP fun x => decide (MatchesSplitPass d1 d2 d1 idx x) :=
        fun idx hidx => by
          rw [hframe (baseG + idx) (by dsimp [d, d2] at *; omega)
            (by simp only [Set.mem_union, Set.mem_Ico]; dsimp [d, d2] at *; omega)]
          exact hs₈_G idx hidx
      obtain ⟨hs, hft⟩ := pmQueryStep_spec I d1 dataBase baseG bufBase outBase j hd1_le hj t
        hbuf_eq hout_eq (ht_fr.trans hs₈_fr) ht_out0 ht_prev hq_lt_G hq_mem hG_mem hfit_env
      exact ⟨hs, hft.mono le_rfl fun _ _ h => ⟨h.1, h.2.1.trans ht_fr, h.2.2⟩⟩)
    fun _ t ⟨_, _, ht_out0, ht_prev⟩ _ => ⟨ht_out0, ht_prev⟩

private theorem splitZetaCore_budget_le (n q d d1 : ℕ) (hd1 : d1 ≤ d) :
    let d2 := d - d1
    let tableSize := 3 ^ d1 * 2 ^ d2
    d1 + (d2 + (tableSize + (2 ^ d2 + ((q + 1) +
      ((d + 3) * n + ((1 + 3 * (tableSize / 3)) * d1 +
        (1 + (4 * (d + 2 ^ d2 + 1) * q + 0)))))))) ≤
      8 * (n * (d + 1) + (d1 + 1) * tableSize + q * (d + 2 ^ d2 + 1) + 1) := by
  intro d2 tableSize
  have hp3_pos : 1 ≤ 3 ^ d1 := Nat.one_le_pow d1 3 (by decide)
  have htbl_pos : 1 ≤ tableSize := Nat.mul_pos hp3_pos (Nat.two_pow_pos d2)
  have hp2_le_tbl : 2 ^ d2 ≤ tableSize := Nat.le_mul_of_pos_left _ hp3_pos
  have hd2_le_tbl : d2 ≤ tableSize := (Nat.lt_two_pow_self (n := d2)).le.trans hp2_le_tbl
  have hd1_mul : d1 ≤ d1 * tableSize := Nat.le_mul_of_pos_right _ htbl_pos
  have hsc_cost : (d + 3) * n ≤ 3 * (n * (d + 1)) := by
    have : 0 ≤ n * d := Nat.zero_le _
    linarith [show (d + 3) * n = n * d + 3 * n by ring,
      show n * (d + 1) = n * d + n by ring]
  have hyt_cost : (1 + 3 * (tableSize / 3)) * d1 ≤ 2 * (d1 * tableSize) := by
    have hdiv : 3 * (tableSize / 3) ≤ tableSize := Nat.mul_div_le _ _
    calc (1 + 3 * (tableSize / 3)) * d1 ≤ (2 * tableSize) * d1 :=
          Nat.mul_le_mul_right d1 (by omega)
      _ = 2 * (d1 * tableSize) := by ring
  have hq_cost : 4 * (d + 2 ^ d2 + 1) * q = 4 * (q * (d + 2 ^ d2 + 1)) := by ring
  have hbud_eq : 8 * (n * (d + 1) + (d1 + 1) * tableSize + q * (d + 2 ^ d2 + 1) + 1) =
      8 * (n * (d + 1)) + 8 * (d1 * tableSize) + 8 * tableSize +
        8 * (q * (d + 2 ^ d2 + 1)) + 8 := by ring
  rw [hq_cost, hbud_eq]
  omega

private theorem pmScatter_ternYates_spec (I : PartialMatchInstance) (d1 dataBase baseG : ℕ)
    {w : ℕ} (s₀ s₅ : Memory.State) (hd1 : d1 ≤ pmEffectiveDim I)
    (hs₅_mem : s₅.mem = clear s₀.mem baseG (3 ^ d1 * 2 ^ (pmEffectiveDim I - d1)))
    (hs₅_fr : baseG + 3 ^ d1 * 2 ^ (pmEffectiveDim I - d1) ≤ s₅.frontier)
    (hbaseG : baseG = dataBase + (I.db.length + I.queries.length) * pmEffectiveDim I)
    (hmem_db : ∀ i (hi : i < I.db.length), ∀ k < pmEffectiveDim I,
      s₀.mem (dataBase + i * pmEffectiveDim I + k) = (I.db[i].getD k false).toNat)
    (hfit_3 : Fits w 3)
    (hfit_G : Fits w (baseG + 3 ^ d1 * 2 ^ (pmEffectiveDim I - d1)))
    (hfit_n : Fits w (I.db.length + 2)) :
    let d := pmEffectiveDim I
    let d2 := d - d1
    let tableSize := 3 ^ d1 * 2 ^ d2
    let pSc := iterate pmScatterStep ⟨d, d1, d2, dataBase, 2 ^ d2, baseG⟩ I.db.length 0
    let s₆ := (Memory.spec 0).clientState s₅ pSc
    let pYt := iterate pmTernOuterStep ⟨baseG, tableSize / 3⟩ d1 (2 ^ d2)
    let s₇ := (Memory.spec 0).clientState s₆ pYt
    iterationSafe pmScatterStep PMScatterStepSafe w
        ⟨d, d1, d2, dataBase, 2 ^ d2, baseG⟩ I.db.length 0 s₅ ∧
      iterationSafe pmTernOuterStep PMTernOuterStepSafe w
        ⟨baseG, tableSize / 3⟩ d1 (2 ^ d2) s₆ ∧
      Memory.FramedTriple w s₅ pSc ((d + 3) * I.db.length)
        (Set.Ico baseG (baseG + tableSize))
        (fun _ t => t.frontier = s₅.frontier ∧
          ∀ idx < tableSize, t.mem (baseG + idx) =
            I.db.countP fun x => decide (MatchesSplitPass d1 d2 0 idx x)) ∧
      Memory.FramedTriple w s₆ pYt ((1 + 3 * (tableSize / 3)) * d1)
        (Set.Ico baseG (baseG + tableSize))
        (fun _ t => t.frontier = s₆.frontier ∧
          ∀ idx < tableSize, t.mem (baseG + idx) =
            I.db.countP fun x => decide (MatchesSplitPass d1 d2 d1 idx x)) ∧
      s₇.frontier = s₅.frontier ∧
      (∀ idx < tableSize, s₇.mem (baseG + idx) =
        I.db.countP fun x => decide (MatchesSplitPass d1 d2 d1 idx x)) ∧
      (∀ addr < baseG, s₇.mem addr = s₀.mem addr) := by
  intro d d2 tableSize pSc s₆ pYt s₇
  obtain ⟨hsc_safe, hsc⟩ := pmScatter_spec I.db d d1 d2 dataBase baseG
    (Nat.add_sub_of_le hd1) s₅ hs₅_fr
    (by rw [hbaseG, Nat.add_mul]; omega)
    (fun idx hidx => by rw [hs₅_mem]; exact clear_of_owns (by dsimp only [Block.Owns]; omega))
    (fun i hi k hk => by
      have hlt : dataBase + i * d + k < baseG := by
        have : (i + 1) * d ≤ I.db.length * d := Nat.mul_le_mul_right d hi
        rw [hbaseG, Nat.add_mul]
        nlinarith
      rw [hs₅_mem]
      exact (clear_of_not_owns (by dsimp only [Block.Owns]; omega)).trans (hmem_db i hi k hk))
    ⟨hfit_3, hfit_G, hfit_n⟩
  have hsc_mod := (framedTriple_iff_realization.mp hsc).2.2.1
  have hsc_post := hsc.post
  rw [clientState_width] at hsc_post
  obtain ⟨hyt_safe, hyt⟩ := pmTernYates_spec I.db d1 d2 baseG s₆
    (by rw [hsc_post.1]; exact hs₅_fr)
    hsc_post.2 ⟨hfit_3, hfit_G, hfit_n.of_le (by omega)⟩
  have hyt_mod := (framedTriple_iff_realization.mp hyt).2.2.1
  have hyt_post := hyt.post
  rw [clientState_width] at hyt_post
  refine ⟨hsc_safe, hyt_safe, hsc, hyt, hyt_post.1.trans hsc_post.1, hyt_post.2, fun addr haddr => ?_⟩
  have h1 := hyt_mod.2 addr (by rw [hsc_post.1]; omega) (by simp only [Set.mem_Ico]; omega)
  have h2 := hsc_mod.2 addr (by omega) (by simp only [Set.mem_Ico]; omega)
  rw [h1, h2, hs₅_mem]
  exact clear_of_not_owns (by dsimp only [Block.Owns]; omega)

private theorem splitZetaCoreProg_spec (I : PartialMatchInstance) (d1In dataBase : ℕ) {w : ℕ}
    (s₀ : Memory.State)
    (hfr0 : s₀.frontier = dataBase + (I.db.length + I.queries.length) * pmEffectiveDim I)
    (hdata_pos : 0 < dataBase)
    (hmem_db : ∀ i (hi : i < I.db.length), ∀ k < pmEffectiveDim I,
      s₀.mem (dataBase + i * pmEffectiveDim I + k) = (I.db[i].getD k false).toNat)
    (hmem_q : ∀ j (hj : j < I.queries.length), ∀ k < pmEffectiveDim I,
      s₀.mem (dataBase + I.db.length * pmEffectiveDim I + j * pmEffectiveDim I + k) =
        symCodeNat (I.queries[j].getD k .star))
    (hfit_env :
      let d := pmEffectiveDim I
      let d1 := min d1In d
      Fits w (8 * (3 ^ d1 * 2 ^ (d - d1) +
        (I.db.length + I.queries.length + 1) * (d + 2) + 32)) ∧ dataBase ≤ 8) :
    let d := pmEffectiveDim I
    let d1 := min d1In d
    let a : SplitCoreArgs := ⟨d, d1In, I.db.length, I.queries.length, dataBase⟩
    let budget := 8 * (I.db.length * (d + 1) + (d1 + 1) * 3 ^ d1 * 2 ^ (d - d1) +
      I.queries.length * (d + 2 ^ (d - d1) + 1) + 1)
    SplitCoreSafe w a s₀ ∧
      Memory.FramedTriple w s₀ (splitZetaCoreProg a) budget Set.univ fun r t =>
        outputList t.mem r = sharpPartialMatch I ∧
          Fits w (r + (sharpPartialMatch I).length) := by
  intro d d1 a budget
  let d2 := d - d1
  let tableSize := 3 ^ d1 * 2 ^ d2
  let W := 8 * (tableSize + (I.db.length + I.queries.length + 1) * (d + 2) + 32)
  have hfit_W : ∀ v, v ≤ W → Fits w v := fun _ hv => hfit_env.1.of_le hv
  have hdb_pos : dataBase ≤ 8 := hfit_env.2
  have htbl_pos : 1 ≤ tableSize := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos d2)
  have hp2_le_tbl : 2 ^ d2 ≤ tableSize := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have hp3_le_tbl : 3 ^ d1 ≤ tableSize := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos d2)
  obtain ⟨hp1_safe, hp1⟩ := powProg_spec (w := w) 3 d1 (by decide) s₀ (by omega)
    (hfit_W _ (by dsimp only [W]; nlinarith))
  obtain ⟨hp2_safe, hp2⟩ := powProg_spec (w := w) 2 d2 (by decide) s₀ (by omega)
    (hfit_W _ (by dsimp only [W]; nlinarith))
  have hp1_post := hp1.post
  have hp2_post := hp2.post
  rw [clientResult_width, clientState_width] at hp1_post hp2_post
  let baseG := s₀.frontier
  have hbaseG : baseG = dataBase + (I.db.length + I.queries.length) * d := hfr0
  let s₃ : Memory.State := ⟨clear s₀.mem baseG tableSize, baseG + tableSize⟩
  let bufBase := s₃.frontier
  let s₄ : Memory.State := ⟨s₃.mem, bufBase + 2 ^ d2⟩
  let outBase := s₄.frontier
  let s₅ : Memory.State := ⟨s₄.mem, outBase + (I.queries.length + 1)⟩
  have hfit_allocG : Fits w (baseG + tableSize) :=
    hfit_W _ (by dsimp only [W, d] at hbaseG ⊢; nlinarith)
  have hfit_allocBuf : Fits w (bufBase + 2 ^ d2) :=
    hfit_W _ (by dsimp only [bufBase, s₃, W, d] at hbaseG ⊢; nlinarith)
  have hfit_allocOut : Fits w (outBase + (I.queries.length + 1)) :=
    hfit_W _ (by dsimp only [outBase, s₄, bufBase, s₃, W, d] at hbaseG ⊢; nlinarith)
  obtain ⟨hsc_safe, hyt_safe, hsc, hyt, hs₇_fr, hs₇_G, hs₇_lo⟩ :=
    pmScatter_ternYates_spec I d1 dataBase baseG s₀ s₅ (min_le_right _ _) rfl
      (by dsimp only [s₅, outBase, s₄, bufBase, s₃]; omega) hbaseG hmem_db
      (hfit_W 3 (by dsimp only [W]; omega)) hfit_allocG
      (hfit_W (I.db.length + 2) (by dsimp only [W]; nlinarith))
  let s₆ := (Memory.spec 0).clientState s₅
    (iterate pmScatterStep ⟨d, d1, d2, dataBase, 2 ^ d2, baseG⟩ I.db.length 0)
  let s₇ := (Memory.spec 0).clientState s₆
    (iterate pmTernOuterStep ⟨baseG, tableSize / 3⟩ d1 (2 ^ d2))
  let s₈ : Memory.State := ⟨Function.update s₇.mem outBase I.queries.length, s₇.frontier⟩
  obtain ⟨hq_safe, hq_ft⟩ := pmQuery_spec I d1 dataBase baseG bufBase outBase (min_le_right _ _)
    s₈ rfl rfl hs₇_fr (Function.update_self _ _ _) hbaseG
    (fun j hj k hk => by
      let addr := dataBase + I.db.length * d + j * d + k
      have hlt_G : addr < baseG := by
        have : (j + 1) * d ≤ I.queries.length * d := Nat.mul_le_mul_right d hj
        rw [hbaseG, Nat.add_mul]
        dsimp only [addr]
        nlinarith
      have h0 : s₈.mem addr = s₇.mem addr :=
        Function.update_of_ne (by dsimp only [outBase, s₄, bufBase, s₃]; omega) _ _
      exact (h0.trans (hs₇_lo addr hlt_G)).trans (hmem_q j hj k hk))
    (fun idx hidx => (Function.update_of_ne
      (by dsimp only [outBase, s₄, bufBase, s₃, tableSize, d2, d] at *; omega) _ _).trans
      (hs₇_G idx hidx))
    ⟨hfit_W 3 (by dsimp only [W]; omega), hfit_allocOut,
      hfit_W I.db.length (by dsimp only [W]; nlinarith)⟩
  refine ⟨by
    dsimp only [SplitCoreSafe, a]
    rw [hp1_post.1, hp1_post.2, hp2_post.1, hp2_post.2]
    exact ⟨hfit_W 3 (by dsimp only [W]; omega), hp1_safe, hp2_safe,
      hfit_W tableSize (by dsimp only [W]; nlinarith),
      hfit_W (I.queries.length + 1) (by dsimp only [W]; nlinarith), hsc_safe, hyt_safe,
      hfit_W (dataBase + I.db.length * d) (by dsimp only [W]; nlinarith), hq_safe⟩, ?_⟩
  have hout_lt : outBase < s₇.frontier := by
    rw [hs₇_fr]
    dsimp only [s₅]; omega
  unfold splitZetaCoreProg
  simp only [pure_bind]
  eapply Memory.FramedTriple.mono
    (by
      simpa only [budget, tableSize, d2, mul_assoc] using
        splitZetaCore_budget_le I.db.length I.queries.length d d1 (min_le_right _ _))
    (fun _ _ => id)
  dsimp only [a]
  eapply Memory.FramedTriple.call_eq hp1 (Set.subset_univ _)
  eapply Memory.FramedTriple.call_eq hp2 (Set.subset_univ _)
  eapply Memory.FramedTriple.alloc_bind hfit_allocG
  eapply Memory.FramedTriple.allocDirty_bind hfit_allocBuf
  eapply Memory.FramedTriple.allocDirty_bind hfit_allocOut
  eapply Memory.FramedTriple.seq (hsc.frame_mono (Set.subset_univ _)) (Set.subset_univ _)
  eapply Memory.FramedTriple.seq (hyt.frame_mono (Set.subset_univ _)) (Set.subset_univ _)
  eapply Memory.FramedTriple.write_bind_of_mem hout_lt
    (hfit_W I.queries.length (by dsimp only [W]; nlinarith)) (Set.mem_univ _)
  exact Memory.FramedTriple.call (hq_ft.frame_mono (Set.subset_univ _)) (Set.subset_univ _)
    fun _ t ht _ => Memory.FramedTriple.pure (c := 0)
      ⟨outputList_eq_of_mem_getD (by simpa [sharpPartialMatch, outBase] using ht.1)
        (fun j hj => ht.2 j (by simpa [sharpPartialMatch] using hj)),
       hfit_allocOut.of_le (by simp only [sharpPartialMatch, List.length_map, outBase, s₄]; omega)⟩

/-! #### 6. Top-level Flat & Autonomous Split-Zeta Wrappers -/

private structure FlatHeader where
  d : ℕ
  d1 : ℕ
  n : ℕ
  q : ℕ

private word_enc_structure encFlatHeader : FlatHeader where
  d : wordWords, d1 : wordWords, n : wordWords, q : wordWords

private instance : WordEncoding FlatHeader := ⟨4, encFlatHeader⟩

private def splitZetaFlatProg (hdr : FlatHeader) : Memory.Prog ℕ :=
  splitZetaCoreProg ⟨hdr.d, hdr.d1, hdr.n, hdr.q, 5⟩

private abbrev SplitZetaFlatSafe (w : ℕ) (hdr : FlatHeader) (s : Memory.State) : Prop :=
  Fits w 5 ∧ SplitCoreSafe w ⟨hdr.d, hdr.d1, hdr.n, hdr.q, 5⟩ s

private theorem splitZetaFlatProg_realizes :
    Realizes .exact splitZetaFlatProg encFlatHeader wordWords
      SplitZetaFlatSafe (fun _ _ => 0) := by
  unfold splitZetaFlatProg
  realize [splitZetaCoreProg_realizes]
  · exact h.1
  · exact h.2

private def splitZetaAutoProg (hdr : OVHeader) : Memory.Prog ℕ := do
  let d1 ← optSplitProg (hdr.d, hdr.nB)
  splitZetaCoreProg ⟨hdr.d, d1, hdr.nA, hdr.nB, 4⟩

private abbrev SplitZetaAutoSafe (w : ℕ) (hdr : OVHeader) (s : Memory.State) : Prop :=
  let d1 := (Memory.spec 0).clientResult s (optSplitProg (hdr.d, hdr.nB))
  let s₁ := (Memory.spec 0).clientState s (optSplitProg (hdr.d, hdr.nB))
  Fits w 4 ∧ OptSplitProgSafe w (hdr.d, hdr.nB) s ∧
    SplitCoreSafe w ⟨hdr.d, d1, hdr.nA, hdr.nB, 4⟩ s₁

private theorem splitZetaAutoProg_realizes :
    Realizes .exact splitZetaAutoProg encOVHeader wordWords
      SplitZetaAutoSafe (fun _ _ => 0) := by
  unfold splitZetaAutoProg
  realize [optSplitProg_realizes, splitZetaCoreProg_realizes]
  · exact h.2.1
  · exact h.1
  · exact h.2.2

end SplitZetaImpl

/-- **Native width-blind deterministic `Basis.standard` Word-RAM `#PartialMatch` solver**
at caller-chosen split `d₁ = min I.splitDim (pmEffectiveDim I)`, running in
`C * (|db| * (d + 1) + (d₁ + 1) * 3 ^ d₁ * 2 ^ (d - d₁) + |queries| * (d + 2 ^ (d - d₁) + 1) + 1)`
instructions (`¬prog.ReadsWidth`, `prog.IsRandFree`). -/
theorem exists_sharpPartialMatch_splitZeta_program :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesListInTime (fun _ I => I.encodeFlat)
        (fun I _ =>
          let d := pmEffectiveDim I
          let d1 := min I.splitDim d
          C * (I.db.length * (d + 1) + (d1 + 1) * 3 ^ d1 * 2 ^ (d - d1) +
            I.queries.length * (d + 2 ^ (d - d1) + 1) + 1))
        PartialMatchInstance.FitsWidth
        sharpPartialMatch := by
  obtain ⟨r, C₀, prog, hnw, hrf, hcomp⟩ := exists_standard_list_program_of_realizes_zero
    splitZetaFlatProg_realizes
    (fun I : PartialMatchInstance =>
      (⟨pmEffectiveDim I, min I.splitDim (pmEffectiveDim I), I.db.length, I.queries.length⟩ :
        FlatHeader))
    PartialMatchInstance.encodeFlat PartialMatchInstance.FitsWidth
    (fun I =>
      let d := pmEffectiveDim I
      let d1 := min I.splitDim d
      8 * (I.db.length * (d + 1) + (d1 + 1) * 3 ^ d1 * 2 ^ (d - d1) +
        I.queries.length * (d + 2 ^ (d - d1) + 1) + 1))
    sharpPartialMatch
    (fun I j => by
      rcases j with ⟨_ | _ | _ | _ | j, hj⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · omega)
    (fun I => by simp [PartialMatchInstance.encodeFlat])
    (fun I {w} hfit => hfit.of_le (by
      have := Nat.mul_pos (Nat.pow_pos (n := min I.splitDim (pmEffectiveDim I)) (by decide : 0 < 3))
        (Nat.two_pow_pos (pmEffectiveDim I - min I.splitDim (pmEffectiveDim I)))
      simp only [PartialMatchInstance.encodeFlat, List.length_append, List.length_cons,
        List.length_nil, length_flatMap_range]
      dsimp only [PartialMatchInstance.wordBound]; nlinarith))
    (fun _ => by dsimp only; omega)
    (fun I {w} {_} hfit hS => by
      subst hS
      let d := pmEffectiveDim I
      let d1 := min I.splitDim d
      have hd1_idem : min d1 d = d1 := min_eq_left (min_le_right _ _)
      have hlen_enc : I.encodeFlat.length = 4 + (I.db.length + I.queries.length) * d := by
        simp only [PartialMatchInstance.encodeFlat, List.length_append, List.length_cons,
          List.length_nil, length_flatMap_range]
        ring
      obtain ⟨hmem_db, hmem_q⟩ := init_mem_flatBlock [d, d1, I.db.length, I.queries.length]
        I.db I.queries d (fun x r => (x.getD r false).toNat)
        (fun u r => match u.getD r .star with | .zero => 0 | .one => 1 | .star => 2)
      have hspec := splitZetaCoreProg_spec I d1 5
        (Cslib.DataStructure.Memory.State.init I.encodeFlat)
        (by dsimp only [d] at hlen_enc; simp only [Cslib.DataStructure.Memory.State.init, hlen_enc]; omega)
        (by decide) hmem_db
        (fun j hj k hk => (hmem_q j hj k hk).trans (by cases I.queries[j].getD k .star <;> rfl))
        (by dsimp only; rw [hd1_idem]; exact ⟨hfit, by decide⟩)
      dsimp only at hspec
      rw [hd1_idem] at hspec
      exact ⟨⟨hfit.of_le (by dsimp only [PartialMatchInstance.wordBound]; omega), hspec.1⟩,
        hspec.2⟩)
  refine ⟨r, 8 * C₀, prog, hnw, hrf, hcomp.mono (fun I _ => ?_) (fun _ _ h => h)⟩
  dsimp only
  ring_nf
  exact le_rfl

/-- **Autonomous native width-blind deterministic `Basis.standard` Word-RAM `#PartialMatch`
solver:** computes `d₁ = I.optimalSplitDim = min d ⌊log_3 (max 1 |queries|)⌋` on-chip from
`I.encodeAutoFlat` without caller-supplied split advice, running in
`C * (|db| * (d + 1) + (d₁ + 1) * 3 ^ d₁ * 2 ^ (d - d₁) + |queries| * (d + 2 ^ (d - d₁) + 1) + 1)`
instructions. -/
theorem exists_sharpPartialMatch_subquad_program :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesListInTime (fun _ I => I.encodeAutoFlat)
        (fun I _ =>
          let d := pmEffectiveDim I
          let d1 := I.optimalSplitDim
          C * (I.db.length * (d + 1) + (d1 + 1) * 3 ^ d1 * 2 ^ (d - d1) +
            I.queries.length * (d + 2 ^ (d - d1) + 1) + 1))
        PartialMatchInstance.AutoFitsWidth
        sharpPartialMatch := by
  obtain ⟨r, C₀, prog, hnw, hrf, hcomp⟩ := exists_standard_list_program_of_realizes_zero
    splitZetaAutoProg_realizes
    (fun I : PartialMatchInstance =>
      (⟨pmEffectiveDim I, I.db.length, I.queries.length⟩ : OVHeader))
    PartialMatchInstance.encodeAutoFlat PartialMatchInstance.AutoFitsWidth
    (fun I =>
      let d := pmEffectiveDim I
      let d1 := I.optimalSplitDim
      10 * (I.db.length * (d + 1) + (d1 + 1) * 3 ^ d1 * 2 ^ (d - d1) +
        I.queries.length * (d + 2 ^ (d - d1) + 1) + 1))
    sharpPartialMatch
    (fun I j => by
      rcases j with ⟨_ | _ | _ | j, hj⟩
      · rfl
      · rfl
      · rfl
      · omega)
    (fun I => by simp [PartialMatchInstance.encodeAutoFlat])
    (fun I {w} hfit => hfit.of_le (by
      have := Nat.mul_pos (Nat.pow_pos (n := I.optimalSplitDim) (by decide : 0 < 3))
        (Nat.two_pow_pos (pmEffectiveDim I - I.optimalSplitDim))
      simp only [PartialMatchInstance.encodeAutoFlat, List.length_append, List.length_cons,
        List.length_nil, length_flatMap_range]
      dsimp only [PartialMatchInstance.autoWordBound]; nlinarith))
    (fun _ => by dsimp only; omega)
    (fun I {w} {_} hfit hS => by
      subst hS
      let d := pmEffectiveDim I
      let d1 := I.optimalSplitDim
      let s₀ := Cslib.DataStructure.Memory.State.init I.encodeAutoFlat
      have hd1_idem : min d1 d = d1 := min_eq_left (min_le_left _ _)
      have hlen_enc : I.encodeAutoFlat.length = 3 + (I.db.length + I.queries.length) * d := by
        simp only [PartialMatchInstance.encodeAutoFlat, List.length_append, List.length_cons,
          List.length_nil, length_flatMap_range]
        ring
      have hfr0 : s₀.frontier = 4 + (I.db.length + I.queries.length) * d := by
        simp only [s₀, Cslib.DataStructure.Memory.State.init, hlen_enc]
        omega
      have htbl_pos_d1 : 1 ≤ 3 ^ d1 * 2 ^ (d - d1) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _)
      obtain ⟨hopt_safe, hopt_ft⟩ := optSplitProg_spec (w := w) d I.queries.length s₀ (by omega)
        (hfit.of_le (by dsimp only [PartialMatchInstance.autoWordBound]; omega))
        (hfit.of_le (by dsimp only [PartialMatchInstance.autoWordBound, d, d1] at *; nlinarith))
      have hopt_post := hopt_ft.post
      rw [Cslib.WordRAM.Realization.clientResult_width,
        Cslib.WordRAM.Realization.clientState_width] at hopt_post
      obtain ⟨hmem_db, hmem_q⟩ := init_mem_flatBlock [d, I.db.length, I.queries.length]
        I.db I.queries d (fun x r => (x.getD r false).toNat)
        (fun u r => match u.getD r .star with | .zero => 0 | .one => 1 | .star => 2)
      have hspec := splitZetaCoreProg_spec I d1 4 s₀ hfr0 (by decide) hmem_db
        (fun j hj k hk => (hmem_q j hj k hk).trans (by cases I.queries[j].getD k .star <;> rfl))
        (by dsimp only; rw [hd1_idem]; exact ⟨hfit, by decide⟩)
      dsimp only at hspec
      rw [hd1_idem] at hspec
      have hauto_safe : SplitZetaAutoSafe w ⟨d, I.db.length, I.queries.length⟩ s₀ := by
        dsimp only [SplitZetaAutoSafe]
        rw [hopt_post.1, hopt_post.2]
        exact ⟨hfit.of_le (by dsimp only [PartialMatchInstance.autoWordBound]; omega),
          hopt_safe, hspec.1⟩
      refine ⟨hauto_safe, ?_⟩
      unfold splitZetaAutoProg
      eapply Cslib.DataStructure.Memory.FramedTriple.mono (hQ := fun _ _ => id)
      · exact Cslib.DataStructure.Memory.FramedTriple.call_eq hopt_ft (Set.subset_univ _) hspec.2
      · dsimp only
        have hd2_le : d - d1 ≤ 3 ^ d1 * 2 ^ (d - d1) :=
          (Nat.lt_two_pow_self (n := d - d1)).le.trans
            (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
        have hd1_le : d1 ≤ d1 * (3 ^ d1 * 2 ^ (d - d1)) :=
          Nat.le_mul_of_pos_right _ htbl_pos_d1
        have hd_split : d = d1 + (d - d1) := (Nat.add_sub_of_le (min_le_left _ _)).symm
        nlinarith)
  refine ⟨r, 10 * C₀, prog, hnw, hrf, hcomp.mono (fun I _ => ?_) (fun _ _ h => h)⟩
  dsimp only
  ring_nf
  exact le_rfl

/-- **Quantitative subquadratic `#OV` bound (`c < 2`):** whenever
`(OV.dim p : ℝ) ≤ c * Real.logb 2 ((p.fst.length + p.snd.length + 2 : ℕ) : ℝ)`, the Yates `#OV`
work factor is at most `3 * (OV.dim p + 1) * ⌈N ^ max 1 c⌉₊` where `N = |A| + |B| + 2` (and
`max 1 c < 2` whenever `c < 2`). -/
theorem sharpOV_zeta_time_le_rpow (p : List (List Bool) × List (List Bool)) {c : ℝ}
    (hd : (OV.dim p : ℝ) ≤ c * Real.logb 2 ((p.fst.length + p.snd.length + 2 : ℕ) : ℝ)) :
    let d := OV.dim p
    let N := p.fst.length + p.snd.length + 2
    p.fst.length * (d + 1) + (d + 1) * 2 ^ d + p.snd.length * (d + 1) + 1 ≤
      3 * (d + 1) * ⌈(N : ℝ) ^ max (1 : ℝ) c⌉₊ := by
  let d := OV.dim p
  let N := p.fst.length + p.snd.length + 2
  let α : ℝ := max (1 : ℝ) c
  let M : ℕ := ⌈(N : ℝ) ^ α⌉₊
  have hN_ge2 : 2 ≤ N := by omega
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := by cast_linarith
  have hN_le_M : p.fst.length + p.snd.length + 2 ≤ M :=
    nat_le_ceil_rpow_of_one_le (by omega) (le_max_left _ _)
  have h2d_le_M : 2 ^ d ≤ M := by
    have hreal : ((2 ^ d : ℕ) : ℝ) ≤ (N : ℝ) ^ α :=
      (two_pow_le_rpow_of_le_logb hN_ge2 hd).trans
        (Real.rpow_le_rpow_of_exponent_le hN_one (le_max_right _ _))
    exact Nat.cast_le.mp (hreal.trans (Nat.le_ceil _))
  have hmul : (d + 1) * 2 ^ d ≤ (d + 1) * M := Nat.mul_le_mul_left _ h2d_le_M
  change p.fst.length * (d + 1) + (d + 1) * 2 ^ d + p.snd.length * (d + 1) + 1 ≤ 3 * (d + 1) * M
  nlinarith

end Cslib.Algorithms.WordRAM.OrthogonalVectors
