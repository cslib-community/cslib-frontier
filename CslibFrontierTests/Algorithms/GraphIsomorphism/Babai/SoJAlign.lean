/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.GraphIsomorphism.Babai.SoJ.AlignPartPolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Client tests for Split-or-Johnson colored-partition alignment

External `module` usability client (without `import all`) exercising `AlignPartPolyTime` and
`Babai.swapPerm` across:

* Concrete succeeding `isoPart` alignment on `Fin 5` (two equal-color size-2 blocks and one
  singleton block) returning a nonidentity permutation via `PartAlignKey` sorting and
  `permFromLists`, certified by `isoPart_some`, plus a small failing `isoPart` layout on `Fin 4`
  whose unmatched `(color, blockSize)` profile returns `none` and excludes every isomorphism via
  `isoPart_none`.
* Concrete `partStabGens` validity and guarded out-of-range `swapPerm 1 0 1` safety checks.
* External-module `ComputableInPolyTime` composition via `polytime`.

## References

* Exercises the native `Turing.MultiTapeTM` Split-or-Johnson colored-partition alignment layer
  adapted from Troy Lee ([Lee2026GraphIso], `https://github.com/troyjlee/graph-iso-lean`,
  Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`) for Babai's quasipolynomial
  Graph Isomorphism algorithm ([Babai2017GraphIsomorphism], Section 7; tracking issue
  `https://github.com/cslib-community/cslib-frontier/issues/23324`).
-/

namespace CslibFrontierTests.Algorithms.GraphIsomorphism.Babai.SoJAlign

open Finset Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Combinatorics.CoherentConfig
open Cslib.Algorithms.GraphIsomorphism.Babai
open Cslib.Algorithms.GraphIsomorphism.Babai.SoJ

/-! ### 1. Concrete succeeding and failing `isoPart` layouts -/

/-- Succeeding `isoPart` witness on `Fin 5` returns a valid nonidentity permutation carrying
`p` onto `q` via `isoPart_some`. -/
example :
    let p : SoJPartData :=
      { deg := 5, colors := [0, 0, 0, 0, 1], blocks := [[0, 1], [0, 1], [2, 3], [2, 3], [4]] }
    let q : SoJPartData :=
      { deg := 5, colors := [1, 0, 0, 0, 0], blocks := [[0], [1, 2], [1, 2], [3, 4], [3, 4]] }
    let g : FinPerm := ⟨5, [1, 2, 3, 4, 0]⟩
    isoPart 5 p q = some g ∧
      g ≠ FinPerm.id 5 ∧
      ∃ (hdeg : g.deg = 5) (hg : g.Valid),
        g.toPermAt hdeg hg • p.toColoredPartitionAt 5 = q.toColoredPartitionAt 5 := by
  intro p q g
  have hp : IsColoredPartition univ 2 (p.toColoredPartitionAt 5) :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hq : IsColoredPartition univ 2 (q.toColoredPartitionAt 5) :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hr1 : ((partReps 5 p).map fun r =>
      PartAlignKey.mk (p.colors.getD r 0) (partBlkList 5 p r).length r) =
      [⟨0, 2, 0⟩, ⟨0, 2, 2⟩, ⟨1, 1, 4⟩] := rfl
  have hr2 : ((partReps 5 q).map fun r =>
      PartAlignKey.mk (q.colors.getD r 0) (partBlkList 5 q r).length r) =
      [⟨1, 1, 0⟩, ⟨0, 2, 1⟩, ⟨0, 2, 3⟩] := rfl
  have hiso : isoPart 5 p q = some g := by
    dsimp only [isoPart]
    rw [hr1, hr2]
    simp only [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_nil,
      List.orderedInsert_cons, PartAlignKey.le, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceLeDiff,
      and_false, and_true, or_false, or_true, ↓reduceIte, List.map_cons, List.map_nil,
      PartAlignKey.profile, decide_eq_true_eq, Option.some.injEq]
    rfl
  exact ⟨hiso, fun h => absurd (congrArg FinPerm.img h) (by decide), isoPart_some hp hq hiso⟩

/-- Failing `isoPart` witness on `Fin 4` returns `none` on an unmatched `(color, blockSize)`
profile and certifies via `isoPart_none` that no isomorphism exists. -/
example :
    let p : SoJPartData :=
      { deg := 4, colors := [0, 0, 1, 1], blocks := [[0, 1], [0, 1], [2, 3], [2, 3]] }
    let q : SoJPartData :=
      { deg := 4, colors := [0, 0, 1, 2], blocks := [[0, 1], [0, 1], [2], [3]] }
    isoPart 4 p q = none ∧
      ∀ σ : Equiv.Perm (Fin 4), σ • p.toColoredPartitionAt 4 ≠ q.toColoredPartitionAt 4 := by
  intro p q
  have hp : IsColoredPartition univ 2 (p.toColoredPartitionAt 4) :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hq : IsColoredPartition univ 2 (q.toColoredPartitionAt 4) :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hr1 : ((partReps 4 p).map fun r =>
      PartAlignKey.mk (p.colors.getD r 0) (partBlkList 4 p r).length r) =
      [⟨0, 2, 0⟩, ⟨1, 2, 2⟩] := rfl
  have hr2 : ((partReps 4 q).map fun r =>
      PartAlignKey.mk (q.colors.getD r 0) (partBlkList 4 q r).length r) =
      [⟨0, 2, 0⟩, ⟨1, 1, 2⟩, ⟨2, 1, 3⟩] := rfl
  have hnone : isoPart 4 p q = none := by
    dsimp only [isoPart]
    rw [hr1, hr2]
    simp [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_cons,
      List.orderedInsert_nil, PartAlignKey.le]
  exact ⟨hnone, isoPart_none hp hq hnone⟩

/-! ### 2. Guarded `swapPerm`, `partStabGens`, and external `polytime` checks -/

/-- Guarded out-of-range `swapPerm` safety and `partStabGens` executable validity check. -/
example :
    let p : SoJPartData :=
      { deg := 5, colors := [0, 0, 0, 0, 1], blocks := [[0, 1], [0, 1], [2, 3], [2, 3], [4]] }
    swapPerm 1 0 1 = FinPerm.id 1 ∧
      (swapPerm 1 0 1).isValid = true ∧
      (partStabGens 5 p).isValid = true :=
  ⟨rfl, rfl, rfl⟩

/-- External-module `ComputableInPolyTime` composition via `polytime` without `import all`. -/
example {γ : Type} {encIn : γ ↪ List Bool}
    {m a b : γ → ℕ} {p q : γ → SoJPartData}
    (hm : ComputableInPolyTime m encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary)
    (hp : ComputableInPolyTime p encIn encSoJPartData)
    (hq : ComputableInPolyTime q encIn encSoJPartData) :
    ComputableInPolyTime (fun x => isoPart (m x) (p x) (q x)) encIn encOptionFinPerm ∧
      ComputableInPolyTime (fun x => partStabGens (m x) (p x)) encIn encPermGroupGen ∧
      ComputableInPolyTime (fun x => (swapPerm (m x) (a x) (b x)).img)
        encIn (encList encUnary) :=
  ⟨by polytime, by polytime, by polytime⟩

end CslibFrontierTests.Algorithms.GraphIsomorphism.Babai.SoJAlign
