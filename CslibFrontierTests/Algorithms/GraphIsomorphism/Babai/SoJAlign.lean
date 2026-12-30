/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.GraphIsomorphism.Babai.SoJ.AlignJohnMatchPolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Client tests for Split-or-Johnson partition and Johnson matching alignment

External `module` usability client (without `import all`) exercising `AlignPartPolyTime`,
`AlignJohnMatchPolyTime`, `Babai.swapPerm`, and `BabaiHint.listSetEq` across:

* Concrete nonidentity admitted `CJohnMatchHyp` alignment on `Fin 10` with three nonempty cells of
  sizes `1, 2, 1`, a 3-vertex carrier whose induced images exercise order-insensitive
  `BabaiHint.listSetEq`, a cell-index transposition taken from `(swapPerm 3 0 2).img`, and a
  3-vertex colored remainder with both swapped and fixed points, invoking `cjohnMatchPerm_valid`
  and `cjohnMatchPerm_smul`.
* Concrete succeeding `isoPart` alignment on `Fin 5` (two equal-color size-2 blocks and one
  singleton block) returning a nonidentity permutation certified by `isoPart_some`, plus a small
  failing `isoPart` layout on `Fin 4` whose unmatched `(color, blockSize)` profile returns `none`
  and excludes every isomorphism via `isoPart_none`.
* Concrete `partStabGens` validity and guarded out-of-range `swapPerm 1 0 1` safety checks.
* External-module `ComputableInPolyTime` composition via `polytime`.

## References

* Exercises the native `Turing.MultiTapeTM` Split-or-Johnson alignment stack adapted from Troy Lee
  ([Lee2026GraphIso], `https://github.com/troyjlee/graph-iso-lean`, Apache-2.0, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`) for Babai's quasipolynomial Graph Isomorphism
  algorithm ([Babai2017GraphIsomorphism], Section 7; tracking issue
  `https://github.com/cslib-community/cslib-frontier/issues/23324`).
-/

namespace CslibFrontierTests.Algorithms.GraphIsomorphism.Babai.SoJAlign

open Finset Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Combinatorics.CoherentConfig
open Cslib.Algorithms.GraphIsomorphism.Babai
open Cslib.Algorithms.GraphIsomorphism.Babai.SoJ
open scoped Pointwise

/-! ### 1. Concrete nonidentity admitted `CJohnMatchHyp` alignment on `Fin 10` -/

/-- Concrete evaluation and `cjohnMatchPerm_smul` certification on an admitted nonidentity `Fin 10`
`CJohnMatchHyp` witness with three nonempty cells of sizes `1, 2, 1`, reversed target `cellIdx`
order exercising `BabaiHint.listSetEq`, cell map `(swapPerm 3 0 2).img`, swapped rest points
`7, 8`, and fixed rest point `9`. -/
example :
    let e₁ : ColoredJohnsonData :=
      { emb :=
          { deg := 10
            carrier := [4, 5, 6]
            cells := [[0], [1, 2], [3]]
            cellIdx := [[], [], [], [], [0, 1], [0, 2], [1, 2], [], [], []]
            subsetSize := 2 }
        restColors := [0, 0, 0, 0, 0, 0, 0, 10, 20, 30] }
    let e₂ : ColoredJohnsonData :=
      { emb :=
          { deg := 10
            carrier := [5, 6, 4]
            cells := [[0], [1, 2], [3]]
            cellIdx := [[], [], [], [], [0, 2], [2, 1], [1, 0], [], [], []]
            subsetSize := 2 }
        restColors := [0, 0, 0, 0, 0, 0, 0, 20, 10, 30] }
    let cmap := (swapPerm 3 0 2).img
    let g := cjohnMatchPerm 10 e₁ e₂ cmap [7, 8] [8, 7]
    cmap = [2, 1, 0] ∧
      cjohnRest 10 e₁ = [7, 8, 9] ∧
      cjohnCarrierImg e₁ e₂ cmap 4 = 5 ∧
      cjohnCarrierImg e₁ e₂ cmap 5 = 4 ∧
      cjohnCarrierImg e₁ e₂ cmap 6 = 6 ∧
      g = ⟨10, [3, 1, 2, 0, 5, 4, 6, 8, 7, 9]⟩ ∧
      g ≠ FinPerm.id 10 ∧
      ∃ hg : g.Valid,
        g.toPermAt (cjohnMatchPerm_deg _ _ _ _ _ _) hg • e₁.toColoredCellJohnsonAt 10 =
          e₂.toColoredCellJohnsonAt 10 := by
  intro e₁ e₂ cmap g
  have hdisj : ∀ i : Fin 3, ∀ j : Fin 3, i.val ≠ j.val →
      ∀ a ∈ ([[0], [1, 2], [3]] : List (List ℕ)).getD i.val [],
        a ∉ ([[0], [1, 2], [3]] : List (List ℕ)).getD j.val [] := by
    decide
  have hsurj₁ : ∀ T ∈ (Finset.range 3).powersetCard 2,
      ∃ v ∈ e₁.emb.carrier, (e₁.emb.cellIdx.getD v []).toFinset = T := by
    decide
  have hsurj₂ : ∀ T ∈ (Finset.range 3).powersetCard 2,
      ∃ v ∈ e₂.emb.carrier, (e₂.emb.cellIdx.getD v []).toFinset = T := by
    decide
  have hr₁ : cjohnRest 10 e₁ = [7, 8, 9] := rfl
  have hr₂ : cjohnRest 10 e₂ = [7, 8, 9] := rfl
  have hv₁ : JohnsonDataValid 10 e₁.emb :=
    ⟨by decide, by decide, by decide, fun i hi j hj hne a ha => hdisj ⟨i, hi⟩ ⟨j, hj⟩ hne a ha,
      by decide, by decide, by decide, by decide, by decide,
      fun S hs hc => hsurj₁ S (Finset.mem_powersetCard.mpr ⟨hs, hc⟩)⟩
  have hv₂ : JohnsonDataValid 10 e₂.emb :=
    ⟨by decide, by decide, by decide, fun i hi j hj hne a ha => hdisj ⟨i, hi⟩ ⟨j, hj⟩ hne a ha,
      by decide, by decide, by decide, by decide, by decide,
      fun S hs hc => hsurj₂ S (Finset.mem_powersetCard.mpr ⟨hs, hc⟩)⟩
  have hMatch : CJohnMatchHyp 10 e₁ e₂ cmap [7, 8] [8, 7] :=
    ⟨hv₁, hv₂, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide, rfl,
      fun u hu => ⟨(by decide : ∀ x ∈ ([7, 8] : List ℕ), x < 10) u hu,
        hr₁ ▸ (by decide : ∀ x ∈ ([7, 8] : List ℕ), x ∈ ([7, 8, 9] : List ℕ)) u hu⟩,
      fun u hu => ⟨(by decide : ∀ x ∈ ([8, 7] : List ℕ), x < 10) u hu,
        hr₂ ▸ (by decide : ∀ x ∈ ([8, 7] : List ℕ), x ∈ ([7, 8, 9] : List ℕ)) u hu⟩,
      fun u hu => by
        rw [hr₁, hr₂]
        exact (by decide : ∀ x : Fin 10, x.val ∈ ([7, 8, 9] : List ℕ) → x.val ∉ ([7, 8] : List ℕ) →
          x.val ∈ ([7, 8, 9] : List ℕ) ∧ x.val ∉ ([8, 7] : List ℕ) ∧
            e₁.restColors.getD x.val 0 = e₂.restColors.getD x.val 0) ⟨u, hu⟩,
      fun u hu => by
        rw [hr₁, hr₂]
        exact (by decide : ∀ x : Fin 10, x.val ∈ ([7, 8, 9] : List ℕ) → x.val ∉ ([8, 7] : List ℕ) →
          x.val ∈ ([7, 8, 9] : List ℕ) ∧ x.val ∉ ([7, 8] : List ℕ)) ⟨u, hu⟩,
      by decide⟩
  refine ⟨rfl, hr₁, rfl, rfl, rfl, rfl, fun h => absurd (congrArg FinPerm.img h) (by decide),
    cjohnMatchPerm_valid hMatch, cjohnMatchPerm_smul hMatch⟩

/-! ### 2. Concrete succeeding and failing `isoPart` layouts -/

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

/-! ### 3. Guarded `swapPerm`, `partStabGens`, and external `polytime` checks -/

/-- Guarded out-of-range `swapPerm` safety, `partStabGens` executable validity, and shared
`BabaiHint.listSetEq` check. -/
example :
    let p : SoJPartData :=
      { deg := 5, colors := [0, 0, 0, 0, 1], blocks := [[0, 1], [0, 1], [2, 3], [2, 3], [4]] }
    swapPerm 1 0 1 = FinPerm.id 1 ∧
      (swapPerm 1 0 1).isValid = true ∧
      (partStabGens 5 p).isValid = true ∧
      BabaiHint.listSetEq [2, 0] [0, 2] = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- External-module `ComputableInPolyTime` composition via `polytime` without `import all`. -/
example {γ : Type} {encIn : γ ↪ List Bool}
    {m a b : γ → ℕ} {p q : γ → SoJPartData} {e₁ e₂ : γ → ColoredJohnsonData}
    {cmap rs rd : γ → List ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary)
    (hp : ComputableInPolyTime p encIn encSoJPartData)
    (hq : ComputableInPolyTime q encIn encSoJPartData)
    (he₁ : ComputableInPolyTime e₁ encIn encColoredJohnsonData)
    (he₂ : ComputableInPolyTime e₂ encIn encColoredJohnsonData)
    (hcmap : ComputableInPolyTime cmap encIn (encList encUnary))
    (hrs : ComputableInPolyTime rs encIn (encList encUnary))
    (hrd : ComputableInPolyTime rd encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => isoPart (m x) (p x) (q x)) encIn encOptionFinPerm ∧
      ComputableInPolyTime (fun x => partStabGens (m x) (p x)) encIn encPermGroupGen ∧
      ComputableInPolyTime
        (fun x => cjohnMatchPerm (m x) (e₁ x) (e₂ x) (cmap x) (rs x) (rd x)) encIn encFinPerm ∧
      ComputableInPolyTime (fun x => (swapPerm (m x) (a x) (b x)).img)
        encIn (encList encUnary) ∧
      ComputableInPolyTime (fun x => BabaiHint.listSetEq (rs x) (rd x)) encIn encBool :=
  ⟨by polytime, by polytime, by polytime, by polytime, by polytime⟩

end CslibFrontierTests.Algorithms.GraphIsomorphism.Babai.SoJAlign
