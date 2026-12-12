/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Picture.Closure
import CslibFrontier.Computability.Languages.Picture.Separation
import CslibFrontier.Computability.Languages.Picture.WangSystem

/-!
# Collected results: Two-Dimensional Picture Languages (`LOC`, `REC`, and Wang systems)
-/

register_result "picture-rec-closure-properties" where
  title := "Closure of recognizable picture languages (REC) under projections, union, \
    intersection, symmetries, and row/column concatenation and positive closure"
  topic := "automata theory"
  sources := [
    { paper := GiammarresiRestivo1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Picture.IsRecognizable.union,
    Cslib.Picture.IsRecognizable.inter,
    Cslib.Picture.IsRecognizable.transpose,
    Cslib.Picture.IsRecognizable.reverseRows,
    Cslib.Picture.IsRecognizable.reverseCols,
    Cslib.Picture.IsRecognizable.rotate90,
    Cslib.Picture.IsRecognizable.colConcat,
    Cslib.Picture.IsRecognizable.rowConcat,
    Cslib.Picture.IsRecognizable.colPlus,
    Cslib.Picture.IsRecognizable.rowPlus,
    Cslib.Picture.IsRecognizable.of_finite
  ]
  corollaries := [
    Cslib.Picture.IsRecognizable.map
  ]
  review := .recorded
  scope := "Establishes closure of recognizable picture languages (`Cslib.Picture.IsRecognizable` \
    over `Σ^{**} = Σ^{++} ∪ {Λ}`, built on `Picture/Basic`) under alphabetic projections, union, \
    intersection, all dihedral symmetries (transposition, row/column reflections, 90-degree \
    rotation), row/column concatenation (`colConcatLang`, `rowConcatLang`), horizontal/vertical \
    positive closure (`colPlus`, `rowPlus`), and finite languages, over arbitrary alphabets `α`. \
    Both `colConcatLang` and `rowConcatLang` require equal row/column counts, so `Picture.empty α` \
    (`Λ`) concatenates only with `Picture.empty α` (matching GiammarresiRestivo1997 identically on \
    `Σ⁺⁺` rather than treating `Λ` as a neutral element for nonempty pictures). Internal \
    section/proposition locators in GiammarresiRestivo1997 (pp. 215--267) were not inspected \
    directly and remain unverified."

register_result "picture-tiling-wang-equivalence" where
  title := "Equivalence of tiling systems and finite bordered Wang systems for REC"
  topic := "automata theory"
  sources := [
    { paper := GiammarresiRestivo1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Picture.isRecognizable_iff_exists_wangSystem,
    Cslib.Picture.isRecognizable_iff_exists_wangSystem_of_subset_nonemptyUniv
  ]
  review := .recorded
  scope := "Proves that a picture language is recognized by a `2 × 2` tiling system \
    (`Cslib.Picture.IsRecognizable`) if and only if a finite bordered `Cslib.WangSystem` over \
    `Cslib.WangTile` with four directional outer border colours (`borderTop`, `borderBottom`, \
    `borderLeft`, `borderRight`) accepts the same nonempty pictures (and equals `L` on the nose \
    whenever `L ⊆ Picture.nonemptyUniv α`), keeping finite recognition separate from global plane \
    tileability (`Cslib.WangTile.TilesPlane`). Internal section/theorem locators in \
    GiammarresiRestivo1997 (pp. 215--267) were not inspected directly and remain unverified."

register_result "picture-loc-strict-subset-rec" where
  title := "Strict inclusion LOC ⊊ REC and non-closure of LOC under union"
  topic := "automata theory"
  sources := [
    { paper := GiammarresiRestivo1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Picture.exists_isRecognizable_not_isLocalLanguage,
    Cslib.Picture.exists_isLocalLanguage_not_isLocalLanguage_union
  ]
  corollaries := [
    Cslib.Picture.IsRecognizable.of_local
  ]
  review := .recorded
  scope := "Builds on `Cslib.Picture.IsRecognizable.of_local` (`LOC ⊆ REC` over finite alphabets) \
    to prove strict inclusion `LOC ⊊ REC` over any nonempty alphabet (projecting `evenCols Unit`), \
    and non-closure of `LOC` under union over any nontrivial alphabet via `a b* ∪ b* a` of \
    height 1. Internal section/proposition locators in GiammarresiRestivo1997 (pp. 215--267) were \
    not inspected directly and remain unverified."

register_result "picture-rec-non-closure-complement" where
  title := "Non-closure of recognizable picture languages (REC) under complementation"
  topic := "automata theory"
  sources := [
    { paper := GiammarresiRestivo1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Picture.exists_isRecognizable_not_isRecognizable_compl,
    Cslib.Picture.exists_isRecognizable_not_isRecognizable_complInNonempty,
    Cslib.Picture.not_isRecognizable_doubleSquare,
    Cslib.Picture.isRecognizable_compl_doubleSquare,
    Cslib.Picture.isRecognizable_complInNonempty_doubleSquare
  ]
  review := .recorded
  scope := "Proves non-closure of `REC` under both full set complement in `α**` and nonempty \
    complement `complInNonempty` in `α⁺⁺` over any alphabet with at least two distinct symbols \
    (using `doubleSquare α` over finite alphabets and `∅` over infinite alphabets): over any \
    nontrivial alphabet `doubleSquare α` (`n × 2n` pictures `Q ⊘ Q` of two identical nonempty \
    `n × n` squares) is not in `REC` (via a pigeonhole seam-splicing argument), while over any \
    finite alphabet both `(doubleSquare α)ᶜ` and `complInNonempty (doubleSquare α)` belong to \
    `REC`. Internal section/theorem locators in GiammarresiRestivo1997 (pp. 215--267) were not \
    inspected directly and remain unverified."
