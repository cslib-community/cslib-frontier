/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Weighted.Transducer
import CslibFrontier.Computability.Automata.Weighted.DigitalImage

/-!
# Collected results: Digital images via weighted finite automata and transducers
-/

register_result "culik-kari-wft-closure-and-composition" where
  title := "Closure of weighted finite automata under length-preserving weighted finite \
    transducers and transducer composition"
  topic := "automata theory"
  sources := [
    { paper := CulikKari1997,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Automata.Weighted.Rep.applyRep_series,
    Cslib.Automata.Weighted.Rep.compTransducer_series,
    Cslib.Automata.Weighted.Rep.applySeries_compTransducer
  ]
  corollaries := [
    Cslib.Automata.Weighted.RatLe.applySeries,
    Cslib.Automata.Weighted.Rep.IsAveragePreserving.applyRep
  ]
  scope := "Length-preserving weighted finite transducers are modeled directly as linear \
    representations `Rep F (Σ × Γ) P` over a commutative ring `F`, acting on series by summing \
    `T(u, v) * f(u)` over equal-length input words `u`. Proves product-automaton closure \
    (`Rep.applyRep_series`, state space `P × Q`), transducer composition semantics \
    (`Rep.compTransducer_series`), operator compositionality (`Rep.applySeries_compTransducer`), \
    and preservation of `Rep.IsAveragePreserving` under output-balanced transducers between \
    equal-cardinality alphabets. Primary Springer PDF pagination and internal theorem numbering \
    of CulikKari1997 (Handbook Vol. 3, Ch. 10, pp. 599–616) were not locally inspected, so \
    internal locators remain unverified."

register_result "culik-kari-multiresolution-digital-image-wfa" where
  title := "Multiresolution quadtree consistency and exact finite-grid WFA realization of \
    digital images"
  topic := "automata theory"
  sources := [
    { paper := CulikKari1997,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Automata.Weighted.DigitalImage.sum_render_subsquare,
    Cslib.Automata.Weighted.DigitalImage.repOfGrid_isAveragePreserving,
    Cslib.Automata.Weighted.DigitalImage.render_repOfGrid_self,
    Cslib.Automata.Weighted.DigitalImage.render_repOfGrid_add,
    Cslib.Automata.Weighted.DigitalImage.render_repOfGrid_le,
    Cslib.Automata.Weighted.DigitalImage.render_repOfGrid_unique
  ]
  corollaries := [
    Cslib.Automata.Weighted.DigitalImage.sum_render_eq,
    Cslib.Automata.Weighted.DigitalImage.render_eq_of_le,
    Cslib.Automata.Weighted.DigitalImage.render_rampX,
    Cslib.Automata.Weighted.DigitalImage.render_shiftLeftX,
    Cslib.Automata.Weighted.DigitalImage.render_shiftHalfX,
    Cslib.Automata.Weighted.DigitalImage.render_sierpinskiDA
  ]
  scope := "Quadtree addressing over `Quadrant` (`sw, nw, se, ne`) bijects length-`k` words with \
    southwest-indexed `2 ^ k × 2 ^ k` pixel grids `Fin (2 ^ k) → Fin (2 ^ k) → F`. Over any \
    commutative ring `F`, average-preserving series preserve `2 ^ d × 2 ^ d` subsquare sums and \
    global pixel sums across resolutions. Over any field `K` with `NeZero (2 : K)`, every finite \
    `2 ^ k × 2 ^ k` picture `P` is realized by the average-preserving quadtree WFA `repOfGrid k P` \
    with exact agreement at resolution `k`, piecewise-constant upsampling at resolutions `k + d`, \
    block-average downsampling at coarser resolutions `j ≤ k`, and uniqueness of coarser \
    resolutions among average-preserving completions. Also verifies dihedral symmetries, 2-state \
    linear ramps, 2-state carry and half-shift WFTs, and the bi-level Sierpiński DFA via \
    `Rep.ofDA`. Deferred: lossy WFA inference/compression heuristics and continuous measure-limit \
    convergence on `[0, 1]²`. Primary Springer PDF pagination and internal theorem numbering of \
    CulikKari1997 (pp. 599–616) were not locally inspected, so internal locators remain unverified."
