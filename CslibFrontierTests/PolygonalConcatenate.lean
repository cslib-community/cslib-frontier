/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Geometry.Polygonal.Concatenate
import CslibFrontier.Foundations.Geometry.Polygonal.CoordinateOrder
import CslibFrontier.Foundations.Geometry.Polygonal.Join
import CslibFrontier.Foundations.Geometry.Polygonal.RadialOrder
import CslibFrontier.Foundations.Geometry.Polygonal.Reverse
import CslibFrontier.Foundations.Geometry.Polygonal.RoutePath
import CslibFrontier.Foundations.Geometry.Polygonal.Segment
import CslibFrontier.Foundations.Geometry.Polygonal.SlopeDetour
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-! # Closing a four-sided loop by concatenating two bent routes -/


namespace CslibFrontierTests.PolygonalConcatenate

open Cslib.Polygonal Cslib.Polygonal.Route

private def lower : Route := (line (0 : ℂ) ⟨1, -1⟩).append 2
private def upper : Route := (line (2 : ℂ) ⟨1, 1⟩).append 0

private theorem lower_simple : lower.IsSimple := by
  apply Route.isSimple_of_strictMono_re
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · change (0 : ℝ) < 1
    norm_num
  · change (1 : ℝ) < 2
    norm_num

private theorem upper_simple : upper.IsSimple := by
  have h : upper.reverse.IsSimple := by
    apply Route.isSimple_of_strictMono_re
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · change (0 : ℝ) < 1
      norm_num
    · change (1 : ℝ) < 2
      norm_num
  simpa only [Route.reverse_reverse] using h.reverse

private theorem contact (i : Fin lower.segments) (j : Fin upper.segments) (s t : ℝ)
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (he : lower.eval i s = upper.eval j t) :
    (lower.AtEnd i s true ∧ upper.AtEnd j t false) ∨
      (lower.AtEnd i s false ∧ upper.AtEnd j t true) := by
  have coords {a b c d : ℂ}
      (h : AffineMap.lineMap a b s = AffineMap.lineMap c d t) :
      (s * (b.re - a.re) + a.re = t * (d.re - c.re) + c.re) ∧
        (s * (b.im - a.im) + a.im = t * (d.im - c.im) + c.im) := by
    exact ⟨by simpa only [AffineMap.lineMap_apply_module', Complex.add_re,
        Complex.smul_re, Complex.sub_re, smul_eq_mul] using congrArg Complex.re h,
      by simpa only [AffineMap.lineMap_apply_module', Complex.add_im,
        Complex.smul_im, Complex.sub_im, smul_eq_mul] using congrArg Complex.im h⟩
  fin_cases i <;> fin_cases j
  · obtain ⟨hr, hi⟩ := coords (a := 0) (b := ⟨1, -1⟩) (c := 2) (d := ⟨1, 1⟩) he
    norm_num at hr hi
    linarith [hs.1, ht.1]
  · obtain ⟨_, hi⟩ := coords (a := 0) (b := ⟨1, -1⟩) (c := ⟨1, 1⟩) (d := 0) he
    norm_num at hi
    have hsz : s = 0 := by linarith [hs.1, ht.2]
    have hto : t = 1 := by linarith
    right
    norm_num [AtEnd, position, segments, upper, line, append, hsz, hto]
  · obtain ⟨_, hi⟩ := coords (a := ⟨1, -1⟩) (b := 2) (c := 2) (d := ⟨1, 1⟩) he
    norm_num at hi
    have hso : s = 1 := by linarith [hs.2, ht.1]
    have htz : t = 0 := by linarith
    left
    norm_num [AtEnd, position, segments, lower, line, append, hso, htz]
  · obtain ⟨hr, hi⟩ := coords (a := ⟨1, -1⟩) (b := 2) (c := ⟨1, 1⟩) (d := 0) he
    norm_num at hr hi
    linarith [hs.2, ht.2]

/-- The concatenation joins two actual bends into a simple closed route with both old
supports and no extra connector. -/
theorem diamond :
    let p := (line (0 : ℂ) ⟨1, -1⟩).append 2
    let q := (line (2 : ℂ) ⟨1, 1⟩).append 0
    (p.concat q).IsSimple ∧ (p.concat q).start = (p.concat q).finish ∧
      (p.concat q).segments = 4 ∧ (p.concat q).support = p.support ∪ q.support := by
  change (lower.concat upper).IsSimple ∧
    (lower.concat upper).endpoint false = (lower.concat upper).endpoint true ∧
      (lower.concat upper).segments = 4 ∧ (lower.concat upper).support = _
  have h : lower.finish = upper.start := rfl
  have hp : lower.start ≠ lower.finish := by change (0 : ℂ) ≠ 2; norm_num
  have hq : upper.start ≠ upper.finish := by change (2 : ℂ) ≠ 0; norm_num
  refine ⟨lower_simple.concat upper_simple hp hq h contact, ?_, segments_concat lower upper,
    support_concat lower upper h⟩
  rw [endpoint_concat lower upper h, endpoint_concat lower upper h]
  rfl

example : (lower.concat upper).germ false = (⟨1, -1⟩ : ℂ) ∧
    (lower.concat upper).germ true = (⟨1, 1⟩ : ℂ) := by
  have h : lower.finish = upper.start := rfl
  rw [germ_concat lower upper h, germ_concat lower upper h]
  exact ⟨sub_zero _, sub_zero _⟩

private def lastIndex : Fin (lower.concat upper).segments := ⟨3, by rw [segments_concat]; decide⟩

example (t : ℝ) : (lower.concat upper).eval lastIndex t = upper.eval 1 t := by
  rcases concat_eval_cases lower upper rfl lastIndex with ⟨j, hj, _⟩ | ⟨j, hj, he⟩
  · change 3 = j.val at hj
    have hb := j.isLt
    change j.val < 2 at hb
    omega
  · change 3 = 2 + j.val at hj
    have h : j = 1 := Fin.ext (by change j.val = 1; omega)
    simpa only [h] using he t

end CslibFrontierTests.PolygonalConcatenate

/-!
Ordinary clients derive continuum simplicity from coordinate order, test a shared knot
and source reversal, and retain the essential closed-parameter restriction. Node heights
may make large excursions. Routes have at least one segment; the no-patch case is a line.
-/


namespace Cslib.Tests.PolygonalCoordinateOrder

open Cslib.Polygonal Cslib.Polygonal.Route

private def bent : Route := (line (⟨0, 3⟩ : ℂ) ⟨1, -100⟩).append ⟨4, 7⟩

private theorem bent_increasing : StrictMono fun k => (bent.point k).re := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · change (0 : ℝ) < 1
    norm_num
  · change (1 : ℝ) < 4
    norm_num

-- Large height excursions do not create self-contact in a strictly ordered x-chain.
/-- Strict coordinate order proves simplicity even with large imaginary excursions. -/
theorem increasing_excursive_simple :
    ((line (⟨0, 3⟩ : ℂ) ⟨1, -100⟩).append ⟨4, 7⟩).IsSimple :=
  isSimple_of_strictMono_re bent_increasing

-- Adjacent descriptions of one knot coincide; neither comparison is strict.
example : bent.eval 0 1 = bent.eval 1 0 ∧
    bent.position 0 1 = bent.position 1 0 ∧
    ¬(bent.eval 0 1).re < (bent.eval 1 0).re ∧
    ((bent.eval 0 1).re < (bent.eval 1 0).re ↔ bent.position 0 1 < bent.position 1 0) := by
  refine ⟨?_, ?_, ?_, eval_re_lt_iff_position_lt_of_strictMono bent bent_increasing
    0 1 1 0 (by norm_num) (by norm_num)⟩ <;>
    norm_num [bent, eval, position, line, append, AffineMap.lineMap_apply_module] <;>
    rfl

example : StrictAnti fun k => (bent.reverse.point k).re := by
  intro i j hij
  change (bent.point j.rev).re < (bent.point i.rev).re
  exact bent_increasing (Fin.rev_lt_rev.mpr hij)

-- Complementary positions reverse the order; no second affine interpolation proof.
example (i j : Fin bent.reverse.segments) (s t : ℝ)
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    (bent.reverse.eval i s).re < (bent.reverse.eval j t).re ↔
      bent.reverse.position j t < bent.reverse.position i s := by
  rw [eval_reverse, eval_reverse, position_reverse, position_reverse]
  rw [eval_re_lt_iff_position_lt_of_strictMono bent bent_increasing i.rev j.rev
    (1 - s) (1 - t) (Set.Icc.one_sub_mem hs) (Set.Icc.one_sub_mem ht)]
  constructor <;> intro h <;> linarith

example : bent.reverse.IsSimple := (isSimple_of_strictMono_re bent_increasing).reverse

-- Both adjacent segment parameters describe the knot at half the traversal time.
example : bent.toPath.extend (1 / 2) = bent.eval 0 1 ∧
    bent.toPath.extend (1 / 2) = bent.eval 1 0 := by
  constructor
  · convert bent.toPath_extend_eq_eval 0 (t := 1) (by norm_num) using 2
    norm_num [Route.position, bent, Route.segments, Route.append, Route.line]
  · convert bent.toPath_extend_eq_eval 1 (t := 0) (by norm_num) using 2
    norm_num [Route.position, bent, Route.segments, Route.append, Route.line]

-- A single nonvertical segment is the no-patch case, not a zero-segment route.
example : (line (0 : ℂ) ⟨2, 5⟩).IsSimple := by
  apply isSimple_of_strictMono_re
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  change (0 : ℝ) < 2
  norm_num

-- A degenerate first segment cannot satisfy strict node order.
example : ¬StrictMono fun k => (((line (0 : ℂ) 0).append 1).point k).re := by
  intro h
  have hh := (Fin.strictMono_iff_lt_succ.mp h) (0 : Fin 2)
  change (0 : ℝ) < 0 at hh
  exact (lt_irrefl 0) hh

private def unequalSteps : Route := (line (0 : ℂ) 1).append 100

private theorem unequalSteps_increasing : StrictMono fun k => (unequalSteps.point k).re := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · change (0 : ℝ) < 1
    norm_num
  · change (1 : ℝ) < 100
    norm_num

-- Outside [0,1] evaluation order can disagree with position order despite strict nodes.
example : StrictMono (fun k => (unequalSteps.point k).re) ∧
    (unequalSteps.eval 0 2).re < (unequalSteps.eval 1 (1 / 2)).re ∧
    ¬unequalSteps.position 0 2 < unequalSteps.position 1 (1 / 2) := by
  refine ⟨unequalSteps_increasing, ?_, ?_⟩
  · change (AffineMap.lineMap (0 : ℂ) 1 2).re <
      (AffineMap.lineMap (1 : ℂ) 100 (1 / 2)).re
    norm_num [AffineMap.lineMap_apply_module]
  · norm_num [position, unequalSteps, segments, append, line]

private def outward : Route := (line (⟨1, 0⟩ : ℂ) ⟨2, 2⟩).append ⟨0, 5⟩

private theorem outward_chords (i : Fin outward.segments) :
    ‖outward.point i.succ - outward.point i.castSucc‖ ^ 2 <
      ‖outward.point i.succ - (0 : ℂ)‖ ^ 2 - ‖outward.point i.castSucc - (0 : ℂ)‖ ^ 2 := by
  fin_cases i
  · change ‖(⟨2, 2⟩ : ℂ) - ⟨1, 0⟩‖ ^ 2 < ‖(⟨2, 2⟩ : ℂ) - 0‖ ^ 2 - ‖(⟨1, 0⟩ : ℂ) - 0‖ ^ 2
    norm_num [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  · change ‖(⟨0, 5⟩ : ℂ) - ⟨2, 2⟩‖ ^ 2 < ‖(⟨0, 5⟩ : ℂ) - 0‖ ^ 2 - ‖(⟨2, 2⟩ : ℂ) - 0‖ ^ 2
    norm_num [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]

-- The real coordinate reverses at the bend, but the radius increases across the two chords.
example : outward.IsSimple ∧ ‖outward.eval 0 (1 / 2) - (0 : ℂ)‖ <
    ‖outward.eval 1 (1 / 2) - (0 : ℂ)‖ := by
  refine ⟨outward.isSimple_of_outward 0 outward_chords, ?_⟩
  apply (outward.norm_eval_lt_iff_position_lt_of_outward 0 outward_chords
    0 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)).mpr
  norm_num [outward, position, segments, line, append]

end Cslib.Tests.PolygonalCoordinateOrder

/-!
Ordinary public API clients exercise literal line reversal, multiple nodes and actual
parameters, the two distinct outgoing germs of a closed triangle, and internally
constructed simple detours. A retracing closed chain is rejected without proving a
separate triangle embedding or importing private helpers.
-/


namespace Cslib.Tests.PolygonalRouteReverse

open Cslib.Polygonal Cslib.Polygonal.Route

private def bent : Route := (line (0 : ℂ) 1).append ⟨1, 2⟩

-- Reversal retains all three listed nodes, in their opposite order.
example : bent.reverse.point 0 = (⟨1, 2⟩ : ℂ) ∧
    bent.reverse.point 1 = 1 ∧ bent.reverse.point 2 = 0 := by
  change (⟨1, 2⟩ : ℂ) = ⟨1, 2⟩ ∧ (1 : ℂ) = 1 ∧ (0 : ℂ) = 0
  exact ⟨rfl, rfl, rfl⟩

-- The old first piece is the LAST source piece after reversal.
example (t : ℝ) : bent.reverse.eval (1 : Fin 2) t = bent.eval 0 (1 - t) := by
  have hi : (1 : Fin bent.reverse.segments).rev = (0 : Fin bent.segments) := rfl
  exact (eval_reverse bent (1 : Fin bent.reverse.segments) t).trans
    (congrArg (fun i => bent.eval i (1 - t)) hi)

example : bent.reverse.eval (0 : Fin 2) (1 / 4) = (⟨1, 3 / 2⟩ : ℂ) := by
  change bent.reverse.eval (0 : Fin bent.reverse.segments) _ = _
  rw [eval_reverse]
  change AffineMap.lineMap (1 : ℂ) ⟨1, 2⟩ _ = _
  apply Complex.ext <;> norm_num [AffineMap.lineMap_apply_module, Complex.real_smul]

-- Evaluation transport is not restricted to the closed unit interval.
example : bent.reverse.eval (0 : Fin 2) 3 = (⟨1, -4⟩ : ℂ) := by
  change bent.reverse.eval (0 : Fin bent.reverse.segments) _ = _
  rw [eval_reverse]
  change AffineMap.lineMap (1 : ℂ) ⟨1, 2⟩ _ = _
  apply Complex.ext <;> norm_num [AffineMap.lineMap_apply_module, Complex.real_smul]

example (z : ℂ) : z ∈ bent.reverse.support ↔ z ∈ bent.support := by
  rw [support_reverse]

private def triangle : Route := ((line (0 : ℂ) 1).append ⟨0, 1⟩).append 0

-- Closure does not identify the outgoing germ tags: the vectors are 1 and i.
example : triangle.start = triangle.finish ∧ triangle.germ false = 1 ∧
    triangle.germ true = (⟨0, 1⟩ : ℂ) ∧
    triangle.reverse.germ false = (⟨0, 1⟩ : ℂ) ∧ triangle.reverse.germ true = 1 ∧
    triangle.germ false ≠ triangle.germ true := by
  simp only [germ_reverse, Bool.not_false, Bool.not_true]
  change (0 : ℂ) = 0 ∧ (1 : ℂ) - 0 = 1 ∧ (⟨0, 1⟩ : ℂ) - 0 = ⟨0, 1⟩ ∧
    (⟨0, 1⟩ : ℂ) - 0 = ⟨0, 1⟩ ∧ (1 : ℂ) - 0 = 1 ∧
    (1 : ℂ) - 0 ≠ (⟨0, 1⟩ : ℂ) - 0
  norm_num [Complex.ext_iff]

/-- Checked slope-detour separation supplies genuine simple two-piece routes; reversal
uses only the public simplicity transport, with no geometric provider assumption. -/
theorem reversed_detour_family : ∃ d : Fin 2 → ℝ, ∀ i : Fin 2,
    (slopeDetour 1 (i.val : ℝ) (d i)).reverse.IsSimple := by
  classical
  have hs : Function.Injective (fun i : Fin 2 => (i.val : ℝ)) := by
    intro i j h
    exact Fin.ext (Nat.cast_injective h)
  obtain ⟨d, h⟩ := exists_slopeDetour_separation (fun i : Fin 2 => (i.val : ℝ)) hs
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 100) none
  refine ⟨d, fun i => ?_⟩
  have hp : (slopeDetour 1 (i.val : ℝ) (d i)).IsSimple := by
    simpa using (h.1 i).2.2.1
  exact hp.reverse

-- Reversing does not make a degenerate segment simple.
example : ¬(line (0 : ℂ) 0).reverse.IsSimple := by
  rw [reverse_line, isSimple_line_iff]
  exact not_ne_iff.mpr rfl

private def retraced : Route := (line (0 : ℂ) 1).append 0

-- The two middle parameters coincide geometrically but are neither the same chain
-- parameter nor the two original ends. Permitted loop closure does not allow retracing.
example : ¬retraced.reverse.IsSimple := by
  intro h
  have hp : retraced.IsSimple := by simpa only [reverse_reverse] using h.reverse
  have heq : retraced.eval (0 : Fin 2) (1 / 2) = retraced.eval (1 : Fin 2) (1 / 2) := by
    change AffineMap.lineMap (0 : ℂ) 1 (1 / 2) = AffineMap.lineMap 1 0 (1 / 2)
    norm_num [AffineMap.lineMap_apply_module, Complex.real_smul]
  have hc := hp (0 : Fin 2) (1 : Fin 2) (1 / 2) (1 / 2)
    (by constructor <;> norm_num) (by constructor <;> norm_num) heq
  rcases hc with hc | ⟨hc, _⟩ | ⟨hc, _⟩ <;>
    norm_num [position, AtEnd, retraced, segments, line, append] at hc

end Cslib.Tests.PolygonalRouteReverse
