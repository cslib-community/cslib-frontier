/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Foundations.Combinatorics.Expander.QuotientPoincare
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Combinatorics.Expander.AffineFamily
import CslibFrontier.Computability.PCP.Preprocess
import CslibFrontier.Foundations.Combinatorics.Expander.AffineTower
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# Explicit expanders, bounded-fiber contraction, and indexed arithmetic expander families

Consolidated rotation-map evaluation and polynomial-time certificate tests for explicit expanders.
-/

set_option linter.privateModule false

/-! ## Bounded-fiber graph contraction -/
namespace Section_ExpanderContraction
namespace CslibFrontierTests.ExpanderContraction

open Cslib Turing.MultiTapeTM

private def completeFive : RotationMap (Fin 5) (Fin 5) where
  rot := Prod.swap
  rot_involutive := Prod.swap_swap

private def threeVertices : RotationMap (Fin 3) (Fin 2 × Fin 5) :=
  completeFive.contractFin (by decide)

-- Occupied slot (0, 1) represents old vertex 3; the edge labelled 1 leads to old vertex 1.
example : threeVertices.rot (0, (1, 1)) = (1, (0, 3)) := by decide
example : threeVertices.rot (1, (0, 3)) = (0, (1, 1)) := by decide

-- Slot (2, 1) would represent vertex 5 and is therefore an unused-slot self-loop.
example : threeVertices.rot (2, (1, 4)) = (2, (1, 4)) := by decide
example : RotationMap.finSlotDecode (m := 5) ((2, 1) : Fin 3 × Fin 2) = none := by decide

-- Two original vertices over each of 0 and 1 give four directed darts from 0 to 1.
example : (threeVertices.interedges {0} {1}).card = 4 := by decide

-- In the complete graph the dart average is the independent-pair average. Two slots give 2².
example : threeVertices.HasPoincareBound ℝ 4 := by
  have hcap : 5 ≤ 2 * 3 := by decide
  have hcover : Function.Surjective fun v => (RotationMap.finSlotEncode hcap v).1 := by
    decide +revert
  have hG : completeFive.HasPoincareBound ℝ 1 := by
    intro f
    rw [← Fintype.expect_prod_type (fun p : Fin 5 × Fin 5 => dist (f p.1) (f p.2) ^ 2)]
    simp [completeFive]
  have h := RotationMap.hasPoincareBound_contract (RotationMap.finSlotEncode hcap)
    RotationMap.finSlotDecode (RotationMap.isPartialInv_finSlots hcap) completeFive hcover
    (by norm_num) hG
  change threeVertices.HasPoincareBound ℝ (1 * (Fintype.card (Fin 2) : ℝ) ^ 2) at h
  norm_num [Fintype.card_fin] at h
  exact h

private theorem spectralExpansion_completeFive : completeFive.spectralExpansion = 0 := by
  apply le_antisymm ?_ completeFive.spectralExpansion_nonneg
  apply RotationMap.spectralExpansion_le le_rfl
  intro f hf
  simp [RotationMap.walk_apply, RotationMap.neighbor, completeFive, hf]

example : threeVertices.lazy.spectralExpansion ≤ 3 / 4 := by
  have h := completeFive.spectralExpansion_contractFin_lazy_le (by decide : 5 ≤ 2 * 3)
    (by decide) (by decide)
  norm_num [spectralExpansion_completeFive] at h
  exact h

-- Slot `(0, 1)` decodes to `some 3` through the partial-inverse law `isPartialInv_finSlots`.
example : RotationMap.finSlotDecode (m := 5) ((0, 1) : Fin 3 × Fin 2) = some 3 :=
  (RotationMap.isPartialInv_finSlots (by decide : 5 ≤ 2 * 3) 3 (0, 1)).mpr (by decide)

-- Zero-size contractions are total, without an arbitrary inhabitant of the vertex type.
example : Function.IsPartialInv (RotationMap.finSlotEncode (by decide : 0 ≤ 0 * 0))
    (RotationMap.finSlotDecode (m := 0)) := RotationMap.isPartialInv_finSlots _

-- Actual finite witnesses for the complete contraction certificate.
example : ComputableInPolyTime threeVertices.rot
    (encProd (encFinEnum (Fin 3)) (encProd (encFinEnum (Fin 2)) (encFinEnum (Fin 5))))
    (encProd (encFinEnum (Fin 3)) (encProd (encFinEnum (Fin 2)) (encFinEnum (Fin 5)))) := by
  have he : ComputableInPolyTime (RotationMap.finSlotEncode (by decide : 5 ≤ 2 * 3))
      (encFinEnum (Fin 5)) (encProd (encFinEnum (Fin 3)) (encFinEnum (Fin 2))) := .of_finite _
  have hd : ComputableInPolyTime (RotationMap.finSlotDecode (m := 5))
      (encProd (encFinEnum (Fin 3)) (encFinEnum (Fin 2)))
      (encSilentOption (encFinEnum (Fin 5))) := .of_finite _
  have hg : ComputableInPolyTime completeFive.rot
      (encProd (encFinEnum (Fin 5)) (encFinEnum (Fin 5)))
      (encProd (encFinEnum (Fin 5)) (encFinEnum (Fin 5))) := .of_finite _
  fun_prop [threeVertices, RotationMap.contractFin]

example {V W I D : Type} (G : RotationMap V D) (encode : V → W × I)
    (decode : W × I → Option V) (hinv : Function.IsPartialInv encode decode)
    (ev : V ↪ List Bool) (ew : W ↪ List Bool) (ei : I ↪ List Bool) (ed : D ↪ List Bool)
    (he : ComputableInPolyTime encode ev (encProd ew ei))
    (hd : ComputableInPolyTime decode (encProd ew ei) (encSilentOption ev))
    (hg : ComputableInPolyTime G.rot (encProd ev ed) (encProd ev ed)) :
    ComputableInPolyTime
      (fun p : (W × (I × D)) × Bool => ((RotationMap.contract encode decode hinv G).rot p.1, !p.2))
      (encProd (encProd ew (encProd ei ed)) encBool)
      (encProd (encProd ew (encProd ei ed)) encBool) := by
  fail_if_success (clear he; fun_prop)
  fail_if_success (clear hd; fun_prop)
  fail_if_success (clear hg; fun_prop)
  fun_prop

-- Captured optional values may contain unbounded words, with raw or framed word encodings.
example : ComputableInPolyTime
    (fun p : Option (List Bool) × List Bool => p.1.elim p.2 (fun word => word ++ p.2))
    (encProd (encSilentOption encBits) encBits) encBits := by fun_prop

example : ComputableInPolyTime
    (fun p : Option (List Bool) × List Bool =>
      let fallback := p.2
      p.1.elim fallback (fun word => word ++ fallback))
    (encProd (encSilentOption encBits) encBits) encBits := by fun_prop

example : ComputableInPolyTime
    (fun p : Option (List Bool) × List Bool =>
      match p.1 with
      | none => p.2
      | some word => word ++ p.2)
    (encProd (encSilentOption encBits) encBits) encBits := by
  have h : ComputableInPolyTime
      (fun p : Option (List Bool) × List Bool => p.1.elim p.2 (fun word => word ++ p.2))
      (encProd (encSilentOption encBits) encBits) encBits := by fun_prop
  convert h using 1
  funext p
  cases p.1 <;> rfl

example : ComputableInPolyTime
    (fun p : Option (List Bool) × List Bool => p.1.elim p.2 (fun word => word ++ p.2))
    (encProd (encSilentOption (encList encBool)) (encList encBool)) (encList encBool) := by fun_prop

example : ComputableInPolyTime
    (fun p : Option (Fin 0) × List Bool => p.1.elim p.2 (fun v => Fin.elim0 v))
    (encProd (encSilentOption (encFinEnum (Fin 0))) encBits) encBits := by
  apply ComputableInPolyTime.optionElimWithInput
  · fun_prop
  · fun_prop
  · exact .of_finite _

end CslibFrontierTests.ExpanderContraction
end Section_ExpanderContraction

/-! ## Indexed arithmetic expander families -/
namespace Section_ExpanderFamily
namespace CslibFrontierTests.ExpanderFamily

open Cslib Turing.MultiTapeTM

-- The occupied branch moves to another vertex and returns the original dart in the reverse call.
example : (RotationMap.arithmeticExpander 3).rot (2, .inl (0, ((1, 2), (3, 4)))) =
    (0, .inl (74433099665838173, ((1, 2), (0, 0)))) := by decide

example : (RotationMap.arithmeticExpander 3).rot
    (0, .inl (74433099665838173, ((1, 2), (0, 0)))) =
      (2, .inl (0, ((1, 2), (3, 4)))) := by decide

-- Laziness and the unused-slot fallback are different self-loop branches.
example : (RotationMap.arithmeticExpander 3).rot (0, .inr (0, ((1, 2), (3, 4)))) =
    (0, .inr (0, ((1, 2), (3, 4)))) := by decide

private def unusedSlot : Fin (257 ^ 8) := ⟨257 ^ 8 - 1, by decide⟩

example : (RotationMap.arithmeticExpander 3).rot (2, .inl (unusedSlot, ((1, 2), (3, 4)))) =
    (2, .inl (unusedSlot, ((1, 2), (3, 4)))) := by decide

example : (RotationMap.arithmeticExpander 1).rot (0, .inl (0, ((1, 2), (3, 4)))) =
    (0, .inl (0, ((1, 2), (3, 4)))) := by decide

example : (RotationMap.arithmeticExpander 0).spectralExpansion = 0 :=
  RotationMap.spectralExpansion_eq_zero_of_subsingleton _

-- Pairing indices is executable in both directions, including levels above the base.
example : (IteratedProd.equivFin (Equiv.refl (Fin 3)) (Equiv.refl (Fin 2)) 2)
    (((2 : Fin 3), 0), 1) = 9 := by decide

example : (RotationMap.ZigzagTowerVertex.equivFin (Equiv.refl (Fin 2)) 2)
    (((1 : Fin 2), 0), 1) = 5 := by decide

example : (RotationMap.ZigzagTowerVertex.equivFin (Equiv.refl (Fin 2)) 2).symm 5 =
    (((1 : Fin 2), 0), 1) := by
  apply (RotationMap.ZigzagTowerVertex.equivFin (Equiv.refl (Fin 2)) 2).injective
  rw [Equiv.apply_symm_apply]
  decide

example : Nat.clog 2 9 - 1 = 3 := by decide
example : 9 ≤ 2 ^ (Nat.clog 2 9 - 1 + 1) ∧ 2 ^ (Nat.clog 2 9 - 1 + 1) ≤ 2 * 9 :=
  RotationMap.zigzagTower_size_bounds (by decide) (by decide)

-- This selects the second tower graph and executes the full round trip, without enumeration.
example : let p : Fin (257 ^ 8 + 1) × RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257 :=
      (257 ^ 8, .inl (0, ((1, 2), (3, 4))))
    (RotationMap.arithmeticExpander (257 ^ 8 + 1)).rot
      ((RotationMap.arithmeticExpander (257 ^ 8 + 1)).rot p) = p := by decide

example {V : Type*} [Fintype V] :
    (RotationMap.arithmeticExpanderFamily.graph V).spectralExpansion < 1 := by
  linarith [RotationMap.arithmeticExpanderFamily.spectralExpansion_graph_le V]

-- The mathematical PCP preprocessing accepts the arithmetic expander family and substitutes its
-- concrete degree `2 * 257 ^ 12`.
example {V E α : Type*} [Fintype E] [DecidableEq V] (G : PCP.ConstraintGraph V E α) :
    (G.preprocess RotationMap.arithmeticExpanderFamily).graph.spectralExpansion ≤
      1 - (1 - (1 - 3 / (10 * (257 : ℝ) ^ 8))) *
        ((2 * 257 ^ 12 : ℕ) : ℝ) / (2 * ((2 * 257 ^ 12 : ℕ) : ℝ) + 2) := by
  have hcard := RotationMap.card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm
  simpa only [hcard] using G.spectralExpansion_preprocess_le RotationMap.arithmeticExpanderFamily

example {V E α : Type*} [Fintype E] [DecidableEq V] [Nonempty α]
    (G : PCP.ConstraintGraph V E α) :
    (G.preprocess RotationMap.arithmeticExpanderFamily).toConstraintGraph.Satisfiable ↔
      G.Satisfiable :=
  G.satisfiable_preprocess_iff RotationMap.arithmeticExpanderFamily (by norm_num)

-- A reindexing certificate requires the rotation and both directions of the representation map.
example {V W D : Type} (G : RotationMap V D) (e : V ≃ W)
    (ev : V ↪ List Bool) (ew : W ↪ List Bool) (ed : D ↪ List Bool)
    (hf : ComputableInPolyTime e ev ew)
    (hb : ComputableInPolyTime e.symm ew ev)
    (hg : ComputableInPolyTime G.rot (encProd ev ed) (encProd ev ed)) :
    ComputableInPolyTime
      (fun p : (W × D) × Bool =>
        let next := (G.reindex e).rot p.1
        (next, !p.2))
      (encProd (encProd ew ed) encBool) (encProd (encProd ew ed) encBool) := by
  fail_if_success (clear hf; fun_prop)
  fail_if_success (clear hb; fun_prop)
  fail_if_success (clear hg; fun_prop)
  fun_prop

-- A concrete equivalence on an unbounded type uses structural encodings in either order.
example (G : RotationMap (Bool × List Bool) Bool)
    (hg : ComputableInPolyTime G.rot
      (encProd (encProd encBool encBits) encBool)
      (encProd (encProd encBool encBits) encBool)) :
    ComputableInPolyTime (G.reindex (Equiv.prodComm Bool (List Bool))).rot
      (encProd (encProd encBits encBool) encBool)
      (encProd (encProd encBits encBool) encBool) := by
  simp only [Equiv.prodComm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  fun_prop [Prod.swap]

end CslibFrontierTests.ExpanderFamily
end Section_ExpanderFamily

/-! ## Arithmetic expanders and compositional rotation certificates -/
namespace Section_ExplicitExpanders
namespace CslibFrontierTests.ExplicitExpanders

open Cslib Turing.MultiTapeTM

private local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
private local instance : Fact (Nat.Prime 257) := ⟨by norm_num⟩

-- All three labelled neighbors of a vertex, including their return labels.
example : (RotationMap.affinePlane (ZMod 3)).rot ((1, 1), 0) = ((0, 2), 1) := by decide
example : (RotationMap.affinePlane (ZMod 3)).rot ((1, 1), 1) = ((1, 0), 1) := by decide
example : (RotationMap.affinePlane (ZMod 3)).rot ((1, 1), 2) = ((2, 1), 1) := by decide

-- A full arithmetic-base rotation evaluates without materializing its vertex or edge sets.
example : (RotationMap.affinePlaneTowerBase (ZMod 257)).rot
    (((((1, 2), (3, 4)), (5, 6)), (7, 8)), (9, 10)) =
      (((((9, 7), (39, 113)), (55, 52)), (10, 5)), (1, 7)) := by decide

-- This is an actual field satisfying the arithmetic base's spectral hypothesis.
example : (RotationMap.affinePlaneTowerBase (ZMod 257)).spectralExpansion ≤ 1 / 5 := by
  apply RotationMap.spectralExpansion_affinePlaneTowerBase_le_one_div_five
  norm_num

example (n : ℕ) : (RotationMap.affinePlaneTower (ZMod 257) n).spectralExpansion ≤ 2 / 5 := by
  apply RotationMap.spectralExpansion_affinePlaneTower_le
  norm_num

example (n : ℕ) :
    Fintype.card
      (RotationMap.ZigzagTowerVertex (RotationMap.AffinePlaneTowerBaseVertex (ZMod 257)) n) =
      257 ^ (8 * (n + 1)) := by
  simp only [RotationMap.card_affinePlaneTowerVertex, ZMod.card]

private abbrev planeEncoding {K : Type} (encode : K ↪ List Bool) := encProd encode encode

private abbrev baseEncoding {K : Type} (encode : K ↪ List Bool) :=
  encProd (encProd (encProd (planeEncoding encode) (planeEncoding encode))
    (planeEncoding encode)) (planeEncoding encode)

-- The same straight-line construction works with any certified field arithmetic and encoding.
example {K : Type} [Field K] (encode : K ↪ List Bool)
    (hmul : ComputableInPolyTime (fun p : K × K => p.1 * p.2)
      (planeEncoding encode) encode)
    (hsub : ComputableInPolyTime (fun p : K × K => p.1 - p.2)
      (planeEncoding encode) encode) :
    ComputableInPolyTime (RotationMap.affinePlaneTowerBase K).rot
      (encProd (baseEncoding encode) (planeEncoding encode))
      (encProd (baseEncoding encode) (planeEncoding encode)) := by
  fun_prop [RotationMap.affinePlaneTowerBase]

-- Only the fixed field operations use the finite-domain theorem; graph products compose them.
example (encode : ZMod 257 ↪ List Bool) :
    ComputableInPolyTime (RotationMap.affinePlaneTowerBase (ZMod 257)).rot
      (encProd (baseEncoding encode) (planeEncoding encode))
      (encProd (baseEncoding encode) (planeEncoding encode)) := by
  have hmul : ComputableInPolyTime (fun p : ZMod 257 × ZMod 257 => p.1 * p.2)
      (planeEncoding encode) encode := .of_finite _
  have hsub : ComputableInPolyTime (fun p : ZMod 257 × ZMod 257 => p.1 - p.2)
      (planeEncoding encode) encode := .of_finite _
  fun_prop [RotationMap.affinePlaneTowerBase]

-- Equivalent direct and let-bound spellings, with a supplied rotation on an arbitrary type.
example {V D E : Type} (G : RotationMap V D) (H : RotationMap D E)
    (vertex : V ↪ List Bool) (label : D ↪ List Bool) (small : E ↪ List Bool)
    (hG : ComputableInPolyTime G.rot (encProd vertex label) (encProd vertex label))
    (hH : ComputableInPolyTime H.rot (encProd label small) (encProd label small)) :
    ComputableInPolyTime
      (fun p : ((V × D) × (E × E)) × Bool => ((G.zigzag H).rot p.1, !p.2))
      (encProd (encProd (encProd vertex label) (encProd small small)) encBool)
      (encProd (encProd (encProd vertex label) (encProd small small)) encBool) := by
  fail_if_success (clear hG; fun_prop)
  fail_if_success (clear hH; fun_prop)
  fun_prop

example {V D E : Type} (G : RotationMap V D) (H : RotationMap D E)
    (vertex : V ↪ List Bool) (label : D ↪ List Bool) (small : E ↪ List Bool)
    (hG : ComputableInPolyTime G.rot (encProd vertex label) (encProd vertex label))
    (hH : ComputableInPolyTime H.rot (encProd label small) (encProd label small)) :
    ComputableInPolyTime
      (fun p : ((V × D) × (E × E)) × Bool =>
        let next := (G.zigzag H).rot p.1
        (next, !p.2))
      (encProd (encProd (encProd vertex label) (encProd small small)) encBool)
      (encProd (encProd (encProd vertex label) (encProd small small)) encBool) := by
  fun_prop

-- Tensor and zig-zag wrappers must lead search to their distinct rotation programs.
example {V D W E : Type} (G : RotationMap V D) (H : RotationMap W E)
    (vertex : V ↪ List Bool) (label : D ↪ List Bool)
    (otherVertex : W ↪ List Bool) (otherLabel : E ↪ List Bool)
    (hG : ComputableInPolyTime G.rot (encProd vertex label) (encProd vertex label))
    (hH : ComputableInPolyTime H.rot
      (encProd otherVertex otherLabel) (encProd otherVertex otherLabel)) :
    ComputableInPolyTime
      (fun p : ((V × W) × (D × E)) × Bool => ((G.tensor H).rot p.1, !p.2))
      (encProd (encProd (encProd vertex otherVertex) (encProd label otherLabel)) encBool)
      (encProd (encProd (encProd vertex otherVertex) (encProd label otherLabel)) encBool) := by
  fail_if_success (clear hG; fun_prop)
  fail_if_success (clear hH; fun_prop)
  fun_prop

end CslibFrontierTests.ExplicitExpanders
end Section_ExplicitExpanders
