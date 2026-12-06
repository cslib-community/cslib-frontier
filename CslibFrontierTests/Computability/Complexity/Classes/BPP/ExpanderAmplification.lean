/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.BPP.ExpanderAmplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Data.Fintype.Pi

set_option linter.privateModule false

/-!
# Tests for expander-walk additive-randomness `BPP` and `RP` amplification

Concrete transition checks on `(shearTranslation 4).lazy` and the `h = 0` boundary
`(shearTranslation 1).lazy`, and non-vacuous instantiations of the `RP`, `PromiseRP`, `BPP`, and
`PromiseBPP` additive-randomness amplification theorems.
-/

open Cslib Cslib.Complexity Cslib.RotationMap Turing.MultiTapeTM

namespace CslibFrontierTests.Computability.Complexity.Classes.BPP.ExpanderAmplification

/-! ### Concrete step-function witnesses on `(shearTranslation 4).lazy` and `h = 0` -/

example : shearStepNat 4 (3, 2) [false, false, false, false] = (1, 2) := rfl
example : shearStepNat 4 (1, 2) [false, true, false, false] = (3, 2) := rfl
example : shearStepNat 4 (3, 2) [false, false, false, true] = (3, 1) := rfl
example : shearStepNat 4 (3, 1) [false, true, false, true] = (3, 2) := rfl
example : shearStepNat 4 (3, 2) [false, false, true, false] = (0, 2) := rfl
example : shearStepNat 4 (0, 2) [false, true, true, false] = (3, 2) := rfl
example : shearStepNat 4 (3, 3) [false, false, true, true] = (3, 0) := rfl
example : shearStepNat 4 (3, 0) [false, true, true, true] = (3, 3) := rfl
example : shearStepNat 4 (3, 2) [true, false, false, false] = (3, 2) := rfl
example : shearStepNat 1 (0, 0) [false, false, true, false] = (0, 0) := rfl
example : shearStepNat 1 (0, 0) [false, true, true, false] = (0, 0) := rfl

example (v : ZMod 4 × ZMod 4) (u : BitString 4) :
    shearStepNat 4 (v.1.val, v.2.val) (List.ofFn u) =
      (((shearTranslation 4).lazy.neighbor v (lazyShearEdgeEquiv u)).1.val,
        ((shearTranslation 4).lazy.neighbor v (lazyShearEdgeEquiv u)).2.val) :=
  shearStepNat_eq 4 v u

/-! ### Non-vacuous concrete `PromiseRP`, `RP`, `PromiseBPP`, and `BPP` witnesses -/

example (q : Polynomial ℕ) :
    let Q : PromiseProblem (List Bool) :=
      { yes := {w | w.headD false = true}
        no := {w | w = []}
        disjoint := Set.disjoint_left.2 fun _ h1 h2 => by
          have h2' : _ = [] := h2
          simp [h2'] at h1 }
    let V : List Bool × List Bool → Bool := fun x => x.1.headD false && x.2.headD false
    ComputableInPolyTime
        (expanderWalkAny encBits (Polynomial.C expanderRpStepFactor * q) 1 V)
        (encProd encBits encBits) encBool ∧
      Q.SolvesWithOneSidedErrorExponent encBits q
        (1 + 1 + Polynomial.C (4 * expanderRpStepFactor) * q)
        (expanderWalkAny encBits (Polynomial.C expanderRpStepFactor * q) 1 V) ∧
      (∃ (p : Polynomial ℕ) (C : ℕ), ∀ q' : Polynomial ℕ, ∃ W : List Bool × List Bool → Bool,
        ComputableInPolyTime W (encProd encBits encBits) encBool ∧
          Q.SolvesWithOneSidedErrorExponent encBits q' (p + Polynomial.C C * q') W) := by
  intro Q V
  have hV : ComputableInPolyTime V (encProd encBits encBits) encBool := by
    dsimp only [V]
    fun_prop
  have hsol : Q.SolvesWithOneSidedError encBits 1 V := by
    intro a
    constructor
    · intro ha
      have hhead : a.headD false = true := ha
      rw [acceptCount, Polynomial.eval_one]
      have hcard :
          (Finset.univ.filter fun r : Fin 1 → Bool => V (a, List.ofFn r) = true).card = 1 := by
        have heq : (Finset.univ.filter fun r : Fin 1 → Bool => V (a, List.ofFn r) = true) =
            {fun _ => true} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, V, hhead, Bool.true_and,
            Finset.mem_singleton]
          constructor
          · intro hr
            funext i
            fin_cases i
            simpa [List.ofFn_succ] using hr
          · rintro rfl
            rfl
        rw [heq, Finset.card_singleton]
      rw [hcard]
      decide
    · intro ha r
      have ha' : a = [] := ha
      subst ha'
      rfl
  exact ⟨computableInPolyTime_expanderWalkAny hV _ _, hsol.expanderWalk q,
    mem_PromiseRP_iff_exists_additiveRandomness.1 ⟨1, V, hV, hsol⟩⟩

example (q : Polynomial ℕ) :
    let Q : PromiseProblem (List Bool) :=
      { yes := {w | w.headD false = true}
        no := {w | w = []}
        disjoint := Set.disjoint_left.2 fun _ h1 h2 => by
          have h2' : _ = [] := h2
          simp [h2'] at h1 }
    let V : List Bool × List Bool → Bool := fun x =>
      if x.1.headD false then (x.2.getD 0 false || x.2.getD 1 false)
      else (x.2.getD 0 false && x.2.getD 1 false)
    ComputableInPolyTime
        (expanderWalkMajority encBits (Polynomial.C expanderBppStepFactor * (q + 1)) 2 V)
        (encProd encBits encBits) encBool ∧
      Q.SolvesWithErrorExponent encBits q
        (2 + 1 + Polynomial.C (4 * expanderBppStepFactor) * (q + 1))
        (expanderWalkMajority encBits (Polynomial.C expanderBppStepFactor * (q + 1)) 2 V) ∧
      (∃ (p : Polynomial ℕ) (C : ℕ), ∀ q' : Polynomial ℕ, ∃ W : List Bool × List Bool → Bool,
        ComputableInPolyTime W (encProd encBits encBits) encBool ∧
          Q.SolvesWithErrorExponent encBits q' (p + Polynomial.C C * q') W) := by
  intro Q V
  have hV : ComputableInPolyTime V (encProd encBits encBits) encBool := by
    have ha : ComputableInPolyTime (fun x : List Bool × List Bool => x.1.headD false)
        (encProd encBits encBits) encBool :=
      (ComputableInPolyTime.headD false).comp (ComputableInPolyTime.fst _ _)
    have hr : ComputableInPolyTime (fun x : List Bool × List Bool => x.2)
        (encProd encBits encBits) encBits := ComputableInPolyTime.snd _ _
    have hb0 := ComputableInPolyTime.bitsGetDWithInput hr (.const 0) false
    have hb1 := ComputableInPolyTime.bitsGetDWithInput hr (.const 1) false
    have hor := ComputableInPolyTime.bool_or.comp (hb0.prod hb1)
    have hand := ComputableInPolyTime.bool_and.comp (hb0.prod hb1)
    exact (ha.ite' hor hand).of_enc_eq fun ⟨_, _⟩ => rfl
  have hsol : Q.SolvesWithBoundedError encBits 2 V := by
    intro a
    constructor
    · intro ha
      have hhead : a.headD false = true := ha
      rw [BoundedErrorAt, Polynomial.eval_ofNat]
      have hcard :
          (Finset.univ.filter fun r : Fin 2 → Bool => V (a, List.ofFn r) = true).card = 3 := by
        have heq : (Finset.univ.filter fun r : Fin 2 → Bool => V (a, List.ofFn r) = true) =
            (Finset.univ.filter fun r : Fin 2 → Bool => (r 0 || r 1) = true) := by
          refine Finset.filter_congr fun r _ => ?_
          dsimp only [V]
          rw [hhead]
          simp
        rw [heq]
        decide
      rw [hcard]
      decide
    · intro ha
      have ha' : a = [] := ha
      subst ha'
      rw [BoundedErrorAt, Polynomial.eval_ofNat]
      have hcard :
          (Finset.univ.filter fun r : Fin 2 → Bool => V ([], List.ofFn r) = false).card = 3 := by
        have heq : (Finset.univ.filter fun r : Fin 2 → Bool => V ([], List.ofFn r) = false) =
            (Finset.univ.filter fun r : Fin 2 → Bool => (r 0 && r 1) = false) := by
          refine Finset.filter_congr fun r _ => ?_
          simp [V]
        rw [heq]
        decide
      rw [hcard]
      decide
  exact ⟨computableInPolyTime_expanderWalkMajority hV _ _, hsol.expanderWalk q,
    mem_PromiseBPP_iff_exists_additiveRandomness.1 ⟨2, V, hV, hsol⟩⟩

/-- Direct client witnesses for `RP` and `BPP` decision-problem characterizations on the trivial
language `{w | w.headD false = true}`. -/
example :
    let A : Set (List Bool) := {w | w.headD false = true}
    (∃ (p : Polynomial ℕ) (C : ℕ), ∀ q : Polynomial ℕ, ∃ W : List Bool × List Bool → Bool,
      ComputableInPolyTime W (encProd encBits encBits) encBool ∧
        DecidesWithOneSidedErrorExponent encBits q (p + Polynomial.C C * q) W A) ∧
    (∃ (p : Polynomial ℕ) (C : ℕ), ∀ q : Polynomial ℕ, ∃ W : List Bool × List Bool → Bool,
      ComputableInPolyTime W (encProd encBits encBits) encBool ∧
        DecidesWithErrorExponent encBits q (p + Polynomial.C C * q) W A) := by
  intro A
  let V : List Bool × List Bool → Bool := fun x => x.1.headD false
  have hV : ComputableInPolyTime V (encProd encBits encBits) encBool :=
    (ComputableInPolyTime.headD false).comp (ComputableInPolyTime.fst _ _)
  have hRP : A ∈ RP encBits := by
    refine ⟨0, V, hV, fun a => ⟨fun ha => ?_, fun ha _ => Bool.eq_false_iff.2 ha⟩⟩
    have hhead : a.headD false = true := ha
    rw [acceptCount, Polynomial.eval_zero, Finset.filter_true_of_mem fun _ _ => hhead]
    decide
  have hBPP : A ∈ BPP encBits := by
    refine ⟨0, V, hV, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
    · have hhead : a.headD false = true := ha
      rw [BoundedErrorAt, Polynomial.eval_zero, Finset.filter_true_of_mem fun _ _ => hhead]
      decide
    · rw [BoundedErrorAt, Polynomial.eval_zero,
        Finset.filter_true_of_mem fun _ _ => Bool.eq_false_iff.2 ha]
      decide
  exact ⟨mem_RP_iff_exists_additiveRandomness.1 hRP,
    mem_BPP_iff_exists_additiveRandomness.1 hBPP⟩

end CslibFrontierTests.Computability.Complexity.Classes.BPP.ExpanderAmplification
