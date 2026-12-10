/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.Decomposition
import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.LowerBound
import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.MassTransfer
import Mathlib.Tactic.NormNum

/-!
# Tests for `AC0ShortPointList` (LowerBound, Decomposition, TrilinearHardness, and MassTransfer)

Concrete checks exercising `goldreichTal` (explicit depth-1 circuit, `n = 8` cancellations, trailing
bits), `widthClosure` (`b = 0` boundary and CNF preservation), `trilinearSum`, `diffMult`,
`freeX`/`freeY`, and `cnfMass` (`b = 0` non-constant `⊤` boundary and exact `b = 1`
evaluation).
-/

set_option linter.privateModule false

namespace Cslib.Tests.Circuits.Boolean.AC0ShortPointList.LowerBound

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.AC0ShortPointList

-- Concrete depth-1, size-1 unbounded fan-in circuit computing `goldreichTal 4`:
-- since `4 / 4 = 1`, `goldreichTal 4 x = (x 2 && x 0 && x 1)`.
example :
    let C : Circuit Unbounded.signature 4 1 := Circuit.oneGate (.and 3) ![0, 1, 2]
    C.size = 1 ∧ C.depth = 1 ∧ C.Computes Unbounded.interpretation (single (goldreichTal 4)) := by
  intro C
  refine ⟨rfl, rfl, fun x => funext fun i => ?_⟩
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hx : ∀ y : BitString 4, C.eval Unbounded.interpretation y 0 = goldreichTal 4 y := by
    intro y
    rw [Circuit.eval_oneGate]
    revert y
    decide
  exact hx x

-- Concrete `n = 8` evaluation (`a = 2`) where two `1`-terms cancel mod 2.
example :
    goldreichTal 8 ![true, true, true, false, true, true, false, false] = false ∧
    goldreichTal 8 ![true, true, true, false, true, false, false, false] = true := by
  decide

example :
    [true, true, true, false] ∈ Language.ofSlices goldreichTal ∧
    [true, true, false, false] ∉ Language.ofSlices goldreichTal ∧
    Language.ofSlices goldreichTal ∉ AC0 :=
  ⟨by rw [Language.mem_ofSlices]; decide,
   by rw [Language.mem_ofSlices]; decide,
   goldreichTal_notMem_AC0⟩

end Cslib.Tests.Circuits.Boolean.AC0ShortPointList.LowerBound

namespace Cslib.Tests.Circuits.Boolean.AC0ShortPointList.Decomposition

open Cslib.BitString Cslib.Circuits.Boolean.AC0ShortPointList Cslib.Logic.PL Finset

-- On 2 bits, `{01, 10}` has width-1 closure equal to all of `{0, 1}²` (every single coordinate
-- takes both values), whereas its width-2 closure stays `{01, 10}`.
example :
    let a : BitString 2 := ![false, true]
    let b : BitString 2 := ![true, false]
    (![false, false] : BitString 2) ∈ widthClosure 1 {a, b} ∧
    (![false, false] : BitString 2) ∉ widthClosure 2 {a, b} := by
  intro a b
  constructor
  · rw [mem_widthClosure_iff]
    intro U hU
    by_cases h0 : (0 : Fin 2) ∈ U
    · refine ⟨a, mem_insert_self a {b}, fun i hi => ?_⟩
      have hi0 : i = 0 := by
        by_contra hne
        have : 2 ≤ #U := by
          have hsub : ({0, i} : Finset (Fin 2)) ⊆ U := insert_subset h0 (singleton_subset_iff.2 hi)
          have h2 : #({0, i} : Finset (Fin 2)) = 2 := card_pair (Ne.symm hne)
          exact h2.ge.trans (card_le_card hsub)
        omega
      subst hi0
      rfl
    · refine ⟨b, mem_insert_of_mem (mem_singleton_self b), fun i hi => ?_⟩
      match i with
      | ⟨0, _⟩ => exact absurd hi h0
      | ⟨1, _⟩ => rfl
  · rw [mem_widthClosure_iff]
    intro h
    obtain ⟨p, hp, hpeq⟩ := h univ (by decide)
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · have := hpeq 1 (mem_univ 1); revert this; decide
    · have := hpeq 0 (mem_univ 0); revert this; decide

-- Concrete `widthClosure_subset_of_cnf`: `H = (x₀ ∨ x₁)` (width 2) is preserved by
-- `widthClosure 2`.
example :
    let H : CNF (Fin 2) := [[(0, true), (1, true)]]
    ∀ x ∈ widthClosure 2 ({![true, false], ![false, true]} : Finset (BitString 2)),
      H.eval x = true := by
  intro H x hx
  exact widthClosure_subset_of_cnf (b := 2) (H := H)
    (fun c hc => by simp only [H, List.mem_singleton] at hc; subst hc; decide)
    (fun a ha => by
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> decide) hx

-- Concrete `b = 0` boundary: any nonempty point list has width-0 closure equal to all of
-- `BitString 2`, whereas `widthClosure 0 ∅ = ∅`.
example :
    widthClosure 0 (∅ : Finset (BitString 2)) = ∅ ∧
    (![false, false] : BitString 2) ∈ widthClosure 0 ({![true, true]} : Finset (BitString 2)) := by
  refine ⟨rfl, ?_⟩
  rw [mem_widthClosure_iff]
  intro U hU
  exact ⟨![true, true], mem_singleton_self _, fun i hi => by
    have : U = ∅ := card_eq_zero.1 (Nat.eq_zero_of_le_zero hU)
    simp [this] at hi⟩

end Cslib.Tests.Circuits.Boolean.AC0ShortPointList.Decomposition

namespace Cslib.Tests.Circuits.Boolean.AC0ShortPointList.TrilinearHardness

open Cslib.BitString Cslib.Circuits.Boolean.AC0ShortPointList Finset

-- Single active term `z_0 x_0 y_0 = 1`.
example : trilinearSum 2 ![true, false] ![true, false] ![true, false, false, false] = 1 := by decide

-- Cancellation mod 2: `z_1 (x_0 y_1 + x_1 y_0) = 1 + 1 = 0` in `ZMod 2`.
example : trilinearSum 2 ![true, true] ![true, true] ![false, true, false, false] = 0 := by decide

-- Nonzero cancellation-free evaluation on `a = 2`: `z_2 x_1 y_1 = 1`.
example : trilinearSum 2 ![false, true] ![false, true] ![false, false, true, false] = 1 := by decide

-- `goldreichTal` on `n = 8` (`a = 2`): evaluates `T_2` with both `true` and `false` witnesses,
-- and on `n = 5` (`a = 1`, trailing bit ignored).
example :
    goldreichTal 8 ![true, true, true, true, false, true, false, false] = false ∧
    goldreichTal 8 ![false, true, false, true, false, false, true, false] = true ∧
    goldreichTal 5 ![true, true, true, false, false] =
      goldreichTal 5 ![true, true, true, false, true] := by
  decide

-- Concrete difference multiplicity check: on `{0, 1, 3} ⊆ Fin 4`, shift `Δ = 1` hits `{0}` (1)
-- and shift `Δ = 2` hits `{1}` (1), while shift `Δ = 3` hits `{0}` (1).
example :
    let Jy : Finset (Fin 4) := {0, 1, 3}
    diffMult Jy 1 = 1 ∧ diffMult Jy 2 = 1 ∧ diffMult Jy 3 = 1 := by
  decide

-- Free-coordinate splitting `card_free_eq_add_freeX_freeY` on a concrete restriction of `Fin 4`.
example :
    let ρ : PartialAssignment (Fin (2 * 2)) := ![none, some true, none, none]
    #(freeX ρ) = 1 ∧ #(freeY ρ) = 2 ∧ #ρ.free = #(freeX ρ) + #(freeY ρ) := by
  intro ρ
  exact ⟨by decide, by decide, card_free_eq_add_freeX_freeY ρ⟩

end Cslib.Tests.Circuits.Boolean.AC0ShortPointList.TrilinearHardness

namespace Cslib.Tests.Circuits.Boolean.AC0ShortPointList.MassTransfer

open Cslib.BitString Cslib.Circuits.Boolean.AC0ShortPointList Cslib.Logic.PL

-- `b = 0` boundary: a non-constant indicator has empty width-0 CNF decomposition set and
-- therefore `cnfMass 0 = ⊤` (not junk `0`).
example : cnfMass 0 (fun x : BitString 1 => if x 0 then (1 : ℝ) else 0) = ⊤ := by
  refine top_le_iff.1 (le_cnfMass fun r c J hJ hf => ?_)
  have hconst (H : CNF (Fin 1)) (hH : ∀ cl ∈ H, cl.length ≤ 0) :
      cnfInd H (fun _ => true) = cnfInd H (fun _ => false) := by
    have heval : H.eval (fun _ => true) = H.eval (fun _ => false) := by
      cases H with
      | nil => rfl
      | cons cl rest =>
        have hcl : cl = [] :=
          List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (hH cl List.mem_cons_self))
        subst hcl
        simp [CNF.eval, Clause.eval]
    simp [cnfInd, heval]
  have h1 := hf (fun _ => true)
  have h0 := hf (fun _ => false)
  have hsum : (∑ i : Fin r, c i * cnfInd (J i) (fun _ => true)) =
      ∑ i : Fin r, c i * cnfInd (J i) (fun _ => false) :=
    Finset.sum_congr rfl fun i _ => by rw [hconst (J i) (hJ i)]
  rw [hsum, ← h0] at h1
  norm_num at h1

-- Exact `b = 1` evaluation: a single-literal indicator has `cnfMass 1 = 1`.
example : cnfMass 1 (fun x : BitString 1 => if x 0 then (1 : ℝ) else 0) = 1 := by
  let H : CNF (Fin 1) := [[(0, true)]]
  have hInd : (fun x : BitString 1 => if x 0 then (1 : ℝ) else 0) = cnfInd H := funext fun x => by
    simp [H, cnfInd, CNF.eval, Clause.eval, Literal.eval]
  refine le_antisymm ?_ ?_
  · rw [hInd]
    exact cnfMass_widthCNF_le_one fun cl hcl => by
      rw [List.mem_singleton.1 hcl]
      simp
  · refine le_cnfMass fun r c J _ hf => ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1 : ℝ) = ∑ i : Fin r, c i * cnfInd (J i) (fun _ => true) := by
      simpa using hf (fun _ => true)
    calc (1 : ℝ) = ∑ i : Fin r, c i * cnfInd (J i) (fun _ => true) := h1
      _ ≤ ∑ i : Fin r, |c i| := Finset.sum_le_sum fun i _ => by
          simp only [cnfInd]
          split_ifs
          · rw [mul_one]; exact le_abs_self _
          · rw [mul_zero]; exact abs_nonneg _

end Cslib.Tests.Circuits.Boolean.AC0ShortPointList.MassTransfer
