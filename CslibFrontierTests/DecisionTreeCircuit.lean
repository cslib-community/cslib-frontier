/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.DecisionTree.Circuit

/-! Adaptive table factorization with repeated labels, vector outputs, and empty dimensions. -/

set_option linter.privateModule false

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

private def adaptiveTree : DecisionTree (Fin 3) Bool :=
  .node 0 (.node 1 (.leaf false) (.leaf true))
    (.node 2 (.node 1 (.leaf true) (.leaf false)) (.leaf true))

private def queryAddress (i : Fin 3) (x : BitString 3) : BitString 1 :=
  fun _ => x i

private def leafOutput (b : Bool) (x : BitString 3) (j : Fin 2) : Bool :=
  x (if b then j.castSucc else j.succ)

/-- The second address depends on the first reply. Label `1` occurs twice, so four structural
nodes require only three table calls; both output bits are decoded together. -/
example :
    ∃ (batch : BitString 3 → BitString 3) (decode : BitString 6 → BitString 2),
      complexity interpretation batch = 0 ∧ complexity interpretation decode ≤ 32 ∧
      ∀ (F : BooleanFunction 1) (x : BitString 3),
        decode (Fin.append x (directProduct F 3 (batch x))) =
          fun j => x (if (if F (fun _ => x 0) then
            if F (fun _ => x 2) then true else !(F (fun _ => x 1))
            else F (fun _ => x 1)) then j.castSucc else j.succ) := by
  have h := adaptiveTree.exists_tableFactorization queryAddress leafOutput
    (A := 0) (B := 0)
    (fun i _ => (complexity_wiring (I := interpretation) (fun _ : Fin 1 => i)).le)
    (fun b j => (complexity_wiring (I := interpretation)
      (fun _ : Fin 1 => if b then j.castSucc else j.succ)).le)
  have hcard : adaptiveTree.allQueries.card = 3 := by decide
  rw [hcard] at h
  obtain ⟨batch, decode, hb, hd, he⟩ := h
  refine ⟨batch, decode, Nat.eq_zero_of_le_zero (by simpa using hb), ?_, ?_⟩
  · simpa [adaptiveTree, DecisionTree.leafCount, DecisionTree.nodeCount] using hd
  · intro F x
    rw [he]
    funext j
    change x (if (bif F (fun _ => x 0) then
        (bif F (fun _ => x 2) then true else
          (bif F (fun _ => x 1) then false else true))
        else (bif F (fun _ => x 1) then true else false)) then j.castSucc else j.succ) = _
    cases F (fun _ => x 0) <;>
      cases F (fun _ => x 1) <;>
      cases F (fun _ => x 2) <;> rfl

/-- A leaf with zero-width output needs neither queries nor gates, even with zero-width input
and zero-width table addresses. -/
example :
    ∃ (batch : BitString 0 → BitString 0) (decode : BitString 0 → BitString 0),
      complexity interpretation batch = 0 ∧ complexity interpretation decode = 0 := by
  obtain ⟨batch, decode, hb, hd, _⟩ :=
    (DecisionTree.leaf () : DecisionTree Empty Unit).exists_tableFactorization
      (n := 0) (L := 0) (p := 0) (A := 0) (B := 0)
      (fun i => i.elim) (fun _ _ => Fin.elim0)
      (fun i => i.elim) (fun _ j => j.elim0)
  exact ⟨batch, decode, Nat.eq_zero_of_le_zero hb, Nat.eq_zero_of_le_zero hd⟩
