/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

import CslibFrontier.Computability.Catalytic.VertexEqualityWithCalls
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Primitives

/-!
# The catalytic vertex test with endpoints from the primitives of an instance

A counter program with calls compares the rewards of the vertices `0` and `1` of an instance of a
paired time-layer family by the catalytic vertex test (`Cslib.Catalytic.vertexEqBody`). Its
endpoints are values of the reward primitive (`PairedTimeLayerFamily.rewardPrim`), and
`Cslib.Catalytic.vertexEqBody_computableInLogSpace` gives logarithmic space.
-/

namespace CslibFrontierTests.CatalyticVertexEqualityWithCalls

open Turing MultiTapeTM ComputableInSpaceWithOutput CounterProgram WithCalls Cslib.Catalytic
  Cslib.Complexity PairedTimeLayerFamily

variable {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc)

/-- The procedure numbers of the test and its global registers from `0` on. -/
private def ix : VertexEqIndex := ⟨4, 1, 2, 3, 0⟩

/-- The vertex test (procedure `0`), its passes and key test, and the endpoints: the rewards of
the vertices `u` and `u + 1`. -/
private noncomputable def prog : WithCalls where
  procs := [vertexEqBody ix, sweepBody ix.stage₁, sweepBody ix.stage₂, keyBody 4 3,
    primVisitBody 0 0 [.reg 0] [.add (.reg 0) (.const 1)]]
  prims := [F.rewardPrim]

private theorem endpoint_lt (z : List ℕ × α) (args : List Expr) (s : ℕ) :
    primEndpoint (prog F) (encListsInput enc z) 0 args 0 s < 2 ^ 1 := by
  simp only [primEndpoint, WithCalls.prim, prog, List.getD_cons_zero, Prim.ofEnc_f]
  exact Bool.toNat_lt _

example : ComputableInLogSpace (fun z : List ℕ × α =>
    if (F.acceptBool z.2 0).toNat = (F.acceptBool z.2 1).toNat then 1 else 0)
    (encListsInput enc) encNat := by
  have h := vertexEqBody_computableInLogSpace (encA := encListsInput enc) (prog F) 0 ix rfl rfl
    rfl rfl rfl (by simpa [prog] using F.rewardPrim_inSpace) (S := fun _ => 1)
    (n := fun _ => 1) (u := fun _ => 0) ⟨1, fun _ => by dsimp only; omega⟩ (budget_const 1)
    (fun _ => le_rfl) (budget_const 0) (fun _ => by norm_num) (fun z => endpoint_lt F z _ _)
    (fun z => endpoint_lt F z _ _)
  simp only [primEndpoint, WithCalls.prim, prog, List.getD_cons_zero, Prim.ofEnc_f] at h
  simpa using h

end CslibFrontierTests.CatalyticVertexEqualityWithCalls
