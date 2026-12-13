/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.Product.Reindex

/-!
# Sampling independent programs over a finite type

This module provides `sampleEach`, which runs an independent probabilistic program for each element
of a finite type, generalizing `OracleComp.pi` which runs over `Fin m`.
-/

public section

open Cslib Cslib.Probability

namespace Cslib.ProbComp

/-- Run one program for each element of a finite type, independently. -/
noncomputable def sampleEach {ι β : Type} [Fintype ι] (programs : ι → ProbComp β) :
    ProbComp (ι → β) :=
  (fun x i => x (Fintype.equivFin ι i)) <$>
    OracleComp.pi fun k => programs ((Fintype.equivFin ι).symm k)

/-- The programs run by `sampleEach` are independent. -/
theorem eval_sampleEach {ι β : Type} [Fintype ι] [Finite β] (programs : ι → ProbComp β) :
    eval (sampleEach programs) = PMF.pi fun i => eval (programs i) := by
  rw [sampleEach, eval_map, eval_pi]
  have h := PMF.pi_map_piCongrLeft_symm
    (fun k => eval (programs ((Fintype.equivFin ι).symm k))) (Fintype.equivFin ι)
  simp only [Equiv.symm_apply_apply] at h
  rw [← h]
  rfl

/-- A tuple is in the support of `sampleEach programs` if and only if each coordinate value is in
the support of its coordinate program (without assuming finiteness of `β`). -/
theorem mem_support_sampleEach_iff {ι β : Type} [Fintype ι] (programs : ι → ProbComp β)
    (f : ι → β) :
    f ∈ (eval (sampleEach programs)).support ↔
      ∀ i, f i ∈ (eval (programs i)).support := by
  simp only [sampleEach, eval_map, PMF.mem_support_map_iff, mem_support_pi_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    simpa only [Equiv.symm_apply_apply] using hx (Fintype.equivFin ι i)
  · intro hf
    refine ⟨fun k => f ((Fintype.equivFin ι).symm k), fun k => hf _, ?_⟩
    funext i
    simp

/-- Evaluating `sampleEach` on pure coordinate programs yields `PMF.pure`. -/
@[simp] theorem eval_sampleEach_pure {ι β : Type} [Fintype ι] (f : ι → β) :
    eval (sampleEach fun i => (pure (f i) : ProbComp β)) = PMF.pure f := by
  simp only [sampleEach, eval_map, eval_pi_pure, PMF.pure_map]
  exact congrArg PMF.pure (funext fun i => by simp)

end Cslib.ProbComp
