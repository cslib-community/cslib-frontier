/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.SymmetricCircuit.Basic
import Mathlib.Data.Finset.Card

/-!
# Tests for Symmetric Circuits Basic

Concrete witnesses constructing a symmetric relational threshold circuit on `Fin 5` whose leaf
gates test all ordered vertex pairs for equality and whose output gate is an unbounded-fan-in OR,
verifying nontrivial automorphisms, `IsSymmetric`, stabilizer index bounds, and `Alt`-support
membership (`mem_altSupport_of_op_eq`).
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.SymmetricCircuit.Basic

open Cslib.Circuits.Boolean.SymmetricCircuit
open FirstOrder

/-- Concrete 26-gate symmetric circuit on `Fin 5` over the empty language: `5 × 5` equality leaves
`eq u v` feeding into an OR output gate at index `25`. Verifies nontrivial swap automorphism,
`IsSymmetric`, stabilizer index bound `≤ 26`, and `Alt`-support membership/non-membership on
`{0, 1}` vs. `{0}`. -/
example :
    ∃ (C : RelCircuit Language.empty 5) (g01 g10 : Fin C.size),
      C.size = 26 ∧
      C.IsSymmetric ∧
      (∃ φ, C.IsAut (Equiv.swap (0 : Fin 5) 1) φ ∧ φ g01 = g10 ∧ g01 ≠ g10) ∧
      (C.autGateStabilizer g01).index ≤ 26 ∧
      C.IsAltSupport g01 {0, 1} ∧
      ¬ C.IsAltSupport g01 {0} := by
  let e : Fin (5 * 5 + 1) ≃ (Fin 5 × Fin 5) ⊕ Fin 1 :=
    (finSumFinEquiv (m := 5 * 5) (n := 1)).symm.trans
      (Equiv.sumCongr (finProdFinEquiv (m := 5) (n := 5)).symm (Equiv.refl (Fin 1)))
  let C : RelCircuit Language.empty 5 :=
    { size := 5 * 5 + 1
      op g := match e g with | .inl (u, v) => .eq u v | .inr _ => .or
      children g := match e g with
        | .inl _ => ∅
        | .inr _ => Finset.univ.filter fun h => (e h).isLeft
      rank g := match e g with | .inl _ => 0 | .inr _ => 1
      rank_lt g h hh := by
        cases hg : e g with
        | inl _ => simp [hg] at hh
        | inr _ =>
          simp only [hg, Finset.mem_filter, Finset.mem_univ, true_and] at hh
          cases hh' : e h with
          | inl _ => simp
          | inr _ => simp [hh'] at hh
      out := e.symm (.inr 0) }
  let lift (π : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin C.size) :=
    e.trans ((Equiv.sumCongr (Equiv.prodCongr π π) (Equiv.refl (Fin 1))).trans e.symm)
  have hAut (π : Equiv.Perm (Fin 5)) : C.IsAut π (lift π) := by
    refine ⟨fun g => ?_, fun g => ?_, by simp [C, lift]⟩
    · dsimp only [C, lift]
      cases hg : e g <;> simp [Equiv.apply_symm_apply, hg, GateOp.map]
    · dsimp only [C, lift]
      cases hg : e g with
      | inl _ => simp [Equiv.apply_symm_apply, hg]
      | inr _ =>
        ext x
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply, hg, Equiv.sumCongr_apply,
          Equiv.refl_apply, Sum.map_inr, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_map, Equiv.coe_toEmbedding]
        refine ⟨fun hx => ⟨(lift π).symm x, ?_, (lift π).apply_symm_apply x⟩, ?_⟩
        · dsimp only [lift]
          cases hxe : e x with
          | inl _ => simp [Equiv.apply_symm_apply, hxe]
          | inr _ => simp [hxe] at hx
        · rintro ⟨y, hy, rfl⟩
          cases hye : e y with
          | inl _ => simp [Equiv.apply_symm_apply]
          | inr _ => simp [hye] at hy
  have hSym : C.IsSymmetric := fun π => ⟨lift π, hAut π⟩
  let g01 : Fin C.size := e.symm (.inl (0, 1))
  let g10 : Fin C.size := e.symm (.inl (1, 0))
  refine ⟨C, g01, g10, rfl, hSym, ?_, C.autGateStabilizer_index_le_size hSym g01, ?_, ?_⟩
  · refine ⟨lift (Equiv.swap 0 1), hAut _, by simp [g01, g10, lift], fun h => ?_⟩
    have := congrArg e h
    simp [g01, g10] at this
  · intro π hπ
    rw [mem_altFixingSubgroup_iff] at hπ
    rw [C.mem_autGateStabilizer_iff]
    exact ⟨lift π, hAut π, by simp [g01, lift, hπ.1 0 (by simp), hπ.1 1 (by simp)]⟩
  · intro hS
    have hmem := C.mem_altSupport_of_op_eq hS (by decide) (by simp [C, g01] : C.op g01 = .eq 0 1)
    have : (1 : Fin 5) ∈ ({0} : Finset (Fin 5)) := hmem.2
    simp at this

end CslibFrontierTests.Computability.Circuit.Boolean.SymmetricCircuit.Basic
