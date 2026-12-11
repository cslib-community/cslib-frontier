/-
Copyright (c) 2026 Samuel Schlesinger, Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.BooleanClone.Affine
import CslibFrontier.Logics.BooleanClone.ConstantsLattice
import CslibFrontier.Logics.BooleanClone.PostSeparation
import CslibFrontier.Logics.Polymorphism.BooleanClone

/-!
# Boolean clone classification and Post lattice separation tests

Consolidated positive/negative boundary and separation witnesses for Boolean clones, Schaefer
polymorphisms, and Post's lattice.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Merged.BooleanClone

namespace CslibFrontierTests.BooleanClone

open Cslib.Logic Cslib.Logic.BooleanClone Cslib.Logic.PL.CSP

private def naeArity (_ : Unit) : ℕ := 3

private def naeSem (_ : Unit) : List Bool → Bool
  | [x, y, z] => !((x == y) && (y == z))
  | _ => false

private theorem nae_missing : ¬ HasSchaeferPolymorphism naeArity naeSem := by
  unfold HasSchaeferPolymorphism HasPolymorphism IsPolymorphism relation naeArity
  simp only [Set.mem_ofPred_eq, not_or]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

-- This is a real language with both positive and negative tuples.
example : ![false, false, true] ∈ booleanRelation naeArity naeSem () := by
  change naeSem () [false, false, true] = true
  decide
example : ![false, false, false] ∉ booleanRelation naeArity naeSem () := by
  change ¬ naeSem () [false, false, false] = true
  decide

-- Boolean negation is allowed by the classification and preserves not-all-equal.
example : HasPolymorphism naeArity naeSem (fun a : Fin 1 → Bool => !(a 0)) := by
  unfold HasPolymorphism IsPolymorphism relation naeArity
  decide

-- The application does not restrict the arity to the binary/ternary proof cases.
example {n : ℕ} (hn : 0 < n) {f : (Fin n → Bool) → Bool}
    (hf : HasPolymorphism naeArity naeSem f) :
    ∃ i, f = (fun a => a i) ∨ f = (fun a => !(a i)) :=
  projection_or_negation_of_not_hasSchaeferPolymorphism naeArity naeSem nae_missing hn hf

-- Self-dual targets may have arbitrary coordinate types, not just finite CSP arities.
example {n : ℕ} (hn : 0 < n) {f : (Fin n → Bool) → Bool}
    (hf : HasPolymorphism naeArity naeSem f) :
    IsPolymorphism f {a : Bool → Bool | a false ≠ a true} := by
  apply isPolymorphism_selfDual_of_not_hasSchaeferPolymorphism
    naeArity naeSem nae_missing hn hf
  intro a ha
  change (!(a false)) ≠ (!(a true))
  cases h₀ : a false <;> cases h₁ : a true <;> simp_all

-- Constants are essentially unary, and each of the four generators is not.
example : EssentiallyUnary (fun _ : Fin 7 → Bool => false) := ⟨0, fun _ => false, fun _ => rfl⟩
example : ¬ EssentiallyUnary andOp := by
  unfold EssentiallyUnary
  decide
example : ¬ EssentiallyUnary orOp := by
  unfold EssentiallyUnary
  decide
example : ¬ EssentiallyUnary (Cslib.majority 3) := by
  unfold EssentiallyUnary
  decide
example : ¬ EssentiallyUnary (Cslib.parity 3) := by
  unfold EssentiallyUnary
  decide

private def allOperations : BooleanClone where
  operations n := {f | 0 < n}
  nullary := by ext f; simp
  projection i := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  comp _ hn _ _ _ _ := hn

-- A genuine clone inhabits the generator side.
example : andOp ∈ allOperations.operations 2 := by
  change 0 < 2
  decide
example :
    (∀ n, 0 < n → ∀ f ∈ allOperations.operations n, EssentiallyUnary f) ∨
      andOp ∈ allOperations.operations 2 ∨ orOp ∈ allOperations.operations 2 ∨
      Cslib.majority 3 ∈ allOperations.operations 3 ∨ Cslib.parity 3 ∈ allOperations.operations 3 :=
  allOperations.classification

-- Nullary relations do not require nullary operations. A positive-arity operation preserves
-- an empty nullary relation vacuously, including the unary constants.
private def emptyNullary : BooleanClone :=
  ofRelations (fun _ : Unit => 0) (fun _ => ∅)

example : (fun _ : Fin 1 → Bool => false) ∈ emptyNullary.operations 1 := by
  refine ⟨by decide, fun _ a ha => ?_⟩
  exact False.elim (ha 0)

example : (fun _ : Fin 0 → Bool => false) ∉ emptyNullary.operations 0 := by
  intro h
  exact (Nat.lt_irrefl 0 h.1)

-- The true nullary relation is preserved as well.
example : (fun a : Fin 1 → Bool => !(a 0)) ∈
    (ofRelations (fun _ : Unit => 0) (fun _ => Set.univ)).operations 1 :=
  ⟨by decide, fun _ _ _ => Set.mem_univ _⟩

end CslibFrontierTests.BooleanClone

end CslibFrontierTests.Merged.BooleanClone

namespace CslibFrontierTests.Merged.BooleanClonePostLattice

namespace CslibFrontierTests.BooleanClonePostLattice

open Cslib Cslib.Logic Cslib.Logic.BooleanClone

/-! ## `Basic`: duality and positive-arity extensionality -/

example : dualFun andOp = orOp := by
  funext a
  simp [dualFun, andOp, orOp]

example : dualFun (dualFun andOp) = andOp :=
  dualFun_dualFun andOp

example : dualClone (dualClone cloneP6) = cloneP6 :=
  BooleanClone.ext_pos fun {_} _ f ↦ by
    simp [dualClone, dualFun_dualFun]

/-! ## `Affine`: `evenParity4` and the affine clone bridge -/

-- Positive witness: parity of any arity `n` (including `n = 3` and `n = 0`) preserves
-- `evenParity4`.
example (n : ℕ) : IsPolymorphism (Cslib.parity n) evenParity4 :=
  (isPolymorphism_evenParity4_iff_isAffine (Cslib.parity n)).mpr (fun x y z ↦ by
    simp only [Cslib.parity, Cslib.parityOn_add, Bool.add_eq_xor])

-- Boundary case `n = 0`: `isPolymorphism_evenParity4_iff_isAffine` holds for nullary constants.
example : IsPolymorphism (fun _ : Fin 0 → Bool ↦ true) evenParity4 :=
  (isPolymorphism_evenParity4_iff_isAffine (fun _ : Fin 0 → Bool ↦ true)).mpr
    (BitString.isAffine_const (by decide) true)

-- Negative witness: binary conjunction is neither affine nor an `evenParity4` polymorphism.
example : ¬ IsPolymorphism andOp evenParity4 := by
  intro h
  have haff : BitString.IsAffine andOp :=
    (isPolymorphism_evenParity4_iff_isAffine andOp).mp h
  have h0 := haff ![false, false] ![true, false] ![false, true]
  have hsum : (![false, false] + ![true, false] + ![false, true] : Fin 2 → Bool) = ![true, true] :=
    by decide
  rw [hsum] at h0
  revert h0
  decide

-- Non-vacuous clone client: `cloneL1` satisfies the hypotheses of
-- `isPolymorphism_evenParity4_of_parity_clone` without needing a separate `0 < n` argument.
example {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : f ∈ cloneL1.operations n) :
    IsPolymorphism f evenParity4 := by
  refine isPolymorphism_evenParity4_of_parity_clone cloneL1 ?_ ?_ ?_ hf
  · change BitString.IsAffine (Cslib.parity 3)
    intro x y z
    simp only [Cslib.parity, Cslib.parityOn_add, Bool.add_eq_xor]
  · intro hor
    have h0 := hor ![false, false] ![true, false] ![false, true]
    have hsum : (![false, false] + ![true, false] + ![false, true] : Fin 2 → Bool) =
        ![true, true] := by decide
    rw [hsum] at h0
    revert h0
    decide
  · intro hmaj
    have h0 := hmaj ![false, false, false] ![true, false, false] ![false, true, false]
    have hsum : (![false, false, false] + ![true, false, false] + ![false, true, false] :
        Fin 3 → Bool) = ![true, true, false] := by decide
    rw [hsum] at h0
    revert h0
    decide

/-! ## `ConstantsLattice`: concrete classification, inclusions, and nullary exclusion -/

-- `cloneL1` contains both unary constants and is uniquely classified as
-- `ConstantsCloneClass.affine`.
example : ContainsConstants cloneL1 ∧
    cloneL1 = ConstantsCloneClass.affine.toClone ∧
    ∀ P : ConstantsCloneClass, cloneL1 = P.toClone → P = .affine := by
  have hconst : ContainsConstants cloneL1 :=
    ⟨BitString.isAffine_const (by decide) false, BitString.isAffine_const (by decide) true⟩
  have heq : cloneL1 = ConstantsCloneClass.affine.toClone :=
    BooleanClone.ext_pos fun {n} hn f ↦ by
      rw [constantsClone_mem_iff_invariants .affine hn f]
      have hn0 : n ≠ 0 := Nat.ne_of_gt hn
      simp [cloneL1, hn0, ConstantsCloneClass.Invariants]
  obtain ⟨P, hP, huniq⟩ := classify_containsConstants cloneL1 hconst
  have hPaff : P = .affine := (huniq .affine heq).symm
  exact ⟨hconst, heq, fun Q hQ ↦ (huniq Q hQ).trans hPaff⟩

-- Boundary case: self-dual monotone clone `cloneD2` omits the unary constants.
example : ¬ ContainsConstants cloneD2 := by
  rintro ⟨⟨_, hsd⟩, _⟩
  have h0 := hsd (fun _ ↦ false)
  revert h0
  decide

-- Nullary exclusion: even the top clone `ConstantsCloneClass.all.toClone` has no arity-0
-- operations.
example : (fun _ : Fin 0 → Bool ↦ false) ∉ ConstantsCloneClass.all.toClone.operations 0 := by
  rw [ConstantsCloneClass.all.toClone.nullary]
  exact Set.notMem_empty _

-- Distinctness and covering inclusions across the constants sublattice.
example : ConstantsCloneClass.trivial.toClone ≠ ConstantsCloneClass.affine.toClone :=
  fun h ↦ by cases constantsClone_injective h

example : andOp ∈ ConstantsCloneClass.monotone.toClone.operations 2 := by
  have hand : andOp ∈ ConstantsCloneClass.andClass.toClone.operations 2 :=
    (constantsClone_mem_iff_invariants .andClass (by decide) andOp).mpr
      (Or.inr ⟨Finset.univ, fun a ↦ by
        simp only [andOp, Finset.mem_univ, forall_true_left, Fin.forall_fin_two]
        cases ha0 : a 0 <;> cases ha1 : a 1 <;> simp⟩)
  obtain ⟨_, _, _, hand_mono, _, _, _, _⟩ := constantsClone_inclusions
  exact hand_mono 2 hand

/-! ## `PostSeparation`: upward/downward witnesses and semantic normal form -/

-- Downward witness: `cloneL1` contains none of `cloneD2`, `cloneF6Inf`, or `cloneF2Inf`.
example : ¬ ((∀ n, cloneD2.operations n ⊆ cloneL1.operations n) ∨
    (∀ n, cloneF6Inf.operations n ⊆ cloneL1.operations n) ∨
    (∀ n, cloneF2Inf.operations n ⊆ cloneL1.operations n)) :=
  (post_six_class_partition cloneL1).mp (Or.inl fun _ _ hf ↦ hf)

-- Upward witnesses: `cloneD2`, `cloneF6Inf`, and `cloneF2Inf` lie outside all three downward
-- clones.
example : ¬ ((∀ n, cloneD2.operations n ⊆ cloneL1.operations n) ∨
    (∀ n, cloneD2.operations n ⊆ cloneP6.operations n) ∨
    (∀ n, cloneD2.operations n ⊆ cloneS6.operations n)) :=
  fun h ↦ (post_six_class_partition cloneD2).mp h (Or.inl fun _ _ hf ↦ hf)

example : ¬ ((∀ n, cloneF6Inf.operations n ⊆ cloneL1.operations n) ∨
    (∀ n, cloneF6Inf.operations n ⊆ cloneP6.operations n) ∨
    (∀ n, cloneF6Inf.operations n ⊆ cloneS6.operations n)) :=
  fun h ↦ (post_six_class_partition cloneF6Inf).mp h (Or.inr (Or.inl fun _ _ hf ↦ hf))

example : ¬ ((∀ n, cloneF2Inf.operations n ⊆ cloneL1.operations n) ∨
    (∀ n, cloneF2Inf.operations n ⊆ cloneP6.operations n) ∨
    (∀ n, cloneF2Inf.operations n ⊆ cloneS6.operations n)) :=
  fun h ↦ (post_six_class_partition cloneF2Inf).mp h (Or.inr (Or.inr fun _ _ hf ↦ hf))

-- Semantic normal form for `cloneP6` on a positive witness and a negative witness (`orOp`).
example : (fun a : Fin 3 → Bool ↦ a 0 && a 2) ∈ cloneP6.operations 3 :=
  (mem_cloneP6_iff_conj (by decide) _).mpr
    (Or.inr ⟨{0, 2}, fun a ↦ by
      cases ha0 : a 0 <;> cases ha2 : a 2 <;> simp [ha0, ha2]⟩)

example : orOp ∉ cloneP6.operations 2 := by
  intro hor
  have h := hor ![true, false] ![false, true]
  revert h
  decide

-- Nullary exclusion on the boundary clones.
example : (fun _ : Fin 0 → Bool ↦ false) ∉ cloneL1.operations 0 := by
  rw [cloneL1.nullary]
  exact Set.notMem_empty _

end CslibFrontierTests.BooleanClonePostLattice

end CslibFrontierTests.Merged.BooleanClonePostLattice
