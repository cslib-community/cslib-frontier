/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Algorithms.Recursion.StackRecursionTree
import CslibFrontier.Computability.GenericRAM.Native.StackRecursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives

/-!
# Depth-first stack recursion and recursion-tree derivation tests

Concrete fuel boundary checks (`29`, off-by-one `28`, extra `100`), polynomial-time scheme
instantiation (`halving`), and `exists_eval_of_counted` / `value_of_run_eq_some` (`tree`).
-/

namespace CslibFrontierTests.StackRecursion

open Cslib.Algorithms.StackRecursion Turing.MultiTapeTM

private def halving : Scheme ℕ (ℕ × ℕ) ℕ where
  isLeaf x := decide (x < 2)
  leaf _ := 1
  start _ := (0, 0)
  next x a := if a.1 < 2 then some (x / 2) else none
  absorb _ a y := (a.1 + 1, a.2 + y)
  finish _ a := a.2

private def tree : Scheme (ℕ × ℕ) (ℕ × ℕ) (ℕ × ℕ) where
  isLeaf x := x.2 == 0
  leaf x := (x.1, 1)
  start _ := (0, 0)
  next x a := if a.1 < 2 then some (x.1 + 1, x.2 - 1) else none
  absorb _ a y := (a.1 + 1, a.2 + y.2)
  finish x a := (x.1, a.2)

-- Exact fuel (`29`), off-by-one (`28`), extra fuel (`100`), and `recursionBound = 15`.
example :
    halving.run (fun _ : Unit => 29) (fun _ => 8) () = some 8 ∧
    halving.run (fun _ : Unit => 28) (fun _ => 8) () = some 4 ∧
    halving.run (fun _ : Unit => 100) (fun _ => 8) () = some 8 ∧
    Nat.recursionBound (fun _ => 2) 3 0 = 15 ∧
    tree.run (fun _ : Unit => 29) (fun _ => (0, 3)) () = some (0, 8) ∧
    tree.run (fun _ : Unit => 28) (fun _ => (0, 3)) () = some (1, 4) := by
  decide

-- Non-vacuous `Scheme.PolyTime` witness in binary.
example : halving.PolyTime encNat (encProd encNat encNat) encNat where
  isLeaf := ComputableInPolyTime.binary_lt' ComputableInPolyTime.id'
    (ComputableInPolyTime.const 2)
  start := ComputableInPolyTime.const (0, 0)
  next := by
    have hk : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.1)
        (encProd encNat (encProd encNat encNat)) encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _)
    have hhalf : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.1 / 2)
        (encProd encNat (encProd encNat encNat)) encNat :=
      (ComputableInPolyTime.binary_shiftRight' (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.const 1)).of_enc_eq fun p => by
          rw [Nat.shiftRight_eq_div_pow, pow_one]
    refine (ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hk
      (ComputableInPolyTime.const 2)) ((ComputableInPolyTime.optionSome encNat).comp hhalf)
      (ComputableInPolyTime.const Option.none)).of_enc_eq fun p => ?_
    by_cases h : p.2.1 < 2
    · have h' : p.2.1 ≤ 1 := by omega
      simp [halving, h, h']
    · have h' : ¬p.2.1 ≤ 1 := by omega
      simp [halving, h, h']
  absorb := by
    have hk : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × ℕ => p.1.2.1)
        (encProd (encProd encNat (encProd encNat encNat)) encNat) encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp
        ((ComputableInPolyTime.snd encNat _).comp (ComputableInPolyTime.fst _ _))
    have hs : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × ℕ => p.1.2.2)
        (encProd (encProd encNat (encProd encNat encNat)) encNat) encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp
        ((ComputableInPolyTime.snd encNat _).comp (ComputableInPolyTime.fst _ _))
    exact (ComputableInPolyTime.binary_add.comp (hk.prod (ComputableInPolyTime.const 1))).prod
      (ComputableInPolyTime.binary_add.comp (hs.prod (ComputableInPolyTime.snd _ _)))
  finish := (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _)

private def treeInv (k : ℕ) : Invariant (ℕ × ℕ) (ℕ × ℕ) (ℕ × ℕ) :=
  ⟨fun x => x.1 + x.2 = k, fun _ _ => True, fun y => y.1 = 0 → y.2 = 2 ^ k⟩

-- Non-vacuous `exists_eval_of_counted` and `value_of_run_eq_some` witness for any fuel.
example {k f y : ℕ}
    (hrun : tree.run (fun _ : Unit => f) (fun _ => (0, k)) () = some (0, y)) : y = 2 ^ k := by
  have hev : ∃ n h, tree.Eval (treeInv k) (0, k) (0, 2 ^ k) n h ∧
      n ≤ Nat.recursionBound (fun _ => 2) k 0 ∧ h ≤ k := by
    have := Scheme.exists_eval_of_counted (R := tree) (I := treeInv k) (fun x => x.2) (fun x => x.1)
      (fun x => (x.1, 2 ^ x.2)) (fun _ => 2) k
      (fun x _ hl => by simp only [tree, beq_iff_eq] at hl ⊢; rw [hl, pow_zero])
      (fun x hx hl => by
        simp only [tree, beq_eq_false_iff_ne, ne_eq] at hl
        simp only [treeInv] at hx
        refine ⟨by omega, 2, fun c => (c, c * 2 ^ (x.2 - 1)), fun _ => (x.1 + 1, x.2 - 1), le_rfl,
          by simp [tree], fun c hc => by simp [tree]; omega, by simp [tree], fun c hc => ?_,
          fun c hc =>
            ⟨trivial, by simp only [treeInv]; omega, show x.2 - 1 < x.2 by omega, rfl⟩, ?_⟩
        · simp only [tree, Prod.mk.injEq, true_and]; ring
        · simp only [tree, Prod.mk.injEq, true_and]
          rw [show x.2 = x.2 - 1 + 1 by omega, pow_succ]
          simp only [Nat.add_sub_cancel]; ring)
      (fun x hx h0 => by simp only [treeInv] at hx; simp only at h0 ⊢; rw [show x.2 = k by omega])
      (0, k) (by simp [treeInv]) (by simp)
    simpa using this
  obtain ⟨_, _, he, -, -⟩ := hev
  exact Scheme.value_of_run_eq_some (fuel := fun _ : Unit => f) (root := fun _ => (0, k))
    (a := ()) he hrun rfl

end CslibFrontierTests.StackRecursion
