/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
public import Mathlib.Data.Nat.Log

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative

/-!
# Strict linear-time Boolean and natural-number primitives for `ComputableInDegree`

Reusable degree-`(1, 1)` primitives on Booleans and binary/unary natural numbers:

* `Turing.MultiTapeTM.ComputableInDegree.boolAnd`, `.boolOr`: Boolean connectives;
* `Turing.MultiTapeTM.ComputableInDegree.natSub` (re-exported from `Internal.BinaryComparison`):
  binary truncated subtraction in linear time;
* `Turing.MultiTapeTM.ComputableInDegree.natLog2Unary`: binary `Nat.log 2` in unary;
* `Turing.MultiTapeTM.ComputableInDegree.unaryToNat`, `.natToUnary_of_le`: unary/binary conversions.
-/

public section

namespace Turing.MultiTapeTM.ComputableInDegree

/-- Boolean conjunction of two linear-time predicates has degree `(1, 1)`. -/
theorem boolAnd {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInDegree f enc encBool 1 1)
    (hg : ComputableInDegree g enc encBool 1 1) :
    ComputableInDegree (fun a => f a && g a) enc encBool 1 1 :=
  ((ComputableInDegree.of_finite (encIn := encProd encBool encBool) (encMid := encBool)
    fun p : Bool × Bool => p.1 && p.2).comp (hf.prod hg)).mono (d' := 1) (e' := 1)
    (by decide) (by decide)

/-- Boolean disjunction of two linear-time predicates has degree `(1, 1)`. -/
theorem boolOr {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInDegree f enc encBool 1 1)
    (hg : ComputableInDegree g enc encBool 1 1) :
    ComputableInDegree (fun a => f a || g a) enc encBool 1 1 :=
  ((ComputableInDegree.of_finite (encIn := encProd encBool encBool) (encMid := encBool)
    fun p : Bool × Bool => p.1 || p.2).comp (hf.prod hg)).mono (d' := 1) (e' := 1)
    (by decide) (by decide)

private def dropFirstT : Transducer Bool Bool where
  q₀ := false
  step started b := if started then (true, [b]) else (true, [])
  final _ := []
  length_step_le s _ := by cases s <;> simp
  length_final_le _ := by simp

private theorem run_dropFirstT_true (w : List Bool) : dropFirstT.run true w = w := by
  induction w with
  | nil => rfl
  | cons a w ih => change [a] ++ dropFirstT.run true w = a :: w; rw [ih, List.singleton_append]

private theorem run_dropFirstT_false (w : List Bool) : dropFirstT.run false w = w.tail := by
  cases w with
  | nil => rfl
  | cons a w => change [] ++ dropFirstT.run true w = w; rw [List.nil_append, run_dropFirstT_true]

/-- Binary `Nat.log 2` in unary (`encNat → encUnary`) in strict linear time. -/
theorem natLog2Unary : ComputableInDegree (Nat.log 2) encNat encUnary 1 1 := by
  have hpred : ComputableInDegree (fun k : ℕ => k - 1) encUnary encUnary 1 1 :=
    ComputableInDegree.of_transducer dropFirstT fun k => by
      rw [encUnary_apply, encUnary_apply, show dropFirstT.q₀ = false from rfl, run_dropFirstT_false]
      cases k <;> simp [List.replicate_succ]
  have hsize : ComputableInDegree Nat.size encNat encUnary 1 1 :=
    ((ComputableInO.lengthUnary.comp_enc encNat).computableInDegree
      DegreeBounded.self DegreeBounded.self le_rfl).of_enc_eq fun n => by
      simp only [encUnary_apply, encNat_apply, Nat.size_eq_bits_len]
  refine ((hpred.comp hsize).mono).of_enc_eq (g := Nat.log 2) fun n => ?_
  congr 1
  dsimp only [Function.comp_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hle : n.size ≤ Nat.log 2 n + 1 :=
      Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) n)
    have hge : Nat.log 2 n < n.size := Nat.lt_size.mpr (Nat.pow_log_le_self 2 hn.ne')
    omega

/-- Unary-to-binary conversion (`encUnary → encNat`) in strict linear time. -/
theorem unaryToNat : ComputableInDegree (fun n : ℕ => n) encUnary encNat 1 1 := by
  have hlen : ComputableInDegree (fun l : List Bool => l.length) encBits encNat 1 1 :=
    ComputableInO.lengthNat.computableInDegree DegreeBounded.self DegreeBounded.self le_rfl
  exact (hlen.of_encIn_eq (fun n : ℕ => List.replicate n true) fun _ => rfl).of_enc_eq fun n => by
    simp

/-- Converting a binary natural number `f a` to unary in strict linear time whenever `f a` is
linearly bounded by `|(encIn a)|`. -/
theorem natToUnary_of_le {α : Type*} {encIn : α ↪ List Bool} {f : α → ℕ} {C : ℕ}
    (hf : ComputableInDegree f encIn encNat 1 1)
    (hle : ∀ a, f a ≤ C * (encIn a).length + C) :
    ComputableInDegree f encIn encUnary 1 1 := by
  have hcomp := ComputableInO.natToUnary.comp hf.inO_one
  have hbound : DegreeBounded (fun a => (encIn a).length)
      (fun a => (encIn a).length + f a) 1 :=
    ⟨C + 1, fun a => by have h1 := hle a; simp only [pow_one]; nlinarith⟩
  exact hcomp.computableInDegree hbound hbound le_rfl

end Turing.MultiTapeTM.ComputableInDegree
