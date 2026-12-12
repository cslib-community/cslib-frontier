/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Ordered.Basic
public import Mathlib.Data.Nat.Digits.Defs
import CslibFrontier.Foundations.Data.Nat.Radix
import CslibFrontier.Logics.FirstOrder.Ordered.Radix.Arithmetic
import CslibFrontier.Logics.FirstOrder.Ordered.Radix.Multiplication
import CslibFrontier.Tactic.FirstOrder

/-!
# Native conversion between scalar and word-valued radices

The input base is itself a fixed-length word, so it can represent the cardinality of the
source universe. Input scalars are evaluated least-significant-first by exact Horner equations.
They need not be smaller than that base; base one therefore also evaluates fixed scalar sums.

## Main definitions

* `Cslib.Logic.FO.Ordered.Radix.convert`: evaluate scalar digits in a word-valued input base.

## Main results

* `Cslib.Logic.FO.Ordered.Radix.realize_convert`: exact value semantics, including base one.

## References

* [N. Immerman, *Descriptive Complexity*][Immerman1999], Exercise 1.33(3): the application to
  lexicographic tuple ranks.
-/

public section

namespace Cslib.Logic.FO.Ordered.Radix

open FirstOrder Language Structure

/-- Evaluate a fixed scalar sequence in a word-valued base, using exact Horner arithmetic. -/
noncomputable def convert (L : Language) {α : Type*} {d m k : ℕ}
    (B : (language L).Term α) (N : Fin m → (language L).Term α)
    (x : Fin k → (language L).Term α) (z : Fin d → (language L).Term α) :
    (language L).Formula α := digits L B N ⊓ digits L B z ⊓
  Formula.iExs ((Fin (k + 1) ⊕ Fin 2 × Fin k) × Fin d)
    ((Formula.iInf fun j : Fin d =>
        (Term.var (.inr (.inl 0, j))).equal ((z j).relabel Sum.inl)) ⊓
     (Formula.iInf fun j : Fin d =>
        (Term.var (.inr (.inl (Fin.last k), j))).equal (zero L)) ⊓
     Formula.iInf fun i : Fin k =>
       decode L (B.relabel Sum.inl) ((x i).relabel Sum.inl)
         (fun j => .var (.inr (.inr (0, i), j))) ⊓
       multiply L (B.relabel Sum.inl) (fun j => .var (.inr (.inl i.succ, j)))
         (fun j => (N j).relabel Sum.inl) (fun j => .var (.inr (.inr (1, i), j))) ⊓
       affine L (B.relabel Sum.inl) (one L)
         (fun j => .var (.inr (.inr (1, i), j)))
         (fun j => .var (.inr (.inr (0, i), j)))
         (fun j => .var (.inr (.inl i.castSucc, j))))

variable {L : Language} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)] {α : Type*}

/-- When `1 < B`, `B ^ 3` fits in the universe and the word `N` is nonzero, `convert L B N x z`
holds exactly when `N` and `z` are radix-`B` words and the digits `x`, read in base `N`, have the
value of `z`. -/
@[fo_realize]
theorem realize_convert {d m k : ℕ} (B : (language L).Term α)
    (N : Fin m → (language L).Term α) (x : Fin k → (language L).Term α)
    (z : Fin d → (language L).Term α) (v : α → Fin n)
    (hB : 1 < (B.realize v).val) (hBn : (B.realize v).val ^ 3 < n)
    (hN : 1 ≤ Nat.ofDigits (B.realize v).val (List.ofFn fun i => ((N i).realize v).val)) :
    (convert L B N x z).Realize v ↔
      (∀ i, ((N i).realize v).val < (B.realize v).val) ∧
      (∀ i, ((z i).realize v).val < (B.realize v).val) ∧
      Nat.ofDigits
          (Nat.ofDigits (B.realize v).val (List.ofFn fun i => ((N i).realize v).val))
          (List.ofFn fun i => ((x i).realize v).val) =
        Nat.ofDigits (B.realize v).val (List.ofFn fun i => ((z i).realize v).val) := by
  have ha (w : ((Fin (k + 1) ⊕ Fin 2 × Fin k) × Fin d) → Fin n) b' x' y' z' :=
    realize_affine (d := d) (B.relabel Sum.inl) b' x' y' z' (Sum.elim v w)
      (by simpa [Function.comp_def] using hB) (by simpa [Function.comp_def] using hBn)
  have hm (w : ((Fin (k + 1) ⊕ Fin 2 × Fin k) × Fin d) → Fin n) x' y' z' :=
    realize_multiply (d := d) (m := m) (B.relabel Sum.inl) x' y' z' (Sum.elim v w)
      (by simpa [Function.comp_def] using hB) (by simpa [Function.comp_def] using hBn)
  have hd (w : ((Fin (k + 1) ⊕ Fin 2 × Fin k) × Fin d) → Fin n) x' z' :=
    realize_decode (d := d) (B.relabel Sum.inl) x' z' (Sum.elim v w)
      (by simpa [Function.comp_def] using Nat.le_of_lt hB)
  fo_simp [convert, ha, hm, hd, Fin.ext_iff, Nat.one_mul, and_assoc]
  constructor
  · rintro ⟨hNdigits, hz, w, hw0, hwe, hs⟩
    refine ⟨hNdigits, hz, ofDigits_eq_of_horner (B := (B.realize v).val)
      (R := fun i j => w (.inl i, j)) hw0 hwe fun i => ?_⟩
    rcases hs i with ⟨_, hdi, _, _, _, hmi, _, _, _, _, hai⟩
    rw [hdi, ← hmi] at hai
    simpa only [Nat.add_comm, Nat.mul_comm] using hai.symm
  · rintro ⟨hNdigits, hz, he⟩
    let A := Nat.ofDigits (B.realize v).val (List.ofFn fun i => ((N i).realize v).val)
    let V := Nat.ofDigits A (List.ofFn fun i => ((x i).realize v).val)
    have hV : V < (B.realize v).val ^ d := by
      simpa only [V, A, he] using Nat.ofDigits_ofFn_lt _ hz
    obtain ⟨q, hq0, hqe, hqb, hqs⟩ := Nat.exists_radix_quotients hN
      (fun i => ((x i).realize v).val)
    choose R hR hRv using fun i : Fin (k + 1) =>
      exists_word (B.realize v) (lt_of_le_of_lt (hqb i) hV)
    have hdigit (i : Fin k) : ((x i).realize v).val ≤ V ∧ q i.succ * A ≤ V := by
      have hbound : ((x i).realize v).val + A * q i.succ ≤ V :=
        (hqs i).symm.le.trans (hqb i.castSucc)
      exact ⟨(Nat.le_add_right _ _).trans hbound,
        (Nat.mul_comm _ _).le.trans ((Nat.le_add_left _ _).trans hbound)⟩
    choose D hD hDv using fun i => exists_word (B.realize v) (lt_of_le_of_lt (hdigit i).1 hV)
    choose T hT hTv using fun i => exists_word (B.realize v) (lt_of_le_of_lt (hdigit i).2 hV)
    let w : ((Fin (k + 1) ⊕ Fin 2 × Fin k) × Fin d) → Fin n := fun p =>
      Sum.elim (fun i => R i p.2) (fun i => (![D i.2, T i.2] i.1) p.2) p.1
    refine ⟨hNdigits, hz, w,
      word_val_eq_of_ofDigits_eq (hR 0) hz ((hRv 0).trans (hq0 ▸ he)),
      word_val_eq_zero_of_ofDigits_eq_zero (hR _) ((hRv _).trans hqe), ?_⟩
    intro i
    dsimp [w]
    refine ⟨hD i, hDv i, hR i.succ, hNdigits, hT i, ?_, Nat.le_of_lt hB,
      hT i, hD i, hR i.castSucc, ?_⟩
    · rw [hRv, hTv]
    · rw [hTv, hDv, hRv, hqs i]
      change q i.succ * A + ((x i).realize v).val = ((x i).realize v).val + A * q i.succ
      ac_rfl

end Cslib.Logic.FO.Ordered.Radix
