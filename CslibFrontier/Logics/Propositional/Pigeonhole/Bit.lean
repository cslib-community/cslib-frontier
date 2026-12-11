/-
Copyright (c) 2026 Josh Liebow-Feeser, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Data.Fintype.BigOperators

/-!
# The bit pigeonhole formula

The **bit pigeonhole formula** (`Cslib.Logic.PL.CNF.bitPigeonhole m ℓ`) has `ℓ` variables
`(i, t)` for every pigeon `i : Fin m`: the bits of the address of its hole among the `2 ^ ℓ`
holes. For all pigeons `i < i'` and every address `a : Fin ℓ → Bool`, a **collision clause**
(`Cslib.Logic.PL.CNF.bitHoleClause`) says that `i` and `i'` do not both have the address `a`.
Every bit string names a hole, so there are no pigeon clauses. This is the formula `BPHP` of
Definition 3.1 of the ECCC preprint TR26-316
[AlekseevGryaznovItsyksonPitassiRobereTzameret2026]. The report takes `m > 2 ^ ℓ` and has the
clause of an unordered pair of pigeons once for each order; here each pair `i < i'` occurs once,
and `m` is arbitrary.

## Main definitions

* `Cslib.Logic.PL.CNF.bitHoleClause`: the collision clause of two pigeons and an address.
* `Cslib.Logic.PL.CNF.bitPigeonhole`: the bit pigeonhole formula.

## Main results

* `Cslib.Logic.PL.CNF.eval_bitPigeonhole_eq_true_iff`: an assignment satisfies the formula exactly
  when different pigeons have different addresses.
* `Cslib.Logic.PL.CNF.satisfiable_bitPigeonhole_iff`: the formula is satisfiable exactly when
  `m ≤ 2 ^ ℓ`.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard instances for
  strong semantic proof systems: CNFs for depth-four PC and deep instances for
  AC⁰[2]-Frege*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026]
-/

public section

namespace Cslib.Logic.PL.CNF

variable {m ℓ : ℕ}

/-- The **collision clause** of the pigeons `i`, `i'` and the address `a`: some bit of the address
of `i` or of `i'` differs from `a`. -/
@[expose] def bitHoleClause (i i' : Fin m) (a : Fin ℓ → Bool) : Clause (Fin m × Fin ℓ) :=
  ((List.finRange ℓ).map fun t => ((i, t), !a t)) ++ (List.finRange ℓ).map fun t => ((i', t), !a t)

/-- The **bit pigeonhole formula** with `m` pigeons and the `2 ^ ℓ` holes named by `ℓ` bits: no two
pigeons `i < i'` have the same address. The addresses are listed as the binary expansions of the
numbers below `2 ^ ℓ`. -/
@[expose] def bitPigeonhole (m ℓ : ℕ) : CNF (Fin m × Fin ℓ) :=
  (List.finRange (2 ^ ℓ)).flatMap fun k => (List.finRange m).flatMap fun i =>
    ((List.finRange m).filter (i < ·)).map fun i' => bitHoleClause i i' fun t => k.val.testBit t

/-- The clauses of the bit pigeonhole formula are the collision clauses of the pigeons `i < i'` and
all addresses. -/
theorem mem_bitPigeonhole {c : Clause (Fin m × Fin ℓ)} :
    c ∈ bitPigeonhole m ℓ ↔ ∃ i i' a, i < i' ∧ c = bitHoleClause i i' a := by
  simp only [bitPigeonhole, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨k, i, i', h, rfl⟩
    exact ⟨i, i', _, h, rfl⟩
  · rintro ⟨i, i', a, h, rfl⟩
    exact ⟨BitString.equivFin ℓ a, i, i', h,
      congrArg (bitHoleClause i i') (funext (BitString.testBit_equivFin a))⟩

/-- The collision clause of `i`, `i'` and `a` is true under `σ` exactly when the address of `i` or
of `i'` under `σ` is not `a`. -/
@[simp] theorem eval_bitHoleClause (σ : Fin m × Fin ℓ → Bool) (i i' : Fin m) (a : Fin ℓ → Bool) :
    (bitHoleClause i i' a).eval σ = true ↔ (fun t => σ (i, t)) ≠ a ∨ (fun t => σ (i', t)) ≠ a := by
  simp [bitHoleClause, Clause.eval_eq_true_iff, Function.ne_iff, or_and_right, exists_or,
    Bool.eq_not]

/-- **The semantics of the bit pigeonhole formula**: an assignment satisfies it when different
pigeons have different addresses. -/
theorem eval_bitPigeonhole_eq_true_iff (σ : Fin m × Fin ℓ → Bool) :
    (bitPigeonhole m ℓ).eval σ = true ↔ Function.Injective fun i t => σ (i, t) := by
  rw [eval_eq_true_iff]
  refine ⟨fun h i i' heq => by_contra fun hne => ?_, fun h c hc => ?_⟩
  · wlog hlt : i < i' generalizing i i'
    · exact this i' i heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have := h _ (mem_bitPigeonhole.2 ⟨i, i', fun t => σ (i, t), hlt, rfl⟩)
    rw [eval_bitHoleClause] at this
    exact this.elim (· rfl) (· heq.symm)
  · obtain ⟨i, i', a, hlt, rfl⟩ := mem_bitPigeonhole.1 hc
    rw [eval_bitHoleClause]
    by_contra! h'
    exact hlt.ne (h (h'.1.trans h'.2.symm))

/-- **The pigeonhole principle for addresses**: the bit pigeonhole formula is satisfiable exactly
when there are at most as many pigeons as addresses. -/
theorem satisfiable_bitPigeonhole_iff : (bitPigeonhole m ℓ).Satisfiable ↔ m ≤ 2 ^ ℓ := by
  have hcard : Fintype.card (Fin ℓ → Bool) = 2 ^ ℓ := by simp
  constructor
  · rintro ⟨σ, hσ⟩
    simpa [hcard] using Fintype.card_le_of_injective _ ((eval_bitPigeonhole_eq_true_iff σ).1 hσ)
  · intro h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin m) (β := Fin ℓ → Bool) (by simpa [hcard] using h)
    exact ⟨fun x => e x.1 x.2, (eval_bitPigeonhole_eq_true_iff _).2 e.injective⟩

/-- A collision clause on `ℓ` bits has `2 ℓ` literals. -/
@[simp] theorem length_bitHoleClause (i i' : Fin m) (a : Fin ℓ → Bool) :
    (bitHoleClause i i' a).length = 2 * ℓ := by
  simp [bitHoleClause, Nat.two_mul]

end Cslib.Logic.PL.CNF
