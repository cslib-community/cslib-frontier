/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Pigeonhole
public import CslibFrontier.Logics.Propositional.Pigeonhole.Variants
import CslibFrontier.Foundations.Data.List.Counting
import Mathlib.Data.Fintype.Prod

/-!
# Functional pigeonhole formulas (`FPHP^m_n`)

The **functional pigeonhole formula** `FPHP^m_n` (`Cslib.Logic.PL.CNF.functionalPigeonhole m n`)
strengthens `PHP^m_n` (`Cslib.Logic.PL.CNF.pigeonhole m n`) by adding the *functionality clauses*
`¬x_{i,j} ∨ ¬x_{i,j'}` (`Cslib.Logic.PL.CNF.funcClause i j j'`) for every pigeon `i : Fin m` and
holes `j < j' : Fin n`, stating that no pigeon occupies two distinct holes.

Consequently, an assignment satisfies `FPHP^m_n` if and only if it is the exact indicator matrix of
an injective map `f : Fin m ↪ Fin n`
(`Cslib.Logic.PL.CNF.eval_functionalPigeonhole_eq_true_iff_exists_embedding`), and `FPHP^m_n` is
satisfiable if and only if `m ≤ n` (`Cslib.Logic.PL.CNF.satisfiable_functionalPigeonhole_iff`).

## Main definitions

* `Cslib.Logic.PL.CNF.funcClause`: the functionality clause `¬x_{i,j} ∨ ¬x_{i,j'}`.

## Main results

* `Cslib.Logic.PL.CNF.mem_functionalPigeonhole_of_mem_pigeonhole`: inclusion of `PHP^m_n` in
  `FPHP^m_n` (`Cslib.Logic.PL.CNF.functionalPigeonhole` from `Pigeonhole.Variants`).
* `Cslib.Logic.PL.CNF.eval_functionalPigeonhole_eq_true_iff_exists_embedding`: embedding semantics.
* `Cslib.Logic.PL.CNF.satisfiable_functionalPigeonhole_iff`,
  `Cslib.Logic.PL.CNF.not_satisfiable_functionalPigeonhole`: satisfiability iff `m ≤ n`.
* `Cslib.Logic.PL.CNF.length_le_of_mem_functionalPigeonhole`,
  `Cslib.Logic.PL.CNF.length_functionalPigeonhole_le`,
  `Cslib.Logic.PL.CNF.card_toFinset_vars_functionalPigeonhole_le`: clause-length, clause-count, and
  variable-count bounds.

## References

* [S. Dantchev, S. Riis, *Tree resolution proofs of the weak pigeon-hole
  principle*][DantchevRiis2001]
* [O. Beyersdorff, N. Galesi, M. Lauria, *A lower bound for the pigeonhole principle in tree-like
  Resolution by asymmetric Prover–Delayer games*][BeyersdorffGalesiLauria2010]
* [S. R. Buss, J. Nordström, *Proof complexity and SAT solving*][BussNordstrom2021]
-/

@[expose] public section

namespace Cslib.Logic.PL

namespace CNF

variable {m n : ℕ}

/-- The **functionality clause** of pigeon `i` and holes `j`, `j'`: pigeon `i` does not sit in both
`j` and `j'`. -/
def funcClause (i : Fin m) (j j' : Fin n) : Clause (Fin m × Fin n) :=
  [((i, j), false), ((i, j'), false)]

/-- Every clause of `PHP^m_n` belongs to `FPHP^m_n`. -/
theorem mem_functionalPigeonhole_of_mem_pigeonhole {c : Clause (Fin m × Fin n)}
    (hc : c ∈ pigeonhole m n) : c ∈ functionalPigeonhole m n :=
  List.mem_append_left _ hc

/-- `funcClause i j j'` evaluates to `true` under `σ` iff at least one of `(i, j)` or `(i, j')` is
`false`. -/
@[simp] theorem eval_funcClause (σ : Fin m × Fin n → Bool) (i : Fin m) (j j' : Fin n) :
    (funcClause i j j').eval σ = true ↔ σ (i, j) = false ∨ σ (i, j') = false := by
  simp [funcClause]

/-- **Bijection semantics of `FPHP^m_n`**: an assignment satisfies `FPHP^m_n` iff it is the
indicator matrix of an embedding `f : Fin m ↪ Fin n`. -/
theorem eval_functionalPigeonhole_eq_true_iff_exists_embedding (σ : Fin m × Fin n → Bool) :
    (functionalPigeonhole m n).eval σ = true ↔
      ∃ f : Fin m ↪ Fin n, ∀ i j, σ (i, j) = decide (f i = j) := by
  rw [eval_functionalPigeonhole_eq_true_iff, eval_pigeonhole_eq_true_iff]
  constructor
  · rintro ⟨⟨hp, hh⟩, hf⟩
    choose g hg using hp
    have hinj : Function.Injective g := fun i i' heq => hh i i' (g i) (hg i) (heq ▸ hg i')
    refine ⟨⟨g, hinj⟩, fun i j => ?_⟩
    cases hσ : σ (i, j)
    · symm
      rw [decide_eq_false_iff_not]
      intro hgi
      change g i = j at hgi
      have := hg i
      rw [hgi, hσ] at this
      exact Bool.noConfusion this
    · symm
      rw [decide_eq_true_iff]
      exact hf i (g i) j (hg i) hσ
  · rintro ⟨f, hσ⟩
    refine ⟨⟨fun i => ⟨f i, by simp [hσ]⟩, fun i i' j hi hi' => ?_⟩, fun i j j' hj hj' => ?_⟩
    · simp only [hσ, decide_eq_true_eq] at hi hi'
      exact f.injective (hi.trans hi'.symm)
    · simp only [hσ, decide_eq_true_eq] at hj hj'
      exact hj.symm.trans hj'

/-- **The functional pigeonhole principle**: `FPHP^m_n` is satisfiable iff `m ≤ n`. -/
theorem satisfiable_functionalPigeonhole_iff : (functionalPigeonhole m n).Satisfiable ↔ m ≤ n := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact satisfiable_pigeonhole_iff.1
      ⟨σ, (eval_eq_true_iff σ _).2 fun c hc =>
        (eval_eq_true_iff σ _).1 hσ c (mem_functionalPigeonhole_of_mem_pigeonhole hc)⟩
  · intro hmn
    refine ⟨fun x => decide (x.1.val = x.2.val),
      (eval_functionalPigeonhole_eq_true_iff_exists_embedding _).2
        ⟨⟨fun i => ⟨i.val, i.isLt.trans_le hmn⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩,
          fun i j => by simp only [Fin.ext_iff]; rfl⟩⟩

/-- `FPHP^m_n` is unsatisfiable when there are more pigeons than holes. -/
theorem not_satisfiable_functionalPigeonhole (h : n < m) :
    ¬ (functionalPigeonhole m n).Satisfiable := by
  rw [satisfiable_functionalPigeonhole_iff]
  omega

/-- Every functionality clause has length `2`. -/
@[simp] theorem length_funcClause (i : Fin m) (j j' : Fin n) : (funcClause i j j').length = 2 :=
  rfl

/-- Every clause of `FPHP^m_n` has at most `max n 2` literals. -/
theorem length_le_of_mem_functionalPigeonhole {c : Clause (Fin m × Fin n)}
    (hc : c ∈ functionalPigeonhole m n) : c.length ≤ max n 2 := by
  rcases mem_functionalPigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, j, j', -, rfl⟩ |
      ⟨i, i', j, -, rfl⟩ <;> simp

private theorem length_atMostOneOccurrences_le {V : Type*} (c : Clause V) :
    (Clause.atMostOneOccurrences c).length ≤ c.length ^ 2 := by
  induction c with
  | nil => simp [Clause.atMostOneOccurrences]
  | cons l c ih =>
    simp only [Clause.atMostOneOccurrences, List.length_append, List.length_map,
      List.length_cons, Nat.pow_two] at ih ⊢
    calc c.length + (Clause.atMostOneOccurrences c).length
        ≤ c.length + c.length * c.length := Nat.add_le_add_left ih _
      _ ≤ (c.length + 1) * (c.length + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega

/-- `FPHP^m_n` has at most `m + n m² + m n²` clauses. -/
theorem length_functionalPigeonhole_le (m n : ℕ) :
    (functionalPigeonhole m n).length ≤ m + n * m ^ 2 + m * n ^ 2 := by
  rw [functionalPigeonhole, List.length_append]
  refine Nat.add_le_add (length_pigeonhole_le m n) ?_
  refine (List.length_flatMap_le (k := n ^ 2) fun i _ => ?_).trans_eq (by simp)
  simpa [pigeonClause] using length_atMostOneOccurrences_le (pigeonClause n i)

/-- `FPHP^m_n` has at most `m n` variables. -/
theorem card_toFinset_vars_functionalPigeonhole_le (m n : ℕ) :
    (functionalPigeonhole m n).vars.toFinset.card ≤ m * n :=
  (Finset.card_le_univ _).trans_eq (by simp)

end CNF

end Cslib.Logic.PL
