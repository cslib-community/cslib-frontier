/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Languages.Probabilistic.Semantics

/-!
# Generalized cost budgets for `ProbComp.uniform`

Characterizes `OracleComp.IsCostBounded cost` for finite-uniform sampling (`ProbComp.uniform α`
and `ProbComp.uniform α >>= cont`) in terms of the single-query cost `cost (Fintype.card α - 1)`.

## Main results

* `Cslib.ProbComp.isCostBounded_uniform_bind_iff`: exact cost-budget equivalence for
  `ProbComp.uniform α >>= cont`.
* `Cslib.ProbComp.isCostBounded_uniform_iff`: exact cost-budget equivalence for
  `ProbComp.uniform α`.
-/

public section

namespace Cslib.ProbComp

open OracleComp

/-- Generalized cost-budget characterization of `ProbComp.uniform α >>= cont`: sampling an
element of `α` pays `cost (Fintype.card α - 1)` and passes the remaining budget to every
continuation `cont a`. -/
theorem isCostBounded_uniform_bind_iff (cost : ℕ → ℕ) (α : Type) [Fintype α] [Nonempty α]
    {β : Type} (cont : α → ProbComp β) (n : ℕ) :
    IsCostBounded cost (uniform α >>= cont) n ↔
      cost (Fintype.card α - 1) ≤ n ∧
        ∀ a : α, IsCostBounded cost (cont a) (n - cost (Fintype.card α - 1)) := by
  let f : Fin (Fintype.card α - 1 + 1) → α := fun i =>
    (Fintype.equivFin α).symm (Fin.cast (Nat.sub_add_cancel Fintype.card_pos) i)
  have hf : Function.Surjective f :=
    (Fintype.equivFin α).symm.surjective.comp
      (Equiv.surjective (finCongr (Nat.sub_add_cancel Fintype.card_pos)))
  have hbind : (uniform α >>= cont) =
      (OracleComp.query (spec := unifSpec) (Fintype.card α - 1) >>= fun i => cont (f i)) := by
    change PFunctor.FreeM.bind (PFunctor.FreeM.map f (OracleComp.query (Fintype.card α - 1)))
      cont = _
    rw [← PFunctor.FreeM.bind_pure_comp, PFunctor.FreeM.bind_eq_bind, PFunctor.FreeM.bind_eq_bind,
      bind_assoc]
    simp only [Function.comp_apply, pure_bind]
  change IsCostBounded cost (uniform α >>= cont) n ↔ _
  rw [hbind]
  change IsCostBounded cost
      (PFunctor.FreeM.liftBind (P := ⟨ℕ, unifSpec⟩) (Fintype.card α - 1) fun i => cont (f i))
      n ↔ _
  rw [IsCostBounded.liftBind_iff]
  exact and_congr_right fun _ =>
    (hf.forall (p := fun a => IsCostBounded cost (cont a) (n - cost (Fintype.card α - 1)))).symm

/-- Exact generalized cost budget for a standalone `ProbComp.uniform α` draw. -/
theorem isCostBounded_uniform_iff (cost : ℕ → ℕ) (α : Type) [Fintype α] [Nonempty α] (n : ℕ) :
    IsCostBounded cost (uniform α) n ↔ cost (Fintype.card α - 1) ≤ n := by
  rw [← bind_pure (uniform α), isCostBounded_uniform_bind_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ => .pure _ _⟩⟩

end Cslib.ProbComp
