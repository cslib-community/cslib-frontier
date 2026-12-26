/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.JobTemplate
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Placing job templates in one input table

Reserve one consecutive interval per job. The only input to this layout
is the compiled syntax and the requested capacity. The flattened array has
exactly as many rows as the sum of the interval sizes, including all copies.

## Main results

* `RoundTable.volume_eq` separates the reserved slots from the syntax rows.
* `RoundTable.assembly` certifies the disjoint placement of any snapshot.
* `RoundTable.valid_batch` identifies each result port in the combined equations.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open LocallyNameless.Untyped ScopedRow

namespace RoundTable

variable (b : ℕ) (rs : List Region)

/-- Row count including all the space reserved for instances. -/
@[expose] def volume := ∑ j : Fin rs.length, size b (rs.get j)

theorem volume_eq :
    volume b rs = (rs.map fun r => r.reads.length).sum * (b + 1) +
      (rs.map Term.nodeCount).sum := by
  have eq : volume b rs = (rs.map (size b)).sum := by
    rw [volume, ← List.sum_ofFn]
    conv_rhs => rw [← List.ofFn_get rs, List.map_ofFn]
    rfl
  rw [eq]
  change (rs.map fun r => r.reads.length * (b + 1) + (Region.term 0 0 r).nodeCount).sum = _
  simp only [Region.term_nodeCount, List.sum_map_add, List.sum_map_mul_right]

/-- Row addresses, before and after flattening. -/
abbrev place : (Σ j : Fin rs.length, Fin (size b (rs.get j))) ≃ Fin (volume b rs) :=
  finSigmaFinEquiv

/-- Physical address of a local row. -/
@[expose] def addr (j : Fin rs.length) (i : Fin (size b (rs.get j))) :=
  place b rs ⟨j, i⟩

/-- Disjoint sum of all numerical rows. -/
def join (blocks : ∀ j : Fin rs.length, Fin (size b (rs.get j)) → ScopedRow (size b (rs.get j)))
    (i : Fin (volume b rs)) : ScopedRow (volume b rs) :=
  let p := (place b rs).symm i
  Assembly.relocate (addr b rs p.1) (blocks p.1 p.2)

theorem join_addr {blocks : ∀ j : Fin rs.length, Fin (size b (rs.get j)) →
    ScopedRow (size b (rs.get j))} (j : Fin rs.length) (i : Fin (size b (rs.get j))) :
    join b rs blocks (addr b rs j i) = Assembly.relocate (addr b rs j) (blocks j i) := by
  unfold join
  erw [Equiv.symm_apply_apply]

/-- Physical placement at every input address. -/
@[expose] def assembly (blocks : ∀ j : Fin rs.length, Fin (size b (rs.get j)) →
    ScopedRow (size b (rs.get j))) : Assembly blocks (join b rs blocks) where
  addr := (place b rs).toEmbedding
  entry := join_addr b rs
  padding i outside := (outside ((place b rs).surjective i)).elim

/-- All equations submitted in one pass using the same input signatures. -/
abbrev batchRows (table : ℕ → Slot b) :=
  join b rs fun j => (refresh table (rs.get j)).rows

/-- The static address of a result in the joint graph. -/
@[expose] def jobRoot (j : Fin rs.length) :=
  Assembly.ports (addr b rs j) (resultPort (resultRow b (rs.get j)))

theorem valid_batch {rs : List Region} (ord : Plan.Each (Region.Scoped 0) 0 rs)
    (table : ℕ → Slot b) :
    ∃ v : Valid rs table (batchRows b rs table), ∀ j, v.result j = jobRoot b rs j := by
  have each (j : Fin rs.length) := refresh_spec table
    (ord j.val (rs.get j) (List.getElem?_eq_getElem j.isLt))
  let jobs (j : Fin rs.length) : Local table (rs.get j) :=
    ⟨refresh table (rs.get j), (each j).some⟩
  refine ⟨⟨jobs, assembly b rs (fun j => (refresh table (rs.get j)).rows)⟩, fun j => ?_⟩
  unfold Valid.result Assembly.view
  change Assembly.ports (addr b rs j) (resultPort (template b (rs.get j)).root) = _
  rw [template_root b (ord j (rs.get j) (List.getElem?_eq_getElem j.isLt))]
  rfl

end RoundTable

end Cslib.LambdaCalculus.HindleyMilner
