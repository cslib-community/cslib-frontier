/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.RowPartition

/-!
# Assembling independent numerical problems

A block of rows may use any injective address assignment. Unused rows are
self-bound variables, so even an empty block needs no dummy constant type.
Both the result port and the binder port move with a row.

## Main results

* `Assembly.solutions_iff` restricts a solution to each block.
* `Assembly.extend` pastes all the local valuations simultaneously.
* `Assembly.partition` separates the blocks in the least quotient.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open ScopedRow IndexedTypeGraph

namespace Assembly

variable {m n : ℕ}

/-- Relocate all references of a row. -/
@[expose] def relocate (f : Fin m → Fin n) : ScopedRow m → ScopedRow n
  | .bound i => .bound (f i)
  | .abs b => .abs (f b)
  | .app a b => .app (f a) (f b)
  | .arrow a b => .arrow (f a) (f b)

/-- The ports at relocated rows. -/
def ports (f : Fin m → Fin n) (p : Fin (2 * m)) : Fin (2 * n) :=
  let q := (requestEquiv m).symm p
  requestEquiv n (f q.1, q.2)

theorem ports_apply (f : Fin m → Fin n) (i : Fin m) (j : Fin 2) :
    ports f (requestEquiv m (i, j)) = requestEquiv n (f i, j) := by
  rw [ports, Equiv.symm_apply_apply]

theorem ports_result (f : Fin m → Fin n) (i : Fin m) :
    ports f (resultPort i) = resultPort (f i) := by
  rw [result_eq, result_eq, ports_apply]

theorem ports_binder (f : Fin m → Fin n) (i : Fin m) :
    ports f (binderPort i) = binderPort (f i) := by
  rw [binder_eq, binder_eq, ports_apply]

theorem relocate_holds {α : Type*} (f : Fin m → Fin n) (i : Fin m)
    (r : ScopedRow m) (τ : Fin (2 * n) → Ty α) :
    ((relocate f r).constraint (f i)).Holds τ ↔ (r.constraint i).Holds (τ ∘ ports f) := by
  cases r <;>
    simp only [constraint, relocate, TypeConstraint.Holds, Function.comp_apply,
      ports_result, ports_binder]

end Assembly

universe u v

/-- One injection for the disjoint union of all the blocks, together with
the contents of every occupied row and every padding row. -/
structure Assembly {Job : Type u} {size : Job → ℕ} {n : ℕ}
    (blocks : ∀ j, Fin (size j) → ScopedRow (size j)) (rows : Fin n → ScopedRow n) where
  /-- A physical address for each local row, disjoint across all jobs. -/
  addr : (Σ j, Fin (size j)) ↪ Fin n
  /-- All references are local to their block. -/
  entry : ∀ j i, rows (addr ⟨j, i⟩) =
    Assembly.relocate (fun k => addr ⟨j, k⟩) (blocks j i)
  /-- Every remaining row has a trivial equation between its two ports. -/
  padding : ∀ i, i ∉ Set.range addr → rows i = leaf i

namespace Assembly

variable {n : ℕ} {Job : Type u} {size : Job → ℕ}
  {blocks : ∀ j, Fin (size j) → ScopedRow (size j)} {rows : Fin n → ScopedRow n}
  {α : Type v} {τ : Fin (2 * n) → Ty α} (arr : Assembly blocks rows)

/-- Read a job's relative ports from the single numerical problem. -/
@[expose] def view (j : Job) := ports (fun i => arr.addr ⟨j, i⟩)

theorem solutions_iff :
    (∀ i, ((rows i).constraint i).Holds τ) ↔
      (∀ j i, ((blocks j i).constraint i).Holds (τ ∘ arr.view j)) ∧
      ∀ i, i ∉ Set.range arr.addr → τ (resultPort i) = τ (binderPort i) := by
  constructor
  · intro h
    constructor
    · intro j i
      have localRow := h (arr.addr ⟨j, i⟩)
      rwa [arr.entry, relocate_holds (fun k => arr.addr ⟨j, k⟩) i] at localRow
    · intro i outside
      have dummy := h i
      rwa [arr.padding i outside] at dummy
  · rintro ⟨sol, pad⟩ i
    by_cases inside : i ∈ Set.range arr.addr
    · obtain ⟨⟨j, k⟩, rfl⟩ := inside
      rw [arr.entry, relocate_holds (fun i => arr.addr ⟨j, i⟩) k]
      exact sol j k
    · rw [arr.padding i inside]
      exact pad i inside

/-- One block name per row, with `none` for unused addresses. -/
noncomputable def owner : Fin n → Option Job :=
  Function.extend arr.addr (fun p => some p.1) (fun _ => none)

theorem owner_addr (j : Job) (i : Fin (size j)) : arr.owner (arr.addr ⟨j, i⟩) = some j :=
  arr.addr.injective.extend_apply _ _ _

theorem partition : RowPartition rows arr.owner := by
  intro i
  by_cases inside : i ∈ Set.range arr.addr
  · obtain ⟨⟨j, k⟩, rfl⟩ := inside
    rw [arr.entry]
    cases blocks j k <;> simp [relocate, owner_addr]
  · rw [arr.padding i inside]

/-- Extend all local solutions. Padding ports may use one common type. -/
theorem extend (defaultType : Ty α) {σ : ∀ j, Fin (2 * size j) → Ty α}
    (sol : ∀ j i, ((blocks j i).constraint i).Holds (σ j)) :
    ∃ τ : Fin (2 * n) → Ty α, (∀ i, ((rows i).constraint i).Holds τ) ∧
      ∀ j, τ ∘ arr.view j = σ j := by
  let atRow := Function.extend arr.addr
    (fun x : Σ j, Fin (size j) => fun k => σ x.1 (requestEquiv _ (x.2, k)))
    (fun _ _ => defaultType)
  let τ (p : Fin (2 * n)) :=
    atRow ((requestEquiv n).symm p).1 ((requestEquiv n).symm p).2
  have restrict (j) : τ ∘ arr.view j = σ j := by
    funext p
    obtain ⟨⟨i, k⟩, rfl⟩ := (requestEquiv _).surjective p
    simp only [view, Function.comp_apply, ports_apply, τ, Equiv.symm_apply_apply,
      atRow, arr.addr.injective.extend_apply]
  refine ⟨τ, arr.solutions_iff.mpr ⟨fun j => ?_, ?_⟩, restrict⟩
  · rw [restrict]
    exact sol _
  · intro i outside
    have value (p : Fin 2) : τ (requestEquiv n (i, p)) = defaultType := by
      simp only [τ, Equiv.symm_apply_apply, atRow, Function.extend_apply' _ _ _ outside]
    rw [result_eq, binder_eq, value, value]

/-- If the batch succeeds, every local assignment of this job extends to a
joint assignment. Other jobs use independent instances of the solved table.
The specified type provides a value for padding even over an empty alphabet. -/
theorem at_port {M w waves : ℕ} {Base X : Type*} {mem : PRAM.Memory M w}
    {layout : InferenceLayout n M} (res : InferenceResult layout Base rows mem waves)
    (accept : layout.Accepts mem) (j : Job) (p : Fin (2 * size j)) (a : Mono Base X) :
    (∃ s, output layout mem (arr.view j p) = some s ∧ s.Admits a) ↔
      ∃ σ, (∀ i, ((blocks j i).constraint i).Holds σ) ∧ σ p = a := by
  rw [output_iff res]
  constructor
  · rintro ⟨τ, sol, val⟩
    exact ⟨_, (arr.solutions_iff.mp sol).1 j, val⟩
  · rintro ⟨σ, localSol, root⟩
    classical
    have wf := TermRewriting.RankedTermGraph.wellFounded_child (res.accepts.mp accept)
    let τ : Fin (2 * n) → Mono Base X := fun q => (principalTypes Base rows wf q).subst fun _ => a
    have globalSol := (arr.solutions_iff (τ := τ)).mp
      (solution_subst (principalTypes_solves rows wf) (fun _ => a))
    let each := Function.update (fun k => τ ∘ arr.view k) j σ
    have valid (k) (i) : ((blocks k i).constraint i).Holds (each k) := by
      by_cases same : k = j
      · subst k
        rw [show each j = σ from Function.update_self ..]
        exact localSol _
      · rw [show each k = τ ∘ arr.view k from Function.update_of_ne same ..]
        exact globalSol.1 k i
    obtain ⟨all, solved, get⟩ := arr.extend a valid
    exact ⟨all, solved, (congrFun (get j) p).trans
      ((congrFun (show each j = σ from Function.update_self ..) p).trans root)⟩

end Assembly

end Cslib.LambdaCalculus.HindleyMilner
