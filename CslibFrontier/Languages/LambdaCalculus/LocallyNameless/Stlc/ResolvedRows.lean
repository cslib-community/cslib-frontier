/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ArrayCompiler
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.TypeSlotPosition

/-!
# Resolving a fragment into designated rows

Given enough distinct row indices and one owner per enclosing binder,
fill the designated rows in preorder. The construction leaves all other
rows unchanged. It needs a well-scoped input and no typing witness.

## Main results

* `ResolvedLayout.resolve` fills the rows using the supplied list of indices.
* `ResolvedLayout.resolve_spec` verifies the returned layout.
* `ResolvedLayout.preorder_length` counts the source rows of any layout.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc

open Untyped

universe u

variable {Var : Type u} {n : ℕ} {t : Term Var} {rows : Fin n → ScopedRow n}
  {scope : List (Fin n)} {root : Fin n}

namespace ResolvedLayout

/-- Every source occurrence contributes one row in preorder. -/
theorem preorder_length (source : ResolvedLayout rows scope root t) :
    source.preorder.length = Term.nodeCount t := by
  induction source <;> simp [preorder, Term.nodeCount, *]

/-- In consecutive preorder rows, a slot has its computed port number. -/
theorem ports_position {start : ℕ} (src : ResolvedLayout rows scope root t)
    (pre : src.preorder.map Fin.val = List.range' start t.nodeCount) (s : TypeSlot t) :
    (src.ports s).val = TypeSlot.position start s := by
  induction src generalizing start with
  | bound =>
    simp only [ResolvedLayout.preorder, Term.nodeCount, List.map_cons, List.map_nil,
      List.range'_succ, List.range'_zero, List.cons.injEq] at pre
    cases s
    simp [ResolvedLayout.ports, pre, TypeSlot.position]
  | abs _ body ih =>
    simp only [ResolvedLayout.preorder, Term.nodeCount, List.map_cons, List.range'_succ,
      List.cons.injEq] at pre
    cases s with
    | result | binder => simp [ResolvedLayout.ports, pre.1, TypeSlot.position]
    | body s => exact ih pre.2 s
  | app _ fn arg left right =>
    simp only [ResolvedLayout.preorder, Term.nodeCount, List.map_cons, List.range'_succ,
      List.cons.injEq, List.map_append] at pre
    cases s with
    | result => simp [ResolvedLayout.ports, pre.1, TypeSlot.position]
    | function s =>
      rw [← List.range'_append_1] at pre
      exact left (List.append_inj_left pre.2 (by simp [fn.preorder_length])) s
    | argument s =>
      rw [← List.range'_append_1] at pre
      exact right (List.append_inj_right pre.2 (by simp [fn.preorder_length])) s

/-- The layout resolves every occurrence to a binder, leaving no free names. -/
theorem no_free [DecidableEq Var] (source : ResolvedLayout rows scope root t) :
    t.fv = ∅ := by
  induction source <;> simp_all

/-- Replacing rows outside a traversal preserves the source layout and its preorder. -/
theorem replace {other : Fin n → ScopedRow n}
    (source : ResolvedLayout rows scope root t)
    (same : ∀ i ∈ source.preorder, other i = rows i) :
    ∃ fresh : ResolvedLayout other scope root t, fresh.preorder = source.preorder := by
  induction source with
  | bound lookup eq =>
    exact ⟨.bound lookup ((same _ (by simp [preorder])).trans eq), rfl⟩
  | abs eq _ ih =>
    obtain ⟨body, h⟩ := ih (fun i hi => same i (by simp [preorder, hi]))
    refine ⟨.abs ((same _ (by simp [preorder])).trans eq) body, ?_⟩
    simp only [preorder, h]
  | app eq _ _ left right =>
    obtain ⟨f, hf⟩ := left (fun i hi => same i (by simp [preorder, hi]))
    obtain ⟨a, ha⟩ := right (fun i hi => same i (by simp [preorder, hi]))
    refine ⟨.app ((same _ (by simp [preorder])).trans eq) f a, ?_⟩
    simp only [preorder, hf, ha]

/-- The suffix of syntax rows and the prefix of input rows cover the table. -/
theorem split_rows (c l : ℕ) :
    let first := (List.finRange c).map (Fin.castLEEmb (Nat.le_add_right c l))
    let last := List.ofFn (Fin.natAdd c : Fin l → Fin (c + l))
    (last ++ first).Perm (List.finRange (c + l)) := by
  rw [← List.ofFn_id (c + l), List.ofFn_add]
  dsimp only [id_eq]
  rw [List.ofFn_eq_map (f := fun i : Fin c => i.castLE (Nat.le_add_right c l))]
  exact List.perm_append_comm

/-- A solver input with a designated result row. -/
structure Input (n : ℕ) where
  /-- Array of the type and term rows. -/
  rows : Fin n → ScopedRow n
  /-- The row of the term's root. -/
  root : Fin n

/-- Fill the designated rows in preorder. Return the root and the updated
table, or fail if the indices cannot be resolved. No type information is used. -/
def resolve (scope : List (Fin n)) :
    Term Var → List (Fin n) → (Fin n → ScopedRow n) → Option (Input n)
  | .bvar i, r :: _, initial => do
    let owner ← scope[i]?
    return ⟨Function.update initial r (.bound owner), r⟩
  | .abs body, r :: rest, initial => do
    let ⟨table, i⟩ ← resolve (r :: scope) body rest initial
    return ⟨Function.update table r (.abs i), r⟩
  | .app f a, r :: rest, initial => do
    let ⟨first, i⟩ ← resolve scope f (rest.take f.nodeCount) initial
    let ⟨last, j⟩ ← resolve scope a (rest.drop f.nodeCount) first
    return ⟨Function.update last r (.app i j), r⟩
  | _, _, _ => none

/-- The resolver succeeds on any well-scoped fragment with enough distinct
row indices and preserves the table at all other addresses. -/
theorem resolve_spec [DecidableEq Var] (free : t.fv = ∅) (closedAt : t.LcAt scope.length)
    (places : List (Fin n)) (unique : places.Nodup) (size : places.length = Term.nodeCount t)
    (initial : Fin n → ScopedRow n) :
    ∃ (out : Fin n → ScopedRow n) (root : Fin n) (view : ResolvedLayout out scope root t),
      resolve scope t places initial = some ⟨out, root⟩ ∧
        view.preorder = places ∧ ∀ i ∉ places, out i = initial i := by
  induction t generalizing scope places initial with
  | fvar x => simp at free
  | bvar i =>
    obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp size
    have hi : i < scope.length := by simpa using closedAt
    let out := Function.update initial r (.bound scope[i])
    refine ⟨out, r, .bound (List.getElem?_eq_getElem hi) (Function.update_self ..), ?_, rfl, ?_⟩
    · simp [resolve, List.getElem?_eq_getElem hi, out]
    intro j hj
    exact Function.update_of_ne (by simpa using hj) _ _
  | abs body ih =>
    obtain ⟨r, rest, rfl, length⟩ := List.length_eq_succ_iff.mp size
    obtain ⟨outside, distinct⟩ := List.nodup_cons.mp unique
    obtain ⟨table, child, view, ran, pre, keep⟩ := ih (scope := r :: scope) free closedAt rest
      distinct length initial
    let out := Function.update table r (.abs child)
    obtain ⟨updated, eq⟩ := replace (other := out) view (fun j hj =>
      Function.update_of_ne (fun h : j = r => outside (h ▸ pre ▸ hj)) _ _)
    refine ⟨out, r, .abs (Function.update_self ..) updated,
      by simp [resolve, ran, out], by rw [preorder, eq, pre], ?_⟩
    intro j hj
    simp only [List.mem_cons, not_or] at hj
    exact (Function.update_of_ne hj.1 _ _).trans (keep j hj.2)
  | app f a ihf iha =>
    obtain ⟨r, rest, rfl, length⟩ := List.length_eq_succ_iff.mp size
    obtain ⟨outside, distinct⟩ := List.nodup_cons.mp unique
    let left := rest.take (Term.nodeCount f)
    let right := rest.drop (Term.nodeCount f)
    have split : left ++ right = rest := List.take_append_drop _ _
    rw [← split] at distinct
    obtain ⟨ul, ur, apart⟩ := List.nodup_append'.mp distinct
    simp only [Term.fv, Finset.union_eq_empty] at free
    simp only [Term.LcAt, Bool.and_eq_true] at closedAt
    obtain ⟨first, i, vf, ranF, pf, kf⟩ := ihf free.1 closedAt.1 left ul
      (List.length_take_of_le (by omega)) initial
    obtain ⟨last, j, va, ranA, pa, ka⟩ := iha free.2 closedAt.2 right ur
      (by simp [right, length]) first
    let out := Function.update last r (.app i j)
    have stable {x} (hx : x ∈ rest) : out x = last x :=
      Function.update_of_ne (fun h : x = r => outside (h ▸ hx)) _ _
    rw [← split] at stable
    obtain ⟨fn, hf⟩ := replace (other := out) vf (by
      rw [pf]
      exact fun x hx => (stable (List.mem_append_left _ hx)).trans
        (ka x (List.disjoint_left.mp apart hx)))
    obtain ⟨arg, ha⟩ := replace (other := out) va (by
      rw [pa]
      exact fun x hx => stable (List.mem_append_right _ hx))
    refine ⟨out, r, .app (Function.update_self ..) fn arg, ?_,
      by rw [preorder, hf, ha, pf, pa, split], ?_⟩
    · unfold left at ranF
      unfold right at ranA
      simp [resolve, ranF, ranA, out]
    intro x hx
    rw [← split, List.mem_cons, List.mem_append, not_or, not_or] at hx
    exact (Function.update_of_ne hx.1 _ _).trans ((ka x hx.2.2).trans (kf x hx.2.1))

end ResolvedLayout

end Cslib.LambdaCalculus.LocallyNameless.Stlc
