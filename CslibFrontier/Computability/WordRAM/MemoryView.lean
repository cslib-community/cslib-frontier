/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ListArray
public import Mathlib.Data.Set.Function

/-!
# Keeping semantic memory views through frames

The existing finite-footprint assertions and block/list representations transport along ordinary
`Set.EqOn` frames. The frame may cover more than the live view: unused cells need not have a
specified value. Compose frames with `Set.EqOn.trans`; `Modifies.eqOn` connects finite write
footprints to the same interface. None of these rules requires initialization or disjointness
between read-only views.

## Main results

* `HeapAssertion.keep`: retain an assertion whose footprint lies inside an equality frame.
* `Block.Realizes.keep`, `Block.HoldsList.keep`: retain exact array and list readback.
* `Modifies.eqOn`: reads disjoint from the permitted writes agree.
* `Modifies.mono`, `Modifies.trans_self`, `Modifies.of_block_subset`,
  `Modifies.of_union_block_subset`: monotonicity and block-containment rules for write footprints.
* `Block.notMem_footprint`, `Block.footprint_subset`, `Block.disj_left`, `Block.disj_right`,
  `Block.le_of_mem_footprint`: interval containment and disjointness for contiguous block
  footprints.
* `ram_keep h using hf`: apply a keep rule and check interval containment with `omega`.
-/

public section

namespace Cslib.WordRAM

/-- A write frame agrees on every set disjoint from its permitted writes. -/
theorem Modifies.eqOn {writes : Finset ℕ} {before after : ℕ → ℕ} {reads : Set ℕ}
    (h : Modifies writes before after) (hd : Disjoint reads (writes : Set ℕ)) :
    Set.EqOn after before reads :=
  fun _ ha => h _ (fun hw => Set.disjoint_left.mp hd ha hw)

/-- Enlarging the permitted write set preserves `Modifies`. -/
theorem Modifies.mono {F G : Finset ℕ} {m m' : ℕ → ℕ} (hsub : F ⊆ G) (h : Modifies F m m') :
    Modifies G m m' :=
  fun a ha => h a fun hF => ha (hsub hF)

/-- Sequential writes within the same permitted footprint compose without growing the footprint. -/
theorem Modifies.trans_self {F : Finset ℕ} {m₁ m₂ m₃ : ℕ → ℕ}
    (h₁ : Modifies F m₁ m₂) (h₂ : Modifies F m₂ m₃) : Modifies F m₁ m₃ := by
  simpa only [Finset.union_self] using h₁.trans h₂

/-- An address strictly below `b` or at least `b + l` lies outside `(Block.mk b l).footprint`. -/
theorem Block.notMem_footprint {a b l : ℕ} (h : a < b ∨ b + l ≤ a) :
    a ∉ (Block.mk b l).footprint := by
  rw [Block.mem_footprint]
  dsimp only [Block.Owns]
  omega

/-- A sub-interval block has a subset footprint. -/
theorem Block.footprint_subset {b₁ l₁ b₂ l₂ : ℕ} (hlo : b₂ ≤ b₁)
    (hhi : b₁ + l₁ ≤ b₂ + l₂) :
    (Block.mk b₁ l₁).footprint ⊆ (Block.mk b₂ l₂).footprint := by
  intro a ha
  rw [Block.mem_footprint] at ha ⊢
  dsimp only [Block.Owns] at ha ⊢
  omega

/-- Every address in a block ending at or before `b₂` lies outside `[b₂, b₂ + l₂)`. -/
theorem Block.disj_left {b₁ l₁ b₂ l₂ : ℕ} (h : b₁ + l₁ ≤ b₂) :
    ∀ a ∈ (Block.mk b₁ l₁).footprint, a < b₂ ∨ b₂ + l₂ ≤ a := fun _ ha => by
  rw [Block.mem_footprint] at ha
  dsimp only [Block.Owns] at ha
  exact Or.inl (by omega)

/-- Every address in a block starting at or after `b₂ + l₂` lies outside `[b₂, b₂ + l₂)`. -/
theorem Block.disj_right {b₁ l₁ b₂ l₂ : ℕ} (h : b₂ + l₂ ≤ b₁) :
    ∀ a ∈ (Block.mk b₁ l₁).footprint, a < b₂ ∨ b₂ + l₂ ≤ a := fun _ ha => by
  rw [Block.mem_footprint] at ha
  dsimp only [Block.Owns] at ha
  exact Or.inr (by omega)

/-- Every address in a block starting at or after `d` is at least `d`. -/
theorem Block.le_of_mem_footprint {b₁ l₁ d : ℕ} (h : d ≤ b₁) :
    ∀ a ∈ (Block.mk b₁ l₁).footprint, d ≤ a := fun _ ha => by
  rw [Block.mem_footprint] at ha
  dsimp only [Block.Owns] at ha
  omega

/-- Writes within a sub-block satisfy `Modifies` for any enclosing block. -/
theorem Modifies.of_block_subset {b₁ l₁ b₂ l₂ : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hlo : b₂ ≤ b₁) (hhi : b₁ + l₁ ≤ b₂ + l₂)
    (h : Modifies (Block.mk b₁ l₁).footprint m₁ m₂) :
    Modifies (Block.mk b₂ l₂).footprint m₁ m₂ :=
  h.mono (Block.footprint_subset hlo hhi)

/-- Writes within the union of two sub-blocks satisfy `Modifies` for any enclosing block. -/
theorem Modifies.of_union_block_subset {b₁ l₁ b₂ l₂ b l : ℕ} {m m' : ℕ → ℕ}
    (h₁ : b ≤ b₁) (h₁' : b₁ + l₁ ≤ b + l) (h₂ : b ≤ b₂) (h₂' : b₂ + l₂ ≤ b + l)
    (hm : Modifies ((Block.mk b₁ l₁).footprint ∪ (Block.mk b₂ l₂).footprint) m m') :
    Modifies (Block.mk b l).footprint m m' :=
  hm.mono (Finset.union_subset (Block.footprint_subset h₁ h₁')
    (Block.footprint_subset h₂ h₂'))

/-- An equality frame retains every assertion whose finite support it covers. Read-only views
may overlap; only the required equality on their live cells matters. -/
theorem HeapAssertion.keep {P : HeapAssertion} {before after : ℕ → ℕ} {reads : Set ℕ}
    (h : P.holds before) (hf : Set.EqOn after before reads)
    (hspan : (P.footprint : Set ℕ) ⊆ reads) : P.holds after :=
  P.supported (fun _ ha => (hf (hspan ha)).symm) h

/-- Exact block readback survives an equality frame containing the block. -/
theorem Block.Realizes.keep {b : Block} {before after : ℕ → ℕ}
    {values : Fin b.length → ℕ} {reads : Set ℕ}
    (h : b.Realizes before values) (hf : Set.EqOn after before reads)
    (hspan : Set.Ico b.base (b.base + b.length) ⊆ reads) : b.Realizes after values := by
  apply HeapAssertion.keep (P := HeapAssertion.array b.base b.length values) h hf
  intro a ha
  exact hspan (Block.mem_footprint.mp ha)

/-- List readback survives an equality frame containing its occupied cells. -/
theorem Block.HoldsList.keep {base : ℕ} {xs : List ℕ} {before after : ℕ → ℕ}
    {reads : Set ℕ} (h : Block.HoldsList base xs before)
    (hf : Set.EqOn after before reads)
    (hspan : Set.Ico base (base + xs.length) ⊆ reads) : Block.HoldsList base xs after :=
  Block.Realizes.keep h hf hspan

/-- Retain an existing semantic memory view using an equality frame. The tactic only discharges
containment of its support; the caller supplies the view and the actual memory frame. -/
scoped syntax (name := ramKeepFrame) "ram_keep " term " using " term : tactic

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| ram_keep $h:term using $hf:term) => withMainContext do
    let supplied ← Term.elabTerm hf none
    let (proof, frameType) ← forallTelescopeReducing (← inferType supplied) fun xs conclusion => do
      unless xs.size == 2 do
        throwError "expected a memory equality with one address and one region premise"
      let some (_, lhs, rhs) := conclusion.eq? |
        throwError "expected a memory equality"
      let predicate ← mkLambdaFVars #[xs[0]!] (← inferType xs[1]!)
      let reads ← mkAppM ``Set.ofPred #[predicate]
      let after ← mkLambdaFVars #[xs[0]!] lhs
      let before ← mkLambdaFVars #[xs[0]!] rhs
      let frameType ← mkAppM ``Set.EqOn #[after, before, reads]
      let proof ← mkLambdaFVars xs (mkAppN supplied xs)
      let .lam n domain body _ := proof | throwError "expected an address binder"
      return (Expr.lam n domain body .implicit, frameType)
    let name ← mkFreshUserName `ramKeepFrame
    let (_, goal) ← (← getMainGoal).note name proof (some frameType)
    replaceMainGoal [goal]
    let frame := mkIdent name
    let containment ← `(tactic|
      (intro a ha
       simp only [Finset.mem_coe, Block.mem_footprint, Block.Owns,
         Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Iio, Set.mem_Ici, Set.mem_union,
         Set.mem_inter_iff,
         List.length_map, List.length_reverse, List.length_nil, List.length_cons] at ha ⊢
       omega))
    evalTactic (← `(tactic| first
      | exact HeapAssertion.keep $h $frame (by $containment:tactic)
      | exact Block.HoldsList.keep $h $frame (by $containment:tactic)
      | exact Block.Realizes.keep $h $frame (by $containment:tactic)
      | exact ($h).keep $frame (by $containment:tactic) (by $containment:tactic)))

/-- Retain a block or list through one actual store outside its occupied interval. This uses
`Block.Realizes.update_of_not_owns`; the dirty cell's stored value is unrestricted. -/
scoped syntax (name := ramKeepStores) "ram_keep " term : tactic

macro_rules
  | `(tactic| ram_keep $h:term) => `(tactic| first
    | exact $h
    | exact Block.Realizes.update_of_not_owns (by ram_keep $h) (by
        intro ha
        simp only [Block.Owns, List.length_map, List.length_reverse,
          List.length_append, List.length_singleton, List.length_nil, List.length_cons] at ha
        omega) _)

end Cslib.WordRAM
