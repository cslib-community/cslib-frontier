/-
Copyright (c) 2026 Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Foundations.Combinatorics.Packing.Bins
public import CslibFrontier.Foundations.Combinatorics.Packing.DyadicSeats
public import CslibFrontier.Foundations.Combinatorics.Packing.PrefixSum
import Mathlib.Tactic.FinCases

/-! Checked instances of the packing kit through ordinary `module` imports: a key-ordered layout
in which an empty block shares a key, the bin and stock theorems on small instances, and the
dyadic buckets and the canonical seating of a small set. -/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.Packing

open Cslib.Packing Finset

/-! ### Key-ordered layout

Blocks of sizes `2, 0, 1` with keys `1, 1, 0`: the empty block `1` shares its key with block `0`,
which the layout allows. Block `2` has the smallest key and comes first. -/

private def v : Fin 3 → ℕ := ![2, 0, 1]
private def key : Fin 3 → ℕ := ![1, 1, 0]

private theorem hkey : Set.InjOn key {j | v j ≠ 0} := by
  have h : ∀ i j : Fin 3, v i ≠ 0 → v j ≠ 0 → key i = key j → i = j := by decide
  exact fun i hi j hj => h i j hi hj

/-- The unit `a` of block `j`. -/
private def u (j : Fin 3) (a : ℕ) (h : a < v j := by decide) : Σ j, Fin (v j) := ⟨j, a, h⟩

example : (pack hkey (u 2 0) : ℕ) = 0 ∧ (pack hkey (u 0 0) : ℕ) = 1 ∧
    (pack hkey (u 0 1) : ℕ) = 2 := by
  simp only [val_pack_apply, offset, u]
  decide

/-- Units of the same block keep their order. -/
example : pack hkey (u 0 0) < pack hkey (u 0 1) :=
  (pack_lt_pack_iff hkey).mpr (.inr ⟨rfl, by decide⟩)

/-- On `Fin m` in its own order the layout is Mathlib's. -/
example (v : Fin 4 → ℕ) (u : Σ j, Fin (v j)) :
    pack (key := id) (Set.injOn_id _) u = finSigmaFinEquiv u := by
  rw [pack_id_eq_finSigmaFinEquiv]

/-! ### Bins and stocks -/

/-- Three items of size `2` and one bin of capacity `3`: some assignment places at least
`min 6 3 - 2 = 1` unit, hence one item. -/
example : ∃ p : Fin 3 → Option Unit, (∀ d, ∑ i with p i = some d, 2 ≤ 3) ∧
    1 ≤ #{i | (p i).isSome} := by
  obtain ⟨p, -, hcap, hmin⟩ :=
    exists_assignment_to_bins (fun _ : Fin 3 => 2) (fun _ : Unit => 3) (B := 2) fun _ => le_rfl
  refine ⟨p, hcap, ?_⟩
  simp only [sum_const, card_univ, Fintype.card_fin, Fintype.card_unit, smul_eq_mul] at hmin
  have : #({d | 0 < 3} : Finset Unit) = 1 := by decide
  omega

/-- Elements `0, 1, 2` with keys `0, 0, 1` go into the disjoint stocks `{a, b}` and `{c}`. -/
example : ∃ f : Fin 3 ↪ Fin 3, ∀ a, f a ∈ (![{0, 1}, {2}] : Fin 2 → Finset (Fin 3))
    (![0, 0, 1] a) := by
  refine exists_embedding_mem_of_card_fiber_le _ _ ?_ (by decide)
  unfold Pairwise Function.onFun
  decide

/-! ### Dyadic seats

Charges `1, 2, 3, 4` total `10`. Buckets: `⌈log₂ 1⌉ = 0`, `⌈log₂ 2⌉ = 1`, and charges `3`, `4`
share bucket `2`, which has `min 4 (20 / 4) = 4` seats. -/

example : #(bucket ![1, 2, 3, 4] 2) = 2 ∧ seats 4 10 2 = 4 := by
  decide

example : #(bucket ![1, 2, 3, 4] 2) ≤ seats (Fintype.card (Fin 4)) 10 2 :=
  card_bucket_le_seats (by decide) (by decide) 2

/-- The seating `1, 3, ⊤` of `{1, 3}` on three seats. -/
private def seating : Fin 3 → WithTop ℕ := ![(1 : ℕ), (3 : ℕ), ⊤]

private theorem orderedSeats_seating : OrderedSeats {1, 3} seating where
  monotone := by
    have h : ∀ i j : Fin 3, i ≤ j → seating i ≤ seating j := by decide
    exact h
  exists_eq_iff x := by
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp_all [seating]
    · intro hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨0, rfl⟩
      · exact ⟨1, by simp_all [seating]⟩
  injOn := by decide

/-- It is the only ordered seating of `{1, 3}` on three seats. -/
example (f : Fin 3 → WithTop ℕ) (hf : OrderedSeats {1, 3} f) : f = seating :=
  (existsUnique_orderedSeats {1, 3} (by decide)).unique hf orderedSeats_seating

end CslibFrontierTests.Packing
