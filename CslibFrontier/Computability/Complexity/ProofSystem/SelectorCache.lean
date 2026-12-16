/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.SelectorResidual
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Cache cardinality for exhaustive selector branching

An adaptive branch rule may choose any unassigned selector at each partial state. If the
cache contains the initial key and the keys of both children of the chosen branch at every
cached partial state, it contains the key of every complete assignment. If equal keys imply
that the residuals match under `SelectorResidual.Renames`, these complete assignments give
`2 ^ n` distinct keys.

## Main declarations

* `Closed` states the initial-key and two-outcome closure conditions.
* `card_ge_two_pow` gives the lower bound for keys that respect `SelectorResidual.Renames`.

Adapted from Ilakkuvaselvi Manoharan's
[`SatRenamingCache.exponentialRenamedKeys`](https://github.com/ilakkmanoharan/LemmaPilot-evidence/blob/a4b6be7d065ab797dac7c3460eab0f260081fbc7/research/pnp-resolution-replay/SatRenamingCache.lean#L552-L583),
using Frontier's clause-aware renaming relation and a finite set of cache keys.
-/

public section

namespace Cslib.Logic.PL.CNF.SelectorCache

open SelectorResidual (Renames State Vertex eq_of_renames residual)

/-- The cache contains the initial key and, at every cached unfinished selector state, the
keys of both Boolean outcomes for some unassigned selector. The choice can depend on the
state. -/
structure Closed {n : Nat} {Key : Type*} (key : CNF (Vertex n) → Key)
    (keys : Finset Key) : Prop where
  root_mem : key (residual (fun _ => none)) ∈ keys
  children_mem : ∀ s : State n, key (residual s) ∈ keys → (∃ i, s i = none) →
    ∃ i, s i = none ∧ ∀ b : Bool, key (residual (Function.update s i (some b))) ∈ keys

private def unassigned {n : Nat} (s : State n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => s i = none)

private theorem unassigned_update {n : Nat} (s : State n) (i : Fin n) (b : Bool) :
    unassigned (Function.update s i (some b)) = (unassigned s).erase i := by
  ext j
  by_cases same : j = i <;> simp [unassigned, same]

private theorem complete_mem {n : Nat} {Key : Type*} {key : CNF (Vertex n) → Key}
    {keys : Finset Key} (cache : Closed key keys) (bits : Fin n → Bool) :
    key (residual (fun i => some (bits i))) ∈ keys := by
  classical
  have reach (remaining : Nat) : ∀ s : State n, (unassigned s).card = remaining →
      key (residual s) ∈ keys → (∀ i b, s i = some b → bits i = b) →
      key (residual (fun i => some (bits i))) ∈ keys := by
    induction remaining using Nat.strongRecOn with
    | ind remaining ih =>
      intro s count cached agrees
      by_cases unfinished : ∃ i, s i = none
      · obtain ⟨i, missing, children⟩ := cache.children_mem s cached unfinished
        have mem : i ∈ unassigned s := by simpa [unassigned] using missing
        have decreases : (unassigned (Function.update s i (some (bits i)))).card < remaining := by
          rw [unassigned_update, ← count]
          exact Finset.card_erase_lt_of_mem mem
        refine ih _ decreases _ rfl (children (bits i)) ?_
        intro j b value
        by_cases same : j = i
        · subst j
          simpa using value
        · exact agrees j b (by simpa [same] using value)
      · have complete : s = fun i => some (bits i) := by
          funext i
          cases value : s i with
          | none => exact (unfinished ⟨i, value⟩).elim
          | some b => rw [agrees i b value]
        exact complete ▸ cached
  exact reach _ _ rfl cache.root_mem (by simp)

/-- A cache closed under exhaustive selector branching has at least `2 ^ n` distinct keys
if key equality implies that the residuals match under injective relabeling and clause and
literal permutations. -/
theorem card_ge_two_pow {n : Nat} {Key : Type*} {key : CNF (Vertex n) → Key}
    {keys : Finset Key} (sound : ∀ f g, key f = key g → Renames f g)
    (cache : Closed key keys) : 2 ^ n ≤ keys.card := by
  let label : (Fin n → Bool) ↪ Key :=
    ⟨fun bits => key (residual (fun i => some (bits i))), by
      intro a b sameKey
      have sameState := eq_of_renames (sound _ _ sameKey)
      funext i
      exact Option.some.inj (congrFun sameState i)⟩
  have covered : Finset.univ.map label ⊆ keys := by
    intro k mem
    obtain ⟨bits, _, rfl⟩ := Finset.mem_map.mp mem
    exact complete_mem cache bits
  simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] using Finset.card_le_card covered

end Cslib.Logic.PL.CNF.SelectorCache
