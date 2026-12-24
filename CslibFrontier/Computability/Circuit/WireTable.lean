/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Local
public import CslibFrontier.Computability.Circuit.Topology

/-!
# Materialized wire-labelling tables

Given a circuit topology `τ : Circuit.Topology n m s`, a wire-labelling round
`step : (Wire n s → α) → Wire n s → α`, and an initial constant value `init : α`,
`Cslib.Circuits.wireTable` materializes the `n + s`-round iterate
`step^[n + s] (fun _ => init)` into a `Vector α (n + s)` indexed by `Cslib.Circuits.Wire.toNat`.

When `τ.IsOrdered` holds (decided via `Cslib.Circuits.Circuit.Topology.instDecidableIsOrdered` in
`O(s + ∑ g, τ.arity g)` wire-index comparisons), `wireTable` runs a single forward pass over the
`n + s` wires, performing `n + s` vector writes and `n + s` calls to `step`; agreement with
`step^[n + s] (fun _ => init)` holds whenever `IsLocal step` (`Cslib.Circuits.getElem_wireTable`).
When `τ` is not ordered, `wireTable` runs `n + s` materialized synchronous `Vector` rounds,
performing `n + s` initial writes plus `(n + s) ^ 2` vector writes and `(n + s) ^ 2` calls to
`step`, matching `step^[n + s] (fun _ => init)` unconditionally. In both branches, each wire read
performed by `step` through its lookup callback is an `O(1)` table lookup, and the total number of
table reads and runtime depend on the reads and per-wire work performed by `step`.

## Main definitions

* `Cslib.Circuits.wireTable`: materialized wire table computing `n + s` rounds of a wire-labelling
  step.

## Main results

* `Cslib.Circuits.getElem_wireTable`: indexing `wireTable` at `w.toNat` equals
  `step^[n + s] (fun _ => init) w` whenever `step` is local on ordered topologies.
-/

public section

namespace Cslib.Circuits

private def topoTable {α : Type*} {n s : ℕ}
    (step : (Wire n s → α) → Wire n s → α) (init : α) :
    (rem i : ℕ) → i + rem = n + s → Vector α i → Vector α (n + s)
  | 0, _, hi, acc => acc.cast hi
  | rem + 1, i, hi, acc =>
    let read : Wire n s → α := fun w =>
      let idx := w.toNat
      if h : idx < i then acc[idx] else init
    let val := step read (Wire.ofNat i (by omega))
    topoTable step init rem (i + 1) (by omega) (acc.push val)

private theorem getElem_topoTable {α : Type*} {n s : ℕ}
    (step : (Wire n s → α) → Wire n s → α) (init : α)
    (hLoc : IsLocal step) {A : Wire n s → α} (hA : step A = A) :
    ∀ (rem i : ℕ) (hi : i + rem = n + s) (acc : Vector α i),
      (∀ j (hj : j < i), acc[j] = A (Wire.ofNat j (by omega))) →
      ∀ j (hj : j < n + s),
        (topoTable step init rem i hi acc)[j] = A (Wire.ofNat j hj)
  | 0, i, hi, acc, hacc, j, hj => by
    simpa [topoTable] using hacc j (by omega)
  | rem + 1, i, hi, acc, hacc, j, hj => by
    dsimp only [topoTable]
    refine getElem_topoTable step init hLoc hA rem (i + 1) (by omega) _ (fun k hk => ?_) j hj
    by_cases hlt : k < i
    · rw [Vector.getElem_push_lt hlt]
      exact hacc k hlt
    · have hkeq : k = i := by omega
      subst hkeq
      rw [Vector.getElem_push_eq, ← congrFun hA]
      refine hLoc _ A (Wire.ofNat k (by omega)) fun v hv => ?_
      have hlt' : v.toNat < k := by
        simpa only [Wire.toNat_ofNat] using hv
      simp only [hlt', ↓reduceDIte, hacc v.toNat hlt', Wire.ofNat_toNat]

private def roundsTable {α : Type*} {n s : ℕ}
    (step : (Wire n s → α) → Wire n s → α) :
    ℕ → Vector α (n + s) → Vector α (n + s)
  | 0, cur => cur
  | r + 1, cur =>
    let read : Wire n s → α := fun w => cur[w.toNat]'w.toNat_lt
    roundsTable step r
      (Vector.ofFn fun idx : Fin (n + s) => step read (Wire.ofNat idx.val idx.isLt))

private theorem getElem_roundsTable {α : Type*} {n s : ℕ}
    (step : (Wire n s → α) → Wire n s → α) :
    ∀ (r : ℕ) (cur : Vector α (n + s)) (w : Wire n s),
      (roundsTable step r cur)[w.toNat]'w.toNat_lt =
        step^[r] (fun v => cur[v.toNat]'v.toNat_lt) w
  | 0, cur, w => rfl
  | r + 1, cur, w => by
    rw [roundsTable, getElem_roundsTable step r, Function.iterate_succ_apply]
    exact congrFun (congrArg (step^[r]) (funext fun v => by
      simp only [Vector.getElem_ofFn, Wire.ofNat_toNat])) w

/-- Materialize `n + s` rounds of `step` from the constant `init` labelling into a `Vector`
indexed by wire number.

* **Ordering test (`τ.IsOrdered`):** scans gate argument wires using `τ.IsOrdered` decidability in
  `O(s + ∑ g, τ.arity g)` wire-index comparisons (short-circuiting on the first out-of-order wire).
* **Ordered fast path (`τ.IsOrdered`):** runs a single forward pass performing `n + s` vector
  writes and `n + s` invocations of `step`, supplying a lookup callback that answers each wire read
  in `O(1)` time (returning `init` for any wire at or above the current index). Agreement with
  `step^[n + s] (fun _ => init)` requires `IsLocal step` (`getElem_wireTable`), since a non-local
  step reading a higher-numbered wire observes `init` in a single pass rather than that wire's
  updated value across synchronous rounds.
* **Unordered fallback (`¬ τ.IsOrdered`):** initializes a constant `Vector` of length `n + s` and
  runs `n + s` materialized synchronous `Vector` rounds, performing `n + s` initial writes plus
  `(n + s) ^ 2` vector writes and `(n + s) ^ 2` invocations of `step`, supplying a lookup callback
  that answers each wire read in `O(1)` time from the previous round's vector and matching
  `step^[n + s] (fun _ => init)` unconditionally.

In both branches, the topology arities bound only the ordering test above, not the table reads made
by an arbitrary `step` callback; total table reads and runtime additionally depend on how many
wires `step` reads through its lookup callback and what work `step` performs per wire. -/
def wireTable {α : Type*} {n m s : ℕ} (τ : Circuit.Topology n m s)
    (step : (Wire n s → α) → Wire n s → α) (init : α) : Vector α (n + s) :=
  if τ.IsOrdered then
    topoTable step init (n + s) 0 (Nat.zero_add _) ⟨Array.emptyWithCapacity (n + s), rfl⟩
  else
    roundsTable step (n + s) (Vector.replicate (n + s) init)

/-- Reading `wireTable τ step init` at any wire agrees with `step^[n + s] (fun _ => init)`
whenever `step` is local on ordered topologies. -/
theorem getElem_wireTable {α : Type*} {n m s : ℕ} (τ : Circuit.Topology n m s)
    (step : (Wire n s → α) → Wire n s → α) (init : α)
    (hLocal : τ.IsOrdered → IsLocal step) (w : Wire n s) :
    (wireTable τ step init)[w.toNat]'w.toNat_lt = step^[n + s] (fun _ => init) w := by
  unfold wireTable
  split_ifs with h
  · have hLoc := hLocal h
    have hfix := hLoc.isFixed_iterate (fun _ => init)
    simpa only [Wire.ofNat_toNat] using
      getElem_topoTable step init hLoc hfix (n + s) 0 (Nat.zero_add _)
        ⟨Array.emptyWithCapacity (n + s), rfl⟩ (fun _ hj => absurd hj (Nat.not_lt_zero _))
        w.toNat w.toNat_lt
  · simpa only [Vector.getElem_replicate] using
      getElem_roundsTable step (n + s) (Vector.replicate (n + s) init) w

end Cslib.Circuits
end
