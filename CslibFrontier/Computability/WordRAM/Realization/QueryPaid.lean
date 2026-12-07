/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Absorb

/-!
# Clients that issue a query on every path

A loop body that issues at least one memory query on every path pays for its own loop control
(`Realizes.iterate₀`, `Realizes.while₀`). These rules derive `1 ≤ memoryCost p s` from the client
syntax: a query, a sequence one of whose parts queries (on every outcome, for the continuation),
or a conditional both of whose branches query. `realize` applies them structurally, together with
local `1 ≤ memoryCost` facts for certified sub-calls.

## Main results

* `one_le_memoryCost_lift`, `one_le_memoryCost_bind_left`, `one_le_memoryCost_bind_right`,
  `one_le_memoryCost_ite`, `one_le_memoryCost_map`: the structural rules.

The rules are original infrastructure over `memoryCost`.
-/

@[expose] public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure

variable {α β : Type}

/-- A query costs at least one unit. -/
theorem one_le_memoryCost_lift (o : Memory.Op) (s : Memory.State) :
    1 ≤ memoryCost (PFunctor.FreeM.lift (P := ⟨Memory.Op, Memory.Op.Result⟩) o) s :=
  one_le_memoryCost_liftBind o _ s

/-- A sequence whose first part queries. -/
theorem one_le_memoryCost_bind_left {p : Memory.Prog α} {q : α → Memory.Prog β}
    {s : Memory.State} (h : 1 ≤ memoryCost p s) : 1 ≤ memoryCost (p >>= q) s := by
  rw [memoryCost_bind']
  omega

/-- A sequence whose continuation queries on every outcome. -/
theorem one_le_memoryCost_bind_right {p : Memory.Prog α} {q : α → Memory.Prog β}
    {s : Memory.State} (h : ∀ a t, 1 ≤ memoryCost (q a) t) : 1 ≤ memoryCost (p >>= q) s := by
  rw [memoryCost_bind']
  have := h ((Memory.spec 0).clientResult s p) ((Memory.spec 0).clientState s p)
  omega

/-- A conditional both of whose branches query. -/
theorem one_le_memoryCost_ite {c : Prop} [Decidable c] {p q : Memory.Prog α} {s : Memory.State}
    (hp : c → 1 ≤ memoryCost p s) (hq : ¬c → 1 ≤ memoryCost q s) :
    1 ≤ memoryCost (if c then p else q) s := by
  split
  · exact hp ‹_›
  · exact hq ‹_›

/-- A mapped client queries when the client does. -/
theorem one_le_memoryCost_map {f : α → β} {p : Memory.Prog α} {s : Memory.State}
    (h : 1 ≤ memoryCost p s) : 1 ≤ memoryCost (f <$> p) s := by
  rwa [memoryCost_map]

end Cslib.WordRAM.Realization
