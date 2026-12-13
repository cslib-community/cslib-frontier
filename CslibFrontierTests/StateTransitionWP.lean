/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.Realization.Basic
import CslibFrontier.DataStructure.Stack.Memory
import CslibFrontier.DataStructure.StateTransition.LinkCongr
import CslibFrontier.DataStructure.StateTransition.WP

/-!
# Tests for `StateTransitionSpec`: weakest preconditions, `client_simps`, and link congruence

Regressions and concrete witnesses across:
- `WP` (bounded stack admissibility and array-stack memory cost)
- `client_simps` (generic deterministic specs and `Memory.spec`)
- `LinkCongr` (complete linked-run transport and charged-history distinction)
-/

set_option linter.privateModule false

namespace CslibFrontierTests.StateTransitionWP

section WP

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.StateTransitionSpec

private abbrev S : StateTransitionSpec := Stack.spec 8 2

private def client : S.Client (Option ℕ) := do
  S.call (.push 1)
  S.call (.push 2)
  S.call .pop

-- Admissible from empty stack (`some 2`, `[1]`, cost `3`), inadmissible from full stack `[7, 8]`.
example : S.wp (fun _ _ => 1) client (fun a s t => a = some 2 ∧ s = [1] ∧ t = 3) [] := by
  simp [client, wp_bind, Fits]

example : ¬S.wp (fun _ _ => 1) client (fun _ _ _ => True) [7, 8] := by
  simp [client, wp_bind]

-- Array-stack `push` over `Memory.spec 8`.
example : (Memory.spec 8).wp Memory.charge (Stack.Memory.push ⟨⟨0, 1⟩, ⟨1, 2⟩⟩ 5)
    (fun _ s t => s.mem 0 = 1 ∧ s.mem 1 = 5 ∧ t = 3) ⟨fun _ => 0, 3⟩ :=
  (wp_iff _ _ _).mpr ⟨by decide, by decide⟩

end WP

section ClientSimps

open Cslib.DataStructure.StateTransitionSpec Cslib.WordRAM.Realization

variable {D : Cslib.DataStructure.StateTransitionSpec}
  {f : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn f]

example (p : D.Client ℕ) (k : ℕ → D.Client Bool) (s : D.State) :
    D.clientState s (p >>= k) = D.clientState (D.clientState s p) (k (D.clientResult s p)) := by
  simp only [client_simps]

example (p : D.Client ℕ) (s : D.State) :
    D.clientResult s (do let x ← p; pure (x + 1)) = D.clientResult s p + 1 := by
  simp only [client_simps]

example (p : D.Client ℕ) (s : D.State) :
    D.clientHistory s (do let _ ← p; pure 0) = D.clientHistory s p := by
  simp only [client_simps, List.append_nil]

example (p : D.Client ℕ) (k : ℕ → D.Client ℕ) (s : D.State) (c : D.State → D.Op → ℕ) :
    D.totalCost c s (D.clientHistory s (p >>= k)) =
      D.totalCost c s (D.clientHistory s p) +
        D.totalCost c (D.clientState s p) (D.clientHistory (D.clientState s p)
          (k (D.clientResult s p))) := by
  simp only [client_simps]

example (p : D.Client ℕ) (k : ℕ → D.Client ℕ) (s : D.State) :
    D.ValidHistory s (D.clientHistory s (p >>= k)) ↔
      D.ValidHistory s (D.clientHistory s p) ∧
        D.ValidHistory (D.clientState s p)
          (D.clientHistory (D.clientState s p) (k (D.clientResult s p))) := by
  simp only [client_simps]

example (w : ℕ) (p : Cslib.DataStructure.Memory.Prog Unit)
    (k : Unit → Cslib.DataStructure.Memory.Prog ℕ) (s : Cslib.DataStructure.Memory.State) :
    (Cslib.DataStructure.Memory.spec w).ValidHistory s
        ((Cslib.DataStructure.Memory.spec w).clientHistory s (p >>= k)) ↔
      (Cslib.DataStructure.Memory.spec w).ValidHistory s
          ((Cslib.DataStructure.Memory.spec w).clientHistory s p) ∧
        (Cslib.DataStructure.Memory.spec w).ValidHistory
          ((Cslib.DataStructure.Memory.spec w).clientState s p)
          ((Cslib.DataStructure.Memory.spec w).clientHistory
            ((Cslib.DataStructure.Memory.spec w).clientState s p) (k ())) := by
  simp only [client_simps]

example (w : ℕ) (p : Cslib.DataStructure.Memory.Prog Unit)
    (k : Unit → Cslib.DataStructure.Memory.Prog ℕ) (s : Cslib.DataStructure.Memory.State) :
    (Cslib.DataStructure.Memory.spec w).clientState s (p.bind k) =
      (Cslib.DataStructure.Memory.spec w).clientState
        ((Cslib.DataStructure.Memory.spec w).clientState s p) (k ()) := by
  simp only [client_simps]

example (p : Cslib.DataStructure.Memory.Prog Unit)
    (k : Unit → Cslib.DataStructure.Memory.Prog ℕ) (s : Cslib.DataStructure.Memory.State) :
    memoryCost (p >>= k) s =
      memoryCost p s + memoryCost (k ()) ((Cslib.DataStructure.Memory.spec 0).clientState s p) := by
  simp only [client_simps]

end ClientSimps

section LinkCongr

open Cslib.DataStructure

-- Result-staging wrapper preserves complete adaptive run, while an extra read changes history.
example (w : ℕ) (s : Memory.State) :
    (Memory.spec w).runClient s
      (link (D := Memory.spec w) (E := Memory.spec w)
        (fun o => do let a ← PFunctor.FreeM.lift o; pure a)
        (do let v ← Memory.read 1; Memory.write 2 (v + 1); Memory.read 2)) =
      (s.mem 1 + 1, ⟨Function.update s.mem 2 (s.mem 1 + 1), s.frontier⟩,
        [Memory.Op.read 1, Memory.Op.write 2 (s.mem 1 + 1), Memory.Op.read 2]) := by
  have hmethods : ∀ t (o : Memory.Op),
      (Memory.spec w).runClient t (PFunctor.FreeM.lift o) =
        (Memory.spec w).runClient t (do let a ← PFunctor.FreeM.lift o; pure a) := by
    intro t o
    change (Memory.spec w).runClient t (PFunctor.FreeM.lift o) =
      (Memory.spec w).runClient t ((PFunctor.FreeM.lift o).bind fun a => .pure a)
    rw [StateTransitionSpec.runClient_bind]
    rfl
  rw [← StateTransitionSpec.runClient_link_congr _ _ hmethods]
  rfl

example (w : ℕ) (s : Memory.State) :
    (Memory.spec w).runClient s (Memory.read 1) ≠
      (Memory.spec w).runClient s (do let _ ← Memory.read 1; Memory.read 1) := by
  intro h
  have hlength := congrArg (fun r : ℕ × Memory.State × List Memory.Op => r.2.2.length) h
  change 1 = 2 at hlength
  omega

end LinkCongr

end CslibFrontierTests.StateTransitionWP
