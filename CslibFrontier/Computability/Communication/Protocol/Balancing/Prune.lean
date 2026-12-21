/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Protocol
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# One-hole protocol contexts, hole pruning, and reachability recombination

This module provides the context-pruning and two-bit reachability recombination machinery used by
`CslibFrontier.Computability.Communication.Protocol.Balancing` to balance deterministic two-party
communication protocols.

A one-hole context `ProtocolCtx X Y Z` represents a protocol tree with a single hole along a chosen
spine. Given a context `C`, the Boolean reachability predicates `C.aliceReaches` and `C.bobReaches`
test whether Alice's or Bob's input follows the path to the hole. When Alice (or Bob) owns at least
one node on the spine (`C.hasAlice = true` or `C.hasBob = true`), `C.pruneHoleAlice` (respectively
`C.pruneHoleBob`) deletes the hole and collapses the lowest node owned by that player, yielding a
protocol of at most `C.sideLeafCount` leaves that agrees with `C.plug q` whenever that player's
input leaves the spine. `C.recombine` then tests reachability in at most two bits before branching
to the pruned contexts or the plugged subprotocol.

## Main definitions

* `Cslib.Communication.ProtocolCtx`: one-hole contexts for deterministic two-party protocols.
* `Cslib.Communication.ProtocolCtx.plug`, `Cslib.Communication.ProtocolCtx.comp`,
  `Cslib.Communication.ProtocolCtx.sideLeafCount`: plugging, composition, and off-spine leaf count.
* `Cslib.Communication.ProtocolCtx.aliceReaches`, `Cslib.Communication.ProtocolCtx.bobReaches`,
  `Cslib.Communication.ProtocolCtx.hasAlice`, `Cslib.Communication.ProtocolCtx.hasBob`: spine
  reachability and speaker-presence predicates.
* `Cslib.Communication.ProtocolCtx.pruneHoleAlice`,
  `Cslib.Communication.ProtocolCtx.pruneHoleBob`: hole pruning for inputs diverging from the spine.
* `Cslib.Communication.ProtocolCtx.recombine`: two-bit reachability recombination of a context with
  a replacement subprotocol and balanced off-spine branches.

## Main results

* `Cslib.Communication.ProtocolCtx.leafCount_pruneHoleAlice_le`,
  `Cslib.Communication.ProtocolCtx.leafCount_pruneHoleBob_le`: leaf-count bounds for hole pruning.
* `Cslib.Communication.ProtocolCtx.run_pruneHoleAlice`,
  `Cslib.Communication.ProtocolCtx.run_pruneHoleBob`: semantic agreement off the spine.
* `Cslib.Communication.ProtocolCtx.leafCount_recombine_le`,
  `Cslib.Communication.ProtocolCtx.depth_recombine_le`,
  `Cslib.Communication.ProtocolCtx.run_recombine`: leaf, depth, and semantic preservation for
  reachability recombination.
-/

public section

namespace Cslib.Communication

/-- A one-hole context for deterministic two-party protocols, recording the sibling subprotocols
along a path from the root to the hole. -/
inductive ProtocolCtx (X Y Z : Type*) : Type _ where
  /-- The empty context (just the hole). -/
  | hole : ProtocolCtx X Y Z
  /-- Alice sends `send`, with the hole in the `false` branch and sibling `p₁` in the `true`
  branch. -/
  | aliceLeft (send : X → Bool) (C : ProtocolCtx X Y Z) (p₁ : Protocol X Y Z) : ProtocolCtx X Y Z
  /-- Alice sends `send`, with sibling `p₀` in the `false` branch and the hole in the `true`
  branch. -/
  | aliceRight (send : X → Bool) (p₀ : Protocol X Y Z) (C : ProtocolCtx X Y Z) : ProtocolCtx X Y Z
  /-- Bob sends `send`, with the hole in the `false` branch and sibling `p₁` in the `true`
  branch. -/
  | bobLeft (send : Y → Bool) (C : ProtocolCtx X Y Z) (p₁ : Protocol X Y Z) : ProtocolCtx X Y Z
  /-- Bob sends `send`, with sibling `p₀` in the `false` branch and the hole in the `true`
  branch. -/
  | bobRight (send : Y → Bool) (p₀ : Protocol X Y Z) (C : ProtocolCtx X Y Z) : ProtocolCtx X Y Z

namespace ProtocolCtx

variable {X Y Z : Type*}

/-- Plug a protocol `q` into the hole of context `C`. -/
@[expose] def plug : ProtocolCtx X Y Z → Protocol X Y Z → Protocol X Y Z
  | .hole, q => q
  | .aliceLeft send C p₁, q => .alice send (C.plug q) p₁
  | .aliceRight send p₀ C, q => .alice send p₀ (C.plug q)
  | .bobLeft send C p₁, q => .bob send (C.plug q) p₁
  | .bobRight send p₀ C, q => .bob send p₀ (C.plug q)

/-- Compose two one-hole contexts by plugging `C₂` into the hole of `C₁`. -/
@[expose] def comp : ProtocolCtx X Y Z → ProtocolCtx X Y Z → ProtocolCtx X Y Z
  | .hole, C₂ => C₂
  | .aliceLeft send C₁ p₁, C₂ => .aliceLeft send (C₁.comp C₂) p₁
  | .aliceRight send p₀ C₁, C₂ => .aliceRight send p₀ (C₁.comp C₂)
  | .bobLeft send C₁ p₁, C₂ => .bobLeft send (C₁.comp C₂) p₁
  | .bobRight send p₀ C₁, C₂ => .bobRight send p₀ (C₁.comp C₂)

/-- Total number of leaves in all off-spine sibling subprotocols of `C`. -/
@[expose] def sideLeafCount : ProtocolCtx X Y Z → ℕ
  | .hole => 0
  | .aliceLeft _ C p₁ => C.sideLeafCount + p₁.leafCount
  | .aliceRight _ p₀ C => p₀.leafCount + C.sideLeafCount
  | .bobLeft _ C p₁ => C.sideLeafCount + p₁.leafCount
  | .bobRight _ p₀ C => p₀.leafCount + C.sideLeafCount

/-- Whether Alice's input `x` takes the spine branch at every Alice node of `C`. -/
@[expose] def aliceReaches : ProtocolCtx X Y Z → X → Bool
  | .hole, _ => true
  | .aliceLeft send C _, x => !(send x) && C.aliceReaches x
  | .aliceRight send _ C, x => send x && C.aliceReaches x
  | .bobLeft _ C _, x => C.aliceReaches x
  | .bobRight _ _ C, x => C.aliceReaches x

/-- Whether Bob's input `y` takes the spine branch at every Bob node of `C`. -/
@[expose] def bobReaches : ProtocolCtx X Y Z → Y → Bool
  | .hole, _ => true
  | .aliceLeft _ C _, y => C.bobReaches y
  | .aliceRight _ _ C, y => C.bobReaches y
  | .bobLeft send C _, y => !(send y) && C.bobReaches y
  | .bobRight send _ C, y => send y && C.bobReaches y

/-- Whether `C` contains at least one Alice node along its spine. -/
@[expose] def hasAlice : ProtocolCtx X Y Z → Bool
  | .hole => false
  | .aliceLeft _ _ _ => true
  | .aliceRight _ _ _ => true
  | .bobLeft _ C _ => C.hasAlice
  | .bobRight _ _ C => C.hasAlice

/-- Whether `C` contains at least one Bob node along its spine. -/
@[expose] def hasBob : ProtocolCtx X Y Z → Bool
  | .hole => false
  | .aliceLeft _ C _ => C.hasBob
  | .aliceRight _ _ C => C.hasBob
  | .bobLeft _ _ _ => true
  | .bobRight _ _ _ => true

private def swap : ProtocolCtx X Y Z → ProtocolCtx Y X Z
  | .hole => .hole
  | .aliceLeft send C p₁ => .bobLeft send C.swap p₁.swap
  | .aliceRight send p₀ C => .bobRight send p₀.swap C.swap
  | .bobLeft send C p₁ => .aliceLeft send C.swap p₁.swap
  | .bobRight send p₀ C => .aliceRight send p₀.swap C.swap

private theorem swap_plug (C : ProtocolCtx X Y Z) (q : Protocol X Y Z) :
    (C.plug q).swap = C.swap.plug q.swap := by
  induction C with
  | hole => rfl
  | aliceLeft _ _ _ ih | aliceRight _ _ _ ih | bobLeft _ _ _ ih | bobRight _ _ _ ih =>
    simp only [plug, swap, Protocol.swap, ih]

private theorem sideLeafCount_swap (C : ProtocolCtx X Y Z) :
    C.swap.sideLeafCount = C.sideLeafCount := by
  induction C with
  | hole => rfl
  | aliceLeft _ _ _ ih | aliceRight _ _ _ ih | bobLeft _ _ _ ih | bobRight _ _ _ ih =>
    simp only [swap, sideLeafCount, Protocol.leafCount_swap, ih]

private theorem bobReaches_eq_swap (C : ProtocolCtx X Y Z) (y : Y) :
    C.bobReaches y = C.swap.aliceReaches y := by
  induction C with
  | hole => rfl
  | aliceLeft _ _ _ ih | aliceRight _ _ _ ih | bobLeft _ _ _ ih | bobRight _ _ _ ih =>
    simp only [bobReaches, swap, aliceReaches, ih]

private theorem hasBob_eq_swap (C : ProtocolCtx X Y Z) :
    C.hasBob = C.swap.hasAlice := by
  induction C with
  | hole => rfl
  | aliceLeft _ _ _ ih | aliceRight _ _ _ ih | bobLeft _ _ _ ih | bobRight _ _ _ ih =>
    simp only [hasBob, swap, hasAlice, ih]

/-- Prune the hole of `C` assuming Alice's input diverges from the spine, collapsing the lowest
Alice node on the spine into its off-spine sibling. -/
def pruneHoleAlice : (C : ProtocolCtx X Y Z) → C.hasAlice = true → Protocol X Y Z
  | .hole, h => False.elim (Bool.noConfusion h)
  | .aliceLeft send C p₁, _ =>
    if hC : C.hasAlice = true then .alice send (C.pruneHoleAlice hC) p₁ else p₁
  | .aliceRight send p₀ C, _ =>
    if hC : C.hasAlice = true then .alice send p₀ (C.pruneHoleAlice hC) else p₀
  | .bobLeft send C p₁, h => .bob send (C.pruneHoleAlice h) p₁
  | .bobRight send p₀ C, h => .bob send p₀ (C.pruneHoleAlice h)

/-- Prune the hole of `C` assuming Bob's input diverges from the spine (defined by player swap
from `pruneHoleAlice`). -/
def pruneHoleBob (C : ProtocolCtx X Y Z) (h : C.hasBob = true) : Protocol X Y Z :=
  (C.swap.pruneHoleAlice (C.hasBob_eq_swap ▸ h)).swap

/-- Plugging into a composed context plugs sequentially. -/
theorem plug_comp (C₁ C₂ : ProtocolCtx X Y Z) (q : Protocol X Y Z) :
    (C₁.comp C₂).plug q = C₁.plug (C₂.plug q) := by
  induction C₁ with
  | hole => rfl
  | aliceLeft _ _ _ ih | aliceRight _ _ _ ih | bobLeft _ _ _ ih | bobRight _ _ _ ih =>
    simp only [comp, plug, ih]

/-- Off-spine leaf counts add under context composition. -/
theorem sideLeafCount_comp (C₁ C₂ : ProtocolCtx X Y Z) :
    (C₁.comp C₂).sideLeafCount = C₁.sideLeafCount + C₂.sideLeafCount := by
  induction C₁ with
  | hole => simp only [comp, sideLeafCount, zero_add]
  | aliceLeft _ _ _ ih | aliceRight _ _ _ ih | bobLeft _ _ _ ih | bobRight _ _ _ ih =>
    simp only [comp, sideLeafCount, ih]; omega

private theorem aliceReaches_eq_true_of_hasAlice_eq_false (C : ProtocolCtx X Y Z)
    (h : C.hasAlice = false) (x : X) : C.aliceReaches x = true := by
  induction C with
  | hole => rfl
  | aliceLeft _ _ _ _ | aliceRight _ _ _ _ => cases h
  | bobLeft _ _ _ ih | bobRight _ _ _ ih => exact ih h

private theorem bobReaches_eq_true_of_hasBob_eq_false (C : ProtocolCtx X Y Z)
    (h : C.hasBob = false) (y : Y) : C.bobReaches y = true := by
  rw [bobReaches_eq_swap]
  exact aliceReaches_eq_true_of_hasAlice_eq_false C.swap (C.hasBob_eq_swap ▸ h) y

private theorem run_plug_of_reaches (C : ProtocolCtx X Y Z) (q : Protocol X Y Z) (x : X) (y : Y)
    (hx : C.aliceReaches x = true) (hy : C.bobReaches y = true) :
    (C.plug q).run x y = q.run x y := by
  induction C with
  | hole => rfl
  | aliceLeft send C p₁ ih =>
    simp only [aliceReaches, Bool.and_eq_true, Bool.not_eq_true'] at hx
    simp only [plug, Protocol.run_alice, hx.1, Bool.cond_false]
    exact ih hx.2 hy
  | aliceRight send p₀ C ih =>
    simp only [aliceReaches, Bool.and_eq_true] at hx
    simp only [plug, Protocol.run_alice, hx.1, Bool.cond_true]
    exact ih hx.2 hy
  | bobLeft send C p₁ ih =>
    simp only [bobReaches, Bool.and_eq_true, Bool.not_eq_true'] at hy
    simp only [plug, Protocol.run_bob, hy.1, Bool.cond_false]
    exact ih hx hy.2
  | bobRight send p₀ C ih =>
    simp only [bobReaches, Bool.and_eq_true] at hy
    simp only [plug, Protocol.run_bob, hy.1, Bool.cond_true]
    exact ih hx hy.2

/-- Alice-pruning produces at most `C.sideLeafCount` leaves. -/
theorem leafCount_pruneHoleAlice_le (C : ProtocolCtx X Y Z) (h : C.hasAlice = true) :
    (C.pruneHoleAlice h).leafCount ≤ C.sideLeafCount := by
  induction C with
  | hole => cases h
  | aliceLeft send C p₁ ih =>
    simp only [pruneHoleAlice, sideLeafCount]
    split_ifs with hC
    · simp only [Protocol.leafCount_alice]; have := ih hC; omega
    · omega
  | aliceRight send p₀ C ih =>
    simp only [pruneHoleAlice, sideLeafCount]
    split_ifs with hC
    · simp only [Protocol.leafCount_alice]; have := ih hC; omega
    · omega
  | bobLeft send C p₁ ih =>
    simp only [pruneHoleAlice, sideLeafCount, Protocol.leafCount_bob]; have := ih h; omega
  | bobRight send p₀ C ih =>
    simp only [pruneHoleAlice, sideLeafCount, Protocol.leafCount_bob]; have := ih h; omega

/-- Bob-pruning produces at most `C.sideLeafCount` leaves. -/
theorem leafCount_pruneHoleBob_le (C : ProtocolCtx X Y Z) (h : C.hasBob = true) :
    (C.pruneHoleBob h).leafCount ≤ C.sideLeafCount := by
  rw [pruneHoleBob, Protocol.leafCount_swap, ← sideLeafCount_swap]
  exact leafCount_pruneHoleAlice_le C.swap (C.hasBob_eq_swap ▸ h)

/-- Whenever Alice's input leaves the spine, `C.pruneHoleAlice` agrees with `C.plug q`. -/
theorem run_pruneHoleAlice (C : ProtocolCtx X Y Z) (h : C.hasAlice = true)
    (q : Protocol X Y Z) (x : X) (y : Y) (hx : C.aliceReaches x = false) :
    (C.pruneHoleAlice h).run x y = (C.plug q).run x y := by
  induction C with
  | hole => cases h
  | aliceLeft send C p₁ ih =>
    simp only [pruneHoleAlice, plug, Protocol.run_alice]
    simp only [aliceReaches] at hx
    split_ifs with hC
    · cases hs : send x with
      | true => simp only [Protocol.run_alice, hs, Bool.cond_true]
      | false =>
        simp only [hs, Bool.not_false, Bool.true_and] at hx
        simp only [Protocol.run_alice, hs, Bool.cond_false]
        exact ih hC hx
    · have hCf : C.hasAlice = false := Bool.eq_false_iff.2 hC
      have hreach := aliceReaches_eq_true_of_hasAlice_eq_false C hCf x
      rw [hreach, Bool.and_true, Bool.not_eq_false'] at hx
      simp only [hx, Bool.cond_true]
  | aliceRight send p₀ C ih =>
    simp only [pruneHoleAlice, plug, Protocol.run_alice]
    simp only [aliceReaches] at hx
    split_ifs with hC
    · cases hs : send x with
      | false => simp only [Protocol.run_alice, hs, Bool.cond_false]
      | true =>
        simp only [hs, Bool.true_and] at hx
        simp only [Protocol.run_alice, hs, Bool.cond_true]
        exact ih hC hx
    · have hCf : C.hasAlice = false := Bool.eq_false_iff.2 hC
      have hreach := aliceReaches_eq_true_of_hasAlice_eq_false C hCf x
      rw [hreach, Bool.and_true] at hx
      simp only [hx, Bool.cond_false]
  | bobLeft send C p₁ ih =>
    simp only [pruneHoleAlice, plug, Protocol.run_bob]
    cases send y
    · simp only [Bool.cond_false]; exact ih h hx
    · simp only [Bool.cond_true]
  | bobRight send p₀ C ih =>
    simp only [pruneHoleAlice, plug, Protocol.run_bob]
    cases send y
    · simp only [Bool.cond_false]
    · simp only [Bool.cond_true]; exact ih h hx

/-- Whenever Bob's input leaves the spine, `C.pruneHoleBob` agrees with `C.plug q`. -/
theorem run_pruneHoleBob (C : ProtocolCtx X Y Z) (h : C.hasBob = true)
    (q : Protocol X Y Z) (x : X) (y : Y) (hy : C.bobReaches y = false) :
    (C.pruneHoleBob h).run x y = (C.plug q).run x y := by
  rw [pruneHoleBob, Protocol.run_swap,
    run_pruneHoleAlice C.swap (C.hasBob_eq_swap ▸ h) q.swap y x (C.bobReaches_eq_swap y ▸ hy),
    ← swap_plug, Protocol.run_swap]

/-- Recombine a replacement subprotocol `q'` with off-spine protocols `cA` and `cB` using at most
two reachability-check bits (one from Alice if `C.hasAlice`, one from Bob if `C.hasBob`). -/
def recombine (C : ProtocolCtx X Y Z) (q' : Protocol X Y Z)
    (cA : C.hasAlice = true → Protocol X Y Z) (cB : C.hasBob = true → Protocol X Y Z) :
    Protocol X Y Z :=
  let bobPart := if hB : C.hasBob = true then .bob C.bobReaches (cB hB) q' else q'
  if hA : C.hasAlice = true then .alice C.aliceReaches (cA hA) bobPart else bobPart

/-- Leaf-count bound for `recombine`. -/
theorem leafCount_recombine_le (C : ProtocolCtx X Y Z) (q' : Protocol X Y Z)
    (cA : C.hasAlice = true → Protocol X Y Z) (cB : C.hasBob = true → Protocol X Y Z)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hA : ∀ h, ((cA h).leafCount : ℝ) ≤ M) (hB : ∀ h, ((cB h).leafCount : ℝ) ≤ M) :
    ((C.recombine q' cA cB).leafCount : ℝ) ≤ (q'.leafCount : ℝ) + 2 * M := by
  dsimp only [recombine]
  set bobPart := if hB : C.hasBob = true then Protocol.bob C.bobReaches (cB hB) q' else q'
  have hbob : (bobPart.leafCount : ℝ) ≤ (q'.leafCount : ℝ) + M := by
    dsimp only [bobPart]
    split_ifs with h2
    · simp only [Protocol.leafCount_bob, Nat.cast_add]; linarith [hB h2]
    · linarith
  split_ifs with h1
  · simp only [Protocol.leafCount_alice, Nat.cast_add]; linarith [hA h1]
  · linarith

/-- Depth bound for `recombine`: adds at most `2` bits above the maximum depth of `q'`, `cA`, and
`cB`. -/
theorem depth_recombine_le (C : ProtocolCtx X Y Z) (q' : Protocol X Y Z)
    (cA : C.hasAlice = true → Protocol X Y Z) (cB : C.hasBob = true → Protocol X Y Z)
    {B : ℝ} (hq : (q'.depth : ℝ) + 2 ≤ B)
    (hA : ∀ h, ((cA h).depth : ℝ) + 2 ≤ B) (hB : ∀ h, ((cB h).depth : ℝ) + 2 ≤ B) :
    ((C.recombine q' cA cB).depth : ℝ) ≤ B := by
  dsimp only [recombine]
  set bobPart := if hB : C.hasBob = true then Protocol.bob C.bobReaches (cB hB) q' else q'
  have hbob : (bobPart.depth : ℝ) + 1 ≤ B := by
    dsimp only [bobPart]
    split_ifs with h2
    · simp only [Protocol.depth_bob, Nat.cast_add, Nat.cast_one, Nat.cast_max]
      have hm : max ((cB h2).depth : ℝ) (q'.depth : ℝ) ≤ B - 2 :=
        max_le (by linarith [hB h2]) (by linarith)
      linarith
    · linarith
  split_ifs with h1
  · simp only [Protocol.depth_alice, Nat.cast_add, Nat.cast_one, Nat.cast_max]
    have hm : max ((cA h1).depth : ℝ) (bobPart.depth : ℝ) ≤ B - 1 :=
      max_le (by linarith [hA h1]) (by linarith)
    linarith
  · linarith

/-- Semantic correctness of `recombine`: agrees pointwise with `C.plug q`. -/
theorem run_recombine (C : ProtocolCtx X Y Z) (q q' : Protocol X Y Z)
    (cA : C.hasAlice = true → Protocol X Y Z) (cB : C.hasBob = true → Protocol X Y Z)
    (hq : ∀ x y, C.aliceReaches x = true → C.bobReaches y = true → q'.run x y = q.run x y)
    (hA : ∀ h x y, C.aliceReaches x = false → (cA h).run x y = (C.plug q).run x y)
    (hB : ∀ h x y, C.bobReaches y = false → (cB h).run x y = (C.plug q).run x y)
    (x : X) (y : Y) :
    (C.recombine q' cA cB).run x y = (C.plug q).run x y := by
  dsimp only [recombine]
  have hbob (hxa : C.aliceReaches x = true) :
      (if hB : C.hasBob = true then Protocol.bob C.bobReaches (cB hB) q' else q').run x y =
        (C.plug q).run x y := by
    by_cases hb : C.hasBob = true
    · simp only [hb, ↓reduceDIte, Protocol.run_bob]
      cases hyb : C.bobReaches y with
      | false =>
        simp only [Bool.cond_false]
        exact hB hb x y hyb
      | true =>
        simp only [Bool.cond_true]
        rw [hq x y hxa hyb, run_plug_of_reaches C q x y hxa hyb]
    · simp only [hb, Bool.false_eq_true, ↓reduceDIte]
      have hyb := bobReaches_eq_true_of_hasBob_eq_false C (Bool.eq_false_iff.2 hb) y
      rw [hq x y hxa hyb, run_plug_of_reaches C q x y hxa hyb]
  by_cases ha : C.hasAlice = true
  · simp only [ha, ↓reduceDIte, Protocol.run_alice]
    cases hxa : C.aliceReaches x with
    | false =>
      simp only [Bool.cond_false]
      exact hA ha x y hxa
    | true =>
      simp only [Bool.cond_true]
      exact hbob hxa
  · simp only [ha, Bool.false_eq_true, ↓reduceDIte]
    exact hbob (aliceReaches_eq_true_of_hasAlice_eq_false C (Bool.eq_false_iff.2 ha) x)

end ProtocolCtx

end Cslib.Communication
