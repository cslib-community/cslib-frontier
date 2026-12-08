/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.TagSystem.Basic

set_option linter.privateModule false

/-!
# Tests for Post `p`-tag systems and paired-token 2-tag round homomorphisms

Concrete transition, halting (length `< p`, empty rule list, and `p = 0` boundary), determinism,
alphabet-homomorphism, idle rotation, and paired-token round checks, plus choice-free (`[propext]`)
axiom guards.
-/

open Cslib.Machines Cslib.Machines.TagSystem Cslib.Machines.TagSystem2

namespace CslibFrontierTests.Computability.Machines.TagSystem.Basic

/-- Post's classic 3-tag system on `Bool` (`0 ↦ 00`, `1 ↦ 1101`) is deterministic, advances
`[true, false, false, true]` to `[true, true, true, false, true]` in one step, and halts on
length-2 words. -/
example :
    let T : TagSystem 3 Bool := ofDet fun b => if b then some [true, true, false, true] else
      some [false, false]
    T.IsDeterministic ∧
      T.Step [true, false, false, true] [true, true, true, false, true] ∧
      T.IsHalting [false, true] :=
  ⟨ofDet_isDeterministic _,
    .mk (del := [false, false]) rfl (by simp [ofDet]),
    (isHalting_iff _ _).mpr (Or.inl (by decide))⟩

/-- Boundary witnesses: `p = 0` tag systems halt on every word, and a `p = 2` tag system halts on a
long word whose leading symbol has empty rule list. -/
example :
    (ofDet (p := 0) fun _ : Bool => some [true]).IsHalting [true, false] ∧
      (ofDet (p := 2) fun b : Bool => if b then some [false] else none).IsHalting
        [false, true, true] :=
  ⟨fun _ h => Nat.not_succ_le_zero 0 ((step_iff _ _ _).1 h).1,
    (isHalting_iff _ _).mpr (Or.inr ⟨false, [true, true], rfl, rfl⟩)⟩

/-- Deterministic halting uniqueness and alphabet-homomorphism functoriality on a 2-tag system. -/
example :
    let T₁ : TagSystem2 Bool := ofDet fun b => if b then some [false] else none
    let T₂ : TagSystem2 Nat := ofDet fun n => if n = 1 then some [0] else none
    T₁.HaltsIn 1 [true, true, false] ∧
      (∀ k v, T₁.ReachesIn k [true, true, false] v → T₁.IsHalting v → k = 1 ∧ v = [false, false]) ∧
      T₂.ReachesIn 1 [1, 1, 0] [0, 0] := by
  intro T₁ T₂
  have h1 : T₁.ReachesIn 1 [true, true, false] [false, false] :=
    ReachesIn.single (step_cons_cons (by simp [T₁, ofDet]))
  have hhalt : T₁.IsHalting [false, false] :=
    (isHalting_iff _ _).mpr (Or.inr ⟨false, [false], rfl, rfl⟩)
  have hmap := reachesIn_map (T₁ := T₁) (T₂ := T₂) (fun b => if b then 1 else 0)
    (fun a w hw => by
      cases a
      · simp only [T₁, ofDet, Bool.false_eq_true, ↓reduceIte, Option.toList_none,
          List.not_mem_nil] at hw
      · simp only [T₁, ofDet, ↓reduceIte, Option.toList_some, List.mem_singleton] at hw
        subst hw
        simp [T₂, ofDet]) h1
  exact ⟨⟨[false, false], h1, hhalt⟩,
    fun _ _ hr hh =>
      (h1.det_of_isHalting (ofDet_isDeterministic _) hhalt hr hh).imp Eq.symm Eq.symm,
    hmap⟩

/-- Paired-token round with a single-symbol parity shifter switches from even rule `r0` to odd
rule `r1` in exact lockstep on `compilePaired`, composes via `pairedRound_append`, and rotates
idle prefixes via `reachesIn_rotate_idle`. -/
example :
    let r0 : Bool → List (PairedToken Bool) := fun b => [some b]
    let r1 : Bool → List (PairedToken Bool) := fun b => [some (!b), some (!b)]
    let T := compilePaired (fun b => some (r0 b)) (fun b => some (r1 b))
    let ts : List (PairedToken Bool) := [some false, none, some false, none]
    let res := pairedRound r0 r1 false ts
    T.IsDeterministic ∧
      res = ⟨[some false, some true, some true], false, 3⟩ ∧
      T.ReachesIn 3 (encodeTokens ts) (encodeTokens [some false, some true, some true]) ∧
      T.ReachesIn 1 (encodeTokens [some false, some true])
        (encodeTokens [some true, some false]) := by
  refine ⟨compilePaired_isDeterministic _ _, rfl, ?_, ?_⟩
  · simpa [pairedRound] using pairedRound_reachesIn
      (T := compilePaired (fun b : Bool => some [some b]) (fun b => some [some (!b), some (!b)]))
      (r0 := fun b => [some b]) (r1 := fun b => [some (!b), some (!b)])
      (by simp [compilePaired, ofDet])
      [some false, none, some false, none] false
      (fun a _ => by simp [compilePaired, ofDet])
      (fun a _ => by simp [compilePaired, ofDet])
      (by simp [PairedSafe])
  · exact reachesIn_rotate_idle [some false] [some true] (fun t ht => by
      simp only [List.mem_singleton] at ht
      subst ht
      exact ⟨false, rfl, by simp [compilePaired, ofDet]⟩)

/--
info: 'Cslib.Machines.TagSystem.ReachesIn.det_of_isHalting' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms ReachesIn.det_of_isHalting

/--
info: 'Cslib.Machines.TagSystem2.pairedRound_reachesIn' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms pairedRound_reachesIn

/--
info: 'Cslib.Machines.TagSystem2.reachesIn_rotate_idle' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms reachesIn_rotate_idle

end CslibFrontierTests.Computability.Machines.TagSystem.Basic
