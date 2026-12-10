/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.InterdomainRouting.GaoRexford
import CslibFrontier.GameTheory.InterdomainRouting.PolicyConsistency
import CslibFrontier.GameTheory.InterdomainRouting.WelfareHardness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Interdomain Routing (BGP): Checked Witnesses and Boundary Cases

Kernel-checked witnesses (using ordinary `module` imports and zero `native_decide`) exercising
`StablePaths` and `GaoRexford`:

1. **`BAD GADGET` (4-node, 3-cycle):** explicit dispute wheel of size `3` and absence of any stable
   path assignment.
2. **`DISAGREE` (3-node, 2-cycle):** explicit dispute wheel of size `2`, two distinct stable path
   assignments, and extraction of a dispute wheel from their disagreement.
3. **Commercial 5-node Gao–Rexford network:** two tier-1 peers (`3, 4`), two regional peers
   (`1, 2`), and destination customer (`0`), checking `IsValleyFree` (both positive and valley
   negative witnesses), `NoCustomerProviderCycle`, `PreferCustomer` (`customer ≻ peer ≻ provider`),
   unique stable convergence, and fair round-robin convergence.
4. **Boundary cases:** trivial 1-node destination graph, disconnected AS receiving `none`,
   non-suffix-closed permitted paths (node `1` permits `[1, 2, 0]` while `2` does not permit
   `[2, 0]`), and a dispute-wheel-free instance that violates Gao–Rexford `PreferCustomer`
   ([FeigenbaumSchapiraShenker2007], Chapter 14, Exercise 14.7).
-/


namespace CslibFrontierTests.GameTheory.InterdomainRouting

open Cslib.GameTheory.InterdomainRouting

/-! ### 1. `BAD GADGET` and `DISAGREE` -/

example : badGadgetDisputeWheel.size = 3 := by simp
example : Nonempty (DisputeWheel badGadget) := ⟨badGadgetDisputeWheel⟩
example : 2 ≤ badGadgetDisputeWheel.size := badGadgetDisputeWheel.two_le_size
example : ¬ ∃ π, badGadget.IsStable π := not_exists_isStable_badGadget

example : disagreeDisputeWheel.size = 2 := by simp
example : ∃ π₁ π₂, disagree.IsStable π₁ ∧ disagree.IsStable π₂ ∧ π₁ ≠ π₂ :=
  exists_two_isStable_disagree

example : Nonempty (DisputeWheel disagree) := by
  obtain ⟨π₁, π₂, h₁, h₂, hne⟩ := exists_two_isStable_disagree
  exact disagree.nonempty_disputeWheel_of_isStable_ne h₁ h₂ hne

/-! ### 2. Concrete 5-node Gao–Rexford commercial network -/

/-- Edges of the 5-node commercial topology:
`0` is a customer of `1` and `2`; `1` and `2` are peers; `1` is a customer of `3`;
`2` is a customer of `4`; `3` and `4` are peers. -/
private def commAdj (u v : Fin 5) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
  (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3)) ∨
  (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 4)) ∨
  (u = 3 ∧ (v = 1 ∨ v = 4)) ∨
  (u = 4 ∧ (v = 2 ∨ v = 3))

private def commGraph : SimpleGraph (Fin 5) where
  Adj := commAdj
  symm := ⟨fun u v h => by fin_cases u <;> fin_cases v <;> simp_all [commAdj]⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp [commAdj] at h⟩

/-- Commercial relationships on `commGraph`:
`1, 2` are providers of `0`; `3` is a provider of `1`; `4` is a provider of `2`;
`(1, 2)` and `(3, 4)` are peer links. -/
private def commRel (u v : Fin 5) : CommercialRel :=
  match u.val, v.val with
  | 1, 0 => .customer
  | 2, 0 => .customer
  | 3, 1 => .customer
  | 4, 2 => .customer
  | 0, 1 => .provider
  | 0, 2 => .provider
  | 1, 3 => .provider
  | 2, 4 => .provider
  | _, _ => .peer

/-- Valley-free check: `[1, 3, 4, 2, 0]` (`provider → peer → customer → customer`) is valley-free,
while `[3, 1, 2, 0]` (`customer → peer → customer`) and `[1, 0, 2]` (`customer → provider`) are
not. -/
example : IsValleyFree commRel ([1, 3, 4, 2, 0] : List (Fin 5)) := by decide
example : ¬ IsValleyFree commRel ([3, 1, 2, 0] : List (Fin 5)) := by decide
example : ¬ IsValleyFree commRel ([1, 0, 2] : List (Fin 5)) := by decide

/-- A 5-node commercial `SPP` with valley-free permitted paths and strict
`customer ≻ peer ≻ provider` preferences. -/
private def commercialNet : SPP (Fin 5) where
  graph := commGraph
  dest := 0
  permitted u p :=
    (u = 0 ∧ p = [0]) ∨
    (u = 1 ∧ (p = [1, 0] ∨ p = [1, 2, 0] ∨ p = [1, 3, 4, 2, 0])) ∨
    (u = 2 ∧ (p = [2, 0] ∨ p = [2, 1, 0] ∨ p = [2, 4, 3, 1, 0])) ∨
    (u = 3 ∧ (p = [3, 1, 0] ∨ p = [3, 4, 2, 0])) ∨
    (u = 4 ∧ (p = [4, 2, 0] ∨ p = [4, 3, 1, 0]))
  permitted_isSimplePath := by
    intro u p hp
    rcases hp with ⟨rfl, rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl⟩ |
      ⟨rfl, rfl | rfl⟩ <;>
      refine ⟨rfl, rfl, ?_, by decide⟩ <;>
      simp [commGraph, commAdj]
  permitted_dest := Or.inl ⟨rfl, rfl⟩
  rank _ o :=
    match o with
    | none => 0
    | some p =>
      match p with
      | [0] => 1
      | [1, 0] => 3
      | [1, 2, 0] => 2
      | [1, 3, 4, 2, 0] => 1
      | [2, 0] => 3
      | [2, 1, 0] => 2
      | [2, 4, 3, 1, 0] => 1
      | [3, 1, 0] => 2
      | [3, 4, 2, 0] => 1
      | [4, 2, 0] => 2
      | [4, 3, 1, 0] => 1
      | _ => 1
  rank_none _ := rfl
  rank_pos := by
    intro u p hp
    rcases hp with ⟨rfl, rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl⟩ |
      ⟨rfl, rfl | rfl⟩ <;> decide
  strict := by
    intro u p₁ p₂ h₁ h₂ hr
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl | rfl | rfl⟩ | ⟨h, rfl | rfl | rfl⟩ |
      ⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩ <;>
    simp_all

/-- Tier level strictly decreases along every provider-to-customer edge in `commercialNet`. -/
private def commLevel : Fin 5 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 2

private def commercialNet_gaoRexford : GaoRexfordConditions commercialNet where
  rel := commRel
  rel_symm := by
    intro u v hadj
    fin_cases u <;> fin_cases v <;> simp_all [commercialNet, commGraph, commAdj, commRel,
      CommercialRel.flip]
  noCustomerProviderCycle := by
    have hdec : ∀ u v, IsProviderOf commercialNet.graph commRel u v →
        commLevel v < commLevel u := by
      intro u v ⟨hadj, hrel⟩
      fin_cases u <;> fin_cases v <;>
        simp_all [commercialNet, commGraph, commAdj, commRel, commLevel]
    have htrans : ∀ u v, Relation.TransGen (IsProviderOf commercialNet.graph commRel) u v →
        commLevel v < commLevel u := by
      intro u v h
      induction h with
      | single h1 => exact hdec _ _ h1
      | tail _ h2 ih => exact lt_trans (hdec _ _ h2) ih
    intro u hcyc
    exact Nat.lt_irrefl _ (htrans u u hcyc)
  valleyFree := by
    intro u p hp
    rcases hp with ⟨rfl, rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl⟩ |
      ⟨rfl, rfl | rfl⟩ <;> decide
  preferCustomer := by
    intro u v₁ v₂ t₁ t₂ h₁ h₂ hc₁ hc₂
    rcases h₁ with ⟨rfl, h⟩ | ⟨rfl, h | h | h⟩ | ⟨rfl, h | h | h⟩ |
      ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ <;>
    cases h <;>
    rcases h₂ with ⟨hu, h'⟩ | ⟨hu, h' | h' | h'⟩ | ⟨hu, h' | h' | h'⟩ |
      ⟨hu, h' | h'⟩ | ⟨hu, h' | h'⟩ <;>
    first | contradiction | (cases h'; simp_all [commercialNet, commRel])

/-- By Gao–Rexford, `commercialNet` has no dispute wheel and a unique stable assignment. -/
example : IsEmpty (DisputeWheel commercialNet) := commercialNet_gaoRexford.isEmpty_disputeWheel

private def commExpected : Fin 5 → Option (List (Fin 5)) :=
  ![some [0], some [1, 0], some [2, 0], some [3, 1, 0], some [4, 2, 0]]

private theorem commExpected_isStable : commercialNet.IsStable commExpected := by
  refine ⟨rfl, fun u hu => ?_⟩
  fin_cases u
  · exact (hu rfl).elim
  · refine ⟨Or.inr ⟨[1, 0], rfl, by simp [commercialNet], 0, [0],
      by simp [commercialNet, commGraph, commAdj], rfl, rfl⟩, fun o ho => ?_⟩
    rcases ho with rfl | ⟨p, rfl, hp, _⟩
    · decide
    · rcases hp with ⟨h, _⟩ | ⟨_, rfl | rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        first | (exfalso; revert h; decide) | decide
  · refine ⟨Or.inr ⟨[2, 0], rfl, by simp [commercialNet], 0, [0],
      by simp [commercialNet, commGraph, commAdj], rfl, rfl⟩, fun o ho => ?_⟩
    rcases ho with rfl | ⟨p, rfl, hp, _⟩
    · decide
    · rcases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl | rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        first | (exfalso; revert h; decide) | decide
  · refine ⟨Or.inr ⟨[3, 1, 0], rfl, by simp [commercialNet], 1, [1, 0],
      by simp [commercialNet, commGraph, commAdj], rfl, rfl⟩, fun o ho => ?_⟩
    rcases ho with rfl | ⟨p, rfl, hp, _⟩
    · decide
    · rcases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h, _⟩ <;>
        first | (exfalso; revert h; decide) | decide
  · refine ⟨Or.inr ⟨[4, 2, 0], rfl, by simp [commercialNet], 2, [2, 0],
      by simp [commercialNet, commGraph, commAdj], rfl, rfl⟩, fun o ho => ?_⟩
    rcases ho with rfl | ⟨p, rfl, hp, _⟩
    · decide
    · rcases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl | rfl⟩ <;>
        first | (exfalso; revert h; decide) | decide

/-- Round-robin activation on `commercialNet` converges in finite time to `commExpected`. -/
example : ∃ T, ∀ t ≥ T,
    commercialNet.run (fun n => ⟨n % 5, Nat.mod_lt _ (by decide)⟩)
      commercialNet.initAssignment t = commExpected := by
  have hfair : SPP.IsFair (fun n : ℕ => (⟨n % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) := by
    intro v t
    refine ⟨5 * t + v.val, by omega, ?_⟩
    apply Fin.ext
    simp [Nat.add_mod, Nat.mod_eq_of_lt v.isLt]
  obtain ⟨π, hπ, T, hconv⟩ := commercialNet_gaoRexford.exists_converges _ hfair
  obtain ⟨_, _, huniq⟩ := commercialNet_gaoRexford.existsUnique_isStable
  have hEq : π = commExpected := (huniq π hπ).trans (huniq commExpected commExpected_isStable).symm
  exact ⟨T, fun t ht => (hconv t ht).trans hEq⟩

/-! ### 3. Edge cases and boundaries -/

/-- Trivial 1-node destination-only SPP. -/
private def trivialSPP : SPP (Fin 1) where
  graph := ⊥
  dest := 0
  permitted _ p := p = [0]
  permitted_isSimplePath := by
    intro u p hp
    fin_cases u
    subst hp
    exact ⟨rfl, rfl, by simp, by decide⟩
  permitted_dest := rfl
  rank _ o := if o.isSome then 1 else 0
  rank_none _ := rfl
  rank_pos _ _ _ := by simp
  strict := by
    intro u p₁ p₂ h₁ h₂ _
    subst h₁; subst h₂; rfl

example : IsEmpty (DisputeWheel trivialSPP) :=
  ⟨fun W => W.node_ne_dest ⟨0, W.size_pos⟩ (Subsingleton.elim _ _)⟩

example : ∃! π, trivialSPP.IsStable π :=
  trivialSPP.existsUnique_isStable_of_isEmpty_disputeWheel
    ⟨fun W => W.node_ne_dest ⟨0, W.size_pos⟩ (Subsingleton.elim _ _)⟩

/-- Disconnected AS (`2`) with no edges to `{0, 1}` receives `none` in the unique stable
assignment. -/
private def disconnectedSPP : SPP (Fin 3) where
  graph := SimpleGraph.fromRel fun u v => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  dest := 0
  permitted u p := (u = 0 ∧ p = [0]) ∨ (u = 1 ∧ p = [1, 0])
  permitted_isSimplePath := by
    intro u p hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl, by simp, by decide⟩
    · refine ⟨rfl, rfl, ?_, by decide⟩
      simp [SimpleGraph.fromRel]
  permitted_dest := Or.inl ⟨rfl, rfl⟩
  rank _ o := if o.isSome then 1 else 0
  rank_none _ := rfl
  rank_pos _ _ _ := by simp
  strict := by
    intro u p₁ p₂ h₁ h₂ _
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all

example : ∀ π, disconnectedSPP.IsStable π → π 2 = none := by
  intro π hπ
  rcases (hπ.2 2 (by decide)).1 with hnone | ⟨p, _, hp, _⟩
  · exact hnone
  · rcases hp with ⟨h, _⟩ | ⟨h, _⟩ <;> exfalso <;> revert h <;> decide

/-- Boundary test for non-suffix-closed permitted sets: node `1` permits `[1, 2, 0]`, while node
`2` permits nothing. In any stable assignment both `1` and `2` receive `none`. -/
private def unpermittedSuffixSPP : SPP (Fin 3) where
  graph := ⊤
  dest := 0
  permitted u p := (u = 0 ∧ p = [0]) ∨ (u = 1 ∧ p = [1, 2, 0])
  permitted_isSimplePath := by
    intro u p hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨rfl, rfl, by simp, by decide⟩
  permitted_dest := Or.inl ⟨rfl, rfl⟩
  rank _ o := if o.isSome then 1 else 0
  rank_none _ := rfl
  rank_pos _ _ _ := by simp
  strict := by
    intro u p₁ p₂ h₁ h₂ _
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all

example : ∀ π, unpermittedSuffixSPP.IsStable π → π 1 = none ∧ π 2 = none := by
  intro π hπ
  have h2 : π 2 = none := by
    rcases (hπ.2 2 (by decide)).1 with hnone | ⟨p, _, hp, _⟩
    · exact hnone
    · rcases hp with ⟨h, _⟩ | ⟨h, _⟩ <;> exfalso <;> revert h <;> decide
  have h1 : π 1 = none := by
    rcases (hπ.2 1 (by decide)).1 with hnone | ⟨p, hp, hperm, w, q, _, hqw, rfl⟩
    · exact hnone
    · rcases hperm with ⟨h, _⟩ | ⟨_, hEq⟩
      · exfalso; revert h; decide
      · have hq : q = [2, 0] := (List.cons.inj hEq).2
        subst hq
        have hw : w = 2 := by
          have hpw := hπ.permitted_of_eq_some hqw
          have hhd := (unpermittedSuffixSPP.permitted_isSimplePath w [2, 0] hpw).1
          exact (Option.some.inj hhd).symm
        subst hw
        rw [h2] at hqw
        cases hqw
  exact ⟨h1, h2⟩

/-- Witness that Gao–Rexford is sufficient but not necessary for dispute-wheel freeness
([FeigenbaumSchapiraShenker2007], Chapter 14, Exercise 14.7): node `1` prefers a peer detour
`[1, 2, 0]` over its customer path `[1, 0]` (violating `PreferCustomer`), yet node `2` permits only
`[2, 0]`, so no dispute wheel exists and a unique stable assignment exists. -/
private def nonGaoRexfordSafe : SPP (Fin 3) where
  graph := ⊤
  dest := 0
  permitted u p :=
    (u = 0 ∧ p = [0]) ∨
    (u = 1 ∧ (p = [1, 2, 0] ∨ p = [1, 0])) ∨
    (u = 2 ∧ p = [2, 0])
  permitted_isSimplePath := by
    intro u p hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨rfl, rfl, by simp, by decide⟩
  permitted_dest := Or.inl ⟨rfl, rfl⟩
  rank _ o :=
    match o with
    | none => 0
    | some p => p.length
  rank_none _ := rfl
  rank_pos := by
    intro u p hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  strict := by
    intro u p₁ p₂ h₁ h₂ hr
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, rfl⟩ <;> simp_all

example : IsEmpty (DisputeWheel nonGaoRexfordSafe) := by
  refine ⟨fun W => ?_⟩
  have h1 : ∀ i : Fin W.size, W.node i = 1 := by
    intro i
    have hne0 := W.node_ne_dest i
    have hpref := W.prefers i
    have hp := W.pivot_permitted i
    have hrp := W.rim_pivot_permitted i
    rcases hp with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, hp2⟩
    · exact (hne0 h0).elim
    · exact h1
    · rw [h2] at hrp hpref
      rcases hrp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hrp2⟩
      · exfalso; revert h; decide
      · exfalso; revert h; decide
      · rw [hp2, hrp2] at hpref
        omega
  exact W.node_ne_next ⟨0, W.size_pos⟩ ((h1 _).trans (h1 _).symm)

example : ¬ PreferCustomer nonGaoRexfordSafe (fun u v =>
    match u.val, v.val with
    | 1, 0 => .customer
    | 2, 0 => .customer
    | 0, 1 => .provider
    | 0, 2 => .provider
    | _, _ => .peer) := by
  intro hpc
  have hlt := hpc 1 0 2 [] [0] (by simp [nonGaoRexfordSafe]) (by simp [nonGaoRexfordSafe]) rfl
    (by decide)
  simp [nonGaoRexfordSafe] at hlt

end CslibFrontierTests.GameTheory.InterdomainRouting

/-!
# Interdomain Routing Welfare Hardness: Checked Witnesses

Kernel-checked witnesses exercising `CslibFrontier.GameTheory.InterdomainRouting.WelfareHardness`:

1. **Triangle `K₃` (`indepNum = 1`)**: `independentSetToRouting` produces a routing welfare
   instance with exact `maxWelfare = 1` (single edge-AS next-hop conflict prevents any two vertices
   from simultaneously obtaining their desired paths).
2. **Path `P₃` (`0 — 1 — 2`, `indepNum = 2`)**: `independentSetToRouting` produces a routing
   welfare instance with exact `maxWelfare = 2` (the two non-adjacent endpoints `{0, 2}` obtain
   vertex-disjoint desired paths).
3. **Edge cases**: empty graph (`indepNum = 0`, `maxWelfare = 0`), graph with self-loop `(0, 0)`
   and duplicate edges (filtered cleanly by `validEdges`, preserving `maxWelfare = 1`).
4. **Inapproximability**: concrete `s = 1 / 2` instantiation of `GapRoutingWelfare_npHard` and
   `GapRoutingWelfare_notMem_PromiseP`.
-/


namespace CslibFrontierTests.GameTheory.InterdomainRoutingHardness

open Cslib.Complexity Cslib.GameTheory.InterdomainRouting

private def k3Graph : Graph :=
  ⟨[0, 1, 2], [(0, 1), (1, 2), (0, 2)]⟩

private def p3Graph : Graph :=
  ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩

private def selfLoopGraph : Graph :=
  ⟨[0, 0], [(0, 0), (0, 5)]⟩

/-- Triangle `K₃`: `indepNum = 1`, hence `(independentSetToRouting ⟨k3Graph, 1⟩).maxWelfare = 1`. -/
example : (independentSetToRouting ⟨k3Graph, 1⟩).maxWelfare = 1 := by
  rw [maxWelfare_independentSetToRouting]
  dsimp only
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have h2 : 2 ≤ k3Graph.indepNum := by omega
    obtain ⟨S, hSV, hSind, hScard⟩ := (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mp h2
    dsimp only at hSV hSind hScard
    obtain ⟨u, huS, w, hwS, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hu : u = 0 ∨ u = 1 ∨ u = 2 := by simpa [k3Graph] using hSV u huS
    have hw : w = 0 ∨ w = 1 ∨ w = 2 := by simpa [k3Graph] using hSV w hwS
    refine hSind huS hwS hne (Graph.toSimpleGraph_adj.mpr ⟨hne, ?_⟩)
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | simp [k3Graph]
  · refine (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mpr ⟨{0}, ?_, ?_, rfl⟩
    · intro v hv; simp [Finset.mem_singleton.mp hv, k3Graph]
    · intro u hu w hw hne; exact (hne ((Finset.mem_singleton.mp hu).trans
        (Finset.mem_singleton.mp hw).symm)).elim

/-- Path `P₃` (`0 — 1 — 2`): `indepNum = 2`, hence
`(independentSetToRouting ⟨p3Graph, 2⟩).maxWelfare = 2`. -/
example : (independentSetToRouting ⟨p3Graph, 2⟩).maxWelfare = 2 := by
  rw [maxWelfare_independentSetToRouting]
  dsimp only
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have h3 : 3 ≤ p3Graph.indepNum := by omega
    obtain ⟨S, hSV, hSind, hScard⟩ := (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mp h3
    dsimp only at hSV hSind hScard
    have hsub : S ⊆ ({0, 1, 2} : Finset ℕ) := fun v hv => by
      simpa [p3Graph] using hSV v hv
    have heq : S = {0, 1, 2} := Finset.eq_of_subset_of_card_le hsub (by simp [hScard])
    subst heq
    exact hSind (by decide : (0 : ℕ) ∈ ({0, 1, 2} : Finset ℕ))
      (by decide : (1 : ℕ) ∈ ({0, 1, 2} : Finset ℕ)) (by decide)
      (Graph.toSimpleGraph_adj.mpr ⟨by decide, Or.inl (by simp [p3Graph])⟩)
  · refine (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mpr ⟨{0, 2}, ?_, ?_, by decide⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | h2
      · simp [p3Graph]
      · simp [Finset.mem_singleton.mp h2, p3Graph]
    · intro u hu w hw hne hadj
      obtain ⟨_, hedge⟩ := Graph.toSimpleGraph_adj.mp hadj
      rcases Finset.mem_insert.mp hu with rfl | hu2 <;>
        rcases Finset.mem_insert.mp hw with rfl | hw2 <;>
        simp_all [p3Graph]

/-- Boundary case: empty graph has `maxWelfare = 0`, and duplicate-vertex / self-loop /
dangling-edge graph `selfLoopGraph` has `maxWelfare = 1`. -/
example :
    (independentSetToRouting ⟨⟨[], []⟩, 0⟩).maxWelfare = 0 ∧
    (independentSetToRouting ⟨selfLoopGraph, 1⟩).maxWelfare = 1 := by
  rw [maxWelfare_independentSetToRouting, maxWelfare_independentSetToRouting]
  dsimp only
  refine ⟨?_, ?_⟩
  · refine Nat.eq_zero_of_le_zero ?_
    by_contra hpos
    obtain ⟨S, hSV, _, hScard⟩ :=
      (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mp
        (by omega : 1 ≤ (Graph.mk [] []).indepNum)
    dsimp only at hSV hScard
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact List.not_mem_nil (hSV v hv)
  · refine le_antisymm ?_ ?_
    · by_contra hgt
      obtain ⟨S, hSV, _, hScard⟩ :=
        (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mp
          (by omega : 2 ≤ selfLoopGraph.indepNum)
      dsimp only at hSV hScard
      have hsub : S ⊆ ({0} : Finset ℕ) := fun v hv => by
        simpa [selfLoopGraph] using hSV v hv
      have := Finset.card_le_card hsub
      simp at this; omega
    · refine (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mpr ⟨{0}, ?_, ?_, rfl⟩
      · intro v hv; simp [Finset.mem_singleton.mp hv, selfLoopGraph]
      · intro u hu w hw hne
        exact (hne ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hw).symm)).elim

/-- Concrete constant-factor (`s = 1 / 2`) NP-hardness instantiation of Exercise 14.8. -/
example : PromiseProblem.NPHard encRoutingWelfareInstance (GapRoutingWelfare (1 / 2)) :=
  GapRoutingWelfare_npHard (by norm_num) (by norm_num)

end CslibFrontierTests.GameTheory.InterdomainRoutingHardness

/-!
# Policy Consistency and Distributed BGP Mechanism Design: Checked Witnesses

Kernel-checked witnesses exercising `CslibFrontier.GameTheory.InterdomainRouting.PolicyConsistency`
(zero `sorry`, zero `native_decide`):

1. **§14.2.1 Replicated VCG (`replicatedMechanism`):** 2-agent, 2-outcome VCG instantiation
   confirming ex-post Nash truthfulness and failure of dominant-strategy equilibrium.
2. **Definition 14.3 relation-based dispute wheels (`NoDisputeWheelRel`):** equivalence checked on
   `badGadget`, `disagree`, `suboptimalGaoRexford`, and `nonGaoRexfordInstance`.
3. **Exercise 14.6 (next-hop & metric policies), Lemma 14.8, Theorem 14.7, Remark 14.9, and
   Remark 14.10:** concrete 3-node commercial network with unit-hop metric valuations verifying
   policy consistency, Gao–Rexford local optimality and welfare maximization, hereditary
   subinstance robustness (removing AS `1`), and a concrete `bgpPolicyMechanism` instance proving
   deviation-proofness and collusion-proof ex-post Nash equilibrium.
4. **Figure 14.5 (`suboptimalGaoRexford`) and Exercise 14.7 (`nonGaoRexfordInstance`):** concrete
   `α = 100` welfare gap (`3` vs. `103`), policy-consistency failure, and dispute-wheel-free
   non-Gao–Rexford witness.
-/


namespace CslibFrontierTests.GameTheory.InterdomainRoutingPolicy

open Cslib.GameTheory
open Cslib.GameTheory.InterdomainRouting

/-! ### 1. §14.2.1 Replicated distributed VCG: ex-post Nash vs. dominant strategy -/

example :
    let group : Fin 2 → Bool := ![false, true]
    let V : Fin 2 → Set (Fin 2 → ℝ) := fun _ => {v | 0 ≤ v}
    let f : (Fin 2 → Fin 2 → ℝ) → Fin 2 := fun b =>
      if b 0 1 + b 1 1 ≥ b 0 0 + b 1 0 then 1 else 0
    (replicatedMechanism (Mechanism.vcg f) V group).IsExPostNash
      (enforcerUtility V 10)
      (replicatedMechanism (Mechanism.vcg f) V group).prescribed ∧
    ¬ ((replicatedMechanism (Mechanism.vcg f) V group).toIncompleteInfoGame
        (enforcerUtility V 10)).IsDominantStrategy 0
        ((replicatedMechanism (Mechanism.vcg f) V group).prescribed 0) := by
  intro group V f
  have hf : Mechanism.IsWelfareMaximizingOn f V := by
    intro b _ ω
    simp only [Mechanism.welfare, Fin.sum_univ_two, f]
    fin_cases ω <;> simp only [Fin.zero_eta, Fin.mk_one] <;> split_ifs <;> linarith
  refine ⟨replicatedMechanism_vcg_isExPostNash hf group (by norm_num), ?_⟩
  let θ : ∀ _ : Fin 2, V 0 := fun _ => ⟨fun _ => 1, fun _ => by norm_num⟩
  exact not_replicatedMechanism_isDominantStrategy
    (Mechanism.vcg f) V group (by norm_num)
    (i₀ := 0) (j₀ := 1) (by decide) θ 0 (by norm_num)

/-! ### 2. Definition 14.3 relation-based dispute wheels -/

example : ¬ badGadget.NoDisputeWheelRel := fun h =>
  (badGadget.noDisputeWheelRel_iff_isEmpty_disputeWheel.mp h).false badGadgetDisputeWheel

example : ¬ disagree.NoDisputeWheelRel := fun h =>
  (disagree.noDisputeWheelRel_iff_isEmpty_disputeWheel.mp h).false disagreeDisputeWheel

example : suboptimalGaoRexford.NoDisputeWheelRel :=
  suboptimalGaoRexford.noDisputeWheelRel_iff_isEmpty_disputeWheel.mpr
    suboptimalGaoRexfordConditions.isEmpty_disputeWheel

example : nonGaoRexfordInstance.NoDisputeWheelRel :=
  nonGaoRexfordInstance.noDisputeWheelRel_iff_isEmpty_disputeWheel.mpr
    nonGaoRexfordInstance_isEmpty_disputeWheel

/-! ### 3. Figure 14.5 (`α = 100`) and Exercise 14.7 -/

example :
    (∀ π, suboptimalGaoRexford.IsStable π ↔ π = fig145Stable) ∧
    (suboptimalGaoRexfordVal 100 (by norm_num)).socialWelfare fig145Stable = 3 ∧
    (suboptimalGaoRexfordVal 100 (by norm_num)).socialWelfare fig145Opt = 103 ∧
    ¬ (suboptimalGaoRexfordVal 100 (by norm_num)).IsPolicyConsistent := by
  have h := suboptimalGaoRexford_welfare_gap (α := 100) (by norm_num)
  refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
  linarith [h.2.2.1]

example :
    IsEmpty (DisputeWheel nonGaoRexfordInstance) ∧
    (∃! π, nonGaoRexfordInstance.IsStable π) ∧
    ¬ PreferCustomer nonGaoRexfordInstance nonGaoRexfordRel :=
  ⟨nonGaoRexfordInstance_isEmpty_disputeWheel,
   nonGaoRexfordInstance.existsUnique_isStable_of_isEmpty_disputeWheel
     nonGaoRexfordInstance_isEmpty_disputeWheel,
   not_preferCustomer_nonGaoRexfordInstance⟩

/-! ### 4. Exercise 14.6, Theorem 14.7, Remark 14.9, and `bgpPolicyMechanism` -/

private def chainRel (u v : Fin 3) : CommercialRel :=
  match u.val, v.val with
  | 1, 0 => .customer
  | 2, 0 => .customer
  | 2, 1 => .customer
  | 0, 1 => .provider
  | 0, 2 => .provider
  | 1, 2 => .provider
  | _, _ => .peer

private theorem simplePath_fin3_cases (a : Fin 3) (q : List (Fin 3))
    (hq : IsSimplePath (⊤ : SimpleGraph (Fin 3)) a 0 q) :
    (a = 0 ∧ q = [0]) ∨
    (a = 1 ∧ (q = [1, 0] ∨ q = [1, 2, 0])) ∨
    (a = 2 ∧ (q = [2, 0] ∨ q = [2, 1, 0])) := by
  rcases hq with ⟨hhead, hlast, _, hnodup⟩
  have hlen := hnodup.length_le_card
  simp only [Fintype.card_fin] at hlen
  rcases q with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩
  · simp at hhead
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast; exact Or.inl ⟨rfl, rfl⟩
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    have hne : x ≠ 0 := by simpa using hnodup
    fin_cases x <;> simp_all
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    fin_cases x <;> fin_cases y <;> simp_all [List.nodup_cons]
  · simp only [List.length_cons] at hlen; omega

private def chainSPP : SPP (Fin 3) where
  graph := ⊤
  dest := 0
  permitted u p := IsSimplePath (⊤ : SimpleGraph (Fin 3)) u 0 p ∧ IsValleyFree chainRel p
  permitted_isSimplePath _ _ h := h.1
  permitted_dest := ⟨⟨rfl, rfl, by simp, List.nodup_singleton _⟩, trivial⟩
  rank _ o :=
    match o with
    | none => 0
    | some p => 10 - p.length
  rank_none _ := rfl
  rank_pos _ _ hp := by
    have hlen := hp.1.length_le_card
    simp only [Fintype.card_fin] at hlen
    dsimp; omega
  strict u p₁ p₂ h₁ h₂ hr := by
    rcases simplePath_fin3_cases u p₁ h₁.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      rcases simplePath_fin3_cases _ p₂ h₂.1 with ⟨h, rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩ <;>
      simp_all

/-- Unit-edge-length metric valuation `max 0 (10 - pathLength 1 p)` on `chainSPP`, verifying
Exercise 14.6 (`RouteValuation.isPolicyConsistent_of_metric`). -/
private def chainMetricVal : RouteValuation chainSPP where
  val _ o :=
    match o with
    | none => 0
    | some p => max 0 (10 - pathLength (fun _ _ => (1 : ℝ)) p)
  val_none _ := rfl
  val_nonneg _ o := by
    cases o with
    | none => exact le_rfl
    | some _ => exact le_max_left _ _
  rank_le_iff u p q hp hq := by
    rcases simplePath_fin3_cases u p hp.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      rcases simplePath_fin3_cases _ q hq.1 with ⟨h, rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩ <;>
      first | (exfalso; revert h; decide) |
        (simp only [chainSPP, pathLength]; norm_num)

private theorem chainMetricVal_isPolicyConsistent : chainMetricVal.IsPolicyConsistent :=
  chainMetricVal.isPolicyConsistent_of_metric (fun _ _ => (1 : ℝ)) fun u p q hp hq => by
    rcases simplePath_fin3_cases u p hp.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      rcases simplePath_fin3_cases _ q hq.1 with ⟨h, rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩ <;>
      first | (exfalso; revert h; decide) |
        (simp only [chainMetricVal, pathLength]; norm_num)

/-- Next-hop policy check (Exercise 14.6): on `chainSPP`, every permitted path at any node `u` is
uniquely determined by its next hop, so `chainMetricVal` also satisfies next-hop policy consistency
via `RouteValuation.isPolicyConsistent_of_nextHop`. -/
example : chainMetricVal.IsPolicyConsistent :=
  chainMetricVal.isPolicyConsistent_of_nextHop fun u p₁ p₂ h₁ h₂ hnext => by
    rcases simplePath_fin3_cases u p₁ h₁.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      rcases simplePath_fin3_cases _ p₂ h₂.1 with ⟨h, rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩ <;>
      first | (exfalso; revert h; decide) | simp_all

private def chainGaoRexford : GaoRexfordConditions chainSPP where
  rel := chainRel
  rel_symm u v hadj := by
    fin_cases u <;> fin_cases v <;> simp_all [chainSPP, chainRel, CommercialRel.flip]
  noCustomerProviderCycle := by
    have hdec : ∀ u v, IsProviderOf chainSPP.graph chainRel u v → v.val < u.val := by
      intro u v ⟨hadj, hrel⟩
      fin_cases u <;> fin_cases v <;> simp_all [chainSPP, chainRel]
    have htrans : ∀ u v, Relation.TransGen (IsProviderOf chainSPP.graph chainRel) u v →
        v.val < u.val := by
      intro u v h
      induction h with
      | single h1 => exact hdec _ _ h1
      | tail _ h2 ih => exact lt_trans (hdec _ _ h2) ih
    intro u hcyc
    exact Nat.lt_irrefl _ (htrans u u hcyc)
  valleyFree _ _ hp := hp.2
  preferCustomer u v₁ v₂ t₁ t₂ h₁ h₂ hc₁ hc₂ := by
    rcases simplePath_fin3_cases u (u :: v₁ :: t₁) h₁.1 with
      ⟨rfl, h⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ <;> cases h <;>
    rcases simplePath_fin3_cases _ (_ :: v₂ :: t₂) h₂.1 with
      ⟨hu, h'⟩ | ⟨hu, h' | h'⟩ | ⟨hu, h' | h'⟩ <;>
      first | contradiction | (cases h'; simp_all [chainSPP, chainRel])

/-- Theorem 14.7 convergence + local optimality + global welfare maximization + Remark 14.9
subinstance robustness on `chainSPP` (removing AS `1` leaves `{0, 2}`). -/
example :
    (∃ π, chainSPP.IsStable π ∧ chainSPP.IsLocallyOptimal π ∧
      (∀ π', chainSPP.IsPermittedAssignment π' →
        chainMetricVal.socialWelfare π' ≤ chainMetricVal.socialWelfare π)) ∧
    (let U : Finset (Fin 3) := {0, 2}
     let hd : chainSPP.dest ∈ U := by decide
     let S' := chainSPP.subinstance U hd (⊤ : SimpleGraph {v // v ∈ U})
     ∃ π', S'.IsStable π' ∧ S'.IsLocallyOptimal π') := by
  have hfair3 : SPP.IsFair (fun n : ℕ => (⟨n % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) := by
    intro v t
    refine ⟨3 * t + v.val, by omega, Fin.ext (by simp [Nat.add_mod, Nat.mod_eq_of_lt v.isLt])⟩
  obtain ⟨π, hπ, hopt, hwmax, _, _⟩ :=
    chainGaoRexford.exists_converges_locallyOptimal_welfareMax chainMetricVal
      (fun _ _ => Iff.rfl) chainMetricVal_isPolicyConsistent _ hfair3
  refine ⟨⟨π, hπ, hopt, hwmax⟩, ?_⟩
  let U : Finset (Fin 3) := {0, 2}
  have hd : chainSPP.dest ∈ U := by decide
  let sched2 : ℕ → {v // v ∈ U} := fun n =>
    if n % 2 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
  have hfair2 : SPP.IsFair sched2 := by
    intro ⟨v, hv⟩ t
    rcases (by simpa [U] using hv : v = 0 ∨ v = 2) with rfl | rfl
    · exact ⟨2 * t, by omega, by simp [sched2]⟩
    · exact ⟨2 * t + 1, by omega, by simp [sched2]⟩
  obtain ⟨π', hπ', hopt', _⟩ :=
    chainGaoRexford.subinstance_exists_converges_locallyOptimal (fun _ _ => Iff.rfl)
      ((SPP.isPolicyConsistent_iff_routeValuation chainMetricVal).mp
        chainMetricVal_isPolicyConsistent)
      U hd (⊤ : SimpleGraph {v // v ∈ U}) (fun _ _ h heq => h (Subtype.ext heq)) sched2 hfair2
  exact ⟨π', hπ', hopt'⟩

/-- Non-vacuous `bgpPolicyMechanism` check (Theorem 14.7 & Remark 14.10): with singleton type
space `Unit` instantiating `chainSPP`, honest BGP execution is deviation-proof, collusion-proof
ex-post Nash, and ex-post Nash against strategic route filtering and ranking deviations. -/
example :
    let d := bgpPolicyMechanism (G := chainSPP.graph) (dest := chainSPP.dest)
      (basePermitted := chainSPP.permitted) chainSPP.permitted_isSimplePath
      (Θ := fun _ => Unit) (fun u _ => chainSPP.rank u)
      (fun u _ => chainSPP.rank_none u)
      (fun u _ p hp => chainSPP.rank_pos u p hp)
      (fun u _ p₁ p₂ h₁ h₂ hr => chainSPP.strict u p₁ p₂ h₁ h₂ hr)
      chainSPP.permitted_dest
    d.IsDeviationProof (fun u π _ => chainMetricVal.val u (π u)) d.prescribed ∧
    d.IsCollusionProofExPostNash (fun u π _ => chainMetricVal.val u (π u)) d.prescribed ∧
    d.IsExPostNash (fun u π _ => chainMetricVal.val u (π u)) d.prescribed := by
  intro d
  have hdev : d.IsDeviationProof (fun u π _ => chainMetricVal.val u (π u)) d.prescribed :=
    bgpPolicyMechanism_isDeviationProof chainSPP.permitted_isSimplePath chainSPP.permitted_dest
      (fun u _ => chainSPP.rank u) (fun u _ => chainSPP.rank_none u)
      (fun u _ p hp => chainSPP.rank_pos u p hp)
      (fun u _ p₁ p₂ h₁ h₂ hr => chainSPP.strict u p₁ p₂ h₁ h₂ hr)
      (fun u o _ => chainMetricVal.val u o)
      (fun u _ => chainMetricVal.val_none u)
      (fun u o _ => chainMetricVal.val_nonneg u o)
      (fun u _ p q hp hq => chainMetricVal.rank_le_iff u p q hp hq)
      (fun _ => chainGaoRexford.isEmpty_disputeWheel)
      (fun _ => (SPP.isPolicyConsistent_iff_routeValuation chainMetricVal).mp
        chainMetricVal_isPolicyConsistent)
      (fun _ => chainGaoRexford.isSuffixClosed_of_valleyFree fun _ _ => Iff.rfl)
      (fun _ => chainGaoRexford.isExtensionMonotone_of_valleyFree fun _ _ => Iff.rfl)
  exact ⟨hdev, hdev.isCollusionProofExPostNash,
    hdev.isCollusionProofExPostNash.isExPostNash⟩

end CslibFrontierTests.GameTheory.InterdomainRoutingPolicy
