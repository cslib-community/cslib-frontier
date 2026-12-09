/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Order.BirkhoffRotaCrapoAndDowlingWilson
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Tests for `BirkhoffRotaCrapoAndDowlingWilson`

Client-side `@[expose]` transparency checks, top-level zero-`Real` and zero-`Complex` verification
(`assert_not_exists Real`, `assert_not_exists Complex`), concrete non-vacuous witnesses across
Boolean `B_2` and `B_3`, partition lattices `Π_3` and `Π_4` (`W_1 = 6 < 7 = W_2`), uniform matroid
`U_{3, 4}` (`4 < 6`), Fano `PG(2, 2)` (`7 = 7`), non-distributive diamond `M_3` and pentagon `N_5`
contrast lattices, and Rota–Weisner–Crapo Möbius evaluations.
-/

assert_not_exists Real
assert_not_exists Complex

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Order.BirkhoffRotaCrapoAndDowlingWilson

open Cslib.Order.LatticeCombinatorics
open Finset

/-! ### 1. `@[expose]` Definitional Transparency Checks -/

example (x : Finset (Fin 3)) :
    IsJoinIrred x ↔ x ≠ ⊥ ∧ ∀ a b, x = a ⊔ b → x = a ∨ x = b :=
  Iff.rfl

example (x : Finset (Fin 3)) :
    IsMeetIrred x ↔ x ≠ ⊤ ∧ ∀ a b, x = a ⊓ b → x = a ∨ x = b :=
  Iff.rfl

example (S : Finset (Fin 3)) :
    (birkhoffEquiv (Finset (Fin 3)) S).carrier =
      univ.filter (fun x : {x : Finset (Fin 3) // IsJoinIrred x} => x.val ≤ S) :=
  rfl

example (i : Fin 3) :
    (joinIrredFinLowerSetIso (Fin 3) i).val.carrier = univ.filter (· ≤ i) :=
  rfl

example :
    (finLowerSetEquivAntichain (Fin 3) ⊥).val = ∅ := by
  decide

example (p : {x : Finset (Fin 3) // IsJoinIrred x}) :
    (joinIrredOrderIsoMeetIrred (Finset (Fin 3)) p).val =
      (univ.filter fun q : {x : Finset (Fin 3) // IsJoinIrred x} => ¬ p.val ≤ q.val).sup
        Subtype.val :=
  rfl

example (x y : Fin 3) :
    IsPosetCover x y ↔ x < y ∧ ∀ z : Fin 3, x < z → z ≤ y → z = y :=
  Iff.rfl

example (c : Fin 4 → Finset (Fin 3)) :
    IsMaxBotTopChain c ↔
      c 0 = ⊥ ∧ c (Fin.last 3) = ⊤ ∧ ∀ i : Fin 3, IsPosetCover (c i.castSucc) (c i.succ) :=
  Iff.rfl

example (a : Finset (Fin 3)) :
    latticeComplements a = univ.filter (fun x : Finset (Fin 3) => x ⊓ a = ⊥ ∧ x ⊔ a = ⊤) :=
  rfl

example (k : ℕ) :
    whitneySnd (Finset (Fin 3)) k = #(univ.filter fun x : Finset (Fin 3) => latRank x = k) :=
  rfl

/-! ### 2. Boolean Lattice `B_3`, Birkhoff Representation, & Jordan–Dedekind -/

example (I J : FinLowerSet (Fin 3)) :
    (I ≤ J ↔ I.carrier ⊆ J.carrier) ∧
    (I ⊔ J).carrier = I.carrier ∪ J.carrier ∧
    (I ⊓ J).carrier = I.carrier ∩ J.carrier ∧
    (⊥ : FinLowerSet (Fin 3)).carrier = ∅ ∧
    (⊤ : FinLowerSet (Fin 3)).carrier = univ :=
  ⟨Iff.rfl, rfl, rfl, rfl, rfl⟩

example (S : Finset (Fin 3)) (I : FinLowerSet {x : Finset (Fin 3) // IsJoinIrred x}) :
    (birkhoffEquiv (Finset (Fin 3)) S).carrier =
      univ.filter (fun x : {x : Finset (Fin 3) // IsJoinIrred x} => x.val ≤ S) ∧
    (birkhoffEquiv (Finset (Fin 3))).symm I = I.carrier.sup Subtype.val :=
  ⟨rfl, rfl⟩

example :
    #(univ.filter (IsJoinIrred (L := Finset (Fin 3)))) = 3 ∧
    #(univ.filter (IsJoinIrred (L := Finset (Fin 3)))) =
      #(univ.filter (IsMeetIrred (L := Finset (Fin 3)))) :=
  ⟨by decide, card_joinIrred_eq_card_meetIrred (Finset (Fin 3))⟩

example :
    Nonempty (Fin 3 ≃o Fin 3) ∧
    Nonempty (FinLowerSet (Fin 3) ≃o FinLowerSet (Fin 3)) :=
  ⟨⟨OrderIso.refl (Fin 3)⟩,
   (nonempty_orderIso_iff_finLowerSet (Fin 3) (Fin 3)).mp ⟨OrderIso.refl (Fin 3)⟩⟩

/-- Concrete maximal chain `∅ ⊂ {0} ⊂ {0, 1} ⊂ {0, 1, 2}` in `B_3` of exact Jordan–Dedekind
length `#JoinIrred(B_3) = 3`. -/
example :
    (∃ c : Fin (#(univ.filter (IsJoinIrred (L := Finset (Fin 3)))) + 1) → Finset (Fin 3),
      IsMaxBotTopChain c) ∧
    (let c₃ : Fin 4 → Finset (Fin 3) := fun i =>
        match i with
        | ⟨0, _⟩ => ∅
        | ⟨1, _⟩ => {0}
        | ⟨2, _⟩ => {0, 1}
        | ⟨3, _⟩ => univ;
      IsMaxBotTopChain c₃ ∧ 3 = #(univ.filter (IsJoinIrred (L := Finset (Fin 3))))) := by
  have hjd := jordan_dedekind_distribLattice (Finset (Fin 3))
  refine ⟨hjd.left, ?_⟩
  intro c₃
  have hc₃ : IsMaxBotTopChain c₃ := by
    dsimp only [IsMaxBotTopChain]
    decide
  exact ⟨hc₃, hjd.right 3 c₃ hc₃⟩

/-! ### 3. Rota–Weisner–Crapo Möbius Theory & Partition Lattices `Π_3, Π_4` -/

theorem mu_self {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] [DecidableLE P]
    (x : P) : finPosetMoebius x x = 1 := by
  have h := (sum_finPosetMoebius_left_and_right (le_rfl : x ≤ x)).left
  have hset : univ.filter (fun z : P => x ≤ z ∧ z ≤ x) = {x} := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hz => le_antisymm hz.right hz.left, fun hz => hz ▸ ⟨le_rfl, le_rfl⟩⟩
  rw [hset, sum_singleton] at h
  simpa only [↓reduceIte] using h

theorem mu_of_two_elem_interval {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableLE P] {x y : P} (hxy : x ≤ y) (hne : x ≠ y)
    (hset : univ.filter (fun z : P => x ≤ z ∧ z ≤ y) = {x, y}) :
    finPosetMoebius x y = -1 := by
  have h := (sum_finPosetMoebius_left_and_right hxy).left
  rw [hset, sum_pair hne, mu_self x] at h
  simp only [hne, ↓reduceIte] at h
  omega

example :
    finPosetMoebius (∅ : Finset (Fin 3)) univ = -1 ∧
    (∑ S ∈ univ.filter (fun S : Finset (Fin 3) => (⊥ : Finset (Fin 3)) ≤ S ∧ S ≤ ⊤),
      finPosetMoebius (⊥ : Finset (Fin 3)) S) = 0 ∧
    (∑ S ∈ univ.filter (fun S : Finset (Fin 3) => (⊥ : Finset (Fin 3)) ≤ S ∧ S ≤ ⊤),
      finPosetMoebius S (⊤ : Finset (Fin 3))) = 0 := by
  have hmu := finPosetMoebius_finset_subset (∅ : Finset (Fin 3)) univ
  have hsum := sum_finPosetMoebius_left_and_right (bot_le : (⊥ : Finset (Fin 3)) ≤ ⊤)
  have hne : (⊥ : Finset (Fin 3)) ≠ ⊤ := by decide
  refine ⟨hmu.trans (by decide), ?_, ?_⟩
  · simpa only [hne, ↓reduceIte] using hsum.left
  · simpa only [hne, ↓reduceIte] using hsum.right

example :
    let f : Fin 3 → ℤ := fun i => (i.val : ℤ) + 1
    let g : Fin 3 → ℤ := fun y => ∑ x ∈ univ.filter (fun x : Fin 3 => x ≤ y), f x
    let h : Fin 3 → ℤ := fun x => ∑ y ∈ univ.filter (fun y : Fin 3 => x ≤ y), f y
    (∀ y : Fin 3, f y = ∑ x ∈ univ.filter (fun x => x ≤ y), finPosetMoebius x y • g x) ∧
    (∀ x : Fin 3, f x = ∑ y ∈ univ.filter (fun y => x ≤ y), finPosetMoebius x y • h y) := by
  intro f g h
  exact ⟨(moebius_inversion_left f g).mp (fun _ => rfl),
    (moebius_inversion_right f h).mp (fun _ => rfl)⟩

example :
    finPosetMoebius (OrderDual.toDual (2 : Fin 3)) (OrderDual.toDual (0 : Fin 3)) =
      finPosetMoebius (0 : Fin 3) (2 : Fin 3) ∧
    finPosetMoebius ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (1 : Fin 2)) = 1 := by
  refine ⟨finPosetMoebius_orderDual 0 2, ?_⟩
  have h01 : finPosetMoebius (0 : Fin 2) 1 = -1 :=
    mu_of_two_elem_interval (by decide) (by decide) (by decide)
  rw [finPosetMoebius_prod, h01]
  rfl

example :
    (∑ x ∈ univ.filter (fun x : Finset (Fin 3) => x ⊔ {0} = univ),
      finPosetMoebius (⊥ : Finset (Fin 3)) x = 0) ∧
    (∑ x ∈ univ.filter (fun x : Finset (Fin 3) => x ⊓ {0, 1} = ⊥),
      finPosetMoebius x (⊤ : Finset (Fin 3)) = 0) ∧
    finPosetMoebius (⊥ : Finset (Fin 3)) (⊤ : Finset (Fin 3)) =
      ∑ x ∈ latticeComplements ({0} : Finset (Fin 3)),
        ∑ y ∈ (latticeComplements ({0} : Finset (Fin 3))).filter (fun y => x ≤ y),
          finPosetMoebius (⊥ : Finset (Fin 3)) x * finPosetMoebius y (⊤ : Finset (Fin 3)) :=
  ⟨weisner_sum_join_eq_zero (by decide : (⊥ : Finset (Fin 3)) < {0}) univ,
   weisner_sum_meet_eq_zero (by decide : ({0, 1} : Finset (Fin 3)) < ⊤) ⊥,
   crapo_complementation ({0} : Finset (Fin 3))⟩

/-- Non-complemented 3-element chain `Fin 3` (`latticeComplements 1 = ∅`) has `μ(⊥, ⊤) = 0`. -/
example : finPosetMoebius (⊥ : Fin 3) (⊤ : Fin 3) = 0 :=
  finPosetMoebius_eq_zero_of_not_complemented (by decide)

/-- Partition-lattice refinement bounds and exact Möbius values `μ(Π_3) = 2`, `μ(Π_4) = -6`. -/
example (p q : FinPartRGS 3) :
    ((p ≤ q ↔ ∀ i j : Fin 3, p.rep i = p.rep j → q.rep i = q.rep j) ∧
     (∀ i : Fin 3, (⊥ : FinPartRGS 3).rep i = i) ∧
     (∀ i : Fin 3, (⊤ : FinPartRGS 3).rep i = ⟨0, Nat.zero_lt_of_lt i.isLt⟩)) ∧
    finPosetMoebius (⊥ : FinPartRGS 3) (⊤ : FinPartRGS 3) = 2 ∧
    finPosetMoebius (⊥ : FinPartRGS 4) (⊤ : FinPartRGS 4) = -6 := by
  refine ⟨⟨Iff.rfl, fun _ => rfl, fun _ => rfl⟩, ?_, ?_⟩
  · have h3 := finPosetMoebius_partitionLattice 3
    exact h3.trans (by decide)
  · have h4 := finPosetMoebius_partitionLattice 4
    exact h4.trans (by decide)

/-! ### 4. Non-Distributive Contrast Witnesses: Diamond `M_3` & Pentagon `N_5` -/

/-- The 5-element modular non-distributive diamond lattice `M_3`. -/
inductive M3 : Type
  | bot | a | b | c | top
  deriving DecidableEq, Repr

instance : Fintype M3 where
  elems := {.bot, .a, .b, .c, .top}
  complete x := by cases x <;> decide

def m3Le : M3 → M3 → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a | .b, .b | .c, .c => true
  | _, _ => false

def m3Sup : M3 → M3 → M3
  | .bot, y => y
  | x, .bot => x
  | x, y => if x = y then x else .top

def m3Inf : M3 → M3 → M3
  | .top, y => y
  | x, .top => x
  | x, y => if x = y then x else .bot

instance : Lattice M3 where
  le x y := m3Le x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := m3Sup
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := m3Inf
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

instance : BoundedOrder M3 where
  top := .top
  le_top x := by cases x <;> rfl
  bot := .bot
  bot_le x := by cases x <;> rfl

instance : DecidableLE M3 := fun x y => inferInstanceAs (Decidable (m3Le x y = true))
instance : DecidableLT M3 := fun x y => inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

/-- `M_3` is non-distributive (`a ⊓ (b ⊔ c) = a ≠ ⊥ = (a ⊓ b) ⊔ (a ⊓ c)`), has `3`
join-irreducibles whose lower-set lattice has size `8 ≠ 5 = |M_3|` (refuting Birkhoff without
distributivity), and satisfies `μ_{M_3}(⊥, ⊤) = 2`. -/
example :
    (M3.a ⊓ (M3.b ⊔ M3.c) ≠ (M3.a ⊓ M3.b) ⊔ (M3.a ⊓ M3.c)) ∧
    #(univ.filter (IsJoinIrred (L := M3))) = 3 ∧
    Fintype.card (FinLowerSet {x : M3 // IsJoinIrred x}) = 8 ∧
    Fintype.card M3 = 5 ∧
    finPosetMoebius (⊥ : M3) (⊤ : M3) = 2 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  have ha : finPosetMoebius (⊥ : M3) .a = -1 :=
    mu_of_two_elem_interval (by decide) (by decide) (by decide)
  have hb : finPosetMoebius (⊥ : M3) .b = -1 :=
    mu_of_two_elem_interval (by decide) (by decide) (by decide)
  have hc : finPosetMoebius (⊥ : M3) .c = -1 :=
    mu_of_two_elem_interval (by decide) (by decide) (by decide)
  have hsum := (sum_finPosetMoebius_left_and_right (bot_le : (⊥ : M3) ≤ ⊤)).left
  have huniv : univ.filter (fun z : M3 => (⊥ : M3) ≤ z ∧ z ≤ ⊤) = {.bot, .a, .b, .c, .top} := by
    decide
  have h0 : finPosetMoebius (⊥ : M3) .bot = 1 := mu_self ⊥
  rw [huniv] at hsum
  simp only [mem_insert, mem_singleton, reduceCtorEq, or_self, not_false_eq_true, sum_insert,
    sum_singleton, ↓reduceIte] at hsum
  change finPosetMoebius (⊥ : M3) .bot +
    (finPosetMoebius (⊥ : M3) .a +
      (finPosetMoebius (⊥ : M3) .b +
        (finPosetMoebius (⊥ : M3) .c + finPosetMoebius (⊥ : M3) (⊤ : M3)))) = 0 at hsum
  omega

/-- The 5-element non-modular pentagon lattice `N_5` (`⊥ < x < y < ⊤` and incomparable `z`). -/
inductive N5 : Type
  | bot | x | y | z | top
  deriving DecidableEq, Repr

instance : Fintype N5 where
  elems := {.bot, .x, .y, .z, .top}
  complete u := by cases u <;> decide

def n5Le : N5 → N5 → Bool
  | .bot, _ => true
  | _, .top => true
  | .x, .x | .x, .y | .y, .y | .z, .z => true
  | _, _ => false

def n5Sup : N5 → N5 → N5
  | .bot, v => v
  | u, .bot => u
  | .x, .x => .x
  | .x, .y | .y, .x | .y, .y => .y
  | .z, .z => .z
  | _, _ => .top

def n5Inf : N5 → N5 → N5
  | .top, v => v
  | u, .top => u
  | .y, .y => .y
  | .x, .y | .y, .x | .x, .x => .x
  | .z, .z => .z
  | _, _ => .bot

instance : Lattice N5 where
  le u v := n5Le u v = true
  le_refl u := by cases u <;> rfl
  le_trans u v w := by cases u <;> cases v <;> cases w <;> decide
  le_antisymm u v := by cases u <;> cases v <;> decide
  sup := n5Sup
  le_sup_left u v := by cases u <;> cases v <;> decide
  le_sup_right u v := by cases u <;> cases v <;> decide
  sup_le u v w := by cases u <;> cases v <;> cases w <;> decide
  inf := n5Inf
  inf_le_left u v := by cases u <;> cases v <;> decide
  inf_le_right u v := by cases u <;> cases v <;> decide
  le_inf u v w := by cases u <;> cases v <;> cases w <;> decide

instance : BoundedOrder N5 where
  top := .top
  le_top u := by cases u <;> rfl
  bot := .bot
  bot_le u := by cases u <;> rfl

instance : DecidableLE N5 := fun u v => inferInstanceAs (Decidable (n5Le u v = true))
instance : DecidableLT N5 := fun u v => inferInstanceAs (Decidable (u ≤ v ∧ ¬ v ≤ u))

/-- `N_5` violates Jordan–Dedekind (maximal `⊥–⊤` chains of lengths `2` and `3`), and verifies
Crapo's ordered `x ≤ y` complementation condition at `N5.z` (`μ(⊥, ⊤) = 1`, whereas reversing
`x ≤ y` to `y ≤ x` gives `0 ≠ 1`). -/
example :
    (let c₂ : Fin 3 → N5 := fun i =>
        match i with | ⟨0, _⟩ => N5.bot | ⟨1, _⟩ => N5.z | ⟨2, _⟩ => N5.top;
      IsMaxBotTopChain c₂) ∧
    (let c₃ : Fin 4 → N5 := fun i =>
        match i with
        | ⟨0, _⟩ => N5.bot | ⟨1, _⟩ => N5.x | ⟨2, _⟩ => N5.y | ⟨3, _⟩ => N5.top;
      IsMaxBotTopChain c₃) ∧
    finPosetMoebius (⊥ : N5) (⊤ : N5) = 1 ∧
    (∑ u ∈ latticeComplements N5.z,
      ∑ v ∈ (latticeComplements N5.z).filter (fun v => v ≤ u),
        finPosetMoebius (⊥ : N5) u * finPosetMoebius v (⊤ : N5)) = 0 := by
  have hbx : finPosetMoebius (⊥ : N5) .x = -1 :=
    mu_of_two_elem_interval (by decide) (by decide) (by decide)
  have hby : finPosetMoebius (⊥ : N5) .y = 0 := by
    have hs := (sum_finPosetMoebius_left_and_right (by decide : (⊥ : N5) ≤ .y)).left
    have hf : univ.filter (fun w : N5 => (⊥ : N5) ≤ w ∧ w ≤ .y) = {.bot, .x, .y} := by decide
    have hb0 : finPosetMoebius (⊥ : N5) .bot = 1 := mu_self ⊥
    rw [hf] at hs
    simp only [mem_insert, mem_singleton, reduceCtorEq, or_self, not_false_eq_true, sum_insert,
      sum_singleton, ↓reduceIte] at hs
    change finPosetMoebius (⊥ : N5) .bot +
      (finPosetMoebius (⊥ : N5) .x + finPosetMoebius (⊥ : N5) .y) = 0 at hs
    omega
  have hyt : finPosetMoebius N5.y (⊤ : N5) = -1 :=
    mu_of_two_elem_interval (by decide) (by decide) (by decide)
  have hxt : finPosetMoebius N5.x (⊤ : N5) = 0 := by
    have hs := (sum_finPosetMoebius_left_and_right (by decide : N5.x ≤ ⊤)).right
    have hf : univ.filter (fun w : N5 => N5.x ≤ w ∧ w ≤ (⊤ : N5)) = {.x, .y, .top} := by decide
    have ht0 : finPosetMoebius (⊤ : N5) (⊤ : N5) = 1 := mu_self ⊤
    rw [hf] at hs
    simp only [mem_insert, mem_singleton, reduceCtorEq, or_self, not_false_eq_true, sum_insert,
      sum_singleton, ↓reduceIte] at hs
    change finPosetMoebius N5.x (⊤ : N5) +
      (finPosetMoebius N5.y (⊤ : N5) + finPosetMoebius (⊤ : N5) (⊤ : N5)) = 0 at hs
    omega
  have hcrapo := crapo_complementation N5.z
  have hcomp : latticeComplements N5.z = {N5.x, N5.y} := by decide
  have hf_x_le : ({N5.x, N5.y} : Finset N5).filter (fun v => N5.x ≤ v) = {N5.x, N5.y} := by decide
  have hf_y_le : ({N5.x, N5.y} : Finset N5).filter (fun v => N5.y ≤ v) = {N5.y} := by decide
  have hf_x_ge : ({N5.x, N5.y} : Finset N5).filter (fun v => v ≤ N5.x) = {N5.x} := by decide
  have hf_y_ge : ({N5.x, N5.y} : Finset N5).filter (fun v => v ≤ N5.y) = {N5.x, N5.y} := by decide
  refine ⟨by dsimp only [IsMaxBotTopChain]; decide,
    by dsimp only [IsMaxBotTopChain]; decide, ?_, ?_⟩
  · rw [hcrapo, hcomp, sum_pair (by decide), hf_x_le, hf_y_le, sum_pair (by decide),
      sum_singleton, hbx, hby, hxt, hyt]
    decide
  · rw [hcomp, sum_pair (by decide), hf_x_ge, hf_y_ge, sum_singleton, sum_pair (by decide),
      hbx, hby, hxt, hyt]
    decide

/-! ### 5. Geometric Lattices, Dowling–Wilson Top-Heavy, Modular Symmetry, & Greene -/

example :
    latRank (⊥ : FinPartRGS 4) = 0 ∧
    1 ≤ latRank (⊤ : FinPartRGS 4) ∧
    0 < (-1 : ℤ) ^ (latRank (⊤ : FinPartRGS 4) - latRank (⊥ : FinPartRGS 4)) *
      finPosetMoebius (⊥ : FinPartRGS 4) (⊤ : FinPartRGS 4) ∧
    whitneySnd (FinPartRGS 4) 1 < whitneySnd (FinPartRGS 4) 2 ∧
    ∑ i ∈ range 2, whitneySnd (FinPartRGS 4) i ≤
      ∑ j ∈ range 2, whitneySnd (FinPartRGS 4) (latRank (⊤ : FinPartRGS 4) - j) ∧
    whitneySnd (FinPartRGS 4) 1 ≤
      whitneySnd (FinPartRGS 4) (latRank (⊤ : FinPartRGS 4) - 1) := by
  have hP4 := (exists_geometric_strict_and_eq_whitneySnd.left 4).right
  have hspec := latRank_spec_and_submodular hP4
  have hsign := finPosetMoebius_geometric_sign_pos hP4 (bot_le : (⊥ : FinPartRGS 4) ≤ ⊤)
  have hw := exists_geometric_strict_and_eq_whitneySnd.right
  have hlt67 : whitneySnd (FinPartRGS 4) 1 < whitneySnd (FinPartRGS 4) 2 := by
    rw [hw.left, hw.right.left]
    decide
  have hr1 : 1 ≤ latRank (⊤ : FinPartRGS 4) := by decide
  exact ⟨hspec.left, hr1, hsign, hlt67,
    dowling_wilson_top_heavy hP4 hr1,
    (greene_atoms_le_coatoms_and_whitneySnd hP4).left hr1⟩

theorem latRank_finset_eq_card {n : ℕ} (S : Finset (Fin n)) : latRank S = #S := by
  have hspec := latRank_spec_and_submodular (exists_geometric_strict_and_eq_whitneySnd.left n).left
  induction S using Finset.cons_induction with
  | empty => exact hspec.left
  | cons i T hiT ih =>
    rw [cons_eq_insert, card_insert_of_notMem hiT]
    have hcov : IsPosetCover T (insert i T) :=
      ⟨lt_of_le_of_ne (subset_insert i T) (fun h => hiT (h ▸ mem_insert_self i T)),
       fun Z hTZ hZi => Subset.antisymm hZi (insert_subset
         (by_contra fun hiZ => hTZ.not_ge fun z hz =>
           (mem_insert.mp (hZi hz)).resolve_left fun hzi => hiZ (hzi ▸ hz))
         hTZ.le)⟩
    rw [(hspec.right.left T (insert i T)).mp hcov |>.right, ih]

/-- Concrete modular Whitney symmetry `W_1 = W_1 = 2` on Boolean `B_2 = Finset (Fin 2)` and
non-self-dual `W_1 = W_2 = 3` on `B_3 = Finset (Fin 3)`. -/
example :
    (whitneySnd (Finset (Fin 2)) 1 =
        whitneySnd (Finset (Fin 2)) (latRank (⊤ : Finset (Fin 2)) - 1) ∧
      whitneySnd (Finset (Fin 2)) 1 = 2) ∧
    (whitneySnd (Finset (Fin 3)) 1 = whitneySnd (Finset (Fin 3)) 2 ∧
      whitneySnd (Finset (Fin 3)) 1 = 3) := by
  have hB2 := (exists_geometric_strict_and_eq_whitneySnd.left 2).left
  have hmod2 : ∀ A B : Finset (Fin 2),
      latRank (A ⊔ B) + latRank (A ⊓ B) = latRank A + latRank B := fun A B => by
    simp only [latRank_finset_eq_card, card_union_add_card_inter]
  have hr2 : 1 ≤ latRank (⊤ : Finset (Fin 2)) := by
    change 1 ≤ latRank (univ : Finset (Fin 2))
    rw [latRank_finset_eq_card]
    decide
  have hB3 := (exists_geometric_strict_and_eq_whitneySnd.left 3).left
  have hmod3 : ∀ A B : Finset (Fin 3),
      latRank (A ⊔ B) + latRank (A ⊓ B) = latRank A + latRank B := fun A B => by
    simp only [latRank_finset_eq_card, card_union_add_card_inter]
  have htop3 : latRank (⊤ : Finset (Fin 3)) = 3 := by
    change latRank (univ : Finset (Fin 3)) = 3
    rw [latRank_finset_eq_card]
    decide
  have hsym3 := whitneySnd_symm_of_modular hB3 hmod3 (k := 1) (by rw [htop3]; decide)
  rw [htop3] at hsym3
  have hW3_1 : whitneySnd (Finset (Fin 3)) 1 = 3 := by
    have hcard : whitneySnd (Finset (Fin 3)) 1 =
        #(univ.filter fun S : Finset (Fin 3) => #S = 1) := by
      dsimp only [whitneySnd]
      refine congrArg Finset.card ?_
      ext S
      simp only [mem_filter, mem_univ, true_and, latRank_finset_eq_card]
    exact hcard.trans (by decide)
  exact ⟨⟨whitneySnd_symm_of_modular hB2 hmod2 hr2, by decide⟩, ⟨hsym3, hW3_1⟩⟩

/-- Concrete uniform matroid `U_{3, 4}` (`W_1 = 4 < 6 = W_2`) and Fano `PG(2, 2)` (`W_1 = 7 = W_2`)
witnesses extracted from `exists_geometric_strict_and_eq_whitneySnd` and checked against
`dowling_wilson_top_heavy`, `greene_atoms_le_coatoms_and_whitneySnd`, and Rota sign alternation. -/
example :
    (∃ (L : Type) (hLat : Lattice L) (hBd : BoundedOrder L) (hFin : Fintype L)
        (hEq : DecidableEq L) (hLE : DecidableLE L) (hLT : DecidableLT L),
      letI := hLat; letI := hBd; letI := hFin; letI := hEq; letI := hLE; letI := hLT
      IsFinGeometricLattice L ∧ latRank (⊤ : L) = 3 ∧
      whitneySnd L 1 = 4 ∧ whitneySnd L 2 = 6 ∧
      whitneySnd L 1 < whitneySnd L (latRank (⊤ : L) - 1) ∧
      ∑ i ∈ range 2, whitneySnd L i ≤ ∑ j ∈ range 2, whitneySnd L (latRank (⊤ : L) - j) ∧
      0 < (-1 : ℤ) ^ (latRank (⊤ : L) - latRank (⊥ : L)) * finPosetMoebius (⊥ : L) (⊤ : L)) ∧
    (∃ (P : Type) (hLat : Lattice P) (hBd : BoundedOrder P) (hFin : Fintype P)
        (hEq : DecidableEq P) (hLE : DecidableLE P) (hLT : DecidableLT P),
      letI := hLat; letI := hBd; letI := hFin; letI := hEq; letI := hLE; letI := hLT
      IsFinGeometricLattice P ∧ latRank (⊤ : P) = 3 ∧
      whitneySnd P 1 = 7 ∧ whitneySnd P 2 = 7 ∧
      whitneySnd P 1 = whitneySnd P (latRank (⊤ : P) - 1) ∧
      ∑ i ∈ range 2, whitneySnd P i ≤ ∑ j ∈ range 2, whitneySnd P (latRank (⊤ : P) - j) ∧
      whitneySnd P 1 ≤ whitneySnd P 2 ∧
      0 < (-1 : ℤ) ^ (latRank (⊤ : P) - latRank (⊥ : P)) * finPosetMoebius (⊥ : P) (⊤ : P)) := by
  rcases exists_geometric_strict_and_eq_whitneySnd.right.right.right with ⟨hU, hFano⟩
  refine ⟨?_, ?_⟩
  · rcases hU with ⟨L, hLat, hBd, hFin, hEq, hLE, hLT, hgeom, hr, hW1, hW2⟩
    let _ := hLat; let _ := hBd; let _ := hFin; let _ := hEq; let _ := hLE; let _ := hLT
    have hr1 : 1 ≤ latRank (⊤ : L) := by omega
    refine ⟨L, hLat, hBd, hFin, hEq, hLE, hLT, hgeom, hr, hW1, hW2, ?_,
      dowling_wilson_top_heavy hgeom hr1,
      finPosetMoebius_geometric_sign_pos hgeom (bot_le : (⊥ : L) ≤ ⊤)⟩
    rw [hr, show 3 - 1 = 2 from rfl, hW1, hW2]
    decide
  · rcases hFano with ⟨P, hLat, hBd, hFin, hEq, hLE, hLT, hgeom, hr, hW1, hW2⟩
    let _ := hLat; let _ := hBd; let _ := hFin; let _ := hEq; let _ := hLE; let _ := hLT
    have hr1 : 1 ≤ latRank (⊤ : P) := by omega
    have hr2 : 2 + 1 ≤ latRank (⊤ : P) := by omega
    refine ⟨P, hLat, hBd, hFin, hEq, hLE, hLT, hgeom, hr, hW1, hW2, ?_,
      dowling_wilson_top_heavy hgeom hr1,
      (greene_atoms_le_coatoms_and_whitneySnd hgeom).right 2 (by decide) hr2,
      finPosetMoebius_geometric_sign_pos hgeom (bot_le : (⊥ : P) ≤ ⊤)⟩
    rw [hr, show 3 - 1 = 2 from rfl, hW1, hW2]

/-- Direct polynomial-time `by decide` regression checks on `finPosetMoebius`, `latRank`, and
`whitneySnd` across `M3`, `Finset (Fin 3)`, `Finset (Fin 4)` (`|L| = 16`), and `FinPartRGS 4`
(`|L| = 15`). -/
example :
    finPosetMoebius (⊥ : M3) (⊤ : M3) = 2 ∧
    finPosetMoebius (⊥ : Finset (Fin 3)) (⊤ : Finset (Fin 3)) = -1 ∧
    latRank (⊤ : Finset (Fin 4)) = 4 ∧
    whitneySnd (Finset (Fin 4)) 2 = 6 ∧
    latRank (⊤ : FinPartRGS 4) = 3 ∧
    whitneySnd (FinPartRGS 4) 1 = 6 ∧
    whitneySnd (FinPartRGS 4) 2 = 7 := by
  decide

end CslibFrontierTests.Foundations.Order.BirkhoffRotaCrapoAndDowlingWilson
