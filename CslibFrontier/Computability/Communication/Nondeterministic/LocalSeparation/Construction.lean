/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Nondeterministic.LocalSeparation.Replication
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Directed cubes and layers from constant-weight codes

This file constructs both ingredients of the local cover separation.

* `exists_guard` uses three copies of a Boolean cube. Pairing coordinates gives a cover
  by squares, with enough edges for the incidence count to be tight.
* `exists_layer_of_code` encodes words as a tree of stages. Along a branch the labels
  change at only one position per step, so two differences between words suffice for
  the cheap cover. The tree connects all copies of a word and separates distinct words
  at the end of a suitable branch. Binary addresses cost logarithmically many slots.

The number of labels and cheap witnesses grows polynomially in the word length
even when the code has exponentially many words. This construction is original.
-/

public section

namespace Cslib.Communication.Nondeterministic.LocalCover

open Finset

/-! ### A directed cube with a square decomposition

Use three copies of the Boolean cube in `2n` dimensions. Edges go to the next copy,
changing one bit. The three colors separate a two-step walk from a one-step walk.
For each pair of directions, two opposite corners have the same parity and share
the same two neighbors. This gives one witness per pair at either endpoint.
-/

namespace Cube

private abbrev Bits (n : ℕ) := (Fin n × Bool) → Bool
private abbrev Vertex (n : ℕ) := Fin 3 × Bits n

variable {n : ℕ}

private def flip (x : Bits n) (i : Fin n × Bool) : Bits n :=
  Function.update x i (!x i)

private def arc (x y : Vertex n) : Prop :=
  x.1 + 1 = y.1 ∧ ∃ i, y.2 = flip x.2 i

private theorem flip_flip (x : Bits n) (i : Fin n × Bool) : flip (flip x i) i = x := by
  simp [flip, Function.update_idem]

open Classical in
private theorem degree (x : Vertex n) : (univ.filter fun y => arc x y).card = 2 * n := by
  let f (i : Fin n × Bool) : Vertex n := (x.1 + 1, flip x.2 i)
  have hinj : Function.Injective f := by
    intro i j h
    by_contra hij
    have h' := congrArg (fun y : Vertex n => y.2 i) h
    simp [f, flip, hij] at h'
  have hn : (univ.filter fun y => arc x y) = univ.image f := by
    ext ⟨c, y⟩
    simp [arc, f, eq_comm (a := y), exists_and_left]
  rw [hn, card_image_of_injective _ hinj, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Nat.mul_comm]

-- A common neighbor flips any given discrepant bit on one of the two paths.
private theorem common_neighbors (x y : Bits n) (hne : x ≠ y) (t : Finset (Vertex n))
    (c : Fin 3) (ht : ∀ z ∈ t, z.1 = c ∧
      (∃ i, z.2 = flip x i) ∧ (∃ i, z.2 = flip y i)) : t.card ≤ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  suffices t ⊆ {(c, flip x i), (c, flip y i)} from (card_le_card this).trans card_le_two
  intro z hz
  obtain ⟨hc, ⟨j, hj⟩, k, hk⟩ := ht z hz
  rw [mem_insert, mem_singleton]
  by_cases h : i = j
  · exact Or.inl (Prod.ext hc (h ▸ hj))
  by_cases h' : i = k
  · exact Or.inr (Prod.ext hc (h' ▸ hk))
  exact (hi (by simpa [flip, h, h'] using congrFun (hj.symm.trans hk) i)).elim

private theorem sparse (s t : Finset (Vertex n))
    (h : ∀ x ∈ s, ∀ y ∈ t, arc x y) :
    s.card * t.card ≤ s.card + t.card := by
  by_cases hs : s.card ≤ 1
  · exact (Nat.mul_le_mul_right _ hs).trans (by omega)
  by_cases ht : t.card ≤ 1
  · exact (Nat.mul_le_mul_left _ ht).trans (by omega)
  obtain ⟨x, hx, x', hx', hxx⟩ := one_lt_card.mp (Nat.lt_of_not_ge hs)
  obtain ⟨y, hy, y', hy', hyy⟩ := one_lt_card.mp (Nat.lt_of_not_ge ht)
  have hxc (z) (hz : z ∈ s) : z.1 = x.1 :=
    (show ∀ a b : Fin 3, a + 1 = b + 1 → a = b by decide) _ _
      ((h z hz y hy).1.trans (h x hx y hy).1.symm)
  have hyc (z) (hz : z ∈ t) : z.1 = y.1 :=
    (h x hx z hz).1.symm.trans (h x hx y hy).1
  have ht' : t.card ≤ 2 :=
    common_neighbors x.2 x'.2 (fun he => hxx (Prod.ext (hxc x' hx').symm he)) t y.1
      fun z hz => ⟨hyc z hz, (h x hx z hz).2, (h x' hx' z hz).2⟩
  have rev (z) (hz : z ∈ s) (w) (hw : w ∈ t) : ∃ i, z.2 = flip w.2 i := by
    obtain ⟨i, hi⟩ := (h z hz w hw).2
    exact ⟨i, by rw [hi, flip_flip]⟩
  have hs' : s.card ≤ 2 :=
    common_neighbors y.2 y'.2 (fun he => hyy (Prod.ext (hyc y' hy').symm he)) s x.1
      fun z hz => ⟨hxc z hz, rev z hz y hy, rev z hz y' hy'⟩
  exact (Nat.mul_le_mul hs' ht').trans (by omega)

private def mask (i : Fin n) (x : Bits n) : Bits n :=
  fun j => if j.1 = i then false else x j

private def parity (i : Fin n) (x : Bits n) : Bool := x (i, false) ^^ x (i, true)

private theorem square (x y : Bits n) (i : Fin n) :
    (mask i x = mask i y ∧ parity i x = !parity i y) ↔
      ∃ b, y = flip x (i, b) := by
  have xor_iff : ∀ a b c d : Bool, ((a ^^ b) = !(c ^^ d)) ↔
      (a ≠ c ∧ b = d) ∨ (a = c ∧ b ≠ d) := by decide
  simp only [parity, xor_iff]
  constructor
  · rintro ⟨hm, hp⟩
    have h (b : Bool) (h1 : x (i, b) ≠ y (i, b)) (h2 : x (i, !b) = y (i, !b)) :
        y = flip x (i, b) := by
      funext ⟨j, e⟩
      by_cases hj : j = i
      · subst j
        by_cases he : e = b
        · subst e
          simpa [flip] using Bool.eq_not_of_ne h1.symm
        have he' := Bool.eq_not_of_ne he
        simp [flip, he', h2]
      · simpa [mask, hj, flip] using congrFun hm.symm (j, e)
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨false, h false h1 h2⟩
    · exact ⟨true, h true h2 h1⟩
  · rintro ⟨b, rfl⟩
    constructor
    · funext ⟨j, e⟩
      by_cases hj : j = i <;> simp [mask, hj, flip]
    · cases b <;> simp [flip]

private def labels (z : Vertex n) (outgoing : Bool) :
    Finset (Fin n × Fin 3 × Bits n × Bool) :=
  univ.image fun i : Fin n =>
    (i, if outgoing then z.1 + 1 else z.1, mask i z.2,
        if outgoing then parity i z.2 else !parity i z.2)

private theorem labels_card (z : Vertex n) (b : Bool) : (labels z b).card = n := by
  unfold labels
  rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_univ,
    Fintype.card_fin]

private theorem realizes (x y : Vertex n) :
    arc x y ↔ ∃ w, w ∈ labels x true ∧ w ∈ labels y false := by
  simp only [labels, mem_image, mem_univ, true_and, Bool.false_eq_true, ite_true, ite_false,
    arc]
  constructor
  · rintro ⟨hc, ⟨i, b⟩, hb⟩
    obtain ⟨hm, hp⟩ := (square x.2 y.2 i).mpr ⟨b, hb⟩
    exact ⟨_, ⟨i, rfl⟩, i, by rw [hc, hm, hp]⟩
  · rintro ⟨_, ⟨i, rfl⟩, j, hj⟩
    simp only [Prod.mk.injEq] at hj
    obtain ⟨rfl, hc, hm, hp⟩ := hj
    obtain ⟨b, hb⟩ := (square x.2 y.2 _).mp ⟨hm.symm, hp.symm⟩
    exact ⟨hc.symm, (_, b), hb⟩

end Cube

open Cube in
/-- Every local budget admits a guard, including the degenerate zero budget. -/
theorem exists_guard (n : ℕ) :
    ∃ (L : Type) (_ : Fintype L), Nonempty L ∧ Nonempty (Guard L n) := by
  classical
  refine ⟨Vertex n, inferInstance, inferInstance, ⟨{
    edge := arc
    loopless := fun x h => (show ∀ c : Fin 3, c + 1 ≠ c by decide) x.1 h.1
    separated := ?_
    sparse := sparse
    mass := ?_
    W := Fin n × Fin 3 × Bits n × Bool
    left := fun x => labels x true
    right := fun y => labels y false
    left_card := fun x => labels_card x true
    right_card := fun y => labels_card y false
    realizes := realizes
  }⟩⟩
  · intro x y z hxy hyz
    have h : ∀ a b c : Fin 3, a + 1 = b → b + 1 = c → a ≠ c ∧ a + 1 ≠ c := by decide
    obtain ⟨hne, ht⟩ := h _ _ _ hxy.1 hyz.1
    exact ⟨fun he => hne (congrArg Prod.fst he), fun he => ht he.1⟩
  · simp only [degree, sum_const, card_univ, Nat.nsmul_eq_mul]
    exact Nat.mul_comm _ _

end Cslib.Communication.Nondeterministic.LocalCover

namespace Cslib.Communication.Nondeterministic.LocalCover
open Finset

/-! ### Addressing consecutive stages with logarithmically many local labels

The stages form a tree whose branches are indexed by positions of a word. Stage `(i,j)`
reads feature `i` on the first `j` positions, and reads a common feature elsewhere.
Parent and child differ on at most one position. Two colors let a row name one
exception in each color, so two binary addresses suffice to exclude its own stage
and its parent while covering every other stage.
-/

namespace Stages

variable {d ℓ : ℕ}

private abbrev Stage (d : ℕ) := Fin d × Fin (d + 1)

private def parent (r : Fin d) (z : Stage d) : Stage d :=
  if z.2 = 0 then (r, 0) else (z.1, ⟨z.2.val - 1, by omega⟩)

private def color (r : Fin d) (z : Stage d) : Bool :=
  decide (z.2.val % 2 = if z.1 = r then 0 else 1)

private def target (r : Fin d) (z : Stage d) (b : Bool) : Stage d :=
  if b = color r z then z else parent r z

private theorem target_parent (r : Fin d) (z : Stage d) :
    target r z (color r (parent r z)) = parent r z := by
  obtain ⟨i, j⟩ := z
  by_cases h : j = 0
  · subst j
    by_cases e : i = r <;> simp [target, parent, color, e]
  have he : color r (parent r (i, j)) ≠ color r (i, j) := by
    have hj : 0 < j.val := Nat.pos_of_ne_zero (fun h0 => h (Fin.ext h0))
    simp only [parent, h, ite_false, color, ne_eq, decide_eq_decide]
    split <;> omega
  exact ite_eq_right he

private def fromStage (e : Stage d ↪ (Fin ℓ → Bool)) (r : Fin d) (z : Stage d) :=
  univ.image fun p : Bool × Fin ℓ => (p, e (target r z p.1) p.2)

private def toStage (e : Stage d ↪ (Fin ℓ → Bool)) (r : Fin d) (w : Stage d) :=
  univ.image fun i : Fin ℓ => ((color r w, i), !(e w i))

private theorem fromStage_card (e : Stage d ↪ (Fin ℓ → Bool)) (r : Fin d) (z : Stage d) :
    (fromStage e r z).card = 2 * ℓ := by
  rw [fromStage, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

private theorem toStage_card (e : Stage d ↪ (Fin ℓ → Bool)) (r : Fin d) (w : Stage d) :
    (toStage e r w).card = ℓ := by
  rw [toStage, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (congrArg Prod.fst h))]
  simp

private theorem address_iff (e : Stage d ↪ (Fin ℓ → Bool)) (r : Fin d) (z w : Stage d) :
    (∃ a, a ∈ fromStage e r z ∧ a ∈ toStage e r w) ↔ target r z (color r w) ≠ w := by
  constructor
  · rintro ⟨a, ha, hb⟩ he
    obtain ⟨i, -, rfl⟩ := mem_image.mp hb
    obtain ⟨p, -, hp⟩ := mem_image.mp ha
    obtain ⟨rfl, hc⟩ := Prod.mk.inj hp
    simp [he] at hc
  · intro h
    have hn : ¬∀ i, e (target r z (color r w)) i = e w i := fun g =>
      h (e.injective (funext g))
    obtain ⟨i, hi⟩ := not_forall.mp hn
    exact ⟨_, mem_image.mpr ⟨(color r w, i), mem_univ _, rfl⟩,
      mem_image.mpr ⟨i, mem_univ _, Prod.ext rfl (Bool.eq_not_of_ne hi).symm⟩⟩

-- The two bits used on branch i. At full depth all positions read the i-th bit.
private def marks (r : Fin d) (z : Stage d) (S : Finset (Fin d)) :=
  (decide (z.1 ∈ S), decide (r ∈ S))

private def mark (r : Fin d) (z : Stage d) (S : Finset (Fin d)) (i : Fin d) :=
  if i.val < z.2.val then (marks r z S).1 else (marks r z S).2

private theorem mark_target (r : Fin d) (z : Stage d) (b : Bool)
    {S T : Finset (Fin d)} (he : marks r z S = marks r z T) (i : Fin d)
    (hi : i.val + 1 ≠ z.2.val) :
    mark r z S i = mark r (target r z b) T i := by
  rw [target]
  split
  · simp [mark, he]
  rw [parent]
  split
  · next h => simpa [mark, h, marks] using congrArg Prod.snd he
  unfold mark
  rw [he]
  have hiff : i.val < z.2.val ↔ i.val < z.2.val - 1 := by omega
  simp [marks, hiff]

-- Coding the position suffices to recover the argument of the map in each image.
private def core (r : Fin d) (z : Stage d) (S V : Finset (Fin d)) :=
  V.image fun i => (i, mark r z S i)

private theorem core_card (r : Fin d) (z : Stage d) (S V : Finset (Fin d)) :
    (core r z S V).card = V.card :=
  card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

private theorem core_iff (r : Fin d) (z w : Stage d) (S T : Finset (Fin d)) :
    (∃ a, a ∈ core r z S S ∧ a ∈ core r w T Tᶜ) ↔
      ∃ i ∈ S \ T, mark r z S i = mark r w T i := by
  constructor
  · rintro ⟨a, ha, hb⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, he⟩ := mem_image.mp hb
    obtain ⟨rfl, hc⟩ := Prod.mk.inj he
    exact ⟨_, mem_sdiff.mpr ⟨hi, mem_compl.mp hj⟩, hc.symm⟩
  · rintro ⟨i, hi, he⟩
    obtain ⟨hu, hv⟩ := mem_sdiff.mp hi
    exact ⟨_, mem_image.mpr ⟨i, hu, rfl⟩,
      mem_image.mpr ⟨i, mem_compl.mpr hv, Prod.ext rfl he.symm⟩⟩

-- Disjoint padding alphabets put both loads exactly at the desired budget.
private def labelsL (n s : ℕ) (e : Stage d ↪ (Fin ℓ → Bool)) (r : Fin d)
    (z : Stage d) (S : Finset (Fin d)) :=
  (core r z S S).disjSum ((fromStage e r z).disjSum
    ((univ : Finset (Fin (n - (s + 2 * ℓ)))).disjSum (∅ : Finset (Fin (n - (s + ℓ))))))

private def labelsR (n s : ℕ) (e : Stage d ↪ (Fin ℓ → Bool)) (r : Fin d)
    (w : Stage d) (T : Finset (Fin d)) :=
  (core r w T Tᶜ).disjSum ((toStage e r w).disjSum
    ((∅ : Finset (Fin (n - (s + 2 * ℓ)))).disjSum (univ : Finset (Fin (n - (s + ℓ))))))

private theorem labels_iff (n s : ℕ) (e : Stage d ↪ (Fin ℓ → Bool)) (r : Fin d)
    (z w : Stage d) (S T : Finset (Fin d)) :
    (∃ a, a ∈ labelsL n s e r z S ∧ a ∈ labelsR n s e r w T) ↔
      (∃ i ∈ S \ T, mark r z S i = mark r w T i) ∨ target r z (color r w) ≠ w := by
  rw [← core_iff, ← address_iff e]
  simp [labelsL, labelsR, Sum.exists]

-- Group a row and a candidate target by the two bits read on the row's branch.
-- Distinct words then share a core label away from the one changing position.
private def cheapL (r : Fin d) (z : Stage d) (S : Finset (Fin d)) :=
  univ.image fun b : Bool => ((z, b), marks r z S)

private def cheapR (r : Fin d) (w : Stage d) (T : Finset (Fin d)) :
    Finset ((Stage d × Bool) × Bool × Bool) :=
  univ.filter fun ⟨⟨z, b⟩, h⟩ => target r z b = w ∧ h = marks r z T

private theorem cheap_iff (r : Fin d) (z w : Stage d) (S T : Finset (Fin d)) :
    (∃ a, a ∈ cheapL r z S ∧ a ∈ cheapR r w T) ↔
      ∃ b, target r z b = w ∧ marks r z S = marks r z T := by
  constructor
  · rintro ⟨a, hx, hy⟩
    obtain ⟨b, -, rfl⟩ := mem_image.mp hx
    exact ⟨b, (mem_filter.mp hy).2⟩
  · rintro ⟨b, h⟩
    exact ⟨_, mem_image.mpr ⟨b, mem_univ _, rfl⟩, mem_filter.mpr ⟨mem_univ _, h⟩⟩

private theorem covered_pair (n s : ℕ) (e : Stage d ↪ (Fin ℓ → Bool)) (r : Fin d)
    (z w : Stage d) (S T : Finset (Fin d)) (hdist : S ≠ T → 2 ≤ (S \ T).card) :
    (S = T ∨ (∃ a, a ∈ labelsL n s e r z S ∧ a ∈ labelsR n s e r w T)) ↔
      ((∃ a, a ∈ cheapL r z S ∧ a ∈ cheapR r w T) ∨
        (∃ a, a ∈ labelsL n s e r z S ∧ a ∈ labelsR n s e r w T)) := by
  rw [labels_iff, cheap_iff]
  constructor
  · rintro (rfl | h)
    · by_cases h : target r z (color r w) = w
      · exact Or.inl ⟨_, h, rfl⟩
      exact Or.inr (Or.inr h)
    exact Or.inr h
  rintro (⟨b, rfl, he⟩ | h)
  · by_cases hs : S = T
    · exact Or.inl hs
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (hdist hs)
    refine Or.inr (Or.inl ?_)
    by_cases h : i.val + 1 = z.2.val
    · exact ⟨j, hj, mark_target r z b he j (by omega)⟩
    exact ⟨i, hi, mark_target r z b he i h⟩
  exact Or.inr h

-- A common value propagates from each stage to the root along parent edges.
private theorem common_path (n s : ℕ) (e : Stage d ↪ (Fin ℓ → Bool)) (r : Fin d)
    (S : Finset (Fin d)) {W : Type} (u v : Stage d → W)
    (h : ∀ z w, (¬∃ a, a ∈ labelsL n s e r z S ∧ a ∈ labelsR n s e r w S) → u z = v w) :
    ∀ z, u z = v (r, 0) ∧ v z = v (r, 0) := by
  have hself (z) : u z = v z := h z z (by
    rw [labels_iff]
    simp [target])
  have hup (z) : v z = v (parent r z) :=
    (hself z).symm.trans (h _ _ (by
      rw [labels_iff]
      simp [target_parent]))
  rintro ⟨i, j⟩
  rw [hself, and_self]
  induction j using Fin.induction with
  | zero => simpa [parent] using hup (i, 0)
  | succ j ih =>
    rw [hup]
    have hp : parent r (i, j.succ) = (i, j.castSucc) := by
      rw [parent, ite_eq_right (Fin.succ_ne_zero j)]
      exact Prod.ext rfl (Fin.ext (by simp))
    rw [hp]
    exact ih

private theorem separated_pair (n s : ℕ) (e : Stage d ↪ (Fin ℓ → Bool)) (r : Fin d)
    {S T : Finset (Fin d)} (hd : S ≠ T) :
    ∃ z, ¬∃ a, a ∈ labelsL n s e r z S ∧ a ∈ labelsR n s e r z T := by
  obtain ⟨j, hj⟩ := not_forall.mp (mt Finset.ext hd)
  refine ⟨(j, Fin.last d), ?_⟩
  rw [labels_iff]
  simp [target, mark, marks, hj]

private def treeLayer (n s : ℕ) (e : Stage d ↪ (Fin ℓ → Bool)) (r : Fin d)
    (C : Finset (Finset (Fin d))) (hs : ∀ S ∈ C, S.card = s)
    (hd : d = 2 * s) (hn : s + 2 * ℓ ≤ n)
    (hdist : ∀ S ∈ C, ∀ T ∈ C, S ≠ T → 2 ≤ (S \ T).card) : Layer n where
  A := (Fin d × Bool) ⊕ ((Bool × Fin ℓ) × Bool) ⊕ Fin (n - (s + 2 * ℓ)) ⊕ Fin (n - (s + ℓ))
  S := C
  X := C × Stage d
  T := (Stage d × Bool) × Bool × Bool
  left := fun (S, z) => labelsL n s e r z S.val
  right := fun (S, z) => labelsR n s e r z S.val
  word := Prod.fst
  row := fun (S, z) => cheapL r z S.val
  col := fun (S, z) => cheapR r z S.val
  left_card := by
    rintro ⟨S, z⟩
    simp only [labelsL, card_disjSum, core_card, hs S S.property, fromStage_card,
      card_empty, card_univ, Fintype.card_fin]
    omega
  right_card := by
    rintro ⟨S, z⟩
    simp only [labelsR, card_disjSum, core_card, card_compl, hs S S.property, toStage_card,
      card_empty, card_univ, Fintype.card_fin]
    omega
  cheap := by
    rintro ⟨S, z⟩ ⟨T, w⟩
    simpa only [Subtype.val_inj] using
      covered_pair n s e r z w S.val T.val (hdist S S.property T T.property)
  path := by
    intro W u v h
    have hc (S : C) := common_path n s e r S.val (fun z => u (S, z)) (fun w => v (S, w))
      fun z w => h (S, z) (S, w) rfl
    exact ⟨fun S => v (S, r, 0), fun (S, z) => (hc S z).1, fun (S, z) => (hc S z).2⟩
  missing := by
    intro S T h
    obtain ⟨z, hz⟩ := separated_pair n s e r (mt Subtype.ext h)
    exact ⟨(S, z), (T, z), rfl, rfl, hz⟩
  diagonal := by
    rintro ⟨S, z⟩
    rw [labels_iff]
    simp [target]

end Stages

open Stages in
/-- A constant-weight code with at least two directed differences between any
two distinct words yields a layer. A branch of the stage tree exposes each feature,
one coordinate change per edge. The number of labels is independent of the code size. -/
theorem exists_layer_of_code {n s ℓ : ℕ} (C : Finset (Finset (Fin (2 * s)))) (hs : 0 < s)
    (hsize : ∀ S ∈ C, S.card = s)
    (hdist : ∀ S ∈ C, ∀ T ∈ C, S ≠ T → 2 ≤ (S \ T).card)
    (hℓ : (2 * s) * (2 * s + 1) ≤ 2 ^ ℓ) (hn : s + 2 * ℓ ≤ n) :
    ∃ D : Layer n, Fintype.card D.S = C.card ∧
      Fintype.card D.A + Fintype.card D.T ≤
        2 * (2 * s) + 4 * ℓ + 2 * n + 8 * ((2 * s) * (2 * s + 1)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Stage (2 * s)) ≤ Fintype.card (Fin ℓ → Bool) by
      simpa [Stage] using hℓ)
  refine ⟨treeLayer n s e ⟨0, by omega⟩ C hsize rfl hn hdist, ?_, ?_⟩
  · exact Fintype.card_coe C
  change Fintype.card ((Fin (2 * s) × Bool) ⊕ ((Bool × Fin ℓ) × Bool) ⊕
    Fin (n - (s + 2 * ℓ)) ⊕ Fin (n - (s + ℓ))) +
    Fintype.card ((Stage (2 * s) × Bool) × Bool × Bool) ≤ _
  simp only [Stage, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  omega

end Cslib.Communication.Nondeterministic.LocalCover
