/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.BoxesFromLeaves
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable.Values
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Pruned.Codes
public import Mathlib.Data.Nat.Digits.Defs
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Orders
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn

/-!
# Prefix trees, query values, partitions, and frontier invariants for box queries

Pure combinatorial semantics for sparse threshold box queries: contributing query leaves
and `queryValue`, decimal prefix encodings (`prefixCode`, `usedFrom`, `starsFrom`,
`Compatible`, `Good`, `children`), leaf-set partitions and potentials (`possibleLeaves`,
`potential`), and the traversal `FrontierInvariant` with leaf-mass and work accounting.

## Main definitions

* `BoxQuery.queryLeaves`: contributing leaves of order at most the threshold.
* `BoxQuery.queryValue`: sparse threshold query value over canonical boxes and low-order leaves.
* `BoxQuery.children`: ordered list of valid child prefixes expanded from a pending prefix.
* `BoxQuery.FrontierInvariant`: disjointness and value-partition invariant of a traversal frontier.

## Main results

* `BoxQuery.queryValue_encoding`: identifies `queryValue` with the original bilinear product.
* `BoxQuery.card_queryLeaves`: counts `queryLeaves` via the alpha counts through the threshold.
* `BoxQuery.FrontierInvariant.expand`: expanding a non-leaf prefix preserves the frontier invariant.
* `BoxQuery.FrontierInvariant.finish`: finishing a complete leaf updates finished/pending sums.

## References

Reuses the finite box partition of [AlmanWilliams2026, Section 4.2] through `BoxesFromLeaves`.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery

open Finset Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- The contributing leaves actually visited by the threshold-pruned query traversal. -/
@[expose] def queryLeaves {L : ℕ} (m t : ℕ) (η : OutStr L) : Finset (Leaf L) :=
  univ.filter fun τ => Leaf.Contributes τ η ∧ order m τ ≤ (t : ℤ)

/-- A low leaf is evaluated directly; a threshold leaf selects its existing canonical box. -/
@[expose] def leafQueryValue {L : ℕ} (m t : ℕ) (η : OutStr L)
    (a b : Leaf L → ℤ) (τ : Leaf L) : ℤ :=
  if order m τ < (t : ℤ) then a τ * b τ else
    BoxTable.slotValue a b (BoxTable.cubeSlot (starBelow η τ))

/-- Mathematical value accumulated by the complete sparse query. -/
@[expose] def queryValue {L : ℕ} (m t : ℕ) (η : OutStr L) (a b : Leaf L → ℤ) : ℤ :=
  ∑ τ ∈ queryLeaves m t η, leafQueryValue m t η a b τ

@[simp] theorem mem_queryLeaves {L m t : ℕ} {η : OutStr L} {τ : Leaf L} :
    τ ∈ queryLeaves m t η ↔ Leaf.Contributes τ η ∧ order m τ ≤ (t : ℤ) := by
  simp [queryLeaves]

private def thresholdLeaves {L : ℕ} (m t : ℕ) (η : OutStr L) : Finset (Leaf L) :=
  univ.filter fun τ => Leaf.Contributes τ η ∧ order m τ = (t : ℤ)

private theorem starBelow_isBox {L m t : ℕ} {η : OutStr L} {τ : Leaf L}
    (hτ : Leaf.Contributes τ η) (hord : order m τ = (t : ℤ)) :
    IsBox m t (starBelow η τ) := by
  obtain ⟨V, hV, hπ⟩ := mem_biUnion.mp (starBelow_mem hτ hord)
  exact boxesAt_isBox hV hπ

private theorem slotValue_cubeSlot {L m t : ℕ} (a b : Leaf L → ℤ) (π : Cube L)
    (hπ : IsBox m t π) :
    BoxTable.slotValue a b (BoxTable.cubeSlot π) = boxValue a b π.starLevels.card π := by
  rw [BoxTable.slotValue, BoxTable.slotCube_cubeSlot hπ]
  exact congrArg (boxValue a b · π) (BoxTable.recordStars_slot _ _)

/-- Each exact-threshold contributing leaf selects one output box, with no repetitions. -/
theorem sum_threshold_values {L m t : ℕ} (ht : t ≤ m) (η : OutStr L)
    (hη : (innerSetO η).card = m) (a b : Leaf L → ℤ) :
    (∑ τ ∈ univ.filter (fun τ : Leaf L =>
      Leaf.Contributes τ η ∧ order m τ = (t : ℤ)),
        BoxTable.slotValue a b (BoxTable.cubeSlot (starBelow η τ))) =
      ∑ π ∈ (boxLevelSets m t η).biUnion (boxesAt η),
        boxValue a b π.starLevels.card π := by
  refine sum_bij (fun τ _ => starBelow η τ)
    (fun _ hτ => starBelow_mem (mem_filter.mp hτ).2.1 (mem_filter.mp hτ).2.2)
    (fun _ _ _ _ h => by simpa only [starsToP0_starBelow] using congrArg Cube.starsToP0 h)
    (fun π hπ => let ⟨τ, ⟨⟨hc, ho⟩, hτ⟩, _⟩ := existsUnique_starBelow_eq ht hη hπ
      ⟨τ, mem_filter.mpr ⟨mem_univ _, hc, ho⟩, hτ⟩)
    fun _ hτ => slotValue_cubeSlot a b _
      (starBelow_isBox (mem_filter.mp hτ).2.1 (mem_filter.mp hτ).2.2)

/-- The sparse traversal's exact sum is the existing low-products-plus-box-values formula. -/
theorem queryValue_eq_low_add_boxes {L m t : ℕ} (ht : t ≤ m) (η : OutStr L)
    (hη : (innerSetO η).card = m) (a b : Leaf L → ℤ) :
    queryValue m t η a b =
      (∑ τ ∈ lowLeaves m t η, a τ * b τ) +
        ∑ π ∈ (boxLevelSets m t η).biUnion (boxesAt η),
          boxValue a b π.starLevels.card π := by
  have hsplit : queryLeaves m t η = lowLeaves m t η ∪ thresholdLeaves m t η := by
    ext τ
    simp only [mem_queryLeaves, lowLeaves, thresholdLeaves, mem_filter, mem_univ,
      true_and, mem_union]
    exact ⟨fun ⟨hc, ho⟩ => (lt_or_eq_of_le ho).imp (⟨hc, ·⟩) (⟨hc, ·⟩),
      fun | .inl ⟨hc, ho⟩ | .inr ⟨hc, ho⟩ => ⟨hc, by omega⟩⟩
  have hdisj : Disjoint (lowLeaves m t η) (thresholdLeaves m t η) :=
    disjoint_left.mpr fun _ hl hh =>
      ((mem_filter.mp hl).2.2.ne (mem_filter.mp hh).2.2).elim
  rw [queryValue, hsplit, sum_union hdisj, ← sum_threshold_values ht η hη a b]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ hτ => ite_eq_left (mem_filter.mp hτ).2.2)
    (sum_congr rfl fun _ hτ => ite_eq_right (not_lt.mpr (mem_filter.mp hτ).2.2.ge))

/-- With the existing tensor encodings, the actual query expression is the bilinear product. -/
theorem queryValue_encoding {L m t : ℕ} (ht : t ≤ m) (η : OutStr L)
    (hη : (innerSetO η).card = m) (a : LeftStr L → ℤ) (b : RightStr L → ℤ) :
    queryValue m t η (encodingL a) (encodingR b) = bilinearProduct a b η := by
  rw [queryValue_eq_low_add_boxes ht η hη, bilinearProduct_eq_boxQuery m t ht a b η hη, boxQuery]
  congr 1
  rw [← sum_biUnion (boxesAt_pairwiseDisjoint η _)]
  refine sum_congr rfl fun π hπ => ?_
  obtain ⟨V, hV, hπV⟩ := mem_biUnion.mp hπ
  exact boxValue_eq_val L m t π.starLevels.card a b π
    (mem_boxesWithStars.mpr ⟨boxesAt_isBox hV hπV, rfl⟩)

/-- The sparse traversal visits exactly the existing alpha counts through the threshold. -/
theorem card_queryLeaves {L m : ℕ} (t : ℕ) (η : OutStr L)
    (hη : (innerSetO η).card = m) :
    (queryLeaves m t η).card = ∑ d ∈ range (t + 1), alpha m d := by
  have hsort : queryLeaves m t η = (range (t + 1)).biUnion fun d =>
      univ.filter fun τ : Leaf L => Leaf.Contributes τ η ∧ order m τ = (d : ℤ) := by
    ext τ
    simp only [mem_queryLeaves, mem_biUnion, mem_range, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨hc, ho⟩ => ⟨(order m τ).toNat, ?_, hc,
      (Int.toNat_of_nonneg (order_nonneg hη hc)).symm⟩, fun ⟨_, _, hc, _⟩ => ⟨hc, by omega⟩⟩
    have := order_nonneg hη hc
    omega
  rw [hsort, card_biUnion fun d _ d' _ hne => disjoint_left.mpr fun _ hd hd' =>
    hne (by exact_mod_cast (mem_filter.mp hd).2.2.symm.trans (mem_filter.mp hd').2.2)]
  exact sum_congr rfl fun d _ => card_contributing_of_order η hη d

/-- The sparse set never exceeds the complete contributing leaf set. -/
theorem card_queryLeaves_le {L m : ℕ} (t : ℕ) (η : OutStr L)
    (hη : (innerSetO η).card = m) : (queryLeaves m t η).card ≤ 10 ^ m := by
  rw [← card_filter_contributes η hη]
  exact card_le_card fun τ hτ => mem_filter.mpr ⟨mem_univ _, (mem_queryLeaves.mp hτ).1⟩

/-- Its cardinality also fits the original native encoding span. -/
theorem card_queryLeaves_le_span {L m : ℕ} (t : ℕ) (η : OutStr L)
    (hη : (innerSetO η).card = m) : (queryLeaves m t η).card ≤ 10 ^ L := by
  have hm : m ≤ L := by simpa only [hη, card_univ, Fintype.card_fin] using
    (card_le_univ (innerSetO η))
  exact (card_queryLeaves_le t η hη).trans (Nat.pow_le_pow_right (by decide) hm)

/-- Extend an output beyond its real depth only to make prefix operations total. -/
@[expose] def outAt {L : ℕ} (η : OutStr L) (k : ℕ) : OutVar :=
  if h : k < L then η ⟨k, h⟩ else .z 0 0

@[simp] theorem outAt_fin {L : ℕ} (η : OutStr L) (k : Fin L) :
    outAt η k.val = η k := by simp [outAt, k.isLt]

/-- Existing native term digits accumulated in least-significant-first order. -/
@[expose] def prefixCode (xs : List Term) : ℕ :=
  Nat.ofDigits 10 (xs.map fun lam => (DigitCodes.termDigits.symm lam).val)

/-- Number of inner non-P0 choices in a prefix beginning at the supplied level. -/
@[expose] def usedFrom {L : ℕ} (η : OutStr L) : ℕ → List Term → ℕ
  | _, [] => 0
  | k, lam :: xs =>
    (if (outAt η k).IsInner ∧ lam ≠ .P0 then 1 else 0) + usedFrom η (k + 1) xs

/-- Initial inner P0 choices, ending at the first non-P0 inner coordinate. -/
@[expose] def starsFrom {L : ℕ} (η : OutStr L) : ℕ → List Term → ℕ
  | _, [] => 0
  | k, lam :: xs =>
    if (outAt η k).IsInner then
      if lam = .P0 then 1 + starsFrom η (k + 1) xs else 0
    else starsFrom η (k + 1) xs

/-- Prefix compatibility uses the existing tensor contribution relation at each coordinate. -/
@[expose] def Compatible {L : ℕ} (η : OutStr L) : ℕ → List Term → Prop
  | _, [] => True
  | k, lam :: xs => lam.Contributes (outAt η k) ∧ Compatible η (k + 1) xs

instance {L : ℕ} (η : OutStr L) (k : ℕ) (xs : List Term) :
    Decidable (Compatible η k xs) := by
  induction xs generalizing k with
  | nil => exact isTrue trivial
  | cons lam xs ih => exact inferInstanceAs
      (Decidable (lam.Contributes (outAt η k) ∧ Compatible η (k + 1) xs))

/-- A valid logical task is a compatible prefix within the original order budget. -/
@[expose] def Good {L : ℕ} (η : OutStr L) (t : ℕ) (xs : List Term) : Prop :=
  xs.length ≤ L ∧ Compatible η 0 xs ∧ usedFrom η 0 xs ≤ t

instance {L : ℕ} (η : OutStr L) (t : ℕ) (xs : List Term) : Decidable (Good η t xs) :=
  inferInstanceAs (Decidable (xs.length ≤ L ∧ Compatible η 0 xs ∧ usedFrom η 0 xs ≤ t))

@[simp] theorem prefixCode_nil : prefixCode [] = 0 := rfl

/-- Appending one real term gives the actual native add/multiply code update. -/
theorem prefixCode_append (xs : List Term) (lam : Term) :
    prefixCode (xs ++ [lam]) = prefixCode xs +
      (DigitCodes.termDigits.symm lam).val * 10 ^ xs.length := by
  simp [prefixCode, Nat.ofDigits_append, Nat.mul_comm]

/-- Every partial code is below the next actual decimal power. -/
theorem prefixCode_lt (xs : List Term) : prefixCode xs < 10 ^ xs.length := by
  simpa only [prefixCode, List.length_map] using
    Nat.ofDigits_lt_base_pow_length (by decide)
      (List.forall_mem_map.mpr fun lam _ => (DigitCodes.termDigits.symm lam).isLt)

theorem usedFrom_le {L : ℕ} (η : OutStr L) (k : ℕ) (xs : List Term) :
    usedFrom η k xs ≤ xs.length := by
  induction xs generalizing k with
  | nil => simp [usedFrom]
  | cons lam xs ih =>
    simp only [usedFrom, List.length_cons]
    split <;> have := ih (k + 1) <;> omega

theorem starsFrom_le {L : ℕ} (η : OutStr L) (k : ℕ) (xs : List Term) :
    starsFrom η k xs ≤ xs.length := by
  induction xs generalizing k with
  | nil => simp [starsFrom]
  | cons lam xs ih =>
    simp only [starsFrom, List.length_cons]
    split_ifs <;> have := ih (k + 1) <;> omega

/-- Inner-choice counts add across adjacent prefix segments. -/
theorem usedFrom_append {L : ℕ} (η : OutStr L) (k : ℕ) (xs ys : List Term) :
    usedFrom η k (xs ++ ys) = usedFrom η k xs + usedFrom η (k + xs.length) ys := by
  induction xs generalizing k with
  | nil => simp [usedFrom]
  | cons lam xs ih =>
    simp [usedFrom, ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- Initial stars continue into a later segment exactly while no inner non-P0 occurred. -/
theorem starsFrom_append {L : ℕ} (η : OutStr L) (k : ℕ) (xs ys : List Term) :
    starsFrom η k (xs ++ ys) = starsFrom η k xs +
      if usedFrom η k xs = 0 then starsFrom η (k + xs.length) ys else 0 := by
  induction xs generalizing k with
  | nil => simp [starsFrom, usedFrom]
  | cons lam xs ih =>
    simp only [List.cons_append, starsFrom, usedFrom, List.length_cons]
    have hshift : k + (xs.length + 1) = k + 1 + xs.length := by omega
    rw [hshift]
    by_cases hi : (outAt η k).IsInner <;> by_cases hp : lam = .P0 <;>
      simp [hi, hp, ih, Nat.add_assoc]

/-- Compatibility composes along real adjacent coordinates. -/
theorem compatible_append {L : ℕ} (η : OutStr L) (k : ℕ) (xs ys : List Term) :
    Compatible η k (xs ++ ys) ↔ Compatible η k xs ∧ Compatible η (k + xs.length) ys := by
  induction xs generalizing k with
  | nil => simp [Compatible]
  | cons lam xs ih =>
    simp [Compatible, ih, Nat.add_left_comm, Nat.add_comm, and_assoc]

/-- The actual used-count update when a child term is appended. -/
theorem usedFrom_append_one {L : ℕ} (η : OutStr L) (xs : List Term) (lam : Term) :
    usedFrom η 0 (xs ++ [lam]) = usedFrom η 0 xs +
      if (outAt η xs.length).IsInner ∧ lam ≠ .P0 then 1 else 0 := by
  simp [usedFrom_append, usedFrom]

/-- The actual initial-star update needed by a threshold box key. -/
theorem starsFrom_append_one {L : ℕ} (η : OutStr L) (xs : List Term) (lam : Term) :
    starsFrom η 0 (xs ++ [lam]) = starsFrom η 0 xs +
      if (outAt η xs.length).IsInner ∧ lam = .P0 ∧ usedFrom η 0 xs = 0 then 1 else 0 := by
  rw [starsFrom_append]
  by_cases hused : usedFrom η 0 xs = 0 <;>
    by_cases hi : (outAt η xs.length).IsInner <;> by_cases hp : lam = .P0 <;>
    simp [starsFrom, hused, hi, hp]

/-- Permitted child terms, expressed using existing contribution and the real order budget. -/
@[expose] def allowedTerms {L : ℕ} (η : OutStr L) (t : ℕ) (xs : List Term) : Finset Term :=
  univ.filter fun lam => lam.Contributes (outAt η xs.length) ∧
    usedFrom η 0 xs + (if (outAt η xs.length).IsInner ∧ lam ≠ .P0 then 1 else 0) ≤ t

/-- Each actual child has precisely the same finite validity test as the prefix invariant. -/
theorem good_append_iff {L t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : Good η t xs) (hk : xs.length < L) (lam : Term) :
    Good η t (xs ++ [lam]) ↔ lam ∈ allowedTerms η t xs := by
  simp only [Good, List.length_append, List.length_singleton, compatible_append,
    Nat.zero_add, Compatible, and_true, usedFrom_append_one, allowedTerms,
    mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h.2.1.2, h.2.2⟩,
    fun h => ⟨by omega, ⟨hx.2.1, h.1⟩, h.2⟩⟩

/-- At an inner coordinate, P0 is always available and indexed terms require spare budget. -/
theorem mem_allowedTerms_inner {L t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : usedFrom η 0 xs ≤ t) (hi : (outAt η xs.length).IsInner) (lam : Term) :
    lam ∈ allowedTerms η t xs ↔ lam = .P0 ∨ usedFrom η 0 xs < t := by
  have hc : lam.Contributes (outAt η xs.length) :=
    (Term.contributes_iff _ _).mpr (Or.inl hi)
  simp only [allowedTerms, mem_filter, mem_univ, true_and, hc, hi, true_and]
  by_cases hp : lam = .P0
  · simp [hp, hx]
  · simp [hp]

/-- At an outer coordinate only its existing private term is permitted. -/
theorem mem_allowedTerms_outer {L t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : usedFrom η 0 xs ≤ t) (hi : ¬(outAt η xs.length).IsInner) (lam : Term) :
    lam ∈ allowedTerms η t xs ↔ lam = (outAt η xs.length).privateTerm := by
  simp [allowedTerms, Term.contributes_iff, hi, hx]

/-- Every internal valid task has a child, independently of the remaining order budget. -/
theorem allowedTerms_nonempty {L t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : Good η t xs) : (allowedTerms η t xs).Nonempty := by
  by_cases hi : (outAt η xs.length).IsInner
  · exact ⟨.P0, (mem_allowedTerms_inner hx.2.2 hi _).mpr (Or.inl rfl)⟩
  · exact ⟨_, (mem_allowedTerms_outer hx.2.2 hi _).mpr rfl⟩

theorem card_allowedTerms_le {L : ℕ} (η : OutStr L) (t : ℕ) (xs : List Term) :
    (allowedTerms η t xs).card ≤ 10 := by
  simpa only [card_univ, card_term] using card_le_univ (allowedTerms η t xs)

private theorem indexed_ne_P0 (d : Fin 9) :
    DigitCodes.termDigits ⟨d.val, by omega⟩ ≠ Term.P0 := by decide +revert

private theorem ne_P0_iff_indexed (lam : Term) :
    lam ≠ .P0 ↔ ∃ d : Fin 9, DigitCodes.termDigits ⟨d.val, by omega⟩ = lam := by
  decide +revert

/-- Ordered children matching the native push order, with P0 first at inner coordinates. -/
@[expose] def children {L : ℕ} (η : OutStr L) (t : ℕ) (xs : List Term) : List (List Term) :=
  if (outAt η xs.length).IsInner then
    (xs ++ [.P0]) :: (if usedFrom η 0 xs < t then
      List.ofFn fun d : Fin 9 => xs ++ [DigitCodes.termDigits ⟨d.val, by omega⟩] else [])
  else [xs ++ [(outAt η xs.length).privateTerm]]

/-- The ordered native family contains exactly the existing permitted terms. -/
theorem mem_children {L t : ℕ} {η : OutStr L} {xs ys : List Term}
    (hx : usedFrom η 0 xs ≤ t) :
    ys ∈ children η t xs ↔ ∃ lam ∈ allowedTerms η t xs, ys = xs ++ [lam] := by
  by_cases hi : (outAt η xs.length).IsInner
  · rw [children, ite_eq_left hi]
    by_cases hu : usedFrom η 0 xs < t
    · simp only [hu, ite_true, List.mem_cons, List.mem_ofFn]
      refine ⟨?_, fun ⟨lam, _, h⟩ => ?_⟩
      · rintro (rfl | ⟨d, rfl⟩)
        · exact ⟨.P0, (mem_allowedTerms_inner hx hi _).mpr (Or.inl rfl), rfl⟩
        · exact ⟨_, (mem_allowedTerms_inner hx hi _).mpr (Or.inr hu), rfl⟩
      · rcases eq_or_ne lam .P0 with rfl | hp
        · exact Or.inl h
        · obtain ⟨d, rfl⟩ := (ne_P0_iff_indexed lam).mp hp
          exact Or.inr ⟨d, h.symm⟩
    · simp only [hu, ite_false, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun h => ⟨.P0, (mem_allowedTerms_inner hx hi _).mpr (Or.inl rfl), h⟩,
        fun ⟨lam, hlam, h⟩ => ((mem_allowedTerms_inner hx hi lam).mp hlam).resolve_right hu ▸ h⟩
  · simp only [children, hi, ↓reduceIte, List.mem_singleton]
    exact ⟨fun h => ⟨_, (mem_allowedTerms_outer hx hi _).mpr rfl, h⟩,
      fun ⟨lam, hlam, h⟩ => (mem_allowedTerms_outer hx hi lam).mp hlam ▸ h⟩

/-- Each native child is a valid later prefix. -/
theorem good_of_mem_children {L t : ℕ} {η : OutStr L} {xs ys : List Term}
    (hx : Good η t xs) (hk : xs.length < L) (hy : ys ∈ children η t xs) : Good η t ys := by
  obtain ⟨lam, hlam, rfl⟩ := (mem_children hx.2.2).mp hy
  exact (good_append_iff hx hk lam).mpr hlam

/-- Each child advances exactly one original level. -/
theorem length_of_mem_children {L t : ℕ} {η : OutStr L} {xs ys : List Term}
    (hx : usedFrom η 0 xs ≤ t) (hy : ys ∈ children η t xs) : ys.length = xs.length + 1 := by
  obtain ⟨lam, _, rfl⟩ := (mem_children hx).mp hy
  simp

/-- Distinct native labels give distinct children, including the distinguished P0 branch. -/
theorem children_nodup {L : ℕ} (η : OutStr L) (t : ℕ) (xs : List Term) :
    (children η t xs).Nodup := by
  unfold children
  split_ifs
  · refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_ofFn.mpr fun i j hij => ?_⟩
    · obtain ⟨d, hd⟩ := List.mem_ofFn.mp h
      exact indexed_ne_P0 d (by simpa using List.append_cancel_left hd)
    · exact Fin.ext (by simpa using List.append_cancel_left hij)
  · simp
  · simp

/-- The native constant-size fanout never exceeds ten tasks. -/
theorem children_length_le {L : ℕ} (η : OutStr L) (t : ℕ) (xs : List Term) :
    (children η t xs).length ≤ 10 := by
  unfold children
  split_ifs <;> simp

/-- The ordered native children are the image of the finite permitted label set. -/
theorem children_toFinset {L t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : usedFrom η 0 xs ≤ t) :
    (children η t xs).toFinset = (allowedTerms η t xs).image (fun lam => xs ++ [lam]) := by
  ext ys
  simp [mem_children hx, eq_comm]

/-- All original full tensor leaves extending a prefix within the original order cap. -/
@[expose] def possibleLeaves {L : ℕ} (η : OutStr L) (t : ℕ)
    (xs : List Term) : Finset (Leaf L) :=
  univ.filter fun τ => Good η t (List.ofFn τ) ∧ xs.IsPrefix (List.ofFn τ)

@[simp] theorem mem_possibleLeaves {L t : ℕ} {η : OutStr L} {xs : List Term} {τ : Leaf L} :
    τ ∈ possibleLeaves η t xs ↔ Good η t (List.ofFn τ) ∧ xs.IsPrefix (List.ofFn τ) := by
  simp [possibleLeaves]

/-- Valid full tasks make every earlier prefix valid. -/
theorem Good.of_prefix {L t : ℕ} {η : OutStr L} {xs ys : List Term}
    (hy : Good η t ys) (hp : xs.IsPrefix ys) : Good η t xs := by
  obtain ⟨zs, rfl⟩ := hp
  obtain ⟨hlen, hcompat, hused⟩ := hy
  simp only [List.length_append, compatible_append, usedFrom_append] at hlen hcompat hused
  exact ⟨by omega, hcompat.1, by omega⟩

private def privateTail {L : ℕ} (η : OutStr L) (k n : ℕ) : List Term :=
  List.ofFn fun i : Fin n => (outAt η (k + i.val)).privateTerm

private theorem privateTail_succ {L : ℕ} (η : OutStr L) (k n : ℕ) :
    privateTail η k (n + 1) = (outAt η k).privateTerm :: privateTail η (k + 1) n := by
  simp only [privateTail, List.ofFn_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ]
  congr 2 with i : 1
  exact congrArg (fun m => (outAt η m).privateTerm) (by omega)

private theorem privateTail_compatible {L : ℕ} (η : OutStr L) (k n : ℕ) :
    Compatible η k (privateTail η k n) := by
  induction n generalizing k with
  | zero => simp [privateTail, Compatible]
  | succ n ih =>
    rw [privateTail_succ]
    exact ⟨(Term.contributes_iff _ _).mpr (Or.inr rfl), ih _⟩

private theorem privateTail_used {L : ℕ} (η : OutStr L) (k n : ℕ) :
    usedFrom η k (privateTail η k n) = 0 := by
  induction n generalizing k with
  | zero => simp [privateTail, usedFrom]
  | succ n ih =>
    by_cases hi : (outAt η k).IsInner <;>
      simp [privateTail_succ, usedFrom, ih, hi, (OutVar.privateTerm_eq_P0_iff _).mpr]

/-- Filling unprocessed coordinates with their existing private term gives a real leaf. -/
theorem possibleLeaves_nonempty {L t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : Good η t xs) : (possibleLeaves η t xs).Nonempty := by
  let ys := xs ++ privateTail η xs.length (L - xs.length)
  have hlen : ys.length = L := by simp [ys, privateTail, Nat.add_sub_of_le hx.1]
  refine ⟨fun i => ys.get (Fin.cast hlen.symm i), mem_possibleLeaves.mpr ?_⟩
  rw [(List.ofFn_congr hlen ys.get).symm.trans (List.ofFn_get ys)]
  refine ⟨⟨hlen.le, (compatible_append η 0 xs _).mpr ⟨hx.2.1, ?_⟩, ?_⟩, ⟨_, rfl⟩⟩
  · simpa only [Nat.zero_add] using privateTail_compatible η xs.length (L - xs.length)
  · simpa [ys, usedFrom_append, privateTail_used] using hx.2.2

/-- All valid full leaves are possible at the initial empty prefix. -/
@[simp] theorem possibleLeaves_nil {L : ℕ} (η : OutStr L) (t : ℕ) :
    possibleLeaves η t [] = univ.filter fun τ : Leaf L => Good η t (List.ofFn τ) := by
  ext τ
  simp

/-- A complete valid prefix has just its original full leaf. -/
theorem possibleLeaves_ofFn {L t : ℕ} {η : OutStr L} (τ : Leaf L)
    (hτ : Good η t (List.ofFn τ)) : possibleLeaves η t (List.ofFn τ) = {τ} := by
  ext σ
  simp only [mem_possibleLeaves, mem_singleton]
  exact ⟨fun h => List.ofFn_injective (h.2.eq_of_length (by simp)).symm,
    fun h => h.symm ▸ ⟨hτ, List.prefix_rfl⟩⟩

/-- Different appended terms have disjoint possible-leaf sets. -/
theorem possibleLeaves_disjoint {L t : ℕ} {η : OutStr L} (xs : List Term)
    {a b : Term} (hab : a ≠ b) :
    Disjoint (possibleLeaves η t (xs ++ [a])) (possibleLeaves η t (xs ++ [b])) :=
  disjoint_left.mpr fun _ ha hb => by
    have heqa := List.prefix_iff_eq_take.mp (mem_possibleLeaves.mp ha).2
    have heqb := List.prefix_iff_eq_take.mp (mem_possibleLeaves.mp hb).2
    simp only [List.length_append, List.length_singleton] at heqa heqb
    exact hab (by simpa using List.append_cancel_left (heqa.trans heqb.symm))

/-- Every possible leaf extends the prefix by exactly one permitted child term. -/
theorem possibleLeaves_child_iff {L t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : Good η t xs) (hk : xs.length < L) (τ : Leaf L) :
    τ ∈ possibleLeaves η t xs ↔
      ∃ lam ∈ allowedTerms η t xs, τ ∈ possibleLeaves η t (xs ++ [lam]) := by
  simp only [mem_possibleLeaves]
  refine ⟨fun ⟨hτ, zs, hzs⟩ => ?_, fun ⟨_, _, hτ, hp⟩ => ⟨hτ, (List.prefix_append _ _).trans hp⟩⟩
  rcases zs with _ | ⟨lam, tail⟩
  · have := congrArg List.length hzs
    simp at this; omega
  · have hp : (xs ++ [lam]).IsPrefix (List.ofFn τ) :=
      ⟨tail, by simpa only [List.append_assoc, List.singleton_append] using hzs⟩
    exact ⟨lam, (good_append_iff hx hk lam).mp (hτ.of_prefix hp), hτ, hp⟩

/-- The children partition exactly the original possible leaves. -/
theorem possibleLeaves_eq_biUnion {L t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : Good η t xs) (hk : xs.length < L) :
    possibleLeaves η t xs = (allowedTerms η t xs).biUnion
      (fun lam => possibleLeaves η t (xs ++ [lam])) := by
  ext τ
  rw [possibleLeaves_child_iff hx hk, mem_biUnion]

/-- Partitioning preserves the number of actual possible full leaves. -/
theorem card_possibleLeaves_children {L t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : Good η t xs) (hk : xs.length < L) :
    (possibleLeaves η t xs).card = ∑ lam ∈ allowedTerms η t xs,
      (possibleLeaves η t (xs ++ [lam])).card := by
  rw [possibleLeaves_eq_biUnion hx hk, card_biUnion]
  intro a _ b _ hab
  exact possibleLeaves_disjoint xs hab

/-- Partitioning preserves every additive semantic value of possible leaves. -/
theorem sum_possibleLeaves_children {G : Type*} [AddCommMonoid G] {L t : ℕ}
    {η : OutStr L} {xs : List Term} (hx : Good η t xs) (hk : xs.length < L)
    (f : Leaf L → G) :
    ∑ τ ∈ possibleLeaves η t xs, f τ = ∑ lam ∈ allowedTerms η t xs,
      ∑ τ ∈ possibleLeaves η t (xs ++ [lam]), f τ := by
  rw [possibleLeaves_eq_biUnion hx hk, sum_biUnion]
  intro a _ b _ hab
  exact possibleLeaves_disjoint xs hab

/-- A task's finite work potential counts all remaining levels of its possible full leaves. -/
@[expose] def potential {L : ℕ} (η : OutStr L) (t : ℕ) (xs : List Term) : ℕ :=
  (L - xs.length + 1) * (possibleLeaves η t xs).card

/-- The complete child family has strictly less finite work potential than its valid parent. -/
theorem sum_potential_children_lt {L t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : Good η t xs) (hk : xs.length < L) :
    (∑ lam ∈ allowedTerms η t xs, potential η t (xs ++ [lam])) < potential η t xs := by
  have hsub : L - (xs.length + 1) + 1 = L - xs.length := by omega
  simp only [potential, List.length_append, List.length_singleton, hsub, ← mul_sum,
    ← card_possibleLeaves_children hx hk]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (possibleLeaves_nonempty hx).card_pos

/-- Ordered native child sums agree with the duplicate-free finite label partition. -/
theorem sum_children_eq {G : Type*} [AddCommMonoid G] {L t : ℕ}
    {η : OutStr L} {xs : List Term} (hx : usedFrom η 0 xs ≤ t) (f : List Term → G) :
    ((children η t xs).map f).sum = ∑ lam ∈ allowedTerms η t xs, f (xs ++ [lam]) := by
  rw [← List.sum_toFinset f (children_nodup η t xs), children_toFinset hx, sum_image]
  intro a _ b _ hab
  simpa only [List.cons.injEq, and_true] using List.append_cancel_left hab

/-- Actual native child order preserves the count of possible full leaves. -/
theorem sum_card_possibleLeaves_children {L t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : Good η t xs) (hk : xs.length < L) :
    ((children η t xs).map fun ys => (possibleLeaves η t ys).card).sum =
      (possibleLeaves η t xs).card := by
  rw [sum_children_eq hx.2.2]
  exact (card_possibleLeaves_children hx hk).symm

/-- Actual native child order preserves every additive value attached to full leaves. -/
theorem sum_values_children {G : Type*} [AddCommMonoid G] {L t : ℕ}
    {η : OutStr L} {xs : List Term} (hx : Good η t xs) (hk : xs.length < L)
    (f : Leaf L → G) :
    ((children η t xs).map fun ys => ∑ τ ∈ possibleLeaves η t ys, f τ).sum =
      ∑ τ ∈ possibleLeaves η t xs, f τ := by
  rw [sum_children_eq hx.2.2]
  exact (sum_possibleLeaves_children hx hk f).symm

/-- Replacing a task by its actual ordered child list strictly decreases finite work. -/
theorem sum_potential_children_list_lt {L t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : Good η t xs) (hk : xs.length < L) :
    ((children η t xs).map (potential η t)).sum < potential η t xs := by
  rw [sum_children_eq hx.2.2]
  exact sum_potential_children_lt hx hk

/-- The actual empty root has the original full-depth leaf-count potential. -/
@[simp] theorem potential_nil {L : ℕ} (η : OutStr L) (t : ℕ) :
    potential η t [] = (L + 1) * (possibleLeaves η t []).card := by
  simp [potential]

/-- Every finite task has at least one potential unit, including an actual full leaf. -/
theorem potential_pos {L t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : Good η t xs) : 0 < potential η t xs :=
  Nat.mul_pos (by omega) (possibleLeaves_nonempty hx).card_pos

/-- The finite work potential also bounds the number of actual pending task records. -/
theorem length_le_sum_potential {L t : ℕ} {η : OutStr L} (tasks : List (List Term))
    (hgood : ∀ xs ∈ tasks, Good η t xs) :
    tasks.length ≤ (tasks.map (potential η t)).sum := by
  induction tasks with
  | nil => simp
  | cons xs tasks ih =>
    have := potential_pos (hgood xs List.mem_cons_self)
    have := ih fun ys hy => hgood ys (List.mem_cons_of_mem _ hy)
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- Number of possible full leaves represented by the pending task list. -/
@[expose] def leafMass {L : ℕ} (η : OutStr L) (t : ℕ) (tasks : List (List Term)) : ℕ :=
  (tasks.map fun xs => (possibleLeaves η t xs).card).sum

/-- Additive value of all full leaves represented by the pending task list. -/
@[expose] def frontierValue {G : Type*} [AddCommMonoid G] {L : ℕ}
    (η : OutStr L) (t : ℕ) (f : Leaf L → G) (tasks : List (List Term)) : G :=
  (tasks.map fun xs => ∑ τ ∈ possibleLeaves η t xs, f τ).sum

/-- Finite depth potential of all pending tasks. -/
@[expose] def frontierWork {L : ℕ} (η : OutStr L) (t : ℕ)
    (tasks : List (List Term)) : ℕ := (tasks.map (potential η t)).sum

/-- The initial frontier contains exactly the original allowed full leaves. -/
@[simp] theorem leafMass_root {L : ℕ} (η : OutStr L) (t : ℕ) :
    leafMass η t [[]] = (possibleLeaves η t []).card := by simp [leafMass]

/-- The initial frontier's value is the original allowed-leaf sum. -/
@[simp] theorem frontierValue_root {G : Type*} [AddCommMonoid G] {L : ℕ}
    (η : OutStr L) (t : ℕ) (f : Leaf L → G) :
    frontierValue η t f [[]] = ∑ τ ∈ possibleLeaves η t [], f τ := by
  simp [frontierValue]

/-- Initial finite depth potential charges at most one full-depth path per allowed leaf. -/
@[simp] theorem frontierWork_root {L : ℕ} (η : OutStr L) (t : ℕ) :
    frontierWork η t [[]] = (L + 1) * (possibleLeaves η t []).card := by
  simp [frontierWork]

/-- Each pending leaf contributes at least one unit of finite depth potential. -/
theorem leafMass_le_frontierWork {L : ℕ} (η : OutStr L) (t : ℕ)
    (tasks : List (List Term)) : leafMass η t tasks ≤ frontierWork η t tasks := by
  induction tasks with
  | nil => simp [leafMass, frontierWork]
  | cons xs tasks ih =>
    simp only [leafMass, frontierWork, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) ih

/-- Replacing a task with its real children preserves the represented leaf count. -/
theorem leafMass_expand {L t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : Good η t xs) (hk : xs.length < L) (tasks : List (List Term)) :
    leafMass η t (children η t xs ++ tasks) = leafMass η t (xs :: tasks) := by
  simp only [leafMass, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    sum_card_possibleLeaves_children hx hk]

/-- Replacing a task with its real children preserves every additive semantic sum. -/
theorem frontierValue_expand {G : Type*} [AddCommMonoid G] {L t : ℕ}
    {η : OutStr L} {xs : List Term} (hx : Good η t xs) (hk : xs.length < L)
    (f : Leaf L → G) (tasks : List (List Term)) :
    frontierValue η t f (children η t xs ++ tasks) = frontierValue η t f (xs :: tasks) := by
  simp only [frontierValue, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    sum_values_children hx hk f]

/-- The actual ordered expansion strictly decreases the pending finite work potential. -/
theorem frontierWork_expand_lt {L t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : Good η t xs) (hk : xs.length < L) (tasks : List (List Term)) :
    frontierWork η t (children η t xs ++ tasks) < frontierWork η t (xs :: tasks) := by
  simp only [frontierWork, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  exact Nat.add_lt_add_right (sum_potential_children_list_lt hx hk) _

/-- Finishing a valid full leaf removes exactly one possible-leaf occurrence. -/
theorem leafMass_finish {L t : ℕ} {η : OutStr L} (τ : Leaf L)
    (hτ : Good η t (List.ofFn τ)) (tasks : List (List Term)) :
    leafMass η t (List.ofFn τ :: tasks) = 1 + leafMass η t tasks := by
  simp [leafMass, possibleLeaves_ofFn τ hτ]

/-- Finishing that leaf removes precisely its original additive value. -/
theorem frontierValue_finish {G : Type*} [AddCommMonoid G] {L t : ℕ}
    {η : OutStr L} (τ : Leaf L) (hτ : Good η t (List.ofFn τ))
    (f : Leaf L → G) (tasks : List (List Term)) :
    frontierValue η t f (List.ofFn τ :: tasks) = f τ + frontierValue η t f tasks := by
  simp [frontierValue, possibleLeaves_ofFn τ hτ]

/-- A completed leaf has exactly one unit of remaining depth potential. -/
theorem frontierWork_finish {L t : ℕ} {η : OutStr L} (τ : Leaf L)
    (hτ : Good η t (List.ofFn τ)) (tasks : List (List Term)) :
    frontierWork η t (List.ofFn τ :: tasks) = 1 + frontierWork η t tasks := by
  simp [frontierWork, potential, possibleLeaves_ofFn τ hτ]

/-- Finite conservation data used to relate native accumulator contents to the root sum.
There is no execution, charged-time, layout or intermediate-fitting field. -/
structure FrontierInvariant {G : Type*} [AddCommMonoid G] {L : ℕ}
    (η : OutStr L) (t : ℕ) (f : Leaf L → G)
    (finished : List (Leaf L)) (tasks : List (List Term)) : Prop where
  /-- Every pending prefix obeys the original query and order cap. -/
  good : ∀ xs ∈ tasks, Good η t xs
  /-- Completed and pending leaf occurrences account for the original finite leaf count. -/
  mass : finished.length + leafMass η t tasks = leafMass η t [[]]
  /-- Completed and pending values account for the original finite root sum. -/
  value : (finished.map f).sum + frontierValue η t f tasks = frontierValue η t f [[]]
  /-- Pending finite depth potential does not exceed the original root potential. -/
  work : frontierWork η t tasks ≤ frontierWork η t [[]]

/-- The actual initial empty prefix satisfies the finite conservation invariant. -/
theorem FrontierInvariant.initial {G : Type*} [AddCommMonoid G] {L : ℕ}
    (η : OutStr L) (t : ℕ) (f : Leaf L → G) : FrontierInvariant η t f [] [[]] := by
  refine ⟨?_, by simp, by simp, Nat.le_refl _⟩
  intro xs hx
  obtain rfl : xs = [] := by simpa only [List.mem_singleton] using hx
  simp [Good, Compatible, usedFrom]

/-- Actual child expansion preserves conservation while advancing finite work. -/
theorem FrontierInvariant.expand {G : Type*} [AddCommMonoid G] {L t : ℕ}
    {η : OutStr L} {f : Leaf L → G} {finished : List (Leaf L)}
    {xs : List Term} {tasks : List (List Term)}
    (h : FrontierInvariant η t f finished (xs :: tasks)) (hk : xs.length < L) :
    FrontierInvariant η t f finished (children η t xs ++ tasks) := by
  have hx : Good η t xs := h.good xs (by simp)
  refine ⟨fun ys hy => ?_, ?_, ?_, (frontierWork_expand_lt hx hk tasks).le.trans h.work⟩
  · rcases List.mem_append.mp hy with hy | hy
    · exact good_of_mem_children hx hk hy
    · exact h.good ys (by simp [hy])
  · rw [leafMass_expand hx hk]
    exact h.mass
  · rw [frontierValue_expand hx hk]
    exact h.value

/-- Finishing one actual leaf transfers its occurrence and value to the completed prefix. -/
theorem FrontierInvariant.finish {G : Type*} [AddCommMonoid G] {L t : ℕ}
    {η : OutStr L} {f : Leaf L → G} {finished : List (Leaf L)} {τ : Leaf L}
    {tasks : List (List Term)}
    (h : FrontierInvariant η t f finished (List.ofFn τ :: tasks)) :
    FrontierInvariant η t f (finished ++ [τ]) tasks := by
  have hτ : Good η t (List.ofFn τ) := h.good _ (by simp)
  refine ⟨fun xs hx => h.good xs (by simp [hx]), ?_, ?_, ?_⟩
  · simpa only [leafMass_finish τ hτ, List.length_append, List.length_singleton,
      Nat.add_assoc] using h.mass
  · simpa only [frontierValue_finish τ hτ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, add_assoc] using h.value
  · have hw := h.work
    rw [frontierWork_finish τ hτ] at hw; omega

/-- At the empty frontier the accumulated original leaf values equal the exact root sum. -/
theorem FrontierInvariant.finished_value {G : Type*} [AddCommMonoid G] {L t : ℕ}
    {η : OutStr L} {f : Leaf L → G} {finished : List (Leaf L)}
    (h : FrontierInvariant η t f finished []) :
    (finished.map f).sum = ∑ τ ∈ possibleLeaves η t [], f τ := by
  simpa [frontierValue] using h.value

/-- The actual finished prefix cannot exceed the original number of allowed full leaves. -/
theorem FrontierInvariant.finished_length_le {G : Type*} [AddCommMonoid G] {L t : ℕ}
    {η : OutStr L} {f : Leaf L → G} {finished : List (Leaf L)}
    {tasks : List (List Term)} (h : FrontierInvariant η t f finished tasks) :
    finished.length ≤ (possibleLeaves η t []).card := by
  have hm := h.mass
  rw [leafMass_root] at hm; omega

/-- The pending native record count fits below the same original finite root potential. -/
theorem FrontierInvariant.pending_length_le {G : Type*} [AddCommMonoid G] {L t : ℕ}
    {η : OutStr L} {f : Leaf L → G} {finished : List (Leaf L)}
    {tasks : List (List Term)} (h : FrontierInvariant η t f finished tasks) :
    tasks.length ≤ (L + 1) * (possibleLeaves η t []).card := by
  exact (length_le_sum_potential tasks h.good).trans (h.work.trans_eq (frontierWork_root η t))

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery
