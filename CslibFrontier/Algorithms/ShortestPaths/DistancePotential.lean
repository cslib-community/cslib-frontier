/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.DistanceMatrix
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Max
import CslibFrontier.Algorithms.ShortestPaths.Closure
import CslibFrontier.Foundations.Algebra.Order.WithTop
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Bounds.Basic

/-!
# Shortest distances and feasible potentials

A feasible potential of a weighted graph is a function `s` on its vertices with `s j ≤ s i + w` for
every arc `i → j` of weight `w`. This file relates these to the shortest distances `d` of the graph.

## Main results

* A finite graph has shortest distances if and only if it has a feasible potential
  (`exists_isShortestDistanceMatrix_iff`). Then the feasible potentials are the functions with
  `s j ≤ s i + d i j` for all `i` and `j` (`IsShortestDistanceMatrix.isFeasiblePotential_iff`).
* Upper bounds at some vertices and lower bounds at others are met by a feasible potential if and
  only if the distances from the first to the second allow it
  (`IsDistanceMatrix.exists_isFeasiblePotential_le_and_ge_iff`). In particular, a function on a
  finite set of vertices extends to a feasible potential if and only if it meets the distances
  between them (`IsShortestDistanceMatrix.exists_eqOn_iff`).
* On a finite set of vertices, every feasible potential of one graph agrees with one of another if
  and only if its distances there are at most those of the other
  (`IsShortestDistanceMatrix.exists_eqOn_iff_le`). Both graphs allow the same values there if and
  only if these distances are equal (`IsShortestDistanceMatrix.exists_eqOn_iff_eq`).
* The distance from `i` to `j` is at most `m` if and only if `s j ≤ s i + m` for every feasible
  potential `s` (`IsDistanceMatrix.le_iff_forall_isFeasiblePotential`), so it is the supremum of the
  differences `s j - s i`, also if it is `⊤` (`IsShortestDistanceMatrix.isLUB_sub`). If it is
  finite, it is the greatest difference (`IsShortestDistanceMatrix.isGreatest_sub`). The differences
  are all `a` with `-d j i ≤ a ≤ d i j`
  (`IsDistanceMatrix.exists_isFeasiblePotential_apply_eq_iff`).
* If one of two finite graphs has shortest distances and `G` is nontrivial, then the graphs have the
  same feasible potentials if and only if they have the same shortest distances
  (`isFeasiblePotential_iff_iff_isShortestDistanceMatrix`).

The potential between given bounds is a least price plus distance: the upper bounds are the prices
at their vertices, and every other vertex has a price that is too large to affect the lower bounds
or the vertices before it in an enumeration.

These results do not need finitely many vertices, but countably many, and finitely many given
values. Weights need neither inverses nor cancellation, but `ExistsAddOfLE` offsets the negative
ones. All of this holds for ordered groups and for the nonnegative numbers. A distance `⊤` is
characterized by potentials only if `G` has no greatest element; for ordered groups this means that
`G` is nontrivial.

## Relation to the source

`exists_isShortestDistanceMatrix_iff` corresponds to [Schrijver2003], Theorem 8.2, where the
condition is that no directed circuit has negative length. For potentials that form is
`ArcGraph.exists_isFeasiblePotential_iff_not_exists_negSimpleCycle`. For shortest distances, with
closed walks, it is `exists_isShortestDistanceMatrix_iff_walkWeight_nonneg`.
`IsShortestDistanceMatrix.isGreatest_sub` is after Theorem 8.3 (both p. 108). There, a potential has
to meet only the arcs that lie on a walk from `s` to `t`; here it meets all arcs. The statement of
Theorem 8.3 does not repeat the assumption of the chapter (p. 107) that no directed circuit has
negative length, which is needed for a potential to exist. Here it follows from the existence of
shortest distances. Weights lie in any linearly ordered commutative group rather than the reals; for
the first theorem a cancellative monoid is enough.

The results on potentials between bounds and on finite sets of vertices are an independent
formulation.

## References

* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003],
  Section 8.2.
-/

public section

namespace Cslib.Algorithms.ShortestPaths

variable {V G : Type*}

/-! ### Potentials of a matrix -/

section Monoid

variable [AddCommMonoid G] [LinearOrder G]

/-- **Shortest distances exist exactly when a feasible potential does.** -/
theorem exists_isShortestDistanceMatrix_iff [IsOrderedCancelAddMonoid G] [Finite V]
    {D : V → V → WithTop G} : (∃ d, IsShortestDistanceMatrix D d) ↔
      ∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s := by
  classical
  have := Fintype.ofFinite V
  rw [exists_isShortestDistanceMatrix_iff_walkWeight_nonneg]
  refine ⟨fun h => (ArcGraph.exists_isFeasiblePotential_iff_not_exists_negSimpleCycle
    (vs := Finset.univ.toList) (arcs := Finset.univ.toList) (by simp) (by simp) (by simp)).mpr ?_,
    fun ⟨s, hs⟩ _ _ hp => hs.walkWeight_nonneg hp⟩
  rintro ⟨_ | ⟨a, c⟩, hc, hlt⟩
  · exact hc.elim
  · exact (h _ _ hc.1).not_gt hlt

/-- Walks keep the feasible potentials: a matrix below `D` whose finite entries are weights of walks
has the same ones. -/
theorem IsRealizedByWalks.isFeasiblePotential_iff [IsOrderedAddMonoid G] {D d : V → V → WithTop G}
    (hw : IsRealizedByWalks D d) (hle : ∀ i j, d i j ≤ D i j) {s : V → G} :
    (distanceGraph D).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph d).IsFeasiblePotential (fun _ => True) s := by
  refine ⟨fun hs => isFeasiblePotential_distanceGraph_iff.mpr fun i j => ?_, fun hs =>
    isFeasiblePotential_distanceGraph_iff.mpr fun i j =>
      (isFeasiblePotential_distanceGraph_iff.mp hs i j).trans (add_le_add_right (hle i j) _)⟩
  cases h : d i j with
  | top => simp
  | coe w =>
    obtain ⟨p, hp, rfl⟩ := hw i j w h
    exact_mod_cast hs.le_add_walkWeight hp

/-- The feasible potentials of a graph are those that meet its shortest distances. -/
theorem IsShortestDistanceMatrix.isFeasiblePotential_iff [IsOrderedAddMonoid G]
    {D d : V → V → WithTop G} (hd : IsShortestDistanceMatrix D d) {s : V → G} :
    (distanceGraph D).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph d).IsFeasiblePotential (fun _ => True) s :=
  hd.walk.isFeasiblePotential_iff hd.le

end Monoid

/-! ### Potentials between bounds -/

section Bounds

variable [AddCommMonoid G] [LinearOrder G] [IsOrderedAddMonoid G] [ExistsAddOfLE G]
  {C D c d : V → V → WithTop G} {i j : V} {S : Set V}

/-- Some value meets finitely many lower bounds, each after adding a weight. -/
private theorem exists_forall_coe_le_add {κ : Type*} [Finite κ] (b : κ → G) (w : κ → WithTop G) :
    ∃ a : G, ∀ k, (b k : WithTop G) ≤ a + w k := by
  have (k : κ) : ∃ a : G, (b k : WithTop G) ≤ a + w k := by
    cases w k with
    | top => exact ⟨0, by simp⟩
    | coe w =>
      norm_cast
      rcases le_total 0 w with h | h
      · exact ⟨b k, le_add_of_nonneg_right h⟩
      · obtain ⟨v, hv⟩ := exists_add_of_le h
        exact ⟨b k + v, by rw [add_assoc, add_comm v, ← hv, add_zero]⟩
  choose a ha using this
  obtain ⟨M, hM⟩ := Finite.exists_le a
  exact ⟨M, fun k => (ha k).trans (add_le_add_left (WithTop.coe_le_coe.mpr (hM k)) _)⟩

/-- **Potentials between bounds**: some feasible potential is at most `a i` at each vertex `s i` and
at least `b j` at each vertex `t j` exactly when no distance from an `s i` to a `t j` rules this
out. The families are finite and may be empty or repeat vertices.

`V` must be countable: with an arc of weight `f n` from `n` to `f` for each `n : ℕ` and
`f : ℕ → ℤ`, no function is feasible, although the arcs hold the shortest distances. -/
theorem IsDistanceMatrix.exists_isFeasiblePotential_le_and_ge_iff [Countable V]
    (hd : IsDistanceMatrix d) {ι κ : Type*} [Finite ι] [Finite κ] {s : ι → V} {t : κ → V}
    {a : ι → G} {b : κ → G} :
    (∃ h, (distanceGraph d).IsFeasiblePotential (fun _ => True) h ∧
      (∀ i, h (s i) ≤ a i) ∧ ∀ j, b j ≤ h (t j)) ↔
      ∀ i j, (b j : WithTop G) ≤ a i + d (s i) (t j) := by
  simp only [isFeasiblePotential_distanceGraph_iff]
  refine ⟨fun ⟨h, hh, hs, ht⟩ i j => (WithTop.coe_le_coe.mpr (ht j)).trans
    ((hh _ _).trans (add_le_add_left (WithTop.coe_le_coe.mpr (hs i)) _)), fun hab => ?_⟩
  cases isEmpty_or_nonempty V with
  | inl _ =>
    exact ⟨isEmptyElim, isEmptyElim, fun i => isEmptyElim (s i), fun j => isEmptyElim (t j)⟩
  | inr _ =>
  obtain ⟨f, hf⟩ := exists_surjective_nat V
  -- Prices `A n` at the vertices `f n`, too large to affect a target or an earlier vertex.
  have step (n : ℕ) (A : ∀ m < n, G) : ∃ x : G,
      (∀ m hm, (A m hm : WithTop G) ≤ x + d (f n) (f m)) ∧
      ∀ j, (b j : WithTop G) ≤ x + d (f n) (t j) := by
    obtain ⟨x, hx⟩ := exists_forall_coe_le_add
      (Sum.elim (fun m : Fin n => A m m.isLt) b)
      (Sum.elim (fun m : Fin n => d (f n) (f m)) fun j => d (f n) (t j))
    exact ⟨x, fun m hm => hx (.inl ⟨m, hm⟩), fun j => hx (.inr j)⟩
  choose next hnext hnextb using step
  let A : ℕ → G := WellFounded.fix Nat.lt_wfRel.wf next
  have hA (n : ℕ) : A n = next n fun m _ => A m := WellFounded.fix_eq _ _ _
  -- The potential is the least price plus distance, over the `s i` and all `f n`.
  let q : ι ⊕ ℕ → V := Sum.elim s f
  let B : ι ⊕ ℕ → G := Sum.elim a A
  have hmin (v : V) : ∃ k, ∀ l, (B k : WithTop G) + d (q k) v ≤ B l + d (q l) v := by
    obtain ⟨m, rfl⟩ := hf v
    obtain ⟨k, hk⟩ := Finite.exists_min fun k : ι ⊕ Fin (m + 1) =>
      (B (k.map id Fin.val) : WithTop G) + d (q (k.map id Fin.val)) (f m)
    refine ⟨_, Sum.rec (fun i => hk (.inl i)) fun n => ?_⟩
    rcases Nat.lt_or_ge m n with h | h
    · refine (hk (.inr (Fin.last m))).trans ?_
      simpa [B, q, hd.self, hA n] using hnext n (fun m _ => A m) m h
    · exact hk (.inr ⟨n, Nat.lt_succ_of_le h⟩)
  choose k hk using hmin
  have hfin (v : V) : (B (k v) : WithTop G) + d (q (k v)) v ≠ ⊤ := by
    obtain ⟨m, rfl⟩ := hf v
    exact ne_top_of_le_ne_top (by simp [B, q, hd.self]) (hk (f m) (.inr m))
  choose h hh using fun v => WithTop.ne_top_iff_exists.mp (hfin v)
  refine ⟨h, fun u v => ?_, fun i => ?_, fun j => ?_⟩
  · rw [hh, hh, add_assoc]
    exact (hk v (k u)).trans (add_le_add_right (hd.tri _ _ _) _)
  · rw [← WithTop.coe_le_coe, hh]
    simpa [B, q, hd.self] using hk (s i) (.inl i)
  · rw [← WithTop.coe_le_coe, hh]
    rcases k (t j) with i | n
    · exact hab i j
    · simpa only [B, q, Sum.elim_inr, hA n] using hnextb n (fun m _ => A m) j

/-- **Partial potentials**: on a finite set `S`, the values `p` are those of a feasible potential
exactly when they meet the distances within `S`.

`S` must be finite even if `V` is countable: with an arc of weight `0` from each `n : ℕ` to one more
vertex, the values `-n` do not extend to that vertex. -/
theorem IsShortestDistanceMatrix.exists_eqOn_iff [Countable V] (hd : IsShortestDistanceMatrix D d)
    (hS : S.Finite) {p : V → G} :
    (∃ t, (distanceGraph D).IsFeasiblePotential (fun _ => True) t ∧ Set.EqOn t p S) ↔
      ∀ i ∈ S, ∀ j ∈ S, (p j : WithTop G) ≤ p i + d i j := by
  have := hS.to_subtype
  have h := hd.exists_isFeasiblePotential_le_and_ge_iff (s := ((↑) : S → V)) (t := ((↑) : S → V))
    (a := fun i => p i) (b := fun i => p i)
  simpa only [hd.isFeasiblePotential_iff, Set.EqOn, le_antisymm_iff, Subtype.forall,
    forall₂_and] using h

/-- **Distances are the least bounds that all feasible potentials meet**. In particular, if the
distance from `i` to `j` is `⊤`, then no `m : G` bounds the values at `j` by those at `i` plus
`m`. If `G` had a greatest element, then it would be such a bound. -/
theorem IsDistanceMatrix.le_iff_forall_isFeasiblePotential [Countable V] [NoMaxOrder G]
    (hd : IsDistanceMatrix d) {m : WithTop G} :
    d i j ≤ m ↔ ∀ s, (distanceGraph d).IsFeasiblePotential (fun _ => True) s →
      (s j : WithTop G) ≤ s i + m := by
  refine ⟨fun h s hs => (isFeasiblePotential_distanceGraph_iff.mp hs i j).trans
    (add_le_add_right h _), fun h => ?_⟩
  by_contra! hlt
  obtain ⟨m, rfl⟩ := WithTop.ne_top_iff_exists.mp (hlt.trans_le le_top).ne
  obtain ⟨b, hmb, hb⟩ : ∃ b : G, m < b ∧ (b : WithTop G) ≤ d i j := by
    cases hw : d i j with
    | top => exact (exists_gt m).imp fun b hb => ⟨hb, le_top⟩
    | coe w => exact ⟨w, by rw [hw] at hlt; exact_mod_cast hlt, le_rfl⟩
  obtain ⟨s, hs, hi, hj⟩ := (hd.exists_isFeasiblePotential_le_and_ge_iff (s := fun _ : Unit => i)
    (t := fun _ : Unit => j) (a := 0) (b := fun _ => b)).mpr (by simpa using hb)
  have hji : s j ≤ s i + m := mod_cast h s hs
  exact (((hj ()).trans hji).trans (add_le_of_nonpos_left (hi ()))).not_gt hmb

/-- **Projected containment**: on a finite set `S`, every feasible potential of `C` agrees with one
of `D` exactly when the distances of `C` within `S` are at most those of `D`. For `S = Set.univ`
this compares the feasible potentials themselves.

Only "if" needs `S` to be finite, and only "only if" needs `G` to have no greatest element. -/
theorem IsShortestDistanceMatrix.exists_eqOn_iff_le [Countable V] [NoMaxOrder G]
    (hc : IsShortestDistanceMatrix C c) (hd : IsShortestDistanceMatrix D d) (hS : S.Finite) :
    (∀ s, (distanceGraph C).IsFeasiblePotential (fun _ => True) s →
      ∃ t, (distanceGraph D).IsFeasiblePotential (fun _ => True) t ∧ Set.EqOn t s S) ↔
      ∀ i ∈ S, ∀ j ∈ S, c i j ≤ d i j := by
  simp only [hd.exists_eqOn_iff hS, hc.isFeasiblePotential_iff,
    hc.le_iff_forall_isFeasiblePotential]
  exact ⟨fun h i hi j hj s hs => h s hs i hi j hj, fun h s hs i hi j hj => h i hi j hj s hs⟩

/-- **Equal projections**: the feasible potentials of `C` and `D` take the same values on a finite
set `S` exactly when the distances within `S` are the same. -/
theorem IsShortestDistanceMatrix.exists_eqOn_iff_eq [Countable V] [NoMaxOrder G]
    (hc : IsShortestDistanceMatrix C c) (hd : IsShortestDistanceMatrix D d) (hS : S.Finite) :
    (∀ p, (∃ s, (distanceGraph C).IsFeasiblePotential (fun _ => True) s ∧ Set.EqOn s p S) ↔
      ∃ t, (distanceGraph D).IsFeasiblePotential (fun _ => True) t ∧ Set.EqOn t p S) ↔
      ∀ i ∈ S, ∀ j ∈ S, c i j = d i j := by
  refine ⟨fun h i hi j hj => le_antisymm ?_ ?_, fun h p => ?_⟩
  · exact (hc.exists_eqOn_iff_le hd hS).mp
      (fun s hs => (h s).mp ⟨s, hs, Set.eqOn_refl _ _⟩) i hi j hj
  · exact (hd.exists_eqOn_iff_le hc hS).mp
      (fun s hs => (h s).mpr ⟨s, hs, Set.eqOn_refl _ _⟩) i hi j hj
  · rw [hc.exists_eqOn_iff hS, hd.exists_eqOn_iff hS]
    exact forall₄_congr fun i hi j hj => by rw [h i hi j hj]

end Bounds

/-! ### Extending partial potentials -/

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {D d : V → V → WithTop G} {i j : V}

/-- **Partial potentials extend**: values `t` on a set `S` of vertices that meet the distances
within `S` extend to a feasible potential. The values of `t` outside `S` are ignored, and `S` may be
empty. -/
theorem IsDistanceMatrix.exists_isFeasiblePotential_eqOn [Finite V] (hd : IsDistanceMatrix d)
    {S : Set V} {t : V → G} (ht : ∀ i ∈ S, ∀ j ∈ S, (t j : WithTop G) ≤ t i + d i j) :
    ∃ s, (distanceGraph d).IsFeasiblePotential (fun _ => True) s ∧ Set.EqOn s t S := by
  obtain ⟨s, hs, h₁, h₂⟩ := (hd.exists_isFeasiblePotential_le_and_ge_iff (s := ((↑) : S → V))
    (t := ((↑) : S → V)) (a := fun i => t i) (b := fun i => t i)).mpr
    fun i j => ht i i.property j j.property
  exact ⟨s, hs, fun i hi => le_antisymm (h₁ ⟨i, hi⟩) (h₂ ⟨i, hi⟩)⟩

/-! ### The distances are tight -/

/-- **The differences of feasible potentials**: with any value `a` at `i`, some feasible potential
has the value `a + b` at `j` exactly when `-d j i ≤ b ≤ d i j`. -/
theorem IsDistanceMatrix.exists_isFeasiblePotential_apply_eq_iff [Finite V]
    (hd : IsDistanceMatrix d) (a b : G) :
    (∃ s, (distanceGraph d).IsFeasiblePotential (fun _ => True) s ∧ s i = a ∧ s j = a + b) ↔
      (b : WithTop G) ≤ d i j ∧ ((-b : G) : WithTop G) ≤ d j i := by
  constructor
  · rintro ⟨s, hs, hi, hj⟩
    rw [isFeasiblePotential_distanceGraph_iff] at hs
    have h₁ := hs i j
    have h₂ := hs j i
    rw [hi, hj] at h₁ h₂
    refine ⟨WithTop.le_of_add_le_add_left (WithTop.coe_ne_top (a := a)) (by exact_mod_cast h₁),
      WithTop.le_of_add_le_add_left (WithTop.coe_ne_top (a := a + b)) ?_⟩
    rwa [← WithTop.coe_add, add_neg_cancel_right]
  · rintro ⟨h₁, h₂⟩
    rcases eq_or_ne i j with rfl | hij
    · rw [hd.self] at h₁ h₂
      obtain rfl : b = 0 := le_antisymm (by exact_mod_cast h₁)
        (neg_nonpos.mp (by exact_mod_cast h₂))
      obtain ⟨s, hs, hst⟩ := hd.exists_isFeasiblePotential_eqOn (S := {i}) (t := fun _ => a)
        (by simp [hd.self])
      exact ⟨s, hs, hst rfl, by simpa using hst rfl⟩
    classical
    obtain ⟨s, hs, hst⟩ := hd.exists_isFeasiblePotential_eqOn (S := {i, j})
      (t := fun v => if v = i then a else a + b) (by
        rintro x (rfl | rfl) y (rfl | rfl)
        · simp [hd.self]
        · simpa [hij.symm] using add_le_add_right h₁ (a : WithTop G)
        · have := add_le_add_right h₂ ((a + b : G) : WithTop G)
          rw [← WithTop.coe_add, add_neg_cancel_right] at this
          simpa [hij.symm] using this
        · simp [hd.self])
    refine ⟨s, hs, ?_, ?_⟩
    · simpa using hst (Set.mem_insert_self i {j})
    · simpa [hij.symm] using hst (Set.mem_insert_of_mem i rfl)

/-- Any `b` within a distance is reached: some feasible potential is at least `b` greater at `j`
than at `i`. For the distance `⊤` that is every `b`. -/
theorem IsDistanceMatrix.exists_isFeasiblePotential_add_le [Finite V] (hd : IsDistanceMatrix d)
    {b : G} (hb : (b : WithTop G) ≤ d i j) :
    ∃ s, (distanceGraph d).IsFeasiblePotential (fun _ => True) s ∧ s i + b ≤ s j := by
  obtain ⟨s, hs, hi, hj⟩ := (hd.exists_isFeasiblePotential_le_and_ge_iff (s := fun _ : Unit => i)
    (t := fun _ : Unit => j) (a := 0) (b := fun _ => b)).mpr (by simpa using hb)
  exact ⟨s, hs, (add_le_of_nonpos_left (hi ())).trans (hj ())⟩

/-- A finite distance is attained. -/
theorem IsDistanceMatrix.exists_isFeasiblePotential_eq_add [Finite V] (hd : IsDistanceMatrix d)
    {w : G} (hw : d i j = w) :
    ∃ s, (distanceGraph d).IsFeasiblePotential (fun _ => True) s ∧ s j = s i + w := by
  obtain ⟨s, hs, hle⟩ := hd.exists_isFeasiblePotential_add_le hw.ge
  refine ⟨s, hs, le_antisymm ?_ hle⟩
  have := isFeasiblePotential_distanceGraph_iff.mp hs i j
  rw [hw] at this
  exact_mod_cast this

/-- **The distance is the greatest difference of a feasible potential** (after [Schrijver2003],
Theorem 8.3). -/
theorem IsShortestDistanceMatrix.isGreatest_sub [Finite V] (hd : IsShortestDistanceMatrix D d)
    {w : G} (hw : d i j = w) :
    IsGreatest ((fun s => s j - s i) ''
      {s : V → G | (distanceGraph D).IsFeasiblePotential (fun _ => True) s}) w := by
  constructor
  · obtain ⟨s, hs, h⟩ := hd.exists_isFeasiblePotential_eq_add hw
    exact ⟨s, hd.isFeasiblePotential_iff.mpr hs, by simp [h]⟩
  · rintro _ ⟨s, hs, rfl⟩
    have := isFeasiblePotential_distanceGraph_iff.mp (hd.isFeasiblePotential_iff.mp hs) i j
    rw [hw] at this
    exact sub_le_iff_le_add'.mpr (by exact_mod_cast this)

/-- **The distance is the supremum of the differences of feasible potentials**, also if it is `⊤`:
then the differences are unbounded. -/
theorem IsShortestDistanceMatrix.isLUB_sub [Countable V] [Nontrivial G]
    (hd : IsShortestDistanceMatrix D d) (i j : V) :
    IsLUB ((fun s => ((s j - s i : G) : WithTop G)) ''
      {s : V → G | (distanceGraph D).IsFeasiblePotential (fun _ => True) s}) (d i j) :=
  isLUB_iff_le_iff.mpr fun m => by
    simp only [hd.le_iff_forall_isFeasiblePotential, mem_upperBounds, Set.forall_mem_image,
      Set.mem_ofPred_eq, hd.isFeasiblePotential_iff, ForMathlib.WithTop.coe_le_coe_add_iff]

/-- **Distances are the least bounds**: they lie below every matrix `M` that all feasible potentials
meet. `G` must be nontrivial for the distance `⊤`: if `0` is the only value, then an entry `0`
constrains no more than `⊤`. -/
theorem IsDistanceMatrix.le_of_forall [Finite V] [Nontrivial G] {M : V → V → WithTop G}
    (hd : IsDistanceMatrix d) (hM : ∀ s, (distanceGraph d).IsFeasiblePotential (fun _ => True) s →
      (distanceGraph M).IsFeasiblePotential (fun _ => True) s) (i j : V) : d i j ≤ M i j :=
  hd.le_iff_forall_isFeasiblePotential.mpr fun s hs =>
    isFeasiblePotential_distanceGraph_iff.mp (hM s hs) i j

/-- **Graphs have the same feasible potentials if and only if they have the same shortest
distances.** This is for graphs with a feasible potential: `D` has one, because it has shortest
distances. -/
theorem isFeasiblePotential_iff_iff_isShortestDistanceMatrix [Finite V] [Nontrivial G]
    {B : V → V → WithTop G} (hd : IsShortestDistanceMatrix D d) :
    (∀ s, (distanceGraph B).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s) ↔ IsShortestDistanceMatrix B d := by
  refine ⟨fun h => ?_, fun h s => h.isFeasiblePotential_iff.trans hd.isFeasiblePotential_iff.symm⟩
  obtain ⟨s, hs⟩ := exists_isShortestDistanceMatrix_iff.mp ⟨d, hd⟩
  obtain ⟨e, he⟩ := exists_isShortestDistanceMatrix_iff.mpr ⟨s, (h s).mpr hs⟩
  obtain rfl : e = d := funext₂ fun i j =>
    (he.exists_eqOn_iff_eq hd Set.finite_univ).mp
      (fun p => by simpa only [Set.eqOn_univ, exists_eq_right] using h p) i trivial j trivial
  exact he

end Cslib.Algorithms.ShortestPaths
