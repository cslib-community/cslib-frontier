/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Open-Addressed Linear Probing: Order Invariance and Cyclic Overflow Pigeonhole

Zero-`Real`, computable model of open-addressed linear probing on a cyclic table `Fin m`:

1. **Knuth insertion-order invariance** (`linearProbeOccupiedList_perm`): the final set of
   occupied slots depends only on the multiset of raw hash values, not their insertion order.
2. **Cyclic-interval overflow pigeonhole** (`mem_linearProbeOccupiedList_of_overflow`): if at
   least `a + extra` raw hashes land in a cyclic interval of length `a`, then all `extra` slots
   immediately following the interval are occupied.

## Main definitions

* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.cyclicSlot`: cyclic slot offset
  `(start + off) mod m`.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.skipOccupiedAux`: bounded forward scan
  counting consecutive occupied slots.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.linearProbeInsertSlot`,
  `linearProbeOccupiedList`: single-step and sequential linear-probing occupancy.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.linearProbingProbes`: unsuccessful probe
  count (`1` plus skipped occupied slots).

## Main results

* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.cyclicSlot_add`: additive composition of
  cyclic slot offsets.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.le_skipOccupiedAux_of_forall_mem`: lower
  bound on skipped slots from a contiguous occupied run.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.linearProbeOccupiedList_perm`: Knuth
  insertion-order invariance.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.mem_linearProbeOccupiedList_of_overflow`:
  cyclic-interval overflow pigeonhole lemma.

## Implementation notes

* `skipOccupiedAux` takes an explicit fuel parameter initialized to `m` so termination is
  structural and fully computable; its specification is captured by the private `Prop`-valued
  structures `SkipOccupiedSpec` and `FirstFreeSpec`.
* `linearProbeOccupiedList_perm` is proved via `List.Perm.foldl_eq` by establishing right
  commutativity of `linearProbeInsertSlot`, splitting on whether two insertions collide on their
  first free slot (`cyclicSlot_skipOccupied_insert_eq`) or land in distinct free slots.
* `mem_linearProbeOccupiedList_of_overflow` argues by contradiction on the inductive invariant
  `card_inter_window_ge_of_notMem`: if an overflow slot `start + a + j` remains free, every hash
  landing in `[start, start + a)` must settle strictly before that barrier.

## References

* [PaghPaghRuzic2009]
* [PatrascuThorup2010]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.DataStructure.Dictionary.CuckooAndTabulation

section Table

variable (m : ℕ) [NeZero m]

/-- Cyclic slot offset `(start + off) mod m` in a table of size `m` (`[NeZero m]`). -/
@[expose] def cyclicSlot (start : Fin m) (off : ℕ) : Fin m :=
  ⟨(start.val + off) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩

/-- Bounded forward scan counting consecutive occupied slots starting at `start`. -/
@[expose] def skipOccupiedAux (occ : Finset (Fin m)) (start : Fin m) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel + 1, acc =>
    if cyclicSlot m start acc ∈ occ then skipOccupiedAux occ start fuel (acc + 1) else acc

/-- Insert one raw hash slot `h : Fin m` into `occ` at the first unoccupied cyclic slot. -/
@[expose] def linearProbeInsertSlot (occ : Finset (Fin m)) (h : Fin m) : Finset (Fin m) :=
  insert (cyclicSlot m h (skipOccupiedAux m occ h m 0)) occ

/-- Sequentially insert a list of raw hash values into an empty table of size `m`. -/
@[expose] def linearProbeOccupiedList (hs : List (Fin m)) : Finset (Fin m) :=
  hs.foldl (linearProbeInsertSlot m) ∅

/-- Cyclic slot shifts compose additively: shifting by `a + b` equals shifting by `a` then `b`. -/
theorem cyclicSlot_add (start : Fin m) (a b : ℕ) :
    cyclicSlot m start (a + b) = cyclicSlot m (cyclicSlot m start a) b := by
  ext
  simp [cyclicSlot, Nat.add_assoc]

private lemma cyclicSlot_add_right_mod (start : Fin m) (a : ℕ) :
    cyclicSlot m start (a + m) = cyclicSlot m start a := by
  ext
  simp [cyclicSlot, ← Nat.add_assoc]

private lemma cyclicSlot_surj (start s : Fin m) :
    ∃ j < m, cyclicSlot m start j = s := by
  have hs := start.isLt
  have hss := s.isLt
  by_cases h : start.val ≤ s.val
  · refine ⟨s.val - start.val, by omega, ?_⟩
    ext
    simp only [cyclicSlot]
    have hsum : start.val + (s.val - start.val) = s.val := by omega
    rw [hsum, Nat.mod_eq_of_lt s.isLt]
  · refine ⟨m + s.val - start.val, by omega, ?_⟩
    ext
    simp only [cyclicSlot]
    have hsum : start.val + (m + s.val - start.val) = s.val + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]

/-- Specification of the bounded cyclic scan `skipOccupiedAux m occ start fuel acc`. -/
private structure SkipOccupiedSpec (occ : Finset (Fin m))
    (start : Fin m) (fuel acc : ℕ) : Prop where
  /-- The returned offset is at least the starting accumulator. -/
  ge_acc : acc ≤ skipOccupiedAux m occ start fuel acc
  /-- The scan advances by at most `fuel` steps. -/
  le_add_fuel : skipOccupiedAux m occ start fuel acc ≤ acc + fuel
  /-- Every intermediate offset strictly before the returned offset is occupied. -/
  mem_of_lt : ∀ j, acc ≤ j → j < skipOccupiedAux m occ start fuel acc →
    cyclicSlot m start j ∈ occ
  /-- If the scan stops before exhausting `fuel`, the stopping slot is unoccupied. -/
  notMem_of_lt : skipOccupiedAux m occ start fuel acc < acc + fuel →
    cyclicSlot m start (skipOccupiedAux m occ start fuel acc) ∉ occ

/-- First-free-slot specification of `skipOccupiedAux m occ start m 0` when `occ` is not full. -/
private structure FirstFreeSpec (occ : Finset (Fin m)) (start : Fin m) : Prop where
  /-- The first free offset is strictly less than the table size `m`. -/
  lt_size : skipOccupiedAux m occ start m 0 < m
  /-- The slot at the returned offset is unoccupied. -/
  notMem : cyclicSlot m start (skipOccupiedAux m occ start m 0) ∉ occ
  /-- Every strictly earlier cyclic slot from `start` is already occupied. -/
  mem_of_lt : ∀ j < skipOccupiedAux m occ start m 0, cyclicSlot m start j ∈ occ

private lemma skipOccupiedAux_spec (occ : Finset (Fin m)) (start : Fin m) (fuel acc : ℕ) :
    SkipOccupiedSpec m occ start fuel acc := by
  induction fuel generalizing acc with
  | zero =>
    refine ⟨le_rfl, Nat.le_add_right acc 0, fun j hj1 hj2 => ?_, fun h => ?_⟩
    · simp only [skipOccupiedAux] at hj2
      omega
    · simp only [skipOccupiedAux] at h
      omega
  | succ fuel ih =>
    by_cases hmem : cyclicSlot m start acc ∈ occ
    · have hrec : skipOccupiedAux m occ start (fuel + 1) acc =
          skipOccupiedAux m occ start fuel (acc + 1) := by
        simp [skipOccupiedAux, hmem]
      have hih := ih (acc + 1)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrec]
        have := hih.ge_acc
        omega
      · rw [hrec]
        have := hih.le_add_fuel
        omega
      · intro j hj1 hj2
        rw [hrec] at hj2
        by_cases hja : j = acc
        · exact hja ▸ hmem
        · exact hih.mem_of_lt j (by omega) hj2
      · intro hlt
        rw [hrec] at hlt ⊢
        exact hih.notMem_of_lt (by omega)
    · have hrec : skipOccupiedAux m occ start (fuel + 1) acc = acc := by
        simp [skipOccupiedAux, hmem]
      refine ⟨by rw [hrec], ?_, fun j hj1 hj2 => ?_, fun _ => by rwa [hrec]⟩
      · rw [hrec]
        omega
      · rw [hrec] at hj2
        omega

private lemma skipOccupiedAux_eq_of_first_free (occ : Finset (Fin m))
    (start : Fin m) {d : ℕ} (hd : d < m) (hfree : cyclicSlot m start d ∉ occ)
    (hprev : ∀ j < d, cyclicSlot m start j ∈ occ) :
    skipOccupiedAux m occ start m 0 = d := by
  have hspec := skipOccupiedAux_spec m occ start m 0
  have hle := hspec.le_add_fuel
  by_contra hne
  by_cases hlt : skipOccupiedAux m occ start m 0 < d
  · exact hspec.notMem_of_lt (by omega) (hprev _ hlt)
  · exact hfree (hspec.mem_of_lt d (Nat.zero_le d) (by omega))

private lemma skipOccupiedAux_lt_of_card_lt (occ : Finset (Fin m))
    (start : Fin m) (hcard : occ.card < m) :
    FirstFreeSpec m occ start := by
  have hex : ∃ s : Fin m, s ∉ occ := by
    by_contra hall
    push Not at hall
    have huniv : occ = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨s, hs⟩ := hex
  obtain ⟨j₀, hj₀, rfl⟩ := cyclicSlot_surj m start s
  have hspec := skipOccupiedAux_spec m occ start m 0
  have hle := hspec.le_add_fuel
  have hlt : skipOccupiedAux m occ start m 0 < m := by
    by_contra hge
    have heq : skipOccupiedAux m occ start m 0 = m := by omega
    exact hs (hspec.mem_of_lt j₀ (Nat.zero_le j₀) (by omega))
  exact ⟨hlt, hspec.notMem_of_lt (by omega), fun j hj => hspec.mem_of_lt j (Nat.zero_le j) hj⟩

/-- If the first `t ≤ m` cyclic slots from `start` are occupied, then `skipOccupiedAux` advances
by at least `t`. -/
theorem le_skipOccupiedAux_of_forall_mem (occ : Finset (Fin m))
    (start : Fin m) {t : ℕ} (ht : t ≤ m) (hmem : ∀ j < t, cyclicSlot m start j ∈ occ) :
    t ≤ skipOccupiedAux m occ start m 0 := by
  have hspec := skipOccupiedAux_spec m occ start m 0
  by_contra hlt
  exact hspec.notMem_of_lt (by omega) (hmem _ (by omega))

/-- Coalescing-cluster step: when `sa` is the first free slot from `x` in `occ` and `ds` is the
first free offset from `sa` in `insert sa occ`, scanning from `x` in `insert sa occ` lands at
`cyclicSlot m sa ds`. -/
private lemma cyclicSlot_skipOccupied_insert_eq {occ : Finset (Fin m)} {sa x : Fin m} {dx : ℕ}
    (hxeq : cyclicSlot m x dx = sa)
    (hxprev : ∀ j < dx, cyclicSlot m x j ∈ occ)
    (hfree_sa : FirstFreeSpec m (insert sa occ) sa) :
    cyclicSlot m x (skipOccupiedAux m (insert sa occ) x m 0) =
      cyclicSlot m sa (skipOccupiedAux m (insert sa occ) sa m 0) := by
  set ds := skipOccupiedAux m (insert sa occ) sa m 0
  have hsum_lt : dx + ds < m := by
    by_contra hge
    have hr_lt : dx + ds - m < dx := by
      have := hfree_sa.lt_size
      omega
    have heq_r : cyclicSlot m sa ds = cyclicSlot m x (dx + ds - m) := by
      rw [← hxeq, ← cyclicSlot_add]
      have hadd : dx + ds = (dx + ds - m) + m := by omega
      conv_lhs => rw [hadd, cyclicSlot_add_right_mod]
    exact hfree_sa.notMem (heq_r.symm ▸ Finset.mem_insert_of_mem (hxprev _ hr_lt))
  have hskip : skipOccupiedAux m (insert sa occ) x m 0 = dx + ds := by
    refine skipOccupiedAux_eq_of_first_free m (insert sa occ) x hsum_lt ?_ ?_
    · rw [cyclicSlot_add, hxeq]
      exact hfree_sa.notMem
    · intro j hj
      by_cases hjx : j < dx
      · exact Finset.mem_insert_of_mem (hxprev j hjx)
      · have hj' : j = dx + (j - dx) := by omega
        rw [hj', cyclicSlot_add, hxeq]
        exact hfree_sa.mem_of_lt (j - dx) (by omega)
  rw [hskip, cyclicSlot_add, hxeq]

private lemma linearProbeInsertSlot_comm (occ : Finset (Fin m)) (a b : Fin m) :
    linearProbeInsertSlot m (linearProbeInsertSlot m occ a) b =
      linearProbeInsertSlot m (linearProbeInsertSlot m occ b) a := by
  by_cases hcard : occ.card + 2 ≤ m
  · -- At least two free slots remain: compare the first free slots `sa` and `sb` for `a` and `b`.
    have hcard1 : occ.card < m := by omega
    have hfa := skipOccupiedAux_lt_of_card_lt m occ a hcard1
    have hfb := skipOccupiedAux_lt_of_card_lt m occ b hcard1
    set da := skipOccupiedAux m occ a m 0
    set db := skipOccupiedAux m occ b m 0
    set sa := cyclicSlot m a da
    set sb := cyclicSlot m b db
    by_cases hs : sa = sb
    · -- Collision (`sa = sb`): both orders place the second key at the next free slot from `sa`.
      have hocc1_card : (insert sa occ).card < m := by
        rw [Finset.card_insert_of_notMem hfa.notMem]
        omega
      have hfs := skipOccupiedAux_lt_of_card_lt m (insert sa occ) sa hocc1_card
      have hba := cyclicSlot_skipOccupied_insert_eq m hs.symm hfb.mem_of_lt hfs
      have hab := cyclicSlot_skipOccupied_insert_eq m rfl hfa.mem_of_lt hfs
      unfold linearProbeInsertSlot
      change insert (cyclicSlot m b (skipOccupiedAux m (insert sa occ) b m 0)) (insert sa occ) =
        insert (cyclicSlot m a (skipOccupiedAux m (insert sb occ) a m 0)) (insert sb occ)
      rw [← hs, hba, hab]
    · -- Disjoint case (`sa ≠ sb`): inserting one leaves the other's first free slot untouched.
      have hb_skip : skipOccupiedAux m (insert sa occ) b m 0 = db := by
        refine skipOccupiedAux_eq_of_first_free m (insert sa occ) b hfb.lt_size ?_ ?_
        · intro hmem
          rcases Finset.mem_insert.mp hmem with hEq | hocc'
          · exact hs hEq.symm
          · exact hfb.notMem hocc'
        · intro j hj
          exact Finset.mem_insert_of_mem (hfb.mem_of_lt j hj)
      have ha_skip : skipOccupiedAux m (insert sb occ) a m 0 = da := by
        refine skipOccupiedAux_eq_of_first_free m (insert sb occ) a hfa.lt_size ?_ ?_
        · intro hmem
          rcases Finset.mem_insert.mp hmem with hEq | hocc'
          · exact hs hEq
          · exact hfa.notMem hocc'
        · intro j hj
          exact Finset.mem_insert_of_mem (hfa.mem_of_lt j hj)
      unfold linearProbeInsertSlot
      change insert (cyclicSlot m b (skipOccupiedAux m (insert sa occ) b m 0)) (insert sa occ) =
        insert (cyclicSlot m a (skipOccupiedAux m (insert sb occ) a m 0)) (insert sb occ)
      rw [hb_skip, ha_skip]
      exact Finset.insert_comm sb sa occ
  · -- At most one free slot remains: after one or two insertions, both sides reach `Finset.univ`.
    by_cases hlt : occ.card < m
    · have hstep : ∀ x : Fin m, linearProbeInsertSlot m occ x = Finset.univ := fun x => by
        have hfree := (skipOccupiedAux_lt_of_card_lt m occ x hlt).notMem
        refine Finset.eq_univ_of_card _ ?_
        rw [linearProbeInsertSlot, Finset.card_insert_of_notMem hfree, Fintype.card_fin]
        omega
      rw [hstep a, hstep b, linearProbeInsertSlot, linearProbeInsertSlot,
        Finset.insert_eq_of_mem (Finset.mem_univ _), Finset.insert_eq_of_mem (Finset.mem_univ _)]
    · have huniv : occ = Finset.univ := by finset_card
      simp [huniv, linearProbeInsertSlot]

/-- **Knuth Insertion-Order Invariance:** permuting `hs` preserves `linearProbeOccupiedList`. -/
theorem linearProbeOccupiedList_perm {hs₁ hs₂ : List (Fin m)}
    (hp : hs₁.Perm hs₂) :
    linearProbeOccupiedList m hs₁ = linearProbeOccupiedList m hs₂ := by
  have : RightCommutative (linearProbeInsertSlot m) := ⟨linearProbeInsertSlot_comm m⟩
  exact hp.foldl_eq ∅

private lemma subset_foldl_linearProbeInsertSlot
    (hs : List (Fin m)) (occ : Finset (Fin m)) :
    occ ⊆ hs.foldl (linearProbeInsertSlot m) occ := by
  induction hs generalizing occ with
  | nil => exact Finset.Subset.rfl
  | cons h rest ih =>
    simp only [List.foldl_cons]
    exact (Finset.subset_insert _ _).trans (ih _)

private lemma card_foldl_linearProbeInsertSlot
    (hs : List (Fin m)) (occ : Finset (Fin m)) :
    (hs.foldl (linearProbeInsertSlot m) occ).card = min m (occ.card + hs.length) := by
  induction hs generalizing occ with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
    have hle : occ.card ≤ m := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ occ
    omega
  | cons h rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    by_cases hlt : occ.card < m
    · have hfree := (skipOccupiedAux_lt_of_card_lt m occ h hlt).notMem
      rw [linearProbeInsertSlot, Finset.card_insert_of_notMem hfree]
      omega
    · have huniv : occ = Finset.univ := by finset_card
      rw [huniv, linearProbeInsertSlot, Finset.insert_eq_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega

/-- Inductive barrier invariant for overflow pigeonhole: while the barrier slot
`cyclicSlot m start (a + j)` stays unoccupied, every inserted hash landing in `[start, start + a)`
settles inside `[start, start + a + j)` and increases the intersection cardinality by `1`. -/
private lemma card_inter_window_ge_of_notMem (start : Fin m) {a j : ℕ}
    (l : List (Fin m)) (occ : Finset (Fin m))
    (hlen : occ.card + l.length ≤ m)
    (hslot : cyclicSlot m start (a + j) ∉ l.foldl (linearProbeInsertSlot m) occ) :
    (occ ∩ (Finset.range (a + j)).image (cyclicSlot m start)).card +
      (l.filter fun h => decide (h ∈ (Finset.range a).image (cyclicSlot m start))).length ≤
      (l.foldl (linearProbeInsertSlot m) occ ∩
        (Finset.range (a + j)).image (cyclicSlot m start)).card := by
  set I := (Finset.range a).image (cyclicSlot m start)
  set W := (Finset.range (a + j)).image (cyclicSlot m start)
  set slot := cyclicSlot m start (a + j)
  induction l generalizing occ with
  | nil => simp
  | cons h rest ih =>
    simp only [List.foldl_cons] at hslot ⊢
    simp only [List.length_cons] at hlen
    have hcard_lt : occ.card < m := by omega
    have hfh := skipOccupiedAux_lt_of_card_lt m occ h hcard_lt
    set dh := skipOccupiedAux m occ h m 0
    set sh := cyclicSlot m h dh
    have hocc'_card : (linearProbeInsertSlot m occ h).card = occ.card + 1 :=
      Finset.card_insert_of_notMem hfh.notMem
    have hih := ih (linearProbeInsertSlot m occ h) (by omega) hslot
    have hslot_not_occ' : slot ∉ linearProbeInsertSlot m occ h := fun hm =>
      hslot (subset_foldl_linearProbeInsertSlot m rest _ hm)
    by_cases hhI : h ∈ I
    · -- Hash lands in `I`: since `slot` stays free, the linear probe stops strictly inside `W`.
      rcases Finset.mem_image.mp hhI with ⟨t, ht, rfl⟩
      have ht_lt : t < a := Finset.mem_range.mp ht
      have hslot_not_occ : slot ∉ occ := fun hm =>
        hslot_not_occ' (Finset.mem_insert_of_mem hm)
      have hdh_le : dh ≤ a + j - t := by
        by_contra hgt
        have hmem_δ : cyclicSlot m (cyclicSlot m start t) (a + j - t) ∈ occ :=
          (skipOccupiedAux_lt_of_card_lt m occ (cyclicSlot m start t) hcard_lt).mem_of_lt
            (a + j - t) (by omega)
        rw [← cyclicSlot_add, Nat.add_sub_of_le (by omega)] at hmem_δ
        exact hslot_not_occ hmem_δ
      have hdh_ne : dh ≠ a + j - t := by
        intro heq
        have hsh_eq : sh = slot := by
          dsimp only [sh, slot]
          rw [heq, ← cyclicSlot_add, Nat.add_sub_of_le (by omega)]
        exact hslot_not_occ' (hsh_eq ▸ Finset.mem_insert_self sh occ)
      have hsh_W : sh ∈ W := Finset.mem_image.mpr
        ⟨t + dh, Finset.mem_range.mpr (by omega), cyclicSlot_add m start t dh⟩
      have hinc : (linearProbeInsertSlot m occ (cyclicSlot m start t) ∩ W).card =
          (occ ∩ W).card + 1 := by
        change (insert sh occ ∩ W).card = (occ ∩ W).card + 1
        rw [Finset.insert_inter_of_mem hsh_W,
          Finset.card_insert_of_notMem fun hm => hfh.notMem (Finset.mem_inter.mp hm).1]
      rw [List.filter_cons]
      simp only [hhI, decide_true, ↓reduceIte, List.length_cons]
      omega
    · -- Hash lands outside `I`: occupancy in `W` is monotone.
      have hmono : (occ ∩ W).card ≤ (linearProbeInsertSlot m occ h ∩ W).card :=
        Finset.card_le_card (Finset.inter_subset_inter_right (Finset.subset_insert _ _))
      rw [List.filter_cons]
      simp only [hhI, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

/-- **Cyclic-Interval Overflow Pigeonhole Lemma:** if at least `a + extra` hashes land in the
cyclic interval of length `a` at `start`, then every overflow slot `cyclicSlot m start (a + j)`
(`j < extra`) is occupied in `linearProbeOccupiedList m hs`. -/
theorem mem_linearProbeOccupiedList_of_overflow
    (hs : List (Fin m)) (start : Fin m) {a extra : ℕ}
    (hover : a + extra ≤
      (hs.filter fun h => decide (h ∈ (Finset.range a).image (cyclicSlot m start))).length)
    {j : ℕ} (hj : j < extra) :
    cyclicSlot m start (a + j) ∈ linearProbeOccupiedList m hs := by
  by_cases hlen : hs.length < m
  · by_contra hnot
    have hlen0 : (∅ : Finset (Fin m)).card + hs.length ≤ m := by
      rw [Finset.card_empty, Nat.zero_add]
      omega
    have hbound := card_inter_window_ge_of_notMem m start hs ∅ hlen0 hnot
    let W := (Finset.range (a + j)).image (cyclicSlot m start)
    have hWcard : W.card ≤ a + j := Finset.card_image_le.trans (by rw [Finset.card_range])
    have hleW : (linearProbeOccupiedList m hs ∩ W).card ≤ W.card :=
      Finset.card_le_card Finset.inter_subset_right
    simp only [Finset.empty_inter, Finset.card_empty, Nat.zero_add] at hbound
    change (hs.filter fun h => decide (h ∈ (Finset.range a).image (cyclicSlot m start))).length ≤
      (linearProbeOccupiedList m hs ∩ W).card at hbound
    omega
  · have huniv : linearProbeOccupiedList m hs = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [linearProbeOccupiedList, card_foldl_linearProbeInsertSlot, Finset.card_empty,
        Nat.zero_add, Fintype.card_fin]
      omega
    rw [huniv]
    exact Finset.mem_univ _

end Table

/-- Unsuccessful probe count (`1` plus skipped occupied slots) for query `q` after `keys`. -/
@[expose] def linearProbingProbes {K : Type*} (m : ℕ) [NeZero m]
    (h : K → Fin m) (keys : List K) (q : K) : ℕ :=
  skipOccupiedAux m (linearProbeOccupiedList m (keys.map h)) (h q) m 0 + 1

end Cslib.DataStructure.Dictionary.CuckooAndTabulation
