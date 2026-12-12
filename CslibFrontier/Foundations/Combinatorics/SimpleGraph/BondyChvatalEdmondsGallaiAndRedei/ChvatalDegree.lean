/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.BondyChvatal
public import Mathlib.Data.Multiset.Sort

import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Lemma

/-!
# Chvátal's Degree-Sequence Theorem and Extremal Non-Hamiltonian Graphs

Zero-`Real` formalization of Chvátal's (1972) exact degree-sequence criterion for Hamiltonicity
via the Bondy–Chvátal closure, paired with Chvátal's extremal non-Hamiltonian graphs
`(m K_1 ⊔ K_{n - 2m}) ⋆ K_m` witnessing exact sharpness.

## Main definitions

* `Cslib.Combinatorics.HamiltonianAndGallai.sortedDegrees`: computable nondecreasing sorted degree
  sequence of a finite simple graph.
* `Cslib.Combinatorics.HamiltonianAndGallai.chvatalExtremalGraph`: Chvátal's extremal
  non-Hamiltonian graph `(m K_1 ⊔ K_{n - 2m}) ⋆ K_m` on `Fin n`.

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.chvatal_degree_sequence_isHamiltonian`: Chvátal's
  exact degree-sequence theorem, showing `bondyChvatalClosure G = ⊤` and `G.IsHamiltonian`.
* `Cslib.Combinatorics.HamiltonianAndGallai.chvatalExtremalGraph_sharp`: exact sorted degree
  sequence and non-Hamiltonicity of `chvatalExtremalGraph n m` for `1 ≤ m` and `2 * m < n`.

## Implementation notes

The sorted degree sequence `sortedDegrees G` is defined computably via `Multiset.sort (· ≤ ·)`.
Its key interface lemma `sortedDegrees_le_iff` translates `sortedDegrees G i ≤ t` directly into a
threshold count `i.val < #{v | G.degree v ≤ t}`, which simultaneously yields graph monotonicity
(`sortedDegrees_mono_graph`), the extremal pair argument in Chvátal's theorem, and the exact degree
profile of `chvatalExtremalGraph`.

## References

* V. Chvátal, *On Hamilton's ideals*, J. Combin. Theory Ser. B **12** (1972), no. 2, 163–168.
* J. A. Bondy and V. Chvátal, *A method in graph theory*, Discrete Math. **15** (1976), no. 2,
  111–135.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

universe u

/-! ### Sorted degree sequence and Chvátal's theorem -/

section SortedDegrees

variable {V : Type u} [Fintype V]

/-- Computable nondecreasing sorted degree sequence of `G`. -/
@[expose] def sortedDegrees
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) : ℕ :=
  (((Finset.univ : Finset V).val.map fun v => G.degree v).sort (· ≤ ·)).get
    ⟨i.val, by
      rw [Multiset.length_sort, Multiset.card_map, Finset.card_val, Finset.card_univ]
      exact i.isLt⟩

private lemma list_pairwise_le_get_le_iff_lt_countP {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (t : ℕ) (i : Fin L.length) :
    L.get i ≤ t ↔ i.val < L.countP (fun x => decide (x ≤ t)) := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons a tl ih =>
    rw [List.pairwise_cons] at hsort
    rcases i with ⟨i, hi⟩
    cases i with
    | zero =>
      simp only [List.get_eq_getElem, List.getElem_cons_zero, List.countP_cons, decide_eq_true_eq]
      by_cases hat : a ≤ t
      · simp only [hat, ite_true]
        exact ⟨fun _ => Nat.succ_pos _, fun _ => trivial⟩
      · simp only [hat, ite_false, Nat.add_zero]
        have hzero : tl.countP (fun x => decide (x ≤ t)) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          simp only [decide_eq_true_eq]
          have := hsort.left x hx
          omega
        rw [hzero]
        exact ⟨fun h => False.elim h, fun h => False.elim (Nat.not_lt_zero 0 h)⟩
    | succ j =>
      simp only [List.get_eq_getElem, List.getElem_cons_succ, List.countP_cons, decide_eq_true_eq]
      have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
      have hrec := ih hsort.right ⟨j, hj⟩
      simp only [List.get_eq_getElem] at hrec
      by_cases hat : a ≤ t
      · simp only [hat, ite_true]
        rw [hrec]
        omega
      · simp only [hat, ite_false, Nat.add_zero]
        have hzero : tl.countP (fun x => decide (x ≤ t)) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          simp only [decide_eq_true_eq]
          have := hsort.left x hx
          omega
        rw [hzero]
        have hnot : ¬ (tl[j] ≤ t) := by
          have := hsort.left tl[j] (List.getElem_mem hj)
          omega
        exact ⟨fun h => False.elim (hnot h), fun h => False.elim (Nat.not_lt_zero _ h)⟩

private lemma sortedDegrees_le_iff
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) (t : ℕ) :
    sortedDegrees G i ≤ t ↔ i.val < (Finset.univ.filter fun v : V => G.degree v ≤ t).card := by
  let m : Multiset ℕ := (Finset.univ : Finset V).val.map fun v => G.degree v
  let L : List ℕ := m.sort (· ≤ ·)
  have hlen : L.length = Fintype.card V := by
    rw [Multiset.length_sort, Multiset.card_map, Finset.card_val, Finset.card_univ]
  have hsort : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort m (· ≤ ·)
  have hcount : L.countP (fun x => decide (x ≤ t)) =
      (Finset.univ.filter fun v : V => G.degree v ≤ t).card := by
    have h1 : L.countP (fun x => decide (x ≤ t)) =
        (L.filter (fun x => decide (x ≤ t))).length := List.countP_eq_length_filter
    rw [h1]
    have h2 : (L.filter (fun x => decide (x ≤ t))).length =
        (Multiset.filter (fun x => x ≤ t) (L : Multiset ℕ)).card := by
      rw [Multiset.filter_coe, Multiset.coe_card]
    rw [h2, Multiset.sort_eq]
    simp only [m, Multiset.filter_map, Multiset.card_map, Finset.filter_val, Finset.card_def]
    rfl
  have hiL : i.val < L.length := by
    rw [hlen]
    exact i.isLt
  have hkey := list_pairwise_le_get_le_iff_lt_countP hsort t ⟨i.val, hiL⟩
  rw [hcount] at hkey
  exact hkey

private lemma sortedDegrees_mono_graph
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hle : G ≤ H) (i : Fin (Fintype.card V)) :
    sortedDegrees G i ≤ sortedDegrees H i := by
  rw [sortedDegrees_le_iff]
  have hiH : i.val < (Finset.univ.filter fun v : V => H.degree v ≤ sortedDegrees H i).card :=
    (sortedDegrees_le_iff H i (sortedDegrees H i)).mp le_rfl
  refine lt_of_lt_of_le hiH (Finset.card_le_card fun v hv => ?_)
  rw [Finset.mem_filter] at hv ⊢
  exact ⟨Finset.mem_univ v, le_trans (G.degree_le_of_le hle) hv.right⟩

/-- **Chvátal's degree-sequence theorem** (Chvátal 1972; exact locators not verified offline):
under Chvátal's implication on the sorted degree sequence, `bondyChvatalClosure G = ⊤` and `G` is
Hamiltonian. -/
theorem chvatal_degree_sequence_isHamiltonian [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V)
    (hchv : ∀ m : ℕ, (hm1 : 1 ≤ m) → (hm2 : 2 * m < Fintype.card V) →
      sortedDegrees G ⟨m - 1, by omega⟩ ≤ m →
      Fintype.card V - m ≤ sortedDegrees G ⟨Fintype.card V - 1 - m, by omega⟩) :
    bondyChvatalClosure G = ⊤ ∧ G.IsHamiltonian := by
  set H := bondyChvatalClosure G with hHdef
  have hGH : G ≤ H := le_bondyChvatalClosure G
  have ⟨hfix, hiff⟩ := isHamiltonian_iff_bondyChvatalClosure G hcard
  -- Transfer Chvátal's condition from `G` to its Bondy–Chvátal closure `H`.
  have hchvH : ∀ m : ℕ, (hm1 : 1 ≤ m) → (hm2 : 2 * m < Fintype.card V) →
      sortedDegrees H ⟨m - 1, by omega⟩ ≤ m →
      Fintype.card V - m ≤ sortedDegrees H ⟨Fintype.card V - 1 - m, by omega⟩ := by
    intro m hm1 hm2 hle
    have hleG : sortedDegrees G ⟨m - 1, by omega⟩ ≤ m :=
      le_trans (sortedDegrees_mono_graph hGH _) hle
    exact le_trans (hchv m hm1 hm2 hleG) (sortedDegrees_mono_graph hGH _)
  have htop : H = ⊤ := by
    by_contra hne
    set n := Fintype.card V with hn
    -- Pick a non-adjacent pair `(u, v)` in `H` maximizing `deg u + deg v` with `deg u ≤ deg v`.
    let nonAdj : Finset (V × V) :=
      (Finset.univ ×ˢ Finset.univ).filter fun p => p.fst ≠ p.snd ∧ ¬ H.Adj p.fst p.snd
    have hnonempty : nonAdj.Nonempty := by
      have hexPair : ∃ u v : V, u ≠ v ∧ ¬ H.Adj u v := by
        by_contra hall
        push Not at hall
        apply hne
        ext u v
        simp only [SimpleGraph.top_adj]
        exact ⟨fun h => H.ne_of_adj h, hall u v⟩
      obtain ⟨u, v, huv, hnot⟩ := hexPair
      exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_univ _⟩, huv, hnot⟩⟩
    obtain ⟨⟨u0, v0⟩, hp, hmax⟩ :=
      Finset.exists_max_image nonAdj (fun p => H.degree p.fst + H.degree p.snd) hnonempty
    rw [Finset.mem_filter] at hp
    have hmax_pair : ∀ x y : V, x ≠ y → ¬ H.Adj x y →
        H.degree x + H.degree y ≤ H.degree u0 + H.degree v0 := by
      intro x y hxy hnot
      exact hmax (x, y) (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hxy, hnot⟩)
    have hpair : ∃ u v : V, u ≠ v ∧ ¬ H.Adj u v ∧ H.degree u ≤ H.degree v ∧
        ∀ x y : V, x ≠ y → ¬ H.Adj x y → H.degree x + H.degree y ≤ H.degree u + H.degree v := by
      by_cases hle : H.degree u0 ≤ H.degree v0
      · exact ⟨u0, v0, hp.right.left, hp.right.right, hle, hmax_pair⟩
      · refine ⟨v0, u0, hp.right.left.symm, fun h => hp.right.right h.symm, by omega,
          fun x y hxy hnot => ?_⟩
        have := hmax_pair x y hxy hnot
        omega
    obtain ⟨u, v, huv, hnotuv, hduv, hmax'⟩ := hpair
    have hsumlt : H.degree u + H.degree v < n := hfix u v huv hnotuv
    set m := H.degree u with hmdef
    have h2m : 2 * m < n := by omega
    by_cases hm0 : m = 0
    · -- Case `m = 0`: Chvátal's condition at `1` forces ≥ 2 universal vertices.
      have hle1 : sortedDegrees H ⟨0, by omega⟩ ≤ 1 := by
        rw [sortedDegrees_le_iff]
        have hu : u ∈ Finset.univ.filter (fun w : V => H.degree w ≤ 1) := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ u, by omega⟩
        exact Finset.card_pos.mpr ⟨u, hu⟩
      have hge : n - 1 ≤ sortedDegrees H ⟨n - 1 - 1, by omega⟩ := hchvH 1 le_rfl (by omega) hle1
      have hlt_card : (Finset.univ.filter fun w : V => H.degree w ≤ n - 2).card ≤ n - 2 := by
        by_contra hgt
        push Not at hgt
        have hsd := (sortedDegrees_le_iff H ⟨n - 1 - 1, by omega⟩ (n - 2)).mpr (by
          dsimp only
          omega)
        omega
      have hcomp : (Finset.univ.filter fun w : V => n - 1 ≤ H.degree w).card ≥ 2 := by
        have hpart : (Finset.univ.filter fun w : V => H.degree w ≤ n - 2).card +
            (Finset.univ.filter fun w : V => ¬ (H.degree w ≤ n - 2)).card = n := by
          rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
        have hEq : (Finset.univ.filter fun w : V => ¬ (H.degree w ≤ n - 2)) =
            (Finset.univ.filter fun w : V => n - 1 ≤ H.degree w) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [hEq] at hpart
        omega
      have hexw : ∃ w : V, w ≠ u ∧ n - 1 ≤ H.degree w := by
        have h1 : ((Finset.univ.filter fun w : V => n - 1 ≤ H.degree w).erase u).Nonempty := by
          rw [← Finset.card_pos]
          have h2 := Finset.pred_card_le_card_erase
            (s := Finset.univ.filter fun w : V => n - 1 ≤ H.degree w) (a := u)
          omega
        obtain ⟨w, hw⟩ := h1
        rw [Finset.mem_erase, Finset.mem_filter] at hw
        exact ⟨w, hw.left, hw.right.right⟩
      obtain ⟨w, hwu, hdw⟩ := hexw
      have hnb : H.neighborFinset w = Finset.univ.erase w := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          rw [SimpleGraph.mem_neighborFinset] at hx
          exact Finset.mem_erase.mpr ⟨(H.ne_of_adj hx).symm, Finset.mem_univ x⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ,
            SimpleGraph.card_neighborFinset_eq_degree]
          exact hdw
      have huw : u ∈ H.neighborFinset w := by
        rw [hnb]
        exact Finset.mem_erase.mpr ⟨hwu.symm, Finset.mem_univ u⟩
      have hadj : H.Adj u w := ((H.mem_neighborFinset w u).mp huw).symm
      have hpos : 0 < H.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (H.mem_neighborFinset u w).mpr hadj⟩
      omega
    · -- Case `m ≥ 1`: count non-neighbors of `v` and `u` to contradict Chvátal's condition.
      have hm1 : 1 ≤ m := by omega
      have hsub1 : (Finset.univ.erase v \ H.neighborFinset v) ⊆
          Finset.univ.filter (fun w : V => H.degree w ≤ m) := by
        intro w hw
        rw [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ w, ?_⟩
        have hle := hmax' w v hw.left.left (fun h => hw.right h.symm)
        omega
      have hcard1 : m ≤ (Finset.univ.filter fun w : V => H.degree w ≤ m).card := by
        have hnbsub : H.neighborFinset v ⊆ Finset.univ.erase v := by
          intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          exact Finset.mem_erase.mpr ⟨(H.ne_of_adj hw).symm, Finset.mem_univ w⟩
        have hdeg_v : (H.neighborFinset v).card = H.degree v :=
          H.card_neighborFinset_eq_degree (v := v)
        have hv_univ : v ∈ (Finset.univ : Finset V) := Finset.mem_univ v
        finset_card [H.neighborFinset v, Finset.univ.filter fun w : V => H.degree w ≤ m, {v}]
      have hsd1 : sortedDegrees H ⟨m - 1, by omega⟩ ≤ m := by
        rw [sortedDegrees_le_iff]
        dsimp only
        omega
      have hsd2 : n - m ≤ sortedDegrees H ⟨n - 1 - m, by omega⟩ := hchvH m hm1 h2m hsd1
      have hsub2 : (Finset.univ \ H.neighborFinset u) ⊆
          Finset.univ.filter (fun w : V => H.degree w ≤ n - 1 - m) := by
        intro w hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ w, ?_⟩
        by_cases hwu : w = u
        · rw [hwu]
          omega
        · have hle := hmax' u w (Ne.symm hwu) hw.right
          omega
      have hcard2 : n - m ≤ (Finset.univ.filter fun w : V => H.degree w ≤ n - 1 - m).card := by
        have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (H.neighborFinset u))
        rw [Finset.card_univ, SimpleGraph.card_neighborFinset_eq_degree] at hsdiff
        have hle := Finset.card_le_card hsub2
        omega
      have hsd_le : sortedDegrees H ⟨n - 1 - m, by omega⟩ ≤ n - 1 - m := by
        rw [sortedDegrees_le_iff]
        dsimp only
        omega
      omega
  refine ⟨htop, ?_⟩
  rw [hiff, ← hHdef, htop]
  exact SimpleGraph.isHamiltonian_top hcard

end SortedDegrees

/-! ### Chvátal's extremal non-Hamiltonian graphs -/

section ChvatalExtremal

/-- Chvátal's extremal non-Hamiltonian graph `(m K_1 ⊔ K_{n - 2m}) ⋆ K_m` on `Fin n`. -/
@[expose] def chvatalExtremalGraph (n m : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧ ((m ≤ u.val ∧ m ≤ v.val) ∨ (u.val < m ∧ n - m ≤ v.val) ∨ (v.val < m ∧ n - m ≤ u.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with ⟨h1, h2⟩ | h | h
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩⟩
  loopless := ⟨fun _ h => h.left rfl⟩

instance instDecidableRelChvatalExtremalGraphAdj (n m : ℕ) :
    DecidableRel (chvatalExtremalGraph n m).Adj :=
  fun _ _ => by
    unfold chvatalExtremalGraph
    dsimp only
    infer_instance

private lemma chvatalExtremalGraph_degree {n m : ℕ} (hm2 : 2 * m < n) (v : Fin n) :
    (chvatalExtremalGraph n m).degree v =
      if v.val < m then m else if v.val < n - m then n - m - 1 else n - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hvlt := v.isLt
  by_cases h1 : v.val < m
  · simp only [h1, ite_true]
    have hnb : (chvatalExtremalGraph n m).neighborFinset v =
        Finset.univ.filter fun w : Fin n => n - m ≤ w.val := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, chvatalExtremalGraph]
      constructor
      · rintro ⟨_, ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩ <;> omega
      · intro hw
        refine ⟨?_, Or.inr (Or.inl ⟨h1, hw⟩)⟩
        intro h
        rw [h] at h1
        omega
    rw [hnb, Cslib.ForMathlib.Fin.card_filter_le_val]
    omega
  · by_cases h2 : v.val < n - m
    · simp only [h1, h2, ite_false, ite_true]
      have hnb : (chvatalExtremalGraph n m).neighborFinset v =
          (Finset.univ.filter fun w : Fin n => m ≤ w.val).erase v := by
        ext w
        rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          chvatalExtremalGraph]
        constructor
        · rintro ⟨hne, ⟨_, hw⟩ | ⟨h, _⟩ | ⟨_, h⟩⟩
          · exact ⟨hne.symm, hw⟩
          · omega
          · omega
        · rintro ⟨hne, hw⟩
          exact ⟨hne.symm, Or.inl ⟨by omega, hw⟩⟩
      rw [hnb, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩),
        Cslib.ForMathlib.Fin.card_filter_le_val]
    · simp only [h1, h2, ite_false]
      have hnb : (chvatalExtremalGraph n m).neighborFinset v = Finset.univ.erase v := by
        ext w
        rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, chvatalExtremalGraph]
        constructor
        · rintro ⟨hne, _⟩
          exact hne.symm
        · intro hne
          refine ⟨hne.symm, ?_⟩
          by_cases hw : w.val < m
          · exact Or.inr (Or.inr ⟨hw, by omega⟩)
          · exact Or.inl ⟨by omega, by omega⟩
      rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

/-- **Sharpness of Chvátal's theorem** (Chvátal 1972; exact locators not verified offline):
for `1 ≤ m` and `2 * m < n`, `chvatalExtremalGraph n m` has sorted degrees
`(m^m, (n - m - 1)^{n - 2m}, (n - 1)^m)` and is not Hamiltonian. -/
theorem chvatalExtremalGraph_sharp {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : 2 * m < n) :
    (∀ i : Fin n, sortedDegrees (chvatalExtremalGraph n m) (i.cast (Fintype.card_fin n).symm) =
      if i.val < m then m else if i.val < n - m then n - m - 1 else n - 1) ∧
    ¬ (chvatalExtremalGraph n m).IsHamiltonian := by
  constructor
  · -- Part 1: verify the sorted degree sequence via threshold counts.
    intro i
    set d : Fin n → ℕ := fun v =>
      if v.val < m then m else if v.val < n - m then n - m - 1 else n - 1 with hd_def
    have hdeg : ∀ v : Fin n, (chvatalExtremalGraph n m).degree v = d v :=
      chvatalExtremalGraph_degree hm2
    have hcard_lt : ∀ t : ℕ, (Finset.univ.filter fun v : Fin n => d v ≤ t).card =
        (if t < m then 0 else if t < n - m - 1 then m else if t < n - 1 then n - m else n) := by
      intro t
      split_ifs with htm htnm htn1
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _
        dsimp only [d]
        split_ifs <;> omega
      · have hEq : (Finset.univ.filter fun v : Fin n => d v ≤ t) =
            Finset.univ.filter fun v : Fin n => v.val < m := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, d]
          split_ifs <;> omega
        rw [hEq, Fin.card_filter_val_lt_of_le (by omega)]
      · have hEq : (Finset.univ.filter fun v : Fin n => d v ≤ t) =
            Finset.univ.filter fun v : Fin n => v.val < n - m := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, d]
          split_ifs <;> omega
        rw [hEq, Fin.card_filter_val_lt_of_le (by omega)]
      · have hEq : (Finset.univ.filter fun v : Fin n => d v ≤ t) = Finset.univ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, d]
          split_ifs <;> omega
        rw [hEq, Finset.card_univ, Fintype.card_fin]
    have hle_iff : ∀ t : ℕ,
        sortedDegrees (chvatalExtremalGraph n m) (i.cast (Fintype.card_fin n).symm) ≤ t ↔
          i.val < (if t < m then 0 else if t < n - m - 1 then m
            else if t < n - 1 then n - m else n) := by
      intro t
      rw [sortedDegrees_le_iff]
      simp only [Fin.val_cast, hdeg, hcard_lt]
    have hle_self :
        sortedDegrees (chvatalExtremalGraph n m) (i.cast (Fintype.card_fin n).symm) ≤ d i := by
      rw [hle_iff]
      have hi := i.isLt
      dsimp only [d]
      split_ifs <;> omega
    have hge_self :
        d i ≤ sortedDegrees (chvatalExtremalGraph n m) (i.cast (Fintype.card_fin n).symm) := by
      by_contra hlt
      push Not at hlt
      have hpos : 0 < d i := by
        dsimp only [d]
        split_ifs <;> omega
      have hle' :
          sortedDegrees (chvatalExtremalGraph n m) (i.cast (Fintype.card_fin n).symm) ≤
            d i - 1 := by
        omega
      rw [hle_iff] at hle'
      have hi := i.isLt
      dsimp only [d] at hle' ⊢
      split_ifs at hle' <;> omega
    exact le_antisymm hle_self hge_self
  · -- Part 2: show non-Hamiltonicity by counting cycle successors landing in the `m`-clique `J`.
    intro hHam
    have hcard : 3 ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      omega
    rw [isHamiltonian_iff_exists_cycEquiv (chvatalExtremalGraph n m) hcard] at hHam
    obtain ⟨f0, hf0⟩ := hHam
    let eFin : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
    let f : Fin n ≃ Fin n := eFin.trans f0
    have hf : ∀ i : Fin n,
        (chvatalExtremalGraph n m).Adj (f i)
          (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      have h := hf0 (eFin i)
      have heq : eFin ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ =
          ⟨((eFin i).val + 1) % Fintype.card (Fin n), Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        simp only [eFin, finCongr, Equiv.coe_fn_mk, Fin.val_cast, Fintype.card_fin]
      change (chvatalExtremalGraph n m).Adj (f0 (eFin i))
        (f0 (eFin ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
      rw [heq]
      exact h
    let next : Fin n → Fin n := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hnext_inj : Function.Injective next := fun a b hab =>
      Fin.ext ((Nat.ModEq.add_right_cancel' 1 (congrArg Fin.val hab)).eq_of_lt_of_lt a.isLt b.isLt)
    let I : Finset (Fin n) := Finset.univ.filter fun i => (f i).val < m
    let J : Finset (Fin n) := Finset.univ.filter fun i => n - m ≤ (f i).val
    let K : Finset (Fin n) := Finset.univ.filter fun i => m ≤ (f i).val ∧ (f i).val < n - m
    have hIcard : I.card = m := by
      refine (Finset.card_bij (fun (i : Fin n) (hi : i ∈ I) =>
          (⟨(f i).val, (Finset.mem_filter.mp hi).right⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (Fintype.card_fin m)
      · intro a _ b _ hab
        have hv := congrArg Fin.val hab
        dsimp only at hv
        exact f.injective (Fin.ext hv)
      · intro j _
        refine ⟨f.symm ⟨j.val, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [f.apply_symm_apply]
          exact j.isLt
        · apply Fin.ext
          dsimp only
          rw [f.apply_symm_apply]
    have hJcard : J.card = m := by
      refine (Finset.card_bij (fun (i : Fin n) _ => (⟨(f i).val - (n - m), by omega⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (Fintype.card_fin m)
      · intro a ha b hb hab
        rw [Finset.mem_filter] at ha hb
        have hv := congrArg Fin.val hab
        dsimp only at hv
        exact f.injective (Fin.ext (by omega))
      · intro j _
        refine ⟨f.symm ⟨j.val + (n - m), by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [f.apply_symm_apply]
          dsimp only
          omega
        · apply Fin.ext
          dsimp only
          rw [f.apply_symm_apply]
          dsimp only
          omega
    have hKnonempty : K.Nonempty := by
      refine ⟨f.symm ⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [f.apply_symm_apply]
      dsimp only
      omega
    have hJnonempty : J.Nonempty := Finset.card_pos.mp (by omega)
    have hI_to_J : ∀ i ∈ I, next i ∈ J := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases (hf i).right with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hexK : ∃ i0 ∈ K, next i0 ∉ K := by
      by_contra hall
      push Not at hall
      obtain ⟨k0, hk0⟩ := hKnonempty
      have hstep : ∀ t : ℕ, ⟨(k0.val + t) % n, Nat.mod_lt _ (by omega)⟩ ∈ K := by
        intro t
        induction t with
        | zero =>
          have h0 : (⟨(k0.val + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = k0 := by
            apply Fin.ext
            dsimp only
            simp only [Nat.add_zero, Nat.mod_eq_of_lt k0.isLt]
          rw [h0]
          exact hk0
        | succ t ih =>
          have hn' := hall _ ih
          convert hn' using 1
          apply Fin.ext
          dsimp only [next]
          symm
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      obtain ⟨j0, hj0⟩ := hJnonempty
      have hj0K : j0 ∈ K := by
        have h1 := hstep (n - k0.val + j0.val)
        convert h1 using 1
        apply Fin.ext
        dsimp only
        have hklt := k0.isLt
        have hjlt := j0.isLt
        have hsum : k0.val + (n - k0.val + j0.val) = n + j0.val := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hjlt]
      rw [Finset.mem_filter] at hj0 hj0K
      omega
    obtain ⟨i0, hi0K, hnexti0⟩ := hexK
    have hi0_to_J : next i0 ∈ J := by
      rw [Finset.mem_filter] at hi0K hnexti0 ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hadj := hf i0
      rcases hadj.right with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · by_contra hlt
        exact hnexti0 ⟨Finset.mem_univ _, h, by omega⟩
      · omega
      · omega
    have hi0_not_I : i0 ∉ I := by
      rw [Finset.mem_filter] at hi0K ⊢
      omega
    have hsub : (insert i0 I).image next ⊆ J := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hi0_to_J
      · exact hI_to_J x hx
    finset_card [(insert i0 I).image next, I, J, {i0}]

end ChvatalExtremal

end Cslib.Combinatorics.HamiltonianAndGallai
