/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.Basic

/-!
# Inscribed Probability Lorenz Polygon Approximation

Shared nonzero-generator slope-sorting utility (`exists_slopeSorted_nonzero_gens`) and Lemma 3 of
Steinberger and Zhang ([SteinbergerZhang2026], Section 5, p. 4): every probability Lorenz polygon
admits an inscribed probability Lorenz polygon with at most `⌈2 / δ⌉₊ + 1` generators within
planar Euclidean distance `δ`.

## Main results

* `Cslib.Analysis.Convex.LorenzHull.exists_slopeSorted_nonzero_gens`: slope-sorted permutation of
  nonzero generators preserving sums, filters, and support functions.
* `Cslib.Analysis.Convex.LorenzHull.exists_inscribed_lorenzPolygon`: Lemma 3 (Section 5, p. 4).

## References

* [J. Steinberger and Z. Zhang, *Products of Distinguisher Hulls*][SteinbergerZhang2026],
  arXiv:2611.26169v2 [cs.CC], 22 November 2026, Section 5, Lemma 3, p. 4.
-/

public section

open scoped BigOperators
open Cslib.Probability

namespace Cslib.Analysis.Convex.LorenzHull

private theorem fst_eq_zero_of_slopeLe {v w : ℝ × ℝ}
    (hv : 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0)) (hw1 : 0 ≤ w.1) (hv1 : v.1 = 0)
    (hvw : slopeLe v w) : w.1 = 0 := by
  have hv2 : 0 < v.2 := by
    rcases hv.2.1.eq_or_lt with h0 | hpos
    · exact absurd (Prod.ext hv1 h0.symm) hv.2.2
    · exact hpos
  have : v.2 * w.1 ≤ 0 := by simpa only [slopeLe, hv1, mul_zero] using hvw
  exact le_antisymm (nonpos_of_mul_nonpos_right this hv2) hw1

private theorem slopeLe_trans {a b c : ℝ × ℝ}
    (ha : 0 ≤ a.1 ∧ 0 ≤ a.2) (hb : 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b ≠ (0, 0)) (hc : 0 ≤ c.1 ∧ 0 ≤ c.2)
    (hab : slopeLe a b) (hbc : slopeLe b c) : slopeLe a c := by
  by_cases hb1 : b.1 = 0
  · have hc1 : c.1 = 0 := fst_eq_zero_of_slopeLe hb hc.1 hb1 hbc
    simp only [slopeLe, hc1, mul_zero]
    exact mul_nonneg hc.2 ha.1
  · have hb1pos : 0 < b.1 := lt_of_le_of_ne hb.1 (Ne.symm hb1)
    have hmul : a.2 * c.1 * b.1 ≤ c.2 * a.1 * b.1 := by
      calc a.2 * c.1 * b.1 = (a.2 * b.1) * c.1 := by ring
        _ ≤ (b.2 * a.1) * c.1 := mul_le_mul_of_nonneg_right hab hc.1
        _ = (b.2 * c.1) * a.1 := by ring
        _ ≤ (c.2 * b.1) * a.1 := mul_le_mul_of_nonneg_right hbc ha.1
        _ = c.2 * a.1 * b.1 := by ring
    exact le_of_mul_le_mul_right hmul hb1pos

private noncomputable def slopeInsert (v : ℝ × ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [v]
  | w :: ws =>
    open scoped Classical in
    if slopeLe v w then v :: w :: ws else w :: slopeInsert v ws

private noncomputable def slopeSort : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | v :: vs => slopeInsert v (slopeSort vs)

private theorem slopeInsert_perm (v : ℝ × ℝ) (l : List (ℝ × ℝ)) :
    (slopeInsert v l).Perm (v :: l) := by
  classical
  induction l with
  | nil => exact List.Perm.refl _
  | cons w ws ih =>
    unfold slopeInsert
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons w).trans (List.Perm.swap v w ws)

private theorem slopeSort_perm (l : List (ℝ × ℝ)) : (slopeSort l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons v vs ih => exact (slopeInsert_perm v _).trans (ih.cons v)

private theorem slopeInsert_pairwise {v : ℝ × ℝ} {l : List (ℝ × ℝ)}
    (hv : 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0))
    (hl : ∀ w ∈ l, 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ (0, 0))
    (hp : l.Pairwise slopeLe) :
    (slopeInsert v l).Pairwise slopeLe := by
  classical
  induction l with
  | nil => simp only [slopeInsert, List.pairwise_singleton]
  | cons w ws ih =>
    unfold slopeInsert
    rcases List.pairwise_cons.mp hp with ⟨hw_ws, hp_ws⟩
    have hw := hl w (List.mem_cons_self ..)
    have hws : ∀ z ∈ ws, 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z ≠ (0, 0) :=
      fun z hz => hl z (List.mem_cons_of_mem w hz)
    split_ifs with hvw
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, List.pairwise_cons.mpr ⟨hw_ws, hp_ws⟩⟩
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hvw
      · exact slopeLe_trans ⟨hv.1, hv.2.1⟩ hw ⟨(hws z hzs).1, (hws z hzs).2.1⟩ hvw (hw_ws z hzs)
    · have hwv : slopeLe w v := le_of_not_ge hvw
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hws hp_ws⟩
      have hz' := (slopeInsert_perm v ws).subset hz
      rcases List.mem_cons.mp hz' with rfl | hzs
      · exact hwv
      · exact hw_ws z hzs

private theorem slopeSort_pairwise {l : List (ℝ × ℝ)}
    (hl : ∀ w ∈ l, 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ (0, 0)) :
    (slopeSort l).Pairwise slopeLe := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons v vs ih =>
    have hv := hl v (List.mem_cons_self ..)
    have hvs : ∀ w ∈ vs, 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ (0, 0) :=
      fun w hw => hl w (List.mem_cons_of_mem v hw)
    exact slopeInsert_pairwise hv (fun w hw => hvs w ((slopeSort_perm vs).subset hw)) (ih hvs)

private theorem filter_nonzero_sum (l : List (ℝ × ℝ)) [DecidablePred fun v : ℝ × ℝ => v ≠ (0, 0)] :
    (l.filter fun v => decide (v ≠ (0, 0))).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.filter_cons, List.sum_cons]
    split_ifs with h
    · rw [List.sum_cons, ih]
    · have ha : a = (0, 0) := by
        by_contra hne
        exact h (decide_eq_true hne)
      rw [ih, ha]
      exact (zero_add t.sum).symm

/-- Every probability Lorenz polygon admits a slope-sorted list `s` of nonzero generators that
has length at most `L.gens.length`, contains every nonzero generator of `L`, sums to `(1, 1)`,
preserves the support function, and preserves every Boolean-filtered generator sum. -/
theorem exists_slopeSorted_nonzero_gens (L : LorenzPolygon) :
    ∃ s : List (ℝ × ℝ),
      s.length ≤ L.gens.length ∧
      (∀ v ∈ s, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0)) ∧
      (∀ v ∈ L.gens, v ≠ (0, 0) → v ∈ s) ∧
      s.sum = (1, 1) ∧
      s.Pairwise slopeLe ∧
      (∀ u : ℝ × ℝ, (s.map fun v => max 0 (dot2 u v)).sum = L.supportFn u) ∧
      (∀ q : ℝ × ℝ → Bool, (s.filter q).sum = (L.gens.filter q).sum) := by
  classical
  let nz : List (ℝ × ℝ) := L.gens.filter fun v => decide (v ≠ (0, 0))
  have hnz_prop : ∀ v ∈ nz, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0) := by
    intro v hv
    rcases List.mem_filter.mp hv with ⟨hmem, hne⟩
    exact ⟨(L.nonneg v hmem).1, (L.nonneg v hmem).2, of_decide_eq_true hne⟩
  have hnz_sum : nz.sum = (1, 1) := (filter_nonzero_sum L.gens).trans L.sum_eq
  have hnz_supp : ∀ u : ℝ × ℝ, (nz.map fun v => max 0 (dot2 u v)).sum = L.supportFn u := by
    intro u
    have hfilt : ∀ l : List (ℝ × ℝ),
        ((l.filter fun v => decide (v ≠ (0, 0))).map fun v => max 0 (dot2 u v)).sum =
          (l.map fun v => max 0 (dot2 u v)).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
        rw [List.filter_cons, List.map_cons, List.sum_cons]
        split_ifs with h
        · rw [List.map_cons, List.sum_cons, ih]
        · have ha : a = (0, 0) := by
            by_contra hne
            exact h (decide_eq_true hne)
          rw [ih, ha]
          simp only [dot2_def, mul_zero, add_zero, max_self, zero_add]
    rw [hfilt, list_map_sum_eq_fin_sum]
    rfl
  let s : List (ℝ × ℝ) := slopeSort nz
  have hs_perm : s.Perm nz := slopeSort_perm nz
  refine ⟨s, hs_perm.length_eq.le.trans (List.length_filter_le _ _),
    fun v hv => hnz_prop v (hs_perm.subset hv),
    fun v hv hne => hs_perm.symm.subset (List.mem_filter.mpr ⟨hv, decide_eq_true hne⟩),
    (list_perm_sum_eq hs_perm).trans hnz_sum,
    slopeSort_pairwise hnz_prop,
    fun u => (list_perm_sum_eq (hs_perm.map _)).trans (hnz_supp u),
    fun q => ?_⟩
  rw [list_perm_sum_eq (hs_perm.filter q)]
  have hcomm : (nz.filter q) = (L.gens.filter q).filter fun v => decide (v ≠ (0, 0)) := by
    dsimp only [nz]
    rw [List.filter_filter, List.filter_filter]
    congr 1
    ext v
    exact Bool.and_comm _ _
  rw [hcomm, filter_nonzero_sum]

private noncomputable def packBlocksGo (τ : ℝ) (cur : List (ℝ × ℝ)) :
    List (ℝ × ℝ) → List (List (ℝ × ℝ))
  | [] => [cur]
  | v :: vs =>
    open scoped Classical in
    if (cur.sum.1 + cur.sum.2) + (v.1 + v.2) ≤ τ then
      packBlocksGo τ (cur ++ [v]) vs
    else
      cur :: packBlocksGo τ [v] vs

private noncomputable def packBlocks (τ : ℝ) : List (ℝ × ℝ) → List (List (ℝ × ℝ))
  | [] => []
  | v :: vs => packBlocksGo τ [v] vs

private theorem packBlocksGo_flatten (τ : ℝ) (cur : List (ℝ × ℝ)) (vs : List (ℝ × ℝ)) :
    (packBlocksGo τ cur vs).flatten = cur ++ vs := by
  classical
  induction vs generalizing cur with
  | nil => simp only [packBlocksGo, List.flatten_singleton, List.append_nil]
  | cons v vs ih =>
    unfold packBlocksGo
    split_ifs
    · rw [ih, List.append_assoc, List.singleton_append]
    · simp only [List.flatten_cons, ih, List.singleton_append]

private theorem packBlocksGo_spec (τ : ℝ) (cur : List (ℝ × ℝ)) (vs : List (ℝ × ℝ))
    (hcur : cur.length = 1 ∨ cur.sum.1 + cur.sum.2 ≤ τ)
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ 0 ≤ v.2) :
    (∀ B ∈ packBlocksGo τ cur vs, B.length = 1 ∨ B.sum.1 + B.sum.2 ≤ τ) ∧
    (∀ (i : ℕ) (h : i + 1 < (packBlocksGo τ cur vs).length),
      τ < ((packBlocksGo τ cur vs)[i].sum.1 + (packBlocksGo τ cur vs)[i].sum.2) +
          ((packBlocksGo τ cur vs)[i + 1].sum.1 +
           (packBlocksGo τ cur vs)[i + 1].sum.2)) := by
  classical
  have hhead_ge : ∀ (c : List (ℝ × ℝ)) (rs : List (ℝ × ℝ)),
      (∀ v ∈ rs, 0 ≤ v.1 ∧ 0 ≤ v.2) →
      ∃ hne : 0 < (packBlocksGo τ c rs).length,
        c.sum.1 + c.sum.2 ≤
          ((packBlocksGo τ c rs)[0]'hne).sum.1 + ((packBlocksGo τ c rs)[0]'hne).sum.2 := by
    intro c rs hrs
    induction rs generalizing c with
    | nil => exact ⟨Nat.zero_lt_one, le_rfl⟩
    | cons v rs ih =>
      unfold packBlocksGo
      split_ifs
      · obtain ⟨hne, hle⟩ := ih (c ++ [v]) (fun w hw => hrs w (List.mem_cons_of_mem v hw))
        refine ⟨hne, ?_⟩
        have hsum : (c ++ [v]).sum = c.sum + v := by
          simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
        have hv := hrs v (List.mem_cons_self ..)
        rw [hsum] at hle
        simp only [Prod.fst_add, Prod.snd_add] at hle
        linarith
      · exact ⟨Nat.zero_lt_succ _, le_rfl⟩
  induction vs generalizing cur with
  | nil =>
    refine ⟨fun B hB => ?_, fun i h => by
      simp only [packBlocksGo, List.length_singleton] at h; omega⟩
    simp only [packBlocksGo, List.mem_singleton] at hB
    exact hB ▸ hcur
  | cons v vs ih =>
    have hv := hvs v (List.mem_cons_self ..)
    have hvs' : ∀ w ∈ vs, 0 ≤ w.1 ∧ 0 ≤ w.2 := fun w hw => hvs w (List.mem_cons_of_mem v hw)
    unfold packBlocksGo
    split_ifs with hle
    · refine ih (cur ++ [v]) (Or.inr ?_) hvs'
      have hsum : (cur ++ [v]).sum = cur.sum + v := by
        simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      rw [hsum]
      simp only [Prod.fst_add, Prod.snd_add]
      linarith
    · have hrec := ih [v] (Or.inl rfl) hvs'
      refine ⟨fun B hB => ?_, fun i hi => ?_⟩
      · rcases List.mem_cons.mp hB with rfl | hB'
        · exact hcur
        · exact hrec.1 B hB'
      · cases i with
        | zero =>
          obtain ⟨hne, h0⟩ := hhead_ge [v] vs hvs'
          have hsumv : [v].sum = v := by simp only [List.sum_cons, List.sum_nil, add_zero]
          rw [hsumv] at h0
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          linarith [lt_of_not_ge hle]
        | succ j =>
          simp only [List.getElem_cons_succ]
          exact hrec.2 j (by simp only [List.length_cons] at hi; omega)

private theorem adj_pair_sum_gt {τ : ℝ} :
    ∀ (xs : List ℝ), (∀ x ∈ xs, 0 ≤ x) →
      (∀ (i : ℕ) (h : i + 1 < xs.length), τ < xs[i] + xs[i + 1]) →
      2 ≤ xs.length → ((xs.length / 2 : ℕ) : ℝ) * τ < xs.sum
  | [], _, _, h2 => by simp only [List.length_nil] at h2; omega
  | [_], _, _, h2 => by simp only [List.length_singleton] at h2; omega
  | [a, b], _, hadj, _ => by
      have h0 := hadj 0 (by simp only [List.length_cons, List.length_nil]; omega)
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceDiv, Nat.cast_one,
        one_mul, List.sum_cons, List.sum_nil, add_zero]
      simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using h0
  | [a, b, c], hnn, hadj, _ => by
      have h0 := hadj 0 (by simp only [List.length_cons, List.length_nil]; omega)
      have hc := hnn c (List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_self ..)))
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceDiv, Nat.cast_one,
        one_mul, List.sum_cons, List.sum_nil, add_zero]
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
      linarith
  | a :: b :: c :: d :: rest, hnn, hadj, _ => by
      have h0 := hadj 0 (by simp only [List.length_cons]; omega)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
      have ih := adj_pair_sum_gt (c :: d :: rest)
        (fun x hx => hnn x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx)))
        (fun i hi => by
          have := hadj (i + 2) (by simp only [List.length_cons] at hi ⊢; omega)
          simpa only [List.getElem_cons_succ] using this)
        (by simp only [List.length_cons]; omega)
      have hdiv : (a :: b :: c :: d :: rest).length / 2 = (c :: d :: rest).length / 2 + 1 := by
        simp only [List.length_cons]
        omega
      rw [hdiv, Nat.cast_add, Nat.cast_one, add_mul, one_mul, List.sum_cons, List.sum_cons]
      linarith

private theorem slope_dot2_nonneg_of_pos {u v w : ℝ × ℝ}
    (hv : 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0)) (hw : 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ (0, 0))
    (hvw : slopeLe v w) (hu : u.1 < 0 ∧ 0 < u.2) (hvpos : 0 < dot2 u v) : 0 ≤ dot2 u w := by
  by_cases hv1 : v.1 = 0
  · have hw1 : w.1 = 0 := fst_eq_zero_of_slopeLe hv hw.1 hv1 hvw
    simp only [dot2_def, hw1, mul_zero, zero_add]
    exact mul_nonneg hu.2.le hw.2.1
  · have hv1pos : 0 < v.1 := lt_of_le_of_ne hv.1 (Ne.symm hv1)
    have h1 : (-u.1) * v.1 < u.2 * v.2 := by simp only [dot2_def] at hvpos; linarith
    have h2 : (-u.1) * w.1 * v.1 ≤ u.2 * w.2 * v.1 := by
      calc (-u.1) * w.1 * v.1 = ((-u.1) * v.1) * w.1 := by ring
        _ ≤ (u.2 * v.2) * w.1 := mul_le_mul_of_nonneg_right h1.le hw.1
        _ = u.2 * (v.2 * w.1) := by ring
        _ ≤ u.2 * (w.2 * v.1) := mul_le_mul_of_nonneg_left hvw hu.2.le
        _ = u.2 * w.2 * v.1 := by ring
    have h3 : (-u.1) * w.1 ≤ u.2 * w.2 := le_of_mul_le_mul_right h2 hv1pos
    simp only [dot2_def]
    linarith

private theorem slope_dot2_nonpos_of_neg {u v w : ℝ × ℝ}
    (hv : 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0)) (hw : 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ (0, 0))
    (hvw : slopeLe v w) (hu : 0 < u.1 ∧ u.2 < 0) (hvneg : dot2 u v < 0) : dot2 u w ≤ 0 := by
  have hneg := slope_dot2_nonneg_of_pos (u := (-u.1, -u.2)) hv hw hvw
    ⟨by linarith, by linarith⟩ (by simp only [dot2_def] at hvneg ⊢; linarith)
  simp only [dot2_def] at hneg ⊢
  linarith

private theorem block_support_gap_le (u : ℝ × ℝ) (B : List (ℝ × ℝ))
    (hB : ∀ v ∈ B, 0 ≤ v.1 ∧ 0 ≤ v.2) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : B.length = 1 ∨ B.sum.1 + B.sum.2 ≤ 2 * δ) :
    (B.map fun v => max 0 (dot2 u v)).sum - max 0 (dot2 u B.sum) ≤
      δ * Real.sqrt (u.1 ^ 2 + u.2 ^ 2) := by
  have hnonneg_rhs : 0 ≤ δ * Real.sqrt (u.1 ^ 2 + u.2 ^ 2) :=
    mul_nonneg hδ (Real.sqrt_nonneg _)
  rcases hsmall with hlen | hsum
  · cases B with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons v rest =>
      have hrest : rest = [] :=
        List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
      subst hrest
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_self]
      exact hnonneg_rhs
  · have hP_N : ∀ (l : List (ℝ × ℝ)),
        (l.map fun v => max 0 (dot2 u v)).sum - (l.map fun v => max 0 (-dot2 u v)).sum =
          dot2 u l.sum := by
      intro l
      induction l with
      | nil => simp only [List.map_nil, List.sum_nil, sub_self, dot2_def, Prod.fst_zero,
          Prod.snd_zero, mul_zero, add_zero]
      | cons v vs ih =>
        simp only [List.map_cons, List.sum_cons, dot2_add_right]
        have hpt : max 0 (dot2 u v) - max 0 (-dot2 u v) = dot2 u v := by
          rcases le_total 0 (dot2 u v) with h | h
          · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
          · rw [max_eq_left h, max_eq_right (by linarith), zero_sub, neg_neg]
        linarith
    have hgap_min :
        (B.map fun v => max 0 (dot2 u v)).sum - max 0 (dot2 u B.sum) ≤
          min ((B.map fun v => max 0 (dot2 u v)).sum)
              ((B.map fun v => max 0 (-dot2 u v)).sum) := by
      have heq := hP_N B
      exact le_min (by linarith [le_max_left (0 : ℝ) (dot2 u B.sum)])
        (by linarith [le_max_right (0 : ℝ) (dot2 u B.sum)])
    have hsum_le : ∀ (f : ℝ × ℝ → ℝ) (c₁ c₂ : ℝ),
        (∀ v ∈ B, f v ≤ c₁ * v.1 + c₂ * v.2) →
        (B.map f).sum ≤ c₁ * B.sum.1 + c₂ * B.sum.2 := by
      intro f c₁ c₂ hpt
      clear hgap_min hsum hB
      induction B with
      | nil => simp only [List.map_nil, List.sum_nil, Prod.fst_zero, Prod.snd_zero, mul_zero,
          add_zero, le_rfl]
      | cons v vs ih =>
        simp only [List.map_cons, List.sum_cons, Prod.fst_add, Prod.snd_add]
        have h1 := hpt v (List.mem_cons_self ..)
        have h2 := ih (fun w hw => hpt w (List.mem_cons_of_mem v hw))
        linarith
    have hu1_norm : |u.1| ≤ Real.sqrt (u.1 ^ 2 + u.2 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u.2])
    have hu2_norm : |u.2| ≤ Real.sqrt (u.1 ^ 2 + u.2 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u.1])
    have hB_nn : 0 ≤ B.sum.1 ∧ 0 ≤ B.sum.2 := by
      clear hgap_min hsum hsum_le
      induction B with
      | nil => exact ⟨le_rfl, le_rfl⟩
      | cons v vs ih =>
        have hv := hB v (List.mem_cons_self ..)
        have hvs := ih (fun w hw => hB w (List.mem_cons_of_mem v hw))
        simp only [List.sum_cons, Prod.fst_add, Prod.snd_add]
        exact ⟨add_nonneg hv.1 hvs.1, add_nonneg hv.2 hvs.2⟩
    have hmin_bound : min (|u.1| * B.sum.1) (|u.2| * B.sum.2) ≤
        δ * Real.sqrt (u.1 ^ 2 + u.2 ^ 2) := by
      have h1 : min (|u.1| * B.sum.1) (|u.2| * B.sum.2) ≤
          Real.sqrt (u.1 ^ 2 + u.2 ^ 2) * B.sum.1 :=
        (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hu1_norm hB_nn.1)
      have h2 : min (|u.1| * B.sum.1) (|u.2| * B.sum.2) ≤
          Real.sqrt (u.1 ^ 2 + u.2 ^ 2) * B.sum.2 :=
        (min_le_right _ _).trans (mul_le_mul_of_nonneg_right hu2_norm hB_nn.2)
      nlinarith [Real.sqrt_nonneg (u.1 ^ 2 + u.2 ^ 2)]
    rcases le_total 0 u.1 with hu1 | hu1 <;> rcases le_total 0 u.2 with hu2 | hu2
    · have hN0 : (B.map fun v => max 0 (-dot2 u v)).sum ≤ 0 * B.sum.1 + 0 * B.sum.2 :=
        hsum_le _ 0 0 fun v hv => max_le (by linarith) (by
          simp only [dot2_def]; nlinarith [(hB v hv).1, (hB v hv).2])
      exact hgap_min.trans ((min_le_right _ _).trans (by linarith))
    · have hP : (B.map fun v => max 0 (dot2 u v)).sum ≤ |u.1| * B.sum.1 + 0 * B.sum.2 :=
        hsum_le _ |u.1| 0 fun v hv => max_le (by nlinarith [abs_nonneg u.1, (hB v hv).1]) (by
          simp only [dot2_def, abs_of_nonneg hu1]; nlinarith [(hB v hv).2])
      have hN : (B.map fun v => max 0 (-dot2 u v)).sum ≤ 0 * B.sum.1 + |u.2| * B.sum.2 :=
        hsum_le _ 0 |u.2| fun v hv => max_le (by nlinarith [abs_nonneg u.2, (hB v hv).2]) (by
          simp only [dot2_def, abs_of_nonpos hu2]; nlinarith [(hB v hv).1])
      exact hgap_min.trans ((min_le_min (by linarith) (by linarith)).trans hmin_bound)
    · have hP : (B.map fun v => max 0 (dot2 u v)).sum ≤ 0 * B.sum.1 + |u.2| * B.sum.2 :=
        hsum_le _ 0 |u.2| fun v hv => max_le (by nlinarith [abs_nonneg u.2, (hB v hv).2]) (by
          simp only [dot2_def, abs_of_nonneg hu2]; nlinarith [(hB v hv).1])
      have hN : (B.map fun v => max 0 (-dot2 u v)).sum ≤ |u.1| * B.sum.1 + 0 * B.sum.2 :=
        hsum_le _ |u.1| 0 fun v hv => max_le (by nlinarith [abs_nonneg u.1, (hB v hv).1]) (by
          simp only [dot2_def, abs_of_nonpos hu1]; nlinarith [(hB v hv).2])
      have hmin_c : min (|u.2| * B.sum.2) (|u.1| * B.sum.1) =
          min (|u.1| * B.sum.1) (|u.2| * B.sum.2) := min_comm _ _
      exact hgap_min.trans ((min_le_min (by linarith) (by linarith)).trans (hmin_c ▸ hmin_bound))
    · have hP0 : (B.map fun v => max 0 (dot2 u v)).sum ≤ 0 * B.sum.1 + 0 * B.sum.2 :=
        hsum_le _ 0 0 fun v hv => max_le (by linarith) (by
          simp only [dot2_def]; nlinarith [(hB v hv).1, (hB v hv).2])
      exact hgap_min.trans ((min_le_left _ _).trans (by linarith))

private theorem block_gap_eq_zero_of_unmixed (u : ℝ × ℝ) (B : List (ℝ × ℝ))
    (h : (∀ v ∈ B, 0 ≤ dot2 u v) ∨ (∀ v ∈ B, dot2 u v ≤ 0)) :
    (B.map fun v => max 0 (dot2 u v)).sum - max 0 (dot2 u B.sum) = 0 := by
  rcases h with hpos | hneg
  · have h1 : (B.map fun v => max 0 (dot2 u v)).sum = dot2 u B.sum := by
      induction B with
      | nil => simp only [List.map_nil, List.sum_nil, dot2_def, Prod.fst_zero, Prod.snd_zero,
          mul_zero, add_zero]
      | cons v vs ih =>
        rw [List.map_cons, List.sum_cons, max_eq_right (hpos v (List.mem_cons_self ..)),
          ih (fun w hw => hpos w (List.mem_cons_of_mem v hw)), List.sum_cons, dot2_add_right]
    have h2 : 0 ≤ dot2 u B.sum := by
      rw [← h1]
      clear h1
      induction B with
      | nil => rfl
      | cons v vs ih =>
        rw [List.map_cons, List.sum_cons]
        exact add_nonneg (le_max_left _ _) (ih (fun w hw => hpos w (List.mem_cons_of_mem v hw)))
    rw [h1, max_eq_right h2, sub_self]
  · have h1 : (B.map fun v => max 0 (dot2 u v)).sum = 0 := by
      induction B with
      | nil => rfl
      | cons v vs ih =>
        rw [List.map_cons, List.sum_cons, max_eq_left (hneg v (List.mem_cons_self ..)),
          zero_add, ih (fun w hw => hneg w (List.mem_cons_of_mem v hw))]
    have h2 : dot2 u B.sum ≤ 0 := by
      clear h1
      induction B with
      | nil => simp only [List.sum_nil, dot2_def, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero,
          le_rfl]
      | cons v vs ih =>
        rw [List.sum_cons, dot2_add_right]
        exact add_nonpos (hneg v (List.mem_cons_self ..))
          (ih (fun w hw => hneg w (List.mem_cons_of_mem v hw)))
    rw [h1, max_eq_left h2, sub_self]

private theorem blocks_supportFn_eq {L' : LorenzPolygon} {blocks : List (List (ℝ × ℝ))}
    (hgens : L'.gens = blocks.map List.sum) (u : ℝ × ℝ) :
    L'.supportFn u = (blocks.map fun B => max 0 (dot2 u B.sum)).sum := by
  unfold LorenzPolygon.supportFn
  rw [← list_map_sum_eq_fin_sum L'.gens (fun w => max 0 (dot2 u w)), hgens, List.map_map]
  rfl

private theorem blocks_supportFn_le_flatten (blocks : List (List (ℝ × ℝ))) (u : ℝ × ℝ) :
    (blocks.map fun B => max 0 (dot2 u B.sum)).sum ≤
      (blocks.flatten.map fun v => max 0 (dot2 u v)).sum := by
  induction blocks with
  | nil => rfl
  | cons B bs ih =>
    rw [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append]
    have h1 : max 0 (dot2 u B.sum) ≤ (B.map fun v => max 0 (dot2 u v)).sum := by
      induction B with
      | nil => simp only [List.sum_nil, List.map_nil, dot2_def, Prod.fst_zero, Prod.snd_zero,
          mul_zero, add_zero, max_self, le_rfl]
      | cons a t iht =>
        rw [List.sum_cons, dot2_add_right, List.map_cons, List.sum_cons]
        exact max_le (add_nonneg (le_max_left _ _) (by
          clear iht
          induction t with
          | nil => rfl
          | cons x xs ihx =>
            rw [List.map_cons, List.sum_cons]
            exact add_nonneg (le_max_left _ _) ihx))
          (add_le_add (le_max_right _ _) (le_trans (le_max_right _ _) iht))
    linarith

private theorem blocks_gap_sum_le (u : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ (bs : List (List (ℝ × ℝ))),
      (∀ B ∈ bs, ∀ v ∈ B, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0)) →
      (∀ B ∈ bs, B.length = 1 ∨ B.sum.1 + B.sum.2 ≤ 2 * δ) →
      (bs.Pairwise fun B₁ B₂ => ∀ v ∈ B₁, ∀ w ∈ B₂, slopeLe v w) →
      (bs.map fun B => (B.map fun v => max 0 (dot2 u v)).sum - max 0 (dot2 u B.sum)).sum ≤
        δ * Real.sqrt (u.1 ^ 2 + u.2 ^ 2)
  | [], _, _, _ => mul_nonneg hδ.le (Real.sqrt_nonneg _)
  | B :: bs, hbs_mem, hbs_sm, hbs_pw => by
    rw [List.map_cons, List.sum_cons]
    rcases List.pairwise_cons.mp hbs_pw with ⟨hB_bs, hbs_pw'⟩
    by_cases hmix : (∃ v ∈ B, 0 < dot2 u v) ∧ (∃ w ∈ B, dot2 u w < 0)
    · have hzero_each : ∀ B' ∈ bs,
          (B'.map fun v => max 0 (dot2 u v)).sum - max 0 (dot2 u B'.sum) = 0 := by
        intro B' hB'
        apply block_gap_eq_zero_of_unmixed
        obtain ⟨v, hvB, hvpos⟩ := hmix.1
        obtain ⟨w, hwB, hwneg⟩ := hmix.2
        have hvP := hbs_mem B (List.mem_cons_self ..) v hvB
        have hwP := hbs_mem B (List.mem_cons_self ..) w hwB
        rcases lt_or_ge u.1 0 with hu1 | hu1 <;> rcases lt_or_ge u.2 0 with hu2 | hu2
        · exfalso
          simp only [dot2_def] at hvpos
          nlinarith [hvP.1, hvP.2.1]
        · by_cases hu2' : u.2 = 0
          · exfalso
            simp only [dot2_def, hu2', zero_mul, add_zero] at hvpos
            nlinarith [hvP.1]
          · exact Or.inl fun z hz =>
              slope_dot2_nonneg_of_pos hvP (hbs_mem B' (List.mem_cons_of_mem B hB') z hz)
                (hB_bs B' hB' v hvB z hz) ⟨hu1, lt_of_le_of_ne hu2 (Ne.symm hu2')⟩ hvpos
        · by_cases hu1' : u.1 = 0
          · exfalso
            simp only [dot2_def, hu1', zero_mul, zero_add] at hvpos
            nlinarith [hvP.2.1]
          · exact Or.inr fun z hz =>
              slope_dot2_nonpos_of_neg hwP (hbs_mem B' (List.mem_cons_of_mem B hB') z hz)
                (hB_bs B' hB' w hwB z hz) ⟨lt_of_le_of_ne hu1 (Ne.symm hu1'), hu2⟩ hwneg
        · exfalso
          simp only [dot2_def] at hwneg
          nlinarith [hwP.1, hwP.2.1]
      have hrest0 : (bs.map fun B' =>
          (B'.map fun v => max 0 (dot2 u v)).sum - max 0 (dot2 u B'.sum)).sum = 0 := by
        have hsum0 : ∀ rs : List (List (ℝ × ℝ)),
            (∀ B' ∈ rs, (B'.map fun v => max 0 (dot2 u v)).sum - max 0 (dot2 u B'.sum) = 0) →
            (rs.map fun B' =>
              (B'.map fun v => max 0 (dot2 u v)).sum - max 0 (dot2 u B'.sum)).sum = 0 := by
          intro rs hrs
          induction rs with
          | nil => rfl
          | cons B' rest ihr =>
            rw [List.map_cons, List.sum_cons, hrs B' (List.mem_cons_self ..), zero_add]
            exact ihr fun X hX => hrs X (List.mem_cons_of_mem B' hX)
        exact hsum0 bs hzero_each
      rw [hrest0, add_zero]
      exact block_support_gap_le u B
        (fun v hv => let h := hbs_mem B (List.mem_cons_self ..) v hv; ⟨h.1, h.2.1⟩)
        hδ.le (hbs_sm B (List.mem_cons_self ..))
    · have hB0 : (B.map fun v => max 0 (dot2 u v)).sum - max 0 (dot2 u B.sum) = 0 := by
        apply block_gap_eq_zero_of_unmixed
        by_cases h1 : ∃ v ∈ B, 0 < dot2 u v
        · refine Or.inl fun w hw => ?_
          by_contra hlt
          exact hmix ⟨h1, ⟨w, hw, lt_of_not_ge hlt⟩⟩
        · refine Or.inr fun v hv => ?_
          by_contra hgt
          exact h1 ⟨v, hv, lt_of_not_ge hgt⟩
      rw [hB0, zero_add]
      exact blocks_gap_sum_le u hδ bs
        (fun X hX => hbs_mem X (List.mem_cons_of_mem B hX))
        (fun X hX => hbs_sm X (List.mem_cons_of_mem B hX)) hbs_pw'

private theorem packed_blocks_length_le {δ : ℝ} (hδ : 0 < δ) (blocks : List (List (ℝ × ℝ)))
    (hflat_sum : blocks.flatten.sum = (1, 1))
    (hB_nn : ∀ B ∈ blocks, 0 ≤ B.sum.1 ∧ 0 ≤ B.sum.2)
    (hadj : ∀ (i : ℕ) (h : i + 1 < blocks.length),
      2 * δ < (blocks[i].sum.1 + blocks[i].sum.2) +
        (blocks[i + 1].sum.1 + blocks[i + 1].sum.2)) :
    blocks.length ≤ ⌈2 / δ⌉₊ + 1 := by
  by_cases h2 : 2 ≤ blocks.length
  · let xs : List ℝ := blocks.map fun B => B.sum.1 + B.sum.2
    have hxs_sum : xs.sum = 2 := by
      have hadd : ∀ bs : List (List (ℝ × ℝ)),
          (bs.map fun B => B.sum.1 + B.sum.2).sum = bs.flatten.sum.1 + bs.flatten.sum.2 := by
        intro bs
        induction bs with
        | nil => simp only [List.map_nil, List.sum_nil, List.flatten_nil, Prod.fst_zero,
            Prod.snd_zero, add_zero]
        | cons B bs ih =>
          simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.sum_append,
            Prod.fst_add, Prod.snd_add, ih]
          ring
      rw [hadd, hflat_sum]
      norm_num
    have hgt := adj_pair_sum_gt xs
      (fun x hx => by
        rcases List.mem_map.mp hx with ⟨B, hB, rfl⟩
        exact add_nonneg (hB_nn B hB).1 (hB_nn B hB).2)
      (fun i hi => by
        rw [List.length_map] at hi
        simpa only [xs, List.getElem_map] using hadj i hi)
      (by simpa only [xs, List.length_map] using h2)
    rw [hxs_sum, List.length_map] at hgt
    have hlt_div : ((2 * (blocks.length / 2) : ℕ) : ℝ) < 2 / δ := by
      rw [lt_div_iff₀ hδ, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    have hlt_ceil : 2 * (blocks.length / 2) < ⌈2 / δ⌉₊ := by
      have hle_c : 2 / δ ≤ (⌈2 / δ⌉₊ : ℝ) := Nat.le_ceil _
      exact_mod_cast hlt_div.trans_le hle_c
    omega
  · omega

private theorem euclidDist_proj_le_of_supportFn_gap (L L' : LorenzPolygon) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ u : ℝ × ℝ, L.supportFn u ≤ L'.supportFn u + δ * Real.sqrt (u.1 ^ 2 + u.2 ^ 2))
    {r : ℝ × ℝ} (hr : r ∈ L.hull) :
    euclidDist r (L'.euclidProj r) ≤ δ := by
  set p := L'.euclidProj r
  have hdot_le : ∀ r' ∈ L'.hull, dot2 (r - p) (r' - p) ≤ 0 :=
    (LorenzPolygon.isMin_euclidDistSq_iff_dot2_le L'.convex_hull (L'.euclidProj_mem r)).mp
      (L'.euclidProj_isMin r)
  obtain ⟨q, hq, hqEq⟩ := L'.exists_mem_hull_dot2_eq_supportFn (r - p)
  have hL'sup : L'.supportFn (r - p) ≤ dot2 (r - p) p := by
    rw [← hqEq]
    have hd := hdot_le q hq
    simp only [dot2_def, Prod.fst_sub, Prod.snd_sub] at hd ⊢
    linarith
  have hLsup : dot2 (r - p) r ≤ L.supportFn (r - p) := L.dot2_le_supportFn hr (r - p)
  have hg := hgap (r - p)
  have hsq : euclidDist r p ^ 2 ≤ δ * euclidDist r p := by
    rw [sq_euclidDist]
    have hself : euclidDistSq r p = dot2 (r - p) r - dot2 (r - p) p := by
      simp only [euclidDistSq_def, dot2_def, Prod.fst_sub, Prod.snd_sub]
      ring
    have hnorm : Real.sqrt ((r - p).1 ^ 2 + (r - p).2 ^ 2) = euclidDist r p := rfl
    rw [hnorm] at hg
    linarith
  by_cases h0 : euclidDist r p = 0
  · linarith
  · have hpos : 0 < euclidDist r p := lt_of_le_of_ne (euclidDist_nonneg r p) (Ne.symm h0)
    nlinarith

/-- Lemma 3 (A small inscribed probability Lorenz polygon, [SteinbergerZhang2026], Section 5,
p. 4): for every probability Lorenz polygon `L` and `0 < δ`, there exists an inscribed probability
Lorenz polygon `L'` with `L'.hull ⊆ L.hull`, at most `⌈2 / δ⌉₊ + 1` generators, and every point
of `L.hull` within planar Euclidean distance `δ` of `L'.hull`. -/
theorem exists_inscribed_lorenzPolygon (L : LorenzPolygon) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L' : LorenzPolygon,
      L'.hull ⊆ L.hull ∧
      L'.gens.length ≤ ⌈2 / δ⌉₊ + 1 ∧
      ∀ r ∈ L.hull, ∃ r' ∈ L'.hull, euclidDist r r' ≤ δ := by
  obtain ⟨s, _, hs_prop, _, hs_sum, hs_pw, hs_supp, _⟩ := exists_slopeSorted_nonzero_gens L
  cases hs_eq : s with
  | nil =>
    rw [hs_eq, List.sum_nil] at hs_sum
    exact absurd (congrArg Prod.fst hs_sum) zero_ne_one
  | cons v₀ vs =>
    let blocks : List (List (ℝ × ℝ)) := packBlocks (2 * δ) (v₀ :: vs)
    have hflat : blocks.flatten = v₀ :: vs := by
      simpa only [blocks, packBlocks, List.singleton_append] using
        packBlocksGo_flatten (2 * δ) [v₀] vs
    have hspec := packBlocksGo_spec (2 * δ) [v₀] vs (Or.inl rfl) fun w hw => by
      have h := hs_prop w (hs_eq ▸ List.mem_cons_of_mem v₀ hw)
      exact ⟨h.1, h.2.1⟩
    have hB_mem : ∀ B ∈ blocks, ∀ v ∈ B, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0) := by
      intro B hB v hv
      have hvs : v ∈ blocks.flatten := List.mem_flatten.mpr ⟨B, hB, hv⟩
      rw [hflat, ← hs_eq] at hvs
      exact hs_prop v hvs
    have hB_nn : ∀ B ∈ blocks, 0 ≤ B.sum.1 ∧ 0 ≤ B.sum.2 := by
      intro B hB
      have hmem := hB_mem B hB
      clear hB
      induction B with
      | nil => exact ⟨le_rfl, le_rfl⟩
      | cons a t ih =>
        have ha := hmem a (List.mem_cons_self ..)
        have ht := ih fun w hw => hmem w (List.mem_cons_of_mem a hw)
        simp only [List.sum_cons, Prod.fst_add, Prod.snd_add]
        exact ⟨add_nonneg ha.1 ht.1, add_nonneg ha.2.1 ht.2⟩
    let L' : LorenzPolygon :=
      { gens := blocks.map List.sum
        nonneg := by
          intro w hw
          rcases List.mem_map.mp hw with ⟨B, hB, rfl⟩
          exact hB_nn B hB
        sum_eq := by
          have hsum_flat : ∀ bs : List (List (ℝ × ℝ)), (bs.map List.sum).sum = bs.flatten.sum := by
            intro bs
            induction bs with
            | nil => rfl
            | cons b bs ih =>
              rw [List.map_cons, List.sum_cons, List.flatten_cons, List.sum_append, ih]
          rw [hsum_flat, hflat, ← hs_eq, hs_sum] }
    have hsub : L'.hull ⊆ L.hull := by
      rw [LorenzPolygon.hull_subset_iff_supportFn_le]
      intro u
      rw [blocks_supportFn_eq rfl u, ← hs_supp u, hs_eq, ← hflat]
      exact blocks_supportFn_le_flatten blocks u
    have hlen : L'.gens.length ≤ ⌈2 / δ⌉₊ + 1 := by
      change (blocks.map List.sum).length ≤ ⌈2 / δ⌉₊ + 1
      rw [List.length_map]
      exact packed_blocks_length_le hδ blocks (by rw [hflat, ← hs_eq, hs_sum]) hB_nn hspec.2
    have hsup_gap : ∀ u : ℝ × ℝ,
        L.supportFn u ≤ L'.supportFn u + δ * Real.sqrt (u.1 ^ 2 + u.2 ^ 2) := by
      intro u
      have hfl : ∀ bs : List (List (ℝ × ℝ)),
          (bs.flatten.map fun v => max 0 (dot2 u v)).sum =
            (bs.map fun B => (B.map fun v => max 0 (dot2 u v)).sum).sum := by
        intro bs
        induction bs with
        | nil => rfl
        | cons B bs ih => rw [List.flatten_cons, List.map_append, List.sum_append, List.map_cons,
            List.sum_cons, ih]
      have hsub_map : ∀ (bs : List (List (ℝ × ℝ))) (f g : List (ℝ × ℝ) → ℝ),
          (bs.map fun B => f B - g B).sum = (bs.map f).sum - (bs.map g).sum := by
        intro bs f g
        induction bs with
        | nil => simp only [List.map_nil, List.sum_nil, sub_self]
        | cons B bs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      have hdiff : L.supportFn u - L'.supportFn u =
          (blocks.map fun B =>
            (B.map fun v => max 0 (dot2 u v)).sum - max 0 (dot2 u B.sum)).sum := by
        rw [← hs_supp u, hs_eq, ← hflat, hfl blocks, blocks_supportFn_eq (L' := L') rfl u]
        exact (hsub_map blocks _ _).symm
      have hpw_blocks : blocks.Pairwise fun B₁ B₂ => ∀ v ∈ B₁, ∀ w ∈ B₂, slopeLe v w := by
        have hlift : ∀ bs : List (List (ℝ × ℝ)), bs.flatten.Pairwise slopeLe →
            bs.Pairwise fun B₁ B₂ => ∀ v ∈ B₁, ∀ w ∈ B₂, slopeLe v w := by
          intro bs hpw
          induction bs with
          | nil => exact List.Pairwise.nil
          | cons B bs ih =>
            rw [List.flatten_cons, List.pairwise_append] at hpw
            refine List.pairwise_cons.mpr ⟨fun B₂ hB₂ v hv w hw => ?_, ih hpw.2.1⟩
            exact hpw.2.2 v hv w (List.mem_flatten.mpr ⟨B₂, hB₂, hw⟩)
        exact hlift blocks (by rwa [hflat, ← hs_eq])
      linarith [blocks_gap_sum_le u hδ blocks hB_mem hspec.1 hpw_blocks]
    exact ⟨L', hsub, hlen, fun r hr =>
      ⟨L'.euclidProj r, L'.euclidProj_mem r,
        euclidDist_proj_le_of_supportFn_gap L L' hδ.le hsup_gap hr⟩⟩

end Cslib.Analysis.Convex.LorenzHull
