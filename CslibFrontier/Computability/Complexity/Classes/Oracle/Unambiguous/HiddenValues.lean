/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting hidden values

For a fixed family of signed terms, a uniformly random array chooses one value per
address. The counting step of the restriction argument bounds the chance that every
active term has a hit but no small set of addresses meets all their hit sets.

## Main results

* `Cslib.Complexity.HiddenValues.card_uncovered_le` bounds the number of such arrays.
-/

public section

namespace Cslib.Complexity.HiddenValues

open Finset

variable {A : Type*} {V : A → Type*}

/-- A term in the expanded test after fixing the base erasures. -/
structure Term (V : A → Type*) where
  /-- Pairs required to be present. -/
  pos : Finset (Σ a, V a)
  /-- Pairs required to be absent. -/
  neg : Finset (Σ a, V a)

/-- All positive pairs match the array, regardless of enablement. -/
@[expose] def Term.Active (t : Term V) (X : ∀ a, V a) : Prop :=
  ∀ p ∈ t.pos, X p.1 = p.2

open Classical in
/-- Addresses with a matching negative pair, regardless of enablement. -/
@[expose] noncomputable def Term.hits (t : Term V) (X : ∀ a, V a) : Finset A :=
  (t.neg.filter fun p => X p.1 = p.2).image Sigma.fst

/-- A set of at most `L` addresses meets every active term's hit set. -/
@[expose] def Covered (F : Finset (Term V)) (L : ℕ) (X : ∀ a, V a) : Prop :=
  ∃ E : Finset A, E.card ≤ L ∧ ∀ t ∈ F, t.Active X → ¬ Disjoint (t.hits X) E

theorem Term.mem_hits {t : Term V} {X : ∀ a, V a} {a : A} :
    a ∈ t.hits X ↔ (⟨a, X a⟩ : Σ i, V i) ∈ t.neg := by
  classical
  constructor
  · intro h
    obtain ⟨⟨b, y⟩, hby, rfl⟩ := mem_image.mp h
    obtain ⟨hneg, hX⟩ := mem_filter.mp hby
    change X b = y at hX
    subst y
    exact hneg
  · intro h
    exact mem_image.mpr ⟨⟨a, X a⟩, mem_filter.mpr ⟨h, rfl⟩, rfl⟩

variable {F : Finset (Term V)} {X Y : ∀ a, V a} {d : ℕ}

private def Visible (t : Term V) (X : ∀ a, V a) (missing : List A) : Prop :=
  t.Active X ∧ (∀ p ∈ t.pos, p.1 ∉ missing) ∧ (∀ a ∈ t.hits X, a ∈ missing)

private def First (t : F) (X : ∀ a, V a) (missing : List A) : Prop :=
  Visible t.val X missing ∧
  ∀ u : F, Visible u.val X missing → F.equivFin t ≤ F.equivFin u

private theorem Visible.transfer {t : Term V} {missing : List A} (h : Visible t X missing)
    (hXY : ∀ a ∉ missing, X a = Y a) : Visible t Y missing := by
  refine ⟨fun p hp => (hXY _ (h.2.1 p hp)).symm.trans (h.1 p hp), h.2.1, ?_⟩
  intro a ha
  by_contra hn
  apply hn
  apply h.2.2 a
  rw [Term.mem_hits, hXY a hn]
  exact Term.mem_hits.mp ha

private theorem First.unique {t u : F} {missing : List A} (ht : First t X missing)
    (hu : First u Y missing) (hXY : ∀ a ∉ missing, X a = Y a) : t = u :=
  F.equivFin.injective (le_antisymm (ht.2 u (hu.1.transfer fun a ha => (hXY a ha).symm))
    (hu.2 t (ht.1.transfer hXY)))

-- The bit marks the last address of a round. A nonempty state holds its current term.
private inductive Trace (F : Finset (Term V)) (X : ∀ a, V a) :
    Option (↥F) → List (A × Bool × Fin d) → Prop
  | nil : Trace F X none []
  | cons {t : F} {a : A} {b : Bool} {i : Fin d} {l : List (A × Bool × Fin d)} {s}
      (start : s = some t ∨ s = none ∧ First t X (a :: l.map Prod.fst))
      (hit : (⟨a, X a⟩ : Σ j, V j) ∈ t.val.neg)
      (slot : (t.val.neg.equivFin ⟨_, hit⟩).val = i.val)
      (rest : Trace F X (if b then none else some t) l) :
      Trace F X s ((a, b, i) :: l)

private theorem Trace.unique {l : List (A × Bool × Fin d)} {s}
    (hx : Trace F X s l) (hy : Trace F Y s l)
    (hXY : ∀ a ∉ l.map Prod.fst, X a = Y a) : X = Y := by
  induction hx with
  | nil => exact funext fun a => hXY a (by simp)
  | @cons t a b i l s hs hit slot _ ih =>
    cases hy with
    | @cons u _ _ _ _ _ hu hit' slot' rest =>
      have htu : t = u := by
        rcases hs with rfl | ⟨rfl, hf⟩
        · exact Option.some.inj (hu.resolve_right (by simp))
        · exact hf.unique (hu.resolve_left (by simp)).2 hXY
      subst u
      have ha : X a = Y a := by
        have h := t.val.neg.equivFin.injective (Fin.ext (slot.trans slot'.symm))
        simpa using congrArg Subtype.val h
      apply ih rest
      intro c hc
      by_cases h : c = a
      · exact h ▸ ha
      · exact hXY c (by simp [hc, h])

private theorem Trace.prepend {t : F} (hw : t.val.neg.card ≤ d)
    {r : List (A × Bool × Fin d)} (hr : Trace F X none r)
    (xs : List A) (hn : xs ≠ []) (hh : ∀ a ∈ xs, a ∈ t.val.hits X) :
    ∃ l : List (A × Bool × Fin d), l.map Prod.fst = xs ++ r.map Prod.fst ∧
      Trace F X (some t) l := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    have hit := Term.mem_hits.mp (hh a (by simp))
    let i := t.val.neg.equivFin ⟨_, hit⟩
    let j : Fin d := ⟨i.val, i.isLt.trans_le hw⟩
    by_cases h : xs = []
    · subst xs
      exact ⟨(a, true, j) :: r, rfl, .cons (.inl rfl) hit rfl hr⟩
    obtain ⟨l, hl, htr⟩ := ih h fun x hx => hh x (List.mem_cons_of_mem _ hx)
    exact ⟨(a, false, j) :: l, by simp [hl], .cons (.inl rfl) hit rfl htr⟩

private theorem Trace.start {t : F} {l : List (A × Bool × Fin d)}
    (h : Trace F X (some t) l) (hf : First t X (l.map Prod.fst)) : Trace F X none l := by
  cases h with
  | cons hs hit slot rest =>
    obtain rfl := Option.some.inj (hs.resolve_right (by simp))
    exact .cons (.inr ⟨rfl, hf⟩) hit slot rest

private theorem first_eligible {E : Finset A} {L : ℕ} (hE : E.card ≤ L)
    (hbad : ¬ Covered F L X) :
    ∃ t : F, t.val.Active X ∧ Disjoint (t.val.hits X) E ∧
      ∀ u : F, u.val.Active X → Disjoint (u.val.hits X) E → F.equivFin t ≤ F.equivFin u := by
  classical
  let s := univ.filter fun t : F => t.val.Active X ∧ Disjoint (t.val.hits X) E
  have hs : s.Nonempty := by
    by_contra hn
    exact hbad ⟨E, hE, fun t ht ha hd =>
      hn ⟨⟨t, ht⟩, mem_filter.mpr ⟨mem_univ _, ha, hd⟩⟩⟩
  obtain ⟨t, ht, hm⟩ := s.exists_min_image F.equivFin hs
  obtain ⟨_, ha, hd⟩ := mem_filter.mp ht
  exact ⟨t, ha, hd, fun u hu hd' => hm u (mem_filter.mpr ⟨mem_univ _, hu, hd'⟩)⟩

private theorem greedy {H : ℕ} (hw : ∀ t ∈ F, t.pos.card + t.neg.card ≤ d)
    (hc : ∀ t ∈ F, Disjoint t.pos t.neg)
    (hh : ∀ t ∈ F, t.Active X → (t.hits X).Nonempty)
    (hbad : ¬ Covered F ((d + 1) * H) X)
    (n : ℕ) (E : Finset A) (he : 0 < n → E.card + (d + 1) * n ≤ (d + 1) * H) :
    ∃ l : List (A × Bool × Fin d), Trace F X none l ∧
      n ≤ l.length ∧ l.length ≤ (if n = 0 then 0 else n + d) ∧ (l.map Prod.fst).Nodup ∧
      ∀ a ∈ l.map Prod.fst, a ∉ E := by
  classical
  induction n using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases hn : n = 0
    · exact ⟨[], .nil, by simp [hn]⟩
    specialize he (by omega)
    obtain ⟨t, ha, hd, hm⟩ := first_eligible (E := E) (by omega) hbad
    let B := t.val.hits X
    let P := t.val.pos.image Sigma.fst
    have hB : 0 < B.card := card_pos.mpr (hh _ t.property ha)
    have hwidth := hw _ t.property
    have hneg : B.card ≤ t.val.neg.card := card_image_le.trans (card_filter_le _ _)
    have hsum : P.card + B.card ≤ d :=
      (Nat.add_le_add card_image_le hneg).trans hwidth
    have hE : (E ∪ P ∪ B).card ≤ E.card + d :=
      (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le E P) _).trans
        (by omega))
    obtain ⟨r, hr, hrl, hru, hrn, hrd⟩ := ih (n - B.card) (by omega) (E ∪ P ∪ B)
      (by
        intro _
        have hm' := Nat.mul_le_mul_left (d + 1) (show n - B.card + 1 ≤ n by omega)
        rw [Nat.mul_add, Nat.mul_one] at hm'
        omega)
    obtain ⟨l, hl, htr⟩ := hr.prepend (t := t) (by omega) B.toList
      (by simpa using hB.ne') (fun a h => mem_toList.mp h)
    have hlen := congrArg List.length hl
    simp only [List.length_map, List.length_append, length_toList] at hlen
    have hav : ∀ a ∈ l.map Prod.fst, a ∉ E := by
      rw [hl]
      intro a h
      rcases List.mem_append.mp h with h | h
      · exact disjoint_left.mp hd (mem_toList.mp h)
      · exact fun he' => hrd a h (by simp [he'])
    refine ⟨l, htr.start ?_, by omega, ?_, ?_, hav⟩
    · refine ⟨⟨ha, ?_, ?_⟩, fun u hu => hm u hu.1
        (disjoint_left.mpr fun a h => hav _ (hu.2.2 a h))⟩
      · intro p hp h
        rw [hl] at h
        rcases List.mem_append.mp h with h | h
        · have hf := Term.mem_hits.mp (mem_toList.mp h)
          rw [ha p hp] at hf
          exact disjoint_left.mp (hc _ t.property) hp hf
        · have hp' : p.1 ∈ P := mem_image.mpr ⟨p, hp, rfl⟩
          exact hrd _ h (by simp [hp'])
      · intro a h
        rw [hl]
        exact List.mem_append_left _ (mem_toList.mpr h)
    · rw [ite_eq_right hn]
      split at hru <;> omega
    · rw [hl, List.nodup_append]
      refine ⟨B.nodup_toList, hrn, ?_⟩
      rintro a h _ hr' rfl
      exact hrd _ hr' (by simp [mem_toList.mp h])

private theorem card_of_cover {α ι : Type*} (B : Finset α) (s : Finset ι)
    (P : ι → α → Prop) [∀ i, DecidablePred (P i)] (f : ι → ℝ)
    (h : ∀ x ∈ B, ∃ i ∈ s, P i x)
    (hf : ∀ i ∈ s, ((B.filter (P i)).card : ℝ) ≤ f i) :
    (B.card : ℝ) ≤ ∑ i ∈ s, f i := by
  classical
  have hc : B ⊆ s.biUnion (fun i => B.filter (P i)) := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := h x hx
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hx, hix⟩⟩
  have hb := (card_le_card hc).trans card_biUnion_le
  apply le_trans _ (sum_le_sum hf)
  rw [← Nat.cast_sum]
  exact_mod_cast hb

variable [Fintype A] [DecidableEq A] [∀ a, Fintype (V a)]

-- Restriction to the undeleted coordinates is injective on the fiber of a fixed record.
private theorem card_trace_le {n : ℕ} (r : Fin n → A × Bool × Fin d)
    (S : Finset (∀ a, V a))
    (h : ∀ X ∈ S, Trace F X none (List.ofFn r) ∧ ((List.ofFn r).map Prod.fst).Nodup) :
    (S.card : ℝ) ≤ Fintype.card (∀ a, V a) *
      ∏ i, (Fintype.card (V (r i).1) : ℝ)⁻¹ := by
  rcases S.eq_empty_or_nonempty with hS | ⟨X, hX⟩
  · rw [hS, card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)
  let a := Prod.fst ∘ r
  let U := univ.image a
  let res : S → ∀ i : ↥(Uᶜ), V i.val := fun Y i => Y.val i.val
  have hinj : Function.Injective res := by
    intro Y Z heq
    apply Subtype.ext
    apply (h _ Y.property).1.unique (h _ Z.property).1
    intro j hj
    have hu : j ∈ Uᶜ := by
      simpa [U, a, List.map_ofFn, List.mem_ofFn] using hj
    exact congrFun heq ⟨j, hu⟩
  have hc := Fintype.card_le_of_injective res hinj
  rw [Fintype.card_coe, Fintype.card_pi, ← prod_subtype (Uᶜ) (fun _ => Iff.rfl)
    (fun i => Fintype.card (V i))] at hc
  have ha : Function.Injective a := by
    simpa only [List.map_ofFn, List.nodup_ofFn] using (h _ hX).2
  have hm := Nat.mul_le_mul_right (∏ i ∈ U, Fintype.card (V i)) hc
  rw [prod_compl_mul_prod, prod_image ha.injOn] at hm
  have hpos : 0 < ∏ i, (Fintype.card (V (r i).1) : ℝ) := by
    apply prod_pos
    intro i _
    have : Nonempty (V (r i).1) := ⟨X _⟩
    exact_mod_cast Fintype.card_pos
  rw [prod_inv_distrib, le_mul_inv_iff₀ hpos, Fintype.card_pi]
  exact_mod_cast hm

private theorem card_fixed_length_le (n : ℕ) (S : Finset (∀ a, V a))
    (h : ∀ X ∈ S, ∃ l : List (A × Bool × Fin d), l.length = n ∧ Trace F X none l ∧
      (l.map Prod.fst).Nodup) :
    (S.card : ℝ) ≤ Fintype.card (∀ a, V a) *
      (2 * (d : ℝ) * (∑ a, (Fintype.card (V a) : ℝ)⁻¹)) ^ n := by
  classical
  let w := fun p : A × Bool × Fin d => (Fintype.card (V p.1) : ℝ)⁻¹
  have hw : (∑ p, w p) = 2 * (d : ℝ) * (∑ a, (Fintype.card (V a) : ℝ)⁻¹) := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    change (∑ _ : Bool × Fin d, (Fintype.card (V x) : ℝ)⁻¹) = _
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod]
    simp
  have hw' : (∏ _ : Fin n, ∑ p, w p) = (∑ p, w p) ^ n := by simp
  rw [← hw, ← hw']
  rw [Fintype.prod_sum (fun (_ : Fin n) p => w p), mul_sum]
  apply card_of_cover S univ (fun r X =>
    Trace F X none (List.ofFn r) ∧ ((List.ofFn r).map Prod.fst).Nodup)
  · intro X hX
    obtain ⟨l, rfl, ht, hn⟩ := h X hX
    refine ⟨l.get, mem_univ _, ?_⟩
    rw [List.ofFn_get]
    exact ⟨ht, hn⟩
  · intro r _
    exact card_trace_le (F := F) r _ fun X hX => (mem_filter.mp hX).2

private theorem geometric_bound (d H : ℕ) (hH : H ≠ 0) :
    ∑ i ∈ range (d + 1), (1 / 4 : ℝ) ^ (H + i) ≤ (1 / 2 : ℝ) ^ H := by
  have hg (n : ℕ) : ∑ i ∈ range n, (1 / 4 : ℝ) ^ i ≤ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ']
      simp only [pow_succ, ← sum_mul, pow_zero]
      linarith
  simp only [pow_add, ← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (hg _) (by positivity))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH
  rw [pow_succ, pow_succ]
  linarith [pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num) k]

/-- Counting step for one fixed test. Suppose every array in `B` makes every active term
have a hit, but no set of at most `(d + 1) * H` addresses meets all such hit sets.
With width at most `d` and small reciprocal alphabet sum, the fraction of arrays in
`B` is at most `(1 / 2) ^ H`. The bound counts arrays directly, including empty alphabets. -/
theorem card_uncovered_le {H : ℕ} (B : Finset (∀ a, V a))
    (hw : ∀ t ∈ F, t.pos.card + t.neg.card ≤ d) (hc : ∀ t ∈ F, Disjoint t.pos t.neg)
    (hh : ∀ X ∈ B, ∀ t ∈ F, t.Active X → (t.hits X).Nonempty)
    (hbad : ∀ X ∈ B, ¬ Covered F ((d + 1) * H) X)
    (hsmall : 2 * (d : ℝ) * (∑ a, (Fintype.card (V a) : ℝ)⁻¹) ≤ 1 / 4) :
    (B.card : ℝ) ≤ Fintype.card (∀ a, V a) * (1 / 2 : ℝ) ^ H := by
  classical
  by_cases hH : H = 0
  · rw [hH, pow_zero, mul_one]
    exact_mod_cast B.card_le_univ
  apply le_trans _ (mul_le_mul_of_nonneg_left (geometric_bound d H hH) (by positivity))
  rw [mul_sum]
  apply card_of_cover B (range (d + 1)) (fun i X =>
    ∃ l : List (A × Bool × Fin d), l.length = H + i ∧ Trace F X none l ∧
      (l.map Prod.fst).Nodup)
  · intro X hX
    obtain ⟨l, ht, hl, hu, hn, _⟩ := greedy hw hc (hh X hX) (hbad X hX) H ∅ (by simp)
    rw [ite_eq_right hH] at hu
    exact ⟨l.length - H, mem_range.mpr (by omega), l, by omega, ht, hn⟩
  · intro i _
    apply le_trans (card_fixed_length_le (d := d) (F := F) (H + i) _
      fun X hX => (mem_filter.mp hX).2)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) hsmall _

end Cslib.Complexity.HiddenValues
