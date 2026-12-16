/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

/-!
# Verified Venn-partition kernel for `finset_card`

Object-level syntax (`SetExpr`), Venn-region cardinality reflection (`vennSum`, `card_denote_eq`,
`card_univ_eq_vennSum`), relational translation lemmas (`subset_denote_mp`, `disjoint_denote_mp`,
`not_disjoint_denote_mp`, `eq_denote_mp`, `ne_denote_mp`), instance-insensitive Boolean
normalization bridges, and pigeonhole/`Finset.filter` structural lemmas backing the `finset_card`
tactic (`CslibFrontier.Tactic.FinsetCard`).
-/

public section

namespace Cslib.Tactic.FinsetCard

universe u v

/-- Syntax of compound Boolean `Finset` expressions over indexed atomic finsets and a bounding
ambient finset `top`. -/
protected inductive SetExpr : Type
  | empty : FinsetCard.SetExpr
  | top : FinsetCard.SetExpr
  | atom (idx : ℕ) : FinsetCard.SetExpr
  | union (a b : FinsetCard.SetExpr) : FinsetCard.SetExpr
  | inter (a b : FinsetCard.SetExpr) : FinsetCard.SetExpr
  | sdiff (a b : FinsetCard.SetExpr) : FinsetCard.SetExpr

/-- Truth value of `SetExpr` under an atomic membership bit-vector `bs`. -/
@[expose] protected def SetExpr.evalBool : FinsetCard.SetExpr → List Bool → Bool
  | .empty, _ => false
  | .top, _ => true
  | .atom i, bs => bs.getD i false
  | .union a b, bs => a.evalBool bs || b.evalBool bs
  | .inter a b, bs => a.evalBool bs && b.evalBool bs
  | .sdiff a b, bs => a.evalBool bs && !b.evalBool bs

/-- Concrete `Finset α` denoted by a `SetExpr` inside ambient finset `U` over atoms `as`. -/
@[expose] protected def SetExpr.denote {α : Type u} [DecidableEq α]
    (U : Finset α) (as : List (Finset α)) : FinsetCard.SetExpr → Finset α
  | .empty => ∅
  | .top => U
  | .atom i => as.getD i ∅
  | .union a b => a.denote U as ∪ b.denote U as
  | .inter a b => a.denote U as ∩ b.denote U as
  | .sdiff a b => a.denote U as \ b.denote U as

/-- Sum of Venn-cell cardinalities selected by Boolean valuation `f` under ambient finset `U` and
atomic finsets `as`. Uses `cond` so concrete `SetExpr` valuations iota-reduce cleanly. -/
@[expose] protected def vennSum {α : Type u} [DecidableEq α]
    (f : List Bool → Bool) (U : Finset α) : List (Finset α) → ℕ
  | [] => cond (f []) U.card 0
  | A :: rest =>
    FinsetCard.vennSum (fun bs => f (false :: bs)) (U \ A) rest +
    FinsetCard.vennSum (fun bs => f (true :: bs)) (U ∩ A) rest

private def regionSet {α : Type u} [DecidableEq α]
    (f : List Bool → Bool) (U : Finset α) : List (Finset α) → Finset α
  | [] => if f [] = true then U else ∅
  | A :: rest =>
    regionSet (fun bs => f (false :: bs)) (U \ A) rest ∪
    regionSet (fun bs => f (true :: bs)) (U ∩ A) rest

private theorem mem_regionSet {α : Type u} [DecidableEq α]
    (f : List Bool → Bool) (U : Finset α) (as : List (Finset α)) (x : α) :
    x ∈ regionSet f U as ↔ x ∈ U ∧ f (as.map fun A => decide (x ∈ A)) = true := by
  induction as generalizing f U with
  | nil =>
    simp only [regionSet, List.map_nil]
    cases f [] <;> simp
  | cons A rest ih =>
    simp only [regionSet, Finset.mem_union, ih, Finset.mem_sdiff, Finset.mem_inter, List.map_cons]
    by_cases hxA : x ∈ A
    · simp only [hxA, not_true_eq_false, and_false, false_and, false_or, and_true, decide_true]
    · simp only [hxA, not_false_eq_true, and_true, and_false, false_and, or_false, decide_false]

private theorem card_regionSet {α : Type u} [DecidableEq α]
    (f : List Bool → Bool) (U : Finset α) (as : List (Finset α)) :
    (regionSet f U as).card = FinsetCard.vennSum f U as := by
  induction as generalizing f U with
  | nil =>
    simp only [regionSet, FinsetCard.vennSum]
    cases f [] <;> simp
  | cons A rest ih =>
    simp only [regionSet, FinsetCard.vennSum]
    have hdisj : Disjoint
        (regionSet (fun bs => f (false :: bs)) (U \ A) rest)
        (regionSet (fun bs => f (true :: bs)) (U ∩ A) rest) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [mem_regionSet, Finset.mem_sdiff] at hx₁
      rw [mem_regionSet, Finset.mem_inter] at hx₂
      exact hx₁.1.2 hx₂.1.2
    rw [Finset.card_union_of_disjoint hdisj, ih, ih]

/-- Predicate asserting every atom in `as` is a subset of ambient finset `U`. -/
protected inductive AllSubset {α : Type u} (U : Finset α) : List (Finset α) → Prop
  | nil : FinsetCard.AllSubset U []
  | cons {A : Finset α} {rest : List (Finset α)} :
      A ⊆ U → FinsetCard.AllSubset U rest → FinsetCard.AllSubset U (A :: rest)

/-- Finite bounding union of a list of finsets (used when `[Fintype α]` is unavailable). -/
@[expose] protected def unionAll {α : Type u} [DecidableEq α] : List (Finset α) → Finset α
  | [] => ∅
  | [A] => A
  | A :: B :: rest => A ∪ FinsetCard.unionAll (B :: rest)

private theorem allSubset_mono {α : Type u} {U V : Finset α} {as : List (Finset α)}
    (hUV : U ⊆ V) (h : FinsetCard.AllSubset U as) : FinsetCard.AllSubset V as := by
  induction h with
  | nil => exact .nil
  | cons hA _ ih => exact .cons (hA.trans hUV) ih

/-- Every list of finsets is contained in `Finset.univ`. -/
protected theorem allSubset_univ {α : Type u} [Fintype α] (as : List (Finset α)) :
    FinsetCard.AllSubset Finset.univ as := by
  induction as with
  | nil => exact .nil
  | cons A rest ih => exact .cons (Finset.subset_univ A) ih

/-- Every list of finsets is contained in `unionAll as`. -/
protected theorem allSubset_unionAll {α : Type u} [DecidableEq α] (as : List (Finset α)) :
    FinsetCard.AllSubset (FinsetCard.unionAll as) as := by
  induction as with
  | nil => exact .nil
  | cons A rest ih =>
    cases rest with
    | nil => exact .cons Finset.Subset.rfl .nil
    | cons B tail =>
      exact .cons Finset.subset_union_left (allSubset_mono Finset.subset_union_right ih)

private theorem mem_getD_iff {α : Type u} [DecidableEq α] {U : Finset α} {as : List (Finset α)}
    (hU : FinsetCard.AllSubset U as) (i : ℕ) (x : α) :
    x ∈ as.getD i ∅ ↔ x ∈ U ∧ (as.map fun A => decide (x ∈ A)).getD i false = true := by
  induction hU generalizing i with
  | nil =>
    simp only [List.getD_nil, Finset.notMem_empty, List.map_nil, Bool.false_eq_true, and_false]
  | @cons A rest hAU _ ih =>
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, List.map_cons, decide_eq_true_eq]
      exact ⟨fun hx => ⟨hAU hx, hx⟩, fun h => h.2⟩
    | succ j =>
      simpa only [List.getD_cons_succ, List.map_cons] using ih j

private theorem denote_eq_regionSet {α : Type u} [DecidableEq α] {U : Finset α}
    {as : List (Finset α)} (hU : FinsetCard.AllSubset U as) (e : FinsetCard.SetExpr) :
    e.denote U as = regionSet e.evalBool U as := by
  ext x
  rw [mem_regionSet]
  induction e with
  | empty =>
    simp only [SetExpr.denote, Finset.notMem_empty, SetExpr.evalBool, Bool.false_eq_true, and_false]
  | top =>
    simp only [SetExpr.denote, SetExpr.evalBool, and_true]
  | atom i =>
    exact mem_getD_iff hU i x
  | union a b iha ihb =>
    simp only [SetExpr.denote, Finset.mem_union, iha, ihb, SetExpr.evalBool, Bool.or_eq_true]
    exact ⟨fun h => h.elim (fun h₁ => ⟨h₁.1, Or.inl h₁.2⟩) (fun h₂ => ⟨h₂.1, Or.inr h₂.2⟩),
      fun ⟨hx, h⟩ => h.elim (fun h₁ => Or.inl ⟨hx, h₁⟩) (fun h₂ => Or.inr ⟨hx, h₂⟩)⟩
  | inter a b iha ihb =>
    simp only [SetExpr.denote, Finset.mem_inter, iha, ihb, SetExpr.evalBool, Bool.and_eq_true]
    exact ⟨fun ⟨⟨hx, ha⟩, _, hb⟩ => ⟨hx, ha, hb⟩, fun ⟨hx, ha, hb⟩ => ⟨⟨hx, ha⟩, hx, hb⟩⟩
  | sdiff a b iha ihb =>
    simp only [SetExpr.denote, Finset.mem_sdiff, iha, ihb, SetExpr.evalBool, Bool.and_eq_true,
      Bool.not_eq_true']
    refine ⟨fun ⟨⟨hx, ha⟩, hnb⟩ => ⟨hx, ha, ?_⟩, fun ⟨hx, ha, hb⟩ =>
      ⟨⟨hx, ha⟩, fun ⟨_, hb'⟩ => Bool.false_ne_true (hb ▸ hb')⟩⟩
    cases hb : b.evalBool (List.map (fun A => decide (x ∈ A)) as)
    · rfl
    · exact False.elim (hnb ⟨hx, hb⟩)

/-- Reflection equation expressing `(e.denote U as).card` as a Venn-cell sum. -/
protected theorem card_denote_eq {α : Type u} [DecidableEq α] {U : Finset α}
    {as : List (Finset α)} (hU : FinsetCard.AllSubset U as) (e : FinsetCard.SetExpr) :
    (e.denote U as).card = FinsetCard.vennSum e.evalBool U as := by
  rw [denote_eq_regionSet hU e, card_regionSet]

/-- Reflection equation expressing `Fintype.card α` as the sum of Venn cells of `Finset.univ`. -/
protected theorem card_univ_eq_vennSum {α : Type u} (ft₁ ft₂ : Fintype α)
    [DecidableEq α] (as : List (Finset α)) :
    @Fintype.card α ft₁ =
      FinsetCard.vennSum (fun _ => true) (@Finset.univ α ft₂) as := by
  cases Subsingleton.elim ft₁ ft₂
  rw [← @Finset.card_univ α ft₁]
  exact FinsetCard.card_denote_eq (@FinsetCard.allSubset_univ α ft₁ as) .top

private theorem regionSet_eq_empty_iff {α : Type u} [DecidableEq α]
    (f : List Bool → Bool) (U : Finset α) (as : List (Finset α)) :
    regionSet f U as = ∅ ↔ FinsetCard.vennSum f U as = 0 := by
  rw [← Finset.card_eq_zero, card_regionSet]

/-- Translate `s ⊆ t` into `vennSum (s \ t) = 0`. -/
protected theorem subset_denote_mp {α : Type u} [DecidableEq α] {U : Finset α}
    {as : List (Finset α)} (hU : FinsetCard.AllSubset U as) {e₁ e₂ : FinsetCard.SetExpr}
    {s t : Finset α} (hs : s = e₁.denote U as) (ht : t = e₂.denote U as) (h : s ⊆ t) :
    FinsetCard.vennSum (fun bs => e₁.evalBool bs && !e₂.evalBool bs) U as = 0 := by
  subst hs ht
  have hemp : (e₁.sdiff e₂).denote U as = ∅ := Finset.sdiff_eq_empty_iff_subset.2 h
  rw [denote_eq_regionSet hU] at hemp
  exact (regionSet_eq_empty_iff _ U as).1 hemp

/-- Translate `Disjoint s t` into `vennSum (s ∩ t) = 0`. -/
protected theorem disjoint_denote_mp {α : Type u} [DecidableEq α] {U : Finset α}
    {as : List (Finset α)} (hU : FinsetCard.AllSubset U as) {e₁ e₂ : FinsetCard.SetExpr}
    {s t : Finset α} (hs : s = e₁.denote U as) (ht : t = e₂.denote U as) (h : Disjoint s t) :
    FinsetCard.vennSum (fun bs => e₁.evalBool bs && e₂.evalBool bs) U as = 0 := by
  subst hs ht
  have hemp : (e₁.inter e₂).denote U as = ∅ := Finset.disjoint_iff_inter_eq_empty.1 h
  rw [denote_eq_regionSet hU] at hemp
  exact (regionSet_eq_empty_iff _ U as).1 hemp

/-- Translate `¬ Disjoint s t` into `0 < vennSum (s ∩ t)`. -/
protected theorem not_disjoint_denote_mp {α : Type u} [DecidableEq α] {U : Finset α}
    {as : List (Finset α)} (hU : FinsetCard.AllSubset U as) {e₁ e₂ : FinsetCard.SetExpr}
    {s t : Finset α} (hs : s = e₁.denote U as) (ht : t = e₂.denote U as) (h : ¬ Disjoint s t) :
    0 < FinsetCard.vennSum (fun bs => e₁.evalBool bs && e₂.evalBool bs) U as := by
  subst hs ht
  refine Nat.pos_of_ne_zero fun h0 => h ?_
  have hemp : (e₁.inter e₂).denote U as = ∅ := by
    rw [denote_eq_regionSet hU]
    exact (regionSet_eq_empty_iff _ U as).2 h0
  exact Finset.disjoint_iff_inter_eq_empty.2 hemp

/-- Translate `s = t` into `vennSum (s ∆ t) = 0`. -/
protected theorem eq_denote_mp {α : Type u} [DecidableEq α] {U : Finset α}
    {as : List (Finset α)} (hU : FinsetCard.AllSubset U as) {e₁ e₂ : FinsetCard.SetExpr}
    {s t : Finset α} (hs : s = e₁.denote U as) (ht : t = e₂.denote U as) (h : s = t) :
    FinsetCard.vennSum (fun bs => e₁.evalBool bs != e₂.evalBool bs) U as = 0 := by
  subst hs ht
  rw [← regionSet_eq_empty_iff]
  ext x
  simp only [mem_regionSet, Finset.notMem_empty, iff_false, not_and]
  intro hx hne
  have heq : x ∈ e₁.denote U as ↔ x ∈ e₂.denote U as := by rw [h]
  rw [denote_eq_regionSet hU, denote_eq_regionSet hU, mem_regionSet, mem_regionSet] at heq
  cases hb₁ : e₁.evalBool (List.map (fun A => decide (x ∈ A)) as) <;>
    cases hb₂ : e₂.evalBool (List.map (fun A => decide (x ∈ A)) as)
  · rw [hb₁, hb₂] at hne
    exact Bool.false_ne_true hne
  · exact Bool.false_ne_true (hb₁ ▸ (heq.2 ⟨hx, hb₂⟩).2)
  · exact Bool.false_ne_true (hb₂ ▸ (heq.1 ⟨hx, hb₁⟩).2)
  · rw [hb₁, hb₂] at hne
    exact Bool.false_ne_true hne

/-- Translate `s ≠ t` into `0 < vennSum (s ∆ t)`. -/
protected theorem ne_denote_mp {α : Type u} [DecidableEq α] {U : Finset α}
    {as : List (Finset α)} (hU : FinsetCard.AllSubset U as) {e₁ e₂ : FinsetCard.SetExpr}
    {s t : Finset α} (hs : s = e₁.denote U as) (ht : t = e₂.denote U as) (h : s ≠ t) :
    0 < FinsetCard.vennSum (fun bs => e₁.evalBool bs != e₂.evalBool bs) U as := by
  subst hs ht
  refine Nat.pos_of_ne_zero fun h0 => h ?_
  have hemp := (regionSet_eq_empty_iff (fun bs => e₁.evalBool bs != e₂.evalBool bs) U as).2 h0
  rw [denote_eq_regionSet hU, denote_eq_regionSet hU]
  ext x
  simp only [mem_regionSet]
  refine and_congr_right fun hx => ?_
  have hx0 : x ∉ regionSet (fun bs => e₁.evalBool bs != e₂.evalBool bs) U as :=
    hemp ▸ Finset.notMem_empty x
  simp only [mem_regionSet, hx, true_and, bne_eq_false_iff_eq, Bool.not_eq_true] at hx0
  rw [hx0]

/-! ### Instance-insensitive `SetExpr` normalization bridges -/

/-- Coherence of `Finset.univ` across any two `Fintype α` instances. -/
protected theorem univ_eq {α : Type u} (ft₁ ft₂ : Fintype α) :
    @Finset.univ α ft₁ = @Finset.univ α ft₂ := by
  cases Subsingleton.elim ft₁ ft₂
  rfl

/-- Coherence of `∪` (`Max.max`) across any two `DecidableEq α` instances. -/
protected theorem union_eq_of_eq {α : Type u} (d₁ d₂ : DecidableEq α)
    {s₁ s₂ t₁ t₂ : Finset α} (hs : s₁ = t₁) (ht : s₂ = t₂) :
    @Max.max (Finset α) (@Finset.instMax α d₁) s₁ s₂ =
      @Max.max (Finset α) (@Finset.instMax α d₂) t₁ t₂ := by
  cases Subsingleton.elim d₁ d₂
  subst hs ht
  rfl

/-- Coherence of `∩` (`Min.min`) across any two `DecidableEq α` instances. -/
protected theorem inter_eq_of_eq {α : Type u} (d₁ d₂ : DecidableEq α)
    {s₁ s₂ t₁ t₂ : Finset α} (hs : s₁ = t₁) (ht : s₂ = t₂) :
    @Min.min (Finset α) (@Finset.instMin α d₁) s₁ s₂ =
      @Min.min (Finset α) (@Finset.instMin α d₂) t₁ t₂ := by
  cases Subsingleton.elim d₁ d₂
  subst hs ht
  rfl

/-- Coherence of `\` (`SDiff.sdiff`) across any two `DecidableEq α` instances. -/
protected theorem sdiff_eq_of_eq {α : Type u} (d₁ d₂ : DecidableEq α)
    {s₁ s₂ t₁ t₂ : Finset α} (hs : s₁ = t₁) (ht : s₂ = t₂) :
    @SDiff.sdiff (Finset α) (@Finset.instSDiff α d₁) s₁ s₂ =
      @SDiff.sdiff (Finset α) (@Finset.instSDiff α d₂) t₁ t₂ := by
  cases Subsingleton.elim d₁ d₂
  subst hs ht
  rfl

/-- Rewrite `sᶜ` to `Finset.univ \ t` across any `Fintype` and `DecidableEq` instances. -/
protected theorem compl_eq_sdiff_univ_of_eq {α : Type u} (ft₁ ft₂ : Fintype α)
    (d₁ d₂ : DecidableEq α) {s t : Finset α} (hs : s = t) :
    @Compl.compl (Finset α) (@BooleanAlgebra.toCompl (Finset α) (@Finset.booleanAlgebra α ft₁ d₁))
        s =
      @SDiff.sdiff (Finset α) (@Finset.instSDiff α d₂) (@Finset.univ α ft₂) t := by
  cases Subsingleton.elim ft₁ ft₂
  cases Subsingleton.elim d₁ d₂
  subst hs
  exact @Finset.compl_eq_univ_sdiff α ft₁ d₁ s

/-- Rewrite `insert x s` to `{x} ∪ t` across any two `DecidableEq α` instances. -/
protected theorem insert_eq_union_of_eq {α : Type u} (d₁ d₂ : DecidableEq α)
    (x : α) {s t : Finset α} (hs : s = t) :
    @Insert.insert α (Finset α) (@Finset.instInsert α d₁) x s =
      @Max.max (Finset α) (@Finset.instMax α d₂) ({x} : Finset α) t := by
  cases Subsingleton.elim d₁ d₂
  subst hs
  exact @Finset.insert_eq α d₁ x s

/-- Rewrite `s.erase x` to `t \ {x}` across any two `DecidableEq α` instances. -/
protected theorem erase_eq_sdiff_of_eq {α : Type u} (d₁ d₂ : DecidableEq α)
    {s t : Finset α} (x : α) (hs : s = t) :
    @Finset.erase α d₁ s x =
      @SDiff.sdiff (Finset α) (@Finset.instSDiff α d₂) t ({x} : Finset α) := by
  cases Subsingleton.elim d₁ d₂
  subst hs
  exact @Finset.erase_eq α d₁ s x

/-! ### Pigeonhole and `Finset.filter` structural lemmas -/

/-- Witness `∃ x ∈ s, x ∉ t` from `0 < (s \ t).card`. -/
protected theorem exists_mem_notMem_of_card_sdiff_pos {α : Type u} [DecidableEq α]
    {s t : Finset α} (h : 0 < (s \ t).card) : ∃ x ∈ s, x ∉ t := by
  obtain ⟨x, hx⟩ := Finset.card_pos.1 h
  exact ⟨x, (Finset.mem_sdiff.1 hx).1, (Finset.mem_sdiff.1 hx).2⟩

/-- Witness `∃ x, x ∉ t` from `0 < (Finset.univ \ t).card`. -/
protected theorem exists_notMem_of_card_sdiff_univ_pos {α : Type u} [Fintype α] [DecidableEq α]
    {t : Finset α} (h : 0 < (Finset.univ \ t).card) : ∃ x, x ∉ t := by
  obtain ⟨x, _, hxt⟩ := FinsetCard.exists_mem_notMem_of_card_sdiff_pos h
  exact ⟨x, hxt⟩

/-- Distinct fibers `s₁.filter (f · = v₁)` and `s₂.filter (f · = v₂)` are disjoint
when `v₁ ≠ v₂`. -/
protected theorem disjoint_filter_eq_of_ne {α : Type u} {β : Type v}
    {s₁ s₂ : Finset α} (f : α → β) {v₁ v₂ : β}
    [d₁ : DecidablePred fun x => f x = v₁] [d₂ : DecidablePred fun x => f x = v₂]
    (hne : v₁ ≠ v₂) :
    Disjoint (@Finset.filter α (fun x => f x = v₁) d₁ s₁)
      (@Finset.filter α (fun x => f x = v₂) d₂ s₂) :=
  Finset.disjoint_iff_ne.2 fun _ hx _ hy hxy =>
    hne (((Finset.mem_filter.1 hx).2).symm.trans (hxy ▸ (Finset.mem_filter.1 hy).2))

/-- Boolean fibers `f x = true` and `f x = false` partition `s`. -/
protected theorem filter_eq_true_union_filter_eq_false {α : Type u} [DecidableEq α]
    (s : Finset α) (f : α → Bool)
    [d₁ : DecidablePred fun x => f x = true] [d₂ : DecidablePred fun x => f x = false] :
    @Finset.filter α (fun x => f x = true) d₁ s ∪
      @Finset.filter α (fun x => f x = false) d₂ s = s := by
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  cases f x <;> simp

end Cslib.Tactic.FinsetCard

end
