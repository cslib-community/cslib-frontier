/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Spread
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy one-by-one paired-DNF cleanup (`greedyClean`)

Given an arbitrary (possibly huge, unspread) list of paired terms `(A, D_A)` representing
`⋁ ([A] ∧ ¬D_A)` where each `A` is a nonempty edge set of size `≤ rPos` and each `D_A` is a
`(p, γ)`-spread positive DNF of width `≤ rNeg` disjoint from `A`, `greedyClean` inserts terms
one by one into a bounded-extension buffer `active`, skipping any term already subsumed by a
previously recorded core `T ∈ blocked`, and collapsing any maximal violating core `T`
(`extSum p active T > thresh #T`) via `heavyTerms` (stopping immediately if `T = ∅` collapses).

Crucially, because each core `T` is collapsed at most once and insertion stops as soon as `T = ∅`
triggers, the resulting family `blocked` has extension-spread bounded solely in terms of `rPos`
and `thresh 0` — **completely independent of the input list length** (avoiding any `S²` factor in
the union bound over circuit gates).

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.CleanBatch`: record of one collapsed core/petal batch.
* `Cslib.Circuits.Boolean.RossmanClique.CleanBatch.GoodOn`: paired-Janson soundness and witness
  event for a single batch on `(G, E_X)`.
* `Cslib.Circuits.Boolean.RossmanClique.CleanBatch.Valid`: structural invariant for a single
  collapsed batch.
* `Cslib.Circuits.Boolean.RossmanClique.CleanState`, `CleanState.toPairDNF`: state of the greedy
  cleanup and its `PairDNF` view.
* `Cslib.Circuits.Boolean.RossmanClique.CleanInv`: structural invariant for `CleanState`.
* `Cslib.Circuits.Boolean.RossmanClique.greedyClean`: the deterministic one-by-one cleanup.
* `Cslib.Circuits.Boolean.RossmanClique.cleanSpreadBound`: explicit polynomial-in-`thresh 0`
  spread bound for `blocked.erase ∅`.

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.greedyClean_inv`: structural invariant for the output
  state (distinct collapsed cores, batch spread hypotheses, `neg` spread hierarchy, halting/clean
  termination).
* `Cslib.Circuits.Boolean.RossmanClique.greedyClean_isSpread`: `blocked.erase ∅` is
  `(p, cleanSpreadBound rPos (thresh 0 + 1))`-spread.
* `Cslib.Circuits.Boolean.RossmanClique.greedyClean_eval_sound`: soundness of `st.toPairDNF.eval`
  on `G ∪ E_X` whenever all batches are `GoodOn G E_X`.
* `Cslib.Circuits.Boolean.RossmanClique.greedyClean_smallOn`,
  `greedyClean_smallOn_or_singleton`: preservation of `PairDNF.SmallOn` (and its
  singleton-tolerant variant for `k ∈ {3, 4}`) on `G ∪ E_X`.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/

public section

namespace Cslib.Circuits.Boolean.RossmanClique

open Finset Cslib.BitString.Graph

variable {n : ℕ}

/-! ### Data structures -/

/-- Record of a single core-collapse batch inside `greedyClean`. -/
structure CleanBatch (n : ℕ) where
  /-- Collapsed core `T` (`#T < rPos`). -/
  core : Finset (Edge n)
  /-- Uniform cardinality `e` of the selected petals (`1 ≤ e ≤ rPos`). -/
  petalSize : ℕ
  /-- Distinct nonempty petals `P = A \ core` of size `petalSize`. -/
  petals : PosDNF n
  /-- Guarding positive DNF for each petal `P` (equal to `neg (core ∪ P)`). -/
  petalNeg : Finset (Edge n) → PosDNF n
  /-- Heavy negative terms `heavyTerms petals petalNeg τ`. -/
  heavy : PosDNF n
  /-- Full set `{A ∈ active | core ⊂ A}` removed from `active` in this collapse. -/
  removed : PosDNF n

/-- Good probabilistic event for a collapsed batch `b` evaluated on `G` and planted edge set
`E_X`: (1) if `heavy` fails on `G ∪ E_X`, some petal holds in `G` with its negative guard false on
`G ∪ E_X`; (2) some petal holds in `G`; (3) every heavy term `B₀` is witnessed by a petal in `G`. -/
@[expose] def CleanBatch.GoodOn (b : CleanBatch n) (G E_X : Finset (Edge n)) : Prop :=
  (¬b.heavy.eval (G ∪ E_X) → ∃ P ∈ b.petals, P ⊆ G ∧ ¬(b.petalNeg P).eval (G ∪ E_X)) ∧
  (∃ P ∈ b.petals, P ⊆ G) ∧
  (∀ B₀ ∈ b.heavy, ∃ P ∈ b.petals, B₀ ∈ b.petalNeg P ∧ P ⊆ G)

/-- Mutable state of `greedyClean`. -/
structure CleanState (n : ℕ) where
  /-- Currently active distinct nonempty positive sets. -/
  active : PosDNF n
  /-- All edge sets ever inserted into `active`, plus `∅` if `halted = true`. -/
  blocked : PosDNF n
  /-- Guarding positive DNF attached to each `T ∈ blocked`. -/
  neg : Finset (Edge n) → PosDNF n
  /-- Whether `∅` has been triggered (halting further insertions). -/
  halted : Bool
  /-- Collapsed batches, most recent first. -/
  batches : List (CleanBatch n)

/-- View the blocked family and attached negative guards of `st` as a `PairDNF`. -/
@[expose] def CleanState.toPairDNF (st : CleanState n) : PairDNF n :=
  ⟨st.blocked, st.neg⟩

/-- Initial empty state. -/
private def CleanState.empty : CleanState n :=
  ⟨∅, ∅, fun _ => ∅, false, []⟩

/-- Candidate violating cores strictly contained in some active element. -/
private noncomputable def violatingCores (p : ℝ) (thresh : ℕ → ℝ) (active : PosDNF n) :
    Finset (Finset (Edge n)) :=
  (active.biUnion Finset.powerset).filter fun T => thresh T.card < extSum p active T

/-- Choose a petal size `e ∈ {1, ..., rPos}` maximizing the weight of
`{A ∈ removed | #(A \ T) = e}`. -/
private theorem exists_petalSize_gt {p : ℝ} {rPos : ℕ} (hrPos : 1 ≤ rPos)
    {T : Finset (Edge n)} {rem : PosDNF n}
    (hrem : ∀ A ∈ rem, T ⊂ A ∧ A.card ≤ rPos) {M : ℝ} (hgt : M < extSum p rem T) :
    ∃ e ∈ Icc 1 rPos, M / (rPos : ℝ) <
      (((rem.filter fun A => (A \ T).card = e).image (· \ T)).card : ℝ) * p ^ e := by
  have hrf : rem.filter (T ⊂ ·) = rem := filter_eq_self.mpr fun A hA => (hrem A hA).1
  have hmaps : ∀ A ∈ rem, (A \ T).card ∈ Icc 1 rPos := by
    intro A hA
    rw [mem_Icc]
    exact ⟨card_pos.mpr (sdiff_nonempty.mpr (hrem A hA).1.not_subset),
      (card_le_card sdiff_subset).trans (hrem A hA).2⟩
  have hsum : extSum p rem T =
      ∑ e ∈ Icc 1 rPos,
        (((rem.filter fun A => (A \ T).card = e).image (· \ T)).card : ℝ) * p ^ e := by
    rw [extSum, hrf, ← sum_fiberwise_of_maps_to (g := fun A => (A \ T).card) hmaps]
    refine sum_congr rfl fun e _ => ?_
    have hinj :
        Set.InjOn (· \ T) (rem.filter fun A => (A \ T).card = e : Set (Finset (Edge n))) := by
      intro A₁ hA₁ A₂ hA₂ heq
      simp only [mem_coe, mem_filter] at hA₁ hA₂
      dsimp only at heq
      calc A₁ = (A₁ \ T) ∪ T := (sdiff_union_of_subset (hrem A₁ hA₁.1).1.subset).symm
        _ = (A₂ \ T) ∪ T := by rw [heq]
        _ = A₂ := sdiff_union_of_subset (hrem A₂ hA₂.1).1.subset
    rw [card_image_of_injOn hinj]
    calc ∑ A ∈ rem.filter (fun A => (A \ T).card = e), p ^ (A \ T).card
        = ∑ _A ∈ rem.filter (fun A => (A \ T).card = e), p ^ e :=
          sum_congr rfl fun A hA => by rw [(mem_filter.mp hA).2]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [hsum] at hgt
  by_contra! hall
  have hle : ∑ e ∈ Icc 1 rPos,
      (((rem.filter fun A => (A \ T).card = e).image (· \ T)).card : ℝ) * p ^ e ≤ M := by
    calc _ ≤ ∑ _e ∈ Icc 1 rPos, (M / (rPos : ℝ)) := sum_le_sum hall
      _ = (rPos : ℝ) * (M / (rPos : ℝ)) := by
            rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = M := by
            have hrp : (rPos : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hrp]
  linarith

/-- One collapse step choosing a maximum-cardinality violating core `T` (if any). -/
private noncomputable def collapseOne (p τ : ℝ) (rPos : ℕ) (thresh : ℕ → ℝ) (st : CleanState n) :
    CleanState n :=
  if st.halted then st
  else
    let cands := violatingCores p thresh st.active
    if hc : cands.Nonempty then
      let T := Classical.choose (cands.exists_max_image Finset.card hc)
      let rem := st.active.filter (T ⊂ ·)
      let e := open scoped Classical in
        if he : ∃ e ∈ Icc 1 rPos,
            thresh T.card / (rPos : ℝ) <
              (((rem.filter fun A => (A \ T).card = e).image (· \ T)).card : ℝ) * p ^ e then
          Classical.choose he
        else 1
      let petals := (rem.filter fun A => (A \ T).card = e).image (· \ T)
      let petalNeg : Finset (Edge n) → PosDNF n := fun P => st.neg (T ∪ P)
      let H := heavyTerms petals petalNeg τ
      let batch : CleanBatch n := ⟨T, e, petals, petalNeg, H, rem⟩
      let active' := st.active \ rem
      let neg' := Function.update st.neg T H
      if T = ∅ then
        ⟨active', insert ∅ st.blocked, neg', true, batch :: st.batches⟩
      else
        ⟨insert T active', insert T st.blocked, neg', false, batch :: st.batches⟩
    else st

/-- Run `collapseOne` for `fuel` iterations. -/
private noncomputable def collapseLoop (p τ : ℝ) (rPos : ℕ) (thresh : ℕ → ℝ) :
    ℕ → CleanState n → CleanState n
  | 0, st => st
  | fuel + 1, st => collapseLoop p τ rPos thresh fuel (collapseOne p τ rPos thresh st)

/-- Insert one `PairTerm` if not halted and not subsumed by any element of `blocked`, then
restore the threshold bound via `collapseLoop`. -/
private noncomputable def insertOne (p τ : ℝ) (rPos : ℕ) (thresh : ℕ → ℝ) (fuel : ℕ)
    (st : CleanState n) (item : PairTerm n) : CleanState n :=
  if st.halted then st
  else if ∃ T ∈ st.blocked, T ⊆ item.pos then st
  else
    let st₁ : CleanState n :=
      ⟨insert item.pos st.active, insert item.pos st.blocked,
       Function.update st.neg item.pos item.neg, false, st.batches⟩
    collapseLoop p τ rPos thresh fuel st₁

/-- Sort items by nondecreasing positive-term cardinality so newly inserted sets are never strict
subsets of existing active sets. -/
private def sortByCard (items : List (PairTerm n)) : List (PairTerm n) :=
  items.mergeSort fun a b => decide (a.pos.card ≤ b.pos.card)

/-- Greedy one-by-one paired-DNF cleanup over a list of `PairTerm`s inside ambient edge set
`V`, processing items in order of nondecreasing `pos.card`. -/
noncomputable def greedyClean (V : Finset (Edge n)) (p τ : ℝ) (rPos : ℕ) (thresh : ℕ → ℝ)
    (items : List (PairTerm n)) : CleanState n :=
  (sortByCard items).foldl (insertOne p τ rPos thresh (2 ^ V.card + 1)) CleanState.empty

/-! ### Invariant and structural lemmas -/

/-- Structural invariant for a single `CleanBatch`. -/
structure CleanBatch.Valid (V : Finset (Edge n)) (p γ τ : ℝ) (rPos rNeg : ℕ) (thresh : ℕ → ℝ)
    (b : CleanBatch n) : Prop where
  core_sub : b.core ⊆ V
  core_card_lt : b.core.card < rPos
  petalSize_pos : 1 ≤ b.petalSize
  petalSize_le : b.petalSize ≤ rPos
  removed_props : ∀ A ∈ b.removed, b.core ⊂ A ∧ A.card ≤ rPos ∧ A ⊆ V
  extSum_removed_core_le : extSum p b.removed b.core ≤ thresh b.core.card + 1
  extSum_removed_gt_le : ∀ S : Finset (Edge n), b.core.card < S.card →
    extSum p b.removed S ≤ thresh S.card
  petals_weight_gt : thresh b.core.card / (rPos : ℝ) < (b.petals.card : ℝ) * p ^ b.petalSize
  petals_lo_spread : ∀ S : Finset (Edge n), S.Nonempty →
    extSum p b.petals S ≤ thresh (b.core.card + 1)
  petals_props : ∀ P ∈ b.petals, P.card = b.petalSize ∧ P ⊆ V ∧ Disjoint P b.core ∧
    b.core ∪ P ∈ b.removed ∧
    (b.petalNeg P).BoundedIn V rNeg ∧
    IsSpread p (γ * τ⁻¹ ^ (rPos - (b.core.card + 1))) (b.petalNeg P) ∧
    ∀ B₀ ∈ b.petalNeg P, Disjoint B₀ (b.core ∪ P)
  heavy_eq : b.heavy = heavyTerms b.petals b.petalNeg τ

/-- Full structural invariant for `CleanState`, parameterized by `slack : ℝ` (`0` between
insertions, `1` during `collapseLoop`). -/
structure CleanInv (V : Finset (Edge n)) (p γ τ : ℝ) (rPos rNeg : ℕ) (thresh : ℕ → ℝ)
    (items : List (PairTerm n)) (slack : ℝ) (st : CleanState n) : Prop where
  active_sub_blocked : st.active ⊆ st.blocked
  active_nonempty : ∀ A ∈ st.active, A.Nonempty
  blocked_sub : ∀ T ∈ st.blocked, T.card ≤ rPos ∧ T ⊆ V
  no_strict_blocked_active : ∀ T ∈ st.blocked, ∀ A ∈ st.active, ¬(T ⊂ A)
  halted_iff : st.halted = true ↔ (∅ : Finset (Edge n)) ∈ st.blocked
  extSum_active_le : st.halted = false → ∀ S : Finset (Edge n),
    extSum p st.active S ≤ thresh S.card + slack
  extSum_active_le_one : ∀ S : Finset (Edge n), extSum p st.active S ≤ thresh S.card + 1
  neg_props : ∀ T ∈ st.blocked,
    (st.neg T).BoundedIn V rNeg ∧
    IsSpread p (γ * τ⁻¹ ^ (rPos - T.card)) (st.neg T) ∧
    ∀ B₀ ∈ st.neg T, Disjoint B₀ T
  batches_nodup : (st.batches.map CleanBatch.core).Nodup
  batches_valid : ∀ b ∈ st.batches,
    b.core ∈ st.blocked ∧ b.removed ⊆ st.blocked ∧
    (∀ P ∈ b.petals, b.petalNeg P = st.neg (b.core ∪ P)) ∧
    b.heavy = st.neg b.core ∧
    b.Valid V p γ τ rPos rNeg thresh
  accounted : ∀ A ∈ st.blocked, A.Nonempty →
    A ∈ st.active ∨ ∃ b ∈ st.batches, A ∈ b.removed
  origin : ∀ T ∈ st.blocked,
    (⟨T, st.neg T⟩ : PairTerm n) ∈ items ∨ ∃ b ∈ st.batches, b.core = T
  batches_ordered : ∀ (b : CleanBatch n) (rest : List (CleanBatch n)),
    (b :: rest).IsSuffix st.batches →
    ∀ P ∈ b.petals, (⟨b.core ∪ P, b.petalNeg P⟩ : PairTerm n) ∈ items ∨
      ∃ b' ∈ rest, b'.core = b.core ∪ P
  covered : st.halted = false → ∀ item ∈ items, ∃ T ∈ st.blocked, T ⊆ item.pos
  card_le_of_mem_active : ∀ A ∈ st.active, ∀ m : ℕ, (∀ x ∈ items, x.pos.card ≤ m) → A.card ≤ m

/-- Removing `rem = active.filter (T ⊂ ·)` and inserting `T` does not increase `extSum` at any
set `S`, provided `1 ≤ thresh T.card < extSum p active T`. -/
private theorem extSum_collapse_le {p : ℝ} (hp0 : 0 ≤ p) {active : PosDNF n}
    {T : Finset (Edge n)} (hgt : 1 ≤ extSum p active T) (S : Finset (Edge n)) :
    extSum p (insert T (active \ active.filter (T ⊂ ·))) S ≤ extSum p active S := by
  set rem := active.filter (T ⊂ ·)
  have hdisj : Disjoint (active \ rem) rem := disjoint_sdiff_self_left
  have hunion : (active \ rem) ∪ rem = active := sdiff_union_of_subset (filter_subset _ _)
  have hdecomp : extSum p active S = extSum p (active \ rem) S + extSum p rem S := by
    unfold extSum
    conv_lhs => rw [← hunion, filter_union]
    exact sum_union (disjoint_filter_filter hdisj)
  by_cases hST : S ⊂ T
  · have hins : extSum p (insert T (active \ rem)) S ≤
        p ^ (T \ S).card + extSum p (active \ rem) S := by
      unfold extSum
      simp only [filter_insert, hST, ↓reduceIte]
      by_cases hm : T ∈ (active \ rem).filter (S ⊂ ·)
      · rw [insert_eq_of_mem hm]; linarith [pow_nonneg hp0 (T \ S).card]
      · rw [sum_insert hm]
    have hrem_ge : p ^ (T \ S).card ≤ extSum p rem S := by
      have hflt : rem.filter (S ⊂ ·) = rem := by
        rw [filter_eq_self]
        intro A hA
        exact hST.trans (mem_filter.mp hA).2
      rw [extSum, hflt]
      have hrew : ∀ A ∈ rem, p ^ (A \ S).card = p ^ (T \ S).card * p ^ (A \ T).card := by
        intro A hA
        have hTA : T ⊂ A := (mem_filter.mp hA).2
        have hsp : A \ S = (T \ S) ∪ (A \ T) := by
          ext x; simp only [mem_sdiff, mem_union]
          have := fun (h : x ∈ S) => hST.subset h
          have := fun (h : x ∈ T) => hTA.subset h
          tauto
        have hd : Disjoint (T \ S) (A \ T) := by
          rw [disjoint_left]; intro x h1 h2
          simp only [mem_sdiff] at h1 h2
          exact h2.2 h1.1
        rw [hsp, card_union_of_disjoint hd, pow_add]
      rw [sum_congr rfl hrew, ← mul_sum]
      calc p ^ (T \ S).card = p ^ (T \ S).card * 1 := (mul_one _).symm
        _ ≤ p ^ (T \ S).card * ∑ A ∈ rem, p ^ (A \ T).card :=
            mul_le_mul_of_nonneg_left hgt (pow_nonneg hp0 _)
    linarith
  · have hins : extSum p (insert T (active \ rem)) S = extSum p (active \ rem) S := by
      unfold extSum
      simp only [filter_insert, hST, ↓reduceIte]
    rw [hins, hdecomp]
    linarith [extSum_nonneg hp0 rem S]

/-- Lower-extension bound on the petals extracted around a maximal violating core `T`. -/
private theorem collapseOne_petals_lo {p : ℝ} {thresh : ℕ → ℝ} (hp0 : 0 ≤ p)
    (hth_anti : Antitone thresh) (hth_nn : ∀ t, 0 ≤ thresh t)
    {T : Finset (Edge n)} {rem petals : PosDNF n}
    (hmax_S : ∀ S : Finset (Edge n), T.card < S.card → extSum p rem S ≤ thresh S.card)
    (hpetals_prop : ∀ P ∈ petals, Disjoint P T ∧ T ∪ P ∈ rem) :
    ∀ S : Finset (Edge n), S.Nonempty → extSum p petals S ≤ thresh (T.card + 1) := by
  intro S hSn
  by_cases hST : Disjoint S T
  · have hTS_gt : T.card < (T ∪ S).card := by
      rw [card_union_of_disjoint hST.symm]
      have := card_pos.mpr hSn
      omega
    have hle1 : extSum p petals S ≤ extSum p rem (T ∪ S) := by
      unfold extSum
      have hinj : Set.InjOn (T ∪ ·) (petals.filter (S ⊂ ·) : Set (Finset (Edge n))) := by
        intro P₁ hP₁ P₂ hP₂ heq
        have hd₁ := (hpetals_prop P₁ (mem_filter.mp hP₁).1).1
        have hd₂ := (hpetals_prop P₂ (mem_filter.mp hP₂).1).1
        have := congrArg (· \ T) heq
        simpa [union_sdiff_cancel_left hd₁.symm, union_sdiff_cancel_left hd₂.symm] using this
      have hsub : (petals.filter (S ⊂ ·)).image (T ∪ ·) ⊆ rem.filter ((T ∪ S) ⊂ ·) := by
        intro A hA
        obtain ⟨P, hP, rfl⟩ := mem_image.mp hA
        simp only [mem_filter] at hP ⊢
        have hPp := hpetals_prop P hP.1
        refine ⟨hPp.2, Finset.ssubset_iff_subset_ne.mpr
          ⟨union_subset_union Subset.rfl hP.2.subset, ?_⟩⟩
        intro heq
        have := congrArg (· \ T) heq
        rw [union_sdiff_cancel_left hST.symm, union_sdiff_cancel_left hPp.1.symm] at this
        exact hP.2.ne this
      calc ∑ P ∈ petals.filter (S ⊂ ·), p ^ (P \ S).card
          = ∑ P ∈ petals.filter (S ⊂ ·), p ^ ((T ∪ P) \ (T ∪ S)).card := by
              refine sum_congr rfl fun P hP => ?_
              have hdP := (hpetals_prop P (mem_filter.mp hP).1).1
              congr 2
              ext x
              simp only [mem_sdiff, mem_union]
              have := fun (h : x ∈ P) => disjoint_left.mp hdP h
              tauto
        _ = ∑ A ∈ (petals.filter (S ⊂ ·)).image (T ∪ ·), p ^ (A \ (T ∪ S)).card :=
              (sum_image (f := fun A => p ^ (A \ (T ∪ S)).card) hinj).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hp0 _
    exact (hle1.trans (hmax_S (T ∪ S) hTS_gt)).trans (hth_anti hTS_gt)
  · have hemp : petals.filter (S ⊂ ·) = ∅ := by
      rw [filter_eq_empty_iff]
      intro P hP hSP
      exact hST (disjoint_of_subset_left hSP.subset (hpetals_prop P hP).1)
    rw [extSum, hemp, sum_empty]
    exact hth_nn (T.card + 1)

/-- Shared batch/neg/origin/ordering fields updated by a single `collapseOne` step. -/
private theorem collapseOne_common_fields {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    {st : CleanState n} (hinv : CleanInv V p γ τ rPos rNeg thresh items 1 st)
    {T : Finset (Edge n)} {e : ℕ} {rem petals H : PosDNF n}
    (hT_not_blk : T ∉ st.blocked)
    (hrem_def : rem = st.active.filter (T ⊂ ·))
    (hH_props : H.BoundedIn V rNeg ∧ IsSpread p (γ * τ⁻¹ ^ (rPos - T.card)) H ∧
      ∀ B₀ ∈ H, Disjoint B₀ T)
    (hbatch_valid : (⟨T, e, petals, fun P => st.neg (T ∪ P), H, rem⟩ : CleanBatch n).Valid
      V p γ τ rPos rNeg thresh)
    (hpetals_rem : ∀ P ∈ petals, T ∪ P ∈ rem) :
    let batch : CleanBatch n := ⟨T, e, petals, fun P => st.neg (T ∪ P), H, rem⟩
    (∀ X ∈ insert T st.blocked,
      (Function.update st.neg T H X).BoundedIn V rNeg ∧
      IsSpread p (γ * τ⁻¹ ^ (rPos - X.card)) (Function.update st.neg T H X) ∧
      ∀ B₀ ∈ Function.update st.neg T H X, Disjoint B₀ X) ∧
    ((batch :: st.batches).map CleanBatch.core).Nodup ∧
    (∀ b ∈ batch :: st.batches,
      b.core ∈ insert T st.blocked ∧ b.removed ⊆ insert T st.blocked ∧
      (∀ P ∈ b.petals, b.petalNeg P = Function.update st.neg T H (b.core ∪ P)) ∧
      b.heavy = Function.update st.neg T H b.core ∧
      b.Valid V p γ τ rPos rNeg thresh) ∧
    (∀ X ∈ insert T st.blocked,
      (⟨X, Function.update st.neg T H X⟩ : PairTerm n) ∈ items ∨
        ∃ b ∈ batch :: st.batches, b.core = X) ∧
    (∀ (b : CleanBatch n) (rest : List (CleanBatch n)),
      (b :: rest).IsSuffix (batch :: st.batches) →
      ∀ P ∈ b.petals, (⟨b.core ∪ P, b.petalNeg P⟩ : PairTerm n) ∈ items ∨
        ∃ b' ∈ rest, b'.core = b.core ∪ P) := by
  intro batch
  have hupd_eq : ∀ X ∈ st.blocked, Function.update st.neg T H X = st.neg X := fun X hX =>
    Function.update_of_ne (fun h => hT_not_blk (by rw [← h]; exact hX)) _ _
  have hT_nodup : T ∉ st.batches.map CleanBatch.core := by
    intro hm
    obtain ⟨b, hb, hbc⟩ := List.mem_map.mp hm
    exact hT_not_blk (hbc ▸ (hinv.batches_valid b hb).1)
  have hrem_sub_blk : rem ⊆ st.blocked :=
    hrem_def ▸ (filter_subset _ _).trans hinv.active_sub_blocked
  refine ⟨fun X hX => ?_, List.nodup_cons.mpr ⟨hT_nodup, hinv.batches_nodup⟩,
    fun b hb => ?_, fun X hX => ?_, fun b rest hsuf P hP => ?_⟩
  · rcases mem_insert.mp hX with rfl | hX'
    · simpa only [Function.update_self] using hH_props
    · rw [hupd_eq X hX']
      exact hinv.neg_props X hX'
  · rcases List.mem_cons.mp hb with rfl | hb'
    · refine ⟨mem_insert_self _ _, hrem_sub_blk.trans (subset_insert _ _),
        fun P hP => (hupd_eq _ (hrem_sub_blk (hpetals_rem P hP))).symm,
        by simp [batch], hbatch_valid⟩
    · have hv := hinv.batches_valid b hb'
      refine ⟨mem_insert_of_mem hv.1, hv.2.1.trans (subset_insert _ _),
        fun P hP => by
          rw [hv.2.2.1 P hP]
          exact (hupd_eq _ (hv.2.1 (hv.2.2.2.2.petals_props P hP).2.2.2.1)).symm,
        by rw [hv.2.2.2.1, hupd_eq _ hv.1], hv.2.2.2.2⟩
  · rcases mem_insert.mp hX with rfl | hX'
    · exact Or.inr ⟨batch, List.mem_cons_self, rfl⟩
    · rw [hupd_eq X hX']
      exact (hinv.origin X hX').imp id fun ⟨b, hb, hbc⟩ => ⟨b, List.mem_cons_of_mem _ hb, hbc⟩
  · obtain ⟨l, hl⟩ := hsuf
    cases l with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hl
      rcases hl with ⟨rfl, rfl⟩
      exact hinv.origin (T ∪ P) (hrem_sub_blk (hpetals_rem P hP))
    | cons a l' =>
      simp only [List.cons_append, List.cons.injEq] at hl
      exact hinv.batches_ordered b rest ⟨l', hl.2⟩ P hP

/-- Invariant preservation for a `collapseOne` step once the new batch is validated. -/
private theorem collapseOne_preserve_inv {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    {st : CleanState n} (hinv : CleanInv V p γ τ rPos rNeg thresh items 1 st)
    (hhaltf : st.halted = false)
    {T A₀ : Finset (Edge n)} {e : ℕ} {rem petals H : PosDNF n}
    (hA₀_act : A₀ ∈ st.active) (hTA₀ : T ⊂ A₀)
    (hT_lt : T.card < rPos) (hT_V : T ⊆ V) (hT_not_blk : T ∉ st.blocked)
    (hrem_def : rem = st.active.filter (T ⊂ ·))
    (hT_gt : thresh T.card < extSum p st.active T)
    (hH_props : H.BoundedIn V rNeg ∧ IsSpread p (γ * τ⁻¹ ^ (rPos - T.card)) H ∧
      ∀ B₀ ∈ H, Disjoint B₀ T)
    (hbatch_valid : (⟨T, e, petals, fun P => st.neg (T ∪ P), H, rem⟩ : CleanBatch n).Valid
      V p γ τ rPos rNeg thresh)
    (hpetals_rem : ∀ P ∈ petals, T ∪ P ∈ rem) :
    CleanInv V p γ τ rPos rNeg thresh items 1
      (if T = ∅ then
        ⟨st.active \ rem, insert ∅ st.blocked, Function.update st.neg T H, true,
          ⟨T, e, petals, fun P => st.neg (T ∪ P), H, rem⟩ :: st.batches⟩
      else
        ⟨insert T (st.active \ rem), insert T st.blocked, Function.update st.neg T H, false,
          ⟨T, e, petals, fun P => st.neg (T ∪ P), H, rem⟩ :: st.batches⟩) := by
  set batch : CleanBatch n := ⟨T, e, petals, fun P => st.neg (T ∪ P), H, rem⟩
  obtain ⟨hneg_new, hnodup_new, hbatches_valid_new, horigin_new, hord_new⟩ :=
    collapseOne_common_fields hinv hT_not_blk hrem_def hH_props hbatch_valid hpetals_rem
  split_ifs with hT0
  · rw [← hT0]
    refine ⟨sdiff_subset.trans (hinv.active_sub_blocked.trans (subset_insert _ _)),
      fun A hA => hinv.active_nonempty A (mem_sdiff.mp hA).1,
      fun X hX => by
        rcases mem_insert.mp hX with rfl | hX'
        · rw [hT0]; exact ⟨by simp, empty_subset _⟩
        · exact hinv.blocked_sub X hX',
      fun X hX A hA hXA => by
        simp only [mem_sdiff, hrem_def, mem_filter] at hA
        rcases mem_insert.mp hX with rfl | hX'
        · exact hA.2 ⟨hA.1, hXA⟩
        · exact hinv.no_strict_blocked_active X hX' A hA.1 hXA,
      by simp [hT0], fun hf => by simp at hf,
      fun S => (extSum_mono_left hp0 sdiff_subset S).trans (hinv.extSum_active_le_one S),
      hneg_new, hnodup_new, hbatches_valid_new,
      fun A hA hAne => by
        rcases mem_insert.mp hA with rfl | hA'
        · exact absurd (hT0 ▸ hAne) (by simp)
        · rcases hinv.accounted A hA' hAne with hact | ⟨b, hb, hAb⟩
          · by_cases hm : A ∈ rem
            · exact Or.inr ⟨batch, List.mem_cons_self, hm⟩
            · exact Or.inl (mem_sdiff.mpr ⟨hact, hm⟩)
          · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hAb⟩,
      horigin_new, hord_new, fun hf => by simp at hf,
      fun A hA m hm => hinv.card_le_of_mem_active A (mem_sdiff.mp hA).1 m hm⟩
  · refine ⟨insert_subset_insert T (sdiff_subset.trans hinv.active_sub_blocked),
      fun A hA => by
        rcases mem_insert.mp hA with rfl | hA'
        · exact ne_empty_iff_nonempty.mp hT0
        · exact hinv.active_nonempty A (mem_sdiff.mp hA').1,
      fun X hX => by
        rcases mem_insert.mp hX with rfl | hX'
        · exact ⟨hT_lt.le, hT_V⟩
        · exact hinv.blocked_sub X hX',
      fun X hX A hA hXA => by
        rcases mem_insert.mp hX with rfl | hX'
        · rcases mem_insert.mp hA with rfl | hA'
          · exact hXA.ne rfl
          · simp only [mem_sdiff, hrem_def, mem_filter] at hA'
            exact hA'.2 ⟨hA'.1, hXA⟩
        · rcases mem_insert.mp hA with rfl | hA'
          · exact hinv.no_strict_blocked_active X hX' A₀ hA₀_act (hXA.trans hTA₀)
          · exact hinv.no_strict_blocked_active X hX' A (mem_sdiff.mp hA').1 hXA,
      by
        simp only [Bool.false_eq_true, mem_insert, eq_comm (a := (∅ : Finset (Edge n))), hT0,
          false_or]
        exact (hinv.halted_iff.symm.trans (by simp [hhaltf])).symm,
      fun _ S => (hrem_def ▸ extSum_collapse_le hp0 (by linarith [hth_one T.card hT_lt]) S).trans
        (hinv.extSum_active_le hhaltf S),
      fun S => (hrem_def ▸ extSum_collapse_le hp0 (by linarith [hth_one T.card hT_lt]) S).trans
        (hinv.extSum_active_le_one S),
      hneg_new, hnodup_new, hbatches_valid_new,
      fun A hA hAne => by
        rcases mem_insert.mp hA with rfl | hA'
        · exact Or.inl (mem_insert_self _ _)
        · rcases hinv.accounted A hA' hAne with hact | ⟨b, hb, hAb⟩
          · by_cases hm : A ∈ rem
            · exact Or.inr ⟨batch, List.mem_cons_self, hm⟩
            · exact Or.inl (mem_insert_of_mem (mem_sdiff.mpr ⟨hact, hm⟩))
          · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hAb⟩,
      horigin_new, hord_new,
      fun _ item hitem => by
        obtain ⟨X, hX, hXi⟩ := hinv.covered hhaltf item hitem
        exact ⟨X, mem_insert_of_mem hX, hXi⟩,
      fun A hA m hm => by
        rcases mem_insert.mp hA with rfl | hA'
        · exact (card_lt_card hTA₀).le.trans (hinv.card_le_of_mem_active A₀ hA₀_act m hm)
        · exact hinv.card_le_of_mem_active A (mem_sdiff.mp hA').1 m hm⟩

/-- Validate the heavy negative terms and `CleanBatch.Valid` for a `collapseOne` step. -/
private theorem collapseOne_batch_valid {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {st : CleanState n} (hinv : CleanInv V p γ τ rPos rNeg thresh items 1 st)
    (hhaltf : st.halted = false)
    {T : Finset (Edge n)} {e : ℕ} {rem petals : PosDNF n}
    (hT_lt : T.card < rPos) (hT_V : T ⊆ V)
    (hrem_def : rem = st.active.filter (T ⊂ ·))
    (hrem_props : ∀ A ∈ rem, T ⊂ A ∧ A.card ≤ rPos)
    (hrem_ext_eq : extSum p rem T = extSum p st.active T)
    (he_mem : e ∈ Icc 1 rPos)
    (he_gt : thresh T.card / (rPos : ℝ) <
      (((rem.filter fun A => (A \ T).card = e).image (· \ T)).card : ℝ) * p ^ e)
    (hpetals_def : petals = (rem.filter fun A => (A \ T).card = e).image (· \ T))
    (hmax_S : ∀ S : Finset (Edge n), T.card < S.card → extSum p rem S ≤ thresh S.card)
    (hpetals_prop : ∀ P ∈ petals, P.card = e ∧ P ⊆ V ∧ Disjoint P T ∧ T ∪ P ∈ rem)
    (hpetals_lo : ∀ S : Finset (Edge n), S.Nonempty → extSum p petals S ≤ thresh (T.card + 1)) :
    let petalNeg : Finset (Edge n) → PosDNF n := fun P => st.neg (T ∪ P)
    let H := heavyTerms petals petalNeg τ
    (H.BoundedIn V rNeg ∧ IsSpread p (γ * τ⁻¹ ^ (rPos - T.card)) H ∧
      ∀ B₀ ∈ H, Disjoint B₀ T) ∧
    (⟨T, e, petals, petalNeg, H, rem⟩ : CleanBatch n).Valid V p γ τ rPos rNeg thresh := by
  intro petalNeg H
  have hτinv_ge : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ0).mpr hτ1
  have hpetalNeg_props : ∀ P ∈ petals,
      (petalNeg P).BoundedIn V rNeg ∧
      IsSpread p (γ * τ⁻¹ ^ (rPos - (T.card + 1))) (petalNeg P) ∧
      ∀ B₀ ∈ petalNeg P, Disjoint B₀ (T ∪ P) := by
    intro P hP
    have hTP_rem := (hpetals_prop P hP).2.2.2
    have hnp := hinv.neg_props (T ∪ P)
      (hinv.active_sub_blocked (mem_filter.mp (hrem_def ▸ hTP_rem)).1)
    refine ⟨hnp.1, hnp.2.1.mono_gamma ?_, hnp.2.2⟩
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hτinv_ge ?_) hγ0
    have := card_lt_card (mem_filter.mp (hrem_def ▸ hTP_rem)).2
    omega
  have hH_props : H.BoundedIn V rNeg ∧ IsSpread p (γ * τ⁻¹ ^ (rPos - T.card)) H ∧
      ∀ B₀ ∈ H, Disjoint B₀ T := by
    refine ⟨fun B₀ hB₀ => ?_, ?_, fun B₀ hB₀ => ?_⟩
    · obtain ⟨P, hP, hB₀P⟩ := mem_biUnion.mp (mem_filter.mp hB₀).1
      exact (hpetalNeg_props P hP).1 B₀ hB₀P
    · refine (isSpread_heavyTerms hp0 (by positivity) hτ0
        fun P hP => (hpetalNeg_props P hP).2.1).mono_gamma (le_of_eq ?_)
      rw [show rPos - T.card = (rPos - (T.card + 1)) + 1 by omega, pow_succ, div_eq_mul_inv]
      ring
    · obtain ⟨P, hP, hB₀P⟩ := mem_biUnion.mp (mem_filter.mp hB₀).1
      exact disjoint_of_subset_right subset_union_left ((hpetalNeg_props P hP).2.2 B₀ hB₀P)
  refine ⟨hH_props,
    ⟨hT_V, hT_lt, (mem_Icc.mp he_mem).1, (mem_Icc.mp he_mem).2,
      fun A hA => ⟨(hrem_props A hA).1, (hrem_props A hA).2,
        (hinv.blocked_sub A (hinv.active_sub_blocked (mem_filter.mp (hrem_def ▸ hA)).1)).2⟩,
      hrem_ext_eq ▸ hinv.extSum_active_le hhaltf T, hmax_S, hpetals_def ▸ he_gt, hpetals_lo,
      fun P hP =>
        ⟨(hpetals_prop P hP).1, (hpetals_prop P hP).2.1, (hpetals_prop P hP).2.2.1,
         (hpetals_prop P hP).2.2.2, (hpetalNeg_props P hP).1, (hpetalNeg_props P hP).2.1,
         (hpetalNeg_props P hP).2.2⟩, rfl⟩⟩

/-- One step of `collapseOne` preserves `CleanInv ... 1` and strictly grows `blocked` when
`halted = false` and `violatingCores` is nonempty. -/
private theorem collapseOne_step {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t)
    {st : CleanState n} (hinv : CleanInv V p γ τ rPos rNeg thresh items 1 st) :
    CleanInv V p γ τ rPos rNeg thresh items 1 (collapseOne p τ rPos thresh st) ∧
      (st.halted = false → (violatingCores p thresh st.active).Nonempty →
        st.blocked.card < (collapseOne p τ rPos thresh st).blocked.card) := by
  by_cases hhalt : st.halted = true
  · simp only [collapseOne, hhalt, ↓reduceIte]
    exact ⟨hinv, fun hf => by cases hf⟩
  · have hhaltf : st.halted = false := Bool.eq_false_iff.mpr hhalt
    by_cases hc : (violatingCores p thresh st.active).Nonempty
    · set cands := violatingCores p thresh st.active
      have hspec := Classical.choose_spec (cands.exists_max_image Finset.card hc)
      set T := Classical.choose (cands.exists_max_image Finset.card hc)
      have hT_gt : thresh T.card < extSum p st.active T := (mem_filter.mp hspec.1).2
      set rem := st.active.filter (T ⊂ ·)
      have hrem_ne : rem.Nonempty := by
        by_contra hemp
        have hzero : extSum p st.active T = 0 := by
          simp [extSum, rem, not_nonempty_iff_eq_empty.mp hemp]
        linarith [hth_nn T.card]
      obtain ⟨A₀, hA₀⟩ := hrem_ne
      have hA₀_act : A₀ ∈ st.active := (mem_filter.mp hA₀).1
      have hTA₀ : T ⊂ A₀ := (mem_filter.mp hA₀).2
      have hA₀_sub := hinv.blocked_sub A₀ (hinv.active_sub_blocked hA₀_act)
      have hT_lt : T.card < rPos := lt_of_lt_of_le (card_lt_card hTA₀) hA₀_sub.1
      have hT_V : T ⊆ V := hTA₀.subset.trans hA₀_sub.2
      have hT_not_blk : T ∉ st.blocked := fun hTb =>
        hinv.no_strict_blocked_active T hTb A₀ hA₀_act hTA₀
      have hrem_props : ∀ A ∈ rem, T ⊂ A ∧ A.card ≤ rPos := fun A hA =>
        ⟨(mem_filter.mp hA).2,
          (hinv.blocked_sub A (hinv.active_sub_blocked (mem_filter.mp hA).1)).1⟩
      have hrem_ext_eq : extSum p rem T = extSum p st.active T := by
        unfold extSum
        congr 1
        ext A
        simp [rem]
      have hex_e := exists_petalSize_gt hrPos hrem_props (hrem_ext_eq ▸ hT_gt)
      set e := Classical.choose hex_e
      have he_spec := Classical.choose_spec hex_e
      set petals := (rem.filter fun A => (A \ T).card = e).image (· \ T)
      set petalNeg : Finset (Edge n) → PosDNF n := fun P => st.neg (T ∪ P)
      set H := heavyTerms petals petalNeg τ
      have hmax_S : ∀ S : Finset (Edge n), T.card < S.card → extSum p rem S ≤ thresh S.card := by
        intro S hS
        by_cases hSm : S ∈ st.active.biUnion Finset.powerset
        · by_contra! hgt
          have hSc : S ∈ cands := mem_filter.mpr ⟨hSm,
            hgt.trans_le (extSum_mono_left hp0 (filter_subset _ _) S)⟩
          have := hspec.2 S hSc
          omega
        · have hemp : rem.filter (S ⊂ ·) = ∅ := by
            rw [filter_eq_empty_iff]
            intro A hA hSA
            exact hSm (mem_biUnion.mpr ⟨A, (mem_filter.mp hA).1, mem_powerset.mpr hSA.subset⟩)
          have h0 : extSum p rem S = 0 := by simp [extSum, hemp]
          linarith [hth_nn S.card]
      have hpetals_prop : ∀ P ∈ petals, P.card = e ∧ P ⊆ V ∧ Disjoint P T ∧ T ∪ P ∈ rem := by
        intro P hP
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hP
        simp only [mem_filter] at hA
        have hTA : T ⊂ A := (mem_filter.mp hA.1).2
        have hAV : A ⊆ V := (hinv.blocked_sub A
          (hinv.active_sub_blocked (mem_filter.mp hA.1).1)).2
        exact ⟨hA.2, sdiff_subset.trans hAV, disjoint_sdiff_self_left,
          by rw [union_sdiff_of_subset hTA.subset]; exact hA.1⟩
      have hpetals_lo := collapseOne_petals_lo hp0 hth_anti hth_nn hmax_S
        fun P hP => ⟨(hpetals_prop P hP).2.2.1, (hpetals_prop P hP).2.2.2⟩
      obtain ⟨hH_props, hbatch_valid⟩ := collapseOne_batch_valid hp0 hγ0 hτ0 hτ1 hinv hhaltf
        hT_lt hT_V rfl hrem_props hrem_ext_eq he_spec.1 he_spec.2 rfl hmax_S hpetals_prop
        hpetals_lo
      have hcol_eq : collapseOne p τ rPos thresh st =
          if T = ∅ then
            ⟨st.active \ rem, insert ∅ st.blocked, Function.update st.neg T H, true,
              ⟨T, e, petals, petalNeg, H, rem⟩ :: st.batches⟩
          else
            ⟨insert T (st.active \ rem), insert T st.blocked, Function.update st.neg T H, false,
              ⟨T, e, petals, petalNeg, H, rem⟩ :: st.batches⟩ := by
        simp only [collapseOne, hhaltf, Bool.false_eq_true, ↓reduceIte, hc, ↓reduceDIte, hex_e,
          cands, T, rem, e, petals, petalNeg, H]
      rw [hcol_eq]
      refine ⟨collapseOne_preserve_inv hp0 hth_one hinv hhaltf hA₀_act hTA₀ hT_lt hT_V hT_not_blk
        rfl hT_gt hH_props hbatch_valid fun P hP => (hpetals_prop P hP).2.2.2, fun _ _ => ?_⟩
      have hcard_lt : st.blocked.card < (insert T st.blocked).card := by
        rw [card_insert_of_notMem hT_not_blk]
        omega
      split_ifs with hT0
      · rwa [← hT0]
      · exact hcard_lt
    · simp only [collapseOne, hhaltf, Bool.false_eq_true, ↓reduceIte, hc, ↓reduceDIte]
      exact ⟨hinv, fun _ hne => False.elim hne⟩

/-- Relax slack `0` to slack `1` inside `CleanInv`. -/
private theorem collapseLoop_correct {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) :
    ∀ (fuel : ℕ) (st : CleanState n),
      CleanInv V p γ τ rPos rNeg thresh items 1 st →
      2 ^ V.card - st.blocked.card < fuel →
      CleanInv V p γ τ rPos rNeg thresh items 0 (collapseLoop p τ rPos thresh fuel st) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; omega
  | succ fuel ih =>
    intro st hinv hfuel
    unfold collapseLoop
    by_cases hdone : st.halted = true ∨ ¬(violatingCores p thresh st.active).Nonempty
    · have hfix : collapseOne p τ rPos thresh st = st := by
        unfold collapseOne
        rcases hdone with hh | hnc
        · simp [hh]
        · split_ifs <;> simp_all
      have hcard_le : st.blocked.card ≤ 2 ^ V.card := by
        have hsub : st.blocked ⊆ V.powerset := fun T hT =>
          mem_powerset.mpr (hinv.blocked_sub T hT).2
        exact (card_le_card hsub).trans_eq (card_powerset V)
      have hclean : CleanInv V p γ τ rPos rNeg thresh items 0 st := by
        refine ⟨hinv.active_sub_blocked, hinv.active_nonempty, hinv.blocked_sub,
          hinv.no_strict_blocked_active, hinv.halted_iff, ?_, hinv.extSum_active_le_one,
          hinv.neg_props, hinv.batches_nodup, hinv.batches_valid, hinv.accounted, hinv.origin,
          hinv.batches_ordered, hinv.covered, hinv.card_le_of_mem_active⟩
        intro hf S
        rw [add_zero]
        have hnc : ¬(violatingCores p thresh st.active).Nonempty :=
          hdone.resolve_left (by simp [hf])
        by_cases hSm : S ∈ st.active.biUnion Finset.powerset
        · by_contra! hgt
          exact hnc ⟨S, mem_filter.mpr ⟨hSm, hgt⟩⟩
        · have hemp : st.active.filter (S ⊂ ·) = ∅ := by
            rw [filter_eq_empty_iff]
            intro A hA hSA
            exact hSm (mem_biUnion.mpr ⟨A, hA, mem_powerset.mpr hSA.subset⟩)
          rw [extSum, hemp, sum_empty]
          exact hth_nn S.card
      -- Since `collapseOne st = st`, `collapseLoop` stays at `st` forever
      have hloop_eq : ∀ k : ℕ, collapseLoop p τ rPos thresh k st = st := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [collapseLoop, hfix, ihk]
      rw [hfix, hloop_eq]
      exact hclean
    · push Not at hdone
      have hf : st.halted = false := Bool.eq_false_iff.mpr hdone.1
      obtain ⟨hinv', hlt⟩ := collapseOne_step hp0 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hinv
      have hlt' := hlt hf hdone.2
      have hcard_le : (collapseOne p τ rPos thresh st).blocked.card ≤ 2 ^ V.card := by
        have hsub : (collapseOne p τ rPos thresh st).blocked ⊆ V.powerset := fun T hT =>
          mem_powerset.mpr (hinv'.blocked_sub T hT).2
        exact (card_le_card hsub).trans_eq (card_powerset V)
      exact ih _ hinv' (by omega)

/-- Inserting a fresh (unsubsumed) item preserves `CleanInv ... 1` before collapsing. -/
private theorem insertOne_fresh_inv {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {pref : List (PairTerm n)} {item : PairTerm n}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {st : CleanState n} (hinv : CleanInv V p γ τ rPos rNeg thresh pref 0 st)
    (hhf : st.halted = false) (hsub : ¬∃ T ∈ st.blocked, T ⊆ item.pos)
    (hi : item.pos.Nonempty ∧ item.pos.card ≤ rPos ∧ item.pos ⊆ V ∧
      item.neg.BoundedIn V rNeg ∧ IsSpread p γ item.neg ∧ ∀ B₀ ∈ item.neg, Disjoint B₀ item.pos)
    (hcross : ∀ x ∈ pref, x.pos.card ≤ item.pos.card) :
    CleanInv V p γ τ rPos rNeg thresh (pref ++ [item]) 1
      ⟨insert item.pos st.active, insert item.pos st.blocked,
        Function.update st.neg item.pos item.neg, false, st.batches⟩ := by
  have hnot_blk : item.pos ∉ st.blocked := fun hm => hsub ⟨item.pos, hm, Subset.rfl⟩
  have hupd : ∀ X ∈ st.blocked, Function.update st.neg item.pos item.neg X = st.neg X :=
    fun X hX => Function.update_of_ne (fun h => hnot_blk (by rw [← h]; exact hX)) _ _
  have hτinv : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ0).mpr hτ1
  have hext1 : ∀ S : Finset (Edge n),
      extSum p (insert item.pos st.active) S ≤ thresh S.card + 1 := by
    intro S
    have hle : extSum p (insert item.pos st.active) S ≤ 1 + extSum p st.active S := by
      unfold extSum
      by_cases hSi : S ⊂ item.pos
      · simp only [filter_insert, hSi, ↓reduceIte]
        by_cases hm : item.pos ∈ st.active.filter (S ⊂ ·)
        · rw [insert_eq_of_mem hm]
          linarith
        · rw [sum_insert hm]
          exact add_le_add (pow_le_one₀ hp0 hp1) le_rfl
      · simp only [filter_insert, hSi, ↓reduceIte]
        linarith
    linarith [hinv.extSum_active_le hhf S]
  refine ⟨insert_subset_insert item.pos hinv.active_sub_blocked,
    fun A hA => by
      rcases mem_insert.mp hA with rfl | hA'
      · exact hi.1
      · exact hinv.active_nonempty A hA',
    fun T hT => by
      rcases mem_insert.mp hT with rfl | hT'
      · exact ⟨hi.2.1, hi.2.2.1⟩
      · exact hinv.blocked_sub T hT',
    fun T hT A hA hTA => by
      rcases mem_insert.mp hT with rfl | hT'
      · rcases mem_insert.mp hA with rfl | hA'
        · exact hTA.ne rfl
        · have hle := hinv.card_le_of_mem_active A hA' item.pos.card hcross
          have := card_lt_card hTA
          omega
      · rcases mem_insert.mp hA with rfl | hA'
        · exact hsub ⟨T, hT', hTA.subset⟩
        · exact hinv.no_strict_blocked_active T hT' A hA' hTA,
    ?_, fun _ => hext1, hext1, ?_, hinv.batches_nodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Bool.false_eq_true, mem_insert, eq_comm (a := (∅ : Finset (Edge n))),
      ne_empty_of_mem hi.1.choose_spec, false_or]
    exact (hinv.halted_iff.symm.trans (by simp [hhf])).symm
  · intro T hT
    rcases mem_insert.mp hT with rfl | hT'
    · refine ⟨by simpa using hi.2.2.2.1, ?_, by simpa using hi.2.2.2.2.2⟩
      simp only [Function.update_self]
      exact hi.2.2.2.2.1.mono_gamma (by
        calc γ = γ * 1 := (mul_one γ).symm
          _ ≤ γ * τ⁻¹ ^ (rPos - item.pos.card) :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ hτinv) hγ0)
    · dsimp only
      rw [hupd T hT']
      exact hinv.neg_props T hT'
  · intro b hb
    have hv := hinv.batches_valid b hb
    refine ⟨mem_insert_of_mem hv.1, hv.2.1.trans (subset_insert _ _),
      fun P hP => by
        dsimp only
        rw [hv.2.2.1 P hP]
        exact (hupd _ (hv.2.1 (hv.2.2.2.2.petals_props P hP).2.2.2.1)).symm,
      by dsimp only; rw [hv.2.2.2.1, hupd _ hv.1], hv.2.2.2.2⟩
  · intro A hA hAne
    rcases mem_insert.mp hA with rfl | hA'
    · exact Or.inl (mem_insert_self _ _)
    · exact (hinv.accounted A hA' hAne).imp (fun h => mem_insert_of_mem h) id
  · intro T hT
    rcases mem_insert.mp hT with rfl | hT'
    · left
      simp
    · dsimp only
      rw [hupd T hT']
      exact (hinv.origin T hT').imp (fun h => List.mem_append_left _ h) id
  · intro b r hs P hP
    exact (hinv.batches_ordered b r hs P hP).imp (fun h => List.mem_append_left _ h) id
  · intro _ x hx
    rcases List.mem_append.mp hx with hx' | hx'
    · obtain ⟨T, hT, hTx⟩ := hinv.covered hhf x hx'
      exact ⟨T, mem_insert_of_mem hT, hTx⟩
    · rw [List.mem_singleton.mp hx']
      exact ⟨item.pos, mem_insert_self _ _, Subset.rfl⟩
  · intro A hA m hm
    rcases mem_insert.mp hA with rfl | hA'
    · exact hm item (List.mem_append_right _ (List.mem_singleton_self _))
    · exact hinv.card_le_of_mem_active A hA' m
        (fun x hx => hm x (List.mem_append_left _ hx))

/-- One step of `insertOne` preserves `CleanInv ... 0`. -/
private theorem insertOne_inv {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {pref : List (PairTerm n)} {item : PairTerm n}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t)
    {st : CleanState n} (hinv : CleanInv V p γ τ rPos rNeg thresh pref 0 st)
    (hi : item.pos.Nonempty ∧ item.pos.card ≤ rPos ∧ item.pos ⊆ V ∧
      item.neg.BoundedIn V rNeg ∧ IsSpread p γ item.neg ∧ ∀ B₀ ∈ item.neg, Disjoint B₀ item.pos)
    (hcross : ∀ x ∈ pref, x.pos.card ≤ item.pos.card) :
    CleanInv V p γ τ rPos rNeg thresh (pref ++ [item]) 0
      (insertOne p τ rPos thresh (2 ^ V.card + 1) st item) := by
  unfold insertOne
  by_cases hh : st.halted = true
  · simp only [hh, ↓reduceIte]
    exact ⟨hinv.active_sub_blocked, hinv.active_nonempty, hinv.blocked_sub,
      hinv.no_strict_blocked_active, hinv.halted_iff, hinv.extSum_active_le,
      hinv.extSum_active_le_one, hinv.neg_props, hinv.batches_nodup, hinv.batches_valid,
      hinv.accounted,
      fun T hT => (hinv.origin T hT).imp (fun h => List.mem_append_left _ h) id,
      fun b r hs P hP => (hinv.batches_ordered b r hs P hP).imp
        (fun h => List.mem_append_left _ h) id,
      fun hf => by simp [hh] at hf,
      fun A hA m hm => hinv.card_le_of_mem_active A hA m
        (fun x hx => hm x (List.mem_append_left _ hx))⟩
  · have hhf : st.halted = false := Bool.eq_false_iff.mpr hh
    by_cases hsub : ∃ T ∈ st.blocked, T ⊆ item.pos
    · simp only [hhf, Bool.false_eq_true, ↓reduceIte, hsub]
      exact ⟨hinv.active_sub_blocked, hinv.active_nonempty, hinv.blocked_sub,
        hinv.no_strict_blocked_active, hinv.halted_iff, hinv.extSum_active_le,
        hinv.extSum_active_le_one, hinv.neg_props, hinv.batches_nodup, hinv.batches_valid,
        hinv.accounted,
        fun T hT => (hinv.origin T hT).imp (fun h => List.mem_append_left _ h) id,
        fun b r hs P hP => (hinv.batches_ordered b r hs P hP).imp
          (fun h => List.mem_append_left _ h) id,
        fun hf x hx => by
          rcases List.mem_append.mp hx with hx' | hx'
          · exact hinv.covered hf x hx'
          · rw [List.mem_singleton.mp hx']
            exact hsub,
        fun A hA m hm => hinv.card_le_of_mem_active A hA m
          (fun x hx => hm x (List.mem_append_left _ hx))⟩
    · simp only [hhf, Bool.false_eq_true, ↓reduceIte, hsub]
      exact collapseLoop_correct hp0 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn _ _
        (insertOne_fresh_inv hp0 hp1 hγ0 hτ0 hτ1 hinv hhf hsub hi hcross)
        (Nat.lt_succ_of_le (Nat.sub_le _ _))

/-- Main structural invariant of `greedyClean`. -/
theorem greedyClean_inv {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t)
    (hitems : ∀ item ∈ items,
      item.pos.Nonempty ∧ item.pos.card ≤ rPos ∧ item.pos ⊆ V ∧
      item.neg.BoundedIn V rNeg ∧ IsSpread p γ item.neg ∧ ∀ B₀ ∈ item.neg, Disjoint B₀ item.pos) :
    CleanInv V p γ τ rPos rNeg thresh items 0 (greedyClean V p τ rPos thresh items) := by
  have hgen : ∀ (pref suf : List (PairTerm n)) (st : CleanState n),
      (∀ item ∈ suf, item.pos.Nonempty ∧ item.pos.card ≤ rPos ∧ item.pos ⊆ V ∧
        item.neg.BoundedIn V rNeg ∧ IsSpread p γ item.neg ∧
        ∀ B₀ ∈ item.neg, Disjoint B₀ item.pos) →
      (∀ x ∈ pref, ∀ y ∈ suf, x.pos.card ≤ y.pos.card) →
      suf.Pairwise (fun a b => a.pos.card ≤ b.pos.card) →
      CleanInv V p γ τ rPos rNeg thresh pref 0 st →
      CleanInv V p γ τ rPos rNeg thresh (pref ++ suf) 0
        (suf.foldl (insertOne p τ rPos thresh (2 ^ V.card + 1)) st) := by
    intro pref suf
    induction suf generalizing pref with
    | nil =>
      intro st _ _ _ hinv
      simpa using hinv
    | cons item rest ih =>
      intro st hsuf hcross hpw hinv
      rw [List.pairwise_cons] at hpw
      have hstep := insertOne_inv hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hinv
        (hsuf item List.mem_cons_self) fun x hx => hcross x hx item List.mem_cons_self
      have hcross' : ∀ x ∈ pref ++ [item], ∀ y ∈ rest, x.pos.card ≤ y.pos.card := by
        intro x hx y hy
        rcases List.mem_append.mp hx with hx' | hx'
        · exact hcross x hx' y (List.mem_cons_of_mem _ hy)
        · rw [List.mem_singleton.mp hx']
          exact hpw.1 y hy
      have := ih (pref ++ [item]) _ (fun x hx => hsuf x (List.mem_cons_of_mem _ hx))
        hcross' hpw.2 hstep
      simpa only [List.foldl_cons, List.append_assoc, List.singleton_append] using this
  have hemp : CleanInv V p γ τ rPos rNeg thresh [] 0 CleanState.empty := by
    refine ⟨Subset.rfl, by simp [CleanState.empty], by simp [CleanState.empty],
      by simp [CleanState.empty], by simp [CleanState.empty],
      fun _ S => by simp [CleanState.empty, extSum, hth_nn],
      fun S => by
        simp only [CleanState.empty, extSum, filter_empty, sum_empty]
        linarith [hth_nn S.card],
      by simp [CleanState.empty], by simp [CleanState.empty], by simp [CleanState.empty],
      by simp [CleanState.empty], by simp [CleanState.empty],
      fun b r hs => by
        obtain ⟨l, hl⟩ := hs
        cases l <;> simp [CleanState.empty] at hl,
      by simp, by simp [CleanState.empty]⟩
  have hmem_iff : ∀ x, x ∈ sortByCard items ↔ x ∈ items := fun x =>
    (List.mergeSort_perm items _).mem_iff
  have hpw : (sortByCard items).Pairwise (fun a b => a.pos.card ≤ b.pos.card) := by
    have h := List.pairwise_mergeSort (l := items)
      (le := fun a b : PairTerm n => decide (a.pos.card ≤ b.pos.card))
      (fun a b c h1 h2 => decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        omega)
    exact h.imp fun {a b} hab => of_decide_eq_true hab
  have hsorted := hgen [] (sortByCard items) CleanState.empty
    (fun item h => hitems item ((hmem_iff item).mp h)) (by simp) hpw hemp
  simp only [List.nil_append] at hsorted
  exact ⟨hsorted.active_sub_blocked, hsorted.active_nonempty, hsorted.blocked_sub,
    hsorted.no_strict_blocked_active, hsorted.halted_iff, hsorted.extSum_active_le,
    hsorted.extSum_active_le_one, hsorted.neg_props, hsorted.batches_nodup, hsorted.batches_valid,
    hsorted.accounted,
    fun T hT => (hsorted.origin T hT).imp (fun h => (hmem_iff _).mp h) id,
    fun b r hs P hP => (hsorted.batches_ordered b r hs P hP).imp (fun h => (hmem_iff _).mp h) id,
    fun hf x hx => hsorted.covered hf x ((hmem_iff x).mpr hx),
    fun A hA m hm => hsorted.card_le_of_mem_active A hA m
      (fun x hx => hm x ((hmem_iff x).mp hx))⟩

/-! ### Extension-spread bound for `blocked.erase ∅` -/

/-- Explicit spread bound on `blocked.erase ∅`, independent of the input list length. -/
@[expose] def cleanSpreadBound (rPos : ℕ) (M : ℝ) : ℝ :=
  (rPos : ℝ) * ((2 : ℝ) ^ (rPos + 3) * M) ^ rPos

/-- `cleanSpreadBound rPos M` is nonnegative whenever `0 ≤ M`. -/
theorem cleanSpreadBound_nonneg (rPos : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ cleanSpreadBound rPos M := by
  unfold cleanSpreadBound; positivity

private theorem sum_geom_pow_le {K : ℝ} (hK : 2 ≤ K) (t : ℕ) :
    ∑ u ∈ range t, K ^ u ≤ 2 * K ^ (t - 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    cases t with
    | zero => simp
    | succ t =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [sum_range_succ]
      have hK0 : 0 ≤ K ^ t := by positivity
      calc (∑ u ∈ range (t + 1), K ^ u) + K ^ (t + 1)
          ≤ 2 * K ^ t + K ^ (t + 1) := by linarith
        _ ≤ K * K ^ t + K ^ (t + 1) := by nlinarith
        _ = 2 * K ^ (t + 1) := by rw [pow_succ']; ring

/-- Distinct batch cores imply `CleanBatch.core` is injective on `st.batches.toFinset`. -/
private theorem batches_injOn_core [DecidableEq (CleanBatch n)]
    {l : List (CleanBatch n)} (hl : (l.map CleanBatch.core).Nodup) :
    Set.InjOn CleanBatch.core (l.toFinset : Set (CleanBatch n)) := by
  have hmap : ∀ {l : List (CleanBatch n)}, (l.map CleanBatch.core).Nodup →
      ∀ {a b}, a ∈ l → b ∈ l → a.core = b.core → a = b := by
    intro l hl
    induction l with
    | nil =>
      intro _ _ ha
      cases ha
    | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hl
      intro a b ha hb heq
      rcases List.mem_cons.mp ha with rfl | ha' <;>
        rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd ⟨b, hb', heq.symm⟩ hl.1
      · exact absurd ⟨a, ha', heq⟩ hl.1
      · exact ih hl.2 ha' hb' heq
  intro b₁ hb₁ b₂ hb₂ heq
  exact hmap hl (List.mem_toFinset.mp hb₁) (List.mem_toFinset.mp hb₂) heq

/-- Per-batch extension bound for a batch whose core is not contained in `S`. -/
private theorem batch_removed_extSum_nsub_le {V : Finset (Edge n)} {p γ τ M : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {b : CleanBatch n} (hp0 : 0 ≤ p)
    (hthM : ∀ u : ℕ, thresh u + 1 ≤ M) (hv : b.Valid V p γ τ rPos rNeg thresh)
    (S : Finset (Edge n)) :
    extSum p b.removed S ≤ p ^ (b.core \ S).card * (1 + M) := by
  set US := S ∪ b.core
  have hUS_le : extSum p b.removed US ≤ M := by
    by_cases heq : b.core = US
    · rw [← heq]
      exact hv.extSum_removed_core_le.trans (hthM _)
    · have hcard_gt : b.core.card < US.card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_right, heq⟩)
      exact (hv.extSum_removed_gt_le US hcard_gt).trans (by linarith [hthM US.card])
  have hflt : b.removed.filter (S ⊂ ·) ⊆ b.removed.filter (US ⊆ ·) := by
    intro A hA
    simp only [mem_filter] at hA ⊢
    exact ⟨hA.1, union_subset hA.2.subset (hv.removed_props A hA.1).1.subset⟩
  refine (sum_le_sum_of_subset_of_nonneg hflt fun _ _ _ => pow_nonneg hp0 _).trans ?_
  rw [← sum_filter_add_sum_filter_not (b.removed.filter (US ⊆ ·)) (· = US)]
  have heq_t : ∑ A ∈ (b.removed.filter (US ⊆ ·)).filter (· = US), p ^ (A \ S).card ≤
      p ^ (b.core \ S).card := by
    by_cases hm : US ∈ b.removed.filter (US ⊆ ·)
    · have : (b.removed.filter (US ⊆ ·)).filter (· = US) = {US} := by
        ext A
        simp only [mem_filter, mem_singleton]
        exact ⟨fun h => h.2, by rintro rfl; exact ⟨mem_filter.mp hm, rfl⟩⟩
      rw [this, sum_singleton]
      have : US \ S = b.core \ S := by
        ext x
        simp only [US, mem_sdiff, mem_union]
        tauto
      rw [this]
    · have : (b.removed.filter (US ⊆ ·)).filter (· = US) = ∅ := by
        rw [filter_eq_empty_iff]
        rintro A hA rfl
        exact hm hA
      rw [this, sum_empty]
      exact pow_nonneg hp0 _
  have hne_t : ∑ A ∈ (b.removed.filter (US ⊆ ·)).filter (· ≠ US), p ^ (A \ S).card ≤
      p ^ (b.core \ S).card * M := by
    have hcongr : ∀ A ∈ (b.removed.filter (US ⊆ ·)).filter (· ≠ US),
        p ^ (A \ S).card = p ^ (b.core \ S).card * p ^ (A \ US).card := by
      intro A hA
      have hUSA : US ⊆ A := (mem_filter.mp (mem_filter.mp hA).1).2
      have hsp : A \ S = (b.core \ S) ∪ (A \ US) := by
        ext x
        simp only [mem_sdiff, mem_union, US]
        have := fun (h : x ∈ b.core) => hUSA (mem_union_right S h)
        tauto
      have hd : Disjoint (b.core \ S) (A \ US) := by
        rw [disjoint_left]
        intro x h1 h2
        simp only [mem_sdiff, mem_union, US] at h1 h2
        exact h2.2 (Or.inr h1.1)
      rw [hsp, card_union_of_disjoint hd, pow_add]
    rw [sum_congr rfl hcongr, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)
    have hsub : (b.removed.filter (US ⊆ ·)).filter (· ≠ US) ⊆ b.removed.filter (US ⊂ ·) := by
      intro A hA
      simp only [mem_filter] at hA ⊢
      exact ⟨hA.1.1, Finset.ssubset_iff_subset_ne.mpr ⟨hA.1.2, hA.2.symm⟩⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hp0 _).trans hUS_le
  linarith

/-- Contribution of batches with `b.core.card < t` and `b.core ⊆ S` to level-`t` extensions. -/
private theorem blocked_sub_batches_extSum_le [DecidableEq (CleanBatch n)]
    {V : Finset (Edge n)} {p γ τ M : ℝ}
    {rPos rNeg t : ℕ} {thresh : ℕ → ℝ} {items : List (PairTerm n)} {st : CleanState n}
    (hM0 : 0 ≤ M) (hthM : ∀ u : ℕ, thresh u + 1 ≤ M)
    (hinv : CleanInv V p γ τ rPos rNeg thresh items 0 st)
    {S : Finset (Edge n)} (hSr : S.card ≤ rPos) :
    ∑ b ∈ (st.batches.toFinset.filter (fun b => b.core.card < t)).filter (fun b => b.core ⊆ S),
      extSum p b.removed S ≤ (2 : ℝ) ^ rPos * M := by
  have hinj_core := batches_injOn_core hinv.batches_nodup
  calc _ ≤ ∑ _b ∈ (st.batches.toFinset.filter (fun b => b.core.card < t)).filter
            (fun b => b.core ⊆ S), M := by
          refine sum_le_sum fun b hb => ?_
          simp only [mem_filter, List.mem_toFinset] at hb
          have hv := (hinv.batches_valid b hb.1.1).2.2.2.2
          by_cases heq : b.core = S
          · rw [← heq]
            exact hv.extSum_removed_core_le.trans (hthM _)
          · have hss : b.core ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hb.2, heq⟩
            have := hv.extSum_removed_gt_le S (card_lt_card hss)
            linarith [hthM S.card]
    _ ≤ (2 : ℝ) ^ rPos * M := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hM0
          have hci := card_image_of_injOn
            (s := (st.batches.toFinset.filter (fun b => b.core.card < t)).filter
              (fun b => b.core ⊆ S))
            (hinj_core.mono fun b hb => (mem_filter.mp (mem_filter.mp hb).1).1)
          have hsub : ((st.batches.toFinset.filter (fun b => b.core.card < t)).filter
              (fun b => b.core ⊆ S)).image CleanBatch.core ⊆ S.powerset := by
            intro C hC
            obtain ⟨b, hb, rfl⟩ := mem_image.mp hC
            exact mem_powerset.mpr (mem_filter.mp hb).2
          have hcard : ((st.batches.toFinset.filter (fun b => b.core.card < t)).filter
              (fun b => b.core ⊆ S)).card ≤ 2 ^ rPos := by
            rw [← hci]
            exact ((card_le_card hsub).trans_eq (card_powerset S)).trans
              (Nat.pow_le_pow_right (by norm_num) hSr)
          exact_mod_cast hcard

/-- Contribution of batches with `b.core.card < t` and `¬b.core ⊆ S` to level-`t` extensions,
given the inductive level bound for all `u < t`. -/
private theorem blocked_nsub_batches_extSum_le [DecidableEq (CleanBatch n)]
    {V : Finset (Edge n)} {p γ τ M K : ℝ}
    {rPos rNeg t : ℕ} {thresh : ℕ → ℝ} {items : List (PairTerm n)} {st : CleanState n}
    (hp0 : 0 ≤ p) (hM0 : 0 ≤ M) (hK0 : 0 ≤ K) (hthM : ∀ u : ℕ, thresh u + 1 ≤ M)
    (hinv : CleanInv V p γ τ rPos rNeg thresh items 0 st)
    {S : Finset (Edge n)} (hSr : S.card ≤ rPos)
    (ih : ∀ u < t, ∀ U₀ : Finset (Edge n), U₀.card < u →
      extSum p (st.blocked.filter fun A => A.card = u) U₀ ≤ K ^ u) :
    ∑ b ∈ (st.batches.toFinset.filter (fun b => b.core.card < t)).filter (fun b => ¬b.core ⊆ S),
      extSum p b.removed S ≤ (1 + M) * (2 : ℝ) ^ rPos * ∑ u ∈ range t, K ^ u := by
  have hinj_core := batches_injOn_core hinv.batches_nodup
  refine (sum_le_sum fun b hb => batch_removed_extSum_nsub_le hp0 hthM
    (hinv.batches_valid b (List.mem_toFinset.mp (mem_filter.mp (mem_filter.mp hb).1).1)).2.2.2.2
    S).trans ?_
  rw [← sum_mul, mul_comm _ (1 + M), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have hci := (sum_image (s := (st.batches.toFinset.filter (fun b => b.core.card < t)).filter
      (fun b => ¬b.core ⊆ S))
    (f := fun C : Finset (Edge n) => p ^ (C \ S).card)
    (hinj_core.mono fun b hb => (mem_filter.mp (mem_filter.mp hb).1).1)).symm
  rw [hci]
  have hsub_blk : ((st.batches.toFinset.filter (fun b => b.core.card < t)).filter
      (fun b => ¬b.core ⊆ S)).image CleanBatch.core ⊆
      (st.blocked.filter (fun C => C.card < t)).filter (fun C => ¬C ⊆ S) := by
    intro C hC
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hC
    simp only [mem_filter, List.mem_toFinset] at hb ⊢
    exact ⟨⟨(hinv.batches_valid b hb.1.1).1, hb.1.2⟩, hb.2⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub_blk fun _ _ _ => pow_nonneg hp0 _).trans ?_
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range t)
    (fun C hC => mem_range.mpr (mem_filter.mp (mem_filter.mp hC).1).2), mul_sum]
  refine sum_le_sum fun u hu => ?_
  have hut : u < t := mem_range.mp hu
  rw [← sum_fiberwise_of_maps_to (g := fun C => C ∩ S) (t := S.powerset)
    (fun C _ => mem_powerset.mpr inter_subset_right)]
  calc _ ≤ ∑ _U₀ ∈ S.powerset, K ^ u := by
          refine sum_le_sum fun U₀ _ => ?_
          by_cases hU₀ : U₀.card < u
          · have hsub : (((st.blocked.filter (fun C => C.card < t)).filter
                (fun C => ¬C ⊆ S)).filter (fun C => C.card = u)).filter (fun C => C ∩ S = U₀) ⊆
                (st.blocked.filter (fun C => C.card = u)).filter (U₀ ⊂ ·) := by
              intro C hC
              simp only [mem_filter] at hC ⊢
              refine ⟨⟨hC.1.1.1.1, hC.1.2⟩, Finset.ssubset_iff_subset_ne.mpr
                ⟨hC.2 ▸ inter_subset_left, ?_⟩⟩
              intro heq
              exact hC.1.1.2 (heq ▸ (hC.2 ▸ inter_subset_right))
            have hcongr : ∀ C ∈ (((st.blocked.filter (fun C => C.card < t)).filter
                (fun C => ¬C ⊆ S)).filter (fun C => C.card = u)).filter (fun C => C ∩ S = U₀),
                p ^ (C \ S).card = p ^ (C \ U₀).card := fun C hC => by
              rw [← (mem_filter.mp hC).2, sdiff_inter_self_left]
            rw [sum_congr rfl hcongr]
            exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hp0 _).trans
              (ih u hut U₀ hU₀)
          · rw [filter_eq_empty_iff.mpr]
            · simp only [sum_empty]
              exact pow_nonneg hK0 u
            · intro C hC heq
              simp only [mem_filter] at hC
              have hss : U₀ ⊂ C := Finset.ssubset_iff_subset_ne.mpr
                ⟨heq ▸ inter_subset_left, fun h => hC.1.2 (h ▸ (heq ▸ inter_subset_right))⟩
              have := card_lt_card hss
              omega
    _ ≤ (2 : ℝ) ^ rPos * K ^ u := by
          rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) hSr) (pow_nonneg hK0 u)

/-- Level-`t` extension-spread bound for `st.blocked`. -/
private theorem blocked_filter_level_le {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)} {st : CleanState n}
    (hp0 : 0 ≤ p) (hrPos : 1 ≤ rPos) (hth_anti : Antitone thresh)
    (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hinv : CleanInv V p γ τ rPos rNeg thresh items 0 st) :
    ∀ t : ℕ, t ≤ rPos → ∀ S : Finset (Edge n), S.card < t →
      extSum p (st.blocked.filter fun A => A.card = t) S ≤
        ((2 : ℝ) ^ (rPos + 3) * (thresh 0 + 1)) ^ t := by
  classical
  set M : ℝ := thresh 0 + 1
  have hM2 : 2 ≤ M := by linarith [hth_one 0 hrPos]
  set K : ℝ := (2 : ℝ) ^ (rPos + 3) * M
  have hK2 : 2 ≤ K := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (rPos + 3) := one_le_pow₀ (by norm_num)
    nlinarith
  have hthM : ∀ u : ℕ, thresh u + 1 ≤ M := fun u => by
    have := hth_anti (Nat.zero_le u)
    linarith
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro htr S hSt
    have hSr : S.card ≤ rPos := by omega
    set remBatches := st.batches.toFinset
    have hcov' : (st.blocked.filter fun A => A.card = t).filter (S ⊂ ·) ⊆
        (st.active ∪
          (remBatches.filter (fun b => b.core.card < t)).biUnion CleanBatch.removed).filter
          (S ⊂ ·) := by
      intro A hA
      simp only [mem_filter] at hA
      refine mem_filter.mpr ⟨?_, hA.2⟩
      have hAne : A.Nonempty := card_pos.mp (by omega)
      rcases hinv.accounted A hA.1.1 hAne with hact | ⟨b, hb, hAb⟩
      · exact mem_union_left _ hact
      · have hlt := card_lt_card ((hinv.batches_valid b hb).2.2.2.2.removed_props A hAb).1
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨b, mem_filter.mpr ⟨List.mem_toFinset.mpr hb, by omega⟩, hAb⟩)
    have hsum1 : extSum p (st.blocked.filter fun A => A.card = t) S ≤
        extSum p st.active S +
          ∑ b ∈ remBatches.filter (fun b => b.core.card < t), extSum p b.removed S :=
      (sum_le_sum_of_subset_of_nonneg hcov' fun _ _ _ => pow_nonneg hp0 _).trans
        ((extSum_union_le hp0 _ _ S).trans (add_le_add le_rfl (extSum_biUnion_le hp0 _ _ S)))
    rw [← sum_filter_add_sum_filter_not (remBatches.filter (fun b => b.core.card < t))
      (fun b => b.core ⊆ S)] at hsum1
    have hact_le : extSum p st.active S ≤ M := (hinv.extSum_active_le_one S).trans (hthM S.card)
    have hsub_part := blocked_sub_batches_extSum_le (t := t) (by linarith) hthM hinv hSr
    have hnsub_part := blocked_nsub_batches_extSum_le (K := K) (t := t) hp0 (by linarith)
      (by linarith) hthM hinv hSr fun u hu => ih u hu (by omega)
    have hgeom := sum_geom_pow_le hK2 t
    have hKt : K ^ t = K * K ^ (t - 1) := by
      cases t with
      | zero => omega
      | succ t' => simp [pow_succ']
    have hKtm : (1 : ℝ) ≤ K ^ (t - 1) := one_le_pow₀ (by linarith)
    have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ rPos := one_le_pow₀ (by norm_num)
    have hKdef : K = 8 * (2 : ℝ) ^ rPos * M := by
      dsimp only [K]
      rw [pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num]
      ring
    have hpart1 : M + (2 : ℝ) ^ rPos * M ≤ 2 * (2 : ℝ) ^ rPos * M * K ^ (t - 1) := by nlinarith
    have hpart2 : (1 + M) * (2 : ℝ) ^ rPos * ∑ u ∈ range t, K ^ u ≤
        4 * (2 : ℝ) ^ rPos * M * K ^ (t - 1) := by
      calc _ ≤ (1 + M) * (2 : ℝ) ^ rPos * (2 * K ^ (t - 1)) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ ≤ (2 * M) * (2 : ℝ) ^ rPos * (2 * K ^ (t - 1)) := by
            nlinarith [pow_nonneg (show 0 ≤ K by linarith) (t - 1)]
        _ = 4 * (2 : ℝ) ^ rPos * M * K ^ (t - 1) := by ring
    have hsum_le : extSum p (st.blocked.filter fun A => A.card = t) S ≤
        6 * (2 : ℝ) ^ rPos * M * K ^ (t - 1) := by linarith
    refine hsum_le.trans ?_
    have hKt' : K ^ t = 8 * (2 : ℝ) ^ rPos * M * K ^ (t - 1) := by rw [hKt, ← hKdef]
    have : (0 : ℝ) ≤ (2 : ℝ) ^ rPos * M * K ^ (t - 1) := by positivity
    linarith

/-- `blocked.erase ∅` is `(p, cleanSpreadBound rPos (thresh 0 + 1))`-spread. -/
theorem greedyClean_isSpread {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)} {st : CleanState n}
    (hp0 : 0 ≤ p) (hrPos : 1 ≤ rPos) (hth_anti : Antitone thresh)
    (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hinv : CleanInv V p γ τ rPos rNeg thresh items 0 st) :
    IsSpread p (cleanSpreadBound rPos (thresh 0 + 1)) (st.blocked.erase ∅) := by
  classical
  set M : ℝ := thresh 0 + 1
  set K : ℝ := (2 : ℝ) ^ (rPos + 3) * M
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (rPos + 3) := one_le_pow₀ (by norm_num)
    have : 2 ≤ M := by linarith [hth_one 0 hrPos]
    nlinarith
  have hlevel := blocked_filter_level_le hp0 hrPos hth_anti hth_one hinv
  intro S
  unfold extSum
  have hmaps : ∀ A ∈ (st.blocked.erase ∅).filter (S ⊂ ·), A.card ∈ Icc 1 rPos := by
    intro A hA
    simp only [mem_filter, mem_erase, mem_Icc] at hA ⊢
    exact ⟨card_pos.mpr (ne_empty_iff_nonempty.mp hA.1.1), (hinv.blocked_sub A hA.1.2).1⟩
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) hmaps]
  calc ∑ t ∈ Icc 1 rPos,
          ∑ A ∈ ((st.blocked.erase ∅).filter (S ⊂ ·)).filter (fun A => A.card = t),
            p ^ (A \ S).card
      ≤ ∑ _t ∈ Icc 1 rPos, K ^ rPos := by
          refine sum_le_sum fun t ht => ?_
          rw [mem_Icc] at ht
          by_cases hSt : S.card < t
          · have hsub : ((st.blocked.erase ∅).filter (S ⊂ ·)).filter (fun A => A.card = t) ⊆
                (st.blocked.filter (fun A => A.card = t)).filter (S ⊂ ·) := by
              intro A hA
              simp only [mem_filter, mem_erase] at hA ⊢
              exact ⟨⟨hA.1.1.2, hA.2⟩, hA.1.2⟩
            exact ((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hp0 _).trans
              (hlevel t ht.2 S hSt)).trans (pow_le_pow_right₀ hK1 ht.2)
          · rw [filter_eq_empty_iff.mpr]
            · simp only [sum_empty]
              positivity
            · intro A hA hAt
              have := card_lt_card (mem_filter.mp hA).2
              omega
    _ = cleanSpreadBound rPos M := by
          rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, cleanSpreadBound]

/-! ### Semantic soundness and `SmallOn` preservation -/

/-- Whenever `st.toPairDNF.eval (G ∪ E_X)` holds and every collapsed batch is `GoodOn G E_X`,
some input term `t ∈ items` satisfies `t.toPairDNF.eval (G ∪ E_X)`. -/
theorem greedyClean_eval_sound {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)} {st : CleanState n}
    (hinv : CleanInv V p γ τ rPos rNeg thresh items 0 st)
    {G E_X : Finset (Edge n)} (hgood : ∀ b ∈ st.batches, b.GoodOn G E_X)
    (heval : st.toPairDNF.eval (G ∪ E_X)) :
    ∃ t ∈ items, t.toPairDNF.eval (G ∪ E_X) := by
  have hsuf : ∀ (bs : List (CleanBatch n)), bs.IsSuffix st.batches →
      ∀ b ∈ bs, b.core ⊆ G ∪ E_X → ¬b.heavy.eval (G ∪ E_X) →
        ∃ t ∈ items, t.toPairDNF.eval (G ∪ E_X) := by
    intro bs
    induction bs with
    | nil => intro _ _ hb; cases hb
    | cons b₀ rest ih =>
      intro hs b hb hcore hnh
      rcases List.mem_cons.mp hb with rfl | hb'
      · have hb_mem : b ∈ st.batches := hs.subset List.mem_cons_self
        obtain ⟨P, hP, hPG, hPn⟩ := (hgood b hb_mem).1 hnh
        have hsub : b.core ∪ P ⊆ G ∪ E_X := union_subset hcore (hPG.trans subset_union_left)
        rcases hinv.batches_ordered b rest hs P hP with hitem | ⟨b', hb', hbc⟩
        · exact ⟨⟨b.core ∪ P, b.petalNeg P⟩, hitem,
            (PairDNF.eval_singleton _ _ _).mpr ⟨hsub, hPn⟩⟩
        · have hb'_mem : b' ∈ st.batches := hs.subset (List.mem_cons_of_mem _ hb')
          have hv := hinv.batches_valid b hb_mem
          have hv' := hinv.batches_valid b' hb'_mem
          have hheq : b'.heavy = b.petalNeg P := by
            rw [hv'.2.2.2.1, hbc, ← hv.2.2.1 P hP]
          exact ih ((List.suffix_cons b rest).trans hs) b' hb' (hbc ▸ hsub) (hheq ▸ hPn)
      · exact ih ((List.suffix_cons b₀ rest).trans hs) b hb' hcore hnh
  obtain ⟨T, hT, hTG, hnT⟩ := heval
  rcases hinv.origin T hT with hitem | ⟨b, hb, hbc⟩
  · exact ⟨⟨T, st.neg T⟩, hitem, (PairDNF.eval_singleton _ _ _).mpr ⟨hTG, hnT⟩⟩
  · have hv := hinv.batches_valid b hb
    exact hsuf st.batches List.suffix_rfl b hb (hbc ▸ hTG) (by rw [hv.2.2.2.1, hbc]; exact hnT)

private theorem greedyClean_smallOn_aux {k : ℕ} {P : Finset (Edge n) → Prop}
    (hP : ∀ A, P A → 1 ≤ k ∧ ∃ e : Edge n, A = {e})
    {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)} {st : CleanState n}
    (hinv : CleanInv V p γ τ rPos rNeg thresh items 0 st)
    {G E_X : Finset (Edge n)} (hgood : ∀ b ∈ st.batches, b.GoodOn G E_X)
    (hitems_sm : ∀ item ∈ items, item.pos ⊆ G ∪ E_X →
      (Small k (item.pos ∩ E_X) ∨ P item.pos) ∧
        ∀ B₀ ∈ item.neg, B₀ ⊆ G ∪ E_X → Small k (B₀ ∩ E_X)) :
    ∀ T ∈ st.blocked, T ⊆ G ∪ E_X →
      (Small k (T ∩ E_X) ∨ P T) ∧
        ∀ B₀ ∈ st.neg T, B₀ ⊆ G ∪ E_X → Small k (B₀ ∩ E_X) := by
  have hsuf : ∀ (bs : List (CleanBatch n)), bs.IsSuffix st.batches →
      ∀ b ∈ bs, b.core ⊆ G ∪ E_X →
        Small k (b.core ∩ E_X) ∧
          ∀ B₀ ∈ b.heavy, B₀ ⊆ G ∪ E_X → Small k (B₀ ∩ E_X) := by
    intro bs
    induction bs with
    | nil => intro _ _ hb; cases hb
    | cons b₀ rest ih =>
      intro hs b hb hcore
      rcases List.mem_cons.mp hb with rfl | hb'
      · have hb_mem : b ∈ st.batches := hs.subset List.mem_cons_self
        have hv := hinv.batches_valid b hb_mem
        have hstep : ∀ P' ∈ b.petals, P' ⊆ G →
            (Small k ((b.core ∪ P') ∩ E_X) ∨ P (b.core ∪ P')) ∧
              ∀ B₀ ∈ b.petalNeg P', B₀ ⊆ G ∪ E_X → Small k (B₀ ∩ E_X) := by
          intro P' hP' hPG
          have hsub : b.core ∪ P' ⊆ G ∪ E_X := union_subset hcore (hPG.trans subset_union_left)
          rcases hinv.batches_ordered b rest hs P' hP' with hitem | ⟨b', hb', hbc⟩
          · exact hitems_sm _ hitem hsub
          · have hb'_mem : b' ∈ st.batches := hs.subset (List.mem_cons_of_mem _ hb')
            have hv' := hinv.batches_valid b' hb'_mem
            have hheq : b'.heavy = b.petalNeg P' := by
              rw [hv'.2.2.2.1, hbc, ← hv.2.2.1 P' hP']
            have hres := ih ((List.suffix_cons b rest).trans hs) b' hb' (hbc ▸ hsub)
            exact ⟨Or.inl (hbc ▸ hres.1), hheq ▸ hres.2⟩
        constructor
        · obtain ⟨P', hP', hPG⟩ := (hgood b hb_mem).2.1
          rcases (hstep P' hP' hPG).1 with hsm | hPcore
          · exact hsm.mono (inter_subset_inter subset_union_left Subset.rfl)
          · obtain ⟨hk, e, heq⟩ := hP _ hPcore
            have hlt : b.core.card < (b.core ∪ P').card :=
              card_lt_card
                (hv.2.2.2.2.removed_props (b.core ∪ P') (hv.2.2.2.2.petals_props P' hP').2.2.2.1).1
            rw [heq, card_singleton] at hlt
            have hemp : b.core = ∅ := card_eq_zero.mp (by omega)
            rw [hemp, empty_inter]
            exact small_empty hk
        · intro B₀ hB₀ hB₀G
          obtain ⟨P', hP', hB₀P, hPG⟩ := (hgood b hb_mem).2.2 B₀ hB₀
          exact (hstep P' hP' hPG).2 B₀ hB₀P hB₀G
      · exact ih ((List.suffix_cons b₀ rest).trans hs) b hb' hcore
  intro T hT hTG
  rcases hinv.origin T hT with hitem | ⟨b, hb, hbc⟩
  · exact hitems_sm _ hitem hTG
  · have hv := hinv.batches_valid b hb
    have hres := hsuf st.batches List.suffix_rfl b hb (hbc ▸ hTG)
    rw [hv.2.2.2.1, hbc] at hres
    exact ⟨Or.inl (hbc ▸ hres.1), hres.2⟩

/-- Variant of `greedyClean_smallOn` allowing positive input terms to be singletons `{e}` (needed
for depth-0 edge literals when `k ∈ {3, 4}`): every `T ∈ st.blocked` with `T ⊆ G ∪ E_X` satisfies
`Small k (T ∩ E_X) ∨ ∃ e, T = {e}`, and every negative term `B₀ ∈ st.neg T` satisfies
`Small k (B₀ ∩ E_X)`. -/
theorem greedyClean_smallOn_or_singleton {k : ℕ} (hk : 1 ≤ k)
    {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)} {st : CleanState n}
    (hinv : CleanInv V p γ τ rPos rNeg thresh items 0 st)
    {G E_X : Finset (Edge n)} (hgood : ∀ b ∈ st.batches, b.GoodOn G E_X)
    (hitems_sm : ∀ item ∈ items, item.pos ⊆ G ∪ E_X →
      (Small k (item.pos ∩ E_X) ∨ ∃ e : Edge n, item.pos = {e}) ∧
        ∀ B₀ ∈ item.neg, B₀ ⊆ G ∪ E_X → Small k (B₀ ∩ E_X)) :
    ∀ T ∈ st.blocked, T ⊆ G ∪ E_X →
      (Small k (T ∩ E_X) ∨ ∃ e : Edge n, T = {e}) ∧
        ∀ B₀ ∈ st.neg T, B₀ ⊆ G ∪ E_X → Small k (B₀ ∩ E_X) :=
  greedyClean_smallOn_aux (P := fun A => ∃ e : Edge n, A = {e}) (fun _ h => ⟨hk, h⟩) hinv hgood
    hitems_sm

/-- Preservation of `PairDNF.SmallOn` on `G ∪ E_X` from input `PairTerm`s to `st.toPairDNF`. -/
theorem greedyClean_smallOn {k : ℕ} {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)} {st : CleanState n}
    (hinv : CleanInv V p γ τ rPos rNeg thresh items 0 st)
    {G E_X : Finset (Edge n)} (hgood : ∀ b ∈ st.batches, b.GoodOn G E_X)
    (hitems_sm : ∀ t ∈ items, t.toPairDNF.SmallOn k G E_X) :
    st.toPairDNF.SmallOn k G E_X := by
  have hmain := greedyClean_smallOn_aux (P := fun _ => False) (fun _ h => h.elim) hinv hgood
    fun t ht htG =>
      ⟨Or.inl ((hitems_sm t ht).1 t.pos (mem_singleton_self t.pos) htG),
        (hitems_sm t ht).2 t.pos (mem_singleton_self t.pos) htG⟩
  exact ⟨fun T hT hTG => (hmain T hT hTG).1.resolve_right id,
    fun T hT hTG => (hmain T hT hTG).2⟩

end Cslib.Circuits.Boolean.RossmanClique
