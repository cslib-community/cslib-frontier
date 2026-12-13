/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Hom.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Image

/-!
# Ordered permutation patterns in finite point sets

This module defines ordered permutation-pattern containment and avoidance for finite two-dimensional
point sets `S : Finset (α × β)`, using `(column, row)` coordinates. It establishes invariance under
strictly monotone maps and order embeddings, avoidance preservation under monotone contractions,
duality under coordinate transposition, degenerate `k ≤ 1` behavior, and cardinality-preserving
compression into a square grid `Fin m × Fin m`.

## Main definitions

* `Cslib.PermutationPattern.ContainsPermutation`: existence of strictly increasing row and column
  selections realizing a permutation `p : Equiv.Perm (Fin k)` in `S`.
* `Cslib.PermutationPattern.AvoidsPermutation`: negation of `ContainsPermutation`.
* `Cslib.PermutationPattern.ContainsListPattern`,
  `Cslib.PermutationPattern.AvoidsListPattern`: list-indexed permutation pattern containment and
  avoidance.
* `Cslib.PermutationPattern.pattern231`: the permutation pattern `(2, 3, 1)` on `Fin 3`
  (`0 ↦ 1`, `1 ↦ 2`, `2 ↦ 0`).

## Main results

* `Cslib.PermutationPattern.avoidsPermutation_image_monotone`: monotone coordinate contractions
  preserve permutation avoidance.
* `Cslib.PermutationPattern.avoidsPermutation_swap_symm`: transposition exchanges `p` with `p.symm`.
* `Cslib.PermutationPattern.avoidsPermutation_rev_col_iff`: reflecting columns complements the
  avoided permutation's column ranks.
* `Cslib.PermutationPattern.containsPermutation_image_iff_of_orderEmbedding`: coordinatewise order
  embeddings preserve and reflect every permutation occurrence.
* `Cslib.PermutationPattern.exists_fin_compression`: every finite point set using at most `m`
  columns and `m` rows compresses into `Fin m × Fin m` preserving cardinality and all patterns.
-/

public section

namespace Cslib.PermutationPattern

/-- A permutation `p : Equiv.Perm (Fin k)` occurs in a finite point set `S : Finset (α × β)` when
strictly ordered row and column selections realize `(c (p i), r i) ∈ S` for every `i`.
Coordinates are `(column, row)`, and repeated rows or columns are disallowed. -/
@[expose] def ContainsPermutation {α β : Type*} [Preorder α] [Preorder β]
    {k : ℕ} (p : Equiv.Perm (Fin k)) (S : Finset (α × β)) : Prop :=
  ∃ (r : Fin k → β) (c : Fin k → α),
    StrictMono r ∧ StrictMono c ∧ ∀ i, (c (p i), r i) ∈ S

/-- Strict permutation-pattern avoidance for a finite point set `S : Finset (α × β)`. -/
@[expose] def AvoidsPermutation {α β : Type*} [Preorder α] [Preorder β]
    {k : ℕ} (p : Equiv.Perm (Fin k)) (S : Finset (α × β)) : Prop :=
  ¬ ContainsPermutation p S

/-- Every point set, including `∅`, contains the empty permutation of size `0`. -/
theorem containsPermutation_zero {α β : Type*} [Preorder α] [Preorder β]
    (p : Equiv.Perm (Fin 0)) (S : Finset (α × β)) : ContainsPermutation p S :=
  ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

private theorem eq_empty_of_avoidsPermutation_one {α β : Type*} [Preorder α] [Preorder β]
    {p : Equiv.Perm (Fin 1)} {S : Finset (α × β)} (h : AvoidsPermutation p S) : S = ∅ := by
  by_contra hne
  obtain ⟨q, hq⟩ := Finset.ne_empty_iff_nonempty.mp hne
  exact h ⟨fun _ => q.2, fun _ => q.1,
    fun i j hij => (lt_irrefl i (Subsingleton.elim j i ▸ hij)).elim,
    fun i j hij => (lt_irrefl i (Subsingleton.elim j i ▸ hij)).elim,
    fun _ => hq⟩

/-- Every point set avoiding a permutation of size at most `1` is empty. -/
theorem eq_empty_of_avoidsPermutation_of_le_one {α β : Type*} [Preorder α] [Preorder β]
    {k : ℕ} (hk : k ≤ 1) {p : Equiv.Perm (Fin k)} {S : Finset (α × β)}
    (h : AvoidsPermutation p S) : S = ∅ := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · exact (h (containsPermutation_zero p S)).elim
  · exact eq_empty_of_avoidsPermutation_one h

/-- Strictly monotone coordinate maps preserve permutation occurrences. -/
theorem containsPermutation_image {α β γ δ : Type*}
    [Preorder α] [Preorder β] [Preorder γ] [Preorder δ]
    [DecidableEq γ] [DecidableEq δ]
    {k : ℕ} {p : Equiv.Perm (Fin k)} {S : Finset (α × β)}
    {f : α → γ} {g : β → δ} (hf : StrictMono f) (hg : StrictMono g)
    (h : ContainsPermutation p S) :
    ContainsPermutation p (S.image fun q => (f q.1, g q.2)) := by
  obtain ⟨r, c, hr, hc, hmem⟩ := h
  exact ⟨g ∘ r, f ∘ c, hg.comp hr, hf.comp hc,
    fun i => Finset.mem_image.mpr ⟨(c (p i), r i), hmem i, rfl⟩⟩

/-- A permutation occurrence in the image under monotone coordinate maps lifts back to `S`. -/
private theorem containsPermutation_of_image_monotone {α β γ δ : Type*}
    [LinearOrder α] [LinearOrder β] [Preorder γ] [Preorder δ]
    [DecidableEq γ] [DecidableEq δ]
    {k : ℕ} {p : Equiv.Perm (Fin k)} {S : Finset (α × β)}
    {f : α → γ} {g : β → δ} (hf : Monotone f) (hg : Monotone g)
    (h : ContainsPermutation p (S.image fun q => (f q.1, g q.2))) :
    ContainsPermutation p S := by
  obtain ⟨r, c, hr, hc, hmem⟩ := h
  have hchoices : ∀ i : Fin k, ∃ q : α × β, q ∈ S ∧ f q.1 = c (p i) ∧ g q.2 = r i := by
    intro i
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp (hmem i)
    exact ⟨q, hq, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  choose q hq hcq hrq using hchoices
  refine ⟨fun i => (q i).2, fun j => (q (p.symm j)).1, ?_, ?_, ?_⟩
  · intro i j hij
    have hlt : g (q i).2 < g (q j).2 := by rw [hrq i, hrq j]; exact hr hij
    exact lt_of_not_ge fun hji => (not_le_of_gt hlt) (hg hji)
  · intro i j hij
    have hlt : f (q (p.symm i)).1 < f (q (p.symm j)).1 := by
      rw [hcq (p.symm i), hcq (p.symm j), p.apply_symm_apply, p.apply_symm_apply]
      exact hc hij
    exact lt_of_not_ge fun hji => (not_le_of_gt hlt) (hf hji)
  · intro i
    simpa only [p.symm_apply_apply, Prod.eta] using hq i

/-- Contracting coordinates by monotone maps preserves permutation avoidance. -/
theorem avoidsPermutation_image_monotone {α β γ δ : Type*}
    [LinearOrder α] [LinearOrder β] [Preorder γ] [Preorder δ]
    [DecidableEq γ] [DecidableEq δ]
    {k : ℕ} {p : Equiv.Perm (Fin k)} {S : Finset (α × β)}
    {f : α → γ} {g : β → δ} (hf : Monotone f) (hg : Monotone g)
    (havoid : AvoidsPermutation p S) :
    AvoidsPermutation p (S.image fun q => (f q.1, g q.2)) :=
  fun h => havoid (containsPermutation_of_image_monotone hf hg h)

/-- Transposing a finite point set exchanges avoidance of `p` with avoidance of `p.symm`. -/
theorem avoidsPermutation_swap_symm {α β : Type*} [Preorder α] [Preorder β]
    [DecidableEq α] [DecidableEq β]
    {k : ℕ} (p : Equiv.Perm (Fin k)) (S : Finset (α × β))
    (havoid : AvoidsPermutation p S) :
    AvoidsPermutation p.symm (S.image Prod.swap) := by
  rintro ⟨r, c, hr, hc, hmem⟩
  apply havoid
  refine ⟨c, r, hc, hr, fun i => ?_⟩
  obtain ⟨q, hq, hswap⟩ := Finset.mem_image.mp (hmem (p i))
  have hqeq : q = (r (p i), c i) := by
    simpa only [Prod.swap_swap, Prod.swap_prod_mk, p.symm_apply_apply] using
      congrArg Prod.swap hswap
  rwa [hqeq] at hq

/-- Coordinatewise order embeddings preserve and reflect every permutation occurrence. -/
theorem containsPermutation_image_iff_of_orderEmbedding {α β γ δ : Type*}
    [Preorder α] [Preorder β] [Preorder γ] [Preorder δ]
    [DecidableEq γ] [DecidableEq δ]
    {k : ℕ} (p : Equiv.Perm (Fin k)) (S : Finset (α × β))
    (f : α ↪o γ) (g : β ↪o δ) :
    ContainsPermutation p (S.image fun q => (f q.1, g q.2)) ↔ ContainsPermutation p S := by
  constructor
  · rintro ⟨r, c, hr, hc, hmem⟩
    choose q hq hmap using fun i => Finset.mem_image.mp (hmem i)
    let r₀ : Fin k → β := fun i => (q i).2
    let c₀ : Fin k → α := fun j => (q (p.symm j)).1
    have hr₀ : ∀ i, g (r₀ i) = r i := fun i => congrArg Prod.snd (hmap i)
    have hc₀ : ∀ j, f (c₀ j) = c j := fun j => by
      simpa only [c₀, p.apply_symm_apply] using congrArg Prod.fst (hmap (p.symm j))
    refine ⟨r₀, c₀, ?_, ?_, fun i => ?_⟩
    · intro i j hij
      exact g.lt_iff_lt.mp (by rw [hr₀, hr₀]; exact hr hij)
    · intro i j hij
      exact f.lt_iff_lt.mp (by rw [hc₀, hc₀]; exact hc hij)
    · simpa only [r₀, c₀, p.symm_apply_apply, Prod.eta] using hq i
  · exact containsPermutation_image f.strictMono g.strictMono

/-- Any finite point set using at most `m` columns and at most `m` rows admits a
cardinality-preserving compression into `Fin m × Fin m` that preserves and reflects all
strict permutation occurrences. -/
theorem exists_fin_compression {α β : Type*} [LinearOrder α] [LinearOrder β]
    [DecidableEq α] [DecidableEq β]
    (S : Finset (α × β)) (m : ℕ)
    (hc : (S.image Prod.fst).card ≤ m) (hr : (S.image Prod.snd).card ≤ m) :
    ∃ T : Finset (Fin m × Fin m),
      T.card = S.card ∧
      ∀ (k : ℕ) (p : Equiv.Perm (Fin k)),
        ContainsPermutation p T ↔ ContainsPermutation p S := by
  let C := S.image Prod.fst
  let R := S.image Prod.snd
  let e : S ↪ C × R :=
    { toFun := fun q =>
        (⟨q.val.1, Finset.mem_image.mpr ⟨q.val, q.property, rfl⟩⟩,
         ⟨q.val.2, Finset.mem_image.mpr ⟨q.val, q.property, rfl⟩⟩)
      inj' := fun a b hab => Subtype.ext <| Prod.ext
        (congrArg (fun q : C × R => q.1.val) hab)
        (congrArg (fun q : C × R => q.2.val) hab) }
  let U : Finset (C × R) := S.attach.map e
  have hforget : U.image (fun q => (q.1.val, q.2.val)) = S := by
    ext q
    constructor
    · intro hq
      obtain ⟨u, hu, huq⟩ := Finset.mem_image.mp hq
      obtain ⟨v, _, hvu⟩ := Finset.mem_map.mp hu
      have hvq : v.val = q := (congrArg (fun w : C × R => (w.1.val, w.2.val)) hvu).trans huq
      exact hvq ▸ v.property
    · intro hq
      exact Finset.mem_image.mpr ⟨e ⟨q, hq⟩,
        Finset.mem_map.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  let f : C ↪o Fin m :=
    (C.orderIsoOfFin rfl).symm.toOrderEmbedding.trans (Fin.castLEOrderEmb hc)
  let g : R ↪o Fin m :=
    (R.orderIsoOfFin rfl).symm.toOrderEmbedding.trans (Fin.castLEOrderEmb hr)
  let T : Finset (Fin m × Fin m) := U.image fun q => (f q.1, g q.2)
  have hinj : Function.Injective fun q : C × R => (f q.1, g q.2) := fun a b hab =>
    Prod.ext (f.injective (congrArg Prod.fst hab)) (g.injective (congrArg Prod.snd hab))
  refine ⟨T, by rw [Finset.card_image_of_injective U hinj, Finset.card_map, Finset.card_attach],
    fun k p => ?_⟩
  have hT := containsPermutation_image_iff_of_orderEmbedding p U f g
  have hS : ContainsPermutation p S ↔ ContainsPermutation p U := by
    rw [← hforget]
    exact containsPermutation_image_iff_of_orderEmbedding p U
      (OrderEmbedding.subtype (· ∈ C)) (OrderEmbedding.subtype (· ∈ R))
  exact hT.trans hS.symm

private theorem containsPermutation_rev_col {n : ℕ} {β : Type*} [Preorder β] [DecidableEq β]
    {k : ℕ} {p : Equiv.Perm (Fin k)} {S : Finset (Fin n × β)}
    (h : ContainsPermutation p S) :
    ContainsPermutation (p.trans Fin.revPerm) (S.image fun q => (q.1.rev, q.2)) := by
  obtain ⟨r, c, hr, hc, hmem⟩ := h
  refine ⟨r, fun i => (c i.rev).rev, hr, fun _ _ hij =>
    Fin.rev_lt_rev.mpr (hc (Fin.rev_lt_rev.mpr hij)), fun i => ?_⟩
  simpa only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev] using
    Finset.mem_image.mpr ⟨(c (p i), r i), hmem i, rfl⟩

/-- Reflecting columns `x ↦ x.rev` complements the avoided permutation's column ranks. -/
theorem avoidsPermutation_rev_col_iff {n : ℕ} {β : Type*} [Preorder β] [DecidableEq β]
    {k : ℕ} (p : Equiv.Perm (Fin k)) (S : Finset (Fin n × β)) :
    AvoidsPermutation (p.trans Fin.revPerm) (S.image fun q => (q.1.rev, q.2)) ↔
      AvoidsPermutation p S := by
  constructor
  · intro h hp
    exact h (containsPermutation_rev_col hp)
  · intro h hp
    have hπ : (p.trans Fin.revPerm).trans Fin.revPerm = p := by ext i; simp
    have himg : (S.image fun q => (q.1.rev, q.2)).image (fun q => (q.1.rev, q.2)) = S := by
      simp only [Finset.image_image, Function.comp_def, Fin.rev_rev, Prod.eta, Finset.image_id']
    exact h (by simpa only [hπ, himg] using containsPermutation_rev_col hp)

/-- Pattern `π` occurs in list `X` at strictly increasing indices `time` whose entries form an
order-isomorphic realization of `π`. -/
@[expose] def ContainsListPattern {α : Type*} [Preorder α] {s : ℕ} (π : Equiv.Perm (Fin s))
    (X : List α) : Prop :=
  ∃ (time : Fin s → ℕ) (key : Fin s → α),
    StrictMono time ∧ StrictMono key ∧ ∀ i, X[time i]? = some (key (π i))

/-- List `X` avoids permutation pattern `π`. -/
@[expose] def AvoidsListPattern {α : Type*} [Preorder α] {s : ℕ} (π : Equiv.Perm (Fin s))
    (X : List α) : Prop :=
  ¬ ContainsListPattern π X

/-- The permutation pattern `231` on `Fin 3`, mapping `0 ↦ 1`, `1 ↦ 2`, and `2 ↦ 0`. -/
@[expose] def pattern231 : Equiv.Perm (Fin 3) :=
  (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (0 : Fin 3) 2)

end Cslib.PermutationPattern
