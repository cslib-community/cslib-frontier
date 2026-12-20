/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.SubcubeSearch
public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Extremizers
import CslibFrontier.Computability.DecisionTree.AffineScore
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Leaf

/-!
# Exact decision tree size for selector trees

The minimum number of leaves needed to identify the cells of a selector tree with `m`
cells is `6m/5`. The count includes unreachable leaves and counts repeated labels separately.

The original lower bound argument restricts inputs to one branch at a time. Different branches reach
disjoint sets of paths, and the first varying query in a three-bit seed splits a free cell.
The construction in the other direction joins six-leaf trees using the selectors.

## Main results

* `IsSelectorTree.leafCount_lower_bound` counts at least six leaves per five cells.
* `IsSelectorTree.exists_identifies` attains that bound.

By `isSelectorTree_iff`, these results apply to every nonsingular subcube partition
with `5 * n + 5 = 4 * m` on `n` coordinates.
-/

namespace Cslib.BitString.SubcubePartition

open Finset DecisionTree

universe u

variable {ι κ ν : Type u} {P : Finset (PartialAssignment ι)}
  {α β : Type*}

/-- Under a restriction, each query is either fixed or reads a coordinate of the smaller cube. -/
private def Restriction (f : (ι → Bool) → α → Bool) : Prop :=
  ∀ j, (∃ b, ∀ x, f x j = b) ∨ ∃ i, ∀ x, f x j = x i

private theorem Restriction.comp {f : (ι → Bool) → α → Bool} {g : (κ → Bool) → ι → Bool}
    (hf : Restriction f) (hg : Restriction g) : Restriction (f ∘ g) := by
  intro j
  rcases hf j with ⟨b, hb⟩ | ⟨i, hi⟩
  · exact .inl ⟨b, fun x => hb (g x)⟩
  · simp only [Function.comp_apply, hi]
    exact hg i

/-- If the restricted paths vary, they determine the first query that is still free. -/
private theorem fixed_or_separates (t : DecisionTree α β) {f : (ι → Bool) → α → Bool}
    (hf : Restriction f) :
    (∀ x y, t.path (f x) = t.path (f y)) ∨
      ∃ i, ∀ x y, t.path (f x) = t.path (f y) → x i = y i := by
  induction t with
  | leaf b => exact .inl fun _ _ => rfl
  | node j t₀ t₁ ih₀ ih₁ =>
    rcases hf j with ⟨b, hb⟩ | ⟨i, hi⟩
    · cases b
      · simpa [path, hb] using ih₀
      · simpa [path, hb] using ih₁
    · refine .inr ⟨i, fun x y h => ?_⟩
      rw [path, path] at h
      simpa only [hi] using (List.cons.inj h).1

private theorem seed_path_bound (hP : IsPartition P) (hc : P.card = 5)
    (hfree : ∀ i, ∃ ρ ∈ P, ρ i = none)
    (t : DecisionTree α β) {f : (ι → Bool) → α → Bool} (hf : Restriction f)
    (hp : ∀ x y, t.path (f x) = t.path (f y) → ∃ ρ ∈ P, ρ.Agrees x ∧ ρ.Agrees y)
    {A : Finset (List Bool)} (ha : ∀ x, t.path (f x) ∈ A) : 6 ≤ A.card := by
  classical
  have same {ρ σ : PartialAssignment ι} (hρ : ρ ∈ P) (hσ : σ ∈ P) (x y : ι → Bool)
      (h : t.path (f (ρ.fill x)) = t.path (f (σ.fill y))) : ρ = σ := by
    obtain ⟨τ, hτ, h₁, h₂⟩ := hp _ _ h
    exact (hP _).unique ⟨hρ, ρ.agrees_fill x⟩ ⟨hτ, h₁⟩ |>.trans
      ((hP _).unique ⟨hτ, h₂⟩ ⟨hσ, σ.agrees_fill y⟩)
  rcases fixed_or_separates t hf with h | ⟨i, hi⟩
  · have : P.card ≤ 1 := card_le_one.mpr fun _ hρ _ hσ =>
      same hρ hσ (fun _ => false) (fun _ => false) (h _ _)
    omega
  obtain ⟨σ, hσ, hfree⟩ := hfree i
  let g := fun ρ : PartialAssignment ι => t.path (f (ρ.fill fun _ => false))
  have hinj : Set.InjOn g P :=
    fun _ hρ _ hτ h => same hρ hτ (fun _ => false) (fun _ => false) h
  have hsub : P.image g ⊂ A := by
    refine ⟨image_subset_iff.mpr (fun _ _ => ha _), fun h => ?_⟩
    obtain ⟨ρ, hρ, heq⟩ := mem_image.mp (h (ha (σ.fill fun _ => true)))
    obtain rfl := same hρ hσ (fun _ => false) (fun _ => true) heq
    have := hi _ _ heq
    simp [PartialAssignment.fill, hfree] at this
  have := card_lt_card hsub
  rw [card_image_of_injOn hinj] at this
  omega

/-- Undo the changes of coordinates at a selector-tree leaf. -/
private def fromSeed (x : ι → Bool) (e : ι ≃ Fin 3) (ρ : PartialAssignment (Fin 3)) :
    PartialAssignment ι := fun i => (ρ (e i)).map (fun b => b ^^ x i)

private theorem fromSeed_mem (x : ι → Bool) (e : ι ≃ Fin 3)
    (he : ∀ ρ, ρ ∈ P ↔
      (fun i => (ρ (e.symm i)).map (fun b => b ^^ x (e.symm i))) ∈ seedThree)
    {ρ : PartialAssignment (Fin 3)} (hρ : ρ ∈ seedThree) : fromSeed x e ρ ∈ P := by
  have inv : ∀ (o : Option Bool) (b : Bool), (o.map (· ^^ b)).map (· ^^ b) = o := by decide
  rw [he]
  simpa only [fromSeed, e.apply_symm_apply, inv] using hρ

private theorem common_cell {L : Finset (PartialAssignment κ)} {R : Finset (PartialAssignment ν)}
    (e : Option (κ ⊕ ν) ≃ ι) {x y : ι → Bool}
    (h : ∃ ρ ∈ reindex e (select L R), ρ.Agrees x ∧ ρ.Agrees y) :
    (x (e none) = false ∧ y (e none) = false ∧ ∃ ρ ∈ L,
      ρ.Agrees (fun i => x (e (some (.inl i)))) ∧ ρ.Agrees (fun i => y (e (some (.inl i))))) ∨
    (x (e none) = true ∧ y (e none) = true ∧ ∃ ρ ∈ R,
      ρ.Agrees (fun i => x (e (some (.inr i)))) ∧ ρ.Agrees (fun i => y (e (some (.inr i))))) := by
  obtain ⟨ρ, hρ, hx, hy⟩ := h
  have hx' : PartialAssignment.Agrees (ρ ∘ e) (x ∘ e) := fun i => hx (e i)
  have hy' : PartialAssignment.Agrees (ρ ∘ e) (y ∘ e) := fun i => hy (e i)
  rcases mem_select.mp (mem_reindex.mp hρ) with ⟨σ, hσ, hs⟩ | ⟨σ, hσ, hs⟩
  · rw [← hs] at hx' hy'
    exact .inl ⟨hx' none false rfl, hy' none false rfl, σ, hσ,
      fun i => hx' (some (.inl i)), fun i => hy' (some (.inl i))⟩
  · rw [← hs] at hx' hy'
    exact .inr ⟨hx' none true rfl, hy' none true rfl, σ, hσ,
      fun i => hx' (some (.inr i)), fun i => hy' (some (.inr i))⟩

private theorem path_bound (ht : IsSelectorTree P) (t : DecisionTree α β)
    {f : (ι → Bool) → α → Bool} (hf : Restriction f)
    (hp : ∀ x y, t.path (f x) = t.path (f y) → ∃ ρ ∈ P, ρ.Agrees x ∧ ρ.Agrees y)
    (A : Finset (List Bool)) (ha : ∀ x, t.path (f x) ∈ A) : 6 * P.card ≤ 5 * A.card := by
  classical
  induction ht generalizing A with
  | @leaf ι P x e he =>
    obtain ⟨hP, -, hc⟩ := of_eq_seedThree x e he
    have hfree (i : ι) : ∃ ρ ∈ P, ρ i = none := by
      have h : ∀ j : Fin 3, ∃ ρ ∈ seedThree, ρ j = none := by decide
      obtain ⟨ρ, hρ, hj⟩ := h (e i)
      exact ⟨fromSeed x e ρ, fromSeed_mem x e he hρ, by simp [fromSeed, hj]⟩
    have := seed_path_bound hP hc hfree t hf hp ha
    omega
  | @node ι κ ν L R e _ _ ihL ihR =>
    let l := fun (x : κ → Bool) (i : ι) => (e.symm i).elim false (Sum.elim x fun _ => false)
    let r := fun (x : ν → Bool) (i : ι) => (e.symm i).elim true (Sum.elim (fun _ => false) x)
    have hl : Restriction l := by
      intro i
      rcases h : e.symm i with _ | (j | k)
      · exact .inl ⟨false, fun x => by simp [l, h]⟩
      · exact .inr ⟨j, fun x => by simp [l, h]⟩
      · exact .inl ⟨false, fun x => by simp [l, h]⟩
    have hr : Restriction r := by
      intro i
      rcases h : e.symm i with _ | (j | k)
      · exact .inl ⟨true, fun x => by simp [r, h]⟩
      · exact .inl ⟨false, fun x => by simp [r, h]⟩
      · exact .inr ⟨k, fun x => by simp [r, h]⟩
    let p : List Bool → Prop := fun a => ∃ x, t.path (f (l x)) = a
    have hL := ihL (hf.comp hl) (fun x y h => by
      simpa [l] using common_cell e (hp (l x) (l y) h))
      (A.filter p) (fun x => mem_filter.mpr ⟨ha _, x, rfl⟩)
    have hR := ihR (hf.comp hr) (fun x y h => by
      simpa [r] using common_cell e (hp (r x) (r y) h))
      (A.filter fun a => ¬ p a) (fun x => mem_filter.mpr ⟨ha _, by
        rintro ⟨y, hy⟩
        simpa [l, r] using common_cell e (hp (l y) (r x) hy)⟩)
    have := card_filter_add_card_filter_not (s := A) p
    rw [card_reindex, card_select]
    omega

/-- Every decision tree identifying the cells of a selector tree needs at least six
leaves per five cells. -/
public theorem IsSelectorTree.leafCount_lower_bound (ht : IsSelectorTree P)
    {t : DecisionTree ι (PartialAssignment ι)} (h : Identifies P t) :
    6 * P.card ≤ 5 * t.leafCount := by
  have hp (x y) (hxy : t.path x = t.path y) : ∃ ρ ∈ P, ρ.Agrees x ∧ ρ.Agrees y :=
    ⟨t.eval x, (h x).1, (h x).2, t.eval_eq_of_path_eq hxy ▸ (h y).2⟩
  have hf : Restriction (id : (ι → Bool) → ι → Bool) := fun i => .inr ⟨i, fun _ => rfl⟩
  have := path_bound ht t hf hp t.paths.toFinset
    (fun x => List.mem_toFinset.mpr (t.path_mem_paths x))
  simpa only [List.toFinset_card_of_nodup t.nodup_paths, length_paths] using this

-- The three-bit seed needs strictly more leaves than it has cells.
private example {t : DecisionTree (Fin 3) (PartialAssignment (Fin 3))}
    (h : Identifies seedThree t) : seedThree.card < t.leafCount := by
  have ht : IsSelectorTree seedThree :=
    isSelectorTree_iff.mpr ⟨isPartition_seedThree, nonsingular_seedThree, by simp⟩
  have := ht.leafCount_lower_bound h
  rw [card_seedThree] at this ⊢
  omega

/-- Permuting and flipping input bits requires only relabelling queries and swapping branches. -/
private theorem relabel_inputs (t : DecisionTree α β) (e : α → ι) (b : α → Bool) :
    ∃ s : DecisionTree ι β, s.leafCount = t.leafCount ∧
      ∀ x, s.eval x = t.eval (fun i => x (e i) ^^ b i) := by
  induction t with
  | leaf y => exact ⟨.leaf y, rfl, fun _ => rfl⟩
  | node i _ _ ih₀ ih₁ =>
    obtain ⟨s₀, hc₀, hs₀⟩ := ih₀
    obtain ⟨s₁, hc₁, hs₁⟩ := ih₁
    cases hb : b i
    · refine ⟨.node (e i) s₀ s₁, by simp [leafCount, hc₀, hc₁], fun x => ?_⟩
      simp [hb, hs₀, hs₁]
    · refine ⟨.node (e i) s₁ s₀, by simp [leafCount, hc₀, hc₁, Nat.add_comm], fun x => ?_⟩
      cases hx : x (e i) <;> simp [hx, hb, hs₀, hs₁]

/-- The two copies of the edge `*01` are separated by the first query. -/
private def seedTree : DecisionTree (Fin 3) (PartialAssignment (Fin 3)) :=
  .node 0
    (.node 1
      (.node 2 (.leaf ![some false, some false, some false]) (.leaf ![none, some false, some true]))
      (.leaf ![some false, some true, none]))
    (.node 2
      (.leaf ![some true, none, some false])
      (.node 1 (.leaf ![none, some false, some true]) (.leaf ![some true, some true, some true])))

private theorem seedTree_identifies : Identifies seedThree seedTree := by
  unfold Identifies
  decide

private theorem identifies_reindex {t : DecisionTree ι (PartialAssignment ι)}
    (e : ι ≃ κ) (h : Identifies P t) :
    Identifies (reindex e P) ((t.mapQueries e).map (· ∘ e.symm)) := by
  intro x
  rw [eval_map, eval_mapQueries]
  obtain ⟨ht, ha⟩ := h (x ∘ e)
  refine ⟨mem_reindex.mpr ?_, ?_⟩
  · simpa [Function.comp_def] using ht
  · intro i b hi
    simpa using ha (e.symm i) b hi

/-- Six leaves per five cells suffice to identify the cells of any selector tree. -/
public theorem IsSelectorTree.exists_identifies (ht : IsSelectorTree P) :
    ∃ t, Identifies P t ∧ 5 * t.leafCount = 6 * P.card := by
  induction ht with
  | @leaf ι P x e he =>
    obtain ⟨s, hc, hs⟩ := relabel_inputs seedTree e.symm (x ∘ e.symm)
    refine ⟨s.map (fromSeed x e), ?_, ?_⟩
    · intro y
      rw [eval_map, hs]
      obtain ⟨hm, ha⟩ := seedTree_identifies (fun i => y (e.symm i) ^^ x (e.symm i))
      refine ⟨fromSeed_mem x e he hm, ?_⟩
      intro i b hi
      obtain ⟨c, hρ, hb⟩ := Option.map_eq_some_iff.mp hi
      have hy : (y i ^^ x i) = c := by simpa using ha (e i) c hρ
      rw [← hb, ← hy]
      cases y i <;> cases x i <;> rfl
    · rw [leafCount_map, hc, (of_eq_seedThree x e he).2.2]
      rfl
  | @node ι κ ν L R e _ _ ihL ihR =>
    obtain ⟨t₀, h₀, hc₀⟩ := ihL
    obtain ⟨t₁, h₁, hc₁⟩ := ihR
    let i₀ : κ → Option (κ ⊕ ν) := fun i => some (.inl i)
    let i₁ : ν → Option (κ ⊕ ν) := fun i => some (.inr i)
    let f₀ := fun (ρ : PartialAssignment κ) (i : Option (κ ⊕ ν)) =>
      i.elim (some false) (Sum.elim ρ fun _ => none)
    let f₁ := fun (ρ : PartialAssignment ν) (i : Option (κ ⊕ ν)) =>
      i.elim (some true) (Sum.elim (fun _ => none) ρ)
    let s := DecisionTree.node none ((t₀.mapQueries i₀).map f₀) ((t₁.mapQueries i₁).map f₁)
    have hs : Identifies (select L R) s := by
      intro x
      cases h : x none
      · obtain ⟨hm, ha⟩ := h₀ (x ∘ i₀)
        simp only [s, eval_node, h, Bool.cond_false, eval_map, eval_mapQueries]
        refine ⟨mem_select.mpr (.inl ⟨_, hm, rfl⟩), ?_⟩
        simpa [f₀, i₀, PartialAssignment.Agrees, Option.forall, Sum.forall, h] using ha
      · obtain ⟨hm, ha⟩ := h₁ (x ∘ i₁)
        simp only [s, eval_node, h, Bool.cond_true, eval_map, eval_mapQueries]
        refine ⟨mem_select.mpr (.inr ⟨_, hm, rfl⟩), ?_⟩
        simpa [f₁, i₁, PartialAssignment.Agrees, Option.forall, Sum.forall, h] using ha
    refine ⟨_, identifies_reindex e hs, ?_⟩
    simp only [s, leafCount_map, leafCount_mapQueries, leafCount, card_reindex, card_select]
    omega

end Cslib.BitString.SubcubePartition
