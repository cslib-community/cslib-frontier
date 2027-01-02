/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.ModelTheory.Graph
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.UpdateSimp

/-!
# Unordered `FO + MOD_2` undefinability of `k`-clique count parity (`#K_k mod 2`)

Equipping `GenFormula` with the unary parity quantifier `ModTwoQuant` (modular-quantifier logic
after [Nurmonen2000] and [Libkin2004], Chapter 8, Sections 8.1 and 8.4), we construct for any
`k ≥ 2` and any `v`-variable `FO + MOD_2` formula `φ` equal-sized finite graphs `G, H` on `Fin n`
(isolated vertices plus disjoint `K₂` edges joined to `k - 2` universal apexes) whose `k`-clique
counts are odd (`2r + 3`) versus even (`2r + 2`) yet on which `φ` agrees
(`exists_foModTwo_equiv_odd_even_cliqueCount`). Note that unary domain parity is directly definable
in `FO + MOD_2`, and this undefinability result applies specifically to `k`-clique count parity on
unordered finite graphs (not ordered graphs).

## Main definitions

* `Cslib.Logic.FO.FiniteVariable.ModTwoQuant`: quantifier tags (`∃` and unary `MOD_2`) for
  `FO + MOD_2`.
* `Cslib.Logic.FO.FiniteVariable.instExQuantTagModTwoQuant`,
  `Cslib.Logic.FO.FiniteVariable.instQuantifierModTwoQuant`,
  `Cslib.Logic.FO.FiniteVariable.instLawfulExQuantModTwoQuant`: extensional semantics of
  `ModTwoQuant` on finite domains.

## Main results

* `Cslib.Logic.FO.FiniteVariable.exists_foModTwo_equiv_odd_even_cliqueCount`: unordered
  `FO + MOD_2` undefinability of `k`-clique count parity (`#K_k mod 2`, `k ≥ 2`) at any variable
  count `v`.

## Implementation notes

* The separating family `apexMatchGraph n s e` partitions `Fin n` into `s` isolated vertices
  `[0, s)`, `e` disjoint `K₂` edges `[s, s + 2 * e)`, and `k - 2` universal apexes
  `[s + 2 * e, n)`. Every `k`-clique combines one `K₂` edge with all `k - 2` apexes, yielding
  `#K_k = e` (`card_cliqueFinset_apexMatchGraph`).
* Comparing `apexMatchGraph n s₁ e₁` and `apexMatchGraph n s₂ e₂` with shared apex boundary
  `s₁ + 2 * e₁ = s₂ + 2 * e₂` and `s₂ = s₁ + 2` (hence `e₁ = e₂ + 1`) preserves `FO + MOD_2`
  formulas of quantifier rank at most `r` whenever `r ≤ s₁, e₁, e₂`.
* For each quantifier step, `Fin n` is decomposed into five disjoint regions relative to the
  already-pebbled vertices `S`: `S`, `unpebbledApex`, `unpebbledMate`, `unpebbledPair`, and
  `unpebbledIso`. Truth values match bijectively on `S` and `unpebbledMate`, and are constant on
  each of the remaining three regions, whose cardinalities agree modulo `2` (equal on apexes,
  even on unpebbled pairs via the `pairMate` involution, and differing by `2` on isolates).

## References

* [J. Nurmonen, *Counting modulo quantifiers on finite structures*][Nurmonen2000]
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Chapter 8 (Sections 8.1 and 8.4)
-/

public section

namespace Cslib.Logic.FO.FiniteVariable

open FirstOrder Finset

/-! ### Unary parity quantifier `ModTwoQuant` -/

/-- Quantifier tag type for `FO + MOD_2`: existential `∃` and unary parity `Q_{MOD_2}`. -/
inductive ModTwoQuant : Type
  /-- Existential quantifier `∃`. -/
  | ex : ModTwoQuant
  /-- Unary parity quantifier `Q_{MOD_2}` ("an odd number of elements satisfy the formula"). -/
  | modTwo : ModTwoQuant
  deriving DecidableEq

/-- Distinguished existential quantifier tag for `ModTwoQuant`. -/
instance instExQuantTagModTwoQuant : ExQuantTag ModTwoQuant where
  exQuant := .ex

/-- Extensional semantics of `ModTwoQuant` on any finite domain `M`
(`modTwo p ↔ Odd (@Fintype.card {c : M // p c} (Fintype.ofFinite _))`, which agrees with
`Odd (Nat.card {c // p c})` and `Odd #(Finset.univ.filter ...)` on `Fintype`s). Restricted to
`[Finite M]` so the parity count enumerates a genuinely finite subtype. -/
instance instQuantifierModTwoQuant (M : Type*) [Finite M] : Quantifier ModTwoQuant M where
  eval
    | .ex, p => ∃ c, p c
    | .modTwo, p => Odd (@Fintype.card {c : M // p c} (Fintype.ofFinite {c : M // p c}))
  eval_congr q {p p'} h := by
    cases q with
    | ex => exact exists_congr h
    | modTwo =>
      change Odd (@Fintype.card {c : M // p c} (Fintype.ofFinite _)) ↔
        Odd (@Fintype.card {c : M // p' c} (Fintype.ofFinite _))
      rw [@Fintype.card_congr _ _ (Fintype.ofFinite _) (Fintype.ofFinite _)
        (Equiv.subtypeEquivRight h)]

/-- Lawfulness of the existential tag `ModTwoQuant.ex` on finite domains. -/
instance instLawfulExQuantModTwoQuant (M : Type*) [Finite M] : LawfulExQuant ModTwoQuant M where
  eval_exQuant _ := Iff.rfl

/-! ### Apex-plus-matching separating family `apexMatchGraph` -/

section ApexMatchGraph

/-- The graph on `Fin n` with `s` isolated vertices (`0 .. s - 1`), `e` disjoint `K₂` edges
(`s .. s + 2 * e - 1`), and `n - (s + 2 * e)` universal apexes (`s + 2 * e .. n - 1`) adjacent to
every other vertex. -/
private def apexMatchGraph (n s e : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧
    (s + 2 * e ≤ x.val ∨ s + 2 * e ≤ y.val ∨
      (s ≤ x.val ∧ s ≤ y.val ∧ (x.val - s) / 2 = (y.val - s) / 2))
  symm := ⟨by
    rintro x y ⟨hne, h | h | ⟨hx, hy, heq⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h)⟩
    · exact ⟨hne.symm, Or.inl h⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨hy, hx, heq.symm⟩)⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

private instance (n s e : ℕ) : DecidableRel (apexMatchGraph n s e).Adj :=
  fun _ _ => by
    unfold apexMatchGraph
    infer_instance

/-- The mate of a `K₂`-pair vertex in `apexMatchGraph n s e` (identity outside
`[s, s + 2 * e)`). -/
private def pairMate (n s e : ℕ) (x : Fin n) : Fin n :=
  if h : s ≤ x.val ∧ x.val < s + 2 * e ∧ s + 2 * e ≤ n then
    if hpar : (x.val - s) % 2 = 0 then
      ⟨x.val + 1, by
        obtain ⟨h1, h2, h3⟩ := h
        omega⟩
    else
      ⟨x.val - 1, by
        have hlt := x.isLt
        omega⟩
  else x

section PairMate

variable {n s e : ℕ}

private theorem pairMate_mem_pair (hn : s + 2 * e ≤ n) {x : Fin n}
    (hxs : s ≤ x.val) (hxlt : x.val < s + 2 * e) :
    s ≤ (pairMate n s e x).val ∧ (pairMate n s e x).val < s + 2 * e := by
  simp only [pairMate, hxs, hxlt, hn, and_self, ↓reduceDIte]
  split_ifs <;> dsimp only <;> omega

private theorem pairMate_ne (hn : s + 2 * e ≤ n) {x : Fin n}
    (hxs : s ≤ x.val) (hxlt : x.val < s + 2 * e) :
    pairMate n s e x ≠ x := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [pairMate, hxs, hxlt, hn, and_self, ↓reduceDIte] at hv
  split_ifs at hv <;> dsimp only at hv <;> omega

private theorem pairMate_invol (hn : s + 2 * e ≤ n) {x : Fin n}
    (hxs : s ≤ x.val) (hxlt : x.val < s + 2 * e) :
    pairMate n s e (pairMate n s e x) = x := by
  have hstep : (pairMate n s e x).val =
      if (x.val - s) % 2 = 0 then x.val + 1 else x.val - 1 := by
    simp only [pairMate, hxs, hxlt, hn, and_self, ↓reduceDIte]
    split_ifs <;> rfl
  ext
  obtain ⟨hm1, hm2⟩ := pairMate_mem_pair hn hxs hxlt
  rw [pairMate]
  simp only [hm1, hm2, hn, and_self, ↓reduceDIte]
  split_ifs at hstep ⊢ <;> dsimp only at * <;> omega

private theorem pairMate_div (hn : s + 2 * e ≤ n) {x : Fin n}
    (hxs : s ≤ x.val) (hxlt : x.val < s + 2 * e) :
    ((pairMate n s e x).val - s) / 2 = (x.val - s) / 2 := by
  simp only [pairMate, hxs, hxlt, hn, and_self, ↓reduceDIte]
  split_ifs <;> dsimp only <;> omega

private theorem pairMate_parity (hn : s + 2 * e ≤ n) {x : Fin n}
    (hxs : s ≤ x.val) (hxlt : x.val < s + 2 * e) :
    ((pairMate n s e x).val - s) % 2 = 0 ↔ (x.val - s) % 2 ≠ 0 := by
  simp only [pairMate, hxs, hxlt, hn, and_self, ↓reduceDIte]
  split_ifs <;> dsimp only <;> omega

private theorem adj_nonapex_iff_eq_pairMate (hn : s + 2 * e ≤ n) {x y : Fin n}
    (hxs : s ≤ x.val) (hxlt : x.val < s + 2 * e) (hy : y.val < s + 2 * e) :
    (apexMatchGraph n s e).Adj x y ↔ y = pairMate n s e x := by
  constructor
  · rintro ⟨hne, h1 | h2 | ⟨_, hys, hdiv⟩⟩
    · omega
    · omega
    · ext
      have hnev : x.val ≠ y.val := fun h => hne (Fin.ext h)
      simp only [pairMate, hxs, hxlt, hn, and_self, ↓reduceDIte]
      split_ifs <;> dsimp only <;> omega
  · rintro rfl
    exact ⟨(pairMate_ne hn hxs hxlt).symm,
      Or.inr (Or.inr ⟨hxs, (pairMate_mem_pair hn hxs hxlt).1, (pairMate_div hn hxs hxlt).symm⟩)⟩

end PairMate

private def apexSet (n s e : ℕ) : Finset (Fin n) :=
  univ.filter fun x => s + 2 * e ≤ x.val

private theorem mem_apexSet {n s e : ℕ} {x : Fin n} :
    x ∈ apexSet n s e ↔ s + 2 * e ≤ x.val := by
  simp [apexSet]

private theorem card_apexSet {k n s e : ℕ} (hn : s + 2 * e + (k - 2) = n) :
    #(apexSet n s e) = k - 2 := by
  rw [apexSet, Cslib.ForMathlib.Fin.card_filter_le_val]
  omega

private def mkApexClique {k n s e : ℕ} (hn : s + 2 * e + (k - 2) = n) (j : Fin e) :
    Finset (Fin n) :=
  insert (⟨s + 2 * j.val, by omega⟩ : Fin n)
    (insert (⟨s + 2 * j.val + 1, by omega⟩ : Fin n) (apexSet n s e))

private theorem mkApexClique_mem {k n s e : ℕ} (hk : 2 ≤ k) (hn : s + 2 * e + (k - 2) = n)
    (j : Fin e) :
    mkApexClique hn j ∈ (apexMatchGraph n s e).cliqueFinset k := by
  let v₀ : Fin n := ⟨s + 2 * j.val, by omega⟩
  let v₁ : Fin n := ⟨s + 2 * j.val + 1, by omega⟩
  have hv₀ : v₀.val = s + 2 * j.val := rfl
  have hv₁ : v₁.val = s + 2 * j.val + 1 := rfl
  have h0A : v₀ ∉ apexSet n s e := by
    rw [mem_apexSet]
    omega
  have h1A : v₁ ∉ apexSet n s e := by
    rw [mem_apexSet]
    omega
  have h01 : v₀ ≠ v₁ := fun h => by
    have hv := congrArg Fin.val h
    omega
  have hpair_adj : (apexMatchGraph n s e).Adj v₀ v₁ :=
    ⟨h01, Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)⟩
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hne
    simp only [mkApexClique, Finset.mem_coe, mem_insert, mem_apexSet] at hx hy
    rcases hx with rfl | rfl | hxA
    · rcases hy with rfl | rfl | hyA
      · exact absurd rfl hne
      · exact hpair_adj
      · exact ⟨hne, Or.inr (Or.inl hyA)⟩
    · rcases hy with rfl | rfl | hyA
      · exact hpair_adj.symm
      · exact absurd rfl hne
      · exact ⟨hne, Or.inr (Or.inl hyA)⟩
    · exact ⟨hne, Or.inl hxA⟩
  · change #(insert v₀ (insert v₁ (apexSet n s e))) = k
    have h01A : v₀ ∉ insert v₁ (apexSet n s e) := by simp [h01, h0A]
    have hAcard := card_apexSet hn
    finset_card

private theorem exists_eq_mkApexClique {k n s e : ℕ} (hk : 2 ≤ k)
    (hn : s + 2 * e + (k - 2) = n) {C : Finset (Fin n)}
    (hC : C ∈ (apexMatchGraph n s e).cliqueFinset k) :
    ∃ j : Fin e, mkApexClique hn j = C := by
  let A := apexSet n s e
  have hAcard : #A = k - 2 := card_apexSet hn
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hC
  -- Every `k`-clique has at least `2` vertices outside the `k - 2` apexes.
  have hCcard : #C = k := hC.2
  have hdiff_ge : 2 ≤ #(C \ A) := by finset_card
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < #(C \ A))
  have hnotA : ∀ z ∈ C \ A, z.val < s + 2 * e := fun z hz => by
    have hmem := (mem_sdiff.1 hz).2
    simp only [A, apexSet, mem_filter, mem_univ, true_and, not_le] at hmem
    exact hmem
  have hxlt := hnotA x hx
  have hylt := hnotA y hy
  have hadj := hC.1 (mem_sdiff.1 hx).1 (mem_sdiff.1 hy).1 hxy
  have hxs : s ≤ x.val := by
    rcases hadj.2 with h1 | h2 | ⟨hxs, _, _⟩ <;> omega
  -- Those non-apex vertices must lie inside the unique `K₂` pair `pairJ` containing `x`.
  let j : Fin e := ⟨(x.val - s) / 2, by omega⟩
  let pairJ : Finset (Fin n) :=
    {⟨s + 2 * j.val, by omega⟩, ⟨s + 2 * j.val + 1, by omega⟩}
  have hdiff_sub : C \ A ⊆ pairJ := by
    intro z hz
    have hzlt := hnotA z hz
    simp only [pairJ, mem_insert, mem_singleton, Fin.ext_iff, j]
    by_cases hzx : z = x
    · subst hzx
      omega
    · have hadjz := hC.1 (mem_sdiff.1 hx).1 (mem_sdiff.1 hz).1 (Ne.symm hzx)
      rcases hadjz.2 with h1 | h2 | ⟨_, hzs, hdiv⟩ <;> omega
  -- Cardinality forces `C \ A = pairJ` and `C ∩ A = A`.
  have hdiff_le : #(C \ A) ≤ 2 := (Finset.card_le_card hdiff_sub).trans Finset.card_le_two
  have hpair_card : #pairJ = 2 := by
    rw [Finset.card_pair]
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  have hdiff_eq_pair : C \ A = pairJ := Finset.eq_of_subset_of_card_le hdiff_sub (by omega)
  have hCA_eq : C ∩ A = A := by
    have hadd := Finset.card_sdiff_add_card_inter C A
    exact Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  refine ⟨j, ?_⟩
  have hCsplit : C = (C \ A) ∪ (C ∩ A) := (Finset.sdiff_union_inter C A).symm
  rw [hCsplit, hdiff_eq_pair, hCA_eq]
  ext z
  simp [mkApexClique, pairJ, A]

/-- Exact `k`-clique count of `apexMatchGraph n s e`: when `2 ≤ k` and `s + 2 * e + (k - 2) = n`,
the `k`-cliques are precisely the `e` unions of one `K₂` pair with all `k - 2` universal apexes. -/
private theorem card_cliqueFinset_apexMatchGraph {k n s e : ℕ} (hk : 2 ≤ k)
    (hn : s + 2 * e + (k - 2) = n) :
    #((apexMatchGraph n s e).cliqueFinset k) = e := by
  have hbij : #((apexMatchGraph n s e).cliqueFinset k) = #(univ : Finset (Fin e)) := by
    symm
    refine Finset.card_bij (fun j _ => mkApexClique hn j)
      (fun j _ => mkApexClique_mem hk hn j) ?_ (fun C hC => by
        obtain ⟨j, hj⟩ := exists_eq_mkApexClique hk hn hC
        exact ⟨j, mem_univ j, hj⟩)
    intro j₁ _ j₂ _ heq
    have hmem : (⟨s + 2 * j₁.val, by omega⟩ : Fin n) ∈ mkApexClique hn j₂ :=
      heq ▸ Finset.mem_insert_self _ _
    simp only [mkApexClique, mem_insert, mem_apexSet, Fin.mk.injEq] at hmem
    rcases hmem with h | h | h <;> exact Fin.ext (by omega)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

end ApexMatchGraph

/-! ### Five-region partition and orbit-matching quantifier transfer -/

section FoModTwoTransfer

/-- Two `Finset` images of the same index set have equal cardinality when the two maps have the
same kernel relation on that set. -/
private theorem card_image_eq_of_eq_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {F : Finset α} {f : α → β} {g : α → γ}
    (h : ∀ x ∈ F, ∀ y ∈ F, f x = f y ↔ g x = g y) :
    #(F.image f) = #(F.image g) := by
  refine Finset.card_bij (fun b hb => g (mem_image.1 hb).choose) ?_ ?_ ?_
  · intro b hb
    exact mem_image.2 ⟨_, (mem_image.1 hb).choose_spec.1, rfl⟩
  · intro b₁ hb₁ b₂ hb₂ heq
    have h1 := (mem_image.1 hb₁).choose_spec
    have h2 := (mem_image.1 hb₂).choose_spec
    rw [← h1.2, ← h2.2]
    exact (h _ h1.1 _ h2.1).2 heq
  · intro c hc
    rcases mem_image.1 hc with ⟨a, ha, rfl⟩
    refine ⟨f a, mem_image.2 ⟨a, ha, rfl⟩, ?_⟩
    have hch := (mem_image.1 (mem_image.2 ⟨a, ha, rfl⟩ : f a ∈ F.image f)).choose_spec
    exact (h _ hch.1 _ ha).1 hch.2

/-- Filtering two orbit-matched images by matching predicates gives equal cardinalities. -/
private theorem card_image_filter_eq {α β : Type*} [DecidableEq β]
    {E : Finset α} {a b : α → β} {P Q : β → Prop} [DecidablePred P] [DecidablePred Q]
    (heq : ∀ x ∈ E, ∀ y ∈ E, a x = a y ↔ b x = b y)
    (hpq : ∀ x ∈ E, P (a x) ↔ Q (b x)) :
    #((E.image a).filter P) = #((E.image b).filter Q) := by
  have h1 : (E.image a).filter P = (E.filter fun j => P (a j)).image a := by
    ext c
    simp only [mem_filter, mem_image]
    exact ⟨fun ⟨⟨j, hj, hja⟩, h⟩ => ⟨j, ⟨hj, hja ▸ h⟩, hja⟩,
      fun ⟨j, ⟨hj, h⟩, hja⟩ => ⟨⟨j, hj, hja⟩, hja ▸ h⟩⟩
  have h2 : (E.image b).filter Q = (E.filter fun j => P (a j)).image b := by
    ext d
    simp only [mem_filter, mem_image]
    exact ⟨fun ⟨⟨j, hj, hjb⟩, h⟩ => ⟨j, ⟨hj, (hpq j hj).2 (hjb ▸ h)⟩, hjb⟩,
      fun ⟨j, ⟨hj, h⟩, hjb⟩ => ⟨⟨j, hj, hjb⟩, hjb ▸ (hpq j hj).1 h⟩⟩
  rw [h1, h2]
  exact card_image_eq_of_eq_iff fun x hx y hy => heq x (mem_filter.1 hx).1 y (mem_filter.1 hy).1

/-- Elements outside `S` satisfying `P` have count `#(univ.filter P) - #(S.filter P)`. -/
private theorem card_filter_notMem_and {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (P : α → Prop) [DecidablePred P] :
    #(univ.filter fun c => c ∉ S ∧ P c) = #(univ.filter P) - #(S.filter P) := by
  have hsub : S.filter P ⊆ univ.filter P := Finset.filter_subset_filter _ (Finset.subset_univ S)
  have heq : (univ.filter fun c => c ∉ S ∧ P c) = (univ.filter P) \ (S.filter P) := by
    ext c
    simp only [mem_filter, mem_sdiff, mem_univ, true_and, not_and]
    tauto
  rw [heq, Finset.card_sdiff_of_subset hsub]

/-- Constant-predicate transfer across two finsets of matching non-emptiness and parity. -/
private theorem exists_and_mod_two_of_const {α : Type*} {U V : Finset α}
    {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hconst : ∀ x ∈ U, ∀ y ∈ V, p x ↔ q y)
    (hne : U.Nonempty ↔ V.Nonempty)
    (hpar : #U % 2 = #V % 2) :
    ((∃ x ∈ U, p x) ↔ (∃ y ∈ V, q y)) ∧
      #(U.filter p) % 2 = #(V.filter q) % 2 := by
  by_cases hU : U.Nonempty
  · have hV : V.Nonempty := hne.1 hU
    obtain ⟨x₀, hx₀⟩ := hU
    obtain ⟨y₀, hy₀⟩ := hV
    by_cases hp0 : p x₀
    · have hp : ∀ x ∈ U, p x := fun x hx => (hconst x hx y₀ hy₀).2 ((hconst x₀ hx₀ y₀ hy₀).1 hp0)
      have hq : ∀ y ∈ V, q y := fun y hy => (hconst x₀ hx₀ y hy).1 hp0
      rw [Finset.filter_true_of_mem hp, Finset.filter_true_of_mem hq]
      exact ⟨⟨fun _ => ⟨y₀, hy₀, hq y₀ hy₀⟩, fun _ => ⟨x₀, hx₀, hp0⟩⟩, hpar⟩
    · have hp : ∀ x ∈ U, ¬ p x := fun x hx hpx =>
        hp0 ((hconst x₀ hx₀ y₀ hy₀).2 ((hconst x hx y₀ hy₀).1 hpx))
      have hq : ∀ y ∈ V, ¬ q y := fun y hy hqy => hp0 ((hconst x₀ hx₀ y hy).2 hqy)
      rw [Finset.filter_false_of_mem hp, Finset.filter_false_of_mem hq]
      exact ⟨⟨fun ⟨x, hx, hpx⟩ => absurd hpx (hp x hx),
        fun ⟨y, hy, hqy⟩ => absurd hqy (hq y hy)⟩, rfl⟩
  · have hV : ¬ V.Nonempty := mt hne.2 hU
    rw [Finset.not_nonempty_iff_eq_empty] at hU hV
    subst hU
    subst hV
    simp

/-- Vertices pebbled by variables other than `i`. -/
private abbrev pebbledOther {n v : ℕ} (i : Fin v) (a : Fin v → Fin n) : Finset (Fin n) :=
  (univ.erase i).image a

/-- Region 2: unpebbled universal apexes of `apexMatchGraph n s e` outside `S`. -/
private def unpebbledApex (n s e : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => x ∉ S ∧ s + 2 * e ≤ x.val

/-- Region 3: unpebbled `K₂`-pair vertices whose mate lies in `S`. -/
private def unpebbledMate (n s e : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => x ∉ S ∧ s ≤ x.val ∧ x.val < s + 2 * e ∧ pairMate n s e x ∈ S

/-- Region 4: unpebbled `K₂`-pair vertices whose mate also lies outside `S`. -/
private def unpebbledPair (n s e : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => x ∉ S ∧ s ≤ x.val ∧ x.val < s + 2 * e ∧ pairMate n s e x ∉ S

/-- Region 5: unpebbled isolated vertices of `apexMatchGraph n s e` outside `S`. -/
private def unpebbledIso (n s : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => x ∉ S ∧ x.val < s

private theorem mem_unpebbledApex {n s e : ℕ} {S : Finset (Fin n)} {x : Fin n} :
    x ∈ unpebbledApex n s e S ↔ x ∉ S ∧ s + 2 * e ≤ x.val := by
  simp [unpebbledApex]

private theorem mem_unpebbledMate {n s e : ℕ} {S : Finset (Fin n)} {x : Fin n} :
    x ∈ unpebbledMate n s e S ↔
      x ∉ S ∧ s ≤ x.val ∧ x.val < s + 2 * e ∧ pairMate n s e x ∈ S := by
  simp [unpebbledMate]

private theorem mem_unpebbledPair {n s e : ℕ} {S : Finset (Fin n)} {x : Fin n} :
    x ∈ unpebbledPair n s e S ↔
      x ∉ S ∧ s ≤ x.val ∧ x.val < s + 2 * e ∧ pairMate n s e x ∉ S := by
  simp [unpebbledPair]

private theorem mem_unpebbledIso {n s : ℕ} {S : Finset (Fin n)} {x : Fin n} :
    x ∈ unpebbledIso n s S ↔ x ∉ S ∧ x.val < s := by
  simp [unpebbledIso]

private theorem unpebbledPair_nonempty {n s e : ℕ} (S : Finset (Fin n))
    (hse : s + 2 * e ≤ n) (hlt : #S < e) :
    (unpebbledPair n s e S).Nonempty := by
  let hit : Finset ℕ := (S.filter fun x => s ≤ x.val ∧ x.val < s + 2 * e).image
    fun x => (x.val - s) / 2
  have hhit_lt : #hit < #(Finset.range e) := by
    rw [Finset.card_range]
    calc #hit ≤ #(S.filter fun x => s ≤ x.val ∧ x.val < s + 2 * e) := Finset.card_image_le
      _ ≤ #S := Finset.card_filter_le _ _
      _ < e := hlt
  obtain ⟨j, hj, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hhit_lt
  rw [mem_range] at hj
  let x : Fin n := ⟨s + 2 * j, by omega⟩
  have hx_val : x.val = s + 2 * j := rfl
  have hxs : s ≤ x.val := by omega
  have hxlt : x.val < s + 2 * e := by omega
  have hx_not : x ∉ S := fun hxS => hjnot (mem_image.2
    ⟨x, mem_filter.2 ⟨hxS, hxs, hxlt⟩, by omega⟩)
  have hmx_not : pairMate n s e x ∉ S := fun hmxS => by
    have hmx := pairMate_mem_pair hse hxs hxlt
    have hdiv := pairMate_div hse hxs hxlt
    refine hjnot (mem_image.2 ⟨pairMate n s e x, mem_filter.2 ⟨hmxS, hmx⟩, ?_⟩)
    rw [hdiv]
    omega
  exact ⟨x, mem_unpebbledPair.2 ⟨hx_not, hxs, hxlt, hmx_not⟩⟩

private theorem unpebbledPair_card_mod_two {n s e : ℕ} (S : Finset (Fin n))
    (hse : s + 2 * e ≤ n) :
    #(unpebbledPair n s e S) % 2 = 0 := by
  let U := unpebbledPair n s e S
  have hmemU : ∀ c ∈ U, pairMate n s e c ∈ U := fun c hc => by
    obtain ⟨hcS, hcs, hclt, hcm⟩ := mem_unpebbledPair.1 hc
    obtain ⟨hm1, hm2⟩ := pairMate_mem_pair hse hcs hclt
    refine mem_unpebbledPair.2 ⟨hcm, hm1, hm2, ?_⟩
    rwa [pairMate_invol hse hcs hclt]
  -- Pair each even-offset element of `U` with its odd-offset mate via `pairMate`.
  let U₀ := U.filter fun c => (c.val - s) % 2 = 0
  let U₁ := U.filter fun c => (c.val - s) % 2 ≠ 0
  have hcard_eq : #U₀ = #U₁ := by
    refine Finset.card_bij (fun c _ => pairMate n s e c) ?_ ?_ ?_
    · intro c hc
      obtain ⟨hcU, hcpar⟩ := mem_filter.1 hc
      obtain ⟨_, hcs, hclt, _⟩ := mem_unpebbledPair.1 hcU
      exact mem_filter.2 ⟨hmemU c hcU, fun h0 => (pairMate_parity hse hcs hclt).1 h0 hcpar⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      obtain ⟨_, h1s, h1lt, _⟩ := mem_unpebbledPair.1 (mem_filter.1 hc₁).1
      obtain ⟨_, h2s, h2lt, _⟩ := mem_unpebbledPair.1 (mem_filter.1 hc₂).1
      have hinv := congrArg (pairMate n s e) heq
      rwa [pairMate_invol hse h1s h1lt, pairMate_invol hse h2s h2lt] at hinv
    · intro d hd
      obtain ⟨hdU, hdpar⟩ := mem_filter.1 hd
      obtain ⟨_, hds, hdlt, _⟩ := mem_unpebbledPair.1 hdU
      refine ⟨pairMate n s e d,
        mem_filter.2 ⟨hmemU d hdU, (pairMate_parity hse hds hdlt).2 hdpar⟩,
        pairMate_invol hse hds hdlt⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := U) (fun c => (c.val - s) % 2 = 0)
  change #U₀ + #U₁ = #U at hsplit
  change #U % 2 = 0
  omega

/-- Orbit-matching invariant between assignments into `apexMatchGraph n s₁ e₁` and
`apexMatchGraph n s₂ e₂` with common apex boundary `B = s₁ + 2 * e₁ = s₂ + 2 * e₂`. -/
private structure OrbitMatch {n v : ℕ} (s₁ e₁ s₂ e₂ : ℕ) (a b : Fin v → Fin n) : Prop where
  eq_iff : ∀ i j : Fin v, a i = a j ↔ b i = b j
  iso_iff : ∀ i : Fin v, (a i).val < s₁ ↔ (b i).val < s₂
  apex_iff : ∀ i : Fin v, s₁ + 2 * e₁ ≤ (a i).val ↔ s₂ + 2 * e₂ ≤ (b i).val
  adj_iff : ∀ i j : Fin v,
    (apexMatchGraph n s₁ e₁).Adj (a i) (a j) ↔ (apexMatchGraph n s₂ e₂).Adj (b i) (b j)

section OrbitMatchLemmas

variable {n s₁ e₁ s₂ e₂ v : ℕ}

private theorem OrbitMatch.symm {a b : Fin v → Fin n} (h : OrbitMatch s₁ e₁ s₂ e₂ a b) :
    OrbitMatch s₂ e₂ s₁ e₁ b a :=
  ⟨fun i j => (h.eq_iff i j).symm, fun i => (h.iso_iff i).symm,
    fun i => (h.apex_iff i).symm, fun i j => (h.adj_iff i j).symm⟩

private theorem OrbitMatch.pair_iff {a b : Fin v → Fin n} (h : OrbitMatch s₁ e₁ s₂ e₂ a b)
    (i : Fin v) :
    (s₁ ≤ (a i).val ∧ (a i).val < s₁ + 2 * e₁) ↔ (s₂ ≤ (b i).val ∧ (b i).val < s₂ + 2 * e₂) := by
  have hi := h.iso_iff i
  have ha := h.apex_iff i
  omega

private theorem OrbitMatch.update_of_mem {a b : Fin v → Fin n} (h : OrbitMatch s₁ e₁ s₂ e₂ a b)
    (i j₀ : Fin v) :
    OrbitMatch s₁ e₁ s₂ e₂ (Function.update a i (a j₀)) (Function.update b i (b j₀)) := by
  refine ⟨fun p q => ?_, fun p => ?_, fun p => ?_, fun p q => ?_⟩
  · by_cases hp : p = i <;> by_cases hq : q = i
    · simp [hp, hq]
    · update_simp [hp] using h.eq_iff j₀ q
    · update_simp [hq] using h.eq_iff p j₀
    · update_simp using h.eq_iff p q
  · by_cases hp : p = i
    · simp only [hp, Function.update_self]
      exact h.iso_iff j₀
    · update_simp using h.iso_iff p
  · by_cases hp : p = i
    · simp only [hp, Function.update_self]
      exact h.apex_iff j₀
    · update_simp using h.apex_iff p
  · by_cases hp : p = i <;> by_cases hq : q = i
    · simp [hp, hq]
    · update_simp [hp] using h.adj_iff j₀ q
    · update_simp [hq] using h.adj_iff p j₀
    · update_simp using h.adj_iff p q

private theorem OrbitMatch.update_of_fresh {a b : Fin v → Fin n} (h : OrbitMatch s₁ e₁ s₂ e₂ a b)
    (i : Fin v) {c d : Fin n}
    (hc : ∀ j : Fin v, j ≠ i → a j ≠ c)
    (hd : ∀ j : Fin v, j ≠ i → b j ≠ d)
    (hiso : c.val < s₁ ↔ d.val < s₂)
    (hapex : s₁ + 2 * e₁ ≤ c.val ↔ s₂ + 2 * e₂ ≤ d.val)
    (hadj : ∀ j : Fin v, j ≠ i →
      ((apexMatchGraph n s₁ e₁).Adj c (a j) ↔ (apexMatchGraph n s₂ e₂).Adj d (b j))) :
    OrbitMatch s₁ e₁ s₂ e₂ (Function.update a i c) (Function.update b i d) := by
  refine ⟨fun p q => ?_, fun p => ?_, fun p => ?_, fun p q => ?_⟩
  · by_cases hp : p = i <;> by_cases hq : q = i
    · simp [hp, hq]
    · update_simp [hp] using iff_of_false (hc q hq).symm (hd q hq).symm
    · update_simp [hq] using iff_of_false (hc p hp) (hd p hp)
    · update_simp using h.eq_iff p q
  · by_cases hp : p = i
    · simp only [hp, Function.update_self]
      exact hiso
    · update_simp using h.iso_iff p
  · by_cases hp : p = i
    · simp only [hp, Function.update_self]
      exact hapex
    · update_simp using h.apex_iff p
  · by_cases hp : p = i <;> by_cases hq : q = i
    · simp [hp, hq]
    · update_simp [hp] using hadj q hq
    · simp only [hq, Function.update_self, Function.update_of_ne hp]
      rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := apexMatchGraph n s₂ e₂)]
      exact hadj p hp
    · update_simp using h.adj_iff p q

private theorem pairMate_mem_of_orbitMatch
    (hBn : s₁ + 2 * e₁ ≤ n) (hBn₂ : s₂ + 2 * e₂ ≤ n)
    {E : Finset (Fin v)} {a b : Fin v → Fin n} (hm : OrbitMatch s₁ e₁ s₂ e₂ a b)
    {j : Fin v} (hjs : s₁ ≤ (a j).val) (hjlt : (a j).val < s₁ + 2 * e₁)
    (hmem : pairMate n s₂ e₂ (b j) ∈ E.image b) :
    pairMate n s₁ e₁ (a j) ∈ E.image a := by
  obtain ⟨hbjs, hbjlt⟩ := (hm.pair_iff j).1 ⟨hjs, hjlt⟩
  rcases mem_image.1 hmem with ⟨j', hj', heq⟩
  have hadjH : (apexMatchGraph n s₂ e₂).Adj (b j) (b j') :=
    (adj_nonapex_iff_eq_pairMate hBn₂ hbjs hbjlt
      (heq ▸ (pairMate_mem_pair hBn₂ hbjs hbjlt).2)).2 heq
  have hadjG : (apexMatchGraph n s₁ e₁).Adj (a j) (a j') := (hm.adj_iff j j').2 hadjH
  have hlt' : (a j').val < s₁ + 2 * e₁ := by
    have hnot : ¬ s₂ + 2 * e₂ ≤ (b j').val :=
      heq ▸ not_le_of_gt (pairMate_mem_pair hBn₂ hbjs hbjlt).2
    exact lt_of_not_ge (mt (hm.apex_iff j').1 hnot)
  exact mem_image.2 ⟨j', hj', (adj_nonapex_iff_eq_pairMate hBn hjs hjlt hlt').1 hadjG⟩

private theorem OrbitMatch.pairMate_notMem_iff
    (hBn : s₁ + 2 * e₁ ≤ n) (hBn₂ : s₂ + 2 * e₂ ≤ n)
    {E : Finset (Fin v)} {a b : Fin v → Fin n} (hm : OrbitMatch s₁ e₁ s₂ e₂ a b)
    {j : Fin v} (hjs : s₁ ≤ (a j).val) (hjlt : (a j).val < s₁ + 2 * e₁) :
    pairMate n s₁ e₁ (a j) ∉ E.image a ↔ pairMate n s₂ e₂ (b j) ∉ E.image b := by
  obtain ⟨hbjs, hbjlt⟩ := (hm.pair_iff j).1 ⟨hjs, hjlt⟩
  exact ⟨mt (pairMate_mem_of_orbitMatch hBn hBn₂ hm hjs hjlt),
    mt (pairMate_mem_of_orbitMatch hBn₂ hBn hm.symm hbjs hbjlt)⟩

private theorem OrbitMatch.adj_apex_iff_of_nonapex {a b : Fin v → Fin n}
    (hm : OrbitMatch s₁ e₁ s₂ e₂ a b)
    {c d : Fin n} (hc : c.val < s₁ + 2 * e₁) (hd : d.val < s₂ + 2 * e₂)
    {j : Fin v} (hap : s₁ + 2 * e₁ ≤ (a j).val) :
    (apexMatchGraph n s₁ e₁).Adj c (a j) ↔ (apexMatchGraph n s₂ e₂).Adj d (b j) := by
  have hap' := (hm.apex_iff j).1 hap
  have hne_c : c ≠ a j := fun h => by
    rw [← h] at hap
    omega
  have hne_d : d ≠ b j := fun h => by
    rw [← h] at hap'
    omega
  exact iff_of_true ⟨hne_c, Or.inr (Or.inl hap)⟩ ⟨hne_d, Or.inr (Or.inl hap')⟩

private theorem OrbitMatch.update_pairMate
    (hBn : s₁ + 2 * e₁ ≤ n) (hBn₂ : s₂ + 2 * e₂ ≤ n)
    (i : Fin v) {a b : Fin v → Fin n} (hm : OrbitMatch s₁ e₁ s₂ e₂ a b)
    {j : Fin v} (hjs : s₁ ≤ (a j).val) (hjlt : (a j).val < s₁ + 2 * e₁)
    (hnotG : pairMate n s₁ e₁ (a j) ∉ pebbledOther i a) :
    OrbitMatch s₁ e₁ s₂ e₂
      (Function.update a i (pairMate n s₁ e₁ (a j)))
      (Function.update b i (pairMate n s₂ e₂ (b j))) := by
  obtain ⟨hbjs, hbjlt⟩ := (hm.pair_iff j).1 ⟨hjs, hjlt⟩
  have hnotH := (hm.pairMate_notMem_iff hBn hBn₂ hjs hjlt).1 hnotG
  obtain ⟨hmc1, hmc2⟩ := pairMate_mem_pair hBn hjs hjlt
  obtain ⟨hmd1, hmd2⟩ := pairMate_mem_pair hBn₂ hbjs hbjlt
  refine hm.update_of_fresh i
    (fun l hl heq => hnotG (mem_image.2 ⟨l, mem_erase.2 ⟨hl, mem_univ l⟩, heq⟩))
    (fun l hl heq => hnotH (mem_image.2 ⟨l, mem_erase.2 ⟨hl, mem_univ l⟩, heq⟩))
    (iff_of_false (by omega) (by omega)) (iff_of_false (by omega) (by omega)) fun l _ => ?_
  by_cases hap : s₁ + 2 * e₁ ≤ (a l).val
  · exact hm.adj_apex_iff_of_nonapex hmc2 hmd2 hap
  · have hap' : ¬ s₂ + 2 * e₂ ≤ (b l).val := mt (hm.apex_iff l).2 hap
    rw [adj_nonapex_iff_eq_pairMate hBn hmc1 hmc2 (lt_of_not_ge hap),
      adj_nonapex_iff_eq_pairMate hBn₂ hmd1 hmd2 (lt_of_not_ge hap'),
      pairMate_invol hBn hjs hjlt, pairMate_invol hBn₂ hbjs hbjlt]
    exact hm.eq_iff l j

end OrbitMatchLemmas

private theorem unpebbledMate_eq_image {n s e v : ℕ} (hBn : s + 2 * e ≤ n)
    (E : Finset (Fin v)) (a : Fin v → Fin n) :
    unpebbledMate n s e (E.image a) =
      (E.filter fun j => s ≤ (a j).val ∧ (a j).val < s + 2 * e ∧
        pairMate n s e (a j) ∉ E.image a).image (fun j => pairMate n s e (a j)) := by
  ext c
  simp only [mem_unpebbledMate, mem_image, mem_filter]
  constructor
  · rintro ⟨hcnot, hcs, hclt, j, hj, heq⟩
    obtain ⟨hmc1, hmc2⟩ := pairMate_mem_pair hBn hcs hclt
    have hinv := pairMate_invol hBn hcs hclt
    rw [← heq] at hmc1 hmc2 hinv
    exact ⟨j, ⟨hj, hmc1, hmc2, hinv.symm ▸ hcnot⟩, hinv⟩
  · rintro ⟨j, ⟨hj, h1, h2, hnot⟩, rfl⟩
    obtain ⟨hmc1, hmc2⟩ := pairMate_mem_pair hBn h1 h2
    refine ⟨hnot, hmc1, hmc2, ?_⟩
    rw [pairMate_invol hBn h1 h2]
    exact ⟨j, hj, rfl⟩

section RegionTransfers

variable {n s₁ e₁ s₂ e₂ v : ℕ}

open Classical in
/-- Region 1 transfer: already-pebbled vertices have matching truth values and equal filtered
counts. -/
private theorem reg_pebbled_transfer (i : Fin v) (a b : Fin v → Fin n)
    (hm : OrbitMatch s₁ e₁ s₂ e₂ a b) (pG pH : Fin n → Prop)
    (hih : ∀ c d : Fin n,
      OrbitMatch s₁ e₁ s₂ e₂ (Function.update a i c) (Function.update b i d) → (pG c ↔ pH d)) :
    ((∃ c ∈ pebbledOther i a, pG c) ↔ (∃ d ∈ pebbledOther i b, pH d)) ∧
      #((pebbledOther i a).filter pG) = #((pebbledOther i b).filter pH) := by
  refine ⟨?_, card_image_filter_eq (fun x _ y _ => hm.eq_iff x y)
    (fun j _ => hih _ _ (hm.update_of_mem i j))⟩
  constructor
  · rintro ⟨c, hc, hpc⟩
    rcases mem_image.1 hc with ⟨j, hj, rfl⟩
    exact ⟨b j, mem_image.2 ⟨j, hj, rfl⟩, (hih _ _ (hm.update_of_mem i j)).1 hpc⟩
  · rintro ⟨d, hd, hpd⟩
    rcases mem_image.1 hd with ⟨j, hj, rfl⟩
    exact ⟨a j, mem_image.2 ⟨j, hj, rfl⟩, (hih _ _ (hm.update_of_mem i j)).2 hpd⟩

open Classical in
/-- Region 2 transfer: unpebbled universal apexes have equal count and identical truth value. -/
private theorem reg_apex_transfer (hB : s₁ + 2 * e₁ = s₂ + 2 * e₂)
    (i : Fin v) (a b : Fin v → Fin n) (hm : OrbitMatch s₁ e₁ s₂ e₂ a b)
    (pG pH : Fin n → Prop)
    (hih : ∀ c d : Fin n,
      OrbitMatch s₁ e₁ s₂ e₂ (Function.update a i c) (Function.update b i d) → (pG c ↔ pH d)) :
    ((∃ c ∈ unpebbledApex n s₁ e₁ (pebbledOther i a), pG c) ↔
      (∃ d ∈ unpebbledApex n s₂ e₂ (pebbledOther i b), pH d)) ∧
      #((unpebbledApex n s₁ e₁ (pebbledOther i a)).filter pG) % 2 =
        #((unpebbledApex n s₂ e₂ (pebbledOther i b)).filter pH) % 2 := by
  -- Both graphs have the same number of unpebbled apexes since `s₁ + 2 * e₁ = s₂ + 2 * e₂`.
  have hUA_card : #(unpebbledApex n s₁ e₁ (pebbledOther i a)) =
      #(unpebbledApex n s₂ e₂ (pebbledOther i b)) := by
    rw [unpebbledApex, unpebbledApex, card_filter_notMem_and, card_filter_notMem_and]
    have hpeb : #((pebbledOther i a).filter fun c => s₁ + 2 * e₁ ≤ c.val) =
        #((pebbledOther i b).filter fun d => s₂ + 2 * e₂ ≤ d.val) :=
      card_image_filter_eq (fun x _ y _ => hm.eq_iff x y) (fun j _ => hm.apex_iff j)
    rw [hpeb, hB]
  refine exists_and_mod_two_of_const ?_
    (by rw [← Finset.card_pos, ← Finset.card_pos, hUA_card]) (congrArg (· % 2) hUA_card)
  -- Any two unpebbled apexes extend `OrbitMatch` identically.
  intro c hc d hd
  obtain ⟨hcS, hcap⟩ := mem_unpebbledApex.1 hc
  obtain ⟨hdS, hdap⟩ := mem_unpebbledApex.1 hd
  refine hih c d (hm.update_of_fresh i
    (fun j hj heq => hcS (mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, heq⟩))
    (fun j hj heq => hdS (mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, heq⟩))
    (iff_of_false (by omega) (by omega)) (iff_of_true hcap hdap) fun j hj => ?_)
  have hne_c : c ≠ a j := fun h => hcS (mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, h.symm⟩)
  have hne_d : d ≠ b j := fun h => hdS (mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, h.symm⟩)
  exact iff_of_true ⟨hne_c, Or.inl hcap⟩ ⟨hne_d, Or.inl hdap⟩

open Classical in
/-- Region 3 transfer: unpebbled mates of singly-pebbled `K₂` pairs correspond bijectively. -/
private theorem reg_mate_transfer (hBn : s₁ + 2 * e₁ ≤ n) (hBn₂ : s₂ + 2 * e₂ ≤ n)
    (i : Fin v) (a b : Fin v → Fin n) (hm : OrbitMatch s₁ e₁ s₂ e₂ a b)
    (pG pH : Fin n → Prop)
    (hih : ∀ c d : Fin n,
      OrbitMatch s₁ e₁ s₂ e₂ (Function.update a i c) (Function.update b i d) → (pG c ↔ pH d)) :
    ((∃ c ∈ unpebbledMate n s₁ e₁ (pebbledOther i a), pG c) ↔
      (∃ d ∈ unpebbledMate n s₂ e₂ (pebbledOther i b), pH d)) ∧
      #((unpebbledMate n s₁ e₁ (pebbledOther i a)).filter pG) =
        #((unpebbledMate n s₂ e₂ (pebbledOther i b)).filter pH) := by
  let E : Finset (Fin v) := univ.erase i
  let Fm : Finset (Fin v) := E.filter fun j =>
    s₁ ≤ (a j).val ∧ (a j).val < s₁ + 2 * e₁ ∧ pairMate n s₁ e₁ (a j) ∉ pebbledOther i a
  -- Express both unpebbled-mate sets as images of the same index set `Fm`.
  have hUMg_eq : unpebbledMate n s₁ e₁ (pebbledOther i a) =
      Fm.image (fun j => pairMate n s₁ e₁ (a j)) := unpebbledMate_eq_image hBn E a
  have hFm_eq : Fm = E.filter fun j =>
      s₂ ≤ (b j).val ∧ (b j).val < s₂ + 2 * e₂ ∧ pairMate n s₂ e₂ (b j) ∉ pebbledOther i b := by
    ext j
    simp only [Fm, mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨h1, h2, hnot⟩
      obtain ⟨hb1, hb2⟩ := (hm.pair_iff j).1 ⟨h1, h2⟩
      exact ⟨hb1, hb2, (hm.pairMate_notMem_iff hBn hBn₂ h1 h2).1 hnot⟩
    · rintro ⟨h1, h2, hnot⟩
      obtain ⟨ha1, ha2⟩ := (hm.pair_iff j).2 ⟨h1, h2⟩
      exact ⟨ha1, ha2, (hm.pairMate_notMem_iff hBn hBn₂ ha1 ha2).2 hnot⟩
  have hUMh_eq : unpebbledMate n s₂ e₂ (pebbledOther i b) =
      Fm.image (fun j => pairMate n s₂ e₂ (b j)) := by
    rw [hFm_eq]
    exact unpebbledMate_eq_image hBn₂ E b
  -- Match predicates and kernel relations across `Fm`.
  have hp_iff : ∀ j ∈ Fm, pG (pairMate n s₁ e₁ (a j)) ↔ pH (pairMate n s₂ e₂ (b j)) :=
    fun j hj => by
      obtain ⟨hjs, hjlt, hjnot⟩ := (mem_filter.1 hj).2
      exact hih _ _ (hm.update_pairMate hBn hBn₂ i hjs hjlt hjnot)
  have hpair_eq : ∀ x ∈ Fm, ∀ y ∈ Fm,
      pairMate n s₁ e₁ (a x) = pairMate n s₁ e₁ (a y) ↔
        pairMate n s₂ e₂ (b x) = pairMate n s₂ e₂ (b y) := fun x hx y hy => by
    obtain ⟨hxs, hxlt, _⟩ := (mem_filter.1 hx).2
    obtain ⟨hys, hylt, _⟩ := (mem_filter.1 hy).2
    obtain ⟨hbxs, hbxlt⟩ := (hm.pair_iff x).1 ⟨hxs, hxlt⟩
    obtain ⟨hbys, hbylt⟩ := (hm.pair_iff y).1 ⟨hys, hylt⟩
    have hL : pairMate n s₁ e₁ (a x) = pairMate n s₁ e₁ (a y) ↔ a x = a y :=
      ⟨fun h => by
        have h' := congrArg (pairMate n s₁ e₁) h
        rwa [pairMate_invol hBn hxs hxlt, pairMate_invol hBn hys hylt] at h',
        congrArg _⟩
    have hR : pairMate n s₂ e₂ (b x) = pairMate n s₂ e₂ (b y) ↔ b x = b y :=
      ⟨fun h => by
        have h' := congrArg (pairMate n s₂ e₂) h
        rwa [pairMate_invol hBn₂ hbxs hbxlt, pairMate_invol hBn₂ hbys hbylt] at h',
        congrArg _⟩
    rw [hL, hR]
    exact hm.eq_iff x y
  rw [hUMg_eq, hUMh_eq]
  refine ⟨?_, card_image_filter_eq hpair_eq hp_iff⟩
  constructor
  · rintro ⟨c, hc, hpc⟩
    rcases mem_image.1 hc with ⟨j, hj, rfl⟩
    exact ⟨pairMate n s₂ e₂ (b j), mem_image.2 ⟨j, hj, rfl⟩, (hp_iff j hj).1 hpc⟩
  · rintro ⟨d, hd, hpd⟩
    rcases mem_image.1 hd with ⟨j, hj, rfl⟩
    exact ⟨pairMate n s₁ e₁ (a j), mem_image.2 ⟨j, hj, rfl⟩, (hp_iff j hj).2 hpd⟩

open Classical in
/-- Region 4 transfer: completely unpebbled `K₂` pairs are nonempty and even on both sides. -/
private theorem reg_pair_transfer (hBn : s₁ + 2 * e₁ ≤ n) (hBn₂ : s₂ + 2 * e₂ ≤ n)
    (i : Fin v) (a b : Fin v → Fin n) (hm : OrbitMatch s₁ e₁ s₂ e₂ a b)
    (he1 : #(pebbledOther i a) < e₁) (he2 : #(pebbledOther i b) < e₂)
    (pG pH : Fin n → Prop)
    (hih : ∀ c d : Fin n,
      OrbitMatch s₁ e₁ s₂ e₂ (Function.update a i c) (Function.update b i d) → (pG c ↔ pH d)) :
    ((∃ c ∈ unpebbledPair n s₁ e₁ (pebbledOther i a), pG c) ↔
      (∃ d ∈ unpebbledPair n s₂ e₂ (pebbledOther i b), pH d)) ∧
      #((unpebbledPair n s₁ e₁ (pebbledOther i a)).filter pG) % 2 =
        #((unpebbledPair n s₂ e₂ (pebbledOther i b)).filter pH) % 2 := by
  refine exists_and_mod_two_of_const ?_
    (iff_of_true (unpebbledPair_nonempty _ hBn he1) (unpebbledPair_nonempty _ hBn₂ he2))
    (by rw [unpebbledPair_card_mod_two _ hBn, unpebbledPair_card_mod_two _ hBn₂])
  intro c hc d hd
  obtain ⟨hcS, hcs, hclt, hcm⟩ := mem_unpebbledPair.1 hc
  obtain ⟨hdS, hds, hdlt, hdm⟩ := mem_unpebbledPair.1 hd
  refine hih c d (hm.update_of_fresh i
    (fun j hj heq => hcS (mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, heq⟩))
    (fun j hj heq => hdS (mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, heq⟩))
    (iff_of_false (by omega) (by omega)) (iff_of_false (by omega) (by omega)) fun j hj => ?_)
  by_cases hap : s₁ + 2 * e₁ ≤ (a j).val
  · exact hm.adj_apex_iff_of_nonapex hclt hdlt hap
  · have hap' : ¬ s₂ + 2 * e₂ ≤ (b j).val := mt (hm.apex_iff j).2 hap
    rw [adj_nonapex_iff_eq_pairMate hBn hcs hclt (lt_of_not_ge hap),
      adj_nonapex_iff_eq_pairMate hBn₂ hds hdlt (lt_of_not_ge hap')]
    exact iff_of_false
      (fun h => hcm (h ▸ mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, rfl⟩))
      (fun h => hdm (h ▸ mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, rfl⟩))

open Classical in
/-- Region 5 transfer: unpebbled isolates are nonempty on both sides and differ in count by `2`. -/
private theorem reg_iso_transfer (hBn : s₁ + 2 * e₁ ≤ n) (hBn₂ : s₂ + 2 * e₂ ≤ n)
    (hs : s₂ = s₁ + 2) (i : Fin v) (a b : Fin v → Fin n) (hm : OrbitMatch s₁ e₁ s₂ e₂ a b)
    (hs1 : #(pebbledOther i a) < s₁) (pG pH : Fin n → Prop)
    (hih : ∀ c d : Fin n,
      OrbitMatch s₁ e₁ s₂ e₂ (Function.update a i c) (Function.update b i d) → (pG c ↔ pH d)) :
    ((∃ c ∈ unpebbledIso n s₁ (pebbledOther i a), pG c) ↔
      (∃ d ∈ unpebbledIso n s₂ (pebbledOther i b), pH d)) ∧
      #((unpebbledIso n s₁ (pebbledOther i a)).filter pG) % 2 =
        #((unpebbledIso n s₂ (pebbledOther i b)).filter pH) % 2 := by
  -- Unpebbled isolates differ in count by `2` and are nonempty in both graphs.
  have hUI_card : #(unpebbledIso n s₂ (pebbledOther i b)) =
      #(unpebbledIso n s₁ (pebbledOther i a)) + 2 ∧
      0 < #(unpebbledIso n s₁ (pebbledOther i a)) := by
    rw [unpebbledIso, unpebbledIso, card_filter_notMem_and, card_filter_notMem_and,
      Fin.card_filter_val_lt_of_le (by omega), Fin.card_filter_val_lt_of_le (by omega)]
    have hpeb : #((pebbledOther i a).filter fun c => c.val < s₁) =
        #((pebbledOther i b).filter fun d => d.val < s₂) :=
      card_image_filter_eq (fun x _ y _ => hm.eq_iff x y) (fun j _ => hm.iso_iff j)
    have hle : #((pebbledOther i a).filter fun c => c.val < s₁) ≤ #(pebbledOther i a) :=
      Finset.card_filter_le _ _
    omega
  refine exists_and_mod_two_of_const ?_
    (iff_of_true (Finset.card_pos.1 hUI_card.2) (Finset.card_pos.1 (by omega))) (by omega)
  -- Any two unpebbled isolates extend `OrbitMatch` identically.
  intro c hc d hd
  obtain ⟨hcS, hciso⟩ := mem_unpebbledIso.1 hc
  obtain ⟨hdS, hdiso⟩ := mem_unpebbledIso.1 hd
  refine hih c d (hm.update_of_fresh i
    (fun j hj heq => hcS (mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, heq⟩))
    (fun j hj heq => hdS (mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, heq⟩))
    (iff_of_true hciso hdiso) (iff_of_false (by omega) (by omega)) fun j _ => ?_)
  by_cases hap : s₁ + 2 * e₁ ≤ (a j).val
  · exact hm.adj_apex_iff_of_nonapex (by omega) (by omega) hap
  · have hap' : ¬ s₂ + 2 * e₂ ≤ (b j).val := mt (hm.apex_iff j).2 hap
    refine iff_of_false ?_ ?_
    · rintro ⟨_, h1 | h2 | ⟨h3, _, _⟩⟩ <;> omega
    · rintro ⟨_, h1 | h2 | ⟨h3, _, _⟩⟩ <;> omega

end RegionTransfers

/-- Every vertex of `apexMatchGraph n s e` lies in one of the five partition regions relative to
a pebbled set `S`: pebbled, unpebbled apex, unpebbled mate of a pebbled pair vertex, unpebbled
pair vertex with unpebbled mate, or unpebbled isolate. -/
private theorem apexMatch_five_parts_cover (n s e : ℕ) (S : Finset (Fin n)) (c : Fin n) :
    c ∈ S ∨ c ∈ unpebbledApex n s e S ∨ c ∈ unpebbledMate n s e S ∨
      c ∈ unpebbledPair n s e S ∨ c ∈ unpebbledIso n s S := by
  by_cases h1 : c ∈ S
  · exact Or.inl h1
  · by_cases h2 : s + 2 * e ≤ c.val
    · exact Or.inr (Or.inl (mem_unpebbledApex.2 ⟨h1, h2⟩))
    · by_cases h3 : s ≤ c.val
      · by_cases h4 : pairMate n s e c ∈ S
        · exact Or.inr (Or.inr (Or.inl (mem_unpebbledMate.2 ⟨h1, h3, by omega, h4⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_unpebbledPair.2 ⟨h1, h3, by omega, h4⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_unpebbledIso.2 ⟨h1, by omega⟩))))

private theorem exists_apexMatch_five_parts_iff (n s e : ℕ) (S : Finset (Fin n))
    (P : Fin n → Prop) :
    (∃ c, P c) ↔
      (∃ c ∈ S, P c) ∨
      (∃ c ∈ unpebbledApex n s e S, P c) ∨
      (∃ c ∈ unpebbledMate n s e S, P c) ∨
      (∃ c ∈ unpebbledPair n s e S, P c) ∨
      (∃ c ∈ unpebbledIso n s S, P c) := by
  constructor
  · rintro ⟨c, hpc⟩
    rcases apexMatch_five_parts_cover n s e S c with h | h | h | h | h
    · exact Or.inl ⟨c, h, hpc⟩
    · exact Or.inr (Or.inl ⟨c, h, hpc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c, h, hpc⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, h, hpc⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, h, hpc⟩)))
  · rintro (⟨c, _, h⟩ | ⟨c, _, h⟩ | ⟨c, _, h⟩ | ⟨c, _, h⟩ | ⟨c, _, h⟩) <;> exact ⟨c, h⟩

open Classical in
private theorem card_subtype_apexMatch_five_parts (n s e : ℕ) (S : Finset (Fin n))
    (P : Fin n → Prop) :
    Nat.card {x : Fin n // P x} =
      #(S.filter P) +
      #((unpebbledApex n s e S).filter P) +
      #((unpebbledMate n s e S).filter P) +
      #((unpebbledPair n s e S).filter P) +
      #((unpebbledIso n s S).filter P) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have huniv : (univ : Finset (Fin n)) =
      (((S ∪ unpebbledApex n s e S) ∪ unpebbledMate n s e S) ∪ unpebbledPair n s e S) ∪
        unpebbledIso n s S := by
    ext x
    simp only [mem_univ, mem_union, true_iff]
    rcases apexMatch_five_parts_cover n s e S x with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hpart : univ.filter P =
      (((S.filter P ∪ (unpebbledApex n s e S).filter P) ∪
        (unpebbledMate n s e S).filter P) ∪
        (unpebbledPair n s e S).filter P) ∪
        (unpebbledIso n s S).filter P := by
    rw [huniv, Finset.filter_union, Finset.filter_union, Finset.filter_union, Finset.filter_union]
  rw [hpart]
  -- Each successive region is disjoint from the union of all earlier regions.
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · exact Finset.disjoint_left.2 fun _ hx1 hx2 =>
      (mem_unpebbledApex.1 (mem_filter.1 hx2).1).1 (mem_filter.1 hx1).1
  · refine Finset.disjoint_left.2 fun _ hx1 hx2 => ?_
    obtain ⟨hnotS, _, hlt, _⟩ := mem_unpebbledMate.1 (mem_filter.1 hx2).1
    rcases mem_union.1 hx1 with h1 | h2
    · exact hnotS (mem_filter.1 h1).1
    · have := (mem_unpebbledApex.1 (mem_filter.1 h2).1).2
      omega
  · refine Finset.disjoint_left.2 fun _ hx1 hx2 => ?_
    obtain ⟨hnotS, _, hlt, hnotM⟩ := mem_unpebbledPair.1 (mem_filter.1 hx2).1
    rcases mem_union.1 hx1 with h12 | h3
    · rcases mem_union.1 h12 with h1 | h2
      · exact hnotS (mem_filter.1 h1).1
      · have := (mem_unpebbledApex.1 (mem_filter.1 h2).1).2
        omega
    · obtain ⟨_, _, _, hm⟩ := mem_unpebbledMate.1 (mem_filter.1 h3).1
      exact hnotM hm
  · refine Finset.disjoint_left.2 fun _ hx1 hx2 => ?_
    obtain ⟨hnotS, hiso⟩ := mem_unpebbledIso.1 (mem_filter.1 hx2).1
    rcases mem_union.1 hx1 with h123 | h4
    · rcases mem_union.1 h123 with h12 | h3
      · rcases mem_union.1 h12 with h1 | h2
        · exact hnotS (mem_filter.1 h1).1
        · have := (mem_unpebbledApex.1 (mem_filter.1 h2).1).2
          omega
      · obtain ⟨_, hs, _, _⟩ := mem_unpebbledMate.1 (mem_filter.1 h3).1
        omega
    · obtain ⟨_, hs, _, _⟩ := mem_unpebbledPair.1 (mem_filter.1 h4).1
      omega

/-- Parameter invariants pairing `apexMatchGraph n s₁ e₁` and `apexMatchGraph n s₂ e₂` up to
pebble budget `r`: shared apex boundary, two extra isolates in the second graph, and at least `r`
isolates and `K₂` edges available in both graphs. -/
private structure ApexMatchParams (n r s₁ e₁ s₂ e₂ : ℕ) : Prop where
  boundary_eq : s₁ + 2 * e₁ = s₂ + 2 * e₂
  boundary_le : s₁ + 2 * e₁ ≤ n
  iso_step : s₂ = s₁ + 2
  budget_le_iso : r ≤ s₁
  budget_le_edges₁ : r ≤ e₁
  budget_le_edges₂ : r ≤ e₂

/-- Quantifier transfer step for `FO + MOD_2` on `apexMatchGraph n s₁ e₁` vs
`apexMatchGraph n s₂ e₂` given orbit-matched assignments with fewer than `r` pebbled vertices. -/
private theorem quant_step_apexMatch {n r s₁ e₁ s₂ e₂ v : ℕ}
    (hp : ApexMatchParams n r s₁ e₁ s₂ e₂) (q : ModTwoQuant) (i : Fin v)
    (a b : Fin v → Fin n) (hm : OrbitMatch s₁ e₁ s₂ e₂ a b)
    (hSa_lt : #(pebbledOther i a) < r) (pG pH : Fin n → Prop)
    (hih : ∀ c d : Fin n,
      OrbitMatch s₁ e₁ s₂ e₂ (Function.update a i c) (Function.update b i d) → (pG c ↔ pH d)) :
    Quantifier.eval q pG ↔ Quantifier.eval q pH := by
  classical
  have hBn₂ : s₂ + 2 * e₂ ≤ n := hp.boundary_eq ▸ hp.boundary_le
  have hSa_eq_Sb : #(pebbledOther i a) = #(pebbledOther i b) :=
    card_image_eq_of_eq_iff fun x _ y _ => hm.eq_iff x y
  obtain ⟨hex1, hcard1⟩ := reg_pebbled_transfer i a b hm pG pH hih
  obtain ⟨hex2, hcard2⟩ := reg_apex_transfer hp.boundary_eq i a b hm pG pH hih
  obtain ⟨hex3, hcard3⟩ := reg_mate_transfer hp.boundary_le hBn₂ i a b hm pG pH hih
  obtain ⟨hex4, hcard4⟩ := reg_pair_transfer hp.boundary_le hBn₂ i a b hm
    (lt_of_lt_of_le hSa_lt hp.budget_le_edges₁)
    (lt_of_lt_of_le (hSa_eq_Sb ▸ hSa_lt) hp.budget_le_edges₂) pG pH hih
  obtain ⟨hex5, hcard5⟩ := reg_iso_transfer hp.boundary_le hBn₂ hp.iso_step i a b hm
    (lt_of_lt_of_le hSa_lt hp.budget_le_iso) pG pH hih
  cases q with
  | ex =>
    change (∃ c, pG c) ↔ (∃ d, pH d)
    rw [exists_apexMatch_five_parts_iff n s₁ e₁ (pebbledOther i a) pG,
      exists_apexMatch_five_parts_iff n s₂ e₂ (pebbledOther i b) pH]
    exact or_congr hex1 (or_congr hex2 (or_congr hex3 (or_congr hex4 hex5)))
  | modTwo =>
    change Odd (@Fintype.card {c : Fin n // pG c} (Fintype.ofFinite _)) ↔
      Odd (@Fintype.card {d : Fin n // pH d} (Fintype.ofFinite _))
    rw [← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _),
      ← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _),
      card_subtype_apexMatch_five_parts n s₁ e₁ (pebbledOther i a) pG,
      card_subtype_apexMatch_five_parts n s₂ e₂ (pebbledOther i b) pH, Nat.odd_iff, Nat.odd_iff]
    omega

/-- Structural induction proving `FO + MOD_2` indistinguishability of `apexMatchGraph n s₁ e₁`
and `apexMatchGraph n s₂ e₂` at orbit-matched assignments within budget `r`. -/
private theorem realize_foModTwo_apexMatch_iff {n r s₁ e₁ s₂ e₂ v : ℕ}
    (hp : ApexMatchParams n r s₁ e₁ s₂ e₂) (ψ : GenFormula ModTwoQuant Language.graph v) :
    ∀ (a b : Fin v → Fin n),
      OrbitMatch s₁ e₁ s₂ e₂ a b →
      #(univ.image a) + ψ.quantifierRank ≤ r →
      ((letI := (apexMatchGraph n s₁ e₁).structure; ψ.Realize a) ↔
       (letI := (apexMatchGraph n s₂ e₂).structure; ψ.Realize b)) := by
  induction ψ with
  | falsum =>
    intro a b _ _
    simp only [GenFormula.realize_falsum]
  | equal i j =>
    intro a b hm _
    simp only [GenFormula.realize_equal]
    exact hm.eq_iff i j
  | rel R f =>
    intro a b hm _
    simp only [GenFormula.realize_rel]
    cases R
    exact hm.adj_iff (f 0) (f 1)
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    intro a b hm hbud
    simp only [GenFormula.quantifierRank_imp] at hbud
    simp only [GenFormula.realize_imp]
    exact imp_congr (ih₁ a b hm (by omega)) (ih₂ a b hm (by omega))
  | quant q i ψ' ih =>
    intro a b hm hbud
    simp only [GenFormula.quantifierRank_quant] at hbud
    simp only [GenFormula.realize_quant]
    have hSa_lt : #(pebbledOther i a) < r := by
      have hle : #(pebbledOther i a) ≤ #(univ.image a) :=
        Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset i univ))
      omega
    refine quant_step_apexMatch hp q i a b hm hSa_lt _ _ fun c d hcd => ?_
    refine ih _ _ hcd ?_
    have hsub : univ.image (Function.update a i c) ⊆ insert c (univ.image a) := by
      intro x hx
      rcases mem_image.1 hx with ⟨j, -, rfl⟩
      by_cases hji : j = i
      · subst hji
        simp
      · update_simp using Finset.mem_insert_of_mem (mem_image.2 ⟨j, mem_univ j, rfl⟩)
    finset_card [hsub]

end FoModTwoTransfer

/-- **Unordered `FO + MOD_2` undefinability of `k`-clique count parity (`#K_k mod 2`, `k ≥ 2`)**:
for every `k ≥ 2`, `v : ℕ`, and `v`-variable `FO + MOD_2` formula `φ` over unordered graphs, there
exist equal-size finite graphs `G, H` on `Fin n` with `#K_k(G)` odd and `#K_k(H)` even on which
`φ` agrees. -/
theorem exists_foModTwo_equiv_odd_even_cliqueCount {k v : ℕ} (hk : 2 ≤ k)
    (φ : GenFormula ModTwoQuant Language.graph v) :
    ∃ (n : ℕ) (hn : 0 < n) (G H : SimpleGraph (Fin n))
      (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
      Odd #(G.cliqueFinset k) ∧
      Even #(H.cliqueFinset k) ∧
      ((letI := G.structure; φ.Realize (fun _ => (⟨0, hn⟩ : Fin n))) ↔
       (letI := H.structure; φ.Realize (fun _ => (⟨0, hn⟩ : Fin n)))) := by
  let r := φ.quantifierRank + 1
  let s₁ := 2 * r + 1
  let e₁ := 2 * r + 3
  let s₂ := 2 * r + 3
  let e₂ := 2 * r + 2
  let n := k + 6 * r + 5
  have hn : 0 < n := by omega
  let G := apexMatchGraph n s₁ e₁
  let H := apexMatchGraph n s₂ e₂
  -- Verify `#K_k(G) = 2r + 3` is odd and `#K_k(H) = 2r + 2` is even.
  have hGcard : #(G.cliqueFinset k) = e₁ := card_cliqueFinset_apexMatchGraph hk (by omega)
  have hHcard : #(H.cliqueFinset k) = e₂ := card_cliqueFinset_apexMatchGraph hk (by omega)
  have hGodd : Odd #(G.cliqueFinset k) := by
    rw [hGcard]
    exact ⟨r + 1, by omega⟩
  have hHeven : Even #(H.cliqueFinset k) := by
    rw [hHcard]
    exact ⟨r + 1, by omega⟩
  -- The constant assignment at isolated vertex `0` satisfies `OrbitMatch` within budget `r`.
  let z₀ : Fin n := ⟨0, hn⟩
  have hz₀ : z₀.val = 0 := rfl
  have hm0 : OrbitMatch s₁ e₁ s₂ e₂ (fun _ : Fin v => z₀) (fun _ : Fin v => z₀) :=
    ⟨fun _ _ => Iff.rfl,
      fun _ => iff_of_true (by omega) (by omega),
      fun _ => iff_of_false (by omega) (by omega),
      fun _ _ => iff_of_false (G.loopless.irrefl _) (H.loopless.irrefl _)⟩
  have hbud0 : #(univ.image (fun _ : Fin v => z₀)) + φ.quantifierRank ≤ r := by
    have hsub : univ.image (fun _ : Fin v => z₀) ⊆ {z₀} := by
      intro x hx
      rcases mem_image.1 hx with ⟨_, -, rfl⟩
      exact mem_singleton_self _
    have hle : #(univ.image (fun _ : Fin v => z₀)) ≤ 1 :=
      (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
    omega
  have hparams : ApexMatchParams n r s₁ e₁ s₂ e₂ :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  exact ⟨n, hn, G, H, inferInstance, inferInstance, hGodd, hHeven,
    realize_foModTwo_apexMatch_iff hparams φ (fun _ => z₀) (fun _ => z₀) hm0 hbud0⟩

end Cslib.Logic.FO.FiniteVariable
