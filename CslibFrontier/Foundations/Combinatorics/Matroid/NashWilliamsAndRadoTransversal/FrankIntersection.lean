/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Matroid.Rank.ENat

import CslibFrontier.Algorithms.Lean.Matroid.Intersection
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Sum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frank's Pure-`ℤ` Weighted Two-Matroid Intersection Duality

Pure-`ℤ` (`assert_not_exists Real`), zero-LP weighted two-matroid intersection weight-splitting
and strong min–max duality theorems ([Frank1981]; [Edmonds1970]; [Krogdahl1977]; [Schrijver2003]),
stated directly on Mathlib's `Matroid` with arbitrary ground sets `M₁.E, M₂.E`.

## Main definitions

* `Cslib.Combinatorics.MatroidDuality.IsWeightOpt`,
  `Cslib.Combinatorics.MatroidDuality.IsCardWeightOpt`,
  `Cslib.Combinatorics.MatroidDuality.maxIndepWeight`: `ℤ`-weight optimality predicates and
  maximum independent-set weight.

## Main results

* `Cslib.Combinatorics.MatroidDuality.maxIndepWeight_le_iff`,
  `Cslib.Combinatorics.MatroidDuality.sum_le_maxIndepWeight`,
  `Cslib.Combinatorics.MatroidDuality.maxIndepWeight_eq_of_isWeightOpt`: basic properties of
  `maxIndepWeight`.
* `Cslib.Combinatorics.MatroidDuality.frank_card_weighted_matroid_intersection`,
  `Cslib.Combinatorics.MatroidDuality.frank_weighted_matroid_intersection`,
  `Cslib.Combinatorics.MatroidDuality.frank_maxWeight_eq_min_optSum`: fixed-cardinality and
  unconstrained pure-`ℤ` weight splitting and strong integer min–max duality.

## References

* [J. Edmonds, *Submodular Functions, Matroids, and Certain Polyhedra*][Edmonds1970]
* [A. Frank, *A Weighted Matroid Intersection Algorithm*][Frank1981] (*J. Algorithms* 2(4), 1981,
  pp. 328–336)
* [S. Krogdahl, *The Dependence Graph for Bases in Matroids*][Krogdahl1977] (*Discrete Math.*
  19(1), 1977, pp. 47–59)
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.MatroidDuality

open scoped BigOperators symmDiff
open Cslib.Algorithms.Lean.Matroid (IsCommonIndep indep_exchange_chain IsExchSource IsExchSink
  IsExchArc IsExchWalk IsExchAugWalk exists_separator_of_not_exists_exchAugWalk)

universe u

/-! ### Weight optimality predicates and `maxIndepWeight` -/

/-- `I` maximizes `∑ e ∈ J, w e` over all finite `M`-independent subsets `J : Finset E`. -/
@[expose] def IsWeightOpt {E : Type u} (M : Matroid E) (w : E → ℤ) (I : Finset E) : Prop :=
  M.Indep (I : Set E) ∧ ∀ J : Finset E, M.Indep (J : Set E) → ∑ e ∈ J, w e ≤ ∑ e ∈ I, w e

/-- `I` maximizes `∑ e ∈ J, w e` over all `k`-element `M`-independent subsets `J : Finset E`. -/
@[expose] def IsCardWeightOpt {E : Type u} (M : Matroid E) (w : E → ℤ) (k : ℕ)
    (I : Finset E) : Prop :=
  M.Indep (I : Set E) ∧ I.card = k ∧
    ∀ J : Finset E, M.Indep (J : Set E) → J.card = k → ∑ e ∈ J, w e ≤ ∑ e ∈ I, w e

/-- Maximum `w`-weight `max_{J ∈ ℐ(M)} ∑_{e ∈ J} w e` of a finite matroid `M` (attained by at
least `∅`, so `≥ 0`). -/
noncomputable def maxIndepWeight {E : Type u} (M : Matroid E) [M.Finite] (w : E → ℤ) : ℤ :=
  letI : DecidablePred fun J : Finset E => M.Indep (J : Set E) := Classical.decPred _
  (M.ground_finite.toFinset.powerset.filter fun J : Finset E => M.Indep (J : Set E)).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      (Finset.coe_empty (α := E)).symm ▸ M.empty_indep⟩⟩
    fun J => ∑ e ∈ J, w e

/-- `maxIndepWeight M w` is at most `c` iff every `M`-independent `Finset` has `w`-weight at most
`c`. -/
theorem maxIndepWeight_le_iff {E : Type u} {M : Matroid E} [M.Finite] {w : E → ℤ} {c : ℤ} :
    maxIndepWeight M w ≤ c ↔ ∀ J : Finset E, M.Indep (J : Set E) → ∑ e ∈ J, w e ≤ c := by
  let _ : DecidablePred fun J : Finset E => M.Indep (J : Set E) := Classical.decPred _
  dsimp only [maxIndepWeight]
  refine Finset.sup'_le_iff _ _ |>.trans ⟨fun h J hJ => ?_, fun h J hJ => ?_⟩
  · exact h J (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun e he =>
      M.ground_finite.mem_toFinset.mpr (hJ.subset_ground he), hJ⟩)
  · exact h J (Finset.mem_filter.mp hJ).2

/-- Every `M`-independent `Finset` has `w`-weight at most `maxIndepWeight M w`. -/
theorem sum_le_maxIndepWeight {E : Type u} {M : Matroid E} [M.Finite] (w : E → ℤ)
    {J : Finset E} (hJ : M.Indep (J : Set E)) :
    ∑ e ∈ J, w e ≤ maxIndepWeight M w :=
  (maxIndepWeight_le_iff.mp le_rfl) J hJ

/-- If `I` is `w`-optimal in `M`, then `maxIndepWeight M w` equals `∑ e ∈ I, w e`. -/
theorem maxIndepWeight_eq_of_isWeightOpt {E : Type u} {M : Matroid E} [M.Finite] {w : E → ℤ}
    {I : Finset E} (hOpt : IsWeightOpt M w I) :
    maxIndepWeight M w = ∑ e ∈ I, w e :=
  le_antisymm (maxIndepWeight_le_iff.mpr hOpt.2) (sum_le_maxIndepWeight w hOpt.1)

/-! ### Brualdi exchange, local swap optimality, and Krogdahl sorted exchange -/

private theorem isCardWeightOpt_add_const {E : Type u} {M : Matroid E} {w : E → ℤ} {k : ℕ}
    {I : Finset E} (c : ℤ) (h : IsCardWeightOpt M (fun e => w e + c) k I) :
    IsCardWeightOpt M w k I := by
  refine ⟨h.1, h.2.1, fun J hJ hJc => ?_⟩
  have hle := h.2.2 J hJ hJc
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hJc, h.2.1] at hle
  linarith

section BrualdiKrogdahl

variable {E : Type u} [DecidableEq E]

private theorem sum_insert_erase_eq {S : Finset E} {x y : E} (hx : x ∈ S) (hy : y ∉ S)
    (w : E → ℤ) : ∑ e ∈ insert y (S.erase x), w e = w y - w x + ∑ e ∈ S, w e := by
  rw [Finset.sum_insert fun h => hy (Finset.mem_of_mem_erase h), ← Finset.add_sum_erase S w hx]
  ring

private theorem isCardWeightOpt_swap_le {M : Matroid E} {w : E → ℤ} {k : ℕ} {I : Finset E}
    (hOpt : IsCardWeightOpt M w k I) {x y : E} (hxI : x ∈ I) (hyI : y ∉ I)
    (hind : M.Indep ((insert y (I.erase x) : Finset E) : Set E)) : w y ≤ w x := by
  have hle := hOpt.2.2 (insert y (I.erase x)) hind (by
    rw [Finset.card_insert_of_notMem (mt Finset.mem_of_mem_erase hyI),
      Finset.card_erase_add_one hxI, hOpt.2.1])
  linarith [sum_insert_erase_eq hxI hyI w]

private theorem brualdi_symm_exchange {M : Matroid E} {I J : Finset E}
    (hI : M.Indep (I : Set E)) (hJ : M.Indep (J : Set E)) (hcard : I.card = J.card)
    {y : E} (hyJ : y ∈ J) (hyI : y ∉ I) :
    ∃ x ∈ I \ J, M.Indep ((insert y (I.erase x) : Finset E) : Set E) ∧
      M.Indep ((insert x (J.erase y) : Finset E) : Set E) := by
  have hJe : M.Indep ((J.erase y : Finset E) : Set E) :=
    hJ.subset (Finset.coe_subset.mpr (Finset.erase_subset y J))
  by_cases hy_ind : M.Indep (insert y (I : Set E))
  · obtain ⟨x, hxI, hxJe, hx_ind⟩ :=
      hJe.augment_finset hI ((Finset.card_erase_lt_of_mem hyJ).trans_eq hcard.symm)
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hxI, fun hx =>
        hxJe (Finset.mem_erase.mpr ⟨fun hxy => hyI (hxy ▸ hxI), hx⟩)⟩,
      Finset.coe_insert y (I.erase x) ▸ hy_ind.subset
        (Set.insert_subset_insert (Finset.coe_subset.mpr (Finset.erase_subset x I))),
      by rwa [Finset.coe_insert]⟩
  · have hy_cl : y ∈ M.closure (I : Set E) :=
      hI.mem_closure_iff'.mpr ⟨hJ.subset_ground hyJ, fun h => (hy_ind h).elim⟩
    have hC := hI.fundCircuit_isCircuit hy_cl hyI
    have hyC : y ∈ M.fundCircuit y (I : Set E) := M.mem_fundCircuit y _
    obtain ⟨x, ⟨hxC, hxy⟩, hx_ncl⟩ := Set.not_subset.mp fun hsub =>
      Finset.notMem_erase y J ((hJe.mem_closure_iff'.mp
        (M.closure_subset_closure_of_subset_closure hsub
          ((hC.sdiff_singleton_isBasis hyC).subset_closure hyC))).2
        (by rwa [← Finset.coe_insert, Finset.insert_erase hyJ]))
    have hxI : x ∈ I :=
      (Set.mem_insert_iff.mp (M.fundCircuit_subset_insert y (I : Set E) hxC)).resolve_left hxy
    obtain ⟨hx_ind, hx_not_Je⟩ := (hJe.notMem_closure_iff (hI.subset_ground hxI)).mp hx_ncl
    refine ⟨x, Finset.mem_sdiff.mpr ⟨hxI, fun hx => hx_not_Je (Finset.mem_erase.mpr ⟨hxy, hx⟩)⟩,
      ?_, by rwa [Finset.coe_insert]⟩
    rw [Finset.coe_insert, Finset.coe_erase, Set.insert_sdiff_singleton_comm (Ne.symm hxy)]
    exact (hI.mem_fundCircuit_iff hy_cl hyI).mp hxC

private theorem isCardWeightOpt_of_forall_swap (M : Matroid E) (w : E → ℤ) {I : Finset E}
    (hI : M.Indep (I : Set E))
    (hswap : ∀ x ∈ I, ∀ y ∉ I,
      M.Indep ((insert y (I.erase x) : Finset E) : Set E) → w y ≤ w x) :
    IsCardWeightOpt M w I.card I := by
  refine ⟨hI, rfl, ?_⟩
  suffices ∀ (d : ℕ) (J : Finset E), M.Indep (J : Set E) → J.card = I.card → (J \ I).card = d →
      ∑ e ∈ J, w e ≤ ∑ e ∈ I, w e from fun J hJ hJc => this _ J hJ hJc rfl
  intro d
  induction d with
  | zero =>
    intro J _ hJcard hd
    rw [Finset.eq_of_subset_of_card_le
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)) hJcard.ge]
  | succ d ih =>
    intro J hJ hJcard hd
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (J \ I).card)
    obtain ⟨hyJ, hyI⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨x, hx, hsw1, hsw2⟩ := brualdi_symm_exchange hI hJ hJcard.symm hyJ hyI
    obtain ⟨hxI, hxJ⟩ := Finset.mem_sdiff.mp hx
    have hrec := ih (insert x (J.erase y)) hsw2
      (by rw [Finset.card_insert_of_notMem (mt Finset.mem_of_mem_erase hxJ),
        Finset.card_erase_add_one hyJ, hJcard])
      (by
        rw [show insert x (J.erase y) \ I = (J \ I).erase y from by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          aesop, Finset.card_erase_of_mem hy, hd]
        rfl)
    linarith [hswap x hxI y hyI hsw1, sum_insert_erase_eq hyJ hxJ w]

private theorem isCardWeightOpt_succ_of_swap_and_source (M : Matroid E) (u : E → ℤ)
    {I J : Finset E} {yStar : E} (hI : M.Indep (I : Set E))
    (hswap : ∀ x ∈ I, ∀ y ∉ I,
      M.Indep ((insert y (I.erase x) : Finset E) : Set E) → u y ≤ u x)
    (hsrc : ∀ y ∉ I, M.Indep ((insert y I : Finset E) : Set E) → u y ≤ 0)
    (hJ_card : J.card = I.card) (hJ_sum : ∑ e ∈ J, u e = ∑ e ∈ I, u e)
    (hyJ : yStar ∉ J) (hy_ind : M.Indep ((insert yStar J : Finset E) : Set E))
    (hy_wt : u yStar = 0) :
    IsCardWeightOpt M u (I.card + 1) (insert yStar J) := by
  have hI_opt := isCardWeightOpt_of_forall_swap M u hI hswap
  refine ⟨hy_ind, by rw [Finset.card_insert_of_notMem hyJ, hJ_card], fun K hK hK_card => ?_⟩
  obtain ⟨z, hzK, hzI, hz_ind⟩ := hI.augment_finset hK (by omega)
  have hKe_le := hI_opt.2.2 (K.erase z)
    (hK.subset (Finset.coe_subset.mpr (Finset.erase_subset z K))) (by finset_card)
  linarith [hsrc z hzI (by rwa [Finset.coe_insert]), Finset.add_sum_erase K u hzK,
    Finset.sum_insert (f := u) hyJ]

private theorem krogdahl_weighted_sorted_exchange (M : Matroid E) (u : E → ℤ) {I : Finset E}
    {y₀ : E} (hy₀_ind : M.Indep ((insert y₀ I : Finset E) : Set E))
    (hswap_le : ∀ x ∈ I, ∀ y ∉ I,
      M.Indep ((insert y (I.erase x) : Finset E) : Set E) → u y ≤ u x)
    {t : ℕ} (x y : Fin t → E) (hx_inj : Function.Injective x) (hy_inj : Function.Injective y)
    (hxI : ∀ i : Fin t, x i ∈ I) (hy_not : ∀ i : Fin t, y i ∉ insert y₀ I)
    (hy_dep : ∀ i : Fin t, ¬ M.Indep ((insert (y i) I : Finset E) : Set E))
    (hdiag : ∀ i : Fin t, M.Indep ((insert (y i) (I.erase (x i)) : Finset E) : Set E))
    (htight : ∀ i : Fin t, u (x i) = u (y i))
    (hno_zero_chord : ∀ i j : Fin t, u (x i) = u (x j) → i < j →
      ¬ M.Indep ((insert (y j) (I.erase (x i)) : Finset E) : Set E)) :
    M.Indep (((insert y₀ I \ Finset.univ.image x) ∪ Finset.univ.image y : Finset E) : Set E) := by
  let key (i : Fin t) : ℤ ×ₗ ℕ := toLex (u (x i), i.val)
  have hkey_inj : Function.Injective key := fun _ _ hab =>
    Fin.ext (congrArg (fun p : ℤ ×ₗ ℕ => (ofLex p).2) hab)
  let π : Equiv.Perm (Fin t) := Tuple.sort key
  have hπ_mono : StrictMono (key ∘ π) :=
    (Tuple.monotone_sort key).strictMono_of_injective (hkey_inj.comp π.injective)
  have himg_comp (f : Fin t → E) : Finset.univ.image (f ∘ π) = Finset.univ.image f := by
    rw [← Finset.image_image, Finset.image_univ_of_surjective π.surjective]
  have hchord : ∀ a b : Fin t, a < b →
      ¬ M.Indep ((insert (y (π b)) (I.erase (x (π a))) : Finset E) : Set E) := by
    intro a b hab hind
    have hsw := htight (π b) ▸ hswap_le (x (π a)) (hxI (π a)) (y (π b))
      (fun h => hy_not (π b) (Finset.mem_insert_of_mem h)) hind
    rcases Prod.Lex.toLex_lt_toLex.mp (hπ_mono hab) with hlt | ⟨hw_eq, htie⟩
    · omega
    · exact hno_zero_chord (π a) (π b) hw_eq htie hind
  simpa only [himg_comp] using indep_exchange_chain (x := x ∘ π) (y := y ∘ π) hy₀_ind
    (fun a => hxI (π a)) (hx_inj.comp π.injective) (fun a => hy_not (π a))
    (hy_inj.comp π.injective) (fun a => hy_dep (π a)) (fun a => hdiag (π a)) hchord

end BrualdiKrogdahl

/-! ### List-based weighted exchange walks and primal–dual augmentation -/

section WalkCosts

private theorem exists_min_bdd_pair {α : Type*} (P : α → Prop) (f : α → ℤ) (g : α → ℕ)
    (lb : ℤ) (hne : ∃ a, P a) (hlb : ∀ a, P a → lb ≤ f a) :
    ∃ a, P a ∧ (∀ b, P b → f a ≤ f b) ∧ (∀ b, P b → f b = f a → g a ≤ g b) := by
  let key (x : α) : ℕ ×ₗ ℕ := toLex ((f x - lb).toNat, g x)
  obtain ⟨a, ha, hmin⟩ := (InvImage.wf key wellFounded_lt).has_min {x | P x} hne
  refine ⟨a, ha, fun b hb => by_contra fun h => ?_, fun b hb heq => by_contra fun h => ?_⟩
  · have h1 := hlb b hb
    exact hmin b hb (Prod.Lex.toLex_lt_toLex.mpr (.inl (by omega)))
  · exact hmin b hb (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨by rw [heq], by omega⟩))

private theorem take_succ_ne_nil {α : Type*} {p : List α} {j : ℕ} (hj : j < p.length) :
    p.take (j + 1) ≠ [] :=
  List.ne_nil_of_length_pos (List.length_take.symm ▸ Nat.lt_min.mpr ⟨Nat.succ_pos j, by omega⟩)

private theorem drop_ne_nil {α : Type*} {p : List α} {j : ℕ} (hj : j < p.length) :
    p.drop j ≠ [] :=
  mt List.drop_eq_nil_iff.mp (by omega)

private theorem getLast_take_succ {α : Type*} {p : List α} {j : ℕ} (hj : j < p.length) :
    (p.take (j + 1)).getLast (take_succ_ne_nil hj) = p[j]'hj := by
  simp [List.getLast_eq_getElem, Nat.min_eq_left (Nat.succ_le_of_lt hj)]

private theorem isChain_append_of_arc {α : Type*} {R : α → α → Prop} {p q : List α}
    (hp : List.IsChain R p) (hq : List.IsChain R q)
    (hpne : p ≠ []) (hqne : q ≠ []) (harc : R (p.getLast hpne) (q.head hqne)) :
    List.IsChain R (p ++ q) :=
  List.IsChain.append hp hq fun _ hx _ hy => by
    rw [Option.mem_def, List.getLast?_eq_some_getLast hpne, Option.some.injEq] at hx
    rw [Option.mem_def, List.head?_eq_some_head hqne, Option.some.injEq] at hy
    exact hx ▸ hy ▸ harc

variable {E : Type u} [DecidableEq E]

private def exchArcCost (I : Finset E) (w₁ w₂ : E → ℤ) (u v : E) : ℤ :=
  if u ∈ I then w₁ u - w₁ v else w₂ v - w₂ u

private def walkArcCost (I : Finset E) (w₁ w₂ : E → ℤ) : List E → ℤ
  | [] | [_] => 0
  | u :: v :: t => exchArcCost I w₁ w₂ u v + walkArcCost I w₁ w₂ (v :: t)

private def srcCost (I : Finset E) (w₁ w₂ : E → ℤ) : List E → ℤ
  | [] => 0
  | y :: t => -w₁ y + walkArcCost I w₁ w₂ (y :: t)

private def augCost (I : Finset E) (w₁ w₂ : E → ℤ) (p : List E) : ℤ :=
  srcCost I w₁ w₂ p - (p.getLast?.map w₂).getD 0

private theorem srcCost_eq (I : Finset E) (w₁ w₂ : E → ℤ) {p : List E} (hne : p ≠ []) :
    srcCost I w₁ w₂ p = -w₁ (p.head hne) + walkArcCost I w₁ w₂ p :=
  match p, hne with | _ :: _, _ => rfl

private theorem augCost_eq (I : Finset E) (w₁ w₂ : E → ℤ) {p : List E} (hne : p ≠ []) :
    augCost I w₁ w₂ p = srcCost I w₁ w₂ p - w₂ (p.getLast hne) := by
  simp [augCost, List.getLast?_eq_some_getLast hne]

private theorem walkArcCost_append_cons (I : Finset E) (w₁ w₂ : E → ℤ)
    {p : List E} (hne : p ≠ []) (v : E) (t : List E) :
    walkArcCost I w₁ w₂ (p ++ v :: t) =
      walkArcCost I w₁ w₂ p + exchArcCost I w₁ w₂ (p.getLast hne) v +
        walkArcCost I w₁ w₂ (v :: t) := by
  match p with
  | [] => exact absurd rfl hne
  | [_] => simp [walkArcCost]
  | _ :: w :: rest =>
    have ih := walkArcCost_append_cons I w₁ w₂ (List.cons_ne_nil w rest) v t
    simp only [List.cons_append, walkArcCost, List.getLast_cons (List.cons_ne_nil w rest)] at ih ⊢
    linarith

private theorem srcCost_take_add_drop (I : Finset E) (w₁ w₂ : E → ℤ)
    {p : List E} {j : ℕ} (hj : j < p.length) :
    srcCost I w₁ w₂ p = srcCost I w₁ w₂ (p.take (j + 1)) + walkArcCost I w₁ w₂ (p.drop j) := by
  match j, p with
  | 0, [] => exact absurd hj (Nat.not_lt_zero _)
  | 0, _ :: _ => simp [srcCost, walkArcCost]
  | k + 1, p =>
    have hne := take_succ_ne_nil (p := p) (j := k) (by omega)
    have h1 := walkArcCost_append_cons I w₁ w₂ hne (p[k + 1]'hj) (p.drop (k + 2))
    have h2 := walkArcCost_append_cons I w₁ w₂ hne (p[k + 1]'hj) []
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop] at h1
    rw [← List.take_succ_eq_append_getElem hj, walkArcCost, add_zero] at h2
    rw [srcCost_eq I w₁ w₂ (List.ne_nil_of_length_pos (by omega)),
      srcCost_eq I w₁ w₂ (take_succ_ne_nil hj), List.head_take]
    linarith

private theorem srcCost_take_succ (I : Finset E) (w₁ w₂ : E → ℤ)
    {p : List E} {r : ℕ} (hr : r + 1 < p.length) :
    srcCost I w₁ w₂ (p.take (r + 2)) =
      srcCost I w₁ w₂ (p.take (r + 1)) +
        exchArcCost I w₁ w₂ (p[r]'(by omega)) (p[r + 1]'hr) := by
  have hne := take_succ_ne_nil (p := p) (j := r) (by omega)
  have h := walkArcCost_append_cons I w₁ w₂ hne (p[r + 1]'hr) []
  rw [← List.take_succ_eq_append_getElem hr, getLast_take_succ (by omega), walkArcCost,
    add_zero] at h
  rw [srcCost_eq I w₁ w₂ (take_succ_ne_nil hr), srcCost_eq I w₁ w₂ hne,
    List.head_take, List.head_take]
  linarith

private theorem symmDiff_of_alt_walk {I : Finset E} {p : List E} {t : ℕ}
    (hlen : p.length = 2 * t + 1) (hnodup : p.Nodup)
    (hpar : ∀ r (hr : r < p.length), (p[r]'hr ∈ I ↔ r % 2 = 1)) :
    let y₀ : E := p[0]'(by omega)
    let x : Fin t → E := fun i => p[2 * i.val + 1]'(by omega)
    let y : Fin t → E := fun i => p[2 * i.val + 2]'(by omega)
    let J : Finset E := (I \ Finset.univ.image x) ∪ Finset.univ.image y
    I ∆ p.toFinset = insert y₀ J ∧ y₀ ∉ J ∧ y₀ ∉ Finset.univ.image x ∧
      (∀ i, x i ∈ I) ∧ (∀ i, y i ∉ I) ∧ Function.Injective x ∧ Function.Injective y ∧
      (∀ i, y i ∉ insert y₀ I) ∧ J.card = I.card ∧
      ∀ w : E → ℤ, (∀ i, w (x i) = w (y i)) → ∑ e ∈ J, w e = ∑ e ∈ I, w e := by
  intro y₀ x y J
  have hxI (i : Fin t) : x i ∈ I := (hpar _ _).mpr (by omega)
  have hnotI {r : ℕ} (hr : r < p.length) (he : r % 2 = 0) : p[r]'hr ∉ I :=
    fun h => absurd ((hpar r hr).mp h) (by omega)
  have hy_notI (i : Fin t) : y i ∉ I := hnotI (by omega) (by omega)
  have hy₀_notI : y₀ ∉ I := hnotI (by omega) rfl
  have hx_inj : Function.Injective x := fun _ _ h =>
    Fin.ext (Nat.mul_left_cancel two_pos (Nat.add_right_cancel (hnodup.getElem_inj_iff.mp h)))
  have hy_inj : Function.Injective y := fun _ _ h =>
    Fin.ext (Nat.mul_left_cancel two_pos (Nat.add_right_cancel (hnodup.getElem_inj_iff.mp h)))
  have hy_not (i : Fin t) : y i ∉ insert y₀ I := fun h => (Finset.mem_insert.mp h).elim
    (fun heq => Nat.succ_ne_zero _ (hnodup.getElem_inj_iff.mp heq)) (hy_notI i)
  have hx_sub_I : Finset.univ.image x ⊆ I := Finset.image_subset_iff.mpr fun i _ => hxI i
  have hdisj_J : Disjoint (I \ Finset.univ.image x) (Finset.univ.image y) :=
    Finset.disjoint_left.mpr fun _ hz1 hz2 => Exists.elim (Finset.mem_image.mp hz2)
      fun i ⟨_, hi⟩ => hy_notI i (hi ▸ (Finset.mem_sdiff.mp hz1).1)
  have hy₀_not_J : y₀ ∉ J := fun hm => (Finset.mem_union.mp hm).elim
    (fun h => hy₀_notI (Finset.mem_sdiff.mp h).1)
    fun h => Exists.elim (Finset.mem_image.mp h) fun i ⟨_, hi⟩ =>
      hy_not i (hi ▸ Finset.mem_insert_self _ _)
  have hmem_p (a : E) : a ∈ p ↔ a = y₀ ∨ (∃ i, x i = a) ∨ ∃ i, y i = a := by
    refine ⟨fun hap => ?_, by rintro (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩) <;> exact List.getElem_mem _⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hap
    rcases Nat.even_or_odd' r with ⟨_ | s, rfl | rfl⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨⟨0, by omega⟩, rfl⟩)
    · exact .inr (.inr ⟨⟨s, by omega⟩, rfl⟩)
    · exact .inr (.inl ⟨⟨s + 1, by omega⟩, rfl⟩)
  have hsymm : I ∆ p.toFinset = insert y₀ J := by
    ext a
    simp only [J, Finset.mem_symmDiff, List.mem_toFinset, hmem_p, Finset.mem_insert,
      Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
    by_cases haI : a ∈ I
    · simp [haI, show a ≠ y₀ from fun h => hy₀_notI (h ▸ haI),
        show ¬∃ i, y i = a from fun ⟨i, hi⟩ => hy_notI i (hi ▸ haI)]
    · simp [haI, show ¬∃ i, x i = a from fun ⟨i, hi⟩ => haI (hi ▸ hxI i)]
  have hJ_card : J.card = I.card := by
    finset_card [Finset.card_image_of_injective _ hx_inj, Finset.card_image_of_injective _ hy_inj]
  refine ⟨hsymm, hy₀_not_J, fun h => hy₀_notI (hx_sub_I h), hxI, hy_notI, hx_inj, hy_inj, hy_not,
    hJ_card, fun w htight => ?_⟩
  rw [Finset.sum_union hdisj_J, ← Finset.sum_sdiff hx_sub_I,
    Finset.sum_image fun _ _ _ _ h => hy_inj h, Finset.sum_image fun _ _ _ _ h => hx_inj h]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (htight i).symm

end WalkCosts

section ExchangeWalks

variable {E : Type u} [Fintype E] [DecidableEq E]

private def SrcWalk (M₁ M₂ : Matroid E) (I : Finset E) (v : E) (q : List E) : Prop :=
  ∃ hne : q ≠ [], IsExchSource M₁ Finset.univ I (q.head hne) ∧
    q.getLast hne = v ∧ List.IsChain (IsExchArc M₁ M₂ Finset.univ I) q

private structure IsMinAugWalk (M₁ M₂ : Matroid E) (I : Finset E) (w₁ w₂ : E → ℤ)
    (p : List E) : Prop where
  aug : IsExchAugWalk M₁ M₂ Finset.univ I p
  min_cost : ∀ q : List E, IsExchAugWalk M₁ M₂ Finset.univ I q →
    augCost I w₁ w₂ p ≤ augCost I w₁ w₂ q
  min_len : ∀ q : List E, IsExchAugWalk M₁ M₂ Finset.univ I q →
    augCost I w₁ w₂ q = augCost I w₁ w₂ p → p.length ≤ q.length

section WalkProps

variable {M₁ M₂ : Matroid E} {I : Finset E}

private theorem isExchArc_swap {u v : E} :
    IsExchArc M₂ M₁ Finset.univ I v u ↔ IsExchArc M₁ M₂ Finset.univ I u v := by
  unfold IsExchArc
  constructor <;> rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
  exacts [.inr ⟨h₂, h₁, h₃⟩, .inl ⟨h₂, h₁, h₃⟩, .inr ⟨h₂, h₁, h₃⟩, .inl ⟨h₂, h₁, h₃⟩]

private theorem isExchAugWalk_reverse {p : List E}
    (hp : IsExchAugWalk M₁ M₂ Finset.univ I p) :
    IsExchAugWalk M₂ M₁ Finset.univ I p.reverse := by
  obtain ⟨hne, hX1, hX2, _, hch⟩ := hp
  refine ⟨List.reverse_ne_nil_iff.mpr hne, by simpa [IsExchSource, IsExchSink] using hX2,
    by simpa [IsExchSource, IsExchSink] using hX1, fun _ _ => Finset.mem_univ _,
    List.isChain_reverse.mpr (hch.imp fun _ _ h => isExchArc_swap.mpr h)⟩

private theorem isExchWalk_parity {p : List E}
    (hch : List.IsChain (IsExchArc M₁ M₂ Finset.univ I) p) (hne : p ≠ []) (h0 : p.head hne ∉ I) :
    ∀ r (hr : r < p.length), (p[r]'hr ∈ I ↔ r % 2 = 1)
  | 0, _ => by simpa [List.head_eq_getElem] using h0
  | r + 1, hr => by
    have hprev := isExchWalk_parity hch hne h0 r (by omega)
    rcases List.IsChain.getElem hch r hr with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · simp only [(Finset.mem_sdiff.mp h2).2, false_iff]
      have := hprev.mp h1
      omega
    · simp only [h2, true_iff]
      have : r % 2 ≠ 1 := fun h => (Finset.mem_sdiff.mp h1).2 (hprev.mpr h)
      omega

variable {w₁ w₂ : E → ℤ}

private theorem SrcWalk.snoc {u v : E} {q : List E}
    (hq : SrcWalk M₁ M₂ I u q) (harc : IsExchArc M₁ M₂ Finset.univ I u v) :
    SrcWalk M₁ M₂ I v (q ++ [v]) ∧
      srcCost I w₁ w₂ (q ++ [v]) = srcCost I w₁ w₂ q + exchArcCost I w₁ w₂ u v := by
  obtain ⟨hqne, hq1, hqlast, hqch⟩ := hq
  have hne' : q ++ [v] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  refine ⟨⟨hne', by rwa [List.head_append_of_ne_nil hqne], by simp,
    isChain_append_of_arc hqch (List.isChain_singleton v) hqne (List.cons_ne_nil _ _)
      (by rwa [hqlast, List.head_cons])⟩, ?_⟩
  rw [srcCost_eq I w₁ w₂ hne', srcCost_eq I w₁ w₂ hqne, List.head_append_of_ne_nil hqne,
    walkArcCost_append_cons I w₁ w₂ hqne v [], walkArcCost, add_zero, hqlast, add_assoc]

private theorem exchArcCost_nonneg {k : ℕ}
    (hOpt₁ : IsCardWeightOpt M₁ w₁ k I) (hOpt₂ : IsCardWeightOpt M₂ w₂ k I)
    {u v : E} (harc : IsExchArc M₁ M₂ Finset.univ I u v) : 0 ≤ exchArcCost I w₁ w₂ u v := by
  rcases harc with ⟨huI, hvI, hind₁⟩ | ⟨huI, hvI, hind₂⟩
  · simp only [exchArcCost, huI, ↓reduceIte]
    linarith [isCardWeightOpt_swap_le hOpt₁ huI (Finset.mem_sdiff.mp hvI).2 hind₁]
  · simp only [exchArcCost, (Finset.mem_sdiff.mp huI).2, ↓reduceIte]
    linarith [isCardWeightOpt_swap_le hOpt₂ hvI (Finset.mem_sdiff.mp huI).2 hind₂]

private theorem walkArcCost_nonneg {k : ℕ}
    (hOpt₁ : IsCardWeightOpt M₁ w₁ k I) (hOpt₂ : IsCardWeightOpt M₂ w₂ k I)
    {p : List E} (hch : List.IsChain (IsExchArc M₁ M₂ Finset.univ I) p) :
    0 ≤ walkArcCost I w₁ w₂ p := by
  match p with
  | [] | [_] => exact le_rfl
  | u :: v :: t =>
    rw [List.isChain_cons_cons] at hch
    exact add_nonneg (exchArcCost_nonneg hOpt₁ hOpt₂ hch.1)
      (walkArcCost_nonneg hOpt₁ hOpt₂ hch.2)

private theorem walkArcCost_reverse {p : List E}
    (hch : List.IsChain (IsExchArc M₁ M₂ Finset.univ I) p) :
    walkArcCost I w₂ w₁ p.reverse = walkArcCost I w₁ w₂ p := by
  match p with
  | [] | [_] => rfl
  | u :: v :: t =>
    rw [List.isChain_cons_cons] at hch
    have hne : (v :: t).reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)
    have hswap : exchArcCost I w₂ w₁ v u = exchArcCost I w₁ w₂ u v := by
      rcases hch.1 with ⟨huI, hvI, _⟩ | ⟨huI, hvI, _⟩
      · simp [exchArcCost, huI, (Finset.mem_sdiff.mp hvI).2]
      · simp [exchArcCost, (Finset.mem_sdiff.mp huI).2, hvI]
    rw [List.reverse_cons, walkArcCost_append_cons I w₂ w₁ hne u [], walkArcCost, add_zero,
      List.getLast_reverse, List.head_cons, hswap, walkArcCost_reverse hch.2, walkArcCost, add_comm]

private theorem augCost_reverse {p : List E} (hp : IsExchAugWalk M₁ M₂ Finset.univ I p) :
    augCost I w₂ w₁ p.reverse = augCost I w₁ w₂ p := by
  obtain ⟨hne, _, _, _, hch⟩ := hp
  have hne' : p.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
  rw [augCost_eq I w₂ w₁ hne', srcCost_eq I w₂ w₁ hne', augCost_eq I w₁ w₂ hne,
    srcCost_eq I w₁ w₂ hne, List.head_reverse, List.getLast_reverse, walkArcCost_reverse hch]
  ring

private theorem augWalk_splice_drop {p q : List E}
    (hp : IsExchAugWalk M₁ M₂ Finset.univ I p) {j : ℕ} (hj : j < p.length)
    (hq : SrcWalk M₁ M₂ I (p[j]'hj) q) :
    ∃ s : List E, IsExchAugWalk M₁ M₂ Finset.univ I s ∧
      s.length = q.length + (p.length - j - 1) ∧
      augCost I w₁ w₂ s =
        srcCost I w₁ w₂ q + walkArcCost I w₁ w₂ (p.drop j) - w₂ (p.getLast hp.1) := by
  obtain ⟨hne, _, hX2, _, hch⟩ := hp
  obtain ⟨hqne, hq1, hqlast, hqch⟩ := hq
  have hsplice : ∀ (r : List E) (hrne : r ≠ []), q.getLast hqne = r.head hrne →
      List.IsChain (IsExchArc M₁ M₂ Finset.univ I) r →
      (q ++ r.tail).getLast (List.append_ne_nil_of_left_ne_nil hqne _) = r.getLast hrne ∧
        List.IsChain (IsExchArc M₁ M₂ Finset.univ I) (q ++ r.tail) ∧
        walkArcCost I w₁ w₂ (q ++ r.tail) = walkArcCost I w₁ w₂ q + walkArcCost I w₁ w₂ r := by
    rintro (_ | ⟨a, _ | ⟨b, t⟩⟩) hrne hjoin hrch
    · exact absurd rfl hrne
    · exact ⟨by simpa using hjoin, by simpa using hqch, by simp [walkArcCost]⟩
    · rw [List.isChain_cons_cons] at hrch
      refine ⟨by simp [List.getLast_append_of_ne_nil _ (List.cons_ne_nil b t)],
        isChain_append_of_arc hqch hrch.2 hqne (List.cons_ne_nil _ _)
          (by simpa [hjoin] using hrch.1), ?_⟩
      simp only [List.tail_cons, walkArcCost_append_cons I w₁ w₂ hqne b t, hjoin, List.head_cons,
        walkArcCost]
      ring
  obtain ⟨hlast, hsch, hcost⟩ := hsplice (p.drop j) (drop_ne_nil hj)
    (by simpa [List.head_drop] using hqlast) (hch.drop j)
  have hsne : q ++ (p.drop j).tail ≠ [] := List.append_ne_nil_of_left_ne_nil hqne _
  refine ⟨q ++ (p.drop j).tail,
    ⟨hsne, by rwa [List.head_append_of_ne_nil hqne], by rwa [hlast, List.getLast_drop],
      fun _ _ => Finset.mem_univ _, hsch⟩,
    by simp only [List.length_append, List.length_tail, List.length_drop], ?_⟩
  rw [augCost_eq I w₁ w₂ hsne, srcCost_eq I w₁ w₂ hsne, srcCost_eq I w₁ w₂ hqne,
    List.head_append_of_ne_nil hqne, hlast, List.getLast_drop, hcost]
  ring

private theorem IsMinAugWalk.not_shorter_le {p q : List E}
    (hMin : IsMinAugWalk M₁ M₂ I w₁ w₂ p) (hq : IsExchAugWalk M₁ M₂ Finset.univ I q)
    (hcost : augCost I w₁ w₂ q ≤ augCost I w₁ w₂ p) (hlen : q.length < p.length) : False :=
  Nat.not_le.mpr hlen (hMin.min_len q hq (le_antisymm hcost (hMin.min_cost q hq)))

private theorem IsMinAugWalk.reverse {p : List E} (hMin : IsMinAugWalk M₁ M₂ I w₁ w₂ p) :
    IsMinAugWalk M₂ M₁ I w₂ w₁ p.reverse := by
  refine ⟨isExchAugWalk_reverse hMin.aug, fun q hq => ?_, fun q hq hceq => ?_⟩
  · rw [augCost_reverse hMin.aug, ← augCost_reverse hq]
    exact hMin.min_cost q.reverse (isExchAugWalk_reverse hq)
  · rw [augCost_reverse hMin.aug, ← augCost_reverse hq] at hceq
    simpa only [List.length_reverse] using hMin.min_len q.reverse (isExchAugWalk_reverse hq) hceq

private theorem IsMinAugWalk.nodup {k : ℕ} {p : List E}
    (hOpt₁ : IsCardWeightOpt M₁ w₁ k I) (hOpt₂ : IsCardWeightOpt M₂ w₂ k I)
    (hMin : IsMinAugWalk M₁ M₂ I w₁ w₂ p) : p.Nodup := by
  obtain ⟨hne, hX1, _, _, hch⟩ := hMin.aug
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  by_contra hne_ij
  have hne_val : i ≠ j := fun h => hne_ij (Fin.ext h)
  wlog hij : i < j generalizing i j
  · exact this j hj i hi heq.symm (Ne.symm hne_ij) hne_val.symm (by omega)
  obtain ⟨s, hs, hslen, hscost⟩ := augWalk_splice_drop (w₁ := w₁) (w₂ := w₂)
    hMin.aug hj ⟨take_succ_ne_nil hi, by rwa [List.head_take],
      by simpa only [getLast_take_succ hi] using heq, hch.take (i + 1)⟩
  have hpre := srcCost_take_add_drop I w₁ w₂ (p := p.take (j + 1)) (j := i) (by
    rw [List.length_take]
    omega)
  rw [List.take_take, Nat.min_eq_left (by omega)] at hpre
  refine hMin.not_shorter_le hs ?_ (by
    rw [hslen, List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hi)]
    omega)
  rw [hscost, augCost_eq I w₁ w₂ hne, srcCost_take_add_drop I w₁ w₂ hj]
  linarith [walkArcCost_nonneg hOpt₁ hOpt₂ ((hch.take (j + 1)).drop i)]

private theorem IsMinAugWalk.no_intermediate_X₁ {k : ℕ}
    (hOpt₁ : IsCardWeightOpt M₁ w₁ k I) (hOpt₂ : IsCardWeightOpt M₂ w₂ k I) {p : List E}
    (hMin : IsMinAugWalk M₁ M₂ I w₁ w₂ p)
    {idx : ℕ} (hidx : idx + 1 < p.length) (hxI : p[idx] ∈ I) (hy_notI : p[idx + 1] ∉ I) :
    ¬ M₁.Indep ((insert (p[idx + 1]'hidx) I : Finset E) : Set E) := by
  intro hind
  obtain ⟨hne, hX1, hX2, _, hch⟩ := hMin.aug
  have hstep := srcCost_take_succ I w₁ w₂ hidx
  simp only [exchArcCost, hxI, ↓reduceIte] at hstep
  have hhd_le : w₁ (p.head hne) ≤ w₁ (p[idx]'(by omega)) :=
    isCardWeightOpt_swap_le hOpt₁ hxI (Finset.mem_sdiff.mp hX1.1).2
      (hX1.2.subset (Finset.coe_subset.mpr
        (Finset.insert_subset_insert _ (Finset.erase_subset _ I))))
  refine hMin.not_shorter_le
    ⟨drop_ne_nil hidx,
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa only [List.head_drop] using hy_notI⟩,
        by simpa only [List.head_drop] using hind⟩,
      by rwa [List.getLast_drop], fun _ _ => Finset.mem_univ _, hch.drop (idx + 1)⟩ ?_
    (by
      rw [List.length_drop]
      omega)
  rw [augCost_eq I w₁ w₂ (drop_ne_nil hidx), srcCost_eq I w₁ w₂ (drop_ne_nil hidx),
    augCost_eq I w₁ w₂ hne, List.head_drop, List.getLast_drop, srcCost_take_add_drop I w₁ w₂ hidx,
    hstep, srcCost_eq I w₁ w₂ (take_succ_ne_nil (by omega)), List.head_take]
  linarith [walkArcCost_nonneg hOpt₁ hOpt₂ (hch.take (idx + 1))]

private theorem IsMinAugWalk.no_zero_shortcut {delta : E → ℤ} {p : List E}
    (hMin : IsMinAugWalk M₁ M₂ I w₁ w₂ p)
    (hpref_delta : ∀ j (hj : j < p.length), delta (p[j]'hj) = srcCost I w₁ w₂ (p.take (j + 1)))
    {a b : ℕ} (hab : a + 1 < b) (hb : b < p.length)
    (harc : IsExchArc M₁ M₂ Finset.univ I (p[a]'(by omega)) (p[b]'hb)) :
    delta (p[a]'(by omega)) + exchArcCost I w₁ w₂ (p[a]'(by omega)) (p[b]'hb) ≠
      delta (p[b]'hb) := by
  intro heq
  obtain ⟨hne, hX1, _, _, hch⟩ := hMin.aug
  have ha : a < p.length := by omega
  obtain ⟨hqb, hqcost⟩ := SrcWalk.snoc (w₁ := w₁) (w₂ := w₂)
    ⟨take_succ_ne_nil ha, by rwa [List.head_take], getLast_take_succ ha, hch.take (a + 1)⟩ harc
  obtain ⟨s, hs, hslen, hscost⟩ := augWalk_splice_drop (w₁ := w₁) (w₂ := w₂) hMin.aug hb hqb
  refine hMin.not_shorter_le hs ?_ (by
    rw [hslen, List.length_append, List.length_take, List.length_singleton,
      Nat.min_eq_left (Nat.succ_le_of_lt ha)]
    omega)
  rw [hscost, hqcost, augCost_eq I w₁ w₂ hne, srcCost_take_add_drop I w₁ w₂ hb,
    ← hpref_delta a ha, ← hpref_delta b hb]
  linarith

end WalkProps

section DualPotentials

variable {M₁ M₂ : Matroid E} {w₁ w₂ : E → ℤ} {k : ℕ} {I : Finset E}
  (hOpt₁ : IsCardWeightOpt M₁ w₁ k I) (hOpt₂ : IsCardWeightOpt M₂ w₂ k I)
include hOpt₁ hOpt₂

private theorem frank_augment_half {delta : E → ℤ} {p : List E}
    (hMin : IsMinAugWalk M₁ M₂ I w₁ w₂ p)
    (hw₁'_swap : ∀ x ∈ I, ∀ y ∉ I, M₁.Indep ((insert y (I.erase x) : Finset E) : Set E) →
      w₁ y + delta y ≤ w₁ x + delta x)
    (hw₁'_X₁ : ∀ y ∉ I, M₁.Indep ((insert y I : Finset E) : Set E) → w₁ y + delta y ≤ 0)
    (hpref_delta : ∀ j (hj : j < p.length), delta (p[j]'hj) = srcCost I w₁ w₂ (p.take (j + 1))) :
    IsCardWeightOpt M₁ (fun v => w₁ v + delta v) (k + 1) (I ∆ p.toFinset) := by
  let w₁' (v : E) : ℤ := w₁ v + delta v
  obtain ⟨hne, hX1, hX2, _, hch⟩ := hMin.aug
  have hpar := isExchWalk_parity hch hne (Finset.mem_sdiff.mp hX1.1).2
  have hlen_pos : 0 < p.length := List.length_pos_of_ne_nil hne
  have hodd : (p.length - 1) % 2 ≠ 1 := fun h =>
    (Finset.mem_sdiff.mp hX2.1).2 (List.getLast_eq_getElem hne ▸ (hpar _ _).mpr h)
  have hlen : p.length = 2 * ((p.length - 1) / 2) + 1 := by omega
  obtain ⟨hsymm, hy₀_not_J, hy₀_not_x, hxI, hy_notI, hx_inj, hy_inj, hy_not, hJ_card, hJ_sum⟩ :=
    symmDiff_of_alt_walk hlen (hMin.nodup hOpt₁ hOpt₂) hpar
  let t : ℕ := (p.length - 1) / 2
  let y₀ : E := p[0]'hlen_pos
  let x (i : Fin t) : E := p[2 * i.val + 1]'(by omega)
  let y (i : Fin t) : E := p[2 * i.val + 2]'(by omega)
  have htight (i : Fin t) : w₁' (x i) = w₁' (y i) := by
    have hstep := srcCost_take_succ I w₁ w₂ (p := p) (r := 2 * i.val + 1) (by omega)
    simp only [exchArcCost, show p[2 * i.val + 1]'(by omega) ∈ I from hxI i, ↓reduceIte] at hstep
    linarith [hpref_delta (2 * i.val + 1) (by omega), hpref_delta (2 * i.val + 2) (by omega)]
  have hno_chord : ∀ i j : Fin t, w₁' (x i) = w₁' (x j) → i < j →
      ¬ M₁.Indep ((insert (y j) (I.erase (x i)) : Finset E) : Set E) := fun i j hw hij hind =>
    hMin.no_zero_shortcut hpref_delta (a := 2 * i.val + 1) (b := 2 * j.val + 2)
      (by omega) (by omega)
      (.inl ⟨hxI i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_notI j⟩, hind⟩)
      (by
        simp only [exchArcCost, show p[2 * i.val + 1]'(by omega) ∈ I from hxI i, ↓reduceIte]
        have := hw.trans (htight j)
        dsimp only [w₁', x, y] at this
        linarith)
  have hI'_ind := krogdahl_weighted_sorted_exchange M₁ w₁'
    (by simpa only [y₀, ← List.head_eq_getElem hne] using hX1.2) hw₁'_swap x y hx_inj hy_inj
    hxI hy_not
    (fun i => hMin.no_intermediate_X₁ hOpt₁ hOpt₂ (idx := 2 * i.val + 1) (by omega)
      (hxI i) (hy_notI i))
    (fun i => (List.IsChain.getElem hch (2 * i.val + 1) (by omega)).elim
      (fun h => h.2.2) (fun h => absurd (hxI i) (Finset.mem_sdiff.mp h.1).2))
    htight hno_chord
  rw [Finset.insert_sdiff_of_notMem I hy₀_not_x, Finset.insert_union] at hI'_ind
  have hw₁'_y0 : w₁' y₀ = 0 := by
    have hd0 := hpref_delta 0 hlen_pos
    cases p with
    | nil => exact absurd rfl hne
    | cons _ _ =>
      simp only [List.getElem_cons_zero, List.take_succ_cons, List.take_zero, srcCost,
        walkArcCost, add_zero] at hd0
      simp only [w₁', y₀, List.getElem_cons_zero]
      linarith
  rw [hsymm, ← hOpt₁.2.1]
  exact isCardWeightOpt_succ_of_swap_and_source M₁ w₁' hOpt₁.1 hw₁'_swap hw₁'_X₁
    hJ_card (hJ_sum w₁' htight) hy₀_not_J hI'_ind hw₁'_y0

private theorem exists_minAugWalk (hex : ∃ p : List E, IsExchAugWalk M₁ M₂ Finset.univ I p) :
    ∃ pStar : List E, IsMinAugWalk M₁ M₂ I w₁ w₂ pStar := by
  obtain ⟨pInit, hpInit⟩ := hex
  have hE : (Finset.univ : Finset E).Nonempty := ⟨pInit.head hpInit.1, Finset.mem_univ _⟩
  let B₁ := Finset.univ.sup' hE w₁
  let B₂ := Finset.univ.sup' hE w₂
  obtain ⟨pStar, hp, hcost, hlen⟩ := exists_min_bdd_pair (IsExchAugWalk M₁ M₂ Finset.univ I)
    (augCost I w₁ w₂) List.length (-(B₁ + B₂)) ⟨pInit, hpInit⟩ fun q ⟨hqne, _, _, _, hqch⟩ => by
      rw [augCost_eq I w₁ w₂ hqne, srcCost_eq I w₁ w₂ hqne]
      linarith [Finset.le_sup' w₁ (Finset.mem_univ (q.head hqne)),
        Finset.le_sup' w₂ (Finset.mem_univ (q.getLast hqne)), walkArcCost_nonneg hOpt₁ hOpt₂ hqch]
  exact ⟨pStar, hp, hcost, hlen⟩

private theorem exists_minSrcWalk {v : E} (hv : ∃ q, SrcWalk M₁ M₂ I v q) :
    ∃ q, SrcWalk M₁ M₂ I v q ∧ ∀ r, SrcWalk M₁ M₂ I v r → srcCost I w₁ w₂ q ≤ srcCost I w₁ w₂ r :=
  let hE : (Finset.univ : Finset E).Nonempty := ⟨v, Finset.mem_univ v⟩
  let ⟨q, hq, hcost, _⟩ := exists_min_bdd_pair (SrcWalk M₁ M₂ I v) (srcCost I w₁ w₂) (fun _ => 0)
    (-(Finset.univ.sup' hE w₁)) hv fun r ⟨hrne, _, _, hrch⟩ => by
      rw [srcCost_eq I w₁ w₂ hrne]
      linarith [Finset.le_sup' w₁ (Finset.mem_univ (r.head hrne)),
        walkArcCost_nonneg hOpt₁ hOpt₂ hrch]
  ⟨q, hq, hcost⟩

private noncomputable def minSrcCost (v : E) (hv : ∃ q, SrcWalk M₁ M₂ I v q) : ℤ :=
  srcCost I w₁ w₂ (exists_minSrcWalk hOpt₁ hOpt₂ hv).choose

private noncomputable def dualPot (C : ℤ) (v : E) : ℤ :=
  letI : Decidable (∃ q, SrcWalk M₁ M₂ I v q) := Classical.dec _
  if hv : ∃ q, SrcWalk M₁ M₂ I v q then min (minSrcCost hOpt₁ hOpt₂ v hv) C else C

private theorem dualPot_tri (C : ℤ) {u v : E} (harc : IsExchArc M₁ M₂ Finset.univ I u v) :
    dualPot hOpt₁ hOpt₂ C v ≤ dualPot hOpt₁ hOpt₂ C u + exchArcCost I w₁ w₂ u v := by
  have hnn := exchArcCost_nonneg hOpt₁ hOpt₂ harc
  by_cases hu : ∃ q, SrcWalk M₁ M₂ I u q
  · obtain ⟨hq', hcost'⟩ :=
      (exists_minSrcWalk hOpt₁ hOpt₂ hu).choose_spec.1.snoc (w₁ := w₁) (w₂ := w₂) harc
    have hv : ∃ r, SrcWalk M₁ M₂ I v r := ⟨_, hq'⟩
    have htri : minSrcCost hOpt₁ hOpt₂ v hv ≤
        minSrcCost hOpt₁ hOpt₂ u hu + exchArcCost I w₁ w₂ u v :=
      ((exists_minSrcWalk hOpt₁ hOpt₂ hv).choose_spec.2 _ hq').trans_eq hcost'
    simp only [dualPot, hu, hv, ↓reduceDIte]
    rcases min_choice (minSrcCost hOpt₁ hOpt₂ u hu) C with h | h <;> rw [h]
    · exact (min_le_left _ _).trans htri
    · exact (min_le_right _ _).trans (by linarith)
  · simp only [dualPot, hu, ↓reduceDIte]
    split_ifs
    · exact (min_le_right _ _).trans (by linarith)
    · linarith

private theorem dualPot_endpoints_and_prefix {pStar : List E}
    (hMin : IsMinAugWalk M₁ M₂ I w₁ w₂ pStar) (B₂ : ℤ) (hB₂ : ∀ v, w₂ v ≤ B₂) :
    let D := augCost I w₁ w₂ pStar
    let delta := dualPot hOpt₁ hOpt₂ (D + B₂)
    (∀ y ∉ I, M₁.Indep ((insert y I : Finset E) : Set E) → w₁ y + delta y ≤ 0) ∧
    (∀ y ∉ I, M₂.Indep ((insert y I : Finset E) : Set E) → w₂ y + (D - delta y) ≤ 0) ∧
    (∀ j (hj : j < pStar.length),
      delta (pStar[j]'hj) = srcCost I w₁ w₂ (pStar.take (j + 1))) := by
  intro D delta
  refine ⟨fun y hy hind => ?_, fun y hy hind => ?_, fun j hj => ?_⟩
  · have hy1 : SrcWalk M₁ M₂ I y [y] :=
      ⟨List.cons_ne_nil _ _, ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩, hind⟩, rfl,
        List.isChain_singleton y⟩
    have hyR : ∃ q, SrcWalk M₁ M₂ I y q := ⟨[y], hy1⟩
    simp only [delta, dualPot, hyR, ↓reduceDIte]
    linarith [min_le_left (minSrcCost hOpt₁ hOpt₂ y hyR) (D + B₂),
      show minSrcCost hOpt₁ hOpt₂ y hyR ≤ -w₁ y by
        simpa [minSrcCost, srcCost, walkArcCost] using
          (exists_minSrcWalk hOpt₁ hOpt₂ hyR).choose_spec.2 [y] hy1]
  · have hm₂_le := hB₂ y
    by_cases hyR : ∃ q, SrcWalk M₁ M₂ I y q
    · obtain ⟨⟨hqne, hq1, hqlast, hqch⟩, _⟩ := (exists_minSrcWalk hOpt₁ hOpt₂ hyR).choose_spec
      have hD_le := hMin.min_cost _ ⟨hqne, hq1,
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hqlast.symm ▸ hy⟩, hqlast.symm ▸ hind⟩,
        fun _ _ => Finset.mem_univ _, hqch⟩
      rw [augCost_eq I w₁ w₂ hqne, hqlast] at hD_le
      simp only [delta, dualPot, hyR, ↓reduceDIte]
      have hmin : D + w₂ y ≤ min (minSrcCost hOpt₁ hOpt₂ y hyR) (D + B₂) :=
        le_min (by
          dsimp only [minSrcCost]
          linarith) (by linarith)
      linarith
    · simp only [delta, dualPot, hyR, ↓reduceDIte]
      linarith
  · obtain ⟨hne, hX1, _, _, hch⟩ := hMin.aug
    have htk_src : SrcWalk M₁ M₂ I (pStar[j]'hj) (pStar.take (j + 1)) :=
      ⟨take_succ_ne_nil hj, by rwa [List.head_take], getLast_take_succ hj, hch.take (j + 1)⟩
    have hjR : ∃ q, SrcWalk M₁ M₂ I (pStar[j]'hj) q := ⟨_, htk_src⟩
    have hd_upper := (exists_minSrcWalk hOpt₁ hOpt₂ hjR).choose_spec.2 _ htk_src
    obtain ⟨s, hs, _, hscost⟩ := augWalk_splice_drop (w₁ := w₁) (w₂ := w₂)
      hMin.aug hj (exists_minSrcWalk hOpt₁ hOpt₂ hjR).choose_spec.1
    have h1 := hMin.min_cost s hs
    rw [hscost, augCost_eq I w₁ w₂ hne, srcCost_take_add_drop I w₁ w₂ hj] at h1
    have hd_eq : minSrcCost hOpt₁ hOpt₂ (pStar[j]'hj) hjR =
        srcCost I w₁ w₂ (pStar.take (j + 1)) := by
      dsimp only [minSrcCost]
      linarith
    have hle_C : srcCost I w₁ w₂ (pStar.take (j + 1)) ≤ D + B₂ := by
      rw [show D = augCost I w₁ w₂ pStar from rfl, augCost_eq I w₁ w₂ hne,
        srcCost_take_add_drop I w₁ w₂ hj]
      linarith [walkArcCost_nonneg hOpt₁ hOpt₂ (hch.drop j), hB₂ (pStar.getLast hne)]
    simp only [delta, dualPot, hjR, ↓reduceDIte, hd_eq, min_eq_left hle_C]

private theorem frank_augment_or_separator :
    (∃ U : Finset E,
      (I.card : ℕ∞) = M₁.eRk (U : Set E) + M₂.eRk ((Finset.univ \ U : Finset E) : Set E)) ∨
      ∃ (I' : Finset E) (w₁' w₂' : E → ℤ),
        (∀ e : E, w₁' e + w₂' e = w₁ e + w₂ e) ∧
        IsCardWeightOpt M₁ w₁' (k + 1) I' ∧
        IsCardWeightOpt M₂ w₂' (k + 1) I' := by
  by_cases hex : ∃ p : List E, IsExchAugWalk M₁ M₂ Finset.univ I p
  · right
    obtain ⟨pStar, hMin⟩ := exists_minAugWalk hOpt₁ hOpt₂ hex
    let hE : (Finset.univ : Finset E).Nonempty := ⟨pStar.head hMin.aug.1, Finset.mem_univ _⟩
    let B₂ := Finset.univ.sup' hE w₂
    let D := augCost I w₁ w₂ pStar
    let delta := dualPot hOpt₁ hOpt₂ (D + B₂)
    obtain ⟨hw₁'_X₁, hw₂'_X₂, hpref_delta⟩ := dualPot_endpoints_and_prefix hOpt₁ hOpt₂ hMin B₂
      fun v => Finset.le_sup' w₂ (Finset.mem_univ v)
    have h1 := frank_augment_half hOpt₁ hOpt₂ hMin
      (fun x hx y hy hind => by
        have h := dualPot_tri hOpt₁ hOpt₂ (D + B₂)
          (.inl ⟨hx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩, hind⟩)
        simp only [exchArcCost, hx, ↓reduceIte] at h
        linarith)
      hw₁'_X₁ hpref_delta
    have hpref_rev : ∀ j (hj : j < pStar.reverse.length),
        D - delta (pStar.reverse[j]'hj) = srcCost I w₂ w₁ (pStar.reverse.take (j + 1)) := by
      intro j hj
      have hj_len : j < pStar.length := by simpa using hj
      let j' : ℕ := pStar.length - 1 - j
      have hj' : j' < pStar.length := by omega
      obtain ⟨hne, _, _, _, hch⟩ := hMin.aug
      dsimp only [D, delta]
      rw [List.getElem_reverse, hpref_delta j' hj', List.take_reverse,
        show pStar.length - (j + 1) = j' by omega,
        srcCost_eq I w₂ w₁ (List.reverse_ne_nil_iff.mpr (drop_ne_nil hj')),
        List.head_reverse, List.getLast_drop, walkArcCost_reverse (hch.drop j'),
        augCost_eq I w₁ w₂ hne, srcCost_take_add_drop I w₁ w₂ hj']
      ring
    have h2_shift := frank_augment_half hOpt₂ hOpt₁ (delta := fun v => D - delta v) hMin.reverse
      (fun x hx y hy hind => by
        have h := dualPot_tri hOpt₁ hOpt₂ (D + B₂)
          (.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩, hx, hind⟩)
        simp only [exchArcCost, hy, ↓reduceIte] at h
        linarith)
      hw₂'_X₂ hpref_rev
    rw [List.toFinset_reverse] at h2_shift
    exact ⟨I ∆ pStar.toFinset, fun v => w₁ v + delta v, fun v => w₂ v - delta v, fun _ => by ring,
      h1, isCardWeightOpt_add_const D ((show (fun v => w₂ v + (D - delta v)) =
        (fun v => (w₂ v - delta v) + D) from funext fun _ => by ring) ▸ h2_shift)⟩
  · obtain ⟨U, _, hsep⟩ := exists_separator_of_not_exists_exchAugWalk
      (Finset.subset_univ I) ⟨hOpt₁.1, hOpt₂.1⟩ hex
    exact Or.inl ⟨U, hsep⟩

end DualPotentials

end ExchangeWalks

/-! ### Frank's fixed-cardinality, unconstrained, and min–max weighted intersection theorems -/

private theorem frank_card_weighted_matroid_intersection_finite {E : Type u} [Finite E]
    (M₁ M₂ : Matroid E) (w : E → ℤ) {k : ℕ}
    (hk : ∃ I₀ : Finset E, M₁.Indep (I₀ : Set E) ∧ M₂.Indep (I₀ : Set E) ∧ I₀.card = k) :
    ∃ (I : Finset E) (w₁ w₂ : E → ℤ),
      (∀ e : E, w₁ e + w₂ e = w e) ∧ IsCardWeightOpt M₁ w₁ k I ∧ IsCardWeightOpt M₂ w₂ k I := by
  let _ : Fintype E := Fintype.ofFinite E
  let _ : DecidableEq E := Classical.typeDecidableEq E
  induction k with
  | zero =>
    have h0 (M : Matroid E) (v : E → ℤ) : IsCardWeightOpt M v 0 ∅ :=
      ⟨(Finset.coe_empty (α := E)).symm ▸ M.empty_indep, rfl,
        fun J _ hJ => by rw [Finset.card_eq_zero.mp hJ]⟩
    exact ⟨∅, w, fun _ => 0, fun e => add_zero (w e), h0 M₁ w, h0 M₂ _⟩
  | succ k ih =>
    obtain ⟨I₀, hI₀1, hI₀2, hI₀_card⟩ := hk
    obtain ⟨e₀, he₀⟩ : I₀.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨I, w₁, w₂, hw_sum, hOpt₁, hOpt₂⟩ := ih
      ⟨I₀.erase e₀, hI₀1.subset (Finset.coe_subset.mpr (Finset.erase_subset e₀ I₀)),
        hI₀2.subset (Finset.coe_subset.mpr (Finset.erase_subset e₀ I₀)),
        (Finset.card_erase_of_mem he₀).trans (by omega)⟩
    rcases frank_augment_or_separator hOpt₁ hOpt₂ with ⟨U, hsep⟩ |
        ⟨I', w₁', w₂', hw'_sum, hOpt₁', hOpt₂'⟩
    · have hle := IsCommonIndep.card_le_eRk_add_eRk (M₁ := M₁) (M₂ := M₂) ⟨hI₀1, hI₀2⟩
        (Finset.subset_univ I₀) U
      rw [← hsep, Nat.cast_le, hOpt₁.2.1] at hle
      omega
    · exact ⟨I', w₁', w₂', fun e => (hw'_sum e).trans (hw_sum e), hOpt₁', hOpt₂'⟩

private theorem comap_subtype_indep_iff {E : Type u} (M : Matroid E) {S : Finset E}
    (K : Finset S) :
    (M.comap (Subtype.val : S → E)).Indep (K : Set S) ↔
      M.Indep ((K.map (Function.Embedding.subtype (· ∈ S)) : Finset E) : Set E) := by
  rw [Matroid.comap_indep_iff, and_iff_left Subtype.val_injective.injOn, Finset.coe_map]
  rfl

private theorem sum_split_subtype {E : Type u} [DecidableEq E] {S J : Finset E}
    {u : S → ℤ} {w' : E → ℤ} (hw : ∀ s : S, w' s.val = u s) :
    ∑ e ∈ J, w' e = (∑ s ∈ J.subtype (· ∈ S), u s) + ∑ e ∈ J.filter (· ∉ S), w' e := by
  rw [← Finset.sum_filter_add_sum_filter_not J (· ∈ S), ← Finset.subtype_map (· ∈ S),
    Finset.sum_subtype_map_embedding fun s _ => hw s]

private theorem exists_ext_split {E : Type u}
    {M₁ M₂ : Matroid E} (hfin : (M₁.E ∩ M₂.E).Finite) (w : E → ℤ)
    (u₁ u₂ : hfin.toFinset → ℤ) (hu : ∀ s, u₁ s + u₂ s = w s.val) (p₁ p₂ : ℤ) :
    ∃ w₁ w₂ : E → ℤ, (∀ e, w₁ e + w₂ e = w e) ∧
      (∀ s : hfin.toFinset, w₁ s.val = u₁ s) ∧ (∀ e ∈ M₁.E, e ∉ hfin.toFinset → w₁ e = p₁) ∧
      (∀ s : hfin.toFinset, w₂ s.val = u₂ s) ∧ (∀ e ∈ M₂.E, e ∉ hfin.toFinset → w₂ e = p₂) := by
  classical
  let S := hfin.toFinset
  refine ⟨fun e => if h : e ∈ S then u₁ ⟨e, h⟩ else if e ∈ M₁.E then p₁ else w e - p₂,
    fun e => if h : e ∈ S then u₂ ⟨e, h⟩ else if e ∈ M₁.E then w e - p₁ else p₂,
    fun e => ?_, fun s => by simp [S, s.property], fun e he₁ heS => by simp [S, heS, he₁],
    fun s => by simp [S, s.property], fun e he₂ heS => by
      have he₁ : e ∉ M₁.E := fun h => heS (hfin.mem_toFinset.mpr ⟨h, he₂⟩)
      simp [S, heS, he₁]⟩
  by_cases heS : e ∈ S
  · simp only [heS, ↓reduceDIte]
    exact hu ⟨e, heS⟩
  · by_cases he₁ : e ∈ M₁.E <;> simp only [heS, ↓reduceDIte, he₁, ↓reduceIte] <;> ring

private theorem isCardWeightOpt_push_subtype {E : Type u}
    (M : Matroid E) {S : Finset E} {I : Finset S} {u : S → ℤ} {w' : E → ℤ} {k : ℕ}
    (hw_in : ∀ s : S, w' s.val = u s)
    (hw_out : ∀ e ∈ M.E, e ∉ S → w' e = -2 * ∑ s : S, |u s|)
    (hOpt : IsCardWeightOpt (M.comap Subtype.val) u k I) :
    IsCardWeightOpt M w' k (I.map (Function.Embedding.subtype (· ∈ S))) := by
  classical
  let emb : S ↪ E := Function.Embedding.subtype (· ∈ S)
  refine ⟨(comap_subtype_indep_iff M I).mp hOpt.1, (Finset.card_map emb).trans hOpt.2.1,
    fun J hJ hJc => ?_⟩
  have hsum_I : ∑ e ∈ I.map emb, w' e = ∑ s ∈ I, u s :=
    Finset.sum_subtype_map_embedding fun s _ => hw_in s
  by_cases hne : (J.filter (· ∉ S)).Nonempty
  · have habs (T : Finset S) : |∑ s ∈ T, u s| ≤ ∑ s : S, |u s| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)
    rw [sum_split_subtype hw_in, Finset.sum_congr rfl fun e he =>
        hw_out e (hJ.subset_ground (Finset.mem_filter.mp he).1) (Finset.mem_filter.mp he).2,
      Finset.sum_const, nsmul_eq_mul, hsum_I]
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset S)) fun s _ => abs_nonneg (u s),
      show (1 : ℤ) ≤ (J.filter (· ∉ S)).card from Int.ofNat_le.mpr (Finset.card_pos.mpr hne),
      (abs_le.mp (habs (J.subtype (· ∈ S)))).2, (abs_le.mp (habs I)).1]
  · have hJ_map : (J.subtype (· ∈ S)).map emb = J :=
      Finset.subtype_map_of_mem fun e he =>
        by_contra fun hnot => hne ⟨e, Finset.mem_filter.mpr ⟨he, hnot⟩⟩
    rw [← hJ_map, Finset.sum_subtype_map_embedding fun s _ => hw_in s, hsum_I]
    exact hOpt.2.2 (J.subtype (· ∈ S)) ((comap_subtype_indep_iff M _).mpr (hJ_map.symm ▸ hJ))
      (by rw [← Finset.card_map emb, hJ_map, hJc])

/-- **Frank's Fixed-Cardinality Pure-`ℤ` Weighted Matroid Intersection Theorem** ([Frank1981];
[Edmonds1970]; [Schrijver2003]): for matroids `M₁, M₂ : Matroid E` with finite common ground set
`(M₁.E ∩ M₂.E).Finite` (allowing `M₁.E` and `M₂.E` individually to be infinite) admitting a common
independent set of size `k`, and every integer weight function `w : E → ℤ`, there exist a common
`k`-element independent set `I` and an exact integer weight splitting `w = w₁ + w₂` such that `I`
simultaneously maximizes `w₁` over `k`-element independent sets of `M₁` and `w₂` over `k`-element
independent sets of `M₂`. -/
theorem frank_card_weighted_matroid_intersection {E : Type u}
    (M₁ M₂ : Matroid E) (hfin : (M₁.E ∩ M₂.E).Finite) (w : E → ℤ) {k : ℕ}
    (hk : ∃ I₀ : Finset E, M₁.Indep (I₀ : Set E) ∧ M₂.Indep (I₀ : Set E) ∧ I₀.card = k) :
    ∃ (I : Finset E) (w₁ w₂ : E → ℤ),
      (∀ e : E, w₁ e + w₂ e = w e) ∧
      IsCardWeightOpt M₁ w₁ k I ∧
      IsCardWeightOpt M₂ w₂ k I := by
  let _ : DecidableEq E := Classical.typeDecidableEq E
  let S : Finset E := hfin.toFinset
  let emb : S ↪ E := Function.Embedding.subtype (· ∈ S)
  obtain ⟨I₀, hI₀1, hI₀2, hI₀c⟩ := hk
  have hI₀_map : (I₀.subtype (· ∈ S)).map emb = I₀ :=
    Finset.subtype_map_of_mem fun e he =>
      hfin.mem_toFinset.mpr ⟨hI₀1.subset_ground he, hI₀2.subset_ground he⟩
  obtain ⟨I, u₁, u₂, hu_sum, hOpt₁, hOpt₂⟩ :=
    frank_card_weighted_matroid_intersection_finite
      (M₁.comap (Subtype.val : S → E)) (M₂.comap (Subtype.val : S → E)) (w ∘ Subtype.val)
      ⟨I₀.subtype (· ∈ S), (comap_subtype_indep_iff M₁ _).mpr (hI₀_map.symm ▸ hI₀1),
        (comap_subtype_indep_iff M₂ _).mpr (hI₀_map.symm ▸ hI₀2), by
          rw [← Finset.card_map emb, hI₀_map, hI₀c]⟩
  obtain ⟨w₁, w₂, hsum, hw₁_in, hw₁_out, hw₂_in, hw₂_out⟩ :=
    exists_ext_split hfin w u₁ u₂ hu_sum (-2 * ∑ s : S, |u₁ s|) (-2 * ∑ s : S, |u₂ s|)
  exact ⟨I.map emb, w₁, w₂, hsum,
    isCardWeightOpt_push_subtype M₁ hw₁_in hw₁_out hOpt₁,
    isCardWeightOpt_push_subtype M₂ hw₂_in hw₂_out hOpt₂⟩

private theorem sum_freeOn_indep_iff {E : Type u} (M : Matroid E) (m : ℕ)
    (S : Finset (E ⊕ Fin m)) :
    (M.sum (Matroid.freeOn Set.univ)).Indep (S : Set (E ⊕ Fin m)) ↔
      M.Indep (S.toLeft : Set E) := by
  rw [Matroid.sum_indep_iff, Matroid.freeOn_indep_iff, and_iff_left (Set.subset_univ _)]
  congr! 1
  ext e
  simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_toLeft]

private theorem isWeightOpt_of_sum_freeOn {E : Type u}
    (M : Matroid E) {S : Finset E} {T : Finset (S ⊕ Fin (S.card + 2))}
    {u : S ⊕ Fin (S.card + 2) → ℤ} {s : ℤ} {w' : E → ℤ}
    (hw'_in : ∀ x : S, w' x.val = u (.inl x) - s)
    (hw'_out : ∀ e ∈ M.E, e ∉ S → w' e = 0)
    (hOpt : IsCardWeightOpt ((M.comap Subtype.val).sum (Matroid.freeOn Set.univ)) u (S.card + 1) T)
    (hu_const : ∀ d : Fin (S.card + 2), u (.inr d) = s) :
    IsWeightOpt M w' (T.toLeft.map (Function.Embedding.subtype (· ∈ S))) := by
  classical
  have hT_card : T.toLeft.card + T.toRight.card = S.card + 1 :=
    Finset.card_toLeft_add_card_toRight.trans hOpt.2.1
  refine ⟨(comap_subtype_indep_iff M T.toLeft).mp ((sum_freeOn_indep_iff _ _ T).mp hOpt.1),
    fun J hJ => ?_⟩
  let JS : Finset S := J.subtype (· ∈ S)
  have hJS_ind : (M.comap Subtype.val).Indep (JS : Set S) :=
    (comap_subtype_indep_iff M JS).mpr ((Finset.subtype_map (· ∈ S)).symm ▸
      hJ.subset (Finset.coe_subset.mpr (Finset.filter_subset _ J)))
  have hJS_le : JS.card ≤ S.card := (Finset.card_le_univ JS).trans_eq (Fintype.card_coe S)
  obtain ⟨DJ, _, hDJ_card⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (S.card + 2)))) (n := S.card + 1 - JS.card)
    (by
      rw [Finset.card_univ, Fintype.card_fin]
      omega)
  have hSJ_le := hOpt.2.2 (JS.disjSum DJ)
    ((sum_freeOn_indep_iff _ _ _).mpr (by rwa [Finset.toLeft_disjSum]))
    ((Finset.card_disjSum _ _).trans (hDJ_card ▸ by omega))
  rw [Finset.sum_disjSum, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight,
    Finset.sum_congr rfl fun d _ => hu_const d, Finset.sum_congr rfl fun d _ => hu_const d,
    Finset.sum_const, Finset.sum_const, hDJ_card, nsmul_eq_mul, nsmul_eq_mul] at hSJ_le
  rw [sum_split_subtype hw'_in, Finset.sum_eq_zero fun e he =>
      hw'_out e (hJ.subset_ground (Finset.mem_filter.mp he).1) (Finset.mem_filter.mp he).2,
    add_zero, Finset.sum_subtype_map_embedding fun x _ => hw'_in x]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith [congrArg (· * s) (show ((S.card + 1 - JS.card : ℕ) : ℤ) + JS.card =
    T.toRight.card + T.toLeft.card by omega)]

/-- **Frank's Unconstrained Pure-`ℤ` Weighted Two-Matroid Intersection Weight-Splitting Theorem**
([Frank1981]; [Edmonds1970]; [Schrijver2003]): for any two matroids `M₁, M₂ : Matroid E` with
finite common ground set `(M₁.E ∩ M₂.E).Finite` (allowing `M₁.E` and `M₂.E` individually to be
infinite) and any signed integer weights `w : E → ℤ`, there exist `I : Finset E` and
`w₁ w₂ : E → ℤ` with `w = w₁ + w₂` such that `I` is simultaneously `w₁`-optimal in `M₁` and
`w₂`-optimal in `M₂`. -/
theorem frank_weighted_matroid_intersection {E : Type u}
    (M₁ M₂ : Matroid E) (hfin : (M₁.E ∩ M₂.E).Finite) (w : E → ℤ) :
    ∃ (I : Finset E) (w₁ w₂ : E → ℤ),
      (∀ e : E, w₁ e + w₂ e = w e) ∧
      IsWeightOpt M₁ w₁ I ∧
      IsWeightOpt M₂ w₂ I := by
  let _ : DecidableEq E := Classical.typeDecidableEq E
  let S : Finset E := hfin.toFinset
  let free : Matroid (Fin (S.card + 2)) := Matroid.freeOn Set.univ
  let I₀ : Finset (S ⊕ Fin (S.card + 2)) :=
    (∅ : Finset S).disjSum ((Finset.univ : Finset (Fin (S.card + 2))).erase (Fin.last (S.card + 1)))
  have hI₀_ind (N : Matroid S) : (N.sum free).Indep (I₀ : Set (S ⊕ Fin (S.card + 2))) :=
    (sum_freeOn_indep_iff N _ I₀).mpr (by
      simpa only [I₀, Finset.toLeft_disjSum, Finset.coe_empty] using N.empty_indep)
  obtain ⟨T, u₁, u₂, hu_sum, hOpt₁, hOpt₂⟩ :=
    frank_card_weighted_matroid_intersection_finite ((M₁.comap Subtype.val).sum free)
      ((M₂.comap Subtype.val).sum free) (Sum.elim (w ∘ Subtype.val) fun _ => 0) (k := S.card + 1)
      ⟨I₀, hI₀_ind _, hI₀_ind _, by simp [I₀]⟩
  have hT_card : T.toLeft.card + T.toRight.card = S.card + 1 :=
    Finset.card_toLeft_add_card_toRight.trans hOpt₁.2.1
  have hI_le : T.toLeft.card ≤ S.card := by
    simpa only [Fintype.card_coe] using Finset.card_le_univ T.toLeft
  obtain ⟨d₀, hd₀⟩ : T.toRight.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨d₁, hd₁⟩ : T.toRightᶜ.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_compl, Fintype.card_fin]
    omega)
  have hswap_eq : ∀ d ∈ T.toRight, ∀ d' ∈ T.toRightᶜ, u₁ (.inr d) = u₁ (.inr d') := by
    intro d hd d' hd'
    have hT'_left : (insert (Sum.inr d') (T.erase (Sum.inr d))).toLeft = T.toLeft :=
      Finset.ext fun _ => by simp [Finset.mem_toLeft, Finset.mem_erase]
    have hsw {N : Matroid S} {v : _ → ℤ} (hO : IsCardWeightOpt (N.sum free) v (S.card + 1) T) :
        v (.inr d') ≤ v (.inr d) :=
      isCardWeightOpt_swap_le hO (Finset.mem_toRight.mp hd)
        (mt Finset.mem_toRight.mpr (Finset.mem_compl.mp hd'))
        ((sum_freeOn_indep_iff _ _ _).mpr (hT'_left.symm ▸ (sum_freeOn_indep_iff _ _ T).mp hO.1))
    linarith [hsw hOpt₁, hsw hOpt₂, show u₁ (.inr d) + u₂ (.inr d) = 0 from hu_sum (.inr d),
      show u₁ (.inr d') + u₂ (.inr d') = 0 from hu_sum (.inr d')]
  let c : ℤ := u₁ (.inr d₀)
  have hu₁_inr (d : Fin (S.card + 2)) : u₁ (.inr d) = c :=
    if hd : d ∈ T.toRight then (hswap_eq d hd d₁ hd₁).trans (hswap_eq d₀ hd₀ d₁ hd₁).symm
    else (hswap_eq d₀ hd₀ d (Finset.mem_compl.mpr hd)).symm
  have hu₂_inr (d : Fin (S.card + 2)) : u₂ (.inr d) = -c := by
    linarith [show u₁ (.inr d) + u₂ (.inr d) = 0 from hu_sum (.inr d), hu₁_inr d]
  obtain ⟨w₁, w₂, hsum, hw₁_in, hw₁_out, hw₂_in, hw₂_out⟩ :=
    exists_ext_split hfin w (fun x => u₁ (.inl x) - c) (fun x => u₂ (.inl x) - (-c))
      (fun x => by linarith [show u₁ (.inl x) + u₂ (.inl x) = w x.val from hu_sum (.inl x)]) 0 0
  exact ⟨T.toLeft.map (Function.Embedding.subtype (· ∈ S)), w₁, w₂, hsum,
    isWeightOpt_of_sum_freeOn M₁ hw₁_in hw₁_out hOpt₁ hu₁_inr,
    isWeightOpt_of_sum_freeOn M₂ hw₂_in hw₂_out hOpt₂ hu₂_inr⟩

/-- **Strong integer min–max duality for weighted two-matroid intersection** ([Frank1981];
[Edmonds1970]; [Schrijver2003]):
`max_{I ∈ ℐ₁ ∩ ℐ₂} w(I) = min_{w = w₁ + w₂} (maxIndepWeight M₁ w₁ + maxIndepWeight M₂ w₂)`, with
both primal maximum and integer dual minimum attained simultaneously. -/
theorem frank_maxWeight_eq_min_optSum {E : Type u}
    (M₁ M₂ : Matroid E) [M₁.Finite] [M₂.Finite] (w : E → ℤ) :
    (∀ (J : Finset E) (u₁ u₂ : E → ℤ),
      M₁.Indep (J : Set E) → M₂.Indep (J : Set E) → (∀ e : E, u₁ e + u₂ e = w e) →
      ∑ e ∈ J, w e ≤ maxIndepWeight M₁ u₁ + maxIndepWeight M₂ u₂) ∧
    ∃ (I : Finset E) (w₁ w₂ : E → ℤ),
      M₁.Indep (I : Set E) ∧ M₂.Indep (I : Set E) ∧ (∀ e : E, w₁ e + w₂ e = w e) ∧
      ∑ e ∈ I, w e = maxIndepWeight M₁ w₁ + maxIndepWeight M₂ w₂ := by
  refine ⟨fun J u₁ u₂ hJ₁ hJ₂ hsum => ?_, ?_⟩
  · have hsplit : ∑ e ∈ J, w e = (∑ e ∈ J, u₁ e) + ∑ e ∈ J, u₂ e :=
      (Finset.sum_congr rfl fun e _ => (hsum e).symm).trans (Finset.sum_add_distrib)
    linarith [sum_le_maxIndepWeight u₁ hJ₁, sum_le_maxIndepWeight u₂ hJ₂]
  · obtain ⟨I, w₁, w₂, hsum, hOpt₁, hOpt₂⟩ :=
      frank_weighted_matroid_intersection M₁ M₂ (M₁.ground_finite.inter_of_left M₂.E) w
    refine ⟨I, w₁, w₂, hOpt₁.1, hOpt₂.1, hsum, ?_⟩
    rw [maxIndepWeight_eq_of_isWeightOpt hOpt₁, maxIndepWeight_eq_of_isWeightOpt hOpt₂,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => (hsum e).symm

end Cslib.Combinatorics.MatroidDuality
