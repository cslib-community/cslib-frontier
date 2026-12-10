/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.PACLearning.ListDSVandermonde.Defs
import CslibFrontier.Algorithms.Lean.MaxFlow.CapacitatedBipartite
import CslibFrontier.MachineLearning.PACLearning.ListDSVandermonde.HypergraphExcess
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions

/-!
# Deterministic `L`-List One-Inclusion Orientations and Optimal Learners

Combines the sharp `L`-list one-inclusion hypergraph excess bound (`listOneInclusionExcess_le`),
the capacitated bipartite subgraph theorem
(`Cslib.Algorithms.Lean.MaxFlow.exists_capacitated_subgraph_iff`), and Tychonoff
compactness on `V → Finset W` to resolve the multiclass and `L`-list one-inclusion hypergraph
orientation conjecture ([DanielyShalevShwartz2014]; [BrukhimCarmonDinurMoranYehudayoff2022];
Charikar and Pabst 2023) over arbitrary (possibly uncountable) domains and label spaces.

## Main results

- `exists_finite_listOneInclusionOrientation` (**Theorem 5**): every finite `C : Finset (ι → β)`
  with `HasListDSDimLe L d (↑C)` (`L ≥ 1`) admits a deterministic `L`-list orientation with
  maximum out-degree at most `d`.
- `exists_transfinite_listOneInclusionOrientation` (**Theorem 6**): Tychonoff compactness lifts
  Theorem 5 to arbitrary (possibly uncountable) `α`, `β`, and `C : ConceptClass α β`.
- `exists_listOneInclusionLearner_leaveOneOut` (**Theorem 7**): deterministic sample-consistent
  `L`-list learner incurring at most `d` leave-one-out mistakes on every `(m + 1)`-tuple.
- `exists_listOneInclusionLearner_expectedError_le` (**Corollary 8**): deterministic `L`-list
  learner achieving expected `L`-list error at most `d / (m + 1)` on every discrete distribution.

## References

* [N. Brukhim, D. Carmon, I. Dinur, S. Moran, A. Yehudayoff, *A Characterization of Multiclass
  Learnability*][BrukhimCarmonDinurMoranYehudayoff2022]
* [A. Daniely, S. Shalev-Shwartz, *Optimal Learners for Multiclass
  Problems*][DanielyShalevShwartz2014]
* [D. Haussler, N. Littlestone, M. K. Warmuth, *Predicting `{0, 1}`-Functions on Randomly Drawn
  Points*][HausslerLittlestoneWarmuth1994]
-/

public section

open Finset BigOperators

namespace Cslib.MachineLearning.PACLearning

private theorem expectedError_le_of_leaveOneOut_le {α β : Type*} [DecidableEq β] {d m : ℕ}
    (A : LabeledSample α β m → α → Finset β) (c : α → β)
    (hloo : ∀ (x : Fin (m + 1) → α),
      (Finset.univ.filter fun k : Fin (m + 1) =>
        c (x k) ∉ A (fun j : Fin m =>
          (x (k.succAbove j), c (x (k.succAbove j)))) (x k)).card ≤ d)
    (D : Finset α) (p : α → ℝ) (hp0 : ∀ z ∈ D, 0 ≤ p z) (hp1 : ∑ z ∈ D, p z = 1) :
    discreteExpectedListError D p A c ≤ (d : ℝ) / ((m : ℝ) + 1) := by
  classical
  have hexch : ∀ k : Fin (m + 1),
      ∑ x : Fin (m + 1) → D, (∏ i : Fin (m + 1), p (x i).val) *
        (if c (x k).val ∈ A (fun j : Fin m =>
            ((x (k.succAbove j)).val, c (x (k.succAbove j)).val)) (x k).val
         then (0 : ℝ) else 1) =
      discreteExpectedListError D p A c := by
    intro k
    let e : (D × (Fin m → D)) ≃ (Fin (m + 1) → D) := Fin.insertNthEquiv (fun _ => D) k
    have hbij :
        ∑ x : Fin (m + 1) → D, (∏ i : Fin (m + 1), p (x i).val) *
          (if c (x k).val ∈ A (fun j : Fin m =>
              ((x (k.succAbove j)).val, c (x (k.succAbove j)).val)) (x k).val
           then (0 : ℝ) else 1) =
        ∑ q : D × (Fin m → D), (∏ i : Fin (m + 1), p (e q i).val) *
          (if c (e q k).val ∈ A (fun j : Fin m =>
              ((e q (k.succAbove j)).val, c (e q (k.succAbove j)).val)) (e q k).val
           then (0 : ℝ) else 1) :=
      (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    rw [hbij, Fintype.sum_prod_type_right]
    unfold discreteExpectedListError
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_coe_sort D]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hprod : ∏ i : Fin (m + 1), p (e (z, y) i).val = p z.val * ∏ j : Fin m, p (y j).val := by
      rw [Fin.prod_univ_succAbove _ k]
      simp only [e, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
    have harg : (fun j : Fin m =>
          ((e (z, y) (k.succAbove j)).val, c (e (z, y) (k.succAbove j)).val)) =
        fun j : Fin m => ((y j).val, c (y j).val) := by
      funext j
      simp only [e, Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]
    have hk_eq : e (z, y) k = z := by
      simp only [e, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
    rw [hprod, harg, hk_eq]
    by_cases hmem : c z.val ∈ A (fun j : Fin m => ((y j).val, c (y j).val)) z.val
    · simp only [hmem, ↓reduceIte, mul_zero]
    · simp only [hmem, ↓reduceIte, mul_one]; ring
  have hprob_sum : ∑ x : Fin (m + 1) → D, ∏ i : Fin (m + 1), p (x i).val = 1 := by
    have h1 := (Fintype.prod_sum (fun (_ : Fin (m + 1)) (z : D) => p z.val)).symm
    rw [h1]
    refine Finset.prod_eq_one fun _ _ => ?_
    rw [Finset.sum_coe_sort D p]
    exact hp1
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hm1_pos]
  calc discreteExpectedListError D p A c * ((m : ℝ) + 1)
      = ∑ _k : Fin (m + 1), discreteExpectedListError D p A c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
          push_cast; rfl
    _ = ∑ k : Fin (m + 1), ∑ x : Fin (m + 1) → D, (∏ i : Fin (m + 1), p (x i).val) *
          (if c (x k).val ∈ A (fun j : Fin m =>
              ((x (k.succAbove j)).val, c (x (k.succAbove j)).val)) (x k).val
           then (0 : ℝ) else 1) := Finset.sum_congr rfl fun k _ => (hexch k).symm
    _ = ∑ x : Fin (m + 1) → D, (∏ i : Fin (m + 1), p (x i).val) *
          ∑ k : Fin (m + 1),
            (if c (x k).val ∈ A (fun j : Fin m =>
                ((x (k.succAbove j)).val, c (x (k.succAbove j)).val)) (x k).val
             then (0 : ℝ) else 1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ x : Fin (m + 1) → D, (∏ i : Fin (m + 1), p (x i).val) * (d : ℝ) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_
            (Finset.prod_nonneg fun i _ => hp0 (x i).val (x i).property)
          have hcnt : (∑ k : Fin (m + 1),
              (if c (x k).val ∈ A (fun j : Fin m =>
                  ((x (k.succAbove j)).val, c (x (k.succAbove j)).val)) (x k).val
               then (0 : ℝ) else 1)) =
              ((Finset.univ.filter fun k : Fin (m + 1) =>
                c (x k).val ∉ A (fun j : Fin m =>
                  ((x (k.succAbove j)).val, c (x (k.succAbove j)).val)) (x k).val).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs <;> simp only [Nat.cast_zero, Nat.cast_one]
          rw [hcnt]
          exact_mod_cast hloo (fun i => (x i).val)
    _ = (d : ℝ) := by rw [← Finset.sum_mul, hprob_sum, one_mul]

private theorem orientation_hall_condition {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq (ι → β)] {L d : ℕ} (hL : 1 ≤ L) (C : Finset (ι → β))
    (hC : HasListDSDimLe L d (↑C : ConceptClass ι β))
    [∀ i : ι, DecidableEq ({j : ι // j ≠ i} → β)]
    (U : Finset C) :
    let E := Σ i : ι, (C.image (dropCoord i))
    let G : Finset (E × C) := Finset.univ.filter fun p => dropCoord p.1.1 p.2.val = p.1.2.val
    ∑ _v ∈ U, (Fintype.card ι - d) ≤ ∑ e : E, min L (U.filter fun v => (e, v) ∈ G).card := by
  intro E G
  let U' : Finset (ι → β) := U.image Subtype.val
  have hU'sub : U' ⊆ C := fun _ hc => by
    rcases Finset.mem_image.mp hc with ⟨v, _, rfl⟩; exact v.property
  have hU'card : U'.card = U.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hU'ds : HasListDSDimLe L d (↑U' : ConceptClass ι β) := fun W ⟨P, hPcube, hPmem⟩ =>
    hC W ⟨P, hPcube, fun f hf =>
      let ⟨c, hcU', hcf⟩ := hPmem f hf
      ⟨c, Finset.mem_coe.mpr (hU'sub (Finset.mem_coe.mp hcU')), hcf⟩⟩
  have hsum_split :
      (∑ e : E, ((U.filter fun v => (e, v) ∈ G).card - L)) +
      (∑ e : E, min L (U.filter fun v => (e, v) ∈ G).card) = Fintype.card ι * U.card := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∑ e : E, (((U.filter fun v => (e, v) ∈ G).card - L) +
        min L (U.filter fun v => (e, v) ∈ G).card) = ∑ e : E, (U.filter fun v => (e, v) ∈ G).card :=
      Finset.sum_congr rfl fun _ _ => by omega
    rw [h1, Fintype.sum_sigma]
    trans ∑ _i : ι, U.card
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_coe_sort_eq_attach]
      trans ∑ u ∈ C.image (dropCoord i), (U.filter fun v : C => dropCoord i v.val = u).card
      · refine Finset.sum_bij (fun u _ => u.val) (fun u _ => u.property)
          (fun _ _ _ _ h => Subtype.ext h) (fun u hu => ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩)
          fun u _ => by congr 1; ext v; simp only [Finset.mem_filter, G, Finset.mem_univ, true_and]
      · exact (Finset.card_eq_sum_card_fiberwise (f := fun v : C => dropCoord i v.val)
          (s := U) (t := C.image (dropCoord i))
          fun v _ => Finset.mem_image_of_mem _ v.property).symm
    · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hex_eq :
      ∑ e : E, ((U.filter fun v => (e, v) ∈ G).card - L) = listOneInclusionExcess L U' := by
    rw [Fintype.sum_sigma, listOneInclusionExcess_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_coe_sort_eq_attach]
    trans ∑ u ∈ C.image (dropCoord i), ((U'.filter fun c => dropCoord i c = u).card - L)
    · refine Finset.sum_bij (fun u _ => u.val) (fun u _ => u.property)
        (fun _ _ _ _ h => Subtype.ext h) (fun u hu => ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩)
        fun u _ => congrArg (· - L) (Finset.card_bij (fun v _ => v.val)
          (fun v hv => by
            rcases Finset.mem_filter.mp hv with ⟨hvU, hG⟩
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_image_of_mem _ hvU, (Finset.mem_filter.mp hG).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun c hc => by
            rcases Finset.mem_filter.mp hc with ⟨hcU', hcu⟩
            rcases Finset.mem_image.mp hcU' with ⟨v, hvU, rfl⟩
            exact ⟨v, Finset.mem_filter.mpr
              ⟨hvU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩⟩, rfl⟩))
    · refine (Finset.sum_subset (Finset.image_subset_image hU'sub) fun u _ hnu => ?_).symm
      have hemp : U'.filter (fun c => dropCoord i c = u) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun c hcU' hEq => hnu (hEq ▸ Finset.mem_image_of_mem _ hcU')
      simp only [hemp, Finset.card_empty, Nat.zero_sub]
  have hex_le_dU : listOneInclusionExcess L U' ≤ d * U.card := by
    classical
    exact (listOneInclusionExcess_le hL U' hU'ds).trans
      ((Nat.mul_le_mul_left d (Nat.sub_le _ _)).trans_eq (by rw [hU'card]))
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_sub_left_distrib,
    mul_comm U.card (Fintype.card ι), mul_comm U.card d, ← hex_eq] at *
  set S_ex := ∑ e : E, ((U.filter fun v => (e, v) ∈ G).card - L)
  set S_min := ∑ e : E, min L (U.filter fun v => (e, v) ∈ G).card
  omega

/-- **Theorem 5 (Exact Finite Deterministic `L`-List One-Inclusion Orientation):** Every finite
class `C : Finset (ι → β)` with `HasListDSDimLe L d (↑C)` (`L ≥ 1`) admits a deterministic
`L`-list orientation of its one-inclusion hypergraph with maximum out-degree at most `d`. -/
theorem exists_finite_listOneInclusionOrientation {ι β : Type*} [Fintype ι] [DecidableEq β]
    {L d : ℕ} (hL : 1 ≤ L)
    (C : Finset (ι → β)) (hC : HasListDSDimLe L d (↑C : ConceptClass ι β)) :
    ∃ ϕ : (i : ι) → (({j : ι // j ≠ i} → β) → Finset β),
      (∀ i u, (ϕ i u).card ≤ L) ∧
      ∀ c ∈ C, (Finset.univ.filter fun i : ι => c i ∉ ϕ i (dropCoord i c)).card ≤ d := by
  classical
  let E := Σ i : ι, (C.image (dropCoord i))
  let G : Finset (E × C) := Finset.univ.filter fun p => dropCoord p.1.1 p.2.val = p.1.2.val
  let r : C → ℕ := fun _ => Fintype.card ι - d
  obtain ⟨M, hMG, hMdegE, hMdegV⟩ :=
    (Cslib.Algorithms.Lean.MaxFlow.exists_capacitated_subgraph_iff G (fun _ => L) r).mpr
      fun U => orientation_hall_condition hL C hC U
  let ϕ : (i : ι) → (({j : ι // j ≠ i} → β) → Finset β) := fun i u =>
    if h : u ∈ C.image (dropCoord i) then
      (M.filter fun p => p.1 = ⟨i, ⟨u, h⟩⟩).image fun p => p.2.val i
    else ∅
  refine ⟨ϕ, fun i u => by
    dsimp only [ϕ]; split_ifs with hu
    · exact Finset.card_image_le.trans (hMdegE ⟨i, ⟨u, hu⟩⟩)
    · simp only [Finset.card_empty, Nat.zero_le], fun c hcC => ?_⟩
  let v : C := ⟨c, hcC⟩
  let saved : Finset ι := Finset.univ.filter fun i : ι =>
    (⟨i, ⟨dropCoord i c, Finset.mem_image_of_mem _ hcC⟩⟩, v) ∈ M
  have hsaved_card : saved.card = r v := by
    rw [← hMdegV v]
    refine Finset.card_bij
      (fun i _ => (⟨i, ⟨dropCoord i c, Finset.mem_image_of_mem _ hcC⟩⟩, v))
      (fun _ hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩)
      (fun _ _ _ _ h => congrArg (fun p : E × C => p.1.1) h) ?_
    rintro ⟨⟨i, u⟩, v'⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hpM, rfl⟩
    have hpEq : (⟨i, ⟨dropCoord i c, Finset.mem_image_of_mem _ hcC⟩⟩ : E) = ⟨i, u⟩ :=
      Sigma.ext rfl (heq_of_eq (Subtype.ext (Finset.mem_filter.mp (hMG hpM)).2))
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpEq ▸ hpM⟩, Prod.ext hpEq rfl⟩
  have hdisj : Disjoint saved (Finset.univ.filter fun i : ι => c i ∉ ϕ i (dropCoord i c)) :=
    Finset.disjoint_left.mpr fun i hiS hiM => (Finset.mem_filter.mp hiM).2 <| by
      dsimp only [ϕ]
      have hu : dropCoord i c ∈ C.image (dropCoord i) := Finset.mem_image_of_mem _ hcC
      simp only [hu, ↓reduceDIte]
      exact Finset.mem_image.mpr ⟨(⟨i, ⟨dropCoord i c, hu⟩⟩, v),
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiS).2, rfl⟩, rfl⟩
  have hle_univ :
      saved.card + (Finset.univ.filter fun i : ι => c i ∉ ϕ i (dropCoord i c)).card ≤
        Fintype.card ι := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
  rw [hsaved_card] at hle_univ; dsimp only [r] at hle_univ; omega

private theorem compact_orientation_closed_nonempty {α β : Type*} [DecidableEq α]
    {L d : ℕ} (hL : 1 ≤ L) (C : ConceptClass α β) (hC : HasListDSDimLe L d C) (W : Finset α)
    [TopologicalSpace (Finset W)] [DiscreteTopology (Finset W)]
    [∀ x : W, DecidableEq ({y : W // y ≠ x} → β)]
    (U : Finset {f : W → β // ∃ c ∈ C, ∀ x : W, c x.val = f x}) :
    let V := {f : W → β // ∃ c ∈ C, ∀ x : W, c x.val = f x}
    let K : Set (V → Finset W) :=
      {I | (∀ v ∈ U, (Finset.univ \ I v).card ≤ d) ∧
        (∀ (x : W) (u : {y : W // y ≠ x} → β),
          (U.filter fun v => dropCoord x v.val = u ∧ x ∈ I v).card ≤ L)}
    IsClosed K ∧ K.Nonempty := by
  intro V K
  refine ⟨?_, ?_⟩
  · let πU : (V → Finset W) → (U → Finset W) := fun I v => I v.val
    let S : Set (U → Finset W) :=
      {J | (∀ v : U, (Finset.univ \ J v).card ≤ d) ∧
        (∀ (x : W) (u : {y : W // y ≠ x} → β),
          (U.attach.filter fun v : U => dropCoord x v.val.val = u ∧ x ∈ J v).card ≤ L)}
    have hpre : K = πU ⁻¹' S := by
      ext I; simp only [K, S, πU, Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun v => h1 v.val v.property, fun x u => by
          rw [card_attach_filter U (fun v => dropCoord x v.val = u ∧ x ∈ I v)]; exact h2 x u⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun v hv => h1 ⟨v, hv⟩, fun x u => by
          rw [← card_attach_filter U (fun v => dropCoord x v.val = u ∧ x ∈ I v)]; exact h2 x u⟩
    rw [hpre]
    have _discU : DiscreteTopology (U → Finset W) := Pi.discreteTopology
    exact (isClosed_discrete S).preimage (continuous_pi fun v => continuous_apply v.val)
  · classical
    let U' : Finset (W → β) := U.image Subtype.val
    have hDS_U' : HasListDSDimLe L d (↑U' : ConceptClass W β) := fun S hS => by
      have hsh := listDSShatters_map_of_embedding ⟨Subtype.val, Subtype.val_injective⟩
        (fun _ hu => by
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨v, _, rfl⟩; exact v.property) hS
      simpa only [Finset.card_map] using hC _ hsh
    obtain ⟨ϕ, hϕcard, hϕout⟩ := exists_finite_listOneInclusionOrientation hL U' hDS_U'
    let I : V → Finset W := fun v =>
      Finset.univ.filter fun x : W => v.val x ∈ ϕ x (dropCoord x v.val)
    refine ⟨I, fun v hvU => ?_, fun x u => ?_⟩
    · have hEq : Finset.univ \ I v =
          Finset.univ.filter fun x : W => v.val x ∉ ϕ x (dropCoord x v.val) := by
        ext x; simp only [I, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
      rw [hEq]; exact hϕout v.val (Finset.mem_image_of_mem _ hvU)
    · let F := U.filter fun v => dropCoord x v.val = u ∧ x ∈ I v
      have hinj : Set.InjOn (fun v : V => v.val x) (F : Set V) := fun v₁ hv₁ v₂ hv₂ hEq => by
        apply Subtype.ext; funext y
        by_cases hyx : y = x
        · subst hyx; exact hEq
        · exact (congrFun (Finset.mem_filter.mp hv₁).2.1 ⟨y, hyx⟩).trans
            (congrFun (Finset.mem_filter.mp hv₂).2.1 ⟨y, hyx⟩).symm
      calc F.card = (F.image fun v : V => v.val x).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (ϕ x u).card := Finset.card_le_card fun y hy => by
              rcases Finset.mem_image.mp hy with ⟨v, hvF, rfl⟩
              rcases Finset.mem_filter.mp hvF with ⟨_, hdrop, hxI⟩
              have hmem := (Finset.mem_filter.mp hxI).2; rwa [hdrop] at hmem
        _ ≤ L := hϕcard x u

/-- **Theorem 6 (Transfinite `L`-List One-Inclusion Orientation via Tychonoff Compactness):**
For arbitrary (possibly uncountable) domain `α` and label space `β`, `L ≥ 1`, any concept class
`C : ConceptClass α β` with `HasListDSDimLe L d C`, and any finite `W : Finset α`, there exists a
deterministic `L`-list orientation on `W` incurring at most `d` leave-one-out mistakes on every
`c ∈ C`. -/
theorem exists_transfinite_listOneInclusionOrientation {α β : Type*} [DecidableEq β]
    {L d : ℕ} (hL : 1 ≤ L)
    (C : ConceptClass α β) (hC : HasListDSDimLe L d C) (W : Finset α) :
    ∃ ϕ : (x : W) → (({y : W // y ≠ x} → β) → Finset β),
      (∀ x u, (ϕ x u).card ≤ L) ∧
      ∀ c ∈ C, (Finset.univ.filter fun x : W =>
        c x.val ∉ ϕ x (fun y => c y.val.val)).card ≤ d := by
  classical
  let V := {f : W → β // ∃ c ∈ C, ∀ x : W, c x.val = f x}
  let _topFinsetW : TopologicalSpace (Finset W) := ⊥
  have _discFinsetW : DiscreteTopology (Finset W) := ⟨rfl⟩
  have _compFinsetW : CompactSpace (Finset W) := Finite.compactSpace
  let K (U : Finset V) : Set (V → Finset W) :=
    {I | (∀ v ∈ U, (Finset.univ \ I v).card ≤ d) ∧
      (∀ (x : W) (u : {y : W // y ≠ x} → β),
        (U.filter fun v => dropCoord x v.val = u ∧ x ∈ I v).card ≤ L)}
  have hK_cl_ne : ∀ U : Finset V, IsClosed (K U) ∧ (K U).Nonempty :=
    compact_orientation_closed_nonempty hL C hC W
  have hK_dir : Directed (fun s₁ s₂ => s₁ ⊇ s₂) K := fun U₁ U₂ =>
    ⟨U₁ ∪ U₂,
     fun _ hI => ⟨fun v hv => hI.1 v (Finset.mem_union_left _ hv), fun x u =>
       (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)).trans
         (hI.2 x u)⟩,
     fun _ hI => ⟨fun v hv => hI.1 v (Finset.mem_union_right _ hv), fun x u =>
       (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_right)).trans
         (hI.2 x u)⟩⟩
  obtain ⟨I, hI⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hK_dir (fun U => (hK_cl_ne U).2) (fun U => (hK_cl_ne U).1.isCompact) (fun U => (hK_cl_ne U).1)
  have hI_mem : ∀ U : Finset V, I ∈ K U := Set.mem_iInter.mp hI
  have hsaved_fin : ∀ (x : W) (u : {y : W // y ≠ x} → β),
      ∃ S : Finset β, S.card ≤ L ∧ ∀ v : V, dropCoord x v.val = u → x ∈ I v → v.val x ∈ S := by
    intro x u
    let T : Set V := {v : V | dropCoord x v.val = u ∧ x ∈ I v}
    have hTfin : T.Finite := by
      by_contra hinf
      obtain ⟨U, hUT, hUcard⟩ := Set.Infinite.exists_subset_card_eq hinf (L + 1)
      have hle := (hI_mem U).2 x u
      have hfilt : U.filter (fun v => dropCoord x v.val = u ∧ x ∈ I v) = U :=
        Finset.filter_true_of_mem fun v hv => hUT hv
      rw [hfilt, hUcard] at hle; omega
    let U : Finset V := hTfin.toFinset
    have hUle : U.card ≤ L := by
      have hle := (hI_mem U).2 x u
      have hfilt : U.filter (fun v => dropCoord x v.val = u ∧ x ∈ I v) = U :=
        Finset.filter_true_of_mem fun v hv => hTfin.mem_toFinset.mp hv
      rwa [hfilt] at hle
    exact ⟨U.image fun v => v.val x, Finset.card_image_le.trans hUle, fun v hdrop hxI =>
      Finset.mem_image_of_mem _ (hTfin.mem_toFinset.mpr ⟨hdrop, hxI⟩)⟩
  choose ϕ hϕcard hϕcov using hsaved_fin
  refine ⟨ϕ, hϕcard, fun c hcC => ?_⟩
  let v : V := ⟨fun x : W => c x.val, ⟨c, hcC, fun _ => rfl⟩⟩
  have hsub : (Finset.univ.filter fun x : W => c x.val ∉ ϕ x (fun y => c y.val.val)) ⊆
      Finset.univ \ I v := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxI =>
      (Finset.mem_filter.mp hx).2 (hϕcov x (fun y => c y.val.val) v rfl hxI)⟩
  exact (Finset.card_le_card hsub).trans ((hI_mem {v}).1 v (Finset.mem_singleton_self v))

private noncomputable def orientToLearner {α β : Type*} [DecidableEq α] {m : ℕ}
    (ϕ : (W : Finset α) → (x : W) → (({y : W // y ≠ x} → β) → Finset β)) :
    LabeledSample α β m → α → Finset β := fun S z =>
  if h : ∃ j : Fin m, (S j).1 = z then {(S h.choose).2}
  else
    let W : Finset α := insert z (Finset.univ.image fun j : Fin m => (S j).1)
    let zW : W := ⟨z, Finset.mem_insert_self z _⟩
    let u : {y : W // y ≠ zW} → β := fun y =>
      if hy : ∃ j : Fin m, (S j).1 = y.val.val then (S hy.choose).2
      else (by
        exfalso
        rcases Finset.mem_insert.mp y.val.property with hEq | hImg
        · exact y.property (Subtype.ext hEq)
        · rcases Finset.mem_image.mp hImg with ⟨j, _, hj⟩; exact hy ⟨j, hj⟩)
    ϕ W zW u

private theorem orientToLearner_apply_unseen {α β : Type*} [DecidableEq α] {m : ℕ}
    (ϕ : (W : Finset α) → (x : W) → (({y : W // y ≠ x} → β) → Finset β))
    (c : α → β) (x : Fin (m + 1) → α) (k : Fin (m + 1))
    (hno : ∀ j : Fin m, x (k.succAbove j) ≠ x k) :
    orientToLearner ϕ (fun j : Fin m => (x (k.succAbove j), c (x (k.succAbove j)))) (x k) =
      ϕ (Finset.univ.image x) ⟨x k, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩
        (fun y => c y.val.val) := by
  let W : Finset α := Finset.univ.image x
  have hno' : ¬ ∃ j : Fin m, (x (k.succAbove j), c (x (k.succAbove j))).1 = x k :=
    fun ⟨j, hj⟩ => hno j hj
  have hWeq : insert (x k) (Finset.univ.image fun j : Fin m => x (k.succAbove j)) = W := by
    ext z; simp only [W, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨k, rfl⟩
      · exact ⟨k.succAbove j, rfl⟩
    · rintro ⟨i, rfl⟩
      by_cases hik : i = k
      · exact Or.inl (congrArg x hik)
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik; exact Or.inr ⟨j, rfl⟩
  have hu_eq : ∀ (W' : Finset α) (_ : W' = W) (zW' : W') (_ : zW'.val = x k)
      (u' : {y : W' // y ≠ zW'} → β) (_ : ∀ y, u' y = c y.val.val),
      ϕ W' zW' u' =
        ϕ W ⟨x k, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩ (fun y => c y.val.val) := by
    intro W' hW'; subst hW'; intro zW' hz u' hu'
    have hzEq : zW' = ⟨x k, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩ := Subtype.ext hz
    subst hzEq; congr 1; funext y; exact hu' y
  dsimp only [orientToLearner]
  simp only [hno', ↓reduceDIte]
  refine hu_eq _ hWeq _ rfl _ fun y => ?_
  split_ifs with hy
  · exact congrArg c hy.choose_spec
  · exfalso
    rcases Finset.mem_insert.mp y.val.property with hEq | hImg
    · exact y.property (Subtype.ext hEq)
    · rcases Finset.mem_image.mp hImg with ⟨j, _, hj⟩; exact hy ⟨j, hj⟩

/-- **Theorem 7 (Optimal Deterministic `L`-List One-Inclusion Learner):** For arbitrary `α, β`,
`L ≥ 1`, `C : ConceptClass α β` with `HasListDSDimLe L d C`, and any sample size `m : ℕ`, there
exists a deterministic `L`-list learner `A` that is consistent on every realizable `m`-sample and
incurs at most `d` leave-one-out mistakes on every `(m + 1)`-tuple of instances (including
repetitions). -/
theorem exists_listOneInclusionLearner_leaveOneOut {α β : Type*} [DecidableEq β]
    {L d : ℕ} (hL : 1 ≤ L) (C : ConceptClass α β) (hC : HasListDSDimLe L d C) (m : ℕ) :
    ∃ A : LabeledSample α β m → α → Finset β,
      (∀ S x, (A S x).card ≤ L) ∧
      (∀ c ∈ C, ∀ (x : Fin m → α) (i : Fin m),
        c (x i) ∈ A (fun j => (x j, c (x j))) (x i)) ∧
      (∀ c ∈ C, ∀ (x : Fin (m + 1) → α),
        (Finset.univ.filter fun k : Fin (m + 1) =>
          c (x k) ∉ A (fun j : Fin m =>
            (x (k.succAbove j), c (x (k.succAbove j)))) (x k)).card ≤ d) := by
  classical
  choose ϕ hϕcard hϕout using fun W => exists_transfinite_listOneInclusionOrientation hL C hC W
  let A : LabeledSample α β m → α → Finset β := orientToLearner ϕ
  refine ⟨A, fun S z => by
    dsimp only [A, orientToLearner]; split_ifs
    · simpa only [Finset.card_singleton] using hL
    · exact hϕcard _ _ _, fun c _ x i => by
    dsimp only [A, orientToLearner]
    have hex : ∃ j : Fin m, (x j, c (x j)).1 = x i := ⟨i, rfl⟩
    simp only [hex, ↓reduceDIte, Finset.mem_singleton]
    exact (congrArg c hex.choose_spec).symm, fun c hcC x => ?_⟩
  let W : Finset α := Finset.univ.image x
  let badIdx : Finset (Fin (m + 1)) := Finset.univ.filter fun k : Fin (m + 1) =>
    c (x k) ∉ A (fun j : Fin m => (x (k.succAbove j), c (x (k.succAbove j)))) (x k)
  have huniq : ∀ k ∈ badIdx, ∀ j : Fin m, x (k.succAbove j) ≠ x k := fun k hk j hEq =>
    (Finset.mem_filter.mp hk).2 <| by
      dsimp only [A, orientToLearner]
      have hex : ∃ j' : Fin m, (x (k.succAbove j'), c (x (k.succAbove j'))).1 = x k := ⟨j, hEq⟩
      simp only [hex, ↓reduceDIte, Finset.mem_singleton]
      exact (congrArg c hex.choose_spec).symm
  have hinj : Set.InjOn
      (fun k : Fin (m + 1) => (⟨x k, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩ : W))
      (badIdx : Set (Fin (m + 1))) := fun k₁ hk₁ k₂ hk₂ hEq => by
    by_contra hne
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
    exact huniq k₁ hk₁ j (by rw [hj]; exact (congrArg Subtype.val hEq).symm)
  have hmaps : badIdx.image (fun k => (⟨x k, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩ : W)) ⊆
      Finset.univ.filter fun w : W => c w.val ∉ ϕ W w (fun y => c y.val.val) := fun w hw => by
    rcases Finset.mem_image.mp hw with ⟨k, hk, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hnot := (Finset.mem_filter.mp hk).2
    dsimp only [A] at hnot
    rwa [orientToLearner_apply_unseen ϕ c x k (huniq k hk)] at hnot
  calc badIdx.card
      = (badIdx.image fun k => (⟨x k, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩ : W)).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ.filter fun w : W => c w.val ∉ ϕ W w (fun y => c y.val.val)).card :=
          Finset.card_le_card hmaps
    _ ≤ d := hϕout W c hcC

/-- **Corollary 8 (Exact Expected `L`-List Error Upper Bound `≤ d / (m + 1)`):** For arbitrary
`α, β`, `L ≥ 1`, `C : ConceptClass α β` with `HasListDSDimLe L d C`, and any sample size `m : ℕ`,
there exists a deterministic `L`-list learner `A` whose expected `L`-list error is at most
`d / (m + 1)` for every target `c ∈ C` and every discrete probability distribution `(D, p)`. -/
theorem exists_listOneInclusionLearner_expectedError_le {α β : Type*}
    {L d : ℕ} (hL : 1 ≤ L) (C : ConceptClass α β) (hC : HasListDSDimLe L d C) (m : ℕ) :
    ∃ A : LabeledSample α β m → α → Finset β,
      (∀ S x, (A S x).card ≤ L) ∧
      ∀ c ∈ C, ∀ (D : Finset α) (p : α → ℝ),
        (∀ z ∈ D, 0 ≤ p z) → (∑ z ∈ D, p z = 1) →
        discreteExpectedListError D p A c ≤ (d : ℝ) / ((m : ℝ) + 1) := by
  classical
  obtain ⟨A, hAcard, _, hAloo⟩ := exists_listOneInclusionLearner_leaveOneOut hL C hC m
  exact ⟨A, hAcard, fun c hcC D p hp0 hp1 =>
    expectedError_le_of_leaveOneOut_le A c (hAloo c hcC) D p hp0 hp1⟩

end Cslib.MachineLearning.PACLearning
