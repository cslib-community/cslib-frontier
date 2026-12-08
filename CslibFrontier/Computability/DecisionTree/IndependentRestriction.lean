/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Probability.PMF.KWiseIndependentCoords
import CslibFrontier.Computability.DecisionTree.Composition
import CslibFrontier.Computability.DecisionTree.Prune
import CslibFrontier.Computability.DecisionTree.Restrict
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decision trees under random restrictions of bounded independence

A random restriction (partial assignment) whose coordinates are `k`-wise independent
(`Cslib.Probability.PMF.IsKWiseIndependentCoords`) rarely leaves many of the variables queried by
a decision tree free. If every coordinate is free with probability at most `p` and the tree has
depth `m ≤ k`, then some input agreeing with the restriction makes the tree query more than `s`
free variables with probability at most `2 ^ s (m choose (s + 1)) p ^ (s + 1)`
(`Cslib.DecisionTree.toReal_toOuterMeasure_exists_lt_card_queries_inter_free_le`): the run of the
tree reads one new coordinate at a time, and a free coordinate can be answered in two ways.

Hence **an arbitrary function of shallow decision trees is shallow under such a restriction**
[Chen, Hirahara, Oliveira, Pich, Rajgopal and Santhanam, Lemma 56, p. 70:35]
[ChenHiraharaOliveiraPichRajgopalSanthanam2020]: for `T` trees of depth at most `k` and a
`k (s + 1)`-wise independent restriction leaving each variable free with probability at most
`1 / (T k²)`, any function of their outputs has decision tree complexity above `s` under the
restriction with probability at most `(2 e² / (k (s + 1))) ^ (s + 1)`
(`Cslib.DecisionTree.toReal_toOuterMeasure_lt_complexity_comp_fill_le`). The two values of a fixed
coordinate need not be equally likely.

## Main results

* `Cslib.DecisionTree.toReal_toOuterMeasure_exists_lt_card_queries_inter_free_le`: one tree.
* `Cslib.DecisionTree.toReal_toOuterMeasure_lt_complexity_comp_fill_le`: Lemma 56.

## References

* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
-/

public section

namespace Cslib.DecisionTree

open Cslib.BitString Cslib.Probability Finset

variable {ι β γ : Type*} [Fintype ι] [DecidableEq ι] {μ : PMF (PartialAssignment ι)} {k : ℕ}

/-- The bound on the probability that a run of depth `m` meets `r` free coordinates. -/
private noncomputable def runBound (p : ℝ) (m r : ℕ) : ℝ :=
  if r = 0 then 1 else 2 ^ (r - 1) * m.choose r * p ^ r

private theorem runBound_mono {p : ℝ} (hp : 0 ≤ p) {m m' : ℕ} (h : m ≤ m') (r : ℕ) :
    runBound p m r ≤ runBound p m' r := by
  unfold runBound
  split_ifs
  · exact le_rfl
  · gcongr

/-- One query: it is fixed with probability `1 - q`, and the run goes on; it is free with
probability `q ≤ p`, and the run goes on with either answer, needing one free coordinate fewer. -/
private theorem runBound_step {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (m r : ℕ) :
    (1 - q) * runBound p m (r + 1) + (if r = 0 then q else 2 * q * runBound p m r) ≤
      runBound p (m + 1) (r + 1) := by
  have hp : 0 ≤ p := hq.trans hqp
  cases r with
  | zero =>
    have : 0 ≤ q * ((m : ℝ) * p) := by positivity
    simp only [runBound, zero_add, one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, one_mul,
      Nat.choose_one_right, pow_one, Nat.cast_add, Nat.cast_one]
    linarith
  | succ r =>
    simp only [runBound, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Nat.choose_succ_succ' m (r + 1), Nat.cast_add]
    have h1 : (1 - q) * (2 ^ (r + 1) * (m.choose (r + 1 + 1) : ℝ) * p ^ (r + 1 + 1)) ≤
        2 ^ (r + 1) * (m.choose (r + 1 + 1) : ℝ) * p ^ (r + 1 + 1) :=
      mul_le_of_le_one_left (by positivity) (by linarith)
    have h2 : 2 * q * (2 ^ r * (m.choose (r + 1) : ℝ) * p ^ (r + 1)) ≤
        2 ^ (r + 1) * (m.choose (r + 1) : ℝ) * p ^ (r + 1 + 1) :=
      calc 2 * q * (2 ^ r * (m.choose (r + 1) : ℝ) * p ^ (r + 1))
          ≤ 2 * p * (2 ^ r * (m.choose (r + 1) : ℝ) * p ^ (r + 1)) := by gcongr
        _ = 2 ^ (r + 1) * (m.choose (r + 1) : ℝ) * p ^ (r + 1 + 1) := by ring
    refine (add_le_add h1 h2).trans_eq ?_
    ring

/-- The restrictions agreeing with `v` on `A`. -/
private def cylinder (A : Finset ι) (v : PartialAssignment ι) : Set (PartialAssignment ι) :=
  {ρ | ∀ j ∈ A, ρ j = v j}

/-- The restrictions with an agreeing input, which reads `a` on `A`, on which `t` queries at least
`r` free variables outside `A`. -/
private def meets (t : DecisionTree ι β) (A : Finset ι) (a : ι → Bool) (r : ℕ) :
    Set (PartialAssignment ι) :=
  {ρ | ∃ y, ρ.Agrees y ∧ (∀ j ∈ A, y j = a j) ∧ r ≤ #((t.queries y ∩ ρ.free) \ A)}

omit [Fintype ι] [DecidableEq ι] in
/-- The values of one coordinate have total probability one. -/
private theorem sum_toReal_apply_eq (μ : PMF (PartialAssignment ι)) (i : ι) :
    (μ.toOuterMeasure {ρ | ρ i = none}).toReal +
      ((μ.toOuterMeasure {ρ | ρ i = some true}).toReal +
        (μ.toOuterMeasure {ρ | ρ i = some false}).toReal) = 1 := by
  have h := PMF.toOuterMeasure_biUnion_finset μ univ (B := fun o : Option Bool => {ρ | ρ i = o})
    fun a _ b _ hab => Set.disjoint_left.2 fun ρ ha hb => hab (ha.symm.trans hb)
  have hu : (⋃ o ∈ (univ : Finset (Option Bool)), {ρ : PartialAssignment ι | ρ i = o}) =
      Set.univ := Set.eq_univ_of_forall fun ρ => Set.mem_iUnion₂.2 ⟨ρ i, mem_univ _, rfl⟩
  rw [hu, (μ.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _)] at h
  have := congrArg ENNReal.toReal h.symm
  rw [ENNReal.toReal_sum fun o _ => PMF.toOuterMeasure_ne_top _ _, ENNReal.toReal_one] at this
  simpa [Fintype.sum_option] using this

/-- A restriction on which a run of `node i t₀ t₁` meets `r + 1` free coordinates outside `A`
either fixes `i`, and the run of the corresponding subtree meets `r + 1`, or leaves `i` free, and
the run of one of the subtrees meets `r`. -/
private theorem exists_mem_meets_subtree {i : ι} {t₀ t₁ : DecisionTree ι β} {A : Finset ι}
    {v ρ : PartialAssignment ι} {a : ι → Bool} {r : ℕ}
    (h : ρ ∈ cylinder A v ∩ meets (node i t₀ t₁) A a (r + 1)) :
    ∃ b, ρ i = some b ∧ ρ ∈ cylinder (insert i A) (Function.update v i (some b)) ∩
          meets (bif b then t₁ else t₀) (insert i A) (Function.update a i b) (r + 1) ∨
        ρ i = none ∧ ρ ∈ cylinder (insert i A) (Function.update v i none) ∩
          meets (bif b then t₁ else t₀) (insert i A) (Function.update a i b) r := by
  obtain ⟨hv, y, hy, hya, hr⟩ := h
  have hcyl : ρ ∈ cylinder (insert i A) (Function.update v i (ρ i)) := fun j hj => by
    rcases eq_or_ne j i with rfl | hji
    · rw [Function.update_self]
    · rw [Function.update_of_ne hji]
      exact hv j ((mem_insert.1 hj).resolve_left hji)
  have hagree : ∀ j ∈ insert i A, y j = Function.update a i (y i) j := fun j hj => by
    rcases eq_or_ne j i with rfl | hji
    · rw [Function.update_self]
    · rw [Function.update_of_ne hji]
      exact hya j ((mem_insert.1 hj).resolve_left hji)
  have hq : (node i t₀ t₁).queries y = insert i ((bif y i then t₁ else t₀).queries y) := by
    rw [queries_node]
    cases y i <;> rfl
  have hsub : ((node i t₀ t₁).queries y ∩ ρ.free) \ A ⊆
      insert i (((bif y i then t₁ else t₀).queries y ∩ ρ.free) \ insert i A) := by
    intro j hj
    rw [hq] at hj
    simp only [mem_sdiff, mem_inter, mem_insert] at hj ⊢
    tauto
  refine ⟨y i, ?_⟩
  cases hρ : ρ i with
  | some b =>
    have hyb : y i = b := hy i b hρ
    have hiS : i ∉ ((node i t₀ t₁).queries y ∩ ρ.free) \ A := by simp [hρ]
    have hr' := hr.trans (card_le_card ((subset_insert_iff_of_notMem hiS).1 hsub))
    exact Or.inl ⟨congrArg some hyb.symm, hyb ▸ hρ ▸ hcyl, y, hy, hagree, hr'⟩
  | none =>
    have hr' : r ≤ #(((bif y i then t₁ else t₀).queries y ∩ ρ.free) \ insert i A) :=
      Nat.le_of_succ_le_succ ((hr.trans (card_le_card hsub)).trans (card_insert_le _ _))
    exact Or.inr ⟨rfl, hρ ▸ hcyl, y, hy, hagree, hr'⟩

/-- A run of a tree meets a query of a coordinate it has not read: the coordinate is fixed, and the
run goes on, or free, and the run goes on with either answer. -/
private theorem toReal_cylinder_inter_meets_node_le {p : ℝ}
    (hμ : PMF.IsKWiseIndependentCoords k μ)
    (hp : ∀ i, (μ.toOuterMeasure {ρ | ρ i = none}).toReal ≤ p) {i : ι}
    {t₀ t₁ : DecisionTree ι β} {A : Finset ι} (hi : i ∉ A) (hA : #A < k) (v : PartialAssignment ι)
    (a : ι → Bool) (r m : ℕ)
    (ih : ∀ (b : Bool) (o : Option Bool) (r' : ℕ),
      (μ.toOuterMeasure (cylinder (insert i A) (Function.update v i o) ∩
        meets (bif b then t₁ else t₀) (insert i A) (Function.update a i b) r')).toReal ≤
      (μ.toOuterMeasure (cylinder (insert i A) (Function.update v i o))).toReal *
        runBound p m r') :
    (μ.toOuterMeasure (cylinder A v ∩ meets (node i t₀ t₁) A a (r + 1))).toReal ≤
      (μ.toOuterMeasure (cylinder A v)).toReal * runBound p (m + 1) (r + 1) := by
  let C (o : Option Bool) := cylinder (insert i A) (Function.update v i o)
  let E (o : Option Bool) (b : Bool) (r' : ℕ) :=
    C o ∩ meets (bif b then t₁ else t₀) (insert i A) (Function.update a i b) r'
  let F : Set (PartialAssignment ι) := if r = 0 then C none else E none false r ∪ E none true r
  have hC (o : Option Bool) : (μ.toOuterMeasure (C o)).toReal =
      (μ.toOuterMeasure {ρ | ρ i = o}).toReal * (μ.toOuterMeasure (cylinder A v)).toReal := by
    rw [← ENNReal.toReal_mul]
    exact congrArg _ (hμ.toOuterMeasure_insert hi hA v o)
  have hcover : ∀ ρ ∈ cylinder A v ∩ meets (node i t₀ t₁) A a (r + 1),
      ρ ∈ (E (some false) false (r + 1) ∪ E (some true) true (r + 1)) ∨ ρ ∈ F := by
    intro ρ hρ
    obtain ⟨b, ⟨-, hE⟩ | ⟨-, hE⟩⟩ := exists_mem_meets_subtree hρ
    · refine Or.inl ?_
      cases b
      exacts [Or.inl hE, Or.inr hE]
    refine Or.inr ?_
    unfold F
    split_ifs
    · exact hE.1
    cases b
    exacts [Or.inl hE, Or.inr hE]
  have hunion (s t : Set (PartialAssignment ι)) :
      (μ.toOuterMeasure (s ∪ t)).toReal ≤ (μ.toOuterMeasure s).toReal +
        (μ.toOuterMeasure t).toReal := PMF.toOuterMeasure_toReal_le_add μ fun _ h => h
  have hfixed : (μ.toOuterMeasure (E (some false) false (r + 1) ∪
      E (some true) true (r + 1))).toReal ≤ (μ.toOuterMeasure (cylinder A v)).toReal *
        ((1 - (μ.toOuterMeasure {ρ | ρ i = none}).toReal) * runBound p m (r + 1)) := by
    refine (hunion _ _).trans ((add_le_add (ih false _ _) (ih true _ _)).trans_eq ?_)
    rw [hC, hC, ← sum_toReal_apply_eq μ i]
    ring
  have hfree : (μ.toOuterMeasure F).toReal ≤ (μ.toOuterMeasure (cylinder A v)).toReal *
      (if r = 0 then (μ.toOuterMeasure {ρ | ρ i = none}).toReal
        else 2 * (μ.toOuterMeasure {ρ | ρ i = none}).toReal * runBound p m r) := by
    unfold F
    split_ifs
    · rw [hC, mul_comm]
    · refine (hunion _ _).trans ((add_le_add (ih false _ _) (ih true _ _)).trans_eq ?_)
      rw [hC]
      ring
  refine (PMF.toOuterMeasure_toReal_le_add μ hcover).trans ((add_le_add hfixed hfree).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (runBound_step ENNReal.toReal_nonneg (hp i) m r)
    ENNReal.toReal_nonneg

/-- The run of a tree on a random restriction, from the coordinates `A` already read. -/
private theorem toReal_cylinder_inter_meets_le {p : ℝ} (hμ : PMF.IsKWiseIndependentCoords k μ)
    (hp : ∀ i, (μ.toOuterMeasure {ρ | ρ i = none}).toReal ≤ p) (t : DecisionTree ι β)
    (A : Finset ι) (v : PartialAssignment ι) (a : ι → Bool) (ht : t.depth + #A ≤ k) (r : ℕ) :
    (μ.toOuterMeasure (cylinder A v ∩ meets t A a r)).toReal ≤
      (μ.toOuterMeasure (cylinder A v)).toReal * runBound p t.depth r := by
  cases r with
  | zero =>
    rw [runBound, ite_eq_left rfl, mul_one]
    exact ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (μ.toOuterMeasure.mono Set.inter_subset_left)
  | succ r =>
    induction t generalizing A v a r with
    | leaf b =>
      have h : meets (leaf b : DecisionTree ι β) A a (r + 1) = ∅ :=
        Set.eq_empty_of_forall_notMem fun ρ ⟨y, _, _, hr⟩ => by simp at hr
      simp [h, runBound]
    | node i t₀ t₁ ih₀ ih₁ =>
      have hp0 : 0 ≤ p := ENNReal.toReal_nonneg.trans (hp i)
      rw [depth_node] at ht ⊢
      have hsub (b : Bool) : (bif b then t₁ else t₀).depth ≤ max t₀.depth t₁.depth := by
        cases b
        exacts [le_max_left _ _, le_max_right _ _]
      have ih (b : Bool) (B : Finset ι) (w : PartialAssignment ι) (c : ι → Bool)
          (hB : #B + max t₀.depth t₁.depth ≤ k) (r' : ℕ) :
          (μ.toOuterMeasure (cylinder B w ∩ meets (bif b then t₁ else t₀) B c r')).toReal ≤
            (μ.toOuterMeasure (cylinder B w)).toReal *
              runBound p (max t₀.depth t₁.depth) r' := by
        have hd : (bif b then t₁ else t₀).depth + #B ≤ k := by
          have := hsub b
          omega
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (runBound_mono hp0 (hsub b) r')
          ENNReal.toReal_nonneg)
        cases r' with
        | zero =>
          rw [runBound, ite_eq_left rfl, mul_one]
          exact ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
            (μ.toOuterMeasure.mono Set.inter_subset_left)
        | succ r' =>
          cases b
          exacts [ih₀ B w c hd r', ih₁ B w c hd r']
      by_cases hi : i ∈ A
      · have hmeets : cylinder A v ∩ meets (node i t₀ t₁) A a (r + 1) ⊆
            cylinder A v ∩ meets (bif a i then t₁ else t₀) A a (r + 1) := by
          rintro ρ ⟨hv, y, hy, hya, hr⟩
          refine ⟨hv, y, hy, hya, hr.trans (card_le_card fun j hj => ?_)⟩
          have hq : (node i t₀ t₁).queries y = insert i ((bif a i then t₁ else t₀).queries y) := by
            rw [queries_node, hya i hi]
            cases a i <;> rfl
          rw [hq] at hj
          simp only [mem_sdiff, mem_inter, mem_insert] at hj ⊢
          rcases hj with ⟨⟨rfl | hj, hf⟩, hjA⟩
          exacts [absurd hi hjA, ⟨⟨hj, hf⟩, hjA⟩]
        refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
          (μ.toOuterMeasure.mono hmeets)).trans ((ih _ A v a (by omega) _).trans ?_)
        exact mul_le_mul_of_nonneg_left (runBound_mono hp0 (Nat.le_succ _) _) ENNReal.toReal_nonneg
      · refine toReal_cylinder_inter_meets_node_le hμ hp hi (by omega) v a r _
          fun b o r' => ih b _ _ _ ?_ r'
        rw [card_insert_of_notMem hi]
        omega

/-- **A decision tree meets few free variables of a random restriction.** If the coordinates of a
random restriction are `k`-wise independent, each free with probability at most `p`, and `t` has
depth at most `k`, then the probability that on some input agreeing with the restriction `t`
queries more than `s` free variables is at most `2 ^ s (t.depth choose (s + 1)) p ^ (s + 1)`. -/
theorem toReal_toOuterMeasure_exists_lt_card_queries_inter_free_le
    (hμ : PMF.IsKWiseIndependentCoords k μ) (t : DecisionTree ι β) (ht : t.depth ≤ k) {p : ℝ}
    (hp : ∀ i, (μ.toOuterMeasure {ρ | ρ i = none}).toReal ≤ p) (s : ℕ) :
    (μ.toOuterMeasure {ρ | ∃ x, s < #(t.queries (ρ.fill x) ∩ ρ.free)}).toReal ≤
      2 ^ s * t.depth.choose (s + 1) * p ^ (s + 1) := by
  have h := toReal_cylinder_inter_meets_le hμ hp t ∅ (fun _ => none) (fun _ => false)
    (by simpa using ht) (s + 1)
  have hcyl : cylinder (∅ : Finset ι) (fun _ => none) = Set.univ :=
    Set.eq_univ_of_forall fun ρ j hj => absurd hj (notMem_empty j)
  rw [hcyl, Set.univ_inter, (μ.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _),
    ENNReal.toReal_one, one_mul, runBound, ite_eq_right (Nat.succ_ne_zero s),
    Nat.add_sub_cancel] at h
  have hsub : {ρ : PartialAssignment ι | ∃ x, s < #(t.queries (ρ.fill x) ∩ ρ.free)} ⊆
      meets t ∅ (fun _ => false) (s + 1) := fun ρ ⟨x, hx⟩ =>
    ⟨ρ.fill x, PartialAssignment.agrees_fill ρ x, fun j hj => absurd hj (notMem_empty j),
      by rwa [sdiff_empty]⟩
  exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (μ.toOuterMeasure.mono hsub)).trans h

/-- The counting in Lemma 56: the choices of `min T (s + 1)` of the `T` trees, of the answers, and
of `s + 1` free queries among those of the chosen trees. -/
private theorem choose_mul_choose_mul_le {T k s : ℕ} (hT : 0 < T) (hk : 0 < k) :
    (T.choose (min T (s + 1)) : ℝ) *
        (2 ^ s * (min T (s + 1) * k).choose (s + 1) * ((T : ℝ) * k ^ 2)⁻¹ ^ (s + 1)) ≤
      (2 * Real.exp 1 ^ 2 / (k * (s + 1))) ^ (s + 1) := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hT' : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hchoose : (T.choose (min T (s + 1)) : ℝ) * (min T (s + 1) * k).choose (s + 1) ≤
      (Real.exp 1 ^ 2 * T * k / (s + 1)) ^ (s + 1) := by
    rcases le_total (s + 1) T with h | h
    · rw [min_eq_right h]
      refine (mul_le_mul (Nat.choose_le_exp_mul_div_pow _ _) (Nat.choose_le_exp_mul_div_pow _ _)
        (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
      rw [← mul_pow]
      congr 1
      push_cast
      field_simp
    · rw [min_eq_left h, Nat.choose_self, Nat.cast_one, one_mul]
      refine (Nat.choose_le_exp_mul_div_pow _ _).trans
        (pow_le_pow_left₀ (by positivity) ?_ _)
      push_cast
      rw [← mul_assoc]
      gcongr
      exact le_self_pow₀ he two_ne_zero
  calc _ = 2 ^ s * ((T : ℝ) * k ^ 2)⁻¹ ^ (s + 1) *
        ((T.choose (min T (s + 1)) : ℝ) * (min T (s + 1) * k).choose (s + 1)) := by ring
    _ ≤ 2 ^ (s + 1) * ((T : ℝ) * k ^ 2)⁻¹ ^ (s + 1) *
        (Real.exp 1 ^ 2 * T * k / (s + 1)) ^ (s + 1) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity)) hchoose (by positivity)
        (by positivity)
      exact pow_le_pow_right₀ one_le_two s.le_succ
    _ = (2 * Real.exp 1 ^ 2 / (k * (s + 1))) ^ (s + 1) := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      field_simp

/-- If a function of the outputs of the trees `D` is deep under `ρ`, then some `min T (s + 1)` of
the trees, run one after another, query more than `s` free variables on some input. -/
private theorem exists_powersetCard_lt_card_queries_inter_free {T s : ℕ}
    (D : Fin T → DecisionTree ι β) (O : (Fin T → β) → γ) {ρ : PartialAssignment ι}
    (hρ : s < complexity fun x => O fun j => (D j).eval (ρ.fill x)) :
    ∃ U ∈ powersetCard (min T (s + 1)) (univ : Finset (Fin T)),
      ∃ x, s < #((seqFin fun j : Fin #U => D (U.equivFin.symm j)).queries (ρ.fill x) ∩ ρ.free) := by
  obtain ⟨x, hx⟩ : ∃ x, s < #((seqFin D).queries (ρ.fill x) ∩ ρ.free) := by
    by_contra! h
    have hO : (fun x => O fun j => (D j).eval (ρ.fill x)) =
        O ∘ fun x => (seqFin D).eval (ρ.fill x) :=
      funext fun x => by rw [Function.comp_apply, eval_seqFin]
    refine Nat.not_lt.2 ?_ hρ
    rw [hO]
    exact (complexity_comp_le O _).trans (complexity_eval_fill_le _ ρ h)
  obtain ⟨S, hS, hScard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hx)
  have hmem (i : S) : ∃ j, i.val ∈ (D j).queries (ρ.fill x) := by
    have h := (mem_inter.1 (hS i.property)).1
    rw [queries_seqFin, mem_biUnion] at h
    exact h.imp fun _ h => h.2
  choose f hf using hmem
  have hcard : #(S.attach.image f) ≤ min T (s + 1) :=
    le_min ((card_le_univ _).trans_eq (Fintype.card_fin T))
      (card_image_le.trans_eq (card_attach.trans hScard))
  obtain ⟨U, hfU, hU⟩ := exists_superset_card_eq hcard
    ((min_le_left _ _).trans_eq (Fintype.card_fin T).symm)
  refine ⟨U, mem_powersetCard.2 ⟨subset_univ _, hU⟩, x, ?_⟩
  refine Nat.lt_of_succ_le (hScard.symm.le.trans (card_le_card fun i hi => ?_))
  refine mem_inter.2 ⟨?_, (mem_inter.1 (hS hi)).2⟩
  rw [queries_seqFin, mem_biUnion]
  refine ⟨U.equivFin ⟨f ⟨i, hi⟩, hfU (mem_image_of_mem f (mem_attach _ _))⟩, mem_univ _, ?_⟩
  rw [Equiv.symm_apply_apply]
  exact hf ⟨i, hi⟩

omit [Fintype ι] [DecidableEq ι] in
/-- **An arbitrary function of shallow decision trees is shallow under a random restriction of
bounded independence** [Chen, Hirahara, Oliveira, Pich, Rajgopal and Santhanam, Lemma 56, p. 70:35]
[ChenHiraharaOliveiraPichRajgopalSanthanam2020]. Let `D` be `T` decision trees of depth at most
`k` and `O` any function of their outputs. If the coordinates of a random restriction are
`k (s + 1)`-wise independent and each is free with probability at most `1 / (T k²)` (stated as a
product, which is no condition when `T k = 0`), then `O ∘ D` has decision tree complexity above `s`
under the restriction with probability at most `(2 e² / (k (s + 1))) ^ (s + 1)`. -/
theorem toReal_toOuterMeasure_lt_complexity_comp_fill_le [Finite ι] {T s : ℕ}
    (hμ : PMF.IsKWiseIndependentCoords (k * (s + 1)) μ) (D : Fin T → DecisionTree ι β)
    (hD : ∀ j, (D j).depth ≤ k) (O : (Fin T → β) → γ)
    (hfree : ∀ i, (μ.toOuterMeasure {ρ | ρ i = none}).toReal * ((T : ℝ) * k ^ 2) ≤ 1) :
    (μ.toOuterMeasure
        {ρ | s < complexity fun x => O fun j => (D j).eval (ρ.fill x)}).toReal ≤
      (2 * Real.exp 1 ^ 2 / (k * (s + 1))) ^ (s + 1) := by
  classical
  have := Fintype.ofFinite ι
  rcases Nat.eq_zero_or_pos (T * k) with h0 | h0
  · have hconst (ρ : PartialAssignment ι) :
        complexity (fun x => O fun j => (D j).eval (ρ.fill x)) = 0 := by
      refine complexity_eq_zero_iff.2 fun x y => congrArg O (funext fun j => ?_)
      rcases Nat.mul_eq_zero.1 h0 with rfl | rfl
      · exact j.elim0
      · cases h : D j with
        | leaf b => rfl
        | node i t₀ t₁ => simpa [h] using hD j
    have hempty : {ρ : PartialAssignment ι | s < complexity fun x => O fun j =>
        (D j).eval (ρ.fill x)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ρ h => by simp [hconst ρ] at h
    rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity
  have hT : 0 < T := Nat.pos_of_mul_pos_right h0
  have hk : 0 < k := Nat.pos_of_mul_pos_left h0
  have hTk : (0 : ℝ) < T * k ^ 2 := mul_pos (Nat.cast_pos.2 hT) (pow_pos (Nat.cast_pos.2 hk) 2)
  set m := min T (s + 1) with hm
  -- the trees of `U` run one after another
  let run (U : Finset (Fin T)) := seqFin fun j : Fin #U => D (U.equivFin.symm j)
  have hbound : ∀ U ∈ powersetCard m (univ : Finset (Fin T)),
      (μ.toOuterMeasure {ρ | ∃ x, s < #((run U).queries (ρ.fill x) ∩ ρ.free)}).toReal ≤
        2 ^ s * (m * k).choose (s + 1) * ((T : ℝ) * k ^ 2)⁻¹ ^ (s + 1) := by
    intro U hU
    have hdepth : (run U).depth ≤ m * k :=
      (mem_powersetCard.1 hU).2 ▸ depth_seqFin_le _ fun _ => hD _
    have hmk : m * k ≤ k * (s + 1) :=
      (Nat.mul_le_mul_right k (min_le_right _ _)).trans_eq (Nat.mul_comm _ _)
    refine (toReal_toOuterMeasure_exists_lt_card_queries_inter_free_le hμ (run U)
      (hdepth.trans hmk) (p := ((T : ℝ) * k ^ 2)⁻¹)
      (fun i => by simpa only [one_div] using (le_div_iff₀ hTk).2 (hfree i)) s).trans ?_
    gcongr
  refine (PMF.toOuterMeasure_toReal_le_card_mul μ _ _ (fun ρ hρ =>
    exists_powersetCard_lt_card_queries_inter_free D O (ρ := ρ) hρ) hbound).trans ?_
  rw [card_powersetCard, card_univ, Fintype.card_fin]
  exact choose_mul_choose_mul_le hT hk

end Cslib.DecisionTree
