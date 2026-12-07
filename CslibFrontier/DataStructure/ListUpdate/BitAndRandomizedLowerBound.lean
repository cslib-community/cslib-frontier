/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.ListUpdate.Basic
public import CslibFrontier.DataStructure.ListUpdate.MoveToFront
public import CslibFrontier.DataStructure.Online.Behavioral
public import CslibFrontier.DataStructure.Online.Randomized
public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.DataStructure.ListUpdate.LowerBound
import CslibFrontier.DataStructure.Online.KuhnAndYao
import CslibFrontier.Probability.PMF.Expect

/-!
# Randomized List Update (`BIT` `7/4` and Teia's `3/2` Lower Bound) and `Transpose`

Formalizes three classical results in online list update
([Borodin and El-Yaniv][BorodinElYaniv1998], Chapters 1 and 8;
[Sleator and Tarjan][SleatorTarjan1985]):

1. **Reingold–Westbrook–Sleator (1994) `BIT`:** `(7 / 4, 0)`-competitiveness for both the mixed
   (`bit`) and behavioural (`bitBehavioral`) presentations, strictly beating every deterministic
   strategy for `n ≥ 8` (`bit_beats_every_deterministic`).
2. **Teia (1993) oblivious randomized lower bound:** excludes `(c, b)`-competitiveness for every
   `c < (3 n + 5) / (2 (n + 3))` (`→ 3 / 2`) and every finite `b ≠ ⊤` across both mixed and
   behavioural strategies via the finite-horizon Kuhn–Yao compiler
   (`not_isCompetitive_rand_of_lt_teia`, `not_isCompetitive_behavioral_of_lt_teia`,
   `exists_card_not_isCompetitive_of_lt_three_halves`).
3. **Sleator–Tarjan (1985) `Transpose`:** fails `(c, b)`-competitiveness whenever `3 c < 2 n`
   (`transposeStrategy_not_isCompetitive_of_lt`).

## Main definitions

* `Cslib.DataStructure.ListUpdate.BitRWS.bitStep`, `bitDet`, `bit`, `bitBehavioral`,
  `bitPotential`: the `BIT` randomized list-update algorithm and its weighted-inversion potential.
* `Cslib.DataStructure.ListUpdate.teiaPhaseReqs`, `teiaPhaseEnd`, `teiaPhaseSchedule`,
  `teiaReqs`, `teiaSchedule`: Teia's multi-phase oblivious input distribution and offline schedule.
* `Cslib.DataStructure.ListUpdate.transpose`, `transposeStrategy`: Sleator–Tarjan `Transpose`.

## Main results

* `expectedCost_bitBehavioral_eq`, `bitPotential_triangle`, `stepCost_add_bitPotential_eq`,
  `four_mul_expectedCost_bit_add_three_mul_length_le`, `bit_isCompetitive`,
  `bitBehavioral_isCompetitive`, `bit_isCompetitiveFrom_anyInit`, `bit_beats_every_deterministic`.
* `validSchedule_teiaSchedule`, `two_mul_sum_teiaPhaseSchedule_cost`,
  `teiaPhase_amortized_lower_bound`, `not_isCompetitive_rand_of_lt_teia`,
  `not_isCompetitive_behavioral_of_lt_teia`, `exists_card_not_isCompetitive_of_lt_three_halves`.
* `transposeStrategy_not_isCompetitive_of_lt`.

## References

* [A. Borodin and R. El-Yaniv, *Online Computation and Competitive Analysis*][BorodinElYaniv1998]
* [D. D. Sleator and R. E. Tarjan, *Amortized Efficiency of List Update and Paging
  Rules*][SleatorTarjan1985]
* [A. C.-C. Yao, *Probabilistic computations: toward a unified measure of complexity*][Yao1977]
-/

public section

namespace Cslib.DataStructure.ListUpdate

open Finset Cslib.DataStructure.Online Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Shared Boolean-table sum helpers -/

section BoolTableHelpers

variable {α : Type} [Fintype α] [DecidableEq α]

private def toggleEquiv (r : α) : (α → Bool) ≃ (α → Bool) where
  toFun b := Function.update b r (!b r)
  invFun b := Function.update b r (!b r)
  left_inv b := by
    funext x
    by_cases hx : x = r
    · subst hx; simp only [Function.update_self, Bool.not_not]
    · simp only [Function.update_of_ne hx]
  right_inv b := by
    funext x
    by_cases hx : x = r
    · subst hx; simp only [Function.update_self, Bool.not_not]
    · simp only [Function.update_of_ne hx]

private theorem card_bool_fun : Fintype.card (α → Bool) = 2 ^ Fintype.card α := by
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_bool]

private theorem card_fin_bool_fun (K : ℕ) :
    Fintype.card (Fin K → α → Bool) = 2 ^ (K * Fintype.card α) := by
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_bool_fun,
    ← pow_mul, mul_comm]

private theorem detStrategy_runMem_append {P : Problem} (A : DetStrategy P) (m : A.Mem)
    (r₁ r₂ : List P.Req) : A.runMem m (r₁ ++ r₂) = A.runMem (A.runMem m r₁) r₂ := by
  induction r₁ generalizing m with
  | nil => rfl
  | cons a rs ih => exact ih (A.step m a)

private theorem detStrategy_costFrom_append {P : Problem} (A : DetStrategy P) (m : A.Mem)
    (r₁ r₂ : List P.Req) :
    A.costFrom m (r₁ ++ r₂) = A.costFrom m r₁ + A.costFrom (A.runMem m r₁) r₂ := by
  induction r₁ generalizing m with
  | nil => simp only [List.nil_append, DetStrategy.costFrom_nil, DetStrategy.runMem_nil, zero_add]
  | cons a rs ih =>
    simp only [List.cons_append, DetStrategy.costFrom_cons, DetStrategy.runMem_cons, ih, add_assoc]

private theorem isArrangement_project_of_validMem [Nonempty α] (A : DetStrategy (problem α))
    {m : A.Mem} (hm : A.ValidMem m) : IsArrangement (A.project m) :=
  (A.valid_step (Classical.arbitrary α) hm).2.1

private theorem two_mul_sum_single_bool (r : α) (f : Bool → ℕ) :
    2 * ∑ b : α → Bool, f (b r) = (f false + f true) * 2 ^ Fintype.card α := by
  have hswap : ∑ b : α → Bool, f (!b r) = ∑ b : α → Bool, f (b r) :=
    Fintype.sum_equiv (toggleEquiv r) _ _ fun b => by
      simp only [toggleEquiv, Equiv.coe_fn_mk, Function.update_self]
  have h2 : 2 * ∑ b : α → Bool, f (b r) = ∑ b : α → Bool, (f (b r) + f (!b r)) := by
    rw [two_mul, Finset.sum_add_distrib, hswap]
  have hconst : ∀ b : α → Bool, f (b r) + f (!b r) = f false + f true := fun b => by
    cases b r <;> simp only [Bool.not_false, Bool.not_true, add_comm]
  simp_rw [h2, hconst, Finset.sum_const, Finset.card_univ, card_bool_fun, smul_eq_mul, mul_comm]

private theorem four_mul_sum_pair_bool {x y : α} (hxy : x ≠ y) (f : Bool → Bool → ℕ) :
    4 * ∑ b : α → Bool, f (b x) (b y) =
      (f false false + f false true + f true false + f true true) * 2 ^ Fintype.card α := by
  have hx : ∑ b : α → Bool, f (!b x) (b y) = ∑ b : α → Bool, f (b x) (b y) :=
    Fintype.sum_equiv (toggleEquiv x) _ _ fun b => by
      simp only [toggleEquiv, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hxy.symm]
  have hy : ∑ b : α → Bool, f (b x) (!b y) = ∑ b : α → Bool, f (b x) (b y) :=
    Fintype.sum_equiv (toggleEquiv y) _ _ fun b => by
      simp only [toggleEquiv, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hxy]
  have hxy' : ∑ b : α → Bool, f (!b x) (!b y) = ∑ b : α → Bool, f (b x) (b y) :=
    Fintype.sum_equiv ((toggleEquiv x).trans (toggleEquiv y)) _ _ fun b => by
      simp only [Equiv.trans_apply, toggleEquiv, Equiv.coe_fn_mk, Function.update_self,
        Function.update_of_ne hxy, Function.update_of_ne hxy.symm]
  have h4 : 4 * ∑ b : α → Bool, f (b x) (b y) =
      ∑ b : α → Bool,
        (f (b x) (b y) + f (!b x) (b y) + f (b x) (!b y) + f (!b x) (!b y)) := by
    simp only [Finset.sum_add_distrib, hx, hy, hxy']
    ring
  have hconst : ∀ b : α → Bool,
      f (b x) (b y) + f (!b x) (b y) + f (b x) (!b y) + f (!b x) (!b y) =
        f false false + f false true + f true false + f true true := fun b => by
    cases b x <;> cases b y <;> simp only [Bool.not_false, Bool.not_true] <;> ring
  simp_rw [h4, hconst, Finset.sum_const, Finset.card_univ, card_bool_fun, smul_eq_mul, mul_comm]

private theorem four_mul_sum_update_pair {x y : α} (hxy : x ≠ y) (g : (α → Bool) → ℕ) :
    4 * ∑ u : α → Bool, g u =
      ∑ u : α → Bool,
        (g (Function.update (Function.update u x false) y false) +
         g (Function.update (Function.update u x false) y true) +
         g (Function.update (Function.update u x true) y false) +
         g (Function.update (Function.update u x true) y true)) := by
  have hx : ∑ u : α → Bool, g (toggleEquiv x u) = ∑ u : α → Bool, g u :=
    Fintype.sum_equiv (toggleEquiv x) _ _ fun _ => rfl
  have hy : ∑ u : α → Bool, g (toggleEquiv y u) = ∑ u : α → Bool, g u :=
    Fintype.sum_equiv (toggleEquiv y) _ _ fun _ => rfl
  have hxy' : ∑ u : α → Bool, g (toggleEquiv y (toggleEquiv x u)) = ∑ u : α → Bool, g u :=
    Fintype.sum_equiv ((toggleEquiv x).trans (toggleEquiv y)) _ _ fun _ => rfl
  have h4 : 4 * ∑ u : α → Bool, g u =
      ∑ u : α → Bool,
        (g u + g (toggleEquiv x u) + g (toggleEquiv y u) +
          g (toggleEquiv y (toggleEquiv x u))) := by
    simp only [Finset.sum_add_distrib, hx, hy, hxy']
    ring
  rw [h4]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hupd (bx by_ : Bool) :
      Function.update (Function.update u x bx) y by_ =
        if bx = u x then (if by_ = u y then u else toggleEquiv y u)
        else (if by_ = u y then toggleEquiv x u else toggleEquiv y (toggleEquiv x u)) := by
    funext z
    by_cases hzy : z = y
    · rw [hzy]
      cases hbx : bx <;> cases hby : by_ <;> cases hux : u x <;> cases huy : u y <;>
        simp only [toggleEquiv, Equiv.coe_fn_mk, Function.update_self,
          Function.update_of_ne hxy.symm, hux, huy, ↓reduceIte, Bool.false_eq_true,
          Bool.true_eq_false, Bool.not_false, Bool.not_true]
    · by_cases hzx : z = x
      · rw [hzx]
        cases hbx : bx <;> cases hby : by_ <;> cases hux : u x <;> cases huy : u y <;>
          simp only [toggleEquiv, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hxy,
            hux, huy, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false,
            Bool.not_true]
      · cases hbx : bx <;> cases hby : by_ <;> cases hux : u x <;> cases huy : u y <;>
          simp only [toggleEquiv, Equiv.coe_fn_mk, Function.update_of_ne hzy,
            Function.update_of_ne hzx, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  rw [hupd false false, hupd false true, hupd true false, hupd true true]
  cases hux : u x <;> cases huy : u y <;>
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;> ring

end BoolTableHelpers

/-! ### 1. Reingold–Westbrook–Sleator `BIT` `(7/4)`-competitive randomized list update -/

namespace BitRWS

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Single transition of `BIT`: flip `b r`; move `r` to front iff pre-flip `b r = true`. -/
@[expose] def bitStep (m : List α × (α → Bool)) (r : α) : List α × (α → Bool) :=
  (if m.2 r then moveToFront r m.1 else m.1, Function.update m.2 r (!m.2 r))

/-- Deterministic realization of `BIT` for a fixed initial bit table `b₀ : α → Bool`. -/
@[expose] def bitDet (b₀ : α → Bool) : DetStrategy (problem α) where
  Mem := List α × (α → Bool)
  ValidMem m := IsArrangement m.1
  project := Prod.fst
  init s₀ := (s₀, b₀)
  step := bitStep
  valid_init hs₀ := ⟨hs₀, rfl⟩
  valid_step {m} r hm := by
    have hnext : IsArrangement (bitStep m r).1 := by
      dsimp only [bitStep]
      split_ifs
      · exact isArrangement_moveToFront hm r
      · exact hm
    exact ⟨hnext, hm, hnext⟩

/-- Mixed-strategy `BIT` algorithm (Reingold, Westbrook, and Sleator, 1994). -/
@[expose] noncomputable def bit (α : Type) [Fintype α] [DecidableEq α] :
    RandStrategy (problem α) :=
  (PMF.uniformOfFintype (α → Bool)).map bitDet

/-- Behavioural presentation of `BIT`, sampling its bit table on the first request. -/
@[expose] noncomputable def bitBehavioral (α : Type) [Fintype α] [DecidableEq α] :
    BehavioralStrategy (problem α) where
  Mem := List α × Option (α → Bool)
  ValidMem m := IsArrangement m.1
  project := Prod.fst
  init s₀ := (s₀, none)
  step m r := match m.2 with
    | some b => PMF.pure (let m' := bitStep (m.1, b) r; (m'.1, some m'.2))
    | none => (PMF.uniformOfFintype (α → Bool)).map fun b₀ =>
        let m' := bitStep (m.1, b₀) r; (m'.1, some m'.2)
  valid_init hs₀ := ⟨hs₀, rfl⟩
  valid_step {m} r hm m' hm' := by
    have hstep (b : α → Bool) : IsArrangement (bitStep (m.1, b) r).1 := by
      dsimp only [bitStep]
      split_ifs
      · exact isArrangement_moveToFront hm r
      · exact hm
    rcases m with ⟨l, _ | b⟩
    · simp only [PMF.mem_support_map_iff] at hm'
      obtain ⟨b₀, -, rfl⟩ := hm'
      exact ⟨hstep b₀, hm, hstep b₀⟩
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hm'
      subst hm'
      exact ⟨hstep b, hm, hstep b⟩

private theorem bitDet_costFrom_nil (b₀ : α → Bool) (m : List α × (α → Bool)) :
    (bitDet b₀).costFrom m [] = 0 := rfl

private theorem bitDet_costFrom_cons (b₀ : α → Bool) (m : List α × (α → Bool)) (r : α)
    (rs : List α) :
    (bitDet b₀).costFrom m (r :: rs) =
      stepCost m.1 r (bitStep m r).1 + (bitDet b₀).costFrom (bitStep m r) rs := rfl

private theorem bitDet_runMem_nil (b₀ : α → Bool) (m : List α × (α → Bool)) :
    (bitDet b₀).runMem m [] = m := rfl

private theorem bitDet_runMem_cons (b₀ : α → Bool) (m : List α × (α → Bool)) (r : α)
    (rs : List α) :
    (bitDet b₀).runMem m (r :: rs) = (bitDet b₀).runMem (bitStep m r) rs := rfl

private theorem bitDet_costFrom_indep (b₁ b₂ : α → Bool) (m : List α × (α → Bool)) (xs : List α) :
    (bitDet b₁).costFrom m xs = (bitDet b₂).costFrom m xs := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => rw [bitDet_costFrom_cons, bitDet_costFrom_cons, ih]

private theorem bitDet_runMem_indep (b₁ b₂ : α → Bool) (m : List α × (α → Bool)) (xs : List α) :
    (bitDet b₁).runMem m xs = (bitDet b₂).runMem m xs := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => rw [bitDet_runMem_cons, bitDet_runMem_cons, ih]

private theorem expectedCostFrom_bitBehavioral_some (l : List α) (b : α → Bool) (reqs : List α) :
    (bitBehavioral α).expectedCostFrom (l, some b) reqs =
      ((bitDet b).costFrom (l, b) reqs : ℝ≥0∞) := by
  induction reqs generalizing l b with
  | nil => change (0 : ℝ≥0∞) = ((0 : ℕ) : ℝ≥0∞); exact Nat.cast_zero.symm
  | cons r rs ih =>
    change (∑' m', PMF.pure ((bitStep (l, b) r).1, some (bitStep (l, b) r).2) m' *
      ((stepCost l r m'.1 : ℝ≥0∞) + (bitBehavioral α).expectedCostFrom m' rs)) = _
    rw [Cslib.Probability.PMF.tsum_pure_mul, bitDet_costFrom_cons, Nat.cast_add,
      ih (bitStep (l, b) r).1 (bitStep (l, b) r).2, bitDet_costFrom_indep _ b]

/-- Both presentations of `BIT` incur identical expected cost on every sequence. -/
theorem expectedCost_bitBehavioral_eq {s₀ : List α} (hs₀ : IsArrangement s₀) (reqs : List α) :
    (bitBehavioral α).expectedCost s₀ reqs = RandStrategy.expectedCost (bit α) s₀ reqs := by
  rw [bit, RandStrategy.expectedCost_map]
  cases reqs with
  | nil =>
    change 0 = ∑' b₀, PMF.uniformOfFintype (α → Bool) b₀ * ((bitDet b₀).cost s₀ [] : ℝ≥0∞)
    have hz (b₀ : α → Bool) : (bitDet b₀).cost s₀ [] = 0 := by
      rw [(bitDet b₀).cost_eq_costFrom hs₀]; rfl
    simp_rw [hz, Nat.cast_zero, mul_zero, tsum_zero]
  | cons r rs =>
    change (∑' m', ((PMF.uniformOfFintype (α → Bool)).map fun b₀ =>
        ((bitStep (s₀, b₀) r).1, some (bitStep (s₀, b₀) r).2)) m' *
        ((stepCost s₀ r m'.1 : ℝ≥0∞) + (bitBehavioral α).expectedCostFrom m' rs)) = _
    rw [Cslib.Probability.PMF.tsum_map_mul]
    refine tsum_congr fun b₀ => ?_
    rw [expectedCostFrom_bitBehavioral_some, (bitDet b₀).cost_eq_costFrom hs₀]
    change PMF.uniformOfFintype (α → Bool) b₀ *
        ((stepCost s₀ r (bitStep (s₀, b₀) r).1 : ℝ≥0∞) +
          ((bitDet (bitStep (s₀, b₀) r).2).costFrom (bitStep (s₀, b₀) r) rs : ℝ≥0∞)) =
      PMF.uniformOfFintype (α → Bool) b₀ * (((bitDet b₀).costFrom (s₀, b₀) (r :: rs) : ℕ) : ℝ≥0∞)
    rw [bitDet_costFrom_cons, Nat.cast_add, bitDet_costFrom_indep _ b₀]

/-- Weighted inversion potential of `BIT` (weight `1` if `b p.2 = true`, else `2`). -/
@[expose] def bitPotential (l L : List α) (b : α → Bool) : ℕ :=
  ∑ p ∈ inversionSet l L, if b p.2 then 1 else 2

/-- Weighted triangle inequality for `bitPotential` across any intermediate arrangement `s`. -/
theorem bitPotential_triangle (l : List α) {s : List α} (hs : IsArrangement s)
    (s' : List α) (b : α → Bool) :
    bitPotential l s' b ≤ bitPotential l s b + bitPotential s s' b := by
  have hsub : inversionSet l s' ⊆ inversionSet l s ∪ inversionSet s s' := by
    rintro ⟨x, y⟩ h
    rw [Finset.mem_union, mem_inversionSet, mem_inversionSet]
    rw [mem_inversionSet] at h
    have hne : s.idxOf x ≠ s.idxOf y := fun he => (by grind : x ≠ y) (hs.idxOf_inj.1 he)
    omega
  have h1 := Finset.sum_le_sum_of_subset (f := fun p : α × α => if b p.2 then 1 else 2) hsub
  have h2 := Finset.sum_union_inter (s₁ := inversionSet l s) (s₂ := inversionSet s s')
    (f := fun p : α × α => if b p.2 then 1 else 2)
  dsimp only [bitPotential]
  omega

/-- **Pointwise deterministic `BIT` amortized step identity**. -/
theorem stepCost_add_bitPotential_eq {l L : List α} (hl : IsArrangement l) (hL : IsArrangement L)
    (b : α → Bool) (r : α) :
    stepCost l r (bitStep (l, b) r).1 +
        bitPotential (bitStep (l, b) r).1 L (bitStep (l, b) r).2 =
      bitPotential l L b + 1 +
        ∑ y ∈ univ.filter (fun y => L.idxOf y < L.idxOf r ∧ l.idxOf y < l.idxOf r),
          (1 + if b r then (if b y then 1 else 2) else 0) := by
  set A := univ.filter fun y => L.idxOf y < L.idxOf r ∧ l.idxOf y < l.idxOf r
  let B := univ.filter fun x => l.idxOf x < l.idxOf r ∧ L.idxOf r < L.idxOf x
  have hAB : A.card + B.card = l.idxOf r := by
    rw [← card_filter_idxOf_lt hl r, ← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h
      · intro hx
        have hne : L.idxOf x ≠ L.idxOf r := fun he => (by grind : x ≠ r) (hL.idxOf_inj.1 he)
        omega
    · exact Finset.disjoint_left.2 fun x hx₁ hx₂ => by
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂; omega
  have hB_eq : (inversionSet l L).filter (fun p => p.2 = r) =
      B.map (Function.Embedding.sectL α r) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, mem_inversionSet, Finset.mem_map, Function.Embedding.sectL_apply,
      Prod.mk.injEq, B, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨x, ⟨h1, h2⟩, rfl, rfl⟩
    · rintro ⟨x', ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨⟨h1, h2⟩, rfl⟩
  cases hbr : b r
  · -- Case `b r = false`: list stays `l`, bit `b r` flips from `false` (wt 2) to `true` (wt 1).
    have hstep : stepCost l r (bitStep (l, b) r).1 = l.idxOf r + 1 := by
      simp only [bitStep, hbr, Bool.false_eq_true, ↓reduceIte, stepCost, inversions_self, zero_add]
    have hpot : bitPotential (bitStep (l, b) r).1 L (bitStep (l, b) r).2 + B.card =
        bitPotential l L b := by
      have hsplit1 := (Finset.sum_filter_add_sum_filter_not (inversionSet l L)
        (fun p : α × α => p.2 = r) (fun p => if Function.update b r true p.2 then 1 else 2)).symm
      have hsplit2 := (Finset.sum_filter_add_sum_filter_not (inversionSet l L)
        (fun p : α × α => p.2 = r) (fun p => if b p.2 then 1 else 2)).symm
      have hsame : ∑ p ∈ (inversionSet l L).filter (fun p => ¬ p.2 = r),
          (if Function.update b r true p.2 then 1 else 2) =
        ∑ p ∈ (inversionSet l L).filter (fun p => ¬ p.2 = r), (if b p.2 then 1 else 2) :=
        Finset.sum_congr rfl fun p hp => by
          rw [Function.update_of_ne (Finset.mem_filter.mp hp).2]
      have h1 : ∑ p ∈ (inversionSet l L).filter (fun p => p.2 = r),
          (if Function.update b r true p.2 then 1 else 2) = B.card := by
        rw [hB_eq, Finset.sum_map]
        simp only [Function.Embedding.sectL_apply, Function.update_self, ↓reduceIte,
          Finset.sum_const, smul_eq_mul, mul_one]
      have h2 : ∑ p ∈ (inversionSet l L).filter (fun p => p.2 = r), (if b p.2 then 1 else 2) =
          2 * B.card := by
        rw [hB_eq, Finset.sum_map]
        simp only [Function.Embedding.sectL_apply, hbr, Bool.false_eq_true, ↓reduceIte,
          Finset.sum_const, smul_eq_mul, mul_comm]
      have hpot1 : bitPotential (bitStep (l, b) r).1 L (bitStep (l, b) r).2 =
          ∑ p ∈ inversionSet l L, if Function.update b r true p.2 then 1 else 2 := by
        simp only [bitPotential, bitStep, hbr, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      rw [hpot1, bitPotential, hsplit1, hsplit2, hsame, h1, h2]
      omega
    rw [hstep]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    omega
  · -- Case `b r = true`: `r` moves to front, bit `b r` flips from `true` (wt 1) to `false` (wt 2).
    have hstep : stepCost l r (bitStep (l, b) r).1 = l.idxOf r + 1 := by
      simp only [bitStep, hbr, ↓reduceIte, stepCost_moveToFront hl r]
    let b' := Function.update b r false
    have hpart_new : inversionSet (moveToFront r l) L =
        A.map (Function.Embedding.sectR r α) ∪
          (inversionSet l L).filter (fun p => p.2 ≠ r) := by
      ext ⟨x, y⟩
      simp only [mem_inversionSet, Finset.mem_union, Finset.mem_map,
        Function.Embedding.sectR_apply, Prod.mk.injEq, Finset.mem_filter, A, Finset.mem_univ,
        true_and]
      by_cases hyr : y = r
      · subst hyr
        simp only [idxOf_moveToFront_self, Nat.not_lt_zero, false_and, ne_eq, not_true_eq_false,
          and_false, or_false, false_iff, not_exists]
        intro y' hy'
        have hlt : L.idxOf y' < L.idxOf y := hy'.1.1
        have heq : y' = y := hy'.2.2
        exact lt_irrefl _ (heq ▸ hlt)
      · by_cases hxr : x = r
        · subst hxr
          have hpos : 0 < (moveToFront x l).idxOf y := by
            rw [idxOf_moveToFront_of_ne hyr]; exact Nat.succ_pos _
          simp only [idxOf_moveToFront_self, hpos, true_and, ne_eq, hyr, not_false_eq_true,
            and_true]
          constructor
          · intro hLyr
            have hne : l.idxOf y ≠ l.idxOf x := fun he => hyr (hl.idxOf_inj.1 he)
            rcases lt_or_gt_of_ne hne with h1 | h1
            · exact Or.inl ⟨y, ⟨hLyr, h1⟩, rfl⟩
            · exact Or.inr ⟨h1, hLyr⟩
          · rintro (⟨y', ⟨h1, _⟩, rfl⟩ | ⟨_, h1⟩) <;> exact h1
        · simp only [idxOf_moveToFront_lt_iff hxr hyr, ne_eq, hyr, not_false_eq_true, and_true]
          constructor
          · intro h; exact Or.inr h
          · rintro (⟨_, _, h, _⟩ | h)
            · exact absurd h.symm hxr
            · exact h
    have hdisj : Disjoint (A.map (Function.Embedding.sectR r α))
        ((inversionSet l L).filter (fun p => p.2 ≠ r)) := by
      refine Finset.disjoint_left.2 fun ⟨x, y⟩ h1 h2 => ?_
      simp only [Finset.mem_map, Function.Embedding.sectR_apply, Prod.mk.injEq, A,
        Finset.mem_filter, Finset.mem_univ, true_and] at h1
      obtain ⟨y', ⟨_, hly⟩, rfl, rfl⟩ := h1
      simp only [Finset.mem_filter, mem_inversionSet] at h2
      omega
    have hpot_new : bitPotential (bitStep (l, b) r).1 L (bitStep (l, b) r).2 =
        (∑ y ∈ A, if b y then 1 else 2) +
          ∑ p ∈ (inversionSet l L).filter (fun p => p.2 ≠ r), if b p.2 then 1 else 2 := by
      have heq : bitPotential (bitStep (l, b) r).1 L (bitStep (l, b) r).2 =
          ∑ p ∈ inversionSet (moveToFront r l) L, if b' p.2 then 1 else 2 := by
        simp only [bitPotential, bitStep, hbr, ↓reduceIte, Bool.not_true, b']
      rw [heq, hpart_new, Finset.sum_union hdisj, Finset.sum_map]
      congr 1
      · refine Finset.sum_congr rfl fun y hy => ?_
        have hyr : y ≠ r := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          intro h; subst h; exact lt_irrefl _ hy.1
        simp only [Function.Embedding.sectR_apply, b', Function.update_of_ne hyr]
      · refine Finset.sum_congr rfl fun p hp => ?_
        simp only [b', Function.update_of_ne (Finset.mem_filter.mp hp).2]
    have hpot_old : bitPotential l L b = B.card +
        ∑ p ∈ (inversionSet l L).filter (fun p => p.2 ≠ r), if b p.2 then 1 else 2 := by
      rw [bitPotential, ← Finset.sum_filter_add_sum_filter_not (inversionSet l L)
        (fun p : α × α => p.2 = r), hB_eq, Finset.sum_map]
      congr 1
      simp only [Function.Embedding.sectL_apply, hbr, ↓reduceIte, Finset.sum_const, smul_eq_mul,
        mul_one]
    rw [hstep, hpot_new, hpot_old]
    simp only [↓reduceIte, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    omega

private theorem four_mul_sum_bitPotential (l s : List α) :
    4 * ∑ b : α → Bool, bitPotential l s b = 6 * inversions l s * 2 ^ Fintype.card α := by
  simp only [bitPotential]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ p ∈ inversionSet l s,
      4 * ∑ b : α → Bool, (if b p.2 then 1 else 2) = 6 * 2 ^ Fintype.card α := fun p _ => by
    have h := two_mul_sum_single_bool p.2 (fun c => if c then 1 else 2)
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, inversions]
  ring

private theorem four_mul_sum_bit_step_le {m : (α → Bool) → List α}
    (hm : ∀ b, IsArrangement (m b)) {s' : List α} (hs' : IsArrangement s') (r : α) :
    4 * ∑ b : α → Bool, (stepCost (m b) r (bitStep (m b, b) r).1 +
        bitPotential (bitStep (m b, b) r).1 s' (bitStep (m b, b) r).2) +
      3 * 2 ^ Fintype.card α ≤
    4 * ∑ b : α → Bool, bitPotential (m b) s' b + 7 * (s'.idxOf r + 1) * 2 ^ Fintype.card α := by
  let S_r := univ.filter fun y => s'.idxOf y < s'.idxOf r
  have hpw : ∀ b : α → Bool,
      stepCost (m b) r (bitStep (m b, b) r).1 +
          bitPotential (bitStep (m b, b) r).1 s' (bitStep (m b, b) r).2 ≤
        bitPotential (m b) s' b + 1 +
          ∑ y ∈ S_r, (1 + if b r then (if b y then 1 else 2) else 0) := fun b => by
    rw [stepCost_add_bitPotential_eq (hm b) hs' b r]
    refine Nat.add_le_add_left (Finset.sum_le_sum_of_subset fun y hy => ?_) _
    simp only [S_r, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.1
  have hsum := Finset.sum_le_sum fun b (_ : b ∈ univ) => hpw b
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, card_bool_fun, smul_eq_mul, mul_one] at hsum
  have hpair : 4 * ∑ b : α → Bool, ∑ y ∈ S_r, (1 + if b r then (if b y then 1 else 2) else 0) =
      7 * s'.idxOf r * 2 ^ Fintype.card α := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hy : ∀ y ∈ S_r,
        4 * ∑ b : α → Bool, (1 + if b r then (if b y then 1 else 2) else 0) =
          7 * 2 ^ Fintype.card α := fun y hy => by
      have hry : r ≠ y := by
        simp only [S_r, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        intro h; subst h; exact lt_irrefl _ hy
      have h := four_mul_sum_pair_bool hry
        (fun br by_ => 1 + if br then (if by_ then 1 else 2) else 0)
      simpa only [Bool.false_eq_true, ↓reduceIte] using h
    rw [Finset.sum_congr rfl hy, Finset.sum_const, smul_eq_mul, card_filter_idxOf_lt hs' r]
    ring
  have h4 := Nat.mul_le_mul_left 4 hsum
  rw [mul_add, mul_add, hpair] at h4
  have h7 : 7 * (s'.idxOf r + 1) * 2 ^ Fintype.card α =
      7 * s'.idxOf r * 2 ^ Fintype.card α + 7 * 2 ^ Fintype.card α := by ring
  rw [Finset.sum_add_distrib, mul_add]
  omega

private theorem four_mul_sum_bit_le {m : (α → Bool) → List α} (hm : ∀ b, IsArrangement (m b))
    {s₀ : List α} (hs₀ : IsArrangement s₀) {reqs : List α} {states : List (List α)}
    (hv : (problem α).ValidSchedule s₀ reqs states) :
    4 * ∑ b : α → Bool, ((bitDet b).costFrom (m b, b) reqs +
        bitPotential ((bitDet b).runMem (m b, b) reqs).1 ((problem α).finalState s₀ states)
          ((bitDet b).runMem (m b, b) reqs).2) +
      3 * reqs.length * 2 ^ Fintype.card α ≤
    (7 * accessCost reqs states + 6 * exchangeCost s₀ reqs states) * 2 ^ Fintype.card α +
      4 * ∑ b : α → Bool, bitPotential (m b) s₀ b := by
  induction hv using Problem.ValidSchedule.induction (P := problem α) generalizing m with
  | nil s₀ =>
    change 4 * ∑ b : α → Bool, (0 + bitPotential (m b) s₀ b) + 3 * 0 * 2 ^ Fintype.card α ≤
      (7 * 0 + 6 * 0) * 2 ^ Fintype.card α + 4 * ∑ b : α → Bool, bitPotential (m b) s₀ b
    simp only [zero_add, Nat.mul_zero, Nat.zero_mul, add_zero, le_refl]
  | cons s₀ r rs s' ss hvalid _ ih =>
    let m' : (α → Bool) → List α := fun b' =>
      (bitStep (m (toggleEquiv r b'), toggleEquiv r b') r).1
    have hm' : ∀ b', IsArrangement (m' b') := fun b' => by
      dsimp only [m', bitStep]
      split_ifs
      · exact isArrangement_moveToFront (hm _) r
      · exact hm _
    have hih := ih hm' hvalid.2
    have hreidx :
        ∑ b : α → Bool, ((bitDet b).costFrom (bitStep (m b, b) r) rs +
            bitPotential ((bitDet b).runMem (bitStep (m b, b) r) rs).1
              ((problem α).finalState s' ss)
              ((bitDet b).runMem (bitStep (m b, b) r) rs).2) =
          ∑ b' : α → Bool, ((bitDet b').costFrom (m' b', b') rs +
            bitPotential ((bitDet b').runMem (m' b', b') rs).1
              ((problem α).finalState s' ss)
              ((bitDet b').runMem (m' b', b') rs).2) := by
      refine Fintype.sum_equiv (toggleEquiv r) _ _ fun b => ?_
      have hinv : toggleEquiv r (toggleEquiv r b) = b := (toggleEquiv r).left_inv b
      have heq_m : (m' (toggleEquiv r b), toggleEquiv r b) = bitStep (m b, b) r :=
        Prod.ext (by simp only [m', hinv]) rfl
      rw [heq_m, bitDet_costFrom_indep b (toggleEquiv r b),
        bitDet_runMem_indep b (toggleEquiv r b)]
    have hpot_reidx :
        ∑ b : α → Bool, bitPotential (bitStep (m b, b) r).1 s' (bitStep (m b, b) r).2 =
          ∑ b' : α → Bool, bitPotential (m' b') s' b' := by
      refine Fintype.sum_equiv (toggleEquiv r) _ _ fun b => ?_
      have hinv : toggleEquiv r (toggleEquiv r b) = b := (toggleEquiv r).left_inv b
      have heq1 : m' (toggleEquiv r b) = (bitStep (m b, b) r).1 := by simp only [m', hinv]
      rw [heq1]; rfl
    have hstep := four_mul_sum_bit_step_le hm hvalid.2 r
    have htri : ∑ b : α → Bool, bitPotential (m b) s' b ≤
        ∑ b : α → Bool, bitPotential (m b) s₀ b + ∑ b : α → Bool, bitPotential s₀ s' b := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun b _ => bitPotential_triangle (m b) hs₀ s' b
    have hexch := four_mul_sum_bitPotential s₀ s'
    have hcost_split :
        ∑ b : α → Bool, ((bitDet b).costFrom (m b, b) (r :: rs) +
            bitPotential ((bitDet b).runMem (m b, b) (r :: rs)).1
              ((problem α).finalState s₀ (s' :: ss))
              ((bitDet b).runMem (m b, b) (r :: rs)).2) =
          (∑ b : α → Bool, stepCost (m b) r (bitStep (m b, b) r).1) +
            ∑ b : α → Bool, ((bitDet b).costFrom (bitStep (m b, b) r) rs +
              bitPotential ((bitDet b).runMem (bitStep (m b, b) r) rs).1
                ((problem α).finalState s' ss)
                ((bitDet b).runMem (bitStep (m b, b) r) rs).2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [bitDet_costFrom_cons, bitDet_runMem_cons, Problem.finalState_cons, add_assoc]
    rw [hcost_split, hreidx]
    simp only [Finset.sum_add_distrib] at hstep
    rw [hpot_reidx] at hstep
    simp only [List.length_cons, accessCost, exchangeCost]
    have hl1 : 3 * (rs.length + 1) * 2 ^ Fintype.card α =
        3 * rs.length * 2 ^ Fintype.card α + 3 * 2 ^ Fintype.card α := by ring
    have hl2 : (7 * (s'.idxOf r + 1 + accessCost rs ss) +
          6 * (inversions s₀ s' + exchangeCost s' rs ss)) * 2 ^ Fintype.card α =
        (7 * accessCost rs ss + 6 * exchangeCost s' rs ss) * 2 ^ Fintype.card α +
          7 * (s'.idxOf r + 1) * 2 ^ Fintype.card α +
          6 * inversions s₀ s' * 2 ^ Fintype.card α := by
      ring
    rw [hl1, hl2]
    omega

/-- **Refined `BIT` expected cost bound** (Reingold, Westbrook, and Sleator, 1994, Thm. 2.1). -/
theorem four_mul_expectedCost_bit_add_three_mul_length_le {m₀ s₀ : List α}
    (hm₀ : IsArrangement m₀) (hs₀ : IsArrangement s₀) {reqs : List α} {states : List (List α)}
    (hv : (problem α).ValidSchedule s₀ reqs states) :
    4 * RandStrategy.expectedCost (bit α) m₀ reqs + 3 * (reqs.length : ℝ≥0∞) ≤
      7 * (accessCost reqs states : ℝ≥0∞) + 6 * (exchangeCost s₀ reqs states : ℝ≥0∞) +
        6 * (inversions m₀ s₀ : ℝ≥0∞) := by
  have hnat := four_mul_sum_bit_le (m := fun _ => m₀) (fun _ => hm₀) hs₀ hv
  rw [four_mul_sum_bitPotential] at hnat
  have hdrop :
      4 * ∑ b : α → Bool, (bitDet b).costFrom (m₀, b) reqs +
          3 * reqs.length * 2 ^ Fintype.card α ≤
        (7 * accessCost reqs states + 6 * exchangeCost s₀ reqs states + 6 * inversions m₀ s₀) *
          2 ^ Fintype.card α := by
    have hle : ∑ b : α → Bool, (bitDet b).costFrom (m₀, b) reqs ≤
        ∑ b : α → Bool, ((bitDet b).costFrom (m₀, b) reqs +
          bitPotential ((bitDet b).runMem (m₀, b) reqs).1 ((problem α).finalState s₀ states)
            ((bitDet b).runMem (m₀, b) reqs).2) :=
      Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _
    linarith
  have h2pow : ((2 ^ Fintype.card α : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  have h2top : ((2 ^ Fintype.card α : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hexp : RandStrategy.expectedCost (bit α) m₀ reqs =
      ((2 ^ Fintype.card α : ℕ) : ℝ≥0∞)⁻¹ *
        ((∑ b : α → Bool, (bitDet b).costFrom (m₀, b) reqs : ℕ) : ℝ≥0∞) := by
    rw [bit, RandStrategy.expectedCost_map, tsum_fintype]
    have hc (b : α → Bool) : (bitDet b).cost m₀ reqs = (bitDet b).costFrom (m₀, b) reqs :=
      (bitDet b).cost_eq_costFrom hm₀ reqs
    simp_rw [PMF.uniformOfFintype_apply, card_bool_fun, hc]
    rw [← Finset.mul_sum, Nat.cast_sum]
  rw [hexp]
  have hcast : ((4 * ∑ b : α → Bool, (bitDet b).costFrom (m₀, b) reqs +
      3 * reqs.length * 2 ^ Fintype.card α : ℕ) : ℝ≥0∞) ≤
    (((7 * accessCost reqs states + 6 * exchangeCost s₀ reqs states + 6 * inversions m₀ s₀) *
      2 ^ Fintype.card α : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hdrop
  have hmul := mul_le_mul_of_nonneg_left (a := ((2 ^ Fintype.card α : ℕ) : ℝ≥0∞)⁻¹) hcast zero_le
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add] at hmul
  have hc1 (x : ℝ≥0∞) :
      ((2 ^ Fintype.card α : ℕ) : ℝ≥0∞)⁻¹ * (x * (2 ^ Fintype.card α : ℕ)) = x := by
    rw [mul_comm x, ← mul_assoc, ENNReal.inv_mul_cancel h2pow h2top, one_mul]
  rw [hc1, hc1] at hmul
  calc 4 * (((2 ^ Fintype.card α : ℕ) : ℝ≥0∞)⁻¹ *
          ((∑ b : α → Bool, (bitDet b).costFrom (m₀, b) reqs : ℕ) : ℝ≥0∞)) +
        3 * (reqs.length : ℝ≥0∞)
      = ((2 ^ Fintype.card α : ℕ) : ℝ≥0∞)⁻¹ *
          (4 * ((∑ b : α → Bool, (bitDet b).costFrom (m₀, b) reqs : ℕ) : ℝ≥0∞)) +
        3 * (reqs.length : ℝ≥0∞) := by ring
    _ ≤ 7 * (accessCost reqs states : ℝ≥0∞) + 6 * (exchangeCost s₀ reqs states : ℝ≥0∞) +
        6 * (inversions m₀ s₀ : ℝ≥0∞) := by
          simpa only [add_mul, mul_add] using hmul

/-- **`BIT` is `(7 / 4, 0)`-competitive** from a common initial arrangement. -/
theorem bit_isCompetitive (α : Type) [Fintype α] [DecidableEq α] :
    RandStrategy.IsCompetitive (bit α) (7 / 4) 0 := by
  intro s₀ hs₀ reqs states hv
  have h := four_mul_expectedCost_bit_add_three_mul_length_le hs₀ hs₀ hv
  rw [inversions_self, Nat.cast_zero, mul_zero, add_zero] at h
  have h4le : 4 * RandStrategy.expectedCost (bit α) s₀ reqs ≤
      7 * ((problem α).scheduleCost s₀ reqs states : ℝ≥0∞) := by
    rw [scheduleCost_eq_accessCost_add_exchangeCost, Nat.cast_add, mul_add]
    have h67 : (6 : ℝ≥0∞) * (exchangeCost s₀ reqs states : ℝ≥0∞) ≤
        7 * (exchangeCost s₀ reqs states : ℝ≥0∞) := by gcongr; norm_num
    exact le_trans (le_self_add.trans h) (add_le_add_right h67 _)
  have hdiv : (7 / 4 : ℝ≥0∞) * ((problem α).scheduleCost s₀ reqs states : ℝ≥0∞) =
      (7 * ((problem α).scheduleCost s₀ reqs states : ℝ≥0∞)) / 4 := by
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
  rw [add_zero, hdiv, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num))
    (Or.inl ENNReal.ofNat_ne_top), mul_comm]
  exact h4le

/-- Behavioural `BIT` is `(7 / 4, 0)`-competitive from a common initial arrangement. -/
theorem bitBehavioral_isCompetitive (α : Type) [Fintype α] [DecidableEq α] :
    (bitBehavioral α).IsCompetitive (7 / 4) 0 := by
  intro s₀ hs₀ reqs states hv
  rw [expectedCost_bitBehavioral_eq hs₀]
  exact bit_isCompetitive α s₀ hs₀ reqs states hv

/-- `BIT` is `(7 / 4, 3 n (n - 1) / 4)`-competitive across arbitrary initial arrangements. -/
theorem bit_isCompetitiveFrom_anyInit {m₀ s₀ : List α} (hm₀ : IsArrangement m₀)
    (hs₀ : IsArrangement s₀) {reqs : List α} {states : List (List α)}
    (hv : (problem α).ValidSchedule s₀ reqs states) :
    RandStrategy.expectedCost (bit α) m₀ reqs ≤
      (7 / 4 : ℝ≥0∞) * (problem α).scheduleCost s₀ reqs states +
        (3 : ℝ≥0∞) * ((Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ≥0∞) / 4 := by
  have h := four_mul_expectedCost_bit_add_three_mul_length_le hm₀ hs₀ hv
  have hinv : 6 * (inversions m₀ s₀ : ℝ≥0∞) ≤
      3 * ((Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ≥0∞) := by
    have h2 := two_mul_inversions_le m₀ s₀
    have h6 : 6 * inversions m₀ s₀ ≤ 3 * (Fintype.card α * (Fintype.card α - 1)) := by omega
    exact_mod_cast h6
  have h4le : 4 * RandStrategy.expectedCost (bit α) m₀ reqs ≤
      7 * ((problem α).scheduleCost s₀ reqs states : ℝ≥0∞) +
        3 * ((Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ≥0∞) := by
    rw [scheduleCost_eq_accessCost_add_exchangeCost, Nat.cast_add, mul_add]
    have h67 : (6 : ℝ≥0∞) * (exchangeCost s₀ reqs states : ℝ≥0∞) ≤
        7 * (exchangeCost s₀ reqs states : ℝ≥0∞) := by gcongr; norm_num
    exact le_trans (le_self_add.trans h) (add_le_add (add_le_add_right h67 _) hinv)
  have hrhs :
      (7 / 4 : ℝ≥0∞) * (problem α).scheduleCost s₀ reqs states +
          (3 : ℝ≥0∞) * ((Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ≥0∞) / 4 =
        (7 * ((problem α).scheduleCost s₀ reqs states : ℝ≥0∞) +
          3 * ((Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ≥0∞)) / 4 := by
    rw [ENNReal.add_div, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    ring
  rw [hrhs, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top),
    mul_comm]
  exact h4le

/-- **Randomized vs deterministic separation** for `8 ≤ Fintype.card α`. -/
theorem bit_beats_every_deterministic (hα : 8 ≤ Fintype.card α) :
    RandStrategy.IsCompetitive (bit α) (7 / 4) 0 ∧
      ∀ (A : DetStrategy (problem α)) (b : ℕ),
        ¬ RandStrategy.IsCompetitive (PMF.pure A) (7 / 4) b := by
  refine ⟨bit_isCompetitive α, fun A b hcomp => ?_⟩
  obtain ⟨reqs, states, hv, hlt⟩ := exists_ratio_violation_of_lt A isArrangement_univ_toList
    (p := 7) (q := 4) (by omega) (4 * b)
  have hle := hcomp _ isArrangement_univ_toList reqs states hv
  rw [RandStrategy.expectedCost_pure] at hle
  have h4le : 4 * (A.cost (Finset.univ : Finset α).toList reqs : ℝ≥0∞) ≤
      7 * ((problem α).scheduleCost (Finset.univ : Finset α).toList reqs states : ℝ≥0∞) +
        4 * (b : ℝ≥0∞) := by
    have hmul := mul_le_mul_of_nonneg_left (a := (4 : ℝ≥0∞)) hle zero_le
    rw [mul_add, ← mul_assoc, ENNReal.mul_div_cancel (by norm_num) ENNReal.ofNat_ne_top] at hmul
    exact hmul
  have h4nat : 4 * A.cost (Finset.univ : Finset α).toList reqs ≤
      7 * (problem α).scheduleCost (Finset.univ : Finset α).toList reqs states + 4 * b := by
    exact_mod_cast h4le
  omega

end BitRWS

/-! ### 2. Teia's `(3n + 5) / (2(n + 3)) → 3/2` oblivious randomized lower bound -/

section Teia

variable {α : Type} [Fintype α] [DecidableEq α]

/-- One Teia phase from reference list `L` under coin table `u : α → Bool`. -/
@[expose] def teiaPhaseReqs (L : List α) (u : α → Bool) : List α :=
  L.flatMap fun a => if u a then [a, a, a] else [a]

/-- Reference offline list at the end of a Teia phase. -/
@[expose] def teiaPhaseEnd (L : List α) (u : α → Bool) : List α :=
  L.foldl (fun cur a => if u a then moveToFront a cur else cur) L

/-- Valid offline state trajectory serving `teiaPhaseReqs L u` from `L`. -/
@[expose] def teiaPhaseSchedule (L : List α) (u : α → Bool) : List (List α) :=
  (L.foldl
    (fun (acc : List α × List (List α)) a =>
      if u a then
        let cur' := moveToFront a acc.1
        (cur', acc.2 ++ [cur', cur', cur'])
      else (acc.1, acc.2 ++ [acc.1]))
    (L, [])).2

/-- Multi-phase Teia request sequence over `N` independent coin tables. -/
@[expose] def teiaReqs (s₀ : List α) : {N : ℕ} → (Fin N → α → Bool) → List α
  | 0, _ => []
  | _ + 1, us =>
      teiaPhaseReqs s₀ (us 0) ++ teiaReqs (teiaPhaseEnd s₀ (us 0)) (Fin.tail us)

/-- Multi-phase Teia offline schedule serving `teiaReqs s₀ us` from `s₀`. -/
@[expose] def teiaSchedule (s₀ : List α) : {N : ℕ} → (Fin N → α → Bool) → List (List α)
  | 0, _ => []
  | _ + 1, us =>
      teiaPhaseSchedule s₀ (us 0) ++ teiaSchedule (teiaPhaseEnd s₀ (us 0)) (Fin.tail us)

private def teiaFold (u : α → Bool) (cur : List α) (xs : List α) : List α × List (List α) :=
  xs.foldl
    (fun (acc : List α × List (List α)) a =>
      if u a then
        let cur' := moveToFront a acc.1
        (cur', acc.2 ++ [cur', cur', cur'])
      else (acc.1, acc.2 ++ [acc.1]))
    (cur, [])

omit [Fintype α] in
private theorem teiaFold_fst (u : α → Bool) (cur xs : List α) :
    (teiaFold u cur xs).1 = xs.foldl (fun c a => if u a then moveToFront a c else c) cur := by
  have hgen : ∀ (acc : List α × List (List α)) (ys : List α),
      (ys.foldl (fun (acc : List α × List (List α)) a =>
        if u a then let cur' := moveToFront a acc.1; (cur', acc.2 ++ [cur', cur', cur'])
        else (acc.1, acc.2 ++ [acc.1])) acc).1 =
      ys.foldl (fun c a => if u a then moveToFront a c else c) acc.1 := by
    intro acc ys
    induction ys generalizing acc with
    | nil => rfl
    | cons a ys ih =>
      simp only [List.foldl_cons]
      cases u a <;> exact ih _
  exact hgen (cur, []) xs

omit [Fintype α] in
private theorem teiaFold_snd_cons (u : α → Bool) (cur : List α) (a : α) (xs : List α) :
    (teiaFold u cur (a :: xs)).2 =
      (if u a then [moveToFront a cur, moveToFront a cur, moveToFront a cur] else [cur]) ++
        (teiaFold u (if u a then moveToFront a cur else cur) xs).2 := by
  have hgen : ∀ (c : List α) (pref : List (List α)) (ys : List α),
      (ys.foldl (fun (acc : List α × List (List α)) x =>
        if u x then let cur' := moveToFront x acc.1; (cur', acc.2 ++ [cur', cur', cur'])
        else (acc.1, acc.2 ++ [acc.1])) (c, pref)).2 =
      pref ++ (teiaFold u c ys).2 := by
    intro c pref ys
    induction ys generalizing c pref with
    | nil => simp only [List.foldl_nil, teiaFold, List.append_nil]
    | cons x ys ih =>
      simp only [teiaFold, List.foldl_cons]
      cases hux : u x
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
        rw [ih c (pref ++ [c]), ih c [c], List.append_assoc]
      · simp only [↓reduceIte, List.nil_append]
        rw [ih (moveToFront x c) (pref ++ [moveToFront x c, moveToFront x c, moveToFront x c]),
          ih (moveToFront x c) [moveToFront x c, moveToFront x c, moveToFront x c],
          List.append_assoc]
  simp only [teiaFold, List.foldl_cons]
  cases hua : u a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
  · exact hgen cur [cur] xs
  · exact hgen (moveToFront a cur) [moveToFront a cur, moveToFront a cur, moveToFront a cur] xs

omit [Fintype α] in
private theorem isArrangement_teiaPhaseEnd_aux (u : α → Bool) {cur : List α}
    (hcur : IsArrangement cur) (xs : List α) :
    IsArrangement (xs.foldl (fun c a => if u a then moveToFront a c else c) cur) := by
  induction xs generalizing cur with
  | nil => exact hcur
  | cons a xs ih =>
    simp only [List.foldl_cons]
    split_ifs
    · exact ih (isArrangement_moveToFront hcur a)
    · exact ih hcur

private theorem validSchedule_teiaFold (u : α → Bool) {cur : List α} (hcur : IsArrangement cur)
    (xs : List α) :
    (problem α).ValidSchedule cur (teiaPhaseReqs xs u) (teiaFold u cur xs).2 ∧
      (problem α).finalState cur (teiaFold u cur xs).2 = (teiaFold u cur xs).1 := by
  induction xs generalizing cur with
  | nil => exact ⟨trivial, rfl⟩
  | cons a xs ih =>
    rw [teiaFold_snd_cons, teiaFold_fst, List.foldl_cons]
    simp only [teiaPhaseReqs, List.flatMap_cons]
    cases hua : u a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append]
      obtain ⟨hv, hfin⟩ := ih hcur
      refine ⟨⟨⟨hcur, hcur⟩, hv⟩, ?_⟩
      change (problem α).finalState cur (teiaFold u cur xs).2 = _
      rwa [teiaFold_fst] at hfin
    · simp only [↓reduceIte, List.cons_append, List.nil_append]
      have hm := isArrangement_moveToFront hcur a
      obtain ⟨hv, hfin⟩ := ih hm
      refine ⟨⟨⟨hcur, hm⟩, ⟨hm, hm⟩, ⟨hm, hm⟩, hv⟩, ?_⟩
      change (problem α).finalState (moveToFront a cur) (teiaFold u (moveToFront a cur) xs).2 = _
      rwa [teiaFold_fst] at hfin

theorem validSchedule_teiaSchedule {s₀ : List α} (hs₀ : IsArrangement s₀) {N : ℕ}
    (us : Fin N → α → Bool) :
    (problem α).ValidSchedule s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us) := by
  induction N generalizing s₀ with
  | zero => trivial
  | succ N ih =>
    obtain ⟨hv1, hfin1⟩ := validSchedule_teiaFold (us 0) hs₀ s₀
    have hend : (teiaFold (us 0) s₀ s₀).1 = teiaPhaseEnd s₀ (us 0) := teiaFold_fst (us 0) s₀ s₀
    have hv2 := ih (isArrangement_teiaPhaseEnd_aux (us 0) hs₀ s₀) (Fin.tail us)
    have hfin1' : (problem α).finalState s₀ (teiaPhaseSchedule s₀ (us 0)) =
        teiaPhaseEnd s₀ (us 0) := hfin1.trans hend
    exact (problem α).validSchedule_append hv1 (by rwa [hfin1'])

omit [Fintype α] in
private theorem pairwise_idxOf_lt {l : List α} (hl : l.Nodup) :
    l.Pairwise (fun a b => l.idxOf a < l.idxOf b) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    obtain ⟨hat, ht⟩ := List.nodup_cons.mp hl
    refine List.Pairwise.cons (fun b hb => ?_) ?_
    · have hba : b ≠ a := fun h => hat (h ▸ hb)
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hba.symm]
      exact Nat.succ_pos _
    · exact (ih ht).imp_of_mem fun {x y} hx hy hlt => by
        have hxa : x ≠ a := fun h => hat (h ▸ hx)
        have hya : y ≠ a := fun h => hat (h ▸ hy)
        rw [List.idxOf_cons_ne _ hxa.symm, List.idxOf_cons_ne _ hya.symm]
        exact Nat.succ_lt_succ hlt

private theorem scheduleCost_teiaFold_eq {L cur : List α} (hL : IsArrangement L)
    (hcur : IsArrangement cur) (u : α → Bool) (xs : List α)
    (hpre : ∀ a ∈ xs, ∀ y, cur.idxOf y < cur.idxOf a ↔ L.idxOf y < L.idxOf a)
    (hpair : xs.Pairwise (fun a b => L.idxOf a < L.idxOf b)) :
    (problem α).scheduleCost cur (teiaPhaseReqs xs u) (teiaFold u cur xs).2 =
      (xs.map fun a => L.idxOf a + 1 + if u a then 2 else 0).sum := by
  induction xs generalizing cur with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpair
    have hidx_a : cur.idxOf a = L.idxOf a := by
      rw [← card_filter_idxOf_lt hcur a, ← card_filter_idxOf_lt hL a]
      congr 1; ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpre a List.mem_cons_self]
    rw [teiaFold_snd_cons]
    simp only [teiaPhaseReqs, List.flatMap_cons, List.map_cons, List.sum_cons]
    cases hua : u a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, add_zero]
      change stepCost cur a cur +
          (problem α).scheduleCost cur (teiaPhaseReqs xs u) (teiaFold u cur xs).2 = _
      rw [stepCost, inversions_self, zero_add, hidx_a,
        ih hcur (fun b hb => hpre b (List.mem_cons_of_mem a hb)) htail]
    · have hm := isArrangement_moveToFront hcur a
      have hpre' : ∀ b ∈ xs, ∀ y,
          (moveToFront a cur).idxOf y < (moveToFront a cur).idxOf b ↔ L.idxOf y < L.idxOf b := by
        intro b hb y
        have hab : L.idxOf a < L.idxOf b := hhead b hb
        have hba : b ≠ a := fun h => lt_irrefl _ (h ▸ hab)
        by_cases hya : y = a
        · subst hya
          rw [idxOf_moveToFront_self, idxOf_moveToFront_of_ne hba]
          exact ⟨fun _ => hab, fun _ => Nat.succ_pos _⟩
        · rw [idxOf_moveToFront_lt_iff hya hba cur, hpre b (List.mem_cons_of_mem a hb)]
      simp only [↓reduceIte, List.cons_append, List.nil_append]
      have h1 : stepCost cur a (moveToFront a cur) = L.idxOf a + 1 := by
        rw [stepCost_moveToFront hcur a, hidx_a]
      have h2 : stepCost (moveToFront a cur) a (moveToFront a cur) = 1 := by
        simp only [stepCost, inversions_self, idxOf_moveToFront_self, zero_add]
      change stepCost cur a (moveToFront a cur) +
          (stepCost (moveToFront a cur) a (moveToFront a cur) +
            (stepCost (moveToFront a cur) a (moveToFront a cur) +
              (problem α).scheduleCost (moveToFront a cur) (teiaPhaseReqs xs u)
                (teiaFold u (moveToFront a cur) xs).2)) = _
      rw [h1, h2, ih hm hpre' htail]
      omega

private theorem sum_idxOf_arrangement {L : List α} (hL : IsArrangement L) :
    2 * ∑ a : α, L.idxOf a = Fintype.card α * (Fintype.card α - 1) := by
  have heq : ∑ a : α, L.idxOf a = ∑ k ∈ Finset.range (Fintype.card α), k := by
    refine Finset.sum_bij (fun a _ => L.idxOf a) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro a _
      rw [Finset.mem_range, ← hL.length_eq]
      exact List.idxOf_lt_length_of_mem (hL.2 a)
    · intro a₁ _ a₂ _ h
      exact hL.idxOf_inj.mp h
    · intro k hk
      rw [Finset.mem_range, ← hL.length_eq] at hk
      exact ⟨L[k], Finset.mem_univ _, hL.1.idxOf_getElem k hk⟩
  rw [heq, mul_comm, Finset.sum_range_id_mul_two]

/-- Exact expected offline phase cost `n (n + 3) / 2`. -/
theorem two_mul_sum_teiaPhaseSchedule_cost {L : List α} (hL : IsArrangement L) :
    2 * ∑ u : α → Bool, (problem α).scheduleCost L (teiaPhaseReqs L u) (teiaPhaseSchedule L u) =
      2 ^ Fintype.card α * (Fintype.card α * (Fintype.card α + 3)) := by
  have hcost : ∀ u : α → Bool,
      (problem α).scheduleCost L (teiaPhaseReqs L u) (teiaPhaseSchedule L u) =
        ∑ a : α, (L.idxOf a + 1 + if u a then 2 else 0) := fun u => by
    have h1 := scheduleCost_teiaFold_eq hL hL u L (fun _ _ _ => Iff.rfl) (pairwise_idxOf_lt hL.1)
    change (problem α).scheduleCost L (teiaPhaseReqs L u) (teiaFold u L L).2 = _
    rw [h1, ← List.sum_toFinset _ hL.1]
    congr 1
    ext a
    simp only [List.mem_toFinset, Finset.mem_univ, hL.2 a]
  simp_rw [hcost]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ a : α,
      2 * ∑ u : α → Bool, (L.idxOf a + 1 + if u a then 2 else 0) =
        (2 * L.idxOf a + 4) * 2 ^ Fintype.card α := fun a => by
    have h := two_mul_sum_single_bool a (fun c => L.idxOf a + 1 + if c then 2 else 0)
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
    rw [h]; ring
  rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.sum_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_idxOf_arrangement hL, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · simp [h0]
  · have hsub : Fintype.card α * (Fintype.card α - 1) + Fintype.card α * 4 =
        Fintype.card α * (Fintype.card α + 3) := by
      have : Fintype.card α - 1 + 4 = Fintype.card α + 3 := by omega
      rw [← mul_add, this]
    rw [hsub, mul_comm]

/-! #### Pairwise decomposition for Teia's single-phase lower bound -/

private def ordBit (l : List α) (x y : α) : Bool :=
  decide (l.idxOf x < l.idxOf y)

private def invBit (l l' : List α) (x y : α) : ℕ :=
  if ordBit l x y = ordBit l' x y then 0 else 1

private def pairStepCost (x y : α) (s : List α) (r : α) (s' : List α) : ℕ :=
  invBit s s' x y +
    (if r = x ∧ s'.idxOf y < s'.idxOf x then 1 else 0) +
    (if r = y ∧ s'.idxOf x < s'.idxOf y then 1 else 0)

private def pairCostFrom (A : DetStrategy (problem α)) (x y : α) : A.Mem → List α → ℕ
  | _, [] => 0
  | m, r :: rs =>
      pairStepCost x y (A.project m) r (A.project (A.step m r)) +
        pairCostFrom A x y (A.step m r) rs

private def orderedPairs (L : List α) : Finset (α × α) :=
  univ.filter fun p => L.idxOf p.1 < L.idxOf p.2

private theorem pairCostFrom_append (A : DetStrategy (problem α)) (x y : α) (m : A.Mem)
    (rs₁ rs₂ : List α) :
    pairCostFrom A x y m (rs₁ ++ rs₂) =
      pairCostFrom A x y m rs₁ + pairCostFrom A x y (A.runMem m rs₁) rs₂ := by
  induction rs₁ generalizing m with
  | nil => simp only [List.nil_append, pairCostFrom, zero_add]; rfl
  | cons r rs ih =>
    change pairStepCost x y (A.project m) r (A.project (A.step m r)) +
        pairCostFrom A x y (A.step m r) (rs ++ rs₂) =
      pairStepCost x y (A.project m) r (A.project (A.step m r)) +
        pairCostFrom A x y (A.step m r) rs +
        pairCostFrom A x y (A.runMem (A.step m r) rs) rs₂
    rw [ih (A.step m r), add_assoc]

private theorem invBit_le_pairCostFrom (A : DetStrategy (problem α)) (x y : α)
    (m : A.Mem) (rs : List α) :
    invBit (A.project m) (A.project (A.runMem m rs)) x y ≤ pairCostFrom A x y m rs := by
  induction rs generalizing m with
  | nil =>
    change invBit (A.project m) (A.project m) x y ≤ 0
    simp only [invBit, ↓reduceIte, le_refl]
  | cons r rs ih =>
    change invBit (A.project m) (A.project (A.runMem (A.step m r) rs)) x y ≤
      pairStepCost x y (A.project m) r (A.project (A.step m r)) +
        pairCostFrom A x y (A.step m r) rs
    have htri : invBit (A.project m) (A.project (A.runMem (A.step m r) rs)) x y ≤
        invBit (A.project m) (A.project (A.step m r)) x y +
          invBit (A.project (A.step m r)) (A.project (A.runMem (A.step m r) rs)) x y := by
      simp only [invBit]
      cases ordBit (A.project m) x y <;> cases ordBit (A.project (A.step m r)) x y <;>
        cases ordBit (A.project (A.runMem (A.step m r) rs)) x y <;> decide
    have hih := ih (A.step m r)
    have hps : invBit (A.project m) (A.project (A.step m r)) x y ≤
        pairStepCost x y (A.project m) r (A.project (A.step m r)) := by
      simp only [pairStepCost]; omega
    omega

omit [Fintype α] in
private theorem invBit_eq_of_arrangements {l l' : List α} (hl : IsArrangement l)
    (hl' : IsArrangement l') {x y : α} (hxy : x ≠ y) :
    invBit l l' x y =
      if (l.idxOf x < l.idxOf y ∧ l'.idxOf y < l'.idxOf x) ∨
         (l.idxOf y < l.idxOf x ∧ l'.idxOf x < l'.idxOf y) then 1 else 0 := by
  have h1 : l.idxOf x ≠ l.idxOf y := fun h => hxy (hl.idxOf_inj.mp h)
  have h2 : l'.idxOf x ≠ l'.idxOf y := fun h => hxy (hl'.idxOf_inj.mp h)
  simp only [invBit, ordBit]
  by_cases hlt1 : l.idxOf x < l.idxOf y <;> by_cases hlt2 : l'.idxOf x < l'.idxOf y
  · have h3 : ¬ l'.idxOf y < l'.idxOf x := by omega
    have h4 : ¬ l.idxOf y < l.idxOf x := by omega
    simp only [hlt1, hlt2, h3, h4, decide_true, ↓reduceIte, and_false, false_and, or_self]
  · have h3 : l'.idxOf y < l'.idxOf x := by omega
    simp only [hlt1, hlt2, h3, decide_true, decide_false, Bool.true_eq_false, ↓reduceIte,
      and_self, true_or]
  · have h3 : l.idxOf y < l.idxOf x := by omega
    simp only [hlt1, hlt2, h3, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
      and_self, or_true]
  · have h3 : ¬ l'.idxOf x < l'.idxOf y := hlt2
    simp only [hlt1, h3, decide_false, ↓reduceIte, false_and, and_false, or_self]

private theorem sum_invBit_orderedPairs {L l l' : List α} (hL : IsArrangement L)
    (hl : IsArrangement l) (hl' : IsArrangement l') :
    ∑ p ∈ orderedPairs L, invBit l l' p.1 p.2 = inversions l l' := by
  have hpart : inversionSet l l' =
      (orderedPairs L).filter
          (fun p => l.idxOf p.1 < l.idxOf p.2 ∧ l'.idxOf p.2 < l'.idxOf p.1) ∪
        ((orderedPairs L).filter
          (fun p => l.idxOf p.2 < l.idxOf p.1 ∧ l'.idxOf p.1 < l'.idxOf p.2)).map
          (Equiv.prodComm α α).toEmbedding := by
    ext ⟨x, y⟩
    simp only [mem_inversionSet, Finset.mem_union, Finset.mem_filter, orderedPairs,
      Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.prodComm_apply]
    constructor
    · intro ⟨h1, h2⟩
      have hxy : x ≠ y := fun h => by subst h; exact lt_irrefl _ h1
      have hLne : L.idxOf x ≠ L.idxOf y := fun h => hxy (hL.idxOf_inj.mp h)
      rcases lt_or_gt_of_ne hLne with hLlt | hLgt
      · exact Or.inl ⟨hLlt, h1, h2⟩
      · exact Or.inr ⟨(y, x), ⟨hLgt, h1, h2⟩, rfl⟩
    · rintro (⟨_, h1, h2⟩ | ⟨⟨a, b⟩, ⟨_, h1, h2⟩, hEq⟩)
      · exact ⟨h1, h2⟩
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact ⟨h1, h2⟩
  have hdisj : Disjoint
      ((orderedPairs L).filter
        fun p => l.idxOf p.1 < l.idxOf p.2 ∧ l'.idxOf p.2 < l'.idxOf p.1)
      (((orderedPairs L).filter
        fun p => l.idxOf p.2 < l.idxOf p.1 ∧ l'.idxOf p.1 < l'.idxOf p.2).map
        (Equiv.prodComm α α).toEmbedding) := by
    refine Finset.disjoint_left.2 fun ⟨x, y⟩ h1 h2 => ?_
    simp only [Finset.mem_filter, orderedPairs, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, Equiv.prodComm_apply] at h1 h2
    obtain ⟨⟨a, b⟩, ⟨hLba, _, _⟩, hEq⟩ := h2
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    omega
  rw [inversions, hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map,
    Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hxy : p.1 ≠ p.2 := by
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    intro h; rw [h] at hp; exact lt_irrefl _ hp
  rw [invBit_eq_of_arrangements hl hl' hxy]
  by_cases h1 : l.idxOf p.1 < l.idxOf p.2 ∧ l'.idxOf p.2 < l'.idxOf p.1
  · have h2 : ¬ (l.idxOf p.2 < l.idxOf p.1 ∧ l'.idxOf p.1 < l'.idxOf p.2) := by omega
    rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2, add_zero]
  · by_cases h2 : l.idxOf p.2 < l.idxOf p.1 ∧ l'.idxOf p.1 < l'.idxOf p.2
    · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add]
    · rw [ite_eq_right (not_or.mpr ⟨h1, h2⟩), ite_eq_right h1, ite_eq_right h2, add_zero]

private theorem stepCost_eq_one_add_sum_pairStepCost {L s s' : List α} (hL : IsArrangement L)
    (hs : IsArrangement s) (hs' : IsArrangement s') (r : α) :
    stepCost s r s' = 1 + ∑ p ∈ orderedPairs L, pairStepCost p.1 p.2 s r s' := by
  have hpos : s'.idxOf r =
      ∑ p ∈ orderedPairs L,
        ((if r = p.1 ∧ s'.idxOf p.2 < s'.idxOf p.1 then 1 else 0) +
         (if r = p.2 ∧ s'.idxOf p.1 < s'.idxOf p.2 then 1 else 0)) := by
    rw [← card_filter_idxOf_lt hs' r, Finset.sum_add_distrib, ← Finset.card_filter,
      ← Finset.card_filter]
    have hsplit : (univ.filter fun z => s'.idxOf z < s'.idxOf r) =
        ((orderedPairs L).filter
          fun p => r = p.1 ∧ s'.idxOf p.2 < s'.idxOf p.1).image Prod.snd ∪
        ((orderedPairs L).filter
          fun p => r = p.2 ∧ s'.idxOf p.1 < s'.idxOf p.2).image Prod.fst := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
        orderedPairs, Prod.exists]
      constructor
      · intro hz
        have hzr : z ≠ r := fun h => lt_irrefl _ (h ▸ hz)
        have hLne : L.idxOf z ≠ L.idxOf r := fun h => hzr (hL.idxOf_inj.mp h)
        rcases lt_or_gt_of_ne hLne with h1 | h1
        · exact Or.inr ⟨z, r, ⟨h1, rfl, hz⟩, rfl⟩
        · exact Or.inl ⟨r, z, ⟨h1, rfl, hz⟩, rfl⟩
      · rintro (⟨a, b, ⟨_, rfl, hz⟩, rfl⟩ | ⟨a, b, ⟨_, rfl, hz⟩, rfl⟩) <;> exact hz
    have hdisj : Disjoint
        (((orderedPairs L).filter
          fun p => r = p.1 ∧ s'.idxOf p.2 < s'.idxOf p.1).image Prod.snd)
        (((orderedPairs L).filter
          fun p => r = p.2 ∧ s'.idxOf p.1 < s'.idxOf p.2).image Prod.fst) := by
      refine Finset.disjoint_left.2 fun z h1 h2 => ?_
      simp only [Finset.mem_image, Finset.mem_filter, orderedPairs, Finset.mem_univ, true_and,
        Prod.exists] at h1 h2
      obtain ⟨_, _, ⟨hL1, rfl, _⟩, rfl⟩ := h1
      obtain ⟨_, _, ⟨hL2, rfl, _⟩, rfl⟩ := h2
      omega
    have hinj1 : Set.InjOn Prod.snd
        (((orderedPairs L).filter
          fun p => r = p.1 ∧ s'.idxOf p.2 < s'.idxOf p.1) : Set (α × α)) := by
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hEq
      simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
      exact Prod.ext (h1.2.1.symm.trans h2.2.1) hEq
    have hinj2 : Set.InjOn Prod.fst
        (((orderedPairs L).filter
          fun p => r = p.2 ∧ s'.idxOf p.1 < s'.idxOf p.2) : Set (α × α)) := by
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hEq
      simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
      exact Prod.ext hEq (h1.2.1.symm.trans h2.2.1)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
      Finset.card_image_of_injOn hinj2]
  simp only [pairStepCost, add_assoc, Finset.sum_add_distrib]
  rw [sum_invBit_orderedPairs hL hs hs']
  rw [stepCost, hpos, Finset.sum_add_distrib]
  omega

private theorem costFrom_eq_length_add_sum_pairCostFrom {L : List α} (hL : IsArrangement L)
    (A : DetStrategy (problem α)) {m : A.Mem} (hm : A.ValidMem m) (reqs : List α) :
    A.costFrom m reqs = reqs.length + ∑ p ∈ orderedPairs L, pairCostFrom A p.1 p.2 m reqs := by
  induction reqs generalizing m with
  | nil =>
    change 0 = 0 + ∑ p ∈ orderedPairs L, 0
    simp only [Finset.sum_const_zero, add_zero]
  | cons r rs ih =>
    obtain ⟨hm', hs, hs'⟩ := A.valid_step r hm
    change stepCost (A.project m) r (A.project (A.step m r)) + A.costFrom (A.step m r) rs =
      (rs.length + 1) + ∑ p ∈ orderedPairs L,
        (pairStepCost p.1 p.2 (A.project m) r (A.project (A.step m r)) +
          pairCostFrom A p.1 p.2 (A.step m r) rs)
    rw [Finset.sum_add_distrib, ih hm', stepCost_eq_one_add_sum_pairStepCost hL hs hs' r]
    omega

omit [Fintype α] in
private theorem ordBit_foldl_teia (u : α → Bool) {x y : α} :
    ∀ (xs : List α) {cur : List α}, IsArrangement cur →
      (x ∉ xs → y ∉ xs →
        ordBit (xs.foldl (fun c a => if u a then moveToFront a c else c) cur) x y =
          ordBit cur x y) := by
  intro xs
  induction xs with
  | nil => intro cur _ _ _; rfl
  | cons a xs ih =>
    intro cur hcur hx hy
    have hxa : x ≠ a := fun h => hx (h ▸ List.mem_cons_self)
    have hya : y ≠ a := fun h => hy (h ▸ List.mem_cons_self)
    have hx' : x ∉ xs := fun h => hx (List.mem_cons_of_mem a h)
    have hy' : y ∉ xs := fun h => hy (List.mem_cons_of_mem a h)
    simp only [List.foldl_cons]
    cases hua : u a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hcur hx' hy'
    · simp only [↓reduceIte]
      rw [ih (isArrangement_moveToFront hcur a) hx' hy']
      simp only [ordBit, idxOf_moveToFront_lt_iff hxa hya cur]

omit [Fintype α] in
private theorem split_ordered_pair {L : List α} (hL : IsArrangement L) {x y : α}
    (hxy : L.idxOf x < L.idxOf y) :
    ∃ L₁ L₂ L₃ : List α, L = L₁ ++ x :: (L₂ ++ y :: L₃) ∧
      x ∉ L₁ ∧ x ∉ L₂ ∧ x ∉ L₃ ∧ y ∉ L₁ ∧ y ∉ L₂ ∧ y ∉ L₃ := by
  have hne : x ≠ y := fun h => lt_irrefl _ (h ▸ hxy)
  obtain ⟨L₁, L₂₃, hL1⟩ := List.append_of_mem (hL.2 x)
  have hnd1 : (L₁ ++ x :: L₂₃).Nodup := hL1 ▸ hL.1
  have hx1 : x ∉ L₁ := fun h => (List.nodup_append.mp hnd1).2.2 x h x List.mem_cons_self rfl
  have hy_mem : y ∈ L₂₃ := by
    rcases List.mem_append.mp (hL1 ▸ hL.2 y) with hy1 | hy23
    · exfalso
      have hiy : (L₁ ++ x :: L₂₃).idxOf y < L₁.length := by
        rw [List.idxOf_append_of_mem hy1]; exact List.idxOf_lt_length_of_mem hy1
      have hix : (L₁ ++ x :: L₂₃).idxOf x = L₁.length := by
        rw [List.idxOf_append_of_notMem hx1, List.idxOf_cons_self, add_zero]
      rw [hL1] at hxy; omega
    · rcases List.mem_cons.mp hy23 with rfl | hy'
      · exact absurd rfl hne
      · exact hy'
  obtain ⟨L₂, L₃, hL2⟩ := List.append_of_mem hy_mem
  have hL_eq : L = L₁ ++ x :: (L₂ ++ y :: L₃) := by rw [hL1, hL2]
  have hnd : (L₁ ++ x :: (L₂ ++ y :: L₃)).Nodup := hL_eq ▸ hL.1
  have hx23 : x ∉ L₂ ++ y :: L₃ := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  have hnd23 : (L₂ ++ y :: L₃).Nodup := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
  refine ⟨L₁, L₂, L₃, hL_eq, hx1, fun h => hx23 (List.mem_append_left _ h),
    fun h => hx23 (List.mem_append_right _ (List.mem_cons_of_mem y h)),
    fun h => (List.nodup_append.mp hnd).2.2 y h y
      (List.mem_cons_of_mem x (List.mem_append_right _ List.mem_cons_self)) rfl,
    fun h => (List.nodup_append.mp hnd23).2.2 y h y List.mem_cons_self rfl,
    (List.nodup_cons.mp (List.nodup_append.mp hnd23).2.1).1⟩

omit [Fintype α] in
private theorem ordBit_teiaPhaseEnd {L : List α} (hL : IsArrangement L) (u : α → Bool)
    {x y : α} (hxy : L.idxOf x < L.idxOf y) :
    ordBit (teiaPhaseEnd L u) x y = !u y := by
  have hne : x ≠ y := fun h => lt_irrefl _ (h ▸ hxy)
  obtain ⟨L₁, L₂, L₃, hL_eq, hx1, hx2, hx3, hy1, hy2, hy3⟩ := split_ordered_pair hL hxy
  set cx := L₁.foldl (fun c a => if u a then moveToFront a c else c) L
  set cx' := if u x then moveToFront x cx else cx
  set cy := L₂.foldl (fun c a => if u a then moveToFront a c else c) cx'
  set cy' := if u y then moveToFront y cy else cy
  have hfold : teiaPhaseEnd L u =
      L₃.foldl (fun c a => if u a then moveToFront a c else c) cy' := by
    have hstep : teiaPhaseEnd L u =
        (L₁ ++ x :: (L₂ ++ y :: L₃)).foldl (fun c a => if u a then moveToFront a c else c) L := by
      unfold teiaPhaseEnd; conv_lhs => arg 3; rw [hL_eq]
    rw [hstep, List.foldl_append, List.foldl_cons, List.foldl_append, List.foldl_cons]
  have hcx : IsArrangement cx := isArrangement_teiaPhaseEnd_aux u hL L₁
  have hcx' : IsArrangement cx' := by
    dsimp only [cx']; split_ifs
    · exact isArrangement_moveToFront hcx x
    · exact hcx
  have hcy : IsArrangement cy := isArrangement_teiaPhaseEnd_aux u hcx' L₂
  have hcy' : IsArrangement cy' := by
    dsimp only [cy']; split_ifs
    · exact isArrangement_moveToFront hcy y
    · exact hcy
  rw [hfold, ordBit_foldl_teia u L₃ hcy' hx3 hy3]
  dsimp only [cy']
  cases huy : u y
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [ordBit_foldl_teia u L₂ hcx' hx2 hy2]
    dsimp only [cx']
    cases hux : u x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ordBit_foldl_teia u L₁ hL hx1 hy1]
      simp only [ordBit, hxy, decide_true]
    · simp only [↓reduceIte, ordBit, idxOf_moveToFront_self, idxOf_moveToFront_of_ne hne.symm,
        Nat.succ_pos, decide_true]
  · simp only [↓reduceIte, Bool.not_true, ordBit, idxOf_moveToFront_self,
      idxOf_moveToFront_of_ne hne, Nat.not_lt_zero, decide_false]

private theorem pair_y_arith {b0 b1 b2 b3 b4 b5 : Bool} {c1 c3 : ℕ}
    (h1 : (if b1 = b4 then 0 else 1) ≤ c1) (h3 : (if b3 = b5 then 0 else 1) ≤ c3) :
    (if b0 then 3 else 1) ≤
      ((if b0 = b1 then 0 else 1) + (if b1 then 1 else 0) + c1) + (if b4 then 0 else 1) +
      ((if b0 = b1 then 0 else 1) + (if b1 then 1 else 0) +
        (((if b1 = b2 then 0 else 1) + (if b2 then 1 else 0)) +
          (((if b2 = b3 then 0 else 1) + (if b3 then 1 else 0)) + c3))) +
      (if b5 then 1 else 0) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at h1 h3 ⊢ <;> omega

private theorem pairCost_y_sum (A : DetStrategy (problem α)) {x y : α} (hxy : x ≠ y)
    (m : A.Mem) (suf : List α) :
    (if ordBit (A.project m) x y then 3 else 1) ≤
      pairCostFrom A x y m (y :: suf) +
        (if ordBit (A.project (A.runMem m (y :: suf))) x y then 0 else 1) +
      pairCostFrom A x y m (y :: y :: y :: suf) +
        (if ordBit (A.project (A.runMem m (y :: y :: y :: suf))) x y then 1 else 0) := by
  have h1 := invBit_le_pairCostFrom A x y (A.step m y) suf
  have h3 := invBit_le_pairCostFrom A x y (A.step (A.step (A.step m y) y) y) suf
  have hstep (m₀ : A.Mem) : pairStepCost x y (A.project m₀) y (A.project (A.step m₀ y)) =
      invBit (A.project m₀) (A.project (A.step m₀ y)) x y +
        (if ordBit (A.project (A.step m₀ y)) x y then 1 else 0) := by
    simp only [pairStepCost, hxy.symm, false_and, ↓reduceIte, add_zero, true_and, ordBit,
      decide_eq_true_iff]
  change (if ordBit (A.project m) x y then 3 else 1) ≤
    (pairStepCost x y (A.project m) y (A.project (A.step m y)) +
      pairCostFrom A x y (A.step m y) suf) +
      (if ordBit (A.project (A.runMem (A.step m y) suf)) x y then 0 else 1) +
    (pairStepCost x y (A.project m) y (A.project (A.step m y)) +
      (pairStepCost x y (A.project (A.step m y)) y (A.project (A.step (A.step m y) y)) +
        (pairStepCost x y (A.project (A.step (A.step m y) y)) y
            (A.project (A.step (A.step (A.step m y) y) y)) +
          pairCostFrom A x y (A.step (A.step (A.step m y) y) y) suf))) +
      (if ordBit (A.project (A.runMem (A.step (A.step (A.step m y) y) y) suf)) x y then 1 else 0)
  rw [hstep m, hstep (A.step m y), hstep (A.step (A.step m y) y)]
  exact pair_y_arith h1 h3

private theorem pairCost_xy_sum (A : DetStrategy (problem α)) {x y : α} (hxy : x ≠ y)
    {m : A.Mem} (hm : A.ValidMem m) (mid suf : List α) :
    (if ordBit (A.project m) x y then 6 else 10) ≤
      (pairCostFrom A x y m ((x :: mid) ++ (y :: suf)) +
        (if ordBit (A.project (A.runMem m ((x :: mid) ++ (y :: suf)))) x y then 0 else 1)) +
      (pairCostFrom A x y m ((x :: mid) ++ (y :: y :: y :: suf)) +
        (if ordBit (A.project (A.runMem m ((x :: mid) ++ (y :: y :: y :: suf)))) x y
          then 1 else 0)) +
      (pairCostFrom A x y m ((x :: x :: x :: mid) ++ (y :: suf)) +
        (if ordBit (A.project (A.runMem m ((x :: x :: x :: mid) ++ (y :: suf)))) x y
          then 0 else 1)) +
      (pairCostFrom A x y m ((x :: x :: x :: mid) ++ (y :: y :: y :: suf)) +
        (if ordBit (A.project (A.runMem m ((x :: x :: x :: mid) ++ (y :: y :: y :: suf)))) x y
          then 1 else 0)) := by
  simp_rw [pairCostFrom_append, detStrategy_runMem_append (P := problem α)]
  have hm₁ : A.ValidMem (A.step m x) := (A.valid_step x hm).1
  have hm₂ : A.ValidMem (A.step (A.step m x) x) := (A.valid_step x hm₁).1
  have hm₃ : A.ValidMem (A.step (A.step (A.step m x) x) x) := (A.valid_step x hm₂).1
  have hy0 := pairCost_y_sum A hxy (A.runMem (A.step m x) mid) suf
  have hy1 := pairCost_y_sum A hxy (A.runMem (A.step (A.step (A.step m x) x) x) mid) suf
  have hmid0 := invBit_le_pairCostFrom A x y (A.step m x) mid
  have hmid1 := invBit_le_pairCostFrom A x y (A.step (A.step (A.step m x) x) x) mid
  have hneg_lt (l : List α) (hl : IsArrangement l) :
      (l.idxOf y < l.idxOf x) ↔ ordBit l x y = false := by
    have hne : l.idxOf x ≠ l.idxOf y := fun h => hxy (hl.idxOf_inj.mp h)
    simp only [ordBit, decide_eq_false_iff_not]; omega
  have hstep (m₀ : A.Mem) (hm₀ : A.ValidMem m₀) :
      pairStepCost x y (A.project m₀) x (A.project (A.step m₀ x)) =
        invBit (A.project m₀) (A.project (A.step m₀ x)) x y +
          (if ordBit (A.project (A.step m₀ x)) x y then 0 else 1) := by
    have h1 := hneg_lt (A.project (A.step m₀ x)) (A.valid_step x hm₀).2.2
    simp only [pairStepCost, hxy, false_and, ↓reduceIte, add_zero, true_and, h1]
    cases ordBit (A.project (A.step m₀ x)) x y <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  have hrun_x (m₀ : A.Mem) (rs : List α) :
      A.runMem m₀ (x :: rs) = A.runMem (A.step m₀ x) rs := rfl
  have hpc_x (m₀ : A.Mem) (rs : List α) :
      pairCostFrom A x y m₀ (x :: rs) =
        pairStepCost x y (A.project m₀) x (A.project (A.step m₀ x)) +
          pairCostFrom A x y (A.step m₀ x) rs := rfl
  simp_rw [hrun_x, hpc_x, hstep m hm, hstep (A.step m x) hm₁,
    hstep (A.step (A.step m x) x) hm₂]
  simp only [invBit] at hmid0 hmid1 ⊢
  revert hy0 hy1 hmid0 hmid1
  cases ordBit (A.project m) x y <;> cases ordBit (A.project (A.step m x)) x y <;>
    cases ordBit (A.project (A.step (A.step m x) x)) x y <;>
    cases ordBit (A.project (A.step (A.step (A.step m x) x) x)) x y <;>
    cases ordBit (A.project (A.runMem (A.step m x) mid)) x y <;>
    cases ordBit (A.project (A.runMem (A.step (A.step (A.step m x) x) x) mid)) x y <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;> omega

omit [Fintype α] [DecidableEq α] in
private theorem teiaPhaseReqs_congr {xs : List α} {u₁ u₂ : α → Bool}
    (h : ∀ a ∈ xs, u₁ a = u₂ a) : teiaPhaseReqs xs u₁ = teiaPhaseReqs xs u₂ := by
  simp only [teiaPhaseReqs]
  exact List.flatMap_congr fun a ha => by rw [h a ha]

private theorem pair_four_sum_bound (A : DetStrategy (problem α)) {m : A.Mem} (hm : A.ValidMem m)
    {L : List α} (hL : IsArrangement L) {x y : α} (hxy : L.idxOf x < L.idxOf y) :
    2 ^ Fintype.card α * (4 * invBit (A.project m) L x y + 6) ≤
      4 * ∑ u : α → Bool,
        (pairCostFrom A x y m (teiaPhaseReqs L u) +
          invBit (A.project (A.runMem m (teiaPhaseReqs L u))) (teiaPhaseEnd L u) x y) := by
  have hne : x ≠ y := fun h => lt_irrefl _ (h ▸ hxy)
  obtain ⟨L₁, L₂, L₃, hL_eq, hx1, hx2, hx3, hy1, hy2, hy3⟩ := split_ordered_pair hL hxy
  rw [four_mul_sum_update_pair hne]
  have hterm : ∀ u : α → Bool,
      4 * invBit (A.project m) L x y + 6 ≤
        (pairCostFrom A x y m
            (teiaPhaseReqs L (Function.update (Function.update u x false) y false)) +
          invBit (A.project (A.runMem m
            (teiaPhaseReqs L (Function.update (Function.update u x false) y false))))
            (teiaPhaseEnd L (Function.update (Function.update u x false) y false)) x y) +
        (pairCostFrom A x y m
            (teiaPhaseReqs L (Function.update (Function.update u x false) y true)) +
          invBit (A.project (A.runMem m
            (teiaPhaseReqs L (Function.update (Function.update u x false) y true))))
            (teiaPhaseEnd L (Function.update (Function.update u x false) y true)) x y) +
        (pairCostFrom A x y m
            (teiaPhaseReqs L (Function.update (Function.update u x true) y false)) +
          invBit (A.project (A.runMem m
            (teiaPhaseReqs L (Function.update (Function.update u x true) y false))))
            (teiaPhaseEnd L (Function.update (Function.update u x true) y false)) x y) +
        (pairCostFrom A x y m
            (teiaPhaseReqs L (Function.update (Function.update u x true) y true)) +
          invBit (A.project (A.runMem m
            (teiaPhaseReqs L (Function.update (Function.update u x true) y true))))
            (teiaPhaseEnd L (Function.update (Function.update u x true) y true)) x y) := by
    intro u
    let pre := teiaPhaseReqs L₁ u
    let mid := teiaPhaseReqs L₂ u
    let suf := teiaPhaseReqs L₃ u
    have hreqs (bx by_ : Bool) :
        teiaPhaseReqs L (Function.update (Function.update u x bx) y by_) =
          pre ++ (((if bx then [x, x, x] else [x]) ++ mid) ++
            ((if by_ then [y, y, y] else [y]) ++ suf)) := by
      have hu1 : teiaPhaseReqs L₁ (Function.update (Function.update u x bx) y by_) = pre :=
        teiaPhaseReqs_congr fun a ha => by
          rw [Function.update_of_ne (fun h : a = y => hy1 (h ▸ ha)),
            Function.update_of_ne (fun h : a = x => hx1 (h ▸ ha))]
      have hu2 : teiaPhaseReqs L₂ (Function.update (Function.update u x bx) y by_) = mid :=
        teiaPhaseReqs_congr fun a ha => by
          rw [Function.update_of_ne (fun h : a = y => hy2 (h ▸ ha)),
            Function.update_of_ne (fun h : a = x => hx2 (h ▸ ha))]
      have hu3 : teiaPhaseReqs L₃ (Function.update (Function.update u x bx) y by_) = suf :=
        teiaPhaseReqs_congr fun a ha => by
          rw [Function.update_of_ne (fun h : a = y => hy3 (h ▸ ha)),
            Function.update_of_ne (fun h : a = x => hx3 (h ▸ ha))]
      have hux : Function.update (Function.update u x bx) y by_ x = bx := by
        rw [Function.update_of_ne hne, Function.update_self]
      have huy : Function.update (Function.update u x bx) y by_ y = by_ := Function.update_self ..
      conv_lhs => rw [hL_eq]
      simp only [teiaPhaseReqs, List.flatMap_append, List.flatMap_cons, hux, huy]
      change teiaPhaseReqs L₁ _ ++ ((if bx then [x, x, x] else [x]) ++
        (teiaPhaseReqs L₂ _ ++ ((if by_ then [y, y, y] else [y]) ++ teiaPhaseReqs L₃ _))) = _
      rw [hu1, hu2, hu3]
      simp only [List.append_assoc]
    have hend (bx by_ : Bool) (l' : List α) :
        invBit l' (teiaPhaseEnd L (Function.update (Function.update u x bx) y by_)) x y =
          if ordBit l' x y then (if by_ then 1 else 0) else (if by_ then 0 else 1) := by
      simp only [invBit, ordBit_teiaPhaseEnd hL _ hxy, Function.update_self]
      cases ordBit l' x y <;> cases by_ <;> rfl
    set mx := A.runMem m pre
    have hmx : A.ValidMem mx := A.validMem_runMem hm pre
    have hpre_inv : invBit (A.project m) (A.project mx) x y ≤ pairCostFrom A x y m pre :=
      invBit_le_pairCostFrom A x y m pre
    have hxy_sum := pairCost_xy_sum A hne hmx mid suf
    have hinv_m : invBit (A.project m) L x y = if ordBit (A.project m) x y then 0 else 1 := by
      simp only [invBit, ordBit, hxy, decide_true]; rfl
    have htri : (if ordBit (A.project m) x y then 0 else 1) ≤
        invBit (A.project m) (A.project mx) x y +
          (if ordBit (A.project mx) x y then 0 else 1) := by
      simp only [invBit]
      cases ordBit (A.project m) x y <;> cases ordBit (A.project mx) x y <;> decide
    have hreqs_ff : teiaPhaseReqs L (Function.update (Function.update u x false) y false) =
        pre ++ ((x :: mid) ++ (y :: suf)) := by
      simpa only [Bool.false_eq_true, ↓reduceIte, List.singleton_append] using hreqs false false
    have hreqs_ft : teiaPhaseReqs L (Function.update (Function.update u x false) y true) =
        pre ++ ((x :: mid) ++ (y :: y :: y :: suf)) := by
      simpa only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.cons_append,
        List.nil_append] using hreqs false true
    have hreqs_tf : teiaPhaseReqs L (Function.update (Function.update u x true) y false) =
        pre ++ ((x :: x :: x :: mid) ++ (y :: suf)) := by
      simpa only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.cons_append,
        List.nil_append] using hreqs true false
    have hreqs_tt : teiaPhaseReqs L (Function.update (Function.update u x true) y true) =
        pre ++ ((x :: x :: x :: mid) ++ (y :: y :: y :: suf)) := by
      simpa only [↓reduceIte, List.cons_append, List.nil_append] using hreqs true true
    rw [hend, hend, hend, hend, hreqs_ff, hreqs_ft, hreqs_tf, hreqs_tt]
    rw [pairCostFrom_append A x y m pre, pairCostFrom_append A x y m pre,
      pairCostFrom_append A x y m pre, pairCostFrom_append A x y m pre,
      detStrategy_runMem_append (P := problem α) A m pre,
      detStrategy_runMem_append (P := problem α) A m pre,
      detStrategy_runMem_append (P := problem α) A m pre,
      detStrategy_runMem_append (P := problem α) A m pre, hinv_m]
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [mx] at hxy_sum htri hpre_inv
    revert hxy_sum htri
    cases ordBit (A.project (A.runMem m pre)) x y <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  calc 2 ^ Fintype.card α * (4 * invBit (A.project m) L x y + 6)
      = ∑ _ : α → Bool, (4 * invBit (A.project m) L x y + 6) := by
          rw [Finset.sum_const, Finset.card_univ, card_bool_fun, smul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun u _ => hterm u

private theorem card_orderedPairs {L : List α} (hL : IsArrangement L) :
    2 * (orderedPairs L).card = Fintype.card α * (Fintype.card α - 1) := by
  have hdisj :
      Disjoint (orderedPairs L) ((orderedPairs L).map (Equiv.prodComm α α).toEmbedding) := by
    refine Finset.disjoint_left.2 fun ⟨x, y⟩ h1 h2 => ?_
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, Equiv.prodComm_apply] at h1 h2
    obtain ⟨⟨a, b⟩, hba, hEq⟩ := h2
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    omega
  have hunion : orderedPairs L ∪ (orderedPairs L).map (Equiv.prodComm α α).toEmbedding =
      (univ : Finset α).offDiag := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Equiv.coe_toEmbedding, Equiv.prodComm_apply,
      Finset.mem_offDiag]
    constructor
    · rintro (h | ⟨⟨a, b⟩, h, hEq⟩)
      · intro heq; rw [heq] at h; exact lt_irrefl _ h
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        intro heq; rw [heq] at h; exact lt_irrefl _ h
    · intro hne
      have hLne : L.idxOf x ≠ L.idxOf y := fun h => hne (hL.idxOf_inj.mp h)
      rcases lt_or_gt_of_ne hLne with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨(y, x), h1, rfl⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.offDiag_card, Finset.card_univ,
    ← Nat.mul_sub_one, ← two_mul] at hcard
  exact hcard

private theorem sum_length_teiaPhaseReqs {L : List α} (hL : IsArrangement L) :
    ∑ u : α → Bool, (teiaPhaseReqs L u).length = 2 * Fintype.card α * 2 ^ Fintype.card α := by
  have hlen : ∀ u : α → Bool, (teiaPhaseReqs L u).length = ∑ a : α, if u a then 3 else 1 := by
    intro u
    have hflat : (teiaPhaseReqs L u).length = (L.map fun a => if u a then 3 else 1).sum := by
      simp only [teiaPhaseReqs, List.length_flatMap]
      congr 1; refine List.map_congr_left fun a _ => ?_
      cases u a <;> rfl
    rw [hflat, ← List.sum_toFinset _ hL.1]
    congr 1; ext a; simp only [List.mem_toFinset, Finset.mem_univ, hL.2 a]
  simp_rw [hlen]
  rw [Finset.sum_comm]
  have hterm : ∀ a : α, ∑ u : α → Bool, (if u a then 3 else 1) = 2 * 2 ^ Fintype.card α :=
    fun a => by
      have h := two_mul_sum_single_bool a (fun c => if c then 3 else 1)
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      omega
  rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- **Teia (1993) unit-exact single-phase online amortized lower bound**. -/
theorem teiaPhase_amortized_lower_bound (A : DetStrategy (problem α)) {m : A.Mem}
    (hm : A.ValidMem m) {L : List α} (hL : IsArrangement L) :
    2 ^ Fintype.card α * (4 * inversions (A.project m) L +
        Fintype.card α * (3 * Fintype.card α + 5)) ≤
      4 * ∑ u : α → Bool,
        (A.costFrom m (teiaPhaseReqs L u) +
          inversions (A.project (A.runMem m (teiaPhaseReqs L u))) (teiaPhaseEnd L u)) := by
  rcases isEmpty_or_nonempty α with hempty | hne
  · have hc0 : Fintype.card α = 0 := Fintype.card_eq_zero
    have hinv0 : inversions (A.project m) L = 0 := by
      have h2 := two_mul_inversions_le (A.project m) L
      rw [hc0, zero_mul] at h2; omega
    rw [hc0, hinv0]; simp only [mul_zero, add_zero, zero_mul, Nat.zero_le]
  have hm_arr : IsArrangement (A.project m) := isArrangement_project_of_validMem A hm
  have hdecomp : ∀ u : α → Bool,
      A.costFrom m (teiaPhaseReqs L u) +
          inversions (A.project (A.runMem m (teiaPhaseReqs L u))) (teiaPhaseEnd L u) =
        (teiaPhaseReqs L u).length +
          ∑ p ∈ orderedPairs L,
            (pairCostFrom A p.1 p.2 m (teiaPhaseReqs L u) +
              invBit (A.project (A.runMem m (teiaPhaseReqs L u))) (teiaPhaseEnd L u) p.1 p.2) := by
    intro u
    have hend : IsArrangement (teiaPhaseEnd L u) := isArrangement_teiaPhaseEnd_aux u hL L
    rw [costFrom_eq_length_add_sum_pairCostFrom hL A hm,
      ← sum_invBit_orderedPairs hL
        (isArrangement_project_of_validMem A (A.validMem_runMem hm (teiaPhaseReqs L u))) hend,
      add_assoc, ← Finset.sum_add_distrib]
  simp_rw [hdecomp]
  rw [Finset.sum_add_distrib, Finset.sum_comm, sum_length_teiaPhaseReqs hL]
  conv_rhs => rw [mul_add, Finset.mul_sum]
  have hpairs :
      ∑ p ∈ orderedPairs L, 2 ^ Fintype.card α * (4 * invBit (A.project m) L p.1 p.2 + 6) ≤
        ∑ p ∈ orderedPairs L,
          4 * ∑ u : α → Bool,
            (pairCostFrom A p.1 p.2 m (teiaPhaseReqs L u) +
              invBit (A.project (A.runMem m (teiaPhaseReqs L u))) (teiaPhaseEnd L u) p.1 p.2) :=
    Finset.sum_le_sum fun p hp =>
      pair_four_sum_bound A hm hL (Finset.mem_filter.mp hp).2
  have hlhs_pairs :
      ∑ p ∈ orderedPairs L, 2 ^ Fintype.card α * (4 * invBit (A.project m) L p.1 p.2 + 6) =
        2 ^ Fintype.card α *
          (4 * inversions (A.project m) L + 3 * (Fintype.card α * (Fintype.card α - 1))) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_invBit_orderedPairs hL hm_arr hL, Finset.sum_const, smul_eq_mul,
      show (orderedPairs L).card * 6 = 3 * (2 * (orderedPairs L).card) by ring,
      card_orderedPairs hL]
  rw [hlhs_pairs] at hpairs
  have hcomb :
      2 ^ Fintype.card α *
          (4 * inversions (A.project m) L + 3 * (Fintype.card α * (Fintype.card α - 1)) +
            8 * Fintype.card α) ≤
        4 * (2 * Fintype.card α * 2 ^ Fintype.card α) +
          ∑ p ∈ orderedPairs L,
            4 * ∑ u : α → Bool,
              (pairCostFrom A p.1 p.2 m (teiaPhaseReqs L u) +
                invBit (A.project (A.runMem m (teiaPhaseReqs L u)))
                  (teiaPhaseEnd L u) p.1 p.2) := by
    linarith
  refine le_trans ?_ hcomb
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · simp [h0]
  · have harith : 3 * (Fintype.card α * (Fintype.card α - 1)) + 8 * Fintype.card α =
        Fintype.card α * (3 * Fintype.card α + 5) := by
      have : 3 * (Fintype.card α - 1) + 8 = 3 * Fintype.card α + 5 := by omega
      calc 3 * (Fintype.card α * (Fintype.card α - 1)) + 8 * Fintype.card α
          = Fintype.card α * (3 * (Fintype.card α - 1) + 8) := by ring
        _ = Fintype.card α * (3 * Fintype.card α + 5) := by rw [this]
    rw [add_assoc, harith]

/-! #### Multi-phase Teia sums and Yao compilation -/

private theorem two_mul_sum_teiaSchedule_cost {s₀ : List α} (hs₀ : IsArrangement s₀) (K : ℕ) :
    2 * ∑ us : Fin K → α → Bool,
        (problem α).scheduleCost s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us) =
      2 ^ (K * Fintype.card α) * (K * Fintype.card α * (Fintype.card α + 3)) := by
  induction K generalizing s₀ with
  | zero =>
    change 2 * ∑ _ : Fin 0 → α → Bool, 0 =
      2 ^ (0 * Fintype.card α) * (0 * Fintype.card α * (Fintype.card α + 3))
    simp only [Finset.sum_const_zero, mul_zero, zero_mul]
  | succ K ih =>
    have hsplit :
        ∑ us : Fin (K + 1) → α → Bool,
            (problem α).scheduleCost s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us) =
          ∑ u : α → Bool, ∑ rest : Fin K → α → Bool,
            ((problem α).scheduleCost s₀ (teiaPhaseReqs s₀ u) (teiaPhaseSchedule s₀ u) +
              (problem α).scheduleCost (teiaPhaseEnd s₀ u) (teiaReqs (teiaPhaseEnd s₀ u) rest)
                (teiaSchedule (teiaPhaseEnd s₀ u) rest)) := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv fun _ => α → Bool).symm _ _ fun us => ?_
      obtain ⟨hv1, hfin1⟩ := validSchedule_teiaFold (us 0) hs₀ s₀
      have hlen1 : (teiaPhaseSchedule s₀ (us 0)).length = (teiaPhaseReqs s₀ (us 0)).length :=
        hv1.length_eq
      have hfin1' : (problem α).finalState s₀ (teiaPhaseSchedule s₀ (us 0)) =
          teiaPhaseEnd s₀ (us 0) := hfin1.trans (teiaFold_fst (us 0) s₀ s₀)
      simp only [Fin.consEquiv_symm_apply, teiaReqs, teiaSchedule]
      rw [(problem α).scheduleCost_append hlen1, hfin1']
    rw [hsplit]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
    rw [mul_add]
    have h1 : 2 * ∑ u : α → Bool,
        Fintype.card (Fin K → α → Bool) •
          (problem α).scheduleCost s₀ (teiaPhaseReqs s₀ u) (teiaPhaseSchedule s₀ u) =
        2 ^ ((K + 1) * Fintype.card α) * (Fintype.card α * (Fintype.card α + 3)) := by
      simp_rw [smul_eq_mul, card_fin_bool_fun]
      rw [← Finset.mul_sum, mul_left_comm, two_mul_sum_teiaPhaseSchedule_cost hs₀,
        ← mul_assoc, ← pow_add, show K * Fintype.card α + Fintype.card α =
          (K + 1) * Fintype.card α by ring]
    have h2 : 2 * ∑ u : α → Bool, ∑ rest : Fin K → α → Bool,
        (problem α).scheduleCost (teiaPhaseEnd s₀ u) (teiaReqs (teiaPhaseEnd s₀ u) rest)
          (teiaSchedule (teiaPhaseEnd s₀ u) rest) =
        2 ^ ((K + 1) * Fintype.card α) * (K * Fintype.card α * (Fintype.card α + 3)) := by
      rw [Finset.mul_sum]
      have hu : ∀ u : α → Bool,
          2 * ∑ rest : Fin K → α → Bool,
            (problem α).scheduleCost (teiaPhaseEnd s₀ u) (teiaReqs (teiaPhaseEnd s₀ u) rest)
              (teiaSchedule (teiaPhaseEnd s₀ u) rest) =
          2 ^ (K * Fintype.card α) * (K * Fintype.card α * (Fintype.card α + 3)) := fun u =>
        ih (isArrangement_teiaPhaseEnd_aux u hs₀ s₀)
      rw [Finset.sum_congr rfl fun u _ => hu u, Finset.sum_const, Finset.card_univ, card_bool_fun,
        smul_eq_mul, ← mul_assoc, ← pow_add,
        show Fintype.card α + K * Fintype.card α = (K + 1) * Fintype.card α by ring]
    rw [h1, h2]
    ring

private theorem teia_multiphase_lower_bound (A : DetStrategy (problem α)) {m : A.Mem}
    (hm : A.ValidMem m) {s₀ : List α} (hs₀ : IsArrangement s₀) (K : ℕ) :
    2 ^ (K * Fintype.card α) * (4 * inversions (A.project m) s₀ +
        K * Fintype.card α * (3 * Fintype.card α + 5)) ≤
      4 * ∑ us : Fin K → α → Bool,
        (A.costFrom m (teiaReqs s₀ us) +
          inversions (A.project (A.runMem m (teiaReqs s₀ us)))
            ((problem α).finalState s₀ (teiaSchedule s₀ us))) := by
  induction K generalizing m s₀ with
  | zero =>
    simp only [Nat.zero_mul, pow_zero, one_mul, add_zero, teiaReqs, teiaSchedule,
      Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
    change 4 * inversions (A.project m) s₀ ≤ 4 * (0 + inversions (A.project m) s₀)
    omega
  | succ K ih =>
    have hsplit :
        ∑ us : Fin (K + 1) → α → Bool,
            (A.costFrom m (teiaReqs s₀ us) +
              inversions (A.project (A.runMem m (teiaReqs s₀ us)))
                ((problem α).finalState s₀ (teiaSchedule s₀ us))) =
          ∑ u : α → Bool, ∑ rest : Fin K → α → Bool,
            (A.costFrom m (teiaPhaseReqs s₀ u) +
              (A.costFrom (A.runMem m (teiaPhaseReqs s₀ u)) (teiaReqs (teiaPhaseEnd s₀ u) rest) +
                inversions (A.project (A.runMem (A.runMem m (teiaPhaseReqs s₀ u))
                    (teiaReqs (teiaPhaseEnd s₀ u) rest)))
                  ((problem α).finalState (teiaPhaseEnd s₀ u)
                    (teiaSchedule (teiaPhaseEnd s₀ u) rest)))) := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv fun _ => α → Bool).symm _ _ fun us => ?_
      obtain ⟨_, hfin1⟩ := validSchedule_teiaFold (us 0) hs₀ s₀
      have hfin1' : (problem α).finalState s₀ (teiaPhaseSchedule s₀ (us 0)) =
          teiaPhaseEnd s₀ (us 0) := hfin1.trans (teiaFold_fst (us 0) s₀ s₀)
      simp only [Fin.consEquiv_symm_apply, teiaReqs, teiaSchedule]
      rw [detStrategy_costFrom_append, detStrategy_runMem_append, Problem.finalState_append,
        hfin1', add_assoc]
    rw [hsplit]
    have hstep_ih : ∀ u : α → Bool,
        2 ^ (K * Fintype.card α) *
            (4 * (A.costFrom m (teiaPhaseReqs s₀ u) +
                inversions (A.project (A.runMem m (teiaPhaseReqs s₀ u))) (teiaPhaseEnd s₀ u)) +
              K * Fintype.card α * (3 * Fintype.card α + 5)) ≤
          4 * ∑ rest : Fin K → α → Bool,
            (A.costFrom m (teiaPhaseReqs s₀ u) +
              (A.costFrom (A.runMem m (teiaPhaseReqs s₀ u)) (teiaReqs (teiaPhaseEnd s₀ u) rest) +
                inversions (A.project (A.runMem (A.runMem m (teiaPhaseReqs s₀ u))
                    (teiaReqs (teiaPhaseEnd s₀ u) rest)))
                  ((problem α).finalState (teiaPhaseEnd s₀ u)
                    (teiaSchedule (teiaPhaseEnd s₀ u) rest)))) := fun u => by
      have hend : IsArrangement (teiaPhaseEnd s₀ u) := isArrangement_teiaPhaseEnd_aux u hs₀ s₀
      have hih := ih (A.validMem_runMem hm (teiaPhaseReqs s₀ u)) hend
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_fin_bool_fun,
        smul_eq_mul, mul_add]
      have hcomm : 4 * (2 ^ (K * Fintype.card α) * A.costFrom m (teiaPhaseReqs s₀ u)) =
          2 ^ (K * Fintype.card α) * (4 * A.costFrom m (teiaPhaseReqs s₀ u)) := by ring
      rw [mul_add, mul_add] at hih ⊢
      linarith
    have hsum_ih := Finset.sum_le_sum fun u (_ : u ∈ univ) => hstep_ih u
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, card_bool_fun, smul_eq_mul] at hsum_ih
    have hphase := teiaPhase_amortized_lower_bound A hm hs₀
    have hmul_phase := Nat.mul_le_mul_left (2 ^ (K * Fintype.card α)) hphase
    have hpow : 2 ^ (K * Fintype.card α) * 2 ^ Fintype.card α = 2 ^ ((K + 1) * Fintype.card α) := by
      rw [← pow_add]; congr 1; ring
    have hlhs :
        2 ^ ((K + 1) * Fintype.card α) * (4 * inversions (A.project m) s₀ +
            (K + 1) * Fintype.card α * (3 * Fintype.card α + 5)) =
          2 ^ (K * Fintype.card α) * (2 ^ Fintype.card α * (4 * inversions (A.project m) s₀ +
              Fintype.card α * (3 * Fintype.card α + 5))) +
            2 ^ (K * Fintype.card α) *
              (2 ^ Fintype.card α * (K * Fintype.card α * (3 * Fintype.card α + 5))) := by
      rw [← mul_assoc (2 ^ (K * Fintype.card α)), ← mul_assoc (2 ^ (K * Fintype.card α)), hpow]
      ring
    rw [hlhs]
    have hstep2 := Nat.add_le_add_right hmul_phase
      (2 ^ (K * Fintype.card α) *
        (2 ^ Fintype.card α * (K * Fintype.card α * (3 * Fintype.card α + 5))))
    have hstep2' :
        2 ^ (K * Fintype.card α) *
            (2 ^ Fintype.card α * (4 * inversions (A.project m) s₀ +
                Fintype.card α * (3 * Fintype.card α + 5))) +
          2 ^ (K * Fintype.card α) *
            (2 ^ Fintype.card α * (K * Fintype.card α * (3 * Fintype.card α + 5))) ≤
          2 ^ (K * Fintype.card α) *
            (4 * ∑ u : α → Bool,
                (A.costFrom m (teiaPhaseReqs s₀ u) +
                  inversions (A.project (A.runMem m (teiaPhaseReqs s₀ u))) (teiaPhaseEnd s₀ u)) +
              2 ^ Fintype.card α * (K * Fintype.card α * (3 * Fintype.card α + 5))) := by
      rw [mul_add (2 ^ (K * Fintype.card α))]; exact hstep2
    exact hstep2'.trans hsum_ih

private theorem teia_yao_family (hα : 1 ≤ Fintype.card α) {s₀ : List α} (hs₀ : IsArrangement s₀)
    {c : ℝ≥0∞}
    (hc : c < ((3 * Fintype.card α + 5 : ℕ) : ℝ≥0∞) / ((2 * (Fintype.card α + 3) : ℕ) : ℝ≥0∞)) :
    ∃ p q : ℕ, 0 < q ∧ c < (p : ℝ≥0∞) / (q : ℝ≥0∞) ∧
      ∀ N : ℕ, ∃ (ι : Type) (_ : Fintype ι) (ν : PMF ι)
        (reqs : ι → List α) (states : ι → List (List α)),
        (∀ i, (problem α).ValidSchedule s₀ (reqs i) (states i)) ∧
        (N : ℝ≥0∞) ≤ ∑ i, ν i * ((problem α).scheduleCost s₀ (reqs i) (states i) : ℝ≥0∞) ∧
        ∀ A : DetStrategy (problem α),
          (p : ℝ≥0∞) * ∑ i, ν i * ((problem α).scheduleCost s₀ (reqs i) (states i) : ℝ≥0∞) ≤
            (q : ℝ≥0∞) * ∑ i, ν i * (A.cost s₀ (reqs i) : ℝ≥0∞) := by
  set n := Fintype.card α
  have hq0 : ((2 * (n + 3) : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqtop : ((2 * (n + 3) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hc_mul : c * ((2 * (n + 3) : ℕ) : ℝ≥0∞) < ((3 * n + 5 : ℕ) : ℝ≥0∞) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hq0) (Or.inl hqtop)).mp hc
  set δ : ℝ≥0∞ := ((3 * n + 5 : ℕ) : ℝ≥0∞) - c * ((2 * (n + 3) : ℕ) : ℝ≥0∞)
  have hδ0 : δ ≠ 0 := (tsub_pos_of_lt hc_mul).ne'
  have hδtop : δ ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) tsub_le_self
  obtain ⟨M0, hM0⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top ENNReal.one_ne_top hδ0)
  set M := M0 + 1
  have hM_pos : 0 < M := Nat.succ_pos M0
  have hM_gt : (1 : ℝ≥0∞) < (M : ℝ≥0∞) * δ := by
    have h1 : (1 : ℝ≥0∞) < (M0 : ℝ≥0∞) * δ :=
      (ENNReal.div_lt_iff (Or.inl hδ0) (Or.inl hδtop)).mp hM0
    exact h1.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ M0)) zero_le)
  set p := (3 * n + 5) * M - 1
  set q := 2 * (n + 3) * M
  have hq_pos : 0 < q := by positivity
  have hc_pq : c < (p : ℝ≥0∞) / (q : ℝ≥0∞) := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (Nat.cast_ne_zero.mpr hq_pos.ne'))
      (Or.inl (ENNReal.natCast_ne_top q))]
    have hsplit : ((3 * n + 5 : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) =
        c * ((2 * (n + 3) : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) + (M : ℝ≥0∞) * δ := by
      rw [mul_comm (M : ℝ≥0∞) δ, ← add_mul, add_tsub_cancel_of_le hc_mul.le]
    have h1le : 1 ≤ (3 * n + 5) * M := by nlinarith
    have hp_add : (p : ℝ≥0∞) + 1 = ((3 * n + 5 : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) := by
      have : p + 1 = (3 * n + 5) * M := Nat.sub_add_cancel h1le
      exact_mod_cast this
    have hq_cast : (q : ℝ≥0∞) = ((2 * (n + 3) : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) := by
      exact_mod_cast (rfl : q = 2 * (n + 3) * M)
    have hlt_add : c * (q : ℝ≥0∞) + 1 < (p : ℝ≥0∞) + 1 := by
      rw [hp_add, hsplit, hq_cast, ← mul_assoc]
      exact ENNReal.add_lt_add_left
        (ENNReal.mul_ne_top (ne_top_of_lt (hc_mul.trans_le le_top)) (ENNReal.natCast_ne_top M))
        hM_gt
    exact lt_of_add_lt_add_right hlt_add
  refine ⟨p, q, hq_pos, hc_pq, fun N => ?_⟩
  set K := N + 2 * M * n
  refine ⟨Fin K → α → Bool, inferInstance, PMF.uniformOfFintype (Fin K → α → Bool),
    teiaReqs s₀, teiaSchedule s₀, fun us => validSchedule_teiaSchedule hs₀ us, ?_, ?_⟩
  · have h2pow : ((2 ^ (K * n) : ℕ) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
    have h2top : ((2 ^ (K * n) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hopt := two_mul_sum_teiaSchedule_cost hs₀ K
    have hge : 2 * N * 2 ^ (K * n) ≤
        2 * ∑ us : Fin K → α → Bool,
          (problem α).scheduleCost s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us) := by
      rw [hopt]
      have h2N : 2 * N ≤ K * n * (n + 3) := by
        have hKN : N ≤ K := Nat.le_add_right N (2 * M * n)
        have h4 : 2 ≤ n * (n + 3) := by
          have hn1 : 1 ≤ n := hα
          nlinarith
        calc 2 * N ≤ 2 * K := Nat.mul_le_mul_left 2 hKN
          _ ≤ (n * (n + 3)) * K := Nat.mul_le_mul_right K h4
          _ = K * n * (n + 3) := by ring
      calc 2 * N * 2 ^ (K * n) = 2 ^ (K * n) * (2 * N) := mul_comm _ _
        _ ≤ 2 ^ (K * n) * (K * n * (n + 3)) := Nat.mul_le_mul_left _ h2N
    have hge' : N * 2 ^ (K * n) ≤
        ∑ us : Fin K → α → Bool,
          (problem α).scheduleCost s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us) := by
      have h2mul : 2 * (N * 2 ^ (K * n)) ≤
          2 * ∑ us : Fin K → α → Bool,
            (problem α).scheduleCost s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us) := by
        simpa only [mul_assoc] using hge
      omega
    simp_rw [PMF.uniformOfFintype_apply, card_fin_bool_fun]
    rw [← Finset.mul_sum, ← Nat.cast_sum]
    have hcast : ((N * 2 ^ (K * n) : ℕ) : ℝ≥0∞) ≤
        ((∑ us : Fin K → α → Bool,
          (problem α).scheduleCost s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us) : ℕ) : ℝ≥0∞) :=
      Nat.cast_le.mpr hge'
    have hmul := mul_le_mul_of_nonneg_left (a := ((2 ^ (K * n) : ℕ) : ℝ≥0∞)⁻¹) hcast zero_le
    rw [Nat.cast_mul, mul_comm (N : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel h2pow h2top,
      one_mul] at hmul
    exact hmul
  · intro A
    simp_rw [PMF.uniformOfFintype_apply, card_fin_bool_fun]
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm (p : ℝ≥0∞), mul_left_comm (q : ℝ≥0∞)]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_mul, ← Nat.cast_mul]
    refine Nat.cast_le.mpr ?_
    have hopt := two_mul_sum_teiaSchedule_cost hs₀ K
    have hdet := teia_multiphase_lower_bound A (A.valid_init hs₀).1 hs₀ K
    rw [(A.valid_init hs₀).2, inversions_self, mul_zero, zero_add] at hdet
    have hinv_ub : ∀ us : Fin K → α → Bool,
        2 * inversions (A.project (A.runMem (A.init s₀) (teiaReqs s₀ us)))
            ((problem α).finalState s₀ (teiaSchedule s₀ us)) ≤ n * (n - 1) := fun _ =>
      two_mul_inversions_le _ _
    have hsum_inv :
        4 * ∑ us : Fin K → α → Bool,
            inversions (A.project (A.runMem (A.init s₀) (teiaReqs s₀ us)))
              ((problem α).finalState s₀ (teiaSchedule s₀ us)) ≤
          2 * n * (n - 1) * 2 ^ (K * n) := by
      have h1 : 2 * ∑ us : Fin K → α → Bool,
          inversions (A.project (A.runMem (A.init s₀) (teiaReqs s₀ us)))
            ((problem α).finalState s₀ (teiaSchedule s₀ us)) ≤
          ∑ _ : Fin K → α → Bool, (n * (n - 1)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun us _ => hinv_ub us
      rw [Finset.sum_const, Finset.card_univ, card_fin_bool_fun, smul_eq_mul] at h1
      linarith
    have hcost_eq : ∀ us : Fin K → α → Bool,
        A.cost s₀ (teiaReqs s₀ us) = A.costFrom (A.init s₀) (teiaReqs s₀ us) := fun us =>
      A.cost_eq_costFrom hs₀ (teiaReqs s₀ us)
    simp_rw [hcost_eq]
    rw [Finset.sum_add_distrib, mul_add] at hdet
    have hA_lb :
        2 ^ (K * n) * (K * n * (3 * n + 5)) ≤
          4 * ∑ us : Fin K → α → Bool, A.costFrom (A.init s₀) (teiaReqs s₀ us) +
            2 * n * (n - 1) * 2 ^ (K * n) := by linarith
    have hpq_gap : 2 * p * (n + 3) + 2 * (n + 3) = q * (3 * n + 5) := by
      have h1le : 1 ≤ (3 * n + 5) * M := by nlinarith
      dsimp only [p, q]
      zify [h1le]
      ring
    have hK_big : 2 * q * n * (n - 1) ≤ K * n * (2 * (n + 3)) := by
      have hn1 : n - 1 ≤ n := Nat.sub_le n 1
      have hKM : 2 * M * n ≤ K := Nat.le_add_left _ _
      calc 2 * q * n * (n - 1) = (2 * M * n) * (n - 1) * (2 * (n + 3)) := by dsimp only [q]; ring
        _ ≤ K * n * (2 * (n + 3)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hKM hn1)
    have hfinal :
        4 * (p * ∑ us : Fin K → α → Bool,
            (problem α).scheduleCost s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us)) ≤
          4 * (q * ∑ us : Fin K → α → Bool, A.costFrom (A.init s₀) (teiaReqs s₀ us)) := by
      have hL1 : 4 * (p * ∑ us : Fin K → α → Bool,
          (problem α).scheduleCost s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us)) =
          2 ^ (K * n) * (K * n * (2 * p * (n + 3))) := by
        calc 4 * (p * ∑ us : Fin K → α → Bool,
                (problem α).scheduleCost s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us))
            = 2 * p * (2 * ∑ us : Fin K → α → Bool,
                (problem α).scheduleCost s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us)) := by ring
          _ = 2 * p * (2 ^ (K * n) * (K * n * (n + 3))) := by rw [hopt]
          _ = 2 ^ (K * n) * (K * n * (2 * p * (n + 3))) := by ring
      have hR1 :
          2 ^ (K * n) * (K * n * (q * (3 * n + 5))) ≤
            4 * (q * ∑ us : Fin K → α → Bool, A.costFrom (A.init s₀) (teiaReqs s₀ us)) +
              2 ^ (K * n) * (2 * q * n * (n - 1)) := by
        have hqmul := Nat.mul_le_mul_left q hA_lb
        linarith
      have hmid :
          2 ^ (K * n) * (K * n * (2 * p * (n + 3))) + 2 ^ (K * n) * (2 * q * n * (n - 1)) ≤
            2 ^ (K * n) * (K * n * (q * (3 * n + 5))) := by
        rw [← mul_add, ← hpq_gap]
        refine Nat.mul_le_mul_left _ ?_
        have : K * n * (2 * p * (n + 3) + 2 * (n + 3)) =
            K * n * (2 * p * (n + 3)) + K * n * (2 * (n + 3)) := by ring
        rw [this]
        exact Nat.add_le_add_left hK_big _
      rw [hL1]
      omega
    omega

/-- **Teia finite-`n` randomized lower bound (mixed strategies)**. -/
theorem not_isCompetitive_rand_of_lt_teia (hα : 1 ≤ Fintype.card α)
    (μ : RandStrategy (problem α)) {c b : ℝ≥0∞}
    (hc : c < ((3 * Fintype.card α + 5 : ℕ) : ℝ≥0∞) / ((2 * (Fintype.card α + 3) : ℕ) : ℝ≥0∞))
    (hb : b ≠ ⊤) : ¬ RandStrategy.IsCompetitive μ c b := by
  intro hcomp
  obtain ⟨p, q, hq, hcpq, hadv⟩ := teia_yao_family hα isArrangement_univ_toList hc
  exact not_isCompetitiveFrom_rand_of_yao hq hadv μ hcpq hb (hcomp _ isArrangement_univ_toList)

/-- **Teia finite-`n` randomized lower bound (behavioural strategies)**. -/
theorem not_isCompetitive_behavioral_of_lt_teia (hα : 1 ≤ Fintype.card α)
    (B : BehavioralStrategy (problem α)) {c b : ℝ≥0∞}
    (hc : c < ((3 * Fintype.card α + 5 : ℕ) : ℝ≥0∞) / ((2 * (Fintype.card α + 3) : ℕ) : ℝ≥0∞))
    (hb : b ≠ ⊤) : ¬ B.IsCompetitive c b := by
  intro hcomp
  obtain ⟨p, q, hq, hcpq, hadv⟩ := teia_yao_family hα isArrangement_univ_toList hc
  exact not_isCompetitiveFrom_behavioral_of_yao isArrangement_univ_toList hq hadv B hcpq hb
    (hcomp _ isArrangement_univ_toList)

/-- **Teia asymptotic `3 / 2` randomized list-update barrier** (all `c < 3 / 2`, `b ≠ ⊤`). -/
theorem exists_card_not_isCompetitive_of_lt_three_halves {c : ℝ≥0∞} (hc : c < 3 / 2) :
    ∃ n₀ : ℕ, ∀ (β : Type) [Fintype β] [DecidableEq β], n₀ ≤ Fintype.card β →
      (∀ (μ : RandStrategy (problem β)) {b : ℝ≥0∞}, b ≠ ⊤ → ¬ RandStrategy.IsCompetitive μ c b) ∧
      (∀ (B : BehavioralStrategy (problem β)) {b : ℝ≥0∞}, b ≠ ⊤ → ¬ B.IsCompetitive c b) := by
  have hc2 : c * 2 < 3 :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)).mp hc
  set δ : ℝ≥0∞ := 3 - c * 2
  have hδ0 : δ ≠ 0 := (tsub_pos_of_lt hc2).ne'
  have hδtop : δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top tsub_le_self
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt
    (ENNReal.div_ne_top ENNReal.ofNat_ne_top hδ0 : (4 : ℝ≥0∞) / δ ≠ ⊤)
  refine ⟨m + 1, fun β _ _ hβ => ?_⟩
  have hn1 : 1 ≤ Fintype.card β := by omega
  have hlt :
      c < ((3 * Fintype.card β + 5 : ℕ) : ℝ≥0∞) /
        ((2 * (Fintype.card β + 3) : ℕ) : ℝ≥0∞) := by
    have hq0 : ((2 * (Fintype.card β + 3) : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqtop : ((2 * (Fintype.card β + 3) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hq0) (Or.inl hqtop)]
    have h4lt : (4 : ℝ≥0∞) < ((Fintype.card β : ℕ) : ℝ≥0∞) * δ := by
      have h1 : (4 : ℝ≥0∞) < (m : ℝ≥0∞) * δ :=
        (ENNReal.div_lt_iff (Or.inl hδ0) (Or.inl hδtop)).mp hm
      exact h1.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le)
    have hsplit : ((3 * Fintype.card β + 5 : ℕ) : ℝ≥0∞) =
        c * 2 * (Fintype.card β : ℝ≥0∞) + (Fintype.card β : ℝ≥0∞) * δ + 5 := by
      have h3 : (3 : ℝ≥0∞) * (Fintype.card β : ℝ≥0∞) =
          c * 2 * (Fintype.card β : ℝ≥0∞) + (Fintype.card β : ℝ≥0∞) * δ := by
        rw [mul_comm (Fintype.card β : ℝ≥0∞) δ, ← add_mul, add_tsub_cancel_of_le hc2.le]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h3]
    have hlhs : c * ((2 * (Fintype.card β + 3) : ℕ) : ℝ≥0∞) =
        c * 2 * (Fintype.card β : ℝ≥0∞) + 3 * (c * 2) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]; ring
    have h3c2 : 3 * (c * 2) < 9 := by
      calc 3 * (c * 2) = (c * 2) * 3 := mul_comm _ _
        _ < 3 * 3 := ENNReal.mul_lt_mul_left (by norm_num) ENNReal.ofNat_ne_top hc2
        _ = 9 := by norm_num
    have htail : 3 * (c * 2) < (Fintype.card β : ℝ≥0∞) * δ + 5 := by
      calc 3 * (c * 2) < 9 := h3c2
        _ = 4 + 5 := by norm_num
        _ < (Fintype.card β : ℝ≥0∞) * δ + 5 :=
            ENNReal.add_lt_add_right ENNReal.ofNat_ne_top h4lt
    rw [hlhs, hsplit, add_assoc]
    exact ENNReal.add_lt_add_left
      (ENNReal.mul_ne_top (ne_top_of_lt (hc2.trans_le le_top)) (ENNReal.natCast_ne_top _)) htail
  exact ⟨fun μ _ hb => not_isCompetitive_rand_of_lt_teia hn1 μ hlt hb,
    fun B _ hb => not_isCompetitive_behavioral_of_lt_teia hn1 B hlt hb⟩

end Teia

/-! ### 3. Sleator–Tarjan `Transpose` `Ω(n)` non-competitiveness -/

section Transpose

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Swap `r` with its immediate predecessor in `l`. -/
@[expose] def transpose : α → List α → List α
  | _, [] => []
  | _, [a] => [a]
  | r, a :: b :: xs => if b = r then b :: a :: xs else a :: transpose r (b :: xs)

omit [Fintype α] in
private theorem perm_transpose (r : α) (l : List α) : (transpose r l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl []
  | cons a t ih =>
    cases t with
    | nil => exact List.Perm.refl [a]
    | cons b xs =>
      simp only [transpose]
      split_ifs
      · exact List.Perm.swap a b xs
      · exact List.Perm.cons a ih

omit [Fintype α] in
private theorem isArrangement_transpose {l : List α} (hl : IsArrangement l) (r : α) :
    IsArrangement (transpose r l) :=
  ⟨(perm_transpose r l).nodup_iff.mpr hl.1, fun x => (perm_transpose r l).mem_iff.mpr (hl.2 x)⟩

/-- Deterministic `Transpose` online list-update strategy (Sleator and Tarjan, 1985). -/
@[expose] def transposeStrategy (α : Type) [Fintype α] [DecidableEq α] :
    DetStrategy (problem α) where
  Mem := List α
  ValidMem := IsArrangement
  project := id
  init := id
  step l r := transpose r l
  valid_init hs₀ := ⟨hs₀, rfl⟩
  valid_step {l} r hm := by
    have hperm : (transpose r l).Perm l := by
      clear hm
      induction l with
      | nil => exact List.Perm.refl []
      | cons a t ih =>
        cases t with
        | nil => exact List.Perm.refl [a]
        | cons b xs =>
          simp only [transpose]
          split_ifs
          · exact List.Perm.swap a b xs
          · exact List.Perm.cons a ih
    have hnext : IsArrangement (transpose r l) :=
      ⟨hperm.nodup_iff.mpr hm.1, fun x => hperm.mem_iff.mpr (hm.2 x)⟩
    exact ⟨hnext, hm, hnext⟩

omit [Fintype α] in
private theorem transpose_append_two (pre : List α) (x y : α) (hy : y ∉ pre) (hxy : x ≠ y) :
    transpose y (pre ++ [x, y]) = pre ++ [y, x] := by
  induction pre with
  | nil => simp only [List.nil_append, transpose, ↓reduceIte]
  | cons a t ih =>
    have hyt : y ∉ t := fun h => hy (List.mem_cons_of_mem a h)
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append, transpose, hxy, ↓reduceIte]
    | cons b t' =>
      have hyb : y ≠ b := fun h => hyt (h ▸ List.mem_cons_self)
      simp only [List.cons_append, transpose, hyb.symm, ↓reduceIte]
      exact congrArg (a :: ·) (ih hyt)

omit [Fintype α] [DecidableEq α] in
private theorem nodup_append_two {pre : List α} {x y : α} (hnd : (pre ++ [x, y]).Nodup) :
    x ≠ y ∧ x ∉ pre ∧ y ∉ pre := by
  refine ⟨?_, fun h => (List.nodup_append.mp hnd).2.2 x h x List.mem_cons_self rfl,
    fun h => (List.nodup_append.mp hnd).2.2 y h y
      (List.mem_cons_of_mem x List.mem_cons_self) rfl⟩
  have h1 := (List.nodup_append.mp hnd).2.1
  simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at h1
  exact h1.1

omit [Fintype α] in
private theorem idxOf_append_two {pre : List α} {u v : α}
    (harr : IsArrangement (pre ++ [u, v])) (z : α) :
    (pre ++ [u, v]).idxOf z =
      if z ∈ pre then pre.idxOf z else if z = u then pre.length else pre.length + 1 := by
  have huv : u ≠ v := (nodup_append_two harr.1).1
  by_cases hz : z ∈ pre
  · rw [ite_eq_left hz, List.idxOf_append_of_mem hz]
  · rw [ite_eq_right hz, List.idxOf_append_of_notMem hz]
    by_cases hzu : z = u
    · subst hzu; simp only [↓reduceIte, List.idxOf_cons_self, add_zero]
    · have hzv : z = v := by
        rcases List.mem_append.mp (harr.2 z) with h1 | h2
        · exact absurd h1 hz
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact absurd rfl hzu
          · exact List.mem_singleton.mp h3
      subst hzv
      simp only [hzu, ↓reduceIte, List.idxOf_cons_ne _ huv, List.idxOf_cons_self]

private theorem inversions_swap_tail {pre : List α} {x y : α}
    (harr : IsArrangement (pre ++ [x, y])) :
    inversions (pre ++ [x, y]) (pre ++ [y, x]) = 1 := by
  obtain ⟨hxy, hx, hy⟩ := nodup_append_two harr.1
  have harr' : IsArrangement (pre ++ [y, x]) := by
    rw [← transpose_append_two pre x y hy hxy]
    exact isArrangement_transpose harr y
  have hset : inversionSet (pre ++ [x, y]) (pre ++ [y, x]) = {(x, y)} := by
    ext ⟨a, b⟩
    simp only [mem_inversionSet, Finset.mem_singleton, Prod.mk.injEq]
    rw [idxOf_append_two harr a, idxOf_append_two harr b,
      idxOf_append_two harr' a, idxOf_append_two harr' b]
    constructor
    · intro ⟨h1, h2⟩
      by_cases ha : a ∈ pre <;> by_cases hb : b ∈ pre
      · simp only [ha, hb, ↓reduceIte] at h1 h2; omega
      · have hlt : pre.idxOf a < pre.length := List.idxOf_lt_length_of_mem ha
        simp only [ha, hb, ↓reduceIte] at h1 h2
        split_ifs at h2 <;> omega
      · have hlt : pre.idxOf b < pre.length := List.idxOf_lt_length_of_mem hb
        simp only [ha, hb, ↓reduceIte] at h1 h2
        split_ifs at h1 <;> omega
      · simp only [ha, hb, ↓reduceIte] at h1 h2
        have hmem_xy (z : α) (hz : z ∉ pre) : z = x ∨ z = y := by
          rcases List.mem_append.mp (harr.2 z) with h' | h'
          · exact absurd h' hz
          · rcases List.mem_cons.mp h' with rfl | h''
            · exact Or.inl rfl
            · exact Or.inr (List.mem_singleton.mp h'')
        rcases hmem_xy a ha with rfl | rfl <;> rcases hmem_xy b hb with rfl | rfl <;>
          simp only [hxy, hxy.symm, ↓reduceIte] at h1 h2
        all_goals first | exact ⟨rfl, rfl⟩ | omega
    · rintro ⟨rfl, rfl⟩
      simp only [hx, hy, ↓reduceIte, hxy, hxy.symm]; omega
  rw [inversions, hset, Finset.card_singleton]

private def altReqs (y x : α) : ℕ → List α
  | 0 => []
  | k + 1 => y :: x :: altReqs y x k

private theorem transposeStrategy_cost_alt {pre : List α} {x y : α}
    (harr : IsArrangement (pre ++ [x, y])) (k : ℕ) :
    (transposeStrategy α).costFrom (pre ++ [x, y]) (altReqs y x k) = 2 * k * Fintype.card α := by
  obtain ⟨hxy, hx, hy⟩ := nodup_append_two harr.1
  have hlen : pre.length + 2 = Fintype.card α := by
    simpa only [List.length_append, List.length_cons, List.length_nil] using harr.length_eq
  have harr' : IsArrangement (pre ++ [y, x]) := by
    rw [← transpose_append_two pre x y hy hxy]
    exact isArrangement_transpose harr y
  induction k with
  | zero =>
    change 0 = 2 * 0 * Fintype.card α
    simp only [mul_zero, zero_mul]
  | succ k ih =>
    change stepCost (pre ++ [x, y]) y (transpose y (pre ++ [x, y])) +
        (stepCost (transpose y (pre ++ [x, y])) x (transpose x (transpose y (pre ++ [x, y]))) +
          (transposeStrategy α).costFrom (transpose x (transpose y (pre ++ [x, y])))
            (altReqs y x k)) = _
    rw [transpose_append_two pre x y hy hxy, transpose_append_two pre y x hx hxy.symm, ih]
    have hstep1 : stepCost (pre ++ [x, y]) y (pre ++ [y, x]) = Fintype.card α := by
      rw [stepCost, inversions_swap_tail harr, List.idxOf_append_of_notMem hy,
        List.idxOf_cons_self]
      omega
    have hstep2 : stepCost (pre ++ [y, x]) x (pre ++ [x, y]) = Fintype.card α := by
      rw [stepCost, inversions_swap_tail harr', List.idxOf_append_of_notMem hx,
        List.idxOf_cons_self]
      omega
    rw [hstep1, hstep2]
    ring

/-- **Sleator–Tarjan (1985) non-competitiveness of `Transpose`** (`3 * c < 2 * n`). -/
theorem transposeStrategy_not_isCompetitive_of_lt (hα : 2 ≤ Fintype.card α) {c b : ℕ}
    (hc : 3 * c < 2 * Fintype.card α) : ¬ (transposeStrategy α).IsCompetitive c b := by
  intro hcomp
  let s₀ : List α := (Finset.univ : Finset α).toList
  have hs₀ : IsArrangement s₀ := isArrangement_univ_toList
  have hlen : 2 ≤ s₀.length := by rw [hs₀.length_eq]; exact hα
  obtain ⟨pre, x, y, hsplit⟩ : ∃ pre x y, s₀ = pre ++ [x, y] := by
    rcases hrev : s₀.reverse with _ | ⟨y, _ | ⟨x, rpre⟩⟩
    · have := congrArg List.length hrev; simp only [List.length_reverse, List.length_nil] at this
      omega
    · have := congrArg List.length hrev
      simp only [List.length_reverse, List.length_cons, List.length_nil] at this; omega
    · refine ⟨rpre.reverse, x, y, ?_⟩
      have := congrArg List.reverse hrev
      simpa only [List.reverse_reverse, List.reverse_cons, List.append_assoc,
        List.singleton_append] using this
  have harr : IsArrangement (pre ++ [x, y]) := hsplit ▸ hs₀
  have hperm : (y :: x :: pre).Perm (pre ++ [x, y]) := by
    have h1 : (y :: x :: pre).Perm (x :: y :: pre) := List.Perm.swap x y pre
    have h2 : (x :: y :: pre).Perm (pre ++ [x, y]) := by
      simpa only [List.cons_append, List.nil_append] using
        List.perm_append_comm (l₁ := [x, y]) (l₂ := pre)
    exact h1.trans h2
  have hτ : IsArrangement (y :: x :: pre) :=
    ⟨hperm.nodup_iff.mpr harr.1, fun z => hperm.mem_iff.mpr (harr.2 z)⟩
  have hxy : x ≠ y := (nodup_append_two harr.1).1
  set k := c * (Fintype.card α * (Fintype.card α - 1)) + b + 1
  set reqs := altReqs y x k
  have halg : (transposeStrategy α).cost s₀ reqs = 2 * k * Fintype.card α := by
    rw [(transposeStrategy α).cost_eq_costFrom hs₀, hsplit]
    exact transposeStrategy_cost_alt harr k
  have hopt_sum_aux : ∀ m : ℕ,
      ((altReqs y x m).map fun r => (y :: x :: pre).idxOf r + 1).sum = 3 * m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm =>
      simp only [altReqs, List.map_cons, List.sum_cons, List.idxOf_cons_self,
        List.idxOf_cons_ne _ hxy.symm, ihm]
      ring
  have hopt_sum : (reqs.map fun r => (y :: x :: pre).idxOf r + 1).sum = 3 * k := hopt_sum_aux k
  have hopt_le := scheduleCost_static_le s₀ (y :: x :: pre) reqs
  rw [hopt_sum] at hopt_le
  have hI := two_mul_inversions_le s₀ (y :: x :: pre)
  have hle := hcomp s₀ hs₀ reqs (List.replicate reqs.length (y :: x :: pre))
    (validSchedule_static hs₀ hτ reqs)
  rw [halg] at hle
  have h1 :
      2 * (c * (problem α).scheduleCost s₀ reqs (List.replicate reqs.length (y :: x :: pre)) + b) ≤
      c * (Fintype.card α * (Fintype.card α - 1)) + 6 * c * k + 2 * b := by
    have hmul := Nat.mul_le_mul_left (2 * c) hopt_le
    have hI' := Nat.mul_le_mul_left c hI
    linarith
  have h2 : 2 * (2 * k * Fintype.card α) = 4 * k * Fintype.card α := by ring
  have h3 : 6 * c * k + 2 * k ≤ 4 * k * Fintype.card α := by
    have hmul := Nat.mul_le_mul_right k (show 6 * c + 2 ≤ 4 * Fintype.card α by omega)
    have hexp : (6 * c + 2) * k = 6 * c * k + 2 * k := by ring
    linarith
  have hk_eq : k = c * (Fintype.card α * (Fintype.card α - 1)) + b + 1 := rfl
  have hle2 : 4 * k * Fintype.card α ≤
      2 * (c * (problem α).scheduleCost s₀ reqs
        (List.replicate reqs.length (y :: x :: pre)) + b) := by
    linarith [hle, h2]
  omega

end Transpose

end Cslib.DataStructure.ListUpdate
