/-
Copyright (c) 2026 Colin Wilkinson, Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Wilkinson, Alexey Cherepanov
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.CuttingPlanes.MonotoneReal
public import CslibFrontier.Logics.Propositional.Resolution.CliqueColoring
public import CslibFrontier.Logics.Propositional.SemanticDerivation
public import Mathlib.Order.WithBot
import CslibFrontier.Logics.Propositional.CuttingPlanes.CliqueColoring
import CslibFrontier.Logics.Propositional.CuttingPlanes.Interpolation
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Exponential Lower Bounds for Semantic Cutting Planes

Proves the **unconditional exponential line-count lower bound for semantic cutting planes** over
arbitrary unbounded-coefficient integer linear inequalities (`Cslib.Logic.PL.Ineq`) on Clique vs.
Coloring [FilmusHrubesLauria2016], [Pudlak1997], [Krajicek1997]:

1. **Monotone interpolation with arbitrary nonnegative shared coefficients**
   (`IsSemanticRefutation.exists_monRealDAG_optInt_of_support_le`): every canonical `k`-line
   semantic refutation of `ΓA(x, y)` and `ΓB(x, z)` by integer inequalities yields a separating
   `MonRealDAG m (WithBot ℤ)` with at most `k * max 1 (d - 1)` binary gates, if each left axiom
   has nonnegative shared coefficients supported on at most `d` coordinates. One may always take
   `d = m`. Each left axiom computes a weighted sum followed by a monotone unary filter. Each
   binary inference compiles to a supremum over the finite `Y`-support of its inequalities
   (`⊥` represents `-∞`). Neither `Y` nor `Z` needs to be finite.
2. **Unconditional exponential semantic lower bound
   (`two_pow_le_of_isSemanticRefutation_ineq_cliqueColoring`):** for every `t ≥ 1`, every canonical
   `k`-line semantic refutation of `(CNF.clique (rpN t) (rpK t)).toIneqs` and
   `(CNF.coloring (rpN t) (rpK t - 1)).toIneqs` over `Ineq` satisfies `2 ^ (2 * rpR t) ≤ k`, and no
   `PolynomiallyBounded` function of `edgeCount (rpN t)` bounds `k`
   (`not_exists_polynomiallyBounded_isSemanticRefutation_cliqueColoring`).
3. **Necessity of shared-variable monotonicity
   (`exists_isSemanticRefutation_not_exists_monRealDAG_of_nonmonotone`):** dropping `0 ≤ E.coeff`
   on a single unit-shared-support inequality admits a 3-line `IsSemanticRefutation` for which no
   monotone `MonRealDAG 1 V` over any `[Preorder V]` separates `ΓA` from `ΓB`.

## Main results

* `Cslib.Logic.PL.CuttingPlanes.IsSemanticRefutation.exists_monRealDAG_optInt_of_support_le`:
  monotone interpolation for arbitrary nonnegative shared coefficients, with a gate bound
  linear in the maximum shared support.
* `Cslib.Logic.PL.CuttingPlanes.IsSemanticRefutation.exists_monRealDAG_optInt_of_nonneg`:
  the bound in terms of the number of shared inputs alone.
* `Cslib.Logic.PL.CuttingPlanes.IsSemanticRefutation.exists_monRealDAG_optInt_of_unitSupport`:
  the specialization `D.binCount ≤ k` used for Clique–Coloring.
* `Cslib.Logic.PL.CuttingPlanes.two_pow_le_of_isSemanticRefutation_ineq_cliqueColoring`,
  `Cslib.Logic.PL.CuttingPlanes.not_exists_polynomiallyBounded_isSemanticRefutation_cliqueColoring`:
  exponential and superpolynomial semantic cutting planes lower bounds on Clique–Coloring
  [FilmusHrubesLauria2016], [Pudlak1997], [Krajicek1997].
* `Cslib.Logic.PL.CuttingPlanes.exists_isSemanticRefutation_not_exists_monRealDAG_of_nonmonotone`:
  tightness counterexample when shared-variable monotonicity is omitted.

## References

* [Y. Filmus, P. Hrubeš, and M. Lauria, *Semantic versus syntactic cutting
  planes*][FilmusHrubesLauria2016]
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
-/

namespace Cslib.Logic.PL.CuttingPlanes

open Cslib Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Clique Finset

/-! ### Tripartite LHS Decomposition and Finite-Support Projections -/

section Helpers

variable {m : ℕ} {Y Z : Type*}

private noncomputable def negLhsY (I : Ineq (Fin m ⊕ (Y ⊕ Z))) (q : Y → Bool) : ℤ :=
  -I.lhs (Sum.elim (fun _ => false) (Sum.elim q (fun _ => false)))

private noncomputable def negLhsXZ (I : Ineq (Fin m ⊕ (Y ⊕ Z)))
    (z : Fin m → Bool) (r : Z → Bool) : ℤ :=
  -I.lhs (Sum.elim z (Sum.elim (fun _ => false) r))

private theorem holds_iff_negLhs (I : Ineq (Fin m ⊕ (Y ⊕ Z)))
    (z : Fin m → Bool) (q : Y → Bool) (r : Z → Bool) :
    I.Holds (Sum.elim z (Sum.elim q r)) ↔ negLhsY I q + negLhsXZ I z r ≤ -I.bound := by
  have hsplit : I.lhs (Sum.elim z (Sum.elim q r)) =
      I.lhs (Sum.elim (fun _ => false) (Sum.elim q (fun _ => false))) +
        I.lhs (Sum.elim z (Sum.elim (fun _ => false) r)) := by
    simp only [Ineq.lhs_eq_finsuppSum, Finsupp.sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases v with i | (y | w) <;> simp
  rw [Ineq.Holds, negLhsY, negLhsXZ, hsplit]
  omega

private def suppY (I : Ineq (Fin m ⊕ (Y ⊕ Z))) : Finset Y :=
  I.coeff.support.filterMap (fun v => match v with | .inr (.inl y) => some y | _ => none)
    (by rintro (_ | (y₁ | _)) (_ | (y₂ | _)) _ h1 h2 <;> simp_all)

private def suppYLeft (E : Ineq (Fin m ⊕ Y)) : Finset Y :=
  E.coeff.support.filterMap (fun v => match v with | .inr y => some y | _ => none)
    (by rintro (_ | y₁) (_ | y₂) _ h1 h2 <;> simp_all)

private def extendZero [DecidableEq Y] (S : Finset Y) (q : S → Bool) : Y → Bool :=
  fun y => if h : y ∈ S then q ⟨y, h⟩ else false

private def restrictTo (S : Finset Y) (q : Y → Bool) : S → Bool :=
  fun y => q y.val

private theorem negLhsY_extendZero_restrict [DecidableEq Y]
    {I : Ineq (Fin m ⊕ (Y ⊕ Z))} {S : Finset Y} (hS : suppY I ⊆ S) (q : Y → Bool) :
    negLhsY I (extendZero S (restrictTo S q)) = negLhsY I q := by
  simp only [negLhsY, Ineq.lhs_eq_finsuppSum, Finsupp.sum]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  rcases v with i | (y | w)
  · rfl
  · have hy : y ∈ S := hS ((Finset.mem_filterMap _).2 ⟨.inr (.inl y), hv, rfl⟩)
    simp [extendZero, restrictTo, hy]
  · rfl

private theorem holds_extendZero_restrict [DecidableEq Y]
    {E : Ineq (Fin m ⊕ Y)} {S : Finset Y} (hS : suppYLeft E ⊆ S)
    (u : Fin m → Bool) (q : Y → Bool) :
    E.Holds (Sum.elim u (extendZero S (restrictTo S q))) ↔ E.Holds (Sum.elim u q) := by
  have heq : E.lhs (Sum.elim u (extendZero S (restrictTo S q))) = E.lhs (Sum.elim u q) := by
    simp only [Ineq.lhs_eq_finsuppSum, Finsupp.sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    cases v with
    | inl i => rfl
    | inr y =>
      have hy : y ∈ S := hS ((Finset.mem_filterMap _).2 ⟨.inr y, hv, rfl⟩)
      simp [extendZero, restrictTo, hy]
  rw [Ineq.Holds, Ineq.Holds, heq]

private def sharedVars (E : Ineq (Fin m ⊕ Y)) : Finset (Fin m) :=
  univ.filter fun i : Fin m => E.coeff (.inl i) ≠ 0

private def sharedScore (E : Ineq (Fin m ⊕ Y)) (u : Fin m → Bool) : ℤ :=
  ∑ i ∈ sharedVars E, E.coeff (.inl i) * (u i).toInt

private theorem holds_iff_sharedScore (E : Ineq (Fin m ⊕ Y)) (u : Fin m → Bool) (q : Y → Bool) :
    E.Holds (Sum.elim u q) ↔
      ((E.bound - E.lhs (Sum.elim (fun _ => false) q) : ℤ) : WithBot ℤ) ≤
        (sharedScore E u : WithBot ℤ) := by
  classical
  let e : Fin m ↪ Fin m ⊕ Y := ⟨Sum.inl, Sum.inl_injective⟩
  have hsub : (sharedVars E).map e ⊆ E.coeff.support := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hv
    exact Finsupp.mem_support_iff.mpr (mem_filter.mp hi).2
  have heq : E.lhs (Sum.elim u q) - E.lhs (Sum.elim (fun _ => false) q) = sharedScore E u := by
    simp only [Ineq.lhs_eq_finsuppSum, Finsupp.sum, ← Finset.sum_sub_distrib]
    refine (Finset.sum_subset hsub ?_).symm.trans ?_
    · rintro (i | y) hv hnot
      · exact (hnot (mem_map.mpr ⟨i, mem_filter.mpr
          ⟨mem_univ i, Finsupp.mem_support_iff.mp hv⟩, rfl⟩)).elim
      · simp
    · simp [sum_map, e, sharedScore]
  rw [Ineq.Holds, WithBot.coe_le_coe, ← heq]
  omega

end Helpers

/-! ### Semantic Interpolation into `MonRealDAG m (WithBot ℤ)` -/

section Interpolation

variable {m k : ℕ} {Y Z : Type*}

private def supWithBot {α : Type*} (S : Finset α) (f : α → ℤ) : WithBot ℤ :=
  S.sup fun a => (f a : WithBot ℤ)

private theorem coe_le_supWithBot {α : Type*} {S : Finset α} {f : α → ℤ} {a : α} (ha : a ∈ S) :
    (f a : WithBot ℤ) ≤ supWithBot S f :=
  Finset.le_sup (f := fun x => (f x : WithBot ℤ)) ha

private theorem supWithBot_mono {α : Type*} {S₁ S₂ : Finset α} (f : α → ℤ) (h : S₁ ⊆ S₂) :
    supWithBot S₁ f ≤ supWithBot S₂ f :=
  Finset.sup_mono h

private theorem exists_coe_of_coe_le {a : ℤ} {x : WithBot ℤ} (h : (a : WithBot ℤ) ≤ x) :
    ∃ b : ℤ, x = (b : WithBot ℤ) ∧ a ≤ b := by
  cases x with
  | bot => exact absurd h (not_le_of_gt (WithBot.bot_lt_coe _))
  | coe b => exact ⟨b, rfl, WithBot.coe_le_coe.1 h⟩

private theorem exists_le_of_supWithBot_eq_coe {α : Type*} {S : Finset α} {f : α → ℤ} {M : ℤ}
    (h : supWithBot S f = (M : WithBot ℤ)) : ∃ a ∈ S, M ≤ f a := by
  by_contra! hlt
  have hle : supWithBot S f ≤ ((M - 1 : ℤ) : WithBot ℤ) :=
    Finset.sup_le fun a ha => WithBot.coe_le_coe.2 (Int.le_sub_one_of_lt (hlt a ha))
  rw [h] at hle
  have hM := WithBot.coe_le_coe.1 hle
  omega

private noncomputable def semIneqBinOp [DecidableEq Y]
    (I₁ I₂ Iout : Ineq (Fin m ⊕ (Y ⊕ Z))) : WithBot ℤ → WithBot ℤ → WithBot ℤ
  | (u : ℤ), (v : ℤ) =>
      let S := suppY I₁ ∪ suppY I₂ ∪ suppY Iout
      supWithBot
        (univ.filter fun q : S → Bool =>
          negLhsY I₁ (extendZero S q) ≤ u ∧ negLhsY I₂ (extendZero S q) ≤ v)
        (fun q => negLhsY Iout (extendZero S q))
  | _, _ => ⊥

private theorem semIneqBinOp_mono [DecidableEq Y] (I₁ I₂ Iout : Ineq (Fin m ⊕ (Y ⊕ Z))) :
    ∀ ⦃o₁ o₁' o₂ o₂' : WithBot ℤ⦄, o₁ ≤ o₁' → o₂ ≤ o₂' →
      semIneqBinOp I₁ I₂ Iout o₁ o₂ ≤ semIneqBinOp I₁ I₂ Iout o₁' o₂' := by
  rintro (_ | u₁) (_ | u₂) (_ | v₁) (_ | v₂) h1 h2
  any_goals exact bot_le
  · exact absurd h1 (not_le_of_gt (WithBot.bot_lt_coe u₁))
  · exact absurd h1 (not_le_of_gt (WithBot.bot_lt_coe u₁))
  · exact absurd h2 (not_le_of_gt (WithBot.bot_lt_coe v₁))
  · have hu : u₁ ≤ u₂ := WithBot.coe_le_coe.1 h1
    have hv : v₁ ≤ v₂ := WithBot.coe_le_coe.1 h2
    exact supWithBot_mono _ fun q hq => by
      obtain ⟨_, hc1, hc2⟩ := mem_filter.1 hq
      exact mem_filter.2 ⟨mem_univ q, hc1.trans hu, hc2.trans hv⟩

private noncomputable def semIneqFinalOp (I : Ineq (Fin m ⊕ (Y ⊕ Z))) : WithBot ℤ → WithBot ℤ
  | ⊥ => ⊥
  | (u : ℤ) =>
      @ite _ (∃ q : Y → Bool, negLhsY I q ≤ u) (Classical.propDecidable _) ((0 : ℤ) : WithBot ℤ) ⊥

private theorem semIneqFinalOp_mono (I : Ineq (Fin m ⊕ (Y ⊕ Z))) :
    Monotone (semIneqFinalOp I) := by
  rintro (_ | u₁) (_ | u₂) h
  · exact bot_le
  · exact bot_le
  · exact absurd h (not_le_of_gt (WithBot.bot_lt_coe u₁))
  · have hu : u₁ ≤ u₂ := WithBot.coe_le_coe.1 h
    dsimp only [semIneqFinalOp]
    split_ifs with h1 h2
    · exact le_rfl
    · obtain ⟨q, hq⟩ := h1
      exact absurd ⟨q, hq.trans hu⟩ h2
    · exact bot_le
    · exact bot_le

private noncomputable def semIneqLeftFilterMax [DecidableEq Y]
    (E : Ineq (Fin m ⊕ Y)) (I : Ineq (Fin m ⊕ (Y ⊕ Z))) (a : WithBot ℤ) : WithBot ℤ :=
  let S := suppYLeft E ∪ suppY I
  supWithBot
    (univ.filter fun q : S → Bool =>
      ((E.bound - E.lhs (Sum.elim (fun _ => false) (extendZero S q)) : ℤ) : WithBot ℤ) ≤ a)
    (fun q => negLhsY I (extendZero S q))

private theorem semIneqLeftFilterMax_mono [DecidableEq Y]
    (E : Ineq (Fin m ⊕ Y)) (I : Ineq (Fin m ⊕ (Y ⊕ Z))) :
    Monotone (semIneqLeftFilterMax E I) := by
  intro a b hab
  exact supWithBot_mono _ fun q hq =>
    mem_filter.mpr ⟨mem_univ q, (mem_filter.mp hq).2.trans hab⟩

private noncomputable def semIneqAllMax [DecidableEq Y]
    (I : Ineq (Fin m ⊕ (Y ⊕ Z))) : WithBot ℤ :=
  supWithBot (univ : Finset (suppY I → Bool)) (fun q => negLhsY I (extendZero (suppY I) q))

private def SemWireInv (ΓA : Set (Ineq (Fin m ⊕ Y))) (ΓB : Set (Ineq (Fin m ⊕ Z)))
    (I : Ineq (Fin m ⊕ (Y ⊕ Z))) (f : (Fin m → Bool) → WithBot ℤ) : Prop :=
  (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → (negLhsY I q : WithBot ℤ) ≤ f u) ∧
  (∀ v r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) →
    ∀ M : ℤ, f v = (M : WithBot ℤ) → M + negLhsXZ I v r ≤ -I.bound)

private theorem semWireInv_bin [DecidableEq Y]
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {I₁ I₂ I : Ineq (Fin m ⊕ (Y ⊕ Z))} {f₁ f₂ : (Fin m → Bool) → WithBot ℤ}
    (hsub : {σ | I₁.Holds σ} ∩ {σ | I₂.Holds σ} ⊆ {σ | I.Holds σ})
    (h1 : SemWireInv ΓA ΓB I₁ f₁) (h2 : SemWireInv ΓA ΓB I₂ f₂) :
    SemWireInv ΓA ΓB I (fun x => semIneqBinOp I₁ I₂ I (f₁ x) (f₂ x)) := by
  set S := suppY I₁ ∪ suppY I₂ ∪ suppY I
  constructor
  · intro u q hq
    obtain ⟨u₁, hv1, hu1⟩ := exists_coe_of_coe_le (h1.1 u q hq)
    obtain ⟨u₂, hv2, hu2⟩ := exists_coe_of_coe_le (h2.1 u q hq)
    change _ ≤ semIneqBinOp I₁ I₂ I (f₁ u) (f₂ u)
    rw [hv1, hv2]
    change _ ≤ supWithBot
      (univ.filter fun q : S → Bool =>
        negLhsY I₁ (extendZero S q) ≤ u₁ ∧ negLhsY I₂ (extendZero S q) ≤ u₂)
      (fun q => negLhsY I (extendZero S q))
    have he1 := negLhsY_extendZero_restrict (S := S)
      (subset_union_left.trans subset_union_left) q
    have he2 := negLhsY_extendZero_restrict (S := S)
      (subset_union_right.trans subset_union_left) q
    have he3 := negLhsY_extendZero_restrict (S := S) subset_union_right q
    rw [← he3]
    exact coe_le_supWithBot (f := fun q => negLhsY I (extendZero S q))
      (mem_filter.2 ⟨mem_univ (restrictTo S q), he1.symm ▸ hu1, he2.symm ▸ hu2⟩)
  · intro v r hr M hM
    dsimp only at hM
    rcases hv1 : f₁ v with _ | u₁
    · simp only [hv1, semIneqBinOp, WithBot.bot_ne_coe] at hM
    rcases hv2 : f₂ v with _ | u₂
    · simp only [hv1, hv2, semIneqBinOp, WithBot.bot_ne_coe] at hM
    rw [hv1, hv2] at hM
    change supWithBot
      (univ.filter fun q : S → Bool =>
        negLhsY I₁ (extendZero S q) ≤ u₁ ∧ negLhsY I₂ (extendZero S q) ≤ u₂)
      (fun q => negLhsY I (extendZero S q)) = (M : WithBot ℤ) at hM
    obtain ⟨q', hqf, hMq⟩ := exists_le_of_supWithBot_eq_coe hM
    obtain ⟨_, hc1, hc2⟩ := mem_filter.1 hqf
    have hb1 := h1.2 v r hr u₁ hv1
    have hb2 := h2.2 v r hr u₂ hv2
    have hs1 : I₁.Holds (Sum.elim v (Sum.elim (extendZero S q') r)) :=
      (holds_iff_negLhs I₁ v (extendZero S q') r).2 (by omega)
    have hs2 : I₂.Holds (Sum.elim v (Sum.elim (extendZero S q') r)) :=
      (holds_iff_negLhs I₂ v (extendZero S q') r).2 (by omega)
    have hle := (holds_iff_negLhs I v (extendZero S q') r).1 (hsub ⟨hs1, hs2⟩)
    omega

private theorem semWireInv_left [DecidableEq Y]
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {E : Ineq (Fin m ⊕ Y)} {Ij : Ineq (Fin m ⊕ (Y ⊕ Z))}
    (hE : E ∈ ΓA)
    (hEqCyl : SemanticDerivation.leftCylinder {σ | E.Holds σ} = {σ | Ij.Holds σ}) :
    SemWireInv ΓA ΓB Ij (fun u => semIneqLeftFilterMax E Ij (sharedScore E u)) := by
  set S := suppYLeft E ∪ suppY Ij
  constructor
  · intro u q hq
    have hEu := (holds_iff_sharedScore E u (extendZero S (restrictTo S q))).mp
      ((holds_extendZero_restrict subset_union_left _ q).2 (hq E hE))
    rw [← negLhsY_extendZero_restrict (S := S) subset_union_right q]
    exact coe_le_supWithBot (f := fun q => negLhsY Ij (extendZero S q))
      (mem_filter.2 ⟨mem_univ (restrictTo S q), hEu⟩)
  · intro v r _ M hM
    change supWithBot
      (univ.filter fun q : S → Bool =>
        ((E.bound - E.lhs (Sum.elim (fun _ => false) (extendZero S q)) : ℤ) : WithBot ℤ) ≤
          (sharedScore E v : WithBot ℤ))
      (fun q => negLhsY Ij (extendZero S q)) = (M : WithBot ℤ) at hM
    obtain ⟨q', hqf, hMq⟩ := exists_le_of_supWithBot_eq_coe hM
    have hEv := (holds_iff_sharedScore E v (extendZero S q')).mpr (mem_filter.1 hqf).2
    have hmemC : Sum.elim v (Sum.elim (extendZero S q') r) ∈ {σ | Ij.Holds σ} :=
      hEqCyl ▸ SemanticDerivation.mem_leftCylinder.2 hEv
    have hle := (holds_iff_negLhs Ij v (extendZero S q') r).1 hmemC
    omega

private theorem semWireInv_other [DecidableEq Y]
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {Ij : Ineq (Fin m ⊕ (Y ⊕ Z))}
    (hhold : ∀ v q r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) → Ij.Holds (Sum.elim v (Sum.elim q r))) :
    SemWireInv ΓA ΓB Ij (fun _ => semIneqAllMax Ij) := by
  constructor
  · intro u q _
    dsimp only [semIneqAllMax]
    rw [← negLhsY_extendZero_restrict (S := suppY Ij) subset_rfl q]
    exact coe_le_supWithBot (f := fun q => negLhsY Ij (extendZero (suppY Ij) q))
      (mem_univ (restrictTo (suppY Ij) q))
  · intro v r hr M hM
    dsimp only [semIneqAllMax] at hM
    obtain ⟨q', _, hMq⟩ := exists_le_of_supWithBot_eq_coe hM
    have hle := (holds_iff_negLhs Ij v (extendZero (suppY Ij) q') r).1 (hhold v _ r hr)
    omega

-- Track functions realized by wires, so the proof never needs to predict the wire
-- number corresponding to a proof line. A single axiom can emit several gates.
private def HasSignal (P : MonRealPrefix m (WithBot ℤ))
    (f : (Fin m → Bool) → WithBot ℤ) : Prop :=
  ∃ w : Fin P.size, ∀ x, P.evalWire x w.val w.isLt = f x

private def CanAppend (P : MonRealPrefix m (WithBot ℤ)) (c : ℕ)
    (f : (Fin m → Bool) → WithBot ℤ) : Prop :=
  ∃ Q : MonRealPrefix m (WithBot ℤ), Q.binCount ≤ P.binCount + c ∧
    (∀ g, HasSignal P g → HasSignal Q g) ∧ HasSignal Q f

private theorem canAppend_gate (P : MonRealPrefix m (WithBot ℤ))
    (gate : MonRealGate m (WithBot ℤ) P.size) {c : ℕ} (hc : cond gate.isBin 1 0 ≤ c)
    {f : (Fin m → Bool) → WithBot ℤ}
    (heq : ∀ x, (P.snoc gate).evalWire x P.size (Nat.lt_succ_self _) = f x) :
    CanAppend P c f := by
  refine ⟨P.snoc gate, ?_, ?_, ⟨P.size, Nat.lt_succ_self _⟩, heq⟩
  · rw [P.binCount_snoc]
    exact Nat.add_le_add_left hc _
  · rintro g ⟨w, hw⟩
    exact ⟨⟨w.val, Nat.lt_succ_of_lt w.isLt⟩, fun x =>
      (P.evalWire_snoc_lt gate x w.val w.isLt).trans (hw x)⟩

private theorem CanAppend.bind {P : MonRealPrefix m (WithBot ℤ)}
    {f g : (Fin m → Bool) → WithBot ℤ} {c d n : ℕ} (h : CanAppend P c f) (hcost : c + d ≤ n)
    (next : ∀ Q, (∀ a, HasSignal P a → HasSignal Q a) → HasSignal Q f → CanAppend Q d g) :
    CanAppend P n g := by
  obtain ⟨Q, hQ, hkeep, hf⟩ := h
  obtain ⟨R, hR, hkeep', hg⟩ := next Q hkeep hf
  exact ⟨R, by omega, fun a ha => hkeep' a (hkeep a ha), hg⟩

-- A singleton score is already a variable gate. Add only when the tail is nonempty.
private theorem canAppend_sum (P : MonRealPrefix m (WithBot ℤ))
    (a : Fin m → ℤ) (ha : ∀ i, 0 ≤ a i) (s : Finset (Fin m)) :
    CanAppend P (s.card - 1) (fun x => ((∑ i ∈ s, a i * (x i).toInt : ℤ) : WithBot ℤ)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine canAppend_gate P (.const ((0 : ℤ) : WithBot ℤ)) (Nat.zero_le _) ?_
    intro x
    rw [P.evalWire_snoc_last]
    simp
  | @insert i s hi ih =>
    have hvar (Q : MonRealPrefix m (WithBot ℤ)) :
        CanAppend Q 0 (fun x => ((a i * (x i).toInt : ℤ) : WithBot ℤ)) := by
      refine canAppend_gate Q
        (.var i ((0 : ℤ) : WithBot ℤ) (a i) (WithBot.coe_le_coe.mpr (ha i))) le_rfl ?_
      intro x
      rw [Q.evalWire_snoc_last]
      cases hx : x i <;> simp [hx]
    by_cases h : s = ∅
    · subst s
      simpa using hvar P
    refine ih.bind (d := 1) ?_ ?_
    · rw [card_insert_of_notMem hi]
      have := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h)
      omega
    intro Q _ hs
    refine (hvar Q).bind (d := 1) le_rfl ?_
    rintro R keep ⟨v, hv⟩
    obtain ⟨u, hu⟩ := keep _ hs
    refine canAppend_gate R (.bin v u (· + ·) (fun _ _ _ _ h₁ h₂ => add_le_add h₁ h₂)) le_rfl ?_
    intro x
    rw [R.evalWire_snoc_last]
    simp only [hv, hu, sum_insert hi, WithBot.coe_add]

private theorem append_semantic_line {d : ℕ}
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {I : Fin k → Ineq (Fin m ⊕ (Y ⊕ Z))}
    (hpos : ∀ E ∈ ΓA, ∀ i : Fin m, 0 ≤ E.coeff (.inl i))
    (hsize : ∀ E ∈ ΓA, (sharedVars E).card ≤ d)
    (hder : IsSemanticDerivation
      (SemanticDerivation.initSets
        ((fun E : Ineq (Fin m ⊕ Y) => {σ | E.Holds σ}) '' ΓA)
        ((fun F : Ineq (Fin m ⊕ Z) => {σ | F.Holds σ}) '' ΓB))
      (fun j => {σ | (I j).Holds σ}))
    (P : MonRealPrefix m (WithBot ℤ)) (j : Fin k)
    (ih : ∀ i : Fin k, i < j → ∃ f, HasSignal P f ∧ SemWireInv ΓA ΓB (I i) f) :
    ∃ f, CanAppend P (max 1 (d - 1)) f ∧ SemWireInv ΓA ΓB (I j) f := by
  classical
  have other (hhold : ∀ v q r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) →
      (I j).Holds (Sum.elim v (Sum.elim q r))) :
      ∃ f, CanAppend P (max 1 (d - 1)) f ∧ SemWireInv ΓA ΓB (I j) f := by
    refine ⟨_, ?_, semWireInv_other hhold⟩
    refine canAppend_gate P (.const (semIneqAllMax (I j))) (Nat.zero_le _) ?_
    intro x
    rw [P.evalWire_snoc_last]
  rcases hder j with (⟨_, ⟨E, hE, rfl⟩, hSC⟩ | ⟨_, ⟨F, hF, rfl⟩, hSC⟩) | huniv |
      ⟨i₁, i₂, lt₁, lt₂, sub⟩
  · refine ⟨_, ?_, semWireInv_left hE hSC⟩
    have hs : CanAppend P ((sharedVars E).card - 1) (fun u => (sharedScore E u : WithBot ℤ)) :=
      canAppend_sum P (fun i => E.coeff (.inl i)) (hpos E hE) (sharedVars E)
    refine hs.bind (d := 0) ?_ ?_
    · have := hsize E hE
      omega
    rintro Q _ ⟨w, hw⟩
    refine canAppend_gate Q (.unary w (semIneqLeftFilterMax E (I j))
      (semIneqLeftFilterMax_mono E (I j))) le_rfl ?_
    intro x
    rw [Q.evalWire_snoc_last]
    simp only [hw]
  · refine other fun v q r hr => ?_
    have hmem : Sum.elim v (Sum.elim q r) ∈
        SemanticDerivation.rightCylinder {σ | F.Holds σ} :=
      SemanticDerivation.mem_rightCylinder.2 (hr F hF)
    rwa [hSC] at hmem
  · refine other fun v q r _ => ?_
    change Sum.elim v (Sum.elim q r) ∈ {σ | (I j).Holds σ}
    dsimp only at huniv
    rw [huniv]
    trivial
  · obtain ⟨f₁, ⟨w₁, hw₁⟩, h1⟩ := ih i₁ lt₁
    obtain ⟨f₂, ⟨w₂, hw₂⟩, h2⟩ := ih i₂ lt₂
    refine ⟨_, ?_, semWireInv_bin sub h1 h2⟩
    refine canAppend_gate P (.bin w₁ w₂ (semIneqBinOp (I i₁) (I i₂) (I j))
      (semIneqBinOp_mono (I i₁) (I i₂) (I j))) (le_max_left 1 _) ?_
    intro x
    rw [P.evalWire_snoc_last]
    simp only [hw₁, hw₂]

variable
  {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
  {I : Fin k → Ineq (Fin m ⊕ (Y ⊕ Z))}
  (h : IsSemanticRefutation
    (SemanticDerivation.initSets
      ((fun E : Ineq (Fin m ⊕ Y) => {σ | E.Holds σ}) '' ΓA)
      ((fun F : Ineq (Fin m ⊕ Z) => {σ | F.Holds σ}) '' ΓB))
    (fun j => {σ | (I j).Holds σ}))
  (hpos : ∀ E ∈ ΓA, ∀ i : Fin m, 0 ≤ E.coeff (.inl i))

include h hpos

/-- Monotone interpolation for semantic refutations of integer inequalities. This
support-sensitive count is an original refinement of the unit-support construction in this
library. Each left axiom has nonnegative shared coefficients and uses at most `d` shared
coordinates. A binary inference costs one binary gate, a left axiom costs at most `d - 1`,
and all remaining steps are free. Thus even two-coordinate left axioms admit the bound
`D.binCount ≤ k`. Taking `d = m` covers arbitrary support. The gate count is independent of
the magnitudes of the coefficients. -/
public theorem IsSemanticRefutation.exists_monRealDAG_optInt_of_support_le {d : ℕ}
    (hsize : ∀ E ∈ ΓA, (univ.filter fun i : Fin m => E.coeff (.inl i) ≠ 0).card ≤ d) :
    ∃ D : MonRealDAG m (WithBot ℤ),
      D.binCount ≤ k * max 1 (d - 1) ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) →
        ((0 : ℤ) : WithBot ℤ) ≤ D.eval u) ∧
      (∀ v r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) →
        ¬ ((0 : ℤ) : WithBot ℤ) ≤ D.eval v) := by
  classical
  obtain ⟨hder, j₀, hj₀⟩ := h
  have build (t : ℕ) (ht : t ≤ k) :
      ∃ P : MonRealPrefix m (WithBot ℤ), P.binCount ≤ t * max 1 (d - 1) ∧
        ∀ j : Fin k, j.val < t → ∃ f, HasSignal P f ∧ SemWireInv ΓA ΓB (I j) f := by
    induction t with
    | zero =>
      refine ⟨⟨0, fun i => Fin.elim0 i⟩, ?_, fun j hj => (Nat.not_lt_zero _ hj).elim⟩
      rw [zero_mul]
      exact le_rfl
    | succ t ih =>
      obtain ⟨P, hP, prev⟩ := ih (Nat.le_of_succ_le ht)
      let j : Fin k := ⟨t, ht⟩
      obtain ⟨f, ⟨Q, hQ, keep, hf⟩, hinv⟩ := append_semantic_line hpos hsize hder P j prev
      refine ⟨Q, ?_, ?_⟩
      · rw [Nat.succ_mul]
        omega
      intro i hi
      by_cases hlt : i.val < t
      · obtain ⟨g, hg, hg'⟩ := prev i hlt
        exact ⟨g, keep g hg, hg'⟩
      · have : i = j := Fin.ext (show i.val = t by omega)
        subst i
        exact ⟨f, hf, hinv⟩
  obtain ⟨P, hP, prev⟩ := build k le_rfl
  obtain ⟨f, ⟨w, hw⟩, hinv⟩ := prev j₀ j₀.isLt
  let g : MonRealGate m (WithBot ℤ) P.size :=
    .unary w (semIneqFinalOp (I j₀)) (semIneqFinalOp_mono (I j₀))
  let D := (P.snoc g).toDAG P.size (Nat.lt_succ_self _)
  have heval (x : Fin m → Bool) : D.eval x = semIneqFinalOp (I j₀) (f x) := by
    dsimp only [D]
    rw [(P.snoc g).eval_toDAG P.size (Nat.lt_succ_self P.size) x, P.evalWire_snoc_last g x]
    simp only [g, hw]
  refine ⟨D, ?_, fun u q hq => ?_, fun v r hr hle => ?_⟩
  · have hD : D.binCount = P.binCount := P.binCount_snoc g
    exact hD.trans_le hP
  · rw [heval]
    obtain ⟨val, hv, hval⟩ := exists_coe_of_coe_le (hinv.1 u q hq)
    rw [hv]
    have hex : ∃ q : Y → Bool, negLhsY (I j₀) q ≤ val := ⟨q, hval⟩
    simp only [semIneqFinalOp, hex, ↓reduceIte, le_rfl]
  · rw [heval] at hle
    cases hv : f v with
    | bot =>
      rw [hv] at hle
      exact absurd hle (not_le_of_gt (WithBot.bot_lt_coe 0))
    | coe val =>
      rw [hv] at hle
      by_cases hex : ∃ q : Y → Bool, negLhsY (I j₀) q ≤ val
      · obtain ⟨q, hq⟩ := hex
        have hright := hinv.2 v r hr val hv
        have hsj₀ : (I j₀).Holds (Sum.elim v (Sum.elim q r)) :=
          (holds_iff_negLhs (I j₀) v q r).2 (by omega)
        have hmem : Sum.elim v (Sum.elim q r) ∈ ({σ | (I j₀).Holds σ} : Set _) := hsj₀
        dsimp only at hj₀
        rwa [hj₀] at hmem
      · simp only [semIneqFinalOp, hex, ↓reduceIte] at hle
        exact absurd hle (not_le_of_gt (WithBot.bot_lt_coe 0))

/-- With nonnegative shared coefficients on the left, a refutation with `k` lines and `m`
shared variables yields a monotone separator without any support restriction. -/
public theorem IsSemanticRefutation.exists_monRealDAG_optInt_of_nonneg :
    ∃ D : MonRealDAG m (WithBot ℤ),
      D.binCount ≤ k * max 1 (m - 1) ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) →
        ((0 : ℤ) : WithBot ℤ) ≤ D.eval u) ∧
      (∀ v r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) →
        ¬ ((0 : ℤ) : WithBot ℤ) ≤ D.eval v) := by
  refine IsSemanticRefutation.exists_monRealDAG_optInt_of_support_le (d := m) h hpos ?_
  intro E _
  exact (card_filter_le _ _).trans (by simp)

/-- Unit-support specialization used for the Clique–Coloring lower bound. -/
public theorem IsSemanticRefutation.exists_monRealDAG_optInt_of_unitSupport
    (hunit : ∀ E ∈ ΓA, ∀ i₁ i₂ : Fin m,
      E.coeff (.inl i₁) ≠ 0 → E.coeff (.inl i₂) ≠ 0 → i₁ = i₂) :
    ∃ D : MonRealDAG m (WithBot ℤ),
      D.binCount ≤ k ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) →
        ((0 : ℤ) : WithBot ℤ) ≤ D.eval u) ∧
      (∀ v r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) →
        ¬ ((0 : ℤ) : WithBot ℤ) ≤ D.eval v) := by
  have hsize : ∀ E ∈ ΓA, (univ.filter fun i : Fin m => E.coeff (.inl i) ≠ 0).card ≤ 1 :=
    fun E hE => card_le_one.mpr fun i hi j hj =>
      hunit E hE i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  simpa using IsSemanticRefutation.exists_monRealDAG_optInt_of_support_le h hpos hsize

end Interpolation

/-! ### Exponential Lower Bounds for Semantic Cutting Planes on Clique–Coloring -/

private theorem exists_monRealDAG_of_isSemanticRefutation_cliqueColoring {n k r m : ℕ}
    {I : Fin m → Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r))}
    (h : IsSemanticRefutation
      (SemanticDerivation.initSets
        ((fun E => {σ | E.Holds σ}) '' (CNF.clique n k).toIneqs)
        ((fun F => {σ | F.Holds σ}) '' (CNF.coloring n r).toIneqs))
      (fun j => {σ | (I j).Holds σ})) :
    ∃ D : MonRealDAG (edgeCount n) (WithBot ℤ),
      D.binCount ≤ m ∧
      (∀ x, clique n k x = true → ((0 : ℤ) : WithBot ℤ) ≤ D.eval x) ∧
      (∀ x, (graph x).Colorable r → ¬ ((0 : ℤ) : WithBot ℤ) ≤ D.eval x) := by
  obtain ⟨hpos, hunit⟩ := CNF.clique_toIneqs_unit_monotone n k
  obtain ⟨D, hbin, hA, hB⟩ :=
    IsSemanticRefutation.exists_monRealDAG_optInt_of_unitSupport h hpos hunit
  refine ⟨D, hbin, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨q, hq⟩ := (CNF.exists_eval_clique_iff x).2 hx
    exact hA x q ((CNF.holds_toIneqs_iff (Sum.elim x q) _).2 hq)
  · obtain ⟨z, hz⟩ := (CNF.exists_eval_coloring_iff x).2 hx
    exact hB x z ((CNF.holds_toIneqs_iff (Sum.elim x z) _).2 hz)

/-- **Unconditional exponential lower bound for canonical `Cslib.Logic.PL.IsSemanticRefutation`
over arbitrary unbounded-coefficient `Ineq` lines on `CNF.clique` vs. `CNF.coloring`**
[FilmusHrubesLauria2016], [Pudlak1997], [Krajicek1997]. Every canonical `k`-line semantic
refutation of `(CNF.clique (rpN t) (rpK t)).toIneqs` and
`(CNF.coloring (rpN t) (rpK t - 1)).toIneqs` using arbitrary integer linear inequalities satisfies
`2 ^ (2 * rpR t) ≤ k`. -/
public theorem two_pow_le_of_isSemanticRefutation_ineq_cliqueColoring {t k : ℕ} (ht : 1 ≤ t)
    {I : Fin k → Ineq (Fin (edgeCount (rpN t)) ⊕
      (Fin (rpK t) × Fin (rpN t) ⊕ Fin (rpN t) × Fin (rpK t - 1)))}
    (h : IsSemanticRefutation
      (SemanticDerivation.initSets
        ((fun E => {σ | E.Holds σ}) '' (CNF.clique (rpN t) (rpK t)).toIneqs)
        ((fun F => {σ | F.Holds σ}) '' (CNF.coloring (rpN t) (rpK t - 1)).toIneqs))
      (fun j => {σ | (I j).Holds σ})) :
    2 ^ (2 * rpR t) ≤ k := by
  obtain ⟨D, hbin, hA, hB⟩ := exists_monRealDAG_of_isSemanticRefutation_cliqueColoring h
  exact (monRealDAG_clique_coloring_exp_lb ht D ((0 : ℤ) : WithBot ℤ) hA hB).trans hbin

/-- No `PolynomiallyBounded` function of `edgeCount (rpN t)` upper-bounds the line count of
canonical `Cslib.Logic.PL.IsSemanticRefutation` refutations of `CNF.clique` vs. `CNF.coloring`
using arbitrary unbounded-coefficient `Ineq` lines [FilmusHrubesLauria2016], [Pudlak1997],
[Krajicek1997]. -/
public theorem not_exists_polynomiallyBounded_isSemanticRefutation_cliqueColoring :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧
      ∀ t ≥ 1,
        ∃ (k : ℕ)
          (I : Fin k → Ineq (Fin (edgeCount (rpN t)) ⊕
            (Fin (rpK t) × Fin (rpN t) ⊕ Fin (rpN t) × Fin (rpK t - 1)))),
          k ≤ f (edgeCount (rpN t)) ∧
          IsSemanticRefutation
            (SemanticDerivation.initSets
              ((fun E => {σ | E.Holds σ}) '' (CNF.clique (rpN t) (rpK t)).toIneqs)
              ((fun F => {σ | F.Holds σ}) '' (CNF.coloring (rpN t) (rpK t - 1)).toIneqs))
            (fun j => {σ | (I j).Holds σ}) := by
  rintro ⟨f, hf, hfam⟩
  refine not_exists_polynomiallyBounded_monRealDAG_cliqueColoring ⟨f, hf, fun t ht => ?_⟩
  obtain ⟨k, I, hk, href⟩ := hfam t ht
  obtain ⟨D, hbin, hA, hB⟩ := exists_monRealDAG_of_isSemanticRefutation_cliqueColoring href
  exact ⟨WithBot ℤ, inferInstance, D, ((0 : ℤ) : WithBot ℤ), hbin.trans hk, hA, hB⟩

/-! ### Necessity of Shared-Variable Monotonicity -/

/-- Dropping the shared-coefficient nonnegativity hypothesis `0 ≤ E.coeff (.inl i)` in
`IsSemanticRefutation.exists_monRealDAG_optInt_of_nonneg` (even when `ΓA` has unit shared
support) admits a 3-line canonical `IsSemanticRefutation` over `Ineq` for which no `MonRealDAG 1 V`
over any `[Preorder V]` separates `ΓA` from `ΓB`. -/
public theorem exists_isSemanticRefutation_not_exists_monRealDAG_of_nonmonotone :
    ∃ (ΓA ΓB : Set (Ineq (Fin 1 ⊕ Empty)))
      (I : Fin 3 → Ineq (Fin 1 ⊕ (Empty ⊕ Empty))),
      (∀ E ∈ ΓA, ∀ i₁ i₂ : Fin 1,
        E.coeff (.inl i₁) ≠ 0 → E.coeff (.inl i₂) ≠ 0 → i₁ = i₂) ∧
      IsSemanticRefutation
        (SemanticDerivation.initSets
          ((fun E => {σ | E.Holds σ}) '' ΓA)
          ((fun F => {σ | F.Holds σ}) '' ΓB))
        (fun j => {σ | (I j).Holds σ}) ∧
      (∃ u q, ∀ E ∈ ΓA, E.Holds (Sum.elim u q)) ∧
      (∃ v r, ∀ F ∈ ΓB, F.Holds (Sum.elim v r)) ∧
      ∀ (V : Type*) [Preorder V] (D : MonRealDAG 1 V) (tau : V),
        ¬ ((∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → tau ≤ D.eval u) ∧
           (∀ v r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) → ¬ tau ≤ D.eval v)) := by
  let E₀ : Ineq (Fin 1 ⊕ Empty) := ⟨Finsupp.single (.inl 0) (-1), 0⟩
  let F₀ : Ineq (Fin 1 ⊕ Empty) := ⟨Finsupp.single (.inl 0) 1, 1⟩
  let I : Fin 3 → Ineq (Fin 1 ⊕ (Empty ⊕ Empty))
    | ⟨0, _⟩ => E₀.relabel (Sum.map id Sum.inl)
    | ⟨1, _⟩ => F₀.relabel (Sum.map id Sum.inr)
    | ⟨2, _⟩ => Ineq.contra
  have hE₀_false : E₀.Holds (Sum.elim (fun _ => false) Empty.elim) := by
    dsimp only [E₀]
    rw [Ineq.Holds, Ineq.lhs_mk_single]
    decide
  have hF₀_true : F₀.Holds (Sum.elim (fun _ => true) Empty.elim) := by
    dsimp only [F₀]
    rw [Ineq.Holds, Ineq.lhs_mk_single]
    decide
  refine ⟨{E₀}, {F₀}, I, fun _ _ i₁ i₂ _ _ => Subsingleton.elim i₁ i₂, ?_,
    ⟨fun _ => false, Empty.elim, fun _ h => h ▸ hE₀_false⟩,
    ⟨fun _ => true, Empty.elim, fun _ h => h ▸ hF₀_true⟩, ?_⟩
  · refine ⟨fun j => ?_, ⟨2, by decide⟩, Set.eq_empty_iff_forall_notMem.2 Ineq.not_holds_contra⟩
    match j with
    | ⟨0, _⟩ =>
      exact Or.inl (Or.inl ⟨{σ | E₀.Holds σ}, ⟨E₀, rfl, rfl⟩, (setOf_holds_relabel_inl E₀).symm⟩)
    | ⟨1, _⟩ =>
      exact Or.inl (Or.inr ⟨{σ | F₀.Holds σ}, ⟨F₀, rfl, rfl⟩, (setOf_holds_relabel_inr F₀).symm⟩)
    | ⟨2, _⟩ =>
      refine Or.inr (Or.inr ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide +revert, by decide +revert,
        ?_⟩)
      rintro σ ⟨h0, h1⟩
      have h0' : E₀.Holds (σ ∘ Sum.map id Sum.inl) := by
        simpa [I, setOf_holds_relabel_inl, SemanticDerivation.leftCylinder] using h0
      have h1' : F₀.Holds (σ ∘ Sum.map id Sum.inr) := by
        simpa [I, setOf_holds_relabel_inr, SemanticDerivation.rightCylinder] using h1
      dsimp only [E₀, F₀, Function.comp_apply, Sum.map_inl, id_eq] at h0' h1'
      rw [Ineq.Holds, Ineq.lhs_mk_single] at h0' h1'
      dsimp only [Function.comp_apply, Sum.map_inl, id_eq] at h0' h1'
      cases hb : σ (.inl 0) <;> rw [hb] at h0' h1' <;>
        simp only [Bool.toInt_false, Bool.toInt_true] at h0' h1' <;> omega
  · intro V _ D tau ⟨hL, hR⟩
    have hu : tau ≤ D.eval (fun _ => false) :=
      hL (fun _ => false) Empty.elim fun _ h => h ▸ hE₀_false
    have hv : ¬ tau ≤ D.eval (fun _ => true) :=
      hR (fun _ => true) Empty.elim fun _ h => h ▸ hF₀_true
    exact hv (hu.trans (D.eval_mono fun _ => Bool.false_le _))

end Cslib.Logic.PL.CuttingPlanes
