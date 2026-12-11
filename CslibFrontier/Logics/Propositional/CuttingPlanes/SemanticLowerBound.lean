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

1. **Unit-shared-support extended-integer monotone interpolation step
   (`IsSemanticRefutation.exists_monRealDAG_optInt_of_unitSupport`):** a step toward Clique vs.
   Coloring (not general monotone interpolation for multi-variable positive-shared `ΓA`): every
   canonical `k`-line `Cslib.Logic.PL.IsSemanticRefutation` of `SemanticDerivation.initSets` over
   `ΓA(x, y)` and `ΓB(x, z)` whose lines are `{σ | (I j).Holds σ}` for arbitrary
   `I : Fin k → Ineq (Fin m ⊕ (Y ⊕ Z))`—where each `E ∈ ΓA` has nonnegative shared coefficients
   supported on at most one shared variable—yields a `MonRealDAG m (WithBot ℤ)` with
   `D.binCount ≤ k` separating `ΓA`-extendible inputs (`((0 : ℤ) : WithBot ℤ) ≤ D.eval u`) from
   `ΓB`-extendible inputs (`¬ ((0 : ℤ) : WithBot ℤ) ≤ D.eval v`). Each semantic binary inference
   step compiles to a supremum over the finite `Y`-support of its inequalities in `WithBot ℤ` (`⊥`
   representing `-∞`), requiring no finiteness assumption on `Y` or `Z`.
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

* `Cslib.Logic.PL.CuttingPlanes.IsSemanticRefutation.exists_monRealDAG_optInt_of_unitSupport`:
  unit-shared-support monotone `WithBot ℤ` interpolation step for semantic cutting planes (each
  `E ∈ ΓA` mentions at most one shared variable, yielding `D.binCount ≤ k` directly for
  Clique–Coloring; does not cover multi-variable positive-shared `ΓA` axioms).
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

private def unitIndicator (i₀ : Fin m) (b : Bool) : Fin m → Bool :=
  fun i => b && decide (i = i₀)

private theorem holds_unit_eq_of_coord {E : Ineq (Fin m ⊕ Y)} {i₀ : Fin m}
    (hunit : ∀ i₁ i₂ : Fin m, E.coeff (.inl i₁) ≠ 0 → E.coeff (.inl i₂) ≠ 0 → i₁ = i₂)
    (hi₀ : E.coeff (.inl i₀) ≠ 0) {u₁ u₂ : Fin m → Bool} (hu : u₁ i₀ = u₂ i₀) (q : Y → Bool) :
    E.Holds (Sum.elim u₁ q) ↔ E.Holds (Sum.elim u₂ q) := by
  have heq : E.lhs (Sum.elim u₁ q) = E.lhs (Sum.elim u₂ q) := by
    simp only [Ineq.lhs_eq_finsuppSum, Finsupp.sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    cases v with
    | inl i =>
      have hi : E.coeff (.inl i) ≠ 0 := Finsupp.mem_support_iff.1 hv
      have heqi : i = i₀ := hunit i i₀ hi hi₀
      subst heqi
      simp [hu]
    | inr y => rfl
  rw [Ineq.Holds, Ineq.Holds, heq]

private theorem holds_mono_of_nonneg {E : Ineq (Fin m ⊕ Y)}
    (hpos : ∀ i : Fin m, 0 ≤ E.coeff (.inl i)) {u₁ u₂ : Fin m → Bool} (hu : u₁ ≤ u₂)
    (q : Y → Bool) (h1 : E.Holds (Sum.elim u₁ q)) : E.Holds (Sum.elim u₂ q) := by
  refine h1.trans ?_
  simp only [Ineq.lhs_eq_finsuppSum, Finsupp.sum]
  refine Finset.sum_le_sum fun v _ => ?_
  cases v with
  | inl i =>
    have hbi : (u₁ i).toInt ≤ (u₂ i).toInt := by
      have hi := hu i
      cases h1 : u₁ i <;> cases h2 : u₂ i <;> simp_all [Bool.le_iff_imp]
    exact mul_le_mul_of_nonneg_left hbi (hpos i)
  | inr y => exact le_rfl

private theorem holds_zero_shared_iff {E : Ineq (Fin m ⊕ Y)}
    (hzero : ∀ i : Fin m, E.coeff (.inl i) = 0)
    (u₁ u₂ : Fin m → Bool) (q : Y → Bool) :
    E.Holds (Sum.elim u₁ q) ↔ E.Holds (Sum.elim u₂ q) := by
  have heq : E.lhs (Sum.elim u₁ q) = E.lhs (Sum.elim u₂ q) := by
    simp only [Ineq.lhs_eq_finsuppSum, Finsupp.sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases v with
    | inl i => simp [hzero i]
    | inr y => rfl
  rw [Ineq.Holds, Ineq.Holds, heq]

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
    (E : Ineq (Fin m ⊕ Y)) (I : Ineq (Fin m ⊕ (Y ⊕ Z))) (u₀ : Fin m → Bool) : WithBot ℤ :=
  let S := suppYLeft E ∪ suppY I
  supWithBot (univ.filter fun q : S → Bool => E.bound ≤ E.lhs (Sum.elim u₀ (extendZero S q)))
    (fun q => negLhsY I (extendZero S q))

private noncomputable def semIneqAllMax [DecidableEq Y]
    (I : Ineq (Fin m ⊕ (Y ⊕ Z))) : WithBot ℤ :=
  supWithBot (univ : Finset (suppY I → Bool)) (fun q => negLhsY I (extendZero (suppY I) q))

private structure SemBinPremise {X : Type*} {k : ℕ} (I : Fin k → Ineq X) (j : Fin k) where
  i₁ : Fin k
  i₂ : Fin k
  lt₁ : i₁ < j
  lt₂ : i₂ < j
  sub : {σ | (I i₁).Holds σ} ∩ {σ | (I i₂).Holds σ} ⊆ {σ | (I j).Holds σ}

private noncomputable def semLineGate [DecidableEq Y]
    {ΓA : Set (Ineq (Fin m ⊕ Y))} (hpos : ∀ E ∈ ΓA, ∀ i : Fin m, 0 ≤ E.coeff (.inl i))
    (I : Fin k → Ineq (Fin m ⊕ (Y ⊕ Z))) (j : Fin k) : MonRealGate m (WithBot ℤ) j.val :=
  @dite _ (Nonempty (SemBinPremise I j)) (Classical.propDecidable _)
    (fun hd =>
      let p := Classical.choice hd
      .bin ⟨p.i₁.val, p.lt₁⟩ ⟨p.i₂.val, p.lt₂⟩
        (semIneqBinOp (I p.i₁) (I p.i₂) (I j))
        (semIneqBinOp_mono (I p.i₁) (I p.i₂) (I j)))
    (fun _ =>
      @dite _ (∃ E ∈ ΓA, SemanticDerivation.leftCylinder {σ | E.Holds σ} = {σ | (I j).Holds σ})
        (Classical.propDecidable _)
        (fun hA =>
          let E := hA.choose
          let hE := hA.choose_spec.1
          @dite _ (∃ i₀ : Fin m, E.coeff (.inl i₀) ≠ 0) (Classical.propDecidable _)
            (fun hex =>
              let i₀ := hex.choose
              .var i₀
                (semIneqLeftFilterMax E (I j) (unitIndicator i₀ false))
                (semIneqLeftFilterMax E (I j) (unitIndicator i₀ true))
                (supWithBot_mono _ fun q hq => mem_filter.2 ⟨mem_univ q,
                  holds_mono_of_nonneg (hpos E hE) (fun _ => by simp [unitIndicator]) _
                    (mem_filter.1 hq).2⟩))
            (fun _ => .const (semIneqLeftFilterMax E (I j) (fun _ => false))))
        (fun _ => .const (semIneqAllMax (I j))))

private noncomputable def semRefutationDAG [DecidableEq Y]
    {ΓA : Set (Ineq (Fin m ⊕ Y))} (hpos : ∀ E ∈ ΓA, ∀ i : Fin m, 0 ≤ E.coeff (.inl i))
    (I : Fin k → Ineq (Fin m ⊕ (Y ⊕ Z))) (j₀ : Fin k) : MonRealDAG m (WithBot ℤ) where
  size := k + 1
  hPos := Nat.zero_lt_succ k
  gates t :=
    if ht : t.val < k then
      semLineGate hpos I ⟨t.val, ht⟩
    else
      .unary ⟨j₀.val, Nat.lt_of_lt_of_le j₀.isLt (Nat.le_of_not_lt ht)⟩
        (semIneqFinalOp (I j₀)) (semIneqFinalOp_mono (I j₀))

private theorem binCount_semRefutationDAG_le [DecidableEq Y]
    {ΓA : Set (Ineq (Fin m ⊕ Y))} (hpos : ∀ E ∈ ΓA, ∀ i : Fin m, 0 ≤ E.coeff (.inl i))
    (I : Fin k → Ineq (Fin m ⊕ (Y ⊕ Z))) (j₀ : Fin k) :
    (semRefutationDAG hpos I j₀).binCount ≤ k := by
  unfold MonRealDAG.binCount
  change (List.finRange (k + 1)).countP (fun t : Fin (k + 1) =>
    ((semRefutationDAG hpos I j₀).gates t).isBin) ≤ k
  rw [List.finRange_succ_last, List.countP_append, List.countP_singleton]
  have hlast : ((semRefutationDAG hpos I j₀).gates (Fin.last k)).isBin = false := by
    have hdg : (semRefutationDAG hpos I j₀).gates (Fin.last k) =
        .unary ⟨j₀.val, j₀.isLt⟩ (semIneqFinalOp (I j₀)) (semIneqFinalOp_mono (I j₀)) := by
      change (semRefutationDAG hpos I j₀).gates ⟨k, Nat.lt_succ_self k⟩ = _
      exact dite_eq_right (Nat.lt_irrefl k)
    rw [hdg]
    rfl
  rw [hlast]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  exact List.countP_le_length.trans (by rw [List.length_map, List.length_finRange])

private def SemWireInv (ΓA : Set (Ineq (Fin m ⊕ Y))) (ΓB : Set (Ineq (Fin m ⊕ Z)))
    (I : Ineq (Fin m ⊕ (Y ⊕ Z))) (D : MonRealDAG m (WithBot ℤ)) (w : Fin D.size) : Prop :=
  (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → (negLhsY I q : WithBot ℤ) ≤ D.evalWire u w) ∧
  (∀ v r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) →
    ∀ M : ℤ, D.evalWire v w = (M : WithBot ℤ) → M + negLhsXZ I v r ≤ -I.bound)

private theorem semWireInv_bin [DecidableEq Y]
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {I : Fin k → Ineq (Fin m ⊕ (Y ⊕ Z))} {D : MonRealDAG m (WithBot ℤ)}
    {j : Fin k} {w : Fin D.size} (hwj : w.val = j.val)
    (p : SemBinPremise I j)
    (hgate : D.gates w =
      .bin ⟨p.i₁.val, hwj ▸ p.lt₁⟩ ⟨p.i₂.val, hwj ▸ p.lt₂⟩
        (semIneqBinOp (I p.i₁) (I p.i₂) (I j)) (semIneqBinOp_mono (I p.i₁) (I p.i₂) (I j)))
    (h1 : SemWireInv ΓA ΓB (I p.i₁) D ⟨p.i₁.val, Nat.lt_trans (hwj ▸ p.lt₁) w.isLt⟩)
    (h2 : SemWireInv ΓA ΓB (I p.i₂) D ⟨p.i₂.val, Nat.lt_trans (hwj ▸ p.lt₂) w.isLt⟩) :
    SemWireInv ΓA ΓB (I j) D w := by
  set S := suppY (I p.i₁) ∪ suppY (I p.i₂) ∪ suppY (I j)
  constructor
  · intro u q hq
    rw [D.evalWire_bin u w _ _ _ _ hgate]
    obtain ⟨u₁, hv1, hu1⟩ := exists_coe_of_coe_le (h1.1 u q hq)
    obtain ⟨u₂, hv2, hu2⟩ := exists_coe_of_coe_le (h2.1 u q hq)
    rw [hv1, hv2]
    change _ ≤ supWithBot
      (univ.filter fun q : S → Bool =>
        negLhsY (I p.i₁) (extendZero S q) ≤ u₁ ∧ negLhsY (I p.i₂) (extendZero S q) ≤ u₂)
      (fun q => negLhsY (I j) (extendZero S q))
    have he1 := negLhsY_extendZero_restrict (S := S)
      (subset_union_left.trans subset_union_left) q
    have he2 := negLhsY_extendZero_restrict (S := S)
      (subset_union_right.trans subset_union_left) q
    have he3 := negLhsY_extendZero_restrict (S := S) subset_union_right q
    rw [← he3]
    exact coe_le_supWithBot (f := fun q => negLhsY (I j) (extendZero S q))
      (mem_filter.2 ⟨mem_univ (restrictTo S q), he1.symm ▸ hu1, he2.symm ▸ hu2⟩)
  · intro v r hr M hM
    rw [D.evalWire_bin v w _ _ _ _ hgate] at hM
    cases hv1 : D.evalWire v ⟨p.i₁.val, Nat.lt_trans (hwj ▸ p.lt₁) w.isLt⟩ with
    | bot =>
      rw [hv1] at hM
      exact absurd hM.symm WithBot.coe_ne_bot
    | coe u₁ =>
      cases hv2 : D.evalWire v ⟨p.i₂.val, Nat.lt_trans (hwj ▸ p.lt₂) w.isLt⟩ with
      | bot =>
        rw [hv1, hv2] at hM
        exact absurd hM.symm WithBot.coe_ne_bot
      | coe u₂ =>
        rw [hv1, hv2] at hM
        change supWithBot
          (univ.filter fun q : S → Bool =>
            negLhsY (I p.i₁) (extendZero S q) ≤ u₁ ∧ negLhsY (I p.i₂) (extendZero S q) ≤ u₂)
          (fun q => negLhsY (I j) (extendZero S q)) = (M : WithBot ℤ) at hM
        obtain ⟨q', hqf, hMq⟩ := exists_le_of_supWithBot_eq_coe hM
        obtain ⟨_, hc1, hc2⟩ := mem_filter.1 hqf
        have hb1 := h1.2 v r hr u₁ hv1
        have hb2 := h2.2 v r hr u₂ hv2
        have hs1 : (I p.i₁).Holds (Sum.elim v (Sum.elim (extendZero S q') r)) :=
          (holds_iff_negLhs (I p.i₁) v (extendZero S q') r).2 (by omega)
        have hs2 : (I p.i₂).Holds (Sum.elim v (Sum.elim (extendZero S q') r)) :=
          (holds_iff_negLhs (I p.i₂) v (extendZero S q') r).2 (by omega)
        have hle := (holds_iff_negLhs (I j) v (extendZero S q') r).1 (p.sub ⟨hs1, hs2⟩)
        omega

private theorem semWireInv_left_var [DecidableEq Y]
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {E : Ineq (Fin m ⊕ Y)} {Ij : Ineq (Fin m ⊕ (Y ⊕ Z))} {D : MonRealDAG m (WithBot ℤ)}
    {w : Fin D.size} {i₀ : Fin m} {hle}
    (hE : E ∈ ΓA)
    (hEqCyl : SemanticDerivation.leftCylinder {σ | E.Holds σ} = {σ | Ij.Holds σ})
    (hunit : ∀ i₁ i₂ : Fin m, E.coeff (.inl i₁) ≠ 0 → E.coeff (.inl i₂) ≠ 0 → i₁ = i₂)
    (hi₀ : E.coeff (.inl i₀) ≠ 0)
    (hgate : D.gates w =
      .var i₀ (semIneqLeftFilterMax E Ij (unitIndicator i₀ false))
        (semIneqLeftFilterMax E Ij (unitIndicator i₀ true)) hle) :
    SemWireInv ΓA ΓB Ij D w := by
  set S := suppYLeft E ∪ suppY Ij
  have hite_ind (z : Fin m → Bool) :
      (if z i₀ then semIneqLeftFilterMax E Ij (unitIndicator i₀ true)
       else semIneqLeftFilterMax E Ij (unitIndicator i₀ false)) =
        semIneqLeftFilterMax E Ij (unitIndicator i₀ (z i₀)) := by
    cases z i₀ <;> rfl
  have hind_self (z : Fin m → Bool) : z i₀ = unitIndicator i₀ (z i₀) i₀ := by
    simp [unitIndicator]
  constructor
  · intro u q hq
    rw [D.evalWire_var u w i₀ _ _ _ hgate, hite_ind]
    change _ ≤ supWithBot
      (univ.filter fun q : S → Bool =>
        E.bound ≤ E.lhs (Sum.elim (unitIndicator i₀ (u i₀)) (extendZero S q)))
      (fun q => negLhsY Ij (extendZero S q))
    have hEu : E.Holds (Sum.elim (unitIndicator i₀ (u i₀)) (extendZero S (restrictTo S q))) :=
      (holds_extendZero_restrict subset_union_left _ q).2
        ((holds_unit_eq_of_coord hunit hi₀ (hind_self u) q).1 (hq E hE))
    rw [← negLhsY_extendZero_restrict (S := S) subset_union_right q]
    exact coe_le_supWithBot (f := fun q => negLhsY Ij (extendZero S q))
      (mem_filter.2 ⟨mem_univ (restrictTo S q), hEu⟩)
  · intro v r _ M hM
    rw [D.evalWire_var v w i₀ _ _ _ hgate, hite_ind] at hM
    change supWithBot
      (univ.filter fun q : S → Bool =>
        E.bound ≤ E.lhs (Sum.elim (unitIndicator i₀ (v i₀)) (extendZero S q)))
      (fun q => negLhsY Ij (extendZero S q)) = (M : WithBot ℤ) at hM
    obtain ⟨q', hqf, hMq⟩ := exists_le_of_supWithBot_eq_coe hM
    have hEv : E.Holds (Sum.elim v (extendZero S q')) :=
      (holds_unit_eq_of_coord hunit hi₀ (hind_self v) _).2 (mem_filter.1 hqf).2
    have hmemC : Sum.elim v (Sum.elim (extendZero S q') r) ∈
        SemanticDerivation.leftCylinder {σ | E.Holds σ} :=
      SemanticDerivation.mem_leftCylinder.2 hEv
    rw [hEqCyl] at hmemC
    have hle := (holds_iff_negLhs Ij v (extendZero S q') r).1 hmemC
    omega

private theorem semWireInv_left_const [DecidableEq Y]
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {E : Ineq (Fin m ⊕ Y)} {Ij : Ineq (Fin m ⊕ (Y ⊕ Z))} {D : MonRealDAG m (WithBot ℤ)}
    {w : Fin D.size} (hE : E ∈ ΓA)
    (hEqCyl : SemanticDerivation.leftCylinder {σ | E.Holds σ} = {σ | Ij.Holds σ})
    (hzero : ∀ i : Fin m, E.coeff (.inl i) = 0)
    (hgate : D.gates w = .const (semIneqLeftFilterMax E Ij (fun _ => false))) :
    SemWireInv ΓA ΓB Ij D w := by
  set S := suppYLeft E ∪ suppY Ij
  constructor
  · intro u q hq
    rw [D.evalWire_const u w _ hgate]
    change _ ≤ supWithBot
      (univ.filter fun q : S → Bool => E.bound ≤ E.lhs (Sum.elim (fun _ => false) (extendZero S q)))
      (fun q => negLhsY Ij (extendZero S q))
    have hEu : E.Holds (Sum.elim (fun _ => false) (extendZero S (restrictTo S q))) :=
      (holds_extendZero_restrict subset_union_left _ q).2
        ((holds_zero_shared_iff hzero u (fun _ => false) q).1 (hq E hE))
    rw [← negLhsY_extendZero_restrict (S := S) subset_union_right q]
    exact coe_le_supWithBot (f := fun q => negLhsY Ij (extendZero S q))
      (mem_filter.2 ⟨mem_univ (restrictTo S q), hEu⟩)
  · intro v r _ M hM
    rw [D.evalWire_const v w _ hgate] at hM
    change supWithBot
      (univ.filter fun q : S → Bool => E.bound ≤ E.lhs (Sum.elim (fun _ => false) (extendZero S q)))
      (fun q => negLhsY Ij (extendZero S q)) = (M : WithBot ℤ) at hM
    obtain ⟨q', hqf, hMq⟩ := exists_le_of_supWithBot_eq_coe hM
    have hEv : E.Holds (Sum.elim v (extendZero S q')) :=
      (holds_zero_shared_iff hzero v (fun _ => false) _).2 (mem_filter.1 hqf).2
    have hmemC : Sum.elim v (Sum.elim (extendZero S q') r) ∈
        SemanticDerivation.leftCylinder {σ | E.Holds σ} :=
      SemanticDerivation.mem_leftCylinder.2 hEv
    rw [hEqCyl] at hmemC
    have hle := (holds_iff_negLhs Ij v (extendZero S q') r).1 hmemC
    omega

private theorem semWireInv_other [DecidableEq Y]
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {Ij : Ineq (Fin m ⊕ (Y ⊕ Z))} {D : MonRealDAG m (WithBot ℤ)} {w : Fin D.size}
    (hgate : D.gates w = .const (semIneqAllMax Ij))
    (hhold : ∀ v q r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) → Ij.Holds (Sum.elim v (Sum.elim q r))) :
    SemWireInv ΓA ΓB Ij D w := by
  constructor
  · intro u q _
    rw [D.evalWire_const u w _ hgate]
    dsimp only [semIneqAllMax]
    rw [← negLhsY_extendZero_restrict (S := suppY Ij) subset_rfl q]
    exact coe_le_supWithBot (f := fun q => negLhsY Ij (extendZero (suppY Ij) q))
      (mem_univ (restrictTo (suppY Ij) q))
  · intro v r hr M hM
    rw [D.evalWire_const v w _ hgate] at hM
    dsimp only [semIneqAllMax] at hM
    obtain ⟨q', _, hMq⟩ := exists_le_of_supWithBot_eq_coe hM
    have hle := (holds_iff_negLhs Ij v (extendZero (suppY Ij) q') r).1 (hhold v _ r hr)
    omega

private theorem semWireInv_semRefutationDAG [DecidableEq Y]
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {I : Fin k → Ineq (Fin m ⊕ (Y ⊕ Z))}
    (hder : IsSemanticDerivation
      (SemanticDerivation.initSets
        ((fun E : Ineq (Fin m ⊕ Y) => {σ | E.Holds σ}) '' ΓA)
        ((fun F : Ineq (Fin m ⊕ Z) => {σ | F.Holds σ}) '' ΓB))
      (fun j => {σ | (I j).Holds σ}))
    (hpos : ∀ E ∈ ΓA, ∀ i : Fin m, 0 ≤ E.coeff (.inl i))
    (hunit : ∀ E ∈ ΓA, ∀ i₁ i₂ : Fin m,
      E.coeff (.inl i₁) ≠ 0 → E.coeff (.inl i₂) ≠ 0 → i₁ = i₂)
    (j₀ : Fin k) (t : ℕ) (ht : t < k) :
    SemWireInv ΓA ΓB (I ⟨t, ht⟩) (semRefutationDAG hpos I j₀) ⟨t, Nat.lt_succ_of_lt ht⟩ := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    let D := semRefutationDAG hpos I j₀
    let j : Fin k := ⟨t, ht⟩
    let w : Fin D.size := ⟨t, Nat.lt_succ_of_lt ht⟩
    have hgate : D.gates w = semLineGate hpos I j := dite_eq_left ht
    dsimp only [semLineGate] at hgate
    by_cases hd : Nonempty (SemBinPremise I j)
    · rw [dite_eq_left hd] at hgate
      set p := Classical.choice hd
      exact semWireInv_bin rfl p hgate (ih p.i₁.val p.lt₁ p.i₁.isLt) (ih p.i₂.val p.lt₂ p.i₂.isLt)
    · rw [dite_eq_right hd] at hgate
      by_cases hA : ∃ E ∈ ΓA,
          SemanticDerivation.leftCylinder {σ | E.Holds σ} = {σ | (I j).Holds σ}
      · rw [dite_eq_left hA] at hgate
        by_cases hex : ∃ i₀ : Fin m, hA.choose.coeff (.inl i₀) ≠ 0
        · rw [dite_eq_left hex] at hgate
          exact semWireInv_left_var hA.choose_spec.1 hA.choose_spec.2
            (hunit _ hA.choose_spec.1) hex.choose_spec hgate
        · rw [dite_eq_right hex] at hgate
          exact semWireInv_left_const hA.choose_spec.1 hA.choose_spec.2
            (fun i => Classical.byContradiction fun hne => hex ⟨i, hne⟩) hgate
      · rw [dite_eq_right hA] at hgate
        refine semWireInv_other hgate fun v q r hr => ?_
        rcases hder j with (⟨_, ⟨E, hE, rfl⟩, hSC⟩ | ⟨_, ⟨F, hF, rfl⟩, hSC⟩) | huniv |
            ⟨i₁, i₂, lt₁, lt₂, sub⟩
        · exact absurd ⟨E, hE, hSC⟩ hA
        · have hmem : Sum.elim v (Sum.elim q r) ∈
              SemanticDerivation.rightCylinder {σ | F.Holds σ} :=
            SemanticDerivation.mem_rightCylinder.2 (hr F hF)
          rwa [hSC] at hmem
        · change Sum.elim v (Sum.elim q r) ∈ {σ | (I j).Holds σ}
          dsimp only at huniv
          rw [huniv]
          trivial
        · exact absurd ⟨⟨i₁, i₂, lt₁, lt₂, sub⟩⟩ hd

/-- Unit-shared-support monotone `WithBot ℤ` interpolation step for canonical
`Cslib.Logic.PL.IsSemanticRefutation` over arbitrary integer linear inequalities (for `ΓA` axioms
mentioning at most one shared variable, as in clique–coloring formulas, giving `D.binCount ≤ k`
directly; this is the unit-support step supporting the Clique–Coloring lower bound below, not
general monotone feasible interpolation for multi-variable positive-shared `ΓA` axioms)
[FilmusHrubesLauria2016], [Pudlak1997], [Krajicek1997]. Given any canonical `k`-line semantic
refutation of `ΓA(x, y)` and `ΓB(x, z)` whose lines are `{σ | (I j).Holds σ}` for arbitrary
unbounded-coefficient `I : Fin k → Ineq (Fin m ⊕ (Y ⊕ Z))`, where every `E ∈ ΓA` has nonnegative
shared coefficients (`hpos`) supported on at most one shared variable (`hunit`), there exists
`D : MonRealDAG m (WithBot ℤ)` with `D.binCount ≤ k` separating `ΓA`-extendible inputs
(`((0 : ℤ) : WithBot ℤ) ≤ D.eval u`) from `ΓB`-extendible inputs
(`¬ ((0 : ℤ) : WithBot ℤ) ≤ D.eval v`). -/
public theorem IsSemanticRefutation.exists_monRealDAG_optInt_of_unitSupport
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {I : Fin k → Ineq (Fin m ⊕ (Y ⊕ Z))}
    (h : IsSemanticRefutation
      (SemanticDerivation.initSets
        ((fun E : Ineq (Fin m ⊕ Y) => {σ | E.Holds σ}) '' ΓA)
        ((fun F : Ineq (Fin m ⊕ Z) => {σ | F.Holds σ}) '' ΓB))
      (fun j => {σ | (I j).Holds σ}))
    (hpos : ∀ E ∈ ΓA, ∀ i : Fin m, 0 ≤ E.coeff (.inl i))
    (hunit : ∀ E ∈ ΓA, ∀ i₁ i₂ : Fin m,
      E.coeff (.inl i₁) ≠ 0 → E.coeff (.inl i₂) ≠ 0 → i₁ = i₂) :
    ∃ D : MonRealDAG m (WithBot ℤ),
      D.binCount ≤ k ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) →
        ((0 : ℤ) : WithBot ℤ) ≤ D.eval u) ∧
      (∀ v r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) →
        ¬ ((0 : ℤ) : WithBot ℤ) ≤ D.eval v) := by
  classical
  obtain ⟨hder, j₀, hj₀⟩ := h
  let D := semRefutationDAG hpos I j₀
  have hinv := semWireInv_semRefutationDAG hder hpos hunit j₀ j₀.val j₀.isLt
  simp only [Fin.eta] at hinv
  have hgate_top : D.gates ⟨k, Nat.lt_succ_self k⟩ =
      .unary ⟨j₀.val, j₀.isLt⟩ (semIneqFinalOp (I j₀)) (semIneqFinalOp_mono (I j₀)) :=
    dite_eq_right (Nat.lt_irrefl k)
  refine ⟨D, binCount_semRefutationDAG_le hpos I j₀, fun u q hq => ?_, fun v r hr hle => ?_⟩
  · change ((0 : ℤ) : WithBot ℤ) ≤ D.evalWire u ⟨k, Nat.lt_succ_self k⟩
    rw [D.evalWire_unary u ⟨k, Nat.lt_succ_self k⟩ ⟨j₀.val, j₀.isLt⟩ _ _ hgate_top]
    obtain ⟨val, hv, hval⟩ := exists_coe_of_coe_le (hinv.1 u q hq)
    rw [hv]
    have hex : ∃ q : Y → Bool, negLhsY (I j₀) q ≤ val := ⟨q, hval⟩
    simp only [semIneqFinalOp, hex, ↓reduceIte, le_rfl]
  · change ((0 : ℤ) : WithBot ℤ) ≤ D.evalWire v ⟨k, Nat.lt_succ_self k⟩ at hle
    rw [D.evalWire_unary v ⟨k, Nat.lt_succ_self k⟩ ⟨j₀.val, j₀.isLt⟩ _ _ hgate_top] at hle
    cases hv : D.evalWire v ⟨j₀.val, Nat.lt_succ_of_lt j₀.isLt⟩ with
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
`IsSemanticRefutation.exists_monRealDAG_optInt_of_unitSupport` (even when `ΓA` has unit shared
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
