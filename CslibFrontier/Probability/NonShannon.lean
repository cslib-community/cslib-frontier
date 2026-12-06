/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Topology.Basic
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Copy Lemma and non-Shannon information inequalities

Shannon-type information inequalities are the nonnegative linear combinations of monotonicity
and submodularity of finite Shannon entropy; their feasible region on `n` random variables is the
polymatroid cone `Γ_n` (`IsPolymatroid`). The region of entropy vectors realized by finite-alphabet
random variables is `EntropicRegion n` (`Γ*_n`), and its topological closure is
`AlmostEntropicCone n` (`closure (Γ*_n)`).

For `n ≥ 4`, the inclusion `closure (Γ*_n) ⊆ Γ_n` is strict. Starting from the **Copy Lemma**
(`condCopy`, lifted to finite tuples as `copyTuple`; Lemma 2 of [DoughertyFreilingZeger2011],
p. 3), which adjoins an independent conditional copy of a random variable given a conditioning
variable, this file proves:

* **Zhang–Yeung non-Shannon inequality** (`zhangYeung_ineq_entropic`,
  `zhangYeung_ineq_almostEntropic`, `zhangYeung_ineq_pmf`, and `zhangYeungExpr_eq_classic`):
  Theorem 3, eqs. (20)–(21) (p. 1442) of [ZhangYeung1998], under the variable map
  `(X, Y, Z, U) = (A, B, C, D)`, for finite-alphabet `PMF`s (the paper states "discrete" random
  variables).
* **Matúš's first infinite non-Shannon family** (`matusFirst_ineq_entropic`,
  `matusFirst_ineq_almostEntropic`): Section IX, eq. (80) (p. 20) of
  [DoughertyFreilingZeger2011] (quoting [Matus2007], Corollary 3, formula (4)), under
  `(A, B, C, D)_DFZ = (C, D, A, B)`. At `s = 0` this reduces to `0 ≤ I(A; D | C)`; at `s = 1` it
  gives Zhang–Yeung; at `s = 2` it matches eq. (37) (Section V, p. 8) / eq. (82) (Section IX,
  p. 21) of [DoughertyFreilingZeger2011] (from [DoughertyFreilingZeger2006]).
* **Matúš's five-variable infinite non-Shannon family and second four-variable infinite family**
  (`matusFiveExpr`, `matusFiveAltExpr`, `matusFive_ineq_entropic`, `matusFiveAlt_ineq_entropic`,
  `matusFive_ineq_almostEntropic`, `matusFiveAlt_ineq_almostEntropic`, `matusSecondExpr`,
  `matusSecondExpr_eq_classic`, `matusSecond_ineq_entropic`, `matusSecond_ineq_almostEntropic`):
  Section 9, Theorem 22, eq. (29) (p. 34) of [CsirmazCsirmaz2025] (crediting [Matus2007]), whose
  specializations `Z = A` and `Z = B` under `(A, B, C, D)_DFZ = (C, D, A, B)` recover
  `matusFirstExpr` (eq. (80), p. 20) and Matúš's second infinite list `matusSecondExpr`
  (Section IX, eq. (81), p. 21 of [DoughertyFreilingZeger2011], matching Theorem 5 eq. (38) on
  p. 9 at `s = 2` and Theorem 6 eq. (48) on p. 10 at `s = 3` after swapping `C` and `D`).
* **Dougherty–Freiling–Zeger Rule [2] infinite non-Shannon family** (`dfzRule2_ineq_entropic`,
  `dfzRule2_ineq_almostEntropic`): Section XI (p. 36) of [DoughertyFreilingZeger2011] (iterating
  Rule [2] from `0 ≤ I(A; B | C)`), under `(A, B, C, D)_DFZ = (C, D, A, B)`. At `s = 1` this
  coincides with Zhang–Yeung (`dfzRule2Expr_one_eq_zhangYeung`); at `s = 2` it matches eq. (40)
  (Section V, p. 8) of [DoughertyFreilingZeger2011].
* **Strict separation `closure (Γ*_n) ≠ Γ_n` for all `n ≥ 4`** (`vamos4Vec`,
  `vamos4Vec_isPolymatroid`, `zhangYeungExpr_vamos4Vec`, `matusSecondExpr_vamos4Vec`,
  `vamos4Vec_not_mem_almostEntropic`, and `almostEntropicCone_ne_polymatroids`): Theorem 4,
  eq. (26) (p. 1443) of [ZhangYeung1998], using the 4-variable witness with scale `a = 1` and
  `(X, Y, Z, U) = (0, 1, 2, 3)`, lifted to `n ≥ 4`.

The closed convex cone structure and non-polyhedrality of `AlmostEntropicCone n` (`n ≥ 4`) are
formalized in `CslibFrontier.Probability.AlmostEntropicCone`.

## Main definitions

* `Cslib.Probability.PMF.condCopy`: conditional copy of the middle variable given the first.
* `Cslib.Probability.PMF.copyTuple`: tuple-level Copy Lemma adjoining a conditional copy of `U`
  given `C`.
* `Cslib.Probability.PMF.entVec`: entropy vector `S ↦ H(X_S)` of a finite tuple of random
  variables.
* `Cslib.Probability.PMF.IsPolymatroid`: Shannon polymatroid cone `Γ_n`.
* `Cslib.Probability.PMF.EntropicRegion`, `Cslib.Probability.PMF.AlmostEntropicCone`: `Γ*_n` and
  `closure (Γ*_n)`.
* `Cslib.Probability.PMF.ingletonExpr`, `Cslib.Probability.PMF.zhangYeungExpr`,
  `Cslib.Probability.PMF.dfzRule2Expr`, `Cslib.Probability.PMF.matusFirstExpr`,
  `Cslib.Probability.PMF.matusSecondExpr`, `Cslib.Probability.PMF.matusFiveExpr`,
  `Cslib.Probability.PMF.matusFiveAltExpr`: linear information expressions on entropy vectors.
* `Cslib.Probability.PMF.vamos4Vec`, `Cslib.Probability.PMF.vamosVec`: separating polymatroids in
  `Γ_n \ closure (Γ*_n)` for `n = 4` and `n ≥ 4`.

## Main results

* `Cslib.Probability.PMF.condCopy_map_orig`, `.condCopy_map_copy`,
  `.condMutualInfo_condCopy_eq_zero`: the Copy Lemma.
* `Cslib.Probability.PMF.entVec_isPolymatroid`: every finite tuple's entropy vector is a
  polymatroid.
* `Cslib.Probability.PMF.dfzRule2_ineq_entropic`, `.dfzRule2_ineq_almostEntropic`: DFZ Rule [2]
  infinite non-Shannon family.
* `Cslib.Probability.PMF.matusFirst_ineq_entropic`, `.matusFirst_ineq_almostEntropic`: Matúš's
  first infinite non-Shannon family.
* `Cslib.Probability.PMF.matusFive_ineq_entropic`, `.matusFiveAlt_ineq_entropic`,
  `.matusFive_ineq_almostEntropic`, `.matusFiveAlt_ineq_almostEntropic`: Matúš's five-variable
  infinite non-Shannon family.
* `Cslib.Probability.PMF.matusSecond_ineq_entropic`, `.matusSecond_ineq_almostEntropic`: Matúš's
  second infinite non-Shannon family.
* `Cslib.Probability.PMF.zhangYeung_ineq_entropic`, `.zhangYeung_ineq_almostEntropic`,
  `.zhangYeung_ineq_pmf`: the Zhang–Yeung non-Shannon inequality.
* `Cslib.Probability.PMF.vamos4Vec_not_mem_almostEntropic`,
  `Cslib.Probability.PMF.almostEntropicCone_ne_polymatroids`: strict separation
  `closure (Γ*_n) ≠ Γ_n` for all `n ≥ 4`.

## References

* [Z. Zhang and R. W. Yeung, *On characterization of entropy function via information
  inequalities*][ZhangYeung1998], Section II, Theorem 3 (eqs. (20)–(21), p. 1442) and Theorem 4
  (eq. (26), p. 1443).
* [R. Dougherty, C. Freiling, and K. Zeger, *Non-Shannon Information Inequalities in Four Random
  Variables*][DoughertyFreilingZeger2011], arXiv:1104.3602v1, Section II Lemma 2 (p. 3),
  Section V eqs. (37)–(38) and (40) (pp. 8–9), Section VI eq. (48) (p. 10), Section IX
  eqs. (80)–(82) (pp. 20–21), and Section XI (p. 36).
* [E. P. Csirmaz and L. Csirmaz, *Information Inequalities for Five Random
  Variables*][CsirmazCsirmaz2025], arXiv:2512.23316v2, Section 9, Theorem 22, eq. (29) (p. 34).
* [R. Dougherty, C. Freiling, and K. Zeger, *Six New Non-Shannon Information
  Inequalities*][DoughertyFreilingZeger2006] (consulted via [DoughertyFreilingZeger2011]).
* [F. Matúš, *Infinitely Many Information Inequalities*][Matus2007] (consulted via
  [DoughertyFreilingZeger2011], Section IX, eqs. (80)–(81), and [CsirmazCsirmaz2025], Section 9,
  Theorem 22).
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-! ### Section 1: The Copy Lemma -/

section CopyLemma

variable {α β γ : Type*}

/-- Given a joint law `P` of `(C, A, B)`, `condCopy P` samples `(c, a, b) ∼ P` and then draws an
independent copy `a'` of `A` from the conditional distribution of `A` given `C = c`
([DoughertyFreilingZeger2011], Section II, Lemma 2, p. 3, with
`(C, A, B, A')_Lean = ((A, B), C, D, R)_DFZ`). -/
@[expose] noncomputable def condCopy (P : PMF (α × β × γ)) : PMF (α × β × γ × β) :=
  P.bind fun ⟨c, a, b⟩ =>
    (conditionalSnd (P.map fun ⟨c', a', _⟩ => (c', a')) c).map fun a' => (c, a, b, a')

/-- Pointwise mass formula for the conditional copy: `(c, a, b, a')` receives mass
`P (c, a, b) * P(A = a' | C = c)`. -/
theorem condCopy_apply (P : PMF (α × β × γ)) (c : α) (a : β) (b : γ) (a' : β) :
    condCopy P (c, a, b, a') =
      P (c, a, b) * conditionalSnd (P.map fun ⟨c', a', _⟩ => (c', a')) c a' := by
  let e : ((α × β × γ) × β) ≃ (α × β × γ × β) :=
    { toFun := fun ⟨⟨c, a, b⟩, a'⟩ => (c, a, b, a')
      invFun := fun ⟨c, a, b, a'⟩ => ((c, a, b), a')
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hlaw : condCopy P =
      (P.bind fun t =>
        (conditionalSnd (P.map fun ⟨c', a', _⟩ => (c', a')) t.1).map (t, ·)).map e := by
    simp only [condCopy, PMF.map_bind, PMF.map_comp, Function.comp_def, e]
    rfl
  rw [hlaw, map_equiv_apply, bind_map_prodMk_apply]
  rfl

/-- Projecting `condCopy P` onto the original coordinates `(C, A, B)` recovers `P`. -/
theorem condCopy_map_orig (P : PMF (α × β × γ)) :
    (condCopy P).map (fun ⟨c, a, b, _⟩ => (c, a, b)) = P := by
  simp only [condCopy, PMF.map_bind, PMF.map_comp, Function.comp_def]
  change P.bind (fun t => (conditionalSnd _ t.1).map (Function.const β t)) = P
  simp only [PMF.map_const, PMF.bind_pure]

/-- Projecting `condCopy P` onto `(C, A')` recovers the `(C, A)` marginal of `P`
([DoughertyFreilingZeger2011], Lemma 2, property C1, p. 3). -/
theorem condCopy_map_copy (P : PMF (α × β × γ)) :
    (condCopy P).map (fun ⟨c, _, _, a'⟩ => (c, a')) = P.map (fun ⟨c, a, _⟩ => (c, a)) := by
  calc (condCopy P).map (fun ⟨c, _, _, a'⟩ => (c, a'))
    _ = P.bind (fun t =>
          (conditionalSnd (P.map fun ⟨c', a', _⟩ => (c', a')) t.1).map (t.1, ·)) := by
          simp only [condCopy, PMF.map_bind, PMF.map_comp, Function.comp_def]
    _ = (P.map Prod.fst).bind
          (fun c => (conditionalSnd (P.map fun ⟨c', a', _⟩ => (c', a')) c).map (c, ·)) := by
          rw [PMF.bind_map]
          rfl
    _ = ((P.map fun ⟨c', a', _⟩ => (c', a')).map Prod.fst).bind
          (fun c => (conditionalSnd (P.map fun ⟨c', a', _⟩ => (c', a')) c).map (c, ·)) := by
          rw [PMF.map_comp]
          rfl
    _ = P.map (fun ⟨c, a, _⟩ => (c, a)) := bind_conditionalSnd _

/-- In `condCopy P`, the copy `A'` is conditionally independent of `(A, B)` given `C`:
`I((A, B); A' | C) = 0` ([DoughertyFreilingZeger2011], Lemma 2, property C2, p. 3). -/
theorem condMutualInfo_condCopy_eq_zero [Finite α] [Finite β] [Finite γ]
    (P : PMF (α × β × γ)) :
    condMutualInfo ((condCopy P).map fun ⟨c, a, b, a'⟩ => (c, (a, b), a')) = 0 := by
  refine condMutualInfo_eq_zero_of_apply_eq_mul _
    (fun c ab => P (c, ab.1, ab.2))
    (fun c a' => conditionalSnd (P.map fun ⟨c', a', _⟩ => (c', a')) c a') ?_
  intro c ⟨a, b⟩ a'
  let e : (α × β × γ × β) ≃ (α × (β × γ) × β) :=
    { toFun := fun ⟨c, a, b, a'⟩ => (c, (a, b), a')
      invFun := fun ⟨c, ⟨a, b⟩, a'⟩ => (c, a, b, a')
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (map_equiv_apply (condCopy P) e (c, (a, b), a')).trans (condCopy_apply P c a b a')

private theorem condCopy_support_orig {P : PMF (α × β × γ)} {t : α × β × γ × β}
    (ht : t ∈ (condCopy P).support) : (t.1, t.2.1, t.2.2.1) ∈ P.support := by
  by_contra h
  rw [PMF.mem_support_iff] at ht h
  push Not at h
  exact ht (by rw [condCopy_apply, h, zero_mul])

end CopyLemma

/-! ### Section 2: Polymatroids, Entropy Vectors, and Information Expressions -/

section Polymatroids

/-- Shannon polymatroid cone `Γ_n`: normalized, monotone, submodular real functions on
`Finset (Fin n)`. -/
structure IsPolymatroid {n : ℕ} (h : Finset (Fin n) → ℝ) : Prop where
  /-- Empty set has zero entropy. -/
  empty_eq : h ∅ = 0
  /-- Monotonicity: `S ⊆ T → h S ≤ h T`. -/
  mono : ∀ {S T : Finset (Fin n)}, S ⊆ T → h S ≤ h T
  /-- Submodularity: `h (S ∪ T) + h (S ∩ T) ≤ h S + h T`. -/
  submod : ∀ S T : Finset (Fin n), h (S ∪ T) + h (S ∩ T) ≤ h S + h T

/-- Mutual information `I_h(A; B) = h(A) + h(B) - h(A ∪ B)` of two coordinate sets under an
entropy vector `h`. -/
@[expose] def vecMutualInfo {n : ℕ} (h : Finset (Fin n) → ℝ) (A B : Finset (Fin n)) : ℝ :=
  h A + h B - h (A ∪ B)

/-- Conditional mutual information `I_h(A; B | C) = h(A ∪ C) + h(B ∪ C) - h(C) - h(A ∪ B ∪ C)`
under an entropy vector `h`. -/
@[expose] def vecCondMutualInfo {n : ℕ} (h : Finset (Fin n) → ℝ) (A B C : Finset (Fin n)) : ℝ :=
  h (A ∪ C) + h (B ∪ C) - h C - h (A ∪ B ∪ C)

private theorem vecCondMutualInfo_comm {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C : Finset (Fin n)) :
    vecCondMutualInfo h A B C = vecCondMutualInfo h B A C := by
  unfold vecCondMutualInfo
  rw [Finset.union_comm A B]
  ring

namespace IsPolymatroid

variable {n : ℕ} {h : Finset (Fin n) → ℝ}

theorem nonneg (hh : IsPolymatroid h) (S : Finset (Fin n)) : 0 ≤ h S := by
  have := hh.mono (Finset.empty_subset S)
  rwa [hh.empty_eq] at this

theorem add {h₁ h₂ : Finset (Fin n) → ℝ} (h1 : IsPolymatroid h₁) (h2 : IsPolymatroid h₂) :
    IsPolymatroid (fun S => h₁ S + h₂ S) where
  empty_eq := by simp [h1.empty_eq, h2.empty_eq]
  mono hST := add_le_add (h1.mono hST) (h2.mono hST)
  submod S T := by linarith [h1.submod S T, h2.submod S T]

theorem smul {c : ℝ} (hc : 0 ≤ c) (hh : IsPolymatroid h) :
    IsPolymatroid (fun S => c * h S) where
  empty_eq := by simp [hh.empty_eq]
  mono hST := mul_le_mul_of_nonneg_left (hh.mono hST) hc
  submod S T := by nlinarith [hh.submod S T]

theorem vecCondMutualInfo_nonneg (hh : IsPolymatroid h) (A B C : Finset (Fin n)) :
    0 ≤ vecCondMutualInfo h A B C := by
  have hsub := hh.submod (A ∪ C) (B ∪ C)
  have hu : (A ∪ C) ∪ (B ∪ C) = A ∪ B ∪ C := by
    ext x
    simp only [Finset.mem_union]
    tauto
  have hle : h C ≤ h ((A ∪ C) ∩ (B ∪ C)) :=
    hh.mono (Finset.subset_inter Finset.subset_union_right Finset.subset_union_right)
  rw [hu] at hsub
  unfold vecCondMutualInfo
  linarith

private theorem vecCondMutualInfo_mono_left (hh : IsPolymatroid h) {X X' Y Z : Finset (Fin n)}
    (hX : X ⊆ X') :
    vecCondMutualInfo h X Y Z ≤ vecCondMutualInfo h X' Y Z := by
  have hsub := hh.submod (X' ∪ Z) (X ∪ Y ∪ Z)
  have hu : (X' ∪ Z) ∪ (X ∪ Y ∪ Z) = X' ∪ Y ∪ Z := by
    ext x
    simp only [Finset.mem_union]
    exact ⟨fun hx => by rcases hx with (h | h) | ((h | h) | h) <;> tauto,
      fun hx => by rcases hx with (h | h) | h <;> tauto⟩
  have hi : X ∪ Z ⊆ (X' ∪ Z) ∩ (X ∪ Y ∪ Z) := Finset.subset_inter
    (Finset.union_subset_union_left hX)
    (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
  have hle := hh.mono hi
  rw [hu] at hsub
  unfold vecCondMutualInfo
  linarith

private theorem vecCondMutualInfo_mono_subset (hh : IsPolymatroid h)
    {X X' Y Y' Z : Finset (Fin n)} (hX : X ⊆ X') (hY : Y ⊆ Y') :
    vecCondMutualInfo h X Y Z ≤ vecCondMutualInfo h X' Y' Z := by
  have h1 := hh.vecCondMutualInfo_mono_left (Y := Y) (Z := Z) hX
  have h2 := hh.vecCondMutualInfo_mono_left (Y := X') (Z := Z) hY
  rw [vecCondMutualInfo_comm h Y X' Z, vecCondMutualInfo_comm h Y' X' Z] at h2
  linarith

private theorem vecCondMutualInfo_zero_of_subset (hh : IsPolymatroid h)
    {X X' Y Y' Z : Finset (Fin n)} (h0 : vecCondMutualInfo h X' Y' Z = 0)
    (hX : X ⊆ X') (hY : Y ⊆ Y') :
    vecCondMutualInfo h X Y Z = 0 :=
  le_antisymm ((hh.vecCondMutualInfo_mono_subset hX hY).trans_eq h0)
    (hh.vecCondMutualInfo_nonneg X Y Z)

private theorem vecCondMutualInfo_zero_split (hh : IsPolymatroid h) {X Y₁ Y₂ Z : Finset (Fin n)}
    (h0 : vecCondMutualInfo h X (Y₁ ∪ Y₂) Z = 0) :
    vecCondMutualInfo h X Y₁ Z = 0 ∧ vecCondMutualInfo h X Y₂ Z = 0 :=
  ⟨hh.vecCondMutualInfo_zero_of_subset h0 Finset.Subset.rfl Finset.subset_union_left,
   hh.vecCondMutualInfo_zero_of_subset h0 Finset.Subset.rfl Finset.subset_union_right⟩

end IsPolymatroid

/-- Entropy vector `S ↦ H(X_S)` of a finite tuple of random variables `P : PMF (∀ i : Fin n, α i)`.
-/
@[expose] noncomputable def entVec {n : ℕ} {α : Fin n → Type*} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) : Finset (Fin n) → ℝ :=
  fun S => entropy (P.map S.restrict)

/-- The entropic region `Γ*_n`: entropy vectors realized by finite tuples of finite-alphabet
random variables. -/
@[expose] def EntropicRegion (n : ℕ) : Set (Finset (Fin n) → ℝ) :=
  {h | ∃ (α : Fin n → Type) (_ : ∀ i, Finite (α i)) (P : PMF (∀ i, α i)), entVec P = h}

/-- The almost-entropic cone `closure (Γ*_n)`. -/
@[expose] def AlmostEntropicCone (n : ℕ) : Set (Finset (Fin n) → ℝ) :=
  closure (EntropicRegion n)

/-- Any universe-polymorphic finite tuple of random variables has its entropy vector in
`EntropicRegion n`. -/
theorem entVec_mem_entropicRegion {n : ℕ} {α : Fin n → Type*} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) : entVec P ∈ EntropicRegion n := by
  let e : ∀ i, α i ≃ Fin (Nat.card (α i)) := fun i => Finite.equivFin (α i)
  refine ⟨fun i => Fin (Nat.card (α i)), inferInstance,
    P.map fun x i => e i (x i), funext fun S => ?_⟩
  simp only [entVec, PMF.map_comp]
  have he : Function.Injective (fun y : ∀ i : ↥S, α i => fun i : ↥S => e i (y i)) :=
    fun _ _ h => funext fun i => (e i).injective (congrFun h i)
  exact entropy_map_eq_of_comp P (F := S.restrict) he fun _ _ => rfl

/-- Restricting a tuple to `S ∪ T` has the same entropy as the pair of restrictions to `S` and `T`.
-/
private theorem entropy_map_restrict_union {n : ℕ} {α : Fin n → Type*} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) (S T : Finset (Fin n)) :
    entropy (P.map fun x => (S.restrict x, T.restrict x)) = entVec P (S ∪ T) := by
  let split (y : ∀ i : ↥(S ∪ T), α i) : (∀ i : ↥S, α i) × (∀ i : ↥T, α i) :=
    (Finset.restrict₂ Finset.subset_union_left y, Finset.restrict₂ Finset.subset_union_right y)
  have hsplit : Function.Injective split := fun y z hyz => funext fun ⟨i, hi⟩ => by
    rcases Finset.mem_union.mp hi with hiS | hiT
    · exact congrFun (congrArg Prod.fst hyz) ⟨i, hiS⟩
    · exact congrFun (congrArg Prod.snd hyz) ⟨i, hiT⟩
  exact entropy_map_eq_of_comp P (F := (S ∪ T).restrict) hsplit fun _ _ => rfl

/-- Every finite tuple's entropy vector is a Shannon polymatroid. -/
theorem entVec_isPolymatroid {n : ℕ} {α : Fin n → Type*} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) : IsPolymatroid (entVec P) where
  empty_eq :=
    entropy_eq_zero_of_subsingleton_support _ fun _ _ _ _ =>
      funext fun i => absurd i.property (Finset.notMem_empty _)
  mono {S T} hST := by
    have hmap : P.map S.restrict = (P.map T.restrict).map (Finset.restrict₂ hST) := by
      rw [PMF.map_comp]
      rfl
    rw [entVec, entVec, hmap]
    exact entropy_map_le _ _
  submod S T := by
    have hnn := condMutualInfo_nonneg
      (P.map fun x => ((S ∩ T).restrict x, S.restrict x, T.restrict x))
    rw [condMutualInfo_map] at hnn
    have hpair (A : Finset (Fin n)) (hA : S ∩ T ⊆ A) :
        entropy (P.map fun x => ((S ∩ T).restrict x, A.restrict x)) = entVec P A :=
      entropy_map_eq_of_comp P (F := A.restrict)
        (e := fun y => (Finset.restrict₂ hA y, y))
        (fun _ _ h => congrArg Prod.snd h) fun _ _ => rfl
    have hST :
        entropy (P.map fun x => ((S ∩ T).restrict x, S.restrict x, T.restrict x)) =
          entVec P (S ∪ T) := by
      rw [← entropy_map_restrict_union]
      exact entropy_map_eq_of_comp P (F := fun x => (S.restrict x, T.restrict x))
        (e := fun p => (Finset.restrict₂ Finset.inter_subset_left p.1, p.1, p.2))
        (fun _ _ h => congrArg Prod.snd h) fun _ _ => rfl
    rw [hpair S Finset.inter_subset_left, hpair T Finset.inter_subset_right, hST] at hnn
    unfold entVec at hnn ⊢
    linarith

/-- Ingleton expression
`□(A, B; C, D) = I(A; B | C) + I(A; B | D) + I(C; D) - I(A; B)`. -/
@[expose] def ingletonExpr {n : ℕ} (h : Finset (Fin n) → ℝ) (A B C D : Finset (Fin n)) : ℝ :=
  vecCondMutualInfo h A B C + vecCondMutualInfo h A B D +
    vecMutualInfo h C D - vecMutualInfo h A B

/-- Zhang–Yeung expression
`ZY(A, B; C, D) = □(C, D; A, B) + I(C; D | A) + I(A; C | D) + I(A; D | C)`. -/
@[expose] def zhangYeungExpr {n : ℕ} (h : Finset (Fin n) → ℝ) (A B C D : Finset (Fin n)) : ℝ :=
  ingletonExpr h C D A B + vecCondMutualInfo h C D A +
    vecCondMutualInfo h A C D + vecCondMutualInfo h A D C

/-- Equivalence of `zhangYeungExpr` with the form in [ZhangYeung1998], Section II, Theorem 3,
eqs. (20)–(21) (p. 1442), under `(X, Y, Z, U) = (A, B, C, D)` after multiplying eq. (21) by `2`:
`I(A; B) + I(A; C ∪ D) + 3 I(C; D | A) + I(C; D | B) - 2 I(C; D)`. -/
theorem zhangYeungExpr_eq_classic {n : ℕ} (h : Finset (Fin n) → ℝ) (A B C D : Finset (Fin n)) :
    zhangYeungExpr h A B C D =
      vecMutualInfo h A B + vecMutualInfo h A (C ∪ D) +
        3 * vecCondMutualInfo h C D A + vecCondMutualInfo h C D B -
        2 * vecMutualInfo h C D := by
  unfold zhangYeungExpr ingletonExpr vecCondMutualInfo vecMutualInfo
  simp only [Finset.union_left_comm, Finset.union_comm]
  ring

/-- Dougherty–Freiling–Zeger Rule [2] infinite non-Shannon family ([DoughertyFreilingZeger2011],
Section XI, p. 36, under `(A, B, C, D)_DFZ = (C, D, A, B)`):
`s · □(C, D; A, B) + I(C; D | A) + (s(s+1)/2) · (I(A; C | D) + I(A; D | C))`.
At `s = 1` this coincides with `zhangYeungExpr`; at `s = 2` it matches Section V, eq. (40)
(p. 8) of [DoughertyFreilingZeger2011]. -/
@[expose] noncomputable def dfzRule2Expr (s : ℕ) {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) : ℝ :=
  (s : ℝ) * ingletonExpr h C D A B + vecCondMutualInfo h C D A +
    (((s * (s + 1) : ℕ) : ℝ) / 2) * (vecCondMutualInfo h A C D + vecCondMutualInfo h A D C)

/-- `dfzRule2Expr 1` coincides identically with `zhangYeungExpr`. -/
theorem dfzRule2Expr_one_eq_zhangYeung {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) :
    dfzRule2Expr 1 h A B C D = zhangYeungExpr h A B C D := by
  unfold dfzRule2Expr zhangYeungExpr
  norm_num
  ring

/-- Matúš's first infinite non-Shannon family ([DoughertyFreilingZeger2011], Section IX, eq. (80),
p. 20, quoting [Matus2007], Corollary 3, formula (4), under `(A, B, C, D)_DFZ = (C, D, A, B)`):
`s · □(C, D; A, B) + I(A; D | C) + (s(s+1)/2) · (I(C; D | A) + I(A; C | D))`.
At `s = 0` this reduces to `I(A; D | C)`; at `s = 1` it gives Zhang–Yeung; at `s = 2` it matches
eq. (37) (Section V, p. 8) and eq. (82) (Section IX, p. 21) of [DoughertyFreilingZeger2011]. -/
@[expose] noncomputable def matusFirstExpr (s : ℕ) {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) : ℝ :=
  (s : ℝ) * ingletonExpr h C D A B + vecCondMutualInfo h A D C +
    (((s * (s + 1) : ℕ) : ℝ) / 2) * (vecCondMutualInfo h C D A + vecCondMutualInfo h A C D)

/-- Matúš's second infinite non-Shannon family ([DoughertyFreilingZeger2011], Section IX, eq. (81),
p. 21, quoting [Matus2007], under `(A, B, C, D)_DFZ = (C, D, A, B)`):
`s · □(C, D; A, B) + (s(s-1)/2) · (I(C; D | A) + I(C; A | D))`
`+ s · (I(C; D | B) + I(C; B | D)) + I(D; B | C)`.
At `s = 0` this reduces to `I(D; B | C)`; at `s = 1` it gives `zhangYeungExpr h B A C D`; at `s = 2`
it matches Section V, Theorem 5, eq. (38) (p. 9) and at `s = 3` Section VI, Theorem 6, eq. (48)
(p. 10) of [DoughertyFreilingZeger2011] (after swapping `C` and `D`). -/
@[expose] noncomputable def matusSecondExpr (s : ℕ) {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) : ℝ :=
  (s : ℝ) * ingletonExpr h C D A B +
    (((s * (s - 1) : ℕ) : ℝ) / 2) * (vecCondMutualInfo h C D A + vecCondMutualInfo h C A D) +
    (s : ℝ) * (vecCondMutualInfo h C D B + vecCondMutualInfo h C B D) +
    vecCondMutualInfo h D B C

/-- Equivalence of `matusSecondExpr` with the expanded form in [DoughertyFreilingZeger2011],
Section IX, eq. (81) (p. 21), under `(A, B, C, D)_DFZ = (C, D, A, B)`:
`(s(s+1)/2) I(C; D | A) + (s(s-1)/2) I(C; A | D) + 2s I(C; D | B) + s I(C; B | D)`
`+ I(D; B | C) + s I(A; B) - s I(C; D)`. -/
theorem matusSecondExpr_eq_classic (s : ℕ) {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) :
    matusSecondExpr s h A B C D =
      (((s * (s + 1) : ℕ) : ℝ) / 2) * vecCondMutualInfo h C D A +
        (((s * (s - 1) : ℕ) : ℝ) / 2) * vecCondMutualInfo h C A D +
        (2 * (s : ℝ)) * vecCondMutualInfo h C D B +
        (s : ℝ) * vecCondMutualInfo h C B D +
        vecCondMutualInfo h D B C +
        (s : ℝ) * vecMutualInfo h A B -
        (s : ℝ) * vecMutualInfo h C D := by
  have htri : (((s * (s + 1) : ℕ) : ℝ) / 2) = (s : ℝ) + (((s * (s - 1) : ℕ) : ℝ) / 2) := by
    cases s with
    | zero => norm_num
    | succ k =>
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
  unfold matusSecondExpr ingletonExpr
  rw [htri]
  ring

/-- At `s = 0`, `matusSecondExpr` reduces to `I(D; B | C)`. -/
theorem matusSecondExpr_zero {n : ℕ} (h : Finset (Fin n) → ℝ) (A B C D : Finset (Fin n)) :
    matusSecondExpr 0 h A B C D = vecCondMutualInfo h D B C := by
  unfold matusSecondExpr
  norm_num

/-- At `s = 1`, `matusSecondExpr` coincides with `zhangYeungExpr` with the first two coordinates
swapped. -/
theorem matusSecondExpr_one_eq_zhangYeung {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) :
    matusSecondExpr 1 h A B C D = zhangYeungExpr h B A C D := by
  have hing : ingletonExpr h C D A B = ingletonExpr h C D B A := by
    unfold ingletonExpr vecMutualInfo
    rw [Finset.union_comm A B]
    ring
  unfold matusSecondExpr zhangYeungExpr
  rw [hing, vecCondMutualInfo_comm h C B D, vecCondMutualInfo_comm h D B C]
  norm_num
  ring

/-- Matúš's five-variable infinite non-Shannon expression with `□(A, B; C, D)`
([CsirmazCsirmaz2025], Section 9, Theorem 22, eq. (29), p. 34, crediting [Matus2007]):
`I(B; Z | A) + s · (□(A, B; C, D) + I(A; Z | B) + I(A; B | Z))`
`+ (s(s-1)/2) · (I(A; C | B) + I(A; B | C))`.
Specializing `Z = C` recovers `matusFirstExpr` (`matusFiveExpr_eq_matusFirst`) and specializing
`Z = D` recovers `matusSecondExpr` (`matusFiveExpr_eq_matusSecond`). -/
@[expose] noncomputable def matusFiveExpr (s : ℕ) {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D Z : Finset (Fin n)) : ℝ :=
  vecCondMutualInfo h B Z A +
    (s : ℝ) * (ingletonExpr h A B C D + vecCondMutualInfo h A Z B + vecCondMutualInfo h A B Z) +
    (((s * (s - 1) : ℕ) : ℝ) / 2) * (vecCondMutualInfo h A C B + vecCondMutualInfo h A B C)

/-- Companion five-variable Matúš expression with `□(A, C; B, D)` ([CsirmazCsirmaz2025],
Section 9, Theorem 22, eq. (29), p. 34): obtained alongside `matusFiveExpr` in the mutual induction
that swaps `B` and `C` at each step. -/
@[expose] noncomputable def matusFiveAltExpr (s : ℕ) {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D Z : Finset (Fin n)) : ℝ :=
  vecCondMutualInfo h B Z A +
    (s : ℝ) * (ingletonExpr h A C B D + vecCondMutualInfo h A Z B + vecCondMutualInfo h A B Z) +
    (((s * (s - 1) : ℕ) : ℝ) / 2) * (vecCondMutualInfo h A C B + vecCondMutualInfo h A B C)

/-- Specializing `Z = A` in `matusFiveExpr s h C D A B Z` recovers `matusFirstExpr s h A B C D`. -/
theorem matusFiveExpr_eq_matusFirst (s : ℕ) {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) :
    matusFiveExpr s h C D A B A = matusFirstExpr s h A B C D := by
  have htri : (((s * (s + 1) : ℕ) : ℝ) / 2) = (s : ℝ) + (((s * (s - 1) : ℕ) : ℝ) / 2) := by
    cases s with
    | zero => norm_num
    | succ k =>
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
  unfold matusFiveExpr matusFirstExpr
  rw [htri, vecCondMutualInfo_comm h D A C, vecCondMutualInfo_comm h C A D]
  ring

/-- Specializing `Z = B` in `matusFiveExpr s h C D A B Z` recovers `matusSecondExpr s h A B C D`. -/
theorem matusFiveExpr_eq_matusSecond (s : ℕ) {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) :
    matusFiveExpr s h C D A B B = matusSecondExpr s h A B C D := by
  unfold matusFiveExpr matusSecondExpr
  ring

end Polymatroids

/-! ### Section 3: Tuple-Level Copy Lemma -/

section CopyTuple

universe u

/-- Alphabet obtained by adjoining a new last coordinate carrying `∀ j : ↥U, α j`. -/
@[expose] def copyAlphabet {n : ℕ} (α : Fin n → Type u) (U : Finset (Fin n))
    (i : Fin (n + 1)) : Type u :=
  if h : i.val < n then α ⟨i.val, h⟩ else ∀ j : ↥U, α j

instance instFiniteCopyAlphabet {n : ℕ} {α : Fin n → Type u} [∀ i, Finite (α i)]
    (U : Finset (Fin n)) (i : Fin (n + 1)) : Finite (copyAlphabet α U i) := by
  dsimp only [copyAlphabet]
  split_ifs <;> infer_instance

/-- Assemble an original tuple `x` and a copy `u'` into a tuple over `copyAlphabet α U`. -/
private def copyVec {n : ℕ} {α : Fin n → Type u} {U : Finset (Fin n)}
    (u' : ∀ j : ↥U, α j) (x : ∀ i, α i) (i : Fin (n + 1)) : copyAlphabet α U i :=
  if h : i.val < n then cast (by simp [copyAlphabet, h]) (x ⟨i.val, h⟩)
  else cast (by simp [copyAlphabet, h]) u'

/-- Tuple-level Copy Lemma ([DoughertyFreilingZeger2011], Section II, Lemma 2, p. 3): given
`P : PMF (∀ i : Fin n, α i)` and coordinate sets `C, U`, adjoin a new last coordinate `R` that is
an independent copy of `X_U` conditioned on `X_C`. -/
noncomputable def copyTuple {n : ℕ} {α : Fin n → Type u} (P : PMF (∀ i, α i))
    (C U : Finset (Fin n)) : PMF (∀ i, copyAlphabet α U i) :=
  (condCopy (P.map fun x => (C.restrict x, U.restrict x, x))).map fun ⟨_, _, x, u'⟩ =>
    copyVec u' x

/-- On the support of `condCopy (P.map fun x => (C.restrict x, U.restrict x, x))`, the first two
components equal `C.restrict` and `U.restrict` of the third. -/
private theorem copyTuple_support_eq {n : ℕ} {α : Fin n → Type u} (P : PMF (∀ i, α i))
    (C U : Finset (Fin n)) {t}
    (ht : t ∈ (condCopy (P.map fun x => (C.restrict x, U.restrict x, x))).support) :
    t.1 = C.restrict t.2.2.1 ∧ t.2.1 = U.restrict t.2.2.1 := by
  have horig := condCopy_support_orig ht
  rcases (PMF.mem_support_map_iff _ _ _).mp horig with ⟨x, _, hx⟩
  simp only [Prod.mk.injEq] at hx
  rcases hx with ⟨h1, h2, rfl⟩
  exact ⟨h1.symm, h2.symm⟩

private theorem cast_injective {β₁ β₂ : Type u} (h : β₁ = β₂) : Function.Injective (cast h) := by
  subst h
  exact fun _ _ hab => hab

private def castCopyCoord {n : ℕ} {α : Fin n → Type u} {U : Finset (Fin n)} {k : Fin n}
    (v : copyAlphabet α U k.castSucc) : α k :=
  cast (by simp [copyAlphabet, k.isLt]) v

private def castCopyLast {n : ℕ} {α : Fin n → Type u} {U : Finset (Fin n)}
    (v : copyAlphabet α U (Fin.last n)) : ∀ j : ↥U, α j :=
  cast (by simp [copyAlphabet]) v

private theorem castCopyCoord_copyVec {n : ℕ} {α : Fin n → Type u} {U : Finset (Fin n)}
    (u' : ∀ j : ↥U, α j) (x : ∀ i, α i) (k : Fin n) :
    castCopyCoord (copyVec u' x k.castSucc) = x k := by
  simp [castCopyCoord, copyVec, k.isLt]

private theorem castCopyLast_copyVec {n : ℕ} {α : Fin n → Type u} {U : Finset (Fin n)}
    (u' : ∀ j : ↥U, α j) (x : ∀ i, α i) :
    castCopyLast (copyVec u' x (Fin.last n)) = u' := by
  simp [castCopyLast, copyVec]

/-- `copyTuple P C U` preserves the entropy of every subset of the original coordinates. -/
theorem entVec_copyTuple_map {n : ℕ} {α : Fin n → Type u} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) (C U S : Finset (Fin n)) :
    entVec (copyTuple P C U) (S.map Fin.castSuccEmb) = entVec P S := by
  let g : (∀ i : ↥(S.map Fin.castSuccEmb), copyAlphabet α U i) → (∀ i : ↥S, α i) :=
    fun y ⟨k, hk⟩ => castCopyCoord (y ⟨k.castSucc, Finset.mem_map_of_mem _ hk⟩)
  have hg : Function.Injective g := fun y₁ y₂ h => funext fun ⟨j, hj⟩ => by
    rcases Finset.mem_map.mp hj with ⟨k, hk, rfl⟩
    exact cast_injective _ (congrFun h ⟨k, hk⟩)
  have hlaw :
      ((copyTuple P C U).map (S.map Fin.castSuccEmb).restrict).map g = P.map S.restrict := by
    calc ((copyTuple P C U).map (S.map Fin.castSuccEmb).restrict).map g
      _ = ((condCopy (P.map fun x => (C.restrict x, U.restrict x, x))).map
            (fun ⟨c, u, x, _⟩ => (c, u, x))).map (fun t => S.restrict t.2.2) := by
            simp only [copyTuple, PMF.map_comp]
            congr 1
            funext t
            funext ⟨k, hk⟩
            exact castCopyCoord_copyVec t.2.2.2 t.2.2.1 k
      _ = (P.map fun x => (C.restrict x, U.restrict x, x)).map (fun t => S.restrict t.2.2) := by
            rw [condCopy_map_orig]
      _ = P.map S.restrict := by
            rw [PMF.map_comp]
            rfl
  rw [entVec, entVec, ← hlaw]
  exact (entropy_map_of_injective _ hg).symm

/-- For every `S ⊆ C`, adjoining the copy coordinate `Fin.last n` to `S` has entropy `H(X_{U ∪ S})`.
-/
theorem entVec_copyTuple_insert_last {n : ℕ} {α : Fin n → Type u} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) (C U : Finset (Fin n)) {S : Finset (Fin n)} (hS : S ⊆ C) :
    entVec (copyTuple P C U) (insert (Fin.last n) (S.map Fin.castSuccEmb)) =
      entVec P (U ∪ S) := by
  let T := insert (Fin.last n) (S.map Fin.castSuccEmb)
  let g : (∀ i : ↥T, copyAlphabet α U i) → (∀ j : ↥U, α j) × (∀ i : ↥S, α i) :=
    fun y => (castCopyLast (y ⟨Fin.last n, Finset.mem_insert_self _ _⟩),
      fun ⟨k, hk⟩ => castCopyCoord (y ⟨k.castSucc, Finset.mem_insert_of_mem
        (Finset.mem_map_of_mem _ hk)⟩))
  have hg : Function.Injective g := fun y₁ y₂ h => funext fun ⟨j, hj⟩ => by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact cast_injective _ (congrArg Prod.fst h)
    · rcases Finset.mem_map.mp hj with ⟨k, hk, rfl⟩
      exact cast_injective _ (congrFun (congrArg Prod.snd h) ⟨k, hk⟩)
  let Q := condCopy (P.map fun x => (C.restrict x, U.restrict x, x))
  have hlaw : ((copyTuple P C U).map T.restrict).map g =
      P.map fun x => (U.restrict x, S.restrict x) := by
    calc ((copyTuple P C U).map T.restrict).map g
      _ = Q.map (fun t => (t.2.2.2, S.restrict t.2.2.1)) := by
            simp only [copyTuple, Q, PMF.map_comp]
            congr 1
            funext t
            dsimp only [Function.comp_def, g, Finset.restrict]
            exact Prod.ext (castCopyLast_copyVec _ _)
              (funext fun ⟨k, hk⟩ => castCopyCoord_copyVec _ _ k)
      _ = Q.map (fun t => (t.2.2.2, Finset.restrict₂ hS t.1)) :=
            map_congr_on_support Q _ _ fun t ht => by
              rw [(copyTuple_support_eq P C U ht).1]
              rfl
      _ = (Q.map fun ⟨c, _, _, u'⟩ => (c, u')).map (fun p => (p.2, Finset.restrict₂ hS p.1)) := by
            rw [PMF.map_comp]
            rfl
      _ = ((P.map fun x => (C.restrict x, U.restrict x, x)).map fun ⟨c, u, _⟩ => (c, u)).map
            (fun p => (p.2, Finset.restrict₂ hS p.1)) := by
            rw [condCopy_map_copy]
      _ = P.map fun x => (U.restrict x, S.restrict x) := by
            simp only [PMF.map_comp]
            rfl
  rw [entVec, ← entropy_map_restrict_union P U S, ← hlaw]
  exact (entropy_map_of_injective _ hg).symm

private theorem condMutualInfo_copyTuple_raw_eq_zero {n : ℕ} {α : Fin n → Type u}
    [∀ i, Finite (α i)] (P : PMF (∀ i, α i)) (C U : Finset (Fin n)) :
    condMutualInfo ((condCopy (P.map fun x => (C.restrict x, U.restrict x, x))).map
      fun t => (t.1, t.2.2.1, t.2.2.2)) = 0 := by
  let Q := condCopy (P.map fun x => (C.restrict x, U.restrict x, x))
  have hzero := condMutualInfo_condCopy_eq_zero (P.map fun x => (C.restrict x, U.restrict x, x))
  have h1 : condMutualInfo (Q.map fun t => (t.1, (t.2.1, t.2.2.1), t.2.2.2)) =
      condMutualInfo (Q.map fun t => (t.1, t.2.2.1, t.2.2.2)) := by
    rw [condMutualInfo_map, condMutualInfo_map]
    have eCA : entropy (Q.map fun t => (t.1, (t.2.1, t.2.2.1))) =
        entropy (Q.map fun t => (t.1, t.2.2.1)) :=
      entropy_map_eq_of_comp Q (F := fun t => (t.1, t.2.2.1))
        (e := fun p => (p.1, (U.restrict p.2, p.2)))
        (fun _ _ h => Prod.ext (congrArg (fun q => q.1) h) (congrArg (fun q => q.2.2) h))
        fun t ht => by rw [(copyTuple_support_eq P C U ht).2]
    have eCAB : entropy (Q.map fun t => (t.1, (t.2.1, t.2.2.1), t.2.2.2)) =
        entropy (Q.map fun t => (t.1, t.2.2.1, t.2.2.2)) :=
      entropy_map_eq_of_comp Q (F := fun t => (t.1, t.2.2.1, t.2.2.2))
        (e := fun p => (p.1, (U.restrict p.2.1, p.2.1), p.2.2))
        (fun _ _ h => Prod.ext (congrArg (fun q => q.1) h)
          (Prod.ext (congrArg (fun q => q.2.1.2) h) (congrArg (fun q => q.2.2) h)))
        fun t ht => by rw [(copyTuple_support_eq P C U ht).2]
    rw [eCA, eCAB]
  exact h1.symm.trans hzero

private theorem copyTuple_raw_map_orig {n : ℕ} {α : Fin n → Type u}
    (P : PMF (∀ i, α i)) (C U : Finset (Fin n)) :
    (condCopy (P.map fun x => (C.restrict x, U.restrict x, x))).map (fun t => t.2.2.1) = P := by
  calc (condCopy (P.map fun x => (C.restrict x, U.restrict x, x))).map (fun t => t.2.2.1)
    _ = ((condCopy (P.map fun x => (C.restrict x, U.restrict x, x))).map
          fun ⟨c, u, x, _⟩ => (c, u, x)).map (fun t => t.2.2) := by
          rw [PMF.map_comp]
          rfl
    _ = (P.map fun x => (C.restrict x, U.restrict x, x)).map (fun t => t.2.2) := by
          rw [condCopy_map_orig]
    _ = P := by
          rw [PMF.map_comp]
          exact PMF.map_id P

private theorem entropy_copyTuple_raw_all {n : ℕ} {α : Fin n → Type u} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) (C U : Finset (Fin n)) :
    entropy ((condCopy (P.map fun x => (C.restrict x, U.restrict x, x))).map
      fun t => (t.1, t.2.2.1, t.2.2.2)) =
      entVec (copyTuple P C U)
        ({Fin.last n} ∪ Finset.univ.map Fin.castSuccEmb ∪ C.map Fin.castSuccEmb) := by
  let Q := condCopy (P.map fun x => (C.restrict x, U.restrict x, x))
  have hall : ({Fin.last n} ∪ Finset.univ.map Fin.castSuccEmb ∪ C.map Fin.castSuccEmb :
      Finset (Fin (n + 1))) = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_map, Finset.mem_univ,
      Fin.castSuccEmb_apply, true_and, iff_true]
    exact Fin.lastCases (Or.inl (Or.inl rfl)) (fun k => Or.inl (Or.inr ⟨k, rfl⟩)) j
  rw [hall, entVec,
    entropy_map_eq_of_comp Q (F := fun t => (t.2.2.1, t.2.2.2))
      (e := fun p => (C.restrict p.1, p.1, p.2))
      (fun _ _ h => congrArg Prod.snd h) fun t ht => by rw [(copyTuple_support_eq P C U ht).1]]
  let e : (∀ i, α i) × (∀ j : ↥U, α j) → ∀ i : ↥(Finset.univ : Finset (Fin (n + 1))),
      copyAlphabet α U i :=
    fun p => Finset.univ.restrict (copyVec p.2 p.1)
  have he : Function.Injective e := fun p₁ p₂ h => by
    refine Prod.ext (funext fun k => ?_) ?_
    · have hk := congrArg castCopyCoord (congrFun h ⟨k.castSucc, Finset.mem_univ _⟩)
      simpa only [e, Finset.restrict, castCopyCoord_copyVec] using hk
    · have hl := congrArg castCopyLast (congrFun h ⟨Fin.last n, Finset.mem_univ _⟩)
      simpa only [e, Finset.restrict, castCopyLast_copyVec] using hl
  rw [copyTuple, PMF.map_comp]
  exact (entropy_map_eq_of_comp Q (F := fun t => (t.2.2.1, t.2.2.2)) he fun _ _ => rfl).symm

/-- In `copyTuple P C U`, the copy coordinate `{Fin.last n}` is conditionally independent of all
original coordinates given `C`. -/
theorem vecCondMutualInfo_copyTuple_eq_zero {n : ℕ} {α : Fin n → Type u} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) (C U : Finset (Fin n)) :
    vecCondMutualInfo (entVec (copyTuple P C U))
      {Fin.last n} (Finset.univ.map Fin.castSuccEmb) (C.map Fin.castSuccEmb) = 0 := by
  let Q := condCopy (P.map fun x => (C.restrict x, U.restrict x, x))
  have hdrop := condMutualInfo_copyTuple_raw_eq_zero P C U
  rw [condMutualInfo_map] at hdrop
  have hQorig := copyTuple_raw_map_orig P C U
  have hC : entropy (Q.map fun t => t.1) = entVec (copyTuple P C U) (C.map Fin.castSuccEmb) := by
    rw [entVec_copyTuple_map, entVec,
      map_congr_on_support Q (fun t => t.1) (fun t => C.restrict t.2.2.1)
        fun t ht => (copyTuple_support_eq P C U ht).1,
      show Q.map (fun t => C.restrict t.2.2.1) = (Q.map fun t => t.2.2.1).map C.restrict from by
        rw [PMF.map_comp]
        rfl,
      hQorig]
  have hCU : entropy (Q.map fun t => (t.1, t.2.2.1)) =
      entVec (copyTuple P C U) (Finset.univ.map Fin.castSuccEmb ∪ C.map Fin.castSuccEmb) := by
    have hu : Finset.univ.map Fin.castSuccEmb ∪ C.map Fin.castSuccEmb =
        Finset.univ.map Fin.castSuccEmb :=
      Finset.union_eq_left.mpr (Finset.map_subset_map.mpr (Finset.subset_univ C))
    rw [hu, entVec_copyTuple_map, entVec,
      entropy_map_eq_of_comp Q (F := fun t => t.2.2.1) (e := fun x => (C.restrict x, x))
        (fun _ _ h => congrArg Prod.snd h) fun t ht => by rw [(copyTuple_support_eq P C U ht).1],
      hQorig]
    exact (entropy_map_of_injective P
      fun _ _ h => funext fun i => congrFun h ⟨i, Finset.mem_univ i⟩).symm
  have hCR : entropy (Q.map fun t => (t.1, t.2.2.2)) =
      entVec (copyTuple P C U) ({Fin.last n} ∪ C.map Fin.castSuccEmb) := by
    rw [Finset.singleton_union, entVec_copyTuple_insert_last P C U Finset.Subset.rfl,
      ← entropy_map_restrict_union P U C]
    have h1 : Q.map (fun t => (t.1, t.2.2.2)) = P.map (fun x => (C.restrict x, U.restrict x)) := by
      change Q.map (fun ⟨c, _, _, u'⟩ => (c, u')) = _
      rw [condCopy_map_copy, PMF.map_comp]
      rfl
    rw [h1]
    exact entropy_map_eq_of_comp P (F := fun x => (U.restrict x, C.restrict x))
      (e := Prod.swap) Prod.swap_injective fun _ _ => rfl
  have hCUR := entropy_copyTuple_raw_all P C U
  unfold vecCondMutualInfo
  rw [← hC, ← hCU, ← hCR, ← hCUR]
  linarith

/-- Shared one-step preservation summary for `copyTuple P C U`. -/
private theorem copyTuple_step_info {n : ℕ} {α : Fin n → Type u} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) (C U : Finset (Fin n)) :
    let Q := copyTuple P C U
    let f := Fin.castSuccEmb (n := n)
    let R : Finset (Fin (n + 1)) := {Fin.last n}
    (∀ X Y : Finset (Fin n),
      vecMutualInfo (entVec Q) (X.map f) (Y.map f) = vecMutualInfo (entVec P) X Y) ∧
    (∀ X Y Z : Finset (Fin n),
      vecCondMutualInfo (entVec Q) (X.map f) (Y.map f) (Z.map f) =
        vecCondMutualInfo (entVec P) X Y Z) ∧
    (∀ X Y : Finset (Fin n), X ⊆ C → Y ⊆ C →
      vecCondMutualInfo (entVec Q) (X.map f) (Y.map f) R = vecCondMutualInfo (entVec P) X Y U) ∧
    (∀ X Y : Finset (Fin n), X ⊆ C → Y ⊆ C →
      vecCondMutualInfo (entVec Q) R (X.map f) (Y.map f) = vecCondMutualInfo (entVec P) U X Y) ∧
    (∀ X : Finset (Fin n), vecCondMutualInfo (entVec Q) R (X.map f) (C.map f) = 0) := by
  intro Q f R
  have hmu : ∀ X Y : Finset (Fin n), X.map f ∪ Y.map f = (X ∪ Y).map f :=
    fun X Y => (Finset.map_union (f := f) X Y).symm
  have hR : ∀ S : Finset (Fin n), S ⊆ C → entVec Q (R ∪ S.map f) = entVec P (U ∪ S) :=
    fun S hS => by
      rw [Finset.singleton_union]
      exact entVec_copyTuple_insert_last P C U hS
  have hR0 : entVec Q R = entVec P U := by
    have hEq : R = R ∪ (∅ : Finset (Fin n)).map f := by simp
    rw [hEq, hR ∅ (Finset.empty_subset _), Finset.union_empty]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y
    unfold vecMutualInfo
    simp only [hmu, f, Q, entVec_copyTuple_map]
  · intro X Y Z
    unfold vecCondMutualInfo
    simp only [hmu, f, Q, entVec_copyTuple_map]
  · intro X Y hX hY
    unfold vecCondMutualInfo
    rw [Finset.union_comm (X.map f) R, Finset.union_comm (Y.map f) R, hmu,
      Finset.union_comm ((X ∪ Y).map f) R, hR X hX, hR Y hY, hR (X ∪ Y) (Finset.union_subset hX hY),
      hR0, Finset.union_comm U X, Finset.union_comm U Y, Finset.union_comm U (X ∪ Y)]
  · intro X Y hX hY
    unfold vecCondMutualInfo
    rw [hmu, Finset.union_assoc R, hmu, hR Y hY, hR (X ∪ Y) (Finset.union_subset hX hY),
      entVec_copyTuple_map, entVec_copyTuple_map, Finset.union_assoc U X Y]
  · intro X
    exact (entVec_isPolymatroid Q).vecCondMutualInfo_zero_of_subset
      (vecCondMutualInfo_copyTuple_eq_zero P C U) Finset.Subset.rfl
      (Finset.map_subset_map.mpr (Finset.subset_univ X))

end CopyTuple

/-! ### Section 4: Zhang–Yeung, Matúš First Family, and DFZ Rule [2] Family -/

section NonShannonInequalities

private theorem cmi_union_step {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : IsPolymatroid h) {A R C D : Finset (Fin n)}
    (h0 : vecCondMutualInfo h R A (C ∪ D) = 0) :
    vecCondMutualInfo h (A ∪ R) C D ≤ vecCondMutualInfo h A C D + vecCondMutualInfo h R C D := by
  have hnn := hh.vecCondMutualInfo_nonneg A R D
  have hid : vecCondMutualInfo h (A ∪ R) C D + vecCondMutualInfo h A R D -
      vecCondMutualInfo h R A (C ∪ D) = vecCondMutualInfo h A C D + vecCondMutualInfo h R C D := by
    unfold vecCondMutualInfo
    simp only [Finset.union_left_comm, Finset.union_comm]
    ring
  rw [h0] at hid
  linarith

/-- Unified `k`-step Copy Lemma induction engine underlying both `dfzRule2Expr` and
`matusFirstExpr`: any functional `box` preserved by coordinate embedding and satisfying the
one-step conditional-copy bound yields the quadratic `s(s+1)/2` inequality on `EntropicRegion n`.
-/
private theorem copy_family_recursion
    (box : ∀ {m : ℕ}, (Finset (Fin m) → ℝ) →
      Finset (Fin m) → Finset (Fin m) → Finset (Fin m) → Finset (Fin m) → ℝ)
    (hbox_copy : ∀ {m : ℕ} {β : Fin m → Type} [∀ i, Finite (β i)]
      (Q : PMF (∀ i, β i)) (C U X Y Z W : Finset (Fin m)),
      let f := Fin.castSuccEmb (n := m)
      box (entVec (copyTuple Q C U)) (X.map f) (Y.map f) (Z.map f) (W.map f) =
        box (entVec Q) X Y Z W)
    (hstep_ineq : ∀ {m : ℕ} {h : Finset (Fin m) → ℝ} (_ : IsPolymatroid h)
      {X Y Z W R : Finset (Fin m)},
      vecCondMutualInfo h R (X ∪ Y) (Z ∪ W) = 0 →
      vecCondMutualInfo h Z W (X ∪ R) ≤
        box h X Y Z W + vecCondMutualInfo h Z W R +
          vecCondMutualInfo h R Z W + vecCondMutualInfo h R W Z)
    {n : ℕ} {α : Fin n → Type} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) (X Y Z W : Finset (Fin n)) :
    ∀ k : ℕ, ∃ (m : ℕ) (β : Fin m → Type) (_ : ∀ i, Finite (β i)) (Q : PMF (∀ i, β i))
        (X' Y' Z' W' U : Finset (Fin m)),
      box (entVec Q) X' Y' Z' W' = box (entVec P) X Y Z W ∧
      vecCondMutualInfo (entVec Q) Z' W' X' = vecCondMutualInfo (entVec P) Z W X ∧
      vecCondMutualInfo (entVec Q) X' Z' W' = vecCondMutualInfo (entVec P) X Z W ∧
      vecCondMutualInfo (entVec Q) X' W' Z' = vecCondMutualInfo (entVec P) X W Z ∧
      vecCondMutualInfo (entVec Q) U Z' W' ≤
        ((k + 1 : ℕ) : ℝ) * vecCondMutualInfo (entVec P) X Z W ∧
      vecCondMutualInfo (entVec Q) U W' Z' ≤
        ((k + 1 : ℕ) : ℝ) * vecCondMutualInfo (entVec P) X W Z ∧
      vecCondMutualInfo (entVec Q) Z' W' U ≤
        (k : ℝ) * box (entVec P) X Y Z W + vecCondMutualInfo (entVec P) Z W X +
          (((k * (k + 1) : ℕ) : ℝ) / 2) *
            (vecCondMutualInfo (entVec P) X Z W + vecCondMutualInfo (entVec P) X W Z)
  | 0 => ⟨n, α, inferInstance, P, X, Y, Z, W, X, rfl, rfl, rfl, rfl,
      by norm_num, by norm_num, by norm_num⟩
  | k + 1 => by
      obtain ⟨m, β, hfin, Q, X', Y', Z', W', U, hbox, hzwx, hxzw, hxwz, hUZ, hUW, hZWU⟩ :=
        copy_family_recursion box hbox_copy hstep_ineq P X Y Z W k
      let Q' := copyTuple Q (Z' ∪ W') U
      let f := Fin.castSuccEmb (n := m)
      let X'' := X'.map f
      let Y'' := Y'.map f
      let Z'' := Z'.map f
      let W'' := W'.map f
      let R'' : Finset (Fin (m + 1)) := {Fin.last m}
      obtain ⟨_, hcmi, hR3, hR1, hci⟩ := copyTuple_step_info Q (Z' ∪ W') U
      have hbox'' : box (entVec Q') X'' Y'' Z'' W'' = box (entVec P) X Y Z W :=
        (hbox_copy Q (Z' ∪ W') U X' Y' Z' W').trans hbox
      have hzwx'' := (hcmi Z' W' X').trans hzwx
      have hxzw'' := (hcmi X' Z' W').trans hxzw
      have hxwz'' := (hcmi X' W' Z').trans hxwz
      have hR_ZWR := hR3 Z' W' Finset.subset_union_left Finset.subset_union_right
      have hR_ZW := hR1 Z' W' Finset.subset_union_left Finset.subset_union_right
      have hR_WZ := hR1 W' Z' Finset.subset_union_right Finset.subset_union_left
      have hpm := entVec_isPolymatroid Q'
      have hci_XY : vecCondMutualInfo (entVec Q') R'' (X'' ∪ Y'') (Z'' ∪ W'') = 0 := by
        simpa only [Finset.map_union] using hci (X' ∪ Y')
      have hci_X : vecCondMutualInfo (entVec Q') R'' X'' (Z'' ∪ W'') = 0 :=
        (hpm.vecCondMutualInfo_zero_split hci_XY).1
      have hstep := hstep_ineq hpm hci_XY
      have hUZ' : vecCondMutualInfo (entVec Q') (X'' ∪ R'') Z'' W'' ≤
          (((k + 1) + 1 : ℕ) : ℝ) * vecCondMutualInfo (entVec P) X Z W := by
        have hle := cmi_union_step hpm hci_X
        rw [hxzw'', hR_ZW] at hle
        cast_linarith
      have hUW' : vecCondMutualInfo (entVec Q') (X'' ∪ R'') W'' Z'' ≤
          (((k + 1) + 1 : ℕ) : ℝ) * vecCondMutualInfo (entVec P) X W Z := by
        have hle := cmi_union_step hpm (by rw [Finset.union_comm W'' Z'']; exact hci_X)
        rw [hxwz'', hR_WZ] at hle
        cast_linarith
      have hZWU' : vecCondMutualInfo (entVec Q') Z'' W'' (X'' ∪ R'') ≤
          ((k + 1 : ℕ) : ℝ) * box (entVec P) X Y Z W + vecCondMutualInfo (entVec P) Z W X +
            ((((k + 1) * (k + 2) : ℕ) : ℝ) / 2) *
              (vecCondMutualInfo (entVec P) X Z W + vecCondMutualInfo (entVec P) X W Z) := by
        rw [hbox'', hR_ZWR, hR_ZW, hR_WZ] at hstep
        have htri : (((k + 1) * (k + 2) : ℕ) : ℝ) / 2 =
            ((k * (k + 1) : ℕ) : ℝ) / 2 + ((k + 1 : ℕ) : ℝ) := by
          push_cast
          ring
        rw [htri]
        cast_linarith
      exact ⟨m + 1, copyAlphabet β U, inferInstance, Q', X'', Y'', Z'', W'', X'' ∪ R'',
        hbox'', hzwx'', hxzw'', hxwz'', hUZ', hUW', hZWU'⟩

private theorem dfzRule2_one_step_identity {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : IsPolymatroid h) {A B C D R : Finset (Fin n)}
    (hci : vecCondMutualInfo h R (A ∪ B) (C ∪ D) = 0) :
    vecCondMutualInfo h C D (A ∪ R) ≤
      ingletonExpr h C D A B + vecCondMutualInfo h C D R +
        vecCondMutualInfo h R C D + vecCondMutualInfo h R D C := by
  have hnn1 := hh.vecCondMutualInfo_nonneg A R C
  have hnn2 := hh.vecCondMutualInfo_nonneg A R D
  have hnn3 := hh.vecCondMutualInfo_nonneg B R C
  have hnn4 := hh.vecCondMutualInfo_nonneg B R D
  have hnn5 := hh.vecCondMutualInfo_nonneg C D (B ∪ R)
  have hnn6 := hh.vecCondMutualInfo_nonneg A B R
  have hnn7 := hh.vecCondMutualInfo_nonneg R (C ∪ D) (A ∪ B)
  have ⟨hzeroA, hzeroB⟩ := hh.vecCondMutualInfo_zero_split hci
  have hid :
      vecCondMutualInfo h A R C + vecCondMutualInfo h A R D + vecCondMutualInfo h C D (A ∪ R) +
        vecCondMutualInfo h B R C + vecCondMutualInfo h B R D + vecCondMutualInfo h C D (B ∪ R) +
        vecCondMutualInfo h A B R + vecCondMutualInfo h R (C ∪ D) (A ∪ B) -
        vecCondMutualInfo h R A (C ∪ D) - vecCondMutualInfo h R B (C ∪ D) -
        vecCondMutualInfo h R (A ∪ B) (C ∪ D) =
      ingletonExpr h C D A B + vecCondMutualInfo h C D R +
        vecCondMutualInfo h R C D + vecCondMutualInfo h R D C := by
    unfold ingletonExpr vecCondMutualInfo vecMutualInfo
    simp only [Finset.union_left_comm, Finset.union_comm]
    ring
  rw [hzeroA, hzeroB, hci] at hid
  linarith

private theorem matusFirst_one_step_identity {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : IsPolymatroid h) {C B A D R : Finset (Fin n)}
    (hci : vecCondMutualInfo h R (C ∪ B) (A ∪ D) = 0) :
    vecCondMutualInfo h A D (C ∪ R) ≤
      ingletonExpr h C D A B + vecCondMutualInfo h A D R +
        vecCondMutualInfo h R A D + vecCondMutualInfo h R D A := by
  have hnn1 := hh.vecCondMutualInfo_nonneg C R A
  have hnn2 := hh.vecCondMutualInfo_nonneg C R D
  have hnn3 := hh.vecCondMutualInfo_nonneg B R C
  have hnn4 := hh.vecCondMutualInfo_nonneg B R D
  have hnn5 := hh.vecCondMutualInfo_nonneg C D (B ∪ R)
  have hnn6 := hh.vecCondMutualInfo_nonneg A B R
  have hnn7 := hh.vecCondMutualInfo_nonneg R D (A ∪ B)
  have hnn8 := hh.vecCondMutualInfo_nonneg A R (B ∪ C ∪ D)
  have ⟨hzeroC, hzeroB⟩ := hh.vecCondMutualInfo_zero_split hci
  have hid :
      vecCondMutualInfo h C R A + vecCondMutualInfo h C R D + vecCondMutualInfo h A D (C ∪ R) +
        vecCondMutualInfo h B R C + vecCondMutualInfo h B R D + vecCondMutualInfo h C D (B ∪ R) +
        vecCondMutualInfo h A B R + vecCondMutualInfo h R D (A ∪ B) +
        vecCondMutualInfo h A R (B ∪ C ∪ D) -
        vecCondMutualInfo h R C (A ∪ D) - vecCondMutualInfo h R B (A ∪ D) -
        vecCondMutualInfo h R (C ∪ B) (A ∪ D) =
      ingletonExpr h C D A B + vecCondMutualInfo h A D R +
        vecCondMutualInfo h R A D + vecCondMutualInfo h R D A := by
    unfold ingletonExpr vecCondMutualInfo vecMutualInfo
    simp only [Finset.union_left_comm, Finset.union_comm]
    ring
  rw [hzeroB, hzeroC, hci] at hid
  linarith

private theorem continuous_vecMutualInfo {n : ℕ} (A B : Finset (Fin n)) :
    Continuous fun h : Finset (Fin n) → ℝ => vecMutualInfo h A B :=
  ((continuous_apply A).add (continuous_apply B)).sub (continuous_apply (A ∪ B))

private theorem continuous_vecCondMutualInfo {n : ℕ} (A B C : Finset (Fin n)) :
    Continuous fun h : Finset (Fin n) → ℝ => vecCondMutualInfo h A B C :=
  (((continuous_apply (A ∪ C)).add (continuous_apply (B ∪ C))).sub (continuous_apply C)).sub
    (continuous_apply (A ∪ B ∪ C))

private theorem continuous_ingletonExpr {n : ℕ} (A B C D : Finset (Fin n)) :
    Continuous fun h : Finset (Fin n) → ℝ => ingletonExpr h A B C D :=
  (((continuous_vecCondMutualInfo A B C).add (continuous_vecCondMutualInfo A B D)).add
    (continuous_vecMutualInfo C D)).sub (continuous_vecMutualInfo A B)

private theorem almostEntropic_nonneg_of_continuous {n : ℕ}
    {f : (Finset (Fin n) → ℝ) → ℝ} (hf : Continuous f)
    (hEnt : ∀ h ∈ EntropicRegion n, 0 ≤ f h) {h : Finset (Fin n) → ℝ}
    (hh : h ∈ AlmostEntropicCone n) : 0 ≤ f h :=
  closure_minimal (s := EntropicRegion n) (t := {v | 0 ≤ f v}) hEnt
    (isClosed_le continuous_const hf) hh

private theorem ingletonExpr_copyTuple {m : ℕ} {β : Fin m → Type} [∀ i, Finite (β i)]
    (Q : PMF (∀ i, β i)) (C U A B C' D' : Finset (Fin m)) :
    let f := Fin.castSuccEmb (n := m)
    ingletonExpr (entVec (copyTuple Q C U)) (A.map f) (B.map f) (C'.map f) (D'.map f) =
      ingletonExpr (entVec Q) A B C' D' := by
  intro f
  obtain ⟨hmi, hcmi, _, _, _⟩ := copyTuple_step_info Q C U
  unfold ingletonExpr
  rw [hcmi, hcmi, hmi, hmi]

/-- **Dougherty–Freiling–Zeger Rule [2] infinite non-Shannon family on `Γ*_n`**
([DoughertyFreilingZeger2011], Section XI, p. 36, under `(A, B, C, D)_DFZ = (C, D, A, B)`): for
every `s : ℕ`, every `h ∈ EntropicRegion n`, and any four subsets `A, B, C, D`,
`0 ≤ dfzRule2Expr s h A B C D`. -/
theorem dfzRule2_ineq_entropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ EntropicRegion n) (A B C D : Finset (Fin n)) :
    0 ≤ dfzRule2Expr s h A B C D := by
  rcases hh with ⟨α, hfin, P, rfl⟩
  obtain ⟨_, _, _, Q, _, _, C', D', U, _, _, _, _, _, _, hCDU⟩ :=
    copy_family_recursion (fun h X Y Z W => ingletonExpr h Z W X Y)
      (fun Q C U X Y Z W => ingletonExpr_copyTuple Q C U Z W X Y)
      (fun hh => dfzRule2_one_step_identity hh) P A B C D s
  have hnn := (entVec_isPolymatroid Q).vecCondMutualInfo_nonneg C' D' U
  unfold dfzRule2Expr
  linarith

/-- **Dougherty–Freiling–Zeger Rule [2] infinite non-Shannon family on `closure (Γ*_n)`**
([DoughertyFreilingZeger2011], Section XI, p. 36): every `h ∈ AlmostEntropicCone n` satisfies
`0 ≤ dfzRule2Expr s h A B C D` for all `s : ℕ`. -/
theorem dfzRule2_ineq_almostEntropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ AlmostEntropicCone n) (A B C D : Finset (Fin n)) :
    0 ≤ dfzRule2Expr s h A B C D := by
  refine almostEntropic_nonneg_of_continuous ?_
    (fun h' hh' => dfzRule2_ineq_entropic s hh' A B C D) hh
  exact (((continuous_const.mul (continuous_ingletonExpr C D A B)).add
    (continuous_vecCondMutualInfo C D A)).add
      (continuous_const.mul
        ((continuous_vecCondMutualInfo A C D).add (continuous_vecCondMutualInfo A D C))))

/-- **Zhang–Yeung non-Shannon inequality on `Γ*_n`** ([ZhangYeung1998], Section II, Theorem 3,
eqs. (20)–(21), p. 1442, under `(X, Y, Z, U) = (A, B, C, D)`): for every `h ∈ EntropicRegion n`
and any four subsets `A, B, C, D`, `0 ≤ zhangYeungExpr h A B C D`. -/
theorem zhangYeung_ineq_entropic {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ EntropicRegion n) (A B C D : Finset (Fin n)) :
    0 ≤ zhangYeungExpr h A B C D := by
  rw [← dfzRule2Expr_one_eq_zhangYeung]
  exact dfzRule2_ineq_entropic 1 hh A B C D

/-- **Zhang–Yeung non-Shannon inequality on `closure (Γ*_n)`** ([ZhangYeung1998], Section II,
Theorem 3, eqs. (20)–(21), p. 1442): every `h ∈ AlmostEntropicCone n` satisfies
`0 ≤ zhangYeungExpr h A B C D`. -/
theorem zhangYeung_ineq_almostEntropic {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ AlmostEntropicCone n) (A B C D : Finset (Fin n)) :
    0 ≤ zhangYeungExpr h A B C D := by
  rw [← dfzRule2Expr_one_eq_zhangYeung]
  exact dfzRule2_ineq_almostEntropic 1 hh A B C D

/-- **Matúš's first infinite non-Shannon family on `Γ*_n`** ([DoughertyFreilingZeger2011],
Section IX, eq. (80), p. 20, quoting [Matus2007], Corollary 3, formula (4), under
`(A, B, C, D)_DFZ = (C, D, A, B)`): for every `s : ℕ`, every `h ∈ EntropicRegion n`, and any four
subsets `A, B, C, D`, `0 ≤ matusFirstExpr s h A B C D`. At `s = 2` this matches eq. (37)
(Section V, p. 8) and eq. (82) (Section IX, p. 21) of [DoughertyFreilingZeger2011]. -/
theorem matusFirst_ineq_entropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ EntropicRegion n) (A B C D : Finset (Fin n)) :
    0 ≤ matusFirstExpr s h A B C D := by
  rcases hh with ⟨α, hfin, P, rfl⟩
  obtain ⟨_, _, _, Q, _, _, A', D', U, _, _, _, _, _, _, hADU⟩ :=
    copy_family_recursion (fun h X Y Z W => ingletonExpr h X W Z Y)
      (fun Q C U X Y Z W => ingletonExpr_copyTuple Q C U X W Z Y)
      (fun hh => matusFirst_one_step_identity hh) P C B A D s
  have hnn := (entVec_isPolymatroid Q).vecCondMutualInfo_nonneg A' D' U
  rw [vecCondMutualInfo_comm (entVec P) C A D] at hADU
  unfold matusFirstExpr
  linarith

/-- **Matúš's first infinite non-Shannon family on `closure (Γ*_n)`**
([DoughertyFreilingZeger2011], Section IX, eq. (80), p. 20): every `h ∈ AlmostEntropicCone n`
satisfies `0 ≤ matusFirstExpr s h A B C D` for all `s : ℕ`. -/
theorem matusFirst_ineq_almostEntropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ AlmostEntropicCone n) (A B C D : Finset (Fin n)) :
    0 ≤ matusFirstExpr s h A B C D := by
  refine almostEntropic_nonneg_of_continuous ?_
    (fun h' hh' => matusFirst_ineq_entropic s hh' A B C D) hh
  exact (((continuous_const.mul (continuous_ingletonExpr C D A B)).add
    (continuous_vecCondMutualInfo A D C)).add
      (continuous_const.mul
        ((continuous_vecCondMutualInfo C D A).add (continuous_vecCondMutualInfo A C D))))

private theorem matusFive_step_cmi {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : IsPolymatroid h) {A B C Z : Finset (Fin n)}
    (hZC : vecCondMutualInfo h Z C (A ∪ B) = 0) :
    vecCondMutualInfo h A Z C ≤ vecCondMutualInfo h A Z B + vecCondMutualInfo h A B C ∧
    vecCondMutualInfo h A C Z ≤ vecCondMutualInfo h A B Z + vecCondMutualInfo h A C B := by
  have hnn1 := hh.vecCondMutualInfo_nonneg A B (C ∪ Z)
  have hnn2 := hh.vecCondMutualInfo_nonneg C Z B
  have hid1 :
      vecCondMutualInfo h A B (C ∪ Z) + vecCondMutualInfo h C Z B -
        vecCondMutualInfo h Z C (A ∪ B) =
      vecCondMutualInfo h A Z B + vecCondMutualInfo h A B C - vecCondMutualInfo h A Z C := by
    unfold vecCondMutualInfo
    simp only [Finset.union_left_comm, Finset.union_comm]
    ring
  have hid2 :
      vecCondMutualInfo h A B (C ∪ Z) + vecCondMutualInfo h C Z B -
        vecCondMutualInfo h Z C (A ∪ B) =
      vecCondMutualInfo h A B Z + vecCondMutualInfo h A C B - vecCondMutualInfo h A C Z := by
    unfold vecCondMutualInfo
    simp only [Finset.union_left_comm, Finset.union_comm]
    ring
  rw [hZC] at hid1 hid2
  exact ⟨by linarith, by linarith⟩

private theorem matusFive_step_box {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : IsPolymatroid h) {A B C D Z : Finset (Fin n)}
    (hci : vecCondMutualInfo h Z (C ∪ D) (A ∪ B) = 0) :
    vecCondMutualInfo h C Z A ≤
      vecCondMutualInfo h B Z A + ingletonExpr h A B C D +
        vecCondMutualInfo h A Z B + vecCondMutualInfo h A B Z := by
  have hnn1 := hh.vecCondMutualInfo_nonneg A B (D ∪ Z)
  have hnn2 := hh.vecCondMutualInfo_nonneg A B (C ∪ Z)
  have hnn3 := hh.vecCondMutualInfo_nonneg A Z (C ∪ D)
  have hnn4 := hh.vecCondMutualInfo_nonneg B Z (A ∪ C ∪ D)
  have hnn5 := hh.vecCondMutualInfo_nonneg C D Z
  have hnn6 := hh.vecCondMutualInfo_nonneg C Z B
  have hnn7 := hh.vecCondMutualInfo_nonneg D Z B
  have hnn8 := hh.vecCondMutualInfo_nonneg D Z A
  have ⟨hZC, hZD⟩ := hh.vecCondMutualInfo_zero_split hci
  have hid :
      vecCondMutualInfo h A B (D ∪ Z) + vecCondMutualInfo h A B (C ∪ Z) +
        vecCondMutualInfo h A Z (C ∪ D) + vecCondMutualInfo h B Z (A ∪ C ∪ D) +
        vecCondMutualInfo h C D Z + vecCondMutualInfo h C Z B +
        vecCondMutualInfo h D Z B + vecCondMutualInfo h D Z A -
        vecCondMutualInfo h Z (C ∪ D) (A ∪ B) - vecCondMutualInfo h Z C (A ∪ B) -
        vecCondMutualInfo h Z D (A ∪ B) =
      vecCondMutualInfo h B Z A + ingletonExpr h A B C D +
        vecCondMutualInfo h A Z B + vecCondMutualInfo h A B Z - vecCondMutualInfo h C Z A := by
    unfold ingletonExpr vecCondMutualInfo vecMutualInfo
    simp only [Finset.union_left_comm, Finset.union_comm]
    ring
  rw [hci, hZC, hZD] at hid
  linarith

private theorem matusFive_step_boxAlt {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : IsPolymatroid h) {A B C D Z : Finset (Fin n)}
    (hci : vecCondMutualInfo h Z (C ∪ D) (A ∪ B) = 0) :
    vecCondMutualInfo h C Z A ≤
      vecCondMutualInfo h B Z A + ingletonExpr h A C B D +
        vecCondMutualInfo h A Z B + vecCondMutualInfo h A B Z := by
  have hnn1 := hh.vecCondMutualInfo_nonneg A B (C ∪ Z)
  have hnn2 := hh.vecCondMutualInfo_nonneg A C (D ∪ Z)
  have hnn3 := hh.vecCondMutualInfo_nonneg A Z (B ∪ D)
  have hnn4 := hh.vecCondMutualInfo_nonneg B D Z
  have hnn5 := hh.vecCondMutualInfo_nonneg B Z (A ∪ C ∪ D)
  have hnn6 := hh.vecCondMutualInfo_nonneg C Z B
  have hnn7 := hh.vecCondMutualInfo_nonneg D Z C
  have hnn8 := hh.vecCondMutualInfo_nonneg D Z A
  have ⟨hZC, hZD⟩ := hh.vecCondMutualInfo_zero_split hci
  have hid :
      vecCondMutualInfo h A B (C ∪ Z) + vecCondMutualInfo h A C (D ∪ Z) +
        vecCondMutualInfo h A Z (B ∪ D) + vecCondMutualInfo h B D Z +
        vecCondMutualInfo h B Z (A ∪ C ∪ D) + vecCondMutualInfo h C Z B +
        vecCondMutualInfo h D Z C + vecCondMutualInfo h D Z A -
        vecCondMutualInfo h Z (C ∪ D) (A ∪ B) - vecCondMutualInfo h Z C (A ∪ B) -
        vecCondMutualInfo h Z D (A ∪ B) =
      vecCondMutualInfo h B Z A + ingletonExpr h A C B D +
        vecCondMutualInfo h A Z B + vecCondMutualInfo h A B Z - vecCondMutualInfo h C Z A := by
    unfold ingletonExpr vecCondMutualInfo vecMutualInfo
    simp only [Finset.union_left_comm, Finset.union_comm]
    ring
  rw [hci, hZC, hZD] at hid
  linarith

private theorem matusFive_step_algebra {k : ℕ} {n : ℕ} {h : Finset (Fin n) → ℝ}
    {A B C Z : Finset (Fin n)} {box : ℝ}
    (hb : vecCondMutualInfo h C Z A ≤
      vecCondMutualInfo h B Z A + box + vecCondMutualInfo h A Z B + vecCondMutualInfo h A B Z)
    (hc1 : vecCondMutualInfo h A Z C ≤ vecCondMutualInfo h A Z B + vecCondMutualInfo h A B C)
    (hc2 : vecCondMutualInfo h A C Z ≤ vecCondMutualInfo h A B Z + vecCondMutualInfo h A C B)
    (ih : 0 ≤ vecCondMutualInfo h C Z A +
      (k : ℝ) * (box + vecCondMutualInfo h A Z C + vecCondMutualInfo h A C Z) +
      (((k * (k - 1) : ℕ) : ℝ) / 2) * (vecCondMutualInfo h A B C + vecCondMutualInfo h A C B)) :
    0 ≤ vecCondMutualInfo h B Z A +
      ((k + 1 : ℕ) : ℝ) * (box + vecCondMutualInfo h A Z B + vecCondMutualInfo h A B Z) +
      ((((k + 1) * ((k + 1) - 1) : ℕ) : ℝ) / 2) *
        (vecCondMutualInfo h A C B + vecCondMutualInfo h A B C) := by
  have htri : ((((k + 1) * ((k + 1) - 1) : ℕ) : ℝ) / 2) =
      (((k * (k - 1) : ℕ) : ℝ) / 2) + (k : ℝ) := by
    cases k with
    | zero => norm_num
    | succ m =>
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
  have hsum :
      (k : ℝ) * (vecCondMutualInfo h A Z C + vecCondMutualInfo h A C Z) ≤
      (k : ℝ) * (vecCondMutualInfo h A Z B + vecCondMutualInfo h A B Z +
        (vecCondMutualInfo h A C B + vecCondMutualInfo h A B C)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
  have hstep :
      vecCondMutualInfo h B Z A +
        ((k + 1 : ℕ) : ℝ) * (box + vecCondMutualInfo h A Z B + vecCondMutualInfo h A B Z) +
        ((((k * (k - 1) : ℕ) : ℝ) / 2) + (k : ℝ)) *
          (vecCondMutualInfo h A C B + vecCondMutualInfo h A B C) =
      (vecCondMutualInfo h C Z A +
        (k : ℝ) * (box + vecCondMutualInfo h A Z C + vecCondMutualInfo h A C Z) +
        (((k * (k - 1) : ℕ) : ℝ) / 2) * (vecCondMutualInfo h A B C + vecCondMutualInfo h A C B)) +
      (vecCondMutualInfo h B Z A + box + vecCondMutualInfo h A Z B + vecCondMutualInfo h A B Z -
        vecCondMutualInfo h C Z A) +
      ((k : ℝ) * (vecCondMutualInfo h A Z B + vecCondMutualInfo h A B Z +
        (vecCondMutualInfo h A C B + vecCondMutualInfo h A B C)) -
        (k : ℝ) * (vecCondMutualInfo h A Z C + vecCondMutualInfo h A C Z)) := by
    push_cast
    ring
  rw [htri]
  linarith

private theorem matusFive_step_combine {k : ℕ} {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : IsPolymatroid h) {A B C D Z : Finset (Fin n)}
    (hci : vecCondMutualInfo h Z (C ∪ D) (A ∪ B) = 0)
    (ih1 : 0 ≤ matusFiveExpr k h A C B D Z) (ih2 : 0 ≤ matusFiveAltExpr k h A C B D Z) :
    0 ≤ matusFiveExpr (k + 1) h A B C D Z ∧ 0 ≤ matusFiveAltExpr (k + 1) h A B C D Z := by
  have ⟨hZC, _⟩ := hh.vecCondMutualInfo_zero_split hci
  have ⟨hc1, hc2⟩ := matusFive_step_cmi hh hZC
  exact ⟨matusFive_step_algebra (matusFive_step_box hh hci) hc1 hc2 ih2,
    matusFive_step_algebra (matusFive_step_boxAlt hh hci) hc1 hc2 ih1⟩

private theorem matusFive_ineq_entropic_both :
    ∀ (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ},
      h ∈ EntropicRegion n → ∀ (A B C D Z : Finset (Fin n)),
        0 ≤ matusFiveExpr s h A B C D Z ∧ 0 ≤ matusFiveAltExpr s h A B C D Z
  | 0, _, _, hh, A, B, C, D, Z => by
      rcases hh with ⟨_, _, P, rfl⟩
      have hnn := (entVec_isPolymatroid P).vecCondMutualInfo_nonneg B Z A
      unfold matusFiveExpr matusFiveAltExpr
      constructor
      · norm_num
        linarith
      · norm_num
        linarith
  | k + 1, n, _, hh, A, B, C, D, Z => by
      rcases hh with ⟨α, hfin, P, rfl⟩
      let Q := copyTuple P (A ∪ B) Z
      let f := Fin.castSuccEmb (n := n)
      let A' := A.map f
      let B' := B.map f
      let C' := C.map f
      let D' := D.map f
      let Z' : Finset (Fin (n + 1)) := {Fin.last n}
      obtain ⟨_, hcmi, hR3, hR1, hci⟩ := copyTuple_step_info P (A ∪ B) Z
      have hci' : vecCondMutualInfo (entVec Q) Z' (C' ∪ D') (A' ∪ B') = 0 := by
        simpa only [Finset.map_union] using hci (C ∪ D)
      have ⟨ih1, ih2⟩ :=
        matusFive_ineq_entropic_both k ⟨copyAlphabet α Z, inferInstance, Q, rfl⟩ A' C' B' D' Z'
      have ⟨h1, h2⟩ := matusFive_step_combine (entVec_isPolymatroid Q) hci' ih1 ih2
      have hABZ : vecCondMutualInfo (entVec Q) A' B' Z' = vecCondMutualInfo (entVec P) A B Z :=
        hR3 A B Finset.subset_union_left Finset.subset_union_right
      have hAZB : vecCondMutualInfo (entVec Q) A' Z' B' = vecCondMutualInfo (entVec P) A Z B := by
        rw [vecCondMutualInfo_comm _ A' Z', vecCondMutualInfo_comm _ A Z]
        exact hR1 A B Finset.subset_union_left Finset.subset_union_right
      have hBZA : vecCondMutualInfo (entVec Q) B' Z' A' = vecCondMutualInfo (entVec P) B Z A := by
        rw [vecCondMutualInfo_comm _ B' Z', vecCondMutualInfo_comm _ B Z]
        exact hR1 B A Finset.subset_union_right Finset.subset_union_left
      have hing1 := ingletonExpr_copyTuple P (A ∪ B) Z A B C D
      have hing2 := ingletonExpr_copyTuple P (A ∪ B) Z A C B D
      unfold matusFiveExpr at h1 ⊢
      unfold matusFiveAltExpr at h2 ⊢
      rw [hBZA, hAZB, hABZ, hcmi A C B, hcmi A B C] at h1 h2
      rw [hing1] at h1
      rw [hing2] at h2
      exact ⟨h1, h2⟩

/-- **Matúš's five-variable infinite non-Shannon family on `Γ*_n`** ([CsirmazCsirmaz2025],
Section 9, Theorem 22, eq. (29), p. 34, crediting [Matus2007]): for every `s : ℕ`, every
`h ∈ EntropicRegion n`, and any five subsets `A, B, C, D, Z`,
`0 ≤ matusFiveExpr s h A B C D Z`. -/
theorem matusFive_ineq_entropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ EntropicRegion n) (A B C D Z : Finset (Fin n)) :
    0 ≤ matusFiveExpr s h A B C D Z :=
  (matusFive_ineq_entropic_both s hh A B C D Z).1

/-- **Matúš's five-variable infinite non-Shannon family (companion Ingleton variant) on `Γ*_n`**
([CsirmazCsirmaz2025], Section 9, Theorem 22, eq. (29), p. 34): for every `s : ℕ`, every
`h ∈ EntropicRegion n`, and any five subsets `A, B, C, D, Z`,
`0 ≤ matusFiveAltExpr s h A B C D Z`. -/
theorem matusFiveAlt_ineq_entropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ EntropicRegion n) (A B C D Z : Finset (Fin n)) :
    0 ≤ matusFiveAltExpr s h A B C D Z :=
  (matusFive_ineq_entropic_both s hh A B C D Z).2

/-- **Matúš's five-variable infinite non-Shannon family on `closure (Γ*_n)`**
([CsirmazCsirmaz2025], Section 9, Theorem 22, eq. (29), p. 34): every `h ∈ AlmostEntropicCone n`
satisfies `0 ≤ matusFiveExpr s h A B C D Z` for all `s : ℕ`. -/
theorem matusFive_ineq_almostEntropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ AlmostEntropicCone n) (A B C D Z : Finset (Fin n)) :
    0 ≤ matusFiveExpr s h A B C D Z := by
  refine almostEntropic_nonneg_of_continuous ?_
    (fun h' hh' => matusFive_ineq_entropic s hh' A B C D Z) hh
  exact (((continuous_vecCondMutualInfo B Z A).add
    (continuous_const.mul
      (((continuous_ingletonExpr A B C D).add (continuous_vecCondMutualInfo A Z B)).add
        (continuous_vecCondMutualInfo A B Z)))).add
    (continuous_const.mul
      ((continuous_vecCondMutualInfo A C B).add (continuous_vecCondMutualInfo A B C))))

/-- **Matúš's five-variable infinite non-Shannon family (companion variant) on `closure (Γ*_n)`**
([CsirmazCsirmaz2025], Section 9, Theorem 22, eq. (29), p. 34): every `h ∈ AlmostEntropicCone n`
satisfies `0 ≤ matusFiveAltExpr s h A B C D Z` for all `s : ℕ`. -/
theorem matusFiveAlt_ineq_almostEntropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ AlmostEntropicCone n) (A B C D Z : Finset (Fin n)) :
    0 ≤ matusFiveAltExpr s h A B C D Z := by
  refine almostEntropic_nonneg_of_continuous ?_
    (fun h' hh' => matusFiveAlt_ineq_entropic s hh' A B C D Z) hh
  exact (((continuous_vecCondMutualInfo B Z A).add
    (continuous_const.mul
      (((continuous_ingletonExpr A C B D).add (continuous_vecCondMutualInfo A Z B)).add
        (continuous_vecCondMutualInfo A B Z)))).add
    (continuous_const.mul
      ((continuous_vecCondMutualInfo A C B).add (continuous_vecCondMutualInfo A B C))))

/-- **Matúš's second infinite non-Shannon family on `Γ*_n`** ([DoughertyFreilingZeger2011],
Section IX, eq. (81), p. 21, quoting [Matus2007], under `(A, B, C, D)_DFZ = (C, D, A, B)`): for
every `s : ℕ`, every `h ∈ EntropicRegion n`, and any four subsets `A, B, C, D`,
`0 ≤ matusSecondExpr s h A B C D`. Obtained as the `Z = B` specialization of
`matusFive_ineq_entropic`. -/
theorem matusSecond_ineq_entropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ EntropicRegion n) (A B C D : Finset (Fin n)) :
    0 ≤ matusSecondExpr s h A B C D := by
  rw [← matusFiveExpr_eq_matusSecond]
  exact matusFive_ineq_entropic s hh C D A B B

/-- **Matúš's second infinite non-Shannon family on `closure (Γ*_n)`**
([DoughertyFreilingZeger2011], Section IX, eq. (81), p. 21): every `h ∈ AlmostEntropicCone n`
satisfies `0 ≤ matusSecondExpr s h A B C D` for all `s : ℕ`. -/
theorem matusSecond_ineq_almostEntropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ AlmostEntropicCone n) (A B C D : Finset (Fin n)) :
    0 ≤ matusSecondExpr s h A B C D := by
  rw [← matusFiveExpr_eq_matusSecond]
  exact matusFive_ineq_almostEntropic s hh C D A B B

private theorem entVec_map_of_injective {Ω : Type*} {n : ℕ} {T : Fin n → Type}
    [∀ i, Finite (T i)] (ν : PMF Ω) (tuple : Ω → ∀ i, T i) (S : Finset (Fin n))
    {τ : Type*} [Finite τ] (g : (∀ i : ↥S, T i) → τ) (hg : Function.Injective g)
    (f : Ω → τ) (hfg : ∀ ω, g (S.restrict (tuple ω)) = f ω) :
    entVec (ν.map tuple) S = entropy (ν.map f) := by
  rw [entVec, PMF.map_comp, ← entropy_map_of_injective _ hg, PMF.map_comp]
  exact congrArg entropy (congrArg (ν.map ·) (funext hfg))

private theorem entVec_map_one {Ω : Type*} {n : ℕ} {T : Fin n → Type} [∀ i, Finite (T i)]
    (ν : PMF Ω) (tuple : Ω → ∀ i, T i) {i : Fin n} {τ : Type*} [Finite τ]
    (f : Ω → τ) (e : τ ≃ T i) (hi : ∀ ω, tuple ω i = e (f ω)) :
    entVec (ν.map tuple) {i} = entropy (ν.map f) :=
  entVec_map_of_injective ν tuple {i} (fun y => e.symm (y ⟨i, by simp⟩))
    (fun _ _ h => funext fun ⟨r, hr⟩ => by
      obtain rfl := Finset.mem_singleton.mp hr
      exact e.symm.injective h)
    f fun ω => by simp [Finset.restrict, hi ω]

private theorem entVec_map_two {Ω : Type*} {n : ℕ} {T : Fin n → Type} [∀ i, Finite (T i)]
    (ν : PMF Ω) (tuple : Ω → ∀ i, T i) {i j : Fin n} {τ₁ τ₂ : Type*} [Finite τ₁] [Finite τ₂]
    (f₁ : Ω → τ₁) (f₂ : Ω → τ₂) (e₁ : τ₁ ≃ T i) (e₂ : τ₂ ≃ T j)
    (h₁ : ∀ ω, tuple ω i = e₁ (f₁ ω)) (h₂ : ∀ ω, tuple ω j = e₂ (f₂ ω)) :
    entVec (ν.map tuple) ({i} ∪ {j}) = entropy (ν.map fun ω => (f₁ ω, f₂ ω)) :=
  entVec_map_of_injective ν tuple ({i} ∪ {j})
    (fun y => (e₁.symm (y ⟨i, by simp⟩), e₂.symm (y ⟨j, by simp⟩)))
    (fun _ _ h => funext fun ⟨r, hr⟩ => by
      rcases Finset.mem_union.mp hr with hr | hr
      · obtain rfl := Finset.mem_singleton.mp hr
        exact e₁.symm.injective (congrArg Prod.fst h)
      · obtain rfl := Finset.mem_singleton.mp hr
        exact e₂.symm.injective (congrArg Prod.snd h))
    (fun ω => (f₁ ω, f₂ ω)) fun ω => by simp [Finset.restrict, h₁ ω, h₂ ω]

private theorem entVec_map_three {Ω : Type*} {n : ℕ} {T : Fin n → Type} [∀ i, Finite (T i)]
    (ν : PMF Ω) (tuple : Ω → ∀ i, T i) {i j k : Fin n} {τ₁ τ₂ τ₃ : Type*}
    [Finite τ₁] [Finite τ₂] [Finite τ₃]
    (f₁ : Ω → τ₁) (f₂ : Ω → τ₂) (f₃ : Ω → τ₃)
    (e₁ : τ₁ ≃ T i) (e₂ : τ₂ ≃ T j) (e₃ : τ₃ ≃ T k)
    (h₁ : ∀ ω, tuple ω i = e₁ (f₁ ω)) (h₂ : ∀ ω, tuple ω j = e₂ (f₂ ω))
    (h₃ : ∀ ω, tuple ω k = e₃ (f₃ ω)) :
    entVec (ν.map tuple) ({i} ∪ ({j} ∪ {k})) = entropy (ν.map fun ω => (f₁ ω, f₂ ω, f₃ ω)) :=
  entVec_map_of_injective ν tuple ({i} ∪ ({j} ∪ {k}))
    (fun y => (e₁.symm (y ⟨i, by simp⟩), e₂.symm (y ⟨j, by simp⟩), e₃.symm (y ⟨k, by simp⟩)))
    (fun _ _ h => funext fun ⟨r, hr⟩ => by
      rcases Finset.mem_union.mp hr with hr | hr
      · obtain rfl := Finset.mem_singleton.mp hr
        exact e₁.symm.injective (congrArg Prod.fst h)
      · rcases Finset.mem_union.mp hr with hr | hr
        · obtain rfl := Finset.mem_singleton.mp hr
          exact e₂.symm.injective (congrArg (fun p => p.2.1) h)
        · obtain rfl := Finset.mem_singleton.mp hr
          exact e₃.symm.injective (congrArg (fun p => p.2.2) h))
    (fun ω => (f₁ ω, f₂ ω, f₃ ω)) fun ω => by simp [Finset.restrict, h₁ ω, h₂ ω, h₃ ω]

/-- **Direct PMF form of the Zhang–Yeung inequality** ([ZhangYeung1998], Section II, Theorem 3,
eqs. (20)–(21), p. 1442, under `(X, Y, Z, U) = (A, B, C, D)`, for finite-alphabet `PMF`s):
for any joint law `ν : PMF Ω` and any four finite-valued random variables `A, B, C, D`,
`2 I(C; D) ≤ I(A; B) + I(A; (C, D)) + 3 I(C; D | A) + I(C; D | B)`. -/
theorem zhangYeung_ineq_pmf {Ω α β γ δ : Type*} [Finite α] [Finite β] [Finite γ] [Finite δ]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ) :
    2 * mutualInfo (ν.map fun ω => (C ω, D ω)) ≤
      mutualInfo (ν.map fun ω => (A ω, B ω)) +
        mutualInfo (ν.map fun ω => (A ω, (C ω, D ω))) +
        3 * condMutualInfo (ν.map fun ω => (A ω, C ω, D ω)) +
        condMutualInfo (ν.map fun ω => (B ω, C ω, D ω)) := by
  let eA := Finite.equivFin α
  let eB := Finite.equivFin β
  let eC := Finite.equivFin γ
  let eD := Finite.equivFin δ
  let T : Fin 4 → Type
    | 0 => Fin (Nat.card α)
    | 1 => Fin (Nat.card β)
    | 2 => Fin (Nat.card γ)
    | 3 => Fin (Nat.card δ)
  have hfinT : ∀ i : Fin 4, Finite (T i) := fun i => by fin_cases i <;> exact inferInstance
  let tuple (ω : Ω) : ∀ i : Fin 4, T i
    | 0 => eA (A ω)
    | 1 => eB (B ω)
    | 2 => eC (C ω)
    | 3 => eD (D ω)
  have hzy := zhangYeung_ineq_entropic ⟨T, hfinT, ν.map tuple, rfl⟩ {0} {1} {2} {3}
  rw [zhangYeungExpr_eq_classic] at hzy
  have hA := entVec_map_one ν tuple (i := 0) A eA fun _ => rfl
  have hB := entVec_map_one ν tuple (i := 1) B eB fun _ => rfl
  have hC := entVec_map_one ν tuple (i := 2) C eC fun _ => rfl
  have hD := entVec_map_one ν tuple (i := 3) D eD fun _ => rfl
  have hAB := entVec_map_two ν tuple (i := 0) (j := 1) A B eA eB (fun _ => rfl) fun _ => rfl
  have hCD := entVec_map_two ν tuple (i := 2) (j := 3) C D eC eD (fun _ => rfl) fun _ => rfl
  have hAC := entVec_map_two ν tuple (i := 0) (j := 2) A C eA eC (fun _ => rfl) fun _ => rfl
  have hAD := entVec_map_two ν tuple (i := 0) (j := 3) A D eA eD (fun _ => rfl) fun _ => rfl
  have hBC := entVec_map_two ν tuple (i := 1) (j := 2) B C eB eC (fun _ => rfl) fun _ => rfl
  have hBD := entVec_map_two ν tuple (i := 1) (j := 3) B D eB eD (fun _ => rfl) fun _ => rfl
  have hACD := entVec_map_three ν tuple (i := 0) (j := 2) (k := 3) A C D eA eC eD
    (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  have hBCD := entVec_map_three ν tuple (i := 1) (j := 2) (k := 3) B C D eB eC eD
    (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  unfold vecMutualInfo vecCondMutualInfo at hzy
  simp only [Finset.union_comm ({2} : Finset (Fin 4)) {0},
    Finset.union_comm ({3} : Finset (Fin 4)) {0}, Finset.union_comm ({2} : Finset (Fin 4)) {1},
    Finset.union_comm ({3} : Finset (Fin 4)) {1},
    Finset.union_comm ({2} ∪ {3} : Finset (Fin 4)) {0},
    Finset.union_comm ({2} ∪ {3} : Finset (Fin 4)) {1}] at hzy
  rw [hA, hB, hC, hD, hAB, hCD, hAC, hAD, hBC, hBD, hACD, hBCD] at hzy
  rw [mutualInfo_map, mutualInfo_map, mutualInfo_map, condMutualInfo_map, condMutualInfo_map]
  linarith

end NonShannonInequalities

/-! ### Section 5: Strict Separation `closure (Γ*_n) ≠ Γ_n` for `n ≥ 4` -/

section Separation

/-- The 4-variable witness polymatroid of [ZhangYeung1998], Section II, Theorem 4 (p. 1443),
with scale `a = 1` and `(X, Y, Z, U) = (0, 1, 2, 3)`: `∅ ↦ 0`, singletons `↦ 2`, `{0, 1} ↦ 4`,
the other five pairs `↦ 3`, and subsets of size `≥ 3 ↦ 4`. -/
@[expose] def vamos4Vec (S : Finset (Fin 4)) : ℝ :=
  if S = ∅ then 0
  else if S.card = 1 then 2
  else if S = ({0, 1} : Finset (Fin 4)) then 4
  else if S.card = 2 then 3
  else 4

private def vamos4Nat (S : Finset (Fin 4)) : ℕ :=
  if S = ∅ then 0
  else if S.card = 1 then 2
  else if S = ({0, 1} : Finset (Fin 4)) then 4
  else if S.card = 2 then 3
  else 4

private theorem vamos4Vec_eq_nat (S : Finset (Fin 4)) : vamos4Vec S = (vamos4Nat S : ℝ) := by
  unfold vamos4Vec vamos4Nat
  split_ifs <;> norm_num

private theorem vamos4Nat_mono_submod_decide :
    (∀ S T : Finset (Fin 4), S ⊆ T → vamos4Nat S ≤ vamos4Nat T) ∧
    (∀ S T : Finset (Fin 4),
      vamos4Nat (S ∪ T) + vamos4Nat (S ∩ T) ≤ vamos4Nat S + vamos4Nat T) := by
  decide

/-- `vamos4Vec` is a Shannon polymatroid (`vamos4Vec ∈ Γ_4`). -/
theorem vamos4Vec_isPolymatroid : IsPolymatroid vamos4Vec where
  empty_eq := by simp [vamos4Vec]
  mono hST := by
    rw [vamos4Vec_eq_nat, vamos4Vec_eq_nat]
    exact Nat.cast_le.mpr (vamos4Nat_mono_submod_decide.1 _ _ hST)
  submod S T := by
    simp only [vamos4Vec_eq_nat]
    exact_mod_cast vamos4Nat_mono_submod_decide.2 S T

/-- The 4-variable Zhang–Yeung witness violates `zhangYeungExpr` by `-1`. -/
theorem zhangYeungExpr_vamos4Vec : zhangYeungExpr vamos4Vec {0} {1} {2} {3} = -1 := by
  have hint :
      ((vamos4Nat {0, 2} : ℤ) + vamos4Nat {0, 3} - vamos4Nat {0} - vamos4Nat {0, 2, 3} +
        (vamos4Nat {1, 2} + vamos4Nat {1, 3} - vamos4Nat {1} - vamos4Nat {1, 2, 3}) +
        (vamos4Nat {0} + vamos4Nat {1} - vamos4Nat {0, 1}) -
        (vamos4Nat {2} + vamos4Nat {3} - vamos4Nat {2, 3})) +
      ((vamos4Nat {0, 2} : ℤ) + vamos4Nat {0, 3} - vamos4Nat {0} - vamos4Nat {0, 2, 3}) +
      ((vamos4Nat {0, 3} : ℤ) + vamos4Nat {2, 3} - vamos4Nat {3} - vamos4Nat {0, 2, 3}) +
      ((vamos4Nat {0, 2} : ℤ) + vamos4Nat {2, 3} - vamos4Nat {2} - vamos4Nat {0, 2, 3}) = -1 := by
    decide
  have hcast := congrArg (Int.cast (R := ℝ)) hint
  have e1 : ({2} : Finset (Fin 4)) ∪ {0} = {0, 2} := by decide
  have e2 : ({3} : Finset (Fin 4)) ∪ {0} = {0, 3} := by decide
  have e3 : ({2} : Finset (Fin 4)) ∪ {3} ∪ {0} = {0, 2, 3} := by decide
  have e4 : ({2} : Finset (Fin 4)) ∪ {1} = {1, 2} := by decide
  have e5 : ({3} : Finset (Fin 4)) ∪ {1} = {1, 3} := by decide
  have e6 : ({2} : Finset (Fin 4)) ∪ {3} ∪ {1} = {1, 2, 3} := by decide
  have e7 : ({0} : Finset (Fin 4)) ∪ {1} = {0, 1} := by decide
  have e8 : ({2} : Finset (Fin 4)) ∪ {3} = {2, 3} := by decide
  have e9 : ({0} : Finset (Fin 4)) ∪ {3} = {0, 3} := by decide
  have e10 : ({0} : Finset (Fin 4)) ∪ {2} ∪ {3} = {0, 2, 3} := by decide
  have e11 : ({0} : Finset (Fin 4)) ∪ {2} = {0, 2} := by decide
  have e12 : ({3} : Finset (Fin 4)) ∪ {2} = {2, 3} := by decide
  have e13 : ({0} : Finset (Fin 4)) ∪ {3} ∪ {2} = {0, 2, 3} := by decide
  unfold zhangYeungExpr ingletonExpr vecCondMutualInfo vecMutualInfo
  rw [e3, e6, e10, e13, e1, e2, e4, e5, e7, e8, e9, e11, e12]
  simp only [vamos4Vec_eq_nat]
  cast_linarith [hcast]

private theorem vamos4Vec_cmi_zero {X Y Z : Finset (Fin 4)}
    (h : (vamos4Nat (X ∪ Z) : ℤ) + vamos4Nat (Y ∪ Z) - vamos4Nat Z - vamos4Nat (X ∪ Y ∪ Z) = 0) :
    vecCondMutualInfo vamos4Vec X Y Z = 0 := by
  have hcast := congrArg (Int.cast (R := ℝ)) h
  unfold vecCondMutualInfo
  simp only [vamos4Vec_eq_nat]
  cast_linarith [hcast]

/-- Every member of Matúš's second infinite family evaluates to `-s` on `vamos4Vec`, so every
`s ≥ 1` member separates `vamos4Vec` from `AlmostEntropicCone 4`. -/
theorem matusSecondExpr_vamos4Vec (s : ℕ) :
    matusSecondExpr s vamos4Vec {0} {1} {2} {3} = -(s : ℝ) := by
  have hc1 : vecCondMutualInfo vamos4Vec {2} {3} {0} = 0 := vamos4Vec_cmi_zero (by decide)
  have hc2 : vecCondMutualInfo vamos4Vec {2} {0} {3} = 0 := vamos4Vec_cmi_zero (by decide)
  have hc3 : vecCondMutualInfo vamos4Vec {2} {3} {1} = 0 := vamos4Vec_cmi_zero (by decide)
  have hc4 : vecCondMutualInfo vamos4Vec {2} {1} {3} = 0 := vamos4Vec_cmi_zero (by decide)
  have hc5 : vecCondMutualInfo vamos4Vec {3} {1} {2} = 0 := vamos4Vec_cmi_zero (by decide)
  have hmi :
      ((vamos4Nat {0} : ℤ) + vamos4Nat {1} - vamos4Nat ({0} ∪ {1}) -
        (vamos4Nat {2} + vamos4Nat {3} - vamos4Nat ({2} ∪ {3})) = -1) := by
    decide
  have hmiCast := congrArg (Int.cast (R := ℝ)) hmi
  have hing : ingletonExpr vamos4Vec {2} {3} {0} {1} = -1 := by
    unfold ingletonExpr
    rw [hc1, hc3]
    unfold vecMutualInfo
    simp only [vamos4Vec_eq_nat]
    cast_linarith [hmiCast]
  unfold matusSecondExpr
  rw [hing, hc1, hc2, hc3, hc4, hc5]
  ring

/-- Strict separation `closure (Γ*_4) ⊊ Γ_4` ([ZhangYeung1998], Section II, Theorem 4, p. 1443):
`vamos4Vec` is a Shannon polymatroid that does not lie in `AlmostEntropicCone 4`. -/
theorem vamos4Vec_not_mem_almostEntropic : vamos4Vec ∉ AlmostEntropicCone 4 := by
  intro hmem
  have hge := zhangYeung_ineq_almostEntropic hmem {0} {1} {2} {3}
  rw [zhangYeungExpr_vamos4Vec] at hge
  linarith

/-- Lifting `vamos4Vec` to `n ≥ 4` variables by restricting to the first four coordinates. -/
@[expose] def vamosVec {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n)) : ℝ :=
  vamos4Vec (Finset.univ.filter fun i : Fin 4 => (⟨i.val, lt_of_lt_of_le i.isLt hn⟩ : Fin n) ∈ S)

/-- `vamosVec hn` is a Shannon polymatroid for every `n ≥ 4`. -/
theorem vamosVec_isPolymatroid {n : ℕ} (hn : 4 ≤ n) : IsPolymatroid (vamosVec hn) := by
  let emb : Fin 4 ↪ Fin n :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hn⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  let restrict4 (S : Finset (Fin n)) : Finset (Fin 4) := Finset.univ.filter fun i => emb i ∈ S
  exact
    { empty_eq := by
        simpa [vamosVec] using vamos4Vec_isPolymatroid.empty_eq
      mono := fun hST => vamos4Vec_isPolymatroid.mono fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hST hi
      submod := fun S T => by
        have hu : restrict4 (S ∪ T) = restrict4 S ∪ restrict4 T := by
          ext i
          simp [restrict4]
        have hi : restrict4 (S ∩ T) = restrict4 S ∩ restrict4 T := by
          ext i
          simp [restrict4]
        change vamos4Vec (restrict4 (S ∪ T)) + vamos4Vec (restrict4 (S ∩ T)) ≤
          vamos4Vec (restrict4 S) + vamos4Vec (restrict4 T)
        rw [hu, hi]
        exact vamos4Vec_isPolymatroid.submod (restrict4 S) (restrict4 T) }

/-- **Zhang–Yeung separation for all `n ≥ 4`** ([ZhangYeung1998], Section II, Theorem 4,
eq. (26), p. 1443): for every `n ≥ 4`, `AlmostEntropicCone n ≠ {h | IsPolymatroid h}`. -/
theorem almostEntropicCone_ne_polymatroids {n : ℕ} (hn : 4 ≤ n) :
    AlmostEntropicCone n ≠ {h | IsPolymatroid h} := by
  let emb : Fin 4 ↪ Fin n :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hn⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  let restrict4 (S : Finset (Fin n)) : Finset (Fin 4) := Finset.univ.filter fun i => emb i ∈ S
  have hpm : IsPolymatroid (vamosVec hn) := vamosVec_isPolymatroid hn
  have hmap : ∀ A : Finset (Fin 4), vamosVec hn (A.map emb) = vamos4Vec A := fun A => by
    have hfilt : restrict4 (A.map emb) = A := by
      ext i
      simp [restrict4]
    exact congrArg vamos4Vec hfilt
  have hnot : vamosVec hn ∉ AlmostEntropicCone n := by
    intro hmem
    have hge := zhangYeung_ineq_almostEntropic hmem
      (({0} : Finset (Fin 4)).map emb) (({1} : Finset (Fin 4)).map emb)
      (({2} : Finset (Fin 4)).map emb) (({3} : Finset (Fin 4)).map emb)
    have hval : zhangYeungExpr (vamosVec hn)
        (({0} : Finset (Fin 4)).map emb) (({1} : Finset (Fin 4)).map emb)
        (({2} : Finset (Fin 4)).map emb) (({3} : Finset (Fin 4)).map emb) =
        zhangYeungExpr vamos4Vec {0} {1} {2} {3} := by
      unfold zhangYeungExpr ingletonExpr vecCondMutualInfo vecMutualInfo
      simp only [← Finset.map_union, hmap]
    rw [hval, zhangYeungExpr_vamos4Vec] at hge
    linarith
  intro heq
  exact hnot (heq.symm ▸ hpm)

end Separation

end Cslib.Probability.PMF
