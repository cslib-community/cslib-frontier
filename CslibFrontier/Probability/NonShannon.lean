/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Topology.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Copy Lemma and non-Shannon information inequalities

Shannon-type information inequalities are the nonnegative linear combinations of monotonicity
and submodularity of finite Shannon entropy; their feasible region on `n` random variables is the
polymatroid cone `Γ_n` (`IsPolymatroid`). The region of entropy vectors realized by finite random
variables is `EntropicRegion n` (`Γ*_n`), and its topological closure is `AlmostEntropicCone n`
(`closure (Γ*_n)`).

For `n ≥ 4`, the inclusion `closure (Γ*_n) ⊆ Γ_n` is strict. Starting from the **Copy Lemma**
(`condCopy`, lifted to finite tuples as `copyTuple`), which adjoins an independent conditional
copy of a random variable given a conditioning variable, this file proves:

* The Zhang–Yeung non-Shannon information inequality (`zhangYeung_ineq_entropic`,
  `zhangYeung_ineq_almostEntropic`, and the direct PMF form `zhangYeung_ineq_pmf`)
  [ZhangYeung1998].
* Matúš's two infinite families `M_s^{(A)}` and `M_s^{(C)}` of non-Shannon information
  inequalities (`matusA_ineq_entropic`, `matusA_ineq_almostEntropic`, `matusC_ineq_entropic`,
  `matusC_ineq_almostEntropic`) [Matus2007], where `M_1^{(A)}` coincides with Zhang–Yeung and
  `M_2^{(C)}` is a Dougherty–Freiling–Zeger inequality [DoughertyFreilingZeger2006].
* Strict separation `closure (Γ*_4) ⊊ Γ_4` via the 4-variable Vámos polymatroid (`vamos4Vec`,
  `vamos4Vec_isPolymatroid`, `vamos4Vec_not_mem_almostEntropic`), together with Matúš's infinite
  separating family `hMix s` (`hMix_separates_matusA`), showing that for every `s`, `hMix s ∈ Γ_4`
  satisfies `M_k^{(A)}(hMix s) ≥ 1/2` for all `1 ≤ k ≤ s` while violating `M_{s+1}^{(A)}` by `-1/2`.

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
  `Cslib.Probability.PMF.matusAExpr`, `Cslib.Probability.PMF.matusCExpr`: linear information
  expressions on entropy vectors.
* `Cslib.Probability.PMF.vamos4Vec`, `Cslib.Probability.PMF.hMix`: separating polymatroids in
  `Γ_4 \ closure (Γ*_4)`.

## Main results

* `Cslib.Probability.PMF.condCopy_map_orig`, `.condCopy_map_copy`,
  `.condMutualInfo_condCopy_eq_zero`: the Copy Lemma.
* `Cslib.Probability.PMF.entVec_isPolymatroid`: every finite tuple's entropy vector is a
  polymatroid.
* `Cslib.Probability.PMF.matusA_ineq_entropic`, `.matusA_ineq_almostEntropic`,
  `.matusC_ineq_entropic`, `.matusC_ineq_almostEntropic`: Matúš's infinite non-Shannon families.
* `Cslib.Probability.PMF.zhangYeung_ineq_entropic`, `.zhangYeung_ineq_almostEntropic`,
  `.zhangYeung_ineq_pmf`: the Zhang–Yeung inequality.
* `Cslib.Probability.PMF.vamos4Vec_not_mem_almostEntropic`,
  `Cslib.Probability.PMF.hMix_separates_matusA`: strict separation of `closure (Γ*_4)` from `Γ_4`.

## References

* [Z. Zhang and R. W. Yeung, *On characterization of entropy function via information
  inequalities*][ZhangYeung1998]
* [R. Dougherty, C. Freiling, and K. Zeger, *Six New Non-Shannon Information
  Inequalities*][DoughertyFreilingZeger2006]
* [F. Matúš, *Infinitely Many Information Inequalities*][Matus2007]
-/

@[expose] public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-! ### Section 1: The Copy Lemma -/

section CopyLemma

variable {α β γ : Type*}

/-- Given a joint law `P` of `(C, A, B)`, `condCopy P` samples `(c, a, b) ∼ P` and then draws an
independent copy `a'` of `A` from the conditional distribution of `A` given `C = c`. -/
noncomputable def condCopy (P : PMF (α × β × γ)) : PMF (α × β × γ × β) :=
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

/-- Projecting `condCopy P` onto `(C, A')` recovers the `(C, A)` marginal of `P`. -/
theorem condCopy_map_copy (P : PMF (α × β × γ)) :
    (condCopy P).map (fun ⟨c, _, _, a'⟩ => (c, a')) = P.map (fun ⟨c, a, _⟩ => (c, a)) := by
  calc (condCopy P).map (fun ⟨c, _, _, a'⟩ => (c, a'))
    _ = P.bind (fun t =>
          (conditionalSnd (P.map fun ⟨c', a', _⟩ => (c', a')) t.1).map (t.1, ·)) := by
          simp only [condCopy, PMF.map_bind, PMF.map_comp, Function.comp_def]
    _ = (P.map Prod.fst).bind
          (fun c => (conditionalSnd (P.map fun ⟨c', a', _⟩ => (c', a')) c).map (c, ·)) := by
          rw [PMF.bind_map]; rfl
    _ = ((P.map fun ⟨c', a', _⟩ => (c', a')).map Prod.fst).bind
          (fun c => (conditionalSnd (P.map fun ⟨c', a', _⟩ => (c', a')) c).map (c, ·)) := by
          rw [PMF.map_comp]; rfl
    _ = P.map (fun ⟨c, a, _⟩ => (c, a)) := bind_conditionalSnd _

/-- In `condCopy P`, the copy `A'` is conditionally independent of `(A, B)` given `C`:
`I((A, B); A' | C) = 0`. -/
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
def vecMutualInfo {n : ℕ} (h : Finset (Fin n) → ℝ) (A B : Finset (Fin n)) : ℝ :=
  h A + h B - h (A ∪ B)

/-- Conditional mutual information `I_h(A; B | C) = h(A ∪ C) + h(B ∪ C) - h(C) - h(A ∪ B ∪ C)`
under an entropy vector `h`. -/
def vecCondMutualInfo {n : ℕ} (h : Finset (Fin n) → ℝ) (A B C : Finset (Fin n)) : ℝ :=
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
    ext x; simp only [Finset.mem_union]; tauto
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
    ext x; simp only [Finset.mem_union]
    exact ⟨fun hx => by rcases hx with (h | h) | ((h | h) | h) <;> tauto,
      fun hx => by rcases hx with (h | h) | h <;> tauto⟩
  have hi : X ∪ Z ⊆ (X' ∪ Z) ∩ (X ∪ Y ∪ Z) := Finset.subset_inter
    (Finset.union_subset_union_left hX)
    (by intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto)
  have hle := hh.mono hi
  rw [hu] at hsub
  unfold vecCondMutualInfo
  linarith

theorem vecCondMutualInfo_mono_subset (hh : IsPolymatroid h) {X X' Y Y' Z : Finset (Fin n)}
    (hX : X ⊆ X') (hY : Y ⊆ Y') :
    vecCondMutualInfo h X Y Z ≤ vecCondMutualInfo h X' Y' Z := by
  have h1 := hh.vecCondMutualInfo_mono_left (Y := Y) (Z := Z) hX
  have h2 := hh.vecCondMutualInfo_mono_left (Y := X') (Z := Z) hY
  rw [vecCondMutualInfo_comm h Y X' Z, vecCondMutualInfo_comm h Y' X' Z] at h2
  linarith

theorem vecCondMutualInfo_zero_of_subset (hh : IsPolymatroid h) {X X' Y Y' Z : Finset (Fin n)}
    (h0 : vecCondMutualInfo h X' Y' Z = 0) (hX : X ⊆ X') (hY : Y ⊆ Y') :
    vecCondMutualInfo h X Y Z = 0 :=
  le_antisymm ((hh.vecCondMutualInfo_mono_subset hX hY).trans_eq h0)
    (hh.vecCondMutualInfo_nonneg X Y Z)

theorem vecCondMutualInfo_zero_split (hh : IsPolymatroid h) {X Y₁ Y₂ Z : Finset (Fin n)}
    (h0 : vecCondMutualInfo h X (Y₁ ∪ Y₂) Z = 0) :
    vecCondMutualInfo h X Y₁ Z = 0 ∧ vecCondMutualInfo h X Y₂ Z = 0 :=
  ⟨hh.vecCondMutualInfo_zero_of_subset h0 Finset.Subset.rfl Finset.subset_union_left,
   hh.vecCondMutualInfo_zero_of_subset h0 Finset.Subset.rfl Finset.subset_union_right⟩

end IsPolymatroid

/-- Entropy vector `S ↦ H(X_S)` of a finite tuple of random variables `P : PMF (∀ i : Fin n, α i)`.
-/
noncomputable def entVec {n : ℕ} {α : Fin n → Type*} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) : Finset (Fin n) → ℝ :=
  fun S => entropy (P.map S.restrict)

/-- The entropic region `Γ*_n`: entropy vectors realized by finite tuples of random variables. -/
def EntropicRegion (n : ℕ) : Set (Finset (Fin n) → ℝ) :=
  {h | ∃ (α : Fin n → Type) (_ : ∀ i, Finite (α i)) (P : PMF (∀ i, α i)), entVec P = h}

/-- The almost-entropic cone `closure (Γ*_n)`. -/
def AlmostEntropicCone (n : ℕ) : Set (Finset (Fin n) → ℝ) :=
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
      rw [PMF.map_comp]; rfl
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
def ingletonExpr {n : ℕ} (h : Finset (Fin n) → ℝ) (A B C D : Finset (Fin n)) : ℝ :=
  vecCondMutualInfo h A B C + vecCondMutualInfo h A B D +
    vecMutualInfo h C D - vecMutualInfo h A B

/-- Zhang–Yeung expression
`ZY(A, B; C, D) = □(C, D; A, B) + I(C; D | A) + I(A; C | D) + I(A; D | C)`. -/
def zhangYeungExpr {n : ℕ} (h : Finset (Fin n) → ℝ) (A B C D : Finset (Fin n)) : ℝ :=
  ingletonExpr h C D A B + vecCondMutualInfo h C D A +
    vecCondMutualInfo h A C D + vecCondMutualInfo h A D C

/-- Equivalence of `zhangYeungExpr` with the classic textbook form
`I(A; B) + I(A; C ∪ D) + 3 I(C; D | A) + I(C; D | B) - 2 I(C; D)`. -/
theorem zhangYeungExpr_eq_classic {n : ℕ} (h : Finset (Fin n) → ℝ) (A B C D : Finset (Fin n)) :
    zhangYeungExpr h A B C D =
      vecMutualInfo h A B + vecMutualInfo h A (C ∪ D) +
        3 * vecCondMutualInfo h C D A + vecCondMutualInfo h C D B -
        2 * vecMutualInfo h C D := by
  unfold zhangYeungExpr ingletonExpr vecCondMutualInfo vecMutualInfo
  have u1 : C ∪ D ∪ A = A ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
  have u2 : A ∪ C ∪ D = A ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
  have u3 : A ∪ D ∪ C = A ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
  rw [u1, u2, u3, Finset.union_comm C A, Finset.union_comm D A, Finset.union_comm D C]
  ring

/-- Primary Matúš infinite non-Shannon family:
`M_s^{(A)}(A, B; C, D) = s · □(C, D; A, B) + I(C; D | A)`
`  + (s(s+1)/2) · (I(A; C | D) + I(A; D | C))`. -/
noncomputable def matusAExpr (s : ℕ) {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) : ℝ :=
  (s : ℝ) * ingletonExpr h C D A B + vecCondMutualInfo h C D A +
    (((s * (s + 1) : ℕ) : ℝ) / 2) * (vecCondMutualInfo h A C D + vecCondMutualInfo h A D C)

/-- `M_1^{(A)}` coincides identically with `zhangYeungExpr`. -/
theorem matusAExpr_one_eq_zhangYeung {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) :
    matusAExpr 1 h A B C D = zhangYeungExpr h A B C D := by
  unfold matusAExpr zhangYeungExpr
  norm_num
  ring

/-- Dual Matúš infinite non-Shannon family:
`M_s^{(C)}(A, B; C, D) = s · □(C, D; A, B) + I(A; D | C)`
`  + (s(s+1)/2) · (I(C; D | A) + I(A; C | D))`. -/
noncomputable def matusCExpr (s : ℕ) {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) : ℝ :=
  (s : ℝ) * ingletonExpr h C D A B + vecCondMutualInfo h A D C +
    (((s * (s + 1) : ℕ) : ℝ) / 2) * (vecCondMutualInfo h C D A + vecCondMutualInfo h A C D)

end Polymatroids

/-! ### Section 3: Tuple-Level Copy Lemma -/

section CopyTuple

universe u

/-- Alphabet obtained by adjoining a new last coordinate carrying `∀ j : ↥U, α j`. -/
def copyAlphabet {n : ℕ} (α : Fin n → Type u) (U : Finset (Fin n)) (i : Fin (n + 1)) : Type u :=
  if h : i.val < n then α ⟨i.val, h⟩ else ∀ j : ↥U, α j

instance instFiniteCopyAlphabet {n : ℕ} {α : Fin n → Type u} [∀ i, Finite (α i)]
    (U : Finset (Fin n)) (i : Fin (n + 1)) : Finite (copyAlphabet α U i) := by
  dsimp only [copyAlphabet]
  split_ifs <;> infer_instance

/-- Assemble an original tuple `x` and a copy `u'` into a tuple over `copyAlphabet α U`. -/
def copyVec {n : ℕ} {α : Fin n → Type u} {U : Finset (Fin n)}
    (u' : ∀ j : ↥U, α j) (x : ∀ i, α i) (i : Fin (n + 1)) : copyAlphabet α U i :=
  if h : i.val < n then cast (by simp [copyAlphabet, h]) (x ⟨i.val, h⟩)
  else cast (by simp [copyAlphabet, h]) u'

/-- Tuple-level Copy Lemma: given `P : PMF (∀ i : Fin n, α i)` and coordinate sets `C, U`,
adjoin a new last coordinate `R` that is an independent copy of `X_U` conditioned on `X_C`. -/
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
            (fun t => (t.1, t.2.1, t.2.2.1))).map (fun t => S.restrict t.2.2) := by
            simp only [copyTuple, PMF.map_comp]
            congr 1; funext t; funext ⟨k, hk⟩
            exact castCopyCoord_copyVec t.2.2.2 t.2.2.1 k
      _ = (P.map fun x => (C.restrict x, U.restrict x, x)).map (fun t => S.restrict t.2.2) := by
            rw [condCopy_map_orig]
      _ = P.map S.restrict := by rw [PMF.map_comp]; rfl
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
            congr 1; funext t
            dsimp only [Function.comp_def, g, Finset.restrict]
            exact Prod.ext (castCopyLast_copyVec _ _)
              (funext fun ⟨k, hk⟩ => castCopyCoord_copyVec _ _ k)
      _ = Q.map (fun t => (t.2.2.2, Finset.restrict₂ hS t.1)) :=
            map_congr_on_support Q _ _ fun t ht => by
              rw [(copyTuple_support_eq P C U ht).1]; rfl
      _ = (Q.map fun t => (t.1, t.2.2.2)).map (fun p => (p.2, Finset.restrict₂ hS p.1)) := by
            rw [PMF.map_comp]; rfl
      _ = ((P.map fun x => (C.restrict x, U.restrict x, x)).map fun t => (t.1, t.2.1)).map
            (fun p => (p.2, Finset.restrict₂ hS p.1)) := by
            rw [condCopy_map_copy]
      _ = P.map fun x => (U.restrict x, S.restrict x) := by
            simp only [PMF.map_comp]; rfl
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
          rw [PMF.map_comp]; rfl
    _ = (P.map fun x => (C.restrict x, U.restrict x, x)).map (fun t => t.2.2) := by
          rw [condCopy_map_orig]
    _ = P := by rw [PMF.map_comp]; exact PMF.map_id P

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
        rw [PMF.map_comp]; rfl,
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
      rw [condCopy_map_copy, PMF.map_comp]; rfl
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
    fun S hS => by rw [Finset.singleton_union]; exact entVec_copyTuple_insert_last P C U hS
  have hR0 : entVec Q R = entVec P U := by
    have : R = R ∪ (∅ : Finset (Fin n)).map f := by simp
    rw [this, hR ∅ (Finset.empty_subset _), Finset.union_empty]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y; unfold vecMutualInfo
    simp only [hmu, f, Q, entVec_copyTuple_map]
  · intro X Y Z; unfold vecCondMutualInfo
    simp only [hmu, f, Q, entVec_copyTuple_map]
  · intro X Y hX hY; unfold vecCondMutualInfo
    rw [Finset.union_comm (X.map f) R, Finset.union_comm (Y.map f) R, hmu,
      Finset.union_comm ((X ∪ Y).map f) R, hR X hX, hR Y hY, hR (X ∪ Y) (Finset.union_subset hX hY),
      hR0, Finset.union_comm U X, Finset.union_comm U Y, Finset.union_comm U (X ∪ Y)]
  · intro X Y hX hY; unfold vecCondMutualInfo
    rw [hmu, Finset.union_assoc R, hmu, hR Y hY, hR (X ∪ Y) (Finset.union_subset hX hY),
      entVec_copyTuple_map, entVec_copyTuple_map, Finset.union_assoc U X Y]
  · intro X
    exact (entVec_isPolymatroid Q).vecCondMutualInfo_zero_of_subset
      (vecCondMutualInfo_copyTuple_eq_zero P C U) Finset.Subset.rfl
      (Finset.map_subset_map.mpr (Finset.subset_univ X))

end CopyTuple

/-! ### Section 4: Zhang–Yeung and Matúš Infinite Non-Shannon Inequalities -/

section ZhangYeungAndMatus

private theorem cmi_union_step {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : IsPolymatroid h) {A R C D : Finset (Fin n)}
    (h0 : vecCondMutualInfo h R A (C ∪ D) = 0) :
    vecCondMutualInfo h (A ∪ R) C D ≤ vecCondMutualInfo h A C D + vecCondMutualInfo h R C D := by
  have hnn := hh.vecCondMutualInfo_nonneg A R D
  have hid : vecCondMutualInfo h (A ∪ R) C D + vecCondMutualInfo h A R D -
      vecCondMutualInfo h R A (C ∪ D) = vecCondMutualInfo h A C D + vecCondMutualInfo h R C D := by
    unfold vecCondMutualInfo
    have e1 : A ∪ R ∪ C ∪ D = R ∪ A ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have e2 : A ∪ C ∪ D = A ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have e3 : R ∪ C ∪ D = R ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    rw [e1, e2, e3]; ring
  rw [h0] at hid
  linarith

/-- Unified `k`-step Copy Lemma induction engine underlying both Matúš families `M_s^{(A)}` and
`M_s^{(C)}`: any functional `box` preserved by coordinate embedding and satisfying the one-step
conditional-copy bound yields the quadratic `s(s+1)/2` inequality on `EntropicRegion n`. -/
private theorem matus_copy_recursion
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
        matus_copy_recursion box hbox_copy hstep_ineq P X Y Z W k
      let Q' := copyTuple Q (Z' ∪ W') U
      let f := Fin.castSuccEmb (n := m)
      let X'' := X'.map f; let Y'' := Y'.map f; let Z'' := Z'.map f; let W'' := W'.map f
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
        rw [hxzw'', hR_ZW] at hle; push_cast at hUZ ⊢; linarith
      have hUW' : vecCondMutualInfo (entVec Q') (X'' ∪ R'') W'' Z'' ≤
          (((k + 1) + 1 : ℕ) : ℝ) * vecCondMutualInfo (entVec P) X W Z := by
        have hle := cmi_union_step hpm (by rw [Finset.union_comm W'' Z'']; exact hci_X)
        rw [hxwz'', hR_WZ] at hle; push_cast at hUW ⊢; linarith
      have hZWU' : vecCondMutualInfo (entVec Q') Z'' W'' (X'' ∪ R'') ≤
          ((k + 1 : ℕ) : ℝ) * box (entVec P) X Y Z W + vecCondMutualInfo (entVec P) Z W X +
            ((((k + 1) * (k + 2) : ℕ) : ℝ) / 2) *
              (vecCondMutualInfo (entVec P) X Z W + vecCondMutualInfo (entVec P) X W Z) := by
        rw [hbox'', hR_ZWR, hR_ZW, hR_WZ] at hstep
        have htri : (((k + 1) * (k + 2) : ℕ) : ℝ) / 2 =
            ((k * (k + 1) : ℕ) : ℝ) / 2 + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [htri]; push_cast at hUZ hUW hZWU ⊢; linarith
      exact ⟨m + 1, copyAlphabet β U, inferInstance, Q', X'', Y'', Z'', W'', X'' ∪ R'',
        hbox'', hzwx'', hxzw'', hxwz'', hUZ', hUW', hZWU'⟩

private theorem matusA_one_step_identity {n : ℕ} {h : Finset (Fin n) → ℝ}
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
    have e1 : C ∪ D ∪ (A ∪ R) = R ∪ A ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have e2 : C ∪ D ∪ (B ∪ R) = R ∪ B ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have e3 : C ∪ D ∪ (A ∪ B) = (A ∪ B) ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have e4 : R ∪ (C ∪ D) ∪ (A ∪ B) = R ∪ (A ∪ B) ∪ (C ∪ D) := by
      ext x; simp only [Finset.mem_union]; tauto
    have e5 : C ∪ (A ∪ R) = A ∪ R ∪ C := by ext x; simp only [Finset.mem_union]; tauto
    have e6 : D ∪ (A ∪ R) = A ∪ R ∪ D := by ext x; simp only [Finset.mem_union]; tauto
    have e7 : C ∪ (B ∪ R) = B ∪ R ∪ C := by ext x; simp only [Finset.mem_union]; tauto
    have e8 : D ∪ (B ∪ R) = B ∪ R ∪ D := by ext x; simp only [Finset.mem_union]; tauto
    have e9 : R ∪ (A ∪ B) = A ∪ B ∪ R := by ext x; simp only [Finset.mem_union]; tauto
    have e10 : C ∪ D ∪ A = A ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have e11 : C ∪ D ∪ B = B ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have e12 : C ∪ D ∪ R = R ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have e13 : R ∪ C ∪ D = R ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have e14 : R ∪ D ∪ C = R ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
      Finset.union_comm C A, Finset.union_comm D A, Finset.union_comm C B, Finset.union_comm D B,
      Finset.union_comm R C, Finset.union_comm R D, Finset.union_comm D C]
    ring
  rw [hzeroA, hzeroB, hci] at hid
  linarith

private theorem matusC_one_step_identity {n : ℕ} {h : Finset (Fin n) → ℝ}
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
    have e1 : A ∪ D ∪ (C ∪ R) = R ∪ C ∪ (A ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have e2 : C ∪ D ∪ (B ∪ R) = R ∪ (B ∪ C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have e3 : R ∪ D ∪ (A ∪ B) = R ∪ B ∪ (A ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have e4 : A ∪ (B ∪ C ∪ D) = (C ∪ B) ∪ (A ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have e5 : A ∪ R ∪ (B ∪ C ∪ D) = R ∪ (C ∪ B) ∪ (A ∪ D) := by
      ext x; simp only [Finset.mem_union]; tauto
    have e6 : A ∪ (C ∪ R) = C ∪ R ∪ A := by ext x; simp only [Finset.mem_union]; tauto
    have e7 : D ∪ (C ∪ R) = C ∪ R ∪ D := by ext x; simp only [Finset.mem_union]; tauto
    have e8 : C ∪ (B ∪ R) = B ∪ R ∪ C := by ext x; simp only [Finset.mem_union]; tauto
    have e9 : D ∪ (B ∪ R) = B ∪ R ∪ D := by ext x; simp only [Finset.mem_union]; tauto
    have e10 : R ∪ (A ∪ B) = A ∪ B ∪ R := by ext x; simp only [Finset.mem_union]; tauto
    have e11 : D ∪ (A ∪ B) = B ∪ (A ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have e12 : C ∪ D ∪ A = C ∪ (A ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have e13 : C ∪ D ∪ B = B ∪ C ∪ D := by ext x; simp only [Finset.mem_union]; tauto
    have e14 : A ∪ D ∪ R = R ∪ (A ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have e15 : R ∪ A ∪ D = R ∪ (A ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have e16 : R ∪ D ∪ A = R ∪ (A ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16,
      Finset.union_comm R A, Finset.union_comm R D, Finset.union_comm R C,
      Finset.union_comm D A, Finset.union_comm C B, Finset.union_comm D B]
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

/-- **Matúš primary infinite non-Shannon family on `Γ*_n`** [Matus2007]: for every `s : ℕ`,
every `h ∈ EntropicRegion n`, and any four subsets `A, B, C, D`,
`0 ≤ matusAExpr s h A B C D`. -/
theorem matusA_ineq_entropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ EntropicRegion n) (A B C D : Finset (Fin n)) :
    0 ≤ matusAExpr s h A B C D := by
  rcases hh with ⟨α, hfin, P, rfl⟩
  obtain ⟨_, _, _, Q, _, _, C', D', U, _, _, _, _, _, _, hCDU⟩ :=
    matus_copy_recursion (fun h X Y Z W => ingletonExpr h Z W X Y)
      (fun Q C U X Y Z W => ingletonExpr_copyTuple Q C U Z W X Y)
      (fun hh => matusA_one_step_identity hh) P A B C D s
  have hnn := (entVec_isPolymatroid Q).vecCondMutualInfo_nonneg C' D' U
  unfold matusAExpr
  linarith

/-- **Matúš primary infinite non-Shannon family on `closure (Γ*_n)`** [Matus2007]: every
`h ∈ AlmostEntropicCone n` satisfies `0 ≤ matusAExpr s h A B C D` for all `s : ℕ`. -/
theorem matusA_ineq_almostEntropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ AlmostEntropicCone n) (A B C D : Finset (Fin n)) :
    0 ≤ matusAExpr s h A B C D := by
  refine almostEntropic_nonneg_of_continuous ?_
    (fun h' hh' => matusA_ineq_entropic s hh' A B C D) hh
  exact (((continuous_const.mul (continuous_ingletonExpr C D A B)).add
    (continuous_vecCondMutualInfo C D A)).add
      (continuous_const.mul
        ((continuous_vecCondMutualInfo A C D).add (continuous_vecCondMutualInfo A D C))))

/-- **Zhang–Yeung non-Shannon inequality on `Γ*_n`** [ZhangYeung1998]: for every
`h ∈ EntropicRegion n` and any four subsets `A, B, C, D`, `0 ≤ zhangYeungExpr h A B C D`. -/
theorem zhangYeung_ineq_entropic {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ EntropicRegion n) (A B C D : Finset (Fin n)) :
    0 ≤ zhangYeungExpr h A B C D := by
  rw [← matusAExpr_one_eq_zhangYeung]
  exact matusA_ineq_entropic 1 hh A B C D

/-- **Zhang–Yeung non-Shannon inequality on `closure (Γ*_n)`** [ZhangYeung1998]: every
`h ∈ AlmostEntropicCone n` satisfies `0 ≤ zhangYeungExpr h A B C D`. -/
theorem zhangYeung_ineq_almostEntropic {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ AlmostEntropicCone n) (A B C D : Finset (Fin n)) :
    0 ≤ zhangYeungExpr h A B C D := by
  rw [← matusAExpr_one_eq_zhangYeung]
  exact matusA_ineq_almostEntropic 1 hh A B C D

/-- **Dual Matúš infinite non-Shannon family on `Γ*_n`** [Matus2007]: for every `s : ℕ`, every
`h ∈ EntropicRegion n`, and any four subsets `A, B, C, D`, `0 ≤ matusCExpr s h A B C D`. The
`s = 2` instance is a Dougherty–Freiling–Zeger inequality [DoughertyFreilingZeger2006]. -/
theorem matusC_ineq_entropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ EntropicRegion n) (A B C D : Finset (Fin n)) :
    0 ≤ matusCExpr s h A B C D := by
  rcases hh with ⟨α, hfin, P, rfl⟩
  obtain ⟨_, _, _, Q, _, _, A', D', U, _, _, _, _, _, _, hADU⟩ :=
    matus_copy_recursion (fun h X Y Z W => ingletonExpr h X W Z Y)
      (fun Q C U X Y Z W => ingletonExpr_copyTuple Q C U X W Z Y)
      (fun hh => matusC_one_step_identity hh) P C B A D s
  have hnn := (entVec_isPolymatroid Q).vecCondMutualInfo_nonneg A' D' U
  rw [vecCondMutualInfo_comm (entVec P) C A D] at hADU
  unfold matusCExpr
  linarith

/-- **Dual Matúš infinite non-Shannon family on `closure (Γ*_n)`** [Matus2007]: every
`h ∈ AlmostEntropicCone n` satisfies `0 ≤ matusCExpr s h A B C D` for all `s : ℕ`. -/
theorem matusC_ineq_almostEntropic (s : ℕ) {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ AlmostEntropicCone n) (A B C D : Finset (Fin n)) :
    0 ≤ matusCExpr s h A B C D := by
  refine almostEntropic_nonneg_of_continuous ?_
    (fun h' hh' => matusC_ineq_entropic s hh' A B C D) hh
  exact (((continuous_const.mul (continuous_ingletonExpr C D A B)).add
    (continuous_vecCondMutualInfo A D C)).add
      (continuous_const.mul
        ((continuous_vecCondMutualInfo C D A).add (continuous_vecCondMutualInfo A C D))))

private theorem entVec_map_singleton {Ω : Type*} {n : ℕ} {T : Fin n → Type} [∀ i, Finite (T i)]
    (ν : PMF Ω) (tuple : Ω → ∀ i, T i) {i : Fin n} {τ : Type*} [Finite τ]
    (f : Ω → τ) (e : τ ≃ T i) (he : ∀ ω, tuple ω i = e (f ω)) :
    entVec (ν.map tuple) {i} = entropy (ν.map f) := by
  rw [entVec, PMF.map_comp]
  exact entropy_map_eq_of_comp ν (F := f)
    (e := fun v ⟨j, hj⟩ => (Finset.mem_singleton.mp hj) ▸ e v)
    (fun x y h => e.injective (by simpa using congrFun h ⟨i, Finset.mem_singleton_self i⟩))
    fun ω _ => funext fun ⟨j, hj⟩ => by
      obtain rfl := Finset.mem_singleton.mp hj; exact he ω

private theorem entVec_map_pair {Ω : Type*} {n : ℕ} {T : Fin n → Type} [∀ i, Finite (T i)]
    (ν : PMF Ω) (tuple : Ω → ∀ i, T i) {i j : Fin n} (hij : i ≠ j)
    {τ₁ τ₂ : Type*} [Finite τ₁] [Finite τ₂]
    (f₁ : Ω → τ₁) (f₂ : Ω → τ₂) (e₁ : τ₁ ≃ T i) (e₂ : τ₂ ≃ T j)
    (h₁ : ∀ ω, tuple ω i = e₁ (f₁ ω)) (h₂ : ∀ ω, tuple ω j = e₂ (f₂ ω)) :
    entVec (ν.map tuple) ({i} ∪ {j}) = entropy (ν.map fun ω => (f₁ ω, f₂ ω)) := by
  rw [entVec, PMF.map_comp]
  let emb (p : τ₁ × τ₂) : ∀ k : ↥({i} ∪ {j} : Finset (Fin n)), T k := fun ⟨k, hk⟩ =>
    if hki : k = i then hki ▸ e₁ p.1
    else
      have hkj : k = j := by simpa [hki] using hk
      hkj ▸ e₂ p.2
  have hemb : Function.Injective emb := fun p₁ p₂ h => Prod.ext
    (e₁.injective (by
      have hi := congrFun h ⟨i, Finset.mem_union_left _ (Finset.mem_singleton_self i)⟩
      simpa only [emb, dite_true] using hi))
    (e₂.injective (by
      have hj := congrFun h ⟨j, Finset.mem_union_right _ (Finset.mem_singleton_self j)⟩
      simpa only [emb, hij.symm, dite_false] using hj))
  refine entropy_map_eq_of_comp ν (F := fun ω => (f₁ ω, f₂ ω)) hemb fun ω _ => ?_
  funext ⟨k, hk⟩
  by_cases hki : k = i
  · subst hki; simpa only [Function.comp_apply, Finset.restrict, emb, dite_true] using h₁ ω
  · have hkj : k = j := by simpa [hki] using hk
    subst hkj; simpa only [Function.comp_apply, Finset.restrict, emb, hki, dite_false] using h₂ ω

private theorem entVec_map_triple {Ω : Type*} {n : ℕ} {T : Fin n → Type} [∀ i, Finite (T i)]
    (ν : PMF Ω) (tuple : Ω → ∀ i, T i) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {τ₁ τ₂ τ₃ : Type*} [Finite τ₁] [Finite τ₂] [Finite τ₃]
    (f₁ : Ω → τ₁) (f₂ : Ω → τ₂) (f₃ : Ω → τ₃)
    (e₁ : τ₁ ≃ T i) (e₂ : τ₂ ≃ T j) (e₃ : τ₃ ≃ T k)
    (h₁ : ∀ ω, tuple ω i = e₁ (f₁ ω)) (h₂ : ∀ ω, tuple ω j = e₂ (f₂ ω))
    (h₃ : ∀ ω, tuple ω k = e₃ (f₃ ω)) :
    entVec (ν.map tuple) ({i} ∪ ({j} ∪ {k})) = entropy (ν.map fun ω => (f₁ ω, f₂ ω, f₃ ω)) := by
  rw [entVec, PMF.map_comp]
  let emb (p : τ₁ × τ₂ × τ₃) : ∀ r : ↥({i} ∪ ({j} ∪ {k}) : Finset (Fin n)), T r := fun ⟨r, hr⟩ =>
    if hri : r = i then hri ▸ e₁ p.1
    else if hrj : r = j then hrj ▸ e₂ p.2.1
    else
      have hrk : r = k := by simpa [hri, hrj] using hr
      hrk ▸ e₃ p.2.2
  have hemb : Function.Injective emb := fun p₁ p₂ h => Prod.ext
    (e₁.injective (by
      have hi := congrFun h ⟨i, by simp⟩
      simpa only [emb, dite_true] using hi))
    (Prod.ext
      (e₂.injective (by
        have hj := congrFun h ⟨j, by simp⟩
        simpa only [emb, hij.symm, dite_false, dite_true] using hj))
      (e₃.injective (by
        have hk := congrFun h ⟨k, by simp⟩
        simpa only [emb, hik.symm, hjk.symm, dite_false] using hk)))
  refine entropy_map_eq_of_comp ν (F := fun ω => (f₁ ω, f₂ ω, f₃ ω)) hemb fun ω _ => ?_
  funext ⟨r, hr⟩
  by_cases hri : r = i
  · subst hri; simpa only [Function.comp_apply, Finset.restrict, emb, dite_true] using h₁ ω
  · by_cases hrj : r = j
    · subst hrj
      simpa only [Function.comp_apply, Finset.restrict, emb, hri, dite_false, dite_true] using h₂ ω
    · have hrk : r = k := by simpa [hri, hrj] using hr
      subst hrk
      simpa only [Function.comp_apply, Finset.restrict, emb, hri, hrj, dite_false] using h₃ ω

/-- **Direct PMF form of the Zhang–Yeung inequality** [ZhangYeung1998]: for any joint law
`ν : PMF Ω` and any four finite-valued random variables `A, B, C, D`,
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
  have hA := entVec_map_singleton ν tuple (i := 0) A eA fun _ => rfl
  have hB := entVec_map_singleton ν tuple (i := 1) B eB fun _ => rfl
  have hC := entVec_map_singleton ν tuple (i := 2) C eC fun _ => rfl
  have hD := entVec_map_singleton ν tuple (i := 3) D eD fun _ => rfl
  have hAB := entVec_map_pair ν tuple (i := 0) (j := 1) (by decide) A B eA eB
    (fun _ => rfl) (fun _ => rfl)
  have hCD := entVec_map_pair ν tuple (i := 2) (j := 3) (by decide) C D eC eD
    (fun _ => rfl) (fun _ => rfl)
  have hAC := entVec_map_pair ν tuple (i := 0) (j := 2) (by decide) A C eA eC
    (fun _ => rfl) (fun _ => rfl)
  have hAD := entVec_map_pair ν tuple (i := 0) (j := 3) (by decide) A D eA eD
    (fun _ => rfl) (fun _ => rfl)
  have hBC := entVec_map_pair ν tuple (i := 1) (j := 2) (by decide) B C eB eC
    (fun _ => rfl) (fun _ => rfl)
  have hBD := entVec_map_pair ν tuple (i := 1) (j := 3) (by decide) B D eB eD
    (fun _ => rfl) (fun _ => rfl)
  have hACD := entVec_map_triple ν tuple (i := 0) (j := 2) (k := 3) (by decide) (by decide)
    (by decide) A C D eA eC eD (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hBCD := entVec_map_triple ν tuple (i := 1) (j := 2) (k := 3) (by decide) (by decide)
    (by decide) B C D eB eC eD (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have uCA : ({2} : Finset (Fin 4)) ∪ {0} = {0} ∪ {2} := Finset.union_comm _ _
  have uDA : ({3} : Finset (Fin 4)) ∪ {0} = {0} ∪ {3} := Finset.union_comm _ _
  have uCB : ({2} : Finset (Fin 4)) ∪ {1} = {1} ∪ {2} := Finset.union_comm _ _
  have uDB : ({3} : Finset (Fin 4)) ∪ {1} = {1} ∪ {3} := Finset.union_comm _ _
  have uCDA : ({2} : Finset (Fin 4)) ∪ {3} ∪ {0} = {0} ∪ ({2} ∪ {3}) := Finset.union_comm _ _
  have uCDB : ({2} : Finset (Fin 4)) ∪ {3} ∪ {1} = {1} ∪ ({2} ∪ {3}) := Finset.union_comm _ _
  unfold vecMutualInfo vecCondMutualInfo at hzy
  rw [uCA, uDA, uCB, uDB, uCDA, uCDB, hA, hB, hC, hD, hAB, hCD, hAC, hAD, hBC, hBD, hACD, hBCD]
    at hzy
  rw [mutualInfo_map, mutualInfo_map, mutualInfo_map, condMutualInfo_map, condMutualInfo_map]
  linarith

end ZhangYeungAndMatus

/-! ### Section 5: Strict Separation `closure (Γ*_4) ⊊ Γ_4` and Matúš's `hMix` Family -/

section Separation

/-- The 4-variable Vámos polymatroid `r_V ∈ Γ_4` (`0 = A, 1 = B, 2 = C, 3 = D`):
`∅ ↦ 0`, singletons `↦ 2`, `{0, 1} ↦ 4`, the other five pairs `↦ 3`, and subsets of size
`≥ 3 ↦ 4`. -/
def vamos4Vec (S : Finset (Fin 4)) : ℝ :=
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

/-- Single uniform bit shared by a subset `M : Finset (Fin 4)`:
`S ↦ if (S ∩ M).Nonempty then 1 else 0`. -/
def singleBitVec4 (M S : Finset (Fin 4)) : ℝ :=
  if (S ∩ M).Nonempty then 1 else 0

private def singleBitNat4 (M S : Finset (Fin 4)) : ℕ :=
  if (S ∩ M).Nonempty then 1 else 0

private theorem singleBitVec4_eq_nat (M S : Finset (Fin 4)) :
    singleBitVec4 M S = (singleBitNat4 M S : ℝ) := by
  unfold singleBitVec4 singleBitNat4
  split_ifs <;> norm_num

/-- Single-bit entropic vector `h_1(S) = 1` iff `S ∩ {1, 2, 3} ≠ ∅` (realized by `(0, X, X, X)`). -/
def h1Vec : Finset (Fin 4) → ℝ := singleBitVec4 {1, 2, 3}

/-- Every `singleBitVec4 M` lies in `EntropicRegion 4`. -/
theorem singleBitVec4_mem_entropicRegion (M : Finset (Fin 4)) :
    singleBitVec4 M ∈ EntropicRegion 4 := by
  let P : PMF (Fin 4 → Bool) := (uniformOfFintype Bool).map fun b i => if i ∈ M then b else false
  refine ⟨fun _ => Bool, inferInstance, P, funext fun S => ?_⟩
  unfold entVec singleBitVec4
  by_cases hSM : (S ∩ M).Nonempty
  · simp only [hSM, ↓reduceIte]
    rcases hSM with ⟨i₀, hi₀⟩
    rcases Finset.mem_inter.mp hi₀ with ⟨hiS, hiM⟩
    have hinj : Function.Injective (S.restrict ∘ fun b : Bool =>
        fun i : Fin 4 => if i ∈ M then b else false) := fun b₁ b₂ h => by
      have hi := congrFun h ⟨i₀, hiS⟩
      simpa [hiM] using hi
    rw [PMF.map_comp, entropy_map_of_injective _ hinj, entropy_uniform]
    norm_num
  · simp only [hSM, ↓reduceIte]
    rw [PMF.map_comp]
    refine entropy_eq_zero_of_subsingleton_support _ fun x hx y hy => ?_
    rcases (PMF.mem_support_map_iff _ _ _).mp hx with ⟨b₁, _, rfl⟩
    rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨b₂, _, rfl⟩
    funext ⟨i, hiS⟩
    have hiM : i ∉ M := fun hm => hSM ⟨i, Finset.mem_inter.mpr ⟨hiS, hm⟩⟩
    simp [hiM]

/-- `h1Vec` lies in `EntropicRegion 4`. -/
theorem h1Vec_mem_entropicRegion : h1Vec ∈ EntropicRegion 4 :=
  singleBitVec4_mem_entropicRegion {1, 2, 3}

/-- Matúš's separating polymatroid family `hMix s = vamos4Vec + (s + 1/2) · h1Vec ∈ Γ_4`
[Matus2007]. -/
noncomputable def hMix (s : ℕ) : Finset (Fin 4) → ℝ :=
  fun S => vamos4Vec S + ((s : ℝ) + 1 / 2) * h1Vec S

private theorem eval_nat_info_eq (f : Finset (Fin 4) → ℕ) :
    let v : Finset (Fin 4) → ℝ := fun S => (f S : ℝ)
    ingletonExpr v {2} {3} {0} {1} =
      (((f {0, 2} : ℤ) + f {0, 3} - f {0} - f {0, 2, 3} +
        (f {1, 2} + f {1, 3} - f {1} - f {1, 2, 3}) +
        (f {0} + f {1} - f {0, 1}) - (f {2} + f {3} - f {2, 3}) : ℤ) : ℝ) ∧
    vecCondMutualInfo v {2} {3} {0} =
      (((f {0, 2} : ℤ) + f {0, 3} - f {0} - f {0, 2, 3} : ℤ) : ℝ) ∧
    vecCondMutualInfo v {0} {2} {3} =
      (((f {0, 3} : ℤ) + f {2, 3} - f {3} - f {0, 2, 3} : ℤ) : ℝ) ∧
    vecCondMutualInfo v {0} {3} {2} =
      (((f {0, 2} : ℤ) + f {2, 3} - f {2} - f {0, 2, 3} : ℤ) : ℝ) := by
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ingletonExpr vecCondMutualInfo vecMutualInfo
    rw [e1, e2, e3, e4, e5, e6, e7, e8]; push_cast; ring
  · unfold vecCondMutualInfo; rw [e1, e2, e3]; push_cast; ring
  · unfold vecCondMutualInfo; rw [e9, e8, e10]; push_cast; ring
  · unfold vecCondMutualInfo; rw [e11, e12, e13]; push_cast; ring

private theorem info_vals_of_nat {v : Finset (Fin 4) → ℝ} (f : Finset (Fin 4) → ℕ)
    (hv : ∀ S, v S = (f S : ℝ)) {a b c d : ℤ}
    (h1 : ((f {0, 2} : ℤ) + f {0, 3} - f {0} - f {0, 2, 3} +
        (f {1, 2} + f {1, 3} - f {1} - f {1, 2, 3}) +
        (f {0} + f {1} - f {0, 1}) - (f {2} + f {3} - f {2, 3})) = a)
    (h2 : ((f {0, 2} : ℤ) + f {0, 3} - f {0} - f {0, 2, 3}) = b)
    (h3 : ((f {0, 3} : ℤ) + f {2, 3} - f {3} - f {0, 2, 3}) = c)
    (h4 : ((f {0, 2} : ℤ) + f {2, 3} - f {2} - f {0, 2, 3}) = d) :
    ingletonExpr v {2} {3} {0} {1} = (a : ℝ) ∧
    vecCondMutualInfo v {2} {3} {0} = (b : ℝ) ∧
    vecCondMutualInfo v {0} {2} {3} = (c : ℝ) ∧
    vecCondMutualInfo v {0} {3} {2} = (d : ℝ) := by
  have hveq : v = fun S => (f S : ℝ) := funext hv
  have ev := eval_nat_info_eq f
  rw [hveq, ev.1, ev.2.1, ev.2.2.1, ev.2.2.2, h1, h2, h3, h4]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem vamos4Vec_info_vals :
    ingletonExpr vamos4Vec {2} {3} {0} {1} = -1 ∧
    vecCondMutualInfo vamos4Vec {2} {3} {0} = 0 ∧
    vecCondMutualInfo vamos4Vec {0} {2} {3} = 0 ∧
    vecCondMutualInfo vamos4Vec {0} {3} {2} = 0 := by
  have h := info_vals_of_nat vamos4Nat vamos4Vec_eq_nat (a := -1) (b := 0) (c := 0) (d := 0)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at h
  exact h

/-- The Vámos polymatroid violates the Zhang–Yeung inequality by `-1`. -/
theorem zhangYeungExpr_vamos4Vec : zhangYeungExpr vamos4Vec {0} {1} {2} {3} = -1 := by
  have hv := vamos4Vec_info_vals
  unfold zhangYeungExpr
  rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
  norm_num

/-- Strict separation `closure (Γ*_4) ⊊ Γ_4` [ZhangYeung1998]: `vamos4Vec` is a Shannon
polymatroid that does not lie in `AlmostEntropicCone 4`. -/
theorem vamos4Vec_not_mem_almostEntropic : vamos4Vec ∉ AlmostEntropicCone 4 := by
  intro hmem
  have hge := zhangYeung_ineq_almostEntropic hmem {0} {1} {2} {3}
  rw [zhangYeungExpr_vamos4Vec] at hge
  linarith

/-- **Matúš separation family** [Matus2007]: for every `s : ℕ`,
1. `hMix s` is a Shannon polymatroid (`IsPolymatroid (hMix s)`);
2. `1 / 2 ≤ matusAExpr k (hMix s) {0} {1} {2} {3}` for every `1 ≤ k ≤ s`;
3. `matusAExpr (s + 1) (hMix s) {0} {1} {2} {3} = -(1 / 2)`, so `hMix s ∉ AlmostEntropicCone 4`.
-/
theorem hMix_separates_matusA (s : ℕ) :
    IsPolymatroid (hMix s) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ s → 1 / 2 ≤ matusAExpr k (hMix s) {0} {1} {2} {3}) ∧
    matusAExpr (s + 1) (hMix s) {0} {1} {2} {3} = -(1 / 2) ∧
    hMix s ∉ AlmostEntropicCone 4 := by
  have h1pm : IsPolymatroid h1Vec := by
    rcases h1Vec_mem_entropicRegion with ⟨_, _, P, hP⟩
    rw [← hP]; exact entVec_isPolymatroid P
  have hpm : IsPolymatroid (hMix s) := vamos4Vec_isPolymatroid.add (h1pm.smul (by positivity))
  have hv := vamos4Vec_info_vals
  have h1 := info_vals_of_nat (singleBitNat4 {1, 2, 3}) (singleBitVec4_eq_nat {1, 2, 3})
    (a := 0) (b := 1) (c := 0) (d := 0) (by decide) (by decide) (by decide) (by decide)
  norm_num at h1
  have heval : ∀ k : ℕ, matusAExpr k (hMix s) {0} {1} {2} {3} = ((s : ℝ) + 1 / 2) - (k : ℝ) := by
    intro k
    have hlin : matusAExpr k (hMix s) {0} {1} {2} {3} =
        matusAExpr k vamos4Vec {0} {1} {2} {3} +
          ((s : ℝ) + 1 / 2) * matusAExpr k h1Vec {0} {1} {2} {3} := by
      unfold matusAExpr ingletonExpr vecCondMutualInfo vecMutualInfo hMix; ring
    rw [hlin]; unfold matusAExpr h1Vec
    rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]
    ring
  refine ⟨hpm, ?_, ?_, ?_⟩
  · intro k _ hks; rw [heval k]; have : (k : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hks; linarith
  · rw [heval (s + 1)]; push_cast; ring
  · intro hmem
    have hge := matusA_ineq_almostEntropic (s + 1) hmem {0} {1} {2} {3}
    rw [heval (s + 1)] at hge; push_cast at hge; linarith

end Separation

end Cslib.Probability.PMF
