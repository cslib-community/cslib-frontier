/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Private Matroid Contraction Atlas for Mason's Inequality

Internal proof companion for
`CslibFrontier.Foundations.Combinatorics.Matroid.MasonLogConcavity` (imported via `import all`).
Implements a private `Finset`-based finite matroid kernel, contraction `M / u` on the reduced
subtype `{e : E // e ≠ u}`, the symmetric `(E ⊕ Unit) × (E ⊕ Unit)` contraction-atlas matrix
`Q(M, k)`, the rational graph Laplacian surjectivity lemma, the `k = 1` parallel-class base case,
and the exact contraction pullback identities (`k ≥ 2`) following the combinatorial atlas method
of [ChanPak2022] (Sections 3–4).

## References

* [S. H. Chan and I. Pak, *Introduction to the combinatorial atlas*, Expo. Math. 40 (2022),
  no. 4, 1014–1048][ChanPak2022] (arXiv:2203.01533, Sections 3–4).
-/

-- Proof-only companion; `MasonLogConcavity` imports these private helpers via `import all`.
set_option linter.privateModule false

namespace Cslib.Combinatorics.Matroid

open Matrix

/-! ### 1. Finite-Set Matroid Kernel, Contraction, and Counting Helpers -/

/-- Private `Finset`-based finite matroid representation used so contraction shrinks the finite
index type cleanly inside the inductive atlas proof. -/
private structure FinMatroid (E : Type*) [Fintype E] [DecidableEq E] where
  /-- Set of independent finite subsets of `E`. -/
  Indep : Set (Finset E)
  /-- The empty set is independent. -/
  indep_empty : ∅ ∈ Indep
  /-- Any subset of an independent set is independent. -/
  indep_subset : ∀ ⦃I J : Finset E⦄, I ⊆ J → J ∈ Indep → I ∈ Indep
  /-- Independent-set augmentation axiom. -/
  indep_aug : ∀ ⦃I J : Finset E⦄, I ∈ Indep → J ∈ Indep → I.card < J.card →
    ∃ e ∈ J \ I, insert e I ∈ Indep

/-- Iterated augmentation: any independent set `I` with `I.card ≤ J.card` extends inside `I ∪ J`
to an independent set of size `J.card`. -/
private theorem FinMatroid.indep_extend {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E) :
    ∀ (d : ℕ) ⦃I J : Finset E⦄, I ∈ M.Indep → J ∈ M.Indep → I.card + d = J.card →
      ∃ T : Finset E, I ⊆ T ∧ T ⊆ I ∪ J ∧ T ∈ M.Indep ∧ T.card = J.card := by
  intro d
  induction d with
  | zero =>
    intro I J hI _ hcard
    exact ⟨I, Finset.Subset.refl I, Finset.subset_union_left, hI, by omega⟩
  | succ m ih =>
    intro I J hI hJ hcard
    obtain ⟨e, he, hIe⟩ := M.indep_aug hI hJ (by omega)
    have heJ : e ∈ J := (Finset.mem_sdiff.mp he).1
    have heI : e ∉ I := (Finset.mem_sdiff.mp he).2
    have hcard' : (insert e I).card + m = J.card := by
      rw [Finset.card_insert_of_notMem heI]; omega
    obtain ⟨T, hIT, hTsub, hTI, hTcard⟩ := ih hIe hJ hcard'
    refine ⟨T, (Finset.subset_insert e I).trans hIT, ?_, hTI, hTcard⟩
    refine hTsub.trans (Finset.union_subset ?_ Finset.subset_union_right)
    exact Finset.insert_subset (Finset.mem_union_right I heJ) Finset.subset_union_left

/-- Number `I_k(M)` of `k`-element independent subsets of a private `FinMatroid`. -/
private noncomputable def FinMatroid.indepCount {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) : ℕ :=
  {S : Finset E | S ∈ M.Indep ∧ S.card = k}.ncard

private lemma ncard_setOf_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    {x : α | P x}.ncard = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext x; simp

private theorem FinMatroid.indepCount_zero {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) : M.indepCount 0 = 1 := by
  have hset : {S : Finset E | S ∈ M.Indep ∧ S.card = 0} = {∅} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.card_eq_zero]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ M.indep_empty, h⟩⟩
  rw [FinMatroid.indepCount, hset, Set.ncard_singleton]

/-- Contraction `M / u` of a private `FinMatroid` by a non-loop element `u`. -/
private def FinMatroid.contract {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E)
    (u : E) (hu : {u} ∈ M.Indep) : FinMatroid { e : E // e ≠ u } where
  Indep := { T | insert u (T.map ⟨Subtype.val, Subtype.val_injective⟩) ∈ M.Indep }
  indep_empty := by simpa using hu
  indep_subset _ _ hsub hJ :=
    M.indep_subset (Finset.insert_subset_insert u (Finset.map_subset_map.mpr hsub)) hJ
  indep_aug I J hI hJ hlt := by
    have huI : u ∉ I.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      rintro ⟨x, _, hx⟩; exact x.property hx
    have huJ : u ∉ J.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      rintro ⟨x, _, hx⟩; exact x.property hx
    have hcard : (insert u (I.map ⟨Subtype.val, Subtype.val_injective⟩)).card <
        (insert u (J.map ⟨Subtype.val, Subtype.val_injective⟩)).card := by
      rw [Finset.card_insert_of_notMem huI, Finset.card_insert_of_notMem huJ,
        Finset.card_map, Finset.card_map]
      exact Nat.add_lt_add_right hlt 1
    obtain ⟨e, he, hIe⟩ := M.indep_aug hI hJ hcard
    have heJ := (Finset.mem_sdiff.mp he).1
    have heI := (Finset.mem_sdiff.mp he).2
    have heu : e ≠ u := fun h => by subst h; exact heI (Finset.mem_insert_self e _)
    have heJ' : ⟨e, heu⟩ ∈ J := by
      rcases Finset.mem_insert.mp heJ with h | h
      · exact absurd h heu
      · obtain ⟨x, hxJ, rfl⟩ := Finset.mem_map.mp h
        exact hxJ
    have heI' : ⟨e, heu⟩ ∉ I := fun h =>
      heI (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨e, heu⟩, h, rfl⟩))
    refine ⟨⟨e, heu⟩, Finset.mem_sdiff.mpr ⟨heJ', heI'⟩, ?_⟩
    have hmap : insert u ((insert ⟨e, heu⟩ I).map ⟨Subtype.val, Subtype.val_injective⟩) =
        insert e (insert u (I.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro (rfl | ⟨y, rfl | hy, rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
      · rintro (hx | hx | ⟨y, hy, rfl⟩)
        · rw [hx]; exact Or.inr ⟨⟨e, heu⟩, Or.inl rfl, rfl⟩
        · rw [hx]; exact Or.inl rfl
        · exact Or.inr ⟨y, Or.inr hy, rfl⟩
    change insert u ((insert ⟨e, heu⟩ I).map ⟨Subtype.val, Subtype.val_injective⟩) ∈ M.Indep
    rw [hmap]; exact hIe

/-- Restrict a finite sum to the subtype `{x // P x}` when all terms outside `P` vanish. -/
private lemma sum_subtype_of_zero {α β : Type*} [Fintype α] [AddCommMonoid β]
    (P : α → Prop) [DecidablePred P] (f : α → β) (hf : ∀ x, ¬ P x → f x = 0) :
    (∑ x : α, f x) = ∑ x : { x : α // P x }, f x.val := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P,
    Finset.sum_eq_zero (fun x hx => hf x (Finset.mem_filter.mp hx).2), add_zero]
  exact Finset.sum_subtype (Finset.univ.filter P) (fun x => by simp) f

/-- Double-counting incidence over a finite family `ℱ` of sets and a finite index type `ι`. -/
private lemma sum_card_filter_rel {ι E : Type*} [Fintype ι]
    (ℱ : Finset (Finset E)) (R : ι → Finset E → Prop) [∀ i S, Decidable (R i S)] (r : ℕ)
    (hcard : ∀ S ∈ ℱ, (Finset.univ.filter fun i : ι => R i S).card = r) :
    (∑ i : ι, (ℱ.filter fun S => R i S).card) = r * ℱ.card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have h : ∀ S ∈ ℱ, (∑ i : ι, if R i S then 1 else 0) = r := fun S hS => by
    rw [← Finset.card_filter]; exact hcard S hS
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Number of `r`-element independent subsets of `M` containing `A`. -/
private noncomputable def FinMatroid.supCount {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (r : ℕ) (A : Finset E) : ℕ :=
  {S : Finset E | S ∈ M.Indep ∧ S.card = r ∧ A ⊆ S}.ncard

/-- The only independent `|A|`-set containing `A` is `A` itself, if it is independent. -/
private theorem FinMatroid.supCount_card {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (A : Finset E) [Decidable (A ∈ M.Indep)] :
    M.supCount A.card A = if A ∈ M.Indep then 1 else 0 := by
  have hS : ∀ S : Finset E, (S.card = A.card ∧ A ⊆ S) ↔ S = A := fun S =>
    ⟨fun ⟨hc, hAS⟩ => (Finset.eq_of_subset_of_card_le hAS hc.le).symm, fun h => h ▸ ⟨rfl, le_rfl⟩⟩
  have hset : {S : Finset E | S ∈ M.Indep ∧ S = A} = if A ∈ M.Indep then {A} else ∅ := by
    ext S; split_ifs with hA <;> simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and] <;> grind
  simp only [FinMatroid.supCount, hS, hset]; split_ifs <;> simp

/-- Number of `r`-element independent subsets of `M` containing `A` and a further element
`u ∉ A` (zero when `u ∈ A`). -/
private noncomputable def FinMatroid.extCount {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (r : ℕ) (u : E) (A : Finset E) : ℚ :=
  if u ∈ A then 0 else (M.supCount r (insert u A) : ℚ)

/-- Double counting: every independent `r`-set `S ⊇ A` has `r - |A|` elements `u ∈ S \ A`. -/
private theorem FinMatroid.sum_extCount {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (r : ℕ) (A : Finset E) :
    (∑ u : E, M.extCount r u A) = ((r - A.card : ℕ) : ℚ) * M.supCount r A := by
  classical
  let ℱ := Finset.univ.filter fun S : Finset E => S ∈ M.Indep ∧ S.card = r ∧ A ⊆ S
  have hterm : ∀ u : E, M.extCount r u A = ((ℱ.filter fun S => u ∈ S ∧ u ∉ A).card : ℚ) := by
    intro u
    by_cases huA : u ∈ A
    · simp [FinMatroid.extCount, huA]
    · simp only [FinMatroid.extCount, huA, ite_false, FinMatroid.supCount,
        ncard_setOf_eq_card_filter, ℱ, Finset.filter_filter]
      congr 2; ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.insert_subset_iff]
      tauto
  have hnat := sum_card_filter_rel ℱ (fun u S => u ∈ S ∧ u ∉ A) (r - A.card) fun S hS => by
    obtain ⟨-, hScard, hAS⟩ := (Finset.mem_filter.mp hS).2
    rw [show (Finset.univ.filter fun u => u ∈ S ∧ u ∉ A) = S \ A by ext; simp,
      Finset.card_sdiff_of_subset hAS, hScard]
  simp only [hterm, FinMatroid.supCount, ncard_setOf_eq_card_filter]
  exact_mod_cast hnat

/-- `extCount` vanishes at loops `u`, since no independent set contains them. -/
private theorem FinMatroid.extCount_of_loop {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (r : ℕ) {u : E} (hu : {u} ∉ M.Indep) (A : Finset E) :
    M.extCount r u A = 0 := by
  have hempty : {S : Finset E | S ∈ M.Indep ∧ S.card = r ∧ insert u A ⊆ S} = ∅ :=
    Set.eq_empty_of_forall_notMem fun S ⟨hS, _, huS⟩ => hu <| M.indep_subset
      (Finset.singleton_subset_iff.mpr (Finset.insert_subset_iff.mp huS).1) hS
  simp [FinMatroid.extCount, FinMatroid.supCount, hempty]

/-- `sum_extCount` restricted to the non-loops of `M`. -/
private theorem FinMatroid.sum_nonloop_extCount {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) [DecidablePred fun u : E => {u} ∈ M.Indep] (r : ℕ) (A : Finset E) :
    (∑ u : { u : E // {u} ∈ M.Indep }, M.extCount r u.val A) =
      ((r - A.card : ℕ) : ℚ) * M.supCount r A := by
  rw [← M.sum_extCount]
  exact (sum_subtype_of_zero _ _ fun u hu => M.extCount_of_loop r hu A).symm

/-! ### 2. Symmetric Quadratic Form, Connected Rational Laplacian, and Contraction Matrix -/

/-- A bilinear form vanishing off the range of an injective reindexing `e` restricts along `e`. -/
private lemma dotProduct_submatrix_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → κ}
    (he : e.Injective) (A : Matrix κ κ ℚ)
    (hA : ∀ i j, i ∉ Set.range e ∨ j ∉ Set.range e → A i j = 0) (v w : κ → ℚ) :
    (v ∘ e) ⬝ᵥ (A.submatrix e e *ᵥ (w ∘ e)) = v ⬝ᵥ (A *ᵥ w) := by
  refine Fintype.sum_of_injective e he _ _ (fun i hi => ?_) fun i => ?_
  · simp [mulVec, dotProduct, hA i _ (Or.inl hi)]
  · simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
    congr 1
    exact Fintype.sum_of_injective e he _ _ (fun j hj => by simp [hA _ j (Or.inr hj)])
      fun _ => rfl

private lemma dotProduct_mulVec_comm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℚ}
    (hsym : M.IsSymm) (v w : ι → ℚ) :
    v ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (M *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq, dotProduct_comm]

/-- Hyperbolic signature criterion: if `h^T M h > 0` and `u^T M h = 0 → u^T M u ≤ 0`, then
`(v^T M v)(h^T M h) ≤ (v^T M h)^2` for all `v`. -/
private theorem hyp_of_orth_nonpos {ι : Type*} [Fintype ι] {M : Matrix ι ι ℚ}
    (hsym : M.IsSymm) (h : ι → ℚ) (hh : 0 < h ⬝ᵥ (M *ᵥ h))
    (horth : ∀ u : ι → ℚ, u ⬝ᵥ (M *ᵥ h) = 0 → u ⬝ᵥ (M *ᵥ u) ≤ 0) :
    ∀ v : ι → ℚ, (v ⬝ᵥ (M *ᵥ v)) * (h ⬝ᵥ (M *ᵥ h)) ≤ (v ⬝ᵥ (M *ᵥ h)) ^ 2 := by
  intro v
  set a := h ⬝ᵥ (M *ᵥ h)
  set b := v ⬝ᵥ (M *ᵥ h)
  let u : ι → ℚ := a • v - b • h
  have huh : u ⬝ᵥ (M *ᵥ h) = 0 := by
    simp only [u, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  have huu := horth u huh
  have hexp : u ⬝ᵥ (M *ᵥ u) = a * (a * (v ⬝ᵥ (M *ᵥ v)) - b ^ 2) := by
    simp only [u, sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, smul_dotProduct,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_comm hsym h v]
    ring
  rw [hexp] at huu
  have hle : a * (v ⬝ᵥ (M *ᵥ v)) - b ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right huu hh
  linarith

/-- For a symmetric nonnegative matrix `A` on a nonempty finite type `U` whose positive-weight graph
has diameter `≤ 2`, the rational graph Laplacian is PSD and maps onto zero-sum vectors. -/
private theorem laplacian_surj {U : Type*} [Fintype U] [Nonempty U]
    (A : U → U → ℚ) (hsym : ∀ u v, A u v = A v u) (hnn : ∀ u v, 0 ≤ A u v)
    (hconn : ∀ u v : U, u ≠ v → 0 < A u v ∨ ∃ t : U, 0 < A u t ∧ 0 < A t v) :
    let d : U → ℚ := fun u => ∑ v : U, A u v
    let L : (U → ℚ) → (U → ℚ) := fun w u => d u * w u - ∑ v : U, A u v * w v
    (∀ w : U → ℚ, 0 ≤ ∑ u : U, w u * L w u) ∧
    (∀ r : U → ℚ, (∑ u : U, r u) = 0 → ∃ w : U → ℚ, L w = r) := by
  intro d L
  have hquad : ∀ w : U → ℚ,
      2 * (∑ u : U, w u * L w u) = ∑ u : U, ∑ v : U, A u v * (w u - w v) ^ 2 := by
    intro w
    have h1 : ∑ u : U, ∑ v : U, A u v * (w u - w v) ^ 2 =
        (∑ u : U, ∑ v : U, A u v * (w u) ^ 2) +
        (∑ u : U, ∑ v : U, A u v * (w v) ^ 2) -
        2 * (∑ u : U, ∑ v : U, A u v * w u * w v) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    have h2 : (∑ u : U, ∑ v : U, A u v * (w v) ^ 2) = ∑ u : U, ∑ v : U, A u v * (w u) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hsym v u]
    have h3 : ∑ u : U, w u * L w u =
        (∑ u : U, ∑ v : U, A u v * (w u) ^ 2) - ∑ u : U, ∑ v : U, A u v * w u * w v := by
      simp only [L, d, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    linarith
  have hpsd : ∀ w : U → ℚ, 0 ≤ ∑ u : U, w u * L w u := fun w => by
    have hnn_sum : 0 ≤ ∑ u : U, ∑ v : U, A u v * (w u - w v) ^ 2 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
        mul_nonneg (hnn u v) (sq_nonneg _)
    linarith [hquad w]
  refine ⟨hpsd, fun r hr => ?_⟩
  let Llin : (U → ℚ) →ₗ[ℚ] (U → ℚ) :=
    { toFun := L
      map_add' := fun w₁ w₂ => by
        funext u; simp only [L, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c w => by
        funext u; simp only [L, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have : ∑ v : U, A u v * (c * w v) = c * ∑ v : U, A u v * w v := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
        rw [this]; ring }
  let sumLin : (U → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun y => ∑ u : U, y u
      map_add' := fun y₁ y₂ => by simp [Finset.sum_add_distrib]
      map_smul' := fun c y => by simp [Finset.mul_sum] }
  have hrange_le : LinearMap.range Llin ≤ LinearMap.ker sumLin := by
    rintro _ ⟨w, rfl⟩
    change ∑ u : U, (d u * w u - ∑ v : U, A u v * w v) = 0
    simp only [d, Finset.sum_sub_distrib, Finset.sum_mul]
    have hswap : (∑ u : U, ∑ v : U, A u v * w v) = ∑ u : U, ∑ v : U, A u v * w u := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hsym v u]
    linarith
  have hker_le : LinearMap.ker Llin ≤ Submodule.span ℚ {fun _ : U => (1 : ℚ)} := by
    intro w hw
    have hLw : L w = 0 := hw
    have hsum0 : ∑ u : U, ∑ v : U, A u v * (w u - w v) ^ 2 = 0 := by
      have := hquad w; simp [hLw] at this; linarith
    have hall : ∀ u v : U, A u v * (w u - w v) ^ 2 = 0 := by
      intro u v
      have h1 : ∀ u' ∈ (Finset.univ : Finset U),
          (∑ v' : U, A u' v' * (w u' - w v') ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun u' _ =>
          Finset.sum_nonneg fun v' _ => mul_nonneg (hnn u' v') (sq_nonneg _)).mp hsum0
      exact (Finset.sum_eq_zero_iff_of_nonneg fun v' _ =>
        mul_nonneg (hnn u v') (sq_nonneg _)).mp (h1 u (Finset.mem_univ u)) v (Finset.mem_univ v)
    have hconst : ∀ u v : U, w u = w v := by
      intro u v
      by_cases huv : u = v
      · rw [huv]
      · have hstep : ∀ a b : U, 0 < A a b → w a = w b := fun a b hpos => by
          have hsq0 : (w a - w b) ^ 2 = 0 :=
            (mul_eq_zero.mp (hall a b)).resolve_left (ne_of_gt hpos)
          linarith [sq_eq_zero_iff.mp hsq0]
        rcases hconn u v huv with h | ⟨t, h1, h2⟩
        · exact hstep u v h
        · exact (hstep u t h1).trans (hstep t v h2)
    obtain ⟨u₀⟩ := ‹Nonempty U›
    rw [Submodule.mem_span_singleton]
    refine ⟨w u₀, funext fun u => ?_⟩
    simp [hconst u₀ u]
  have hfin_ker : Module.finrank ℚ (LinearMap.ker Llin) ≤ 1 := by
    calc Module.finrank ℚ (LinearMap.ker Llin)
        ≤ Module.finrank ℚ (Submodule.span ℚ ({fun _ : U => (1 : ℚ)} : Set (U → ℚ))) :=
          Submodule.finrank_mono hker_le
      _ ≤ 1 := by
        obtain ⟨u₀⟩ := ‹Nonempty U›
        exact le_of_eq (finrank_span_singleton fun h => by
          have := congrFun h u₀; norm_num at this)
  have hsurj_sum : Function.Surjective sumLin := by
    classical
    intro q; obtain ⟨u₀⟩ := ‹Nonempty U›
    refine ⟨fun u => if u = u₀ then q else 0, by simp [sumLin]⟩
  have hfin_sum : Module.finrank ℚ (LinearMap.ker sumLin) + 1 = Fintype.card U := by
    have hrn := LinearMap.finrank_range_add_finrank_ker sumLin
    have hrg : LinearMap.range sumLin = ⊤ := LinearMap.range_eq_top.mpr hsurj_sum
    rw [hrg, finrank_top, Module.finrank_self, Module.finrank_pi] at hrn
    omega
  have hfin_L := LinearMap.finrank_range_add_finrank_ker Llin
  rw [Module.finrank_pi] at hfin_L
  have hfin_eq : Module.finrank ℚ (LinearMap.range Llin) =
      Module.finrank ℚ (LinearMap.ker sumLin) := by
    have hle := Submodule.finrank_mono hrange_le; omega
  have hrange_eq : LinearMap.range Llin = LinearMap.ker sumLin :=
    Submodule.eq_of_le_of_finrank_eq hrange_le hfin_eq
  have hr_mem : r ∈ LinearMap.range Llin := by rw [hrange_eq]; exact hr
  exact hr_mem

/-- The symmetric `(E ⊕ Unit) × (E ⊕ Unit)` contraction-atlas matrix `Q(M, k)` (`k ≥ 1`). -/
private noncomputable def matroidMat {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) : Matrix (E ⊕ Unit) (E ⊕ Unit) ℚ
  | Sum.inl e, Sum.inl f =>
      if e = f then 0
      else ({S : Finset E | S ∈ M.Indep ∧ S.card = k + 1 ∧ e ∈ S ∧ f ∈ S}.ncard : ℚ)
  | Sum.inl e, Sum.inr () =>
      ({S : Finset E | S ∈ M.Indep ∧ S.card = k ∧ e ∈ S}.ncard : ℚ)
  | Sum.inr (), Sum.inl e =>
      ({S : Finset E | S ∈ M.Indep ∧ S.card = k ∧ e ∈ S}.ncard : ℚ)
  | Sum.inr (), Sum.inr () => (M.indepCount (k - 1) : ℚ)

private theorem matroidMat_symm {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) : (matroidMat M k).IsSymm := by
  ext i j
  rcases i with e | ⟨⟩ <;> rcases j with f | ⟨⟩ <;> simp only [transpose_apply, matroidMat]
  by_cases hef : e = f
  · simp [hef]
  · simp only [hef, Ne.symm hef, ↓reduceIte]
    congr 2; ext S; simp only [Set.mem_ofPred_eq]; tauto

private theorem matroidMat_nonneg {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) : ∀ i j : E ⊕ Unit, 0 ≤ matroidMat M k i j := by
  intro i j
  rcases i with e | ⟨⟩ <;> rcases j with f | ⟨⟩ <;> dsimp only [matroidMat]
  · split_ifs <;> positivity
  · positivity
  · positivity
  · positivity

/-- Element indicator vector `h = (1, ..., 1, 0)` on `E ⊕ Unit`. -/
private def mhVec (E : Type*) : E ⊕ Unit → ℚ
  | Sum.inl _ => 1
  | Sum.inr () => 0

/-- Apex basis vector `e₀ = (0, ..., 0, 1)` on `E ⊕ Unit`. -/
private def me0Vec (E : Type*) : E ⊕ Unit → ℚ
  | Sum.inl _ => 0
  | Sum.inr () => 1

/-- Restriction of `v : E ⊕ Unit → ℚ` to `{ e : E // e ≠ u } ⊕ Unit`. -/
private def restrictVec {E : Type*} (u : E) (v : E ⊕ Unit → ℚ) :
    { e : E // e ≠ u } ⊕ Unit → ℚ
  | Sum.inl e => v (Sum.inl e.val)
  | Sum.inr () => v (Sum.inr ())

/-- Hyperbolic property of `matroidMat M k` with respect to `mhVec E`. -/
private def MHypH {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E) (k : ℕ) : Prop :=
  ∀ v : E ⊕ Unit → ℚ,
    (v ⬝ᵥ (matroidMat M k *ᵥ v)) * (mhVec E ⬝ᵥ (matroidMat M k *ᵥ mhVec E)) ≤
      (v ⬝ᵥ (matroidMat M k *ᵥ mhVec E)) ^ 2

private theorem matroidMat_inl_inl {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) (e f : E) :
    matroidMat M k (Sum.inl e) (Sum.inl f) =
      if e = f then 0 else (M.supCount (k + 1) {e, f} : ℚ) := by
  simp only [matroidMat, FinMatroid.supCount, Finset.insert_subset_iff,
    Finset.singleton_subset_iff]

private theorem matroidMat_inl_inr {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) (e : E) :
    matroidMat M k (Sum.inl e) (Sum.inr ()) = (M.supCount k {e} : ℚ) := by
  simp only [matroidMat, FinMatroid.supCount, Finset.singleton_subset_iff]

private theorem matroidMat_inr_inl {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) (e : E) :
    matroidMat M k (Sum.inr ()) (Sum.inl e) = (M.supCount k {e} : ℚ) :=
  matroidMat_inl_inr M k e

private theorem matroidMat_inr_inr {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) :
    matroidMat M k (Sum.inr ()) (Sum.inr ()) = (M.supCount (k - 1) ∅ : ℚ) := by
  simp [matroidMat, FinMatroid.supCount, FinMatroid.indepCount]

/-- Row `e` of `Q(M, k)` on `E` is `extCount (k + 1) · {e}`. -/
private theorem matroidMat_inl_inl_eq_extCount {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) (e f : E) :
    matroidMat M k (Sum.inl e) (Sum.inl f) = M.extCount (k + 1) f {e} := by
  rw [matroidMat_inl_inl, FinMatroid.extCount, Finset.pair_comm e f]
  simp only [Finset.mem_singleton, @eq_comm _ f e]

/-- Double counting: summing `Q(M, k) (inl e) (inl f)` over `f : E` equals
`k * |{S indep, |S| = k + 1, e ∈ S}|`. -/
private theorem sum_matroidMat_inl_inl {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) (e : E) :
    (∑ f : E, matroidMat M k (Sum.inl e) (Sum.inl f)) =
      (k : ℚ) * ({S : Finset E | S ∈ M.Indep ∧ S.card = k + 1 ∧ e ∈ S}.ncard : ℚ) := by
  simp only [matroidMat_inl_inl_eq_extCount, M.sum_extCount, Finset.card_singleton,
    Nat.add_sub_cancel, FinMatroid.supCount, Finset.singleton_subset_iff]

/-- Summing `supCount r {e}` over `e : E` counts each independent `r`-set `r` times. -/
private theorem FinMatroid.sum_supCount_singleton {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (r : ℕ) :
    (∑ e : E, (M.supCount r {e} : ℚ)) = (r : ℚ) * M.indepCount r := by
  simpa [FinMatroid.extCount, FinMatroid.supCount, FinMatroid.indepCount] using M.sum_extCount r ∅

private theorem dotProduct_matroidMat_mh_mh {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) :
    mhVec E ⬝ᵥ (matroidMat M k *ᵥ mhVec E) =
      ((k + 1 : ℕ) : ℚ) * (k : ℚ) * (M.indepCount (k + 1) : ℚ) := by
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, mhVec, one_mul, zero_mul, mul_one,
    mul_zero, Finset.sum_const_zero, add_zero, sum_matroidMat_inl_inl, ← Finset.mul_sum]
  have h := M.sum_supCount_singleton (k + 1)
  simp only [FinMatroid.supCount, Finset.singleton_subset_iff] at h
  rw [h]; push_cast; ring

private theorem dotProduct_matroidMat_mh_me0 {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) :
    mhVec E ⬝ᵥ (matroidMat M k *ᵥ me0Vec E) = (k : ℚ) * (M.indepCount k : ℚ) := by
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, mhVec, me0Vec, one_mul, zero_mul, mul_one,
    mul_zero, Finset.sum_const_zero, add_zero, zero_add, Fintype.sum_unique,
    show (default : Unit) = () from rfl, matroidMat_inl_inr, M.sum_supCount_singleton]

private theorem dotProduct_matroidMat_me0_me0 {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) :
    me0Vec E ⬝ᵥ (matroidMat M k *ᵥ me0Vec E) = (M.indepCount (k - 1) : ℚ) := by
  simp [dotProduct, mulVec, Fintype.sum_sum_type, me0Vec, matroidMat]

/-! ### 3. Base Case `k = 1` via Parallel Equivalence Classes -/

/-- Base case `k = 1`: `MHypH M 1` holds for every finite matroid `M` by decomposing non-loops into
parallel equivalence classes. -/
private theorem mHypH_one {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E) :
    MHypH M 1 := by
  classical
  have hHypE0 : ∀ v : E ⊕ Unit → ℚ,
      (v ⬝ᵥ (matroidMat M 1 *ᵥ v)) * (me0Vec E ⬝ᵥ (matroidMat M 1 *ᵥ me0Vec E)) ≤
        (v ⬝ᵥ (matroidMat M 1 *ᵥ me0Vec E)) ^ 2 := by
    intro v
    let NL := { e : E // {e} ∈ M.Indep }
    let par : NL → NL → Prop := fun a b => a = b ∨ ({a.val, b.val} : Finset E) ∉ M.Indep
    have hpar_refl : ∀ a : NL, par a a := fun _ => Or.inl rfl
    have hpar_symm : ∀ {a b : NL}, par a b → par b a := fun h => by
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (by rwa [Finset.pair_comm])
    have hpar_trans : ∀ {a b c : NL}, par a b → par b c → par a c := by
      intro a b c hab hbc
      rcases hab with rfl | hab
      · exact hbc
      · rcases hbc with rfl | hbc
        · exact Or.inr hab
        · by_cases hac : a = c
          · exact Or.inl hac
          · right; intro hind
            have hac_ne : a.val ≠ c.val := fun h => hac (Subtype.ext h)
            have hcard : ({b.val} : Finset E).card < ({a.val, c.val} : Finset E).card := by
              rw [Finset.card_singleton, Finset.card_pair hac_ne]; omega
            obtain ⟨x, hx, hxb⟩ := M.indep_aug b.property hind hcard
            have hx_ac := (Finset.mem_sdiff.mp hx).1
            rcases Finset.mem_insert.mp hx_ac with rfl | hx_c
            · exact hab hxb
            · rw [Finset.mem_singleton.mp hx_c, Finset.pair_comm] at hxb
              exact hbc hxb
    let setoid : Setoid NL := ⟨par, ⟨hpar_refl, hpar_symm, hpar_trans⟩⟩
    let Q := Quotient setoid
    let S : Q → ℚ := fun q => ∑ a ∈ Finset.univ.filter (fun a : NL => ⟦a⟧ = q), v (Sum.inl a.val)
    let tot : ℚ := ∑ a : NL, v (Sum.inl a.val)
    have hQ_e0 : ∀ e : E, matroidMat M 1 (Sum.inl e) (Sum.inr ()) =
        if {e} ∈ M.Indep then 1 else 0 := fun e => by
      have h := M.supCount_card {e}
      rw [Finset.card_singleton] at h
      simp [matroidMat_inl_inr, h]
    have hQ_ef : ∀ e f : E, matroidMat M 1 (Sum.inl e) (Sum.inl f) =
        if e ≠ f ∧ ({e, f} : Finset E) ∈ M.Indep then 1 else 0 := fun e f => by
      by_cases hef : e = f
      · simp [matroidMat_inl_inl, hef]
      · have h := M.supCount_card {e, f}
        rw [Finset.card_pair hef] at h
        simp [matroidMat_inl_inl, hef, h]
    have hsum_nl : (∑ e : E, v (Sum.inl e) * matroidMat M 1 (Sum.inl e) (Sum.inr ())) = tot := by
      rw [sum_subtype_of_zero (fun e : E => {e} ∈ M.Indep)]
      · refine Finset.sum_congr rfl fun a _ => by simp [hQ_e0, a.property]
      · intro e he; simp [hQ_e0, he]
    set y := v (Sum.inr ())
    have hve0 : v ⬝ᵥ (matroidMat M 1 *ᵥ me0Vec E) = tot + y := by
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, me0Vec, mul_zero, mul_one,
        Finset.sum_const_zero, zero_add, Fintype.sum_unique, show (default : Unit) = () from rfl]
      have h00 : matroidMat M 1 (Sum.inr ()) (Sum.inr ()) = 1 := by
        simp [matroidMat, M.indepCount_zero]
      rw [h00, mul_one, hsum_nl]
    have he0e0 : me0Vec E ⬝ᵥ (matroidMat M 1 *ᵥ me0Vec E) = 1 := by
      rw [dotProduct_matroidMat_me0_me0]; simp [M.indepCount_zero]
    have hvv_NL : (∑ e : E, ∑ f : E,
          v (Sum.inl e) * (matroidMat M 1 (Sum.inl e) (Sum.inl f) * v (Sum.inl f))) =
        tot ^ 2 - ∑ q : Q, (S q) ^ 2 := by
      have h1 : (∑ e : E, ∑ f : E,
            v (Sum.inl e) * (matroidMat M 1 (Sum.inl e) (Sum.inl f) * v (Sum.inl f))) =
          ∑ a : NL, ∑ b : NL, if (⟦a⟧ : Q) ≠ ⟦b⟧ then v (Sum.inl a.val) *
            v (Sum.inl b.val) else 0 := by
        have hloop : ∀ e f : E, ({e} ∉ M.Indep ∨ {f} ∉ M.Indep) →
            matroidMat M 1 (Sum.inl e) (Sum.inl f) = 0 := by
          intro e f h
          rw [hQ_ef, ite_eq_right_iff]
          rintro ⟨-, hI⟩
          rcases h with h | h <;> exact absurd (M.indep_subset (by simp) hI) h
        rw [sum_subtype_of_zero (fun e : E => {e} ∈ M.Indep) _
          fun e he => Finset.sum_eq_zero fun f _ => by simp [hloop e f (Or.inl he)]]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sum_subtype_of_zero (fun f : E => {f} ∈ M.Indep) _
          fun f hf => by simp [hloop _ f (Or.inr hf)]]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hiff : (a.val ≠ b.val ∧ ({a.val, b.val} : Finset E) ∈ M.Indep) ↔
            (⟦a⟧ : Q) ≠ ⟦b⟧ := by
          change _ ↔ ¬((⟦a⟧ : Q) = ⟦b⟧)
          rw [Quotient.eq (r := setoid)]
          change _ ↔ ¬(a = b ∨ ({a.val, b.val} : Finset E) ∉ M.Indep)
          simp only [not_or, not_not, Subtype.ext_iff]
        simp only [hQ_ef, hiff]; split_ifs <;> ring
      rw [h1]
      have hsplit : (∑ a : NL, ∑ b : NL,
            if (⟦a⟧ : Q) ≠ ⟦b⟧ then v (Sum.inl a.val) * v (Sum.inl b.val) else 0) +
          (∑ a : NL, ∑ b : NL,
            if (⟦a⟧ : Q) = ⟦b⟧ then v (Sum.inl a.val) * v (Sum.inl b.val) else 0) = tot ^ 2 := by
        rw [← Finset.sum_add_distrib]
        have hrow : ∀ a : NL, (∑ b : NL,
              if (⟦a⟧ : Q) ≠ ⟦b⟧ then v (Sum.inl a.val) * v (Sum.inl b.val) else 0) +
            (∑ b : NL, if (⟦a⟧ : Q) = ⟦b⟧ then v (Sum.inl a.val) * v (Sum.inl b.val) else 0) =
            v (Sum.inl a.val) * tot := by
          intro a; rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by by_cases h : (⟦a⟧ : Q) = ⟦b⟧ <;> simp [h]
        simp_rw [hrow, ← Finset.sum_mul, sq]
        rfl
      have hdiag : (∑ a : NL, ∑ b : NL,
            if (⟦a⟧ : Q) = ⟦b⟧ then v (Sum.inl a.val) * v (Sum.inl b.val) else 0) =
          ∑ q : Q, (S q) ^ 2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : NL => (⟦a⟧ : Q))
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hinner : ∀ a ∈ Finset.univ.filter (fun a : NL => (⟦a⟧ : Q) = q),
            (∑ b : NL, if (⟦a⟧ : Q) = ⟦b⟧ then v (Sum.inl a.val) * v (Sum.inl b.val) else 0) =
            v (Sum.inl a.val) * S q := by
          intro a ha
          have haq : (⟦a⟧ : Q) = q := (Finset.mem_filter.mp ha).2
          simp only [haq, S, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun b _ => by
            by_cases hbq : (⟦b⟧ : Q) = q
            · simp [hbq]
            · simp [hbq, Ne.symm hbq]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, sq]
      linarith
    have hvv : v ⬝ᵥ (matroidMat M 1 *ᵥ v) =
        (tot ^ 2 - ∑ q : Q, (S q) ^ 2) + 2 * tot * y + y ^ 2 := by
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum, Fintype.sum_unique, show (default : Unit) = () from rfl]
      rw [hvv_NL]
      have h00 : v (Sum.inr ()) * (matroidMat M 1 (Sum.inr ()) (Sum.inr ()) * v (Sum.inr ())) =
          y ^ 2 := by
        simp [matroidMat, M.indepCount_zero, sq, y]
      have hcross : (∑ e : E, v (Sum.inl e) * (matroidMat M 1 (Sum.inl e) (Sum.inr ()) * y)) =
          tot * y := by
        rw [← hsum_nl, Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ => by ring
      have hcross2 : (∑ e : E, y * (matroidMat M 1 (Sum.inr ()) (Sum.inl e) * v (Sum.inl e))) =
          tot * y := by
        rw [← hcross]
        exact Finset.sum_congr rfl fun e _ => by rw [matroidMat_inr_inl, ← matroidMat_inl_inr]; ring
      rw [h00, hcross, hcross2]; ring
    rw [hve0, he0e0, hvv]
    have hsq : 0 ≤ ∑ q : Q, (S q) ^ 2 := Finset.sum_nonneg fun q _ => sq_nonneg (S q)
    linarith
  by_cases hI2 : M.indepCount 2 = 0
  · intro v
    rw [dotProduct_matroidMat_mh_mh, hI2, Nat.cast_zero, mul_zero, mul_zero]
    exact sq_nonneg _
  have hI2_pos : 0 < M.indepCount 2 := Nat.pos_of_ne_zero hI2
  have hI1_pos : 0 < M.indepCount 1 := by
    rw [FinMatroid.indepCount, ncard_setOf_eq_card_filter] at hI2_pos ⊢
    obtain ⟨S, hS⟩ := Finset.card_pos.mp hI2_pos
    have ⟨hSI, hScard⟩ := (Finset.mem_filter.mp hS).2
    obtain ⟨e, heS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact Finset.card_pos.mpr ⟨{e}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      M.indep_subset (Finset.singleton_subset_iff.mpr heS) hSI, Finset.card_singleton e⟩⟩
  have hhh_pos : 0 < mhVec E ⬝ᵥ (matroidMat M 1 *ᵥ mhVec E) := by
    rw [dotProduct_matroidMat_mh_mh]; positivity
  have he0_pos : 0 < me0Vec E ⬝ᵥ (matroidMat M 1 *ᵥ me0Vec E) := by
    rw [dotProduct_matroidMat_me0_me0]; simp [M.indepCount_zero]
  have hhe0_pos : 0 < mhVec E ⬝ᵥ (matroidMat M 1 *ᵥ me0Vec E) := by
    rw [dotProduct_matroidMat_mh_me0]; positivity
  refine hyp_of_orth_nonpos (matroidMat_symm M 1) (mhVec E) hhh_pos fun v hvh => ?_
  set a := mhVec E ⬝ᵥ (matroidMat M 1 *ᵥ me0Vec E)
  set b := v ⬝ᵥ (matroidMat M 1 *ᵥ me0Vec E)
  let u : E ⊕ Unit → ℚ := a • v - b • mhVec E
  have hue0 : u ⬝ᵥ (matroidMat M 1 *ᵥ me0Vec E) = 0 := by
    simp only [u, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  have huu : u ⬝ᵥ (matroidMat M 1 *ᵥ u) ≤ 0 := by
    have h := hHypE0 u; rw [hue0, zero_pow two_ne_zero] at h
    exact nonpos_of_mul_nonpos_left h he0_pos
  have hexp : u ⬝ᵥ (matroidMat M 1 *ᵥ u) =
      a ^ 2 * (v ⬝ᵥ (matroidMat M 1 *ᵥ v)) +
        b ^ 2 * (mhVec E ⬝ᵥ (matroidMat M 1 *ᵥ mhVec E)) := by
    simp only [u, sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, smul_dotProduct,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_mulVec_comm (matroidMat_symm M 1) (mhVec E) v, hvh]
    ring
  rw [hexp] at huu
  have hnn : 0 ≤ b ^ 2 * (mhVec E ⬝ᵥ (matroidMat M 1 *ᵥ mhVec E)) :=
    mul_nonneg (sq_nonneg b) hhh_pos.le
  have ha2 : 0 < a ^ 2 := pow_pos hhe0_pos 2
  nlinarith

/-! ### 4. Contraction Pullback Identities (`k ≥ 2`) -/

/-- Contraction bijection for independent sets containing `u`: independent `m`-sets of `M / u`
correspond 1:1 to independent `(m + 1)`-sets of `M` containing `u`. -/
private theorem card_contract_indep {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E)
    (u : E) (hu : {u} ∈ M.Indep) (m : ℕ) (P : Finset E → Prop) :
    {T : Finset { e : E // e ≠ u } |
      T ∈ (M.contract u hu).Indep ∧ T.card = m ∧
        P (insert u (T.map ⟨Subtype.val, Subtype.val_injective⟩))}.ncard =
    {S : Finset E | S ∈ M.Indep ∧ S.card = m + 1 ∧ u ∈ S ∧ P S}.ncard := by
  classical
  rw [ncard_setOf_eq_card_filter, ncard_setOf_eq_card_filter]
  refine Finset.card_bij (fun T _ => insert u (T.map ⟨Subtype.val, Subtype.val_injective⟩))
    (fun T hT => by
      have ⟨hTI, hTcard, hTP⟩ := (Finset.mem_filter.mp hT).2
      have huT : u ∉ T.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
        rintro ⟨x, _, hx⟩; exact x.property hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTI, ?_, Finset.mem_insert_self u _, hTP⟩
      rw [Finset.card_insert_of_notMem huT, Finset.card_map, hTcard])
    (fun T₁ _ T₂ _ heq => by
      ext x
      have hmem : x.val ∈ insert u (T₁.map ⟨Subtype.val, Subtype.val_injective⟩) ↔
          x.val ∈ insert u (T₂.map ⟨Subtype.val, Subtype.val_injective⟩) := by rw [heq]
      simp only [Finset.mem_insert, x.property, false_or, Finset.mem_map,
        Function.Embedding.coeFn_mk, Subtype.val_inj, exists_eq_right] at hmem
      exact hmem)
    (fun S hS => by
      have ⟨hSI, hScard, huS, hSP⟩ := (Finset.mem_filter.mp hS).2
      let T : Finset { e : E // e ≠ u } :=
        (S.erase u).attach.map
          ⟨fun x : { y // y ∈ S.erase u } => ⟨x.val, (Finset.mem_erase.mp x.property).1⟩,
            fun a b h => Subtype.ext (congrArg (Subtype.val : { e : E // e ≠ u } → E) h)⟩
      have hTeq : insert u (T.map ⟨Subtype.val, Subtype.val_injective⟩) = S := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, T,
          Finset.mem_attach, true_and]
        constructor
        · rintro (rfl | ⟨_, ⟨z, rfl⟩, rfl⟩)
          · exact huS
          · exact (Finset.mem_erase.mp z.property).2
        · intro hxS
          by_cases hxu : x = u
          · exact Or.inl hxu
          · exact Or.inr ⟨⟨x, hxu⟩, ⟨⟨x, Finset.mem_erase.mpr ⟨hxu, hxS⟩⟩, rfl⟩, rfl⟩
      refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, hTeq.symm ▸ hSP⟩, hTeq⟩
      · change insert u (T.map ⟨Subtype.val, Subtype.val_injective⟩) ∈ M.Indep
        rw [hTeq]; exact hSI
      · simp only [T, Finset.card_map, Finset.card_attach, Finset.card_erase_of_mem huS, hScard]
        omega)

/-- Helper expressing membership of `e : {x // x ≠ u}` in `T` as membership of `e.val` in the
lifted set `insert u (T.map Subtype.val)`. -/
private lemma mem_insert_map_val_iff {E : Type*} [DecidableEq E] {u : E}
    (T : Finset { x : E // x ≠ u }) (e : { x : E // x ≠ u }) :
    e.val ∈ insert u (T.map ⟨Subtype.val, Subtype.val_injective⟩) ↔ e ∈ T := by
  simp only [Finset.mem_insert, e.property, false_or, Finset.mem_map,
    Function.Embedding.coeFn_mk, Subtype.val_inj, exists_eq_right]

/-- Contracting `u` shifts counts: `(M / u).supCount m A = M.supCount (m + 1) (insert u A)`. -/
private theorem supCount_contract {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E)
    (u : E) (hu : {u} ∈ M.Indep) (m : ℕ) (A : Finset { e : E // e ≠ u }) :
    (M.contract u hu).supCount m A =
      M.supCount (m + 1) (insert u (A.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  rw [FinMatroid.supCount, FinMatroid.supCount]
  convert card_contract_indep M u hu m (A.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ ·) using 3
  · ext T
    simp only [Finset.subset_iff, Finset.mem_map, Function.Embedding.coeFn_mk,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, mem_insert_map_val_iff]
  · ext S; simp only [Finset.insert_subset_iff]

/-- `Q(M / u, k - 1)` transported to `E ⊕ Unit` and written through independent sets of `M`
containing `u`; the row and column of `u` vanish. -/
private noncomputable def pullMat {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (k : ℕ) (u : E) : Matrix (E ⊕ Unit) (E ⊕ Unit) ℚ
  | Sum.inl e, Sum.inl f => if e = f then 0 else M.extCount (k + 1) u {e, f}
  | Sum.inl e, Sum.inr () => M.extCount k u {e}
  | Sum.inr (), Sum.inl e => M.extCount k u {e}
  | Sum.inr (), Sum.inr () => M.extCount (k - 1) u ∅

/-- Entrywise, `Q(M / u, k - 1)` is the restriction of `pullMat M k u`. -/
private theorem matroidMat_contract {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E)
    {k : ℕ} (hk : 2 ≤ k) (u : E) (hu : {u} ∈ M.Indep) (i j : { e : E // e ≠ u } ⊕ Unit) :
    matroidMat (M.contract u hu) (k - 1) i j =
      pullMat M k u (Sum.map Subtype.val id i) (Sum.map Subtype.val id j) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 + 1 := ⟨k - 2, by omega⟩
  have hne : ∀ x : { e : E // e ≠ u }, (u = x.val) = False := fun x => eq_false x.property.symm
  rcases i with e | ⟨⟨⟩⟩ <;> rcases j with f | ⟨⟨⟩⟩ <;>
    simp [matroidMat_inl_inl, matroidMat_inl_inr, matroidMat_inr_inl, matroidMat_inr_inr,
      supCount_contract, pullMat, FinMatroid.extCount, hne, Subtype.val_inj]

/-- Double counting over non-loops: `∑_u pullMat M k u = (k - 1) • Q(M, k)`. -/
private theorem sum_pullMat {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E)
    [DecidablePred fun u : E => {u} ∈ M.Indep] (k : ℕ) :
    (∑ u : { u : E // {u} ∈ M.Indep }, pullMat M k u.val) =
      ((k - 1 : ℕ) : ℚ) • matroidMat M k := by
  ext i j
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rcases i with e | ⟨⟨⟩⟩ <;> rcases j with f | ⟨⟨⟩⟩
  · by_cases hef : e = f
    · simp [pullMat, matroidMat, hef]
    · simp only [pullMat, hef, ite_false, M.sum_nonloop_extCount, matroidMat_inl_inl,
        Finset.card_pair hef, show k + 1 - 2 = k - 1 by omega]
  all_goals simp [pullMat, M.sum_nonloop_extCount, matroidMat_inl_inr, matroidMat_inr_inl,
    matroidMat_inr_inr]

/-- Restriction of the bilinear forms of `pullMat M k u` to `{e // e ≠ u} ⊕ Unit`. -/
private theorem dotProduct_matroidMat_contract {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) {k : ℕ} (hk : 2 ≤ k) (u : E) (hu : {u} ∈ M.Indep)
    (v w : E ⊕ Unit → ℚ) :
    restrictVec u v ⬝ᵥ (matroidMat (M.contract u hu) (k - 1) *ᵥ restrictVec u w) =
      v ⬝ᵥ (pullMat M k u *ᵥ w) := by
  have hres : ∀ x : E ⊕ Unit → ℚ, restrictVec u x = x ∘ Sum.map Subtype.val id := fun x => by
    funext i; rcases i with _ | ⟨⟩ <;> rfl
  have hmat : matroidMat (M.contract u hu) (k - 1) =
      (pullMat M k u).submatrix (Sum.map Subtype.val id) (Sum.map Subtype.val id) := by
    ext i j; exact matroidMat_contract M hk u hu i j
  have hrange : ∀ i ∉ Set.range (Sum.map Subtype.val id : { e : E // e ≠ u } ⊕ Unit → _),
      i = Sum.inl u := by
    rintro (x | ⟨⟩) hi
    · by_contra hx; exact hi ⟨Sum.inl ⟨x, fun h => hx (h ▸ rfl)⟩, rfl⟩
    · exact absurd ⟨Sum.inr (), rfl⟩ hi
  rw [hres, hres, hmat]
  refine dotProduct_submatrix_mulVec
    (Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩) _ ?_ v w
  rintro i j (hi | hj)
  · rw [hrange i hi]; rcases j with _ | ⟨⟩ <;> simp [pullMat, FinMatroid.extCount]
  · rw [hrange j hj]; rcases i with _ | ⟨⟩ <;> simp [pullMat, FinMatroid.extCount]

/-- Row pullback identity for `2 ≤ k`: for every non-loop `u`,
`v_u^T Q(M / u, k - 1) h = (k - 1) * (Q(M, k) v)_u`. -/
private theorem matroid_pullback_row {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E)
    {k : ℕ} (hk : 2 ≤ k) (u : E) (hu : {u} ∈ M.Indep) (v : E ⊕ Unit → ℚ) :
    restrictVec u v ⬝ᵥ (matroidMat (M.contract u hu) (k - 1) *ᵥ mhVec { e : E // e ≠ u }) =
      ((k - 1 : ℕ) : ℚ) * (matroidMat M k *ᵥ v) (Sum.inl u) := by
  have hrow : ∀ i,
      (pullMat M k u *ᵥ mhVec E) i = ((k - 1 : ℕ) : ℚ) * matroidMat M k i (Sum.inl u) := by
    intro i
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, mhVec, mul_one, mul_zero,
      Finset.sum_const_zero, add_zero]
    rcases i with e | ⟨⟨⟩⟩
    · by_cases hue : e = u
      · subst hue; simp [pullMat, FinMatroid.extCount, matroidMat]
      · have hterm : ∀ f, pullMat M k u (Sum.inl e) (Sum.inl f) = M.extCount (k + 1) f {e, u} := by
          intro f
          have hset : (insert u {e, f} : Finset E) = insert f {e, u} := by
            ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          simp only [pullMat, FinMatroid.extCount, Finset.mem_insert, Finset.mem_singleton, hset]
          by_cases hfe : f = e <;> by_cases hfu : f = u <;> simp_all [eq_comm]
        simp only [hterm, M.sum_extCount, Finset.card_pair hue, matroidMat_inl_inl, hue, ite_false,
          show k + 1 - 2 = k - 1 by omega]
    · have hterm : ∀ f, pullMat M k u (Sum.inr ()) (Sum.inl f) = M.extCount k f {u} := by
        intro f
        simp only [pullMat, FinMatroid.extCount, Finset.mem_singleton, eq_comm, Finset.pair_comm]
      simp [hterm, M.sum_extCount, matroidMat_inr_inl]
  have hmh : mhVec { e : E // e ≠ u } = restrictVec u (mhVec E) := by
    funext i; rcases i with _ | ⟨⟩ <;> rfl
  rw [hmh, dotProduct_matroidMat_contract M hk u hu, dotProduct, mulVec, dotProduct,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hrow, (matroidMat_symm M k).apply]; ring

/-- Quadratic pullback identity for `2 ≤ k`: summing `v_u^T Q(M / u, k - 1) v_u` over all non-loops
`u` equals `(k - 1) * v^T Q(M, k) v`. -/
private theorem matroid_pullback_quad {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E)
    [DecidablePred fun u : E => {u} ∈ M.Indep]
    {k : ℕ} (hk : 2 ≤ k) (v : E ⊕ Unit → ℚ) :
    (∑ u : { u : E // {u} ∈ M.Indep },
      restrictVec u.val v ⬝ᵥ
        (matroidMat (M.contract u.val u.property) (k - 1) *ᵥ restrictVec u.val v)) =
      ((k - 1 : ℕ) : ℚ) * (v ⬝ᵥ (matroidMat M k *ᵥ v)) := by
  simp only [dotProduct_matroidMat_contract M hk, ← dotProduct_sum, ← sum_mulVec, sum_pullMat,
    smul_mulVec, dotProduct_smul, smul_eq_mul]

end Cslib.Combinatorics.Matroid
