/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Set.Card

import CslibFrontier.Foundations.LinearAlgebra.Matrix.ExtendBlock
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matroid Contraction Atlas for Mason's Inequality

Finite-set matroid kernel and rational combinatorial-atlas proof of Mason's second conjecture
(`Cslib.Combinatorics.Matroid.FinMatroid.mason_ultra_log_concave`) following [ChanPak2022]
(Sections 3–4). The contraction-atlas machinery—contraction `M / u` on `{e : E // e ≠ u}`, the
symmetric `(E ⊕ Unit) × (E ⊕ Unit)` matrix `Q(M, k)`, the rational graph Laplacian surjectivity
lemma, the `k = 1` parallel-class base case, the `k ≥ 2` contraction pullback identities, and the
inductive hyperbolicity proof—is private to this module; callers consume the `FinMatroid` kernel,
`FinMatroid.indepCount`, and `FinMatroid.mason_ultra_log_concave`.

## Main definitions

* `Cslib.Combinatorics.Matroid.FinMatroid`: `Finset`-based finite matroid kernel on a `Fintype`.
* `Cslib.Combinatorics.Matroid.FinMatroid.indepCount`: number `I_k(M)` of `k`-element independent
  subsets of a `FinMatroid`.

## Main results

* `Cslib.Combinatorics.Matroid.FinMatroid.mason_ultra_log_concave`: Mason's second conjecture on
  `FinMatroid`, `(k + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) ≤ k * (M.indepCount k) ^ 2`
  for every `1 ≤ k`.

## References

* [S. H. Chan and I. Pak, *Introduction to the combinatorial atlas*, Expo. Math. 40 (2022),
  no. 4, 1014–1048][ChanPak2022] (arXiv:2203.01533, Sections 3–4).
-/

public section

namespace Cslib.Combinatorics.Matroid

open Matrix

/-! ### 1. Finite-Set Matroid Kernel, Contraction, and Counting Helpers -/

/-- `Finset`-based finite matroid representation used so contraction shrinks the finite index type
cleanly inside the inductive combinatorial-atlas proof. -/
structure FinMatroid (E : Type*) [Fintype E] [DecidableEq E] where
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

/-- Number `I_k(M)` of `k`-element independent subsets of a `FinMatroid`. -/
@[expose] noncomputable def FinMatroid.indepCount {E : Type*} [Fintype E] [DecidableEq E]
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
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      hsym.dotProduct_mulVec_comm (x := h) (y := v)]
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
      v ⬝ᵥ (matroidMat M 1 *ᵥ v) ≤ (v ⬝ᵥ (matroidMat M 1 *ᵥ me0Vec E)) ^ 2 := by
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
    have hQ_e0 (e : E) : matroidMat M 1 (Sum.inl e) (Sum.inr ()) =
        if {e} ∈ M.Indep then 1 else 0 := by
      simpa [matroidMat_inl_inr] using congrArg (Nat.cast : ℕ → ℚ) (M.supCount_card {e})
    have hQ_ef (e f : E) : matroidMat M 1 (Sum.inl e) (Sum.inl f) =
        if e ≠ f ∧ ({e, f} : Finset E) ∈ M.Indep then 1 else 0 := by
      by_cases hef : e = f
      · simp [matroidMat_inl_inl, hef]
      · simpa [matroidMat_inl_inl, hef, Finset.card_pair] using
          congrArg (Nat.cast : ℕ → ℚ) (M.supCount_card {e, f})
    -- The last column is one on nonloops and on the apex, zero on loops.
    let c (i : E ⊕ Unit) := matroidMat M 1 i (Sum.inr ())
    -- The rows indexed by nonloops record their parallel class. The remaining rows vanish.
    let B : Matrix (E ⊕ Unit) Q ℚ := Sum.elim (fun e =>
      if he : {e} ∈ M.Indep then Pi.single (⟦(⟨e, he⟩ : NL)⟧ : Q) 1 else 0) (fun _ => 0)
    have h00 : c (Sum.inr ()) = 1 := by
      change (M.indepCount 0 : ℚ) = 1
      rw [M.indepCount_zero, Nat.cast_one]
    have hmat : matroidMat M 1 = vecMulVec c c - B * Bᵀ := by
      ext i j
      change matroidMat M 1 i j = c i * c j - B i ⬝ᵥ B j
      rcases i with e | ⟨⟩ <;> rcases j with f | ⟨⟩
      · rw [hQ_ef]
        by_cases he : {e} ∈ M.Indep <;> by_cases hf : {f} ∈ M.Indep
        · have hpar : ((⟦(⟨e, he⟩ : NL)⟧ : Q) = ⟦(⟨f, hf⟩ : NL)⟧) ↔
              e = f ∨ {e, f} ∉ M.Indep :=
            (Quotient.eq (r := setoid)).trans (or_congr Subtype.ext_iff Iff.rfl)
          simp only [c, hQ_e0, B, Sum.elim_inl, he, hf, ite_true, dite_eq_left, single_dotProduct,
            one_mul, Pi.single_apply, hpar]
          by_cases h : e = f <;> by_cases hi : {e, f} ∈ M.Indep <;> simp [h, hi]
        all_goals
          have hpair : ({e, f} : Finset E) ∉ M.Indep := by
            intro h
            first | exact he (M.indep_subset (by simp) h) | exact hf (M.indep_subset (by simp) h)
          simp [c, hQ_e0, B, he, hf, hpair]
      · simp only [h00, mul_one, B, Sum.elim_inr, dotProduct_zero, sub_zero]
        rfl
      · rw [matroidMat_inr_inl, ← matroidMat_inl_inr]
        simp only [h00, one_mul, B, Sum.elim_inr, zero_dotProduct, sub_zero]
        rfl
      · change c (.inr ()) = c (.inr ()) * c (.inr ()) - (0 : Q → ℚ) ⬝ᵥ 0
        simp only [h00, mul_one, zero_dotProduct, sub_zero]
    have hcol : matroidMat M 1 *ᵥ me0Vec E = c := by
      ext i
      simp [mulVec, dotProduct, me0Vec, Fintype.sum_sum_type, c]
    rw [hcol, hmat]
    simp only [sub_mulVec, dotProduct_sub, dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct,
      smul_eq_mul, dotProduct_comm c v, ← mulVec_mulVec, mulVec_transpose]
    have hn : 0 ≤ (v ᵥ* B) ⬝ᵥ (v ᵥ* B) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    simpa only [sq] using sub_le_self _ hn
  by_cases hI2 : M.indepCount 2 = 0
  · intro v
    rw [dotProduct_matroidMat_mh_mh, hI2, Nat.cast_zero, mul_zero, mul_zero]
    exact sq_nonneg _
  have hI2_pos : 0 < M.indepCount 2 := Nat.pos_of_ne_zero hI2
  have hhh_pos : 0 < mhVec E ⬝ᵥ (matroidMat M 1 *ᵥ mhVec E) := by
    rw [dotProduct_matroidMat_mh_mh]; positivity
  refine hyp_of_orth_nonpos (matroidMat_symm M 1) (mhVec E) hhh_pos fun v hvh => ?_
  set a := mhVec E ⬝ᵥ (matroidMat M 1 *ᵥ me0Vec E)
  set b := v ⬝ᵥ (matroidMat M 1 *ᵥ me0Vec E)
  -- The combination a • v - b • h is orthogonal to the apex for the atlas form. Its cross term
  -- also vanishes because v is orthogonal to h.
  have hu := hHypE0 (a • v - b • mhVec E)
  simp only [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, smul_dotProduct,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    (matroidMat_symm M 1).dotProduct_mulVec_comm (x := mhVec E) (y := v), hvh] at hu
  have ha2 : 0 < a ^ 2 := hhh_pos.trans_le (hHypE0 (mhVec E))
  apply nonpos_of_mul_nonpos_right _ ha2
  dsimp only [a, b] at hu ⊢
  nlinarith only [hu, mul_nonneg (sq_nonneg b) hhh_pos.le]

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
  let e : { e : E // e ≠ u } ⊕ Unit → E ⊕ Unit := Sum.map Subtype.val id
  have he : Function.Injective e :=
    Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩
  have hres : ∀ x : E ⊕ Unit → ℚ, restrictVec u x = x ∘ e := fun x => by
    funext i; rcases i with _ | ⟨⟩ <;> rfl
  have hmat : (pullMat M k u).submatrix e e = matroidMat (M.contract u hu) (k - 1) := by
    ext i j; exact (matroidMat_contract M hk u hu i j).symm
  have hrange : ∀ i ∉ Set.range e, i = Sum.inl u := by
    rintro (x | ⟨⟩) hi
    · by_contra hx; exact hi ⟨Sum.inl ⟨x, fun h => hx (h ▸ rfl)⟩, rfl⟩
    · exact absurd ⟨Sum.inr (), rfl⟩ hi
  rw [hres, hres]
  refine (dotProduct_mulVec_eq_of_submatrix he he hmat ?_ v w).symm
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

/-! ### 5. Inductive Combinatorial-Atlas Proof of Mason's Second Conjecture -/

/-- Master induction: `MHypH M k` holds for every finite matroid `M` and `1 ≤ k`. -/
private theorem mHypH_all : ∀ (k : ℕ), 1 ≤ k →
    ∀ {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E), MHypH M k := by
  classical
  intro k
  induction k with
  | zero => intro hk; omega
  | succ m ih =>
    intro hk E _ _ M
    by_cases hm : m = 0
    · subst hm; exact mHypH_one M
    have hk2 : 2 ≤ m + 1 := by omega
    have hm_pos : (0 : ℚ) < m := Nat.cast_pos.mpr (by omega)
    by_cases hI0 : M.indepCount (m + 2) = 0
    · intro v
      rw [dotProduct_matroidMat_mh_mh, hI0, Nat.cast_zero, mul_zero, mul_zero]
      exact sq_nonneg _
    have hhh_pos : 0 < mhVec E ⬝ᵥ (matroidMat M (m + 1) *ᵥ mhVec E) := by
      rw [dotProduct_matroidMat_mh_mh]
      have := Nat.pos_of_ne_zero hI0
      positivity
    rw [FinMatroid.indepCount, ncard_setOf_eq_card_filter] at hI0
    obtain ⟨S₀, hS₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hI0)
    obtain ⟨hS₀I, hS₀card⟩ := (Finset.mem_filter.mp hS₀).2
    have hsym := matroidMat_symm M (m + 1)
    have hnn := matroidMat_nonneg M (m + 1)
    refine hyp_of_orth_nonpos hsym (mhVec E) hhh_pos fun v hvh => ?_
    -- Everything below lives on the non-loops `NL`: the rows of `Q(M, m + 1)` at loops vanish.
    let NL := { u : E // {u} ∈ M.Indep }
    let R : (E ⊕ Unit → ℚ) → E → ℚ := fun w u => (matroidMat M (m + 1) *ᵥ w) (Sum.inl u)
    let d : E → ℚ := R (mhVec E)
    have hnl : ∀ {u : E} {S : Finset E}, S ∈ M.Indep → u ∈ S → {u} ∈ M.Indep := fun hS hu =>
      M.indep_subset (Finset.singleton_subset_iff.mpr hu) hS
    have hrow0 : ∀ u : E, {u} ∉ M.Indep → ∀ j, matroidMat M (m + 1) (Sum.inl u) j = 0 := by
      intro u hu j
      have hS : ∀ S : Finset E, S ∈ M.Indep → u ∉ S := fun S hS huS => hu (hnl hS huS)
      rcases j with f | ⟨⟩ <;>
        simp +contextual [matroidMat, ncard_setOf_eq_card_filter, Finset.filter_eq_empty_iff, hS]
    have hsum : ∀ g : E ⊕ Unit → ℚ, g (Sum.inr ()) = 0 →
        (∀ u, {u} ∉ M.Indep → g (Sum.inl u) = 0) → ∑ j, g j = ∑ u : NL, g (Sum.inl u.val) :=
      fun g h0 hl => by
        simpa [Fintype.sum_sum_type, h0] using sum_subtype_of_zero _ (g ∘ Sum.inl) hl
    have hdot : ∀ x w : E ⊕ Unit → ℚ, x (Sum.inr ()) = 0 →
        x ⬝ᵥ (matroidMat M (m + 1) *ᵥ w) = ∑ u : NL, x (Sum.inl u.val) * R w u.val :=
      fun x w hx => hsum (fun j => x j * (matroidMat M (m + 1) *ᵥ w) j) (by simp [hx])
        fun u hu => by simp [mulVec, dotProduct, hrow0 u hu]
    -- Every non-loop extends to an independent `(m + 2)`-set.
    have hext : ∀ u : NL, ∃ S : Finset E, S ∈ M.Indep ∧ S.card = m + 2 ∧ u.val ∈ S := fun u => by
      obtain ⟨S, huS, -, hSI, hScard⟩ :=
        M.indep_extend (m + 1) u.property hS₀I (by rw [Finset.card_singleton]; omega)
      exact ⟨S, hSI, by omega, huS (Finset.mem_singleton_self _)⟩
    have hpos_of : ∀ {a b : E} {S : Finset E}, a ≠ b → S ∈ M.Indep → S.card = m + 2 →
        a ∈ S → b ∈ S → 0 < matroidMat M (m + 1) (Sum.inl a) (Sum.inl b) := by
      intro a b S hab hSI hSc haS hbS
      simp only [matroidMat, hab, ↓reduceIte, ncard_setOf_eq_card_filter, Nat.cast_pos]
      exact Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSI, hSc, haS, hbS⟩⟩
    let A : NL → NL → ℚ := fun a b => matroidMat M (m + 1) (Sum.inl a.val) (Sum.inl b.val)
    have hd_A : ∀ u : NL, ∑ u', A u u' = d u.val := fun u => by
      have h := hsum (fun j => matroidMat M (m + 1) (Sum.inl u.val) j * mhVec E j) (mul_zero _)
        fun w hw => by rw [hsym.apply (Sum.inl w) (Sum.inl u.val), hrow0 w hw, zero_mul]
      simpa [A, d, R, mulVec, dotProduct, Fintype.sum_sum_type, mhVec] using h.symm
    have hd_pos : ∀ u : NL, 0 < d u.val := fun u => by
      obtain ⟨S, hSI, hScard, huS⟩ := hext u
      obtain ⟨b, hbS, hbu⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) u.val
      have hb : A u ⟨b, hnl hSI hbS⟩ ≤ ∑ u', A u u' :=
        Finset.single_le_sum (fun _ _ => hnn _ _) (Finset.mem_univ _)
      exact hd_A u ▸ (hpos_of (Ne.symm hbu) hSI hScard huS hbS).trans_le hb
    -- Inheritance: the contraction pullback and the induction hypothesis on each `M / u`.
    have hquad_bound : ∀ w : E ⊕ Unit → ℚ,
        w ⬝ᵥ (matroidMat M (m + 1) *ᵥ w) ≤ ∑ u : NL, R w u.val ^ 2 / d u.val := by
      intro w
      have hpb := matroid_pullback_quad M hk2 w
      simp only [Nat.add_sub_cancel] at hpb
      refine le_of_mul_le_mul_left ?_ hm_pos
      rw [← hpb, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have hrow := matroid_pullback_row M hk2 u.val u.property
      simp only [Nat.add_sub_cancel] at hrow
      have hdu := hrow (mhVec E)
      rw [show restrictVec u.val (mhVec E) = mhVec { e : E // e ≠ u.val } from
        funext fun i => by rcases i with _ | _ <;> rfl] at hdu
      have hih := ih (by omega) (M.contract u.val u.property) (restrictVec u.val w)
      rw [hrow w, hdu] at hih
      rw [← mul_div_assoc, le_div_iff₀ (hd_pos u)]
      exact le_of_mul_le_mul_left (by linarith) hm_pos
    -- Irreducibility: the positive-weight graph on the non-loops has diameter `≤ 2`.
    have hA_conn : ∀ a b : NL, a ≠ b → 0 < A a b ∨ ∃ t : NL, 0 < A a t ∧ 0 < A t b := by
      intro a b hab
      have hab' : a.val ≠ b.val := fun h => hab (Subtype.ext h)
      obtain ⟨S, hSI, hScard, haS⟩ := hext a
      obtain ⟨T, hbT, hTsub, hTI, hTcard⟩ :=
        M.indep_extend (m + 1) b.property hSI (by rw [Finset.card_singleton]; omega)
      replace hbT : b.val ∈ T := hbT (Finset.mem_singleton_self _)
      by_cases haT : a.val ∈ T
      · exact Or.inl (hpos_of hab' hTI (by omega) haT hbT)
      obtain ⟨x, hxT, hxb⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) b.val
      have hxS : x ∈ S := by simpa [hxb] using hTsub hxT
      have hxa : x ≠ a.val := fun h => haT (h ▸ hxT)
      exact Or.inr ⟨⟨x, hnl hTI hxT⟩, hpos_of (Ne.symm hxa) hSI hScard haS hxS,
        hpos_of hxb hTI (by omega) hxT hbT⟩
    -- Solve the Laplacian system `L w = R v` on `NL` and correct `v` by the extension `δ` of `w`.
    have : Nonempty NL := by
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < S₀.card)
      exact ⟨⟨e, hnl hS₀I he⟩⟩
    obtain ⟨hL_psd, hL_surj⟩ := laplacian_surj A (fun a b => hsym.apply _ _) (fun _ _ => hnn _ _)
      hA_conn
    have hsum_Rv : ∑ u : NL, R v u.val = 0 := by
      have h := hdot (mhVec E) v rfl
      rw [hsym.dotProduct_mulVec_comm, hvh] at h
      simpa [mhVec] using h.symm
    obtain ⟨wU, hwU⟩ := hL_surj (fun u => R v u.val) hsum_Rv
    have hL : ∀ u : NL, d u.val * wU u - ∑ u', A u u' * wU u' = R v u.val := fun u => by
      rw [← hd_A]; exact congrFun hwU u
    let δ : E ⊕ Unit → ℚ := Sum.elim (fun e => if h : {e} ∈ M.Indep then wU ⟨e, h⟩ else 0) 0
    have hδ : ∀ u : NL, δ (Sum.inl u.val) = wU u := fun u => by simp [δ, u.property]
    let v' := v + δ
    have hRv' : ∀ u : NL, R v' u.val = d u.val * wU u := fun u => by
      have hRδ : R δ u.val = ∑ u', A u u' * wU u' :=
        (hsum (fun j => matroidMat M (m + 1) (Sum.inl u.val) j * δ j) (mul_zero _)
          fun w hw => by simp [δ, hw]).trans (Finset.sum_congr rfl fun u' _ => by rw [hδ])
      have hadd : R v' u.val = R v u.val + R δ u.val := by
        simp only [R, v', Matrix.mulVec_add, Pi.add_apply]
      linarith [hL u]
    have hbd : v' ⬝ᵥ (matroidMat M (m + 1) *ᵥ v') ≤ ∑ u : NL, d u.val * wU u ^ 2 :=
      (hquad_bound v').trans_eq <| Finset.sum_congr rfl fun u _ => by
        rw [hRv']; field_simp [(hd_pos u).ne']
    have hδv' : δ ⬝ᵥ (matroidMat M (m + 1) *ᵥ v') = ∑ u : NL, d u.val * wU u ^ 2 :=
      (hdot δ v' rfl).trans <| Finset.sum_congr rfl fun u _ => by rw [hδ, hRv']; ring
    have hδv : 0 ≤ δ ⬝ᵥ (matroidMat M (m + 1) *ᵥ v) := by
      rw [hdot δ v rfl]
      refine (hL_psd wU).trans_eq (Finset.sum_congr rfl fun u _ => ?_)
      rw [hδ, ← hL u, ← hd_A]
    have hexp : v' ⬝ᵥ (matroidMat M (m + 1) *ᵥ v') = v ⬝ᵥ (matroidMat M (m + 1) *ᵥ v) +
        δ ⬝ᵥ (matroidMat M (m + 1) *ᵥ v) + δ ⬝ᵥ (matroidMat M (m + 1) *ᵥ v') := by
      simp only [v', add_dotProduct, Matrix.mulVec_add, dotProduct_add,
        hsym.dotProduct_mulVec_comm (x := v) (y := δ)]
    linarith

/-- **Mason's second conjecture on `FinMatroid`** ([ChanPak2022], Theorem 4.1): for every finite-set
matroid `M` and `1 ≤ k`,
`(k + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) ≤ k * (M.indepCount k) ^ 2`. -/
theorem FinMatroid.mason_ultra_log_concave {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) {k : ℕ} (hk : 1 ≤ k) :
    (k + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) ≤ k * (M.indepCount k) ^ 2 := by
  have h := mHypH_all k hk M (me0Vec E)
  rw [dotProduct_matroidMat_me0_me0, dotProduct_matroidMat_mh_mh,
    (matroidMat_symm M k).dotProduct_mulVec_comm, dotProduct_matroidMat_mh_me0] at h
  push_cast at h
  have hq : ((k : ℚ) + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) ≤
      k * (M.indepCount k : ℚ) ^ 2 :=
    le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℚ) < k)
  exact_mod_cast hq

end Cslib.Combinatorics.Matroid
