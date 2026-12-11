/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.EngelLieCartan.Sl2Basic
public import Mathlib.Data.Fintype.Prod

import CslibFrontier.Foundations.Algebra.EngelLieCartan.Sl2Weyl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tensor Products of `sl_2(K)`-Representations and Clebsch–Gordan Decomposition

This module constructs the Leibniz tensor product `V(m) ⊗ V(n)` of standard irreducible
`sl_2(K)`-representations and proves the full Clebsch–Gordan decomposition
`V(m) ⊗ V(n) ≅ ⨁_{j = 0}^{min m n} V(m + n - 2 j)` over every characteristic-zero field `K`.

## Main results

* `Cslib.Algebra.LieAndSl2.finrank_weightSpace_of_diag_H`: exact weight-space dimension for any
  `Sl2Rep K (ι → K)` whose Cartan operator `H` acts diagonally in the standard basis (reused in
  Proctor's `q`-binomial unimodality proof).
* `Cslib.Algebra.LieAndSl2.sl2_clebsch_gordan_decomposition`: constructs the Leibniz tensor
  representation `V(m) ⊗ V(n)` together with its explicit direct-sum decomposition into
  subrepresentations `S j ≅ sl2StdRep K (m + n - 2 j)` for `j ∈ Fin (min m n + 1)`.

## Implementation notes

* For each `j ≤ min m n`, comparing the dimensions `j + 1` and `j` of the weight spaces at
  `m + n - 2 j` and `m + n - 2 j + 2` yields a nonzero highest-weight vector generating a copy of
  `V(m + n - 2 j)`.
* Independence of the summands `S j` follows immediately from distinctness of their Casimir
  eigenvalues `(m + n - 2 j)(m + n - 2 j + 2)` via `sl2Casimir_intertwine` and
  `Module.End.eigenspaces_iSupIndep`, and equality with `⊤` follows by summing dimensions.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.LieAndSl2

open scoped BigOperators

universe u v

/-! ### Left/right tensor operators and `sl2TensorStdRep` -/

section TensorOps

variable {K : Type u} [Field K]

private def sl2TensorLeft {m n : ℕ} (A : Module.End K (Fin (m + 1) → K)) :
    Module.End K (Fin (m + 1) × Fin (n + 1) → K) where
  toFun f p := A (fun a => f (a, p.snd)) p.fst
  map_add' f g := by
    ext p
    change A ((fun a => f (a, p.snd)) + (fun a => g (a, p.snd))) p.fst = _
    rw [map_add]
    rfl
  map_smul' c f := by
    ext p
    change A (c • (fun a => f (a, p.snd))) p.fst = _
    rw [map_smul]
    rfl

private def sl2TensorRight {m n : ℕ} (B : Module.End K (Fin (n + 1) → K)) :
    Module.End K (Fin (m + 1) × Fin (n + 1) → K) where
  toFun f p := B (fun b => f (p.fst, b)) p.snd
  map_add' f g := by
    ext p
    change B ((fun b => f (p.fst, b)) + (fun b => g (p.fst, b))) p.snd = _
    rw [map_add]
    rfl
  map_smul' c f := by
    ext p
    change B (c • (fun b => f (p.fst, b))) p.snd = _
    rw [map_smul]
    rfl

private lemma sl2TensorLeft_pure {m n : ℕ}
    (A : Module.End K (Fin (m + 1) → K)) (u : Fin (m + 1) → K) (v : Fin (n + 1) → K) :
    sl2TensorLeft (n := n) A (fun p => u p.fst * v p.snd) = fun p => A u p.fst * v p.snd := by
  ext p
  change A (fun a => u a * v p.snd) p.fst = A u p.fst * v p.snd
  have hfun : (fun a => u a * v p.snd) = v p.snd • u := funext fun a => mul_comm _ _
  rw [hfun, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma sl2TensorRight_pure {m n : ℕ}
    (B : Module.End K (Fin (n + 1) → K)) (u : Fin (m + 1) → K) (v : Fin (n + 1) → K) :
    sl2TensorRight (m := m) B (fun p => u p.fst * v p.snd) = fun p => u p.fst * B v p.snd := by
  ext p
  change B (u p.fst • v) p.snd = u p.fst * B v p.snd
  rw [map_smul]
  rfl

private lemma sl2TensorLeft_comp {m n : ℕ} (A₁ A₂ : Module.End K (Fin (m + 1) → K)) :
    sl2TensorLeft (n := n) (A₁.comp A₂) = (sl2TensorLeft A₁).comp (sl2TensorLeft A₂) :=
  LinearMap.ext fun _ => funext fun _ => rfl

private lemma sl2TensorRight_comp {m n : ℕ} (B₁ B₂ : Module.End K (Fin (n + 1) → K)) :
    sl2TensorRight (m := m) (B₁.comp B₂) = (sl2TensorRight B₁).comp (sl2TensorRight B₂) :=
  LinearMap.ext fun _ => funext fun _ => rfl

private lemma sl2TensorLeft_sub {m n : ℕ} (A₁ A₂ : Module.End K (Fin (m + 1) → K)) :
    sl2TensorLeft (n := n) (A₁ - A₂) = sl2TensorLeft A₁ - sl2TensorLeft A₂ :=
  LinearMap.ext fun _ => funext fun _ => rfl

private lemma sl2TensorRight_sub {m n : ℕ} (B₁ B₂ : Module.End K (Fin (n + 1) → K)) :
    sl2TensorRight (m := m) (B₁ - B₂) = sl2TensorRight B₁ - sl2TensorRight B₂ :=
  LinearMap.ext fun _ => funext fun _ => rfl

private lemma sl2TensorLeft_smul {m n : ℕ} (c : K) (A : Module.End K (Fin (m + 1) → K)) :
    sl2TensorLeft (n := n) (c • A) = c • sl2TensorLeft A :=
  LinearMap.ext fun _ => funext fun _ => rfl

private lemma sl2TensorRight_smul {m n : ℕ} (c : K) (B : Module.End K (Fin (n + 1) → K)) :
    sl2TensorRight (m := m) (c • B) = c • sl2TensorRight B :=
  LinearMap.ext fun _ => funext fun _ => rfl

private lemma sl2TensorLeft_comm_right {m n : ℕ}
    (A : Module.End K (Fin (m + 1) → K)) (B : Module.End K (Fin (n + 1) → K)) :
    (sl2TensorLeft (n := n) A).comp (sl2TensorRight (m := m) B) =
      (sl2TensorRight (m := m) B).comp (sl2TensorLeft (n := n) A) := by
  apply LinearMap.ext
  intro f
  have hf : f = ∑ q : Fin (m + 1) × Fin (n + 1),
      f q • (fun p : Fin (m + 1) × Fin (n + 1) =>
        (Pi.single q.fst (1 : K) : Fin (m + 1) → K) p.fst *
          (Pi.single q.snd (1 : K) : Fin (n + 1) → K) p.snd) := by
    ext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      by_cases h1 : p.fst = q.fst
      · have h2 : p.snd ≠ q.snd := fun h2 => hqp (Prod.ext h1.symm h2.symm)
        simp [Pi.single_apply, h2]
      · simp [Pi.single_apply, h1]
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  rw [hf, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply,
    sl2TensorRight_pure, sl2TensorLeft_pure, sl2TensorLeft_pure, sl2TensorRight_pure]

private lemma sl2Tensor_comm {m n : ℕ}
    (A₁ B₁ : Module.End K (Fin (m + 1) → K))
    (A₂ B₂ : Module.End K (Fin (n + 1) → K)) :
    (sl2TensorLeft A₁ + sl2TensorRight A₂).comp (sl2TensorLeft B₁ + sl2TensorRight B₂) -
      (sl2TensorLeft B₁ + sl2TensorRight B₂).comp (sl2TensorLeft A₁ + sl2TensorRight A₂) =
      sl2TensorLeft (A₁.comp B₁ - B₁.comp A₁) + sl2TensorRight (A₂.comp B₂ - B₂.comp A₂) := by
  simp only [LinearMap.comp_add, LinearMap.add_comp, ← sl2TensorLeft_comp, ← sl2TensorRight_comp]
  rw [sl2TensorLeft_comm_right A₁ B₂, sl2TensorLeft_comm_right B₁ A₂,
    sl2TensorLeft_sub, sl2TensorRight_sub]
  abel

private def sl2TensorStdRep (K : Type u) [Field K] (m n : ℕ) :
    Sl2Rep K (Fin (m + 1) × Fin (n + 1) → K) where
  E := sl2TensorLeft (sl2StdRep K m).E + sl2TensorRight (sl2StdRep K n).E
  F := sl2TensorLeft (sl2StdRep K m).F + sl2TensorRight (sl2StdRep K n).F
  H := sl2TensorLeft (sl2StdRep K m).H + sl2TensorRight (sl2StdRep K n).H
  comm_H_E := by
    rw [sl2Tensor_comm, (sl2StdRep K m).comm_H_E, (sl2StdRep K n).comm_H_E,
      sl2TensorLeft_smul, sl2TensorRight_smul, smul_add]
  comm_H_F := by
    rw [sl2Tensor_comm, (sl2StdRep K m).comm_H_F, (sl2StdRep K n).comm_H_F,
      sl2TensorLeft_smul, sl2TensorRight_smul, smul_add]
  comm_E_F := by
    rw [sl2Tensor_comm, (sl2StdRep K m).comm_E_F, (sl2StdRep K n).comm_E_F]

end TensorOps

/-! ### Dimension helpers and Clebsch–Gordan decomposition -/

/-- `finrank` of an independent supremum over a finite index type equals the sum of `finrank`s. -/
private lemma finrank_iSup_of_iSupIndep {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ι : Type*} [Fintype ι] (S : ι → Submodule K V) (hS : iSupIndep S) :
    Module.finrank K ↥(⨆ i : ι, S i) = ∑ i : ι, Module.finrank K (S i) := by
  classical
  have hfin : ∀ s : Finset ι,
      Module.finrank K ↥(⨆ i ∈ s, S i) = ∑ i ∈ s, Module.finrank K (S i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hsup : (⨆ i ∈ insert a s, S i) = S a ⊔ (⨆ i ∈ s, S i) := by
        simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
      have hdisj : Disjoint (S a) (⨆ i ∈ s, S i) := by
        refine Disjoint.mono_right ?_ (hS.disjoint_biSup fun h => ha h)
        exact iSup₂_mono' fun i hi => ⟨i, hi, le_rfl⟩
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ i ∈ s, S i)
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hmod
      rw [hsup, hmod, ih]
  have htop : (⨆ i ∈ (Finset.univ : Finset ι), S i) = ⨆ i : ι, S i := by simp
  rw [← htop]
  exact hfin Finset.univ

/-- Weight-space dimension of any `Sl2Rep K (ι → K)` on which `H` acts diagonally with integer
weights `wt : ι → ℤ`. -/
lemma finrank_weightSpace_of_diag_H {K : Type u} {ι : Type*} [Field K] [CharZero K]
    [Fintype ι] (ρ : Sl2Rep K (ι → K)) (wt : ι → ℤ)
    (hH : ∀ (f : ι → K) (i : ι), ρ.H f i = (wt i : K) * f i) (w : ℤ) :
    Module.finrank K (ρ.weightSpace w) =
      ((Finset.univ : Finset ι).filter fun i => wt i = w).card := by
  classical
  set P := (Finset.univ : Finset ι).filter fun i => wt i = w
  have hmem : ∀ f : ι → K, f ∈ ρ.weightSpace w ↔ ∀ i, i ∉ P → f i = 0 := by
    intro f
    rw [Sl2Rep.mem_weightSpace_iff, funext_iff]
    constructor
    · intro hf i hi
      have hne_wt : wt i ≠ w := by simpa [P] using hi
      have hfi := hf i
      rw [hH, Pi.smul_apply, smul_eq_mul] at hfi
      have hsub : ((wt i - w : ℤ) : K) * f i = 0 := by
        rw [Int.cast_sub, sub_mul, hfi, sub_self]
      have hne : ((wt i - w : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne_wt)
      exact (mul_eq_zero.mp hsub).resolve_left hne
    · intro hf i
      rw [hH, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ P
      · rw [(Finset.mem_filter.mp hi).right]
      · rw [hf i hi, mul_zero, mul_zero]
  let e : ρ.weightSpace w ≃ₗ[K] (P → K) :=
    { toFun := fun f q => f.val q.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨fun i => if h : i ∈ P then g ⟨i, h⟩ else 0,
        (hmem _).mpr fun i hi => dite_eq_right hi⟩
      left_inv := fun f => Subtype.ext (funext fun i => by
        dsimp only
        by_cases hi : i ∈ P
        · exact dite_eq_left hi
        · rw [dite_eq_right hi, ((hmem f.val).mp f.property) i hi])
      right_inv := fun g => funext fun q => dite_eq_left q.property }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

private lemma clebschGordan_dim_sum (m n : ℕ) :
    (m + 1) * (n + 1) = ∑ j : Fin (min m n + 1), (m + n - 2 * j.val + 1) := by
  have hsum : ∀ k : ℕ, k ≤ min m n →
      ∑ j : Fin (k + 1), (m + n - 2 * j.val + 1) = (k + 1) * (m + n + 1 - k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have h1 : 2 * (k + 1) ≤ m + n := by omega
      have h2 : k + 1 ≤ m + n + 1 := by omega
      have h3 : k ≤ m + n + 1 := by omega
      zify [h1, h2, h3]
      ring
  rw [hsum (min m n) le_rfl]
  by_cases hmn : m ≤ n
  · rw [min_eq_left hmn]
    have hsub : m + n + 1 - m = n + 1 := by omega
    rw [hsub]
  · rw [min_eq_right (by omega)]
    have hsub : m + n + 1 - n = m + 1 := by omega
    rw [hsub, mul_comm]

private lemma clebschGordan_weight_card (m n : ℕ) (j : Fin (min m n + 1)) :
    ((Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).filter fun p =>
      ((m : ℤ) - 2 * (p.fst.val : ℤ)) + ((n : ℤ) - 2 * (p.snd.val : ℤ)) =
        (m : ℤ) + (n : ℤ) - 2 * (j.val : ℤ)).card = j.val + 1 := by
  set P := (Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).filter fun p =>
    ((m : ℤ) - 2 * (p.fst.val : ℤ)) + ((n : ℤ) - 2 * (p.snd.val : ℤ)) =
      (m : ℤ) + (n : ℤ) - 2 * (j.val : ℤ)
  have hj_le_m : j.val ≤ m := by omega
  have hj_le_n : j.val ≤ n := by omega
  let g : Fin (j.val + 1) → Fin (m + 1) × Fin (n + 1) :=
    fun a => (⟨a.val, by omega⟩, ⟨j.val - a.val, by omega⟩)
  have hbij : P = Finset.univ.image g := by
    ext ⟨a, b⟩
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
    constructor
    · intro h
      have hab : a.val + b.val = j.val := by omega
      have hsub : j.val - a.val = b.val := by omega
      refine ⟨⟨a.val, by omega⟩, Prod.ext rfl (Fin.ext hsub)⟩
    · rintro ⟨c, hcg⟩
      have h1 : c.val = a.val := congrArg (fun p => p.fst.val) hcg
      have h2 : j.val - c.val = b.val := congrArg (fun p => p.snd.val) hcg
      omega
  have hginj : Function.Injective g := fun _ _ h =>
    Fin.ext (congrArg (fun p => p.fst.val) h)
  change P.card = j.val + 1
  rw [hbij, Finset.card_image_of_injective _ hginj, Finset.card_fin]

/-- **Clebsch–Gordan decomposition** `V(m) ⊗ V(n) ≅ ⨁_{j = 0}^{min m n} V(m + n - 2j)` for
finite-dimensional irreducible `sl_2(K)`-representations over every `[Field K] [CharZero K]`. -/
theorem sl2_clebsch_gordan_decomposition (K : Type u) [Field K] [CharZero K] (m n : ℕ) :
    ∃ (ρ : Sl2Rep K (Fin (m + 1) × Fin (n + 1) → K))
      (S : Fin (min m n + 1) → Submodule K (Fin (m + 1) × Fin (n + 1) → K)),
      (∀ (u : Fin (m + 1) → K) (v : Fin (n + 1) → K),
        ρ.E (fun p => u p.fst * v p.snd) =
          (fun p => (sl2StdRep K m).E u p.fst * v p.snd + u p.fst * (sl2StdRep K n).E v p.snd) ∧
        ρ.F (fun p => u p.fst * v p.snd) =
          (fun p => (sl2StdRep K m).F u p.fst * v p.snd + u p.fst * (sl2StdRep K n).F v p.snd) ∧
        ρ.H (fun p => u p.fst * v p.snd) =
          (fun p => (sl2StdRep K m).H u p.fst * v p.snd + u p.fst * (sl2StdRep K n).H v p.snd)) ∧
      (∀ (w : ℤ),
        Module.finrank K (ρ.weightSpace w) =
          ((Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).filter fun p =>
            ((m : ℤ) - 2 * (p.fst.val : ℤ)) + ((n : ℤ) - 2 * (p.snd.val : ℤ)) = w).card) ∧
      (⨆ j : Fin (min m n + 1), S j) = ⊤ ∧
      (∀ j : Fin (min m n + 1),
        ρ.IsSubrep (S j) ∧
        Disjoint (S j) (⨆ i : Fin (min m n + 1), if i = j then ⊥ else S i) ∧
        ∃ φ : (Fin (m + n - 2 * j.val + 1) → K) ≃ₗ[K] S j,
          (∀ x, (φ ((sl2StdRep K (m + n - 2 * j.val)).E x)).val = ρ.E (φ x).val) ∧
          (∀ x, (φ ((sl2StdRep K (m + n - 2 * j.val)).F x)).val = ρ.F (φ x).val) ∧
          ∀ x, (φ ((sl2StdRep K (m + n - 2 * j.val)).H x)).val = ρ.H (φ x).val) ∧
      (m + 1) * (n + 1) = ∑ j : Fin (min m n + 1), (m + n - 2 * j.val + 1) := by
  let ρ := sl2TensorStdRep K m n
  -- Verify Leibniz action on pure tensors and diagonal weight-space dimensions.
  have hleibniz : ∀ (u : Fin (m + 1) → K) (v : Fin (n + 1) → K),
      ρ.E (fun p => u p.fst * v p.snd) =
        (fun p => (sl2StdRep K m).E u p.fst * v p.snd + u p.fst * (sl2StdRep K n).E v p.snd) ∧
      ρ.F (fun p => u p.fst * v p.snd) =
        (fun p => (sl2StdRep K m).F u p.fst * v p.snd + u p.fst * (sl2StdRep K n).F v p.snd) ∧
      ρ.H (fun p => u p.fst * v p.snd) =
        (fun p => (sl2StdRep K m).H u p.fst * v p.snd + u p.fst * (sl2StdRep K n).H v p.snd) := by
    intro u v
    refine ⟨?_, ?_, ?_⟩
    · change sl2TensorLeft (sl2StdRep K m).E (fun p => u p.fst * v p.snd) +
        sl2TensorRight (sl2StdRep K n).E (fun p => u p.fst * v p.snd) = _
      rw [sl2TensorLeft_pure, sl2TensorRight_pure]
      rfl
    · change sl2TensorLeft (sl2StdRep K m).F (fun p => u p.fst * v p.snd) +
        sl2TensorRight (sl2StdRep K n).F (fun p => u p.fst * v p.snd) = _
      rw [sl2TensorLeft_pure, sl2TensorRight_pure]
      rfl
    · change sl2TensorLeft (sl2StdRep K m).H (fun p => u p.fst * v p.snd) +
        sl2TensorRight (sl2StdRep K n).H (fun p => u p.fst * v p.snd) = _
      rw [sl2TensorLeft_pure, sl2TensorRight_pure]
      rfl
  let wtOf (p : Fin (m + 1) × Fin (n + 1)) : ℤ :=
    ((m : ℤ) - 2 * (p.fst.val : ℤ)) + ((n : ℤ) - 2 * (p.snd.val : ℤ))
  have hH_apply : ∀ (f : Fin (m + 1) × Fin (n + 1) → K) (p : Fin (m + 1) × Fin (n + 1)),
      ρ.H f p = (wtOf p : K) * f p := by
    intro f p
    change (sl2StdRep K m).H (fun a => f (a, p.snd)) p.fst +
      (sl2StdRep K n).H (fun b => f (p.fst, b)) p.snd = (wtOf p : K) * f p
    rw [sl2StdRep_H_apply, sl2StdRep_H_apply, ← add_mul, ← Int.cast_add]
  have hwt_dim : ∀ w : ℤ,
      Module.finrank K (ρ.weightSpace w) =
        ((Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).filter fun p => wtOf p = w).card :=
    finrank_weightSpace_of_diag_H ρ wtOf hH_apply
  have hcard_wj2 : ∀ j : Fin (min m n + 1),
      ((Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).filter fun p =>
        wtOf p = (m : ℤ) + (n : ℤ) - 2 * (j.val : ℤ) + 2).card = j.val := by
    intro j
    by_cases hj0 : j.val = 0
    · rw [hj0]
      have hemp : ((Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).filter fun p =>
          wtOf p = (m : ℤ) + (n : ℤ) - 2 * ((0 : ℕ) : ℤ) + 2) = ∅ := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          wtOf]
        omega
      rw [hemp, Finset.card_empty]
    · let j' : Fin (min m n + 1) := ⟨j.val - 1, by omega⟩
      have heq : (m : ℤ) + (n : ℤ) - 2 * (j.val : ℤ) + 2 =
          (m : ℤ) + (n : ℤ) - 2 * (j'.val : ℤ) := by
        dsimp only [j']
        omega
      rw [heq, clebschGordan_weight_card m n j']
      dsimp only [j']
      omega
  -- Extract a highest-weight summand `S j ≅ sl2StdRep K (m + n - 2 j)` for each `j ≤ min m n`.
  have hex_summand : ∀ j : Fin (min m n + 1),
      ∃ (W : Submodule K (Fin (m + 1) × Fin (n + 1) → K))
        (φ : (Fin (m + n - 2 * j.val + 1) → K) ≃ₗ[K] W),
        ρ.IsSubrep W ∧
        (∀ x, (φ ((sl2StdRep K (m + n - 2 * j.val)).E x)).val = ρ.E (φ x).val) ∧
        (∀ x, (φ ((sl2StdRep K (m + n - 2 * j.val)).F x)).val = ρ.F (φ x).val) ∧
        (∀ x, (φ ((sl2StdRep K (m + n - 2 * j.val)).H x)).val = ρ.H (φ x).val) := by
    intro j
    let wj : ℤ := (m : ℤ) + (n : ℤ) - 2 * (j.val : ℤ)
    let fE : ρ.weightSpace wj →ₗ[K] ρ.weightSpace (wj + 2) :=
      { toFun := fun v => ⟨ρ.E v.val, ρ.E_mem_weightSpace v.property⟩
        map_add' := fun a b => Subtype.ext (map_add _ a.val b.val)
        map_smul' := fun c a => Subtype.ext (map_smul _ c a.val) }
    have hker_pos : 0 < Module.finrank K (LinearMap.ker fE) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker fE
      have hrg_le : Module.finrank K (LinearMap.range fE) ≤
          Module.finrank K (ρ.weightSpace (wj + 2)) := Submodule.finrank_le _
      have hdom : Module.finrank K (ρ.weightSpace wj) = j.val + 1 :=
        (hwt_dim wj).trans (clebschGordan_weight_card m n j)
      have hcod : Module.finrank K (ρ.weightSpace (wj + 2)) = j.val :=
        (hwt_dim (wj + 2)).trans (hcard_wj2 j)
      omega
    have hker_nt : Nontrivial (LinearMap.ker fE) :=
      Module.nontrivial_of_finrank_pos (R := K) hker_pos
    obtain ⟨⟨v, hv_ker⟩, hv_ne⟩ := exists_ne (0 : LinearMap.ker fE)
    have hv_val_ne : v.val ≠ 0 := fun h0 => hv_ne (Subtype.ext (Subtype.ext h0))
    have hv_E : ρ.E v.val = 0 := congrArg Subtype.val hv_ker
    have hv_H : ρ.H v.val = ((m + n - 2 * j.val : ℕ) : K) • v.val := by
      have hmem : v.val ∈ LinearMap.ker (ρ.H - (wj : K) • LinearMap.id) := v.property
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply] at hmem
      have h1 := sub_eq_zero.mp hmem
      have hcast : (wj : K) = ((m + n - 2 * j.val : ℕ) : K) := by
        have hle : 2 * j.val ≤ m + n := by omega
        have heq : wj = ((m + n - 2 * j.val : ℕ) : ℤ) := by
          dsimp only [wj]
          omega
        rw [heq, Int.cast_natCast]
      rwa [hcast] at h1
    obtain ⟨d, W, φ, hd_eq, _, hW_sub, hEφ, hFφ, hHφ⟩ :=
      sl2_subrep_of_highest_weight_vector ρ hv_val_ne hv_H hv_E
    have hd_nat : m + n - 2 * j.val = d := Nat.cast_injective hd_eq
    subst hd_nat
    exact ⟨W, φ, hW_sub, hEφ, hFφ, hHφ⟩
  choose S φ hS_sub hφE hφF hφH using hex_summand
  -- Separate the summands by distinct Casimir eigenvalues and conclude `⨆ S = ⊤` by dimension.
  let casVal (j : Fin (min m n + 1)) : K :=
    (((m + n - 2 * j.val) * (m + n - 2 * j.val + 2) : ℕ) : K)
  have hcas_inj : Function.Injective casVal := by
    intro i j hij
    have hnat : (m + n - 2 * i.val) * (m + n - 2 * i.val + 2) =
        (m + n - 2 * j.val) * (m + n - 2 * j.val + 2) := Nat.cast_injective hij
    have ha_eq : m + n - 2 * i.val = m + n - 2 * j.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : (m + n - 2 * i.val) * (m + n - 2 * i.val + 2) <
            (m + n - 2 * j.val) * (m + n - 2 * j.val + 2) := by nlinarith
        omega
      · have hmul : (m + n - 2 * j.val) * (m + n - 2 * j.val + 2) <
            (m + n - 2 * i.val) * (m + n - 2 * i.val + 2) := by nlinarith
        omega
    exact Fin.ext (by omega)
  have hS_cas : ∀ j : Fin (min m n + 1),
      S j ≤ Module.End.eigenspace (sl2Casimir ρ) (casVal j) := by
    intro j w hw
    rw [Module.End.mem_eigenspace_iff]
    obtain ⟨x, hx⟩ := (φ j).surjective ⟨w, hw⟩
    have hxw : (φ j x).val = w := congrArg Subtype.val hx
    let emb : (Fin (m + n - 2 * j.val + 1) → K) →ₗ[K] (Fin (m + 1) × Fin (n + 1) → K) :=
      (S j).subtype.comp (φ j).toLinearMap
    rw [← hxw]
    change sl2Casimir ρ (emb x) = casVal j • emb x
    rw [sl2Casimir_intertwine emb (hφE j) (hφF j) (hφH j) x, sl2Casimir_stdRep, map_smul]
  have hS_indep : iSupIndep S :=
    ((Module.End.eigenspaces_iSupIndep (sl2Casimir ρ)).comp hcas_inj).mono hS_cas
  have hdim_sum := clebschGordan_dim_sum m n
  have hsup_top : (⨆ j : Fin (min m n + 1), S j) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_iSup_of_iSupIndep S hS_indep, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hdim_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (φ j).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  refine ⟨ρ, S, hleibniz, hwt_dim, hsup_top, fun j => ?_, hdim_sum⟩
  refine ⟨hS_sub j, ?_, φ j, hφE j, hφF j, hφH j⟩
  have hdisj : Disjoint (S j) (⨆ i ∈ Finset.univ.erase j, S i) :=
    hS_indep.disjoint_biSup (Finset.notMem_erase j Finset.univ)
  refine Disjoint.mono_right ?_ hdisj
  refine iSup_le fun i => ?_
  by_cases hij : i = j
  · simp [hij]
  · rw [ite_eq_right hij]
    exact le_iSup₂_of_le i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) le_rfl

end Cslib.Algebra.LieAndSl2
