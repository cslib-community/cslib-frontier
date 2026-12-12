/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.ComputeDegree

/-!
# Division-Free Shpilka–Volkovich Generator and Simplex Grid

This module defines the division-free `K`-spike Shpilka–Volkovich generator `svGen`
[ShpilkaVolkovich2015], its finite deterministic simplex-grid hitting set `svHittingSet` of
cardinality at most `A.card ^ K * Nat.choose (D + K) K`, its additivity and low-support
spike-hitting properties, and the irreducible quadratic `f2Quad = X ^ 2 + X + 1` over `ZMod 2`.

## Main definitions

* `minFieldSize`: minimum field-size threshold `max n (max (D + 1) (D * (n - 1) + 1))`.
* `lagrangeBasis`, `lagrangeScale`: unnormalized division-free Lagrange basis polynomials and
  nonzero scales `∏_{r ≠ i} (α i - α r)`.
* `svGen`, `svGenEval`, `svGenFrac`: formal, evaluated, and fraction-field Shpilka–Volkovich
  generators in variables `Fin K ⊕ Fin K`.
* `simplexFinset`, `svHittingSet`: discrete simplex `{e : Fin K → ℕ | ∑ e ≤ D}` and finite
  hitting-set grid over an extension field `E`.
* `f2Quad`: the irreducible quadratic `X ^ 2 + X + 1 ∈ (ZMod 2)[X]`.

## Main results

* `card_svHittingSet_poly_bound`: explicit upper bound `2 ^ K * n ^ (3 * K) * d ^ (2 * K)` (via
  simplex cardinality `Nat.choose (D + K) K` and hitting-set cardinality `A.card ^ K * choose`).
* `aeval_svGen_ne_zero_of_low_support`: any polynomial over an extension field with a nonzero
  monomial of support size at most `L` remains nonzero on `svGen α L`.
* `exists_algHom_svGen_two_spike`: specializes the `2`-spike generator `svGen α 2` into
  `MvPolynomial (Fin n) (FractionRing (MvPolynomial (Fin 1 ⊕ Fin 1) E))` sending spike `0` to
  `svGenFrac α 1` and spike `1` to an arbitrary subset of cardinality at most `1`.
* `irreducible_f2Quad`: irreducibility of `f2Quad = X ^ 2 + X + 1` over `ZMod 2`.

## References

* [A. Shpilka and I. Volkovich, *Read-once polynomial identity testing*][ShpilkaVolkovich2015]
-/

public section

open scoped Polynomial BigOperators

namespace Cslib.Circuits.Arithmetic.SumROABPPit

open Finset MvPolynomial

/-- Minimum field-size threshold `max(n, D + 1, D * (n - 1) + 1)`. -/
@[expose] def minFieldSize (n D : ℕ) : ℕ := max n (max (D + 1) (D * (n - 1) + 1))

/-- Division-free Lagrange basis polynomial `∏_{r ≠ i} (X - α_r) ∈ E[X]` (empty product `= 1`
when `n = 1`). -/
@[expose] noncomputable def lagrangeBasis {E : Type*} [CommRing E] {n : ℕ}
    (α : Fin n → E) (i : Fin n) : E[X] :=
  ∏ r ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α r))

/-- Nonzero Lagrange normalization constant `∏_{r ≠ i} (α_i - α_r) ∈ E`. -/
@[expose] def lagrangeScale {E : Type*} [CommRing E] {n : ℕ}
    (α : Fin n → E) (i : Fin n) : E := ∏ r ∈ Finset.univ.erase i, (α i - α r)

theorem lagrangeBasis_eval_self {E : Type*} [CommRing E] {n : ℕ} (α : Fin n → E) (i : Fin n) :
    (lagrangeBasis α i).eval (α i) = lagrangeScale α i := by
  simp only [lagrangeBasis, lagrangeScale, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]

theorem lagrangeBasis_eval_ne {E : Type*} [CommRing E] {n : ℕ}
    (α : Fin n → E) {i j : Fin n} (hij : j ≠ i) :
    (lagrangeBasis α i).eval (α j) = 0 := by
  rw [lagrangeBasis, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩) ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]

theorem lagrangeScale_ne_zero {E : Type*} [CommRing E] [IsDomain E] {n : ℕ}
    {α : Fin n → E} (hα : Function.Injective α) (i : Fin n) :
    lagrangeScale α i ≠ 0 := by
  rw [lagrangeScale, Finset.prod_ne_zero_iff]
  intro r hr
  exact sub_ne_zero.2 fun h => (Finset.mem_erase.1 hr).1 (hα h.symm)

theorem natDegree_lagrangeBasis_le {E : Type*} [CommRing E] {n : ℕ} (α : Fin n → E) (i : Fin n) :
    (lagrangeBasis α i).natDegree ≤ n - 1 := by
  nat_degree [lagrangeBasis]

/-- Division-free `K`-spike Shpilka–Volkovich generator in variables `Fin K ⊕ Fin K`, where
`Sum.inl j` represents `y_j` and `Sum.inr j` represents `z_j`. -/
@[expose] noncomputable def svGen {E : Type*} [CommRing E] {n : ℕ}
    (α : Fin n → E) (K : ℕ) (i : Fin n) : MvPolynomial (Fin K ⊕ Fin K) E :=
  ∑ j : Fin K, X (Sum.inr j) * Polynomial.aeval (X (Sum.inl j)) (lagrangeBasis α i)

/-- Concrete evaluation of `svGen α K` at `(y, z) ∈ E^K × E^K`. -/
@[expose] noncomputable def svGenEval {E : Type*} [CommRing E] {n : ℕ}
    (α : Fin n → E) (K : ℕ) (y z : Fin K → E) (i : Fin n) : E :=
  ∑ j : Fin K, z j * (lagrangeBasis α i).eval (y j)

/-- Image of `svGen α K` in `FractionRing (MvPolynomial (Fin K ⊕ Fin K) E)`. -/
@[expose] noncomputable def svGenFrac {E : Type*} [Field E] {n : ℕ}
    (α : Fin n → E) (K : ℕ) (i : Fin n) :
    FractionRing (MvPolynomial (Fin K ⊕ Fin K) E) := algebraMap _ _ (svGen α K i)

private theorem eval_svGen {E : Type*} [CommRing E] {n K : ℕ}
    (α : Fin n → E) (y z : Fin K → E) (i : Fin n) :
    MvPolynomial.eval (Sum.elim y z) (svGen α K i) = svGenEval α K y z i := by
  simp only [svGen, svGenEval, map_sum, map_mul, eval_X, Sum.elim_inr]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hC : (MvPolynomial.eval (Sum.elim y z)).comp (algebraMap E (MvPolynomial (Fin K ⊕ Fin K) E))
      = RingHom.id E := RingHom.ext fun r => by simp [algebraMap_eq]
  rw [hC, eval_X, Sum.elim_inl, Polynomial.eval₂_id]

theorem eval_aeval_svGen {F E : Type*} [Field F] [Field E] [Algebra F E] {n K : ℕ}
    (α : Fin n → E) (y z : Fin K → E) (f : MvPolynomial (Fin n) F) :
    MvPolynomial.eval (Sum.elim y z) (MvPolynomial.aeval (svGen α K)
      (MvPolynomial.map (algebraMap F E) f)) =
      MvPolynomial.eval (svGenEval α K y z) (MvPolynomial.map (algebraMap F E) f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, map_X, aeval_X, eval_X, hp, eval_svGen]

/-- The `K`-dimensional discrete simplex `{e : Fin K → ℕ | ∑ j, e j ≤ D}`. -/
@[expose] def simplexFinset (K D : ℕ) : Finset (Fin K → ℕ) :=
  (Fintype.piFinset fun _ : Fin K => Finset.range (D + 1)).filter fun e => ∑ j : Fin K, e j ≤ D

theorem mem_simplexFinset_iff {K D : ℕ} {e : Fin K → ℕ} :
    e ∈ simplexFinset K D ↔ ∑ j : Fin K, e j ≤ D := by
  simp only [simplexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h j
  have hj : e j ≤ ∑ i : Fin K, e i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- Exact cardinality of the discrete simplex: `(simplexFinset K D).card = Nat.choose (D + K) K`. -/
theorem card_simplexFinset (K D : ℕ) : (simplexFinset K D).card = Nat.choose (D + K) K := by
  induction K generalizing D with
  | zero =>
    have h : simplexFinset 0 D = {Fin.elim0} := Finset.ext fun e => by
      simp only [mem_simplexFinset_iff, Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_le,
        Finset.mem_singleton, true_iff]
      exact funext fun i => i.elim0
    rw [h, Finset.card_singleton, Nat.choose_zero_right]
  | succ K ih =>
    have hpart : simplexFinset (K + 1) D = (Finset.range (D + 1)).biUnion fun m =>
          (simplexFinset K (D - m)).image fun e' => Fin.snoc (α := fun _ => ℕ) e' m := by
      ext e
      simp only [mem_simplexFinset_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · intro he
        rw [Fin.sum_univ_castSucc] at he
        exact ⟨e (Fin.last K), by omega, Fin.init e, by
          change ∑ j : Fin K, e j.castSucc ≤ D - e (Fin.last K)
          omega, Fin.snoc_init_self e⟩
      · rintro ⟨m, _, e', he', rfl⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        omega
    rw [hpart, Finset.card_biUnion]
    · have hsum : ∑ m ∈ Finset.range (D + 1),
            ((simplexFinset K (D - m)).image fun e' => Fin.snoc (α := fun _ => ℕ) e' m).card =
          ∑ r ∈ Finset.range (D + 1), Nat.choose (r + K) K := by
        refine (Finset.sum_congr rfl fun m _ => ?_).trans
          (Finset.sum_range_reflect (fun r => Nat.choose (r + K) K) (D + 1))
        rw [Finset.card_image_of_injective _ fun e₁ e₂ h => funext fun j => by
          simpa only [Fin.snoc_castSucc] using congrFun h j.castSucc, ih]
        congr 1
      rw [hsum]
      clear hpart hsum
      induction D with
      | zero => simp
      | succ d ihd =>
        rw [Finset.sum_range_succ, ihd, show d + (K + 1) = d + K + 1 by omega,
          show d + 1 + K = d + K + 1 by omega, show d + 1 + (K + 1) = d + K + 1 + 1 by omega,
          add_comm]
        exact (Nat.choose_succ_succ (d + K + 1) K).symm
    · intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.1 h2
      exact hne (by simpa only [Fin.snoc_last] using (congrFun heq (Fin.last K)).symm)

/-- Elementary box upper bound `Nat.choose (D + K) K ≤ (D + 1) ^ K`. -/
private theorem choose_add_le_pow (K D : ℕ) : Nat.choose (D + K) K ≤ (D + 1) ^ K := by
  rw [← card_simplexFinset K D]
  calc
    (simplexFinset K D).card ≤ (Fintype.piFinset fun _ : Fin K => Finset.range (D + 1)).card :=
          Finset.card_filter_le _ _
    _ = (D + 1) ^ K := by
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range,
            Finset.card_univ, Fintype.card_fin]

open scoped Classical in
/-- Explicit finite Shpilka–Volkovich simplex hitting set
`{svGenEval α K a (b ∘ e) : a ∈ A^K, ∑ e ≤ D} ⊆ E^n`. -/
@[expose] noncomputable def svHittingSet {E : Type*} [CommRing E] {n : ℕ}
    (α : Fin n → E) (K D : ℕ) (A : Finset E) (b : ℕ → E) : Finset (Fin n → E) :=
  ((Fintype.piFinset fun _ : Fin K => A) ×ˢ simplexFinset K D).image fun p =>
    svGenEval α K p.fst (fun j => b (p.snd j))

/-- Cardinality upper bound `(svHittingSet α K D A b).card ≤ A.card ^ K * Nat.choose (D + K) K`. -/
theorem card_svHittingSet_le {E : Type*} [CommRing E] {n : ℕ}
    (α : Fin n → E) (K D : ℕ) (A : Finset E) (b : ℕ → E) :
    (svHittingSet α K D A b).card ≤ A.card ^ K * Nat.choose (D + K) K := by
  classical
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, card_simplexFinset]

/-- Explicit polynomial cardinality bound `2^K * n^(3K) * d^(2K)` when `A.card ≤ D * (n - 1) + 1`,
`D ≤ n * d`, `1 ≤ n`, and `1 ≤ d`. -/
theorem card_svHittingSet_poly_bound {E : Type*} [CommRing E] {n K D d : ℕ}
    (α : Fin n → E) (A : Finset E) (b : ℕ → E)
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hD : D ≤ n * d) (hA : A.card ≤ D * (n - 1) + 1) :
    (svHittingSet α K D A b).card ≤ 2 ^ K * n ^ (3 * K) * d ^ (2 * K) := by
  have hnd : 1 ≤ n * d := Nat.mul_pos hn hd
  have h1 : A.card ≤ n ^ 2 * d := by
    have hsub : D * (n - 1) ≤ n * d * (n - 1) := Nat.mul_le_mul_right _ hD
    have hmul : n * d * (n - 1) + n * d = n ^ 2 * d := by
      calc
        n * d * (n - 1) + n * d = n * d * (n - 1 + 1) := by ring
        _ = n * d * n := by rw [Nat.sub_add_cancel hn]
        _ = n ^ 2 * d := by ring
    omega
  have h2 : D + 1 ≤ 2 * n * d := by
    calc
      D + 1 ≤ n * d + n * d := Nat.add_le_add hD hnd
      _ = 2 * n * d := by ring
  calc
    (svHittingSet α K D A b).card
        ≤ A.card ^ K * Nat.choose (D + K) K := card_svHittingSet_le α K D A b
    _ ≤ (n ^ 2 * d) ^ K * (D + 1) ^ K :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h1 K) (choose_add_le_pow K D)
    _ ≤ (n ^ 2 * d) ^ K * (2 * n * d) ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 K)
    _ = 2 ^ K * n ^ (3 * K) * d ^ (2 * K) := by ring

/-- Extract `(α, A, b)` for `svHittingSet` from any injection `Fin (minFieldSize n D) → E`. -/
theorem exists_grid_params_of_injective {E : Type*} [Field E] {n D : ℕ}
    (enum : Fin (minFieldSize n D) → E) (henum : Function.Injective enum) :
    ∃ (α : Fin n → E) (A : Finset E) (b : ℕ → E), Function.Injective α ∧ A.card = D * (n - 1) + 1 ∧
      Set.InjOn b (Finset.range (D + 1)) := by
  classical
  have hn : n ≤ minFieldSize n D := le_max_left _ _
  have hDz : D + 1 ≤ minFieldSize n D := (le_max_left _ _).trans (le_max_right _ _)
  have hDy : D * (n - 1) + 1 ≤ minFieldSize n D := (le_max_right _ _).trans (le_max_right _ _)
  let α : Fin n → E := fun i => enum ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
  let A : Finset E := (Finset.univ : Finset (Fin (D * (n - 1) + 1))).image
    fun i => enum ⟨i.val, lt_of_lt_of_le i.isLt hDy⟩
  let b : ℕ → E := fun k => if hk : k < minFieldSize n D then enum ⟨k, hk⟩ else 0
  refine ⟨α, A, b, ?_, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (by simpa only [Fin.mk.injEq] using henum hij)
  · rw [Finset.card_image_of_injective _ fun i j hij =>
      Fin.ext (by simpa only [Fin.mk.injEq] using henum hij)]
    simp only [Finset.card_univ, Fintype.card_fin]
  · intro i hi j hj hij
    have hi' : i < minFieldSize n D := lt_of_lt_of_le (Finset.mem_range.1 hi) hDz
    have hj' : j < minFieldSize n D := lt_of_lt_of_le (Finset.mem_range.1 hj) hDz
    simp only [b, dite_eq_left hi', dite_eq_left hj'] at hij
    simpa only [Fin.mk.injEq] using henum hij

/-- Embedding of the leading `K₁` spikes into `Fin (K₁ + K₂) ⊕ Fin (K₁ + K₂)`. -/
@[expose] def svLeftVar (K₁ K₂ : ℕ) : Fin K₁ ⊕ Fin K₁ → Fin (K₁ + K₂) ⊕ Fin (K₁ + K₂)
  | Sum.inl j => Sum.inl (Fin.castAdd K₂ j)
  | Sum.inr j => Sum.inr (Fin.castAdd K₂ j)

/-- Embedding of the trailing `K₂` spikes into `Fin (K₁ + K₂) ⊕ Fin (K₁ + K₂)`. -/
@[expose] def svRightVar (K₁ K₂ : ℕ) : Fin K₂ ⊕ Fin K₂ → Fin (K₁ + K₂) ⊕ Fin (K₁ + K₂)
  | Sum.inl j => Sum.inl (Fin.natAdd K₁ j)
  | Sum.inr j => Sum.inr (Fin.natAdd K₁ j)

/-- Additivity of the division-free Shpilka–Volkovich generator. -/
theorem svGen_add {E : Type*} [CommRing E] {n : ℕ} (α : Fin n → E) (K₁ K₂ : ℕ) (i : Fin n) :
    svGen α (K₁ + K₂) i = MvPolynomial.rename (svLeftVar K₁ K₂) (svGen α K₁ i) +
        MvPolynomial.rename (svRightVar K₁ K₂) (svGen α K₂ i) := by
  rw [svGen, Fin.sum_univ_add, svGen, svGen, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, rename_X]
    congr 1
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun k _ => by simp [algebraMap_eq, svLeftVar]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, rename_X]
    congr 1
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun k _ => by simp [algebraMap_eq, svRightVar]

/-- Spike-zeroing projection `svGen (K₁ + K₂) ↦ svGen K₁`. -/
theorem aeval_dropRight_svGen {E : Type*} [CommRing E] {n : ℕ} (α : Fin n → E)
    (K₁ K₂ : ℕ) (i : Fin n) :
    MvPolynomial.aeval (fun v : Fin (K₁ + K₂) ⊕ Fin (K₁ + K₂) =>
      match v with
      | Sum.inl j =>
          if hj : j.val < K₁ then (X (Sum.inl ⟨j.val, hj⟩) : MvPolynomial (Fin K₁ ⊕ Fin K₁) E)
          else 0
      | Sum.inr j =>
          if hj : j.val < K₁ then (X (Sum.inr ⟨j.val, hj⟩) : MvPolynomial (Fin K₁ ⊕ Fin K₁) E)
          else 0)
      (svGen α (K₁ + K₂) i) = svGen α K₁ i := by
  set φ : Fin (K₁ + K₂) ⊕ Fin (K₁ + K₂) → MvPolynomial (Fin K₁ ⊕ Fin K₁) E := fun v =>
    match v with
    | Sum.inl j => if hj : j.val < K₁ then X (Sum.inl ⟨j.val, hj⟩) else 0
    | Sum.inr j => if hj : j.val < K₁ then X (Sum.inr ⟨j.val, hj⟩) else 0
  rw [svGen, map_sum, Fin.sum_univ_add]
  have hright : ∑ j : Fin K₂, MvPolynomial.aeval (R := E) φ (X (Sum.inr (Fin.natAdd K₁ j)) *
        Polynomial.aeval (X (Sum.inl (Fin.natAdd K₁ j))) (lagrangeBasis α i)) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [map_mul, aeval_X]
      have hn : ¬ (Fin.natAdd K₁ j).val < K₁ := by simp
      simp only [φ, dite_eq_right hn, zero_mul]
  rw [hright, add_zero, svGen]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, aeval_X]
  simp only [φ, Fin.val_castAdd, dite_eq_left j.isLt, Fin.eta]
  congr 1
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
    Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, map_pow, algebraMap_eq, aeval_C, aeval_X, Fin.val_castAdd,
    dite_eq_left j.isLt, Fin.eta]

/-- Shared monomial-restriction coefficient helper: setting variables outside `S` to `0`
preserves coefficients of monomials supported in `S`. -/
theorem coeff_kill_outside {R : Type*} [CommRing R] {n : ℕ}
    (S : Finset (Fin n)) (h : MvPolynomial (Fin n) R) {m : Fin n →₀ ℕ} (hm : m.support ⊆ S) :
    (MvPolynomial.aeval (fun i : Fin n => if i ∈ S then (X i : MvPolynomial (Fin n) R) else 0)
      h).coeff m = h.coeff m := by
  classical
  have hterm : ∀ d : Fin n →₀ ℕ,
      (MvPolynomial.aeval (fun i : Fin n => if i ∈ S then (X i : MvPolynomial (Fin n) R) else 0)
        (monomial d (h.coeff d))).coeff m = if d = m then h.coeff m else 0 := by
    intro d
    rw [aeval_monomial, algebraMap_eq]
    by_cases hdS : d.support ⊆ S
    · have hp : d.prod (fun i k =>
          (if i ∈ S then (X i : MvPolynomial (Fin n) R) else 0) ^ k) = monomial d 1 := by
        rw [monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
        exact Finset.prod_congr rfl fun i hi => by rw [ite_eq_left (hdS hi)]
      rw [hp, C_mul_monomial, mul_one, coeff_monomial]
      split_ifs with hdm
      · subst hdm
        rfl
      · rfl
    · obtain ⟨i, hid, hiS⟩ := Finset.not_subset.1 hdS
      have hdm : d ≠ m := fun he => hiS (hm (he ▸ hid))
      have hp : d.prod (fun j k =>
          (if j ∈ S then (X j : MvPolynomial (Fin n) R) else 0) ^ k) = 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero hid (by
          rw [ite_eq_right hiS, zero_pow (Finsupp.mem_support_iff.1 hid)])
      rw [hp, mul_zero, ite_eq_right hdm]
      rfl
  conv_lhs => rw [MvPolynomial.as_sum h, map_sum, coeff_sum]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (mem_support_iff.not.1 hmem |> not_not.1).symm

/-- Evaluating a single Lagrange spike at `(α x, (lagrangeScale α x)⁻¹ * X x)` isolates `X x`. -/
private theorem lagrange_spike_eval {E K : Type*} [Field E] [Field K] [Algebra E K] {n : ℕ}
    {α : Fin n → E} (hα : Function.Injective α) (x i : Fin n) :
    (C (algebraMap E K (lagrangeScale α x)⁻¹) * X x : MvPolynomial (Fin n) K) *
      C (algebraMap E K ((lagrangeBasis α i).eval (α x))) =
      if x = i then X i else 0 := by
  by_cases hxi : x = i
  · subst hxi
    rw [ite_eq_left rfl, lagrangeBasis_eval_self]
    calc
      C (algebraMap E K (lagrangeScale α x)⁻¹) * X x * C (algebraMap E K (lagrangeScale α x))
          = C (algebraMap E K ((lagrangeScale α x)⁻¹ * lagrangeScale α x)) * X x := by
            rw [map_mul, map_mul]
            ring
      _ = X x := by
            rw [inv_mul_cancel₀ (lagrangeScale_ne_zero hα x), map_one, map_one, one_mul]
  · rw [ite_eq_right hxi, lagrangeBasis_eval_ne α hxi, map_zero, map_zero, mul_zero]

/-- Specialize the `2`-spike generator `svGen α 2` into
`MvPolynomial (Fin n) (FractionRing (MvPolynomial (Fin 1 ⊕ Fin 1) E))`, keeping spike `0` as
`svGenFrac α 1` and sending spike `1` to `if u ∈ S then X u else 0` for any `S` with
`S.card ≤ 1`. -/
theorem exists_algHom_svGen_two_spike {E : Type*} [Field E] {n : ℕ}
    {α : Fin n → E} (hα : Function.Injective α) {S : Finset (Fin n)} (hS : S.card ≤ 1) :
    ∃ ψ : MvPolynomial (Fin 2 ⊕ Fin 2) E →ₐ[E]
        MvPolynomial (Fin n) (FractionRing (MvPolynomial (Fin 1 ⊕ Fin 1) E)),
      ∀ u : Fin n, ψ (svGen α 2 u) =
        C (svGenFrac α 1 u) + if u ∈ S then X u else 0 := by
  classical
  let F1 := FractionRing (MvPolynomial (Fin 1 ⊕ Fin 1) E)
  let ψ : MvPolynomial (Fin 2 ⊕ Fin 2) E →ₐ[E] MvPolynomial (Fin n) F1 :=
    MvPolynomial.aeval fun v =>
      match v with
      | Sum.inl k =>
          if k.val = 0 then C (algebraMap (MvPolynomial (Fin 1 ⊕ Fin 1) E) F1 (X (Sum.inl 0)))
          else if hne : S.Nonempty then C (algebraMap E F1 (α hne.choose))
          else 0
      | Sum.inr k =>
          if k.val = 0 then C (algebraMap (MvPolynomial (Fin 1 ⊕ Fin 1) E) F1 (X (Sum.inr 0)))
          else if hne : S.Nonempty then
            C (algebraMap E F1 (lagrangeScale α hne.choose)⁻¹) * X hne.choose
          else 0
  refine ⟨ψ, fun u => ?_⟩
  rw [svGen, map_sum, Fin.sum_univ_two]
  congr 1
  · change ψ (X (Sum.inr 0) * Polynomial.aeval (X (Sum.inl 0)) (lagrangeBasis α u)) =
      C (algebraMap (MvPolynomial (Fin 1 ⊕ Fin 1) E) F1 (svGen α 1 u))
    rw [svGen, Fin.sum_univ_one, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (by simp [ψ]) ?_
    let ι₁ : MvPolynomial (Fin 1 ⊕ Fin 1) E →ₐ[E] MvPolynomial (Fin n) F1 :=
      (IsScalarTower.toAlgHom E F1 (MvPolynomial (Fin n) F1)).comp
        (IsScalarTower.toAlgHom E (MvPolynomial (Fin 1 ⊕ Fin 1) E) F1)
    change ψ (Polynomial.aeval (X (Sum.inl 0)) (lagrangeBasis α u)) =
      ι₁ (Polynomial.aeval (X (Sum.inl 0)) (lagrangeBasis α u))
    rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]
    congr 1
    simp [ψ, ι₁]
  · by_cases hne : S.Nonempty
    · set v₀ := hne.choose
      have hv₀ : v₀ ∈ S := hne.choose_spec
      have hsing : ∀ w, w ∈ S ↔ w = v₀ := fun w =>
        ⟨fun hw => by_contra fun hne_w => by
          have := Finset.card_le_card
            (Finset.insert_subset hw (Finset.singleton_subset_iff.mpr hv₀))
          rw [Finset.card_pair hne_w] at this
          omega, fun h => h ▸ hv₀⟩
      have hpe : ψ (Polynomial.aeval (X (Sum.inl 1)) (lagrangeBasis α u)) =
          C (algebraMap E F1 ((lagrangeBasis α u).eval (α v₀))) := by
        let ιE : E →ₐ[E] MvPolynomial (Fin n) F1 := Algebra.ofId E _
        change ψ (Polynomial.aeval (X (Sum.inl 1)) (lagrangeBasis α u)) =
          ιE ((lagrangeBasis α u).eval (α v₀))
        rw [← Polynomial.aeval_algHom_apply, ← Polynomial.coe_aeval_eq_eval,
          ← Polynomial.aeval_algHom_apply ιE]
        congr 1
        dsimp only [ψ, ιE]
        rw [aeval_X, Algebra.ofId_apply,
          IsScalarTower.algebraMap_apply E F1 (MvPolynomial (Fin n) F1), algebraMap_eq]
        simp [hne, v₀]
      rw [map_mul, show ψ (X (Sum.inr 1)) = C (algebraMap E F1 (lagrangeScale α v₀)⁻¹) * X v₀ by
        simp [ψ, hne, v₀], hpe,
        show (if u ∈ S then (X u : MvPolynomial (Fin n) F1) else 0) =
          if v₀ = u then X u else 0 by by_cases h : u = v₀ <;> simp [hsing, h, Ne.symm]]
      exact lagrange_spike_eval hα v₀ u
    · rw [ite_eq_right (fun hu => hne ⟨u, hu⟩), map_mul, show ψ (X (Sum.inr 1)) = 0 by
        simp [ψ, hne], zero_mul]

/-- Spike-hitting property: any polynomial `h : MvPolynomial (Fin n) K` over a field extension `K`
of `E` having a nonzero monomial `m` with `m.support.card ≤ L` remains nonzero on `svGen α L`. -/
theorem aeval_svGen_ne_zero_of_low_support {E K : Type*} [Field E] [Field K] [Algebra E K]
    {n L : ℕ} {α : Fin n → E} (hα : Function.Injective α)
    {h : MvPolynomial (Fin n) K} {m : Fin n →₀ ℕ}
    (hm : h.coeff m ≠ 0) (hsupp : m.support.card ≤ L) :
    MvPolynomial.aeval (fun i => MvPolynomial.map (algebraMap E K) (svGen α L i)) h ≠ 0 := by
  classical
  set S : Finset (Fin n) := m.support
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let σ : Fin L ⊕ Fin L → MvPolynomial (Fin n) K := fun v =>
    match v with
    | Sum.inl j =>
        if hj : j.val < S.card then C (algebraMap E K (α (e ⟨j.val, hj⟩).val)) else 0
    | Sum.inr j =>
        if hj : j.val < S.card then
          C (algebraMap E K (lagrangeScale α (e ⟨j.val, hj⟩).val)⁻¹) * X (e ⟨j.val, hj⟩).val
        else 0
  have hcoord : ∀ i : Fin n,
      MvPolynomial.aeval σ (MvPolynomial.map (algebraMap E K) (svGen α L i)) =
        if i ∈ S then X i else 0 := by
    intro i
    simp only [svGen, map_sum, map_mul, map_X, aeval_X]
    have hterm : ∀ j : Fin L,
        σ (Sum.inr j) * MvPolynomial.aeval σ (MvPolynomial.map (algebraMap E K)
          (Polynomial.aeval (X (Sum.inl j)) (lagrangeBasis α i))) =
          if hj : j.val < S.card then if (e ⟨j.val, hj⟩).val = i then X i else 0 else 0 := by
      intro j
      by_cases hj : j.val < S.card
      · rw [dite_eq_left hj]
        set x : Fin n := (e ⟨j.val, hj⟩).val
        have hpeval : MvPolynomial.aeval σ (MvPolynomial.map (algebraMap E K)
            (Polynomial.aeval (X (Sum.inl j)) (lagrangeBasis α i))) =
            C (algebraMap E K ((lagrangeBasis α i).eval (α x))) := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
            map_sum, map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [map_mul, map_pow, algebraMap_eq, map_C, map_X, aeval_C,
            aeval_X, σ, dite_eq_left hj, x]
        rw [hpeval]
        simp only [σ, dite_eq_left hj]
        exact lagrange_spike_eval hα x i
      · simp only [σ, dite_eq_right hj, zero_mul]
    simp_rw [hterm]
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      let k₀ : Fin S.card := e.symm ⟨i, hi⟩
      let j₀ : Fin L := ⟨k₀.val, lt_of_lt_of_le k₀.isLt hsupp⟩
      rw [Finset.sum_eq_single j₀]
      · simp [j₀, k₀]
      · intro j _ hjne
        by_cases hj : j.val < S.card
        · rw [dite_eq_left hj, ite_eq_right]
          intro heq
          apply hjne
          ext
          have hkeq : (⟨j.val, hj⟩ : Fin S.card) = k₀ :=
            e.injective (Subtype.ext (by simpa only [k₀, Equiv.apply_symm_apply] using heq))
          exact congrArg (fun x : Fin S.card => x.val) hkeq
        · rw [dite_eq_right hj]
      · intro habs
        exact absurd (Finset.mem_univ j₀) habs
    · rw [ite_eq_right hi]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hj heq
      · exact absurd (heq ▸ (e ⟨j.val, hj⟩).property) hi
      · rfl
      · rfl
  intro hzero
  have hcomp : MvPolynomial.aeval σ
      (MvPolynomial.aeval (fun i => MvPolynomial.map (algebraMap E K) (svGen α L i)) h) =
      MvPolynomial.aeval (fun i : Fin n => if i ∈ S then (X i : MvPolynomial (Fin n) K) else 0) h :=
    by
      rw [← AlgHom.comp_apply]
      congr 1
      ext i
      simp only [AlgHom.comp_apply, aeval_X, hcoord]
  have hc := coeff_kill_outside S h (Subset.refl S)
  rw [← hcomp, hzero, map_zero] at hc
  exact hm hc.symm

/-! ### Explicit Irreducible Quadratic over `ZMod 2` -/

/-- Explicit irreducible quadratic `X ^ 2 + X + 1 ∈ (ZMod 2)[X]` constructing `𝔽₄`. -/
@[expose] noncomputable def f2Quad : (ZMod 2)[X] := Polynomial.X ^ 2 + Polynomial.X + 1

/-- Irreducibility of `f2Quad = X ^ 2 + X + 1` over `ZMod 2`. -/
theorem irreducible_f2Quad : Irreducible f2Quad := by
  have hdeg : f2Quad.natDegree = 2 := by
    unfold f2Quad
    compute_degree!
  have hne : f2Quad ≠ 0 := fun h => by
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega
  have hroot : ∀ a : ZMod 2, f2Quad.eval a ≠ 0 := fun a => by
    simp only [f2Quad, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    fin_cases a <;> decide
  have hunit : ∀ r : (ZMod 2)[X], r ≠ 0 → r.natDegree = 0 → IsUnit r := fun r hr h0 => by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h =>
      hr (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h, map_zero]))
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro p q hpq
  have hpne : p ≠ 0 := fun h => hne (by rw [hpq, h, zero_mul])
  have hqne : q ≠ 0 := fun h => hne (by rw [hpq, h, mul_zero])
  have hsum : p.natDegree + q.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hpne hqne, ← hpq, hdeg]
  by_cases hp0 : p.natDegree = 0
  · exact Or.inl (hunit p hpne hp0)
  · by_cases hq0 : q.natDegree = 0
    · exact Or.inr (hunit q hqne hq0)
    · have hp1 : p.natDegree = 1 := by omega
      have hlc : p.coeff 1 ≠ 0 := by
        rw [← hp1]
        exact Polynomial.leadingCoeff_ne_zero.mpr hpne
      refine absurd (a := f2Quad.eval (-(p.coeff 0) * (p.coeff 1)⁻¹) = 0) ?_ (hroot _)
      rw [hpq, Polynomial.eval_mul]
      conv_lhs =>
        arg 1
        arg 2
        rw [Polynomial.eq_X_add_C_of_natDegree_le_one hp1.le]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hz : p.coeff 1 * (-(p.coeff 0) * (p.coeff 1)⁻¹) + p.coeff 0 = 0 := by
        rw [neg_mul, mul_neg, mul_comm (p.coeff 0), ← mul_assoc, mul_inv_cancel₀ hlc, one_mul,
          neg_add_cancel]
      rw [hz, zero_mul]

end Cslib.Circuits.Arithmetic.SumROABPPit
