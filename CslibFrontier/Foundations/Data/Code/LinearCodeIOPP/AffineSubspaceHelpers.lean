/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CountingHelpers
import Mathlib.Data.Finset.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared linear-algebra, puncturing, and slicing helpers for affine-subspace MCA and tensor codes

Provides reusable helpers shared across the dimension-independent affine-subspace MCA, list-decoding
puncturing induction, and 2D tensor-code soundness theorems:

* `card_proper_submodule_le`: every proper subspace of `F^m` has cardinality at most `|F|^(m - 1)`.
* `card_affine_roots_le_one`: nontrivial affine equation `a + t * b = 0` has at most one root.
* `affineEval_mem_of_mem`, `hammingDist_affineEval_le_of_isAffineCorrAgree`,
  `affineEvalSubmodule`, `affineEval_zero_single`, `affineEval_sub_zero`: linear-algebraic
  invariants of `affineEval` and its codeword-direction submodule outside an error set `E`.
* `punctureLinear_injOn`, `minDist_punctureLinear_sub`: injectivity and minimum-distance stability
  of `Cslib.Code.punctureLinear` when puncturing `< d` coordinates.
* `lt_of_cubic_gap`, `sq_gap_of_cubic_gap`, `curveMcaBound_line_nonneg`: elementary cubic-gap
  consequences shared across Theorems 5 and 6.
* `puncturing_params_mono`: monotonicity of the cubic gap, Johnson list-size bound, and affine-line
  MCA bound under puncturing at `k ≤ e` coordinates.
* `mem_tensorCode_of_many_cols_mem`: tensor-code extension lemma from `> n₂ - d₂` valid columns.
* `card_prod_eq_sum_slice`: fiber-sum cardinality identity for finite subsets of a product.

## Main results

* `Cslib.Code.LinearCodeIOPP.card_proper_submodule_le`: cardinality upper bound for proper
  subspaces of `Fin m → F`.
* `Cslib.Code.LinearCodeIOPP.card_affine_roots_le_one`: root bound for nontrivial affine equations.
* `Cslib.Code.LinearCodeIOPP.affineEvalSubmodule`: submodule of directions whose homogeneous
  `affineEval` matches some codeword outside an error set `E`.
* `Cslib.Code.LinearCodeIOPP.punctureLinear_injOn`,
  `Cslib.Code.LinearCodeIOPP.minDist_punctureLinear_sub`: injectivity and minimum distance under
  coordinate puncturing.
* `Cslib.Code.LinearCodeIOPP.puncturing_params_mono`: puncturing invariance and monotonicity of
  `curveMcaBound` and `johnsonListBound`.
* `Cslib.Code.LinearCodeIOPP.mem_tensorCode_of_many_cols_mem`: tensor-code column extension lemma.
* `Cslib.Code.LinearCodeIOPP.card_prod_eq_sum_slice`: product-subset fiber-slicing identity.
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- A proper `F`-submodule `W < (Fin m → F)` over a finite field `F` has cardinality at most
`|F| ^ (m - 1)`. -/
theorem card_proper_submodule_le {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : 1 ≤ m) (W : Submodule F (Fin m → F)) (hW : W ≠ ⊤)
    (S : Finset (Fin m → F)) (hSW : ∀ x ∈ S, x ∈ W) :
    S.card ≤ (Fintype.card F) ^ (m - 1) := by
  classical
  have hlt : Module.finrank F W < Module.finrank F (Fin m → F) := by
    have := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hW)
    rwa [finrank_top] at this
  have hfin : Module.finrank F (Fin m → F) = m := Module.finrank_fin_fun F
  rw [hfin] at hlt
  have hcardW : Fintype.card W = (Fintype.card F) ^ (Module.finrank F W) :=
    Module.card_eq_pow_finrank (K := F) (V := W)
  have hcard_le : S.card ≤ Fintype.card W := by
    have hinj :
        Function.Injective (fun p : {x // x ∈ S} => (⟨p.val, hSW p.val p.property⟩ : W)) := by
      intro a b hab
      exact Subtype.ext (Subtype.mk.inj hab)
    have := Fintype.card_le_of_injective _ hinj
    simpa only [Fintype.card_coe] using this
  have hpow : (Fintype.card F) ^ (Module.finrank F W) ≤ (Fintype.card F) ^ (m - 1) :=
    Nat.pow_le_pow_right Fintype.card_pos (by omega)
  omega

/-- Over a field `F`, if `(a, b) ≠ (0, 0)`, then `{t : F | a + t * b = 0}` has size at most `1`. -/
theorem card_affine_roots_le_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a b : F} (hne : a ≠ 0 ∨ b ≠ 0) :
    (Finset.univ.filter (fun t : F => a + t * b = 0)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t₁ ht₁ t₂ ht₂
  have h1 : a + t₁ * b = 0 := (Finset.mem_filter.mp ht₁).2
  have h2 : a + t₂ * b = 0 := (Finset.mem_filter.mp ht₂).2
  have hdiff : (t₁ - t₂) * b = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.mp hdiff with hsub | hb0
  · exact sub_eq_zero.mp hsub
  · exfalso
    rcases hne with ha | hb
    · rw [hb0, mul_zero, add_zero] at h1
      exact ha h1
    · exact hb hb0

/-- Every affine combination of codewords of `C` lies in `C`. -/
theorem affineEval_mem_of_mem {F ι : Type*} [Field F] {C : Submodule F (ι → F)} {m : ℕ}
    {v₀ : ι → F} {v : Fin m → ι → F} (hv₀ : v₀ ∈ C) (hv : ∀ j, v j ∈ C) (x : Fin m → F) :
    affineEval v₀ v x ∈ C := by
  have heq : affineEval v₀ v x = v₀ + ∑ j : Fin m, (x j) • v j := by
    ext i
    simp only [affineEval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact C.add_mem hv₀ (C.sum_mem (fun j _ => C.smul_mem _ (hv j)))

/-- Affine correlated agreement of `(u₀, u)` with `(v₀, v)` implies every point on the affine
subspace is within Hamming distance `e` of the corresponding codeword `affineEval v₀ v x`. -/
theorem hammingDist_affineEval_le_of_isAffineCorrAgree {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] {C : Submodule F (ι → F)} {e m : ℕ}
    {u₀ : ι → F} {u : Fin m → ι → F} {v₀ : ι → F} {v : Fin m → ι → F}
    (haff : IsAffineCorrAgree C e u₀ u v₀ v) (x : Fin m → F) :
    hammingDist (affineEval u₀ u x) (affineEval v₀ v x) ≤ e := by
  have hsub : Finset.univ.filter (fun i : ι => affineEval u₀ u x i ≠ affineEval v₀ v x i) ⊆
      Finset.univ.filter (fun i : ι => u₀ i ≠ v₀ i ∨ ∃ j, u j i ≠ v j i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hall
    push Not at hall
    apply hi
    simp only [affineEval, hall.1]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by rw [hall.2 j])
  exact le_trans (Finset.card_le_card hsub) haff.2.2

/-- Evaluating homogeneous `affineEval 0 u` on a standard basis vector `Pi.single j 1` recovers
the `j`-th generator `u j`. -/
private lemma affineEval_zero_single {F ι : Type*} [Field F] {m : ℕ}
    (u : Fin m → ι → F) (j : Fin m) :
    affineEval 0 u (Pi.single j (1 : F)) = u j := by
  ext i
  simp only [affineEval, Pi.zero_apply, zero_add, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Difference of two affine evaluations equals the homogeneous evaluation on the difference. -/
theorem affineEval_sub_zero {F ι : Type*} [Field F] {m : ℕ}
    (u₀ : ι → F) (u : Fin m → ι → F) (x y : Fin m → F) :
    affineEval 0 u (x - y) = affineEval u₀ u x - affineEval u₀ u y := by
  ext i
  simp only [affineEval, Pi.zero_apply, zero_add, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

/-- Homogeneous affine evaluation at `0` vanishes identically. -/
theorem affineEval_zero_zero {F ι : Type*} [Field F] {m : ℕ}
    (u : Fin m → ι → F) (i : ι) :
    affineEval 0 u 0 i = 0 := by
  simp only [affineEval, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]

/-- Homogeneous affine evaluation is additive in the direction vector. -/
theorem affineEval_zero_add {F ι : Type*} [Field F] {m : ℕ}
    (u : Fin m → ι → F) (y₁ y₂ : Fin m → F) (i : ι) :
    affineEval 0 u (y₁ + y₂) i = affineEval 0 u y₁ i + affineEval 0 u y₂ i := by
  simp only [affineEval, Pi.add_apply, Pi.zero_apply, zero_add, add_mul, Finset.sum_add_distrib]

/-- Homogeneous affine evaluation is scalar-homogeneous in the direction vector. -/
theorem affineEval_zero_smul {F ι : Type*} [Field F] {m : ℕ}
    (u : Fin m → ι → F) (a : F) (y : Fin m → F) (i : ι) :
    affineEval 0 u (a • y) i = a * affineEval 0 u y i := by
  simp only [affineEval, Pi.smul_apply, smul_eq_mul, zero_add, Pi.zero_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Submodule of directions `y : Fin m → F` whose homogeneous evaluation `affineEval 0 u y`
agrees with some codeword of `C` outside an exception coordinate set `E`. -/
@[expose] def affineEvalSubmodule {F ι : Type*} [Field F] {m : ℕ}
    (C : Submodule F (ι → F)) (u : Fin m → ι → F) (E : Finset ι) :
    Submodule F (Fin m → F) where
  carrier := {y | ∃ w ∈ C, ∀ i, i ∉ E → affineEval 0 u y i = w i}
  zero_mem' := ⟨0, C.zero_mem, fun i _ => affineEval_zero_zero u i⟩
  add_mem' := fun ⟨w₁, hw₁, heq₁⟩ ⟨w₂, hw₂, heq₂⟩ =>
    ⟨w₁ + w₂, C.add_mem hw₁ hw₂, fun i hi =>
      (affineEval_zero_add u _ _ i).trans (congrArg₂ (· + ·) (heq₁ i hi) (heq₂ i hi))⟩
  smul_mem' := fun a _ ⟨w, hw, heq⟩ =>
    ⟨a • w, C.smul_mem a hw, fun i hi =>
      (affineEval_zero_smul u a _ i).trans (congrArg (a * ·) (heq i hi))⟩

/-- When `E = ∅`, `y ∈ affineEvalSubmodule C u ∅` iff `affineEval 0 u y ∈ C`. -/
theorem mem_affineEvalSubmodule_empty_iff {F ι : Type*} [Field F] {m : ℕ}
    {C : Submodule F (ι → F)} {u : Fin m → ι → F} {y : Fin m → F} :
    y ∈ affineEvalSubmodule C u ∅ ↔ affineEval 0 u y ∈ C := by
  constructor
  · rintro ⟨w, hw, heq⟩
    have hfun : affineEval 0 u y = w := funext (fun i => heq i (Finset.notMem_empty i))
    rwa [hfun]
  · intro hy
    exact ⟨affineEval 0 u y, hy, fun _ _ => rfl⟩

/-- If `affineEvalSubmodule C u E = ⊤` and `vstar ∈ C` agrees with `affineEval u₀ u xstar` outside
`E`, then `(u₀, u)` admits affine correlated agreement with codewords `(v₀, v)` agreeing with
`(u₀, u)` outside `E` (hence with joint disagreement at most `E.card`). -/
theorem isAffineCorrAgree_of_evalSubspace_top {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {m : ℕ} {u₀ : ι → F} {u : Fin m → ι → F}
    {E : Finset ι} {xstar : Fin m → F} {vstar : ι → F}
    (hvstar : vstar ∈ C) (hagree : ∀ i, i ∉ E → affineEval u₀ u xstar i = vstar i)
    (htop : affineEvalSubmodule C u E = ⊤) :
    ∃ v₀ v, IsAffineCorrAgree C E.card u₀ u v₀ v ∧
      ∀ i, i ∉ E → v₀ i = u₀ i ∧ ∀ j, v j i = u j i := by
  classical
  have hbasis : ∀ j : Fin m, ∃ w ∈ C, ∀ i, i ∉ E → u j i = w i := by
    intro j
    have hmem : (Pi.single j (1 : F) : Fin m → F) ∈ affineEvalSubmodule C u E := by
      rw [htop]
      trivial
    rcases hmem with ⟨w, hwC, hweq⟩
    refine ⟨w, hwC, fun i hi => ?_⟩
    simpa only [affineEval_zero_single] using hweq i hi
  choose v hvC hveq using hbasis
  have hxstar_W : xstar ∈ affineEvalSubmodule C u E := by
    rw [htop]
    trivial
  rcases hxstar_W with ⟨wx, hwxC, hwxeq⟩
  let v₀ : ι → F := vstar - wx
  have hv₀_eq : ∀ i, i ∉ E → v₀ i = u₀ i := by
    intro i hi
    have h1 := hagree i hi
    have h2 := hwxeq i hi
    simp only [affineEval, Pi.zero_apply, zero_add] at h1 h2
    simp only [v₀, Pi.sub_apply]
    linear_combination h2 - h1
  refine ⟨v₀, v, ⟨C.sub_mem hvstar hwxC, hvC, ?_⟩,
    fun i hi => ⟨hv₀_eq i hi, fun j => (hveq j i hi).symm⟩⟩
  have hsub : Finset.univ.filter (fun i : ι => u₀ i ≠ v₀ i ∨ ∃ j, u j i ≠ v j i) ⊆ E := by
    intro i hi
    by_contra hiE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with hu₀ | ⟨j, huj⟩
    · exact hu₀ (hv₀_eq i hiE).symm
    · exact huj (hveq j i hiE)
  exact Finset.card_le_card hsub

/-- Radial-line double-counting lower bound over a finite field `F`: for any subset `G ⊆ F^m` and
basepoint `xstar`, the sum of radial-line intersection counts through `xstar` is at least
`(|F| - 1) * |G|`. -/
theorem card_radial_lines_lower_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (xstar : Fin m → F) (G : Finset (Fin m → F)) :
    (Fintype.card F - 1) * G.card ≤
      ∑ y : Fin m → F, (Finset.univ.filter (fun t : F => xstar + t • y ∈ G)).card := by
  have hswap : ∑ y : Fin m → F, (Finset.univ.filter (fun t : F => xstar + t • y ∈ G)).card =
      ∑ t : F, (Finset.univ.filter (fun y : Fin m → F => xstar + t • y ∈ G)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hnonzero : ∀ t : F, t ≠ 0 →
      (Finset.univ.filter (fun y : Fin m → F => xstar + t • y ∈ G)).card = G.card := by
    intro t ht
    refine Finset.card_bij (fun y _ => xstar + t • y)
      (fun _ hy => (Finset.mem_filter.mp hy).2)
      (fun _ _ _ _ heq => smul_right_injective (Fin m → F) ht (add_left_cancel heq)) ?_
    intro z hz
    refine ⟨t⁻¹ • (z - xstar), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]
      exact hz
    · rw [smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]
  calc (Fintype.card F - 1) * G.card
      = (Finset.univ.erase (0 : F)).card * G.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    _ = ∑ t ∈ Finset.univ.erase (0 : F),
          (Finset.univ.filter (fun y : Fin m → F => xstar + t • y ∈ G)).card := by
        rw [Finset.sum_congr rfl (fun t ht => hnonzero t (Finset.ne_of_mem_erase ht)),
          Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ t : F, (Finset.univ.filter (fun y : Fin m → F => xstar + t • y ∈ G)).card :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-- Puncturing a linear code `C` of minimum distance at least `d` at strictly fewer than `d`
coordinates `E` is injective on `C`. -/
theorem punctureLinear_injOn {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d : ℕ} (E : Finset ι)
    (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F))) (hEd : E.card < d)
    {c₁ c₂ : ι → F} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (heq : LinearMap.funLeft F F (Subtype.val : {i : ι // i ∉ E} → ι) c₁ =
      LinearMap.funLeft F F (Subtype.val : {i : ι // i ∉ E} → ι) c₂) :
    c₁ = c₂ := by
  by_contra hne
  have hd_le := le_hammingDist_zero_of_le_minDist hmin (C.sub_mem hc₁ hc₂) (sub_ne_zero.mpr hne)
  have hsub : Finset.univ.filter (fun i : ι => (c₁ - c₂) i ≠ 0) ⊆ E := by
    intro i hi
    by_contra hiE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, sub_ne_zero] at hi
    exact hi (congr_fun heq ⟨i, hiE⟩)
  have hle : hammingDist (c₁ - c₂) 0 ≤ E.card := Finset.card_le_card hsub
  omega

/-- Puncturing a linear code `C` at a set `E` of coordinates lowers its minimum distance by at
most `E.card`. -/
theorem minDist_punctureLinear_sub {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    [DecidableEq ι] {C : Submodule F (ι → F)} {d : ℕ} (E : Finset ι)
    (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F))) :
    ((d - E.card : ℕ) : ℕ∞) ≤
      minDist (punctureLinear C (Subtype.val : {i : ι // i ∉ E} → ι) :
        Set ({i : ι // i ∉ E} → F)) := by
  classical
  have hpunc := minDist_le_minDist_puncture_add (C : Set (ι → F))
    (Subtype.val : {i : ι // i ∉ E} → ι)
  rw [← coe_punctureLinear] at hpunc
  have hcompl : Finset.univ \ Finset.univ.image (Subtype.val : {i : ι // i ∉ E} → ι) = E := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, Subtype.exists,
      not_exists]
    exact ⟨fun h => by_contra fun hi => h i hi rfl, fun hi x hx hxi => hx (hxi ▸ hi)⟩
  rw [hcompl] at hpunc
  have hle : (d : ℕ∞) ≤
      minDist (punctureLinear C (Subtype.val : {i : ι // i ∉ E} → ι) :
        Set ({i : ι // i ∉ E} → F)) + (E.card : ℕ∞) :=
    hmin.trans hpunc
  cases hm : minDist (punctureLinear C (Subtype.val : {i : ι // i ∉ E} → ι) :
      Set ({i : ι // i ∉ E} → F)) with
  | top => exact le_top
  | coe m =>
    rw [hm, ← Nat.cast_add, Nat.cast_le] at hle
    exact Nat.cast_le.mpr (by omega)

/-- Strict cubic proximity gap `(1 - e/n)^3 > 1 - d/n` implies `e < d`. -/
theorem lt_of_cubic_gap {n d e : ℕ} (hn : 0 < n) (he : e ≤ n)
    (hη : 0 < (1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n)) : e < d := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_contra hge
  push Not at hge
  have hde : (d : ℝ) / n ≤ (e : ℝ) / n :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hge) hn_pos.le
  have h1me_nn : 0 ≤ 1 - (e : ℝ) / n := by
    have : (e : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr he)
    linarith
  have h1me_le1 : 1 - (e : ℝ) / n ≤ 1 := by
    have : 0 ≤ (e : ℝ) / n := by positivity
    linarith
  have hpow : (1 - (e : ℝ) / n) ^ 3 ≤ 1 - (e : ℝ) / n := by
    have : (1 - (e : ℝ) / n) ^ 3 = (1 - (e : ℝ) / n) * (1 - (e : ℝ) / n) ^ 2 := by ring
    rw [this]
    exact mul_le_of_le_one_right h1me_nn (pow_le_one₀ h1me_nn h1me_le1)
  linarith

/-- Strict cubic proximity gap `(1 - e/n)^3 > 1 - d/n` implies the quadratic Johnson gap
`(1 - e/n)^2 > 1 - d/n`. -/
theorem sq_gap_of_cubic_gap {n d e : ℕ} (hn : 0 < n)
    (hη : 0 < (1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n)) :
    0 < (1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1me_le1 : 1 - (e : ℝ) / n ≤ 1 := by
    have : 0 ≤ (e : ℝ) / n := by positivity
    linarith
  have hpow : (1 - (e : ℝ) / n) ^ 3 ≤ (1 - (e : ℝ) / n) ^ 2 := by
    have : (1 - (e : ℝ) / n) ^ 3 = (1 - (e : ℝ) / n) ^ 2 * (1 - (e : ℝ) / n) := by ring
    rw [this]
    exact mul_le_of_le_one_right (sq_nonneg _) h1me_le1
  linarith

/-- Nonnegativity of the affine-line MCA bound `curveMcaBound n d 1 1 (n - e)`. -/
theorem curveMcaBound_line_nonneg {n d e : ℕ} (hn : 0 < n) (he : e ≤ n)
    (hη : 0 < (1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n)) :
    0 ≤ curveMcaBound n d 1 1 (n - e) := by
  unfold curveMcaBound
  rw [unitWeight_gap_eq hn he]
  positivity

private lemma puncture_ratio_eq {n a k : ℕ} (hn : 0 < n) (hkn : k < n) (hka : k ≤ a) (han : a ≤ n) :
    1 - ((a - k : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) =
      (1 - (a : ℝ) / (n : ℝ)) / (((n - k : ℕ) : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn'_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 1 - ((a - k : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) =
      ((n : ℝ) - (a : ℝ)) / ((n - k : ℕ) : ℝ) := by
    rw [one_sub_natDiv_eq_sub_div (by omega) (by omega),
      show n - k - (a - k) = n - a by omega, Nat.cast_sub han]
  rw [h1, one_sub_natDiv_eq_sub_div hn han, Nat.cast_sub han]
  field_simp [hn_pos.ne', hn'_pos.ne']

private lemma puncture_pow_gap_mono {x y s : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hs_pos : 0 < s) (hs_le1 : s ≤ 1) (hy_nn : 0 ≤ y) (hgap : 0 < x ^ p - y) :
    x ^ p - y ≤ (x / s) ^ p - y / s := by
  have hsp_pos : 0 < s ^ p := pow_pos hs_pos p
  have hsp_le1 : s ^ p ≤ 1 := pow_le_one₀ hs_pos.le hs_le1
  have hsp1_le1 : s ^ (p - 1) ≤ 1 := pow_le_one₀ hs_pos.le hs_le1
  have hsp_split : s ^ p = s * s ^ (p - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ']
  have hident : (x / s) ^ p - y / s = (x ^ p - y * s ^ (p - 1)) / s ^ p := by
    rw [div_pow, hsp_split]
    field_simp [hs_pos.ne', (pow_pos hs_pos (p - 1)).ne']
  rw [hident, le_div_iff₀ hsp_pos]
  have h1 : (x ^ p - y) * s ^ p ≤ x ^ p - y := mul_le_of_le_one_right hgap.le hsp_le1
  have h2 : y * s ^ (p - 1) ≤ y := mul_le_of_le_one_right hy_nn hsp1_le1
  linarith

/-- Monotonicity of the cubic gap, Johnson list bound, and line MCA bound under puncturing at a
subset `E` of size `k ≤ e` (so `n' = n - k`, `d' = d - k`, `e' = e - k`). -/
theorem puncturing_params_mono {n d e k : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) (he : e ≤ n) (hke : k ≤ e) (hkn : k < n)
    (hη : 0 < (1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n)) :
    let n' := n - k
    let d' := d - k
    let e' := e - k
    0 < n' ∧ 0 < d' ∧ d' ≤ n' ∧ e' ≤ n' ∧
    (1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n) ≤
      (1 - (e' : ℝ) / n') ^ 3 - (1 - (d' : ℝ) / n') ∧
    curveMcaBound n' d' 1 1 (n' - e') ≤ curveMcaBound n d 1 1 (n - e) ∧
    johnsonListBound n' d' e' ≤ johnsonListBound n d e := by
  intro n' d' e'
  have _ := hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn'_pos_nat : 0 < n' := by omega
  have hn'_pos : (0 : ℝ) < n' := Nat.cast_pos.mpr hn'_pos_nat
  have hed : e < d := lt_of_cubic_gap hn he hη
  have hd'_pos_nat : 0 < d' := by omega
  have hdn' : d' ≤ n' := by omega
  have hen' : e' ≤ n' := by omega
  have hkd : k ≤ d := by omega
  set s := (n' : ℝ) / (n : ℝ)
  have hs_le1 : s ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (Nat.sub_le n k))
  have hs_pos : 0 < s := div_pos hn'_pos hn_pos
  have hratio_e : 1 - (e' : ℝ) / n' = (1 - (e : ℝ) / n) / s :=
    puncture_ratio_eq hn hkn hke he
  have hratio_d : 1 - (d' : ℝ) / n' = (1 - (d : ℝ) / n) / s :=
    puncture_ratio_eq hn hkn hkd hdn
  have h1md_nn : 0 ≤ 1 - (d : ℝ) / n := by
    have : (d : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hdn)
    linarith
  have hη_mono : (1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n) ≤
      (1 - (e' : ℝ) / n') ^ 3 - (1 - (d' : ℝ) / n') := by
    rw [hratio_e, hratio_d]
    exact puncture_pow_gap_mono (by omega : 1 ≤ 3) hs_pos hs_le1 h1md_nn hη
  have hδ_mono : (d' : ℝ) / n' ≤ (d : ℝ) / n := by
    have h1 : 1 - (d : ℝ) / n ≤ 1 - (d' : ℝ) / n' := by
      rw [hratio_d, le_div_iff₀ hs_pos]
      exact mul_le_of_le_one_right h1md_nn hs_le1
    linarith
  have hη₂_pos : 0 < (1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n) := sq_gap_of_cubic_gap hn hη
  have hη₂_mono : (1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n) ≤
      (1 - (e' : ℝ) / n') ^ 2 - (1 - (d' : ℝ) / n') := by
    rw [hratio_e, hratio_d]
    exact puncture_pow_gap_mono (by omega : 1 ≤ 2) hs_pos hs_le1 h1md_nn hη₂_pos
  have hM_mono : curveMcaBound n' d' 1 1 (n' - e') ≤ curveMcaBound n d 1 1 (n - e) := by
    unfold curveMcaBound
    rw [unitWeight_gap_eq hn'_pos_nat hen', unitWeight_gap_eq hn he]
    refine add_le_add_right ?_ _
    have hnum_le : 2 * ((d' : ℝ) / n') * (1 : ℕ) * ((1 * n' - (n' - e') + 1 : ℕ) : ℝ) +
        2 * ((1 : ℕ) + 1 : ℝ) * ((1 : ℕ) + 2 : ℝ) ≤
        2 * ((d : ℝ) / n) * (1 : ℕ) * ((1 * n - (n - e) + 1 : ℕ) : ℝ) +
        2 * ((1 : ℕ) + 1 : ℝ) * ((1 : ℕ) + 2 : ℝ) := by
      rw [show 1 * n' - (n' - e') + 1 = e' + 1 by omega,
        show 1 * n - (n - e) + 1 = e + 1 by omega]
      have hmul : ((d' : ℝ) / n') * ((e' + 1 : ℕ) : ℝ) ≤ ((d : ℝ) / n) * ((e + 1 : ℕ) : ℝ) :=
        mul_le_mul hδ_mono (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _) (by positivity)
      push_cast at hmul ⊢
      linarith
    exact (div_le_div_of_nonneg_right hnum_le (lt_of_lt_of_le hη hη_mono).le).trans
      (div_le_div_of_nonneg_left (by positivity) hη hη_mono)
  have hJ_mono : johnsonListBound n' d' e' ≤ johnsonListBound n d e := by
    unfold johnsonListBound
    exact (div_le_div_of_nonneg_right hδ_mono (lt_of_lt_of_le hη₂_pos hη₂_mono).le).trans
      (div_le_div_of_nonneg_left (by positivity) hη₂_pos hη₂_mono)
  exact ⟨hn'_pos_nat, hd'_pos_nat, hdn', hen', hη_mono, hM_mono, hJ_mono⟩

/-- Tensor-code extension lemma: if every row of `U` lies in `C₂` (with `d₂ ≤ minDist C₂`) and
strictly more than `n₂ - d₂` columns of `U` lie in `C₁`, then `U ∈ tensorCode C₁ C₂`. -/
theorem mem_tensorCode_of_many_cols_mem {F ι₁ ι₂ : Type*} [Field F]
    [Fintype ι₂] [DecidableEq F]
    {C₁ : Submodule F (ι₁ → F)} {C₂ : Submodule F (ι₂ → F)} {d₂ : ℕ}
    (hmin₂ : (d₂ : ℕ∞) ≤ minDist (C₂ : Set (ι₂ → F)))
    (U : ι₁ → ι₂ → F) (hrows : ∀ i₁, U i₁ ∈ C₂)
    (K : Finset ι₂) (hK : Fintype.card ι₂ - d₂ < K.card)
    (hcols : ∀ k ∈ K, (fun i₁ => U i₁ k) ∈ C₁) :
    U ∈ tensorCode C₁ C₂ := by
  classical
  refine ⟨hrows, fun j => ?_⟩
  let res : C₂ →ₗ[F] ({k // k ∈ K} → F) :=
    { toFun := fun c k => c.val k.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_inj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    apply Subtype.ext
    by_contra hne
    have hd : d₂ ≤ hammingDist c.val 0 :=
      le_hammingDist_zero_of_le_minDist hmin₂ c.property hne
    have hsub : Finset.univ.filter (fun i₂ : ι₂ => c.val i₂ ≠ 0) ⊆ Kᶜ := by
      intro i₂ hi₂
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hi₂ ⊢
      intro hi₂K
      exact hi₂ (congr_fun hc ⟨i₂, hi₂K⟩)
    have hle : hammingDist c.val 0 ≤ Fintype.card ι₂ - K.card := by
      rw [hammingDist]
      calc (Finset.univ.filter (fun i₂ : ι₂ => c.val i₂ ≠ (0 : ι₂ → F) i₂)).card
          ≤ (Kᶜ).card := Finset.card_le_card hsub
        _ = Fintype.card ι₂ - K.card := by rw [Finset.card_compl]
    have hKle : K.card ≤ Fintype.card ι₂ := Finset.card_le_univ K
    omega
  obtain ⟨extMap, hext⟩ := res.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hres_inj)
  have hcol_eq : (fun i₁ => U i₁ j) =
      ∑ k : {k // k ∈ K}, ((extMap (Pi.single k (1 : F))).val j) • (fun i₁ => U i₁ k.val) := by
    ext i₁
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hrec : extMap (res ⟨U i₁, hrows i₁⟩) = ⟨U i₁, hrows i₁⟩ := by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
        LinearMap.congr_fun hext ⟨U i₁, hrows i₁⟩
    have hval : U i₁ j = (extMap (res ⟨U i₁, hrows i₁⟩)).val j := by rw [hrec]
    rw [hval]
    have hdecomp : res ⟨U i₁, hrows i₁⟩ =
        ∑ k : {k // k ∈ K}, (U i₁ k.val) • Pi.single k (1 : F) := by
      ext k
      simp only [res, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    rw [hdecomp, map_sum]
    simp only [Submodule.coe_sum, Finset.sum_apply, map_smul, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [hcol_eq]
  exact C₁.sum_mem (fun k _ => C₁.smul_mem _ (hcols k.val k.property))

/-- Fiber-slicing cardinality identity for a `Finset` in a finite product `α × β`. -/
theorem card_prod_eq_sum_slice {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (Acc : Finset (α × β)) :
    Acc.card = ∑ a : α, (Finset.univ.filter (fun b : β => (a, b) ∈ Acc)).card :=
  card_eq_sum_equiv_slice (Equiv.refl _) Acc

end Cslib.Code.LinearCodeIOPP
