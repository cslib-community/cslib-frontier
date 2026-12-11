/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.Defs
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Square `F₂` Punctured-Justesen Linear Girth Family

Constructs an explicit infinite family of square binary matrices `M ∈ F₂^{n × n}` of block length
`n = 15 * j * 2^(3*j - 3)` (`j ≥ 25`) with systematic matroid girth `g(M_M) ≥ (7 / 600) * n`
(hence `> n / 90`), via a punctured rate-`1/2` binary Justesen concatenation [Justesen1972] of a
systematic Reed–Solomon outer code over `GF(2^(3j))` with punctured Wozencraft inner blocks.
Combined with the field-independent depth-2 and depth-3 wire lower bounds, this yields explicit
unconditional superlinear lower bounds [GalHansenKouckyPudlakViola2013].

## Main results

* `Cslib.Circuits.Linear.MatroidGirthLB.explicit_punctured_justesen_girth`: for every `j ≥ 25` and
  `n = 15 * j * 2^(3*j - 3)`, constructs an explicit square binary matrix `M ∈ F₂^{n × n}` with
  `(7 * n) / 600 ≤ g(M_M)`.

## References

* [J. Justesen, *Class of Constructive Asymptotically Good Algebraic Codes*][Justesen1972]
* [A. Gál, K. A. Hansen, M. Koucký, P. Pudlák, E. Viola, *Tight Bounds on Computing
  Error-Correcting Codes by Bounded-Depth Circuits with Arbitrary Gates*]
  [GalHansenKouckyPudlakViola2013]
-/

public section

open scoped BigOperators

namespace Cslib.Circuits.Linear.MatroidGirthLB

private noncomputable def polyOfCoeff {F : Type*} [Field F] (K : ℕ) :
    (Fin K → F) →ₗ[F] Polynomial F where
  toFun a := ∑ t : Fin K, Polynomial.C (a t) * Polynomial.X ^ t.val
  map_add' a b := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, Polynomial.smul_eq_C_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => mul_assoc _ _ _

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 :=
  match a with
  | 0 => absurd rfl ha
  | 1 => rfl

private lemma card_zmod2_hammingWeight_le (m r : ℕ) :
    (Finset.univ.filter fun u : Fin m → ZMod 2 => hammingWeight u ≤ r).card =
      ∑ w ∈ Finset.range (r + 1), m.choose w := by
  classical
  have hpart : (Finset.univ.filter fun u : Fin m → ZMod 2 => hammingWeight u ≤ r) =
      (Finset.range (r + 1)).biUnion
        (fun w => Finset.univ.filter fun u : Fin m → ZMod 2 => hammingWeight u = w) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨hammingWeight u, h, rfl⟩, fun ⟨_, hw, heq⟩ => heq ▸ hw⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [show m.choose w = ((Finset.univ : Finset (Fin m)).powersetCard w).card by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
    refine Finset.card_bij (fun u _ => Finset.univ.filter fun i : Fin m => u i ≠ 0) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by simpa [hammingWeight] using (Finset.mem_filter.mp hu).2⟩
    · intro u₁ _ u₂ _ h
      funext i
      have hi : u₁ i ≠ 0 ↔ u₂ i ≠ 0 := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.mp h i
      by_cases h1 : u₁ i = 0
      · rw [h1, Classical.not_not.mp (mt hi.mpr (not_not.mpr h1))]
      · rw [zmod2_eq_one_of_ne_zero h1, zmod2_eq_one_of_ne_zero (hi.mp h1)]
    · intro s hs
      have hfilt : (Finset.univ.filter fun i : Fin m =>
          (if i ∈ s then (1 : ZMod 2) else 0) ≠ 0) = s := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ s <;> simp [hi]
      exact ⟨fun i => if i ∈ s then 1 else 0, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp only [hammingWeight, hfilt, (Finset.mem_powersetCard.mp hs).2]⟩,
        hfilt⟩
  · intro w₁ _ w₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private lemma le_pow_mul_of_le_pow {a b x : ℝ} {k m : ℕ}
    (ha : 0 ≤ a) (hb : b ≤ a ^ m) (hax : a ≤ x ^ k) : b ≤ x ^ (k * m) := by
  calc b ≤ a ^ m := hb
    _ ≤ (x ^ k) ^ m := pow_le_pow_left₀ ha hax m
    _ = x ^ (k * m) := by rw [← pow_mul]

private lemma justesen_base_const :
    (10 : ℝ) ≤ (2 : ℝ) ^ 40 * (7 / 100 : ℝ) ^ 7 * ((93 / 100 : ℝ) ^ 31) ^ 3 := by
  have hq5 : (695 / 1000 : ℝ) ≤ (93 / 100 : ℝ) ^ 5 := by norm_num
  have hq15 : (335 / 1000 : ℝ) ≤ (93 / 100 : ℝ) ^ 15 :=
    le_pow_mul_of_le_pow (k := 5) (m := 3) (by norm_num) (by norm_num) hq5
  have hq30 : (1122 / 10000 : ℝ) ≤ (93 / 100 : ℝ) ^ 30 :=
    le_pow_mul_of_le_pow (k := 15) (m := 2) (by norm_num) (by norm_num) hq15
  have hq31 : (1043 / 10000 : ℝ) ≤ (93 / 100 : ℝ) ^ 31 := by
    calc (1043 / 10000 : ℝ) ≤ (1122 / 10000 : ℝ) * (93 / 100 : ℝ) := by norm_num
      _ ≤ (93 / 100 : ℝ) ^ 30 * (93 / 100 : ℝ) := mul_le_mul_of_nonneg_right hq30 (by norm_num)
      _ = (93 / 100 : ℝ) ^ 31 := by rw [← pow_succ]
  have hq93 : (1134 / 1000000 : ℝ) ≤ ((93 / 100 : ℝ) ^ 31) ^ 3 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hq31 3)
  have hp7 : (82 / (10 : ℝ) ^ 10) ≤ (7 / 100 : ℝ) ^ 7 := by norm_num
  have h240 : (1099 * (10 : ℝ) ^ 9) ≤ (2 : ℝ) ^ 40 :=
    le_pow_mul_of_le_pow (a := 1024) (k := 10) (m := 4)
      (by norm_num) (by norm_num) (by norm_num)
  have hmul1 : (1099 * (10 : ℝ) ^ 9) * (82 / (10 : ℝ) ^ 10) ≤
      (2 : ℝ) ^ 40 * (7 / 100 : ℝ) ^ 7 :=
    mul_le_mul h240 hp7 (by norm_num) (by positivity)
  calc (10 : ℝ) ≤ ((1099 * (10 : ℝ) ^ 9) * (82 / (10 : ℝ) ^ 10)) * (1134 / 1000000 : ℝ) := by
        norm_num
    _ ≤ ((2 : ℝ) ^ 40 * (7 / 100 : ℝ) ^ 7) * ((93 / 100 : ℝ) ^ 31) ^ 3 :=
        mul_le_mul hmul1 hq93 (by norm_num) (by positivity)

private lemma sixteen_pow_20_lt_ten_pow_25 : (16 : ℝ) ^ 20 < (10 : ℝ) ^ 25 := by
  have h4 : (16 : ℝ) ^ 4 < (10 : ℝ) ^ 5 := by norm_num
  calc (16 : ℝ) ^ 20 = ((16 : ℝ) ^ 4) ^ 5 := by rw [← pow_mul]
    _ < ((10 : ℝ) ^ 5) ^ 5 := pow_lt_pow_left₀ h4 (by positivity) (by norm_num)
    _ = (10 : ℝ) ^ 25 := by rw [← pow_mul]

private lemma zmod2_small_weight_card_lt {j : ℕ} (hj : 25 ≤ j) :
    (Finset.univ.filter fun u : Fin (5 * j) → ZMod 2 => 20 * hammingWeight u < 7 * j).card <
      2 ^ (2 * j - 4) := by
  classical
  set r : ℕ := (7 * j - 1) / 20
  have hfilt :
      (Finset.univ.filter fun u : Fin (5 * j) → ZMod 2 => 20 * hammingWeight u < 7 * j) =
        (Finset.univ.filter fun u : Fin (5 * j) → ZMod 2 => hammingWeight u ≤ r) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, r]
    omega
  have hr_le : (r : ℝ) ≤ (7 / 100 : ℝ) * ((5 * j : ℕ) : ℝ) := by
    have hr_R : (20 : ℝ) * (r : ℝ) ≤ 7 * (j : ℝ) := by exact_mod_cast (show 20 * r ≤ 7 * j by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have hmul : (20 : ℝ) * (r : ℝ) ≤ (20 : ℝ) * ((7 / 100 : ℝ) * (5 * (j : ℝ))) := by
      have h20 : (20 : ℝ) * ((7 / 100 : ℝ) * (5 * (j : ℝ))) = 7 * (j : ℝ) := by ring
      rwa [h20]
    exact le_of_mul_le_mul_left hmul (by norm_num)
  have hcard_le :
      ((Finset.univ.filter fun u : Fin (5 * j) → ZMod 2 =>
          20 * hammingWeight u < 7 * j).card : ℝ) ≤
        Real.exp (((5 * j : ℕ) : ℝ) * Real.binEntropy (7 / 100)) := by
    rw [hfilt, card_zmod2_hammingWeight_le, Nat.cast_sum]
    exact Cslib.sum_choose_le_exp_mul_binEntropy (by norm_num) (by norm_num) hr_le
  have hexp20 :
      (Real.exp (((5 * j : ℕ) : ℝ) * Real.binEntropy (7 / 100))) ^ 20 =
        (((7 / 100 : ℝ) ^ 7 * ((93 / 100 : ℝ) ^ 31) ^ 3) ^ j)⁻¹ := by
    rw [← Real.exp_natCast_mul]
    have harg : (20 : ℕ) * (((5 * j : ℕ) : ℝ) * Real.binEntropy (7 / 100)) =
        -Real.log (((7 / 100 : ℝ) ^ 7 * ((93 / 100 : ℝ) ^ 31) ^ 3) ^ j) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
        Real.log_pow, Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      norm_num
      ring
    rw [harg, Real.exp_neg, Real.exp_log (by positivity)]
  have hpow_gt : (16 : ℝ) ^ 20 <
      ((2 : ℝ) ^ 40 * (7 / 100 : ℝ) ^ 7 * ((93 / 100 : ℝ) ^ 31) ^ 3) ^ j := by
    calc (16 : ℝ) ^ 20 < (10 : ℝ) ^ 25 := sixteen_pow_20_lt_ten_pow_25
      _ ≤ (10 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj
      _ ≤ ((2 : ℝ) ^ 40 * (7 / 100 : ℝ) ^ 7 * ((93 / 100 : ℝ) ^ 31) ^ 3) ^ j :=
          pow_le_pow_left₀ (by norm_num) justesen_base_const j
  have h2pow : ((2 : ℝ) ^ (2 * j - 4)) ^ 20 * (16 : ℝ) ^ 20 = (2 : ℝ) ^ (40 * j) := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
    rw [← mul_pow, h16, ← pow_add, ← pow_mul]
    congr 1
    omega
  have hprod_gt :
      (1 : ℝ) < ((2 : ℝ) ^ (2 * j - 4)) ^ 20 *
        ((7 / 100 : ℝ) ^ 7 * ((93 / 100 : ℝ) ^ 31) ^ 3) ^ j := by
    have hmul : (16 : ℝ) ^ 20 * 1 <
        (16 : ℝ) ^ 20 * (((2 : ℝ) ^ (2 * j - 4)) ^ 20 *
          ((7 / 100 : ℝ) ^ 7 * ((93 / 100 : ℝ) ^ 31) ^ 3) ^ j) := by
      rw [mul_one, ← mul_assoc, mul_comm ((16 : ℝ) ^ 20), h2pow, pow_mul, ← mul_pow]
      simpa only [mul_assoc] using hpow_gt
    exact lt_of_mul_lt_mul_left hmul (by positivity)
  have hexp_pow_lt :
      (Real.exp (((5 * j : ℕ) : ℝ) * Real.binEntropy (7 / 100))) ^ 20 <
        ((2 : ℝ) ^ (2 * j - 4)) ^ 20 := by
    rw [hexp20, inv_lt_iff_one_lt_mul₀' (by positivity), mul_comm]
    exact hprod_gt
  have hexp_lt :
      Real.exp (((5 * j : ℕ) : ℝ) * Real.binEntropy (7 / 100)) < (2 : ℝ) ^ (2 * j - 4) :=
    lt_of_pow_lt_pow_left₀ 20 (by positivity) hexp_pow_lt
  exact_mod_cast lt_of_le_of_lt hcard_le hexp_lt

private lemma hammingWeight_eq_card_filter_equiv {m : ℕ} {α : Type*} [Fintype α]
    {F : Type*} [Zero F] [DecidableEq F] (e : Fin m ≃ α) (v : Fin m → F) :
    hammingWeight v = (Finset.univ.filter fun p : α => v (e.symm p) ≠ 0).card := by
  classical
  unfold hammingWeight
  refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    simpa only [Equiv.symm_apply_apply] using hr
  · intro _ _ _ _ h
    exact e.injective h
  · intro p hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp

private lemma zmod2_proj_fiber_card {k b : ℕ} (hbk : b ≤ k) (w : Fin b → ZMod 2) :
    (Finset.univ.filter fun y : Fin k → ZMod 2 =>
      (fun t : Fin b => y ⟨t.val, lt_of_lt_of_le t.isLt hbk⟩) = w).card = 2 ^ (k - b) := by
  classical
  let e : (Fin (k - b) → ZMod 2) → (Fin k → ZMod 2) := fun z t =>
    if h : t.val < b then w ⟨t.val, h⟩ else z ⟨t.val - b, by omega⟩
  have hcard : (Finset.univ.filter fun y : Fin k → ZMod 2 =>
      (fun t : Fin b => y ⟨t.val, lt_of_lt_of_le t.isLt hbk⟩) = w).card =
      (Finset.univ : Finset (Fin (k - b) → ZMod 2)).card := by
    symm
    refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
    · intro z _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun t => ?_⟩
      simp only [e, t.isLt, ↓reduceDIte, Fin.eta]
    · intro z₁ _ z₂ _ h
      funext r
      have hr := congr_fun h ⟨b + r.val, by omega⟩
      simp only [e, show ¬(b + r.val < b) by omega, ↓reduceDIte] at hr
      rwa [show (⟨b + r.val - b, by omega⟩ : Fin (k - b)) = r from Fin.ext (by dsimp; omega)] at hr
    · intro y hy
      refine ⟨fun r => y ⟨b + r.val, by omega⟩, Finset.mem_univ _, funext fun t => ?_⟩
      dsimp only [e]
      split_ifs with ht
      · simpa only [Fin.eta] using (congr_fun (Finset.mem_filter.mp hy).2 ⟨t.val, ht⟩).symm
      · congr 1
        exact Fin.ext (by
          dsimp
          omega)
  rw [hcard, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma polyOfCoeff_coeff {F : Type*} [Field F] {K : ℕ} (a : Fin K → F) (m : ℕ) :
    (polyOfCoeff K a).coeff m = if h : m < K then a ⟨m, h⟩ else 0 := by
  change (Polynomial.lcoeff F m) (∑ t : Fin K, Polynomial.C (a t) * Polynomial.X ^ t.val) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hm : m < K
  · rw [dite_eq_left hm, Finset.sum_eq_single ⟨m, hm⟩]
    · simp only [↓reduceIte, mul_one]
    · intro t _ ht
      have hne : m ≠ t.val := fun h => ht (Fin.ext h.symm)
      simp only [hne, ↓reduceIte, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hm]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hne : m ≠ t.val := by omega
    simp only [hne, ↓reduceIte, mul_zero]

private lemma polyOfCoeff_injective {F : Type*} [Field F] (K : ℕ) :
    Function.Injective (polyOfCoeff (F := F) K) := by
  intro a b h
  funext t
  have hc := congr_arg (fun p : Polynomial F => p.coeff t.val) h
  simpa only [polyOfCoeff_coeff, t.isLt, ↓reduceDIte, Fin.eta] using hc

private lemma polyOfCoeff_natDegree_lt {F : Type*} [Field F] {K : ℕ}
    {a : Fin K → F} (ha : a ≠ 0) :
    (polyOfCoeff K a).natDegree < K := by
  have hp : polyOfCoeff K a ≠ 0 := fun h =>
    ha (polyOfCoeff_injective K (by simpa only [map_zero] using h))
  by_contra hge
  push Not at hge
  have hlc : (polyOfCoeff K a).coeff (polyOfCoeff K a).natDegree = 0 := by
    rw [polyOfCoeff_coeff, dite_eq_right (by omega)]
  exact Polynomial.leadingCoeff_ne_zero.mpr hp hlc

private lemma card_eval_eq_zero_le_natDegree {F : Type*} [Field F] [DecidableEq F]
    {ι : Type*} [Fintype ι]
    (α : ι → F) (hα : Function.Injective α) {p : Polynomial F} (hp : p ≠ 0) :
    (Finset.univ.filter fun i : ι => p.eval (α i) = 0).card ≤ p.natDegree := by
  classical
  set Z := Finset.univ.filter fun i : ι => p.eval (α i) = 0
  have hsub : Z.image α ⊆ p.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
    exact hi
  calc Z.card = (Z.image α).card := (Finset.card_image_of_injective Z hα).symm
    _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p

private lemma exists_systematic_rs_eval {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {K_dim N : ℕ} (hK_le_N : K_dim ≤ N) (hN_le : N ≤ Fintype.card F - 1) :
    ∃ (α : Fin N → F) (rsEval : (Fin K_dim → F) →ₗ[F] (Fin N → F)),
      Function.Injective α ∧
      (∀ (x : Fin K_dim → F) (i : Fin K_dim),
        rsEval x ⟨i.val, lt_of_lt_of_le i.isLt hK_le_N⟩ = x i) ∧
      (∀ x : Fin K_dim → F, x ≠ 0 →
        N - K_dim + 1 ≤ (Finset.univ.filter fun i : Fin N => rsEval x i ≠ 0).card) := by
  classical
  have hcard_nz : Fintype.card (Fin N) ≤ Fintype.card {a : F // a ≠ 0} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    exact hN_le
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_nz
  let α : Fin N → F := fun i => (emb i).val
  have hα_inj : Function.Injective α := fun _ _ h => emb.injective (Subtype.ext h)
  let evalK : (Fin K_dim → F) →ₗ[F] (Fin K_dim → F) :=
    { toFun := fun a i => (polyOfCoeff K_dim a).eval (α ⟨i.val, lt_of_lt_of_le i.isLt hK_le_N⟩)
      map_add' := fun a₁ a₂ => by
        ext i
        simp only [map_add, Polynomial.eval_add, Pi.add_apply]
      map_smul' := fun c a => by
        ext i
        simp only [map_smul, Polynomial.eval_smul, Pi.smul_apply, RingHom.id_apply] }
  have hevalK_inj : Function.Injective evalK := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hane
    let p := polyOfCoeff K_dim a
    have hp0 : p ≠ 0 := fun h =>
      hane (polyOfCoeff_injective K_dim (by simpa only [p, map_zero] using h))
    have hdeg : p.natDegree < K_dim := polyOfCoeff_natDegree_lt hane
    let αK : Fin K_dim → F := fun i => α ⟨i.val, lt_of_lt_of_le i.isLt hK_le_N⟩
    have hαK_inj : Function.Injective αK := fun _ _ h =>
      Fin.ext (by simpa only [Fin.val_mk] using congr_arg Fin.val (hα_inj h))
    have hle := card_eval_eq_zero_le_natDegree αK hαK_inj hp0
    have hall : (Finset.univ.filter fun i : Fin K_dim => p.eval (αK i) = 0) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact congr_fun ha i
    rw [hall, Finset.card_univ, Fintype.card_fin] at hle
    omega
  let interpEquiv : (Fin K_dim → F) ≃ₗ[F] (Fin K_dim → F) :=
    LinearEquiv.ofBijective evalK ⟨hevalK_inj, LinearMap.injective_iff_surjective.mp hevalK_inj⟩
  let rsEval : (Fin K_dim → F) →ₗ[F] (Fin N → F) :=
    { toFun := fun x i => (polyOfCoeff K_dim (interpEquiv.symm x)).eval (α i)
      map_add' := fun x₁ x₂ => by
        ext i
        simp only [map_add, Polynomial.eval_add, Pi.add_apply]
      map_smul' := fun c x => by
        ext i
        simp only [map_smul, Polynomial.eval_smul, Pi.smul_apply, RingHom.id_apply] }
  refine ⟨α, rsEval, hα_inj, fun x i => congr_fun (interpEquiv.apply_symm_apply x) i, ?_⟩
  intro x hx
  have hax : interpEquiv.symm x ≠ 0 := fun h =>
    hx (by rw [← interpEquiv.apply_symm_apply x, h, map_zero])
  let p := polyOfCoeff K_dim (interpEquiv.symm x)
  have hp0 : p ≠ 0 := fun h => hax (polyOfCoeff_injective K_dim (h.trans (map_zero _).symm))
  have hdeg : p.natDegree < K_dim := polyOfCoeff_natDegree_lt hax
  have hZ_le := card_eval_eq_zero_le_natDegree α hα_inj hp0
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N))) (p := fun i => rsEval x i = 0)
  simp only [Finset.card_univ, Fintype.card_fin] at hpart
  change (Finset.univ.filter fun i : Fin N => rsEval x i = 0).card +
      (Finset.univ.filter fun i : Fin N => rsEval x i ≠ 0).card = N at hpart
  change (Finset.univ.filter fun i : Fin N => rsEval x i = 0).card ≤ p.natDegree at hZ_le
  omega

private def justesenInEquiv {K_dim k n : ℕ} (hn_in : K_dim * k = n) :
    Fin n ≃ Fin K_dim × Fin k :=
  (finProdFinEquiv.trans (finCongr hn_in)).symm

private def justesenOutEquiv {K_dim N k b n : ℕ} (hn_out : (N - K_dim) * k + N * b = n) :
    Fin n ≃ (Fin (N - K_dim) × Fin k) ⊕ (Fin N × Fin b) :=
  (((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv).trans (finCongr hn_out)).symm

private def justesenBlockEquiv {k b m : ℕ} (hkb : k + b = m) :
    Fin m ≃ Fin k ⊕ Fin b :=
  (finSumFinEquiv.trans (finCongr hkb)).symm

private def projPrefix {k b : ℕ} (hbk : b ≤ k) :
    (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin b → ZMod 2) where
  toFun v t := v ⟨t.val, lt_of_lt_of_le t.isLt hbk⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def justesenDecodeIn {F : Type*} [Field F] [Algebra (ZMod 2) F] {k K_dim n : ℕ}
    (eF : F ≃ₗ[ZMod 2] (Fin k → ZMod 2)) (hn_in : K_dim * k = n) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin K_dim → F) where
  toFun x i := eF.symm (fun t => x ((justesenInEquiv hn_in).symm (i, t)))
  map_add' x₁ x₂ := by
    funext i
    exact map_add eF.symm (fun t => x₁ ((justesenInEquiv hn_in).symm (i, t)))
      (fun t => x₂ ((justesenInEquiv hn_in).symm (i, t)))
  map_smul' c x := by
    funext i
    exact map_smul eF.symm c (fun t => x ((justesenInEquiv hn_in).symm (i, t)))

private def justesenLinearMap {F : Type*} [Field F] [Algebra (ZMod 2) F] {k b K_dim N n : ℕ}
    (hbk : b ≤ k) (hK_le_N : K_dim ≤ N) (hn_in : K_dim * k = n)
    (hn_out : (N - K_dim) * k + N * b = n)
    (eF : F ≃ₗ[ZMod 2] (Fin k → ZMod 2)) (α : Fin N → F)
    (rsEval : (Fin K_dim → F) →ₗ[F] (Fin N → F)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun x r :=
    let c := rsEval (justesenDecodeIn eF hn_in x)
    match justesenOutEquiv hn_out r with
    | Sum.inl (i_tail, t) => eF (c ⟨K_dim + i_tail.val, by omega⟩) t
    | Sum.inr (i, t) => projPrefix hbk (eF (α i * c i)) t
  map_add' x₁ x₂ := by
    funext r
    dsimp only [Pi.add_apply]
    cases justesenOutEquiv hn_out r with
    | inl p => simp only [map_add, Pi.add_apply]
    | inr p => simp only [map_add, Pi.add_apply, mul_add]
  map_smul' s x := by
    funext r
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    have hsmul_rs : ∀ v : Fin K_dim → F, rsEval (s • v) = s • rsEval v := fun v =>
      (rsEval.restrictScalars (ZMod 2)).map_smul s v
    cases justesenOutEquiv hn_out r with
    | inl p => simp only [map_smul, hsmul_rs, Pi.smul_apply]
    | inr p =>
      have hmul : α p.1 * (s • rsEval (justesenDecodeIn eF hn_in x) p.1) =
          s • (α p.1 * rsEval (justesenDecodeIn eF hn_in x) p.1) := by
        simp only [Algebra.smul_def]
        ring
      simp only [map_smul, hsmul_rs, Pi.smul_apply, hmul]

private def justesenBlockVec {F : Type*} [Field F] [Algebra (ZMod 2) F] {k b N m : ℕ}
    (hbk : b ≤ k) (hkb : k + b = m) (eF : F ≃ₗ[ZMod 2] (Fin k → ZMod 2))
    (α : Fin N → F) (c : Fin N → F) (i : Fin N) : Fin m → ZMod 2 :=
  fun r =>
    match justesenBlockEquiv hkb r with
    | Sum.inl t => eF (c i) t
    | Sum.inr t => projPrefix hbk (eF (α i * c i)) t

private lemma justesen_decodeIn_ne_zero {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {k K_dim n : ℕ} (eF : F ≃ₗ[ZMod 2] (Fin k → ZMod 2)) (hn_in : K_dim * k = n)
    {x : Fin n → ZMod 2} (hx : x ≠ 0) :
    justesenDecodeIn eF hn_in x ≠ 0 := fun h0 => hx <| funext fun r => by
  let eIn := justesenInEquiv hn_in
  have h1 : (fun t => x (eIn.symm ((eIn r).1, t))) = 0 := by
    have hi := congr_arg eF (congr_fun h0 (eIn r).1)
    change eF (eF.symm (fun t => x (eIn.symm ((eIn r).1, t)))) = eF 0 at hi
    rwa [LinearEquiv.apply_symm_apply, map_zero] at hi
  have h2 := congr_fun h1 (eIn r).2
  rwa [Prod.mk.eta, Equiv.symm_apply_apply] at h2

private lemma justesen_total_weight_eq_sum_blocks {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {k b K_dim N n m : ℕ} (hbk : b ≤ k) (hkb : k + b = m) (hK_le_N : K_dim ≤ N)
    (hn_in : K_dim * k = n) (hn_out : (N - K_dim) * k + N * b = n)
    (eF : F ≃ₗ[ZMod 2] (Fin k → ZMod 2)) (α : Fin N → F)
    (rsEval : (Fin K_dim → F) →ₗ[F] (Fin N → F))
    (hrs_sys : ∀ (x : Fin K_dim → F) (i : Fin K_dim),
      rsEval x ⟨i.val, lt_of_lt_of_le i.isLt hK_le_N⟩ = x i)
    (x : Fin n → ZMod 2) :
    let c := rsEval (justesenDecodeIn eF hn_in x)
    hammingWeight x +
        hammingWeight (justesenLinearMap hbk hK_le_N hn_in hn_out eF α rsEval x) =
      ∑ i : Fin N, hammingWeight (justesenBlockVec hbk hkb eF α c i) := by
  classical
  intro c
  let T := justesenLinearMap hbk hK_le_N hn_in hn_out eF α rsEval
  have hwt_x : hammingWeight x =
      ∑ i : Fin K_dim, hammingWeight (eF (c ⟨i.val, lt_of_lt_of_le i.isLt hK_le_N⟩)) := by
    rw [hammingWeight_eq_card_filter_equiv (justesenInEquiv hn_in) x, Finset.card_filter,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hci : eF (c ⟨i.val, lt_of_lt_of_le i.isLt hK_le_N⟩) =
        fun t => x ((justesenInEquiv hn_in).symm (i, t)) := by
      dsimp only [c]
      rw [hrs_sys]
      simp only [justesenDecodeIn, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
    rw [hci, hammingWeight, Finset.card_filter]
    refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
  have hwt_Tx : hammingWeight (T x) =
      (∑ i_tail : Fin (N - K_dim), hammingWeight (eF (c ⟨K_dim + i_tail.val, by omega⟩))) +
      (∑ i : Fin N, hammingWeight (projPrefix hbk (eF (α i * c i)))) := by
    rw [hammingWeight_eq_card_filter_equiv (justesenOutEquiv hn_out) (T x), Finset.card_filter,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine congrArg₂ (· + ·) ?_ ?_ <;>
    · refine Finset.sum_congr rfl fun _ _ => ?_
      rw [hammingWeight, Finset.card_filter]
      refine Finset.sum_congr rfl fun _ _ => ?_
      simp only [T, justesenLinearMap, c, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply]
      split_ifs <;> rfl
  have hsum_N :
      (∑ i : Fin K_dim, hammingWeight (eF (c ⟨i.val, lt_of_lt_of_le i.isLt hK_le_N⟩))) +
      (∑ i_tail : Fin (N - K_dim), hammingWeight (eF (c ⟨K_dim + i_tail.val, by omega⟩))) =
      ∑ i : Fin N, hammingWeight (eF (c i)) := by
    let eN : Fin K_dim ⊕ Fin (N - K_dim) ≃ Fin N :=
      finSumFinEquiv.trans (finCongr (by omega : K_dim + (N - K_dim) = N))
    rw [← Equiv.sum_comp eN, Fintype.sum_sum_type]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun _ _ => rfl) (Finset.sum_congr rfl fun _ _ => rfl)
  have hblock_wt : ∀ i : Fin N,
      hammingWeight (justesenBlockVec hbk hkb eF α c i) =
        hammingWeight (eF (c i)) + hammingWeight (projPrefix hbk (eF (α i * c i))) := by
    intro i
    rw [hammingWeight_eq_card_filter_equiv (justesenBlockEquiv hkb)
        (justesenBlockVec hbk hkb eF α c i),
      Finset.card_filter, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_ <;>
    · rw [hammingWeight, Finset.card_filter]
      refine Finset.sum_congr rfl fun _ _ => by
        simp only [justesenBlockVec, Equiv.apply_symm_apply]
        split_ifs <;> rfl
  rw [hwt_x, hwt_Tx, ← add_assoc, hsum_N, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (hblock_wt i).symm

private lemma justesen_blockVec_fiber_card_le {F : Type*} [Field F] [DecidableEq F]
    [Algebra (ZMod 2) F] {k b N m : ℕ} (hbk : b ≤ k) (hkb : k + b = m)
    (eF : F ≃ₗ[ZMod 2] (Fin k → ZMod 2)) {α : Fin N → F} (hα_inj : Function.Injective α)
    (c : Fin N → F) (u : Fin m → ZMod 2) :
    ((Finset.univ.filter fun i : Fin N => c i ≠ 0).filter
      fun i => justesenBlockVec hbk hkb eF α c i = u).card ≤ 2 ^ (k - b) := by
  classical
  let eBlock := justesenBlockEquiv hkb
  let w : Fin b → ZMod 2 := fun t => u (eBlock.symm (Sum.inr t))
  let Fib := Finset.univ.filter fun y : Fin k → ZMod 2 => projPrefix hbk y = w
  have hFib_card : Fib.card = 2 ^ (k - b) := by
    dsimp only [Fib, projPrefix, LinearMap.coe_mk, AddHom.coe_mk]
    exact zmod2_proj_fiber_card hbk w
  rw [← hFib_card]
  refine Finset.card_le_card_of_injOn (fun i => eF (α i * c i)) ?_ ?_
  · intro i hi
    simp only [Fib, Finset.mem_coe, Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    funext t
    have := congr_fun hi.2 (eBlock.symm (Sum.inr t))
    simpa only [justesenBlockVec, eBlock, w, Equiv.apply_symm_apply] using this
  · intro i₁ hi₁ i₂ hi₂ hmap
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have hci : c i₁ = c i₂ := by
      apply eF.injective
      funext t
      have h1 := congr_fun hi₁.2 (eBlock.symm (Sum.inl t))
      have h2 := congr_fun hi₂.2 (eBlock.symm (Sum.inl t))
      simp only [justesenBlockVec, eBlock, Equiv.apply_symm_apply] at h1 h2
      exact h1.trans h2.symm
    have hmul : α i₁ * c i₁ = α i₂ * c i₂ := eF.injective hmap
    rw [hci] at hmul
    exact hα_inj (mul_right_cancel₀ hi₂.1 hmul)

private lemma justesen_sum_block_weight_ge {j N : ℕ} (hj : 25 ≤ j)
    (I_pos : Finset (Fin N)) (hIpos_ge : 2 ^ (3 * j - 3) + 1 ≤ I_pos.card)
    (blockVec : Fin N → (Fin (5 * j) → ZMod 2))
    (hfiber : ∀ u : Fin (5 * j) → ZMod 2, (I_pos.filter fun i => blockVec i = u).card ≤ 2 ^ j) :
    2 ^ (3 * j - 4) * (7 * j) ≤ 20 * ∑ i : Fin N, hammingWeight (blockVec i) := by
  classical
  let S_bad := Finset.univ.filter fun u : Fin (5 * j) → ZMod 2 => 20 * hammingWeight u < 7 * j
  let I_bad := I_pos.filter fun i => 20 * hammingWeight (blockVec i) < 7 * j
  have hIbad_le : I_bad.card ≤ 2 ^ (3 * j - 4) := by
    have hpart : I_bad.card = ∑ u ∈ S_bad, (I_pos.filter fun i => blockVec i = u).card := by
      have heq : I_bad = S_bad.biUnion (fun u => I_pos.filter fun i => blockVec i = u) := by
        ext i
        simp only [I_bad, S_bad, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hi, hlt⟩
          exact ⟨blockVec i, hlt, hi, rfl⟩
        · rintro ⟨u, hlt, hi, rfl⟩
          exact ⟨hi, hlt⟩
      rw [heq, Finset.card_biUnion]
      intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hSbad_lt : S_bad.card < 2 ^ (2 * j - 4) := zmod2_small_weight_card_lt hj
    have hpow_mul : 2 ^ (2 * j - 4) * 2 ^ j = 2 ^ (3 * j - 4) := by
      rw [← pow_add]
      congr 1
      omega
    calc I_bad.card = ∑ u ∈ S_bad, (I_pos.filter fun i => blockVec i = u).card := hpart
      _ ≤ ∑ _u ∈ S_bad, 2 ^ j := Finset.sum_le_sum fun u _ => hfiber u
      _ = S_bad.card * 2 ^ j := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ (2 * j - 4) * 2 ^ j := Nat.mul_le_mul_right _ (le_of_lt hSbad_lt)
      _ = 2 ^ (3 * j - 4) := hpow_mul
  have hpow2 : 2 ^ (3 * j - 3) = 2 * 2 ^ (3 * j - 4) := by
    have h1 : 3 * j - 3 = (3 * j - 4) + 1 := by omega
    rw [h1, pow_succ]
    ring
  let I_good := I_pos \ I_bad
  have hIgood_ge : 2 ^ (3 * j - 4) ≤ I_good.card := by
    have hcard_sdiff : I_good.card = I_pos.card - I_bad.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    omega
  rw [Finset.mul_sum]
  calc 2 ^ (3 * j - 4) * (7 * j)
      ≤ I_good.card * (7 * j) := Nat.mul_le_mul_right _ hIgood_ge
    _ = ∑ _i ∈ I_good, 7 * j := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ I_good, 20 * hammingWeight (blockVec i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        simp only [I_good, I_bad, Finset.mem_sdiff, Finset.mem_filter] at hi
        by_contra hlt
        exact hi.2 ⟨hi.1, by omega⟩
    _ ≤ ∑ i : Fin N, 20 * hammingWeight (blockVec i) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private noncomputable def galoisField2Equiv (k : ℕ) (hk : k ≠ 0) :
    GaloisField 2 k ≃ₗ[ZMod 2] (Fin k → ZMod 2) :=
  LinearEquiv.ofFinrankEq (GaloisField 2 k) (Fin k → ZMod 2) <| by
    let : Fintype (GaloisField 2 k) := Fintype.ofFinite (GaloisField 2 k)
    have hcard : Fintype.card (GaloisField 2 k) = 2 ^ k := by
      rw [Fintype.card_eq_nat_card]
      exact GaloisField.card 2 k hk
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 k)
    rw [hcard, ZMod.card] at h
    rw [(Nat.pow_right_injective (by norm_num : 2 ≤ 2) h).symm, Module.finrank_fin_fun]

/-- **Explicit Square `F₂` Punctured-Justesen Girth Bound:** For every `j ≥ 25`, setting
`n = 15 * j * 2^(3*j - 3)`, there exists an explicit square binary matrix `M ∈ F₂^{n × n}` with
`g(M_M) ≥ (7 / 600) * n`. -/
theorem explicit_punctured_justesen_girth {j : ℕ} (hj : 25 ≤ j) :
    let n := 15 * j * 2 ^ (3 * j - 3)
    ∃ M : Matrix (Fin n) (Fin n) (ZMod 2),
      (7 * (n : ℝ)) / 600 ≤ (matroidGirth M : ℝ) := by
  classical
  dsimp only
  let k : ℕ := 3 * j
  let b : ℕ := 2 * j
  let N : ℕ := 6 * 2 ^ (3 * j - 3)
  let K_dim : ℕ := 5 * 2 ^ (3 * j - 3)
  let n : ℕ := 15 * j * 2 ^ (3 * j - 3)
  have hbk : b ≤ k := by omega
  have hkb_sum : k + b = 5 * j := by omega
  have hK_le_N : K_dim ≤ N := by omega
  have hN_sub_K : N - K_dim = 2 ^ (3 * j - 3) := by omega
  have hn_in : K_dim * k = n := by
    change (5 * 2 ^ (3 * j - 3)) * (3 * j) = 15 * j * 2 ^ (3 * j - 3)
    ring
  have hn_out : (N - K_dim) * k + N * b = n := by
    rw [hN_sub_K]
    change 2 ^ (3 * j - 3) * (3 * j) + (6 * 2 ^ (3 * j - 3)) * (2 * j) = 15 * j * 2 ^ (3 * j - 3)
    ring
  have hN_le_pow : N ≤ 2 ^ k - 1 := by
    have hpow : 2 ^ k = 8 * 2 ^ (3 * j - 3) := by
      rw [show k = 3 + (3 * j - 3) by omega, pow_add]
      norm_num
    have hpos : 1 ≤ 2 ^ (3 * j - 3) := Nat.one_le_two_pow
    omega
  let F := GaloisField 2 k
  let : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 2 ^ k := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 k (by omega)
  let eF := galoisField2Equiv k (by omega)
  obtain ⟨α, rsEval, hα_inj, hrs_sys, hrs_wt⟩ :=
    exists_systematic_rs_eval (F := F) hK_le_N (hcardF ▸ hN_le_pow)
  let T := justesenLinearMap hbk hK_le_N hn_in hn_out eF α rsEval
  let M : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' T
  refine ⟨M, ?_⟩
  have hwt_lower : ∀ x : Fin n → ZMod 2, x ≠ 0 →
      7 * n ≤ 600 * (hammingWeight x + hammingWeight (M.mulVec x)) := by
    intro x hx
    rw [LinearMap.toMatrix'_mulVec T x]
    let xF := justesenDecodeIn eF hn_in x
    let c := rsEval xF
    have htotal := justesen_total_weight_eq_sum_blocks hbk hkb_sum hK_le_N hn_in hn_out eF α
      rsEval hrs_sys x
    have hIpos_ge : 2 ^ (3 * j - 3) + 1 ≤ (Finset.univ.filter fun i : Fin N => c i ≠ 0).card := by
      simpa only [hN_sub_K] using hrs_wt xF (justesen_decodeIn_ne_zero eF hn_in hx)
    have h20 := justesen_sum_block_weight_ge hj _ hIpos_ge
      (justesenBlockVec hbk hkb_sum eF α c) fun u => by
        simpa only [show k - b = j by omega] using
          justesen_blockVec_fiber_card_le hbk hkb_sum eF hα_inj c u
    rw [← htotal] at h20
    have hn_eq : n = 30 * j * 2 ^ (3 * j - 4) := by
      have hpow2 : 2 ^ (3 * j - 3) = 2 * 2 ^ (3 * j - 4) := by
        rw [show 3 * j - 3 = (3 * j - 4) + 1 by omega, pow_succ]
        ring
      change 15 * j * 2 ^ (3 * j - 3) = 30 * j * 2 ^ (3 * j - 4)
      rw [hpow2]
      ring
    calc 7 * n = 30 * (2 ^ (3 * j - 4) * (7 * j)) := by
          rw [hn_eq]
          ring
      _ ≤ 30 * (20 * (hammingWeight x + hammingWeight (T x))) := Nat.mul_le_mul_left 30 h20
      _ = 600 * (hammingWeight x + hammingWeight (T x)) := by ring
  obtain ⟨x_min, hx_ne, hx_eq⟩ :=
    matroidGirth_mem_of_pos (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) M
  have hg_R : (7 : ℝ) * (n : ℝ) ≤ 600 * (matroidGirth M : ℝ) := by
    exact_mod_cast (hx_eq ▸ hwt_lower x_min hx_ne : 7 * n ≤ 600 * matroidGirth M)
  rw [div_le_iff₀ (by norm_num), mul_comm (matroidGirth M : ℝ)]
  exact hg_R

end Cslib.Circuits.Linear.MatroidGirthLB

end
