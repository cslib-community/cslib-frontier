/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.KRW
public import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigdersonLeafSize
public import CslibFrontier.Computability.Communication.KhrapchenkoTiling
public import CslibFrontier.Computability.Communication.KRWUniversal
public import CslibFrontier.Computability.Communication.Rectangle
public import CslibFrontier.Computability.Communication.UniversalRelation
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.Formula.Andreev
import CslibFrontier.Computability.Circuit.Boolean.Formula.ParityComposition
import CslibFrontier.Computability.Circuit.Boolean.Spira
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional KRW Universal-Relation and Function-with-Universal Composition Lower Bounds

This file proves unconditional communication-complexity and protocol-leaf lower bounds for the
consistency-promised leaf-only KRW relations `KWUniversalCompose f n` (`KW_f ⋄_{KRW} U_n`),
`KRWUniversalCompose m n` (`U_m ⋄_{KRW} U_n`), and `KRWIterUniversalRel [m, n]` from
`CslibFrontier/Computability/Communication/KRWUniversal.lean`
[EdmondsImpagliazzoRudichSgall2001, HastadWigderson1993, GavinskyMeirWeinsteinWigderson2017,
KorothMeir2018].

1. **Two-level carrier equivalence (`krwIterInputPairEquiv`, `krwIterOutputPairEquiv`,
   `ecomplexity_krwIterUniversalRel_pair_eq`)**: identifies `KRWIterUniversalRel [m, n]` and
   `KRWUniversalCompose m n` via explicit input/output equivalences, equating their deterministic
   communication complexities.
2. **Walsh–Fourier–Hoffman non-equality tensor bound (`card_mul_card_le_of_forall_exists_eq`)**:
   for `t ≥ 1, n ≥ 1` and subsets `A, B ⊆ (Fin t → BitString n)` avoiding all coordinatewise
   non-equal pairs (`∀ X ∈ A, ∀ Y ∈ B, ∃ i, X i = Y i`), Walsh–Fourier orthogonality on the tensor
   clique graph `(K_{2^n})^{⊗ t}` gives `#A * #B * (2 ^ n - 1) ^ 2 ≤ (2 ^ (t * n)) ^ 2`, implying
   per-leaf fiber bounds on `KRWUniversalCompose m n`.
3. **Derangement diagonal and Hamming-1 fiber tiling bounds**:
   * An inductive derangement argument bounds `#(A_ℓ ∩ B_ℓ) ≤ 2 * 2 ^ (m * n)` on every valid leaf
     of `KRWUniversalCompose m n` (`m ≥ 1, n ≥ 1`), giving `2 ^ (m - 1) ≤ relTilingNumber` and
     `m - 1 ≤ ecomplexity (KRWUniversalCompose m n)`.
   * A Hamming-1 fiber counting bound gives `m * 2 ^ (n - 1) ≤ relTilingNumber` and
     `Nat.clog 2 m + n - 1 ≤ ecomplexity (KRWUniversalCompose m n)` for all `m ≥ 1, n ≥ 1` with no
     asymptotic threshold.
4. **Unconditional `KW_f ⋄_{KRW} U_n` composition
   (`two_pow_mul_formulaSize_le_mul_minLeafCount_kwUniversalCompose`,
   `clog_formulaSize_add_le_ecomplexity_kwUniversalCompose`)**
   [GavinskyMeirWeinsteinWigderson2017, KorothMeir2018]:
   For every `m ≥ 1, n ≥ 1` with `2 * m ≤ 2 ^ n` and every surjective `f : BooleanFunction m`,
   averaging a recursive `KW_f` leaf-completion protocol over uniform shared inner matrices
   `W : Fin m → BitString n` proves
   `2 ^ n * formulaSize f ≤ 4 * m * minLeafCount (KWUniversalCompose f n) Set.univ Set.univ`.
   Combining with the direct embedding `formulaDepth f ≤ CC(KW_f ⋄_{KRW} U_n)` yields for **all**
   `m ≥ 1, n ≥ 1` and **all** surjective `f : BooleanFunction m`:
   `Nat.clog 2 (formulaSize f) + n ≤ CC(KW_f ⋄_{KRW} U_n) + Nat.clog 2 (4 * m) + 1`,
   upgrading the elementary `max (formulaDepth f) n` envelope in `KRWUniversal.lean` to
   simultaneous `log₂ (formulaSize f) + n - O(log m)`. Via Spira's theorem [Spira1971] this also
   gives `(formulaDepth f : ℝ) / 4 + n ≤ CC(KW_f ⋄_{KRW} U_n) + Nat.clog 2 (4 * m) + 1` for every
   surjective `f`, and full slope-1 `formulaDepth f + n - O(log m)` on Shannon-hard `f`.
5. **Unconditional `U_m ⋄_{KRW} U_n` composition (`exists_add_le_ecomplexity_krwUniversalCompose`,
   `exists_add_le_ecomplexity_krwIterUniversalRel_pair`)**
   [EdmondsImpagliazzoRudichSgall2001, HastadWigderson1993]:
   Instantiating `KW_f ⋄_{KRW} U_n` on a Shannon-hard `f : BooleanFunction m` yields
   `m + n ≤ CC(KRWUniversalCompose m n) + Nat.clog 2 (12 * m ^ 2) + 1` for all `m ≥ M₀` and all
   `n ≥ 1` (and identically for `KRWIterUniversalRel [m, n]`).

## Scope

For `KWUniversalCompose f n`, the general lower bound is stated in terms of `formulaSize f`
(`log₂ L(f) + n - O(log m)`), matching the protocol-leaf-count formulation of
[GavinskyMeirWeinsteinWigderson2017] and the `O(log m)` additive slack of [KorothMeir2018], together
with the Spira `D(f)/4 + n - O(log m)` and Shannon-hard slope-1 `D(f) + n - O(log m)` corollaries.
For `KRWUniversalCompose m n`, the `O(log m)` additive loss comes from Shannon counting and the
recursive `m`-block union bound; tightening `O(log m)` to `O(1)` and extending to `k`-fold
`KRWIterUniversalRel` for `k ≥ 3` remain open.

## Main definitions

* `Cslib.Communication.krwIterInputPairEquiv`, `Cslib.Communication.krwIterOutputPairEquiv`:
  explicit carrier equivalences between two-level `KRWIterInput [m, n]` / `KRWIterOutput [m, n]`
  and `BitString m × (Fin m → BitString n)` / `Fin m × Fin n`.

## Main results

* `Cslib.Communication.ecomplexity_krwIterUniversalRel_pair_eq`: exact complexity equality between
  `KRWIterUniversalRel [m, n]` and `KRWUniversalCompose m n`.
* `Cslib.Communication.card_mul_card_le_of_forall_exists_eq`,
  `Cslib.Communication.card_slice_mul_le_of_krwUniversalCompose`,
  `Cslib.Communication.card_inter_fiber_le_of_krwUniversalCompose`: Walsh–Fourier–Hoffman tensor
  non-equality bound and per-leaf fiber bounds.
* `Cslib.Communication.two_pow_pred_le_relTilingNumber_krwUniversalCompose`,
  `Cslib.Communication.mul_two_pow_pred_le_relTilingNumber_krwUniversalCompose`,
  `Cslib.Communication.pred_le_ecomplexity_krwUniversalCompose_left`,
  `Cslib.Communication.clog_add_sub_one_le_ecomplexity_krwUniversalCompose`: unconditional
  derangement and Hamming-1 tiling and depth lower bounds on `KRWUniversalCompose m n`.
* `Cslib.Communication.two_pow_mul_formulaSize_le_mul_leafCount_kwUniversalCompose`,
  `Cslib.Communication.two_pow_mul_formulaSize_le_mul_minLeafCount_kwUniversalCompose`,
  `Cslib.Communication.clog_formulaSize_add_le_ecomplexity_kwUniversalCompose`,
  `Cslib.Communication.formulaDepth_div_four_add_le_ecomplexity_kwUniversalCompose`,
  `Cslib.Communication.exists_hard_function_formulaDepth_add_le_ecomplexity_kwUniversalCompose`:
  unconditional function-with-universal composition lower bounds on `KWUniversalCompose f n`
  [GavinskyMeirWeinsteinWigderson2017, KorothMeir2018].
* `Cslib.Communication.exists_add_le_ecomplexity_krwUniversalCompose`,
  `Cslib.Communication.exists_add_le_ecomplexity_krwIterUniversalRel_pair`: unconditional
  `m + n - O(log m)` lower bounds on `KRWUniversalCompose m n` and `KRWIterUniversalRel [m, n]`
  [EdmondsImpagliazzoRudichSgall2001, HastadWigderson1993].

## References

* [J. Edmonds, R. Impagliazzo, S. Rudich, and J. Sgall, *Communication complexity towards lower
  bounds on circuit depth*][EdmondsImpagliazzoRudichSgall2001]
* [D. Gavinsky, O. Meir, O. Weinstein, and A. Wigderson, *Toward Better Formula Lower Bounds: The
  Composition of a Function and a Universal Relation*][GavinskyMeirWeinsteinWigderson2017]
* [J. Håstad and A. Wigderson, *Composition of the Universal Relation*][HastadWigderson1993]
* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [S. Koroth and O. Meir, *Improved Composition Theorems for Functions and
  Relations*][KorothMeir2018]
* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString Cslib.BooleanFunction Cslib.Circuits.Boolean
open scoped Cslib.Circuits

/-! ### Section 1: Exact carrier equivalence `KRWIterUniversalRel [m, n] ↔ KRWUniversalCompose` -/

section CarrierEquiv

private theorem krwIterInputSingleton_eta {n : ℕ} (a : KRWIterInput [n]) :
    KRWIterInput.cons (match a with | .cons x _ => x) (fun _ => .nil) = a := by
  cases a with
  | cons x sub =>
    congr 1
    funext i
    cases sub i
    rfl

/-- Explicit input equivalence between two-level `KRWIterInput [m, n]` and the flat pair
`BitString m × (Fin m → BitString n)` used by `KRWUniversalCompose m n`. -/
def krwIterInputPairEquiv (m n : ℕ) :
    KRWIterInput [m, n] ≃ BitString m × (Fin m → BitString n) where
  toFun
    | .cons u X => (u, fun i => match X i with | .cons x _ => x)
  invFun p := .cons p.1 fun i => .cons (p.2 i) fun _ => .nil
  left_inv a := by
    cases a with
    | cons u X =>
      dsimp only
      congr 1
      funext i
      exact krwIterInputSingleton_eta (X i)
  right_inv p := by
    rcases p with ⟨u, X⟩
    rfl

@[simp] theorem krwIterInputPairEquiv_apply {m n : ℕ}
    (u : BitString m) (X : Fin m → KRWIterInput [n]) :
    krwIterInputPairEquiv m n (.cons u X) = (u, fun i => match X i with | .cons x _ => x) := by
  rfl

@[simp] theorem krwIterInputPairEquiv_symm_apply {m n : ℕ}
    (p : BitString m × (Fin m → BitString n)) :
    (krwIterInputPairEquiv m n).symm p = .cons p.1 fun i => .cons (p.2 i) fun _ => .nil := by
  rfl

/-- Explicit output equivalence between two-level `KRWIterOutput [m, n]` and `Fin m × Fin n`. -/
def krwIterOutputPairEquiv (m n : ℕ) :
    KRWIterOutput [m, n] ≃ Fin m × Fin n :=
  (krwIterOutputConsEquiv m [n]).trans
    (Equiv.prodCongr (Equiv.refl _)
      ((krwIterOutputConsEquiv n []).trans
        ((Equiv.prodCongr (Equiv.refl _) krwIterOutputNilEquiv).trans (Equiv.prodPUnit _))))

@[simp] theorem krwIterOutputPairEquiv_apply {m n : ℕ} (i : Fin m) (j : Fin n) :
    krwIterOutputPairEquiv m n (.cons i (.cons j .nil)) = (i, j) := by
  rfl

@[simp] theorem krwIterOutputPairEquiv_symm_apply {m n : ℕ} (p : Fin m × Fin n) :
    (krwIterOutputPairEquiv m n).symm p = .cons p.1 (.cons p.2 .nil) := by
  rfl

/-- Two-level `KRWIterUniversalRel [m, n]` coincides with `KRWUniversalCompose m n` under the
explicit carrier equivalences `krwIterInputPairEquiv` and `krwIterOutputPairEquiv`. -/
theorem krwIterUniversalRel_pair_iff {m n : ℕ}
    (a b : KRWIterInput [m, n]) (out : KRWIterOutput [m, n]) :
    KRWIterUniversalRel [m, n] a b out ↔
      KRWUniversalCompose m n (krwIterInputPairEquiv m n a) (krwIterInputPairEquiv m n b)
        (krwIterOutputPairEquiv m n out) := by
  cases a with
  | cons u X =>
    cases b with
    | cons v Y =>
      cases out with
      | cons i rest =>
        cases rest with
        | cons j rest' =>
          cases rest'
          have hsub : ∀ r : Fin m,
              KRWConsistent (X r) (Y r) ↔
                (match X r with | .cons x _ => x) ≠ (match Y r with | .cons y _ => y) := fun r => by
            cases hXr : X r with
            | cons x subX =>
              cases hYr : Y r with
              | cons y subY =>
                simp only [krwConsistent_cons, and_iff_left_iff_imp]
                intro _ _ _
                cases subX _
                cases subY _
                exact krwConsistent_nil
          have hans : KRWIterAnswer (X i) (Y i) (.cons j .nil) ↔
              DiffersAt (match X i with | .cons x _ => x)
                (match Y i with | .cons y _ => y) j := by
            cases hXi : X i with
            | cons x subX =>
              cases hYi : Y i with
              | cons y subY =>
                simp only [krwIterAnswer_singleton]
          simp only [krwIterUniversalRel_iff, krwConsistent_cons, krwIterAnswer_cons_cons,
            krwUniversalCompose_iff, krwIterInputPairEquiv, krwIterOutputPairEquiv_apply,
            Equiv.coe_fn_mk, hsub, hans]

/-- **Exact two-level complexity equivalence:** `KRWIterUniversalRel [m, n]` and
`KRWUniversalCompose m n` have the exact same deterministic communication complexity. -/
theorem ecomplexity_krwIterUniversalRel_pair_eq (m n : ℕ) :
    Protocol.ecomplexity (KRWIterUniversalRel [m, n]) Set.univ Set.univ =
      Protocol.ecomplexity (KRWUniversalCompose m n) Set.univ Set.univ := by
  refine le_antisymm ?_ ?_
  · refine Protocol.le_ecomplexity_iff.mpr fun p hp => ?_
    let q := (p.comap (krwIterInputPairEquiv m n) (krwIterInputPairEquiv m n)).map
      (krwIterOutputPairEquiv m n).symm
    have hq : q.Solves (KRWIterUniversalRel [m, n]) Set.univ Set.univ := by
      intro a _ b _
      rw [krwIterUniversalRel_pair_iff]
      simp only [q, Protocol.run_map, Protocol.run_comap, Equiv.apply_symm_apply]
      exact hp _ (Set.mem_univ _) _ (Set.mem_univ _)
    exact (Protocol.ecomplexity_le_depth hq).trans (by
      simp only [q, Protocol.depth_map, Protocol.depth_comap, le_rfl])
  · refine Protocol.le_ecomplexity_iff.mpr fun p hp => ?_
    let q := (p.comap (krwIterInputPairEquiv m n).symm (krwIterInputPairEquiv m n).symm).map
      (krwIterOutputPairEquiv m n)
    have hq : q.Solves (KRWUniversalCompose m n) Set.univ Set.univ := by
      intro a _ b _
      have h := (krwIterUniversalRel_pair_iff ((krwIterInputPairEquiv m n).symm a)
        ((krwIterInputPairEquiv m n).symm b) (p.run ((krwIterInputPairEquiv m n).symm a)
          ((krwIterInputPairEquiv m n).symm b))).mp
        (hp _ (Set.mem_univ _) _ (Set.mem_univ _))
      simp only [Equiv.apply_symm_apply] at h
      simpa only [q, Protocol.run_map, Protocol.run_comap] using h
    exact (Protocol.ecomplexity_le_depth hq).trans (by
      simp only [q, Protocol.depth_map, Protocol.depth_comap, le_rfl])

end CarrierEquiv

/-! ### Section 2: Walsh–Fourier–Hoffman non-equality tensor bound on `(K_{2^n})^{⊗ t}` -/

section FourierHoffmanTensor

private noncomputable def neqBlockWeight (n : ℕ) (S : Finset (Fin n)) : ℝ :=
  if S = ∅ then 1 - ((2 : ℝ) ^ n)⁻¹ else -((2 : ℝ) ^ n)⁻¹

private theorem neqBlock_fourier_eq {n : ℕ} (x y : BitString n) :
    (if x ≠ y then (1 : ℝ) else 0) =
      ∑ S : Finset (Fin n), neqBlockWeight n S * chi ℝ S x * chi ℝ S y := by
  have hsum : ∑ S : Finset (Fin n), chi ℝ S x * chi ℝ S y =
      if x = y then (2 : ℝ) ^ n else 0 := by
    simpa only [Fintype.card_fin] using (sum_chi_mul_chi x y : _ = _)
  have h2pos : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hsplit :
      ∑ S : Finset (Fin n), neqBlockWeight n S * chi ℝ S x * chi ℝ S y =
        1 - ((2 : ℝ) ^ n)⁻¹ * ∑ S : Finset (Fin n), chi ℝ S x * chi ℝ S y := by
    rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin n))),
      ← Finset.add_sum_erase Finset.univ (fun S => ((2 : ℝ) ^ n)⁻¹ * (chi ℝ S x * chi ℝ S y))
        (Finset.mem_univ (∅ : Finset (Fin n)))]
    simp only [neqBlockWeight, ↓reduceIte, chi_empty, mul_one]
    have htail :
        ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
            (if S = ∅ then 1 - ((2 : ℝ) ^ n)⁻¹ else -((2 : ℝ) ^ n)⁻¹) *
              chi ℝ S x * chi ℝ S y =
          -(∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
              ((2 : ℝ) ^ n)⁻¹ * (chi ℝ S x * chi ℝ S y)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hne : S ≠ ∅ := Finset.ne_of_mem_erase hS
      simp only [hne, ↓reduceIte]
      ring
    rw [htail]
    ring
  rw [hsplit, hsum]
  by_cases hxy : x = y
  · simp only [hxy, ne_eq, not_true_eq_false, ↓reduceIte, inv_mul_cancel₀ h2pos, sub_self]
  · simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte, mul_zero, sub_zero]

private theorem prod_abs_le_const_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i ∈ s, |f i| ≤ c) :
    ∏ i ∈ s, |f i| ≤ c ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) hc

private theorem abs_prod_neqBlockWeight_le {t n : ℕ} (hn : 1 ≤ n)
    {T : Fin t → Finset (Fin n)} (hT : T ≠ fun _ => ∅) :
    |∏ i : Fin t, neqBlockWeight n (T i)| ≤
      (1 - ((2 : ℝ) ^ n)⁻¹) ^ t / ((2 : ℝ) ^ n - 1) := by
  have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
    exact_mod_cast this
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hinv_le : ((2 : ℝ) ^ n)⁻¹ ≤ 1 - ((2 : ℝ) ^ n)⁻¹ := by
    have : ((2 : ℝ) ^ n)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h2ge
    linarith
  have h1sub_pos : (0 : ℝ) < 1 - ((2 : ℝ) ^ n)⁻¹ := by linarith
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin t, T i ≠ ∅ := by
    by_contra hall
    push Not at hall
    exact hT (funext hall)
  rw [Finset.abs_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hhead : |neqBlockWeight n (T i₀)| = ((2 : ℝ) ^ n)⁻¹ := by
    simp only [neqBlockWeight, hi₀, ↓reduceIte, abs_neg, abs_of_pos (inv_pos.mpr h2pos)]
  have hrest : ∏ i ∈ Finset.univ.erase i₀, |neqBlockWeight n (T i)| ≤
      (1 - ((2 : ℝ) ^ n)⁻¹) ^ (t - 1) := by
    have h1 := prod_abs_le_const_pow (Finset.univ.erase i₀) (fun i => neqBlockWeight n (T i))
      h1sub_pos.le fun i _ => by
        by_cases hi : T i = ∅
        · simp only [neqBlockWeight, hi, ↓reduceIte, abs_of_pos h1sub_pos, le_rfl]
        · simp only [neqBlockWeight, hi, ↓reduceIte, abs_neg,
            abs_of_pos (inv_pos.mpr h2pos), hinv_le]
    simpa only [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin] using h1
  have hratio : ((2 : ℝ) ^ n)⁻¹ * (1 - ((2 : ℝ) ^ n)⁻¹) ^ (t - 1) =
      (1 - ((2 : ℝ) ^ n)⁻¹) ^ t / ((2 : ℝ) ^ n - 1) := by
    have ht1 : 1 ≤ t := Fin.pos i₀
    have hpow : (1 - ((2 : ℝ) ^ n)⁻¹) ^ t =
        (1 - ((2 : ℝ) ^ n)⁻¹) * (1 - ((2 : ℝ) ^ n)⁻¹) ^ (t - 1) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
    rw [hpow, eq_div_iff hden_pos.ne']
    have hmul : ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n - 1) = 1 - ((2 : ℝ) ^ n)⁻¹ := by
      rw [mul_sub, inv_mul_cancel₀ h2pos.ne', mul_one]
    calc ((2 : ℝ) ^ n)⁻¹ * (1 - ((2 : ℝ) ^ n)⁻¹) ^ (t - 1) * ((2 : ℝ) ^ n - 1)
        = (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n - 1)) * (1 - ((2 : ℝ) ^ n)⁻¹) ^ (t - 1) := by ring
      _ = (1 - ((2 : ℝ) ^ n)⁻¹) * (1 - ((2 : ℝ) ^ n)⁻¹) ^ (t - 1) := by rw [hmul]
  rw [hhead, ← hratio]
  exact mul_le_mul_of_nonneg_left hrest (inv_nonneg.mpr h2pos.le)

private theorem sum_tensor_chi_sq {t n : ℕ} (A : Finset (Fin t → BitString n)) :
    ∑ T : Fin t → Finset (Fin n), (∑ X ∈ A, ∏ i : Fin t, chi ℝ (T i) (X i)) ^ 2 =
      (2 : ℝ) ^ (t * n) * (A.card : ℝ) := by
  have hsq : ∀ T : Fin t → Finset (Fin n),
      (∑ X ∈ A, ∏ i : Fin t, chi ℝ (T i) (X i)) ^ 2 =
        ∑ X ∈ A, ∑ Y ∈ A, ∏ i : Fin t, (chi ℝ (T i) (X i) * chi ℝ (T i) (Y i)) := fun T => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [← Finset.prod_mul_distrib]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hinner : ∀ X ∈ A,
      ∑ T : Fin t → Finset (Fin n),
          ∑ Y ∈ A, ∏ i : Fin t, (chi ℝ (T i) (X i) * chi ℝ (T i) (Y i)) =
        (2 : ℝ) ^ (t * n) := fun X hX => by
    rw [Finset.sum_comm]
    have hY : ∀ Y ∈ A,
        ∑ T : Fin t → Finset (Fin n), ∏ i : Fin t, (chi ℝ (T i) (X i) * chi ℝ (T i) (Y i)) =
          if X = Y then (2 : ℝ) ^ (t * n) else 0 := fun Y _ => by
      rw [← Fintype.prod_sum (fun i S => chi ℝ S (X i) * chi ℝ S (Y i))]
      have hcoord : ∀ i : Fin t,
          ∑ S : Finset (Fin n), chi ℝ S (X i) * chi ℝ S (Y i) =
            if X i = Y i then (2 : ℝ) ^ n else 0 := fun i => by
        simpa only [Fintype.card_fin] using (sum_chi_mul_chi (X i) (Y i) : _ = _)
      simp_rw [hcoord]
      by_cases hXY : X = Y
      · subst hXY
        simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
          mul_comm]
      · simp only [hXY, ↓reduceIte]
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hXY
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀, ↓reduceIte])
    rw [Finset.sum_congr rfl hY, Finset.sum_ite_eq A X, ite_eq_left hX]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Walsh–Fourier–Hoffman non-equality tensor bound:** on `(K_{2^n})^{⊗ t}` (`t ≥ 1, n ≥ 1`),
any rectangle `A × B ⊆ (Fin t → BitString n)²` avoiding all coordinatewise non-equal pairs
(`∀ X ∈ A, ∀ Y ∈ B, ∃ i, X i = Y i`) satisfies `#A * #B * (2 ^ n - 1) ^ 2 ≤ (2 ^ (t * n)) ^ 2`. -/
theorem card_mul_card_le_of_forall_exists_eq {t n : ℕ} (hn : 1 ≤ n)
    (A B : Finset (Fin t → BitString n))
    (havoid : ∀ X ∈ A, ∀ Y ∈ B, ∃ i : Fin t, X i = Y i) :
    A.card * B.card * (2 ^ n - 1) ^ 2 ≤ (2 ^ (t * n)) ^ 2 := by
  have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
    exact_mod_cast this
  have h1sub_pos : (0 : ℝ) < (1 - ((2 : ℝ) ^ n)⁻¹) ^ t := by
    have : ((2 : ℝ) ^ n)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h2ge
    exact pow_pos (by linarith) t
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
  -- Expand `∑_{X ∈ A} ∑_{Y ∈ B} ∏_i 1_{X i ≠ Y i} = 0` in the tensor Walsh–Fourier basis.
  have hzero :
      ∑ T : Fin t → Finset (Fin n),
        (∏ i : Fin t, neqBlockWeight n (T i)) *
          (∑ X ∈ A, ∏ i : Fin t, chi ℝ (T i) (X i)) *
          (∑ Y ∈ B, ∏ i : Fin t, chi ℝ (T i) (Y i)) = 0 := by
    have hpoint : ∀ X ∈ A, ∀ Y ∈ B,
        ∑ T : Fin t → Finset (Fin n),
          (∏ i : Fin t, neqBlockWeight n (T i)) *
            (∏ i : Fin t, chi ℝ (T i) (X i)) *
            (∏ i : Fin t, chi ℝ (T i) (Y i)) = 0 := fun X hX Y hY => by
      have hfactor :
          ∑ T : Fin t → Finset (Fin n),
            (∏ i : Fin t, neqBlockWeight n (T i)) *
              (∏ i : Fin t, chi ℝ (T i) (X i)) *
              (∏ i : Fin t, chi ℝ (T i) (Y i)) =
          ∏ i : Fin t, ∑ S : Finset (Fin n),
            neqBlockWeight n S * chi ℝ S (X i) * chi ℝ S (Y i) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      rw [hfactor]
      obtain ⟨i₀, hi₀⟩ := havoid X hX Y hY
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [← neqBlock_fourier_eq, ite_eq_right (not_not.mpr hi₀)]
    have hrearr :
        ∑ T : Fin t → Finset (Fin n),
          (∏ i : Fin t, neqBlockWeight n (T i)) *
            (∑ X ∈ A, ∏ i : Fin t, chi ℝ (T i) (X i)) *
            (∑ Y ∈ B, ∏ i : Fin t, chi ℝ (T i) (Y i)) =
        ∑ X ∈ A, ∑ Y ∈ B, ∑ T : Fin t → Finset (Fin n),
          (∏ i : Fin t, neqBlockWeight n (T i)) *
            (∏ i : Fin t, chi ℝ (T i) (X i)) *
            (∏ i : Fin t, chi ℝ (T i) (Y i)) := by
      have hT (T : Fin t → Finset (Fin n)) :
          (∏ i : Fin t, neqBlockWeight n (T i)) *
            (∑ X ∈ A, ∏ i : Fin t, chi ℝ (T i) (X i)) *
            (∑ Y ∈ B, ∏ i : Fin t, chi ℝ (T i) (Y i)) =
          ∑ X ∈ A, ∑ Y ∈ B,
            (∏ i : Fin t, neqBlockWeight n (T i)) *
              (∏ i : Fin t, chi ℝ (T i) (X i)) *
              (∏ i : Fin t, chi ℝ (T i) (Y i)) := by
        rw [Finset.mul_sum (s := A), Finset.sum_mul]
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [Finset.mul_sum]
      simp_rw [hT]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun X _ => Finset.sum_comm
    rw [hrearr]
    exact Finset.sum_eq_zero fun X hX => Finset.sum_eq_zero fun Y hY => hpoint X hX Y hY
  -- Separate the `T = 0` principal mode from the nontrivial modes `T ≠ 0`.
  let T₀ : Fin t → Finset (Fin n) := fun _ => ∅
  let aHat (T : Fin t → Finset (Fin n)) : ℝ := ∑ X ∈ A, ∏ i : Fin t, chi ℝ (T i) (X i)
  let bHat (T : Fin t → Finset (Fin n)) : ℝ := ∑ Y ∈ B, ∏ i : Fin t, chi ℝ (T i) (Y i)
  have hmain : (1 - ((2 : ℝ) ^ n)⁻¹) ^ t * (A.card : ℝ) * (B.card : ℝ) =
      -(∑ T ∈ Finset.univ.erase T₀, (∏ i : Fin t, neqBlockWeight n (T i)) * aHat T * bHat T) := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun T => (∏ i : Fin t, neqBlockWeight n (T i)) * aHat T * bHat T) (Finset.mem_univ T₀)
    have hT₀ : (∏ i : Fin t, neqBlockWeight n (T₀ i)) * aHat T₀ * bHat T₀ =
        (1 - ((2 : ℝ) ^ n)⁻¹) ^ t * (A.card : ℝ) * (B.card : ℝ) := by
      have ha0 : aHat T₀ = (A.card : ℝ) := by
        simp only [aHat, T₀, chi_empty, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul,
          mul_one]
      have hb0 : bHat T₀ = (B.card : ℝ) := by
        simp only [bHat, T₀, chi_empty, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul,
          mul_one]
      rw [ha0, hb0]
      simp only [T₀, neqBlockWeight, ↓reduceIte, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hsum0 : (∏ i : Fin t, neqBlockWeight n (T₀ i)) * aHat T₀ * bHat T₀ +
        ∑ T ∈ Finset.univ.erase T₀, (∏ i : Fin t, neqBlockWeight n (T i)) * aHat T * bHat T = 0 :=
      hsplit.trans hzero
    linarith
  have htail_le :
      (1 - ((2 : ℝ) ^ n)⁻¹) ^ t * (A.card : ℝ) * (B.card : ℝ) ≤
        ((1 - ((2 : ℝ) ^ n)⁻¹) ^ t / ((2 : ℝ) ^ n - 1)) *
          ∑ T ∈ Finset.univ.erase T₀, |aHat T| * |bHat T| := by
    calc (1 - ((2 : ℝ) ^ n)⁻¹) ^ t * (A.card : ℝ) * (B.card : ℝ)
        ≤ |(1 - ((2 : ℝ) ^ n)⁻¹) ^ t * (A.card : ℝ) * (B.card : ℝ)| := le_abs_self _
      _ = |∑ T ∈ Finset.univ.erase T₀,
            (∏ i : Fin t, neqBlockWeight n (T i)) * aHat T * bHat T| := by
            rw [hmain, abs_neg]
      _ ≤ ∑ T ∈ Finset.univ.erase T₀,
            |(∏ i : Fin t, neqBlockWeight n (T i)) * aHat T * bHat T| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ T ∈ Finset.univ.erase T₀,
            ((1 - ((2 : ℝ) ^ n)⁻¹) ^ t / ((2 : ℝ) ^ n - 1)) * (|aHat T| * |bHat T|) := by
            refine Finset.sum_le_sum fun T hT => ?_
            rw [abs_mul, abs_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (abs_prod_neqBlockWeight_le hn (Finset.ne_of_mem_erase hT))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = ((1 - ((2 : ℝ) ^ n)⁻¹) ^ t / ((2 : ℝ) ^ n - 1)) *
            ∑ T ∈ Finset.univ.erase T₀, |aHat T| * |bHat T| := (Finset.mul_sum _ _ _).symm
  have hcancel : (A.card : ℝ) * (B.card : ℝ) * ((2 : ℝ) ^ n - 1) ≤
      ∑ T : Fin t → Finset (Fin n), |aHat T| * |bHat T| := by
    have h1 : (A.card : ℝ) * (B.card : ℝ) ≤
        ((2 : ℝ) ^ n - 1)⁻¹ * ∑ T ∈ Finset.univ.erase T₀, |aHat T| * |bHat T| := by
      refine le_of_mul_le_mul_left ?_ h1sub_pos
      calc (1 - ((2 : ℝ) ^ n)⁻¹) ^ t * ((A.card : ℝ) * (B.card : ℝ))
          = (1 - ((2 : ℝ) ^ n)⁻¹) ^ t * (A.card : ℝ) * (B.card : ℝ) := by ring
        _ ≤ ((1 - ((2 : ℝ) ^ n)⁻¹) ^ t / ((2 : ℝ) ^ n - 1)) *
              ∑ T ∈ Finset.univ.erase T₀, |aHat T| * |bHat T| := htail_le
        _ = (1 - ((2 : ℝ) ^ n)⁻¹) ^ t *
              (((2 : ℝ) ^ n - 1)⁻¹ * ∑ T ∈ Finset.univ.erase T₀, |aHat T| * |bHat T|) := by
              rw [div_eq_mul_inv, mul_assoc]
    have h2 : (A.card : ℝ) * (B.card : ℝ) * ((2 : ℝ) ^ n - 1) ≤
        ∑ T ∈ Finset.univ.erase T₀, |aHat T| * |bHat T| := by
      have hmul := mul_le_mul_of_nonneg_right h1 hden_pos.le
      calc (A.card : ℝ) * (B.card : ℝ) * ((2 : ℝ) ^ n - 1)
          ≤ ((2 : ℝ) ^ n - 1)⁻¹ * (∑ T ∈ Finset.univ.erase T₀, |aHat T| * |bHat T|) *
              ((2 : ℝ) ^ n - 1) := hmul
        _ = (((2 : ℝ) ^ n - 1)⁻¹ * ((2 : ℝ) ^ n - 1)) *
              ∑ T ∈ Finset.univ.erase T₀, |aHat T| * |bHat T| := by ring
        _ = ∑ T ∈ Finset.univ.erase T₀, |aHat T| * |bHat T| := by
              rw [inv_mul_cancel₀ hden_pos.ne', one_mul]
    exact h2.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset T₀ _)
      (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hcs : (∑ T : Fin t → Finset (Fin n), |aHat T| * |bHat T|) ^ 2 ≤
      (∑ T : Fin t → Finset (Fin n), (aHat T) ^ 2) *
        (∑ T : Fin t → Finset (Fin n), (bHat T) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun T => |aHat T|) (g := fun T => |bHat T|)
    simpa only [sq_abs] using h
  have hreal : ((A.card : ℝ) * (B.card : ℝ) * ((2 : ℝ) ^ n - 1)) ^ 2 ≤
      ((2 : ℝ) ^ (t * n)) ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) := by
    calc ((A.card : ℝ) * (B.card : ℝ) * ((2 : ℝ) ^ n - 1)) ^ 2
        ≤ (∑ T : Fin t → Finset (Fin n), |aHat T| * |bHat T|) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hcancel 2
      _ ≤ (∑ T : Fin t → Finset (Fin n), (aHat T) ^ 2) *
            (∑ T : Fin t → Finset (Fin n), (bHat T) ^ 2) := hcs
      _ = ((2 : ℝ) ^ (t * n) * (A.card : ℝ)) * ((2 : ℝ) ^ (t * n) * (B.card : ℝ)) := by
            rw [sum_tensor_chi_sq A, sum_tensor_chi_sq B]
      _ = ((2 : ℝ) ^ (t * n)) ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) := by ring
  rcases Nat.eq_zero_or_pos (A.card * B.card) with hAB0 | hABpos
  · rw [hAB0, Nat.zero_mul]; exact Nat.zero_le _
  · have hABposR : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by exact_mod_cast hABpos
    have hreal2 :
        (A.card : ℝ) * (B.card : ℝ) * ((2 : ℝ) ^ n - 1) ^ 2 ≤ ((2 : ℝ) ^ (t * n)) ^ 2 := by
      refine le_of_mul_le_mul_right ?_ hABposR
      calc (A.card : ℝ) * (B.card : ℝ) * ((2 : ℝ) ^ n - 1) ^ 2 * ((A.card : ℝ) * (B.card : ℝ))
          = ((A.card : ℝ) * (B.card : ℝ) * ((2 : ℝ) ^ n - 1)) ^ 2 := by ring
        _ ≤ ((2 : ℝ) ^ (t * n)) ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) := hreal
    have hcast :
        ((A.card * B.card * (2 ^ n - 1) ^ 2 : ℕ) : ℝ) ≤ (((2 ^ (t * n)) ^ 2 : ℕ) : ℝ) := by
      have h1le : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1le, Nat.cast_ofNat, Nat.cast_one]
        using hreal2
    exact_mod_cast hcast

/-- **Per-leaf slice product bound for `KRWUniversalCompose m n`:** on any valid leaf `A × B`
labelled `(i*, j*)`, for any distinct outer strings `u ≠ v` and bit `c`, the slices
`A_{u, c} = {X | (u, X) ∈ A ∧ X i* j* = c}` and `B_{v, c} = {Y | (v, Y) ∈ B ∧ Y i* j* = c}`
satisfy `#A_{u,c} * #B_{v,c} * (2 ^ n - 1) ^ 2 ≤ (2 ^ (m * n)) ^ 2`. -/
theorem card_slice_mul_le_of_krwUniversalCompose {m n : ℕ} (hn : 1 ≤ n)
    {A B : Set (BitString m × (Fin m → BitString n))} {out : Fin m × Fin n}
    (hrect : ∀ a ∈ A, ∀ b ∈ B, KRWUniversalCompose m n a b out)
    {u v : BitString m} (huv : u ≠ v) (c : Bool)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    (Finset.univ.filter fun X : Fin m → BitString n => (u, X) ∈ A ∧ X out.1 out.2 = c).card *
      (Finset.univ.filter fun Y : Fin m → BitString n => (v, Y) ∈ B ∧ Y out.1 out.2 = c).card *
      (2 ^ n - 1) ^ 2 ≤ (2 ^ (m * n)) ^ 2 := by
  classical
  let diffS : Finset (Fin m) := Finset.univ.filter fun i => u i ≠ v i
  set t := diffS.card
  let e : Fin t ≃ {i : Fin m // i ∈ diffS} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe diffS)).symm
  let proj (X : Fin m → BitString n) : Fin t → BitString n := fun k => X (e k).val
  let Au := Finset.univ.filter fun X : Fin m → BitString n => (u, X) ∈ A ∧ X out.1 out.2 = c
  let Bv := Finset.univ.filter fun Y : Fin m → BitString n => (v, Y) ∈ B ∧ Y out.1 out.2 = c
  let PA : Finset (Fin t → BitString n) := Au.image proj
  let PB : Finset (Fin t → BitString n) := Bv.image proj
  have havoid : ∀ x ∈ PA, ∀ y ∈ PB, ∃ k : Fin t, x k = y k := by
    intro x hx y hy
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hy
    simp only [Au, Bv, Finset.mem_filter, Finset.mem_univ, true_and] at hX hY
    by_contra hnone
    push Not at hnone
    have hcons : ∀ i : Fin m, u i ≠ v i → X i ≠ Y i := by
      intro i hi
      have himem : i ∈ diffS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hk := hnone (e.symm ⟨i, himem⟩)
      simpa only [proj, Equiv.apply_symm_apply] using hk
    have hdiff := (krwUniversalCompose_iff.mp (hrect (u, X) hX.1 (v, Y) hY.1)) ⟨huv, hcons⟩
    exact hdiff (hX.2.trans hY.2.symm)
  have htensor := card_mul_card_le_of_forall_exists_eq hn PA PB havoid
  -- Bound `#Au ≤ #PA * 2 ^ ((m - t) * n)` and `#Bv ≤ #PB * 2 ^ ((m - t) * n)` by counting fibers.
  have hfiber (S : Finset (Fin m → BitString n)) :
      S.card ≤ (S.image proj).card * 2 ^ ((m - t) * n) := by
    let complS : Finset (Fin m) := Finset.univ \ diffS
    have hcompl_card : complS.card = m - t := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    let toPair (X : Fin m → BitString n) :
        (Fin t → BitString n) × ({i : Fin m // i ∈ complS} → BitString n) :=
      (proj X, fun j => X j.val)
    have hinj : Function.Injective toPair := by
      intro X Y hXY
      funext i
      by_cases hi : i ∈ diffS
      · have := congrFun (congrArg Prod.fst hXY) (e.symm ⟨i, hi⟩)
        simpa only [toPair, proj, Equiv.apply_symm_apply] using this
      · have hci : i ∈ complS := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
        exact congrFun (congrArg Prod.snd hXY) ⟨i, hci⟩
    have hsub : S.image toPair ⊆
        (S.image proj) ×ˢ (Finset.univ : Finset ({i : Fin m // i ∈ complS} → BitString n)) := by
      intro p hp
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem proj hX, Finset.mem_univ _⟩
    calc S.card = (S.image toPair).card := (Finset.card_image_of_injective S hinj).symm
      _ ≤ ((S.image proj) ×ˢ
            (Finset.univ : Finset ({i : Fin m // i ∈ complS} → BitString n))).card :=
          Finset.card_le_card hsub
      _ = (S.image proj).card *
            Fintype.card ({i : Fin m // i ∈ complS} → BitString n) := by
          rw [Finset.card_product, Finset.card_univ]
      _ = (S.image proj).card * 2 ^ ((m - t) * n) := by
          congr 1
          rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            Fintype.card_coe, hcompl_card, ← pow_mul, mul_comm]
  have ht_le : t ≤ m := by
    calc t = diffS.card := rfl
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := Fintype.card_fin m
  have hpow : (2 ^ (t * n)) ^ 2 * (2 ^ ((m - t) * n)) ^ 2 = (2 ^ (m * n)) ^ 2 := by
    rw [← mul_pow, ← pow_add, ← Nat.add_mul, Nat.add_sub_cancel' ht_le]
  calc Au.card * Bv.card * (2 ^ n - 1) ^ 2
      ≤ (PA.card * 2 ^ ((m - t) * n)) * (PB.card * 2 ^ ((m - t) * n)) * (2 ^ n - 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (hfiber Au) (hfiber Bv))
    _ = (PA.card * PB.card * (2 ^ n - 1) ^ 2) * (2 ^ ((m - t) * n)) ^ 2 := by ring
    _ ≤ (2 ^ (t * n)) ^ 2 * (2 ^ ((m - t) * n)) ^ 2 := Nat.mul_le_mul_right _ htensor
    _ = (2 ^ (m * n)) ^ 2 := hpow

/-- **Per-leaf cross-fiber intersection bound:** on any valid leaf `A × B` of
`KRWUniversalCompose m n` (`n ≥ 1`), for any distinct outer strings `u ≠ v`,
`#(A_u ∩ B_v) * (2 ^ n - 1) ≤ 2 * 2 ^ (m * n)`. -/
theorem card_inter_fiber_le_of_krwUniversalCompose {m n : ℕ} (hn : 1 ≤ n)
    {A B : Set (BitString m × (Fin m → BitString n))} {out : Fin m × Fin n}
    (hrect : ∀ a ∈ A, ∀ b ∈ B, KRWUniversalCompose m n a b out)
    {u v : BitString m} (huv : u ≠ v)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    (Finset.univ.filter fun W : Fin m → BitString n => (u, W) ∈ A ∧ (v, W) ∈ B).card *
      (2 ^ n - 1) ≤ 2 * 2 ^ (m * n) := by
  classical
  let S := Finset.univ.filter fun W : Fin m → BitString n => (u, W) ∈ A ∧ (v, W) ∈ B
  let S₀ := S.filter fun W => W out.1 out.2 = false
  let S₁ := S.filter fun W => W out.1 out.2 = true
  have hsplit : S.card = S₀.card + S₁.card := by
    have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun W h0 h1 =>
      Bool.noConfusion ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2)
    have hunion : S₀ ∪ S₁ = S := by
      ext W
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
      cases W out.1 out.2 <;> simp
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hhalf (c : Bool) :
      (S.filter fun W => W out.1 out.2 = c).card * (2 ^ n - 1) ≤ 2 ^ (m * n) := by
    let Au := Finset.univ.filter fun X : Fin m → BitString n => (u, X) ∈ A ∧ X out.1 out.2 = c
    let Bv := Finset.univ.filter fun Y : Fin m → BitString n => (v, Y) ∈ B ∧ Y out.1 out.2 = c
    have hleA : (S.filter fun W => W out.1 out.2 = c).card ≤ Au.card :=
      Finset.card_le_card fun W hW => by
        simp only [S, Au, Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
        exact ⟨hW.1.1, hW.2⟩
    have hleB : (S.filter fun W => W out.1 out.2 = c).card ≤ Bv.card :=
      Finset.card_le_card fun W hW => by
        simp only [S, Bv, Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
        exact ⟨hW.1.2, hW.2⟩
    have hsq : ((S.filter fun W => W out.1 out.2 = c).card * (2 ^ n - 1)) ^ 2 ≤
        (2 ^ (m * n)) ^ 2 := by
      calc ((S.filter fun W => W out.1 out.2 = c).card * (2 ^ n - 1)) ^ 2
          = (S.filter fun W => W out.1 out.2 = c).card *
              (S.filter fun W => W out.1 out.2 = c).card * (2 ^ n - 1) ^ 2 := by ring
        _ ≤ Au.card * Bv.card * (2 ^ n - 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hleA hleB)
        _ ≤ (2 ^ (m * n)) ^ 2 := card_slice_mul_le_of_krwUniversalCompose hn hrect huv c
    by_contra hlt
    push Not at hlt
    have hlt_sq : (2 ^ (m * n)) ^ 2 <
        ((S.filter fun W => W out.1 out.2 = c).card * (2 ^ n - 1)) ^ 2 :=
      Nat.pow_lt_pow_left hlt two_ne_zero
    omega
  have h0 : S₀.card * (2 ^ n - 1) ≤ 2 ^ (m * n) := hhalf false
  have h1 : S₁.card * (2 ^ n - 1) ≤ 2 ^ (m * n) := hhalf true
  rw [hsplit, Nat.add_mul]
  omega

end FourierHoffmanTensor

/-! ### Section 3: Derangement diagonal bound and Hamming-1 fiber tiling bound -/

section DerangementAndHammingFiber

/-- **Inductive derangement bound:** any set `S ⊆ BitString m × (Fin m → BitString n)` avoiding all
consistency-valid distinct-outer pairs (`∀ a ∈ S, ∀ b ∈ S, a.1 ≠ b.1 → ∃ i, a.1 i ≠ b.1 i ∧
a.2 i = b.2 i`) has cardinality at most `2 ^ (m * n)` (for `1 ≤ n`). -/
private theorem card_le_two_pow_mul_of_forall_ne_exists_eq {n : ℕ} (hn : 1 ≤ n) :
    ∀ (m : ℕ) (S : Finset (BitString m × (Fin m → BitString n))),
      (∀ a ∈ S, ∀ b ∈ S, a.1 ≠ b.1 → ∃ i : Fin m, a.1 i ≠ b.1 i ∧ a.2 i = b.2 i) →
      S.card ≤ 2 ^ (m * n)
  | 0, S, _ => by
    calc S.card ≤ (Finset.univ : Finset (BitString 0 × (Fin 0 → BitString n))).card :=
          Finset.card_le_univ _
      _ = 1 := by simp
      _ = 2 ^ (0 * n) := by simp
  | m + 1, S, hS => by
    classical
    let e : BitString n := fun _ => true
    have he_ne : ∀ x : BitString n, x ≠ x + e := fun x h => by
      have h0 := congrFun h ⟨0, hn⟩
      simp only [Pi.add_apply, Bool.add_eq_xor, e] at h0
      cases hx : x ⟨0, hn⟩ <;> simp_all
    let splitHead (a : BitString (m + 1) × (Fin (m + 1) → BitString n)) :
        BitString m × (Fin m → BitString n) :=
      (Fin.tail a.1, Fin.tail a.2)
    let side (c : Bool) (x : BitString n) : Finset (BitString m × (Fin m → BitString n)) :=
      (S.filter fun a => a.1 0 = c ∧ a.2 0 = x).image splitHead
    let L := side false
    let R := side true
    have hside_card (c : Bool) (x : BitString n) :
        (side c x).card = (S.filter fun a => a.1 0 = c ∧ a.2 0 = x).card := by
      refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
      have ht1 : Fin.tail a.1 = Fin.tail b.1 := congrArg Prod.fst hab
      have ht2 : Fin.tail a.2 = Fin.tail b.2 := congrArg Prod.snd hab
      refine Prod.ext (Fin.cons_self_tail a.1 ▸ Fin.cons_self_tail b.1 ▸ ?_)
        (Fin.cons_self_tail a.2 ▸ Fin.cons_self_tail b.2 ▸ ?_)
      · rw [ha.2.1, hb.2.1, ht1]
      · rw [ha.2.2, hb.2.2, ht2]
    have hpair (x : BitString n) : (L x).card + (R (x + e)).card ≤ 2 ^ (m * n) := by
      have hdisj : Disjoint (L x) (R (x + e)) := by
        rw [Finset.disjoint_left]
        intro p hpL hpR
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpL
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hpR
        simp only [Finset.mem_filter] at ha hb
        have hne0 : a.1 ≠ b.1 := fun h => by
          have := congrFun h 0
          rw [ha.2.1, hb.2.1] at this
          exact Bool.noConfusion this
        obtain ⟨i, hi1, hi2⟩ := hS a ha.1 b hb.1 hne0
        refine Fin.cases ?_ (fun i' => ?_) i hi1 hi2
        · intro _ h0
          exact he_ne x (ha.2.2.symm.trans (h0.trans hb.2.2))
        · intro htail _
          exact htail (congrFun (congrArg Prod.fst hba).symm i')
      have hunion : ∀ p ∈ L x ∪ R (x + e), ∀ q ∈ L x ∪ R (x + e),
          p.1 ≠ q.1 → ∃ i : Fin m, p.1 i ≠ q.1 i ∧ p.2 i = q.2 i := by
        intro p hp q hq hpq
        have hlift (a b : BitString (m + 1) × (Fin (m + 1) → BitString n))
            (ha : a ∈ S) (hb : b ∈ S) (h0 : a.1 0 = b.1 0 ∨ a.2 0 ≠ b.2 0)
            (htail : Fin.tail a.1 ≠ Fin.tail b.1) :
            ∃ i : Fin m, Fin.tail a.1 i ≠ Fin.tail b.1 i ∧ Fin.tail a.2 i = Fin.tail b.2 i := by
          obtain ⟨i, hi1, hi2⟩ := hS a ha b hb (fun h => htail (congrArg Fin.tail h))
          refine Fin.cases ?_ (fun i' h1 h2 => ⟨i', h1, h2⟩) i hi1 hi2
          intro h1 h2
          exact h0.elim (absurd · h1) (absurd h2)
        have hmem_side (c : Bool) (y : BitString n) (r : BitString m × (Fin m → BitString n))
            (hr : r ∈ side c y) :
            ∃ a ∈ S, a.1 0 = c ∧ a.2 0 = y ∧ splitHead a = r := by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
          simp only [Finset.mem_filter] at ha
          exact ⟨a, ha.1, ha.2.1, ha.2.2, rfl⟩
        rcases Finset.mem_union.mp hp with hpL | hpR <;>
          rcases Finset.mem_union.mp hq with hqL | hqR
        · obtain ⟨a, ha, ha0, _, rfl⟩ := hmem_side false x p hpL
          obtain ⟨b, hb, hb0, _, rfl⟩ := hmem_side false x q hqL
          exact hlift a b ha hb (Or.inl (ha0.trans hb0.symm)) hpq
        · obtain ⟨a, ha, _, ha2, rfl⟩ := hmem_side false x p hpL
          obtain ⟨b, hb, _, hb2, rfl⟩ := hmem_side true (x + e) q hqR
          exact hlift a b ha hb (Or.inr (by rw [ha2, hb2]; exact he_ne x)) hpq
        · obtain ⟨a, ha, _, ha2, rfl⟩ := hmem_side true (x + e) p hpR
          obtain ⟨b, hb, _, hb2, rfl⟩ := hmem_side false x q hqL
          exact hlift a b ha hb (Or.inr (by rw [ha2, hb2]; exact (he_ne x).symm)) hpq
        · obtain ⟨a, ha, ha0, _, rfl⟩ := hmem_side true (x + e) p hpR
          obtain ⟨b, hb, hb0, _, rfl⟩ := hmem_side true (x + e) q hqR
          exact hlift a b ha hb (Or.inl (ha0.trans hb0.symm)) hpq
      rw [← Finset.card_union_of_disjoint hdisj]
      exact card_le_two_pow_mul_of_forall_ne_exists_eq hn m (L x ∪ R (x + e)) hunion
    have hsumS : S.card = ∑ x : BitString n, (L x).card + ∑ x : BitString n, (R x).card := by
      have hside_sum (c : Bool) :
          (S.filter fun a => a.1 0 = c).card = ∑ x : BitString n, (side c x).card := by
        simp_rw [hside_card]
        rw [← Finset.card_biUnion]
        · congr 1; ext a
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun ⟨ha, hc⟩ => ⟨a.2 0, ha, hc, rfl⟩, fun ⟨_, ha, hc, _⟩ => ⟨ha, hc⟩⟩
        · intro x _ y _ hxy
          rw [Function.onFun, Finset.disjoint_left]
          intro a hax hay
          simp only [Finset.mem_filter] at hax hay
          exact hxy (hax.2.2.symm.trans hay.2.2)
      rw [← hside_sum false, ← hside_sum true, ← Finset.card_union_of_disjoint]
      · congr 1; ext a
        simp only [Finset.mem_union, Finset.mem_filter]
        cases a.1 0 <;> simp
      · rw [Finset.disjoint_left]
        intro a h0a h1a
        simp only [Finset.mem_filter] at h0a h1a
        exact Bool.noConfusion (h0a.2.symm.trans h1a.2)
    have hshift : ∑ x : BitString n, (R x).card = ∑ x : BitString n, (R (x + e)).card :=
      (Fintype.sum_equiv (Equiv.addRight e) (fun x => (R (x + e)).card)
        (fun x => (R x).card) (fun _ => rfl)).symm
    calc S.card
        = ∑ x : BitString n, ((L x).card + (R (x + e)).card) := by
            rw [hsumS, hshift, Finset.sum_add_distrib]
      _ ≤ ∑ _x : BitString n, 2 ^ (m * n) := Finset.sum_le_sum fun x _ => hpair x
      _ = 2 ^ n * 2 ^ (m * n) := by simp [Finset.sum_const]
      _ = 2 ^ ((m + 1) * n) := by rw [← pow_add, Nat.succ_mul, add_comm]

/-- **Derangement rectangle-tiling lower bound:** every rectangle partition solving
`KRWUniversalCompose m n` (`1 ≤ n`) has at least `2 ^ (m - 1)` pieces (and at least `2 ^ m / 2`,
i.e. `m - 1` bits, upgraded to `m` via `UniversalRel` or `n ≥ 2`). -/
theorem two_pow_pred_le_relTilingNumber_krwUniversalCompose {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((2 ^ (m - 1) : ℕ) : ℕ∞) ≤
      relTilingNumber (KRWUniversalCompose m n) Set.univ Set.univ := by
  classical
  refine le_relTilingNumber_iff.mpr fun P hP => Nat.cast_le.mpr ?_
  have hP' := RectanglePartition.solves_iff.mp hP
  have hpiece (r : Fin P.size) :
      (Finset.univ.filter fun a : BitString m × (Fin m → BitString n) =>
        a ∈ P.alice r ∧ a ∈ P.bob r).card ≤ 2 * 2 ^ (m * n) := by
    let S := Finset.univ.filter fun a : BitString m × (Fin m → BitString n) =>
      a ∈ P.alice r ∧ a ∈ P.bob r
    let S₀ := S.filter fun a => a.2 (P.output r).1 (P.output r).2 = false
    let S₁ := S.filter fun a => a.2 (P.output r).1 (P.output r).2 = true
    have hhalf (c : Bool) :
        (S.filter fun a => a.2 (P.output r).1 (P.output r).2 = c).card ≤ 2 ^ (m * n) := by
      refine card_le_two_pow_mul_of_forall_ne_exists_eq hn m _ fun a ha b hb hab => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      by_contra hnone
      push Not at hnone
      have hdiff := (krwUniversalCompose_iff.mp
        (hP' r a (Set.mem_univ _) b (Set.mem_univ _) ha.1.1 hb.1.2)) ⟨hab, hnone⟩
      exact hdiff (ha.2.trans hb.2.symm)
    have hsplit : S.card = S₀.card + S₁.card := by
      have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun a h0 h1 =>
        Bool.noConfusion ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2)
      have hunion : S₀ ∪ S₁ = S := by
        ext a
        simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
        cases a.2 (P.output r).1 (P.output r).2 <;> simp
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have h0 : S₀.card ≤ 2 ^ (m * n) := hhalf false
    have h1 : S₁.card ≤ 2 ^ (m * n) := hhalf true
    change S.card ≤ 2 * 2 ^ (m * n)
    omega
  have hcov : (Finset.univ : Finset (BitString m × (Fin m → BitString n))) ⊆
      Finset.univ.biUnion fun r : Fin P.size =>
        Finset.univ.filter fun a => a ∈ P.alice r ∧ a ∈ P.bob r := by
    intro a _
    obtain ⟨r, hr, _⟩ := P.partition a a
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  have hcard_univ : (Finset.univ : Finset (BitString m × (Fin m → BitString n))).card =
      2 ^ m * 2 ^ (m * n) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm n m]
  have htot : 2 ^ m * 2 ^ (m * n) ≤ P.size * (2 * 2 ^ (m * n)) := by
    calc 2 ^ m * 2 ^ (m * n)
        = (Finset.univ : Finset (BitString m × (Fin m → BitString n))).card := hcard_univ.symm
      _ ≤ (Finset.univ.biUnion fun r : Fin P.size =>
            Finset.univ.filter fun a => a ∈ P.alice r ∧ a ∈ P.bob r).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ r : Fin P.size,
            (Finset.univ.filter fun a => a ∈ P.alice r ∧ a ∈ P.bob r).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin P.size, 2 * 2 ^ (m * n) := Finset.sum_le_sum fun r _ => hpiece r
      _ = P.size * (2 * 2 ^ (m * n)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hpow : 2 ^ m = 2 ^ (m - 1) * 2 := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  have hpos : 0 < 2 * 2 ^ (m * n) := Nat.mul_pos two_pos Nat.one_le_two_pow
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc 2 ^ (m - 1) * (2 * 2 ^ (m * n)) = (2 ^ (m - 1) * 2) * 2 ^ (m * n) := by ring
    _ = 2 ^ m * 2 ^ (m * n) := by rw [← hpow]
    _ ≤ P.size * (2 * 2 ^ (m * n)) := htot

/-- Elementary inequality `k * 2 ^ (m * n - k * n) ≤ 2 ^ ((m - 1) * n)` for `1 ≤ k ≤ m, 1 ≤ n`. -/
private theorem mul_two_pow_sub_le_two_pow_pred_mul {m n k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hn : 1 ≤ n) :
    k * 2 ^ ((m - k) * n) ≤ 2 ^ ((m - 1) * n) := by
  have hk_pow : k ≤ 2 ^ ((k - 1) * n) := by
    have h1 : k ≤ 2 ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ k' => exact Nat.succ_le_of_lt (Nat.lt_two_pow_self)
    exact h1.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ hn))
  calc k * 2 ^ ((m - k) * n)
      ≤ 2 ^ ((k - 1) * n) * 2 ^ ((m - k) * n) := Nat.mul_le_mul_right _ hk_pow
    _ = 2 ^ ((k - 1) * n + (m - k) * n) := (pow_add 2 _ _).symm
    _ = 2 ^ ((m - 1) * n) := by
        congr 1
        rw [← Nat.add_mul]
        congr 1
        omega

/-- **Hamming-1 fiber leaf bound:** on any valid leaf `A × B` of `KRWUniversalCompose m n`
(`1 ≤ m, 1 ≤ n`) and bit `c`, summing `#(A_{u, c} ∩ B_{u ⊕ e_i, c})` over all `u : BitString m`
and all `i : Fin m` is at most `2 ^ m * 2 ^ ((m - 1) * n)`. -/
theorem sum_hammingOne_inter_leaf_krwUniversalCompose_le {m n : ℕ} (hn : 1 ≤ n)
    {A B : Set (BitString m × (Fin m → BitString n))} {out : Fin m × Fin n}
    (hrect : ∀ a ∈ A, ∀ b ∈ B, KRWUniversalCompose m n a b out) (c : Bool)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    ∑ u : BitString m, ∑ i : Fin m,
      (Finset.univ.filter fun W : Fin m → BitString n =>
        (u, W) ∈ A ∧ (Function.update u i (!u i), W) ∈ B ∧ W out.1 out.2 = c).card ≤
      2 ^ m * 2 ^ ((m - 1) * n) := by
  classical
  have hu_le (u : BitString m) :
      ∑ i : Fin m,
        (Finset.univ.filter fun W : Fin m → BitString n =>
          (u, W) ∈ A ∧ (Function.update u i (!u i), W) ∈ B ∧ W out.1 out.2 = c).card ≤
        2 ^ ((m - 1) * n) := by
    let Au : Finset (Fin m → BitString n) :=
      Finset.univ.filter fun W => (u, W) ∈ A ∧ W out.1 out.2 = c
    let active : Finset (Fin m) :=
      Finset.univ.filter fun i =>
        ∃ W : Fin m → BitString n,
          (u, W) ∈ A ∧ (Function.update u i (!u i), W) ∈ B ∧ W out.1 out.2 = c
    have hsum_active :
        ∑ i : Fin m,
            (Finset.univ.filter fun W : Fin m → BitString n =>
              (u, W) ∈ A ∧ (Function.update u i (!u i), W) ∈ B ∧ W out.1 out.2 = c).card ≤
          active.card * Au.card := by
      have hsub : ∀ i : Fin m,
          (Finset.univ.filter fun W : Fin m → BitString n =>
            (u, W) ∈ A ∧ (Function.update u i (!u i), W) ∈ B ∧ W out.1 out.2 = c).card ≤
            if i ∈ active then Au.card else 0 := fun i => by
        by_cases hi : i ∈ active
        · rw [ite_eq_left hi]
          exact Finset.card_le_card fun W hW => by
            simp only [Au, Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
            exact ⟨hW.1, hW.2.2⟩
        · rw [ite_eq_right hi]
          have hempty : (Finset.univ.filter fun W : Fin m → BitString n =>
              (u, W) ∈ A ∧ (Function.update u i (!u i), W) ∈ B ∧ W out.1 out.2 = c) = ∅ := by
            refine Finset.eq_empty_of_forall_notMem fun W hW => hi ?_
            simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
            exact ⟨W, hW⟩
          rw [hempty, Finset.card_empty]
      calc ∑ i : Fin m, _
          ≤ ∑ i : Fin m, if i ∈ active then Au.card else 0 := Finset.sum_le_sum fun i _ => hsub i
        _ = active.card * Au.card := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
    rcases Nat.eq_zero_or_pos active.card with hact0 | hact_pos
    · rw [hact0, Nat.zero_mul] at hsum_active
      exact hsum_active.trans (Nat.zero_le _)
    · -- For every `i ∈ active`, pick a witness `W_i` with `(u ⊕ e_i, W_i) ∈ B`; every `W ∈ Au`
      -- must satisfy `W i = W_i i`, pinning all `active.card` coordinates of `W`.
      have hpin : ∀ i ∈ active, ∃ z : BitString n, ∀ W ∈ Au, W i = z := by
        intro i hi
        simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨W₀, _, hB₀, hbit₀⟩ := hi
        refine ⟨W₀ i, fun W hW => ?_⟩
        simp only [Au, Finset.mem_filter, Finset.mem_univ, true_and] at hW
        by_contra hne
        have huv : u ≠ Function.update u i (!u i) := fun h => by
          have hi0 := congrFun h i
          rw [Function.update_self] at hi0
          cases hu : u i <;> rw [hu] at hi0 <;> exact Bool.noConfusion hi0
        have hcons : ∀ j : Fin m, u j ≠ Function.update u i (!u i) j → W j ≠ W₀ j := by
          intro j hj
          by_cases hji : j = i
          · subst hji; exact hne
          · rw [Function.update_of_ne hji] at hj
            exact absurd rfl hj
        have hdiff := (krwUniversalCompose_iff.mp
          (hrect (u, W) hW.1 (Function.update u i (!u i), W₀) hB₀)) ⟨huv, hcons⟩
        exact hdiff (hW.2.trans hbit₀.symm)
      choose z hz using hpin
      let complA : Finset (Fin m) := Finset.univ \ active
      have hcompl_card : complA.card = m - active.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hAu_le : Au.card ≤ 2 ^ ((m - active.card) * n) := by
        let proj (W : Fin m → BitString n) : {j : Fin m // j ∈ complA} → BitString n :=
          fun j => W j.val
        have hinj : Set.InjOn proj (Au : Set (Fin m → BitString n)) := by
          intro W₁ hW₁ W₂ hW₂ hproj
          funext j
          by_cases hj : j ∈ active
          · exact (hz j hj W₁ hW₁).trans (hz j hj W₂ hW₂).symm
          · have hcj : j ∈ complA := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
            exact congrFun hproj ⟨j, hcj⟩
        calc Au.card = (Au.image proj).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset ({j : Fin m // j ∈ complA} → BitString n)).card :=
              Finset.card_le_univ _
          _ = 2 ^ ((m - active.card) * n) := by
              rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin, Fintype.card_coe, hcompl_card, ← pow_mul, mul_comm]
      have hact_le : active.card ≤ m :=
        (Finset.card_le_univ active).trans_eq (Fintype.card_fin m)
      exact hsum_active.trans ((Nat.mul_le_mul_left _ hAu_le).trans
        (mul_two_pow_sub_le_two_pow_pred_mul hact_pos hact_le hn))
  calc ∑ u : BitString m, ∑ i : Fin m, _
      ≤ ∑ _u : BitString m, 2 ^ ((m - 1) * n) := Finset.sum_le_sum fun u _ => hu_le u
    _ = 2 ^ m * 2 ^ ((m - 1) * n) := by simp [Finset.sum_const]

/-- **Hamming-1 rectangle-tiling lower bound:** for every `1 ≤ m` and `1 ≤ n`, every rectangle
partition solving `KRWUniversalCompose m n` has at least `m * 2 ^ (n - 1)` pieces. -/
theorem mul_two_pow_pred_le_relTilingNumber_krwUniversalCompose {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((m * 2 ^ (n - 1) : ℕ) : ℕ∞) ≤
      relTilingNumber (KRWUniversalCompose m n) Set.univ Set.univ := by
  classical
  refine le_relTilingNumber_iff.mpr fun P hP => Nat.cast_le.mpr ?_
  have hP' := RectanglePartition.solves_iff.mp hP
  have hpiece (r : Fin P.size) :
      ∑ u : BitString m, ∑ i : Fin m,
        (Finset.univ.filter fun W : Fin m → BitString n =>
          (u, W) ∈ P.alice r ∧ (Function.update u i (!u i), W) ∈ P.bob r).card ≤
        2 * (2 ^ m * 2 ^ ((m - 1) * n)) := by
    have hsplit_ui (u : BitString m) (i : Fin m) :
        (Finset.univ.filter fun W : Fin m → BitString n =>
          (u, W) ∈ P.alice r ∧ (Function.update u i (!u i), W) ∈ P.bob r).card =
        (Finset.univ.filter fun W : Fin m → BitString n =>
          (u, W) ∈ P.alice r ∧ (Function.update u i (!u i), W) ∈ P.bob r ∧
            W (P.output r).1 (P.output r).2 = false).card +
        (Finset.univ.filter fun W : Fin m → BitString n =>
          (u, W) ∈ P.alice r ∧ (Function.update u i (!u i), W) ∈ P.bob r ∧
            W (P.output r).1 (P.output r).2 = true).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext W
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases W (P.output r).1 (P.output r).2 <;> simp
      · rw [Finset.disjoint_left]
        intro W h0 h1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
        exact Bool.noConfusion (h0.2.2.symm.trans h1.2.2)
    simp_rw [hsplit_ui, Finset.sum_add_distrib]
    have h0 := sum_hammingOne_inter_leaf_krwUniversalCompose_le hn
      (fun a ha b hb => hP' r a (Set.mem_univ _) b (Set.mem_univ _) ha hb) false
    have h1 := sum_hammingOne_inter_leaf_krwUniversalCompose_le hn
      (fun a ha b hb => hP' r a (Set.mem_univ _) b (Set.mem_univ _) ha hb) true
    omega
  have hcov :
      ∑ u : BitString m, ∑ i : Fin m, (2 ^ (m * n) : ℕ) ≤
        ∑ r : Fin P.size, ∑ u : BitString m, ∑ i : Fin m,
          (Finset.univ.filter fun W : Fin m → BitString n =>
            (u, W) ∈ P.alice r ∧ (Function.update u i (!u i), W) ∈ P.bob r).card := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin P.size)))]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin P.size)))]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsub : (Finset.univ : Finset (Fin m → BitString n)) ⊆
        Finset.univ.biUnion fun r : Fin P.size =>
          Finset.univ.filter fun W =>
            (u, W) ∈ P.alice r ∧ (Function.update u i (!u i), W) ∈ P.bob r := by
      intro W _
      obtain ⟨r, hr, _⟩ := P.partition (u, W) (Function.update u i (!u i), W)
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
    calc 2 ^ (m * n)
        = (Finset.univ : Finset (Fin m → BitString n)).card := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
      _ ≤ (Finset.univ.biUnion fun r : Fin P.size =>
            Finset.univ.filter fun W =>
              (u, W) ∈ P.alice r ∧ (Function.update u i (!u i), W) ∈ P.bob r).card :=
          Finset.card_le_card hsub
      _ ≤ _ := Finset.card_biUnion_le
  have htot : m * 2 ^ m * 2 ^ (m * n) ≤ P.size * (2 * (2 ^ m * 2 ^ ((m - 1) * n))) := by
    have hlhs : ∑ _u : BitString m, ∑ _i : Fin m, (2 ^ (m * n) : ℕ) = m * 2 ^ m * 2 ^ (m * n) := by
      simp [Finset.sum_const]
      ring
    calc m * 2 ^ m * 2 ^ (m * n)
        = ∑ _u : BitString m, ∑ _i : Fin m, (2 ^ (m * n) : ℕ) := hlhs.symm
      _ ≤ ∑ r : Fin P.size, ∑ u : BitString m, ∑ i : Fin m, _ := hcov
      _ ≤ ∑ _r : Fin P.size, 2 * (2 ^ m * 2 ^ ((m - 1) * n)) :=
          Finset.sum_le_sum fun r _ => hpiece r
      _ = P.size * (2 * (2 ^ m * 2 ^ ((m - 1) * n))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hpow : 2 ^ (m * n) = 2 ^ (n - 1) * (2 * 2 ^ ((m - 1) * n)) := by
    have h1 : 2 ^ (m * n) = 2 ^ n * 2 ^ ((m - 1) * n) := by
      rw [← pow_add]
      congr 1
      have : n + (m - 1) * n = (1 + (m - 1)) * n := by rw [Nat.add_mul, one_mul]
      rw [this, Nat.add_sub_cancel' hm]
    have h2 : 2 ^ n = 2 ^ (n - 1) * 2 := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    rw [h1, h2]
    ring
  have hpos : 0 < 2 * (2 ^ m * 2 ^ ((m - 1) * n)) :=
    Nat.mul_pos two_pos (Nat.mul_pos Nat.one_le_two_pow Nat.one_le_two_pow)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc m * 2 ^ (n - 1) * (2 * (2 ^ m * 2 ^ ((m - 1) * n)))
      = m * 2 ^ m * (2 ^ (n - 1) * (2 * 2 ^ ((m - 1) * n))) := by ring
    _ = m * 2 ^ m * 2 ^ (m * n) := by rw [← hpow]
    _ ≤ P.size * (2 * (2 ^ m * 2 ^ ((m - 1) * n))) := htot

/-- **Unconditional derangement outer-width bound:** `m - 1 ≤ CC(U_m ⋄_{KRW} U_n)` for all
`1 ≤ m, 1 ≤ n`. -/
theorem pred_le_ecomplexity_krwUniversalCompose_left {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((m - 1 : ℕ) : ℕ∞) ≤ Protocol.ecomplexity (KRWUniversalCompose m n) Set.univ Set.univ := by
  have h := clog_le_ecomplexity_of_relTilingNumber
    (two_pow_pred_le_relTilingNumber_krwUniversalCompose hm hn)
  simpa only [Nat.clog_pow 2 (m - 1) one_lt_two] using h

/-- **Unconditional Hamming-1 communication depth lower bound (zero asymptotic threshold):**
for all `1 ≤ m` and `1 ≤ n`, `Nat.clog 2 m + n - 1 ≤ CC(U_m ⋄_{KRW} U_n)`. -/
theorem clog_add_sub_one_le_ecomplexity_krwUniversalCompose {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((Nat.clog 2 m + n - 1 : ℕ) : ℕ∞) ≤
      Protocol.ecomplexity (KRWUniversalCompose m n) Set.univ Set.univ := by
  have h := clog_le_ecomplexity_of_relTilingNumber
    (mul_two_pow_pred_le_relTilingNumber_krwUniversalCompose hm hn)
  refine le_trans (Nat.cast_le.mpr ?_) h
  have hpow : Nat.clog 2 (m * 2 ^ (n - 1)) = Nat.clog 2 m + (n - 1) := by
    refine le_antisymm ?_ ?_
    · refine Nat.clog_le_of_le_pow ?_
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (Nat.le_pow_clog one_lt_two m)
    · by_contra hlt
      push Not at hlt
      have h1 : m * 2 ^ (n - 1) ≤ 2 ^ (Nat.clog 2 (m * 2 ^ (n - 1))) :=
        Nat.le_pow_clog one_lt_two _
      have hle : Nat.clog 2 (m * 2 ^ (n - 1)) ≤ Nat.clog 2 m + (n - 1) - 1 := by omega
      rcases Nat.eq_zero_or_pos (Nat.clog 2 m) with hcm0 | hcm_pos
      · have hm1 : m = 1 := by
          have : m ≤ 1 := by simpa only [hcm0, pow_zero] using Nat.le_pow_clog one_lt_two m
          omega
        subst hm1
        simp only [one_mul, Nat.clog_pow 2 (n - 1) one_lt_two, hcm0, zero_add] at hlt
        omega
      · have hm_gt : 2 ^ (Nat.clog 2 m - 1) < m :=
          (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
        have hlt2 : 2 ^ (Nat.clog 2 m - 1) * 2 ^ (n - 1) < m * 2 ^ (n - 1) :=
          Nat.mul_lt_mul_of_pos_right hm_gt Nat.one_le_two_pow
        have hpow_eq : 2 ^ (Nat.clog 2 m - 1) * 2 ^ (n - 1) =
            2 ^ (Nat.clog 2 m + (n - 1) - 1) := by
          rw [← pow_add]
          congr 1
          omega
        have hpow_le : 2 ^ Nat.clog 2 (m * 2 ^ (n - 1)) ≤ 2 ^ (Nat.clog 2 m + (n - 1) - 1) :=
          Nat.pow_le_pow_right two_pos hle
        omega
  omega

end DerangementAndHammingFiber

/-! ### Section 4: Unconditional GMWW17 / Koroth–Meir `KW_f ⋄_{KRW} U_n` and `U_m ⋄_{KRW} U_n` -/

section GMWWComposition

namespace Protocol

open Classical in
/-- `ℕ`-valued minimum protocol leaf count for solving `R` on `A' × B'`, vanishing whenever every
pair `(u, v) ∈ A' × B'` satisfies the vacuous-pair predicate `Triv u v`. -/
noncomputable def relLeafCost {X Y Z : Type*} (R : X → Y → Z → Prop) (Triv : X → Y → Prop)
    (A' : Set X) (B' : Set Y) : ℕ :=
  if ∀ u ∈ A', ∀ v ∈ B', Triv u v then 0
  else (minLeafCount R A' B').toNat

/-- `relLeafCost` vanishes on any rectangle whose pairs are all trivial. -/
theorem relLeafCost_eq_zero {X Y Z : Type*} {R : X → Y → Z → Prop} {Triv : X → Y → Prop}
    {A' : Set X} {B' : Set Y} (h : ∀ u ∈ A', ∀ v ∈ B', Triv u v) :
    relLeafCost R Triv A' B' = 0 := by
  classical rw [relLeafCost, ite_eq_left h]

/-- `relLeafCost` vanishes when Alice's domain is empty. -/
theorem relLeafCost_empty_left {X Y Z : Type*} (R : X → Y → Z → Prop) (Triv : X → Y → Prop)
    (B' : Set Y) : relLeafCost R Triv ∅ B' = 0 :=
  relLeafCost_eq_zero fun _ hu => False.elim hu

/-- `relLeafCost` vanishes when Bob's domain is empty. -/
theorem relLeafCost_empty_right {X Y Z : Type*} (R : X → Y → Z → Prop) (Triv : X → Y → Prop)
    (A' : Set X) : relLeafCost R Triv A' ∅ = 0 :=
  relLeafCost_eq_zero fun _ _ _ hv => False.elim hv

/-- Any protocol solving `R` on `A' × B'` upper-bounds `relLeafCost R Triv A' B'`. -/
theorem relLeafCost_le_leafCount {X Y Z : Type*} {R : X → Y → Z → Prop} {Triv : X → Y → Prop}
    {A' : Set X} {B' : Set Y} {p : Protocol X Y Z} (hp : p.Solves R A' B') :
    relLeafCost R Triv A' B' ≤ p.leafCount := by
  classical
  by_cases h : ∀ u ∈ A', ∀ v ∈ B', Triv u v
  · rw [relLeafCost, ite_eq_left h]; exact Nat.zero_le _
  · rw [relLeafCost, ite_eq_right h]
    have hle : minLeafCount R A' B' ≤ p.leafCount := minLeafCount_le_leafCount hp
    have hne : minLeafCount R A' B' ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
    rw [← ENat.natCast_toNat hne] at hle
    exact Nat.cast_le.mp hle

/-- A constant output protocol solving `R` on `A' × B'` bounds `relLeafCost` by `1`. -/
theorem relLeafCost_le_one_of_output {X Y Z : Type*} {R : X → Y → Z → Prop} {Triv : X → Y → Prop}
    {A' : Set X} {B' : Set Y} (z : Z) (h : ∀ u ∈ A', ∀ v ∈ B', R u v z) :
    relLeafCost R Triv A' B' ≤ 1 :=
  relLeafCost_le_leafCount (p := output z) h

/-- On a solvable non-trivial rectangle, some protocol attains `relLeafCost R Triv A' B'`. -/
theorem exists_solves_leafCount_eq_relLeafCost {X Y Z : Type*} {R : X → Y → Z → Prop}
    {Triv : X → Y → Prop} {A' : Set X} {B' : Set Y}
    (hsol : ∃ p : Protocol X Y Z, p.Solves R A' B')
    (hne : ¬ ∀ u ∈ A', ∀ v ∈ B', Triv u v) :
    ∃ p : Protocol X Y Z, p.Solves R A' B' ∧ p.leafCount = relLeafCost R Triv A' B' := by
  classical
  obtain ⟨p₀, hp₀⟩ := hsol
  have hne_top : minLeafCount R A' B' ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (minLeafCount_le_leafCount hp₀)
  obtain ⟨p, hp, hcnt⟩ := exists_solves_leafCount_eq_minLeafCount hne_top
  refine ⟨p, hp, ?_⟩
  rw [relLeafCost, ite_eq_right hne, ← hcnt, ENat.toNat_natCast]

/-- Exchanging Alice and Bob does not increase `relLeafCost`. -/
theorem relLeafCost_swap_le {X Y Z : Type*} (R : X → Y → Z → Prop) (Triv : X → Y → Prop)
    (A' : Set X) (B' : Set Y)
    (hsol : ∃ p : Protocol Y X Z, p.Solves (fun y x z => R x y z) B' A') :
    relLeafCost R Triv A' B' ≤
      relLeafCost (fun y x z => R x y z) (fun y x => Triv x y) B' A' := by
  by_cases h : ∀ v ∈ B', ∀ u ∈ A', Triv u v
  · rw [relLeafCost_eq_zero fun u hu v hv => h v hv u hu]; exact Nat.zero_le _
  · obtain ⟨p, hp, hcnt⟩ := exists_solves_leafCount_eq_relLeafCost hsol h
    have hswap : p.swapPlayers.Solves R A' B' := fun u hu v hv => by
      rw [run_swapPlayers]; exact hp v hv u hu
    calc relLeafCost R Triv A' B' ≤ p.swapPlayers.leafCount := relLeafCost_le_leafCount hswap
      _ = _ := by rw [leafCount_swapPlayers, hcnt]

/-- Left-union subadditivity of `relLeafCost`. -/
theorem relLeafCost_union_left {X Y Z : Type*} {R : X → Y → Z → Prop} {Triv : X → Y → Prop}
    (htriv : ∀ u v z, Triv u v → R u v z) {A₁ A₂ : Set X} {B' : Set Y}
    (hsol : ∃ p : Protocol X Y Z, p.Solves R (A₁ ∪ A₂) B') :
    relLeafCost R Triv (A₁ ∪ A₂) B' ≤ relLeafCost R Triv A₁ B' + relLeafCost R Triv A₂ B' := by
  classical
  obtain ⟨p₀, hp₀⟩ := hsol
  have hsol₁ : ∃ p : Protocol X Y Z, p.Solves R A₁ B' := ⟨p₀, fun u hu => hp₀ u (Or.inl hu)⟩
  have hsol₂ : ∃ p : Protocol X Y Z, p.Solves R A₂ B' := ⟨p₀, fun u hu => hp₀ u (Or.inr hu)⟩
  by_cases h₁ : ∀ u ∈ A₁, ∀ v ∈ B', Triv u v
  · by_cases h₂ : ∀ u ∈ A₂, ∀ v ∈ B', Triv u v
    · rw [relLeafCost_eq_zero fun u hu v hv =>
        Or.elim hu (fun h => h₁ u h v hv) (fun h => h₂ u h v hv)]
      exact Nat.zero_le _
    · obtain ⟨p₂, hp₂, hcnt₂⟩ := exists_solves_leafCount_eq_relLeafCost hsol₂ h₂
      have hp : p₂.Solves R (A₁ ∪ A₂) B' := fun u hu v hv =>
        Or.elim hu (fun hu₁ => htriv _ _ _ (h₁ u hu₁ v hv)) (fun hu₂ => hp₂ u hu₂ v hv)
      rw [relLeafCost_eq_zero h₁, zero_add, ← hcnt₂]; exact relLeafCost_le_leafCount hp
  · by_cases h₂ : ∀ u ∈ A₂, ∀ v ∈ B', Triv u v
    · obtain ⟨p₁, hp₁, hcnt₁⟩ := exists_solves_leafCount_eq_relLeafCost hsol₁ h₁
      have hp : p₁.Solves R (A₁ ∪ A₂) B' := fun u hu v hv =>
        Or.elim hu (fun hu₁ => hp₁ u hu₁ v hv) (fun hu₂ => htriv _ _ _ (h₂ u hu₂ v hv))
      rw [relLeafCost_eq_zero h₂, add_zero, ← hcnt₁]; exact relLeafCost_le_leafCount hp
    · obtain ⟨p₁, hp₁, hcnt₁⟩ := exists_solves_leafCount_eq_relLeafCost hsol₁ h₁
      obtain ⟨p₂, hp₂, hcnt₂⟩ := exists_solves_leafCount_eq_relLeafCost hsol₂ h₂
      have hq : (alice (fun u => decide (u ∉ A₁)) p₁ p₂).Solves R (A₁ ∪ A₂) B' :=
        fun u hu v hv => by
        simp only [run_alice]
        by_cases hu₁ : u ∈ A₁
        · simp only [hu₁, not_true_eq_false, decide_false, Bool.cond_false]; exact hp₁ u hu₁ v hv
        · simp only [hu₁, not_false_eq_true, decide_true, Bool.cond_true]
          exact hp₂ u (hu.resolve_left hu₁) v hv
      rw [← hcnt₁, ← hcnt₂]; exact relLeafCost_le_leafCount hq

/-- Right-union subadditivity of `relLeafCost`. -/
theorem relLeafCost_union_right {X Y Z : Type*} {R : X → Y → Z → Prop} {Triv : X → Y → Prop}
    (htriv : ∀ u v z, Triv u v → R u v z) {A' : Set X} {B₁ B₂ : Set Y}
    (hsol : ∃ p : Protocol X Y Z, p.Solves R A' (B₁ ∪ B₂)) :
    relLeafCost R Triv A' (B₁ ∪ B₂) ≤ relLeafCost R Triv A' B₁ + relLeafCost R Triv A' B₂ := by
  obtain ⟨p, hp⟩ := hsol
  have hsolU : ∃ q : Protocol Y X Z, q.Solves (fun y x z => R x y z) (B₁ ∪ B₂) A' :=
    ⟨p.swapPlayers, fun v hv u hu => by rw [run_swapPlayers]; exact hp u hu v hv⟩
  calc relLeafCost R Triv A' (B₁ ∪ B₂)
      ≤ relLeafCost (fun y x z => R x y z) (fun y x => Triv x y) (B₁ ∪ B₂) A' :=
        relLeafCost_swap_le R Triv A' (B₁ ∪ B₂) hsolU
    _ ≤ relLeafCost (fun y x z => R x y z) (fun y x => Triv x y) B₁ A' +
        relLeafCost (fun y x z => R x y z) (fun y x => Triv x y) B₂ A' :=
        relLeafCost_union_left (fun u v z h => htriv v u z h) hsolU
    _ ≤ relLeafCost R Triv A' B₁ + relLeafCost R Triv A' B₂ :=
        Nat.add_le_add
          (relLeafCost_swap_le _ _ _ _ ⟨p, fun u hu v hv => hp u hu v (Or.inl hv)⟩)
          (relLeafCost_swap_le _ _ _ _ ⟨p, fun u hu v hv => hp u hu v (Or.inr hv)⟩)

/-- Finite left-union subadditivity of `relLeafCost`. -/
theorem relLeafCost_biUnion_left {X Y Z ι : Type*} {R : X → Y → Z → Prop} {Triv : X → Y → Prop}
    (htriv : ∀ u v z, Triv u v → R u v z) (S : Finset ι) (A : ι → Set X) (B' : Set Y)
    (hsol : ∃ p : Protocol X Y Z, p.Solves R (⋃ i ∈ S, A i) B') :
    relLeafCost R Triv (⋃ i ∈ S, A i) B' ≤ ∑ i ∈ S, relLeafCost R Triv (A i) B' := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      relLeafCost_empty_left, Finset.sum_empty, le_rfl]
  | insert a s ha ih =>
    have hunion : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by ext u; simp
    rw [hunion] at hsol ⊢
    rw [Finset.sum_insert ha]
    obtain ⟨p, hp⟩ := hsol
    exact (relLeafCost_union_left htriv ⟨p, hp⟩).trans
      (Nat.add_le_add_left (ih ⟨p, fun u hu v hv => hp u (Or.inr hu) v hv⟩) _)

/-- Finite right-union subadditivity of `relLeafCost`. -/
theorem relLeafCost_biUnion_right {X Y Z ι : Type*} {R : X → Y → Z → Prop} {Triv : X → Y → Prop}
    (htriv : ∀ u v z, Triv u v → R u v z) (A' : Set X) (S : Finset ι) (B : ι → Set Y)
    (hsol : ∃ p : Protocol X Y Z, p.Solves R A' (⋃ i ∈ S, B i)) :
    relLeafCost R Triv A' (⋃ i ∈ S, B i) ≤ ∑ i ∈ S, relLeafCost R Triv A' (B i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      relLeafCost_empty_right, Finset.sum_empty, le_rfl]
  | insert a s ha ih =>
    have hunion : (⋃ i ∈ insert a s, B i) = B a ∪ ⋃ i ∈ s, B i := by ext v; simp
    rw [hunion] at hsol ⊢
    rw [Finset.sum_insert ha]
    obtain ⟨p, hp⟩ := hsol
    exact (relLeafCost_union_right htriv ⟨p, hp⟩).trans
      (Nat.add_le_add_left (ih ⟨p, fun u hu v hv => hp u hu v (Or.inr hv)⟩) _)

/-- Structural induction on a protocol `p`: `relLeafCost` on `A₀ × B₀` is bounded by the sum of
`relLeafCost` across all leaf rectangles of `p` pulled back along `(fX, fY)`. -/
theorem relLeafCost_le_sum_leaves {X Y Z X' Y' Z' : Type*}
    {R : X → Y → Z → Prop} {Triv : X → Y → Prop}
    (htriv : ∀ u v z, Triv u v → R u v z)
    (p : Protocol X' Y' Z') (fX : X → X') (fY : Y → Y')
    (A₀ : Set X) (B₀ : Set Y) (hsol : ∃ q : Protocol X Y Z, q.Solves R A₀ B₀) :
    relLeafCost R Triv A₀ B₀ ≤
      ∑ i : Fin p.leafCount,
        relLeafCost R Triv (A₀ ∩ {u | fX u ∈ p.leafAlice i})
          (B₀ ∩ {v | fY v ∈ p.leafBob i}) := by
  obtain ⟨q, hq⟩ := hsol
  induction p generalizing A₀ B₀ with
  | output _ =>
    change relLeafCost R Triv A₀ B₀ ≤
      ∑ _ : Fin 1, relLeafCost R Triv (A₀ ∩ Set.univ) (B₀ ∩ Set.univ)
    rw [Fin.sum_univ_one, Set.inter_univ, Set.inter_univ]
  | alice send p₀ p₁ ih₀ ih₁ =>
    let A₀' := A₀ ∩ {u | send (fX u) = false}
    let A₁' := A₀ ∩ {u | send (fX u) = true}
    have hsplit : A₀ = A₀' ∪ A₁' := by
      ext u; simp only [A₀', A₁', Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      cases send (fX u) <;> simp
    have h1 : relLeafCost R Triv A₀ B₀ ≤
        relLeafCost R Triv A₀' B₀ + relLeafCost R Triv A₁' B₀ := by
      rw [hsplit] at hq ⊢; exact relLeafCost_union_left htriv ⟨q, hq⟩
    have hsum :
        ∑ i : Fin (p₀.leafCount + p₁.leafCount),
          relLeafCost R Triv (A₀ ∩ {u | fX u ∈ (alice send p₀ p₁).leafAlice i})
            (B₀ ∩ {v | fY v ∈ (alice send p₀ p₁).leafBob i}) =
        (∑ i : Fin p₀.leafCount,
          relLeafCost R Triv (A₀' ∩ {u | fX u ∈ p₀.leafAlice i})
            (B₀ ∩ {v | fY v ∈ p₀.leafBob i})) +
        (∑ i : Fin p₁.leafCount,
          relLeafCost R Triv (A₁' ∩ {u | fX u ∈ p₁.leafAlice i})
            (B₀ ∩ {v | fY v ∈ p₁.leafBob i})) := by
      rw [Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
      · simp only [leafAlice_alice_castAdd, leafBob_alice_castAdd, A₀']
        congr 1; ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
      · simp only [leafAlice_alice_natAdd, leafBob_alice_natAdd, A₁']
        congr 1; ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    exact (h1.trans (Nat.add_le_add
      (ih₀ A₀' B₀ fun u hu v hv => hq u hu.1 v hv)
      (ih₁ A₁' B₀ fun u hu v hv => hq u hu.1 v hv))).trans_eq hsum.symm
  | bob send p₀ p₁ ih₀ ih₁ =>
    let B₀' := B₀ ∩ {v | send (fY v) = false}
    let B₁' := B₀ ∩ {v | send (fY v) = true}
    have hsplit : B₀ = B₀' ∪ B₁' := by
      ext v; simp only [B₀', B₁', Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      cases send (fY v) <;> simp
    have h1 : relLeafCost R Triv A₀ B₀ ≤
        relLeafCost R Triv A₀ B₀' + relLeafCost R Triv A₀ B₁' := by
      rw [hsplit] at hq ⊢; exact relLeafCost_union_right htriv ⟨q, hq⟩
    have hsum :
        ∑ i : Fin (p₀.leafCount + p₁.leafCount),
          relLeafCost R Triv (A₀ ∩ {u | fX u ∈ (bob send p₀ p₁).leafAlice i})
            (B₀ ∩ {v | fY v ∈ (bob send p₀ p₁).leafBob i}) =
        (∑ i : Fin p₀.leafCount,
          relLeafCost R Triv (A₀ ∩ {u | fX u ∈ p₀.leafAlice i})
            (B₀' ∩ {v | fY v ∈ p₀.leafBob i})) +
        (∑ i : Fin p₁.leafCount,
          relLeafCost R Triv (A₀ ∩ {u | fX u ∈ p₁.leafAlice i})
            (B₁' ∩ {v | fY v ∈ p₁.leafBob i})) := by
      rw [Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
      · simp only [leafAlice_bob_castAdd, leafBob_bob_castAdd, B₀']
        congr 1; ext v; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
      · simp only [leafAlice_bob_natAdd, leafBob_bob_natAdd, B₁']
        congr 1; ext v; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    exact (h1.trans (Nat.add_le_add
      (ih₀ A₀ B₀' fun u hu v hv => hq u hu v hv.1)
      (ih₁ A₀ B₁' fun u hu v hv => hq u hu v hv.1))).trans_eq hsum.symm

end Protocol

/-- Splitting equivalence peeling coordinate `i ∈ S` off `S → BitString n`. -/
@[expose] def krwSplitSubMatrix {m n : ℕ} {S : Finset (Fin m)} (i : Fin m) (hiS : i ∈ S) :
    ({j : Fin m // j ∈ S} → BitString n) ≃
      BitString n × ({j : Fin m // j ∈ S.erase i} → BitString n) where
  toFun W := (W ⟨i, hiS⟩, fun j => W ⟨j.val, Finset.mem_of_mem_erase j.property⟩)
  invFun p j :=
    if hji : j.val = i then p.1
    else p.2 ⟨j.val, Finset.mem_erase.mpr ⟨hji, j.property⟩⟩
  left_inv W := by
    funext ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  right_inv := fun ⟨x, W'⟩ => by
    refine Prod.ext (by simp) (funext fun ⟨j, hj⟩ => ?_)
    simp [Finset.ne_of_mem_erase hj]

/-- Splice a partial assignment `W` on `S` with background matrix `z` outside `S`. -/
@[expose] def krwSplice {m n : ℕ} (S : Finset (Fin m)) (z : Fin m → BitString n)
    (W : {j : Fin m // j ∈ S} → BitString n) : Fin m → BitString n :=
  fun j => if hj : j ∈ S then W ⟨j, hj⟩ else z j

theorem krwSplice_splitSubMatrix_symm {m n : ℕ} {S : Finset (Fin m)} {i : Fin m} (hiS : i ∈ S)
    (z : Fin m → BitString n) (x : BitString n) (W' : {j : Fin m // j ∈ S.erase i} → BitString n) :
    krwSplice S z ((krwSplitSubMatrix i hiS).symm (x, W')) =
      krwSplice (S.erase i) (Function.update z i x) W' := by
  funext j
  dsimp only [krwSplice, krwSplitSubMatrix, Equiv.coe_fn_symm_mk]
  by_cases hji : j = i
  · subst hji; simp only [hiS, ↓reduceDIte, Finset.notMem_erase, Function.update_self]
  · by_cases hjS : j ∈ S
    · have hje : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hji, hjS⟩
      simp only [hjS, hji, ↓reduceDIte, hje]
    · have hje : j ∉ S.erase i := fun h => hjS (Finset.mem_of_mem_erase h)
      simp only [hjS, hje, ↓reduceDIte, Function.update_of_ne hji]

/-- Abstract averaging of a subadditive rectangle cost `cost` across an `L`-piece rectangle cover
`(alice, bob, out)` by splitting each piece on the single bit `W (out r).1 (out r).2 ∈ {false,
true}`: a per-bit piece bound `C * (2 ^ n) ^ m` lifts to `2 ^ n * cost A₀ B₀ ≤ 2 * C * L`. -/
theorem two_pow_mul_cost_le_of_bit_bound {m n : ℕ}
    (cost : Set (BitString m) → Set (BitString m) → ℕ)
    (A₀ B₀ : Set (BitString m))
    (L : ℕ)
    (alice bob : Fin L → Set (BitString m × (Fin m → BitString n)))
    (out : Fin L → Fin m × Fin n)
    (hcover : ∀ W : Fin m → BitString n,
      cost A₀ B₀ ≤ ∑ r : Fin L,
        cost (A₀ ∩ {u | (u, W) ∈ alice r}) (B₀ ∩ {v | (v, W) ∈ bob r}))
    (C : ℕ)
    (hbit : ∀ (r : Fin L) (c : Bool),
      2 ^ n * ∑ W : Fin m → BitString n,
        cost
          {u | u ∈ A₀ ∧ (u, W) ∈ alice r ∧ W (out r).1 (out r).2 = c}
          {v | v ∈ B₀ ∧ (v, W) ∈ bob r ∧ W (out r).1 (out r).2 = c} ≤
        C * (2 ^ n) ^ m) :
    2 ^ n * cost A₀ B₀ ≤ 2 * C * L := by
  have hpiece (r : Fin L) :
      2 ^ n * ∑ W : Fin m → BitString n,
        cost (A₀ ∩ {u | (u, W) ∈ alice r})
          (B₀ ∩ {v | (v, W) ∈ bob r}) ≤ 2 * C * (2 ^ n) ^ m := by
    have hsplitW (W : Fin m → BitString n) :
        cost (A₀ ∩ {u | (u, W) ∈ alice r}) (B₀ ∩ {v | (v, W) ∈ bob r}) ≤
          cost
            {u | u ∈ A₀ ∧ (u, W) ∈ alice r ∧ W (out r).1 (out r).2 = false}
            {v | v ∈ B₀ ∧ (v, W) ∈ bob r ∧ W (out r).1 (out r).2 = false} +
          cost
            {u | u ∈ A₀ ∧ (u, W) ∈ alice r ∧ W (out r).1 (out r).2 = true}
            {v | v ∈ B₀ ∧ (v, W) ∈ bob r ∧ W (out r).1 (out r).2 = true} := by
      have hEq (c : Bool) (hW : W (out r).1 (out r).2 = c) :
          cost (A₀ ∩ {u | (u, W) ∈ alice r}) (B₀ ∩ {v | (v, W) ∈ bob r}) =
            cost
              {u | u ∈ A₀ ∧ (u, W) ∈ alice r ∧ W (out r).1 (out r).2 = c}
              {v | v ∈ B₀ ∧ (v, W) ∈ bob r ∧ W (out r).1 (out r).2 = c} := by
        congr 1 <;> (ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hW, and_true])
      rcases Bool.eq_false_or_eq_true (W (out r).1 (out r).2) with hW | hW
      · rw [hEq true hW]; exact Nat.le_add_left _ _
      · rw [hEq false hW]; exact Nat.le_add_right _ _
    calc 2 ^ n * ∑ W : Fin m → BitString n,
          cost (A₀ ∩ {u | (u, W) ∈ alice r}) (B₀ ∩ {v | (v, W) ∈ bob r})
        ≤ 2 ^ n * ∑ W : Fin m → BitString n,
            (cost
              {u | u ∈ A₀ ∧ (u, W) ∈ alice r ∧ W (out r).1 (out r).2 = false}
              {v | v ∈ B₀ ∧ (v, W) ∈ bob r ∧ W (out r).1 (out r).2 = false} +
             cost
              {u | u ∈ A₀ ∧ (u, W) ∈ alice r ∧ W (out r).1 (out r).2 = true}
              {v | v ∈ B₀ ∧ (v, W) ∈ bob r ∧ W (out r).1 (out r).2 = true}) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun W _ => hsplitW W)
      _ = 2 ^ n * ∑ W : Fin m → BitString n,
            cost
              {u | u ∈ A₀ ∧ (u, W) ∈ alice r ∧ W (out r).1 (out r).2 = false}
              {v | v ∈ B₀ ∧ (v, W) ∈ bob r ∧ W (out r).1 (out r).2 = false} +
          2 ^ n * ∑ W : Fin m → BitString n,
            cost
              {u | u ∈ A₀ ∧ (u, W) ∈ alice r ∧ W (out r).1 (out r).2 = true}
              {v | v ∈ B₀ ∧ (v, W) ∈ bob r ∧ W (out r).1 (out r).2 = true} := by
          rw [Finset.sum_add_distrib, Nat.mul_add]
      _ ≤ C * (2 ^ n) ^ m + C * (2 ^ n) ^ m := Nat.add_le_add (hbit r false) (hbit r true)
      _ = 2 * C * (2 ^ n) ^ m := by ring
  have hcardW : (Finset.univ : Finset (Fin m → BitString n)).card = (2 ^ n) ^ m := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_fin]
  have htot : (2 ^ n) ^ m * (2 ^ n * cost A₀ B₀) ≤ (2 ^ n) ^ m * (2 * C * L) := by
    calc (2 ^ n) ^ m * (2 ^ n * cost A₀ B₀)
        = 2 ^ n * ∑ _W : Fin m → BitString n, cost A₀ B₀ := by
            rw [Finset.sum_const, hcardW, smul_eq_mul]; ring
      _ ≤ 2 ^ n * ∑ W : Fin m → BitString n, ∑ r : Fin L,
            cost (A₀ ∩ {u | (u, W) ∈ alice r}) (B₀ ∩ {v | (v, W) ∈ bob r}) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun W _ => hcover W)
      _ = ∑ r : Fin L, 2 ^ n * ∑ W : Fin m → BitString n,
            cost (A₀ ∩ {u | (u, W) ∈ alice r}) (B₀ ∩ {v | (v, W) ∈ bob r}) := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _r : Fin L, 2 * C * (2 ^ n) ^ m := Finset.sum_le_sum fun r _ => hpiece r
      _ = (2 ^ n) ^ m * (2 * C * L) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  exact Nat.le_of_mul_le_mul_left htot (pow_pos Nat.one_le_two_pow m)

/-- Averaging `relLeafCost` across all leaf rectangles of a protocol `p` and splitting each leaf on
its output bit `W out.1 out.2 ∈ {false, true}` lifts a per-bit leaf-completion bound `C * (2^n)^m`
to `2 ^ n * relLeafCost R Triv A₀ B₀ ≤ 2 * C * p.leafCount`. -/
theorem two_pow_mul_relLeafCost_le_of_leaf_bit_bound {m n : ℕ} {Z : Type*}
    {R : BitString m → BitString m → Z → Prop} {Triv : BitString m → BitString m → Prop}
    (htriv : ∀ u v z, Triv u v → R u v z)
    (p : Protocol (BitString m × (Fin m → BitString n)) (BitString m × (Fin m → BitString n))
      (Fin m × Fin n))
    (A₀ B₀ : Set (BitString m))
    (hsol : ∃ q : Protocol (BitString m) (BitString m) Z, q.Solves R A₀ B₀)
    (C : ℕ)
    (hbit : ∀ (r : Fin p.leafCount) (c : Bool),
      2 ^ n * ∑ W : Fin m → BitString n,
        Protocol.relLeafCost R Triv
          {u | u ∈ A₀ ∧ (u, W) ∈ p.leafAlice r ∧ W (p.leafOutput r).1 (p.leafOutput r).2 = c}
          {v | v ∈ B₀ ∧ (v, W) ∈ p.leafBob r ∧ W (p.leafOutput r).1 (p.leafOutput r).2 = c} ≤
        C * (2 ^ n) ^ m) :
    2 ^ n * Protocol.relLeafCost R Triv A₀ B₀ ≤ 2 * C * p.leafCount :=
  two_pow_mul_cost_le_of_bit_bound (Protocol.relLeafCost R Triv) A₀ B₀ p.leafCount
    p.leafAlice p.leafBob p.leafOutput
    (fun W => Protocol.relLeafCost_le_sum_leaves htriv p (·, W) (·, W) A₀ B₀ hsol) C hbit

private theorem krw_bool_eq_of_ne {x y z : Bool} (hx : x ≠ z) (hy : y ≠ z) : x = y := by
  cases x <;> cases y <;> cases z <;> simp_all

/-- Shared coordinate-splitting step for recursive `krwSplice` slice sums over an abstract cost
functional `cost`: fixing coordinate `i ∈ S` to `b₀.2 i` splits Bob's slice into `Bhit` (cost `≤ 1`)
and `Brec` (bounded by `R * (2 ^ n) ^ k`). -/
private theorem sum_krwSplice_coord_step {m n k R : ℕ} {S : Finset (Fin m)} (hcard : S.card = k + 1)
    {i : Fin m} (hiS : i ∈ S)
    (cost : Set (BitString m) → Set (BitString m) → ℕ)
    (h_empty_left : ∀ B', cost ∅ B' = 0)
    (A B : Set (BitString m × (Fin m → BitString n)))
    (b₀ : BitString m × (Fin m → BitString n)) (z : Fin m → BitString n)
    (h_step : ∀ W' : {j : Fin m // j ∈ S.erase i} → BitString n,
      cost {u | (u, krwSplice (S.erase i) (Function.update z i (b₀.2 i)) W') ∈
              {a ∈ A | a.1 i ≠ b₀.1 i ∧ a.2 i = b₀.2 i}}
           {v | (v, krwSplice (S.erase i) (Function.update z i (b₀.2 i)) W') ∈ B} ≤
        1 + cost {u | (u, krwSplice (S.erase i) (Function.update z i (b₀.2 i)) W') ∈
                {a ∈ A | a.1 i ≠ b₀.1 i ∧ a.2 i = b₀.2 i}}
             {v | (v, krwSplice (S.erase i) (Function.update z i (b₀.2 i)) W') ∈
                {b ∈ B | b.1 i ≠ b₀.1 i}})
    (hIH : 2 ^ n * ∑ W' : {j : Fin m // j ∈ S.erase i} → BitString n,
      cost {u | (u, krwSplice (S.erase i) (Function.update z i (b₀.2 i)) W') ∈
              {a ∈ A | a.1 i ≠ b₀.1 i ∧ a.2 i = b₀.2 i}}
           {v | (v, krwSplice (S.erase i) (Function.update z i (b₀.2 i)) W') ∈
              {b ∈ B | b.1 i ≠ b₀.1 i}} ≤ R * (2 ^ n) ^ k) :
    2 ^ n * ∑ W : {j : Fin m // j ∈ S} → BitString n,
      cost {u | (u, krwSplice S z W) ∈ {a ∈ A | a.1 i ≠ b₀.1 i ∧ a.2 i = b₀.2 i}}
           {v | (v, krwSplice S z W) ∈ B} ≤
      (2 ^ n + R) * (2 ^ n) ^ k := by
  let Ai : Set (BitString m × (Fin m → BitString n)) :=
    {a ∈ A | a.1 i ≠ b₀.1 i ∧ a.2 i = b₀.2 i}
  let Brec : Set (BitString m × (Fin m → BitString n)) := {b ∈ B | b.1 i ≠ b₀.1 i}
  let z' : Fin m → BitString n := Function.update z i (b₀.2 i)
  have hcard_erase : (S.erase i).card = k := by
    rw [Finset.card_erase_of_mem hiS, hcard, Nat.add_sub_cancel]
  have hcard_W' : (Finset.univ : Finset ({j : Fin m // j ∈ S.erase i} → BitString n)).card =
      (2 ^ n) ^ k := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_coe, hcard_erase]
  rw [← Equiv.sum_comp (krwSplitSubMatrix i hiS).symm, Fintype.sum_prod_type,
    Finset.sum_eq_single (b₀.2 i)]
  · calc 2 ^ n * ∑ W' : {j : Fin m // j ∈ S.erase i} → BitString n,
          cost
            {u | (u, krwSplice S z ((krwSplitSubMatrix i hiS).symm (b₀.2 i, W'))) ∈ Ai}
            {v | (v, krwSplice S z ((krwSplitSubMatrix i hiS).symm (b₀.2 i, W'))) ∈ B}
        = 2 ^ n * ∑ W' : {j : Fin m // j ∈ S.erase i} → BitString n,
            cost {u | (u, krwSplice (S.erase i) z' W') ∈ Ai}
              {v | (v, krwSplice (S.erase i) z' W') ∈ B} := by
            simp_rw [krwSplice_splitSubMatrix_symm hiS]; rfl
      _ ≤ 2 ^ n * ∑ W' : {j : Fin m // j ∈ S.erase i} → BitString n,
            (1 + cost {u | (u, krwSplice (S.erase i) z' W') ∈ Ai}
              {v | (v, krwSplice (S.erase i) z' W') ∈ Brec}) :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum fun W' _ => h_step W')
      _ = 2 ^ n * (2 ^ n) ^ k +
            2 ^ n * ∑ W' : {j : Fin m // j ∈ S.erase i} → BitString n,
              cost {u | (u, krwSplice (S.erase i) z' W') ∈ Ai}
                {v | (v, krwSplice (S.erase i) z' W') ∈ Brec} := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcard_W',
              Nat.mul_add]
      _ ≤ 2 ^ n * (2 ^ n) ^ k + R * (2 ^ n) ^ k := Nat.add_le_add_left hIH _
      _ = (2 ^ n + R) * (2 ^ n) ^ k := by ring
  · intro x _ hxne
    refine Finset.sum_eq_zero fun W' _ => ?_
    have hempty :
        {u | (u, krwSplice S z ((krwSplitSubMatrix i hiS).symm (x, W'))) ∈ Ai} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Ai, krwSplice,
        krwSplitSubMatrix, Equiv.coe_fn_symm_mk, hiS, ↓reduceDIte]
      exact fun h => hxne h.2.2
    rw [hempty]; exact h_empty_left _
  · exact fun hnot => False.elim (hnot (Finset.mem_univ _))

/-- **Abstract GMWW17 / Koroth–Meir recursive slice-sum bound (pure `ℕ`):**
for any subadditive rectangle cost `cost` on disjoint subsets of `BitString m`, if `2 * m ≤ 2 ^ n`
and every `(a, b) ∈ A × B` shares a differing active coordinate `i ∈ S` with `a.2 i = b.2 i`, then
`2 ^ n * ∑ W, cost (A^{W, z}) (B^{W, z}) ≤ 2 * m * (2 ^ n) ^ #S`. Shared by both protocol-leaf
(`Protocol.relLeafCost`) and non-tree rectangle-tiling (`activeTilingCost`) bounds. -/
theorem sum_krwCost_le_of_forall_exists_eq_on {m n : ℕ} (h2m : 2 * m ≤ 2 ^ n)
    (cost : Set (BitString m) → Set (BitString m) → ℕ)
    (h_empty_left : ∀ B', cost ∅ B' = 0)
    (h_empty_right : ∀ A', cost A' ∅ = 0)
    (h_single : ∀ (i : Fin m) (A' B' : Set (BitString m)),
      (∀ u ∈ A', ∀ v ∈ B', u i ≠ v i) → cost A' B' ≤ 1)
    (h_union_right : ∀ A' B₁ B₂, Disjoint A' (B₁ ∪ B₂) →
      cost A' (B₁ ∪ B₂) ≤ cost A' B₁ + cost A' B₂)
    (h_biUnion_left : ∀ (S : Finset (Fin m)) (As : Fin m → Set (BitString m))
      (B' : Set (BitString m)), Disjoint (⋃ i ∈ S, As i) B' →
      cost (⋃ i ∈ S, As i) B' ≤ ∑ i ∈ S, cost (As i) B') :
    ∀ (k : ℕ) (S : Finset (Fin m)), S.card = k →
      ∀ (A B : Set (BitString m × (Fin m → BitString n))),
        (∀ a ∈ A, ∀ b ∈ B, ∃ i ∈ S, a.1 i ≠ b.1 i ∧ a.2 i = b.2 i) →
        ∀ (z : Fin m → BitString n),
          2 ^ n * ∑ W : {i : Fin m // i ∈ S} → BitString n,
            cost {u : BitString m | (u, krwSplice S z W) ∈ A}
              {v : BitString m | (v, krwSplice S z W) ∈ B} ≤
            2 * m * (2 ^ n) ^ k
  | 0, S, hcard, A, B, hAB, z => by
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    have hzero (W : {i : Fin m // i ∈ (∅ : Finset (Fin m))} → BitString n) :
        cost {u | (u, krwSplice ∅ z W) ∈ A} {v | (v, krwSplice ∅ z W) ∈ B} = 0 := by
      by_cases hA : {u | (u, krwSplice ∅ z W) ∈ A} = ∅
      · rw [hA]; exact h_empty_left _
      · obtain ⟨u, hu⟩ := Set.ne_empty_iff_nonempty.mp hA
        have hB : {v | (v, krwSplice ∅ z W) ∈ B} = ∅ := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hv
          obtain ⟨i, hi, _⟩ := hAB _ hu _ hv
          exact Finset.notMem_empty i hi
        rw [hB]; exact h_empty_right _
    simp only [hzero, Finset.sum_const_zero, Nat.mul_zero, Nat.zero_le]
  | k + 1, S, hcard, A, B, hAB, z => by
    classical
    by_cases hBempty : B = ∅
    · subst hBempty
      have hzero (W : {i : Fin m // i ∈ S} → BitString n) :
          cost {u | (u, krwSplice S z W) ∈ A} {v | (v, krwSplice S z W) ∈ (∅ : Set _)} = 0 :=
        h_empty_right _
      simp only [hzero, Finset.sum_const_zero, Nat.mul_zero, Nat.zero_le]
    obtain ⟨b₀, hb₀⟩ := Set.ne_empty_iff_nonempty.mp hBempty
    let Ai (i : Fin m) : Set (BitString m × (Fin m → BitString n)) :=
      {a ∈ A | a.1 i ≠ b₀.1 i ∧ a.2 i = b₀.2 i}
    let Bhit (i : Fin m) : Set (BitString m × (Fin m → BitString n)) :=
      {b ∈ B | b.1 i = b₀.1 i}
    let Brec (i : Fin m) : Set (BitString m × (Fin m → BitString n)) :=
      {b ∈ B | b.1 i ≠ b₀.1 i}
    have hdisj_W (W : Fin m → BitString n) :
        Disjoint {u : BitString m | (u, W) ∈ A} {v : BitString m | (v, W) ∈ B} :=
      Set.disjoint_left.mpr fun u huA huB => by
        obtain ⟨_, _, hne, _⟩ := hAB (u, W) huA (u, W) huB
        exact hne rfl
    have hcover (W : {i : Fin m // i ∈ S} → BitString n) :
        {u : BitString m | (u, krwSplice S z W) ∈ A} =
          ⋃ i ∈ S, {u : BitString m | (u, krwSplice S z W) ∈ Ai i} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Ai]
      exact ⟨fun huA => let ⟨i, hiS, hne, heq⟩ := hAB (u, krwSplice S z W) huA b₀ hb₀
        ⟨i, hiS, huA, hne, heq⟩, fun ⟨_, _, huA, _, _⟩ => huA⟩
    have hstep1 (W : {i : Fin m // i ∈ S} → BitString n) :
        cost {u | (u, krwSplice S z W) ∈ A} {v | (v, krwSplice S z W) ∈ B} ≤
          ∑ i ∈ S, cost {u | (u, krwSplice S z W) ∈ Ai i} {v | (v, krwSplice S z W) ∈ B} := by
      rw [hcover W]
      exact h_biUnion_left S _ _ (hcover W ▸ hdisj_W (krwSplice S z W))
    have hcoord (i : Fin m) (hiS : i ∈ S) :
        2 ^ n * ∑ W : {j : Fin m // j ∈ S} → BitString n,
          cost {u | (u, krwSplice S z W) ∈ Ai i} {v | (v, krwSplice S z W) ∈ B} ≤
          (2 ^ n + 2 * m) * (2 ^ n) ^ k := by
      let z' : Fin m → BitString n := Function.update z i (b₀.2 i)
      have hcard_erase : (S.erase i).card = k := by
        rw [Finset.card_erase_of_mem hiS, hcard, Nat.add_sub_cancel]
      have hAB_rec : ∀ a ∈ Ai i, ∀ b ∈ Brec i,
          ∃ j ∈ S.erase i, a.1 j ≠ b.1 j ∧ a.2 j = b.2 j := fun a ha b hb => by
        obtain ⟨j, hjS, hne, heq⟩ := hAB a ha.1 b hb.1
        refine ⟨j, Finset.mem_erase.mpr ⟨?_, hjS⟩, hne, heq⟩
        rintro rfl
        exact hne (krw_bool_eq_of_ne ha.2.1 hb.2)
      refine sum_krwSplice_coord_step hcard hiS cost h_empty_left A B b₀ z (fun W' => ?_)
        (sum_krwCost_le_of_forall_exists_eq_on h2m cost h_empty_left h_empty_right h_single
          h_union_right h_biUnion_left k (S.erase i) hcard_erase (Ai i) (Brec i) hAB_rec z')
      have hBsplit : {v | (v, krwSplice (S.erase i) z' W') ∈ B} =
          {v | (v, krwSplice (S.erase i) z' W') ∈ Bhit i} ∪
          {v | (v, krwSplice (S.erase i) z' W') ∈ Brec i} := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_union, Bhit, Brec]
        by_cases hv : v i = b₀.1 i <;> simp [hv]
      have hhit_le : cost {u | (u, krwSplice (S.erase i) z' W') ∈ Ai i}
          {v | (v, krwSplice (S.erase i) z' W') ∈ Bhit i} ≤ 1 :=
        h_single i _ _ fun u hu v hv => by
          have hvi : v i = b₀.1 i := hv.2
          have hui : u i ≠ b₀.1 i := hu.2.1
          rw [hvi]; exact hui
      rw [hBsplit]
      exact (h_union_right _ _ _ (hBsplit ▸ (hdisj_W _).mono_left fun _ hu => hu.1)).trans
        (Nat.add_le_add_right hhit_le _)
    have hS_le : S.card ≤ m := (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
    calc 2 ^ n * ∑ W : {i : Fin m // i ∈ S} → BitString n,
          cost {u | (u, krwSplice S z W) ∈ A} {v | (v, krwSplice S z W) ∈ B}
        ≤ 2 ^ n * ∑ W : {i : Fin m // i ∈ S} → BitString n,
            ∑ i ∈ S, cost {u | (u, krwSplice S z W) ∈ Ai i} {v | (v, krwSplice S z W) ∈ B} :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun W _ => hstep1 W)
      _ = ∑ i ∈ S, 2 ^ n * ∑ W : {j : Fin m // j ∈ S} → BitString n,
            cost {u | (u, krwSplice S z W) ∈ Ai i} {v | (v, krwSplice S z W) ∈ B} := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _i ∈ S, (2 ^ n + 2 * m) * (2 ^ n) ^ k := Finset.sum_le_sum fun i hi => hcoord i hi
      _ = S.card * ((2 ^ n + 2 * m) * (2 ^ n) ^ k) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m * ((2 ^ n + 2 ^ n) * (2 ^ n) ^ k) :=
          Nat.mul_le_mul hS_le (Nat.mul_le_mul_right _ (Nat.add_le_add_left h2m _))
      _ = 2 * m * (2 ^ n) ^ (k + 1) := by rw [pow_succ]; ring

/-- **Abstract diagonal-aware EIRS / Håstad–Wigderson recursive slice-sum bound (pure `ℕ`):**
for any subadditive diagonal-vanishing rectangle cost `cost`, under the invariant
`a.1 = b.1 ∨ ∃ i ∈ S, a.1 i ≠ b.1 i ∧ a.2 i = b.2 i` with `2 * m ≤ 2 ^ n`,
`2 ^ n * ∑ W, cost (A^{W, z}) (B^{W, z}) ≤ 4 * #S * (2 ^ n) ^ #S`. Shared by both
`ThresholdFreeKRWAndBarrier` (`urLeafCost`) and `KRWCompositionTiling` (`urTilingCost`). -/
theorem sum_krwCost_le_of_forall_eq_or_exists {m n : ℕ} (h2m : 2 * m ≤ 2 ^ n)
    (cost : Set (BitString m) → Set (BitString m) → ℕ)
    (h_diag_zero : ∀ A' B', (∀ u ∈ A', ∀ v ∈ B', u = v) → cost A' B' = 0)
    (h_single : ∀ (i : Fin m) (A' B' : Set (BitString m)),
      (∀ u ∈ A', ∀ v ∈ B', u i ≠ v i) → cost A' B' ≤ 1)
    (h_union_left : ∀ A₁ A₂ B', cost (A₁ ∪ A₂) B' ≤ cost A₁ B' + cost A₂ B')
    (h_union_right : ∀ A' B₁ B₂, cost A' (B₁ ∪ B₂) ≤ cost A' B₁ + cost A' B₂)
    (h_biUnion_left : ∀ (S : Finset (Fin m)) (As : Fin m → Set (BitString m))
      (B' : Set (BitString m)), cost (⋃ i ∈ S, As i) B' ≤ ∑ i ∈ S, cost (As i) B')
    (h_biUnion_right : ∀ (A' : Set (BitString m)) (S : Finset (Fin m))
      (Bs : Fin m → Set (BitString m)), cost A' (⋃ i ∈ S, Bs i) ≤ ∑ i ∈ S, cost A' (Bs i)) :
    ∀ (k : ℕ) (S : Finset (Fin m)), S.card = k →
      ∀ (A B : Set (BitString m × (Fin m → BitString n))),
        (∀ a ∈ A, ∀ b ∈ B, a.1 = b.1 ∨ ∃ i ∈ S, a.1 i ≠ b.1 i ∧ a.2 i = b.2 i) →
        ∀ (z : Fin m → BitString n),
          2 ^ n * ∑ W : {i : Fin m // i ∈ S} → BitString n,
            cost {u : BitString m | (u, krwSplice S z W) ∈ A}
              {v : BitString m | (v, krwSplice S z W) ∈ B} ≤
            4 * k * (2 ^ n) ^ k
  | 0, S, hcard, A, B, hAB, z => by
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    have hzero (W : {i : Fin m // i ∈ (∅ : Finset (Fin m))} → BitString n) :
        cost {u | (u, krwSplice ∅ z W) ∈ A} {v | (v, krwSplice ∅ z W) ∈ B} = 0 :=
      h_diag_zero _ _ fun u hu v hv =>
        (hAB _ hu _ hv).elim id fun ⟨i, hi, _⟩ => False.elim (Finset.notMem_empty i hi)
    simp only [hzero, Finset.sum_const_zero, Nat.mul_zero, Nat.zero_le]
  | k + 1, S, hcard, A, B, hAB, z => by
    classical
    have h_empty_left : ∀ B', cost ∅ B' = 0 := fun B' => h_diag_zero ∅ B' fun _ h => False.elim h
    have h_empty_right : ∀ A', cost A' ∅ = 0 :=
      fun A' => h_diag_zero A' ∅ fun _ _ _ h => False.elim h
    have hk_lt_m : k + 1 ≤ m := hcard ▸ (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
    by_cases hBempty : B = ∅
    · subst hBempty
      have hzero (W : {i : Fin m // i ∈ S} → BitString n) :
          cost {u | (u, krwSplice S z W) ∈ A} {v | (v, krwSplice S z W) ∈ (∅ : Set _)} = 0 :=
        h_empty_right _
      simp only [hzero, Finset.sum_const_zero, Nat.mul_zero, Nat.zero_le]
    obtain ⟨b₀, hb₀⟩ := Set.ne_empty_iff_nonempty.mp hBempty
    let Aeq : Set (BitString m × (Fin m → BitString n)) := {a ∈ A | a.1 = b₀.1}
    let Ai (i : Fin m) : Set (BitString m × (Fin m → BitString n)) :=
      {a ∈ A | a.1 i ≠ b₀.1 i ∧ a.2 i = b₀.2 i}
    have hcoverA (W : {i : Fin m // i ∈ S} → BitString n) :
        {u | (u, krwSplice S z W) ∈ A} =
          {u | (u, krwSplice S z W) ∈ Aeq} ∪ ⋃ i ∈ S, {u | (u, krwSplice S z W) ∈ Ai i} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, exists_prop, Aeq, Ai]
      constructor
      · intro huA
        rcases hAB (u, krwSplice S z W) huA b₀ hb₀ with huv | ⟨i, hiS, hne, heq⟩
        · exact Or.inl ⟨huA, huv⟩
        · exact Or.inr ⟨i, hiS, huA, hne, heq⟩
      · rintro (⟨huA, _⟩ | ⟨_, _, huA, _, _⟩) <;> exact huA
    have hstepA (W : {i : Fin m // i ∈ S} → BitString n) :
        cost {u | (u, krwSplice S z W) ∈ A} {v | (v, krwSplice S z W) ∈ B} ≤
          cost {u | (u, krwSplice S z W) ∈ Aeq} {v | (v, krwSplice S z W) ∈ B} +
            ∑ i ∈ S, cost {u | (u, krwSplice S z W) ∈ Ai i} {v | (v, krwSplice S z W) ∈ B} := by
      rw [hcoverA W]
      exact (h_union_left _ _ _).trans (Nat.add_le_add_left (h_biUnion_left S _ _) _)
    have hAeq_sum :
        2 ^ n * ∑ W : {i : Fin m // i ∈ S} → BitString n,
          cost {u | (u, krwSplice S z W) ∈ Aeq} {v | (v, krwSplice S z W) ∈ B} ≤
          (k + 1) * 2 ^ n * (2 ^ n) ^ k := by
      by_cases hAeq_empty : Aeq = ∅
      · have hzero (W : {i : Fin m // i ∈ S} → BitString n) :
            cost {u | (u, krwSplice S z W) ∈ Aeq} {v | (v, krwSplice S z W) ∈ B} = 0 := by
          rw [hAeq_empty]; exact h_empty_left _
        simp only [hzero, Finset.sum_const_zero, Nat.mul_zero, Nat.zero_le]
      · obtain ⟨a₀, ha₀A, ha₀eq⟩ := Set.ne_empty_iff_nonempty.mp hAeq_empty
        let Beq : Set (BitString m × (Fin m → BitString n)) := {b ∈ B | b.1 = b₀.1}
        let Bj (j : Fin m) : Set (BitString m × (Fin m → BitString n)) :=
          {b ∈ B | b.1 j ≠ b₀.1 j ∧ b.2 j = a₀.2 j}
        have hcoverB (W : {i : Fin m // i ∈ S} → BitString n) :
            {v | (v, krwSplice S z W) ∈ B} =
              {v | (v, krwSplice S z W) ∈ Beq} ∪ ⋃ j ∈ S, {v | (v, krwSplice S z W) ∈ Bj j} := by
          ext v
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, exists_prop, Beq, Bj]
          constructor
          · intro hvB
            rcases hAB a₀ ha₀A (v, krwSplice S z W) hvB with hav | ⟨j, hjS, hne, heq⟩
            · exact Or.inl ⟨hvB, hav.symm.trans ha₀eq⟩
            · exact Or.inr ⟨j, hjS, hvB, (ha₀eq ▸ hne).symm, heq.symm⟩
          · rintro (⟨hvB, _⟩ | ⟨_, _, hvB, _, _⟩) <;> exact hvB
        have hW_B (W : {i : Fin m // i ∈ S} → BitString n) :
            cost {u | (u, krwSplice S z W) ∈ Aeq} {v | (v, krwSplice S z W) ∈ B} ≤
              ∑ j ∈ S, cost {u | (u, krwSplice S z W) ∈ Aeq} {v | (v, krwSplice S z W) ∈ Bj j} := by
          rw [hcoverB W]
          have hBeq0 : cost {u | (u, krwSplice S z W) ∈ Aeq}
              {v | (v, krwSplice S z W) ∈ Beq} = 0 :=
            h_diag_zero _ _ fun _ hu _ hv => hu.2.trans hv.2.symm
          calc cost {u | (u, krwSplice S z W) ∈ Aeq}
                ({v | (v, krwSplice S z W) ∈ Beq} ∪ ⋃ j ∈ S, {v | (v, krwSplice S z W) ∈ Bj j})
              ≤ 0 + cost {u | (u, krwSplice S z W) ∈ Aeq}
                  (⋃ j ∈ S, {v | (v, krwSplice S z W) ∈ Bj j}) :=
                hBeq0 ▸ h_union_right _ _ _
            _ ≤ ∑ j ∈ S, cost {u | (u, krwSplice S z W) ∈ Aeq}
                  {v | (v, krwSplice S z W) ∈ Bj j} := by
                rw [zero_add]; exact h_biUnion_right _ S _
        have hBj_sum (j : Fin m) (hjS : j ∈ S) :
            ∑ W : {i : Fin m // i ∈ S} → BitString n,
              cost {u | (u, krwSplice S z W) ∈ Aeq} {v | (v, krwSplice S z W) ∈ Bj j} ≤
              (2 ^ n) ^ k := by
          rw [← Equiv.sum_comp (krwSplitSubMatrix j hjS).symm, Fintype.sum_prod_type,
            Finset.sum_eq_single (a₀.2 j)]
          · have hcard_erase : (S.erase j).card = k := by
              rw [Finset.card_erase_of_mem hjS, hcard, Nat.add_sub_cancel]
            have hle1 (W' : {i : Fin m // i ∈ S.erase j} → BitString n) :
                cost
                  {u | (u, krwSplice S z ((krwSplitSubMatrix j hjS).symm (a₀.2 j, W'))) ∈ Aeq}
                  {v | (v, krwSplice S z ((krwSplitSubMatrix j hjS).symm (a₀.2 j, W'))) ∈ Bj j}
                    ≤ 1 :=
              h_single j _ _ fun u hu v hv => by
                rw [show u = b₀.1 from hu.2]; exact hv.2.1.symm
            calc _ ≤ ∑ _W' : {i : Fin m // i ∈ S.erase j} → BitString n, 1 :=
                  Finset.sum_le_sum fun W' _ => hle1 W'
              _ = (2 ^ n) ^ k := by
                  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
                    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe,
                    hcard_erase]
          · intro x _ hxne
            refine Finset.sum_eq_zero fun W' _ => ?_
            have hempty :
                {v | (v, krwSplice S z ((krwSplitSubMatrix j hjS).symm (x, W'))) ∈ Bj j} = ∅ := by
              ext v
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Bj, krwSplice,
                krwSplitSubMatrix, Equiv.coe_fn_symm_mk, hjS, ↓reduceDIte]
              exact fun h => hxne h.2.2
            rw [hempty]; exact h_empty_right _
          · exact fun hnot => False.elim (hnot (Finset.mem_univ _))
        calc 2 ^ n * ∑ W : {i : Fin m // i ∈ S} → BitString n,
              cost {u | (u, krwSplice S z W) ∈ Aeq} {v | (v, krwSplice S z W) ∈ B}
            ≤ 2 ^ n * ∑ j ∈ S, ∑ W : {i : Fin m // i ∈ S} → BitString n,
                cost {u | (u, krwSplice S z W) ∈ Aeq} {v | (v, krwSplice S z W) ∈ Bj j} := by
              rw [Finset.sum_comm]
              exact Nat.mul_le_mul_left _ (Finset.sum_le_sum fun W _ => hW_B W)
          _ ≤ 2 ^ n * ∑ _j ∈ S, (2 ^ n) ^ k :=
              Nat.mul_le_mul_left _ (Finset.sum_le_sum fun j hj => hBj_sum j hj)
          _ = (k + 1) * 2 ^ n * (2 ^ n) ^ k := by rw [Finset.sum_const, hcard, smul_eq_mul]; ring
    have hAi_sum (i : Fin m) (hiS : i ∈ S) :
        2 ^ n * ∑ W : {j : Fin m // j ∈ S} → BitString n,
          cost {u | (u, krwSplice S z W) ∈ Ai i} {v | (v, krwSplice S z W) ∈ B} ≤
          (2 ^ n + 4 * k) * (2 ^ n) ^ k := by
      let Bhit : Set (BitString m × (Fin m → BitString n)) := {b ∈ B | b.1 i = b₀.1 i}
      let Brec : Set (BitString m × (Fin m → BitString n)) := {b ∈ B | b.1 i ≠ b₀.1 i}
      let z' : Fin m → BitString n := Function.update z i (b₀.2 i)
      have hcard_erase : (S.erase i).card = k := by
        rw [Finset.card_erase_of_mem hiS, hcard, Nat.add_sub_cancel]
      have hAB_rec : ∀ a ∈ Ai i, ∀ b ∈ Brec,
          a.1 = b.1 ∨ ∃ j ∈ S.erase i, a.1 j ≠ b.1 j ∧ a.2 j = b.2 j := fun a ha b hb =>
        (hAB a ha.1 b hb.1).imp_right fun ⟨j, hjS, hne, heq⟩ =>
          ⟨j, Finset.mem_erase.mpr ⟨fun hji =>
            hne (krw_bool_eq_of_ne (hji ▸ ha.2.1) (hji ▸ hb.2)), hjS⟩, hne, heq⟩
      refine sum_krwSplice_coord_step hcard hiS cost h_empty_left A B b₀ z (fun W' => ?_)
        (sum_krwCost_le_of_forall_eq_or_exists h2m cost h_diag_zero h_single h_union_left
          h_union_right h_biUnion_left h_biUnion_right k (S.erase i) hcard_erase (Ai i) Brec
          hAB_rec z')
      have hBsplit : {v | (v, krwSplice (S.erase i) z' W') ∈ B} =
          {v | (v, krwSplice (S.erase i) z' W') ∈ Bhit} ∪
          {v | (v, krwSplice (S.erase i) z' W') ∈ Brec} := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_union, Bhit, Brec]
        by_cases hv : v i = b₀.1 i <;> simp [hv]
      have hhit_le : cost {u | (u, krwSplice (S.erase i) z' W') ∈ Ai i}
          {v | (v, krwSplice (S.erase i) z' W') ∈ Bhit} ≤ 1 :=
        h_single i _ _ fun u hu v hv => by
          have hvi : v i = b₀.1 i := hv.2
          have hui : u i ≠ b₀.1 i := hu.2.1
          rw [hvi]; exact hui
      rw [hBsplit]
      exact (h_union_right _ _ _).trans (Nat.add_le_add_right hhit_le _)
    have h4k_le : 2 * 2 ^ n + 4 * k ≤ 4 * 2 ^ n := by omega
    calc 2 ^ n * ∑ W : {i : Fin m // i ∈ S} → BitString n,
          cost {u | (u, krwSplice S z W) ∈ A} {v | (v, krwSplice S z W) ∈ B}
        ≤ 2 ^ n * ∑ W : {i : Fin m // i ∈ S} → BitString n,
            (cost {u | (u, krwSplice S z W) ∈ Aeq} {v | (v, krwSplice S z W) ∈ B} +
              ∑ i ∈ S, cost {u | (u, krwSplice S z W) ∈ Ai i} {v | (v, krwSplice S z W) ∈ B}) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun W _ => hstepA W)
      _ = 2 ^ n * ∑ W : {i : Fin m // i ∈ S} → BitString n,
            cost {u | (u, krwSplice S z W) ∈ Aeq} {v | (v, krwSplice S z W) ∈ B} +
          ∑ i ∈ S, 2 ^ n * ∑ W : {j : Fin m // j ∈ S} → BitString n,
            cost {u | (u, krwSplice S z W) ∈ Ai i} {v | (v, krwSplice S z W) ∈ B} := by
          rw [Finset.sum_add_distrib, Nat.mul_add]
          congr 1
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ (k + 1) * 2 ^ n * (2 ^ n) ^ k + ∑ _i ∈ S, (2 ^ n + 4 * k) * (2 ^ n) ^ k :=
          Nat.add_le_add hAeq_sum (Finset.sum_le_sum fun i hi => hAi_sum i hi)
      _ = (k + 1) * (2 * 2 ^ n + 4 * k) * (2 ^ n) ^ k := by
          rw [Finset.sum_const, hcard, smul_eq_mul]; ring
      _ ≤ (k + 1) * (4 * 2 ^ n) * (2 ^ n) ^ k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4k_le)
      _ = 4 * (k + 1) * (2 ^ n) ^ (k + 1) := by rw [pow_succ]; ring

private noncomputable abbrev kwLeafCost {m : ℕ} (A' B' : Set (BitString m)) : ℕ :=
  Protocol.relLeafCost DiffersAt (fun _ _ => False) A' B'

private theorem exists_differsAt_protocol {m : ℕ} (hm : 1 ≤ m) {A' B' : Set (BitString m)}
    (hdisj : Disjoint A' B') :
    ∃ p : KWProtocol (Fin m), p.Solves DiffersAt A' B' :=
  ⟨universalRelUpperProtocol m hm, fun x hx y hy =>
    (universalRel_iff.mp (solves_universalRelUpperProtocol hm x (Set.mem_univ _)
      y (Set.mem_univ _))) (fun hxy => hdisj.le_bot ⟨hx, hxy ▸ hy⟩)⟩

/-- **Core GMWW17 / Koroth–Meir recursive leaf-completion bound (pure `ℕ`):**
if `1 ≤ m`, `1 ≤ n`, `2 * m ≤ 2 ^ n`, and every pair `(a, b) ∈ A × B` shares a differing active
outer coordinate `i ∈ S` with equal inner block `a.2 i = b.2 i`, then summing `kwLeafCost` over
all `(2 ^ n) ^ #S` assignments `W` on `S` satisfies
`2 ^ n * ∑ W, kwLeafCost (A^{W, z}) (B^{W, z}) ≤ 2 * m * (2 ^ n) ^ #S`. -/
private theorem sum_kwLeafCost_le_of_forall_exists_eq_on {m n : ℕ} (hm : 1 ≤ m) (_hn : 1 ≤ n)
    (h2m : 2 * m ≤ 2 ^ n) :
    ∀ (k : ℕ) (S : Finset (Fin m)), S.card = k →
      ∀ (A B : Set (BitString m × (Fin m → BitString n))),
        (∀ a ∈ A, ∀ b ∈ B, ∃ i ∈ S, a.1 i ≠ b.1 i ∧ a.2 i = b.2 i) →
        ∀ (z : Fin m → BitString n),
          2 ^ n * ∑ W : {i : Fin m // i ∈ S} → BitString n,
            kwLeafCost {u : BitString m | (u, krwSplice S z W) ∈ A}
              {v : BitString m | (v, krwSplice S z W) ∈ B} ≤
            2 * m * (2 ^ n) ^ k :=
  sum_krwCost_le_of_forall_exists_eq_on h2m kwLeafCost
    (Protocol.relLeafCost_empty_left _ _)
    (Protocol.relLeafCost_empty_right _ _)
    (fun i _ _ h => Protocol.relLeafCost_le_one_of_output i fun u hu v hv =>
      differsAt_iff.mpr (h u hu v hv))
    (fun _ _ _ hdisj => Protocol.relLeafCost_union_right (fun _ _ _ h => False.elim h)
      (exists_differsAt_protocol hm hdisj))
    (fun S _ _ hdisj => Protocol.relLeafCost_biUnion_left (fun _ _ _ h => False.elim h) S _ _
      (exists_differsAt_protocol hm hdisj))

/-- **Unconditional GMWW17 / Koroth–Meir Protocol Leaf-Count Composition Theorem**
[GavinskyMeirWeinsteinWigderson2017, KorothMeir2018]: for every `1 ≤ m`, `1 ≤ n` with
`2 * m ≤ 2 ^ n`, every surjective (non-constant) `f : BooleanFunction m`, and every deterministic
protocol `p` solving `KWUniversalCompose f n` (`KW_f ⋄_{KRW} U_n`),
`2 ^ n * formulaSize f ≤ 4 * m * p.leafCount`. -/
theorem two_pow_mul_formulaSize_le_mul_leafCount_kwUniversalCompose {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (h2m : 2 * m ≤ 2 ^ n) {f : BooleanFunction m}
    (hf : Function.Surjective f)
    {p : Protocol (BitString m × (Fin m → BitString n)) (BitString m × (Fin m → BitString n))
      (Fin m × Fin n)}
    (hp : p.Solves (KWUniversalCompose f n) Set.univ Set.univ) :
    2 ^ n * formulaSize f ≤ 4 * m * p.leafCount := by
  classical
  have : NeZero m := ⟨by omega⟩
  let A₀ : Set (BitString m) := {x | f x = true}
  let B₀ : Set (BitString m) := {y | f y = false}
  have hdisj : Disjoint A₀ B₀ := Set.disjoint_left.mpr fun x hx hy =>
    Bool.noConfusion (hx.symm.trans hy)
  have hfs_eq : formulaSize f = kwLeafCost A₀ B₀ := by
    obtain ⟨x₀, hx₀⟩ := hf true; obtain ⟨y₀, hy₀⟩ := hf false
    have hne : ¬ ∀ u ∈ A₀, ∀ v ∈ B₀, False := fun h => h x₀ hx₀ y₀ hy₀
    rw [kwLeafCost, Protocol.relLeafCost, ite_eq_right hne, ← formulaSize_eq_minLeafCount hf,
      ENat.toNat_natCast]
  rw [hfs_eq, show 4 * m = 2 * (2 * m) by ring]
  refine two_pow_mul_relLeafCost_le_of_leaf_bit_bound (fun _ _ _ h => False.elim h) p A₀ B₀
    (exists_differsAt_protocol hm hdisj) (2 * m) fun r c => ?_
  let out := p.leafOutput r
  let Ar : Set (BitString m × (Fin m → BitString n)) :=
    {a | a.1 ∈ A₀ ∧ a ∈ p.leafAlice r ∧ a.2 out.1 out.2 = c}
  let Br : Set (BitString m × (Fin m → BitString n)) :=
    {b | b.1 ∈ B₀ ∧ b ∈ p.leafBob r ∧ b.2 out.1 out.2 = c}
  have hAB : ∀ a ∈ Ar, ∀ b ∈ Br,
      ∃ i ∈ (Finset.univ : Finset (Fin m)), a.1 i ≠ b.1 i ∧ a.2 i = b.2 i := by
    intro a ha b hb
    by_contra hnone; push Not at hnone
    have hres := hp.solves_leafOutput r a ⟨Set.mem_univ _, ha.2.1⟩ b ⟨Set.mem_univ _, hb.2.1⟩
    exact (kwUniversalCompose_iff.mp hres)
      ⟨ha.1, hb.1, fun i hi => hnone i (Finset.mem_univ i) hi⟩ (ha.2.2.trans hb.2.2.symm)
  let eUniv : ({i : Fin m // i ∈ (Finset.univ : Finset (Fin m))} → BitString n) ≃
      (Fin m → BitString n) :=
    { toFun := fun W j => W ⟨j, Finset.mem_univ j⟩, invFun := fun W j => W j.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hbound := sum_kwLeafCost_le_of_forall_exists_eq_on hm hn h2m m Finset.univ
    (by rw [Finset.card_univ, Fintype.card_fin]) Ar Br hAB (fun _ _ => false)
  rw [← Equiv.sum_comp eUniv]
  refine le_trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun W _ => ?_)) hbound
  have hfeq : krwSplice Finset.univ (fun _ _ => false) W = eUniv W :=
    funext fun j => by simp only [krwSplice, Finset.mem_univ, ↓reduceDIte, eUniv, Equiv.coe_fn_mk]
  rw [hfeq]; exact le_rfl

/-- **Unconditional GMWW17 / Koroth–Meir `minLeafCount` Lower Bound**
[GavinskyMeirWeinsteinWigderson2017, KorothMeir2018]: for `1 ≤ m`, `1 ≤ n` with `2 * m ≤ 2 ^ n`
and surjective `f : BooleanFunction m`,
`2 ^ n * formulaSize f ≤ 4 * m * minLeafCount (KWUniversalCompose f n) Set.univ Set.univ`. -/
theorem two_pow_mul_formulaSize_le_mul_minLeafCount_kwUniversalCompose {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (h2m : 2 * m ≤ 2 ^ n) {f : BooleanFunction m}
    (hf : Function.Surjective f) :
    ((2 ^ n * formulaSize f : ℕ) : ℕ∞) ≤
      (4 * m : ℕ) * Protocol.minLeafCount (KWUniversalCompose f n) Set.univ Set.univ := by
  by_cases htop : Protocol.minLeafCount (KWUniversalCompose f n) Set.univ Set.univ = ⊤
  · have hne : ((4 * m : ℕ) : ℕ∞) ≠ 0 := by exact_mod_cast (show 4 * m ≠ 0 by omega)
    rw [htop, ENat.mul_top hne]
    exact le_top
  · set k := (Protocol.minLeafCount (KWUniversalCompose f n) Set.univ Set.univ).toNat
    have hk_eq : (k : ℕ∞) = Protocol.minLeafCount (KWUniversalCompose f n) Set.univ Set.univ :=
      ENat.natCast_toNat htop
    have hnot : ¬ ((k + 1 : ℕ) : ℕ∞) ≤
        Protocol.minLeafCount (KWUniversalCompose f n) Set.univ Set.univ := by
      rw [← hk_eq, Nat.cast_le]
      omega
    rw [Protocol.le_minLeafCount_iff] at hnot
    push Not at hnot
    obtain ⟨p, hp, hlt⟩ := hnot
    have hle : p.leafCount ≤ k := by
      have hlt' : p.leafCount < k + 1 := Nat.cast_lt.mp hlt
      omega
    rw [← hk_eq]
    exact_mod_cast
      (two_pow_mul_formulaSize_le_mul_leafCount_kwUniversalCompose hm hn h2m hf hp).trans
        (Nat.mul_le_mul_left _ hle)

/-- **Unconditional GMWW17 / Koroth–Meir Communication Depth Composition Theorem (all `m, n ≥ 1`)**
[GavinskyMeirWeinsteinWigderson2017, KorothMeir2018]: for **every** `1 ≤ m`, **every** `1 ≤ n`,
and **every** surjective (non-constant) Boolean function `f : BooleanFunction m`,
`Nat.clog 2 (formulaSize f) + n ≤ CC(KW_f ⋄_{KRW} U_n) + Nat.clog 2 (4 * m) + 1`. -/
theorem clog_formulaSize_add_le_ecomplexity_kwUniversalCompose {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) {f : BooleanFunction m} (hf : Function.Surjective f) :
    ((Nat.clog 2 (formulaSize f) + n : ℕ) : ℕ∞) ≤
      Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ +
        ((Nat.clog 2 (4 * m) + 1 : ℕ) : ℕ∞) := by
  by_cases h2m : 2 * m ≤ 2 ^ n
  · have hne : Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) (ecomplexity_kwUniversalCompose_le hm hn f)
    obtain ⟨p, hp, hdp⟩ := Protocol.exists_solves_depth_eq_ecomplexity
      (Protocol.ecomplexity_ne_top_iff.mp hne)
    rw [← hdp]
    norm_cast
    have hleaf := two_pow_mul_formulaSize_le_mul_leafCount_kwUniversalCompose hm hn h2m hf hp
    have hpow_le : 2 ^ n * formulaSize f ≤ 2 ^ (Nat.clog 2 (4 * m) + p.depth) := by
      rw [pow_add]
      calc 2 ^ n * formulaSize f ≤ 4 * m * p.leafCount := hleaf
        _ ≤ 2 ^ Nat.clog 2 (4 * m) * 2 ^ p.depth :=
            Nat.mul_le_mul (Nat.le_pow_clog one_lt_two (4 * m)) p.leafCount_le_two_pow_depth
    rcases Nat.eq_zero_or_pos (Nat.clog 2 (formulaSize f)) with hcf0 | hcf_pos
    · have hfs_pos : 1 ≤ formulaSize f := by
        have : NeZero m := ⟨by omega⟩
        have h1 : ((1 : ℕ) : ℕ∞) ≤ (formulaSize f : ℕ∞) := by
          rw [formulaSize_eq_minLeafCount hf, Protocol.le_minLeafCount_iff]
          intro q _
          exact Nat.cast_le.mpr q.leafCount_pos
        exact Nat.cast_le.mp h1
      have hpow_n : 2 ^ n ≤ 2 ^ (Nat.clog 2 (4 * m) + p.depth) :=
        (Nat.le_mul_of_pos_right _ hfs_pos).trans hpow_le
      have hn_le := (Nat.pow_le_pow_iff_right one_lt_two).mp hpow_n
      omega
    · have hlt : 2 ^ (Nat.clog 2 (formulaSize f) - 1) < formulaSize f :=
        (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
      have hstrict : 2 ^ (n + (Nat.clog 2 (formulaSize f) - 1)) <
          2 ^ (Nat.clog 2 (4 * m) + p.depth) := by
        rw [pow_add]
        exact (Nat.mul_lt_mul_of_pos_left hlt Nat.one_le_two_pow).trans_le hpow_le
      have hexp := (Nat.pow_lt_pow_iff_right one_lt_two).mp hstrict
      omega
  · have hn_le : n ≤ Nat.clog 2 (4 * m) := by
      have hlt : 2 ^ n < 4 * m := by omega
      have hle : n < Nat.clog 2 (4 * m) := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr hlt
      omega
    have hclog_le : Nat.clog 2 (formulaSize f) ≤ formulaDepth f := by
      obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_le_two_pow_formulaDepth f
      exact Nat.clog_le_of_le_pow ((formulaSize_le hF).trans hL)
    have hfd := formulaDepth_le_ecomplexity_kwUniversalCompose hm hn f
    calc ((Nat.clog 2 (formulaSize f) + n : ℕ) : ℕ∞)
        = (Nat.clog 2 (formulaSize f) : ℕ∞) + (n : ℕ∞) := Nat.cast_add _ _
      _ ≤ (formulaDepth f : ℕ∞) + ((Nat.clog 2 (4 * m) + 1 : ℕ) : ℕ∞) :=
          add_le_add (Nat.cast_le.mpr hclog_le) (Nat.cast_le.mpr (by omega))
      _ ≤ Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ +
            ((Nat.clog 2 (4 * m) + 1 : ℕ) : ℕ∞) := add_le_add hfd le_rfl

/-- **Unconditional general-`f` formula-depth composition (`D(f)/4 + n - O(log m)`):** combining
`clog_formulaSize_add_le_ecomplexity_kwUniversalCompose` with Spira's balancing theorem
(`formulaDepth f ≤ 4 * Nat.clog 2 (formulaSize f)`) [Spira1971] gives full linear `+ n` alongside
`D(f) / 4` for **every** surjective Boolean function `f : BooleanFunction m` and **every**
`m ≥ 1, n ≥ 1` (upgrading `KRWUniversal.lean`'s elementary `max (formulaDepth f) n` envelope). -/
theorem formulaDepth_div_four_add_le_ecomplexity_kwUniversalCompose {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) {f : BooleanFunction m} (hf : Function.Surjective f) :
    (formulaDepth f : ℝ) / 4 + (n : ℝ) ≤
      ((Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ).toNat : ℝ) +
        ((Nat.clog 2 (4 * m) + 1 : ℕ) : ℝ) := by
  have hne : Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (ecomplexity_kwUniversalCompose_le hm hn f)
  have hgmww := clog_formulaSize_add_le_ecomplexity_kwUniversalCompose hm hn hf
  rw [← ENat.natCast_toNat hne, ← Nat.cast_add] at hgmww
  have hnat : Nat.clog 2 (formulaSize f) + n ≤
      (Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ).toNat +
        (Nat.clog 2 (4 * m) + 1) := Nat.cast_le.mp hgmww
  obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
  have hspira : formulaDepth f ≤ 4 * Nat.clog 2 (formulaSize f) := by
    rw [← hL]
    exact formulaDepth_le_four_mul_clog hF
  have hnatR : (Nat.clog 2 (formulaSize f) : ℝ) + (n : ℝ) ≤
      ((Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ).toNat : ℝ) +
        ((Nat.clog 2 (4 * m) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  have hspiraR : (formulaDepth f : ℝ) ≤ 4 * (Nat.clog 2 (formulaSize f) : ℝ) := by
    exact_mod_cast hspira
  linarith

private theorem three_mul_le_two_pow_pred {m : ℕ} (hm : 6 ≤ m) : 3 * m ≤ 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
      have : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [this, pow_succ']
    omega

private theorem surjective_of_two_pow_lt_three_mul_formulaSize {m : ℕ} (hm6 : 6 ≤ m)
    {f : BooleanFunction m} (hf : 2 ^ m < 3 * m * formulaSize f) : Function.Surjective f := by
  have h3m_le : 3 * m ≤ 2 ^ (m - 1) := three_mul_le_two_pow_pred hm6
  have hfs_ge2 : 2 ≤ formulaSize f := by
    have : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    nlinarith
  have hfd_pos : 0 < formulaDepth f := by
    obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_le_two_pow_formulaDepth f
    have h2le : 2 ≤ 2 ^ formulaDepth f := hfs_ge2.trans ((formulaSize_le hF).trans hL)
    by_contra h0
    have hfd0 : formulaDepth f = 0 := by omega
    rw [hfd0, pow_zero] at h2le
    omega
  exact surjective_of_pos_formulaDepth hfd_pos

/-- **Shannon-hard slope-`1` `KW_f ⋄_{KRW} U_n` lower bound (`D(f) + n - O(log m)`):**
for all sufficiently large `m`, there exists a Shannon-hard surjective `f : BooleanFunction m`
satisfying `formulaDepth f + n ≤ CC(KW_f ⋄_{KRW} U_n) + O(log m)` for **every** `n ≥ 1`. -/
theorem exists_hard_function_formulaDepth_add_le_ecomplexity_kwUniversalCompose :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∃ f : BooleanFunction m,
      Function.Surjective f ∧
      2 ^ m < 3 * m * formulaSize f ∧
      m ≤ formulaDepth f + Nat.clog 2 (3 * m) ∧
      ∀ n ≥ 1,
        ((formulaDepth f + n : ℕ) : ℕ∞) ≤
          Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ +
            ((Nat.clog 2 (3 * m) + Nat.clog 2 m + Nat.clog 2 (4 * m) + 2 : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := exists_hard_function_formulaSize
  refine ⟨max B 6, fun m hm => ?_⟩
  have hmB : B ≤ m := (le_max_left B 6).trans hm
  have hm6 : 6 ≤ m := (le_max_right B 6).trans hm
  obtain ⟨f, hf⟩ := hB m hmB
  have hclog_fs : m ≤ Nat.clog 2 (formulaSize f) + Nat.clog 2 (3 * m) := by
    have hlt : 2 ^ m < 2 ^ (Nat.clog 2 (3 * m) + Nat.clog 2 (formulaSize f)) := by
      rw [pow_add]
      calc 2 ^ m < 3 * m * formulaSize f := hf
        _ ≤ 2 ^ Nat.clog 2 (3 * m) * 2 ^ Nat.clog 2 (formulaSize f) :=
            Nat.mul_le_mul (Nat.le_pow_clog one_lt_two _) (Nat.le_pow_clog one_lt_two _)
    have hexp := (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt
    omega
  have hclog_le_fd : Nat.clog 2 (formulaSize f) ≤ formulaDepth f := by
    obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_le_two_pow_formulaDepth f
    exact Nat.clog_le_of_le_pow ((formulaSize_le hF).trans hL)
  have hfd_ge : m ≤ formulaDepth f + Nat.clog 2 (3 * m) := by omega
  have hsurj : Function.Surjective f := surjective_of_two_pow_lt_three_mul_formulaSize hm6 hf
  have hfd_ub : formulaDepth f ≤ m + Nat.clog 2 m := by
    have h1 : formulaDepth f ≤ m - 1 + Nat.clog 2 m := Nat.cast_le.mp
      ((formulaDepth_le_ecomplexity_universalRel f).trans (ecomplexity_universalRel_le (by omega)))
    omega
  refine ⟨f, hsurj, hf, hfd_ge, fun n hn => ?_⟩
  have hgmww := clog_formulaSize_add_le_ecomplexity_kwUniversalCompose (by omega) hn hsurj
  have hgap : formulaDepth f + n ≤
      (Nat.clog 2 (formulaSize f) + n) + (Nat.clog 2 (3 * m) + Nat.clog 2 m) := by omega
  calc ((formulaDepth f + n : ℕ) : ℕ∞)
      ≤ (((Nat.clog 2 (formulaSize f) + n) + (Nat.clog 2 (3 * m) + Nat.clog 2 m) : ℕ) : ℕ∞) :=
        Nat.cast_le.mpr hgap
    _ = ((Nat.clog 2 (formulaSize f) + n : ℕ) : ℕ∞) +
          ((Nat.clog 2 (3 * m) + Nat.clog 2 m : ℕ) : ℕ∞) := Nat.cast_add _ _
    _ ≤ (Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ +
          ((Nat.clog 2 (4 * m) + 1 : ℕ) : ℕ∞)) +
          ((Nat.clog 2 (3 * m) + Nat.clog 2 m : ℕ) : ℕ∞) := add_le_add hgmww le_rfl
    _ ≤ Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ +
          ((Nat.clog 2 (3 * m) + Nat.clog 2 m + Nat.clog 2 (4 * m) + 2 : ℕ) : ℕ∞) := by
          rw [add_assoc]
          refine add_le_add le_rfl ?_
          norm_cast
          omega

/-- **Unconditional EIRS01 / Håstad–Wigderson Universal-Relation Composition Lower Bound**
[EdmondsImpagliazzoRudichSgall2001, HastadWigderson1993, GavinskyMeirWeinsteinWigderson2017]:
for all sufficiently large `m` and all `n ≥ 1`,
`m + n ≤ CC(U_m ⋄_{KRW} U_n) + Nat.clog 2 (12 * m ^ 2) + 1`. -/
theorem exists_add_le_ecomplexity_krwUniversalCompose :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ n ≥ 1,
      ((m + n : ℕ) : ℕ∞) ≤
        Protocol.ecomplexity (KRWUniversalCompose m n) Set.univ Set.univ +
          ((Nat.clog 2 (12 * m ^ 2) + 1 : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := exists_hard_function_formulaSize
  refine ⟨max B 6, fun m hm n hn => ?_⟩
  have hmB : B ≤ m := (le_max_left B 6).trans hm
  have hm6 : 6 ≤ m := (le_max_right B 6).trans hm
  obtain ⟨f, hf⟩ := hB m hmB
  have hfsurj : Function.Surjective f := surjective_of_two_pow_lt_three_mul_formulaSize hm6 hf
  by_cases h2m : 2 * m ≤ 2 ^ n
  · have hne : Protocol.ecomplexity (KRWUniversalCompose m n) Set.univ Set.univ ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) (ecomplexity_krwUniversalCompose_le (by omega) hn)
    obtain ⟨p, hp, hdp⟩ := Protocol.exists_solves_depth_eq_ecomplexity
      (Protocol.ecomplexity_ne_top_iff.mp hne)
    rw [← hdp]
    norm_cast
    have hpkw : p.Solves (KWUniversalCompose f n) Set.univ Set.univ := by
      intro a _ b _
      rw [kwUniversalCompose_iff]
      rintro ⟨ha, hb, hcons⟩
      have hne' : a.1 ≠ b.1 := fun heq => Bool.noConfusion (ha.symm.trans (heq ▸ hb))
      exact (krwUniversalCompose_iff.mp (hp a (Set.mem_univ _) b (Set.mem_univ _))) ⟨hne', hcons⟩
    have hleaf := two_pow_mul_formulaSize_le_mul_leafCount_kwUniversalCompose (by omega) hn h2m
      hfsurj hpkw
    have hlt : 2 ^ (m + n) < 2 ^ (Nat.clog 2 (12 * m ^ 2) + p.depth) := by
      rw [pow_add, pow_add]
      calc 2 ^ m * 2 ^ n
          < (3 * m * formulaSize f) * 2 ^ n := Nat.mul_lt_mul_of_pos_right hf Nat.one_le_two_pow
        _ = 3 * m * (2 ^ n * formulaSize f) := by ring
        _ ≤ 3 * m * (4 * m * p.leafCount) := Nat.mul_le_mul_left _ hleaf
        _ = 12 * m ^ 2 * p.leafCount := by ring
        _ ≤ 2 ^ Nat.clog 2 (12 * m ^ 2) * 2 ^ p.depth :=
            Nat.mul_le_mul (Nat.le_pow_clog one_lt_two _) p.leafCount_le_two_pow_depth
    have hexp := (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt
    omega
  · have hn_le : n ≤ Nat.clog 2 (12 * m ^ 2) := by
      have hlt : 2 ^ n < 12 * m ^ 2 := by nlinarith
      exact Nat.le_of_lt ((Nat.lt_clog_iff_pow_lt one_lt_two).mpr hlt)
    have hm_le := pred_le_ecomplexity_krwUniversalCompose_left (m := m) (n := n) (by omega) hn
    calc ((m + n : ℕ) : ℕ∞)
        = ((m - 1 : ℕ) : ℕ∞) + ((n + 1 : ℕ) : ℕ∞) := by norm_cast; omega
      _ ≤ Protocol.ecomplexity (KRWUniversalCompose m n) Set.univ Set.univ +
            ((Nat.clog 2 (12 * m ^ 2) + 1 : ℕ) : ℕ∞) :=
          add_le_add hm_le (Nat.cast_le.mpr (by omega))

/-- **Unconditional two-level `KRWIterUniversalRel [m, n]` lower bound:** transfers
`exists_add_le_ecomplexity_krwUniversalCompose` verbatim through
`ecomplexity_krwIterUniversalRel_pair_eq`. -/
theorem exists_add_le_ecomplexity_krwIterUniversalRel_pair :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ n ≥ 1,
      ((m + n : ℕ) : ℕ∞) ≤
        Protocol.ecomplexity (KRWIterUniversalRel [m, n]) Set.univ Set.univ +
          ((Nat.clog 2 (12 * m ^ 2) + 1 : ℕ) : ℕ∞) := by
  obtain ⟨M₀, hM₀⟩ := exists_add_le_ecomplexity_krwUniversalCompose
  refine ⟨M₀, fun m hm n hn => ?_⟩
  rw [ecomplexity_krwIterUniversalRel_pair_eq]
  exact hM₀ m hm n hn

end GMWWComposition

end Cslib.Communication
