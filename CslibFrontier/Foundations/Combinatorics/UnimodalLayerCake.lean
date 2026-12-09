/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unimodal Layer-Cake Lemma and Product-Binomial Diagonal-Peak Bounds

Elementary finite-combinatorics inequalities used to bound diagonal-chain block restrictions of
real-weight threshold gates without wire-count overhead.

## Main definitions

- `IsUnimodalOn`: unimodality of a real sequence `μ : ℕ → ℝ` on a discrete interval `[L, R]`.
- `binomP1`: one-dimensional symmetric Binomial PMF on `ℓ - 1` trials, zero outside `[0, ℓ - 1]`.
- `binomProd`: product of `k` independent copies of `binomP1 ℓ`.
- `diagBases`: base vectors in `{0, ..., ℓ - 1}^k` with at least one zero coordinate.
- `diagMaxCoord`: maximum coordinate of a diagonal base vector `d : Fin k → Fin ℓ`.
- `diagLen`: length `(ℓ - 1) - diagMaxCoord d` of the diagonal ray starting at `d`.
- `diagWeight`: product Binomial PMF evaluated at step `t` along diagonal `d`.
- `diagPeak`: maximum value of `diagWeight k ℓ d` along diagonal `d`.
- `diagPeakSum`: sum of diagonal peaks `∑ d ∈ diagBases k ℓ, diagPeak k ℓ d`.

## Main results

- `sum_mul_le_of_subinterval_le`: finite unimodal layer-cake inequality lifting uniform
  subinterval bounds to unimodal weighted sums.
- `isUnimodalOn_of_logConcave`: positive log-concave sequences on `[L, R]` are unimodal.
- `two_mul_peak_eq_endpoints_add_sum_abs_diff`: exact unimodal peak-to-variation identity.
- `two_mul_diagPeakSum_eq_tv`: exact identity equating `2 * diagPeakSum k ℓ` to the
  `ℓ₁` total variation of `binomProd k ℓ` along the all-ones shift.
- `diagPeakSum_sq_le`: closed-form Cauchy–Schwarz upper bound
  `(diagPeakSum k ℓ) ^ 2 ≤ ((1 + 1 / ℓ) ^ k - (1 - 1 / ℓ) ^ k) / 2`.
- `diagPeakSum_le_two_sqrt`: universal bound `diagPeakSum k ℓ ≤ 2 * √(k / ℓ)` for all
  `0 < k` and `0 < ℓ`.

## References

* [P. Erdős, *On a lemma of Littlewood and Offord*][Erdos1945]
* [D. M. Kane and R. Williams, *Super-Linear Gate and Super-Quadratic Wire Lower Bounds for
  Depth-Two and Depth-Three Threshold Circuits*][KaneWilliams2016]
-/

set_option autoImplicit false

namespace Cslib.Combinatorics.UnimodalLayerCake

open scoped BigOperators

section UnimodalSequences

/-- A real sequence `μ : ℕ → ℝ` is unimodal on `Finset.Icc L R` if every intermediate value
is at least the minimum of any two flanking values. -/
@[expose] public def IsUnimodalOn (μ : ℕ → ℝ) (L R : ℕ) : Prop :=
  ∀ i j k, L ≤ i → i ≤ j → j ≤ k → k ≤ R → min (μ i) (μ k) ≤ μ j

private lemma IsUnimodalOn.sub_const {μ : ℕ → ℝ} {L R : ℕ} (hμ : IsUnimodalOn μ L R) (c : ℝ) :
    IsUnimodalOn (fun t => μ t - c) L R := by
  intro i j k hi hij hjk hk
  dsimp only
  rw [min_sub_sub_right]
  exact sub_le_sub_right (hμ i j k hi hij hjk hk) c

private lemma IsUnimodalOn.mono_interval {μ : ℕ → ℝ} {L R L' R' : ℕ}
    (hμ : IsUnimodalOn μ L R) (hL : L ≤ L') (hR : R' ≤ R) :
    IsUnimodalOn μ L' R' := by
  intro i j k hi hij hjk hk
  exact hμ i j k (le_trans hL hi) hij hjk (le_trans hk hR)

/-- **Unimodal Layer-Cake Lemma** (finite-sum induction on `R - L`):
if `μ` is nonnegative, unimodal on `[L, R]`, and bounded by `M`, and `f, g` satisfy a uniform
subinterval bound `∑_{t ∈ [a, b]} f t ≤ C + D * ∑_{t ∈ [a, b]} g t` with `0 ≤ C`, then
`∑_{t ∈ [L, R]} μ t * f t ≤ C * M + D * ∑_{t ∈ [L, R]} μ t * g t`. -/
public theorem sum_mul_le_of_subinterval_le {f g : ℕ → ℝ} {C D : ℝ}
    (hC : 0 ≤ C) :
    ∀ (d L R : ℕ), R - L = d → L ≤ R →
      ∀ (μ : ℕ → ℝ) (M : ℝ),
        (∀ t ∈ Finset.Icc L R, 0 ≤ μ t) →
        IsUnimodalOn μ L R →
        (∀ t ∈ Finset.Icc L R, μ t ≤ M) →
        (∀ a b, L ≤ a → a ≤ b → b ≤ R →
          ∑ t ∈ Finset.Icc a b, f t ≤ C + D * ∑ t ∈ Finset.Icc a b, g t) →
        ∑ t ∈ Finset.Icc L R, μ t * f t ≤ C * M + D * ∑ t ∈ Finset.Icc L R, μ t * g t := by
  intro d
  induction d with
  | zero =>
      intro L R hd hLR μ M hnonneg _ hM hsub
      have hRL : R = L := by omega
      subst R
      have hL_mem : L ∈ Finset.Icc L L := Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
      have hμL_nn : 0 ≤ μ L := hnonneg L hL_mem
      have hμL_le : μ L ≤ M := hM L hL_mem
      have hfg : f L ≤ C + D * g L := by
        simpa using hsub L L le_rfl le_rfl le_rfl
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have h1 : μ L * f L ≤ μ L * (C + D * g L) := mul_le_mul_of_nonneg_left hfg hμL_nn
      have h2 : μ L * C ≤ C * M := by
        rw [mul_comm (μ L) C]
        exact mul_le_mul_of_nonneg_left hμL_le hC
      nlinarith
  | succ d ih =>
      intro L R hd hLR μ M hnonneg huni hM hsub
      have hLtR : L < R := by omega
      let m : ℝ := min (μ L) (μ R)
      have hm_nn : 0 ≤ m :=
        le_min (hnonneg L (Finset.mem_Icc.mpr ⟨le_rfl, hLR⟩))
          (hnonneg R (Finset.mem_Icc.mpr ⟨hLR, le_rfl⟩))
      have hm_le : ∀ t ∈ Finset.Icc L R, m ≤ μ t := by
        intro t ht
        rcases Finset.mem_Icc.mp ht with ⟨htL, htR⟩
        exact huni L t R le_rfl htL htR le_rfl
      let μ' : ℕ → ℝ := fun t => μ t - m
      have hμ'_nn : ∀ t ∈ Finset.Icc L R, 0 ≤ μ' t := fun t ht => sub_nonneg.mpr (hm_le t ht)
      have hμ'_le : ∀ t ∈ Finset.Icc L R, μ' t ≤ M - m := fun t ht =>
        sub_le_sub_right (hM t ht) m
      have hμ'_uni : IsUnimodalOn μ' L R := huni.sub_const m
      have hdecomp_f :
          ∑ t ∈ Finset.Icc L R, μ t * f t =
            m * ∑ t ∈ Finset.Icc L R, f t + ∑ t ∈ Finset.Icc L R, μ' t * f t := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp [μ']
        ring
      have hdecomp_g :
          ∑ t ∈ Finset.Icc L R, μ t * g t =
            m * ∑ t ∈ Finset.Icc L R, g t + ∑ t ∈ Finset.Icc L R, μ' t * g t := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp [μ']
        ring
      have hfull : m * ∑ t ∈ Finset.Icc L R, f t ≤ m * (C + D * ∑ t ∈ Finset.Icc L R, g t) :=
        mul_le_mul_of_nonneg_left (hsub L R le_rfl hLR le_rfl) hm_nn
      rcases le_total (μ L) (μ R) with hLRμ | hRLμ
      · have hμ'L : μ' L = 0 := by simp [μ', m, min_eq_left hLRμ]
        have hIcc : Finset.Icc L R = insert L (Finset.Icc (L + 1) R) := by
          ext t
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : L ∉ Finset.Icc (L + 1) R := by simp
        have hsum'_f :
            ∑ t ∈ Finset.Icc L R, μ' t * f t = ∑ t ∈ Finset.Icc (L + 1) R, μ' t * f t := by
          rw [hIcc, Finset.sum_insert hnotmem, hμ'L, zero_mul, zero_add]
        have hsum'_g :
            ∑ t ∈ Finset.Icc L R, μ' t * g t = ∑ t ∈ Finset.Icc (L + 1) R, μ' t * g t := by
          rw [hIcc, Finset.sum_insert hnotmem, hμ'L, zero_mul, zero_add]
        have hrec := ih (L + 1) R (by omega) (by omega) μ' (M - m)
          (fun t ht => hμ'_nn t (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega,
            (Finset.mem_Icc.mp ht).2⟩))
          (hμ'_uni.mono_interval (by omega) le_rfl)
          (fun t ht => hμ'_le t (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega,
            (Finset.mem_Icc.mp ht).2⟩))
          (fun a b ha hab hb => hsub a b (by omega) hab hb)
        rw [hdecomp_f, hdecomp_g, hsum'_f, hsum'_g]
        nlinarith
      · have hμ'R : μ' R = 0 := by simp [μ', m, min_eq_right hRLμ]
        have hIcc : Finset.Icc L R = insert R (Finset.Icc L (R - 1)) := by
          ext t
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : R ∉ Finset.Icc L (R - 1) := by
          simp only [Finset.mem_Icc]
          omega
        have hsum'_f :
            ∑ t ∈ Finset.Icc L R, μ' t * f t = ∑ t ∈ Finset.Icc L (R - 1), μ' t * f t := by
          rw [hIcc, Finset.sum_insert hnotmem, hμ'R, zero_mul, zero_add]
        have hsum'_g :
            ∑ t ∈ Finset.Icc L R, μ' t * g t = ∑ t ∈ Finset.Icc L (R - 1), μ' t * g t := by
          rw [hIcc, Finset.sum_insert hnotmem, hμ'R, zero_mul, zero_add]
        have hrec := ih L (R - 1) (by omega) (by omega) μ' (M - m)
          (fun t ht => hμ'_nn t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1,
            by have := (Finset.mem_Icc.mp ht).2; omega⟩))
          (hμ'_uni.mono_interval le_rfl (by omega))
          (fun t ht => hμ'_le t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1,
            by have := (Finset.mem_Icc.mp ht).2; omega⟩))
          (fun a b ha hab hb => hsub a b ha hab (by omega))
        rw [hdecomp_f, hdecomp_g, hsum'_f, hsum'_g]
        nlinarith

/-- Convenient specialization of `sum_mul_le_of_subinterval_le` to intervals `[0, T]`. -/
public theorem sum_mul_le_of_subinterval_le_zero {f g μ : ℕ → ℝ} {T : ℕ} {C D M : ℝ}
    (hC : 0 ≤ C)
    (hnonneg : ∀ t ≤ T, 0 ≤ μ t)
    (huni : IsUnimodalOn μ 0 T)
    (hM : ∀ t ≤ T, μ t ≤ M)
    (hsub : ∀ a b, a ≤ b → b ≤ T →
      ∑ t ∈ Finset.Icc a b, f t ≤ C + D * ∑ t ∈ Finset.Icc a b, g t) :
    ∑ t ∈ Finset.Icc 0 T, μ t * f t ≤ C * M + D * ∑ t ∈ Finset.Icc 0 T, μ t * g t := by
  exact sum_mul_le_of_subinterval_le hC T 0 T (Nat.sub_zero T) (Nat.zero_le T) μ M
    (fun t ht => hnonneg t (Finset.mem_Icc.mp ht).2)
    huni
    (fun t ht => hM t (Finset.mem_Icc.mp ht).2)
    (fun a b _ hab hb => hsub a b hab hb)

/-- Positive log-concave sequences on `[L, R]` are unimodal on `[L, R]`. -/
public theorem isUnimodalOn_of_logConcave {a : ℕ → ℝ} {L R : ℕ}
    (hpos : ∀ t ∈ Finset.Icc L R, 0 < a t)
    (hlogc : ∀ t, L ≤ t → t + 2 ≤ R → a t * a (t + 2) ≤ a (t + 1) * a (t + 1)) :
    IsUnimodalOn a L R := by
  have hratio : ∀ u v, L ≤ u → u ≤ v → v + 1 ≤ R →
      a (v + 1) / a v ≤ a (u + 1) / a u := by
    intro u v hu huv hv
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le huv
    induction k with
    | zero => simp
    | succ k ih =>
        have hstep : a (u + k + 2) / a (u + k + 1) ≤ a (u + k + 1) / a (u + k) := by
          have hp0 : 0 < a (u + k) := hpos _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hp1 : 0 < a (u + k + 1) := hpos _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          rw [div_le_div_iff₀ hp1 hp0]
          simpa [Nat.add_assoc, mul_comm] using hlogc (u + k) (by omega) (by omega)
        exact le_trans (by simpa [Nat.add_assoc] using hstep) (ih (by omega) (by omega))
  intro i j k hi hij hjk hk
  by_contra hlt
  push Not at hlt
  have hlt_i : a j < a i := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt_k : a j < a k := lt_of_lt_of_le hlt (min_le_right _ _)
  have hex_inc : ∃ v, j ≤ v ∧ v + 1 ≤ k ∧ a v < a (v + 1) := by
    by_contra hno
    push Not at hno
    have hdec : ∀ m, j + m ≤ k → a (j + m) ≤ a j := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
          intro hm
          exact le_trans (hno (j + m) (by omega) (by omega)) (ih (by omega))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
    exact not_lt_of_ge (hdec m le_rfl) hlt_k
  rcases hex_inc with ⟨v, hjv, hvk, hv_inc⟩
  have hinc_left : ∀ m, i + m ≤ j → a i ≤ a (i + m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        have hp_u : 0 < a (i + m) := hpos _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hp_v : 0 < a v := hpos _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have h1 : 1 < a (v + 1) / a v := (one_lt_div hp_v).mpr hv_inc
        have h2 : a (v + 1) / a v ≤ a (i + m + 1) / a (i + m) :=
          hratio (i + m) v (by omega) (by omega) (by omega)
        have h3 : a (i + m) < a (i + m + 1) := (one_lt_div hp_u).mp (lt_of_lt_of_le h1 h2)
        exact le_trans (ih (by omega)) (le_of_lt h3)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact not_lt_of_ge (hinc_left m le_rfl) hlt_i

/-- **Exact Unimodal Peak-to-Variation Identity**: for any unimodal sequence `a` on `[0, T]`
attaining its maximum at `t₀ ≤ T`, `2 * a t₀ = a 0 + a T + ∑_{t < T} |a (t + 1) - a t|`. -/
public theorem two_mul_peak_eq_endpoints_add_sum_abs_diff {a : ℕ → ℝ} {T t₀ : ℕ}
    (huni : IsUnimodalOn a 0 T) (ht₀ : t₀ ≤ T) (hmax : ∀ t ≤ T, a t ≤ a t₀) :
    2 * a t₀ = a 0 + a T + ∑ t ∈ Finset.range T, |a (t + 1) - a t| := by
  have hleft : ∀ t < t₀, a t ≤ a (t + 1) := by
    intro t ht
    have h1 := huni t (t + 1) t₀ (Nat.zero_le t) (Nat.le_succ t) ht ht₀
    rwa [min_eq_left (hmax t (by omega))] at h1
  have hright : ∀ t, t₀ ≤ t → t < T → a (t + 1) ≤ a t := by
    intro t h1 h2
    have h3 := huni t₀ t (t + 1) (Nat.zero_le t₀) h1 (Nat.le_succ t) h2
    rwa [min_eq_right (hmax (t + 1) h2)] at h3
  have hsplit :
      ∑ t ∈ Finset.range T, |a (t + 1) - a t| =
        ∑ t ∈ Finset.range t₀, |a (t + 1) - a t| +
        ∑ t ∈ Finset.Ico t₀ T, |a (t + 1) - a t| := by
    have hdisj : Disjoint (Finset.range t₀) (Finset.Ico t₀ T) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := Finset.mem_range.mp hx1
      have h2 := (Finset.mem_Ico.mp hx2).1
      omega
    have hunion : Finset.range T = Finset.range t₀ ∪ Finset.Ico t₀ T := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hsum_left : ∑ t ∈ Finset.range t₀, |a (t + 1) - a t| = a t₀ - a 0 := by
    have hcongr : ∑ t ∈ Finset.range t₀, |a (t + 1) - a t| =
        ∑ t ∈ Finset.range t₀, (a (t + 1) - a t) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      exact abs_of_nonneg (sub_nonneg.mpr (hleft t (Finset.mem_range.mp ht)))
    rw [hcongr, Finset.sum_range_sub]
  have hsum_right : ∑ t ∈ Finset.Ico t₀ T, |a (t + 1) - a t| = a t₀ - a T := by
    have hcongr : ∑ t ∈ Finset.Ico t₀ T, |a (t + 1) - a t| =
        ∑ t ∈ Finset.Ico t₀ T, (a t - a (t + 1)) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rcases Finset.mem_Ico.mp ht with ⟨h1, h2⟩
      rw [abs_of_nonpos (sub_nonpos.mpr (hright t h1 h2)), neg_sub]
    rw [hcongr]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht₀
    clear hcongr hsplit hright hleft hmax huni ht₀
    induction m with
    | zero => simp
    | succ m ih =>
        have hIco : Finset.Ico t₀ (t₀ + (m + 1)) = insert (t₀ + m) (Finset.Ico t₀ (t₀ + m)) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hnotmem : t₀ + m ∉ Finset.Ico t₀ (t₀ + m) := by simp
        rw [hIco, Finset.sum_insert hnotmem, ih]
        have : t₀ + (m + 1) = t₀ + m + 1 := by omega
        rw [this]
        ring
  rw [hsplit, hsum_left, hsum_right]
  ring

end UnimodalSequences

section BinomialDiagonalPeak

/-- 1D Binomial PMF on `ℓ - 1` trials, extended by `0` outside `{0, ..., ℓ - 1}`. -/
@[expose] public noncomputable def binomP1 (ℓ : ℕ) (r : ℤ) : ℝ :=
  if 0 ≤ r ∧ r < (ℓ : ℤ) then
    ((Nat.choose (ℓ - 1) r.toNat : ℕ) : ℝ) / (2 : ℝ) ^ (ℓ - 1)
  else 0

private noncomputable def binomQ1 (ℓ s : ℕ) : ℝ :=
  ((Nat.choose ℓ s : ℕ) : ℝ) / (2 : ℝ) ^ ℓ

/-- Product Binomial PMF on `k` independent coordinates of `{0, ..., ℓ - 1}`. -/
@[expose] public noncomputable def binomProd (k ℓ : ℕ) (r : Fin k → ℤ) : ℝ :=
  ∏ i : Fin k, binomP1 ℓ (r i)

private noncomputable def binomQProd (k ℓ : ℕ) (s : Fin k → Fin (ℓ + 1)) : ℝ :=
  ∏ i : Fin k, binomQ1 ℓ (s i : ℕ)

private lemma binomP1_nonneg (ℓ : ℕ) (r : ℤ) : 0 ≤ binomP1 ℓ r := by
  unfold binomP1
  split_ifs <;> positivity

private lemma binomP1_pos {ℓ : ℕ} {r : ℕ} (hr : r < ℓ) : 0 < binomP1 ℓ (r : ℤ) := by
  unfold binomP1
  split_ifs with h
  · rw [Int.toNat_natCast]
    have hchoose : 0 < Nat.choose (ℓ - 1) r := Nat.choose_pos (by omega)
    positivity
  · omega

private lemma binomP1_eq_zero_of_lt_zero (ℓ : ℕ) {r : ℤ} (hr : r < 0) : binomP1 ℓ r = 0 := by
  unfold binomP1
  split_ifs with h
  · omega
  · rfl

private lemma binomP1_eq_zero_of_ge (ℓ : ℕ) {r : ℤ} (hr : (ℓ : ℤ) ≤ r) : binomP1 ℓ r = 0 := by
  unfold binomP1
  split_ifs with h
  · omega
  · rfl

private lemma binomQ1_nonneg (ℓ s : ℕ) : 0 ≤ binomQ1 ℓ s := by
  unfold binomQ1
  positivity

private lemma choose_logConcave (m r : ℕ) :
    Nat.choose m r * Nat.choose m (r + 2) ≤ Nat.choose m (r + 1) * Nat.choose m (r + 1) := by
  by_cases hrm : r + 2 ≤ m
  · have h1 : Nat.choose m r * (m - r) = Nat.choose m (r + 1) * (r + 1) := by
      have := Nat.choose_succ_right_eq m r
      linarith
    have h2 : Nat.choose m (r + 1) * (m - (r + 1)) = Nat.choose m (r + 2) * (r + 2) := by
      have := Nat.choose_succ_right_eq m (r + 1)
      linarith
    have hprod :
        Nat.choose m r * Nat.choose m (r + 2) * ((m - r) * (r + 2)) =
          Nat.choose m (r + 1) * Nat.choose m (r + 1) * ((r + 1) * (m - (r + 1))) := by
      calc
        Nat.choose m r * Nat.choose m (r + 2) * ((m - r) * (r + 2))
          = (Nat.choose m r * (m - r)) * (Nat.choose m (r + 2) * (r + 2)) := by ring
        _ = (Nat.choose m (r + 1) * (r + 1)) * (Nat.choose m (r + 1) * (m - (r + 1))) := by
            rw [h1, h2]
        _ = Nat.choose m (r + 1) * Nat.choose m (r + 1) * ((r + 1) * (m - (r + 1))) := by ring
    have hcoeff : (r + 1) * (m - (r + 1)) ≤ (m - r) * (r + 2) := by
      have hsub1 : m - (r + 1) + 1 = m - r := by omega
      nlinarith
    have hpos : 0 < (m - r) * (r + 2) := by
      have : 0 < m - r := by omega
      positivity
    have hle :
        Nat.choose m r * Nat.choose m (r + 2) * ((m - r) * (r + 2)) ≤
          Nat.choose m (r + 1) * Nat.choose m (r + 1) * ((m - r) * (r + 2)) := by
      rw [hprod]
      exact Nat.mul_le_mul_left _ hcoeff
    exact Nat.le_of_mul_le_mul_right hle hpos
  · have h0 : Nat.choose m (r + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0, mul_zero]
    exact Nat.zero_le _

private lemma binomP1_logConcave {ℓ r : ℕ} (hr : r + 2 < ℓ) :
    binomP1 ℓ (r : ℤ) * binomP1 ℓ ((r + 2 : ℕ) : ℤ) ≤
      binomP1 ℓ ((r + 1 : ℕ) : ℤ) * binomP1 ℓ ((r + 1 : ℕ) : ℤ) := by
  unfold binomP1
  split_ifs <;> try omega
  simp only [Int.toNat_natCast]
  rw [div_mul_div_comm, div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast choose_logConcave (ℓ - 1) r

private lemma add_one_mul_choose_eq (n k : ℕ) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => simp
      | succ k' =>
          simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k' + 1 + 1)]
  | succ n ih =>
      cases k with
      | zero => simp
      | succ k' =>
          rw [Nat.choose_succ_succ n k', Nat.choose_succ_succ (n + 1) (k' + 1)]
          have h1 := ih k'
          have h2 := ih (k' + 1)
          have h3 : Nat.choose n k' + Nat.choose n (k' + 1) = Nat.choose (n + 1) (k' + 1) :=
            (Nat.choose_succ_succ n k').symm
          linarith

private lemma binomP1_eq_of_choose_mul {ℓ s r m : ℕ} (hℓ : 0 < ℓ) (hr : r < ℓ)
    (hchoose : ℓ * Nat.choose (ℓ - 1) r = m * Nat.choose ℓ s) :
    binomP1 ℓ (r : ℤ) = (2 * (m : ℝ) / (ℓ : ℝ)) * binomQ1 ℓ s := by
  have hchooseR : (ℓ : ℝ) * (Nat.choose (ℓ - 1) r : ℝ) = (m : ℝ) * (Nat.choose ℓ s : ℝ) := by
    exact_mod_cast hchoose
  have hpow : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    simp [pow_succ, mul_comm]
  have hℓpos : (ℓ : ℝ) ≠ 0 := by positivity
  have h2pos : (2 : ℝ) ^ (ℓ - 1) ≠ 0 := by positivity
  unfold binomP1 binomQ1
  split_ifs with h
  · rw [Int.toNat_natCast, hpow]
    field_simp [hℓpos, h2pos]
    linarith
  · omega

private lemma binomP1_sub_one_eq {ℓ s : ℕ} (hℓ : 0 < ℓ) (hs : s ≤ ℓ) :
    binomP1 ℓ ((s : ℤ) - 1) = (2 * (s : ℝ) / (ℓ : ℝ)) * binomQ1 ℓ s := by
  cases s with
  | zero =>
      simp [binomP1_eq_zero_of_lt_zero]
  | succ s' =>
      have hcast : (((s' + 1 : ℕ) : ℤ) - 1) = (s' : ℤ) := by omega
      rw [hcast]
      have hchoose : ℓ * Nat.choose (ℓ - 1) s' = (s' + 1) * Nat.choose ℓ (s' + 1) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
        simpa [Nat.add_sub_cancel] using add_one_mul_choose_eq m s'
      exact binomP1_eq_of_choose_mul hℓ (by omega) hchoose

private lemma binomP1_eq {ℓ s : ℕ} (hℓ : 0 < ℓ) (hs : s ≤ ℓ) :
    binomP1 ℓ (s : ℤ) = (2 * ((ℓ - s : ℕ) : ℝ) / (ℓ : ℝ)) * binomQ1 ℓ s := by
  by_cases hsl : s = ℓ
  · subst hsl
    simp [binomP1_eq_zero_of_ge]
  · have hlt : s < ℓ := by omega
    have hchoose : ℓ * Nat.choose (ℓ - 1) s = (ℓ - s) * Nat.choose ℓ s := by
      have h1 : ℓ * Nat.choose (ℓ - 1) (ℓ - s - 1) = (ℓ - s) * Nat.choose ℓ (ℓ - s) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
        have hsub : m + 1 - s = (m - s) + 1 := by omega
        have hsub2 : m + 1 - s - 1 = m - s := by omega
        rw [hsub2, hsub]
        simpa [Nat.add_sub_cancel] using add_one_mul_choose_eq m (m - s)
      have hsym1 : Nat.choose ℓ (ℓ - s) = Nat.choose ℓ s := Nat.choose_symm hs
      have hsym2 : Nat.choose (ℓ - 1) (ℓ - s - 1) = Nat.choose (ℓ - 1) s := by
        have : ℓ - s - 1 = (ℓ - 1) - s := by omega
        rw [this]
        exact Nat.choose_symm (by omega)
      rwa [hsym1, hsym2] at h1
    exact binomP1_eq_of_choose_mul hℓ hlt hchoose

private lemma sum_binomQ1 (ℓ : ℕ) : ∑ s : Fin (ℓ + 1), binomQ1 ℓ (s : ℕ) = 1 := by
  unfold binomQ1
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun s => ((Nat.choose ℓ s : ℕ) : ℝ))]
  have hsum : (∑ s ∈ Finset.range (ℓ + 1), (Nat.choose ℓ s : ℝ)) = (2 : ℝ) ^ ℓ := by
    exact_mod_cast Nat.sum_range_choose ℓ
  rw [hsum, div_self (by positivity)]

private lemma sum_binomQ1_mul_first (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∑ s : Fin (ℓ + 1), binomQ1 ℓ (s : ℕ) * (2 * (s : ℝ) / (ℓ : ℝ)) = 1 := by
  have hcongr :
      ∑ s : Fin (ℓ + 1), binomQ1 ℓ (s : ℕ) * (2 * (s : ℝ) / (ℓ : ℝ)) =
        ∑ s : Fin (ℓ + 1), binomP1 ℓ ((s : ℤ) - 1) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_comm, ← binomP1_sub_one_eq hℓ (Nat.lt_succ_iff.mp s.isLt)]
  rw [hcongr, Fin.sum_univ_succ]
  rw [show binomP1 ℓ ((((0 : Fin (ℓ + 1)) : ℕ) : ℤ) - 1) = 0 from by
    simpa using binomP1_eq_zero_of_lt_zero ℓ (r := -1) (by omega), zero_add]
  have hstep :
      ∑ i : Fin ℓ, binomP1 ℓ (((i.succ : Fin (ℓ + 1)) : ℤ) - 1) =
        ∑ i : Fin ℓ, binomQ1 (ℓ - 1) (i : ℕ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hval : (((i.succ : Fin (ℓ + 1)) : ℕ) : ℤ) - 1 = (i : ℤ) := by
      simp [Fin.val_succ]
    rw [hval]
    unfold binomP1 binomQ1
    split_ifs with h
    · rw [Int.toNat_natCast]
    · have := i.isLt
      omega
  rw [hstep]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  simpa [Nat.add_sub_cancel] using sum_binomQ1 m

private lemma sum_binomQ1_mul_cross (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∑ s : Fin (ℓ + 1),
        binomQ1 ℓ (s : ℕ) * (2 * ((ℓ - (s : ℕ) : ℕ) : ℝ) / (ℓ : ℝ)) *
          (2 * ((s : ℕ) : ℝ) / (ℓ : ℝ)) = 1 - 1 / (ℓ : ℝ) := by
  by_cases hℓ1 : ℓ = 1
  · subst hℓ1
    simp [Fin.sum_univ_two]
  · have hℓ2 : 2 ≤ ℓ := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hℓ2
    have hsum_nat :
        ∑ s ∈ Finset.range (2 + m + 1), s * (2 + m - s) * Nat.choose (2 + m) s =
          (2 + m) * (1 + m) * 2 ^ m := by
      have hterm :
          ∀ s ∈ Finset.range (2 + m + 1),
            s * (2 + m - s) * Nat.choose (2 + m) s =
              if 1 ≤ s ∧ s ≤ 1 + m then (2 + m) * (1 + m) * Nat.choose m (s - 1) else 0 := by
        intro s hs
        have hsl : s ≤ 2 + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        split_ifs with hcond
        · obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
          have hr : r ≤ m := by omega
          have h1 : (r + 1) * Nat.choose (2 + m) (r + 1) = (2 + m) * Nat.choose (1 + m) r := by
            have := add_one_mul_choose_eq (1 + m) r
            have hadd : 1 + m + 1 = 2 + m := by omega
            rw [hadd] at this
            linarith
          have h2 : (1 + m - r) * Nat.choose (1 + m) r = (1 + m) * Nat.choose m r := by
            have hsym1 : Nat.choose (1 + m) r = Nat.choose (1 + m) (1 + m - r) :=
              (Nat.choose_symm (by omega)).symm
            have hsym2 : Nat.choose m r = Nat.choose m (m - r) :=
              (Nat.choose_symm hr).symm
            have hsub : 1 + m - r = (m - r) + 1 := by omega
            rw [hsym1, hsym2, hsub]
            have := add_one_mul_choose_eq m (m - r)
            have hadd : m + 1 = 1 + m := by omega
            rw [hadd] at this
            linarith
          have hsub0 : 2 + m - (r + 1) = 1 + m - r := by omega
          have hsub1 : r + 1 - 1 = r := by omega
          rw [hsub0, hsub1]
          calc
            (r + 1) * (1 + m - r) * Nat.choose (2 + m) (r + 1)
              = (1 + m - r) * ((r + 1) * Nat.choose (2 + m) (r + 1)) := by ring
            _ = (1 + m - r) * ((2 + m) * Nat.choose (1 + m) r) := by rw [h1]
            _ = (2 + m) * ((1 + m - r) * Nat.choose (1 + m) r) := by ring
            _ = (2 + m) * ((1 + m) * Nat.choose m r) := by rw [h2]
            _ = (2 + m) * (1 + m) * Nat.choose m r := by ring
        · have hzero : s = 0 ∨ s = 2 + m := by omega
          rcases hzero with rfl | rfl <;> simp
      rw [Finset.sum_congr rfl hterm]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (2 + m + 1)).filter (fun s => 1 ≤ s ∧ s ≤ 1 + m) =
          Finset.Icc 1 (1 + m) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        omega
      rw [hfilt, ← Finset.mul_sum]
      have hshift :
          ∑ s ∈ Finset.Icc 1 (1 + m), Nat.choose m (s - 1) =
            ∑ r ∈ Finset.range (m + 1), Nat.choose m r := by
        refine Finset.sum_bij (fun s _ => s - 1) ?_ ?_ ?_ ?_
        · intro s hs
          rw [Finset.mem_Icc] at hs
          rw [Finset.mem_range]
          omega
        · intro s₁ hs₁ s₂ hs₂ h
          rw [Finset.mem_Icc] at hs₁ hs₂
          omega
        · intro r hr
          rw [Finset.mem_range] at hr
          refine ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro s _
          rfl
      rw [hshift, Nat.sum_range_choose]
    have hsum_real :
        ∑ s : Fin (2 + m + 1),
            ((s : ℕ) : ℝ) * (((2 + m - (s : ℕ) : ℕ) : ℝ)) * (Nat.choose (2 + m) (s : ℕ) : ℝ) =
          ((2 + m : ℕ) : ℝ) * ((1 + m : ℕ) : ℝ) * (2 : ℝ) ^ m := by
      rw [Fin.sum_univ_eq_sum_range
        (fun s => (s : ℝ) * ((2 + m - s : ℕ) : ℝ) * (Nat.choose (2 + m) s : ℝ))]
      exact_mod_cast hsum_nat
    have hrew :
        ∑ s : Fin (2 + m + 1),
            binomQ1 (2 + m) (s : ℕ) *
              (2 * ((2 + m - (s : ℕ) : ℕ) : ℝ) / ((2 + m : ℕ) : ℝ)) *
              (2 * ((s : ℕ) : ℝ) / ((2 + m : ℕ) : ℝ)) =
          (4 / (((2 + m : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 + m))) *
            ∑ s : Fin (2 + m + 1),
              ((s : ℕ) : ℝ) * (((2 + m - (s : ℕ) : ℕ) : ℝ)) *
                (Nat.choose (2 + m) (s : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold binomQ1
      ring
    rw [hrew, hsum_real]
    have hpos1 : ((2 + m : ℕ) : ℝ) ≠ 0 := by positivity
    have hpos2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hpow : (2 : ℝ) ^ (2 + m) = 4 * (2 : ℝ) ^ m := by
      rw [pow_add]
      norm_num
    rw [hpow]
    push_cast
    field_simp [hpos1, hpos2]
    ring

private lemma sum_binomQ1_mul_sq_right (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∑ s : Fin (ℓ + 1), binomQ1 ℓ (s : ℕ) * (2 * ((s : ℕ) : ℝ) / (ℓ : ℝ)) ^ 2 =
      1 + 1 / (ℓ : ℝ) := by
  have h1 := sum_binomQ1_mul_first ℓ hℓ
  have h2 := sum_binomQ1_mul_cross ℓ hℓ
  have hsplit :
      ∑ s : Fin (ℓ + 1), binomQ1 ℓ (s : ℕ) * (2 * ((s : ℕ) : ℝ) / (ℓ : ℝ)) ^ 2 =
        2 * (∑ s : Fin (ℓ + 1), binomQ1 ℓ (s : ℕ) * (2 * ((s : ℕ) : ℝ) / (ℓ : ℝ))) -
        ∑ s : Fin (ℓ + 1),
          binomQ1 ℓ (s : ℕ) * (2 * ((ℓ - (s : ℕ) : ℕ) : ℝ) / (ℓ : ℝ)) *
            (2 * ((s : ℕ) : ℝ) / (ℓ : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsub : ((ℓ - (s : ℕ) : ℕ) : ℝ) = (ℓ : ℝ) - ((s : ℕ) : ℝ) :=
      Nat.cast_sub (Nat.lt_succ_iff.mp s.isLt)
    have hℓne : (ℓ : ℝ) ≠ 0 := by positivity
    rw [hsub]
    field_simp [hℓne]
    ring
  rw [hsplit, h1, h2]
  ring

private lemma sum_binomQ1_mul_sq_left (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∑ s : Fin (ℓ + 1), binomQ1 ℓ (s : ℕ) * (2 * ((ℓ - (s : ℕ) : ℕ) : ℝ) / (ℓ : ℝ)) ^ 2 =
      1 + 1 / (ℓ : ℝ) := by
  have hsym :
      ∑ s : Fin (ℓ + 1), binomQ1 ℓ (s : ℕ) * (2 * ((ℓ - (s : ℕ) : ℕ) : ℝ) / (ℓ : ℝ)) ^ 2 =
        ∑ s : Fin (ℓ + 1), binomQ1 ℓ (s : ℕ) * (2 * ((s : ℕ) : ℝ) / (ℓ : ℝ)) ^ 2 := by
    refine Fintype.sum_equiv (Fin.revPerm) _ _ fun s => ?_
    have hrev : ((Fin.revPerm s : Fin (ℓ + 1)) : ℕ) = ℓ - (s : ℕ) := by
      change (s.rev : ℕ) = ℓ - (s : ℕ)
      simp [Fin.val_rev]
    have hchoose : Nat.choose ℓ (ℓ - (s : ℕ)) = Nat.choose ℓ (s : ℕ) :=
      Nat.choose_symm (Nat.lt_succ_iff.mp s.isLt)
    unfold binomQ1
    rw [hrev, hchoose]
  rw [hsym]
  exact sum_binomQ1_mul_sq_right ℓ hℓ

/-- Diagonal base vectors in `{0, ..., ℓ - 1}^k` with at least one coordinate equal to `0`. -/
@[expose] public def diagBases (k ℓ : ℕ) : Finset (Fin k → Fin ℓ) :=
  Finset.univ.filter fun d => ∃ i : Fin k, (d i : ℕ) = 0

/-- Maximum coordinate of a diagonal base vector `d : Fin k → Fin ℓ`. -/
@[expose] public def diagMaxCoord {k ℓ : ℕ} (d : Fin k → Fin ℓ) : ℕ :=
  Finset.univ.sup fun i : Fin k => (d i : ℕ)

/-- Maximum step index `T(d) = (ℓ - 1) - max_i d_i` along diagonal `d` in `{0, ..., ℓ - 1}^k`. -/
@[expose] public def diagLen {k ℓ : ℕ} (d : Fin k → Fin ℓ) : ℕ :=
  (ℓ - 1) - diagMaxCoord d

/-- Every coordinate of `d` is bounded above by `diagMaxCoord d`. -/
public lemma val_le_diagMaxCoord {k ℓ : ℕ} (d : Fin k → Fin ℓ) (i : Fin k) :
    (d i : ℕ) ≤ diagMaxCoord d :=
  Finset.le_sup (f := fun j : Fin k => (d j : ℕ)) (Finset.mem_univ i)

/-- The maximum coordinate of `d : Fin k → Fin ℓ` is strictly less than `ℓ` when `0 < ℓ`. -/
public lemma diagMaxCoord_lt {k ℓ : ℕ} (hℓ : 0 < ℓ) (d : Fin k → Fin ℓ) :
    diagMaxCoord d < ℓ := by
  unfold diagMaxCoord
  rw [Finset.sup_lt_iff hℓ]
  intro i _
  exact (d i).isLt

/-- When `0 < k`, some coordinate of `d : Fin k → Fin ℓ` attains `diagMaxCoord d`. -/
public lemma exists_eq_diagMaxCoord {k ℓ : ℕ} (hk : 0 < k) (d : Fin k → Fin ℓ) :
    ∃ i : Fin k, (d i : ℕ) = diagMaxCoord d := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j : Fin k => (d j : ℕ))
  exact ⟨i, hi.symm⟩

/-- Value of the product Binomial PMF at step `t` along diagonal `d`. -/
@[expose] public noncomputable def diagWeight (k ℓ : ℕ) (d : Fin k → Fin ℓ) (t : ℕ) : ℝ :=
  binomProd k ℓ (fun i => ((d i : ℕ) + t : ℕ))

/-- Maximum of the product Binomial PMF along diagonal `d`. -/
@[expose] public noncomputable def diagPeak (k ℓ : ℕ) (d : Fin k → Fin ℓ) : ℝ :=
  (Finset.Icc 0 (diagLen d)).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le _)) (diagWeight k ℓ d)

/-- Sum of diagonal peaks `M_sum(k, ℓ) = ∑_{d : min d = 0} max_t p(d + t·1)`. -/
@[expose] public noncomputable def diagPeakSum (k ℓ : ℕ) : ℝ :=
  ∑ d ∈ diagBases k ℓ, diagPeak k ℓ d

/-- Every value of `diagWeight k ℓ d` is nonnegative. -/
public lemma diagWeight_nonneg (k ℓ : ℕ) (d : Fin k → Fin ℓ) (t : ℕ) :
    0 ≤ diagWeight k ℓ d t := by
  unfold diagWeight binomProd
  exact Finset.prod_nonneg fun _ _ => binomP1_nonneg ℓ _

private lemma diagWeight_pos {k ℓ : ℕ} (hℓ : 0 < ℓ) (d : Fin k → Fin ℓ) {t : ℕ}
    (ht : t ≤ diagLen d) : 0 < diagWeight k ℓ d t := by
  unfold diagWeight binomProd
  refine Finset.prod_pos fun i _ => binomP1_pos ?_
  have h1 := val_le_diagMaxCoord d i
  have h2 := diagMaxCoord_lt hℓ d
  unfold diagLen at ht
  omega

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hga : 0 ≤ g a := le_trans hfa hfga
      have hfs : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hfga ih' hfs hga

/-- The product Binomial weights along diagonal `d` form a unimodal sequence on `[0, diagLen d]`. -/
public lemma diagWeight_unimodal {k ℓ : ℕ} (hℓ : 0 < ℓ) (d : Fin k → Fin ℓ) :
    IsUnimodalOn (diagWeight k ℓ d) 0 (diagLen d) := by
  refine isUnimodalOn_of_logConcave
    (fun t ht => diagWeight_pos hℓ d (Finset.mem_Icc.mp ht).2) ?_
  intro t _ ht2
  unfold diagWeight binomProd
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine prod_le_prod_real Finset.univ _ _
    (fun i _ => mul_nonneg (binomP1_nonneg ℓ _) (binomP1_nonneg ℓ _))
    fun i _ => ?_
  have h1 := val_le_diagMaxCoord d i
  have h2 := diagMaxCoord_lt hℓ d
  unfold diagLen at ht2
  have hlt : (d i : ℕ) + t + 2 < ℓ := by omega
  have hlc := binomP1_logConcave hlt
  simpa [Nat.add_assoc] using hlc

/-- Every weight along diagonal `d` is bounded above by `diagPeak k ℓ d`. -/
public lemma diagWeight_le_diagPeak {k ℓ : ℕ} (d : Fin k → Fin ℓ) {t : ℕ} (ht : t ≤ diagLen d) :
    diagWeight k ℓ d t ≤ diagPeak k ℓ d :=
  Finset.le_sup' (diagWeight k ℓ d) (Finset.mem_Icc.mpr ⟨Nat.zero_le t, ht⟩)

/-- Every diagonal peak `diagPeak k ℓ d` is nonnegative. -/
public lemma diagPeak_nonneg (k ℓ : ℕ) (d : Fin k → Fin ℓ) : 0 ≤ diagPeak k ℓ d :=
  le_trans (diagWeight_nonneg k ℓ d 0) (diagWeight_le_diagPeak d (Nat.zero_le _))

/-- The sum of diagonal peaks `diagPeakSum k ℓ` is nonnegative. -/
public lemma diagPeakSum_nonneg (k ℓ : ℕ) : 0 ≤ diagPeakSum k ℓ :=
  Finset.sum_nonneg fun d _ => diagPeak_nonneg k ℓ d

/-- **Exact Diagonal-Peak to Total-Variation Identity**:
`2 * diagPeakSum k ℓ = ∑_{s : Fin k → Fin (ℓ + 1)} |binomProd k ℓ s - binomProd k ℓ (s - 1)|`. -/
public theorem two_mul_diagPeakSum_eq_tv {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    2 * diagPeakSum k ℓ =
      ∑ s : Fin k → Fin (ℓ + 1),
        |binomProd k ℓ (fun i => ((s i : ℕ) : ℤ)) -
          binomProd k ℓ (fun i => ((s i : ℕ) : ℤ) - 1)| := by
  have hdiag_eq : ∀ d ∈ diagBases k ℓ,
      2 * diagPeak k ℓ d =
        ∑ t ∈ Finset.Icc 0 (diagLen d + 1),
          |binomProd k ℓ (fun i => (((d i : ℕ) + t : ℕ) : ℤ)) -
            binomProd k ℓ (fun i => (((d i : ℕ) + t : ℕ) : ℤ) - 1)| := by
    intro d hd
    have hmem_peak := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr (Nat.zero_le (diagLen d)))
      (diagWeight k ℓ d)
    rcases hmem_peak with ⟨t₀, ht₀_mem, ht₀_eq⟩
    have ht₀ : t₀ ≤ diagLen d := (Finset.mem_Icc.mp ht₀_mem).2
    have hmax : ∀ t ≤ diagLen d, diagWeight k ℓ d t ≤ diagWeight k ℓ d t₀ := by
      intro t ht
      rw [← ht₀_eq]
      exact diagWeight_le_diagPeak d ht
    have hpeak := two_mul_peak_eq_endpoints_add_sum_abs_diff (diagWeight_unimodal hℓ d) ht₀ hmax
    rw [← ht₀_eq] at hpeak
    have hzero_prev : binomProd k ℓ (fun i => (((d i : ℕ) + 0 : ℕ) : ℤ) - 1) = 0 := by
      rcases (Finset.mem_filter.mp hd).2 with ⟨i₀, hi₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [hi₀, binomP1_eq_zero_of_lt_zero]
    have htop_curr : binomProd k ℓ (fun i => (((d i : ℕ) + (diagLen d + 1) : ℕ) : ℤ)) = 0 := by
      rcases exists_eq_diagMaxCoord hk d with ⟨i₁, hi₁⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i₁) ?_
      have hdm := diagMaxCoord_lt hℓ d
      have heq : (d i₁ : ℕ) + (diagLen d + 1) = ℓ := by
        unfold diagLen
        omega
      dsimp only
      rw [heq]
      exact binomP1_eq_zero_of_ge ℓ le_rfl
    have hIcc_split :
        Finset.Icc 0 (diagLen d + 1) =
          insert 0 (insert (diagLen d + 1) (Finset.Icc 1 (diagLen d))) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h0_notmem : 0 ∉ insert (diagLen d + 1) (Finset.Icc 1 (diagLen d)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have htop_notmem : diagLen d + 1 ∉ Finset.Icc 1 (diagLen d) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc_split, Finset.sum_insert h0_notmem, Finset.sum_insert htop_notmem]
    rw [hzero_prev, sub_zero]
    rw [show binomProd k ℓ (fun i => (((d i : ℕ) + 0 : ℕ) : ℤ)) = diagWeight k ℓ d 0 from rfl,
      abs_of_nonneg (diagWeight_nonneg k ℓ d 0)]
    rw [htop_curr, zero_sub, abs_neg]
    have htop_prev :
        binomProd k ℓ (fun i => (((d i : ℕ) + (diagLen d + 1) : ℕ) : ℤ) - 1) =
          diagWeight k ℓ d (diagLen d) := by
      unfold diagWeight
      congr 1
      funext i
      omega
    rw [htop_prev, abs_of_nonneg (diagWeight_nonneg k ℓ d (diagLen d))]
    have hmid :
        ∑ t ∈ Finset.Icc 1 (diagLen d),
            |binomProd k ℓ (fun i => (((d i : ℕ) + t : ℕ) : ℤ)) -
              binomProd k ℓ (fun i => (((d i : ℕ) + t : ℕ) : ℤ) - 1)| =
          ∑ t ∈ Finset.range (diagLen d), |diagWeight k ℓ d (t + 1) - diagWeight k ℓ d t| := by
      refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_Icc] at ht
        rw [Finset.mem_range]
        omega
      · intro t₁ ht₁ t₂ ht₂ h
        rw [Finset.mem_Icc] at ht₁ ht₂
        omega
      · intro r hr
        rw [Finset.mem_range] at hr
        exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht
        rw [Finset.mem_Icc] at ht
        unfold diagWeight
        congr 2
        · congr 1; funext i; omega
        · congr 1; funext i; omega
    unfold diagPeak
    rw [hmid, hpeak]
    ring
  unfold diagPeakSum
  rw [Finset.mul_sum, Finset.sum_congr rfl hdiag_eq]
  rw [Finset.sum_sigma' (diagBases k ℓ) (fun d => Finset.Icc 0 (diagLen d + 1))
    (fun d t =>
      |binomProd k ℓ (fun i => (((d i : ℕ) + t : ℕ) : ℤ)) -
        binomProd k ℓ (fun i => (((d i : ℕ) + t : ℕ) : ℤ) - 1)|)]
  let active : Finset (Fin k → Fin (ℓ + 1)) :=
    Finset.univ.filter fun s => (∀ i, (s i : ℕ) < ℓ) ∨ (∀ i, 1 ≤ (s i : ℕ))
  have hinactive :
      ∑ s : Fin k → Fin (ℓ + 1),
          |binomProd k ℓ (fun i => ((s i : ℕ) : ℤ)) -
            binomProd k ℓ (fun i => ((s i : ℕ) : ℤ) - 1)| =
        ∑ s ∈ active,
          |binomProd k ℓ (fun i => ((s i : ℕ) : ℤ)) -
            binomProd k ℓ (fun i => ((s i : ℕ) : ℤ) - 1)| := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro s _ hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_forall, not_lt,
      not_le] at hs
    rcases hs with ⟨⟨i₁, hi₁⟩, ⟨i₀, hi₀⟩⟩
    have h1 : binomProd k ℓ (fun i => ((s i : ℕ) : ℤ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₁) (binomP1_eq_zero_of_ge ℓ (by dsimp only; omega))
    have h2 : binomProd k ℓ (fun i => ((s i : ℕ) : ℤ) - 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (binomP1_eq_zero_of_lt_zero ℓ (by dsimp only; omega))
    rw [h1, h2, sub_self, abs_zero]
  rw [hinactive]
  refine Finset.sum_bij
    (fun (p : Σ _d : Fin k → Fin ℓ, ℕ)
        (hp : p ∈ (diagBases k ℓ).sigma fun d => Finset.Icc 0 (diagLen d + 1)) =>
      fun i : Fin k => (⟨(p.1 i : ℕ) + p.2, by
        have h1 := val_le_diagMaxCoord p.1 i
        have h2 := diagMaxCoord_lt hℓ p.1
        have h3 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).2).2
        unfold diagLen at h3
        omega⟩ : Fin (ℓ + 1)))
    ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hd, ht⟩
    have ht_le := (Finset.mem_Icc.mp ht).2
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : p.2 = 0
    · left
      intro i
      simp [h0]
    · right
      intro i
      change 1 ≤ (p.1 i : ℕ) + p.2
      omega
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_sigma.mp hp₁ with ⟨hd₁, _⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨hd₂, _⟩
    rcases (Finset.mem_filter.mp hd₁).2 with ⟨i₁, hi₁⟩
    rcases (Finset.mem_filter.mp hd₂).2 with ⟨i₂, hi₂⟩
    have hval : ∀ i, (p₁.1 i : ℕ) + p₁.2 = (p₂.1 i : ℕ) + p₂.2 := by
      intro i
      have := congrFun heq i
      exact congrArg Fin.val this
    have hle1 : p₂.2 ≤ p₁.2 := by
      have hv := hval i₁
      rw [hi₁] at hv
      omega
    have hle2 : p₁.2 ≤ p₂.2 := by
      have hv := hval i₂
      rw [hi₂] at hv
      omega
    have ht_eq : p₁.2 = p₂.2 := le_antisymm hle2 hle1
    have hd_eq : p₁.1 = p₂.1 := by
      funext i
      apply Fin.ext
      have := hval i
      omega
    cases p₁
    cases p₂
    simp only at hd_eq ht_eq
    subst hd_eq
    subst ht_eq
    rfl
  · intro s hs
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    let t : ℕ := Finset.univ.inf' hne (fun i : Fin k => (s i : ℕ))
    have ht_le : ∀ i : Fin k, t ≤ (s i : ℕ) := fun i =>
      Finset.inf'_le (fun j : Fin k => (s j : ℕ)) (Finset.mem_univ i)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne (fun i : Fin k => (s i : ℕ))
    have hd_lt : ∀ i : Fin k, (s i : ℕ) - t < ℓ := by
      intro i
      rcases hs with hlt | hge
      · have := hlt i
        omega
      · have h1 := hge i₀
        have h2 := Nat.lt_succ_iff.mp (s i).isLt
        have ht1 : 1 ≤ t := by omega
        omega
    let d : Fin k → Fin ℓ := fun i => ⟨(s i : ℕ) - t, hd_lt i⟩
    have hd_mem : d ∈ diagBases k ℓ := by
      simp only [diagBases, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i₀, by dsimp [d]; omega⟩
    have ht_mem : t ∈ Finset.Icc 0 (diagLen d + 1) := by
      refine Finset.mem_Icc.mpr ⟨Nat.zero_le t, ?_⟩
      rcases exists_eq_diagMaxCoord hk d with ⟨i₁, hi₁⟩
      have hdm := diagMaxCoord_lt hℓ d
      have hs1 := Nat.lt_succ_iff.mp (s i₁).isLt
      have hle1 := ht_le i₁
      unfold diagLen
      have : (d i₁ : ℕ) = (s i₁ : ℕ) - t := rfl
      omega
    refine ⟨⟨d, t⟩, Finset.mem_sigma.mpr ⟨hd_mem, ht_mem⟩, ?_⟩
    funext i
    apply Fin.ext
    dsimp [d]
    have := ht_le i
    omega
  · intro p _
    rfl

/-- **Closed-Form Cauchy–Schwarz Bound on `diagPeakSum`**:
`(diagPeakSum k ℓ) ^ 2 ≤ ((1 + 1 / ℓ) ^ k - (1 - 1 / ℓ) ^ k) / 2`. -/
public theorem diagPeakSum_sq_le {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    (diagPeakSum k ℓ) ^ 2 ≤
      ((1 + 1 / (ℓ : ℝ)) ^ k - (1 - 1 / (ℓ : ℝ)) ^ k) / 2 := by
  let Q : (Fin k → Fin (ℓ + 1)) → ℝ := binomQProd k ℓ
  let A : (Fin k → Fin (ℓ + 1)) → ℝ := fun s =>
    ∏ i : Fin k, (2 * ((ℓ - (s i : ℕ) : ℕ) : ℝ) / (ℓ : ℝ))
  let B : (Fin k → Fin (ℓ + 1)) → ℝ := fun s =>
    ∏ i : Fin k, (2 * ((s i : ℕ) : ℝ) / (ℓ : ℝ))
  have hQ_nn : ∀ s, 0 ≤ Q s := fun s => Finset.prod_nonneg fun i _ => binomQ1_nonneg ℓ (s i : ℕ)
  have hprod_A : ∀ s, binomProd k ℓ (fun i => ((s i : ℕ) : ℤ)) = A s * Q s := by
    intro s
    unfold binomProd A Q binomQProd
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => binomP1_eq hℓ (Nat.lt_succ_iff.mp (s i).isLt)
  have hprod_B : ∀ s, binomProd k ℓ (fun i => ((s i : ℕ) : ℤ) - 1) = B s * Q s := by
    intro s
    unfold binomProd B Q binomQProd
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => binomP1_sub_one_eq hℓ (Nat.lt_succ_iff.mp (s i).isLt)
  have htv :
      2 * diagPeakSum k ℓ =
        ∑ s : Fin k → Fin (ℓ + 1), Real.sqrt (Q s) * (Real.sqrt (Q s) * |A s - B s|) := by
    rw [two_mul_diagPeakSum_eq_tv hk hℓ]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hprod_A s, hprod_B s, ← sub_mul, abs_mul, abs_of_nonneg (hQ_nn s)]
    rw [← mul_assoc, Real.mul_self_sqrt (hQ_nn s), mul_comm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → Fin (ℓ + 1)))
    (fun s => Real.sqrt (Q s)) (fun s => Real.sqrt (Q s) * |A s - B s|)
  rw [← htv] at hcs
  have hsum_Q : ∑ s : Fin k → Fin (ℓ + 1), (Real.sqrt (Q s)) ^ 2 = 1 := by
    have h1 : ∑ s : Fin k → Fin (ℓ + 1), (Real.sqrt (Q s)) ^ 2 = ∑ s, Q s :=
      Finset.sum_congr rfl fun s _ => Real.sq_sqrt (hQ_nn s)
    rw [h1]
    unfold Q binomQProd
    rw [← Fintype.prod_sum (fun (_ : Fin k) (r : Fin (ℓ + 1)) => binomQ1 ℓ (r : ℕ))]
    simp [sum_binomQ1]
  have hsum_A2 : ∑ s : Fin k → Fin (ℓ + 1), Q s * (A s) ^ 2 = (1 + 1 / (ℓ : ℝ)) ^ k := by
    have h1 : ∀ s, Q s * (A s) ^ 2 =
        ∏ i : Fin k, (binomQ1 ℓ (s i : ℕ) * (2 * ((ℓ - (s i : ℕ) : ℕ) : ℝ) / (ℓ : ℝ)) ^ 2) := by
      intro s
      unfold Q binomQProd A
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (r : Fin (ℓ + 1)) =>
      binomQ1 ℓ (r : ℕ) * (2 * ((ℓ - (r : ℕ) : ℕ) : ℝ) / (ℓ : ℝ)) ^ 2)]
    simp [sum_binomQ1_mul_sq_left ℓ hℓ]
  have hsum_B2 : ∑ s : Fin k → Fin (ℓ + 1), Q s * (B s) ^ 2 = (1 + 1 / (ℓ : ℝ)) ^ k := by
    have h1 : ∀ s, Q s * (B s) ^ 2 =
        ∏ i : Fin k, (binomQ1 ℓ (s i : ℕ) * (2 * ((s i : ℕ) : ℝ) / (ℓ : ℝ)) ^ 2) := by
      intro s
      unfold Q binomQProd B
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (r : Fin (ℓ + 1)) =>
      binomQ1 ℓ (r : ℕ) * (2 * ((r : ℕ) : ℝ) / (ℓ : ℝ)) ^ 2)]
    simp [sum_binomQ1_mul_sq_right ℓ hℓ]
  have hsum_AB : ∑ s : Fin k → Fin (ℓ + 1), Q s * A s * B s = (1 - 1 / (ℓ : ℝ)) ^ k := by
    have h1 : ∀ s, Q s * A s * B s =
        ∏ i : Fin k, (binomQ1 ℓ (s i : ℕ) * (2 * ((ℓ - (s i : ℕ) : ℕ) : ℝ) / (ℓ : ℝ)) *
          (2 * ((s i : ℕ) : ℝ) / (ℓ : ℝ))) := by
      intro s
      unfold Q binomQProd A B
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (r : Fin (ℓ + 1)) =>
      binomQ1 ℓ (r : ℕ) * (2 * ((ℓ - (r : ℕ) : ℕ) : ℝ) / (ℓ : ℝ)) *
        (2 * ((r : ℕ) : ℝ) / (ℓ : ℝ)))]
    simp [sum_binomQ1_mul_cross ℓ hℓ]
  have hsum_diff :
      ∑ s : Fin k → Fin (ℓ + 1), (Real.sqrt (Q s) * |A s - B s|) ^ 2 =
        2 * (1 + 1 / (ℓ : ℝ)) ^ k - 2 * (1 - 1 / (ℓ : ℝ)) ^ k := by
    have h1 : ∀ s, (Real.sqrt (Q s) * |A s - B s|) ^ 2 =
        Q s * (A s) ^ 2 + Q s * (B s) ^ 2 - 2 * (Q s * A s * B s) := by
      intro s
      rw [mul_pow, Real.sq_sqrt (hQ_nn s), sq_abs]
      ring
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum_A2, hsum_B2, hsum_AB]
    ring
  rw [hsum_Q, hsum_diff, one_mul] at hcs
  linarith

/-- Upper bound `diagPeakSum k ℓ ≤ 1` (each diagonal peak is bounded by its diagonal sum). -/
public theorem diagPeakSum_le_one {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    diagPeakSum k ℓ ≤ 1 := by
  have hle_sum :
      diagPeakSum k ℓ ≤
        ∑ d ∈ diagBases k ℓ, ∑ t ∈ Finset.Icc 0 (diagLen d), diagWeight k ℓ d t := by
    refine Finset.sum_le_sum fun d _ => ?_
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ :=
      Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr (Nat.zero_le (diagLen d)))
        (diagWeight k ℓ d)
    unfold diagPeak
    rw [ht₀_eq]
    exact Finset.single_le_sum (fun t _ => diagWeight_nonneg k ℓ d t) ht₀_mem
  have hbiject :
      ∑ d ∈ diagBases k ℓ, ∑ t ∈ Finset.Icc 0 (diagLen d), diagWeight k ℓ d t =
        ∑ r : Fin k → Fin ℓ, binomProd k ℓ (fun i => ((r i : ℕ) : ℤ)) := by
    rw [Finset.sum_sigma' (diagBases k ℓ) (fun d => Finset.Icc 0 (diagLen d))
      (fun d t => diagWeight k ℓ d t)]
    refine Finset.sum_bij
      (fun (p : Σ _d : Fin k → Fin ℓ, ℕ)
          (hp : p ∈ (diagBases k ℓ).sigma fun d => Finset.Icc 0 (diagLen d)) =>
        fun i : Fin k => (⟨(p.1 i : ℕ) + p.2, by
          have h1 := val_le_diagMaxCoord p.1 i
          have h2 := diagMaxCoord_lt hℓ p.1
          have h3 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).2).2
          unfold diagLen at h3
          omega⟩ : Fin ℓ))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_sigma.mp hp₁ with ⟨hd₁, _⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨hd₂, _⟩
      rcases (Finset.mem_filter.mp hd₁).2 with ⟨i₁, hi₁⟩
      rcases (Finset.mem_filter.mp hd₂).2 with ⟨i₂, hi₂⟩
      have hval : ∀ i, (p₁.1 i : ℕ) + p₁.2 = (p₂.1 i : ℕ) + p₂.2 := fun i =>
        congrArg Fin.val (congrFun heq i)
      have ht_eq : p₁.2 = p₂.2 := by
        have := hval i₁
        have := hval i₂
        omega
      have hd_eq : p₁.1 = p₂.1 := by
        funext i
        apply Fin.ext
        have := hval i
        omega
      cases p₁; cases p₂; simp only at hd_eq ht_eq; subst hd_eq; subst ht_eq; rfl
    · intro r _
      have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      let t : ℕ := Finset.univ.inf' hne (fun i : Fin k => (r i : ℕ))
      have ht_le : ∀ i : Fin k, t ≤ (r i : ℕ) := fun i =>
        Finset.inf'_le (fun j : Fin k => (r j : ℕ)) (Finset.mem_univ i)
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne (fun i : Fin k => (r i : ℕ))
      let d : Fin k → Fin ℓ := fun i => ⟨(r i : ℕ) - t, by have := (r i).isLt; omega⟩
      have hd_mem : d ∈ diagBases k ℓ := by
        simp only [diagBases, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i₀, by dsimp [d]; omega⟩
      have ht_mem : t ∈ Finset.Icc 0 (diagLen d) := by
        refine Finset.mem_Icc.mpr ⟨Nat.zero_le t, ?_⟩
        rcases exists_eq_diagMaxCoord hk d with ⟨i₁, hi₁⟩
        have hdm := diagMaxCoord_lt hℓ d
        have hr1 := (r i₁).isLt
        have hle1 := ht_le i₁
        unfold diagLen
        have : (d i₁ : ℕ) = (r i₁ : ℕ) - t := rfl
        omega
      refine ⟨⟨d, t⟩, Finset.mem_sigma.mpr ⟨hd_mem, ht_mem⟩, ?_⟩
      funext i; apply Fin.ext; dsimp [d]; have := ht_le i; omega
  have hsum_one : ∑ r : Fin k → Fin ℓ, binomProd k ℓ (fun i => ((r i : ℕ) : ℤ)) = 1 := by
    unfold binomProd
    dsimp only
    rw [← Fintype.prod_sum (fun (_ : Fin k) (r : Fin ℓ) => binomP1 ℓ ((r : ℕ) : ℤ))]
    have h1 : ∑ r : Fin ℓ, binomP1 ℓ ((r : ℕ) : ℤ) = 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
      have hcongr : ∑ r : Fin (m + 1), binomP1 (m + 1) ((r : ℕ) : ℤ) =
          ∑ r : Fin (m + 1), binomQ1 m (r : ℕ) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold binomP1 binomQ1
        split_ifs with h
        · rw [Int.toNat_natCast, Nat.add_sub_cancel]
        · have := r.isLt
          omega
      rw [hcongr]
      exact sum_binomQ1 m
    simp [h1]
  linarith

/-- Universal closed-form bound `diagPeakSum k ℓ ≤ 2 * Real.sqrt (k / ℓ)` for all `0 < k`
and `0 < ℓ` (no restriction on `k ≤ ℓ`). -/
public theorem diagPeakSum_le_two_sqrt {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    diagPeakSum k ℓ ≤ 2 * Real.sqrt ((k : ℝ) / (ℓ : ℝ)) := by
  by_cases hkl : k ≤ ℓ
  · have hsq := diagPeakSum_sq_le hk hℓ
    let a : ℝ := 1 + 1 / (ℓ : ℝ)
    let b : ℝ := 1 - 1 / (ℓ : ℝ)
    have ha_nn : 0 ≤ a := by dsimp [a]; positivity
    have hb_nn : 0 ≤ b := by
      dsimp [b]
      have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      have : 1 / (ℓ : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith
    have hb_le_a : b ≤ a := by
      dsimp [a, b]
      have : (0 : ℝ) ≤ 1 / (ℓ : ℝ) := by positivity
      linarith
    have hdiff : a ^ k - b ^ k ≤ (2 / (ℓ : ℝ)) * (k : ℝ) * a ^ (k - 1) := by
      have htel : a ^ k - b ^ k = (a - b) * ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
        rw [mul_comm]
        simpa [Nat.add_sub_cancel] using (geom_sum₂_mul a b (m + 1)).symm
      rw [htel]
      have hab : a - b = 2 / (ℓ : ℝ) := by dsimp [a, b]; ring
      rw [hab, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)
          ≤ ∑ _j ∈ Finset.range k, a ^ (k - 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjk : j ≤ k - 1 := by
              have := Finset.mem_range.mp hj
              omega
            calc
              a ^ j * b ^ (k - 1 - j)
                ≤ a ^ j * a ^ (k - 1 - j) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb_nn hb_le_a _) (pow_nonneg ha_nn j)
              _ = a ^ (j + (k - 1 - j)) := (pow_add a j (k - 1 - j)).symm
              _ = a ^ (k - 1) := by congr 1; omega
        _ = (k : ℝ) * a ^ (k - 1) := by simp
    have ha_pow : a ^ (k - 1) ≤ 4 := by
      have h1 : a ≤ Real.exp (1 / (ℓ : ℝ)) := by
        dsimp [a]
        linarith [Real.add_one_le_exp (1 / (ℓ : ℝ))]
      have h2 : a ^ (k - 1) ≤ Real.exp (((k - 1 : ℕ) : ℝ) * (1 / (ℓ : ℝ))) := by
        calc
          a ^ (k - 1) ≤ (Real.exp (1 / (ℓ : ℝ))) ^ (k - 1) := pow_le_pow_left₀ ha_nn h1 _
          _ = Real.exp (((k - 1 : ℕ) : ℝ) * (1 / (ℓ : ℝ))) := (Real.exp_natCast_mul _ _).symm
      have h3 : ((k - 1 : ℕ) : ℝ) * (1 / (ℓ : ℝ)) ≤ 1 := by
        have hklR : ((k - 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by
          exact_mod_cast (by omega : k - 1 ≤ ℓ)
        rw [mul_one_div]
        exact (div_le_one (by positivity)).mpr hklR
      have h4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      exact le_trans h2 (le_trans (Real.exp_le_exp.mpr h3) h4)
    have hbound_sq : (diagPeakSum k ℓ) ^ 2 ≤ 4 * ((k : ℝ) / (ℓ : ℝ)) := by
      have h1 : ((a ^ k - b ^ k) / 2) ≤ ((k : ℝ) / (ℓ : ℝ)) * a ^ (k - 1) := by
        have : (2 / (ℓ : ℝ)) * (k : ℝ) * a ^ (k - 1) / 2 = ((k : ℝ) / (ℓ : ℝ)) * a ^ (k - 1) := by
          ring
        linarith
      have h2 : ((k : ℝ) / (ℓ : ℝ)) * a ^ (k - 1) ≤ ((k : ℝ) / (ℓ : ℝ)) * 4 :=
        mul_le_mul_of_nonneg_left ha_pow (by positivity)
      have h3 : (diagPeakSum k ℓ) ^ 2 ≤ (a ^ k - b ^ k) / 2 := hsq
      linarith
    have hsqrt := Real.sqrt_le_sqrt hbound_sq
    rw [Real.sqrt_sq (diagPeakSum_nonneg k ℓ),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hsqrt
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h4] at hsqrt
  · have h1 : (1 : ℝ) ≤ (k : ℝ) / (ℓ : ℝ) := by
      have : (ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : ℓ ≤ k)
      exact (one_le_div (by positivity)).mpr this
    have h2 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) / (ℓ : ℝ)) := by
      simpa using Real.sqrt_le_sqrt h1
    linarith [diagPeakSum_le_one hk hℓ]

end BinomialDiagonalPeak

end Cslib.Combinatorics.UnimodalLayerCake
