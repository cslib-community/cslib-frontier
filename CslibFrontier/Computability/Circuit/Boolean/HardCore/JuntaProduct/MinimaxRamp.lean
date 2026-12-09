/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimax, weighted-quantile ramp, and threshold extraction for hard-core measures

Provides the game-theoretic and ramp-rounding infrastructure for
`CslibFrontier.Computability.Circuit.Boolean.HardCore.JuntaProduct`:

1. **Von Neumann minimax over compact polytopes** (`vonNeumann_minimax_polytope`): hyperplane
   separation (`geometric_hahn_banach_closed_compact`) over `J → ℝ` turns any dense-distribution
   lower bound on a bounded probability polytope into a single mixed strategy over `J`.
2. **Weighted-quantile ramp bound** (`weightedQuantile_rampPhi_lt`): sorts `Ω` by payoff `v`,
   constructs the `2 δ`-bounded greedy quantile distribution `q*`, and bounds `𝔼_μ[φ_{t*}(v)]` by
   `δ / conc` where `conc = t* / (t* - c) > 1`.
3. **Slope-match identity** (`rampPhi_slope_match`): relates the shrunk ramp `φ_{t₁}`
   (`t₁ = t* - c`) to `conc * φ_{t*}` via the clipped residual
   `|clip t* (H + r) - clip t₁ H| - c`.
4. **Discrete Fubini threshold extraction** (`exists_threshold_err_lt_of_rampPhi_lt`): extracts a
   deterministic threshold `θ ∈ (-t₁, t₁)` with `μ`-error strictly less than `δ`.

## Main definitions

* `Cslib.Circuits.Boolean.clip`: symmetric clipping to `[-t, t]`.
* `Cslib.Circuits.Boolean.rampPhi`: piecewise-linear ramp `min 1 (max 0 ((t - z) / (2 * t)))`.

## Main results

* `Cslib.Circuits.Boolean.vonNeumann_minimax_polytope`: minimax extraction over bounded
  probability polytopes.
* `Cslib.Circuits.Boolean.weightedQuantile_rampPhi_lt`: greedy weighted-quantile ramp bound.
* `Cslib.Circuits.Boolean.rampPhi_slope_match`: exact slope-match inequality between `φ_{t₁}` and
  `conc * φ_{t*}`.
* `Cslib.Circuits.Boolean.exists_threshold_err_lt_of_rampPhi_lt`: threshold extraction from a
  shrunk-ramp bound.
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Cslib.BitString
open scoped BigOperators

section Minimax

/-- Represent a continuous linear functional on `J → ℝ` as a finite sum against its basis
evaluations `L (Pi.single h 1)`. -/
private theorem strongDual_pi_apply {J : Type*} [Fintype J] [DecidableEq J]
    (L : StrongDual ℝ (J → ℝ)) (y : J → ℝ) :
    L y = ∑ h : J, L (Pi.single h 1) * y h := by
  have hy : y = ∑ h : J, y h • Pi.single h (1 : ℝ) := by
    ext h'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single h' (fun b _ hb => by simp [hb]) (fun h => absurd (mem_univ h') h)]
    simp
  conv_lhs => rw [hy]
  rw [map_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private theorem isCompact_boundedSimplex {Ω : Type*} [Fintype Ω] (u : Ω → ℝ) :
    IsCompact {q : Ω → ℝ | (∀ x, 0 ≤ q x ∧ q x ≤ u x) ∧ ∑ x, q x = 1} := by
  let K : Set (Ω → ℝ) := {q | (∀ x, 0 ≤ q x ∧ q x ≤ u x) ∧ ∑ x, q x = 1}
  let sumLin : (Ω → ℝ) →L[ℝ] ℝ :=
    ∑ x : Ω, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) x
  have hsum_eq : ∀ q : Ω → ℝ, sumLin q = ∑ x, q x := fun q => by
    simp only [sumLin, sum_apply, ContinuousLinearMap.proj_apply]
  have hK_eq : K = (⋂ x : Ω, {q : Ω → ℝ | 0 ≤ q x} ∩ {q : Ω → ℝ | q x ≤ u x}) ∩
      {q : Ω → ℝ | sumLin q = 1} := by
    ext q
    simp [K, Set.mem_iInter, hsum_eq]
  have hK_closed : IsClosed K := by
    rw [hK_eq]
    refine IsClosed.inter (isClosed_iInter fun x =>
      (isClosed_le continuous_const (continuous_apply x)).inter
        (isClosed_le (continuous_apply x) continuous_const)) ?_
    exact isClosed_eq sumLin.continuous continuous_const
  exact (isCompact_univ_pi fun x => isCompact_Icc (a := (0 : ℝ)) (b := u x)).of_isClosed_subset
    hK_closed fun q hq x _ => hq.1 x

private theorem convex_boundedSimplex {Ω : Type*} [Fintype Ω] (u : Ω → ℝ) :
    Convex ℝ {q : Ω → ℝ | (∀ x, 0 ≤ q x ∧ q x ≤ u x) ∧ ∑ x, q x = 1} := by
  rintro q₁ ⟨hq₁, hs₁⟩ q₂ ⟨hq₂, hs₂⟩ a b ha hb hab
  refine ⟨fun x => ⟨add_nonneg (mul_nonneg ha (hq₁ x).1) (mul_nonneg hb (hq₂ x).1), ?_⟩, ?_⟩
  · calc a * q₁ x + b * q₂ x ≤ a * u x + b * u x :=
          add_le_add (mul_le_mul_of_nonneg_left (hq₁ x).2 ha)
            (mul_le_mul_of_nonneg_left (hq₂ x).2 hb)
      _ = (a + b) * u x := by ring
      _ = u x := by rw [hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hs₁, hs₂,
      mul_one, hab]

/-- **Von Neumann minimax over a `u`-bounded probability polytope**: if against every probability
distribution `q` on `Ω` satisfying `0 ≤ q x ≤ u x` (`1 < ∑ x, u x`) some pure strategy `h : J`
achieves expected payoff strictly greater than `c`, then a single convex mixture `w` over `J`
achieves expected payoff strictly greater than `c` against every such `q`. -/
theorem vonNeumann_minimax_polytope {Ω J : Type*} [Fintype Ω] [Fintype J]
    {u : Ω → ℝ} (hu0 : ∀ x, 0 ≤ u x) (hu1 : 1 < ∑ x, u x) (v : J → Ω → ℝ) {c : ℝ}
    (hgame : ∀ q : Ω → ℝ, (∀ x, 0 ≤ q x ∧ q x ≤ u x) → ∑ x, q x = 1 →
      ∃ h : J, c < ∑ x, q x * v h x) :
    ∃ w : J → ℝ, (∀ h, 0 ≤ w h) ∧ (∑ h, w h = 1) ∧
      ∀ q : Ω → ℝ, (∀ x, 0 ≤ q x ∧ q x ≤ u x) → ∑ x, q x = 1 →
        c < ∑ h, w h * ∑ x, q x * v h x := by
  classical
  let K : Set (Ω → ℝ) := {q | (∀ x, 0 ≤ q x ∧ q x ≤ u x) ∧ ∑ x, q x = 1}
  let N : Set (J → ℝ) := {y | ∀ h, y h ≤ 0}
  let T : (Ω → ℝ) →L[ℝ] (J → ℝ) :=
    ContinuousLinearMap.pi fun h =>
      ∑ x : Ω, (v h x - c) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) x
  have hT_apply (q : Ω → ℝ) (h : J) : T q h = ∑ x, q x * (v h x - c) := by
    simp only [T, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact sum_congr rfl fun x _ => mul_comm _ _
  have hK_ne : K.Nonempty := by
    refine ⟨fun x => u x / ∑ y, u y, fun x => ⟨div_nonneg (hu0 x) (by linarith), ?_⟩, ?_⟩
    · exact div_le_self (hu0 x) hu1.le
    · rw [← sum_div, div_self (by linarith)]
  have hN_conv : Convex ℝ N := fun y₁ hy₁ y₂ hy₂ a b ha hb _ h => by
    have h1 : a * y₁ h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (hy₁ h)
    have h2 : b * y₂ h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (hy₂ h)
    change a * y₁ h + b * y₂ h ≤ 0
    linarith
  have hN_closed : IsClosed N := by
    have hN_eq : N = ⋂ h : J, {y : J → ℝ | y h ≤ 0} := by ext y; simp [N]
    rw [hN_eq]
    exact isClosed_iInter fun h => isClosed_le (continuous_apply h) continuous_const
  have hdisj : Disjoint N (T '' K) := Set.disjoint_left.mpr fun y hyN ⟨q, hqK, hq_eq⟩ => by
    obtain ⟨h, hh⟩ := hgame q hqK.1 hqK.2
    have hle : T q h ≤ 0 := hq_eq ▸ hyN h
    rw [hT_apply] at hle
    have hexp : ∑ x, q x * (v h x - c) = (∑ x, q x * v h x) - c := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hqK.2, one_mul]
    linarith
  obtain ⟨L, a, b, hNa, hab, hTb⟩ := geometric_hahn_banach_closed_compact hN_conv hN_closed
    ((convex_boundedSimplex u).linear_image T.toLinearMap)
    ((isCompact_boundedSimplex u).image T.continuous) hdisj
  have ha0 : 0 < a := by simpa using hNa 0 (fun _ => le_rfl)
  have hL_nonneg (h : J) : 0 ≤ L (Pi.single h 1) := by
    by_contra! hneg
    obtain ⟨n, hn⟩ := exists_nat_gt (a / (-L (Pi.single h 1)))
    have hmem : (-(n : ℝ)) • Pi.single h (1 : ℝ) ∈ N := fun h' => by
      by_cases hh : h' = h
      · subst hh; simp
      · simp [hh]
    have hlt := hNa _ hmem
    rw [map_smul, smul_eq_mul] at hlt
    rw [div_lt_iff₀ (neg_pos.mpr hneg)] at hn
    nlinarith
  obtain ⟨q₀, hq₀⟩ := hK_ne
  have hL_pos : 0 < ∑ h : J, L (Pi.single h 1) := by
    by_contra! hle
    have hzero : ∀ h, L (Pi.single h 1) = 0 := fun h => le_antisymm
      ((single_le_sum (fun h' _ => hL_nonneg h') (mem_univ h)).trans hle) (hL_nonneg h)
    have hLq₀ := hTb (T q₀) ⟨q₀, hq₀, rfl⟩
    rw [strongDual_pi_apply] at hLq₀
    simp only [hzero, zero_mul, sum_const_zero] at hLq₀
    linarith
  refine ⟨fun h => L (Pi.single h 1) / ∑ h', L (Pi.single h' 1),
    fun h => div_nonneg (hL_nonneg h) hL_pos.le,
    by rw [← sum_div, div_self hL_pos.ne'], fun q hq1 hq2 => ?_⟩
  have hLq := hTb (T q) ⟨q, ⟨hq1, hq2⟩, rfl⟩
  rw [strongDual_pi_apply] at hLq
  have hsum_eq : ∑ h, (L (Pi.single h 1) / ∑ h', L (Pi.single h' 1)) * ∑ x, q x * v h x =
      (∑ h, L (Pi.single h 1) * T q h) / ∑ h', L (Pi.single h' 1) + c := by
    have h1 : ∀ h, L (Pi.single h 1) * T q h =
        L (Pi.single h 1) * (∑ x, q x * v h x) - c * L (Pi.single h 1) := fun h => by
      rw [hT_apply]
      have hx : ∑ x, q x * (v h x - c) = (∑ x, q x * v h x) - c := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq2, one_mul]
      rw [hx]
      ring
    simp_rw [h1, sum_sub_distrib, ← mul_sum, div_mul_eq_mul_div, ← sum_div, sub_div,
      mul_div_cancel_right₀ _ hL_pos.ne']
    ring
  rw [hsum_eq]
  have hpos_div : 0 < (∑ h, L (Pi.single h 1) * T q h) / ∑ h', L (Pi.single h' 1) :=
    div_pos (by linarith) hL_pos
  linarith

end Minimax

section ClipAndRamp

/-- Symmetric clipping `clip t z = min t (max (-t) z)` to `[-t, t]`. -/
@[expose] noncomputable def clip (t z : ℝ) : ℝ :=
  min t (max (-t) z)

/-- Piecewise-linear ramp `rampPhi t z = min 1 (max 0 ((t - z) / (2 * t)))`. -/
@[expose] noncomputable def rampPhi (t z : ℝ) : ℝ :=
  min 1 (max 0 ((t - z) / (2 * t)))

theorem clip_neg {t : ℝ} (ht : 0 ≤ t) (z : ℝ) : clip t (-z) = -clip t z := by
  dsimp only [clip]
  rcases le_total z (-t) with h1 | h1 <;> rcases le_total t z with h2 | h2 <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith

theorem clip_eq_self_of_abs_le {t z : ℝ} (hz : |z| ≤ t) : clip t z = z := by
  rw [abs_le] at hz
  dsimp only [clip]
  rw [max_eq_right hz.1, min_eq_right hz.2]

theorem abs_clip_sub_clip_le {t x y : ℝ} : |clip t x - clip t y| ≤ |x - y| := by
  dsimp only [clip]
  rw [abs_le]
  rcases le_total (-t) x with hx1 | hx1 <;> rcases le_total x t with hx2 | hx2 <;>
    rcases le_total (-t) y with hy1 | hy1 <;> rcases le_total y t with hy2 | hy2 <;>
    simp only [max_def, min_def] <;> split_ifs <;>
    exact ⟨by cases abs_cases (x - y) <;> linarith, by cases abs_cases (x - y) <;> linarith⟩

private theorem rampPhi_eq_half_sub_clip {t z : ℝ} (ht : 0 < t) :
    rampPhi t z = 1 / 2 - clip t z / (2 * t) := by
  dsimp only [rampPhi, clip]
  rcases le_total z (-t) with h1 | h1
  · have hmax : max (-t) z = -t := max_eq_left h1
    have hmin : min t (-t) = -t := min_eq_right (by linarith)
    have h1ge : 1 ≤ (t - z) / (2 * t) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h0le : 0 ≤ (t - z) / (2 * t) := by linarith
    rw [max_eq_right h0le, min_eq_left h1ge, hmax, hmin]
    field_simp
    ring
  · rcases le_total z t with h2 | h2
    · have hmax : max (-t) z = z := max_eq_right h1
      have hmin : min t z = z := min_eq_right h2
      have h0le : 0 ≤ (t - z) / (2 * t) := div_nonneg (by linarith) (by positivity)
      have hle1 : (t - z) / (2 * t) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      rw [max_eq_right h0le, min_eq_right hle1, hmax, hmin]
      field_simp
    · have hmin1 : min t (max (-t) z) = t := min_eq_left (le_max_of_le_right h2)
      have hle0 : (t - z) / (2 * t) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      rw [max_eq_left hle0, min_eq_right zero_le_one, hmin1]
      field_simp
      norm_num

private theorem rampPhi_le_div {t z : ℝ} (ht : 0 < t) (hz : z ≤ t) :
    rampPhi t z ≤ (t - z) / (2 * t) := by
  dsimp only [rampPhi]
  have h0 : 0 ≤ (t - z) / (2 * t) := div_nonneg (by linarith) (by positivity)
  rw [max_eq_right h0]
  exact min_le_right _ _

private theorem rampPhi_eq_zero_of_le {t z : ℝ} (ht : 0 < t) (hz : t ≤ z) : rampPhi t z = 0 := by
  dsimp only [rampPhi]
  have hle : (t - z) / (2 * t) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [max_eq_left hle, min_eq_right zero_le_one]

/-- **Slope-match inequality**: for `0 < t₁`, `0 < c`, `t* = t₁ + c`, `conc = t* / t₁`, and any
`b : Bool`, `H, r : ℝ`,
`φ_{t₁}(signVal b * H) - conc * φ_{t*}(signVal b * (H + r)) ≤
(|clip t* (H + r) - clip t₁ H| - c) / (2 * t₁)`. -/
theorem rampPhi_slope_match {t₁ c : ℝ} (ht₁ : 0 < t₁) (hc : 0 < c) (b : Bool) (H r : ℝ) :
    let tStar := t₁ + c
    let conc := tStar / t₁
    rampPhi t₁ (signVal b * H) - conc * rampPhi tStar (signVal b * (H + r)) ≤
      (|clip tStar (H + r) - clip t₁ H| - c) / (2 * t₁) := by
  intro tStar conc
  have htStar : 0 < tStar := by linarith
  rw [rampPhi_eq_half_sub_clip ht₁, rampPhi_eq_half_sub_clip htStar]
  have hclip_sign : ∀ {t : ℝ}, 0 ≤ t → ∀ u : ℝ, clip t (signVal b * u) = signVal b * clip t u :=
    fun ht u => by cases b <;> simp [clip_neg ht]
  rw [hclip_sign ht₁.le H, hclip_sign htStar.le (H + r)]
  have hid :
      (1 / 2 - signVal b * clip t₁ H / (2 * t₁)) -
          conc * (1 / 2 - signVal b * clip tStar (H + r) / (2 * tStar)) =
        (-c + signVal b * (clip tStar (H + r) - clip t₁ H)) / (2 * t₁) := by
    dsimp only [conc, tStar]
    field_simp [ht₁.ne', htStar.ne']
    ring
  rw [hid]
  have hsign := signVal_mul_le_abs b (clip tStar (H + r) - clip t₁ H)
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end ClipAndRamp

section QuantileAndThreshold

/-- Construct the greedy prefix quantile distribution `r` in the `u`-box `0 ≤ r i ≤ u i`
reaching total mass `1` at `idxStar`. -/
private theorem exists_greedy_quantile_prefix {N : ℕ} {u : Fin N → ℝ} (hu0 : ∀ i, 0 ≤ u i)
    (hu1 : 1 < ∑ i : Fin N, u i) :
    ∃ (idxStar : Fin N) (r : Fin N → ℝ),
      (∀ i, 0 ≤ r i ∧ r i ≤ u i) ∧ (∑ i, r i = 1) ∧
      (∀ i : Fin N, i.val < idxStar.val → r i = u i) ∧
      (∀ i : Fin N, idxStar.val < i.val → r i = 0) := by
  have hN_pos : 0 < N := by
    by_contra! h0
    have hN0 : N = 0 := by omega
    subst hN0
    linarith [Fin.sum_univ_zero u]
  let P (m : ℕ) : Prop := 1 ≤ ∑ i : Fin N, if i.val < m then u i else 0
  have hPN : P N := by
    have heq : (∑ i : Fin N, if i.val < N then u i else 0) = ∑ i : Fin N, u i :=
      sum_congr rfl fun i _ => ite_eq_left_iff.mpr fun h => absurd i.isLt h
    change 1 ≤ ∑ i : Fin N, if i.val < N then u i else 0
    rw [heq]
    exact hu1.le
  classical
  let m1 : ℕ := Nat.find (⟨N, hPN⟩ : ∃ m, P m)
  have hm1_spec : P m1 := Nat.find_spec (⟨N, hPN⟩ : ∃ m, P m)
  have hm1_le : m1 ≤ N := Nat.find_min' _ hPN
  have hm1_pos : 0 < m1 := by
    by_contra! h0
    have hm1' := hm1_spec
    simp only [P, show m1 = 0 by omega, not_lt_zero, ↓reduceIte, sum_const_zero] at hm1'
    linarith
  let mStar : ℕ := m1 - 1
  have hmStar_lt : mStar < N := by omega
  have hS_lt : (∑ i : Fin N, if i.val < mStar then u i else 0) < 1 :=
    not_le.mp (Nat.find_min _ (by omega : mStar < m1))
  let idxStar : Fin N := ⟨mStar, hmStar_lt⟩
  let S_lt : ℝ := ∑ i : Fin N, if i.val < mStar then u i else 0
  have hS_ge : 1 ≤ S_lt + u idxStar := by
    have hterm (i : Fin N) :
        (if i.val < m1 then u i else 0) =
          (if i.val < mStar then u i else 0) + (if i = idxStar then u idxStar else 0) := by
      by_cases h1 : i.val < mStar
      · have hne : i ≠ idxStar := fun h => by
          have := congrArg Fin.val h
          dsimp only [idxStar] at this
          omega
        simp [h1, show i.val < m1 by omega, hne]
      · by_cases h2 : i = idxStar
        · subst h2; simp [h1, show idxStar.val < m1 by dsimp only [idxStar]; omega]
        · have hgt : m1 ≤ i.val := by
            have hval : i.val ≠ mStar := fun hv => h2 (Fin.ext hv)
            omega
          simp [h1, h2, show ¬ i.val < m1 by omega]
    have hsplit : ∑ i : Fin N, (if i.val < m1 then u i else 0) = S_lt + u idxStar := by
      simp_rw [hterm, sum_add_distrib]
      simp only [sum_ite_eq', mem_univ, ↓reduceIte]
      rfl
    linarith [hm1_spec]
  let r : Fin N → ℝ := fun i =>
    if i.val < mStar then u i else if i = idxStar then 1 - S_lt else 0
  have hr_sum : ∑ i : Fin N, r i = 1 := by
    have hterm (i : Fin N) :
        r i = (if i.val < mStar then u i else 0) + (if i = idxStar then 1 - S_lt else 0) := by
      dsimp only [r]
      by_cases h1 : i.val < mStar
      · have hne : i ≠ idxStar := fun h => by
          have := congrArg Fin.val h
          dsimp only [idxStar] at this
          omega
        simp [h1, hne]
      · split_ifs <;> simp
    simp_rw [hterm, sum_add_distrib]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    change S_lt + (1 - S_lt) = 1
    ring
  refine ⟨idxStar, r, fun i => ?_, hr_sum, fun i hi => ?_, fun i hi => ?_⟩
  · dsimp only [r]
    split_ifs with h1 h2
    · exact ⟨hu0 i, le_rfl⟩
    · subst h2; exact ⟨by linarith, by linarith⟩
    · exact ⟨le_rfl, hu0 i⟩
  · exact ite_eq_left_iff.mpr fun h => absurd hi h
  · have h1 : ¬ i.val < mStar := by dsimp only [idxStar] at hi; omega
    have h2 : i ≠ idxStar := fun h => by subst h; omega
    simp [r, h1, h2]

/-- **Step 1 (Weighted quantile & ramp bound)**: given a finite distribution `μ` on `Ω`,
`0 < δ < 1 / 2`, `0 < c`, and `v : Ω → ℝ` beating `c` in expectation against every `2 δ`-bounded
distribution `q ∈ K_{2δ}(μ)`, the greedy quantile threshold `t*` satisfies `c < t*` and
`∑ x, μ x * rampPhi t* (v x) < δ / (t* / (t* - c))`. -/
theorem weightedQuantile_rampPhi_lt {Ω : Type*} [Fintype Ω] {μ v : Ω → ℝ}
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) {δ c : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hc : 0 < c)
    (hmin : ∀ q : Ω → ℝ, (∀ x, 0 ≤ q x ∧ q x ≤ μ x / (2 * δ)) → ∑ x, q x = 1 →
      c < ∑ x, q x * v x) :
    ∃ tStar : ℝ, c < tStar ∧
      ∑ x, μ x * rampPhi tStar (v x) < δ / (tStar / (tStar - c)) := by
  let N : ℕ := Fintype.card Ω
  let e : Fin N ≃ Ω := (Fintype.equivFin Ω).symm
  let σ : Equiv.Perm (Fin N) := Tuple.sort fun i => v (e i)
  let xs : Fin N ≃ Ω := σ.trans e
  have hmono : Monotone fun i => v (xs i) := Tuple.monotone_sort fun i => v (e i)
  let u : Fin N → ℝ := fun i => μ (xs i) / (2 * δ)
  have hu0 : ∀ i, 0 ≤ u i := fun i => div_nonneg (hμ0 _) (by positivity)
  have hu_gt : 1 < ∑ i : Fin N, u i := by
    have hus : ∑ i : Fin N, u i = 1 / (2 * δ) := by
      simp only [u, ← sum_div]
      rw [Equiv.sum_comp xs μ, hμ1]
    rw [hus, one_lt_div (by positivity)]
    linarith
  obtain ⟨idxStar, r, hr_bounds, hr_sum, hr_lt, hr_gt⟩ := exists_greedy_quantile_prefix hu0 hu_gt
  let qStar : Ω → ℝ := fun x => r (xs.symm x)
  have hqStar_bounds (x : Ω) : 0 ≤ qStar x ∧ qStar x ≤ μ x / (2 * δ) := by
    have h2 := hr_bounds (xs.symm x)
    dsimp only [u] at h2
    rw [xs.apply_symm_apply] at h2
    exact h2
  have hqStar_sum : ∑ x, qStar x = 1 := by
    rw [← Equiv.sum_comp xs]
    simpa only [qStar, Equiv.symm_apply_apply] using hr_sum
  have hpayoff_idx : c < ∑ i : Fin N, r i * v (xs i) := by
    have hpayoff := hmin qStar hqStar_bounds hqStar_sum
    rw [← Equiv.sum_comp xs fun x => qStar x * v x] at hpayoff
    simpa only [qStar, Equiv.symm_apply_apply] using hpayoff
  let tStar : ℝ := v (xs idxStar)
  have hpayoff_le : ∑ i : Fin N, r i * v (xs i) ≤ tStar := by
    calc ∑ i : Fin N, r i * v (xs i)
        ≤ ∑ i : Fin N, r i * tStar := by
            refine sum_le_sum fun i _ => ?_
            by_cases hi : i.val ≤ idxStar.val
            · exact mul_le_mul_of_nonneg_left (hmono hi) (hr_bounds i).1
            · simp [hr_gt i (not_le.mp hi)]
      _ = tStar := by rw [← sum_mul, hr_sum, one_mul]
  have htStar_gt : c < tStar := hpayoff_idx.trans_le hpayoff_le
  have htStar_pos : 0 < tStar := hc.trans htStar_gt
  have hterm_le (i : Fin N) :
      μ (xs i) * rampPhi tStar (v (xs i)) ≤ 2 * δ * r i * ((tStar - v (xs i)) / (2 * tStar)) := by
    by_cases h1 : i.val < idxStar.val
    · have hμ_eq : μ (xs i) = 2 * δ * r i := by
        rw [hr_lt i h1]
        dsimp only [u]
        field_simp [hδ0.ne']
      rw [hμ_eq]
      exact mul_le_mul_of_nonneg_left (rampPhi_le_div htStar_pos (hmono h1.le))
        (mul_nonneg (mul_nonneg zero_le_two hδ0.le) (hr_bounds i).1)
    · by_cases h2 : i = idxStar
      · rw [h2, show v (xs idxStar) = tStar from rfl, rampPhi_eq_zero_of_le htStar_pos le_rfl]
        simp [sub_self]
      · have hle : idxStar.val < i.val := lt_of_le_of_ne (not_lt.mp h1) (Fin.val_ne_iff.mpr h2).symm
        rw [rampPhi_eq_zero_of_le htStar_pos (hmono hle.le), hr_gt i hle]
        simp
  have hsum_ramp : ∑ x, μ x * rampPhi tStar (v x) ≤
      δ * (1 - (∑ i : Fin N, r i * v (xs i)) / tStar) := by
    calc ∑ x, μ x * rampPhi tStar (v x)
        = ∑ i : Fin N, μ (xs i) * rampPhi tStar (v (xs i)) := (Equiv.sum_comp xs _).symm
      _ ≤ ∑ i : Fin N, 2 * δ * r i * ((tStar - v (xs i)) / (2 * tStar)) :=
          sum_le_sum fun i _ => hterm_le i
      _ = δ * (1 - (∑ i : Fin N, r i * v (xs i)) / tStar) := by
          have heq (i : Fin N) :
              2 * δ * r i * ((tStar - v (xs i)) / (2 * tStar)) =
                δ * (r i - r i * v (xs i) / tStar) := by
            field_simp [htStar_pos.ne']
          simp_rw [heq, ← mul_sum, sum_sub_distrib, hr_sum, ← sum_div]
  have hlt : δ * (1 - (∑ i : Fin N, r i * v (xs i)) / tStar) < δ / (tStar / (tStar - c)) := by
    have hdiv_gt : c / tStar < (∑ i : Fin N, r i * v (xs i)) / tStar :=
      div_lt_div_of_pos_right hpayoff_idx htStar_pos
    have hrw : δ / (tStar / (tStar - c)) = δ * (1 - c / tStar) := by
      have hne : tStar - c ≠ 0 := by linarith
      field_simp [htStar_pos.ne', hne]
    rw [hrw]
    exact mul_lt_mul_of_pos_left (by linarith) hδ0
  exact ⟨tStar, htStar_gt, hsum_ramp.trans_lt hlt⟩

/-- Base case of `exists_discrete_threshold_weights` when `F` has no points strictly inside
`(a, b)`. -/
private theorem discrete_threshold_weights_empty (F : Finset ℝ) {a b : ℝ} (hab : a < b)
    (hempty : F.filter (fun z => a < z ∧ z < b) = ∅) :
    ∃ (m : ℕ) (θ w : Fin m → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      (∀ j, θ j ∈ Set.Ioo a b) ∧ (∀ j, θ j ∉ F) ∧
      ∀ z ∈ F,
        (∑ j with z < θ j, w j = min 1 (max 0 ((b - z) / (b - a)))) ∧
        (∑ j with θ j ≤ z, w j = min 1 (max 0 ((z - a) / (b - a)))) := by
  refine ⟨1, fun _ => (a + b) / 2, fun _ => 1, fun _ => zero_le_one, by simp,
    fun _ => ⟨by linarith, by linarith⟩, fun _ hz => ?_, fun z hz => ?_⟩
  · have hmem : (a + b) / 2 ∈ F.filter (fun z => a < z ∧ z < b) :=
      mem_filter.mpr ⟨hz, by linarith, by linarith⟩
    rw [hempty] at hmem
    exact absurd hmem (notMem_empty _)
  · have hnot : ¬ (a < z ∧ z < b) := fun h => by
      have hmem : z ∈ F.filter (fun z => a < z ∧ z < b) := mem_filter.mpr ⟨hz, h⟩
      rw [hempty] at hmem
      exact absurd hmem (notMem_empty _)
    rcases le_or_gt b z with hbz | hbz
    · have hθz : (a + b) / 2 ≤ z := by linarith
      have h1 : (b - z) / (b - a) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have h2 : 1 ≤ (z - a) / (b - a) := by rw [le_div_iff₀ (by linarith)]; linarith
      constructor
      · rw [sum_filter, Fin.sum_univ_one,
          ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hθz)),
          max_eq_left h1, min_eq_right zero_le_one]
      · rw [sum_filter, Fin.sum_univ_one, ite_eq_left_iff.mpr (fun h => absurd hθz h),
          max_eq_right (by linarith), min_eq_left h2]
    · have hza : z ≤ a := by
        by_contra! haz
        exact hnot ⟨haz, hbz⟩
      have hzθ : z < (a + b) / 2 := by linarith
      have h1 : 1 ≤ (b - z) / (b - a) := by rw [le_div_iff₀ (by linarith)]; linarith
      have h2 : (z - a) / (b - a) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      constructor
      · rw [sum_filter, Fin.sum_univ_one, ite_eq_left_iff.mpr (fun h => absurd hzθ h),
          max_eq_right (by linarith), min_eq_left h1]
      · rw [sum_filter, Fin.sum_univ_one,
          ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hzθ)),
          max_eq_left h2, min_eq_right zero_le_one]

private theorem scale_ramp_piece {a b c num : ℝ} (hac : a < c) (hcb : c < b) :
    (b - c) / (b - a) * min 1 (max 0 (num / (b - c))) =
      min ((b - c) / (b - a)) (max 0 (num / (b - a))) := by
  have hab : a < b := hac.trans hcb
  have hpos : 0 < (b - c) / (b - a) := div_pos (by linarith) (by linarith)
  rw [mul_min_of_nonneg _ _ hpos.le, mul_one, mul_max_of_nonneg _ _ hpos.le, mul_zero]
  congr 1; congr 1
  field_simp [show b - a ≠ 0 by linarith, show b - c ≠ 0 by linarith]

private theorem ramp_right_tail_eq {a b c z : ℝ} (hac : a < c) (hcb : c < b) (hcz : c ≤ z) :
    (b - c) / (b - a) * min 1 (max 0 ((b - z) / (b - c))) =
      min 1 (max 0 ((b - z) / (b - a))) := by
  rw [scale_ramp_piece hac hcb]
  have hle_bc : max 0 ((b - z) / (b - a)) ≤ (b - c) / (b - a) :=
    max_le (div_nonneg (by linarith) (by linarith))
      (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hbc_le1 : (b - c) / (b - a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  rw [min_eq_right hle_bc, min_eq_right (hle_bc.trans hbc_le1)]

private theorem ramp_left_tail_eq {a b c z : ℝ} (hac : a < c) (hcb : c < b) (hcz : c ≤ z) :
    (c - a) / (b - a) + (b - c) / (b - a) * min 1 (max 0 ((z - c) / (b - c))) =
      min 1 (max 0 ((z - a) / (b - a))) := by
  rw [scale_ramp_piece hac hcb]
  have hzc_nonneg : 0 ≤ (z - c) / (b - a) := div_nonneg (by linarith) (by linarith)
  have hza_nonneg : 0 ≤ (z - a) / (b - a) := div_nonneg (by linarith) (by linarith)
  rw [max_eq_right hzc_nonneg, max_eq_right hza_nonneg]
  rcases le_or_gt b z with hbz | hbz
  · have h1 : (b - c) / (b - a) ≤ (z - c) / (b - a) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h2 : 1 ≤ (z - a) / (b - a) := by rw [le_div_iff₀ (by linarith)]; linarith
    rw [min_eq_left h1, min_eq_left h2]
    field_simp [show b - a ≠ 0 by linarith]
    ring
  · have h1 : (z - c) / (b - a) ≤ (b - c) / (b - a) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h2 : (z - a) / (b - a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    rw [min_eq_right h1, min_eq_right h2]
    field_simp [show b - a ≠ 0 by linarith]
    ring

/-- Partition `(a, b)` around a finite set `F` to build a discrete distribution of thresholds
avoiding `F` whose CDF matches the linear ramp on `F`. -/
private theorem exists_discrete_threshold_weights :
    ∀ (k : ℕ) (F : Finset ℝ) {a b : ℝ},
      (F.filter fun z => a < z ∧ z < b).card ≤ k → a < b →
      ∃ (m : ℕ) (θ w : Fin m → ℝ),
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
        (∀ j, θ j ∈ Set.Ioo a b) ∧ (∀ j, θ j ∉ F) ∧
        ∀ z ∈ F,
          (∑ j with z < θ j, w j = min 1 (max 0 ((b - z) / (b - a)))) ∧
          (∑ j with θ j ≤ z, w j = min 1 (max 0 ((z - a) / (b - a)))) := by
  intro k
  induction k with
  | zero =>
    intro F a b hcard hab
    exact discrete_threshold_weights_empty F hab (card_eq_zero.mp (by omega))
  | succ k ih =>
    intro F a b hcard hab
    let S := F.filter fun z => a < z ∧ z < b
    by_cases hS : S = ∅
    · exact discrete_threshold_weights_empty F hab hS
    · have hS_ne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hS
      let c : ℝ := S.min' hS_ne
      have hc_mem : c ∈ S := min'_mem S hS_ne
      have hac : a < c := (mem_filter.mp hc_mem).2.1
      have hcb : c < b := (mem_filter.mp hc_mem).2.2
      have hsub_card : (F.filter fun z => c < z ∧ z < b).card ≤ k := by
        have hss : F.filter (fun z => c < z ∧ z < b) ⊆ S.erase c := fun z hz => by
          rw [mem_filter] at hz
          exact mem_erase.mpr ⟨hz.2.1.ne', mem_filter.mpr ⟨hz.1, hac.trans hz.2.1, hz.2.2⟩⟩
        have hle := card_le_card hss
        rw [card_erase_of_mem hc_mem] at hle
        have hS_card : S.card ≤ k + 1 := hcard
        omega
      obtain ⟨m', θ', w', hw'0, hw'1, hθ'_mem, hθ'_not, hCDF'⟩ := ih F hsub_card hcb
      let α : ℝ := (c - a) / (b - a)
      have hα0 : 0 < α := div_pos (by linarith) (by linarith)
      have hα1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have h1α : 1 - α = (b - c) / (b - a) := by
        dsimp only [α]; field_simp [show b - a ≠ 0 by linarith]; ring
      let θ : Fin (m' + 1) → ℝ := Fin.cons ((a + c) / 2) θ'
      let w : Fin (m' + 1) → ℝ := Fin.cons α (fun j => (1 - α) * w' j)
      have hw0 : ∀ j, 0 ≤ w j :=
        Fin.cases hα0.le (fun i => mul_nonneg (by linarith) (hw'0 i))
      have hw1 : ∑ j, w j = 1 := by
        simp only [w, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← mul_sum, hw'1]
        ring
      have hθ_mem : ∀ j, θ j ∈ Set.Ioo a b :=
        Fin.cases (by dsimp only [θ]; rw [Fin.cons_zero]; exact ⟨by linarith, by linarith⟩)
          (fun i => by
            dsimp only [θ]; rw [Fin.cons_succ]
            exact ⟨hac.trans (hθ'_mem i).1, (hθ'_mem i).2⟩)
      have hθ_not : ∀ j, θ j ∉ F := Fin.cases (fun hz => by
        change (a + c) / 2 ∈ F at hz
        have hle : c ≤ (a + c) / 2 :=
          min'_le S ((a + c) / 2) (mem_filter.mpr ⟨hz, by linarith, by linarith⟩)
        linarith) hθ'_not
      refine ⟨m' + 1, θ, w, hw0, hw1, hθ_mem, hθ_not, fun z hz => ?_⟩
      · have hsplit_sum (P : ℝ → Prop) [DecidablePred P] :
            ∑ j with P (θ j), w j =
              (if P ((a + c) / 2) then α else 0) + (1 - α) * ∑ j with P (θ' j), w' j := by
          simp only [sum_filter, Fin.sum_univ_succ, θ, w, Fin.cons_zero, Fin.cons_succ]
          congr 1; rw [mul_sum]
          exact sum_congr rfl fun j _ => by split_ifs <;> ring
        have hzc : z ≤ a ∨ c ≤ z := by
          by_contra! hnot
          exact (min'_le S z (mem_filter.mpr ⟨hz, hnot.1, hnot.2.trans hcb⟩)).not_gt hnot.2
        rcases hzc with hza | hcz
        · have hzθ0 : z < (a + c) / 2 := by linarith
          have hzθ' : ∀ j, z < θ' j := fun j => hza.trans_lt (hac.trans (hθ'_mem j).1)
          have h1 : 1 ≤ (b - z) / (b - a) := by rw [le_div_iff₀ (by linarith)]; linarith
          have h2 : (z - a) / (b - a) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
          refine ⟨?_, ?_⟩
          · rw [hsplit_sum (z < ·), ite_eq_left_iff.mpr (fun h => absurd hzθ0 h),
              show (univ.filter fun j => z < θ' j) = univ from
                eq_univ_iff_forall.2 fun j => mem_filter.mpr ⟨mem_univ _, hzθ' j⟩,
              hw'1, mul_one, add_sub_cancel, max_eq_right (by linarith), min_eq_left h1]
          · rw [hsplit_sum (· ≤ z), ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hzθ0)),
              show (univ.filter fun j => θ' j ≤ z) = ∅ from
                eq_empty_iff_forall_notMem.2 fun j hj => not_le.mpr (hzθ' j) (mem_filter.mp hj).2,
              sum_empty, mul_zero, add_zero, max_eq_left h2, min_eq_right zero_le_one]
        · have hθ0z : (a + c) / 2 ≤ z := by linarith
          obtain ⟨hCDF1, hCDF2⟩ := hCDF' z hz
          refine ⟨?_, ?_⟩
          · rw [hsplit_sum (z < ·), ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hθ0z)),
              zero_add, hCDF1, h1α]
            exact ramp_right_tail_eq hac hcb hcz
          · rw [hsplit_sum (· ≤ z), ite_eq_left_iff.mpr (fun h => absurd hθ0z h), hCDF2, h1α]
            exact ramp_left_tail_eq hac hcb hcz

/-- **Step 4 (Discrete Fubini threshold extraction)**: if a finite distribution `μ` and a target
function `f : Ω → Bool` satisfy `∑ x, μ x * rampPhi t₁ (signVal (f x) * Q x) < δ` for some
`0 < t₁`, then there exists a threshold `θ ∈ (-t₁, t₁)` avoiding `Set.range Q` such that
`∑ x with decide (Q x < θ) ≠ f x, μ x < δ`. -/
theorem exists_threshold_err_lt_of_rampPhi_lt {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    {f : Ω → Bool} {Q : Ω → ℝ} {t₁ δ : ℝ} (ht₁ : 0 < t₁)
    (hramp : ∑ x, μ x * rampPhi t₁ (signVal (f x) * Q x) < δ) :
    ∃ θ ∈ Set.Ioo (-t₁) t₁, θ ∉ Set.range Q ∧
      ∑ x with decide (Q x < θ) ≠ f x, μ x < δ := by
  classical
  let F : Finset ℝ := univ.image Q
  obtain ⟨m, θ, w, hw0, hw1, hθ_mem, hθ_not, hCDF⟩ :=
    exists_discrete_threshold_weights (F.filter fun z => -t₁ < z ∧ z < t₁).card F le_rfl
      (by linarith : -t₁ < t₁)
  have hramp_eq (x : Ω) :
      rampPhi t₁ (signVal (f x) * Q x) =
        ∑ j : Fin m, w j * if decide (Q x < θ j) ≠ f x then 1 else 0 := by
    obtain ⟨hCDF1, hCDF2⟩ := hCDF (Q x) (mem_image_of_mem Q (mem_univ x))
    cases hfx : f x
    · simp only [signVal_false, one_mul, ne_eq, Bool.not_eq_false, decide_eq_true_eq]
      have hid :
          (∑ j : Fin m, w j * if Q x < θ j then (1 : ℝ) else 0) = ∑ j with Q x < θ j, w j := by
        rw [sum_filter]
        exact sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hid, hCDF1]
      dsimp only [rampPhi]
      rw [show (t₁ - Q x) / (2 * t₁) = (t₁ - Q x) / (t₁ - -t₁) by ring]
    · simp only [signVal_true, neg_one_mul, ne_eq, Bool.not_eq_true, decide_eq_false_iff_not,
        not_lt]
      have hid :
          (∑ j : Fin m, w j * if θ j ≤ Q x then (1 : ℝ) else 0) = ∑ j with θ j ≤ Q x, w j := by
        rw [sum_filter]
        exact sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hid, hCDF2]
      dsimp only [rampPhi]
      rw [show (t₁ - -Q x) / (2 * t₁) = (Q x - -t₁) / (t₁ - -t₁) by ring]
  have havg :
      ∑ j : Fin m, w j * (∑ x with decide (Q x < θ j) ≠ f x, μ x) =
        ∑ x, μ x * rampPhi t₁ (signVal (f x) * Q x) := by
    calc ∑ j : Fin m, w j * (∑ x with decide (Q x < θ j) ≠ f x, μ x)
        = ∑ j : Fin m, ∑ x, μ x * (w j * if decide (Q x < θ j) ≠ f x then 1 else 0) := by
          refine sum_congr rfl fun j _ => ?_
          rw [sum_filter, mul_sum]
          exact sum_congr rfl fun x _ => by split_ifs <;> ring
      _ = ∑ x, μ x * ∑ j : Fin m, w j * if decide (Q x < θ j) ≠ f x then 1 else 0 := by
          rw [sum_comm]
          exact sum_congr rfl fun x _ => (mul_sum _ _ _).symm
      _ = ∑ x, μ x * rampPhi t₁ (signVal (f x) * Q x) :=
          sum_congr rfl fun x _ => by rw [hramp_eq x]
  have hex : ∃ j : Fin m, ∑ x with decide (Q x < θ j) ≠ f x, μ x < δ := by
    by_contra! hall
    have hge : δ ≤ ∑ j : Fin m, w j * ∑ x with decide (Q x < θ j) ≠ f x, μ x := by
      calc δ = ∑ j : Fin m, w j * δ := by rw [← sum_mul, hw1, one_mul]
        _ ≤ ∑ j : Fin m, w j * ∑ x with decide (Q x < θ j) ≠ f x, μ x :=
            sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hall j) (hw0 j)
    linarith
  obtain ⟨j, hj⟩ := hex
  exact ⟨θ j, hθ_mem j, fun ⟨x, hx⟩ => hθ_not j (hx ▸ mem_image_of_mem Q (mem_univ x)), hj⟩

end QuantileAndThreshold

end Cslib.Circuits.Boolean
