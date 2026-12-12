/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.ProjectedEuler.Basic
import CslibFrontier.GameTheory.ResourceAllocation.ProjectedEuler.DiagonalAscoli
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Carathéodory existence for projected-orthant dynamics with compact selection

This module proves `exists_projDrift_trajectory_of_compactSelection`: for any bounded continuous
arrival map `g` on the nonnegative orthant, constant baseline `c₀`, linear service map
`svc : (S → ℝ) →ₗ[ℝ] (L → ℝ)`, compact convex `K ⊆ S → ℝ`, and maximizing selector `sel p ∈ K` of
`f ↦ ∑ l, p l * svc f l`, a diagonal Arzelà–Ascoli subsequence of explicit projected Euler
interpolants converges uniformly on compacts to a globally `B`-Lipschitz Carathéodory trajectory
`p : ℝ → L → ℝ` together with a maximizing selection `f : ℝ → S → ℝ`.

## Main results

* `Cslib.GameTheory.exists_projDrift_trajectory_of_compactSelection`
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Cslib.GameTheory

/-- Bundled state and invariants for extracting a limiting selection and Carathéodory derivative
along a convergent subsequence of projected Euler interpolants. -/
private structure CompactSelEuler (L S : Type*) [Fintype L] where
  K : Set (S → ℝ)
  g : (L → ℝ) → L → ℝ
  c₀ : L → ℝ
  svc : (S → ℝ) →ₗ[ℝ] (L → ℝ)
  sel : (L → ℝ) → (S → ℝ)
  p₀ : L → ℝ
  B : ℝ
  Msvc : ℝ
  hK_compact : IsCompact K
  hK_convex : Convex ℝ K
  hB0 : 0 ≤ B
  hMsvc0 : 0 ≤ Msvc
  hg_cont : ContinuousOn g {p | ∀ l, 0 ≤ p l}
  hsvc_cont : Continuous svc
  hsel_mem : ∀ p, (∀ l, 0 ≤ p l) → sel p ∈ K
  hsel_max : ∀ p, (∀ l, 0 ≤ p l) → ∀ f' ∈ K, ∑ l, p l * svc f' l ≤ ∑ l, p l * svc (sel p) l
  hB : ∀ p, (∀ l, 0 ≤ p l) → ∀ f ∈ K, ∀ l, |g p l - (c₀ l + svc f l)| ≤ B
  hMsvc : ∀ f ∈ K, ∀ l, |svc f l| ≤ Msvc
  hp₀ : ∀ l, 0 ≤ p₀ l
  hn : ℕ → ℝ
  hhn_pos : ∀ n, 0 < hn n
  hhn_lim : Tendsto hn atTop (𝓝 0)
  seq : ℕ → ℕ → L → ℝ
  hseq_nn : ∀ n k l, 0 ≤ seq n k l
  hseq_step : ∀ n k l, seq n (k + 1) l =
    max 0 (seq n k l + hn n * (g (seq n k) l - (c₀ l + svc (sel (seq n k)) l)))
  p : ℝ → L → ℝ
  hp_nn : ∀ t ∈ Ici (0 : ℝ), ∀ l, 0 ≤ p t l
  hp_lip : ∀ l, ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), |p t l - p s l| ≤ B * |t - s|
  hp_unif : ∀ T ∈ Ici (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ l,
    |projEulerInterp (seq n) (hn n) t l - p t l| < ε

namespace CompactSelEuler

private noncomputable abbrev k₁ {L S : Type*} [Fintype L] (ctx : CompactSelEuler L S)
    (t : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (t / ctx.hn n)

private noncomputable abbrev k₂ {L S : Type*} [Fintype L] (ctx : CompactSelEuler L S)
    (t δ : ℝ) (n : ℕ) : ℕ :=
  Nat.floor ((t + δ) / ctx.hn n)

private noncomputable def fAvg {L S : Type*} [Fintype L] (ctx : CompactSelEuler L S)
    (t δ : ℝ) (n : ℕ) : S → ℝ :=
  if _ : ctx.k₁ t n < ctx.k₂ t δ n then
    (((ctx.k₂ t δ n - ctx.k₁ t n : ℕ) : ℝ)⁻¹ •
      ∑ k ∈ Finset.Ico (ctx.k₁ t n) (ctx.k₂ t δ n), ctx.sel (ctx.seq n k))
  else ctx.sel ctx.p₀

private theorem fAvg_mem {L S : Type*} [Fintype L] (ctx : CompactSelEuler L S)
    (t δ : ℝ) (n : ℕ) : ctx.fAvg t δ n ∈ ctx.K := by
  dsimp only [fAvg]
  split_ifs with hlt
  · have hpos : (0 : ℝ) < ((ctx.k₂ t δ n - ctx.k₁ t n : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
    have hsum_w : ∑ _k ∈ Finset.Ico (ctx.k₁ t n) (ctx.k₂ t δ n),
        (((ctx.k₂ t δ n - ctx.k₁ t n : ℕ) : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
    simpa only [Finset.smul_sum] using ctx.hK_convex.sum_mem
      (fun _ _ => inv_nonneg.mpr hpos.le) hsum_w fun k _ => ctx.hsel_mem _ (ctx.hseq_nn n k)
  · exact ctx.hsel_mem ctx.p₀ ctx.hp₀

private theorem sum_svc_fAvg_eq {L S : Type*} [Fintype L] (ctx : CompactSelEuler L S)
    {t δ : ℝ} {n : ℕ} (hlt : ctx.k₁ t n < ctx.k₂ t δ n) (l : L) :
    ∑ k ∈ Finset.Ico (ctx.k₁ t n) (ctx.k₂ t δ n), ctx.svc (ctx.sel (ctx.seq n k)) l =
      ((ctx.k₂ t δ n - ctx.k₁ t n : ℕ) : ℝ) * ctx.svc (ctx.fAvg t δ n) l := by
  have hcard_pos : (0 : ℝ) < ((ctx.k₂ t δ n - ctx.k₁ t n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
  simp only [fAvg, hlt, ↓reduceDIte, map_smul, map_sum, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply]
  rw [mul_inv_cancel_left₀ hcard_pos.ne']

private theorem sum_linear_eq {L S : Type*} [Fintype L] (ctx : CompactSelEuler L S)
    {t δ : ℝ} {n : ℕ} (hlt : ctx.k₁ t n < ctx.k₂ t δ n) (l : L) :
    ∑ k ∈ Finset.Ico (ctx.k₁ t n) (ctx.k₂ t δ n),
        ctx.hn n * (ctx.g (ctx.seq n k) l - (ctx.c₀ l + ctx.svc (ctx.sel (ctx.seq n k)) l)) =
      ctx.hn n * ((∑ k ∈ Finset.Ico (ctx.k₁ t n) (ctx.k₂ t δ n), ctx.g (ctx.seq n k) l) -
        ((ctx.k₂ t δ n - ctx.k₁ t n : ℕ) : ℝ) * (ctx.c₀ l + ctx.svc (ctx.fAvg t δ n) l)) := by
  rw [mul_add ((ctx.k₂ t δ n - ctx.k₁ t n : ℕ) : ℝ), ← ctx.sum_svc_fAvg_eq hlt l,
    ← Nat.card_Ico (ctx.k₁ t n) (ctx.k₂ t δ n), ← nsmul_eq_mul, ← Finset.sum_const]
  sum_ring

private theorem exists_window {L S : Type*} [Fintype L] (ctx : CompactSelEuler L S)
    {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) {N₀ : ℕ} {ψ : ℕ → ℕ} (hψ_mono : StrictMono ψ)
    {fm : S → ℝ} (hψ_lim : Tendsto (fun r => ctx.fAvg t δ (ψ r)) atTop (𝓝 fm))
    (l : L) {uTol svcTol hnTol : ℝ} (huTol : 0 < uTol) (hsvcTol : 0 < svcTol) (hhnTol : 0 < hnTol) :
    ∃ r : ℕ, N₀ ≤ ψ r ∧
      (∀ s ∈ Icc (0 : ℝ) (t + δ), ∀ l',
        |projEulerInterp (ctx.seq (ψ r)) (ctx.hn (ψ r)) s l' - ctx.p s l'| < uTol) ∧
      |ctx.svc (ctx.fAvg t δ (ψ r)) l - ctx.svc fm l| < svcTol ∧
      ctx.hn (ψ r) < hnTol := by
  have hsvc_l : Tendsto (fun r => ctx.svc (ctx.fAvg t δ (ψ r)) l) atTop (𝓝 (ctx.svc fm l)) :=
    ((continuous_apply l).comp ctx.hsvc_cont).continuousAt.tendsto.comp hψ_lim
  obtain ⟨Nu, hNu⟩ := ctx.hp_unif (t + δ) (Set.mem_Ici.mpr (by linarith)) uTol huTol
  obtain ⟨Nf, hNf⟩ := Metric.tendsto_atTop.mp hsvc_l svcTol hsvcTol
  obtain ⟨Nh, hNh⟩ := Metric.tendsto_atTop.mp ctx.hhn_lim hnTol hhnTol
  let r : ℕ := max (max N₀ Nu) (max Nf Nh)
  have hr0 : N₀ ≤ ψ r :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (hψ_mono.id_le r)
  have hrNu : Nu ≤ ψ r :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (hψ_mono.id_le r)
  have hrNf : Nf ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hrNh : Nh ≤ ψ r :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hψ_mono.id_le r)
  have hhn_c : ctx.hn (ψ r) < hnTol := by
    have h1 := hNh (ψ r) hrNh
    rwa [Real.dist_eq, sub_zero, abs_of_pos (ctx.hhn_pos (ψ r))] at h1
  exact ⟨r, hr0, hNu (ψ r) hrNu, by simpa only [Real.dist_eq] using hNf r hrNf, hhn_c⟩

private theorem bilinear_maxWeight_approx {L S : Type*} [Fintype L] (ctx : CompactSelEuler L S)
    {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) {N₀ : ℕ} (hN₀ : ∀ n ≥ N₀, ctx.hn n < δ / 3)
    {ψ : ℕ → ℕ} (hψ_mono : StrictMono ψ) {fm : S → ℝ}
    (hψ_lim : Tendsto (fun r => ctx.fAvg t δ (ψ r)) atTop (𝓝 fm)) :
    ∀ f' ∈ ctx.K, ∑ l, ctx.p t l * ctx.svc f' l ≤
      ∑ l, ctx.p t l * ctx.svc fm l + 2 * (Fintype.card L : ℝ) * ctx.Msvc * (ctx.B * δ) := by
  intro f' hf'
  refine le_of_forall_pos_le_add fun η hη => ?_
  let Cη : ℝ := (Fintype.card L : ℝ) * ctx.Msvc + 1
  have hCη : 0 < Cη := by dsimp only [Cη]; have := ctx.hMsvc0; positivity
  obtain ⟨Nu, hNu⟩ := ctx.hp_unif (t + δ) (Set.mem_Ici.mpr (by linarith))
    (η / (4 * Cη)) (by positivity)
  have hsvc_lim : Tendsto (fun r => ∑ l, ctx.p t l * ctx.svc (ctx.fAvg t δ (ψ r)) l) atTop
      (𝓝 (∑ l, ctx.p t l * ctx.svc fm l)) :=
    tendsto_finsetSum Finset.univ fun l _ =>
      tendsto_const_nhds.mul
        (((continuous_apply l).comp ctx.hsvc_cont).continuousAt.tendsto.comp hψ_lim)
  obtain ⟨Nf, hNf⟩ := Metric.tendsto_atTop.mp hsvc_lim (η / 2) (half_pos hη)
  let r : ℕ := max (max N₀ Nu) Nf
  have hr0 : N₀ ≤ ψ r := ((le_max_left _ _).trans (le_max_left _ _)).trans (hψ_mono.id_le r)
  have hrNu : Nu ≤ ψ r := ((le_max_right _ _).trans (le_max_left _ _)).trans (hψ_mono.id_le r)
  have hlt : ctx.k₁ t (ψ r) < ctx.k₂ t δ (ψ r) :=
    ceil_div_lt_floor_add_div ht.le (ctx.hhn_pos (ψ r)) (hN₀ (ψ r) hr0)
  have hcard_pos : (0 : ℝ) < ((ctx.k₂ t δ (ψ r) - ctx.k₁ t (ψ r) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
  have hper_k : ∀ k ∈ Finset.Ico (ctx.k₁ t (ψ r)) (ctx.k₂ t δ (ψ r)),
      ∑ l, ctx.p t l * ctx.svc f' l ≤
        ∑ l, ctx.p t l * ctx.svc (ctx.sel (ctx.seq (ψ r) k)) l +
          2 * (Fintype.card L : ℝ) * ctx.Msvc * (η / (4 * Cη) + ctx.B * δ) := by
    intro k hk
    have hdist_k : ∀ l, |ctx.seq (ψ r) k l - ctx.p t l| ≤ η / (4 * Cη) + ctx.B * δ :=
      abs_eulerSeq_sub_limit_le (ctx.hhn_pos (ψ r)) ht.le hδ.le ctx.hB0 ctx.hp_lip
        (hNu (ψ r) hrNu) hk
    have hopt_k := ctx.hsel_max (ctx.seq (ψ r) k) (ctx.hseq_nn (ψ r) k) f' hf'
    have hpert : ∀ f'' ∈ ctx.K,
        |∑ l, ctx.p t l * ctx.svc f'' l - ∑ l, ctx.seq (ψ r) k l * ctx.svc f'' l| ≤
          (Fintype.card L : ℝ) * ctx.Msvc * (η / (4 * Cη) + ctx.B * δ) := fun f'' hf'' => by
      rw [← Finset.sum_sub_distrib]
      calc |∑ l, (ctx.p t l * ctx.svc f'' l - ctx.seq (ψ r) k l * ctx.svc f'' l)|
          ≤ ∑ l, |ctx.p t l * ctx.svc f'' l - ctx.seq (ψ r) k l * ctx.svc f'' l| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : L, ctx.Msvc * (η / (4 * Cη) + ctx.B * δ) := Finset.sum_le_sum fun l _ => by
            have hfac : ctx.p t l * ctx.svc f'' l - ctx.seq (ψ r) k l * ctx.svc f'' l =
                -(ctx.seq (ψ r) k l - ctx.p t l) * ctx.svc f'' l := by ring
            rw [hfac, abs_mul, abs_neg]
            have hmul := mul_le_mul (hdist_k l) (ctx.hMsvc f'' hf'' l) (abs_nonneg _)
              (by have := ctx.hB0; positivity)
            linarith
        _ = (Fintype.card L : ℝ) * ctx.Msvc * (η / (4 * Cη) + ctx.B * δ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    have hp1 := (abs_le.mp (hpert f' hf')).2
    have hp2 := (abs_le.mp (hpert (ctx.sel (ctx.seq (ψ r) k))
      (ctx.hsel_mem _ (ctx.hseq_nn (ψ r) k)))).1
    linarith
  have hsum_k := Finset.sum_le_sum hper_k
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_k
  have hlin_avg : (((ctx.k₂ t δ (ψ r) - ctx.k₁ t (ψ r) : ℕ) : ℝ)⁻¹) *
      ∑ k ∈ Finset.Ico (ctx.k₁ t (ψ r)) (ctx.k₂ t δ (ψ r)),
        ∑ l, ctx.p t l * ctx.svc (ctx.sel (ctx.seq (ψ r) k)) l =
      ∑ l, ctx.p t l * ctx.svc (ctx.fAvg t δ (ψ r)) l := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum, ctx.sum_svc_fAvg_eq hlt l]
    field_simp [hcard_pos.ne']
  have hmul_inv := mul_le_mul_of_nonneg_left hsum_k (inv_nonneg.mpr hcard_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul, mul_add, hlin_avg,
    ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul] at hmul_inv
  have hf_close := hNf r (le_max_right _ _)
  rw [Real.dist_eq, abs_lt] at hf_close
  have hsmall : 2 * (Fintype.card L : ℝ) * ctx.Msvc * (η / (4 * Cη)) ≤ η / 2 := by
    have h2 : 2 * ((Fintype.card L : ℝ) * ctx.Msvc) * (η / (4 * Cη)) ≤
        2 * Cη * (η / (4 * Cη)) :=
      mul_le_mul_of_nonneg_right (by dsimp only [Cη]; linarith) (by positivity)
    have h3 : 2 * Cη * (η / (4 * Cη)) = η / 2 := by
      field_simp [hCη.ne']
      ring
    linarith
  linarith

/-- Unified signed difference-quotient bound from a single-sign Euler telescoping inequality. -/
private theorem diffQuot_of_tele {L S : Type*} [Fintype L]
    (ctx : CompactSelEuler L S) {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, ctx.hn n < δ / 3) {ψ : ℕ → ℕ} (hψ_mono : StrictMono ψ) {fm : S → ℝ}
    (hψ_lim : Tendsto (fun r => ctx.fAvg t δ (ψ r)) atTop (𝓝 fm))
    (l : L) {ε : ℝ} (hε : 0 < ε)
    (hg_mod : ∀ q, (∀ l', 0 ≤ q l') → (∀ l', |q l' - ctx.p t l'| ≤ ctx.B * δ) →
      |ctx.g q l - ctx.g (ctx.p t) l| ≤ ε)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    {uCap hnCap : ℝ} (huCap : 0 < uCap) (hhnCap : 0 < hnCap)
    (htele : ∀ r, N₀ ≤ ψ r →
      (∀ s ∈ Icc (0 : ℝ) (t + δ), ∀ l',
        |projEulerInterp (ctx.seq (ψ r)) (ctx.hn (ψ r)) s l' - ctx.p s l'| < uCap) →
      ctx.hn (ψ r) < hnCap →
      sgn * (ctx.seq (ψ r) (ctx.k₂ t δ (ψ r)) l - ctx.seq (ψ r) (ctx.k₁ t (ψ r)) l) ≤
        sgn * ∑ k ∈ Finset.Ico (ctx.k₁ t (ψ r)) (ctx.k₂ t δ (ψ r)),
          ctx.hn (ψ r) * (ctx.g (ctx.seq (ψ r) k) l -
            (ctx.c₀ l + ctx.svc (ctx.sel (ctx.seq (ψ r) k)) l))) :
    sgn * ((ctx.p (t + δ) l - ctx.p t l) / δ) ≤
      sgn * (ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc fm l)) + ε := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ρg, hρg_pos, hρg⟩ := exists_enlarged_orthant_modulus ctx.hg_cont (ctx.hp_nn t ht.le)
    (mul_nonneg ctx.hB0 hδ.le) (by positivity : (0 : ℝ) < η / 4) l hg_mod
  set D : ℝ := ctx.B + |ctx.g (ctx.p t) l| + |ctx.c₀ l| + ctx.Msvc + ε + 1
  have hD_pos : 0 < D := by
    linarith [ctx.hB0, ctx.hMsvc0, abs_nonneg (ctx.g (ctx.p t) l), abs_nonneg (ctx.c₀ l)]
  obtain ⟨r, hr0, hunif, hsvc_close, hhn_small⟩ := ctx.exists_window ht hδ (N₀ := N₀) hψ_mono
    hψ_lim l (lt_min (lt_min hρg_pos (by positivity : (0 : ℝ) < η * δ / 16)) huCap)
    (by positivity : (0 : ℝ) < η / 4)
    (lt_min (div_pos (mul_pos hη hδ) (by positivity : (0 : ℝ) < 16 * D)) hhnCap)
  have hpos := ctx.hhn_pos (ψ r)
  have hlt := ceil_div_lt_floor_add_div ht.le hpos (hN₀ (ψ r) hr0)
  have hgrid_end := abs_sub_euler_endpoints_le l hpos ht.le ctx.hB0 (hN₀ (ψ r) hr0)
    (ctx.hp_lip l) fun s hs =>
      (hunif s hs l).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have htele_r := htele r hr0 (fun s hs l' => (hunif s hs l').trans_le (min_le_right _ _))
    (hhn_small.trans_le (min_le_right _ _))
  rw [ctx.sum_linear_eq hlt l] at htele_r
  set Llen : ℝ := ((ctx.k₂ t δ (ψ r) - ctx.k₁ t (ψ r) : ℕ) : ℝ) * ctx.hn (ψ r)
  set gPt : ℝ := ctx.g (ctx.p t) l
  set svcAvg : ℝ := ctx.svc (ctx.fAvg t δ (ψ r)) l
  set cval : ℝ := gPt - (ctx.c₀ l + svcAvg)
  have hmain : sgn * (ctx.seq (ψ r) (ctx.k₂ t δ (ψ r)) l - ctx.seq (ψ r) (ctx.k₁ t (ψ r)) l) ≤
      sgn * (Llen * cval) + Llen * (ε + η / 4) := by
    set K : ℝ := ((ctx.k₂ t δ (ψ r) - ctx.k₁ t (ψ r) : ℕ) : ℝ)
    set S : ℝ := ∑ k ∈ Finset.Ico (ctx.k₁ t (ψ r)) (ctx.k₂ t δ (ψ r)), ctx.g (ctx.seq (ψ r) k) l
    have h2 := Finset.sum_le_sum fun k (hk : k ∈ Finset.Ico (ctx.k₁ t (ψ r)) (ctx.k₂ t δ (ψ r))) =>
      (by
        have hd := abs_le.mp <| hρg (ctx.seq (ψ r) k) (ctx.hseq_nn (ψ r) k)
          (abs_eulerSeq_sub_limit_le hpos ht.le hδ.le ctx.hB0 ctx.hp_lip
            (fun s hs l' => (hunif s hs l').trans_le ((min_le_left _ _).trans (min_le_left _ _)))
            hk)
        rcases hsgn with rfl | rfl <;> linarith :
          sgn * ctx.g (ctx.seq (ψ r) k) l ≤ sgn * gPt + (ε + η / 4))
    rw [← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_add] at h2
    have hmul := mul_le_mul_of_nonneg_left h2 hpos.le
    have halg : sgn * (ctx.hn (ψ r) * (S - K * (ctx.c₀ l + svcAvg))) -
        (sgn * (Llen * cval) + Llen * (ε + η / 4)) =
        ctx.hn (ψ r) * (sgn * S) - ctx.hn (ψ r) * (K * (sgn * gPt) + K * (ε + η / 4)) := by
      dsimp only [Llen, cval, K]
      ring
    linarith
  have hhnD : ctx.hn (ψ r) * D < η * δ / 16 := by
    linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * D)).mp
      (hhn_small.trans_le (min_le_left _ _))]
  obtain ⟨hlen_lo, hlen_hi⟩ := sub_ceil_floor_mul_bounds ht.le hpos (hN₀ (ψ r) hr0)
  have hcval_abs : |cval| ≤ D := by
    have htri := abs_sub_le gPt 0 (ctx.c₀ l + svcAvg)
    rw [sub_zero, zero_sub, abs_neg] at htri
    linarith [htri, abs_add_le (ctx.c₀ l) svcAvg,
      ctx.hMsvc (ctx.fAvg t δ (ψ r)) (ctx.fAvg_mem t δ (ψ r)) l, ctx.hB0]
  have hL_diff : |Llen * cval - δ * cval| ≤ 2 * ctx.hn (ψ r) * D := by
    rw [show Llen * cval - δ * cval = -(δ - Llen) * cval by ring, abs_mul, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr hlen_hi)]
    exact mul_le_mul (sub_le_comm.mp hlen_lo) hcval_abs (abs_nonneg _) (by positivity)
  have h2Bhn : 2 * ctx.B * ctx.hn (ψ r) ≤ 2 * (η * δ / 16) := by
    linarith [mul_le_mul_of_nonneg_right
      (by linarith [ctx.hMsvc0, abs_nonneg gPt, abs_nonneg (ctx.c₀ l)] : ctx.B ≤ D) hpos.le]
  have hsvc_δ : |δ * (svcAvg - ctx.svc fm l)| ≤ δ * (η / 4) := by
    rw [abs_mul, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left hsvc_close.le hδ.le
  have hmul_step : sgn * (ctx.p (t + δ) l - ctx.p t l) ≤
      δ * (sgn * (gPt - (ctx.c₀ l + ctx.svc fm l)) + ε + η) := by
    have hLε := mul_le_mul_of_nonneg_right hlen_hi (by positivity : (0 : ℝ) ≤ ε + η / 4)
    have hδc : δ * cval - δ * (gPt - (ctx.c₀ l + ctx.svc fm l)) =
        -(δ * (svcAvg - ctx.svc fm l)) := by
      dsimp only [cval]
      ring
    rcases hsgn with rfl | rfl <;>
      linarith [abs_le.mp hgrid_end, abs_le.mp hL_diff, abs_le.mp hsvc_δ]
  rw [← mul_div_assoc, div_le_iff₀ hδ]
  linarith

private theorem diffQuot_bounds {L S : Type*} [Fintype L] (ctx : CompactSelEuler L S)
    {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) {N₀ : ℕ} (hN₀ : ∀ n ≥ N₀, ctx.hn n < δ / 3)
    {ψ : ℕ → ℕ} (hψ_mono : StrictMono ψ) {fm : S → ℝ}
    (hψ_lim : Tendsto (fun r => ctx.fAvg t δ (ψ r)) atTop (𝓝 fm))
    (l : L) {ε : ℝ} (hε : 0 < ε)
    (hg_mod : ∀ q, (∀ l', 0 ≤ q l') → (∀ l', |q l' - ctx.p t l'| ≤ ctx.B * δ) →
      |ctx.g q l - ctx.g (ctx.p t) l| ≤ ε) :
    ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc fm l) - ε ≤ (ctx.p (t + δ) l - ctx.p t l) / δ ∧
      (4 * ctx.B * δ < ctx.p t l →
        (ctx.p (t + δ) l - ctx.p t l) / δ ≤ ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc fm l) + ε) := by
  constructor
  · have hneg := ctx.diffQuot_of_tele ht hδ hN₀ hψ_mono hψ_lim l hε hg_mod (-1) (Or.inr rfl)
      zero_lt_one zero_lt_one fun r hr0 _ _ => by
        have hlt := ceil_div_lt_floor_add_div ht.le (ctx.hhn_pos (ψ r)) (hN₀ (ψ r) hr0)
        have hsum_le : ∑ k ∈ Finset.Ico (ctx.k₁ t (ψ r)) (ctx.k₂ t δ (ψ r)),
            ctx.hn (ψ r) * (ctx.g (ctx.seq (ψ r) k) l -
              (ctx.c₀ l + ctx.svc (ctx.sel (ctx.seq (ψ r) k)) l)) ≤
            ctx.seq (ψ r) (ctx.k₂ t δ (ψ r)) l - ctx.seq (ψ r) (ctx.k₁ t (ψ r)) l := by
          rw [← Finset.sum_Ico_sub (fun k => ctx.seq (ψ r) k l) hlt.le]
          refine Finset.sum_le_sum fun k _ => ?_
          have hmax : ctx.seq (ψ r) k l + ctx.hn (ψ r) * (ctx.g (ctx.seq (ψ r) k) l -
              (ctx.c₀ l + ctx.svc (ctx.sel (ctx.seq (ψ r) k)) l)) ≤
              ctx.seq (ψ r) (k + 1) l := by
            rw [ctx.hseq_step]
            exact le_max_right 0 _
          linarith
        linarith
    linarith
  · intro hpt_gt
    have hpt_pos : 0 < ctx.p t l := lt_of_le_of_lt (by have := ctx.hB0; positivity) hpt_gt
    have hB1_pos : 0 < ctx.B + 1 := by linarith [ctx.hB0]
    have hpos_res := ctx.diffQuot_of_tele ht hδ hN₀ hψ_mono hψ_lim l hε hg_mod 1 (Or.inl rfl)
      (by positivity : 0 < ctx.p t l / 4) (by positivity : 0 < ctx.p t l / 4 / (ctx.B + 1))
      fun r hr0 hunif hhn_lt => by
        have hpos := ctx.hhn_pos (ψ r)
        have hlt := ceil_div_lt_floor_add_div ht.le hpos (hN₀ (ψ r) hr0)
        have hBhn_lt : ctx.B * ctx.hn (ψ r) < ctx.p t l / 4 :=
          mul_lt_of_lt_div_add_one ctx.hB0 (by positivity) hhn_lt
        have heq : ctx.seq (ψ r) (ctx.k₂ t δ (ψ r)) l - ctx.seq (ψ r) (ctx.k₁ t (ψ r)) l =
            ∑ k ∈ Finset.Ico (ctx.k₁ t (ψ r)) (ctx.k₂ t δ (ψ r)),
              ctx.hn (ψ r) * (ctx.g (ctx.seq (ψ r) k) l -
                (ctx.c₀ l + ctx.svc (ctx.sel (ctx.seq (ψ r) k)) l)) := by
          rw [← Finset.sum_Ico_sub (fun k => ctx.seq (ψ r) k l) hlt.le]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hdk := abs_eulerSeq_sub_limit_le hpos ht.le hδ.le ctx.hB0 ctx.hp_lip hunif hk l
          have hpk_pos : ctx.B * ctx.hn (ψ r) < ctx.seq (ψ r) k l := by
            linarith [(abs_le.mp hdk).1]
          have hd_bound := (abs_le.mp (ctx.hB (ctx.seq (ψ r) k) (ctx.hseq_nn (ψ r) k)
            (ctx.sel (ctx.seq (ψ r) k)) (ctx.hsel_mem _ (ctx.hseq_nn (ψ r) k)) l)).1
          have harg_nn : 0 ≤ ctx.seq (ψ r) k l + ctx.hn (ψ r) * (ctx.g (ctx.seq (ψ r) k) l -
              (ctx.c₀ l + ctx.svc (ctx.sel (ctx.seq (ψ r) k)) l)) := by
            have h1 := mul_le_mul_of_nonneg_left hd_bound hpos.le
            linarith
          rw [ctx.hseq_step, max_eq_right harg_nn, add_sub_cancel_left]
        linarith
    linarith

private theorem exists_delta_approx {L S : Type*} [Fintype L] [Finite S]
    (ctx : CompactSelEuler L S) {t : ℝ} (ht_pos : 0 < t) (m : ℕ) :
    ∃ fm ∈ ctx.K,
      let δ : ℝ := 1 / ((m : ℝ) + 1)
      (∀ f' ∈ ctx.K, ∑ l, ctx.p t l * ctx.svc f' l ≤
        ∑ l, ctx.p t l * ctx.svc fm l + 2 * (Fintype.card L : ℝ) * ctx.Msvc * (ctx.B * δ)) ∧
      (∀ l, ∀ ε > 0, (∀ q, (∀ l', 0 ≤ q l') → (∀ l', |q l' - ctx.p t l'| ≤ ctx.B * δ) →
          |ctx.g q l - ctx.g (ctx.p t) l| ≤ ε) →
        ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc fm l) - ε ≤
          (ctx.p (t + δ) l - ctx.p t l) / δ ∧
        (4 * ctx.B * δ < ctx.p t l →
          (ctx.p (t + δ) l - ctx.p t l) / δ ≤
            ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc fm l) + ε)) := by
  let δ : ℝ := 1 / ((m : ℝ) + 1)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp ctx.hhn_lim) (δ / 3) (by positivity)
  have hhn_lt : ∀ n ≥ N₀, ctx.hn n < δ / 3 := fun n hge => by
    have h1 := hN₀ n hge
    rwa [Real.dist_eq, sub_zero, abs_of_pos (ctx.hhn_pos n)] at h1
  obtain ⟨fm, hfm_mem, ψ, hψ_mono, hψ_lim⟩ :=
    ctx.hK_compact.tendsto_subseq fun n => ctx.fAvg_mem t δ n
  exact ⟨fm, hfm_mem,
    ctx.bilinear_maxWeight_approx ht_pos hδ_pos hhn_lt hψ_mono hψ_lim,
    fun l _ hε hg_mod =>
      ctx.diffQuot_bounds ht_pos hδ_pos hhn_lt hψ_mono hψ_lim l hε hg_mod⟩

private theorem exists_deriv_eq_projDrift {L S : Type*} [Fintype L] [Finite S]
    (ctx : CompactSelEuler L S) {t : ℝ} (ht_pos : 0 < t)
    (hdiff_t : ∀ l, DifferentiableAt ℝ (fun s => ctx.p s l) t) :
    ∃ fStar ∈ ctx.K,
      (∀ f' ∈ ctx.K, ∑ l, ctx.p t l * ctx.svc f' l ≤ ∑ l, ctx.p t l * ctx.svc fStar l) ∧
      (∀ l, deriv (fun s => ctx.p s l) t =
        projDrift (ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc fStar l)) (ctx.p t l)) := by
  choose fm hfm_mem hfm_opt hfm_deriv using fun m => ctx.exists_delta_approx ht_pos m
  obtain ⟨fStar, hfStar_mem, χ, hχ_mono, hχ_lim⟩ := ctx.hK_compact.tendsto_subseq hfm_mem
  have hδ_lim : Tendsto (fun r => (1 : ℝ) / ((χ r : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hχ_mono.tendsto_atTop
  have hfStar_opt : ∀ f' ∈ ctx.K,
      ∑ l, ctx.p t l * ctx.svc f' l ≤ ∑ l, ctx.p t l * ctx.svc fStar l := fun f' hf' => by
    have h1 : Tendsto (fun r => ∑ l, ctx.p t l * ctx.svc (fm (χ r)) l) atTop
        (𝓝 (∑ l, ctx.p t l * ctx.svc fStar l)) :=
      tendsto_finsetSum Finset.univ fun l _ =>
        tendsto_const_nhds.mul
          (((continuous_apply l).comp ctx.hsvc_cont).continuousAt.tendsto.comp hχ_lim)
    have h2 : Tendsto (fun r => 2 * (Fintype.card L : ℝ) * ctx.Msvc *
          (ctx.B * (1 / ((χ r : ℝ) + 1)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (hδ_lim.const_mul ctx.B).const_mul (2 * (Fintype.card L : ℝ) * ctx.Msvc)
    exact ge_of_tendsto (by simpa only [add_zero] using h1.add h2)
      (Eventually.of_forall fun r => hfm_opt (χ r) f' hf')
  refine ⟨fStar, hfStar_mem, hfStar_opt, fun l => ?_⟩
  have hslope_lim : Tendsto (fun r => (ctx.p (t + 1 / ((χ r : ℝ) + 1)) l - ctx.p t l) /
        (1 / ((χ r : ℝ) + 1))) atTop (𝓝 (deriv (fun s => ctx.p s l) t)) := by
    have harg : Tendsto (fun r => t + 1 / ((χ r : ℝ) + 1)) atTop (𝓝[≠] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [add_zero] using tendsto_const_nhds.add hδ_lim)
        (Eventually.of_forall fun r => ne_of_gt (lt_add_of_pos_right t (by positivity)))
    exact ((hasDerivAt_iff_tendsto_slope.mp (hdiff_t l).hasDerivAt).comp harg).congr fun r => by
      simp [slope_def_field]
  have hsvc_l_lim : Tendsto (fun r => ctx.svc (fm (χ r)) l) atTop (𝓝 (ctx.svc fStar l)) :=
    ((continuous_apply l).comp ctx.hsvc_cont).continuousAt.tendsto.comp hχ_lim
  have hg_cont_l : ContinuousWithinAt (fun q => ctx.g q l) {q | ∀ l', 0 ≤ q l'} (ctx.p t) :=
    (continuous_apply l).continuousAt.continuousWithinAt.comp
      (ctx.hg_cont (ctx.p t) (ctx.hp_nn t ht_pos.le)) (mapsTo_univ _ _)
  have hmod_ev : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ r in atTop,
      ∀ q, (∀ l', 0 ≤ q l') → (∀ l', |q l' - ctx.p t l'| ≤ ctx.B * (1 / ((χ r : ℝ) + 1))) →
        |ctx.g q l - ctx.g (ctx.p t) l| ≤ ε := fun {ε} hε => by
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousWithinAt_iff.mp hg_cont_l ε hε
    have hB1 : 0 < ctx.B + 1 := by linarith [ctx.hB0]
    filter_upwards [hδ_lim.eventually (Iio_mem_nhds (div_pos hρ_pos hB1))] with r hr q hq0 hq_dist
    have hdist : dist q (ctx.p t) < ρ := (dist_pi_lt_iff hρ_pos).mpr fun l' => by
      rw [Real.dist_eq]
      exact (hq_dist l').trans_lt (mul_lt_of_lt_div_add_one ctx.hB0 hρ_pos hr)
    exact (by simpa only [Real.dist_eq] using hρ hq0 hdist : |ctx.g q l - ctx.g (ctx.p t) l| < ε).le
  have hlower : ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc fStar l) ≤
      deriv (fun s => ctx.p s l) t := le_of_forall_pos_le_add fun ε hε => by
    have hev := (hmod_ev (half_pos hε)).mono fun r hr =>
      (hfm_deriv (χ r) l (ε / 2) (half_pos hε) hr).1
    have hlim := le_of_tendsto_of_tendsto
      ((tendsto_const_nhds.sub (tendsto_const_nhds.add hsvc_l_lim)).sub tendsto_const_nhds)
      hslope_lim hev
    linarith
  rcases (ctx.hp_nn t ht_pos.le l).eq_or_lt with hpz | hppos
  · have hloc_min : IsLocalMin (fun s => ctx.p s l) t := by
      filter_upwards [Ioi_mem_nhds ht_pos] with s hs
      rw [← hpz]
      exact ctx.hp_nn s (mem_Ioi.mp hs).le l
    have hd0 : deriv (fun s => ctx.p s l) t = 0 := hloc_min.deriv_eq_zero
    rw [hd0, ← hpz]
    simp only [projDrift, le_rfl, ↓reduceIte]
    rw [hd0] at hlower
    exact (max_eq_right hlower).symm
  · have hupper : deriv (fun s => ctx.p s l) t ≤
        ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc fStar l) := le_of_forall_pos_le_add fun ε hε => by
      have h4B1 : 0 < 4 * ctx.B + 1 := by linarith [ctx.hB0]
      have hev : ∀ᶠ r in atTop,
          (ctx.p (t + 1 / ((χ r : ℝ) + 1)) l - ctx.p t l) / (1 / ((χ r : ℝ) + 1)) ≤
            ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc (fm (χ r)) l) + ε / 2 := by
        filter_upwards [hmod_ev (half_pos hε),
          hδ_lim.eventually (Iio_mem_nhds (div_pos hppos h4B1))] with r hmod hδr
        have h4B : 4 * ctx.B * (1 / ((χ r : ℝ) + 1)) < ctx.p t l :=
          mul_lt_of_lt_div_add_one (by linarith [ctx.hB0]) hppos hδr
        exact (hfm_deriv (χ r) l (ε / 2) (half_pos hε) hmod).2 h4B
      have hlim := le_of_tendsto_of_tendsto hslope_lim
        ((tendsto_const_nhds.sub (tendsto_const_nhds.add hsvc_l_lim)).add tendsto_const_nhds) hev
      linarith
    simp only [projDrift, not_le.mpr hppos, ↓reduceIte]
    exact le_antisymm hupper hlower

end CompactSelEuler

private theorem projDrift_integral_eq_of_ae_deriv {L : Type*} [Finite L]
    {p : ℝ → L → ℝ} {p₀ : L → ℝ} {F : ℝ → L → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hp0 : p 0 = p₀)
    (hp_lip : ∀ l, ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), |p t l - p s l| ≤ B * |t - s|)
    (hf_deriv : ∀ t, 0 < t → (∀ l, DifferentiableAt ℝ (fun s => p s l) t) →
      ∀ l, deriv (fun s => p s l) t = projDrift (F t l) (p t l)) :
    ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => projDrift (F s l) (p s l)) volume 0 t ∧
      p t l = p₀ l + ∫ s in (0 : ℝ)..t, projDrift (F s l) (p s l) := by
  intro l t ht
  have hp_ac : ∀ l', AbsolutelyContinuousOnInterval (fun s => p s l') 0 t := fun l' => by
    have hlipOn : LipschitzOnWith (Real.toNNReal B) (fun s => p s l') (uIcc 0 t) :=
      lipschitzOnWith_iff_dist_le_mul.mpr fun a ha b hb => by
        rw [uIcc_of_le (mem_Ici.mp ht)] at ha hb
        simpa only [Real.dist_eq, Real.coe_toNNReal B hB0] using hp_lip l' b hb.1 a ha.1
    exact hlipOn.absolutelyContinuousOnInterval
  have hae_all : ∀ᵐ s, s ∈ uIcc (0 : ℝ) t → ∀ l', DifferentiableAt ℝ (fun v => p v l') s := by
    have hall : ∀ l' : L, ∀ᵐ s, s ∈ uIcc (0 : ℝ) t → DifferentiableAt ℝ (fun v => p v l') s :=
      fun l' => (hp_ac l').ae_differentiableAt
    filter_upwards [ae_all_iff.mpr hall] with s hs hs_mem l'
    exact hs l' hs_mem
  have hae_eq : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) t →
      deriv (fun v => p v l) s = projDrift (F s l) (p s l) := by
    filter_upwards [hae_all] with s hs hs_uIoc
    rw [uIoc_of_le (mem_Ici.mp ht)] at hs_uIoc
    have hs_uIcc : s ∈ uIcc (0 : ℝ) t := by
      rw [uIcc_of_le ht]
      exact Ioc_subset_Icc_self hs_uIoc
    exact hf_deriv s hs_uIoc.1 (hs hs_uIcc) l
  have hproj_int : IntervalIntegrable (fun s => projDrift (F s l) (p s l)) volume 0 t := by
    refine (hp_ac l).intervalIntegrable_deriv.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    exact hae_eq
  have hint_eq : ∫ s in (0 : ℝ)..t, projDrift (F s l) (p s l) = p t l - p₀ l := by
    rw [← intervalIntegral.integral_congr_ae hae_eq, (hp_ac l).integral_deriv_eq_sub, hp0]
  exact ⟨hproj_int, by linarith⟩

/-- **Global Carathéodory existence for projected-orthant dynamics with compact convex selection**
(covering wireline fixed-bid, wireline myopic, and wireless Max-Weight dual dynamics):
given a bounded continuous arrival map `g` on the nonnegative orthant, constant baseline `c₀`,
linear service map `svc : (S → ℝ) →ₗ[ℝ] (L → ℝ)`, compact convex `K ⊆ S → ℝ`, and a maximizer
selector `sel p ∈ K` of `f ↦ ∑ l, p l * svc f l`, there exist a globally `B`-Lipschitz
Carathéodory trajectory `p : ℝ → L → ℝ` on `[0, ∞)` and a selection `f : ℝ → S → ℝ` solving
`p t l = p₀ l + ∫_0^t projDrift (g (p s) l - (c₀ l + svc (f s) l)) (p s l) ds`, realized as the
uniform-on-compacts limit of a subsequence of explicit projected Euler interpolants. -/
theorem exists_projDrift_trajectory_of_compactSelection {L S : Type*} [Fintype L] [Finite S]
    {K : Set (S → ℝ)} (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    {g : (L → ℝ) → L → ℝ} {c₀ : L → ℝ} {svc : (S → ℝ) →ₗ[ℝ] (L → ℝ)}
    {sel : (L → ℝ) → (S → ℝ)} {B : ℝ} (hB0 : 0 ≤ B)
    (hg_cont : ContinuousOn g {p | ∀ l, 0 ≤ p l})
    (hsel_mem : ∀ p, (∀ l, 0 ≤ p l) → sel p ∈ K)
    (hsel_max : ∀ p, (∀ l, 0 ≤ p l) → ∀ f' ∈ K,
      ∑ l, p l * svc f' l ≤ ∑ l, p l * svc (sel p) l)
    (hB : ∀ p, (∀ l, 0 ≤ p l) → ∀ f ∈ K, ∀ l, |g p l - (c₀ l + svc f l)| ≤ B)
    {p₀ : L → ℝ} (hp₀ : ∀ l, 0 ≤ p₀ l) :
    ∃ (f : ℝ → S → ℝ) (p : ℝ → L → ℝ),
      p 0 = p₀ ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ l, 0 ≤ p t l) ∧
      (∀ t ∈ Ici (0 : ℝ), f t ∈ K ∧
        ∀ f' ∈ K, ∑ l, p t l * svc f' l ≤ ∑ l, p t l * svc (f t) l) ∧
      (∀ l, ∀ t ∈ Ici (0 : ℝ),
        IntervalIntegrable
          (fun s => projDrift (g (p s) l - (c₀ l + svc (f s) l)) (p s l)) volume 0 t ∧
        p t l = p₀ l +
          ∫ s in (0 : ℝ)..t, projDrift (g (p s) l - (c₀ l + svc (f s) l)) (p s l)) ∧
      ∃ diag : ℕ → ℕ, StrictMono diag ∧
        ∀ T ∈ Ici (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ l,
          |projEulerInterp
              (projEulerSeq g c₀ svc sel p₀ (1 / ((diag n : ℝ) + 1)))
              (1 / ((diag n : ℝ) + 1)) t l - p t l| < ε := by
  let hseq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hh_pos : ∀ n, 0 < hseq n := fun n => by dsimp only [hseq]; positivity
  let seq : ℕ → ℕ → L → ℝ := fun n => projEulerSeq g c₀ svc sel p₀ (hseq n)
  let u : ℕ → ℝ → L → ℝ := fun n => projEulerInterp (seq n) (hseq n)
  have hseq_nn : ∀ n k l, 0 ≤ seq n k l := fun n =>
    projEulerSeq_nonneg g c₀ svc sel hp₀ (hseq n)
  have hstep : ∀ n k l, |seq n (k + 1) l - seq n k l| ≤ hseq n * B := fun n k l =>
    abs_max_zero_add_sub_le (hseq_nn n k l) (hh_pos n).le
      (hB (seq n k) (hseq_nn n k) (sel (seq n k)) (hsel_mem _ (hseq_nn n k)) l)
  have hu0 : ∀ n, u n 0 = p₀ := fun n => projEulerInterp_zero (seq n) (hseq n)
  have hu_lip : ∀ n l, ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      |u n t l - u n s l| ≤ B * |t - s| := fun n l s hs t ht =>
    abs_projEulerInterp_sub_le (hh_pos n) (hstep n) hs ht l
  obtain ⟨diag, p, hdiag_mono, hp0, hp_lip, hp_unif⟩ :=
    exists_subseq_tendstoUniformly_on_Icc hB0 hu0 hu_lip
  have hp_nn : ∀ t ∈ Ici (0 : ℝ), ∀ l, 0 ≤ p t l := fun t ht l => by
    by_contra hlt
    push Not at hlt
    obtain ⟨N, hN⟩ := hp_unif t ht (-p t l) (neg_pos.mpr hlt)
    have h1 := hN N le_rfl t ⟨ht, le_rfl⟩ l
    have h2 : 0 ≤ u (diag N) t l := projEulerInterp_nonneg (hseq_nn (diag N)) (hh_pos _) ht l
    rw [abs_lt] at h1
    linarith
  have hsvc_cont : Continuous svc := svc.continuous_of_finiteDimensional
  obtain ⟨Msvc, hMsvc0, hMsvc⟩ : ∃ M ≥ 0, ∀ f ∈ K, ∀ l, |svc f l| ≤ M := by
    have hcont_norm : Continuous (fun f : S → ℝ => ∑ l : L, |svc f l|) :=
      continuous_finsetSum _ fun l _ => ((continuous_apply l).comp hsvc_cont).abs
    obtain ⟨fMax, _, hfMax⟩ :=
      hK_compact.exists_isMaxOn ⟨sel p₀, hsel_mem p₀ hp₀⟩ hcont_norm.continuousOn
    refine ⟨∑ l : L, |svc fMax l|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun f hf l =>
      (Finset.single_le_sum (fun l' _ => abs_nonneg (svc f l')) (Finset.mem_univ l)).trans
        (hfMax hf)⟩
  let ctx : CompactSelEuler L S :=
    { K, g, c₀, svc, sel, p₀, B, Msvc, hK_compact, hK_convex, hB0, hMsvc0, hg_cont, hsvc_cont,
      hsel_mem, hsel_max, hB, hMsvc, hp₀,
      hn := fun n => hseq (diag n),
      hhn_pos := fun n => hh_pos (diag n),
      hhn_lim := tendsto_one_div_add_atTop_nhds_zero_nat.comp hdiag_mono.tendsto_atTop,
      seq := fun n => seq (diag n),
      hseq_nn := fun n => hseq_nn (diag n),
      hseq_step := fun _ _ _ => rfl,
      p, hp_nn, hp_lip, hp_unif }
  classical
  let good : ℝ → Prop := fun t => 0 < t ∧ ∀ l, DifferentiableAt ℝ (fun s => p s l) t
  have hgood_extract : ∀ t, good t → ∃ fStar ∈ K,
      (∀ f' ∈ K, ∑ l, p t l * svc f' l ≤ ∑ l, p t l * svc fStar l) ∧
      (∀ l, deriv (fun s => p s l) t =
        projDrift (g (p t) l - (c₀ l + svc fStar l)) (p t l)) := fun t ht =>
    ctx.exists_deriv_eq_projDrift ht.1 ht.2
  let f : ℝ → S → ℝ := fun t =>
    if h : good t then Classical.choose (hgood_extract t h) else sel (p t)
  have hf_prop : ∀ t ∈ Ici (0 : ℝ), f t ∈ K ∧
      ∀ f' ∈ K, ∑ l, p t l * svc f' l ≤ ∑ l, p t l * svc (f t) l := fun t ht => by
    dsimp only [f]
    split_ifs with h
    · exact ⟨(Classical.choose_spec (hgood_extract t h)).1,
        (Classical.choose_spec (hgood_extract t h)).2.1⟩
    · exact ⟨hsel_mem (p t) (hp_nn t ht), hsel_max (p t) (hp_nn t ht)⟩
  have hf_deriv : ∀ t, 0 < t → (∀ l, DifferentiableAt ℝ (fun s => p s l) t) → ∀ l,
      deriv (fun s => p s l) t = projDrift (g (p t) l - (c₀ l + svc (f t) l)) (p t l) :=
    fun t ht hdiff l => by
      dsimp only [f]
      rw [dite_eq_left ⟨ht, hdiff⟩]
      exact (Classical.choose_spec (hgood_extract t ⟨ht, hdiff⟩)).2.2 l
  exact ⟨f, p, hp0, hp_nn, hf_prop,
    projDrift_integral_eq_of_ae_deriv hB0 hp0 hp_lip hf_deriv, diag, hdiag_mono, hp_unif⟩

end Cslib.GameTheory
