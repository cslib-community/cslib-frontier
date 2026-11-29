/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cover-Free Set Families and Ground-Set Lower Bounds

Defines `r`-cover-free families of subsets of a finite ground set and proves the asymptotic
D'yachkov–Rykov / Ruszinkó–Füredi lower bound `|S| ≥ c * (r^2 / log₂ r) * log₂ |F|` whenever
`r ≥ 2` and `|F| ≥ r^2`, together with a boundary counterexample showing that the weaker hypothesis
`|F| ≥ r + 1` is insufficient.
-/

public section

namespace Cslib.Combinatorics.SetFamily

open Finset Real

section CoverFree

/-- A family `F ⊆ 2^S` of at least `r + 1` subsets is `r`-cover-free if no set `A ∈ F` is
contained in the union of any `r` other distinct sets of `F`. -/
def IsRCoverFree {S : Type*} [DecidableEq S] (r : ℕ) (F : Finset (Finset S)) : Prop :=
  r + 1 ≤ F.card ∧ ∀ A ∈ F, ∀ G ⊆ F.erase A, G.card = r → ¬ (A ⊆ G.biUnion id)

/-- **Case-1 boundary counterexample for the result**: under the weaker hypothesis
`N ≥ r + 1, r ≥ 2`, the family of `N = r + 1` singletons on ground set `Fin (r + 1)` is
`r`-cover-free, yet `|S| = r + 1 < c * r^2 * log₂ N / log₂ r` for every `c > 0` once `r` is
sufficiently large. -/
theorem coverFree_boundary_counterexample :
    ∀ c : ℝ, 0 < c →
      ∃ (r N : ℕ) (F : Finset (Finset (Fin N))),
        2 ≤ r ∧ r + 1 ≤ N ∧ F.card = N ∧ IsRCoverFree r F ∧
        (N : ℝ) < c * (r : ℝ) ^ 2 * Real.logb 2 (N : ℝ) / Real.logb 2 (r : ℝ) := by
  intro c hc
  set r := max 2 (Nat.ceil (2 / c) + 1)
  have hr2 : 2 ≤ r := le_max_left _ _
  have hr_gt : 2 / c < (r : ℝ) := by
    have h1 : (Nat.ceil (2 / c) : ℝ) < (Nat.ceil (2 / c) + 1 : ℕ) := by norm_cast; omega
    have h2 : (Nat.ceil (2 / c) + 1 : ℕ) ≤ r := le_max_right _ _
    have h3 : (2 / c : ℝ) ≤ Nat.ceil (2 / c) := Nat.le_ceil _
    have h4 : ((Nat.ceil (2 / c) + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast h2
    linarith
  let F : Finset (Finset (Fin (r + 1))) := Finset.univ.image fun i : Fin (r + 1) ↦ {i}
  have hinj : Function.Injective (fun i : Fin (r + 1) ↦ ({i} : Finset (Fin (r + 1)))) :=
    fun _ _ h ↦ Finset.singleton_injective h
  have hFcard : F.card = r + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcf : IsRCoverFree r F := by
    refine ⟨by omega, fun A hA G hG _ hsub ↦ ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    have hi : i ∈ G.biUnion id := hsub (Finset.mem_singleton_self i)
    obtain ⟨B, hBG, hiB⟩ := Finset.mem_biUnion.mp hi
    have hBer := hG hBG
    obtain ⟨hBne, hBF⟩ := Finset.mem_erase.mp hBer
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hBF
    have hij : i = j := Finset.mem_singleton.mp hiB
    exact hBne (by rw [hij])
  refine ⟨r, r + 1, F, hr2, le_rfl, hFcard, hcf, ?_⟩
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have hlogr_pos : 0 < Real.logb 2 (r : ℝ) := Real.logb_pos (by norm_num) (by linarith)
  have hlog_lt : Real.logb 2 (r : ℝ) < Real.logb 2 ((r + 1 : ℕ) : ℝ) :=
    Real.logb_lt_logb (by norm_num) (by linarith) (by push_cast; linarith)
  have hcr : (2 : ℝ) < c * (r : ℝ) := by linarith [(div_lt_iff₀ hc).mp hr_gt]
  have h1 : ((r + 1 : ℕ) : ℝ) < c * (r : ℝ) ^ 2 := by push_cast; nlinarith
  have h2 : c * (r : ℝ) ^ 2 <
      c * (r : ℝ) ^ 2 * (Real.logb 2 ((r + 1 : ℕ) : ℝ) / Real.logb 2 (r : ℝ)) := by
    have hgt1 : 1 < Real.logb 2 ((r + 1 : ℕ) : ℝ) / Real.logb 2 (r : ℝ) :=
      (one_lt_div hlogr_pos).mpr hlog_lt
    nlinarith [sq_pos_of_pos (by linarith : (0 : ℝ) < r)]
  linarith [mul_div_assoc (c * (r : ℝ) ^ 2) (Real.logb 2 ((r + 1 : ℕ) : ℝ)) (Real.logb 2 (r : ℝ))]

/-- Elementary binomial tail bound: for `1 ≤ d ≤ m`,
`∑_{i=0}^d C(m, i) ≤ (exp 1 * m / d) ^ d`. -/
private theorem sum_choose_le_exp_pow {m d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    (∑ i ∈ Finset.range (d + 1), (m.choose i : ℝ)) ≤
      (Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d := by
  set p : ℝ := (d : ℝ) / (m : ℝ)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmR : (0 : ℝ) < m := by exact_mod_cast (hd.trans hdm)
  have hp_pos : 0 < p := div_pos hdR hmR
  have hp_le1 : p ≤ 1 := (div_le_one hmR).mpr (by exact_mod_cast hdm)
  have hmul : p ^ d * ∑ i ∈ Finset.range (d + 1), (m.choose i : ℝ) ≤ Real.exp (d : ℝ) := by
    calc p ^ d * ∑ i ∈ Finset.range (d + 1), (m.choose i : ℝ)
      _ = ∑ i ∈ Finset.range (d + 1), (m.choose i : ℝ) * p ^ d := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ ∑ i ∈ Finset.range (d + 1), (m.choose i : ℝ) * p ^ i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp_pos.le hp_le1 hid)
            (Nat.cast_nonneg _)
      _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * p ^ i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ ↦ by positivity
      _ = (p + 1) ^ m := by
          rw [add_pow]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ ≤ (Real.exp p) ^ m := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp p) m
      _ = Real.exp ((m : ℝ) * p) := by rw [← Real.exp_natCast_mul]
      _ = Real.exp (d : ℝ) := by dsimp only [p]; rw [mul_div_cancel₀ _ hmR.ne']
  have hrhs : Real.exp (d : ℝ) / p ^ d = (Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d := by
    have hexp : Real.exp (d : ℝ) = (Real.exp 1) ^ d := by
      rw [← Real.exp_natCast_mul, mul_one]
    rw [hexp, ← div_pow]
    congr 1
    dsimp only [p]
    field_simp [hdR.ne', hmR.ne']
  rw [← hrhs]
  exact (le_div_iff₀ (pow_pos hp_pos d)).mpr (by linarith)

/-- For `x, y ∈ (0, m]` with `x ≤ y`, `x * log (e * m / x) ≤ y * log (e * m / y)`. -/
private theorem mul_log_exp_div_mono {m x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hym : y ≤ m) :
    x * Real.log (Real.exp 1 * m / x) ≤ y * Real.log (Real.exp 1 * m / y) := by
  have hy : 0 < y := hx.trans_le hxy
  have hm : 0 < m := hy.trans_le hym
  let f : ℝ → ℝ := fun t ↦ t * Real.log (Real.exp 1 * m / t)
  have hf_eq : ∀ t > 0, f t = t * (1 + Real.log m - Real.log t) := fun t ht ↦ by
    dsimp only [f]
    rw [Real.log_div (by positivity) ht.ne', Real.log_mul (Real.exp_pos 1).ne' hm.ne',
      Real.log_exp]
  have hderiv : ∀ t ∈ Set.Icc x y, HasDerivAt f (Real.log m - Real.log t) t := by
    intro t ht
    have ht0 : 0 < t := hx.trans_le ht.1
    have hg : HasDerivAt (fun s : ℝ ↦ s * (1 + Real.log m - Real.log s))
        (1 * (1 + Real.log m - Real.log t) + t * (0 - t⁻¹)) t := by
      refine (hasDerivAt_id t).mul ?_
      exact (hasDerivAt_const t (1 + Real.log m)).sub (Real.hasDerivAt_log ht0.ne')
    have hsimp : 1 * (1 + Real.log m - Real.log t) + t * (0 - t⁻¹) = Real.log m - Real.log t := by
      have : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0.ne'
      linarith
    rw [hsimp] at hg
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [IsOpen.mem_nhds isOpen_Ioi ht0] with s hs
    exact hf_eq s hs
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc x y)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have hti := interior_subset ht
      rw [(hderiv t hti).deriv]
      have ht0 : 0 < t := hx.trans_le hti.1
      have htm : t ≤ m := hti.2.trans hym
      linarith [Real.log_le_log ht0 htm])
  exact hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

/-- Füredi's small-set lemma: in an `r`-cover-free family `F`, every `A ∈ F` with `A.card ≤ r * d`
(`d ≥ 1`) contains a subset `P ⊆ A` of size `≤ d` contained in no other member of `F`. -/
private theorem exists_private_subset_of_card_le {S : Type*} [DecidableEq S]
    {r d : ℕ} (_hr : 1 ≤ r) (_hd : 1 ≤ d) {F : Finset (Finset S)} (hcf : IsRCoverFree r F)
    {A : Finset S} (hA : A ∈ F) (hcard : A.card ≤ r * d) :
    ∃ P ⊆ A, P.card ≤ d ∧ ∀ B ∈ F, B ≠ A → ¬ P ⊆ B := by
  classical
  by_contra hnone
  push Not at hnone
  have hpart : ∀ (k : ℕ) (T : Finset S), T.card ≤ k * d →
      ∃ C : Finset (Finset S), C.card ≤ k ∧ T ⊆ C.biUnion id ∧ ∀ P ∈ C, P ⊆ T ∧ P.card ≤ d := by
    intro k
    induction k with
    | zero =>
      intro T hT
      have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨∅, by simp, by simp [hT0], fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | succ k ih =>
      intro T hT
      by_cases hTd : T.card ≤ d
      · exact ⟨{T}, by simp, fun x hx ↦ Finset.mem_biUnion.mpr ⟨T, by simp, hx⟩,
          fun P hP ↦ by rw [Finset.mem_singleton.mp hP]; exact ⟨Finset.Subset.rfl, hTd⟩⟩
      · obtain ⟨P, hPT, hPcard⟩ := Finset.exists_subset_card_eq (by omega : d ≤ T.card)
        have hmul_succ : (k + 1) * d = k * d + d := by ring
        have hrem_card : (T \ P).card ≤ k * d := by
          rw [Finset.card_sdiff_of_subset hPT, hPcard]; omega
        obtain ⟨C, hCcard, hCcov, hCsub⟩ := ih (T \ P) hrem_card
        refine ⟨insert P C, (Finset.card_insert_le P C).trans (by omega), ?_, ?_⟩
        · intro x hx
          by_cases hxP : x ∈ P
          · exact Finset.mem_biUnion.mpr ⟨P, Finset.mem_insert_self _ _, hxP⟩
          · obtain ⟨Q, hQC, hxQ⟩ := Finset.mem_biUnion.mp (hCcov (Finset.mem_sdiff.mpr ⟨hx, hxP⟩))
            exact Finset.mem_biUnion.mpr ⟨Q, Finset.mem_insert_of_mem hQC, hxQ⟩
        · intro Q hQ
          rcases Finset.mem_insert.mp hQ with rfl | hQC
          · exact ⟨hPT, hPcard.le⟩
          · exact ⟨(hCsub Q hQC).1.trans Finset.sdiff_subset, (hCsub Q hQC).2⟩
  obtain ⟨C, hCcard, hCcov, hCprop⟩ := hpart r A hcard
  let pick (P : Finset S) : Finset S :=
    if h : P ⊆ A ∧ P.card ≤ d then (hnone P h.1 h.2).choose else A
  let G₀ : Finset (Finset S) := C.image pick
  have hG₀_sub : G₀ ⊆ F.erase A := by
    intro B hB
    obtain ⟨P, hPC, rfl⟩ := Finset.mem_image.mp hB
    have hP := hCprop P hPC
    simp only [pick, hP]
    exact Finset.mem_erase.mpr ⟨(hnone P hP.1 hP.2).choose_spec.2.1,
      (hnone P hP.1 hP.2).choose_spec.1⟩
  have hG₀_card : G₀.card ≤ r := Finset.card_image_le.trans hCcard
  have hA_cov : A ⊆ G₀.biUnion id := by
    intro x hx
    obtain ⟨P, hPC, hxP⟩ := Finset.mem_biUnion.mp (hCcov hx)
    have hP := hCprop P hPC
    refine Finset.mem_biUnion.mpr ⟨pick P, Finset.mem_image_of_mem pick hPC, ?_⟩
    simp only [pick, hP]
    exact (hnone P hP.1 hP.2).choose_spec.2.2 hxP
  have hrem : r - G₀.card ≤ ((F.erase A) \ G₀).card := by
    rw [Finset.card_sdiff_of_subset hG₀_sub, Finset.card_erase_of_mem hA]
    have := hcf.1; omega
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem
  have hdisj : Disjoint G₀ E := Finset.disjoint_left.mpr fun z hz hE ↦
    (Finset.mem_sdiff.mp (hEsub hE)).2 hz
  let G := G₀ ∪ E
  have hG_sub : G ⊆ F.erase A := Finset.union_subset hG₀_sub (hEsub.trans Finset.sdiff_subset)
  have hG_card : G.card = r := by rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega
  have hA_G : A ⊆ G.biUnion id := hA_cov.trans (Finset.biUnion_subset_biUnion_of_subset_left id
    Finset.subset_union_left)
  exact hcf.2 A hA G hG_sub hG_card hA_G

/-- Ruszinkó–Füredi random peeling step: from an `r`-cover-free family `F ⊆ 2^S` (`r ≥ 17`,
`|F| ≥ r ^ 2`), removing the union `U` of `q = r / 2` well-chosen members yields an
`(r - q)`-cover-free family `F''` of size `≥ |F| / 4` whose members all have size at most
`2 |S| / q`. -/
private theorem exists_peeled_coverFree_subfamily {S : Type*} [Fintype S] [DecidableEq S]
    {r : ℕ} (hr17 : 17 ≤ r) {F : Finset (Finset S)} (hN : r ^ 2 ≤ F.card)
    (hcf : IsRCoverFree r F) :
    ∃ F'' : Finset (Finset S),
      F.card ≤ 4 * F''.card ∧
      IsRCoverFree (r - r / 2) F'' ∧
      ∀ A' ∈ F'', (A'.card : ℝ) ≤ 2 * (Fintype.card S : ℝ) / ((r / 2 : ℕ) : ℝ) := by
  classical
  set m := Fintype.card S
  set N := F.card
  set q := r / 2
  have hN_pos : 4 ≤ N := by nlinarith
  have hq8 : 8 ≤ q := by omega
  have hrq8 : 8 ≤ r - q := by omega
  have hm_pos : 1 ≤ m := by
    have hN_le_pow : N ≤ 2 ^ m := by simpa [Fintype.card_finset] using Finset.card_le_univ F
    by_contra hm0
    have hmz : m = 0 := by omega
    rw [hmz] at hN_le_pow; omega
  have hp_bound : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → p * (1 - p) ^ q ≤ 1 / (q : ℝ) := by
    intro p hp0 hp1
    have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hbern : 1 + (q : ℝ) * p ≤ (1 + p) ^ q := one_add_mul_le_pow (by linarith) q
    have hprod : (1 - p) ^ q * (1 + p) ^ q ≤ 1 := by
      rw [← mul_pow]
      have h1 : (1 - p) * (1 + p) ≤ 1 := by nlinarith
      have h0 : 0 ≤ (1 - p) * (1 + p) := by nlinarith
      exact pow_le_one₀ h0 h1
    have h1 : (1 - p) ^ q * (1 + (q : ℝ) * p) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hbern (pow_nonneg (by linarith) q)).trans hprod
    have hden : 0 < 1 + (q : ℝ) * p := by positivity
    have h2 : p * (1 - p) ^ q * (1 + (q : ℝ) * p) ≤ p := by nlinarith
    have h3 : p * (1 - p) ^ q ≤ p / (1 + (q : ℝ) * p) := (le_div_iff₀ hden).mpr h2
    have h4 : p / (1 + (q : ℝ) * p) ≤ 1 / (q : ℝ) := by
      rw [div_le_div_iff₀ hden hqR]; linarith
    exact h3.trans h4
  have havg : ∑ B : Fin q → F, ∑ A ∈ F,
      ((A \ (Finset.univ.biUnion fun i : Fin q ↦ (B i).val)).card : ℝ) ≤
      ((m : ℝ) / (q : ℝ)) * ((N : ℝ) ^ (q + 1)) := by
    have hrewrite : ∀ B : Fin q → F, ∑ A ∈ F,
        ((A \ (Finset.univ.biUnion fun i : Fin q ↦ (B i).val)).card : ℝ) =
        ∑ x : S, if (∀ i : Fin q, x ∉ (B i).val) then ((F.filter (x ∈ ·)).card : ℝ) else 0 := by
      intro B
      set U := Finset.univ.biUnion fun i : Fin q ↦ (B i).val
      have hcard : ∀ A ∈ F, ((A \ U).card : ℝ) =
          ∑ x : S, if x ∈ A ∧ x ∉ U then (1 : ℝ) else 0 := fun A _ ↦ by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
          mul_one]
        congr 1; congr 1; ext x; simp
      rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hxU : x ∉ U ↔ ∀ i : Fin q, x ∉ (B i).val := by simp [U]
      by_cases h : ∀ i : Fin q, x ∉ (B i).val
      · simp only [h]
        have hnotU : x ∉ U := hxU.mpr h
        simp [hnotU]
      · simp only [h, ↓reduceIte]
        have hnot : ¬ x ∉ U := fun h' ↦ h (hxU.mp h')
        simp [hnot]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    have hx_le : ∀ x : S, (∑ B : Fin q → F,
        if (∀ i : Fin q, x ∉ (B i).val) then ((F.filter (x ∈ ·)).card : ℝ) else 0) ≤
        (1 / (q : ℝ)) * (N : ℝ) ^ (q + 1) := by
      intro x
      set deg := (F.filter (x ∈ ·)).card
      have hdeg_le : deg ≤ N := Finset.card_filter_le _ _
      have hcount : (Finset.univ.filter fun B : Fin q → F ↦ ∀ i : Fin q, x ∉ (B i).val).card =
          (N - deg) ^ q := by
        let nox : Finset F := Finset.univ.filter fun A : F ↦ x ∉ A.val
        have hnox_card : nox.card = N - deg := by
          have h1 : nox.card = (F.filter (x ∉ ·)).card := by
            refine Finset.card_bij (fun A _ ↦ A.val)
              (fun A hA ↦ Finset.mem_filter.mpr ⟨A.property, (Finset.mem_filter.mp hA).2⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun A hA ↦ ⟨⟨A, (Finset.mem_filter.mp hA).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2⟩, rfl⟩)
          have h2 := Finset.card_filter_add_card_filter_not (s := F) (fun A ↦ x ∈ A)
          rw [h1]; omega
        have hbij : (Finset.univ.filter fun B : Fin q → F ↦ ∀ i : Fin q, x ∉ (B i).val).card =
            Fintype.card (Fin q → nox) := by
          refine Finset.card_bij (fun B hB i ↦ ⟨B i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hB).2 i⟩⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ funext fun i ↦ congrArg Subtype.val (congrFun h i))
            (fun f _ ↦ ⟨fun i ↦ (f i).val,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦
                (Finset.mem_filter.mp (f i).property).2⟩,
              funext fun i ↦ Subtype.ext rfl⟩)
        simpa [Fintype.card_coe, hnox_card] using hbij
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, hcount]
      have hNposR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      set p := (deg : ℝ) / (N : ℝ)
      have hp0 : 0 ≤ p := by positivity
      have hp1 : p ≤ 1 := (div_le_one hNposR).mpr (by exact_mod_cast hdeg_le)
      have hcast : (((N - deg) ^ q : ℕ) : ℝ) * (deg : ℝ) =
          p * (1 - p) ^ q * (N : ℝ) ^ (q + 1) := by
        rw [Nat.cast_pow, Nat.cast_sub hdeg_le, pow_succ]
        dsimp only [p]
        rw [show (1 : ℝ) - (deg : ℝ) / (N : ℝ) = ((N : ℝ) - (deg : ℝ)) / (N : ℝ) by
          field_simp [hNposR.ne'], div_pow]
        field_simp [hNposR.ne']
      rw [hcast]
      exact mul_le_mul_of_nonneg_right (hp_bound p hp0 hp1) (by positivity)
    calc ∑ x : S, ∑ B : Fin q → F,
          (if (∀ i : Fin q, x ∉ (B i).val) then ((F.filter (x ∈ ·)).card : ℝ) else 0)
      _ ≤ ∑ _x : S, (1 / (q : ℝ)) * (N : ℝ) ^ (q + 1) := Finset.sum_le_sum fun x _ ↦ hx_le x
      _ = ((m : ℝ) / (q : ℝ)) * (N : ℝ) ^ (q + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hFne : Nonempty (Fin q → F) := by
    have hFpos : F.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨fun _ ↦ ⟨hFpos.choose, hFpos.choose_spec⟩⟩
  have hexB : ∃ B : Fin q → F,
      ∑ A ∈ F, ((A \ (Finset.univ.biUnion fun i : Fin q ↦ (B i).val)).card : ℝ) ≤
        ((m : ℝ) / (q : ℝ)) * (N : ℝ) := by
    by_contra hno
    push Not at hno
    have hsum_gt : (Fintype.card (Fin q → F) : ℝ) * (((m : ℝ) / (q : ℝ)) * (N : ℝ)) <
        ∑ B : Fin q → F, ∑ A ∈ F,
          ((A \ (Finset.univ.biUnion fun i : Fin q ↦ (B i).val)).card : ℝ) := by
      have h1 := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin q → F))
        fun B _ ↦ hno B
      simpa [Finset.sum_const, nsmul_eq_mul] using h1
    have hcardB : (Fintype.card (Fin q → F) : ℝ) = (N : ℝ) ^ q := by
      simp [Fintype.card_coe, N]
    rw [hcardB] at hsum_gt
    have : (N : ℝ) ^ q * (((m : ℝ) / (q : ℝ)) * (N : ℝ)) =
        ((m : ℝ) / (q : ℝ)) * (N : ℝ) ^ (q + 1) := by rw [pow_succ]; ring
    linarith
  obtain ⟨B, hBavg⟩ := hexB
  set U : Finset S := Finset.univ.biUnion fun i : Fin q ↦ (B i).val
  set Bset : Finset (Finset S) := Finset.univ.image fun i : Fin q ↦ (B i).val
  have hBset_sub : Bset ⊆ F := fun A hA ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA; exact (B i).property
  have hBset_card : Bset.card ≤ q := by
    simpa [Bset, Fintype.card_fin] using
      Finset.card_image_le (s := Finset.univ) (f := fun i : Fin q ↦ (B i).val)
  set F₁ : Finset (Finset S) := F \ Bset
  have hF₁_card : N - q ≤ F₁.card := by
    rw [Finset.card_sdiff_of_subset hBset_sub]; omega
  set F₂ : Finset (Finset S) := F₁.filter fun A ↦ ((A \ U).card : ℝ) ≤ 2 * (m : ℝ) / (q : ℝ)
  have hF₂_compl : (F₁ \ F₂).card * 2 ≤ N := by
    have hsum_ge : ((F₁ \ F₂).card : ℝ) * (2 * (m : ℝ) / (q : ℝ)) ≤
        ∑ A ∈ F₁ \ F₂, ((A \ U).card : ℝ) := by
      calc ((F₁ \ F₂).card : ℝ) * (2 * (m : ℝ) / (q : ℝ))
        _ = ∑ _A ∈ F₁ \ F₂, (2 * (m : ℝ) / (q : ℝ)) := by simp [nsmul_eq_mul]
        _ ≤ ∑ A ∈ F₁ \ F₂, ((A \ U).card : ℝ) := Finset.sum_le_sum fun A hA ↦ by
            have hnot : ¬ ((A \ U).card : ℝ) ≤ 2 * (m : ℝ) / (q : ℝ) := by
              intro hle
              exact (Finset.mem_sdiff.mp hA).2
                (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hA).1, hle⟩)
            linarith
    have hsum_le : ∑ A ∈ F₁ \ F₂, ((A \ U).card : ℝ) ≤ ((m : ℝ) / (q : ℝ)) * (N : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset.trans Finset.sdiff_subset)
        fun _ _ _ ↦ Nat.cast_nonneg _).trans hBavg
    have hmq_pos : 0 < (m : ℝ) / (q : ℝ) := by positivity
    have h1 : ((F₁ \ F₂).card : ℝ) * 2 * ((m : ℝ) / (q : ℝ)) ≤ (N : ℝ) * ((m : ℝ) / (q : ℝ)) := calc
      ((F₁ \ F₂).card : ℝ) * 2 * ((m : ℝ) / (q : ℝ))
        = ((F₁ \ F₂).card : ℝ) * (2 * (m : ℝ) / (q : ℝ)) := by ring
      _ ≤ ((m : ℝ) / (q : ℝ)) * (N : ℝ) := hsum_ge.trans hsum_le
      _ = (N : ℝ) * ((m : ℝ) / (q : ℝ)) := by ring
    exact_mod_cast le_of_mul_le_mul_right h1 hmq_pos
  have hF₂_card : N ≤ 4 * F₂.card := by
    have hsplit : (F₁ \ F₂).card + F₂.card = F₁.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hq_le : 2 * q ≤ r := Nat.mul_div_le r 2
    have hqN : 4 * q ≤ N := by nlinarith
    omega
  have hinj_proj : Set.InjOn (fun A : Finset S ↦ A \ U) (F₂ : Set (Finset S)) := by
    intro A₁ hA₁ A₂ hA₂ hEq
    dsimp only at hEq
    by_contra hne
    have hA₁F : A₁ ∈ F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hA₁).1).1
    have hA₂F : A₂ ∈ F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hA₂).1).1
    have hA₁notB : A₁ ∉ Bset := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hA₁).1).2
    let G₀ : Finset (Finset S) := insert A₂ Bset
    have hG₀_sub : G₀ ⊆ F.erase A₁ := by
      intro C hC
      rcases Finset.mem_insert.mp hC with rfl | hCB
      · exact Finset.mem_erase.mpr ⟨Ne.symm hne, hA₂F⟩
      · exact Finset.mem_erase.mpr ⟨fun h ↦ hA₁notB (h ▸ hCB), hBset_sub hCB⟩
    have hG₀_card : G₀.card ≤ r := (Finset.card_insert_le _ _).trans (by omega)
    have hA₁_cov : A₁ ⊆ G₀.biUnion id := by
      intro x hx
      by_cases hxU : x ∈ U
      · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxU
        exact Finset.mem_biUnion.mpr ⟨(B i).val,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hxi⟩
      · have hx2 : x ∈ A₂ \ U := hEq ▸ Finset.mem_sdiff.mpr ⟨hx, hxU⟩
        exact Finset.mem_biUnion.mpr ⟨A₂, Finset.mem_insert_self _ _, (Finset.mem_sdiff.mp hx2).1⟩
    have hrem : r - G₀.card ≤ ((F.erase A₁) \ G₀).card := by
      rw [Finset.card_sdiff_of_subset hG₀_sub, Finset.card_erase_of_mem hA₁F]
      have := hcf.1; omega
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem
    have hdisj : Disjoint G₀ E := Finset.disjoint_left.mpr fun z hz hE ↦
      (Finset.mem_sdiff.mp (hEsub hE)).2 hz
    exact hcf.2 A₁ hA₁F (G₀ ∪ E) (Finset.union_subset hG₀_sub (hEsub.trans Finset.sdiff_subset))
      (by rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega)
      (hA₁_cov.trans (Finset.biUnion_subset_biUnion_of_subset_left id Finset.subset_union_left))
  set F'' : Finset (Finset S) := F₂.image (fun A ↦ A \ U)
  have hF''_card : F''.card = F₂.card := Finset.card_image_of_injOn hinj_proj
  have hF''_cf : IsRCoverFree (r - q) F'' := by
    have hcard_ge : r - q + 1 ≤ F''.card := by
      have hrq_le : r - q ≤ r := Nat.sub_le r q
      have : 4 * (r - q + 1) ≤ r ^ 2 := by nlinarith
      omega
    refine ⟨hcard_ge, fun A' hA' G' hG' hG'card hcov ↦ ?_⟩
    obtain ⟨A, hAF₂, rfl⟩ := Finset.mem_image.mp hA'
    have hAF : A ∈ F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hAF₂).1).1
    have hAnotB : A ∉ Bset := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hAF₂).1).2
    let lift (C' : Finset S) : Finset S :=
      if h : ∃ C ∈ F₂, C \ U = C' then h.choose else A
    let G₀ : Finset (Finset S) := G'.image lift ∪ Bset
    have hG₀_sub : G₀ ⊆ F.erase A := by
      refine Finset.union_subset ?_ (fun C hC ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ hAnotB (h ▸ hC), hBset_sub hC⟩)
      intro C hC
      obtain ⟨C', hC'G', rfl⟩ := Finset.mem_image.mp hC
      have hC'er := hG' hC'G'
      have hC'ne : C' ≠ A \ U := (Finset.mem_erase.mp hC'er).1
      obtain ⟨C₀, hC₀F₂, hC₀eq⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hC'er).2
      have hex : ∃ D ∈ F₂, D \ U = C' := ⟨C₀, hC₀F₂, hC₀eq⟩
      simp only [lift, hex, ↓reduceDIte]
      refine Finset.mem_erase.mpr
        ⟨?_, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hex.choose_spec.1).1).1⟩
      intro heq; apply hC'ne; rw [← hex.choose_spec.2, heq]
    have hG₀_card : G₀.card ≤ r := by
      have h1 : G₀.card ≤ (G'.image lift).card + Bset.card := Finset.card_union_le _ _
      have h2 : (G'.image lift).card ≤ r - q := Finset.card_image_le.trans hG'card.le
      omega
    have hA_cov : A ⊆ G₀.biUnion id := by
      intro x hx
      by_cases hxU : x ∈ U
      · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxU
        exact Finset.mem_biUnion.mpr ⟨(B i).val,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hxi⟩
      · obtain ⟨C', hC'G', hxC'⟩ := Finset.mem_biUnion.mp (hcov (Finset.mem_sdiff.mpr ⟨hx, hxU⟩))
        have hC'mem := (Finset.mem_erase.mp (hG' hC'G')).2
        obtain ⟨C₀, hC₀F₂, hC₀eq⟩ := Finset.mem_image.mp hC'mem
        have hex : ∃ D ∈ F₂, D \ U = C' := ⟨C₀, hC₀F₂, hC₀eq⟩
        refine Finset.mem_biUnion.mpr ⟨lift C',
          Finset.mem_union_left _ (Finset.mem_image_of_mem lift hC'G'), ?_⟩
        simp only [lift, hex, ↓reduceDIte]
        exact (Finset.mem_sdiff.mp (hex.choose_spec.2.symm ▸ hxC')).1
    have hrem : r - G₀.card ≤ ((F.erase A) \ G₀).card := by
      rw [Finset.card_sdiff_of_subset hG₀_sub, Finset.card_erase_of_mem hAF]
      have := hcf.1; omega
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem
    have hdisj : Disjoint G₀ E := Finset.disjoint_left.mpr fun z hz hE ↦
      (Finset.mem_sdiff.mp (hEsub hE)).2 hz
    exact hcf.2 A hAF (G₀ ∪ E) (Finset.union_subset hG₀_sub (hEsub.trans Finset.sdiff_subset))
      (by rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega)
      (hA_cov.trans (Finset.biUnion_subset_biUnion_of_subset_left id Finset.subset_union_left))
  refine ⟨F'', hF''_card ▸ hF₂_card, hF''_cf, fun A' hA' ↦ ?_⟩
  obtain ⟨A, hAF₂, rfl⟩ := Finset.mem_image.mp hA'
  exact (Finset.mem_filter.mp hAF₂).2

/-- **Theorem**: every `r`-cover-free
family `F ⊆ 2^S` with `r ≥ 2` and `|F| ≥ r ^ 2` satisfies
`|S| ≥ (1 / 64) * r ^ 2 * log₂ |F| / log₂ r`. -/
theorem coverFree_groundSet_lower {S : Type*} [Fintype S] [DecidableEq S] {r : ℕ} (hr : 2 ≤ r)
    {F : Finset (Finset S)} (hN : r ^ 2 ≤ F.card) (hcf : IsRCoverFree r F) :
    (1 / 64 : ℝ) * (r : ℝ) ^ 2 * Real.logb 2 (F.card : ℝ) / Real.logb 2 (r : ℝ) ≤
      (Fintype.card S : ℝ) := by
  classical
  set m := Fintype.card S
  set N := F.card
  have hN_pos : 4 ≤ N := by nlinarith
  have hN_le_pow : N ≤ 2 ^ m := by
    have h := Finset.card_le_univ F
    simpa [Fintype.card_finset] using h
  have hm_ge_logN : Real.logb 2 (N : ℝ) ≤ (m : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast (by omega : 0 < N))]
    exact_mod_cast hN_le_pow
  have hlogr_pos : 0 < Real.logb 2 (r : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < r))
  -- For `2 ≤ r ≤ 16`, `r ^ 2 ≤ 64 * log₂ r`, so `m ≥ log₂ N` immediately suffices.
  by_cases hr16 : r ≤ 16
  · have hr_ineq : (r : ℝ) ^ 2 ≤ 64 * Real.logb 2 (r : ℝ) := by
      by_cases h4 : r ≤ 4
      · have h1 : 1 ≤ Real.logb 2 (r : ℝ) := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < r))]
          exact_mod_cast hr
        have : (r : ℝ) ≤ 4 := by exact_mod_cast h4
        nlinarith
      · by_cases h8 : r ≤ 8
        · have h2 : 2 ≤ Real.logb 2 (r : ℝ) := by
            rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < r))]
            exact_mod_cast (by omega : 4 ≤ r)
          have : (r : ℝ) ≤ 8 := by exact_mod_cast h8
          nlinarith
        · by_cases h13 : r ≤ 13
          · have h3 : 3 ≤ Real.logb 2 (r : ℝ) := by
              rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < r))]
              exact_mod_cast (by omega : 8 ≤ r)
            have : (r : ℝ) ≤ 13 := by exact_mod_cast h13
            nlinarith
          · by_cases h14 : r ≤ 14
            · have h35 : (7 / 2 : ℝ) ≤ Real.logb 2 (r : ℝ) := by
                rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < r))]
                have hsq : ((2 : ℝ) ^ (7 / 2 : ℝ)) ^ 2 ≤ (r : ℝ) ^ 2 := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                  norm_num
                  have : (14 : ℝ) ≤ r := by exact_mod_cast (by omega : 14 ≤ r)
                  nlinarith
                nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (7 / 2 : ℝ)]
              have : (r : ℝ) ≤ 14 := by exact_mod_cast h14
              nlinarith
            · by_cases h15 : r ≤ 15
              · have hr_eq : r = 15 := by omega
                subst hr_eq
                have h375 : (15 / 4 : ℝ) ≤ Real.logb 2 (15 : ℝ) := by
                  rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
                  have h4 : ((2 : ℝ) ^ (15 / 4 : ℝ)) ^ 4 ≤ (15 : ℝ) ^ 4 := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                    norm_num
                  by_contra hlt
                  push Not at hlt
                  have hlt4 : (15 : ℝ) ^ 4 < ((2 : ℝ) ^ (15 / 4 : ℝ)) ^ 4 :=
                    pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
                  linarith
                norm_num at h375 ⊢
                linarith
              · have hr_eq : r = 16 := by omega
                subst hr_eq
                have : Real.logb 2 (16 : ℝ) = 4 := by
                  rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
                    Real.logb_self_eq_one (by norm_num)]; norm_num
                norm_num [this]
    have hlogN_nn : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ N))
    rw [div_le_iff₀ hlogr_pos]
    nlinarith
  -- Main regime `r ≥ 17`, `N ≥ r ^ 2 ≥ 289`: peel via `exists_peeled_coverFree_subfamily`.
  have hr17 : 17 ≤ r := by omega
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hmz : m = 0 := by omega
    rw [hmz] at hN_le_pow; omega
  set q := r / 2
  have hq8 : 8 ≤ q := by omega
  have hrq8 : 8 ≤ r - q := by omega
  obtain ⟨F'', hF''_card, hF''_cf, hF''_smallR⟩ := exists_peeled_coverFree_subfamily hr17 hN hcf
  -- Apply Füredi's lemma to `F''` with `d = Nat.ceil (2 * m / (q * (r - q)))`.
  set d := Nat.ceil ((2 * (m : ℝ)) / ((q : ℝ) * ((r - q : ℕ) : ℝ)))
  have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (by
    intro hd0
    have hle := Nat.le_ceil ((2 * (m : ℝ)) / ((q : ℝ) * ((r - q : ℕ) : ℝ)))
    change (2 * (m : ℝ)) / ((q : ℝ) * ((r - q : ℕ) : ℝ)) ≤ (d : ℝ) at hle
    rw [hd0, Nat.cast_zero] at hle
    have hpos : 0 < (2 * (m : ℝ)) / ((q : ℝ) * ((r - q : ℕ) : ℝ)) := by positivity
    linarith)
  have hF''_small : ∀ A' ∈ F'', A'.card ≤ (r - q) * d := by
    intro A' hA'
    have hcardR : (A'.card : ℝ) ≤ 2 * (m : ℝ) / (q : ℝ) := hF''_smallR A' hA'
    have hceil := Nat.le_ceil ((2 * (m : ℝ)) / ((q : ℝ) * ((r - q : ℕ) : ℝ)))
    have hRq : (0 : ℝ) < (q : ℝ) := by positivity
    have hRrq : (0 : ℝ) < ((r - q : ℕ) : ℝ) := by positivity
    have hmul : 2 * (m : ℝ) / (q : ℝ) ≤ ((r - q : ℕ) : ℝ) * (d : ℝ) := by
      rw [div_le_iff₀ hRq]
      have h1 := (div_le_iff₀ (mul_pos hRq hRrq)).mp hceil
      linarith
    exact_mod_cast (hcardR.trans hmul)
  have hF''_le_binom : F''.card ≤ ∑ i ∈ Finset.range (d + 1), m.choose i := by
    let priv (A' : Finset S) : Finset S :=
      if h : A' ∈ F'' then
        (exists_private_subset_of_card_le (by omega) hd_pos hF''_cf h (hF''_small A' h)).choose
      else ∅
    have hpriv_sub : ∀ A' ∈ F'', priv A' ∈ Finset.univ.powerset.filter (·.card ≤ d) := by
      intro A' hA'
      simp only [priv, hA', ↓reduceDIte, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.subset_univ _,
        (exists_private_subset_of_card_le (by omega) hd_pos hF''_cf hA'
          (hF''_small A' hA')).choose_spec.2.1⟩
    have hpriv_inj : Set.InjOn priv (F'' : Set (Finset S)) := by
      intro A₁ hA₁ A₂ hA₂ hEq
      by_contra hne
      have hspec₁ := (exists_private_subset_of_card_le (by omega) hd_pos hF''_cf hA₁
        (hF''_small A₁ hA₁)).choose_spec
      have hspec₂ := (exists_private_subset_of_card_le (by omega) hd_pos hF''_cf hA₂
        (hF''_small A₂ hA₂)).choose_spec
      have hA₁' : A₁ ∈ F'' := hA₁
      have hA₂' : A₂ ∈ F'' := hA₂
      simp only [priv, hA₁', hA₂', ↓reduceDIte] at hEq
      exact hspec₁.2.2 A₂ hA₂ (Ne.symm hne) (hEq ▸ hspec₂.1)
    have hle := Finset.card_le_card_of_injOn priv hpriv_sub hpriv_inj
    have hsum_eq : (Finset.univ.powerset.filter (fun P : Finset S ↦ P.card ≤ d)).card =
        ∑ i ∈ Finset.range (d + 1), m.choose i := by
      have hpart : (Finset.univ : Finset S).powerset.filter (fun P : Finset S ↦ P.card ≤ d) =
          (Finset.range (d + 1)).biUnion fun i ↦ (Finset.univ : Finset S).powersetCard i := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨fun h ↦ ⟨P.card, Nat.lt_succ_of_le h, rfl⟩,
          fun ⟨_, hi, hP⟩ ↦ hP ▸ Nat.lt_succ_iff.mp hi⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [m]
      · intro i _ j _ hij
        exact Finset.disjoint_left.mpr fun P hPi hPj ↦
          hij ((Finset.mem_powersetCard.mp hPi).2.symm.trans (Finset.mem_powersetCard.mp hPj).2)
    exact hle.trans_eq hsum_eq
  -- Check `r ^ 2 ≤ 9 * m` (else `d = 1` gives `N / 4 ≤ m + 1`, contradicting `N ≥ r ^ 2`).
  have hqr_ge : (r : ℝ) ^ 2 / 4 ≤ (q : ℝ) * ((r - q : ℕ) : ℝ) + 1 := by
    have hq2 : 2 * q = r ∨ 2 * q + 1 = r := by omega
    rcases hq2 with h | h
    · have : ((r - q : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast (by omega : r - q = q)
      have : (r : ℝ) = 2 * (q : ℝ) := by exact_mod_cast h.symm
      nlinarith
    · have : ((r - q : ℕ) : ℝ) = (q : ℝ) + 1 := by exact_mod_cast (by omega : r - q = q + 1)
      have : (r : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast h.symm
      nlinarith
  have hqr_lb : (2 * (m : ℝ)) / ((q : ℝ) * ((r - q : ℕ) : ℝ)) ≤ 9 * (m : ℝ) / (r : ℝ) ^ 2 := by
    have h1 : (2 : ℝ) / 9 * (r : ℝ) ^ 2 ≤ (q : ℝ) * ((r - q : ℕ) : ℝ) := by
      have : (17 : ℝ) ≤ r := by exact_mod_cast hr17
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hm_ge_r2 : (r : ℝ) ^ 2 ≤ 9 * (m : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hd_le1 : d ≤ 1 := Nat.ceil_le.mpr (by
      have : 9 * (m : ℝ) / (r : ℝ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hlt
      linarith)
    have hd1 : d = 1 := by omega
    rw [hd1] at hF''_le_binom
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_one_right] at hF''_le_binom
    have hN_le : (N : ℝ) ≤ 4 * (1 + (m : ℝ)) := by
      have : N ≤ 4 * (1 + m) := by omega
      exact_mod_cast this
    have hrR : (17 : ℝ) ≤ r := by exact_mod_cast hr17
    have hNR : (r : ℝ) ^ 2 ≤ N := by exact_mod_cast hN
    nlinarith
  -- Bound `d ≤ x₀ = 18 * m / r ^ 2 ≤ m` and apply `sum_choose_le_exp_pow`.
  set x₀ : ℝ := 18 * (m : ℝ) / (r : ℝ) ^ 2
  have hd_le_x₀ : (d : ℝ) ≤ x₀ := by
    have h1 : (d : ℝ) < (2 * (m : ℝ)) / ((q : ℝ) * ((r - q : ℕ) : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ 9 * (m : ℝ) / (r : ℝ) ^ 2 := (one_le_div (by positivity)).mpr hm_ge_r2
    have hadd : 9 * (m : ℝ) / (r : ℝ) ^ 2 + 9 * (m : ℝ) / (r : ℝ) ^ 2 = x₀ := by
      dsimp only [x₀]; ring
    linarith
  have hx₀_le_m : x₀ ≤ (m : ℝ) := by
    dsimp only [x₀]
    rw [div_le_iff₀ (by positivity)]
    have hrR : (17 : ℝ) ≤ r := by exact_mod_cast hr17
    have hr2 : (18 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    have hm_posR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    nlinarith
  have hdm : d ≤ m := by exact_mod_cast (hd_le_x₀.trans hx₀_le_m)
  have hN4_le : (N : ℝ) / 4 ≤ (Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d := by
    have h1 : (N : ℝ) / 4 ≤ (F''.card : ℝ) := by
      have : (N : ℝ) ≤ 4 * (F''.card : ℝ) := by exact_mod_cast hF''_card
      linarith
    have h2 : (F''.card : ℝ) ≤ ∑ i ∈ Finset.range (d + 1), (m.choose i : ℝ) := by
      exact_mod_cast hF''_le_binom
    exact (h1.trans h2).trans (sum_choose_le_exp_pow hd_pos hdm)
  have hlog_N4 : Real.log ((N : ℝ) / 4) ≤ (d : ℝ) * Real.log (Real.exp 1 * (m : ℝ) / (d : ℝ)) := by
    have h := Real.log_le_log (by positivity) hN4_le
    rwa [Real.log_pow] at h
  have hmono := mul_log_exp_div_mono (m := (m : ℝ)) (x := (d : ℝ)) (y := x₀)
    (by exact_mod_cast hd_pos) hd_le_x₀ hx₀_le_m
  have hx₀_simp : Real.exp 1 * (m : ℝ) / x₀ = Real.exp 1 * (r : ℝ) ^ 2 / 18 := by
    dsimp only [x₀]
    have hmne : (m : ℝ) ≠ 0 := by positivity
    have hrne : (r : ℝ) ≠ 0 := by positivity
    field_simp [hmne, hrne]
  have hlog_x₀ : Real.log (Real.exp 1 * (m : ℝ) / x₀) ≤ 2 * Real.log (r : ℝ) := by
    rw [hx₀_simp]
    have hexp_lt : Real.exp 1 < 18 := by linarith [Real.exp_one_lt_d9]
    have hle : Real.exp 1 * (r : ℝ) ^ 2 / 18 ≤ (r : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith [sq_pos_of_pos (by positivity : (0 : ℝ) < r)]
    have h := Real.log_le_log (by positivity) hle
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hlog_chain : Real.log ((N : ℝ) / 4) ≤ (36 * (m : ℝ) / (r : ℝ) ^ 2) * Real.log (r : ℝ) := by
    have h1 := hlog_N4.trans hmono
    have h2 : x₀ * Real.log (Real.exp 1 * (m : ℝ) / x₀) ≤ x₀ * (2 * Real.log (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_x₀ (by positivity)
    have h3 : x₀ * (2 * Real.log (r : ℝ)) = (36 * (m : ℝ) / (r : ℝ) ^ 2) * Real.log (r : ℝ) := by
      dsimp only [x₀]; ring
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_chain : Real.logb 2 (N : ℝ) - 2 ≤
      (36 * (m : ℝ) / (r : ℝ) ^ 2) * Real.logb 2 (r : ℝ) := by
    have hN4 : Real.log ((N : ℝ) / 4) / Real.log 2 = Real.logb 2 (N : ℝ) - 2 := by
      rw [Real.log_div (by positivity) (by norm_num), sub_div]
      have h4 : Real.log 4 / Real.log 2 = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat,
          mul_div_cancel_right₀ _ hlog2_pos.ne']
      rw [h4, Real.logb]
    have hdiv := div_le_div_of_nonneg_right hlog_chain hlog2_pos.le
    rw [hN4, mul_div_assoc] at hdiv
    simpa [Real.logb] using hdiv
  have hlogN_ge8 : 8 ≤ Real.logb 2 (N : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have : (256 : ℕ) ≤ N := by nlinarith
    exact_mod_cast this
  have hfinal : (3 / 4 : ℝ) * Real.logb 2 (N : ℝ) ≤
      (36 * (m : ℝ) / (r : ℝ) ^ 2) * Real.logb 2 (r : ℝ) := by linarith
  rw [div_le_iff₀ hlogr_pos]
  have hmul_r2 := mul_le_mul_of_nonneg_left hfinal (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 2)
  have hsimp : (r : ℝ) ^ 2 * ((36 * (m : ℝ) / (r : ℝ) ^ 2) * Real.logb 2 (r : ℝ)) =
      36 * (m : ℝ) * Real.logb 2 (r : ℝ) := by
    have hrne : (r : ℝ) ≠ 0 := by positivity
    field_simp [hrne]
  rw [hsimp] at hmul_r2
  nlinarith

end CoverFree

end Cslib.Combinatorics.SetFamily
