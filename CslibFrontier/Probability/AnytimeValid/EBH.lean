/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.AnytimeValid.EValue
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The e-BH procedure and arbitrary-dependence FDR control

Formalizes the **e-BH multiple testing procedure** and its flagship arbitrary-dependence False
Discovery Rate (FDR) guarantee (Wang & Ramdas 2022, JRSS-B, Theorem 2):

1. **The e-BH procedure (`ebhAdmissible`, `ebhCount`, `ebhReject`):**
   - Given `K` e-values `e : Fin K → ℝ≥0` and target level `α > 0`, choose the largest
     `k* ∈ {0, ..., K}` such that `|{i | K / (α * k*) ≤ e i}| ≥ k*`, and reject all hypotheses `i`
     with `e i ≥ K / (α * k*)` (or `∅` when `k* = 0`).
   - Proves exact rejection cardinality `(ebhReject K α e).card = ebhCount K α e`
     (`ebhReject_card`), monotonicity in both `e` and `α` (`ebhReject_mono_e`,
     `ebhReject_mono_alpha`), permutation equivariance (`mem_ebhReject_comp_equiv`), and
     self-consistent threshold characterization (`mem_ebhReject_iff`).
2. **Deterministic FDP bound and arbitrary-dependence FDR control (`fdp`, `fdr`,
   `fdp_ebhReject_le`, `fdr_ebhReject_le`, `fdr_ebhReject_le_alpha`):**
   - For any `K ≥ 1`, `α > 0`, null index set `N₀ : Finset (Fin K)`, and e-value vector `e`,
     `fdp N₀ (ebhReject K α e) ≤ (α / K) * ∑ i ∈ N₀, e i`.
   - Taking expectations under ANY joint probability measure `P` (with ZERO independence or PRDS
     assumptions!) where every null coordinate `i ∈ N₀` is a valid e-variable gives the
     **Wang–Ramdas Arbitrary-Dependence FDR Control Theorem**:
     `fdr P N₀ (fun ω => ebhReject K α (E ω)) ≤ (N₀.card / K) * α ≤ α`.
3. **Exact sharpness / tightness witnesses in opposite dependence regimes:**
   - **Comonotonic (perfect positive dependence)** (`ebh_fdr_tight_comonotonic`): on `Bool` with
     `bernoulliBoolPMF α`, exact equality `fdr = (N₀.card / K) * α` is attained for every `K ≥ 1`,
     `α ∈ (0, 1]`, and `N₀ : Finset (Fin K)`.
   - **Mutually exclusive (adversarial negative dependence)** (`ebh_fdr_tight_disjoint`): on
     `Fin (K + 1)` with disjoint active atoms of mass `α / K` (`disjointTightPMF`), exact equality
     `fdr = (N₀.card / K) * α` is again attained for every `K ≥ 1`, `α ∈ (0, 1]`, and `N₀`.

## Main definitions

* `Cslib.Probability.AnytimeValid.ebhAdmissible`,
  `Cslib.Probability.AnytimeValid.ebhCount`,
  `Cslib.Probability.AnytimeValid.ebhReject`: the e-BH rejection count and rejection set.
* `Cslib.Probability.AnytimeValid.fdp`, `Cslib.Probability.AnytimeValid.fdr`: False Discovery
  Proportion and False Discovery Rate.

## Main results

* `Cslib.Probability.AnytimeValid.ebhReject_card`,
  `Cslib.Probability.AnytimeValid.ebhReject_mono_e`,
  `Cslib.Probability.AnytimeValid.ebhReject_mono_alpha`,
  `Cslib.Probability.AnytimeValid.mem_ebhReject_comp_equiv`: structural properties of e-BH.
* `Cslib.Probability.AnytimeValid.fdp_ebhReject_le`,
  `Cslib.Probability.AnytimeValid.fdr_ebhReject_le`,
  `Cslib.Probability.AnytimeValid.fdr_ebhReject_le_alpha`: deterministic FDP inequality and
  Wang–Ramdas arbitrary-dependence FDR control.
* `Cslib.Probability.AnytimeValid.ebh_fdr_tight_comonotonic`,
  `Cslib.Probability.AnytimeValid.ebh_fdr_tight_disjoint`: exact sharpness witnesses under
  perfect positive and mutually-exclusive negative dependence.
-/

public section

namespace Cslib.Probability.AnytimeValid

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

/-! ### The e-BH procedure and structural properties -/

section Procedure

/-- Set of admissible rejection counts `k ∈ {0, ..., K}` for the e-BH procedure at level `α` on
e-value vector `e : Fin K → ℝ≥0`: `k = 0` or `|{i | K / (α * k) ≤ e i}| ≥ k`. -/
noncomputable def ebhAdmissible (K : ℕ) (α : ℝ) (e : Fin K → ℝ≥0) : Finset ℕ :=
  open Classical in
  (Finset.range (K + 1)).filter fun k =>
    k = 0 ∨ k ≤ (Finset.univ.filter fun i : Fin K => (K : ℝ) / (α * (k : ℝ)) ≤ (e i : ℝ)).card

/-- `0` is always in `ebhAdmissible K α e`. -/
@[simp]
theorem zero_mem_ebhAdmissible (K : ℕ) (α : ℝ) (e : Fin K → ℝ≥0) :
    0 ∈ ebhAdmissible K α e := by
  classical
  simp [ebhAdmissible]

/-- Characterization of membership in `ebhAdmissible`. -/
@[local simp, local grind =]
private theorem mem_ebhAdmissible_iff {K : ℕ} {α : ℝ} {e : Fin K → ℝ≥0} {k : ℕ} :
    k ∈ ebhAdmissible K α e ↔
      k ≤ K ∧ (k = 0 ∨
        k ≤ (Finset.univ.filter fun i : Fin K => (K : ℝ) / (α * (k : ℝ)) ≤ (e i : ℝ)).card) := by
  classical
  simp [ebhAdmissible]

/-- The e-BH rejection count `k* = max {k ≤ K | k = 0 ∨ |{i | K / (α k) ≤ e i}| ≥ k}`. -/
noncomputable def ebhCount (K : ℕ) (α : ℝ) (e : Fin K → ℝ≥0) : ℕ :=
  (ebhAdmissible K α e).max' ⟨0, zero_mem_ebhAdmissible K α e⟩

/-- The e-BH rejection set: empty when `ebhCount K α e = 0`, and otherwise all `i : Fin K` with
`(K : ℝ) / (α * ebhCount K α e) ≤ e i`. -/
noncomputable def ebhReject (K : ℕ) (α : ℝ) (e : Fin K → ℝ≥0) : Finset (Fin K) :=
  open Classical in
  let k := ebhCount K α e
  if k = 0 then ∅
  else Finset.univ.filter fun i : Fin K => (K : ℝ) / (α * (k : ℝ)) ≤ (e i : ℝ)

/-- `ebhCount K α e` is always a member of `ebhAdmissible K α e`. -/
theorem ebhCount_mem_ebhAdmissible (K : ℕ) (α : ℝ) (e : Fin K → ℝ≥0) :
    ebhCount K α e ∈ ebhAdmissible K α e :=
  Finset.max'_mem _ _

/-- `ebhCount K α e ≤ K`. -/
theorem ebhCount_le (K : ℕ) (α : ℝ) (e : Fin K → ℝ≥0) : ebhCount K α e ≤ K :=
  (mem_ebhAdmissible_iff.mp (ebhCount_mem_ebhAdmissible K α e)).1

scoped grind_pattern ebhCount_le => ebhCount K α e

/-- Any admissible `k ≤ K` satisfies `k ≤ ebhCount K α e`. -/
theorem le_ebhCount_of_mem {K : ℕ} {α : ℝ} {e : Fin K → ℝ≥0} {k : ℕ}
    (hk : k ∈ ebhAdmissible K α e) : k ≤ ebhCount K α e :=
  Finset.le_max' _ k hk

/-- For `K = 0`, `ebhCount 0 α e = 0`. -/
@[simp, scoped grind =]
theorem ebhCount_zero (α : ℝ) (e : Fin 0 → ℝ≥0) : ebhCount 0 α e = 0 :=
  Nat.eq_zero_of_le_zero (ebhCount_le 0 α e)

/-- For `K = 0`, `ebhReject 0 α e = ∅`. -/
@[simp, scoped grind =]
theorem ebhReject_zero (α : ℝ) (e : Fin 0 → ℝ≥0) : ebhReject 0 α e = ∅ := by
  classical
  simp [ebhReject]

/-- For all-zero e-values with `K > 0` and `α > 0`, `ebhCount K α 0 = 0`. -/
@[simp, scoped grind =]
theorem ebhCount_zero_e {K : ℕ} {α : ℝ} (hK : 0 < K) (hα : 0 < α) :
    ebhCount K α (fun _ => 0) = 0 := by
  have hmem := mem_ebhAdmissible_iff.mp (ebhCount_mem_ebhAdmissible K α (fun _ => 0))
  rcases hmem.2 with h0 | hle
  · exact h0
  · by_contra hne
    have hk_pos : (0 : ℝ) < (ebhCount K α (fun _ => 0) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hfilt : (Finset.univ.filter fun i : Fin K =>
        (K : ℝ) / (α * (ebhCount K α (fun _ => 0) : ℝ)) ≤ ((0 : ℝ≥0) : ℝ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _
      simp only [NNReal.coe_zero]
      exact (div_pos hK_pos (mul_pos hα hk_pos)).not_ge
    rw [hfilt, Finset.card_empty] at hle
    exact hne (Nat.eq_zero_of_le_zero hle)

/-- For all-zero e-values with `K > 0` and `α > 0`, `ebhReject K α 0 = ∅`. -/
@[simp, scoped grind =]
theorem ebhReject_zero_e {K : ℕ} {α : ℝ} (hK : 0 < K) (hα : 0 < α) :
    ebhReject K α (fun _ => 0) = ∅ := by
  classical
  simp [ebhReject, ebhCount_zero_e hK hα]

/-- **Exact rejection cardinality:** for every `α > 0`,
`(ebhReject K α e).card = ebhCount K α e`. -/
@[scoped grind =]
theorem ebhReject_card {K : ℕ} {α : ℝ} (hα : 0 < α) (e : Fin K → ℝ≥0) :
    (ebhReject K α e).card = ebhCount K α e := by
  classical
  set k := ebhCount K α e
  by_cases hk : k = 0
  · simp [ebhReject, k, hk]
  · have hR : ebhReject K α e =
        Finset.univ.filter fun i : Fin K => (K : ℝ) / (α * (k : ℝ)) ≤ (e i : ℝ) := by
      simp [ebhReject, k, hk]
    rw [hR]
    set R := Finset.univ.filter fun i : Fin K => (K : ℝ) / (α * (k : ℝ)) ≤ (e i : ℝ)
    have hk_le : k ≤ R.card :=
      (mem_ebhAdmissible_iff.mp (ebhCount_mem_ebhAdmissible K α e)).2.resolve_left hk
    refine le_antisymm ?_ hk_le
    have hR_le_K : R.card ≤ K := by
      simpa using Finset.card_le_univ R
    have hR_adm : R.card ∈ ebhAdmissible K α e := by
      refine mem_ebhAdmissible_iff.mpr ⟨hR_le_K, Or.inr ?_⟩
      refine Finset.card_le_card fun i hi => ?_
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ i, le_trans ?_ hi.2⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hle_R : (k : ℝ) ≤ (R.card : ℝ) := Nat.cast_le.mpr hk_le
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg K) (mul_pos hα hk_pos)
        (mul_le_mul_of_nonneg_left hle_R hα.le)
    exact le_ebhCount_of_mem hR_adm

/-- Membership characterization for a nonempty e-BH rejection set. -/
theorem mem_ebhReject_iff {K : ℕ} {α : ℝ} {e : Fin K → ℝ≥0} (hk : ebhCount K α e ≠ 0) (i : Fin K) :
    i ∈ ebhReject K α e ↔ (K : ℝ) / (α * (ebhCount K α e : ℝ)) ≤ (e i : ℝ) := by
  classical
  simp [ebhReject, hk]

/-- Monotonicity of `ebhCount` in the e-value vector `e`. -/
theorem ebhCount_mono_e {K : ℕ} {α : ℝ} {e₁ e₂ : Fin K → ℝ≥0} (h : ∀ i, e₁ i ≤ e₂ i) :
    ebhCount K α e₁ ≤ ebhCount K α e₂ := by
  refine le_ebhCount_of_mem (mem_ebhAdmissible_iff.mpr ?_)
  have h1 := mem_ebhAdmissible_iff.mp (ebhCount_mem_ebhAdmissible K α e₁)
  refine ⟨h1.1, h1.2.imp_right fun hle => hle.trans (Finset.card_le_card fun i hi => ?_)⟩
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨Finset.mem_univ i, hi.2.trans (NNReal.coe_le_coe.mpr (h i))⟩

/-- Monotonicity of `ebhReject` in the e-value vector `e` (`α > 0`). -/
theorem ebhReject_mono_e {K : ℕ} {α : ℝ} (hα : 0 < α) {e₁ e₂ : Fin K → ℝ≥0}
    (h : ∀ i, e₁ i ≤ e₂ i) : ebhReject K α e₁ ⊆ ebhReject K α e₂ := by
  intro i hi
  by_cases hk1 : ebhCount K α e₁ = 0
  · classical
    simp [ebhReject, hk1] at hi
  · have hle : ebhCount K α e₁ ≤ ebhCount K α e₂ := ebhCount_mono_e h
    have hk2 : ebhCount K α e₂ ≠ 0 := by omega
    rw [mem_ebhReject_iff hk1] at hi
    rw [mem_ebhReject_iff hk2]
    have hthresh : (K : ℝ) / (α * (ebhCount K α e₂ : ℝ)) ≤
        (K : ℝ) / (α * (ebhCount K α e₁ : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg K)
        (mul_pos hα (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk1)))
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hα.le)
    exact hthresh.trans (hi.trans (NNReal.coe_le_coe.mpr (h i)))

/-- Monotonicity of `ebhCount` in the target FDR level `α`. -/
theorem ebhCount_mono_alpha {K : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂)
    (e : Fin K → ℝ≥0) : ebhCount K α₁ e ≤ ebhCount K α₂ e := by
  refine le_ebhCount_of_mem (mem_ebhAdmissible_iff.mpr ?_)
  have h1 := mem_ebhAdmissible_iff.mp (ebhCount_mem_ebhAdmissible K α₁ e)
  refine ⟨h1.1, ?_⟩
  rcases h1.2 with h0 | hle
  · exact Or.inl h0
  · by_cases hk : ebhCount K α₁ e = 0
    · exact Or.inl hk
    · refine Or.inr (hle.trans (Finset.card_le_card fun i hi => ?_))
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ i, le_trans ?_ hi.2⟩
      have hk_pos : (0 : ℝ) < (ebhCount K α₁ e : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg K) (mul_pos hα₁ hk_pos)
        (mul_le_mul_of_nonneg_right hα hk_pos.le)

/-- Monotonicity of `ebhReject` in the target FDR level `α`. -/
theorem ebhReject_mono_alpha {K : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂)
    (e : Fin K → ℝ≥0) : ebhReject K α₁ e ⊆ ebhReject K α₂ e := by
  intro i hi
  by_cases hk1 : ebhCount K α₁ e = 0
  · classical
    simp [ebhReject, hk1] at hi
  · have hle : ebhCount K α₁ e ≤ ebhCount K α₂ e := ebhCount_mono_alpha hα₁ hα e
    have hk2 : ebhCount K α₂ e ≠ 0 := by omega
    rw [mem_ebhReject_iff hk1] at hi
    rw [mem_ebhReject_iff hk2]
    have hk1_pos : (0 : ℝ) < (ebhCount K α₁ e : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk1)
    have hthresh : (K : ℝ) / (α₂ * (ebhCount K α₂ e : ℝ)) ≤
        (K : ℝ) / (α₁ * (ebhCount K α₁ e : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg K) (mul_pos hα₁ hk1_pos)
        (mul_le_mul hα (Nat.cast_le.mpr hle) hk1_pos.le (hα₁.le.trans hα))
    exact hthresh.trans hi

/-- Permutation invariance of `ebhCount`. -/
theorem ebhCount_comp_equiv {K : ℕ} (α : ℝ) (e : Fin K → ℝ≥0) (σ : Equiv.Perm (Fin K)) :
    ebhCount K α (e ∘ σ) = ebhCount K α e := by
  classical
  have hadm : ebhAdmissible K α (e ∘ σ) = ebhAdmissible K α e := by
    ext k
    simp only [mem_ebhAdmissible_iff, Function.comp_apply]
    have hcard :
        (Finset.univ.filter fun i : Fin K => (K : ℝ) / (α * (k : ℝ)) ≤ (e (σ i) : ℝ)).card =
          (Finset.univ.filter fun i : Fin K => (K : ℝ) / (α * (k : ℝ)) ≤ (e i : ℝ)).card :=
      Finset.card_bij (fun i _ => σ i) (fun i hi => by simpa using hi)
        (fun _ _ _ _ h => σ.injective h) (fun j hj => ⟨σ.symm j, by simpa using hj, by simp⟩)
    rw [hcard]
  simp [ebhCount, hadm]

/-- Permutation equivariance of `ebhReject`: `i ∈ ebhReject K α (e ∘ σ) ↔ σ i ∈ ebhReject K α e`. -/
theorem mem_ebhReject_comp_equiv {K : ℕ} (α : ℝ) (e : Fin K → ℝ≥0) (σ : Equiv.Perm (Fin K))
    (i : Fin K) : i ∈ ebhReject K α (e ∘ σ) ↔ σ i ∈ ebhReject K α e := by
  classical
  by_cases hk : ebhCount K α e = 0
  · simp [ebhReject, ebhCount_comp_equiv, hk]
  · have hk' : ebhCount K α (e ∘ σ) ≠ 0 := by rwa [ebhCount_comp_equiv]
    rw [mem_ebhReject_iff hk', mem_ebhReject_iff hk, ebhCount_comp_equiv, Function.comp_apply]

end Procedure

/-! ### FDP, FDR, and Wang–Ramdas Arbitrary-Dependence FDR Control -/

section FDRControl

/-- False Discovery Proportion `|R ∩ N₀| / max(1, |R|)` for null set `N₀` and rejection set `R`. -/
@[expose]
noncomputable def fdp {K : ℕ} (N₀ R : Finset (Fin K)) : ℝ :=
  ((R ∩ N₀).card : ℝ) / (max 1 R.card : ℝ)

/-- False Discovery Rate `𝔼_P[FDP(N₀, R)]` of a random rejection set `R : Ω → Finset (Fin K)`. -/
@[expose]
noncomputable def fdr {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    (N₀ : Finset (Fin K)) (R : Ω → Finset (Fin K)) : ℝ :=
  ∫ ω, fdp N₀ (R ω) ∂P

/-- `fdp N₀ ∅ = 0`. -/
@[simp, scoped grind =]
theorem fdp_empty {K : ℕ} (N₀ : Finset (Fin K)) : fdp N₀ ∅ = 0 := by
  simp [fdp]

/-- `fdp N₀ R` is always nonnegative. -/
theorem fdp_nonneg {K : ℕ} (N₀ R : Finset (Fin K)) : 0 ≤ fdp N₀ R := by
  dsimp only [fdp]
  positivity

scoped grind_pattern fdp_nonneg => fdp N₀ R

/-- `fdp N₀ R ≤ 1`. -/
theorem fdp_le_one {K : ℕ} (N₀ R : Finset (Fin K)) : fdp N₀ R ≤ 1 := by
  dsimp only [fdp]
  have hden : (0 : ℝ) < (max 1 R.card : ℕ) := by positivity
  rw [div_le_one (by exact_mod_cast hden)]
  have h1 : (R ∩ N₀).card ≤ R.card := Finset.card_le_card Finset.inter_subset_left
  have h2 : R.card ≤ max 1 R.card := le_max_right 1 R.card
  exact_mod_cast h1.trans h2

scoped grind_pattern fdp_le_one => fdp N₀ R

/-- When `R` is nonempty, `fdp N₀ R = |R ∩ N₀| / |R|`. -/
@[scoped grind =]
theorem fdp_of_nonempty {K : ℕ} (N₀ : Finset (Fin K)) {R : Finset (Fin K)} (hR : R.Nonempty) :
    fdp N₀ R = ((R ∩ N₀).card : ℝ) / (R.card : ℝ) := by
  have h1 : (1 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hR.card_pos
  simp [fdp, max_eq_right h1]

/-- On `R = Finset.univ` with `K > 0`, `fdp N₀ Finset.univ = |N₀| / K`. -/
@[simp, scoped grind =]
theorem fdp_univ {K : ℕ} (hK : 0 < K) (N₀ : Finset (Fin K)) :
    fdp N₀ Finset.univ = (N₀.card : ℝ) / (K : ℝ) := by
  have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  simp [fdp, max_eq_right h1]

/-- **Deterministic Wang–Ramdas FDP inequality** (Wang & Ramdas 2022, Proof of Theorem 2):
for every `K ≥ 1`, `α > 0`, null subset `N₀ : Finset (Fin K)`, and e-value vector `e : Fin K → ℝ≥0`,
`fdp N₀ (ebhReject K α e) ≤ (α / K) * ∑ i ∈ N₀, e i`. -/
theorem fdp_ebhReject_le {K : ℕ} (hK : 0 < K) {α : ℝ} (hα : 0 < α) (N₀ : Finset (Fin K))
    (e : Fin K → ℝ≥0) :
    fdp N₀ (ebhReject K α e) ≤ (α / (K : ℝ)) * ∑ i ∈ N₀, (e i : ℝ) := by
  set R := ebhReject K α e
  set k := ebhCount K α e
  by_cases hk : k = 0
  · have hR0 : R = ∅ := by classical simp [R, ebhReject, k, hk]
    rw [hR0, fdp_empty]
    exact mul_nonneg (div_nonneg hα.le (Nat.cast_nonneg K))
      (Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _)
  · have hcard : R.card = k := ebhReject_card hα e
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hR_ne : R.Nonempty := Finset.card_pos.mp (hcard.symm ▸ Nat.pos_of_ne_zero hk)
    rw [fdp_of_nonempty N₀ hR_ne, hcard]
    have hterm (i : Fin K) (hi : i ∈ R ∩ N₀) :
        (1 : ℝ) / (k : ℝ) ≤ (α / (K : ℝ)) * (e i : ℝ) := by
      have hiR : i ∈ R := (Finset.mem_inter.mp hi).1
      have hge : (K : ℝ) / (α * (k : ℝ)) ≤ (e i : ℝ) := (mem_ebhReject_iff hk i).mp hiR
      rw [div_le_iff₀ (mul_pos hα hk_pos)] at hge
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hk_pos hK_pos]
      nlinarith
    calc ((R ∩ N₀).card : ℝ) / (k : ℝ)
        = ∑ _i ∈ R ∩ N₀, ((1 : ℝ) / (k : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ i ∈ R ∩ N₀, ((α / (K : ℝ)) * (e i : ℝ)) := Finset.sum_le_sum hterm
      _ ≤ ∑ i ∈ N₀, ((α / (K : ℝ)) * (e i : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => by positivity
      _ = (α / (K : ℝ)) * ∑ i ∈ N₀, (e i : ℝ) := (Finset.mul_sum _ _ _).symm

scoped grind_pattern fdp_ebhReject_le => fdp N₀ (ebhReject K α e)

/-- The event `{e | k ∈ ebhAdmissible K α e}` is Borel measurable on `Fin K → ℝ≥0`. -/
private theorem measurableSet_mem_ebhAdmissible (K : ℕ) (α : ℝ) (k : ℕ) :
    MeasurableSet {e : Fin K → ℝ≥0 | k ∈ ebhAdmissible K α e} := by
  classical
  by_cases hkK : k ≤ K
  · by_cases hk0 : k = 0
    · have heq : {e : Fin K → ℝ≥0 | k ∈ ebhAdmissible K α e} = Set.univ := by
        ext e; simp [hk0]
      rw [heq]; exact MeasurableSet.univ
    · have hcard_meas : Measurable (fun e : Fin K → ℝ≥0 =>
          ((Finset.univ.filter fun i : Fin K =>
            (K : ℝ) / (α * (k : ℝ)) ≤ (e i : ℝ)).card : ℕ)) := by
        have hsum : (fun e : Fin K → ℝ≥0 =>
            (Finset.univ.filter fun i : Fin K => (K : ℝ) / (α * (k : ℝ)) ≤ (e i : ℝ)).card) =
            fun e => ∑ i : Fin K, if (K : ℝ) / (α * (k : ℝ)) ≤ (e i : ℝ) then 1 else 0 := by
          ext e; rw [Finset.card_filter]
        rw [hsum]
        refine Finset.measurable_sum Finset.univ fun i _ => ?_
        have hset : MeasurableSet {e : Fin K → ℝ≥0 | (K : ℝ) / (α * (k : ℝ)) ≤ (e i : ℝ)} :=
          measurableSet_le measurable_const
            (NNReal.continuous_coe.measurable.comp (measurable_pi_apply i))
        exact Measurable.ite hset measurable_const measurable_const
      have heq : {e : Fin K → ℝ≥0 | k ∈ ebhAdmissible K α e} =
          {e : Fin K → ℝ≥0 | k ≤ (Finset.univ.filter fun i : Fin K =>
            (K : ℝ) / (α * (k : ℝ)) ≤ (e i : ℝ)).card} := by
        ext e; simp [mem_ebhAdmissible_iff, hkK, hk0]
      rw [heq]
      exact hcard_meas (measurableSet_Ici (a := k))
  · have heq : {e : Fin K → ℝ≥0 | k ∈ ebhAdmissible K α e} = ∅ := by
      ext e; simp [mem_ebhAdmissible_iff, hkK]
    rw [heq]; exact MeasurableSet.empty

/-- The level set `{e | ebhCount K α e = k}` is Borel measurable on `Fin K → ℝ≥0`. -/
theorem measurableSet_ebhCount_eq (K : ℕ) (α : ℝ) (k : ℕ) :
    MeasurableSet {e : Fin K → ℝ≥0 | ebhCount K α e = k} := by
  classical
  have heq : {e : Fin K → ℝ≥0 | ebhCount K α e = k} =
      {e | k ∈ ebhAdmissible K α e} ∩
        ⋂ m ∈ Finset.Ioc k K, {e | m ∉ ebhAdmissible K α e} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ioc]
    refine ⟨fun h => ⟨h ▸ ebhCount_mem_ebhAdmissible K α e, fun m hm hadm =>
      not_lt_of_ge (h ▸ le_ebhCount_of_mem hadm) hm.1⟩, fun ⟨hadm, hnone⟩ => ?_⟩
    refine le_antisymm ?_ (le_ebhCount_of_mem hadm)
    by_contra! hlt
    exact hnone (ebhCount K α e) ⟨hlt, ebhCount_le K α e⟩ (ebhCount_mem_ebhAdmissible K α e)
  rw [heq]
  exact (measurableSet_mem_ebhAdmissible K α k).inter
    (MeasurableSet.biInter (Set.to_countable _) fun m _ =>
      (measurableSet_mem_ebhAdmissible K α m).compl)

/-- The e-BH FDP function `e ↦ fdp N₀ (ebhReject K α e)` is Borel measurable on `Fin K → ℝ≥0`. -/
theorem measurable_fdp_ebhReject (K : ℕ) {α : ℝ} (hα : 0 < α) (N₀ : Finset (Fin K)) :
    Measurable (fun e : Fin K → ℝ≥0 => fdp N₀ (ebhReject K α e)) := by
  classical
  have hfn : (fun e : Fin K → ℝ≥0 => fdp N₀ (ebhReject K α e)) =
      fun e => ∑ k ∈ Finset.Icc 1 K,
        {e' | ebhCount K α e' = k}.indicator
          (fun e' => (((Finset.univ.filter fun i : Fin K =>
            (K : ℝ) / (α * (k : ℝ)) ≤ (e' i : ℝ)) ∩ N₀).card : ℝ) / (k : ℝ)) e := by
    ext e
    by_cases hk : ebhCount K α e = 0
    · have hR0 : ebhReject K α e = ∅ := by simp [ebhReject, hk]
      rw [hR0, fdp_empty]
      symm
      refine Finset.sum_eq_zero fun k hk_mem => ?_
      have hk_ne : ebhCount K α e ≠ k := by
        rw [hk]
        exact (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk_mem).1).symm
      simp [Set.indicator_of_notMem, hk_ne]
    · have hk_mem : ebhCount K α e ∈ Finset.Icc 1 K :=
        Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk, ebhCount_le K α e⟩
      rw [Finset.sum_eq_single (ebhCount K α e) (fun k _ hne => by
        simp [Set.indicator_of_notMem, Ne.symm hne]) (fun h => absurd hk_mem h)]
      rw [Set.indicator_of_mem rfl]
      have hcard := ebhReject_card hα e
      have hR_ne : (ebhReject K α e).Nonempty :=
        Finset.card_pos.mp (hcard.symm ▸ Nat.pos_of_ne_zero hk)
      rw [fdp_of_nonempty N₀ hR_ne, hcard]
      simp [ebhReject, hk]
  rw [hfn]
  refine Finset.measurable_sum (Finset.Icc 1 K) fun k _ => ?_
  refine Measurable.indicator ?_ (measurableSet_ebhCount_eq K α k)
  have hsum : (fun e : Fin K → ℝ≥0 =>
      (((Finset.univ.filter fun i : Fin K =>
        (K : ℝ) / (α * (k : ℝ)) ≤ (e i : ℝ)) ∩ N₀).card : ℝ)) =
      fun e => ∑ i ∈ N₀, if (K : ℝ) / (α * (k : ℝ)) ≤ (e i : ℝ) then (1 : ℝ) else 0 := by
    ext e
    have hfilt : (Finset.univ.filter fun i : Fin K =>
        (K : ℝ) / (α * (k : ℝ)) ≤ (e i : ℝ)) ∩ N₀ =
        N₀.filter fun i : Fin K => (K : ℝ) / (α * (k : ℝ)) ≤ (e i : ℝ) := by
      ext i; simp [and_comm]
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  exact (hsum.symm ▸ Finset.measurable_sum N₀ fun i _ => Measurable.ite
    (measurableSet_le measurable_const
      (NNReal.continuous_coe.measurable.comp (measurable_pi_apply i)))
    measurable_const measurable_const).div_const (k : ℝ)

/-- **Wang–Ramdas Arbitrary-Dependence FDR Control Theorem (real expectation form)**
(Wang & Ramdas 2022, JRSS-B, Theorem 2): for ANY joint probability measure `P` (with ZERO
independence or PRDS assumptions), `K ≥ 1`, `α > 0`, and null set `N₀ : Finset (Fin K)` where
every null coordinate `i ∈ N₀` has expectation `∫ ω, (E ω i : ℝ) ∂P ≤ 1`,
`fdr P N₀ (fun ω => ebhReject K α (E ω)) ≤ (N₀.card / K) * α`. -/
theorem fdr_ebhReject_le_of_integral_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {K : ℕ} (hK : 0 < K) {α : ℝ} (hα : 0 < α) (N₀ : Finset (Fin K))
    {E : Ω → Fin K → ℝ≥0} (hEm : ∀ i : Fin K, AEMeasurable (fun ω => E ω i) P)
    (hint : ∀ i ∈ N₀, Integrable (fun ω => (E ω i : ℝ)) P)
    (hmean : ∀ i ∈ N₀, ∫ ω, (E ω i : ℝ) ∂P ≤ 1) :
    fdr P N₀ (fun ω => ebhReject K α (E ω)) ≤ ((N₀.card : ℝ) / (K : ℝ)) * α := by
  have hfdp_m : AEMeasurable (fun ω => fdp N₀ (ebhReject K α (E ω))) P :=
    (measurable_fdp_ebhReject K hα N₀).comp_aemeasurable (aemeasurable_pi_iff.mpr hEm)
  have hfdp_int : Integrable (fun ω => fdp N₀ (ebhReject K α (E ω))) P :=
    Integrable.of_mem_Icc 0 1 hfdp_m (ae_of_all _ fun ω => ⟨fdp_nonneg _ _, fdp_le_one _ _⟩)
  have hrhs_int : Integrable (fun ω => (α / (K : ℝ)) * ∑ i ∈ N₀, (E ω i : ℝ)) P :=
    (integrable_finsetSum N₀ hint).const_mul (α / (K : ℝ))
  calc fdr P N₀ (fun ω => ebhReject K α (E ω))
      ≤ ∫ ω, (α / (K : ℝ)) * ∑ i ∈ N₀, (E ω i : ℝ) ∂P :=
        integral_mono hfdp_int hrhs_int fun ω => fdp_ebhReject_le hK hα N₀ (E ω)
    _ = (α / (K : ℝ)) * ∑ i ∈ N₀, ∫ ω, (E ω i : ℝ) ∂P := by
        rw [integral_const_mul, integral_finsetSum N₀ hint]
    _ ≤ (α / (K : ℝ)) * ∑ _i ∈ N₀, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hmean) (by positivity)
    _ = ((N₀.card : ℝ) / (K : ℝ)) * α := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]; ring

/-- **Wang–Ramdas Arbitrary-Dependence FDR Control Theorem (`IsEVariable` form)**
(Wang & Ramdas 2022, JRSS-B, Theorem 2): for ANY joint probability measure `P` (ZERO independence
or PRDS assumptions), `K ≥ 1`, `α > 0`, and null set `N₀ : Finset (Fin K)` where every null
coordinate `i ∈ N₀` is a valid e-variable `IsEVariable {P} (fun ω => (E ω i : ℝ≥0∞))`,
`fdr P N₀ (fun ω => ebhReject K α (E ω)) ≤ (N₀.card / K) * α`. -/
theorem fdr_ebhReject_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {K : ℕ} (hK : 0 < K) {α : ℝ} (hα : 0 < α) (N₀ : Finset (Fin K))
    {E : Ω → Fin K → ℝ≥0} (hEm : ∀ i : Fin K, AEMeasurable (fun ω => E ω i) P)
    (hE : ∀ i ∈ N₀, IsEVariable {P} (fun ω => (E ω i : ℝ≥0∞))) :
    fdr P N₀ (fun ω => ebhReject K α (E ω)) ≤ ((N₀.card : ℝ) / (K : ℝ)) * α := by
  have hint (i : Fin K) (hi : i ∈ N₀) : Integrable (fun ω => (E ω i : ℝ)) P := by
    have h := (hE i hi).toReal_isRealEVariable.integrable (Set.mem_singleton P)
    simpa only [ENNReal.coe_toReal] using h
  have hmean (i : Fin K) (hi : i ∈ N₀) : ∫ ω, (E ω i : ℝ) ∂P ≤ 1 := by
    have h := (hE i hi).toReal_isRealEVariable.integral_le_one (Set.mem_singleton P)
    simpa only [ENNReal.coe_toReal] using h
  exact fdr_ebhReject_le_of_integral_le_one hK hα N₀ hEm hint hmean

/-- **Wang–Ramdas FDR control at level `α`:** `fdr P N₀ (fun ω => ebhReject K α (E ω)) ≤ α`. -/
theorem fdr_ebhReject_le_alpha {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {K : ℕ} (hK : 0 < K) {α : ℝ} (hα : 0 < α) (N₀ : Finset (Fin K))
    {E : Ω → Fin K → ℝ≥0} (hEm : ∀ i : Fin K, AEMeasurable (fun ω => E ω i) P)
    (hE : ∀ i ∈ N₀, IsEVariable {P} (fun ω => (E ω i : ℝ≥0∞))) :
    fdr P N₀ (fun ω => ebhReject K α (E ω)) ≤ α := by
  have hcard : (N₀.card : ℝ) ≤ (K : ℝ) := by
    have h : N₀.card ≤ K := by simpa using Finset.card_le_univ N₀
    exact_mod_cast h
  have hratio : (N₀.card : ℝ) / (K : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hK)).mpr hcard
  exact (fdr_ebhReject_le hK hα N₀ hEm hE).trans (by nlinarith)

end FDRControl

/-! ### Exact tightness and non-vacuity witnesses -/

section TightnessWitnesses

/-- Bernoulli probability mass function on `Bool` assigning mass `α` to `true` and `1 - α` to
`false`. -/
@[expose]
noncomputable def bernoulliBoolPMF (α : ℝ≥0) (hα1 : α ≤ 1) : PMF Bool :=
  ⟨fun b => if b then (α : ℝ≥0∞) else ENNReal.ofReal (1 - (α : ℝ)), by
    have hsum : (∑ b : Bool, if b then (α : ℝ≥0∞) else ENNReal.ofReal (1 - (α : ℝ))) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hαR : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add α.coe_nonneg (sub_nonneg.mpr hαR)]
      simp
    exact hsum ▸ hasSum_fintype _⟩

/-- `bernoulliBoolPMF α hα1 true = α`. -/
@[simp, scoped grind =]
theorem bernoulliBoolPMF_true (α : ℝ≥0) (hα1 : α ≤ 1) :
    bernoulliBoolPMF α hα1 true = (α : ℝ≥0∞) := rfl

/-- `bernoulliBoolPMF α hα1 false = ENNReal.ofReal (1 - α)`. -/
@[simp, scoped grind =]
theorem bernoulliBoolPMF_false (α : ℝ≥0) (hα1 : α ≤ 1) :
    bernoulliBoolPMF α hα1 false = ENNReal.ofReal (1 - (α : ℝ)) := rfl

/-- **Exact tightness witness 1 (comonotonic / perfect positive dependence):** for every `K ≥ 1`,
`α ∈ (0, 1]`, and null set `N₀ : Finset (Fin K)`, on `Bool` with `bernoulliBoolPMF α hα1` and
`E true i = 1 / α`, `E false i = 0`, every coordinate is a valid e-variable and the e-BH FDR
attains the Wang–Ramdas upper bound `((N₀.card : ℝ) / K) * α` with exact equality. -/
theorem ebh_fdr_tight_comonotonic {K : ℕ} (hK : 0 < K) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (N₀ : Finset (Fin K)) :
    let P : Measure Bool := (bernoulliBoolPMF α hα1).toMeasure
    let E : Bool → Fin K → ℝ≥0 := fun b _ => if b then α⁻¹ else 0
    (∀ i : Fin K, IsEVariable {P} (fun b => (E b i : ℝ≥0∞))) ∧
      fdr P N₀ (fun b => ebhReject K (α : ℝ) (E b)) = ((N₀.card : ℝ) / (K : ℝ)) * (α : ℝ) := by
  intro P E
  have hαR : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα0
  have hEvar (i : Fin K) : IsEVariable {P} (fun b => (E b i : ℝ≥0∞)) := by
    refine ⟨fun _ _ => (measurable_of_countable _).aemeasurable, fun Q hQ => ?_⟩
    obtain rfl : Q = P := Set.mem_singleton_iff.mp hQ
    rw [lintegral_fintype, Fintype.sum_bool]
    simp only [P, E, ↓reduceIte, Bool.false_eq_true, ENNReal.coe_zero, zero_mul, add_zero,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), bernoulliBoolPMF_true,
      ENNReal.coe_inv hα0.ne', ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hα0.ne')
        ENNReal.coe_ne_top, le_rfl]
  have hcount_true : ebhCount K (α : ℝ) (E true) = K := by
    refine le_antisymm (ebhCount_le K (α : ℝ) (E true)) (le_ebhCount_of_mem ?_)
    refine mem_ebhAdmissible_iff.mpr ⟨le_rfl, Or.inr ?_⟩
    have hfilt : (Finset.univ.filter fun i : Fin K =>
        (K : ℝ) / ((α : ℝ) * (K : ℝ)) ≤ (E true i : ℝ)) = Finset.univ := by
      ext i
      have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
      simp only [mem_filter, mem_univ, true_and, E, ↓reduceIte, NNReal.coe_inv]
      rw [mul_comm (α : ℝ), ← div_div, div_self hK_ne, one_div, iff_true]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hrej_true : ebhReject K (α : ℝ) (E true) = Finset.univ := by
    classical
    ext i
    rw [mem_ebhReject_iff (hcount_true.symm ▸ hK.ne'), hcount_true]
    have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
    simp only [E, ↓reduceIte, NNReal.coe_inv, mem_univ, iff_true]
    rw [mul_comm (α : ℝ), ← div_div, div_self hK_ne, one_div]
  have hrej_false : ebhReject K (α : ℝ) (E false) = ∅ := by
    simpa [E] using ebhReject_zero_e hK hαR
  refine ⟨hEvar, ?_⟩
  rw [fdr, PMF.integral_eq_sum, Fintype.sum_bool, hrej_true, hrej_false, fdp_univ hK, fdp_empty]
  simp only [bernoulliBoolPMF_true, ENNReal.coe_toReal, smul_eq_mul, mul_zero, add_zero]
  ring

/-- Probability mass function on `Fin (K + 1)` placing mass `α / K` on each `Fin.castSucc j`
(`j : Fin K`) and remaining mass `1 - α` on `Fin.last K`. -/
@[expose]
noncomputable def disjointTightPMF {K : ℕ} (hK : 0 < K) (α : ℝ≥0) (hα1 : α ≤ 1) :
    PMF (Fin (K + 1)) :=
  ⟨Fin.lastCases (ENNReal.ofReal (1 - (α : ℝ))) (fun _ => (α : ℝ≥0∞) / (K : ℝ≥0∞)), by
    have hsum : (∑ x : Fin (K + 1),
        Fin.lastCases (motive := fun _ => ℝ≥0∞) (ENNReal.ofReal (1 - (α : ℝ)))
          (fun _ => (α : ℝ≥0∞) / (K : ℝ≥0∞)) x) = 1 := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hαR : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
      rw [ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hK.ne') (ENNReal.natCast_ne_top K),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add α.coe_nonneg (sub_nonneg.mpr hαR)]
      simp
    exact hsum ▸ hasSum_fintype _⟩

/-- `disjointTightPMF hK α hα1 (Fin.castSucc j) = α / K`. -/
@[simp, scoped grind =]
theorem disjointTightPMF_castSucc {K : ℕ} (hK : 0 < K) (α : ℝ≥0) (hα1 : α ≤ 1) (j : Fin K) :
    disjointTightPMF hK α hα1 (Fin.castSucc j) = (α : ℝ≥0∞) / (K : ℝ≥0∞) := by
  change Fin.lastCases (motive := fun _ => ℝ≥0∞) (ENNReal.ofReal (1 - (α : ℝ)))
    (fun _ => (α : ℝ≥0∞) / (K : ℝ≥0∞)) (Fin.castSucc j) = _
  exact Fin.lastCases_castSucc j

/-- `disjointTightPMF hK α hα1 (Fin.last K) = ENNReal.ofReal (1 - α)`. -/
@[simp, scoped grind =]
theorem disjointTightPMF_last {K : ℕ} (hK : 0 < K) (α : ℝ≥0) (hα1 : α ≤ 1) :
    disjointTightPMF hK α hα1 (Fin.last K) = ENNReal.ofReal (1 - (α : ℝ)) := by
  change Fin.lastCases (motive := fun _ => ℝ≥0∞) (ENNReal.ofReal (1 - (α : ℝ)))
    (fun _ => (α : ℝ≥0∞) / (K : ℝ≥0∞)) (Fin.last K) = _
  exact Fin.lastCases_last

/-- On a single-spike e-value vector `e i = K / α` at `i = j` and `0` elsewhere, e-BH rejects
precisely `{j}`. -/
theorem ebhReject_single_atom {K : ℕ} (hK : 0 < K) {α : ℝ≥0} (hα0 : 0 < α) (j : Fin K) :
    ebhReject K (α : ℝ) (fun i => if i = j then (K : ℝ≥0) / α else 0) = {j} := by
  classical
  have hαR : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα0
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let e : Fin K → ℝ≥0 := fun i => if i = j then (K : ℝ≥0) / α else 0
  change ebhReject K (α : ℝ) e = {j}
  have hcount1 : ebhCount K (α : ℝ) e = 1 := by
    refine le_antisymm ?_ (le_ebhCount_of_mem (mem_ebhAdmissible_iff.mpr ⟨hK, Or.inr ?_⟩))
    · by_cases hk0 : ebhCount K (α : ℝ) e = 0
      · omega
      · have hmem := mem_ebhAdmissible_iff.mp (ebhCount_mem_ebhAdmissible K (α : ℝ) e)
        have hle := hmem.2.resolve_left hk0
        refine hle.trans (le_trans (Finset.card_le_card (t := {j}) fun i hi => ?_) (by simp))
        rw [mem_filter] at hi
        by_contra hij
        have hne : i ≠ j := by simpa using hij
        have hk_pos : (0 : ℝ) < (ebhCount K (α : ℝ) e : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        have h0 := hi.2
        simp only [e, hne, ↓reduceIte, NNReal.coe_zero] at h0
        exact (div_pos hKR (mul_pos hαR hk_pos)).not_ge h0
    · refine (show ({j} : Finset (Fin K)).card = 1 by simp).symm.trans_le
        (Finset.card_le_card fun i hi => ?_)
      obtain rfl : i = j := Finset.mem_singleton.mp hi
      simp [e, NNReal.coe_div]
  ext i
  rw [mem_ebhReject_iff (by omega), hcount1, mem_singleton]
  by_cases hij : i = j
  · subst hij; simp [e, NNReal.coe_div]
  · simp only [e, hij, ↓reduceIte, NNReal.coe_zero, Nat.cast_one, mul_one, iff_false, not_le]
    exact div_pos hKR hαR

/-- **Exact tightness witness 2 (mutually exclusive / adversarial negative dependence):** for every
`K ≥ 1`, `α ∈ (0, 1]`, and null set `N₀ : Finset (Fin K)`, on `Fin (K + 1)` with
`disjointTightPMF hK α hα1` (where `E (Fin.castSucc j) i = K / α` for `i = j` and `0` otherwise,
and `E (Fin.last K) = 0`), every coordinate is a valid e-variable and the e-BH FDR again attains
`((N₀.card : ℝ) / K) * α` with exact equality. -/
theorem ebh_fdr_tight_disjoint {K : ℕ} (hK : 0 < K) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (N₀ : Finset (Fin K)) :
    let P : Measure (Fin (K + 1)) := (disjointTightPMF hK α hα1).toMeasure
    let E : Fin (K + 1) → Fin K → ℝ≥0 :=
      Fin.lastCases (fun _ => 0) (fun j i => if i = j then (K : ℝ≥0) / α else 0)
    (∀ i : Fin K, IsEVariable {P} (fun x => (E x i : ℝ≥0∞))) ∧
      fdr P N₀ (fun x => ebhReject K (α : ℝ) (E x)) = ((N₀.card : ℝ) / (K : ℝ)) * (α : ℝ) := by
  classical
  intro P E
  have hαR : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα0
  refine ⟨fun i => ?_, ?_⟩
  · refine ⟨fun _ _ => (measurable_of_countable _).aemeasurable, fun Q hQ => ?_⟩
    obtain rfl : Q = P := Set.mem_singleton_iff.mp hQ
    rw [lintegral_fintype, Fin.sum_univ_castSucc]
    have hlast : (E (Fin.last K) i : ℝ≥0∞) * P {Fin.last K} = 0 := by simp [E]
    rw [hlast, add_zero]
    have hsingle : (∑ j : Fin K, (E (Fin.castSucc j) i : ℝ≥0∞) * P {Fin.castSucc j}) =
        (E (Fin.castSucc i) i : ℝ≥0∞) * P {Fin.castSucc i} :=
      Finset.sum_eq_single i (fun j _ hji => by simp [E, Ne.symm hji])
        (fun h => absurd (mem_univ i) h)
    rw [hsingle, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp only [E, Fin.lastCases_castSucc, ↓reduceIte, disjointTightPMF_castSucc,
      ENNReal.coe_div hα0.ne', ENNReal.coe_natCast]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc (α : ℝ≥0∞)⁻¹,
      ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hα0.ne') ENNReal.coe_ne_top, one_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hK.ne') (ENNReal.natCast_ne_top K)]
  · have hrej_last : ebhReject K (α : ℝ) (E (Fin.last K)) = ∅ := by
      simpa [E] using ebhReject_zero_e hK hαR
    rw [fdr, PMF.integral_eq_sum, Fin.sum_univ_castSucc, hrej_last, fdp_empty, smul_zero, add_zero]
    have hterm (j : Fin K) :
        (disjointTightPMF hK α hα1 (Fin.castSucc j)).toReal •
            fdp N₀ (ebhReject K (α : ℝ) (E (Fin.castSucc j))) =
          if j ∈ N₀ then (α : ℝ) / (K : ℝ) else 0 := by
      have hrej : ebhReject K (α : ℝ) (E (Fin.castSucc j)) = {j} := by
        simpa [E] using ebhReject_single_atom hK hα0 j
      rw [hrej, smul_eq_mul, fdp_of_nonempty N₀ (Finset.singleton_nonempty j)]
      simp only [disjointTightPMF_castSucc, ENNReal.toReal_div, ENNReal.coe_toReal,
        ENNReal.toReal_natCast, Finset.card_singleton, Nat.cast_one, div_one]
      by_cases hj : j ∈ N₀ <;> simp [hj]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring

end TightnessWitnesses

/-! ### Inline concrete witness -/

private example :
    let hα1 : (1 / 10 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
    let P : Measure Bool := (bernoulliBoolPMF (1 / 10 : ℝ≥0) hα1).toMeasure
    let E : Bool → Fin 4 → ℝ≥0 := fun b _ => if b then (1 / 10 : ℝ≥0)⁻¹ else 0
    fdr P Finset.univ (fun b => ebhReject 4 (1 / 10 : ℝ) (E b)) = 1 / 10 := by
  have hα0 : (0 : ℝ≥0) < (1 / 10 : ℝ≥0) := by rw [← NNReal.coe_lt_coe]; norm_num
  have hα1 : (1 / 10 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  have h := (ebh_fdr_tight_comonotonic (K := 4) (by norm_num) hα0 hα1 Finset.univ).2
  norm_num at h ⊢
  exact h

end Cslib.Probability.AnytimeValid
