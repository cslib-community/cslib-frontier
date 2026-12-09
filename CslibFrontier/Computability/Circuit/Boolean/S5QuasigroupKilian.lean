/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.SL2F4CayleyMixing
public import CslibFrontier.Foundations.GroupTheory.SymmetricTranspositionGap
public import CslibFrontier.Foundations.RepresentationTheory.GroupL2Convolution
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import CslibFrontier.Probability.PMF.Map
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Involution-Twisted `S₅`-Quasigroup `Q_{ψ_bal}`: Exponential Kilian Mixing and Non-Isotopy

This module unconditionally formalizes the involution-twisted `S₅`-quasigroup `Q_{ψ_bal}`
([Barrington1989]; Kilian (1988)), hooking directly onto `Cslib.SymmetricTranspositionGap`,
`Cslib.convPow`, `Cslib.groupConv`, `Cslib.l2Inner`, and `Cslib.Probability.PMF.uniformOfFintype`:

1. **Balanced involution `ψ_bal` and defect walk `μ`:** `psiBal` is an involution on
   `S5 := Equiv.Perm (Fin 5)` moving `60` elements and fixing `60` elements. The defect law
   `defectDist` of `ψ_bal(u) * u⁻¹` is supported on `{1} ∪ (C_{(2)} \ {(0 1)})` with exact masses,
   self-adjoint and positive semidefinite convolution operator `T_μ := groupConv defectDist`,
   exact single-step sign annihilation `T_μ(sgn) = 0`, and Rayleigh / `L²` contraction `41 / 45`
   on `1⊥` via Dirichlet comparison against `Cslib.SymmetricTranspositionGap.sum_swapDirichlet_ge`.
2. **Exponential Kilian TV mixing and `L²` contraction:** Telescoping the pinned-endpoint Kilian
   randomization `kilianAct r σ` reduces `kilianQPsiPMF σ` to the `(m - 1)`-fold `defectDist`
   random walk, proving `dist (kilianQPsiPMF σ) (uniformOfFintype S5) ≤ (√119 / 2)(41 / 45)^(m - 1)`
   (with explicit `< 1` witness at `m = 21`) and `L²` contraction `≤ (41 / 45)^(2(m - 1)) ‖φ‖₂²`
   for the Kilian average `kilianAvg φ` of every mean-zero observable `φ`.
3. **`m`-wise independence and all-subset sign-product orthogonality:** Every single-coordinate
   update `s ↦ qPsi (Function.update σ j s)` is bijective (`qPsi_update_bijective`), yielding exact
   uniformity and independence of `qPsi σ` from every subset `J` of size `≤ m`
   (`card_filter_qPsi_and_restrict_eq`). Moreover, the balanced readout `phiStar = phi0 ∘ psiBal`
   has zero correlation with `∏_{i ∈ I} sgn(σ i)` for every `I ⊆ Fin (m + 1)`.
4. **Albert's non-isotopy theorem:** For all `m ≥ 2` (word length `m + 1 ≥ 3`), no group `H` and
   bijections `f_0, ..., f_m, h : S₅ ≃ H` make `qPsi` isotopic to `(m + 1)`-ary multiplication
   in `H` (`qPsi_not_group_isotopic`).
5. **Transition subgroup and identity-padding projection:** The transition subgroup
   `Γ := ⟨L_σ : σ ∈ S₅⟩ ≤ Perm S₅` lies inside `alternatingGroup S5` and has order `|Γ| ≥ 960`,
   while identity padding recovers iterated `S₅` multiplication (`qPsi_padId_eq_wordProd`).
6. **Untwisted Kilian controls:** Without `psiBal`, `wordProd (kilianAct r σ) = wordProd σ`
   identically with TV distance frozen at `119 / 120`, while omitting any single coordinate `j`
   of `kilianAct r σ` gives a bijection on `Fin m → S₅` (exact marginal uniformity).

## Main definitions

* `Cslib.S5QuasigroupKilian.S5`: abbreviation for `Equiv.Perm (Fin 5)`.
* `Cslib.S5QuasigroupKilian.psiBal`: balanced involution on `S₅` swapping `u ↔ u * (0 1)` on `60`
  elements.
* `Cslib.S5QuasigroupKilian.wordProd`: iterated product `σ 0 * ⋯ * σ m` in `S₅`.
* `Cslib.S5QuasigroupKilian.qPsi`: involution-twisted `S₅`-quasigroup `Q_{ψ_bal}`.
* `Cslib.S5QuasigroupKilian.kilianAct`: pinned-endpoint Kilian randomization
  `(r · σ)_i = r_{i-1} * σ_i * r_i⁻¹`.
* `Cslib.S5QuasigroupKilian.defectDist`: pushforward distribution `μ` of `ψ_bal(u) * u⁻¹`.
* `Cslib.S5QuasigroupKilian.kilianQPsiPMF`: `PMF` of `Q_{ψ_bal}(r · σ)` for uniform `r`.
* `Cslib.S5QuasigroupKilian.kilianAvg`: Kilian average `K_φ(σ) = 𝔼_r [φ (Q_{ψ_bal}(r · σ))]`.
* `Cslib.S5QuasigroupKilian.padId`: identity-padding map for `NC¹` projection.
* `Cslib.S5QuasigroupKilian.phi0`, `Cslib.S5QuasigroupKilian.phiStar`: balanced `(3 4)`-invariant
  readout and its `ψ_bal`-twist.
* `Cslib.S5QuasigroupKilian.psiBalEquiv`, `Cslib.S5QuasigroupKilian.leftStep`,
  `Cslib.S5QuasigroupKilian.transitionGroup`: transition permutations `L_σ(s) = ψ_bal(s * σ)` and
  generated subgroup `Γ ≤ Perm S₅`.

## Main results

* `Cslib.S5QuasigroupKilian.psiBal_invol`, `Cslib.S5QuasigroupKilian.card_psiBal_moved`,
  `Cslib.S5QuasigroupKilian.card_psiBal_fixed`: involution and `60`/`60` balance of `psiBal`.
* `Cslib.S5QuasigroupKilian.sum_defectDist`, `Cslib.S5QuasigroupKilian.sum_defectDist_mul`,
  `Cslib.S5QuasigroupKilian.convStar_defectDist`,
  `Cslib.S5QuasigroupKilian.l2Inner_groupConv_defectDist_nonneg`,
  `Cslib.S5QuasigroupKilian.groupConv_defectDist_sign`: exact defect law, self-adjointness,
  positivity, and sign annihilation `T_μ(sgn) = 0`.
* `Cslib.S5QuasigroupKilian.rayleigh_defectDist_le`,
  `Cslib.S5QuasigroupKilian.l2Inner_groupConv_defectDist_le`: `41 / 45` spectral contraction.
* `Cslib.S5QuasigroupKilian.kilianQPsiPMF_toReal_eq_convPow`,
  `Cslib.S5QuasigroupKilian.kilian_qPsi_mixing`,
  `Cslib.S5QuasigroupKilian.kilian_qPsi_mixing_lt_one_m21`,
  `Cslib.S5QuasigroupKilian.kilianAvg_l2_sq_le`: Kilian telescoping walk, exponential TV mixing,
  and `L²` contraction of `K_φ`.
* `Cslib.S5QuasigroupKilian.qPsi_update_bijective`,
  `Cslib.S5QuasigroupKilian.card_filter_qPsi_and_restrict_eq`,
  `Cslib.S5QuasigroupKilian.sum_phiStar_eq_zero`,
  `Cslib.S5QuasigroupKilian.sum_phiStar_qPsi_mul_prod_sign_eq_zero`: `m`-wise independence and
  all-subset sign-product orthogonality.
* `Cslib.S5QuasigroupKilian.qPsi_not_group_isotopic`: Albert's non-isotopy theorem for `m ≥ 2`.
* `Cslib.S5QuasigroupKilian.transitionGroup_le_alternatingGroup`,
  `Cslib.S5QuasigroupKilian.card_transitionGroup_ge`,
  `Cslib.S5QuasigroupKilian.qPsi_padId_eq_wordProd`: `Γ ≤ A₁₂₀`, `|Γ| ≥ 960`, and identity padding.
* `Cslib.S5QuasigroupKilian.wordProd_kilianAct`,
  `Cslib.S5QuasigroupKilian.dist_kilian_wordProd_uniform`,
  `Cslib.S5QuasigroupKilian.kilianAct_omit_bijective`: untwisted Kilian invariance, frozen `119/120`
  TV distance, and exact `m`-wise marginal uniformity on `(m + 1)`-letter words.
-/

public section

namespace Cslib.S5QuasigroupKilian

open Equiv Finset Cslib Cslib.SymmetricTranspositionGap Cslib.Probability.PMF

/-! ### Section 1: Core definitions, involution balance, and `41 / 45` defect-walk spectral gap -/

/-- Canonical symmetric group `S₅ = Equiv.Perm (Fin 5)`. -/
abbrev S5 := Equiv.Perm (Fin 5)

/-- Balanced involution `ψ_bal : S₅ → S₅` swapping `u ↔ u · (0 1)` on the `60`-element set
`{u | u 4 ∈ {0, 1} ∨ (u 4 = 4 ∧ u 3 ∈ {0, 1})}`. -/
@[expose] def psiBal (u : S5) : S5 :=
  if u 4 == 0 || u 4 == 1 || (u 4 == 4 && (u 3 == 0 || u 3 == 1)) then u * swap 0 1 else u

/-- Iterated `S₅` word product `σ 0 * ⋯ * σ m`. -/
@[expose] def wordProd {m : ℕ} : (Fin (m + 1) → S5) → S5 :=
  Nat.rec (motive := fun k => (Fin (k + 1) → S5) → S5)
    (fun σ => σ 0)
    (fun _ ih σ => ih (fun i => σ i.castSucc) * σ (Fin.last _))
    m

/-- Involution-twisted `S₅`-quasigroup `Q_{ψ_bal} : S₅^{m+1} → S₅`. -/
@[expose] def qPsi {m : ℕ} : (Fin (m + 1) → S5) → S5 :=
  Nat.rec (motive := fun k => (Fin (k + 1) → S5) → S5)
    (fun σ => σ 0)
    (fun _ ih σ => psiBal (ih (fun i => σ i.castSucc) * σ (Fin.last _)))
    m

/-- Base case of `wordProd`: `wordProd σ = σ 0` on length-`1` tuples. -/
@[simp] theorem wordProd_zero (σ : Fin 1 → S5) : wordProd σ = σ 0 := rfl

/-- Successor step of `wordProd`: `wordProd σ = wordProd (init σ) * σ (last)`. -/
@[simp] theorem wordProd_succ {m : ℕ} (σ : Fin (m + 2) → S5) :
    wordProd σ = wordProd (fun i => σ i.castSucc) * σ (Fin.last (m + 1)) := rfl

/-- Base case of `qPsi`: `qPsi σ = σ 0` on length-`1` tuples. -/
@[simp] theorem qPsi_zero (σ : Fin 1 → S5) : qPsi σ = σ 0 := rfl

/-- Successor step of `qPsi`: `qPsi σ = psiBal (qPsi (init σ) * σ (last))`. -/
@[simp] theorem qPsi_succ {m : ℕ} (σ : Fin (m + 2) → S5) :
    qPsi σ = psiBal (qPsi (fun i => σ i.castSucc) * σ (Fin.last (m + 1))) := rfl

/-- Pinned-endpoint Kilian randomization `(r · σ)_i = r_{i-1} * σ_i * r_i⁻¹`. -/
@[expose] def kilianAct {m : ℕ} (r : Fin m → S5) (σ : Fin (m + 1) → S5) : Fin (m + 1) → S5 :=
  fun i => (if h : 0 < i.val then r ⟨i.val - 1, by omega⟩ else 1) * σ i *
    (if h : i.val < m then (r ⟨i.val, h⟩)⁻¹ else 1)

/-- Pushforward distribution `μ` of `ψ_bal(u) * u⁻¹` under `u ~ Unif(S₅)`. -/
@[expose] noncomputable def defectDist (z : S5) : ℝ :=
  (#(univ.filter fun u : S5 => psiBal u * u⁻¹ = z) : ℝ) / 120

/-- Distribution of `Q_{ψ_bal}(r · σ)` under `r ~ Unif(S₅^m)`. -/
@[expose] noncomputable def kilianQPsiPMF {m : ℕ} (σ : Fin (m + 1) → S5) : PMF S5 :=
  (uniformOfFintype (Fin m → S5)).map fun r => qPsi (kilianAct r σ)

/-- Kilian average `K_φ(σ) = 𝔼_{r ~ Unif(S₅^m)} [φ (Q_{ψ_bal}(r · σ))]`. -/
@[expose] noncomputable def kilianAvg {m : ℕ} (φ : S5 → ℝ) (σ : Fin (m + 1) → S5) : ℝ :=
  (∑ r : Fin m → S5, φ (qPsi (kilianAct r σ))) / (Fintype.card (Fin m → S5) : ℝ)

/-- Identity-padding embedding `Fin (k + 1) → S₅` into `Fin (2 * k + 3) → S₅`. -/
@[expose] def padId {k : ℕ} (σ : Fin (k + 1) → S5) : Fin (2 * k + 3) → S5 :=
  fun i => if h : i.val % 2 = 1 then σ ⟨i.val / 2, by omega⟩ else 1

/-- Balanced `(3 4)`-invariant test bit `φ̃_0 : S₅ → {-1, +1}`. -/
@[expose] def phi0 (u : S5) : ℝ :=
  if u 0 == 0 || u 0 == 1 || (u 0 == 2 && (u 1 == 0 || u 1 == 1)) then 1 else -1

/-- Twisted readout `φ̃_* = φ̃_0 ∘ ψ_bal : S₅ → {-1, +1}`. -/
@[expose] def phiStar (u : S5) : ℝ := phi0 (psiBal u)

/-- `psiBal` is an involution on `S₅`. -/
theorem psiBal_invol (u : S5) : psiBal (psiBal u) = u := by
  unfold psiBal
  split_ifs with h1 h2
  · rw [mul_assoc, swap_mul_self, mul_one]
  · simp only [Perm.mul_apply, (by decide : swap (0 : Fin 5) 1 4 = 4),
      (by decide : swap (0 : Fin 5) 1 3 = 3)] at h2
    exact absurd h1 h2
  · rfl

/-- `psiBal` packaged as an involution in `Equiv.Perm S5`. -/
@[expose] def psiBalEquiv : Perm S5 :=
  ⟨psiBal, psiBal, psiBal_invol, psiBal_invol⟩

/-- Left-multiplication-twisted transition `L_σ(s) = ψ_bal(s * σ)` in `Perm S5`. -/
@[expose] def leftStep (σ : S5) : Perm S5 :=
  (Equiv.mulRight σ).trans psiBalEquiv

/-- Transition subgroup `Γ = ⟨L_σ : σ ∈ S₅⟩ ≤ Perm S5`. -/
@[expose] def transitionGroup : Subgroup (Perm S5) :=
  Subgroup.closure (Set.range leftStep)

/-- `psiBal` moves exactly `60` elements of `S₅`. -/
theorem card_psiBal_moved : (univ.filter fun u : S5 => psiBal u ≠ u).card = 60 := by decide

/-- `psiBal` fixes exactly `60` elements of `S₅`. -/
theorem card_psiBal_fixed : (univ.filter fun u : S5 => psiBal u = u).card = 60 := by decide

private theorem defect_inv_all (u : S5) : (psiBal u * u⁻¹)⁻¹ = psiBal u * u⁻¹ := by
  unfold psiBal; split_ifs
  · simp only [_root_.mul_inv_rev, inv_inv, swap_inv, mul_assoc]
  · rw [mul_inv_cancel, inv_one]

private theorem defect_mem_supp (u : S5) :
    psiBal u * u⁻¹ ∈ ({1, swap 0 2, swap 0 3, swap 1 2, swap 1 3,
      swap 0 4, swap 1 4, swap 2 3, swap 2 4, swap 3 4} : Finset S5) := by
  unfold psiBal
  split_ifs with h
  · have hconj : u * swap 0 1 * u⁻¹ = swap (u 0) (u 1) := by
      refine Equiv.ext fun x => ?_
      obtain ⟨y, rfl⟩ := u.surjective x
      simp only [Perm.mul_apply, swap_apply_def]
      rw [show u⁻¹ (u y) = y from u.symm_apply_apply y]
      simp only [u.injective.eq_iff]
      split_ifs <;> rfl
    rw [hconj]
    have hne : u 0 ≠ u 1 := u.injective.ne (by decide)
    have hnot01 : ¬((u 0 = 0 ∧ u 1 = 1) ∨ (u 0 = 1 ∧ u 1 = 0)) := fun hpair => by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      have hmem (k : Fin 5) (hk : u k = 0 ∨ u k = 1) : k = 0 ∨ k = 1 := by
        rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hk with hu | hu
        · exact Or.inl (u.injective (hu.trans h0.symm))
        · exact Or.inr (u.injective (hu.trans h1.symm))
        · exact Or.inr (u.injective (hu.trans h1.symm))
        · exact Or.inl (u.injective (hu.trans h0.symm))
      rcases h with h4 | ⟨_, h3⟩
      · exact absurd (hmem 4 h4) (by decide)
      · exact absurd (hmem 3 h3) (by decide)
    have hsw : ∀ a b : Fin 5, a ≠ b → ¬((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) →
        swap a b ∈ ({1, swap 0 2, swap 0 3, swap 1 2, swap 1 3,
          swap 0 4, swap 1 4, swap 2 3, swap 2 4, swap 3 4} : Finset S5) := by decide
    exact hsw (u 0) (u 1) hne hnot01
  · rw [mul_inv_cancel]; decide

private theorem cnt_1 : (univ.filter fun u : S5 => psiBal u * u⁻¹ = 1).card = 60 := by decide
private theorem cnt_02 : (univ.filter fun u : S5 => psiBal u * u⁻¹ = swap 0 2).card = 6 := by decide
private theorem cnt_03 : (univ.filter fun u : S5 => psiBal u * u⁻¹ = swap 0 3).card = 6 := by decide
private theorem cnt_12 : (univ.filter fun u : S5 => psiBal u * u⁻¹ = swap 1 2).card = 6 := by decide
private theorem cnt_13 : (univ.filter fun u : S5 => psiBal u * u⁻¹ = swap 1 3).card = 6 := by decide
private theorem cnt_04 : (univ.filter fun u : S5 => psiBal u * u⁻¹ = swap 0 4).card = 4 := by decide
private theorem cnt_14 : (univ.filter fun u : S5 => psiBal u * u⁻¹ = swap 1 4).card = 4 := by decide
private theorem cnt_23 :
    (univ.filter fun u : S5 => psiBal u * u⁻¹ = swap 2 3).card = 12 := by decide
private theorem cnt_24 : (univ.filter fun u : S5 => psiBal u * u⁻¹ = swap 2 4).card = 8 := by decide
private theorem cnt_34 : (univ.filter fun u : S5 => psiBal u * u⁻¹ = swap 3 4).card = 8 := by decide

/-- Exact expectation formula for `defectDist`, certifying its support `{1} ∪ (C_{(2)} \ {(0 1)})`
and exact probability masses `1/2`, `1/20` (4x), `1/30` (2x), `1/10` (1x), `1/15` (2x). -/
theorem sum_defectDist_mul (f : S5 → ℝ) :
    ∑ z : S5, defectDist z * f z =
      (1 / 2) * f 1 + (1 / 20) * (f (swap 0 2) + f (swap 0 3) + f (swap 1 2) + f (swap 1 3)) +
      (1 / 30) * (f (swap 0 4) + f (swap 1 4)) + (1 / 10) * f (swap 2 3) +
      (1 / 15) * (f (swap 2 4) + f (swap 3 4)) := by
  let S : Finset S5 := {1, swap 0 2, swap 0 3, swap 1 2, swap 1 3, swap 0 4, swap 1 4,
    swap 2 3, swap 2 4, swap 3 4}
  have h0 : ∀ z ∈ univ, z ∉ S → defectDist z * f z = 0 := fun z _ hz => by
    have he : (univ.filter fun u : S5 => psiBal u * u⁻¹ = z) = ∅ :=
      filter_eq_empty_iff.mpr fun u _ heq => hz (heq ▸ defect_mem_supp u)
    simp only [defectDist, he, card_empty, Nat.cast_zero, zero_div, zero_mul]
  rw [← sum_subset (subset_univ S) h0]
  have hne : (1 : S5) ∉ ({swap 0 2, swap 0 3, swap 1 2, swap 1 3, swap 0 4, swap 1 4,
      swap 2 3, swap 2 4, swap 3 4} : Finset S5) := by decide
  simp only [S, sum_insert hne,
    sum_insert (by decide : swap 0 2 ∉ ({swap 0 3, swap 1 2, swap 1 3, swap 0 4, swap 1 4,
      swap 2 3, swap 2 4, swap 3 4} : Finset S5)),
    sum_insert (by decide : swap 0 3 ∉ ({swap 1 2, swap 1 3, swap 0 4, swap 1 4,
      swap 2 3, swap 2 4, swap 3 4} : Finset S5)),
    sum_insert (by decide : swap 1 2 ∉ ({swap 1 3, swap 0 4, swap 1 4,
      swap 2 3, swap 2 4, swap 3 4} : Finset S5)),
    sum_insert (by decide : swap 1 3 ∉ ({swap 0 4, swap 1 4, swap 2 3, swap 2 4, swap 3 4} :
      Finset S5)),
    sum_insert (by decide : swap 0 4 ∉ ({swap 1 4, swap 2 3, swap 2 4, swap 3 4} : Finset S5)),
    sum_insert (by decide : swap 1 4 ∉ ({swap 2 3, swap 2 4, swap 3 4} : Finset S5)),
    sum_insert (by decide : swap 2 3 ∉ ({swap 2 4, swap 3 4} : Finset S5)),
    sum_insert (by decide : swap 2 4 ∉ ({swap 3 4} : Finset S5)),
    sum_singleton, defectDist, cnt_1, cnt_02, cnt_03, cnt_12, cnt_13, cnt_04, cnt_14, cnt_23,
    cnt_24, cnt_34]
  norm_num; ring

/-- `defectDist` has total probability mass `1`. -/
theorem sum_defectDist : ∑ z : S5, defectDist z = 1 := by
  have h := sum_defectDist_mul (fun _ => 1)
  simp only [mul_one] at h; linarith

/-- `defectDist` is symmetric (`convStar defectDist = defectDist`), so `groupConv defectDist`
is self-adjoint on `L²(S₅)`. -/
theorem convStar_defectDist : convStar defectDist = defectDist := funext fun z => by
  simp only [convStar, star_trivial, defectDist]
  have hset : (univ.filter fun u : S5 => psiBal u * u⁻¹ = z⁻¹) =
      (univ.filter fun u : S5 => psiBal u * u⁻¹ = z) := by
    ext u; simp only [mem_filter, mem_univ, true_and]
    conv_lhs => rw [← defect_inv_all u]
    exact inv_inj
  rw [hset]

private theorem l2Inner_T_expand (u : S5 → ℝ) :
    l2Inner (groupConv defectDist u) u =
      ∑ z : S5, defectDist z * ((∑ x : S5, u (z⁻¹ * x) * u x) / 120) := by
  have hcard : (Fintype.card S5 : ℝ) = 120 := by norm_num [Fintype.card_perm]
  simp only [l2Inner, convInner, hcard, star_trivial, div_eq_inv_mul, groupConv, sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun z => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun _ => by ring

private theorem swap_inner_pair (a b : Fin 5) (u : S5 → ℝ) :
    (∑ x : S5, u ((swap a b)⁻¹ * x) * u x) / 120 = l2Inner u u - swapDirichlet (swap a b) u ∧
    (∑ x : S5, u ((swap a b)⁻¹ * x) * u x) / 120 =
      (∑ x : S5, (u (swap a b * x) + u x) ^ 2) / 240 - l2Inner u u := by
  have hcard : (Fintype.card S5 : ℝ) = 120 := by norm_num [Fintype.card_perm]
  rw [swap_inv]
  have h1 := swapDirichlet_eq_l2Inner_sub (swap a b) u
  rw [hcard] at h1
  have hsq : ∑ x : S5, (u (swap a b * x)) ^ 2 = ∑ x : S5, (u x) ^ 2 :=
    Fintype.sum_equiv (Equiv.mulLeft (swap a b)) _ _ fun _ => rfl
  have he2 : ∑ x : S5, (u (swap a b * x) + u x) ^ 2 =
      2 * ∑ x : S5, (u x) ^ 2 + 2 * ∑ x : S5, u (swap a b * x) * u x := by
    have : ∑ x : S5, (u (swap a b * x) + u x) ^ 2 = (∑ x : S5, (u (swap a b * x)) ^ 2) +
        (∑ x : S5, (u x) ^ 2) + 2 * ∑ x : S5, u (swap a b * x) * u x := by
      simp only [← sum_add_distrib, mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, hsq]; ring
  have huu : l2Inner u u = (∑ x : S5, (u x) ^ 2) / 120 := by
    simp only [l2Inner, convInner, hcard, star_trivial, div_eq_inv_mul]
    exact congrArg (fun s : ℝ => (120 : ℝ)⁻¹ * s) (Fintype.sum_congr _ _ fun _ => (sq _).symm)
  exact ⟨by linarith, by rw [huu]; linarith⟩

/-- `groupConv defectDist` is positive semidefinite on `L²(S₅)`. -/
theorem l2Inner_groupConv_defectDist_nonneg (u : S5 → ℝ) :
    0 ≤ l2Inner (groupConv defectDist u) u := by
  have hcard : (Fintype.card S5 : ℝ) = 120 := by norm_num [Fintype.card_perm]
  have h1 : (∑ x : S5, u ((1 : S5)⁻¹ * x) * u x) / 120 = l2Inner u u := by
    simp only [inv_one, one_mul, l2Inner, convInner, hcard, star_trivial, div_eq_inv_mul]
  rw [l2Inner_T_expand, sum_defectDist_mul, h1]
  simp only [(swap_inner_pair _ _ u).2]
  have hnn (τ : S5) : 0 ≤ (∑ x : S5, (u (τ * x) + u x) ^ 2) / 240 := by positivity
  linarith [hnn (swap 0 2), hnn (swap 0 3), hnn (swap 1 2), hnn (swap 1 3),
    hnn (swap 0 4), hnn (swap 1 4), hnn (swap 2 3), hnn (swap 2 4), hnn (swap 3 4)]

/-- Exact single-step sign annihilation: `T_μ(sgn) = 0`. -/
theorem groupConv_defectDist_sign (x : S5) :
    groupConv defectDist (fun y => ((Perm.sign y : ℤ) : ℝ)) x = 0 := by
  simp only [groupConv]
  rw [sum_defectDist_mul]
  have hsw (a b : Fin 5) (hab : a ≠ b) :
      ((Perm.sign ((swap a b)⁻¹ * x) : ℤ) : ℝ) = -((Perm.sign x : ℤ) : ℝ) := by
    rw [swap_inv, map_mul, Perm.sign_swap hab]; push_cast; ring
  simp only [inv_one, one_mul, hsw 0 2 (by decide), hsw 0 3 (by decide), hsw 1 2 (by decide),
    hsw 1 3 (by decide), hsw 0 4 (by decide), hsw 1 4 (by decide), hsw 2 3 (by decide),
    hsw 2 4 (by decide), hsw 3 4 (by decide)]
  ring

private theorem dirichlet_conj_le (u : S5 → ℝ) (a b : S5) (hab : a * b * a = swap 0 1) :
    swapDirichlet (swap 0 1) u ≤ 6 * swapDirichlet a u + 3 * swapDirichlet b u := by
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ univ) => show (u (swap 0 1 * x) - u x) ^ 2 ≤
      3 * ((u (a * (b * (a * x))) - u (b * (a * x))) ^ 2 +
        (u (b * (a * x)) - u (a * x)) ^ 2 + (u (a * x) - u x) ^ 2) by
    rw [← hab, mul_assoc, mul_assoc]
    nlinarith [sq_nonneg (u (a * (b * (a * x))) - 2 * u (b * (a * x)) + u (a * x)),
      sq_nonneg (u (a * (b * (a * x))) - 3 * u (a * x) + 2 * u x)]
  have h1 : ∑ x, (u (a * (b * (a * x))) - u (b * (a * x))) ^ 2 = ∑ x, (u (a * x) - u x) ^ 2 :=
    Fintype.sum_equiv (Equiv.mulLeft (b * a)) _ _ fun _ => by simp only [coe_mulLeft, mul_assoc]
  have h2 : ∑ x, (u (b * (a * x)) - u (a * x)) ^ 2 = ∑ x, (u (b * x) - u x) ^ 2 :=
    Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun _ => rfl
  have hcard : (Fintype.card S5 : ℝ) = 120 := by norm_num [Fintype.card_perm]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, h1, h2] at hsum
  unfold swapDirichlet; rw [hcard]; linarith

/-- **Dirichlet-comparison Rayleigh spectral gap:** for every `u ∈ 1⊥`,
`⟨T_μ u, u⟩_{L²} ≤ (41 / 45) ‖u‖₂²`. -/
theorem rayleigh_defectDist_le {u : S5 → ℝ} (hu : ∑ x : S5, u x = 0) :
    l2Inner (groupConv defectDist u) u ≤ (41 / 45 : ℝ) * l2Inner u u := by
  have hcard : (Fintype.card S5 : ℝ) = 120 := by norm_num [Fintype.card_perm]
  have h1 : (∑ x : S5, u ((1 : S5)⁻¹ * x) * u x) / 120 = l2Inner u u := by
    simp only [inv_one, one_mul, l2Inner, convInner, hcard, star_trivial, div_eq_inv_mul]
  have hd : l2Inner u u - l2Inner (groupConv defectDist u) u =
      (1 / 20) * (swapDirichlet (swap 0 2) u + swapDirichlet (swap 0 3) u +
        swapDirichlet (swap 1 2) u + swapDirichlet (swap 1 3) u) +
      (1 / 30) * (swapDirichlet (swap 0 4) u + swapDirichlet (swap 1 4) u) +
      (1 / 10) * swapDirichlet (swap 2 3) u +
      (1 / 15) * (swapDirichlet (swap 2 4) u + swapDirichlet (swap 3 4) u) := by
    rw [l2Inner_T_expand, sum_defectDist_mul, h1]
    simp only [(swap_inner_pair _ _ u).1]; ring
  have hg := sum_swapDirichlet_ge (n := 5) (by decide) hu
  rw [Fin.sum_univ_five] at hg
  have h0 : (univ.filter fun j : Fin 5 => (0 : Fin 5) < j) = {1, 2, 3, 4} := by decide
  have h1' : (univ.filter fun j : Fin 5 => (1 : Fin 5) < j) = {2, 3, 4} := by decide
  have h2 : (univ.filter fun j : Fin 5 => (2 : Fin 5) < j) = {3, 4} := by decide
  have h3 : (univ.filter fun j : Fin 5 => (3 : Fin 5) < j) = {4} := by decide
  have h4 : (univ.filter fun j : Fin 5 => (4 : Fin 5) < j) = ∅ := by decide
  rw [h0, h1', h2, h3, h4] at hg
  simp only [sum_insert (by decide : (1 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
    sum_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
    sum_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))),
    sum_singleton, sum_empty, Nat.cast_ofNat] at hg
  let C := dirichlet_conj_le u
  linarith [C (swap 0 2) (swap 1 2) (by decide), C (swap 1 2) (swap 0 2) (by decide),
    C (swap 0 3) (swap 1 3) (by decide), C (swap 1 3) (swap 0 3) (by decide),
    C (swap 0 4) (swap 1 4) (by decide), C (swap 1 4) (swap 0 4) (by decide),
    swapDirichlet_nonneg (swap 2 3) u, swapDirichlet_nonneg (swap 2 4) u,
    swapDirichlet_nonneg (swap 3 4) u]

private theorem cs_from_quad {a b d : ℝ} (ha0 : 0 ≤ a)
    (hq : ∀ t s : ℝ, 0 ≤ t ^ 2 * a + 2 * t * s * d + s ^ 2 * b) : d ^ 2 ≤ a * b := by
  rcases ha0.eq_or_lt with ha | ha
  · have := hq (-(b + 1)) (2 * d); rw [← ha] at this ⊢; nlinarith
  · have := hq (-d) a; nlinarith

private theorem le_of_sq_le_mul {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (h : x ^ 2 ≤ y * x) :
    x ≤ y := by
  rcases hx0.eq_or_lt with rfl | hx
  · exact hy0
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact h) hx

/-- **`L²` operator-norm contraction of `T_μ` on `1⊥`:**
`‖T_μ h‖₂² ≤ (41 / 45)² ‖h‖₂²` whenever `∑ x, h x = 0`. -/
theorem l2Inner_groupConv_defectDist_le {h : S5 → ℝ} (hh : ∑ x : S5, h x = 0) :
    l2Inner (groupConv defectDist h) (groupConv defectDist h) ≤
      (41 / 45 : ℝ) ^ 2 * l2Inner h h := by
  let T := groupConv defectDist
  have hcard : (Fintype.card S5 : ℝ) = 120 := by norm_num [Fintype.card_perm]
  have hl2 (f g : S5 → ℝ) : l2Inner f g = (∑ x : S5, f x * g x) / 120 := by
    simp only [l2Inner, convInner, hcard, star_trivial, div_eq_inv_mul]
  have hnn2 (f : S5 → ℝ) : 0 ≤ l2Inner f f := by
    rw [hl2]; exact div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (by norm_num)
  have hTh0 : ∑ x : S5, T h x = 0 := by
    simp only [T, groupConv]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun z _ => ?_
    have hs : ∑ x : S5, h (z⁻¹ * x) = ∑ x : S5, h x :=
      Fintype.sum_equiv (Equiv.mulLeft z⁻¹) _ _ fun _ => rfl
    rw [← mul_sum, hs, hh, mul_zero]
  have hsa : l2Inner (T (T h)) h = l2Inner (T h) (T h) := by
    change l2Inner (groupConv defectDist (T h)) h = l2Inner (T h) (T h)
    rw [l2Inner_groupConv_left, convStar_defectDist]
  have hq (t s : ℝ) : 0 ≤ t ^ 2 * l2Inner (T h) h + 2 * t * s * l2Inner (T h) (T h) +
      s ^ 2 * l2Inner (T (T h)) (T h) := by
    have hp := l2Inner_groupConv_defectDist_nonneg (t • h + s • T h)
    rw [groupConv_add_right, groupConv_smul_right, groupConv_smul_right] at hp
    simp only [hl2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, T] at hsa hp ⊢
    have h1 : ∑ x : S5, (t * T h x + s * T (T h) x) * (t * h x + s * T h x) =
        t ^ 2 * ∑ x, T h x * h x + t * s * ∑ x, T h x * T h x +
        t * s * ∑ x, T (T h) x * h x + s ^ 2 * ∑ x, T (T h) x * T h x := by
      simp only [← sum_add_distrib, mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, show ∑ x, T (T h) x * h x = ∑ x, T h x * T h x by linarith] at hp; linarith
  have hcs : l2Inner (T h) (T h) ^ 2 ≤ l2Inner (T h) h * l2Inner (T (T h)) (T h) :=
    cs_from_quad (l2Inner_groupConv_defectDist_nonneg h) hq
  have hmul : l2Inner (T h) (T h) ^ 2 ≤ (41 / 45 : ℝ) ^ 2 * l2Inner h h * l2Inner (T h) (T h) :=
    (hcs.trans (mul_le_mul (rayleigh_defectDist_le hh) (rayleigh_defectDist_le hTh0)
      (l2Inner_groupConv_defectDist_nonneg _) (mul_nonneg (by norm_num) (hnn2 h)))).trans_eq
      (by ring)
  exact le_of_sq_le_mul (hnn2 (T h)) (mul_nonneg (sq_nonneg _) (hnn2 h)) hmul

private theorem l2Inner_groupConv_convPow_le (t : ℕ) {h : S5 → ℝ} (hh : ∑ x : S5, h x = 0) :
    l2Inner (groupConv (convPow defectDist t) h) (groupConv (convPow defectDist t) h) ≤
      ((41 / 45 : ℝ) ^ t) ^ 2 * l2Inner h h := by
  induction t with
  | zero => rw [convPow_zero, groupConv_one_left]; simp only [pow_zero, one_pow, one_mul, le_refl]
  | succ t ih =>
    have hsum0 : ∑ x : S5, groupConv (convPow defectDist t) h x = 0 := by
      simp only [groupConv]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun z _ => ?_
      have hs : ∑ x : S5, h (z⁻¹ * x) = ∑ x : S5, h x :=
        Fintype.sum_equiv (Equiv.mulLeft z⁻¹) _ _ fun _ => rfl
      rw [← mul_sum, hs, hh, mul_zero]
    rw [show convPow defectDist (t + 1) = groupConv defectDist (convPow defectDist t) by
      rw [Nat.add_comm, ← convPow_add, convPow_one], groupConv_assoc]
    exact ((l2Inner_groupConv_defectDist_le hsum0).trans
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _))).trans_eq (by rw [pow_succ]; ring)

/-! ### Section 2: Kilian telescoping pushforward, exponential TV mixing, and `L²` contraction -/

private theorem uniformOfFintype_map_toReal {α : Type} [Fintype α] [Nonempty α]
    (f : α → S5) (b : S5) :
    (((uniformOfFintype α).map f) b).toReal =
      (∑ a : α, if b = f a then (1 : ℝ) else 0) / Fintype.card α := by
  rw [map_apply_toReal, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp [uniformOfFintype_apply, ENNReal.toReal_inv]

private theorem kilianAct_snoc_step {m : ℕ} (σ : Fin (m + 3) → S5)
    (r' : Fin (m + 1) → S5) (rL : S5) :
    qPsi (kilianAct (Fin.snoc r' rL) σ) =
      psiBal (qPsi (kilianAct r' fun i =>
        if i = Fin.last (m + 1) then σ i.castSucc * rL⁻¹ else σ i.castSucc) *
        (rL * σ (Fin.last (m + 2)))) := by
  have hsnoc {j : ℕ} (hj : j < m + 1) :
      Fin.snoc (α := fun _ => S5) r' rL ⟨j, Nat.lt_succ_of_lt hj⟩ = r' ⟨j, hj⟩ :=
    Fin.snoc_castSucc (α := fun _ => S5) rL r' ⟨j, hj⟩
  rw [qPsi_succ]; congr 1; congr 1
  · congr 1; funext i; simp only [kilianAct]
    by_cases hi : i = Fin.last (m + 1)
    · subst hi
      simp only [↓reduceIte, Fin.val_castSucc, Fin.val_last, Nat.succ_pos, ↓reduceDIte,
        Nat.add_sub_cancel, Nat.lt_succ_self, lt_self_iff_false, mul_one, mul_assoc,
        hsnoc (Nat.lt_succ_self m)]
      exact congrArg (fun x => _ * (_ * x⁻¹)) (Fin.snoc_last (α := fun _ => S5) rL r')
    · have hlt : i.val < m + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
        (fun h => hi (Fin.ext h))
      simp only [hi, ↓reduceIte, Fin.val_castSucc, hlt, Nat.lt_succ_of_lt hlt, ↓reduceDIte]
      congr 1
      · congr 1
        split_ifs with h0
        · exact hsnoc (by omega)
        · rfl
      · exact congrArg Inv.inv (hsnoc hlt)
  · simp only [kilianAct, Fin.val_last, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel,
      lt_self_iff_false, mul_one]
    rw [show (⟨m + 1, Nat.lt_succ_self _⟩ : Fin (m + 2)) = Fin.last (m + 1) from rfl,
      Fin.snoc_last]

private theorem kilianQPsiPMF_toReal_base (σ : Fin 2 → S5) (y : S5) :
    (kilianQPsiPMF σ y).toReal = convPow defectDist 0 (psiBal y * (wordProd σ)⁻¹) := by
  rw [kilianQPsiPMF, uniformOfFintype_map_toReal]
  have hconst (r : Fin 1 → S5) : qPsi (kilianAct r σ) = psiBal (wordProd σ) := by
    simp only [qPsi_succ, qPsi_zero, wordProd_succ, wordProd_zero, kilianAct, Fin.val_zero,
      lt_self_iff_false, ↓reduceDIte, one_mul, Fin.val_last, Nat.lt_succ_self, Nat.sub_self,
      Fin.castSucc_zero, mul_one]
    congr 1; group
  simp only [hconst, sum_const, card_univ, nsmul_eq_mul, convPow_zero]
  have hne : (Fintype.card (Fin 1 → S5) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_div_cancel_left₀ _ hne]
  by_cases hy : y = psiBal (wordProd σ)
  · subst hy; simp only [↓reduceIte, psiBal_invol, mul_inv_cancel, Pi.single_eq_same]
  · have hne1 : psiBal y * (wordProd σ)⁻¹ ≠ 1 := fun h => hy <| by
      have := eq_of_mul_inv_eq_one h; rw [← this, psiBal_invol]
    simp only [hy, ↓reduceIte, Pi.single_eq_of_ne hne1]

private theorem kilianQPsiPMF_toReal_step {m : ℕ}
    (ih : ∀ (σ : Fin (m + 2) → S5) (y : S5),
      (kilianQPsiPMF σ y).toReal = convPow defectDist m (psiBal y * (wordProd σ)⁻¹))
    (σ : Fin (m + 3) → S5) (y : S5) :
    (kilianQPsiPMF σ y).toReal = convPow defectDist (m + 1) (psiBal y * (wordProd σ)⁻¹) := by
  have hcard : (Fintype.card S5 : ℝ) = 120 := by norm_num [Fintype.card_perm]
  let σ' (rL : S5) : Fin (m + 2) → S5 :=
    fun i => if i = Fin.last (m + 1) then σ i.castSucc * rL⁻¹ else σ i.castSucc
  have hwp (rL : S5) : wordProd (σ' rL) = wordProd (fun i => σ i.castSucc) * rL⁻¹ := by
    simp only [wordProd_succ, σ', ↓reduceIte]
    have hinit : (fun i : Fin (m + 1) =>
        if i.castSucc = Fin.last (m + 1) then σ i.castSucc.castSucc * rL⁻¹
        else σ i.castSucc.castSucc) = fun i => σ i.castSucc.castSucc :=
      funext fun i => by simp only [(Fin.castSucc_lt_last i).ne, ↓reduceIte]
    rw [hinit, mul_assoc]
  rw [kilianQPsiPMF, uniformOfFintype_map_toReal,
    ← (Fin.snocEquiv fun _ : Fin (m + 2) => S5).sum_comp, Fintype.sum_prod_type]
  have hcfn : (Fintype.card (Fin (m + 2) → S5) : ℝ) =
      (Fintype.card (Fin (m + 1) → S5) : ℝ) * 120 := by
    simp only [Fintype.card_fun, Fintype.card_fin, pow_succ]; push_cast; rw [hcard]
  rw [hcfn, ← div_div, Finset.sum_div]
  set a := psiBal y * (σ (Fin.last (m + 2)))⁻¹
  have hinner (rL : S5) :
      (∑ r' : Fin (m + 1) → S5,
        if y = qPsi (kilianAct ((Fin.snocEquiv fun _ : Fin (m + 2) => S5) (rL, r')) σ)
        then (1 : ℝ) else 0) / (Fintype.card (Fin (m + 1) → S5) : ℝ) =
      convPow defectDist m (psiBal (a * rL⁻¹) * rL * (wordProd (fun i => σ i.castSucc))⁻¹) := by
    have hcond (r' : Fin (m + 1) → S5) :
        (y = qPsi (kilianAct (Fin.snoc r' rL) σ)) ↔ a * rL⁻¹ = qPsi (kilianAct r' (σ' rL)) := by
      rw [kilianAct_snoc_step σ r' rL]; constructor
      · intro h; dsimp only [a]; rw [h, psiBal_invol]
        change qPsi (kilianAct r' (σ' rL)) * (rL * σ (Fin.last (m + 2))) *
          (σ (Fin.last (m + 2)))⁻¹ * rL⁻¹ = qPsi (kilianAct r' (σ' rL))
        group
      · intro h; rw [← h]; dsimp only [a]; rw [show psiBal y * (σ (Fin.last (m + 2)))⁻¹ *
          rL⁻¹ * (rL * σ (Fin.last (m + 2))) = psiBal y by group, psiBal_invol]
    simp only [Fin.snocEquiv_apply, hcond]
    have hih := ih (σ' rL) (a * rL⁻¹)
    rw [kilianQPsiPMF, uniformOfFintype_map_toReal] at hih
    rw [hih, hwp rL, _root_.mul_inv_rev, inv_inv, ← mul_assoc]
  simp_rw [hinner]
  have hre : ∑ rL : S5, convPow defectDist m
      (psiBal (a * rL⁻¹) * rL * (wordProd (fun i => σ i.castSucc))⁻¹) =
      ∑ u : S5, convPow defectDist m ((psiBal u * u⁻¹) * (psiBal y * (wordProd σ)⁻¹)) :=
    Fintype.sum_equiv ((Equiv.inv S5).trans (Equiv.mulLeft a)) _ _ fun rL => by
      simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft, wordProd_succ, a]
      exact congrArg (convPow defectDist m) (by group)
  rw [hre, ← Finset.sum_fiberwise_of_maps_to (g := fun u : S5 => psiBal u * u⁻¹) (t := univ)
    (fun _ _ => mem_univ _), Finset.sum_div,
    show convPow defectDist (m + 1) = groupConv defectDist (convPow defectDist m) by
      rw [Nat.add_comm, ← convPow_add, convPow_one], groupConv]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hc : ∑ u ∈ univ.filter fun u : S5 => psiBal u * u⁻¹ = z,
      convPow defectDist m ((psiBal u * u⁻¹) * (psiBal y * (wordProd σ)⁻¹)) =
      ∑ _u ∈ univ.filter fun u : S5 => psiBal u * u⁻¹ = z,
        convPow defectDist m (z⁻¹ * (psiBal y * (wordProd σ)⁻¹)) :=
    Finset.sum_congr rfl fun u hu => by rw [← (mem_filter.mp hu).2, defect_inv_all u]
  rw [hc, sum_const, nsmul_eq_mul, defectDist, div_mul_eq_mul_div]

/-- **Kilian-to-defect-walk telescoping pushforward identity:** for every `m ≥ 1`,
`(kilianQPsiPMF σ y).toReal = convPow defectDist (m - 1) (psiBal y * (wordProd σ)⁻¹)`. -/
theorem kilianQPsiPMF_toReal_eq_convPow {m : ℕ} (hm : 1 ≤ m) (σ : Fin (m + 1) → S5) (y : S5) :
    (kilianQPsiPMF σ y).toReal = convPow defectDist (m - 1) (psiBal y * (wordProd σ)⁻¹) := by
  induction m generalizing y with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact kilianQPsiPMF_toReal_base σ y
    | succ m =>
      exact kilianQPsiPMF_toReal_step (fun σ' y' => by
        simpa only [Nat.add_sub_cancel] using ih (Nat.succ_le_succ (Nat.zero_le m)) σ' y') σ y

/-- **Unconditional Exponential Kilian Mixing of `Q_{ψ_bal}`:** for every `m ≥ 1` and
`σ : Fin (m + 1) → S₅`,
`dist (kilianQPsiPMF σ) (uniformOfFintype S5) ≤ (√119 / 2) * (41 / 45)^(m - 1)`. -/
theorem kilian_qPsi_mixing {m : ℕ} (hm : 1 ≤ m) (σ : Fin (m + 1) → S5) :
    dist (kilianQPsiPMF σ) (uniformOfFintype S5) ≤
      Real.sqrt 119 / 2 * (41 / 45 : ℝ) ^ (m - 1) := by
  have hcard : (Fintype.card S5 : ℝ) = 120 := by norm_num [Fintype.card_perm]
  let g0 : S5 → ℝ := fun z => Pi.single (M := fun _ : S5 => ℝ) 1 1 z - 1 / 120
  have hconv (t : ℕ) (z : S5) :
      groupConv (convPow defectDist t) g0 z = convPow defectDist t z - 1 / 120 := by
    have h1 := congrFun (groupConv_one_right (convPow defectDist t)) z
    simp only [groupConv, g0, mul_sub, sum_sub_distrib, ← sum_mul, sum_convPow, sum_defectDist,
      one_pow, one_mul] at h1 ⊢; rw [h1]
  have hg0_sum : ∑ z : S5, g0 z = 0 := by
    simp only [g0, sum_sub_distrib, sum_pi_single', mem_univ, ↓reduceIte, sum_const, card_univ,
      nsmul_eq_mul, hcard]; norm_num
  have hg0 : l2Inner g0 g0 = 119 / 14400 := by
    have hsp (z : S5) : g0 z * g0 z = (59 / 60 : ℝ) * Pi.single (M := fun _ : S5 => ℝ) 1 1 z +
        1 / 14400 := by
      dsimp only [g0]
      by_cases hz : z = 1
      · simp only [hz, Pi.single_eq_same]; norm_num
      · simp only [Pi.single_eq_of_ne hz]; norm_num
    simp only [l2Inner, convInner, hcard, star_trivial, hsp, sum_add_distrib, ← mul_sum,
      sum_pi_single', mem_univ, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]; norm_num
  have hd : 2 * dist (kilianQPsiPMF σ) (uniformOfFintype S5) =
      ∑ z : S5, |convPow defectDist (m - 1) z - 1 / 120| := by
    rw [dist_eq, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      sum_congr rfl fun y _ => by
        rw [kilianQPsiPMF_toReal_eq_convPow hm σ y, uniformOfFintype_apply,
          ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard,
          show (120 : ℝ)⁻¹ = 1 / 120 by norm_num]]
    exact Fintype.sum_equiv ⟨fun y => psiBal y * (wordProd σ)⁻¹, fun z => psiBal (z * wordProd σ),
      fun y => by simp only [inv_mul_cancel_right, psiBal_invol],
      fun z => by simp only [psiBal_invol, mul_inv_cancel_right]⟩ _ _ fun _ => rfl
  have hcs := l1_sub_uniform_sq_le (convPow defectDist (m - 1)); rw [hcard, ← hd] at hcs
  have h2d := Real.le_sqrt_of_sq_le (((hcs.trans_eq (show _ = 14400 * l2Inner
    (groupConv (convPow defectDist (m - 1)) g0) (groupConv (convPow defectDist (m - 1)) g0) by
      simp only [l2Inner, convInner, hcard, star_trivial, hconv, mul_sum]
      exact sum_congr rfl fun _ _ => by ring)).trans (mul_le_mul_of_nonneg_left
        (l2Inner_groupConv_convPow_le (m - 1) hg0_sum) (by norm_num))).trans_eq
    (show _ = 119 * ((41 / 45 : ℝ) ^ (m - 1)) ^ 2 by rw [hg0]; ring))
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (pow_nonneg (by norm_num) _)] at h2d; linarith

/-- Concrete nontrivial TV-mixing witness at `m = 21` (word length `22`): `dist < 1`. -/
theorem kilian_qPsi_mixing_lt_one_m21 (σ : Fin 22 → S5) :
    dist (kilianQPsiPMF σ) (uniformOfFintype S5) < 1 := by
  have h := kilian_qPsi_mixing (by decide : 1 ≤ 21) σ
  have hsqrt : Real.sqrt 119 < 11 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpow : (41 / 45 : ℝ) ^ 20 < 2 / 11 := by norm_num
  have hpos : (0 : ℝ) < (41 / 45 : ℝ) ^ 20 := by positivity
  calc dist (kilianQPsiPMF σ) (uniformOfFintype S5)
      ≤ Real.sqrt 119 / 2 * (41 / 45 : ℝ) ^ 20 := h
    _ < (11 / 2) * (41 / 45 : ℝ) ^ 20 := by nlinarith
    _ < 1 := by linarith

private theorem kilianAvg_eq_groupConv {m : ℕ} (hm : 1 ≤ m) (φ : S5 → ℝ)
    (σ : Fin (m + 1) → S5) :
    kilianAvg φ σ =
      groupConv (convPow defectDist (m - 1)) (fun u => φ (psiBal u)) (wordProd σ) := by
  have hsum : kilianAvg φ σ = ∑ y : S5, (kilianQPsiPMF σ y).toReal * φ y := by
    simp only [kilianQPsiPMF, uniformOfFintype_map_toReal, div_mul_eq_mul_div, ← Finset.sum_div,
      Finset.sum_mul, kilianAvg]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  rw [hsum]
  simp_rw [kilianQPsiPMF_toReal_eq_convPow hm σ]
  have hre : ∑ y : S5, convPow defectDist (m - 1) (psiBal y * (wordProd σ)⁻¹) * φ y =
      ∑ z : S5, convPow defectDist (m - 1) z * φ (psiBal (z * wordProd σ)) :=
    Fintype.sum_equiv ⟨fun y => psiBal y * (wordProd σ)⁻¹, fun z => psiBal (z * wordProd σ),
      fun y => by simp only [inv_mul_cancel_right, psiBal_invol],
      fun z => by simp only [psiBal_invol, mul_inv_cancel_right]⟩ _ _ fun y => by
        simp only [Equiv.coe_fn_mk, inv_mul_cancel_right, psiBal_invol]
  rw [hre, groupConv]
  have hsym (z : S5) : convPow defectDist (m - 1) z⁻¹ = convPow defectDist (m - 1) z := by
    have h := congrFun (convStar_convPow defectDist (m - 1)) z
    rw [convStar_defectDist] at h
    simpa only [convStar, star_trivial] using h
  exact (Fintype.sum_equiv (Equiv.inv S5) _ _ fun z => by
    simp only [Equiv.inv_apply, hsym z]).symm

private theorem sum_comp_wordProd {m : ℕ} (F : S5 → ℝ) :
    (∑ σ : Fin (m + 1) → S5, F (wordProd σ)) / (Fintype.card (Fin (m + 1) → S5) : ℝ) =
      (∑ x : S5, F x) / 120 := by
  have hcard : (Fintype.card S5 : ℝ) = 120 := by norm_num [Fintype.card_perm]
  cases m with
  | zero =>
    let he : (Fin 1 → S5) ≃ S5 := Equiv.funUnique (Fin 1) S5
    have hsum : ∑ σ : Fin 1 → S5, F (wordProd σ) = ∑ x : S5, F x :=
      Fintype.sum_equiv he _ _ fun σ => by simp only [wordProd_zero, he, Equiv.funUnique_apply]; rfl
    simp only [hsum, Fintype.card_fun, Fintype.card_fin, zero_add, pow_one, hcard]
  | succ k =>
    rw [← (Fin.snocEquiv fun _ : Fin (k + 2) => S5).sum_comp, Fintype.sum_prod_type_right]
    have hinner (σ0 : Fin (k + 1) → S5) :
        ∑ sL : S5, F (wordProd ((Fin.snocEquiv fun _ : Fin (k + 2) => S5) (sL, σ0))) =
          ∑ x : S5, F x := by
      have hstep (sL : S5) :
          wordProd ((Fin.snocEquiv fun _ : Fin (k + 2) => S5) (sL, σ0)) = wordProd σ0 * sL := by
        simp only [Fin.snocEquiv_apply, wordProd_succ, Fin.snoc_last]
        congr 1; congr 1; funext i; exact Fin.snoc_castSucc (α := fun _ => S5) sL σ0 i
      simp_rw [hstep]
      exact Fintype.sum_equiv (Equiv.mulLeft (wordProd σ0)) _ _ fun _ => rfl
    simp_rw [hinner, sum_const, card_univ, nsmul_eq_mul]
    have hcf : (Fintype.card (Fin (k + 2) → S5) : ℝ) =
        (Fintype.card (Fin (k + 1) → S5) : ℝ) * 120 := by
      simp only [Fintype.card_fun, Fintype.card_fin, pow_succ]; push_cast; rw [hcard]
    have hne : (Fintype.card (Fin (k + 1) → S5) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hcf, mul_div_mul_left _ _ hne]

/-- **Exponential `L²` contraction of the Kilian average `K_φ`:** for every `m ≥ 1` and balanced
observable `φ : S₅ → ℝ` (`∑ u, φ u = 0`),
`𝔼_σ [K_φ(σ)²] ≤ ((41 / 45)^(m - 1))² * l2Inner φ φ`. -/
theorem kilianAvg_l2_sq_le {m : ℕ} (hm : 1 ≤ m) {φ : S5 → ℝ} (hφ : ∑ u : S5, φ u = 0) :
    (∑ σ : Fin (m + 1) → S5, (kilianAvg φ σ) ^ 2) / (Fintype.card (Fin (m + 1) → S5) : ℝ) ≤
      ((41 / 45 : ℝ) ^ (m - 1)) ^ 2 * l2Inner φ φ := by
  have hcard : (Fintype.card S5 : ℝ) = 120 := by norm_num [Fintype.card_perm]
  let h0 : S5 → ℝ := fun u => φ (psiBal u)
  have hh0 : ∑ u : S5, h0 u = 0 :=
    (Fintype.sum_equiv psiBalEquiv _ _ fun _ => rfl).trans hφ
  have hl2_h0 : l2Inner h0 h0 = l2Inner φ φ := by
    simp only [l2Inner, convInner, star_trivial]
    congr 1; exact Fintype.sum_equiv psiBalEquiv _ _ fun _ => rfl
  simp_rw [kilianAvg_eq_groupConv hm φ]
  rw [sum_comp_wordProd (fun w => (groupConv (convPow defectDist (m - 1)) h0 w) ^ 2)]
  have heq : (∑ x : S5, (groupConv (convPow defectDist (m - 1)) h0 x) ^ 2) / 120 =
      l2Inner (groupConv (convPow defectDist (m - 1)) h0)
        (groupConv (convPow defectDist (m - 1)) h0) := by
    simp only [l2Inner, convInner, hcard, star_trivial, div_eq_inv_mul]
    exact congrArg (fun s : ℝ => (120 : ℝ)⁻¹ * s) (Fintype.sum_congr _ _ fun _ => sq _)
  rw [heq, ← hl2_h0]
  exact l2Inner_groupConv_convPow_le (m - 1) hh0

/-! ### Section 3: `m`-wise independence and all-subset sign-product orthogonality -/

/-- Every single-coordinate update `s ↦ qPsi (Function.update σ j s)` is a bijection on `S₅`. -/
theorem qPsi_update_bijective : ∀ {m : ℕ} (σ : Fin (m + 1) → S5) (j : Fin (m + 1)),
    Function.Bijective (fun s : S5 => qPsi (Function.update σ j s)) := by
  intro m; induction m with
  | zero =>
    intro σ j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    have heq : (fun s : S5 => qPsi (Function.update σ 0 s)) = id := funext fun s => by
      simp only [qPsi_zero, Function.update_self, id_eq]
    rw [heq]; exact Function.bijective_id
  | succ k ih =>
    intro σ j
    refine Fin.lastCases ?_ ?_ j
    · have heq : (fun s : S5 => qPsi (Function.update σ (Fin.last (k + 1)) s)) =
          psiBalEquiv ∘ Equiv.mulLeft (qPsi (fun i => σ i.castSucc)) := funext fun s => by
        have hcast : (fun i : Fin (k + 1) =>
            Function.update σ (Fin.last (k + 1)) s i.castSucc) = fun i => σ i.castSucc :=
          funext fun i => Function.update_of_ne (Fin.castSucc_lt_last i).ne s σ
        simp only [qPsi_succ, hcast, Function.update_self, Function.comp_apply, psiBalEquiv,
          Equiv.coe_fn_mk, Equiv.coe_mulLeft]
      rw [heq]
      exact psiBalEquiv.bijective.comp (Equiv.mulLeft _).bijective
    · intro i0
      have heq : (fun s : S5 => qPsi (Function.update σ i0.castSucc s)) =
          psiBalEquiv ∘ (Equiv.mulRight (σ (Fin.last (k + 1)))) ∘
            (fun s : S5 => qPsi (Function.update (fun i => σ i.castSucc) i0 s)) :=
        funext fun s => by
          have hcast : (fun i : Fin (k + 1) => Function.update σ i0.castSucc s i.castSucc) =
              Function.update (fun i => σ i.castSucc) i0 s := funext fun i => by
            by_cases hi : i = i0
            · subst hi; simp only [Function.update_self]
            · simp only [Function.update_of_ne hi,
                Function.update_of_ne (Fin.castSucc_injective _ |>.ne hi)]
          have hlast : Function.update σ i0.castSucc s (Fin.last (k + 1)) =
              σ (Fin.last (k + 1)) :=
            Function.update_of_ne (Fin.castSucc_lt_last i0).ne' s σ
          simp only [qPsi_succ, hcast, hlast, Function.comp_apply, psiBalEquiv, Equiv.coe_fn_mk,
            Equiv.coe_mulRight]
      rw [heq]
      exact psiBalEquiv.bijective.comp
        ((Equiv.mulRight _).bijective.comp (ih (fun i => σ i.castSucc) i0))

private theorem card_filter_restrict_eq {α : Type*} [Fintype α] [DecidableEq α]
    (J : Finset α) (τ : α → S5) :
    (univ.filter fun f : α → S5 => ∀ i ∈ J, f i = τ i).card = 120 ^ (Fintype.card α - J.card) := by
  let e : {f : α → S5 // ∀ i ∈ J, f i = τ i} ≃ ({i : α // i ∉ J} → S5) :=
    { toFun := fun f i => f.val i.val
      invFun := fun g => ⟨fun i => if hi : i ∈ J then τ i else g ⟨i, hi⟩,
        fun i hi => by simp only [hi, ↓reduceDIte]⟩
      left_inv := fun f => Subtype.ext <| funext fun i => by
        by_cases hi : i ∈ J
        · simp only [hi, ↓reduceDIte, f.property i hi]
        · simp only [hi, ↓reduceDIte]
      right_inv := fun g => funext fun i => by simp only [i.property, ↓reduceDIte] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_perm,
    Fintype.card_fin]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

/-- **`m`-wise independence and marginal uniformity of `Q_{ψ_bal}` on `(m + 1)`-letter words:**
for any `J ⊆ Fin (m + 1)` with `|J| ≤ m`, `y : S₅`, and `τ`, exactly `120 ^ (m - |J|)` tuples
`σ : Fin (m + 1) → S₅` satisfy `qPsi σ = y` and `∀ i ∈ J, σ i = τ i`. -/
theorem card_filter_qPsi_and_restrict_eq {m : ℕ} (J : Finset (Fin (m + 1))) (hJ : J.card ≤ m)
    (y : S5) (τ : Fin (m + 1) → S5) :
    (univ.filter fun σ : Fin (m + 1) → S5 => qPsi σ = y ∧ ∀ i ∈ J, σ i = τ i).card =
      120 ^ (m - J.card) := by
  have hex : ∃ j : Fin (m + 1), j ∉ J := by
    by_contra hall; push Not at hall
    have hsub : univ ⊆ J := fun j _ => hall j
    have := Finset.card_le_card hsub
    simp only [card_univ, Fintype.card_fin] at this; omega
  obtain ⟨j, hj⟩ := hex
  let J' : Finset {i : Fin (m + 1) // i ≠ j} :=
    univ.filter fun i : {i : Fin (m + 1) // i ≠ j} => i.val ∈ J
  have hJ'_card : J'.card = J.card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi; exact (mem_filter.mp hi).2
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro a ha; exact ⟨⟨a, fun h => hj (h ▸ ha)⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩
  let ext (g : {i : Fin (m + 1) // i ≠ j} → S5) : Fin (m + 1) → S5 :=
    fun i => if h : i = j then 1 else g ⟨i, h⟩
  let invS (g : {i : Fin (m + 1) // i ≠ j} → S5) : S5 :=
    (Equiv.ofBijective _ (qPsi_update_bijective (ext g) j)).symm y
  let e : {σ : Fin (m + 1) → S5 // qPsi σ = y ∧ ∀ i ∈ J, σ i = τ i} ≃
      {g : {i : Fin (m + 1) // i ≠ j} → S5 // ∀ i ∈ J', g i = τ i.val} :=
    { toFun := fun σ => ⟨fun i => σ.val i.val, fun i hi => σ.property.2 i.val (mem_filter.mp hi).2⟩
      invFun := fun g =>
        ⟨Function.update (ext g.val) j (invS g.val),
          (Equiv.ofBijective _ (qPsi_update_bijective (ext g.val) j)).apply_symm_apply y,
          fun i hi => by
            have hne : i ≠ j := fun h => hj (h ▸ hi)
            simp only [Function.update_of_ne hne, ext, hne, ↓reduceDIte]
            exact g.property ⟨i, hne⟩ (mem_filter.mpr ⟨mem_univ _, hi⟩)⟩
      left_inv := fun σ => Subtype.ext <| funext fun i => by
        by_cases hi : i = j
        · subst hi
          have hupd : Function.update (ext fun k : {k : Fin (m + 1) // k ≠ i} => σ.val k.val)
              i (σ.val i) = σ.val := funext fun k => by
            by_cases hk : k = i
            · subst hk; simp only [Function.update_self]
            · simp only [Function.update_of_ne hk, ext, hk, ↓reduceDIte]
          simp only [Function.update_self, invS]
          exact ((Equiv.ofBijective _ (qPsi_update_bijective _ i)).symm_apply_eq).mpr
            (by rw [Equiv.ofBijective_apply, hupd, σ.property.1])
        · simp only [Function.update_of_ne hi, ext, hi, ↓reduceDIte]
      right_inv := fun g => Subtype.ext <| funext fun i => by
        simp only [Function.update_of_ne i.property, ext, i.property, ↓reduceDIte] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_subtype,
    card_filter_restrict_eq J' (fun i => τ i.val), hJ'_card, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_unique, Nat.add_sub_cancel]

private theorem phi0_cnt : (univ.filter fun u : S5 =>
    (u 0 == 0 || u 0 == 1 || (u 0 == 2 && (u 1 == 0 || u 1 == 1))) = true).card = 60 := by decide

private theorem phi0_bal : ∑ u : S5, phi0 u = 0 := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset S5))
    (p := fun u => (u 0 == 0 || u 0 == 1 || (u 0 == 2 && (u 1 == 0 || u 1 == 1))) = true)
    (f := phi0)
  have hpos : ∑ u ∈ univ.filter (fun u : S5 =>
      (u 0 == 0 || u 0 == 1 || (u 0 == 2 && (u 1 == 0 || u 1 == 1))) = true), phi0 u = 60 := by
    have : ∀ u ∈ univ.filter (fun u : S5 =>
        (u 0 == 0 || u 0 == 1 || (u 0 == 2 && (u 1 == 0 || u 1 == 1))) = true), phi0 u = 1 :=
      fun u hu => by dsimp only [phi0]; simp only [(mem_filter.mp hu).2, ↓reduceIte]
    rw [Finset.sum_congr rfl this, sum_const, phi0_cnt, nsmul_eq_mul, mul_one]; norm_num
  have hneg : ∑ u ∈ univ.filter (fun u : S5 =>
      ¬((u 0 == 0 || u 0 == 1 || (u 0 == 2 && (u 1 == 0 || u 1 == 1))) = true)), phi0 u = -60 := by
    have hcnt2 : (univ.filter fun u : S5 =>
        ¬((u 0 == 0 || u 0 == 1 || (u 0 == 2 && (u 1 == 0 || u 1 == 1))) = true)).card = 60 := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset S5))
        (p := fun u => (u 0 == 0 || u 0 == 1 || (u 0 == 2 && (u 1 == 0 || u 1 == 1))) = true)
      have h120 : (univ : Finset S5).card = 120 := by
        rw [card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
      rw [phi0_cnt, h120] at this; omega
    have : ∀ u ∈ univ.filter (fun u : S5 =>
        ¬((u 0 == 0 || u 0 == 1 || (u 0 == 2 && (u 1 == 0 || u 1 == 1))) = true)), phi0 u = -1 :=
      fun u hu => by
        dsimp only [phi0]; simp only [(mem_filter.mp hu).2, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_congr rfl this, sum_const, hcnt2, nsmul_eq_mul]; norm_num
  linarith

private theorem phi0_sign : ∑ u : S5, phi0 u * ((Perm.sign u : ℤ) : ℝ) = 0 := by
  have hinv : ∀ u : S5, phi0 (swap 3 4 * u) = phi0 u := fun u => by
    have hiff0 : ∀ a : Fin 5, swap (3 : Fin 5) 4 a = 0 ↔ a = 0 := fun a => by
      rw [← (by decide : swap (3 : Fin 5) 4 0 = 0)]; exact (swap (3 : Fin 5) 4).injective.eq_iff
    have hiff1 : ∀ a : Fin 5, swap (3 : Fin 5) 4 a = 1 ↔ a = 1 := fun a => by
      rw [← (by decide : swap (3 : Fin 5) 4 1 = 1)]; exact (swap (3 : Fin 5) 4).injective.eq_iff
    have hiff2 : ∀ a : Fin 5, swap (3 : Fin 5) 4 a = 2 ↔ a = 2 := fun a => by
      rw [← (by decide : swap (3 : Fin 5) 4 2 = 2)]; exact (swap (3 : Fin 5) 4).injective.eq_iff
    dsimp only [phi0]
    simp only [Perm.mul_apply, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, hiff0, hiff1, hiff2]
  have hneg : ∑ u : S5, phi0 u * ((Perm.sign u : ℤ) : ℝ) =
      -(∑ u : S5, phi0 u * ((Perm.sign u : ℤ) : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    exact (Fintype.sum_equiv (Equiv.mulLeft (swap 3 4)) _ _ fun u => by
      simp only [Equiv.coe_mulLeft, hinv u, map_mul, Perm.sign_swap (by decide : (3 : Fin 5) ≠ 4),
        Units.val_mul, Units.val_neg, Units.val_one]
      push_cast; ring).symm
  linarith

/-- Exact balance of the twisted readout `phiStar`: `∑ u : S₅, phiStar u = 0`. -/
theorem sum_phiStar_eq_zero : ∑ u : S5, phiStar u = 0 :=
  (Fintype.sum_equiv psiBalEquiv _ _ fun _ => rfl).trans phi0_bal

/-- **All-subset sign-product orthogonality:** for every `m ≥ 1` and every `I ⊆ Fin (m + 1)`,
`phiStar ∘ qPsi` has exact correlation `0` with `∏ i ∈ I, sgn(σ i)`. -/
theorem sum_phiStar_qPsi_mul_prod_sign_eq_zero {m : ℕ} (hm : 1 ≤ m)
    (I : Finset (Fin (m + 1))) :
    ∑ σ : Fin (m + 1) → S5,
      phiStar (qPsi σ) * (∏ i ∈ I, ((Perm.sign (σ i) : ℤ) : ℝ)) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [← (Fin.snocEquiv fun _ : Fin (k + 2) => S5).sum_comp, Fintype.sum_prod_type_right]
  simp only [Fin.snocEquiv_apply]
  refine Finset.sum_eq_zero fun σ0 _ => ?_
  have hq (sL : S5) : phiStar (qPsi (Fin.snoc σ0 sL)) = phi0 (qPsi σ0 * sL) := by
    have hsnoc : (fun i : Fin (k + 1) => Fin.snoc (α := fun _ => S5) σ0 sL i.castSucc) = σ0 :=
      funext fun i => Fin.snoc_castSucc (α := fun _ => S5) sL σ0 i
    simp only [phiStar, qPsi_succ, hsnoc, Fin.snoc_last, psiBal_invol]
  simp_rw [hq]
  by_cases hL : Fin.last (k + 1) ∈ I
  · have hprod (sL : S5) :
        (∏ i ∈ I, ((Perm.sign (Fin.snoc (α := fun _ => S5) σ0 sL i) : ℤ) : ℝ)) =
          ((Perm.sign sL : ℤ) : ℝ) *
            ∏ i ∈ I.erase (Fin.last (k + 1)),
              ((Perm.sign (Fin.snoc (α := fun _ => S5) σ0 1 i) : ℤ) : ℝ) := by
      rw [← Finset.mul_prod_erase I _ hL, Fin.snoc_last]; congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (mem_erase.mp hi).1
      simp only [Fin.snoc_castSucc]
    simp_rw [hprod]
    set C : ℝ := ∏ i ∈ I.erase (Fin.last (k + 1)),
      ((Perm.sign (Fin.snoc (α := fun _ => S5) σ0 1 i) : ℤ) : ℝ)
    have hfac : ∑ sL : S5, phi0 (qPsi σ0 * sL) * (((Perm.sign sL : ℤ) : ℝ) * C) =
        (C * ((Perm.sign (qPsi σ0) : ℤ) : ℝ)) *
          ∑ u : S5, phi0 u * ((Perm.sign u : ℤ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft (qPsi σ0)) _ _ fun sL => ?_
      simp only [Equiv.coe_mulLeft, map_mul, Units.val_mul]
      have hs2 : (((Perm.sign (qPsi σ0) : ℤ) : ℝ)) * (((Perm.sign (qPsi σ0) : ℤ) : ℝ)) = 1 := by
        rcases Int.units_eq_one_or (Perm.sign (qPsi σ0)) with h1 | h1 <;> simp [h1]
      push_cast; linear_combination phi0 (qPsi σ0 * sL) * ((Perm.sign sL : ℤ) : ℝ) * C * (-hs2)
    rw [hfac, phi0_sign, mul_zero]
  · have hindep (sL : S5) :
        (∏ i ∈ I, ((Perm.sign (Fin.snoc (α := fun _ => S5) σ0 sL i) : ℤ) : ℝ)) =
        ∏ i ∈ I, ((Perm.sign (Fin.snoc (α := fun _ => S5) σ0 1 i) : ℤ) : ℝ) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (fun he => hL (he ▸ hi))
      simp only [Fin.snoc_castSucc]
    simp_rw [hindep, ← Finset.sum_mul]
    rw [Fintype.sum_equiv (Equiv.mulLeft (qPsi σ0)) (fun i => phi0 (qPsi σ0 * i)) phi0
      fun _ => rfl, phi0_bal, zero_mul]

/-! ### Section 4: Albert's non-isotopy theorem (`m ≥ 2`, word length `≥ 3`) -/

private theorem albert_isotopy_lemma {H : Type*} [Group H] (A B C : S5 ≃ H)
    (hmul : ∀ x y : S5, C (x * y) = A x * B y) :
    ∃ (a b : H) (α : S5 ≃* H), ∀ z : S5, C z = a * α z * b := by
  let a : H := A 1; let b : H := B 1
  have hCx (x : S5) : C x = A x * b := by simpa only [mul_one] using hmul x 1
  have hCy (y : S5) : C y = a * B y := by simpa only [one_mul] using hmul 1 y
  let e : S5 ≃ H := (C.trans (Equiv.mulLeft a⁻¹)).trans (Equiv.mulRight b⁻¹)
  have he_mul (x y : S5) : e (x * y) = e x * e y := by
    simp only [e, Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight, hmul x y]
    have hA : A x = C x * b⁻¹ := by rw [hCx x, mul_inv_cancel_right]
    have hB : B y = a⁻¹ * C y := by rw [hCy y, inv_mul_cancel_left]
    rw [hA, hB]; group
  refine ⟨a, b, MulEquiv.mk e he_mul, fun z => ?_⟩
  simp only [MulEquiv.coe_mk, e, Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight]
  group

private def pad3 {m : ℕ} (x y z : S5) : Fin (m + 1) → S5 := fun i =>
  if i.val = 0 then x else if i.val = 1 then y else if i.val = 2 then z else 1

private theorem qPsi_pad3 {m : ℕ} (hm : 2 ≤ m) (x y z : S5) :
    qPsi (pad3 (m := m) x y z) = psiBal^[m - 2] (psiBal (psiBal (x * y) * z)) := by
  have hrec : ∀ (k : ℕ) (hk : 2 ≤ k) (hkm : k ≤ m),
      qPsi (fun i : Fin (k + 1) => pad3 (m := m) x y z ⟨i.val, by omega⟩) =
        psiBal^[k - 2] (psiBal (psiBal (x * y) * z)) := by
    intro k hk hkm; induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk2 : k = 1
      · subst hk2
        simp only [qPsi_succ, qPsi_zero, pad3, Fin.val_last, Fin.val_castSucc, Fin.val_zero,
          ↓reduceIte, Nat.sub_self, Function.iterate_zero, id_eq]
        norm_num
      · have hprev := ih (by omega) (by omega)
        have hlast : pad3 (m := m) x y z ⟨(Fin.last (k + 1)).val, by omega⟩ = 1 := by
          dsimp only [pad3]
          have hv : (Fin.last (k + 1)).val = k + 1 := rfl
          simp only [hv, show k + 1 ≠ 0 by omega, show k + 1 ≠ 1 by omega,
            show k + 1 ≠ 2 by omega, ↓reduceIte]
        have hcast : (fun i : Fin (k + 1) => pad3 (m := m) x y z ⟨i.castSucc.val, by omega⟩) =
            fun i : Fin (k + 1) => pad3 (m := m) x y z ⟨i.val, by omega⟩ := rfl
        rw [qPsi_succ, hcast, hprev, hlast, mul_one,
          show k + 1 - 2 = (k - 2) + 1 by omega, Function.iterate_succ_apply']
  exact hrec m hm (le_refl m)

private theorem prod_pad3 {H : Type*} [Group H] {m : ℕ} (hm : 2 ≤ m)
    (f : Fin (m + 1) → (S5 ≃ H)) (x y z : S5) :
    ((List.finRange (m + 1)).map fun i => f i (pad3 x y z i)).prod =
      f ⟨0, by omega⟩ x * f ⟨1, by omega⟩ y * f ⟨2, by omega⟩ z *
        (((List.finRange (m + 1)).drop 3).map fun i => f i 1).prod := by
  have hsplit : List.finRange (m + 1) =
      ⟨0, by omega⟩ :: ⟨1, by omega⟩ :: ⟨2, by omega⟩ :: (List.finRange (m + 1)).drop 3 := by
    have hlen : 3 ≤ (List.finRange (m + 1)).length := by simp; omega
    match hfr : List.finRange (m + 1) with
    | a :: b :: c :: rest =>
      have ha : a = ⟨0, by omega⟩ := by
        have := congrArg (fun l => l[0]?) hfr; simp at this; exact this.symm
      have hb : b = ⟨1, by omega⟩ := by
        have := congrArg (fun l => l[1]?) hfr; simp [show 1 < m + 1 by omega] at this
        exact this.symm
      have hc : c = ⟨2, by omega⟩ := by
        have := congrArg (fun l => l[2]?) hfr; simp [show 2 < m + 1 by omega] at this
        exact this.symm
      subst ha hb hc; simp
    | [] | [_] | [_, _] => simp [hfr] at hlen
  conv_lhs => rw [hsplit]
  rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, List.prod_cons]
  have hdrop : ∀ i ∈ (List.finRange (m + 1)).drop 3, pad3 x y z i = 1 := fun i hi => by
    rw [List.mem_iff_getElem] at hi; obtain ⟨t, ht, rfl⟩ := hi
    dsimp only [pad3]
    simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast,
      show 3 + t ≠ 0 by omega, show 3 + t ≠ 1 by omega, show 3 + t ≠ 2 by omega, ↓reduceIte]
  rw [List.map_congr_left fun i hi => by rw [hdrop i hi]]
  simp only [pad3, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]; group

/-- **Albert's non-isotopy theorem:** for every `m ≥ 2` (word length `m + 1 ≥ 3`), every group `H`,
and any bijections `f_0, ..., f_m, h : S₅ ≃ H`, `qPsi` is not isotopic to `(m + 1)`-ary
multiplication in `H`. -/
theorem qPsi_not_group_isotopic {H : Type*} [Group H] {m : ℕ} (hm : 2 ≤ m)
    (f : Fin (m + 1) → (S5 ≃ H)) (h : S5 ≃ H) :
    ∃ σ : Fin (m + 1) → S5,
      h (qPsi σ) ≠ ((List.finRange (m + 1)).map fun i => f i (σ i)).prod := by
  by_contra hall; push Not at hall
  let d : H := (((List.finRange (m + 1)).drop 3).map fun i => f i 1).prod
  have hpsi_iter_inv : ∀ k u, psiBal^[k] (psiBal^[k] u) = u := fun k => by
    induction k with
    | zero => intro u; rfl
    | succ k ih => intro u; rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
        ih, psiBal_invol]
  let psiIterEquiv : S5 ≃ S5 :=
    ⟨fun w => psiBal^[m - 2] w, fun w => psiBal^[m - 2] w, hpsi_iter_inv _, hpsi_iter_inv _⟩
  let ht : S5 ≃ H := psiIterEquiv.trans (h.trans (Equiv.mulRight d⁻¹))
  have hkey (x y z : S5) : ht (psiBal (psiBal (x * y) * z)) =
      f ⟨0, by omega⟩ x * f ⟨1, by omega⟩ y * f ⟨2, by omega⟩ z := by
    have h0 := hall (pad3 x y z); rw [qPsi_pad3 hm, prod_pad3 hm] at h0
    simp only [ht, psiIterEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_mulRight, h0, d,
      mul_inv_cancel_right]
  obtain ⟨a1, b1, α1, hC1⟩ := albert_isotopy_lemma (f ⟨0, by omega⟩)
    ((f ⟨1, by omega⟩).trans (Equiv.mulRight (f ⟨2, by omega⟩ 1)))
    ((psiBalEquiv.trans psiBalEquiv).trans ht) fun x y => by
      simpa only [psiBalEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_mulRight, mul_one,
        mul_assoc] using hkey x y 1
  obtain ⟨a2, b2, α2, hC2⟩ := albert_isotopy_lemma
    ((psiBalEquiv.trans (f ⟨1, by omega⟩)).trans (Equiv.mulLeft (f ⟨0, by omega⟩ 1)))
    (f ⟨2, by omega⟩) (psiBalEquiv.trans ht) fun u z => by
      simpa only [psiBalEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_mulLeft, one_mul,
        psiBal_invol, mul_assoc] using hkey 1 (psiBal u) z
  let γ : S5 ≃* S5 := α1.trans α2.symm
  let p : S5 := α2.symm (a2⁻¹ * a1); let q : S5 := α2.symm (b1 * b2⁻¹)
  have hpsi_eq (w : S5) : psiBal w = p * γ w * q := by
    have heq : a2 * α2 (psiBal w) * b2 = a1 * α1 w * b1 := (hC2 (psiBal w)).symm.trans (hC1 w)
    have hα : α2 (psiBal w) = (a2⁻¹ * a1) * α1 w * (b1 * b2⁻¹) := by
      have := congrArg (fun t => a2⁻¹ * t * b2⁻¹) heq
      simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using this
    have := congrArg α2.symm hα
    rw [MulEquiv.symm_apply_apply, map_mul, map_mul] at this; exact this
  have hsq_sign (x : S5) : Perm.sign (psiBal (x * x)) = Perm.sign p * Perm.sign q := by
    rw [hpsi_eq (x * x), map_mul, map_mul, map_mul, map_mul]
    rcases Int.units_eq_one_or (Perm.sign (γ x)) with hx | hx <;> simp [hx]
  have h1 := hsq_sign 1; have h2 := hsq_sign (swap 0 2 * swap 0 4)
  rw [(by decide : Perm.sign (psiBal ((1 : S5) * 1)) = 1)] at h1
  rw [(by decide : Perm.sign (psiBal ((swap (0 : Fin 5) 2 * swap 0 4) *
    (swap 0 2 * swap 0 4))) = -1)] at h2
  exact absurd (h1.trans h2.symm) (by decide)

/-! ### Section 5: Transition subgroup `Γ ≤ A₁₂₀`, `|Γ| ≥ 960`, and identity-padding projection -/

private theorem list_swap_prod_apply {α : Type*} [DecidableEq α] (π : Perm α)
    (hπ : ∀ x, π (π x) = x) : ∀ (l : List α), l.Nodup → (∀ x ∈ l, π x ≠ x) →
    (∀ x ∈ l, ∀ y ∈ l, π x ≠ y) →
    ∀ z, (l.map fun x => swap x (π x)).prod z = if z ∈ l ∨ π z ∈ l then π z else z := by
  intro l; induction l with
  | nil => intro _ _ _ z; simp
  | cons a t ih =>
    intro hnd hmv hdisj z
    rw [List.nodup_cons] at hnd
    have hmv_t : ∀ x ∈ t, π x ≠ x := fun x hx => hmv x (List.mem_cons_of_mem a hx)
    have hdisj_t : ∀ x ∈ t, ∀ y ∈ t, π x ≠ y := fun x hx y hy =>
      hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    have hπa_not_t : π a ∉ t := fun h =>
      hdisj a List.mem_cons_self (π a) (List.mem_cons_of_mem a h) rfl
    rw [List.map_cons, List.prod_cons, Perm.mul_apply, ih hnd.2 hmv_t hdisj_t z]
    by_cases hza : z = a
    · subst hza; simp [hnd.1, hπa_not_t]
    · by_cases hzπa : z = π a
      · subst hzπa; simp [hπ a, hnd.1, hπa_not_t]
      · have hπz_ne_a : π z ≠ a := fun h => hzπa (by rw [← h, hπ z])
        have hπz_ne_πa : π z ≠ π a := fun h => hza (by rw [← hπ z, h, hπ a])
        by_cases ht : z ∈ t ∨ π z ∈ t
        · rcases ht with h | h <;> simp [h, swap_apply_of_ne_of_ne hπz_ne_a hπz_ne_πa]
        · simp [ht, hza, hπz_ne_a, swap_apply_of_ne_of_ne hza hzπa]

private theorem sign_involution_eq_one_of_half {α : Type*} [Fintype α] [DecidableEq α]
    (π : Perm α) (hπ : ∀ x, π (π x) = x) (A : Finset α)
    (hmv : ∀ x ∈ A, π x ≠ x) (hdisj : ∀ x ∈ A, ∀ y ∈ A, π x ≠ y)
    (hcov : ∀ x, π x ≠ x → x ∈ A ∨ π x ∈ A) (heven : Even A.card) :
    Perm.sign π = 1 := by
  have hprod : (A.toList.map fun x => swap x (π x)).prod = π := by
    refine Equiv.ext fun z => ?_
    rw [list_swap_prod_apply π hπ A.toList (Finset.nodup_toList A)
      (fun x hx => hmv x (Finset.mem_toList.mp hx))
      (fun x hx y hy => hdisj x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy)) z]
    by_cases h : z ∈ A.toList ∨ π z ∈ A.toList
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      by_contra hne
      rcases hcov z (Ne.symm hne) with h1 | h1
      · exact h (Or.inl (Finset.mem_toList.mpr h1))
      · exact h (Or.inr (Finset.mem_toList.mpr h1))
  rw [← hprod, map_list_prod]
  have hmap : (A.toList.map fun x => swap x (π x)).map Perm.sign =
      List.replicate A.toList.length (-1 : ℤˣ) := by
    rw [List.map_map]
    refine List.eq_replicate_iff.mpr ⟨by simp, fun y hy => ?_⟩
    rw [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
    exact Perm.sign_swap (hmv x (Finset.mem_toList.mp hx)).symm
  rw [hmap, List.prod_replicate, Finset.length_toList]
  obtain ⟨k, hk⟩ := heven
  rw [hk, ← two_mul, pow_mul, show (-1 : ℤˣ) ^ 2 = 1 by decide, one_pow]

private theorem sign_psiBalEquiv : Perm.sign psiBalEquiv = 1 := by
  let A : Finset S5 := univ.filter fun u : S5 => psiBal u ≠ u ∧ Perm.sign u = 1
  have hflip (u : S5) (hu : psiBal u ≠ u) : Perm.sign (psiBal u) = -Perm.sign u := by
    unfold psiBal at hu ⊢; split_ifs at hu ⊢ with h
    · rw [map_mul, Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1)]; simp
    · exact absurd rfl hu
  refine sign_involution_eq_one_of_half psiBalEquiv psiBal_invol A
    (fun u hu => (mem_filter.mp hu).2.1)
    (fun u hu v hv heq => by
      have hu' := (mem_filter.mp hu).2; have hv' := (mem_filter.mp hv).2
      have h1 : Perm.sign (psiBal u) = -1 := by rw [hflip u hu'.1, hu'.2]
      rw [show psiBal u = psiBalEquiv u from rfl, heq, hv'.2] at h1; exact absurd h1 (by decide))
    (fun u hu => by
      rcases Int.units_eq_one_or (Perm.sign u) with hs | hs
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hu, hs⟩)
      · refine Or.inr (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩)
        · change psiBal (psiBal u) ≠ psiBal u; rw [psiBal_invol]; exact hu.symm
        · change Perm.sign (psiBal u) = 1; rw [hflip u hu, hs]; decide)
    ⟨15, by decide⟩

private theorem sign_mulRight (σ : S5) : Perm.sign (Equiv.mulRight σ) = 1 := by
  refine Equiv.Perm.swap_induction_on σ ?_ ?_
  · have h1 : Equiv.mulRight (1 : S5) = 1 := Equiv.ext fun _ => mul_one _
    rw [h1, map_one]
  · intro τ a b hab ih
    have hcomp : Equiv.mulRight (swap a b * τ) = Equiv.mulRight τ * Equiv.mulRight (swap a b) :=
      Equiv.ext fun u => by simp only [Equiv.coe_mulRight, Perm.mul_apply, mul_assoc]
    rw [hcomp, map_mul, ih, one_mul]
    let A : Finset S5 := univ.filter fun u : S5 => Perm.sign u = 1
    refine sign_involution_eq_one_of_half (Equiv.mulRight (swap a b))
      (fun u => by simp only [Equiv.coe_mulRight, mul_assoc, swap_mul_self, mul_one]) A
      (fun u _ heq => hab <| by
        have h1 : swap a b = 1 := mul_left_cancel (a := u) (heq.trans (mul_one u).symm)
        have := congrFun (congrArg DFunLike.coe h1) a
        simpa only [swap_apply_left, Perm.coe_one, id_eq] using this.symm)
      (fun u hu v hv heq => by
        have hu' := (mem_filter.mp hu).2; have hv' := (mem_filter.mp hv).2
        have h1 : Perm.sign (u * swap a b) = -1 := by
          rw [map_mul, hu', Perm.sign_swap hab, one_mul]
        rw [show u * swap a b = Equiv.mulRight (swap a b) u from rfl, heq, hv'] at h1
        exact absurd h1 (by decide))
      (fun u _ => by
        rcases Int.units_eq_one_or (Perm.sign u) with hs | hs
        · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hs⟩)
        · refine Or.inr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
          change Perm.sign (u * swap a b) = 1
          rw [map_mul, hs, Perm.sign_swap hab]; decide)
      ⟨30, by decide⟩

/-- The transition subgroup `Γ = ⟨L_σ : σ ∈ S₅⟩` lies in the alternating group `A₁₂₀`. -/
theorem transitionGroup_le_alternatingGroup : transitionGroup ≤ alternatingGroup S5 := by
  rw [transitionGroup, Subgroup.closure_le]
  rintro _ ⟨σ, rfl⟩
  change leftStep σ ∈ alternatingGroup S5
  rw [Perm.mem_alternatingGroup]
  have heq : leftStep σ = psiBalEquiv * Equiv.mulRight σ := Equiv.ext fun _ => rfl
  rw [heq, map_mul, sign_psiBalEquiv, sign_mulRight, mul_one]

private def stabGen1 : Perm S5 :=
  (Equiv.mulRight (swap 2 3))⁻¹ * psiBalEquiv * Equiv.mulRight (swap 2 3)

private def stabGen2 : Perm S5 :=
  (Equiv.mulRight (swap 2 4))⁻¹ * psiBalEquiv * Equiv.mulRight (swap 2 4)

private def stabElem : Bool × Bool × Bool → Perm S5
  | (a, b, c) => (if a then psiBalEquiv else 1) * (if b then stabGen1 else 1) *
      (if c then stabGen2 else 1)

private theorem stabElem_fix_one (p : Bool × Bool × Bool) : stabElem p 1 = 1 := by
  rcases p with ⟨a, b, c⟩
  have h0 : psiBalEquiv 1 = 1 := by decide
  have h1 : stabGen1 1 = 1 := by decide
  have h2 : stabGen2 1 = 1 := by decide
  dsimp only [stabElem]
  simp only [Perm.mul_apply]
  split_ifs <;> simp [h0, h1, h2]

private theorem stabElem_injective : Function.Injective stabElem := by
  intro p q hpq
  have h1 := Equiv.Perm.congr_fun hpq (swap 0 2)
  have h2 := Equiv.Perm.congr_fun hpq (swap 0 3)
  have h3 := Equiv.Perm.congr_fun hpq (swap 0 4 * swap 1 3)
  have hdec : ∀ a b : Bool × Bool × Bool,
      stabElem a (swap 0 2) = stabElem b (swap 0 2) →
      stabElem a (swap 0 3) = stabElem b (swap 0 3) →
      stabElem a (swap 0 4 * swap 1 3) = stabElem b (swap 0 4 * swap 1 3) → a = b := by decide
  exact hdec p q h1 h2 h3

/-- The transition subgroup `Γ = ⟨L_σ : σ ∈ S₅⟩` has order at least `960`. -/
theorem card_transitionGroup_ge : 960 ≤ Nat.card transitionGroup := by
  have hpsi_mem : psiBalEquiv ∈ transitionGroup := by
    have : psiBalEquiv = leftStep 1 := Equiv.ext fun u => by
      simp only [leftStep, Equiv.trans_apply, Equiv.coe_mulRight, mul_one]
    rw [this]; exact Subgroup.subset_closure ⟨1, rfl⟩
  have hmul_mem (σ : S5) : Equiv.mulRight σ ∈ transitionGroup := by
    have : Equiv.mulRight σ = psiBalEquiv * leftStep σ := Equiv.ext fun u => by
      simp only [Perm.mul_apply, leftStep, Equiv.trans_apply, Equiv.coe_mulRight, psiBalEquiv,
        Equiv.coe_fn_mk, psiBal_invol]
    rw [this]; exact Subgroup.mul_mem _ hpsi_mem (Subgroup.subset_closure ⟨σ, rfl⟩)
  have hstab_mem (p : Bool × Bool × Bool) : stabElem p ∈ transitionGroup := by
    rcases p with ⟨a, b, c⟩
    have hg1 : stabGen1 ∈ transitionGroup :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (hmul_mem _)) hpsi_mem)
        (hmul_mem _)
    have hg2 : stabGen2 ∈ transitionGroup :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (hmul_mem _)) hpsi_mem)
        (hmul_mem _)
    dsimp only [stabElem]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_ <;>
      split_ifs <;> first | exact Subgroup.one_mem _ | assumption
  let Φ : (Bool × Bool × Bool) × S5 → transitionGroup := fun x =>
    ⟨Equiv.mulRight x.snd * stabElem x.fst, Subgroup.mul_mem _ (hmul_mem x.snd) (hstab_mem x.fst)⟩
  have hΦ_inj : Function.Injective Φ := fun ⟨p1, σ1⟩ ⟨p2, σ2⟩ h => by
    have hval : Equiv.mulRight σ1 * stabElem p1 = Equiv.mulRight σ2 * stabElem p2 :=
      congrArg Subtype.val h
    have hσ : σ1 = σ2 := by
      have := Equiv.Perm.congr_fun hval 1
      simpa only [Perm.mul_apply, stabElem_fix_one, Equiv.coe_mulRight, one_mul] using this
    subst hσ
    exact Prod.ext (stabElem_injective (mul_left_cancel hval)) rfl
  have hcard : Nat.card ((Bool × Bool × Bool) × S5) = 960 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_perm, Fintype.card_fin]
    norm_num
  rw [← hcard]
  exact Nat.card_le_card_of_injective Φ hΦ_inj

/-- **Identity-padding `NC¹`-completeness projection:** interleaving `σ : Fin (k + 1) → S₅`
with `1` at every even position recovers `wordProd σ` identically. -/
theorem qPsi_padId_eq_wordProd : ∀ {k : ℕ} (σ : Fin (k + 1) → S5),
    qPsi (padId σ) = wordProd σ := by
  intro k; induction k with
  | zero =>
    intro σ
    simp only [qPsi_succ, qPsi_zero, wordProd_zero, padId, Fin.val_last, Fin.val_castSucc,
      Fin.val_zero]
    norm_num
    exact psiBal_invol (σ 0)
  | succ k ih =>
    intro σ
    let σ0 : Fin (k + 1) → S5 := fun i => σ i.castSucc
    have hprev : qPsi (fun i : Fin (2 * k + 3) => padId σ i.castSucc.castSucc) = wordProd σ0 := by
      have heq : (fun i : Fin (2 * k + 3) => padId σ i.castSucc.castSucc) = padId σ0 := by
        funext i; simp only [padId, σ0, Fin.val_castSucc]; split_ifs <;> rfl
      rw [heq, ih σ0]
    have hl1 : padId σ (Fin.last (2 * (k + 1) + 2)) = 1 := by
      dsimp only [padId]; simp [Nat.mul_add]
    have hl2 : padId σ (Fin.last (2 * (k + 1) + 1)).castSucc = σ (Fin.last (k + 1)) := by
      dsimp only [padId]
      have hmod : (2 * (k + 1) + 1) % 2 = 1 := by omega
      simp only [Fin.val_castSucc, Fin.val_last, hmod, ↓reduceDIte]
      congr 1; ext; simp; omega
    have hstep : qPsi (padId σ) =
        psiBal (psiBal (qPsi (fun i : Fin (2 * k + 3) => padId σ i.castSucc.castSucc) *
          padId σ (Fin.last (2 * (k + 1) + 1)).castSucc) *
          padId σ (Fin.last (2 * (k + 1) + 2))) := rfl
    rw [hstep, hprev, hl2, hl1, mul_one, psiBal_invol]; rfl

/-! ### Section 6: Untwisted Kilian controls (`wordProd` invariance and marginal uniformity) -/

/-- **Untwisted Kilian invariance:** without `psiBal`, `wordProd (kilianAct r σ) = wordProd σ`
identically. -/
theorem wordProd_kilianAct {m : ℕ} (r : Fin m → S5) (σ : Fin (m + 1) → S5) :
    wordProd (kilianAct r σ) = wordProd σ := by
  have haux : ∀ (k : ℕ) (hk : k ≤ m),
      wordProd (fun i : Fin (k + 1) => kilianAct r σ ⟨i.val, by omega⟩) =
        wordProd (fun i : Fin (k + 1) => σ ⟨i.val, by omega⟩) *
          (if h : k < m then (r ⟨k, h⟩)⁻¹ else 1) := by
    intro k hk; induction k with
    | zero =>
      simp only [wordProd_zero, kilianAct, Fin.val_zero, lt_self_iff_false, ↓reduceDIte, one_mul]
    | succ k ih =>
      have hk' : k < m := by omega
      have hprev := ih (Nat.le_of_lt hk')
      rw [wordProd_succ, wordProd_succ]
      have hcast : (fun i : Fin (k + 1) => kilianAct r σ ⟨i.castSucc.val, by omega⟩) =
          fun i : Fin (k + 1) => kilianAct r σ ⟨i.val, by omega⟩ := rfl
      have hcast2 : (fun i : Fin (k + 1) => σ ⟨i.castSucc.val, by omega⟩) =
          fun i : Fin (k + 1) => σ ⟨i.val, by omega⟩ := rfl
      rw [hcast, hcast2, hprev]
      simp only [kilianAct, Fin.val_last, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, hk',
        mul_assoc, inv_mul_cancel_left]
  simpa only [lt_self_iff_false, ↓reduceDIte, mul_one] using haux m (le_refl m)

/-- **Untwisted Kilian TV distance stays frozen at `119 / 120`** (confirming `psiBal` is strictly
necessary for mixing). -/
theorem dist_kilian_wordProd_uniform {m : ℕ} (σ : Fin (m + 1) → S5) :
    dist ((uniformOfFintype (Fin m → S5)).map fun r => wordProd (kilianAct r σ))
      (uniformOfFintype S5) = 119 / 120 := by
  have hcard : (Fintype.card S5 : ℝ) = 120 := by norm_num [Fintype.card_perm]
  have hmap : ((uniformOfFintype (Fin m → S5)).map fun r => wordProd (kilianAct r σ)) =
      PMF.pure (wordProd σ) := by
    simp_rw [wordProd_kilianAct]; exact PMF.map_const _ _
  rw [hmap, dist_eq]
  have hpt (y : S5) : |(PMF.pure (wordProd σ) y).toReal - (uniformOfFintype S5 y).toReal| =
      if y = wordProd σ then 119 / 120 else 1 / 120 := by
    rw [PMF.pure_apply, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]
    by_cases hy : y = wordProd σ
    · simp only [hy, ↓reduceIte, ENNReal.toReal_one]; norm_num
    · simp only [hy, ↓reduceIte, ENNReal.toReal_zero]; norm_num
  simp_rw [hpt]
  rw [Finset.sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hc1 : (univ.filter fun y : S5 => y = wordProd σ).card = 1 := by
    rw [Finset.filter_eq']; simp only [mem_univ, ↓reduceIte, card_singleton]
  have hc2 : (univ.filter fun y : S5 => ¬y = wordProd σ).card = 119 := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset S5))
      (p := fun y => y = wordProd σ)
    have h120 : (univ : Finset S5).card = 120 := by
      rw [card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
    rw [hc1, h120] at this; omega
  rw [hc1, hc2]; norm_num

/-- **Exact `m`-wise marginal uniformity of Kilian's RSR on `(m + 1)`-letter words:** omitting any
single coordinate `j : Fin (m + 1)` from `kilianAct r σ` defines a bijection
`(Fin m → S₅) → (Fin m → S₅)`. -/
theorem kilianAct_omit_bijective {m : ℕ} (σ : Fin (m + 1) → S5) (j : Fin (m + 1)) :
    Function.Bijective
      (fun r : Fin m → S5 => fun i : Fin m => kilianAct r σ (j.succAbove i)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun r r' hrr => funext fun k => ?_, rfl⟩
  have hcoord (i : Fin m) : kilianAct r σ (j.succAbove i) = kilianAct r' σ (j.succAbove i) :=
    congrFun hrr i
  by_cases hlt : k.val < j.val
  · have hfwd : ∀ (t : ℕ) (ht : t < m), t < j.val → r ⟨t, ht⟩ = r' ⟨t, ht⟩ := by
      intro t; induction t with
      | zero =>
        intro ht htj
        have hs : j.succAbove ⟨0, ht⟩ = ⟨0, by omega⟩ := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr htj)]; rfl
        have hc := hcoord ⟨0, ht⟩
        rw [hs] at hc
        simp only [kilianAct, lt_self_iff_false, ↓reduceDIte, one_mul, ht] at hc
        exact inv_injective (mul_left_cancel hc)
      | succ t ih =>
        intro ht htj
        have hprev : r ⟨t, by omega⟩ = r' ⟨t, by omega⟩ := ih (by omega) (by omega)
        have hs : j.succAbove ⟨t + 1, ht⟩ = ⟨t + 1, by omega⟩ := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr htj)]; rfl
        have hc := hcoord ⟨t + 1, ht⟩
        rw [hs] at hc
        simp only [kilianAct, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, ht, hprev] at hc
        exact inv_injective (mul_left_cancel hc)
    exact hfwd k.val k.isLt hlt
  · have hbwd : ∀ (d : ℕ) (t : ℕ) (ht : t < m), j.val ≤ t → m - 1 - t = d →
        r ⟨t, ht⟩ = r' ⟨t, ht⟩ := by
      intro d; induction d with
      | zero =>
        intro t ht hjt hd
        have hs : j.succAbove ⟨t, ht⟩ = ⟨t + 1, by omega⟩ := by
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.mk_le_mk.mpr (by omega))]; rfl
        have hc := hcoord ⟨t, ht⟩
        rw [hs] at hc
        simp only [kilianAct, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel,
          show ¬(t + 1 < m) by omega, mul_one] at hc
        exact mul_right_cancel hc
      | succ d ih =>
        intro t ht hjt hd
        have hnext : r ⟨t + 1, by omega⟩ = r' ⟨t + 1, by omega⟩ :=
          ih (t + 1) (by omega) (by omega) (by omega)
        have hs : j.succAbove ⟨t, ht⟩ = ⟨t + 1, by omega⟩ := by
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.mk_le_mk.mpr (by omega))]; rfl
        have hc := hcoord ⟨t, ht⟩
        rw [hs] at hc
        simp only [kilianAct, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel,
          show t + 1 < m by omega, hnext] at hc
        exact mul_right_cancel (mul_right_cancel hc)
    exact hbwd (m - 1 - k.val) k.val k.isLt (by omega) rfl

end Cslib.S5QuasigroupKilian
