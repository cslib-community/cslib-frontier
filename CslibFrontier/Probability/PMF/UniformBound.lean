/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF
public import Mathlib.Data.Finset.Density
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Natural-Number Sum, Density, and Conditional Bounds for `PMF.uniformOfFintype`

This module converts natural-number sum bounds `(∑ a : α, f a) ≤ C * Fintype.card α`,
filter-cardinality bounds `B * #{a : α | P a} ≤ A * Fintype.card α`, `Finset.dens` real upper
bounds, target-list membership events `{a : α | a ∈ targets}`, and product-equivalence conditional
bounds over nonempty finite types into `ℝ≥0∞` expectation and outer-measure bounds under
`PMF.uniformOfFintype`.

## Main results

* `Cslib.Probability.PMF.tsum_uniformOfFintype_le_of_sum_le`: converts
  `(∑ a : α, f a) ≤ C * Fintype.card α` into
  `(∑' a : α, PMF.uniformOfFintype α a * (f a : ℝ≥0∞)) ≤ (C : ℝ≥0∞)`.
* `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_div`: converts
  `B * (Finset.univ.filter P).card ≤ A * Fintype.card α` into
  `(PMF.uniformOfFintype α).toOuterMeasure {a : α | P a} ≤ (A : ℝ≥0∞) / (B : ℝ≥0∞)`.
* `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le`: bounds
  `(PMF.uniformOfFintype α).toOuterMeasure {a : α | a ∈ targets}` by
  `(targets.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card α)`.
* `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_dens_le`: converts `E ⊆ ↑F` and
  `(F.dens : ℝ) ≤ B` into `(PMF.uniformOfFintype α).toOuterMeasure E ≤ ENNReal.ofReal B`.
* `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_fst`,
  `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le`: marginal identity and conditional
  union bound along `e : γ ≃ α × β`.
* `Cslib.Probability.PMF.mem_ofFn_iid_uniformOfFintype_le`,
  `Cslib.Probability.PMF.one_le_map_true_add_of_not_mem_ofFn_iid`: union bound `m / |α|` on a fixed
  element appearing among `m` i.i.d. uniform draws and its avoidance corollary.
* `Cslib.Probability.PMF.uniformOfFintype_bind_map_le_inv`: pointwise upper bound
  `(Fintype.card α : ℝ≥0∞)⁻¹` when `f a b` is injective in `a : α` for every `b : β`.
-/

public section

namespace Cslib.Probability.PMF

open scoped BigOperators ENNReal

/-- Convert a natural-number sum bound `(∑ a : α, f a) ≤ C * Fintype.card α` over a nonempty finite
type `α` into an `ℝ≥0∞` expectation bound under `PMF.uniformOfFintype α`. -/
theorem tsum_uniformOfFintype_le_of_sum_le {α : Type*} [Fintype α] [Nonempty α]
    {f : α → ℕ} {C : ℕ} (hle : (∑ a : α, f a) ≤ C * Fintype.card α) :
    (∑' a : α, PMF.uniformOfFintype α a * (f a : ℝ≥0∞)) ≤ (C : ℝ≥0∞) := by
  rw [tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, ← Finset.mul_sum, ← Nat.cast_sum]
  calc (Fintype.card α : ℝ≥0∞)⁻¹ * ((∑ a : α, f a : ℕ) : ℝ≥0∞)
      ≤ (Fintype.card α : ℝ≥0∞)⁻¹ * ((C : ℝ≥0∞) * Fintype.card α) := by
        gcongr
        exact_mod_cast hle
    _ = (C : ℝ≥0∞) * ((Fintype.card α : ℝ≥0∞)⁻¹ * Fintype.card α) := by ring
    _ = C := by
      rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), mul_one]

/-- Convert a natural-number filter-cardinality bound
`B * (Finset.univ.filter P).card ≤ A * Fintype.card α` into an `ℝ≥0∞` outer-measure bound
`(PMF.uniformOfFintype α).toOuterMeasure {a : α | P a} ≤ (A : ℝ≥0∞) / (B : ℝ≥0∞)`. -/
theorem toOuterMeasure_uniformOfFintype_le_div {α : Type*} [Fintype α] [Nonempty α]
    {P : α → Prop} [DecidablePred P] {A B : ℕ} (hB : 0 < B)
    (hle : B * (Finset.univ.filter P).card ≤ A * Fintype.card α) :
    (PMF.uniformOfFintype α).toOuterMeasure {a : α | P a} ≤ (A : ℝ≥0∞) / (B : ℝ≥0∞) := by
  have h1 := PMF.toOuterMeasure_uniformOfFintype (α := α) {a : α | P a}
  simp only [Set.mem_ofPred_eq] at h1
  have hcast : (B : ℝ≥0∞) * (Finset.univ.filter P).card ≤ A * Fintype.card α := by
    exact_mod_cast hle
  rw [h1, ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hB.ne'))
    (Or.inl (ENNReal.natCast_ne_top _))]
  calc ((Finset.univ.filter P).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ * B
      = ((B : ℝ≥0∞) * (Finset.univ.filter P).card) * (Fintype.card α : ℝ≥0∞)⁻¹ := by ring
    _ ≤ ((A : ℝ≥0∞) * Fintype.card α) * (Fintype.card α : ℝ≥0∞)⁻¹ := by gcongr
    _ = (A : ℝ≥0∞) * (Fintype.card α * (Fintype.card α : ℝ≥0∞)⁻¹) := by ring
    _ = A := by
      rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), mul_one]

/-- **Target-hitting union bound for `PMF.uniformOfFintype`**: a uniformly sampled `a : α` lands in
`targets` with probability at most `targets.length * (1 / Fintype.card α)`. -/
theorem toOuterMeasure_uniformOfFintype_mem_list_le {α : Type*} [Fintype α] [Nonempty α]
    (targets : List α) :
    (PMF.uniformOfFintype α).toOuterMeasure {a | a ∈ targets} ≤
      (targets.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card α) := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype, one_div]
  gcongr
  exact_mod_cast (Finset.card_le_card fun a ha =>
    List.mem_toFinset.mpr (Finset.mem_filter.mp ha).2).trans (List.toFinset_card_le targets)

/-- Convert a `Finset.dens` real upper bound on `F` covering `E ⊆ ↑F` into an `ENNReal`
`toOuterMeasure` bound under `PMF.uniformOfFintype`, without comparing `DecidablePred` instances. -/
theorem toOuterMeasure_uniformOfFintype_le_of_dens_le {α : Type*} [Fintype α] [Nonempty α]
    (E : Set α) (F : Finset α) {B : ℝ}
    (hsub : E ⊆ (F : Set α)) (hdens : (F.dens : ℝ) ≤ B) :
    (PMF.uniformOfFintype α).toOuterMeasure E ≤ ENNReal.ofReal B := by
  have hB0 : 0 ≤ B := (by positivity : (0 : ℝ) ≤ (F.dens : ℝ)).trans hdens
  have hc_pos : 0 < Fintype.card α := Fintype.card_pos
  have hd : (F.card : ℝ) / Fintype.card α ≤ B := by
    simpa only [Finset.nnratCast_dens, Finset.dens_eq_card_div_card, NNRat.cast_div,
      NNRat.cast_natCast] using hdens
  have hcard_enn : (F.card : ℝ≥0∞) ≤ ENNReal.ofReal B * Fintype.card α := by
    simpa [ENNReal.ofReal_mul hB0] using
      ENNReal.ofReal_le_ofReal ((div_le_iff₀ (Nat.cast_pos.mpr hc_pos)).mp hd)
  calc (PMF.uniformOfFintype α).toOuterMeasure E
      ≤ (PMF.uniformOfFintype α).toOuterMeasure (F : Set α) :=
        MeasureTheory.measure_mono hsub
    _ = (F.card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
      rw [PMF.toOuterMeasure_apply_finset]
      simp [PMF.uniformOfFintype_apply]
    _ ≤ (ENNReal.ofReal B * Fintype.card α) * (Fintype.card α : ℝ≥0∞)⁻¹ := by gcongr
    _ = ENNReal.ofReal B := by
      rw [mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hc_pos.ne')
        (ENNReal.natCast_ne_top _), mul_one]

/-- Marginal identity for `PMF.uniformOfFintype` along the first projection of `e : γ ≃ α × β`. -/
theorem toOuterMeasure_uniformOfFintype_fst {α β γ : Type*}
    [Fintype α] [Nonempty α] [Finite β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (e : γ ≃ α × β) (P : α → Prop) :
    (PMF.uniformOfFintype γ).toOuterMeasure {z | P (e z).1} =
      (PMF.uniformOfFintype α).toOuterMeasure {a | P a} := by
  let _ : Fintype β := Fintype.ofFinite β
  have hmap : (PMF.uniformOfFintype γ).map (Prod.fst ∘ e) = PMF.uniformOfFintype α := by
    rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv e, uniformOfFintype_prod_map_fst]
  rw [← hmap, PMF.toOuterMeasure_map_apply]
  rfl

/-- Conditional union bound for `PMF.uniformOfFintype` along `e : γ ≃ α × β`: if `¬ G` has
probability at most `p_top` on `α`, and for every `a` with `G a` the fiber bad event has
probability at most `p_bot` on `β`, then `Bad` has probability at most `p_top + p_bot` on `γ`. -/
theorem toOuterMeasure_uniformOfFintype_cond_le {α β γ : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (e : γ ≃ α × β) (G : α → Prop) (Bad : γ → Prop) {p_top p_bot : ℝ≥0∞}
    (htop : (PMF.uniformOfFintype α).toOuterMeasure {a | ¬ G a} ≤ p_top)
    (hbot : ∀ a : α, G a →
      (PMF.uniformOfFintype β).toOuterMeasure {b | Bad (e.symm (a, b))} ≤ p_bot) :
    (PMF.uniformOfFintype γ).toOuterMeasure {z | Bad z} ≤ p_top + p_bot := by
  rw [← PMF.uniformOfFintype_map_equiv e.symm, PMF.toOuterMeasure_map_apply,
    ← uniformOfFintype_prod]
  refine (toOuterMeasure_bind_le_add _ _ {a | ¬ G a} _ p_bot fun a _ ha => ?_).trans
    (add_le_add htop le_rfl)
  rw [PMF.toOuterMeasure_map_apply]
  exact hbot a (not_not.mp ha)

/-- **Fixed-target hitting bound for `m` i.i.d. uniform draws**: a fixed element `a : α` appears
among `List.ofFn f` for `f ← PMF.iid (PMF.uniformOfFintype α) m` with probability at most
`m / Fintype.card α`. -/
theorem mem_ofFn_iid_uniformOfFintype_le {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (a : α) (m : ℕ) :
    ((PMF.iid (PMF.uniformOfFintype α) m).map fun f => decide (a ∈ List.ofFn f)) true ≤
      (m : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
  refine (PMF.map_true_le_sum _ (Finset.univ : Finset (Fin m))
    (F := fun i f => decide (f i = a)) fun f _ hf => ?_).trans ?_
  · simp only [decide_eq_true_eq, List.mem_ofFn] at hf
    obtain ⟨i, hi⟩ := hf
    exact ⟨i, Finset.mem_univ i, by simp [hi]⟩
  · have hcoord (i : Fin m) :
        ((PMF.iid (PMF.uniformOfFintype α) m).map fun f => decide (f i = a)) true =
          (Fintype.card α : ℝ≥0∞)⁻¹ := by
      rw [← PMF.piFin_const, show (fun f : Fin m → α => decide (f i = a)) =
        (fun x : α => decide (x = a)) ∘ (fun f => f i) from rfl, ← PMF.map_comp,
        PMF.piFin_map_eval, PMF.map_apply,
        tsum_eq_single a (fun x hx => by simp [hx])]
      simp [PMF.uniformOfFintype_apply]
    simp [hcoord, div_eq_mul_inv]

/-- **Avoidance lower bound for `m` i.i.d. uniform draws**: if a Boolean test `P` returns `true`
whenever `a ∉ List.ofFn f`, then `1 ≤ ((PMF.iid (PMF.uniformOfFintype α) m).map P) true +
m / Fintype.card α`. -/
theorem one_le_map_true_add_of_not_mem_ofFn_iid {α : Type*} [Fintype α] [Nonempty α]
    (a : α) (m : ℕ) (P : (Fin m → α) → Bool)
    (hP : ∀ f, a ∉ List.ofFn f → P f = true) :
    1 ≤ ((PMF.iid (PMF.uniformOfFintype α) m).map P) true +
      (m : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
  classical
  have hsub := PMF.map_true_le_add (PMF.iid (PMF.uniformOfFintype α) m)
    (E := Function.const _ true) (A := P) (B := fun f => decide (a ∈ List.ofFn f))
    fun f _ _ => by
      by_cases hm : a ∈ List.ofFn f
      · exact Or.inr (decide_eq_true hm)
      · exact Or.inl (hP f hm)
  rw [PMF.map_const, PMF.pure_apply_self] at hsub
  exact hsub.trans (add_le_add le_rfl (mem_ofFn_iid_uniformOfFintype_le a m))

/-- If `f a b` is injective in its uniform first coordinate `a : α` for every fixed `b : β`,
then any outcome `y : γ` occurs under `(PMF.uniformOfFintype α).bind fun a => μ.map fun b => f a b`
with probability at most `(Fintype.card α : ℝ≥0∞)⁻¹`. -/
theorem uniformOfFintype_bind_map_le_inv {α β γ : Type*} [Fintype α] [Nonempty α]
    (μ : PMF β) (f : α → β → γ)
    (hinj : ∀ b a₁ a₂, f a₁ b = f a₂ b → a₁ = a₂) (y : γ) :
    ((PMF.uniformOfFintype α).bind fun a => μ.map fun b => f a b) y ≤
      (Fintype.card α : ℝ≥0∞)⁻¹ := by
  classical
  simp_rw [← _root_.PMF.bind_pure_comp, Function.comp_def]
  rw [_root_.PMF.bind_comm]
  simp only [_root_.PMF.bind_apply, _root_.PMF.pure_apply]
  have hrow : ∀ b, (∑' a : α, (PMF.uniformOfFintype α) a * if y = f a b then (1 : ℝ≥0∞) else 0) ≤
      (Fintype.card α : ℝ≥0∞)⁻¹ := by
    intro b
    rw [tsum_fintype]
    by_cases hex : ∃ a₀ : α, y = f a₀ b
    · obtain ⟨a₀, ha₀⟩ := hex
      rw [Finset.sum_eq_single a₀]
      · simp [ha₀, PMF.uniformOfFintype_apply]
      · intro a _ hne
        have hneq : y ≠ f a b := fun h => hne (hinj b a₀ a (ha₀.symm.trans h)).symm
        simp [hneq]
      · intro hnot
        exact absurd (Finset.mem_univ a₀) hnot
    · simp only [not_exists] at hex
      have h0 : ∀ a : α, (if y = f a b then (Fintype.card α : ℝ≥0∞)⁻¹ else 0) = 0 :=
        fun a => ite_eq_right_iff.mpr fun h => absurd h (hex a)
      simp [PMF.uniformOfFintype_apply, h0]
  have hsum : (∑' b : β, μ b *
      ∑' a : α, (PMF.uniformOfFintype α) a * if y = f a b then (1 : ℝ≥0∞) else 0) ≤
      ∑' b : β, μ b * (Fintype.card α : ℝ≥0∞)⁻¹ :=
    tsum_le_tsum fun b => mul_le_mul_right (hrow b) _
  exact hsum.trans_eq (by rw [ENNReal.tsum_mul_right, _root_.PMF.tsum_coe, one_mul])

end Cslib.Probability.PMF
