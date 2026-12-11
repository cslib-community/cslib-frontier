/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith

/-!
# Weighted support sums and good-event coupling bounds

Shared `PMF` machinery for coupling proofs that weight good states by an extension factor `w s`
(such as `(Fintype.card α) ^ |table|` for a lazy random oracle or partial permutation table):

* `Cslib.Probability.PMF.abs_sub_le_of_good_le`: if a coupled distribution `pCoupled` has first
  marginal `pIdeal` and satisfies `Pr[out = b ∧ ¬bad] ≤ pReal b` for both `b : Bool`, then
  `|pReal true - pIdeal true| ≤ Pr[bad]`.
* `Cslib.Probability.PMF.toOuterMeasure_good_le_of_weighted`: derive `Pr[out = b ∧ ¬bad] ≤
  (μ.bind realRun) b` from per-state extension lower bounds and weighted pointwise bounds.
* `Cslib.Probability.PMF.weightedSupportSum` and combinators (`_pure`, `_le_sum`, `_map`,
  `_bind_le`, `_uniformOfFintype_map_le`, `_uniformOfFinset_map_le`): algebraic composition rules
  for weighted support sums across `PMF.pure`, `PMF.map`, `PMF.bind`, and uniform distributions.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-- Two-sided distinguishing bound from one-sided good-event dominance: if `pCoupled` has first
marginal `pIdeal` and satisfies `Pr[out = b ∧ ¬bad] ≤ pReal b` for both `b : Bool`, then
`|(pReal true).toReal - (pIdeal true).toReal| ≤ (pCoupled.toOuterMeasure {x | bad x.2}).toReal`. -/
theorem abs_sub_le_of_good_le {σ : Type}
    (pReal pIdeal : _root_.PMF Bool) (pCoupled : _root_.PMF (Bool × σ)) (bad : σ → Prop)
    (hmarg : pCoupled.map Prod.fst = pIdeal)
    (hdom : ∀ b : Bool, pCoupled.toOuterMeasure {x | x.1 = b ∧ ¬bad x.2} ≤ pReal b) :
    |(pReal true).toReal - (pIdeal true).toReal| ≤
      (pCoupled.toOuterMeasure {x | bad x.2}).toReal := by
  have hbound (b : Bool) : pIdeal b ≤ pReal b + pCoupled.toOuterMeasure {x | bad x.2} := by
    have heq : pIdeal b = pCoupled.toOuterMeasure {x | x.1 = b} := by
      rw [← hmarg, _root_.PMF.map_apply, _root_.PMF.toOuterMeasure_apply]
      refine tsum_congr fun ⟨b', s⟩ => ?_
      by_cases h : b = b' <;> simp [h, eq_comm]
    rw [heq]
    calc
      pCoupled.toOuterMeasure {x | x.1 = b}
          ≤ pCoupled.toOuterMeasure ({x | x.1 = b ∧ ¬bad x.2} ∪ {x | bad x.2}) :=
            MeasureTheory.measure_mono fun x hx => by
              by_cases hb : bad x.2
              · exact Or.inr hb
              · exact Or.inl ⟨hx, hb⟩
      _ ≤ pCoupled.toOuterMeasure {x | x.1 = b ∧ ¬bad x.2} +
            pCoupled.toOuterMeasure {x | bad x.2} :=
            MeasureTheory.measure_union_le _ _
      _ ≤ pReal b + pCoupled.toOuterMeasure {x | bad x.2} :=
            add_le_add (hdom b) le_rfl
  have hbadNe : pCoupled.toOuterMeasure {x | bad x.2} ≠ ⊤ := toOuterMeasure_ne_top _ _
  have hT := hbound true
  have hF := hbound false
  ennreal_to_real at hT hF
  have hr := toReal_true_add_toReal_false pReal
  have hi := toReal_true_add_toReal_false pIdeal
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

open scoped Classical in
/-- One-sided good-event dominance from weighted pointwise consistency over a random object
`μ : PMF ι`: if every good supported state `s` has extension weight `(w s)⁻¹` against `μ`, and for
every `f : ι` the weighted sum over good `f`-consistent states is at most `realRun f b`, then
`Pr[out = b ∧ ¬bad] ≤ (μ.bind realRun) b`. -/
theorem toOuterMeasure_good_le_of_weighted {ι σ : Type}
    (μ : _root_.PMF ι) (realRun : ι → _root_.PMF Bool) (pCoupled : _root_.PMF (Bool × σ))
    (bad : σ → Prop) (agrees : ι → σ → Prop) (w : σ → ℝ≥0∞)
    (hext : ∀ b s, (b, s) ∈ pCoupled.support → ¬bad s →
      1 ≤ w s * μ.toOuterMeasure {f | agrees f s})
    (hpoint : ∀ f b,
      (∑' s : σ, if ¬bad s ∧ agrees f s then pCoupled (b, s) * w s else 0) ≤ realRun f b)
    (b : Bool) :
    pCoupled.toOuterMeasure {x | x.1 = b ∧ ¬bad x.2} ≤ (μ.bind realRun) b := by
  have h1 : pCoupled.toOuterMeasure {x | x.1 = b ∧ ¬bad x.2} =
      ∑' s : σ, if ¬bad s then pCoupled (b, s) else 0 := by
    rw [_root_.PMF.toOuterMeasure_apply, tsum_prod', tsum_eq_single b]
    · refine tsum_congr fun s => ?_
      by_cases hs : bad s <;> simp [hs]
    · intro b' hb'
      exact tsum_eq_zero_iff.mpr fun s => by simp [hb']
  rw [h1, _root_.PMF.bind_apply]
  calc
    ∑' s : σ, (if ¬bad s then pCoupled (b, s) else 0)
        ≤ ∑' s : σ, ∑' f : ι,
            μ f * (if ¬bad s ∧ agrees f s then pCoupled (b, s) * w s else 0) := by
          refine tsum_le_tsum fun s => ?_
          by_cases hs : bad s
          · simp [hs]
          · simp only [hs, not_false_eq_true, true_and, ↓reduceIte]
            by_cases hsupp : (b, s) ∈ pCoupled.support
            · have hle := hext b s hsupp hs
              rw [_root_.PMF.toOuterMeasure_apply] at hle
              calc
                pCoupled (b, s)
                    = pCoupled (b, s) * 1 := (mul_one _).symm
                _ ≤ pCoupled (b, s) * (w s * ∑' f : ι, Set.indicator {f | agrees f s} (⇑μ) f) :=
                    mul_le_mul_of_nonneg_left hle zero_le
                _ = ∑' f : ι, μ f * (if agrees f s then pCoupled (b, s) * w s else 0) := by
                    rw [← mul_assoc, ← ENNReal.tsum_mul_left]
                    refine tsum_congr fun f => ?_
                    by_cases hf : agrees f s <;> simp [hf, mul_comm]
            · rw [(_root_.PMF.apply_eq_zero_iff _ _).mpr hsupp]
              simp
    _ = ∑' f : ι, μ f * ∑' s : σ,
          (if ¬bad s ∧ agrees f s then pCoupled (b, s) * w s else 0) := by
        rw [tsum_comm]
        exact tsum_congr fun f => ENNReal.tsum_mul_left
    _ ≤ ∑' f : ι, μ f * realRun f b :=
        tsum_le_tsum fun f => mul_le_mul_of_nonneg_left (hpoint f b) zero_le

open scoped Classical in
/-- Sum of `p a * w a` over outcomes `a ∈ p.support` satisfying `Q a`. -/
@[expose] noncomputable def weightedSupportSum {α : Type*} (p : _root_.PMF α) (Q : α → Prop)
    (w : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a : α, if a ∈ p.support ∧ Q a then p a * w a else 0

open scoped Classical in
@[simp] theorem weightedSupportSum_pure {α : Type*} (a : α) (Q : α → Prop) (w : α → ℝ≥0∞) :
    weightedSupportSum (_root_.PMF.pure a) Q w = if Q a then w a else 0 := by
  unfold weightedSupportSum
  rw [tsum_eq_single a]
  · simp
  · intro x hx
    simp [hx]

open scoped Classical in
theorem weightedSupportSum_univ_eq {α : Type*} (p : _root_.PMF α) (w : α → ℝ≥0∞) :
    weightedSupportSum p (fun _ => True) w = ∑' a : α, p a * w a := by
  unfold weightedSupportSum
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · simp [ha]
  · simp [ha, (_root_.PMF.apply_eq_zero_iff _ _).mpr ha]

open scoped Classical in
theorem weightedSupportSum_mono {α : Type*} {p : _root_.PMF α} {Q₁ Q₂ : α → Prop}
    {w₁ w₂ : α → ℝ≥0∞}
    (hQ : ∀ a ∈ p.support, Q₁ a → Q₂ a)
    (hw : ∀ a ∈ p.support, Q₁ a → w₁ a ≤ w₂ a) :
    weightedSupportSum p Q₁ w₁ ≤ weightedSupportSum p Q₂ w₂ := by
  refine tsum_le_tsum fun a => ?_
  split_ifs with h1 h2 h2
  · exact mul_le_mul_of_nonneg_left (hw a h1.1 h1.2) zero_le
  · exact absurd ⟨h1.1, hQ a h1.1 h1.2⟩ h2
  · exact zero_le
  · exact le_rfl

open scoped Classical in
/-- Push a `weightedSupportSum` back along `PMF.map f`. -/
theorem weightedSupportSum_map {α β : Type*} (p : _root_.PMF α) (f : α → β)
    (Q : β → Prop) (w : β → ℝ≥0∞) :
    weightedSupportSum (p.map f) Q w =
      weightedSupportSum p (fun a => Q (f a)) (fun a => w (f a)) := by
  unfold weightedSupportSum
  calc
    (∑' b : β, if b ∈ (p.map f).support ∧ Q b then (p.map f) b * w b else 0)
        = ∑' b : β, ∑' a : α, if a ∈ p.support ∧ Q b ∧ b = f a then p a * w b else 0 := by
          refine tsum_congr fun b => ?_
          by_cases hqb : Q b
          · by_cases hsupp : b ∈ (p.map f).support
            · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hsupp, hqb⟩ h), _root_.PMF.map_apply,
                ← ENNReal.tsum_mul_right]
              refine tsum_congr fun a => ?_
              by_cases ha : a ∈ p.support <;> by_cases hfb : b = f a
              · subst hfb; simp [ha, hqb]
              · simp [ha, hfb]
              · subst hfb; simp [ha, hqb, (_root_.PMF.apply_eq_zero_iff _ _).mpr]
              · simp [ha, hfb]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hsupp)]
              refine (tsum_eq_zero_iff.mpr fun a => ?_).symm
              by_cases ha : a ∈ p.support
              · have hne : b ≠ f a :=
                  fun h => hsupp ((_root_.PMF.mem_support_map_iff _ _ _).mpr ⟨a, ha, h.symm⟩)
                simp [hne]
              · simp [ha]
          · simp [hqb]
    _ = ∑' a : α, ∑' b : β, if a ∈ p.support ∧ Q b ∧ b = f a then p a * w b else 0 := tsum_comm
    _ = ∑' a : α, if a ∈ p.support ∧ Q (f a) then p a * w (f a) else 0 := by
          refine tsum_congr fun a => ?_
          rw [tsum_eq_single (f a)]
          · by_cases ha : a ∈ p.support <;> by_cases hq : Q (f a) <;> simp [ha, hq]
          · intro b hb
            simp [hb]

open scoped Classical in
/-- Pull a `weightedSupportSum` across `p.bind k` via backwards predicate propagation
`hback : a ∈ p.support → b ∈ (k a).support → Q b → P a` and per-branch bound `hg`. -/
theorem weightedSupportSum_bind_le {α β : Type*} (p : _root_.PMF α) (k : α → _root_.PMF β)
    (P : α → Prop) (Q : β → Prop) (w : β → ℝ≥0∞) (g : α → ℝ≥0∞)
    (hback : ∀ a ∈ p.support, ∀ b ∈ (k a).support, Q b → P a)
    (hg : ∀ a ∈ p.support, P a → weightedSupportSum (k a) Q w ≤ g a) :
    weightedSupportSum (p.bind k) Q w ≤ weightedSupportSum p P g := by
  unfold weightedSupportSum at hg ⊢
  calc
    (∑' b : β, if b ∈ (p.bind k).support ∧ Q b then (p.bind k) b * w b else 0)
        ≤ ∑' b : β, ∑' a : α, if a ∈ p.support ∧ b ∈ (k a).support ∧ Q b then
            p a * (k a b * w b) else 0 := by
          refine tsum_le_tsum fun b => ?_
          split_ifs with hb
          · rw [_root_.PMF.bind_apply, ← ENNReal.tsum_mul_right]
            refine tsum_le_tsum fun a => ?_
            by_cases h1 : a ∈ p.support
            · by_cases h2 : b ∈ (k a).support
              · rw [ite_eq_left_iff.mpr fun h => absurd ⟨h1, h2, hb.2⟩ h, mul_assoc]
              · rw [(_root_.PMF.apply_eq_zero_iff _ _).mpr h2, mul_zero, zero_mul]
                exact zero_le
            · rw [(_root_.PMF.apply_eq_zero_iff _ _).mpr h1, zero_mul, zero_mul]
              exact zero_le
          · exact zero_le
    _ = ∑' a : α, ∑' b : β, if a ∈ p.support ∧ b ∈ (k a).support ∧ Q b then
          p a * (k a b * w b) else 0 := tsum_comm
    _ ≤ ∑' a : α, if a ∈ p.support ∧ P a then p a * g a else 0 := by
          refine tsum_le_tsum fun a => ?_
          by_cases ha : a ∈ p.support ∧ P a
          · rw [ite_eq_left_iff.mpr fun h => absurd ha h]
            simp only [ha.1, true_and]
            calc
              (∑' b : β, if b ∈ (k a).support ∧ Q b then p a * ((k a) b * w b) else 0)
                  = p a * ∑' b : β, if b ∈ (k a).support ∧ Q b then k a b * w b else 0 := by
                    rw [← ENNReal.tsum_mul_left]
                    refine tsum_congr fun b => ?_
                    split_ifs <;> simp
              _ ≤ p a * g a := mul_le_mul_of_nonneg_left (hg a ha.1 ha.2) zero_le
          · rw [ite_eq_right_iff.mpr fun h => absurd h ha]
            exact le_of_eq (tsum_eq_zero_iff.mpr fun b => by
              split_ifs with hab
              · exact absurd ⟨hab.1, hback a hab.1 b hab.2.1 hab.2.2⟩ ha
              · rfl)

open scoped Classical in
/-- Single-branch weighted sum over `(PMF.uniformOfFinset s hs).map F` when only `v₀` can land in
`Q`, bounded by `R * (s.card : ℝ≥0∞)` -> `R`. -/
theorem weightedSupportSum_uniformOfFinset_map_le {α β : Type*} (s : Finset α) (hs : s.Nonempty)
    (F : α → β) (Q : β → Prop) (w : β → ℝ≥0∞) (v₀ : α) (R : ℝ≥0∞)
    (honly : ∀ v ∈ s, v ≠ v₀ → ¬Q (F v))
    (hgood : v₀ ∈ s → Q (F v₀) → w (F v₀) ≤ R * (s.card : ℝ≥0∞)) :
    weightedSupportSum ((uniformOfFinset s hs).map F) Q w ≤ R := by
  rw [weightedSupportSum_map]
  unfold weightedSupportSum
  rw [tsum_eq_single v₀]
  · split_ifs with hv
    · have hvs : v₀ ∈ s := (mem_support_uniformOfFinset_iff hs v₀).mp hv.1
      rw [uniformOfFinset_apply, ite_eq_left_iff.mpr fun h => absurd hvs h]
      calc
        (s.card : ℝ≥0∞)⁻¹ * w (F v₀)
            ≤ (s.card : ℝ≥0∞)⁻¹ * (R * (s.card : ℝ≥0∞)) :=
              mul_le_mul_of_nonneg_left (hgood hvs hv.2) zero_le
        _ = R * ((s.card : ℝ≥0∞)⁻¹ * (s.card : ℝ≥0∞)) := by ac_rfl
        _ = R := by
              rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne')
                (ENNReal.natCast_ne_top _), mul_one]
    · exact zero_le
  · intro v hv
    split_ifs with h
    · exfalso
      exact honly v ((mem_support_uniformOfFinset_iff hs v).mp h.1) hv h.2
    · rfl

open scoped Classical in
/-- Single-branch weighted sum over `(PMF.uniformOfFintype α).map F` when only `v₀` can land in
`Q`, bounded by `R * (Fintype.card α : ℝ≥0∞)` -> `R`. -/
theorem weightedSupportSum_uniformOfFintype_map_le {α β : Type*} [Fintype α] [Nonempty α]
    (F : α → β) (Q : β → Prop) (w : β → ℝ≥0∞) (v₀ : α) (R : ℝ≥0∞)
    (honly : ∀ v, v ≠ v₀ → ¬Q (F v))
    (hgood : Q (F v₀) → w (F v₀) ≤ R * (Fintype.card α : ℝ≥0∞)) :
    weightedSupportSum ((uniformOfFintype α).map F) Q w ≤ R := by
  simpa only [uniformOfFintype, Finset.card_univ] using
    weightedSupportSum_uniformOfFinset_map_le Finset.univ Finset.univ_nonempty F Q w v₀ R
      (fun v _ hv => honly v hv) (fun _ hq => hgood hq)

end Cslib.Probability.PMF
