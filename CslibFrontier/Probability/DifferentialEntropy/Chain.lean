/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.DifferentialEntropy
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import CslibFrontier.Foundations.MeasureTheory.Measure.ProdDensity
import CslibFrontier.Probability.DifferentialEntropy.Extended

/-!
# Chain rule for differential entropy

The joint density factors into a conditional density and the marginal density
of the conditioning coordinate. Taking logarithms and integrating gives the chain rule.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Theorem 2.7(d), p. 27.
-/

public section

namespace Cslib.Probability

open Cslib.ForMathlib.MeasureTheory.Measure
open MeasureTheory Real Cslib.ForMathlib.Analysis

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} [SigmaFinite μ] {ν : Measure β} [SigmaFinite ν]

/-- The joint log density splits into conditional and marginal terms. -/
theorem llr_joint_eq_add {P : Measure (α × β)} [IsFiniteMeasure P]
    (hc : P ≪ μ.prod P.snd) (hm : P.snd ≪ ν) :
    llr P (μ.prod ν) =ᵐ[P] fun z => llr P (μ.prod P.snd) z + llr P.snd ν z.2 := by
  have he := rnDeriv_prod_right μ P.snd ν
  have h : P ≪ μ.prod ν := hc.trans (Measure.AbsolutelyContinuous.rfl.prod hm)
  filter_upwards [h.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := μ.prod ν) hc),
    h.ae_le he, Measure.rnDeriv_pos hc, hc.ae_le (Measure.rnDeriv_ne_top P _),
    ae_of_ae_map (f := Prod.snd) (μ := P) measurable_snd.aemeasurable (Measure.rnDeriv_pos hm),
    ae_of_ae_map (f := Prod.snd) (μ := P) measurable_snd.aemeasurable
      (hm.ae_le (Measure.rnDeriv_ne_top P.snd ν))] with z hz he' ha hb hd₀ hd₁
  change 0 < P.snd.rnDeriv ν z.2 at hd₀
  change P.snd.rnDeriv ν z.2 ≠ ⊤ at hd₁
  rw [llr, ← hz, Pi.mul_apply, he', ENNReal.toReal_mul,
    log_mul (ENNReal.toReal_pos ha.ne' hb).ne' (ENNReal.toReal_pos hd₀.ne' hd₁).ne']
  rfl

/-- Two-coordinate chain rule. Integrability of the marginal and conditional log
densities suffices. -/
theorem diffEntropy_joint_eq_add {P : Measure (α × β)} [IsFiniteMeasure P]
    (hc : P ≪ μ.prod P.snd) (hm : P.snd ≪ ν)
    (hi : Integrable (llr P (μ.prod P.snd)) P) (hj : Integrable (llr P.snd ν) P.snd) :
    Integrable (llr P (μ.prod ν)) P ∧
    diffEntropy (μ.prod ν) (fun z => (P.rnDeriv (μ.prod ν) z).toReal) =
      diffEntropy (μ.prod P.snd) (fun z => (P.rnDeriv (μ.prod P.snd) z).toReal) +
      diffEntropy ν (fun y => (P.snd.rnDeriv ν y).toReal) := by
  have h : P ≪ μ.prod ν := hc.trans (Measure.AbsolutelyContinuous.rfl.prod hm)
  have hl := llr_joint_eq_add hc hm
  refine ⟨(hi.add (hj.comp_measurable measurable_snd)).congr hl.symm, ?_⟩
  rw [diffEntropy_eq_neg_log h, diffEntropy_eq_neg_log hc, diffEntropy_eq_neg_log hm,
    integral_neg, integral_neg, integral_neg]
  change -(∫ z, llr P (μ.prod ν) z ∂P) = _
  rw [integral_congr_ae hl, integral_add (g := fun z : α × β => llr P.snd ν z.2) hi
    (hj.comp_measurable measurable_snd), neg_add]
  exact congrArg (fun t => -(∫ z, llr P (μ.prod P.snd) z ∂P) + -t)
    (integral_map (μ := P) measurable_snd.aemeasurable hj.aestronglyMeasurable).symm

/-- Transporting a law and its reference together along a measurable embedding
preserves differential entropy and integrability of the log density. -/
theorem diffEntropy_map_embedding {P : Measure α} [SigmaFinite P] (h : P ≪ μ)
    {g : α → β} (hg : MeasurableEmbedding g) :
    diffEntropy μ (fun x => (P.rnDeriv μ x).toReal) =
        diffEntropy (μ.map g) (fun y => ((P.map g).rnDeriv (μ.map g) y).toReal) ∧
      (Integrable (llr P μ) P ↔ Integrable (llr (P.map g) (μ.map g)) (P.map g)) := by
  have hr := hg.rnDeriv_map P μ
  constructor
  · rw [← diffEntropy_comp_measurePreserving (MeasurePreserving.mk hg.measurable rfl) hg]
    exact diffEntropy_congr_ae (hr.symm.mono fun _ hx => congrArg ENNReal.toReal hx)
  · rw [integrable_map_measure (measurable_llr (P.map g) (μ.map g)).aestronglyMeasurable
      hg.measurable.aemeasurable]
    exact integrable_congr ((h.ae_eq hr).mono fun _ hx =>
      congrArg (fun x => Real.log (ENNReal.toReal x)) hx.symm)

/-- The empty tuple has the empty product law and zero differential entropy. -/
theorem diffEntropy_empty_tuple {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [IsEmpty ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure α)
    (X : Ω → ι → α) :
    let V := Measure.pi (fun _ : ι => μ)
    P.map X = V ∧ diffEntropy V (fun x => ((P.map X).rnDeriv V x).toReal) = 0 := by
  intro V
  have he : X = fun _ => (fun i => isEmptyElim i : ι → α) := funext fun _ => Subsingleton.elim _ _
  have h : P.map X = V := by
    simpa [V, he] using (Measure.pi_of_empty (fun _ : ι => μ)).symm
  have hv : SigmaFinite V := by rw [← h]; infer_instance
  refine ⟨h, ?_⟩
  rw [h, diffEntropy_congr_ae ((Measure.rnDeriv_self V).mono fun _ hx =>
    congrArg ENNReal.toReal hx)]
  simp [diffEntropy]

/-- The differential entropy of a finite sequence equals the sum of the entropies
of successive coordinates given their past. Only the first `n` coordinates are used.
Each conditional law has a density with integrable log. This suffices for every prefix. -/
theorem diffEntropy_eq_sum_conditional {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure α) [SigmaFinite μ]
    (X : ℕ → Ω → α) (n : ℕ) (hm : ∀ k < n, Measurable (X k)) :
    let S (k : ℕ) := P.map (fun ω (i : Fin k) => X i ω)
    let V (k : ℕ) := Measure.pi (fun _ : Fin k => μ)
    let T (k : ℕ) := P.map (fun ω => (X k ω, fun i : Fin k => X i ω))
    (∀ k < n, T k ≪ μ.prod (S k) ∧ Integrable (llr (T k) (μ.prod (S k))) (T k)) →
    diffEntropy (V n) (fun x => ((S n).rnDeriv (V n) x).toReal) =
      ∑ k ∈ Finset.range n,
        diffEntropy (μ.prod (S k)) (fun z => ((T k).rnDeriv (μ.prod (S k)) z).toReal) := by
  intro S V T ht
  let H (k : ℕ) := diffEntropy (V k) (fun x => ((S k).rnDeriv (V k) x).toReal)
  suffices ∀ j ≤ n, S j ≪ V j ∧ Integrable (llr (S j) (V j)) (S j) ∧
      H j = ∑ k ∈ Finset.range j,
        diffEntropy (μ.prod (S k)) (fun z => ((T k).rnDeriv (μ.prod (S k)) z).toReal) by
    obtain ⟨_, _, he⟩ := this n le_rfl
    exact he
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨h, hz⟩ := diffEntropy_empty_tuple P μ (fun ω (i : Fin 0) => X i ω)
    change S 0 = V 0 at h
    have hv : SigmaFinite (V 0) := by unfold V; infer_instance
    refine ⟨h ▸ .rfl, ?_, by simpa only [Finset.range_zero, Finset.sum_empty] using hz⟩
    rw [h]
    exact (integrable_zero _ _ _).congr (llr_self _).symm
  | succ k ih =>
    intro hk'
    obtain ⟨h₁, h₂, hsum⟩ := ih (Nat.le_of_succ_le hk')
    have hpre (j : ℕ) (hj : j ≤ n) : Measurable (fun ω (i : Fin j) => X i ω) :=
      Measurable.of_eval fun i : Fin j => hm i (i.isLt.trans_le hj)
    have hpair := (hm k hk').prodMk (hpre k (Nat.le_of_succ_le hk'))
    have hsnd : (T k).snd = S k := Measure.map_map measurable_snd hpair
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => α) (Fin.last k)
    have hv : MeasurePreserving e (V (k + 1)) (μ.prod (V k)) :=
      measurePreserving_piFinSuccAbove (fun _ => μ) (Fin.last k)
    have he : (S (k + 1)).map e = T k := by
      unfold S
      rw [Measure.map_map e.measurable (hpre _ hk')]
      congr 1
      funext ω
      apply Prod.ext
      · rfl
      · funext i
        change X ((Fin.last k).succAbove i).val ω = _
        rw [Fin.succAbove_last]
        rfl
    have hsprob : IsProbabilityMeasure (S (k + 1)) :=
      (Measure.isProbabilityMeasure_map_iff (hpre _ hk').aemeasurable).mpr inferInstance
    have hsf' : SigmaFinite (V (k + 1)) := by unfold V; infer_instance
    have hprob : IsProbabilityMeasure (T k) :=
      (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).mpr inferInstance
    have hsf : SigmaFinite (V k) := by unfold V; infer_instance
    obtain ⟨h₃, h₄⟩ := ht k hk'
    rw [← hsnd] at h₁ h₂ h₃ h₄
    obtain ⟨hint, hstep⟩ := diffEntropy_joint_eq_add h₃ h₁ h₄ h₂
    rw [hsnd] at hstep
    have hdom := h₃.trans (Measure.AbsolutelyContinuous.rfl.prod h₁)
    rw [← he, ← hv.map_eq] at hdom
    have hac : S (k + 1) ≪ V (k + 1) := by
      simpa using hdom.map e.symm.measurable
    obtain ⟨hj, heq⟩ := diffEntropy_map_embedding hac e.measurableEmbedding
    rw [he, hv.map_eq] at hj heq
    refine ⟨hac, heq.mpr hint, ?_⟩
    change diffEntropy (V (k + 1)) _ = _
    rw [hj, hstep, Finset.sum_range_succ, ← hsum, add_comm]

end Cslib.Probability
