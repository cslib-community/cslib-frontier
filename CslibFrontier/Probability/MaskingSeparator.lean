/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MaskingSpillover

/-!
# Masked Gaussian traces with spill-over, given separating randomness

`Cslib.Probability.pairwiseClose_spillRecord_wholeTrace` bounds `q` masked Gaussian traces in
which trace `j` adds a spill-over of block `j - 1` to block `j`'s own leakage. Here both parts
may also depend on further randomness `c`, drawn from a law `ν` that is the same for every secret
and independent of the blocks' randomness: for example the inputs of a separator block run
between two independent sessions, which every boundary sample then reads in place of the other
session.

**Mixtures** (`Cslib.Privacy.PairwiseClose.mixture`,
`Cslib.Privacy.PairwiseClose.finsetSum_smul`). If the laws `P s c` are `(ε, δ)`-pairwise close
across secrets `s` for every `c`, so are their mixtures over a probability measure `ν` that does
not depend on `s`: `∑ c, ν c P s c (A) ≤ ∑ c, ν c (exp ε · P s' c (A) + δ)`. The mixing law must
not depend on the secret; if it does, the mixtures need not be close.

**The record** (`Cslib.Probability.sepRecord`). Draw `c ~ ν` on a countable set and, independently,
`w j ~ μ` for each of `q` blocks; sample `k` of trace `j` is
`g c j (w j) k + h c (j - 1) (w (j - 1)) k` plus independent centred Gaussian noise of variance
`V`. Given `c` this is `Cslib.Probability.spillRecord μ (g c) (h c) V`, so the record is the
`ν`-mixture of spill-over records (`Cslib.Probability.sepRecord_eq_bind`).

**The bound** (`Cslib.Probability.pairwiseClose_sepRecord_wholeTrace`). If, for every value of
`c`, the mean over `w` of every trace is the same for all secrets (it may depend on `c`) and every
block's own leakage and spill-over stay jointly within `R` of their means, the records with noise
variance `v + v`, `σsq ≤ v`, are `(q · wholeTraceCost R σsq + log (1 / δ), δ)`-pairwise close: the
cost of `Cslib.Probability.pairwiseClose_spillRecord_wholeTrace`, with no charge for `c`. The proof
gives the attacker `c`. The hypotheses that `ν` does not depend on the secret and that `c` is
independent of the blocks' randomness are built into `sepRecord`; the law `μ` of the blocks'
randomness may depend on the secret.

The statements and proofs are ours.

## Main definitions

* `Cslib.Probability.sepRecord`: the law of `q` traces with spill-over and separating randomness.

## Main results

* `Cslib.Privacy.PairwiseClose.mixture`: mixtures of pairwise-close laws over a common
  probability measure are pairwise close.
* `Cslib.Privacy.PairwiseClose.finsetSum_smul`: the same for finite mixtures of total weight at
  most `1`.
* `Cslib.Probability.pairwiseClose_sepRecord_wholeTrace`: traces with spill-over and separating
  randomness are pairwise close with the whole-trace cost per block.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal ENNReal

namespace Cslib.Privacy.PairwiseClose

variable {S C Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} {δ : ℝ≥0∞}

/-- **Mixtures.** If the laws `P s c` are `(ε, δ)`-pairwise close across secrets for every `c`,
their mixtures `ν.bind (P s)` over a probability measure `ν` that does not depend on the secret
are `(ε, δ)`-pairwise close. -/
theorem mixture [MeasurableSpace C] (ν : Measure C) [IsProbabilityMeasure ν] {P : S → C → Measure Ω}
    (hP : ∀ s, AEMeasurable (P s) ν) (h : ∀ c, PairwiseClose (fun s => P s c) ε δ) :
    PairwiseClose (fun s => ν.bind (P s)) ε δ := fun s s' A hA => by
  rw [Measure.bind_apply hA (hP s), Measure.bind_apply hA (hP s')]
  calc ∫⁻ c, P s c A ∂ν ≤ ∫⁻ c, ENNReal.ofReal (exp ε) * P s' c A + δ ∂ν :=
        lintegral_mono fun c => h c s s' A hA
    _ = ENNReal.ofReal (exp ε) * ∫⁻ c, P s' c A ∂ν + δ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- **Finite mixtures.** If the laws `P s c` are `(ε, δ)`-pairwise close across secrets for every
`c`, their mixtures `∑ c, ν c • P s c` with weights of total at most `1` that do not depend on the
secret are `(ε, δ)`-pairwise close. -/
theorem finsetSum_smul [Fintype C] {ν : C → ℝ≥0∞} (hν : ∑ c, ν c ≤ 1) {P : S → C → Measure Ω}
    (h : ∀ c, PairwiseClose (fun s => P s c) ε δ) :
    PairwiseClose (fun s => ∑ c, ν c • P s c) ε δ := fun s s' A hA => by
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  calc ∑ c, ν c * P s c A ≤ ∑ c, ν c * (ENNReal.ofReal (exp ε) * P s' c A + δ) :=
        Finset.sum_le_sum fun c _ => mul_le_mul_right (h c s s' A hA) _
    _ = ENNReal.ofReal (exp ε) * ∑ c, ν c * P s' c A + (∑ c, ν c) * δ := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _
    _ ≤ ENNReal.ofReal (exp ε) * ∑ c, ν c * P s' c A + δ := by
        gcongr
        exact (mul_le_mul_left hν δ).trans_eq (one_mul δ)

end Cslib.Privacy.PairwiseClose

namespace Cslib.Probability

variable {C W : Type*} [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C]
  [Finite W] [MeasurableSpace W] [MeasurableSingletonClass W] {d q : ℕ} [NeZero q]

/-- **The law of `q` traces with spill-over and separating randomness.** Draw `c ~ ν` and,
independently, `w j ~ μ` for each block `j`; sample `k` of trace `j` is
`g c j (w j) k + h c (j - 1) (w (j - 1)) k` (indices in `Fin q`) plus independent centred Gaussian
noise of variance `V`. -/
@[expose] noncomputable def sepRecord (ν : Measure C) (μ : Measure W)
    (g h : C → Fin q → W → Fin d → ℝ) (V : ℝ≥0) : Measure (Fin q → Fin d → ℝ) :=
  (ν.prod ((Measure.pi fun _ : Fin q => μ).prod
    (Measure.pi fun _ : Fin q => Measure.pi fun _ : Fin d => gaussianReal 0 V))).map
      fun p j k => g p.1 j (p.2.1 j) k + h p.1 (j - 1) (p.2.1 (j - 1)) k + p.2.2 j k

/-- **Given the separating randomness, a record with spill-over.** The record is the `ν`-mixture
of `spillRecord μ (g c) (h c) V` over `c`. -/
theorem sepRecord_eq_bind (ν : Measure C) [SFinite ν] (μ : Measure W) [SFinite μ]
    (g h : C → Fin q → W → Fin d → ℝ) (V : ℝ≥0) :
    sepRecord ν μ g h V = ν.bind fun c => spillRecord μ (g c) (h c) V := by
  have hL : Measurable fun x : C × (Fin q → W) => fun j k =>
      g x.1 j (x.2 j) k + h x.1 (j - 1) (x.2 (j - 1)) k := measurable_of_countable _
  have hF : Measurable fun p : C × (Fin q → W) × (Fin q → Fin d → ℝ) =>
      fun j k => g p.1 j (p.2.1 j) k + h p.1 (j - 1) (p.2.1 (j - 1)) k + p.2.2 j k :=
    (hL.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
      (measurable_snd.comp measurable_snd)
  ext A hA
  rw [sepRecord, Measure.map_apply hF hA, Measure.prod_apply (hF hA),
    Measure.bind_apply hA (measurable_of_countable _).aemeasurable]
  refine lintegral_congr fun c => ?_
  have hFc : Measurable fun p : (Fin q → W) × (Fin q → Fin d → ℝ) =>
      fun j k => g c j (p.1 j) k + h c (j - 1) (p.1 (j - 1)) k + p.2 j k :=
    hF.comp (measurable_const.prodMk measurable_id)
  rw [spillRecord, Measure.map_apply hFc hA]
  rfl

/-- **Masked Gaussian traces with spill-over and separating randomness are pairwise close.**
Under secret `s`, draw `c ~ ν` (the same law for every secret) and, independently, block `j`'s
randomness `w j ~ μ s` on a finite set, independently across blocks; trace `j` is
`g s c j (w j) + h s c (j - 1) (w (j - 1))` plus Gaussian noise of variance `v + v`, `σsq ≤ v`,
independent across samples and traces (`sepRecord`). If, for every `c`, the mean over `w` of
every trace is the same for all secrets and every block's own leakage and spill-over are jointly
within `R` of their means, then for every `0 < δ` the records are
`(q · wholeTraceCost R σsq + log (1 / δ), δ)`-pairwise close. -/
theorem pairwiseClose_sepRecord_wholeTrace {S : Type*} [Fintype W] (ν : Measure C)
    [IsProbabilityMeasure ν] (μ : S → Measure W) [∀ s, IsProbabilityMeasure (μ s)]
    (g h : S → C → Fin q → W → Fin d → ℝ)
    {m : C → Fin q → Fin d → ℝ} {R σsq : ℝ} {v : ℝ≥0} (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hm : ∀ s c j, mixMean (fun x => (μ s).real {x}) (g s c j) +
      mixMean (fun x => (μ s).real {x}) (h s c (j - 1)) = m c j)
    (hR : ∀ s c j w, ∑ k, (g s c j w k - mixMean (fun x => (μ s).real {x}) (g s c j) k) ^ 2 +
      ∑ k, (h s c j w k - mixMean (fun x => (μ s).real {x}) (h s c j) k) ^ 2 ≤ R ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose (fun s => sepRecord ν (μ s) (g s) (h s) (v + v))
      (q * wholeTraceCost R σsq + log (1 / δ)) (ENNReal.ofReal δ) := by
  simp only [sepRecord_eq_bind]
  exact Cslib.Privacy.PairwiseClose.mixture ν (fun _ => (measurable_of_countable _).aemeasurable)
    fun c => pairwiseClose_spillRecord_wholeTrace μ (fun s => g s c) (fun s => h s c) hσ hv
      (fun s j => hm s c j) (fun s j w => hR s c j w) hδ

/-! ### A witness: a masked bit whose spill-over is read together with a separator bit -/

/-- The uniform law of a bit. -/
private noncomputable def coinLaw : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private instance : IsProbabilityMeasure coinLaw :=
  ⟨by simp [coinLaw, ← two_mul, ENNReal.mul_inv_cancel]⟩

private theorem coinLaw_real (r : Bool) : coinLaw.real {r} = 1 / 2 := by
  cases r <;> simp [coinLaw, measureReal_def, ENNReal.toReal_inv]

/-- The indicator of a bit. -/
private def ind (b : Bool) : ℝ := if b then 1 else 0

/-- Block `j` leaks both shares `r` and `x xor r` of the secret bit `x` in its own trace. -/
private def bitOwn (x : Bool) (_ : Bool) (_ : Fin 100) (r : Bool) : Fin 2 → ℝ :=
  ![ind r, ind (xor x r)]

/-- The next trace sees the second share combined with the separator bit `c`, and `c` itself. -/
private def bitSep (x : Bool) (c : Bool) (_ : Fin 100) (r : Bool) : Fin 2 → ℝ :=
  ![ind (xor c (xor x r)), ind c]

/-- A concrete, assumption-free witness: `100` traces of a masked bit whose spill-over also reads
a uniform separator bit, noise variance `2` and `δ = 1 / 2`. The hypotheses of
`pairwiseClose_sepRecord_wholeTrace` are satisfiable with `R = 1`, and the common mean depends on
the separator bit. -/
private example :
    Cslib.Privacy.PairwiseClose
      (fun x => sepRecord coinLaw coinLaw (bitOwn x) (bitSep x) (1 + 1))
      ((100 : ℕ) * wholeTraceCost 1 1 + log (1 / (1 / 2))) (ENNReal.ofReal (1 / 2)) := by
  refine pairwiseClose_sepRecord_wholeTrace coinLaw (fun _ => coinLaw) bitOwn bitSep
    (m := fun c _ => ![1, 1 / 2 + ind c]) one_pos le_rfl (fun x c j => ?_) (fun x c j r => ?_)
    (by norm_num)
  · funext k
    fin_cases k <;> cases x <;> cases c <;>
      simp [mixMean, coinLaw_real, bitOwn, bitSep, ind] <;> norm_num
  · cases x <;> cases c <;> cases r <;>
      simp [mixMean, coinLaw_real, bitOwn, bitSep, ind, Fin.sum_univ_two] <;> norm_num

end Cslib.Probability
