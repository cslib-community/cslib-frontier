/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRG.CtrDrbg.BadBound
public import CslibFrontier.Privacy.DifferentialPrivacy.Gaussian

/-!
# Gaussian traces of the CTR_DRBG key chain

This module discharges the per-key leakage hypothesis of `Cslib.CtrDrbg.closeTo_nextOutput` from
a trace model with one trace per AES call. Each of the `T` requests of a run makes four calls
(`Cslib.CtrDrbg.step`); call `i` of request `j` has the key `K_j`, the input `V_j + i + 1` and as
output the request's output `y_j`, one of the two halves of `K_{j+1}`, or `V_{j+1}`
(`Cslib.CtrDrbg.Run.call`). Its trace is a record of `d` samples whose means `μ j i` are an
arbitrary function of the call's key, input and output, and hence of every intermediate value of
the call, with independent Gaussian noise of variance `v`: the trace model of
`CslibFrontier.Probability.Distinguishing` at the granularity of one AES call. The observation
is the record of all `4T` traces, pushed through any measurable quantizer `Q`, such as an ADC, into
a countable type (`Cslib.CtrDrbg.gaussLeak`).

The key `K_j` is seen by exactly the calls of request `j`, as their key, and calls `1` and `2` of
request `j - 1`, which output its halves (`Cslib.CtrDrbg.Touches`); every other call is unchanged
when `K_j` changes (`Cslib.CtrDrbg.Run.call_setKey_of_not_touches`). So if the means of call
`(j, i)` differ by at most `a j i` in Euclidean norm, the squared distance of the mean records of
two values of `K_j` is at most `keySignal a j`, the sum of `a j' i ^ 2` over the calls that see
`K_j`, and the Gaussian closeness theorem (`Cslib.Privacy.pairwiseClose_pi_gaussianReal`) gives the
per-key hypothesis for every `δ > 0` (`Cslib.CtrDrbg.pairwiseClose_gaussLeak`), hence closeness
of the next output in the ideal-cipher model (`Cslib.CtrDrbg.closeTo_nextOutput_gaussian`). Only
the `T` requests before the challenge are traced; the challenge request is not. With one bound
`a` for all calls, an interior key is seen by six traces, the first key by four and the last by
two, so `keySignal a j ≤ 6 a^2` (`Cslib.CtrDrbg.keySignal_const_le`).

## Main definitions

* `Cslib.CtrDrbg.Call`, `Cslib.CtrDrbg.Run.call`: the key, input and output of one AES call.
* `Cslib.CtrDrbg.Touches`, `Cslib.CtrDrbg.keySignal`: which calls see a key, and their signal.
* `Cslib.CtrDrbg.traceLaw`, `Cslib.CtrDrbg.gaussLeak`: the Gaussian trace record of a run and
  its quantized observation.

## Main results

* `Cslib.CtrDrbg.Run.call_setKey_of_not_touches`: per-call locality of the keys.
* `Cslib.CtrDrbg.pairwiseClose_gaussLeak`: the per-key leakage hypothesis from Gaussian traces.
* `Cslib.CtrDrbg.closeTo_nextOutput_gaussian`: the CTR_DRBG next output under Gaussian traces.
* `Cslib.CtrDrbg.keySignal_const_le`: six traces per key.

## References

* [E. Barker, J. Kelsey, *Recommendation for Random Number Generation Using Deterministic Random
  Bit Generators*, NIST SP 800-90A Rev. 1][BarkerKelsey2015], §10.2.1.2 and §10.2.1.5.1.
-/

open MeasureTheory ProbabilityTheory Cslib.Probability
open scoped ENNReal NNReal

public section

namespace Cslib.CtrDrbg

variable {Block : Type}

/-- What one AES call handles: its key, its input block and its output block. -/
structure Call (Block : Type) where
  /-- The key of the call, as its two halves. -/
  key : Block × Block
  /-- The input block, a counter block. -/
  input : Block
  /-- The output block. -/
  output : Block

/-- Call `i` of request `j` of a run: the key `K_j`, the input `V_j + i + 1`, and as output the
request's output `y_j` (`i = 0`), the halves of `K_{j+1}` (`i = 1, 2`) or `V_{j+1}` (`i = 3`), as
in `step`. -/
@[expose] def Run.call (c : Counter Block) {T : ℕ} (r : Run T Block) (j : Fin T) (i : Fin 4) :
    Call Block :=
  ⟨(r.state j.castSucc).key, c.next (r.state j.castSucc).v i,
    ![r.out j, (r.state j.succ).key.1, (r.state j.succ).key.2, (r.state j.succ).v] i⟩

/-- Call `i` of request `j'` sees the key of state `j`: as its key (`j' = j`), or as its output
(`j' + 1 = j` and `i = 1, 2`, the two halves). -/
@[expose] def Touches {T : ℕ} (j' : Fin T) (i : Fin 4) (j : Fin (T + 1)) : Prop :=
  j'.castSucc = j ∨ (j'.succ = j ∧ (i = 1 ∨ i = 2))

instance {T : ℕ} (j' : Fin T) (i : Fin 4) (j : Fin (T + 1)) : Decidable (Touches j' i j) := by
  unfold Touches
  infer_instance

/-- Replacing a key keeps the states of the run at other indices. -/
private theorem setKey_state_of_ne {T : ℕ} (r : Run T Block) {j x : Fin (T + 1)} (h : x ≠ j)
    (K : Block × Block) : (r.setKey j K).state x = r.state x :=
  Function.update_of_ne h _ _

/-- **Locality.** A call that does not see the key of state `j` is the same after that key is
replaced. -/
theorem Run.call_setKey_of_not_touches (c : Counter Block) {T : ℕ} (r : Run T Block)
    {j' : Fin T} {i : Fin 4} {j : Fin (T + 1)} (h : ¬Touches j' i j) (K : Block × Block) :
    (r.setKey j K).call c j' i = r.call c j' i := by
  simp only [Touches, not_or, not_and_or] at h
  obtain ⟨h1, h2⟩ := h
  have hv (x : Fin (T + 1)) : ((r.setKey j K).state x).v = (r.state x).v := by
    by_cases hx : x = j
    · subst hx
      simp [Run.setKey]
    · rw [setKey_state_of_ne r hx]
  simp only [Run.call, setKey_state_of_ne r h1, hv]
  congr 1
  fin_cases i
  · rfl
  · have h2' : j'.succ ≠ j := by simpa using h2
    simp [setKey_state_of_ne r h2']
  · have h2' : j'.succ ≠ j := by simpa using h2
    simp [setKey_state_of_ne r h2']
  · simp

/-- The signal that the calls seeing the key of state `j` carry about it: the sum of `a j' i ^ 2`
over the calls `(j', i)` with `Touches j' i j`. -/
@[expose] noncomputable def keySignal {T : ℕ} (a : Fin T → Fin 4 → ℝ) (j : Fin (T + 1)) : ℝ :=
  ∑ j', ∑ i, if Touches j' i j then a j' i ^ 2 else 0

variable {d : ℕ}

/-- The mean record of a run: trace `t`, call `(j, i) = finProdFinEquiv.symm t`, has mean
`μ j i` of the call. -/
@[expose] def traceMean (c : Counter Block) {T : ℕ} (μ : Fin T → Fin 4 → Call Block → Fin d → ℝ)
    (r : Run T Block) (t : Fin (T * 4)) : Fin d → ℝ :=
  μ (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
    (r.call c (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)

/-- The Gaussian trace record of a run: one trace of `d` samples per AES call, with means
`traceMean` and independent Gaussian noise of variance `v`. -/
@[expose] noncomputable def traceLaw (c : Counter Block) {T : ℕ}
    (μ : Fin T → Fin 4 → Call Block → Fin d → ℝ) (v : ℝ≥0) (r : Run T Block) :
    Measure (Fin (T * 4) → Fin d → ℝ) :=
  Measure.pi fun t => Measure.pi fun k => gaussianReal (traceMean c μ r t k) v

instance (c : Counter Block) {T : ℕ} (μ : Fin T → Fin 4 → Call Block → Fin d → ℝ) (v : ℝ≥0)
    (r : Run T Block) : IsProbabilityMeasure (traceLaw c μ v r) := by
  unfold traceLaw
  infer_instance

/-- The observation of a run: its Gaussian trace record pushed through the quantizer `Q` into a
countable discrete type. -/
@[expose] noncomputable def gaussLeak {O : Type} [MeasurableSpace O] [Countable O]
    [DiscreteMeasurableSpace O] (c : Counter Block) {T : ℕ}
    (μ : Fin T → Fin 4 → Call Block → Fin d → ℝ) (v : ℝ≥0)
    (Q : (Fin (T * 4) → Fin d → ℝ) → O) (r : Run T Block) : PMF O :=
  ((traceLaw c μ v r).map Q).toPMF

/-- Post-processing by a measurable map keeps pairwise closeness. -/
private theorem pairwiseClose_map {S Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : S → Measure Ω} {ε : ℝ} {δ : ℝ≥0∞} (h : Privacy.PairwiseClose P ε δ) {f : Ω → Ω'}
    (hf : Measurable f) : Privacy.PairwiseClose (fun s => (P s).map f) ε δ :=
  fun s s' A hA => by simpa only [Measure.map_apply hf hA] using h s s' _ (hf hA)

/-- The mean records of two values of the key of state `j` differ by at most `keySignal a j`. -/
private theorem sum_sq_traceMean_setKey_le (c : Counter Block) {T : ℕ}
    {μ : Fin T → Fin 4 → Call Block → Fin d → ℝ} {a : Fin T → Fin 4 → ℝ}
    (hμ : ∀ j i x x', ∑ k, (μ j i x k - μ j i x' k) ^ 2 ≤ a j i ^ 2) (r : Run T Block)
    (j : Fin (T + 1)) (K K' : Block × Block) :
    ∑ t, ∑ k, (traceMean c μ (r.setKey j K) t k - traceMean c μ (r.setKey j K') t k) ^ 2 ≤
      keySignal a j := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun j' _ => Finset.sum_le_sum fun i _ => ?_
  simp only [traceMean, Equiv.symm_apply_apply]
  split_ifs with h
  · exact hμ _ _ _ _
  · simp [Run.call_setKey_of_not_touches c r h]

/-- **The per-key hypothesis from Gaussian traces.** If the means of call `(j, i)` differ by at
most `a j i` and the noise variance is at least `σsq > 0`, then for every `δ > 0` the observation
is `(keySignal a j / σsq + log (1 / δ), δ)`-pairwise close in the key of state `j`, with every other
value of the run fixed. -/
theorem pairwiseClose_gaussLeak {O : Type} [MeasurableSpace O] [Countable O]
    [DiscreteMeasurableSpace O] (c : Counter Block) {T : ℕ}
    {μ : Fin T → Fin 4 → Call Block → Fin d → ℝ} {v : ℝ≥0} {σsq : ℝ} (hσ : 0 < σsq)
    (hv : σsq ≤ v) {a : Fin T → Fin 4 → ℝ}
    (hμ : ∀ j i x x', ∑ k, (μ j i x k - μ j i x' k) ^ 2 ≤ a j i ^ 2)
    {Q : (Fin (T * 4) → Fin d → ℝ) → O} (hQ : Measurable Q) {δ : ℝ} (hδ : 0 < δ)
    (j : Fin (T + 1)) (r : Run T Block) :
    Privacy.PairwiseClose (fun K => (gaussLeak c μ v Q (r.setKey j K)).toMeasure)
      (keySignal a j / σsq + Real.log (1 / δ)) (ENNReal.ofReal δ) := by
  simp only [gaussLeak, Measure.toPMF_toMeasure]
  exact pairwiseClose_map (Privacy.pairwiseClose_pi_gaussianReal
    (fun K => traceMean c μ (r.setKey j K)) hσ hv
    (sum_sq_traceMean_setKey_le c hμ r j) hδ) hQ

/-- A sum over an injective condition has at most one nonzero term. -/
private theorem sum_ite_eq_le {X Y : Type} [Fintype X] [DecidableEq Y] {f : X → Y}
    (hf : Function.Injective f) (y : Y) {b : ℝ} (hb : 0 ≤ b) :
    ∑ x, (if f x = y then b else 0) ≤ b := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have : (Finset.univ.filter fun x => f x = y).card ≤ 1 :=
    Finset.card_le_one.mpr fun x hx x' hx' =>
      hf ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hx').2.symm)
  exact mul_le_of_le_one_left hb (by exact_mod_cast this)

/-- **Six traces per key.** With one signal bound `a` for every call, the calls that see a key
carry at most `6 a^2`: four uses in its own request and two productions in the previous one. -/
theorem keySignal_const_le {T : ℕ} (a : ℝ) (j : Fin (T + 1)) :
    keySignal (fun _ _ => a) j ≤ 6 * a ^ 2 := by
  have h0 := sq_nonneg a
  calc keySignal (fun _ _ => a) j
      ≤ ∑ j' : Fin T, ((if j'.castSucc = j then 4 * a ^ 2 else 0) +
          (if j'.succ = j then 2 * a ^ 2 else 0)) := by
        refine Finset.sum_le_sum fun j' _ => ?_
        simp only [Fin.sum_univ_four, Touches]
        split_ifs <;> simp_all <;> nlinarith
    _ ≤ 4 * a ^ 2 + 2 * a ^ 2 := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (sum_ite_eq_le (Fin.castSucc_injective T) j (by positivity))
          (sum_ite_eq_le (Fin.succ_injective T) j (by positivity))
    _ = 6 * a ^ 2 := by ring

variable [Fintype Block] [DecidableEq Block] [Nonempty Block]

/-- **The CTR_DRBG next output under Gaussian traces.** With one Gaussian trace per AES call
whose means differ by at most `a j i` in Euclidean norm, noise variance at least `σsq > 0`, any
measurable quantizer, and any adversary making at most `q` forward or inverse cipher queries, the
next output is close to a uniform block within
`∑ j, (q · exp (keySignal a j / σsq + log (1 / δ)) / |Block|^2 + δ)`
`+ C(T+1, 2)/|Block|^2 + 6T/|Block|`, for every `δ > 0`, in the ideal-cipher model, with the `T`
requests before the challenge traced and the challenge request not traced. -/
theorem closeTo_nextOutput_gaussian {O α : Type} [MeasurableSpace O] [Countable O]
    [DiscreteMeasurableSpace O] (c : Counter Block) {T : ℕ}
    {μ : Fin T → Fin 4 → Call Block → Fin d → ℝ} {v : ℝ≥0} {σsq : ℝ} (hσ : 0 < σsq)
    (hv : σsq ≤ v) {a : Fin T → Fin 4 → ℝ}
    (hμ : ∀ j i x x', ∑ k, (μ j i x k - μ j i x' k) ^ 2 ≤ a j i ^ 2)
    {Q : (Fin (T * 4) → Fin d → ℝ) → O} (hQ : Measurable Q)
    (A : View T Block O → Block → ProbOracleComp (IdealCipher.Spec (Block × Block) Block) α)
    {q : ℕ} (hA : ∀ v ch, (A v ch).IsQueryBounded q) {δ : ℝ} (hδ : 0 < δ) :
    CloseTo (nextOutput c T (gaussLeak c μ v Q) A true)
      (nextOutput c T (gaussLeak c μ v Q) A false)
      (∑ j, (q * ENNReal.ofReal (Real.exp (keySignal a j / σsq + Real.log (1 / δ))) /
          (Fintype.card Block : ℝ≥0∞) ^ 2 + ENNReal.ofReal δ) +
        (T + 1).choose 2 / (Fintype.card Block : ℝ≥0∞) ^ 2 + 6 * T / Fintype.card Block) :=
  closeTo_nextOutput c _ A hA (ε := fun j => keySignal a j / σsq + Real.log (1 / δ))
    (δ := fun _ => ENNReal.ofReal δ) (pairwiseClose_gaussLeak c hσ hv hμ hQ hδ)

/-- With one bound `a` for every call, every per-key exponent is at most
`6 a² / σsq + log (1 / δ)` (`keySignal_const_le`), so the `T + 1` per-key terms are equal. -/
private example {O α : Type} [MeasurableSpace O] [Countable O] [DiscreteMeasurableSpace O]
    (c : Counter Block) {T : ℕ} {μ : Fin T → Fin 4 → Call Block → Fin d → ℝ} {v : ℝ≥0}
    {σsq a : ℝ} (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hμ : ∀ j i x x', ∑ k, (μ j i x k - μ j i x' k) ^ 2 ≤ a ^ 2)
    {Q : (Fin (T * 4) → Fin d → ℝ) → O} (hQ : Measurable Q)
    (A : View T Block O → Block → ProbOracleComp (IdealCipher.Spec (Block × Block) Block) α)
    {q : ℕ} (hA : ∀ v ch, (A v ch).IsQueryBounded q) {δ : ℝ} (hδ : 0 < δ) :
    CloseTo (nextOutput c T (gaussLeak c μ v Q) A true)
      (nextOutput c T (gaussLeak c μ v Q) A false)
      ((T + 1) * (q * ENNReal.ofReal (Real.exp (6 * a ^ 2 / σsq + Real.log (1 / δ))) /
          (Fintype.card Block : ℝ≥0∞) ^ 2 + ENNReal.ofReal δ) +
        (T + 1).choose 2 / (Fintype.card Block : ℝ≥0∞) ^ 2 + 6 * T / Fintype.card Block) := by
  refine (closeTo_nextOutput_gaussian c hσ hv (a := fun _ _ => a) hμ hQ A hA hδ).mono ?_
  calc _ ≤ ∑ _j : Fin (T + 1), (q * ENNReal.ofReal (Real.exp (6 * a ^ 2 / σsq +
          Real.log (1 / δ))) / (Fintype.card Block : ℝ≥0∞) ^ 2 + ENNReal.ofReal δ) +
        (T + 1).choose 2 / (Fintype.card Block : ℝ≥0∞) ^ 2 + 6 * T / Fintype.card Block := by
        gcongr with j
        exact keySignal_const_le a j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]

/-- The counter `V ↦ V + i + 1` on `Fin 8`. -/
private def counter8 : Counter (Fin 8) where
  next v i := v + Fin.castLE (by omega) i + 1
  injective := by decide

/-- Under the identity cipher from `V = 3`, call `1` of request `0` has input `V+2 = 5` and
outputs the first half of the next key, which is also `5`. -/
private example :
    (run counter8 (fun _ x => x) 2 ⟨(0, 0), 3⟩).call counter8 0 1 = ⟨(0, 0), 5, 5⟩ :=
  rfl

/-- Call `0` of request `0` does not see the key of state `2`. -/
private example : ¬Touches (T := 2) 0 0 2 := by decide

end Cslib.CtrDrbg
