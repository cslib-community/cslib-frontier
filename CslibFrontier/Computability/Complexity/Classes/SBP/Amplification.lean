/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.NoninteractiveZeroKnowledge
public import CslibFrontier.Computability.Complexity.Classes.SBP
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Power -- shake: keep
import CslibFrontier.Computability.Complexity.Classes.PP.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith

/-!
# Uniform gap amplification for SBP and `NIPZK ⊆ coSBP ⊆ PP`

The powering argument for multiplicative gap amplification in [Watson2012], Sections 1.1
and 3, works uniformly for polynomial-time unary repetition counts. A fixed dominating
length polynomial also handles any polynomially bounded requested exponent, even when
that request is not itself computable. The witness remains #P, and the positive threshold
remains polynomial-time with binary output. This is gap amplification, not an additive
error bound on a normalized acceptance probability.

In addition, this module proves **`NIPZK ⊆ coSBP`** (`compl_mem_SBP_of_mem_NIPZK`,
[DixonGayenPavanVinodchandran2020], Theorem 1) and **`NIPZK ⊆ PP`** (`NIPZK_subset_PP`).
Retrying the perfect simulator four times drives its abort probability to at most `1 / 16`
while preserving exact uniformity of the simulated common random string on non-abort, so on
yes-instances the accepting probability is at least `5 / 8` and the collision probability is at
most `2 ^ (-m)`. On no-instances, either the accepting probability drops below `3 / 5`, or
Cauchy–Schwarz over the at most `(1 / 3) * 2 ^ m` sound common strings forces the collision
probability to at least `(27 / 25) * 2 ^ (-m)`. Combining fixed powers of the rejecting and
collision `#P` counts yields a single `#P` witness separating `Aᶜ` from `A` by a factor of two,
placing `Aᶜ` in `SBP` and `A` in `PP` via `SBP ⊆ PP` and complement closure of `PP` [Gill1977].

## Main results

* `exists_SBP_gap_pow_polyTime`: a positive unary polynomial-time exponent gives a uniform gap.
* `exists_SBP_gap_pow_polyBounded`: a polynomially bounded requested exponent gives a uniform gap.
* `compl_mem_SBP_of_mem_NIPZK`: `NIPZK ⊆ coSBP` ([DixonGayenPavanVinodchandran2020], Theorem 1).
* `NIPZK_subset_PP`: `NIPZK ⊆ PP`.

## References

* [T. Watson, *The Complexity of Estimating Min-Entropy*][Watson2012], Sections 1.1 and 3.
* [P. Dixon, S. Gayen, A. Pavan, N. V. Vinodchandran, *Perfect Zero Knowledge: New Upperbounds
  and Relativized Separations*][DixonGayenPavanVinodchandran2020], Theorem 1.
* [J. Gill, *Computational complexity of probabilistic Turing machines*][Gill1977].
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

/-- Uniform SBP gap strengthening by positive, polynomial-time unary powers. Both the #P
numerator and the positive binary-output threshold are raised to the same input-dependent power. -/
theorem exists_SBP_gap_pow_polyTime (hA : A ∈ SBP enc) {r : α → ℕ}
    (hr : ComputableInPolyTime r enc encUnary) (hpos : ∀ a, 0 < r a) :
    ∃ f ∈ SharpP enc, ∃ k : α → ℕ, ComputableInPolyTime k enc encNat ∧
      (∀ a, 0 < k a) ∧ ∀ a, (a ∈ A → k a ≤ f a) ∧
        (a ∉ A → 2 ^ r a * f a < k a) := by
  obtain ⟨f, hf, k, hk, hkpos, h⟩ := mem_SBP_iff_exists_pos_threshold.mp hA
  refine ⟨_, SharpP.pow_mem_polyTime hf hr, fun a => k a ^ r a,
    hk.binary_pow' hr, fun a => pow_pos (hkpos a) _, fun a =>
      ⟨fun ha => Nat.pow_le_pow_left ((h a).1 ha) (r a), fun ha => ?_⟩⟩
  simpa only [mul_pow] using Nat.pow_lt_pow_left ((h a).2 ha) (hpos a).ne'

/-- **Uniform SBP amplification.** One #P witness and one positive polynomial-time binary
threshold achieve gap `2 ^ r(a)` for every polynomially bounded requested exponent. The request
need not be computable: the proof uses a fixed length polynomial dominating it, plus one to
ensure positive repetition even when the request is zero. -/
theorem exists_SBP_gap_pow_polyBounded (hA : A ∈ SBP enc) (r : α → ℕ)
    (hr : PolyBounded (fun a => (enc a).length) r) :
    ∃ f ∈ SharpP enc, ∃ k : α → ℕ, ComputableInPolyTime k enc encNat ∧
      (∀ a, 0 < k a) ∧ ∀ a, (a ∈ A → k a ≤ f a) ∧
        (a ∉ A → 2 ^ r a * f a < k a) := by
  obtain ⟨c, d, hb⟩ := hr.exists_le
  let q : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d + 1
  obtain ⟨f, hf, k, hk, hkpos, h⟩ := exists_SBP_gap_pow_polyTime hA
    (r := fun a => q.eval (enc a).length) (by fun_prop)
    fun a => by simp [q]
  refine ⟨f, hf, k, hk, hkpos, fun a => ⟨(h a).1, fun ha => ?_⟩⟩
  have hle : r a ≤ q.eval (enc a).length := by simpa [q] using (hb a).trans (Nat.le_succ _)
  exact (Nat.mul_le_mul_right (f a) (Nat.pow_le_pow_right (by decide) hle)).trans_lt ((h a).2 ha)

end Cslib.Complexity

namespace Cslib.Complexity.NIPZKToSBP

open Finset Turing.MultiTapeTM Cslib.Probability
open scoped ENNReal

variable {α : Type} {enc : α ↪ List Bool}

private def retrySample (S : CRSTranscriptSimulator enc) :
    ℕ → α → List Bool → Option CRSTranscript
  | 0, _, _ => none
  | t + 1, a, u =>
    let c := S.coinLength.eval (enc a).length
    (S.sample (a, u.take c)).elim (retrySample S t a (u.drop c)) some

private theorem computableInPolyTime_retrySample (S : CRSTranscriptSimulator enc) :
    ∀ t : ℕ, ComputableInPolyTime (fun p : α × List Bool => retrySample S t p.1 p.2)
      (encProd enc encBits) (encSilentOption encCRSTranscript)
  | 0 => ComputableInPolyTime.const none
  | t + 1 => by
    have hsample := S.computableInPolyTime_sample
    have ih := computableInPolyTime_retrySample S t
    exact ComputableInPolyTime.optionElimWithInput (by polytime) (by polytime)
      ((ComputableInPolyTime.optionSome encCRSTranscript).comp
        (ComputableInPolyTime.snd _ encCRSTranscript))

private def validTranscript (P : CRSProtocol enc) (a : α) (o : Option CRSTranscript) : Bool :=
  o.elim false fun t =>
    decide (t.commonString.length = P.commonLength.eval (enc a).length) &&
      decide (t.proof.length = P.proofLength.eval (enc a).length) &&
        P.verify (a, t.commonString ++ t.proof)

private theorem computableInPolyTime_validTranscript (P : CRSProtocol enc)
    {g : α × List Bool → Option CRSTranscript}
    (hg : ComputableInPolyTime g (encProd enc encBits) (encSilentOption encCRSTranscript)) :
    ComputableInPolyTime (fun p : α × List Bool => validTranscript P p.1 (g p))
      (encProd enc encBits) encBool := by
  have hver := P.computableInPolyTime_verify
  have hbody : ComputableInPolyTime
      (fun q : (α × List Bool) × CRSTranscript =>
        decide (q.2.commonString.length = P.commonLength.eval (enc q.1.1).length) &&
          decide (q.2.proof.length = P.proofLength.eval (enc q.1.1).length) &&
            P.verify (q.1.1, q.2.commonString ++ q.2.proof))
      (encProd (encProd enc encBits) encCRSTranscript) encBool := by polytime
  exact ComputableInPolyTime.optionElimWithInput hg (ComputableInPolyTime.const false) hbody

private def accVerifier (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc)
    (x : α × List Bool) : Bool :=
  validTranscript P x.1 (retrySample S 4 x.1 x.2)

private def crsOf (o : Option CRSTranscript) : List Bool :=
  o.elim [] CRSTranscript.commonString

private def colVerifier (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc)
    (x : α × List Bool) : Bool :=
  let k := 4 * S.coinLength.eval (enc x.1).length
  let o1 := retrySample S 4 x.1 (x.2.take k)
  let o2 := retrySample S 4 x.1 (x.2.drop k)
  validTranscript P x.1 o1 && validTranscript P x.1 o2 && decide (crsOf o1 = crsOf o2)

private theorem computableInPolyTime_accVerifier (P : CRSProtocol enc)
    (S : CRSTranscriptSimulator enc) :
    ComputableInPolyTime (accVerifier P S) (encProd enc encBits) encBool :=
  computableInPolyTime_validTranscript P (computableInPolyTime_retrySample S 4)

private theorem computableInPolyTime_colVerifier (P : CRSProtocol enc)
    (S : CRSTranscriptSimulator enc) :
    ComputableInPolyTime (colVerifier P S) (encProd enc encBits) encBool := by
  have hretry := computableInPolyTime_retrySample S 4
  have ho1 : ComputableInPolyTime
      (fun x : α × List Bool =>
        retrySample S 4 x.1 (x.2.take (4 * S.coinLength.eval (enc x.1).length)))
      (encProd enc encBits) (encSilentOption encCRSTranscript) := by polytime
  have ho2 : ComputableInPolyTime
      (fun x : α × List Bool =>
        retrySample S 4 x.1 (x.2.drop (4 * S.coinLength.eval (enc x.1).length)))
      (encProd enc encBits) (encSilentOption encCRSTranscript) := by polytime
  have hv1 := computableInPolyTime_validTranscript P ho1
  have hv2 := computableInPolyTime_validTranscript P ho2
  have hcrs : ∀ {g : α × List Bool → Option CRSTranscript},
      ComputableInPolyTime g (encProd enc encBits) (encSilentOption encCRSTranscript) →
      ComputableInPolyTime (fun x => crsOf (g x)) (encProd enc encBits) encBits := fun hg =>
    ComputableInPolyTime.optionElimWithInput hg (ComputableInPolyTime.const []) (by polytime)
  have heq : ComputableInPolyTime
      (fun x : α × List Bool =>
        decide (crsOf (retrySample S 4 x.1 (x.2.take (4 * S.coinLength.eval (enc x.1).length))) =
          crsOf (retrySample S 4 x.1 (x.2.drop (4 * S.coinLength.eval (enc x.1).length)))))
      (encProd enc encBits) encBool :=
    ComputableInPolyTime.decide_eq' (hcrs ho1) (hcrs ho2)
  change ComputableInPolyTime (fun x =>
    validTranscript P x.1 (retrySample S 4 x.1 (x.2.take (4 * S.coinLength.eval (enc x.1).length)))
      && validTranscript P x.1
          (retrySample S 4 x.1 (x.2.drop (4 * S.coinLength.eval (enc x.1).length)))
      && decide (crsOf (retrySample S 4 x.1 (x.2.take (4 * S.coinLength.eval (enc x.1).length))) =
          crsOf (retrySample S 4 x.1 (x.2.drop (4 * S.coinLength.eval (enc x.1).length)))))
    (encProd enc encBits) encBool
  fun_prop

private def abortCount (S : CRSTranscriptSimulator enc) (a : α) : ℕ :=
  #{w : BitString (S.coinLength.eval (enc a).length) | (S.sample (a, List.ofFn w)).isNone}

private def hitCount (S : CRSTranscriptSimulator enc) (a : α) (Q : CRSTranscript → Bool) : ℕ :=
  #{w : BitString (S.coinLength.eval (enc a).length) |
    (S.sample (a, List.ofFn w)).elim false Q = true}

private def retryHitCount (S : CRSTranscriptSimulator enc) (t : ℕ) (a : α)
    (Q : CRSTranscript → Bool) : ℕ :=
  #{u : BitString (t * S.coinLength.eval (enc a).length) |
    (retrySample S t a (List.ofFn u)).elim false Q = true}

private theorem retryHitCount_succ (S : CRSTranscriptSimulator enc) (t : ℕ) (a : α)
    (Q : CRSTranscript → Bool) :
    retryHitCount S (t + 1) a Q =
      abortCount S a * retryHitCount S t a Q +
        hitCount S a Q * 2 ^ (t * S.coinLength.eval (enc a).length) := by
  set c := S.coinLength.eval (enc a).length
  have hlen : (t + 1) * c = c + t * c := by ring
  let e : BitString (c + t * c) ≃ BitString ((t + 1) * c) :=
    Equiv.piCongrLeft' _ (finCongr hlen.symm)
  have hre : retryHitCount S (t + 1) a Q =
      ∑ u : BitString (c + t * c),
        if (retrySample S (t + 1) a (List.ofFn u)).elim false Q = true then 1 else 0 := by
    dsimp only [retryHitCount]
    rw [card_filter]
    refine Fintype.sum_equiv e.symm _ _ fun u => ?_
    have hof : List.ofFn (e.symm u) = List.ofFn u := by
      refine List.ext_getElem (by simp only [List.length_ofFn, hlen]) fun i hi _ => ?_
      simp only [List.getElem_ofFn, e, Equiv.piCongrLeft'_symm_apply, finCongr_apply, Fin.cast_mk]
    rw [hof]
  rw [hre, BitString.sum_ofFn_append c (t * c)
    (fun l => if (retrySample S (t + 1) a l).elim false Q = true then 1 else 0)]
  have hinner : ∀ w : BitString c,
      (∑ v : BitString (t * c),
        if (retrySample S (t + 1) a (List.ofFn w ++ List.ofFn v)).elim false Q = true
        then 1 else 0) =
      (if (S.sample (a, List.ofFn w)).isNone then retryHitCount S t a Q else 0) +
        (if (S.sample (a, List.ofFn w)).elim false Q = true then 2 ^ (t * c) else 0) := by
    intro w
    have hstep : ∀ v : BitString (t * c),
        retrySample S (t + 1) a (List.ofFn w ++ List.ofFn v) =
          (S.sample (a, List.ofFn w)).elim (retrySample S t a (List.ofFn v)) some := fun v => by
      simp only [retrySample, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]
    simp_rw [hstep]
    cases hw : S.sample (a, List.ofFn w) with
    | none =>
      simp only [Option.elim_none, Option.isNone_none, ↓reduceIte, Bool.false_eq_true, add_zero]
      exact (card_filter _ _).symm
    | some tr =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, zero_add, Option.elim_some]
      by_cases hq : Q tr = true
      · simp only [hq, ↓reduceIte, sum_const, card_univ, BitString.card, smul_eq_mul, mul_one]
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, sum_const_zero]
  simp_rw [hinner, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]
  rfl

private theorem retryHitCount_mul_sub (S : CRSTranscriptSimulator enc) (t : ℕ) (a : α)
    (Q : CRSTranscript → Bool) :
    retryHitCount S t a Q * (2 ^ S.coinLength.eval (enc a).length - abortCount S a) =
      hitCount S a Q *
        ((2 ^ S.coinLength.eval (enc a).length) ^ t - abortCount S a ^ t) := by
  set c := S.coinLength.eval (enc a).length
  set N0 := 2 ^ c
  set A0 := abortCount S a
  have hA0le : A0 ≤ N0 := by
    dsimp only [A0, N0, abortCount]
    exact (card_filter_le _ _).trans_eq (by rw [card_univ, BitString.card])
  induction t with
  | zero =>
    have h0 : retryHitCount S 0 a Q = 0 := by
      dsimp only [retryHitCount, retrySample]
      simp only [Option.elim_none, Bool.false_eq_true, filter_false, card_empty]
    simp only [h0, zero_mul, pow_zero, tsub_self, mul_zero]
  | succ t ih =>
    have hpow : 2 ^ (t * c) = N0 ^ t := by dsimp only [N0]; rw [mul_comm t c, pow_mul]
    rw [retryHitCount_succ, hpow, add_mul, mul_assoc, ih]
    have hle1 : A0 ^ t ≤ N0 ^ t := Nat.pow_le_pow_left hA0le t
    have hle2 : A0 ^ (t + 1) ≤ N0 ^ (t + 1) := Nat.pow_le_pow_left hA0le (t + 1)
    zify [hA0le, hle1, hle2]
    ring

private theorem runRaw_none_eq (S : CRSTranscriptSimulator enc) (a : α) :
    S.runRaw a none = (abortCount S a : ℝ≥0∞) / (2 ^ S.coinLength.eval (enc a).length : ℕ) := by
  rw [CRSTranscriptSimulator.runRaw, Probability.PMF.uniformOfFintype_map_apply,
    Nat.card_eq_fintype_card, Fintype.card_subtype, BitString.card]
  dsimp only [abortCount]
  congr 3
  refine filter_congr fun w _ => ?_
  simp only [Option.isNone_iff_eq_none]

private theorem two_mul_abortCount_le (S : CRSTranscriptSimulator enc) {a : α}
    (habort : S.runRaw a none ≤ 1 / 2) :
    2 * abortCount S a ≤ 2 ^ S.coinLength.eval (enc a).length := by
  rw [runRaw_none_eq, ENNReal.div_le_iff (by simp) (by simp), one_div, mul_comm (2⁻¹ : ℝ≥0∞),
    ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)] at habort
  have hmul : ((2 * abortCount S a : ℕ) : ℝ≥0∞) ≤
      ((2 ^ S.coinLength.eval (enc a).length : ℕ) : ℝ≥0∞) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ≥0∞)] using habort
  exact_mod_cast hmul

private theorem hitCount_eq_of_pzk (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc) {a : α}
    (habort : S.runRaw a none ≤ 1 / 2) (hpzk : S.conditioned a habort = P.transcript a)
    (Q : CRSTranscript → Bool) :
    (hitCount S a Q : ℝ≥0∞) =
      ((2 ^ S.coinLength.eval (enc a).length - abortCount S a : ℕ) : ℝ≥0∞) *
        (P.transcript a).toOuterMeasure {t | Q t = true} := by
  classical
  set N0 := 2 ^ S.coinLength.eval (enc a).length
  have hN0pos : (N0 : ℝ≥0∞) ≠ 0 := by positivity
  have hN0top : (N0 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N0
  have hA0le : abortCount S a ≤ N0 := by
    have h2 : 2 * abortCount S a ≤ N0 := two_mul_abortCount_le S habort
    omega
  have h1q : 1 - S.runRaw a none = ((N0 - abortCount S a : ℕ) : ℝ≥0∞) / N0 := by
    have hraw : S.runRaw a none = (abortCount S a : ℝ≥0∞) / N0 := runRaw_none_eq S a
    have hle1 : S.runRaw a none ≤ 1 := habort.trans (by norm_num)
    refine (ENNReal.add_left_inj (PMF.apply_ne_top (S.runRaw a) none)).mp ?_
    rw [tsub_add_cancel_of_le hle1, hraw, ← ENNReal.add_div, ← Nat.cast_add,
      Nat.sub_add_cancel hA0le, ENNReal.div_self hN0pos hN0top]
  have h1q0 : 1 - S.runRaw a none ≠ 0 :=
    (tsub_pos_iff_lt.mpr (habort.trans_lt (by norm_num))).ne'
  have h1qtop : 1 - S.runRaw a none ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hraw_some : ∀ t : CRSTranscript,
      S.runRaw a (some t) = (1 - S.runRaw a none) * P.transcript a t := fun t => by
    rw [← hpzk, CRSTranscriptSimulator.conditioned_apply, mul_comm (1 - _), mul_assoc,
      ENNReal.inv_mul_cancel h1q0 h1qtop, mul_one]
  have hmeas : (S.runRaw a).toOuterMeasure (some '' {t | Q t = true}) =
      (hitCount S a Q : ℝ≥0∞) / N0 := by
    rw [CRSTranscriptSimulator.runRaw, PMF.toOuterMeasure_map_apply,
      Probability.PMF.toOuterMeasure_uniformOfFintype, BitString.card, ← div_eq_mul_inv]
    dsimp only [hitCount]
    congr 3
    refine filter_congr fun w _ => ?_
    cases h : S.sample (a, List.ofFn w) with
    | none => simp only [Set.mem_preimage, Set.mem_image, h, Option.some_ne_none, and_false,
        exists_false, Option.elim_none, Bool.false_eq_true]
    | some t => simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq, h, Option.some.injEq,
        exists_eq_right, Option.elim_some]
  have hmeas2 : (S.runRaw a).toOuterMeasure (some '' {t | Q t = true}) =
      (1 - S.runRaw a none) * (P.transcript a).toOuterMeasure {t | Q t = true} := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left,
      tsum_option_eq]
    have hnone_ind : (some '' {t | Q t = true}).indicator (S.runRaw a) none = 0 :=
      Set.indicator_of_notMem (show none ∉ some '' {t | Q t = true} from
        fun ⟨_, _, h⟩ => Option.some_ne_none _ h) _
    rw [hnone_ind, zero_add]
    congr 1 with t : 1
    by_cases ht : Q t = true
    · have hm1 : some t ∈ some '' {t | Q t = true} := ⟨t, ht, rfl⟩
      have hm2 : t ∈ {t | Q t = true} := ht
      simp only [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, hraw_some t]
    · have hm1 : some t ∉ some '' {t | Q t = true} := fun ⟨t', ht', heq⟩ =>
        ht (Option.some_injective _ heq ▸ ht')
      have hm2 : t ∉ {t | Q t = true} := ht
      simp only [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2, mul_zero]
  have hdiv : (hitCount S a Q : ℝ≥0∞) / N0 =
      ((N0 - abortCount S a : ℕ) : ℝ≥0∞) / N0 *
        (P.transcript a).toOuterMeasure {t | Q t = true} := by
    rw [← hmeas, hmeas2, h1q]
  calc (hitCount S a Q : ℝ≥0∞) = (hitCount S a Q : ℝ≥0∞) / N0 * N0 :=
        (ENNReal.div_mul_cancel hN0pos hN0top).symm
    _ = ((N0 - abortCount S a : ℕ) : ℝ≥0∞) / N0 * N0 *
          (P.transcript a).toOuterMeasure {t | Q t = true} := by rw [hdiv, mul_right_comm]
    _ = ((N0 - abortCount S a : ℕ) : ℝ≥0∞) *
          (P.transcript a).toOuterMeasure {t | Q t = true} := by
        rw [ENNReal.div_mul_cancel hN0pos hN0top]

private theorem retryHitCount_eq_of_pzk (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc)
    (t : ℕ) {a : α} (habort : S.runRaw a none ≤ 1 / 2)
    (hpzk : S.conditioned a habort = P.transcript a) (Q : CRSTranscript → Bool) :
    (retryHitCount S t a Q : ℝ≥0∞) =
      ((2 ^ (t * S.coinLength.eval (enc a).length) - abortCount S a ^ t : ℕ) : ℝ≥0∞) *
        (P.transcript a).toOuterMeasure {x | Q x = true} := by
  set c := S.coinLength.eval (enc a).length
  set N0 := 2 ^ c
  set A0 := abortCount S a
  have h2A0 : 2 * A0 ≤ N0 := two_mul_abortCount_le S habort
  have hN0pos : 0 < N0 := Nat.two_pow_pos c
  have hsubPos : 0 < N0 - A0 := by omega
  have hsubNe0 : ((N0 - A0 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hsubTop : ((N0 - A0 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hpow : N0 ^ t = 2 ^ (t * c) := by dsimp only [N0]; rw [mul_comm t c, pow_mul]
  have hmul : (retryHitCount S t a Q : ℝ≥0∞) * ((N0 - A0 : ℕ) : ℝ≥0∞) =
      (((2 ^ (t * c) - A0 ^ t : ℕ) : ℝ≥0∞) * (P.transcript a).toOuterMeasure {x | Q x = true}) *
        ((N0 - A0 : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_mul, retryHitCount_mul_sub S t a Q, hpow, Nat.cast_mul,
      hitCount_eq_of_pzk P S habort hpzk Q]
    ring
  exact (ENNReal.mul_left_inj hsubNe0 hsubTop).mp hmul

private def accPred (P : CRSProtocol enc) (a : α) (t : CRSTranscript) : Bool :=
  decide (t.commonString.length = P.commonLength.eval (enc a).length) &&
    decide (t.proof.length = P.proofLength.eval (enc a).length) &&
      P.verify (a, t.commonString ++ t.proof)

private def fiberPred (P : CRSProtocol enc) (a : α)
    (r : BitString (P.commonLength.eval (enc a).length)) (t : CRSTranscript) : Bool :=
  decide (t.commonString = List.ofFn r) &&
    decide (t.proof.length = P.proofLength.eval (enc a).length) &&
      P.verify (a, t.commonString ++ t.proof)

private def fiberCount (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc) (a : α)
    (r : BitString (P.commonLength.eval (enc a).length)) : ℕ :=
  retryHitCount S 4 a (fiberPred P a r)

private theorem acceptCount_accVerifier_eq_retry (P : CRSProtocol enc)
    (S : CRSTranscriptSimulator enc) (a : α) :
    acceptCount (accVerifier P S) a ((4 * S.coinLength).eval (enc a).length) =
      retryHitCount S 4 a (accPred P a) := by
  have hev : (4 * S.coinLength).eval (enc a).length = 4 * S.coinLength.eval (enc a).length := by
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
  rw [hev]
  rfl

private theorem acceptCount_accVerifier_eq_sum (P : CRSProtocol enc)
    (S : CRSTranscriptSimulator enc) (a : α) :
    acceptCount (accVerifier P S) a ((4 * S.coinLength).eval (enc a).length) =
      ∑ r : BitString (P.commonLength.eval (enc a).length), fiberCount P S a r := by
  set m := P.commonLength.eval (enc a).length
  rw [acceptCount_accVerifier_eq_retry]
  dsimp only [retryHitCount, fiberCount]
  rw [card_filter]
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  cases h : retrySample S 4 a (List.ofFn u) with
  | none => simp only [Option.elim_none, Bool.false_eq_true, ↓reduceIte, sum_const_zero]
  | some t =>
    simp only [Option.elim_some, accPred, fiberPred, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hlen : t.commonString.length = P.commonLength.eval (enc a).length
    · let r0 : BitString m := BitString.ofList m t.commonString
      have hr0 : List.ofFn r0 = t.commonString := BitString.ofFn_ofList hlen
      rw [sum_eq_single r0]
      · simp only [hlen, hr0, true_and]
      · intro r _ hne
        have hneq : t.commonString ≠ List.ofFn r := fun heq =>
          hne (List.ofFn_injective (heq.symm.trans hr0.symm))
        simp only [hneq, false_and, ↓reduceIte]
      · intro hmem
        exact (hmem (mem_univ r0)).elim
    · simp only [hlen, false_and, ↓reduceIte]
      refine (sum_eq_zero fun r _ => ?_).symm
      have hneq : t.commonString ≠ List.ofFn r := fun heq => hlen (by rw [heq, List.length_ofFn])
      simp only [hneq, false_and, ↓reduceIte]

private theorem colIndicator_eq_sum (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc)
    (a : α) (u v : BitString (4 * S.coinLength.eval (enc a).length)) :
    (if colVerifier P S (a, List.ofFn u ++ List.ofFn v) = true then 1 else 0) =
      ∑ r : BitString (P.commonLength.eval (enc a).length),
        (if (retrySample S 4 a (List.ofFn u)).elim false (fiberPred P a r) = true
          then 1 else 0) *
        (if (retrySample S 4 a (List.ofFn v)).elim false (fiberPred P a r) = true
          then 1 else 0) := by
  set m := P.commonLength.eval (enc a).length
  have hcol : colVerifier P S (a, List.ofFn u ++ List.ofFn v) =
      (validTranscript P a (retrySample S 4 a (List.ofFn u)) &&
        validTranscript P a (retrySample S 4 a (List.ofFn v)) &&
          decide (crsOf (retrySample S 4 a (List.ofFn u)) =
            crsOf (retrySample S 4 a (List.ofFn v)))) := by
    simp only [colVerifier, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]
  rw [hcol]
  cases hu : retrySample S 4 a (List.ofFn u) with
  | none => simp only [validTranscript, Option.elim_none, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, zero_mul, sum_const_zero]
  | some tu =>
    cases hv : retrySample S 4 a (List.ofFn v) with
    | none => simp only [validTranscript, Option.elim_none, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, mul_zero, sum_const_zero]
    | some tv =>
      simp only [validTranscript, crsOf, fiberPred, Option.elim_some, Bool.and_eq_true,
        decide_eq_true_eq]
      by_cases hlen : tu.commonString.length = P.commonLength.eval (enc a).length
      · let r0 : BitString m := BitString.ofList m tu.commonString
        have hr0 : List.ofFn r0 = tu.commonString := BitString.ofFn_ofList hlen
        rw [sum_eq_single r0]
        · by_cases heq : tu.commonString = tv.commonString
          · have hlenv : tv.commonString.length = P.commonLength.eval (enc a).length :=
              heq ▸ hlen
            simp only [hlenv, hr0, heq, true_and]
            split_ifs <;> simp_all
          · have hne : tv.commonString ≠ tu.commonString := Ne.symm heq
            simp only [hr0, heq, hne, decide_false, Bool.false_eq_true, and_false, false_and,
              ↓reduceIte, mul_zero]
        · intro r _ hne
          have hneq : tu.commonString ≠ List.ofFn r := fun h =>
            hne (List.ofFn_injective (h.symm.trans hr0.symm))
          simp only [hneq, false_and, ↓reduceIte, zero_mul]
        · intro hm
          exact (hm (mem_univ r0)).elim
      · simp only [hlen, false_and, ↓reduceIte]
        refine (sum_eq_zero fun r _ => ?_).symm
        have hneq : tu.commonString ≠ List.ofFn r := fun h => hlen (by rw [h, List.length_ofFn])
        simp only [hneq, false_and, ↓reduceIte, zero_mul]

private theorem acceptCount_colVerifier_eq_sum_sq (P : CRSProtocol enc)
    (S : CRSTranscriptSimulator enc) (a : α) :
    acceptCount (colVerifier P S) a ((8 * S.coinLength).eval (enc a).length) =
      ∑ r : BitString (P.commonLength.eval (enc a).length), (fiberCount P S a r) ^ 2 := by
  set c := S.coinLength.eval (enc a).length
  have h8 : (8 * S.coinLength).eval (enc a).length = 4 * c + 4 * c := by
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
    omega
  rw [h8]
  dsimp only [acceptCount]
  rw [card_filter, BitString.sum_ofFn_append (4 * c) (4 * c)
    (fun l => if colVerifier P S (a, l) = true then 1 else 0)]
  simp_rw [colIndicator_eq_sum P S a]
  conv_lhs =>
    arg 2
    ext u
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  dsimp only [fiberCount, retryHitCount]
  rw [pow_two, card_filter, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]

private theorem yes_accept_bound (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc) {a : α}
    (hacc : 2 / 3 ≤ ((P.transcript a).map CRSTranscript.accepted) true)
    (habort : S.runRaw a none ≤ 1 / 2) (hpzk : S.conditioned a habort = P.transcript a) :
    5 * 2 ^ (4 * S.coinLength.eval (enc a).length) ≤
      8 * acceptCount (accVerifier P S) a ((4 * S.coinLength).eval (enc a).length) := by
  classical
  set c := S.coinLength.eval (enc a).length
  set D := 2 ^ (4 * c)
  have hA0 : 2 * abortCount S a ≤ 2 ^ c := two_mul_abortCount_le S habort
  have h15 : 15 * D ≤ 16 * (D - abortCount S a ^ 4) := by
    have h4 : 16 * abortCount S a ^ 4 ≤ D := by
      calc 16 * abortCount S a ^ 4 = (2 * abortCount S a) ^ 4 := by ring
        _ ≤ (2 ^ c) ^ 4 := Nat.pow_le_pow_left hA0 4
        _ = D := by dsimp only [D]; rw [← pow_mul, mul_comm]
    omega
  rw [acceptCount_accVerifier_eq_retry]
  have hQmeas : (P.transcript a).toOuterMeasure {t | accPred P a t = true} =
      ((P.transcript a).map CRSTranscript.accepted) true := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    congr 1 with t : 1
    by_cases ht : t ∈ (P.transcript a).support
    · supp_cases ht [CRSProtocol.transcript] with ⟨common, proof, _, rfl⟩
      have heqv : accPred P a ⟨List.ofFn common, List.ofFn proof,
          P.verify (a, List.ofFn common ++ List.ofFn proof)⟩ =
          P.verify (a, List.ofFn common ++ List.ofFn proof) := by
        simp only [accPred, List.length_ofFn, decide_true, Bool.true_and]
      by_cases hv : P.verify (a, List.ofFn common ++ List.ofFn proof) = true
      · have h1 : CRSTranscript.mk (List.ofFn common) (List.ofFn proof)
            (P.verify (a, List.ofFn common ++ List.ofFn proof)) ∈
            {t | accPred P a t = true} := by
          rw [Set.mem_ofPred_eq, heqv, hv]
        have h2 : CRSTranscript.mk (List.ofFn common) (List.ofFn proof)
            (P.verify (a, List.ofFn common ++ List.ofFn proof)) ∈
            CRSTranscript.accepted ⁻¹' {true} := hv
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : CRSTranscript.mk (List.ofFn common) (List.ofFn proof)
            (P.verify (a, List.ofFn common ++ List.ofFn proof)) ∉
            {t | accPred P a t = true} := by
          rw [Set.mem_ofPred_eq, heqv]
          exact hv
        have h2 : CRSTranscript.mk (List.ofFn common) (List.ofFn proof)
            (P.verify (a, List.ofFn common ++ List.ofFn proof)) ∉
            CRSTranscript.accepted ⁻¹' {true} := hv
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · have hz : P.transcript a t = 0 := not_not.mp ((PMF.mem_support_iff _ _).not.mp ht)
      rw [Set.indicator_apply, Set.indicator_apply, hz, ite_self, ite_self]
  have hhit := retryHitCount_eq_of_pzk P S 4 habort hpzk (accPred P a)
  rw [hQmeas] at hhit
  have hge : ((D - abortCount S a ^ 4 : ℕ) : ℝ≥0∞) * (2 / 3) ≤
      (retryHitCount S 4 a (accPred P a) : ℝ≥0∞) := by
    rw [hhit]
    gcongr
  have h24 : ((15 * D : ℕ) : ℝ≥0∞) ≤ ((24 * retryHitCount S 4 a (accPred P a) : ℕ) : ℝ≥0∞) := by
    have hcoeff : (24 : ℝ≥0∞) * (2 / 3) = 16 := by
      rw [← ENNReal.toReal_eq_toReal_iff'
        (ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by simp) (by simp))) (by simp)]
      ennreal_to_real
      norm_num
    calc ((15 * D : ℕ) : ℝ≥0∞) ≤ ((16 * (D - abortCount S a ^ 4) : ℕ) : ℝ≥0∞) := by
          exact_mod_cast h15
      _ = 24 * (((D - abortCount S a ^ 4 : ℕ) : ℝ≥0∞) * (2 / 3)) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, mul_comm (24 : ℝ≥0∞), mul_assoc, hcoeff,
            mul_comm]
      _ ≤ 24 * (retryHitCount S 4 a (accPred P a) : ℝ≥0∞) := by gcongr
      _ = ((24 * retryHitCount S 4 a (accPred P a) : ℕ) : ℝ≥0∞) := by
          rw [Nat.cast_mul, Nat.cast_ofNat]
  have hnat : 15 * D ≤ 24 * retryHitCount S 4 a (accPred P a) := by exact_mod_cast h24
  omega

private theorem yes_collision_bound (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc) {a : α}
    (habort : S.runRaw a none ≤ 1 / 2) (hpzk : S.conditioned a habort = P.transcript a) :
    2 ^ P.commonLength.eval (enc a).length *
        acceptCount (colVerifier P S) a ((8 * S.coinLength).eval (enc a).length) ≤
      (2 ^ (4 * S.coinLength.eval (enc a).length)) ^ 2 := by
  set c := S.coinLength.eval (enc a).length
  set m := P.commonLength.eval (enc a).length
  set D := 2 ^ (4 * c)
  set M := 2 ^ m
  have hcrs_unif : (P.transcript a).map CRSTranscript.commonString =
      (PMF.uniformOfFintype (BitString m)).map List.ofFn := by
    dsimp only [CRSProtocol.transcript]
    rw [PMF.map_bind, ← PMF.bind_pure_comp]
    congr 1 with common : 1
    rw [PMF.map_comp]
    exact PMF.map_const _ (List.ofFn common)
  have hfib : ∀ r : BitString m, M * fiberCount P S a r ≤ D := fun r => by
    have hhit := retryHitCount_eq_of_pzk P S 4 habort hpzk (fiberPred P a r)
    have hsub : (P.transcript a).toOuterMeasure {t | fiberPred P a r t = true} ≤ (M : ℝ≥0∞)⁻¹ := by
      calc (P.transcript a).toOuterMeasure {t | fiberPred P a r t = true}
          ≤ ((P.transcript a).map CRSTranscript.commonString) (List.ofFn r) := by
            rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
            refine (P.transcript a).toOuterMeasure.mono fun t ht => ?_
            simp only [Set.mem_ofPred_eq, fiberPred, Bool.and_eq_true, decide_eq_true_eq] at ht
            exact ht.1.1
        _ = (M : ℝ≥0∞)⁻¹ := by
            rw [hcrs_unif, Probability.PMF.map_apply_of_injective _ List.ofFn_injective,
              PMF.uniformOfFintype_apply, BitString.card]
    have hle : (fiberCount P S a r : ℝ≥0∞) ≤ (D : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ := by
      dsimp only [fiberCount]
      rw [hhit]
      exact mul_le_mul (by exact_mod_cast Nat.sub_le D (abortCount S a ^ 4)) hsub zero_le zero_le
    have hmul : ((M * fiberCount P S a r : ℕ) : ℝ≥0∞) ≤ (D : ℝ≥0∞) := by
      calc ((M * fiberCount P S a r : ℕ) : ℝ≥0∞) = (M : ℝ≥0∞) * (fiberCount P S a r : ℝ≥0∞) :=
            Nat.cast_mul _ _
        _ ≤ (M : ℝ≥0∞) * ((D : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹) := by gcongr
        _ = (D : ℝ≥0∞) := by
            rw [mul_left_comm, ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top M),
              mul_one]
    exact_mod_cast hmul
  rw [acceptCount_colVerifier_eq_sum_sq, mul_sum]
  calc ∑ r : BitString m, M * (fiberCount P S a r) ^ 2
      = ∑ r : BitString m, (M * fiberCount P S a r) * fiberCount P S a r :=
        sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ r : BitString m, D * fiberCount P S a r :=
        sum_le_sum fun r _ => Nat.mul_le_mul_right _ (hfib r)
    _ = D * acceptCount (accVerifier P S) a ((4 * S.coinLength).eval (enc a).length) := by
        rw [← mul_sum, acceptCount_accVerifier_eq_sum]
    _ ≤ D * D := Nat.mul_le_mul_left D (by
        have hev : (4 * S.coinLength).eval (enc a).length = 4 * c := by
          simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
          rfl
        rw [hev]
        exact acceptCount_le_two_pow)
    _ = D ^ 2 := (pow_two D).symm

private theorem no_bound (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc) {a : α}
    (hsound : BoundedErrorAt enc P.commonLength (arthurMerlinSlice enc P.proofLength P.verify)
      a false) :
    3 * (acceptCount (accVerifier P S) a ((4 * S.coinLength).eval (enc a).length)) ^ 2 ≤
      2 ^ P.commonLength.eval (enc a).length *
        acceptCount (colVerifier P S) a ((8 * S.coinLength).eval (enc a).length) := by
  set m := P.commonLength.eval (enc a).length
  set p := P.proofLength.eval (enc a).length
  let Good : Finset (BitString m) :=
    univ.filter fun r => arthurMerlinSlice enc P.proofLength P.verify (a, List.ofFn r) = true
  have hGoodCard : 3 * Good.card ≤ 2 ^ m := boundedErrorAt_false_iff.mp hsound
  have hzero : ∀ r : BitString m, r ∉ Good → fiberCount P S a r = 0 := by
    intro r hr
    dsimp only [fiberCount, retryHitCount]
    rw [card_eq_zero, filter_eq_empty_iff]
    intro u _ h
    cases hu : retrySample S 4 a (List.ofFn u) with
    | none => simp only [hu, Option.elim_none, Bool.false_eq_true] at h
    | some t =>
      simp only [hu, Option.elim_some, fiberPred, Bool.and_eq_true, decide_eq_true_eq] at h
      refine hr (mem_filter.mpr ⟨mem_univ r, ?_⟩)
      simp only [arthurMerlinSlice, decide_eq_true_eq]
      refine ⟨BitString.ofList p t.proof, ?_⟩
      rw [← h.1.1, BitString.ofFn_ofList h.1.2]
      exact h.2
  have hsum : (∑ r : BitString m, fiberCount P S a r) = ∑ r ∈ Good, fiberCount P S a r :=
    (sum_subset (subset_univ Good) fun r _ hr => hzero r hr).symm
  have hsq : (∑ r : BitString m, (fiberCount P S a r) ^ 2) =
      ∑ r ∈ Good, (fiberCount P S a r) ^ 2 :=
    (sum_subset (subset_univ Good) fun r _ hr => by rw [hzero r hr]; norm_num).symm
  have hcs : (∑ r ∈ Good, fiberCount P S a r) ^ 2 ≤
      Good.card * ∑ r ∈ Good, (fiberCount P S a r) ^ 2 := by
    exact_mod_cast sq_sum_le_card_mul_sum_sq (s := Good) (f := fun r => (fiberCount P S a r : ℤ))
  rw [acceptCount_accVerifier_eq_sum, acceptCount_colVerifier_eq_sum_sq, hsum, hsq]
  calc 3 * (∑ r ∈ Good, fiberCount P S a r) ^ 2
      ≤ 3 * (Good.card * ∑ r ∈ Good, (fiberCount P S a r) ^ 2) := Nat.mul_le_mul_left 3 hcs
    _ = (3 * Good.card) * ∑ r ∈ Good, (fiberCount P S a r) ^ 2 := by ring
    _ ≤ 2 ^ m * ∑ r ∈ Good, (fiberCount P S a r) ^ 2 := Nat.mul_le_mul_right _ hGoodCard

private theorem gap_arithmetic {D M acc col : ℕ} (hD : 0 < D) (hacc_le : acc ≤ D) :
    let f := 27 ^ 19 * 5 ^ 22 * D ^ 16 * (D - acc) ^ 22 + 2 ^ 22 * 25 ^ 19 * M ^ 19 * col ^ 19
    let T := 2 ^ 22 * 27 ^ 19 * D ^ 38
    (3 * acc ^ 2 ≤ M * col → T ≤ f) ∧
      (5 * D ≤ 8 * acc → M * col ≤ D ^ 2 → 2 * f < T) := by
  dsimp only
  constructor
  · intro hno
    by_cases h : 5 * acc < 3 * D
    · have hpow : (2 * D) ^ 22 ≤ (5 * (D - acc)) ^ 22 := Nat.pow_le_pow_left (by omega) 22
      have hterm : 2 ^ 22 * 27 ^ 19 * D ^ 38 ≤ 27 ^ 19 * 5 ^ 22 * D ^ 16 * (D - acc) ^ 22 := by
        calc 2 ^ 22 * 27 ^ 19 * D ^ 38 = 27 ^ 19 * D ^ 16 * (2 * D) ^ 22 := by ring
          _ ≤ 27 ^ 19 * D ^ 16 * (5 * (D - acc)) ^ 22 := Nat.mul_le_mul_left _ hpow
          _ = 27 ^ 19 * 5 ^ 22 * D ^ 16 * (D - acc) ^ 22 := by ring
      exact hterm.trans (Nat.le_add_right _ _)
    · have hsq : (3 * D) ^ 2 ≤ (5 * acc) ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt h) 2
      have hpow : (27 * D ^ 2) ^ 19 ≤ (25 * (M * col)) ^ 19 :=
        Nat.pow_le_pow_left (by nlinarith only [hsq, hno]) 19
      have hterm : 2 ^ 22 * 27 ^ 19 * D ^ 38 ≤ 2 ^ 22 * 25 ^ 19 * M ^ 19 * col ^ 19 := by
        calc 2 ^ 22 * 27 ^ 19 * D ^ 38 = 2 ^ 22 * (27 * D ^ 2) ^ 19 := by ring
          _ ≤ 2 ^ 22 * (25 * (M * col)) ^ 19 := Nat.mul_le_mul_left _ hpow
          _ = 2 ^ 22 * 25 ^ 19 * M ^ 19 * col ^ 19 := by ring
      exact hterm.trans (Nat.le_add_left _ _)
  · intro hacc hcol
    have hD38 : 0 < D ^ 38 := pow_pos hD 38
    have h1 : 4 * (27 ^ 19 * 5 ^ 22 * D ^ 16 * (D - acc) ^ 22) < 2 ^ 22 * 27 ^ 19 * D ^ 38 := by
      have hpow : (8 * (D - acc)) ^ 22 ≤ (3 * D) ^ 22 := Nat.pow_le_pow_left (by omega) 22
      have hnum : 4 * 15 ^ 22 < 16 ^ 22 := by norm_num
      have hmul : 8 ^ 22 * (4 * (27 ^ 19 * 5 ^ 22 * D ^ 16 * (D - acc) ^ 22)) <
          8 ^ 22 * (2 ^ 22 * 27 ^ 19 * D ^ 38) := by
        calc 8 ^ 22 * (4 * (27 ^ 19 * 5 ^ 22 * D ^ 16 * (D - acc) ^ 22))
            = 4 * 27 ^ 19 * 5 ^ 22 * D ^ 16 * (8 * (D - acc)) ^ 22 := by ring
          _ ≤ 4 * 27 ^ 19 * 5 ^ 22 * D ^ 16 * (3 * D) ^ 22 := Nat.mul_le_mul_left _ hpow
          _ = (4 * 15 ^ 22) * (27 ^ 19 * D ^ 38) := by ring
          _ < 16 ^ 22 * (27 ^ 19 * D ^ 38) := Nat.mul_lt_mul_of_pos_right hnum (by positivity)
          _ = 8 ^ 22 * (2 ^ 22 * 27 ^ 19 * D ^ 38) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h2 : 4 * (2 ^ 22 * 25 ^ 19 * M ^ 19 * col ^ 19) < 2 ^ 22 * 27 ^ 19 * D ^ 38 := by
      have hpow : (M * col) ^ 19 ≤ (D ^ 2) ^ 19 := Nat.pow_le_pow_left hcol 19
      have hnum : 4 * 25 ^ 19 < 27 ^ 19 := by norm_num
      calc 4 * (2 ^ 22 * 25 ^ 19 * M ^ 19 * col ^ 19)
          = 4 * 2 ^ 22 * 25 ^ 19 * (M * col) ^ 19 := by ring
        _ ≤ 4 * 2 ^ 22 * 25 ^ 19 * (D ^ 2) ^ 19 := Nat.mul_le_mul_left _ hpow
        _ = (4 * 25 ^ 19) * (2 ^ 22 * D ^ 38) := by ring
        _ < 27 ^ 19 * (2 ^ 22 * D ^ 38) := Nat.mul_lt_mul_of_pos_right hnum (by positivity)
        _ = 2 ^ 22 * 27 ^ 19 * D ^ 38 := by ring
    omega

private theorem two_pow_eval_mul (k s n : ℕ) (p : Polynomial ℕ) :
    2 ^ ((Polynomial.C (k * s) * p).eval n) = (2 ^ (k * p.eval n)) ^ s := by
  simp only [Polynomial.eval_mul, Polynomial.eval_C, ← pow_mul]
  congr 1
  ring

end Cslib.Complexity.NIPZKToSBP

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM NIPZKToSBP

/-- **`NIPZK ⊆ coSBP`** ([DixonGayenPavanVinodchandran2020], Theorem 1): for every language `A`
in `NIPZK`, its complement `Aᶜ` belongs to `SBP`. Four-trial simulation drives the simulator's
abort probability to at most `1 / 16` while preserving exact common-string uniformity on yes-inputs;
adding fixed powers of the rejecting count and collision count separates `Aᶜ` from `A` by a factor
of two in `#P`. -/
theorem compl_mem_SBP_of_mem_NIPZK {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ NIPZK enc) : Aᶜ ∈ SBP enc := by
  obtain ⟨P, S, ⟨hcomp, hsound⟩, hpzk⟩ := hA
  have hacc_pt := computableInPolyTime_accVerifier P S
  have hcol_pt := computableInPolyTime_colVerifier P S
  let rej : α → ℕ := fun a =>
    acceptCount (fun x => !accVerifier P S x) a ((4 * S.coinLength).eval (enc a).length)
  let col : α → ℕ := fun a =>
    acceptCount (colVerifier P S) a ((8 * S.coinLength).eval (enc a).length)
  have hrej_mem : rej ∈ SharpP enc := ⟨4 * S.coinLength, fun x => !accVerifier P S x, by fun_prop,
    fun _ => rfl⟩
  have hcol_mem : col ∈ SharpP enc := ⟨8 * S.coinLength, colVerifier P S, hcol_pt, fun _ => rfl⟩
  let f : α → ℕ := fun a =>
    27 ^ 19 * 5 ^ 22 * 2 ^ ((Polynomial.C (4 * 16) * S.coinLength).eval (enc a).length) *
        (rej a) ^ 22 +
      2 ^ 22 * 25 ^ 19 * 2 ^ ((Polynomial.C (1 * 19) * P.commonLength).eval (enc a).length) *
        (col a) ^ 19
  have hf_mem : f ∈ SharpP enc :=
    SharpP.add_mem
      (SharpP.mul_mem
        (SharpP.mul_mem
          (SharpP.mul_mem (SharpP.pow_mem (SharpP.natCast_mem 27) 19)
            (SharpP.pow_mem (SharpP.natCast_mem 5) 22))
          (SharpP.two_pow_mem (Polynomial.C (4 * 16) * S.coinLength)))
        (SharpP.pow_mem hrej_mem 22))
      (SharpP.mul_mem
        (SharpP.mul_mem
          (SharpP.mul_mem (SharpP.pow_mem (SharpP.natCast_mem 2) 22)
            (SharpP.pow_mem (SharpP.natCast_mem 25) 19))
          (SharpP.two_pow_mem (Polynomial.C (1 * 19) * P.commonLength)))
        (SharpP.pow_mem hcol_mem 19))
  let T : α → ℕ := fun a =>
    2 ^ 22 * 27 ^ 19 * 2 ^ ((Polynomial.C (4 * 38) * S.coinLength).eval (enc a).length)
  have hT_pt : ComputableInPolyTime T enc encNat :=
    (((ComputableInPolyTime.const 2).binary_pow' (.const 22)).binary_mul'
      ((ComputableInPolyTime.const 27).binary_pow' (.const 19))).binary_mul'
      ((ComputableInPolyTime.const 2).binary_pow' (by polytime))
  refine ⟨f, hf_mem, T, hT_pt, fun a => ?_⟩
  set c := S.coinLength.eval (enc a).length
  set m := P.commonLength.eval (enc a).length
  set D := 2 ^ (4 * c)
  set M := 2 ^ m
  set acc := acceptCount (accVerifier P S) a ((4 * S.coinLength).eval (enc a).length)
  have h4eval : (4 * S.coinLength).eval (enc a).length = 4 * c := by
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
    rfl
  have hacc_le : acc ≤ D := by
    dsimp only [acc, D]
    rw [h4eval]
    exact acceptCount_le_two_pow
  have hrej_eq : rej a = D - acc := by
    dsimp only [rej, acc, D]
    rw [h4eval, acceptCount_not]
  have hgap := gap_arithmetic (M := M) (col := col a) (pow_pos (by decide) (4 * c)) hacc_le
  have hf_eq : f a = 27 ^ 19 * 5 ^ 22 * D ^ 16 * (D - acc) ^ 22 +
      2 ^ 22 * 25 ^ 19 * M ^ 19 * (col a) ^ 19 := by
    dsimp only [f]
    rw [two_pow_eval_mul 4 16, two_pow_eval_mul 1 19, one_mul, hrej_eq]
  have hT_eq : T a = 2 ^ 22 * 27 ^ 19 * D ^ 38 := by
    dsimp only [T]
    rw [two_pow_eval_mul 4 38]
  rw [hf_eq, hT_eq]
  refine ⟨fun ha => hgap.1 (no_bound P S (hsound a ha)), fun ha => ?_⟩
  have ha' : a ∈ A := Set.notMem_compl_iff.mp ha
  obtain ⟨habort, hcond⟩ := hpzk a ha'
  exact hgap.2 (yes_accept_bound P S (hcomp a ha') habort hcond)
    (yes_collision_bound P S habort hcond)

/-- **`NIPZK ⊆ PP`**: from `NIPZK ⊆ coSBP` (`compl_mem_SBP_of_mem_NIPZK`,
[DixonGayenPavanVinodchandran2020], Theorem 1), `SBP ⊆ PP` (`SBP_subset_PP`), and closure of `PP`
under complement (`compl_mem_PP`, [Gill1977]). -/
theorem NIPZK_subset_PP {α : Type} {enc : α ↪ List Bool} : NIPZK enc ⊆ PP enc := fun _ hA => by
  simpa only [compl_compl] using compl_mem_PP (SBP_subset_PP (compl_mem_SBP_of_mem_NIPZK hA))

end Cslib.Complexity
