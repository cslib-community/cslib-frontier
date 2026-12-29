/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Foundations.Data.BitString.Counter
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Privacy.DifferentialPrivacy.FingerprintingCodeReduction
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Crypto.Computational.OneWayToPRF
import CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKey
import CslibFrontier.Crypto.Protocols.McEliece.Samplers
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Traitor Tracing and Computational Lower Bounds for Differential Privacy

This module formalizes Section 6.1 of Salil Vadhan's tutorial *The Complexity of Differential
Privacy* [Vadhan2016] (Definitions 6.1–6.3, Theorem 6.4, Theorem 6.5, and Corollary 6.6).

## Main definitions

* `Cslib.Privacy.TraitorTracingScheme`, `Cslib.Privacy.TraitorTracingScheme.IsCorrect`:
  private-key traitor-tracing scheme syntax `(Gen, Enc, Dec)` and perfect decryption correctness
  ([Vadhan2016, Definition 6.1, p. 51]).
* `Cslib.Privacy.IsUsefulDecryptor`, `Cslib.Privacy.StatelessOutcome`,
  `Cslib.Privacy.TraitorTracingScheme.statelessExperiment`,
  `Cslib.Privacy.TraitorTracingScheme.statelessTraceFailure`: stateless-pirate traitor-tracing
  experiment and failure probability ([Vadhan2016, Definition 6.2, p. 52]).
* `Cslib.Privacy.IsCooperative`, `Cslib.Privacy.StatefulTracer`,
  `Cslib.Privacy.StatefulOutcome`, `Cslib.Privacy.TraitorTracingScheme.statefulExperiment`,
  `Cslib.Privacy.TraitorTracingScheme.statefulTraceFailure`,
  `Cslib.Privacy.TraitorTracingScheme.statefulCompletenessFailure`,
  `Cslib.Privacy.TraitorTracingScheme.statefulSoundnessFailure`: stateful/cooperative-pirate
  tracing experiment, combined failure probability, and completeness/soundness decomposition
  ([Vadhan2016, Definition 6.3, p. 52]).
* `Cslib.Privacy.UniformStatefulTraitorTracing`,
  `Cslib.Privacy.UniformStatefulTraitorTracing.IsStatefulSecure`,
  `Cslib.Privacy.UniformStatefulTraitorTracing.IsStronglyStatefulSecure`: uniform strict-PPT
  asymptotic traitor-tracing security against polynomial-time coalition samplers and stateful
  pirates.
* `Cslib.Privacy.cfnScheme`, `Cslib.Privacy.cfnTracer`, `Cslib.Privacy.cfnUniformTraitorTracing`,
  `Cslib.Privacy.cfnBlockLen`, `Cslib.Privacy.cfnQueryCount`: Chor–Fiat–Naor + Boneh–Shaw
  traitor-tracing instantiation from any length-preserving PRF.
* `Cslib.Privacy.ratAnswerVal`, `Cslib.Privacy.roundRatAnswer`: binary-encoded rational answer
  model `ℤ × ℕ` with uniform polynomial-time rounding to `{false, true}`.

## Main results

* `Cslib.Privacy.statelessTraceFailure_le_statefulTraceFailure`: stateful-pirate tracing implies
  stateless-pirate tracing ([Vadhan2016, §6.1, p. 52]).
* `Cslib.Privacy.traitorTracing_dp_tradeoff_sum`,
  `Cslib.Privacy.traitorTracing_dp_tradeoff_strong_sum`,
  `Cslib.Privacy.not_isPPT_dp_countingQueries_of_uniformStatefulSecure`,
  `Cslib.Privacy.not_isPPT_dp_countingQueries_of_uniformStronglyStatefulSecure`: quantitative and
  uniform strict-PPT reductions from stateful traitor tracing to computational hardness of
  answering counting queries under differential privacy ([Vadhan2016, Theorem 6.5, p. 53]).
* `Cslib.Privacy.cfnScheme_isCorrect`, `Cslib.Privacy.cfn_statefulCompletenessFailure_eq_zero`,
  `Cslib.Privacy.cfn_isUniformStronglyStatefulSecure`,
  `Cslib.Privacy.exists_uniformStatefulTraitorTracing_of_oneWay`: Chor–Fiat–Naor + Boneh–Shaw
  uniform strongly stateful-pirate secure traitor-tracing scheme from any uniform one-way
  function ([Vadhan2016, Theorem 6.4, pp. 52–53]).
* `Cslib.Privacy.not_isPPT_dp_countingQueries_of_oneWay`,
  `Cslib.Privacy.not_isPPT_dp_countingQueries_rat_of_oneWay`: assuming uniform one-way functions,
  no uniform strict-PPT `(1, 1 / (10 · n(d)))`-differentially private mechanism answers
  `Õ(n(d)³ · (log d)²)` efficiently evaluable counting queries within error `< 1 / 2`
  ([Vadhan2016, Corollary 6.6, p. 53]).

## Scope and model disclosures

* **Fingerprinting code instantiation (Theorem 6.4 & Corollary 6.6):** Concrete constructions
  instantiate the fingerprinting code with the formalized Boneh–Shaw code (`bonehShawCode`) at
  block length `cfnBlockLen n d = 2 · n(d)² · (⌊log₂(d + 2)⌋ + 1)²`, giving
  `cfnQueryCount n d = (n(d) + 1) · 2 · n(d)² · (⌊log₂(d + 2)⌋ + 1)² = Õ(n(d)³ · (log d)²)`
  ciphertext queries rather than Vadhan's cited Tardos `Õ(n²)` code (Theorem 5.18 is not
  formalized in this repository).
* **User key length:** Each user's secret key `encodeUserKey n i sk` prefixes the `d`-bit PRF
  key with its fixed-width `(⌊log₂(n(d) + 1)⌋ + 1)`-bit user index so `cfnDec` takes only
  `(key, ct)`, giving total key length `d + ⌊log₂(n(d) + 1)⌋ + 1` rather than literally `d` bits.
* **Query representation:** Theorem 6.5 is polymorphic in any efficiently compilable query family
  `(Q, evalQ, compile)`; concrete Theorem 6.4 and Corollary 6.6 pass ciphertexts directly as
  uniformly polynomial-time evaluable query descriptions `List (List Bool)` evaluated by `cfnDec`,
  rather than compiled De Morgan Boolean circuits.
* **Uniform strict-PPT model and coalition quantification:** Intractability is stated as
  non-existence of a uniform strict-PPT multi-tape probabilistic Turing machine (`¬ IsPPTOn`) with
  polynomially roundable (in particular binary-rational `ℤ × ℕ`) answers, and uniform stateful
  security quantifies over uniform strict-PPT coalition samplers (covering deterministic polytime
  coalitions and Vadhan's random-erasure coalition on p. 53).

## References

* [S. Vadhan, *The Complexity of Differential Privacy*][Vadhan2016], §6.1, Definitions 6.1–6.3,
  Theorem 6.4, Theorem 6.5, and Corollary 6.6 (August 9, 2016 tutorial manuscript, printed
  pp. 51–54 / PDF pp. 52–55).
-/

open scoped ENNReal NNReal BigOperators

public section

namespace Cslib.Privacy

open Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

/-! ### 1. Abstract Traitor-Tracing Schemes and Security Definitions (Definitions 6.1–6.3) -/

section AbstractTraitorTracing

/-- Core algorithms `(Gen, Enc, Dec)` of a traitor-tracing scheme for `n` users
([Vadhan2016, Definition 6.1]). The tracing algorithm is supplied separately for the stateless
(Definition 6.2) and stateful-cooperative (Definition 6.3) variants. -/
structure TraitorTracingScheme (n : ℕ) (Key BK TK CT : Type*) where
  /-- Randomized key generation outputting user keys `(k₁, …, kₙ)`, broadcast key `bk`, and
  tracing key `tk`. -/
  gen : PMF ((Fin n → Key) × BK × TK)
  /-- Randomized encryption algorithm taking broadcast key `bk` and a bit message `m : Bool`. -/
  enc : BK → Bool → PMF CT
  /-- Deterministic decryption algorithm taking a user key `kᵢ` and a ciphertext `c`. -/
  dec : Key → CT → Bool

/-- Perfect decryption correctness ([Vadhan2016, Definition 6.1, item 3]): for every key tuple
`(keys, bk, tk)` in the support of `gen`, every user `i`, every bit `m`, and every ciphertext `c`
in the support of `enc bk m`, `dec (keys i) c = m`. -/
@[expose] def TraitorTracingScheme.IsCorrect {n : ℕ} {Key BK TK CT : Type*}
    (tts : TraitorTracingScheme n Key BK TK CT) : Prop :=
  ∀ keys bk tk, (keys, bk, tk) ∈ tts.gen.support →
    ∀ (i : Fin n) (m : Bool), ∀ c ∈ (tts.enc bk m).support, tts.dec (keys i) c = m

/-- Usefulness of a stateless pirate decoder `decP : CT → Bool` under broadcast key `bk`
([Vadhan2016, Definition 6.2]): `decP` decrypts every supported encryption of `m ∈ {false, true}`
to `m`. -/
@[expose] def IsUsefulDecryptor {BK CT : Type*} (enc : BK → Bool → PMF CT) (bk : BK)
    (decP : CT → Bool) : Prop :=
  ∀ (m : Bool), ∀ c ∈ (enc bk m).support, decP c = m

/-- Equivalence with the probability-1 formulation of usefulness in [Vadhan2016, Definition 6.2]:
`IsUsefulDecryptor enc bk decP` iff `Pr[decP (enc bk m) = m] = 1` for every `m : Bool`. -/
theorem isUsefulDecryptor_iff_prob_eq_one {BK CT : Type*} (enc : BK → Bool → PMF CT) (bk : BK)
    (decP : CT → Bool) :
    IsUsefulDecryptor enc bk decP ↔
      ∀ m : Bool, (enc bk m).toOuterMeasure {c | decP c = m} = 1 := by
  constructor
  · intro h m
    have hcompl : (enc bk m).toOuterMeasure {c | decP c = m}ᶜ = 0 :=
      Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun c hc hne =>
        hne (h m c hc)
    have hsum := Probability.PMF.toOuterMeasure_add_compl_ennreal (enc bk m) {c | decP c = m}
    rwa [hcompl, add_zero] at hsum
  · intro h m c hc
    by_contra hne
    have hpos : 0 < enc bk m c := pos_iff_ne_zero.mpr ((PMF.mem_support_iff (enc bk m) c).mp hc)
    have hcompl : 0 < (enc bk m).toOuterMeasure {x | decP x = m}ᶜ := by
      refine lt_of_lt_of_le hpos ?_
      rw [← PMF.toOuterMeasure_apply_singleton]
      exact MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr hne)
    have hsum := Probability.PMF.toOuterMeasure_add_compl_ennreal (enc bk m) {x | decP x = m}
    rw [h m] at hsum
    have hzero : (enc bk m).toOuterMeasure {x | decP x = m}ᶜ = 0 := by
      have hreal := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add ENNReal.one_ne_top (Probability.PMF.toOuterMeasure_ne_top _ _),
        ENNReal.toReal_one] at hreal
      have htr : ((enc bk m).toOuterMeasure {x | decP x = m}ᶜ).toReal = 0 := by linarith
      exact (ENNReal.toReal_eq_zero_iff _).mp htr |>.resolve_right
        (Probability.PMF.toOuterMeasure_ne_top _ _)
    exact hcompl.ne' hzero

/-- Outcome of the stateless traitor-tracing experiment ([Vadhan2016, Definition 6.2]). -/
structure StatelessOutcome (n : ℕ) (Key BK DecP : Type*) where
  /-- Generated user keys. -/
  keys : Fin n → Key
  /-- Generated broadcast key. -/
  bk : BK
  /-- Pirate decoder output by the stateless pirate. -/
  decoder : DecP
  /-- Accused user `some i`, or `none` (`⊥`) on tracing failure. -/
  accused : Option (Fin n)

/-- Joint experiment for stateless-pirate tracing ([Vadhan2016, Definition 6.2]): draw
`(keys, bk, tk) ← tts.gen`, run the pirate `P` on `(keys i)_{i ∈ S}` to produce a decoder `decP`,
and run `trace tk decP` to obtain an accused user. -/
@[expose] noncomputable def TraitorTracingScheme.statelessExperiment {n : ℕ}
    {Key BK TK CT DecP : Type*} (tts : TraitorTracingScheme n Key BK TK CT)
    (trace : TK → DecP → PMF (Option (Fin n))) (S : Finset (Fin n))
    (P : (S → Key) → PMF DecP) : PMF (StatelessOutcome n Key BK DecP) :=
  tts.gen.bind fun ⟨keys, bk, tk⟩ =>
    (P fun i : S => keys i.val).bind fun decP =>
      (trace tk decP).map fun acc => ⟨keys, bk, decP, acc⟩

/-- Tracing failure probability against a stateless pirate ([Vadhan2016, Definition 6.2]):
`Pr[Trace(P̃, tk) ∉ S ∧ P̃ is a useful decryptor]`. -/
@[expose] noncomputable def TraitorTracingScheme.statelessTraceFailure {n : ℕ}
    {Key BK TK CT DecP : Type*} (tts : TraitorTracingScheme n Key BK TK CT)
    (trace : TK → DecP → PMF (Option (Fin n))) (eval : DecP → CT → Bool)
    (S : Finset (Fin n)) (P : (S → Key) → PMF DecP) : ℝ :=
  ((tts.statelessExperiment trace S P).toOuterMeasure
    {o | IsUsefulDecryptor tts.enc o.bk (eval o.decoder) ∧
      ∀ i ∈ S, o.accused ≠ some i}).toReal

/-- Cooperativeness predicate for a stateful pirate ([Vadhan2016, Definition 6.3]): for every
coordinate `j` where `cs j` is in the support of `enc bk b`, the pirate's answer `w j` equals `b`.
-/
@[expose] def IsCooperative {k : ℕ} {BK CT : Type*} (enc : BK → Bool → PMF CT) (bk : BK)
    (cs : Fin k → CT) (w : Fin k → Bool) : Prop :=
  ∀ (j : Fin k) (b : Bool), cs j ∈ (enc bk b).support → w j = b

/-- A single-query nonadaptive stateful tracing algorithm ([Vadhan2016, Definition 6.3]):
`traceQuery` uses `tk` to produce internal state `st` and a `k`-tuple of ciphertexts `cs`, and
`traceFinish` maps `(st, w)` to an accused user `Option (Fin n)`. -/
structure StatefulTracer (n k : ℕ) (TK CT TraceState : Type*) where
  /-- Generate tracer state and `k` nonadaptive challenge ciphertexts from `tk`. -/
  traceQuery : TK → PMF (TraceState × (Fin k → CT))
  /-- Given tracer state and pirate answers `w : Fin k → Bool`, output an accused user or `none`. -/
  traceFinish : TraceState → (Fin k → Bool) → PMF (Option (Fin n))

/-- Outcome of the stateful traitor-tracing experiment ([Vadhan2016, Definition 6.3]). -/
structure StatefulOutcome (n k : ℕ) (Key BK CT : Type*) where
  /-- Generated user keys. -/
  keys : Fin n → Key
  /-- Generated broadcast key. -/
  bk : BK
  /-- `k` challenge ciphertexts issued by `traceQuery`. -/
  ciphertexts : Fin k → CT
  /-- `k` answer bits returned by the stateful pirate. -/
  answers : Fin k → Bool
  /-- Accused user `some i`, or `none` (`⊥`) on tracing failure. -/
  accused : Option (Fin n)

/-- Joint experiment for stateful-pirate tracing ([Vadhan2016, Definition 6.3]): draw
`(keys, bk, tk) ← tts.gen`, `(st, cs) ← tr.traceQuery tk`, `w ← P (keys|_S) cs`, and
`acc ← tr.traceFinish st w`. -/
@[expose] noncomputable def TraitorTracingScheme.statefulExperiment {n k : ℕ}
    {Key BK TK CT TraceState : Type*} (tts : TraitorTracingScheme n Key BK TK CT)
    (tr : StatefulTracer n k TK CT TraceState) (S : Finset (Fin n))
    (P : (S → Key) → (Fin k → CT) → PMF (Fin k → Bool)) :
    PMF (StatefulOutcome n k Key BK CT) :=
  tts.gen.bind fun ⟨keys, bk, tk⟩ =>
    (tr.traceQuery tk).bind fun ⟨st, cs⟩ =>
      (P (fun i : S => keys i.val) cs).bind fun w =>
        (tr.traceFinish st w).map fun acc => ⟨keys, bk, cs, w, acc⟩

/-- Combined stateful-tracing failure probability ([Vadhan2016, Definition 6.3]):
`Pr[P cooperates ∧ Trace^P(tk) ∉ S]`. -/
@[expose] noncomputable def TraitorTracingScheme.statefulTraceFailure {n k : ℕ}
    {Key BK TK CT TraceState : Type*} (tts : TraitorTracingScheme n Key BK TK CT)
    (tr : StatefulTracer n k TK CT TraceState) (S : Finset (Fin n))
    (P : (S → Key) → (Fin k → CT) → PMF (Fin k → Bool)) : ℝ :=
  ((tts.statefulExperiment tr S P).toOuterMeasure
    {o | IsCooperative tts.enc o.bk o.ciphertexts o.answers ∧
      ∀ i ∈ S, o.accused ≠ some i}).toReal

/-- Completeness failure probability of stateful tracing: `Pr[P cooperates ∧ Trace^P(tk) = none]`.
-/
@[expose] noncomputable def TraitorTracingScheme.statefulCompletenessFailure {n k : ℕ}
    {Key BK TK CT TraceState : Type*} (tts : TraitorTracingScheme n Key BK TK CT)
    (tr : StatefulTracer n k TK CT TraceState) (S : Finset (Fin n))
    (P : (S → Key) → (Fin k → CT) → PMF (Fin k → Bool)) : ℝ :=
  ((tts.statefulExperiment tr S P).toOuterMeasure
    {o | IsCooperative tts.enc o.bk o.ciphertexts o.answers ∧ o.accused = none}).toReal

/-- Unconditional false-accusation soundness failure probability of stateful tracing:
`Pr[∃ i ∉ S, Trace^P(tk) = some i]` (without requiring `P` to cooperate). -/
@[expose] noncomputable def TraitorTracingScheme.statefulSoundnessFailure {n k : ℕ}
    {Key BK TK CT TraceState : Type*} (tts : TraitorTracingScheme n Key BK TK CT)
    (tr : StatefulTracer n k TK CT TraceState) (S : Finset (Fin n))
    (P : (S → Key) → (Fin k → CT) → PMF (Fin k → Bool)) : ℝ :=
  ((tts.statefulExperiment tr S P).toOuterMeasure
    {o | ∃ i ∉ S, o.accused = some i}).toReal

/-- Splitting `accused ∉ S` into `accused = none` (completeness failure) and
`∃ i ∉ S, accused = some i` (false accusation) bounds Definition 6.3 tracing failure by the sum
of completeness and unconditional soundness failures. -/
theorem TraitorTracingScheme.statefulTraceFailure_le_add {n k : ℕ}
    {Key BK TK CT TraceState : Type*} (tts : TraitorTracingScheme n Key BK TK CT)
    (tr : StatefulTracer n k TK CT TraceState) (S : Finset (Fin n))
    (P : (S → Key) → (Fin k → CT) → PMF (Fin k → Bool)) :
    tts.statefulTraceFailure tr S P ≤
      tts.statefulCompletenessFailure tr S P + tts.statefulSoundnessFailure tr S P := by
  refine Probability.PMF.toOuterMeasure_toReal_le_add (tts.statefulExperiment tr S P)
    (s := {o | IsCooperative tts.enc o.bk o.ciphertexts o.answers ∧ o.accused = none})
    (t := {o | ∃ i ∉ S, o.accused = some i}) ?_
  rintro ⟨_, _, _, _, acc⟩ ⟨hcoop, hnot⟩
  cases acc with
  | none => exact Or.inl ⟨hcoop, rfl⟩
  | some i => exact Or.inr ⟨i, fun hi => hnot i hi rfl, rfl⟩

/-- Convert a stateful tracer into a stateless tracer by evaluating the pirate decoder `decP`
independently on each challenge ciphertext ([Vadhan2016, §6.1, p. 52]). -/
@[expose] noncomputable def StatefulTracer.toStateless {n k : ℕ}
    {TK CT TraceState DecP : Type*} (tr : StatefulTracer n k TK CT TraceState)
    (eval : DecP → CT → Bool) (tk : TK) (decP : DecP) : PMF (Option (Fin n)) :=
  (tr.traceQuery tk).bind fun ⟨st, cs⟩ => tr.traceFinish st fun j => eval decP (cs j)

/-- **Tracing stateless pirates is easier than tracing stateful cooperative pirates**
([Vadhan2016, §6.1, remark after Definition 6.3, p. 52]): whenever a stateless pirate decoder
`decP` is a useful decryptor, evaluating it on each ciphertext yields cooperative answers, so
stateless tracing failure under `tr.toStateless eval` is at most stateful tracing failure against
the induced stateful pirate. -/
theorem TraitorTracingScheme.statelessTraceFailure_le_statefulTraceFailure {n k : ℕ}
    {Key BK TK CT TraceState DecP : Type*} (tts : TraitorTracingScheme n Key BK TK CT)
    (tr : StatefulTracer n k TK CT TraceState) (eval : DecP → CT → Bool)
    (S : Finset (Fin n)) (P : (S → Key) → PMF DecP) :
    tts.statelessTraceFailure (tr.toStateless eval) eval S P ≤
      tts.statefulTraceFailure tr S (fun kS cs => (P kS).map fun decP j => eval decP (cs j)) := by
  unfold statelessTraceFailure statefulTraceFailure
  let μ : PMF (StatelessOutcome n Key BK DecP × (Fin k → CT)) :=
    tts.gen.bind fun ⟨keys, bk, tk⟩ =>
      (P fun i : S => keys i.val).bind fun decP =>
        (tr.traceQuery tk).bind fun ⟨st, cs⟩ =>
          (tr.traceFinish st fun j => eval decP (cs j)).map fun acc =>
            (⟨keys, bk, decP, acc⟩, cs)
  have h1 : tts.statelessExperiment (tr.toStateless eval) S P = μ.map Prod.fst := by
    simp only [statelessExperiment, StatefulTracer.toStateless, μ, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
  have h2 : tts.statefulExperiment tr S (fun kS cs => (P kS).map fun decP j => eval decP (cs j)) =
      μ.map fun p => ⟨p.1.keys, p.1.bk, p.2, fun j => eval p.1.decoder (p.2 j), p.1.accused⟩ := by
    simp only [statefulExperiment, μ, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨keys, bk, tk⟩ _ => ?_
    rw [PMF.bind_comm]
  rw [h1, h2, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono ?_)
  rintro ⟨⟨keys, bk, decP, acc⟩, cs⟩ ⟨huse, hnot⟩
  exact ⟨fun j b hcs => huse b (cs j) hcs, hnot⟩

end AbstractTraitorTracing

/-! ### 2. Quantitative Stateful Traitor Tracing ⇒ DP Counting-Query Lower Bounds (Theorem 6.5) -/

section QuantitativeTheorem65

/-- Bijection `Fin n ≃ Finset.univ.erase m` matching `datasetOfCoalitionView`: when `m = Fin.last n`
it sends `r ↦ r.castSucc`; when `m = i₀.castSucc` it places `Fin.last n` at slot `i₀` and keeps
every `r ≠ i₀` at `r.castSucc`. -/
@[expose] def equivEraseSlot {n : ℕ} (m : Fin (n + 1)) :
    Fin n ≃ (Finset.univ.erase m : Finset (Fin (n + 1))) where
  toFun r :=
    if hm : r.castSucc = m then
      ⟨Fin.last n, Finset.mem_erase.mpr
        ⟨fun h => Fin.castSucc_ne_last r (hm.trans h.symm), Finset.mem_univ _⟩⟩
    else
      ⟨r.castSucc, Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩⟩
  invFun x :=
    if hx : x.val = Fin.last n then
      m.castPred (fun h => (Finset.mem_erase.mp x.property).1 (hx.trans h.symm))
    else
      x.val.castPred hx
  left_inv r := by
    by_cases hm : r.castSucc = m
    · simp only [hm, ↓reduceDIte]
      subst hm
      exact Fin.castPred_castSucc
    · simp only [hm, ↓reduceDIte, Fin.castSucc_ne_last, Fin.castPred_castSucc]
  right_inv x := by
    apply Subtype.ext
    by_cases hx : x.val = Fin.last n
    · have hmne : m ≠ Fin.last n := fun h => (Finset.mem_erase.mp x.property).1 (hx.trans h.symm)
      simp only [hx, ↓reduceDIte, Fin.castSucc_castPred m hmne]
    · have hne : x.val ≠ m := (Finset.mem_erase.mp x.property).1
      simp only [hx, ↓reduceDIte, Fin.castSucc_castPred x.val hx, hne]

/-- Rounding an accurate counting-query answer vector `a : Fin k → Answer` (error `< 1 / 2` on all
`k` decryption counting queries) yields cooperative answers whenever the traitor-tracing scheme is
correct and `1 ≤ n`. -/
theorem isCooperative_round_of_correct {n k : ℕ} (hn : 1 ≤ n)
    {Key BK TK CT Q Answer : Type*} {tts : TraitorTracingScheme (n + 1) Key BK TK CT}
    (hcorr : tts.IsCorrect) {evalQ : Q → Key → Bool} {compile : CT → Q}
    (hcomp : ∀ c key, evalQ (compile c) key = tts.dec key c)
    {valAns : Answer → ℝ} {roundAns : Answer → Bool}
    (hround_false : ∀ a, |valAns a| < 1 / 2 → roundAns a = false)
    (hround_true : ∀ a, |valAns a - 1| < 1 / 2 → roundAns a = true)
    {keys : Fin (n + 1) → Key} {bk : BK} {tk : TK}
    (hgen : (keys, bk, tk) ∈ tts.gen.support)
    {S : Finset (Fin (n + 1))} (e : Fin n ≃ S) (cs : Fin k → CT) {a : Fin k → Answer}
    (ha : ∀ j : Fin k,
      |valAns (a j) - countingQueryVec (fun j key => evalQ (compile (cs j)) key)
        (fun r => keys (e r).val) j| < 1 / 2) :
    IsCooperative tts.enc bk cs (fun j => roundAns (a j)) := by
  intro j b hcs
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have havg : countingQueryVec (fun j key => evalQ (compile (cs j)) key)
      (fun r => keys (e r).val) j = if b then 1 else 0 := by
    rw [countingQueryVec, Fintype.card_fin]
    have hall : ∀ r : Fin n, evalQ (compile (cs j)) (keys (e r).val) = b := fun r =>
      (hcomp (cs j) (keys (e r).val)).trans (hcorr keys bk tk hgen (e r).val b (cs j) hcs)
    cases b with
    | false =>
      have hemp : (Finset.univ.filter fun r : Fin n =>
          evalQ (compile (cs j)) (keys (e r).val) = true) = ∅ := by
        ext r
        simp [hall r]
      simp [hemp]
    | true =>
      have huniv : (Finset.univ.filter fun r : Fin n =>
          evalQ (compile (cs j)) (keys (e r).val) = true) = Finset.univ := by
        ext r
        simp [hall r]
      simp [huniv, div_self hn_pos.ne']
  have hj := ha j
  rw [havg] at hj
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hj
    exact hround_false (a j) hj
  | true =>
    simp only [↓reduceIte] at hj
    exact hround_true (a j) hj

/-- Stateful pirate built from a counting-query mechanism `M`, query compiler `compile`, answer
rounding `roundAns`, and coalition-to-dataset bijection `e : Fin n ≃ S` ([Vadhan2016, Theorem 6.5
proof, p. 53]). -/
@[expose] noncomputable def pirateOfQueryMechanism {n k : ℕ} {Key CT Q Answer : Type*}
    (M : (Fin n → Key) → (Fin k → Q) → PMF (Fin k → Answer)) (compile : CT → Q)
    (roundAns : Answer → Bool) {S : Finset (Fin (n + 1))} (e : Fin n ≃ S) :
    (S → Key) → (Fin k → CT) → PMF (Fin k → Bool) :=
  fun kS cs => (M (fun r => kS (e r)) (fun j => compile (cs j))).map fun a j => roundAns (a j)

private theorem statefulExperiment_not_cooperative_le {n k : ℕ} (hn : 1 ≤ n)
    {Key BK TK CT TraceState Q Answer : Type*} {tts : TraitorTracingScheme (n + 1) Key BK TK CT}
    (hcorr : tts.IsCorrect) (tr : StatefulTracer (n + 1) k TK CT TraceState)
    {evalQ : Q → Key → Bool} {compile : CT → Q}
    (hcomp : ∀ c key, evalQ (compile c) key = tts.dec key c)
    {valAns : Answer → ℝ} {roundAns : Answer → Bool}
    (hround_false : ∀ a, |valAns a| < 1 / 2 → roundAns a = false)
    (hround_true : ∀ a, |valAns a - 1| < 1 / 2 → roundAns a = true)
    {M : (Fin n → Key) → (Fin k → Q) → PMF (Fin k → Answer)} {β : ℝ}
    (hacc : ∀ (x : Fin n → Key) (qs : Fin k → Q),
      ((M x qs).toOuterMeasure {a | ∃ j : Fin k,
        1 / 2 ≤ |valAns (a j) - countingQueryVec (fun j key => evalQ (qs j) key) x j|}).toReal ≤
        β)
    (S : Finset (Fin (n + 1))) (e : Fin n ≃ S) :
    ((tts.statefulExperiment tr S (pirateOfQueryMechanism M compile roundAns e)).toOuterMeasure
      {o | ¬ IsCooperative tts.enc o.bk o.ciphertexts o.answers}).toReal ≤ β := by
  have hβ0 : 0 ≤ β := by
    obtain ⟨⟨keys₀, _, tk₀⟩, _⟩ := tts.gen.support_nonempty
    obtain ⟨⟨_, cs₀⟩, _⟩ := (tr.traceQuery tk₀).support_nonempty
    exact ENNReal.toReal_nonneg.trans
      (hacc (fun r => keys₀ (e r).val) (fun j => compile (cs₀ j)))
  rw [← ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) hβ0]
  unfold TraitorTracingScheme.statefulExperiment pirateOfQueryMechanism
  have hzero_compl : tts.gen.toOuterMeasure tts.gen.supportᶜ = 0 :=
    Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ h hnot => hnot h
  refine (Probability.PMF.toOuterMeasure_bind_le_add tts.gen _ tts.gen.supportᶜ
    {o : StatefulOutcome (n + 1) k Key BK CT |
      ¬ IsCooperative tts.enc o.bk o.ciphertexts o.answers} (ENNReal.ofReal β)
    fun ⟨keys, bk, tk⟩ hgen _ => ?_).trans (by rw [hzero_compl, zero_add])
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun ⟨st, cs⟩ => ?_
  dsimp only
  rw [PMF.bind_map]
  have hsub :
      (M (fun r => keys (e r).val) (fun j => compile (cs j))).toOuterMeasure
        {a | ∃ j : Fin k, 1 / 2 ≤
          |valAns (a j) - countingQueryVec (fun j key => evalQ (compile (cs j)) key)
            (fun r => keys (e r).val) j|} ≤ ENNReal.ofReal β :=
    (ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) hβ0).mpr
      (hacc _ _)
  refine le_trans ?_ hsub
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : ∀ j : Fin k,
      |valAns (a j) - countingQueryVec (fun j key => evalQ (compile (cs j)) key)
        (fun r => keys (e r).val) j| < 1 / 2
  · have hcoop :=
      isCooperative_round_of_correct hn hcorr hcomp hround_false hround_true hgen e cs ha
    have hzero :
        ((tr.traceFinish st (fun j => roundAns (a j))).map fun acc =>
            (⟨keys, bk, cs, fun j => roundAns (a j), acc⟩ : StatefulOutcome (n + 1) k Key BK CT)
          ).toOuterMeasure {o | ¬ IsCooperative tts.enc o.bk o.ciphertexts o.answers} = 0 := by
      rw [PMF.toOuterMeasure_map_apply]
      exact Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ _ h => h hcoop
    simp [hzero]
  · have hmem : a ∈ {a | ∃ j : Fin k, 1 / 2 ≤
        |valAns (a j) - countingQueryVec (fun j key => evalQ (compile (cs j)) key)
          (fun r => keys (e r).val) j|} := by
      simpa only [Set.mem_ofPred_eq, not_forall, not_lt] using ha
    rw [Set.indicator_of_mem hmem]
    exact mul_le_of_le_one_right zero_le (Probability.PMF.toOuterMeasure_le_one _ _)

private theorem statefulExperiment_accused_notMem_le {n k : ℕ} (hn : 1 ≤ n)
    {Key BK TK CT TraceState Q Answer : Type*} {tts : TraitorTracingScheme (n + 1) Key BK TK CT}
    (hcorr : tts.IsCorrect) (tr : StatefulTracer (n + 1) k TK CT TraceState)
    {evalQ : Q → Key → Bool} {compile : CT → Q}
    (hcomp : ∀ c key, evalQ (compile c) key = tts.dec key c)
    {valAns : Answer → ℝ} {roundAns : Answer → Bool}
    (hround_false : ∀ a, |valAns a| < 1 / 2 → roundAns a = false)
    (hround_true : ∀ a, |valAns a - 1| < 1 / 2 → roundAns a = true)
    {M : (Fin n → Key) → (Fin k → Q) → PMF (Fin k → Answer)} {β : ℝ}
    (hacc : ∀ (x : Fin n → Key) (qs : Fin k → Q),
      ((M x qs).toOuterMeasure {a | ∃ j : Fin k,
        1 / 2 ≤ |valAns (a j) - countingQueryVec (fun j key => evalQ (qs j) key) x j|}).toReal ≤
        β)
    (S : Finset (Fin (n + 1))) (e : Fin n ≃ S) :
    ((tts.statefulExperiment tr S (pirateOfQueryMechanism M compile roundAns e)).toOuterMeasure
      {o | ∀ i ∈ S, o.accused ≠ some i}).toReal ≤
      β + tts.statefulTraceFailure tr S (pirateOfQueryMechanism M compile roundAns e) := by
  refine (Probability.PMF.toOuterMeasure_toReal_le_add
    (tts.statefulExperiment tr S (pirateOfQueryMechanism M compile roundAns e))
    (s := {o | ¬ IsCooperative tts.enc o.bk o.ciphertexts o.answers})
    (t := {o | IsCooperative tts.enc o.bk o.ciphertexts o.answers ∧
      ∀ i ∈ S, o.accused ≠ some i}) ?_).trans
    (add_le_add
      (statefulExperiment_not_cooperative_le hn hcorr tr hcomp hround_false hround_true hacc S e)
      le_rfl)
  intro o ho
  by_cases hcoop : IsCooperative tts.enc o.bk o.ciphertexts o.answers
  · exact Or.inr ⟨hcoop, ho⟩
  · exact Or.inl hcoop

/-- Single-user DP step for stateful traitor tracing: replacing user `i₀.castSucc` by
`Fin.last n` in the pirate's dataset scales the probability of accusing `i₀.castSucc` by at most
`exp ε` plus `δ`. -/
private theorem traitorTracing_dp_single_user {n k : ℕ} {Key BK TK CT TraceState Q Answer : Type*}
    (tts : TraitorTracingScheme (n + 1) Key BK TK CT)
    (tr : StatefulTracer (n + 1) k TK CT TraceState) (compile : CT → Q)
    (roundAns : Answer → Bool)
    {M : (Fin n → Key) → (Fin k → Q) → PMF (Fin k → Answer)} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : ∀ qs, DifferentiallyPrivate HammingAdjacent (fun x => M x qs) ε δ) (i₀ : Fin n) :
    (tts.statefulExperiment tr (Finset.univ.erase (Fin.last n))
      (pirateOfQueryMechanism M compile roundAns (equivEraseSlot (Fin.last n)))).toOuterMeasure
      {o | o.accused = some i₀.castSucc} ≤
      ENNReal.ofReal (Real.exp ε) *
        (tts.statefulExperiment tr (Finset.univ.erase i₀.castSucc)
          (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))).toOuterMeasure
          {o | o.accused = some i₀.castSucc} + δ := by
  let rnd : (Fin k → Answer) → (Fin k → Bool) := fun a j => roundAns (a j)
  let run (keys : Fin (n + 1) → Key) (bk : BK) (st : TraceState) (cs : Fin k → CT)
      (x : Fin n → Key) : ℝ≥0∞ :=
    (((M x (fun j => compile (cs j))).map rnd).bind fun w =>
      (tr.traceFinish st w).map fun acc =>
        (⟨keys, bk, cs, w, acc⟩ : StatefulOutcome (n + 1) k Key BK CT)).toOuterMeasure
      {o | o.accused = some i₀.castSucc}
  dsimp only [TraitorTracingScheme.statefulExperiment, pirateOfQueryMechanism]
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc ∑' p, tts.gen p *
        ((tr.traceQuery p.2.2).bind fun q =>
          ((M (fun r => p.1 (equivEraseSlot (Fin.last n) r).val)
            (fun j => compile (q.2 j))).map rnd).bind fun w =>
            (tr.traceFinish q.1 w).map fun acc =>
              (⟨p.1, p.2.1, q.2, w, acc⟩ : StatefulOutcome (n + 1) k Key BK CT)
          ).toOuterMeasure {o | o.accused = some i₀.castSucc}
      ≤ ∑' p, tts.gen p *
          (ENNReal.ofReal (Real.exp ε) *
            ((tr.traceQuery p.2.2).bind fun q =>
              ((M (fun r => p.1 (equivEraseSlot i₀.castSucc r).val)
                (fun j => compile (q.2 j))).map rnd).bind fun w =>
                (tr.traceFinish q.1 w).map fun acc =>
                  (⟨p.1, p.2.1, q.2, w, acc⟩ : StatefulOutcome (n + 1) k Key BK CT)
              ).toOuterMeasure {o | o.accused = some i₀.castSucc} + δ) := by
        refine tsum_le_tsum fun ⟨keys, bk, tk⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
        rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
        calc ∑' q, tr.traceQuery tk q *
              run keys bk q.1 q.2 (fun r => keys (equivEraseSlot (Fin.last n) r).val)
            ≤ ∑' q, tr.traceQuery tk q *
                (ENNReal.ofReal (Real.exp ε) *
                  run keys bk q.1 q.2 (fun r => keys (equivEraseSlot i₀.castSucc r).val) + δ) := by
              refine tsum_le_tsum fun ⟨st, cs⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
              have hupd : (fun r => keys (equivEraseSlot i₀.castSucc r).val) =
                  Function.update (fun r => keys (equivEraseSlot (Fin.last n) r).val)
                    i₀ (keys (Fin.last n)) :=
                funext fun r => by
                  by_cases hr : r = i₀
                  · subst hr
                    simp [equivEraseSlot]
                  · simp [equivEraseSlot, hr, Fin.castSucc_inj]
              exact (((hM (fun j => compile (cs j))).map rnd).bind fun w =>
                (tr.traceFinish st w).map fun acc =>
                  (⟨keys, bk, cs, w, acc⟩ : StatefulOutcome (n + 1) k Key BK CT))
                (hupd ▸ hammingAdjacent_update _ i₀ _) {o | o.accused = some i₀.castSucc}
          _ = ENNReal.ofReal (Real.exp ε) *
                (∑' q, tr.traceQuery tk q *
                  run keys bk q.1 q.2 (fun r => keys (equivEraseSlot i₀.castSucc r).val)) + δ := by
              simp_rw [mul_add, mul_left_comm (tr.traceQuery tk _) (ENNReal.ofReal (Real.exp ε))]
              rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
                (tr.traceQuery tk).tsum_coe, one_mul]
    _ = ENNReal.ofReal (Real.exp ε) *
          (∑' p, tts.gen p *
            ((tr.traceQuery p.2.2).bind fun q =>
              ((M (fun r => p.1 (equivEraseSlot i₀.castSucc r).val)
                (fun j => compile (q.2 j))).map rnd).bind fun w =>
                (tr.traceFinish q.1 w).map fun acc =>
                  (⟨p.1, p.2.1, q.2, w, acc⟩ : StatefulOutcome (n + 1) k Key BK CT)
              ).toOuterMeasure {o | o.accused = some i₀.castSucc}) + δ := by
        simp_rw [mul_add, mul_left_comm (tts.gen _) (ENNReal.ofReal (Real.exp ε))]
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tts.gen.tsum_coe, one_mul]

/-- Core DP sum-over-coalitions step for stateful traitor tracing: accusing some member of
`S₀ = univ.erase (Fin.last n)` is bounded by `exp ε` times the sum over `i₀ : Fin n` of falsely
accusing `i₀.castSucc` when `i₀.castSucc` is removed from the coalition, plus `n · δ`. -/
theorem traitorTracing_dp_sum_step {n k : ℕ} {Key BK TK CT TraceState Q Answer : Type*}
    (tts : TraitorTracingScheme (n + 1) Key BK TK CT)
    (tr : StatefulTracer (n + 1) k TK CT TraceState) (compile : CT → Q)
    (roundAns : Answer → Bool)
    {M : (Fin n → Key) → (Fin k → Q) → PMF (Fin k → Answer)} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : ∀ qs, DifferentiallyPrivate HammingAdjacent (fun x => M x qs) ε δ) (hδ : δ ≠ ⊤) :
    let S₀ : Finset (Fin (n + 1)) := Finset.univ.erase (Fin.last n)
    ((tts.statefulExperiment tr S₀
        (pirateOfQueryMechanism M compile roundAns (equivEraseSlot (Fin.last n)))).toOuterMeasure
      {o | ∃ i ∈ S₀, o.accused = some i}).toReal ≤
      Real.exp ε * (∑ i₀ : Fin n,
        ((tts.statefulExperiment tr (Finset.univ.erase i₀.castSucc)
          (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))).toOuterMeasure
          {o | o.accused = some i₀.castSucc}).toReal) +
        (n : ℝ) * δ.toReal := by
  classical
  intro S₀
  let μ₀ := tts.statefulExperiment tr S₀
    (pirateOfQueryMechanism M compile roundAns (equivEraseSlot (Fin.last n)))
  have hunion : {o : StatefulOutcome (n + 1) k Key BK CT | ∃ i ∈ S₀, o.accused = some i} =
      ⋃ i₀ ∈ (Finset.univ : Finset (Fin n)), {o | o.accused = some i₀.castSucc} := by
    ext o
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, S₀, Finset.mem_erase]
    exact ⟨fun ⟨i, ⟨hi, _⟩, h⟩ =>
        ⟨i.castPred hi, ⟨trivial, by simpa only [Fin.castSucc_castPred] using h⟩⟩,
      fun ⟨i₀, _, h⟩ => ⟨i₀.castSucc, ⟨Fin.castSucc_ne_last i₀, trivial⟩, h⟩⟩
  have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i₀ => {o : StatefulOutcome (n + 1) k Key BK CT | o.accused = some i₀.castSucc}) :=
    fun _ _ _ _ hne => Set.disjoint_left.mpr fun _ h1 h2 =>
      hne (Fin.castSucc_inj.mp (Option.some.inj (h1.symm.trans h2)))
  rw [hunion, Probability.PMF.toOuterMeasure_biUnion_finset μ₀ Finset.univ hdisj,
    ENNReal.toReal_sum fun _ _ => Probability.PMF.toOuterMeasure_ne_top _ _]
  have hterm : ∀ i₀ : Fin n,
      (μ₀.toOuterMeasure {o | o.accused = some i₀.castSucc}).toReal ≤
        Real.exp ε * ((tts.statefulExperiment tr (Finset.univ.erase i₀.castSucc)
          (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))).toOuterMeasure
          {o | o.accused = some i₀.castSucc}).toReal + δ.toReal := fun i₀ => by
    have hdp_en := traitorTracing_dp_single_user tts tr compile roundAns hM i₀
    ennreal_to_real using hdp_en
  calc ∑ i₀ : Fin n, (μ₀.toOuterMeasure {o | o.accused = some i₀.castSucc}).toReal
      ≤ ∑ i₀ : Fin n, (Real.exp ε *
          ((tts.statefulExperiment tr (Finset.univ.erase i₀.castSucc)
            (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))).toOuterMeasure
            {o | o.accused = some i₀.castSucc}).toReal + δ.toReal) :=
        Finset.sum_le_sum fun i₀ _ => hterm i₀
    _ = Real.exp ε * (∑ i₀ : Fin n,
          ((tts.statefulExperiment tr (Finset.univ.erase i₀.castSucc)
            (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))).toOuterMeasure
            {o | o.accused = some i₀.castSucc}).toReal) + (n : ℝ) * δ.toReal := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]

/-- Lower bound on accusing a coalition member in `S₀ = univ.erase (Fin.last n)` for an
accurate counting-query mechanism (shared by `traitorTracing_dp_tradeoff_sum` and
`traitorTracing_dp_tradeoff_strong_sum`). -/
private theorem statefulExperiment_accused_mem_ge {n k : ℕ} (hn : 1 ≤ n)
    {Key BK TK CT TraceState Q Answer : Type*} {tts : TraitorTracingScheme (n + 1) Key BK TK CT}
    (hcorr : tts.IsCorrect) (tr : StatefulTracer (n + 1) k TK CT TraceState)
    {evalQ : Q → Key → Bool} {compile : CT → Q}
    (hcomp : ∀ c key, evalQ (compile c) key = tts.dec key c)
    {valAns : Answer → ℝ} {roundAns : Answer → Bool}
    (hround_false : ∀ a, |valAns a| < 1 / 2 → roundAns a = false)
    (hround_true : ∀ a, |valAns a - 1| < 1 / 2 → roundAns a = true)
    {M : (Fin n → Key) → (Fin k → Q) → PMF (Fin k → Answer)} {β : ℝ}
    (hacc : ∀ (x : Fin n → Key) (qs : Fin k → Q),
      ((M x qs).toOuterMeasure {a | ∃ j : Fin k,
        1 / 2 ≤ |valAns (a j) - countingQueryVec (fun j key => evalQ (qs j) key) x j|}).toReal ≤
        β) :
    let S₀ : Finset (Fin (n + 1)) := Finset.univ.erase (Fin.last n)
    1 - β - tts.statefulTraceFailure tr S₀
        (pirateOfQueryMechanism M compile roundAns (equivEraseSlot (Fin.last n))) ≤
      ((tts.statefulExperiment tr S₀
        (pirateOfQueryMechanism M compile roundAns (equivEraseSlot (Fin.last n)))).toOuterMeasure
        {o | ∃ i ∈ S₀, o.accused = some i}).toReal := by
  intro S₀
  let μ₀ := tts.statefulExperiment tr S₀
    (pirateOfQueryMechanism M compile roundAns (equivEraseSlot (Fin.last n)))
  have hS₀_compl :
      (μ₀.toOuterMeasure {o | ∃ i ∈ S₀, o.accused = some i}ᶜ).toReal ≤
        β + tts.statefulTraceFailure tr S₀
          (pirateOfQueryMechanism M compile roundAns (equivEraseSlot (Fin.last n))) := by
    have heq : {o : StatefulOutcome (n + 1) k Key BK CT | ∃ i ∈ S₀, o.accused = some i}ᶜ =
        {o | ∀ i ∈ S₀, o.accused ≠ some i} := by
      ext o
      simp
    rw [heq]
    exact statefulExperiment_accused_notMem_le hn hcorr tr hcomp hround_false hround_true hacc S₀
      (equivEraseSlot (Fin.last n))
  linarith [Probability.PMF.toOuterMeasure_toReal_compl μ₀ {o | ∃ i ∈ S₀, o.accused = some i}]

/-- **Quantitative stateful-traitor-tracing-to-DP tradeoff (sum-of-erasures form, Definition 6.3)**
([Vadhan2016, Theorem 6.5]): for a correct `(n + 1)`-user scheme (`1 ≤ n`) and an `(ε, δ)`-DP
counting-query mechanism `M` with error `< 1 / 2` except with probability `β`,
`1 - β - ξ₀ ≤ exp ε · (n · β + ∑ i₀, ξ_{i₀}) + n · δ`, where `ξ₀` is the Definition 6.3 tracing
failure on `S₀ = univ.erase (Fin.last n)` and `ξ_{i₀}` is the failure on
`S'(i₀) = univ.erase i₀.castSucc`. -/
theorem traitorTracing_dp_tradeoff_sum {n k : ℕ} (hn : 1 ≤ n)
    {Key BK TK CT TraceState Q Answer : Type*} {tts : TraitorTracingScheme (n + 1) Key BK TK CT}
    (hcorr : tts.IsCorrect) (tr : StatefulTracer (n + 1) k TK CT TraceState)
    {evalQ : Q → Key → Bool} {compile : CT → Q}
    (hcomp : ∀ c key, evalQ (compile c) key = tts.dec key c)
    {valAns : Answer → ℝ} {roundAns : Answer → Bool}
    (hround_false : ∀ a, |valAns a| < 1 / 2 → roundAns a = false)
    (hround_true : ∀ a, |valAns a - 1| < 1 / 2 → roundAns a = true)
    {M : (Fin n → Key) → (Fin k → Q) → PMF (Fin k → Answer)} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : ∀ qs, DifferentiallyPrivate HammingAdjacent (fun x => M x qs) ε δ) (hδ : δ ≠ ⊤)
    {β : ℝ} (hacc : ∀ (x : Fin n → Key) (qs : Fin k → Q),
      ((M x qs).toOuterMeasure {a | ∃ j : Fin k,
        1 / 2 ≤ |valAns (a j) - countingQueryVec (fun j key => evalQ (qs j) key) x j|}).toReal ≤
        β) :
    let S₀ : Finset (Fin (n + 1)) := Finset.univ.erase (Fin.last n)
    1 - β - tts.statefulTraceFailure tr S₀
        (pirateOfQueryMechanism M compile roundAns (equivEraseSlot (Fin.last n))) ≤
      Real.exp ε * ((n : ℝ) * β + ∑ i₀ : Fin n,
        tts.statefulTraceFailure tr (Finset.univ.erase i₀.castSucc)
          (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))) +
        (n : ℝ) * δ.toReal := by
  intro S₀
  have hS₀_ge := statefulExperiment_accused_mem_ge hn hcorr tr hcomp hround_false hround_true hacc
  have hstep := traitorTracing_dp_sum_step tts tr compile roundAns hM hδ
  have hsum_le :
      (∑ i₀ : Fin n,
        ((tts.statefulExperiment tr (Finset.univ.erase i₀.castSucc)
          (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))).toOuterMeasure
          {o | o.accused = some i₀.castSucc}).toReal) ≤
        (n : ℝ) * β + ∑ i₀ : Fin n,
          tts.statefulTraceFailure tr (Finset.univ.erase i₀.castSucc)
            (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc)) := by
    have hpt : ∀ i₀ : Fin n,
        ((tts.statefulExperiment tr (Finset.univ.erase i₀.castSucc)
          (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))).toOuterMeasure
          {o | o.accused = some i₀.castSucc}).toReal ≤
          β + tts.statefulTraceFailure tr (Finset.univ.erase i₀.castSucc)
            (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc)) := fun i₀ =>
      (Probability.PMF.toOuterMeasure_toReal_mono_on_support _
        (t := {o | ∀ i ∈ Finset.univ.erase i₀.castSucc, o.accused ≠ some i})
        fun _ _ ho i hi hacc_i =>
          (Finset.mem_erase.mp hi).1 (Option.some.inj (hacc_i.symm.trans ho))).trans
        (statefulExperiment_accused_notMem_le hn hcorr tr hcomp hround_false hround_true hacc
          (Finset.univ.erase i₀.castSucc) (equivEraseSlot i₀.castSucc))
    calc ∑ i₀ : Fin n,
          ((tts.statefulExperiment tr (Finset.univ.erase i₀.castSucc)
            (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))).toOuterMeasure
            {o | o.accused = some i₀.castSucc}).toReal
        ≤ ∑ i₀ : Fin n, (β + tts.statefulTraceFailure tr (Finset.univ.erase i₀.castSucc)
            (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))) :=
          Finset.sum_le_sum fun i₀ _ => hpt i₀
      _ = (n : ℝ) * β + ∑ i₀ : Fin n,
            tts.statefulTraceFailure tr (Finset.univ.erase i₀.castSucc)
              (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  exact hS₀_ge.trans (hstep.trans
    (add_le_add (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos ε).le) le_rfl))

/-- **Quantitative stateful-traitor-tracing-to-DP tradeoff (strong soundness form)**
([Vadhan2016, Theorem 6.5]): using unconditional false-accusation soundness on the erased
coalitions removes the `n · exp ε · β` term, ruling out any constant failure probability
`β < 9 / 10` at `(1, 1 / (10 n))`-DP. -/
theorem traitorTracing_dp_tradeoff_strong_sum {n k : ℕ} (hn : 1 ≤ n)
    {Key BK TK CT TraceState Q Answer : Type*} {tts : TraitorTracingScheme (n + 1) Key BK TK CT}
    (hcorr : tts.IsCorrect) (tr : StatefulTracer (n + 1) k TK CT TraceState)
    {evalQ : Q → Key → Bool} {compile : CT → Q}
    (hcomp : ∀ c key, evalQ (compile c) key = tts.dec key c)
    {valAns : Answer → ℝ} {roundAns : Answer → Bool}
    (hround_false : ∀ a, |valAns a| < 1 / 2 → roundAns a = false)
    (hround_true : ∀ a, |valAns a - 1| < 1 / 2 → roundAns a = true)
    {M : (Fin n → Key) → (Fin k → Q) → PMF (Fin k → Answer)} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : ∀ qs, DifferentiallyPrivate HammingAdjacent (fun x => M x qs) ε δ) (hδ : δ ≠ ⊤)
    {β : ℝ} (hacc : ∀ (x : Fin n → Key) (qs : Fin k → Q),
      ((M x qs).toOuterMeasure {a | ∃ j : Fin k,
        1 / 2 ≤ |valAns (a j) - countingQueryVec (fun j key => evalQ (qs j) key) x j|}).toReal ≤
        β) :
    let S₀ : Finset (Fin (n + 1)) := Finset.univ.erase (Fin.last n)
    1 - β - tts.statefulTraceFailure tr S₀
        (pirateOfQueryMechanism M compile roundAns (equivEraseSlot (Fin.last n))) ≤
      Real.exp ε * (∑ i₀ : Fin n,
        tts.statefulSoundnessFailure tr (Finset.univ.erase i₀.castSucc)
          (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))) +
        (n : ℝ) * δ.toReal := by
  intro S₀
  have hS₀_ge := statefulExperiment_accused_mem_ge hn hcorr tr hcomp hround_false hround_true hacc
  have hstep := traitorTracing_dp_sum_step tts tr compile roundAns hM hδ
  have hsum_le :
      (∑ i₀ : Fin n,
        ((tts.statefulExperiment tr (Finset.univ.erase i₀.castSucc)
          (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc))).toOuterMeasure
          {o | o.accused = some i₀.castSucc}).toReal) ≤
        ∑ i₀ : Fin n,
          tts.statefulSoundnessFailure tr (Finset.univ.erase i₀.castSucc)
            (pirateOfQueryMechanism M compile roundAns (equivEraseSlot i₀.castSucc)) := by
    refine Finset.sum_le_sum fun i₀ _ =>
      Probability.PMF.toOuterMeasure_toReal_mono_on_support _
        (t := {o : StatefulOutcome (n + 1) k Key BK CT |
          ∃ i ∉ Finset.univ.erase i₀.castSucc, o.accused = some i})
        fun _ _ ho => ⟨i₀.castSucc, Finset.notMem_erase _ _, ho⟩
  exact hS₀_ge.trans (hstep.trans
    (add_le_add (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos ε).le) le_rfl))

end QuantitativeTheorem65

/-! ### 3. Uniform Strict-PPT Traitor Tracing and Theorem 6.5 -/

section UniformTheorem65

/-- Real value of a rational-pair answer `(p, q) : ℤ × ℕ` (`p / q`, with `0` at `q = 0`). -/
@[expose] noncomputable def ratAnswerVal (a : ℤ × ℕ) : ℝ :=
  (a.1 : ℝ) / (a.2 : ℝ)

/-- Polynomial-time threshold rounding for a rational-pair answer `(p, q) : ℤ × ℕ`: returns `true`
iff `0 < q` and `q ≤ 2 * p` (i.e., `1 / 2 ≤ p / q`). -/
@[expose] def roundRatAnswer (a : ℤ × ℕ) : Bool :=
  decide ((a.2 : ℤ) ≤ 2 * a.1 ∧ 0 < a.2)

/-- `roundRatAnswer` is computable in polynomial time under binary integer and natural encodings. -/
@[fun_prop]
theorem computableInPolyTime_roundRatAnswer :
    ComputableInPolyTime roundRatAnswer (encProd encIntBin encNat) encBool := by
  have hq : ComputableInPolyTime (fun a : ℤ × ℕ => (a.2 : ℤ))
      (encProd encIntBin encNat) encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.snd encIntBin encNat)
  have h2p : ComputableInPolyTime (fun a : ℤ × ℕ => (2 : ℤ) * a.1)
      (encProd encIntBin encNat) encIntBin :=
    ComputableInPolyTime.intBin_mul' (.const 2) (ComputableInPolyTime.fst encIntBin encNat)
  have hle : ComputableInPolyTime (fun a : ℤ × ℕ => decide ((a.2 : ℤ) ≤ 2 * a.1))
      (encProd encIntBin encNat) encBool :=
    ComputableInPolyTime.intBin_le' hq h2p
  have hpos : ComputableInPolyTime (fun a : ℤ × ℕ => decide (0 < a.2))
      (encProd encIntBin encNat) encBool :=
    ComputableInPolyTime.binary_lt' (.const 0) (ComputableInPolyTime.snd encIntBin encNat)
  exact (ComputableInPolyTime.bool_and.comp (hle.prod hpos)).of_enc_eq fun a => by
    simp only [Function.comp_apply, roundRatAnswer, Bool.decide_and]

/-- `roundRatAnswer` rounds any rational within `< 1 / 2` of `0` to `false`. -/
theorem roundRatAnswer_of_abs_lt_half {a : ℤ × ℕ} (h : |ratAnswerVal a| < 1 / 2) :
    roundRatAnswer a = false := by
  rcases Nat.eq_zero_or_pos a.2 with h0 | hpos
  · simp [roundRatAnswer, h0]
  · have hqR : (0 : ℝ) < (a.2 : ℝ) := Nat.cast_pos.mpr hpos
    have hlt : (a.1 : ℝ) / (a.2 : ℝ) < 1 / 2 := (abs_lt.mp h).2
    have h2 : (2 : ℝ) * (a.1 : ℝ) < (a.2 : ℝ) := by
      have := (div_lt_iff₀ hqR).mp hlt
      linarith
    have hZ : 2 * a.1 < (a.2 : ℤ) := by exact_mod_cast h2
    simp only [roundRatAnswer, decide_eq_false_iff_not, not_and]
    intro hle
    omega

/-- `roundRatAnswer` rounds any rational within `< 1 / 2` of `1` to `true`. -/
theorem roundRatAnswer_of_abs_sub_one_lt_half {a : ℤ × ℕ} (h : |ratAnswerVal a - 1| < 1 / 2) :
    roundRatAnswer a = true := by
  have hpos : 0 < a.2 := by
    by_contra h0
    have ha0 : a.2 = 0 := Nat.eq_zero_of_not_pos h0
    simp only [ratAnswerVal, ha0, Nat.cast_zero, div_zero, zero_sub, abs_neg, abs_one] at h
    norm_num at h
  have hqR : (0 : ℝ) < (a.2 : ℝ) := Nat.cast_pos.mpr hpos
  have hgt : 1 / 2 < (a.1 : ℝ) / (a.2 : ℝ) := by
    have h1 := (abs_lt.mp h).1
    unfold ratAnswerVal at h1
    linarith
  have h2 : (a.2 : ℝ) < 2 * (a.1 : ℝ) := by
    have := (lt_div_iff₀ hqR).mp hgt
    linarith
  have hZ : (a.2 : ℤ) ≤ 2 * a.1 := by
    have : (a.2 : ℤ) < 2 * a.1 := by exact_mod_cast h2
    omega
  simp [roundRatAnswer, hZ, hpos]

/-- Decode a Boolean membership mask `mask : List Bool` into a coalition `Finset (Fin n)`. -/
@[expose] def maskToFinset (n : ℕ) (mask : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => mask.getD i.val false = true

/-- Coalition view exposed to a uniform stateful pirate: user `i ∈ S` is revealed as
`some (keys i)` while every `i ∉ S` is masked as `none`. -/
@[expose] def coalitionView {n : ℕ} (S : Finset (Fin n)) (keys : Fin n → List Bool) :
    List (Option (List Bool)) :=
  List.ofFn fun i : Fin n => if i ∈ S then some (keys i) else none

/-- Deterministic uniform missing-slot dataset builder: given a length-`(n + 1)` coalition view
with one missing slot, fills that slot with the last user's key (producing `[k₀, …, k_{n-1}]` on
`S₀ = univ.erase (Fin.last n)` and `Function.update [k₀, …, k_{n-1}] i₀ kₙ` on
`S'(i₀) = univ.erase i₀.castSucc`). -/
@[expose] def datasetOfCoalitionView (view : List (Option (List Bool))) : List (List Bool) :=
  let lastKey := (view.getLast?.join).getD []
  view.dropLast.map fun o => o.getD lastKey

private theorem datasetOfCoalitionView_coalitionView {n : ℕ} (m : Fin (n + 1))
    (keys : Fin (n + 1) → List Bool) :
    datasetOfCoalitionView (coalitionView (Finset.univ.erase m) keys) =
      List.ofFn fun r : Fin n => keys (equivEraseSlot m r).val := by
  apply List.ext_getElem
  · simp [datasetOfCoalitionView, coalitionView]
  · intro r hr1 hr2
    have hrn : r < n := by simpa [List.length_ofFn] using hr2
    let rf : Fin n := ⟨r, hrn⟩
    have hdrop : (coalitionView (Finset.univ.erase m) keys).dropLast[r]'(by
        simpa [datasetOfCoalitionView] using hr1) =
        if rf.castSucc ∈ Finset.univ.erase m then some (keys rf.castSucc) else none := by
      rw [List.getElem_dropLast]
      simp only [coalitionView, List.getElem_ofFn]
      rfl
    have hlast_eq : (coalitionView (Finset.univ.erase m) keys).getLast? =
        some (if Fin.last n ∈ Finset.univ.erase m then some (keys (Fin.last n)) else none) := by
      rw [List.getLast?_eq_getElem?]
      simp only [coalitionView, List.length_ofFn, Nat.add_sub_cancel, List.getElem?_ofFn,
        Nat.lt_succ_self, ↓reduceDIte]
      rfl
    simp only [datasetOfCoalitionView, List.getElem_map, hdrop, List.getElem_ofFn, equivEraseSlot,
      Equiv.coe_fn_mk]
    have hrf : (⟨r, hrn⟩ : Fin n) = rf := rfl
    rw [hrf]
    by_cases hm : rf.castSucc = m
    · have hlast_mem : Fin.last n ∈ Finset.univ.erase m :=
        Finset.mem_erase.mpr ⟨fun h => Fin.castSucc_ne_last rf (hm.trans h.symm), Finset.mem_univ _⟩
      simp [hm, hlast_eq, hlast_mem]
    · have hm_mem : rf.castSucc ∈ Finset.univ.erase m :=
        Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩
      simp [hm, hm_mem]

private theorem computableInPolyTime_datasetOfCoalitionView :
    ComputableInPolyTime datasetOfCoalitionView
      (encList (encSilentOption encBits)) (encList encBits) := by
  have hlast : ComputableInPolyTime (fun v : List (Option (List Bool)) => (v.getLast?.join).getD [])
      (encList (encSilentOption encBits)) encBits := by
    have heq : (fun v : List (Option (List Bool)) => (v.getLast?.join).getD []) =
        fun v => ((v[v.length - 1]?).getD none).getD [] := by
      funext v
      cases v with
      | nil => rfl
      | cons a tl =>
        rw [List.getLast?_eq_getElem?]
        simp only [List.length_cons, Nat.add_sub_cancel]
        cases (a :: tl)[tl.length]? <;> rfl
    rw [heq]
    polytime
  have hdrop : ComputableInPolyTime (fun v : List (Option (List Bool)) => v.dropLast)
      (encList (encSilentOption encBits)) (encList (encSilentOption encBits)) := by
    have heq : (fun v : List (Option (List Bool)) => v.dropLast) =
        fun v => v.take (v.length - 1) := by
      funext v
      rw [List.dropLast_eq_take]
    rw [heq]
    polytime
  unfold datasetOfCoalitionView
  exact ComputableInPolyTime.mapWith (encP := encBits) (encA := encSilentOption encBits)
    (encB := encBits) (f := fun p : List Bool × Option (List Bool) => p.2.getD p.1)
    (by polytime) hlast hdrop

/-- Encoding for the input `(1^d, view, cs)` of a uniform stateful pirate. -/
abbrev encStatefulPirateInput {CT : Type} (encCT : CT ↪ List Bool) :
    ℕ × List (Option (List Bool)) × List CT ↪ List Bool :=
  encProd encUnary (encProd (encList (encSilentOption encBits)) (encList encCT))

/-- A uniform family of stateful traitor-tracing schemes indexed by security parameter `d`, with
user count `n d`, tracing query count `k d`, bit-word keys, and encoded ciphertexts `CT`. -/
structure UniformStatefulTraitorTracing (CT : Type) (encCT : CT ↪ List Bool) where
  /-- Number of users `n d` at security parameter `d`. -/
  userCount : ℕ → ℕ
  /-- Number of tracing ciphertext queries `k d` at security parameter `d`. -/
  queryCount : ℕ → ℕ
  /-- Broadcast key type at security parameter `d`. -/
  BK : ℕ → Type
  /-- Tracing key type at security parameter `d`. -/
  TK : ℕ → Type
  /-- Tracer internal state type at security parameter `d`. -/
  TraceState : ℕ → Type
  /-- Core traitor-tracing scheme at security parameter `d`. -/
  scheme : ∀ d, TraitorTracingScheme (userCount d) (List Bool) (BK d) (TK d) CT
  /-- Single-query nonadaptive stateful tracer at security parameter `d`. -/
  tracer : ∀ d, StatefulTracer (userCount d) (queryCount d) (TK d) CT (TraceState d)
  /-- Perfect decryption correctness at every security parameter. -/
  correct : ∀ d, (scheme d).IsCorrect

/-- Convert a word-level stateful pirate `P` into a typed `Fin (k d)` pirate on `S`. -/
@[expose] noncomputable def uniformPirateToFin {n k : ℕ} {CT : Type}
    (P : List (Option (List Bool)) → List CT → ProbComp (List Bool))
    (S : Finset (Fin n)) :
    (S → List Bool) → (Fin k → CT) → PMF (Fin k → Bool) :=
  fun kS cs =>
    (ProbComp.eval (P (List.ofFn fun i : Fin n => if hi : i ∈ S then some (kS ⟨i, hi⟩) else none)
      (List.ofFn cs))).map fun w j => w.getD j.val false

/-- Uniform Definition 6.3 security against stateful cooperative pirates: for every uniform
strict-PPT coalition sampler `coalGen` and every uniform strict-PPT stateful pirate `P`, the
expected tracing failure probability over `mask ← coalGen d` is negligible in `d`. -/
@[expose] def UniformStatefulTraitorTracing.IsStatefulSecure {CT : Type}
    {encCT : CT ↪ List Bool} (U : UniformStatefulTraitorTracing CT encCT) : Prop :=
  ∀ (coalGen : ℕ → ProbComp (List Bool)),
    IsPPTOn encUnary encBits coalGen →
    ∀ (P : ℕ → List (Option (List Bool)) → List CT → ProbComp (List Bool)),
      IsPPTOn (encStatefulPirateInput encCT) encBits (fun x => P x.1 x.2.1 x.2.2) →
      Negligible fun d =>
        (((ProbComp.eval (coalGen d)).bind fun mask =>
          (U.scheme d).statefulExperiment (U.tracer d) (maskToFinset (U.userCount d) mask)
            (uniformPirateToFin (P d) (maskToFinset (U.userCount d) mask))
          |>.map fun o => (mask, o)).toOuterMeasure
          {p | IsCooperative (U.scheme d).enc p.2.bk p.2.ciphertexts p.2.answers ∧
            ∀ i ∈ maskToFinset (U.userCount d) p.1, p.2.accused ≠ some i}).toNNReal

/-- Uniform strong stateful security: both completeness failure on cooperative pirates and
unconditional false-accusation soundness failure (without requiring cooperativeness) are
negligible in `d` for every uniform strict-PPT coalition sampler and stateful pirate. -/
structure UniformStatefulTraitorTracing.IsStronglyStatefulSecure {CT : Type}
    {encCT : CT ↪ List Bool} (U : UniformStatefulTraitorTracing CT encCT) : Prop where
  /-- Negligible completeness failure on cooperative pirates. -/
  completeness : ∀ (coalGen : ℕ → ProbComp (List Bool)),
    IsPPTOn encUnary encBits coalGen →
    ∀ (P : ℕ → List (Option (List Bool)) → List CT → ProbComp (List Bool)),
      IsPPTOn (encStatefulPirateInput encCT) encBits (fun x => P x.1 x.2.1 x.2.2) →
      Negligible fun d =>
        (((ProbComp.eval (coalGen d)).bind fun mask =>
          (U.scheme d).statefulExperiment (U.tracer d) (maskToFinset (U.userCount d) mask)
            (uniformPirateToFin (P d) (maskToFinset (U.userCount d) mask))
          |>.map fun o => (mask, o)).toOuterMeasure
          {p | IsCooperative (U.scheme d).enc p.2.bk p.2.ciphertexts p.2.answers ∧
            p.2.accused = none}).toNNReal
  /-- Negligible unconditional false-accusation probability. -/
  soundness : ∀ (coalGen : ℕ → ProbComp (List Bool)),
    IsPPTOn encUnary encBits coalGen →
    ∀ (P : ℕ → List (Option (List Bool)) → List CT → ProbComp (List Bool)),
      IsPPTOn (encStatefulPirateInput encCT) encBits (fun x => P x.1 x.2.1 x.2.2) →
      Negligible fun d =>
        (((ProbComp.eval (coalGen d)).bind fun mask =>
          (U.scheme d).statefulExperiment (U.tracer d) (maskToFinset (U.userCount d) mask)
            (uniformPirateToFin (P d) (maskToFinset (U.userCount d) mask))
          |>.map fun o => (mask, o)).toOuterMeasure
          {p | ∃ i ∉ maskToFinset (U.userCount d) p.1, p.2.accused = some i}).toNNReal

/-- Strong uniform stateful security implies Definition 6.3 uniform stateful security. -/
theorem UniformStatefulTraitorTracing.IsStronglyStatefulSecure.isStatefulSecure {CT : Type}
    {encCT : CT ↪ List Bool} {U : UniformStatefulTraitorTracing CT encCT}
    (h : U.IsStronglyStatefulSecure) : U.IsStatefulSecure := by
  intro coalGen hcoal P hP
  have h1 := h.completeness coalGen hcoal P hP
  have h2 := h.soundness coalGen hcoal P hP
  have hle : ∀ d,
      ((((ProbComp.eval (coalGen d)).bind fun mask =>
        ((U.scheme d).statefulExperiment (U.tracer d) (maskToFinset (U.userCount d) mask)
          (uniformPirateToFin (P d) (maskToFinset (U.userCount d) mask))).map fun o => (mask, o)
        ).toOuterMeasure
        {p | IsCooperative (U.scheme d).enc p.2.bk p.2.ciphertexts p.2.answers ∧
          ∀ i ∈ maskToFinset (U.userCount d) p.1, p.2.accused ≠ some i}).toNNReal : ℝ) ≤
      ((((ProbComp.eval (coalGen d)).bind fun mask =>
        ((U.scheme d).statefulExperiment (U.tracer d) (maskToFinset (U.userCount d) mask)
          (uniformPirateToFin (P d) (maskToFinset (U.userCount d) mask))).map fun o => (mask, o)
        ).toOuterMeasure
        {p | IsCooperative (U.scheme d).enc p.2.bk p.2.ciphertexts p.2.answers ∧
          p.2.accused = none}).toNNReal : ℝ) +
      ((((ProbComp.eval (coalGen d)).bind fun mask =>
        ((U.scheme d).statefulExperiment (U.tracer d) (maskToFinset (U.userCount d) mask)
          (uniformPirateToFin (P d) (maskToFinset (U.userCount d) mask))).map fun o => (mask, o)
        ).toOuterMeasure
        {p | ∃ i ∉ maskToFinset (U.userCount d) p.1, p.2.accused = some i}).toNNReal : ℝ) := by
    intro d
    simpa only [ENNReal.coe_toNNReal_eq_toReal] using
      Probability.PMF.toOuterMeasure_toReal_le_add
        ((ProbComp.eval (coalGen d)).bind fun mask =>
          ((U.scheme d).statefulExperiment (U.tracer d) (maskToFinset (U.userCount d) mask)
            (uniformPirateToFin (P d) (maskToFinset (U.userCount d) mask))).map fun o => (mask, o))
        (s := {p | IsCooperative (U.scheme d).enc p.2.bk p.2.ciphertexts p.2.answers ∧
          p.2.accused = none})
        (t := {p | ∃ i ∉ maskToFinset (U.userCount d) p.1, p.2.accused = some i})
        (by
          rintro ⟨mask, o⟩ ⟨hcoop, hnot⟩
          cases hacc : o.accused with
          | none => exact Or.inl ⟨hcoop, hacc⟩
          | some i => exact Or.inr ⟨i, fun hi => hnot i hi hacc, hacc⟩)
  negligible using hle

/-- Deterministic coalition mask for `S₀ = Finset.univ.erase (Fin.last n)` on `n + 1` users. -/
private def eraseLastMask (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

private theorem maskToFinset_eraseLastMask (n : ℕ) :
    maskToFinset (n + 1) (eraseLastMask n) = Finset.univ.erase (Fin.last n) := by
  ext i
  simp only [maskToFinset, eraseLastMask, Finset.mem_univ, Finset.mem_erase, and_true]
  by_cases hi : i = Fin.last n
  · subst hi
    simp [List.getD_eq_getElem?_getD]
  · have hlt : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
      (fun h => hi (Fin.ext h))
    simp [hi, List.getD_eq_getElem?_getD, List.getElem?_append_left, hlt]

/-- Strict fair-coin PPT coalition sampler drawing `r ← sampleDyadicIndex n` and erasing user `r`
when `r < n` (otherwise returning the full coalition `Finset.univ`). -/
private noncomputable def randomEraseMask (n : ℕ) : ProbComp (List Bool) :=
  (fun r => (List.range (n + 1)).map fun j => decide (j ≠ r)) <$> ProbComp.sampleDyadicIndex n

private theorem maskToFinset_randomEraseMask_lt {n r : ℕ} (hr : r < n) :
    maskToFinset (n + 1) ((List.range (n + 1)).map fun j => decide (j ≠ r)) =
      Finset.univ.erase (⟨r, Nat.lt_succ_of_lt hr⟩ : Fin (n + 1)) := by
  ext i
  simp [maskToFinset, List.getD_eq_getElem?_getD, i.isLt, Fin.ext_iff]

private theorem isPPTOn_eraseLastMask {n : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) :
    IsPPTOn encUnary encBits (fun d => pure (eraseLastMask (n d))) := by
  have hcomp : ComputableInPolyTime (fun d => eraseLastMask (n d)) encUnary encBits := by
    unfold eraseLastMask
    polytime
  exact hcomp.isPPTOn

private theorem isPPTOn_randomEraseMask {n : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) :
    IsPPTOn encUnary encBits (fun d => randomEraseMask (n d)) := by
  have hidx : IsPPTOn encUnary encUnary (fun d => ProbComp.sampleDyadicIndex (n d)) :=
    isPPTOn_sampleDyadicIndex hn
  unfold randomEraseMask
  have hlist : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (n p.1 + 1))
      (encProd encUnary encUnary) (encList encUnary) := by polytime
  have hpar : ComputableInPolyTime (fun p : ℕ × ℕ => p.2)
      (encProd encUnary encUnary) encUnary := by polytime
  have hbody : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.2 ≠ q.1))
      (encProd encUnary encUnary) encBool := by polytime
  have hmap : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (n p.1 + 1)).map fun j => decide (j ≠ p.2))
      (encProd encUnary encUnary) encBits :=
    ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.mapWith hbody hpar hlist)
  exact hidx.map_with (f := fun d r => (List.range (n d + 1)).map fun j => decide (j ≠ r)) hmap

private theorem sum_toReal_le_dyadicSize_mul_randomErase {n : ℕ} {α : Type*}
    (ker : List Bool → PMF α) (E : List Bool → Set α) :
    (∑ i₀ : Fin n,
      ((ker ((List.range (n + 1)).map fun j => decide (j ≠ i₀.val))).toOuterMeasure
        (E ((List.range (n + 1)).map fun j => decide (j ≠ i₀.val)))).toReal) ≤
      (dyadicSize n : ℝ) *
        ((((ProbComp.eval (randomEraseMask n)).bind fun mask =>
          (ker mask).map fun o => (mask, o)).toOuterMeasure {p | p.2 ∈ E p.1}).toReal) := by
  have hdyad_pos : (0 : ℝ) < (dyadicSize n : ℝ) := Nat.cast_pos.mpr (by
    have := lt_dyadicSize n
    omega)
  let maskOf (r : ℕ) : List Bool := (List.range (n + 1)).map fun j => decide (j ≠ r)
  have hbind :
      ((ProbComp.eval (randomEraseMask n)).bind fun mask =>
        (ker mask).map fun o => (mask, o)).toOuterMeasure {p | p.2 ∈ E p.1} =
        ((dyadicSize n : ℝ≥0∞)⁻¹) * ∑ r : Fin (dyadicSize n),
          (ker (maskOf r.val)).toOuterMeasure (E (maskOf r.val)) := by
    have hrand : ProbComp.eval (randomEraseMask n) =
        (PMF.uniformOfFintype (Fin (dyadicSize n))).map fun r => maskOf r.val := by
      unfold randomEraseMask
      rw [ProbComp.eval_map, ProbComp.eval_sampleDyadicIndex, PMF.map_comp]
      rfl
    rw [hrand, PMF.bind_map, PMF.toOuterMeasure_bind_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [Function.comp_apply]
    rw [Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hbind, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← mul_assoc, mul_inv_cancel₀ hdyad_pos.ne', one_mul,
    ENNReal.toReal_sum fun _ _ => Probability.PMF.toOuterMeasure_ne_top _ _]
  let emb : Fin n ↪ Fin (dyadicSize n) :=
    ⟨fun i₀ => ⟨i₀.val, lt_trans i₀.isLt (lt_dyadicSize n)⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  let g : Fin (dyadicSize n) → ℝ := fun r =>
    ((ker (maskOf r.val)).toOuterMeasure (E (maskOf r.val))).toReal
  calc ∑ i₀ : Fin n, g (emb i₀)
      = ∑ r ∈ Finset.univ.map emb, g r := (Finset.sum_map Finset.univ emb g).symm
    _ ≤ ∑ r : Fin (dyadicSize n), g r :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg

/-- Uniform strict-PPT stateful pirate induced by a uniform strict-PPT counting-query mechanism `M`
with query compiler `compile` and answer rounding `roundAns` ([Vadhan2016, Theorem 6.5 proof]). -/
@[expose] noncomputable def uniformPirateOfMechanism {CT Q Answer : Type}
    (M : ℕ → List (List Bool) → List Q → ProbComp (List Answer))
    (compile : ℕ → CT → Q) (roundAns : Answer → Bool) :
    ℕ → List (Option (List Bool)) → List CT → ProbComp (List Bool) :=
  fun d view cs =>
    (fun ans => ans.map roundAns) <$>
      M d (datasetOfCoalitionView view) (cs.map (compile d))

private theorem isPPTOn_uniformPirateOfMechanism {CT Q Answer : Type}
    {encCT : CT ↪ List Bool} {encQ : Q ↪ List Bool} {encAns : Answer ↪ List Bool}
    {M : ℕ → List (List Bool) → List Q → ProbComp (List Answer)}
    {compile : ℕ → CT → Q} {roundAns : Answer → Bool}
    (hM_ppt : IsPPTOn (encProd encUnary (encProd (encList encBits) (encList encQ)))
      (encList encAns) (fun x => M x.1 x.2.1 x.2.2))
    (hcomp_poly : ComputableInPolyTime (fun p : ℕ × CT => compile p.1 p.2)
      (encProd encUnary encCT) encQ)
    (hround_poly : ComputableInPolyTime roundAns encAns encBool) :
    IsPPTOn (encStatefulPirateInput encCT) encBits
      (fun x => uniformPirateOfMechanism M compile roundAns x.1 x.2.1 x.2.2) := by
  have hd : ComputableInPolyTime
      (fun x : ℕ × List (Option (List Bool)) × List CT => x.1)
      (encStatefulPirateInput encCT) encUnary := by polytime
  have hds : ComputableInPolyTime
      (fun x : ℕ × List (Option (List Bool)) × List CT => datasetOfCoalitionView x.2.1)
      (encStatefulPirateInput encCT) (encList encBits) :=
    computableInPolyTime_datasetOfCoalitionView.comp (by polytime)
  have hqs : ComputableInPolyTime
      (fun x : ℕ × List (Option (List Bool)) × List CT => x.2.2.map (compile x.1))
      (encStatefulPirateInput encCT) (encList encQ) :=
    ComputableInPolyTime.mapWith hcomp_poly hd (by polytime)
  have hrun : IsPPTOn (encStatefulPirateInput encCT) (encList encAns)
      (fun x => M x.1 (datasetOfCoalitionView x.2.1) (x.2.2.map (compile x.1))) :=
    hM_ppt.preprocess (hd.prod (hds.prod hqs))
  have hpost : ComputableInPolyTime (fun ans : List Answer => ans.map roundAns)
      (encList encAns) encBits :=
    ComputableInPolyTime.listToBits.comp
      (ComputableInPolyTime.mapWith (encP := encBool) (f := fun p : Bool × Answer => roundAns p.2)
        (hround_poly.comp (by polytime)) (ComputableInPolyTime.const false)
        ComputableInPolyTime.id')
  exact hrun.map hpost

/-- Lift a word-level counting-query mechanism `M` into a typed `Fin n → List Bool`,
`Fin k → Q → PMF (Fin k → Option Answer)` mechanism (`none` marks truncated outputs). -/
private noncomputable def finMechanismOfWord {Q Answer : Type}
    (M : List (List Bool) → List Q → ProbComp (List Answer)) (n k : ℕ) :
    (Fin n → List Bool) → (Fin k → Q) → PMF (Fin k → Option Answer) :=
  fun x qs => (ProbComp.eval (M (List.ofFn x) (List.ofFn qs))).map fun ans j => ans[j.val]?

private theorem pirateOfQueryMechanism_finMechanismOfWord {n k : ℕ} {CT Q Answer : Type}
    (M : List (List Bool) → List Q → ProbComp (List Answer))
    (compile : CT → Q) (roundAns : Answer → Bool) (m : Fin (n + 1)) :
    uniformPirateToFin (n := n + 1) (k := k)
      (fun view cs => (fun ans => ans.map roundAns) <$>
        M (datasetOfCoalitionView view) (cs.map compile))
      (Finset.univ.erase m) =
    pirateOfQueryMechanism (finMechanismOfWord M n k) compile
      (fun o => (o.map roundAns).getD false) (equivEraseSlot m) := by
  funext kS cs
  unfold uniformPirateToFin pirateOfQueryMechanism finMechanismOfWord
  dsimp only
  let keysFull : Fin (n + 1) → List Bool := fun i =>
    if hi : i ∈ Finset.univ.erase m then kS ⟨i, hi⟩ else []
  have hview : (List.ofFn fun i : Fin (n + 1) =>
      if hi : i ∈ Finset.univ.erase m then some (kS ⟨i, hi⟩) else none) =
      coalitionView (Finset.univ.erase m) keysFull := by
    apply List.ext_getElem
    · simp [coalitionView]
    · intro i hi1 hi2
      simp only [coalitionView, List.getElem_ofFn, keysFull]
      split_ifs <;> rfl
  have hds : datasetOfCoalitionView (List.ofFn fun i : Fin (n + 1) =>
      if hi : i ∈ Finset.univ.erase m then some (kS ⟨i, hi⟩) else none) =
      List.ofFn fun r : Fin n => kS (equivEraseSlot m r) := by
    rw [hview, datasetOfCoalitionView_coalitionView]
    refine List.ext_getElem (by simp) fun r _ hr2 => ?_
    have hrn : r < n := by simpa [List.length_ofFn] using hr2
    have hmem : (equivEraseSlot m ⟨r, hrn⟩).val ∈ Finset.univ.erase m :=
      (equivEraseSlot m ⟨r, hrn⟩).property
    simp only [List.getElem_ofFn, keysFull, dite_eq_left hmem]
  have hcs : (List.ofFn cs).map compile = List.ofFn fun j : Fin k => compile (cs j) := by
    rw [List.map_ofFn]
    rfl
  rw [hds, hcs, ProbComp.eval_map, PMF.map_comp, PMF.map_comp]
  congr 1
  funext ans j
  simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_map]

private theorem finMechanismOfWord_acc {n k : ℕ} {Q Answer : Type}
    {M : List (List Bool) → List Q → ProbComp (List Answer)}
    {evalQ : Q → List Bool → Bool} {valAns : Answer → ℝ} {β : ℝ}
    (hacc : ∀ (x : Fin n → List Bool) (qs : Fin k → Q),
      ((ProbComp.eval (M (List.ofFn x) (List.ofFn qs))).toOuterMeasure
        {ans | ans.length < k ∨ ∃ j : Fin k, ∀ hj : j.val < ans.length,
          1 / 2 ≤ |valAns (ans[j.val]) -
            countingQueryVec (fun j key => evalQ (qs j) key) x j|}).toReal ≤ β) :
    ∀ (x : Fin n → List Bool) (qs : Fin k → Q),
      ((finMechanismOfWord M n k x qs).toOuterMeasure
        {a | ∃ j : Fin k,
          1 / 2 ≤ |(match a j with | some v => valAns v | none => 2) -
            countingQueryVec (fun j key => evalQ (qs j) key) x j|}).toReal ≤ β := by
  intro x qs
  refine le_trans ?_ (hacc x qs)
  rw [finMechanismOfWord, PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun ans hans => ?_)
  by_contra hgood
  simp only [Set.mem_ofPred_eq, not_or, not_lt, not_exists, not_forall, not_le] at hgood
  obtain ⟨hlen, hall⟩ := hgood
  obtain ⟨j, hjbad⟩ := hans
  have hjlt : j.val < ans.length := lt_of_lt_of_le j.isLt hlen
  obtain ⟨_, hjlt_err⟩ := hall j
  dsimp only [Set.mem_preimage, Set.mem_ofPred_eq] at hjbad
  rw [List.getElem?_eq_getElem hjlt] at hjbad
  linarith

private theorem polynomiallyBounded_of_unaryPolyTime {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) : PolynomiallyBounded f := by
  obtain ⟨bound, hbound, hle⟩ := hf.polyBounded
  exact hbound.mono (Filter.Eventually.of_forall fun d => by
    simpa only [encUnary_apply, List.length_replicate] using hle d)

private theorem polynomiallyBounded_dyadicSize_of_polyTime {n : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) :
    PolynomiallyBounded (fun d => dyadicSize (n d)) := by
  have hn_pb := polynomiallyBounded_of_unaryPolyTime hn
  have h2 : PolynomiallyBounded (fun d => 2 * (n d + 1)) := by fun_prop
  exact h2.mono (Filter.Eventually.of_forall fun d => dyadicSize_le (n d))

/-- Shared asymptotic contradiction step for uniform Theorem 6.5. -/
private theorem false_of_negligible_tradeoff {n : ℕ → ℕ} {ξ₀ ξR : ℕ → ℝ≥0} {β : ℝ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (h0 : Negligible ξ₀) (hR : Negligible ξR) (hβ : β < 9 / 10)
    (hle : ∀ d, 1 - β - (ξ₀ d : ℝ) ≤
      Real.exp 1 * (dyadicSize (n d) : ℝ) * (ξR d : ℝ) + 1 / 10) : False := by
  have hdyad := polynomiallyBounded_dyadicSize_of_polyTime hn
  have hcomb : Negligible fun d =>
      ξ₀ d + (Real.exp 1).toNNReal * ((dyadicSize (n d) : ℝ≥0) * ξR d) :=
    h0.add_fun ((hR.polynomiallyBounded_mul hdyad).const_mul _)
  have htend := Cslib.Crypto.negligible_iff_coe.mp hcomb 0
  obtain ⟨d, hd⟩ := (htend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < 9 / 10 - β))).exists
  dsimp only at hd
  simp only [pow_zero, one_mul, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
    Real.coe_toNNReal _ (Real.exp_pos 1).le] at hd
  have hbd := hle d
  linarith [mul_assoc (Real.exp 1) (dyadicSize (n d) : ℝ) (ξR d : ℝ)]

private theorem sum_erase_le_dyadicSize_mul_randomErase {CT Q Answer BK TK TraceState : Type}
    {n k : ℕ} (tts : TraitorTracingScheme (n + 1) (List Bool) BK TK CT)
    (tr : StatefulTracer (n + 1) k TK CT TraceState)
    (compile : CT → Q) (roundAns : Answer → Bool)
    (M : List (List Bool) → List Q → ProbComp (List Answer))
    (E : Finset (Fin (n + 1)) → Set (StatefulOutcome (n + 1) k (List Bool) BK CT)) :
    let P := fun view cs => (fun ans => ans.map roundAns) <$>
      M (datasetOfCoalitionView view) (cs.map compile)
    (∑ i₀ : Fin n,
      ((tts.statefulExperiment tr (Finset.univ.erase i₀.castSucc)
        (pirateOfQueryMechanism (finMechanismOfWord M n k) compile
          (fun o => (o.map roundAns).getD false) (equivEraseSlot i₀.castSucc))).toOuterMeasure
        (E (Finset.univ.erase i₀.castSucc))).toReal) ≤
      (dyadicSize n : ℝ) *
        ((((ProbComp.eval (randomEraseMask n)).bind fun mask =>
          (tts.statefulExperiment tr (maskToFinset (n + 1) mask)
            (uniformPirateToFin P (maskToFinset (n + 1) mask))).map fun o => (mask, o)
          ).toOuterMeasure {p | p.2 ∈ E (maskToFinset (n + 1) p.1)}).toNNReal : ℝ) := by
  intro P
  have hrand := sum_toReal_le_dyadicSize_mul_randomErase (n := n)
    (fun mask => tts.statefulExperiment tr (maskToFinset (n + 1) mask)
      (uniformPirateToFin P (maskToFinset (n + 1) mask)))
    (fun mask => E (maskToFinset (n + 1) mask))
  have hsum_eq :
      (∑ i₀ : Fin n,
        ((tts.statefulExperiment tr (Finset.univ.erase i₀.castSucc)
          (pirateOfQueryMechanism (finMechanismOfWord M n k) compile
            (fun o => (o.map roundAns).getD false) (equivEraseSlot i₀.castSucc))).toOuterMeasure
          (E (Finset.univ.erase i₀.castSucc))).toReal) =
      ∑ i₀ : Fin n,
        ((tts.statefulExperiment tr
          (maskToFinset (n + 1) ((List.range (n + 1)).map fun j => decide (j ≠ i₀.val)))
          (uniformPirateToFin P (maskToFinset (n + 1)
            ((List.range (n + 1)).map fun j => decide (j ≠ i₀.val))))).toOuterMeasure
          (E (maskToFinset (n + 1)
            ((List.range (n + 1)).map fun j => decide (j ≠ i₀.val))))).toReal := by
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    rw [maskToFinset_randomEraseMask_lt i₀.isLt,
      show (⟨i₀.val, Nat.lt_succ_of_lt i₀.isLt⟩ : Fin (n + 1)) = i₀.castSucc from rfl,
      ← pirateOfQueryMechanism_finMechanismOfWord]
  rw [hsum_eq]
  simpa only [ENNReal.coe_toNNReal_eq_toReal] using hrand

/-- Per-parameter reduction connecting uniform coalition-mask experiments to `traitorTracing_dp_*`
when `U.userCount d = n + 1`. -/
private theorem uniform_dp_step_at {CT Q Answer BK TK TraceState : Type}
    {n k : ℕ} (hn : 1 ≤ n)
    (tts : TraitorTracingScheme (n + 1) (List Bool) BK TK CT) (hcorr : tts.IsCorrect)
    (tr : StatefulTracer (n + 1) k TK CT TraceState)
    {evalQ : Q → List Bool → Bool} {compile : CT → Q}
    (hcomp : ∀ c key, evalQ (compile c) key = tts.dec key c)
    {valAns : Answer → ℝ} {roundAns : Answer → Bool}
    (hround_false : ∀ a, |valAns a| < 1 / 2 → roundAns a = false)
    (hround_true : ∀ a, |valAns a - 1| < 1 / 2 → roundAns a = true)
    (M : List (List Bool) → List Q → ProbComp (List Answer))
    (hM_dp : ∀ qs : Fin k → Q, DifferentiallyPrivate HammingAdjacent
      (fun x : Fin n → List Bool => ProbComp.eval (M (List.ofFn x) (List.ofFn qs)))
      1 (ENNReal.ofReal (1 / (10 * (n : ℝ)))))
    {β : ℝ}
    (hM_acc : ∀ (x : Fin n → List Bool) (qs : Fin k → Q),
      ((ProbComp.eval (M (List.ofFn x) (List.ofFn qs))).toOuterMeasure
        {ans | ans.length < k ∨ ∃ j : Fin k, ∀ hj : j.val < ans.length, 1 / 2 ≤
          |valAns (ans[j.val]) - countingQueryVec (fun j key => evalQ (qs j) key) x j|}).toReal ≤
        β) :
    let P := fun view cs => (fun ans => ans.map roundAns) <$>
      M (datasetOfCoalitionView view) (cs.map compile)
    let ξ₀ := (((ProbComp.eval (pure (eraseLastMask n))).bind fun mask =>
      (tts.statefulExperiment tr (maskToFinset (n + 1) mask)
        (uniformPirateToFin P (maskToFinset (n + 1) mask))).map fun o => (mask, o)
      ).toOuterMeasure
      {p | IsCooperative tts.enc p.2.bk p.2.ciphertexts p.2.answers ∧
        ∀ i ∈ maskToFinset (n + 1) p.1, p.2.accused ≠ some i}).toNNReal
    let ξR_sound := (((ProbComp.eval (randomEraseMask n)).bind fun mask =>
      (tts.statefulExperiment tr (maskToFinset (n + 1) mask)
        (uniformPirateToFin P (maskToFinset (n + 1) mask))).map fun o => (mask, o)
      ).toOuterMeasure
      {p | ∃ i ∉ maskToFinset (n + 1) p.1, p.2.accused = some i}).toNNReal
    let ξR_trace := (((ProbComp.eval (randomEraseMask n)).bind fun mask =>
      (tts.statefulExperiment tr (maskToFinset (n + 1) mask)
        (uniformPirateToFin P (maskToFinset (n + 1) mask))).map fun o => (mask, o)
      ).toOuterMeasure
      {p | IsCooperative tts.enc p.2.bk p.2.ciphertexts p.2.answers ∧
        ∀ i ∈ maskToFinset (n + 1) p.1, p.2.accused ≠ some i}).toNNReal
    (1 - β - (ξ₀ : ℝ) ≤ Real.exp 1 * (dyadicSize n : ℝ) * (ξR_sound : ℝ) + 1 / 10) ∧
    (β = 0 → 1 - (ξ₀ : ℝ) ≤ Real.exp 1 * (dyadicSize n : ℝ) * (ξR_trace : ℝ) + 1 / 10) := by
  intro P ξ₀ ξR_sound ξR_trace
  let valO : Option Answer → ℝ := fun o => match o with | some v => valAns v | none => 2
  let rndO : Option Answer → Bool := fun o => (o.map roundAns).getD false
  have hrf : ∀ o, |valO o| < 1 / 2 → rndO o = false := fun o h => by
    cases o with
    | none =>
      simp only [valO] at h
      norm_num at h
    | some v => exact hround_false v h
  have hrt : ∀ o, |valO o - 1| < 1 / 2 → rndO o = true := fun o h => by
    cases o with
    | none =>
      simp only [valO] at h
      norm_num at h
    | some v => exact hround_true v h
  have hdp_fin : ∀ qs : Fin k → Q, DifferentiallyPrivate HammingAdjacent
      (fun x => finMechanismOfWord M n k x qs) 1 (ENNReal.ofReal (1 / (10 * (n : ℝ)))) :=
    fun qs => (hM_dp qs).map _
  have hacc_fin := finMechanismOfWord_acc hM_acc
  have hmul_cancel : (n : ℝ) * (ENNReal.ofReal (1 / (10 * (n : ℝ)))).toReal = 1 / 10 := by
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [ENNReal.toReal_ofReal (by positivity)]
    field_simp [hnR.ne']
  have h0_eq : (ξ₀ : ℝ) = tts.statefulTraceFailure tr (Finset.univ.erase (Fin.last n))
      (pirateOfQueryMechanism (finMechanismOfWord M n k) compile rndO
        (equivEraseSlot (Fin.last n))) := by
    dsimp only [ξ₀]
    rw [ENNReal.coe_toNNReal_eq_toReal, ProbComp.eval_pure, PMF.pure_bind,
      PMF.toOuterMeasure_map_apply, maskToFinset_eraseLastMask,
      ← pirateOfQueryMechanism_finMechanismOfWord]
    simp only [TraitorTracingScheme.statefulTraceFailure, Set.preimage_ofPred_eq,
      maskToFinset_eraseLastMask]
    rfl
  constructor
  · have htr := traitorTracing_dp_tradeoff_strong_sum hn hcorr tr hcomp hrf hrt hdp_fin
      ENNReal.ofReal_ne_top hacc_fin
    have hrand := sum_erase_le_dyadicSize_mul_randomErase tts tr compile roundAns M
      (fun S => {o | ∃ i ∉ S, o.accused = some i})
    dsimp only at htr hrand
    rw [hmul_cancel] at htr
    rw [h0_eq, mul_assoc]
    exact htr.trans (add_le_add (mul_le_mul_of_nonneg_left hrand (Real.exp_pos 1).le) le_rfl)
  · rintro rfl
    have htr := traitorTracing_dp_tradeoff_sum hn hcorr tr hcomp hrf hrt hdp_fin
      ENNReal.ofReal_ne_top hacc_fin
    have hrand := sum_erase_le_dyadicSize_mul_randomErase tts tr compile roundAns M
      (fun S => {o | IsCooperative tts.enc o.bk o.ciphertexts o.answers ∧
        ∀ i ∈ S, o.accused ≠ some i})
    dsimp only at htr hrand
    simp only [sub_zero, mul_zero, zero_add] at htr
    rw [hmul_cancel] at htr
    rw [h0_eq, mul_assoc]
    exact htr.trans (add_le_add (mul_le_mul_of_nonneg_left hrand (Real.exp_pos 1).le) le_rfl)

/-- **Uniform strict-PPT Theorem 6.5 (strong stateful security ⇒ no PPT `(1, 1/(10 n))`-DP
mechanism for `k(d)` counting queries at any constant failure probability `β < 9 / 10`)**
([Vadhan2016, §6.1, Theorem 6.5, p. 53]). -/
theorem not_isPPT_dp_countingQueries_of_uniformStronglyStatefulSecure
    {CT Q Answer : Type} {encCT : CT ↪ List Bool} {encQ : Q ↪ List Bool}
    {encAns : Answer ↪ List Bool}
    {U : UniformStatefulTraitorTracing CT encCT}
    (hU : U.IsStronglyStatefulSecure)
    {n : ℕ → ℕ} (hn_poly : ComputableInPolyTime n encUnary encUnary) (hn_pos : ∀ d, 1 ≤ n d)
    (husers : ∀ d, U.userCount d = n d + 1)
    {evalQ : ℕ → Q → List Bool → Bool} {compile : ℕ → CT → Q}
    (hcomp_poly : ComputableInPolyTime (fun p : ℕ × CT => compile p.1 p.2)
      (encProd encUnary encCT) encQ)
    (hcomp : ∀ d c key, evalQ d (compile d c) key = (U.scheme d).dec key c)
    {valAns : Answer → ℝ} {roundAns : Answer → Bool}
    (hround_poly : ComputableInPolyTime roundAns encAns encBool)
    (hround_false : ∀ a, |valAns a| < 1 / 2 → roundAns a = false)
    (hround_true : ∀ a, |valAns a - 1| < 1 / 2 → roundAns a = true)
    {β : ℝ} (hβ : β < 9 / 10) :
    ¬ ∃ M : ℕ → List (List Bool) → List Q → ProbComp (List Answer),
      IsPPTOn (encProd encUnary (encProd (encList encBits) (encList encQ)))
        (encList encAns) (fun x => M x.1 x.2.1 x.2.2) ∧
      (∀ d (qs : Fin (U.queryCount d) → Q),
        DifferentiallyPrivate HammingAdjacent
          (fun x : Fin (n d) → List Bool => ProbComp.eval (M d (List.ofFn x) (List.ofFn qs)))
          1 (ENNReal.ofReal (1 / (10 * (n d : ℝ))))) ∧
      (∀ d (x : Fin (n d) → List Bool) (qs : Fin (U.queryCount d) → Q),
        ((ProbComp.eval (M d (List.ofFn x) (List.ofFn qs))).toOuterMeasure
          {ans | ans.length < U.queryCount d ∨ ∃ j : Fin (U.queryCount d),
            ∀ hj : j.val < ans.length, 1 / 2 ≤
              |valAns (ans[j.val]) -
                countingQueryVec (fun j key => evalQ d (qs j) key) x j|}).toReal ≤ β) := by
  rintro ⟨M, hM_ppt, hM_dp, hM_acc⟩
  let P := uniformPirateOfMechanism M compile roundAns
  have hP_ppt := isPPTOn_uniformPirateOfMechanism hM_ppt hcomp_poly hround_poly
  refine false_of_negligible_tradeoff hn_poly
    (hU.isStatefulSecure (fun d => pure (eraseLastMask (n d))) (isPPTOn_eraseLastMask hn_poly) P
      hP_ppt)
    (hU.soundness (fun d => randomEraseMask (n d)) (isPPTOn_randomEraseMask hn_poly) P hP_ppt)
    hβ fun d => ?_
  have hstep : ∀ (u : ℕ) (hu : u = n d + 1)
      (tts : TraitorTracingScheme u (List Bool) (U.BK d) (U.TK d) CT) (hcorr : tts.IsCorrect)
      (tr : StatefulTracer u (U.queryCount d) (U.TK d) CT (U.TraceState d))
      (hcd : ∀ c key, evalQ d (compile d c) key = tts.dec key c),
      1 - β - ((((ProbComp.eval (pure (eraseLastMask (n d)))).bind fun mask =>
        (tts.statefulExperiment tr (maskToFinset u mask)
          (uniformPirateToFin (P d) (maskToFinset u mask))).map fun o => (mask, o)
        ).toOuterMeasure
        {p | IsCooperative tts.enc p.2.bk p.2.ciphertexts p.2.answers ∧
          ∀ i ∈ maskToFinset u p.1, p.2.accused ≠ some i}).toNNReal : ℝ) ≤
      Real.exp 1 * (dyadicSize (n d) : ℝ) *
        ((((ProbComp.eval (randomEraseMask (n d))).bind fun mask =>
          (tts.statefulExperiment tr (maskToFinset u mask)
            (uniformPirateToFin (P d) (maskToFinset u mask))).map fun o => (mask, o)
          ).toOuterMeasure
          {p | ∃ i ∉ maskToFinset u p.1, p.2.accused = some i}).toNNReal : ℝ) + 1 / 10 := by
    rintro _ rfl tts hcorr tr hcd
    exact (uniform_dp_step_at (hn_pos d) tts hcorr tr hcd hround_false hround_true (M d)
      (hM_dp d) (hM_acc d)).1
  exact hstep (U.userCount d) (husers d) (U.scheme d) (U.correct d) (U.tracer d) (hcomp d)

/-- **Uniform strict-PPT Theorem 6.5 (Definition 6.3 stateful security ⇒ no PPT `(1, 1/(10 n))`-DP
mechanism answering `k(d)` counting queries within `< 1 / 2` with probability `1`)**
([Vadhan2016, §6.1, Theorem 6.5, p. 53]). -/
theorem not_isPPT_dp_countingQueries_of_uniformStatefulSecure
    {CT Q Answer : Type} {encCT : CT ↪ List Bool} {encQ : Q ↪ List Bool}
    {encAns : Answer ↪ List Bool}
    {U : UniformStatefulTraitorTracing CT encCT}
    (hU : U.IsStatefulSecure)
    {n : ℕ → ℕ} (hn_poly : ComputableInPolyTime n encUnary encUnary) (hn_pos : ∀ d, 1 ≤ n d)
    (husers : ∀ d, U.userCount d = n d + 1)
    {evalQ : ℕ → Q → List Bool → Bool} {compile : ℕ → CT → Q}
    (hcomp_poly : ComputableInPolyTime (fun p : ℕ × CT => compile p.1 p.2)
      (encProd encUnary encCT) encQ)
    (hcomp : ∀ d c key, evalQ d (compile d c) key = (U.scheme d).dec key c)
    {valAns : Answer → ℝ} {roundAns : Answer → Bool}
    (hround_poly : ComputableInPolyTime roundAns encAns encBool)
    (hround_false : ∀ a, |valAns a| < 1 / 2 → roundAns a = false)
    (hround_true : ∀ a, |valAns a - 1| < 1 / 2 → roundAns a = true) :
    ¬ ∃ M : ℕ → List (List Bool) → List Q → ProbComp (List Answer),
      IsPPTOn (encProd encUnary (encProd (encList encBits) (encList encQ)))
        (encList encAns) (fun x => M x.1 x.2.1 x.2.2) ∧
      (∀ d (qs : Fin (U.queryCount d) → Q),
        DifferentiallyPrivate HammingAdjacent
          (fun x : Fin (n d) → List Bool => ProbComp.eval (M d (List.ofFn x) (List.ofFn qs)))
          1 (ENNReal.ofReal (1 / (10 * (n d : ℝ))))) ∧
      (∀ d (x : Fin (n d) → List Bool) (qs : Fin (U.queryCount d) → Q),
        ((ProbComp.eval (M d (List.ofFn x) (List.ofFn qs))).toOuterMeasure
          {ans | ans.length < U.queryCount d ∨ ∃ j : Fin (U.queryCount d),
            ∀ hj : j.val < ans.length, 1 / 2 ≤
              |valAns (ans[j.val]) -
                countingQueryVec (fun j key => evalQ d (qs j) key) x j|}).toReal ≤ 0) := by
  rintro ⟨M, hM_ppt, hM_dp, hM_acc⟩
  let P := uniformPirateOfMechanism M compile roundAns
  have hP_ppt := isPPTOn_uniformPirateOfMechanism hM_ppt hcomp_poly hround_poly
  refine false_of_negligible_tradeoff hn_poly
    (hU (fun d => pure (eraseLastMask (n d))) (isPPTOn_eraseLastMask hn_poly) P hP_ppt)
    (hU (fun d => randomEraseMask (n d)) (isPPTOn_randomEraseMask hn_poly) P hP_ppt)
    (by norm_num : (0 : ℝ) < 9 / 10) fun d => ?_
  have hstep : ∀ (u : ℕ) (hu : u = n d + 1)
      (tts : TraitorTracingScheme u (List Bool) (U.BK d) (U.TK d) CT) (hcorr : tts.IsCorrect)
      (tr : StatefulTracer u (U.queryCount d) (U.TK d) CT (U.TraceState d))
      (hcd : ∀ c key, evalQ d (compile d c) key = tts.dec key c),
      1 - 0 - ((((ProbComp.eval (pure (eraseLastMask (n d)))).bind fun mask =>
        (tts.statefulExperiment tr (maskToFinset u mask)
          (uniformPirateToFin (P d) (maskToFinset u mask))).map fun o => (mask, o)
        ).toOuterMeasure
        {p | IsCooperative tts.enc p.2.bk p.2.ciphertexts p.2.answers ∧
          ∀ i ∈ maskToFinset u p.1, p.2.accused ≠ some i}).toNNReal : ℝ) ≤
      Real.exp 1 * (dyadicSize (n d) : ℝ) *
        ((((ProbComp.eval (randomEraseMask (n d))).bind fun mask =>
          (tts.statefulExperiment tr (maskToFinset u mask)
            (uniformPirateToFin (P d) (maskToFinset u mask))).map fun o => (mask, o)
          ).toOuterMeasure
          {p | IsCooperative tts.enc p.2.bk p.2.ciphertexts p.2.answers ∧
            ∀ i ∈ maskToFinset u p.1, p.2.accused ≠ some i}).toNNReal : ℝ) + 1 / 10 := by
    rintro _ rfl tts hcorr tr hcd
    rw [sub_zero]
    exact (uniform_dp_step_at (hn_pos d) tts hcorr tr hcd hround_false hround_true (M d)
      (hM_dp d) (hM_acc d)).2 rfl
  exact hstep (U.userCount d) (husers d) (U.scheme d) (U.correct d) (U.tracer d) (hcomp d)

end UniformTheorem65

/-! ### 4. Chor–Fiat–Naor + Boneh–Shaw Traitor Tracing from PRFs / OWFs (Theorem 6.4) -/

section Theorem64Construction

/-- Polynomial-time Boneh–Shaw block length `b(d) = 2 · n(d)² · (⌊log₂(d + 2)⌋ + 1)²`,
yielding tracing query complexity `k(d) = (n(d) + 1) · b(d) = Õ(n(d)³ · (log d)²)` and negligible
false-accusation probability `n(d) · exp (-(⌊log₂(d + 2)⌋ + 1)²)`. -/
@[expose] def cfnBlockLen (n : ℕ → ℕ) (d : ℕ) : ℕ :=
  2 * (n d) ^ 2 * (Nat.log 2 (d + 2) + 1) ^ 2

/-- Tracing query complexity `k(d) = (n(d) + 1) · cfnBlockLen n d` of the Boneh–Shaw
instantiation of [Vadhan2016, Theorem 6.4]. -/
@[expose] def cfnQueryCount (n : ℕ → ℕ) (d : ℕ) : ℕ :=
  (n d + 1) * cfnBlockLen n d

/-- Fixed bit-width `⌊log₂(n + 1)⌋ + 1` used to prefix each user key with its user index `i < n`.
-/
@[expose] def cfnIdxWidth (n : ℕ) : ℕ :=
  Nat.log 2 (n + 1) + 1

/-- Encode user `i`'s key as the fixed-width little-endian index `lowBits (cfnIdxWidth n) i`
followed by its `d`-bit PRF secret key `sk` (total length `cfnIdxWidth n + d`). -/
@[expose] def encodeUserKey (n i : ℕ) (sk : List Bool) : List Bool :=
  BitString.lowBits (cfnIdxWidth n) i ++ sk

/-- Length of an encoded user key is `cfnIdxWidth n + sk.length` (uniform across all `i`). -/
theorem length_encodeUserKey (n i : ℕ) (sk : List Bool) :
    (encodeUserKey n i sk).length = cfnIdxWidth n + sk.length := by
  simp [encodeUserKey, BitString.length_lowBits]

/-- Single-bit private-key encryption from a length-preserving PRF `family`: sample `r ← {0, 1}^d`
and output `r ++ [(family sk r).headD false ^^ m]`. -/
@[expose] noncomputable def prfBitEnc (family : List Bool → List Bool → List Bool)
    (d : ℕ) (sk : List Bool) (m : Bool) : ProbComp (List Bool) :=
  (fun r => r ++ [((family sk r).headD false) ^^ m]) <$> BitString.sampleList d

/-- Single-bit private-key decryption corresponding to `prfBitEnc`. -/
@[expose] def prfBitDec (family : List Bool → List Bool → List Bool)
    (d : ℕ) (sk c : List Bool) : Bool :=
  ((family sk (c.take d)).headD false) ^^ (c.drop d).headD false

/-- Perfect decryption correctness of `prfBitEnc` / `prfBitDec`. -/
theorem prfBitDec_prfBitEnc (family : List Bool → List Bool → List Bool)
    (d : ℕ) (sk : List Bool) (m : Bool) {c : List Bool}
    (hc : c ∈ (ProbComp.eval (prfBitEnc family d sk m)).support) :
    prfBitDec family d sk c = m := by
  unfold prfBitEnc at hc
  rw [ProbComp.eval_map, BitString.eval_sampleList] at hc
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
  have hlen : r.length = d := BitString.length_of_mem_support_uniformList hr
  simp [prfBitDec, List.take_left' hlen, List.drop_left' hlen]

/-- Broadcast decryption algorithm of the Chor–Fiat–Naor construction ([Vadhan2016, Theorem 6.4,
p. 53]): extract user index `i` and PRF key `sk` from `key`, then decrypt component `i` of `ct`. -/
@[expose] def cfnDec (family : List Bool → List Bool → List Bool)
    (d n : ℕ) (key : List Bool) (ct : List (List Bool)) : Bool :=
  let w := cfnIdxWidth n
  prfBitDec family d (key.drop w) (ct.getD (BitString.lsbValue (key.take w)) [])

/-- Polynomial-time computability of `cfnBlockLen n`. -/
private theorem computableInPolyTime_cfnBlockLen {n : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) :
    ComputableInPolyTime (cfnBlockLen n) encUnary encUnary := by
  have hlog : ComputableInPolyTime (fun d => Nat.log 2 (d + 2) + 1) encUnary encUnary :=
    (ComputableInPolyTime.unary_log_two.comp (by polytime)).unary_add' (.const 1)
  unfold cfnBlockLen
  polytime

/-- Polynomial-time computability of `cfnQueryCount n`. -/
private theorem computableInPolyTime_cfnQueryCount {n : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) :
    ComputableInPolyTime (cfnQueryCount n) encUnary encUnary := by
  have hb := computableInPolyTime_cfnBlockLen hn
  unfold cfnQueryCount
  polytime

/-- `cfnBlockLen n d ≥ 1` whenever `1 ≤ n d`. -/
theorem one_le_cfnBlockLen {n : ℕ → ℕ} {d : ℕ} (hn : 1 ≤ n d) : 1 ≤ cfnBlockLen n d := by
  unfold cfnBlockLen
  have h1 : 1 ≤ (n d) ^ 2 := Nat.one_le_pow 2 (n d) hn
  have h2 : 1 ≤ (Nat.log 2 (d + 2) + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
  nlinarith

/-- Uniform polynomial-time computability of `cfnDec` on `(1^d, key, ct)`. -/
theorem computableInPolyTime_cfnDec {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    {n : ℕ → ℕ} (hn : ComputableInPolyTime n encUnary encUnary) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List (List Bool) => cfnDec family x.1 (n x.1) x.2.1 x.2.2)
      (encProd encUnary (encProd encBits (encList encBits))) encBool := by
  have hw : ComputableInPolyTime
      (fun x : ℕ × List Bool × List (List Bool) => cfnIdxWidth (n x.1))
      (encProd encUnary (encProd encBits (encList encBits))) encUnary :=
    (ComputableInPolyTime.unary_log_two.comp (by polytime)).unary_add' (.const 1)
  have hidx_bin : ComputableInPolyTime
      (fun x : ℕ × List Bool × List (List Bool) =>
        BitString.lsbValue (x.2.1.take (cfnIdxWidth (n x.1))))
      (encProd encUnary (encProd encBits (encList encBits))) encNat := by
    have htake : ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) => x.2.1.take (cfnIdxWidth (n x.1)))
        (encProd encUnary (encProd encBits (encList encBits))) encBits := by polytime
    exact ComputableInPolyTime.bitsLsbValue htake
  have hct_get : ComputableInPolyTime
      (fun x : ℕ × List Bool × List (List Bool) =>
        x.2.2.getD (BitString.lsbValue (x.2.1.take (cfnIdxWidth (n x.1)))) [])
      (encProd encUnary (encProd encBits (encList encBits))) encBits := by
    have hlen : ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) => x.2.2.length)
        (encProd encUnary (encProd encBits (encList encBits))) encUnary := by polytime
    have hlen_bin : ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) => x.2.2.length)
        (encProd encUnary (encProd encBits (encList encBits))) encNat :=
      ComputableInPolyTime.unary_to_binary.comp hlen
    have hmin_bin : ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) =>
          min (BitString.lsbValue (x.2.1.take (cfnIdxWidth (n x.1)))) x.2.2.length)
        (encProd encUnary (encProd encBits (encList encBits))) encNat :=
      ((ComputableInPolyTime.binary_le' hidx_bin hlen_bin).ite hidx_bin hlen_bin).of_enc_eq
        fun x => by simp only [min_def, decide_eq_true_eq]
    have hmin_un : ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) =>
          min (BitString.lsbValue (x.2.1.take (cfnIdxWidth (n x.1)))) x.2.2.length)
        (encProd encUnary (encProd encBits (encList encBits))) encUnary :=
      ComputableInPolyTime.binary_to_unary_bounded hmin_bin hlen (fun _ => Nat.min_le_right _ _)
    have heq : (fun x : ℕ × List Bool × List (List Bool) =>
          x.2.2.getD (BitString.lsbValue (x.2.1.take (cfnIdxWidth (n x.1)))) []) =
        fun x => (x.2.2[min (BitString.lsbValue (x.2.1.take (cfnIdxWidth (n x.1))))
          x.2.2.length]?).getD [] := by
      funext x
      rw [List.getD_eq_getElem?_getD]
      by_cases h : BitString.lsbValue (x.2.1.take (cfnIdxWidth (n x.1))) < x.2.2.length
      · rw [Nat.min_eq_left h.le]
      · rw [Nat.min_eq_right (not_lt.mp h), List.getElem?_eq_none (not_lt.mp h),
          List.getElem?_eq_none le_rfl]
    rw [heq]
    polytime
  unfold cfnDec prfBitDec
  polytime

/-- Core Chor–Fiat–Naor traitor-tracing scheme `(Gen, Enc, Dec)` instantiated with a PRF `family`
([Vadhan2016, Theorem 6.4, pp. 52–53]). -/
@[expose] noncomputable def cfnScheme (family : List Bool → List Bool → List Bool) (d n : ℕ) :
    TraitorTracingScheme n (List Bool) (Fin n → List Bool) (Fin n → List Bool)
      (List (List Bool)) where
  gen := (PMF.uniformOfFintype (Fin n → BitString d)).map fun sks =>
    (fun i => encodeUserKey n i.val (List.ofFn (sks i)),
      fun i => List.ofFn (sks i), fun i => List.ofFn (sks i))
  enc bk m :=
    (PMF.uniformOfFintype (Fin n → BitString d)).map fun rs =>
      List.ofFn fun i =>
        List.ofFn (rs i) ++ [((family (bk i) (List.ofFn (rs i))).headD false) ^^ m]
  dec := cfnDec family d n

/-- Perfect decryption correctness of `cfnScheme` ([Vadhan2016, Definition 6.1 & Theorem 6.4]). -/
theorem cfnScheme_isCorrect (family : List Bool → List Bool → List Bool) (d n : ℕ) :
    (cfnScheme family d n).IsCorrect := by
  intro keys bk tk hgen i m ct hct
  simp only [cfnScheme, PMF.mem_support_map_iff] at hgen hct
  obtain ⟨sks, _, hEq⟩ := hgen
  obtain ⟨rfl, rfl, rfl⟩ : keys = (fun u => encodeUserKey n u.val (List.ofFn (sks u))) ∧
      bk = (fun u => List.ofFn (sks u)) ∧ tk = (fun u => List.ofFn (sks u)) := by
    simpa [Prod.ext_iff] using hEq.symm
  obtain ⟨rs, _, rfl⟩ := hct
  have hilt : i.val < 2 ^ cfnIdxWidth n :=
    lt_trans (Nat.lt_succ_of_lt i.isLt) (Nat.lt_pow_succ_log_self (by norm_num) (n + 1))
  have hlen : (BitString.lowBits (cfnIdxWidth n) i.val).length = cfnIdxWidth n :=
    BitString.length_lowBits _ _
  have hrlen : (List.ofFn (rs i)).length = d := List.length_ofFn
  simp only [cfnScheme, cfnDec, prfBitDec, encodeUserKey, List.take_left' hlen,
    List.drop_left' hlen, BitString.lsbValue_lowBits hilt, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some, List.take_left' hrlen,
    List.drop_left' hrlen, List.headD_cons, Fin.eta]
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

/-- Entry `(i, j)` of the permuted Boneh–Shaw codebook specified by permutation list `perm`:
`decide (i < (perm.getD j 0) / b)`. -/
@[expose] def cfnCodebookBit (b : ℕ) (perm : List ℕ) (i j : ℕ) : Bool :=
  decide (i < (perm.getD j 0) / b)

private theorem finProdFinEquiv_symm_fst_val {a b : ℕ} (x : Fin (a * b)) :
    (finProdFinEquiv.symm x).fst.val = x.val / b := rfl

private theorem cfnCodebookBit_permOfEquiv {n b : ℕ}
    (π : Equiv.Perm (Fin ((n + 1) * b))) (i : Fin n) (j : Fin ((n + 1) * b)) :
    cfnCodebookBit b (permOfEquiv π) i.val j.val =
      permuteCodebookCols (bonehShawBaseMatrix n b) π.symm i j := by
  simp only [cfnCodebookBit, permOfEquiv, List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt,
    ↓reduceDIte, Option.getD_some, permuteCodebookCols, Equiv.symm_symm, bonehShawBaseMatrix,
    finProdFinEquiv_symm_fst_val, Fin.eta]
  rfl

/-- Pure-`ℕ` count of `true` entries of codeword `w` in block `k` under permutation list `perm`. -/
@[expose] def bonehShawBlockCountList (n b : ℕ) (perm : List ℕ) (k : ℕ) (w : List Bool) : ℕ :=
  ((List.range ((n + 1) * b)).filter fun j =>
    decide ((perm.getD j 0) / b = k) && w.getD j false).length

/-- Computable pure-`ℕ` Boneh–Shaw tracing algorithm returning the first `i < n` with
`b + n * count(i) ≤ n * count(i + 1)` (equivalent to `bonehShawTrace` for `1 ≤ b`). -/
@[expose] def bonehShawTraceNat (n b : ℕ) (perm : List ℕ) (w : List Bool) : Option ℕ :=
  (List.range n).find? fun i =>
    decide (b + n * bonehShawBlockCountList n b perm i w ≤
      n * bonehShawBlockCountList n b perm (i + 1) w)

/-- Typed `Option (Fin n)` wrapper around `bonehShawTraceNat`. -/
@[expose] def bonehShawTraceFin (n b : ℕ) (perm : List ℕ) (w : Fin ((n + 1) * b) → Bool) :
    Option (Fin n) :=
  (List.finRange n).find? fun i =>
    decide (b + n * bonehShawBlockCountList n b perm i.val (List.ofFn w) ≤
      n * bonehShawBlockCountList n b perm (i.val + 1) (List.ofFn w))

private theorem mem_bonehShawBlock_permSymm {n b : ℕ}
    (π : Equiv.Perm (Fin ((n + 1) * b))) (k : Fin (n + 1)) (j : Fin ((n + 1) * b)) :
    j ∈ bonehShawBlock (permuteCodebookCols (bonehShawBaseMatrix n b) π.symm) k ↔
      (π j).val / b = k.val := by
  have hsub : (Finset.univ.filter fun u : Fin n =>
        permuteCodebookCols (bonehShawBaseMatrix n b) π.symm u j = true) =
      Finset.univ.filter fun u : Fin n => u.val < (π j).val / b := by
    ext u
    simp [permuteCodebookCols, bonehShawBaseMatrix]
  rw [bonehShawBlock, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, hsub]
  have hlt_k : (π j).val / b ≤ n := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).mpr (π j).isLt)
  have hcard : (Finset.univ.filter fun u : Fin n => u.val < (π j).val / b).card =
      (π j).val / b := by
    refine (Finset.card_bij (fun u _ => u.val)
      (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hlt_k⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
      (Finset.card_range _)
  rw [hcard]

private theorem bonehShawBlockCountList_permOfEquiv {n b : ℕ}
    (π : Equiv.Perm (Fin ((n + 1) * b))) (k : Fin (n + 1)) (w : Fin ((n + 1) * b) → Bool) :
    (bonehShawBlockCountList n b (permOfEquiv π) k.val (List.ofFn w) : ℝ) =
      ∑ j ∈ bonehShawBlock (permuteCodebookCols (bonehShawBaseMatrix n b) π.symm) k,
        ((w j).toNat : ℝ) := by
  let C := permuteCodebookCols (bonehShawBaseMatrix n b) π.symm
  have hsum_card : (∑ j ∈ bonehShawBlock C k, ((w j).toNat : ℝ)) =
      ((bonehShawBlock C k |>.filter fun j => w j = true).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases w j <;> simp
  rw [hsum_card]
  congr 1
  unfold bonehShawBlockCountList
  have hlist : ((List.range ((n + 1) * b)).filter fun j =>
      decide ((permOfEquiv π).getD j 0 / b = k.val) && (List.ofFn w).getD j false).length =
      (Finset.univ.filter fun j : Fin ((n + 1) * b) =>
        (π j).val / b = k.val ∧ w j = true).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    refine Finset.card_bij (fun j hj => ⟨j, by
        exact List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hj)).1⟩)
      (fun j hj => by
        obtain ⟨hr, hcond⟩ := List.mem_filter.mp (List.mem_toFinset.mp hj)
        have hlt := List.mem_range.mp hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, permOfEquiv, List.getD_eq_getElem?_getD,
          List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some] at hcond
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩)
      (fun _ _ _ _ h => Fin.mk.inj h)
      (fun j hj => by
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hj
        refine ⟨j.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt, ?_⟩),
          Fin.eta j _⟩
        simp [permOfEquiv, List.getD_eq_getElem?_getD, j.isLt, h1, h2])
  rw [hlist]
  congr 1
  ext j
  simp [C, mem_bonehShawBlock_permSymm π k j]

private theorem bonehShawBlock_card_permSymm {n b : ℕ}
    (π : Equiv.Perm (Fin ((n + 1) * b))) (k : Fin (n + 1)) :
    (bonehShawBlock (permuteCodebookCols (bonehShawBaseMatrix n b) π.symm) k).card = b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [bonehShawBlock]
  · refine (Finset.card_bij (fun j _ => (finProdFinEquiv.symm (π j)).snd)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h => by
        have h1 : (finProdFinEquiv.symm (π j₁)).fst = k :=
          Fin.ext ((mem_bonehShawBlock_permSymm π k j₁).mp hj₁)
        have h2 : (finProdFinEquiv.symm (π j₂)).fst = k :=
          Fin.ext ((mem_bonehShawBlock_permSymm π k j₂).mp hj₂)
        exact π.injective (finProdFinEquiv.symm.injective (Prod.ext (h1.trans h2.symm) h)))
      (fun t _ => ⟨π.symm (finProdFinEquiv (k, t)),
        (mem_bonehShawBlock_permSymm π k _).mpr (by
          rw [Equiv.apply_symm_apply]
          have hval : (finProdFinEquiv (k, t)).val = k.val * b + t.val := by
            simp only [finProdFinEquiv, Equiv.coe_fn_mk]
            ring
          rw [hval, Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt t.isLt, add_zero]),
        by simp⟩)).trans (by simp)

/-- Agreement of the computable pure-`ℕ` tracer `bonehShawTraceFin` with `bonehShawTrace` for
every permutation `π` and `1 ≤ b`. -/
private theorem bonehShawTraceFin_permOfEquiv {n b : ℕ} (hb : 1 ≤ b)
    (π : Equiv.Perm (Fin ((n + 1) * b))) (w : Fin ((n + 1) * b) → Bool) :
    bonehShawTraceFin n b (permOfEquiv π) w =
      bonehShawTrace n b (permuteCodebookCols (bonehShawBaseMatrix n b) π.symm) w := by
  have hiff (i : Fin n) :
      b + n * bonehShawBlockCountList n b (permOfEquiv π) i.val (List.ofFn w) ≤
        n * bonehShawBlockCountList n b (permOfEquiv π) (i.val + 1) (List.ofFn w) ↔
      1 / (n : ℝ) ≤
        bonehShawBlockAvg (permuteCodebookCols (bonehShawBaseMatrix n b) π.symm) i.succ w -
          bonehShawBlockAvg (permuteCodebookCols (bonehShawBaseMatrix n b) π.symm)
            i.castSucc w := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    rw [bonehShawBlockAvg, bonehShawBlockAvg, bonehShawBlock_card_permSymm,
      bonehShawBlock_card_permSymm,
      ← bonehShawBlockCountList_permOfEquiv π i.succ w,
      ← bonehShawBlockCountList_permOfEquiv π i.castSucc w,
      ← sub_div, le_div_iff₀ hb_pos]
    rw [← mul_le_mul_iff_right₀ hn_pos,
      show (n : ℝ) * (1 / (n : ℝ) * (b : ℝ)) = (b : ℝ) by field_simp [hn_pos.ne'],
      mul_sub, Fin.val_succ, Fin.val_castSucc]
    constructor
    · intro h
      have hR : (b : ℝ) + (n : ℝ) *
          (bonehShawBlockCountList n b (permOfEquiv π) i.val (List.ofFn w) : ℝ) ≤
          (n : ℝ) *
            (bonehShawBlockCountList n b (permOfEquiv π) (i.val + 1) (List.ofFn w) : ℝ) := by
        exact_mod_cast h
      linarith
    · intro h
      have hR :
          ((b + n * bonehShawBlockCountList n b (permOfEquiv π) i.val (List.ofFn w) : ℕ) : ℝ) ≤
          ((n * bonehShawBlockCountList n b (permOfEquiv π) (i.val + 1) (List.ofFn w) : ℕ) :
            ℝ) := by
        push_cast
        linarith
      exact_mod_cast hR
  cases hfin : bonehShawTraceFin n b (permOfEquiv π) w with
  | none =>
    symm
    rw [bonehShawTrace_eq_none_iff]
    intro i
    have hnot : ¬ (b + n * bonehShawBlockCountList n b (permOfEquiv π) i.val (List.ofFn w) ≤
        n * bonehShawBlockCountList n b (permOfEquiv π) (i.val + 1) (List.ofFn w)) := by
      rw [bonehShawTraceFin, List.find?_eq_none] at hfin
      simpa [List.mem_finRange] using hfin i (List.mem_finRange i)
    exact lt_of_not_ge (fun hle => hnot ((hiff i).mpr hle))
  | some i =>
    symm
    rw [bonehShawTrace_eq_some_iff]
    rw [bonehShawTraceFin, List.find?_eq_some_iff_getElem] at hfin
    obtain ⟨hi, idx, hidx, hget, hbef⟩ := hfin
    have hidx_eq : idx = i.val := by
      have := congrArg Fin.val hget
      simpa only [List.getElem_finRange, Fin.val_cast, Fin.val_mk] using this
    refine ⟨(hiff i).mp (by simpa only [decide_eq_true_eq] using hi), fun j hj => ?_⟩
    have hnb := hbef j.val (hidx_eq ▸ hj)
    simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, Bool.not_eq_true',
      decide_eq_false_iff_not] at hnb
    exact lt_of_not_ge (fun hle => hnb ((hiff j).mpr hle))

private theorem bonehShawTraceNat_eq_map_fin {n b : ℕ} (perm : List ℕ)
    (w : Fin ((n + 1) * b) → Bool) :
    bonehShawTraceNat n b perm (List.ofFn w) =
      (bonehShawTraceFin n b perm w).map Fin.val := by
  unfold bonehShawTraceNat bonehShawTraceFin
  have hrange : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  rw [hrange, List.find?_map]
  rfl

/-- Boneh–Shaw stateful tracer for `cfnScheme` ([Vadhan2016, Theorem 6.4, p. 53]): samples a
near-uniform column permutation via `samplePermList ((n + 1) * b) d` (falling back to the identity
list `List.range ((n + 1) * b)` on `none`), encrypts the permuted Boneh–Shaw codebook, and runs
`bonehShawTraceFin`. -/
noncomputable def cfnTracer (family : List Bool → List Bool → List Bool) (d n b : ℕ) :
    StatefulTracer n ((n + 1) * b) (Fin n → List Bool) (List (List Bool)) (List ℕ) where
  traceQuery tk :=
    (ProbComp.eval (Protocols.McEliece.samplePermList ((n + 1) * b) d)).bind fun permOpt =>
      let perm := permOpt.getD (List.range ((n + 1) * b))
      (PMF.uniformOfFintype (Fin ((n + 1) * b) → Fin n → BitString d)).map fun rs =>
        (perm, fun j => List.ofFn fun i =>
          List.ofFn (rs j i) ++
            [((family (tk i) (List.ofFn (rs j i))).headD false) ^^
              cfnCodebookBit b perm i.val j.val])
  traceFinish perm w := PMF.pure (bonehShawTraceFin n b perm w)

/-- **Deterministic completeness of Boneh–Shaw tracing for cooperative pirates**: if `1 ≤ n`,
`1 ≤ b`, and `w` equals `false` on block `0` and `true` on block `n` of a permuted Boneh–Shaw
codebook, then `bonehShawTrace` returns `some i`. -/
private theorem bonehShawTrace_isSome_of_extremes {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (π : Equiv.Perm (Fin ((n + 1) * b))) {w : Fin ((n + 1) * b) → Bool}
    (h0 : ∀ j ∈ bonehShawBlock (permuteCodebookCols (bonehShawBaseMatrix n b) π.symm) 0,
      w j = false)
    (hn1 : ∀ j ∈ bonehShawBlock (permuteCodebookCols (bonehShawBaseMatrix n b) π.symm)
      (Fin.last n), w j = true) :
    (bonehShawTrace n b (permuteCodebookCols (bonehShawBaseMatrix n b) π.symm) w).isSome =
      true := by
  set C := permuteCodebookCols (bonehShawBaseMatrix n b) π.symm
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hb)
  have havg0 : bonehShawBlockAvg C 0 w = 0 := by
    rw [bonehShawBlockAvg, bonehShawBlock_card_permSymm,
      Finset.sum_eq_zero fun j hj => by simp [h0 j hj], zero_div]
  have havgn : bonehShawBlockAvg C (Fin.last n) w = 1 := by
    rw [bonehShawBlockAvg, bonehShawBlock_card_permSymm,
      Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun j hj => by simp [hn1 j hj],
      Finset.sum_const, bonehShawBlock_card_permSymm, nsmul_eq_mul, mul_one, div_self hb_ne]
  have htelesc : ∑ i : Fin n, (bonehShawBlockAvg C i.succ w - bonehShawBlockAvg C i.castSucc w) =
      1 := by
    rw [Finset.sum_sub_distrib]
    linarith [Fin.sum_univ_succ (fun k => bonehShawBlockAvg C k w),
      Fin.sum_univ_castSucc (fun k => bonehShawBlockAvg C k w), havg0, havgn]
  rw [Option.isSome_iff_ne_none]
  intro hnone
  have hall := (bonehShawTrace_eq_none_iff C w).mp hnone
  have hsum_lt : ∑ i : Fin n, (bonehShawBlockAvg C i.succ w - bonehShawBlockAvg C i.castSucc w) <
      ∑ _i : Fin n, (1 / (n : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ => hall i
  have hrhs : ∑ _i : Fin n, (1 / (n : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn))]
  linarith

private theorem cfnCodebookBit_block_zero {n b : ℕ} (π : Equiv.Perm (Fin ((n + 1) * b)))
    {j : Fin ((n + 1) * b)}
    (hj : j ∈ bonehShawBlock (permuteCodebookCols (bonehShawBaseMatrix n b) π.symm) 0)
    (i : Fin n) : cfnCodebookBit b (permOfEquiv π) i.val j.val = false := by
  rw [cfnCodebookBit_permOfEquiv]
  rw [bonehShawBlock, Finset.mem_filter] at hj
  have hcard0 : (Finset.univ.filter fun u : Fin n =>
      permuteCodebookCols (bonehShawBaseMatrix n b) π.symm u j = true) = ∅ :=
    Finset.card_eq_zero.mp hj.2
  by_contra hne
  exact Finset.notMem_empty i (hcard0 ▸ Finset.mem_filter.mpr
    ⟨Finset.mem_univ i, Bool.eq_true_of_not_eq_false hne⟩)

private theorem cfnCodebookBit_block_last {n b : ℕ} (π : Equiv.Perm (Fin ((n + 1) * b)))
    {j : Fin ((n + 1) * b)}
    (hj : j ∈ bonehShawBlock (permuteCodebookCols (bonehShawBaseMatrix n b) π.symm) (Fin.last n))
    (i : Fin n) : cfnCodebookBit b (permOfEquiv π) i.val j.val = true := by
  rw [cfnCodebookBit_permOfEquiv]
  rw [bonehShawBlock, Finset.mem_filter] at hj
  have huniv : (Finset.univ.filter fun u : Fin n =>
      permuteCodebookCols (bonehShawBaseMatrix n b) π.symm u j = true) = Finset.univ :=
    Finset.eq_univ_of_card _ (hj.2.trans (Fintype.card_fin n).symm)
  have hi : i ∈ Finset.univ.filter fun u : Fin n =>
      permuteCodebookCols (bonehShawBaseMatrix n b) π.symm u j = true :=
    huniv.symm ▸ Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

/-- **Zero completeness failure for `cfnScheme` + `cfnTracer`**: for every `1 ≤ n`, `1 ≤ b`,
every coalition `S`, and every (even computationally unbounded) stateful pirate `P`, a cooperative
pirate never causes `cfnTracer` to output `none`. -/
theorem cfn_statefulCompletenessFailure_eq_zero (family : List Bool → List Bool → List Bool)
    {d n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) (S : Finset (Fin n))
    (P : (S → List Bool) → (Fin ((n + 1) * b) → List (List Bool)) →
      PMF (Fin ((n + 1) * b) → Bool)) :
    (cfnScheme family d n).statefulCompletenessFailure (cfnTracer family d n b) S P = 0 := by
  unfold TraitorTracingScheme.statefulCompletenessFailure
  suffices hzero :
      ((cfnScheme family d n).statefulExperiment (cfnTracer family d n b) S P).toOuterMeasure
        {o | IsCooperative (cfnScheme family d n).enc o.bk o.ciphertexts o.answers ∧
          o.accused = none} = 0 by
    rw [hzero, ENNReal.toReal_zero]
  refine Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
    fun o ho ⟨hcoop, hnone⟩ => ?_
  unfold TraitorTracingScheme.statefulExperiment cfnScheme cfnTracer at ho
  rw [PMF.mem_support_bind_iff] at ho
  obtain ⟨⟨keys, bk, tk⟩, hgen, ho⟩ := ho
  rw [PMF.mem_support_bind_iff] at ho
  obtain ⟨⟨perm, cs⟩, htrq, ho⟩ := ho
  rw [PMF.mem_support_bind_iff] at ho
  obtain ⟨w, _, ho⟩ := ho
  obtain ⟨acc, hacc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  dsimp only at hcoop hnone
  rw [PMF.mem_support_pure_iff] at hacc
  rw [PMF.mem_support_bind_iff] at htrq
  obtain ⟨permOpt, hpermOpt, htrq⟩ := htrq
  obtain ⟨rs, _, hpair⟩ := (PMF.mem_support_map_iff _ _ _).mp htrq
  obtain ⟨π, hperm_eq⟩ : ∃ π : Equiv.Perm (Fin ((n + 1) * b)),
      permOpt.getD (List.range ((n + 1) * b)) = permOfEquiv π := by
    cases permOpt with
    | none => exact ⟨1, (permOfEquiv_one _).symm⟩
    | some l => exact Protocols.McEliece.mem_support_samplePermList hpermOpt
  have htk_bk : bk = tk := by
    obtain ⟨sks, _, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hgen
    exact (congrArg (fun p => p.2.1) hEq.symm).trans (congrArg (fun p => p.2.2) hEq)
  have hperm_fst : perm = permOfEquiv π := (congrArg Prod.fst hpair).symm.trans hperm_eq
  have hcs_eq (j : Fin ((n + 1) * b)) :
      cs j = List.ofFn fun i : Fin n =>
        List.ofFn (rs j i) ++
          [((family (bk i) (List.ofFn (rs j i))).headD false) ^^
            cfnCodebookBit b (permOfEquiv π) i.val j.val] := by
    have h2 := congrFun (congrArg Prod.snd hpair).symm j
    simpa only [htk_bk, hperm_eq] using h2
  have hcoop_of (j : Fin ((n + 1) * b)) (m : Bool)
      (hbit : ∀ i : Fin n, cfnCodebookBit b (permOfEquiv π) i.val j.val = m) : w j = m := by
    refine hcoop j m ?_
    rw [cfnScheme, PMF.mem_support_map_iff]
    refine ⟨rs j, (PMF.mem_support_iff _ _).mpr (by simp), ?_⟩
    rw [hcs_eq j]
    exact congrArg List.ofFn (funext fun i => by rw [hbit i])
  have hsome := bonehShawTrace_isSome_of_extremes hn hb π
    (fun j hj => hcoop_of j false (cfnCodebookBit_block_zero π hj))
    (fun j hj => hcoop_of j true (cfnCodebookBit_block_last π hj))
  rw [← bonehShawTraceFin_permOfEquiv hb π w, ← hperm_fst, ← hacc, hnone] at hsome
  simp at hsome

/-- The Chor–Fiat–Naor + Boneh–Shaw uniform stateful traitor-tracing scheme family
([Vadhan2016, Theorem 6.4]). -/
noncomputable def cfnUniformTraitorTracing
    (family : List Bool → List Bool → List Bool) (n : ℕ → ℕ) :
    UniformStatefulTraitorTracing (List (List Bool)) (encList encBits) where
  userCount := n
  queryCount := cfnQueryCount n
  BK d := Fin (n d) → List Bool
  TK d := Fin (n d) → List Bool
  TraceState _ := List ℕ
  scheme d := cfnScheme family d (n d)
  tracer d := cfnTracer family d (n d) (cfnBlockLen n d)
  correct d := cfnScheme_isCorrect family d (n d)

/-! ### 4b. Multi-Key PRF Soundness Proof and Theorem 6.4 -/

private structure CfnBuildCtx where
  d : ℕ
  n : ℕ
  b : ℕ
  mask : List Bool
  localKeyWord : List Bool
  perm : List ℕ
  nonceWord : List Bool

private abbrev encNatList : List ℕ ↪ List Bool := encList encUnary

private enc_structure encCfnBuildCtx : CfnBuildCtx where
  d : encUnary, n : encUnary, b : encUnary, mask : encBits, localKeyWord : encBits,
  perm : encNatList, nonceWord : encBits

/-- Oracle-PPT ciphertext-vector builder for the multi-key PRF reduction: encrypts the permuted
Boneh–Shaw codebook using `localKeyWord` for coalition members (`mask.getD i false = true`) and
the multi-key oracle for honest users (`mask.getD i false = false`). -/
private noncomputable def cfnBuildCiphertexts
    (family : List Bool → List Bool → List Bool)
    (ctx : CfnBuildCtx) : FunctionOracleComp Unit (List (List (List Bool))) :=
  (List.range ((ctx.n + 1) * ctx.b)).mapM fun j =>
    (List.range ctx.n).mapM fun i =>
      if ctx.mask.getD i false then
        let r := BitString.listRow ctx.d (j * ctx.n + i) ctx.nonceWord
        let sk := BitString.listRow ctx.d i ctx.localKeyWord
        pure (r ++ [((family sk r).headD false) ^^ cfnCodebookBit ctx.b ctx.perm i j])
      else
        let r := BitString.listRow ctx.d (j * ctx.n + i) ctx.nonceWord
        let bit := cfnCodebookBit ctx.b ctx.perm i j
        (fun reply => r ++ [(reply.headD false) ^^ bit]) <$>
          (List.take 1 <$> ProbOracleComp.query ((), encMultiKeyRequest (i, r)))

/-- Coalition key view built directly from `(n, d, mask, localKeyWord)` for the PRF reduction. -/
private def cfnCoalitionViewFromWord (d n : ℕ) (mask localKeyWord : List Bool) :
    List (Option (List Bool)) :=
  (List.range n).map fun i =>
    if mask.getD i false then
      some (encodeUserKey n i (BitString.listRow d i localKeyWord))
    else none

/-- Final false-accusation indicator computed in polynomial time by the PRF distinguisher. -/
private def cfnFalseAccuseIndicator (n b : ℕ) (mask : List Bool) (perm : List ℕ)
    (ans : List Bool) : Bool :=
  match bonehShawTraceNat n b perm ans with
  | none => false
  | some i => !(mask.getD i false)

/-- Multi-key PRF distinguisher realizing the soundness experiment of `cfnUniformTraitorTracing`
against a uniform strict-PPT coalition sampler `coalGen` and stateful pirate `P`. -/
private noncomputable def cfnSoundnessDistinguisher
    (family : List Bool → List Bool → List Bool)
    (n : ℕ → ℕ)
    (coalGen : ℕ → ProbComp (List Bool))
    (P : ℕ → List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool)) :
    OracleDistinguisher := fun d _aux => do
  let mask ← ProbOracleComp.sample (coalGen d)
  let localKeyWord ← ProbOracleComp.sample (BitString.sampleList (n d * d))
  let permOpt ← ProbOracleComp.sample (Protocols.McEliece.samplePermList (cfnQueryCount n d) d)
  let perm := permOpt.getD (List.range (cfnQueryCount n d))
  let nonceWord ← ProbOracleComp.sample (BitString.sampleList (cfnQueryCount n d * n d * d))
  let cs ← cfnBuildCiphertexts family
    ⟨d, n d, cfnBlockLen n d, mask, localKeyWord, perm, nonceWord⟩
  let ans ← ProbOracleComp.sample (P d (cfnCoalitionViewFromWord d (n d) mask localKeyWord) cs)
  pure (cfnFalseAccuseIndicator (n d) (cfnBlockLen n d) mask perm ans)

private theorem computableInPolyTime_cfnCodebookBit {α : Type} {input : α ↪ List Bool}
    {b i j : α → ℕ} {perm : α → List ℕ}
    (hb : ComputableInPolyTime b input encUnary)
    (hperm : ComputableInPolyTime perm input (encList encUnary))
    (hi : ComputableInPolyTime i input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => cfnCodebookBit (b a) (perm a) (i a) (j a)) input encBool := by
  have heq : (fun a => cfnCodebookBit (b a) (perm a) (i a) (j a)) =
      fun a => decide (i a < ((perm a)[j a]?.getD 0) / b a) := by
    funext a
    simp [cfnCodebookBit, List.getD_eq_getElem?_getD]
  rw [heq]
  polytime

private theorem computableInPolyTime_cfnFalseAccuseIndicator {α : Type} {input : α ↪ List Bool}
    {n b : α → ℕ} {mask ans : α → List Bool} {perm : α → List ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hb : ComputableInPolyTime b input encUnary)
    (hmask : ComputableInPolyTime mask input encBits)
    (hperm : ComputableInPolyTime perm input (encList encUnary))
    (hans : ComputableInPolyTime ans input encBits) :
    ComputableInPolyTime
      (fun a => cfnFalseAccuseIndicator (n a) (b a) (mask a) (perm a) (ans a)) input encBool := by
  have hcount : ComputableInPolyTime
      (fun p : α × ℕ => bonehShawBlockCountList (n p.1) (b p.1) (perm p.1) p.2 (ans p.1))
      (encProd input encUnary) encUnary := by
    have heq : (fun p : α × ℕ =>
          bonehShawBlockCountList (n p.1) (b p.1) (perm p.1) p.2 (ans p.1)) =
        fun p => ((List.range ((n p.1 + 1) * b p.1)).filter fun j =>
          decide ((((perm p.1)[j]?.getD 0) / b p.1) = p.2) &&
            ((ans p.1)[j]?.getD false)).length := by
      funext p
      simp [bonehShawBlockCountList, List.getD_eq_getElem?_getD]
    rw [heq]
    polytime
  have htrace : ComputableInPolyTime
      (fun a => bonehShawTraceNat (n a) (b a) (perm a) (ans a))
      input (encSilentOption encUnary) := by
    unfold bonehShawTraceNat
    polytime
  have hind : (fun a => cfnFalseAccuseIndicator (n a) (b a) (mask a) (perm a) (ans a)) =
      fun a =>
        let o := bonehShawTraceNat (n a) (b a) (perm a) (ans a)
        o.isSome && !((mask a)[o.getD 0]?.getD false) := by
    funext a
    unfold cfnFalseAccuseIndicator
    cases bonehShawTraceNat (n a) (b a) (perm a) (ans a) <;> simp [List.getD_eq_getElem?_getD]
  rw [hind]
  polytime

private theorem computableInPolyTime_cfnCoalitionViewFromWord {α : Type} {input : α ↪ List Bool}
    {d n : α → ℕ} {mask localKeyWord : α → List Bool}
    (hd : ComputableInPolyTime d input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hmask : ComputableInPolyTime mask input encBits)
    (hkeys : ComputableInPolyTime localKeyWord input encBits) :
    ComputableInPolyTime
      (fun a => cfnCoalitionViewFromWord (d a) (n a) (mask a) (localKeyWord a))
      input (encList (encSilentOption encBits)) := by
  have heq : (fun a => cfnCoalitionViewFromWord (d a) (n a) (mask a) (localKeyWord a)) =
      fun a => (List.range (n a)).map fun i =>
        if (mask a)[i]?.getD false then
          some (BitString.lowBits (Nat.log 2 (n a + 1) + 1) i ++
            BitString.listRow (d a) i (localKeyWord a))
        else none := by
    funext a
    simp [cfnCoalitionViewFromWord, encodeUserKey, cfnIdxWidth, List.getD_eq_getElem?_getD]
  rw [heq]
  have hw : ComputableInPolyTime (fun p : α × ℕ => Nat.log 2 (n p.1 + 1) + 1)
      (encProd input encUnary) encUnary :=
    (ComputableInPolyTime.unary_log_two.comp (by polytime)).unary_add' (.const 1)
  have hibin : ComputableInPolyTime (fun p : α × ℕ => p.2) (encProd input encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have hlow : ComputableInPolyTime
      (fun p : α × ℕ => BitString.lowBits (Nat.log 2 (n p.1 + 1) + 1) p.2)
      (encProd input encUnary) encBits :=
    ComputableInPolyTime.bitsLow hw hibin
  polytime

private theorem isOraclePPTOn_cfnBuildCiphertexts
    {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsOraclePPTOn encCfnBuildCtx (encList (encList encBits))
      (cfnBuildCiphertexts family) := by
  have hitem : IsOraclePPTOn (encProd (encProd encCfnBuildCtx encUnary) encUnary) encBits
      (fun q : (CfnBuildCtx × ℕ) × ℕ =>
        if q.1.1.mask.getD q.2 false then
          let r := BitString.listRow q.1.1.d (q.1.2 * q.1.1.n + q.2) q.1.1.nonceWord
          let sk := BitString.listRow q.1.1.d q.2 q.1.1.localKeyWord
          pure (r ++ [((family sk r).headD false) ^^
            cfnCodebookBit q.1.1.b q.1.1.perm q.2 q.1.2])
        else
          let r := BitString.listRow q.1.1.d (q.1.2 * q.1.1.n + q.2) q.1.1.nonceWord
          let bit := cfnCodebookBit q.1.1.b q.1.1.perm q.2 q.1.2
          (fun reply => r ++ [(reply.headD false) ^^ bit]) <$>
            (List.take 1 <$> ProbOracleComp.query ((), encMultiKeyRequest (q.2, r)))) := by
    have hcond : ComputableInPolyTime
        (fun q : (CfnBuildCtx × ℕ) × ℕ => decide (q.1.1.mask.getD q.2 false = true))
        (encProd (encProd encCfnBuildCtx encUnary) encUnary) encBool := by
      have heq : (fun q : (CfnBuildCtx × ℕ) × ℕ => decide (q.1.1.mask.getD q.2 false = true)) =
          fun q => (q.1.1.mask[q.2]?.getD false) := by
        funext q
        simp [List.getD_eq_getElem?_getD]
      rw [heq]
      polytime
    have hbit := computableInPolyTime_cfnCodebookBit
      (input := encProd (encProd encCfnBuildCtx encUnary) encUnary)
      (b := fun q : (CfnBuildCtx × ℕ) × ℕ => q.1.1.b)
      (perm := fun q => q.1.1.perm) (i := fun q => q.2) (j := fun q => q.1.2)
      (by polytime) (by polytime) (by polytime) (by polytime)
    have hpure : ComputableInPolyTime
        (fun q : (CfnBuildCtx × ℕ) × ℕ =>
          let r := BitString.listRow q.1.1.d (q.1.2 * q.1.1.n + q.2) q.1.1.nonceWord
          let sk := BitString.listRow q.1.1.d q.2 q.1.1.localKeyWord
          r ++ [((family sk r).headD false) ^^ cfnCodebookBit q.1.1.b q.1.1.perm q.2 q.1.2])
        (encProd (encProd encCfnBuildCtx encUnary) encUnary) encBits := by polytime
    have hreq : ComputableInPolyTime
        (fun q : (CfnBuildCtx × ℕ) × ℕ =>
          encMultiKeyRequest
            (q.2, BitString.listRow q.1.1.d (q.1.2 * q.1.1.n + q.2) q.1.1.nonceWord))
        (encProd (encProd encCfnBuildCtx encUnary) encUnary) encBits := by
      unfold encMultiKeyRequest
      polytime
    have horacle : IsOraclePPTOn (encProd (encProd encCfnBuildCtx encUnary) encUnary) encBits
        (fun q : (CfnBuildCtx × ℕ) × ℕ =>
          let r := BitString.listRow q.1.1.d (q.1.2 * q.1.1.n + q.2) q.1.1.nonceWord
          let bit := cfnCodebookBit q.1.1.b q.1.1.perm q.2 q.1.2
          (fun reply => r ++ [(reply.headD false) ^^ bit]) <$>
            (List.take 1 <$> ProbOracleComp.query ((), encMultiKeyRequest (q.2, r)))) :=
      (IsOraclePPTOn.query_take () hreq (.const 1)).map_with (by polytime)
    exact IsOraclePPTOn.ite hcond hpure.isOraclePPTOn horacle
  have hinner : IsOraclePPTOn (encProd encCfnBuildCtx encUnary) (encList encBits)
      (fun p : CfnBuildCtx × ℕ => (List.range p.1.n).mapM fun i =>
        if p.1.mask.getD i false then
          let r := BitString.listRow p.1.d (p.2 * p.1.n + i) p.1.nonceWord
          let sk := BitString.listRow p.1.d i p.1.localKeyWord
          pure (r ++ [((family sk r).headD false) ^^ cfnCodebookBit p.1.b p.1.perm i p.2])
        else
          let r := BitString.listRow p.1.d (p.2 * p.1.n + i) p.1.nonceWord
          let bit := cfnCodebookBit p.1.b p.1.perm i p.2
          (fun reply => r ++ [(reply.headD false) ^^ bit]) <$>
            (List.take 1 <$> ProbOracleComp.query ((), encMultiKeyRequest (i, r)))) :=
    IsOraclePPTOn.mapMWith (by polytime) hitem
  exact IsOraclePPTOn.mapMWith (by polytime) hinner

private abbrev encDistStep1 := encProd encUnary encBits
private abbrev encDistStep2 := encProd encDistStep1 encBits
private abbrev encDistStep3 := encProd encDistStep2 encBits
private abbrev encDistStep4 := encProd encDistStep3 (encSilentOption (encList encUnary))
private abbrev encDistStep5 := encProd encDistStep4 encBits
private abbrev encDistStep6 := encProd encDistStep5 (encList (encList encBits))

private theorem isOraclePPT_cfnSoundnessDistinguisher
    {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    {n : ℕ → ℕ} (hn : ComputableInPolyTime n encUnary encUnary)
    {coalGen : ℕ → ProbComp (List Bool)} (hcoal : IsPPTOn encUnary encBits coalGen)
    {P : ℕ → List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool)}
    (hP : IsPPTOn (encStatefulPirateInput (encList encBits)) encBits (fun x => P x.1 x.2.1 x.2.2)) :
    IsOraclePPT encBool (cfnSoundnessDistinguisher family n coalGen P) := by
  have hb := computableInPolyTime_cfnBlockLen hn
  have hk := computableInPolyTime_cfnQueryCount hn
  have hbuild := isOraclePPTOn_cfnBuildCiphertexts hfamily
  have h1 : IsOraclePPTOn (Operation := Unit) encDistStep1 encBits
      (fun x => ProbOracleComp.sample (coalGen x.1)) :=
    (hcoal.preprocess (by polytime)).isOraclePPTOn (Operation := Unit)
  have h2 : IsOraclePPTOn (Operation := Unit) encDistStep2 encBits
      (fun x => ProbOracleComp.sample (BitString.sampleList (n x.1.1 * x.1.1))) :=
    (by realize_ppt : IsPPTOn encDistStep2 encBits
      (fun x => BitString.sampleList (n x.1.1 * x.1.1))).isOraclePPTOn (Operation := Unit)
  have h3 : IsOraclePPTOn (Operation := Unit) encDistStep3 (encSilentOption (encList encUnary))
      (fun x => ProbOracleComp.sample
        (Protocols.McEliece.samplePermList (cfnQueryCount n x.1.1.1) x.1.1.1)) :=
    (Protocols.McEliece.isPPTOn_samplePermList (by polytime) (by polytime)).isOraclePPTOn
      (Operation := Unit)
  have h4 : IsOraclePPTOn (Operation := Unit) encDistStep4 encBits
      (fun x => ProbOracleComp.sample
        (BitString.sampleList (cfnQueryCount n x.1.1.1.1 * n x.1.1.1.1 * x.1.1.1.1))) :=
    (by realize_ppt : IsPPTOn encDistStep4 encBits
      (fun x => BitString.sampleList
        (cfnQueryCount n x.1.1.1.1 * n x.1.1.1.1 * x.1.1.1.1))).isOraclePPTOn (Operation := Unit)
  have h5 : IsOraclePPTOn (Operation := Unit) encDistStep5 (encList (encList encBits))
      (fun x => cfnBuildCiphertexts family
        ⟨x.1.1.1.1.1, n x.1.1.1.1.1, cfnBlockLen n x.1.1.1.1.1, x.1.1.1.2, x.1.1.2,
          x.1.2.getD (List.range (cfnQueryCount n x.1.1.1.1.1)), x.2⟩) :=
    hbuild.preprocess (by polytime)
  have h6 : IsOraclePPTOn (Operation := Unit) encDistStep6 encBits
      (fun x => ProbOracleComp.sample
        (P x.1.1.1.1.1.1
          (cfnCoalitionViewFromWord x.1.1.1.1.1.1 (n x.1.1.1.1.1.1) x.1.1.1.1.2 x.1.1.1.2)
          x.2)) := by
    have hview := computableInPolyTime_cfnCoalitionViewFromWord (input := encDistStep6)
      (d := fun x => x.1.1.1.1.1.1) (n := fun x => n x.1.1.1.1.1.1)
      (mask := fun x => x.1.1.1.1.2) (localKeyWord := fun x => x.1.1.1.2)
      (by polytime) (by polytime) (by polytime) (by polytime)
    exact (hP.preprocess
      (prepare := fun x : ((((((ℕ × List Bool) × List Bool) × List Bool) × Option (List ℕ)) ×
          List Bool) × List (List (List Bool))) =>
        (x.1.1.1.1.1.1,
          cfnCoalitionViewFromWord x.1.1.1.1.1.1 (n x.1.1.1.1.1.1) x.1.1.1.1.2 x.1.1.1.2,
          x.2)) (by polytime)).isOraclePPTOn (Operation := Unit)
  have h7 := computableInPolyTime_cfnFalseAccuseIndicator
    (input := encProd encDistStep6 encBits)
    (n := fun x => n x.1.1.1.1.1.1.1) (b := fun x => cfnBlockLen n x.1.1.1.1.1.1.1)
    (mask := fun x => x.1.1.1.1.1.2)
    (perm := fun x => x.1.1.1.2.getD (List.range (cfnQueryCount n x.1.1.1.1.1.1.1)))
    (ans := fun x => x.2)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  exact h1.bind_with (h2.bind_with (h3.bind_with (h4.bind_with (h5.bind_with
    (h6.bind_with (h7.isOraclePPTOn (Operation := Unit)))))))

private theorem map_range_eq_ofFn {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i.val :=
  List.ext_getElem (by simp) fun _ _ _ => by simp

private theorem evalWith_mapM_pure {α β : Type} {Operation : Type}
    (O : Operation × List Bool → PMF (List Bool))
    (xs : List α) (prog : α → FunctionOracleComp Operation β) (g : α → β)
    (hpure : ∀ x ∈ xs,
      OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle O) (prog x) =
        PMF.pure (g x)) :
    OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle O) (xs.mapM prog) =
      PMF.pure (xs.map g) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mapM_cons, OracleComp.evalWith_bind,
      hpure x (List.mem_cons_self ..), PMF.pure_bind,
      ih (fun y hy => hpure y (List.mem_cons_of_mem _ hy)), OracleComp.evalWith_pure,
      List.map_cons]

private theorem headD_take_one (l : List Bool) : (l.take 1).headD false = l.headD false := by
  cases l <;> rfl

private theorem evalWith_cfnBuildCiphertexts_pure
    (family : List Bool → List Bool → List Bool)
    (f : Unit × List Bool → List Bool) (d n b : ℕ)
    (mask localKeyWord : List Bool) (perm : List ℕ) (nonceWord : List Bool) :
    OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle fun req : Unit × List Bool => PMF.pure (f req))
        (cfnBuildCiphertexts family ⟨d, n, b, mask, localKeyWord, perm, nonceWord⟩) =
      PMF.pure (List.ofFn fun j : Fin ((n + 1) * b) => List.ofFn fun i : Fin n =>
        let r := BitString.listRow d (j.val * n + i.val) nonceWord
        let bit := cfnCodebookBit b perm i.val j.val
        if mask.getD i.val false then
          r ++ [((family (BitString.listRow d i.val localKeyWord) r).headD false) ^^ bit]
        else
          r ++ [((f ((), encMultiKeyRequest (i.val, r))).headD false) ^^ bit]) := by
  unfold cfnBuildCiphertexts
  rw [evalWith_mapM_pure _ _ _ (fun j => (List.range n).map fun i =>
        let r := BitString.listRow d (j * n + i) nonceWord
        let bit := cfnCodebookBit b perm i j
        if mask.getD i false then
          r ++ [((family (BitString.listRow d i localKeyWord) r).headD false) ^^ bit]
        else
          r ++ [((f ((), encMultiKeyRequest (i, r))).headD false) ^^ bit])]
  · congr 1
    rw [map_range_eq_ofFn]
    congr 1
    funext j
    rw [map_range_eq_ofFn]
  · intro j _
    refine evalWith_mapM_pure _ _ _ _ fun i _ => ?_
    dsimp only
    by_cases hm : mask.getD i false = true
    · simp only [ite_eq_left hm, OracleComp.evalWith_pure]
    · simp only [ite_eq_right hm, OracleComp.evalWith_eq_interpret, OracleComp.interpret_map,
        ProbOracleComp.interpret_query, PMF.monad_map_eq_map, PMF.pure_map, headD_take_one]

private theorem bonehShawBlockCountList_ofFn_getD {n b : ℕ} (perm : List ℕ) (k : ℕ)
    (ans : List Bool) :
    bonehShawBlockCountList n b perm k
        (List.ofFn fun j : Fin ((n + 1) * b) => ans.getD j.val false) =
      bonehShawBlockCountList n b perm k ans := by
  unfold bonehShawBlockCountList
  congr 1
  refine List.filter_congr fun j hj => ?_
  have hlt := List.mem_range.mp hj
  simp [List.getD_eq_getElem?_getD, hlt]

private theorem cfnFalseAccuseIndicator_eq_decide {n b : ℕ} (mask : List Bool) (perm : List ℕ)
    (ans : List Bool) :
    cfnFalseAccuseIndicator n b mask perm ans =
      decide (∃ i : Fin n, i ∉ maskToFinset n mask ∧
        bonehShawTraceFin n b perm (fun j => ans.getD j.val false) = some i) := by
  have hnat : bonehShawTraceNat n b perm ans =
      (bonehShawTraceFin n b perm (fun j => ans.getD j.val false)).map Fin.val := by
    rw [← bonehShawTraceNat_eq_map_fin]
    unfold bonehShawTraceNat
    congr 1
    funext i
    simp only [bonehShawBlockCountList_ofFn_getD]
  unfold cfnFalseAccuseIndicator
  rw [hnat]
  cases h : bonehShawTraceFin n b perm (fun j => ans.getD j.val false) with
  | none => simp
  | some i =>
    simp only [Option.map_some, Option.some.injEq, maskToFinset, Finset.mem_filter, Finset.mem_univ,
      true_and]
    cases hm : mask.getD i.val false
    · simp only [List.getD_eq_getElem?_getD] at hm ⊢
      simp [hm]
    · simp only [List.getD_eq_getElem?_getD] at hm ⊢
      simp [hm]

private theorem cfnCoalitionViewFromWord_eq {d n : ℕ} (mask : List Bool) (sks : Fin n → BitString d)
    (localKeyWord : List Bool)
    (hsk : ∀ i : Fin n, BitString.listRow d i.val localKeyWord = List.ofFn (sks i)) :
    cfnCoalitionViewFromWord d n mask localKeyWord =
      coalitionView (maskToFinset n mask)
        (fun i => encodeUserKey n i.val (List.ofFn (sks i))) := by
  unfold cfnCoalitionViewFromWord coalitionView
  rw [map_range_eq_ofFn]
  congr 1
  funext i
  simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, hsk i]

private def swapMaskKeys {m d : ℕ} (mask : List Bool) :
    Equiv.Perm ((Fin m → BitString d) × (Fin m → BitString d)) where
  toFun p :=
    (fun i => if mask.getD i.val false then p.2 i else p.1 i,
     fun i => if mask.getD i.val false then p.1 i else p.2 i)
  invFun p :=
    (fun i => if mask.getD i.val false then p.2 i else p.1 i,
     fun i => if mask.getD i.val false then p.1 i else p.2 i)
  left_inv p := by
    ext i b <;> dsimp <;> cases mask.getD i.val false <;> simp
  right_inv p := by
    ext i b <;> dsimp <;> cases mask.getD i.val false <;> simp

private theorem uniformOfFintype_prod_eq_bind (α β : Type*) [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    PMF.uniformOfFintype (α × β) =
      (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map fun b => (a, b) := by
  classical
  ext ⟨a, b⟩
  simp only [PMF.uniformOfFintype_apply, PMF.bind_apply, PMF.map_apply, tsum_fintype,
    Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  rw [Finset.sum_eq_single a (fun a' _ ha' => by
        simp [Prod.mk.injEq, Ne.symm ha']) (fun h => absurd (Finset.mem_univ a) h),
    Finset.sum_eq_single b (fun b' _ hb' => by
        simp [Prod.mk.injEq, Ne.symm hb']) (fun h => absurd (Finset.mem_univ b) h)]
  simp

private theorem uniform_swapMaskKeys_bind {m d : ℕ} {α : Type*} (mask : List Bool)
    (cont : (Fin m → BitString d) → PMF α) :
    ((PMF.uniformOfFintype (Fin m → BitString d)).bind fun oracleKeys =>
      (PMF.uniformOfFintype (Fin m → BitString d)).bind fun localKeys =>
        cont (fun i => if mask.getD i.val false then localKeys i else oracleKeys i)) =
      (PMF.uniformOfFintype (Fin m → BitString d)).bind cont := by
  have hprod := uniformOfFintype_prod_eq_bind (Fin m → BitString d) (Fin m → BitString d)
  have hinv := PMF.uniformOfFintype_map_equiv (swapMaskKeys (m := m) (d := d) mask)
  have hsw :
      ((PMF.uniformOfFintype ((Fin m → BitString d) × (Fin m → BitString d))).map
        (swapMaskKeys mask)).bind (fun p => cont p.1) =
      (PMF.uniformOfFintype (Fin m → BitString d)).bind cont := by
    rw [hinv, hprod, PMF.bind_bind]
    congr 1
    funext sks
    simp only [PMF.bind_map, Function.comp_def, PMF.bind_const]
  rw [← hsw, hprod, PMF.map_bind, PMF.bind_bind]
  congr 1
  funext oracleKeys
  rw [PMF.map_comp, PMF.bind_map]
  rfl

private theorem uniformList_map_curry_nonces (k m d : ℕ) :
    (BitString.uniformList (k * m * d)).map
        ((Equiv.curry (Fin k) (Fin m) (BitString d)) ∘
          fun w p => BitString.ofList d (BitString.listRow d (finProdFinEquiv p).val w)) =
      PMF.uniformOfFintype (Fin k → Fin m → BitString d) := by
  rw [← PMF.map_comp, BitString.uniformList_map_listRow_equiv (finProdFinEquiv (m := k) (n := m)) d,
    PMF.uniformOfFintype_map_equiv (Equiv.curry (Fin k) (Fin m) (BitString d))]

private theorem listRow_nonce_eq_ofFn {k m d : ℕ} (nonceWord : List Bool) (j : Fin k) (i : Fin m) :
    BitString.listRow d (j.val * m + i.val) nonceWord =
      List.ofFn (BitString.ofList d
        (BitString.listRow d (finProdFinEquiv (j, i)).val nonceWord)) := by
  have heval : (finProdFinEquiv (j, i)).val = j.val * m + i.val := by
    simp only [finProdFinEquiv, Equiv.coe_fn_mk]
    ring
  rw [heval]
  exact (BitString.ofFn_ofList (BitString.length_listRow d _ nonceWord)).symm

private theorem toOuterMeasure_cfnFalseAccuse_eq {m b : ℕ} {α : Type*}
    (mask : List Bool) (perm : List ℕ) (μ : PMF (List Bool))
    (g : List Bool → α) (E : Set α)
    (hE : ∀ ans : List Bool,
      g ans ∈ E ↔
        ∃ i : Fin m, i ∉ maskToFinset m mask ∧
          bonehShawTraceFin m b perm (fun j => ans.getD j.val false) = some i) :
    μ.toOuterMeasure ((fun ans => cfnFalseAccuseIndicator m b mask perm ans) ⁻¹' {true}) =
      ∑' ans : List Bool, μ ans * (PMF.pure (g ans)).toOuterMeasure E := by
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun ans => ?_
  rw [PMF.toOuterMeasure_pure_apply]
  by_cases hacc : ∃ i : Fin m, i ∉ maskToFinset m mask ∧
      bonehShawTraceFin m b perm (fun j => ans.getD j.val false) = some i
  · have hmemL : ans ∈ (fun a => cfnFalseAccuseIndicator m b mask perm a) ⁻¹' {true} := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, cfnFalseAccuseIndicator_eq_decide,
        decide_eq_true_eq]
      exact hacc
    rw [Set.indicator_of_mem hmemL, ite_eq_left ((hE ans).mpr hacc), mul_one]
  · have hmemL : ans ∉ (fun a => cfnFalseAccuseIndicator m b mask perm a) ⁻¹' {true} := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, cfnFalseAccuseIndicator_eq_decide,
        decide_eq_true_eq]
      exact hacc
    rw [Set.indicator_of_notMem hmemL, ite_eq_right (mt (hE ans).mp hacc), mul_zero]

/-- Exact evaluation law of the real multi-key PRF game on `cfnSoundnessDistinguisher`. -/
private theorem eval_prfPolyMultiRealGame_cfn
    (family : List Bool → List Bool → List Bool) (n : ℕ → ℕ)
    (coalGen : ℕ → ProbComp (List Bool))
    (P : ℕ → List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool)) (d : ℕ) :
    let m := n d
    let b := cfnBlockLen n d
    let k := (m + 1) * b
    ProbComp.eval (prfPolyMultiRealGame id n family
      (cfnSoundnessDistinguisher family n coalGen P) d) =
    (ProbComp.eval (coalGen d)).bind fun mask =>
      (PMF.uniformOfFintype (Fin m → BitString d)).bind fun sks =>
        (ProbComp.eval (Protocols.McEliece.samplePermList k d)).bind fun permOpt =>
          let perm := permOpt.getD (List.range k)
          (PMF.uniformOfFintype (Fin k → Fin m → BitString d)).bind fun rs =>
            let cs : Fin k → List (List Bool) := fun j => List.ofFn fun i : Fin m =>
              List.ofFn (rs j i) ++
                [((family (List.ofFn (sks i)) (List.ofFn (rs j i))).headD false) ^^
                  cfnCodebookBit b perm i.val j.val]
            (ProbComp.eval (P d
              (coalitionView (maskToFinset m mask)
                (fun i => encodeUserKey m i.val (List.ofFn (sks i))))
              (List.ofFn cs))).map fun ans =>
              cfnFalseAccuseIndicator m b mask perm ans := by
  let m := n d
  let b := cfnBlockLen n d
  let k := (m + 1) * b
  rw [eval_prfPolyMultiRealGame]
  simp only [← OracleComp.evalWith_eq_interpret, cfnSoundnessDistinguisher, id_eq,
    OracleComp.evalWith_bind, ProbOracleComp.evalWith_sumHandler_unifOracle_sample,
    BitString.eval_sampleList, OracleComp.evalWith_pure, evalWith_cfnBuildCiphertexts_pure,
    PMF.pure_bind, pmf_norm]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun mask => ?_)
  conv_rhs => rw [← uniform_swapMaskKeys_bind mask]
  refine congrArg (PMF.bind _) (funext fun oracleKeys => ?_)
  conv_rhs => rw [← BitString.uniformList_map_listRow_equiv (.refl (Fin m)) d, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun localKeyWord _ => ?_
  refine congrArg (PMF.bind _) (funext fun permOpt => ?_)
  conv_rhs => rw [← uniformList_map_curry_nonces k m d, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun nonceWord _ => ?_
  have hlk_row (i : Fin m) :
      BitString.listRow d i.val localKeyWord =
        List.ofFn (BitString.ofList d (BitString.listRow d i.val localKeyWord)) :=
    (BitString.ofFn_ofList (BitString.length_listRow d i.val localKeyWord)).symm
  have hview : cfnCoalitionViewFromWord d m mask localKeyWord =
      coalitionView (maskToFinset m mask) (fun i =>
        encodeUserKey m i.val (List.ofFn (if mask.getD i.val false then
          BitString.ofList d (BitString.listRow d i.val localKeyWord) else oracleKeys i))) := by
    rw [cfnCoalitionViewFromWord_eq mask _ localKeyWord hlk_row]
    refine congrArg List.ofFn (funext fun i => ?_)
    by_cases hm : i ∈ maskToFinset m mask
    · simp only [ite_eq_left hm, ite_eq_left (Finset.mem_filter.mp hm).2]
    · simp only [ite_eq_right hm]
  rw [hview]
  refine congrArg (PMF.map _) (congrArg ProbComp.eval (congrArg (P d _)
    (congrArg List.ofFn (funext fun j => congrArg List.ofFn (funext fun i => ?_)))))
  simp only [Function.comp_def, Equiv.curry_apply, Function.curry_apply, Equiv.refl_apply]
  rw [← listRow_nonce_eq_ofFn nonceWord j i]
  by_cases hm : mask.getD i.val false = true
  · simp only [ite_eq_left hm, ← hlk_row i]
    rfl
  · simp only [ite_eq_right hm, decodeMultiKeyRequest_encode, i.isLt,
      ↓reduceDIte, prfOracle, BitString.length_listRow, ↓reduceIte, Fin.eta]
    rfl

/-- **Hop 0**: the real multi-key PRF game on `cfnSoundnessDistinguisher` has success probability
identically equal to the soundness failure probability of `cfnUniformTraitorTracing`. -/
private theorem succProbability_prfPolyMultiRealGame_cfn
    (family : List Bool → List Bool → List Bool) (n : ℕ → ℕ)
    (coalGen : ℕ → ProbComp (List Bool))
    (P : ℕ → List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool)) (d : ℕ) :
    Game.succProbability
        (ProbComp.eval (prfPolyMultiRealGame id n family
          (cfnSoundnessDistinguisher family n coalGen P) d)) =
      (((ProbComp.eval (coalGen d)).bind fun mask =>
        ((cfnScheme family d (n d)).statefulExperiment
          (cfnTracer family d (n d) (cfnBlockLen n d)) (maskToFinset (n d) mask)
          (uniformPirateToFin (P d) (maskToFinset (n d) mask))).map fun o => (mask, o)
        ).toOuterMeasure
        {p | ∃ i ∉ maskToFinset (n d) p.1, p.2.accused = some i}).toNNReal := by
  rw [Game.succProbability, eval_prfPolyMultiRealGame_cfn, ← PMF.toOuterMeasure_apply_singleton]
  congr 1
  simp only [TraitorTracingScheme.statefulExperiment, cfnScheme, cfnTracer, uniformPirateToFin,
    coalitionView, dite_eq_ite, PMF.bind_map, PMF.map_bind, PMF.bind_bind, PMF.pure_map,
    PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply, Function.comp_def]
  refine tsum_congr fun mask => congrArg _ <| tsum_congr fun sks => congrArg _ <|
    tsum_congr fun permOpt => congrArg _ <| tsum_congr fun rs => congrArg _ ?_
  refine toOuterMeasure_cfnFalseAccuse_eq mask
    (permOpt.getD (List.range ((n d + 1) * cfnBlockLen n d))) _ _ _ fun _ => ?_
  rfl

/-- Pointwise nonce-collision bound: for `j₁ ≠ j₂` and any `i`, uniform `d`-bit nonces collide
at `(j₁, i)` and `(j₂, i)` with probability `(2 ^ d : ℝ≥0∞)⁻¹`. -/
private theorem prob_nonce_pair_eq {k m d : ℕ} (i : Fin m) {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂) :
    (PMF.uniformOfFintype (Fin k → Fin m → BitString d)).toOuterMeasure
      {rs | rs j₁ i = rs j₂ i} = ((2 ^ d : ℕ) : ℝ≥0∞)⁻¹ := by
  let S := Finset.univ.filter fun rs : Fin k → Fin m → BitString d => rs j₁ i = rs j₂ i
  have hcard : S.card * Fintype.card (BitString d) =
      Fintype.card (Fin k → Fin m → BitString d) := by
    rw [← Finset.card_univ (α := BitString d), ← Finset.card_product, ← Finset.card_univ]
    refine Finset.card_bij
      (fun p _ => Function.update p.1 j₁ (Function.update (p.1 j₁) i p.2))
      (fun _ _ => Finset.mem_univ _)
      (fun ⟨r₁, v₁⟩ h₁ ⟨r₂, v₂⟩ h₂ heq => ?_)
      (fun r _ => ⟨(Function.update r j₁ (Function.update (r j₁) i (r j₂ i)), r j₁ i), ?_, ?_⟩)
    · have hv : v₁ = v₂ := by
        have := congrFun (congrFun heq j₁) i
        simpa using this
      subst hv
      have hr : r₁ = r₂ := by
        funext j u
        by_cases hj : j = j₁
        · subst j
          by_cases hu : u = i
          · subst u
            have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).2
            have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).2
            have hj2 := congrFun (congrFun heq j₂) i
            simp only [Function.update_of_ne hne.symm] at hj2
            exact h1.trans (hj2.trans h2.symm)
          · have := congrFun (congrFun heq j₁) u
            simpa [Function.update_of_ne hu] using this
        · have := congrFun (congrFun heq j) u
          simpa [Function.update_of_ne hj] using this
      exact Prod.ext hr rfl
    · refine Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      simp [Function.update_of_ne hne.symm]
    · funext j u
      by_cases hj : j = j₁
      · subst j
        by_cases hu : u = i
        · subst u
          simp
        · simp
      · simp [hj]
  have hS : (PMF.uniformOfFintype (Fin k → Fin m → BitString d)).toOuterMeasure
      {rs | rs j₁ i = rs j₂ i} =
      (S.card : ℝ≥0∞) / (Fintype.card (Fin k → Fin m → BitString d) : ℝ≥0∞) := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Set.indicator_apply, Set.mem_ofPred_eq,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, S, div_eq_mul_inv]
  have hcardB : Fintype.card (BitString d) = 2 ^ d := by simp [BitString]
  have hpos : (Fintype.card (Fin k → Fin m → BitString d) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul :
      (S.card : ℝ≥0∞) * (2 ^ d : ℕ) = (Fintype.card (Fin k → Fin m → BitString d) : ℝ≥0∞) := by
    exact_mod_cast hcardB ▸ hcard
  rw [hS, ← hmul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  have hSpos : (S.card : ℝ≥0∞) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact hpos hmul.symm
  rw [mul_comm ((S.card : ℝ≥0∞)⁻¹), mul_assoc,
    ENNReal.inv_mul_cancel hSpos (ENNReal.natCast_ne_top _), mul_one]

/-- Union bound for nonce collisions across all `m` users and `k` queries:
`Pr[∃ i j₁ j₂, j₁ ≠ j₂ ∧ rs j₁ i = rs j₂ i] ≤ (m * k ^ 2 : ℝ) / 2 ^ d`. -/
private theorem prob_not_injective_nonces_le (k m d : ℕ) :
    ((PMF.uniformOfFintype (Fin k → Fin m → BitString d)).toOuterMeasure
      {rs | ¬ ∀ i : Fin m, Function.Injective (fun j => rs j i)}).toReal ≤
      (m : ℝ) * (k : ℝ) ^ 2 / (2 : ℝ) ^ d := by
  let idx : Finset (Fin m × Fin k × Fin k) := Finset.univ.filter fun t => t.2.1 ≠ t.2.2
  let B (t : Fin m × Fin k × Fin k) : Set (Fin k → Fin m → BitString d) :=
    {rs | rs t.2.1 t.1 = rs t.2.2 t.1}
  have hle := Probability.PMF.toOuterMeasure_toReal_le_card_mul
    (PMF.uniformOfFintype (Fin k → Fin m → BitString d)) idx B
    (E := {rs | ¬ ∀ i : Fin m, Function.Injective (fun j => rs j i)})
    (fun rs hrs => by
      push Not at hrs
      obtain ⟨i, hni⟩ := hrs
      rw [Function.Injective] at hni
      push Not at hni
      obtain ⟨j₁, j₂, heq, hne⟩ := hni
      exact ⟨(i, j₁, j₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, heq⟩)
    (c := ((2 : ℝ) ^ d)⁻¹) (fun t ht => by
      have hne := (Finset.mem_filter.mp ht).2
      rw [prob_nonce_pair_eq t.1 hne, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow,
        Nat.cast_ofNat])
  have hcard : (idx.card : ℝ) ≤ (m : ℝ) * (k : ℝ) ^ 2 := by
    have h1 : idx.card ≤ m * k * k := by
      have := Finset.card_le_univ idx
      simp only [Fintype.card_prod, Fintype.card_fin] at this
      linarith [mul_assoc m k k]
    have h2 : (idx.card : ℝ) ≤ ((m * k * k : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith [show (m : ℝ) * (k : ℝ) ^ 2 = (m : ℝ) * (k : ℝ) * (k : ℝ) by ring]
  refine hle.trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

private theorem pmf_eq_uniformOfFintype_of_const {α : Type*} [Fintype α] [Nonempty α]
    (μ : PMF α) (a₀ : α) (hconst : ∀ a, μ a = μ a₀) :
    μ = PMF.uniformOfFintype α := by
  have hsum : (Fintype.card α : ℝ≥0∞) * μ a₀ = 1 := by
    calc (Fintype.card α : ℝ≥0∞) * μ a₀
        = ∑ _a : α, μ a₀ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ a : α, μ a := Finset.sum_congr rfl fun a _ => (hconst a).symm
      _ = ∑' a, μ a := (tsum_fintype _).symm
      _ = 1 := μ.tsum_coe
  have h0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htop : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hc : μ a₀ = (Fintype.card α : ℝ≥0∞)⁻¹ := by
    calc μ a₀ = (Fintype.card α : ℝ≥0∞)⁻¹ * ((Fintype.card α : ℝ≥0∞) * μ a₀) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
      _ = (Fintype.card α : ℝ≥0∞)⁻¹ := by rw [hsum, mul_one]
  ext a
  rw [hconst a, hc, PMF.uniformOfFintype_apply]

/-- **Non-adaptive OTP pushforward**: if `0 < d` and for every user `i` the nonces `j ↦ rs j i`
are pairwise distinct, then evaluating `m` independent uniform random functions at `(i, rs j i)`
and XORing bit `0` with any fixed matrix `B : Fin k → Fin m → Bool` produces the exact uniform
distribution `PMF.uniformOfFintype (Fin k → Fin m → Bool)`. -/
private theorem map_uniform_tables_eq_uniform_pads {k m d : ℕ} (hd : 0 < d)
    {rs : Fin k → Fin m → BitString d}
    (hinj : ∀ i : Fin m, Function.Injective (fun j => rs j i))
    (B : Fin k → Fin m → Bool) :
    (PMF.uniformOfFintype (Fin m → BitString d → BitString d)).map
        (fun tables j i => (tables i (rs j i) ⟨0, hd⟩) ^^ B j i) =
      PMF.uniformOfFintype (Fin k → Fin m → Bool) := by
  classical
  let eval0 (tables : Fin m → BitString d → BitString d) : Fin k → Fin m → Bool :=
    fun j i => tables i (rs j i) ⟨0, hd⟩
  let xorB : Equiv.Perm (Fin k → Fin m → Bool) :=
    { toFun := fun p j i => p j i ^^ B j i
      invFun := fun p j i => p j i ^^ B j i
      left_inv := fun p => by
        funext j i
        simp
      right_inv := fun p => by
        funext j i
        simp }
  rw [show (fun tables : Fin m → BitString d → BitString d =>
        fun j i => (tables i (rs j i) ⟨0, hd⟩) ^^ B j i) = xorB ∘ eval0 from rfl, ← PMF.map_comp]
  suffices heval0 : (PMF.uniformOfFintype (Fin m → BitString d → BitString d)).map eval0 =
      PMF.uniformOfFintype (Fin k → Fin m → Bool) by
    rw [heval0, PMF.uniformOfFintype_map_equiv xorB]
  let shift (Δ : Fin k → Fin m → Bool) : Equiv.Perm (Fin m → BitString d → BitString d) :=
    { toFun := fun tables i x idx =>
        if idx.val = 0 then
          if h : ∃ j : Fin k, rs j i = x then tables i x idx ^^ Δ (Classical.choose h) i
          else tables i x idx
        else tables i x idx
      invFun := fun tables i x idx =>
        if idx.val = 0 then
          if h : ∃ j : Fin k, rs j i = x then tables i x idx ^^ Δ (Classical.choose h) i
          else tables i x idx
        else tables i x idx
      left_inv := fun tables => by
        funext i x idx
        by_cases h0 : idx.val = 0 <;> simp [h0]
        by_cases hex : ∃ j : Fin k, rs j i = x <;> simp [hex]
      right_inv := fun tables => by
        funext i x idx
        by_cases h0 : idx.val = 0 <;> simp [h0]
        by_cases hex : ∃ j : Fin k, rs j i = x <;> simp [hex] }
  have heval_shift (Δ : Fin k → Fin m → Bool) (tables : Fin m → BitString d → BitString d) :
      eval0 (shift Δ tables) = fun j i => eval0 tables j i ^^ Δ j i := by
    funext j i
    have hex : ∃ j' : Fin k, rs j' i = rs j i := ⟨j, rfl⟩
    have hch : Classical.choose hex = j := hinj i (Classical.choose_spec hex)
    simp only [eval0, shift, Equiv.coe_fn_mk, ↓reduceIte, hex, ↓reduceDIte, hch]
  refine pmf_eq_uniformOfFintype_of_const _ (fun _ _ => false) fun p => ?_
  conv_lhs => rw [← PMF.uniformOfFintype_map_equiv (shift p), PMF.map_comp]
  simp only [PMF.map_apply, Function.comp_def, heval_shift]
  congr 1
  funext tables
  have hiff : (p = fun j i => eval0 tables j i ^^ p j i) ↔
      (fun _ _ => false) = eval0 tables := by
    constructor
    · intro h
      funext j i
      have hji := congrFun (congrFun h j) i
      clear h
      cases h1 : eval0 tables j i <;> cases h2 : p j i <;> simp_all
    · intro h
      funext j i
      have := congrFun (congrFun h j) i
      simp [← this]
  simp [hiff]

/-- OTP hybrid experiment (Hop 2): replaces all honest-user ciphertexts (`i ∉ S`) with independent
uniform random bits `pads j i`, completely independent of the permuted Boneh–Shaw codebook bits
for `i ∉ S`. -/
private noncomputable def cfnOTPExperiment
    (family : List Bool → List Bool → List Bool) (n : ℕ → ℕ)
    (coalGen : ℕ → ProbComp (List Bool))
    (P : ℕ → List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool))
    (d : ℕ) : PMF Bool :=
  let m := n d
  let b := cfnBlockLen n d
  let k := (m + 1) * b
  (ProbComp.eval (coalGen d)).bind fun mask =>
    (PMF.uniformOfFintype (Fin m → BitString d)).bind fun sks =>
      (ProbComp.eval (Protocols.McEliece.samplePermList k d)).bind fun permOpt =>
        let perm := permOpt.getD (List.range k)
        (PMF.uniformOfFintype (Fin k → Fin m → BitString d)).bind fun rs =>
          (PMF.uniformOfFintype (Fin k → Fin m → Bool)).bind fun pads =>
            let cs : Fin k → List (List Bool) := fun j => List.ofFn fun i : Fin m =>
              List.ofFn (rs j i) ++
                [if mask.getD i.val false then
                  ((family (List.ofFn (sks i)) (List.ofFn (rs j i))).headD false) ^^
                    cfnCodebookBit b perm i.val j.val
                else pads j i]
            (ProbComp.eval (P d
              (coalitionView (maskToFinset m mask)
                (fun i => encodeUserKey m i.val (List.ofFn (sks i))))
              (List.ofFn cs))).map fun ans =>
              cfnFalseAccuseIndicator m b mask perm ans

/-- Law of the ideal multi-key PRF game on `cfnSoundnessDistinguisher` for `0 < d`, with all
randomness reordered so the uniform random functions appear inside the nonce draw. -/
private theorem eval_prfPolyMultiIdealGame_cfn
    (family : List Bool → List Bool → List Bool) (n : ℕ → ℕ)
    (coalGen : ℕ → ProbComp (List Bool))
    (P : ℕ → List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool))
    {d : ℕ} (hd : 0 < d) :
    let m := n d
    let b := cfnBlockLen n d
    let k := (m + 1) * b
    ProbComp.eval (prfPolyMultiIdealGame id id n
      (cfnSoundnessDistinguisher family n coalGen P) d) =
    (ProbComp.eval (coalGen d)).bind fun mask =>
      (PMF.uniformOfFintype (Fin m → BitString d)).bind fun sks =>
        (ProbComp.eval (Protocols.McEliece.samplePermList k d)).bind fun permOpt =>
          let perm := permOpt.getD (List.range k)
          (PMF.uniformOfFintype (Fin k → Fin m → BitString d)).bind fun rs =>
            ((PMF.uniformOfFintype (Fin m → BitString d → BitString d)).map
              (fun tables j i => (tables i (rs j i) ⟨0, hd⟩) ^^
                cfnCodebookBit b perm i.val j.val)).bind fun pads =>
              let cs : Fin k → List (List Bool) := fun j => List.ofFn fun i : Fin m =>
                List.ofFn (rs j i) ++
                  [if mask.getD i.val false then
                    ((family (List.ofFn (sks i)) (List.ofFn (rs j i))).headD false) ^^
                      cfnCodebookBit b perm i.val j.val
                  else pads j i]
              (ProbComp.eval (P d
                (coalitionView (maskToFinset m mask)
                  (fun i => encodeUserKey m i.val (List.ofFn (sks i))))
                (List.ofFn cs))).map fun ans =>
                cfnFalseAccuseIndicator m b mask perm ans := by
  let m := n d
  let b := cfnBlockLen n d
  let k := (m + 1) * b
  simp only [prfPolyMultiIdealGame, cfnSoundnessDistinguisher, id_eq, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbOracleComp.eval_run, ProbComp.eval_pure,
    ← OracleComp.evalWith_eq_interpret, OracleComp.evalWith_bind,
    ProbOracleComp.evalWith_sumHandler_unifOracle_sample, BitString.eval_sampleList,
    OracleComp.evalWith_pure, evalWith_cfnBuildCiphertexts_pure, PMF.pure_bind, pmf_norm]
  rw [PMF.bind_comm]
  congr 1
  funext mask
  rw [← BitString.uniformList_map_listRow_equiv (.refl (Fin m)) d, PMF.bind_comm]
  simp only [PMF.bind_map, Function.comp_def, Equiv.refl_apply]
  refine PMF.bind_congr_on_support _ _ _ fun localKeyWord _ => ?_
  rw [PMF.bind_comm]
  congr 1
  funext permOpt
  rw [← uniformList_map_curry_nonces k m d, PMF.bind_comm]
  simp only [PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun nonceWord _ => ?_
  congr 1
  funext tables
  have hlk_row (i : Fin m) : BitString.listRow d i.val localKeyWord =
      List.ofFn (BitString.ofList d (BitString.listRow d i.val localKeyWord)) :=
    (BitString.ofFn_ofList (BitString.length_listRow d i.val localKeyWord)).symm
  rw [cfnCoalitionViewFromWord_eq mask _ localKeyWord hlk_row]
  refine congrArg (PMF.map _) (congrArg ProbComp.eval (congrArg (P d _) ?_))
  congr 1
  funext j
  congr 1
  funext i
  simp only [Equiv.curry_apply, Function.curry_apply]
  rw [← listRow_nonce_eq_ofFn nonceWord j i]
  by_cases hm : mask.getD i.val false = true
  · simp only [ite_eq_left hm, ← hlk_row i]
    rfl
  · simp only [ite_eq_right hm, decodeMultiKeyRequest_encode, i.isLt,
      ↓reduceDIte, randomFunctionOracle, BitString.length_listRow, ↓reduceIte, Fin.eta]
    have hhead : (List.ofFn (tables i (BitString.ofList d
        (BitString.listRow d (j.val * m + i.val) nonceWord)))).headD false =
        tables i (BitString.ofList d (BitString.listRow d (finProdFinEquiv (j, i)).val nonceWord))
          ⟨0, hd⟩ := by
      have heval : (finProdFinEquiv (j, i)).val = j.val * m + i.val := by
        simp only [finProdFinEquiv, Equiv.coe_fn_mk]
        ring
      rw [heval]
      cases d with
      | zero => omega
      | succ d' => simp [List.ofFn_succ]
    rw [hhead]
    rfl

/-- **Hop 1 → 2**: the ideal multi-key PRF game success probability exceeds `cfnOTPExperiment` by
at most the nonce-collision probability `(n d : ℝ) * (cfnQueryCount n d : ℝ) ^ 2 / 2 ^ d`. -/
private theorem succProbability_prfPolyMultiIdealGame_le_otp
    (family : List Bool → List Bool → List Bool) (n : ℕ → ℕ)
    (coalGen : ℕ → ProbComp (List Bool))
    (P : ℕ → List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool))
    {d : ℕ} (hn : 1 ≤ n d) :
    (Game.succProbability
        (ProbComp.eval (prfPolyMultiIdealGame id id n
          (cfnSoundnessDistinguisher family n coalGen P) d)) : ℝ) ≤
      (Game.succProbability (cfnOTPExperiment family n coalGen P d) : ℝ) +
        (n d : ℝ) * (cfnQueryCount n d : ℝ) ^ 2 / (2 : ℝ) ^ d := by
  let m := n d
  let b := cfnBlockLen n d
  let k := (m + 1) * b
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h1 : (Game.succProbability (ProbComp.eval (prfPolyMultiIdealGame id id n
        (cfnSoundnessDistinguisher family n coalGen P) 0)) : ℝ) ≤ 1 := by
      exact_mod_cast Game.succProbability_le_one _
    have hm1 : (1 : ℝ) ≤ (n 0 : ℝ) := by exact_mod_cast hn
    have hk1 : (1 : ℝ) ≤ (cfnQueryCount n 0 : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos _) (one_le_cfnBlockLen hn)
    have hnn : (0 : ℝ) ≤ (Game.succProbability (cfnOTPExperiment family n coalGen P 0) : ℝ) :=
      NNReal.coe_nonneg _
    rw [pow_zero, div_one]
    nlinarith
  · have hclose : CloseTo
        (ProbComp.eval (prfPolyMultiIdealGame id id n
          (cfnSoundnessDistinguisher family n coalGen P) d))
        (cfnOTPExperiment family n coalGen P d)
        ((PMF.uniformOfFintype (Fin k → Fin m → BitString d)).toOuterMeasure
          {rs | ¬ ∀ i : Fin m, Function.Injective (fun j => rs j i)}) := by
      rw [eval_prfPolyMultiIdealGame_cfn family n coalGen P hd, cfnOTPExperiment]
      refine CloseTo.bind_right _ fun mask _ => CloseTo.bind_right _ fun sks _ =>
        CloseTo.bind_right _ fun permOpt _ => ?_
      let bad : Set (Fin k → Fin m → BitString d) :=
        {rs | ¬ ∀ i : Fin m, Function.Injective (fun j => rs j i)}
      let perm := permOpt.getD (List.range k)
      let contPads (rs : Fin k → Fin m → BitString d) (pads : Fin k → Fin m → Bool) : PMF Bool :=
        let cs : Fin k → List (List Bool) := fun j => List.ofFn fun i : Fin m =>
          List.ofFn (rs j i) ++
            [if mask.getD i.val false then
              ((family (List.ofFn (sks i)) (List.ofFn (rs j i))).headD false) ^^
                cfnCodebookBit b perm i.val j.val
            else pads j i]
        (ProbComp.eval (P d
          (coalitionView (maskToFinset m mask)
            (fun i => encodeUserKey m i.val (List.ofFn (sks i))))
          (List.ofFn cs))).map fun ans => cfnFalseAccuseIndicator m b mask perm ans
      intro E
      rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply,
        ← tsum_add]
      refine tsum_le_tsum fun rs => ?_
      by_cases hbad : rs ∈ bad
      · rw [Set.indicator_of_mem hbad]
        exact (mul_le_of_le_one_right zero_le (PMF.toOuterMeasure_le_one _ E)).trans le_add_self
      · rw [Set.indicator_of_notMem hbad, add_zero]
        exact le_of_eq (congrArg (fun ν : PMF (Fin k → Fin m → Bool) =>
          (PMF.uniformOfFintype (Fin k → Fin m → BitString d)) rs *
            (ν.bind (contPads rs)).toOuterMeasure E)
          (map_uniform_tables_eq_uniform_pads hd (not_not.mp hbad)
            (fun j i => cfnCodebookBit b perm i.val j.val)))
    have hE := hclose {true}
    rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hE
    ennreal_to_real at hE
    have hcoll := prob_not_injective_nonces_le k m d
    have hkq : (m : ℝ) * (k : ℝ) ^ 2 / (2 : ℝ) ^ d =
        (n d : ℝ) * (cfnQueryCount n d : ℝ) ^ 2 / (2 : ℝ) ^ d := rfl
    linarith [Game.coe_succProbability (ProbComp.eval (prfPolyMultiIdealGame id id n
        (cfnSoundnessDistinguisher family n coalGen P) d)),
      Game.coe_succProbability (cfnOTPExperiment family n coalGen P d)]

/-- Exact Boneh–Shaw fingerprinting reduction for fixed `(mask, sks)` under an ideal uniform
column permutation (used in Hop 2 → 3). -/
private theorem cfnOTP_idealPerm_le_bonehShaw
    (family : List Bool → List Bool → List Bool) {d m b : ℕ} (hb : 1 ≤ b)
    (P : List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool))
    (mask : List Bool) (sks : Fin m → BitString d) :
    let k := (m + 1) * b
    (((PMF.uniformOfFintype (Equiv.Perm (Fin k))).map fun π => some (permOfEquiv π)).bind
      fun permOpt =>
        let perm := permOpt.getD (List.range k)
        (PMF.uniformOfFintype (Fin k → Fin m → BitString d)).bind fun rs =>
          (PMF.uniformOfFintype (Fin k → Fin m → Bool)).bind fun pads =>
            let cs : Fin k → List (List Bool) := fun j => List.ofFn fun i : Fin m =>
              List.ofFn (rs j i) ++
                [if mask.getD i.val false then
                  ((family (List.ofFn (sks i)) (List.ofFn (rs j i))).headD false) ^^
                    cfnCodebookBit b perm i.val j.val
                else pads j i]
            (ProbComp.eval (P
              (coalitionView (maskToFinset m mask)
                (fun i => encodeUserKey m i.val (List.ofFn (sks i))))
              (List.ofFn cs))).map fun ans =>
              cfnFalseAccuseIndicator m b mask perm ans).toOuterMeasure {true} ≤
      ENNReal.ofReal ((m : ℝ) * Real.exp (-(b : ℝ) / (2 * (m : ℝ) ^ 2))) := by
  let k := (m + 1) * b
  set S := maskToFinset m mask
  let P_fp : (S → Fin k → Bool) → PMF (Fin k → Bool) := fun C_S =>
    (PMF.uniformOfFintype (Fin k → Fin m → BitString d)).bind fun rs =>
      (PMF.uniformOfFintype (Fin k → Fin m → Bool)).bind fun pads =>
        let cs : Fin k → List (List Bool) := fun j => List.ofFn fun i : Fin m =>
          List.ofFn (rs j i) ++
            [if hi : i ∈ S then
              ((family (List.ofFn (sks i)) (List.ofFn (rs j i))).headD false) ^^ C_S ⟨i, hi⟩ j
            else pads j i]
        (ProbComp.eval (P (coalitionView S (fun i => encodeUserKey m i.val (List.ofFn (sks i))))
          (List.ofFn cs))).map fun ans j => ans.getD j.val false
  refine le_of_eq_of_le ?_ ((ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _)
    (by positivity)).mpr ((bonehShawCode_isStronglySecure hb).soundness S P_fp))
  rw [PMF.bind_map, ← PMF.uniformOfFintype_map_equiv (Equiv.inv (Equiv.Perm (Fin k))),
    PMF.bind_map]
  simp only [FingerprintingCode.experiment, bonehShawCode, bonehShawGen_eq_map, PMF.bind_map,
    PMF.pure_map, PMF.bind_bind, P_fp, Function.comp_def, Option.getD_some,
    PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
  refine tsum_congr fun π => congrArg _ <| tsum_congr fun rs => congrArg _ <|
    tsum_congr fun pads => congrArg _ ?_
  have hcs :
      (List.ofFn fun j : Fin k => List.ofFn fun i : Fin m =>
        List.ofFn (rs j i) ++
          [if mask.getD i.val false then
            ((family (List.ofFn (sks i)) (List.ofFn (rs j i))).headD false) ^^
              cfnCodebookBit b (permOfEquiv ((Equiv.inv (Equiv.Perm (Fin k))) π)) i.val j.val
          else pads j i]) =
      (List.ofFn fun j : Fin k => List.ofFn fun i : Fin m =>
        List.ofFn (rs j i) ++
          [if hi : i ∈ S then
            ((family (List.ofFn (sks i)) (List.ofFn (rs j i))).headD false) ^^
              coalitionSubmatrix (permuteCodebookCols (bonehShawBaseMatrix m b) π) S ⟨i, hi⟩ j
          else pads j i]) := by
    refine congrArg List.ofFn (funext fun j => congrArg List.ofFn (funext fun i => ?_))
    have hbit :
        cfnCodebookBit b (permOfEquiv ((Equiv.inv (Equiv.Perm (Fin k))) π)) i.val j.val =
        permuteCodebookCols (bonehShawBaseMatrix m b) π i j := by
      simpa [Equiv.Perm.inv_def] using cfnCodebookBit_permOfEquiv π.symm i j
    by_cases hi : i ∈ S
    · simp only [ite_eq_left (Finset.mem_filter.mp hi).2, dite_eq_left hi, hbit,
        coalitionSubmatrix]
    · have hm : ¬ mask.getD i.val false = true := fun h =>
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      simp only [ite_eq_right hm, dite_eq_right hi]
  rw [hcs]
  refine toOuterMeasure_cfnFalseAccuse_eq mask
    (permOfEquiv ((Equiv.inv (Equiv.Perm (Fin k))) π)) _ _ _ fun ans => ?_
  have htr : bonehShawTraceFin m b (permOfEquiv ((Equiv.inv (Equiv.Perm (Fin k))) π))
        (fun j => ans.getD j.val false) =
      bonehShawTrace m b (permuteCodebookCols (bonehShawBaseMatrix m b) π)
        (fun j => ans.getD j.val false) := by
    simpa [Equiv.Perm.inv_def] using
      bonehShawTraceFin_permOfEquiv hb π.symm (fun j => ans.getD j.val false)
  simp only [Set.mem_ofPred_eq, htr, S]
  rfl

/-- **Hop 2 → 3**: `cfnOTPExperiment` has success probability at most
`(2⁻¹ : ℝ) ^ d + (n d : ℝ) * Real.exp (-((Nat.log 2 (d + 2) + 1 : ℝ) ^ 2))`, via
`closeTo_samplePermList_uniform` and `(bonehShawCode_isStronglySecure hb).soundness`. -/
private theorem succProbability_cfnOTP_le_bonehShaw_add_perm
    (family : List Bool → List Bool → List Bool) (n : ℕ → ℕ)
    (coalGen : ℕ → ProbComp (List Bool))
    (P : ℕ → List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool))
    {d : ℕ} (hn : 1 ≤ n d) :
    (Game.succProbability (cfnOTPExperiment family n coalGen P d) : ℝ) ≤
      (2⁻¹ : ℝ) ^ d + (n d : ℝ) * Real.exp (-((Nat.log 2 (d + 2) + 1 : ℝ) ^ 2)) := by
  let m := n d
  let b := cfnBlockLen n d
  let k := (m + 1) * b
  have hb : 1 ≤ b := one_le_cfnBlockLen hn
  let cont (mask : List Bool) (sks : Fin m → BitString d) (permOpt : Option (List ℕ)) : PMF Bool :=
    let perm := permOpt.getD (List.range k)
    (PMF.uniformOfFintype (Fin k → Fin m → BitString d)).bind fun rs =>
      (PMF.uniformOfFintype (Fin k → Fin m → Bool)).bind fun pads =>
        let cs : Fin k → List (List Bool) := fun j => List.ofFn fun i : Fin m =>
          List.ofFn (rs j i) ++
            [if mask.getD i.val false then
              ((family (List.ofFn (sks i)) (List.ofFn (rs j i))).headD false) ^^
                cfnCodebookBit b perm i.val j.val
            else pads j i]
        (ProbComp.eval (P d
          (coalitionView (maskToFinset m mask)
            (fun i => encodeUserKey m i.val (List.ofFn (sks i))))
          (List.ofFn cs))).map fun ans =>
          cfnFalseAccuseIndicator m b mask perm ans
  let idealPermExp : PMF Bool :=
    (ProbComp.eval (coalGen d)).bind fun mask =>
      (PMF.uniformOfFintype (Fin m → BitString d)).bind fun sks =>
        ((PMF.uniformOfFintype (Equiv.Perm (Fin k))).map fun π => some (permOfEquiv π)).bind
          (cont mask sks)
  have hclose : CloseTo (cfnOTPExperiment family n coalGen P d) idealPermExp
      ((2⁻¹ : ℝ≥0∞) ^ d) :=
    CloseTo.bind_right _ fun mask _ => CloseTo.bind_right _ fun sks _ =>
      (Protocols.McEliece.closeTo_samplePermList_uniform k d).bind_left (cont mask sks)
  have hstep1 := hclose {true}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hstep1
  ennreal_to_real at hstep1
  have hstep2 : (idealPermExp true).toReal ≤
      (m : ℝ) * Real.exp (-(b : ℝ) / (2 * (m : ℝ) ^ 2)) := by
    rw [← PMF.toOuterMeasure_apply_singleton,
      ← ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by positivity)]
    exact Probability.PMF.toOuterMeasure_bind_le _ _ {true} fun mask =>
      Probability.PMF.toOuterMeasure_bind_le _ _ {true} fun sks =>
        cfnOTP_idealPerm_le_bonehShaw family hb (P d) mask sks
  have hexp_eq : -(b : ℝ) / (2 * (m : ℝ) ^ 2) = -((Nat.log 2 (d + 2) + 1 : ℝ) ^ 2) := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    simp only [b, m, cfnBlockLen, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one]
    field_simp [hm0]
  rw [hexp_eq] at hstep2
  linarith [Game.coe_succProbability (cfnOTPExperiment family n coalGen P d)]

/-- Super-polynomial decay of `exp (-(⌊log₂(d + 2)⌋ + 1)²)`: negligible in `d`. -/
private theorem negligible_exp_neg_sq_log :
    Negligible (fun d => (Real.exp (-((Nat.log 2 (d + 2) + 1 : ℝ) ^ 2))).toNNReal) := by
  rw [Cslib.Crypto.negligible_iff_coe]
  intro c
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨max (2 ^ c) N, fun d hd => ?_⟩
  dsimp only
  rw [Real.dist_eq, sub_zero, Real.coe_toNNReal _ (Real.exp_pos _).le,
    abs_of_nonneg (by positivity)]
  have hd_ge_pow : 2 ^ c ≤ d := le_trans (le_max_left _ _) hd
  have hd_ge_N : N ≤ d := le_trans (le_max_right _ _) hd
  have hlog_ge_c : c + 1 ≤ Nat.log 2 (d + 2) + 1 := by
    have h1 : c ≤ Nat.log 2 (d + 2) :=
      (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
    omega
  have hlog_gt_ln : Real.log (d + 2 : ℝ) < (Nat.log 2 (d + 2) + 1 : ℝ) := by
    have hpow : (d + 2 : ℝ) < (2 : ℝ) ^ (Nat.log 2 (d + 2) + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) (d + 2)
    have hln := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow] at hln
    have hln2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hpos_k : (0 : ℝ) < (Nat.log 2 (d + 2) + 1 : ℝ) := by positivity
    have hcast :
        ((Nat.log 2 (d + 2) + 1 : ℕ) : ℝ) = (Nat.log 2 (d + 2) + 1 : ℝ) := by
      push_cast
      rfl
    rw [hcast] at hln
    nlinarith
  have hsq : ((c + 1 : ℕ) : ℝ) * Real.log (d + 2 : ℝ) ≤ (Nat.log 2 (d + 2) + 1 : ℝ) ^ 2 := by
    have hcR : ((c + 1 : ℕ) : ℝ) ≤ (Nat.log 2 (d + 2) + 1 : ℝ) := by exact_mod_cast hlog_ge_c
    nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (d + 2 : ℝ))]
  have hexp_le : Real.exp (-((Nat.log 2 (d + 2) + 1 : ℝ) ^ 2)) ≤
      1 / ((d + 2 : ℝ) ^ (c + 1)) := by
    calc Real.exp (-((Nat.log 2 (d + 2) + 1 : ℝ) ^ 2))
        ≤ Real.exp (-(((c + 1 : ℕ) : ℝ) * Real.log (d + 2 : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (Real.log (d + 2 : ℝ) * (-((c + 1 : ℕ) : ℝ))) := by ring_nf
      _ = ((d + 2 : ℝ) ^ (-((c + 1 : ℕ) : ℤ))) := by
          rw [← Real.rpow_def_of_pos (by positivity), ← Real.rpow_intCast]
          congr 1
          push_cast
          ring
      _ = 1 / ((d + 2 : ℝ) ^ (c + 1)) := by rw [zpow_neg, zpow_natCast, one_div]
  have hdc : (d : ℝ) ^ c ≤ (d + 2 : ℝ) ^ c :=
    pow_le_pow_left₀ (by positivity) (by linarith) c
  have hbound : (d : ℝ) ^ c * Real.exp (-((Nat.log 2 (d + 2) + 1 : ℝ) ^ 2)) ≤
      1 / (d + 2 : ℝ) := by
    calc (d : ℝ) ^ c * Real.exp (-((Nat.log 2 (d + 2) + 1 : ℝ) ^ 2))
        ≤ (d + 2 : ℝ) ^ c * (1 / ((d + 2 : ℝ) ^ (c + 1))) :=
          mul_le_mul hdc hexp_le (by positivity) (by positivity)
      _ = 1 / (d + 2 : ℝ) := by
          rw [pow_succ]
          field_simp [show (d + 2 : ℝ) ≠ 0 by positivity]
  have hlt_eps : 1 / (d + 2 : ℝ) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    have h2 : (N : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_N
    nlinarith
  exact lt_of_le_of_lt hbound hlt_eps

private theorem negligible_inv_two_pow : Negligible (fun d => ((2⁻¹ : ℝ≥0) ^ d)) := by
  rw [Cslib.Crypto.negligible_iff_coe]
  intro c
  have h : (fun d : ℕ => (d : ℝ) ^ c * (((2⁻¹ : ℝ≥0) ^ d : ℝ≥0) : ℝ)) =
      fun d : ℕ => (d : ℝ) ^ c * (2⁻¹ : ℝ) ^ d := by
    funext d
    push_cast
    rfl
  rw [h]
  exact tendsto_pow_const_mul_const_pow_of_lt_one c (by norm_num) (by norm_num)

private theorem cfn_completeness_negligible
    (family : List Bool → List Bool → List Bool) {n : ℕ → ℕ} (hn_pos : ∀ d, 1 ≤ n d)
    (coalGen : ℕ → ProbComp (List Bool))
    (P : ℕ → List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool)) :
    Negligible fun d =>
      (((ProbComp.eval (coalGen d)).bind fun mask =>
        ((cfnUniformTraitorTracing family n).scheme d).statefulExperiment
          ((cfnUniformTraitorTracing family n).tracer d)
          (maskToFinset ((cfnUniformTraitorTracing family n).userCount d) mask)
          (uniformPirateToFin (P d)
            (maskToFinset ((cfnUniformTraitorTracing family n).userCount d) mask))
        |>.map fun o => (mask, o)).toOuterMeasure
        {p | IsCooperative ((cfnUniformTraitorTracing family n).scheme d).enc
          p.2.bk p.2.ciphertexts p.2.answers ∧ p.2.accused = none}).toNNReal := by
  have hzero : (fun d => (((ProbComp.eval (coalGen d)).bind fun mask =>
      ((cfnUniformTraitorTracing family n).scheme d).statefulExperiment
        ((cfnUniformTraitorTracing family n).tracer d)
        (maskToFinset ((cfnUniformTraitorTracing family n).userCount d) mask)
        (uniformPirateToFin (P d)
          (maskToFinset ((cfnUniformTraitorTracing family n).userCount d) mask))
      |>.map fun o => (mask, o)).toOuterMeasure
      {p | IsCooperative ((cfnUniformTraitorTracing family n).scheme d).enc
        p.2.bk p.2.ciphertexts p.2.answers ∧ p.2.accused = none}).toNNReal) = fun _ => 0 := by
    funext d
    change (((ProbComp.eval (coalGen d)).bind fun mask =>
        (((cfnScheme family d (n d)).statefulExperiment
          (cfnTracer family d (n d) (cfnBlockLen n d)) (maskToFinset (n d) mask)
          (uniformPirateToFin (P d) (maskToFinset (n d) mask))).map fun o => (mask, o))
        ).toOuterMeasure
        {p | IsCooperative (cfnScheme family d (n d)).enc p.2.bk p.2.ciphertexts p.2.answers ∧
          p.2.accused = none}).toNNReal = 0
    have h0 : ((ProbComp.eval (coalGen d)).bind fun mask =>
        (((cfnScheme family d (n d)).statefulExperiment
          (cfnTracer family d (n d) (cfnBlockLen n d)) (maskToFinset (n d) mask)
          (uniformPirateToFin (P d) (maskToFinset (n d) mask))).map fun o => (mask, o))
        ).toOuterMeasure
        {p | IsCooperative (cfnScheme family d (n d)).enc p.2.bk p.2.ciphertexts p.2.answers ∧
          p.2.accused = none} = 0 := by
      rw [PMF.toOuterMeasure_bind_apply, tsum_eq_zero_iff]
      intro mask
      rw [PMF.toOuterMeasure_map_apply]
      have hcomp0 := cfn_statefulCompletenessFailure_eq_zero family (d := d) (hn_pos d)
        (one_le_cfnBlockLen (hn_pos d)) (maskToFinset (n d) mask)
        (uniformPirateToFin (P d) (maskToFinset (n d) mask))
      unfold TraitorTracingScheme.statefulCompletenessFailure at hcomp0
      have heq0 : ((cfnScheme family d (n d)).statefulExperiment
          (cfnTracer family d (n d) (cfnBlockLen n d)) (maskToFinset (n d) mask)
          (uniformPirateToFin (P d) (maskToFinset (n d) mask))).toOuterMeasure
          {o | IsCooperative (cfnScheme family d (n d)).enc o.bk o.ciphertexts o.answers ∧
            o.accused = none} = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hcomp0 |>.resolve_right (PMF.toOuterMeasure_ne_top _ _)
      simp only [Set.preimage_ofPred_eq, heq0, mul_zero]
    rw [h0, ENNReal.toNNReal_zero]
  rw [hzero, Cslib.Crypto.negligible_iff_coe]
  intro c
  simp

private theorem cfn_soundness_negligible
    {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family)
    {n : ℕ → ℕ} (hn_poly : ComputableInPolyTime n encUnary encUnary) (hn_pos : ∀ d, 1 ≤ n d)
    {coalGen : ℕ → ProbComp (List Bool)} (hcoal : IsPPTOn encUnary encBits coalGen)
    {P : ℕ → List (Option (List Bool)) → List (List (List Bool)) → ProbComp (List Bool)}
    (hP : IsPPTOn (encStatefulPirateInput (encList encBits)) encBits (fun x => P x.1 x.2.1 x.2.2)) :
    Negligible fun d =>
      (((ProbComp.eval (coalGen d)).bind fun mask =>
        ((cfnUniformTraitorTracing family n).scheme d).statefulExperiment
          ((cfnUniformTraitorTracing family n).tracer d)
          (maskToFinset ((cfnUniformTraitorTracing family n).userCount d) mask)
          (uniformPirateToFin (P d)
            (maskToFinset ((cfnUniformTraitorTracing family n).userCount d) mask))
        |>.map fun o => (mask, o)).toOuterMeasure
        {p | ∃ i ∉ maskToFinset ((cfnUniformTraitorTracing family n).userCount d) p.1,
          p.2.accused = some i}).toNNReal := by
  let D := cfnSoundnessDistinguisher family n coalGen P
  have hprf_neg := hprf.multiKey (by polytime) hn_poly D
    (isOraclePPT_cfnSoundnessDistinguisher hprf.polyTime hn_poly hcoal hP)
  have hn_pb := polynomiallyBounded_of_unaryPolyTime hn_poly
  have hk_pb := polynomiallyBounded_of_unaryPolyTime (computableInPolyTime_cfnQueryCount hn_poly)
  have hcoll_neg : Negligible (fun d =>
      ((n d * (cfnQueryCount n d) ^ 2 : ℕ) : ℝ≥0) * ((2⁻¹ : ℝ≥0) ^ d)) :=
    negligible_inv_two_pow.polynomiallyBounded_mul (by fun_prop)
  have hbs_neg : Negligible (fun d =>
      (n d : ℝ≥0) * (Real.exp (-((Nat.log 2 (d + 2) + 1 : ℝ) ^ 2))).toNNReal) :=
    negligible_exp_neg_sq_log.polynomiallyBounded_mul hn_pb
  refine negligible_of_le
    (hprf_neg.add_fun (hcoll_neg.add_fun (negligible_inv_two_pow.add_fun hbs_neg))) fun d => ?_
  rw [← NNReal.coe_le_coe]
  have h0 := succProbability_prfPolyMultiRealGame_cfn family n coalGen P d
  have h1 := succProbability_prfPolyMultiIdealGame_le_otp family n coalGen P (hn_pos d)
  have h2 := succProbability_cfnOTP_le_bonehShaw_add_perm family n coalGen P (hn_pos d)
  have hadv : (Game.succProbability (ProbComp.eval (prfPolyMultiRealGame id n family D d)) : ℝ) ≤
      (Game.succProbability (ProbComp.eval (prfPolyMultiIdealGame id id n D d)) : ℝ) +
        (Game.advantage (ProbComp.eval (prfPolyMultiRealGame id n family D d))
          (ProbComp.eval (prfPolyMultiIdealGame id id n D d)) : ℝ) := by
    have := le_abs_self
      ((Game.succProbability (ProbComp.eval (prfPolyMultiRealGame id n family D d)) : ℝ) -
        (Game.succProbability (ProbComp.eval (prfPolyMultiIdealGame id id n D d)) : ℝ))
    rw [← Game.coe_advantage] at this
    linarith
  change ((((ProbComp.eval (coalGen d)).bind fun mask =>
      ((cfnScheme family d (n d)).statefulExperiment
        (cfnTracer family d (n d) (cfnBlockLen n d)) (maskToFinset (n d) mask)
        (uniformPirateToFin (P d) (maskToFinset (n d) mask))).map fun o => (mask, o)
      ).toOuterMeasure
      {p | ∃ i ∉ maskToFinset (n d) p.1, p.2.accused = some i}).toNNReal : ℝ) ≤ _
  rw [← h0]
  calc (Game.succProbability (ProbComp.eval (prfPolyMultiRealGame id n family D d)) : ℝ)
      ≤ (Game.succProbability (ProbComp.eval (prfPolyMultiIdealGame id id n D d)) : ℝ) +
          (Game.advantage (ProbComp.eval (prfPolyMultiRealGame id n family D d))
            (ProbComp.eval (prfPolyMultiIdealGame id id n D d)) : ℝ) := hadv
    _ ≤ (Game.succProbability (cfnOTPExperiment family n coalGen P d) : ℝ) +
          (n d : ℝ) * (cfnQueryCount n d : ℝ) ^ 2 / (2 : ℝ) ^ d +
          (Game.advantage (ProbComp.eval (prfPolyMultiRealGame id n family D d))
            (ProbComp.eval (prfPolyMultiIdealGame id id n D d)) : ℝ) := by linarith [h1]
    _ ≤ ((2⁻¹ : ℝ) ^ d + (n d : ℝ) * Real.exp (-((Nat.log 2 (d + 2) + 1 : ℝ) ^ 2))) +
          (n d : ℝ) * (cfnQueryCount n d : ℝ) ^ 2 / (2 : ℝ) ^ d +
          (Game.advantage (ProbComp.eval (prfPolyMultiRealGame id n family D d))
            (ProbComp.eval (prfPolyMultiIdealGame id id n D d)) : ℝ) := by linarith [h2]
    _ = _ := by
        simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
          NNReal.coe_inv, NNReal.coe_ofNat, Real.coe_toNNReal _ (Real.exp_pos _).le,
          Nat.cast_mul, Nat.cast_pow, inv_pow, div_eq_mul_inv]
        ring

/-- **Chor–Fiat–Naor + Boneh–Shaw traitor tracing from any uniform PRF**
([Vadhan2016, §6.1, Theorem 6.4, pp. 52–53]): if `family` is a uniform `PseudorandomFunction` and
`n` is unary polynomial-time with `1 ≤ n d`, then `cfnUniformTraitorTracing family n` is
strongly stateful-pirate secure (`IsStronglyStatefulSecure`) with `cfnQueryCount n d =
(n d + 1) * 2 * (n d)² * (⌊log₂(d + 2)⌋ + 1)² = Õ(n(d)³ · (log d)²)` queries. -/
theorem cfn_isUniformStronglyStatefulSecure
    {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family)
    {n : ℕ → ℕ} (hn_poly : ComputableInPolyTime n encUnary encUnary) (hn_pos : ∀ d, 1 ≤ n d) :
    (cfnUniformTraitorTracing family n).IsStronglyStatefulSecure where
  completeness coalGen _ P _ := cfn_completeness_negligible family hn_pos coalGen P
  soundness _ hcoal _ hP := cfn_soundness_negligible hprf hn_poly hn_pos hcoal hP

/-- **[Vadhan2016, §6.1, Theorem 6.4, pp. 52–53]** (Boneh–Shaw instantiation from uniform one-way
functions): assuming the existence of a uniform one-way function `f`, for every unary
polynomial-time user schedule `n` with `1 ≤ n d`, there exists a uniform strongly stateful-pirate
secure traitor-tracing scheme `U` with `U.userCount = n`,
`U.queryCount d = (n d + 1) * 2 * (n d)² * (⌊log₂(d + 2)⌋ + 1)² = Õ(n(d)³ · (log d)²)`
ciphertext queries, and a uniform polynomial-time decryption algorithm `dec`.

Note: this instantiates the fingerprinting code in Theorem 6.4 with the formalized Boneh–Shaw code
(`bonehShawCode`, query count `Õ(n³ · (log d)²)`) rather than Tardos's `Õ(n²)` code, and prefixes
each user's `d`-bit PRF key with its `(⌊log₂(n(d) + 1)⌋ + 1)`-bit user index. -/
theorem exists_uniformStatefulTraitorTracing_of_oneWay
    {f : List Bool → List Bool} (hf : OneWay f)
    {n : ℕ → ℕ} (hn_poly : ComputableInPolyTime n encUnary encUnary) (hn_pos : ∀ d, 1 ≤ n d) :
    ∃ (U : UniformStatefulTraitorTracing (List (List Bool)) (encList encBits)),
      U.userCount = n ∧
      U.queryCount = cfnQueryCount n ∧
      ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) => (U.scheme x.1).dec x.2.1 x.2.2)
        (encProd encUnary (encProd encBits (encList encBits))) encBool ∧
      U.IsStronglyStatefulSecure := by
  obtain ⟨family, hprf⟩ := hf.exists_pseudorandomFunction
  exact ⟨cfnUniformTraitorTracing family n, rfl, rfl,
    computableInPolyTime_cfnDec hprf.polyTime hn_poly,
    cfn_isUniformStronglyStatefulSecure hprf hn_poly hn_pos⟩

end Theorem64Construction

/-! ### 5. Corollary 6.6: Computational Lower Bound for Counting Queries under DP -/

section Corollary66

/-- **[Vadhan2016, §6.1, Corollary 6.6, p. 53]** (general answer representation): assuming a
uniform one-way function `f`, for every unary polynomial-time dataset size `n` with `1 ≤ n d`,
there is a family of uniformly polynomial-time evaluable predicate queries `evalQ` (ciphertext
descriptions `List (List Bool)` evaluated via `cfnDec`) such that no uniform strict-PPT
`(1, 1 / (10 * n(d)))`-differentially private mechanism can answer
`cfnQueryCount (fun d => n d + 1) d = Õ(n(d)³ · (log d)²)` counting queries simultaneously within
error `< 1 / 2` with failure probability `≤ 1 / 10`. -/
theorem not_isPPT_dp_countingQueries_of_oneWay
    {f : List Bool → List Bool} (hf : OneWay f)
    {n : ℕ → ℕ} (hn_poly : ComputableInPolyTime n encUnary encUnary) (hn_pos : ∀ d, 1 ≤ n d)
    {Answer : Type} {encAns : Answer ↪ List Bool}
    {valAns : Answer → ℝ} {roundAns : Answer → Bool}
    (hround_poly : ComputableInPolyTime roundAns encAns encBool)
    (hround_false : ∀ a, |valAns a| < 1 / 2 → roundAns a = false)
    (hround_true : ∀ a, |valAns a - 1| < 1 / 2 → roundAns a = true) :
    ∃ (evalQ : ℕ → List (List Bool) → List Bool → Bool),
      ComputableInPolyTime
        (fun x : ℕ × List (List Bool) × List Bool => evalQ x.1 x.2.1 x.2.2)
        (encProd encUnary (encProd (encList encBits) encBits)) encBool ∧
      ¬ ∃ M : ℕ → List (List Bool) → List (List (List Bool)) → ProbComp (List Answer),
        IsPPTOn (encProd encUnary (encProd (encList encBits) (encList (encList encBits))))
          (encList encAns) (fun x => M x.1 x.2.1 x.2.2) ∧
        (∀ d (qs : Fin (cfnQueryCount (fun d => n d + 1) d) → List (List Bool)),
          DifferentiallyPrivate HammingAdjacent
            (fun x : Fin (n d) → List Bool => ProbComp.eval (M d (List.ofFn x) (List.ofFn qs)))
            1 (ENNReal.ofReal (1 / (10 * (n d : ℝ))))) ∧
        (∀ d (x : Fin (n d) → List Bool)
          (qs : Fin (cfnQueryCount (fun d => n d + 1) d) → List (List Bool)),
          ((ProbComp.eval (M d (List.ofFn x) (List.ofFn qs))).toOuterMeasure
            {ans | ans.length < cfnQueryCount (fun d => n d + 1) d ∨
              ∃ j : Fin (cfnQueryCount (fun d => n d + 1) d),
                ∀ hj : j.val < ans.length, 1 / 2 ≤
                  |valAns (ans[j.val]) -
                    countingQueryVec (fun j key => evalQ d (qs j) key) x j|}).toReal ≤
            1 / 10) := by
  have hn1_poly : ComputableInPolyTime (fun d => n d + 1) encUnary encUnary :=
    hn_poly.unary_add' (.const 1)
  obtain ⟨U, hU_users, hU_queries, hU_dec, hU_sec⟩ :=
    exists_uniformStatefulTraitorTracing_of_oneWay hf hn1_poly
      (fun d => Nat.succ_le_succ (Nat.zero_le _))
  refine ⟨fun d q key => (U.scheme d).dec key q, ?_, ?_⟩
  · exact hU_dec.comp (by polytime : ComputableInPolyTime
      (fun x : ℕ × List (List Bool) × List Bool => (x.1, x.2.2, x.2.1))
      (encProd encUnary (encProd (encList encBits) encBits))
      (encProd encUnary (encProd encBits (encList encBits))))
  · have hnot := not_isPPT_dp_countingQueries_of_uniformStronglyStatefulSecure hU_sec
      hn_poly hn_pos (fun d => congrFun hU_users d)
      (evalQ := fun d q key => (U.scheme d).dec key q)
      (compile := fun _ c => c) (by polytime) (fun _ _ _ => rfl)
      hround_poly hround_false hround_true (by norm_num : (1 / 10 : ℝ) < 9 / 10)
    rw [hU_queries] at hnot
    exact hnot

/-- **[Vadhan2016, §6.1, Corollary 6.6, p. 53]** (concrete binary-rational answer encoding
`ℤ × ℕ` interpreted as `a.1 / a.2`): assuming a uniform one-way function `f`, no uniform
strict-PPT `(1, 1 / (10 * n(d)))`-DP mechanism can answer `Õ(n(d)³ · (log d)²)` efficiently
evaluable counting queries simultaneously within `< 1 / 2` with failure probability `≤ 1 / 10`. -/
theorem not_isPPT_dp_countingQueries_rat_of_oneWay
    {f : List Bool → List Bool} (hf : OneWay f)
    {n : ℕ → ℕ} (hn_poly : ComputableInPolyTime n encUnary encUnary) (hn_pos : ∀ d, 1 ≤ n d) :
    ∃ (evalQ : ℕ → List (List Bool) → List Bool → Bool),
      ComputableInPolyTime
        (fun x : ℕ × List (List Bool) × List Bool => evalQ x.1 x.2.1 x.2.2)
        (encProd encUnary (encProd (encList encBits) encBits)) encBool ∧
      ¬ ∃ M : ℕ → List (List Bool) → List (List (List Bool)) → ProbComp (List (ℤ × ℕ)),
        IsPPTOn (encProd encUnary (encProd (encList encBits) (encList (encList encBits))))
          (encList (encProd encIntBin encNat)) (fun x => M x.1 x.2.1 x.2.2) ∧
        (∀ d (qs : Fin (cfnQueryCount (fun d => n d + 1) d) → List (List Bool)),
          DifferentiallyPrivate HammingAdjacent
            (fun x : Fin (n d) → List Bool => ProbComp.eval (M d (List.ofFn x) (List.ofFn qs)))
            1 (ENNReal.ofReal (1 / (10 * (n d : ℝ))))) ∧
        (∀ d (x : Fin (n d) → List Bool)
          (qs : Fin (cfnQueryCount (fun d => n d + 1) d) → List (List Bool)),
          ((ProbComp.eval (M d (List.ofFn x) (List.ofFn qs))).toOuterMeasure
            {ans | ans.length < cfnQueryCount (fun d => n d + 1) d ∨
              ∃ j : Fin (cfnQueryCount (fun d => n d + 1) d),
                ∀ hj : j.val < ans.length, 1 / 2 ≤
                  |ratAnswerVal (ans[j.val]) -
                    countingQueryVec (fun j key => evalQ d (qs j) key) x j|}).toReal ≤
            1 / 10) :=
  not_isPPT_dp_countingQueries_of_oneWay hf hn_poly hn_pos computableInPolyTime_roundRatAnswer
    (fun _ => roundRatAnswer_of_abs_lt_half) (fun _ => roundRatAnswer_of_abs_sub_one_lt_half)

end Corollary66

/-! ### 6. Inline Non-Vacuous Positive and Falsification Witnesses -/

section Witnesses

/-- Positive witness: `cfnScheme` satisfies `IsCorrect` and `cfnTracer` has zero completeness
failure at `n = 2, d = 2, b = 1` with strict nonempty coalition `S = {0}`. -/
private example :
    (cfnScheme (fun _ _ => [false, false]) 2 2).IsCorrect ∧
      (cfnScheme (fun _ _ => [false, false]) 2 2).statefulCompletenessFailure
        (cfnTracer (fun _ _ => [false, false]) 2 2 1) {0}
        (fun kS cs => PMF.pure fun j =>
          (cfnScheme (fun _ _ => [false, false]) 2 2).dec
            (kS ⟨0, Finset.mem_singleton_self 0⟩) (cs j)) = 0 :=
  ⟨cfnScheme_isCorrect _ 2 2,
    cfn_statefulCompletenessFailure_eq_zero _ (by decide) (by decide) _ _⟩

/-- Falsification witness for `IsUsefulDecryptor`: the constant-`false` decryptor is not useful
for `cfnScheme` at `n = 2, d = 1`. -/
private example :
    ¬ IsUsefulDecryptor (cfnScheme (fun _ _ => [false]) 1 2).enc
      (fun _ => [false]) (fun _ => false) := by
  intro h
  have htrue := h true
  have hct : List.ofFn (fun _ : Fin 2 => [false, true]) ∈
      ((cfnScheme (fun _ _ => [false]) 1 2).enc (fun _ => [false]) true).support := by
    rw [cfnScheme, PMF.mem_support_map_iff]
    exact ⟨fun _ _ => false, (PMF.mem_support_iff _ _).mpr (by simp), rfl⟩
  have h1 := htrue _ hct
  simp at h1

/-- Falsification witness for `IsCooperative`: a constant-`false` pirate answer vector is not
cooperative on a valid encryption of `true`. -/
private example :
    ¬ IsCooperative (cfnScheme (fun _ _ => [false]) 1 2).enc
      (fun _ => [false]) (fun _ : Fin 1 => List.ofFn (fun _ : Fin 2 => [false, true]))
      (fun _ => false) := by
  intro h
  have hct : List.ofFn (fun _ : Fin 2 => [false, true]) ∈
      ((cfnScheme (fun _ _ => [false]) 1 2).enc (fun _ => [false]) true).support := by
    rw [cfnScheme, PMF.mem_support_map_iff]
    exact ⟨fun _ _ => false, (PMF.mem_support_iff _ _).mpr (by simp), rfl⟩
  have hfalse := h 0 true hct
  simp at hfalse

/-- Falsification witness for `statefulTraceFailure`: an always-`none` tracer fails with
probability `1` against an honest coalition decryptor at `n = 2, d = 1, k = 1`. -/
private example :
    let tts := cfnScheme (fun _ _ => [false]) 1 2
    let badTracer : StatefulTracer 2 1 (Fin 2 → List Bool) (List (List Bool)) Unit :=
      { traceQuery := fun bk => (tts.enc bk true).map fun ct => ((), fun _ => ct)
        traceFinish := fun _ _ => PMF.pure none }
    tts.statefulTraceFailure badTracer {0}
      (fun kS cs => PMF.pure fun j =>
        tts.dec (kS ⟨0, Finset.mem_singleton_self 0⟩) (cs j)) = 1 := by
  intro tts badTracer
  unfold TraitorTracingScheme.statefulTraceFailure
  let μ := tts.statefulExperiment badTracer {0}
      (fun kS cs => PMF.pure fun j => tts.dec (kS ⟨0, Finset.mem_singleton_self 0⟩) (cs j))
  have h1 : μ.toOuterMeasure
      {o | IsCooperative tts.enc o.bk o.ciphertexts o.answers ∧
        ∀ i ∈ ({0} : Finset (Fin 2)), o.accused ≠ some i} = 1 := by
    rw [← μ.tsum_coe, PMF.toOuterMeasure_apply]
    refine tsum_congr fun o => ?_
    by_cases ho : o ∈ μ.support
    · refine Set.indicator_of_mem ?_ _
      unfold μ TraitorTracingScheme.statefulExperiment badTracer at ho
      rw [PMF.mem_support_bind_iff] at ho
      obtain ⟨⟨keys, bk, tk⟩, hgen, ho⟩ := ho
      rw [PMF.mem_support_bind_iff] at ho
      obtain ⟨⟨_, cs⟩, htrq, ho⟩ := ho
      rw [PMF.mem_support_bind_iff] at ho
      obtain ⟨w, hw, ho⟩ := ho
      obtain ⟨acc, hacc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
      rw [PMF.mem_support_pure_iff] at hw hacc
      refine ⟨fun j m hct => ?_, fun _ _ h => by cases hacc.symm.trans h⟩
      rw [hw]
      exact cfnScheme_isCorrect _ 1 2 keys bk tk hgen 0 m (cs j) hct
    · have h0 : μ o = 0 := by simpa [PMF.mem_support_iff] using ho
      simp [h0]
  rw [h1, ENNReal.toReal_one]

/-- Positive witness: `statelessTraceFailure_le_statefulTraceFailure` and rational rounding
(`roundRatAnswer_of_abs_lt_half` / `roundRatAnswer_of_abs_sub_one_lt_half`) agree on concrete
inputs `(1, 4)` and `(3, 4)`. -/
private example :
    roundRatAnswer (1, 4) = false ∧ roundRatAnswer (3, 4) = true :=
  ⟨roundRatAnswer_of_abs_lt_half (by norm_num [ratAnswerVal]),
    roundRatAnswer_of_abs_sub_one_lt_half (by norm_num [ratAnswerVal])⟩

end Witnesses

end Cslib.Privacy
