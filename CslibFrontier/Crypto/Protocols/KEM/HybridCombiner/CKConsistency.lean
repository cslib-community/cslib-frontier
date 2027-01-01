/-
Copyright (c) 2027 Nick Sullivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick Sullivan
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Frameworks
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support

/-!
# Consistency-Hop Necessity and Explicit-Rejection Separations in `CK`

In the PQ-secure IND-CCA2 reduction for the `CK` (`C2PRI`) hybrid KEM combiner
([ConnollyBarnesGrubbs2026], Sections 5.6, 6.2.1, and PR `#130` Sections 5.7 and 6.4.1, commits
`7f5e2c605c22` and `f66e61012992`; see also
`CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.CKINDCCA2`), the reduction answers post-challenge
decapsulation queries `⟨ct_PQ*, ct_T⟩` (with `ct_T ≠ ct_T*`) by substituting the challenge PQ shared
secret `ss_PQ*` in place of `kemPQ.decaps dk_PQ ct_PQ*`. Under exact (`δ = 0`) correctness
`kemPQ.Correct`, this substitution is distributionally exact. When `kemPQ` can fail on honest
encapsulations, however, real `ckDecapsExpanded` and the `ss_PQ*`-substituted simulated oracle
diverge in two structurally distinct regimes that this module separates cleanly:

1. **Keygen-averaged 1-query explicit-rejection IND-CCA distinguisher (zero `ss_PQ*` access, zero
   combiner injectivity)**: whenever `kemPQ` can explicitly reject (`kemPQ.decaps dk_PQ ct_PQ* =
   none`) while `kemTrad` decapsulates a distinct traditional ciphertext `ct_T ≠ ct_T*` cleanly
   (`some ss_T`), the explicit 1-query oracle distinguisher `ckExplicitRejectDistinguisher ct_T`
   (`IsQueryBounded 1`) receives only `(ek_PQ, ct_PQ*)` (never `ss_PQ*` or `dk_PQ`), queries the
   challenge-excluding hybrid decapsulation oracle once on `⟨ct_PQ*, ct_T⟩`, and tests `.isNone`.
   Averaging over `(ek_PQ, dk_PQ) ← kemPQ.generateKeyPair` and `(ct_PQ*, ss_PQ*) ← kemPQ.encaps
   ek_PQ` (matching `KEM.DeltaCorrect`), its exact distinguishing advantage equals the
   keygen-averaged explicit-rejection probability
   `Experiment.succProbability (pqExplicitRejectExperiment kemPQ)` for **every** `kdf ∘ fmt` (even
   constant `kdf`), whereas under `kemPQ.Correct` every adaptive oracle distinguisher has identical
   real and simulated output distributions (`advantage = 0`).
2. **Fixed-key, `ss_PQ*`-aware oracle-consistency discrepancy (covering wrong-key mismatch)**: for
   implicit-rejection or wrong-key failures (`kemPQ.decaps dk_PQ ct_PQ = some ssWrong` with
   `ssWrong ≠ ss_PQ`), the `.isNone` distinguisher sees advantage `0`. Detecting wrong-key
   discrepancies at a fixed hybrid secret key `sk` via `ckOracleDiscrepancyRealGame` vs.
   `ckOracleDiscrepancySimGame` is a fixed-key, `ss_PQ*`-aware oracle-consistency check (not an
   IND-CCA adversary and not keygen-averaged `δ_PQ`) and genuinely requires injectivity
   `Function.Injective (fun ssP => kdf (fmt ⟨ssP, ssT, ctT, sk.pkTrad, label⟩))`.

Inline `section NonVacuity` examples witness: (i) keygen-averaged explicit-rejection IND-CCA
advantage `1 / 2` under a constant `kdf` (confirming neither `ss_PQ*` access nor injectivity is
needed); (ii) `advantage = 0` when querying the forbidden challenge ciphertext `ct_T = ct_T*`;
(iii) wrong-key mismatch giving `1 / 2` fixed-key discrepancy under injective `kdf ∘ fmt` yet `0`
under constant `kdf`, while explicit rejection still gives `1 / 2` under the same constant `kdf`;
and (iv) the deterministic explicit-rejection `.isNone` separation.

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckDecapsSubstituted`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckDecapsSimulated`: `ss_PQ*`-substituted branch and
  full simulated `CK` decapsulation oracle for the IND-CCA consistency hop.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.pqExplicitRejectExperiment`: keygen-averaged PQ
  explicit-rejection experiment over `kemPQ.generateKeyPair` and `kemPQ.encaps`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckExplicitRejectDistinguisher`: 1-query IND-CCA
  distinguisher receiving only `(ek_PQ, ct_PQ*)` (no `ss_PQ*` access) and testing `.isNone` on
  `⟨ct_PQ*, ct_T⟩`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckConsistencyIndCCARealGame`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckConsistencyIndCCASimGame`: keygen-averaged
  challenge-excluding IND-CCA consistency-hop experiments parameterized by an adaptive oracle
  distinguisher.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.pqFixedKeyDecapsFailureExperiment`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckOracleDiscrepancyRealGame`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckOracleDiscrepancySimGame`: fixed-key PQ failure
  experiment and fixed-key, `ss_PQ*`-aware oracle-consistency discrepancy experiments.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckDecapsExpanded_explicitReject_ne_substituted`:
  deterministic unconditional `.isNone` separation on explicit PQ rejection (no injectivity).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckDecapsExpanded_ne_substituted_of_pq_failure`:
  deterministic disagreement covering both explicit rejection and wrong-key combiner mismatch.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.eval_ckConsistencyIndCCA_eq_of_correct`:
  under exact `kemPQ.Correct`, real and simulated IND-CCA consistency games have identical
  distributions for every adaptive oracle distinguisher.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.isQueryBounded_one_ckExplicitRejectDistinguisher`:
  `ckExplicitRejectDistinguisher` makes at most 1 hybrid decapsulation query.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.succProbability_pqExplicitReject_toComponentKEM_le`:
  keygen-averaged explicit-rejection probability is bounded by `KEM.decapsFailExperiment` (and
  hence by `δ` under `KEM.DeltaCorrect δ`).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.advantage_ckConsistencyIndCCA_explicitReject`: exact
  1-query IND-CCA distinguishing advantage equal to `pqExplicitRejectExperiment` without `ss_PQ*`
  access or combiner injectivity.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.advantage_ckOracleDiscrepancy_eq_fixedKeyFailure`:
  exact fixed-key, `ss_PQ*`-aware oracle discrepancy equal to `pqFixedKeyDecapsFailureExperiment`
  under `ss_PQ`-injective `kdf ∘ fmt`.

## References

* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], Sections 5.6, 6.2.1, and PR `#130` Sections 5.7 and 6.4.1
  (commits `7f5e2c605c22` and `f66e61012992`).
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto Probability
open scoped NNReal

/-! ### Section 1: Simulated `ss_PQ*`-Substituted `CK` Decapsulation and Deterministic Separation -/

/-- Simulated `CK` decapsulation branch on a challenge-PQ query: substitutes the challenge PQ shared
secret `ssPQStar` directly for `kemPQ.decaps sk.skPQ ctPQStar` and decapsulates only the
traditional component `ctT`. -/
@[expose] def ckDecapsSubstituted
    {PK₁ SK₁ PK₂ SK₂ CT₂ SS₁ SS₂ Seed₂ L Dom K : Type}
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
    (fmt : C2PRIInput SS₁ SS₂ CT₂ PK₂ L → Dom) (label : L) (kdf : Dom → K)
    (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂) (ssPQStar : SS₁) (ctT : CT₂) : Option K :=
  (kemTrad.decaps sk.skTrad ctT).map fun ssT =>
    kdf (fmt ⟨ssPQStar, ssT, ctT, sk.pkTrad, label⟩)

/-- Simulated `CK` decapsulation oracle for the IND-CCA consistency hop on challenge PQ ciphertext
`ctPQStar` and secret `ssPQStar`: answers queries with `ct.pq = ctPQStar` via `ckDecapsSubstituted`
and delegates all other hybrid ciphertexts to real `ckDecapsExpanded`. -/
@[expose] def ckDecapsSimulated
    {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ L Dom K : Type} [DecidableEq CT₁]
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
    (fmt : C2PRIInput SS₁ SS₂ CT₂ PK₂ L → Dom) (label : L) (kdf : Dom → K)
    (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂) (ctPQStar : CT₁) (ssPQStar : SS₁)
    (ct : HybridCiphertext CT₁ CT₂) : Option K :=
  if ct.pq = ctPQStar then
    ckDecapsSubstituted kemTrad fmt label kdf sk ssPQStar ct.trad
  else
    ckDecapsExpanded kemPQ kemTrad fmt label kdf sk ct

/-- **Deterministic explicit-rejection separation on `CK`**: whenever `kemPQ.decaps sk.skPQ ctPQ =
none` and `kemTrad.decaps sk.skTrad ctT = some ssT`, real `ckDecapsExpanded` returns `none` on
`⟨ctPQ, ctT⟩` while `ckDecapsSubstituted` returns `some (kdf (fmt ...))`, so `.isNone` separates
the two oracles unconditionally with no injectivity on `kdf ∘ fmt` and no knowledge of `ssPQStar`.
-/
theorem ckDecapsExpanded_explicitReject_ne_substituted
    {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ L Dom K : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
    (fmt : C2PRIInput SS₁ SS₂ CT₂ PK₂ L → Dom) (label : L) (kdf : Dom → K)
    (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂)
    {ctPQ : CT₁} {ssPQStar : SS₁} {ctT : CT₂} {ssT : SS₂}
    (hrejPQ : kemPQ.decaps sk.skPQ ctPQ = none)
    (hvalidT : kemTrad.decaps sk.skTrad ctT = some ssT) :
    ckDecapsExpanded kemPQ kemTrad fmt label kdf sk ⟨ctPQ, ctT⟩ = none ∧
    ckDecapsSubstituted kemTrad fmt label kdf sk ssPQStar ctT =
      some (kdf (fmt ⟨ssPQStar, ssT, ctT, sk.pkTrad, label⟩)) ∧
    (ckDecapsExpanded kemPQ kemTrad fmt label kdf sk ⟨ctPQ, ctT⟩).isNone ≠
      (ckDecapsSubstituted kemTrad fmt label kdf sk ssPQStar ctT).isNone := by
  have hreal : ckDecapsExpanded kemPQ kemTrad fmt label kdf sk ⟨ctPQ, ctT⟩ = none :=
    (ckDecapsExpandedOracle_reject_of_pq_none kemPQ kemTrad fmt label sk ⟨ctPQ, ctT⟩ hrejPQ).2.2 kdf
  have hsim : ckDecapsSubstituted kemTrad fmt label kdf sk ssPQStar ctT =
      some (kdf (fmt ⟨ssPQStar, ssT, ctT, sk.pkTrad, label⟩)) := by
    simp only [ckDecapsSubstituted, hvalidT, Option.map_some]
  refine ⟨hreal, hsim, ?_⟩
  simp only [hreal, hsim, Option.isNone_none, Option.isNone_some, ne_eq,
    Bool.true_eq_false, not_false_eq_true]

/-- **Deterministic consistency disagreement on `ckDecapsExpanded`**: whenever `kemTrad.decaps
sk.skTrad ctT = some ssT` and `kemPQ` either explicitly rejects `ctPQ` (`none`, requiring no
injectivity) or returns a mismatched key `some ssWrong` whose combiner image differs from
`ssPQStar`, real `ckDecapsExpanded` on `⟨ctPQ, ctT⟩` disagrees with `ckDecapsSubstituted`. -/
theorem ckDecapsExpanded_ne_substituted_of_pq_failure
    {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ L Dom K : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
    (fmt : C2PRIInput SS₁ SS₂ CT₂ PK₂ L → Dom) (label : L) (kdf : Dom → K)
    (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂)
    {ctPQ : CT₁} {ssPQStar : SS₁} {ctT : CT₂} {ssT : SS₂}
    (hvalidT : kemTrad.decaps sk.skTrad ctT = some ssT)
    (hfail : kemPQ.decaps sk.skPQ ctPQ = none ∨
      ∃ ssWrong, kemPQ.decaps sk.skPQ ctPQ = some ssWrong ∧
        kdf (fmt ⟨ssWrong, ssT, ctT, sk.pkTrad, label⟩) ≠
          kdf (fmt ⟨ssPQStar, ssT, ctT, sk.pkTrad, label⟩)) :
    ckDecapsExpanded kemPQ kemTrad fmt label kdf sk ⟨ctPQ, ctT⟩ ≠
      ckDecapsSubstituted kemTrad fmt label kdf sk ssPQStar ctT := by
  rcases hfail with hnone | ⟨ssWrong, hdec, hne⟩
  · obtain ⟨hreal, hsim, _⟩ := ckDecapsExpanded_explicitReject_ne_substituted kemPQ kemTrad fmt
      label kdf sk (ssPQStar := ssPQStar) hnone hvalidT
    simp only [hreal, hsim, ne_eq, reduceCtorEq, not_false_eq_true]
  · simp only [ckDecapsExpanded, ckDecapsExpandedOracle, evalPure_queryKDFOption,
      ckDecapsKDFInput, prepareDecapsK, ckDecapsSubstituted, hdec, hvalidT, Option.bind_some,
      Option.map_some, ne_eq, Option.some.injEq, hne, not_false_eq_true]

/-! ### Section 2: Keygen-Averaged 1-Query Explicit-Rejection IND-CCA Distinguisher -/

/-- Keygen-averaged explicit-rejection experiment for a `ComponentKEM`: draws
`(ekPQ, dkPQ) ← kemPQ.generateKeyPair` and `(ctPQ, _) ← kemPQ.encaps ekPQ` (matching the
keygen-averaged honest-encapsulation distribution of `KEM.decapsFailExperiment` and
`KEM.DeltaCorrect`), returning `true` iff `kemPQ.decaps dkPQ ctPQ = none`. -/
@[expose] def pqExplicitRejectExperiment {PK₁ SK₁ CT₁ SS₁ Seed₁ : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁) : Experiment := do
  match ← kemPQ.generateKeyPair with
  | none => return false
  | some (ekPQ, dkPQ) =>
    match ← kemPQ.encaps ekPQ with
    | none => return false
    | some (ctPQ, _) => return (kemPQ.decaps dkPQ ctPQ).isNone

/-- For any total `KEM` lifted via `KEM.toComponentKEM`, the keygen-averaged explicit-rejection
probability is bounded above by the full decapsulation-failure probability
`Experiment.succProbability E.decapsFailExperiment` (and hence by `δ` under `E.DeltaCorrect δ`). -/
theorem succProbability_pqExplicitReject_toComponentKEM_le
    {PK₁ SK₁ CT₁ SS₁ Seed₁ : Type} [DecidableEq SS₁]
    (E : KEM PK₁ SK₁ CT₁ SS₁) (derive : Seed₁ → Option (PK₁ × SK₁)) :
    Experiment.succProbability (pqExplicitRejectExperiment (E.toComponentKEM derive)) ≤
      Experiment.succProbability E.decapsFailExperiment := by
  simp only [Experiment.succProbability, pqExplicitRejectExperiment, KEM.toComponentKEM,
    KEM.decapsFailExperiment, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.bind_map, Function.comp_def]
  refine Game.succProbability_bind_mono_on_support _ fun keys _ => ?_
  refine Game.succProbability_bind_mono_on_support _ fun ck _ => ?_
  cases hdec : E.decaps keys.2 ck.1 with
  | none =>
    simp only [Option.isNone_none, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, le_rfl]
  | some ss =>
    simp only [Option.isNone_some, Game.succProbability, PMF.pure_apply, Bool.true_eq_false,
      ↓reduceIte, ENNReal.toNNReal_zero, zero_le]

/-- 1-query explicit-rejection `CK` IND-CCA distinguisher: given a fixed traditional ciphertext
`ctT` and only the public PQ challenge `(ekPQ, ctPQ)` (with zero access to `ssPQ*` or `dkPQ`),
queries the hybrid decapsulation oracle once on `⟨ctPQ, ctT⟩` and returns `true` iff the reply is
`none`. -/
@[expose] def ckExplicitRejectDistinguisher {PK₁ CT₁ CT₂ K : Type} (ctT : CT₂)
    (_ekPQ : PK₁) (ctPQ : CT₁) :
    OracleComp (fun _ : HybridCiphertext CT₁ CT₂ => Option K) Bool :=
  Option.isNone <$> OracleComp.query ⟨ctPQ, ctT⟩

/-- `ckExplicitRejectDistinguisher` makes at most 1 query to the hybrid decapsulation oracle. -/
theorem isQueryBounded_one_ckExplicitRejectDistinguisher {PK₁ CT₁ CT₂ K : Type}
    (ctT : CT₂) (ekPQ : PK₁) (ctPQ : CT₁) :
    (ckExplicitRejectDistinguisher (K := K) ctT ekPQ ctPQ).IsQueryBounded 1 := by
  simp only [ckExplicitRejectDistinguisher, OracleComp.isCostBounded_map_iff]
  exact OracleComp.IsCostBounded.query (⟨ctPQ, ctT⟩ : HybridCiphertext CT₁ CT₂)

/-- Keygen-averaged `CK` IND-CCA consistency experiment (real world): samples
`(ekPQ, dkPQ) ← kemPQ.generateKeyPair` and `(ctPQ*, ssPQ*) ← kemPQ.encaps ekPQ`, forms the expanded
hybrid secret key `⟨dkPQ, dkT, ekPQ, ekT⟩`, and executes a deterministic adaptive oracle
distinguisher `D` with only `(ekPQ, ctPQ*)` (never exposing `ssPQ*` or `dkPQ`) and the
challenge-excluding real `ckDecapsExpanded` oracle rejecting `ct = ⟨ctPQ*, ctTStar⟩`. -/
@[expose] def ckConsistencyIndCCARealGame
    {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ L Dom K : Type}
    [DecidableEq CT₁] [DecidableEq CT₂]
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
    (fmt : C2PRIInput SS₁ SS₂ CT₂ PK₂ L → Dom) (label : L) (kdf : Dom → K)
    (ekT : PK₂) (dkT : SK₂) (ctTStar : CT₂)
    (D : PK₁ → CT₁ → OracleComp (fun _ : HybridCiphertext CT₁ CT₂ => Option K) Bool) :
    Experiment := do
  match ← kemPQ.generateKeyPair with
  | none => return false
  | some (ekPQ, dkPQ) =>
    match ← kemPQ.encaps ekPQ with
    | none => return false
    | some (ctPQ, _) =>
      let sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂ := ⟨dkPQ, dkT, ekPQ, ekT⟩
      let oracle : HybridCiphertext CT₁ CT₂ → Option K := fun ct =>
        if ct = ⟨ctPQ, ctTStar⟩ then none
        else ckDecapsExpanded kemPQ kemTrad fmt label kdf sk ct
      return OracleComp.evalPure oracle (D ekPQ ctPQ)

/-- Keygen-averaged `CK` IND-CCA consistency experiment (simulated world): identical to
`ckConsistencyIndCCARealGame`, except that admissible queries (`ct ≠ ⟨ctPQ*, ctTStar⟩`) with
`ct.pq = ctPQ*` are answered by substituting the challenge `ssPQ*` via `ckDecapsSimulated`. -/
@[expose] def ckConsistencyIndCCASimGame
    {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ L Dom K : Type}
    [DecidableEq CT₁] [DecidableEq CT₂]
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
    (fmt : C2PRIInput SS₁ SS₂ CT₂ PK₂ L → Dom) (label : L) (kdf : Dom → K)
    (ekT : PK₂) (dkT : SK₂) (ctTStar : CT₂)
    (D : PK₁ → CT₁ → OracleComp (fun _ : HybridCiphertext CT₁ CT₂ => Option K) Bool) :
    Experiment := do
  match ← kemPQ.generateKeyPair with
  | none => return false
  | some (ekPQ, dkPQ) =>
    match ← kemPQ.encaps ekPQ with
    | none => return false
    | some (ctPQ, ssPQ) =>
      let sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂ := ⟨dkPQ, dkT, ekPQ, ekT⟩
      let oracle : HybridCiphertext CT₁ CT₂ → Option K := fun ct =>
        if ct = ⟨ctPQ, ctTStar⟩ then none
        else ckDecapsSimulated kemPQ kemTrad fmt label kdf sk ctPQ ssPQ ct
      return OracleComp.evalPure oracle (D ekPQ ctPQ)

/-- **Exact consistency hop under `kemPQ.Correct`**: when `kemPQ` satisfies exact (`δ = 0`)
correctness, the real and `ssPQ*`-substituted IND-CCA consistency-hop games have identical output
distributions for **every** deterministic adaptive oracle distinguisher `D` (yielding
distinguishing advantage `0`). -/
theorem eval_ckConsistencyIndCCA_eq_of_correct
    {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ L Dom K : Type}
    [DecidableEq CT₁] [DecidableEq CT₂]
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
    (fmt : C2PRIInput SS₁ SS₂ CT₂ PK₂ L → Dom) (label : L) (kdf : Dom → K)
    (ekT : PK₂) (dkT : SK₂) (ctTStar : CT₂)
    (hCorrPQ : kemPQ.Correct)
    (D : PK₁ → CT₁ → OracleComp (fun _ : HybridCiphertext CT₁ CT₂ => Option K) Bool) :
    ProbComp.eval
        (ckConsistencyIndCCARealGame kemPQ kemTrad fmt label kdf ekT dkT ctTStar D) =
      ProbComp.eval
        (ckConsistencyIndCCASimGame kemPQ kemTrad fmt label kdf ekT dkT ctTStar D) := by
  simp only [ckConsistencyIndCCARealGame, ckConsistencyIndCCASimGame, ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun kp? hkp? => ?_
  cases kp? with
  | none => rfl
  | some kp =>
    simp only [ProbComp.eval_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun enc? henc? => ?_
    cases enc? with
    | none => rfl
    | some enc =>
      have hdec := hCorrPQ.generate_correct kp hkp? enc.1 enc.2 henc?
      have horacle :
          (fun ct : HybridCiphertext CT₁ CT₂ =>
            if ct = ⟨enc.1, ctTStar⟩ then none
            else ckDecapsExpanded kemPQ kemTrad fmt label kdf ⟨kp.2, dkT, kp.1, ekT⟩ ct) =
          (fun ct : HybridCiphertext CT₁ CT₂ =>
            if ct = ⟨enc.1, ctTStar⟩ then none
            else ckDecapsSimulated kemPQ kemTrad fmt label kdf ⟨kp.2, dkT, kp.1, ekT⟩
              enc.1 enc.2 ct) := by
        funext ct
        by_cases hstar : ct = ⟨enc.1, ctTStar⟩
        · simp only [hstar, ↓reduceIte]
        · simp only [hstar, ↓reduceIte, ckDecapsSimulated]
          by_cases hpq : ct.pq = enc.1
          · simp only [hpq, ↓reduceIte, ckDecapsExpanded, ckDecapsExpandedOracle,
              evalPure_queryKDFOption, ckDecapsKDFInput, prepareDecapsK, ckDecapsSubstituted, hdec,
              Option.bind_some, Option.map_map]
            rfl
          · simp only [hpq, ↓reduceIte]
      simp only [horacle]

/-- **Exact 1-query explicit-rejection IND-CCA consistency-hop advantage in `CK`**: for any
traditional key pair `(ekT, dkT)`, challenge traditional ciphertext `ctTStar`, and distinct valid
traditional ciphertext `ctT ≠ ctTStar` with `kemTrad.decaps dkT ctT = some ssT`, the 1-query
`.isNone` distinguisher `ckExplicitRejectDistinguisher ctT` (which receives only `(ekPQ, ctPQ*)`
and never sees `ssPQ*`) distinguishes real `ckDecapsExpanded` from the `ssPQ*`-substituted
simulated oracle with exact advantage equal to the keygen-averaged explicit-rejection probability
`Experiment.succProbability (pqExplicitRejectExperiment kemPQ)`, with **no injectivity** assumption
on `kdf ∘ fmt`. -/
theorem advantage_ckConsistencyIndCCA_explicitReject
    {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ L Dom K : Type}
    [DecidableEq CT₁] [DecidableEq CT₂]
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
    (fmt : C2PRIInput SS₁ SS₂ CT₂ PK₂ L → Dom) (label : L) (kdf : Dom → K)
    (ekT : PK₂) (dkT : SK₂) {ctTStar ctT : CT₂} {ssT : SS₂}
    (hctNe : ctT ≠ ctTStar)
    (hvalidT : kemTrad.decaps dkT ctT = some ssT) :
    Experiment.advantage
        (ckConsistencyIndCCARealGame kemPQ kemTrad fmt label kdf ekT dkT ctTStar
          (ckExplicitRejectDistinguisher ctT))
        (ckConsistencyIndCCASimGame kemPQ kemTrad fmt label kdf ekT dkT ctTStar
          (ckExplicitRejectDistinguisher ctT)) =
      Experiment.succProbability (pqExplicitRejectExperiment kemPQ) := by
  have hne : ∀ ctPQ : CT₁, (⟨ctPQ, ctT⟩ : HybridCiphertext CT₁ CT₂) ≠ ⟨ctPQ, ctTStar⟩ :=
    fun _ h => hctNe (congrArg HybridCiphertext.trad h)
  have hreal :
      ProbComp.eval
          (ckConsistencyIndCCARealGame kemPQ kemTrad fmt label kdf ekT dkT ctTStar
            (ckExplicitRejectDistinguisher ctT)) =
        ProbComp.eval (pqExplicitRejectExperiment kemPQ) := by
    simp only [ckConsistencyIndCCARealGame, pqExplicitRejectExperiment, ProbComp.eval_bind]
    congr 1; funext kp?
    cases kp? with
    | none => rfl
    | some kp =>
      simp only [ProbComp.eval_bind]
      congr 1; funext enc?
      cases enc? with
      | none => rfl
      | some enc =>
        simp only [ckExplicitRejectDistinguisher, OracleComp.evalPure_map,
          OracleComp.evalPure_query, hne enc.1, ↓reduceIte]
        cases hdec : kemPQ.decaps kp.2 enc.1 with
        | none =>
          simp only [ckDecapsExpanded, ckDecapsExpandedOracle, evalPure_queryKDFOption,
            ckDecapsKDFInput, prepareDecapsK, hdec, Option.bind_none, Option.map_none,
            Option.isNone_none]
        | some ss' =>
          simp only [ckDecapsExpanded, ckDecapsExpandedOracle, evalPure_queryKDFOption,
            ckDecapsKDFInput, prepareDecapsK, hdec, hvalidT, Option.bind_some, Option.map_some,
            Option.isNone_some]
  have hsim :
      ProbComp.eval
          (ckConsistencyIndCCASimGame kemPQ kemTrad fmt label kdf ekT dkT ctTStar
            (ckExplicitRejectDistinguisher ctT)) = PMF.pure false := by
    simp only [ckConsistencyIndCCASimGame, ProbComp.eval_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kp? _ => ?_
    cases kp? with
    | none => rfl
    | some kp =>
      simp only [ProbComp.eval_bind]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun enc? _ => ?_
      cases enc? with
      | none => rfl
      | some enc =>
        simp only [ckExplicitRejectDistinguisher, OracleComp.evalPure_map,
          OracleComp.evalPure_query, hne enc.1, ↓reduceIte, ckDecapsSimulated,
          ckDecapsSubstituted, hvalidT, Option.map_some, Option.isNone_some, ProbComp.eval_pure]
  simp only [Experiment.advantage, hreal, hsim, Game.advantage_pure_false,
    Experiment.succProbability]

/-! ### Section 3: Fixed-Key, `ss_PQ*`-Aware Oracle-Consistency Discrepancy -/

/-- Fixed-key PQ decapsulation-failure experiment for a single key pair `(ekPQ, dkPQ)`: samples
`(ctPQ, ssPQ) ← kemPQ.encaps ekPQ` and returns `true` iff `kemPQ.decaps dkPQ ctPQ ≠ some ssPQ`
(covering both explicit `none` rejection and wrong-key mismatch `some ssWrong ≠ some ssPQ`, at a
fixed key pair rather than averaged over `kemPQ.generateKeyPair`). -/
@[expose] def pqFixedKeyDecapsFailureExperiment
    {PK₁ SK₁ CT₁ SS₁ Seed₁ : Type} [DecidableEq SS₁]
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁) (ekPQ : PK₁) (dkPQ : SK₁) : Experiment := do
  match ← kemPQ.encaps ekPQ with
  | none => return false
  | some (ctPQ, ssPQ) => return decide (kemPQ.decaps dkPQ ctPQ ≠ some ssPQ)

/-- Fixed-key, `ssPQ*`-aware oracle-consistency discrepancy experiment (real world): at a fixed
hybrid secret key `sk` and traditional pair `(ctT, ssT)`, samples `(ctPQ, ssPQ) ← kemPQ.encaps
sk.pkPQ`, queries real `ckDecapsExpanded` on `⟨ctPQ, ctT⟩`, and tests whether it differs from
`some (kdf (fmt ⟨ssPQ, ssT, ctT, sk.pkTrad, label⟩))`.

This is a **fixed-key, `ssPQ*`-aware oracle-consistency check** (not an IND-CCA adversary, since
the check reads `ssPQ`, and not keygen-averaged `δ_PQ`). It captures wrong-key mismatches
`some ssWrong ≠ some ssPQ` as well as explicit rejection. -/
@[expose] def ckOracleDiscrepancyRealGame
    {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ L Dom K : Type} [DecidableEq K]
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
    (fmt : C2PRIInput SS₁ SS₂ CT₂ PK₂ L → Dom) (label : L) (kdf : Dom → K)
    (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂) (ctT : CT₂) (ssT : SS₂) : Experiment := do
  match ← kemPQ.encaps sk.pkPQ with
  | none => return false
  | some (ctPQ, ssPQ) =>
    return decide (ckDecapsExpanded kemPQ kemTrad fmt label kdf sk ⟨ctPQ, ctT⟩ ≠
      some (kdf (fmt ⟨ssPQ, ssT, ctT, sk.pkTrad, label⟩)))

/-- Fixed-key, `ssPQ*`-aware oracle-consistency discrepancy experiment (simulated world): identical
to `ckOracleDiscrepancyRealGame`, except that real `ckDecapsExpanded` is replaced by the
`ssPQ*`-substituted oracle `ckDecapsSubstituted`. -/
@[expose] def ckOracleDiscrepancySimGame
    {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ L Dom K : Type} [DecidableEq K]
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
    (fmt : C2PRIInput SS₁ SS₂ CT₂ PK₂ L → Dom) (label : L) (kdf : Dom → K)
    (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂) (ctT : CT₂) (ssT : SS₂) : Experiment := do
  match ← kemPQ.encaps sk.pkPQ with
  | none => return false
  | some (_, ssPQ) =>
    return decide (ckDecapsSubstituted kemTrad fmt label kdf sk ssPQ ctT ≠
      some (kdf (fmt ⟨ssPQ, ssT, ctT, sk.pkTrad, label⟩)))

/-- **Exact fixed-key, `ssPQ*`-aware oracle-consistency discrepancy in `CK`**: at a fixed hybrid
secret key `sk`, for any valid traditional pair `(ctT, ssT)` (`kemTrad.decaps sk.skTrad ctT =
some ssT`) and any combiner `kdf ∘ fmt` injective in `ssPQ`, the distinguishing advantage between
`ckOracleDiscrepancyRealGame` and `ckOracleDiscrepancySimGame` equals the fixed-key PQ
decapsulation-failure probability
`Experiment.succProbability (pqFixedKeyDecapsFailureExperiment kemPQ sk.pkPQ sk.skPQ)`.

Unlike `advantage_ckConsistencyIndCCA_explicitReject`, this check is fixed-key and `ssPQ*`-aware
(not an IND-CCA distinguisher and not keygen-averaged `δ_PQ`), and genuinely requires `hinj` to
detect wrong-key mismatches `some ssWrong ≠ some ssPQ`. -/
theorem advantage_ckOracleDiscrepancy_eq_fixedKeyFailure
    {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ L Dom K : Type}
    [DecidableEq SS₁] [DecidableEq K]
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
    (fmt : C2PRIInput SS₁ SS₂ CT₂ PK₂ L → Dom) (label : L) (kdf : Dom → K)
    (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂) {ctT : CT₂} {ssT : SS₂}
    (hvalidT : kemTrad.decaps sk.skTrad ctT = some ssT)
    (hinj : Function.Injective fun ssP => kdf (fmt ⟨ssP, ssT, ctT, sk.pkTrad, label⟩)) :
    Experiment.advantage
        (ckOracleDiscrepancyRealGame kemPQ kemTrad fmt label kdf sk ctT ssT)
        (ckOracleDiscrepancySimGame kemPQ kemTrad fmt label kdf sk ctT ssT) =
      Experiment.succProbability (pqFixedKeyDecapsFailureExperiment kemPQ sk.pkPQ sk.skPQ) := by
  have hreal :
      ProbComp.eval (ckOracleDiscrepancyRealGame kemPQ kemTrad fmt label kdf sk ctT ssT) =
        ProbComp.eval (pqFixedKeyDecapsFailureExperiment kemPQ sk.pkPQ sk.skPQ) := by
    simp only [ckOracleDiscrepancyRealGame, pqFixedKeyDecapsFailureExperiment, ProbComp.eval_bind]
    congr 1; funext enc?
    cases enc? with
    | none => rfl
    | some enc =>
      cases hdec : kemPQ.decaps sk.skPQ enc.1 with
      | none =>
        have hne := ckDecapsExpanded_ne_substituted_of_pq_failure kemPQ kemTrad fmt label kdf sk
          (ctPQ := enc.1) (ssPQStar := enc.2) hvalidT (Or.inl hdec)
        simp only [ckDecapsSubstituted, hvalidT, Option.map_some] at hne
        simp only [ProbComp.eval_pure, hdec, hne, decide_true, ne_eq, reduceCtorEq,
          not_false_eq_true]
      | some ss' =>
        have hiff :
            ckDecapsExpanded kemPQ kemTrad fmt label kdf sk ⟨enc.1, ctT⟩ ≠
              some (kdf (fmt ⟨enc.2, ssT, ctT, sk.pkTrad, label⟩)) ↔ ss' ≠ enc.2 := by
          simp only [ckDecapsExpanded, ckDecapsExpandedOracle, evalPure_queryKDFOption,
            ckDecapsKDFInput, prepareDecapsK, hdec, hvalidT, Option.bind_some, Option.map_some,
            ne_eq, Option.some.injEq]
          exact ⟨fun hne heq => hne (by rw [heq]), fun hne heq => hne (hinj heq)⟩
        simp only [ProbComp.eval_pure, hdec, decide_eq_decide.mpr hiff, ne_eq, Option.some.injEq]
  have hsim :
      ProbComp.eval (ckOracleDiscrepancySimGame kemPQ kemTrad fmt label kdf sk ctT ssT) =
        PMF.pure false := by
    simp only [ckOracleDiscrepancySimGame, ProbComp.eval_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun enc? _ => ?_
    cases enc? with
    | none => rfl
    | some enc =>
      simp only [ProbComp.eval_pure, ckDecapsSubstituted, hvalidT, Option.map_some, ne_eq,
        not_true_eq_false, decide_false]
  simp only [Experiment.advantage, hreal, hsim, Game.advantage_pure_false,
    Experiment.succProbability]

/-! ### Section 4: Non-Vacuity, Negative Witnesses, and Injectivity Separation -/

section NonVacuity

private noncomputable def witnessTradKEM : ComponentKEM Unit Unit Bool Bool Unit where
  generateKeyPair := pure (some ((), ()))
  deriveKeyPair _ := some ((), ())
  encaps _ := pure (some (true, true))
  decaps _ ct := some ct

/-- Keygen-averaged explicit-rejection witness: uniform key `k : Bool` where `dk = true` succeeds
and `dk = false` explicitly rejects (`none`), giving keygen-averaged `δ_PQ^reject = 1 / 2`. -/
private noncomputable def keygenHalfRejectPQ : ComponentKEM Bool Bool Bool Bool Unit where
  generateKeyPair := (fun k => some (k, k)) <$> ProbComp.uniform Bool
  deriveKeyPair _ := some (true, true)
  encaps _ := pure (some (true, true))
  decaps dk ct := if dk then some ct else none

/-- Fixed-key explicit-rejection witness: uniform encapsulation `(b, b)`, explicitly rejecting
`false` (`none`) while accepting `true` (`some true`). -/
private noncomputable def halfExplicitRejectPQ : ComponentKEM Unit Unit Bool Bool Unit where
  generateKeyPair := pure (some ((), ()))
  deriveKeyPair _ := some ((), ())
  encaps _ := (fun b => some (b, b)) <$> ProbComp.uniform Bool
  decaps _ ct := if ct then some true else none

/-- Fixed-key wrong-key (implicit-rejection) witness: uniform encapsulation `(b, b)`, always
returning `some true` (never `none`), failing on `false` with wrong key `some true ≠ some false`. -/
private noncomputable def halfWrongKeyPQ : ComponentKEM Unit Unit Bool Bool Unit where
  generateKeyPair := pure (some ((), ()))
  deriveKeyPair _ := some ((), ())
  encaps _ := (fun b => some (b, b)) <$> ProbComp.uniform Bool
  decaps _ _ := some true

private theorem succProbability_uniformBool_not :
    Experiment.succProbability (do let b ← ProbComp.uniform Bool; return !b) = 1 / 2 := by
  have htrue : ProbComp.eval (do let b ← ProbComp.uniform Bool; return !b) true =
      (2 : ENNReal)⁻¹ := by
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_apply,
      PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, tsum_fintype,
      Fintype.sum_bool, Bool.not_false, Bool.not_true, PMF.pure_apply, Bool.true_eq_false,
      ↓reduceIte, mul_one, mul_zero, zero_add]
  simp only [Experiment.succProbability, Game.succProbability, htrue, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_ofNat, one_div]

private theorem eval_pqExplicitReject_keygenHalf :
    ProbComp.eval (pqExplicitRejectExperiment keygenHalfRejectPQ) =
      ProbComp.eval (do let b ← ProbComp.uniform Bool; return !b) := by
  simp only [pqExplicitRejectExperiment, keygenHalfRejectPQ, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  congr 1; funext k
  cases k <;> simp only [ProbComp.eval_pure, PMF.pure_bind, Bool.false_eq_true, ↓reduceIte,
    Option.isNone_none, Option.isNone_some, Bool.not_false, Bool.not_true]

private theorem eval_pqFixedKeyFailure_halfWrongKey :
    ProbComp.eval (pqFixedKeyDecapsFailureExperiment halfWrongKeyPQ () ()) =
      ProbComp.eval (do let b ← ProbComp.uniform Bool; return !b) := by
  simp only [pqFixedKeyDecapsFailureExperiment, halfWrongKeyPQ, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  congr 1; funext b; cases b <;> rfl

private theorem eval_ckOracleDiscrepancyReal_halfExplicitReject_constKDF :
    ProbComp.eval
        (ckOracleDiscrepancyRealGame halfExplicitRejectPQ witnessTradKEM id ()
          (fun _ => ()) ⟨(), (), (), ()⟩ true true) =
      ProbComp.eval (do let b ← ProbComp.uniform Bool; return !b) := by
  simp only [ckOracleDiscrepancyRealGame, halfExplicitRejectPQ, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  congr 1; funext b; cases b <;> rfl

/-- Negative witness for `pqExplicitRejectExperiment`: keygen-averaged rejection probability
`1 / 2`. -/
private example :
    Experiment.succProbability (pqExplicitRejectExperiment keygenHalfRejectPQ) = 1 / 2 := by
  simpa only [Experiment.succProbability, eval_pqExplicitReject_keygenHalf] using
    succProbability_uniformBool_not

/-- Negative witness for `ckConsistencyIndCCARealGame` and `ckConsistencyIndCCASimGame` under a
constant `kdf := fun _ => ()` (zero `hinj`, zero `ssPQ*` access, genuine keygen averaging):
exact 1-query `.isNone` distinguishing advantage `1 / 2`. -/
private example :
    Experiment.advantage
      (ckConsistencyIndCCARealGame keygenHalfRejectPQ witnessTradKEM id () (fun _ => ())
        () () false (ckExplicitRejectDistinguisher true))
      (ckConsistencyIndCCASimGame keygenHalfRejectPQ witnessTradKEM id () (fun _ => ())
        () () false (ckExplicitRejectDistinguisher true)) = 1 / 2 := by
  rw [advantage_ckConsistencyIndCCA_explicitReject keygenHalfRejectPQ witnessTradKEM id ()
    (fun _ => ()) () () (by decide) rfl]
  simpa only [Experiment.succProbability, eval_pqExplicitReject_keygenHalf] using
    succProbability_uniformBool_not

/-- Boundary witness confirming necessity of `hctNe : ctT ≠ ctTStar`: querying the forbidden
challenge ciphertext `ctT = ctTStar` yields advantage `0` in the IND-CCA consistency game. -/
private example :
    Experiment.advantage
      (ckConsistencyIndCCARealGame keygenHalfRejectPQ witnessTradKEM id () (fun _ => ())
        () () true (ckExplicitRejectDistinguisher true))
      (ckConsistencyIndCCASimGame keygenHalfRejectPQ witnessTradKEM id () (fun _ => ())
        () () true (ckExplicitRejectDistinguisher true)) = 0 := by
  have heq :
      ProbComp.eval
          (ckConsistencyIndCCARealGame keygenHalfRejectPQ witnessTradKEM id () (fun _ => ())
            () () true (ckExplicitRejectDistinguisher true)) =
        ProbComp.eval
          (ckConsistencyIndCCASimGame keygenHalfRejectPQ witnessTradKEM id () (fun _ => ())
            () () true (ckExplicitRejectDistinguisher true)) := by
    simp only [ckConsistencyIndCCARealGame, ckConsistencyIndCCASimGame,
      ckExplicitRejectDistinguisher, OracleComp.evalPure_map, OracleComp.evalPure_query, ↓reduceIte]
  simp only [Experiment.advantage, heq, Game.advantage_self]

/-- Negative witness for `pqFixedKeyDecapsFailureExperiment`: wrong-key mismatch failure probability
`1 / 2`, while the `.isNone` IND-CCA distinguisher achieves advantage `0` on `halfWrongKeyPQ`
(since implicit wrong-key failure never outputs `none`). -/
private example :
    Experiment.succProbability (pqFixedKeyDecapsFailureExperiment halfWrongKeyPQ () ()) = 1 / 2 ∧
    Experiment.advantage
        (ckConsistencyIndCCARealGame halfWrongKeyPQ witnessTradKEM id () id
          () () false (ckExplicitRejectDistinguisher true))
        (ckConsistencyIndCCASimGame halfWrongKeyPQ witnessTradKEM id () id
          () () false (ckExplicitRejectDistinguisher true)) = 0 := by
  refine ⟨by
      simpa only [Experiment.succProbability, eval_pqFixedKeyFailure_halfWrongKey] using
        succProbability_uniformBool_not, ?_⟩
  rw [advantage_ckConsistencyIndCCA_explicitReject halfWrongKeyPQ witnessTradKEM id () id
    () () (by decide) rfl]
  have hfalse : ProbComp.eval (pqExplicitRejectExperiment halfWrongKeyPQ) = PMF.pure false := by
    simp only [pqExplicitRejectExperiment, halfWrongKeyPQ, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind]
    exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun enc? _ => by
      cases enc? <;> rfl
  simp only [Experiment.succProbability, hfalse, Game.succProbability, PMF.pure_apply,
    Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]

/-- Negative witness for `ckOracleDiscrepancyRealGame` and `ckOracleDiscrepancySimGame`: under
injective `kdf ∘ fmt = id`, wrong-key mismatch gives exact fixed-key discrepancy `1 / 2`. -/
private example :
    Experiment.advantage
      (ckOracleDiscrepancyRealGame halfWrongKeyPQ witnessTradKEM id () id ⟨(), (), (), ()⟩
        true true)
      (ckOracleDiscrepancySimGame halfWrongKeyPQ witnessTradKEM id () id ⟨(), (), (), ()⟩
        true true) = 1 / 2 := by
  rw [advantage_ckOracleDiscrepancy_eq_fixedKeyFailure halfWrongKeyPQ witnessTradKEM id () id
    ⟨(), (), (), ()⟩ rfl (fun _ _ h => congrArg C2PRIInput.ssPQ h)]
  simpa only [Experiment.succProbability, eval_pqFixedKeyFailure_halfWrongKey] using
    succProbability_uniformBool_not

/-- Injectivity necessity and separation witness under constant `kdf := fun _ => ()`:
(1) for wrong-key mismatch (`halfWrongKeyPQ`), constant `kdf` collapses fixed-key oracle
discrepancy to `0` (proving `hinj` is strictly necessary for wrong-key mismatch);
(2) for explicit rejection (`halfExplicitRejectPQ`), the exact same constant `kdf` still yields
fixed-key oracle discrepancy `1 / 2`;
(3) deterministic explicit-rejection `.isNone` separation holds unconditionally under constant
`kdf`. -/
private example :
    Experiment.advantage
        (ckOracleDiscrepancyRealGame halfWrongKeyPQ witnessTradKEM id () (fun _ => ())
          ⟨(), (), (), ()⟩ true true)
        (ckOracleDiscrepancySimGame halfWrongKeyPQ witnessTradKEM id () (fun _ => ())
          ⟨(), (), (), ()⟩ true true) = 0 ∧
    Experiment.advantage
        (ckOracleDiscrepancyRealGame halfExplicitRejectPQ witnessTradKEM id () (fun _ => ())
          ⟨(), (), (), ()⟩ true true)
        (ckOracleDiscrepancySimGame halfExplicitRejectPQ witnessTradKEM id () (fun _ => ())
          ⟨(), (), (), ()⟩ true true) = 1 / 2 ∧
    (ckDecapsExpanded halfExplicitRejectPQ witnessTradKEM id () (fun _ => ())
      ⟨(), (), (), ()⟩ ⟨false, true⟩).isNone ≠
      (ckDecapsSubstituted witnessTradKEM id () (fun _ => ()) ⟨(), (), (), ()⟩ false true).isNone :=
  by
    have hzero :
        ProbComp.eval
            (ckOracleDiscrepancyRealGame halfWrongKeyPQ witnessTradKEM id () (fun _ => ())
              ⟨(), (), (), ()⟩ true true) =
          ProbComp.eval
            (ckOracleDiscrepancySimGame halfWrongKeyPQ witnessTradKEM id () (fun _ => ())
              ⟨(), (), (), ()⟩ true true) := by
      simp only [ckOracleDiscrepancyRealGame, ckOracleDiscrepancySimGame, ProbComp.eval_bind]
      congr 1
    have hsimFalse :
        ProbComp.eval
            (ckOracleDiscrepancySimGame halfExplicitRejectPQ witnessTradKEM id () (fun _ => ())
              ⟨(), (), (), ()⟩ true true) = PMF.pure false := by
      simp only [ckOracleDiscrepancySimGame, ProbComp.eval_bind]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun enc? _ => ?_
      cases enc? with
      | none => rfl
      | some _ =>
        simp only [ProbComp.eval_pure, ckDecapsSubstituted, witnessTradKEM, Option.map_some, ne_eq,
          not_true_eq_false, decide_false]
    refine ⟨by simp only [Experiment.advantage, hzero, Game.advantage_self], ?_,
      (ckDecapsExpanded_explicitReject_ne_substituted halfExplicitRejectPQ witnessTradKEM id ()
        (fun _ => ()) ⟨(), (), (), ()⟩ (ctPQ := false) (ssPQStar := false) rfl rfl).2.2⟩
    simpa only [Experiment.advantage, eval_ckOracleDiscrepancyReal_halfExplicitReject_constKDF,
      hsimFalse, Game.advantage_pure_false] using succProbability_uniformBool_not

end NonVacuity

end Cslib.Crypto.Protocols.KEM.HybridCombiner
