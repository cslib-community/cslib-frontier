/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
public import CslibFrontier.Crypto.Computational.PartiallyBlindSig.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete security for computational partially blind signatures

This module complements `CslibFrontier.Crypto.Computational.PartiallyBlindSig.Security` with
concrete, non-asymptotic security theorems across all three security properties of the Abe–Okamoto
word-level partially blind signature scheme (`pbsStaticInfoNativeROMScheme`) and explicit parameter
regimes, without re-quantifying an abstract `Polynomial` over every statement:

* **Concrete error surfaces and `< 1` regime criteria**: `pbsSlack` and `pbsConcreteError`,
  together with `pbsSlack_lt_one` and `pbsConcreteError_lt_one` giving explicit threshold conditions
  with no `NNReal.sqrt` hypotheses.
* **Concrete witness indistinguishability**: `pbsWitnessIndistIdeal_indistinguishableWithin` (`0`)
  and `pbsWitnessIndist_indistinguishableWithin` (`≤ 6 / 2 ^ n`) over arbitrary resource predicates
  `Within` enforcing matching group-witness relations `sk • g = pk` and `α • g = z`.
* **Concrete adaptive two-session partial blindness**: `pbsTwoSession_indistinguishableWithin`
  (`≤ 16 / 2 ^ n`, without any `ViewValid` restriction) for shared tags `z₀ = z₁`, paired with
  `pbsDiffTagAdversary`, `advantage_pbsDiffTagAdversary_eq_one`, and
  `not_pbsDiffTag_indistinguishableWithin` proving exact concrete separation (`advantage = 1`) for
  any distinct info tags `z₀ ≠ z₁`.
* **Concrete `(clock, q, pkLen)` ROM forking reduction**: `pbsConcreteForkingAdversary` runs a fixed
  halting oracle machine `machine` directly via `MultiTapePTM.runCoins` under explicit coin budget
  `clock`, query budget `q`, and encoded key-pair length guard `pkLen`, with parameter-independent
  runtime polynomial constants `(C, D)` (`exists_computesInTimeOn_pbsConcreteForkingAdversary`),
  uniform strict PPT (`isPPTOn_pbsConcreteForkingAdversary`), finite-control discrete-logarithm
  profile (`exists_withinDiscreteLogControl_pbsConcreteForkingAdversary`), concrete forgery bound
  `pbsConcreteError q n (width n) ε_DL`
  (`succProbability_wordEufCmaGame_pbsStaticInfoNativeROMScheme_le`,
  `exists_pbsConcreteForkingReduction_of_computesOracleInTime`, and
  `succProbability_wordEufCmaGame_pbsStaticInfoNativeROMScheme_le_of_discreteLogControlWithin`),
  and asymptotic EUF-CMA recovery from `WithinDiscreteLogControl`
  (`eufCma_pbsStaticInfoNativeROMScheme_of_discreteLogControlWithin`).
* **Explicit `1`-query fixed-group concrete refutation**: `withinAllQueries_pbsConstGroupForger`,
  `wordEufCmaGame_pbsConstGroupForger_eq_one`,
  `not_wordEufCma_pbsStaticInfo_succWithin_const_group`, and
  `not_wordEufCma_pbsStaticInfo_withinAllQueries_const_group` refuting any concrete error
  bound strictly below `1` on a constant group description `d₀`.

## References

* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006].
* [D. Pointcheval, J. Stern, *Security Arguments for Digital Signatures and Blind
  Signatures*][PointchevalStern2000].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023].
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.PartiallyBlindSig
open Cslib.Crypto.Protocols.SigmaProtocol Cslib.Crypto.Protocols.ROMSignature
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped BigOperators ENNReal NNReal

/-! ### Concrete error surface and `< 1` regime criteria -/

/-- Non-extraction statistical and birthday slack for `pbsStaticInfoNativeROMScheme`:
`(9 * q + 2) / 2 ^ n + (2 * q ^ 2 + q + 1) / 2 ^ m`. -/
@[expose] noncomputable def pbsSlack (q n m : ℕ) : ℝ≥0 :=
  ((9 * q + 2 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) +
    ((2 * q ^ 2 + q + 1 : ℕ) : ℝ≥0) / (2 ^ m : ℝ≥0)

/-- Concrete ROM EUF-CMA error bound for `pbsStaticInfoNativeROMScheme` at query budget `q`,
scalar-sampling parameter `n`, challenge width `m`, and discrete-logarithm advantage `ε_DL`:
`pbsSlack q n m + √((q + 1) * (2 * ε_DL + 2 / 2 ^ n))`. -/
@[expose] noncomputable def pbsConcreteError (q n m : ℕ) (ε_DL : ℝ≥0) : ℝ≥0 :=
  pbsSlack q n m + NNReal.sqrt ((q + 1 : ℝ≥0) * (2 * ε_DL + 2 / (2 ^ n : ℝ≥0)))

/-- Elementary threshold ensuring `pbsSlack q n m < 1`: `2 * (9 * q + 2) < 2 ^ n` gives `< 1 / 2`
and `2 * (2 * q ^ 2 + q + 1) ≤ 2 ^ m` gives `≤ 1 / 2`. -/
theorem pbsSlack_lt_one {q n m : ℕ} (hn : 2 * (9 * q + 2) < 2 ^ n)
    (hm : 2 * (2 * q ^ 2 + q + 1) ≤ 2 ^ m) : pbsSlack q n m < 1 := by
  have h1 : (((9 * q + 2 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by omega : (9 * q + 2) * 2 < 1 * 2 ^ n)
  have h2 : (((2 * q ^ 2 + q + 1 : ℕ) : ℝ≥0) / (2 ^ m : ℝ≥0)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by omega : (2 * q ^ 2 + q + 1) * 2 ≤ 1 * 2 ^ m)
  refine (add_lt_add_of_lt_of_le h1 h2).trans_eq (by norm_num)

/-- Elementary `< 1` regime for `pbsConcreteError` without `NNReal.sqrt` in the hypotheses. -/
theorem pbsConcreteError_lt_one {q n m : ℕ} {ε_DL : ℝ≥0} (hslack : pbsSlack q n m < 1)
    (hdlog : (q + 1 : ℝ≥0) * (2 * ε_DL + 2 / (2 ^ n : ℝ≥0)) < (1 - pbsSlack q n m) ^ 2) :
    pbsConcreteError q n m ε_DL < 1 := by
  rw [← NNReal.coe_lt_coe]
  have hslack' : (pbsSlack q n m : ℝ) < 1 := NNReal.coe_lt_coe.mpr hslack
  have hsub : (0 : ℝ) < 1 - (pbsSlack q n m : ℝ) := sub_pos.mpr hslack'
  have hdlog' : ((q : ℝ) + 1) * (2 * (ε_DL : ℝ) + 2 / 2 ^ n) <
      (1 - (pbsSlack q n m : ℝ)) ^ 2 := by
    simpa [NNReal.coe_sub hslack.le] using NNReal.coe_lt_coe.mpr hdlog
  have hsqrt : √(((q : ℝ) + 1) * (2 * (ε_DL : ℝ) + 2 / 2 ^ n)) <
      1 - (pbsSlack q n m : ℝ) := (Real.sqrt_lt' hsub).mpr hdlog'
  unfold pbsConcreteError
  cast_linarith

/-! ### Concrete interactive witness indistinguishability -/

/-- Family of adaptive word-level witness-indistinguishability distinguishers with public pair
`(pk n, z n)` and claimed witness pair `(sk n, α n)`. -/
structure PbsWordWitnessDistinguisher (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) where
  /-- Public key `pk`. -/
  pk : ∀ n, F.Carrier (d n)
  /-- Info-tag group element `z`. -/
  z : ∀ n, F.Carrier (d n)
  /-- Claimed discrete logarithm of `pk`. -/
  sk : ∀ n, ZMod (F.order (d n))
  /-- Claimed discrete logarithm of `z`. -/
  α : ∀ n, ZMod (F.order (d n))
  /-- Adaptive state type passed from first to second distinguishing stage. -/
  State : ℕ → Type
  /-- First distinguishing stage receiving the signer commitment and producing `(e, state)`. -/
  query : ∀ n, PbsCommitPairWord → PMF (List Bool × State n)
  /-- Second distinguishing stage receiving `state` and signer response. -/
  distinguish : ∀ n, State n → PbsSignerRespWord → PMF Bool

/-- **Concrete ideal witness indistinguishability**: `0` advantage for all resource predicates
`Within` enforcing `sk n • g = pk n` and `α n • g = z n`. -/
theorem pbsWitnessIndistIdeal_indistinguishableWithin (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {Resource : Type*}
    (Within : ℕ → Resource → PbsWordWitnessDistinguisher F d → Prop)
    (hValid : ∀ n r adv, Within n r adv →
      adv.sk n • F.generator (d n) = adv.pk n ∧ adv.α n • F.generator (d n) = adv.z n) :
    Game.IndistinguishableWithin
      (fun adv n => F.pbsWitnessIndistIdealGame (d n) (adv.pk n) (adv.z n)
        (adv.sk n) (adv.α n)
        (fun cm => (adv.query n (F.toPbsCommitPairWord (d n) cm)).map fun q => (ofBits q.1, q.2))
        (fun st resp => adv.distinguish n st (F.toPbsSignerRespWord (d n) resp)) false)
      (fun adv n => F.pbsWitnessIndistIdealGame (d n) (adv.pk n) (adv.z n)
        (adv.sk n) (adv.α n)
        (fun cm => (adv.query n (F.toPbsCommitPairWord (d n) cm)).map fun q => (ofBits q.1, q.2))
        (fun st resp => adv.distinguish n st (F.toPbsSignerRespWord (d n) resp)) true)
      Within (fun _ _ => 0) := by
  intro n r adv hw
  obtain ⟨hsk, hα⟩ := hValid n r adv hw
  dsimp only
  rw [F.pbsWitnessIndistIdealGame_eq (d n) hsk hα, Game.advantage_self]

/-- **Concrete word-level witness indistinguishability**: at every `n`, Mode `0` and Mode `1` of
`pbsWitnessIndistWordGame` have distinguishing advantage at most `6 / 2 ^ n` over arbitrary
resource predicates `Within` enforcing `sk n • g = pk n` and `α n • g = z n`. -/
theorem pbsWitnessIndist_indistinguishableWithin (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {Resource : Type*}
    (Within : ℕ → Resource → PbsWordWitnessDistinguisher F d → Prop)
    (hValid : ∀ n r adv, Within n r adv →
      adv.sk n • F.generator (d n) = adv.pk n ∧ adv.α n • F.generator (d n) = adv.z n) :
    Game.IndistinguishableWithin
      (fun adv n => F.pbsWitnessIndistWordGame n (d n) (adv.pk n) (adv.z n)
        (adv.sk n) (adv.α n) (adv.query n) (adv.distinguish n) false)
      (fun adv n => F.pbsWitnessIndistWordGame n (d n) (adv.pk n) (adv.z n)
        (adv.sk n) (adv.α n) (adv.query n) (adv.distinguish n) true)
      Within (fun n _ => (6 / 2 ^ n : ℝ≥0)) := by
  intro n r adv hw
  obtain ⟨hsk, hα⟩ := hValid n r adv hw
  exact F.advantage_pbsWitnessIndistWordGame_le n (d n) hsk hα (adv.query n) (adv.distinguish n)

/-! ### Concrete adaptive two-session partial blindness and distinct-tag refutation -/

/-- Combined two-session malicious signer, hash function, tag pair `(z₀, z₁)`, and distinguisher
for computational word-level partial blindness. -/
structure PbsWordBlindnessAdversary (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) where
  /-- Public key. -/
  pk : ∀ n, F.Carrier (d n)
  /-- First-session info tag. -/
  z₀ : ∀ n, F.Carrier (d n)
  /-- Second-session info tag. -/
  z₁ : ∀ n, F.Carrier (d n)
  /-- First message word. -/
  m₀ : ℕ → List Bool
  /-- Second message word. -/
  m₁ : ℕ → List Bool
  /-- Hash function supplied to the user blinding step. -/
  H : ℕ → List Bool → List Bool
  /-- Initial signer state type. -/
  St₀ : ℕ → Type
  /-- Inter-session signer state type. -/
  St₁ : ℕ → Type
  /-- Final signer state type exposed to the distinguisher. -/
  St₂ : ℕ → Type
  /-- Arbitrary stateful signer (no `ViewValid` requirement). -/
  signer : ∀ n, PbsWordBlindSigner (F.Carrier (d n)) (St₀ n) (St₁ n) (St₂ n)
  /-- Distinguisher receiving the full two-session user view. -/
  distinguish : ∀ n, PbsWordBlindnessView (St₂ n) → Game

/-- Two-session word-level partial-blindness distinguishing experiment for swap bit `b`. -/
@[expose] noncomputable def pbsTwoSessionWordExperiment (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (adv : PbsWordBlindnessAdversary F d) (b : Bool) (n : ℕ) : Game :=
  (F.pbsTwoSessionDiffTagWordView n (d n) (adv.pk n) (adv.z₀ n) (adv.z₁ n)
    (adv.m₀ n) (adv.m₁ n) (adv.H n) (adv.signer n) b).bind (adv.distinguish n)

/-- **Concrete word-level adaptive two-session partial blindness**: without any `ViewValid`
hypothesis on the signer, any resource predicate `Within` enforcing matching info tags `z₀ = z₁`
yields distinguishing advantage at most `16 / 2 ^ n` (strictly `< 1` for `n ≥ 5`). -/
theorem pbsTwoSession_indistinguishableWithin (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {Resource : Type*} (Within : ℕ → Resource → PbsWordBlindnessAdversary F d → Prop)
    (hTag : ∀ n r adv, Within n r adv → adv.z₀ n = adv.z₁ n) :
    Game.IndistinguishableWithin
      (pbsTwoSessionWordExperiment F d · false)
      (pbsTwoSessionWordExperiment F d · true)
      Within (fun n _ => (16 / 2 ^ n : ℝ≥0)) := by
  intro n r adv hw
  have hz := hTag n r adv hw
  simpa only [pbsTwoSessionWordExperiment, ← hz, pbsTwoSessionWordView, pbsTwoSessionWordGame] using
    F.advantage_pbsTwoSessionWordGame_le n (d n) (adv.pk n) (adv.z₀ n) (adv.m₀ n) (adv.m₁ n)
      (adv.H n) (adv.signer n) (adv.distinguish n)

/-- Explicit concrete adversary separating `pbsTwoSessionWordExperiment` whenever `z₀ ≠ z₁`. -/
@[expose] noncomputable def pbsDiffTagAdversary (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (z₀ z₁ : ∀ n, F.Carrier (d n)) : PbsWordBlindnessAdversary F d where
  pk _ := 0
  z₀ := z₀
  z₁ := z₁
  m₀ _ := []
  m₁ _ := []
  H n := F.pbsDiffTagHash (d n) (z₀ n)
  St₀ _ := Unit
  St₁ _ := Unit
  St₂ _ := Unit
  signer n := F.pbsDiffTagSigner (d n)
  distinguish n := F.pbsDiffTagDistinguisher (d n)

/-- Exact distinguishing advantage `1` of `pbsDiffTagAdversary` whenever `z₀ n ≠ z₁ n`. -/
theorem advantage_pbsDiffTagAdversary_eq_one (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {z₀ z₁ : ∀ n, F.Carrier (d n)} {n : ℕ} (hz : z₀ n ≠ z₁ n) :
    Game.advantage
      (pbsTwoSessionWordExperiment F d (pbsDiffTagAdversary F d z₀ z₁) false n)
      (pbsTwoSessionWordExperiment F d (pbsDiffTagAdversary F d z₀ z₁) true n) = 1 :=
  F.advantage_pbsDiffTag_eq_one n (d n) hz

/-- **Concrete refutation of distinct-tag partial blindness**: for any resource predicate `Within`
satisfied at `(n, r)` by `pbsDiffTagAdversary` with `z₀ n ≠ z₁ n` and bound `ε n r < 1`, concrete
partial blindness fails. -/
theorem not_pbsDiffTag_indistinguishableWithin (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {z₀ z₁ : ∀ n, F.Carrier (d n)} {Resource : Type*}
    {Within : ℕ → Resource → PbsWordBlindnessAdversary F d → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hz : z₀ n ≠ z₁ n)
    (hw : Within n r (pbsDiffTagAdversary F d z₀ z₁)) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (pbsTwoSessionWordExperiment F d · false)
        (pbsTwoSessionWordExperiment F d · true) Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt n r (pbsDiffTagAdversary F d z₀ z₁) hw ?_
  rwa [advantage_pbsDiffTagAdversary_eq_one F d hz]

/-! ### Concrete `(clock, q, pkLen)` ROM forking reduction -/

section ConcreteForkPass

private abbrev encPbsConcretePassArgs : ((ℕ × ℕ × ℕ) × PbsForkPassInput) ↪ List Bool :=
  encProd (encProd encUnary (encProd encUnary encUnary)) encPbsForkPassInput

private theorem encPbsConcretePassArgs_banks_length_le
    (args : (ℕ × ℕ × ℕ) × PbsForkPassInput) :
    (encPbsForkBanks args.2.banks).length ≤ (encPbsConcretePassArgs args).length := by
  enc_len [encPbsConcretePassArgs, encPbsForkPassInput_apply]

private def pbsConcreteForkStep (q : ℕ) (banks : PbsForkBanks) (request : Bool × List Bool)
    (state : SchnorrForkState) : List Bool × SchnorrForkState :=
  if state.used < q then pbsForkStep banks request state else ([], state)

private theorem computableInPolyTime_pbsConcreteForkStep :
    ComputableInPolyTime
      (fun (q, banks, request, state) => pbsConcreteForkStep q banks request state)
      (encProd encUnary
        (encProd encPbsForkBanks (encProd (encProd encBool encBits) encSchnorrForkState)))
      (encProd encBits encSchnorrForkState) := by
  have := computableInPolyTime_pbsForkStep
  realize_ppt [pbsConcreteForkStep]

private theorem forkInvariant_pbsConcreteForkStep (q : ℕ) (banks : PbsForkBanks)
    (request : Bool × List Bool) (state : SchnorrForkState) (h : PbsForkInvariant banks state) :
    PbsForkInvariant banks (pbsConcreteForkStep q banks request state).2 ∧
      (pbsConcreteForkStep q banks request state).1.length ≤
        2 * (encPbsForkBanks banks).length + 1 ∧
      (encSchnorrForkState (pbsConcreteForkStep q banks request state).2).length ≤
        (encSchnorrForkState state).length +
          60 * ((encPbsForkBanks banks).length + request.2.length + 1) := by
  by_cases hlt : state.used < q
  · simp only [pbsConcreteForkStep, hlt, ite_true]
    exact forkInvariant_pbsForkStep banks request state h
  · simp only [pbsConcreteForkStep, hlt, ite_false]
    exact ⟨h, by simp, by simp⟩

private noncomputable def pbsConcreteForkRunRaw {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (args : (ℕ × ℕ × ℕ) × PbsForkPassInput) :
    ProbComp (List Bool × SchnorrForkState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      fun req st => pure (pbsConcreteForkStep args.1.2.1 args.2.banks req st))
    (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
      (args.2.tape.take args.1.1)
      (encProd encUnary encBits (args.2.secParam, args.2.publicKey)))).run
    ⟨[], [], 0, 0⟩

private theorem isPPTOn_pbsConcreteForkRunRaw {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) :
    IsPPTOn encPbsConcretePassArgs (encProd encBits encSchnorrForkState)
      (pbsConcreteForkRunRaw machine) := by
  have _ := computableInPolyTime_pbsConcreteForkStep
  exact machine.isOraclePPTOn_runCoins.run_interpret_preprocess
    (input := encPbsConcretePassArgs) (operationEncoding := encBool)
    (stateEncoding := encSchnorrForkState)
    (handler := fun caller req st =>
      pure (pbsConcreteForkStep caller.1.2.1 caller.2.banks req st))
    (prepare := fun caller : (ℕ × ℕ × ℕ) × PbsForkPassInput =>
      (caller.2.tape.take caller.1.1,
        encProd encUnary encBits (caller.2.secParam, caller.2.publicKey)))
    (initial := fun _ => (⟨[], [], 0, 0⟩ : SchnorrForkState))
    (resources := fun caller word =>
      60 * ((encPbsConcretePassArgs caller).length + word.length + 1))
    (by realize_ppt) (by realize_ppt) (ComputableInPolyTime.const _)
    (fun caller state => PbsForkInvariant caller.2.banks state) (fun _ _ => by simp)
    (by fun_prop) fun caller request state hstate result hresult => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
      subst hresult
      obtain ⟨hinv, hreply, hgrowth⟩ :=
        forkInvariant_pbsConcreteForkStep caller.1.2.1 caller.2.banks request state hstate
      have hbanks := encPbsConcretePassArgs_banks_length_le caller
      exact ⟨hinv, by omega, by omega⟩

private noncomputable def pbsConcreteForkRun {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (args : (ℕ × ℕ × ℕ) × PbsForkPassInput) :
    ProbComp ((List Bool × List Bool) × SchnorrForkState) :=
  if args.2.publicKey.length ≤ args.1.2.2 then
    (fun (raw, st) => ((Decoder.bits.pair Decoder.bits).decode raw, st)) <$>
      pbsConcreteForkRunRaw machine args
  else pure (([], []), ⟨[], [], 0, 0⟩)

private theorem isPPTOn_pbsConcreteForkRun {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) :
    IsPPTOn encPbsConcretePassArgs (encProd (encProd encBits encBits) encSchnorrForkState)
      (pbsConcreteForkRun machine) := by
  have _ := isPPTOn_pbsConcreteForkRunRaw machine
  realize_ppt [pbsConcreteForkRun]

private noncomputable def pbsConcreteForkPass (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (d : F.Desc)
    (args : (ℕ × ℕ × ℕ) × PbsForkPassInput) : ProbComp (ℕ × List Bool × PbsSignatureWord) :=
  pbsForkFinish F d args.2.publicKey args.2.banks.answers <$> pbsConcreteForkRun machine args

private theorem isPPTOn_pbsConcreteForkPass (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    [Finite Control] (machine : MultiTapePTM k Bool Control Bool) :
    IsPPTOn (encProd F.encDesc encPbsConcretePassArgs)
      (encProd encUnary (encProd encBits encPbsSignatureWord))
      (fun (d, args) => pbsConcreteForkPass F machine d args) := by
  have _ := isPPTOn_pbsConcreteForkRun machine
  realize_ppt [pbsConcreteForkPass, pbsForkFinish]

private theorem run_interpret_pbsConcreteForkStep_eq_capRawWord {α : Type}
    (q : ℕ) (banks : PbsForkBanks) (p : OracleComp RawWordSpec α) (st : SchnorrForkState) :
    (OracleComp.interpret (m := StateT SchnorrForkState ProbComp)
        (fun req s => pure (pbsConcreteForkStep q banks req s)) p).run st =
      (OracleComp.interpret (m := StateT SchnorrForkState ProbComp)
        (pbsForkHandler banks) (capRawWord (q - st.used) p)).run st := by
  induction p generalizing st with
  | pure a => rfl
  | liftBind req cont ih =>
    have hql : ∀ (r : Bool × List Bool) (k : List Bool → OracleComp RawWordSpec α),
        (PFunctor.FreeM.liftBind r k : OracleComp RawWordSpec α) = OracleComp.query r >>= k :=
      fun _ _ => rfl
    by_cases hlt : st.used < q
    · have hsub : q - st.used = (q - (st.used + 1)) + 1 := by omega
      have hhead : pbsConcreteForkStep q banks req st = pbsForkStep banks req st := by
        rw [pbsConcreteForkStep, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      rw [hsub, capRawWord, hql, hql]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
      change ((pure (pbsConcreteForkStep q banks req st) : ProbComp _).bind fun p => _) =
        ((pure (pbsForkStep banks req st) : ProbComp _).bind fun p => _)
      rw [hhead, ← pbsForkStep_used banks req st]
      exact ih _ _
    · have hzero : q - st.used = 0 := by omega
      have hhead : pbsConcreteForkStep q banks req st = ([], st) := by
        rw [pbsConcreteForkStep, ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      rw [hzero, capRawWord, hql]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
      change ((pure (pbsConcreteForkStep q banks req st) : ProbComp _).bind fun p => _) = _
      rw [hhead, ← hzero]
      exact ih [] st

private noncomputable def concreteRawProg {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (pkLen q n : ℕ) (pkz coins : List Bool) :
    OracleComp RawWordSpec (List Bool × List Bool) :=
  if pkz.length ≤ pkLen then
    (Decoder.bits.pair Decoder.bits).decode <$>
      capRawWord q (machine.runCoins (fun op word =>
        OracleComp.query (spec := RawWordSpec) (op, word))
        coins (encProd encUnary encBits (n, pkz)))
  else pure ([], [])

private theorem run_interpret_handler_concreteForge (F : PrimeOrderGroupFamily) {m k : ℕ}
    {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (pkLen clock q n : ℕ) (d : F.Desc) (y : F.Carrier d × F.Carrier d) (coins : List Bool)
    (st : PbsTypedState F m d) :
    let pkz := encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)
    (OracleComp.interpret
        (ForkingReduction.handler (FiatShamir.signer (F.pbsHashPointEmbedding d)))
        ((F.pbsDecodedForger d
          (concreteCoinForger machine (encBitString m) pkLen clock q n)).forge y coins)).run st =
      Prod.map (Prod.map id (fun rawSig =>
        let sigW := decoderPbsSignatureWord.decode rawSig
        ((y.2, reconCommit (F.generator d) y.1 y.2 (F.decodePbsSignature d sigW)), sigW))) id <$>
        (OracleComp.interpret (pbsTypedRawStep F d)
          (concreteRawProg machine pkLen q n pkz coins)).run st := by
  intro pkz
  unfold pbsTypedRawStep
  dsimp only [pkz]
  simp only [pbsDecodedForger, concreteCoinForger, concreteRawProg]
  by_cases hlen : (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)).length ≤ pkLen
  · simp only [hlen, ite_true, OracleComp.interpret_map, OracleComp.interpret_interpret,
      StateT.run_map, Functor.map_map]
    congr 1
  · simp only [hlen, ite_false, OracleComp.interpret_pure, StateT.run_pure]
    rfl

private theorem eval_pbsConcreteForkPass (F : PrimeOrderGroupFamily) {m k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (n clock q pkLen : ℕ) (d : F.Desc)
    (hm : 2 ^ m ≤ F.order d) (y : F.Carrier d × F.Carrier d)
    (coins : List Bool) (hcoins : coins.length = clock)
    (trs : List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (htrs : q ≤ trs.length) (answers : Fin (q + 1) → BitString m) (default : BitString m) :
    ProbComp.eval (pbsConcreteForkPass F machine d
        ((clock, q, pkLen), ⟨n, encPbsKeyPairWord (F.encode d y.1, F.encode d y.2), coins,
          ⟨trs.map (pbsTranscriptWords F d), (List.ofFn answers).map List.ofFn⟩⟩)) =
      PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default (q + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm)
          (F.pbsDecodedForger d (concreteCoinForger machine (encBitString m) pkLen clock q n)))
        (y, coins, trs) answers)) := by
  let pkz := encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)
  let banks : PbsForkBanks := ⟨trs.map (pbsTranscriptWords F d), (List.ofFn answers).map List.ofFn⟩
  have hR : (concreteRawProg machine pkLen q n pkz coins).IsQueryBounded q := by
    unfold concreteRawProg
    split_ifs
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_capRawWord q _)
    · exact .pure _ q
  have hrun :
      ProbComp.eval (pbsConcreteForkRun machine ((clock, q, pkLen), ⟨n, pkz, coins, banks⟩)) =
      ProbComp.eval ((OracleComp.interpret (pbsForkHandler banks)
        (concreteRawProg machine pkLen q n pkz coins)).run ⟨[], [], 0, 0⟩) := by
    unfold pbsConcreteForkRun concreteRawProg
    split_ifs
    · have htake : coins.take clock = coins := List.take_of_length_le hcoins.le
      simp only [pbsConcreteForkRunRaw, htake, ProbComp.eval_map, interpret_sumHandler_runCoins,
        run_interpret_pbsConcreteForkStep_eq_capRawWord, Nat.sub_zero,
        OracleComp.interpret_map, StateT.run_map]
    · simp only [OracleComp.interpret_pure, StateT.run_pure]
  rw [pbsConcreteForkPass, ProbComp.eval_map, hrun, ← ProbComp.eval_map]
  exact eval_pbsForkPass_of_raw F d hm
    (F.pbsDecodedForger d (concreteCoinForger machine (encBitString m) pkLen clock q n))
    y coins trs htrs answers default
    (concreteRawProg machine pkLen q n pkz coins) hR
    (run_interpret_handler_concreteForge F machine pkLen clock q n d y coins)

end ConcreteForkPass

section ConcreteAdversary

private noncomputable def pbsConcreteForkPairFromKey (F : PrimeOrderGroupFamily) {k : ℕ}
    {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (params : ℕ × ℕ × ℕ) (n : ℕ) (d : F.Desc) (pkz : List Bool) (coin : Bool) :
    ProbComp (List Bool) := do
  let tape ← BitString.sampleList params.1
  let transcripts ← OracleComp.replicate (params.2.1 + params.2.1)
    (pbsSampledTranscript F n d pkz (width n))
  let answers ← OracleComp.replicate (params.2.1 + 1) (BitString.sampleList (width n))
  let answers' ← OracleComp.replicate (params.2.1 + 1) (BitString.sampleList (width n))
  let first ← pbsConcreteForkPass F machine d (params, ⟨n, pkz, tape, ⟨transcripts, answers⟩⟩)
  let second ← pbsConcreteForkPass F machine d
    (params, ⟨n, pkz, tape,
      ⟨transcripts, answers.take (first.1 - 1) ++ answers'.drop (first.1 - 1)⟩⟩)
  return F.pbsForkOutput d coin answers answers' first second

private noncomputable def pbsConcreteForkCore (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (args : (ℕ × ℕ × ℕ) × ℕ × F.Desc × List Bool) : ProbComp (List Bool) := do
  let (params, (n, d, uWord)) := args
  let coinWord ← BitString.sampleList 1
  let coin := coinWord == [true]
  let β ← F.sampleExp n d
  let vWord := F.smul (d, β, F.encode d (F.generator d))
  let pkz := if coin then encPbsKeyPairWord (vWord, uWord) else encPbsKeyPairWord (uWord, vWord)
  pbsConcreteForkPairFromKey F machine width params n d pkz coin

/-- **Concrete parameter-indexed two-branch forking discrete-logarithm adversary** backed by
a fixed halting machine `machine` with explicit step budget `clock`, query budget `q`, and
encoded key-pair length guard `pkLen`. -/
noncomputable def pbsConcreteForkingAdversary (F : PrimeOrderGroupFamily) {k : ℕ}
    {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (clock q pkLen : ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  pbsConcreteForkCore F machine width ((clock, q, pkLen), (n, input))

attribute [local fun_prop] IsPPTOn.replicate PrimeOrderGroupFamily.isPPTOn_sampleExp
  ComputableInPolyTime.binary_mod'

private theorem isPPTOn_pbsConcreteForkCore (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    [Finite Control] (machine : MultiTapePTM k Bool Control Bool) {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encProd (encProd encUnary (encProd encUnary encUnary)) F.encDiscreteLogInput)
      encBits (pbsConcreteForkCore F machine width) := by
  have _ := F.computableInPolyTime_pbsForkOutput
  have hpair : IsPPTOn
      (encProd (encProd encUnary (encProd encUnary encUnary))
        (encProd encUnary (encProd F.encDesc (encProd encBits encBool))))
      encBits
      (fun (params, n, d, pkz, coin) =>
        pbsConcreteForkPairFromKey F machine width params n d pkz coin) := by
    have _ : IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encPbsForkTranscript
        (fun p => pbsSampledTranscript F p.1 p.2.1 p.2.2 (width p.1)) := by
      have _ := F.isPPTOn_pbsSampledTranscript
      realize_ppt
    have _ := isPPTOn_pbsConcreteForkPass F machine
    realize_ppt [pbsConcreteForkPairFromKey]
  realize_ppt [pbsConcreteForkCore]

/-- **Parameter-independent polynomial runtime bound** for `pbsConcreteForkingAdversary`:
constants `(C, D)` depend only on `(F, machine, width)` and hold for every `(clock, q, pkLen)`. -/
theorem exists_computesInTimeOn_pbsConcreteForkingAdversary (F : PrimeOrderGroupFamily) {k : ℕ}
    {Control : Type} [Finite Control] (machine : MultiTapePTM k Bool Control Bool)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ C D : ℕ, ∀ clock q pkLen : ℕ,
      ComputesInTimeOn F.encDiscreteLogInput encBits
        (fun (n, d, pk) =>
          C * (n + (F.encDesc d).length + pk.length + clock + q + pkLen + 1) ^ D)
        (fun (n, d, pk) =>
          F.pbsConcreteForkingAdversary machine width clock q pkLen n (d, pk)) := by
  obtain ⟨Tcore, hTcore, hcore⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp
      (isPPTOn_pbsConcreteForkCore F machine hwidth)
  obtain ⟨c₀, d₀, hle₀⟩ := hTcore.exists_le
  let D := max 1 d₀
  let C := 60 * (c₀ * 10 ^ D + 1)
  refine ⟨C, D, fun clock q pkLen => ?_⟩
  let encP := encProd encUnary (encProd encUnary encUnary)
  let params := (clock, q, pkLen)
  have hprep := ComputesInTimeOn.prependConst encP
    (encProd encUnary (encProd F.encDesc encBits)) params
  have hcomp := hprep.bind hcore fun _ _ hb => by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
    subst hb
    exact le_rfl
  refine (hcomp.congr fun (n, d, pk) => ?_).mono fun (n, d, pk) => ?_
  · simp [pbsConcreteForkingAdversary, params]
  let L := n + (F.encDesc d).length + pk.length + clock + q + pkLen + 1
  have hfull : (encProd encP (encProd encUnary (encProd F.encDesc encBits))
      (params, (n, d, pk))).length + 1 ≤ 10 * L := by enc_len [encP, params]
  have henc_p : (encP params).length = 2 * clock + 2 * q + pkLen + 2 := by enc_len [encP, params]
  have henc_b : (encProd encUnary (encProd F.encDesc encBits) (n, d, pk)).length =
      2 * n + 2 * (F.encDesc d).length + pk.length + 2 := by enc_len
  have hcore_le : Tcore (params, (n, d, pk)) ≤ c₀ * 10 ^ D * L ^ D := by
    refine (hle₀ (params, (n, d, pk))).trans ?_
    calc c₀ * ((encProd encP (encProd encUnary (encProd F.encDesc encBits))
            (params, (n, d, pk))).length + 1) ^ d₀
        ≤ c₀ * ((encProd encP (encProd encUnary (encProd F.encDesc encBits))
            (params, (n, d, pk))).length + 1) ^ D :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right 1 d₀))
      _ ≤ c₀ * (10 * L) ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfull D)
      _ = c₀ * 10 ^ D * L ^ D := by rw [mul_pow, mul_assoc]
  have hL : 1 ≤ L ^ D := Nat.one_le_pow _ _ (by omega)
  have hLpow : L ≤ L ^ D := Nat.le_self_pow (by omega) L
  have hprep_le : 2 * (2 * (encP params).length + 3) + 2 +
      (2 * (encProd encUnary (encProd F.encDesc encBits) (n, d, pk)).length + 4) ≤ 25 * L := by
    rw [henc_p, henc_b]; omega
  have hmul : c₀ * 10 ^ D * L ^ D ≤ (c₀ * 10 ^ D + 1) * L ^ D :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h1 : 50 * L ≤ 50 * (c₀ * 10 ^ D + 1) * L ^ D := by nlinarith
  have h2 : 4 ≤ 4 * (c₀ * 10 ^ D + 1) * L ^ D := by nlinarith
  calc 2 * (2 * (2 * (encP params).length + 3) + 2 +
        (2 * (encProd encUnary (encProd F.encDesc encBits) (n, d, pk)).length + 4)) +
        Tcore (params, (n, d, pk)) + 4
      ≤ 50 * L + c₀ * 10 ^ D * L ^ D + 4 := by omega
    _ ≤ 50 * (c₀ * 10 ^ D + 1) * L ^ D + (c₀ * 10 ^ D + 1) * L ^ D +
        4 * (c₀ * 10 ^ D + 1) * L ^ D := by linarith
    _ ≤ C * L ^ D := by simp only [C]; nlinarith

end ConcreteAdversary

section ConcreteSecurity

/-- **Uniform strict PPT certificate** for `pbsConcreteForkingAdversary`. -/
theorem isPPTOn_pbsConcreteForkingAdversary (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    [Finite Control] (machine : MultiTapePTM k Bool Control Bool) {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary) (clock q pkLen : ℕ) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun input =>
        F.pbsConcreteForkingAdversary machine width clock q pkLen input.1 input.2) := by
  have _ := isPPTOn_pbsConcreteForkCore F machine hwidth
  realize_ppt [pbsConcreteForkingAdversary]

/-- Finite-control `WithinDiscreteLogControl` certificate for `pbsConcreteForkingAdversary` with
a polynomially bounded step profile. -/
theorem exists_withinDiscreteLogControl_pbsConcreteForkingAdversary (F : PrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control] (machine : MultiTapePTM k Bool Control Bool)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (clock q pkLen : ℕ) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, F.WithinDiscreteLogControl n B
        (F.pbsConcreteForkingAdversary machine width clock q pkLen) :=
  exists_withinControlProfile_of_isPPTOn
    (F.isPPTOn_pbsConcreteForkingAdversary machine hwidth clock q pkLen)

private theorem coe_pbsConcreteError (q n m : ℕ) (ε_DL : ℝ≥0) :
    (pbsConcreteError q n m ε_DL : ℝ) =
      ((9 * q + 2 : ℕ) : ℝ) / 2 ^ n + ((2 * q ^ 2 + q + 1 : ℕ) : ℝ) / 2 ^ m +
        √(((q : ℝ) + 1) * (2 * (ε_DL : ℝ) + 2 / 2 ^ n)) := by
  unfold pbsConcreteError pbsSlack
  push_cast
  rfl

private theorem eval_sampleList_one_eq_bool :
    (ProbComp.eval (BitString.sampleList 1)).map (fun w => decide (w = [true])) =
      PMF.uniformOfFintype Bool := by
  rw [BitString.eval_sampleList 1, BitString.uniformList]
  relabel_uniform (Equiv.funUnique (Fin 1) Bool) with b
  cases hb : b 0 <;> simp [List.ofFn_succ, hb]

private theorem map_eval_pbsConcreteForkPairFromKey (F : PrimeOrderGroupFamily) {k : ℕ}
    {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (n clock q pkLen : ℕ) (d : F.Desc) (hm : 2 ^ width n ≤ F.order d)
    (y : F.Carrier d × F.Carrier d) (coin : Bool) :
    (ProbComp.eval (pbsConcreteForkPairFromKey F machine width (clock, q, pkLen) n d
        (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) coin)).map
        (F.pbsTaggedGuess d coin) =
      F.pbsForkBranchPMF d hm n coin
        (F.pbsDecodedForger d (concreteCoinForger machine (encBitString (width n)) pkLen clock q n))
        q q y := by
  set A :=
    F.pbsDecodedForger d (concreteCoinForger machine (encBitString (width n)) pkLen clock q n)
  unfold pbsConcreteForkPairFromKey pbsForkBranchPMF
  simp only [BitString.eval_sampleList, ProbComp.eval_replicate_sampleList,
    eval_replicate_pbsSampledTranscript n d hm, pmf_norm,
    Probability.Forking.fork, Probability.Forking.onTapes, FiatShamir.coins]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun tape htape => ?_
  have hcoins : tape.length = clock := BitString.length_of_mem_support_uniformList htape
  refine congrArg _ (funext fun transcripts =>
    congrArg _ (funext fun answers => congrArg _ (funext fun answers' => ?_)))
  have hlen : q ≤ (List.ofFn transcripts).length := by simp
  rw [eval_pbsConcreteForkPass F machine n clock q pkLen d hm y tape hcoins
      (List.ofFn transcripts) hlen answers (Classical.arbitrary _),
    PMF.pure_bind, take_append_drop_forkRunWords,
    eval_pbsConcreteForkPass F machine n clock q pkLen d hm y tape hcoins
      (List.ofFn transcripts) hlen _ (Classical.arbitrary _),
    PMF.pure_bind]
  congr 1
  have hfork := pbsForkOutput_eq_fork d hm coin A (y, tape, List.ofFn transcripts)
    answers answers'
  unfold pbsForkOutcomeBranch at hfork
  rw [hfork]
  cases (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString (width n))) (q + 1)
      (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A)
      (y, tape, List.ofFn transcripts) answers).1 with
  | none => rfl
  | some j =>
    by_cases h :
        (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString (width n))) (q + 1)
            (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A)
            (y, tape, List.ofFn transcripts)
            (Probability.Forking.splice j answers answers')).1 = some j ∧
          answers j ≠ answers' j <;>
      simp [h, pbsForkOutcome]

private noncomputable def pbsIdealConcreteAdversaryGame (F : PrimeOrderGroupFamily) {k : ℕ}
    {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (clock q pkLen n : ℕ) (d : F.Desc) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let coin ← PMF.uniformOfFintype Bool
  let β ← PMF.uniformOfFintype (ZMod (F.order d))
  let y := F.pbsEmbedKeyPair d coin α β
  let guess ← ProbComp.eval (pbsConcreteForkPairFromKey F machine width (clock, q, pkLen) n d
    (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) coin)
  return decide ((ofBits guess : ZMod (F.order d)) = α)

private theorem discreteLogGame_pbsConcreteForkingAdversary_eq (F : PrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (clock q pkLen n : ℕ) (d : F.Desc) :
    F.discreteLogGame (fun _ => PMF.pure d)
        (F.pbsConcreteForkingAdversary machine width clock q pkLen) n =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype Bool).bind fun coin =>
          ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun β =>
            (ProbComp.eval (pbsConcreteForkPairFromKey F machine width (clock, q, pkLen) n d
              (encPbsKeyPairWord (F.encode d (F.pbsEmbedKeyPair d coin α β).1,
                F.encode d (F.pbsEmbedKeyPair d coin α β).2)) coin)).map fun guess =>
              decide ((ofBits guess : ZMod (F.order d)) = α) := by
  unfold discreteLogGame pbsConcreteForkingAdversary pbsConcreteForkCore
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, ProbComp.eval_bind,
    PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun α => ?_)
  rw [← eval_sampleList_one_eq_bool, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun coinWord => ?_)
  simp only [Function.comp_def, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun β => ?_)
  by_cases hcoin : coinWord = [true]
  · simp [hcoin, pbsEmbedKeyPair, F.smul_encode, ← PMF.bind_pure_comp, Function.comp_def]
  · have hbeq : (coinWord == [true]) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hcoin)
    simp [hcoin, hbeq, pbsEmbedKeyPair, F.smul_encode, ← PMF.bind_pure_comp, Function.comp_def]

private theorem closeTo_pbsIdealConcreteAdversaryGame_discreteLogGame (F : PrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (clock q pkLen n : ℕ) (d : F.Desc) :
    CloseTo (pbsIdealConcreteAdversaryGame F machine width clock q pkLen n d)
      (F.discreteLogGame (fun _ => PMF.pure d)
        (F.pbsConcreteForkingAdversary machine width clock q pkLen) n) (1 / 2 ^ n : ℝ≥0) := by
  rw [pbsIdealConcreteAdversaryGame, discreteLogGame_pbsConcreteForkingAdversary_eq]
  peel_binds _ _
  exact (F.closeTo_uniform_sampleExp n d).bind_left _

private theorem pbsIdealConcreteAdversaryGame_branch (F : PrimeOrderGroupFamily) {k : ℕ}
    {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (clock q pkLen n : ℕ) (d : F.Desc) (hm : 2 ^ width n ≤ F.order d) (coin : Bool) :
    (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun α =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
        (ProbComp.eval (pbsConcreteForkPairFromKey F machine width (clock, q, pkLen) n d
          (encPbsKeyPairWord
            (F.encode d (F.pbsEmbedKeyPair d coin α β).1,
              F.encode d (F.pbsEmbedKeyPair d coin α β).2)) coin)).map fun g =>
          decide ((ofBits g : ZMod (F.order d)) = α)) =
    if coin then
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (F.pbsForkBranchPMF d hm n true
            (F.pbsDecodedForger d (concreteCoinForger machine (encBitString (width n))
              pkLen clock q n))
            q q (x • F.generator d, α • F.generator d)).map fun g => decide (g = .inr α)
    else
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (F.pbsForkBranchPMF d hm n false
            (F.pbsDecodedForger d (concreteCoinForger machine (encBitString (width n))
              pkLen clock q n))
            q q (x • F.generator d, α • F.generator d)).map fun g => decide (g = .inl x) := by
  cases coin
  · simp only [pbsEmbedKeyPair, Bool.false_eq_true, ↓reduceIte]
    pmf_swap with x α
    have hmap := map_eval_pbsConcreteForkPairFromKey F machine width n clock q pkLen d hm
      (x • F.generator d, α • F.generator d) false
    rw [← hmap, PMF.map_comp]
    simp [pbsTaggedGuess, Function.comp_def]
  · simp only [pbsEmbedKeyPair, ↓reduceIte]
    pmf_hoist (occ := 2) (PMF.uniformOfFintype (ZMod (F.order d)))
    pmf_swap with x α
    have hmap := map_eval_pbsConcreteForkPairFromKey F machine width n clock q pkLen d hm
      (x • F.generator d, α • F.generator d) true
    rw [← hmap, PMF.map_comp]
    simp [pbsTaggedGuess, Function.comp_def]

private theorem fork_concrete_le_two_mul_ideal (F : PrimeOrderGroupFamily) {k : ℕ}
    {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (clock q pkLen n : ℕ) (d : F.Desc) (hm : 2 ^ width n ≤ F.order d) :
    (Probability.Forking.fork ((F.pbsIdealWitnessKeyGen d).bind fun key =>
        FiatShamir.coins (pbsSampledSimulate F n d hm)
          (F.pbsDecodedForger d (concreteCoinForger machine (encBitString (width n))
            pkLen clock q n)) (q + q) key.2)
      (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString (width n))) (q + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm)
          (F.pbsDecodedForger d (concreteCoinForger machine (encBitString (width n))
            pkLen clock q n))))).map Option.isSome true ≤
      2 * (pbsIdealConcreteAdversaryGame F machine width clock q pkLen n d true) := by
  have hideal : pbsIdealConcreteAdversaryGame F machine width clock q pkLen n d true =
      (2 : ℝ≥0∞)⁻¹ * (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun x =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (F.pbsForkBranchPMF d hm n false
            (F.pbsDecodedForger d (concreteCoinForger machine (encBitString (width n))
              pkLen clock q n))
            q q (x • F.generator d, α • F.generator d)).map
            fun g => decide (g = .inl x)) true +
      (2 : ℝ≥0∞)⁻¹ * (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun x =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (F.pbsForkBranchPMF d hm n true
            (F.pbsDecodedForger d (concreteCoinForger machine (encBitString (width n))
              pkLen clock q n))
            q q (x • F.generator d, α • F.generator d)).map
            fun g => decide (g = .inr α)) true := by
    simp only [pbsIdealConcreteAdversaryGame, pmf_norm]
    pmf_hoist (PMF.uniformOfFintype Bool)
    rw [PMF.bind_apply]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, tsum_bool]
    have hfl := congrArg (· true)
      (pbsIdealConcreteAdversaryGame_branch F machine width clock q pkLen n d hm false)
    have htr := congrArg (· true)
      (pbsIdealConcreteAdversaryGame_branch F machine width clock q pkLen n d hm true)
    simp only [Bool.false_eq_true, ↓reduceIte, ← PMF.bind_pure_comp,
      Function.comp_def] at hfl htr ⊢
    rw [hfl, htr]
  rw [hideal, ← mul_add, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  exact F.fork_isSome_le_sum_pbsForkBranchPMF n d hm
    (F.pbsDecodedForger d (concreteCoinForger machine (encBitString (width n)) pkLen clock q n))
    q q

/-- Every key-pair length bound `∀ u, (F.encode d u).length ≤ uLen` implies encoded `(pk, z)` pair
length at most `3 * uLen + 2`. -/
theorem pbsKeyPairWord_length_le_of_encode_le (F : PrimeOrderGroupFamily) (d : F.Desc) {uLen : ℕ}
    (hu : ∀ u : F.Carrier d, (F.encode d u).length ≤ uLen) (u v : F.Carrier d) :
    (encPbsKeyPairWord (F.encode d u, F.encode d v)).length ≤ 3 * uLen + 2 := by
  have h1 := hu u
  have h2 := hu v
  enc_len [encPbsKeyPairWord]

private theorem keyGen_length_le_of_pair_le (F : PrimeOrderGroupFamily) (n pkLen m : ℕ)
    (d : F.Desc)
    (hpk : ∀ u v : F.Carrier d,
      (encPbsKeyPairWord (F.encode d u, F.encode d v)).length ≤ pkLen) :
    ∀ keys ∈ (F.pbsStaticInfoNativeROMScheme n d m).keyGen.support, keys.1.length ≤ pkLen := by
  intro keys hkeys
  unfold pbsStaticInfoNativeROMScheme pbsStaticInfoEncodedROMScheme pbsStaticInfoKeyGen at hkeys
  simp only [ProbComp.eval_bind, eval_schnorrSigKeyGen, ProbComp.eval_pure] at hkeys
  supp_cases hkeys with ⟨_, ⟨x, -, rfl⟩, _, ⟨α, -, rfl⟩, rfl⟩
  exact hpk (x • F.generator d) (α • F.generator d)

/-- **Concrete ROM EUF-CMA bound** for `pbsStaticInfoNativeROMScheme`: any oracle adversary
realized within `clock` steps and `q` oracle calls on key-pair words up to length `pkLen` has
EUF-CMA success probability at most `pbsConcreteError q n (width n) ε_DL`, where `ε_DL` is the
success probability of `pbsConcreteForkingAdversary machine width clock q pkLen` on `d`. -/
theorem succProbability_wordEufCmaGame_pbsStaticInfoNativeROMScheme_le
    (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (n clock q pkLen : ℕ) (d : F.Desc) (hm : 2 ^ width n ≤ F.order d)
    (hpk : ∀ u v : F.Carrier d,
      (encPbsKeyPairWord (F.encode d u, F.encode d v)).length ≤ pkLen)
    (adv : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hq : ∀ pkz : List Bool, pkz.length ≤ pkLen → (adv pkz).IsQueryBounded q)
    (hadv : ∀ pkz : List Bool, pkz.length ≤ pkLen → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv pkz) s =
        ProbOracleComp.runWith oracle
          (machine.runOracle clock (encProd encUnary encBits (n, pkz))) s) :
    Game.succProbability (wordEufCmaGame (encBitString (width n))
        (F.pbsStaticInfoNativeROMScheme n d (width n)) adv) ≤
      pbsConcreteError q n (width n) (Game.succProbability
        (F.discreteLogGame (fun _ => PMF.pure d)
          (F.pbsConcreteForkingAdversary machine width clock q pkLen) n)) := by
  let A := concreteCoinForger machine (encBitString (width n)) pkLen clock q n
  have heq := wordEufCmaGame_eq_concreteCoinForger (encBitString (width n))
    (F.pbsStaticInfoNativeROMScheme n d (width n)) machine
    (keyGen_length_le_of_pair_le F n pkLen (width n) d hpk) hq hadv
  have hcall := callBounded_concreteCoinForger machine (encBitString (width n)) pkLen clock q n
  have hworld := Game.coe_succProbability_le_add_of_advantage_le (NNReal.coe_le_coe.mpr
    (Game.closeTo_iff_advantage_le.mp
      (F.closeTo_eufCmaGame_pbsStaticInfoNativeROMScheme n d hm A hcall)))
  have hforgery := F.succProbability_eufCmaGame_pbsWordROMScheme_sampled_le n d hm
    (F.pbsDecodedForger d A) (F.callBounded_pbsDecodedForger d hcall)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (PMF.apply_ne_top _ _))
    (fork_concrete_le_two_mul_ideal F machine width clock q pkLen n d hm)
  have hdl := Game.coe_succProbability_le_add_of_advantage_le (NNReal.coe_le_coe.mpr
    (Game.closeTo_iff_advantage_le.mp
      (closeTo_pbsIdealConcreteAdversaryGame_discreteLogGame F machine width clock q pkLen n d)))
  have hdl2 : (2 * pbsIdealConcreteAdversaryGame F machine width clock q pkLen n d true).toReal ≤
      2 * (Game.succProbability (F.discreteLogGame (fun _ => PMF.pure d)
        (F.pbsConcreteForkingAdversary machine width clock q pkLen) n) : ℝ) + 2 / 2 ^ n := by
    simp only [discreteLogGame] at hdl ⊢
    rw [← Game.coe_succProbability_ennreal]
    ennreal_to_real
    have h2 : (2 : ℝ) * ((1 / 2 ^ n : ℝ≥0) : ℝ) = 2 / 2 ^ n := by simp [div_eq_mul_inv]
    linarith
  have hsqrt := Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hdl2 (by positivity : 0 ≤ (q + 1 : ℝ)))
  have hq_le : (q * (q + q) : ℝ) / F.order d ≤ q * (q + q) / 2 ^ width n :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hm)
  rw [← NNReal.coe_le_coe, coe_pbsConcreteError]
  rw [heq]
  have hδ : ((((3 * q + 2 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ) =
      (3 * q + 2 : ℝ) / 2 ^ n := by push_cast; ring
  rw [hδ] at hworld
  have hnum1 : ((9 * q + 2 : ℕ) : ℝ) / 2 ^ n =
      (q + q : ℝ) * (3 / 2 ^ n) + (3 * q + 2 : ℝ) / 2 ^ n := by push_cast; ring
  have hnum2 : ((2 * q ^ 2 + q + 1 : ℕ) : ℝ) / 2 ^ width n =
      (q * (q + q) : ℝ) / 2 ^ width n + (q + 1 : ℝ) / 2 ^ width n := by push_cast; ring
  linarith

/-- **One-shot concrete forking reduction** from any halting oracle machine specification
`ComputesOracleInTime (encProd encBits encBits) t adv` on `pbsStaticInfoNativeROMScheme` across
all security parameters `n` and clocks `clock` covering `t n m` for `m ≤ pkLen n`. -/
theorem exists_pbsConcreteForkingReduction_of_computesOracleInTime (F : PrimeOrderGroupFamily)
    {description : ℕ → F.Desc} {width q pkLen : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hpk : ∀ n (u v : F.Carrier (description n)),
      (encPbsKeyPairWord (F.encode (description n) u, F.encode (description n) v)).length ≤
        pkLen n)
    {t : ℕ → ℕ → ℕ} {adv : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hcomp : ComputesOracleInTime (encProd encBits encBits) t adv)
    (hq : ∀ n (pkz : List Bool), pkz.length ≤ pkLen n → (adv n pkz).IsQueryBounded (q n)) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
        (machine : MultiTapePTM k Bool Control Bool) (C D : ℕ),
      ∀ n clock : ℕ, (∀ m ≤ pkLen n, t n m ≤ clock) →
        ComputesInTimeOn F.encDiscreteLogInput encBits
          (fun (n', d', pk') =>
            C * (n' + (F.encDesc d').length + pk'.length + clock + q n + pkLen n + 1) ^ D)
          (fun (n', d', pk') =>
            F.pbsConcreteForkingAdversary machine width clock (q n) (pkLen n) n' (d', pk')) ∧
        IsPPTOn F.encDiscreteLogInput encBits
          (fun input =>
            F.pbsConcreteForkingAdversary machine width clock (q n) (pkLen n) input.1 input.2) ∧
        Game.succProbability (wordEufCmaGame (encBitString (width n))
            (F.pbsStaticInfoNativeROMScheme n (description n) (width n)) (adv n)) ≤
          pbsConcreteError (q n) n (width n) (Game.succProbability
            (F.discreteLogGame (fun _ => PMF.pure (description n))
              (F.pbsConcreteForkingAdversary machine width clock (q n) (pkLen n)) n)) := by
  obtain ⟨_, k, Control, hfin, machine, hmach⟩ := hcomp
  obtain ⟨C, D, htime⟩ := F.exists_computesInTimeOn_pbsConcreteForkingAdversary machine hwidth
  refine ⟨k, Control, hfin, machine, C, D, fun n clock hclock => ?_⟩
  refine ⟨htime clock (q n) (pkLen n),
    F.isPPTOn_pbsConcreteForkingAdversary machine hwidth clock (q n) (pkLen n),
    F.succProbability_wordEufCmaGame_pbsStaticInfoNativeROMScheme_le machine width n clock (q n)
      (pkLen n) (description n) (hwq n) (hpk n) (adv n) (hq n)
      fun pkz hpkz State oracle s => ?_⟩
  obtain ⟨hlaw, hhalt⟩ := hmach (n, pkz) State oracle s
  have hcfg := run_interpret_runOracleConfigFrom_eq_of_halted machine oracle
    (machine.initialConfig (encProd encUnary encBits (n, pkz))) (hclock pkz.length hpkz) s hhalt
  rw [hlaw, MultiTapePTM.runOracle_eq_map, MultiTapePTM.runOracle_eq_map,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, hcfg]

/-- **Concrete EUF-CMA bound under `WithinDiscreteLogControl`**: plugging any concrete
finite-control discrete-logarithm bound `ε_DL` into `pbsConcreteForkingAdversary` bounds
`wordEufCmaGame` on `pbsStaticInfoNativeROMScheme` at a polynomially bounded `ControlProfile`. -/
theorem succProbability_wordEufCmaGame_pbsStaticInfoNativeROMScheme_le_of_discreteLogControlWithin
    (F : PrimeOrderGroupFamily) {description : ℕ → F.Desc} {width : ℕ → ℕ}
    {ε_DL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame (fun k => PMF.pure (description k)))
      (F.WithinDiscreteLogControl) ε_DL)
    {k : ℕ} {Control : Type} [Finite Control] (machine : MultiTapePTM k Bool Control Bool)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (clock q pkLen : ℕ) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, 2 ^ width n ≤ F.order (description n) →
        (∀ u v : F.Carrier (description n),
          (encPbsKeyPairWord
            (F.encode (description n) u, F.encode (description n) v)).length ≤ pkLen) →
        ∀ adv : List Bool → FunctionOracleComp Bool (List Bool × List Bool),
        (∀ pkz : List Bool, pkz.length ≤ pkLen → (adv pkz).IsQueryBounded q) →
        (∀ pkz : List Bool, pkz.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
          ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv pkz) s =
            ProbOracleComp.runWith oracle
              (machine.runOracle clock (encProd encUnary encBits (n, pkz))) s) →
        Game.succProbability (wordEufCmaGame (encBitString (width n))
            (F.pbsStaticInfoNativeROMScheme n (description n) (width n)) adv) ≤
          pbsConcreteError q n (width n) (ε_DL n B) := by
  obtain ⟨B, hB, hw⟩ :=
    F.exists_withinDiscreteLogControl_pbsConcreteForkingAdversary machine hwidth clock q pkLen
  refine ⟨B, hB, fun n hwq hpk adv hq hadv => ?_⟩
  refine (F.succProbability_wordEufCmaGame_pbsStaticInfoNativeROMScheme_le machine width n clock q
    pkLen (description n) hwq hpk adv hq hadv).trans ?_
  have hbound := hdlog n B (F.pbsConcreteForkingAdversary machine width clock q pkLen) (hw n)
  have hle : Game.succProbability (F.discreteLogGame (fun _ => PMF.pure (description n))
      (F.pbsConcreteForkingAdversary machine width clock q pkLen) n) ≤ ε_DL n B := by
    simpa [discreteLogGame] using hbound
  unfold pbsConcreteError
  gcongr

/-- **Concrete-to-asymptotic EUF-CMA bridge**: concrete `WithinDiscreteLogControl` bounds with
negligible error along polynomially bounded `ControlProfile`s imply full asymptotic unblinded
static-info `ROMSignature.EUFCMA` for `pbsStaticInfoNativeROMScheme`. -/
theorem eufCma_pbsStaticInfoNativeROMScheme_of_discreteLogControlWithin (F : PrimeOrderGroupFamily)
    {description : ℕ → F.Desc}
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    {ε_DL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame (fun k => PMF.pure (description k)))
      (F.WithinDiscreteLogControl) ε_DL)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile →
      Negligible fun n => ε_DL n b) :
    EUFCMA (fun n => encBitString (width n))
      (fun n => F.pbsStaticInfoNativeROMScheme n (description n) (width n)) :=
  DiscreteLog.eufCma_pbsStaticInfoNativeROMScheme (F.discreteLog_of_controlWithin hdlog hneg)
    hdescription hwidth hwq hchallenge

end ConcreteSecurity

/-! ### Explicit `1`-query fixed-group concrete refutation -/

section ConcreteRefutation

/-- `pbsConstGroupForger` makes at most `1` external random-oracle query on every input key word. -/
theorem withinAllQueries_pbsConstGroupForger (F : PrimeOrderGroupFamily) (d₀ : F.Desc)
    (width : ℕ → ℕ) (n : ℕ) :
    Game.WithinAllQueries n 1 (F.pbsConstGroupForger d₀ width) := by
  intro pkz
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.query _)).bind fun _ => .pure _ 0

/-- Exact forgery probability `1` for `pbsConstGroupForger` on constant group `d₀`. -/
theorem wordEufCmaGame_pbsConstGroupForger_eq_one (F : PrimeOrderGroupFamily) (d₀ : F.Desc)
    (width : ℕ → ℕ) (n : ℕ) :
    Game.succProbability (wordEufCmaGame (encBitString (width n))
      (F.pbsStaticInfoNativeROMScheme n d₀ (width n)) (F.pbsConstGroupForger d₀ width n)) = 1 :=
  Game.succProbability_eq_one_iff.mpr (F.wordEufCmaGame_pbsConstGroupForger_eq_true d₀ width n)

/-- **Concrete fixed-group EUF-CMA refutation**: for any resource predicate `Within` satisfied at
`(n, r)` by `pbsConstGroupForger` with error bound `ε n r < 1`, concrete `Game.SuccWithin` fails
over any fixed constant group description `d₀`. -/
theorem not_wordEufCma_pbsStaticInfo_succWithin_const_group (F : PrimeOrderGroupFamily)
    (d₀ : F.Desc) (width : ℕ → ℕ) {Resource : Type*}
    {Within : ℕ → Resource →
      (ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hwithin : Within n r (F.pbsConstGroupForger d₀ width)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin
        (fun forger k => wordEufCmaGame (encBitString (width k))
          (F.pbsStaticInfoNativeROMScheme k d₀ (width k)) (forger k))
        Within ε := by
  refine Game.SuccWithin.not_of_lt n r (F.pbsConstGroupForger d₀ width) hwithin ?_
  rwa [F.wordEufCmaGame_pbsConstGroupForger_eq_one d₀ width n]

/-- **Concrete `1`-query fixed-group refutation**: under `Game.WithinAllQueries`, no error bound
satisfying `ε n 1 < 1` at any parameter `n` holds for `pbsStaticInfoNativeROMScheme` over a fixed
constant group `d₀`. -/
theorem not_wordEufCma_pbsStaticInfo_withinAllQueries_const_group (F : PrimeOrderGroupFamily)
    (d₀ : F.Desc) (width : ℕ → ℕ) {ε : ℕ → ℕ → ℝ≥0} {n : ℕ} (hlt : ε n 1 < 1) :
    ¬ Game.SuccWithin
        (fun forger k => wordEufCmaGame (encBitString (width k))
          (F.pbsStaticInfoNativeROMScheme k d₀ (width k)) (forger k))
        Game.WithinAllQueries ε :=
  F.not_wordEufCma_pbsStaticInfo_succWithin_const_group d₀ width
    (F.withinAllQueries_pbsConstGroupForger d₀ width n) hlt

end ConcreteRefutation

end Cslib.Crypto.PrimeOrderGroupFamily
