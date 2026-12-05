/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH.Concrete
public import CslibFrontier.Crypto.Computational.ElGamal.Decodable
public import CslibFrontier.Crypto.Computational.ElGamal.ProbComp
public import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.OutputPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Closed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExtendTapes
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime

/-!
# Tight Multi-User, Multi-Challenge ElGamal IND-CPA Security

Formalizes multi-user, multi-challenge IND-CPA security for multiplicative ElGamal over any
`DecodablePrimeOrderGroupFamily` ([BonehShoup2023], Section 10.11, Exercise 10.11, p. 426 and
Section 11.5, Exercise 11.5(a), p. 459), following the tight random-self-reducibility paradigm of
Mihir Bellare, Alexandra Boldyreva, and Silvio Micali ("Public-Key Encryption in a Multi-User
Setting: Security Proofs and Improvements", EUROCRYPT 2000, Section 4, Theorem 4.1).

We provide two complementary formulations, both proved with **factor-`1`** tight reductions to
`MultiDDH` and single-instance `DDH` (zero `users n * challenges n` hybrid-argument loss):

1. **Batch multi-user, multi-challenge IND-CPA (`MultiUserBatchAdversary`):** a two-stage closed
   adversary `(choose, guess)` receives `users n` independent public keys, outputs up to
   `challenges n` challenge triples `(userIdx, m₀, m₁)` validated on the fly via `F.isElem`, and
   distinguishes all resulting left/right ciphertexts. In `Game.IndistinguishableWithin`, we prove
   both scalar (`WithinBatchTimeUpTo`, `WithinDDHTimeUpTo`) and schedule (`WithinBatchTime`,
   `WithinDDHTime`) concrete reductions to DDH with factor `2` on left-or-right `advantage` and
   factor `1` on random-bit `guessingAdvantage`, extend them via `sampleExp` to the concrete
   `ProbComp` protocol game using `elGamalEncryptProb`, and recover asymptotic `IsPPT` IND-CPA.
2. **Adaptive LR-oracle multi-user, multi-challenge IND-CPA (`WordOracleComp Unit Bool`):** an
   oracle adversary receives `(d, pks)` and adaptively queries a left-or-right encryption oracle on
   up to `challenges n` encoded `MultiUserChallengeQuery` requests. We prove an exact lazy-vs-eager
   equivalence with `multiDDHRealGame` and `0` left/right advantage under `multiDDHRandomGame`,
   yielding tight concrete query-bounded reductions to `MultiDDH` and `DDH` as well as asymptotic
   `IsOraclePPT` multi-user IND-CPA via `IsOraclePPT.isPPTOn_runState`.

## Scope and modeling differences

* Messages are encoded group elements (`F.Carrier d`), validated by `F.isElem` (matching
  `ElGamal.Decodable`), rather than arbitrary bit-strings via Hashed ElGamal.
* Exponents are drawn modulo `F.order d` exactly in `multiUserBatchGame` / `multiUserAdaptiveGame`
  and via `sampleExp` in `multiUserBatchProbGame` (incurring an explicit `(u + q) / 2 ^ n` error).
* Concrete runtime bounds `Φ` use the multi-tape fair-coin TM model (`WithinTimeOnUpTo` /
  `WithinTimeOnSchedule`) for batch adversaries, while adaptive oracle adversaries combine concrete
  `IsQueryBounded` call counts with `IsOraclePPT` efficiency for `IsOraclePPT.isPPTOn_runState`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.MultiUserPKInput`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.MultiUserChallengeQuery`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.MultiUserChoiceOut`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.MultiUserGuessInput`: typed adversary interface
  records with named `enc_structure` encodings.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.MultiUserBatchAdversary`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.WithinBatchTimeUpTo`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.WithinBatchTime`: batch adversary interface and
  concrete TM runtime predicates.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserBatchGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserBatchGuessGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserBatchProbGame`: ideal, bit-guessing, and
  concrete `ProbComp` batch multi-user IND-CPA games.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserAdaptiveGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserAdaptiveGuessGame`: adaptive LR-oracle
  multi-user ElGamal IND-CPA games.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserBatch_within`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserBatch_within_schedule`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserBatchGuess_within`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserBatchProb_within`: factor-`1` tight
  concrete multi-user ElGamal IND-CPA reductions to single-instance `DDH`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserBatch_indcpa`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserBatchProb_indcpa`: asymptotic strict
  `IsPPT` multi-user ElGamal IND-CPA under `DDH`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_multiUserAdaptiveGame_le_ddh`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserAdaptive_indcpa`: tight concrete
  query-bounded reduction and asymptotic `IsOraclePPT` adaptive multi-user ElGamal IND-CPA.

## References

* [BonehShoup2023], Section 10.11, Exercise 10.11, p. 426; Section 11.5, Exercise 11.5(a), p. 459.
* M. Bellare, A. Boldyreva, S. Micali, *Public-Key Encryption in a Multi-User Setting: Security
  Proofs and Improvements*, EUROCRYPT 2000, Section 4, Theorem 4.1.
-/

public section

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Game PrimeOrderGroupFamily
open scoped ENNReal NNReal

section Encodings

/-- First-stage input to a batch multi-user ElGamal adversary: unary security parameter, public
group description `d`, and `users n` public keys `List (F.Carrier d)`. -/
structure MultiUserPKInput (F : PrimeOrderGroupFamily) where
  /-- The unary security parameter. -/
  secParam : ℕ
  /-- The group parameters. -/
  groupParameters : F.Desc
  /-- Public keys of all users. -/
  publicKeys : List (F.Carrier groupParameters)

/-- Named encoding of `MultiUserPKInput`. -/
enc_structure encMultiUserPKInput (F : PrimeOrderGroupFamily) :
    MultiUserPKInput F where
  secParam : encUnary,
  groupParameters : F.encDesc,
  publicKeys : (encList ⟨F.encode groupParameters, F.encode_injective groupParameters⟩) using
    ((encList ⟨F.encode groupParameters, F.encode_injective groupParameters⟩).injective)

/-- A single left/right multi-user encryption challenge query `(userIdx, leftMsg, rightMsg)`. -/
structure MultiUserChallengeQuery where
  /-- Target user index `i < users n` in binary. -/
  userIdx : ℕ
  /-- Left challenge message word. -/
  leftMsg : List Bool
  /-- Right challenge message word. -/
  rightMsg : List Bool

/-- Named encoding of `MultiUserChallengeQuery`. -/
enc_structure encMultiUserChallengeQuery : MultiUserChallengeQuery where
  userIdx : encNat,
  leftMsg : encBits,
  rightMsg : encBits

/-- Output of the batch adversary's choice phase: challenge queries and private state word. -/
structure MultiUserChoiceOut where
  /-- List of left/right challenge queries. -/
  queries : List MultiUserChallengeQuery
  /-- Opaque state forwarded to `guess`. -/
  advState : List Bool

/-- Named encoding of `MultiUserChoiceOut`. -/
enc_structure encMultiUserChoiceOut : MultiUserChoiceOut where
  queries : (encList encMultiUserChallengeQuery),
  advState : encBits

/-- Second-stage input to a batch multi-user ElGamal adversary: unary security parameter, saved
state, and encoded challenge ciphertexts. -/
structure MultiUserGuessInput where
  /-- The unary security parameter. -/
  secParam : ℕ
  /-- State saved from the choice phase. -/
  advState : List Bool
  /-- List of encoded challenge ciphertexts. -/
  ciphertexts : List (List Bool)

/-- Named encoding of `MultiUserGuessInput`. -/
enc_structure encMultiUserGuessInput : MultiUserGuessInput where
  secParam : encUnary,
  advState : encBits,
  ciphertexts : (encList encBits)

/-- Canonical polynomial-time decoder for `encMultiUserChallengeQuery` requests. -/
@[expose] def decodeQueryWord (w : List Bool) : Option MultiUserChallengeQuery :=
  let u := undelimit w
  let rest := dropDelimited w
  let m0 := undelimit rest
  let m1 := dropDelimited rest
  let q : MultiUserChallengeQuery := ⟨ofBits u, m0, m1⟩
  if encMultiUserChallengeQuery q == w then some q else none

theorem decodeQueryWord_encode (q : MultiUserChallengeQuery) :
    decodeQueryWord (encMultiUserChallengeQuery q) = some q := by
  simp [decodeQueryWord, encMultiUserChallengeQuery_apply]

theorem encode_of_decodeQueryWord_eq_some {w : List Bool} {q : MultiUserChallengeQuery}
    (h : decodeQueryWord w = some q) : encMultiUserChallengeQuery q = w := by
  simp only [decodeQueryWord, beq_iff_eq] at h
  split_ifs at h with heq
  cases h
  exact heq

@[fun_prop] theorem computableInPolyTime_decodeQueryWord :
    ComputableInPolyTime decodeQueryWord encBits (encSilentOption encMultiUserChallengeQuery) := by
  unfold decodeQueryWord
  have hb : ComputableInPolyTime (fun w : List Bool => ofBits (undelimit w)) encBits encNat :=
    ComputableInPolyTime.bitsToNat.comp' ComputableInPolyTime.undelimit
  have hq : ComputableInPolyTime
      (fun w : List Bool => (ofBits (undelimit w),
        (undelimit (dropDelimited w), dropDelimited (dropDelimited w))))
      encBits (encProd encNat (encProd encBits encBits)) := by fun_prop
  have h2 : ComputableInPolyTime
      (fun w : List Bool =>
        MultiUserChallengeQuery.mk (ofBits (undelimit w))
          (undelimit (dropDelimited w)) (dropDelimited (dropDelimited w)))
      encBits encMultiUserChallengeQuery :=
    hq.of_enc_eq fun w => by simp [encMultiUserChallengeQuery_apply]
  have hraw : ComputableInPolyTime
      (fun w : List Bool => encMultiUserChallengeQuery
        ⟨ofBits (undelimit w), undelimit (dropDelimited w), dropDelimited (dropDelimited w)⟩)
      encBits encBits :=
    h2.of_enc_eq fun _ => rfl
  have hcond := ComputableInPolyTime.beq hraw ComputableInPolyTime.id'
  have hite := hcond.ite'
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) hraw)
    (ComputableInPolyTime.const [])
  refine hite.of_enc_eq fun w => ?_
  dsimp only
  split_ifs with h
  · simp [encSilentOption_some, encBits_apply]
  · simp [encSilentOption_none, encBits_apply]

end Encodings

section SharedHelpers

private theorem encCarrierList_eq_map (F : PrimeOrderGroupFamily) (d : F.Desc)
    (l : List (F.Carrier d)) :
    encList ⟨F.encode d, F.encode_injective d⟩ l = encList encBits (l.map (F.encode d)) := by
  simp [encList, List.flatMap_map, Function.comp_def]

private theorem elemGuard_eq_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (m : List Bool) (hm : F.isElem (d, m) = true) :
    ∃ x : ZMod (F.order d), m = F.encode d (x • F.generator d) := by
  obtain ⟨y, _, hy⟩ := F.exists_decode_eq_some_of_isElem hm
  obtain ⟨x, rfl⟩ := F.smul_generator_surjective d y
  exact ⟨x, hy.symm⟩

private theorem add_encode_smul (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (w : F.Carrier d) (x : ZMod (F.order d)) :
    F.add (d, F.encode d w, F.encode d (x • F.generator d)) =
      F.encode d (w + x • F.generator d) :=
  F.add_encode d w (x • F.generator d)

private theorem guessingAdvantage_uniform_bool_eq (g : Bool → Game) :
    Game.guessingAdvantage
      (do let b ← PMF.uniformOfFintype Bool; let r ← g b; PMF.pure (b == r)) =
      (1 / 2 : ℝ≥0) * Game.advantage (g false) (g true) := by
  apply NNReal.coe_injective
  rw [Game.coe_guessingAdvantage, NNReal.coe_mul, Game.coe_advantage]
  have heq :
      (do let b ← PMF.uniformOfFintype Bool; let r ← g b; PMF.pure (b == r)) =
      ((PMF.uniformOfFintype Bool).bind fun bit =>
        ((g bit).map Bool.not).map (fun r => r ^^ bit)) := by
    simp only [PMF.monad_bind_eq_bind]
    congr 1; funext bit
    rw [PMF.map_comp, ← PMF.bind_pure_comp]
    congr 1; funext r
    cases bit <;> cases r <;> rfl
  rw [heq, Game.succProbability_uniform_bool_xor]
  have hs_not (b : Bool) :
      (Game.succProbability ((g b).map Bool.not) : ℝ) = 1 - Game.succProbability (g b) := by
    have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (Game.succProbability_add_failProbability (g b))
    have hm : ((g b).map Bool.not) true = g b false := by simp [PMF.map_apply]
    simp only [NNReal.coe_add, NNReal.coe_one, Game.succProbability, Game.failProbability,
      hm, ENNReal.coe_toNNReal_eq_toReal] at h ⊢
    linarith
  rw [hs_not false, hs_not true]
  have hdiv : ((1 + (1 - (Game.succProbability (g false) : ℝ)) -
      (1 - (Game.succProbability (g true) : ℝ))) / 2 - 1 / 2) =
      -((Game.succProbability (g false) : ℝ) - Game.succProbability (g true)) / 2 := by ring
  rw [hdiv, abs_div, abs_neg, Nat.abs_ofNat]
  push_cast
  ring

private theorem piFin_prod_uniformOfFintype (G : Type*) [Fintype G] [Nonempty G] (u q : ℕ) :
    (PMF.iid (PMF.iid (PMF.uniformOfFintype G) q) u).map
        (fun f (p : Fin u × Fin q) => f p.1 p.2) =
      PMF.uniformOfFintype (Fin u × Fin q → G) := by
  have hiid : ∀ k, PMF.iid (PMF.uniformOfFintype G) k = PMF.uniformOfFintype (Fin k → G) :=
    PMF.iid_uniformOfFintype
  rw [hiid q]
  simp_rw [PMF.iid_eq_pi, PMF.pi_uniformOfFintype]
  exact PMF.uniformOfFintype_map_equiv (Equiv.curry (Fin u) (Fin q) G).symm

end SharedHelpers

section KeepInputTime

open Turing MultiTapeMachine MultiTapePTM

private theorem prefix_keep_ready {kK kP : ℕ} {StateK StateP : Type}
    (tmK : MultiTapeTM kK Bool StateK) (mP : MultiTapePTM kP Bool StateP)
    {x pre : List Bool} {tk sk : ℕ} (ht : tmK.ComputesTidilyInTimeAndSpace x pre tk sk) :
    let kMax := max kK kP
    let mK : MultiTapePTM kMax Bool StateK :=
      (ofDeterministic tmK).extendTapes (Fin.castLEEmb (le_max_left kK kP))
    let mS : MultiTapePTM kMax Bool StateP :=
      mP.extendTapes (Fin.castLEEmb (le_max_right kK kP))
    ∃ ready : Config kMax Bool StateK Empty x,
      ProbComp.eval (mK.runClosedConfigFrom tk (MultiTapeMachine.initialConfig mK x)) =
        PMF.pure ready ∧
      ready.tapes.state = none ∧
      Sequential.start mS ready = (MultiTapeMachine.initialConfig mS x).prependOutput pre := by
  intro kMax mK mS
  have hrunK : tmK.runFrom (Turing.wordsCfg x (some tmK.q₀) (fun _ => []) []) tk =
      Turing.wordsCfg x none (fun _ => []) pre := by
    obtain ⟨_, _, hrun, ⟨rfl, rfl⟩, _⟩ :=
      Turing.MultiTapeTM.transformsTapes_iff_runFrom.mp ht x (fun _ => []) [] ⟨rfl, rfl⟩
    exact hrun
  refine ⟨{ MultiTapeMachine.initialConfig mK x with
      tapes := Turing.wordsCfg x none (fun _ => []) pre }, ?_, rfl, ?_⟩
  · have hinitK : MultiTapeMachine.initialConfig mK x =
        (MultiTapeMachine.initialConfig (ofDeterministic tmK) x).embed
          (Fin.castLEEmb (le_max_left kK kP)) (fun _ _ => none) (fun _ => 0) :=
      MultiTapeMachine.initialConfig_extendTapes _ _ _
    rw [hinitK, runClosedConfigFrom, MultiTapePTM.runConfigFrom_embed, ProbComp.eval_map,
      ← runClosedConfigFrom, eval_runClosedConfigFrom_ofDeterministic, PMF.pure_map]
    congr 1
    apply Config.ext _ (funext fun e : Empty => e.elim)
    rw [show (MultiTapeMachine.initialConfig (ofDeterministic tmK) x).tapes =
      Turing.wordsCfg x (some tmK.q₀) (fun _ => []) [] from Cfg.init_eq_wordsCfg _ _, hrunK]
    dsimp only [Config.embed, Turing.wordsCfg]
    simp only [embed, Cfg.mk.injEq, true_and, and_true]
    exact ⟨funext fun j => by split <;> exact funext fun i => by cases i <;> rfl,
      funext fun j => by split <;> rfl⟩
  · apply Config.ext _ (funext fun e => e.elim)
    simp [Sequential.start, Config.prependOutput, MultiTapeMachine.initialConfig,
      Turing.wordsCfg, Cfg.prependOutput, Cfg.withState]

private theorem exists_delimitInputOverhead {α : Type} (input : α ↪ List Bool) :
    ∃ (c d kk : ℕ) (StateK : Type), ∃ _ : Finite StateK,
      ∃ tmK : MultiTapeTM kk Bool StateK,
        ∀ a : α, tmK.ComputesTidilyInTimeAndSpace (input a) (encBits ((delimit ∘ ⇑input) a))
          (c * ((input a).length + 1) ^ d) (c * ((input a).length + 1) ^ d) := by
  obtain ⟨ck, dk, kk, StateK, hfinK, tmK, htmK⟩ :=
    Turing.MultiTapeTM.Internal.NormalForm.polyTime
      (ComputableInPolyTime.delimit.comp (ComputableInPolyTime.of_eq fun _ => rfl) :
        ComputableInPolyTime (fun a => delimit (input a)) input encBits)
  exact ⟨ck, dk, kk, StateK, hfinK, tmK, htmK⟩

private noncomputable def keepInputTime {α : Type} (input : α ↪ List Bool) (L : ℕ) : ℕ :=
  let c := Classical.choose (exists_delimitInputOverhead input)
  let d := Classical.choose (Classical.choose_spec (exists_delimitInputOverhead input))
  c * (L + 1) ^ d

private theorem keepInputTime_monotone {α : Type} (input : α ↪ List Bool) :
    Monotone (keepInputTime input) := by
  intro a b hab
  dsimp only [keepInputTime]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) _)

private theorem keepInputTime_polyBounded {α : Type} (input : α ↪ List Bool) :
    PolynomiallyBounded (keepInputTime input) := by
  change PolynomiallyBounded (fun L => _ * (L + 1) ^ _)
  exact (PolynomiallyBounded.const _).mul ((PolynomiallyBounded.id.add (.const 1)).pow _)

private theorem eval_seq_keep {α : Type} {input : α ↪ List Bool}
    {tk tp : ℕ}
    {kk kp : ℕ} {StateK StateP : Type}
    (tmK : MultiTapeTM kk Bool StateK) (mP : MultiTapePTM kp Bool StateP)
    {a : α}
    (htmK : tmK.ComputesTidilyInTimeAndSpace (input a) (encBits ((delimit ∘ ⇑input) a)) tk tk)
    (hmP_halt : ∀ final ∈ (ProbComp.eval (mP.runClosedConfigFrom tp
        (MultiTapeMachine.initialConfig mP (input a)))).support,
      final.tapes.state = none) :
    let kMax := max kk kp
    let mK : MultiTapePTM kMax Bool StateK :=
      (ofDeterministic tmK).extendTapes (Fin.castLEEmb (le_max_left kk kp))
    let mS : MultiTapePTM kMax Bool StateP :=
      mP.extendTapes (Fin.castLEEmb (le_max_right kk kp))
    ProbComp.eval ((mK.seq mS).runClosedConfigFrom (tk + tp)
      (MultiTapeMachine.initialConfig (mK.seq mS) (input a))) =
    PMF.map (Sequential.right ∘ fun f => f.prependOutput (delimit (input a)))
      (ProbComp.eval (mS.runClosedConfigFrom tp
        (MultiTapeMachine.initialConfig mS (input a)))) := by
  intro kMax mK mS
  let pre := delimit (input a)
  obtain ⟨ready, hcfgK, hreadyState, hstart⟩ := prefix_keep_ready tmK mP htmK
  have hcfgK' : ProbComp.eval
      (mK.runClosedConfigFrom tk (MultiTapeMachine.initialConfig mK (input a))) =
      PMF.pure ready := hcfgK
  have hhaltK : ∀ r ∈ (ProbComp.eval
      (mK.runClosedConfigFrom tk (MultiTapeMachine.initialConfig mK (input a)))).support,
      r.tapes.state = none := by
    intro r hr; rw [hcfgK', PMF.mem_support_pure_iff] at hr; rw [hr]; exact hreadyState
  have hS_pre :
      mS.runClosedConfigFrom tp (Sequential.start mS ready) =
        (fun f => f.prependOutput pre) <$>
          mS.runClosedConfigFrom tp (MultiTapeMachine.initialConfig mS (input a)) := by
    rw [hstart]
    exact runConfigFrom_prependOutput mS _ _ tp (MultiTapeMachine.initialConfig mS (input a)) pre
  have hhaltS : ∀ r ∈ (ProbComp.eval
      (mK.runClosedConfigFrom tk (MultiTapeMachine.initialConfig mK (input a)))).support,
      ∀ final ∈ (ProbComp.eval (mS.runClosedConfigFrom tp (Sequential.start mS r))).support,
        final.tapes.state = none := by
    intro r hr final hfinal
    rw [hcfgK', PMF.mem_support_pure_iff] at hr; subst hr
    rw [hS_pre, ProbComp.eval_map, PMF.mem_support_map_iff] at hfinal
    obtain ⟨f, hf, rfl⟩ := hfinal
    rw [MultiTapeMachine.initialConfig_extendTapes, runClosedConfigFrom,
      MultiTapePTM.runConfigFrom_embed, ProbComp.eval_map, PMF.mem_support_map_iff] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := hf
    simp only [Config.prependOutput, Config.embed, Cfg.prependOutput, embed]
    exact hmP_halt f₀ hf₀
  have hseq := eval_runClosedConfigFrom_seq mK mS (MultiTapeMachine.initialConfig mK (input a))
    tk tp hhaltK hhaltS
  rw [show Sequential.left mS (MultiTapeMachine.initialConfig mK (input a)) =
    MultiTapeMachine.initialConfig (mK.seq mS) (input a) from rfl, hcfgK',
    PMF.monad_bind_eq_bind, PMF.pure_bind,
    hS_pre, ProbComp.eval_map, PMF.map_comp] at hseq
  exact hseq

private theorem computesInTimeOn_keep {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {t : α → ℕ} {prog : α → ProbComp β}
    (hprog : ComputesInTimeOn input output t prog) :
    ComputesInTimeOn input (encProd input output)
      (fun a => keepInputTime input (input a).length + t a)
      (fun a => (fun b => (a, b)) <$> prog a) := by
  obtain ⟨kk, StateK, hfinK, tmK, htmK⟩ :=
    Classical.choose_spec (Classical.choose_spec (exists_delimitInputOverhead input))
  obtain ⟨kp, StateP, hfinP, mP, hmP⟩ := hprog
  let kMax := max kk kp
  let eP : Fin kp ↪ Fin kMax := Fin.castLEEmb (le_max_right kk kp)
  let mK : MultiTapePTM kMax Bool StateK :=
    (ofDeterministic tmK).extendTapes (Fin.castLEEmb (le_max_left kk kp))
  let mS : MultiTapePTM kMax Bool StateP := mP.extendTapes eP
  refine ⟨kMax, StateK ⊕ StateP, inferInstance, mK.seq mS, fun a => ?_⟩
  let tk := keepInputTime input (input a).length
  let pre := delimit (input a)
  have hseq : ProbComp.eval ((mK.seq mS).runClosedConfigFrom (tk + t a)
      (MultiTapeMachine.initialConfig (mK.seq mS) (input a))) =
      PMF.map (Sequential.right ∘ fun f => f.prependOutput pre)
        (ProbComp.eval (mS.runClosedConfigFrom (t a)
          (MultiTapeMachine.initialConfig mS (input a)))) :=
    eval_seq_keep tmK mP (htmK a) (hmP a).2
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [show keepInputTime input (input a).length = tk from rfl, runClosed_eq_map]
    simp only [ProbComp.eval_map]
    rw [hseq, PMF.map_comp, PMF.map_comp]
    have hrunS : (ProbComp.eval (mS.runClosedConfigFrom (t a)
        (MultiTapeMachine.initialConfig mS (input a)))).map (fun f => f.tapes.output) =
        (ProbComp.eval (prog a)).map output := by
      have hmS := runClosed_extendTapes mP eP (t a) (input a)
      rw [← ProbComp.eval_map, ← runClosed_eq_map, hmS, (hmP a).1]
    have hrhs : PMF.map (fun out => pre ++ out)
        (PMF.map (fun f : Config kMax Bool StateP Empty (input a) => f.tapes.output)
          (mS.runClosedConfigFrom (t a) (MultiTapeMachine.initialConfig mS (input a))).eval) =
        PMF.map ((fun out => pre ++ out) ∘
            fun f : Config kMax Bool StateP Empty (input a) => f.tapes.output)
          (mS.runClosedConfigFrom (t a) (MultiTapeMachine.initialConfig mS (input a))).eval :=
      PMF.map_comp _ _ _
    have hfn : ((fun final : Config kMax Bool (StateK ⊕ StateP) Empty (input a) =>
        final.tapes.output) ∘ Sequential.right ∘ fun f => f.prependOutput pre) =
        (fun out => pre ++ out) ∘
          fun f : Config kMax Bool StateP Empty (input a) => f.tapes.output :=
      funext fun _ => rfl
    rw [hfn, ← hrhs, hrunS, PMF.map_comp]
    congr 1
  · intro final hfinal
    have hfinal' : final ∈
        ((mK.seq mS).runClosedConfigFrom (tk + t a)
          (MultiTapeMachine.initialConfig (mK.seq mS) (input a))).eval.support := hfinal
    rw [hseq, PMF.mem_support_map_iff] at hfinal'
    obtain ⟨f, hf, rfl⟩ := hfinal'
    rw [MultiTapeMachine.initialConfig_extendTapes, runClosedConfigFrom,
      MultiTapePTM.runConfigFrom_embed, ProbComp.eval_map, PMF.mem_support_map_iff] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := hf
    simp only [Config.prependOutput, Config.embed, Cfg.prependOutput, embed]
    rw [(hmP a).2 f₀ hf₀]
    rfl

private theorem withinTimeOnUpTo_keep {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {secParam : α → ℕ} {lenBound : ℕ → ℕ}
    {n t : ℕ} {prog : α → ProbComp β}
    (hprog : WithinTimeOnUpTo input output secParam lenBound n t prog) :
    WithinTimeOnUpTo input (encProd input output) secParam lenBound n
      (keepInputTime input (lenBound n) + t) (fun a => (fun b => (a, b)) <$> prog a) := by
  obtain ⟨T, hT, hcomp⟩ := hprog
  refine ⟨fun k L => keepInputTime input L + T k L, fun L hL => ?_, computesInTimeOn_keep hcomp⟩
  exact Nat.add_le_add (keepInputTime_monotone input hL) (hT L hL)

private theorem withinTimeOnSchedule_keep {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {n : ℕ} {T : ℕ → ℕ} {prog : α → ProbComp β}
    (hprog : WithinTimeOnSchedule input output n T prog) :
    WithinTimeOnSchedule input (encProd input output) n
      (fun L => keepInputTime input L + T L) (fun a => (fun b => (a, b)) <$> prog a) :=
  computesInTimeOn_keep hprog

end KeepInputTime

section BatchDefinitions

variable (F : DecodablePrimeOrderGroupFamily)

/-- Two-stage closed adversary in the batch multi-user, multi-challenge ElGamal IND-CPA game:
`choose` sees `users n` public keys and outputs challenge triples `(userIdx, m₀, m₁)` plus saved
state `advState`; `guess` sees `advState` and all resulting ciphertexts and outputs a bit. -/
structure MultiUserBatchAdversary (F : PrimeOrderGroupFamily) where
  /-- First stage producing challenge queries and saved state. -/
  choose : ℕ → (d : F.Desc) → List (F.Carrier d) → ProbComp MultiUserChoiceOut
  /-- Second stage distinguishing the challenge ciphertexts. -/
  guess : ℕ → List Bool → List (List Bool) → ProbComp Bool

/-- Uniform strict-PPT predicate on a `MultiUserBatchAdversary`. -/
@[expose] def MultiUserBatchAdversary.IsPPT {F : PrimeOrderGroupFamily}
    (A : MultiUserBatchAdversary F) : Prop :=
  IsPPTOn (encMultiUserPKInput F) encMultiUserChoiceOut
      (fun x => A.choose x.secParam x.groupParameters x.publicKeys) ∧
    IsPPTOn encMultiUserGuessInput encBool
      (fun x => A.guess x.secParam x.advState x.ciphertexts)

/-- Scalar concrete runtime predicate on a `MultiUserBatchAdversary` at security parameter `n`:
`choose` runs in at most `t.1` steps on inputs of length `≤ chooseLen n` and `guess` runs in at
most `t.2` steps on inputs of length `≤ guessLen n`. -/
@[expose] def WithinBatchTimeUpTo {F : PrimeOrderGroupFamily}
    (chooseLen : ℕ → ℕ) (guessLen : ℕ → ℕ → ℕ) (n : ℕ) (t : ℕ × ℕ)
    (A : MultiUserBatchAdversary F) : Prop :=
  WithinTimeOnUpTo (encMultiUserPKInput F) encMultiUserChoiceOut (fun x => x.secParam)
      chooseLen n t.1 (fun x => A.choose x.secParam x.groupParameters x.publicKeys) ∧
    WithinTimeOnUpTo encMultiUserGuessInput encBool (fun x => x.secParam)
      (fun k => guessLen k t.1) n t.2 (fun x => A.guess x.secParam x.advState x.ciphertexts)

/-- Length-schedule concrete runtime predicate on a `MultiUserBatchAdversary`. -/
@[expose] def WithinBatchTime {F : PrimeOrderGroupFamily} (n : ℕ) (T : (ℕ → ℕ) × (ℕ → ℕ))
    (A : MultiUserBatchAdversary F) : Prop :=
  WithinTimeOnSchedule (encMultiUserPKInput F) encMultiUserChoiceOut n T.1
      (fun x => A.choose x.secParam x.groupParameters x.publicKeys) ∧
    WithinTimeOnSchedule encMultiUserGuessInput encBool n T.2
      (fun x => A.guess x.secParam x.advState x.ciphertexts)

/-- On-the-fly admissibility check for batch multi-user queries: at most `q` queries, each
targeting user `i < u` with valid group-element messages checked by `F.isElem`. -/
@[expose] def batchQueriesValid (u q : ℕ) (d : F.Desc)
    (queries : List MultiUserChallengeQuery) : Bool :=
  decide (queries.length ≤ q) &&
    queries.all fun qry =>
      decide (qry.userIdx < u) && F.isElem (d, qry.leftMsg) && F.isElem (d, qry.rightMsg)

@[fun_prop] theorem computableInPolyTime_batchQueriesValid {α : Type} {enc : α ↪ List Bool}
    {u q : α → ℕ} {d : α → F.Desc} {queries : α → List MultiUserChallengeQuery}
    (hu : ComputableInPolyTime u enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hqueries : ComputableInPolyTime queries enc (encList encMultiUserChallengeQuery)) :
    ComputableInPolyTime (fun x => F.batchQueriesValid (u x) (q x) (d x) (queries x))
      enc encBool := by
  unfold batchQueriesValid
  have hlen : ComputableInPolyTime (fun x => decide ((queries x).length ≤ q x)) enc encBool :=
    ComputableInPolyTime.unary_le'
      ((ComputableInPolyTime.length encMultiUserChallengeQuery).comp hqueries) hq
  have hu_bin : ComputableInPolyTime (fun x => (u x, d x)) enc (encProd encUnary F.encDesc) :=
    hu.prod hd
  have htest : ComputableInPolyTime
      (fun pair : (ℕ × F.Desc) × MultiUserChallengeQuery =>
        decide (pair.2.userIdx < pair.1.1) &&
          F.isElem (pair.1.2, pair.2.leftMsg) &&
          F.isElem (pair.1.2, pair.2.rightMsg))
      (encProd (encProd encUnary F.encDesc) encMultiUserChallengeQuery) encBool := by
    have hidx : ComputableInPolyTime
        (fun p : (ℕ × F.Desc) × MultiUserChallengeQuery => p.2.userIdx)
        (encProd (encProd encUnary F.encDesc) encMultiUserChallengeQuery) encNat := by fun_prop
    have hu_n : ComputableInPolyTime
        (fun p : (ℕ × F.Desc) × MultiUserChallengeQuery => p.1.1)
        (encProd (encProd encUnary F.encDesc) encMultiUserChallengeQuery) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hlt := ComputableInPolyTime.binary_lt' hidx hu_n
    have he1 : ComputableInPolyTime
        (fun p : (ℕ × F.Desc) × MultiUserChallengeQuery => F.isElem (p.1.2, p.2.leftMsg))
        (encProd (encProd encUnary F.encDesc) encMultiUserChallengeQuery) encBool :=
      F.computableInPolyTime_isElem.comp (by fun_prop)
    have he2 : ComputableInPolyTime
        (fun p : (ℕ × F.Desc) × MultiUserChallengeQuery => F.isElem (p.1.2, p.2.rightMsg))
        (encProd (encProd encUnary F.encDesc) encMultiUserChallengeQuery) encBool :=
      F.computableInPolyTime_isElem.comp (by fun_prop)
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hlt.prod he1)).prod he2)
  exact ComputableInPolyTime.bool_and.comp
    (hlen.prod (ComputableInPolyTime.allWith htest hu_bin hqueries))

/-- Compute challenge ciphertexts for a batch query list given public keys `pks` and challenge
exponents `β`. -/
@[expose] def batchChallengeCts (bit : Bool) (d : F.Desc) (pks : List (F.Carrier d))
    (queries : List MultiUserChallengeQuery) (β : List (ZMod (F.order d))) : List (List Bool) :=
  queries.zipIdx.map fun (qry, k) =>
    let u := pks.getD qry.userIdx 0
    let b := β.getD k 0
    let msg := if bit then qry.rightMsg else qry.leftMsg
    encProd encBits encBits (F.encode d (b • F.generator d), F.add (d, F.encode d (b • u), msg))

/-- Ideal exact-uniform batch multi-user, multi-challenge ElGamal IND-CPA game. -/
@[expose] noncomputable def multiUserBatchGame (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily)
    (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (users n)
  let pks := List.ofFn fun i => α i • F.generator d
  let out ← ProbComp.eval (A.choose n d pks)
  if F.batchQueriesValid (users n) (challenges n) d out.queries then
    let β ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) out.queries.length
    let cts := F.batchChallengeCts bit d pks out.queries (List.ofFn β)
    ProbComp.eval (A.guess n out.advState cts)
  else
    PMF.pure false

/-- Random-bit guessing version of `multiUserBatchGame` (for factor-`1` guessing bias). -/
@[expose] noncomputable def multiUserBatchGuessGame (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily)
    (n : ℕ) : Game := do
  let b ← PMF.uniformOfFintype Bool
  let r ← F.multiUserBatchGame setup users challenges A b n
  PMF.pure (b == r)

/-- Concrete `ProbComp` batch multi-user, multi-challenge ElGamal IND-CPA game using `sampleExp`
keys and `F.elGamalEncryptProb` for every challenge query. -/
@[expose] noncomputable def multiUserBatchProbGame (d : ℕ → F.Desc)
    (users challenges : ℕ → ℕ) (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily)
    (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let α ← OracleComp.replicate (users n) (F.sampleExp n (d n))
  let pks := α.map fun a => (a : ZMod (F.order (d n))) • F.generator (d n)
  let out ← A.choose n (d n) pks
  if F.batchQueriesValid (users n) (challenges n) (d n) out.queries then
    let cts ← out.queries.mapM fun qry =>
      let pk := encProd F.encDesc encBits (d n, F.encode (d n) (pks.getD qry.userIdx 0))
      let msg := if bit then qry.rightMsg else qry.leftMsg
      F.elGamalEncryptProb (fun _ m => m) d n pk msg
    A.guess n out.advState cts
  else
    return false

/-- Multi-DDH distinguisher realizing the Bellare–Boldyreva–Micali batch reduction. -/
@[expose] noncomputable def batchToMultiDDH (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (bit : Bool) :
    F.toPrimeOrderGroupFamily.MultiDDHDistinguisher :=
  fun n d blocks => do
    let pks := blocks.map Prod.fst
    let out ← A.choose n d pks
    let ok := blocks.length == users n &&
      blocks.all (fun b => b.2.length == challenges n) &&
      F.batchQueriesValid (users n) (challenges n) d out.queries
    let cts := if ok then
      out.queries.zipIdx.map fun (qry, k) =>
        let pair := (blocks.getD qry.userIdx (0, [])).2.getD k (0, 0)
        let msg := if bit then qry.rightMsg else qry.leftMsg
        encProd encBits encBits (F.encode d pair.1, F.add (d, F.encode d pair.2, msg))
    else []
    let ans ← A.guess n (if ok then out.advState else []) cts
    return ok && ans

end BatchDefinitions

section BatchReductions

variable {F : DecodablePrimeOrderGroupFamily}

private theorem withinTimeOnUpTo_bind {α β γ : Type}
    {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {secIn : α → ℕ} {secMid : β → ℕ} {inLen midLen : ℕ → ℕ}
    {gen : α → ProbComp β} {cont : β → ProbComp γ} {n t1 t2 : ℕ}
    (hgen : WithinTimeOnUpTo input middle secIn inLen n t1 gen)
    (hsec : ∀ a b, b ∈ (ProbComp.eval (gen a)).support → secMid b = secIn a)
    (hcont : WithinTimeOnUpTo middle output secMid midLen n t2 cont)
    (hlen : t1 ≤ midLen n) :
    WithinTimeOnUpTo input output secIn inLen n (2 * t1 + t2 + 4) (fun a => gen a >>= cont) := by
  obtain ⟨T1, hT1, hcomp1⟩ := hgen
  obtain ⟨T2, hT2, hcomp2⟩ := hcont
  let supT : ℕ → ℕ → ℕ := fun k L => (Finset.range (T1 k L + 1)).sup (fun m => T2 k m)
  refine ⟨fun k L => 2 * T1 k L + supT k L + 4, fun L hL => ?_, ?_⟩
  · have hsup : supT n L ≤ t2 := Finset.sup_le fun m hm =>
      hT2 m ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans ((hT1 L hL).trans hlen))
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 (hT1 L hL)) hsup) 4
  · refine hcomp1.bind hcomp2 fun a b hb => ?_
    rw [hsec a b hb]
    exact Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le (hcomp1.length_le a hb)))

private theorem withinTimeOnUpTo_preprocess_le {α β γ : Type}
    {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {secIn : α → ℕ} {secMid : β → ℕ} {inLen midLen : ℕ → ℕ}
    {tf sf : ℕ → ℕ} {prepare : α → β} {prog : β → ProbComp γ} {n t : ℕ}
    (hprog : WithinTimeOnUpTo middle output secMid midLen n t prog)
    (hprep : ComputableInTimeAndSpace prepare input middle (fun a => tf (input a).length)
      (fun a => sf (input a).length))
    (hm : Monotone tf) (hsec : ∀ a, secMid (prepare a) = secIn a)
    (hlen : ∀ a, (middle (prepare a)).length ≤ (input a).length)
    (hle : inLen n ≤ midLen n) :
    WithinTimeOnUpTo input output secIn inLen n (2 * tf (inLen n) + t + 4)
      (fun a => prog (prepare a)) := by
  obtain ⟨T, hT, hcomp⟩ := hprog
  refine ⟨fun k L => 2 * tf L + (Finset.range (L + 1)).sup (fun m => T k m) + 4,
    fun L hL => ?_, ?_⟩
  · have hsup : (Finset.range (L + 1)).sup (fun m => T n m) ≤ t := Finset.sup_le fun m hm =>
      hT m ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans (hL.trans hle))
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 (hm hL)) hsup) 4
  · refine (hcomp.preprocess hprep).mono fun a => ?_
    have hsup : T (secMid (prepare a)) (middle (prepare a)).length ≤
        (Finset.range ((input a).length + 1)).sup (fun m => T (secIn a) m) := by
      rw [hsec a]
      exact Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen a)))
    exact Nat.add_le_add_right (Nat.add_le_add_left hsup _) 4

private theorem withinTimeOnSchedule_preprocess_le {α β γ : Type}
    {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {tf sf : ℕ → ℕ} {prepare : α → β} {prog : β → ProbComp γ} {n : ℕ} {T : ℕ → ℕ}
    (hprog : WithinTimeOnSchedule middle output n T prog)
    (hprep : ComputableInTimeAndSpace prepare input middle (fun a => tf (input a).length)
      (fun a => sf (input a).length))
    (hlen : ∀ a, (middle (prepare a)).length ≤ (input a).length) :
    WithinTimeOnSchedule input output n
      (fun L => 2 * tf L + (Finset.range (L + 1)).sup T + 4)
      (fun a => prog (prepare a)) := by
  refine (hprog.preprocess hprep).mono fun a => ?_
  have hsup : T (middle (prepare a)).length ≤ (Finset.range ((input a).length + 1)).sup T :=
    Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen a)))
  exact Nat.add_le_add_right (Nat.add_le_add_left hsup _) 4

private def batchPKInput (F : DecodablePrimeOrderGroupFamily) (x : F.MultiDDHInput) :
    MultiUserPKInput F.toPrimeOrderGroupFamily :=
  ⟨x.secParam, x.groupParameters, x.blocks.map Prod.fst⟩

private theorem exists_polyTimeAndSpace {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f encIn encOut) :
    ∃ c d : ℕ, ComputableInTimeAndSpace f encIn encOut
      (fun a => c * ((encIn a).length + 1) ^ d)
      (fun a => c * ((encIn a).length + 1) ^ d) := by
  obtain ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩ := hf
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp (ht.add hs)
  exact ⟨c, d, k, S, hfin, tm, htm.mono
    (fun _ => (Nat.le_add_right _ _).trans (hle _))
    (fun _ => (Nat.le_add_left _ _).trans (hle _))⟩

private noncomputable def polyTimeBound {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f encIn encOut)
    (L : ℕ) : ℕ :=
  let c := Classical.choose (exists_polyTimeAndSpace hf)
  let d := Classical.choose (Classical.choose_spec (exists_polyTimeAndSpace hf))
  c * (L + 1) ^ d

private theorem polyTimeBound_monotone {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f encIn encOut) :
    Monotone (polyTimeBound hf) := by
  intro a b hab
  dsimp only [polyTimeBound]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) _)

private theorem polyTimeBound_polyBounded {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f encIn encOut) :
    PolynomiallyBounded (polyTimeBound hf) := by
  change PolynomiallyBounded (fun L => _ * (L + 1) ^ _)
  exact (PolynomiallyBounded.const _).mul ((PolynomiallyBounded.id.add (.const 1)).pow _)

private theorem computableInTimeAndSpace_polyTimeBound {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f encIn encOut) :
    ComputableInTimeAndSpace f encIn encOut
      (fun a => polyTimeBound hf (encIn a).length)
      (fun a => polyTimeBound hf (encIn a).length) :=
  Classical.choose_spec (Classical.choose_spec (exists_polyTimeAndSpace hf))

private theorem length_encMultiUserPKInput_le_encMultiDDHInput
    (F : DecodablePrimeOrderGroupFamily) (x : F.MultiDDHInput) :
    (encMultiUserPKInput F.toPrimeOrderGroupFamily (batchPKInput F x)).length ≤
      (F.encMultiDDHInput x).length := by
  simp only [batchPKInput, encMultiUserPKInput_apply, F.encMultiDDHInput_apply,
    encProd_apply, List.length_append, encCarrierList_eq_map, F.encList_encMultiDDHBlock,
    encBits_apply, length_delimit, List.map_map, Function.comp_def]
  have hlist :
      ((encList encBits) (x.blocks.map fun x_1 => F.encode x.groupParameters x_1.1)).length ≤
      ((encList (encProd encBits (encList (encProd encBits encBits))))
        (x.blocks.map fun b => (F.encode x.groupParameters b.1,
          b.2.map fun p => (F.encode x.groupParameters p.1,
            F.encode x.groupParameters p.2)))).length := by
    induction x.blocks with
    | nil => simp [encList_nil]
    | cons b bs ih =>
      simp only [List.map_cons, encList_cons, List.length_append, length_delimit]
      have h1 : (encBits (F.encode x.groupParameters b.1)).length ≤
          (encProd encBits (encList (encProd encBits encBits))
            (F.encode x.groupParameters b.1,
              b.2.map fun p => (F.encode x.groupParameters p.1,
                F.encode x.groupParameters p.2))).length := by
        simp only [encProd_apply, List.length_append, encBits_apply, length_delimit]
        omega
      omega
  omega

private theorem computableInPolyTime_batchPKInput (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (batchPKInput F) F.encMultiDDHInput
      (encMultiUserPKInput F.toPrimeOrderGroupFamily) := by
  let encRaw : ℕ × F.Desc × List (List Bool × List (List Bool × List Bool)) ↪ List Bool :=
    encProd encUnary
      (encProd F.encDesc (encList (encProd encBits (encList (encProd encBits encBits)))))
  let proj : ℕ × F.Desc × List (List Bool × List (List Bool × List Bool)) →
      ℕ × F.Desc × List (List Bool) :=
    fun p => (p.1, p.2.1, p.2.2.map Prod.fst)
  have hproj : ComputableInPolyTime proj encRaw
      (encProd encUnary (encProd F.encDesc (encList encBits))) := by
    dsimp only [proj]; fun_prop
  let toRaw : F.MultiDDHInput → ℕ × F.Desc × List (List Bool × List (List Bool × List Bool)) :=
    fun x => (x.secParam, x.groupParameters, x.blocks.map fun b =>
      (F.encode x.groupParameters b.1,
        b.2.map fun pr => (F.encode x.groupParameters pr.1, F.encode x.groupParameters pr.2)))
  have hraw : ComputableInPolyTime toRaw F.encMultiDDHInput encRaw :=
    ComputableInPolyTime.of_eq fun x => by
      simp [toRaw, encRaw, F.encMultiDDHInput_apply, encProd_apply, F.encList_encMultiDDHBlock]
  exact (hproj.comp hraw).of_enc_eq fun x => by
    simp [batchPKInput, encMultiUserPKInput_apply, encProd_apply,
      encCarrierList_eq_map, proj, toRaw]

private noncomputable def batchPKTime (F : DecodablePrimeOrderGroupFamily) (L : ℕ) : ℕ :=
  polyTimeBound (computableInPolyTime_batchPKInput F) L

private def batchPostChooseDet (F : DecodablePrimeOrderGroupFamily)
    (users challenges : ℕ → ℕ) (bit : Bool)
    (p : F.MultiDDHInput × MultiUserChoiceOut) : Bool × MultiUserGuessInput :=
  let x := p.1
  let out := p.2
  let ok := x.blocks.length == users x.secParam &&
    x.blocks.all (fun b => b.2.length == challenges x.secParam) &&
    F.batchQueriesValid (users x.secParam) (challenges x.secParam) x.groupParameters out.queries
  let cts := if ok then
    out.queries.zipIdx.map fun (qry, k) =>
      let pair := (x.blocks.getD qry.userIdx (0, [])).2.getD k (0, 0)
      let msg := if bit then qry.rightMsg else qry.leftMsg
      encProd encBits encBits
        (F.encode x.groupParameters pair.1,
          F.add (x.groupParameters, F.encode x.groupParameters pair.2, msg))
  else []
  (ok, ⟨x.secParam, if ok then out.advState else [], cts⟩)

private def rawBatchPostChooseDet (F : DecodablePrimeOrderGroupFamily)
    (users challenges : ℕ → ℕ) (bit : Bool)
    (p : (ℕ × F.Desc × List (List Bool × List (List Bool × List Bool))) × MultiUserChoiceOut) :
    Bool × MultiUserGuessInput :=
  let n := p.1.1
  let d := p.1.2.1
  let rawBlocks := p.1.2.2
  let out := p.2
  let ok := rawBlocks.length == users n &&
    rawBlocks.all (fun b => b.2.length == challenges n) &&
    F.batchQueriesValid (users n) (challenges n) d out.queries
  let cts := if ok then
    out.queries.zipIdx.map fun (qry, k) =>
      let pair := (rawBlocks.getD qry.userIdx ([], [])).2.getD k ([], [])
      let msg := if bit then qry.rightMsg else qry.leftMsg
      encProd encBits encBits (pair.1, F.add (d, pair.2, msg))
  else []
  (ok, ⟨n, if ok then out.advState else [], cts⟩)

private theorem batchPostChooseDet_eq_raw (F : DecodablePrimeOrderGroupFamily)
    (users challenges : ℕ → ℕ) (bit : Bool) (p : F.MultiDDHInput × MultiUserChoiceOut) :
    batchPostChooseDet F users challenges bit p =
      rawBatchPostChooseDet F users challenges bit
        ((p.1.secParam, p.1.groupParameters,
          p.1.blocks.map fun b =>
            (F.encode p.1.groupParameters b.1,
              b.2.map fun pr => (F.encode p.1.groupParameters pr.1,
                F.encode p.1.groupParameters pr.2))), p.2) := by
  rcases p with ⟨x, out⟩
  have hok_eq :
      (x.blocks.length == users x.secParam &&
        x.blocks.all (fun b => b.2.length == challenges x.secParam) &&
        F.batchQueriesValid (users x.secParam) (challenges x.secParam)
          x.groupParameters out.queries) =
      ((x.blocks.map fun b =>
          (F.encode x.groupParameters b.1,
            b.2.map fun pr => (F.encode x.groupParameters pr.1,
              F.encode x.groupParameters pr.2))).length == users x.secParam &&
        (x.blocks.map fun b =>
          (F.encode x.groupParameters b.1,
            b.2.map fun pr => (F.encode x.groupParameters pr.1,
              F.encode x.groupParameters pr.2))).all
            (fun b => b.2.length == challenges x.secParam) &&
        F.batchQueriesValid (users x.secParam) (challenges x.secParam)
          x.groupParameters out.queries) := by
    simp [List.all_map, Function.comp_def]
  unfold batchPostChooseDet rawBatchPostChooseDet
  dsimp only
  rw [← hok_eq]
  cases hok :
      (x.blocks.length == users x.secParam &&
        x.blocks.all (fun b => b.2.length == challenges x.secParam) &&
        F.batchQueriesValid (users x.secParam) (challenges x.secParam)
          x.groupParameters out.queries)
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
    rcases hok with ⟨⟨hlen, hall⟩, hval⟩
    simp only [batchQueriesValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
    refine congrArg
      (fun cts => (true, (⟨x.secParam, out.advState, cts⟩ : MultiUserGuessInput))) ?_
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_map, List.length_zipIdx] at hi
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    have hq_mem : out.queries[i] ∈ out.queries := List.getElem_mem hi
    have hu : out.queries[i].userIdx < x.blocks.length := by
      have hv := (hval.2 _ hq_mem).1.1
      omega
    have hk : i < (x.blocks[out.queries[i].userIdx]).2.length := by
      have hb := hall _ (List.getElem_mem hu)
      omega
    simp [List.getD_eq_getElem?_getD, hu, hk]

private abbrev RawBatchPostIn (F : PrimeOrderGroupFamily) : Type :=
  (ℕ × F.Desc × List (List Bool × List (List Bool × List Bool))) × MultiUserChoiceOut

private def encRawBatchPostIn (F : PrimeOrderGroupFamily) : RawBatchPostIn F ↪ List Bool :=
  encProd (encProd encUnary (encProd F.encDesc
    (encList (encProd encBits (encList (encProd encBits encBits)))))) encMultiUserChoiceOut

private theorem computableInPolyTime_rawBatchOk (F : DecodablePrimeOrderGroupFamily)
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ComputableInPolyTime
      (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily =>
        p.1.2.2.length == users p.1.1 &&
          p.1.2.2.all (fun b => b.2.length == challenges p.1.1) &&
          F.batchQueriesValid (users p.1.1) (challenges p.1.1) p.1.2.1 p.2.queries)
      (encRawBatchPostIn F.toPrimeOrderGroupFamily) encBool := by
  let encIn := encRawBatchPostIn F.toPrimeOrderGroupFamily
  have hn : ComputableInPolyTime (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.1.1)
      encIn encUnary := by fun_prop
  have hd : ComputableInPolyTime (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.1.2.1)
      encIn F.encDesc := by fun_prop
  have hblocks : ComputableInPolyTime (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.1.2.2)
      encIn (encList (encProd encBits (encList (encProd encBits encBits)))) := by fun_prop
  have hlen1 : ComputableInPolyTime
      (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.1.2.2.length == users p.1.1)
      encIn encBool := by
    have heq : (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.1.2.2.length == users p.1.1) =
        fun p => decide (encUnary p.1.2.2.length = encUnary (users p.1.1)) := by
      funext p; exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq])
    rw [heq]
    exact ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.encoding_comp (by fun_prop))
      (ComputableInPolyTime.encoding_comp (husers.comp hn))
  have hlen2 : ComputableInPolyTime
      (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily =>
        p.1.2.2.all (fun b => b.2.length == challenges p.1.1)) encIn encBool := by
    have htest : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List (List Bool × List Bool)) => q.2.2.length == q.1)
        (encProd encUnary (encProd encBits (encList (encProd encBits encBits)))) encBool := by
      have heq : (fun q : ℕ × (List Bool × List (List Bool × List Bool)) => q.2.2.length == q.1) =
          fun q => decide (encUnary q.2.2.length = encUnary q.1) := by
        funext q; exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq])
      rw [heq]
      exact ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.encoding_comp (by fun_prop))
        (ComputableInPolyTime.encoding_comp (by fun_prop))
    exact ComputableInPolyTime.allWith htest (hchallenges.comp hn) hblocks
  have hval : ComputableInPolyTime
      (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily =>
        F.batchQueriesValid (users p.1.1) (challenges p.1.1) p.1.2.1 p.2.queries)
      encIn encBool := by fun_prop
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (hlen1.prod hlen2)).prod hval)

private theorem computableInPolyTime_rawBatchCts (F : DecodablePrimeOrderGroupFamily)
    (bit : Bool) :
    ComputableInPolyTime
      (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily =>
        p.2.queries.zipIdx.map fun (qry, k) =>
          let pair := (p.1.2.2.getD qry.userIdx ([], [])).2.getD k ([], [])
          let msg := if bit then qry.rightMsg else qry.leftMsg
          encProd encBits encBits (pair.1, F.add (p.1.2.1, pair.2, msg)))
      (encRawBatchPostIn F.toPrimeOrderGroupFamily) (encList encBits) := by
  let encIn := encRawBatchPostIn F.toPrimeOrderGroupFamily
  let encPar := encProd F.encDesc (encList (encProd encBits (encList (encProd encBits encBits))))
  let encItem := encProd encMultiUserChallengeQuery encUnary
  have hd : ComputableInPolyTime (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.1.2.1)
      encIn F.encDesc := by fun_prop
  have hblocks : ComputableInPolyTime (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.1.2.2)
      encIn (encList (encProd encBits (encList (encProd encBits encBits)))) := by fun_prop
  have hout : ComputableInPolyTime (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.2)
      encIn encMultiUserChoiceOut := by fun_prop
  have hstep : ComputableInPolyTime
      (fun q : (F.Desc × List (List Bool × List (List Bool × List Bool))) ×
          (MultiUserChallengeQuery × ℕ) =>
        let pair := (q.1.2.getD q.2.1.userIdx ([], [])).2.getD q.2.2 ([], [])
        let msg := if bit then q.2.1.rightMsg else q.2.1.leftMsg
        encProd encBits encBits (pair.1, F.add (q.1.1, pair.2, msg)))
      (encProd encPar encItem) encBits := by
    have hidx : ComputableInPolyTime
        (fun q : (F.Desc × List (List Bool × List (List Bool × List Bool))) ×
            (MultiUserChallengeQuery × ℕ) => q.2.1.userIdx)
        (encProd encPar encItem) encNat := by fun_prop
    have hblk := ComputableInPolyTime.listGetD_binary
      (encA := encProd encBits (encList (encProd encBits encBits))) ([], [])
      (encL := encList (encProd encBits (encList (encProd encBits encBits))))
      (hl := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      (hi := hidx)
    have hkIdx : ComputableInPolyTime
        (fun q : (F.Desc × List (List Bool × List (List Bool × List Bool))) ×
            (MultiUserChallengeQuery × ℕ) => q.2.2)
        (encProd encPar encItem) encNat := by fun_prop
    have hpr := ComputableInPolyTime.listGetD_binary
      (encA := encProd encBits encBits) ([], [])
      (encL := encList (encProd encBits encBits))
      (hl := hblk.snd') (hi := hkIdx)
    have hmsg : ComputableInPolyTime
        (fun q : (F.Desc × List (List Bool × List (List Bool × List Bool))) ×
            (MultiUserChallengeQuery × ℕ) =>
          if bit then q.2.1.rightMsg else q.2.1.leftMsg)
        (encProd encPar encItem) encBits := by
      cases bit <;> fun_prop
    have hadd : ComputableInPolyTime
        (fun q : (F.Desc × List (List Bool × List (List Bool × List Bool))) ×
            (MultiUserChallengeQuery × ℕ) =>
          ((q.1.2.getD q.2.1.userIdx ([], [])).2.getD q.2.2 ([], []) |>.1,
            F.add (q.1.1, ((q.1.2.getD q.2.1.userIdx ([], [])).2.getD q.2.2 ([], [])).2,
              if bit then q.2.1.rightMsg else q.2.1.leftMsg)))
        (encProd encPar encItem) (encProd encBits encBits) :=
      (hpr.fst').prod (F.computableInPolyTime_add_comp (by fun_prop) hpr.snd' hmsg)
    exact ComputableInPolyTime.encoding_comp hadd
  exact ComputableInPolyTime.mapWith hstep (hd.prod hblocks) (by fun_prop)

private theorem computableInPolyTime_rawBatchPostChooseDet (F : DecodablePrimeOrderGroupFamily)
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) (bit : Bool) :
    ComputableInPolyTime (rawBatchPostChooseDet F users challenges bit)
      (encRawBatchPostIn F.toPrimeOrderGroupFamily) (encProd encBool encMultiUserGuessInput) := by
  let encIn := encRawBatchPostIn F.toPrimeOrderGroupFamily
  have hok := computableInPolyTime_rawBatchOk F husers hchallenges
  have hmap := computableInPolyTime_rawBatchCts F bit
  have hn : ComputableInPolyTime (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.1.1)
      encIn encUnary := by fun_prop
  have hcts := hok.ite' hmap (ComputableInPolyTime.const [])
  have hadvRaw : ComputableInPolyTime
      (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.2.advState) encIn encBits := by
    fun_prop
  have hadv := hok.ite' hadvRaw (ComputableInPolyTime.const [])
  have htuple := hok.prod (hn.prod (hadv.prod hcts))
  refine htuple.of_enc_eq fun p => ?_
  simp [rawBatchPostChooseDet, encProd_apply, encMultiUserGuessInput_apply]

private theorem computableInPolyTime_batchPostChooseDet (F : DecodablePrimeOrderGroupFamily)
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) (bit : Bool) :
    ComputableInPolyTime (batchPostChooseDet F users challenges bit)
      (encProd F.encMultiDDHInput encMultiUserChoiceOut)
      (encProd encBool encMultiUserGuessInput) := by
  let toRaw : F.MultiDDHInput × MultiUserChoiceOut → RawBatchPostIn F.toPrimeOrderGroupFamily :=
    fun p => ((p.1.secParam, p.1.groupParameters, p.1.blocks.map fun b =>
      (F.encode p.1.groupParameters b.1, b.2.map fun pr =>
        (F.encode p.1.groupParameters pr.1, F.encode p.1.groupParameters pr.2))), p.2)
  have hraw : ComputableInPolyTime toRaw (encProd F.encMultiDDHInput encMultiUserChoiceOut)
      (encRawBatchPostIn F.toPrimeOrderGroupFamily) :=
    ComputableInPolyTime.of_eq fun p => by
      simp [toRaw, encRawBatchPostIn, encProd_apply, F.encMultiDDHInput_apply,
        F.encList_encMultiDDHBlock]
  exact ((computableInPolyTime_rawBatchPostChooseDet F husers hchallenges bit).comp hraw).of_enc_eq
    fun p => congrArg (encProd encBool encMultiUserGuessInput)
      (batchPostChooseDet_eq_raw F users challenges bit p)

private noncomputable def batchPostTime (F : DecodablePrimeOrderGroupFamily)
    (users challenges : ℕ → ℕ) (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) (L : ℕ) : ℕ :=
  max
    (polyTimeBound (computableInPolyTime_batchPostChooseDet F husers hchallenges false) L)
    (polyTimeBound (computableInPolyTime_batchPostChooseDet F husers hchallenges true) L)

private theorem batchPostTime_monotone (F : DecodablePrimeOrderGroupFamily)
    {users challenges : ℕ → ℕ} (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    Monotone (batchPostTime F users challenges husers hchallenges) :=
  (polyTimeBound_monotone _).sup (polyTimeBound_monotone _)

private theorem batchPostTime_polyBounded (F : DecodablePrimeOrderGroupFamily)
    {users challenges : ℕ → ℕ} (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    PolynomiallyBounded (batchPostTime F users challenges husers hchallenges) := by
  change PolynomiallyBounded (fun L => max _ _)
  exact ((polyTimeBound_polyBounded _).add (polyTimeBound_polyBounded _)).mono_of_le
    fun L => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

private theorem computableInTimeAndSpace_batchPostChooseDet
    (F : DecodablePrimeOrderGroupFamily) {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) (bit : Bool) :
    ComputableInTimeAndSpace (batchPostChooseDet F users challenges bit)
      (encProd F.encMultiDDHInput encMultiUserChoiceOut)
      (encProd encBool encMultiUserGuessInput)
      (fun p => batchPostTime F users challenges husers hchallenges
        (encProd F.encMultiDDHInput encMultiUserChoiceOut p).length)
      (fun p => batchPostTime F users challenges husers hchallenges
        (encProd F.encMultiDDHInput encMultiUserChoiceOut p).length) := by
  cases bit
  · exact (computableInTimeAndSpace_polyTimeBound
      (computableInPolyTime_batchPostChooseDet F husers hchallenges false)).mono
      (fun _ => le_max_left _ _) (fun _ => le_max_left _ _)
  · exact (computableInTimeAndSpace_polyTimeBound
      (computableInPolyTime_batchPostChooseDet F husers hchallenges true)).mono
      (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)

private noncomputable def guessSndTime (L : ℕ) : ℕ :=
  polyTimeBound (ComputableInPolyTime.snd encBool encMultiUserGuessInput) L

private theorem length_encMultiUserGuessInput_snd_le (p : Bool × MultiUserGuessInput) :
    (encMultiUserGuessInput p.2).length ≤ (encProd encBool encMultiUserGuessInput p).length := by
  simp only [encProd_apply, List.length_append]
  omega

private theorem computableInPolyTime_guessAnd :
    ComputableInPolyTime
      (fun q : (Bool × MultiUserGuessInput) × Bool => q.1.1 && q.2)
      (encProd (encProd encBool encMultiUserGuessInput) encBool) encBool := by
  fun_prop

private noncomputable def guessAndTime (L : ℕ) : ℕ :=
  polyTimeBound computableInPolyTime_guessAnd L

/-- Explicit scalar step budget for stage 1 (`choose` + input preservation) of
`batchToMultiDDH`. -/
noncomputable def batchChooseStageTime (F : DecodablePrimeOrderGroupFamily)
    (chooseLen : ℕ → ℕ) (n t1 : ℕ) : ℕ :=
  keepInputTime F.encMultiDDHInput (chooseLen n) + (2 * batchPKTime F (chooseLen n) + t1 + 4)

/-- Concrete guess-stage input length cap required of a `MultiUserBatchAdversary` in
`WithinBatchTimeUpTo` given `chooseLen` and choice runtime `t1`. -/
noncomputable def batchGuessLen (F : DecodablePrimeOrderGroupFamily)
    (users challenges : ℕ → ℕ) (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary)
    (chooseLen : ℕ → ℕ) (n t1 : ℕ) : ℕ :=
  batchPostTime F users challenges husers hchallenges (batchChooseStageTime F chooseLen n t1)

/-- Concrete scalar step budget transformer for `batchToMultiDDH`. -/
noncomputable def batchToMultiDDHTimeMap (F : DecodablePrimeOrderGroupFamily)
    (users challenges : ℕ → ℕ) (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary)
    (chooseLen : ℕ → ℕ) (n : ℕ) (t : ℕ × ℕ) : ℕ :=
  let t1 := batchChooseStageTime F chooseLen n t.1
  let t2 := batchGuessLen F users challenges husers hchallenges chooseLen n t.1
  let tk3 := keepInputTime (encProd encBool encMultiUserGuessInput) t2 +
    (2 * guessSndTime t2 + t.2 + 4)
  let t3 := 2 * tk3 + guessAndTime tk3 + 4
  let t23 := 2 * t2 + t3 + 4
  2 * t1 + t23 + 4

/-- Concrete length-schedule transformer for `batchToMultiDDH` under `WithinBatchTime`. -/
noncomputable def batchToMultiDDHSchedule (F : DecodablePrimeOrderGroupFamily)
    (users challenges : ℕ → ℕ) (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary)
    (T : (ℕ → ℕ) × (ℕ → ℕ)) (L : ℕ) : ℕ :=
  let T1 : ℕ → ℕ := fun m =>
    keepInputTime F.encMultiDDHInput m +
      (2 * batchPKTime F m + (Finset.range (m + 1)).sup T.1 + 4)
  let Tpost := batchPostTime F users challenges husers hchallenges
  let Tk3 : ℕ → ℕ := fun m =>
    keepInputTime (encProd encBool encMultiUserGuessInput) m +
      (2 * guessSndTime m + (Finset.range (m + 1)).sup T.2 + 4)
  let T3 : ℕ → ℕ := fun m => 2 * Tk3 m + guessAndTime (Tk3 m) + 4
  let T23 : ℕ → ℕ := fun m => 2 * Tpost m + (Finset.range (Tpost m + 1)).sup T3 + 4
  2 * T1 L + (Finset.range (T1 L + 1)).sup T23 + 4

private theorem withinTimeOnUpTo_guessStage
    {midLen : ℕ → ℕ} {n t2 : ℕ}
    {guess : ℕ → List Bool → List (List Bool) → ProbComp Bool}
    (hguess : WithinTimeOnUpTo encMultiUserGuessInput encBool (fun y => y.secParam)
      midLen n t2 (fun y => guess y.secParam y.advState y.ciphertexts)) :
    let tk3 := keepInputTime (encProd encBool encMultiUserGuessInput) (midLen n) +
      (2 * guessSndTime (midLen n) + t2 + 4)
    WithinTimeOnUpTo (encProd encBool encMultiUserGuessInput) encBool
      (fun p => p.2.secParam) midLen n (2 * tk3 + guessAndTime tk3 + 4)
      (fun p => (fun ans => p.1 && ans) <$>
        guess p.2.secParam p.2.advState p.2.ciphertexts) := by
  have hpre := withinTimeOnUpTo_preprocess_le hguess
    (tf := polyTimeBound (ComputableInPolyTime.snd encBool encMultiUserGuessInput))
    (computableInTimeAndSpace_polyTimeBound _)
    (polyTimeBound_monotone _) (fun _ => rfl) length_encMultiUserGuessInput_snd_le le_rfl
  have hkeep := withinTimeOnUpTo_keep hpre
  obtain ⟨Tk, hTk, hcomp_k⟩ := hkeep
  let tk3 := keepInputTime (encProd encBool encMultiUserGuessInput) (midLen n) +
    (2 * guessSndTime (midLen n) + t2 + 4)
  refine ⟨fun k L => 2 * Tk k L + guessAndTime (Tk k L) + 4, fun L hL => ?_, ?_⟩
  · exact Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_left 2 (hTk L hL))
        (polyTimeBound_monotone _ (hTk L hL))) 4
  · refine (hcomp_k.map (computableInTimeAndSpace_polyTimeBound computableInPolyTime_guessAnd)
        fun a _ hb => ?_).congr fun p => ?_
    · exact polyTimeBound_monotone _ (hcomp_k.length_le a hb)
    · simp [ProbComp.eval_map]

theorem withinMultiDDHTimeUpTo_batchToMultiDDH
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary)
    {chooseLen : ℕ → ℕ} {n : ℕ} {t : ℕ × ℕ}
    {A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily} (bit : Bool)
    (hA : WithinBatchTimeUpTo chooseLen
      (batchGuessLen F users challenges husers hchallenges chooseLen) n t A) :
    F.WithinMultiDDHTimeUpTo chooseLen n
      (batchToMultiDDHTimeMap F users challenges husers hchallenges chooseLen n t)
      (F.batchToMultiDDH users challenges A bit) := by
  have hchoose := withinTimeOnUpTo_keep (withinTimeOnUpTo_preprocess_le hA.1
    (secIn := fun x : F.MultiDDHInput => x.secParam)
    (tf := polyTimeBound (computableInPolyTime_batchPKInput F))
    (computableInTimeAndSpace_polyTimeBound _) (polyTimeBound_monotone _)
    (fun _ => rfl) (length_encMultiUserPKInput_le_encMultiDDHInput F) le_rfl)
  have hpost : WithinTimeOnUpTo (encProd F.encMultiDDHInput encMultiUserChoiceOut)
      (encProd encBool encMultiUserGuessInput) (fun p => p.1.secParam)
      (fun k => batchChooseStageTime F chooseLen k t.1) n
      (batchGuessLen F users challenges husers hchallenges chooseLen n t.1)
      (fun p => return batchPostChooseDet F users challenges bit p) :=
    ⟨fun _ L => batchPostTime F users challenges husers hchallenges L,
      fun L hL => by dsimp only; exact batchPostTime_monotone F husers hchallenges hL,
      (computableInTimeAndSpace_batchPostChooseDet F husers hchallenges bit).computesInTimeOn⟩
  have h23 := withinTimeOnUpTo_bind hpost
    (fun p q hq => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hq
      subst hq; rfl)
    (withinTimeOnUpTo_guessStage hA.2) le_rfl
  have h123 := withinTimeOnUpTo_bind hchoose
    (fun _ _ hb => by
      simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hb
      obtain ⟨_, -, rfl⟩ := hb
      rfl)
    h23 (by dsimp only [batchChooseStageTime]; exact le_rfl)
  refine withinTimeOnUpTo_congr h123 fun x => ?_
  simp only [batchToMultiDDH, batchPostChooseDet, batchPKInput, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def]

theorem withinMultiDDHTime_batchToMultiDDH
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary)
    {n : ℕ} {T : (ℕ → ℕ) × (ℕ → ℕ)}
    {A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily} (bit : Bool)
    (hA : WithinBatchTime n T A) :
    F.WithinMultiDDHTime n
      (batchToMultiDDHSchedule F users challenges husers hchallenges T)
      (F.batchToMultiDDH users challenges A bit) := by
  have hchoose := withinTimeOnSchedule_keep (withinTimeOnSchedule_preprocess_le hA.1
    (tf := polyTimeBound (computableInPolyTime_batchPKInput F))
    (computableInTimeAndSpace_polyTimeBound _)
    (length_encMultiUserPKInput_le_encMultiDDHInput F))
  have hpost : WithinTimeOnSchedule (encProd F.encMultiDDHInput encMultiUserChoiceOut)
      (encProd encBool encMultiUserGuessInput) n
      (batchPostTime F users challenges husers hchallenges)
      (fun p => return batchPostChooseDet F users challenges bit p) :=
    (computableInTimeAndSpace_batchPostChooseDet F husers hchallenges bit).computesInTimeOn
  have hguess_pre := withinTimeOnSchedule_keep (withinTimeOnSchedule_preprocess_le hA.2
    (tf := polyTimeBound (ComputableInPolyTime.snd encBool encMultiUserGuessInput))
    (computableInTimeAndSpace_polyTimeBound _) length_encMultiUserGuessInput_snd_le)
  have h3 : WithinTimeOnSchedule (encProd encBool encMultiUserGuessInput) encBool n
      (fun L =>
        let tk := keepInputTime (encProd encBool encMultiUserGuessInput) L +
          (2 * guessSndTime L + (Finset.range (L + 1)).sup T.2 + 4)
        2 * tk + guessAndTime tk + 4)
      (fun p => (fun ans => p.1 && ans) <$>
        A.guess p.2.secParam p.2.advState p.2.ciphertexts) := by
    refine (hguess_pre.map
        (computableInTimeAndSpace_polyTimeBound computableInPolyTime_guessAnd)
        fun a _ hb => ?_).congr fun p => ?_
    · exact polyTimeBound_monotone _ (hguess_pre.length_le a hb)
    · simp [ProbComp.eval_map]
  have h23 := withinTimeOnSchedule_bind_stage hpost h3
  have h123 := withinTimeOnSchedule_bind_stage
    (genTime := fun L => keepInputTime F.encMultiDDHInput L +
      (2 * batchPKTime F L + (Finset.range (L + 1)).sup T.1 + 4))
    hchoose h23
  refine withinTimeOnSchedule_congr (h123.mono fun x => ?_) fun x => ?_
  · dsimp only [batchToMultiDDHSchedule]; exact le_rfl
  · simp only [batchToMultiDDH, batchPostChooseDet, batchPKInput, ProbComp.eval_bind,
      ProbComp.eval_map, ProbComp.eval_pure, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def]

private theorem polynomiallyBounded_sup_id_range {T : ℕ → ℕ} (hT : PolynomiallyBounded T) :
    PolynomiallyBounded (fun L => (Finset.range (L + 1)).sup T) :=
  polynomiallyBounded_sup_range PolynomiallyBounded.id hT

theorem polynomiallyBounded_batchToMultiDDHSchedule
    (F : DecodablePrimeOrderGroupFamily) {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary)
    {T : (ℕ → ℕ) × (ℕ → ℕ)} (hT1 : PolynomiallyBounded T.1)
    (hT2 : PolynomiallyBounded T.2) :
    PolynomiallyBounded (batchToMultiDDHSchedule F users challenges husers hchallenges T) := by
  have h1 : PolynomiallyBounded (fun m => keepInputTime F.encMultiDDHInput m +
      (2 * batchPKTime F m + (Finset.range (m + 1)).sup T.1 + 4)) :=
    (keepInputTime_polyBounded _).add
      ((((PolynomiallyBounded.const 2).mul (polyTimeBound_polyBounded _)).add
        (polynomiallyBounded_sup_id_range hT1)).add (.const 4))
  have hpost := batchPostTime_polyBounded F husers hchallenges
  have hk3 : PolynomiallyBounded (fun m =>
      keepInputTime (encProd encBool encMultiUserGuessInput) m +
        (2 * guessSndTime m + (Finset.range (m + 1)).sup T.2 + 4)) :=
    (keepInputTime_polyBounded _).add
      ((((PolynomiallyBounded.const 2).mul (polyTimeBound_polyBounded _)).add
        (polynomiallyBounded_sup_id_range hT2)).add (.const 4))
  have h3 : PolynomiallyBounded (fun m =>
      let tk := keepInputTime (encProd encBool encMultiUserGuessInput) m +
        (2 * guessSndTime m + (Finset.range (m + 1)).sup T.2 + 4)
      2 * tk + guessAndTime tk + 4) :=
    (((PolynomiallyBounded.const 2).mul hk3).add
      ((polyTimeBound_polyBounded _).comp hk3)).add (.const 4)
  have h23 : PolynomiallyBounded
      (fun m => 2 * batchPostTime F users challenges husers hchallenges m +
        (Finset.range (batchPostTime F users challenges husers hchallenges m + 1)).sup
          (fun k =>
            let tk := keepInputTime (encProd encBool encMultiUserGuessInput) k +
              (2 * guessSndTime k + (Finset.range (k + 1)).sup T.2 + 4)
            2 * tk + guessAndTime tk + 4) + 4) :=
    (((PolynomiallyBounded.const 2).mul hpost).add
      (polynomiallyBounded_sup_range hpost h3)).add (.const 4)
  unfold batchToMultiDDHSchedule
  dsimp only
  exact (((PolynomiallyBounded.const 2).mul h1).add
    (polynomiallyBounded_sup_range h1 h23)).add (.const 4)

theorem MultiUserBatchAdversary.isPPT_batchToMultiDDH
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary)
    {A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) (bit : Bool) :
    (F.batchToMultiDDH users challenges A bit).IsPPT := by
  rw [MultiDDHDistinguisher.isPPT_iff]
  obtain ⟨T1, _, hpoly1, hcomp1⟩ := exists_monotone_polyBounded_computesInTimeOn hA.1
  obtain ⟨T2, _, hpoly2, hcomp2⟩ := exists_monotone_polyBounded_computesInTimeOn hA.2
  have hA_sched : @WithinBatchTime F.toPrimeOrderGroupFamily 0 (T1, T2) A := ⟨hcomp1, hcomp2⟩
  have hsched := withinMultiDDHTime_batchToMultiDDH husers hchallenges bit hA_sched
  exact hsched.isPPTOn (PolyBounded.of_polynomiallyBounded _
    (polynomiallyBounded_batchToMultiDDHSchedule F husers hchallenges hpoly1 hpoly2))

private theorem iid_multiDDHRealBlockLaw_eq (d : F.Desc) (u q : ℕ) :
    PMF.iid (F.multiDDHRealBlockLaw d q) u =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) u).bind fun α =>
        (PMF.uniformOfFintype (Fin u × Fin q → ZMod (F.order d))).map fun β i =>
          (α i • F.generator d,
            List.ofFn fun j => (β (i, j) • F.generator d, (α i * β (i, j)) • F.generator d)) := by
  let expLaw : PMF (ZMod (F.order d) × (Fin q → ZMod (F.order d))) :=
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) q).map fun β => (a, β)
  have hlaw : F.multiDDHRealBlockLaw d q =
      expLaw.map fun p => (p.1 • F.generator d,
        List.ofFn fun j => (p.2 j • F.generator d, (p.1 * p.2 j) • F.generator d)) := by
    unfold multiDDHRealBlockLaw multiDDHRealTupleLaw
    simp only [expLaw, PMF.iid_uniformOfFintype, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rw [hlaw, PMF.iid_map]
  have hiid : PMF.iid expLaw u =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) u).bind fun α =>
        (PMF.uniformOfFintype (Fin u × Fin q → ZMod (F.order d))).map fun β i =>
          (α i, fun j => β (i, j)) := by
    simp only [expLaw, PMF.iid_bind]
    congr 1; funext α
    have hpi : Probability.PMF.pi (fun i : Fin u =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) q).map fun β => (α i, β)) =
        (Probability.PMF.pi (fun _ : Fin u =>
          PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) q)).map
          fun β i => (α i, β i) := by
      rw [Probability.PMF.pi_map]
    rw [hpi, ← PMF.iid_eq_pi, ← piFin_prod_uniformOfFintype (ZMod (F.order d)) u q, PMF.map_comp]
    rfl
  rw [hiid, PMF.map_bind]
  congr 1; funext α
  rw [PMF.map_comp]
  rfl

private theorem iid_multiDDHRandomBlockLaw_eq (d : F.Desc) (u q : ℕ) :
    PMF.iid (F.multiDDHRandomBlockLaw d q) u =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) u).bind fun α =>
        (PMF.uniformOfFintype (Fin u × Fin q → ZMod (F.order d))).bind fun β =>
          (PMF.uniformOfFintype (Fin u × Fin q → ZMod (F.order d))).map fun γ i =>
            (α i • F.generator d,
              List.ofFn fun j => (β (i, j) • F.generator d, γ (i, j) • F.generator d)) := by
  let expLaw :
      PMF (ZMod (F.order d) × (Fin q → ZMod (F.order d)) × (Fin q → ZMod (F.order d))) :=
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) q).bind fun β =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) q).map fun γ => (a, β, γ)
  let e : (Fin q → ZMod (F.order d)) × (Fin q → ZMod (F.order d)) ≃
      (Fin q → ZMod (F.order d) × ZMod (F.order d)) :=
    ⟨fun p j => (p.1 j, p.2 j), fun f => (fun j => (f j).1, fun j => (f j).2),
      fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
  have hlaw : F.multiDDHRandomBlockLaw d q =
      expLaw.map fun p => (p.1 • F.generator d,
        List.ofFn fun j => (p.2.1 j • F.generator d, p.2.2 j • F.generator d)) := by
    unfold multiDDHRandomBlockLaw multiDDHRandomTupleLaw
    simp only [expLaw, PMF.iid_uniformOfFintype,
      ← PMF.uniformOfFintype_map_equiv e, ← PMF.uniformOfFintype_prod,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Equiv.coe_fn_mk,
      Function.comp_def, e]
  rw [hlaw, PMF.iid_map]
  have hiid : PMF.iid expLaw u =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) u).bind fun α =>
        (PMF.uniformOfFintype (Fin u × Fin q → ZMod (F.order d))).bind fun β =>
          (PMF.uniformOfFintype (Fin u × Fin q → ZMod (F.order d))).map fun γ i =>
            (α i, (fun j => β (i, j)), (fun j => γ (i, j))) := by
    simp only [expLaw, PMF.iid_bind]
    congr 1; funext α
    have hpi : Probability.PMF.pi (fun i : Fin u =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) q).bind fun β =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) q).map fun γ =>
            (α i, β, γ)) =
        (Probability.PMF.pi (fun _ : Fin u =>
          PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) q)).bind fun β =>
          (Probability.PMF.pi (fun _ : Fin u =>
            PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) q)).map fun γ i =>
            (α i, β i, γ i) := by
      rw [Probability.PMF.pi_bind]
      congr 1; funext β
      rw [Probability.PMF.pi_map]
    rw [hpi, ← PMF.iid_eq_pi, ← piFin_prod_uniformOfFintype (ZMod (F.order d)) u q]
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [hiid, PMF.map_bind]
  congr 1; funext α
  rw [PMF.map_bind]
  congr 1; funext β
  rw [PMF.map_comp]
  rfl

private theorem batchBlockCts_real_eq (F : DecodablePrimeOrderGroupFamily)
    (u q : ℕ) (d : F.Desc) (α : Fin u → ZMod (F.order d))
    (β : Fin u × Fin q → ZMod (F.order d)) (out : MultiUserChoiceOut) (bit : Bool)
    (hvalid : F.batchQueriesValid u q d out.queries = true) :
    let blocks : List (F.Carrier d × List (F.Carrier d × F.Carrier d)) :=
      List.ofFn fun i => (α i • F.generator d,
        List.ofFn fun j => (β (i, j) • F.generator d, (α i * β (i, j)) • F.generator d))
    let pks := List.ofFn fun i => α i • F.generator d
    (out.queries.zipIdx.map fun (qry, k) =>
      let pair := (blocks.getD qry.userIdx (0, [])).2.getD k (0, 0)
      let msg := if bit then qry.rightMsg else qry.leftMsg
      encProd encBits encBits (F.encode d pair.1, F.add (d, F.encode d pair.2, msg))) =
    F.batchChallengeCts bit d pks out.queries
      (List.ofFn fun k : Fin out.queries.length =>
        let qry := out.queries[k.val]
        have hu : qry.userIdx < u := by
          have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hvalid).2 qry
            (List.getElem_mem k.isLt)
          exact decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
        have hk : k.val < q := Nat.lt_of_lt_of_le k.isLt
          (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hvalid).1)
        β (⟨qry.userIdx, hu⟩, ⟨k.val, hk⟩)) := by
  dsimp only [batchChallengeCts]
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map, List.length_zipIdx] at hi
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  have hval := Bool.and_eq_true_iff.mp hvalid
  have hu : out.queries[i].userIdx < u :=
    decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp hval.2 _ (List.getElem_mem hi))).1).1
  have hk : i < q := Nat.lt_of_lt_of_le hi (decide_eq_true_eq.mp hval.1)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, List.length_ofFn,
    hi, hu, hk, Option.getD_some, List.getElem_ofFn, smul_smul]
  simp only [mul_comm (α ⟨out.queries[i].userIdx, hu⟩)]

theorem multiDDHRealGame_batchToMultiDDH (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (bit : Bool) (n : ℕ) :
    F.multiDDHRealGame setup users challenges (F.batchToMultiDDH users challenges A bit) n =
      F.multiUserBatchGame setup users challenges A bit n := by
  unfold multiDDHRealGame multiUserBatchGame
  simp only [PMF.monad_bind_eq_bind]
  congr 1; funext d
  rw [iid_multiDDHRealBlockLaw_eq]
  simp only [PMF.bind_map, PMF.bind_bind]
  congr 1; funext α
  simp only [batchToMultiDDH, ProbComp.eval_bind, ProbComp.eval_pure, List.map_ofFn,
    Function.comp_def]
  rw [PMF.bind_comm]
  congr 1; funext out
  have hlen_u : ((List.ofFn (α · • F.generator d)).length == users n) = true := by simp
  have hall_q : ∀ β : Fin (users n) × Fin (challenges n) → ZMod (F.order d),
      (List.ofFn fun i : Fin (users n) => (α i • F.generator d,
        List.ofFn fun j : Fin (challenges n) =>
          (β (i, j) • F.generator d, (α i * β (i, j)) • F.generator d))).all
        (fun b => b.2.length == challenges n) = true := fun _ => by
    simp [List.all_eq_true]
  by_cases hvalid : F.batchQueriesValid (users n) (challenges n) d out.queries = true
  · let idx : Fin out.queries.length ↪ Fin (users n) × Fin (challenges n) :=
      ⟨fun k =>
        have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hvalid).2 _
          (List.getElem_mem k.isLt)
        have hu := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp h).1).1
        have hk := Nat.lt_of_lt_of_le k.isLt
          (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hvalid).1)
        (⟨out.queries[k.val].userIdx, hu⟩, ⟨k.val, hk⟩),
       fun _ _ hk => Fin.ext (Fin.mk.inj (Prod.ext_iff.mp hk).2)⟩
    have hcts (β : Fin (users n) × Fin (challenges n) → ZMod (F.order d)) :=
      batchBlockCts_real_eq F (users n) (challenges n) d α β out bit hvalid
    have hres :
        (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
          (fun β => (ProbComp.eval (A.guess n out.advState (F.batchChallengeCts bit d
            (List.ofFn fun i => α i • F.generator d) out.queries
            (List.ofFn fun k => β (idx k))))).bind PMF.pure) =
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) out.queries.length).bind fun β =>
          ProbComp.eval (A.guess n out.advState (F.batchChallengeCts bit d
            (List.ofFn fun i => α i • F.generator d) out.queries (List.ofFn β))) := by
      simp only [PMF.bind_pure]
      rw [PMF.iid_uniformOfFintype (α := ZMod (F.order d)) out.queries.length,
        ← PMF.uniformOfFintype_pi_map_comp_embedding (α := ZMod (F.order d)) idx, PMF.bind_map]
      rfl
    simp only [hvalid, ite_true, Bool.true_and, List.length_ofFn, beq_self_eq_true,
      hall_q, hcts, PMF.bind_pure]
    convert hres
    simp only [PMF.bind_pure]
    rfl
  · have hfalse : F.batchQueriesValid (users n) (challenges n) d out.queries = false :=
      Bool.eq_false_iff.mpr hvalid
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_false,
      List.length_ofFn, beq_self_eq_true, Bool.true_and, hall_q, PMF.bind_const]

private theorem multiDDHRandomGame_batchToMultiDDH_valid_eq (u q : ℕ) (d : F.Desc)
    (α : Fin u → ZMod (F.order d)) (β : Fin u × Fin q → ZMod (F.order d))
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (n : ℕ) (out : MultiUserChoiceOut)
    (hvalid : F.batchQueriesValid u q d out.queries = true) :
    (PMF.uniformOfFintype (Fin u × Fin q → ZMod (F.order d))).bind (fun γ =>
      (ProbComp.eval (A.guess n out.advState (out.queries.zipIdx.map fun (qry, k) =>
        let pair := ((List.ofFn fun i : Fin u => (α i • F.generator d,
          List.ofFn fun j : Fin q =>
            (β (i, j) • F.generator d, γ (i, j) • F.generator d))).getD qry.userIdx (0, [])).2.getD
            k (0, 0)
        encProd encBits encBits
          (F.encode d pair.1, F.add (d, F.encode d pair.2, qry.leftMsg))))).bind PMF.pure) =
    (PMF.uniformOfFintype (Fin u × Fin q → ZMod (F.order d))).bind (fun γ =>
      (ProbComp.eval (A.guess n out.advState (out.queries.zipIdx.map fun (qry, k) =>
        let pair := ((List.ofFn fun i : Fin u => (α i • F.generator d,
          List.ofFn fun j : Fin q =>
            (β (i, j) • F.generator d, γ (i, j) • F.generator d))).getD qry.userIdx (0, [])).2.getD
            k (0, 0)
        encProd encBits encBits
          (F.encode d pair.1, F.add (d, F.encode d pair.2, qry.rightMsg))))).bind PMF.pure) := by
  have hval := Bool.and_eq_true_iff.mp hvalid
  have hx0 : ∀ k : Fin out.queries.length, ∃ x : ZMod (F.order d),
      out.queries[k.val].leftMsg = F.encode d (x • F.generator d) := fun k =>
    elemGuard_eq_encode F d _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp hval.2 _ (List.getElem_mem k.isLt))).1).2
  have hx1 : ∀ k : Fin out.queries.length, ∃ x : ZMod (F.order d),
      out.queries[k.val].rightMsg = F.encode d (x • F.generator d) := fun k =>
    elemGuard_eq_encode F d _ (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp hval.2 _ (List.getElem_mem k.isLt))).2
  choose x0 hx0_eq using hx0
  choose x1 hx1_eq using hx1
  let shift (p : Fin u × Fin q) : ZMod (F.order d) :=
    if h1 : p.2.val < out.queries.length then
      if p.1.val = out.queries[p.2.val].userIdx then
        x0 ⟨p.2.val, h1⟩ - x1 ⟨p.2.val, h1⟩
      else 0
    else 0
  let σ : (Fin u × Fin q → ZMod (F.order d)) ≃ (Fin u × Fin q → ZMod (F.order d)) :=
    Equiv.piCongrRight fun p => Equiv.addRight (shift p)
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv σ, PMF.bind_map]
  congr 1; funext γ
  congr 2; congr 1
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map, List.length_zipIdx] at hi
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  have hu : out.queries[i].userIdx < u := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hval.2 _ (List.getElem_mem hi))).1).1
  have hk : i < q := Nat.lt_of_lt_of_le hi (decide_eq_true_eq.mp hval.1)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, List.length_ofFn,
    hu, hk, Option.getD_some, List.getElem_ofFn]
  rw [hx0_eq ⟨i, hi⟩, hx1_eq ⟨i, hi⟩, add_encode_smul, add_encode_smul]
  have hshift : σ γ (⟨out.queries[i].userIdx, hu⟩, ⟨i, hk⟩) =
      γ (⟨out.queries[i].userIdx, hu⟩, ⟨i, hk⟩) + (x0 ⟨i, hi⟩ - x1 ⟨i, hi⟩) := by
    simp [σ, shift, hi]
  rw [hshift]
  congr 2; apply congrArg (F.encode d)
  rw [← add_smul, ← add_smul]
  exact congrArg (· • F.generator d) (by ring)

theorem multiDDHRandomGame_batchToMultiDDH_false_eq_true (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (n : ℕ) :
    F.multiDDHRandomGame setup users challenges
        (F.batchToMultiDDH users challenges A false) n =
      F.multiDDHRandomGame setup users challenges
        (F.batchToMultiDDH users challenges A true) n := by
  unfold multiDDHRandomGame
  simp only [PMF.monad_bind_eq_bind]
  congr 1; funext d
  rw [iid_multiDDHRandomBlockLaw_eq]
  simp only [PMF.bind_map, PMF.bind_bind]
  congr 1; funext α
  congr 1; funext β
  simp only [batchToMultiDDH, ProbComp.eval_bind, ProbComp.eval_pure, List.map_ofFn,
    Function.comp_def]
  rw [PMF.bind_comm, PMF.bind_comm (PMF.uniformOfFintype _)]
  congr 1; funext out
  by_cases hvalid : F.batchQueriesValid (users n) (challenges n) d out.queries = true
  · have hok_len :
        ∀ γ : Fin (users n) × Fin (challenges n) → ZMod (F.order d),
        (List.ofFn fun i : Fin (users n) => (α i • F.generator d,
            List.ofFn fun j : Fin (challenges n) =>
              (β (i, j) • F.generator d, γ (i, j) • F.generator d))).all
            (fun b => b.2.length == challenges n) = true := fun _ => by
      simp [List.all_eq_true]
    simp only [List.length_ofFn, beq_self_eq_true, Bool.true_and, hok_len, hvalid, ite_true]
    exact multiDDHRandomGame_batchToMultiDDH_valid_eq (users n) (challenges n) d α β A n out hvalid
  · have hfalse : F.batchQueriesValid (users n) (challenges n) d out.queries = false :=
      Bool.eq_false_iff.mpr hvalid
    simp [hfalse]

theorem advantage_multiUserBatchGame_le_multiDDH (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.advantage
        (F.multiUserBatchGame setup users challenges A false n)
        (F.multiUserBatchGame setup users challenges A true n) ≤
      Game.advantage
        (F.multiDDHRealGame setup users challenges (F.batchToMultiDDH users challenges A false) n)
        (F.multiDDHRandomGame setup users challenges
          (F.batchToMultiDDH users challenges A false) n) +
      Game.advantage
        (F.multiDDHRealGame setup users challenges (F.batchToMultiDDH users challenges A true) n)
        (F.multiDDHRandomGame setup users challenges
          (F.batchToMultiDDH users challenges A true) n) := by
  rw [← F.multiDDHRealGame_batchToMultiDDH setup users challenges A false n,
      ← F.multiDDHRealGame_batchToMultiDDH setup users challenges A true n]
  refine (Game.advantage_triangle _
    (F.multiDDHRandomGame setup users challenges (F.batchToMultiDDH users challenges A false) n)
    _).trans (add_le_add le_rfl ?_)
  rw [F.multiDDHRandomGame_batchToMultiDDH_false_eq_true, Game.advantage_comm]

theorem advantage_multiUserBatchGame_le_ddh (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.advantage
        (F.multiUserBatchGame setup users challenges A false n)
        (F.multiUserBatchGame setup users challenges A true n) ≤
      Game.advantage
        (F.ddhRealGame setup (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A false)) n)
        (F.ddhRandomGame setup (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A false)) n) +
      Game.advantage
        (F.ddhRealGame setup (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A true)) n)
        (F.ddhRandomGame setup (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A true)) n) +
      2 * ((∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n) := by
  have h0 := F.advantage_multiDDHGame_le setup users challenges
    (F.batchToMultiDDH users challenges A false) n
  have h1 := F.advantage_multiDDHGame_le setup users challenges
    (F.batchToMultiDDH users challenges A true) n
  refine (F.advantage_multiUserBatchGame_le_multiDDH setup users challenges A n).trans ?_
  calc _ ≤ _ := add_le_add h0 h1
    _ = _ := by ring

private theorem advantage_single_elGamalEncryptProb_le (d : ℕ → F.Desc) (n : ℕ)
    (u : F.Carrier (d n)) (msg : List Bool) (hm : F.isElem (d n, msg) = true)
    (k : List Bool → Game) :
    Game.advantage
      ((ProbComp.eval (F.elGamalEncryptProb (fun _ m => m) d n
        (encProd F.encDesc encBits (d n, F.encode (d n) u)) msg)).bind k)
      ((PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun b =>
        k (encProd encBits encBits
          (F.encode (d n) (b • F.generator (d n)), F.add (d n, F.encode (d n) (b • u), msg)))) ≤
      (1 : ℝ≥0) / 2 ^ n := by
  obtain ⟨mx, hmx⟩ := elemGuard_eq_encode F (d n) msg hm
  have henc := F.eval_elGamalEncryptProb_encode d n u (mx • F.generator (d n))
  rw [hmx, henc]
  simp only [elGamalExplicitCoinPKEWith, Protocols.ExplicitCoinPKE.encrypt,
    ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map, PMF.bind_bind,
    Function.comp_def, PMF.pure_bind, ← F.add_encode]
  let k' : ZMod (F.order (d n)) → Game := fun b =>
    k (encProd encBits encBits (F.encode (d n) (b • F.generator (d n)),
      F.add (d n, F.encode (d n) (b • u), F.encode (d n) (mx • F.generator (d n)))))
  exact F.advantage_bind_sampleExp_le n (d n) k'

private theorem list_zipIdx_succ {α : Type} (l : List α) (k : ℕ) :
    l.zipIdx (k + 1) = (l.zipIdx k).map (Prod.map id (· + 1)) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => simp [ih (k + 1)]

private theorem advantage_mapM_elGamalEncryptProb_le (d : ℕ → F.Desc) (n : ℕ)
    (pks : List (F.Carrier (d n))) (bit : Bool) (queries : List MultiUserChallengeQuery)
    (hval : queries.all
      (fun qry => F.isElem (d n, qry.leftMsg) && F.isElem (d n, qry.rightMsg)) = true)
    (k : List (List Bool) → Game) :
    Game.advantage
      ((ProbComp.eval (queries.mapM fun qry =>
        F.elGamalEncryptProb (fun _ m => m) d n
          (encProd F.encDesc encBits (d n, F.encode (d n) (pks.getD qry.userIdx 0)))
          (if bit then qry.rightMsg else qry.leftMsg))).bind k)
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order (d n)))) queries.length).bind fun β =>
        k (queries.zipIdx.map fun (qry, j) =>
          let u := pks.getD qry.userIdx 0
          let b := (List.ofFn β).getD j 0
          let msg := if bit then qry.rightMsg else qry.leftMsg
          encProd encBits encBits
            (F.encode (d n) (b • F.generator (d n)), F.add (d n, F.encode (d n) (b • u), msg)))) ≤
      (queries.length : ℝ≥0) / 2 ^ n := by
  induction queries generalizing k with
  | nil => simp [PMF.iid]
  | cons qry rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hval
    rcases hval with ⟨⟨hl, hr⟩, hrest⟩
    have hm : F.isElem (d n, if bit then qry.rightMsg else qry.leftMsg) = true := by
      cases bit <;> simp [hl, hr]
    have hstep := advantage_single_elGamalEncryptProb_le d n (pks.getD qry.userIdx 0) _ hm
      fun ct0 => (ProbComp.eval (rest.mapM fun q => F.elGamalEncryptProb (fun _ m => m) d n
        (encProd F.encDesc encBits (d n, F.encode (d n) (pks.getD q.userIdx 0)))
        (if bit then q.rightMsg else q.leftMsg))).bind fun cts => k (ct0 :: cts)
    have htail := Game.advantage_bind_le_nnreal
      (PMF.uniformOfFintype (ZMod (F.order (d n)))) _ _ fun b0 =>
      ih hrest fun cts => k (encProd encBits encBits (F.encode (d n) (b0 • F.generator (d n)),
        F.add (d n, F.encode (d n) (b0 • pks.getD qry.userIdx 0),
          if bit then qry.rightMsg else qry.leftMsg)) :: cts)
    simp only [List.mapM_cons, ProbComp.eval_bind, PMF.bind_bind,
      ProbComp.eval_pure, PMF.pure_bind] at hstep ⊢
    rw [List.length_cons, PMF.iid_eq_pi, Probability.PMF.pi_fin_succ, PMF.bind_bind]
    simp only [PMF.bind_map]
    calc Game.advantage _ _
        ≤ Game.advantage _
            ((PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun b0 =>
              (ProbComp.eval (rest.mapM fun q => F.elGamalEncryptProb (fun _ m => m) d n
                (encProd F.encDesc encBits (d n, F.encode (d n) (pks.getD q.userIdx 0)))
                (if bit then q.rightMsg else q.leftMsg))).bind fun cts =>
                k (encProd encBits encBits (F.encode (d n) (b0 • F.generator (d n)),
                  F.add (d n, F.encode (d n) (b0 • pks.getD qry.userIdx 0),
                    if bit then qry.rightMsg else qry.leftMsg)) :: cts)) +
          Game.advantage
            ((PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun b0 =>
              (ProbComp.eval (rest.mapM fun q => F.elGamalEncryptProb (fun _ m => m) d n
                (encProd F.encDesc encBits (d n, F.encode (d n) (pks.getD q.userIdx 0)))
                (if bit then q.rightMsg else q.leftMsg))).bind fun cts =>
                k (encProd encBits encBits (F.encode (d n) (b0 • F.generator (d n)),
                  F.add (d n, F.encode (d n) (b0 • pks.getD qry.userIdx 0),
                    if bit then qry.rightMsg else qry.leftMsg)) :: cts))
            ((PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun a =>
              ((Probability.PMF.pi fun _ : Fin rest.length =>
                  PMF.uniformOfFintype (ZMod (F.order (d n))))).bind fun b =>
                k ((qry :: rest).zipIdx.map fun (q, j) =>
                  encProd encBits encBits (F.encode (d n) ((List.ofFn (Fin.cons a b)).getD j 0 •
                      F.generator (d n)),
                    F.add (d n, F.encode (d n) ((List.ofFn (Fin.cons a b)).getD j 0 •
                      pks.getD q.userIdx 0), if bit then q.rightMsg else q.leftMsg)))) :=
          Game.advantage_triangle _ _ _
      _ ≤ (1 : ℝ≥0) / 2 ^ n + (rest.length : ℝ≥0) / 2 ^ n := by
          refine add_le_add hstep ?_
          simpa [PMF.iid_eq_pi, List.zipIdx_cons', list_zipIdx_succ, List.ofFn_succ,
            List.map_map, Function.comp_def, List.getD_cons_zero, List.getD_cons_succ] using htail
      _ = ((rest.length + 1 : ℕ) : ℝ≥0) / 2 ^ n := by push_cast; ring

private theorem advantage_multiUserBatchProbGame_rep_le (d : ℕ → F.Desc)
    (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (bit : Bool) (n : ℕ) :
    let k_α : List (ZMod (F.order (d n))) → Game := fun α =>
      let pks := α.map fun a => a • F.generator (d n)
      (ProbComp.eval (A.choose n (d n) pks)).bind fun out =>
        if F.batchQueriesValid (users n) (challenges n) (d n) out.queries then
          (ProbComp.eval (out.queries.mapM fun qry =>
            F.elGamalEncryptProb (fun _ m => m) d n
              (encProd F.encDesc encBits (d n, F.encode (d n) (pks.getD qry.userIdx 0)))
              (if bit then qry.rightMsg else qry.leftMsg))).bind fun cts =>
            ProbComp.eval (A.guess n out.advState cts)
        else PMF.pure false
    Game.advantage (ProbComp.eval (F.multiUserBatchProbGame d users challenges A bit n))
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order (d n)))) (users n)).bind fun α =>
        k_α (List.ofFn α)) ≤
      (users n : ℝ≥0) * (1 / 2 ^ n) := by
  intro k_α
  have hmap := PrimeOrderGroupFamily.advantage_replicate_iid_le (users n)
    ((Nat.cast : ℕ → ZMod (F.order (d n))) <$> F.sampleExp n (d n))
    (PMF.uniformOfFintype (ZMod (F.order (d n))))
    (fun k => by
      rw [ProbComp.eval_map, PMF.bind_map]
      exact F.advantage_bind_sampleExp_le n (d n) k) k_α
  have hrep_map :
      ProbComp.eval (OracleComp.replicate (users n)
        ((Nat.cast : ℕ → ZMod (F.order (d n))) <$> F.sampleExp n (d n))) =
      (ProbComp.eval (OracleComp.replicate (users n) (F.sampleExp n (d n)))).map
        (List.map Nat.cast) := by
    induction (users n) with
    | zero => simp [OracleComp.replicate_zero]
    | succ m ih =>
      simp only [OracleComp.replicate_succ, ProbComp.eval_bind, ProbComp.eval_map,
        PMF.map_bind, PMF.bind_map, Function.comp_def, ih]
      congr 1; funext a
      rw [PMF.map_comp, PMF.map_comp]
      rfl
  have hrep_eq :
      ((ProbComp.eval (OracleComp.replicate (users n)
        ((Nat.cast : ℕ → ZMod (F.order (d n))) <$> F.sampleExp n (d n)))).bind
        fun x => k_α x) =
      ProbComp.eval (F.multiUserBatchProbGame d users challenges A bit n) := by
    rw [hrep_map, PMF.bind_map]
    simp only [multiUserBatchProbGame, k_α, ProbComp.eval_bind, Function.comp_def]
    congr 1; funext α
    have hdo (x : List ℕ) :
        (do let a ← x; pure (↑a : ZMod (F.order (d n)))) = x.map Nat.cast := by
      induction x with
      | nil => rfl
      | cons a t ih => exact congrArg (List.cons (a : ZMod (F.order (d n)))) ih
    rw [hdo]
    simp [List.map_map, Function.comp_def, apply_ite ProbComp.eval, ProbComp.eval_bind,
      ProbComp.eval_pure]
  simpa [hrep_eq] using hmap

theorem advantage_multiUserBatchProbGame_multiUserBatchGame_le (d : ℕ → F.Desc)
    (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (bit : Bool) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A bit n))
        (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A bit n) ≤
      (users n + challenges n : ℝ≥0) / 2 ^ n := by
  let k_α : List (ZMod (F.order (d n))) → Game := fun α =>
    let pks := α.map fun a => a • F.generator (d n)
    (ProbComp.eval (A.choose n (d n) pks)).bind fun out =>
      if F.batchQueriesValid (users n) (challenges n) (d n) out.queries then
        (ProbComp.eval (out.queries.mapM fun qry =>
          F.elGamalEncryptProb (fun _ m => m) d n
            (encProd F.encDesc encBits (d n, F.encode (d n) (pks.getD qry.userIdx 0)))
            (if bit then qry.rightMsg else qry.leftMsg))).bind fun cts =>
          ProbComp.eval (A.guess n out.advState cts)
      else PMF.pure false
  have hrep := advantage_multiUserBatchProbGame_rep_le d users challenges A bit n
  have hq : Game.advantage
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order (d n)))) (users n)).bind fun α =>
        k_α (List.ofFn α))
      (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A bit n) ≤
      (challenges n : ℝ≥0) / 2 ^ n := by
    unfold multiUserBatchGame
    simp only [Function.comp_def, PMF.monad_bind_eq_bind, PMF.pure_bind]
    refine Game.advantage_bind_le_nnreal _ _ _ fun α => ?_
    dsimp only [k_α]; simp only [List.map_ofFn, Function.comp_def]
    refine Game.advantage_bind_le_nnreal _ _ _ fun out => ?_
    by_cases hval : F.batchQueriesValid (users n) (challenges n) (d n) out.queries = true
    · have hval' := Bool.and_eq_true_iff.mp hval
      have helem : out.queries.all (fun qry =>
          F.isElem (d n, qry.leftMsg) && F.isElem (d n, qry.rightMsg)) = true :=
        List.all_eq_true.mpr fun q hq_mem => by
          have hq := List.all_eq_true.mp hval'.2 q hq_mem
          simp only [Bool.and_eq_true] at hq ⊢
          exact ⟨hq.1.2, hq.2⟩
      simp only [hval, ite_true]
      exact (advantage_mapM_elGamalEncryptProb_le d n _ bit out.queries helem _).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (decide_eq_true_eq.mp hval'.1))
          (pow_nonneg zero_le _))
    · simp [Bool.eq_false_iff.mpr hval]
  exact (Game.advantage_triangle _ _ _).trans ((add_le_add hrep hq).trans_eq (by ring))

section ConcreteAndAsymptotic

/-- **Concrete scalar BBM multi-user ElGamal IND-CPA reduction** ([BonehShoup2023] Exercise 10.11
and Bellare–Boldyreva–Micali EUROCRYPT 2000 Theorem 4.1): tight factor-`2` reduction on
left-vs-right `advantage` from concrete scalar `WithinDDHTimeUpTo` security of `F` with zero
`users n * challenges n` hybrid loss. -/
theorem DDH.multiUserBatch_within {setup : ℕ → PMF F.Desc} {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary)
    {ddhLen : ℕ → ℕ} {ε_ddh : ℕ → ℕ → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (F.WithinDDHTimeUpTo ddhLen) ε_ddh) :
    let chooseLen := fun n => F.multiDDHOverheadLen users challenges husers hchallenges (ddhLen n)
    IndistinguishableWithin
      (F.multiUserBatchGame setup users challenges · false)
      (F.multiUserBatchGame setup users challenges · true)
      (WithinBatchTimeUpTo chooseLen
        (batchGuessLen F users challenges husers hchallenges chooseLen))
      (fun n t =>
        2 * (ε_ddh n (F.multiDDHTimeMap users challenges husers hchallenges ddhLen n
          (batchToMultiDDHTimeMap F users challenges husers hchallenges chooseLen n t)) +
          (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n)) := by
  intro chooseLen n t A hA
  have hmddh := DDH.multiDDH_within husers hchallenges hDDH
  have h0 := hmddh n _ (F.batchToMultiDDH users challenges A false)
    (withinMultiDDHTimeUpTo_batchToMultiDDH husers hchallenges false hA)
  have h1 := hmddh n _ (F.batchToMultiDDH users challenges A true)
    (withinMultiDDHTimeUpTo_batchToMultiDDH husers hchallenges true hA)
  refine (F.advantage_multiUserBatchGame_le_multiDDH setup users challenges A n).trans ?_
  calc _ ≤ _ := add_le_add h0 h1
    _ = _ := by ring

/-- **Concrete length-schedule BBM multi-user ElGamal IND-CPA reduction** without a description
length bound on `setup`. -/
theorem DDH.multiUserBatch_within_schedule {setup : ℕ → PMF F.Desc}
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary)
    {ε_ddh : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHTime ε_ddh) :
    IndistinguishableWithin
      (F.multiUserBatchGame setup users challenges · false)
      (F.multiUserBatchGame setup users challenges · true)
      (WithinBatchTime (F := F.toPrimeOrderGroupFamily))
      (fun n T =>
        2 * (ε_ddh n (fun L =>
          2 * F.multiDDHOverheadLen users challenges husers hchallenges L +
            (Finset.range
              (F.multiDDHOverheadLen users challenges husers hchallenges L + 1)).sup
              (batchToMultiDDHSchedule F users challenges husers hchallenges T) + 4) +
          (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n)) := by
  intro n T A hA
  have hmddh := DDH.multiDDH_within_schedule husers hchallenges hDDH
  have h0 := hmddh n _ (F.batchToMultiDDH users challenges A false)
    (withinMultiDDHTime_batchToMultiDDH husers hchallenges false hA)
  have h1 := hmddh n _ (F.batchToMultiDDH users challenges A true)
    (withinMultiDDHTime_batchToMultiDDH husers hchallenges true hA)
  refine (F.advantage_multiUserBatchGame_le_multiDDH setup users challenges A n).trans ?_
  calc _ ≤ _ := add_le_add h0 h1
    _ = _ := by ring

/-- **Concrete factor-`1` random-bit BBM multi-user ElGamal guessing advantage bound.** -/
theorem DDH.multiUserBatchGuess_within {setup : ℕ → PMF F.Desc}
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary)
    {ddhLen : ℕ → ℕ} {ε_ddh : ℕ → ℕ → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (F.WithinDDHTimeUpTo ddhLen) ε_ddh) :
    let chooseLen := fun n => F.multiDDHOverheadLen users challenges husers hchallenges (ddhLen n)
    ∀ n t A, WithinBatchTimeUpTo chooseLen
      (batchGuessLen F users challenges husers hchallenges chooseLen) n t A →
      Game.guessingAdvantage (F.multiUserBatchGuessGame setup users challenges A n) ≤
        ε_ddh n (F.multiDDHTimeMap users challenges husers hchallenges ddhLen n
          (batchToMultiDDHTimeMap F users challenges husers hchallenges chooseLen n t)) +
          (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n := by
  intro chooseLen n t A hA
  rw [multiUserBatchGuessGame, guessingAdvantage_uniform_bool_eq]
  have h := DDH.multiUserBatch_within husers hchallenges hDDH n t A hA
  calc _ ≤ (1 / 2 : ℝ≥0) * (2 * (ε_ddh n _ + _ + _)) := mul_le_mul_of_nonneg_left h zero_le
    _ = _ := by ring

private theorem advantage_multiUserBatchProbGame_le_ideal (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n)) ≤
      Game.advantage
        (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A false n)
        (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A true n) +
      2 * ((users n + challenges n : ℝ≥0) / 2 ^ n) := by
  have hp0 :=
    F.advantage_multiUserBatchProbGame_multiUserBatchGame_le d users challenges A false n
  have hp1 := F.advantage_multiUserBatchProbGame_multiUserBatchGame_le d users challenges A true n
  calc Game.advantage
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n))
      ≤ Game.advantage
          (ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
          (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A false n) +
        Game.advantage
          (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A false n)
          (ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n)) :=
        Game.advantage_triangle _ _ _
    _ ≤ (users n + challenges n : ℝ≥0) / 2 ^ n +
        (Game.advantage
          (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A false n)
          (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A true n) +
        Game.advantage
          (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A true n)
          (ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n))) :=
        add_le_add hp0 (Game.advantage_triangle _ _ _)
    _ ≤ Game.advantage
          (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A false n)
          (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A true n) +
        2 * ((users n + challenges n : ℝ≥0) / 2 ^ n) := by
        rw [Game.advantage_comm (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A true n)]
        exact (add_le_add le_rfl (add_le_add le_rfl hp1)).trans_eq (by ring)

/-- **Concrete scalar `ProbComp` batch multi-user ElGamal IND-CPA bound** using `sampleExp`
keys and `elGamalEncryptProb` ciphertexts. -/
theorem DDH.multiUserBatchProb_within {d : ℕ → F.Desc} {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary)
    {ddhLen : ℕ → ℕ} {ε_ddh : ℕ → ℕ → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame (PMF.pure ∘ d))
      (F.ddhRandomGame (PMF.pure ∘ d)) (F.WithinDDHTimeUpTo ddhLen) ε_ddh) :
    let chooseLen := fun n => F.multiDDHOverheadLen users challenges husers hchallenges (ddhLen n)
    IndistinguishableWithin
      (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
      (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n))
      (WithinBatchTimeUpTo chooseLen
        (batchGuessLen F users challenges husers hchallenges chooseLen))
      (fun n t =>
        2 * (ε_ddh n (F.multiDDHTimeMap users challenges husers hchallenges ddhLen n
          (batchToMultiDDHTimeMap F users challenges husers hchallenges chooseLen n t)) +
          (F.order (d n) : ℝ≥0)⁻¹ +
          (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n) +
          2 * ((users n + challenges n : ℝ≥0) / 2 ^ n)) := by
  intro chooseLen n t A hA
  have hid := DDH.multiUserBatch_within husers hchallenges hDDH n t A hA
  dsimp only [chooseLen] at hid ⊢
  simp only [Function.comp_apply, PMF.pure_apply, ite_mul, one_mul, zero_mul,
    tsum_ite_eq, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] at hid
  exact (F.advantage_multiUserBatchProbGame_le_ideal d users challenges A n).trans
    (add_le_add hid le_rfl)

/-- **Asymptotic BBM batch multi-user ElGamal IND-CPA security under DDH.** -/
theorem DDH.multiUserBatch_indcpa {setup : ℕ → PMF F.Desc} {users challenges : ℕ → ℕ}
    (hDDH : F.DDH setup)
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ∀ A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily, A.IsPPT →
      Negligible (fun n => Game.advantage
        (F.multiUserBatchGame setup users challenges A false n)
        (F.multiUserBatchGame setup users challenges A true n)) := by
  intro A hA
  have hmddh := DDH.multiDDH hDDH husers hchallenges
  have h0 := hmddh _ (MultiUserBatchAdversary.isPPT_batchToMultiDDH husers hchallenges hA false)
  have h1 := hmddh _ (MultiUserBatchAdversary.isPPT_batchToMultiDDH husers hchallenges hA true)
  negligible using F.advantage_multiUserBatchGame_le_multiDDH setup users challenges A

/-- **Asymptotic `ProbComp` batch multi-user ElGamal IND-CPA security under DDH.** -/
theorem DDH.multiUserBatchProb_indcpa {d : ℕ → F.Desc} {users challenges : ℕ → ℕ}
    (hDDH : F.DDH (PMF.pure ∘ d))
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ∀ A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily, A.IsPPT →
      Negligible (fun n => Game.advantage
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n))) := by
  intro A hA
  have hideal := DDH.multiUserBatch_indcpa hDDH husers hchallenges A hA
  have husers_poly : PolynomiallyBounded users := husers.polynomiallyBounded
  have hchall_poly : PolynomiallyBounded challenges := hchallenges.polynomiallyBounded
  negligible using F.advantage_multiUserBatchProbGame_le_ideal d users challenges A

end ConcreteAndAsymptotic

end BatchReductions

section AdaptiveDefinitions

variable (F : DecodablePrimeOrderGroupFamily)

/-- Answer one adaptive LR-encryption oracle query `(userIdx, leftMsg, rightMsg)` for `u` users,
returning `encProd encBits encBits (c₁, c₂)` for valid queries and `[]` otherwise. -/
@[expose] noncomputable def adaptiveElGamalReply (u : ℕ) (d : F.Desc)
    (pks : List (F.Carrier d)) (bit : Bool) (w : List Bool) : PMF (List Bool) :=
  match decodeQueryWord w with
  | some qry =>
    if qry.userIdx < u && F.isElem (d, qry.leftMsg) && F.isElem (d, qry.rightMsg) then
      let pk := pks.getD qry.userIdx 0
      let msg := if bit then qry.rightMsg else qry.leftMsg
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        PMF.pure (encProd encBits encBits
          (F.encode d (b • F.generator d), F.add (d, F.encode d (b • pk), msg)))
    else
      PMF.pure []
  | none => PMF.pure []

/-- Query-capped stateful LR-encryption oracle for adaptive multi-user ElGamal (`cnt < q`),
charging every call against `q` and answering with `([], cnt)` once exhausted. -/
@[expose] noncomputable def adaptiveElGamalOracle (u q : ℕ) (d : F.Desc)
    (pks : List (F.Carrier d)) (bit : Bool) (req : Unit × List Bool) (cnt : ℕ) :
    PMF (List Bool × ℕ) :=
  if cnt < q then
    (F.adaptiveElGamalReply u d pks bit req.2).map (·, cnt + 1)
  else
    PMF.pure ([], cnt)

/-- Uncapped memoryless LR-encryption oracle matching `adaptiveElGamalOracle` on adversaries
satisfying `IsQueryBounded q`. -/
@[expose] noncomputable def adaptiveElGamalUncappedOracle (u : ℕ) (d : F.Desc)
    (pks : List (F.Carrier d)) (bit : Bool) (req : Unit × List Bool) : PMF (List Bool) :=
  F.adaptiveElGamalReply u d pks bit req.2

/-- Adaptive LR-oracle multi-user, multi-challenge ElGamal IND-CPA game (`WordOracleComp Unit Bool`)
enforcing at most `challenges n` oracle queries via the stateful counter `cnt`. -/
@[expose] noncomputable def multiUserAdaptiveGame (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → WordOracleComp Unit Bool)
    (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (users n)
  let pks := List.ofFn fun i => α i • F.generator d
  let inp : MultiUserPKInput F.toPrimeOrderGroupFamily := ⟨n, d, pks⟩
  (ProbOracleComp.runWith
    (F.adaptiveElGamalOracle (users n) (challenges n) d pks bit)
    (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily inp)) 0).map Prod.fst

/-- Random-bit guessing version of `multiUserAdaptiveGame`. -/
@[expose] noncomputable def multiUserAdaptiveGuessGame (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → WordOracleComp Unit Bool) (n : ℕ) :
    Game := do
  let b ← PMF.uniformOfFintype Bool
  let r ← F.multiUserAdaptiveGame setup users challenges A b n
  PMF.pure (b == r)

/-- Uncapped memoryless variant of `multiUserAdaptiveGame`. -/
@[expose] noncomputable def multiUserAdaptiveUncappedGame (setup : ℕ → PMF F.Desc)
    (users : ℕ → ℕ) (A : ℕ → List Bool → WordOracleComp Unit Bool)
    (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (users n)
  let pks := List.ofFn fun i => α i • F.generator d
  let inp : MultiUserPKInput F.toPrimeOrderGroupFamily := ⟨n, d, pks⟩
  (ProbOracleComp.runWith
    (fun req (_ : Unit) => (F.adaptiveElGamalUncappedOracle (users n) d pks bit req).map (·, ()))
    (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily inp)) ()).map Prod.fst

/-- Stateful Multi-DDH oracle handler used by `adaptiveToMultiDDH`: answers the `cnt`-th query for
user `i` using the `cnt`-th challenge pair `(x.blocks.getD i (0, [])).2.getD cnt (0, 0)`. -/
@[expose] def adaptiveMultiDDHOracle (users challenges : ℕ → ℕ) (bit : Bool)
    (x : F.MultiDDHInput) (req : Unit × List Bool) : StateT ℕ ProbComp (List Bool) :=
  fun cnt =>
    if cnt < challenges x.secParam then
      match decodeQueryWord req.2 with
      | some qry =>
        if qry.userIdx < users x.secParam &&
            F.isElem (x.groupParameters, qry.leftMsg) &&
            F.isElem (x.groupParameters, qry.rightMsg) then
          let pair := (x.blocks.getD qry.userIdx (0, [])).2.getD cnt (0, 0)
          let msg := if bit then qry.rightMsg else qry.leftMsg
          let reply := encProd encBits encBits
            (F.encode x.groupParameters pair.1,
              F.add (x.groupParameters, F.encode x.groupParameters pair.2, msg))
          pure (reply, cnt + 1)
        else
          pure ([], cnt + 1)
      | none => pure ([], cnt + 1)
    else
      pure ([], cnt)

/-- Multi-DDH distinguisher realizing the Bellare–Boldyreva–Micali adaptive LR-oracle reduction. -/
@[expose] noncomputable def adaptiveToMultiDDH (users challenges : ℕ → ℕ)
    (A : ℕ → List Bool → WordOracleComp Unit Bool) (bit : Bool) :
    F.toPrimeOrderGroupFamily.MultiDDHDistinguisher :=
  fun n d blocks => do
    let pks := blocks.map Prod.fst
    let inp : MultiUserPKInput F.toPrimeOrderGroupFamily := ⟨n, d, pks⟩
    let x : F.MultiDDHInput := ⟨n, d, blocks⟩
    let res ← ((A n (encMultiUserPKInput F.toPrimeOrderGroupFamily inp)).runState
      (F.adaptiveMultiDDHOracle users challenges bit x)).run 0
    return res.1

end AdaptiveDefinitions

section AdaptiveReductions

variable {F : DecodablePrimeOrderGroupFamily}

private abbrev RawDDHArgs (F : PrimeOrderGroupFamily) : Type :=
  ℕ × F.Desc × List (List Bool × List (List Bool × List Bool))

private def encRawDDHArgs (F : PrimeOrderGroupFamily) : RawDDHArgs F ↪ List Bool :=
  encProd encUnary (encProd F.encDesc
    (encList (encProd encBits (encList (encProd encBits encBits)))))

private def multiDDHToRaw (F : PrimeOrderGroupFamily) (x : F.MultiDDHInput) : RawDDHArgs F :=
  (x.secParam, x.groupParameters, x.blocks.map fun b =>
    (F.encode x.groupParameters b.1,
      b.2.map fun pr => (F.encode x.groupParameters pr.1, F.encode x.groupParameters pr.2)))

private theorem computableInPolyTime_multiDDHToRaw (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (multiDDHToRaw F) F.encMultiDDHInput (encRawDDHArgs F) :=
  ComputableInPolyTime.of_eq fun x => by
    simp [multiDDHToRaw, encRawDDHArgs, F.encMultiDDHInput_apply, encProd_apply,
      F.encList_encMultiDDHBlock]

private def rawAdaptiveMultiDDHOracle (F : DecodablePrimeOrderGroupFamily)
    (users challenges : ℕ → ℕ) (bit : Bool)
    (call : RawDDHArgs F.toPrimeOrderGroupFamily × (Unit × List Bool) × ℕ) :
    List Bool × ℕ :=
  match call with
  | ((n, d, rawBlocks), (_, reqWord), cnt) =>
    if cnt < challenges n then
      let oq := decodeQueryWord reqWord
      let qry := oq.getD ⟨0, [], []⟩
      if oq.isSome && decide (qry.userIdx < users n) &&
          F.isElem (d, qry.leftMsg) && F.isElem (d, qry.rightMsg) then
        let zeroWord := F.smul (d, 0, F.encode d (F.generator d))
        let block := (rawBlocks[qry.userIdx]?).getD (zeroWord, [])
        let pair := (block.2[cnt]?).getD (zeroWord, zeroWord)
        let msg := if bit then qry.rightMsg else qry.leftMsg
        (encProd encBits encBits (pair.1, F.add (d, pair.2, msg)), cnt + 1)
      else
        ([], cnt + 1)
    else
      ([], cnt)

private theorem adaptiveMultiDDHOracle_eq_raw (F : DecodablePrimeOrderGroupFamily)
    (users challenges : ℕ → ℕ) (bit : Bool) (x : F.MultiDDHInput)
    (req : Unit × List Bool) (cnt : ℕ) :
    F.adaptiveMultiDDHOracle users challenges bit x req cnt =
      pure (rawAdaptiveMultiDDHOracle F users challenges bit
        (multiDDHToRaw F.toPrimeOrderGroupFamily x, req, cnt)) := by
  unfold adaptiveMultiDDHOracle rawAdaptiveMultiDDHOracle multiDDHToRaw
  dsimp only
  have hzero : F.smul (x.groupParameters, 0, F.encode x.groupParameters
      (F.generator x.groupParameters)) = F.encode x.groupParameters 0 := by
    rw [F.smul_encode, Nat.cast_zero, zero_smul]
  by_cases hcnt : cnt < challenges x.secParam
  · simp only [hcnt, ↓reduceIte]
    cases decodeQueryWord req.2 with
    | none => simp
    | some qry =>
      simp only [Option.isSome_some, Bool.true_and, Option.getD_some]
      by_cases hguard : (qry.userIdx < users x.secParam &&
          F.isElem (x.groupParameters, qry.leftMsg) &&
          F.isElem (x.groupParameters, qry.rightMsg)) = true
      · have hpair :
            (((x.blocks.map fun b => (F.encode x.groupParameters b.1,
              b.2.map fun pr => (F.encode x.groupParameters pr.1,
                F.encode x.groupParameters pr.2)))[qry.userIdx]?).getD
              (F.encode x.groupParameters 0, [])).2[cnt]?.getD
              (F.encode x.groupParameters 0, F.encode x.groupParameters 0) =
              (F.encode x.groupParameters
                ((x.blocks.getD qry.userIdx (0, [])).2.getD cnt (0, 0)).1,
                F.encode x.groupParameters
                  ((x.blocks.getD qry.userIdx (0, [])).2.getD cnt (0, 0)).2) := by
          rw [List.getElem?_map, List.getD_eq_getElem?_getD]
          cases hbi : x.blocks[qry.userIdx]? with
          | none => simp [hbi]
          | some b =>
            simp only [Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD,
              List.getElem?_map]
            cases hpi : b.2[cnt]? <;> simp [hbi, hpi]
        simp only [hguard, ↓reduceIte, hzero, hpair]
      · have hgf : (qry.userIdx < users x.secParam &&
            F.isElem (x.groupParameters, qry.leftMsg) &&
            F.isElem (x.groupParameters, qry.rightMsg)) = false :=
          Bool.eq_false_iff.mpr hguard
        simp only [hgf, Bool.false_eq_true, ↓reduceIte]
  · simp [hcnt]

private theorem computableInPolyTime_rawAdaptiveValid (F : DecodablePrimeOrderGroupFamily)
    {users : ℕ → ℕ} (husers : ComputableInPolyTime users encUnary encUnary) :
    ComputableInPolyTime
      (fun call : RawDDHArgs F.toPrimeOrderGroupFamily × (Unit × List Bool) × ℕ =>
        let oq := decodeQueryWord call.2.1.2
        let qry := oq.getD ⟨0, [], []⟩
        oq.isSome && decide (qry.userIdx < users call.1.1) &&
          F.isElem (call.1.2.1, qry.leftMsg) && F.isElem (call.1.2.1, qry.rightMsg))
      (encProd (encRawDDHArgs F.toPrimeOrderGroupFamily)
        (encProd (encProd encUnit encBits) encUnary))
      encBool := by
  let encCall := encProd (encRawDDHArgs F.toPrimeOrderGroupFamily)
    (encProd (encProd encUnit encBits) encUnary)
  have hn : ComputableInPolyTime (fun p : _ => p.1.1) encCall encUnary := by fun_prop
  have hd : ComputableInPolyTime (fun p : _ => p.1.2.1) encCall F.encDesc := by fun_prop
  have hreq : ComputableInPolyTime (fun p : _ => p.2.1.2) encCall encBits := by fun_prop
  have hoq : ComputableInPolyTime (fun p => decodeQueryWord p.2.1.2) encCall
      (encSilentOption encMultiUserChallengeQuery) :=
    computableInPolyTime_decodeQueryWord.comp hreq
  have hqry : ComputableInPolyTime (fun p => (decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩)
      encCall encMultiUserChallengeQuery :=
    ComputableInPolyTime.optionGetDWithInput hoq
      (ComputableInPolyTime.const (⟨0, [], []⟩ : MultiUserChallengeQuery))
  have hu_bin : ComputableInPolyTime (fun p => users p.1.1) encCall encNat :=
    ComputableInPolyTime.unary_to_binary.comp (husers.comp hn)
  have hlt := ComputableInPolyTime.binary_lt'
    (by fun_prop : ComputableInPolyTime
      (fun p => ((decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩).userIdx) encCall encNat) hu_bin
  have his := ComputableInPolyTime.optionIsSome hoq
  have he1 : ComputableInPolyTime
      (fun p => F.isElem (p.1.2.1, ((decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩).leftMsg))
      encCall encBool := F.computableInPolyTime_isElem.comp (by fun_prop)
  have he2 : ComputableInPolyTime
      (fun p => F.isElem (p.1.2.1, ((decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩).rightMsg))
      encCall encBool := F.computableInPolyTime_isElem.comp (by fun_prop)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp ((ComputableInPolyTime.bool_and.comp
      (his.prod hlt)).prod he1)).prod he2)

private theorem computableInPolyTime_rawAdaptiveReply (F : DecodablePrimeOrderGroupFamily)
    (bit : Bool) :
    ComputableInPolyTime
      (fun call : RawDDHArgs F.toPrimeOrderGroupFamily × (Unit × List Bool) × ℕ =>
        let qry := (decodeQueryWord call.2.1.2).getD ⟨0, [], []⟩
        let zeroWord := F.smul (call.1.2.1, 0, F.encode call.1.2.1 (F.generator call.1.2.1))
        let block := (call.1.2.2[qry.userIdx]?).getD (zeroWord, [])
        let pair := (block.2[call.2.2]?).getD (zeroWord, zeroWord)
        let msg := if bit then qry.rightMsg else qry.leftMsg
        encProd encBits encBits (pair.1, F.add (call.1.2.1, pair.2, msg)))
      (encProd (encRawDDHArgs F.toPrimeOrderGroupFamily)
        (encProd (encProd encUnit encBits) encUnary))
      encBits := by
  let encCall := encProd (encRawDDHArgs F.toPrimeOrderGroupFamily)
    (encProd (encProd encUnit encBits) encUnary)
  have hd : ComputableInPolyTime (fun p : _ => p.1.2.1) encCall F.encDesc := by fun_prop
  have hraw : ComputableInPolyTime (fun p : _ => p.1.2.2) encCall
      (encList (encProd encBits (encList (encProd encBits encBits)))) := by fun_prop
  have hcnt : ComputableInPolyTime (fun p : _ => p.2.2) encCall encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hqry : ComputableInPolyTime
      (fun p : _ => (decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩)
      encCall encMultiUserChallengeQuery :=
    ComputableInPolyTime.optionGetDWithInput
      (computableInPolyTime_decodeQueryWord.comp (by fun_prop))
      (ComputableInPolyTime.const (⟨0, [], []⟩ : MultiUserChallengeQuery))
  have hzero : ComputableInPolyTime
      (fun p : _ => F.smul (p.1.2.1, 0, F.encode p.1.2.1 (F.generator p.1.2.1)))
      encCall encBits := by fun_prop
  have hblock : ComputableInPolyTime
      (fun p : _ => (p.1.2.2[(decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩ |>.userIdx]?).getD
        (F.smul (p.1.2.1, 0, F.encode p.1.2.1 (F.generator p.1.2.1)), []))
      encCall (encProd encBits (encList (encProd encBits encBits))) :=
    ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.listGetElem?_binary_with hraw (by fun_prop))
      (hzero.prod (ComputableInPolyTime.const []))
  have hpair : ComputableInPolyTime
      (fun p : _ =>
        (((p.1.2.2[(decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩ |>.userIdx]?).getD
          (F.smul (p.1.2.1, 0, F.encode p.1.2.1 (F.generator p.1.2.1)), [])).2[p.2.2]?).getD
          (F.smul (p.1.2.1, 0, F.encode p.1.2.1 (F.generator p.1.2.1)),
            F.smul (p.1.2.1, 0, F.encode p.1.2.1 (F.generator p.1.2.1))))
      encCall (encProd encBits encBits) :=
    ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.listGetElem?_binary_with
        ((ComputableInPolyTime.snd _ _).comp hblock) hcnt)
      (hzero.prod hzero)
  have hmsg : ComputableInPolyTime
      (fun p : _ => if bit then ((decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩).rightMsg else
        ((decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩).leftMsg)
      encCall encBits := by
    cases bit <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> fun_prop
  have hadd : ComputableInPolyTime
      (fun p : _ => F.add (p.1.2.1,
        ((((p.1.2.2[(decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩ |>.userIdx]?).getD
          (F.smul (p.1.2.1, 0, F.encode p.1.2.1 (F.generator p.1.2.1)), [])).2[p.2.2]?).getD
          (F.smul (p.1.2.1, 0, F.encode p.1.2.1 (F.generator p.1.2.1)),
            F.smul (p.1.2.1, 0, F.encode p.1.2.1 (F.generator p.1.2.1)))).2,
        if bit then ((decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩).rightMsg else
          ((decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩).leftMsg))
      encCall encBits :=
    F.computableInPolyTime_add.comp
      (hd.prod (((ComputableInPolyTime.snd _ _).comp hpair).prod hmsg))
  exact ComputableInPolyTime.encoding_comp
    (((ComputableInPolyTime.fst _ _).comp hpair).prod hadd)

private theorem computableInPolyTime_adaptiveMultiDDHOracle (F : DecodablePrimeOrderGroupFamily)
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) (bit : Bool) :
    ComputableInPolyTime
      (fun call : F.MultiDDHInput × (Unit × List Bool) × ℕ =>
        rawAdaptiveMultiDDHOracle F users challenges bit
          (multiDDHToRaw F.toPrimeOrderGroupFamily call.1, call.2.1, call.2.2))
      (encHandlerCall F.encMultiDDHInput encUnit encUnary)
      (encProd encBits encUnary) := by
  let encRaw := encProd (encRawDDHArgs F.toPrimeOrderGroupFamily)
    (encProd (encProd encUnit encBits) encUnary)
  have hprep : ComputableInPolyTime
      (fun call : F.MultiDDHInput × (Unit × List Bool) × ℕ =>
        (multiDDHToRaw F.toPrimeOrderGroupFamily call.1, call.2.1, call.2.2))
      (encHandlerCall F.encMultiDDHInput encUnit encUnary) encRaw :=
    ((computableInPolyTime_multiDDHToRaw F.toPrimeOrderGroupFamily).comp
      (ComputableInPolyTime.fst F.encMultiDDHInput
        (encProd (encProd encUnit encBits) encUnary))).prod
      (ComputableInPolyTime.snd F.encMultiDDHInput
        (encProd (encProd encUnit encBits) encUnary))
  have hcnt_lt : ComputableInPolyTime
      (fun p : RawDDHArgs F.toPrimeOrderGroupFamily × (Unit × List Bool) × ℕ =>
        decide (p.2.2 < challenges p.1.1))
      encRaw encBool :=
    ComputableInPolyTime.unary_lt' (by fun_prop) (hchallenges.comp (by fun_prop))
  have hval := computableInPolyTime_rawAdaptiveValid F husers
  have hrep := computableInPolyTime_rawAdaptiveReply F bit
  have hcnt_raw : ComputableInPolyTime
      (fun p : RawDDHArgs F.toPrimeOrderGroupFamily × (Unit × List Bool) × ℕ => p.2.2)
      encRaw encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd
      (encRawDDHArgs F.toPrimeOrderGroupFamily) (encProd (encProd encUnit encBits) encUnary))
  have hsucc : ComputableInPolyTime
      (fun p : RawDDHArgs F.toPrimeOrderGroupFamily × (Unit × List Bool) × ℕ => p.2.2 + 1)
      encRaw encUnary :=
    ComputableInPolyTime.unary_add.comp
      (hcnt_raw.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
  have hbranch := hval.ite' (hrep.prod hsucc)
    ((ComputableInPolyTime.const []).prod hsucc)
  have hfull := hcnt_lt.ite' hbranch ((ComputableInPolyTime.const []).prod hcnt_raw)
  have hraw_full : ComputableInPolyTime
      (rawAdaptiveMultiDDHOracle F users challenges bit)
      encRaw (encProd encBits encUnary) := by
    refine hfull.of_enc_eq fun p => congrArg (encProd encBits encUnary) ?_
    cases p with
    | mk rd rest =>
      cases rd with | mk n drb => cases drb with | mk d rb =>
      cases rest with | mk req cnt => cases req with | mk u rw =>
      by_cases hc : cnt < challenges n
      · by_cases hg : ((decodeQueryWord rw).isSome &&
            decide (((decodeQueryWord rw).getD ⟨0, [], []⟩).userIdx < users n) &&
            F.isElem (d, ((decodeQueryWord rw).getD ⟨0, [], []⟩).leftMsg) &&
            F.isElem (d, ((decodeQueryWord rw).getD ⟨0, [], []⟩).rightMsg)) = true
        · simp [rawAdaptiveMultiDDHOracle, hc, hg]
        · have hgf : ((decodeQueryWord rw).isSome &&
              decide (((decodeQueryWord rw).getD ⟨0, [], []⟩).userIdx < users n) &&
              F.isElem (d, ((decodeQueryWord rw).getD ⟨0, [], []⟩).leftMsg) &&
              F.isElem (d, ((decodeQueryWord rw).getD ⟨0, [], []⟩).rightMsg)) = false :=
            Bool.eq_false_iff.mpr hg
          simp [rawAdaptiveMultiDDHOracle, hc, hgf]
      · simp [rawAdaptiveMultiDDHOracle, hc]
  exact hraw_full.comp hprep

private theorem adaptiveMultiDDHOracle_preserve (F : DecodablePrimeOrderGroupFamily)
    (users challenges : ℕ → ℕ) (bit : Bool) (c k : ℕ)
    (hlen : ∀ d : F.Desc, ∀ y : F.Carrier d,
      (F.encode d y).length ≤ c * ((F.encDesc d).length + 1) ^ k)
    (x : F.MultiDDHInput) (req : Unit × List Bool) (cnt : ℕ)
    (hinv : cnt ≤ challenges x.secParam) :
    ∀ result ∈ (ProbComp.eval
        (F.adaptiveMultiDDHOracle users challenges bit x req cnt)).support,
      result.2 ≤ challenges x.secParam ∧
        result.1.length ≤ 3 * (c * ((F.encDesc x.groupParameters).length + 1) ^ k) + 2 ∧
        (encUnary result.2).length ≤
          (encUnary cnt).length +
            (3 * (c * ((F.encDesc x.groupParameters).length + 1) ^ k) + 2) := by
  intro result hres
  unfold adaptiveMultiDDHOracle at hres
  dsimp only at hres
  by_cases hcnt : cnt < challenges x.secParam
  · cases hdec : decodeQueryWord req.2 with
    | none =>
      simp only [hcnt, ite_true, hdec, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
      subst hres
      exact ⟨hcnt, Nat.zero_le _, by simp only [encUnary_apply, List.length_replicate]; omega⟩
    | some qry =>
      by_cases hguard : (qry.userIdx < users x.secParam &&
          F.isElem (x.groupParameters, qry.leftMsg) &&
          F.isElem (x.groupParameters, qry.rightMsg)) = true
      · simp only [hcnt, ite_true, hdec, hguard, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hres
        subst hres
        refine ⟨hcnt, ?_, by simp only [encUnary_apply, List.length_replicate]; omega⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
        have hm : F.isElem (x.groupParameters, if bit then qry.rightMsg else qry.leftMsg) =
            true := by cases bit <;> simp [hguard]
        obtain ⟨m, hm_eq⟩ := elemGuard_eq_encode F x.groupParameters _ hm
        set pair := (x.blocks.getD qry.userIdx (0, [])).2.getD cnt (0, 0)
        have h1 := hlen x.groupParameters pair.1
        have h2 : (F.add (x.groupParameters, F.encode x.groupParameters pair.2,
            if bit then qry.rightMsg else qry.leftMsg)).length ≤
            c * ((F.encDesc x.groupParameters).length + 1) ^ k := by
          rw [hm_eq, F.add_encode]
          exact hlen x.groupParameters (pair.2 + m • F.generator x.groupParameters)
        simp only [encProd_apply, List.length_append, length_delimit, encBits_apply]
        omega
      · have hgf : (qry.userIdx < users x.secParam && F.isElem (x.groupParameters, qry.leftMsg) &&
            F.isElem (x.groupParameters, qry.rightMsg)) = false := Bool.eq_false_iff.mpr hguard
        simp only [hcnt, ite_true, hdec, hgf, Bool.false_eq_true, ite_false, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hres
        subst hres
        exact ⟨hcnt, Nat.zero_le _, by simp only [encUnary_apply, List.length_replicate]; omega⟩
  · simp only [hcnt, ite_false, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres
    exact ⟨hinv, Nat.zero_le _, by simp only [encUnary_apply, List.length_replicate]; omega⟩

/-- Concrete polynomial-time multi-DDH reduction efficiency witness for `adaptiveToMultiDDH`. -/
theorem isPPT_adaptiveToMultiDDH {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary)
    {A : ℕ → List Bool → WordOracleComp Unit Bool} (hA : IsOraclePPT encBool A) (bit : Bool) :
    (F.adaptiveToMultiDDH users challenges A bit).IsPPT := by
  obtain ⟨c, k, hlen⟩ := F.exists_length_encode_le
  let resources : F.MultiDDHInput → List Bool → ℕ :=
    fun x _ => 3 * (c * ((F.encDesc x.groupParameters).length + 1) ^ k) + 2
  have hprepare : ComputableInPolyTime
      (fun x : F.MultiDDHInput =>
        (x.secParam, encMultiUserPKInput F.toPrimeOrderGroupFamily (batchPKInput F x)))
      F.encMultiDDHInput (encProd encUnary encBits) := by
    have hp1 : ComputableInPolyTime (fun x : F.MultiDDHInput => x.secParam)
        F.encMultiDDHInput encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        (computableInPolyTime_multiDDHToRaw F.toPrimeOrderGroupFamily)
    have hp2 : ComputableInPolyTime
        (fun x : F.MultiDDHInput =>
          encMultiUserPKInput F.toPrimeOrderGroupFamily (batchPKInput F x))
        F.encMultiDDHInput encBits :=
      (ComputableInPolyTime.of_eq (encIn := encMultiUserPKInput F.toPrimeOrderGroupFamily)
        (encOut := encBits) fun _ => rfl).comp (computableInPolyTime_batchPKInput F)
    exact hp1.prod hp2
  have horacle : IsPPTOn (encHandlerCall F.encMultiDDHInput encUnit encUnary)
      (encProd encBits encUnary)
      (fun call => F.adaptiveMultiDDHOracle users challenges bit call.1 call.2.1 call.2.2) :=
    (computableInPolyTime_adaptiveMultiDDHOracle F husers hchallenges bit).isPPTOn.congr
      fun call => by rw [adaptiveMultiDDHOracle_eq_raw]
  have hinitial : ComputableInPolyTime (fun _ : F.MultiDDHInput => 0)
      F.encMultiDDHInput encUnary := ComputableInPolyTime.const 0
  have hresources : ComputableInPolyTime
      (fun pair : F.MultiDDHInput × List Bool => resources pair.1 pair.2)
      (encProd F.encMultiDDHInput encBits) encUnary := by
    open Turing.MultiTapeTM.ComputableInPolyTime in
    have hdLen : ComputableInPolyTime
        (fun pair : F.MultiDDHInput × List Bool => (F.encDesc pair.1.groupParameters).length)
        (encProd F.encMultiDDHInput encBits) encUnary :=
      (encoding_length F.encDesc).comp ((fst _ _).comp ((snd _ _).comp
        ((computableInPolyTime_multiDDHToRaw F.toPrimeOrderGroupFamily).comp (fst _ _))))
    exact unary_add' (unary_mul' (const 3) (unary_mul' (const c)
      ((unary_pow k).comp (unary_add' hdLen (const 1))))) (const 2)
  have hrun := hA.isPPTOn_runState hprepare horacle hinitial
    (fun x cnt => cnt ≤ challenges x.secParam) (fun _ => Nat.zero_le _) hresources
    (adaptiveMultiDDHOracle_preserve F users challenges bit c k hlen)
  refine (MultiDDHDistinguisher.isPPT_iff _).mpr
    ((hrun.map (ComputableInPolyTime.fst encBool encUnary)).congr fun x => ?_)
  simp [adaptiveToMultiDDH, batchPKInput, ProbComp.eval_map]

private theorem ofFn_getD_lt {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) {i : ℕ}
    (hi : i < n) : (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem runWith_adaptiveMultiDDH_blocks_congr (users challenges : ℕ → ℕ) (bit : Bool)
    (n : ℕ) (d : F.Desc)
    (bl1 bl2 : List (F.Carrier d × List (F.Carrier d × F.Carrier d)))
    (cnt : ℕ)
    (hagree : ∀ i s, cnt ≤ s → (bl1.getD i (0, [])).2.getD s (0, 0) =
      (bl2.getD i (0, [])).2.getD s (0, 0))
    (p : WordOracleComp Unit Bool) :
    ∀ s, cnt ≤ s →
      (ProbOracleComp.runWith (fun req st =>
        ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, bl1⟩ req st)) p s) =
      (ProbOracleComp.runWith (fun req st =>
        ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, bl2⟩ req st)) p s) := by
  induction p using ProbOracleComp.induction with
  | pure a =>
    intro s _; simp [ProbOracleComp.runWith_pure]
  | sample_bind m cont ih =>
    intro s hs
    simp only [ProbOracleComp.runWith_sample_bind]
    congr 1; funext a; exact ih a s hs
  | query_bind q cont ih =>
    intro s hs
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    by_cases hlt : s < challenges n
    · cases hdec : decodeQueryWord q.2 with
      | none =>
        have h1 : ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, bl1⟩ q s) =
            PMF.pure ([], s + 1) := by simp [adaptiveMultiDDHOracle, hlt, hdec]
        have h2 : ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, bl2⟩ q s) =
            PMF.pure ([], s + 1) := by simp [adaptiveMultiDDHOracle, hlt, hdec]
        rw [h1, h2, PMF.pure_bind, PMF.pure_bind]
        exact ih [] (s + 1) (by omega)
      | some qry =>
        by_cases hguard : (qry.userIdx < users n && F.isElem (d, qry.leftMsg) &&
            F.isElem (d, qry.rightMsg)) = true
        · have h1 : ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, bl1⟩ q s) =
              PMF.pure (encProd encBits encBits
                (F.encode d ((bl1.getD qry.userIdx (0, [])).2.getD s (0, 0)).1,
                  F.add (d, F.encode d ((bl1.getD qry.userIdx (0, [])).2.getD s (0, 0)).2,
                    if bit then qry.rightMsg else qry.leftMsg)), s + 1) := by
            simp [adaptiveMultiDDHOracle, hlt, hdec, hguard]
          have h2 : ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, bl2⟩ q s) =
              PMF.pure (encProd encBits encBits
                (F.encode d ((bl2.getD qry.userIdx (0, [])).2.getD s (0, 0)).1,
                  F.add (d, F.encode d ((bl2.getD qry.userIdx (0, [])).2.getD s (0, 0)).2,
                    if bit then qry.rightMsg else qry.leftMsg)), s + 1) := by
            simp [adaptiveMultiDDHOracle, hlt, hdec, hguard]
          rw [h1, h2, PMF.pure_bind, PMF.pure_bind, hagree qry.userIdx s hs]
          exact ih _ (s + 1) (by omega)
        · have hgf : (qry.userIdx < users n && F.isElem (d, qry.leftMsg) &&
              F.isElem (d, qry.rightMsg)) = false := Bool.eq_false_iff.mpr hguard
          have h1 : ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, bl1⟩ q s) =
              PMF.pure ([], s + 1) := by simp [adaptiveMultiDDHOracle, hlt, hdec, hgf]
          have h2 : ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, bl2⟩ q s) =
              PMF.pure ([], s + 1) := by simp [adaptiveMultiDDHOracle, hlt, hdec, hgf]
          rw [h1, h2, PMF.pure_bind, PMF.pure_bind]
          exact ih [] (s + 1) (by omega)
    · have h1 : ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, bl1⟩ q s) =
          PMF.pure ([], s) := by simp [adaptiveMultiDDHOracle, hlt]
      have h2 : ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, bl2⟩ q s) =
          PMF.pure ([], s) := by simp [adaptiveMultiDDHOracle, hlt]
      rw [h1, h2, PMF.pure_bind, PMF.pure_bind]
      exact ih [] s hs

private noncomputable def realDDHBlocks (F : PrimeOrderGroupFamily) (u q : ℕ) (d : F.Desc)
    (α : Fin u → ZMod (F.order d)) (β : Fin u × Fin q → ZMod (F.order d)) :
    List (F.Carrier d × List (F.Carrier d × F.Carrier d)) :=
  List.ofFn fun i : Fin u =>
    (α i • F.generator d, List.ofFn fun j : Fin q =>
      (β (i, j) • F.generator d, (α i * β (i, j)) • F.generator d))

private noncomputable def randDDHBlocks (F : PrimeOrderGroupFamily) (u q : ℕ) (d : F.Desc)
    (α : Fin u → ZMod (F.order d)) (β γ : Fin u × Fin q → ZMod (F.order d)) :
    List (F.Carrier d × List (F.Carrier d × F.Carrier d)) :=
  List.ofFn fun i : Fin u =>
    (α i • F.generator d, List.ofFn fun j : Fin q =>
      (β (i, j) • F.generator d, γ (i, j) • F.generator d))

private theorem ofFn_blocks_agree_update_lt (F : PrimeOrderGroupFamily) (u q : ℕ) (d : F.Desc)
    (α : Fin u → ZMod (F.order d)) (f₁ f₂ : Fin u × Fin q → ZMod (F.order d))
    (g₁ g₂ : Fin u → Fin q → ZMod (F.order d) → F.Carrier d × F.Carrier d)
    (idx₀ : Fin u × Fin q)
    (hagree_fn : ∀ i j, j ≠ idx₀.2 → g₁ i j (f₁ (i, j)) = g₂ i j (f₂ (i, j))) :
    ∀ i s, idx₀.2.val + 1 ≤ s →
      ((List.ofFn fun a : Fin u =>
          (α a • F.generator d, List.ofFn fun j : Fin q => g₁ a j (f₁ (a, j)))).getD
        i (0, [])).2.getD s (0, 0) =
      ((List.ofFn fun a : Fin u =>
          (α a • F.generator d, List.ofFn fun j : Fin q => g₂ a j (f₂ (a, j)))).getD
        i (0, [])).2.getD s (0, 0) := by
  intro i s hs
  by_cases hi : i < u
  · by_cases hs' : s < q
    · rw [ofFn_getD_lt _ _ hi, ofFn_getD_lt _ _ hs',
        ofFn_getD_lt _ _ hi, ofFn_getD_lt _ _ hs']
      have hne : (⟨s, hs'⟩ : Fin q) ≠ idx₀.2 := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      exact hagree_fn ⟨i, hi⟩ ⟨s, hs'⟩ hne
    · rw [ofFn_getD_lt _ _ hi, ofFn_getD_lt _ _ hi]
      simp [List.getD_eq_getElem?_getD, Nat.le_of_not_lt hs']
  · simp [List.getD_eq_getElem?_getD, Nat.le_of_not_lt hi]

private theorem runWith_adaptiveMultiDDH_real_valid_step (users challenges : ℕ → ℕ)
    (bit : Bool) (n : ℕ) (d : F.Desc) (α : Fin (users n) → ZMod (F.order d))
    (q : Unit × List Bool) (qry : MultiUserChallengeQuery)
    (cont : List Bool → WordOracleComp Unit Bool) (cnt : ℕ)
    (hcnt : cnt < challenges n) (hdec : decodeQueryWord q.2 = some qry)
    (hguard : (qry.userIdx < users n && F.isElem (d, qry.leftMsg) &&
      F.isElem (d, qry.rightMsg)) = true)
    (ih : ∀ a cnt',
      ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
        fun β =>
          (ProbOracleComp.runWith (fun req st =>
            ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
              ⟨n, d, realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β⟩
              req st)) (cont a) cnt').map Prod.fst) =
      (ProbOracleComp.runWith (F.adaptiveElGamalOracle (users n) (challenges n) d
        (List.ofFn fun i => α i • F.generator d) bit) (cont a) cnt').map Prod.fst) :
    ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
      fun β =>
        (ProbOracleComp.runWith (fun req st =>
          ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
            ⟨n, d, realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β⟩
            req st)) (ProbOracleComp.query q >>= cont) cnt).map Prod.fst) =
    (ProbOracleComp.runWith (F.adaptiveElGamalOracle (users n) (challenges n) d
      (List.ofFn fun i => α i • F.generator d) bit)
      (ProbOracleComp.query q >>= cont) cnt).map Prod.fst := by
  have hu : qry.userIdx < users n := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard; exact hguard.1.1
  let idx₀ : Fin (users n) × Fin (challenges n) := (⟨qry.userIdx, hu⟩, ⟨cnt, hcnt⟩)
  let reply : ZMod (F.order d) → List Bool := fun b =>
    let pk := (List.ofFn fun i => α i • F.generator d).getD qry.userIdx 0
    let msg := if bit then qry.rightMsg else qry.leftMsg
    encProd encBits encBits
      (F.encode d (b • F.generator d), F.add (d, F.encode d (b • pk), msg))
  have hstep : ∀ β : Fin (users n) × Fin (challenges n) → ZMod (F.order d),
      ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
        ⟨n, d, realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β⟩
        q cnt) = PMF.pure (reply (β idx₀), cnt + 1) := fun β => by
    simp only [adaptiveMultiDDHOracle, hcnt, ite_true, hdec, hguard, ProbComp.eval_pure]
    have hget : ((realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β).getD
        qry.userIdx (0, [])).2.getD cnt (0, 0) =
        (β idx₀ • F.generator d, (α idx₀.1 * β idx₀) • F.generator d) := by
      unfold realDDHBlocks; rw [ofFn_getD_lt _ _ hu]; exact ofFn_getD_lt _ _ hcnt
    simp only [hget, reply, ofFn_getD_lt _ _ hu]
    congr 3; rw [mul_comm, mul_smul]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep, PMF.map_bind,
    PMF.pure_bind]
  have hrhs_step :
      F.adaptiveElGamalOracle (users n) (challenges n) d
        (List.ofFn fun i => α i • F.generator d) bit q cnt =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b => PMF.pure (reply b, cnt + 1) := by
    simp only [adaptiveElGamalOracle, adaptiveElGamalReply, hcnt, ite_true, hdec, hguard,
      PMF.map_bind, PMF.pure_map]
    rfl
  rw [hrhs_step, PMF.bind_bind]
  simp only [PMF.pure_bind]
  have heq_rhs :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        (ProbOracleComp.runWith (F.adaptiveElGamalOracle (users n) (challenges n) d
          (List.ofFn fun i => α i • F.generator d) bit)
          (cont (reply b)) (cnt + 1)).map Prod.fst) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
          fun β =>
            (ProbOracleComp.runWith (fun req st =>
              ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
                ⟨n, d, realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β⟩
                req st)) (cont (reply b)) (cnt + 1)).map Prod.fst := by
    congr 1; funext b; exact (ih (reply b) (cnt + 1)).symm
  rw [heq_rhs, PMF.bind_comm, ← PMF.uniformOfFintype_bind_bind_adaptiveUpdate
    (fun _ => idx₀) (fun _ _ => rfl)]
  congr 1; funext β; congr 1; funext b
  simp only [Function.update_self]
  congr 1
  unfold realDDHBlocks
  exact runWith_adaptiveMultiDDH_blocks_congr users challenges bit n d _ _ (cnt + 1)
    (ofFn_blocks_agree_update_lt F.toPrimeOrderGroupFamily (users n) (challenges n) d α
      (Function.update β idx₀ b) β
      (fun a j v => (v • F.generator d, (α a * v) • F.generator d))
      (fun a j v => (v • F.generator d, (α a * v) • F.generator d))
      idx₀ fun i j hj => by
        have hne : (i, j) ≠ idx₀ := fun h => hj (congrArg Prod.snd h)
        rw [Function.update_of_ne hne])
    (cont (reply b)) (cnt + 1) le_rfl

private theorem runWith_adaptiveMultiDDH_real_invalid_step (users challenges : ℕ → ℕ)
    (bit : Bool) (n : ℕ) (d : F.Desc) (α : Fin (users n) → ZMod (F.order d))
    (q : Unit × List Bool) (cont : List Bool → WordOracleComp Unit Bool) (cnt step : ℕ)
    (hor : F.adaptiveElGamalOracle (users n) (challenges n) d
      (List.ofFn fun i => α i • F.generator d) bit q cnt = PMF.pure ([], step))
    (hddh : ∀ β : Fin (users n) × Fin (challenges n) → ZMod (F.order d),
      ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
        ⟨n, d, realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β⟩
        q cnt) = PMF.pure ([], step))
    (ih : ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
      fun β => (ProbOracleComp.runWith (fun req st =>
        ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
          ⟨n, d, realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β⟩
          req st)) (cont []) step).map Prod.fst) =
      (ProbOracleComp.runWith (F.adaptiveElGamalOracle (users n) (challenges n) d
        (List.ofFn fun i => α i • F.generator d) bit) (cont []) step).map Prod.fst) :
    ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
      fun β => (ProbOracleComp.runWith (fun req st =>
        ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
          ⟨n, d, realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β⟩
          req st)) (ProbOracleComp.query q >>= cont) cnt).map Prod.fst) =
      (ProbOracleComp.runWith (F.adaptiveElGamalOracle (users n) (challenges n) d
        (List.ofFn fun i => α i • F.generator d) bit)
        (ProbOracleComp.query q >>= cont) cnt).map Prod.fst := by
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    hddh, hor, PMF.pure_bind]
  exact ih

private theorem runWith_adaptiveMultiDDH_real_eq (users challenges : ℕ → ℕ) (bit : Bool)
    (n : ℕ) (d : F.Desc) (α : Fin (users n) → ZMod (F.order d))
    (p : WordOracleComp Unit Bool) :
    ∀ cnt,
      ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
        fun β =>
          (ProbOracleComp.runWith (fun req st =>
            ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
              ⟨n, d, realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β⟩
              req st)) p cnt).map Prod.fst) =
      (ProbOracleComp.runWith
        (F.adaptiveElGamalOracle (users n) (challenges n) d
          (List.ofFn fun i => α i • F.generator d) bit) p cnt).map Prod.fst := by
  induction p using ProbOracleComp.induction with
  | pure a =>
    intro cnt; simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.bind_const]
  | sample_bind m cont ih =>
    intro cnt
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    rw [PMF.bind_comm (PMF.uniformOfFintype _)]
    congr 1; funext a; exact ih a cnt
  | query_bind q cont ih =>
    intro cnt
    by_cases hcnt : cnt < challenges n
    · cases hdec : decodeQueryWord q.2 with
      | none =>
        exact runWith_adaptiveMultiDDH_real_invalid_step users challenges bit n d α q cont cnt
          (cnt + 1) (by simp [adaptiveElGamalOracle, adaptiveElGamalReply, hcnt, hdec])
          (fun _ => by simp [adaptiveMultiDDHOracle, hcnt, hdec]) (ih [] (cnt + 1))
      | some qry =>
        by_cases hguard :
            (qry.userIdx < users n && F.isElem (d, qry.leftMsg) && F.isElem (d, qry.rightMsg))
              = true
        · exact runWith_adaptiveMultiDDH_real_valid_step users challenges bit n d α q qry cont cnt
            hcnt hdec hguard ih
        · have hgf : (qry.userIdx < users n && F.isElem (d, qry.leftMsg) &&
              F.isElem (d, qry.rightMsg)) = false := Bool.eq_false_iff.mpr hguard
          exact runWith_adaptiveMultiDDH_real_invalid_step users challenges bit n d α q cont cnt
            (cnt + 1) (by simp [adaptiveElGamalOracle, adaptiveElGamalReply, hcnt, hdec, hgf])
            (fun _ => by simp [adaptiveMultiDDHOracle, hcnt, hdec, hgf]) (ih [] (cnt + 1))
    · exact runWith_adaptiveMultiDDH_real_invalid_step users challenges bit n d α q cont cnt cnt
        (by simp [adaptiveElGamalOracle, hcnt])
        (fun _ => by simp [adaptiveMultiDDHOracle, hcnt]) (ih [] cnt)

/-- Exact distributional identity between `multiDDHRealGame` on `adaptiveToMultiDDH` and
`multiUserAdaptiveGame`. -/
theorem multiDDHRealGame_adaptiveToMultiDDH (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → WordOracleComp Unit Bool)
    (bit : Bool) (n : ℕ) :
    F.toPrimeOrderGroupFamily.multiDDHRealGame setup users challenges
      (F.adaptiveToMultiDDH users challenges A bit) n =
    F.multiUserAdaptiveGame setup users challenges A bit n := by
  unfold multiDDHRealGame adaptiveToMultiDDH multiUserAdaptiveGame
  simp only [PMF.monad_bind_eq_bind]
  congr 1; funext d
  rw [iid_multiDDHRealBlockLaw_eq]
  simp only [PMF.bind_map, PMF.bind_bind]
  congr 1; funext α
  have hpks : ∀ β : Fin (users n) × Fin (challenges n) → ZMod (F.order d),
      List.map Prod.fst
        (realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β) =
      List.ofFn fun i => α i • F.generator d := fun _ => by
    simp [realDDHBlocks, Function.comp_def]
  simp only [show ∀ β, List.ofFn (fun i : Fin (users n) =>
      (α i • F.generator d, List.ofFn fun j : Fin (challenges n) =>
        (β (i, j) • F.generator d, (α i * β (i, j)) • F.generator d))) =
      realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β from fun _ => rfl,
    hpks, ProbComp.eval_bind, ProbComp.eval_pure, ← PMF.bind_pure_comp,
    ProbOracleComp.eval_runState, Function.comp_def]
  exact runWith_adaptiveMultiDDH_real_eq users challenges bit n d α _ 0

private theorem uniform_add_encode_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (m : List Bool) (hm : F.isElem (d, m) = true) {α : Type*}
    (g : List Bool → PMF α) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
      g (F.add (d, F.encode d (c • F.generator d), m))) =
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
      g (F.encode d (c • F.generator d))) := by
  obtain ⟨x, rfl⟩ := elemGuard_eq_encode F d m hm
  have heq : (fun c : ZMod (F.order d) =>
      g (F.add (d, F.encode d (c • F.generator d), F.encode d (x • F.generator d)))) =
      fun c => g (F.encode d ((c + x) • F.generator d)) := by
    funext c; rw [F.add_encode, ← add_smul]
  rw [heq]
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.addRight x), PMF.bind_map]
  rfl

private noncomputable def adaptiveRandomElGamalOracle (F : DecodablePrimeOrderGroupFamily)
    (u q : ℕ) (d : F.Desc) (req : Unit × List Bool) (cnt : ℕ) : PMF (List Bool × ℕ) :=
  if cnt < q then
    match decodeQueryWord req.2 with
    | some qry =>
      if qry.userIdx < u && F.isElem (d, qry.leftMsg) && F.isElem (d, qry.rightMsg) then
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
            PMF.pure (encProd encBits encBits
              (F.encode d (b • F.generator d), F.encode d (c • F.generator d)), cnt + 1)
      else
        PMF.pure ([], cnt + 1)
    | none => PMF.pure ([], cnt + 1)
  else
    PMF.pure ([], cnt)

private theorem uniform_pi_double_swap {ι κ ε : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] (idx : ι)
    (H : κ → κ → (ι → κ) → (ι → κ) → PMF ε)
    (hcongr₁ : ∀ b c β γ v, H b c (Function.update β idx v) γ = H b c β γ)
    (hcongr₂ : ∀ b c β γ v, H b c β (Function.update γ idx v) = H b c β γ) :
    ((PMF.uniformOfFintype (ι → κ)).bind fun β =>
      (PMF.uniformOfFintype κ).bind fun b =>
        (PMF.uniformOfFintype (ι → κ)).bind fun γ =>
          (PMF.uniformOfFintype κ).bind fun c => H b c β γ) =
    (PMF.uniformOfFintype (ι → κ)).bind fun β =>
      (PMF.uniformOfFintype (ι → κ)).bind fun γ => H (β idx) (γ idx) β γ := by
  have h1 : ∀ β b,
      ((PMF.uniformOfFintype (ι → κ)).bind fun γ =>
        (PMF.uniformOfFintype κ).bind fun c => H b c β γ) =
      (PMF.uniformOfFintype (ι → κ)).bind fun γ => H b (γ idx) β γ := fun β b => by
    rw [← PMF.uniformOfFintype_bind_bind_adaptiveUpdate (fun _ => idx) (fun _ _ => rfl)
      (fun γ => H b (γ idx) β γ)]
    congr 1; funext γ; congr 1; funext c
    simp only [Function.update_self, hcongr₂]
  simp only [h1]
  rw [← PMF.uniformOfFintype_bind_bind_adaptiveUpdate (fun _ => idx) (fun _ _ => rfl)
    (fun β => (PMF.uniformOfFintype (ι → κ)).bind fun γ => H (β idx) (γ idx) β γ)]
  congr 1; funext β; congr 1; funext b; congr 1; funext γ
  simp only [Function.update_self, hcongr₁]

private theorem runWith_adaptiveMultiDDH_random_swap_prep (users challenges : ℕ → ℕ)
    (bit : Bool) (n : ℕ) (d : F.Desc) (α : Fin (users n) → ZMod (F.order d))
    (msg : List Bool) (hm : F.isElem (d, msg) = true)
    (cont : List Bool → WordOracleComp Unit Bool) (cnt : ℕ)
    (ih : ∀ a cnt',
      ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
        fun β =>
          (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
            fun γ =>
              (ProbOracleComp.runWith (fun req st =>
                ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
                  ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
                  req st)) (cont a) cnt').map Prod.fst) =
      (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
        (cont a) cnt').map Prod.fst) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
        (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
          (cont (encProd encBits encBits
            (F.encode d (b • F.generator d), F.encode d (c • F.generator d))))
          (cnt + 1)).map Prod.fst) =
    (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
      fun β => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
          fun γ => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
            (ProbOracleComp.runWith (fun req st =>
              ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
                ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
                req st))
              (cont (encProd encBits encBits (F.encode d (b • F.generator d),
                F.add (d, F.encode d (c • F.generator d), msg))))
              (cnt + 1)).map Prod.fst := by
  let reply : List Bool → List Bool → List Bool := fun w1 w2 => encProd encBits encBits (w1, w2)
  have hshift :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
          (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
            (cont (reply (F.encode d (b • F.generator d)) (F.encode d (c • F.generator d))))
            (cnt + 1)).map Prod.fst) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
          (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
            (cont (reply (F.encode d (b • F.generator d))
              (F.add (d, F.encode d (c • F.generator d), msg))))
            (cnt + 1)).map Prod.fst := by
    congr 1; funext b
    exact (uniform_add_encode_eq F d msg hm fun w2 =>
      (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
        (cont (reply (F.encode d (b • F.generator d)) w2)) (cnt + 1)).map Prod.fst).symm
  rw [hshift]
  simp only [← ih _ (cnt + 1)]
  have hsw1 : ∀ b : ZMod (F.order d),
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
        (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
          fun β => (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) →
            ZMod (F.order d))).bind fun γ =>
            (ProbOracleComp.runWith (fun req st =>
              ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
                ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
                req st))
              (cont (reply (F.encode d (b • F.generator d))
                (F.add (d, F.encode d (c • F.generator d), msg))))
              (cnt + 1)).map Prod.fst) =
      (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
        fun β => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
          (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
            fun γ =>
            (ProbOracleComp.runWith (fun req st =>
              ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
                ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
                req st))
              (cont (reply (F.encode d (b • F.generator d))
                (F.add (d, F.encode d (c • F.generator d), msg))))
              (cnt + 1)).map Prod.fst :=
    fun _ => PMF.bind_comm _ _ _
  simp only [hsw1]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))
    (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d)))]
  congr 1; funext β; congr 1; funext b
  exact PMF.bind_comm _ _ _

private theorem randDDHBlocks_runWith_update (users challenges : ℕ → ℕ)
    (bit : Bool) (n : ℕ) (d : F.Desc) (α : Fin (users n) → ZMod (F.order d))
    (idx₀ : Fin (users n) × Fin (challenges n))
    (f f' : Fin (users n) × Fin (challenges n) → ZMod (F.order d))
    (pair : Fin (users n) × Fin (challenges n) →
      (Fin (users n) × Fin (challenges n) → ZMod (F.order d)) →
      F.Carrier d × F.Carrier d)
    (hcongr : ∀ a j, (a, j) ≠ idx₀ → pair (a, j) f' = pair (a, j) f)
    (prog : WordOracleComp Unit Bool) (cnt : ℕ) (hidx : (idx₀.2 : ℕ) = cnt) :
    let mkBlocks := fun g =>
      List.ofFn fun a : Fin (users n) =>
        (α a • F.generator d, List.ofFn fun j : Fin (challenges n) => pair (a, j) g)
    (ProbOracleComp.runWith (fun req st =>
      ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, mkBlocks f'⟩ req st))
      prog (cnt + 1)).map Prod.fst =
    (ProbOracleComp.runWith (fun req st =>
      ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, mkBlocks f⟩ req st))
      prog (cnt + 1)).map Prod.fst :=
  congrArg (PMF.map Prod.fst) (runWith_adaptiveMultiDDH_blocks_congr users challenges bit n d _ _
    (cnt + 1) (hidx ▸ ofFn_blocks_agree_update_lt F.toPrimeOrderGroupFamily (users n)
      (challenges n) d α f' f (fun a j _ => pair (a, j) f') (fun a j _ => pair (a, j) f) idx₀
      fun i j hj => hcongr i j fun h => hj (congrArg Prod.snd h))
    prog (cnt + 1) le_rfl)

private theorem runWith_adaptiveMultiDDH_random_valid_step (users challenges : ℕ → ℕ)
    (bit : Bool) (n : ℕ) (d : F.Desc) (α : Fin (users n) → ZMod (F.order d))
    (q : Unit × List Bool) (qry : MultiUserChallengeQuery)
    (cont : List Bool → WordOracleComp Unit Bool) (cnt : ℕ)
    (hcnt : cnt < challenges n) (hdec : decodeQueryWord q.2 = some qry)
    (hguard : (qry.userIdx < users n && F.isElem (d, qry.leftMsg) &&
      F.isElem (d, qry.rightMsg)) = true)
    (ih : ∀ a cnt',
      ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
        fun β =>
          (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
            fun γ =>
              (ProbOracleComp.runWith (fun req st =>
                ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
                  ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
                  req st)) (cont a) cnt').map Prod.fst) =
      (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
        (cont a) cnt').map Prod.fst) :
    ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
      fun β =>
        (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
          fun γ =>
            (ProbOracleComp.runWith (fun req st =>
              ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
                ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
                req st)) (ProbOracleComp.query q >>= cont) cnt).map Prod.fst) =
    (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
      (ProbOracleComp.query q >>= cont) cnt).map Prod.fst := by
  have hu : qry.userIdx < users n := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard; exact hguard.1.1
  let idx₀ : Fin (users n) × Fin (challenges n) := (⟨qry.userIdx, hu⟩, ⟨cnt, hcnt⟩)
  let msg := if bit then qry.rightMsg else qry.leftMsg
  have hm : F.isElem (d, msg) = true := by
    simp only [Bool.and_eq_true] at hguard; cases bit <;> simp [msg, hguard]
  let reply : List Bool → List Bool → List Bool := fun w1 w2 => encProd encBits encBits (w1, w2)
  have hstep : ∀ β γ : Fin (users n) × Fin (challenges n) → ZMod (F.order d),
      ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
        ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
        q cnt) =
        PMF.pure (reply (F.encode d (β idx₀ • F.generator d))
          (F.add (d, F.encode d (γ idx₀ • F.generator d), msg)), cnt + 1) := fun β γ => by
    unfold adaptiveMultiDDHOracle
    simp only [hcnt, ite_true, hdec, hguard, ProbComp.eval_pure]
    have hget : ((randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ).getD
        qry.userIdx (0, [])).2.getD cnt (0, 0) =
        (β idx₀ • F.generator d, γ idx₀ • F.generator d) := by
      unfold randDDHBlocks; rw [ofFn_getD_lt _ _ hu]; exact ofFn_getD_lt _ _ hcnt
    rw [hget]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep, PMF.map_bind,
    PMF.pure_bind]
  have hrhs_step :
      F.adaptiveRandomElGamalOracle (users n) (challenges n) d q cnt =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
          PMF.pure (reply (F.encode d (b • F.generator d)) (F.encode d (c • F.generator d)),
            cnt + 1) := by
    simp only [adaptiveRandomElGamalOracle, hcnt, ite_true, hdec, hguard]; rfl
  rw [hrhs_step, PMF.bind_bind]
  simp only [PMF.bind_bind, PMF.pure_bind]
  rw [runWith_adaptiveMultiDDH_random_swap_prep users challenges bit n d α msg hm cont cnt ih]
  refine (uniform_pi_double_swap idx₀
    (fun b c β γ =>
      (ProbOracleComp.runWith (fun req st =>
        ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
          ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
          req st))
        (cont (reply (F.encode d (b • F.generator d))
          (F.add (d, F.encode d (c • F.generator d), msg)))) (cnt + 1)).map Prod.fst)
    (fun b c β γ v =>
      randDDHBlocks_runWith_update users challenges bit n d α idx₀
        β (Function.update β idx₀ v)
        (fun ij g => (g ij • F.generator d, γ ij • F.generator d))
        (fun _ _ hne => by simp [Function.update_of_ne hne]) _ cnt rfl)
    (fun b c β γ v =>
      randDDHBlocks_runWith_update users challenges bit n d α idx₀
        γ (Function.update γ idx₀ v)
        (fun ij g => (β ij • F.generator d, g ij • F.generator d))
        (fun _ _ hne => by simp [Function.update_of_ne hne]) _ cnt rfl)).symm

private theorem runWith_adaptiveMultiDDH_random_invalid_step (users challenges : ℕ → ℕ)
    (bit : Bool) (n : ℕ) (d : F.Desc) (α : Fin (users n) → ZMod (F.order d))
    (q : Unit × List Bool) (cont : List Bool → WordOracleComp Unit Bool) (cnt step : ℕ)
    (hor : F.adaptiveRandomElGamalOracle (users n) (challenges n) d q cnt = PMF.pure ([], step))
    (hddh : ∀ β γ : Fin (users n) × Fin (challenges n) → ZMod (F.order d),
      ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
        ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
        q cnt) = PMF.pure ([], step))
    (ih : ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
      fun β =>
        (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
          fun γ => (ProbOracleComp.runWith (fun req st =>
            ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
              ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
              req st)) (cont []) step).map Prod.fst) =
      (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
        (cont []) step).map Prod.fst) :
    ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
      fun β =>
        (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
          fun γ => (ProbOracleComp.runWith (fun req st =>
            ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
              ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
              req st)) (ProbOracleComp.query q >>= cont) cnt).map Prod.fst) =
      (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
        (ProbOracleComp.query q >>= cont) cnt).map Prod.fst := by
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    hddh, hor, PMF.pure_bind]
  exact ih

private theorem runWith_adaptiveMultiDDH_random_eq (users challenges : ℕ → ℕ) (bit : Bool)
    (n : ℕ) (d : F.Desc) (α : Fin (users n) → ZMod (F.order d))
    (p : WordOracleComp Unit Bool) :
    ∀ cnt,
      ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
        fun β =>
          (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
            fun γ =>
              (ProbOracleComp.runWith (fun req st =>
                ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
                  ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
                  req st)) p cnt).map Prod.fst) =
      (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
        p cnt).map Prod.fst := by
  induction p using ProbOracleComp.induction with
  | pure a =>
    intro cnt; simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.bind_const]
  | sample_bind m cont ih =>
    intro cnt
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    have hsw : ∀ β : Fin (users n) × Fin (challenges n) → ZMod (F.order d),
        ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
          fun γ => (ProbComp.eval (ProbComp.unifFin m)).bind fun a =>
            (ProbOracleComp.runWith (fun req st =>
              ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
                ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
                req st)) (cont a) cnt).map Prod.fst) =
        (ProbComp.eval (ProbComp.unifFin m)).bind fun a =>
          (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
            fun γ => (ProbOracleComp.runWith (fun req st =>
              ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
                ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
                req st)) (cont a) cnt).map Prod.fst :=
      fun _ => PMF.bind_comm _ _ _
    simp only [hsw]
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d)))
      (ProbComp.eval (ProbComp.unifFin m))]
    congr 1; funext a; exact ih a cnt
  | query_bind q cont ih =>
    intro cnt
    by_cases hcnt : cnt < challenges n
    · cases hdec : decodeQueryWord q.2 with
      | none =>
        exact runWith_adaptiveMultiDDH_random_invalid_step users challenges bit n d α q cont cnt
          (cnt + 1) (by simp [adaptiveRandomElGamalOracle, hcnt, hdec])
          (fun _ _ => by simp [adaptiveMultiDDHOracle, hcnt, hdec]) (ih [] (cnt + 1))
      | some qry =>
        by_cases hguard :
            (qry.userIdx < users n && F.isElem (d, qry.leftMsg) && F.isElem (d, qry.rightMsg))
              = true
        · exact runWith_adaptiveMultiDDH_random_valid_step users challenges bit n d α q qry cont
            cnt hcnt hdec hguard ih
        · have hgf : (qry.userIdx < users n && F.isElem (d, qry.leftMsg) &&
              F.isElem (d, qry.rightMsg)) = false := Bool.eq_false_iff.mpr hguard
          exact runWith_adaptiveMultiDDH_random_invalid_step users challenges bit n d α q cont cnt
            (cnt + 1) (by simp [adaptiveRandomElGamalOracle, hcnt, hdec, hgf])
            (fun _ _ => by simp [adaptiveMultiDDHOracle, hcnt, hdec, hgf]) (ih [] (cnt + 1))
    · exact runWith_adaptiveMultiDDH_random_invalid_step users challenges bit n d α q cont cnt cnt
        (by simp [adaptiveRandomElGamalOracle, hcnt])
        (fun _ _ => by simp [adaptiveMultiDDHOracle, hcnt]) (ih [] cnt)

/-- Exact bit-independence of `multiDDHRandomGame` on `adaptiveToMultiDDH`: challenge
ciphertexts mask the bit unconditionally when tuples come from `multiDDHRandomBlockLaw`. -/
theorem multiDDHRandomGame_adaptiveToMultiDDH_false_eq_true (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → WordOracleComp Unit Bool) (n : ℕ) :
    F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
      (F.adaptiveToMultiDDH users challenges A false) n =
    F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
      (F.adaptiveToMultiDDH users challenges A true) n := by
  have hbit : ∀ bit : Bool,
      F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
        (F.adaptiveToMultiDDH users challenges A bit) n =
      (setup n).bind fun d =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (users n)).bind fun α =>
          (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
            (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily
              ⟨n, d, List.ofFn fun i => α i • F.generator d⟩)) 0).map Prod.fst := by
    intro bit
    unfold multiDDHRandomGame adaptiveToMultiDDH
    simp only [PMF.monad_bind_eq_bind]
    congr 1; funext d
    rw [iid_multiDDHRandomBlockLaw_eq]
    simp only [PMF.bind_map, PMF.bind_bind]
    congr 1; funext α
    have hpks : ∀ β γ : Fin (users n) × Fin (challenges n) → ZMod (F.order d),
        List.map Prod.fst
          (randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ) =
        List.ofFn fun i => α i • F.generator d := fun _ _ => by
      simp [randDDHBlocks, Function.comp_def]
    simp only [show ∀ β γ, List.ofFn (fun i : Fin (users n) =>
        (α i • F.generator d, List.ofFn fun j : Fin (challenges n) =>
          (β (i, j) • F.generator d, γ (i, j) • F.generator d))) =
        randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ from
          fun _ _ => rfl,
      hpks, ProbComp.eval_bind, ProbComp.eval_pure, ← PMF.bind_pure_comp,
      ProbOracleComp.eval_runState, Function.comp_def]
    exact runWith_adaptiveMultiDDH_random_eq users challenges bit n d α _ 0
  exact (hbit false).trans (hbit true).symm

private theorem runWith_adaptiveUncapped_eq_capped_of_isQueryBounded
    (u q : ℕ) (d : F.Desc) (pks : List (F.Carrier d)) (bit : Bool)
    {p : WordOracleComp Unit Bool} {k : ℕ} (hk : p.IsQueryBounded k) :
    ∀ cnt, cnt + k ≤ q →
      (ProbOracleComp.runWith (F.adaptiveElGamalOracle u q d pks bit) p cnt).map Prod.fst =
      (ProbOracleComp.runWith
        (fun req (_ : Unit) => (F.adaptiveElGamalUncappedOracle u d pks bit req).map (·, ()))
        p ()).map Prod.fst := by
  induction hk with
  | pure a _ =>
    intro cnt _; simp [ProbOracleComp.runWith_pure]
  | liftBind op cont m hcont ih =>
    intro cnt hle
    cases op with
    | inl n =>
      rw [← ProbOracleComp.sample_unifFin, ProbOracleComp.runWith_sample_bind,
        ProbOracleComp.runWith_sample_bind, PMF.map_bind, PMF.map_bind]
      congr 1; funext a
      exact ih a cnt (by simpa using hle)
    | inr req =>
      have hcnt : cnt < q := by simp only [Sum.elim_inr] at hle; omega
      change (ProbOracleComp.runWith (F.adaptiveElGamalOracle u q d pks bit)
        (ProbOracleComp.query req >>= cont) cnt).map Prod.fst = _
      rw [show OracleComp.query (Sum.inr req) >>= cont =
        ProbOracleComp.query req >>= cont from rfl]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        adaptiveElGamalOracle, hcnt, ite_true, adaptiveElGamalUncappedOracle,
        PMF.map_bind, PMF.bind_map]
      congr 1; funext ans
      exact ih ans (cnt + 1) (by simp only [Sum.elim_inr] at hle; omega)

/-- On any adversary making at most `challenges n` oracle queries, the uncapped adaptive LR
game agrees identically with `multiUserAdaptiveGame`. -/
theorem multiUserAdaptiveUncappedGame_eq_multiUserAdaptiveGame_of_isQueryBounded
    (setup : ℕ → PMF F.Desc) (users challenges : ℕ → ℕ)
    (A : ℕ → List Bool → WordOracleComp Unit Bool) (bit : Bool) (n : ℕ)
    (hq : ∀ d ∈ (setup n).support, ∀ pks : List (F.Carrier d), pks.length = users n →
      (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, d, pks⟩)).IsQueryBounded
        (challenges n)) :
    F.multiUserAdaptiveUncappedGame setup users A bit n =
      F.multiUserAdaptiveGame setup users challenges A bit n := by
  unfold multiUserAdaptiveUncappedGame multiUserAdaptiveGame
  ext b
  simp only [PMF.monad_bind_eq_bind, PMF.bind_apply]
  refine tsum_congr fun d => ?_
  by_cases hd : setup n d = 0
  · simp [hd]
  · have hsupp : d ∈ (setup n).support := hd
    congr 2; funext α
    congr 1
    exact congrArg (fun f : PMF Bool => f b)
      ((runWith_adaptiveUncapped_eq_capped_of_isQueryBounded (users n) (challenges n) d
        (List.ofFn fun i => α i • F.generator d) bit
        (hq d hsupp (List.ofFn fun i => α i • F.generator d) (by simp)) 0 (by omega)).symm)

/-- **Concrete adaptive multi-user ElGamal reduction to `MultiDDH`**: tight factor-`2` bound on
left-vs-right `advantage` with zero `users n * challenges n` hybrid loss. -/
theorem advantage_multiUserAdaptiveGame_le_multiDDH (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → WordOracleComp Unit Bool) (n : ℕ) :
    Game.advantage (F.multiUserAdaptiveGame setup users challenges A false n)
        (F.multiUserAdaptiveGame setup users challenges A true n) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.multiDDHRealGame setup users challenges
          (F.adaptiveToMultiDDH users challenges A false) n)
        (F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
          (F.adaptiveToMultiDDH users challenges A false) n) +
      Game.advantage
        (F.toPrimeOrderGroupFamily.multiDDHRealGame setup users challenges
          (F.adaptiveToMultiDDH users challenges A true) n)
        (F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
          (F.adaptiveToMultiDDH users challenges A true) n) := by
  rw [← F.multiDDHRealGame_adaptiveToMultiDDH setup users challenges A false n,
    ← F.multiDDHRealGame_adaptiveToMultiDDH setup users challenges A true n]
  calc Game.advantage
        (F.toPrimeOrderGroupFamily.multiDDHRealGame setup users challenges
          (F.adaptiveToMultiDDH users challenges A false) n)
        (F.toPrimeOrderGroupFamily.multiDDHRealGame setup users challenges
          (F.adaptiveToMultiDDH users challenges A true) n)
      ≤ Game.advantage
          (F.toPrimeOrderGroupFamily.multiDDHRealGame setup users challenges
            (F.adaptiveToMultiDDH users challenges A false) n)
          (F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
            (F.adaptiveToMultiDDH users challenges A false) n) +
        Game.advantage
          (F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
            (F.adaptiveToMultiDDH users challenges A false) n)
          (F.toPrimeOrderGroupFamily.multiDDHRealGame setup users challenges
            (F.adaptiveToMultiDDH users challenges A true) n) :=
        Game.advantage_triangle _ _ _
    _ = _ := by
        rw [F.multiDDHRandomGame_adaptiveToMultiDDH_false_eq_true setup users challenges A n,
          Game.advantage_comm
            (F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
              (F.adaptiveToMultiDDH users challenges A true) n)]

/-- **Concrete adaptive multi-user ElGamal reduction to single-instance `DDH`**: tight factor-`2`
bound on left-vs-right `advantage` with zero `users n * challenges n` hybrid loss. -/
theorem advantage_multiUserAdaptiveGame_le_ddh (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → WordOracleComp Unit Bool) (n : ℕ) :
    Game.advantage (F.multiUserAdaptiveGame setup users challenges A false n)
        (F.multiUserAdaptiveGame setup users challenges A true n) ≤
      Game.advantage
        (F.ddhRealGame setup
          (F.multiDDHToDDHDistinguisher users challenges
            (F.adaptiveToMultiDDH users challenges A false)) n)
        (F.ddhRandomGame setup
          (F.multiDDHToDDHDistinguisher users challenges
            (F.adaptiveToMultiDDH users challenges A false)) n) +
      Game.advantage
        (F.ddhRealGame setup
          (F.multiDDHToDDHDistinguisher users challenges
            (F.adaptiveToMultiDDH users challenges A true)) n)
        (F.ddhRandomGame setup
          (F.multiDDHToDDHDistinguisher users challenges
            (F.adaptiveToMultiDDH users challenges A true)) n) +
      2 * ((∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n) := by
  have h0 := F.advantage_multiDDHGame_le setup users challenges
    (F.adaptiveToMultiDDH users challenges A false) n
  have h1 := F.advantage_multiDDHGame_le setup users challenges
    (F.adaptiveToMultiDDH users challenges A true) n
  refine (F.advantage_multiUserAdaptiveGame_le_multiDDH setup users challenges A n).trans ?_
  exact (add_le_add h0 h1).trans_eq (by ring)

/-- **Concrete factor-`1` adaptive random-bit guessing reduction to single-instance `DDH`.** -/
theorem guessingAdvantage_multiUserAdaptiveGuessGame_le_ddh (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → WordOracleComp Unit Bool) (n : ℕ) :
    Game.guessingAdvantage (F.multiUserAdaptiveGuessGame setup users challenges A n) ≤
      (1 / 2 : ℝ≥0) * (Game.advantage
        (F.ddhRealGame setup
          (F.multiDDHToDDHDistinguisher users challenges
            (F.adaptiveToMultiDDH users challenges A false)) n)
        (F.ddhRandomGame setup
          (F.multiDDHToDDHDistinguisher users challenges
            (F.adaptiveToMultiDDH users challenges A false)) n) +
      Game.advantage
        (F.ddhRealGame setup
          (F.multiDDHToDDHDistinguisher users challenges
            (F.adaptiveToMultiDDH users challenges A true)) n)
        (F.ddhRandomGame setup
          (F.multiDDHToDDHDistinguisher users challenges
            (F.adaptiveToMultiDDH users challenges A true)) n)) +
      (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
      (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n := by
  unfold multiUserAdaptiveGuessGame
  rw [guessingAdvantage_uniform_bool_eq]
  refine (mul_le_mul_of_nonneg_left
    (F.advantage_multiUserAdaptiveGame_le_ddh setup users challenges A n) zero_le).trans_eq ?_
  ring

/-- **Asymptotic adaptive LR-oracle multi-user ElGamal IND-CPA security under DDH.** -/
theorem DDH.multiUserAdaptive_indcpa {setup : ℕ → PMF F.Desc} {users challenges : ℕ → ℕ}
    (hDDH : F.DDH setup)
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ∀ A : ℕ → List Bool → WordOracleComp Unit Bool, IsOraclePPT encBool A →
      Negligible (fun n => Game.advantage
        (F.multiUserAdaptiveGame setup users challenges A false n)
        (F.multiUserAdaptiveGame setup users challenges A true n)) := by
  intro A hA
  have hmddh := DDH.multiDDH hDDH husers hchallenges
  have h0 := hmddh _ (F.isPPT_adaptiveToMultiDDH husers hchallenges hA false)
  have h1 := hmddh _ (F.isPPT_adaptiveToMultiDDH husers hchallenges hA true)
  negligible using F.advantage_multiUserAdaptiveGame_le_multiDDH setup users challenges A

private theorem isQueryBounded_uncapped_pk {F : DecodablePrimeOrderGroupFamily}
    (d : ℕ → F.Desc) (users challenges Q₀ : ℕ → ℕ)
    (A : ℕ → List Bool → WordOracleComp Unit Bool)
    {ce ke cq dq : ℕ}
    (hele : ∀ desc : F.Desc, ∀ y : F.Carrier desc,
      (F.encode desc y).length ≤ ce * ((F.encDesc desc).length + 1) ^ ke)
    (hqle : ∀ x, Q₀ x ≤ cq * (x + 1) ^ dq)
    (hbounds : ∀ n input,
      (A n input).IsQueryBounded (Q₀ (n + input.length)) ∧
        (A n input).QueriesSatisfy fun req => req.2.length ≤ Q₀ (n + input.length))
    (hchal : ∀ n, challenges n =
      cq * (n + (2 * n + 2 * (F.encDesc (d n)).length +
        users n * (2 * (ce * ((F.encDesc (d n)).length + 1) ^ ke) + 2) + 2) + 1) ^ dq) :
    ∀ n, ∀ desc ∈ (PMF.pure (d n)).support, ∀ pks : List (F.Carrier desc),
      pks.length = users n →
      (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, desc, pks⟩)).IsQueryBounded
        (challenges n) := by
  intro n desc hdesc pks hpks
  rw [PMF.mem_support_pure_iff] at hdesc
  subst hdesc
  have hlist : ∀ l : List (F.Carrier (d n)),
      (encList encBits (l.map (F.encode (d n)))).length ≤
        l.length * (2 * (ce * ((F.encDesc (d n)).length + 1) ^ ke) + 2) := by
    intro l
    induction l with
    | nil => simp [encList_nil]
    | cons hd tl ih =>
      have hhd := hele (d n) hd
      calc (encList encBits ((hd :: tl).map (F.encode (d n)))).length
          = 2 * (F.encode (d n) hd).length + 1 +
              (encList encBits (tl.map (F.encode (d n)))).length := by
            simp [encList_cons, length_delimit]
        _ ≤ (2 * (ce * ((F.encDesc (d n)).length + 1) ^ ke) + 2) +
              tl.length * (2 * (ce * ((F.encDesc (d n)).length + 1) ^ ke) + 2) :=
            Nat.add_le_add (by omega) ih
        _ = (hd :: tl).length * (2 * (ce * ((F.encDesc (d n)).length + 1) ^ ke) + 2) := by
            simp [List.length_cons, Nat.succ_mul]; ring
  have hlist_pks := hlist pks
  have hlen_inp :
      (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, d n, pks⟩).length ≤
        2 * n + 2 * (F.encDesc (d n)).length +
          users n * (2 * (ce * ((F.encDesc (d n)).length + 1) ^ ke) + 2) + 2 := by
    simp only [encMultiUserPKInput_apply, encProd_apply, List.length_append, length_delimit,
      encUnary_apply, List.length_replicate, encCarrierList_eq_map, encBits_apply]
    rw [hpks] at hlist_pks
    omega
  have hqb := (hbounds n (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, d n, pks⟩)).1
  have hq_le :
      Q₀ (n + (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, d n, pks⟩).length) ≤
        challenges n := by
    rw [hchal n]
    exact (hqle _).trans (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq))
  exact hqb.mono hq_le

/-- **Asymptotic uncapped adaptive LR-oracle multi-user ElGamal IND-CPA security under DDH** for
any polynomial-time group description schedule `d : ℕ → F.Desc`. -/
theorem DDH.multiUserAdaptiveUncapped_indcpa {d : ℕ → F.Desc} {users : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hDDH : F.DDH (PMF.pure ∘ d))
    (husers : ComputableInPolyTime users encUnary encUnary) :
    ∀ A : ℕ → List Bool → WordOracleComp Unit Bool, IsOraclePPT encBool A →
      Negligible (fun n => Game.advantage
        (F.multiUserAdaptiveUncappedGame (PMF.pure ∘ d) users A false n)
        (F.multiUserAdaptiveUncappedGame (PMF.pure ∘ d) users A true n)) := by
  intro A hA
  obtain ⟨Q₀, _, hQ₀, hbounds⟩ := hA.exists_computable_queryBound
  obtain ⟨cq, dq, hqle⟩ := polynomiallyBounded_iff_le.mp hQ₀
  obtain ⟨ce, ke, hele⟩ := F.exists_length_encode_le
  let dLen : ℕ → ℕ := fun n => (F.encDesc (d n)).length
  let pkBound : ℕ → ℕ :=
    fun n => 2 * n + 2 * dLen n + users n * (2 * (ce * (dLen n + 1) ^ ke) + 2) + 2
  let challenges : ℕ → ℕ := fun n => cq * (n + pkBound n + 1) ^ dq
  have hdLen : ComputableInPolyTime dLen encUnary encUnary :=
    (ComputableInPolyTime.encoding_length F.encDesc).comp hd
  have hpkBound : ComputableInPolyTime pkBound encUnary encUnary := by
    open Turing.MultiTapeTM.ComputableInPolyTime in
    have hp := unary_mul' (const 2) (unary_mul' (const ce)
      ((unary_pow ke).comp (unary_add' hdLen (const 1))))
    exact unary_add' (unary_add' (unary_add' (unary_mul' (const 2) id')
      (unary_mul' (const 2) hdLen)) (unary_mul' husers (unary_add' hp (const 2)))) (const 2)
  have hch : ComputableInPolyTime challenges encUnary encUnary := by
    open Turing.MultiTapeTM.ComputableInPolyTime in
    exact unary_mul' (const cq) ((unary_pow dq).comp
      (unary_add' (unary_add' id' hpkBound) (const 1)))
  have hcap := isQueryBounded_uncapped_pk d users challenges Q₀ A hele hqle hbounds (fun _ => rfl)
  have hneg := DDH.multiUserAdaptive_indcpa hDDH husers hch A hA
  refine negligible_of_le hneg fun n => le_of_eq ?_
  rw [F.multiUserAdaptiveUncappedGame_eq_multiUserAdaptiveGame_of_isQueryBounded
      (PMF.pure ∘ d) users challenges A false n (hcap n),
    F.multiUserAdaptiveUncappedGame_eq_multiUserAdaptiveGame_of_isQueryBounded
      (PMF.pure ∘ d) users challenges A true n (hcap n)]

end AdaptiveReductions

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
